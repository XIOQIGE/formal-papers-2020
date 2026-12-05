module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. van Waaij, B. J. K. Kleijn, "Uncertainty
   quantification in the stochastic block model with an unknown number of classes",
   arXiv:2005.01362 (arXiv:2005.01362v1), https://arxiv.org/abs/2005.01362. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2005_01362.BlockSampling

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Stirling Partition Bounds and Balanced Block-Size Families

This module formalizes the Stirling-number partition upper bounds of Section 3 (Equation (5)) and
the balanced class-size family of Example 3.3 in van Waaij and Kleijn (`arXiv:2005.01362v1`) under
standard Lean axioms:

1. **Stirling partition bounds**: `stirlingSecond_le_half_choose_mul_pow` and
   `stirlingSecond_le_half_exp_mul_zpow` for $1 \le \ell < n$, together with
   `stirlingSecond_self_gt_half_choose_mul_pow` showing that at $\ell = n \ge 1$ the left-hand side
   is $1$ while $\frac{1}{2} \binom{n}{n} n^0 = \frac{1}{2}$.
2. **Balanced class-size family**: `balancedClassSizes`, explicit nonemptiness when
   $4 L^2 \le n$ (and emptiness witness `balancedClassSizes_five_three_three_eq_empty` at
   $n = 5, L = \ell = 3$), equality `activeLevels n (balancedClassSizes n L) = Finset.Icc 1 L`,
   quantitative cross-level separation $m_{n,\ell_1,\min} - m_{n,\ell_2,\max} \ge \frac{n}{2 L^2}$
   and half-balance $m_{n,\ell,\min} - m_{n,\ell,\max}/2 \ge \frac{n}{8 \ell}$, and the uniform
   level cardinality bound $|\Theta_{n,\ell}| \le \frac{1}{2} \exp(2 n \log L)$ for $n \ge 4$ and
   $2 \le L \le n$ (valid for all $1 \le \ell \le L$, including $\ell = n$).

## Main declarations

- `Papers.arxiv_2005_01362.stirlingSecond_le_half_choose_mul_pow`,
  `Papers.arxiv_2005_01362.stirlingSecond_le_half_exp_mul_zpow`,
  `Papers.arxiv_2005_01362.stirlingSecond_self_gt_half_choose_mul_pow`.
- `Papers.arxiv_2005_01362.balancedClassSizes`,
  `Papers.arxiv_2005_01362.balancedClassSizes_five_three_three_eq_empty`,
  `Papers.arxiv_2005_01362.activeLevels_balancedClassSizes_eq`,
  `Papers.arxiv_2005_01362.minClassSize_sub_maxClassSize_balancedClassSizes`,
  `Papers.arxiv_2005_01362.isOrderedBlockSizes_balancedClassSizes`,
  `Papers.arxiv_2005_01362.minClassSize_sub_half_maxClassSize_balancedClassSizes`,
  `Papers.arxiv_2005_01362.isHalfBalancedBlockSizes_balancedClassSizes`,
  `Papers.arxiv_2005_01362.card_thetaAtLevel_le_stirlingSecond`,
  `Papers.arxiv_2005_01362.card_thetaAtLevel_balancedClassSizes_le`.

## Source correspondence

- `hierarchicalprior.tex`: Section 3 (Equation (5)), Section 3.1 (Example 3.3, Equations (9)–(11)),
  and Section 4.1 (Equation (17)).
-/

public section

namespace Papers.arxiv_2005_01362

open Finset

/-- Rennie–Dobson upper bound $S(n, \ell) \le \frac{1}{2} \binom{n}{\ell} \ell^{n - \ell}$ on
Stirling numbers of the second kind for $1 \le \ell < n$. -/
theorem stirlingSecond_le_half_choose_mul_pow :
    ∀ {n ℓ : ℕ}, 1 ≤ ℓ → ℓ < n →
      (n.stirlingSecond ℓ : ℝ) ≤ (1 / 2 : ℝ) * (n.choose ℓ : ℝ) * (ℓ : ℝ) ^ (n - ℓ)
  | 0, _, _, hln => absurd hln (Nat.not_lt_zero _)
  | 1, _, h1, hln => by omega
  | n + 2, 1, _, _ => by
    rw [Nat.stirlingSecond_one_right, Nat.choose_one_right]
    simp only [Nat.cast_one, one_pow, mul_one]
    have hn : (2 : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
    linarith
  | n + 2, ℓ + 2, _, hln => by
    by_cases heq : ℓ + 2 = n + 1
    · have hn2 : n + 2 = (ℓ + 2) + 1 := by omega
      rw [hn2, Nat.stirlingSecond_succ_self_left, Nat.choose_succ_self_right]
      simp only [Nat.add_sub_cancel_left, pow_one]
      have hdvd : 2 ∣ (ℓ + 2 + 1) * (ℓ + 2) := by
        rw [mul_comm]
        exact (Nat.even_mul_succ_self (ℓ + 2)).two_dvd
      rw [Nat.choose_two_right, show ℓ + 2 + 1 - 1 = ℓ + 2 by omega,
        Nat.cast_div hdvd (by norm_num)]
      push_cast; ring_nf; exact le_rfl
    · have h1 : ℓ + 1 < n + 1 := by omega
      have h2 : ℓ + 2 < n + 1 := by omega
      have ih1 := stirlingSecond_le_half_choose_mul_pow (n := n + 1) (ℓ := ℓ + 1) (by omega) h1
      have ih2 := stirlingSecond_le_half_choose_mul_pow (n := n + 1) (ℓ := ℓ + 2) (by omega) h2
      have hst : ((n + 2).stirlingSecond (ℓ + 2) : ℝ) =
          ((ℓ + 2 : ℕ) : ℝ) * ((n + 1).stirlingSecond (ℓ + 2) : ℝ) +
            ((n + 1).stirlingSecond (ℓ + 1) : ℝ) := by
        exact_mod_cast Nat.stirlingSecond_succ_succ (n + 1) (ℓ + 1)
      have hexp : n - ℓ = (n + 1 - (ℓ + 2)) + 1 := by omega
      have hexp2 : n + 1 - (ℓ + 1) = n - ℓ := by omega
      have hexp3 : n + 2 - (ℓ + 2) = n - ℓ := by omega
      have hpow_le : ((ℓ + 1 : ℕ) : ℝ) ^ (n + 1 - (ℓ + 1)) ≤
          ((ℓ + 2 : ℕ) : ℝ) ^ (n - ℓ) := by
        rw [hexp2]
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : ℓ + 1 ≤ ℓ + 2)) _
      have hcomb : (((n + 1).choose (ℓ + 1) : ℝ) + ((n + 1).choose (ℓ + 2) : ℝ)) =
          ((n + 2).choose (ℓ + 2) : ℝ) := by
        exact_mod_cast (Nat.choose_succ_succ (n + 1) (ℓ + 1)).symm
      rw [hexp3, hst]
      calc ((ℓ + 2 : ℕ) : ℝ) * ((n + 1).stirlingSecond (ℓ + 2) : ℝ) +
              ((n + 1).stirlingSecond (ℓ + 1) : ℝ)
          ≤ ((ℓ + 2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * ((n + 1).choose (ℓ + 2) : ℝ) *
                ((ℓ + 2 : ℕ) : ℝ) ^ (n + 1 - (ℓ + 2))) +
              (1 / 2 : ℝ) * ((n + 1).choose (ℓ + 1) : ℝ) *
                ((ℓ + 1 : ℕ) : ℝ) ^ (n + 1 - (ℓ + 1)) := by
            gcongr
        _ = (1 / 2 : ℝ) * ((n + 1).choose (ℓ + 2) : ℝ) * ((ℓ + 2 : ℕ) : ℝ) ^ (n - ℓ) +
              (1 / 2 : ℝ) * ((n + 1).choose (ℓ + 1) : ℝ) *
                ((ℓ + 1 : ℕ) : ℝ) ^ (n + 1 - (ℓ + 1)) := by
            rw [hexp, pow_succ]; ring
        _ ≤ (1 / 2 : ℝ) * ((n + 1).choose (ℓ + 2) : ℝ) * ((ℓ + 2 : ℕ) : ℝ) ^ (n - ℓ) +
              (1 / 2 : ℝ) * ((n + 1).choose (ℓ + 1) : ℝ) * ((ℓ + 2 : ℕ) : ℝ) ^ (n - ℓ) := by
            gcongr
        _ = (1 / 2 : ℝ) * (((n + 1).choose (ℓ + 1) : ℝ) + ((n + 1).choose (ℓ + 2) : ℝ)) *
              ((ℓ + 2 : ℕ) : ℝ) ^ (n - ℓ) := by ring
        _ = (1 / 2 : ℝ) * ((n + 2).choose (ℓ + 2) : ℝ) * ((ℓ + 2 : ℕ) : ℝ) ^ (n - ℓ) := by
            rw [hcomb]

/-- Boundary sharpness of `stirlingSecond_le_half_choose_mul_pow`: at $\ell = n \ge 1$ the diagonal
Stirling number $S(n, n) = 1$ strictly exceeds $\frac{1}{2} \binom{n}{n} n^{n - n} = \frac{1}{2}$
and $\frac{1}{2} e^n n^n n^{n - 2n} = \frac{1}{2} e^n$ fails the first inequality. -/
theorem stirlingSecond_self_gt_half_choose_mul_pow {n : ℕ} (_hn : 1 ≤ n) :
    (1 / 2 : ℝ) * (n.choose n : ℝ) * (n : ℝ) ^ (n - n) < (n.stirlingSecond n : ℝ) := by
  rw [Nat.stirlingSecond_self, Nat.choose_self, Nat.sub_self, pow_zero]
  norm_num

/-- Exponential Stirling upper bound $S(n, \ell) \le \frac{1}{2} e^\ell n^\ell \ell^{n - 2\ell}$
for $1 \le \ell < n$. -/
theorem stirlingSecond_le_half_exp_mul_zpow {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ < n) :
    (n.stirlingSecond ℓ : ℝ) ≤
      (1 / 2 : ℝ) * Real.exp ℓ * (n : ℝ) ^ ℓ * (ℓ : ℝ) ^ ((n : ℤ) - 2 * ℓ) := by
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hpow_fac : (ℓ : ℝ) ^ ℓ / (ℓ.factorial : ℝ) ≤ Real.exp ℓ :=
    Real.pow_div_factorial_le_exp (ℓ : ℝ) (by positivity) ℓ
  have hfac_pos : (0 : ℝ) < ℓ.factorial := by exact_mod_cast Nat.factorial_pos ℓ
  have hchoose_desc : (n.choose ℓ : ℝ) * (ℓ.factorial : ℝ) ≤ (n : ℝ) ^ ℓ := by
    have hnat : n.choose ℓ * ℓ.factorial ≤ n ^ ℓ := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n ℓ
    exact_mod_cast hnat
  have hchoose : (n.choose ℓ : ℝ) ≤ Real.exp ℓ * (n : ℝ) ^ ℓ / (ℓ : ℝ) ^ ℓ := by
    rw [le_div_iff₀ (pow_pos hℓ_pos ℓ)]
    calc (n.choose ℓ : ℝ) * (ℓ : ℝ) ^ ℓ
        = ((n.choose ℓ : ℝ) * (ℓ.factorial : ℝ)) * ((ℓ : ℝ) ^ ℓ / (ℓ.factorial : ℝ)) := by
          field_simp [hfac_pos.ne']
      _ ≤ (n : ℝ) ^ ℓ * Real.exp ℓ := by gcongr
      _ = Real.exp ℓ * (n : ℝ) ^ ℓ := mul_comm _ _
  calc (n.stirlingSecond ℓ : ℝ)
      ≤ (1 / 2 : ℝ) * (n.choose ℓ : ℝ) * (ℓ : ℝ) ^ (n - ℓ) :=
        stirlingSecond_le_half_choose_mul_pow hℓ hℓn
    _ ≤ (1 / 2 : ℝ) * (Real.exp ℓ * (n : ℝ) ^ ℓ / (ℓ : ℝ) ^ ℓ) * (ℓ : ℝ) ^ (n - ℓ) := by
        gcongr
    _ = (1 / 2 : ℝ) * Real.exp ℓ * (n : ℝ) ^ ℓ *
          ((ℓ : ℝ) ^ ((n - ℓ : ℕ) : ℤ) * ((ℓ : ℝ) ^ (ℓ : ℤ))⁻¹) := by
        rw [zpow_natCast, zpow_natCast]; ring
    _ = (1 / 2 : ℝ) * Real.exp ℓ * (n : ℝ) ^ ℓ * (ℓ : ℝ) ^ ((n : ℤ) - 2 * ℓ) := by
        rw [← zpow_neg, ← zpow_add₀ hℓ_pos.ne']
        congr 2
        omega

/-- Balanced class-size vector collection with $\ell \in \{1, \dots, L\}$ and
$n / \ell - \frac{n}{4 L^2} \le m_i \le n / \ell + \frac{n}{4 L^2}$ for every block $i$. -/
noncomputable def balancedClassSizes (n L : ℕ) (ℓ : ℕ) : Finset (Fin ℓ → ℕ) := by
  classical
  exact if 1 ≤ ℓ ∧ ℓ ≤ L then
    (Finset.univ.filter fun m : Fin ℓ → Fin (n + 1) ↦
      IsClassSizeVector n ℓ (fun a ↦ (m a).1) ∧
      ∀ a : Fin ℓ, (n : ℝ) / ℓ - (n : ℝ) / (4 * (L : ℝ) ^ 2) ≤ (m a).1 ∧
        ((m a).1 : ℝ) ≤ (n : ℝ) / ℓ + (n : ℝ) / (4 * (L : ℝ) ^ 2)).image
      (fun m a ↦ (m a).1)
  else ∅

@[simp]
theorem mem_balancedClassSizes_iff {n L ℓ : ℕ} {m : Fin ℓ → ℕ} :
    m ∈ balancedClassSizes n L ℓ ↔
      1 ≤ ℓ ∧ ℓ ≤ L ∧ IsClassSizeVector n ℓ m ∧
      ∀ a : Fin ℓ, (n : ℝ) / ℓ - (n : ℝ) / (4 * (L : ℝ) ^ 2) ≤ m a ∧
        (m a : ℝ) ≤ (n : ℝ) / ℓ + (n : ℝ) / (4 * (L : ℝ) ^ 2) := by
  classical
  simp only [balancedClassSizes]
  split_ifs with hℓ
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hℓ]
    constructor
    · rintro ⟨m', hm', rfl⟩; exact hm'
    · rintro ⟨hmvec, hband⟩
      refine ⟨fun a ↦ ⟨m a, Nat.lt_succ_of_le ?_⟩, ⟨hmvec, hband⟩, rfl⟩
      calc m a ≤ ∑ b : Fin ℓ, m b :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
        _ = n := (isClassSizeVector_iff.mp hmvec).2.2
  · exact iff_of_false (Finset.notMem_empty _) fun h ↦ hℓ ⟨h.1, h.2.1⟩

/-- Every element of `balancedClassSizes n L ℓ` satisfies `IsClassSizeVector n ℓ`. -/
theorem isClassSizeVector_of_mem_balancedClassSizes {n L ℓ : ℕ} {m : Fin ℓ → ℕ}
    (hm : m ∈ balancedClassSizes n L ℓ) : IsClassSizeVector n ℓ m :=
  (mem_balancedClassSizes_iff.mp hm).2.2.1

/-- Finite-sample witness showing `balancedClassSizes n L ℓ` can be empty when `2 ≤ L ≤ n`
without the `4 * L ^ 2 ≤ n` guard: at `n = 5, L = 3, ℓ = 3`, the band
`[5/3 - 5/36, 5/3 + 5/36] = [55/36, 65/36] ⊂ (1, 2)` contains no integer. -/
theorem balancedClassSizes_five_three_three_eq_empty :
    balancedClassSizes 5 3 3 = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun m hm ↦ ?_
  have h0 := (mem_balancedClassSizes_iff.mp hm).2.2.2 ⟨0, by omega⟩
  have hle : (5 : ℝ) / 3 - 5 / (4 * 3 ^ 2) ≤ (m ⟨0, by omega⟩ : ℝ) := by simpa using h0.1
  have hge : (m ⟨0, by omega⟩ : ℝ) ≤ (5 : ℝ) / 3 + 5 / (4 * 3 ^ 2) := by simpa using h0.2
  have h1 : 1 < m ⟨0, by omega⟩ := by exact_mod_cast (by linarith : (1 : ℝ) < m ⟨0, by omega⟩)
  have h2 : m ⟨0, by omega⟩ < 2 := by exact_mod_cast (by linarith : (m ⟨0, by omega⟩ : ℝ) < 2)
  omega

/-- Nonemptiness of `balancedClassSizes n L ℓ` whenever `1 ≤ ℓ ≤ L` and `4 * L^2 ≤ n`, witnessed by
the Euclidean-division profile `n / ℓ` and `n / ℓ + 1`. -/
theorem nonempty_balancedClassSizes_of_four_mul_sq_le {n L ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓL : ℓ ≤ L)
    (hn : 4 * L ^ 2 ≤ n) : (balancedClassSizes n L ℓ).Nonempty := by
  let q := n / ℓ
  let r := n % ℓ
  let m : Fin ℓ → ℕ := fun a ↦ if a.1 < ℓ - r then q else q + 1
  have hr_lt : r < ℓ := Nat.mod_lt n hℓ1
  have hqr : q * ℓ + r = n := by rw [mul_comm]; exact Nat.div_add_mod n ℓ
  have hq_pos : 1 ≤ q := by
    have h4 : 4 * ℓ ^ 2 ≤ n := (by nlinarith : 4 * ℓ ^ 2 ≤ 4 * L ^ 2).trans hn
    exact Nat.div_pos (by nlinarith) hℓ1
  have hm_vec : IsClassSizeVector n ℓ m := by
    rw [isClassSizeVector_iff]
    refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_, ?_⟩
    · dsimp [m]; split_ifs <;> omega
    · dsimp [m]; split_ifs <;> omega
    · have hsum_ite : ∑ a : Fin ℓ, m a =
          ∑ a : Fin ℓ, (q + if a.1 < ℓ - r then 0 else 1) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp [m]; split_ifs <;> ring
      rw [hsum_ite, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_id]
      have hcnt : (∑ a : Fin ℓ, if a.1 < ℓ - r then 0 else 1) = r := by
        have h1 : (∑ a : Fin ℓ, if a.1 < ℓ - r then 0 else 1) =
            #{a : Fin ℓ | ¬ (a.1 < ℓ - r)} := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          split_ifs <;> rfl
        rw [h1]
        have hbij : #{a : Fin ℓ | ¬ (a.1 < ℓ - r)} = #(Finset.Ico (ℓ - r) ℓ) := by
          refine Finset.card_bij (fun a _ ↦ a.1) ?_ ?_ ?_
          · intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
            exact Finset.mem_Ico.mpr ⟨ha, a.isLt⟩
          · intro a₁ _ a₂ _ h; exact Fin.ext h
          · intro k hk
            rw [Finset.mem_Ico] at hk
            exact ⟨⟨k, hk.2⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, not_lt.mpr hk.1⟩, rfl⟩
        rw [hbij, Nat.card_Ico]; omega
      rw [hcnt, mul_comm ℓ q, hqr]
  refine ⟨m, mem_balancedClassSizes_iff.mpr ⟨hℓ1, hℓL, hm_vec, fun a ↦ ?_⟩⟩
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast hℓ1.trans hℓL
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
  have hn_ge_4L2 : (4 : ℝ) * (L : ℝ) ^ 2 ≤ n := by exact_mod_cast hn
  have h1_le_band : (1 : ℝ) ≤ (n : ℝ) / (4 * (L : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hqr_real : (q : ℝ) * ℓ + r = n := by exact_mod_cast hqr
  have hq_le : (q : ℝ) ≤ (n : ℝ) / ℓ := by
    rw [le_div_iff₀ hℓ_pos]; linarith [Nat.cast_nonneg (α := ℝ) r]
  have hq_ge : (n : ℝ) / ℓ - 1 < q := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hℓ_pos]
    have hr_real : (r : ℝ) < ℓ := by exact_mod_cast hr_lt
    linarith
  have hma_bounds : (q : ℝ) ≤ m a ∧ (m a : ℝ) ≤ q + 1 := by
    dsimp [m]; split_ifs <;> [exact ⟨le_rfl, by linarith⟩;
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩]
  exact ⟨by linarith, by linarith⟩

/-- For `1 ≤ ℓ ≤ L` and `4 * L^2 ≤ n`, `ℓ` lies in `activeLevels n (balancedClassSizes n L)`. -/
theorem mem_activeLevels_balancedClassSizes_of_four_mul_sq_le {n L ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    (hℓL : ℓ ≤ L) (hn : 4 * L ^ 2 ≤ n) : ℓ ∈ activeLevels n (balancedClassSizes n L) := by
  have hLn : L ≤ n := by
    have hL1 : 1 ≤ L := hℓ1.trans hℓL
    exact (by nlinarith : L ≤ 4 * L ^ 2).trans hn
  exact mem_activeLevels_iff.mpr
    ⟨Finset.mem_Icc.mpr ⟨hℓ1, hℓL.trans hLn⟩,
      nonempty_balancedClassSizes_of_four_mul_sq_le hℓ1 hℓL hn⟩

/-- When `1 ≤ L` and `4 * L^2 ≤ n`, `activeLevels n (balancedClassSizes n L) = Finset.Icc 1 L`. -/
theorem activeLevels_balancedClassSizes_eq {n L : ℕ} (hL : 1 ≤ L) (hn : 4 * L ^ 2 ≤ n) :
    activeLevels n (balancedClassSizes n L) = Finset.Icc 1 L := by
  ext ℓ
  rw [mem_activeLevels_iff, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨_, m, hm⟩
    have hm' := mem_balancedClassSizes_iff.mp hm
    exact ⟨hm'.1, hm'.2.1⟩
  · rintro ⟨h1, h2⟩
    have hℓn : ℓ ≤ n := h2.trans ((by nlinarith : L ≤ 4 * L ^ 2).trans hn)
    exact ⟨⟨h1, hℓn⟩, nonempty_balancedClassSizes_of_four_mul_sq_le h1 h2 hn⟩

/-- Cross-level separation lower bound $m_{n,\ell_1,\min} - m_{n,\ell_2,\max} \ge \frac{n}{2 L^2}$
for $\ell_1 < \ell_2$ in `activeLevels n (balancedClassSizes n L)`. -/
theorem minClassSize_sub_maxClassSize_balancedClassSizes {n L : ℕ} (hL : 1 ≤ L)
    {ℓ₁ ℓ₂ : ℕ} (h₁ : ℓ₁ ∈ activeLevels n (balancedClassSizes n L))
    (h₂ : ℓ₂ ∈ activeLevels n (balancedClassSizes n L)) (hlt : ℓ₁ < ℓ₂) :
    (n : ℝ) / (2 * (L : ℝ) ^ 2) ≤
      (minClassSize (balancedClassSizes n L) ℓ₁ h₁ : ℝ) -
        (maxClassSize (balancedClassSizes n L) ℓ₂ h₂ : ℝ) := by
  have hpos1 : 0 < ℓ₁ := (Finset.mem_Icc.mp (mem_activeLevels_iff.mp h₁).1).1
  have hpos2 : 0 < ℓ₂ := (Finset.mem_Icc.mp (mem_activeLevels_iff.mp h₂).1).1
  obtain ⟨m₁, hm₁, hm₁_eq⟩ := exists_mem_eq_minClassSize (balancedClassSizes n L) h₁
  obtain ⟨m₂, hm₂, hm₂_eq⟩ := exists_mem_eq_maxClassSize (balancedClassSizes n L) h₂
  have hm₁' := mem_balancedClassSizes_iff.mp hm₁
  have hm₂' := mem_balancedClassSizes_iff.mp hm₂
  have hℓ₂L : (ℓ₂ : ℝ) ≤ L := by exact_mod_cast hm₂'.2.1
  have hℓ₁_pos : (0 : ℝ) < ℓ₁ := by exact_mod_cast hpos1
  have hℓ₂_pos : (0 : ℝ) < ℓ₂ := by exact_mod_cast hpos2
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL
  have hdiff_inv : (1 : ℝ) / (L : ℝ) ^ 2 ≤ 1 / (ℓ₁ : ℝ) - 1 / (ℓ₂ : ℝ) := by
    have h12 : (1 : ℝ) ≤ (ℓ₂ : ℝ) - (ℓ₁ : ℝ) := by
      have : (ℓ₁ : ℝ) + 1 ≤ (ℓ₂ : ℝ) := by exact_mod_cast hlt
      linarith
    rw [div_sub_div _ _ hℓ₁_pos.ne' hℓ₂_pos.ne', one_mul, mul_one]
    have hprod : (ℓ₁ : ℝ) * (ℓ₂ : ℝ) ≤ (L : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul (by exact_mod_cast hm₁'.2.1) hℓ₂L hℓ₂_pos.le hL_pos.le
    calc 1 / (L : ℝ) ^ 2 ≤ 1 / ((ℓ₁ : ℝ) * (ℓ₂ : ℝ)) :=
          one_div_le_one_div_of_le (mul_pos hℓ₁_pos hℓ₂_pos) hprod
      _ ≤ ((ℓ₂ : ℝ) - (ℓ₁ : ℝ)) / ((ℓ₁ : ℝ) * (ℓ₂ : ℝ)) :=
          div_le_div_of_nonneg_right h12 (mul_pos hℓ₁_pos hℓ₂_pos).le
  have hb₁ := (hm₁'.2.2.2 ⟨0, hpos1⟩).1
  have hb₂ := (hm₂'.2.2.2 ⟨ℓ₂ - 1, Nat.sub_lt hpos2 zero_lt_one⟩).2
  rw [← hm₁_eq, ← hm₂_eq]
  have hmul : (n : ℝ) / (L : ℝ) ^ 2 ≤ (n : ℝ) / ℓ₁ - (n : ℝ) / ℓ₂ := by
    simpa only [mul_one_div, mul_sub] using mul_le_mul_of_nonneg_left hdiff_inv (Nat.cast_nonneg n)
  have hhalf : (n : ℝ) / (2 * (L : ℝ) ^ 2) =
      (n : ℝ) / (L : ℝ) ^ 2 - 2 * ((n : ℝ) / (4 * (L : ℝ) ^ 2)) := by ring
  linarith

/-- `balancedClassSizes n L` satisfies `IsOrderedBlockSizes` for every `1 ≤ L`. -/
theorem isOrderedBlockSizes_balancedClassSizes (n L : ℕ) (hL : 1 ≤ L) :
    IsOrderedBlockSizes n (balancedClassSizes n L) := by
  rw [isOrderedBlockSizes_def]
  intro ℓ₁ h₁ ℓ₂ h₂ hlt
  have hgap := minClassSize_sub_maxClassSize_balancedClassSizes hL h₁ h₂ hlt
  have hpos : (0 : ℝ) ≤ (n : ℝ) / (2 * (L : ℝ) ^ 2) := by positivity
  exact_mod_cast (by linarith : (maxClassSize (balancedClassSizes n L) ℓ₂ h₂ : ℝ) ≤
    (minClassSize (balancedClassSizes n L) ℓ₁ h₁ : ℝ))

/-- Quantitative half-balance lower bound
$m_{n,\ell,\min} - m_{n,\ell,\max} / 2 \ge \frac{n}{8 \ell}$ for `balancedClassSizes n L` when
$2 \le L$. -/
theorem minClassSize_sub_half_maxClassSize_balancedClassSizes {n L : ℕ} (hL : 2 ≤ L)
    {ℓ : ℕ} (hℓ : ℓ ∈ activeLevels n (balancedClassSizes n L)) :
    (n : ℝ) / (8 * (ℓ : ℝ)) ≤
      (minClassSize (balancedClassSizes n L) ℓ hℓ : ℝ) -
        (maxClassSize (balancedClassSizes n L) ℓ hℓ : ℝ) / 2 := by
  have hpos : 0 < ℓ := (Finset.mem_Icc.mp (mem_activeLevels_iff.mp hℓ).1).1
  obtain ⟨m₁, hm₁, hm₁_eq⟩ := exists_mem_eq_minClassSize (balancedClassSizes n L) hℓ
  obtain ⟨m₂, hm₂, hm₂_eq⟩ := exists_mem_eq_maxClassSize (balancedClassSizes n L) hℓ
  have hm₁' := mem_balancedClassSizes_iff.mp hm₁
  have hm₂' := mem_balancedClassSizes_iff.mp hm₂
  have hb₁ := (hm₁'.2.2.2 ⟨0, hpos⟩).1
  have hb₂ := (hm₂'.2.2.2 ⟨ℓ - 1, Nat.sub_lt hpos zero_lt_one⟩).2
  rw [← hm₁_eq, ← hm₂_eq]
  have hL_real : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hpos
  have hℓL : (ℓ : ℝ) ≤ L := by exact_mod_cast hm₁'.2.1
  have hL2 : 2 * (ℓ : ℝ) ≤ (L : ℝ) ^ 2 := by
    nlinarith [mul_le_mul hL_real hℓL hℓ_pos.le (by positivity)]
  have hdiv : (n : ℝ) / (L : ℝ) ^ 2 ≤ (n : ℝ) / (2 * (ℓ : ℝ)) := by
    rcases Nat.eq_zero_or_pos n with rfl | _
    · simp
    · exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) hL2
  have h1 : (n : ℝ) / (4 * (L : ℝ) ^ 2) = (1 / 4 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 2) := by ring
  have h2 : (n : ℝ) / (8 * (ℓ : ℝ)) = (1 / 4 : ℝ) * ((n : ℝ) / (2 * (ℓ : ℝ))) := by ring
  have h3 : (n : ℝ) / (ℓ : ℝ) - ((n : ℝ) / (ℓ : ℝ)) / 2 =
      4 * ((n : ℝ) / (8 * (ℓ : ℝ))) := by ring
  have h4 : (0 : ℝ) ≤ (n : ℝ) / (8 * (ℓ : ℝ)) := by positivity
  linarith

/-- Lower bound $m_{n,\ell,\min} \ge \frac{7 n}{8 \ell}$ for `balancedClassSizes n L` when
$2 \le L$. -/
theorem seven_eighths_le_minClassSize_balancedClassSizes {n L : ℕ} (hL : 2 ≤ L)
    {ℓ : ℕ} (hℓ : ℓ ∈ activeLevels n (balancedClassSizes n L)) :
    7 * (n : ℝ) / (8 * (ℓ : ℝ)) ≤ (minClassSize (balancedClassSizes n L) ℓ hℓ : ℝ) := by
  have hpos : 0 < ℓ := (Finset.mem_Icc.mp (mem_activeLevels_iff.mp hℓ).1).1
  obtain ⟨m₁, hm₁, hm₁_eq⟩ := exists_mem_eq_minClassSize (balancedClassSizes n L) hℓ
  have hm₁' := mem_balancedClassSizes_iff.mp hm₁
  have hb₁ := (hm₁'.2.2.2 ⟨0, hpos⟩).1
  rw [← hm₁_eq]
  have hL_real : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hpos
  have hℓL : (ℓ : ℝ) ≤ L := by exact_mod_cast hm₁'.2.1
  have hL2 : 2 * (ℓ : ℝ) ≤ (L : ℝ) ^ 2 := by
    nlinarith [mul_le_mul hL_real hℓL hℓ_pos.le (by positivity)]
  have hdiv : (n : ℝ) / (4 * (L : ℝ) ^ 2) ≤ (n : ℝ) / (8 * (ℓ : ℝ)) := by
    rw [show (4 : ℝ) * (L : ℝ) ^ 2 = 4 * (L : ℝ) ^ 2 from rfl,
      show (8 : ℝ) * (ℓ : ℝ) = 4 * (2 * (ℓ : ℝ)) by ring]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by linarith)
  have hdiff : (n : ℝ) / (ℓ : ℝ) - (n : ℝ) / (8 * (ℓ : ℝ)) = 7 * (n : ℝ) / (8 * (ℓ : ℝ)) := by
    field_simp [hℓ_pos.ne']; ring
  linarith

/-- `balancedClassSizes n L` satisfies `IsHalfBalancedBlockSizes` when `2 ≤ L`. -/
theorem isHalfBalancedBlockSizes_balancedClassSizes (n L : ℕ) (hL : 2 ≤ L) :
    IsHalfBalancedBlockSizes n (balancedClassSizes n L) := by
  rw [isHalfBalancedBlockSizes_iff_div]
  intro ℓ hℓ
  have hgap := minClassSize_sub_half_maxClassSize_balancedClassSizes hL hℓ
  have hnn : (0 : ℝ) ≤ (n : ℝ) / (8 * (ℓ : ℝ)) := by positivity
  linarith

private lemma nat_pow_le_rev {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y)
    (hcase : 3 ≤ x ∨ 4 ≤ y) : y ^ x ≤ x ^ y := by
  have aux_two : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      calc (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
        _ ≤ k ^ 2 + k ^ 2 := by nlinarith
        _ = 2 * k ^ 2 := by ring
        _ ≤ 2 * 2 ^ k := by gcongr
        _ = 2 ^ (k + 1) := by ring
  have aux_three : ∀ {a b : ℕ}, 3 ≤ a → a ≤ b → b ^ a ≤ a ^ b := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
      have hdiv_le : ((k + 1 : ℕ) : ℝ) / (k : ℝ) ≤ Real.exp (1 / (a : ℝ)) := by
        calc ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + 1 / (k : ℝ) := by push_cast; field_simp
          _ ≤ 1 + 1 / (a : ℝ) := by
            have hak : (a : ℝ) ≤ k := by exact_mod_cast hk
            gcongr
          _ ≤ Real.exp (1 / (a : ℝ)) := by linarith [Real.add_one_le_exp (1 / (a : ℝ))]
      have hpow_real : ((k + 1 : ℕ) : ℝ) ^ a / (k : ℝ) ^ a ≤ (a : ℝ) := by
        rw [← div_pow]
        calc (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ a ≤ (Real.exp (1 / (a : ℝ))) ^ a :=
              pow_le_pow_left₀ (by positivity) hdiv_le a
          _ = Real.exp ((a : ℝ) * (1 / (a : ℝ))) := by rw [← Real.exp_nat_mul]
          _ = Real.exp 1 := by field_simp [ha_pos.ne']
          _ ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
          _ ≤ (a : ℝ) := by exact_mod_cast ha
      have hnat : (k + 1) ^ a ≤ a * k ^ a := by
        have hmul : ((k + 1 : ℕ) : ℝ) ^ a ≤ (a : ℝ) * (k : ℝ) ^ a := by
          rwa [div_le_iff₀ (pow_pos hk_pos a)] at hpow_real
        exact_mod_cast hmul
      calc (k + 1) ^ a ≤ a * k ^ a := hnat
        _ ≤ a * a ^ k := by gcongr
        _ = a ^ (k + 1) := by rw [pow_succ']
  rcases eq_or_lt_of_le hx with rfl | hx3
  · exact aux_two y (by omega)
  · exact aux_three hx3 hxy

/-- Cardinality of `thetaAtLevel n M ℓ` is bounded by `n.stirlingSecond ℓ` whenever `M` consists
of valid class-size vectors. -/
theorem card_thetaAtLevel_le_stirlingSecond {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m) (ℓ : ℕ) :
    (thetaAtLevel n M ℓ).card ≤ n.stirlingSecond ℓ := by
  classical
  have hsub : thetaAtLevel n M ℓ ⊆
      (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).filter
        fun P ↦ P.parts.card = ℓ := by
    intro P hP
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ P, card_parts_of_mem_thetaAtLevel hM hP⟩
  calc (thetaAtLevel n M ℓ).card
      ≤ #{P : Finpartition (Finset.univ : Finset (Fin n)) | P.parts.card = ℓ} :=
        Finset.card_le_card hsub
    _ = n.stirlingSecond ℓ := by
        simpa using Finpartition.card_filter_card_parts_eq (Finset.univ : Finset (Fin n)) ℓ

/-- Uniform level cardinality bound $|\Theta_{n,\ell}| \le \frac{1}{2} \exp(2 n \log L)$ for
`balancedClassSizes n L` when $n \ge 4$, $2 \le L \le n$, and $1 \le \ell \le L$. -/
theorem card_thetaAtLevel_balancedClassSizes_le {n L ℓ : ℕ} (hn : 4 ≤ n) (hL2 : 2 ≤ L)
    (hLn : L ≤ n) (hℓ1 : 1 ≤ ℓ) (hℓL : ℓ ≤ L) :
    ((thetaAtLevel n (balancedClassSizes n L) ℓ).card : ℝ) ≤
      (1 / 2 : ℝ) * Real.exp (2 * (n : ℝ) * Real.log L) := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hexp_eq : Real.exp (2 * (n : ℝ) * Real.log L) = (L : ℝ) ^ (2 * n) := by
    rw [show 2 * (n : ℝ) * Real.log L = ((2 * n : ℕ) : ℝ) * Real.log L by push_cast; ring,
      ← Real.rpow_natCast (L : ℝ) (2 * n), Real.rpow_def_of_pos hL_pos, mul_comm]
  rw [hexp_eq]
  have hcard_le : (thetaAtLevel n (balancedClassSizes n L) ℓ).card ≤ n.stirlingSecond ℓ :=
    card_thetaAtLevel_le_stirlingSecond
      (fun _ _ hm ↦ isClassSizeVector_of_mem_balancedClassSizes hm) ℓ
  have hcard_real : ((thetaAtLevel n (balancedClassSizes n L) ℓ).card : ℝ) ≤
      (n.stirlingSecond ℓ : ℝ) := by exact_mod_cast hcard_le
  rcases eq_or_lt_of_le hℓ1 with rfl | hℓ2
  · have hst1 : n.stirlingSecond 1 = 1 := by
      rw [show n = (n - 1) + 1 by omega, Nat.stirlingSecond_one_right]
    rw [hst1, Nat.cast_one] at hcard_real
    have hLpow : (2 : ℝ) ≤ (L : ℝ) ^ (2 * n) := by
      have h2L : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
      calc (2 : ℝ) ≤ (L : ℝ) := h2L
        _ = (L : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (L : ℝ) ^ (2 * n) := pow_le_pow_right₀ (by linarith) (by omega)
    linarith
  · have hℓn : ℓ ≤ n := hℓL.trans hLn
    rcases eq_or_lt_of_le hℓn with rfl | hlt
    · rw [Nat.stirlingSecond_self, Nat.cast_one] at hcard_real
      have hLpow : (2 : ℝ) ≤ (L : ℝ) ^ (2 * ℓ) := by
        have h2L : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
        calc (2 : ℝ) ≤ (L : ℝ) := h2L
          _ = (L : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (L : ℝ) ^ (2 * ℓ) := pow_le_pow_right₀ (by linarith) (by omega)
      linarith
    · have hst := stirlingSecond_le_half_exp_mul_zpow hℓ1 hlt
      have he_le : Real.exp ℓ ≤ (ℓ : ℝ) ^ (2 * ℓ) := by
        have hexp_1 : Real.exp 1 ≤ (4 : ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
        have hℓ_sq : (4 : ℝ) ≤ (ℓ : ℝ) ^ 2 := by
          have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ2
          nlinarith
        calc Real.exp (ℓ : ℝ) = (Real.exp 1) ^ ℓ := by rw [← Real.exp_nat_mul, mul_one]
          _ ≤ (4 : ℝ) ^ ℓ := pow_le_pow_left₀ (Real.exp_pos 1).le hexp_1 ℓ
          _ ≤ ((ℓ : ℝ) ^ 2) ^ ℓ := pow_le_pow_left₀ (by norm_num) hℓ_sq ℓ
          _ = (ℓ : ℝ) ^ (2 * ℓ) := by rw [← pow_mul, mul_comm]
      have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
      have hpow_rev : (n : ℝ) ^ ℓ ≤ (ℓ : ℝ) ^ n := by
        exact_mod_cast nat_pow_le_rev hℓ2 hℓn (Or.inr hn)
      have hℓL_pow : (ℓ : ℝ) ^ (2 * n) ≤ (L : ℝ) ^ (2 * n) :=
        pow_le_pow_left₀ hℓ_pos.le (by exact_mod_cast hℓL) (2 * n)
      calc ((thetaAtLevel n (balancedClassSizes n L) ℓ).card : ℝ)
          ≤ (n.stirlingSecond ℓ : ℝ) := hcard_real
        _ ≤ (1 / 2 : ℝ) * Real.exp ℓ * (n : ℝ) ^ ℓ * (ℓ : ℝ) ^ ((n : ℤ) - 2 * ℓ) := hst
        _ ≤ (1 / 2 : ℝ) * (ℓ : ℝ) ^ (2 * ℓ) * (ℓ : ℝ) ^ n * (ℓ : ℝ) ^ ((n : ℤ) - 2 * ℓ) := by
            gcongr
        _ = (1 / 2 : ℝ) * ((ℓ : ℝ) ^ ((2 * ℓ : ℕ) : ℤ) * (ℓ : ℝ) ^ (n : ℤ) *
              (ℓ : ℝ) ^ ((n : ℤ) - 2 * ℓ)) := by
            rw [zpow_natCast, zpow_natCast]; ring
        _ = (1 / 2 : ℝ) * (ℓ : ℝ) ^ (2 * n) := by
            rw [← zpow_add₀ hℓ_pos.ne', ← zpow_add₀ hℓ_pos.ne', ← zpow_natCast (ℓ : ℝ) (2 * n)]
            congr 2
            push_cast; ring
        _ ≤ (1 / 2 : ℝ) * (L : ℝ) ^ (2 * n) := by gcongr

end Papers.arxiv_2005_01362
