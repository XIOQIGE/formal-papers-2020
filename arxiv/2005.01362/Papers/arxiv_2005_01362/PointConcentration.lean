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

public import Papers.arxiv_2005_01362.ClassSelection
public import Papers.arxiv_2005_01362.MismatchRings

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Order.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Posterior Concentration at the True Partition and Exact Recovery

Formalizes Section 4 (including Section 4.1) of van Waaij and Kleijn (`arXiv:2005.01362v1` /
`hierarchicalprior.tex`): posterior concentration at $P_0 \in \Theta_{n,\ell_0}$ (Proposition 4.1,
Assumption 4.2, Corollary 4.3) and frequentist exact recovery (Definition 2.2) of the MAP
estimator in the dense and Chernoff–Hellinger regimes (Examples 4.4 and 4.5).
-/

public section
namespace Papers.arxiv_2005_01362
open Finset Filter MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped Topology

section RingAndEraseBounds
variable {n ℓ₀ : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
  {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
  {P₀ : Finpartition (Finset.univ : Finset (Fin n))}
private lemma integral_sbmMeasure_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → SimpleGraph (Fin n) → ℝ) (p q : unitInterval)
    (P₀ : Finpartition (Finset.univ : Finset (Fin n))) :
    ∫ G, (∑ i ∈ s, f i G) ∂(sbmMeasure p q P₀) = ∑ i ∈ s, ∫ G, f i G ∂(sbmMeasure p q P₀) := by
  simp_rw [integral_sbmMeasure, Finset.mul_sum]; exact Finset.sum_comm

/-- Expected posterior mass upper bound on the mismatch ring $V_{n,\ell_0,k}(P_0)$. -/
theorem integral_sbmPosterior_mismatchBallRing_le (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m)
    (hπ : IsPositivePriorOn (thetaTotal n M) π) (h₀ : ℓ₀ ∈ activeLevels n M)
    (hP₀ : P₀ ∈ thetaAtLevel n M ℓ₀) (p q : unitInterval) (k : ℕ) :
    ∫ G, sbmPosterior π p q (mismatchBallRing n M ℓ₀ P₀ k : Set _) G ∂(sbmMeasure p q P₀) ≤
      2 * max ((mismatchBallRing n M ℓ₀ P₀ k).card : ℝ)
          ((∑ P ∈ mismatchBallRing n M ℓ₀ P₀ k, π P) / π P₀) *
        bernoulliHellingerAffinity p q ^ (2 * k * (minClassSize M ℓ₀ h₀ - k)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hcard : (1 : ℝ) ≤ ((mismatchBallRing n M ℓ₀ P₀ 0).card : ℝ) := mod_cast
      Finset.one_le_card.mpr ⟨P₀, mem_mismatchBallRing_iff.mpr ⟨hP₀,
        partMaxMismatch_eq_zero_iff.mpr rfl⟩⟩
    have hmax := hcard.trans (le_max_left _ ((∑ P ∈ mismatchBallRing n M ℓ₀ P₀ 0, π P) / π P₀))
    have hint : ∫ G, sbmPosterior π p q (mismatchBallRing n M ℓ₀ P₀ 0 : Set _) G
        ∂(sbmMeasure p q P₀) ≤ 1 := (integral_mono Integrable.of_finite Integrable.of_finite
      fun G ↦ (sbmPosterior_mem_Icc hπ.nonneg p q _ G).2).trans_eq (by simp)
    simp only [mul_zero, zero_mul, pow_zero, mul_one]; linarith
  · have hsub : mismatchBallRing n M ℓ₀ P₀ k ⊆ (thetaTotal n M).erase P₀ := fun P hP ↦ by
      obtain ⟨hPl, hdist⟩ := mem_mismatchBallRing_iff.mp hP
      refine Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, thetaAtLevel_subset_thetaTotal h₀ hPl⟩
      rw [hEq, partMaxMismatch_eq_zero_iff.mpr rfl] at hdist; omega
    rw [max_comm]; exact integral_sbmPosterior_le_of_nat_discrepancy_ge hπ
      (thetaAtLevel_subset_thetaTotal h₀ hP₀) hsub p q fun P hP ↦ by
      obtain ⟨hPl, hdist⟩ := mem_mismatchBallRing_iff.mp hP
      simpa only [hdist] using card_sameToDiff_union_diffToSame_ge_of_partMaxMismatch hM h₀ hP₀ hPl

/-- Expected posterior mass upper bound on the mismatch exterior set $W_{n,\ell_0,k_0}(P_0)$. -/
theorem integral_sbmPosterior_mismatchExterior_le (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m)
    (hπ : IsPositivePriorOn (thetaTotal n M) π) (h₀ : ℓ₀ ∈ activeLevels n M)
    (hP₀ : P₀ ∈ thetaAtLevel n M ℓ₀) (p q : unitInterval) (k₀ : ℕ) :
    ∫ G, sbmPosterior π p q (mismatchExterior n M ℓ₀ P₀ k₀ : Set _) G ∂(sbmMeasure p q P₀) ≤
      ∑ k ∈ Finset.Icc k₀ (maxClassSize M ℓ₀ h₀ / 2),
        2 * max ((mismatchBallRing n M ℓ₀ P₀ k).card : ℝ)
            ((∑ P ∈ mismatchBallRing n M ℓ₀ P₀ k, π P) / π P₀) *
          bernoulliHellingerAffinity p q ^ (2 * k * (minClassSize M ℓ₀ h₀ - k)) := by
  have hdisj : ((Finset.Icc k₀ (maxClassSize M ℓ₀ h₀ / 2) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun k ↦ (mismatchBallRing n M ℓ₀ P₀ k : Set (Finpartition (Finset.univ : Finset (Fin n)))) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_coe.mpr (disjoint_mismatchBallRing hne)
  have hpt : ∀ G, sbmPosterior π p q (mismatchExterior n M ℓ₀ P₀ k₀ : Set _) G =
      ∑ k ∈ Finset.Icc k₀ (maxClassSize M ℓ₀ h₀ / 2),
        sbmPosterior π p q (mismatchBallRing n M ℓ₀ P₀ k : Set _) G := fun G ↦ by
    rw [mismatchExterior_eq_biUnion hM h₀ hP₀, Finset.coe_biUnion]
    exact sbmPosterior_biUnion _ _ hdisj π p q G
  simp_rw [hpt]; rw [integral_sbmMeasure_finset_sum]; exact Finset.sum_le_sum fun k _ ↦
    integral_sbmPosterior_mismatchBallRing_le hM hπ h₀ hP₀ p q k

/-- Expected posterior mass upper bound on the Hamming ring of radius $m \ge 1$ around $P_0$. -/
theorem integral_sbmPosterior_hammingRing_le (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m)
    (hπ : IsPositivePriorOn (thetaTotal n M) π) (h₀ : ℓ₀ ∈ activeLevels n M)
    (hP₀ : P₀ ∈ thetaAtLevel n M ℓ₀) (p q : unitInterval) {m : ℕ} (hm : 1 ≤ m) :
    ∫ G, sbmPosterior π p q (hammingRing n M ℓ₀ P₀ m : Set _) G ∂(sbmMeasure p q P₀) ≤
      2 * max ((hammingRing n M ℓ₀ P₀ m).card : ℝ)
          ((∑ P ∈ hammingRing n M ℓ₀ P₀ m, π P) / π P₀) *
        bernoulliHellingerAffinity p q ^ ((2 / 3 : ℝ) * (minClassSize M ℓ₀ h₀ : ℝ) * (m : ℝ)) := by
  have hsub : hammingRing n M ℓ₀ P₀ m ⊆ (thetaTotal n M).erase P₀ := fun P hP ↦ by
    obtain ⟨hPl, hdist⟩ := mem_hammingRing_iff.mp hP
    refine Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, thetaAtLevel_subset_thetaTotal h₀ hPl⟩
    rw [hEq, partHammingDist_self] at hdist; omega
  rw [max_comm]; refine integral_sbmPosterior_le_of_nonneg_discrepancy_ge hπ
    (thetaAtLevel_subset_thetaTotal h₀ hP₀) hsub p q (by positivity) fun P hP ↦ ?_
  obtain ⟨hPl, hdist⟩ := mem_hammingRing_iff.mp hP
  have hreal : ((2 * minClassSize M ℓ₀ h₀ * m : ℕ) : ℝ) ≤
      ((3 * (sameToDiffPairs P₀ P ∪ diffToSamePairs P₀ P).card : ℕ) : ℝ) := mod_cast
    (hdist ▸ two_mul_minClassSize_mul_partHammingDist_le_three_mul_discrepancy hM h₀ hP₀ hPl)
  push_cast at hreal; linarith
private lemma factorial_eq_prod_Icc (N : ℕ) : N.factorial = ∏ j ∈ Finset.Icc 1 N, j := by
  induction N with | zero => simp | succ k ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by ext; simp; omega,
      Finset.prod_insert (by simp), ← ih, Nat.factorial_succ]

/-- Factorial dominance: $2 (\ell - 1)^{\ell(\ell - 1)} \le (\ell(\ell - 1))!$ for $\ell \ge 2$. -/
theorem two_mul_pow_le_factorial_mul_pred {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    2 * (ℓ - 1) ^ (ℓ * (ℓ - 1)) ≤ (ℓ * (ℓ - 1)).factorial := by
  rcases (by omega : ℓ = 2 ∨ ℓ = 3 ∨ 4 ≤ ℓ) with rfl | rfl | hℓ4 <;> try decide
  set N := ℓ * (ℓ - 1); let f : ℕ → ℕ := fun j ↦ j * (N + 1 - j)
  have hN12 : 12 ≤ N := (by decide : 12 ≤ 4 * 3).trans (Nat.mul_le_mul hℓ4 (by omega))
  have hrev : ∏ j ∈ Finset.Icc 1 N, (N + 1 - j) = ∏ j ∈ Finset.Icc 1 N, j :=
    Finset.prod_bij (fun j _ ↦ N + 1 - j) (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
      (fun i hi j hj heq ↦ by rw [Finset.mem_Icc] at hi hj; omega)
      (fun j hj ↦ ⟨N + 1 - j, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega),
        by rw [Finset.mem_Icc] at hj; omega⟩) (fun _ _ ↦ rfl)
  have hsq_eq : N.factorial ^ 2 = ∏ j ∈ Finset.Icc 1 N, f j := by
    rw [sq, factorial_eq_prod_Icc N]; nth_rw 2 [← hrev]; rw [← Finset.prod_mul_distrib]
  have hN_decomp : (ℓ - 1) ^ 2 + (ℓ - 1) = N := by
    dsimp only [N]; zify [show 1 ≤ ℓ by omega]; ring
  have h2 : 2 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  let S₁ := (Finset.Icc 1 N).erase 2
  have hN1 : N - 1 ∈ S₁ := Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hf2 : 2 * (ℓ - 1) ^ 2 ≤ f 2 := Nat.mul_le_mul_left 2 (by omega)
  have hfN1 : 2 * (ℓ - 1) ^ 2 ≤ f (N - 1) := by
    dsimp only [f]; rw [show N + 1 - (N - 1) = 2 by omega, mul_comm (N - 1) 2]; exact hf2
  have hprod_S : ((ℓ - 1) ^ 2) ^ (N - 2) ≤ ∏ j ∈ S₁.erase (N - 1), f j := by
    rw [← show (S₁.erase (N - 1)).card = N - 2 by
      rw [Finset.card_erase_of_mem hN1, Finset.card_erase_of_mem h2, Nat.card_Icc]; omega,
      ← Finset.prod_const]; refine Finset.prod_le_prod fun j hj ↦ ?_
    obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))
    have hj_eq : f j = (j - 1 + 1) * (N - j + 1) := by dsimp only [f]; congr 1 <;> omega
    have : (j - 1 + 1) * (N - j + 1) = (j - 1 + (N - j) + 1) + (j - 1) * (N - j) := by ring
    omega
  refine (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp ?_
  rw [hsq_eq, ← Finset.mul_prod_erase _ _ h2, ← Finset.mul_prod_erase S₁ f hN1]
  exact (show (2 * (ℓ - 1) ^ N) ^ 2 = (2 * (ℓ - 1) ^ 2) * ((2 * (ℓ - 1) ^ 2) *
      ((ℓ - 1) ^ 2) ^ (N - 2)) by
    conv_lhs => rw [show N = (N - 2) + 2 by omega]
    ring).trans_le (Nat.mul_le_mul hf2 (Nat.mul_le_mul hfN1 hprod_S))
private lemma affinity_pow_mul_eq_rpow_pow (p q : unitInterval) {M₀ k : ℕ}
    (hM₀ : 1 ≤ M₀) (hk : 1 ≤ k) (Δ : ℕ) : bernoulliHellingerAffinity p q ^ (k * Δ) =
      (bernoulliHellingerAffinity p q ^ ((Δ : ℝ) / (M₀ : ℝ))) ^ (M₀ * k) := by
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ; · simp
  have hM₀_pos : (0 : ℝ) < M₀ := mod_cast hM₀
  rcases (bernoulliHellingerAffinity_nonneg p q).eq_or_lt with h0 | hpos
  · rw [← h0, zero_pow (Nat.mul_ne_zero (by omega) hΔ.ne'),
      Real.zero_rpow (div_pos (mod_cast hΔ) hM₀_pos).ne', zero_pow (by positivity)]
  · rw [← Real.rpow_natCast (_ ^ _) (M₀ * k), ← Real.rpow_mul hpos.le,
      show (Δ : ℝ) / (M₀ : ℝ) * ((M₀ * k : ℕ) : ℝ) = ((k * Δ : ℕ) : ℝ) by
        push_cast; field_simp [hM₀_pos.ne'], Real.rpow_natCast]

/-- Sharp punctured-level posterior contraction bound under `IsHalfBalancedBlockSizes`. -/
theorem integral_sbmPosterior_erase_le_sharp (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m)
    (hbal : IsHalfBalancedBlockSizes n M) (hπ : IsPositivePriorOn (thetaTotal n M) π)
    (h₀ : ℓ₀ ∈ activeLevels n M) (hℓ₀ : 1 < ℓ₀) (hP₀ : P₀ ∈ thetaAtLevel n M ℓ₀)
    {K : ℝ} (hK : ∀ P ∈ thetaAtLevel n M ℓ₀, ∀ Q ∈ thetaAtLevel n M ℓ₀, π P / π Q ≤ K)
    (p q : unitInterval) :
    let B := 2 * (n : ℝ) * bernoulliHellingerAffinity p q ^
      (((2 * minClassSize M ℓ₀ h₀ - maxClassSize M ℓ₀ h₀ : ℕ) : ℝ) / ((ℓ₀ * (ℓ₀ - 1) : ℕ) : ℝ))
    ∫ G, sbmPosterior π p q ((thetaAtLevel n M ℓ₀).erase P₀ : Set _) G ∂(sbmMeasure p q P₀) ≤
      K * B ^ (ℓ₀ * (ℓ₀ - 1)) * Real.exp (((ℓ₀ - 1 : ℕ) : ℝ) * B) := by
  intro B; set M₀ := ℓ₀ * (ℓ₀ - 1); set mMin := minClassSize M ℓ₀ h₀
  set mMax := maxClassSize M ℓ₀ h₀; set Δ := 2 * mMin - mMax; set X := ((ℓ₀ - 1 : ℕ) : ℝ) * B
  have hM₀_pos : 1 ≤ M₀ := le_trans (by decide : 1 ≤ 2 * 1) (Nat.mul_le_mul hℓ₀ (by omega))
  have hπ0_pos := (isPositivePriorOn_iff.mp hπ).1 P₀ (thetaAtLevel_subset_thetaTotal h₀ hP₀)
  have hK1 : 1 ≤ K := by simpa [div_self hπ0_pos.ne'] using hK P₀ hP₀ P₀ hP₀
  have hK_nn : 0 ≤ K := zero_le_one.trans hK1
  have hB_nn : 0 ≤ B :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (bernoulliHellingerAffinity_nonneg p q) _)
  have hX_nn : 0 ≤ X := mul_nonneg (Nat.cast_nonneg _) hB_nn
  rw [isHalfBalancedBlockSizes_def] at hbal; have hbal₀ := hbal ℓ₀ h₀
  rw [← mismatchExterior_one_eq_erase M ℓ₀ P₀]
  refine (integral_sbmPosterior_mismatchExterior_le hM hπ h₀ hP₀ p q 1).trans ?_
  have hterm : ∀ k ∈ Finset.Icc 1 (mMax / 2),
      2 * max ((mismatchBallRing n M ℓ₀ P₀ k).card : ℝ)
          ((∑ P ∈ mismatchBallRing n M ℓ₀ P₀ k, π P) / π P₀) *
        bernoulliHellingerAffinity p q ^ (2 * k * (mMin - k)) ≤
      2 * K * (X ^ M₀ / (M₀.factorial : ℝ)) *
        (X ^ (M₀ * (k - 1)) / ((M₀ * (k - 1)).factorial : ℝ)) := fun k hkIcc ↦ by
    obtain ⟨hk1, hk_half⟩ := Finset.mem_Icc.mp hkIcc
    set V := mismatchBallRing n M ℓ₀ P₀ k; set ρ := bernoulliHellingerAffinity p q
    have hmax_le : max (V.card : ℝ) ((∑ P ∈ V, π P) / π P₀) ≤ K * (V.card : ℝ) := by
      refine max_le (le_mul_of_one_le_left (Nat.cast_nonneg _) hK1) ?_; rw [Finset.sum_div]
      exact (Finset.sum_le_sum fun P hP ↦ hK P (mem_mismatchBallRing_iff.mp hP).1 P₀ hP₀).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
    have hk_eq : M₀ + M₀ * (k - 1) = M₀ * k := match k, hk1 with | k + 1, _ => by simp; ring
    have hdvd : M₀.factorial * (M₀ * (k - 1)).factorial ∣ (M₀ * k).factorial :=
      hk_eq ▸ Nat.factorial_mul_factorial_dvd_factorial_add M₀ (M₀ * (k - 1))
    have hdesc : (n * (ℓ₀ - 1)).choose (M₀ * k) * (M₀ * k).factorial ≤ (n * (ℓ₀ - 1)) ^ (M₀ * k) :=
      (mul_comm _ _).trans_le (Nat.descFactorial_eq_factorial_mul_choose _ _ ▸
        Nat.descFactorial_le_pow _ _)
    have hpow2 : 2 ^ (k * ℓ₀ * (ℓ₀ - 1)) * (n * (ℓ₀ - 1)) ^ (M₀ * k) =
        (2 * (n * (ℓ₀ - 1))) ^ (M₀ * k) := by
      rw [show k * ℓ₀ * (ℓ₀ - 1) = M₀ * k by dsimp only [M₀]; ring, ← Nat.mul_pow]
    have hnat : V.card * (M₀.factorial * (M₀ * (k - 1)).factorial) ≤
        (2 * (n * (ℓ₀ - 1))) ^ (M₀ * k) :=
      (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.factorial_pos _) hdvd)).trans <|
        ((Nat.mul_le_mul_right _
            (card_mismatchBallRing_le_choose_of_le_minClassSize hM h₀ hP₀ (by omega))).trans_eq
          (mul_assoc _ _ _)).trans ((Nat.mul_le_mul_left _ hdesc).trans_eq hpow2)
    have hρ_le : ρ ^ (2 * k * (mMin - k)) ≤ (ρ ^ ((Δ : ℝ) / (M₀ : ℝ))) ^ (M₀ * k) := by
      rw [← affinity_pow_mul_eq_rpow_pow p q hM₀_pos hk1 Δ]
      exact pow_le_pow_of_le_one (bernoulliHellingerAffinity_nonneg p q)
        (bernoulliHellingerAffinity_le_one p q)
        ((Nat.mul_le_mul_left k (by dsimp only [Δ]; omega : Δ ≤ 2 * (mMin - k))).trans_eq (by ring))
    have hcard_X : (V.card : ℝ) * (ρ ^ ((Δ : ℝ) / (M₀ : ℝ))) ^ (M₀ * k) ≤ (X ^ M₀ /
        (M₀.factorial : ℝ)) * (X ^ (M₀ * (k - 1)) / ((M₀ * (k - 1)).factorial : ℝ)) := by
      rw [div_mul_div_comm, le_div_iff₀ (mul_pos (mod_cast Nat.factorial_pos M₀)
        (mod_cast Nat.factorial_pos _))]
      have hreal : (V.card : ℝ) * ((M₀.factorial : ℝ) * ((M₀ * (k - 1)).factorial : ℝ)) ≤
          (((2 * (n * (ℓ₀ - 1)) : ℕ) : ℝ) ^ (M₀ * k)) := mod_cast hnat
      refine (by ring : (V.card : ℝ) * (ρ ^ ((Δ : ℝ) / (M₀ : ℝ))) ^ (M₀ * k) *
          ((M₀.factorial : ℝ) * ((M₀ * (k - 1)).factorial : ℝ)) = (V.card : ℝ) *
            ((M₀.factorial : ℝ) * ((M₀ * (k - 1)).factorial : ℝ)) *
            (ρ ^ ((Δ : ℝ) / (M₀ : ℝ))) ^ (M₀ * k)).trans_le <|
        (mul_le_mul_of_nonneg_right hreal
          (pow_nonneg (Real.rpow_nonneg (bernoulliHellingerAffinity_nonneg p q) _) _)).trans_eq ?_
      rw [← mul_pow, show ((2 * (n * (ℓ₀ - 1)) : ℕ) : ℝ) * ρ ^ ((Δ : ℝ) / (M₀ : ℝ)) = X by
        push_cast; dsimp only [X, B, ρ]; ring, ← pow_add, hk_eq]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hmax_le zero_le_two) hρ_le
      (pow_nonneg (bernoulliHellingerAffinity_nonneg p q) _) (by positivity)).trans ?_
    rw [show 2 * (K * (V.card : ℝ)) * (ρ ^ ((Δ : ℝ) / (M₀ : ℝ))) ^ (M₀ * k) =
      (2 * K) * ((V.card : ℝ) * (ρ ^ ((Δ : ℝ) / (M₀ : ℝ))) ^ (M₀ * k)) by ring]
    exact (mul_le_mul_of_nonneg_left hcard_X (by positivity)).trans_eq (by ring)
  have hsum_exp : ∑ k ∈ Finset.Icc 1 (mMax / 2),
      X ^ (M₀ * (k - 1)) / ((M₀ * (k - 1)).factorial : ℝ) ≤ Real.exp X := by
    have hinj : Set.InjOn (fun k ↦ M₀ * (k - 1)) (Finset.Icc 1 (mMax / 2)) := fun k₁ h₁ k₂ h₂ h ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at h₁ h₂
      have := Nat.eq_of_mul_eq_mul_left hM₀_pos h; omega
    have hsub : (Finset.Icc 1 (mMax / 2)).image (fun k ↦ M₀ * (k - 1)) ⊆
        Finset.range (M₀ * (mMax / 2) + 1) := fun j hj ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj; exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.mul_le_mul_left M₀ (by have := (Finset.mem_Icc.mp hk).2; omega)))
    rw [← Finset.sum_image (f := fun j ↦ X ^ j / (j.factorial : ℝ)) hinj]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (Real.sum_le_exp_of_nonneg hX_nn _)
  have hfac_dom : 2 * ((ℓ₀ - 1 : ℕ) : ℝ) ^ M₀ / (M₀.factorial : ℝ) ≤ 1 := (div_le_one
    (mod_cast Nat.factorial_pos M₀)).mpr (mod_cast two_mul_pow_le_factorial_mul_pred hℓ₀)
  refine (Finset.sum_le_sum hterm).trans ?_; rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum_exp (by positivity)).trans ?_
  rw [show 2 * K * (X ^ M₀ / (M₀.factorial : ℝ)) * Real.exp X = K *
    (2 * ((ℓ₀ - 1 : ℕ) : ℝ) ^ M₀ / (M₀.factorial : ℝ)) * B ^ M₀ * Real.exp X by
      dsimp only [X]; rw [mul_pow]; ring]
  exact (by gcongr : _ ≤ K * 1 * B ^ M₀ * Real.exp X).trans_eq (by ring)

/-- Punctured-level posterior contraction bound with prefactor $2 K$. -/
theorem integral_sbmPosterior_erase_le (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m)
    (hbal : IsHalfBalancedBlockSizes n M) (hπ : IsPositivePriorOn (thetaTotal n M) π)
    (h₀ : ℓ₀ ∈ activeLevels n M) (hℓ₀ : 1 < ℓ₀) (hP₀ : P₀ ∈ thetaAtLevel n M ℓ₀)
    {K : ℝ} (hK : ∀ P ∈ thetaAtLevel n M ℓ₀, ∀ Q ∈ thetaAtLevel n M ℓ₀, π P / π Q ≤ K)
    (p q : unitInterval) :
    let B := 2 * (n : ℝ) * bernoulliHellingerAffinity p q ^
      (((2 * minClassSize M ℓ₀ h₀ - maxClassSize M ℓ₀ h₀ : ℕ) : ℝ) / ((ℓ₀ * (ℓ₀ - 1) : ℕ) : ℝ))
    ∫ G, sbmPosterior π p q ((thetaAtLevel n M ℓ₀).erase P₀ : Set _) G ∂(sbmMeasure p q P₀) ≤
      2 * K * B ^ (ℓ₀ * (ℓ₀ - 1)) * Real.exp (((ℓ₀ - 1 : ℕ) : ℝ) * B) := by
  intro B; have hsharp := integral_sbmPosterior_erase_le_sharp hM hbal hπ h₀ hℓ₀ hP₀ hK p q
  have hπ0_pos := (isPositivePriorOn_iff.mp hπ).1 P₀ (thetaAtLevel_subset_thetaTotal h₀ hP₀)
  have hK_nn : 0 ≤ K := zero_le_one.trans (by simpa [div_self hπ0_pos.ne'] using hK _ hP₀ _ hP₀)
  have hB_nn : 0 ≤ B :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (bernoulliHellingerAffinity_nonneg p q) _)
  dsimp only at hsharp; linarith [show 0 ≤ K * B ^ (ℓ₀ * (ℓ₀ - 1)) *
    Real.exp (((ℓ₀ - 1 : ℕ) : ℝ) * B) by positivity]

/-- Pointwise decomposition of the singleton posterior mass at `P₀ ∈ thetaAtLevel n M ℓ₀`. -/
theorem sbmPosterior_singleton_eq_one_sub (hπ : IsPositivePriorOn (thetaTotal n M) π)
    {p q : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) (hP₀ : P₀ ∈ thetaAtLevel n M ℓ₀) (G : SimpleGraph (Fin n)) :
    sbmPosterior π p q {P₀} G = 1 - sbmPosterior π p q (thetaAtLevel n M ℓ₀ : Set _)ᶜ G -
      sbmPosterior π p q ((thetaAtLevel n M ℓ₀).erase P₀ : Set _) G := by
  have htot := sbmPosterior_add_sdiff_thetaTotal_eq_one hπ hp0 hp1 hq0 hq1
    (thetaAtLevel n M ℓ₀ : Set _) G
  rw [← sbmPosterior_compl_eq_sdiff_thetaTotal hπ p q (thetaAtLevel n M ℓ₀ : Set _) G] at htot
  have hsplit : sbmPosterior π p q (thetaAtLevel n M ℓ₀ : Set _) G = sbmPosterior π p q {P₀} G +
      sbmPosterior π p q ((thetaAtLevel n M ℓ₀).erase P₀ : Set _) G := by
    conv_lhs => rw [← Finset.insert_erase hP₀, Finset.coe_insert, ← Set.singleton_union]
    exact sbmPosterior_union_of_disjoint (disjoint_singleton_left.mpr (notMem_erase P₀ _)) G
  linarith

/-- Expected singleton posterior lower bound under `sbmMeasure p q P₀`. -/
theorem one_sub_compl_sub_erase_le_integral_singleton (hπ : IsPositivePriorOn (thetaTotal n M) π)
    {p q : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) (hP₀ : P₀ ∈ thetaAtLevel n M ℓ₀) :
    1 - ∫ G, sbmPosterior π p q (thetaAtLevel n M ℓ₀ : Set _)ᶜ G ∂(sbmMeasure p q P₀) -
        ∫ G, sbmPosterior π p q ((thetaAtLevel n M ℓ₀).erase P₀ : Set _) G ∂(sbmMeasure p q P₀) ≤
      ∫ G, sbmPosterior π p q {P₀} G ∂(sbmMeasure p q P₀) := by
  simp_rw [sbmPosterior_singleton_eq_one_sub hπ hp0 hp1 hq0 hq1 hP₀]
  rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_sub Integrable.of_finite
    Integrable.of_finite, integral_const, probReal_univ, smul_eq_mul, mul_one]
end RingAndEraseBounds

section RegimeBounds
variable {n L ℓ₀ : ℕ} {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
  {P₀ : Finpartition (Finset.univ : Finset (Fin n))} {p q : unitInterval} {a b : ℝ}
private lemma balanced_exponent_lower_bound (hL : 2 ≤ L) (hℓ₀ : 2 ≤ ℓ₀)
    (h₀ : ℓ₀ ∈ activeLevels n (balancedClassSizes n L)) :
    (n : ℝ) / (4 * (ℓ₀ : ℝ) ^ 2 * ((ℓ₀ : ℝ) - 1)) ≤ ((2 * minClassSize (balancedClassSizes n L)
      ℓ₀ h₀ - maxClassSize (balancedClassSizes n L) ℓ₀ h₀ : ℕ) : ℝ) /
        ((ℓ₀ * (ℓ₀ - 1) : ℕ) : ℝ) := by
  have hbal := isHalfBalancedBlockSizes_balancedClassSizes n L hL
  rw [isHalfBalancedBlockSizes_def] at hbal; have hbal₀ := hbal ℓ₀ h₀
  have hgap := minClassSize_sub_half_maxClassSize_balancedClassSizes hL h₀
  have hℓ_pos : (0 : ℝ) < ℓ₀ := Nat.cast_pos.mpr (by omega)
  have hℓ1_pos : (0 : ℝ) < (ℓ₀ : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ ℓ₀ from mod_cast hℓ₀]
  have h48 : (n : ℝ) / (4 * (ℓ₀ : ℝ)) = 2 * ((n : ℝ) / (8 * (ℓ₀ : ℝ))) := by
    field_simp [hℓ_pos.ne']; ring
  rw [Nat.cast_sub hbal₀, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ ℓ₀), Nat.cast_one]
  exact (by field_simp [hℓ_pos.ne', hℓ1_pos.ne'] : (n : ℝ) / (4 * (ℓ₀ : ℝ) ^ 2 * ((ℓ₀ : ℝ) - 1)) =
    ((n : ℝ) / (4 * (ℓ₀ : ℝ))) / ((ℓ₀ : ℝ) * ((ℓ₀ : ℝ) - 1))).trans_le
    (div_le_div_of_nonneg_right (by linarith) (mul_pos hℓ_pos hℓ1_pos).le)
private lemma integral_erase_balanced_le_of_B_le {β : ℝ} (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀)
    (hcond : 8 * (L : ℝ) ^ 2 * ((L : ℝ) - 1) * Real.log (2 * (n : ℝ)) ≤ (n : ℝ) * β)
    (hB : 2 ≤ ℓ₀ → ∀ h₀' : ℓ₀ ∈ activeLevels n (balancedClassSizes n L),
      2 * (n : ℝ) * bernoulliHellingerAffinity p q ^ (((2 * minClassSize (balancedClassSizes n L)
        ℓ₀ h₀' - maxClassSize (balancedClassSizes n L) ℓ₀ h₀' : ℕ) : ℝ) /
          ((ℓ₀ * (ℓ₀ - 1) : ℕ) : ℝ)) ≤
        Real.exp (Real.log (2 * (n : ℝ)) - (n : ℝ) * β / (4 * (ℓ₀ : ℝ) ^ 2 * ((ℓ₀ : ℝ) - 1)))) :
    ∫ G, sbmPosterior π p q ((thetaAtLevel n (balancedClassSizes n L) ℓ₀).erase P₀ : Set _) G
        ∂(sbmMeasure p q P₀) ≤ √(Real.exp 1) * Real.exp (-(n : ℝ) * β / (8 * (L : ℝ))) := by
  have h₀' : ℓ₀ ∈ activeLevels n (balancedClassSizes n L) :=
    activeLevels_balancedClassSizes_eq (by omega) hLn ▸ h₀
  obtain ⟨hℓ1, hℓL⟩ := Finset.mem_Icc.mp h₀; rcases eq_or_lt_of_le hℓ1 with rfl | hℓ2
  · rw [thetaAtLevel_one_eq_singleton (fun _ _ ↦ isClassSizeVector_of_mem_balancedClassSizes) h₀'
      hP₀, Finset.erase_singleton, Finset.coe_empty]
    simp only [sbmPosterior_empty, integral_zero]; positivity
  · have herase := integral_sbmPosterior_erase_le_sharp
      (fun _ _ ↦ isClassSizeVector_of_mem_balancedClassSizes)
      (isHalfBalancedBlockSizes_balancedClassSizes n L hL) hπ.isPositivePriorOn h₀' hℓ2 hP₀
      (fun _ hP _ hQ ↦ hπ.div_le_one_on_level h₀' hP hQ) p q
    dsimp only at herase; rw [one_mul] at herase
    set B := 2 * (n : ℝ) * bernoulliHellingerAffinity p q ^ (((2 * minClassSize
      (balancedClassSizes n L) ℓ₀ h₀' - maxClassSize (balancedClassSizes n L) ℓ₀ h₀' : ℕ) : ℝ) /
        ((ℓ₀ * (ℓ₀ - 1) : ℕ) : ℝ))
    have hB_nn : 0 ≤ B :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (bernoulliHellingerAffinity_nonneg p q) _)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by nlinarith)
    have hlog2n_pos : 0 < Real.log (2 * (n : ℝ)) :=
      Real.log_pos (by linarith [show (16 : ℝ) ≤ n from mod_cast (by nlinarith : 16 ≤ n)])
    have hℓ_pos : (0 : ℝ) < ℓ₀ := Nat.cast_pos.mpr (by omega)
    have hℓL_real : (ℓ₀ : ℝ) ≤ L := mod_cast hℓL
    have hℓ1_pos : 0 < (ℓ₀ : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ ℓ₀ from mod_cast hℓ2]
    set D := (ℓ₀ : ℝ) ^ 2 * ((ℓ₀ : ℝ) - 1); have hD_pos : 0 < D := by positivity
    have hcond_ℓ : 8 * D * Real.log (2 * (n : ℝ)) ≤ (n : ℝ) * β := by
      have hpoly := mul_le_mul (pow_le_pow_left₀ hℓ_pos.le hℓL_real 2)
        (by linarith : (ℓ₀ : ℝ) - 1 ≤ (L : ℝ) - 1) hℓ1_pos.le (by positivity)
      linarith [mul_le_mul_of_nonneg_right hpoly hlog2n_pos.le]
    have hlog_le : Real.log (2 * (n : ℝ)) ≤ (n : ℝ) * β / (8 * D) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hB_exp1 : B ≤ Real.exp (-((n : ℝ) * β / (8 * D))) := (hB hℓ2 h₀').trans <|
      Real.exp_le_exp.mpr (by linarith [show (n : ℝ) * β / (4 * (ℓ₀ : ℝ) ^ 2 * ((ℓ₀ : ℝ) - 1)) =
        2 * ((n : ℝ) * β / (8 * D)) by dsimp only [D]; field_simp [hℓ_pos.ne', hℓ1_pos.ne']; ring])
    have hB_pow : B ^ (ℓ₀ * (ℓ₀ - 1)) ≤ Real.exp (-(n : ℝ) * β / (8 * (L : ℝ))) := by
      refine (pow_le_pow_left₀ hB_nn hB_exp1 _).trans ?_
      rw [← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ₀), Nat.cast_one]
      refine Real.exp_le_exp.mpr ?_; rw [show (ℓ₀ : ℝ) * ((ℓ₀ : ℝ) - 1) * -((n : ℝ) * β / (8 * D)) =
        -((n : ℝ) * β / (8 * (ℓ₀ : ℝ))) by dsimp only [D]; field_simp [hℓ_pos.ne', hℓ1_pos.ne']]
      have hdiv := div_le_div_of_nonneg_left (le_trans (by positivity) hcond_ℓ) (by positivity)
        (by linarith : 8 * (ℓ₀ : ℝ) ≤ 8 * (L : ℝ))
      linarith [show -(n : ℝ) * β / (8 * (L : ℝ)) = -((n : ℝ) * β / (8 * (L : ℝ))) by ring]
    have hB_inv : B ≤ 1 / (2 * (n : ℝ)) := (hB_exp1.trans (Real.exp_le_exp.mpr
      (by linarith : -((n : ℝ) * β / (8 * D)) ≤ -Real.log (2 * (n : ℝ))))).trans_eq
        (by rw [Real.exp_neg, Real.exp_log (by positivity), one_div])
    have hℓn : ((ℓ₀ - 1 : ℕ) : ℝ) ≤ (n : ℝ) := mod_cast (Nat.sub_le ℓ₀ 1).trans (by nlinarith)
    have hexp_half : Real.exp (((ℓ₀ - 1 : ℕ) : ℝ) * B) ≤ √(Real.exp 1) := by
      conv_rhs => rw [show (1 : ℝ) = (1 / 2 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.exp_add, ← sq,
        Real.sqrt_sq (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr
        ((mul_le_mul hℓn hB_inv hB_nn hn_pos.le).trans_eq (by field_simp [hn_pos.ne']))
    exact herase.trans ((mul_le_mul hB_pow hexp_half (Real.exp_pos _).le
      (Real.exp_pos _).le).trans_eq (mul_comm _ _))
private lemma twelve_mul_sq_log_le_eight_mul_pred_log_two_mul (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n) :
    12 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤
      8 * (L : ℝ) ^ 2 * ((L : ℝ) - 1) * Real.log (2 * (n : ℝ)) := by
  have hL_real : (2 : ℝ) ≤ L := mod_cast hL
  have h2logL : 2 * Real.log (L : ℝ) ≤ Real.log (2 * (n : ℝ)) := by
    rw [← show Real.log ((L : ℝ) ^ 2) = 2 * Real.log (L : ℝ) by rw [Real.log_pow]; ring]
    exact Real.log_le_log (by positivity)
      (by linarith [show (4 : ℝ) * (L : ℝ) ^ 2 ≤ n from mod_cast hLn, sq_nonneg (L : ℝ)])
  have hlogL_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by linarith)
  exact (by nlinarith : 12 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤ 8 * (L : ℝ) ^ 2 * 1 *
    (2 * Real.log (L : ℝ))).trans (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith)
      (by positivity)) h2logL (by positivity) (mul_nonneg (by positivity) (by linarith)))

/-- Sharp dense-regime punctured posterior bound $\sqrt{e} \exp(-n b / (8 L))$. -/
theorem integral_sbmPosterior_erase_dense_le_sharp (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀)
    (hρ : 0 < bernoulliHellingerAffinity p q) (hb : b = -Real.log (bernoulliHellingerAffinity p q))
    (hcond : 8 * (L : ℝ) ^ 2 * ((L : ℝ) - 1) * Real.log (2 * (n : ℝ)) ≤ (n : ℝ) * b) :
    ∫ G, sbmPosterior π p q ((thetaAtLevel n (balancedClassSizes n L) ℓ₀).erase P₀ : Set _) G
        ∂(sbmMeasure p q P₀) ≤ √(Real.exp 1) * Real.exp (-(n : ℝ) * b / (8 * (L : ℝ))) := by
  refine integral_erase_balanced_le_of_B_le hL hLn hπ h₀ hP₀ hcond fun hℓ2 h₀' ↦ ?_
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := mul_pos two_pos (Nat.cast_pos.mpr (by nlinarith))
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hρ
    (bernoulliHellingerAffinity_le_one p q) (balanced_exponent_lower_bound hL hℓ2 h₀'))
    h2n_pos.le).trans_eq ?_
  conv_lhs => rw [← Real.exp_log h2n_pos, Real.rpow_def_of_pos hρ, ← Real.exp_add]
  congr 1; rw [show Real.log (bernoulliHellingerAffinity p q) = -b by linarith]; ring

/-- Dense-regime punctured posterior bound $2 \sqrt{e} \exp(-n b / (8 L))$. -/
theorem integral_sbmPosterior_erase_dense_le (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀)
    (hρ : 0 < bernoulliHellingerAffinity p q) (hb : b = -Real.log (bernoulliHellingerAffinity p q))
    (hcond : 8 * (L : ℝ) ^ 2 * ((L : ℝ) - 1) * Real.log (2 * (n : ℝ)) ≤ (n : ℝ) * b) :
    ∫ G, sbmPosterior π p q ((thetaAtLevel n (balancedClassSizes n L) ℓ₀).erase P₀ : Set _) G
        ∂(sbmMeasure p q P₀) ≤ 2 * √(Real.exp 1) * Real.exp (-(n : ℝ) * b / (8 * (L : ℝ))) := by
  linarith [integral_sbmPosterior_erase_dense_le_sharp hL hLn hπ h₀ hP₀ hρ hb hcond,
    show 0 ≤ √(Real.exp 1) * Real.exp (-(n : ℝ) * b / (8 * (L : ℝ))) by positivity]

/-- Sharp dense-regime singleton posterior lower bound at `P₀`. -/
theorem integral_sbmPosterior_singleton_dense_ge_sharp (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hb : b = -Real.log (bernoulliHellingerAffinity p q))
    (hcond : 8 * (L : ℝ) ^ 2 * ((L : ℝ) - 1) * Real.log (2 * (n : ℝ)) ≤ (n : ℝ) * b) :
    1 - (L : ℝ) * Real.exp (-b * (n : ℝ) ^ 2 / (12 * (L : ℝ) ^ 2)) -
        √(Real.exp 1) * Real.exp (-(n : ℝ) * b / (8 * (L : ℝ))) ≤
      ∫ G, sbmPosterior π p q {P₀} G ∂(sbmMeasure p q P₀) := by
  have hρ := bernoulliHellingerAffinity_pos hp0 hq0
  linarith [integral_sbmPosterior_compl_dense_le hL hLn hπ h₀ hP₀ hρ hb
      ((twelve_mul_sq_log_le_eight_mul_pred_log_two_mul hL hLn).trans hcond),
    integral_sbmPosterior_erase_dense_le_sharp hL hLn hπ h₀ hP₀ hρ hb hcond,
    one_sub_compl_sub_erase_le_integral_singleton hπ.isPositivePriorOn hp0 hp1 hq0 hq1 hP₀]

/-- Dense-regime singleton posterior lower bound at `P₀`. -/
theorem integral_sbmPosterior_singleton_dense_ge (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hb : b = -Real.log (bernoulliHellingerAffinity p q))
    (hcond : 8 * (L : ℝ) ^ 2 * ((L : ℝ) - 1) * Real.log (2 * (n : ℝ)) ≤ (n : ℝ) * b) :
    1 - (L : ℝ) * Real.exp (-b * (n : ℝ) ^ 2 / (12 * (L : ℝ) ^ 2)) -
        2 * √(Real.exp 1) * Real.exp (-(n : ℝ) * b / (8 * (L : ℝ))) ≤
      ∫ G, sbmPosterior π p q {P₀} G ∂(sbmMeasure p q P₀) := by
  have := integral_sbmPosterior_singleton_dense_ge_sharp hL hLn hπ h₀ hP₀ hp0 hp1 hq0 hq1 hb hcond
  linarith [show 0 ≤ √(Real.exp 1) * Real.exp (-(n : ℝ) * b / (8 * (L : ℝ))) by positivity]

private lemma ch_conditions_of_forty_eight_le (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hp0 : 0 < (p : ℝ)) (hq0 : 0 < (q : ℝ)) (hp : (p : ℝ) = a * Real.log (n : ℝ) / (n : ℝ))
    (hq : (q : ℝ) = b * Real.log (n : ℝ) / (n : ℝ))
    (hcond : 48 * (L : ℝ) ^ 2 * ((L : ℝ) - 1) ≤ (√a - √b) ^ 2) :
    0 ≤ a ∧ 0 ≤ b ∧ 48 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤ (√a - √b) ^ 2 * Real.log (n : ℝ) ∧
      32 * (L : ℝ) ^ 2 * ((L : ℝ) - 1) * (Real.log (2 * (n : ℝ)) / Real.log (n : ℝ)) ≤
        (√a - √b) ^ 2 := by
  have hn16 : 16 ≤ n := by nlinarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (mod_cast (by omega : 1 < n))
  have hdn := div_pos hlogn_pos hn_pos
  have ha : 0 ≤ a := (pos_of_mul_pos_left (by rwa [← mul_div_assoc, ← hp]) hdn.le).le
  have hb : 0 ≤ b := (pos_of_mul_pos_left (by rwa [← mul_div_assoc, ← hq]) hdn.le).le
  have hL_real : (2 : ℝ) ≤ L := mod_cast hL
  have hlog_ratio : Real.log (2 * (n : ℝ)) / Real.log (n : ℝ) ≤ 3 / 2 := by
    rw [div_le_iff₀ hlogn_pos]
    have h2 : 2 * Real.log (2 * (n : ℝ)) = Real.log ((2 * (n : ℝ)) ^ 2) := by
      rw [Real.log_pow]; ring
    have h3 : 3 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 3) := by rw [Real.log_pow]; ring
    have hpow : (2 * (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 3 := by
      nlinarith [show (16 : ℝ) ≤ n from mod_cast hn16]
    linarith [Real.log_le_log (by positivity) hpow]
  refine ⟨ha, hb, mul_le_mul (by nlinarith) (Real.log_le_log (by positivity)
    (mod_cast (by nlinarith : L ≤ n))) (Real.log_nonneg (by linarith)) (sq_nonneg _), ?_⟩
  linarith [mul_le_mul_of_nonneg_left hlog_ratio (a := 32 * (L : ℝ) ^ 2 * ((L : ℝ) - 1))
    (mul_nonneg (by positivity) (by linarith))]

/-- Sharp Chernoff–Hellinger punctured posterior bound. -/
theorem integral_sbmPosterior_erase_ch_le_sharp (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : (p : ℝ) = a * Real.log (n : ℝ) / (n : ℝ)) (hq : (q : ℝ) = b * Real.log (n : ℝ) / (n : ℝ))
    (hab : a * b * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√a - √b) ^ 2)
    (hcond : 32 * (L : ℝ) ^ 2 * ((L : ℝ) - 1) * (Real.log (2 * (n : ℝ)) / Real.log (n : ℝ)) ≤
      (√a - √b) ^ 2) :
    ∫ G, sbmPosterior π p q ((thetaAtLevel n (balancedClassSizes n L) ℓ₀).erase P₀ : Set _) G
        ∂(sbmMeasure p q P₀) ≤ √(Real.exp 1) * (n : ℝ) ^ (-(√a - √b) ^ 2 / (32 * (L : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by nlinarith)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (mod_cast (by nlinarith : 1 < n))
  let β : ℝ := (√a - √b) ^ 2 * Real.log (n : ℝ) / (4 * (n : ℝ))
  have hcond_β : 8 * (L : ℝ) ^ 2 * ((L : ℝ) - 1) * Real.log (2 * (n : ℝ)) ≤ (n : ℝ) * β := by
    rw [show (n : ℝ) * β = (√a - √b) ^ 2 * Real.log (n : ℝ) / 4 by
      dsimp only [β]; field_simp [hn_pos.ne'], le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    have hmul := mul_le_mul_of_nonneg_right hcond hlogn_pos.le
    rw [mul_assoc, div_mul_cancel₀ _ hlogn_pos.ne'] at hmul; linarith
  refine (integral_erase_balanced_le_of_B_le hL hLn hπ h₀ hP₀ hcond_β fun hℓ2 h₀' ↦ ?_).trans_eq ?_
  · let E : ℝ := ((2 * minClassSize (balancedClassSizes n L) ℓ₀ h₀' -
        maxClassSize (balancedClassSizes n L) ℓ₀ h₀' : ℕ) : ℝ) / ((ℓ₀ * (ℓ₀ - 1) : ℕ) : ℝ)
    have hE_ge := balanced_exponent_lower_bound hL hℓ2 h₀'
    have hℓ_pos : (0 : ℝ) < ℓ₀ := Nat.cast_pos.mpr (by omega)
    have hℓ1_pos : (0 : ℝ) < (ℓ₀ : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ ℓ₀ from mod_cast hℓ2]
    have hE_nn : 0 ≤ E := le_trans (by positivity) hE_ge
    have hD_ge : (1 / 4 : ℝ) * (√a - √b) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) ≤
        (1 / 2 : ℝ) * (√(p : ℝ) - √(q : ℝ)) ^ 2 - (p : ℝ) * (q : ℝ) / 4 := by
      rw [show (√(p : ℝ) - √(q : ℝ)) ^ 2 = (√a - √b) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) by
          rw [hp, hq, mul_div_assoc, mul_div_assoc, Real.sqrt_mul ha, Real.sqrt_mul hb, ← sub_mul,
            mul_pow, Real.sq_sqrt (div_nonneg hlogn_pos.le hn_pos.le)],
        show (p : ℝ) * (q : ℝ) / 4 =
            (a * b * Real.log (n : ℝ) / (4 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ)) by
          rw [hp, hq]; field_simp [hn_pos.ne'], ← mul_assoc (1 / 2 : ℝ), ← sub_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hlogn_pos.le hn_pos.le)
    have hED_ge : (n : ℝ) * β / (4 * (ℓ₀ : ℝ) ^ 2 * ((ℓ₀ : ℝ) - 1)) ≤
        E * ((1 / 2 : ℝ) * (√(p : ℝ) - √(q : ℝ)) ^ 2 - (p : ℝ) * (q : ℝ) / 4) :=
      (by dsimp only [β]; field_simp [hn_pos.ne', hℓ_pos.ne', hℓ1_pos.ne'] :
        (n : ℝ) * β / (4 * (ℓ₀ : ℝ) ^ 2 * ((ℓ₀ : ℝ) - 1)) = ((n : ℝ) /
          (4 * (ℓ₀ : ℝ) ^ 2 * ((ℓ₀ : ℝ) - 1))) * ((1 / 4 : ℝ) * (√a - √b) ^ 2 *
            (Real.log (n : ℝ) / (n : ℝ)))).trans_le (mul_le_mul hE_ge hD_ge (by positivity) hE_nn)
    have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := mul_pos two_pos hn_pos
    refine (mul_le_mul_of_nonneg_left (bernoulliHellingerAffinity_rpow_le_exp_of_sq_sqrt p q
      hE_nn) h2n_pos.le).trans ?_; conv_lhs => rw [← Real.exp_log h2n_pos, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [show -E * ((1 / 2 : ℝ) * (√(p : ℝ) - √(q : ℝ)) ^ 2 -
      (p : ℝ) * (q : ℝ) / 4) = -(E * ((1 / 2 : ℝ) * (√(p : ℝ) - √(q : ℝ)) ^ 2 -
        (p : ℝ) * (q : ℝ) / 4)) by ring])
  · congr 1; have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
    rw [Real.rpow_def_of_pos hn_pos]; congr 1; dsimp only [β]
    field_simp [hn_pos.ne', hL_pos.ne']; ring

/-- Chernoff–Hellinger punctured posterior bound with prefactor $2 \sqrt{e}$. -/
theorem integral_sbmPosterior_erase_ch_le (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : (p : ℝ) = a * Real.log (n : ℝ) / (n : ℝ)) (hq : (q : ℝ) = b * Real.log (n : ℝ) / (n : ℝ))
    (hab : a * b * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√a - √b) ^ 2)
    (hcond : 32 * (L : ℝ) ^ 2 * ((L : ℝ) - 1) * (Real.log (2 * (n : ℝ)) / Real.log (n : ℝ)) ≤
      (√a - √b) ^ 2) :
    ∫ G, sbmPosterior π p q ((thetaAtLevel n (balancedClassSizes n L) ℓ₀).erase P₀ : Set _) G
        ∂(sbmMeasure p q P₀) ≤ 2 * √(Real.exp 1) * (n : ℝ) ^ (-(√a - √b) ^ 2 / (32 * (L : ℝ))) := by
  linarith [integral_sbmPosterior_erase_ch_le_sharp hL hLn hπ h₀ hP₀ ha hb hp hq hab hcond,
    show 0 ≤ √(Real.exp 1) * (n : ℝ) ^ (-(√a - √b) ^ 2 / (32 * (L : ℝ))) by positivity]

/-- Sharp Chernoff–Hellinger singleton posterior lower bound at `P₀`. -/
theorem integral_sbmPosterior_singleton_ch_ge_sharp (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hp : (p : ℝ) = a * Real.log (n : ℝ) / (n : ℝ))
    (hq : (q : ℝ) = b * Real.log (n : ℝ) / (n : ℝ))
    (hab : a * b * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√a - √b) ^ 2)
    (hcond : 48 * (L : ℝ) ^ 2 * ((L : ℝ) - 1) ≤ (√a - √b) ^ 2) :
    1 - (L : ℝ) * Real.exp (-(√a - √b) ^ 2 * (n : ℝ) * Real.log (n : ℝ) / (48 * (L : ℝ) ^ 2)) -
        √(Real.exp 1) * (n : ℝ) ^ (-(√a - √b) ^ 2 / (32 * (L : ℝ))) ≤
      ∫ G, sbmPosterior π p q {P₀} G ∂(sbmMeasure p q P₀) := by
  obtain ⟨ha, hb, hsel, hpt⟩ := ch_conditions_of_forty_eight_le hL hLn hp0 hq0 hp hq hcond
  linarith [integral_sbmPosterior_compl_ch_le hL hLn hπ h₀ hP₀ ha hb hp hq hab hsel,
    integral_sbmPosterior_erase_ch_le_sharp hL hLn hπ h₀ hP₀ ha hb hp hq hab hpt,
    one_sub_compl_sub_erase_le_integral_singleton hπ.isPositivePriorOn hp0 hp1 hq0 hq1 hP₀]

/-- Chernoff–Hellinger singleton posterior lower bound at `P₀`. -/
theorem integral_sbmPosterior_singleton_ch_ge (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hp : (p : ℝ) = a * Real.log (n : ℝ) / (n : ℝ))
    (hq : (q : ℝ) = b * Real.log (n : ℝ) / (n : ℝ))
    (hab : a * b * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√a - √b) ^ 2)
    (hcond : 48 * (L : ℝ) ^ 2 * ((L : ℝ) - 1) ≤ (√a - √b) ^ 2) :
    1 - (L : ℝ) * Real.exp (-(√a - √b) ^ 2 * (n : ℝ) * Real.log (n : ℝ) / (48 * (L : ℝ) ^ 2)) -
        2 * √(Real.exp 1) * (n : ℝ) ^ (-(√a - √b) ^ 2 / (32 * (L : ℝ))) ≤
      ∫ G, sbmPosterior π p q {P₀} G ∂(sbmMeasure p q P₀) := by
  linarith [
    integral_sbmPosterior_singleton_ch_ge_sharp hL hLn hπ h₀ hP₀ hp0 hp1 hq0 hq1 hp hq hab hcond,
    show 0 ≤ √(Real.exp 1) * (n : ℝ) ^ (-(√a - √b) ^ 2 / (32 * (L : ℝ))) by positivity]
end RegimeBounds

/-- Maximum a posteriori (MAP) partition estimator over `thetaTotal n M`. -/
noncomputable def sbmMapEstimator (n : ℕ) (M : ∀ ℓ, Finset (Fin ℓ → ℕ))
    (π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ) (p q : unitInterval)
    (G : SimpleGraph (Fin n)) : Finpartition (Finset.univ : Finset (Fin n)) := by
  classical exact if h : (thetaTotal n M).Nonempty then
    (Finset.exists_max_image (thetaTotal n M) (fun P ↦ sbmPosterior π p q {P} G) h).choose else ⊤

/-- Definitional unfolding of `sbmMapEstimator`. -/
theorem sbmMapEstimator_def (n : ℕ) (M : ∀ ℓ, Finset (Fin ℓ → ℕ))
    (π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ) (p q : unitInterval)
    (G : SimpleGraph (Fin n)) : sbmMapEstimator n M π p q G = (by classical exact
      if h : (thetaTotal n M).Nonempty then
        (Finset.exists_max_image (thetaTotal n M) (fun P ↦ sbmPosterior π p q {P} G) h).choose
      else ⊤) := by rfl

section MapBasic
variable {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}

/-- When `thetaTotal n M` is nonempty, `sbmMapEstimator n M π p q G` lies in `thetaTotal n M`. -/
theorem sbmMapEstimator_mem_thetaTotal (hne : (thetaTotal n M).Nonempty)
    (π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ) (p q : unitInterval)
    (G : SimpleGraph (Fin n)) : sbmMapEstimator n M π p q G ∈ thetaTotal n M := by
  classical simp only [sbmMapEstimator_def, hne, ↓reduceDIte]
  exact (Finset.exists_max_image _ (fun P ↦ sbmPosterior π p q {P} G) hne).choose_spec.1

/-- `sbmMapEstimator` maximizes singleton posterior mass over `thetaTotal n M`. -/
theorem le_sbmPosterior_sbmMapEstimator {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
    {p q : unitInterval} {P : Finpartition (Finset.univ : Finset (Fin n))} (hP : P ∈ thetaTotal n M)
    (G : SimpleGraph (Fin n)) :
    sbmPosterior π p q {P} G ≤ sbmPosterior π p q {sbmMapEstimator n M π p q G} G := by
  classical have hne : (thetaTotal n M).Nonempty := ⟨P, hP⟩
  simp only [sbmMapEstimator_def, hne, ↓reduceDIte]
  exact (Finset.exists_max_image _ (fun Q ↦ sbmPosterior π p q {Q} G) hne).choose_spec.2 P hP

/-- Deterministic exactness of `sbmMapEstimator` when `1 / 2 < sbmPosterior π p q {P₀} G`. -/
theorem sbmMapEstimator_eq_of_gt_half {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
    (hπ : ∀ P, 0 ≤ π P) {p q : unitInterval} {P₀ : Finpartition (Finset.univ : Finset (Fin n))}
    (hP₀ : P₀ ∈ thetaTotal n M) {G : SimpleGraph (Fin n)}
    (hgt : 1 / 2 < sbmPosterior π p q {P₀} G) : sbmMapEstimator n M π p q G = P₀ := by
  by_contra hne; linarith [le_sbmPosterior_sbmMapEstimator (π := π) (p := p) (q := q) hP₀ G,
    sbmPosterior_add_le_one_of_disjoint hπ p q (Set.disjoint_singleton.mpr hne) G]
end MapBasic

section MapAsymptotics
variable {L ℓ₀ : ℕ → ℕ} {p q : ℕ → unitInterval} {a b : ℕ → ℝ}
  {π : ∀ n, Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
  {P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))}

/-- Frequentist exact recovery of `sbmMapEstimator` from $P_{P_0}\Pi_n(\{P_0\} \mid G) \to 1$. -/
theorem recoversExactly_sbmMapEstimator_of_tendsto {M : ℕ → ∀ ℓ, Finset (Fin ℓ → ℕ)}
    (h : ∀ᶠ n in atTop, (∀ P, 0 ≤ π n P) ∧ P₀ n ∈ thetaTotal n (M n))
    (hpost : Tendsto (fun n ↦ ∫ G, sbmPosterior (π n) (p n) (q n) {P₀ n} G
      ∂(sbmMeasure (p n) (q n) (P₀ n))) atTop (𝓝 1)) :
    RecoversExactly p q P₀ (fun n ↦ sbmMapEstimator n (M n) (π n) (p n) (q n)) := by
  rw [recoversExactly_def]; let a' : ℕ → ℝ := fun n ↦
    1 - ∫ G, sbmPosterior (π n) (p n) (q n) {P₀ n} G ∂(sbmMeasure (p n) (q n) (P₀ n))
  have ha_lim : Tendsto (fun n ↦ 1 - a' n / (1 / 3 : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto a' atTop (𝓝 0) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpost
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (h0.div_const (1 / 3 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ha_lim tendsto_const_nhds
    (h.mono fun n ⟨hπ, hP₀⟩ ↦ ?_)
    (Eventually.of_forall fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  refine (prob_posterior_ge_one_sub_of_expectation_ge (sbmMeasure (p n) (q n) (P₀ n))
    (sbmPosterior (π n) (p n) (q n) {P₀ n}) (fun G ↦ (sbmPosterior_mem_Icc hπ _ _ _ G).2)
    (a := a' n) (r := (1 / 3 : ℝ)) (by norm_num) (by dsimp [a']; linarith)).trans
    (measureReal_mono fun G hG ↦ sbmMapEstimator_eq_of_gt_half hπ hP₀
      (by change 1 - (1 / 3 : ℝ) ≤ _ at hG; linarith))
private lemma tendsto_singleton_of_compl_zpow_and_erase_inv (L ℓ₀ : ℕ → ℕ)
    (h : ∀ᶠ n in atTop, 1 ≤ n ∧ 2 ≤ L n ∧
      IsPositivePriorOn (thetaTotal n (balancedClassSizes n (L n))) (π n) ∧
      P₀ n ∈ thetaAtLevel n (balancedClassSizes n (L n)) (ℓ₀ n) ∧
      0 < (p n : ℝ) ∧ (p n : ℝ) < 1 ∧ 0 < (q n : ℝ) ∧ (q n : ℝ) < 1 ∧
      ∫ G, sbmPosterior (π n) (p n) (q n)
          (thetaAtLevel n (balancedClassSizes n (L n)) (ℓ₀ n) : Set _)ᶜ G
          ∂(sbmMeasure (p n) (q n) (P₀ n)) ≤ (L n : ℝ) ^ ((1 : ℤ) - (n : ℤ)) ∧
      ∫ G, sbmPosterior (π n) (p n) (q n)
          ((thetaAtLevel n (balancedClassSizes n (L n)) (ℓ₀ n)).erase (P₀ n) : Set _) G
          ∂(sbmMeasure (p n) (q n) (P₀ n)) ≤ √(Real.exp 1) * (n : ℝ)⁻¹) :
    Tendsto (fun n ↦ ∫ G, sbmPosterior (π n) (p n) (q n) {P₀ n} G
      ∂(sbmMeasure (p n) (q n) (P₀ n))) atTop (𝓝 1) := by
  have hpow : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul 2
  have hinv : Tendsto (fun n : ℕ ↦ √(Real.exp 1) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa [mul_zero] using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      tendsto_natCast_atTop_atTop).const_mul √(Real.exp 1)
  have hlow : Tendsto (fun n : ℕ ↦ 1 - 2 * (1 / 2 : ℝ) ^ n - √(Real.exp 1) * (n : ℝ)⁻¹)
      atTop (𝓝 1) := by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (h.mono fun n ⟨hn1, hL2, hπ, hP₀, hp0, hp1, hq0, hq1, hc, he⟩ ↦ ?_)
    (h.mono fun n ⟨_, _, hπ, _⟩ ↦ (integral_mono Integrable.of_finite Integrable.of_finite
      fun G ↦ (sbmPosterior_mem_Icc hπ.nonneg _ _ _ G).2).trans_eq (by simp))
  have hzpow : (L n : ℝ) ^ ((1 : ℤ) - (n : ℤ)) ≤ 2 * (1 / 2 : ℝ) ^ n := by
    rw [show (1 : ℤ) - (n : ℤ) = -((n - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    refine (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ zero_le_two (mod_cast hL2) (n - 1))).trans_eq ?_
    rw [← inv_pow, one_div]; conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    ring
  linarith [one_sub_compl_sub_erase_le_integral_singleton hπ hp0 hp1 hq0 hq1 hP₀]

/-- Asymptotic singleton posterior consistency in the dense regime. -/
theorem tendsto_integral_sbmPosterior_singleton_dense (h : ∀ᶠ n in atTop, 2 ≤ L n ∧
    4 * (L n) ^ 2 ≤ n ∧ IsStandardSbmPrior n (balancedClassSizes n (L n)) (π n) ∧
    ℓ₀ n ∈ Finset.Icc 1 (L n) ∧ P₀ n ∈ thetaAtLevel n (balancedClassSizes n (L n)) (ℓ₀ n) ∧
    0 < (p n : ℝ) ∧ (p n : ℝ) < 1 ∧ 0 < (q n : ℝ) ∧ (q n : ℝ) < 1 ∧
    8 * (L n : ℝ) ^ 2 * ((L n : ℝ) - 1) * Real.log (2 * (n : ℝ)) ≤
      (n : ℝ) * (-Real.log (bernoulliHellingerAffinity (p n) (q n)))) :
    Tendsto (fun n ↦ ∫ G, sbmPosterior (π n) (p n) (q n) {P₀ n} G
      ∂(sbmMeasure (p n) (q n) (P₀ n))) atTop (𝓝 1) := by
  refine tendsto_singleton_of_compl_zpow_and_erase_inv L ℓ₀ <|
    h.mono fun n ⟨hL, hLn, hπ, h₀, hP₀, hp0, hp1, hq0, hq1, hcond⟩ ↦ ?_
  have hn1 : 1 ≤ n := by nlinarith
  have hn_pos : (0 : ℝ) < n := mod_cast hn1
  have hρ := bernoulliHellingerAffinity_pos hp0 hq0
  let b₀ := -Real.log (bernoulliHellingerAffinity (p n) (q n))
  have hL_ge2 : (2 : ℝ) ≤ L n := mod_cast hL
  have hexp_inv : Real.exp (-(n : ℝ) * b₀ / (8 * (L n : ℝ))) ≤ (n : ℝ)⁻¹ := by
    conv_rhs => rw [← Real.exp_log hn_pos, ← Real.exp_neg]
    rw [Real.exp_le_exp, neg_mul, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul (by nlinarith : 8 * (L n : ℝ) ≤ 8 * (L n : ℝ) ^ 2 * ((L n : ℝ) - 1))
      (Real.log_le_log hn_pos (by linarith)) (Real.log_nonneg (Nat.one_le_cast.mpr hn1))
      (by nlinarith)).trans hcond
  exact ⟨hn1, hL, hπ.isPositivePriorOn, hP₀, hp0, hp1, hq0, hq1,
    integral_sbmPosterior_compl_dense_le_zpow hL hLn hπ h₀ hP₀ hρ rfl
      ((twelve_mul_sq_log_le_eight_mul_pred_log_two_mul hL hLn).trans hcond),
    (integral_sbmPosterior_erase_dense_le_sharp hL hLn hπ h₀ hP₀ hρ rfl hcond).trans
      (mul_le_mul_of_nonneg_left hexp_inv (Real.sqrt_nonneg _))⟩

/-- Frequentist exact community recovery of `sbmMapEstimator` in the dense regime. -/
theorem recoversExactly_sbmMapEstimator_dense (h : ∀ᶠ n in atTop, 2 ≤ L n ∧
    4 * (L n) ^ 2 ≤ n ∧ IsStandardSbmPrior n (balancedClassSizes n (L n)) (π n) ∧
    ℓ₀ n ∈ Finset.Icc 1 (L n) ∧ P₀ n ∈ thetaAtLevel n (balancedClassSizes n (L n)) (ℓ₀ n) ∧
    0 < (p n : ℝ) ∧ (p n : ℝ) < 1 ∧ 0 < (q n : ℝ) ∧ (q n : ℝ) < 1 ∧
    8 * (L n : ℝ) ^ 2 * ((L n : ℝ) - 1) * Real.log (2 * (n : ℝ)) ≤
      (n : ℝ) * (-Real.log (bernoulliHellingerAffinity (p n) (q n)))) :
    RecoversExactly p q P₀
      (fun n ↦ sbmMapEstimator n (balancedClassSizes n (L n)) (π n) (p n) (q n)) :=
  recoversExactly_sbmMapEstimator_of_tendsto
    (h.mono fun n ⟨hL, hLn, hπ, h₀, hP₀, _⟩ ↦ ⟨hπ.isPositivePriorOn.nonneg,
      thetaAtLevel_subset_thetaTotal (activeLevels_balancedClassSizes_eq (by omega) hLn ▸ h₀) hP₀⟩)
    (tendsto_integral_sbmPosterior_singleton_dense h)

/-- Asymptotic singleton posterior consistency in the Chernoff–Hellinger regime. -/
theorem tendsto_integral_sbmPosterior_singleton_ch (h : ∀ᶠ n in atTop, 2 ≤ L n ∧
    4 * (L n) ^ 2 ≤ n ∧ IsStandardSbmPrior n (balancedClassSizes n (L n)) (π n) ∧
    ℓ₀ n ∈ Finset.Icc 1 (L n) ∧ P₀ n ∈ thetaAtLevel n (balancedClassSizes n (L n)) (ℓ₀ n) ∧
    0 < (p n : ℝ) ∧ (p n : ℝ) < 1 ∧ 0 < (q n : ℝ) ∧ (q n : ℝ) < 1 ∧
    (p n : ℝ) = a n * Real.log (n : ℝ) / (n : ℝ) ∧
    (q n : ℝ) = b n * Real.log (n : ℝ) / (n : ℝ) ∧
    a n * b n * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√(a n) - √(b n)) ^ 2 ∧
    48 * (L n : ℝ) ^ 2 * ((L n : ℝ) - 1) ≤ (√(a n) - √(b n)) ^ 2) :
    Tendsto (fun n ↦ ∫ G, sbmPosterior (π n) (p n) (q n) {P₀ n} G
      ∂(sbmMeasure (p n) (q n) (P₀ n))) atTop (𝓝 1) := by
  refine tendsto_singleton_of_compl_zpow_and_erase_inv L ℓ₀ <|
    h.mono fun n ⟨hL, hLn, hπ, h₀, hP₀, hp0, hp1, hq0, hq1, hp, hq, hab, hcond⟩ ↦ ?_
  have hn1 : 1 ≤ n := by nlinarith
  obtain ⟨ha, hb, hsel, hpt⟩ := ch_conditions_of_forty_eight_le hL hLn hp0 hq0 hp hq hcond
  have hL_ge2 : (2 : ℝ) ≤ L n := mod_cast hL
  have hexp_le : -(√(a n) - √(b n)) ^ 2 / (32 * (L n : ℝ)) ≤ -1 := by
    rw [neg_div, neg_le_neg_iff, one_le_div (by positivity)]; nlinarith
  have hrpow_inv : (n : ℝ) ^ (-(√(a n) - √(b n)) ^ 2 / (32 * (L n : ℝ))) ≤ (n : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le (mod_cast hn1) hexp_le
  exact ⟨hn1, hL, hπ.isPositivePriorOn, hP₀, hp0, hp1, hq0, hq1,
    integral_sbmPosterior_compl_ch_le_zpow hL hLn hπ h₀ hP₀ ha hb hp hq hab hsel,
    (integral_sbmPosterior_erase_ch_le_sharp hL hLn hπ h₀ hP₀ ha hb hp hq hab hpt).trans
      (mul_le_mul_of_nonneg_left hrpow_inv (Real.sqrt_nonneg _))⟩

/-- Frequentist exact community recovery of `sbmMapEstimator` in the Chernoff–Hellinger regime. -/
theorem recoversExactly_sbmMapEstimator_ch (h : ∀ᶠ n in atTop, 2 ≤ L n ∧
    4 * (L n) ^ 2 ≤ n ∧ IsStandardSbmPrior n (balancedClassSizes n (L n)) (π n) ∧
    ℓ₀ n ∈ Finset.Icc 1 (L n) ∧ P₀ n ∈ thetaAtLevel n (balancedClassSizes n (L n)) (ℓ₀ n) ∧
    0 < (p n : ℝ) ∧ (p n : ℝ) < 1 ∧ 0 < (q n : ℝ) ∧ (q n : ℝ) < 1 ∧
    (p n : ℝ) = a n * Real.log (n : ℝ) / (n : ℝ) ∧
    (q n : ℝ) = b n * Real.log (n : ℝ) / (n : ℝ) ∧
    a n * b n * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√(a n) - √(b n)) ^ 2 ∧
    48 * (L n : ℝ) ^ 2 * ((L n : ℝ) - 1) ≤ (√(a n) - √(b n)) ^ 2) :
    RecoversExactly p q P₀
      (fun n ↦ sbmMapEstimator n (balancedClassSizes n (L n)) (π n) (p n) (q n)) :=
  recoversExactly_sbmMapEstimator_of_tendsto
    (h.mono fun n ⟨hL, hLn, hπ, h₀, hP₀, _⟩ ↦ ⟨hπ.isPositivePriorOn.nonneg,
      thetaAtLevel_subset_thetaTotal (activeLevels_balancedClassSizes_eq (by omega) hLn ▸ h₀) hP₀⟩)
    (tendsto_integral_sbmPosterior_singleton_ch h)
end MapAsymptotics
end Papers.arxiv_2005_01362
