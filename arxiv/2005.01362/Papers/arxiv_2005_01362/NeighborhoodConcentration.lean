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

public import Papers.arxiv_2005_01362.PointConcentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Posterior Neighborhood Concentration, Enlarged Credible Sets, and Weak Recovery
Formalizes Kesten–Stigum neighborhood contraction, enlarged credible-set coverage, and modal
Hamming-ball weak recovery in van Waaij and Kleijn (`arXiv:2005.01362v1`).

## Source correspondence
- `hierarchicalprior.tex`: Section 4.1 (Example 4.6, Equations (18)–(21)), Section 2
  (Definition 2.3), and Section 5.1 (Example 5.6).
-/

public section
namespace Papers.arxiv_2005_01362
open Finset Filter MeasureTheory ProbabilityTheory SimpleGraph
open Real (add_one_le_exp div_sqrt exp exp_add exp_le_exp exp_log exp_lt_one_iff exp_nat_mul
  exp_neg exp_one_lt_d9 exp_pos log log_div log_exp log_le_log log_mul log_one log_pow
  log_two_lt_d9 rpow_natCast rpow_nonneg sq_sqrt sqrt_eq_rpow sqrt_le_sqrt sqrt_mul sqrt_nonneg
  sqrt_one sqrt_pos sqrt_sq tendsto_exp_atBot tendsto_log_atTop)
open scoped Topology
private abbrev FP (n : ℕ) := Finpartition (univ : Finset (Fin n))
private noncomputable abbrev bcs := balancedClassSizes
private noncomputable abbrev tAL := thetaAtLevel
private noncomputable abbrev tTot := thetaTotal
private noncomputable abbrev hBall {n : ℕ} := @hammingBall n
private noncomputable abbrev sPost {n : ℕ} := @sbmPosterior n
private noncomputable abbrev sMeas {n : ℕ} := @sbmMeasure n
private lemma bcs_v {n L : ℕ} : ∀ ℓ, ∀ m ∈ balancedClassSizes n L ℓ, IsClassSizeVector n ℓ m := fun
    _ _ ↦ isClassSizeVector_of_mem_balancedClassSizes
private lemma bcs_act {n L ℓ : ℕ} (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n) (h₀ : ℓ ∈ Icc 1 L) : ℓ ∈
    activeLevels n (bcs n L) := activeLevels_balancedClassSizes_eq (by omega) hLn ▸ h₀
private lemma nonneg_of_eq_div {n : ℕ} (hn : 1 ≤ n) {x c : ℝ} (hx : 0 < x) (h : x = c / n) : 0 ≤ c
    := ((div_pos_iff_of_pos_right (Nat.cast_pos.mpr hn)).mp (h ▸ hx)).le
private def KsStep (n L ℓ₀ : ℕ) (π : FP n → ℝ) (P₀ : FP n) (p q : unitInterval) (c d : ℝ) : Prop :=
    IsStandardSbmPrior n (bcs n L) π ∧ ℓ₀ ∈ Icc 1 L ∧ P₀ ∈ tAL n (bcs n L) ℓ₀ ∧ 0 < (p : ℝ) ∧ (p :
    ℝ) < 1 ∧ 0 < (q : ℝ) ∧ (q : ℝ) < 1 ∧ (p : ℝ) = c / n ∧ (q : ℝ) = d / n ∧ c * d / (4 * n) ≤ (1 /
    14 : ℝ) * (√c - √d) ^ 2

section FiniteSample
variable {n L ℓ₀ k₀ k : ℕ} {π : Finpartition (univ : Finset (Fin n)) → ℝ}
  {P₀ : Finpartition (univ : Finset (Fin n))} {p q : unitInterval} {c d δ t α : ℝ}
private lemma integral_sbmMeasure_sum_finset {ι : Type*} (s : Finset ι) (f : ι → SimpleGraph (Fin n)
    → ℝ) (p q : unitInterval) (P₀ : FP n) : ∫ G, (∑ i ∈ s, f i G) ∂(sMeas p q P₀) = ∑ i ∈ s, ∫ G, f
    i G ∂(sMeas p q P₀) := by simp_rw [integral_sbmMeasure, mul_sum]; exact sum_comm
private lemma sum_Icc_pow_le_div_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k₀ N : ℕ) : ∑ k ∈ Icc
    k₀ N, q ^ k ≤ q ^ k₀ / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1; by_cases hle : k₀ ≤ N
  · have hbij : ∑ k ∈ Icc k₀ N, q ^ k = ∑ i ∈ range (N - k₀ + 1), q ^ (k₀ + i) := sum_bij (fun k _ ↦
      k - k₀) (fun k hk ↦ mem_range.mpr (by rw [mem_Icc] at hk; omega))
      (fun a ha b hb _ ↦ by rw [mem_Icc] at ha hb; omega)
      (fun i hi ↦ ⟨k₀ + i, mem_Icc.mpr ⟨by omega, by rw [mem_range] at hi; omega⟩, by omega⟩)
      (fun k hk ↦ by rw [mem_Icc] at hk; rw [Nat.add_sub_of_le hk.1]); rw [hbij]; simp_rw [pow_add];
      rw [← mul_sum, le_div_iff₀ h1q, mul_assoc, geom_sum_mul_neg]; exact mul_le_of_le_one_right
      (pow_nonneg hq0 k₀) (sub_le_self 1 (pow_nonneg hq0 _))
  · rw [Icc_eq_empty hle, sum_empty]; exact div_nonneg (pow_nonneg hq0 k₀) h1q.le
private lemma active_and_le_of_mem_thetaAtLevel_balanced (hP₀ : P₀ ∈ tAL n (bcs n L) ℓ₀) : ℓ₀ ∈
    activeLevels n (bcs n L) ∧ 1 ≤ ℓ₀ ∧ ℓ₀ ≤ L ∧ 1 ≤ n := by
  obtain ⟨m, hm, _⟩ := mem_thetaAtLevel_iff.mp hP₀; obtain ⟨h1, hL, hm_vec, _⟩ :=
    mem_balancedClassSizes_iff.mp hm; have hvec := isClassSizeVector_iff.mp hm_vec; have hℓn : ℓ₀ ≤
    n := (by simpa [hvec.2.2] using (sum_le_sum fun a (_ : a ∈ univ) ↦ hvec.1 a)); exact
    ⟨mem_activeLevels_iff.mpr ⟨mem_Icc.mpr ⟨h1, hℓn⟩, ⟨m, hm⟩⟩, h1, hL, h1.trans hℓn⟩
private lemma sparse_affinity_diff_ge (hn : 1 ≤ n) {α : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hp : (p : ℝ) =
    c / n) (hq : (q : ℝ) = d / n) (hcd : c * d / (4 * n) ≤ α * (√c - √d) ^ 2) : (1 / 2 - α) * (√c -
    √d) ^ 2 / n ≤ (1 / 2 : ℝ) * (√(p : ℝ) - √(q : ℝ)) ^ 2 - p * q / 4 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [show (√(p : ℝ) - √(q : ℝ)) ^ 2 = (√c - √d) ^ 2 / n by
      rw [hp, hq, div_eq_mul_one_div c, div_eq_mul_one_div d, sqrt_mul hc, sqrt_mul hd, ← sub_mul,
        mul_pow, sq_sqrt (by positivity), mul_one_div],
    show (p : ℝ) * q / 4 = (c * d / (4 * n)) / n by rw [hp, hq]; field_simp [hn_pos.ne']]
  exact (div_le_div_of_nonneg_right
    (by linarith : (1 / 2 - α) * (√c - √d) ^ 2 ≤ (1 / 2 : ℝ) * (√c - √d) ^ 2 - c * d / (4 * n))
    hn_pos.le).trans_eq (by ring)
private lemma aff_rpow_le_exp {E B : ℝ} (hE : 0 ≤ E) (hB : B ≤ E * ((1 / 2 : ℝ) * (√(p : ℝ) - √(q :
    ℝ)) ^ 2 - p * q / 4)) : bernoulliHellingerAffinity p q ^ E ≤ exp (-B) :=
    (bernoulliHellingerAffinity_rpow_le_exp_of_sq_sqrt p q hE).trans
    (exp_le_exp.mpr (by rw [neg_mul]; linarith))
private lemma max_card_prior_le_card_of_standard (hπ : IsStandardSbmPrior n (bcs n L) π) (h₀ : ℓ₀ ∈
    activeLevels n (bcs n L)) (hP₀ : P₀ ∈ tAL n (bcs n L) ℓ₀) (S : Finset (FP n)) (hS : S ⊆ tAL n
    (bcs n L) ℓ₀) : max (S.card : ℝ) ((∑ P ∈ S, π P) / π P₀) ≤ S.card := max_le le_rfl <| (sum_div S
    π (π P₀)).trans_le <| (sum_le_sum fun P hP ↦ hπ.div_le_one_on_level h₀ (hS hP) hP₀).trans_eq
    (by rw [sum_const, nsmul_eq_mul, mul_one])
private lemma one_sub_compl_sub_sdiff_eq_integral_levelBall {M : ∀ ℓ, Finset (Fin ℓ → ℕ)} (hπ :
    IsPositivePriorOn (tTot n M) π) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1
    : (q : ℝ) < 1) (h₀ : ℓ₀ ∈ activeLevels n M) (P₀ : FP n) : 1 - ∫ G, sPost π p q (tAL n M ℓ₀ : Set
    _)ᶜ G ∂(sMeas p q P₀) - ∫ G, sPost π p q ((tAL n M ℓ₀ \ hBall (tTot n M) k P₀ : Finset _) : Set
    _) G ∂(sMeas p q P₀) = ∫ G, sPost π p q (hBall (tAL n M ℓ₀) k P₀ : Set _) G ∂(sMeas p q P₀) :=
    by
  have hsd : tAL n M ℓ₀ \ hBall (tAL n M ℓ₀) k P₀ = tAL n M ℓ₀ \ hBall (tTot n M) k P₀ := by
    ext P; simp only [Finset.mem_sdiff, mem_hammingBall_iff, not_and]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1,
      fun _ ↦ h2 h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2 (thetaAtLevel_subset_thetaTotal h₀ h1)⟩⟩
  have hpt : ∀ G, sPost π p q (hBall (tAL n M ℓ₀) k P₀ : Set _) G = 1 - sPost π p q (tAL n M ℓ₀ :
    Set _)ᶜ G - sPost π p q ((tAL n M ℓ₀ \ hBall (tTot n M) k P₀ : Finset _) : Set _) G := fun G ↦
    by
    have htot := sbmPosterior_add_sdiff_thetaTotal_eq_one hπ hp0 hp1 hq0 hq1 (tAL n M ℓ₀ : Set _) G;
      rw [← sbmPosterior_compl_eq_sdiff_thetaTotal hπ p q (tAL n M ℓ₀ : Set _) G] at htot; have hun
      := sbmPosterior_union_of_disjoint (π := π) (p := p) (q := q) (G := G) (S := (hBall (tAL n M
      ℓ₀) k P₀ : Set _)) (T := ((tAL n M ℓ₀ \ hBall (tAL n M ℓ₀) k P₀ : Finset _) : Set _))
      (disjoint_coe.mpr disjoint_sdiff_self_right); rw [← coe_union, union_sdiff_of_subset fun _ hP
      ↦ (mem_hammingBall_iff.mp hP).1, hsd] at hun; dsimp [sPost, tAL, tTot, hBall] at htot hun ⊢;
      linarith
  simp_rw [hpt]; rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_sub
    Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ, smul_eq_mul, mul_one]
private lemma integral_levelBall_le_integral_totalBall {M : ∀ ℓ, Finset (Fin ℓ → ℕ)} (hπ : ∀ P, 0 ≤
    π P) (p q : unitInterval) (h₀ : ℓ₀ ∈ activeLevels n M) (P₀ : FP n) : ∫ G, sPost π p q (hBall
    (tAL n M ℓ₀) k P₀ : Set _) G ∂(sMeas p q P₀) ≤ ∫ G, sPost π p q (hBall (tTot n M) k P₀ : Set _)
    G ∂(sMeas p q P₀) := integral_mono Integrable.of_finite Integrable.of_finite fun G ↦
    sbmPosterior_mono hπ p q (fun _ hP ↦ mem_hammingBall_iff.mpr ⟨thetaAtLevel_subset_thetaTotal h₀
    (mem_hammingBall_iff.mp hP).1, (mem_hammingBall_iff.mp hP).2⟩) G
/-- Hellinger affinity power bound on mismatch rings for $p = c / n$, $q = d / n$. -/
theorem bernoulliHellingerAffinity_pow_mismatch_ks_le (hL : 2 ≤ L) (h₀_act : ℓ₀ ∈ activeLevels n
    (balancedClassSizes n L)) (hk : k ≤ maxClassSize (balancedClassSizes n L) ℓ₀ h₀_act / 2) (hc : 0
    ≤ c) (hd : 0 ≤ d) (hp : (p : ℝ) = c / n) (hq : (q : ℝ) = d / n) (hcd : c * d / (4 * n) ≤ (1 / 4
    : ℝ) * (√c - √d) ^ 2) : bernoulliHellingerAffinity p q ^ (2 * k * (minClassSize
    (balancedClassSizes n L) ℓ₀ h₀_act - k)) ≤ exp (-(k : ℝ) * (√c - √d) ^ 2 / (16 * ℓ₀)) := by
  obtain ⟨hℓ1, hℓn⟩ := mem_Icc.mp (mem_activeLevels_iff.mp h₀_act).1; have hn1 : 1 ≤ n := hℓ1.trans
    hℓn; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1; have hℓ_pos : (0 : ℝ) < ℓ₀ :=
    Nat.cast_pos.mpr hℓ1; set mMin := minClassSize (bcs n L) ℓ₀ h₀_act; set mMax := maxClassSize
    (bcs n L) ℓ₀ h₀_act; have hgap := minClassSize_sub_half_maxClassSize_balancedClassSizes hL
    h₀_act
  have hk_half : (k : ℝ) ≤ mMax / 2 := by linarith [show (2 : ℝ) * k ≤ mMax from
    mod_cast (Nat.mul_le_mul_left 2 hk).trans (Nat.mul_div_le mMax 2)]
  have hk_mMin : k ≤ mMin := by exact_mod_cast
    (by linarith [show (0 : ℝ) ≤ n / (8 * (ℓ₀ : ℝ)) by positivity] : (k : ℝ) ≤ mMin)
  have hE_ge : (k : ℝ) * n / (4 * ℓ₀) ≤ ((2 * k * (mMin - k) : ℕ) : ℝ) := by
    calc (k : ℝ) * n / (4 * ℓ₀) = 2 * k * (n / (8 * (ℓ₀ : ℝ))) := by field_simp [hℓ_pos.ne']; ring
      _ ≤ 2 * k * ((mMin - k : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by rw [Nat.cast_sub hk_mMin]; linarith) (by positivity)
      _ = _ := by push_cast; ring
  have hD_ge := sparse_affinity_diff_ge hn1 hc hd hp hq hcd; rw
    [show (1 / 2 - (1 / 4 : ℝ)) = 1 / 4 by norm_num] at hD_ge; rw [← rpow_natCast, neg_mul,
    neg_div]; refine aff_rpow_le_exp (Nat.cast_nonneg _) ?_
  calc (k : ℝ) * (√c - √d) ^ 2 / (16 * ℓ₀) =
        ((k : ℝ) * n / (4 * ℓ₀)) * ((1 / 4 : ℝ) * (√c - √d) ^ 2 / n) := by
          field_simp [hn_pos.ne', hℓ_pos.ne']; ring
    _ ≤ _ := mul_le_mul hE_ge hD_ge (by positivity) (Nat.cast_nonneg _)
/-- Geometric-series bound on expected posterior mass of $W_{n,\ell_0,k_0}(P_0)$ if `q_base < 1`. -/
theorem integral_sbmPosterior_mismatchExterior_ks_geom_le (hk₀ : 1 ≤ k₀) (hℓ₀ : 2 ≤ ℓ₀) (hπ :
    IsStandardSbmPrior n (balancedClassSizes n L) π) (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes
    n L) ℓ₀) (hc : 0 ≤ c) (hd : 0 ≤ d) (hp : (p : ℝ) = c / n) (hq : (q : ℝ) = d / n) (hcd : c * d /
    (4 * n) ≤ (1 / 4 : ℝ) * (√c - √d) ^ 2) (hq_lt : (2 * exp 1 * n / ((ℓ₀ : ℝ) * k₀) * exp (-(√c -
    √d) ^ 2 / (16 * (ℓ₀ : ℝ) ^ 2 * ((ℓ₀ : ℝ) - 1)))) ^ (ℓ₀ * (ℓ₀ - 1)) < 1) :
    let q_base := (2 * exp 1 * n / ((ℓ₀ : ℝ) * k₀) *
      exp (-(√c - √d) ^ 2 / (16 * (ℓ₀ : ℝ) ^ 2 * ((ℓ₀ : ℝ) - 1)))) ^ (ℓ₀ * (ℓ₀ - 1))
    ∫ G, sbmPosterior π p q (mismatchExterior n (balancedClassSizes n L) ℓ₀ P₀ k₀ : Set _) G
      ∂(sbmMeasure p q P₀) ≤ 2 * q_base ^ k₀ / (1 - q_base) := by
  intro q_base; obtain ⟨h₀_act, _, hℓL, _⟩ := active_and_le_of_mem_thetaAtLevel_balanced hP₀; have
    hL : 2 ≤ L := hℓ₀.trans hℓL; have hbal₀ := (isHalfBalancedBlockSizes_def n (balancedClassSizes n
    L) ▸ isHalfBalancedBlockSizes_balancedClassSizes n L hL) ℓ₀ h₀_act; have hℓ_pos : (0 : ℝ) < ℓ₀
    := Nat.cast_pos.mpr (by omega); have hℓ1_pos : 0 < (ℓ₀ : ℝ) - 1 :=
    (by linarith [show (2 : ℝ) ≤ ℓ₀ from mod_cast hℓ₀]); refine
    (integral_sbmPosterior_mismatchExterior_le bcs_v hπ.isPositivePriorOn h₀_act hP₀ p q k₀).trans
    ((sum_le_sum (g := fun k ↦ 2 * q_base ^ k) fun k hkIcc ↦ ?_).trans ?_)
  · obtain ⟨hk_ge, hk_le⟩ := mem_Icc.mp hkIcc; have hmax := max_card_prior_le_card_of_standard hπ
      h₀_act hP₀ (mismatchBallRing n (bcs n L) ℓ₀ P₀ k) (fun _ hP ↦ (mem_mismatchBallRing_iff.mp
      hP).1); have hcard := (card_mismatchBallRing_le_pow_of_le_minClassSize bcs_v h₀_act hP₀
      (by omega)).trans <|
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by positivity) (mul_pos hℓ_pos
      (Nat.cast_pos.mpr hk₀)) (mul_le_mul_of_nonneg_left (mod_cast hk_ge) hℓ_pos.le)) _
    have haff : bernoulliHellingerAffinity p q ^ (2 * k * (minClassSize (bcs n L) ℓ₀ h₀_act - k)) ≤
      (exp (-(√c - √d) ^ 2 / (16 * (ℓ₀ : ℝ) ^ 2 * (ℓ₀ - 1)))) ^ (ℓ₀ * (ℓ₀ - 1) * k) :=
      (bernoulliHellingerAffinity_pow_mismatch_ks_le hL h₀_act hk_le hc hd hp hq hcd).trans_eq <| by
        rw [← exp_nat_mul]; congr 1; rw
          [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ₀), Nat.cast_one]; field_simp
          [hℓ_pos.ne', hℓ1_pos.ne']
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hmax.trans hcard) zero_le_two) haff (pow_nonneg
      (bernoulliHellingerAffinity_nonneg p q) _) (by positivity)).trans_eq
      (by rw [mul_assoc, ← mul_pow, pow_mul])
  · rw [← mul_sum, mul_div_assoc]; exact mul_le_mul_of_nonneg_left
      (sum_Icc_pow_le_div_one_sub (by positivity) hq_lt k₀ _) zero_le_two
/-- Exponential bound on expected posterior mass of $W_{n,\ell_0,k_0}(P_0)$ for $k_0 = \delta n$. -/
theorem integral_sbmPosterior_mismatchExterior_ks_exp_le (hℓ₀ : 2 ≤ ℓ₀) (hπ : IsStandardSbmPrior n
    (balancedClassSizes n L) π) (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hp : (p : ℝ) = c / n) (hq : (q : ℝ) = d / n) (hcd : c * d / (4 * n) ≤ (1 / 4 : ℝ)
    * (√c - √d) ^ 2) (hk₀_eq : (k₀ : ℝ) = δ * n) (hδn : 2 ≤ δ * n) (hsuff : √(2 / (δ * n)) ≤ (ℓ₀ :
    ℝ) * ((ℓ₀ : ℝ) - 1) * (-1 - log 2 + log δ + log ℓ₀ + (√c - √d) ^ 2 / (16 * (ℓ₀ : ℝ) ^ 2 * ((ℓ₀ :
    ℝ) - 1)))) : ∫ G, sbmPosterior π p q (mismatchExterior n (balancedClassSizes n L) ℓ₀ P₀ k₀ : Set
    _) G ∂(sbmMeasure p q P₀) ≤ 2 * exp (-δ * ℓ₀ * ((ℓ₀ : ℝ) - 1) * (-1 - log 2 + log δ + log ℓ₀ +
    (√c - √d) ^ 2 / (16 * (ℓ₀ : ℝ) ^ 2 * ((ℓ₀ : ℝ) - 1))) * n / 4) := by
  obtain ⟨_, _, _, hn1⟩ := active_and_le_of_mem_thetaAtLevel_balanced hP₀; have hn_pos : (0 : ℝ) < n
    := Nat.cast_pos.mpr hn1; have hℓ_pos : (0 : ℝ) < ℓ₀ := Nat.cast_pos.mpr (by omega); have hδ_pos
    : 0 < δ := pos_of_mul_pos_left (by linarith) hn_pos.le; set x := (ℓ₀ : ℝ) * (ℓ₀ - 1) * (-1 - log
    2 + log δ + log ℓ₀ + (√c - √d) ^ 2 / (16 * (ℓ₀ : ℝ) ^ 2 * (ℓ₀ - 1))); have hx_pos : 0 < x :=
    lt_of_lt_of_le (sqrt_pos.mpr (div_pos two_pos (by linarith))) hsuff
  have hq_eq : (2 * exp 1 * n / ((ℓ₀ : ℝ) * k₀) * exp (-(√c - √d) ^ 2 / (16 * (ℓ₀ : ℝ) ^ 2 * (ℓ₀ -
    1)))) ^ (ℓ₀ * (ℓ₀ - 1)) = exp (-x) := by
    have hfrac : 2 * exp 1 * n / ((ℓ₀ : ℝ) * k₀) = exp (1 + log 2 - log δ - log ℓ₀) := by
      rw [hk₀_eq, show 2 * exp 1 * n / ((ℓ₀ : ℝ) * (δ * n)) = exp 1 * 2 / (δ * ℓ₀) by
          field_simp [hn_pos.ne', hℓ_pos.ne', hδ_pos.ne'], sub_eq_add_neg, sub_eq_add_neg, exp_add,
        exp_add, exp_add, exp_log two_pos, exp_neg, exp_log hδ_pos, exp_neg, exp_log hℓ_pos]
      field_simp [hδ_pos.ne', hℓ_pos.ne']
    rw [hfrac, ← exp_add, ← exp_nat_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ₀),
      Nat.cast_one]; congr 1; dsimp [x]; ring
  have hgeom := integral_sbmPosterior_mismatchExterior_ks_geom_le
    (by exact_mod_cast (by linarith : (1 : ℝ) ≤ k₀)) hℓ₀ hπ hP₀ hc hd hp hq hcd
    (by rw [hq_eq, exp_lt_one_iff]; linarith); dsimp only at hgeom; refine hgeom.trans ?_; rw
    [hq_eq, ← exp_nat_mul, hk₀_eq, show (δ * n) * -x = -(δ * n) * x by ring, mul_div_assoc]; exact
    (mul_le_mul_of_nonneg_left (exp_neg_mul_div_one_sub_exp_neg_le hδn hsuff) zero_le_two).trans_eq
    (by congr 2; dsimp [x]; ring)
/-- Repaired Hamming-ball posterior concentration bound ($\ge$) under the KS condition. -/
theorem integral_sbmPosterior_hammingBall_ks_ge_of_sufficient_cond (hℓ₀ : 2 ≤ ℓ₀) (hℓL : ℓ₀ ≤ L)
    (hLn : 4 * L ^ 2 ≤ n) (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (hP₀ : P₀ ∈
    thetaAtLevel n (balancedClassSizes n L) ℓ₀) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 <
    (q : ℝ)) (hq1 : (q : ℝ) < 1) (hp : (p : ℝ) = c / n) (hq : (q : ℝ) = d / n) (hcd : c * d / (4 *
    n) ≤ (1 / 4 : ℝ) * (√c - √d) ^ 2) (hcond : 48 * (L : ℝ) ^ 2 * log L ≤ (√c - √d) ^ 2) (hk₀_eq :
    (k₀ : ℝ) = δ * n / ((ℓ₀ : ℝ) * ((ℓ₀ : ℝ) - 1))) (hδn : 2 ≤ δ * n / ((L : ℝ) * ((L : ℝ) - 1)))
    (hsuff : √(2 * L * ((L : ℝ) - 1) / (δ * n)) ≤ -1 - log 2 + log δ - log ((L : ℝ) - 1) + (√c - √d)
    ^ 2 / (16 * (L : ℝ) ^ 2 * ((L : ℝ) - 1))) : 1 - (L : ℝ) * exp (-(√c - √d) ^ 2 * n / (48 * L ^
    2)) - 2 * exp (-δ * (-1 - log 2 + log δ - log ((L : ℝ) - 1) + (√c - √d) ^ 2 / (16 * (L : ℝ) ^ 2
    * ((L : ℝ) - 1))) * n / 4) ≤ ∫ G, sbmPosterior π p q (hammingBall (thetaTotal n
    (balancedClassSizes n L)) ⌊δ * n⌋₊ P₀ : Set _) G ∂(sbmMeasure p q P₀) := by
  have hL : 2 ≤ L := hℓ₀.trans hℓL; have hn1 : 1 ≤ n := (by nlinarith)
  have h₀ : ℓ₀ ∈ Icc 1 L := mem_Icc.mpr ⟨by omega, hℓL⟩; have h₀_act := bcs_act hL hLn h₀
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1; have hc := nonneg_of_eq_div hn1 hp0 hp; have hd
    := nonneg_of_eq_div hn1 hq0 hq; have hℓ2_r : (2 : ℝ) ≤ ℓ₀ := mod_cast hℓ₀; have hℓL_r : (ℓ₀ : ℝ)
    ≤ L := mod_cast hℓL; have hℓ_pos : (0 : ℝ) < ℓ₀ := (by linarith); have hℓ1_pos : 0 < (ℓ₀ : ℝ) -
    1 := (by linarith); have hM₀_pos : 0 < (ℓ₀ : ℝ) * (ℓ₀ - 1) := (by positivity); have hprod_le :
    (ℓ₀ : ℝ) * (ℓ₀ - 1) ≤ L * ((L : ℝ) - 1) := mul_le_mul hℓL_r (by linarith) hℓ1_pos.le
    (by linarith); have hδn_pos : 0 < δ * n := (div_pos_iff_of_pos_right (lt_of_lt_of_le hM₀_pos
    hprod_le)).mp (by linarith); have hδ_pos : 0 < δ := pos_of_mul_pos_left hδn_pos hn_pos.le; let
    δ' : ℝ := δ / (ℓ₀ * ((ℓ₀ : ℝ) - 1)); have hδ'n_eq : δ' * n = δ * n / (ℓ₀ * ((ℓ₀ : ℝ) - 1)) :=
    div_mul_eq_mul_div _ _ _
  have hden_le : 16 * (ℓ₀ : ℝ) ^ 2 * ((ℓ₀ : ℝ) - 1) ≤ 16 * (L : ℝ) ^ 2 * ((L : ℝ) - 1) := by
    nlinarith [mul_le_mul (pow_le_pow_left₀ hℓ_pos.le hℓL_r 2) (by linarith : (ℓ₀ : ℝ) - 1 ≤ L - 1)
      hℓ1_pos.le (by positivity)]
  set η_L := -1 - log 2 + log δ - log ((L : ℝ) - 1) + (√c - √d) ^ 2 / (16 * (L : ℝ) ^ 2 * (L - 1));
    set η_ℓ := -1 - log 2 + log δ' + log (ℓ₀ : ℝ) + (√c - √d) ^ 2 / (16 * (ℓ₀ : ℝ) ^ 2 * (ℓ₀ - 1))
  have hη_le : η_L ≤ η_ℓ := by
    have hlog : log δ' + log ℓ₀ = log δ - log ((ℓ₀ : ℝ) - 1) :=
      (by dsimp [δ']; rw [log_div hδ_pos.ne' hM₀_pos.ne', log_mul hℓ_pos.ne' hℓ1_pos.ne']; ring);
      linarith [log_le_log hℓ1_pos (by linarith : (ℓ₀ : ℝ) - 1 ≤ L - 1), div_le_div_of_nonneg_left
      (sq_nonneg (√c - √d)) (by positivity) hden_le]
  have hsuff' : √(2 / (δ' * n)) ≤ ℓ₀ * (ℓ₀ - 1) * η_ℓ := by
    rw [show 2 / (δ' * n) = 2 * ℓ₀ * (ℓ₀ - 1) / (δ * n) by
      rw [hδ'n_eq]; field_simp [hδ_pos.ne', hn_pos.ne', hM₀_pos.ne']]
    have h1 := (sqrt_le_sqrt (div_le_div_of_nonneg_right
      (by linarith [hprod_le] : 2 * (ℓ₀ : ℝ) * (ℓ₀ - 1) ≤ 2 * L * (L - 1)) hδn_pos.le)).trans
      (hsuff.trans hη_le); exact h1.trans
      (le_mul_of_one_le_left ((sqrt_nonneg _).trans h1) (by nlinarith))
  have hsub : tAL n (bcs n L) ℓ₀ \ hBall (tTot n (bcs n L)) ⌊δ * n⌋₊ P₀ ⊆ mismatchExterior n (bcs n
    L) ℓ₀ P₀ k₀ := fun P hP ↦ by
    obtain ⟨hPl, hnot⟩ := mem_sdiff.mp hP; refine mem_mismatchExterior_iff.mpr ⟨hPl, ?_⟩; by_contra
      hlt; push Not at hlt; have hm_le := (partMaxMismatch_le_partHammingDist_le
      (card_parts_of_mem_thetaAtLevel bcs_v hP₀) (card_parts_of_mem_thetaAtLevel bcs_v hPl)).2
    have hδn_eq : ((ℓ₀ * (ℓ₀ - 1) * k₀ : ℕ) : ℝ) = δ * n := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ₀), Nat.cast_one, hk₀_eq];
        field_simp [hM₀_pos.ne']
    exact hnot (mem_hammingBall_iff.mpr ⟨thetaAtLevel_subset_thetaTotal h₀_act hPl, hm_le.trans
      ((Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_floor hδn_eq.le))⟩)
  have hexp_le : exp (-δ' * ℓ₀ * (ℓ₀ - 1) * η_ℓ * n / 4) ≤ exp (-δ * η_L * n / 4) := exp_le_exp.mpr
    <| by
      rw [show -δ' * ℓ₀ * (ℓ₀ - 1) = -δ by dsimp [δ']; field_simp [hM₀_pos.ne']]; linarith
        [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (neg_le_neg hη_le) hδ_pos.le)
        hn_pos.le]
  linarith [(integral_mono Integrable.of_finite Integrable.of_finite fun G ↦ sbmPosterior_mono
    hπ.isPositivePriorOn.nonneg p q (coe_subset.mpr hsub) G).trans <|
    (integral_sbmPosterior_mismatchExterior_ks_exp_le hℓ₀ hπ hP₀ hc hd hp hq hcd (hk₀_eq.trans
    hδ'n_eq.symm) (hδ'n_eq ▸ hδn.trans (div_le_div_of_nonneg_left hδn_pos.le hM₀_pos hprod_le))
    hsuff').trans (mul_le_mul_of_nonneg_left hexp_le zero_le_two), integral_sbmPosterior_compl_ks_le
    hL hLn hπ h₀ hP₀ hc hd hp hq hcd hcond, (one_sub_compl_sub_sdiff_eq_integral_levelBall (k := ⌊δ
    * n⌋₊) hπ.isPositivePriorOn hp0 hp1 hq0 hq1 h₀_act P₀).trans_le
    (integral_levelBall_le_integral_totalBall hπ.isPositivePriorOn.nonneg p q h₀_act P₀)]
private lemma sharp_rate_le_delta_rate (hL : 2 ≤ L) (c d : ℝ) : 2 * ((L : ℝ) - 1) * exp (2 - (√c -
    √d) ^ 2 / (4 * L)) ≤ 2 * ((L : ℝ) - 1) * exp (2 - (√c - √d) ^ 2 / (16 * (L : ℝ) ^ 2 * (L - 1)))
    := by
  have hL_r : (2 : ℝ) ≤ L := mod_cast hL; have hdiv := div_le_div_of_nonneg_left (sq_nonneg (√c -
    √d)) (by positivity) (by nlinarith : 4 * (L : ℝ) ≤ 16 * (L : ℝ) ^ 2 * (L - 1)); exact
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by linarith)
/-- Unconditional Hamming-ring bound on posterior mass outside $B_{n,\lfloor t n \rfloor}(P_0)$. -/
theorem integral_sbmPosterior_sdiff_hammingBall_ks_le (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n) (hπ :
    IsStandardSbmPrior n (balancedClassSizes n L) π) (h₀ : ℓ₀ ∈ Icc 1 L) (hP₀ : P₀ ∈ thetaAtLevel n
    (balancedClassSizes n L) ℓ₀) (hc : 0 ≤ c) (hd : 0 ≤ d) (hp : (p : ℝ) = c / n) (hq : (q : ℝ) = d
    / n) (hcd : c * d / (4 * n) ≤ (1 / 14 : ℝ) * (√c - √d) ^ 2) (ht : 2 * ((L : ℝ) - 1) * exp (2 -
    (√c - √d) ^ 2 / (4 * L)) ≤ t) : ∫ G, sbmPosterior π p q ((thetaAtLevel n (balancedClassSizes n
    L) ℓ₀ \ hammingBall (thetaTotal n (balancedClassSizes n L)) ⌊t * n⌋₊ P₀ : Finset _) : Set _) G
    ∂(sbmMeasure p q P₀) ≤ 2 * exp (-t * n / 4) := by
  have hL_r : (2 : ℝ) ≤ L := mod_cast hL; have hL_pos : (0 : ℝ) < L := (by linarith); have hL1_pos :
    0 < (L : ℝ) - 1 := (by linarith); have hn1 : 1 ≤ n := (by nlinarith); have hn_pos : (0 : ℝ) < n
    := Nat.cast_pos.mpr hn1; have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht; have h₀_act
    := bcs_act hL hLn h₀; obtain ⟨hℓ1, hℓL⟩ := mem_Icc.mp h₀; by_cases htriv : 1 ≤ t ∨ ℓ₀ = 1
  · have hemp : tAL n (bcs n L) ℓ₀ \ hBall (tTot n (bcs n L)) ⌊t * n⌋₊ P₀ = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun P hP ↦ by
        obtain ⟨hPl, hnot⟩ := mem_sdiff.mp hP; rcases htriv with ht1 | rfl
        · exact hnot (mem_hammingBall_iff.mpr ⟨thetaAtLevel_subset_thetaTotal h₀_act hPl,
            (partHammingDist_le_n P₀ P).trans
            (Nat.le_floor (by simpa using mul_le_mul_of_nonneg_right ht1 hn_pos.le))⟩)
        · rw [tAL, thetaAtLevel_one_eq_singleton bcs_v h₀_act hP₀] at hPl; obtain rfl :=
            mem_singleton.mp hPl; exact hnot
            (mem_hammingBall_iff.mpr ⟨thetaAtLevel_subset_thetaTotal h₀_act hP₀, by simp⟩)
    rw [hemp, coe_empty]; simp only [sbmPosterior_empty, integral_zero]; positivity
  push Not at htriv; set k₁ := ⌊t * n⌋₊ + 1
  have hpt : ∀ G, sPost π p q ((tAL n (bcs n L) ℓ₀ \ hBall (tTot n (bcs n L)) ⌊t * n⌋₊ P₀ : Finset
    _) : Set _) G = ∑ m ∈ Icc k₁ n, sPost π p q (hammingRing n (bcs n L) ℓ₀ P₀ m : Set _) G := fun G
    ↦ by
    rw [tAL, tTot, hBall, thetaAtLevel_sdiff_hammingBall_eq_biUnion h₀_act, coe_biUnion]; exact
      sbmPosterior_biUnion _ _ (fun _ _ _ _ hne ↦ disjoint_coe.mpr (disjoint_hammingRing hne)) π p q
      G
  change ∫ G, sPost π p q _ G ∂(sMeas p q P₀) ≤ _; simp_rw [hpt]; rw
    [integral_sbmMeasure_sum_finset]; let q₀ : ℝ := 1 / (2 * exp 1); have hD_ge :=
    sparse_affinity_diff_ge hn1 hc hd hp hq hcd; rw
    [show (1 / 2 - (1 / 14 : ℝ)) = 3 / 7 by norm_num] at hD_ge; have hmMin_ge : 7 * (n : ℝ) / (8 *
    L) ≤ minClassSize (bcs n L) ℓ₀ h₀_act := (div_le_div_of_nonneg_left (by positivity)
    (by positivity)
    (by linarith [show (ℓ₀ : ℝ) ≤ L from mod_cast hℓL] : 8 * (ℓ₀ : ℝ) ≤ 8 * L)).trans
    (seven_eighths_le_minClassSize_balancedClassSizes hL h₀_act)
  have hbase_le : exp 1 * (L - 1) * exp (-(√c - √d) ^ 2 / (4 * L)) / t ≤ q₀ := by
    rw [div_le_iff₀ ht_pos]; have hmul := mul_le_mul_of_nonneg_left ht (show 0 ≤ q₀ by positivity)
    rw [show (2 : ℝ) - (√c - √d) ^ 2 / (4 * L) = 1 + 1 + -(√c - √d) ^ 2 / (4 * L) by ring, exp_add,
      exp_add] at hmul
    exact (le_of_eq (by dsimp [q₀]; field_simp [(exp_pos 1).ne'])).trans hmul
  have hring : ∀ m ∈ Icc k₁ n, ∫ G, sPost π p q (hammingRing n (bcs n L) ℓ₀ P₀ m : Set _) G ∂(sMeas
    p q P₀) ≤ 2 * q₀ ^ m := fun m hmIcc ↦ by
    obtain ⟨hm_ge, _⟩ := mem_Icc.mp hmIcc; have hm1 : 1 ≤ m := le_trans (by dsimp [k₁]; omega)
      hm_ge; have htn_lt_m : t * n < m := (Nat.lt_floor_add_one (t * n)).trans_le (mod_cast hm_ge);
      have hmax := max_card_prior_le_card_of_standard hπ h₀_act hP₀ (hammingRing n (bcs n L) ℓ₀ P₀
        m) (fun _ hP ↦ (mem_hammingRing_iff.mp hP).1); have hℓ_sub : ((ℓ₀ - 1 : ℕ) : ℝ) ≤ L - 1 :=
      (by rw [Nat.cast_sub hℓ1, Nat.cast_one]; linarith [show (ℓ₀ : ℝ) ≤ L from mod_cast hℓL]); have
      hcard : ((hammingRing n (bcs n L) ℓ₀ P₀ m).card : ℝ) ≤ (exp 1 * (L - 1) / t) ^ m :=
      (card_hammingRing_le_pow bcs_v h₀_act hP₀ hm1).trans <| pow_le_pow_left₀ (by positivity)
      ((div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hℓ_sub (by positivity)) (mul_pos
      ht_pos hn_pos) htn_lt_m.le).trans_eq (by field_simp [hn_pos.ne'])) m
    have haff : bernoulliHellingerAffinity p q ^ ((2 / 3 : ℝ) * minClassSize (bcs n L) ℓ₀ h₀_act *
      m) ≤ (exp (-(√c - √d) ^ 2 / (4 * L))) ^ m := by
      rw [← exp_nat_mul, show (m : ℝ) * (-(√c - √d) ^ 2 / (4 * L)) = -(m * (√c - √d) ^ 2 / (4 * L))
        by ring]; refine aff_rpow_le_exp (by positivity) ?_
      calc (m : ℝ) * (√c - √d) ^ 2 / (4 * L) =
            (2 / 3 : ℝ) * (7 * (n : ℝ) / (8 * L)) * m * ((3 / 7 : ℝ) * (√c - √d) ^ 2 / n) := by
              field_simp [hn_pos.ne', hL_pos.ne']; ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmMin_ge (by norm_num)) (Nat.cast_nonneg m)) hD_ge
          (by positivity) (by positivity)
    refine (integral_sbmPosterior_hammingRing_le bcs_v hπ.isPositivePriorOn h₀_act hP₀ p q
      hm1).trans ((mul_le_mul (mul_le_mul_of_nonneg_left (hmax.trans hcard) zero_le_two) haff
      (rpow_nonneg (bernoulliHellingerAffinity_nonneg p q) _) (by positivity)).trans ?_); rw
      [mul_assoc, ← mul_pow, div_mul_eq_mul_div]; exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hbase_le m) zero_le_two
  have hq₀_le : q₀ ≤ 1 / 2 := one_div_le_one_div_of_le two_pos
    (by linarith [add_one_le_exp (1 : ℝ)]); refine (sum_le_sum hring).trans ?_; rw [← mul_sum,
    mul_div_assoc]; refine (mul_le_mul_of_nonneg_left
    (sum_Icc_pow_le_div_one_sub (by positivity) (by linarith) k₁ n) zero_le_two).trans ?_
  have hq₀_pow : q₀ ^ k₁ ≤ (1 / 2 : ℝ) * exp (-k₁) := by
    rw [show q₀ = (1 / 2 : ℝ) * exp (-1) by dsimp [q₀]; rw [exp_neg]; ring, mul_pow, ← exp_nat_mul,
      mul_neg_one]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [k₁]; omega)).trans_eq (pow_one
      _)) (exp_pos _).le
  refine ((mul_le_mul_of_nonneg_left
    (div_le_div₀ (by positivity) hq₀_pow (by norm_num : (0 : ℝ) < 1 / 2) (by linarith))
    zero_le_two).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
    zero_le_two)
  linarith [show t * n < (k₁ : ℝ) by dsimp [k₁]; exact_mod_cast Nat.lt_floor_add_one (t * n),
    mul_pos ht_pos hn_pos]
private lemma integral_sbmPosterior_hammingBall_ks_ge_of_le (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n) (hs :
    KsStep n L ℓ₀ π P₀ p q c d) (hcond : 48 * (L : ℝ) ^ 2 * log L ≤ (√c - √d) ^ 2) (ht : 2 * ((L :
    ℝ) - 1) * exp (2 - (√c - √d) ^ 2 / (4 * L)) ≤ t) : 1 - (L : ℝ) * exp (-(√c - √d) ^ 2 * n / (48 *
    L ^ 2)) - 2 * exp (-t * n / 4) ≤ ∫ G, sbmPosterior π p q (hBall (tTot n (bcs n L)) ⌊t * n⌋₊ P₀ :
    Set _) G ∂(sMeas p q P₀) := by
  obtain ⟨hπ, h₀, hP₀, hp0, hp1, hq0, hq1, hp, hq, hcd⟩ := hs; have hn1 : 1 ≤ n := (by nlinarith);
    have hc := nonneg_of_eq_div hn1 hp0 hp; have hd := nonneg_of_eq_div hn1 hq0 hq; have h₀_act :=
    bcs_act hL hLn h₀; linarith [integral_sbmPosterior_compl_ks_le hL hLn hπ h₀ hP₀ hc hd hp hq
    (hcd.trans (by nlinarith [sq_nonneg (√c - √d)])) hcond,
    integral_sbmPosterior_sdiff_hammingBall_ks_le hL hLn hπ h₀ hP₀ hc hd hp hq hcd ht,
    (one_sub_compl_sub_sdiff_eq_integral_levelBall (k := ⌊t * n⌋₊) hπ.isPositivePriorOn hp0 hp1 hq0
    hq1 h₀_act P₀).trans_le (integral_levelBall_le_integral_totalBall hπ.isPositivePriorOn.nonneg p
    q h₀_act P₀)]
/-- Expected posterior concentration on $B_{n,\lfloor a n \rfloor}(P_0)$ at the sharp rate $a$. -/
theorem integral_sbmPosterior_hammingBall_ks_ge_sharp_rate (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n) (hπ :
    IsStandardSbmPrior n (balancedClassSizes n L) π) (h₀ : ℓ₀ ∈ Icc 1 L) (hP₀ : P₀ ∈ thetaAtLevel n
    (balancedClassSizes n L) ℓ₀) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 :
    (q : ℝ) < 1) (hp : (p : ℝ) = c / n) (hq : (q : ℝ) = d / n) (hcd : c * d / (4 * n) ≤ (1 / 14 : ℝ)
    * (√c - √d) ^ 2) (hcond : 48 * (L : ℝ) ^ 2 * log L ≤ (√c - √d) ^ 2) :
    let a := 2 * ((L : ℝ) - 1) * exp (2 - (√c - √d) ^ 2 / (4 * L))
    1 - (L : ℝ) * exp (-(√c - √d) ^ 2 * n / (48 * L ^ 2)) - 2 * exp (-a * n / 4) ≤ ∫ G, sbmPosterior
    π p q (hammingBall (thetaTotal n (balancedClassSizes n L)) ⌊a * n⌋₊ P₀ : Set _) G ∂(sbmMeasure p
    q P₀) := integral_sbmPosterior_hammingBall_ks_ge_of_le hL hLn ⟨hπ, h₀, hP₀, hp0, hp1, hq0, hq1,
    hp, hq, hcd⟩ hcond le_rfl
/-- Expected posterior concentration on $B_{n,\lfloor \delta n \rfloor}(P_0)$ at rate $\delta$. -/
theorem integral_sbmPosterior_hammingBall_ks_ge_delta_rate (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n) (hπ :
    IsStandardSbmPrior n (balancedClassSizes n L) π) (h₀ : ℓ₀ ∈ Icc 1 L) (hP₀ : P₀ ∈ thetaAtLevel n
    (balancedClassSizes n L) ℓ₀) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 :
    (q : ℝ) < 1) (hp : (p : ℝ) = c / n) (hq : (q : ℝ) = d / n) (hcd : c * d / (4 * n) ≤ (1 / 14 : ℝ)
    * (√c - √d) ^ 2) (hcond : 48 * (L : ℝ) ^ 2 * log L ≤ (√c - √d) ^ 2) :
    let δ := 2 * ((L : ℝ) - 1) * exp (2 - (√c - √d) ^ 2 / (16 * (L : ℝ) ^ 2 * ((L : ℝ) - 1)))
    1 - (L : ℝ) * exp (-(√c - √d) ^ 2 * n / (48 * L ^ 2)) - 2 * exp (-δ * n / 4) ≤ ∫ G, sbmPosterior
    π p q (hammingBall (thetaTotal n (balancedClassSizes n L)) ⌊δ * n⌋₊ P₀ : Set _) G ∂(sbmMeasure p
    q P₀) := integral_sbmPosterior_hammingBall_ks_ge_of_le hL hLn ⟨hπ, h₀, hP₀, hp0, hp1, hq0, hq1,
    hp, hq, hcd⟩ hcond (sharp_rate_le_delta_rate hL c d)
private lemma prob_mem_enlargeSet_ks_ge_of_le (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n) (hs : KsStep n L ℓ₀
    π P₀ p q c d) (hcond : 48 * (L : ℝ) ^ 2 * log L ≤ (√c - √d) ^ 2) (ht : 2 * ((L : ℝ) - 1) * exp
    (2 - (√c - √d) ^ 2 / (4 * L)) ≤ t) (D : SimpleGraph (Fin n) → Set (FP n)) (hα1 : α < 1) (hcred :
    ∀ G, 1 - α ≤ sbmPosterior π p q (D G) G) : 1 - (1 / (1 - α)) * ((L : ℝ) * exp (-(√c - √d) ^ 2 *
    n / (48 * L ^ 2)) + 2 * exp (-t * n / 4)) ≤ (sMeas p q P₀).real {G | P₀ ∈ enlargeSet (tTot n
    (bcs n L)) ⌊t * n⌋₊ (D G)} := by
  have hball := integral_sbmPosterior_hammingBall_ks_ge_of_le hL hLn hs hcond ht; simp_rw
    [sbmPosterior_def] at hcred hball; set err := (L : ℝ) * exp (-(√c - √d) ^ 2 * n / (48 * L ^ 2))
    + 2 * exp (-t * n / 4); have hcov := prob_mem_enlargeSet_ge_of_ball_contraction (x_n := err)
    (sMeas p q P₀) hs.1.isPositivePriorOn.nonneg (sbmLikelihood_nonneg p q) (tTot n (bcs n L))
    (thetaAtLevel_subset_thetaTotal (bcs_act hL hLn hs.2.1) hs.2.2.1) ⌊t * n⌋₊ D hα1 hcred
    (by dsimp [err]; linarith); linarith [show 1 - (1 / (1 - α)) * err = 1 - err / (1 - α) by ring]
/-- Frequentist coverage bound for $\lfloor a n \rfloor$-enlarged $(1 - \alpha)$-credible sets. -/
theorem prob_mem_enlargeSet_ks_ge (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n) (hπ : IsStandardSbmPrior n
    (balancedClassSizes n L) π) (h₀ : ℓ₀ ∈ Icc 1 L) (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n
    L) ℓ₀) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hp : (p
    : ℝ) = c / n) (hq : (q : ℝ) = d / n) (hcd : c * d / (4 * n) ≤ (1 / 14 : ℝ) * (√c - √d) ^ 2)
    (hcond : 48 * (L : ℝ) ^ 2 * log L ≤ (√c - √d) ^ 2) (D : SimpleGraph (Fin n) → Set _) (hα1 : α <
    1) (hcred : ∀ G, 1 - α ≤ sbmPosterior π p q (D G) G) :
    let a := 2 * ((L : ℝ) - 1) * exp (2 - (√c - √d) ^ 2 / (4 * L))
    1 - (1 / (1 - α)) * ((L : ℝ) * exp (-(√c - √d) ^ 2 * n / (48 * L ^ 2)) + 2 * exp (-a * n / 4)) ≤
    (sbmMeasure p q P₀).real {G | P₀ ∈ enlargeSet (thetaTotal n (balancedClassSizes n L)) ⌊a * n⌋₊
    (D G)} := prob_mem_enlargeSet_ks_ge_of_le hL hLn ⟨hπ, h₀, hP₀, hp0, hp1, hq0, hq1, hp, hq, hcd⟩
    hcond le_rfl D hα1 hcred
/-- Uniform `IsConfidenceRegion` guarantee for $\lfloor a n \rfloor$-enlarged credible sets. -/
theorem isConfidenceRegion_enlargeSet_ks (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n) (hπ : IsStandardSbmPrior
    n (balancedClassSizes n L) π) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 :
    (q : ℝ) < 1) (hp : (p : ℝ) = c / n) (hq : (q : ℝ) = d / n) (hcd : c * d / (4 * n) ≤ (1 / 14 : ℝ)
    * (√c - √d) ^ 2) (hcond : 48 * (L : ℝ) ^ 2 * log L ≤ (√c - √d) ^ 2) (D : SimpleGraph (Fin n) →
    Set _) (hα1 : α < 1) (hcred : ∀ G, 1 - α ≤ sbmPosterior π p q (D G) G) :
    let a := 2 * ((L : ℝ) - 1) * exp (2 - (√c - √d) ^ 2 / (4 * L))
    let err := ((L : ℝ) * exp (-(√c - √d) ^ 2 * n / (48 * L ^ 2)) + 2 * exp (-a * n / 4)) / (1 - α)
    IsConfidenceRegion (sbmMeasure p q) (thetaTotal n (balancedClassSizes n L) : Set _) (fun G ↦
    enlargeSet (thetaTotal n (balancedClassSizes n L)) ⌊a * n⌋₊ (D G)) err := by
  intro a err; simp_rw [sbmPosterior_def] at hcred; refine
    isConfidenceRegion_enlargeSet_of_ball_contraction (sMeas p q) hπ.isPositivePriorOn.nonneg
    (sbmLikelihood_nonneg p q) (tTot n (bcs n L)) ⌊a * n⌋₊ D hα1 hcred fun P hP ↦ ?_; obtain ⟨ℓ,
    hℓ_act, hP_ℓ⟩ := mem_thetaTotal_iff.mp hP; have hball :=
    integral_sbmPosterior_hammingBall_ks_ge_sharp_rate hL hLn hπ
    (activeLevels_balancedClassSizes_eq (by omega) hLn ▸ hℓ_act) hP_ℓ hp0 hp1 hq0 hq1 hp hq hcd
    hcond; dsimp only at hball; simp_rw [← sbmPosterior_def]; linarith
/-- Coverage lower bound for $\lfloor \delta n \rfloor$-enlarged $(1 - \alpha)$-credible sets. -/
theorem prob_mem_enlargeSet_ks_delta_ge (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n) (hπ : IsStandardSbmPrior
    n (balancedClassSizes n L) π) (h₀ : ℓ₀ ∈ Icc 1 L) (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes
    n L) ℓ₀) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hp :
    (p : ℝ) = c / n) (hq : (q : ℝ) = d / n) (hcd : c * d / (4 * n) ≤ (1 / 14 : ℝ) * (√c - √d) ^ 2)
    (hcond : 48 * (L : ℝ) ^ 2 * log L ≤ (√c - √d) ^ 2) (D : SimpleGraph (Fin n) → Set _) (hα1 : α <
    1) (hcred : ∀ G, 1 - α ≤ sbmPosterior π p q (D G) G) :
    let δ := 2 * ((L : ℝ) - 1) * exp (2 - (√c - √d) ^ 2 / (16 * (L : ℝ) ^ 2 * ((L : ℝ) - 1)))
    1 - (1 / (1 - α)) * ((L : ℝ) * exp (-(√c - √d) ^ 2 * n / (48 * L ^ 2)) + 2 * exp (-δ * n / 4)) ≤
    (sbmMeasure p q P₀).real {G | P₀ ∈ enlargeSet (thetaTotal n (balancedClassSizes n L)) ⌊δ * n⌋₊
    (D G)} := prob_mem_enlargeSet_ks_ge_of_le hL hLn ⟨hπ, h₀, hP₀, hp0, hp1, hq0, hq1, hp, hq, hcd⟩
    hcond (sharp_rate_le_delta_rate hL c d) D hα1 hcred
end FiniteSample
/-- Concrete Kesten–Stigum SBM refuting the printed $\le$ direction on Hamming-ball mass. -/
theorem exists_sbmPosterior_hammingBall_gt_printed_le_bound : ∃ (n L ℓ₀ k₀ : ℕ) (π : Finpartition
    (univ : Finset (Fin n)) → ℝ) (P₀ : Finpartition (univ : Finset (Fin n))) (p q : unitInterval) (c
    d δ : ℝ), 2 ≤ ℓ₀ ∧ ℓ₀ ≤ L ∧ 4 * L ^ 2 ≤ n ∧ IsStandardSbmPrior n (balancedClassSizes n L) π ∧ P₀
    ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀ ∧ (0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ 0 < (q : ℝ) ∧ (q :
    ℝ) < 1) ∧ ((p : ℝ) = c / n ∧ (q : ℝ) = d / n ∧ c * d / (4 * n) ≤ (1 / 14 : ℝ) * (√c - √d) ^ 2 ∧
    48 * (L : ℝ) ^ 2 * log L ≤ (√c - √d) ^ 2) ∧ ((k₀ : ℝ) = δ * n / ((ℓ₀ : ℝ) * ((ℓ₀ : ℝ) - 1)) ∧ 2
    ≤ δ * n / ((L : ℝ) * ((L : ℝ) - 1)) ∧ √(2 * L * ((L : ℝ) - 1) / (δ * n)) ≤ -1 - log 2 + log δ -
    log ((L : ℝ) - 1) + (√c - √d) ^ 2 / (16 * (L : ℝ) ^ 2 * ((L : ℝ) - 1))) ∧ 1 - (L : ℝ) * exp
    (-(√c - √d) ^ 2 * n / (48 * L ^ 2)) - 2 * exp (-δ * (-1 - log 2 + log δ - log ((L : ℝ) - 1) +
    (√c - √d) ^ 2 / (16 * (L : ℝ) ^ 2 * ((L : ℝ) - 1))) * n / 4) < ∫ G, sbmPosterior π p q
    (hammingBall (thetaTotal n (balancedClassSizes n L)) ⌊δ * n⌋₊ P₀ : Set _) G ∂(sbmMeasure p q P₀)
    := by
  let n := 200; let L := 2
  have h₂_act : 2 ∈ activeLevels n (bcs n L) :=
    mem_activeLevels_balancedClassSizes_of_four_mul_sq_le (by decide) (by decide) (by decide);
    obtain ⟨P₀, hP₀⟩ := nonempty_thetaAtLevel bcs_v h₂_act; let π := sbmHierarchicalPrior n (bcs n
    L); have hπ : IsStandardSbmPrior n (balancedClassSizes n L) π :=
    isStandardSbmPrior_sbmHierarchicalPrior bcs_v ⟨2, h₂_act⟩
  let p : unitInterval := ⟨169 / 200, by norm_num⟩; let q : unitInterval := ⟨1 / 200, by norm_num⟩
  have hsq : (√(169 : ℝ) - √(1 : ℝ)) ^ 2 = 144 :=
    (by rw [show (169 : ℝ) = 13 ^ 2 by norm_num, sqrt_sq (by norm_num), sqrt_one]; norm_num)
  have hball_eq : hammingBall (thetaTotal n (balancedClassSizes n L)) ⌊(1 : ℝ) * n⌋₊ P₀ = thetaTotal
    n (balancedClassSizes n L) := by
    rw [show ⌊(1 : ℝ) * n⌋₊ = n by norm_num [n]]; ext P; simp only [mem_hammingBall_iff,
      and_iff_left_iff_imp]; exact fun _ ↦ partHammingDist_le_n P₀ P
  refine ⟨n, L, 2, 100, π, P₀, p, q, 169, 1, 1, by decide, by decide, by decide, hπ, hP₀,
    ⟨by norm_num [p], by norm_num [p], by norm_num [q], by norm_num [q]⟩,
    ⟨by norm_num [p, n], by norm_num [q, n], by rw [hsq]; norm_num [n],
      by rw [hsq]; push_cast [L]; linarith [log_two_lt_d9]⟩,
    ⟨by norm_num [n], by norm_num [n, L], ?_⟩, ?_⟩
  · rw [hsq]; push_cast [n, L]; rw [log_one, show (2 : ℝ) - 1 = 1 by norm_num, log_one]
    linarith [log_two_lt_d9, show √(2 * 2 * 1 / (1 * (200 : ℝ))) ≤ 1 / 2 by
      rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact sqrt_le_sqrt (by norm_num)]
  · rw [hball_eq]; simp_rw [sbmPosterior_thetaTotal_eq_one hπ.isPositivePriorOn (p := p) (q := q)
      (by norm_num [p]) (by norm_num [p]) (by norm_num [q]) (by norm_num [q])]; simp only
      [integral_const, probReal_univ, smul_eq_mul, mul_one, sub_sub]; exact sub_lt_self 1
      (by positivity)
/-- Explicit diverging signal sequence (`L = 2`) violating the Kesten–Stigum condition. -/
theorem not_eventually_ks_sufficient_condition_of_fast_divergence :
    let Δ : ℕ → ℝ := fun n ↦ 128 * log ((n : ℝ) + 2)
    let δ : ℕ → ℝ := fun n ↦ 2 * exp (2 - Δ n / 64)
    Tendsto Δ atTop atTop ∧ Tendsto δ atTop (𝓝 0) ∧ (∀ᶠ n in atTop, -1 - log 2 + log (δ n) - log ((2
    : ℝ) - 1) + Δ n / 64 < √(4 / (δ n * n))) ∧ ¬ (∀ᶠ n in atTop, √(4 / (δ n * n)) ≤ -1 - log 2 + log
    (δ n) - log ((2 : ℝ) - 1) + Δ n / 64) := by
  intro Δ δ; have hΔ_top : Tendsto Δ atTop atTop := (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul_atTop (by norm_num)
  have hδ_zero : Tendsto δ atTop (𝓝 0) := by
    have hbot : Tendsto (fun n ↦ 2 - Δ n / 64) atTop atBot := (tendsto_const_nhds.add_atBot
      (tendsto_neg_atTop_atBot.comp (hΔ_top.atTop_div_const (by norm_num)))).congr fun _ ↦
      (sub_eq_add_neg _ _).symm; simpa [δ, mul_zero] using (tendsto_exp_atBot.comp hbot).const_mul 2
  have hev_lt : ∀ᶠ n in atTop, -1 - log 2 + log (δ n) - log ((2 : ℝ) - 1) + Δ n / 64 < √(4 / (δ n *
    n)) := (eventually_ge_atTop 18).mono fun n hn ↦ by
    rw [show -1 - log 2 + log (δ n) - log ((2 : ℝ) - 1) + Δ n / 64 = 1 by
      dsimp [δ]; rw
        [log_mul two_pos.ne' (exp_pos _).ne', log_exp, show (2 : ℝ) - 1 = 1 by norm_num, log_one];
        ring]
    have hδ_eq : δ n = 2 * exp 2 / ((n : ℝ) + 2) ^ 2 := by
      dsimp [δ, Δ]; rw [show 128 * log ((n : ℝ) + 2) / 64 = log (((n : ℝ) + 2) ^ 2) by
        rw [log_pow]; ring, sub_eq_add_neg, exp_add, exp_neg,
        exp_log (pow_pos (by positivity) 2), mul_div_assoc, div_eq_mul_inv]
    have h2e2 : 2 * exp 2 < 18 := by
      have : exp 2 = exp 1 * exp 1 := (by rw [← exp_add]; norm_num); nlinarith [exp_one_lt_d9,
        exp_pos 1]
    have hn_r : (18 : ℝ) ≤ n := mod_cast hn; have hδn_pos : 0 < δ n * n := mul_pos
      (by dsimp [δ]; positivity) (by linarith); have hδn_lt1 : δ n * n < 1 :=
      (by rw [hδ_eq, div_mul_eq_mul_div, div_lt_one (by positivity)]; nlinarith)
    linarith [show (2 : ℝ) ≤ √(4 / (δ n * n)) by
      rw [← sqrt_sq zero_le_two, show (2 : ℝ) ^ 2 = 4 by norm_num]; exact sqrt_le_sqrt
        ((lt_div_iff₀ hδn_pos).mpr (by linarith)).le]
  exact ⟨hΔ_top, hδ_zero, hev_lt, fun hge ↦
    let ⟨_, hN⟩ := (hev_lt.and hge).exists; not_lt_of_ge hN.2 hN.1⟩
private lemma finpartitionOfLabelVec_cast {n a b : ℕ} (h : a = b) (v : Fin n → Fin a) :
    finpartitionOfLabelVec (fun i ↦ Fin.cast h (v i)) = finpartitionOfLabelVec v := by subst h; rfl
private lemma exists_aligned_labeling {n ℓ : ℕ} {P Q : FP n} (hP : P.parts.card = ℓ) (hQ :
    Q.parts.card = ℓ) {u : Fin n → Fin ℓ} (hu : Function.Surjective u) (hPu : finpartitionOfLabelVec
    u = P) : ∃ v : Fin n → Fin ℓ, Function.Surjective v ∧ finpartitionOfLabelVec v = Q ∧
    labelHammingDist u v = partHammingDist P Q := by
  obtain ⟨u₀, v₀, hu₀, hPu₀, hv₀, hQv₀, hPQ⟩ := exists_labelings_partHammingDist_eq P Q; let u₁ :
    Fin n → Fin ℓ := fun i ↦ Fin.cast hP (u₀ i); let v₁ : Fin n → Fin ℓ := fun i ↦ Fin.cast hQ (v₀
    i); have hu₁ : Function.Surjective u₁ := (Fin.castOrderIso hP).surjective.comp hu₀; have hPu₁ :
    finpartitionOfLabelVec u₁ = P := (finpartitionOfLabelVec_cast hP u₀).trans hPu₀; obtain ⟨σ, hσ⟩
    := labelSetoid_iff.mp ((finpartitionOfLabelVec_eq_iff_labelSetoid hu hu₁).mp (hPu.trans
    hPu₁.symm)); refine ⟨fun i ↦ σ (v₁ i), σ.surjective.comp ((Fin.castOrderIso hQ).surjective.comp
    hv₀), (finpartitionOfLabelVec_eq_of_labelSetoid (labelSetoid_iff.mpr ⟨σ, fun _ ↦ rfl⟩)).trans
    ((finpartitionOfLabelVec_cast hQ v₀).trans hQv₀), ?_⟩; rw [← hPQ, labelHammingDist_def,
    labelHammingDist_def]; congr 1; ext i; simp only [mem_filter, mem_univ, true_and, hσ i, ne_eq,
    Fin.val_inj, σ.apply_eq_iff_eq]; simp [u₁, v₁, Fin.ext_iff]
/-- Triangle inequality for `partHammingDist` on partitions with the same number of blocks `ℓ`. -/
theorem partHammingDist_triangle_of_card_eq {n ℓ : ℕ} {P Q R : Finpartition (univ : Finset (Fin n))}
    (hP : P.parts.card = ℓ) (hQ : Q.parts.card = ℓ) (hR : R.parts.card = ℓ) : partHammingDist P R ≤
    partHammingDist P Q + partHammingDist Q R := by
  obtain ⟨v, hv, hQv⟩ := exists_surjective_labelVec_of_finpartition Q hQ; obtain ⟨u, hu, hPu, hQP⟩
    := exists_aligned_labeling hQ hP hv hQv; obtain ⟨w, hw, hRw, hQR⟩ := exists_aligned_labeling hQ
    hR hv hQv
  have htri : labelHammingDist u w ≤ labelHammingDist v u + labelHammingDist v w := by
    classical
    simp only [labelHammingDist_def]; refine (card_le_card (t := (univ.filter fun i : Fin n ↦
      (v i : ℕ) ≠ (u i : ℕ)) ∪ (univ.filter fun i : Fin n ↦ (v i : ℕ) ≠ (w i : ℕ))) fun i hi ↦
      ?_).trans (card_union_le _ _); rw [mem_filter] at hi; rw [mem_union, mem_filter, mem_filter]
    by_cases hvu : (v i : ℕ) = (u i : ℕ)
    · exact Or.inr ⟨mem_univ i, fun hvw ↦ hi.2 (hvu.symm.trans hvw)⟩
    · exact Or.inl ⟨mem_univ i, hvu⟩
  rw [hQP, partHammingDist_comm Q P, hQR] at htri; exact (partHammingDist_le_of_labelings hu hPu hw
    hRw).trans htri
/-- Two-stage modal Hamming-ball partition estimator selecting $\hat\ell$ and $\hat P$. -/
noncomputable def sbmBallEstimator (n : ℕ) (M : ∀ ℓ, Finset (Fin ℓ → ℕ))
    (π : Finpartition (univ : Finset (Fin n)) → ℝ) (p q : unitInterval) (k : ℕ)
    (G : SimpleGraph (Fin n)) : Finpartition (univ : Finset (Fin n)) :=
  if hL : (activeLevels n M).Nonempty then
    let ℓhat := (exists_max_image (activeLevels n M)
      (fun ℓ ↦ sbmPosterior π p q (thetaAtLevel n M ℓ : Set _) G) hL).choose
    if hT : (thetaAtLevel n M ℓhat).Nonempty then (exists_max_image (thetaAtLevel n M ℓhat)
      (fun P ↦ sbmPosterior π p q (hammingBall (thetaAtLevel n M ℓhat) k P : Set _) G) hT).choose
    else ⊤ else ⊤
/-- Definitional unfolding of `sbmBallEstimator`. -/
theorem sbmBallEstimator_def (n : ℕ) (M : ∀ ℓ, Finset (Fin ℓ → ℕ))
    (π : Finpartition (univ : Finset (Fin n)) → ℝ) (p q : unitInterval) (k : ℕ)
    (G : SimpleGraph (Fin n)) : sbmBallEstimator n M π p q k G =
      (if hL : (activeLevels n M).Nonempty then
        let ℓhat := (exists_max_image (activeLevels n M)
          (fun ℓ ↦ sbmPosterior π p q (thetaAtLevel n M ℓ : Set _) G) hL).choose
        if hT : (thetaAtLevel n M ℓhat).Nonempty then (exists_max_image (thetaAtLevel n M ℓhat)
          (fun P ↦ sbmPosterior π p q (hammingBall (thetaAtLevel n M ℓhat) k P : Set _) G)
          hT).choose else ⊤ else ⊤) := by rfl
/-- Level selection and `2 * k` Hamming-distance guarantee for `sbmBallEstimator`. -/
theorem partHammingDist_sbmBallEstimator_le_two_mul {n ℓ₀ k : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)} (hM :
    ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m) {π : Finpartition (univ : Finset (Fin n)) → ℝ} (hπ : ∀
    P, 0 ≤ π P) {p q : unitInterval} (h₀ : ℓ₀ ∈ activeLevels n M) {P₀ : Finpartition (univ : Finset
    (Fin n))} (hP₀ : P₀ ∈ thetaAtLevel n M ℓ₀) {G : SimpleGraph (Fin n)} (hball : 1 / 2 <
    sbmPosterior π p q (hammingBall (thetaAtLevel n M ℓ₀) k P₀ : Set _) G) : sbmBallEstimator n M π
    p q k G ∈ thetaAtLevel n M ℓ₀ ∧ partHammingDist (sbmBallEstimator n M π p q k G) P₀ ≤ 2 * k :=
    by
  have hlevel : 1 / 2 < sPost π p q (tAL n M ℓ₀ : Set _) G := hball.trans_le (sbmPosterior_mono hπ p
    q (fun _ hP ↦ (mem_hammingBall_iff.mp hP).1) G); have hL : (activeLevels n M).Nonempty := ⟨ℓ₀,
    h₀⟩; have hT₀ : (tAL n M ℓ₀).Nonempty := ⟨P₀, hP₀⟩; let ℓhat := (exists_max_image (activeLevels
    n M) (fun ℓ ↦ sPost π p q (tAL n M ℓ : Set _) G) hL).choose
  have hℓhat_eq : ℓhat = ℓ₀ := by
    by_contra hne; have hspec := (exists_max_image (activeLevels n M) (fun ℓ ↦ sPost π p q (tAL n M
      ℓ : Set _) G) hL).choose_spec.2 ℓ₀ h₀; linarith [sbmPosterior_add_le_one_of_disjoint hπ p q
      (disjoint_coe.mpr (disjoint_thetaAtLevel hM hne)) G]
  set Phat := sbmBallEstimator n M π p q k G
  have hPhat_spec : Phat ∈ tAL n M ℓ₀ ∧ ∀ P ∈ tAL n M ℓ₀, sPost π p q (hBall (tAL n M ℓ₀) k P : Set
    _) G ≤ sPost π p q (hBall (tAL n M ℓ₀) k Phat : Set _) G := by
    have heq : Phat = (exists_max_image (tAL n M ℓ₀) (fun P ↦ sPost π p q (hBall (tAL n M ℓ₀) k P :
      Set _) G) hT₀).choose := by
      simp only [Phat, sbmBallEstimator_def, hL, ↓reduceDIte]; change (if hT : (tAL n M
        ℓhat).Nonempty then (exists_max_image (tAL n M ℓhat) (fun P ↦ sPost π p q (hBall (tAL n M
        ℓhat) k P : Set _) G) hT).choose else ⊤) = _; subst hℓhat_eq; simp [hT₀]
    rw [heq]; exact (exists_max_image _ _ hT₀).choose_spec
  refine ⟨hPhat_spec.1, ?_⟩; have hnot_disj : ¬ Disjoint (hBall (tAL n M ℓ₀) k Phat : Set (FP n))
    (hBall (tAL n M ℓ₀) k P₀ : Set _) := fun hdisj ↦
    (by linarith [hPhat_spec.2 P₀ hP₀, sbmPosterior_add_le_one_of_disjoint hπ p q hdisj G]); obtain
    ⟨Q, hQ1, hQ2⟩ := Set.not_disjoint_iff.mp hnot_disj; rw [mem_coe, mem_hammingBall_iff] at hQ1 hQ2
  have htri := partHammingDist_triangle_of_card_eq (card_parts_of_mem_thetaAtLevel hM hPhat_spec.1)
    (card_parts_of_mem_thetaAtLevel hM hQ1.1) (card_parts_of_mem_thetaAtLevel hM hP₀)
  rw [partHammingDist_comm Q P₀] at htri; omega

section RecoveryAsymptotics
variable {L : ℕ} {ℓ₀ : ℕ → ℕ} {p q : ℕ → unitInterval}
  {π : ∀ n, Finpartition (univ : Finset (Fin n)) → ℝ}
  {P₀ : ∀ n, Finpartition (univ : Finset (Fin n))}
private lemma recoversCount_sbmBallEstimator_ks {c d t : ℕ → ℝ} (hL : 2 ≤ L) (h : ∀ᶠ n in atTop,
    KsStep n L (ℓ₀ n) (π n) (P₀ n) (p n) (q n) (c n) (d n)) (hcond : ∀ᶠ n in atTop, 48 * (L : ℝ) ^ 2
    * log L ≤ (√(c n) - √(d n)) ^ 2) (ht : ∀ᶠ n in atTop, 2 * ((L : ℝ) - 1) * exp (2 - (√(c n) - √(d
    n)) ^ 2 / (4 * L)) ≤ t n) (htn : Tendsto (fun n ↦ t n * n) atTop atTop) (h2k : ∀ᶠ n in atTop, 2
    * ⌊t n * n⌋₊ ≤ n) : RecoversCount p q P₀ (fun n ↦ sbmBallEstimator n (bcs n L) (π n) (p n) (q n)
    ⌊t n * n⌋₊) (fun n ↦ n - 2 * ⌊t n * n⌋₊) := by
  classical
  let k : ℕ → ℕ := fun n ↦ ⌊t n * n⌋₊
  let est := fun n ↦ sbmBallEstimator n (bcs n L) (π n) (p n) (q n) (k n)
  have hpow : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul 2
  have hexp : Tendsto (fun n ↦ 2 * exp (-t n * n / 4)) atTop (𝓝 0) := by
    have hbot : Tendsto (fun n ↦ -t n * n / 4) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (htn.atTop_div_const (by norm_num : (0 : ℝ) < 4))).congr fun _ ↦
      (by simp only [Function.comp_apply]; ring); simpa [mul_zero] using (tendsto_exp_atBot.comp
      hbot).const_mul 2
  have hlow : Tendsto (fun n ↦ 1 - 2 * (1 / 2 : ℝ) ^ n - 2 * exp (-t n * n / 4)) atTop (𝓝 1) :=
    (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).sub hexp)
  have hpost : Tendsto (fun n ↦ ∫ G, sPost (π n) (p n) (q n) (hBall (tAL n (bcs n L) (ℓ₀ n)) (k n)
    (P₀ n) : Set _) G ∂(sMeas (p n) (q n) (P₀ n))) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds (((h.and
      (eventually_ge_atTop (4 * L ^ 2))).and (hcond.and ht)).mono fun n ⟨⟨⟨hπ, h₀, hP₀, hp0, hp1,
      hq0, hq1, hp, hq, hcd⟩, hLn⟩, hcn, htn_ge⟩ ↦ ?_) (h.mono fun n ⟨hπ, _⟩ ↦ (integral_mono
      Integrable.of_finite Integrable.of_finite fun G ↦ (sbmPosterior_mem_Icc
      hπ.isPositivePriorOn.nonneg _ _ _ G).2).trans_eq (by simp)); have hn1 : 1 ≤ n :=
      (by nlinarith); have hc := nonneg_of_eq_div hn1 hp0 hp; have hd := nonneg_of_eq_div hn1 hq0 hq
    have hzpow : (L : ℝ) ^ ((1 : ℤ) - n) ≤ 2 * (1 / 2 : ℝ) ^ n := by
      rw [show (1 : ℤ) - n = -((n - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]; refine
        (inv_anti₀ (by positivity) (pow_le_pow_left₀ zero_le_two (mod_cast hL) (n - 1))).trans_eq ?_
      rw [← inv_pow, one_div]; conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      ring
    linarith [(integral_sbmPosterior_compl_ks_le_zpow hL hLn hπ h₀ hP₀ hc hd hp hq
      (hcd.trans (by nlinarith [sq_nonneg (√(c n) - √(d n))])) hcn).trans hzpow,
      integral_sbmPosterior_sdiff_hammingBall_ks_le hL hLn hπ h₀ hP₀ hc hd hp hq hcd htn_ge,
      (one_sub_compl_sub_sdiff_eq_integral_levelBall (k := k n) hπ.isPositivePriorOn hp0 hp1 hq0 hq1
      (bcs_act hL hLn h₀) (P₀ n)).le]
  let ℓ₀_fn : ℕ → ℕ := fun n ↦ (P₀ n).parts.card; let ℓhat_fn : ∀ n, SimpleGraph (Fin n) → ℕ := fun
    n G ↦ (est n G).parts.card; let θ₀' : ∀ n, Fin n → Fin (ℓ₀_fn n) := fun n ↦
    (exists_surjective_labelVec_of_finpartition (P₀ n) rfl).choose; have hθ₀' : ∀ n,
    Function.Surjective (θ₀' n) ∧ finpartitionOfLabelVec (θ₀' n) = P₀ n := fun n ↦
    (exists_surjective_labelVec_of_finpartition (P₀ n) rfl).choose_spec
  have hex_est' : ∀ n G, ∃ η : Fin n → Fin (ℓhat_fn n G), Function.Surjective η ∧
    finpartitionOfLabelVec η = est n G ∧ (ℓhat_fn n G = ℓ₀_fn n → 2 * k n ≤ n → partHammingDist (est
    n G) (P₀ n) ≤ 2 * k n → n - 2 * k n ≤ #{i : Fin n | (η i : ℕ) = (θ₀' n i : ℕ)}) := fun n G ↦ by
    by_cases hcard : ℓhat_fn n G = ℓ₀_fn n
    · obtain ⟨η, hη_s, hη_p, hdist⟩ := exists_aligned_labeling (P := P₀ n) (Q := est n G) hcard.symm
        rfl ((Fin.castOrderIso hcard.symm).surjective.comp (hθ₀' n).1) ((finpartitionOfLabelVec_cast
        hcard.symm (θ₀' n)).trans (hθ₀' n).2); refine ⟨η, hη_s, hη_p, fun _ _ hham ↦ ?_⟩
      have hpart : #{i : Fin n | (η i : ℕ) = (θ₀' n i : ℕ)} + labelHammingDist (Fin.castOrderIso
        hcard.symm ∘ θ₀' n) η = n := by
        rw [labelHammingDist_def]; simpa [eq_comm] using card_filter_add_card_filter_not (s := (univ
          : Finset (Fin n))) (p := fun i : Fin n ↦ (η i : ℕ) = (θ₀' n i : ℕ))
      rw [hdist, partHammingDist_comm] at hpart; omega
    · obtain ⟨η, hη_s, hη_p⟩ := exists_surjective_labelVec_of_finpartition (est n G) rfl; exact ⟨η,
        hη_s, hη_p, fun hc ↦ absurd hc hcard⟩
  rw [recoversCount_def]; refine ⟨ℓ₀_fn, ℓhat_fn, θ₀', fun n G ↦ (hex_est' n G).choose, hθ₀', fun n
    G ↦ ⟨(hex_est' n G).choose_spec.1, (hex_est' n G).choose_spec.2.1⟩, ?_⟩; let a' : ℕ → ℝ := fun n
    ↦ 1 - ∫ G, sPost (π n) (p n) (q n) (hBall (tAL n (bcs n L) (ℓ₀ n)) (k n) (P₀ n) : Set _) G
    ∂(sMeas (p n) (q n) (P₀ n))
  have ha_lim : Tendsto (fun n ↦ 1 - a' n / (1 / 3 : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto a' atTop (𝓝 0) :=
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpost); simpa using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (h0.div_const (1 / 3 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ha_lim tendsto_const_nhds (((h.and
    (eventually_ge_atTop (4 * L ^ 2))).and h2k).mono fun n ⟨⟨⟨hπ, h₀, hP₀_mem, _⟩, hLn⟩, hk_le⟩ ↦
    ?_) (Eventually.of_forall fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq
    probReal_univ); refine (prob_posterior_ge_one_sub_of_expectation_ge (sMeas (p n) (q n) (P₀ n))
    (sPost (π n) (p n) (q n) (hBall (tAL n (bcs n L) (ℓ₀ n)) (k n) (P₀ n) : Set _)) (fun G ↦
    (sbmPosterior_mem_Icc hπ.isPositivePriorOn.nonneg _ _ _ G).2) (a := a' n) (r := 1 / 3)
    (by norm_num) (by dsimp [a']; linarith)).trans (measureReal_mono fun G hG ↦ ?_); have hgt : 1 /
    2 < sPost (π n) (p n) (q n) (hBall (tAL n (bcs n L) (ℓ₀ n)) (k n) (P₀ n) : Set _) G :=
    (by change 1 - (1 / 3 : ℝ) ≤ _ at hG; linarith); obtain ⟨hest_mem, hham⟩ :=
    partHammingDist_sbmBallEstimator_le_two_mul bcs_v hπ.isPositivePriorOn.nonneg (bcs_act hL hLn
    h₀) hP₀_mem hgt; exact (hex_est' n G).choose_spec.2.2 ((card_parts_of_mem_thetaAtLevel bcs_v
    hest_mem).trans (card_parts_of_mem_thetaAtLevel bcs_v hP₀_mem).symm) hk_le hham
/-- Frequentist almost-exact recovery when $(\sqrt{c_n} - \sqrt{d_n})^2 \to \infty$. -/
theorem recoversAlmostExactly_sbmBallEstimator_ks {c d : ℕ → ℝ} (hL : 2 ≤ L) (h : ∀ᶠ n in atTop,
    IsStandardSbmPrior n (balancedClassSizes n L) (π n) ∧ ℓ₀ n ∈ Icc 1 L ∧ P₀ n ∈ thetaAtLevel n
    (balancedClassSizes n L) (ℓ₀ n) ∧ 0 < (p n : ℝ) ∧ (p n : ℝ) < 1 ∧ 0 < (q n : ℝ) ∧ (q n : ℝ) < 1
    ∧ (p n : ℝ) = c n / n ∧ (q n : ℝ) = d n / n ∧ c n * d n / (4 * n) ≤ (1 / 14 : ℝ) * (√(c n) - √(d
    n)) ^ 2) (hdiv : Tendsto (fun n ↦ (√(c n) - √(d n)) ^ 2) atTop atTop) :
    let a : ℕ → ℝ := fun n ↦ 2 * ((L : ℝ) - 1) * exp (2 - (√(c n) - √(d n)) ^ 2 / (4 * L))
    let k : ℕ → ℕ := fun n ↦ ⌊max (a n) (1 / √(n : ℝ)) * n⌋₊
    RecoversAlmostExactly p q P₀ (fun n ↦ sbmBallEstimator n (balancedClassSizes n L) (π n) (p n) (q
    n) (k n)) := by
  intro a k; have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega); let t : ℕ → ℝ := fun n ↦ max
    (a n) (1 / √(n : ℝ)); have hsqrt_top : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).congr
    fun x ↦ (sqrt_eq_rpow (x : ℝ)).symm
  have ha_zero : Tendsto a atTop (𝓝 0) := by
    have hbot : Tendsto (fun n ↦ 2 - (√(c n) - √(d n)) ^ 2 / (4 * L)) atTop atBot :=
      (tendsto_const_nhds.add_atBot
      (tendsto_neg_atTop_atBot.comp (hdiv.atTop_div_const (by positivity)))).congr fun _ ↦
      (sub_eq_add_neg _ _).symm; simpa [a, mul_zero] using (tendsto_exp_atBot.comp hbot).const_mul
      (2 * ((L : ℝ) - 1))
  have ht_zero : Tendsto t atTop (𝓝 0) := by
    simpa [t] using ha_zero.max ((tendsto_inv_atTop_zero.comp hsqrt_top).congr fun _ ↦ (one_div
      _).symm)
  have h2k_ev : ∀ᶠ n in atTop, 2 * k n ≤ n :=
    (ht_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun n htn ↦ by
      have hfl : (k n : ℝ) ≤ (1 / 4 : ℝ) * n := (Nat.floor_le
        (mul_nonneg (le_trans (by positivity) (le_max_right _ _)) (Nat.cast_nonneg n))).trans
        (mul_le_mul_of_nonneg_right htn (Nat.cast_nonneg n))
      exact_mod_cast (by linarith : (2 : ℝ) * k n ≤ n)
  have htn_top : Tendsto (fun n ↦ t n * n) atTop atTop := tendsto_atTop_mono' atTop
    ((eventually_ge_atTop 1).mono fun n _ ↦
    (show √(n : ℝ) = (1 / √(n : ℝ)) * n by rw [one_div, inv_mul_eq_div, div_sqrt]).trans_le
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg n))) hsqrt_top; rw
    [recoversAlmostExactly_def]; refine ⟨fun n ↦ n - 2 * k n, recoversCount_sbmBallEstimator_ks hL h
    (hdiv.eventually_ge_atTop _) (Eventually.of_forall fun _ ↦ le_max_left _ _) htn_top h2k_ev, ?_⟩;
    have hlow_lim : Tendsto (fun n : ℕ ↦ 1 - 2 * t n) atTop (𝓝 1) :=
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (ht_zero.const_mul 2)); refine
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds (((eventually_ge_atTop
    1).and h2k_ev).mono fun n ⟨hn1, h2k_le⟩ ↦ ?_) ((eventually_ge_atTop 1).mono fun n hn1 ↦
    (div_le_one (Nat.cast_pos.mpr hn1)).mpr (mod_cast Nat.sub_le n (2 * k n))); have hn_pos : (0 :
    ℝ) < n := Nat.cast_pos.mpr hn1; rw [Nat.cast_sub h2k_le, Nat.cast_mul, Nat.cast_ofNat,
    le_div_iff₀ hn_pos]; linarith [Nat.floor_le
    (show 0 ≤ t n * n from mul_nonneg (le_trans (by positivity) (le_max_right _ _)) hn_pos.le)]
/-- Frequentist partial community recovery of `sbmBallEstimator` when $2 a < 1 - 1 / L$. -/
theorem recoversPartially_sbmBallEstimator_ks {c d : ℝ} (hL : 2 ≤ L)
    (hcond : 48 * (L : ℝ) ^ 2 * log L ≤ (√c - √d) ^ 2)
    (ha_lt : 2 * (2 * ((L : ℝ) - 1) * exp (2 - (√c - √d) ^ 2 / (4 * L))) < 1 - 1 / (L : ℝ))
    (h : ∀ᶠ n in atTop, IsStandardSbmPrior n (balancedClassSizes n L) (π n) ∧
      ℓ₀ n ∈ Icc 1 L ∧ P₀ n ∈ thetaAtLevel n (balancedClassSizes n L) (ℓ₀ n) ∧
      0 < (p n : ℝ) ∧ (p n : ℝ) < 1 ∧ 0 < (q n : ℝ) ∧ (q n : ℝ) < 1 ∧
      (p n : ℝ) = c / n ∧ (q n : ℝ) = d / n ∧ c * d / (4 * n) ≤ (1 / 14 : ℝ) * (√c - √d) ^ 2) :
    let a := 2 * ((L : ℝ) - 1) * exp (2 - (√c - √d) ^ 2 / (4 * L))
    RecoversPartially p q P₀
      (fun n ↦ sbmBallEstimator n (balancedClassSizes n L) (π n) (p n) (q n) ⌊a * n⌋₊)
      (fun _ ↦ L) := by
  intro a
  rw [recoversPartially_def]
  have hL_r : (2 : ℝ) ≤ L := mod_cast hL
  have ha_pos : 0 < a := mul_pos (by linarith) (exp_pos _)
  have h2a_lt1 : 2 * a < 1 := by
    dsimp [a]; linarith [one_div_pos.mpr (by linarith : (0 : ℝ) < L)]
  let k : ℕ → ℕ := fun n ↦ ⌊a * n⌋₊
  have h2k_le : ∀ n : ℕ, 2 * k n ≤ n := fun n ↦ by
    have hfl : (k n : ℝ) ≤ a * n := Nat.floor_le (by positivity)
    exact_mod_cast (by nlinarith [Nat.cast_nonneg (α := ℝ) n] : (2 : ℝ) * k n ≤ n)
  refine ⟨fun n ↦ n - 2 * k n, fun _ ↦ 1 - 2 * a,
    recoversCount_sbmBallEstimator_ks (c := fun _ ↦ c) (d := fun _ ↦ d) (t := fun _ ↦ a) hL h
      (Eventually.of_forall fun _ ↦ hcond) (Eventually.of_forall fun _ ↦ le_rfl)
      (tendsto_natCast_atTop_atTop.const_mul_atTop ha_pos) (Eventually.of_forall h2k_le),
    fun n hn1 ↦ ⟨by dsimp [a]; linarith, ?_⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [Nat.cast_sub (h2k_le n), Nat.cast_mul, Nat.cast_ofNat, le_div_iff₀ hn_pos]
  linarith [show (k n : ℝ) ≤ a * n from Nat.floor_le (by positivity)]

/-- Joint Kesten–Stigum neighborhood & partial-recovery witness (`L = 2, c = 400, d = 4`) under
hierarchical and uniform priors, inhabiting `RecoversPartially`, non-vacuous `95%` credibility, and
enlarged credible-set coverage. -/
theorem nonvacuous_ks_sbm_neighborhood_recovery :
    let a := 2 * ((2 : ℝ) - 1) * exp (2 - (√(400 : ℝ) - √(4 : ℝ)) ^ 2 / (4 * 2))
    ∃ (P₀ : ∀ n, Finpartition (univ : Finset (Fin n))) (p q : ℕ → unitInterval),
      (∀ᶠ n in atTop, (p n : ℝ) = 400 / n ∧ (q n : ℝ) = 4 / n) ∧
      (∀ n, 16 ≤ n → P₀ n ∈ thetaAtLevel n (balancedClassSizes n 2) 2) ∧
      ∀ π : ∀ n, Finpartition (univ : Finset (Fin n)) → ℝ,
        (∀ n, π n = sbmHierarchicalPrior n (balancedClassSizes n 2) ∨
          π n = sbmUniformPrior n (balancedClassSizes n 2)) →
        (∀ n, 16 ≤ n → ∀ G, sbmPosterior (π n) (p n) (q n)
          (thetaTotal n (balancedClassSizes n 2) : Set _) G = 1) ∧
        RecoversPartially p q P₀
          (fun n ↦ sbmBallEstimator n (balancedClassSizes n 2) (π n) (p n) (q n) ⌊a * n⌋₊)
          (fun _ ↦ 2) ∧
        ∀ D : ∀ n, SimpleGraph (Fin n) → Set (Finpartition (univ : Finset (Fin n))),
          (∀ n, 16 ≤ n → ∀ G, 1 - (1 / 20 : ℝ) ≤ sbmPosterior (π n) (p n) (q n) (D n G) G) →
          Tendsto (fun n ↦ (sbmMeasure (p n) (q n) (P₀ n)).real
            {G | P₀ n ∈ enlargeSet (thetaTotal n (balancedClassSizes n 2)) ⌊a * n⌋₊ (D n G)})
            atTop (𝓝 1) := by
  intro a
  have h324 : (√(400 : ℝ) - √(4 : ℝ)) ^ 2 = 324 := by
    rw [show (400 : ℝ) = 20 ^ 2 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num,
      sqrt_sq (by norm_num), sqrt_sq (by norm_num)]; norm_num
  have hcond : 48 * (2 : ℝ) ^ 2 * log 2 ≤ (√(400 : ℝ) - √(4 : ℝ)) ^ 2 := by
    rw [h324]; linarith [Real.log_le_sub_one_of_pos two_pos]
  have ha_lt : 2 * a < 1 - 1 / (2 : ℝ) := by
    have hexp : (39.5 : ℝ) ≤ exp (38.5 : ℝ) := by linarith [add_one_le_exp (38.5 : ℝ)]
    have ha_eq : a = 2 * (exp 38.5)⁻¹ := by
      dsimp [a]; rw [h324, show (2 : ℝ) - 324 / (4 * 2) = -(38.5 : ℝ) by norm_num, exp_neg]; ring
    have hinv : (exp 38.5)⁻¹ ≤ (39.5 : ℝ)⁻¹ := (inv_le_inv₀ (exp_pos _) (by norm_num)).mpr hexp
    linarith
  let p : ℕ → unitInterval := fun n ↦ if h : 401 ≤ n then
    ⟨400 / n, by positivity,
      (div_le_one (mod_cast (by omega : 0 < n))).mpr (mod_cast (by omega : 400 ≤ n))⟩
    else ⟨1 / 2, by norm_num, by norm_num⟩
  let q : ℕ → unitInterval := fun n ↦ if h : 401 ≤ n then
    ⟨4 / n, by positivity,
      (div_le_one (mod_cast (by omega : 0 < n))).mpr (mod_cast (by omega : 4 ≤ n))⟩
    else ⟨1 / 4, by norm_num, by norm_num⟩
  have hp_lt_one : ∀ n, 0 < (p n : ℝ) ∧ (p n : ℝ) < 1 := fun n ↦ by
    dsimp [p]; split_ifs with hn
    · have hn_pos : (0 : ℝ) < n := mod_cast (by omega : 0 < n)
      exact ⟨by positivity, (div_lt_one hn_pos).mpr (mod_cast (by omega : 400 < n))⟩
    · norm_num
  have hq_lt_one : ∀ n, 0 < (q n : ℝ) ∧ (q n : ℝ) < 1 := fun n ↦ by
    dsimp [q]; split_ifs with hn
    · have hn_pos : (0 : ℝ) < n := mod_cast (by omega : 0 < n)
      exact ⟨by positivity, (div_lt_one hn_pos).mpr (mod_cast (by omega : 4 < n))⟩
    · norm_num
  have hp_eq : ∀ n, 401 ≤ n → (p n : ℝ) = 400 / n := fun n hn ↦ by dsimp [p]; split_ifs; rfl
  have hq_eq : ∀ n, 401 ≤ n → (q n : ℝ) = 4 / n := fun n hn ↦ by dsimp [q]; split_ifs; rfl
  let P₀ : ∀ n, FP n := fun n ↦ if h : 16 ≤ n then
    (nonempty_thetaAtLevel bcs_v (bcs_act le_rfl (by omega : 4 * 2 ^ 2 ≤ n)
      (mem_Icc.mpr ⟨by decide, le_rfl⟩))).choose else ⊤
  have hP₀ : ∀ n, 16 ≤ n → P₀ n ∈ tAL n (bcs n 2) 2 := fun n hn ↦ by
    dsimp [P₀]; split_ifs
    exact (nonempty_thetaAtLevel bcs_v (bcs_act le_rfl (by omega : 4 * 2 ^ 2 ≤ n)
      (mem_Icc.mpr ⟨by decide, le_rfl⟩))).choose_spec
  refine ⟨P₀, p, q, (eventually_ge_atTop 401).mono fun n hn ↦ ⟨hp_eq n hn, hq_eq n hn⟩,
    hP₀, fun π hπ ↦ ?_⟩
  have hstd : ∀ n, 16 ≤ n → IsStandardSbmPrior n (bcs n 2) (π n) := fun n hn ↦ by
    have hact : (activeLevels n (bcs n 2)).Nonempty :=
      ⟨2, bcs_act le_rfl (by omega) (mem_Icc.mpr ⟨by decide, le_rfl⟩)⟩
    rcases hπ n with h | h <;> rw [h]
    · exact isStandardSbmPrior_sbmHierarchicalPrior bcs_v hact
    · exact isStandardSbmPrior_sbmUniformPrior bcs_v hact
  have hev : ∀ᶠ n in atTop, IsStandardSbmPrior n (bcs n 2) (π n) ∧ 2 ∈ Icc 1 2 ∧
      P₀ n ∈ tAL n (bcs n 2) 2 ∧ 0 < (p n : ℝ) ∧ (p n : ℝ) < 1 ∧ 0 < (q n : ℝ) ∧ (q n : ℝ) < 1 ∧
      (p n : ℝ) = 400 / n ∧ (q n : ℝ) = 4 / n ∧
      (400 : ℝ) * 4 / (4 * n) ≤ (1 / 14 : ℝ) * (√(400 : ℝ) - √(4 : ℝ)) ^ 2 :=
    (eventually_ge_atTop 401).mono fun n hn ↦ by
      have hcd : (400 : ℝ) * 4 / (4 * n) ≤ (1 / 14 : ℝ) * (√(400 : ℝ) - √(4 : ℝ)) ^ 2 := by
        rw [h324, div_le_iff₀ (by positivity)]; linarith [show (401 : ℝ) ≤ n from mod_cast hn]
      exact ⟨hstd n (by omega), mem_Icc.mpr ⟨by decide, le_rfl⟩, hP₀ n (by omega),
        (hp_lt_one n).1, (hp_lt_one n).2, (hq_lt_one n).1, (hq_lt_one n).2,
        hp_eq n hn, hq_eq n hn, hcd⟩
  refine ⟨fun n hn G ↦ sbmPosterior_thetaTotal_eq_one (hstd n hn).isPositivePriorOn
      (hp_lt_one n).1 (hp_lt_one n).2 (hq_lt_one n).1 (hq_lt_one n).2 G,
    recoversPartially_sbmBallEstimator_ks le_rfl hcond ha_lt hev, fun D hD ↦ ?_⟩
  have ha_pos : 0 < a := mul_pos (by norm_num) (exp_pos _)
  have hlim : Tendsto (fun n : ℕ ↦ 1 - (1 / (1 - (1 / 20 : ℝ))) *
      ((2 : ℝ) * exp (-(√(400 : ℝ) - √(4 : ℝ)) ^ 2 * n / (48 * 2 ^ 2)) +
        2 * exp (-a * n / 4))) atTop (𝓝 1) := by
    have hpos : (0 : ℝ) < (√(400 : ℝ) - √(4 : ℝ)) ^ 2 := by rw [h324]; norm_num
    have h1 : Tendsto (fun n : ℕ ↦
        exp (-(√(400 : ℝ) - √(4 : ℝ)) ^ 2 * n / (48 * 2 ^ 2))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp <| (tendsto_neg_atTop_atBot.comp
        ((tendsto_natCast_atTop_atTop.const_mul_atTop hpos).atTop_div_const
          (by norm_num : (0 : ℝ) < 48 * 2 ^ 2))).congr fun _ ↦ by dsimp; ring
    have h2 : Tendsto (fun n : ℕ ↦ exp (-a * n / 4)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp <| (tendsto_neg_atTop_atBot.comp
        ((tendsto_natCast_atTop_atTop.const_mul_atTop ha_pos).atTop_div_const
          (by norm_num : (0 : ℝ) < 4))).congr fun _ ↦ by dsimp; ring
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (((h1.const_mul 2).add (h2.const_mul 2)).const_mul (1 / (1 - (1 / 20 : ℝ))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    ((hev.and (eventually_ge_atTop 16)).mono fun n ⟨hn, hn16⟩ ↦ by
      simpa only [Nat.cast_ofNat] using prob_mem_enlargeSet_ks_ge
        le_rfl (by omega) hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2.1
        hn.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2.2.2 hcond
        (D n) (by norm_num) (hD n hn16))
    (Eventually.of_forall fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
end RecoveryAsymptotics
end Papers.arxiv_2005_01362
