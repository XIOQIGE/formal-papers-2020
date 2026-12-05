module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Mosunov, "On the Area of the
   Fundamental Region of a Binary Form Associated with Algebraic Trigonometric Quantities",
   arXiv:2012.13274, https://arxiv.org/abs/2012.13274, DOI: https://doi.org/10.1112/mtk.12087.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDiscriminant
import PaperLib.NumberTheory.Cyclotomic.Evaluation
import PaperLib.NumberTheory.Cyclotomic.RealMinpoly
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Polynomial.L1Norm
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Cyclotomic Integral Bounds for $\Psi_n$ (`arXiv:2012.13274`, §4)

Analytical helper leaf for `Papers/arxiv_2012_13274/TrigMinpoly.lean`, proving the cyclotomic
positivity and norm estimates, the angle-folding + Chebyshev decreasing-function integral
inequality for $C_1$, and the hyperbolic Beta-substitution bounds for $C_2$ and $C_3$.

Note on the integral bound for $C_1$: in line 598 of `mosunov-chebyshev-area.tex`, the paper
establishes the true integrated inequality
$\int_0^\pi \sin\theta |e^{in\theta} - 1|^{-\alpha}\,d\theta \le 2 + 2^{-\alpha} B((1-\alpha)/2,
1/2) - \pi$ via a pointwise step $\sin\theta(|e^{in\theta}-1|^{-\alpha} - 1) \le
|e^{in\theta}-1|^{-\alpha} - 1$ that requires $|e^{in\theta}-1| \le 1$. Here we prove the
integrated inequality directly via angle-folding and Chebyshev's rearrangement inequality
`Real.integral_mul_ge_of_antitoneOn`.

## Main declarations

- `cyclotomic_eval_real_pos`: for `3 ≤ n` and `x : ℝ`, `0 < (Polynomial.cyclotomic n ℝ).eval x`.
- `cyclotomic_C1_integrable_and_bounds`: integrability and sharp two-sided bounds for the core
  trigonometric integral
  $C_1 = 2 \int_0^\pi \sin\theta \, |\Phi_n(e^{i\theta})|^{-\alpha}\,d\theta$.
- `cyclotomic_tail_integrable_and_bounds`: integrability and strict two-sided Beta-function bounds
  for the hyperbolic tail integrals $C_2, C_3 = 2 \int_0^\infty \sinh\theta \, e^{-c\theta}
  \Phi_n(\pm e^{-\theta})^{-\alpha}\,d\theta$.

## Source correspondence

Corresponds to the proof of Lemma 4.1 (, lines 509–673) in
`mosunov-chebyshev-area.tex` (`arXiv:2012.13274`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_13274

open scoped BigOperators ENNReal Polynomial Topology
open Filter MeasureTheory Polynomial Set

/-! ### Section 1: Cyclotomic Positivity and Disk Norm Bounds -/

/-- For every integer `n ≥ 3` and every real number `x`, $\Phi_n(x) > 0$. -/
theorem cyclotomic_eval_real_pos {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    0 < (Polynomial.cyclotomic n ℝ).eval x := by
  have : NeZero (n : ℂ) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
  have hne : ∀ y : ℝ, (Polynomial.cyclotomic n ℝ).eval y ≠ 0 := by
    intro y hy
    have hC : (Polynomial.cyclotomic n ℂ).eval (y : ℂ) = 0 := by
      have h := (Polynomial.eval_map_apply Complex.ofRealHom (p := Polynomial.cyclotomic n ℝ)
        (x := y)).symm
      simp only [Polynomial.map_cyclotomic, Complex.ofRealHom_eq_coe] at h
      rw [← h, hy, Complex.ofReal_zero]
    have hprim : IsPrimitiveRoot (y : ℂ) n :=
      (Polynomial.isRoot_cyclotomic_iff (n := n) (μ := (y : ℂ))).mp hC
    have hnorm : |y| ^ n = 1 := by
      have h1 : ‖(y : ℂ) ^ n‖ = 1 := by rw [hprim.pow_eq_one, norm_one]
      simpa [norm_pow, Complex.norm_real] using h1
    have habs : |y| = 1 := by
      rcases lt_trichotomy |y| 1 with hlt | heq | hgt
      · exact absurd hnorm (ne_of_lt (pow_lt_one₀ (abs_nonneg y) hlt (by omega)))
      · exact heq
      · exact absurd hnorm (ne_of_gt (one_lt_pow₀ hgt (by omega)))
    have hsq : (y : ℂ) ^ 2 = 1 := by
      rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl <;> norm_num
    have hdvd : n ∣ 2 := hprim.dvd_of_pow_eq_one 2 hsq
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have h2 : 0 < (Polynomial.cyclotomic n ℝ).eval 2 := by
    have h := Nat.realCast_cyclotomicEval (n := n) (a := 2) (by decide)
    have hpos : 0 < Nat.cyclotomicEval n 2 := Nat.cyclotomicEval_pos (by decide)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← h]
    exact_mod_cast hpos
  by_contra hle
  push Not at hle
  rcases le_total x 2 with hx2 | h2x
  · obtain ⟨y, _, hy⟩ := intermediate_value_Icc hx2
      (Polynomial.cyclotomic n ℝ).continuous.continuousOn ⟨hle, h2.le⟩
    exact hne y hy
  · obtain ⟨y, _, hy⟩ := intermediate_value_Icc' h2x
      (Polynomial.cyclotomic n ℝ).continuous.continuousOn ⟨hle, h2.le⟩
    exact hne y hy

private lemma l1Norm_cyclotomic_complex_eq_real (n : ℕ) :
    (Polynomial.cyclotomic n ℂ).l1Norm = (Polynomial.cyclotomic n ℝ).l1Norm := by
  rw [← Polynomial.map_cyclotomic n Complex.ofRealHom]
  exact Polynomial.l1Norm_map _ Complex.ofRealHom fun x ↦ by simp

private lemma norm_eval_cyclotomic_le_exp {n : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(Polynomial.cyclotomic n ℂ).eval z‖ ≤
      Real.exp ((n.divisors.card : ℝ) * Real.log n / 2) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  calc ‖(Polynomial.cyclotomic n ℂ).eval z‖
      ≤ (Polynomial.cyclotomic n ℂ).l1Norm *
          max 1 ‖z‖ ^ (Polynomial.cyclotomic n ℂ).natDegree :=
        Polynomial.norm_eval_le_l1Norm_mul _ z
    _ = (Polynomial.cyclotomic n ℝ).l1Norm := by
        rw [max_eq_left hz, one_pow, mul_one, l1Norm_cyclotomic_complex_eq_real]
    _ ≤ (n : ℝ) ^ ((n.divisors.card : ℝ) / 2) := Polynomial.l1Norm_cyclotomic_le (by omega)
    _ = Real.exp ((n.divisors.card : ℝ) * Real.log n / 2) := by
        rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring

private lemma eval_cyclotomic_real_lt_exp {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : |x| < 1) :
    (Polynomial.cyclotomic n ℝ).eval x < Real.exp ((n.divisors.card : ℝ) * Real.log n / 2) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hdeg_pos : 0 < (Polynomial.cyclotomic n ℝ).natDegree := by
    rw [Polynomial.natDegree_cyclotomic]; exact Nat.totient_pos.mpr (by omega)
  set P := Polynomial.cyclotomic n ℝ
  have hlt_l1 : P.eval x < P.l1Norm := by
    have habs : |P.eval x| ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * |x| ^ i := by
      rw [Polynomial.eval_eq_sum_range]
      calc |∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ i|
          ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i * x ^ i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * |x| ^ i := by
            simp [abs_mul, abs_pow]
    have hsum_lt : (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * |x| ^ i) < P.l1Norm := by
      rw [Polynomial.l1Norm_eq_sum_range]
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨P.natDegree, Finset.mem_range.mpr (by omega), ?_⟩
      · rw [Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg x) hx.le)
      · have hlead : P.coeff P.natDegree = 1 := Polynomial.cyclotomic.monic n ℝ
        rw [hlead, Real.norm_eq_abs, abs_one, one_mul]
        exact pow_lt_one₀ (abs_nonneg x) hx hdeg_pos.ne'
    exact (le_abs_self _).trans_lt (habs.trans_lt hsum_lt)
  calc P.eval x < P.l1Norm := hlt_l1
    _ ≤ (n : ℝ) ^ ((n.divisors.card : ℝ) / 2) := Polynomial.l1Norm_cyclotomic_le (by omega)
    _ = Real.exp ((n.divisors.card : ℝ) * Real.log n / 2) := by
        rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring

private lemma inv_norm_eval_cyclotomic_lt {n : ℕ} (hn : 3 ≤ n) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hzn : z ^ n ≠ 1) (hz1 : ‖z - 1‖ < 2) :
    ‖(Polynomial.cyclotomic n ℂ).eval z‖⁻¹ <
      2 / ‖z ^ n - 1‖ * Real.exp ((n.divisors.card : ℝ) ^ 2 * Real.log n / 2) := by
  have hprod := Polynomial.prod_cyclotomic_eval_eq_pow_sub_one (R := ℂ) (n := n) (by omega) z
  have hn_mem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have h1_mem : 1 ∈ n.divisors.erase n :=
    Finset.mem_erase.mpr ⟨by omega, Nat.one_mem_divisors.mpr (by omega)⟩
  have hsplit : z ^ n - 1 = (Polynomial.cyclotomic n ℂ).eval z * (z - 1) *
      ∏ m ∈ (n.divisors.erase n).erase 1, (Polynomial.cyclotomic m ℂ).eval z := by
    rw [← hprod, ← Finset.mul_prod_erase _ _ hn_mem, ← Finset.mul_prod_erase _ _ h1_mem,
      Polynomial.cyclotomic_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    ring
  have hnorm_split : ‖z ^ n - 1‖ = ‖(Polynomial.cyclotomic n ℂ).eval z‖ * ‖z - 1‖ *
      ∏ m ∈ (n.divisors.erase n).erase 1, ‖(Polynomial.cyclotomic m ℂ).eval z‖ := by
    rw [hsplit, norm_mul, norm_mul, norm_prod]
  have hzn_pos : 0 < ‖z ^ n - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzn)
  have hcyc_pos : 0 < ‖(Polynomial.cyclotomic n ℂ).eval z‖ := by
    by_contra h0
    have h0' : ‖(Polynomial.cyclotomic n ℂ).eval z‖ = 0 :=
      le_antisymm (not_lt.mp h0) (norm_nonneg _)
    rw [h0', zero_mul, zero_mul] at hnorm_split
    exact hzn_pos.ne' hnorm_split
  have hprod_le : (∏ m ∈ (n.divisors.erase n).erase 1, ‖(Polynomial.cyclotomic m ℂ).eval z‖) ≤
      Real.exp ((n.divisors.card : ℝ) ^ 2 * Real.log n / 2) := by
    have hterm : ∀ m ∈ (n.divisors.erase n).erase 1,
        ‖(Polynomial.cyclotomic m ℂ).eval z‖ ≤ (Polynomial.cyclotomic m ℝ).l1Norm := fun m _ ↦ by
      calc ‖(Polynomial.cyclotomic m ℂ).eval z‖
          ≤ (Polynomial.cyclotomic m ℂ).l1Norm *
              max 1 ‖z‖ ^ (Polynomial.cyclotomic m ℂ).natDegree :=
            Polynomial.norm_eval_le_l1Norm_mul _ z
        _ = (Polynomial.cyclotomic m ℝ).l1Norm := by
            rw [max_eq_left hz, one_pow, mul_one, l1Norm_cyclotomic_complex_eq_real]
    have h1_le : (1 : ℝ) ≤ (Polynomial.cyclotomic n ℝ).l1Norm := by
      have hlead := Polynomial.norm_coeff_le_l1Norm (Polynomial.cyclotomic n ℝ)
        (Polynomial.cyclotomic n ℝ).natDegree
      rwa [Polynomial.coeff_natDegree, (Polynomial.cyclotomic.monic n ℝ).leadingCoeff,
        norm_one] at hlead
    have hsub : ∏ m ∈ (n.divisors.erase n).erase 1, (Polynomial.cyclotomic m ℝ).l1Norm ≤
        ∏ m ∈ n.divisors.erase 1, (Polynomial.cyclotomic m ℝ).l1Norm := by
      have her : (n.divisors.erase n).erase 1 = (n.divisors.erase 1).erase n :=
        Finset.erase_right_comm
      have hn_in : n ∈ n.divisors.erase 1 := Finset.mem_erase.mpr ⟨by omega, hn_mem⟩
      rw [her, ← Finset.mul_prod_erase _ _ hn_in]
      exact le_mul_of_one_le_left
        (Finset.prod_nonneg fun _ _ ↦ Polynomial.l1Norm_nonneg _) h1_le
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hterm).trans
      (hsub.trans (Polynomial.prod_l1Norm_cyclotomic_le (by omega)))
  have hinv_eq : ‖(Polynomial.cyclotomic n ℂ).eval z‖⁻¹ =
      ‖z - 1‖ / ‖z ^ n - 1‖ *
        ∏ m ∈ (n.divisors.erase n).erase 1, ‖(Polynomial.cyclotomic m ℂ).eval z‖ := by
    field_simp [hcyc_pos.ne', hzn_pos.ne']
    linarith [hnorm_split]
  rw [hinv_eq]
  exact (mul_le_mul_of_nonneg_left hprod_le (div_nonneg (norm_nonneg _) hzn_pos.le)).trans_lt
    (mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hz1 hzn_pos) (Real.exp_pos _))

/-! ### Section 2: Angle-Folding and Chebyshev's Decreasing Inequality for $C_1$ -/

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def foldedAngle (k : ℕ) (s : ℝ) : ℝ :=
  if Even k then (k : ℝ) * (Real.pi / 2) + s else ((k + 1 : ℕ) : ℝ) * (Real.pi / 2) - s

private lemma continuous_foldedAngle (k : ℕ) : Continuous (foldedAngle k) := by
  unfold foldedAngle; split_ifs <;> fun_prop

private lemma abs_sin_foldedAngle (k : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    |Real.sin (foldedAngle k s)| = Real.sin s := by
  have hsin_nn : 0 ≤ Real.sin s :=
    Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2, Real.pi_pos])
  by_cases hk : Even k
  · obtain ⟨m, rfl⟩ := hk
    rw [show foldedAngle (m + m) s = s + (m : ℝ) * Real.pi by simp [foldedAngle]; ring,
      Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg hsin_nn]
  · have hk1 : Even (k + 1) := by
      rw [← Nat.not_odd_iff_even, Nat.odd_add_one, not_not]; exact Nat.not_even_iff_odd.mp hk
    obtain ⟨m, hm⟩ := hk1
    have hm' : ((k + 1 : ℕ) : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm.trans (two_mul m).symm
    rw [show foldedAngle k s = (m : ℝ) * Real.pi - s by
        simp only [foldedAngle, hk, ↓reduceIte]; rw [hm']; ring,
      Real.sin_nat_mul_pi_sub, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg hsin_nn]

private lemma intervalIntegrable_and_fold_sin (n : ℕ) (G F : ℝ → ℝ)
    (hG : IntervalIntegrable (fun s : ℝ ↦ G (Real.sin s)) volume 0 (Real.pi / 2))
    (hF : Continuous F) :
    IntervalIntegrable (fun u : ℝ ↦ G |Real.sin u| * F u) volume 0 ((n : ℝ) * (Real.pi / 2)) ∧
      (∫ u in (0 : ℝ)..((n : ℝ) * (Real.pi / 2)), G |Real.sin u| * F u) =
        ∫ s in (0 : ℝ)..(Real.pi / 2),
          G (Real.sin s) * ∑ k ∈ Finset.range n, F (foldedAngle k s) := by
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * (Real.pi / 2)
  have huIcc : uIcc (0 : ℝ) (Real.pi / 2) = Icc 0 (Real.pi / 2) := uIcc_of_le (by positivity)
  have hpiece : ∀ k : ℕ,
      IntervalIntegrable (fun u : ℝ ↦ G |Real.sin u| * F u) volume (a k) (a (k + 1)) ∧
        (∫ u in (a k)..(a (k + 1)), G |Real.sin u| * F u) =
          ∫ s in (0 : ℝ)..(Real.pi / 2), G (Real.sin s) * F (foldedAngle k s) := by
    intro k
    have hprod_int := hG.mul_continuousOn (hF.comp (continuous_foldedAngle k)).continuousOn
    by_cases hk : Even k
    · set c : ℝ := a k
      have heq : EqOn (fun s ↦ G |Real.sin (s + c)| * F (s + c))
          (fun s ↦ G (Real.sin s) * F (foldedAngle k s)) (uIcc 0 (Real.pi / 2)) := fun s hs ↦ by
        rw [huIcc] at hs
        have hf : foldedAngle k s = s + c := by simp [foldedAngle, hk, c, a, add_comm]
        dsimp only; rw [← hf, abs_sin_foldedAngle k hs]
      have h1 := (IntervalIntegrable.comp_add_right_iff
        (f := fun u ↦ G |Real.sin u| * F u) (a := 0) (b := Real.pi / 2) (c := c)).mp
        (hprod_int.congr (heq.symm.mono uIoc_subset_uIcc))
      have hval := intervalIntegral.integral_comp_add_right
        (fun u ↦ G |Real.sin u| * F u) c (a := 0) (b := Real.pi / 2)
      have hc1 : Real.pi / 2 + c = a (k + 1) := by dsimp [c, a]; push_cast; ring
      rw [zero_add, hc1] at h1 hval
      exact ⟨h1, hval ▸ intervalIntegral.integral_congr heq⟩
    · set d : ℝ := a (k + 1)
      have heq : EqOn (fun s ↦ G |Real.sin (d - s)| * F (d - s))
          (fun s ↦ G (Real.sin s) * F (foldedAngle k s)) (uIcc 0 (Real.pi / 2)) := fun s hs ↦ by
        rw [huIcc] at hs
        have hf : foldedAngle k s = d - s := by simp [foldedAngle, hk, d, a]
        dsimp only; rw [← hf, abs_sin_foldedAngle k hs]
      have h1 := (hprod_int.congr (heq.symm.mono uIoc_subset_uIcc)).comp_sub_left d
      have hval := intervalIntegral.integral_comp_sub_left
        (fun u ↦ G |Real.sin u| * F u) d (a := 0) (b := Real.pi / 2)
      have hdp : d - Real.pi / 2 = a k := by dsimp [d, a]; push_cast; ring
      rw [sub_zero, hdp] at h1 hval
      exact ⟨by simpa [sub_sub_cancel] using h1.symm, hval ▸ intervalIntegral.integral_congr heq⟩
  have hint : IntervalIntegrable (fun u : ℝ ↦ G |Real.sin u| * F u) volume
      0 ((n : ℝ) * (Real.pi / 2)) := by
    simpa [a] using IntervalIntegrable.trans_iterate (a := a) (n := n) fun k _ ↦ (hpiece k).1
  refine ⟨hint, ?_⟩
  have hadj := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun u ↦ G |Real.sin u| * F u) (a := a) (n := n) fun k _ ↦ (hpiece k).1
  simp only [a, Nat.cast_zero, zero_mul] at hadj
  rw [← hadj, Finset.sum_congr rfl fun k _ ↦ (hpiece k).2, ← intervalIntegral.integral_finsetSum]
  · exact intervalIntegral.integral_congr fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  · exact fun k _ ↦ hG.mul_continuousOn (hF.comp (continuous_foldedAngle k)).continuousOn

private lemma sum_two_mul_sin_foldedAngle_partial (m : ℕ) (s B : ℝ) :
    ∑ k ∈ Finset.range (m + 1),
        2 * Real.sin (Real.pi * B / 2) * Real.sin (foldedAngle k s * B) =
      2 * Real.cos ((Real.pi / 2 - s) * B) -
        Real.cos ((foldedAngle m s + Real.pi / 2) * B) -
        Real.cos ((foldedAngle (m + 1) s - Real.pi / 2) * B) := by
  have hprod : ∀ x y : ℝ, 2 * Real.sin x * Real.sin y = Real.cos (y - x) - Real.cos (y + x) :=
    fun x y ↦ by rw [Real.cos_sub, Real.cos_add]; ring
  induction m with
  | zero =>
    rw [Finset.sum_range_one, hprod, show foldedAngle 0 s = s by simp [foldedAngle],
      show foldedAngle 1 s = Real.pi - s by simp [foldedAngle]; ring,
      show Real.cos (s * B - Real.pi * B / 2) = Real.cos ((Real.pi / 2 - s) * B) by
        rw [← Real.cos_neg]; congr 1; ring,
      show Real.cos ((Real.pi - s - Real.pi / 2) * B) = Real.cos ((Real.pi / 2 - s) * B) by
        congr 1; ring,
      show Real.cos (s * B + Real.pi * B / 2) = Real.cos ((s + Real.pi / 2) * B) by
        congr 1; ring]
    ring
  | succ m ih =>
    have hadd2 : foldedAngle (m + 2) s = foldedAngle m s + Real.pi := by
      simp only [foldedAngle, show Even (m + 2) ↔ Even m by simp [Nat.even_add]]
      split_ifs <;> push_cast <;> ring
    rw [Finset.sum_range_succ, ih, hprod,
      show (foldedAngle (m + 2) s - Real.pi / 2) * B = (foldedAngle m s + Real.pi / 2) * B by
        rw [hadd2]; congr 1; ring,
      show foldedAngle (m + 1) s * B - Real.pi * B / 2 =
        (foldedAngle (m + 1) s - Real.pi / 2) * B by ring,
      show foldedAngle (m + 1) s * B + Real.pi * B / 2 =
        (foldedAngle (m + 1) s + Real.pi / 2) * B by ring]
    ring

private lemma sum_sin_two_mul_foldedAngle_even {n : ℕ} (hn : 2 ≤ n) (hev : Even n) (s : ℝ) :
    ∑ k ∈ Finset.range n, Real.sin (2 * foldedAngle k s / n) =
      2 * Real.cos ((Real.pi - 2 * s) / n) / Real.sin (Real.pi / n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have hm_odd : ¬ Even m := by rwa [← Nat.even_add_one]
  have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hsin_pos : 0 < Real.sin (Real.pi / ((m + 1 : ℕ) : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ hn_pos).mpr (by
        have h2 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hn
        nlinarith [Real.pi_pos]))
  have htel := sum_two_mul_sin_foldedAngle_partial m s (2 / ((m + 1 : ℕ) : ℝ))
  rw [← Finset.mul_sum, show Real.pi * (2 / ((m + 1 : ℕ) : ℝ)) / 2 =
      Real.pi / ((m + 1 : ℕ) : ℝ) by ring] at htel
  have hfm : (foldedAngle m s + Real.pi / 2) * (2 / ((m + 1 : ℕ) : ℝ)) =
      (Real.pi - 2 * s) / ((m + 1 : ℕ) : ℝ) + Real.pi := by
    simp only [foldedAngle, hm_odd, ↓reduceIte]; field_simp [hn_pos.ne']; ring
  have hfm1 : (foldedAngle (m + 1) s - Real.pi / 2) * (2 / ((m + 1 : ℕ) : ℝ)) =
      Real.pi - (Real.pi - 2 * s) / ((m + 1 : ℕ) : ℝ) := by
    simp only [foldedAngle, hev, ↓reduceIte]; field_simp [hn_pos.ne']; ring
  rw [hfm, hfm1, Real.cos_add_pi, Real.cos_pi_sub,
    show (Real.pi / 2 - s) * (2 / ((m + 1 : ℕ) : ℝ)) =
      (Real.pi - 2 * s) / ((m + 1 : ℕ) : ℝ) by ring] at htel
  have hsum_eq : ∑ k ∈ Finset.range (m + 1), Real.sin (foldedAngle k s * (2 / ((m + 1 : ℕ) : ℝ))) =
      ∑ k ∈ Finset.range (m + 1), Real.sin (2 * foldedAngle k s / ((m + 1 : ℕ) : ℝ)) :=
    Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring
  rw [hsum_eq] at htel
  exact eq_div_of_mul_eq hsin_pos.ne' (by linarith)

private lemma sum_sin_two_mul_foldedAngle_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (s : ℝ) :
    ∑ k ∈ Finset.range n, Real.sin (2 * foldedAngle k s / n) =
      Real.cos ((Real.pi / 2 - 2 * s) / n) / Real.sin (Real.pi / (2 * n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have hm_ev : Even m := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
  have hm1_nev : ¬ Even (m + 1) := Nat.not_even_iff_odd.mpr hodd
  have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have h3 : (3 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * ((m + 1 : ℕ) : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos]))
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * ((m + 1 : ℕ) : ℝ))) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,
        show (0 : ℝ) < Real.pi / (2 * ((m + 1 : ℕ) : ℝ)) by positivity],
      (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])⟩
  have htel := sum_two_mul_sin_foldedAngle_partial m s (2 / ((m + 1 : ℕ) : ℝ))
  rw [← Finset.mul_sum, show Real.pi * (2 / ((m + 1 : ℕ) : ℝ)) / 2 =
      Real.pi / ((m + 1 : ℕ) : ℝ) by ring] at htel
  have hfm : (foldedAngle m s + Real.pi / 2) * (2 / ((m + 1 : ℕ) : ℝ)) =
      2 * s / ((m + 1 : ℕ) : ℝ) + Real.pi := by
    simp only [foldedAngle, hm_ev, ↓reduceIte]; field_simp [hn_pos.ne']; push_cast; ring
  have hfm1 : (foldedAngle (m + 1) s - Real.pi / 2) * (2 / ((m + 1 : ℕ) : ℝ)) =
      Real.pi - 2 * s / ((m + 1 : ℕ) : ℝ) := by
    simp only [foldedAngle, hm1_nev, ↓reduceIte]; field_simp [hn_pos.ne']; push_cast; ring
  rw [hfm, hfm1, Real.cos_add_pi, Real.cos_pi_sub,
    show (Real.pi / 2 - s) * (2 / ((m + 1 : ℕ) : ℝ)) =
      (Real.pi - 2 * s) / ((m + 1 : ℕ) : ℝ) by ring] at htel
  have hsum_eq : ∑ k ∈ Finset.range (m + 1), Real.sin (foldedAngle k s * (2 / ((m + 1 : ℕ) : ℝ))) =
      ∑ k ∈ Finset.range (m + 1), Real.sin (2 * foldedAngle k s / ((m + 1 : ℕ) : ℝ)) :=
    Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring
  rw [hsum_eq] at htel
  have hdouble : Real.sin (Real.pi / ((m + 1 : ℕ) : ℝ)) =
      2 * Real.sin (Real.pi / (2 * ((m + 1 : ℕ) : ℝ))) *
        Real.cos (Real.pi / (2 * ((m + 1 : ℕ) : ℝ))) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  have hadd : Real.cos ((Real.pi - 2 * s) / ((m + 1 : ℕ) : ℝ)) +
      Real.cos (2 * s / ((m + 1 : ℕ) : ℝ)) =
      2 * Real.cos (Real.pi / (2 * ((m + 1 : ℕ) : ℝ))) *
        Real.cos ((Real.pi / 2 - 2 * s) / ((m + 1 : ℕ) : ℝ)) := by
    rw [Real.cos_add_cos]; congr 2 <;> ring
  rw [hdouble] at htel
  exact eq_div_of_mul_eq hsin_pos.ne' (by nlinarith [hcos_pos])

private lemma intervalIntegrable_two_mul_sin_rpow_neg {α : ℝ} (hα : α < 1) :
    IntervalIntegrable (fun s : ℝ ↦ (2 * Real.sin s) ^ (-α)) volume 0 (Real.pi / 2) := by
  have h := Real.intervalIntegrable_sin_rpow_mul_cos_rpow
    (x := (1 - α) / 2) (y := 1 / 2) (by linarith) (by norm_num)
  have hsin : IntervalIntegrable (fun s : ℝ ↦ (Real.sin s) ^ (-α)) volume 0 (Real.pi / 2) := by
    simpa [show 2 * ((1 - α) / 2) - 1 = -α by ring, show 2 * ((1 : ℝ) / 2) - 1 = 0 by norm_num]
      using h
  refine (hsin.const_mul ((2 : ℝ) ^ (-α))).congr fun s hs ↦ ?_
  rw [uIoc_of_le (by positivity)] at hs
  rw [Real.mul_rpow zero_le_two
    (Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le (by linarith [hs.2, Real.pi_pos]))]

private lemma antitoneOn_sin_rpow_add_cos_rpow {α : ℝ} (hα : 0 < α) :
    AntitoneOn (fun s : ℝ ↦ Real.sin s ^ (-α) + Real.cos s ^ (-α)) (Ioo 0 (Real.pi / 4)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 (Real.pi / 4)) ?_ ?_ ?_
  · refine ContinuousOn.add ?_ ?_
    · exact Real.continuous_sin.continuousOn.rpow_const fun s hs ↦
        Or.inl (Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, Real.pi_pos])).ne'
    · exact Real.continuous_cos.continuousOn.rpow_const fun s hs ↦
        Or.inl (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos],
          by linarith [hs.2, Real.pi_pos]⟩).ne'
  · rw [interior_Ioo]; intro s hs
    have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, Real.pi_pos])
    have hcos_pos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2, Real.pi_pos]⟩
    exact (((Real.hasDerivAt_sin s).rpow_const (Or.inl hsin_pos.ne')).add
      ((Real.hasDerivAt_cos s).rpow_const (Or.inl hcos_pos.ne'))).differentiableAt
      |>.differentiableWithinAt
  · rw [interior_Ioo]; intro s hs
    have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, Real.pi_pos])
    have hcos_pos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2, Real.pi_pos]⟩
    have hd : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ (-α) + Real.cos t ^ (-α))
        (Real.cos s * -α * Real.sin s ^ (-α - 1) +
          -Real.sin s * -α * Real.cos s ^ (-α - 1)) s :=
      ((Real.hasDerivAt_sin s).rpow_const (p := -α) (Or.inl hsin_pos.ne')).add
        ((Real.hasDerivAt_cos s).rpow_const (p := -α) (Or.inl hcos_pos.ne'))
    rw [hd.deriv]
    have hsin_lt_cos : Real.sin s < Real.cos s := by
      rw [← Real.cos_pi_div_two_sub]
      exact Real.strictAntiOn_cos ⟨hs.1.le, by linarith [hs.2, Real.pi_pos]⟩
        ⟨by linarith [hs.2, Real.pi_pos], by linarith [hs.1, Real.pi_pos]⟩ (by linarith [hs.2])
    have hpow_lt : Real.sin s ^ (α + 2) < Real.cos s ^ (α + 2) :=
      Real.rpow_lt_rpow hsin_pos.le hsin_lt_cos (by linarith)
    have hprod_pos : 0 < Real.sin s ^ (-α - 1) * Real.cos s ^ (-α - 1) :=
      mul_pos (Real.rpow_pos_of_pos hsin_pos _) (Real.rpow_pos_of_pos hcos_pos _)
    have hmul_lt := mul_lt_mul_of_pos_right hpow_lt hprod_pos
    have h1 : Real.sin s ^ (α + 2) * (Real.sin s ^ (-α - 1) * Real.cos s ^ (-α - 1)) =
        Real.sin s * Real.cos s ^ (-α - 1) := by
      rw [← mul_assoc, ← Real.rpow_add hsin_pos, show α + 2 + (-α - 1) = 1 by ring, Real.rpow_one]
    have h2 : Real.cos s ^ (α + 2) * (Real.sin s ^ (-α - 1) * Real.cos s ^ (-α - 1)) =
        Real.cos s * Real.sin s ^ (-α - 1) := by
      rw [mul_left_comm, ← Real.rpow_add hcos_pos,
        show α + 2 + (-α - 1) = 1 by ring, Real.rpow_one, mul_comm]
    rw [h1, h2] at hmul_lt; nlinarith

private lemma integral_sin_mul_two_mul_sin_rpow_lt {n : ℕ} (hn : 3 ≤ n) {α : ℝ}
    (hα_pos : 0 < α) (hα_hi : α < 1) :
    IntervalIntegrable (fun θ : ℝ ↦ Real.sin θ * (2 * |Real.sin (n * θ / 2)|) ^ (-α))
        volume 0 Real.pi ∧
      (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * (2 * |Real.sin (n * θ / 2)|) ^ (-α)) <
        2 + (2 : ℝ) ^ (-α) * ProbabilityTheory.beta ((1 - α) / 2) (1 / 2) - Real.pi := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set c : ℝ := (n : ℝ) / 2
  have hc_pos : 0 < c := by positivity
  set g : ℝ → ℝ := fun s ↦ (2 * Real.sin s) ^ (-α) - 1
  set S : ℝ → ℝ := fun s ↦ ∑ k ∈ Finset.range n, Real.sin (2 * foldedAngle k s / n)
  have hS_cont : Continuous S := continuous_sum_finset _ fun k _ ↦
    Real.continuous_sin.comp ((continuous_const.mul (continuous_foldedAngle k)).div_const _)
  have hg_int : IntervalIntegrable g volume 0 (Real.pi / 2) :=
    (intervalIntegrable_two_mul_sin_rpow_neg hα_hi).sub intervalIntegrable_const
  obtain ⟨hfold_sin_int, hfold_sin⟩ := intervalIntegrable_and_fold_sin n
    (fun y ↦ (2 * y) ^ (-α)) (fun u ↦ Real.sin (2 * u / n))
    (intervalIntegrable_two_mul_sin_rpow_neg hα_hi)
    (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const _))
  obtain ⟨_, hfold_S⟩ := intervalIntegrable_and_fold_sin n
    (fun _ ↦ (1 : ℝ)) (fun u ↦ Real.sin (2 * u / n))
    intervalIntegrable_const
    (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const _))
  have hscale_sin_int : IntervalIntegrable
      (fun θ : ℝ ↦ Real.sin θ * (2 * |Real.sin (n * θ / 2)|) ^ (-α)) volume 0 Real.pi := by
    have h := hfold_sin_int.comp_mul_left (c := c)
    have htop : (n : ℝ) * (Real.pi / 2) / c = Real.pi := by dsimp [c]; field_simp [hn_pos.ne']
    rw [zero_div, htop] at h
    refine h.congr fun θ _ ↦ ?_
    rw [show 2 * (c * θ) / (n : ℝ) = θ by dsimp [c]; field_simp [hn_pos.ne'],
      show c * θ = (n : ℝ) * θ / 2 by dsimp [c]; ring, mul_comm]
  refine ⟨hscale_sin_int, ?_⟩
  have hS_int_val : ∫ s in (0 : ℝ)..(Real.pi / 2), S s = n := by
    have h1 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := Real.pi)
      (f := fun u ↦ Real.sin (2 * u / n)) hc_pos.ne'
    have heq : (fun θ : ℝ ↦ Real.sin (2 * (c * θ) / n)) = Real.sin := by
      ext θ; congr 1; dsimp [c]; field_simp [hn_pos.ne']
    have hfold_S' : ∫ u in (0 : ℝ)..((n : ℝ) * (Real.pi / 2)), Real.sin (2 * u / n) =
        ∫ s in (0 : ℝ)..(Real.pi / 2), S s := by simpa [S] using hfold_S
    rw [heq, mul_zero, show c * Real.pi = (n : ℝ) * (Real.pi / 2) by dsimp [c]; ring,
      integral_sin, Real.cos_zero, Real.cos_pi, hfold_S', smul_eq_mul] at h1
    have hmul : c * (c⁻¹ * ∫ s in (0 : ℝ)..(Real.pi / 2), S s) = c * 2 := by
      congr 1; linarith
    rw [mul_inv_cancel_left₀ hc_pos.ne'] at hmul
    rw [hmul]; dsimp [c]; ring
  have hg_val : ∫ s in (0 : ℝ)..(Real.pi / 2), g s =
      (1 / 2) * ((2 : ℝ) ^ (-α) * ProbabilityTheory.beta ((1 - α) / 2) (1 / 2) - Real.pi) := by
    dsimp only [g]
    rw [intervalIntegral.integral_sub (intervalIntegrable_two_mul_sin_rpow_neg hα_hi)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    have hcongr : ∫ s in (0 : ℝ)..(Real.pi / 2), (2 * Real.sin s) ^ (-α) =
        ∫ s in (0 : ℝ)..(Real.pi / 2), (2 : ℝ) ^ (-α) * Real.sin s ^ (-α) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le (by positivity)] at hs
        exact Real.mul_rpow zero_le_two
          (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2, Real.pi_pos]))
    rw [hcongr, intervalIntegral.integral_const_mul,
      show ∫ s in (0 : ℝ)..(Real.pi / 2), Real.sin s ^ (-α) =
        ProbabilityTheory.beta ((1 - α) / 2) (1 / 2) / 2 by
        linarith [Real.two_mul_integral_sin_rpow hα_hi]]
    ring
  have hg_pos : 0 < ∫ s in (0 : ℝ)..(Real.pi / 2), g s := by
    rw [hg_val]; linarith [ProbabilityTheory.pi_lt_two_rpow_neg_mul_beta hα_pos hα_hi]
  have hnS_val : ∫ s in (0 : ℝ)..(Real.pi / 2), ((n : ℝ) - S s) = (n : ℝ) / 2 * (Real.pi - 2) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hS_cont.intervalIntegrable _ _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, hS_int_val]
    ring
  have hnS_pos : 0 < ∫ s in (0 : ℝ)..(Real.pi / 2), ((n : ℝ) - S s) := by
    rw [hnS_val]; nlinarith [Real.pi_gt_three]
  have hI_eq : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * (2 * |Real.sin (n * θ / 2)|) ^ (-α) =
      (2 / (n : ℝ)) * ∫ s in (0 : ℝ)..(Real.pi / 2), (2 * Real.sin s) ^ (-α) * S s := by
    have h1 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := Real.pi)
      (f := fun u ↦ (2 * |Real.sin u|) ^ (-α) * Real.sin (2 * u / n)) hc_pos.ne'
    have heq : (fun θ : ℝ ↦ (2 * |Real.sin (c * θ)|) ^ (-α) * Real.sin (2 * (c * θ) / n)) =
        fun θ ↦ Real.sin θ * (2 * |Real.sin (n * θ / 2)|) ^ (-α) := by
      ext θ
      rw [show 2 * (c * θ) / (n : ℝ) = θ by dsimp [c]; field_simp [hn_pos.ne'],
        show c * θ = (n : ℝ) * θ / 2 by dsimp [c]; ring, mul_comm]
    rw [heq, mul_zero, show c * Real.pi = (n : ℝ) * (Real.pi / 2) by dsimp [c]; ring,
      hfold_sin, smul_eq_mul, show c⁻¹ = 2 / (n : ℝ) by dsimp [c]; field_simp [hn_pos.ne']] at h1
    exact h1
  have hdiff_eq : (2 + (2 : ℝ) ^ (-α) * ProbabilityTheory.beta ((1 - α) / 2) (1 / 2) - Real.pi) -
      ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * (2 * |Real.sin (n * θ / 2)|) ^ (-α) =
      (2 / (n : ℝ)) * ∫ s in (0 : ℝ)..(Real.pi / 2), ((n : ℝ) - S s) * g s := by
    have ha := hg_int.const_mul (n : ℝ)
    have hb := (intervalIntegrable_two_mul_sin_rpow_neg hα_hi).mul_continuousOn hS_cont.continuousOn
    have hc' : IntervalIntegrable S volume 0 (Real.pi / 2) :=
      hS_cont.intervalIntegrable (0 : ℝ) (Real.pi / 2)
    have h1 : (∫ s in (0 : ℝ)..(Real.pi / 2), ((n : ℝ) - S s) * g s) =
        (n : ℝ) * (∫ s in (0 : ℝ)..(Real.pi / 2), g s) -
          (∫ s in (0 : ℝ)..(Real.pi / 2), (2 * Real.sin s) ^ (-α) * S s) +
          (∫ s in (0 : ℝ)..(Real.pi / 2), S s) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub ha hb,
        ← intervalIntegral.integral_add (ha.sub hb) hc']
      exact intervalIntegral.integral_congr fun s _ ↦ by dsimp [g]; ring
    rw [hI_eq, h1, hg_val, hS_int_val]
    field_simp [hn_pos.ne']; ring
  suffices hpos : 0 < ∫ s in (0 : ℝ)..(Real.pi / 2), ((n : ℝ) - S s) * g s by
    have : 0 < (2 / (n : ℝ)) * ∫ s in (0 : ℝ)..(Real.pi / 2), ((n : ℝ) - S s) * g s :=
      mul_pos (by positivity) hpos
    linarith [hdiff_eq]
  have hnS_cont : Continuous (fun s ↦ (n : ℝ) - S s) := continuous_const.sub hS_cont
  have hprod_int : IntervalIntegrable (fun s ↦ ((n : ℝ) - S s) * g s) volume 0 (Real.pi / 2) :=
    (hg_int.mul_continuousOn hnS_cont.continuousOn).congr fun s _ ↦ mul_comm _ _
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rcases Nat.even_or_odd n with hev | hodd
  · have hnS_anti : AntitoneOn (fun s ↦ (n : ℝ) - S s) (Ioo 0 (Real.pi / 2)) := by
      intro s₁ hs₁ s₂ hs₂ hle
      dsimp only [S]
      rw [sum_sin_two_mul_foldedAngle_even (by omega) hev s₁,
        sum_sin_two_mul_foldedAngle_even (by omega) hev s₂]
      have hsin_pos : 0 < Real.sin (Real.pi / n) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity)
          ((div_lt_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos]))
      have hcos_le : Real.cos ((Real.pi - 2 * s₁) / n) ≤ Real.cos ((Real.pi - 2 * s₂) / n) :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨div_nonneg (by linarith [hs₂.2]) hn_pos.le,
            (div_le_iff₀ hn_pos).mpr (by nlinarith [hs₂.1, Real.pi_pos])⟩
          ⟨div_nonneg (by linarith [hs₁.2]) hn_pos.le,
            (div_le_iff₀ hn_pos).mpr (by nlinarith [hs₁.1, Real.pi_pos])⟩
          (div_le_div_of_nonneg_right (by linarith) hn_pos.le)
      linarith [div_le_div_of_nonneg_right (show 2 * Real.cos ((Real.pi - 2 * s₁) / n) ≤
        2 * Real.cos ((Real.pi - 2 * s₂) / n) by linarith) hsin_pos.le]
    have hg_anti : AntitoneOn g (Ioo 0 (Real.pi / 2)) := by
      intro s₁ hs₁ s₂ hs₂ hle; dsimp only [g]
      have h1 : 0 < 2 * Real.sin s₁ := mul_pos two_pos
        (Real.sin_pos_of_pos_of_lt_pi hs₁.1 (by linarith [hs₁.2, Real.pi_pos]))
      have hsin_le : 2 * Real.sin s₁ ≤ 2 * Real.sin s₂ :=
        mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [hs₁.1, Real.pi_pos]) hs₂.2.le hle) zero_le_two
      linarith [Real.rpow_le_rpow_of_nonpos h1 hsin_le (by linarith : -α ≤ 0)]
    have hcheb := Real.integral_mul_ge_of_antitoneOn (by positivity : (0 : ℝ) < Real.pi / 2)
      hnS_anti hg_anti
      (hnS_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp hg_int)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp hprod_int)
    have hconv : ∀ f : ℝ → ℝ, ∫ s in Ioo (0 : ℝ) (Real.pi / 2), f s =
        ∫ s in (0 : ℝ)..(Real.pi / 2), f s := fun f ↦ by
      rw [intervalIntegral.integral_of_le (by positivity), setIntegral_congr_set Ioo_ae_eq_Ioc]
    rw [hconv, hconv, hconv] at hcheb; nlinarith [Real.pi_pos]
  · have hS_symm : ∀ s : ℝ, S (Real.pi / 2 - s) = S s := fun s ↦ by
      dsimp only [S]
      rw [sum_sin_two_mul_foldedAngle_odd hn hodd, sum_sin_two_mul_foldedAngle_odd hn hodd]
      congr 1; rw [show (Real.pi / 2 - 2 * (Real.pi / 2 - s)) / (n : ℝ) =
        -((Real.pi / 2 - 2 * s) / (n : ℝ)) by ring, Real.cos_neg]
    have hpi4_mem : Real.pi / 4 ∈ uIcc (0 : ℝ) (Real.pi / 2) := by
      rw [uIcc_of_le (by positivity)]; exact ⟨by positivity, by linarith [Real.pi_pos]⟩
    set h : ℝ → ℝ := fun s ↦ g s + g (Real.pi / 2 - s)
    have hg1 : IntervalIntegrable g volume 0 (Real.pi / 4) :=
      hg_int.mono_set (uIcc_subset_uIcc_left hpi4_mem)
    have hg2 : IntervalIntegrable g volume (Real.pi / 4) (Real.pi / 2) :=
      hg_int.mono_set (uIcc_subset_uIcc_right hpi4_mem)
    have hg2' : IntervalIntegrable (fun s ↦ g (Real.pi / 2 - s)) volume 0 (Real.pi / 4) := by
      have hsub := hg2.comp_sub_left (Real.pi / 2)
      rw [show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring, sub_self] at hsub
      exact hsub.symm
    have hh_int : IntervalIntegrable h volume 0 (Real.pi / 4) := hg1.add hg2'
    have hh_val : ∫ s in (0 : ℝ)..(Real.pi / 4), h s = ∫ s in (0 : ℝ)..(Real.pi / 2), g s := by
      have hflip := intervalIntegral.integral_comp_sub_left g (Real.pi / 2)
        (a := (0 : ℝ)) (b := Real.pi / 4)
      rw [sub_zero, show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring] at hflip
      rw [intervalIntegral.integral_add hg1 hg2', hflip,
        intervalIntegral.integral_add_adjacent_intervals hg1 hg2]
    have hsplit : ∫ s in (0 : ℝ)..(Real.pi / 2), ((n : ℝ) - S s) * g s =
        ∫ s in (0 : ℝ)..(Real.pi / 4), ((n : ℝ) - S s) * h s := by
      have hp1 : IntervalIntegrable (fun s ↦ ((n : ℝ) - S s) * g s) volume 0 (Real.pi / 4) :=
        hprod_int.mono_set (uIcc_subset_uIcc_left hpi4_mem)
      have hp2 : IntervalIntegrable (fun s ↦ ((n : ℝ) - S s) * g s)
          volume (Real.pi / 4) (Real.pi / 2) :=
        hprod_int.mono_set (uIcc_subset_uIcc_right hpi4_mem)
      have hp2' : IntervalIntegrable (fun s ↦ ((n : ℝ) - S s) * g (Real.pi / 2 - s))
          volume 0 (Real.pi / 4) :=
        (hg2'.mul_continuousOn hnS_cont.continuousOn).congr fun s _ ↦ mul_comm _ _
      have hflip := intervalIntegral.integral_comp_sub_left
        (fun s ↦ ((n : ℝ) - S s) * g s) (Real.pi / 2) (a := (0 : ℝ)) (b := Real.pi / 4)
      rw [sub_zero, show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring] at hflip
      have hflip' : ∫ s in (Real.pi / 4)..(Real.pi / 2), ((n : ℝ) - S s) * g s =
          ∫ s in (0 : ℝ)..(Real.pi / 4), ((n : ℝ) - S s) * g (Real.pi / 2 - s) := by
        rw [← hflip]; exact intervalIntegral.integral_congr fun s _ ↦ by rw [hS_symm]
      rw [← intervalIntegral.integral_add_adjacent_intervals hp1 hp2, hflip',
        ← intervalIntegral.integral_add hp1 hp2']
      exact intervalIntegral.integral_congr fun s _ ↦ by dsimp [h]; ring
    have hnS_half : 2 * ∫ s in (0 : ℝ)..(Real.pi / 4), ((n : ℝ) - S s) =
        ∫ s in (0 : ℝ)..(Real.pi / 2), ((n : ℝ) - S s) := by
      have hflip := intervalIntegral.integral_comp_sub_left
        (fun s ↦ (n : ℝ) - S s) (Real.pi / 2) (a := (0 : ℝ)) (b := Real.pi / 4)
      rw [sub_zero, show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring] at hflip
      have hflip' : ∫ s in (Real.pi / 4)..(Real.pi / 2), ((n : ℝ) - S s) =
          ∫ s in (0 : ℝ)..(Real.pi / 4), ((n : ℝ) - S s) := by
        rw [← hflip]; exact intervalIntegral.integral_congr fun s _ ↦ by rw [hS_symm]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hnS_cont.intervalIntegrable (μ := volume) (0 : ℝ) (Real.pi / 4))
        (hnS_cont.intervalIntegrable (μ := volume) (Real.pi / 4) (Real.pi / 2))
      rw [← hadj, hflip']; ring
    have hnS_anti : AntitoneOn (fun s ↦ (n : ℝ) - S s) (Ioo 0 (Real.pi / 4)) := by
      intro s₁ hs₁ s₂ hs₂ hle
      dsimp only [S]
      rw [sum_sin_two_mul_foldedAngle_odd hn hodd s₁, sum_sin_two_mul_foldedAngle_odd hn hodd s₂]
      have hsin_pos : 0 < Real.sin (Real.pi / (2 * n)) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity)
          ((div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos]))
      have hcos_le : Real.cos ((Real.pi / 2 - 2 * s₁) / n) ≤
          Real.cos ((Real.pi / 2 - 2 * s₂) / n) :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨div_nonneg (by linarith [hs₂.2]) hn_pos.le,
            (div_le_iff₀ hn_pos).mpr (by nlinarith [hs₂.1, Real.pi_pos])⟩
          ⟨div_nonneg (by linarith [hs₁.2]) hn_pos.le,
            (div_le_iff₀ hn_pos).mpr (by nlinarith [hs₁.1, Real.pi_pos])⟩
          (div_le_div_of_nonneg_right (by linarith) hn_pos.le)
      linarith [div_le_div_of_nonneg_right hcos_le hsin_pos.le]
    have hh_anti : AntitoneOn h (Ioo 0 (Real.pi / 4)) := by
      intro s₁ hs₁ s₂ hs₂ hle
      have hrew : ∀ s ∈ Ioo (0 : ℝ) (Real.pi / 4),
          h s = (2 : ℝ) ^ (-α) * (Real.sin s ^ (-α) + Real.cos s ^ (-α)) - 2 := fun s hs ↦ by
        dsimp only [h, g]
        rw [Real.sin_pi_div_two_sub,
          Real.mul_rpow zero_le_two
            (Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le (by linarith [hs.2, Real.pi_pos])),
          Real.mul_rpow zero_le_two
            (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1, Real.pi_pos],
              by linarith [hs.2, Real.pi_pos]⟩)]
        ring
      rw [hrew s₁ hs₁, hrew s₂ hs₂]
      have hmain := antitoneOn_sin_rpow_add_cos_rpow hα_pos hs₁ hs₂ hle
      have h2pos : 0 ≤ (2 : ℝ) ^ (-α) := Real.rpow_nonneg zero_le_two _
      nlinarith
    have hprod_h_int : IntervalIntegrable (fun s ↦ ((n : ℝ) - S s) * h s) volume 0 (Real.pi / 4) :=
      (hh_int.mul_continuousOn hnS_cont.continuousOn).congr fun s _ ↦ mul_comm _ _
    have hcheb := Real.integral_mul_ge_of_antitoneOn (by positivity : (0 : ℝ) < Real.pi / 4)
      hnS_anti hh_anti
      (hnS_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp hh_int)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp hprod_h_int)
    have hconv : ∀ f : ℝ → ℝ, ∫ s in Ioo (0 : ℝ) (Real.pi / 4), f s =
        ∫ s in (0 : ℝ)..(Real.pi / 4), f s := fun f ↦ by
      rw [intervalIntegral.integral_of_le (by positivity), setIntegral_congr_set Ioo_ae_eq_Ioc]
    rw [hconv, hconv, hconv, hh_val] at hcheb
    rw [hsplit]; nlinarith [Real.pi_pos, hnS_half, hnS_pos, hg_pos]

/-! ### Section 3: Hyperbolic Integrals and Core/Tail Bounds for $C_1, C_2, C_3$ -/

private lemma two_mul_sinh_mul_exp_neg (c θ : ℝ) :
    2 * (Real.sinh θ * Real.exp (-(c * θ))) =
      Real.exp (-(c - 1) * θ) - Real.exp (-(c + 1) * θ) := by
  rw [Real.sinh_eq]
  have h1 : Real.exp θ * Real.exp (-(c * θ)) = Real.exp (-(c - 1) * θ) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-θ) * Real.exp (-(c * θ)) = Real.exp (-(c + 1) * θ) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination h1 - h2

private lemma integrableOn_and_integral_two_mul_sinh_mul_exp_neg {c : ℝ} (hc : 1 < c) :
    IntegrableOn (fun θ : ℝ ↦ 2 * (Real.sinh θ * Real.exp (-(c * θ)))) (Ioi 0) ∧
      ∫ θ in Ioi (0 : ℝ), 2 * (Real.sinh θ * Real.exp (-(c * θ))) = 2 / (c ^ 2 - 1) := by
  have h1 := integrableOn_exp_mul_Ioi (by linarith : -(c - 1) < 0) 0
  have h2 := integrableOn_exp_mul_Ioi (by linarith : -(c + 1) < 0) 0
  refine ⟨(h1.sub h2).congr_fun (fun θ _ ↦ (two_mul_sinh_mul_exp_neg c θ).symm) measurableSet_Ioi,
    ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi fun θ _ ↦ two_mul_sinh_mul_exp_neg c θ,
    integral_sub h1 h2, integral_exp_mul_Ioi (by linarith) 0,
    integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, Real.exp_zero]
  have hsq : c ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [show -(c - 1) ≠ 0 by linarith, show -(c + 1) ≠ 0 by linarith, hsq]; ring

private lemma integrableOn_and_integral_sinh_exp_one_sub_exp_rpow {n : ℕ} (hn : 1 ≤ n)
    {c α : ℝ} (hc : 1 < c) (hα : α < 1) :
    IntegrableOn (fun θ : ℝ ↦
        2 * (Real.sinh θ * Real.exp (-(c * θ)) * (1 - Real.exp (-((n : ℝ) * θ))) ^ (-α)))
        (Ioi 0) ∧
      (∫ θ in Ioi (0 : ℝ),
        2 * (Real.sinh θ * Real.exp (-(c * θ)) * (1 - Real.exp (-((n : ℝ) * θ))) ^ (-α))) =
        (1 / (n : ℝ)) * (ProbabilityTheory.beta ((c - 1) / n) (1 - α) -
          ProbabilityTheory.beta ((c + 1) / n) (1 - α)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set a : ℝ := (c - 1) / n
  set b : ℝ := (c + 1) / n
  have ha : 0 < a := div_pos (by linarith) hn_pos
  have hb : 0 < b := div_pos (by linarith) hn_pos
  have h1α : 0 < 1 - α := by linarith
  let g : ℝ → ℝ := fun t ↦
    t ^ (a - 1) * (1 - t) ^ ((1 - α) - 1) - t ^ (b - 1) * (1 - t) ^ ((1 - α) - 1)
  have hg_int : IntegrableOn g (Ioo 0 1) :=
    ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, h1α⟩).sub
      (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hb, h1α⟩))
  have hg_val : ∫ t in Ioo (0 : ℝ) 1, g t =
      ProbabilityTheory.beta a (1 - α) - ProbabilityTheory.beta b (1 - α) := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub
        (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha h1α ⟨le_rfl, zero_le_one⟩
          ⟨zero_le_one, le_rfl⟩)
        (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hb h1α ⟨le_rfl, zero_le_one⟩
          ⟨zero_le_one, le_rfl⟩),
      TauCeti.integral_rpow_mul_one_sub_rpow ha h1α,
      TauCeti.integral_rpow_mul_one_sub_rpow hb h1α]
  have hd : ∀ θ ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-((n : ℝ) * s)))
        (-(n : ℝ) * Real.exp (-((n : ℝ) * θ))) (Ioi 0) θ := fun θ _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -((n : ℝ) * s)) (-(n : ℝ)) θ := by
      have h := (hasDerivAt_id θ).const_mul (-(n : ℝ))
      rw [mul_one] at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by dsimp; ring)
    simpa [Function.comp_def, mul_comm] using
      ((Real.hasDerivAt_exp (-((n : ℝ) * θ))).comp θ hlin).hasDerivWithinAt (s := Ioi 0)
  have hinj : InjOn (fun s : ℝ ↦ Real.exp (-((n : ℝ) * s))) (Ioi 0) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ hn_pos.ne' (neg_injective (Real.exp_injective h))
  have himg : (fun s : ℝ ↦ Real.exp (-((n : ℝ) * s))) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext t; simp only [mem_image, mem_Ioi, mem_Ioo]
    refine ⟨fun ⟨θ, hθ, h⟩ ↦ h ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩,
      fun ⟨ht0, ht1⟩ ↦ ⟨-Real.log t / n, div_pos (by linarith [Real.log_neg ht0 ht1]) hn_pos, ?_⟩⟩
    rw [mul_div_cancel₀ _ hn_pos.ne', neg_neg, Real.exp_log ht0]
  have hpt : ∀ θ ∈ Ioi (0 : ℝ),
      |-(n : ℝ) * Real.exp (-((n : ℝ) * θ))| • g (Real.exp (-((n : ℝ) * θ))) =
        (n : ℝ) * (2 * (Real.sinh θ * Real.exp (-(c * θ)) *
          (1 - Real.exp (-((n : ℝ) * θ))) ^ (-α))) := fun θ _ ↦ by
    rw [smul_eq_mul, neg_mul, abs_neg, abs_of_pos (mul_pos hn_pos (Real.exp_pos _))]
    dsimp only [g]
    rw [show (1 - α) - 1 = -α by ring, ← sub_mul, ← Real.exp_mul, ← Real.exp_mul]
    have e1 : Real.exp (-((n : ℝ) * θ)) * Real.exp (-((n : ℝ) * θ) * (a - 1)) =
        Real.exp (-(c - 1) * θ) := by
      rw [← Real.exp_add]; congr 1; dsimp [a]; field_simp [hn_pos.ne']; ring
    have e2 : Real.exp (-((n : ℝ) * θ)) * Real.exp (-((n : ℝ) * θ) * (b - 1)) =
        Real.exp (-(c + 1) * θ) := by
      rw [← Real.exp_add]; congr 1; dsimp [b]; field_simp [hn_pos.ne']; ring
    rw [mul_assoc, ← mul_assoc (Real.exp _), mul_sub, e1, e2, ← two_mul_sinh_mul_exp_neg c θ]
    ring
  have hint_n := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj g
    ).mp (himg.symm ▸ hg_int)
  have hint_scaled : IntegrableOn (fun θ : ℝ ↦
      (n : ℝ) * (2 * (Real.sinh θ * Real.exp (-(c * θ)) *
        (1 - Real.exp (-((n : ℝ) * θ))) ^ (-α)))) (Ioi 0) :=
    hint_n.congr_fun hpt measurableSet_Ioi
  have hint_out : IntegrableOn (fun θ : ℝ ↦
      2 * (Real.sinh θ * Real.exp (-(c * θ)) * (1 - Real.exp (-((n : ℝ) * θ))) ^ (-α)))
      (Ioi 0) :=
    IntegrableOn.congr_fun (hint_scaled.const_mul (n : ℝ)⁻¹)
      (fun θ _ ↦ by rw [inv_mul_cancel_left₀ hn_pos.ne']) measurableSet_Ioi
  refine ⟨hint_out, ?_⟩
  have hjac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj g
  rw [himg, hg_val, setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul] at hjac
  rw [hjac, one_div, inv_mul_cancel_left₀ hn_pos.ne']

private lemma setIntegral_lt_of_forall_lt {s : Set ℝ} (hs_meas : MeasurableSet s)
    (hs_vol : 0 < volume s) {f g : ℝ → ℝ} (hfi : IntegrableOn f s) (hgi : IntegrableOn g s)
    (hlt : ∀ x ∈ s, f x < g x) : ∫ x in s, f x < ∫ x in s, g x := by
  have hpos : 0 < ∫ x in s, (g x - f x) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem hs_meas fun x hx ↦ sub_nonneg.mpr (hlt x hx).le) (hgi.sub hfi)]
    exact lt_of_lt_of_le hs_vol (measure_mono fun x hx ↦ ⟨sub_ne_zero.mpr (hlt x hx).ne', hx⟩)
  rwa [integral_sub hgi hfi, sub_pos] at hpos

private lemma ae_exp_nat_mul_I_ne_one {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ θ : ℝ ∂volume, Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) ≠ 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub : {θ : ℝ | Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) = 1} ⊆
      Set.range (fun k : ℤ ↦ (k : ℝ) * (2 * Real.pi / n)) := by
    intro θ hθ
    change Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) = 1 at hθ
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hθ
    have hre : (n : ℝ) * θ = (k : ℝ) * (2 * Real.pi) := by
      have hcancel : (n : ℂ) * (θ : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ)) := by
        apply mul_right_cancel₀ Complex.I_ne_zero; linear_combination hk
      simpa using congrArg Complex.re hcancel
    exact ⟨k, by field_simp [hn_pos.ne']; linarith⟩
  have hnull : volume {θ : ℝ | Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) = 1} = 0 :=
    ((Set.countable_range _).mono hsub).measure_zero volume
  rw [ae_iff]; simpa [Classical.not_not] using hnull

private lemma norm_exp_mul_I_sub_one (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (x / 2)| := by
  have hsq : ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (x / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have h := Real.cos_two_mul (x / 2)
      rw [show 2 * (x / 2) = x by ring] at h
      linarith [Real.sin_sq_add_cos_sq (x / 2)]
    rw [mul_pow, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq x, hcos]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Integrability and two-sided bounds for the core trigonometric integral
$C_1 = 2 \int_0^\pi \sin\theta \, |\Phi_n(e^{i\theta})|^{-\alpha}\,d\theta$. -/
theorem cyclotomic_C1_integrable_and_bounds {n : ℕ} (hn : 3 ≤ n) {α : ℝ}
    (hα_pos : 0 < α) (hα_hi : α < 1) :
    IntegrableOn (fun θ : ℝ ↦ 2 * (Real.sin θ *
        ‖(Polynomial.cyclotomic n ℂ).eval (Complex.exp (θ * Complex.I))‖ ^ (-α)))
        (Ioo 0 Real.pi) ∧
      4 * Real.exp (-((n.divisors.card : ℝ) * Real.log n / 2) * α) ≤
        (∫ θ in Ioo (0 : ℝ) Real.pi, 2 * (Real.sin θ *
          ‖(Polynomial.cyclotomic n ℂ).eval (Complex.exp (θ * Complex.I))‖ ^ (-α))) ∧
      (∫ θ in Ioo (0 : ℝ) Real.pi, 2 * (Real.sin θ *
          ‖(Polynomial.cyclotomic n ℂ).eval (Complex.exp (θ * Complex.I))‖ ^ (-α))) ≤
        (2 : ℝ) ^ α * Real.exp (((n.divisors.card : ℝ) ^ 2 * Real.log n / 2) * α) *
          (4 + (2 : ℝ) ^ (1 - α) * ProbabilityTheory.beta ((1 - α) / 2) (1 / 2) - 2 * Real.pi) := by
  set K_hi : ℝ := (2 : ℝ) ^ α * Real.exp (((n.divisors.card : ℝ) ^ 2 * Real.log n / 2) * α)
  set K_lo : ℝ := Real.exp (-((n.divisors.card : ℝ) * Real.log n / 2) * α)
  obtain ⟨hdom_int, hdom_lt⟩ := integral_sin_mul_two_mul_sin_rpow_lt hn hα_pos hα_hi
  have hdom_ioo : IntegrableOn
      (fun θ : ℝ ↦ 2 * K_hi * (Real.sin θ * (2 * |Real.sin (n * θ / 2)|) ^ (-α)))
      (Ioo 0 Real.pi) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mp hdom_int).const_mul _
  have hae_ne : ∀ᵐ θ : ℝ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)),
      Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) ≠ 1 :=
    ae_restrict_of_ae (ae_exp_nat_mul_I_ne_one (n := n) (by omega))
  have hmeas_C1 : AEStronglyMeasurable
      (fun θ : ℝ ↦ 2 * (Real.sin θ *
        ‖(Polynomial.cyclotomic n ℂ).eval (Complex.exp (θ * Complex.I))‖ ^ (-α)))
      (volume.restrict (Ioo 0 Real.pi)) := by
    have hcont_cyc : Continuous (fun θ : ℝ ↦
        ‖(Polynomial.cyclotomic n ℂ).eval (Complex.exp ((θ : ℂ) * Complex.I))‖) :=
      ((Polynomial.cyclotomic n ℂ).continuous.comp (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const))).norm
    exact (measurable_const.mul (Real.continuous_sin.measurable.mul
      (hcont_cyc.measurable.pow_const (-α)))).aestronglyMeasurable
  have hae_hi : ∀ᵐ θ : ℝ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)),
      2 * (Real.sin θ * ‖(Polynomial.cyclotomic n ℂ).eval (Complex.exp (θ * Complex.I))‖ ^ (-α)) ≤
        2 * K_hi * (Real.sin θ * (2 * |Real.sin (n * θ / 2)|) ^ (-α)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ne] with θ hθ hne
    have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hzn : (Complex.exp ((θ : ℂ) * Complex.I)) ^ n ≠ 1 := by
      rwa [← Complex.exp_nat_mul, ← mul_assoc]
    have hz1 : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ < 2 := by
      rw [norm_exp_mul_I_sub_one, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi
        (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos]))]
      have hcos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
      nlinarith [Real.sin_sq_add_cos_sq (θ / 2), sq_pos_of_pos hcos]
    have hinv := inv_norm_eval_cyclotomic_lt hn (by rw [Complex.norm_exp_ofReal_mul_I]) hzn hz1
    have hzn_norm : ‖(Complex.exp ((θ : ℂ) * Complex.I)) ^ n - 1‖ =
        2 * |Real.sin (n * θ / 2)| := by
      rw [← Complex.exp_nat_mul, show (n : ℂ) * ((θ : ℂ) * Complex.I) =
        (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring, norm_exp_mul_I_sub_one]
    rw [hzn_norm] at hinv
    have hsin2_pos : 0 < 2 * |Real.sin (n * θ / 2)| := by
      rw [← hzn_norm]; exact norm_pos_iff.mpr (sub_ne_zero.mpr hzn)
    have hrpow_le : ‖(Polynomial.cyclotomic n ℂ).eval (Complex.exp (θ * Complex.I))‖ ^ (-α) ≤
        K_hi * (2 * |Real.sin (n * θ / 2)|) ^ (-α) := by
      rw [Real.rpow_neg (norm_nonneg _), ← Real.inv_rpow (norm_nonneg _)]
      have h1 := Real.rpow_le_rpow (inv_nonneg.mpr (norm_nonneg _)) hinv.le hα_pos.le
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
        Real.div_rpow zero_le_two hsin2_pos.le, ← Real.exp_mul, div_eq_mul_inv,
        ← Real.rpow_neg hsin2_pos.le] at h1
      dsimp only [K_hi]; linarith
    nlinarith
  have hC1_int : IntegrableOn
      (fun θ : ℝ ↦ 2 * (Real.sin θ *
        ‖(Polynomial.cyclotomic n ℂ).eval (Complex.exp (θ * Complex.I))‖ ^ (-α)))
      (Ioo 0 Real.pi) := by
    refine hdom_ioo.mono' hmeas_C1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_hi] with θ hθ hle
    rw [Real.norm_of_nonneg (mul_nonneg zero_le_two (mul_nonneg
      (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le (Real.rpow_nonneg (norm_nonneg _) _)))]
    exact hle
  refine ⟨hC1_int, ?_, ?_⟩
  · have hlo_int : IntegrableOn (fun θ : ℝ ↦ 2 * K_lo * Real.sin θ) (Ioo 0 Real.pi) :=
      (Real.continuous_sin.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _
    have hlo_val : ∫ θ in Ioo (0 : ℝ) Real.pi, 2 * K_lo * Real.sin θ = 4 * K_lo := by
      rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le Real.pi_pos.le, integral_sin, Real.cos_zero,
        Real.cos_pi]
      ring
    rw [← hlo_val]
    refine setIntegral_mono_ae_restrict hlo_int hC1_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ne] with θ hθ hne
    have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hzn : (Complex.exp ((θ : ℂ) * Complex.I)) ^ n ≠ 1 := by
      rwa [← Complex.exp_nat_mul, ← mul_assoc]
    have hcyc_pos : 0 < ‖(Polynomial.cyclotomic n ℂ).eval (Complex.exp (θ * Complex.I))‖ := by
      rw [norm_pos_iff]; intro h0
      have hp := Polynomial.prod_cyclotomic_eval_eq_pow_sub_one (R := ℂ) (n := n)
        (by omega) (Complex.exp (θ * Complex.I))
      rw [← Finset.mul_prod_erase _ _ (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩), h0, zero_mul]
        at hp
      exact hzn (sub_eq_zero.mp hp.symm)
    have hup := norm_eval_cyclotomic_le_exp (by omega : 2 ≤ n)
      (z := Complex.exp ((θ : ℂ) * Complex.I)) (by rw [Complex.norm_exp_ofReal_mul_I])
    have hrpow := Real.rpow_le_rpow_of_nonpos hcyc_pos hup (by linarith : -α ≤ 0)
    rw [← Real.exp_mul, show (n.divisors.card : ℝ) * Real.log n / 2 * -α =
      -((n.divisors.card : ℝ) * Real.log n / 2) * α by ring] at hrpow
    dsimp only [K_lo]; nlinarith
  · calc (∫ θ in Ioo (0 : ℝ) Real.pi, 2 * (Real.sin θ *
          ‖(Polynomial.cyclotomic n ℂ).eval (Complex.exp (θ * Complex.I))‖ ^ (-α)))
        ≤ ∫ θ in Ioo (0 : ℝ) Real.pi,
            2 * K_hi * (Real.sin θ * (2 * |Real.sin (n * θ / 2)|) ^ (-α)) :=
          setIntegral_mono_ae_restrict hC1_int hdom_ioo hae_hi
      _ = 2 * K_hi * ∫ θ in (0 : ℝ)..Real.pi,
            Real.sin θ * (2 * |Real.sin (n * θ / 2)|) ^ (-α) := by
          rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
            ← intervalIntegral.integral_of_le Real.pi_pos.le]
      _ ≤ 2 * K_hi * (2 + (2 : ℝ) ^ (-α) *
            ProbabilityTheory.beta ((1 - α) / 2) (1 / 2) - Real.pi) :=
          mul_le_mul_of_nonneg_left hdom_lt.le (by positivity)
      _ = K_hi * (4 + (2 : ℝ) ^ (1 - α) *
            ProbabilityTheory.beta ((1 - α) / 2) (1 / 2) - 2 * Real.pi) := by
          have h2 : (2 : ℝ) * (2 : ℝ) ^ (-α) = (2 : ℝ) ^ (1 - α) := by
            rw [show (1 - α : ℝ) = 1 + -α by ring, Real.rpow_add two_pos, Real.rpow_one]
          linear_combination K_hi * ProbabilityTheory.beta ((1 - α) / 2) (1 / 2) * h2

/-- Integrability and strict two-sided Beta-function bounds for the hyperbolic tail integrals
$C_2, C_3 = 2 \int_0^\infty \sinh\theta \, e^{-c\theta} \Phi_n(\pm e^{-\theta})^{-\alpha}\,d\theta$
with `sgn ∈ {1, -1}` and `c > 1`. -/
theorem cyclotomic_tail_integrable_and_bounds {n : ℕ} (hn : 3 ≤ n) {c α : ℝ}
    (hc : 1 < c) (hα_pos : 0 < α) (hα_hi : α < 1) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    IntegrableOn (fun θ : ℝ ↦ 2 * (Real.sinh θ * Real.exp (-(c * θ)) *
        ((Polynomial.cyclotomic n ℝ).eval (sgn * Real.exp (-θ))) ^ (-α))) (Ioi 0) ∧
      2 / (c ^ 2 - 1) * Real.exp (-((n.divisors.card : ℝ) * Real.log n / 2) * α) <
        (∫ θ in Ioi (0 : ℝ), 2 * (Real.sinh θ * Real.exp (-(c * θ)) *
          ((Polynomial.cyclotomic n ℝ).eval (sgn * Real.exp (-θ))) ^ (-α))) ∧
      (∫ θ in Ioi (0 : ℝ), 2 * (Real.sinh θ * Real.exp (-(c * θ)) *
          ((Polynomial.cyclotomic n ℝ).eval (sgn * Real.exp (-θ))) ^ (-α))) <
        (2 : ℝ) ^ α * Real.exp (((n.divisors.card : ℝ) ^ 2 * Real.log n / 2) * α) *
          ((1 / (n : ℝ)) * ProbabilityTheory.beta ((c - 1) / n) (1 - α) -
            (1 / (n : ℝ)) * ProbabilityTheory.beta ((c + 1) / n) (1 - α)) := by
  set K_lo : ℝ := Real.exp (-((n.divisors.card : ℝ) * Real.log n / 2) * α)
  set K_hi : ℝ := (2 : ℝ) ^ α * Real.exp (((n.divisors.card : ℝ) ^ 2 * Real.log n / 2) * α)
  have habs_sgn : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  obtain ⟨hlo_base_int, hlo_base_val⟩ := integrableOn_and_integral_two_mul_sinh_mul_exp_neg hc
  obtain ⟨hhi_base_int, hhi_base_val⟩ :=
    integrableOn_and_integral_sinh_exp_one_sub_exp_rpow (n := n) (by omega) hc hα_hi
  have hpt_bounds : ∀ θ ∈ Ioi (0 : ℝ),
      K_lo * (2 * (Real.sinh θ * Real.exp (-(c * θ)))) <
        2 * (Real.sinh θ * Real.exp (-(c * θ)) *
          ((Polynomial.cyclotomic n ℝ).eval (sgn * Real.exp (-θ))) ^ (-α)) ∧
      2 * (Real.sinh θ * Real.exp (-(c * θ)) *
          ((Polynomial.cyclotomic n ℝ).eval (sgn * Real.exp (-θ))) ^ (-α)) <
        K_hi * (2 * (Real.sinh θ * Real.exp (-(c * θ)) *
          (1 - Real.exp (-((n : ℝ) * θ))) ^ (-α))) := by
    intro θ hθ
    have hθ_pos : 0 < θ := mem_Ioi.mp hθ
    have hsinh_pos := Real.sinh_pos_iff.mpr hθ_pos
    have hexp_pos : 0 < Real.exp (-θ) := Real.exp_pos _
    have hexp_lt : Real.exp (-θ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have habs_lt : |sgn * Real.exp (-θ)| < 1 := by
      rw [abs_mul, habs_sgn, one_mul, abs_of_pos hexp_pos]; exact hexp_lt
    have hcyc_pos := cyclotomic_eval_real_pos hn (sgn * Real.exp (-θ))
    constructor
    · have hlt := eval_cyclotomic_real_lt_exp hn habs_lt
      have hrpow := Real.rpow_lt_rpow_of_neg hcyc_pos hlt (neg_lt_zero.mpr hα_pos)
      rw [← Real.exp_mul, show (n.divisors.card : ℝ) * Real.log n / 2 * -α =
        -((n.divisors.card : ℝ) * Real.log n / 2) * α by ring] at hrpow
      dsimp only [K_lo]
      nlinarith [mul_pos hsinh_pos (Real.exp_pos (-(c * θ)))]
    · set z : ℂ := ((sgn * Real.exp (-θ) : ℝ) : ℂ)
      have hz_norm : ‖z‖ ≤ 1 := by
        dsimp only [z]; rw [Complex.norm_real, Real.norm_eq_abs]; exact habs_lt.le
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hexp_n_lt : Real.exp (-((n : ℝ) * θ)) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith)
      have h1_sub_pos : 0 < 1 - Real.exp (-((n : ℝ) * θ)) := by linarith
      have hzn_ge : 1 - Real.exp (-((n : ℝ) * θ)) ≤ ‖z ^ n - 1‖ := by
        have hzpow : z ^ n = ((sgn ^ n * Real.exp (-((n : ℝ) * θ)) : ℝ) : ℂ) := by
          dsimp only [z]; rw [← Complex.ofReal_pow, mul_pow, ← Real.exp_nat_mul]
          congr 2; ring
        rw [hzpow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
        have hsgn_pow : sgn ^ n ≤ 1 := by
          rcases hsgn with rfl | rfl
          · simp
          · rcases neg_one_pow_eq_or ℝ n with h | h <;> linarith
        have hlt1 : sgn ^ n * Real.exp (-((n : ℝ) * θ)) ≤ Real.exp (-((n : ℝ) * θ)) :=
          mul_le_of_le_one_left (Real.exp_pos _).le hsgn_pow
        rw [abs_of_neg (by linarith)]; linarith
      have hzn : z ^ n ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le h1_sub_pos hzn_ge))
      have hz1 : ‖z - 1‖ < 2 := by
        calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le z 1
          _ < 1 + 1 := by
              rw [norm_one]; dsimp only [z]; rw [Complex.norm_real, Real.norm_eq_abs]; linarith
          _ = 2 := by norm_num
      have hinv := inv_norm_eval_cyclotomic_lt hn hz_norm hzn hz1
      have hnorm_cyc : ‖(Polynomial.cyclotomic n ℂ).eval z‖ =
          (Polynomial.cyclotomic n ℝ).eval (sgn * Real.exp (-θ)) := by
        have h := (Polynomial.eval_map_apply Complex.ofRealHom (p := Polynomial.cyclotomic n ℝ)
          (x := sgn * Real.exp (-θ))).symm
        simp only [Polynomial.map_cyclotomic, Complex.ofRealHom_eq_coe] at h
        dsimp only [z]
        rw [← h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcyc_pos]
      rw [hnorm_cyc] at hinv
      have hinv_le : ((Polynomial.cyclotomic n ℝ).eval (sgn * Real.exp (-θ)))⁻¹ <
          2 / (1 - Real.exp (-((n : ℝ) * θ))) *
            Real.exp ((n.divisors.card : ℝ) ^ 2 * Real.log n / 2) :=
        hinv.trans_le (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left zero_le_two h1_sub_pos hzn_ge) (Real.exp_pos _).le)
      have hrpow := Real.rpow_lt_rpow (inv_nonneg.mpr hcyc_pos.le) hinv_le hα_pos
      rw [Real.inv_rpow hcyc_pos.le, ← Real.rpow_neg hcyc_pos.le,
        Real.mul_rpow (by positivity) (Real.exp_pos _).le,
        Real.div_rpow zero_le_two h1_sub_pos.le, ← Real.exp_mul, div_eq_mul_inv,
        ← Real.rpow_neg h1_sub_pos.le] at hrpow
      dsimp only [K_hi]
      nlinarith [mul_pos hsinh_pos (Real.exp_pos (-(c * θ)))]
  have hmeas_tail : AEStronglyMeasurable
      (fun θ : ℝ ↦ 2 * (Real.sinh θ * Real.exp (-(c * θ)) *
        ((Polynomial.cyclotomic n ℝ).eval (sgn * Real.exp (-θ))) ^ (-α)))
      (volume.restrict (Ioi 0)) := by
    have hcont : Continuous (fun θ : ℝ ↦
        (Polynomial.cyclotomic n ℝ).eval (sgn * Real.exp (-θ))) :=
      (Polynomial.cyclotomic n ℝ).continuous.comp (continuous_const.mul (Real.continuous_exp.comp
        continuous_neg))
    exact (measurable_const.mul ((Real.continuous_sinh.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).measurable.mul
      (hcont.measurable.pow_const (-α)))).aestronglyMeasurable
  have hint_t : IntegrableOn
      (fun θ : ℝ ↦ 2 * (Real.sinh θ * Real.exp (-(c * θ)) *
        ((Polynomial.cyclotomic n ℝ).eval (sgn * Real.exp (-θ))) ^ (-α))) (Ioi 0) := by
    refine (hhi_base_int.const_mul K_hi).mono' hmeas_tail ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with θ hθ
    rw [Real.norm_of_nonneg (mul_nonneg zero_le_two (mul_nonneg
      (mul_nonneg (Real.sinh_pos_iff.mpr (mem_Ioi.mp hθ)).le (Real.exp_pos _).le)
      (Real.rpow_nonneg (cyclotomic_eval_real_pos hn _).le _)))]
    exact (hpt_bounds θ hθ).2.le
  have hvol : 0 < volume (Ioi (0 : ℝ)) := by simp [Real.volume_Ioi]
  refine ⟨hint_t, ?_, ?_⟩
  · calc 2 / (c ^ 2 - 1) * K_lo
        = K_lo * ∫ θ in Ioi (0 : ℝ), 2 * (Real.sinh θ * Real.exp (-(c * θ))) := by
          rw [hlo_base_val]; ring
      _ = ∫ θ in Ioi (0 : ℝ), K_lo * (2 * (Real.sinh θ * Real.exp (-(c * θ)))) :=
          (integral_const_mul _ _).symm
      _ < ∫ θ in Ioi (0 : ℝ), 2 * (Real.sinh θ * Real.exp (-(c * θ)) *
            ((Polynomial.cyclotomic n ℝ).eval (sgn * Real.exp (-θ))) ^ (-α)) :=
          setIntegral_lt_of_forall_lt measurableSet_Ioi hvol
            (hlo_base_int.const_mul K_lo) hint_t fun θ hθ ↦ (hpt_bounds θ hθ).1
  · calc (∫ θ in Ioi (0 : ℝ), 2 * (Real.sinh θ * Real.exp (-(c * θ)) *
            ((Polynomial.cyclotomic n ℝ).eval (sgn * Real.exp (-θ))) ^ (-α)))
        < ∫ θ in Ioi (0 : ℝ), K_hi * (2 * (Real.sinh θ * Real.exp (-(c * θ)) *
            (1 - Real.exp (-((n : ℝ) * θ))) ^ (-α))) :=
          setIntegral_lt_of_forall_lt measurableSet_Ioi hvol
            hint_t (hhi_base_int.const_mul K_hi) fun θ hθ ↦ (hpt_bounds θ hθ).2
      _ = K_hi * ∫ θ in Ioi (0 : ℝ), 2 * (Real.sinh θ * Real.exp (-(c * θ)) *
            (1 - Real.exp (-((n : ℝ) * θ))) ^ (-α)) := integral_const_mul _ _
      _ = K_hi * ((1 / (n : ℝ)) * ProbabilityTheory.beta ((c - 1) / n) (1 - α) -
            (1 / (n : ℝ)) * ProbabilityTheory.beta ((c + 1) / n) (1 - α)) := by
          rw [hhi_base_val]; ring

end Papers.arxiv_2012_13274
