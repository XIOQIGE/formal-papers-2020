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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2012_06891.Basic

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Higher Derivatives of $T(x)$ and Expected Number of Fixed Points

This module formalizes the integral representation and higher-derivative structure of
$T(x) = \partial_q R(x, 1; q)|_{q=1}$ and the alternating-sum formula for $E(\mathcal{F}_n)$ from
Toufik Mansour and Reza Rastegar, *Fixed points of a random restricted growth sequence*
(`arXiv:2012.06891v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_06891.differentiableAt_egfFixedPoints_one`,
  `Papers.arxiv_2012_06891.egfTotalFixedPoints_eq_tsum`,
  `Papers.arxiv_2012_06891.iteratedDeriv_egfTotalFixedPoints_zero`,
  `Papers.arxiv_2012_06891.egfTotalFixedPoints_eq_integral`.
- `Papers.arxiv_2012_06891.derivCoeff`,
  `Papers.arxiv_2012_06891.iteratedDeriv_egfTotalFixedPoints_eq_sum_add_integral`.
- `Papers.arxiv_2012_06891.derivCoeffOGF`,
  `Papers.arxiv_2012_06891.derivCoeffOGF_eq_sum_prod_inv`,
  `Papers.arxiv_2012_06891.prod_inv_one_sub_mul_eq_sum_partial_fractions`,
  `Papers.arxiv_2012_06891.prod_inv_one_sub_X_eq_sum_partial_fractions`,
  `Papers.arxiv_2012_06891.derivCoeffOGF_eq_sum_partial_fractions`.
- `Papers.arxiv_2012_06891.derivCoeff_eq_sum_choose`,
  `Papers.arxiv_2012_06891.derivCoeff_eq_sum_div_factorial`,
  `Papers.arxiv_2012_06891.iteratedDeriv_egfTotalFixedPoints_eq_closed_sum_add_integral`,
  `Papers.arxiv_2012_06891.expectedFixedPoints_eq_div_bell_mul_iteratedDeriv`,
  `Papers.arxiv_2012_06891.expectedFixedPoints_eq_alternating_sum`.

## Source correspondence and errata

Source: `main.tex` (`arXiv:2012.06891v1`), lines 262–274
(`\label{Tn}`, Corollary 1.2 `\label{thm2}`) and lines 348–379 (`\label{eqT1}`, partial
fractions, and proof of Corollary 1.2). Source discrepancies: None.
-/

public section

open scoped Finset Nat Topology
namespace Papers.arxiv_2012_06891
open Combinatorics MeasureTheory Set

/-! ### Series Expansion and Iterated Derivatives of $T(x)$ at $0$ -/

private lemma sum_numFixedPoints_eq_bell_mul_expectedFixedPoints (n : ℕ) :
    (∑ π : RestrictedGrowthSeq n, (numFixedPoints π : ℝ)) =
      (n.bell : ℝ) * expectedFixedPoints n := by
  rw [expectedFixedPoints_eq_sum_rgs, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (bell_pos n).ne')]
private lemma hasDerivAt_pow_div_factorial (k : ℕ) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ (k + 1) / ((k + 1)! : ℝ)) (z ^ k / (k ! : ℝ)) z := by
  refine (((hasDerivAt_id z).fun_pow (k + 1)).div_const ((k + 1)! : ℝ)).congr_deriv ?_
  dsimp only [id]; rw [Nat.add_sub_cancel, mul_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
private lemma summable_of_bell_bound {c : ℕ → ℝ} {C : ℝ} (x : ℝ)
    (hc : ∀ n, |c n| ≤ (n.bell : ℝ) * C ^ n) : Summable fun n : ℕ ↦ c n * (x ^ n / (n ! : ℝ)) := by
  refine Summable.of_norm_bounded (summable_bell_mul_pow_div_factorial (C * |x|)) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg (a := (n ! : ℝ)) (by positivity)]
  exact (mul_le_mul_of_nonneg_right (hc n) (by positivity)).trans_eq (by rw [mul_pow]; ring)
private lemma hasDerivAt_tsum_Ioo {g g' : ℕ → ℝ → ℝ} {u : ℕ → ℝ} {x : ℝ} (hu : Summable u)
    (hg : ∀ n, ∀ z ∈ Ioo (x - 1) (x + 1), HasDerivAt (g n) (g' n z) z)
    (hg' : ∀ n, ∀ z ∈ Ioo (x - 1) (x + 1), ‖g' n z‖ ≤ u n) (hg0 : Summable fun n ↦ g n x) :
    HasDerivAt (fun z ↦ ∑' n, g n z) (∑' n, g' n x) x :=
  hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg'
    ⟨by linarith, by linarith⟩ hg0 ⟨by linarith, by linarith⟩
private lemma hasDerivAt_egfFixedPoints_one_aux (x : ℝ) :
    HasDerivAt (fun q : ℝ ↦ egfFixedPoints x 1 q)
      (∑' n : ℕ, ((n.bell : ℝ) * expectedFixedPoints n) * (x ^ n / (n ! : ℝ))) 1 := by
  let g : ℕ → ℝ → ℝ := fun n q ↦
    (∑ π : RestrictedGrowthSeq n, q ^ numFixedPoints π) * (x ^ n / (n ! : ℝ))
  let g' : ℕ → ℝ → ℝ := fun n q ↦ (∑ π : RestrictedGrowthSeq n,
    (numFixedPoints π : ℝ) * q ^ (numFixedPoints π - 1)) * (x ^ n / (n ! : ℝ))
  have hg : ∀ n : ℕ, ∀ q ∈ Ioo ((1 : ℝ) - 1) (1 + 1), HasDerivAt (g n) (g' n q) q := fun n q _ ↦
    (HasDerivAt.fun_sum fun π _ ↦
      ((hasDerivAt_id q).fun_pow (numFixedPoints π)).congr_deriv (mul_one _)).mul_const _
  have hg' : ∀ n : ℕ, ∀ q ∈ Ioo ((1 : ℝ) - 1) (1 + 1),
      ‖g' n q‖ ≤ (n.bell : ℝ) * (4 * |x|) ^ n / (n ! : ℝ) := fun n q hq ↦ by
    have hq0 : 0 ≤ q := by linarith [hq.1]
    have hq2 : q ≤ 2 := by linarith [hq.2]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg (a := (n ! : ℝ)) (by positivity)]
    have hsum : |∑ π : RestrictedGrowthSeq n,
        (numFixedPoints π : ℝ) * q ^ (numFixedPoints π - 1)| ≤ (n.bell : ℝ) * 4 ^ n := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ (4 : ℝ) ^ n) fun π _ ↦ ?_).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, RestrictedGrowthSeq.card_eq_bell,
            nsmul_eq_mul]))
      rw [abs_mul, abs_of_nonneg (a := (numFixedPoints π : ℝ)) (by positivity),
        abs_of_nonneg (a := q ^ (numFixedPoints π - 1)) (pow_nonneg hq0 _)]
      have h1 : (numFixedPoints π : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast (numFixedPoints_le π).trans Nat.lt_two_pow_self.le
      have h2 : q ^ (numFixedPoints π - 1) ≤ (2 : ℝ) ^ n :=
        (pow_le_pow_left₀ hq0 hq2 _).trans
          (pow_le_pow_right₀ (by norm_num) ((Nat.sub_le _ _).trans (numFixedPoints_le π)))
      exact (mul_le_mul h1 h2 (pow_nonneg hq0 _) (by positivity)).trans_eq
        (by rw [← mul_pow]; norm_num)
    exact (mul_le_mul_of_nonneg_right hsum (by positivity)).trans_eq (by rw [mul_pow]; ring)
  have htsum := hasDerivAt_tsum_Ioo (summable_bell_mul_pow_div_factorial (4 * |x|)) hg hg'
    ((summable_egfFixedPoints x 1 1).congr fun n ↦ by simp [g])
  have hfun : (fun q : ℝ ↦ ∑' n : ℕ, g n q) = fun q : ℝ ↦ egfFixedPoints x 1 q := by
    ext q; rw [egfFixedPoints_eq_tsum_rgs]; exact tsum_congr fun n ↦ by simp [g]
  have hval : (∑' n : ℕ, g' n 1) =
      ∑' n : ℕ, ((n.bell : ℝ) * expectedFixedPoints n) * (x ^ n / (n ! : ℝ)) :=
    tsum_congr fun n ↦ by
      simp only [g', one_pow, mul_one, sum_numFixedPoints_eq_bell_mul_expectedFixedPoints]
  rwa [hfun, hval] at htsum

/-- For every `x : ℝ`, the function `q ↦ R(x, 1; q)` is differentiable at `q = 1`. -/
theorem differentiableAt_egfFixedPoints_one (x : ℝ) :
    DifferentiableAt ℝ (fun q ↦ egfFixedPoints x 1 q) 1 :=
  (hasDerivAt_egfFixedPoints_one_aux x).differentiableAt

/-- Exponential generating series $T(x) = \sum_{n=0}^\infty B_n E(\mathcal{F}_n) \frac{x^n}{n!}$. -/
theorem egfTotalFixedPoints_eq_tsum (x : ℝ) : egfTotalFixedPoints x =
    ∑' n : ℕ, ((n.bell : ℝ) * expectedFixedPoints n) * (x ^ n / (n ! : ℝ)) := by
  rw [egfTotalFixedPoints_def]; exact (hasDerivAt_egfFixedPoints_one_aux x).deriv

private def IsEntireEGF (a : ℕ → ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → Summable fun n : ℕ ↦ |a n| * (R ^ n / (n ! : ℝ))
private lemma IsEntireEGF.summable {a : ℕ → ℝ} (ha : IsEntireEGF a) (x : ℝ) :
    Summable fun n : ℕ ↦ a n * (x ^ n / (n ! : ℝ)) := by
  refine Summable.of_norm_bounded (ha |x| (abs_nonneg x)) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg (a := (n ! : ℝ)) (by positivity)]
private lemma IsEntireEGF.shift {a : ℕ → ℝ} (ha : IsEntireEGF a) :
    IsEntireEGF (fun n ↦ a (n + 1)) := fun R hR ↦ by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ mul_le_mul_of_nonneg_left ?_
    (abs_nonneg _)) ((summable_nat_add_iff 1).2 (ha (R + 1) (by positivity)))
  have hterm : R ^ n * ((n + 1 : ℕ) : ℝ) ≤ (R + 1) ^ (n + 1) := by
    rw [add_pow]; simpa [Nat.choose_succ_self_right] using Finset.single_le_sum
      (f := fun i ↦ R ^ i * (1 : ℝ) ^ (n + 1 - i) * ((n + 1).choose i : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_succ n)))
  rw [div_le_div_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos n))
    (Nat.cast_pos.2 (Nat.factorial_pos (n + 1))), Nat.factorial_succ, Nat.cast_mul]
  exact (by ring : R ^ n * (((n + 1 : ℕ) : ℝ) * (n ! : ℝ)) =
    (R ^ n * ((n + 1 : ℕ) : ℝ)) * (n ! : ℝ)).trans_le (by gcongr)
private lemma IsEntireEGF.hasDerivAt {a : ℕ → ℝ} (ha : IsEntireEGF a) (x : ℝ) :
    HasDerivAt (fun z ↦ ∑' n : ℕ, a n * (z ^ n / (n ! : ℝ)))
      (∑' n : ℕ, a (n + 1) * (x ^ n / (n ! : ℝ))) x := by
  let R : ℝ := |x| + 1
  have htail : HasDerivAt (fun z ↦ ∑' k : ℕ, a (k + 1) * (z ^ (k + 1) / ((k + 1)! : ℝ)))
      (∑' k : ℕ, a (k + 1) * (x ^ k / (k ! : ℝ))) x := by
    refine hasDerivAt_tsum_Ioo (ha.shift R (by positivity))
      (fun k z _ ↦ (hasDerivAt_pow_div_factorial k z).const_mul (a (k + 1))) (fun k z hz ↦ ?_)
      ((summable_nat_add_iff 1).2 (ha.summable x))
    have hzR : |z| ≤ R := abs_le.2 ⟨by dsimp [R]; linarith [hz.1, neg_le_abs x],
      by dsimp [R]; linarith [hz.2, le_abs_self x]⟩
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg (a := (k ! : ℝ)) (by positivity)]
    gcongr
  rw [show (fun z : ℝ ↦ ∑' n : ℕ, a n * (z ^ n / (n ! : ℝ))) =
    fun z ↦ a 0 + ∑' k : ℕ, a (k + 1) * (z ^ (k + 1) / ((k + 1)! : ℝ)) by
      ext z; rw [(ha.summable z).tsum_eq_zero_add]; simp]; exact htail.const_add (a 0)
private lemma IsEntireEGF.iteratedDeriv_zero {a : ℕ → ℝ} (ha : IsEntireEGF a) (n : ℕ) :
    iteratedDeriv n (fun z ↦ ∑' k : ℕ, a k * (z ^ k / (k ! : ℝ))) 0 = a n := by
  rw [iteratedDeriv_eq_iterate]; induction n generalizing a with
  | zero =>
    rw [Function.iterate_zero_apply, tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk])]; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, show deriv (fun z ↦ ∑' k : ℕ, a k * (z ^ k / (k ! : ℝ))) =
      fun z ↦ ∑' k : ℕ, a (k + 1) * (z ^ k / (k ! : ℝ)) from funext fun x ↦ (ha.hasDerivAt x).deriv]
    exact ih ha.shift

/-- The `n`-th derivative of $T(x)$ at `x = 0` equals $B_n E(\mathcal{F}_n)$. -/
theorem iteratedDeriv_egfTotalFixedPoints_zero (n : ℕ) :
    iteratedDeriv n egfTotalFixedPoints 0 = (n.bell : ℝ) * expectedFixedPoints n := by
  have hent : IsEntireEGF (fun k ↦ (k.bell : ℝ) * expectedFixedPoints k) := fun R _ ↦ by
    refine summable_of_bell_bound (C := 2) R fun k ↦ ?_
    dsimp only; rw [abs_abs, ← sum_numFixedPoints_eq_bell_mul_expectedFixedPoints,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    exact (Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ) ^ k) fun π _ ↦ by
      exact_mod_cast (numFixedPoints_le π).trans Nat.lt_two_pow_self.le).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, RestrictedGrowthSeq.card_eq_bell, nsmul_eq_mul])
  rw [funext egfTotalFixedPoints_eq_tsum]; exact hent.iteratedDeriv_zero n

/-! ### Integral Representation of $T(x)$ -/

private lemma numBlocks_eq_iff_eq_identityRGS {n : ℕ} (π : RestrictedGrowthSeq n) :
    π.numBlocks = n ↔ π = identityRGS n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ numBlocks_identityRGS n⟩
  have hinj := Finset.card_image_iff.1
    (by rw [← π.numBlocks_def, h, Finset.card_univ, Fintype.card_fin])
  have hsum_img : (∑ i : Fin n, π i) = ∑ c ∈ Finset.range n, c := by
    rw [← Finset.sum_image (f := fun c ↦ c) fun i hi j hj hij ↦ hinj hi hj hij,
      π.image_eq_range_numBlocks, h]
  have hdiff : ∑ i : Fin n, ((i.1 : ℤ) - (π i : ℤ)) = 0 := by
    rw [Finset.sum_sub_distrib, show (∑ i : Fin n, (i.1 : ℤ)) = (∑ i : Fin n, i.1 : ℕ) by
      push_cast; rfl, show (∑ i : Fin n, (π i : ℤ)) = (∑ i : Fin n, π i : ℕ) by push_cast; rfl,
      Fin.sum_univ_eq_sum_range (fun k ↦ k) n, hsum_img, sub_self]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    sub_nonneg.2 (Int.ofNat_le.2 (π.apply_le_coe i))).1 hdiff
  refine DFunLike.ext _ _ fun i ↦ ?_
  rw [identityRGS_apply]; exact (Int.ofNat_inj.1 (sub_eq_zero.1 (hall i (Finset.mem_univ i)))).symm
private def initRGS {n : ℕ} (π : RestrictedGrowthSeq (n + 1)) : RestrictedGrowthSeq n where
  toFun i := π i.castSucc
  isRestrictedGrowth' i := by
    refine (π.isRestrictedGrowth i.castSucc).trans (Finset.sup_le fun j hj ↦ ?_)
    have hj_lt : j.1 < i.1 := Fin.lt_def.1 (Finset.mem_filter.1 hj).2
    let j' : Fin n := ⟨j.1, hj_lt.trans i.isLt⟩; rw [← (Fin.ext rfl : j'.castSucc = j)]
    exact Finset.le_sup (f := fun k : Fin n ↦ π k.castSucc + 1)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.lt_def.2 hj_lt⟩)
@[simp] private lemma initRGS_apply {n : ℕ} (π : RestrictedGrowthSeq (n + 1)) (i : Fin n) :
    initRGS π i = π i.castSucc := rfl
private lemma apply_last_lt_initRGS_numBlocks_succ {n : ℕ} (π : RestrictedGrowthSeq (n + 1)) :
    π (Fin.last n) < (initRGS π).numBlocks + 1 := by
  refine Nat.lt_succ_of_le ((π.isRestrictedGrowth (Fin.last n)).trans (Finset.sup_le fun j hj ↦ ?_))
  let j' : Fin n := ⟨j.1, Fin.lt_def.1 (Finset.mem_filter.1 hj).2⟩
  rw [← (Fin.ext rfl : j'.castSucc = j)]
  exact Nat.succ_le_of_lt ((initRGS π).apply_lt_numBlocks j')
private def snocRGS {n : ℕ} (π : RestrictedGrowthSeq n) (v : Fin (π.numBlocks + 1)) :
    RestrictedGrowthSeq (n + 1) where
  toFun := Fin.snoc π v.1
  isRestrictedGrowth' i := Fin.lastCases (by
      simp only [Fin.snoc_last]; have hv : v.1 ≤ π.numBlocks := Nat.lt_succ_iff.1 v.isLt
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have := π.numBlocks_zero; omega
      · have hpos : 0 < π.numBlocks := π.numBlocks_pos_iff.2 hn
        obtain ⟨j', _, hj'⟩ := Finset.mem_image.1 (show π.numBlocks - 1 ∈ Finset.univ.image π by
          rw [π.image_eq_range_numBlocks]; exact Finset.mem_range.2 (by omega))
        have hmem : j'.castSucc ∈ Finset.univ.filter fun j : Fin (n + 1) ↦ j < Fin.last n :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.castSucc_lt_last j'⟩
        have hsup := Finset.le_sup (f := fun j : Fin (n + 1) ↦ Fin.snoc π v.1 j + 1) hmem
        simp only [Fin.snoc_castSucc, hj'] at hsup; omega)
    (fun i' ↦ by
      simp only [Fin.snoc_castSucc]
      refine (π.isRestrictedGrowth i').trans (Finset.sup_le fun j' hj' ↦ ?_)
      have hmem : j'.castSucc ∈ Finset.univ.filter fun j : Fin (n + 1) ↦ j < i'.castSucc :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _,
          Fin.castSucc_lt_castSucc_iff.2 (Finset.mem_filter.1 hj').2⟩
      have hsup := Finset.le_sup (f := fun j : Fin (n + 1) ↦ Fin.snoc π v.1 j + 1) hmem
      rwa [Fin.snoc_castSucc] at hsup) i
@[simp] private lemma snocRGS_castSucc {n : ℕ} (π : RestrictedGrowthSeq n)
    (v : Fin (π.numBlocks + 1)) (i : Fin n) : snocRGS π v i.castSucc = π i :=
  Fin.snoc_castSucc (α := fun _ ↦ ℕ) v.1 π i
@[simp] private lemma snocRGS_last {n : ℕ} (π : RestrictedGrowthSeq n)
    (v : Fin (π.numBlocks + 1)) : snocRGS π v (Fin.last n) = v.1 :=
  Fin.snoc_last (α := fun _ ↦ ℕ) v.1 π
private def rgsSuccEquiv (n : ℕ) :
    (Σ π : RestrictedGrowthSeq n, Fin (π.numBlocks + 1)) ≃ RestrictedGrowthSeq (n + 1) where
  toFun p := snocRGS p.1 p.2
  invFun τ := ⟨initRGS τ, ⟨τ (Fin.last n), apply_last_lt_initRGS_numBlocks_succ τ⟩⟩
  left_inv := fun ⟨π, v⟩ ↦ by
    have hπ : initRGS (snocRGS π v) = π := DFunLike.ext _ _ fun i ↦ by simp
    exact Sigma.ext hπ ((Fin.heq_ext_iff (by dsimp; rw [hπ])).2 (by simp))
  right_inv τ := DFunLike.ext _ _ fun i ↦ by refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp
private lemma numBlocks_snocRGS {n : ℕ} (π : RestrictedGrowthSeq n) (v : Fin (π.numBlocks + 1)) :
    (snocRGS π v).numBlocks = if v.1 < π.numBlocks then π.numBlocks else π.numBlocks + 1 := by
  have himg : Finset.univ.image (snocRGS π v) = insert v.1 (Finset.range π.numBlocks) := by
    rw [← π.image_eq_range_numBlocks]; ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun ⟨i, hi⟩ ↦ Fin.lastCases (fun h ↦ Or.inl (by simpa using h.symm))
      (fun i' h ↦ Or.inr ⟨i', by simpa using h⟩) i hi, fun h ↦ h.elim
        (fun hc ↦ ⟨Fin.last n, by simp [hc]⟩) fun ⟨i', hi'⟩ ↦ ⟨i'.castSucc, by simp [hi']⟩⟩
  rw [(snocRGS π v).numBlocks_def, himg]; split_ifs with hlt
  · rw [Finset.insert_eq_of_mem (Finset.mem_range.2 hlt), Finset.card_range]
  · rw [show v.1 = π.numBlocks by have := v.isLt; omega,
      Finset.card_insert_of_notMem (by simp), Finset.card_range]
private lemma numFixedPoints_snocRGS {n : ℕ} (π : RestrictedGrowthSeq n)
    (v : Fin (π.numBlocks + 1)) : numFixedPoints (snocRGS π v) =
      numFixedPoints π + if π = identityRGS n ∧ v.1 = n then 1 else 0 := by
  rw [numFixedPoints_def, numFixedPoints_def, fixedPoints_def, fixedPoints_def,
    Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [snocRGS_castSucc, Fin.val_castSucc, snocRGS_last, Fin.val_last]; congr 1
  refine if_congr ?_ rfl rfl
  rw [← numBlocks_eq_iff_eq_identityRGS]; have := v.isLt; have := π.numBlocks_le; omega
private noncomputable def fixedPointBlockPoly (n : ℕ) (y : ℝ) : ℝ :=
  ∑ π : RestrictedGrowthSeq n, (numFixedPoints π : ℝ) * y ^ π.numBlocks
private noncomputable def fixedPointBlockDerivPoly (n : ℕ) (y : ℝ) : ℝ :=
  ∑ π : RestrictedGrowthSeq n, (numFixedPoints π : ℝ) * (π.numBlocks : ℝ) * y ^ π.numBlocks
private lemma fixedPointBlockPoly_zero (y : ℝ) : fixedPointBlockPoly 0 y = 0 := by
  simp [fixedPointBlockPoly]
private lemma fixedPointBlockDerivPoly_zero (y : ℝ) : fixedPointBlockDerivPoly 0 y = 0 := by
  simp [fixedPointBlockDerivPoly]
private lemma fixedPointBlockPoly_succ (n : ℕ) (y : ℝ) : fixedPointBlockPoly (n + 1) y =
    y * fixedPointBlockPoly n y + fixedPointBlockDerivPoly n y + y ^ (n + 1) := by
  rw [fixedPointBlockPoly, ← Fintype.sum_equiv (rgsSuccEquiv n)
    (fun p ↦ (numFixedPoints (snocRGS p.1 p.2) : ℝ) * y ^ (snocRGS p.1 p.2).numBlocks)
    (fun τ ↦ (numFixedPoints τ : ℝ) * y ^ τ.numBlocks) fun _ ↦ rfl, Fintype.sum_sigma]
  simp_rw [numFixedPoints_snocRGS, Nat.cast_add, add_mul, Finset.sum_add_distrib]; congr 1
  · rw [fixedPointBlockPoly, fixedPointBlockDerivPoly, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [← Finset.mul_sum, Fin.sum_univ_castSucc]
    simp_rw [fun w : Fin π.numBlocks ↦ show y ^ (snocRGS π w.castSucc).numBlocks = y ^ π.numBlocks
      by rw [numBlocks_snocRGS]; simp [w.isLt], Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul,
      show y ^ (snocRGS π (Fin.last π.numBlocks)).numBlocks = y ^ (π.numBlocks + 1) by
        rw [numBlocks_snocRGS]; simp, pow_succ]; ring
  · rw [Finset.sum_eq_single (identityRGS n)
      (fun π _ hπ ↦ Finset.sum_eq_zero fun v _ ↦ by simp [hπ])
      (fun ha ↦ absurd (Finset.mem_univ _) ha)]
    have hid : (identityRGS n).numBlocks = n := numBlocks_identityRGS n
    let vlast : Fin ((identityRGS n).numBlocks + 1) := Fin.last (identityRGS n).numBlocks
    rw [Finset.sum_eq_single vlast
      (fun v _ hv ↦ by simp [show v.1 ≠ n from fun hvn ↦ hv (Fin.ext (by simp [vlast, hid, hvn]))])
      (fun ha ↦ absurd (Finset.mem_univ _) ha)]
    simp only [vlast, Fin.val_last, hid, and_self, ↓reduceIte, Nat.cast_one, one_mul]
    rw [numBlocks_snocRGS]; simp [hid]
private lemma hasDerivAt_exp_sub_pow (x : ℝ) (k : ℕ) (u : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (x - u) ^ k) (-(k : ℝ) * Real.exp (x - u) ^ k) u := by
  induction k with
  | zero => simp [hasDerivAt_const]
  | succ k ih =>
    simp_rw [pow_succ]; exact (ih.mul (by simpa using
      ((hasDerivAt_id u).const_sub x).exp)).congr_deriv (by rw [Nat.cast_add, Nat.cast_one]; ring)
private lemma abs_fixedPointBlockPoly_le (n : ℕ) {y Y : ℝ} (hy0 : 0 ≤ y) (hyY : y ≤ Y)
    (hY1 : 1 ≤ Y) : |fixedPointBlockPoly n y| ≤ (n.bell : ℝ) * (2 * Y) ^ n := by
  rw [fixedPointBlockPoly, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  refine (Finset.sum_le_sum (g := fun _ ↦ (2 * Y) ^ n) fun π _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, RestrictedGrowthSeq.card_eq_bell, nsmul_eq_mul])
  have h1 : (numFixedPoints π : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (numFixedPoints_le π).trans Nat.lt_two_pow_self.le
  rw [mul_pow]; exact mul_le_mul h1
    ((pow_le_pow_left₀ hy0 hyY _).trans (pow_le_pow_right₀ hY1 π.numBlocks_le))
    (pow_nonneg hy0 _) (by positivity)
private lemma abs_fixedPointBlockDerivPoly_le (n : ℕ) {y Y : ℝ} (hy0 : 0 ≤ y) (hyY : y ≤ Y)
    (hY1 : 1 ≤ Y) : |fixedPointBlockDerivPoly n y| ≤ (n.bell : ℝ) * (4 * Y) ^ n := by
  rw [fixedPointBlockDerivPoly, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  refine (Finset.sum_le_sum (g := fun _ ↦ (4 * Y) ^ n) fun π _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, RestrictedGrowthSeq.card_eq_bell, nsmul_eq_mul])
  have h1 : (numFixedPoints π : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (numFixedPoints_le π).trans Nat.lt_two_pow_self.le
  have h2 : (π.numBlocks : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast π.numBlocks_le.trans Nat.lt_two_pow_self.le
  have h3 : y ^ π.numBlocks ≤ Y ^ n :=
    (pow_le_pow_left₀ hy0 hyY _).trans (pow_le_pow_right₀ hY1 π.numBlocks_le)
  exact (mul_le_mul (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)) h3
    (pow_nonneg hy0 _) (by positivity)).trans_eq
    (by rw [← mul_pow, ← mul_pow]; congr 1; ring)
private noncomputable def charFixedPointSeries (x u : ℝ) : ℝ :=
  ∑' n : ℕ, fixedPointBlockPoly n (Real.exp (x - u)) * (u ^ n / (n ! : ℝ))
private lemma hasDerivAt_charFixedPointSeries (x u₀ : ℝ) :
    HasDerivAt (charFixedPointSeries x) (Real.exp (x - u₀) * charFixedPointSeries x u₀ +
      Real.exp (x - u₀) * Real.exp (u₀ * Real.exp (x - u₀))) u₀ := by
  let U : ℝ := |u₀| + 1; let Y : ℝ := Real.exp (|x| + U)
  have hU1 : 1 ≤ U := by dsimp [U]; linarith [abs_nonneg u₀]
  have hY1 : 1 ≤ Y := Real.one_le_exp (by positivity)
  let g : ℕ → ℝ → ℝ := fun n u ↦
    fixedPointBlockPoly (n + 1) (Real.exp (x - u)) * (u ^ (n + 1) / ((n + 1)! : ℝ))
  let g' : ℕ → ℝ → ℝ := fun n u ↦
    fixedPointBlockPoly (n + 1) (Real.exp (x - u)) * (u ^ n / (n ! : ℝ)) -
      fixedPointBlockDerivPoly (n + 1) (Real.exp (x - u)) * (u ^ (n + 1) / ((n + 1)! : ℝ))
  let bnd : ℕ → ℝ := fun n ↦ ((n + 1).bell : ℝ) * (4 * Y * U) ^ (n + 1) / ((n + 1)! : ℝ) +
    ((n + 1).bell : ℝ) * (4 * Y * U) ^ (n + 1) / ((n + 1)! : ℝ)
  have hb1 := (summable_nat_add_iff 1).2 (summable_bell_mul_pow_div_factorial (4 * Y * U))
  have hbnd : Summable bnd := hb1.add hb1
  have hg : ∀ n : ℕ, ∀ u ∈ Ioo (u₀ - 1) (u₀ + 1), HasDerivAt (g n) (g' n u) u := fun n u _ ↦ by
    have hP : HasDerivAt (fun t ↦ fixedPointBlockPoly (n + 1) (Real.exp (x - t)))
        (-fixedPointBlockDerivPoly (n + 1) (Real.exp (x - u))) u := by
      unfold fixedPointBlockPoly fixedPointBlockDerivPoly
      refine (HasDerivAt.fun_sum fun π _ ↦
        (hasDerivAt_exp_sub_pow x π.numBlocks u).const_mul _).congr_deriv ?_
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    exact (hP.mul (hasDerivAt_pow_div_factorial n u)).congr_deriv (by dsimp [g']; ring)
  have hg' : ∀ n : ℕ, ∀ u ∈ Ioo (u₀ - 1) (u₀ + 1), ‖g' n u‖ ≤ bnd n := fun n u hu ↦ by
    have huU : |u| ≤ U := abs_le.2 ⟨by dsimp [U]; linarith [hu.1, neg_le_abs u₀],
      by dsimp [U]; linarith [hu.2, le_abs_self u₀]⟩
    have hyY : Real.exp (x - u) ≤ Y := Real.exp_le_exp.2 (by linarith [le_abs_self x, neg_le_abs u])
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_nonneg (a := (n ! : ℝ)) (by positivity)]
      have hfac : |u| ^ n / (n ! : ℝ) ≤ (2 : ℝ) ^ (n + 1) * U ^ (n + 1) / ((n + 1)! : ℝ) := by
        have hn2 : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast Nat.lt_two_pow_self.le
        have hu_pow : |u| ^ n ≤ U ^ (n + 1) :=
          (pow_le_pow_left₀ (abs_nonneg u) huU n).trans (pow_le_pow_right₀ hU1 (Nat.le_succ n))
        rw [div_le_div_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos n))
          (Nat.cast_pos.2 (Nat.factorial_pos (n + 1))), Nat.factorial_succ, Nat.cast_mul]
        exact (by ring : |u| ^ n * (((n + 1 : ℕ) : ℝ) * (n ! : ℝ)) =
          (((n + 1 : ℕ) : ℝ) * |u| ^ n) * (n ! : ℝ)).trans_le (by gcongr)
      exact (mul_le_mul (abs_fixedPointBlockPoly_le (n + 1) (Real.exp_nonneg _) hyY hY1) hfac
        (by positivity) (by positivity)).trans_eq
        (by rw [show (4 : ℝ) * Y * U = (2 * Y) * (2 * U) by ring]; simp only [mul_pow]; ring)
    · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_nonneg (a := ((n + 1)! : ℝ)) (by positivity)]
      exact (mul_le_mul (abs_fixedPointBlockDerivPoly_le (n + 1) (Real.exp_nonneg _) hyY hY1)
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg u) huU (n + 1)) (by positivity))
        (by positivity) (by positivity)).trans_eq (by simp only [mul_pow]; ring)
  have hsum_full : ∀ u : ℝ, Summable fun n : ℕ ↦
      fixedPointBlockPoly n (Real.exp (x - u)) * (u ^ n / (n ! : ℝ)) := fun u ↦
    summable_of_bell_bound (C := 2 * max 1 (Real.exp (x - u))) u fun n ↦
      abs_fixedPointBlockPoly_le n (Real.exp_nonneg _) (le_max_right _ _) (le_max_left _ _)
  have htsum := hasDerivAt_tsum_Ioo hbnd hg hg' ((summable_nat_add_iff 1).2 (hsum_full u₀))
  have hfun : (fun u : ℝ ↦ ∑' n : ℕ, g n u) = charFixedPointSeries x := by
    ext u; rw [charFixedPointSeries, (hsum_full u).tsum_eq_zero_add]
    simp [g, fixedPointBlockPoly_zero]
  let y₀ : ℝ := Real.exp (x - u₀)
  have hsum_g' := Summable.of_norm_bounded hbnd fun n ↦ hg' n u₀ ⟨by linarith, by linarith⟩
  have hsum_Q : Summable fun n : ℕ ↦ fixedPointBlockDerivPoly n y₀ * (u₀ ^ n / (n ! : ℝ)) :=
    summable_of_bell_bound (C := 4 * max 1 y₀) u₀ fun n ↦
      abs_fixedPointBlockDerivPoly_le n (Real.exp_nonneg _) (le_max_right _ _) (le_max_left _ _)
  have hsum_Q1 := (summable_nat_add_iff 1).2 hsum_Q
  have hsum_P1 : Summable fun n : ℕ ↦ fixedPointBlockPoly (n + 1) y₀ * (u₀ ^ n / (n ! : ℝ)) :=
    (hsum_g'.add hsum_Q1).congr fun n ↦ by dsimp [g', y₀]; ring
  have hexp_sum : HasSum (fun n : ℕ ↦ (u₀ * y₀) ^ n / (n ! : ℝ)) (Real.exp (u₀ * y₀)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (u₀ * y₀)
  have hval : (∑' n : ℕ, g' n u₀) = y₀ * charFixedPointSeries x u₀ + y₀ * Real.exp (u₀ * y₀) := by
    dsimp only [g']; rw [hsum_P1.tsum_sub hsum_Q1,
      show (∑' n : ℕ, fixedPointBlockDerivPoly (n + 1) y₀ * (u₀ ^ (n + 1) / ((n + 1)! : ℝ))) =
        ∑' n : ℕ, fixedPointBlockDerivPoly n y₀ * (u₀ ^ n / (n ! : ℝ)) by
        rw [hsum_Q.tsum_eq_zero_add, fixedPointBlockDerivPoly_zero, zero_mul, zero_add],
      ← hsum_P1.tsum_sub hsum_Q]
    have hrec : (∑' n : ℕ, (fixedPointBlockPoly (n + 1) y₀ * (u₀ ^ n / (n ! : ℝ)) -
        fixedPointBlockDerivPoly n y₀ * (u₀ ^ n / (n ! : ℝ)))) = ∑' n : ℕ,
        (y₀ * (fixedPointBlockPoly n y₀ * (u₀ ^ n / (n ! : ℝ))) +
          y₀ * ((u₀ * y₀) ^ n / (n ! : ℝ))) :=
      tsum_congr fun n ↦ by rw [fixedPointBlockPoly_succ, mul_pow, pow_succ]; ring
    rw [hrec, ((hsum_full u₀).mul_left y₀).tsum_add (hexp_sum.summable.mul_left y₀),
      tsum_mul_left, tsum_mul_left, hexp_sum.tsum_eq]; rfl
  rwa [hfun, hval] at htsum

/-- Integral representation $T(x) = \int_0^x e^{(x - t) e^t + e^t + t - 1}\,\mathrm{d}t$. -/
theorem egfTotalFixedPoints_eq_integral (x : ℝ) : egfTotalFixedPoints x =
    ∫ t in (0 : ℝ)..x, Real.exp ((x - t) * Real.exp t + Real.exp t + t - 1) := by
  let F : ℝ → ℝ := fun u ↦ Real.exp (Real.exp (x - u)) * charFixedPointSeries x u
  let F' : ℝ → ℝ := fun u ↦ Real.exp (u * Real.exp (x - u) + Real.exp (x - u) + (x - u))
  have hderiv : ∀ u : ℝ, HasDerivAt F (F' u) u := fun u ↦
    ((by simpa using ((hasDerivAt_id u).const_sub x).exp :
      HasDerivAt (fun t ↦ Real.exp (x - t)) (-Real.exp (x - u)) u).exp.mul
      (hasDerivAt_charFixedPointSeries x u)).congr_deriv
      (by dsimp [F']; rw [Real.exp_add, Real.exp_add]; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
    ((by fun_prop : Continuous F').intervalIntegrable 0 x)
  have hF0 : F 0 = 0 := by
    simp only [F, charFixedPointSeries]
    rw [tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]; simp [fixedPointBlockPoly_zero]
  have hFx : F x = Real.exp 1 * egfTotalFixedPoints x := by
    simp only [F, sub_self, Real.exp_zero, egfTotalFixedPoints_eq_tsum, charFixedPointSeries,
      fixedPointBlockPoly, one_pow, mul_one]
    congr 1; exact tsum_congr fun n ↦ by rw [sum_numFixedPoints_eq_bell_mul_expectedFixedPoints]
  rw [hFx, hF0, sub_zero] at hftc
  have hmul : egfTotalFixedPoints x = ∫ u in (0 : ℝ)..x, Real.exp (-1) * F' u := by
    rw [intervalIntegral.integral_const_mul, hftc, ← mul_assoc, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, one_mul]
  rw [hmul, intervalIntegral.integral_congr fun u _ ↦ show Real.exp (-1) * F' u =
    Real.exp ((x - (x - u)) * Real.exp (x - u) + Real.exp (x - u) + (x - u) - 1) by
      dsimp [F']; rw [← Real.exp_add]; congr 1; ring, intervalIntegral.integral_comp_sub_left
    (f := fun t ↦ Real.exp ((x - t) * Real.exp t + Real.exp t + t - 1)) x]; simp

/-! ### Higher-Derivative Recurrence Coefficients $a_{m,i}$ and Formula for $T^{(m)}(x)$ -/

/-- Natural-number coefficients $a_{m,i}$ appearing in the expansion of $T^{(m)}(x)$. -/
def derivCoeff : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | m + 1, i + 1 =>
    if i = m then 1 + derivCoeff m m else derivCoeff m i + (i + 1) * derivCoeff m (i + 1)

/-- For `m = 0`, `derivCoeff 0 i = 0`. -/
@[simp] theorem derivCoeff_zero_left (i : ℕ) : derivCoeff 0 i = 0 := by rfl
/-- For `i = 0`, `derivCoeff m 0 = 0`. -/
@[simp] theorem derivCoeff_zero_right (m : ℕ) : derivCoeff m 0 = 0 := by cases m <;> rfl
/-- Base value $a_{1,1} = 1$. -/
theorem derivCoeff_one_one : derivCoeff 1 1 = 1 := by rfl

/-- `derivCoeff m i` vanishes above the diagonal (`m < i`). -/
theorem derivCoeff_eq_zero_of_lt {m i : ℕ} (h : m < i) : derivCoeff m i = 0 := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    cases i with
    | zero => omega
    | succ i =>
      have him : m < i := by omega
      simp [derivCoeff, show i ≠ m by omega, ih him, ih (Nat.lt_succ_of_lt him)]

/-- Diagonal recurrence $a_{m+1,m+1} = 1 + a_{m,m}$. -/
@[simp] theorem derivCoeff_self_succ (m : ℕ) :
    derivCoeff (m + 1) (m + 1) = 1 + derivCoeff m m := by simp [derivCoeff]
/-- Diagonal recurrence $a_{m,m} = 1 + a_{m-1,m-1}$ for `2 ≤ m`. -/
theorem derivCoeff_self_sub_one {m : ℕ} (hm : 2 ≤ m) :
    derivCoeff m m = 1 + derivCoeff (m - 1) (m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩; simp
/-- Subdiagonal recurrence $a_{m,i} = a_{m-1,i-1} + i a_{m-1,i}$ for `1 ≤ i ≤ m - 1`. -/
theorem derivCoeff_recurrence {m i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m - 1) :
    derivCoeff m i = derivCoeff (m - 1) (i - 1) + i * derivCoeff (m - 1) i := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  simp [derivCoeff, show i' ≠ m' by omega]

private lemma derivCoeff_succ_eq (m : ℕ) {i : ℕ} (hi : 1 ≤ i) : derivCoeff (m + 1) i =
    derivCoeff m (i - 1) + i * derivCoeff m i + if i = m + 1 then 1 else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  by_cases hkm : k = m
  · subst hkm; simp [derivCoeff, derivCoeff_eq_zero_of_lt (Nat.lt_succ_self k)]; omega
  · simp [derivCoeff, hkm]
private lemma hasDerivAt_integral_exp_term (m : ℕ) (x : ℝ) : HasDerivAt
    (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y,
      Real.exp ((y - t) * Real.exp t + Real.exp t + ((m + 1 : ℕ) : ℝ) * t - 1))
    (Real.exp (Real.exp x + ((m + 1 : ℕ) : ℝ) * x - 1) + ∫ t in (0 : ℝ)..x,
      Real.exp ((x - t) * Real.exp t + Real.exp t + ((m + 2 : ℕ) : ℝ) * t - 1)) x := by
  set A : ℝ := min 0 (x - 1); set B : ℝ := max 0 (x + 1)
  let F : ℝ → ℝ → ℝ := fun t y ↦
    Real.exp ((y - t) * Real.exp t + Real.exp t + ((m + 1 : ℕ) : ℝ) * t - 1)
  let Ft : ℝ → ℝ → ℝ := fun t y ↦
    Real.exp ((y - t) * Real.exp t + Real.exp t + ((m + 2 : ℕ) : ℝ) * t - 1)
  have hF : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc (x - 1) (x + 1)) :=
    (by unfold Function.uncurry F; fun_prop : Continuous (Function.uncurry F)).continuousOn
  have hFt : ContinuousOn (Function.uncurry Ft) (Icc A B ×ˢ Icc (x - 1) (x + 1)) :=
    (by unfold Function.uncurry Ft; fun_prop : Continuous (Function.uncurry Ft)).continuousOn
  have hderiv : ∀ t ∈ Icc A B, ∀ y ∈ Icc (x - 1) (x + 1),
      HasDerivAt (fun τ ↦ F t τ) (Ft t y) y := fun t _ y _ ↦
    (by simpa using ((((hasDerivAt_id y).sub_const t).mul_const (Real.exp t)).add_const
      (Real.exp t)).add_const (((m + 1 : ℕ) : ℝ) * t) |>.sub_const 1 :
      HasDerivAt (fun τ : ℝ ↦ (τ - t) * Real.exp t + Real.exp t + ((m + 1 : ℕ) : ℝ) * t - 1)
        (Real.exp t) y).exp.congr_deriv
          (by dsimp [Ft]; rw [← Real.exp_add]; congr 1; push_cast; ring)
  exact (intervalIntegral.hasDerivAt_integral_upper_of_continuousOn one_pos hF hFt hderiv
    ⟨min_le_left _ _, le_max_left _ _⟩
    (Icc_mem_nhds (lt_of_le_of_lt (min_le_right 0 (x - 1)) (by linarith))
      (lt_of_lt_of_le (by linarith) (le_max_right 0 (x + 1))))
    (hasDerivAt_id x)).congr_deriv (by dsimp [F, Ft]; simp)
private lemma hasDerivAt_exp_exp_add_mul (i : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (Real.exp y + (i : ℝ) * y - 1))
      (Real.exp (Real.exp x + ((i + 1 : ℕ) : ℝ) * x - 1) +
        (i : ℝ) * Real.exp (Real.exp x + (i : ℝ) * x - 1)) x := by
  have hmul : HasDerivAt (fun y : ℝ ↦ (i : ℝ) * y) (i : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (i : ℝ)
  refine (((Real.hasDerivAt_exp x).fun_add hmul).sub_const 1).exp.congr_deriv ?_
  have hexp : Real.exp (Real.exp x + (i : ℝ) * x - 1) * Real.exp x =
      Real.exp (Real.exp x + ((i + 1 : ℕ) : ℝ) * x - 1) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  linear_combination hexp

/-- Inductive higher-derivative formula
$T^{(m)}(x) = \sum_{i=1}^m a_{m,i} e^{e^x + i x - 1} +
\int_0^x e^{(x - t) e^t + e^t + (m + 1) t - 1}\,\mathrm{d}t$ for `1 ≤ m`. -/
theorem iteratedDeriv_egfTotalFixedPoints_eq_sum_add_integral {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    iteratedDeriv m egfTotalFixedPoints x =
      (∑ i ∈ Finset.Icc 1 m, (derivCoeff m i : ℝ) * Real.exp (Real.exp x + (i : ℝ) * x - 1)) +
        ∫ t in (0 : ℝ)..x,
          Real.exp ((x - t) * Real.exp t + Real.exp t + ((m + 1 : ℕ) : ℝ) * t - 1) := by
  induction m, hm using Nat.le_induction generalizing x with
  | base =>
    rw [iteratedDeriv_one, show egfTotalFixedPoints = fun y ↦ ∫ t in (0 : ℝ)..y,
      Real.exp ((y - t) * Real.exp t + Real.exp t + ((0 + 1 : ℕ) : ℝ) * t - 1) from
      funext fun y ↦ by simpa using egfTotalFixedPoints_eq_integral y,
      (hasDerivAt_integral_exp_term 0 x).deriv]; simp
  | succ m hm ih =>
    rw [iteratedDeriv_succ, funext ih]
    have hd_sum := HasDerivAt.fun_sum (u := Finset.Icc 1 m) fun i _ ↦
      (hasDerivAt_exp_exp_add_mul i x).const_mul (derivCoeff m i : ℝ)
    rw [(hd_sum.fun_add (hasDerivAt_integral_exp_term m x)).deriv, ← add_assoc]; congr 1
    have hshift1 : (∑ i ∈ Finset.Icc 1 m,
        (derivCoeff m i : ℝ) * Real.exp (Real.exp x + ((i + 1 : ℕ) : ℝ) * x - 1)) =
        ∑ i ∈ Finset.Icc 1 (m + 1),
          (derivCoeff m (i - 1) : ℝ) * Real.exp (Real.exp x + (i : ℝ) * x - 1) := by
      rw [show Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), Nat.sub_self, derivCoeff_zero_right, Nat.cast_zero,
        zero_mul, zero_add]
      exact Finset.sum_bij (fun i _ ↦ i + 1)
        (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega) (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨j - 1, Finset.mem_Icc.2 ⟨by simp only [Finset.mem_Icc] at hj; omega,
          by simp only [Finset.mem_Icc] at hj; omega⟩,
          by simp only [Finset.mem_Icc] at hj; omega⟩) fun _ _ ↦ by simp
    have hshift2 : (∑ i ∈ Finset.Icc 1 m,
        (derivCoeff m i : ℝ) * ((i : ℝ) * Real.exp (Real.exp x + (i : ℝ) * x - 1))) =
        ∑ i ∈ Finset.Icc 1 (m + 1),
          ((i * derivCoeff m i : ℕ) : ℝ) * Real.exp (Real.exp x + (i : ℝ) * x - 1) := by
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), derivCoeff_eq_zero_of_lt (Nat.lt_succ_self m),
        mul_zero, Nat.cast_zero, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
    have hlast : Real.exp (Real.exp x + ((m + 1 : ℕ) : ℝ) * x - 1) = ∑ i ∈ Finset.Icc 1 (m + 1),
        ((if i = m + 1 then 1 else 0 : ℕ) : ℝ) * Real.exp (Real.exp x + (i : ℝ) * x - 1) := by
      rw [Finset.sum_eq_single (m + 1) (fun _ _ hne ↦ by simp [hne])
        (fun ha ↦ absurd (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩) ha)]; simp
    simp_rw [mul_add, Finset.sum_add_distrib, hshift1, hshift2]; conv_lhs => rw [hlast]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [derivCoeff_succ_eq m (Finset.mem_Icc.1 hi).1]; push_cast; ring

/-! ### Generating Function $a_i(x)$ and Partial Fraction Decomposition -/

/-- Formal ordinary generating function $a_i(X) = \sum_{m \ge i} a_{m,i} X^m$ in `PowerSeries ℝ`. -/
noncomputable def derivCoeffOGF (i : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun m ↦ (derivCoeff m i : ℝ)
/-- The `m`-th coefficient of `derivCoeffOGF i` is `(derivCoeff m i : ℝ)`. -/
@[simp] theorem coeff_derivCoeffOGF (i m : ℕ) :
    PowerSeries.coeff m (derivCoeffOGF i) = (derivCoeff m i : ℝ) := PowerSeries.coeff_mk m _

private lemma one_sub_C_mul_X_mul_derivCoeffOGF {i : ℕ} (hi : 1 ≤ i) :
    (1 - PowerSeries.C (i : ℝ) * PowerSeries.X) * derivCoeffOGF i =
      PowerSeries.X * derivCoeffOGF (i - 1) + PowerSeries.X ^ i := by
  ext m; rw [sub_mul, one_mul, mul_assoc, map_sub, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow]
  cases m with
  | zero => simp [PowerSeries.coeff_zero_X_mul, show 0 ≠ i by omega]
  | succ m =>
    rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_X_pow_mul,
      coeff_derivCoeffOGF, coeff_derivCoeffOGF, derivCoeff_succ_eq m hi]
    by_cases him : m + 1 = i
    · subst him; simp; ring
    · simp only [him, Ne.symm him, ↓reduceIte, coeff_derivCoeffOGF]; push_cast; ring
private lemma constantCoeff_one_sub_C_mul_X_ne_zero (r : ℝ) :
    PowerSeries.constantCoeff (1 - PowerSeries.C r * PowerSeries.X) ≠ 0 := by simp

/-- Rational product formula
$a_i(X) = \sum_{j=1}^i X^i \prod_{r=j}^i (1 - r X)^{-1}$ in `PowerSeries ℝ` for `1 ≤ i`. -/
theorem derivCoeffOGF_eq_sum_prod_inv {i : ℕ} (hi : 1 ≤ i) : derivCoeffOGF i =
    ∑ j ∈ Finset.Icc 1 i, PowerSeries.X ^ i *
      ∏ r ∈ Finset.Icc j i, (1 - PowerSeries.C (r : ℝ) * PowerSeries.X)⁻¹ := by
  induction i, hi using Nat.le_induction with
  | base =>
    have h1 := one_sub_C_mul_X_mul_derivCoeffOGF le_rfl
    rw [Nat.sub_self, show derivCoeffOGF 0 = 0 by ext m; simp, mul_zero, zero_add, mul_comm,
      pow_one] at h1
    simp only [Finset.Icc_self, Finset.sum_singleton, Finset.prod_singleton, pow_one, Nat.cast_one]
    rw [PowerSeries.eq_mul_inv_iff_mul_eq (constantCoeff_one_sub_C_mul_X_ne_zero 1)]; simpa using h1
  | succ i hi ih =>
    have hrec := one_sub_C_mul_X_mul_derivCoeffOGF (Nat.le_add_left 1 i)
    rw [Nat.add_sub_cancel, mul_comm] at hrec
    rw [(PowerSeries.eq_mul_inv_iff_mul_eq (constantCoeff_one_sub_C_mul_X_ne_zero _)).2 hrec, ih,
      Finset.mul_sum, add_mul, Finset.sum_mul,
      show Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), add_comm]; congr 1
    · simp
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≤ i := (Finset.mem_Icc.1 hj).2
      rw [show Finset.Icc j (i + 1) = insert (i + 1) (Finset.Icc j i) by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.prod_insert (by simp), pow_succ']; ring

private lemma choose_sub_mul_fact {j k i : ℕ} (hkj : j ≤ k) (hki : k ≤ i) :
    ((i - j).choose (k - j) : ℝ) * ((k - j).factorial : ℝ) * ((i - k).factorial : ℝ) =
      ((i - j).factorial : ℝ) := by
  have hnat := Nat.choose_mul_factorial_mul_factorial (show k - j ≤ i - j by omega)
  rw [show i - j - (k - j) = i - k by omega] at hnat; exact_mod_cast hnat
private lemma prod_sub_erase_Icc {j i k : ℕ} (hkj : j ≤ k) (hki : k ≤ i) :
    (∏ r ∈ (Finset.Icc j i).erase k, ((k : ℝ) - (r : ℝ))) =
      (-1 : ℝ) ^ (i - k) * ((k - j).factorial : ℝ) * ((i - k).factorial : ℝ) := by
  rw [show (Finset.Icc j i).erase k = Finset.Ico j k ∪ Finset.Ioc k i by
    ext r; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico,
      Finset.mem_Ioc]; omega, Finset.prod_union (Finset.disjoint_left.2 fun _ hr1 hr2 ↦ by
      simp only [Finset.mem_Ico, Finset.mem_Ioc] at hr1 hr2; omega)]
  have hleft : ∀ d ≤ k, (∏ r ∈ Finset.Ico (k - d) k, ((k : ℝ) - (r : ℝ))) = (d ! : ℝ) := by
    intro d hd; induction d with
    | zero => simp
    | succ d ih =>
      rw [show Finset.Ico (k - (d + 1)) k = insert (k - (d + 1)) (Finset.Ico (k - d) k) by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
        Finset.prod_insert (by simp; omega), ih (by omega),
        show (k : ℝ) - ((k - (d + 1) : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub (by omega)]; push_cast; ring, Nat.factorial_succ, Nat.cast_mul]
  have hright : ∀ m ≥ k, (∏ r ∈ Finset.Ioc k m, ((k : ℝ) - (r : ℝ))) =
      (-1 : ℝ) ^ (m - k) * ((m - k).factorial : ℝ) := by
    intro m hm; induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [show Finset.Ioc k (m + 1) = insert (m + 1) (Finset.Ioc k m) by
        ext r; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
        Finset.prod_insert (by simp), ih, show m + 1 - k = m - k + 1 by omega,
        pow_succ, Nat.factorial_succ, Nat.cast_mul,
        show (k : ℝ) - ((m + 1 : ℕ) : ℝ) = -(((m - k : ℕ) : ℝ) + 1) by
          rw [Nat.cast_sub hm]; push_cast; ring]; push_cast; ring
  rw [show Finset.Ico j k = Finset.Ico (k - (k - j)) k by congr 1; omega,
    hleft (k - j) (Nat.sub_le k j), hright i hki]; ring
private noncomputable abbrev pfCoeff (j i l : ℕ) : ℝ :=
  (-1 : ℝ) ^ ((l : ℤ) - (i : ℤ)) * ((i - j).choose (l - j) : ℝ) * (l : ℝ) ^ (i - j) /
    ((i - j).factorial : ℝ)
private lemma partial_fraction_poly_eq_one {j i : ℕ} (hj : 1 ≤ j) (hji : j ≤ i) :
    (∑ l ∈ Finset.Icc j i, Polynomial.C (pfCoeff j i l) *
      ∏ r ∈ (Finset.Icc j i).erase l, (1 - Polynomial.C (r : ℝ) * Polynomial.X)) = 1 := by
  set Q : Polynomial ℝ := ∑ l ∈ Finset.Icc j i, Polynomial.C (pfCoeff j i l) *
    ∏ r ∈ (Finset.Icc j i).erase l, (1 - Polynomial.C (r : ℝ) * Polynomial.X)
  let S : Finset ℝ := (Finset.Icc j i).image fun k : ℕ ↦ ((k : ℝ))⁻¹
  have hcardS : #S = i - j + 1 := by
    rw [Finset.card_image_of_injOn fun _ _ _ _ h ↦ Nat.cast_injective (inv_inj.1 h), Nat.card_Icc]
    omega
  have hdeg_Q : Q.natDegree ≤ i - j := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l hl ↦
      (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    refine (Finset.sum_le_sum (g := fun _ ↦ 1) fun r _ ↦ (Polynomial.natDegree_sub_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))).trans ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hl, Nat.card_Icc]; omega
  refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq S (Polynomial.degree_le_natDegree.trans_lt
    (hcardS ▸ WithBot.coe_lt_coe.2 (Nat.lt_succ_of_le ((Polynomial.natDegree_sub_le Q 1).trans
      (by simp [hdeg_Q]))))) fun x hx ↦ ?_
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx; obtain ⟨hkj, hki⟩ := Finset.mem_Icc.1 hk
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  change (Polynomial.evalRingHom ((k : ℝ))⁻¹) Q = Polynomial.eval ((k : ℝ))⁻¹ 1
  rw [Polynomial.eval_one, map_sum (Polynomial.evalRingHom ((k : ℝ))⁻¹),
    Polynomial.coe_evalRingHom, Finset.sum_eq_single k]
  · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    have hpow_prod : (k : ℝ) ^ (i - j) * (∏ r ∈ (Finset.Icc j i).erase k,
        Polynomial.eval ((k : ℝ))⁻¹ (1 - Polynomial.C (r : ℝ) * Polynomial.X)) =
        ∏ r ∈ (Finset.Icc j i).erase k, ((k : ℝ) - (r : ℝ)) := by
      rw [show i - j = #((Finset.Icc j i).erase k) by
        rw [Finset.card_erase_of_mem hk, Nat.card_Icc]; omega,
        ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]; field_simp [hk0]
    have hsign : (-1 : ℝ) ^ ((k : ℤ) - (i : ℤ)) * (-1 : ℝ) ^ (i - k) = 1 := by
      rw [show (k : ℤ) - (i : ℤ) = -((i - k : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
        inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))]
    dsimp [pfCoeff]
    rw [div_mul_eq_mul_div, mul_assoc (_ * _), hpow_prod, prod_sub_erase_Icc hkj hki,
      div_eq_one_iff_eq (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)),
      ← choose_sub_mul_fact hkj hki]
    linear_combination
      (((i - j).choose (k - j) : ℝ) * ((k - j).factorial : ℝ) * ((i - k).factorial : ℝ)) * hsign
  · intro l _ hlk; rw [Polynomial.eval_mul, Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hlk.symm, hk⟩) (by simp [mul_inv_cancel₀ hk0]),
      mul_zero]
  · intro hnot; exact absurd hk hnot

/-- Partial fraction decomposition
$\prod_{r=j}^i (1 - r x)^{-1} = \sum_{\ell=j}^i \frac{(-1)^{\ell - i} \binom{i - j}{\ell - j}
\ell^{i - j}}{(i - j)! (1 - \ell x)}$ for `1 ≤ j ≤ i` and real `x` avoiding the poles `1 / r`. -/
theorem prod_inv_one_sub_mul_eq_sum_partial_fractions {j i : ℕ} (hj : 1 ≤ j) (hji : j ≤ i)
    {x : ℝ} (hx : ∀ r ∈ Finset.Icc j i, 1 - (r : ℝ) * x ≠ 0) :
    (∏ r ∈ Finset.Icc j i, (1 - (r : ℝ) * x)⁻¹) = ∑ l ∈ Finset.Icc j i,
      (-1 : ℝ) ^ ((l : ℤ) - (i : ℤ)) * ((i - j).choose (l - j) : ℝ) * (l : ℝ) ^ (i - j) /
        (((i - j).factorial : ℝ) * (1 - (l : ℝ) * x)) := by
  have heval := congr_arg (Polynomial.evalRingHom x) (partial_fraction_poly_eq_one hj hji)
  rw [map_one, map_sum, Polynomial.coe_evalRingHom] at heval
  rw [Finset.prod_inv_distrib, inv_eq_one_div, div_eq_iff (Finset.prod_ne_zero_iff.2 hx),
    eq_comm, Finset.sum_mul]; refine (Finset.sum_congr rfl fun l hl ↦ ?_).trans heval
  have hl_ne : 1 - (l : ℝ) * x ≠ 0 := hx l hl
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, pfCoeff,
    ← Finset.mul_prod_erase (Finset.Icc j i) (fun r ↦ 1 - (r : ℝ) * x) hl]; field_simp [hl_ne]

private lemma powerSeries_prod_inv {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℝ) :
    (∏ r ∈ s, f r)⁻¹ = ∏ r ∈ s, (f r)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]; symm; rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp), mul_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, PowerSeries.mul_inv_rev, ih, mul_comm]

/-- Partial fraction decomposition in `PowerSeries ℝ` for `1 ≤ j ≤ i`:
$\prod_{r=j}^i (1 - r X)^{-1} = \sum_{\ell=j}^i \frac{(-1)^{\ell - i} \binom{i - j}{\ell - j}
\ell^{i - j}}{(i - j)!} (1 - \ell X)^{-1}$. -/
theorem prod_inv_one_sub_X_eq_sum_partial_fractions {j i : ℕ} (hj : 1 ≤ j) (hji : j ≤ i) :
    (∏ r ∈ Finset.Icc j i, (1 - PowerSeries.C (r : ℝ) * PowerSeries.X)⁻¹) = ∑ l ∈ Finset.Icc j i,
      PowerSeries.C ((-1 : ℝ) ^ ((l : ℤ) - (i : ℤ)) * ((i - j).choose (l - j) : ℝ) *
        (l : ℝ) ^ (i - j) / ((i - j).factorial : ℝ)) *
        (1 - PowerSeries.C (l : ℝ) * PowerSeries.X)⁻¹ := by
  let toPS : Polynomial ℝ →+* PowerSeries ℝ := Polynomial.coeToPowerSeries.ringHom (R := ℝ)
  have hpoly := congr_arg toPS (partial_fraction_poly_eq_one hj hji)
  let P : PowerSeries ℝ := ∏ r ∈ Finset.Icc j i, (1 - PowerSeries.C (r : ℝ) * PowerSeries.X)
  have hP_cc : PowerSeries.constantCoeff P ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun r _ ↦
      constantCoeff_one_sub_C_mul_X_ne_zero (r : ℝ)
  rw [← powerSeries_prod_inv, eq_comm, PowerSeries.eq_inv_iff_mul_eq_one hP_cc, Finset.sum_mul]
  rw [map_one, map_sum] at hpoly; refine (Finset.sum_congr rfl fun l hl ↦ ?_).trans hpoly
  have hmap : toPS (Polynomial.C (pfCoeff j i l) *
      ∏ r ∈ (Finset.Icc j i).erase l, (1 - Polynomial.C (r : ℝ) * Polynomial.X)) =
      PowerSeries.C (pfCoeff j i l) *
        ∏ r ∈ (Finset.Icc j i).erase l, (1 - PowerSeries.C (r : ℝ) * PowerSeries.X) := by
    rw [map_mul, map_prod]; refine congr_arg₂ _ (Polynomial.coe_C _) (Finset.prod_congr rfl ?_)
    intro r _; rw [map_sub, map_one, map_mul]
    exact congr_arg₂ _ rfl (congr_arg₂ _ (Polynomial.coe_C _) Polynomial.coe_X)
  change PowerSeries.C (pfCoeff j i l) * (1 - PowerSeries.C (l : ℝ) * PowerSeries.X)⁻¹ * P = _
  dsimp only [P]
  rw [hmap, ← Finset.mul_prod_erase (Finset.Icc j i)
    (fun r ↦ 1 - PowerSeries.C (r : ℝ) * PowerSeries.X) hl, mul_assoc (PowerSeries.C _)]; congr 1
  rw [← mul_assoc, PowerSeries.inv_mul_cancel _ (constantCoeff_one_sub_C_mul_X_ne_zero _), one_mul]

/-- Partial fraction expansion of `derivCoeffOGF i` in `PowerSeries ℝ` for `1 ≤ i`. -/
theorem derivCoeffOGF_eq_sum_partial_fractions {i : ℕ} (hi : 1 ≤ i) :
    derivCoeffOGF i = ∑ j ∈ Finset.Icc 1 i, ∑ l ∈ Finset.Icc j i,
      PowerSeries.C ((-1 : ℝ) ^ ((l : ℤ) - (i : ℤ)) * ((i - j).choose (l - j) : ℝ) *
        (l : ℝ) ^ (i - j) / ((i - j).factorial : ℝ)) *
        (PowerSeries.X ^ i * (1 - PowerSeries.C (l : ℝ) * PowerSeries.X)⁻¹) := by
  rw [derivCoeffOGF_eq_sum_prod_inv hi]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hj1, hji⟩ := Finset.mem_Icc.1 hj
  rw [prod_inv_one_sub_X_eq_sum_partial_fractions hj1 hji, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma coeff_inv_one_sub_C_mul_X (c : ℝ) (k : ℕ) :
    PowerSeries.coeff k (1 - PowerSeries.C c * PowerSeries.X)⁻¹ = c ^ k := by
  have hgeom : PowerSeries.mk (fun n ↦ c ^ n) = (1 - PowerSeries.C c * PowerSeries.X)⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one (constantCoeff_one_sub_C_mul_X_ne_zero c)]; ext n
    rw [mul_sub, mul_one, mul_comm (PowerSeries.mk _), mul_assoc, map_sub, PowerSeries.coeff_C_mul]
    cases n with
    | zero => simp [PowerSeries.coeff_zero_X_mul]
    | succ n => rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul]; simp [pow_succ']
  rw [← hgeom, PowerSeries.coeff_mk]

/-! ### Closed Form of $a_{m,i}$, $T^{(m)}(x)$, and Expected Fixed Points $E(\mathcal{F}_n)$ -/

/-- Closed form of $a_{m,i}$ with binomial coefficients for `1 ≤ i ≤ m`. -/
theorem derivCoeff_eq_sum_choose {m i : ℕ} (hi : 1 ≤ i) (him : i ≤ m) :
    (derivCoeff m i : ℝ) = ∑ j ∈ Finset.Icc 1 i, ∑ l ∈ Finset.Icc j i,
      (-1 : ℝ) ^ ((l : ℤ) - (i : ℤ)) * ((i - j).choose (l - j) : ℝ) * (l : ℝ) ^ (m - j) /
        ((i - j).factorial : ℝ) := by
  rw [← coeff_derivCoeffOGF, derivCoeffOGF_eq_sum_partial_fractions hi, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [map_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hji : j ≤ i := (Finset.mem_Icc.1 hj).2
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    ite_eq_left_iff.2 fun h ↦ absurd him h, coeff_inv_one_sub_C_mul_X, div_mul_eq_mul_div,
    mul_assoc (_ * _), ← pow_add, show i - j + (m - i) = m - j by omega]

/-- Closed form of $a_{m,i}$ in factorial form for `1 ≤ i ≤ m`:
$a_{m,i} = \sum_{j=1}^i \sum_{\ell=j}^i
\frac{(-1)^{\ell - i} \ell^{m - j}}{(\ell - j)!(i - \ell)!}$. -/
theorem derivCoeff_eq_sum_div_factorial {m i : ℕ} (hi : 1 ≤ i) (him : i ≤ m) :
    (derivCoeff m i : ℝ) = ∑ j ∈ Finset.Icc 1 i, ∑ l ∈ Finset.Icc j i,
      (-1 : ℝ) ^ ((l : ℤ) - (i : ℤ)) * (l : ℝ) ^ (m - j) /
        (((l - j).factorial : ℝ) * ((i - l).factorial : ℝ)) := by
  rw [derivCoeff_eq_sum_choose hi him]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l hl ↦ ?_
  obtain ⟨hlj, hli⟩ := Finset.mem_Icc.1 hl
  rw [div_eq_div_iff (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
    (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))), ← choose_sub_mul_fact hlj hli]; ring

/-- Closed higher-derivative formula for $T^{(m)}(x)$ (`1 ≤ m`). -/
theorem iteratedDeriv_egfTotalFixedPoints_eq_closed_sum_add_integral {m : ℕ} (hm : 1 ≤ m)
    (x : ℝ) : iteratedDeriv m egfTotalFixedPoints x =
      (∑ i ∈ Finset.Icc 1 m, (∑ j ∈ Finset.Icc 1 i, ∑ l ∈ Finset.Icc j i,
        (-1 : ℝ) ^ ((l : ℤ) - (i : ℤ)) * ((i - j).choose (l - j) : ℝ) * (l : ℝ) ^ (m - j) /
          ((i - j).factorial : ℝ)) * Real.exp (Real.exp x + (i : ℝ) * x - 1)) +
        ∫ t in (0 : ℝ)..x,
          Real.exp ((x - t) * Real.exp t + Real.exp t + ((m + 1 : ℕ) : ℝ) * t - 1) := by
  rw [iteratedDeriv_egfTotalFixedPoints_eq_sum_add_integral hm x]; congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨hi1, him⟩ := Finset.mem_Icc.1 hi; rw [derivCoeff_eq_sum_choose hi1 him]

/-- Derivative formula $E(\mathcal{F}_n) = \frac{1}{B_n} T^{(n)}(0)$ for all `n : ℕ`. -/
theorem expectedFixedPoints_eq_div_bell_mul_iteratedDeriv (n : ℕ) :
    expectedFixedPoints n = (1 / (n.bell : ℝ)) * iteratedDeriv n egfTotalFixedPoints 0 := by
  rw [iteratedDeriv_egfTotalFixedPoints_zero, one_div,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (bell_pos n).ne')]

/-- Alternating triple-sum formula
$E(\mathcal{F}_n) = \frac{1}{B_n} \sum_{i=1}^n \sum_{j=1}^i \sum_{\ell=j}^i
\frac{(-1)^{\ell - i} \ell^{n - j}}{(\ell - j)!(i - \ell)!}$ for all `n : ℕ`. -/
theorem expectedFixedPoints_eq_alternating_sum (n : ℕ) :
    expectedFixedPoints n = (1 / (n.bell : ℝ)) * ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 i,
      ∑ l ∈ Finset.Icc j i, (-1 : ℝ) ^ ((l : ℤ) - (i : ℤ)) * (l : ℝ) ^ (n - j) /
        (((l - j).factorial : ℝ) * ((i - l).factorial : ℝ)) := by
  rw [expectedFixedPoints_eq_div_bell_mul_iteratedDeriv]; congr 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [iteratedDeriv_egfTotalFixedPoints_zero, expectedFixedPoints_eq_sum_rgs]; simp
  · rw [iteratedDeriv_egfTotalFixedPoints_eq_sum_add_integral hn 0, intervalIntegral.integral_same,
      add_zero]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hi1, hin⟩ := Finset.mem_Icc.1 hi
    rw [derivCoeff_eq_sum_div_factorial hi1 hin, mul_zero, add_zero, Real.exp_zero, sub_self,
      Real.exp_zero, mul_one]

end Papers.arxiv_2012_06891
