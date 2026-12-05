module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George P. Yanev, "Exponential and
   Hypoexponential Distributions: Some Characterizations", arXiv:2012.08498 (v1),
   https://arxiv.org/abs/2012.08498, DOI: https://doi.org/10.3390/math8122207. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lagrange Weights and Moment Identities

This module formalizes the Lagrange interpolation weights evaluated at zero and their
polynomial, moment-vanishing, negative-moment, and harmonic-rate identities used in Yanev's
characterizations of exponential and hypoexponential distributions.

## Main declarations

* `Papers.«arxiv-2012.08498».lagrangeWeight`, `lagrangeWeight_def`,
  `lagrangeWeight_eq_eval_basis`, `lagrangeWeight_inv_eq`: Lagrange interpolation weights
  evaluated at zero and their transformation under inversion of rate parameters.
* `Papers.«arxiv-2012.08498».sum_lagrangeWeight_eq_one`,
  `sum_lagrangeWeight_mul_pow_eq_zero`,
  `sum_lagrangeWeight_div_pow_eq_sum_piAntidiag`,
  `sum_lagrangeWeight_div_pow_ge`, `sum_lagrangeWeight_div_pow_eq_iff`,
  `lagrangeWeight_harmonic`: summation, moment-vanishing, negative-moment multi-index
  expansion, strict inequality, and harmonic-rate specialization for Lagrange weights.

## Source correspondence

* `main.tex` (`arXiv:2012.08498v1`):
  - Section 1, Eq. (3): `lagrangeWeight`, `lagrangeWeight_inv_eq`.
  - Section 1, Corollaries 2 and 4 display: `lagrangeWeight_harmonic`.
  - Section 2, Lemma 2(i)–(iii) and Eq. (10): `sum_lagrangeWeight_eq_one`,
    `sum_lagrangeWeight_mul_pow_eq_zero`, `sum_lagrangeWeight_div_pow_eq_sum_piAntidiag`,
    `sum_lagrangeWeight_div_pow_ge`, `sum_lagrangeWeight_div_pow_eq_iff`.
-/

public section

open Finset
open scoped Nat Polynomial

namespace Papers.arxiv_2012_08498

/-- The `j`-th Lagrange weight associated with nodes `lam : Fin n → ℝ`, obtained by evaluating
the `j`-th Lagrange basis polynomial at `0`. -/
noncomputable def lagrangeWeight (n : ℕ) (lam : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∏ i ∈ Finset.univ.erase j, lam i / (lam i - lam j)

/-- Unfolding lemma for `lagrangeWeight`. -/
theorem lagrangeWeight_def (n : ℕ) (lam : Fin n → ℝ) (j : Fin n) :
    lagrangeWeight n lam j = ∏ i ∈ Finset.univ.erase j, lam i / (lam i - lam j) := by
  unfold lagrangeWeight
  rfl

/-- Evaluation of the `j`-th Lagrange basis polynomial at `0` equals `lagrangeWeight n lam j`. -/
theorem lagrangeWeight_eq_eval_basis (n : ℕ) (lam : Fin n → ℝ) (j : Fin n) :
    lagrangeWeight n lam j = (Lagrange.basis Finset.univ lam j).eval 0 := by
  rw [lagrangeWeight_def, Lagrange.basis, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X]
  by_cases hij : lam i = lam j
  · simp [hij]
  · have h1 : lam i - lam j ≠ 0 := sub_ne_zero.mpr hij
    have h2 : lam j - lam i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
    field_simp
    ring

/-- Transformation of Lagrange weights under node inversion `lam i = (μ i)⁻¹`. -/
theorem lagrangeWeight_inv_eq {n : ℕ} {μ : Fin n → ℝ} (hμ_ne : ∀ i, μ i ≠ 0)
    (hμ_inj : Function.Injective μ) (j : Fin n) :
    lagrangeWeight n (fun i => (μ i)⁻¹) j =
      ∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i) := by
  rw [lagrangeWeight_def]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hi).1
  have hne : μ i ≠ μ j := hμ_inj.ne hij
  have hsub1 : μ j - μ i ≠ 0 := sub_ne_zero.mpr hne.symm
  have hi0 : μ i ≠ 0 := hμ_ne i
  have hj0 : μ j ≠ 0 := hμ_ne j
  have hsub2 : (μ i)⁻¹ - (μ j)⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_inj.ne.mpr hne)
  field_simp

/-- The Lagrange weights associated with `n ≥ 1` distinct nodes sum to `1`. -/
theorem sum_lagrangeWeight_eq_one {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → ℝ}
    (hlam : Function.Injective lam) :
    ∑ j : Fin n, lagrangeWeight n lam j = 1 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  have hsum := congrArg (Polynomial.eval (0 : ℝ)) (Lagrange.sum_basis hlam.injOn hne)
  rw [Polynomial.eval_finsetSum, Polynomial.eval_one] at hsum
  simpa only [lagrangeWeight_eq_eval_basis] using hsum

/-- For `n ≥ 2` distinct nodes and `1 ≤ k ≤ n - 1`, the `k`-th Lagrange-weighted power sum
vanishes. -/
theorem sum_lagrangeWeight_mul_pow_eq_zero {n k : ℕ} (hn : 2 ≤ n) {lam : Fin n → ℝ}
    (hlam : Function.Injective lam) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) :
    ∑ j : Fin n, lagrangeWeight n lam j * lam j ^ k = 0 := by
  have hdeg : (Polynomial.X ^ k : ℝ[X]).degree < #(Finset.univ : Finset (Fin n)) := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin, Nat.cast_lt]
    omega
  have hinterp :=
    congrArg (Polynomial.eval (0 : ℝ)) (Lagrange.eq_interpolate hlam.injOn hdeg)
  rw [Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega),
    Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at hinterp
  refine Eq.trans ?_ hinterp.symm
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    lagrangeWeight_eq_eval_basis]
  ring

/-- Polynomial identity `∑ j, C ℓ_j * ∏_{i ≠ j} (1 - C (lam i)⁻¹ * X) = 1` for `n ≥ 1`
nonzero distinct nodes. -/
private lemma lagrange_one_sub_mul_poly_eq_one {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → ℝ}
    (hlam_ne : ∀ i, lam i ≠ 0) (hlam : Function.Injective lam) :
    ∑ j : Fin n,
        Polynomial.C (lagrangeWeight n lam j) *
          ∏ i ∈ Finset.univ.erase j, (1 - Polynomial.C (lam i)⁻¹ * Polynomial.X) =
      1 := by
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hlam.injOn ?_ ?_ fun m _ => ?_
  · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro j _
    refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
    refine lt_of_le_of_lt
      (add_le_add Polynomial.degree_C_le (Polynomial.degree_prod_le _ _)) ?_
    have hcard : #(Finset.univ.erase j : Finset (Fin n)) = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    have hCX : ∀ i : Fin n, (Polynomial.C (lam i)⁻¹ * Polynomial.X).degree ≤ 1 := fun i =>
      (Polynomial.degree_mul_le _ _).trans
        (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le)
    have hsum_deg :
        (∑ i ∈ Finset.univ.erase j,
            (1 - Polynomial.C (lam i)⁻¹ * Polynomial.X).degree) ≤
          ((n - 1 : ℕ) : WithBot ℕ) := by
      calc
        (∑ i ∈ Finset.univ.erase j,
            (1 - Polynomial.C (lam i)⁻¹ * Polynomial.X).degree)
          ≤ ∑ _i ∈ Finset.univ.erase j, (1 : WithBot ℕ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact (Polynomial.degree_sub_le _ _).trans (max_le (by simp) (hCX i))
        _ = ((n - 1 : ℕ) : WithBot ℕ) := by simp [hcard]
    have hlt : (0 : WithBot ℕ) + ((n - 1 : ℕ) : WithBot ℕ) < (n : ℕ) := by
      rw [zero_add, Nat.cast_lt]
      omega
    simpa [Finset.card_univ, Fintype.card_fin] using
      lt_of_le_of_lt (add_le_add_right hsum_deg (0 : WithBot ℕ)) hlt
  · rw [Polynomial.degree_one, Finset.card_univ, Fintype.card_fin, ← Nat.cast_zero, Nat.cast_lt]
    omega
  · rw [Polynomial.eval_finsetSum, Polynomial.eval_one, Finset.sum_eq_single m]
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, lagrangeWeight_def]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i hi => ?_
      have him : i ≠ m := (Finset.mem_erase.mp hi).1
      have hne : lam i ≠ lam m := hlam.ne him
      have hsub : lam i - lam m ≠ 0 := sub_ne_zero.mpr hne
      have hi0 : lam i ≠ 0 := hlam_ne i
      field_simp
    · intro j _ hjm
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, mul_eq_zero]
      right
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjm.symm, Finset.mem_univ m⟩) ?_
      rw [inv_mul_cancel₀ (hlam_ne m), sub_self]
    · intro hm_not
      exact False.elim (hm_not (Finset.mem_univ m))

/-- Auxiliary geometric formal power series `∑' m, a ^ m X ^ m`. -/
private noncomputable def geomSeries (a : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun m => a ^ m

private lemma geomSeries_mul_one_sub (a : ℝ) :
    geomSeries a * (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  ext m
  cases m with
  | zero => simp [geomSeries]
  | succ m =>
    rw [mul_sub, mul_one, ← mul_assoc, map_sub, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero m), sub_eq_zero,
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C]
    simp [geomSeries, pow_succ]

private lemma coeToPowerSeries_C (c : ℝ) :
    (Polynomial.coeToPowerSeries.ringHom (Polynomial.C c) : PowerSeries ℝ) = PowerSeries.C c := by
  ext d
  cases d <;> simp [PowerSeries.coeff_C]

private lemma coeToPowerSeries_X :
    (Polynomial.coeToPowerSeries.ringHom (Polynomial.X : ℝ[X]) : PowerSeries ℝ) =
      PowerSeries.X := by
  ext d
  cases d <;> simp [PowerSeries.coeff_X]

private lemma coeff_prod_geomSeries {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℝ) (k : ℕ) :
    PowerSeries.coeff k (∏ i ∈ s, geomSeries (a i)) =
      ∑ α ∈ s.piAntidiag k, ∏ i ∈ s, a i ^ α i := by
  induction s using Finset.cons_induction generalizing k with
  | empty =>
    simp only [Finset.prod_empty, PowerSeries.coeff_one, Finset.piAntidiag_empty]
    split_ifs <;> simp
  | cons b t hbt ih =>
    rw [Finset.prod_cons, PowerSeries.coeff_mul, Finset.piAntidiag_cons, Finset.sum_disjiUnion]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_map, geomSeries, PowerSeries.coeff_mk, ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    obtain ⟨_, hg_supp⟩ := Finset.mem_piAntidiag.mp hg
    have hgb : g b = 0 := not_imp_comm.mp (hg_supp b) hbt
    simp only [addRightEmbedding_apply, Finset.prod_cons, Pi.add_apply, hgb, zero_add,
      ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hib : i ≠ b := ne_of_mem_of_not_mem hi hbt
    simp [hib]

/-- Expansion of the Lagrange-weighted inverse-power sum as a complete homogeneous symmetric sum
over `Finset.univ.piAntidiag k`. -/
theorem sum_lagrangeWeight_div_pow_eq_sum_piAntidiag {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → ℝ}
    (hlam_ne : ∀ i, lam i ≠ 0) (hlam : Function.Injective lam) (k : ℕ) :
    ∑ j : Fin n, lagrangeWeight n lam j / lam j ^ k =
      ∑ α ∈ Finset.univ.piAntidiag k, ∏ i : Fin n, (lam i)⁻¹ ^ α i := by
  have hpoly := congrArg Polynomial.coeToPowerSeries.ringHom
    (lagrange_one_sub_mul_poly_eq_one hn hlam_ne hlam)
  simp only [map_sum, map_mul, map_one, map_sub, coeToPowerSeries_C,
    coeToPowerSeries_X, map_prod] at hpoly
  have hps := congrArg (fun f : PowerSeries ℝ => f * ∏ i : Fin n, geomSeries (lam i)⁻¹) hpoly
  rw [one_mul, Finset.sum_mul] at hps
  have hlhs :
      ∑ j : Fin n,
          (PowerSeries.C (lagrangeWeight n lam j) *
              ∏ i ∈ Finset.univ.erase j, (1 - PowerSeries.C (lam i)⁻¹ * PowerSeries.X)) *
            ∏ i : Fin n, geomSeries (lam i)⁻¹ =
        ∑ j : Fin n, PowerSeries.C (lagrangeWeight n lam j) * geomSeries (lam j)⁻¹ := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun i => geomSeries (lam i)⁻¹) (Finset.mem_univ j)]
    calc
      (PowerSeries.C (lagrangeWeight n lam j) *
            ∏ i ∈ Finset.univ.erase j, (1 - PowerSeries.C (lam i)⁻¹ * PowerSeries.X)) *
          (geomSeries (lam j)⁻¹ * ∏ i ∈ Finset.univ.erase j, geomSeries (lam i)⁻¹)
        = (PowerSeries.C (lagrangeWeight n lam j) * geomSeries (lam j)⁻¹) *
            ∏ i ∈ Finset.univ.erase j,
              (geomSeries (lam i)⁻¹ * (1 - PowerSeries.C (lam i)⁻¹ * PowerSeries.X)) := by
          rw [Finset.prod_mul_distrib]
          ring
      _ = PowerSeries.C (lagrangeWeight n lam j) * geomSeries (lam j)⁻¹ := by
          rw [Finset.prod_eq_one fun i _ => geomSeries_mul_one_sub _, mul_one]
  rw [hlhs] at hps
  have hcoeff := congrArg (PowerSeries.coeff k) hps
  rw [map_sum, coeff_prod_geomSeries] at hcoeff
  refine Eq.trans ?_ hcoeff
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PowerSeries.coeff_C_mul, geomSeries, PowerSeries.coeff_mk, div_eq_mul_inv, inv_pow]

private def singleVec {n : ℕ} (k : ℕ) (j : Fin n) : Fin n → ℕ :=
  Pi.single j k

private lemma singleVec_injective {n k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (singleVec (n := n) k) := by
  intro j₁ j₂ h
  have h0 := congrFun h j₁
  simp only [singleVec, Pi.single_apply, ↓reduceIte] at h0
  by_cases heq : j₁ = j₂
  · exact heq
  · rw [ite_eq_right heq] at h0
    omega

private lemma image_singleVec_subset_piAntidiag {n k : ℕ} :
    Finset.univ.image (singleVec (n := n) k) ⊆ Finset.univ.piAntidiag k := by
  intro α hα
  rcases Finset.mem_image.mp hα with ⟨j, _, rfl⟩
  rw [Finset.mem_piAntidiag]
  exact ⟨by simp [singleVec], fun _ _ => Finset.mem_univ _⟩

private lemma sum_image_singleVec_eq {n k : ℕ} (hk : 1 ≤ k) (lam : Fin n → ℝ) :
    ∑ α ∈ Finset.univ.image (singleVec (n := n) k), ∏ i : Fin n, (lam i)⁻¹ ^ α i =
      ∑ j : Fin n, 1 / lam j ^ k := by
  rw [Finset.sum_image (singleVec_injective hk).injOn]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_eq_single j]
  · simp [singleVec, inv_pow, one_div]
  · intro i _ hij
    simp [singleVec, Pi.single_eq_of_ne hij]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- For `n ≥ 2` positive distinct nodes and `k ≥ 1`, the Lagrange-weighted inverse-power sum
dominates the unweighted inverse-power sum. -/
theorem sum_lagrangeWeight_div_pow_ge {n k : ℕ} (hn : 2 ≤ n) {lam : Fin n → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) (hlam : Function.Injective lam) (hk : 1 ≤ k) :
    ∑ j : Fin n, 1 / lam j ^ k ≤ ∑ j : Fin n, lagrangeWeight n lam j / lam j ^ k := by
  have hlam_ne : ∀ i, lam i ≠ 0 := fun i => (hlam_pos i).ne'
  rw [sum_lagrangeWeight_div_pow_eq_sum_piAntidiag (by omega) hlam_ne hlam k,
    ← sum_image_singleVec_eq hk lam]
  refine Finset.sum_le_sum_of_subset_of_nonneg image_singleVec_subset_piAntidiag fun α _ _ => ?_
  exact Finset.prod_nonneg fun i _ => pow_nonneg (inv_nonneg.mpr (hlam_pos i).le) _

/-- Equality holds in the Lagrange-weighted inverse-power bound if and only if `k = 1`. -/
theorem sum_lagrangeWeight_div_pow_eq_iff {n k : ℕ} (hn : 2 ≤ n) {lam : Fin n → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) (hlam : Function.Injective lam) (hk : 1 ≤ k) :
    ∑ j : Fin n, lagrangeWeight n lam j / lam j ^ k = ∑ j : Fin n, 1 / lam j ^ k ↔ k = 1 := by
  have hlam_ne : ∀ i, lam i ≠ 0 := fun i => (hlam_pos i).ne'
  rw [sum_lagrangeWeight_div_pow_eq_sum_piAntidiag (by omega) hlam_ne hlam k,
    ← sum_image_singleVec_eq hk lam, ← Finset.sum_sdiff image_singleVec_subset_piAntidiag,
    add_eq_right]
  have hpos : ∀ α ∈ Finset.univ.piAntidiag k \ Finset.univ.image (singleVec (n := n) k),
      0 < ∏ i : Fin n, (lam i)⁻¹ ^ α i := fun α _ =>
    Finset.prod_pos fun i _ => pow_pos (inv_pos.mpr (hlam_pos i)) _
  rw [Finset.sum_eq_zero_iff_of_nonneg fun α hα => (hpos α hα).le]
  constructor
  · intro hzero
    by_contra hk1
    have hk2 : 2 ≤ k := by omega
    let j₀ : Fin n := ⟨0, by omega⟩
    let j₁ : Fin n := ⟨1, by omega⟩
    have hj_ne : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
    let α : Fin n → ℕ := Pi.single j₀ 1 + Pi.single j₁ (k - 1)
    have hα_mem : α ∈ Finset.univ.piAntidiag k \ Finset.univ.image (singleVec (n := n) k) := by
      rw [Finset.mem_sdiff, Finset.mem_piAntidiag, Finset.mem_image]
      refine ⟨⟨?_, fun _ _ => Finset.mem_univ _⟩, ?_⟩
      · simp only [α, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
          Finset.mem_univ, ↓reduceIte]
        omega
      · rintro ⟨j, _, hj⟩
        have h0' := congrFun hj j₀
        have h1' := congrFun hj j₁
        simp only [α, singleVec, Pi.add_apply, Pi.single_apply, ↓reduceIte,
          hj_ne, hj_ne.symm] at h0' h1'
        split_ifs at h0' h1' <;> omega
    exact (hpos α hα_mem).ne' (hzero α hα_mem)
  · rintro rfl α hα
    exfalso
    rw [Finset.mem_sdiff, Finset.mem_piAntidiag, Finset.mem_image] at hα
    obtain ⟨⟨hsum, _⟩, hnot⟩ := hα
    have hsum1 : ∑ m : Fin n, α m = 1 := hsum
    have hex : ∃ j ∈ (Finset.univ : Finset (Fin n)), α j ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : Fin n, α i = 0 := Finset.sum_eq_zero fun i hi => hall i hi
      omega
    rcases hex with ⟨j, _, hj_ne⟩
    refine hnot ⟨j, Finset.mem_univ j, ?_⟩
    ext i
    simp only [singleVec]
    by_cases hij : i = j
    · subst hij
      rw [Pi.single_eq_same]
      have hle : α i ≤ ∑ m : Fin n, α m :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · rw [Pi.single_eq_of_ne hij]
      have hsum2 : α j + α i ≤ ∑ m : Fin n, α m :=
        Finset.add_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j) (Finset.mem_univ i)
          (Ne.symm hij)
      omega

private lemma prod_range_sub_eq_factorial (m : ℕ) :
    ∏ a ∈ Finset.range m, (m - a) = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ' (fun a => m + 1 - a) m, Nat.sub_zero, Nat.factorial_succ, mul_comm]
    congr 1
    rw [← ih]
    refine Finset.prod_congr rfl fun a _ => ?_
    omega

/-- Closed-form binomial evaluation of the Lagrange weights for the consecutive integers
`1, 2, ..., n`. -/
theorem lagrangeWeight_harmonic (n : ℕ) (j : Fin n) :
    lagrangeWeight n (fun i : Fin n => (i : ℝ) + 1) j =
      (n.choose (j + 1) : ℝ) * (-1 : ℝ) ^ (j : ℕ) := by
  rw [lagrangeWeight_def]
  have huniv_erase : (Finset.univ.erase j : Finset (Fin n)) = Finset.Iio j ∪ Finset.Ioi j := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ioi]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint (Finset.Iio j) (Finset.Ioi j) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_Iio] at hi1
    rw [Finset.mem_Ioi] at hi2
    omega
  rw [huniv_erase, Finset.prod_union hdisj]
  have hleft :
      ∏ i ∈ Finset.Iio j, ((i : ℝ) + 1) / ((i : ℝ) + 1 - ((j : ℝ) + 1)) =
        (-1 : ℝ) ^ (j : ℕ) := by
    have hbij :
        ∏ i ∈ Finset.Iio j, ((i : ℝ) + 1) / ((i : ℝ) + 1 - ((j : ℝ) + 1)) =
          ∏ a ∈ Finset.range (j : ℕ), (-1 : ℝ) * (((a : ℝ) + 1) / ((j : ℝ) - (a : ℝ))) := by
      refine Finset.prod_nbij (fun i : Fin n => (i : ℕ)) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_Iio, Fin.lt_def] at hi
        exact Finset.mem_range.mpr hi
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro a ha
        rw [Finset.mem_coe, Finset.mem_range] at ha
        exact ⟨⟨a, Nat.lt_trans ha j.2⟩,
          Finset.mem_coe.mpr (Finset.mem_Iio.mpr ha), rfl⟩
      · intro i hi
        rw [Finset.mem_Iio, Fin.lt_def] at hi
        have hsub1 : (i : ℝ) + 1 - ((j : ℝ) + 1) ≠ 0 := by
          have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hi
          linarith
        have hsub2 : (j : ℝ) - (i : ℝ) ≠ 0 := by
          have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hi
          linarith
        field_simp
        ring
    rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      Finset.prod_div_distrib]
    have hnum : ∏ a ∈ Finset.range (j : ℕ), ((a : ℝ) + 1) = ((j : ℕ).factorial : ℝ) := by
      exact_mod_cast Finset.prod_range_add_one_eq_factorial (j : ℕ)
    have hden : ∏ a ∈ Finset.range (j : ℕ), ((j : ℝ) - (a : ℝ)) = ((j : ℕ).factorial : ℝ) := by
      have hcast :
          ∏ a ∈ Finset.range (j : ℕ), ((j : ℝ) - (a : ℝ)) =
            ((∏ a ∈ Finset.range (j : ℕ), ((j : ℕ) - a) : ℕ) : ℝ) := by
        rw [Nat.cast_prod]
        refine Finset.prod_congr rfl fun a ha => ?_
        rw [Finset.mem_range] at ha
        rw [Nat.cast_sub (Nat.le_of_lt ha)]
      rw [hcast, prod_range_sub_eq_factorial]
    rw [hnum, hden, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), mul_one]
  have hright :
      ∏ i ∈ Finset.Ioi j, ((i : ℝ) + 1) / ((i : ℝ) + 1 - ((j : ℝ) + 1)) =
        (n.choose (j + 1) : ℝ) := by
    let r := n - ((j : ℕ) + 1)
    have hbij :
        ∏ i ∈ Finset.Ioi j, ((i : ℝ) + 1) / ((i : ℝ) + 1 - ((j : ℝ) + 1)) =
          ∏ b ∈ Finset.range r, (((j : ℝ) + 1 + (b : ℝ) + 1) / ((b : ℝ) + 1)) := by
      refine Finset.prod_nbij (fun i : Fin n => (i : ℕ) - ((j : ℕ) + 1)) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_Ioi, Fin.lt_def] at hi
        rw [Finset.mem_range]
        have := i.2
        omega
      · intro i₁ hi₁ i₂ hi₂ h
        rw [Finset.mem_coe, Finset.mem_Ioi, Fin.lt_def] at hi₁ hi₂
        dsimp at h
        ext
        omega
      · intro b hb
        rw [Finset.mem_coe, Finset.mem_range] at hb
        refine ⟨⟨(j : ℕ) + 1 + b, by omega⟩, ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_Ioi, Fin.lt_def]
          dsimp
          omega
        · dsimp
          omega
      · intro i hi
        rw [Finset.mem_Ioi, Fin.lt_def] at hi
        set d : ℕ := (i : ℕ) - ((j : ℕ) + 1)
        have hcast_i : (i : ℝ) = (j : ℝ) + 1 + (d : ℝ) := by
          have : (i : ℕ) = (j : ℕ) + 1 + d := by dsimp [d]; omega
          exact_mod_cast this
        clear_value d
        rw [hcast_i]
        have hd0 : (1 : ℝ) + (d : ℝ) ≠ 0 := by positivity
        have hden_eq : (j : ℝ) + 1 + (d : ℝ) + 1 - ((j : ℝ) + 1) = 1 + (d : ℝ) := by ring
        have hnum_eq : (d : ℝ) + 1 = 1 + (d : ℝ) := add_comm _ _
        rw [hden_eq, hnum_eq]
    rw [hbij, Finset.prod_div_distrib]
    have hden : ∏ b ∈ Finset.range r, ((b : ℝ) + 1) = (r.factorial : ℝ) := by
      exact_mod_cast Finset.prod_range_add_one_eq_factorial r
    have hnum_mul :
        (((j : ℕ) + 1).factorial : ℝ) *
            ∏ b ∈ Finset.range r, ((j : ℝ) + 1 + (b : ℝ) + 1) =
          (n.factorial : ℝ) := by
      have hnat :
          ((j : ℕ) + 1).factorial * ∏ b ∈ Finset.range r, ((j : ℕ) + 1 + b + 1) = n.factorial := by
        have hsplit : (j : ℕ) + 1 + r = n := by dsimp [r]; omega
        have hfac_eq : ((j : ℕ) + 1 + r).factorial = n.factorial := congrArg Nat.factorial hsplit
        rw [← hfac_eq, ← Finset.prod_range_add_one_eq_factorial ((j : ℕ) + 1 + r),
          Finset.prod_range_add, Finset.prod_range_add_one_eq_factorial ((j : ℕ) + 1)]
      exact_mod_cast hnat
    have hchoose :
        (n.choose (j + 1) : ℝ) * (((j : ℕ) + 1).factorial : ℝ) * (r.factorial : ℝ) =
          (n.factorial : ℝ) := by
      have hnat : n.choose ((j : ℕ) + 1) * ((j : ℕ) + 1).factorial * r.factorial = n.factorial :=
        Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_of_lt j.2)
      exact_mod_cast hnat
    have hfac1 : (((j : ℕ) + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2 : (r.factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hden, div_eq_iff hfac2]
    apply mul_left_cancel₀ hfac1
    rw [hnum_mul, ← hchoose]
    ring
  rw [hleft, hright, mul_comm]

end Papers.arxiv_2012_08498
