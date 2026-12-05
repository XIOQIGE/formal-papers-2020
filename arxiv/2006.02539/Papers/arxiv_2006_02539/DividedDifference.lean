module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Kalev, Itay Hen, "Quantum Algorithm
   for Simulating Hamiltonian Dynamics with an Off-diagonal Series Expansion", arXiv:2006.02539,
   https://arxiv.org/abs/2006.02539, DOI: https://doi.org/10.22331/q-2021-04-08-426. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import PaperLib.Algebra.Polynomial.DividedDifference

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Divided Differences of the Exponential Function (Algebraic Theory)

This module formalizes the algebraic divided-difference calculus used in Kalev & Hen
(`arXiv:2006.02539`, Section 2.2, Appendix A.1, and Appendix D): complete homogeneous symmetric
polynomials, identification with `PaperLib`'s `Lagrange.dividedDiff` on distinct nodes, the
unconditional power-series definition of `e^{a [x₀, …, x_q]}` valid for repeated nodes, the
divided-difference recurrence, scaling homogeneity, and the Leibniz time-splitting rule.

## Main definitions

* `Papers.arxiv_2006_02539.completeHomog`: complete homogeneous symmetric polynomials
  `h_m(x₀, …, x_q)`.
* `Papers.arxiv_2006_02539.weakCompositions`: finset of weak compositions `k : Fin (q + 1) → ℕ`
  summing to `m`.
* `Papers.arxiv_2006_02539.slicePrefix`, `Papers.arxiv_2006_02539.sliceSuffix`: prefix and
  suffix tuple slices for the Leibniz rule.
* `Papers.arxiv_2006_02539.expDividedDiff`: exponential divided difference `e^{a [x₀, …, x_q]}`
  defined for arbitrary (possibly repeated) complex nodes via the convergent power series
  `∑' m, (a ^ (q + m) / (q + m)!) * h_m(x₀, …, x_q)`.
* `Papers.arxiv_2006_02539.normExpDividedDiff`: normalized exponential divided difference
  `e_{0q}(τ; x) = (q! / (-i τ)^q) e^{-i τ [x₀, …, x_q]}` extended smoothly to `τ = 0`.

## Main results

* `completeHomog_eq_sum_compositions`, `completeHomog_comp_equiv`: weak-composition expansion and
  permutation invariance.
* `lagrangeDividedDiff_recurrence`, `lagrangeDividedDiff_pow`,
  `expDividedDiff_eq_lagrangeDividedDiff`: exact identification with `Lagrange.dividedDiff` on
  pairwise distinct nodes (Appendix A.1, Eqs. (29)–(34)).
* `expDividedDiff_recurrence`, `expDividedDiff_const`, `expDividedDiff_smul`: recursive relation,
  coincident-node formula, and scaling homogeneity (Appendix A.1, Appendix F).
* `expDividedDiff_add`: unconditional Leibniz splitting rule
  `e^{(a₁ + a₂) [x₀, …, x_q]} = ∑ m, e^{a₁ [x₀, …, x_m]} · e^{a₂ [x_m, …, x_q]}` (Appendix D,
  Eq. (57)).
-/

public section

namespace Papers.arxiv_2006_02539

open Finset BigOperators

/-! ### Complete homogeneous symmetric polynomials -/

/-- Complete homogeneous symmetric polynomial `h_m(x₀, …, x_q)` defined recursively on `q`. -/
def completeHomog {R : Type*} [CommSemiring R] : (q m : ℕ) → (Fin (q + 1) → R) → R
  | 0, m, x => (x 0) ^ m
  | q + 1, m, x =>
      ∑ k ∈ Finset.range (m + 1),
        (x (Fin.last (q + 1))) ^ (m - k) * completeHomog q k (x ∘ Fin.castSucc)

/-- Evaluation of `completeHomog` on a single variable (`q = 0`). -/
@[simp]
theorem completeHomog_zero_idx {R : Type*} [CommSemiring R] (m : ℕ) (x : Fin 1 → R) :
    completeHomog 0 m x = (x 0) ^ m := by
  rfl

/-- Recursive expansion of `completeHomog` in the last variable. -/
theorem completeHomog_succ_idx {R : Type*} [CommSemiring R] (q m : ℕ) (x : Fin (q + 2) → R) :
    completeHomog (q + 1) m x =
      ∑ k ∈ Finset.range (m + 1),
        (x (Fin.last (q + 1))) ^ (m - k) * completeHomog q k (x ∘ Fin.castSucc) := by
  rfl

/-- Congruence of `completeHomog` across equal index dimensions and degrees. -/
theorem completeHomog_congr {R : Type*} [CommSemiring R] {q₁ q₂ m₁ m₂ : ℕ}
    (hq : q₁ = q₂) (hm : m₁ = m₂) (x : Fin (q₁ + 1) → R) (y : Fin (q₂ + 1) → R)
    (hxy : ∀ i : Fin (q₁ + 1), x i = y ⟨i.1, by omega⟩) :
    completeHomog q₁ m₁ x = completeHomog q₂ m₂ y := by
  subst hq
  subst hm
  congr 1
  funext i
  exact hxy i

/-- Degree-0 complete homogeneous symmetric polynomial equals `1`. -/
@[simp]
theorem completeHomog_zero_deg {R : Type*} [CommSemiring R] (q : ℕ) (x : Fin (q + 1) → R) :
    completeHomog q 0 x = 1 := by
  induction q with
  | zero => simp [completeHomog]
  | succ q ih => simp [completeHomog, ih]

/-- Degree-1 complete homogeneous symmetric polynomial equals the sum of the variables. -/
@[simp]
theorem completeHomog_one_deg {R : Type*} [CommSemiring R] (q : ℕ) (x : Fin (q + 1) → R) :
    completeHomog q 1 x = ∑ j : Fin (q + 1), x j := by
  induction q with
  | zero => simp [completeHomog]
  | succ q ih =>
    rw [completeHomog_succ_idx, Finset.sum_range_succ, Finset.sum_range_one,
      Fin.sum_univ_castSucc]
    simp [ih, add_comm]

/-- Degree-recursion splitting off the last variable:
`h_{m+1}(x₀, …, x_{q+1}) = h_{m+1}(x₀, …, x_q) + x_{q+1} · h_m(x₀, …, x_{q+1})`. -/
theorem completeHomog_succ_deg {R : Type*} [CommSemiring R] (q m : ℕ) (x : Fin (q + 2) → R) :
    completeHomog (q + 1) (m + 1) x =
      completeHomog q (m + 1) (x ∘ Fin.castSucc) +
        x (Fin.last (q + 1)) * completeHomog (q + 1) m x := by
  rw [completeHomog_succ_idx, completeHomog_succ_idx, Finset.sum_range_succ, Finset.mul_sum]
  simp only [Nat.sub_self, pow_zero, one_mul, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.succ_sub hkm, pow_succ', mul_assoc]

/-- Mapping a semiring homomorphism through `completeHomog`. -/
theorem map_completeHomog {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (q m : ℕ) (x : Fin (q + 1) → R) :
    f (completeHomog q m x) = completeHomog q m (f ∘ x) := by
  induction q generalizing m with
  | zero => simp [completeHomog]
  | succ q ih =>
    simp only [completeHomog_succ_idx, map_sum, map_mul, map_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ih k (x ∘ Fin.castSucc)]
    rfl

/-- Homogeneity of `completeHomog` under scalar multiplication. -/
theorem completeHomog_const_mul {R : Type*} [CommSemiring R] (c : R) (q m : ℕ)
    (x : Fin (q + 1) → R) :
    completeHomog q m (fun j ↦ c * x j) = c ^ m * completeHomog q m x := by
  induction q generalizing m with
  | zero => simp [completeHomog, mul_pow]
  | succ q ih =>
    simp only [completeHomog_succ_idx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show ((fun j ↦ c * x j) ∘ Fin.castSucc) = fun j ↦ c * (x ∘ Fin.castSucc) j from rfl,
      ih k (x ∘ Fin.castSucc), mul_pow]
    calc
      c ^ (m - k) * x (Fin.last (q + 1)) ^ (m - k) * (c ^ k * completeHomog q k (x ∘ Fin.castSucc))
        = (c ^ (m - k) * c ^ k) *
            (x (Fin.last (q + 1)) ^ (m - k) * completeHomog q k (x ∘ Fin.castSucc)) := by ring
      _ = c ^ m * (x (Fin.last (q + 1)) ^ (m - k) * completeHomog q k (x ∘ Fin.castSucc)) := by
          rw [← pow_add, Nat.sub_add_cancel hkm]

/-- Evaluation of `completeHomog` at a constant tuple: `h_m(c, …, c) = C(m + q, q) · c^m`. -/
theorem completeHomog_const {R : Type*} [CommSemiring R] (q m : ℕ) (c : R) :
    completeHomog q m (fun _ ↦ c) = ((m + q).choose q : R) * c ^ m := by
  induction q generalizing m with
  | zero => simp [completeHomog]
  | succ q ih =>
    rw [completeHomog_succ_idx]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        c ^ (m - k) * completeHomog q k ((fun _ ↦ c) ∘ Fin.castSucc) =
          ((k + q).choose q : R) * c ^ m := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      change c ^ (m - k) * completeHomog q k (fun _ ↦ c) = _
      rw [ih k]
      calc
        c ^ (m - k) * (((k + q).choose q : R) * c ^ k)
          = ((k + q).choose q : R) * (c ^ (m - k) * c ^ k) := by ring
        _ = ((k + q).choose q : R) * c ^ m := by rw [← pow_add, Nat.sub_add_cancel hkm]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    congr 1
    have hchoose : ∑ k ∈ Finset.range (m + 1), (k + q).choose q = (m + (q + 1)).choose (q + 1) := by
      have h := Nat.sum_range_add_choose m q
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    rw [← Nat.cast_sum, hchoose]

/-- The finset of weak compositions `k : Fin (q + 1) → ℕ` with `∑ j, k j = m`. -/
def weakCompositions (q m : ℕ) : Finset (Fin (q + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (q + 1) ↦ Finset.range (m + 1)).filter
    fun k ↦ ∑ j : Fin (q + 1), k j = m

/-- Membership criterion for `weakCompositions`. -/
theorem mem_weakCompositions {q m : ℕ} {k : Fin (q + 1) → ℕ} :
    k ∈ weakCompositions q m ↔ ∑ j : Fin (q + 1), k j = m := by
  simp only [weakCompositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum j
  have hle : k j ≤ ∑ i : Fin (q + 1), k i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

/-- `completeHomog` equals the sum of all degree-`m` monomials over weak compositions. -/
theorem completeHomog_eq_sum_compositions {R : Type*} [CommSemiring R] (q m : ℕ)
    (x : Fin (q + 1) → R) :
    completeHomog q m x =
      ∑ k ∈ weakCompositions q m, ∏ j : Fin (q + 1), (x j) ^ (k j) := by
  induction q generalizing m with
  | zero =>
    rw [completeHomog_zero_idx]
    have hwc : weakCompositions 0 m = {fun _ ↦ m} := by
      ext k
      simp only [mem_weakCompositions, Finset.mem_singleton]
      rw [Fin.sum_univ_one]
      constructor
      · intro h; funext i; fin_cases i; exact h
      · intro h; subst h; rfl
    rw [hwc, Finset.sum_singleton, Fin.prod_univ_one]
  | succ q ih =>
    rw [completeHomog_succ_idx]
    have hstep : ∀ t ∈ Finset.range (m + 1),
        (x (Fin.last (q + 1))) ^ (m - t) * completeHomog q t (x ∘ Fin.castSucc) =
          ∑ k ∈ weakCompositions q t,
            (x (Fin.last (q + 1))) ^ (m - t) *
              ∏ j : Fin (q + 1), (x j.castSucc) ^ (k j) := by
      intro t _
      rw [ih t (x ∘ Fin.castSucc), Finset.mul_sum]
      rfl
    rw [Finset.sum_congr rfl hstep, Finset.sum_sigma']
    refine Finset.sum_bij
      (fun (p : Σ _ : ℕ, Fin (q + 1) → ℕ) _ ↦ Fin.snoc p.2 (m - p.1))
      ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_sigma] at hp
      rcases hp with ⟨ht, hk⟩
      rw [Finset.mem_range] at ht
      rw [mem_weakCompositions] at hk ⊢
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      omega
    · intro ⟨t₁, k₁⟩ hp₁ ⟨t₂, k₂⟩ hp₂ heq
      rw [Finset.mem_sigma] at hp₁ hp₂
      have h1 : k₁ = k₂ := by
        funext j
        have := congrFun heq j.castSucc
        simpa [Fin.snoc_castSucc] using this
      have hs1 : ∑ j : Fin (q + 1), k₁ j = t₁ := mem_weakCompositions.mp hp₁.2
      have hs2 : ∑ j : Fin (q + 1), k₂ j = t₂ := mem_weakCompositions.mp hp₂.2
      have hfst : t₁ = t₂ := by rw [← hs1, h1, hs2]
      subst hfst
      subst h1
      rfl
    · intro k hk
      rw [mem_weakCompositions] at hk
      let t := ∑ j : Fin (q + 1), k j.castSucc
      have ht_le : t ≤ m := by
        have := Fin.sum_univ_castSucc k
        omega
      refine ⟨⟨t, fun j ↦ k j.castSucc⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_range, mem_weakCompositions]
        exact ⟨Nat.lt_succ_of_le ht_le, rfl⟩
      · funext j
        refine Fin.lastCases ?_ ?_ j
        · simp only [Fin.snoc_last]
          have := Fin.sum_univ_castSucc k
          omega
        · intro i
          simp [Fin.snoc_castSucc]
    · intro p _
      symm
      rw [Fin.prod_univ_castSucc, mul_comm]
      simp only [Fin.snoc_last, Fin.snoc_castSucc]

/-- `completeHomog` is invariant under arbitrary permutations of its variables. -/
theorem completeHomog_comp_equiv {R : Type*} [CommSemiring R] (q m : ℕ)
    (x : Fin (q + 1) → R) (e : Equiv.Perm (Fin (q + 1))) :
    completeHomog q m (x ∘ e) = completeHomog q m x := by
  rw [completeHomog_eq_sum_compositions, completeHomog_eq_sum_compositions]
  refine Finset.sum_bij (fun k _ ↦ k ∘ e.symm) ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_weakCompositions] at hk ⊢
    simpa only [Function.comp_apply] using (Equiv.sum_comp e.symm k).trans hk
  · intro k₁ _ k₂ _ heq
    funext j
    simpa using congrFun heq (e j)
  · intro k hk
    refine ⟨k ∘ e, ?_, ?_⟩
    · rw [mem_weakCompositions] at hk ⊢
      simpa only [Function.comp_apply] using (Equiv.sum_comp e k).trans hk
    · funext j; simp
  · intro k _
    have hcomp := Equiv.prod_comp e (fun j ↦ (x j) ^ (k (e.symm j)))
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hcomp

/-- Degree-recursion splitting off the first variable `x 0`:
`h_{m+1}(x₀, …, x_{q+1}) = h_{m+1}(x₁, …, x_{q+1}) + x₀ · h_m(x₀, …, x_{q+1})`. -/
theorem completeHomog_succ_deg_front {R : Type*} [CommSemiring R] (q m : ℕ)
    (x : Fin (q + 2) → R) :
    completeHomog (q + 1) (m + 1) x =
      completeHomog q (m + 1) (x ∘ Fin.succ) + x 0 * completeHomog (q + 1) m x := by
  let rev : Equiv.Perm (Fin (q + 2)) := Fin.revPerm
  let rev' : Equiv.Perm (Fin (q + 1)) := Fin.revPerm
  have h1 := completeHomog_succ_deg q m (x ∘ rev)
  rw [completeHomog_comp_equiv (q + 1) (m + 1) x rev,
    completeHomog_comp_equiv (q + 1) m x rev] at h1
  have hlast : (x ∘ rev) (Fin.last (q + 1)) = x 0 := by simp [rev]
  have hcomp : ((x ∘ rev) ∘ Fin.castSucc) = (x ∘ Fin.succ) ∘ rev' := by
    funext j
    simp only [Function.comp_apply, rev, rev', Fin.revPerm_apply]
    congr 1
    exact Fin.rev_castSucc j
  rw [hlast, hcomp, completeHomog_comp_equiv q (m + 1) (x ∘ Fin.succ) rev'] at h1
  exact h1

/-- Fundamental divided-difference identity for complete homogeneous polynomials:
`(x_{q+1} - x₀) · h_m(x₀, …, x_{q+1}) = h_{m+1}(x₁, …, x_{q+1}) - h_{m+1}(x₀, …, x_q)`. -/
theorem sub_mul_completeHomog {R : Type*} [CommRing R] (q m : ℕ) (x : Fin (q + 2) → R) :
    (x (Fin.last (q + 1)) - x 0) * completeHomog (q + 1) m x =
      completeHomog q (m + 1) (x ∘ Fin.succ) -
        completeHomog q (m + 1) (x ∘ Fin.castSucc) := by
  have hback := completeHomog_succ_deg q m x
  have hfront := completeHomog_succ_deg_front q m x
  linear_combination hfront - hback

/-- Norm bound for `completeHomog` on `ℂ`: if `‖x j‖ ≤ M` for all `j`, then
`‖h_m(x₀, …, x_q)‖ ≤ C(m + q, q) · M^m`. -/
theorem norm_completeHomog_le (q m : ℕ) (x : Fin (q + 1) → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ j, ‖x j‖ ≤ M) :
    ‖completeHomog q m x‖ ≤ ((m + q).choose q : ℝ) * M ^ m := by
  induction q generalizing m with
  | zero =>
    simp only [completeHomog_zero_idx, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
      norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hx 0) m
  | succ q ih =>
    rw [completeHomog_succ_idx]
    calc
      ‖∑ k ∈ Finset.range (m + 1),
          (x (Fin.last (q + 1))) ^ (m - k) * completeHomog q k (x ∘ Fin.castSucc)‖
        ≤ ∑ k ∈ Finset.range (m + 1),
            ‖(x (Fin.last (q + 1))) ^ (m - k) * completeHomog q k (x ∘ Fin.castSucc)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (m + 1), ((k + q).choose q : ℝ) * M ^ m := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [norm_mul, norm_pow]
          have h1 : ‖x (Fin.last (q + 1))‖ ^ (m - k) ≤ M ^ (m - k) :=
            pow_le_pow_left₀ (norm_nonneg _) (hx (Fin.last (q + 1))) (m - k)
          have h2 : ‖completeHomog q k (x ∘ Fin.castSucc)‖ ≤ ((k + q).choose q : ℝ) * M ^ k :=
            ih k (x ∘ Fin.castSucc) (fun j ↦ hx j.castSucc)
          calc
            ‖x (Fin.last (q + 1))‖ ^ (m - k) * ‖completeHomog q k (x ∘ Fin.castSucc)‖
              ≤ M ^ (m - k) * (((k + q).choose q : ℝ) * M ^ k) :=
                mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg hM _)
            _ = ((k + q).choose q : ℝ) * (M ^ (m - k) * M ^ k) := by ring
            _ = ((k + q).choose q : ℝ) * M ^ m := by rw [← pow_add, Nat.sub_add_cancel hkm]
      _ = ((m + (q + 1)).choose (q + 1) : ℝ) * M ^ m := by
          rw [← Finset.sum_mul]
          congr 1
          have h := Nat.sum_range_add_choose m q
          have h' :
              ∑ k ∈ Finset.range (m + 1), (k + q).choose q = (m + (q + 1)).choose (q + 1) := by
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
          exact_mod_cast h'

/-- Prefix slice `(x₀, …, x_m)` of a tuple `x : Fin (q + 1) → R` for `m ≤ q`. -/
def slicePrefix {R : Type*} {q : ℕ} (x : Fin (q + 1) → R) {m : ℕ} (hm : m ≤ q) :
    Fin (m + 1) → R :=
  fun j ↦ x ⟨j.1, by omega⟩

/-- Evaluation of `slicePrefix`. -/
@[simp]
theorem slicePrefix_apply {R : Type*} {q : ℕ} (x : Fin (q + 1) → R) {m : ℕ} (hm : m ≤ q)
    (j : Fin (m + 1)) :
    slicePrefix x hm j = x ⟨j.1, by omega⟩ := by
  rfl

/-- Suffix slice `(x_m, …, x_q)` of a tuple `x : Fin (q + 1) → R` for `m ≤ q`. -/
def sliceSuffix {R : Type*} {q : ℕ} (x : Fin (q + 1) → R) {m : ℕ} (hm : m ≤ q) :
    Fin (q - m + 1) → R :=
  fun j ↦ x ⟨m + j.1, by omega⟩

/-- Evaluation of `sliceSuffix`. -/
@[simp]
theorem sliceSuffix_apply {R : Type*} {q : ℕ} (x : Fin (q + 1) → R) {m : ℕ} (hm : m ≤ q)
    (j : Fin (q - m + 1)) :
    sliceSuffix x hm j = x ⟨m + j.1, by omega⟩ := by
  rfl

/-- Combinatorial stars-and-bars convolution identity for `completeHomog`, yielding the Leibniz
rule for exponential divided differences: for `q ≤ r + s`,
`∑_{m : m ≤ q, m ≤ r, q - m ≤ s} h_{r - m}(x₀..x_m) · h_{s - (q - m)}(x_m..x_q) = h_{r+s-q}(x)`. -/
theorem sum_completeHomog_mul_completeHomog {R : Type*} [CommSemiring R] :
    ∀ (q r s : ℕ) (x : Fin (q + 1) → R), q ≤ r + s →
      ∑ m : Fin (q + 1),
        (if m.1 ≤ r ∧ q - m.1 ≤ s then
          completeHomog m.1 (r - m.1) (slicePrefix x (Nat.le_of_lt_succ m.2)) *
            completeHomog (q - m.1) (s - (q - m.1)) (sliceSuffix x (Nat.le_of_lt_succ m.2))
        else 0) =
      completeHomog q (r + s - q) x := by
  intro q
  induction q with
  | zero =>
    intro r s x _
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, Nat.zero_le, Nat.sub_zero, and_self, ↓reduceIte,
      completeHomog_zero_idx, slicePrefix, sliceSuffix, Nat.add_zero]
    exact (pow_add (x 0) r s).symm
  | succ q ih =>
    intro r s x hqrs
    rw [Fin.sum_univ_castSucc]
    have hlast_term :
        (if (Fin.last (q + 1)).1 ≤ r ∧ q + 1 - (Fin.last (q + 1)).1 ≤ s then
          completeHomog (Fin.last (q + 1)).1 (r - (Fin.last (q + 1)).1)
            (slicePrefix x (Nat.le_of_lt_succ (Fin.last (q + 1)).2)) *
            completeHomog (q + 1 - (Fin.last (q + 1)).1) (s - (q + 1 - (Fin.last (q + 1)).1))
              (sliceSuffix x (Nat.le_of_lt_succ (Fin.last (q + 1)).2))
        else 0) =
        if q + 1 ≤ r then
          ∑ j ∈ Finset.range (r - q),
            (x (Fin.last (q + 1))) ^ (s + (r - (q + 1) - j)) *
              completeHomog q j (x ∘ Fin.castSucc)
        else 0 := by
      simp only [Fin.val_last, Nat.sub_self, Nat.zero_le, and_true, Nat.sub_zero]
      split_ifs with hr
      · have hpref : slicePrefix x (le_refl (q + 1)) = x := by funext j; rfl
        have hsuf : completeHomog (q + 1 - (q + 1)) s
            (sliceSuffix x (Nat.le_of_lt_succ (Fin.last (q + 1)).2)) =
            (x (Fin.last (q + 1))) ^ s := by
          have hc := completeHomog_congr (m₁ := s) (m₂ := s) (Nat.sub_self (q + 1)) rfl
            (sliceSuffix x (Nat.le_of_lt_succ (Fin.last (q + 1)).2))
            (fun _ : Fin 1 ↦ x (Fin.last (q + 1)))
            (fun i ↦ by
              have hi : i.1 = 0 := by omega
              simp only [sliceSuffix, hi, Nat.add_zero]
              rfl)
          rw [hc, completeHomog_zero_idx]
        have hrg : r - q = (r - (q + 1)) + 1 := by omega
        rw [hpref, hsuf, completeHomog_succ_idx, Finset.sum_mul, hrg]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_add]
        ring
      · rfl
    have hcast_sum :
        ∑ m : Fin (q + 1),
          (if (m.castSucc : Fin (q + 2)).1 ≤ r ∧
              q + 1 - (m.castSucc : Fin (q + 2)).1 ≤ s then
            completeHomog (m.castSucc : Fin (q + 2)).1 (r - (m.castSucc : Fin (q + 2)).1)
              (slicePrefix x (Nat.le_of_lt_succ (m.castSucc : Fin (q + 2)).2)) *
            completeHomog (q + 1 - (m.castSucc : Fin (q + 2)).1)
              (s - (q + 1 - (m.castSucc : Fin (q + 2)).1))
              (sliceSuffix x (Nat.le_of_lt_succ (m.castSucc : Fin (q + 2)).2))
          else 0) =
        ∑ j ∈ Finset.range (min s (r + s - q)),
          (x (Fin.last (q + 1))) ^ j *
            completeHomog q (r + s - (q + 1) - j) (x ∘ Fin.castSucc) := by
      let x' : Fin (q + 1) → R := x ∘ Fin.castSucc
      have hterm_expand : ∀ m : Fin (q + 1),
          (if m.1 ≤ r ∧ q + 1 - m.1 ≤ s then
            completeHomog m.1 (r - m.1) (slicePrefix x (Nat.le_of_lt_succ m.castSucc.2)) *
              completeHomog (q + 1 - m.1) (s - (q + 1 - m.1))
                (sliceSuffix x (Nat.le_of_lt_succ m.castSucc.2))
          else 0) =
          ∑ j ∈ Finset.range (min s (r + s - q)),
            (x (Fin.last (q + 1))) ^ j *
              (if m.1 ≤ r ∧ q - m.1 ≤ s - 1 - j then
                completeHomog m.1 (r - m.1) (slicePrefix x' (Nat.le_of_lt_succ m.2)) *
                  completeHomog (q - m.1) ((s - 1 - j) - (q - m.1))
                    (sliceSuffix x' (Nat.le_of_lt_succ m.2))
              else 0) := by
        intro m
        have hmq : m.1 ≤ q := Nat.le_of_lt_succ m.2
        have hsub : q + 1 - m.1 = (q - m.1) + 1 := by omega
        have hpref_eq : slicePrefix x (Nat.le_of_lt_succ m.castSucc.2) =
            slicePrefix x' (Nat.le_of_lt_succ m.2) := by
          funext i; rfl
        split_ifs with hcond
        · rcases hcond with ⟨hmr, hms⟩
          have hsuf_expand :
              completeHomog (q + 1 - m.1) (s - (q + 1 - m.1))
                (sliceSuffix x (Nat.le_of_lt_succ m.castSucc.2)) =
              ∑ j ∈ Finset.range (s - (q + 1 - m.1) + 1),
                (x (Fin.last (q + 1))) ^ j *
                  completeHomog (q - m.1) (s - (q + 1 - m.1) - j)
                    (sliceSuffix x' (Nat.le_of_lt_succ m.2)) := by
            have hcast_eq :
                completeHomog (q + 1 - m.1) (s - (q + 1 - m.1))
                  (sliceSuffix x (Nat.le_of_lt_succ m.castSucc.2)) =
                completeHomog ((q - m.1) + 1) (s - ((q - m.1) + 1))
                  (fun i : Fin ((q - m.1) + 2) ↦ x ⟨m.1 + i.1, by omega⟩) :=
              completeHomog_congr hsub (by rw [hsub]) _ _ fun i ↦ rfl
            have heq_rec :
                completeHomog ((q - m.1) + 1) (s - ((q - m.1) + 1))
                  (fun i : Fin ((q - m.1) + 2) ↦ x ⟨m.1 + i.1, by omega⟩) =
                ∑ k ∈ Finset.range (s - ((q - m.1) + 1) + 1),
                  (x (Fin.last (q + 1))) ^ (s - ((q - m.1) + 1) - k) *
                    completeHomog (q - m.1) k (sliceSuffix x' (Nat.le_of_lt_succ m.2)) := by
              rw [completeHomog_succ_idx]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hlast' : (⟨m.1 + (Fin.last ((q - m.1) + 1)).1, by omega⟩ : Fin (q + 2)) =
                  Fin.last (q + 1) := by
                ext; simp only [Fin.val_last]; omega
              have hcomp' : (fun i : Fin ((q - m.1) + 2) ↦ x ⟨m.1 + i.1, by omega⟩) ∘
                  Fin.castSucc = sliceSuffix x' (Nat.le_of_lt_succ m.2) := by
                funext i; rfl
              rw [hlast', hcomp']
            rw [hcast_eq, heq_rec]
            let M := s - ((q - m.1) + 1)
            have hM : s - (q + 1 - m.1) = M := by omega
            rw [hM, ← Finset.sum_range_reflect
              (fun j ↦ (x (Fin.last (q + 1))) ^ j *
                completeHomog (q - m.1) (M - j) (sliceSuffix x' (Nat.le_of_lt_succ m.2)))
              (M + 1)]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have h1 : M + 1 - 1 - k = M - k := by omega
            have h2 : M - (M - k) = k := by omega
            rw [h1, h2]
          rw [hpref_eq, hsuf_expand, Finset.mul_sum]
          have hsub_range : Finset.range (s - (q + 1 - m.1) + 1) ⊆
              Finset.range (min s (r + s - q)) := by
            intro j hj
            rw [Finset.mem_range] at hj ⊢
            omega
          rw [← Finset.sum_subset hsub_range]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            have hcond1 : m.1 ≤ r := by omega
            have hcond2 : q - m.1 ≤ s - 1 - j := by omega
            have hidx : (s - 1 - j) - (q - m.1) = s - (q + 1 - m.1) - j := by omega
            simp only [hcond1, hcond2, and_self, ↓reduceIte, hidx]
            ring
          · intro j hj hnot
            rw [Finset.mem_range] at hj hnot
            have hcond' : ¬ (m.1 ≤ r ∧ q - m.1 ≤ s - 1 - j) := by omega
            simp only [hcond', ↓reduceIte, mul_zero]
        · symm
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hcond' : ¬ (m.1 ≤ r ∧ q - m.1 ≤ s - 1 - j) := by omega
          simp only [hcond', ↓reduceIte, mul_zero]
      calc
        ∑ m : Fin (q + 1),
            (if (m.castSucc : Fin (q + 2)).1 ≤ r ∧
                q + 1 - (m.castSucc : Fin (q + 2)).1 ≤ s then
              completeHomog (m.castSucc : Fin (q + 2)).1 (r - (m.castSucc : Fin (q + 2)).1)
                (slicePrefix x (Nat.le_of_lt_succ (m.castSucc : Fin (q + 2)).2)) *
              completeHomog (q + 1 - (m.castSucc : Fin (q + 2)).1)
                (s - (q + 1 - (m.castSucc : Fin (q + 2)).1))
                (sliceSuffix x (Nat.le_of_lt_succ (m.castSucc : Fin (q + 2)).2))
            else 0)
          = ∑ m : Fin (q + 1), ∑ j ∈ Finset.range (min s (r + s - q)),
              (x (Fin.last (q + 1))) ^ j *
                (if m.1 ≤ r ∧ q - m.1 ≤ s - 1 - j then
                  completeHomog m.1 (r - m.1) (slicePrefix x' (Nat.le_of_lt_succ m.2)) *
                    completeHomog (q - m.1) ((s - 1 - j) - (q - m.1))
                      (sliceSuffix x' (Nat.le_of_lt_succ m.2))
                else 0) := Finset.sum_congr rfl fun m _ ↦ hterm_expand m
        _ = ∑ j ∈ Finset.range (min s (r + s - q)),
              (x (Fin.last (q + 1))) ^ j *
                ∑ m : Fin (q + 1),
                  (if m.1 ≤ r ∧ q - m.1 ≤ s - 1 - j then
                    completeHomog m.1 (r - m.1) (slicePrefix x' (Nat.le_of_lt_succ m.2)) *
                      completeHomog (q - m.1) ((s - 1 - j) - (q - m.1))
                        (sliceSuffix x' (Nat.le_of_lt_succ m.2))
                  else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ j ∈ Finset.range (min s (r + s - q)),
              (x (Fin.last (q + 1))) ^ j *
                completeHomog q (r + s - (q + 1) - j) (x ∘ Fin.castSucc) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            have hle : q ≤ r + (s - 1 - j) := by omega
            have heq := ih r (s - 1 - j) x' hle
            have hidx : r + (s - 1 - j) - q = r + s - (q + 1) - j := by omega
            rw [heq, hidx]
    rw [hcast_sum, hlast_term, completeHomog_succ_idx]
    have htotal : r + s - (q + 1) + 1 = r + s - q := by omega
    rw [htotal]
    let N := r + s - (q + 1)
    have hN : r + s - q = N + 1 := by omega
    rw [hN]
    have hrhs_rev :
        ∑ k ∈ Finset.range (N + 1),
          (x (Fin.last (q + 1))) ^ (N - k) * completeHomog q k (x ∘ Fin.castSucc) =
        ∑ j ∈ Finset.range (N + 1),
          (x (Fin.last (q + 1))) ^ j * completeHomog q (N - j) (x ∘ Fin.castSucc) := by
      rw [← Finset.sum_range_reflect
        (fun j ↦ (x (Fin.last (q + 1))) ^ j * completeHomog q (N - j) (x ∘ Fin.castSucc)) (N + 1)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 : N + 1 - 1 - k = N - k := by omega
      have h2 : N - (N - k) = k := by omega
      rw [h1, h2]
    rw [hrhs_rev]
    by_cases hr : q + 1 ≤ r
    · simp only [hr, ↓reduceIte]
      have hmin : min s (N + 1) = s := by omega
      have hsplit : N + 1 = s + (r - q) := by omega
      rw [hmin, hsplit, Finset.sum_range_add]
      congr 1
      rw [← Finset.sum_range_reflect
        (fun j ↦ (x (Fin.last (q + 1))) ^ (s + (r - (q + 1) - j)) *
          completeHomog q j (x ∘ Fin.castSucc)) (r - q)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have h1 : r - q - 1 - j = r - (q + 1) - j := by omega
      have h2 : r - (q + 1) - (r - (q + 1) - j) = j := by omega
      have h3 : N - (s + j) = r - (q + 1) - j := by omega
      rw [h1, h2, h3]
    · simp only [hr, ↓reduceIte, add_zero]
      have hmin : min s (N + 1) = N + 1 := by omega
      rw [hmin]

/-! ### Bridge to `PaperLib`'s `Lagrange.dividedDiff` (Appendix A.1) -/

/-- Recursive formula for `Lagrange.dividedDiff` on pairwise distinct nodes (Appendix A.1,
Eq. (31)). -/
theorem lagrangeDividedDiff_recurrence {F : Type*} [Field F] {q : ℕ}
    {x : Fin (q + 2) → F} (hx : Function.Injective x) (f : F → F) :
    Lagrange.dividedDiff x f =
      (Lagrange.dividedDiff (x ∘ Fin.succ) f -
        Lagrange.dividedDiff (x ∘ Fin.castSucc) f) /
        (x (Fin.last (q + 1)) - x 0) := by
  have hne : x (Fin.last (q + 1)) - x 0 ≠ 0 :=
    sub_ne_zero.mpr (hx.ne (by simp [Fin.ext_iff]))
  rw [eq_div_iff hne]
  simp only [Lagrange.dividedDiff_apply, Function.comp_apply]
  rw [Fin.sum_univ_succ (f := fun i : Fin (q + 2) ↦
    f (x i) * ∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹)]
  rw [Fin.sum_univ_castSucc (f := fun i : Fin (q + 1) ↦
    f (x i.succ) * ∏ j ∈ Finset.univ.erase i.succ, (x i.succ - x j)⁻¹)]
  rw [Fin.sum_univ_castSucc (f := fun i : Fin (q + 1) ↦
    f (x i.succ) * ∏ j ∈ Finset.univ.erase i, (x i.succ - x j.succ)⁻¹)]
  rw [Fin.sum_univ_succ (f := fun i : Fin (q + 1) ↦
    f (x i.castSucc) * ∏ j ∈ Finset.univ.erase i, (x i.castSucc - x j.castSucc)⁻¹)]
  have h0 :
      (f (x 0) * ∏ j ∈ Finset.univ.erase (0 : Fin (q + 2)), (x 0 - x j)⁻¹) *
        (x (Fin.last (q + 1)) - x 0) =
      -(f (x 0) * ∏ j ∈ Finset.univ.erase (0 : Fin (q + 1)), (x 0 - x j.castSucc)⁻¹) := by
    have hmem : Fin.last (q + 1) ∈ (Finset.univ : Finset (Fin (q + 2))).erase 0 := by
      simp [Fin.ext_iff]
    rw [← Finset.mul_prod_erase _ _ hmem]
    have hprod_eq :
        ∏ j ∈ ((Finset.univ : Finset (Fin (q + 2))).erase 0).erase (Fin.last (q + 1)),
          (x 0 - x j)⁻¹ =
        ∏ j ∈ (Finset.univ : Finset (Fin (q + 1))).erase 0, (x 0 - x j.castSucc)⁻¹ := by
      refine Finset.prod_bij (fun j hj ↦ j.castPred (Finset.mem_erase.mp hj).1) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
        intro h0'
        apply hj.2
        ext
        simpa [Fin.coe_castPred] using congrArg Fin.val h0'
      · intro j₁ hj₁ j₂ hj₂ heq
        ext
        simpa [Fin.coe_castPred] using congrArg Fin.val heq
      · intro j hj
        refine ⟨j.castSucc, ?_, by ext; simp⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
        exact ⟨Fin.castSucc_ne_last j, fun h ↦ hj (by ext; simpa using congrArg Fin.val h)⟩
      · intro j hj
        simp [Fin.castSucc_castPred]
    rw [hprod_eq]
    have hcancel : (x 0 - x (Fin.last (q + 1)))⁻¹ * (x (Fin.last (q + 1)) - x 0) = -1 := by
      have hneg : x 0 - x (Fin.last (q + 1)) = -(x (Fin.last (q + 1)) - x 0) := by ring
      rw [hneg, inv_neg, neg_mul, inv_mul_cancel₀ hne]
    calc
      (f (x 0) * ((x 0 - x (Fin.last (q + 1)))⁻¹ *
          ∏ j ∈ Finset.univ.erase (0 : Fin (q + 1)), (x 0 - x j.castSucc)⁻¹)) *
          (x (Fin.last (q + 1)) - x 0)
        = f (x 0) * (∏ j ∈ Finset.univ.erase (0 : Fin (q + 1)), (x 0 - x j.castSucc)⁻¹) *
            ((x 0 - x (Fin.last (q + 1)))⁻¹ * (x (Fin.last (q + 1)) - x 0)) := by ring
      _ = -(f (x 0) * ∏ j ∈ Finset.univ.erase (0 : Fin (q + 1)), (x 0 - x j.castSucc)⁻¹) := by
          rw [hcancel]; ring
  have hlast :
      (f (x (Fin.last (q + 1))) *
          ∏ j ∈ Finset.univ.erase (Fin.last (q + 1)), (x (Fin.last (q + 1)) - x j)⁻¹) *
        (x (Fin.last (q + 1)) - x 0) =
      f (x (Fin.last (q + 1))) *
        ∏ j ∈ Finset.univ.erase (Fin.last q), (x (Fin.last (q + 1)) - x j.succ)⁻¹ := by
    have hmem : (0 : Fin (q + 2)) ∈ (Finset.univ : Finset (Fin (q + 2))).erase (Fin.last (q + 1)) :=
      by simp [Fin.ext_iff]
    rw [← Finset.mul_prod_erase _ _ hmem]
    have hprod_eq :
        ∏ j ∈ ((Finset.univ : Finset (Fin (q + 2))).erase (Fin.last (q + 1))).erase 0,
          (x (Fin.last (q + 1)) - x j)⁻¹ =
        ∏ j ∈ (Finset.univ : Finset (Fin (q + 1))).erase (Fin.last q),
          (x (Fin.last (q + 1)) - x j.succ)⁻¹ := by
      refine Finset.prod_bij (fun j hj ↦ j.pred (Finset.mem_erase.mp hj).1) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
        intro hlast'
        apply hj.2
        ext
        have h1 : j.1 - 1 = q := by simpa [Fin.val_pred, Fin.val_last] using congrArg Fin.val hlast'
        have hpos : 0 < j.1 := Nat.pos_of_ne_zero (fun h ↦ hj.1 (Fin.ext h))
        simp only [Fin.val_last]
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        ext
        have h1 : 0 < j₁.1 := Nat.pos_of_ne_zero (fun h ↦ (Finset.mem_erase.mp hj₁).1 (Fin.ext h))
        have h2 : 0 < j₂.1 := Nat.pos_of_ne_zero (fun h ↦ (Finset.mem_erase.mp hj₂).1 (Fin.ext h))
        have hv : j₁.1 - 1 = j₂.1 - 1 := by simpa [Fin.val_pred] using congrArg Fin.val heq
        omega
      · intro j hj
        refine ⟨j.succ, ?_, by ext; simp⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
        exact ⟨Fin.succ_ne_zero j, fun h ↦ hj (by ext; simpa [Fin.ext_iff] using h)⟩
      · intro j hj
        simp [Fin.succ_pred]
    rw [hprod_eq]
    calc
      (f (x (Fin.last (q + 1))) * ((x (Fin.last (q + 1)) - x 0)⁻¹ *
          ∏ j ∈ Finset.univ.erase (Fin.last q), (x (Fin.last (q + 1)) - x j.succ)⁻¹)) *
          (x (Fin.last (q + 1)) - x 0)
        = f (x (Fin.last (q + 1))) *
            (∏ j ∈ Finset.univ.erase (Fin.last q), (x (Fin.last (q + 1)) - x j.succ)⁻¹) *
            ((x (Fin.last (q + 1)) - x 0)⁻¹ * (x (Fin.last (q + 1)) - x 0)) := by ring
      _ = f (x (Fin.last (q + 1))) *
            ∏ j ∈ Finset.univ.erase (Fin.last q), (x (Fin.last (q + 1)) - x j.succ)⁻¹ := by
          rw [inv_mul_cancel₀ hne, mul_one]
  have hmid : ∀ i : Fin q,
      (f (x i.castSucc.succ) *
          ∏ j ∈ Finset.univ.erase i.castSucc.succ, (x i.castSucc.succ - x j)⁻¹) *
        (x (Fin.last (q + 1)) - x 0) =
      f (x i.castSucc.succ) *
        ∏ j ∈ Finset.univ.erase i.castSucc, (x i.castSucc.succ - x j.succ)⁻¹ -
      f (x i.succ.castSucc) *
        ∏ j ∈ Finset.univ.erase i.succ, (x i.succ.castSucc - x j.castSucc)⁻¹ := by
    intro i
    have hi_eq : i.castSucc.succ = i.succ.castSucc := rfl
    have h0_mem : (0 : Fin (q + 2)) ∈ (Finset.univ : Finset (Fin (q + 2))).erase i.castSucc.succ :=
      by simp [Fin.ext_iff]
    have hlast_mem : Fin.last (q + 1) ∈
        ((Finset.univ : Finset (Fin (q + 2))).erase i.castSucc.succ).erase 0 := by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, Fin.val_last,
        Fin.val_zero, Fin.val_succ, Fin.val_castSucc]
      omega
    have hprod_split :
        ∏ j ∈ Finset.univ.erase i.castSucc.succ, (x i.castSucc.succ - x j)⁻¹ =
        (x i.castSucc.succ - x 0)⁻¹ * ((x i.castSucc.succ - x (Fin.last (q + 1)))⁻¹ *
          ∏ j ∈ (((Finset.univ : Finset (Fin (q + 2))).erase i.castSucc.succ).erase 0).erase
              (Fin.last (q + 1)), (x i.castSucc.succ - x j)⁻¹) := by
      rw [← Finset.mul_prod_erase _ _ h0_mem, ← Finset.mul_prod_erase _ _ hlast_mem]
    have hprod_succ :
        ∏ j ∈ Finset.univ.erase i.castSucc, (x i.castSucc.succ - x j.succ)⁻¹ =
        (x i.castSucc.succ - x (Fin.last (q + 1)))⁻¹ *
          ∏ j ∈ (((Finset.univ : Finset (Fin (q + 2))).erase i.castSucc.succ).erase 0).erase
              (Fin.last (q + 1)), (x i.castSucc.succ - x j)⁻¹ := by
      have hml : Fin.last q ∈ (Finset.univ : Finset (Fin (q + 1))).erase i.castSucc := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, Fin.val_last,
          Fin.val_castSucc]
        omega
      rw [← Finset.mul_prod_erase _ _ hml]
      congr 1
      refine Finset.prod_bij (fun j _ ↦ j.succ) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, Fin.val_last,
          Fin.val_zero, Fin.val_succ, Fin.val_castSucc] at hj ⊢
        omega
      · intro j₁ _ j₂ _ heq; exact Fin.succ_injective _ heq
      · intro j hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
        refine ⟨j.pred hj.2.1, ?_, Fin.succ_pred j hj.2.1⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, Fin.val_pred,
          Fin.val_last, Fin.val_castSucc]
        have h1 : j.1 ≠ q + 1 := fun h ↦ hj.1 (Fin.ext h)
        have h2 : j.1 ≠ 0 := fun h ↦ hj.2.1 (Fin.ext h)
        have h3 : j.1 ≠ i.1 + 1 := fun h ↦ hj.2.2 (Fin.ext h)
        omega
      · intro j _; rfl
    have hprod_cast :
        ∏ j ∈ Finset.univ.erase i.succ, (x i.succ.castSucc - x j.castSucc)⁻¹ =
        (x i.castSucc.succ - x 0)⁻¹ *
          ∏ j ∈ (((Finset.univ : Finset (Fin (q + 2))).erase i.castSucc.succ).erase 0).erase
              (Fin.last (q + 1)), (x i.castSucc.succ - x j)⁻¹ := by
      have hm0 : (0 : Fin (q + 1)) ∈ (Finset.univ : Finset (Fin (q + 1))).erase i.succ := by
        simp [Fin.ext_iff]
      rw [← Finset.mul_prod_erase _ _ hm0, ← hi_eq]
      congr 1
      refine Finset.prod_bij (fun j _ ↦ j.castSucc) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, Fin.val_last,
          Fin.val_zero, Fin.val_succ, Fin.val_castSucc] at hj ⊢
        omega
      · intro j₁ _ j₂ _ heq; exact Fin.castSucc_injective _ heq
      · intro j hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
        refine ⟨j.castPred hj.1, ?_, Fin.castSucc_castPred j hj.1⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff,
          Fin.coe_castPred, Fin.val_zero, Fin.val_succ]
        have h2 : j.1 ≠ 0 := fun h ↦ hj.2.1 (Fin.ext h)
        have h3 : j.1 ≠ i.1 + 1 := fun h ↦ hj.2.2 (Fin.ext h)
        omega
      · intro j _; rfl
    have hne0 : x i.castSucc.succ - x 0 ≠ 0 :=
      sub_ne_zero.mpr (hx.ne (by simp [Fin.ext_iff]))
    have hnel : x i.castSucc.succ - x (Fin.last (q + 1)) ≠ 0 :=
      sub_ne_zero.mpr (hx.ne (by simp [Fin.ext_iff]; omega))
    have hfrac :
        (x i.castSucc.succ - x 0)⁻¹ * (x i.castSucc.succ - x (Fin.last (q + 1)))⁻¹ *
          (x (Fin.last (q + 1)) - x 0) =
        (x i.castSucc.succ - x (Fin.last (q + 1)))⁻¹ - (x i.castSucc.succ - x 0)⁻¹ := by
      field_simp [hne0, hnel]
      ring
    rw [hprod_split, hprod_succ, hprod_cast, ← hi_eq]
    set P := ∏ j ∈ (((Finset.univ : Finset (Fin (q + 2))).erase i.castSucc.succ).erase 0).erase
      (Fin.last (q + 1)), (x i.castSucc.succ - x j)⁻¹
    calc
      (f (x i.castSucc.succ) *
          ((x i.castSucc.succ - x 0)⁻¹ * ((x i.castSucc.succ - x (Fin.last (q + 1)))⁻¹ * P))) *
          (x (Fin.last (q + 1)) - x 0)
        = f (x i.castSucc.succ) * P *
            ((x i.castSucc.succ - x 0)⁻¹ * (x i.castSucc.succ - x (Fin.last (q + 1)))⁻¹ *
              (x (Fin.last (q + 1)) - x 0)) := by ring
      _ = f (x i.castSucc.succ) * P *
            ((x i.castSucc.succ - x (Fin.last (q + 1)))⁻¹ - (x i.castSucc.succ - x 0)⁻¹) := by
          rw [hfrac]
      _ = f (x i.castSucc.succ) * ((x i.castSucc.succ - x (Fin.last (q + 1)))⁻¹ * P) -
            f (x i.castSucc.succ) * ((x i.castSucc.succ - x 0)⁻¹ * P) := by ring
  have hlast_succ : (Fin.last q).succ = Fin.last (q + 1) := Fin.succ_last q
  have hzero_cast : (0 : Fin (q + 1)).castSucc = (0 : Fin (q + 2)) := rfl
  rw [hlast_succ, hzero_cast, add_mul, add_mul, Finset.sum_mul, h0, hlast,
    Finset.sum_congr rfl fun i _ ↦ hmid i, Finset.sum_sub_distrib]
  ring

/-- Divided difference of monomials `z ↦ z ^ n` on pairwise distinct nodes (Appendix A.1,
Eq. (34)): vanishes for `n < q`, equals `1` for `n = q`, and equals `completeHomog q (n - q) x`
for `n ≥ q`. -/
theorem lagrangeDividedDiff_pow {F : Type*} [Field F] :
    ∀ {q : ℕ} {x : Fin (q + 1) → F}, Function.Injective x → ∀ n : ℕ,
      Lagrange.dividedDiff x (fun z ↦ z ^ n) =
        if n < q then 0 else completeHomog q (n - q) x := by
  intro q
  induction q with
  | zero =>
    intro x _ n
    simp [Lagrange.dividedDiff_apply, completeHomog_zero_idx]
  | succ q ih =>
    intro x hx n
    have hne : x (Fin.last (q + 1)) - x 0 ≠ 0 :=
      sub_ne_zero.mpr (hx.ne (by simp [Fin.ext_iff]))
    rw [lagrangeDividedDiff_recurrence hx,
      ih (hx.comp (Fin.succ_injective _)) n,
      ih (hx.comp (Fin.castSucc_injective _)) n]
    by_cases hlt : n < q
    · have hlt' : n < q + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt']
    · by_cases heq : n = q
      · subst heq
        simp
      · have hnot1 : ¬ n < q := hlt
        have hnot2 : ¬ n < q + 1 := by omega
        simp only [hnot1, hnot2, ↓reduceIte]
        have hsub : n - q = (n - (q + 1)) + 1 := by omega
        rw [hsub, ← sub_mul_completeHomog q (n - (q + 1)) x, mul_div_cancel_left₀ _ hne]

/-! ### Exponential divided differences `e^{a [x₀, …, x_q]}` -/

/-- Absolute summability of the power series defining `expDividedDiff`. -/
theorem summable_norm_expDividedDiff_term (a : ℂ) {q : ℕ} (x : Fin (q + 1) → ℂ) :
    Summable fun m : ℕ ↦
      ‖(a ^ (q + m) / ((q + m).factorial : ℂ)) * completeHomog q m x‖ := by
  let M : ℝ := ∑ j : Fin (q + 1), ‖x j‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hx : ∀ j, ‖x j‖ ≤ M := fun j ↦
    Finset.single_le_sum (f := fun i ↦ ‖x i‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((Real.summable_pow_div_factorial (‖a‖ * M)).mul_left (‖a‖ ^ q / (q.factorial : ℝ)))
  rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
  have hch := norm_completeHomog_le q m x hM hx
  have hfac : ((m + q).choose q : ℝ) / ((q + m).factorial : ℝ) =
      1 / ((q.factorial : ℝ) * (m.factorial : ℝ)) := by
    have h1 : (m + q).choose q * q.factorial * m.factorial = (q + m).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left q m)
      simpa [Nat.add_comm, Nat.add_sub_cancel] using this
    have hq0 : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hqm0 : ((q + m).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (q + m))
    have h1r : ((m + q).choose q : ℝ) * (q.factorial : ℝ) * (m.factorial : ℝ) =
        ((q + m).factorial : ℝ) := by exact_mod_cast h1
    field_simp [hq0, hm0, hqm0]
    linarith
  calc
    ‖a‖ ^ (q + m) / ((q + m).factorial : ℝ) * ‖completeHomog q m x‖
      ≤ ‖a‖ ^ (q + m) / ((q + m).factorial : ℝ) * (((m + q).choose q : ℝ) * M ^ m) :=
        mul_le_mul_of_nonneg_left hch (by positivity)
    _ = ‖a‖ ^ q * (‖a‖ ^ m * M ^ m) *
          (((m + q).choose q : ℝ) / ((q + m).factorial : ℝ)) := by rw [pow_add]; ring
    _ = (‖a‖ ^ q / (q.factorial : ℝ)) * ((‖a‖ * M) ^ m / (m.factorial : ℝ)) := by
        rw [hfac, mul_pow]; ring

/-- Summability of the power series defining `expDividedDiff`. -/
theorem summable_expDividedDiff_term (a : ℂ) {q : ℕ} (x : Fin (q + 1) → ℂ) :
    Summable fun m : ℕ ↦
      (a ^ (q + m) / ((q + m).factorial : ℂ)) * completeHomog q m x :=
  Summable.of_norm (summable_norm_expDividedDiff_term a x)

/-- The exponential divided difference `e^{a [x₀, …, x_q]}` defined for arbitrary (including
repeated) complex nodes `x : Fin (q + 1) → ℂ` via the Taylor series of Eqs. (33)–(36) in
`arXiv:2006.02539`:
`expDividedDiff a x = ∑' m, (a ^ (q + m) / (q + m)!) * h_m(x₀, …, x_q)`. -/
noncomputable def expDividedDiff (a : ℂ) {q : ℕ} (x : Fin (q + 1) → ℂ) : ℂ :=
  ∑' m : ℕ, (a ^ (q + m) / ((q + m).factorial : ℂ)) * completeHomog q m x

/-- Series expansion of `expDividedDiff` in terms of complete homogeneous symmetric polynomials
(Appendix A.1, Eq. (36)). -/
theorem expDividedDiff_eq_tsum (a : ℂ) {q : ℕ} (x : Fin (q + 1) → ℂ) :
    expDividedDiff a x =
      ∑' m : ℕ, (a ^ (q + m) / ((q + m).factorial : ℂ)) * completeHomog q m x := by
  rfl

/-- Base case (`q = 0`): `e^{a [x₀]} = e^{a x₀}` (Appendix A.1, Eq. (32)). -/
@[simp]
theorem expDividedDiff_zero (a : ℂ) (x : Fin 1 → ℂ) :
    expDividedDiff a x = Complex.exp (a * x 0) := by
  rw [expDividedDiff, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  refine tsum_congr fun m ↦ ?_
  simp only [Nat.zero_add, completeHomog_zero_idx, mul_pow]
  ring

/-- Coincident-node evaluation: `e^{a [c, …, c]} = (a^q / q!) · e^{a c}` (Appendix A.1,
Eq. (30)). -/
theorem expDividedDiff_const (a : ℂ) (q : ℕ) (c : ℂ) :
    expDividedDiff a (fun _ : Fin (q + 1) ↦ c) =
      (a ^ q / (q.factorial : ℂ)) * Complex.exp (a * c) := by
  rw [expDividedDiff, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [completeHomog_const]
  have h1 : (m + q).choose q * q.factorial * m.factorial = (q + m).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left q m)
    simpa [Nat.add_comm, Nat.add_sub_cancel] using this
  have hq0 : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hqm0 : ((q + m).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (q + m))
  have h1c : ((m + q).choose q : ℂ) * (q.factorial : ℂ) * (m.factorial : ℂ) =
      ((q + m).factorial : ℂ) := by exact_mod_cast h1
  rw [pow_add, mul_pow]
  field_simp [hq0, hm0, hqm0]
  linear_combination (a ^ q * a ^ m * c ^ m) * h1c

/-- Permutation invariance of `expDividedDiff` (Appendix D, line 712). -/
theorem expDividedDiff_comp_equiv (a : ℂ) {q : ℕ} (x : Fin (q + 1) → ℂ)
    (e : Equiv.Perm (Fin (q + 1))) :
    expDividedDiff a (x ∘ e) = expDividedDiff a x := by
  unfold expDividedDiff
  refine tsum_congr fun m ↦ ?_
  rw [completeHomog_comp_equiv]

/-- Scaling homogeneity of `expDividedDiff` (Appendix F, Eq. (68)):
`c^q · e^{a [c x₀, …, c x_q]} = e^{(a c) [x₀, …, x_q]}`. -/
theorem pow_mul_expDividedDiff_smul (a c : ℂ) {q : ℕ} (x : Fin (q + 1) → ℂ) :
    c ^ q * expDividedDiff a (fun j ↦ c * x j) = expDividedDiff (a * c) x := by
  unfold expDividedDiff
  rw [← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [completeHomog_const_mul, mul_pow, pow_add c q m]
  ring

/-- Division form of scaling homogeneity for `c ≠ 0` (Appendix F, Eq. (68)). -/
theorem expDividedDiff_smul (a : ℂ) {c : ℂ} (hc : c ≠ 0) {q : ℕ} (x : Fin (q + 1) → ℂ) :
    expDividedDiff a (fun j ↦ c * x j) = expDividedDiff (a * c) x / c ^ q := by
  rw [eq_div_iff (pow_ne_zero q hc), mul_comm, pow_mul_expDividedDiff_smul]

/-- Unconditional difference recurrence for `expDividedDiff` (valid for repeated nodes too):
`(x_{q+1} - x₀) · e^{a [x₀, …, x_{q+1}]} = e^{a [x₁, …, x_{q+1}]} - e^{a [x₀, …, x_q]}`. -/
theorem sub_mul_expDividedDiff (a : ℂ) {q : ℕ} (x : Fin (q + 2) → ℂ) :
    (x (Fin.last (q + 1)) - x 0) * expDividedDiff a x =
      expDividedDiff a (x ∘ Fin.succ) - expDividedDiff a (x ∘ Fin.castSucc) := by
  have hs1 := summable_expDividedDiff_term a (x ∘ Fin.succ)
  have hs2 := summable_expDividedDiff_term a (x ∘ Fin.castSucc)
  unfold expDividedDiff
  rw [← tsum_mul_left, ← hs1.tsum_sub hs2]
  rw [(hs1.sub hs2).tsum_eq_zero_add]
  have hzero :
      (a ^ (q + 0) / ((q + 0).factorial : ℂ)) * completeHomog q 0 (x ∘ Fin.succ) -
        (a ^ (q + 0) / ((q + 0).factorial : ℂ)) * completeHomog q 0 (x ∘ Fin.castSucc) = 0 := by
    simp
  rw [hzero, zero_add]
  refine tsum_congr fun m ↦ ?_
  have hidx : q + 1 + m = q + (m + 1) := by omega
  rw [hidx, ← mul_sub, ← sub_mul_completeHomog q m x]
  ring

/-- Divided-difference recursion relation for `x_{q+1} ≠ x₀` (Appendix A.1, Eq. (31)). -/
theorem expDividedDiff_recurrence (a : ℂ) {q : ℕ} {x : Fin (q + 2) → ℂ}
    (hneq : x (Fin.last (q + 1)) ≠ x 0) :
    expDividedDiff a x =
      (expDividedDiff a (x ∘ Fin.succ) - expDividedDiff a (x ∘ Fin.castSucc)) /
        (x (Fin.last (q + 1)) - x 0) := by
  rw [eq_div_iff (sub_ne_zero.mpr hneq), mul_comm, sub_mul_expDividedDiff]

/-- Agreement of `expDividedDiff` with `PaperLib`'s `Lagrange.dividedDiff` on pairwise distinct
nodes (Appendix A.1, Eq. (29)). -/
theorem expDividedDiff_eq_lagrangeDividedDiff (a : ℂ) :
    ∀ {q : ℕ} {x : Fin (q + 1) → ℂ}, Function.Injective x →
      expDividedDiff a x = Lagrange.dividedDiff x (fun z ↦ Complex.exp (a * z)) := by
  intro q
  induction q with
  | zero =>
    intro x _
    simp [Lagrange.dividedDiff_apply]
  | succ q ih =>
    intro x hx
    have hneq : x (Fin.last (q + 1)) ≠ x 0 := hx.ne (by simp [Fin.ext_iff])
    rw [expDividedDiff_recurrence a hneq, lagrangeDividedDiff_recurrence hx,
      ih (hx.comp (Fin.succ_injective _)), ih (hx.comp (Fin.castSucc_injective _))]

/-- Taylor-series representation of `expDividedDiff` in terms of `Lagrange.dividedDiff` of powers
(Appendix A.1, Eq. (33)): `e^{a [x₀, …, x_q]} = ∑' n, (a^n / n!) * [x₀, …, x_q]^n`. -/
theorem expDividedDiff_eq_tsum_lagrangeDividedDiff_pow (a : ℂ) {q : ℕ}
    {x : Fin (q + 1) → ℂ} (hx : Function.Injective x) :
    expDividedDiff a x =
      ∑' n : ℕ, (a ^ n / (n.factorial : ℂ)) * Lagrange.dividedDiff x (fun z ↦ z ^ n) := by
  have hsum := summable_expDividedDiff_term a x
  have hshift :
      (∑' n : ℕ, (a ^ n / (n.factorial : ℂ)) * Lagrange.dividedDiff x (fun z ↦ z ^ n)) =
        ∑' m : ℕ, (a ^ (m + q) / ((m + q).factorial : ℂ)) *
          Lagrange.dividedDiff x (fun z ↦ z ^ (m + q)) := by
    have hs_full :
        Summable (fun n : ℕ ↦
          (a ^ n / (n.factorial : ℂ)) * Lagrange.dividedDiff x (fun z ↦ z ^ n)) := by
      rw [← summable_nat_add_iff q]
      refine hsum.congr fun m ↦ ?_
      rw [lagrangeDividedDiff_pow hx]
      have hnot : ¬ (m + q < q) := by omega
      rw [ite_eq_right (fun h ↦ (hnot h).elim), Nat.add_sub_cancel, Nat.add_comm]
    rw [← hs_full.sum_add_tsum_nat_add q]
    have hhead : ∑ n ∈ Finset.range q,
        (a ^ n / (n.factorial : ℂ)) * Lagrange.dividedDiff x (fun z ↦ z ^ n) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [lagrangeDividedDiff_pow hx]
      simp [Finset.mem_range.mp hn]
    rw [hhead, zero_add]
  rw [hshift, expDividedDiff]
  refine tsum_congr fun m ↦ ?_
  rw [lagrangeDividedDiff_pow hx]
  have hnot : ¬ (m + q < q) := by omega
  rw [ite_eq_right (fun h ↦ (hnot h).elim), Nat.add_sub_cancel, Nat.add_comm]

/-! ### Leibniz splitting rule (Appendix D, Eq. (57)) -/

/-- Leibniz time-splitting rule for `expDividedDiff` (Appendix D, Eq. (57)): for all `a₁ a₂ : ℂ`
and arbitrary (possibly repeated) nodes `x : Fin (q + 1) → ℂ`,
`e^{(a₁ + a₂) [x₀, …, x_q]} = ∑ m, e^{a₁ [x₀, …, x_m]} · e^{a₂ [x_m, …, x_q]}`. -/
theorem expDividedDiff_add (a₁ a₂ : ℂ) {q : ℕ} (x : Fin (q + 1) → ℂ) :
    expDividedDiff (a₁ + a₂) x =
      ∑ m : Fin (q + 1),
        expDividedDiff a₁ (slicePrefix x (Nat.le_of_lt_succ m.2)) *
          expDividedDiff a₂ (sliceSuffix x (Nat.le_of_lt_succ m.2)) := by
  let f : Fin (q + 1) → ℕ → ℂ := fun m r ↦
    if m.1 ≤ r then
      (a₁ ^ r / (r.factorial : ℂ)) *
        completeHomog m.1 (r - m.1) (slicePrefix x (Nat.le_of_lt_succ m.2))
    else 0
  let g : Fin (q + 1) → ℕ → ℂ := fun m s ↦
    if q - m.1 ≤ s then
      (a₂ ^ s / (s.factorial : ℂ)) *
        completeHomog (q - m.1) (s - (q - m.1)) (sliceSuffix x (Nat.le_of_lt_succ m.2))
    else 0
  have hf_sum : ∀ m : Fin (q + 1), Summable (fun r ↦ ‖f m r‖) := by
    intro m
    rw [← summable_nat_add_iff m.1]
    have hs := summable_norm_expDividedDiff_term a₁ (slicePrefix x (Nat.le_of_lt_succ m.2))
    refine hs.congr fun k ↦ ?_
    have hle : m.1 ≤ k + m.1 := Nat.le_add_left m.1 k
    simp only [f, hle, ↓reduceIte, Nat.add_sub_cancel, Nat.add_comm]
  have hg_sum : ∀ m : Fin (q + 1), Summable (fun s ↦ ‖g m s‖) := by
    intro m
    rw [← summable_nat_add_iff (q - m.1)]
    have hs := summable_norm_expDividedDiff_term a₂ (sliceSuffix x (Nat.le_of_lt_succ m.2))
    refine hs.congr fun k ↦ ?_
    have hle : q - m.1 ≤ k + (q - m.1) := Nat.le_add_left (q - m.1) k
    simp only [g, hle, ↓reduceIte, Nat.add_sub_cancel, Nat.add_comm]
  have hf_tsum : ∀ m : Fin (q + 1),
      ∑' r : ℕ, f m r = expDividedDiff a₁ (slicePrefix x (Nat.le_of_lt_succ m.2)) := by
    intro m
    have hs : Summable (f m) := Summable.of_norm (hf_sum m)
    rw [← hs.sum_add_tsum_nat_add m.1]
    have hhead : ∑ r ∈ Finset.range m.1, f m r = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        have hlt : ¬ (m.1 ≤ r) := by have := Finset.mem_range.mp hr; omega
        simp only [f, hlt, ↓reduceIte]
    rw [hhead, zero_add, expDividedDiff]
    refine tsum_congr fun k ↦ ?_
    have hle : m.1 ≤ k + m.1 := Nat.le_add_left m.1 k
    simp only [f, hle, ↓reduceIte, Nat.add_sub_cancel, Nat.add_comm]
  have hg_tsum : ∀ m : Fin (q + 1),
      ∑' s : ℕ, g m s = expDividedDiff a₂ (sliceSuffix x (Nat.le_of_lt_succ m.2)) := by
    intro m
    have hs : Summable (g m) := Summable.of_norm (hg_sum m)
    rw [← hs.sum_add_tsum_nat_add (q - m.1)]
    have hhead : ∑ s ∈ Finset.range (q - m.1), g m s = 0 :=
      Finset.sum_eq_zero fun s hs' ↦ by
        have hlt : ¬ (q - m.1 ≤ s) := by have := Finset.mem_range.mp hs'; omega
        simp only [g, hlt, ↓reduceIte]
    rw [hhead, zero_add, expDividedDiff]
    refine tsum_congr fun k ↦ ?_
    have hle : q - m.1 ≤ k + (q - m.1) := Nat.le_add_left (q - m.1) k
    simp only [g, hle, ↓reduceIte, Nat.add_sub_cancel, Nat.add_comm]
  have hprod : ∀ m : Fin (q + 1),
      expDividedDiff a₁ (slicePrefix x (Nat.le_of_lt_succ m.2)) *
        expDividedDiff a₂ (sliceSuffix x (Nat.le_of_lt_succ m.2)) =
      ∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n, f m p.1 * g m p.2 := by
    intro m
    rw [← hf_tsum m, ← hg_tsum m]
    exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hf_sum m) (hg_sum m)
  have hconv_sum : ∀ m : Fin (q + 1),
      Summable (fun n : ℕ ↦ ∑ p ∈ Finset.antidiagonal n, f m p.1 * g m p.2) := fun m ↦
    Summable.of_norm (summable_norm_sum_mul_antidiagonal_of_summable_norm (hf_sum m) (hg_sum m))
  rw [Finset.sum_congr rfl fun m _ ↦ hprod m, ← Summable.tsum_finsetSum fun m _ ↦ hconv_sum m]
  have hterm : ∀ n : ℕ,
      (∑ m : Fin (q + 1), ∑ p ∈ Finset.antidiagonal n, f m p.1 * g m p.2) =
        if q ≤ n then
          ((a₁ + a₂) ^ n / (n.factorial : ℂ)) * completeHomog q (n - q) x
        else 0 := by
    intro n
    rw [Finset.sum_comm]
    by_cases hqn : q ≤ n
    · simp only [hqn, ↓reduceIte]
      have hinner : ∀ p ∈ Finset.antidiagonal n,
          ∑ m : Fin (q + 1), f m p.1 * g m p.2 =
            ((a₁ ^ p.1 / (p.1.factorial : ℂ)) * (a₂ ^ p.2 / (p.2.factorial : ℂ))) *
              completeHomog q (n - q) x := by
        intro p hp
        have hp_sum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
        have hqle : q ≤ p.1 + p.2 := by omega
        calc
          ∑ m : Fin (q + 1), f m p.1 * g m p.2
            = ∑ m : Fin (q + 1),
                ((a₁ ^ p.1 / (p.1.factorial : ℂ)) * (a₂ ^ p.2 / (p.2.factorial : ℂ))) *
                  (if m.1 ≤ p.1 ∧ q - m.1 ≤ p.2 then
                    completeHomog m.1 (p.1 - m.1) (slicePrefix x (Nat.le_of_lt_succ m.2)) *
                      completeHomog (q - m.1) (p.2 - (q - m.1))
                        (sliceSuffix x (Nat.le_of_lt_succ m.2))
                  else 0) := by
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                simp only [f, g]
                by_cases h1 : m.1 ≤ p.1 <;> by_cases h2 : q - m.1 ≤ p.2 <;> simp [h1, h2]
                ring
          _ = ((a₁ ^ p.1 / (p.1.factorial : ℂ)) * (a₂ ^ p.2 / (p.2.factorial : ℂ))) *
                completeHomog q (n - q) x := by
                rw [← Finset.mul_sum, sum_completeHomog_mul_completeHomog q p.1 p.2 x hqle, hp_sum]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
      congr 1
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun r s ↦ (a₁ ^ r / (r.factorial : ℂ)) * (a₂ ^ s / (s.factorial : ℂ))) n,
        add_pow, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [← div_eq_mul_inv]
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have h1 : n.choose r * r.factorial * (n - r).factorial = n.factorial :=
        Nat.choose_mul_factorial_mul_factorial hrn
      have hr0 : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hnr0 : ((n - r).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - r))
      have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have h1c : (n.choose r : ℂ) * (r.factorial : ℂ) * ((n - r).factorial : ℂ) =
          (n.factorial : ℂ) := by exact_mod_cast h1
      field_simp [hr0, hnr0, hn0]
      linear_combination (a₁ ^ r * a₂ ^ (n - r)) * h1c.symm
    · simp only [hqn, ↓reduceIte]
      refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun m _ ↦ ?_
      have hp_sum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
      have hm_lt := m.2
      simp only [f, g]
      by_cases h1 : m.1 ≤ p.1
      · have h2 : ¬ (q - m.1 ≤ p.2) := by omega
        simp [h1, h2]
      · simp [h1]
  simp_rw [hterm]
  have hs_rhs : Summable (fun n : ℕ ↦
      if q ≤ n then ((a₁ + a₂) ^ n / (n.factorial : ℂ)) * completeHomog q (n - q) x else 0) := by
    rw [← summable_nat_add_iff q]
    refine (summable_expDividedDiff_term (a₁ + a₂) x).congr fun m ↦ ?_
    simp [Nat.add_comm]
  rw [← hs_rhs.sum_add_tsum_nat_add q]
  have hhead : ∑ n ∈ Finset.range q,
      (if q ≤ n then ((a₁ + a₂) ^ n / (n.factorial : ℂ)) * completeHomog q (n - q) x else 0) =
      0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      simp [show ¬ (q ≤ n) by have := Finset.mem_range.mp hn; omega]
  rw [hhead, zero_add, expDividedDiff]
  refine tsum_congr fun m ↦ ?_
  simp [Nat.add_comm]

/-! ### Normalized exponential divided differences -/

/-- Absolute summability of the series defining `normExpDividedDiff`. -/
theorem summable_norm_normExpDividedDiff_term (τ : ℝ) {q : ℕ} (x : Fin (q + 1) → ℝ) :
    Summable fun m : ℕ ↦
      ‖((q.factorial : ℂ) / ((q + m).factorial : ℂ)) *
        ((-Complex.I * (τ : ℂ)) ^ m * completeHomog q m (fun j ↦ (x j : ℂ)))‖ := by
  let M : ℝ := ∑ j : Fin (q + 1), |x j|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hx : ∀ j, ‖(x j : ℂ)‖ ≤ M := fun j ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun i ↦ |x i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (Real.summable_pow_div_factorial (|τ| * M))
  rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast, norm_mul, norm_pow,
    norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hch := norm_completeHomog_le q m (fun j ↦ (x j : ℂ)) hM hx
  have hfac : (q.factorial : ℝ) / ((q + m).factorial : ℝ) * ((m + q).choose q : ℝ) =
      1 / (m.factorial : ℝ) := by
    have h1 : (m + q).choose q * q.factorial * m.factorial = (q + m).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left q m)
      simpa [Nat.add_comm, Nat.add_sub_cancel] using this
    have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hqm0 : ((q + m).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (q + m))
    have h1r : ((m + q).choose q : ℝ) * (q.factorial : ℝ) * (m.factorial : ℝ) =
        ((q + m).factorial : ℝ) := by exact_mod_cast h1
    field_simp [hm0, hqm0]
    linarith
  calc
    (q.factorial : ℝ) / ((q + m).factorial : ℝ) *
        (|τ| ^ m * ‖completeHomog q m (fun j ↦ (x j : ℂ))‖)
      ≤ (q.factorial : ℝ) / ((q + m).factorial : ℝ) *
          (|τ| ^ m * (((m + q).choose q : ℝ) * M ^ m)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hch (pow_nonneg (abs_nonneg τ) m)) (by positivity)
    _ = ((q.factorial : ℝ) / ((q + m).factorial : ℝ) * ((m + q).choose q : ℝ)) *
          ((|τ| * M) ^ m) := by rw [mul_pow]; ring
    _ = (|τ| * M) ^ m / (m.factorial : ℝ) := by rw [hfac]; ring

/-- Summability of the series defining `normExpDividedDiff`. -/
theorem summable_normExpDividedDiff_term (τ : ℝ) {q : ℕ} (x : Fin (q + 1) → ℝ) :
    Summable fun m : ℕ ↦
      ((q.factorial : ℂ) / ((q + m).factorial : ℂ)) *
        ((-Complex.I * (τ : ℂ)) ^ m * completeHomog q m (fun j ↦ (x j : ℂ))) :=
  Summable.of_norm (summable_norm_normExpDividedDiff_term τ x)

/-- Normalized exponential divided difference
`e_{0q}(τ; x) = (q! / (-i τ)^q) · e^{-i τ [x₀, …, x_q]}`, extended smoothly to `τ = 0` via
its convergent power series (Appendix D, Eq. (59)). -/
noncomputable def normExpDividedDiff (τ : ℝ) {q : ℕ} (x : Fin (q + 1) → ℝ) : ℂ :=
  ∑' m : ℕ,
    ((q.factorial : ℂ) / ((q + m).factorial : ℂ)) *
      ((-Complex.I * (τ : ℂ)) ^ m * completeHomog q m (fun j ↦ (x j : ℂ)))

/-- Series expansion of `normExpDividedDiff`. -/
theorem normExpDividedDiff_eq_tsum (τ : ℝ) {q : ℕ} (x : Fin (q + 1) → ℝ) :
    normExpDividedDiff τ x =
      ∑' m : ℕ,
        ((q.factorial : ℂ) / ((q + m).factorial : ℂ)) *
          ((-Complex.I * (τ : ℂ)) ^ m * completeHomog q m (fun j ↦ (x j : ℂ))) := by
  rfl

/-- Relation between `expDividedDiff` and `normExpDividedDiff`:
`e^{-i τ [x₀, …, x_q]} = ((-i τ)^q / q!) · e_{0q}(τ; x)`. -/
theorem expDividedDiff_eq_mul_normExpDividedDiff (τ : ℝ) {q : ℕ} (x : Fin (q + 1) → ℝ) :
    expDividedDiff (-Complex.I * (τ : ℂ)) (fun j ↦ (x j : ℂ)) =
      ((-Complex.I * (τ : ℂ)) ^ q / (q.factorial : ℂ)) * normExpDividedDiff τ x := by
  unfold expDividedDiff normExpDividedDiff
  rw [← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hq0 : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  rw [pow_add]
  field_simp [hq0]

/-- Explicit division formula for `normExpDividedDiff` when `τ ≠ 0` (Appendix D, Eq. (59)). -/
theorem normExpDividedDiff_eq_div_expDividedDiff {τ : ℝ} (hτ : τ ≠ 0) {q : ℕ}
    (x : Fin (q + 1) → ℝ) :
    normExpDividedDiff τ x =
      ((q.factorial : ℂ) / (-Complex.I * (τ : ℂ)) ^ q) *
        expDividedDiff (-Complex.I * (τ : ℂ)) (fun j ↦ (x j : ℂ)) := by
  rw [expDividedDiff_eq_mul_normExpDividedDiff, ← mul_assoc]
  have hq0 : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have hτ0 : (-Complex.I * (τ : ℂ)) ^ q ≠ 0 :=
    pow_ne_zero q (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hτ))
  rw [div_mul_div_cancel₀ hτ0, div_self hq0, one_mul]

/-- Base case (`q = 0`): `e_{00}(τ; x₀) = e^{-i τ x₀}`. -/
@[simp]
theorem normExpDividedDiff_zero_idx (τ : ℝ) (x : Fin 1 → ℝ) :
    normExpDividedDiff τ x = Complex.exp (-Complex.I * (τ : ℂ) * (x 0 : ℂ)) := by
  have h := expDividedDiff_eq_mul_normExpDividedDiff τ x
  simp only [expDividedDiff_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul] at h
  exact h.symm

/-- At `τ = 0`, `normExpDividedDiff 0 x = 1`. -/
@[simp]
theorem normExpDividedDiff_zero_time {q : ℕ} (x : Fin (q + 1) → ℝ) :
    normExpDividedDiff 0 x = 1 := by
  unfold normExpDividedDiff
  rw [(summable_normExpDividedDiff_term 0 x).tsum_eq_zero_add]
  have htail :
      ∑' m : ℕ, ((q.factorial : ℂ) / ((q + (m + 1)).factorial : ℂ)) *
        ((-Complex.I * ((0 : ℝ) : ℂ)) ^ (m + 1) *
          completeHomog q (m + 1) (fun j ↦ (x j : ℂ))) = 0 := by
    simp
  have hq0 : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  rw [htail, add_zero]
  simp [div_self hq0]

/-- Coincident-node evaluation of `normExpDividedDiff`: `e_{0q}(τ; c, …, c) = e^{-i τ c}`
(Appendix D, line 736). -/
theorem normExpDividedDiff_const (τ : ℝ) (q : ℕ) (c : ℝ) :
    normExpDividedDiff τ (fun _ : Fin (q + 1) ↦ c) =
      Complex.exp (-Complex.I * (τ : ℂ) * (c : ℂ)) := by
  by_cases hτ : τ = 0
  · subst hτ; simp
  · rw [normExpDividedDiff_eq_div_expDividedDiff hτ, expDividedDiff_const, ← mul_assoc]
    have hq0 : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    have hτ0 : (-Complex.I * (τ : ℂ)) ^ q ≠ 0 :=
      pow_ne_zero q (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr hτ))
    rw [div_mul_div_cancel₀ hτ0, div_self hq0, one_mul]

/-- Permutation invariance of `normExpDividedDiff`. -/
theorem normExpDividedDiff_comp_equiv (τ : ℝ) {q : ℕ} (x : Fin (q + 1) → ℝ)
    (e : Equiv.Perm (Fin (q + 1))) :
    normExpDividedDiff τ (x ∘ e) = normExpDividedDiff τ x := by
  unfold normExpDividedDiff
  refine tsum_congr fun m ↦ ?_
  have hcomp : (fun j ↦ ((x ∘ e) j : ℂ)) = (fun j ↦ (x j : ℂ)) ∘ e := rfl
  rw [hcomp, completeHomog_comp_equiv]

end Papers.arxiv_2006_02539
