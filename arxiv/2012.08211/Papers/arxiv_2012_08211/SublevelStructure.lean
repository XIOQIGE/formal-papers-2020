module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Wright, "The H and J functionals in
   the theory of complete exponential sums", arXiv:2012.08211v1, https://arxiv.org/abs/2012.08211v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_08211.GaussNormHensel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.ComputeDegree

/-!
# Local Derivative-Root Structure of p-adic Polynomial Sublevel Sets

This module formalizes the pointwise local derivative-root structure theorem for $p$-adic
polynomial sublevel sets and records the two sharp boundary counterexamples for the unscaled
statement.

## Main declarations

* `Papers.«arxiv-2012.08211».one_le_inv_norm_factorial_padic`: $1 \le |n!|_p^{-1}$.
* `Papers.«arxiv-2012.08211».inv_norm_factorial_padic_eq_one_of_lt_prime`: for $n < p$,
  $|n!|_p^{-1} = 1$.
* `Papers.«arxiv-2012.08211».inv_norm_factorial_padic_le_factorial`: $|n!|_p^{-1} \le n!$ for all
  primes $p$.
* `Papers.«arxiv-2012.08211».exists_deriv_root_of_sublevel_general`: general-prime sublevel
  derivative-root theorem producing $z_* \in \mathbb{Z}_p$ and $j < \deg Q$ (with $j < k$ when
  $\lambda \le 1$) satisfying $Q^{(j)}(z_*) = 0$ and
  $|z - z_*|_p \le |(\deg Q)!|_p^{-2^{\deg Q}} p^{-L/k}$.
* `Papers.«arxiv-2012.08211».exists_deriv_root_of_sublevel_of_lt_prime`: large-prime
  ($\deg Q < p$) sublevel derivative-root theorem with exact radius $p^{-L/k}$.
* `Papers.«arxiv-2012.08211».exists_deriv_root_le_k_of_sublevel_of_lt_prime`: specialization under
  $\mathrm{padicGaussNorm}\ Q \le 1$ recovering $j \le k$.
* `Papers.«arxiv-2012.08211».not_exists_deriv_root_le_k_sublevel_five`: counterexample on
  $\mathbb{Q}_5[X]$ showing that when $\lambda > 1$, the derivative order $j$ need not satisfy
  $j \le k$.
* `Papers.«arxiv-2012.08211».not_exists_deriv_root_exact_radius_two`: counterexample on
  $\mathbb{Q}_2[X]$ showing that when $p \le \deg Q$, the unscaled radius $p^{-L/k}$ can fail
  even when $\lambda \le 1$.

## Source correspondence

* `arXiv:2012.08211v1`, Section 8 and Section 15:
  Proposition 8.1 corresponds to
  `exists_deriv_root_of_sublevel_of_lt_prime`, `exists_deriv_root_le_k_of_sublevel_of_lt_prime`, and
  `exists_deriv_root_of_sublevel_general`.

## Formalization notes

In `arXiv:2012.08211v1`, Proposition 8.1 (lines 997--1002)
states that if $Q \in \mathbb{Q}_p[X]$ and $z \in \mathbb{Z}_p$ satisfy $|Q^{(k)}(z)/k!|_p \ge 1$
and $|Q(z)|_p \le p^{-L}$ ($L \ge 1$), then some derivative $Q^{(j)}$ with $0 \le j \le k$ has a
zero $z_* \in \mathbb{Z}_p$ with $|z - z_*|_p \le p^{-L/k}$. Two statement adjustments are needed:

1. **Derivative-order range when $\lambda > 1$**: Over $\mathbb{Q}_5$,
   $Q(X) = 5 + X + 5^{-10} X^3$ at $z = 0$ with $k = 1$, $L = 1$ has neither $Q$ nor $Q'$
   vanishing in $\mathbb{Q}_5$ (`not_exists_deriv_root_le_k_sublevel_five`). In general
   $0 \le j < \deg Q$, and $0 \le j < k$ holds when $\lambda \le 1$.
2. **Factorial norm factor when $p \le \deg Q$**: Over $\mathbb{Q}_2$, $Q(X) = X^2 + 2X + 2$
   ($\lambda = 1$, $\deg Q = 2 = p$) at $z = 0$ with $k = 2$, $L = 1$ has no root of $Q^{(j)}$
   ($0 \le j \le 2$) in $\mathbb{Z}_2$ within radius $2^{-1/2}$
   (`not_exists_deriv_root_exact_radius_two`). Exact radius $p^{-L/k}$ holds for $\deg Q < p$,
   while scaling by $|(\deg Q)!|_p^{-2^{\deg Q}}$ suffices for arbitrary primes $p$.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_08211

open Polynomial

section SublevelStructure

variable {p : ℕ} [Fact p.Prime]

/-- For every $n \in \mathbb{N}$, the inverse $p$-adic norm of $n!$ satisfies
$1 \le |n!|_p^{-1}$. -/
theorem one_le_inv_norm_factorial_padic (n : ℕ) :
    1 ≤ ‖(n.factorial : ℚ_[p])‖⁻¹ := by
  have hne : (n.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact one_le_inv₀ (norm_pos_iff.mpr hne) |>.mpr
    (by simpa using Padic.norm_int_le_one (p := p) n.factorial)

/-- When $n < p$, $p$ does not divide $n!$ and therefore $|n!|_p^{-1} = 1$. -/
theorem inv_norm_factorial_padic_eq_one_of_lt_prime {n : ℕ} (hn : n < p) :
    ‖(n.factorial : ℚ_[p])‖⁻¹ = 1 := by
  have hp : p.Prime := Fact.out
  have hndvd : ∀ m < p, ¬ p ∣ m.factorial := by
    intro m
    induction m with
    | zero => exact fun _ ↦ hp.not_dvd_one
    | succ m ih =>
      intro hmp
      rw [Nat.factorial_succ, hp.dvd_mul, not_or]
      exact ⟨Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) hmp, ih (Nat.lt_of_succ_lt hmp)⟩
  have hcop : p.Coprime n.factorial := hp.coprime_iff_not_dvd.mpr (hndvd n hn)
  rw [Padic.norm_natCast_eq_one_iff.mpr hcop, inv_one]

/-- For every prime $p$ and every $n \in \mathbb{N}$, $|n!|_p^{-1} \le n!$. -/
theorem inv_norm_factorial_padic_le_factorial (n : ℕ) :
    ‖(n.factorial : ℚ_[p])‖⁻¹ ≤ (n.factorial : ℝ) := by
  suffices ∀ N : ℕ, 1 ≤ N → ‖(N : ℚ_[p])‖⁻¹ ≤ (N : ℝ) from
    this n.factorial (Nat.factorial_pos n)
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hN
    have hp : p.Prime := Fact.out
    by_cases hdvd : p ∣ N
    · obtain ⟨m, rfl⟩ := hdvd
      have hm1 : 1 ≤ m := by
        rcases eq_or_ne m 0 with rfl | hm0
        · simp at hN
        · exact Nat.pos_of_ne_zero hm0
      have hm_lt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (by omega)) hp.one_lt
      have ihm := ih m hm_lt hm1
      push_cast
      rw [norm_mul, Padic.norm_p, mul_inv, inv_inv]
      exact mul_le_mul_of_nonneg_left ihm (Nat.cast_nonneg p)
    · have hcop : p.Coprime N := hp.coprime_iff_not_dvd.mpr hdvd
      rw [Padic.norm_natCast_eq_one_iff.mpr hcop, inv_one]
      exact_mod_cast hN

private lemma exists_anchor_of_padicGaussNorm_gt_one {Q : ℚ_[p][X]} {z : ℤ_[p]} {L : ℕ}
    (hL : 1 ≤ L) (hQ0 : ‖Q.eval (z : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(L : ℤ)))
    (hgauss : 1 < padicGaussNorm Q) :
    ∃ n, 1 ≤ n ∧ n ≤ Q.natDegree ∧
      ‖(Q.hasseDeriv n).eval (z : ℚ_[p])‖ = padicGaussNormPlus Q := by
  let d := Q.natDegree
  obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ :=
    Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one (fun j ↦ ‖Q.coeff j‖)
  have hS_ne :
      ((Finset.range (d + 1)).filter (fun j ↦ ‖Q.coeff j‖ = padicGaussNorm Q)).Nonempty :=
    ⟨i₀, Finset.mem_filter.mpr ⟨hi₀_mem, ((padicGaussNorm_def Q).trans hi₀_eq).symm⟩⟩
  let n := ((Finset.range (d + 1)).filter (fun j ↦ ‖Q.coeff j‖ = padicGaussNorm Q)).max' hS_ne
  have hn_mem := Finset.max'_mem _ hS_ne
  have hn_le_d : n ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hn_mem).1)
  have hn_norm : ‖Q.coeff n‖ = padicGaussNorm Q := (Finset.mem_filter.mp hn_mem).2
  have hgt_lt : ∀ j, n < j → ‖Q.coeff j‖ < padicGaussNorm Q := by
    intro j hj
    by_cases hjd : j ≤ d
    · refine lt_of_le_of_ne (norm_coeff_le_padicGaussNorm Q j) fun heq ↦ ?_
      have hj_mem :
          j ∈ (Finset.range (d + 1)).filter (fun m ↦ ‖Q.coeff m‖ = padicGaussNorm Q) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjd), heq⟩
      exact not_le_of_gt hj (Finset.le_max' _ j hj_mem)
    · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hjd), norm_zero]
      exact zero_lt_one.trans hgauss
  have hn_pos : 1 ≤ n := by
    by_contra hn0
    have hn_eq_zero : n = 0 := by omega
    have hcoeff0_norm : ‖Q.coeff 0‖ = padicGaussNorm Q := hn_eq_zero ▸ hn_norm
    have hexp :
        Q.eval (z : ℚ_[p]) =
          Q.coeff 0 + ∑ j ∈ Finset.range d, Q.coeff (j + 1) * (z : ℚ_[p]) ^ (j + 1) := by
      rw [Q.eval_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one, add_comm]
    set rem : ℚ_[p] := ∑ j ∈ Finset.range d, Q.coeff (j + 1) * (z : ℚ_[p]) ^ (j + 1)
    have hrem : ‖rem‖ < padicGaussNorm Q := by
      refine norm_sum_padic_lt _ _ (zero_lt_one.trans hgauss) fun j _ ↦ ?_
      rw [norm_mul, norm_pow, PadicInt.norm_coe]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg z) (PadicInt.norm_le_one z))).trans_lt (hgt_lt (j + 1) (by omega))
    have hne : ‖Q.coeff 0‖ ≠ ‖rem‖ := by
      rw [hcoeff0_norm]
      exact hrem.ne'
    have heval_eq : ‖Q.eval (z : ℚ_[p])‖ = padicGaussNorm Q := by
      rw [hexp, Padic.add_eq_max_of_ne hne, hcoeff0_norm, max_eq_left hrem.le]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hpL_le : (p : ℝ) ^ (-(L : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ hp1.le (by omega)
    linarith [hQ0]
  refine ⟨n, hn_pos, hn_le_d, ?_⟩
  let H := Q.hasseDeriv n
  have hexp :
      H.eval (z : ℚ_[p]) =
        H.coeff 0 + ∑ j ∈ Finset.range H.natDegree, H.coeff (j + 1) * (z : ℚ_[p]) ^ (j + 1) := by
    rw [H.eval_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one, add_comm]
  have hH0 : ‖H.coeff 0‖ = padicGaussNorm Q := by
    dsimp [H]
    rw [hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul, hn_norm]
  set rem : ℚ_[p] := ∑ j ∈ Finset.range H.natDegree, H.coeff (j + 1) * (z : ℚ_[p]) ^ (j + 1)
  have hrem : ‖rem‖ < padicGaussNorm Q := by
    refine norm_sum_padic_lt _ _ (zero_lt_one.trans hgauss) fun j _ ↦ ?_
    dsimp [H]
    rw [hasseDeriv_coeff, norm_mul, norm_mul, norm_pow, PadicInt.norm_coe]
    have hc : ‖Q.coeff (j + 1 + n)‖ < padicGaussNorm Q := hgt_lt (j + 1 + n) (by omega)
    have hchoose : ‖(((j + 1 + n).choose n : ℕ) : ℚ_[p])‖ ≤ 1 := by
      simpa using Padic.norm_int_le_one (p := p) ((j + 1 + n).choose n)
    have hzpow : ‖z‖ ^ (j + 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) (PadicInt.norm_le_one z)
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hzpow).trans_lt
      ((mul_le_of_le_one_left (norm_nonneg _) hchoose).trans_lt hc)
  have hne : ‖H.coeff 0‖ ≠ ‖rem‖ := by
    rw [hH0]
    exact hrem.ne'
  rw [hexp, Padic.add_eq_max_of_ne hne, hH0, max_eq_left hrem.le, padicGaussNormPlus_def,
    max_eq_left hgauss.le]

private lemma telescoping_div_prod {m : ℕ} (f : ℕ → ℝ) (hf : ∀ j ≤ m, f j ≠ 0) :
    (∏ j ∈ Finset.range m, f j / f (j + 1)) = f 0 / f m := by
  induction m with
  | zero =>
    rw [Finset.prod_range_zero, div_self (hf 0 le_rfl)]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih fun j hj ↦ hf j (Nat.le_succ_of_le hj)]
    have hfm : f m ≠ 0 := hf m (Nat.le_succ m)
    have hfm1 : f (m + 1) ≠ 0 := hf (m + 1) le_rfl
    field_simp [hfm, hfm1]

/-- General-prime sublevel derivative-root theorem: for any prime $p$, $Q \in \mathbb{Q}_p[X]$,
$z \in \mathbb{Z}_p$, $k \ge 1$, and $L \ge 1$ with $|((\mathrm{hasseDeriv}\ k)\ Q)(z)|_p \ge 1$,
$|Q(z)|_p \le p^{-L}$, and $|(\deg Q)!|_p^{-2^{\deg Q}} p^{-L/k} < 1$, some derivative $Q^{(j)}$
with $j < \deg Q$ (and $j < k$ whenever $\mathrm{padicGaussNorm}\ Q \le 1$) vanishes at a point
$z_* \in \mathbb{Z}_p$ within $|(\deg Q)!|_p^{-2^{\deg Q}} p^{-L/k}$ of $z$. -/
theorem exists_deriv_root_of_sublevel_general (Q : ℚ_[p][X]) (z : ℤ_[p]) {k L : ℕ}
    (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hQk : 1 ≤ ‖(Q.hasseDeriv k).eval (z : ℚ_[p])‖)
    (hQ0 : ‖Q.eval (z : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(L : ℤ)))
    (hradius :
      ‖(Q.natDegree.factorial : ℚ_[p])‖⁻¹ ^ (2 ^ Q.natDegree) *
        (p : ℝ) ^ (-(L : ℝ) / (k : ℝ)) < 1) :
    ∃ z' : ℤ_[p], ∃ j < Q.natDegree,
      (padicGaussNorm Q ≤ 1 → j < k) ∧
      (Polynomial.derivative^[j] Q).eval (z' : ℚ_[p]) = 0 ∧
      ‖(z : ℚ_[p]) - (z' : ℚ_[p])‖ ≤
        ‖(Q.natDegree.factorial : ℚ_[p])‖⁻¹ ^ (2 ^ Q.natDegree) *
          (p : ℝ) ^ (-(L : ℝ) / (k : ℝ)) := by
  let z₀ : ℚ_[p] := (z : ℚ_[p])
  let d : ℕ := Q.natDegree
  have hk_le_d : k ≤ d := by
    by_contra hkd
    have hzero := hasseDeriv_eq_zero_of_lt_natDegree Q k (Nat.lt_of_not_ge hkd)
    rw [hzero, eval_zero, norm_zero] at hQk
    linarith
  let B : ℝ := ‖(d.factorial : ℚ_[p])‖⁻¹
  have hB_ge : 1 ≤ B := one_le_inv_norm_factorial_padic d
  have hB_pos : 0 < B := zero_lt_one.trans_le hB_ge
  let ρ : ℝ := (p : ℝ) ^ (-(L : ℝ) / (k : ℝ))
  have hp_gt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp_pos : (0 : ℝ) < p := zero_lt_one.trans hp_gt
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hp_pos _
  have hρ_lt_one : ρ < 1 := by
    refine Real.rpow_lt_one_of_one_lt_of_neg hp_gt ?_
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast hL)) (by exact_mod_cast hk)
  let rStar : ℝ := B ^ (2 ^ d) * ρ
  have hnStar_exists :
      ∃ nStar, 1 ≤ nStar ∧ nStar ≤ d ∧ (padicGaussNorm Q ≤ 1 → nStar = k) ∧
        padicGaussNormPlus Q ≤ ‖(Q.hasseDeriv nStar).eval z₀‖ := by
    by_cases hgauss : padicGaussNorm Q ≤ 1
    · refine ⟨k, hk, hk_le_d, fun _ ↦ rfl, ?_⟩
      rwa [padicGaussNormPlus_def, max_eq_right hgauss]
    · obtain ⟨n, hn1, hnd, hn_eq⟩ :=
        exists_anchor_of_padicGaussNorm_gt_one hL hQ0 (lt_of_not_ge hgauss)
      exact ⟨n, hn1, hnd, fun hle ↦ False.elim (hgauss hle), hn_eq.ge⟩
  obtain ⟨nStar, hnStar1, hnStar_le_d, hnStar_eq_k, hnStar_dom⟩ := hnStar_exists
  by_contra! hno
  have hno' : ∀ j < nStar, ∀ z' : ℤ_[p],
      (Polynomial.derivative^[j] Q).eval (z' : ℚ_[p]) = 0 →
      rStar < ‖z₀ - (z' : ℚ_[p])‖ := by
    intro j hj z' hroot
    have hjd : j < d := lt_of_lt_of_le hj hnStar_le_d
    have hjk : padicGaussNorm Q ≤ 1 → j < k := fun hgauss ↦ hnStar_eq_k hgauss ▸ hj
    exact hno z' j hjd hjk hroot
  let R : ℕ → ℚ_[p] := fun m ↦ (Polynomial.derivative^[m] Q).eval z₀
  have hR_ne : ∀ m ≤ nStar, R m ≠ 0 := by
    intro m hm
    rcases lt_or_eq_of_le hm with hmlt | hmeq
    · intro hm0
      have := hno' m hmlt z hm0
      simp [z₀] at this
      have hrStar_nn : 0 ≤ rStar := mul_nonneg (pow_nonneg hB_pos.le _) hρ_pos.le
      linarith
    · rw [hmeq]
      intro hm0
      have hrel := hasseDeriv_eval_mul_factorial Q nStar z₀
      rw [show (Polynomial.derivative^[nStar] Q).eval z₀ = R nStar from rfl, hm0,
        mul_eq_zero] at hrel
      rcases hrel with hH0 | hf0
      · rw [hH0, norm_zero] at hnStar_dom
        linarith [padicGaussNormPlus_pos Q]
      · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero nStar) hf0
  let q : ℕ → ℝ := fun m ↦ ‖R m‖ / ‖R (m + 1)‖
  let c : ℕ → ℝ := fun j ↦ B ^ (j + 1) * ρ
  have hc_pos : ∀ j, 0 < c j := fun j ↦ mul_pos (pow_pos hB_pos _) hρ_pos
  have hc_le_rStar : ∀ j, j ≤ nStar → c j ≤ rStar := by
    intro j hj
    have hexp : j + 1 ≤ 2 ^ d :=
      (Nat.add_le_add_right (hj.trans hnStar_le_d) 1).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB_ge hexp) hρ_pos.le
  have hB_inv_le_fact : ∀ m ≤ d, B⁻¹ ≤ ‖(m.factorial : ℚ_[p])‖ := by
    intro m hm
    dsimp [B]
    rw [inv_inv]
    exact norm_natCast_dvd_ge (Nat.factorial_dvd_factorial hm)
  have hB_nat_bound : ∀ s, 1 ≤ s → s ≤ d → ‖(s : ℚ_[p])‖⁻¹ ≤ B := by
    intro s hs1 hsd
    have hdf_ne : (d.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    exact inv_anti₀ (norm_pos_iff.mpr hdf_ne) (norm_natCast_dvd_ge (Nat.dvd_factorial hs1 hsd))
  have hstep_hensel : ∀ j < nStar,
      (∀ m, j + 1 ≤ m → m < nStar → c m < q m) → c j < q j := by
    intro j hj ih_above
    by_contra! hqj_le
    let φ : ℚ_[p][X] := Polynomial.derivative^[j] Q
    let M : ℕ := nStar - j
    have hM1 : 1 ≤ M := by omega
    have hφ_deriv_eq : ∀ s, Polynomial.derivative^[s] φ = Polynomial.derivative^[j + s] Q := by
      intro s
      dsimp [φ]
      rw [← Function.iterate_add_apply, add_comm]
    have hφ_deriv_ne : ∀ s, 1 ≤ s → s ≤ M → (Polynomial.derivative^[s] φ).eval z₀ ≠ 0 := by
      intro s hs1 hsM
      rw [hφ_deriv_eq s]
      exact hR_ne (j + s) (by omega)
    have hφ_qj : ‖φ.eval z₀ * ((Polynomial.derivative φ).eval z₀)⁻¹‖ = q j := by
      have h1 : Polynomial.derivative φ = Polynomial.derivative^[j + 1] Q := by
        simpa using hφ_deriv_eq 1
      rw [norm_mul, norm_inv, h1]
      dsimp [q, R, φ]
      rw [div_eq_mul_inv]
    have hgδ_bound :
        padicGaussNormPlus φ *
          ‖φ.eval z₀ * ((Polynomial.derivative φ).eval z₀)⁻¹ *
            ((φ.hasseDeriv M).eval z₀)⁻¹‖ ≤ B * q j := by
      have hrelM := hasseDeriv_eval_mul_factorial φ M z₀
      have hrelN := hasseDeriv_eval_mul_factorial Q nStar z₀
      rw [hφ_deriv_eq M, show j + M = nStar by omega] at hrelM
      have hHM_norm :
          ‖(φ.hasseDeriv M).eval z₀‖ * ‖(M.factorial : ℚ_[p])‖ =
            ‖(Q.hasseDeriv nStar).eval z₀‖ * ‖(nStar.factorial : ℚ_[p])‖ := by
        rw [← norm_mul, hrelM, ← hrelN, norm_mul]
      have hHM_ge : padicGaussNormPlus φ * B⁻¹ ≤ ‖(φ.hasseDeriv M).eval z₀‖ := by
        have h1 : padicGaussNormPlus φ ≤ ‖(Q.hasseDeriv nStar).eval z₀‖ :=
          (padicGaussNormPlus_iterate_derivative_le Q j).trans hnStar_dom
        have h2 : B⁻¹ ≤ ‖(nStar.factorial : ℚ_[p])‖ := hB_inv_le_fact nStar hnStar_le_d
        have h3 : ‖(M.factorial : ℚ_[p])‖ ≤ 1 := by
          simpa using Padic.norm_int_le_one (p := p) M.factorial
        calc
          padicGaussNormPlus φ * B⁻¹ ≤
              ‖(Q.hasseDeriv nStar).eval z₀‖ * ‖(nStar.factorial : ℚ_[p])‖ :=
            mul_le_mul h1 h2 (inv_nonneg.mpr hB_pos.le) (norm_nonneg _)
          _ = ‖(φ.hasseDeriv M).eval z₀‖ * ‖(M.factorial : ℚ_[p])‖ := hHM_norm.symm
          _ ≤ ‖(φ.hasseDeriv M).eval z₀‖ * 1 :=
            mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
          _ = ‖(φ.hasseDeriv M).eval z₀‖ := mul_one _
      have hHM_pos : 0 < ‖(φ.hasseDeriv M).eval z₀‖ :=
        (mul_pos (padicGaussNormPlus_pos φ) (inv_pos.mpr hB_pos)).trans_le hHM_ge
      have hinv_le : padicGaussNormPlus φ * ‖((φ.hasseDeriv M).eval z₀)⁻¹‖ ≤ B := by
        rw [norm_inv, ← div_eq_mul_inv, div_le_iff₀ hHM_pos]
        calc
          padicGaussNormPlus φ = padicGaussNormPlus φ * B⁻¹ * B := by
            rw [mul_assoc, inv_mul_cancel₀ hB_pos.ne', mul_one]
          _ ≤ ‖(φ.hasseDeriv M).eval z₀‖ * B := mul_le_mul_of_nonneg_right hHM_ge hB_pos.le
          _ = B * ‖(φ.hasseDeriv M).eval z₀‖ := mul_comm _ _
      have hqj_nn : 0 ≤ q j := div_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [norm_mul, hφ_qj]
      calc
        padicGaussNormPlus φ * (q j * ‖((φ.hasseDeriv M).eval z₀)⁻¹‖) =
            (padicGaussNormPlus φ * ‖((φ.hasseDeriv M).eval z₀)⁻¹‖) * q j := by ring
        _ ≤ B * q j := mul_le_mul_of_nonneg_right hinv_le hqj_nn
    have hBqj_le_cj1 : B * q j ≤ c (j + 1) := by
      calc
        B * q j ≤ B * c j := mul_le_mul_of_nonneg_left hqj_le hB_pos.le
        _ = c (j + 1) := by dsimp [c]; ring
    have hδs_bound : ∀ s, 1 ≤ s → s ≤ M - 1 →
        ‖((Polynomial.derivative^[s + 1] φ).eval z₀ *
            ((Polynomial.derivative^[s] φ).eval z₀)⁻¹ / (s + 1 : ℚ_[p])) *
          (φ.eval z₀ * ((Polynomial.derivative φ).eval z₀)⁻¹)‖ < 1 := by
      intro s hs1 hsM
      have hqm_gt : c (j + s) < q (j + s) := ih_above (j + s) (by omega) (by omega)
      have hcj_le_cms : c (j + 1) ≤ c (j + s) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB_ge (by omega)) hρ_pos.le
      have hBqj_lt : B * q j < q (j + s) := (hBqj_le_cj1.trans hcj_le_cms).trans_lt hqm_gt
      have hqm_pos : 0 < q (j + s) := (hc_pos (j + s)).trans hqm_gt
      have hs1_bound : ‖(s + 1 : ℚ_[p])‖⁻¹ ≤ B := by
        simpa [Nat.cast_add, Nat.cast_one] using hB_nat_bound (s + 1) (by omega) (by omega)
      rw [norm_mul, norm_div, norm_mul, norm_inv, hφ_qj, hφ_deriv_eq (s + 1), hφ_deriv_eq s]
      have hratio_eq :
          ‖R (j + (s + 1))‖ * ‖R (j + s)‖⁻¹ / ‖(s + 1 : ℚ_[p])‖ * q j =
            ‖(s + 1 : ℚ_[p])‖⁻¹ * q j / q (j + s) := by
        dsimp [q]
        rw [show j + (s + 1) = j + s + 1 by omega]
        have hRs : ‖R (j + s)‖ ≠ 0 := norm_ne_zero_iff.mpr (hR_ne (j + s) (by omega))
        have hRs1 : ‖R (j + s + 1)‖ ≠ 0 := norm_ne_zero_iff.mpr (hR_ne (j + s + 1) (by omega))
        field_simp [hRs, hRs1]
      rw [hratio_eq, div_lt_one hqm_pos]
      exact (mul_le_mul_of_nonneg_right hs1_bound
        (div_nonneg (norm_nonneg _) (norm_nonneg _))).trans_lt hBqj_lt
    have hroot :
        ∃ t : ℚ_[p], ‖t‖ ≤ 1 ∧ φ.eval t = 0 ∧
          ‖t - z₀‖ ≤ ‖φ.eval z₀ * ((Polynomial.derivative φ).eval z₀)⁻¹‖ := by
      refine exists_root_of_higher_hensel φ z hM1 hφ_deriv_ne
        (fun s hs2 hsM ↦ (hδs_bound s (by omega) hsM).le)
        (fun hM2 ↦ ⟨?_, ?_⟩)
        (fun _ ↦ ?_)
      · exact hgδ_bound.trans ((hBqj_le_cj1.trans (hc_le_rStar (j + 1) (by omega))).trans
          hradius.le)
      · simpa using hδs_bound 1 le_rfl (by omega)
      · exact (hgδ_bound.trans (hBqj_le_cj1.trans (hc_le_rStar (j + 1) (by omega)))).trans_lt
          hradius
    obtain ⟨t, ht1, ht0, htd⟩ := hroot
    let z' : ℤ_[p] := Padic.lift t ht1
    have hz_dist : ‖z₀ - (z' : ℚ_[p])‖ ≤ rStar := by
      rw [PadicInt.coe_lift, norm_sub_rev]
      exact (htd.trans_eq hφ_qj).trans (hqj_le.trans (hc_le_rStar j (by omega)))
    exact not_lt_of_ge hz_dist (hno' j hj z' (by simpa [z'] using ht0))
  have hq_gt_all : ∀ j < nStar, c j < q j := by
    intro j hj
    obtain ⟨t, ht⟩ : ∃ t, t = nStar - 1 - j := ⟨nStar - 1 - j, rfl⟩
    have hj_eq : j = nStar - 1 - t := by omega
    rw [hj_eq]
    clear hj_eq hj ht j
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      refine hstep_hensel (nStar - 1 - t) (by omega) fun m hm1 hm2 ↦ ?_
      have htm : nStar - 1 - m < t := by omega
      have hm_eq : m = nStar - 1 - (nStar - 1 - m) := by omega
      rw [hm_eq]
      exact ih (nStar - 1 - m) htm
  let m : ℕ := min k nStar
  have hm1 : 1 ≤ m := le_min hk hnStar1
  have hm_le_k : m ≤ k := min_le_left k nStar
  have hm_le_nStar : m ≤ nStar := min_le_right k nStar
  have hprod_gt : (B * ρ) ^ m < ∏ j ∈ Finset.range m, q j := by
    have hEach : ∀ j < m, B * ρ < q j := by
      intro j hj
      have hj_lt : j < nStar := hj.trans_le hm_le_nStar
      have hBc : B * ρ ≤ c j := by
        dsimp [c]
        exact mul_le_mul_of_nonneg_right
          (by simpa using pow_le_pow_right₀ hB_ge (Nat.succ_pos j)) hρ_pos.le
      exact hBc.trans_lt (hq_gt_all j hj_lt)
    have haux : ∀ u, 1 ≤ u → u ≤ m → (B * ρ) ^ u < ∏ j ∈ Finset.range u, q j := by
      intro u hu1
      obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hu1
      clear hu1
      induction v with
      | zero =>
        intro _
        simpa using hEach 0 hm1
      | succ v ih =>
        intro hvm
        rw [show 1 + (v + 1) = (1 + v) + 1 by omega, pow_succ, Finset.prod_range_succ]
        exact mul_lt_mul'' (ih (by omega)) (hEach (1 + v) (by omega))
          (pow_nonneg (mul_nonneg hB_pos.le hρ_pos.le) _) (mul_nonneg hB_pos.le hρ_pos.le)
    exact haux m hm1 le_rfl
  have hprod_eq : (∏ j ∈ Finset.range m, q j) = ‖R 0‖ / ‖R m‖ :=
    telescoping_div_prod (fun j ↦ ‖R j‖) fun j hj ↦
      norm_ne_zero_iff.mpr (hR_ne j (hj.trans hm_le_nStar))
  have hρk_eq : ρ ^ k = (p : ℝ) ^ (-(L : ℤ)) := by
    dsimp [ρ]
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, div_mul_cancel₀ _ hk_ne,
      Real.rpow_neg hp_pos.le, Real.rpow_natCast, zpow_neg, zpow_natCast]
  have hR0_le : ‖R 0‖ ≤ ρ ^ m := by
    have h1 : ‖R 0‖ ≤ ρ ^ k := by simpa [R, hρk_eq] using hQ0
    exact h1.trans (pow_le_pow_of_le_one hρ_pos.le hρ_lt_one.le hm_le_k)
  have hRm_ge : B⁻¹ ≤ ‖R m‖ := by
    have hHm_ge : 1 ≤ ‖(Q.hasseDeriv m).eval z₀‖ := by
      rcases min_cases k nStar with ⟨hmin, -⟩ | ⟨hmin, -⟩
      · simpa [m, hmin] using hQk
      · simpa [m, hmin] using (one_le_padicGaussNormPlus Q).trans hnStar_dom
    have hrel := hasseDeriv_eval_mul_factorial Q m z₀
    have hfact : B⁻¹ ≤ ‖(m.factorial : ℚ_[p])‖ := hB_inv_le_fact m (hm_le_nStar.trans hnStar_le_d)
    have hRm_norm : ‖R m‖ = ‖(Q.hasseDeriv m).eval z₀‖ * ‖(m.factorial : ℚ_[p])‖ := by
      dsimp [R]; rw [← hrel, norm_mul]
    rw [hRm_norm]
    calc
      B⁻¹ = 1 * B⁻¹ := (one_mul _).symm
      _ ≤ ‖(Q.hasseDeriv m).eval z₀‖ * ‖(m.factorial : ℚ_[p])‖ :=
        mul_le_mul hHm_ge hfact (inv_nonneg.mpr hB_pos.le) (norm_nonneg _)
  have hdiv_le : ‖R 0‖ / ‖R m‖ ≤ (B * ρ) ^ m := by
    have hBinv_pos : 0 < B⁻¹ := inv_pos.mpr hB_pos
    calc
      ‖R 0‖ / ‖R m‖ ≤ ρ ^ m / B⁻¹ := div_le_div₀ (pow_nonneg hρ_pos.le m) hR0_le hBinv_pos hRm_ge
      _ = B * ρ ^ m := by rw [div_inv_eq_mul, mul_comm]
      _ ≤ B ^ m * ρ ^ m :=
        mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ hB_ge hm1)
          (pow_nonneg hρ_pos.le m)
      _ = (B * ρ) ^ m := (mul_pow B ρ m).symm
  linarith [hprod_gt, hprod_eq, hdiv_le]

/-- Large-prime ($\deg Q < p$) sublevel derivative-root theorem: if $Q \in \mathbb{Q}_p[X]$ with
$\deg Q < p$ and $z \in \mathbb{Z}_p$ satisfy $|((\mathrm{hasseDeriv}\ k)\ Q)(z)|_p \ge 1$ and
$|Q(z)|_p \le p^{-L}$ for $k \ge 1$ and $L \ge 1$, then some derivative $Q^{(j)}$ with
$j < \deg Q$ (and $j < k$ whenever $\mathrm{padicGaussNorm}\ Q \le 1$) vanishes at a point
$z_* \in \mathbb{Z}_p$ with $|z - z_*|_p \le p^{-L/k}$. -/
theorem exists_deriv_root_of_sublevel_of_lt_prime (Q : ℚ_[p][X]) (z : ℤ_[p]) {k L : ℕ}
    (hk : 1 ≤ k) (hL : 1 ≤ L) (hd : Q.natDegree < p)
    (hQk : 1 ≤ ‖(Q.hasseDeriv k).eval (z : ℚ_[p])‖)
    (hQ0 : ‖Q.eval (z : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(L : ℤ))) :
    ∃ z' : ℤ_[p], ∃ j < Q.natDegree,
      (padicGaussNorm Q ≤ 1 → j < k) ∧
      (Polynomial.derivative^[j] Q).eval (z' : ℚ_[p]) = 0 ∧
      ‖(z : ℚ_[p]) - (z' : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(L : ℝ) / (k : ℝ)) := by
  have hB1 : ‖(Q.natDegree.factorial : ℚ_[p])‖⁻¹ = 1 :=
    inv_norm_factorial_padic_eq_one_of_lt_prime hd
  have hp_gt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hρ_lt : (p : ℝ) ^ (-(L : ℝ) / (k : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp_gt
      (div_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast hL)) (by exact_mod_cast hk))
  have hrad :
      ‖(Q.natDegree.factorial : ℚ_[p])‖⁻¹ ^ (2 ^ Q.natDegree) *
        (p : ℝ) ^ (-(L : ℝ) / (k : ℝ)) < 1 := by
    simpa [hB1] using hρ_lt
  obtain ⟨z', j, hjd, hjk, hroot, hdist⟩ :=
    exists_deriv_root_of_sublevel_general Q z hk hL hQk hQ0 hrad
  refine ⟨z', j, hjd, hjk, hroot, ?_⟩
  simpa [hB1] using hdist

/-- Specialization of `exists_deriv_root_of_sublevel_of_lt_prime` under
`padicGaussNorm Q ≤ 1`, recovering the derivative-order bound $j \le k$ and exact radius
$p^{-L/k}$ when $\deg Q < p$. -/
theorem exists_deriv_root_le_k_of_sublevel_of_lt_prime (Q : ℚ_[p][X]) (z : ℤ_[p]) {k L : ℕ}
    (hk : 1 ≤ k) (hL : 1 ≤ L) (hd : Q.natDegree < p) (hgauss : padicGaussNorm Q ≤ 1)
    (hQk : 1 ≤ ‖(Q.hasseDeriv k).eval (z : ℚ_[p])‖)
    (hQ0 : ‖Q.eval (z : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(L : ℤ))) :
    ∃ z' : ℤ_[p], ∃ j ≤ k,
      (Polynomial.derivative^[j] Q).eval (z' : ℚ_[p]) = 0 ∧
      ‖(z : ℚ_[p]) - (z' : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(L : ℝ) / (k : ℝ)) := by
  obtain ⟨z', j, -, hjk, hroot, hdist⟩ :=
    exists_deriv_root_of_sublevel_of_lt_prime Q z hk hL hd hQk hQ0
  exact ⟨z', j, (hjk hgauss).le, hroot, hdist⟩

end SublevelStructure

section Counterexamples

private lemma zmod_five_one_add_three_sq_ne_zero : ∀ x : ZMod 5, (1 : ZMod 5) + 3 * x ^ 2 ≠ 0 := by
  decide

private lemma zmod_four_quad_ne_zero : ∀ x : ZMod 4, x ^ 2 + 2 * x + 2 ≠ 0 := by
  decide

/-- Over $\mathbb{Q}_5$, the cubic polynomial $Q(X) = 5 + X + 5^{-10} X^3$ ($\deg Q = 3 < 5$)
at $z = 0 \in \mathbb{Z}_5$ with $k = 1$, $L = 1$ satisfies $|Q(0)|_5 \le 5^{-1}$ and
$|((\mathrm{hasseDeriv}\ 1)\ Q)(0)|_5 \ge 1$, yet neither $Q$ nor $Q'$ admits any root in
$\mathbb{Z}_5$ (or even in $\mathbb{Q}_5$). -/
theorem not_exists_deriv_root_le_k_sublevel_five :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let Q : ℚ_[5][X] := C 5 + X + C ((5 : ℚ_[5]) ^ (-10 : ℤ)) * X ^ 3
    Q.natDegree = 3 ∧
      ‖Q.eval ((0 : ℤ_[5]) : ℚ_[5])‖ ≤ (5 : ℝ) ^ (-(1 : ℤ)) ∧
      1 ≤ ‖(Q.hasseDeriv 1).eval ((0 : ℤ_[5]) : ℚ_[5])‖ ∧
      (¬ ∃ z' : ℤ_[5], ∃ j ≤ 1, (Polynomial.derivative^[j] Q).eval (z' : ℚ_[5]) = 0) ∧
      (¬ ∃ w : ℚ_[5], ∃ j ≤ 1, (Polynomial.derivative^[j] Q).eval w = 0) := by
  intro _ Q
  have h5_norm : ‖(5 : ℚ_[5])‖ = (5 : ℝ)⁻¹ := by
    simpa using (Padic.norm_p (p := 5))
  have hc_ne : ((5 : ℚ_[5]) ^ (-10 : ℤ)) ≠ 0 := zpow_ne_zero (-10) (by norm_num)
  have hdeg : Q.natDegree = 3 := by
    dsimp [Q]
    compute_degree!
  have hQ0 : ‖Q.eval ((0 : ℤ_[5]) : ℚ_[5])‖ ≤ (5 : ℝ) ^ (-(1 : ℤ)) := by
    dsimp [Q]
    simp [h5_norm]
  have hQ1 : 1 ≤ ‖(Q.hasseDeriv 1).eval ((0 : ℤ_[5]) : ℚ_[5])‖ := by
    rw [hasseDeriv_one]
    dsimp [Q]
    simp
  have hno_Q5 : ¬ ∃ w : ℚ_[5], ∃ j ≤ 1, (Polynomial.derivative^[j] Q).eval w = 0 := by
    rintro ⟨w, j, hj, hw⟩
    interval_cases j
    · dsimp [Q] at hw
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X] at hw
      by_cases hw0 : w = 0
      · subst hw0
        norm_num at hw
      · let v : ℤ := w.valuation
        have hwnorm : ‖w‖ = (5 : ℝ) ^ (-v) := Padic.norm_eq_zpow_neg_valuation hw0
        have h5z : ‖(5 : ℚ_[5])‖ = (5 : ℝ) ^ (-1 : ℤ) := by
          rw [h5_norm, zpow_neg_one]
        have hterm_norm : ‖(5 : ℚ_[5]) ^ (-10 : ℤ) * w ^ 3‖ = (5 : ℝ) ^ (10 - 3 * v) := by
          rw [norm_mul, norm_zpow, h5z, norm_pow, hwnorm, ← zpow_mul, ← zpow_natCast,
            ← zpow_mul, ← zpow_add₀ (by norm_num : (5 : ℝ) ≠ 0)]
          congr 1
          omega
        by_cases hv : v ≤ 3
        · have h1 : ‖(5 : ℚ_[5])‖ < ‖(5 : ℚ_[5]) ^ (-10 : ℤ) * w ^ 3‖ := by
            rw [h5z, hterm_norm]
            exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
          have h2 : ‖w‖ < ‖(5 : ℚ_[5]) ^ (-10 : ℤ) * w ^ 3‖ := by
            rw [hwnorm, hterm_norm]
            exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
          have hlt : ‖(5 : ℚ_[5]) + w‖ < ‖(5 : ℚ_[5]) ^ (-10 : ℤ) * w ^ 3‖ :=
            (Padic.nonarchimedean _ _).trans_lt (max_lt h1 h2)
          have heq : (5 : ℚ_[5]) ^ (-10 : ℤ) * w ^ 3 = -((5 : ℚ_[5]) + w) :=
            eq_neg_of_add_eq_zero_right hw
          rw [heq, norm_neg] at hlt
          exact lt_irrefl _ hlt
        · have h1 : ‖w‖ < ‖(5 : ℚ_[5])‖ := by
            rw [hwnorm, h5z]
            exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
          have h2 : ‖(5 : ℚ_[5]) ^ (-10 : ℤ) * w ^ 3‖ < ‖(5 : ℚ_[5])‖ := by
            rw [hterm_norm, h5z]
            exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
          have hlt : ‖w + (5 : ℚ_[5]) ^ (-10 : ℤ) * w ^ 3‖ < ‖(5 : ℚ_[5])‖ :=
            (Padic.nonarchimedean _ _).trans_lt (max_lt h1 h2)
          have heq : w + (5 : ℚ_[5]) ^ (-10 : ℤ) * w ^ 3 = -(5 : ℚ_[5]) := by
            linear_combination hw
          rw [heq, norm_neg] at hlt
          exact lt_irrefl _ hlt
    · dsimp [Q] at hw
      simp only [derivative_add, derivative_C, zero_add, derivative_X, derivative_mul, zero_mul,
        derivative_X_pow, eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X] at hw
      let u : ℚ_[5] := w * ((5 : ℚ_[5]) ^ 5)⁻¹
      have hu_eq : 1 + 3 * u ^ 2 = 0 := by
        have h5_ne : (5 : ℚ_[5]) ≠ 0 := by norm_num
        have hz10 : (5 : ℚ_[5]) ^ (-10 : ℤ) = ((5 : ℚ_[5]) ^ 10)⁻¹ := by
          rw [zpow_neg, zpow_ofNat]
        dsimp [u]
        calc
          1 + 3 * (w * ((5 : ℚ_[5]) ^ 5)⁻¹) ^ 2 =
              1 + ((5 : ℚ_[5]) ^ 10)⁻¹ * (3 * w ^ 2) := by
            field_simp [h5_ne]
          _ = 1 + (5 : ℚ_[5]) ^ (-10 : ℤ) * ((3 : ℕ) * w ^ (3 - 1)) := by
            rw [hz10]; norm_num
          _ = 0 := hw
      have h3u : 3 * u ^ 2 = -1 := eq_neg_of_add_eq_zero_right hu_eq
      have h3_norm : ‖(3 : ℚ_[5])‖ = 1 := by
        simpa using (Padic.norm_natCast_eq_one_iff (p := 5) (n := 3)).mpr (by decide)
      have hu_norm_sq : ‖u‖ ^ 2 = 1 := by
        have := congr_arg norm h3u
        rwa [norm_mul, h3_norm, one_mul, norm_pow, norm_neg, norm_one] at this
      have hu_le : ‖u‖ ≤ 1 := by nlinarith [norm_nonneg u]
      let u₀ : ℤ_[5] := Padic.lift u hu_le
      have hu₀_eq : (1 : ℤ_[5]) + 3 * u₀ ^ 2 = 0 := by
        apply PadicInt.ext
        push_cast
        exact hu_eq
      have hmod : (1 : ZMod 5) + 3 * (PadicInt.toZMod u₀) ^ 2 = 0 := by
        have := congr_arg PadicInt.toZMod hu₀_eq
        simpa only [map_add, map_one, map_mul, map_ofNat, map_pow, map_zero] using this
      exact zmod_five_one_add_three_sq_ne_zero (PadicInt.toZMod u₀) hmod
  refine ⟨hdeg, hQ0, hQ1, ?_, hno_Q5⟩
  rintro ⟨z', j, hj, hz⟩
  exact hno_Q5 ⟨(z' : ℚ_[5]), j, hj, hz⟩

/-- Over $\mathbb{Q}_2$, the quadratic polynomial $Q(X) = X^2 + 2X + 2$
($\deg Q = 2 = p$, $\mathrm{padicGaussNorm}\ Q \le 1$) at $z = 0 \in \mathbb{Z}_2$ with $k = 2$,
$L = 1$ satisfies $|Q(0)|_2 \le 2^{-1}$ and $|((\mathrm{hasseDeriv}\ 2)\ Q)(0)|_2 \ge 1$, yet no
iterated derivative $Q^{(j)}$ ($0 \le j \le 2$) vanishes in $\mathbb{Z}_2$ within the unscaled
radius $2^{-1/2}$. -/
theorem not_exists_deriv_root_exact_radius_two :
    let Q : ℚ_[2][X] := X ^ 2 + C 2 * X + C 2
    Q.natDegree = 2 ∧
      padicGaussNorm Q ≤ 1 ∧
      ‖Q.eval ((0 : ℤ_[2]) : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-(1 : ℤ)) ∧
      1 ≤ ‖(Q.hasseDeriv 2).eval ((0 : ℤ_[2]) : ℚ_[2])‖ ∧
      ¬ ∃ z' : ℤ_[2], ∃ j ≤ 2,
        (Polynomial.derivative^[j] Q).eval (z' : ℚ_[2]) = 0 ∧
        ‖((0 : ℤ_[2]) : ℚ_[2]) - (z' : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
  intro Q
  have h2norm : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
    simpa using (Padic.norm_p (p := 2))
  have hdeg : Q.natDegree = 2 := by
    dsimp [Q]
    compute_degree!
  have hgauss : padicGaussNorm Q ≤ 1 := by
    dsimp [Q]
    refine (padicGaussNorm_add_le _ _).trans (max_le ?_ ?_)
    · refine (padicGaussNorm_add_le _ _).trans (max_le ?_ ?_)
      · rw [padicGaussNorm_le_iff]
        intro j
        rw [coeff_X_pow]
        split_ifs <;> simp
      · rw [padicGaussNorm_le_iff]
        intro j
        rw [coeff_C_mul, coeff_X, norm_mul, h2norm]
        split_ifs <;> norm_num
    · rw [padicGaussNorm_C, h2norm]
      norm_num
  have hQ0 : ‖Q.eval ((0 : ℤ_[2]) : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-(1 : ℤ)) := by
    dsimp [Q]
    simp [h2norm]
  have hQ2 : 1 ≤ ‖(Q.hasseDeriv 2).eval ((0 : ℤ_[2]) : ℚ_[2])‖ := by
    have hcoeff : (Q.hasseDeriv 2).eval 0 = 1 := by
      rw [← coeff_zero_eq_eval_zero, hasseDeriv_coeff, zero_add]
      dsimp [Q]
      simp [coeff_X_pow]
    simp [hcoeff]
  refine ⟨hdeg, hgauss, hQ0, hQ2, ?_⟩
  rintro ⟨z', j, hj, hroot, hdist⟩
  have hrad_lt_one : (2 : ℝ) ^ (-(1 : ℝ) / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  interval_cases j
  · dsimp [Q] at hroot
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X] at hroot
    have hz_eq : z' ^ 2 + 2 * z' + 2 = 0 := by
      apply PadicInt.ext
      push_cast
      exact hroot
    have hmod :
        (PadicInt.toZModPow 2 z') ^ 2 + 2 * (PadicInt.toZModPow 2 z') + 2 =
          (0 : ZMod (2 ^ 2)) := by
      have := congr_arg (PadicInt.toZModPow 2) hz_eq
      simpa only [map_add, map_pow, map_mul, map_ofNat, map_zero] using this
    exact zmod_four_quad_ne_zero (PadicInt.toZModPow 2 z') hmod
  · dsimp [Q] at hroot
    simp only [derivative_add, derivative_X_pow, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_X, mul_one, add_zero, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hroot
    have htwo_mul : (2 : ℚ_[2]) * ((z' : ℚ_[2]) + 1) = 0 := by
      linear_combination hroot
    have hz_neg1 : (z' : ℚ_[2]) = -1 := by
      rcases mul_eq_zero.mp htwo_mul with h20 | hz1
      · norm_num at h20
      · exact eq_neg_of_add_eq_zero_left hz1
    rw [PadicInt.coe_zero, hz_neg1, sub_neg_eq_add, zero_add, norm_one] at hdist
    linarith
  · dsimp [Q] at hroot
    simp only [derivative_add, derivative_X_pow, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_X, mul_one, add_zero] at hroot
    norm_num at hroot

end Counterexamples

end Papers.arxiv_2012_08211

end
