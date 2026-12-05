module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joel L. Schiff, "The Arithmetic Fourier
   Transform", arXiv:2012.06963, https://arxiv.org/abs/2012.06963v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Equidistribution.RiemannIntegrable
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.NumberTheory.MoebiusAsymptotics.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Wintner's Irrational Divisor-Möbius Expansions and PNT Link

This module formalizes Theorems 3 and 4 and the Prime Number Theorem corollary from Section 4 of
Joel L. Schiff, "The Arithmetic Fourier Transform" (`main.tex`,
lines 349–381, `arXiv:2012.06963`), in Lean with standard axioms:

1. **Wintner's irrational divisor-Möbius expansion (Theorem 3)**: for any $1$-periodic
   Riemann-integrable function $f$ on $[0, 1]$ and any irrational $x \in \mathbb{R}$, proves
   $\sum_{n=1}^{\infty} n^{-1} \sum_{d \mid n} \mu(d) f(nx / d) = \int_0^1 f(t)\,dt$ via
   Dirichlet hyperbola splitting, Abel summation, and the prime-number-theorem bound
   $\sum_{d \le N} \mu(d) / d = O((\log N)^{-2})$ (`theorem3_wintner_irrational` and
   `theorem3_wintner_irrational_complex`).
2. **Direct deduction of $\sum_{n=1}^{\infty} \mu(n) / n = 0$**: evaluates Theorem 3 on the
   $1$-periodic indicator of $\sqrt{2} + \mathbb{Z}$ at $x = \sqrt{2}$
   (`tendsto_moebius_div_of_theorem3`).
3. **Irrational Fourier coefficient expansion (Theorem 4)**: specializes Theorem 3 to the
   modulated observable $t \mapsto f(t) e^{-2\pi i k t}$ for any integer $k \in \mathbb{Z}$
   (`theorem4_wintner_irrational_fourier_complex` and `theorem4_wintner_irrational_fourier`).

## Main declarations

- `Papers.arxiv_2012_06963.theorem3_wintner_irrational`: real irrational divisor-Möbius series.
- `Papers.arxiv_2012_06963.theorem3_wintner_irrational_complex`: complex counterpart.
- `Papers.arxiv_2012_06963.tendsto_moebius_div_of_theorem3`: direct deduction of
  $\sum_{n=1}^{\infty} \mu(n) / n = 0$ from Theorem 3.
- `Papers.arxiv_2012_06963.theorem4_wintner_irrational_fourier_complex`,
  `Papers.arxiv_2012_06963.theorem4_wintner_irrational_fourier`: complex and real irrational
  Fourier coefficient expansions.

## Source correspondence

- `main.tex` (`arXiv:2012.06963`):
  - Section 4, Theorem 3 and PNT corollary (lines 349–368): `theorem3_wintner_irrational`,
    `theorem3_wintner_irrational_complex`, `tendsto_moebius_div_of_theorem3`.
  - Section 4, Theorem 4 (lines 375–381): `theorem4_wintner_irrational_fourier`,
    `theorem4_wintner_irrational_fourier_complex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_06963

open Complex Filter Finset MeasureTheory Metric Real Topology
open scoped ArithmeticFunction.Moebius

private lemma sum_inv_Icc_le_one_add_log (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (k : ℝ)⁻¹ ≤ 1 + Real.log ((M : ℝ) + 1) := by
  have hind : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ ≤ 1 + Real.log (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 0 < m + 1)) with rfl | hm
      · simp
      · have hm1 : 1 ≤ m := by omega
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hlog_step : ((m + 1 : ℕ) : ℝ)⁻¹ ≤
            Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
          have hlog_sub := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
          rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog_sub
          have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((m + 1 : ℕ) : ℝ)⁻¹ := by
            push_cast
            field_simp [hm1_pos.ne']
            ring
          linarith
        linarith [ih hm1]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have h1 := hind M hM
    have hlog_mono : Real.log (M : ℝ) ≤ Real.log ((M : ℝ) + 1) :=
      Real.log_le_log (Nat.cast_pos.mpr hM) (by linarith)
    linarith

private lemma abel_sum_Icc_real (a w : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, a n * w n =
      (∑ n ∈ Finset.Icc 1 N, a n) * w N +
        ∑ n ∈ Finset.Ico 1 N, (∑ k ∈ Finset.Icc 1 n, a k) * (w n - w (n + 1)) := by
  cases N with
  | zero => simp
  | succ m =>
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos (m + 1)), ih,
        Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le m)),
        Finset.sum_Icc_succ_top (Nat.succ_pos (m + 1))]
      ring

private lemma abel_sum_Ioc_real (a w : ℕ → ℝ) {M₁ M₂ : ℕ} (hM : M₁ < M₂) :
    ∑ k ∈ Finset.Ioc M₁ M₂, a k * w k =
      (∑ j ∈ Finset.Icc 1 M₂, a j) * w M₂ - (∑ j ∈ Finset.Icc 1 M₁, a j) * w (M₁ + 1) +
        ∑ k ∈ Finset.Icc (M₁ + 1) (M₂ - 1),
          (∑ j ∈ Finset.Icc 1 k, a j) * (w k - w (k + 1)) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hM
  subst hd
  induction d with
  | zero =>
    simp only [Nat.add_zero, Nat.Ioc_succ_singleton, Finset.sum_singleton, add_tsub_cancel_right]
    have hIcc : Finset.Icc (M₁ + 1) M₁ = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, Finset.sum_empty, add_zero, Finset.sum_Icc_succ_top (Nat.succ_pos M₁)]
    ring
  | succ d ih =>
    have hlt : M₁ < M₁ + d + 1 := by omega
    have h1 : M₁ + (d + 1) + 1 = M₁ + d + 1 + 1 := by omega
    have hsplit_Ioc : Finset.Ioc M₁ (M₁ + d + 1 + 1) =
        insert (M₁ + d + 2) (Finset.Ioc M₁ (M₁ + d + 1)) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnot_Ioc : M₁ + d + 2 ∉ Finset.Ioc M₁ (M₁ + d + 1) := by
      simp only [Finset.mem_Ioc]
      omega
    have hsplit_Icc : Finset.Icc (M₁ + 1) (M₁ + d + 1) =
        insert (M₁ + d + 1) (Finset.Icc (M₁ + 1) (M₁ + d + 1 - 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_Icc : M₁ + d + 1 ∉ Finset.Icc (M₁ + 1) (M₁ + d + 1 - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [h1, show M₁ + d + 1 + 1 - 1 = M₁ + d + 1 by omega, hsplit_Ioc,
      Finset.sum_insert hnot_Ioc, ih hlt, hsplit_Icc, Finset.sum_insert hnot_Icc,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ M₁ + d + 1 + 1)]
    ring

private lemma abs_sum_divisors_moebius_reindexing (g : ℝ → ℝ) (I x : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ * ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
        (g ((n : ℝ) * x / (d : ℝ)) + I) - I =
      ∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) * (d : ℝ)⁻¹ *
        ∑ k ∈ Finset.Icc 1 (N / d), (k : ℝ)⁻¹ * g ((k : ℝ) * x) := by
  have hI_split (n : ℕ) (_hn : n ∈ Finset.Icc 1 N) :
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * (g ((n : ℝ) * x / (d : ℝ)) + I) =
        (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * g ((n : ℝ) * x / (d : ℝ))) +
          I * (if n = 1 then 1 else 0) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_mul, mul_comm _ I]
    congr 1
    have h_m := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) n
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h_m
    have hreal : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) =
        ((if n = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by
      exact_mod_cast h_m
    rw [hreal]
    split_ifs <;> simp
  have hsum_I :
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ * (I * (if n = 1 then 1 else 0)) = I := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro n _ hn1
      simp [hn1]
    · intro h1
      exfalso
      exact h1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)
  have hlin :
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ * ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
          (g ((n : ℝ) * x / (d : ℝ)) + I) - I =
        ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors,
          (ArithmeticFunction.moebius d : ℝ) * ((n : ℝ)⁻¹ * g ((n : ℝ) * x / (d : ℝ))) := by
    calc
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ * ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
            (g ((n : ℝ) * x / (d : ℝ)) + I) - I
        = ∑ n ∈ Finset.Icc 1 N, ((n : ℝ)⁻¹ *
              ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * g ((n : ℝ) * x / (d : ℝ)) +
            (n : ℝ)⁻¹ * (I * (if n = 1 then 1 else 0))) - I := by
            congr 1
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            rw [hI_split n hn, mul_add]
      _ = ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ *
            ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * g ((n : ℝ) * x / (d : ℝ)) := by
            rw [Finset.sum_add_distrib, hsum_I, add_sub_cancel_right]
      _ = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors,
            (ArithmeticFunction.moebius d : ℝ) * ((n : ℝ)⁻¹ * g ((n : ℝ) * x / (d : ℝ))) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            ring
  rw [hlin]
  have hS₁ :
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors,
          (ArithmeticFunction.moebius d : ℝ) * ((n : ℝ)⁻¹ * g ((n : ℝ) * x / (d : ℝ))) =
        ∑ p ∈ (Finset.Icc 1 N).sigma (fun n ↦ n.divisors),
          (ArithmeticFunction.moebius p.2 : ℝ) *
            ((p.1 : ℝ)⁻¹ * g ((p.1 : ℝ) * x / (p.2 : ℝ))) :=
    Finset.sum_sigma' (Finset.Icc 1 N) (fun n ↦ n.divisors)
      (fun n d ↦ (ArithmeticFunction.moebius d : ℝ) *
        ((n : ℝ)⁻¹ * g ((n : ℝ) * x / (d : ℝ))))
  have hS₂ :
      ∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) * (d : ℝ)⁻¹ *
          ∑ k ∈ Finset.Icc 1 (N / d), (k : ℝ)⁻¹ * g ((k : ℝ) * x) =
        ∑ q ∈ (Finset.Icc 1 N).sigma (fun d ↦ Finset.Icc 1 (N / d)),
          (ArithmeticFunction.moebius q.1 : ℝ) * (q.1 : ℝ)⁻¹ *
            ((q.2 : ℝ)⁻¹ * g ((q.2 : ℝ) * x)) := by
    refine (Finset.sum_congr rfl fun d _ ↦ Finset.mul_sum _ _ _).trans ?_
    exact Finset.sum_sigma' (Finset.Icc 1 N) (fun d ↦ Finset.Icc 1 (N / d))
      (fun d k ↦ (ArithmeticFunction.moebius d : ℝ) * (d : ℝ)⁻¹ *
        ((k : ℝ)⁻¹ * g ((k : ℝ) * x)))
  rw [hS₁, hS₂]
  refine Finset.sum_bij (fun p _ ↦ (⟨p.2, p.1 / p.2⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨n, d⟩ := p
    rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr hp.2)
    have hdN : d ≤ N := (Nat.le_of_dvd hp.1.1 hp.2.1).trans hp.1.2
    have hq1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hp.1.1 hp.2.1) hd1
    have hqN : n / d ≤ N / d := Nat.div_le_div_right hp.1.2
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdN⟩, Finset.mem_Icc.mpr ⟨hq1, hqN⟩⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨n₁, d₁⟩ := p₁
    obtain ⟨n₂, d₂⟩ := p₂
    rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp₁ hp₂
    have hd : d₁ = d₂ := congrArg Sigma.fst heq
    have hq : n₁ / d₁ = n₂ / d₂ := by simpa only [hd] using eq_of_heq (Sigma.ext_iff.mp heq).2
    have hq' : n₁ / d₂ = n₂ / d₂ := by
      rwa [hd] at hq
    have hn : n₁ = n₂ := by
      calc
        n₁ = d₁ * (n₁ / d₁) := (Nat.mul_div_cancel' hp₁.2.1).symm
        _ = d₂ * (n₁ / d₂) := by rw [hd]
        _ = d₂ * (n₂ / d₂) := by rw [hq']
        _ = n₂ := Nat.mul_div_cancel' hp₂.2.1
    exact Sigma.ext hn (heq_of_eq hd)
  · intro q hq
    obtain ⟨d, k⟩ := q
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hq
    have hdkN : d * k ≤ N := by
      have : d * k ≤ d * (N / d) := Nat.mul_le_mul_left d hq.2.2
      exact this.trans (Nat.mul_div_le N d)
    have hdk1 : 1 ≤ d * k := Nat.mul_pos hq.1.1 hq.2.1
    refine ⟨⟨d * k, d⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hdk1, hdkN⟩,
      Nat.mem_divisors.mpr ⟨⟨k, rfl⟩, Nat.ne_of_gt hdk1⟩⟩, ?_⟩
    simp [Nat.mul_div_cancel_left _ hq.1.1]
  · intro p hp
    obtain ⟨n, d⟩ := p
    rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr hp.2)
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hq_cast : ((n / d : ℕ) : ℝ) = (n : ℝ) / (d : ℝ) := Nat.cast_div hp.2.1 hd0
    dsimp only
    rw [hq_cast]
    have hx_eq : (n : ℝ) / (d : ℝ) * x = (n : ℝ) * x / (d : ℝ) := by ring
    rw [hx_eq]
    have hinv_eq : (d : ℝ)⁻¹ * ((n : ℝ) / (d : ℝ))⁻¹ = (n : ℝ)⁻¹ := by field_simp [hd0]
    rw [mul_assoc (ArithmeticFunction.moebius d : ℝ), ← mul_assoc ((d : ℝ)⁻¹), hinv_eq]

private lemma hyperbola_tail_reindexing (g : ℝ → ℝ) (x : ℝ) (U N : ℕ) :
    ∑ d ∈ Finset.Icc (U + 1) N, (ArithmeticFunction.moebius d : ℝ) * (d : ℝ)⁻¹ *
        ∑ k ∈ Finset.Icc 1 (N / d), (k : ℝ)⁻¹ * g ((k : ℝ) * x) =
      ∑ k ∈ Finset.Icc 1 (N / (U + 1)), (k : ℝ)⁻¹ * g ((k : ℝ) * x) *
        (ArithmeticFunction.moebiusRecipPartialSum (N / k) -
          ArithmeticFunction.moebiusRecipPartialSum U) := by
  have h1 :
      ∑ d ∈ Finset.Icc (U + 1) N, (ArithmeticFunction.moebius d : ℝ) * (d : ℝ)⁻¹ *
          ∑ k ∈ Finset.Icc 1 (N / d), (k : ℝ)⁻¹ * g ((k : ℝ) * x) =
        ∑ p ∈ (Finset.Icc (U + 1) N).sigma (fun d ↦ Finset.Icc 1 (N / d)),
          (ArithmeticFunction.moebius p.1 : ℝ) * (p.1 : ℝ)⁻¹ *
            ((p.2 : ℝ)⁻¹ * g ((p.2 : ℝ) * x)) := by
    refine (Finset.sum_congr rfl fun d _ ↦ Finset.mul_sum _ _ _).trans ?_
    exact Finset.sum_sigma' (Finset.Icc (U + 1) N) (fun d ↦ Finset.Icc 1 (N / d))
      (fun d k ↦ (ArithmeticFunction.moebius d : ℝ) * (d : ℝ)⁻¹ *
        ((k : ℝ)⁻¹ * g ((k : ℝ) * x)))
  rw [h1]
  have h2' :
      ∑ k ∈ Finset.Icc 1 (N / (U + 1)), (k : ℝ)⁻¹ * g ((k : ℝ) * x) *
          (ArithmeticFunction.moebiusRecipPartialSum (N / k) -
            ArithmeticFunction.moebiusRecipPartialSum U) =
        ∑ q ∈ (Finset.Icc 1 (N / (U + 1))).sigma (fun k ↦ Finset.Icc (U + 1) (N / k)),
          (q.1 : ℝ)⁻¹ * g ((q.1 : ℝ) * x) *
            ((ArithmeticFunction.moebius q.2 : ℝ) / (q.2 : ℝ)) := by
    have hdiff (k : ℕ) (hk : k ∈ Finset.Icc 1 (N / (U + 1))) :
        ArithmeticFunction.moebiusRecipPartialSum (N / k) -
            ArithmeticFunction.moebiusRecipPartialSum U =
          ∑ d ∈ Finset.Icc (U + 1) (N / k), (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) := by
      have hk' := (Finset.mem_Icc.mp hk).2
      have hmul : (U + 1) * k ≤ N :=
        (Nat.mul_le_mul_left (U + 1) hk').trans (Nat.mul_div_le N (U + 1))
      have hle : U + 1 ≤ N / k := (Nat.le_div_iff_mul_le (Finset.mem_Icc.mp hk).1).mpr
        (by simpa [mul_comm] using hmul)
      rw [ArithmeticFunction.moebiusRecipPartialSum_def,
        ArithmeticFunction.moebiusRecipPartialSum_def]
      have hunion : Finset.Icc 1 (N / k) = Finset.Icc 1 U ∪ Finset.Icc (U + 1) (N / k) := by
        ext d
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj : Disjoint (Finset.Icc 1 U) (Finset.Icc (U + 1) (N / k)) := by
        rw [Finset.disjoint_left]
        intro d h1d h2d
        simp only [Finset.mem_Icc] at h1d h2d
        omega
      rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [hdiff k hk, Finset.mul_sum]]
    exact Finset.sum_sigma' (Finset.Icc 1 (N / (U + 1))) (fun k ↦ Finset.Icc (U + 1) (N / k))
      (fun k d ↦ (k : ℝ)⁻¹ * g ((k : ℝ) * x) *
        ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)))
  rw [h2']
  refine Finset.sum_bij (fun p _ ↦ (⟨p.2, p.1⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨d, k⟩ := p
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hp
    have hdk : d * k ≤ N :=
      (Nat.mul_le_mul_left d hp.2.2).trans (Nat.mul_div_le N d)
    have hUk : (U + 1) * k ≤ N :=
      (Nat.mul_le_mul_right k hp.1.1).trans hdk
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hp.2.1,
      (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using hUk)⟩,
      Finset.mem_Icc.mpr ⟨hp.1.1, (Nat.le_div_iff_mul_le hp.2.1).mpr hdk⟩⟩
  · intro p₁ _ p₂ _ heq
    obtain ⟨d₁, k₁⟩ := p₁
    obtain ⟨d₂, k₂⟩ := p₂
    have hk : k₁ = k₂ := congrArg Sigma.fst heq
    have hd : d₁ = d₂ := by simpa only [hk] using eq_of_heq (Sigma.ext_iff.mp heq).2
    exact Sigma.ext hd (heq_of_eq hk)
  · intro q hq
    obtain ⟨k, d⟩ := q
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hq
    have hkd : k * d ≤ N := (Nat.mul_le_mul_left k hq.2.2).trans (Nat.mul_div_le N k)
    have hd_pos : 0 < d := lt_of_lt_of_le (Nat.succ_pos U) hq.2.1
    have hdN : d ≤ N := (Nat.le_mul_of_pos_left d hq.1.1).trans hkd
    have hkN : k ≤ N / d := (Nat.le_div_iff_mul_le hd_pos).mpr
      (by simpa [mul_comm] using hkd)
    exact ⟨⟨d, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hq.2.1, hdN⟩,
      Finset.mem_Icc.mpr ⟨hq.1.1, hkN⟩⟩, rfl⟩
  · intro p _
    obtain ⟨d, k⟩ := p
    dsimp only
    rw [div_eq_mul_inv]
    ring

private lemma tendsto_one_add_log_div_sq_log_floor_half_sqrt :
    Filter.Tendsto
      (fun N : ℕ ↦ (1 + Real.log ((N : ℝ) + 1)) / (Real.log (⌊Real.sqrt N / 2⌋₊ : ℝ)) ^ 2)
      Filter.atTop (nhds 0) := by
  have hlog_div : ∀ᶠ N : ℕ in Filter.atTop,
      (1 + Real.log ((N : ℝ) + 1)) / (Real.log (⌊Real.sqrt N / 2⌋₊ : ℝ)) ^ 2 ≤
        32 / Real.log (N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 256] with N hN
    have hN256 : (256 : ℝ) ≤ N := by exact_mod_cast hN
    have h256_eq : (16 : ℝ) = Real.sqrt 256 := by
      rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt16 : (16 : ℝ) ≤ Real.sqrt N := by
      rw [h256_eq]
      exact Real.sqrt_le_sqrt hN256
    have hU_ge4 : (4 : ℝ) ≤ ⌊Real.sqrt N / 2⌋₊ := by
      have h1 : (4 : ℝ) ≤ Real.sqrt N / 2 := by linarith
      have h2 : 4 ≤ ⌊Real.sqrt N / 2⌋₊ := Nat.le_floor h1
      exact_mod_cast h2
    have hU_ge_quart : Real.sqrt N / 4 ≤ (⌊Real.sqrt N / 2⌋₊ : ℝ) := by
      have hlt : Real.sqrt N / 2 - 1 < (⌊Real.sqrt N / 2⌋₊ : ℝ) := Nat.sub_one_lt_floor _
      linarith
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    have hlogN_ge4 : 4 ≤ Real.log (N : ℝ) := by
      have h_e4 : Real.exp 4 < (256 : ℝ) := by
        calc
          Real.exp 4 = (Real.exp 1) ^ 4 := by
            rw [← Real.exp_nat_mul]
            norm_num
          _ < (2.8 : ℝ) ^ 4 := pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans (by norm_num))
              (Real.exp_pos 1).le (by norm_num)
          _ < 256 := by norm_num
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) (by linarith)
    have hlogU_ge : Real.log (N : ℝ) / 4 ≤ Real.log (⌊Real.sqrt N / 2⌋₊ : ℝ) := by
      have hpow : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (⌊Real.sqrt N / 2⌋₊ : ℝ) := by
        have h1 : Real.sqrt N / 4 = (N : ℝ) ^ (1 / 2 : ℝ) / 4 := by rw [Real.sqrt_eq_rpow]
        have h2 : (N : ℝ) ^ (1 / 4 : ℝ) * 4 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
          have hN4 : (4 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
            calc
              (4 : ℝ) = ((4 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
                  rw [← Real.rpow_mul (by norm_num)]
                  norm_num
              _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) (by linarith)
                  (by norm_num)
          have hmul : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add (by linarith)]
            norm_num
          nlinarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ N) (1 / 4 : ℝ)]
        linarith
      have hlg := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hpow
      rwa [Real.log_rpow (by linarith), mul_comm, ← div_eq_mul_one_div] at hlg
    have hlogU_pos : 0 < Real.log (⌊Real.sqrt N / 2⌋₊ : ℝ) := by linarith
    have hnum : 1 + Real.log ((N : ℝ) + 1) ≤ 2 * Real.log (N : ℝ) := by
      have hN2 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith
      have hlg := Real.log_le_log (by linarith) hN2
      rw [Real.log_mul two_ne_zero (by linarith)] at hlg
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    have hden : (Real.log (N : ℝ)) ^ 2 / 16 ≤ (Real.log (⌊Real.sqrt N / 2⌋₊ : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hlogU_ge 2
      linarith [this]
    calc
      (1 + Real.log ((N : ℝ) + 1)) / (Real.log (⌊Real.sqrt N / 2⌋₊ : ℝ)) ^ 2
        ≤ (2 * Real.log (N : ℝ)) / ((Real.log (N : ℝ)) ^ 2 / 16) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 32 / Real.log (N : ℝ) := by
          field_simp [hlogN_pos.ne']
          ring
  have h32 : Filter.Tendsto (fun N : ℕ ↦ (32 : ℝ) / Real.log (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm' ?_ h32
  filter_upwards [Filter.eventually_ge_atTop 256, hlog_div] with N hN hdiv
  have hN256 : (256 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN1 : 0 ≤ 1 + Real.log ((N : ℝ) + 1) := by
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (N : ℝ) + 1)]
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg (div_nonneg hlogN1 (sq_nonneg _))]
  exact hdiv

private lemma theorem3_part2_bound {g : ℝ → ℝ} {x B C₂ ε : ℝ} (hB_pos : 0 < B)
    (hC₂_pos : 0 < C₂) (hg_bd : ∀ t : ℝ, |g t| ≤ B)
    (hM₂ : ∀ N : ℕ, 3 ≤ N →
      |ArithmeticFunction.moebiusRecipPartialSum N| ≤ C₂ / (Real.log (N : ℝ)) ^ (2 : ℝ))
    {U N : ℕ} (hU_ge3 : 3 ≤ U)
    (hlog_inv_lt : (1 + Real.log ((N : ℝ) + 1)) / (Real.log (U : ℝ)) ^ 2 <
      ε / (4 * (3 * C₂ * B + 1))) :
    |∑ d ∈ Finset.Icc (U + 1) N, (ArithmeticFunction.moebius d : ℝ) * (d : ℝ)⁻¹ *
        ∑ k ∈ Finset.Icc 1 (N / d), (k : ℝ)⁻¹ * g ((k : ℝ) * x)| < ε / 4 := by
  rw [hyperbola_tail_reindexing g x U N]
  calc
    |∑ k ∈ Finset.Icc 1 (N / (U + 1)), (k : ℝ)⁻¹ * g ((k : ℝ) * x) *
        (ArithmeticFunction.moebiusRecipPartialSum (N / k) -
          ArithmeticFunction.moebiusRecipPartialSum U)|
      ≤ ∑ k ∈ Finset.Icc 1 (N / (U + 1)), |(k : ℝ)⁻¹ * g ((k : ℝ) * x) *
          (ArithmeticFunction.moebiusRecipPartialSum (N / k) -
            ArithmeticFunction.moebiusRecipPartialSum U)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 (N / (U + 1)),
          ((k : ℝ)⁻¹ * B) * (2 * C₂ / (Real.log (U : ℝ)) ^ 2) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))]
        have hk' := Finset.mem_Icc.mp hk
        have hUk : U + 1 ≤ N / k := by
          have hmul : (U + 1) * k ≤ N :=
            (Nat.mul_le_mul_left (U + 1) hk'.2).trans (Nat.mul_div_le N (U + 1))
          exact (Nat.le_div_iff_mul_le hk'.1).mpr (by simpa [mul_comm] using hmul)
        have hM_Nk := hM₂ (N / k) (by omega)
        have hM_U := hM₂ U hU_ge3
        have hU_r : (3 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU_ge3
        have hNk_r : (U : ℝ) ≤ ((N / k : ℕ) : ℝ) := by exact_mod_cast (by omega : U ≤ N / k)
        have hlogU_pos : 0 < Real.log (U : ℝ) := Real.log_pos (by linarith)
        have hlog_mono : (Real.log (U : ℝ)) ^ 2 ≤ (Real.log ((N / k : ℕ) : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hlogU_pos.le (Real.log_le_log (by linarith) hNk_r) 2
        have hM_Nk' : |ArithmeticFunction.moebiusRecipPartialSum (N / k)| ≤
            C₂ / (Real.log (U : ℝ)) ^ 2 := by
          refine hM_Nk.trans ?_
          rw [Real.rpow_two]
          exact div_le_div_of_nonneg_left hC₂_pos.le (by positivity) hlog_mono
        have hM_U' : |ArithmeticFunction.moebiusRecipPartialSum U| ≤
            C₂ / (Real.log (U : ℝ)) ^ 2 := by
          simpa only [Real.rpow_two] using hM_U
        have hdiff_M :
            |ArithmeticFunction.moebiusRecipPartialSum (N / k) -
                ArithmeticFunction.moebiusRecipPartialSum U| ≤
              2 * C₂ / (Real.log (U : ℝ)) ^ 2 := by
          calc
            |ArithmeticFunction.moebiusRecipPartialSum (N / k) -
                ArithmeticFunction.moebiusRecipPartialSum U|
              ≤ |ArithmeticFunction.moebiusRecipPartialSum (N / k)| +
                  |ArithmeticFunction.moebiusRecipPartialSum U| := abs_sub _ _
            _ ≤ C₂ / (Real.log (U : ℝ)) ^ 2 + C₂ / (Real.log (U : ℝ)) ^ 2 :=
                add_le_add hM_Nk' hM_U'
            _ = 2 * C₂ / (Real.log (U : ℝ)) ^ 2 := by ring
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hg_bd _) (inv_nonneg.mpr (Nat.cast_nonneg k)))
          hdiff_M (abs_nonneg _) (by positivity)
    _ = (∑ k ∈ Finset.Icc 1 (N / (U + 1)), (k : ℝ)⁻¹) *
          (B * (2 * C₂ / (Real.log (U : ℝ)) ^ 2)) := by
        simp_rw [Finset.sum_mul, mul_assoc]
    _ ≤ (1 + Real.log ((N : ℝ) + 1)) * (B * (2 * C₂ / (Real.log (U : ℝ)) ^ 2)) := by
        have hsub : Finset.Icc 1 (N / (U + 1)) ⊆ Finset.Icc 1 N :=
          Finset.Icc_subset_Icc_right (Nat.div_le_self N (U + 1))
        have h1 : ∑ k ∈ Finset.Icc 1 (N / (U + 1)), (k : ℝ)⁻¹ ≤ ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
        exact mul_le_mul_of_nonneg_right (h1.trans (sum_inv_Icc_le_one_add_log N)) (by positivity)
    _ = (2 * C₂ * B) * ((1 + Real.log ((N : ℝ) + 1)) / (Real.log (U : ℝ)) ^ 2) := by ring
    _ ≤ (3 * C₂ * B + 1) * ((1 + Real.log ((N : ℝ) + 1)) / (Real.log (U : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hC₂_pos.le hB_pos.le])
          (div_nonneg (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (N : ℝ) + 1)])
            (sq_nonneg _))
    _ < (3 * C₂ * B + 1) * (ε / (4 * (3 * C₂ * B + 1))) :=
        mul_lt_mul_of_pos_left hlog_inv_lt (by positivity)
    _ = ε / 4 := by
        have hne : 3 * C₂ * B + 1 ≠ 0 := by positivity
        field_simp [hne]

private lemma theorem3_small_d_bound {g : ℝ → ℝ} {x ε : ℝ} (hε : 0 < ε)
    {D₀ K₀ N : ℕ} (hNK : (K₀ + 2) * D₀ ≤ N)
    (hK₀ : ∀ m : ℕ, K₀ ≤ m →
      dist ((m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, g ((k : ℝ) * x)) 0 <
        ε / (16 * ((∑ d ∈ Finset.Icc 1 D₀, |ArithmeticFunction.moebiusRecipPartialSum d|) + 1))) :
    |∑ d ∈ Finset.Ico 1 D₀, ArithmeticFunction.moebiusRecipPartialSum d *
        ((∑ k ∈ Finset.Icc 1 (N / d), (k : ℝ)⁻¹ * g ((k : ℝ) * x)) -
          ∑ k ∈ Finset.Icc 1 (N / (d + 1)), (k : ℝ)⁻¹ * g ((k : ℝ) * x))| ≤ ε / 4 := by
  let G : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.Icc 1 m, g ((k : ℝ) * x)
  let H : ℕ → ℝ := fun M ↦ ∑ k ∈ Finset.Icc 1 M, (k : ℝ)⁻¹ * g ((k : ℝ) * x)
  let sumA_D0 : ℝ := ∑ d ∈ Finset.Icc 1 D₀, |ArithmeticFunction.moebiusRecipPartialSum d|
  let η : ℝ := ε / (16 * (sumA_D0 + 1))
  have hsum_nn : 0 ≤ sumA_D0 := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hη_pos : 0 < η := div_pos hε (mul_pos (by norm_num) (by linarith))
  have hdiff_d (d : ℕ) (hd : d ∈ Finset.Ico 1 D₀) : |H (N / d) - H (N / (d + 1))| ≤ 4 * η := by
    rw [Finset.mem_Ico] at hd
    let M₁ : ℕ := N / (d + 1)
    let M₂ : ℕ := N / d
    have hM₁₂ : M₁ ≤ M₂ := Nat.div_le_div_left (Nat.le_succ d) hd.1
    rcases eq_or_lt_of_le hM₁₂ with heq | hlt
    · simp only [M₁, M₂] at heq
      rw [heq, sub_self, abs_zero]
      exact mul_nonneg (by norm_num) hη_pos.le
    · have hM₁_ge_K₀ : K₀ ≤ M₁ := by
        have h1 : (K₀ + 2) * (d + 1) ≤ N :=
          (Nat.mul_le_mul_left (K₀ + 2) hd.2).trans hNK
        have h2 : K₀ + 2 ≤ N / (d + 1) :=
          (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mpr (by simpa [mul_comm] using h1)
        omega
      have hM₁_ge2 : 2 ≤ M₁ := by
        have h1 : (K₀ + 2) * (d + 1) ≤ N :=
          (Nat.mul_le_mul_left (K₀ + 2) hd.2).trans hNK
        have h2 : K₀ + 2 ≤ N / (d + 1) :=
          (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mpr (by simpa [mul_comm] using h1)
        omega
      have hM₂_le : M₂ ≤ 2 * M₁ + 2 := by
        have hd2 : d + 1 ≤ 2 * d := by omega
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd.1
        have h1 : (M₂ : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
          have := Nat.div_mul_le_self N d
          exact (le_div_iff₀ hd_pos).mpr (by exact_mod_cast this)
        have h2 : (N : ℝ) / ((d : ℝ) + 1) < (M₁ : ℝ) + 1 := by
          have hlt_r : (N : ℝ) < ((M₁ : ℝ) + 1) * ((d : ℝ) + 1) := by
            have h_nat : N < (M₁ + 1) * (d + 1) := by
              simpa only [Nat.succ_eq_add_one] using
                Nat.lt_mul_of_div_lt (Nat.lt_succ_self M₁) (Nat.succ_pos d)
            exact_mod_cast h_nat
          exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 1)).mpr hlt_r
        have h3 : (N : ℝ) / (d : ℝ) ≤ 2 * ((N : ℝ) / ((d : ℝ) + 1)) := by
          have hd2_r : (d : ℝ) + 1 ≤ 2 * (d : ℝ) := by exact_mod_cast hd2
          rw [← mul_div_assoc, div_le_div_iff₀ hd_pos (by positivity)]
          nlinarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
        have h4 : (M₂ : ℝ) ≤ 2 * (M₁ : ℝ) + 2 := by linarith
        exact_mod_cast h4
      have habel := abel_sum_Ioc_real (fun k ↦ g ((k : ℝ) * x)) (fun k ↦ (k : ℝ)⁻¹) hlt
      have hH_sub : H M₂ - H M₁ = ∑ k ∈ Finset.Ioc M₁ M₂, (k : ℝ)⁻¹ * g ((k : ℝ) * x) := by
        dsimp only [H]
        have hunion : Finset.Icc 1 M₂ = Finset.Icc 1 M₁ ∪ Finset.Ioc M₁ M₂ := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
          omega
        have hdisj : Disjoint (Finset.Icc 1 M₁) (Finset.Ioc M₁ M₂) := by
          rw [Finset.disjoint_left]
          intro k h1 h2
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
          omega
        rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
      rw [hH_sub]
      have hcomm :
          ∑ k ∈ Finset.Ioc M₁ M₂, (k : ℝ)⁻¹ * g ((k : ℝ) * x) =
            ∑ k ∈ Finset.Ioc M₁ M₂, g ((k : ℝ) * x) * (k : ℝ)⁻¹ :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hcomm, habel]
      have hG_bd (m : ℕ) (hm : M₁ ≤ m) : |G m| ≤ η * (m : ℝ) := by
        have hmK : K₀ ≤ m := hM₁_ge_K₀.trans hm
        have hm1 : 1 ≤ m := by omega
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
        have hd_m := hK₀ m hmK
        rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)] at hd_m
        exact ((inv_mul_le_iff₀ hm_pos).mp hd_m.le).trans_eq (mul_comm _ _)
      have hterm1 : |G M₂ * (M₂ : ℝ)⁻¹| ≤ η := by
        have hM₂_pos : (0 : ℝ) < M₂ := Nat.cast_pos.mpr (by omega)
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hM₂_pos.le)]
        exact (mul_le_mul_of_nonneg_right (hG_bd M₂ hM₁₂) (inv_nonneg.mpr hM₂_pos.le)).trans_eq
          (by field_simp [hM₂_pos.ne'])
      have hterm2 : |G M₁ * ((M₁ + 1 : ℕ) : ℝ)⁻¹| ≤ η := by
        have hM₁_pos : (0 : ℝ) < M₁ := Nat.cast_pos.mpr (by omega)
        have hM₁1_pos : (0 : ℝ) < ((M₁ + 1 : ℕ) : ℝ) := by positivity
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hM₁1_pos.le)]
        have hle1 : (M₁ : ℝ) * ((M₁ + 1 : ℕ) : ℝ)⁻¹ ≤ 1 :=
          (mul_inv_le_iff₀ hM₁1_pos).mpr (by push_cast; linarith)
        calc
          |G M₁| * ((M₁ + 1 : ℕ) : ℝ)⁻¹
            ≤ (η * (M₁ : ℝ)) * ((M₁ + 1 : ℕ) : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right (hG_bd M₁ le_rfl) (inv_nonneg.mpr hM₁1_pos.le)
          _ = η * ((M₁ : ℝ) * ((M₁ + 1 : ℕ) : ℝ)⁻¹) := by ring
          _ ≤ η * 1 := mul_le_mul_of_nonneg_left hle1 hη_pos.le
          _ = η := mul_one _
      have hterm3 :
          |∑ k ∈ Finset.Icc (M₁ + 1) (M₂ - 1),
              G k * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹)| ≤ 2 * η := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          ∑ k ∈ Finset.Icc (M₁ + 1) (M₂ - 1), |G k * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹)|
            ≤ ∑ k ∈ Finset.Icc (M₁ + 1) (M₂ - 1), η * (M₁ : ℝ)⁻¹ := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                rw [Finset.mem_Icc] at hk
                have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
                have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
                have hsub_nn : 0 ≤ (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ := by
                  rw [sub_nonneg]
                  exact inv_anti₀ hk_pos (by push_cast; linarith)
                rw [abs_mul, abs_of_nonneg hsub_nn]
                have h1 : |G k| * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) ≤
                    (η * (k : ℝ)) * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) :=
                  mul_le_mul_of_nonneg_right (hG_bd k (by omega)) hsub_nn
                have h2 : (k : ℝ) * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) =
                    ((k + 1 : ℕ) : ℝ)⁻¹ := by
                  push_cast
                  field_simp [hk_pos.ne']
                  ring
                have h3 : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ (M₁ : ℝ)⁻¹ :=
                  inv_anti₀ (by positivity) (by exact_mod_cast (by omega : M₁ ≤ k + 1))
                calc
                  |G k| * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹)
                    ≤ (η * (k : ℝ)) * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) := h1
                  _ = η * ((k + 1 : ℕ) : ℝ)⁻¹ := by rw [mul_assoc, h2]
                  _ ≤ η * (M₁ : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h3 hη_pos.le
          _ = (((Finset.Icc (M₁ + 1) (M₂ - 1)).card : ℝ) * (M₁ : ℝ)⁻¹) * η := by
              rw [Finset.sum_const, nsmul_eq_mul]
              ring
          _ ≤ 2 * η := by
              refine mul_le_mul_of_nonneg_right ?_ hη_pos.le
              have hcard : (Finset.Icc (M₁ + 1) (M₂ - 1)).card ≤ 2 * M₁ := by
                rw [Nat.card_Icc]
                omega
              have hM₁_pos : (0 : ℝ) < M₁ := Nat.cast_pos.mpr (by omega)
              calc
                ((Finset.Icc (M₁ + 1) (M₂ - 1)).card : ℝ) * (M₁ : ℝ)⁻¹
                  ≤ (2 * (M₁ : ℝ)) * (M₁ : ℝ)⁻¹ :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (inv_nonneg.mpr hM₁_pos.le)
                _ = 2 := by field_simp [hM₁_pos.ne']
      change |G M₂ * (M₂ : ℝ)⁻¹ - G M₁ * ((M₁ + 1 : ℕ) : ℝ)⁻¹ +
        ∑ k ∈ Finset.Icc (M₁ + 1) (M₂ - 1), G k * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹)| ≤ 4 * η
      calc
        |G M₂ * (M₂ : ℝ)⁻¹ - G M₁ * ((M₁ + 1 : ℕ) : ℝ)⁻¹ +
            ∑ k ∈ Finset.Icc (M₁ + 1) (M₂ - 1), G k * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹)|
          ≤ |G M₂ * (M₂ : ℝ)⁻¹ - G M₁ * ((M₁ + 1 : ℕ) : ℝ)⁻¹| +
              |∑ k ∈ Finset.Icc (M₁ + 1) (M₂ - 1), G k * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹)| :=
            abs_add_le _ _
        _ ≤ (|G M₂ * (M₂ : ℝ)⁻¹| + |G M₁ * ((M₁ + 1 : ℕ) : ℝ)⁻¹|) + 2 * η :=
            add_le_add (abs_sub _ _) hterm3
        _ ≤ (η + η) + 2 * η := add_le_add (add_le_add hterm1 hterm2) le_rfl
        _ = 4 * η := by ring
  calc
    |∑ d ∈ Finset.Ico 1 D₀, ArithmeticFunction.moebiusRecipPartialSum d *
        (H (N / d) - H (N / (d + 1)))|
      ≤ ∑ d ∈ Finset.Ico 1 D₀, |ArithmeticFunction.moebiusRecipPartialSum d *
          (H (N / d) - H (N / (d + 1)))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.Ico 1 D₀, |ArithmeticFunction.moebiusRecipPartialSum d| * (4 * η) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hdiff_d d hd) (abs_nonneg _)
    _ = (∑ d ∈ Finset.Ico 1 D₀, |ArithmeticFunction.moebiusRecipPartialSum d|) * (4 * η) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ sumA_D0 * (4 * η) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by norm_num) hη_pos.le)
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Icc_self) (fun _ _ _ ↦ abs_nonneg _)
    _ ≤ (sumA_D0 + 1) * (4 * (ε / (16 * (sumA_D0 + 1)))) := by
        refine mul_le_mul (by linarith) le_rfl (mul_nonneg (by norm_num) hη_pos.le) (by positivity)
    _ = ε / 4 := by
        have hne : sumA_D0 + 1 ≠ 0 := by positivity
        field_simp [hne]
        norm_num

private lemma theorem3_tail_d_bound {g : ℝ → ℝ} {x B C₂ ε : ℝ} (hε : 0 < ε) (hB_pos : 0 < B)
    (hC₂_pos : 0 < C₂) (hg_bd : ∀ t : ℝ, |g t| ≤ B)
    (hM₂ : ∀ N : ℕ, 3 ≤ N →
      |ArithmeticFunction.moebiusRecipPartialSum N| ≤ C₂ / (Real.log (N : ℝ)) ^ (2 : ℝ))
    {D₀ U N : ℕ} (hD₀_ge3 : 3 ≤ D₀) (hN100 : 100 ≤ N)
    (hU_def : U = ⌊Real.sqrt N / 2⌋₊)
    (hD₀_tail : ∑' k : ℕ, 1 / (((k + D₀ : ℕ) : ℝ) * (Real.log ((k + D₀ : ℕ) : ℝ)) ^ 2) <
      ε / (8 * (2 * C₂ * B + 1))) :
    |∑ d ∈ Finset.Ico D₀ U, ArithmeticFunction.moebiusRecipPartialSum d *
        ((∑ k ∈ Finset.Icc 1 (N / d), (k : ℝ)⁻¹ * g ((k : ℝ) * x)) -
          ∑ k ∈ Finset.Icc 1 (N / (d + 1)), (k : ℝ)⁻¹ * g ((k : ℝ) * x))| ≤ ε / 4 := by
  let H : ℕ → ℝ := fun M ↦ ∑ k ∈ Finset.Icc 1 M, (k : ℝ)⁻¹ * g ((k : ℝ) * x)
  have hdiff_tail (d : ℕ) (hd : d ∈ Finset.Ico D₀ U) :
      |H (N / d) - H (N / (d + 1))| ≤ 2 * B / (d : ℝ) := by
    rw [Finset.mem_Ico] at hd
    have hd1 : 1 ≤ d := by omega
    have hdiv_le : N / (d + 1) ≤ N / d := Nat.div_le_div_left (Nat.le_succ d) hd1
    have hH_sub : H (N / d) - H (N / (d + 1)) =
        ∑ k ∈ Finset.Ioc (N / (d + 1)) (N / d), (k : ℝ)⁻¹ * g ((k : ℝ) * x) := by
      dsimp only [H]
      have hunion : Finset.Icc 1 (N / d) =
          Finset.Icc 1 (N / (d + 1)) ∪ Finset.Ioc (N / (d + 1)) (N / d) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
        have h0 : 0 ≤ N / (d + 1) := Nat.zero_le _
        have := hdiv_le
        omega
      have hdisj : Disjoint (Finset.Icc 1 (N / (d + 1))) (Finset.Ioc (N / (d + 1)) (N / d)) := by
        rw [Finset.disjoint_left]
        intro k h1 h2
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
        omega
      rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
    rw [hH_sub]
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hterm_le (k : ℕ) (hk : k ∈ Finset.Ioc (N / (d + 1)) (N / d)) :
        |(k : ℝ)⁻¹ * g ((k : ℝ) * x)| ≤ B * (((d : ℝ) + 1) / (N : ℝ)) := by
      rw [Finset.mem_Ioc] at hk
      have hk_gt : (N : ℝ) / ((d : ℝ) + 1) < (k : ℝ) := by
        have hlt : N < (N / (d + 1) + 1) * (d + 1) := by
          simpa only [Nat.succ_eq_add_one] using
            Nat.lt_mul_of_div_lt (Nat.lt_succ_self (N / (d + 1))) (Nat.succ_pos d)
        have hlt_r : (N : ℝ) < ((N / (d + 1) + 1 : ℕ) : ℝ) * ((d : ℝ) + 1) := by
          exact_mod_cast hlt
        have hle_k : ((N / (d + 1) + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
        have hlt_k : (N : ℝ) < (k : ℝ) * ((d : ℝ) + 1) :=
          hlt_r.trans_le (mul_le_mul_of_nonneg_right hle_k (by positivity))
        exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 1)).mpr hlt_k
      have hinv_le : (k : ℝ)⁻¹ ≤ ((d : ℝ) + 1) / (N : ℝ) := by
        have := inv_anti₀ (div_pos hN_pos (by positivity)) hk_gt.le
        simpa only [inv_div] using this
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))]
      exact (mul_le_mul hinv_le (hg_bd _) (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
    have hcard_le : ((Finset.Ioc (N / (d + 1)) (N / d)).card : ℝ) ≤
        (N : ℝ) / ((d : ℝ) * ((d : ℝ) + 1)) + 1 := by
      rw [Nat.card_Ioc, Nat.cast_sub hdiv_le]
      have h1 : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
        have := Nat.div_mul_le_self N d
        exact (le_div_iff₀ hd_pos).mpr (by exact_mod_cast this)
      have h2 : (N : ℝ) / ((d : ℝ) + 1) - 1 < ((N / (d + 1) : ℕ) : ℝ) := by
        have hlt : N < (N / (d + 1) + 1) * (d + 1) := by
          simpa only [Nat.succ_eq_add_one] using
            Nat.lt_mul_of_div_lt (Nat.lt_succ_self (N / (d + 1))) (Nat.succ_pos d)
        have hlt_r : (N : ℝ) < (((N / (d + 1) : ℕ) : ℝ) + 1) * ((d : ℝ) + 1) := by
          exact_mod_cast hlt
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 1)).mpr hlt_r
        linarith
      have h3 : (N : ℝ) / (d : ℝ) - (N : ℝ) / ((d : ℝ) + 1) =
          (N : ℝ) / ((d : ℝ) * ((d : ℝ) + 1)) := by
        field_simp [hd_pos.ne']
        ring
      linarith
    have hdd1_le_N : (d : ℝ) * ((d : ℝ) + 1) ≤ (N : ℝ) := by
      have hdU : (d : ℝ) ≤ Real.sqrt N / 2 := by
        have hd_le_U : (d : ℝ) ≤ (U : ℝ) := by exact_mod_cast hd.2.le
        rw [hU_def] at hd_le_U
        exact hd_le_U.trans (Nat.floor_le (by positivity))
      have h100 : (100 : ℝ) ≤ N := by exact_mod_cast hN100
      have h4_eq : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hsqrt2 : (2 : ℝ) ≤ Real.sqrt N := by
        rw [h4_eq]
        exact Real.sqrt_le_sqrt (by linarith)
      have hd1_le : (d : ℝ) + 1 ≤ Real.sqrt N := by linarith
      calc
        (d : ℝ) * ((d : ℝ) + 1) ≤ (Real.sqrt N / 2) * Real.sqrt N :=
          mul_le_mul hdU hd1_le (by positivity) (by positivity)
        _ = (Real.sqrt N) ^ 2 / 2 := by ring
        _ = (N : ℝ) / 2 := by rw [Real.sq_sqrt hN_pos.le]
        _ ≤ (N : ℝ) := by linarith
    calc
      |∑ k ∈ Finset.Ioc (N / (d + 1)) (N / d), (k : ℝ)⁻¹ * g ((k : ℝ) * x)|
        ≤ ∑ k ∈ Finset.Ioc (N / (d + 1)) (N / d), |(k : ℝ)⁻¹ * g ((k : ℝ) * x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Ioc (N / (d + 1)) (N / d), B * (((d : ℝ) + 1) / (N : ℝ)) :=
          Finset.sum_le_sum hterm_le
      _ = ((Finset.Ioc (N / (d + 1)) (N / d)).card : ℝ) * (B * (((d : ℝ) + 1) / (N : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) / ((d : ℝ) * ((d : ℝ) + 1)) + 1) * (B * (((d : ℝ) + 1) / (N : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = B * (1 / (d : ℝ) + ((d : ℝ) + 1) / (N : ℝ)) := by
          field_simp [hd_pos.ne', hN_pos.ne']
      _ ≤ B * (1 / (d : ℝ) + 1 / (d : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hB_pos.le
          rw [div_le_div_iff₀ hN_pos hd_pos]
          linarith
      _ = 2 * B / (d : ℝ) := by ring
  calc
    |∑ d ∈ Finset.Ico D₀ U, ArithmeticFunction.moebiusRecipPartialSum d *
        (H (N / d) - H (N / (d + 1)))|
      ≤ ∑ d ∈ Finset.Ico D₀ U, |ArithmeticFunction.moebiusRecipPartialSum d *
          (H (N / d) - H (N / (d + 1)))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.Ico D₀ U,
          (C₂ / (Real.log (d : ℝ)) ^ 2) * (2 * B / (d : ℝ)) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        rw [abs_mul]
        have hd3 : 3 ≤ d := hD₀_ge3.trans (Finset.mem_Ico.mp hd).1
        have hMd := hM₂ d hd3
        rw [Real.rpow_two] at hMd
        exact mul_le_mul hMd (hdiff_tail d hd) (abs_nonneg _) (by positivity)
    _ = (2 * C₂ * B) * ∑ d ∈ Finset.Ico D₀ U,
          1 / ((d : ℝ) * (Real.log (d : ℝ)) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        ring
    _ ≤ (2 * C₂ * B) * ∑' k : ℕ,
          1 / (((k + D₀ : ℕ) : ℝ) * (Real.log ((k + D₀ : ℕ) : ℝ)) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have htail_sum : Summable (fun k : ℕ ↦
            1 / (((k + D₀ : ℕ) : ℝ) * (Real.log ((k + D₀ : ℕ) : ℝ)) ^ 2)) :=
          (summable_nat_add_iff D₀).mpr ArithmeticFunction.summable_one_div_mul_log_sq
        have hfin_eq : ∑ d ∈ Finset.Ico D₀ U, 1 / ((d : ℝ) * (Real.log (d : ℝ)) ^ 2) =
            ∑ k ∈ Finset.range (U - D₀),
              1 / (((k + D₀ : ℕ) : ℝ) * (Real.log ((k + D₀ : ℕ) : ℝ)) ^ 2) := by
          refine Finset.sum_nbij (fun d ↦ d - D₀) ?_ ?_ ?_ ?_
          · intro d hd
            simp only [Finset.mem_Ico, Finset.mem_range] at hd ⊢
            omega
          · intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
            dsimp only at hab
            omega
          · intro k hk
            simp only [Finset.mem_coe, Finset.mem_range] at hk
            exact ⟨k + D₀, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
              by dsimp only; omega⟩
          · intro d hd
            simp only [Finset.mem_Ico] at hd
            rw [Nat.sub_add_cancel hd.1]
        rw [hfin_eq]
        exact htail_sum.sum_le_tsum _ (fun _ _ ↦ by positivity)
    _ ≤ (2 * C₂ * B + 1) * (ε / (8 * (2 * C₂ * B + 1))) :=
        mul_le_mul (by linarith) hD₀_tail.le (tsum_nonneg fun _ ↦ by positivity) (by positivity)
    _ = ε / 8 := by
        have hne : 2 * C₂ * B + 1 ≠ 0 := by positivity
        field_simp [hne]
    _ ≤ ε / 4 := by linarith

/-- Wintner's irrational divisor-Möbius expansion: for any `1`-periodic Riemann-integrable
function `f : ℝ → ℝ` on `[0, 1]` and any irrational number `x : ℝ`,
`∑_{n=1}^∞ n⁻¹ ∑_{d ∣ n} μ(d) f(nx / d) = ∫_0^1 f(t) dt`. -/
theorem theorem3_wintner_irrational {f : ℝ → ℝ}
    (hper : Function.Periodic f 1) (hf : MeasureTheory.IsRiemannIntegrableOn f 0 1)
    {x : ℝ} (hx : Irrational x) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ * ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius d : ℝ) * f ((n : ℝ) * x / (d : ℝ)))
      Filter.atTop (nhds (∫ t in (0 : ℝ)..1, f t)) := by
  let I : ℝ := ∫ t in (0 : ℝ)..1, f t
  let g : ℝ → ℝ := fun t ↦ f t - I
  have hg_per : Function.Periodic g 1 := fun t ↦ by simp [g, hper t]
  have hg_riem : MeasureTheory.IsRiemannIntegrableOn g 0 1 :=
    hf.sub (MeasureTheory.isRiemannIntegrableOn_const I 0 1)
  have hg_int : ∫ t in (0 : ℝ)..1, g t = 0 := by
    have hint_f := (hf.intervalIntegrable zero_le_one)
    have hint_c : IntervalIntegrable (fun _ : ℝ ↦ I) volume 0 1 := intervalIntegrable_const
    simp only [g]
    rw [intervalIntegral.integral_sub hint_f hint_c]
    simp [I]
  obtain ⟨B0, hB0, hB_Icc⟩ := hg_riem.exists_bound_Icc zero_lt_one
  let B : ℝ := B0 + 1
  have hB_pos : 0 < B := by linarith
  have hg_bd (t : ℝ) : |g t| ≤ B := by
    have hfract : g t = g (Int.fract t) := by
      conv_lhs => rw [← Int.fract_add_floor t]
      simpa only [zsmul_eq_mul, mul_one] using hg_per.zsmul ⌊t⌋ (Int.fract t)
    rw [hfract]
    exact (hB_Icc _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩).trans (by linarith)
  let G : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.Icc 1 m, g ((k : ℝ) * x)
  let H : ℕ → ℝ := fun M ↦ ∑ k ∈ Finset.Icc 1 M, (k : ℝ)⁻¹ * g ((k : ℝ) * x)
  have hG_lim : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * G m) Filter.atTop (nhds 0) := by
    have h := Real.tendsto_cesaro_irrational_mul_of_isRiemannIntegrableOn_of_periodic
      hx hg_riem hg_per
    simpa only [hg_int] using h
  obtain ⟨C₂, hC₂_pos, hM₂⟩ := ArithmeticFunction.exists_moebiusRecipPartialSum_poly_bound 2
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_log : Filter.Tendsto
      (fun D : ℕ ↦ ∑' k : ℕ, 1 / (((k + D : ℕ) : ℝ) * (Real.log ((k + D : ℕ) : ℝ)) ^ 2))
      Filter.atTop (nhds 0) := by
    have hsum := ArithmeticFunction.summable_one_div_mul_log_sq
    have h0 := hsum.hasSum.tendsto_sum_nat
    have heq (D : ℕ) :
        ∑' k : ℕ, 1 / (((k + D : ℕ) : ℝ) * (Real.log ((k + D : ℕ) : ℝ)) ^ 2) =
          (∑' k : ℕ, 1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2)) -
            ∑ k ∈ Finset.range D, 1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2) := by
      have hadd := hsum.sum_add_tsum_nat_add D
      linarith
    simp_rw [heq]
    have hconst : Filter.Tendsto
        (fun _ : ℕ ↦ ∑' k : ℕ, 1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2))
        Filter.atTop (nhds (∑' k : ℕ, 1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2))) :=
      tendsto_const_nhds
    simpa only [sub_self] using hconst.sub h0
  obtain ⟨D₀_raw, hD₀_raw⟩ := Metric.tendsto_atTop.mp htail_log
    (ε / (8 * (2 * C₂ * B + 1))) (by positivity)
  let D₀ : ℕ := max D₀_raw 3
  have hD₀_ge3 : 3 ≤ D₀ := le_max_right _ _
  have hD₀_tail :
      ∑' k : ℕ, 1 / (((k + D₀ : ℕ) : ℝ) * (Real.log ((k + D₀ : ℕ) : ℝ)) ^ 2) <
        ε / (8 * (2 * C₂ * B + 1)) := by
    have hd := hD₀_raw D₀ (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at hd
    exact hd
  let sumA_D0 : ℝ := ∑ d ∈ Finset.Icc 1 D₀, |ArithmeticFunction.moebiusRecipPartialSum d|
  let η : ℝ := ε / (16 * (sumA_D0 + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hG_lim η hη_pos
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp tendsto_one_add_log_div_sq_log_floor_half_sqrt
    (ε / (4 * (3 * C₂ * B + 1))) (by positivity)
  let N_thresh : ℕ := max (max 100 N₁) (max ((K₀ + 2) * D₀) (4 * D₀ * D₀))
  refine ⟨N_thresh, fun N hN ↦ ?_⟩
  have hN100 : 100 ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNN1 : N₁ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hNK : (K₀ + 2) * D₀ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hND : 4 * D₀ * D₀ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  let U : ℕ := ⌊Real.sqrt N / 2⌋₊
  have hD₀_le_U : D₀ ≤ U := by
    refine Nat.le_floor ?_
    have hD₀_r : (D₀ : ℝ) * 2 ≤ Real.sqrt N := by
      have h_nat : (4 * D₀ * D₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hND
      have hsq : ((2 * D₀ : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) := by
        push_cast
        linarith
      have hsqrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity)] at hsqrt
      push_cast at hsqrt
      linarith
    linarith
  have hU_ge3 : 3 ≤ U := hD₀_ge3.trans hD₀_le_U
  have hUN : U ≤ N := by
    have h1 : (U : ℝ) ≤ Real.sqrt N / 2 := Nat.floor_le (by positivity)
    have h2 : Real.sqrt N ≤ (N : ℝ) := by
      have h100 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      have hsq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      calc
        Real.sqrt N ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (N : ℝ) := Real.sqrt_sq (by positivity)
    have h3 : (U : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast h3
  have hlog_inv_lt :
      (1 + Real.log ((N : ℝ) + 1)) / (Real.log (U : ℝ)) ^ 2 < ε / (4 * (3 * C₂ * B + 1)) := by
    have hd := hN₁ N hNN1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by
      linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (N : ℝ) + 1)]) (sq_nonneg _))] at hd
    exact hd
  have hreidx := abs_sum_divisors_moebius_reindexing g I x N (by omega)
  have hf_eq (t : ℝ) : f t = g t + I := by simp [g]
  have hsplit_U :
      ∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) * (d : ℝ)⁻¹ * H (N / d) =
        (∑ d ∈ Finset.Icc 1 U, (ArithmeticFunction.moebius d : ℝ) * (d : ℝ)⁻¹ * H (N / d)) +
          ∑ d ∈ Finset.Icc (U + 1) N,
            (ArithmeticFunction.moebius d : ℝ) * (d : ℝ)⁻¹ * H (N / d) := by
    have hunion : Finset.Icc 1 N = Finset.Icc 1 U ∪ Finset.Icc (U + 1) N := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 U) (Finset.Icc (U + 1) N) := by
      rw [Finset.disjoint_left]
      intro d h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      omega
    rw [hunion, Finset.sum_union hdisj]
  have hPart2_bd :
      |∑ d ∈ Finset.Icc (U + 1) N,
          (ArithmeticFunction.moebius d : ℝ) * (d : ℝ)⁻¹ * H (N / d)| < ε / 4 :=
    theorem3_part2_bound hB_pos hC₂_pos hg_bd hM₂ hU_ge3 hlog_inv_lt
  have hPart1_abel :
      ∑ d ∈ Finset.Icc 1 U, (ArithmeticFunction.moebius d : ℝ) * (d : ℝ)⁻¹ * H (N / d) =
        ArithmeticFunction.moebiusRecipPartialSum U * H (N / U) +
          ∑ d ∈ Finset.Ico 1 U, ArithmeticFunction.moebiusRecipPartialSum d *
            (H (N / d) - H (N / (d + 1))) := by
    have h1 := abel_sum_Icc_real (fun d ↦ (ArithmeticFunction.moebius d : ℝ) * (d : ℝ)⁻¹)
      (fun d ↦ H (N / d)) U
    have hsum_A (m : ℕ) :
        ∑ d ∈ Finset.Icc 1 m, (ArithmeticFunction.moebius d : ℝ) * (d : ℝ)⁻¹ =
          ArithmeticFunction.moebiusRecipPartialSum m := by
      rw [ArithmeticFunction.moebiusRecipPartialSum_def]
      refine Finset.sum_congr rfl fun d _ ↦ (div_eq_mul_inv _ _).symm
    simp_rw [hsum_A] at h1
    exact h1
  have hBdry_bd : |ArithmeticFunction.moebiusRecipPartialSum U * H (N / U)| ≤ ε / 4 := by
    rw [abs_mul]
    have hMU : |ArithmeticFunction.moebiusRecipPartialSum U| ≤ C₂ / (Real.log (U : ℝ)) ^ 2 := by
      simpa only [Real.rpow_two] using hM₂ U hU_ge3
    have hHU : |H (N / U)| ≤ B * (1 + Real.log ((N : ℝ) + 1)) := by
      have h1 : |H (N / U)| ≤ B * (1 + Real.log (((N / U : ℕ) : ℝ) + 1)) := by
        dsimp only [H]
        calc
          |∑ k ∈ Finset.Icc 1 (N / U), (k : ℝ)⁻¹ * g ((k : ℝ) * x)|
            ≤ ∑ k ∈ Finset.Icc 1 (N / U), |(k : ℝ)⁻¹ * g ((k : ℝ) * x)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.Icc 1 (N / U), (k : ℝ)⁻¹ * B := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))]
              exact mul_le_mul_of_nonneg_left (hg_bd _) (inv_nonneg.mpr (Nat.cast_nonneg k))
          _ = B * ∑ k ∈ Finset.Icc 1 (N / U), (k : ℝ)⁻¹ := by rw [← Finset.sum_mul]; ring
          _ ≤ B * (1 + Real.log (((N / U : ℕ) : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left (sum_inv_Icc_le_one_add_log (N / U)) hB_pos.le
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hB_pos.le)
      have hle : ((N / U : ℕ) : ℝ) + 1 ≤ (N : ℝ) + 1 := by
        gcongr
        exact Nat.div_le_self N U
      linarith [Real.log_le_log (by positivity : (0 : ℝ) < ((N / U : ℕ) : ℝ) + 1) hle]
    have hlog_nn : 0 ≤ (1 + Real.log ((N : ℝ) + 1)) / (Real.log (U : ℝ)) ^ 2 :=
      div_nonneg (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (N : ℝ) + 1)]) (sq_nonneg _)
    calc
      |ArithmeticFunction.moebiusRecipPartialSum U| * |H (N / U)|
        ≤ (C₂ / (Real.log (U : ℝ)) ^ 2) * (B * (1 + Real.log ((N : ℝ) + 1))) :=
          mul_le_mul hMU hHU (abs_nonneg _) (by positivity)
      _ = (C₂ * B) * ((1 + Real.log ((N : ℝ) + 1)) / (Real.log (U : ℝ)) ^ 2) := by ring
      _ ≤ (3 * C₂ * B + 1) * (ε / (4 * (3 * C₂ * B + 1))) :=
          mul_le_mul (by linarith [mul_nonneg hC₂_pos.le hB_pos.le]) hlog_inv_lt.le
            hlog_nn (by positivity)
      _ = ε / 4 := by
          have hne : 3 * C₂ * B + 1 ≠ 0 := by positivity
          field_simp [hne]
  have hIco_split :
      ∑ d ∈ Finset.Ico 1 U, ArithmeticFunction.moebiusRecipPartialSum d *
          (H (N / d) - H (N / (d + 1))) =
        (∑ d ∈ Finset.Ico 1 D₀, ArithmeticFunction.moebiusRecipPartialSum d *
            (H (N / d) - H (N / (d + 1)))) +
          ∑ d ∈ Finset.Ico D₀ U, ArithmeticFunction.moebiusRecipPartialSum d *
            (H (N / d) - H (N / (d + 1))) := by
    have hunion : Finset.Ico 1 U = Finset.Ico 1 D₀ ∪ Finset.Ico D₀ U := by
      ext d
      simp only [Finset.mem_Ico, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Ico 1 D₀) (Finset.Ico D₀ U) := by
      rw [Finset.disjoint_left]
      intro d h1 h2
      simp only [Finset.mem_Ico] at h1 h2
      omega
    rw [hunion, Finset.sum_union hdisj]
  have hSmallD_bd :
      |∑ d ∈ Finset.Ico 1 D₀, ArithmeticFunction.moebiusRecipPartialSum d *
          (H (N / d) - H (N / (d + 1)))| ≤ ε / 4 :=
    theorem3_small_d_bound hε hNK hK₀
  have hTailD_bd :
      |∑ d ∈ Finset.Ico D₀ U, ArithmeticFunction.moebiusRecipPartialSum d *
          (H (N / d) - H (N / (d + 1)))| ≤ ε / 4 :=
    theorem3_tail_d_bound hε hB_pos hC₂_pos hg_bd hM₂ hD₀_ge3 hN100 rfl hD₀_tail
  have hPart1_bd :
      |∑ d ∈ Finset.Icc 1 U, (ArithmeticFunction.moebius d : ℝ) * (d : ℝ)⁻¹ * H (N / d)| ≤
        3 * ε / 4 := by
    rw [hPart1_abel, hIco_split]
    calc
      |ArithmeticFunction.moebiusRecipPartialSum U * H (N / U) +
          ((∑ d ∈ Finset.Ico 1 D₀, ArithmeticFunction.moebiusRecipPartialSum d *
              (H (N / d) - H (N / (d + 1)))) +
            ∑ d ∈ Finset.Ico D₀ U, ArithmeticFunction.moebiusRecipPartialSum d *
              (H (N / d) - H (N / (d + 1))))|
        ≤ |ArithmeticFunction.moebiusRecipPartialSum U * H (N / U)| +
            (|∑ d ∈ Finset.Ico 1 D₀, ArithmeticFunction.moebiusRecipPartialSum d *
                (H (N / d) - H (N / (d + 1)))| +
              |∑ d ∈ Finset.Ico D₀ U, ArithmeticFunction.moebiusRecipPartialSum d *
                (H (N / d) - H (N / (d + 1)))|) :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ ε / 4 + (ε / 4 + ε / 4) := add_le_add hBdry_bd (add_le_add hSmallD_bd hTailD_bd)
      _ = 3 * ε / 4 := by ring
  have hdiff_eq :
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ * ∑ d ∈ n.divisors,
          (ArithmeticFunction.moebius d : ℝ) * f ((n : ℝ) * x / (d : ℝ)) - I =
        ∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) * (d : ℝ)⁻¹ * H (N / d) := by
    simpa only [hf_eq] using hreidx
  rw [Real.dist_eq, hdiff_eq, hsplit_U]
  exact (abs_add_le _ _).trans_lt (by linarith [hPart1_bd, hPart2_bd])

/-- Complex version of Wintner's irrational divisor-Möbius expansion: for any `1`-periodic
complex Riemann-integrable function `f : ℝ → ℂ` on `[0, 1]` and any irrational number `x : ℝ`,
`∑_{n=1}^∞ n⁻¹ ∑_{d ∣ n} μ(d) f(nx / d) = ∫_0^1 f(t) dt`. -/
theorem theorem3_wintner_irrational_complex {f : ℝ → ℂ}
    (hper : Function.Periodic f 1) (hf : MeasureTheory.IsRiemannIntegrableOnComplex f 0 1)
    {x : ℝ} (hx : Irrational x) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ)⁻¹ * ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius d : ℂ) * f ((n : ℝ) * x / (d : ℝ)))
      Filter.atTop (nhds (∫ t in (0 : ℝ)..1, f t)) := by
  have hre_per : Function.Periodic (fun t ↦ (f t).re) 1 := fun t ↦ by simp [hper t]
  have him_per : Function.Periodic (fun t ↦ (f t).im) 1 := fun t ↦ by simp [hper t]
  have hre := theorem3_wintner_irrational hre_per hf.re hx
  have him := theorem3_wintner_irrational him_per hf.im hx
  rw [← hf.integral_re zero_le_one] at hre
  rw [← hf.integral_im zero_le_one] at him
  have hre_eq (N : ℕ) :
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ)⁻¹ * ∑ d ∈ n.divisors,
          (ArithmeticFunction.moebius d : ℂ) * f ((n : ℝ) * x / (d : ℝ))).re =
        ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ * ∑ d ∈ n.divisors,
          (ArithmeticFunction.moebius d : ℝ) * (f ((n : ℝ) * x / (d : ℝ))).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show (n : ℂ)⁻¹ = (((n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
      Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [show (ArithmeticFunction.moebius d : ℂ) = (((ArithmeticFunction.moebius d : ℝ) : ℝ) : ℂ)
        by push_cast; rfl,
      Complex.re_ofReal_mul]
  have him_eq (N : ℕ) :
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ)⁻¹ * ∑ d ∈ n.divisors,
          (ArithmeticFunction.moebius d : ℂ) * f ((n : ℝ) * x / (d : ℝ))).im =
        ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ * ∑ d ∈ n.divisors,
          (ArithmeticFunction.moebius d : ℝ) * (f ((n : ℝ) * x / (d : ℝ))).im := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show (n : ℂ)⁻¹ = (((n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul,
      Complex.im_sum]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [show (ArithmeticFunction.moebius d : ℂ) = (((ArithmeticFunction.moebius d : ℝ) : ℝ) : ℂ)
        by push_cast; rfl,
      Complex.im_ofReal_mul]
  simp_rw [← hre_eq] at hre
  simp_rw [← him_eq] at him
  have hsum := hre.ofReal.add (him.ofReal.mul_const Complex.I)
  simpa only [Complex.re_add_im] using hsum

/-- Direct deduction of `∑_{n=1}^∞ μ(n) / n = 0` from Wintner's irrational expansion by
evaluating on the `1`-periodic indicator of `√2 + ℤ` at `x = √2`. -/
theorem tendsto_moebius_div_of_theorem3 :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
  classical
  let f : ℝ → ℝ := fun t ↦ if ∃ k : ℤ, t = Real.sqrt 2 + (k : ℝ) then 1 else 0
  have hper : Function.Periodic f 1 := fun t ↦ by
    dsimp only [f]
    congr 1
    refine propext ⟨?_, ?_⟩
    · rintro ⟨k, hk⟩
      exact ⟨k - 1, by push_cast; linarith⟩
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, by push_cast; linarith⟩
  have hsqrt1 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  let c : ℝ := Real.sqrt 2 - 1
  have hc0 : 0 < c := by linarith
  have hc1 : c < 1 := by linarith
  have hsingle_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = if t = c then 1 else 0 := fun t ht ↦ by
    dsimp only [f]
    have hiff : (∃ k : ℤ, t = Real.sqrt 2 + (k : ℝ)) ↔ t = c := by
      constructor
      · rintro ⟨k, hk⟩
        have hk_gt : (-2 : ℤ) < k := by
          have : (-2 : ℝ) < (k : ℝ) := by linarith [ht.1]
          exact_mod_cast this
        have hk_lt : k < (0 : ℤ) := by
          have : (k : ℝ) < 0 := by linarith [ht.2]
          exact_mod_cast this
        have hk1 : k = -1 := by omega
        subst hk1
        dsimp only [c]
        simp only [Int.cast_neg, Int.cast_one] at hk
        linarith
      · rintro rfl
        exact ⟨-1, by dsimp only [c]; push_cast; ring⟩
    simp only [hiff]
  have hriem_single : MeasureTheory.IsRiemannIntegrableOn (fun t : ℝ ↦ if t = c then (1 : ℝ) else 0)
      0 1 :=
    MeasureTheory.isRiemannIntegrableOn_single (1 : ℝ) c 0 1
  have hriem : MeasureTheory.IsRiemannIntegrableOn f 0 1 :=
    hriem_single.congr (fun t ht ↦ (hsingle_eq t ht).symm)
  have hint_zero : ∫ t in (0 : ℝ)..1, f t = 0 := by
    have heq : ∫ t in (0 : ℝ)..1, f t = ∫ t in (0 : ℝ)..1, if t = c then (1 : ℝ) else 0 := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact hsingle_eq t ht
    rw [heq]
    exact MeasureTheory.intervalIntegral_single_eq_zero (1 : ℝ) c 0 1
  have hthm := theorem3_wintner_irrational hper hriem irrational_sqrt_two
  rw [hint_zero] at hthm
  have hinner (n : ℕ) (hn : 1 ≤ n) :
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
          f ((n : ℝ) * Real.sqrt 2 / (d : ℝ)) =
        (ArithmeticFunction.moebius n : ℝ) := by
    have hndiv : n ∈ n.divisors := Nat.mem_divisors_self n (by omega)
    rw [Finset.sum_eq_single n]
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : (n : ℝ) * Real.sqrt 2 / (n : ℝ) = Real.sqrt 2 := by
        field_simp [hn0]
      have hf_sq2 : f (Real.sqrt 2) = 1 := by
        dsimp only [f]
        rw [ite_eq_left (⟨0, by simp⟩ : ∃ k : ℤ, Real.sqrt 2 = Real.sqrt 2 + (k : ℝ))]
      rw [harg, hf_sq2, mul_one]
    · intro d hd hdn
      have hdvd := Nat.dvd_of_mem_divisors hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hd_lt : d < n := lt_of_le_of_ne (Nat.divisor_le hd) hdn
      let q : ℕ := n / d
      have hq_ge2 : 2 ≤ q := by
        have hmul : d * q = n := Nat.mul_div_cancel' hdvd
        by_contra hq1
        have hq_le1 : q ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq_le1 with hq0 | hq1'
        · rw [hq0, mul_zero] at hmul
          omega
        · rw [hq1', mul_one] at hmul
          omega
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have harg : (n : ℝ) * Real.sqrt 2 / (d : ℝ) = (q : ℝ) * Real.sqrt 2 := by
        have hq_cast : (q : ℝ) = (n : ℝ) / (d : ℝ) := Nat.cast_div hdvd hd0
        rw [hq_cast]
        ring
      have hf_zero : f ((q : ℝ) * Real.sqrt 2) = 0 := by
        dsimp only [f]
        refine ite_eq_right ?_
        rintro ⟨k, hk⟩
        have hq_sub : ((q : ℤ) - 1 : ℝ) * Real.sqrt 2 = (k : ℝ) := by
          push_cast
          linarith
        have hq_r : ((q : ℤ) : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) < ((q : ℤ) : ℝ) := by exact_mod_cast (by omega : 1 < q)
          linarith
        have hrat : Real.sqrt 2 = (((k : ℚ) / ((q : ℤ) - 1 : ℚ) : ℚ) : ℝ) := by
          push_cast
          exact (eq_div_iff hq_r).mpr (by push_cast at hq_sub ⊢; linarith)
        exact irrational_sqrt_two ⟨(k : ℚ) / ((q : ℤ) - 1 : ℚ), hrat.symm⟩
      rw [harg, hf_zero, mul_zero]
    · intro hn_not
      exact absurd hndiv hn_not
  have hsum_eq (N : ℕ) :
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ * ∑ d ∈ n.divisors,
          (ArithmeticFunction.moebius d : ℝ) * f ((n : ℝ) * Real.sqrt 2 / (d : ℝ)) =
        ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [hinner n (Finset.mem_Icc.mp hn).1, div_eq_inv_mul]
  simpa only [hsum_eq] using hthm

/-- Complex version of Wintner's irrational Fourier coefficient expansion: for any `1`-periodic
complex Riemann-integrable function `f : ℝ → ℂ` on `[0, 1]`, any integer `k : ℤ`, and any
irrational number `x : ℝ`,
`∑_{n=1}^∞ n⁻¹ ∑_{d ∣ n} μ(d) f(nx / d) exp(-2πi k nx / d) = ∫_0^1 f(t) exp(-2πi k t) dt`. -/
theorem theorem4_wintner_irrational_fourier_complex {f : ℝ → ℂ}
    (hper : Function.Periodic f 1) (hf : MeasureTheory.IsRiemannIntegrableOnComplex f 0 1)
    (k : ℤ) {x : ℝ} (hx : Irrational x) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ)⁻¹ * ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius d : ℂ) * f ((n : ℝ) * x / (d : ℝ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) *
            (((n : ℝ) * x / (d : ℝ) : ℝ) : ℂ)))
      Filter.atTop
      (nhds (∫ t in (0 : ℝ)..1,
        f t * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)))) := by
  let e : ℝ → ℂ := fun t ↦ Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))
  have he_per : Function.Periodic e 1 := fun t ↦ by
    dsimp only [e]
    rw [Complex.ofReal_add, Complex.ofReal_one]
    have hsplit : -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((t : ℂ) + 1) =
        -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t : ℂ) +
          ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have he_cont : Continuous e := by
    dsimp only [e]
    fun_prop
  have he_riem : MeasureTheory.IsRiemannIntegrableOnComplex e 0 1 :=
    MeasureTheory.isRiemannIntegrableOnComplex_of_continuousOn he_cont.continuousOn
  have hfe_per : Function.Periodic (fun t ↦ f t * e t) 1 := fun t ↦ by
    dsimp only
    rw [hper t, he_per t]
  have hfe_riem : MeasureTheory.IsRiemannIntegrableOnComplex (fun t ↦ f t * e t) 0 1 :=
    hf.mul he_riem
  have hthm := theorem3_wintner_irrational_complex hfe_per hfe_riem hx
  simpa only [e, mul_assoc] using hthm

/-- Wintner's irrational Fourier coefficient expansion for real-valued `1`-periodic
Riemann-integrable functions: for any integer `k : ℤ` and irrational `x : ℝ`,
`∑_{n=1}^∞ n⁻¹ ∑_{d ∣ n} μ(d) f(nx / d) exp(-2πi k nx / d) = ∫_0^1 f(t) exp(-2πi k t) dt`. -/
theorem theorem4_wintner_irrational_fourier {f : ℝ → ℝ}
    (hper : Function.Periodic f 1) (hf : MeasureTheory.IsRiemannIntegrableOn f 0 1)
    (k : ℤ) {x : ℝ} (hx : Irrational x) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ)⁻¹ * ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius d : ℂ) * (f ((n : ℝ) * x / (d : ℝ)) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) *
            (((n : ℝ) * x / (d : ℝ) : ℝ) : ℂ)))
      Filter.atTop
      (nhds (∫ t in (0 : ℝ)..1,
        (f t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)))) := by
  have hper_c : Function.Periodic (fun t : ℝ ↦ (f t : ℂ)) 1 := fun t ↦ by
    simp [hper t]
  exact theorem4_wintner_irrational_fourier_complex hper_c hf.ofReal k hx

end Papers.arxiv_2012_06963
