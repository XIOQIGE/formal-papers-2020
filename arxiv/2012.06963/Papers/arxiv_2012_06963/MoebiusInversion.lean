module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joel L. Schiff, "The Arithmetic Fourier
   Transform", arXiv:2012.06963, https://arxiv.org/abs/2012.06963v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Cyclotomic.RamanujanSum
public import PaperLib.NumberTheory.MoebiusAsymptotics.LittlewoodRH
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Möbius Function, Roots-of-Unity Divisor Sum, and Möbius Inversion

This module formalizes Section 2 of Joel L. Schiff, "The Arithmetic Fourier Transform"
(`arXiv:2012.06963`), in Lean with standard axioms:

1. **Möbius function properties and concrete examples**: connects `ArithmeticFunction.moebius`
   to prime-square vanishing, squarefree parity, and explicit evaluations at $6$, $8$, and $30$.
2. **Primitive roots-of-unity formula and divisor sum**: expresses $\mu(n)$ as the sum of
   primitive $n$-th roots of unity (`moebius_eq_sum_primitive_roots_of_unity`) and deduces
   $\sum_{d \mid n} \mu(d) = \mathbf{1}_{n=1}$ via roots of unity
   (`sum_divisors_moebius_via_roots_of_unity`).
3. **Dirichlet series and Riemann Hypothesis equivalence**: proves
   $\sum_{n=1}^\infty \mu(n) n^{-s} = 1 / \zeta(s)$ for $\mathrm{Re}(s) > 1$
   (`hasSum_moebius_div_cpow_eq_inv_riemannZeta`) and links `_root_.RiemannHypothesis` to the
   Mertens bound $M(x) = O(x^{1/2 + \varepsilon})$ (`riemannHypothesis_iff_mertens_rpow`).
4. **Möbius inversion and Wintner's generalizations**: proves Möbius inversion under
   $\sum_{k=1}^\infty k |c_k| < \infty$ via double-series Fubini (`theorem1_moebius_inversion`),
   generalizes to $\sum_{n=1}^\infty 2^{v(n)} |c_n| < \infty$ (`theorem1_wintner_primeFactors`)
   and $\sum_{n=1}^\infty n^\varepsilon |c_n| < \infty$ (`theorem1_wintner_rpow`).
5. **Sharpness counterexample and non-vacuity**: constructs a Bertrand-prime sequence with
   $\sum_{n=1}^\infty |c_n| < \infty$ whose Möbius inversion partial sums diverge to $-\infty$
   (`exists_summable_not_moebius_inversion`), together with a geometric non-vacuity witness
   (`theorem1_geometric_witness`).

## Main declarations

- `Papers.arxiv_2012_06963.moebius_six_eq_one`,
  `Papers.arxiv_2012_06963.moebius_eight_eq_zero`,
  `Papers.arxiv_2012_06963.moebius_thirty_eq_neg_one`: concrete Möbius evaluations.
- `Papers.arxiv_2012_06963.moebius_eq_sum_primitive_roots_of_unity`,
  `Papers.arxiv_2012_06963.sum_divisors_moebius_via_roots_of_unity`: primitive roots-of-unity
  representation and divisor-sum identity.
- `Papers.arxiv_2012_06963.hasSum_moebius_div_cpow_eq_inv_riemannZeta`,
  `Papers.arxiv_2012_06963.riemannHypothesis_iff_mertens_rpow`: Dirichlet series for
  $1/\zeta(s)$ and Littlewood's Riemann Hypothesis equivalence.
- `Papers.arxiv_2012_06963.theorem1_moebius_inversion`,
  `Papers.arxiv_2012_06963.theorem1_wintner_primeFactors`,
  `Papers.arxiv_2012_06963.theorem1_wintner_rpow`: Möbius inversion and Wintner's criteria.
- `Papers.arxiv_2012_06963.exists_summable_not_moebius_inversion`,
  `Papers.arxiv_2012_06963.theorem1_geometric_witness`: counterexample to $\sum |c_n| < \infty$
  sufficiency and non-vacuity witness.
-/

public section

namespace Papers.arxiv_2012_06963

open Asymptotics Complex Filter Finset Real Topology
open scoped ArithmeticFunction.Moebius LSeries.notation

/-! ### 1. Möbius Function Properties and Concrete Examples -/

/-- The Möbius function evaluates to `1` at `1`. -/
theorem moebius_one_eq_one : (ArithmeticFunction.moebius 1 : ℤ) = 1 :=
  ArithmeticFunction.moebius_apply_one

/-- The Möbius function vanishes whenever a prime square divides `n`. -/
theorem moebius_eq_zero_of_prime_sq_dvd {n p : ℕ} (hp : p.Prime) (hdvd : p ^ 2 ∣ n) :
    (ArithmeticFunction.moebius n : ℤ) = 0 := by
  refine ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun hsq ↦ ?_
  exact (Nat.squarefree_iff_prime_squarefree.mp hsq p hp) (by simpa [sq] using hdvd)

/-- For a squarefree positive integer `n`, `μ(n) = (-1)^k` where `k` is the number of distinct
prime factors of `n`. -/
theorem moebius_eq_neg_one_pow_of_squarefree {n : ℕ} (hn : Squarefree n) :
    (ArithmeticFunction.moebius n : ℤ) = (-1 : ℤ) ^ n.primeFactors.card := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hn,
    ← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
    (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hn.ne_zero).mpr hn]

/-- Concrete evaluation `μ(6) = 1`. -/
theorem moebius_six_eq_one : (ArithmeticFunction.moebius 6 : ℤ) = 1 := by
  have h6 : (6 : ℕ) = 2 * 3 := by norm_num
  rw [h6, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide),
    ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_prime Nat.prime_three]
  norm_num

/-- Concrete evaluation `μ(8) = 0`. -/
theorem moebius_eight_eq_zero : (ArithmeticFunction.moebius 8 : ℤ) = 0 :=
  moebius_eq_zero_of_prime_sq_dvd Nat.prime_two (by decide)

/-- Concrete evaluation `μ(30) = -1`. -/
theorem moebius_thirty_eq_neg_one : (ArithmeticFunction.moebius 30 : ℤ) = -1 := by
  have h30 : (30 : ℕ) = 2 * (3 * 5) := by norm_num
  rw [h30, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide),
    ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_prime Nat.prime_three,
    ArithmeticFunction.moebius_apply_prime Nat.prime_five]
  norm_num

/-! ### 2. Primitive Roots of Unity and Divisor Sum -/

/-- Expression of `μ(n)` as the sum of primitive `n`-th roots of unity `exp(2π i k / n)` over
`1 ≤ k ≤ n` with `gcd(k, n) = 1`. -/
theorem moebius_eq_sum_primitive_roots_of_unity (n : ℕ) :
    (ArithmeticFunction.moebius n : ℂ) =
      ∑ k ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n),
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) := by
  rw [← Complex.ramanujanExpSum_one_right n, Complex.ramanujanExpSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_one, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- Fundamental divisor-sum identity `∑_{d ∣ n} μ(d) = 1_{n = 1}` for `n ≥ 1`, deduced directly via
primitive roots of unity (`Complex.ramanujanExpSum_one_right`,
`Complex.sum_divisors_ramanujanExpSum`, and `Complex.fullExpSum_eq_ite`). -/
theorem sum_divisors_moebius_via_roots_of_unity {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) = if n = 1 then 1 else 0 := by
  have hn_pos : 0 < n := Nat.succ_le_iff.mp hn
  have hC : ((∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℂ) =
      ((if n = 1 then (1 : ℤ) else 0 : ℤ) : ℂ) := by
    push_cast
    have h1 : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) =
        ∑ d ∈ n.divisors, Complex.ramanujanExpSum d 1 :=
      Finset.sum_congr rfl fun d _ ↦ (Complex.ramanujanExpSum_one_right d).symm
    have hdvd1 : (if n ∣ 1 then (n : ℂ) else 0) = if n = 1 then 1 else 0 := by
      by_cases h1n : n = 1
      · subst h1n; simp
      · have hndvd : ¬ n ∣ 1 := by rwa [Nat.dvd_one]
        simp [h1n, hndvd]
    rw [h1, Complex.sum_divisors_ramanujanExpSum hn_pos 1,
      Complex.fullExpSum_eq_ite hn_pos 1, hdvd1]
  exact Int.cast_injective hC

private lemma sum_divisors_moebius_pnat_complex (j : ℕ+) :
    ∑ d ∈ (j : ℕ).divisors, (ArithmeticFunction.moebius d : ℂ) = if j = 1 then 1 else 0 := by
  have hZ := sum_divisors_moebius_via_roots_of_unity (Nat.succ_le_of_lt j.2)
  have hC : ((∑ d ∈ (j : ℕ).divisors, (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℂ) =
      ((if (j : ℕ) = 1 then (1 : ℤ) else 0 : ℤ) : ℂ) := congrArg Int.cast hZ
  push_cast at hC
  rw [hC]
  have hj1 : (j : ℕ) = 1 ↔ j = 1 :=
    ⟨fun h ↦ PNat.coe_injective h, fun h ↦ congrArg PNat.val h⟩
  simp only [hj1]

/-! ### 3. Dirichlet Series for `1 / ζ(s)` and Riemann Hypothesis Equivalence -/

/-- For `Re(s) > 1`, the Dirichlet series `∑_{n=1}^∞ μ(n) n^{-s}` converges to `(ζ(s))⁻¹`. -/
theorem hasSum_moebius_div_cpow_eq_inv_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ+ ↦ (ArithmeticFunction.moebius (n : ℕ) : ℂ) / ((n : ℕ) : ℂ) ^ s)
      (riemannZeta s)⁻¹ := by
  have hsum_L : LSeriesSummable ↗μ s := ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have hmul : LSeries 1 s * LSeries ↗μ s = 1 := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at hmul
  have hL_eq : LSeries ↗μ s = (riemannZeta s)⁻¹ :=
    eq_inv_of_mul_eq_one_right hmul
  have hhas_nat : LSeriesHasSum ↗μ s (riemannZeta s)⁻¹ := by
    rw [← hL_eq]
    exact hsum_L.LSeriesHasSum
  have hzero : LSeries.term ↗μ s 0 = 0 := LSeries.term_zero _ _
  have hpnat : HasSum (fun n : ℕ+ ↦ LSeries.term ↗μ s (n : ℕ)) (riemannZeta s)⁻¹ := by
    rw [hasSum_pnat_iff, hzero, add_zero]
    exact hhas_nat
  refine hpnat.congr_fun fun n ↦ ?_
  exact (LSeries.term_of_ne_zero n.2.ne' ↗μ s).symm

/-- Closed-form `tsum` corollary `∑' n : ℕ+, μ(n) / n^s = (ζ(s))⁻¹` for `Re(s) > 1`. -/
theorem tsum_moebius_div_cpow_eq_inv_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ+, (ArithmeticFunction.moebius (n : ℕ) : ℂ) / ((n : ℕ) : ℂ) ^ s) =
      (riemannZeta s)⁻¹ :=
  (hasSum_moebius_div_cpow_eq_inv_riemannZeta hs).tsum_eq

/-- Littlewood's equivalence: the Riemann Hypothesis holds if and only if
`∑_{1 ≤ n ≤ ⌊x⌋} μ(n) = O(x^{1/2 + ε})` as `x → ∞` for every `ε > 0`. -/
theorem riemannHypothesis_iff_mertens_rpow :
    _root_.RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε →
        (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ)) =O[atTop]
          (fun x : ℝ ↦ x ^ (1 / 2 + ε)) := by
  have hfun : (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ)) =
      PaperLib.ArithmeticFunction.mertens :=
    funext fun x ↦ (PaperLib.ArithmeticFunction.mertens_def x).symm
  rw [hfun]
  exact ArithmeticFunction.riemannHypothesis_iff_mertens_isBigO

/-! ### 4. Theorem 1: Möbius Inversion via Double-Series Fubini -/

private def divisorsFiberEquiv (j : ℕ+) :
    (j : ℕ).divisors ≃ {p : ℕ+ × ℕ+ // p.1 * p.2 = j} where
  toFun d :=
    ⟨(⟨d.1, Nat.pos_of_mem_divisors d.2⟩,
      ⟨(j : ℕ) / d.1, Nat.div_pos (Nat.divisor_le d.2) (Nat.pos_of_mem_divisors d.2)⟩),
      Subtype.ext (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors d.2))⟩
  invFun p :=
    ⟨(p.1.1 : ℕ), Nat.mem_divisors.mpr
      ⟨⟨(p.1.2 : ℕ), (congrArg PNat.val p.2).symm⟩, j.2.ne'⟩⟩
  left_inv d := Subtype.ext rfl
  right_inv p := by
    obtain ⟨⟨a, b⟩, hab⟩ := p
    have hab_nat : (a : ℕ) * (b : ℕ) = (j : ℕ) := congrArg PNat.val hab
    refine Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext ?_))
    change (j : ℕ) / (a : ℕ) = (b : ℕ)
    rw [← hab_nat]
    exact Nat.mul_div_cancel_left (b : ℕ) a.2

private lemma moebius_inversion_of_summable_fiber_weight {c b : ℕ+ → ℂ}
    (hb : ∀ n : ℕ+, HasSum (fun k : ℕ+ ↦ c (k * n)) (b n))
    (n : ℕ+)
    (hfib_sum : Summable (fun j : ℕ+ ↦
      (∑ d ∈ (j : ℕ).divisors, |(ArithmeticFunction.moebius d : ℝ)|) * ‖c (j * n)‖)) :
    HasSum (fun k : ℕ+ ↦ (ArithmeticFunction.moebius (k : ℕ) : ℂ) * b (k * n)) (c n) := by
  let g : ℕ+ × ℕ+ → ℂ := fun p ↦ (ArithmeticFunction.moebius (p.1 : ℕ) : ℂ) * c (p.2 * p.1 * n)
  let prodMap : ℕ+ × ℕ+ → ℕ+ := fun p ↦ p.1 * p.2
  let e : (Σ j : ℕ+, {p : ℕ+ × ℕ+ // prodMap p = j}) ≃ ℕ+ × ℕ+ :=
    Equiv.sigmaFiberEquiv prodMap
  have hsigma_norm : Summable (fun q : Σ j : ℕ+, {p : ℕ+ × ℕ+ // prodMap p = j} ↦ ‖g (e q)‖) := by
    refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨?_, ?_⟩
    · intro j
      let inst : Fintype {p : ℕ+ × ℕ+ // prodMap p = j} :=
        Fintype.ofEquiv _ (divisorsFiberEquiv j)
      exact Summable.of_finite
    · refine hfib_sum.congr fun j ↦ ?_
      let inst : Fintype {p : ℕ+ × ℕ+ // prodMap p = j} :=
        Fintype.ofEquiv _ (divisorsFiberEquiv j)
      rw [tsum_fintype, ← Equiv.sum_comp (divisorsFiberEquiv j)]
      have hterm (d : (j : ℕ).divisors) :
          ‖g (e ⟨j, divisorsFiberEquiv j d⟩)‖ =
            |(ArithmeticFunction.moebius d.1 : ℝ)| * ‖c (j * n)‖ := by
        have hcomm : (divisorsFiberEquiv j d).1.2 * (divisorsFiberEquiv j d).1.1 = j := by
          rw [mul_comm]
          exact (divisorsFiberEquiv j d).2
        simp only [e, Equiv.sigmaFiberEquiv_apply, g, hcomm, norm_mul, Complex.norm_intCast]
        rfl
      simp_rw [hterm, ← Finset.sum_mul]
      rw [Finset.sum_coe_sort (j : ℕ).divisors (fun d ↦ |(ArithmeticFunction.moebius d : ℝ)|)]
  have hg_norm : Summable (fun p : ℕ+ × ℕ+ ↦ ‖g p‖) :=
    e.summable_iff.mp hsigma_norm
  have hg_sum : Summable g := Summable.of_norm hg_norm
  have hrow : HasSum (fun k : ℕ+ ↦ (ArithmeticFunction.moebius (k : ℕ) : ℂ) * b (k * n))
      (∑' p : ℕ+ × ℕ+, g p) := by
    refine hg_sum.hasSum.prod_fiberwise fun k ↦ ?_
    have hk := (hb (k * n)).mul_left (ArithmeticFunction.moebius (k : ℕ) : ℂ)
    refine hk.congr_fun fun m ↦ ?_
    simp only [g, mul_assoc]
  have hcol : HasSum (fun p : ℕ+ × ℕ+ ↦ g p) (c n) := by
    rw [← e.hasSum_iff]
    have hfib_val (j : ℕ+) :
        HasSum (fun q : {p : ℕ+ × ℕ+ // prodMap p = j} ↦ g (e ⟨j, q⟩))
          (if j = 1 then c n else 0) := by
      let inst : Fintype {p : ℕ+ × ℕ+ // prodMap p = j} :=
        Fintype.ofEquiv _ (divisorsFiberEquiv j)
      have hsum_eq : (∑ q : {p : ℕ+ × ℕ+ // prodMap p = j}, g (e ⟨j, q⟩)) =
          if j = 1 then c n else 0 := by
        rw [← Equiv.sum_comp (divisorsFiberEquiv j)]
        have hterm (d : (j : ℕ).divisors) :
            g (e ⟨j, divisorsFiberEquiv j d⟩) =
              (ArithmeticFunction.moebius d.1 : ℂ) * c (j * n) := by
          have hcomm : (divisorsFiberEquiv j d).1.2 * (divisorsFiberEquiv j d).1.1 = j := by
            rw [mul_comm]
            exact (divisorsFiberEquiv j d).2
          simp only [e, Equiv.sigmaFiberEquiv_apply, g, hcomm]
          rfl
        simp_rw [hterm, ← Finset.sum_mul]
        rw [Finset.sum_coe_sort (j : ℕ).divisors (fun d ↦ (ArithmeticFunction.moebius d : ℂ)),
          sum_divisors_moebius_pnat_complex]
        split_ifs with hj1
        · subst hj1; simp
        · simp
      rw [← hsum_eq]
      exact hasSum_fintype _
    have houter : HasSum (fun j : ℕ+ ↦ if j = 1 then c n else 0) (c n) := by
      simpa using hasSum_ite_eq (1 : ℕ+) (c n)
    exact houter.sigma_of_hasSum hfib_val (e.summable_iff.mpr hg_sum)
  rwa [hg_sum.hasSum.unique hcol] at hrow

/-- **Theorem 1 (Möbius inversion)**: if `∑_{k=1}^∞ k |c_k| < ∞` and `b_n = ∑_{k=1}^∞ c_{kn}` for
every `n ≥ 1`, then `c_n = ∑_{k=1}^∞ μ(k) b_{kn}` for every `n ≥ 1`. -/
theorem theorem1_moebius_inversion {c b : ℕ+ → ℂ}
    (hc_sum : Summable (fun k : ℕ+ ↦ (k : ℝ) * ‖c k‖))
    (hb : ∀ n : ℕ+, HasSum (fun k : ℕ+ ↦ c (k * n)) (b n))
    (n : ℕ+) :
    HasSum (fun k : ℕ+ ↦ (ArithmeticFunction.moebius (k : ℕ) : ℂ) * b (k * n)) (c n) := by
  refine moebius_inversion_of_summable_fiber_weight hb n ?_
  have hinj : Function.Injective (fun j : ℕ+ ↦ j * n) := mul_left_injective n
  have hmaj : Summable (fun j : ℕ+ ↦ ((j * n : ℕ+) : ℝ) * ‖c (j * n)‖) :=
    hc_sum.comp_injective hinj
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_) hmaj
  have hdiv_le : (∑ d ∈ (j : ℕ).divisors, |(ArithmeticFunction.moebius d : ℝ)|) ≤ (j : ℝ) := by
    calc
      (∑ d ∈ (j : ℕ).divisors, |(ArithmeticFunction.moebius d : ℝ)|)
        ≤ ∑ _d ∈ (j : ℕ).divisors, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      _ = ((j : ℕ).divisors.card : ℝ) := by simp
      _ ≤ (j : ℝ) := by exact_mod_cast Nat.card_divisors_le_self (j : ℕ)
  have hj_le : (j : ℝ) ≤ ((j * n : ℕ+) : ℝ) := by
    have hnat : (j : ℕ) ≤ (j : ℕ) * (n : ℕ) := Nat.le_mul_of_pos_right (j : ℕ) n.2
    exact_mod_cast hnat
  exact mul_le_mul_of_nonneg_right (hdiv_le.trans hj_le) (norm_nonneg _)

/-- Closed-form `tsum` corollary of `theorem1_moebius_inversion`. -/
theorem theorem1_moebius_inversion_tsum {c : ℕ+ → ℂ}
    (hc_sum : Summable (fun k : ℕ+ ↦ (k : ℝ) * ‖c k‖)) (n : ℕ+) :
    (∑' k : ℕ+, (ArithmeticFunction.moebius (k : ℕ) : ℂ) * ∑' m : ℕ+, c (m * (k * n))) = c n := by
  have hb (m : ℕ+) : HasSum (fun k : ℕ+ ↦ c (k * m)) (∑' k : ℕ+, c (k * m)) := by
    refine Summable.hasSum ?_
    have hmaj : Summable (fun k : ℕ+ ↦ ((k * m : ℕ+) : ℝ) * ‖c (k * m)‖) :=
      hc_sum.comp_injective (mul_left_injective m)
    refine Summable.of_norm_bounded hmaj fun k ↦ ?_
    have h1 : (1 : ℝ) ≤ ((k * m : ℕ+) : ℝ) := by exact_mod_cast (k * m).2
    nlinarith [norm_nonneg (c (k * m))]
  exact (theorem1_moebius_inversion hc_sum hb n).tsum_eq

/-! ### 5. Wintner's Generalizations (`2^{v(n)}` and `n^ε`) -/

/-- For every nonzero natural number `n`, `∑_{d ∣ n} |μ(d)| = 2^{v(n)}` where `v(n)` is the
number of distinct prime divisors of `n`. -/
theorem sum_divisors_abs_moebius {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, |(ArithmeticFunction.moebius d : ℝ)| = (2 : ℝ) ^ n.primeFactors.card := by
  have hterm (d : ℕ) :
      |(ArithmeticFunction.moebius d : ℝ)| = if Squarefree d then (1 : ℝ) else 0 := by
    have hZ : |(ArithmeticFunction.moebius d : ℤ)| = if Squarefree d then (1 : ℤ) else 0 :=
      ArithmeticFunction.abs_moebius
    have hR : ((|(ArithmeticFunction.moebius d : ℤ)| : ℤ) : ℝ) =
        ((if Squarefree d then (1 : ℤ) else 0 : ℤ) : ℝ) := congrArg Int.cast hZ
    push_cast at hR
    rw [hR]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  suffices hcard : (n.divisors.filter Squarefree).card = 2 ^ n.primeFactors.card by
    exact_mod_cast hcard
  symm
  rw [← Finset.card_powerset]
  refine Finset.card_bij (fun S _ ↦ ∏ p ∈ S, p) ?_ ?_ ?_
  · intro S hS
    have hS_sub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
    have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (hS_sub hp)
    have hprod_pf : (∏ p ∈ S, p).primeFactors = S := Nat.primeFactors_prod hS_prime
    have hsq : Squarefree (∏ p ∈ S, p) := by
      rw [← hprod_pf]
      exact Nat.squarefree_prod_primeFactors _
    have hsub_pf : (∏ p ∈ S, p).primeFactors ⊆ n.primeFactors := by
      rw [hprod_pf]
      exact hS_sub
    have hdvd : (∏ p ∈ S, p) ∣ n := by
      rw [← hprod_pf]
      exact (Nat.prod_primeFactors_dvd_iff hn).mpr hsub_pf
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn⟩, hsq⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    have hp₁ : ∀ p ∈ S₁, p.Prime :=
      fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS₁ hp)
    have hp₂ : ∀ p ∈ S₂, p.Prime :=
      fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS₂ hp)
    rw [← Nat.primeFactors_prod hp₁, ← Nat.primeFactors_prod hp₂, heq]
  · intro d hd
    obtain ⟨hd_div, hsq⟩ := Finset.mem_filter.mp hd
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd_div
    exact ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd hn),
      Nat.prod_primeFactors_of_squarefree hsq⟩

/-- **Wintner's first generalization**: Möbius inversion holds whenever
`∑_{n=1}^∞ 2^{v(n)} |c_n| < ∞`, where `v(n)` is the number of distinct prime divisors of `n`. -/
theorem theorem1_wintner_primeFactors {c b : ℕ+ → ℂ}
    (hc_sum : Summable (fun n : ℕ+ ↦ (2 : ℝ) ^ (n : ℕ).primeFactors.card * ‖c n‖))
    (hb : ∀ n : ℕ+, HasSum (fun k : ℕ+ ↦ c (k * n)) (b n))
    (n : ℕ+) :
    HasSum (fun k : ℕ+ ↦ (ArithmeticFunction.moebius (k : ℕ) : ℂ) * b (k * n)) (c n) := by
  refine moebius_inversion_of_summable_fiber_weight hb n ?_
  have hinj : Function.Injective (fun j : ℕ+ ↦ j * n) := mul_left_injective n
  have hmaj : Summable (fun j : ℕ+ ↦
      (2 : ℝ) ^ ((j * n : ℕ+) : ℕ).primeFactors.card * ‖c (j * n)‖) :=
    hc_sum.comp_injective hinj
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_) hmaj
  have hsum_j : ∑ d ∈ (j : ℕ).divisors, |(ArithmeticFunction.moebius d : ℝ)| =
      (2 : ℝ) ^ (j : ℕ).primeFactors.card := sum_divisors_abs_moebius j.2.ne'
  rw [hsum_j]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hdvd : (j : ℕ) ∣ ((j * n : ℕ+) : ℕ) := ⟨(n : ℕ), rfl⟩
  have hcard : (j : ℕ).primeFactors.card ≤ ((j * n : ℕ+) : ℕ).primeFactors.card :=
    Finset.card_le_card (Nat.primeFactors_mono hdvd (j * n).2.ne')
  exact pow_le_pow_right₀ (by norm_num) hcard

/-- **Wintner's second generalization**: Möbius inversion holds whenever
`∑_{n=1}^∞ n^ε |c_n| < ∞` for some `ε > 0`. -/
theorem theorem1_wintner_rpow {c b : ℕ+ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hc_sum : Summable (fun n : ℕ+ ↦ (n : ℝ) ^ ε * ‖c n‖))
    (hb : ∀ n : ℕ+, HasSum (fun k : ℕ+ ↦ c (k * n)) (b n))
    (n : ℕ+) :
    HasSum (fun k : ℕ+ ↦ (ArithmeticFunction.moebius (k : ℕ) : ℂ) * b (k * n)) (c n) := by
  obtain ⟨C, hC_pos, htau⟩ := TauCeti.exists_pos_card_divisors_le_rpow hε
  have h2_le_tau (m : ℕ+) : (2 : ℝ) ^ (m : ℕ).primeFactors.card ≤ ((m : ℕ).divisors.card : ℝ) := by
    have h1 : (2 : ℝ) ^ (m : ℕ).primeFactors.card =
        ∑ d ∈ (m : ℕ).divisors, |(ArithmeticFunction.moebius d : ℝ)| :=
      (sum_divisors_abs_moebius m.2.ne').symm
    rw [h1]
    calc
      (∑ d ∈ (m : ℕ).divisors, |(ArithmeticFunction.moebius d : ℝ)|)
        ≤ ∑ _d ∈ (m : ℕ).divisors, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      _ = ((m : ℕ).divisors.card : ℝ) := by simp
  have hprime_sum : Summable (fun m : ℕ+ ↦ (2 : ℝ) ^ (m : ℕ).primeFactors.card * ‖c m‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) (hc_sum.mul_left C)
    calc
      (2 : ℝ) ^ (m : ℕ).primeFactors.card * ‖c m‖
        ≤ ((m : ℕ).divisors.card : ℝ) * ‖c m‖ :=
          mul_le_mul_of_nonneg_right (h2_le_tau m) (norm_nonneg _)
      _ ≤ (C * ((m : ℕ) : ℝ) ^ ε) * ‖c m‖ :=
          mul_le_mul_of_nonneg_right (htau (m : ℕ)) (norm_nonneg _)
      _ = C * ((m : ℝ) ^ ε * ‖c m‖) := by ring
  exact theorem1_wintner_primeFactors hprime_sum hb n

/-! ### 6. Sharpness Counterexample: `∑ |c_n| < ∞` Is Not Sufficient -/

private noncomputable def bertrandNext (m : ℕ) : ℕ :=
  if hm : m = 0 then 2 else Classical.choose (Nat.exists_prime_lt_and_le_two_mul m hm)

private lemma bertrandNext_eq_choose {m : ℕ} (hm : m ≠ 0) :
    bertrandNext m = Classical.choose (Nat.exists_prime_lt_and_le_two_mul m hm) :=
  dite_eq_right fun h0 ↦ absurd h0 hm

private lemma bertrandNext_prime {m : ℕ} (hm : m ≠ 0) : (bertrandNext m).Prime := by
  rw [bertrandNext_eq_choose hm]
  exact (Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul m hm)).1

private lemma lt_bertrandNext {m : ℕ} (hm : m ≠ 0) : m < bertrandNext m := by
  rw [bertrandNext_eq_choose hm]
  exact (Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul m hm)).2.1

private lemma bertrandNext_le_two_mul {m : ℕ} (hm : m ≠ 0) : bertrandNext m ≤ 2 * m := by
  rw [bertrandNext_eq_choose hm]
  exact (Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul m hm)).2.2

private noncomputable def bertrandChain (a : ℕ) : ℕ → ℕ
  | 0 => bertrandNext a
  | i + 1 => bertrandNext (bertrandChain a i)

private lemma bertrandChain_pos {a : ℕ} (ha : a ≠ 0) : ∀ i, 0 < bertrandChain a i
  | 0 => (bertrandNext_prime ha).pos
  | i + 1 => (bertrandNext_prime (bertrandChain_pos ha i).ne').pos

private lemma bertrandChain_prime {a : ℕ} (ha : a ≠ 0) : ∀ i, (bertrandChain a i).Prime
  | 0 => bertrandNext_prime ha
  | i + 1 => bertrandNext_prime (bertrandChain_pos ha i).ne'

private lemma bertrandChain_strictMono {a : ℕ} (ha : a ≠ 0) : StrictMono (bertrandChain a) :=
  strictMono_nat_of_lt_succ fun i ↦ lt_bertrandNext (bertrandChain_pos ha i).ne'

private lemma lt_bertrandChain {a : ℕ} (ha : a ≠ 0) (i : ℕ) : a < bertrandChain a i := by
  induction i with
  | zero => exact lt_bertrandNext ha
  | succ i ih => exact ih.trans (bertrandChain_strictMono ha (Nat.lt_succ_self i))

private lemma bertrandChain_le {a : ℕ} (ha : a ≠ 0) (i : ℕ) :
    bertrandChain a i ≤ 2 ^ (i + 1) * a := by
  induction i with
  | zero => simpa [bertrandChain] using bertrandNext_le_two_mul ha
  | succ i ih =>
    calc
      bertrandChain a (i + 1) = bertrandNext (bertrandChain a i) := rfl
      _ ≤ 2 * bertrandChain a i := bertrandNext_le_two_mul (bertrandChain_pos ha i).ne'
      _ ≤ 2 * (2 ^ (i + 1) * a) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (i + 2) * a := by ring

private noncomputable def counterBlockPair : ℕ → ℕ × ℕ
  | 0 => (16, ∏ i ∈ Finset.range (2 ^ 2), bertrandChain 16 i)
  | r + 1 =>
    let A := max (2 ^ (2 ^ (2 * (r + 2))))
      (max ((counterBlockPair r).1 ^ 2 + 1) ((counterBlockPair r).2 + 1))
    (A, ∏ i ∈ Finset.range (2 ^ (2 * (r + 2))), bertrandChain A i)

private noncomputable def counterThreshold (r : ℕ) : ℕ := (counterBlockPair r).1

private noncomputable def counterModulus (r : ℕ) : ℕ := (counterBlockPair r).2

private lemma counterThreshold_spec (r : ℕ) :
    2 ^ (2 ^ (2 * (r + 1))) ≤ counterThreshold r ∧
      counterModulus r =
        ∏ i ∈ Finset.range (2 ^ (2 * (r + 1))), bertrandChain (counterThreshold r) i := by
  cases r with
  | zero =>
    refine ⟨by norm_num [counterThreshold, counterBlockPair], rfl⟩
  | succ r =>
    refine ⟨le_max_left _ _, rfl⟩

private lemma counterThreshold_sq_lt_counterThreshold_succ (r : ℕ) :
    (counterThreshold r) ^ 2 < counterThreshold (r + 1) := by
  have h1 : (counterThreshold r) ^ 2 + 1 ≤
      max ((counterThreshold r) ^ 2 + 1) (counterModulus r + 1) := le_max_left _ _
  have h2 : max ((counterThreshold r) ^ 2 + 1) (counterModulus r + 1) ≤ counterThreshold (r + 1) :=
    le_max_right _ _
  omega

private lemma counterModulus_lt_counterThreshold_succ (r : ℕ) :
    counterModulus r < counterThreshold (r + 1) := by
  have h1 : counterModulus r + 1 ≤
      max ((counterThreshold r) ^ 2 + 1) (counterModulus r + 1) := le_max_right _ _
  have h2 : max ((counterThreshold r) ^ 2 + 1) (counterModulus r + 1) ≤ counterThreshold (r + 1) :=
    le_max_right _ _
  omega

private lemma counterThreshold_pos (r : ℕ) : 0 < counterThreshold r :=
  lt_of_lt_of_le (Nat.pow_pos (by norm_num)) (counterThreshold_spec r).1

private lemma counterModulus_pos (r : ℕ) : 0 < counterModulus r := by
  rw [(counterThreshold_spec r).2]
  exact Finset.prod_pos fun i _ ↦ bertrandChain_pos (counterThreshold_pos r).ne' i

private lemma counterModulus_primeFactors (r : ℕ) :
    (counterModulus r).primeFactors =
      (Finset.range (2 ^ (2 * (r + 1)))).image (bertrandChain (counterThreshold r)) := by
  rw [(counterThreshold_spec r).2]
  have hprime :
      ∀ p ∈ (Finset.range (2 ^ (2 * (r + 1)))).image (bertrandChain (counterThreshold r)),
        p.Prime := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    exact bertrandChain_prime (counterThreshold_pos r).ne' i
  have hprod_eq :
      (∏ i ∈ Finset.range (2 ^ (2 * (r + 1))), bertrandChain (counterThreshold r) i) =
        ∏ p ∈ (Finset.range (2 ^ (2 * (r + 1)))).image (bertrandChain (counterThreshold r)),
          p :=
    (Finset.prod_image (f := id) fun i _ j _ hij ↦
      (bertrandChain_strictMono (counterThreshold_pos r).ne').injective hij).symm
  rw [hprod_eq, Nat.primeFactors_prod hprime]

private lemma counterModulus_squarefree (r : ℕ) : Squarefree (counterModulus r) := by
  rw [(counterThreshold_spec r).2]
  have hprod_eq :
      (∏ i ∈ Finset.range (2 ^ (2 * (r + 1))), bertrandChain (counterThreshold r) i) =
        ∏ p ∈ (Finset.range (2 ^ (2 * (r + 1)))).image (bertrandChain (counterThreshold r)),
          p :=
    (Finset.prod_image (f := id) fun i _ j _ hij ↦
      (bertrandChain_strictMono (counterThreshold_pos r).ne').injective hij).symm
  rw [hprod_eq, ← counterModulus_primeFactors r]
  exact Nat.squarefree_prod_primeFactors _

private lemma counterThreshold_lt_counterModulus (r : ℕ) :
    counterThreshold r < counterModulus r := by
  have hmem0 : bertrandChain (counterThreshold r) 0 ∈ (counterModulus r).primeFactors := by
    rw [counterModulus_primeFactors]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.pow_pos (by norm_num)), rfl⟩
  have hdvd : bertrandChain (counterThreshold r) 0 ∣ counterModulus r :=
    Nat.dvd_of_mem_primeFactors hmem0
  calc
    counterThreshold r < bertrandChain (counterThreshold r) 0 :=
      lt_bertrandChain (counterThreshold_pos r).ne' 0
    _ ≤ counterModulus r := Nat.le_of_dvd (counterModulus_pos r) hdvd

private lemma counterModulus_strictMono : StrictMono counterModulus :=
  strictMono_nat_of_lt_succ fun r ↦
    (counterModulus_lt_counterThreshold_succ r).trans (counterThreshold_lt_counterModulus (r + 1))

private lemma counterThreshold_strictMono : StrictMono counterThreshold :=
  strictMono_nat_of_lt_succ fun r ↦
    (counterThreshold_lt_counterModulus r).trans (counterModulus_lt_counterThreshold_succ r)

private lemma prime_gt_counterThreshold_of_mem_primeFactors {r p : ℕ}
    (hp : p ∈ (counterModulus r).primeFactors) : counterThreshold r < p := by
  rw [counterModulus_primeFactors] at hp
  rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
  exact lt_bertrandChain (counterThreshold_pos r).ne' i

private lemma counterModulus_lt_counterThreshold_sq_of_lt {s r : ℕ} (hsr : s < r) :
    counterModulus s < (counterThreshold r) ^ 2 := by
  have h1 : counterModulus s < counterThreshold (s + 1) := counterModulus_lt_counterThreshold_succ s
  have h2 : counterThreshold (s + 1) ≤ counterThreshold r :=
    counterThreshold_strictMono.monotone (Nat.succ_le_of_lt hsr)
  have h3 : counterThreshold r ≤ (counterThreshold r) ^ 2 := by
    nlinarith [counterThreshold_pos r]
  exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) h3

private lemma sum_Icc_moebius_counterModulus_eq (s r : ℕ) :
    ∑ k ∈ Finset.Icc 1 ((counterThreshold r) ^ 2),
      (if k ∣ counterModulus s then (ArithmeticFunction.moebius k : ℤ) else 0) =
    if s < r then 0 else if s = r then 1 - (2 : ℤ) ^ (2 * (r + 1)) else 1 := by
  let X := (counterThreshold r) ^ 2
  have hfilter :
      ∑ k ∈ Finset.Icc 1 X,
        (if k ∣ counterModulus s then (ArithmeticFunction.moebius k : ℤ) else 0) =
      ∑ k ∈ (counterModulus s).divisors.filter (· ≤ X), (ArithmeticFunction.moebius k : ℤ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    refine ⟨fun ⟨⟨_, hkX⟩, hkd⟩ ↦ ⟨⟨hkd, (counterModulus_pos s).ne'⟩, hkX⟩,
      fun ⟨⟨hkd, _⟩, hkX⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hkd (counterModulus_pos s), hkX⟩, hkd⟩⟩
  rw [hfilter]
  split_ifs with hlt heq
  · have hall : (counterModulus s).divisors.filter (· ≤ X) = (counterModulus s).divisors := by
      rw [Finset.filter_eq_self]
      intro d hd
      exact (Nat.le_of_dvd (counterModulus_pos s) (Nat.dvd_of_mem_divisors hd)).trans
        (counterModulus_lt_counterThreshold_sq_of_lt hlt).le
    rw [hall, sum_divisors_moebius_via_roots_of_unity (Nat.succ_le_of_lt (counterModulus_pos s))]
    have hne1 : counterModulus s ≠ 1 := by
      have hgt := counterThreshold_lt_counterModulus s
      have hpos := counterThreshold_pos s
      omega
    simp [hne1]
  · subst heq
    have hset : (counterModulus s).divisors.filter (· ≤ X) =
        insert 1 ((counterModulus s).primeFactors) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Nat.mem_primeFactors]
      refine ⟨fun ⟨⟨hdvd, _⟩, hdX⟩ ↦ ?_, ?_⟩
      · by_cases hd1 : d = 1
        · exact Or.inl hd1
        · right
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (counterModulus_pos s)
          have hsq_d : Squarefree d := (counterModulus_squarefree s).squarefree_of_dvd hdvd
          have hcard_pos : 0 < d.primeFactors.card :=
            Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
          have hcard_le1 : d.primeFactors.card ≤ 1 := by
            by_contra hgt1
            push Not at hgt1
            obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hgt1
            have hp_gt : counterThreshold s < p :=
              prime_gt_counterThreshold_of_mem_primeFactors
                (Nat.primeFactors_mono hdvd (counterModulus_pos s).ne' hp)
            have hq_gt : counterThreshold s < q :=
              prime_gt_counterThreshold_of_mem_primeFactors
                (Nat.primeFactors_mono hdvd (counterModulus_pos s).ne' hq)
            have hpq_dvd : p * q ∣ d :=
              Nat.Coprime.mul_dvd_of_dvd_of_dvd
                ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
                  (Nat.prime_of_mem_primeFactors hq)).mpr hpq)
                (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq)
            have hpq_le : p * q ≤ X := (Nat.le_of_dvd hd_pos hpq_dvd).trans hdX
            have hsq_lt : X < p * q := by
              dsimp only [X]
              nlinarith [counterThreshold_pos s]
            omega
          have hcard_eq1 : d.primeFactors.card = 1 := by omega
          obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard_eq1
          have hp_mem : p ∈ d.primeFactors := by simp [hp_eq]
          have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
          have hd_eq_p : d = p := by
            rw [← Nat.prod_primeFactors_of_squarefree hsq_d, hp_eq, Finset.prod_singleton]
          have hp_dvd : p ∣ counterModulus s := by
            rw [← hd_eq_p]
            exact hdvd
          rw [hd_eq_p]
          exact ⟨hp_prime, hp_dvd, (counterModulus_pos s).ne'⟩
      · rintro (rfl | ⟨hp, hdvd, _⟩)
        · exact ⟨⟨one_dvd _, (counterModulus_pos s).ne'⟩,
            Nat.one_le_pow _ _ (counterThreshold_pos s)⟩
        · have hp_le_X : d ≤ X := by
            have hmem_pf : d ∈ (counterModulus s).primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hp, hdvd, (counterModulus_pos s).ne'⟩
            rw [counterModulus_primeFactors] at hmem_pf
            rcases Finset.mem_image.mp hmem_pf with ⟨i, hi, rfl⟩
            have hi_lt : i + 1 ≤ 2 ^ (2 * (s + 1)) := Finset.mem_range.mp hi
            calc
              bertrandChain (counterThreshold s) i ≤ 2 ^ (i + 1) * counterThreshold s :=
                bertrandChain_le (counterThreshold_pos s).ne' i
              _ ≤ 2 ^ (2 ^ (2 * (s + 1))) * counterThreshold s :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi_lt)
              _ ≤ counterThreshold s * counterThreshold s :=
                Nat.mul_le_mul_right _ (counterThreshold_spec s).1
              _ = X := by dsimp only [X]; ring
          exact ⟨⟨hdvd, (counterModulus_pos s).ne'⟩, hp_le_X⟩
    have h1_not_mem : (1 : ℕ) ∉ (counterModulus s).primeFactors := by
      intro hmem
      exact Nat.not_prime_one (Nat.prime_of_mem_primeFactors hmem)
    rw [hset, Finset.sum_insert h1_not_mem, ArithmeticFunction.moebius_apply_one]
    have hsum_pf :
        ∑ p ∈ (counterModulus s).primeFactors, (ArithmeticFunction.moebius p : ℤ) =
          -((2 : ℤ) ^ (2 * (s + 1))) := by
      have hterm (p : ℕ) (hp : p ∈ (counterModulus s).primeFactors) :
          (ArithmeticFunction.moebius p : ℤ) = -1 :=
        ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors hp)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, counterModulus_primeFactors,
        Finset.card_image_of_injective _
          (bertrandChain_strictMono (counterThreshold_pos s).ne').injective,
        Finset.card_range]
      push_cast
      ring
    rw [hsum_pf]
    ring
  · have hnot_lt : r < s := by omega
    have hset : (counterModulus s).divisors.filter (· ≤ X) = {1} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      refine ⟨fun ⟨⟨hdvd, _⟩, hdX⟩ ↦ ?_, ?_⟩
      · by_contra hd1
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (counterModulus_pos s)
        obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < d)
        have hp_gt : counterThreshold s < p :=
          prime_gt_counterThreshold_of_mem_primeFactors
            (Nat.primeFactors_mono hdvd (counterModulus_pos s).ne' hp)
        have hp_le : p ≤ X := (Nat.le_of_dvd hd_pos (Nat.dvd_of_mem_primeFactors hp)).trans hdX
        have hX_lt : X < counterThreshold s :=
          (counterThreshold_sq_lt_counterThreshold_succ r).trans_le
            (counterThreshold_strictMono.monotone (Nat.succ_le_of_lt hnot_lt))
        omega
      · rintro rfl
        exact ⟨⟨one_dvd _, (counterModulus_pos s).ne'⟩, Nat.one_le_pow _ _ (counterThreshold_pos r)⟩
    rw [hset, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one]

private lemma summable_half_pow_shift :
    Summable (fun r : ℕ ↦ (2 : ℝ) ^ (-(r + 1 : ℤ))) := by
  have hgeom : Summable (fun r : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2)
  refine hgeom.congr fun r ↦ ?_
  rw [show -(r + 1 : ℤ) = -((r + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    pow_succ, one_div, inv_pow, mul_inv]
  ring

private lemma hasSum_half_pow_tail (r : ℕ) :
    HasSum (fun t : ℕ ↦ (2 : ℝ) ^ (-((t + r + 1) + 1 : ℤ))) ((2 : ℝ) ^ (-(r + 1 : ℤ))) := by
  have hgeom : HasSum (fun t : ℕ ↦ ((2 : ℝ) ^ (-(r + 2 : ℤ))) * (1 / 2 : ℝ) ^ t)
      (((2 : ℝ) ^ (-(r + 2 : ℤ))) * (1 - (1 / 2 : ℝ))⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hrhs : ((2 : ℝ) ^ (-(r + 2 : ℤ))) * (1 - (1 / 2 : ℝ))⁻¹ = (2 : ℝ) ^ (-(r + 1 : ℤ)) := by
    rw [show -(r + 2 : ℤ) = -((r + 2 : ℕ) : ℤ) by push_cast; ring,
      show -(r + 1 : ℤ) = -((r + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_neg,
      zpow_natCast, zpow_natCast, pow_succ']
    norm_num
    ring
  rw [hrhs] at hgeom
  refine hgeom.congr_fun fun t ↦ ?_
  rw [show -((t + r + 1) + 1 : ℤ) = -((t + (r + 2) : ℕ) : ℤ) by push_cast; ring,
    show -(r + 2 : ℤ) = -((r + 2 : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_add, mul_inv, one_div, inv_pow]
  ring

/-- **Sharpness counterexample**: absolute summability `∑_{n=1}^∞ |c_n| < ∞` is NOT sufficient
for Möbius inversion. There exist sequences `(c_n)` and `(b_n)` with `∑_{n=1}^∞ ‖c_n‖ < ∞` and
`b_n = ∑_{k=1}^∞ c_{kn}` for all `n ≥ 1`, such that the partial sums
`∑_{k=1}^X μ(k) b_k` diverge along a subsequence to `-∞` and hence fail to converge to `c_1`. -/
theorem exists_summable_not_moebius_inversion :
    ∃ (c b : ℕ+ → ℂ),
      Summable (fun n : ℕ+ ↦ ‖c n‖) ∧
      (∀ n : ℕ+, HasSum (fun k : ℕ+ ↦ c (k * n)) (b n)) ∧
      ¬ Tendsto (fun X : ℕ ↦
        ∑ k ∈ Finset.Icc 1 X,
          (ArithmeticFunction.moebius k : ℂ) * b ⟨max k 1, Nat.le_max_right k 1⟩)
        atTop (nhds (c 1)) := by
  classical
  let c : ℕ+ → ℂ := fun n ↦
    ∑' r : ℕ, if (n : ℕ) = counterModulus r then ((2 : ℝ) ^ (-(r + 1 : ℤ)) : ℂ) else 0
  let b : ℕ+ → ℂ := fun k ↦
    ∑' r : ℕ, if (k : ℕ) ∣ counterModulus r then ((2 : ℝ) ^ (-(r + 1 : ℤ)) : ℂ) else 0
  have hc_eval (n : ℕ+) :
      c n = if h : ∃ r : ℕ, (n : ℕ) = counterModulus r then
        ((2 : ℝ) ^ (-(Classical.choose h + 1 : ℤ)) : ℂ) else 0 := by
    dsimp only [c]
    split_ifs with hex
    · set r₀ := Classical.choose hex
      have hr₀ : (n : ℕ) = counterModulus r₀ := Classical.choose_spec hex
      rw [tsum_eq_single r₀]
      · simp [hr₀]
      · intro r hr
        have hne : (n : ℕ) ≠ counterModulus r := by
          rw [hr₀]
          exact counterModulus_strictMono.injective.ne hr.symm
        simp [hne]
    · push Not at hex
      simp [hex]
  have hc_norm (n : ℕ+) :
      ‖c n‖ = if h : ∃ r : ℕ, (n : ℕ) = counterModulus r then
        (2 : ℝ) ^ (-(Classical.choose h + 1 : ℤ)) else 0 := by
    rw [hc_eval n]
    split_ifs with hex
    · rw [← Complex.ofReal_zpow, Complex.norm_of_nonneg (zpow_nonneg (by norm_num) _)]
    · simp
  have hc_summable : Summable (fun n : ℕ+ ↦ ‖c n‖) := by
    let emb : ℕ ↪ ℕ+ :=
      ⟨fun r ↦ ⟨counterModulus r, counterModulus_pos r⟩, fun r₁ r₂ h ↦
        counterModulus_strictMono.injective (congrArg PNat.val h)⟩
    have hcomp : Summable (fun r : ℕ ↦ ‖c (emb r)‖) := by
      refine summable_half_pow_shift.congr fun r ↦ ?_
      have hex : ∃ s : ℕ, ((emb r : ℕ+) : ℕ) = counterModulus s := ⟨r, rfl⟩
      rw [hc_norm]
      split_ifs
      have hchoose : Classical.choose hex = r :=
        counterModulus_strictMono.injective (Classical.choose_spec hex).symm
      rw [hchoose]
    refine (Function.Injective.summable_iff emb.injective fun n hn ↦ ?_).mp hcomp
    have hnot : ¬ ∃ r : ℕ, (n : ℕ) = counterModulus r := by
      rintro ⟨r, hr⟩
      exact hn ⟨r, Subtype.ext hr.symm⟩
    rw [hc_norm, dite_eq_right fun hex ↦ absurd hex hnot]
  have hb (k : ℕ+) : HasSum (fun m : ℕ+ ↦ c (m * k)) (b k) := by
    let S := {r : ℕ | (k : ℕ) ∣ counterModulus r}
    have hb_sub : HasSum (fun r : S ↦ ((2 : ℝ) ^ (-(r.1 + 1 : ℤ)) : ℂ)) (b k) := by
      have hite_sum : HasSum (fun r : ℕ ↦
          if (k : ℕ) ∣ counterModulus r then ((2 : ℝ) ^ (-(r + 1 : ℤ)) : ℂ) else 0) (b k) := by
        refine (Summable.of_norm_bounded summable_half_pow_shift fun r ↦ ?_).hasSum
        split_ifs
        · rw [← Complex.ofReal_zpow, Complex.norm_of_nonneg (zpow_nonneg (by norm_num) _)]
        · simp [zpow_nonneg]
      change HasSum ((fun r : ℕ ↦ ((2 : ℝ) ^ (-(r + 1 : ℤ)) : ℂ)) ∘ Subtype.val) (b k)
      rw [hasSum_subtype_iff_indicator]
      refine hite_sum.congr_fun fun r ↦ ?_
      simp [S, Set.indicator]
    let q : S → ℕ+ := fun r ↦
      ⟨counterModulus r.1 / (k : ℕ),
        Nat.div_pos (Nat.le_of_dvd (counterModulus_pos r.1) r.2) k.2⟩
    have hq_inj : Function.Injective q := by
      intro r₁ r₂ hq_eq
      have hdiv : counterModulus r₁.1 / (k : ℕ) = counterModulus r₂.1 / (k : ℕ) :=
        congrArg PNat.val hq_eq
      have hmul : counterModulus r₁.1 = counterModulus r₂.1 := by
        rw [← Nat.div_mul_cancel r₁.2, ← Nat.div_mul_cancel r₂.2, hdiv]
      exact Subtype.ext (counterModulus_strictMono.injective hmul)
    refine (Function.Injective.hasSum_iff hq_inj (f := fun m : ℕ+ ↦ c (m * k)) ?_).mp
      (hb_sub.congr_fun fun r ↦ ?_)
    · intro m hm
      have hnot : ¬ ∃ r : ℕ, ((m * k : ℕ+) : ℕ) = counterModulus r := by
        rintro ⟨r, hr⟩
        have hdvd : (k : ℕ) ∣ counterModulus r := ⟨(m : ℕ), by rw [mul_comm, ← hr]; rfl⟩
        refine hm ⟨⟨r, hdvd⟩, Subtype.ext ?_⟩
        change counterModulus r / (k : ℕ) = (m : ℕ)
        rw [← hr]
        exact Nat.mul_div_cancel (m : ℕ) k.2
      rw [hc_eval, dite_eq_right fun hex ↦ absurd hex hnot]
    · dsimp only [Function.comp_def]
      have hm_eq : ((q r * k : ℕ+) : ℕ) = counterModulus r.1 :=
        Nat.div_mul_cancel r.2
      have hex : ∃ s : ℕ, ((q r * k : ℕ+) : ℕ) = counterModulus s := ⟨r.1, hm_eq⟩
      rw [hc_eval]
      split_ifs
      have hchoose : Classical.choose hex = r.1 :=
        counterModulus_strictMono.injective ((Classical.choose_spec hex).symm.trans hm_eq)
      rw [hchoose]
  refine ⟨c, b, hc_summable, hb, ?_⟩
  intro ht
  let X : ℕ → ℕ := fun r ↦ (counterThreshold r) ^ 2
  have hX_tendsto : Tendsto X atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone (fun r₁ r₂ h ↦ Nat.pow_le_pow_left
      (counterThreshold_strictMono.monotone h) 2) fun N ↦ ⟨N, ?_⟩
    have hN_le : N ≤ counterThreshold N := counterThreshold_strictMono.id_le N
    have hpos1 : 1 ≤ counterThreshold N := counterThreshold_pos N
    dsimp only [X]
    nlinarith
  have hsub_tendsto :
      Tendsto (fun r : ℕ ↦
        (∑ k ∈ Finset.Icc 1 (X r),
          (ArithmeticFunction.moebius k : ℂ) * b ⟨max k 1, Nat.le_max_right k 1⟩).re)
        atTop (nhds (c 1).re) :=
    (Complex.continuous_re.continuousAt.tendsto).comp (ht.comp hX_tendsto)
  have hsub_formula (r : ℕ) :
      (∑ k ∈ Finset.Icc 1 (X r),
        (ArithmeticFunction.moebius k : ℂ) * b ⟨max k 1, Nat.le_max_right k 1⟩).re =
        (2 : ℝ) ^ (-(r : ℤ)) - (2 : ℝ) ^ (r + 1) := by
    have hterm_eq (k : ℕ) (hk : k ∈ Finset.Icc 1 (X r)) :
        (ArithmeticFunction.moebius k : ℂ) * b ⟨max k 1, Nat.le_max_right k 1⟩ =
          ∑' s : ℕ, if k ∣ counterModulus s then
            (ArithmeticFunction.moebius k : ℂ) * ((2 : ℝ) ^ (-(s + 1 : ℤ)) : ℂ) else 0 := by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      let kpos : ℕ+ := ⟨max k 1, Nat.le_max_right k 1⟩
      have hmax : (kpos : ℕ) = k := max_eq_left hk1
      change (ArithmeticFunction.moebius k : ℂ) * b kpos = _
      dsimp only [b]
      rw [← Summable.tsum_mul_left]
      · refine tsum_congr fun s ↦ ?_
        rw [hmax]
        split_ifs
        · rfl
        · exact mul_zero _
      · refine Summable.of_norm_bounded summable_half_pow_shift fun s ↦ ?_
        split_ifs
        · rw [← Complex.ofReal_zpow, Complex.norm_of_nonneg (zpow_nonneg (by norm_num) _)]
        · simp [zpow_nonneg]
    rw [Finset.sum_congr rfl hterm_eq, ← Summable.tsum_finsetSum]
    · have hinner (s : ℕ) :
          (∑ k ∈ Finset.Icc 1 (X r),
            if k ∣ counterModulus s then
              (ArithmeticFunction.moebius k : ℂ) * ((2 : ℝ) ^ (-(s + 1 : ℤ)) : ℂ) else 0) =
            ((if s < r then (0 : ℝ) else if s = r then 1 - (2 : ℝ) ^ (2 * (r + 1)) else 1) *
              (2 : ℝ) ^ (-(s + 1 : ℤ)) : ℝ) := by
        have hsum_split :
            (∑ k ∈ Finset.Icc 1 (X r),
              if k ∣ counterModulus s then
                (ArithmeticFunction.moebius k : ℂ) * ((2 : ℝ) ^ (-(s + 1 : ℤ)) : ℂ) else 0) =
              ((∑ k ∈ Finset.Icc 1 (X r),
                if k ∣ counterModulus s then (ArithmeticFunction.moebius k : ℤ) else 0 : ℤ) : ℂ) *
                ((2 : ℝ) ^ (-(s + 1 : ℤ)) : ℂ) := by
          push_cast
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs <;> ring
        rw [hsum_split, sum_Icc_moebius_counterModulus_eq s r]
        push_cast
        split_ifs <;> simp
      simp_rw [hinner]
      have hsumm_R : Summable (fun s : ℕ ↦
          (if s < r then (0 : ℝ) else if s = r then 1 - (2 : ℝ) ^ (2 * (r + 1)) else 1) *
            (2 : ℝ) ^ (-(s + 1 : ℤ))) := by
        refine Summable.of_norm_bounded
          (summable_half_pow_shift.mul_left (1 + (2 : ℝ) ^ (2 * (r + 1)))) fun s ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]
        refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
        split_ifs
        · simp only [abs_zero]; positivity
        · have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * (r + 1)) := by positivity
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · simp
      rw [← Complex.ofReal_tsum, Complex.ofReal_re]
      have hsplit := hsumm_R.sum_add_tsum_nat_add (r + 1)
      rw [← hsplit, Finset.sum_range_succ]
      have hlt_zero : ∑ s ∈ Finset.range r,
          (if s < r then (0 : ℝ) else if s = r then 1 - (2 : ℝ) ^ (2 * (r + 1)) else 1) *
            (2 : ℝ) ^ (-(s + 1 : ℤ)) = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by simp [Finset.mem_range.mp hs]
      have htail_eq :
          (∑' t : ℕ,
            (if t + (r + 1) < r then (0 : ℝ)
              else if t + (r + 1) = r then 1 - (2 : ℝ) ^ (2 * (r + 1)) else 1) *
              (2 : ℝ) ^ (-(↑(t + (r + 1)) + 1 : ℤ))) = (2 : ℝ) ^ (-(r + 1 : ℤ)) := by
        have hcongr :
            (fun t : ℕ ↦
              (if t + (r + 1) < r then (0 : ℝ)
                else if t + (r + 1) = r then 1 - (2 : ℝ) ^ (2 * (r + 1)) else 1) *
                (2 : ℝ) ^ (-(↑(t + (r + 1)) + 1 : ℤ))) =
              fun t : ℕ ↦ (2 : ℝ) ^ (-((t + r + 1) + 1 : ℤ)) := by
          ext t
          have h1 : ¬ t + (r + 1) < r := by omega
          have h2 : t + (r + 1) ≠ r := by omega
          simp only [h1, h2, ↓reduceIte, one_mul]
          congr 1
        rw [hcongr]
        exact (hasSum_half_pow_tail r).tsum_eq
      rw [hlt_zero, zero_add, htail_eq]
      simp only [lt_irrefl, ↓reduceIte]
      have hpow_mul : (2 : ℝ) ^ (2 * (r + 1)) * (2 : ℝ) ^ (-(r + 1 : ℤ)) = (2 : ℝ) ^ (r + 1) := by
        rw [show -(r + 1 : ℤ) = -((r + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
          show 2 * (r + 1) = (r + 1) + (r + 1) by ring, pow_add, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), mul_one]
      have htwo_zpow :
          (2 : ℝ) ^ (-(r + 1 : ℤ)) + (2 : ℝ) ^ (-(r + 1 : ℤ)) = (2 : ℝ) ^ (-(r : ℤ)) := by
        rw [show -(r + 1 : ℤ) = -((r + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_neg,
          zpow_natCast, zpow_natCast, pow_succ']
        ring
      calc
        (1 - (2 : ℝ) ^ (2 * (r + 1))) * (2 : ℝ) ^ (-(r + 1 : ℤ)) + (2 : ℝ) ^ (-(r + 1 : ℤ))
          = ((2 : ℝ) ^ (-(r + 1 : ℤ)) + (2 : ℝ) ^ (-(r + 1 : ℤ))) -
              (2 : ℝ) ^ (2 * (r + 1)) * (2 : ℝ) ^ (-(r + 1 : ℤ)) := by ring
        _ = (2 : ℝ) ^ (-(r : ℤ)) - (2 : ℝ) ^ (r + 1) := by rw [htwo_zpow, hpow_mul]
    · intro k _
      refine Summable.of_norm_bounded summable_half_pow_shift fun s ↦ ?_
      split_ifs
      · rw [norm_mul, Complex.norm_intCast, ← Complex.ofReal_zpow,
          Complex.norm_of_nonneg (zpow_nonneg (by norm_num) _)]
        have hmu : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
        nlinarith [zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(s + 1 : ℤ))]
      · simp [zpow_nonneg]
  simp_rw [hsub_formula] at hsub_tendsto
  have hlim_zpow : Tendsto (fun r : ℕ ↦ (2 : ℝ) ^ (-(r : ℤ))) atTop (nhds 0) := by
    have hgeom :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    refine hgeom.congr fun r ↦ ?_
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have hlim_pow : Tendsto (fun r : ℕ ↦ (2 : ℝ) ^ (r + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat 1)
  have hlim_neg : Tendsto (fun r : ℕ ↦ (2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ (-(r : ℤ))) atTop atTop := by
    simpa [sub_eq_add_neg] using Filter.Tendsto.atTop_add hlim_pow hlim_zpow.neg
  have hlim_bot : Tendsto (fun r : ℕ ↦ (2 : ℝ) ^ (-(r : ℤ)) - (2 : ℝ) ^ (r + 1)) atTop atBot := by
    have hcomp := Filter.tendsto_neg_atTop_atBot.comp hlim_neg
    refine hcomp.congr fun r ↦ ?_
    dsimp only [Function.comp_def]
    ring
  exact not_tendsto_nhds_of_tendsto_atBot hlim_bot (c 1).re hsub_tendsto

/-! ### 7. Joint Non-Vacuity Witness for Theorem 1 -/

/-- Non-vacuity witness for `theorem1_moebius_inversion`: the geometric sequence `c(n) = 2^{-n}`
has `c(1) ≠ 0`, satisfies `∑_{k=1}^∞ k ‖c(k)‖ < ∞`, and satisfies the Möbius inversion formula. -/
theorem theorem1_geometric_witness :
    ∃ (c b : ℕ+ → ℂ),
      c 1 ≠ 0 ∧
      Summable (fun k : ℕ+ ↦ (k : ℝ) * ‖c k‖) ∧
      (∀ n : ℕ+, HasSum (fun k : ℕ+ ↦ c (k * n)) (b n)) ∧
      (∀ n : ℕ+,
        HasSum (fun k : ℕ+ ↦ (ArithmeticFunction.moebius (k : ℕ) : ℂ) * b (k * n)) (c n)) := by
  let c : ℕ+ → ℂ := fun n ↦ ((1 / 2 : ℝ) : ℂ) ^ (n : ℕ)
  let b : ℕ+ → ℂ := fun n ↦ ∑' k : ℕ+, c (k * n)
  have hc1 : c 1 ≠ 0 := by norm_num [c]
  have hc_sum : Summable (fun k : ℕ+ ↦ (k : ℝ) * ‖c k‖) := by
    have hnat : Summable (fun k : ℕ ↦ (k : ℝ) * (1 / 2 : ℝ) ^ k) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
        (r := 1 / 2) (by norm_num)
    have hpnat := (summable_pnat_iff_summable_nat).mpr hnat
    refine hpnat.congr fun k ↦ ?_
    simp [c]
  have hb (n : ℕ+) : HasSum (fun k : ℕ+ ↦ c (k * n)) (b n) := by
    refine Summable.hasSum ?_
    have hmaj : Summable (fun k : ℕ+ ↦ ((k * n : ℕ+) : ℝ) * ‖c (k * n)‖) :=
      hc_sum.comp_injective (mul_left_injective n)
    refine Summable.of_norm_bounded hmaj fun k ↦ ?_
    have h1 : (1 : ℝ) ≤ ((k * n : ℕ+) : ℝ) := by exact_mod_cast (k * n).2
    nlinarith [norm_nonneg (c (k * n))]
  exact ⟨c, b, hc1, hc_sum, hb, fun n ↦ theorem1_moebius_inversion hc_sum hb n⟩

end Papers.arxiv_2012_06963
