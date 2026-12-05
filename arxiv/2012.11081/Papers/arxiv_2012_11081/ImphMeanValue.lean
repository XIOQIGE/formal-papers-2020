module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mizan R. Khan, Riaz R. Khan, "To count
   clean triangles we count on $imph(n)$", arXiv:2012.11081, https://arxiv.org/abs/2012.11081.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11081.ImphFunction
public import PaperLib.NumberTheory.ArithmeticFunction.WintnerMeanValue
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Tactic

/-!
# Mean Value of `imph(n)/n`, Euler Product, and Grosswald's Bound (Section 4)

This module formalizes the first half of Section 4 of Mizan R. Khan and Riaz R. Khan, *"To count
clean triangles we count on $imph(n)$"* (`arXiv:2012.11081`):

1. **Wintner's mean-value theorem**: `wintner_mean_value_theorem`.
2. **The normalized arithmetic function `imphDivFn`**: `imphDivFn`, `imphDivFn_def`,
   `imphDivFn_apply`, `imphDivFn_isMultiplicative`, `imphDivFn_prime_pow`, and
   `imphDivFn_prime_pow_sub`.
3. **Asymptotic mean value of `imph(n) / n`**: `imphDiv_hasMeanValue` and
   `imphDiv_tendsto_meanValue`.
4. **Dirichlet series expansion of the odd-prime Euler product**:
   `prod_odd_primes_eq_tsum_moebius`.
5. **Summatory asymptotic for `imph(n)`**: `tendsto_sum_imph_div_sq`.
6. **Grosswald's elementary bound on `2 ^ Ω(n)` and `2 ^ ω(n)`**:
   `grosswald_two_pow_bigOmega_bound` and `grosswald_two_pow_omega_bound`.

## Source correspondence

* `main.tex` (`arXiv:2012.11081`, Section 4):
  - Theorem (Wintner's mean-value theorem, `main.tex:449-462`): `wintner_mean_value_theorem`.
  - Prime-power constancy (`main.tex:464-466`): `imphDivFn`, `imphDivFn_isMultiplicative`,
    `imphDivFn_prime_pow`, `imphDivFn_prime_pow_sub`.
  - Corollary (, `main.tex:469-474`): `imphDiv_hasMeanValue`,
    `imphDiv_tendsto_meanValue`.
  - Dirichlet expansion (`main.tex:476-479`): `prod_odd_primes_eq_tsum_moebius`.
  - Corollary (, `main.tex:482-485`): `tendsto_sum_imph_div_sq`.
  - Grosswald's average-order bound (`main.tex:496-497`): `grosswald_two_pow_bigOmega_bound`,
    `grosswald_two_pow_omega_bound`.

## Formalization Notes

None for the declarations in this module.
-/

public section

open Filter
open scoped Topology ArithmeticFunction.Moebius ArithmeticFunction.zeta
open scoped ArithmeticFunction.Omega

namespace Papers.arxiv_2012_11081

/-! ### Wintner's Mean-Value Theorem and `imphDivFn` -/

section WintnerAndImphDiv

/-- **Wintner's mean-value theorem**: if `f : ArithmeticFunction ℂ` is multiplicative and
satisfies `∑' p, ‖f p - 1‖ / p < ∞` and `∑' (p, k), ‖f (p ^ (k + 2))‖ / p ^ (k + 2) < ∞`,
then `f` has an asymptotic mean value equal to its Euler product over primes. -/
theorem wintner_mean_value_theorem {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative)
    (hp1 : Summable fun p : Nat.Primes ↦ ‖f p - 1‖ / (p : ℝ))
    (hp2 : Summable fun pk : Nat.Primes × ℕ ↦
      ‖f (pk.1 ^ (pk.2 + 2))‖ / (pk.1 : ℝ) ^ (pk.2 + 2)) :
    ArithmeticFunction.HasMeanValue (fun n ↦ f n)
      (∏' p : Nat.Primes,
        (1 + (f p - 1) / (p : ℂ) +
          ∑' k : ℕ, (f (p ^ (k + 2)) - f (p ^ (k + 1))) / (p : ℂ) ^ (k + 2))) :=
  hf.hasMeanValue_eulerProduct hp1 hp2

/-- The complex-valued normalized arithmetic function `n ↦ imph(n) / n` (vanishing at `0`). -/
noncomputable def imphDivFn : ArithmeticFunction ℂ :=
  ⟨fun n ↦ if n = 0 then 0 else (imph n : ℂ) / (n : ℂ), by simp⟩

/-- Evaluation of `imphDivFn` at `n : ℕ`. -/
@[simp, grind =]
theorem imphDivFn_apply (n : ℕ) : imphDivFn n = (imph n : ℂ) / (n : ℂ) := by
  by_cases hn : n = 0
  · subst hn; simp [imphDivFn]
  · simp [imphDivFn, hn]

/-- Function-level defining equation for `imphDivFn`. -/
theorem imphDivFn_def : (imphDivFn : ℕ → ℂ) = fun n ↦ (imph n : ℂ) / (n : ℂ) := by
  ext n; exact imphDivFn_apply n

/-- The arithmetic function `imphDivFn` is multiplicative. -/
theorem imphDivFn_isMultiplicative : imphDivFn.IsMultiplicative := by
  refine ⟨by simp [imphDivFn_apply], fun {m n} hcop ↦ ?_⟩
  simp only [imphDivFn_apply, imph_mul_of_coprime hcop, Nat.cast_mul, div_mul_div_comm]

/-- On every positive prime power `p ^ k` (`1 ≤ k`), `imphDivFn (p ^ k) = 1 - 2 / p`. -/
theorem imphDivFn_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    imphDivFn (p ^ k) = 1 - 2 / (p : ℂ) := by
  rw [imphDivFn_apply, imph_prime_pow hp hk]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpk : ((p ^ k : ℕ) : ℂ) = (p : ℂ) ^ (k - 1) * (p : ℂ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    push_cast; ring
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.two_le, Nat.cast_ofNat, hpk]
  field_simp [hp0]

/-- On consecutive prime powers `p ^ k` and `p ^ (k - 1)` with `k ≥ 2`, `imphDivFn` agrees. -/
theorem imphDivFn_prime_pow_sub {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    imphDivFn (p ^ k) - imphDivFn (p ^ (k - 1)) = 0 := by
  rw [imphDivFn_prime_pow hp (by omega), imphDivFn_prime_pow hp (by omega), sub_self]

end WintnerAndImphDiv

/-! ### Odd-Prime Euler Product, Mean Value of `imph(n)/n`, and Summatory Asymptotic -/

section OddMoebiusAndMeanValue

private lemma three_mul_four_pow_omega_le {n : ℕ} (hn : 1 ≤ n) :
    3 * 4 ^ n.primeFactors.card ≤ 8 * n := by
  let S := n.primeFactors
  let S₁ := S.filter (· ≤ 3)
  let S₂ := S.filter (fun p ↦ ¬ p ≤ 3)
  have hS₂ : 4 ^ S₂.card ≤ ∏ p ∈ S₂, p := by
    calc 4 ^ S₂.card = ∏ _ ∈ S₂, 4 := (Finset.prod_const 4).symm
      _ ≤ ∏ p ∈ S₂, p := Finset.prod_le_prod fun p hp ↦ by
          rw [Finset.mem_filter] at hp; omega
  have hS₁_sub : ∀ p ∈ S₁, p = 2 ∨ p = 3 := fun p hp ↦ by
    have := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
    have := (Finset.mem_filter.mp hp).2; omega
  have hS₁ : 3 * 4 ^ S₁.card ≤ 8 * ∏ p ∈ S₁, p := by
    by_cases h2 : 2 ∈ S₁ <;> by_cases h3 : 3 ∈ S₁
    · have : S₁ = {2, 3} := by
        ext p; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨hS₁_sub p, by rintro (rfl | rfl) <;> assumption⟩
      rw [this]; norm_num
    · have : S₁ = {2} := by
        ext p; simp only [Finset.mem_singleton]
        exact ⟨fun hp ↦ (hS₁_sub p hp).resolve_right (by rintro rfl; exact h3 hp), (· ▸ h2)⟩
      rw [this]; norm_num
    · have : S₁ = {3} := by
        ext p; simp only [Finset.mem_singleton]
        exact ⟨fun hp ↦ (hS₁_sub p hp).resolve_left (by rintro rfl; exact h2 hp), (· ▸ h3)⟩
      rw [this]; norm_num
    · have : S₁ = ∅ := by
        ext p; simp only [Finset.notMem_empty, iff_false]
        intro hp; rcases hS₁_sub p hp with rfl | rfl <;> contradiction
      rw [this]; norm_num
  have hS_le_n : ∏ p ∈ S, p ≤ n := by
    have hn0 : n ≠ 0 := by omega
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn0]
    refine Finset.prod_le_prod fun p hp ↦ Nat.le_self_pow ?_ p
    exact ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hp)).ne'
  calc 3 * 4 ^ S.card
      = (3 * 4 ^ S₁.card) * 4 ^ S₂.card := by
        rw [← Finset.card_filter_add_card_filter_not (s := S) (p := (· ≤ 3)), pow_add]; ring
    _ ≤ (8 * ∏ p ∈ S₁, p) * ∏ p ∈ S₂, p := Nat.mul_le_mul hS₁ hS₂
    _ = 8 * ∏ p ∈ S, p := by
        rw [mul_assoc, Finset.prod_filter_mul_prod_filter_not S (· ≤ 3) (fun p ↦ p)]
    _ ≤ 8 * n := Nat.mul_le_mul_left 8 hS_le_n

private noncomputable def oddMoebiusTerm (n : ℕ) : ℝ :=
  if Odd n then (μ n : ℝ) * (2 : ℝ) ^ n.primeFactors.card / (n : ℝ) ^ 2 else 0

private lemma oddMoebiusTerm_zero : oddMoebiusTerm 0 = 0 := by simp [oddMoebiusTerm]
private lemma oddMoebiusTerm_one : oddMoebiusTerm 1 = 1 := by simp [oddMoebiusTerm]

private lemma oddMoebiusTerm_mul_of_coprime {m n : ℕ} (hcop : m.Coprime n) :
    oddMoebiusTerm (m * n) = oddMoebiusTerm m * oddMoebiusTerm n := by
  by_cases hm : Odd m <;> by_cases hn : Odd n
  · have hpf : (m * n).primeFactors.card = m.primeFactors.card + n.primeFactors.card := by
      rw [Nat.primeFactors_mul hm.pos.ne' hn.pos.ne',
        Finset.card_union_of_disjoint hcop.disjoint_primeFactors]
    simp only [oddMoebiusTerm, hm.mul hn, hm, hn, ↓reduceIte,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      Int.cast_mul, hpf, pow_add, Nat.cast_mul, mul_pow]
    ring
  · simp [oddMoebiusTerm, Nat.not_odd_iff_even.mpr ((Nat.not_odd_iff_even.mp hn).mul_left m), hn]
  · simp [oddMoebiusTerm, Nat.not_odd_iff_even.mpr ((Nat.not_odd_iff_even.mp hm).mul_right n),
      hm]
  · simp [oddMoebiusTerm, Nat.not_odd_iff_even.mpr ((Nat.not_odd_iff_even.mp hm).mul_right n),
      hm]

private lemma summable_norm_oddMoebiusTerm : Summable fun n : ℕ ↦ ‖oddMoebiusTerm n‖ := by
  refine ((Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left
    2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [oddMoebiusTerm_zero]
  · have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h4 : (4 : ℝ) ^ n.primeFactors.card ≤ 4 * (n : ℝ) := by
      have hnat : (3 : ℝ) * (4 : ℝ) ^ n.primeFactors.card ≤ 8 * (n : ℝ) := by
        exact_mod_cast three_mul_four_pow_omega_le hn
      linarith
    have h2 : (2 : ℝ) ^ n.primeFactors.card ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      calc ((2 : ℝ) ^ n.primeFactors.card) ^ 2 = (4 : ℝ) ^ n.primeFactors.card := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ 4 * (n : ℝ) := h4
        _ = (2 * (n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
            rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) 2,
              ← Real.rpow_mul hn_real.le]; norm_num
    have hmu : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
      simp only [ArithmeticFunction.moebius, ArithmeticFunction.coe_mk]; split_ifs <;> simp
    have hnorm : ‖oddMoebiusTerm n‖ ≤ (2 : ℝ) ^ n.primeFactors.card / (n : ℝ) ^ 2 := by
      simp only [oddMoebiusTerm]; split_ifs
      · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ _),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)]
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) hmu)
          (by positivity)
      · rw [norm_zero]; positivity
    have hpow : (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_real]; norm_num
    have hpos : (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_real _).ne'
    calc ‖oddMoebiusTerm n‖ ≤ (2 : ℝ) ^ n.primeFactors.card / (n : ℝ) ^ 2 := hnorm
      _ ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right h2 (by positivity)
      _ = 2 * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) := by rw [hpow]; field_simp [hpos]

private lemma oddMoebiusTerm_prime_pow_tsum (p : Nat.Primes) :
    (∑' e : ℕ, oddMoebiusTerm ((p : ℕ) ^ e)) =
      if 3 ≤ (p : ℕ) then 1 - 2 / (p : ℝ) ^ 2 else 1 := by
  have hzero : ∀ e : ℕ, e ∉ ({0, 1} : Finset ℕ) →
      oddMoebiusTerm ((p : ℕ) ^ e) = 0 := fun e he ↦ by
    have he2 : 2 ≤ e := by simp only [Finset.mem_insert, Finset.mem_singleton] at he; omega
    simp only [oddMoebiusTerm]; split_ifs
    · have hnsq : ¬ Squarefree ((p : ℕ) ^ e) := fun hsq ↦
        p.prop.ne_one (Nat.isUnit_iff.mp (hsq (p : ℕ) (sq (p : ℕ) ▸ Nat.pow_dvd_pow _ he2)))
      simp [ArithmeticFunction.moebius, hnsq]
    · rfl
  rw [tsum_eq_sum hzero, Finset.sum_pair zero_ne_one, pow_zero, pow_one, oddMoebiusTerm_one]
  by_cases hp3 : 3 ≤ (p : ℕ)
  · simp only [hp3, ↓reduceIte, oddMoebiusTerm, p.prop.odd_of_ne_two (by omega),
      ArithmeticFunction.moebius_apply_prime p.prop, p.prop.primeFactors,
      Finset.card_singleton, pow_one]
    ring
  · have hp_two : (p : ℕ) = 2 := by have := p.prop.two_le; omega
    simp [oddMoebiusTerm, hp_two, Nat.not_odd_iff_even.mpr even_two]

private lemma oddPrimeEulerProd_hasProd :
    HasProd (fun p : Nat.Primes ↦ if 3 ≤ (p : ℕ) then 1 - 2 / (p : ℝ) ^ 2 else 1)
      (∑' n : ℕ, oddMoebiusTerm n) :=
  (EulerProduct.eulerProduct_hasProd oddMoebiusTerm_one
    oddMoebiusTerm_mul_of_coprime summable_norm_oddMoebiusTerm
    oddMoebiusTerm_zero).congr_fun fun p ↦ (oddMoebiusTerm_prime_pow_tsum p).symm

private lemma oddPrimeEulerProd_hasProd_complex :
    HasProd (fun p : Nat.Primes ↦ if 3 ≤ (p : ℕ) then 1 - 2 / (p : ℂ) ^ 2 else 1)
      ((∏' p : Nat.Primes, if 3 ≤ (p : ℕ) then 1 - 2 / (p : ℝ) ^ 2 else 1 : ℝ) : ℂ) := by
  have hmap := oddPrimeEulerProd_hasProd.map Complex.ofRealHom Complex.continuous_ofReal
  rw [← oddPrimeEulerProd_hasProd.tprod_eq] at hmap
  have heq : (fun p : Nat.Primes ↦
      ((if 3 ≤ (p : ℕ) then 1 - 2 / (p : ℝ) ^ 2 else 1 : ℝ) : ℂ)) =
      fun p : Nat.Primes ↦ if 3 ≤ (p : ℕ) then 1 - 2 / (p : ℂ) ^ 2 else 1 := by
    funext p; split_ifs <;> simp [Complex.ofReal_sub, Complex.ofReal_div]
  exact heq ▸ hmap

private lemma oddPrimeEulerProd_ofReal :
    ((∏' p : Nat.Primes, if 3 ≤ (p : ℕ) then 1 - 2 / (p : ℝ) ^ 2 else 1 : ℝ) : ℂ) =
      ∏' p : Nat.Primes, if 3 ≤ (p : ℕ) then 1 - 2 / (p : ℂ) ^ 2 else 1 :=
  oddPrimeEulerProd_hasProd_complex.tprod_eq.symm

private lemma summable_prime_one_div_sq :
    Summable fun p : Nat.Primes ↦ (1 : ℝ) / (p : ℝ) ^ 2 :=
  (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.Primes.coe_nat_injective

private lemma imphDivFn_hp1 :
    Summable fun p : Nat.Primes ↦ ‖imphDivFn p - 1‖ / (p : ℝ) := by
  refine (summable_prime_one_div_sq.mul_left 2).congr fun p ↦ ?_
  have hp_eq : imphDivFn p = 1 - 2 / (p : ℂ) := by
    simpa only [pow_one] using imphDivFn_prime_pow p.prop le_rfl
  rw [hp_eq, show (1 - 2 / (p : ℂ) : ℂ) - 1 = -((2 : ℂ) / (p : ℂ)) by ring, norm_neg,
    norm_div, Complex.norm_ofNat, Complex.norm_natCast]
  ring

private lemma summable_primes_prod_inv_pow :
    Summable fun pk : Nat.Primes × ℕ ↦ (1 : ℝ) / (pk.1 : ℝ) ^ (pk.2 + 2) := by
  rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
  have hterm : ∀ (r : ℝ) (k : ℕ), (1 : ℝ) / r ^ (k + 2) = (1 / r ^ 2) * (r⁻¹) ^ k :=
    fun r k ↦ by rw [pow_add, inv_pow, div_eq_mul_inv, mul_inv]; ring
  refine ⟨fun p ↦ ((summable_geometric_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt))).mul_left
      (1 / (p : ℝ) ^ 2)).congr fun k ↦ (hterm (p : ℝ) k).symm,
    (summable_prime_one_div_sq.mul_left 2).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) fun p ↦ ?_⟩
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
  rw [tsum_congr (hterm (p : ℝ)), tsum_mul_left,
    tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)]
  have hle : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 2 := by
    have : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ zero_lt_two hp2
    rw [inv_le_comm₀ (by linarith) zero_lt_two]; linarith
  calc (1 / (p : ℝ) ^ 2) * (1 - (p : ℝ)⁻¹)⁻¹ ≤ (1 / (p : ℝ) ^ 2) * 2 :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 2 * (1 / (p : ℝ) ^ 2) := mul_comm _ _

private lemma imphDivFn_hp2 :
    Summable fun pk : Nat.Primes × ℕ ↦
      ‖imphDivFn (pk.1 ^ (pk.2 + 2))‖ / (pk.1 : ℝ) ^ (pk.2 + 2) := by
  refine summable_primes_prod_inv_pow.of_nonneg_of_le (fun _ ↦ by positivity) (fun ⟨p, k⟩ ↦ ?_)
  rw [imphDivFn_prime_pow p.prop (by omega)]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
  have hval : (1 - 2 / (p : ℂ) : ℂ) = ((1 - 2 / (p : ℝ) : ℝ) : ℂ) := by push_cast; ring
  have hnonneg : 0 ≤ 1 - 2 / (p : ℝ) := by rw [sub_nonneg, div_le_one (by linarith)]; exact hp2
  rw [hval, Complex.norm_real, Real.norm_of_nonneg hnonneg]
  exact div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ 2 / (p : ℝ) by positivity])
    (by positivity)

/-- Asymptotic mean value of `imph(n) / n` in `ℂ`. -/
theorem imphDiv_hasMeanValue :
    ArithmeticFunction.HasMeanValue (fun n : ℕ ↦ (imph n : ℂ) / (n : ℂ))
      ((1 / 2 : ℂ) *
        ∏' p : Nat.Primes, if 3 ≤ (p : ℕ) then 1 - 2 / (p : ℂ) ^ 2 else 1) := by
  have hw := wintner_mean_value_theorem imphDivFn_isMultiplicative imphDivFn_hp1 imphDivFn_hp2
  have hterm : (∏' p : Nat.Primes,
      (1 + (imphDivFn p - 1) / (p : ℂ) +
        ∑' k : ℕ, (imphDivFn (p ^ (k + 2)) - imphDivFn (p ^ (k + 1))) / (p : ℂ) ^ (k + 2))) =
      ∏' p : Nat.Primes, (1 - 2 / (p : ℂ) ^ 2) := by
    refine tprod_congr fun p ↦ ?_
    have hsub : ∀ k : ℕ,
        (imphDivFn (p ^ (k + 2)) - imphDivFn (p ^ (k + 1))) / (p : ℂ) ^ (k + 2) = 0 :=
      fun k ↦ by
        rw [show k + 1 = (k + 2) - 1 from rfl,
          imphDivFn_prime_pow_sub p.prop (by omega), zero_div]
    have hp1 : imphDivFn p = 1 - 2 / (p : ℂ) := by
      simpa only [pow_one] using imphDivFn_prime_pow p.prop le_rfl
    rw [tsum_congr hsub, tsum_zero, add_zero, hp1]; ring
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hmul_prod : HasProd (fun p : Nat.Primes ↦ 1 - 2 / (p : ℂ) ^ 2)
      ((1 / 2 : ℂ) * ∏' p : Nat.Primes, if 3 ≤ (p : ℕ) then 1 - 2 / (p : ℂ) ^ 2 else 1) := by
    refine ((hasProd_ite_eq p₂ (1 / 2 : ℂ)).mul
      (oddPrimeEulerProd_ofReal ▸ oddPrimeEulerProd_hasProd_complex)).congr_fun fun p ↦ ?_
    have hne : p ≠ p₂ ↔ 3 ≤ (p : ℕ) := by
      have hp2 : 2 ≤ (p : ℕ) := p.prop.two_le
      refine ⟨fun h ↦ by by_contra! hlt; exact h (Subtype.ext (by change (p : ℕ) = 2; omega)),
        fun h heq ↦ by have : (p : ℕ) = 2 := congrArg (fun q : Nat.Primes ↦ (q : ℕ)) heq; omega⟩
    by_cases h : p = p₂
    · simp only [h, ↓reduceIte]
      have hnot : ¬ 3 ≤ (p₂ : ℕ) := by norm_num [p₂]
      simp [hnot, p₂]; norm_num
    · simp [h, hne.mp h]
  rwa [hterm, hmul_prod.tprod_eq,
    show (fun n : ℕ ↦ (imphDivFn n : ℂ)) = fun n : ℕ ↦ (imph n : ℂ) / (n : ℂ) from
      funext imphDivFn_apply] at hw

/-- Real asymptotic mean value of `imph(n) / n`. -/
theorem imphDiv_tendsto_meanValue :
    Tendsto
      (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (imph n : ℝ) / (n : ℝ)) / x)
      atTop
      (𝓝 ((1 / 2 : ℝ) *
        ∏' p : Nat.Primes, if 3 ≤ (p : ℕ) then 1 - 2 / (p : ℝ) ^ 2 else 1)) := by
  rw [← ArithmeticFunction.hasMeanValue_ofReal_iff]
  simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_mul,
    Complex.ofReal_one, Complex.ofReal_ofNat, oddPrimeEulerProd_ofReal] using
    imphDiv_hasMeanValue

/-- Dirichlet series expansion of the odd-prime Euler product. -/
theorem prod_odd_primes_eq_tsum_moebius :
    (∏' p : Nat.Primes, if 3 ≤ (p : ℕ) then 1 - 2 / (p : ℝ) ^ 2 else 1) =
      1 + ∑' d : {d : ℕ // 1 < d ∧ Odd d},
        (ArithmeticFunction.moebius (d : ℕ) : ℝ) *
          (2 : ℝ) ^ (d : ℕ).primeFactors.card / ((d : ℕ) : ℝ) ^ 2 := by
  let S : Set ℕ := {d : ℕ | 1 < d ∧ Odd d}
  have hsplit := summable_norm_oddMoebiusTerm.of_norm.tsum_subtype_add_tsum_subtype_compl S
  have hcompl : (∑' d : ↑Sᶜ, oddMoebiusTerm d) = 1 := by
    rw [tsum_eq_single ⟨1, fun h ↦ by simp [S] at h⟩]
    · exact oddMoebiusTerm_one
    · rintro ⟨d, hd⟩ hne
      have hd1 : d ≠ 1 := fun h ↦ hne (Subtype.ext h)
      rcases eq_or_ne d 0 with rfl | hd0
      · exact oddMoebiusTerm_zero
      · simp [oddMoebiusTerm, show ¬ Odd d from fun hodd ↦ hd ⟨by omega, hodd⟩]
  have hS : (∑' d : S, oddMoebiusTerm d) =
      ∑' d : {d : ℕ // 1 < d ∧ Odd d},
        (ArithmeticFunction.moebius (d : ℕ) : ℝ) *
          (2 : ℝ) ^ (d : ℕ).primeFactors.card / ((d : ℕ) : ℝ) ^ 2 :=
    tsum_congr fun ⟨d, hd⟩ ↦ by simp [oddMoebiusTerm, hd.2]
  rw [oddPrimeEulerProd_hasProd.tprod_eq, ← hsplit, hcompl, hS, add_comm]

/-- Asymptotic formula for `∑_{1 ≤ n ≤ x} imph(n) / x ^ 2` via discrete partial summation. -/
theorem tendsto_sum_imph_div_sq :
    Tendsto
      (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (imph n : ℝ)) / x ^ 2)
      atTop
      (𝓝 ((1 / 4 : ℝ) *
        ∏' p : Nat.Primes, if 3 ≤ (p : ℕ) then 1 - 2 / (p : ℝ) ^ 2 else 1)) := by
  have hC := imphDiv_hasMeanValue.tendsto_sum_mul_div_sq
  have hC_eq : Tendsto
      (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (imph n : ℂ)) / (x : ℂ) ^ 2) atTop
      (𝓝 ((1 / 4 : ℂ) *
        ∏' p : Nat.Primes, if 3 ≤ (p : ℕ) then 1 - 2 / (p : ℂ) ^ 2 else 1)) := by
    rw [show (((1 / 2 : ℂ) *
        ∏' p : Nat.Primes, if 3 ≤ (p : ℕ) then 1 - 2 / (p : ℂ) ^ 2 else 1) / 2) =
        (1 / 4 : ℂ) *
          ∏' p : Nat.Primes, if 3 ≤ (p : ℕ) then 1 - 2 / (p : ℂ) ^ 2 else 1 by ring] at hC
    refine hC.congr fun x ↦ congrArg (· / (x : ℂ) ^ 2) (Finset.sum_congr rfl fun n hn ↦ ?_)
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega))
  have hre := (Complex.continuous_re.tendsto _).comp hC_eq
  have hlim_re : ((1 / 4 : ℂ) *
      ∏' p : Nat.Primes, if 3 ≤ (p : ℕ) then 1 - 2 / (p : ℂ) ^ 2 else 1).re =
      (1 / 4 : ℝ) *
        ∏' p : Nat.Primes, if 3 ≤ (p : ℕ) then 1 - 2 / (p : ℝ) ^ 2 else 1 := by
    rw [← oddPrimeEulerProd_ofReal]
    have hcast : (1 / 4 : ℂ) *
        ((∏' p : Nat.Primes, if 3 ≤ (p : ℕ) then 1 - 2 / (p : ℝ) ^ 2 else 1 : ℝ) : ℂ) =
        (((1 / 4 : ℝ) *
          ∏' p : Nat.Primes, if 3 ≤ (p : ℕ) then 1 - 2 / (p : ℝ) ^ 2 else 1 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_re]
  rw [hlim_re] at hre
  refine hre.congr fun x ↦ ?_
  dsimp only [Function.comp_def]
  rw [show (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (imph n : ℂ)) / (x : ℂ) ^ 2 =
    (((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (imph n : ℝ)) / x ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]

end OddMoebiusAndMeanValue

/-! ### Grosswald's Elementary Bound on `2 ^ Ω(n)` and `2 ^ ω(n)` -/

section GrosswaldBound

private def oddDivGenFn : ArithmeticFunction ℕ :=
  ⟨fun d ↦ if d = 0 then 0 else ∏ p ∈ d.primeFactors, 2 ^ (d.factorization p - 1), by simp⟩

private lemma oddDivGenFn_apply {d : ℕ} (hd : d ≠ 0) :
    oddDivGenFn d = ∏ p ∈ d.primeFactors, 2 ^ (d.factorization p - 1) := by
  simp [oddDivGenFn, hd]

private lemma oddDivGenFn_isMultiplicative : oddDivGenFn.IsMultiplicative := by
  refine ⟨by simp [oddDivGenFn], fun {m n} hcop ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm; · simp [oddDivGenFn]
  rcases eq_or_ne n 0 with rfl | hn; · simp [oddDivGenFn]
  have hdisj : Disjoint m.primeFactors n.primeFactors := hcop.disjoint_primeFactors
  rw [oddDivGenFn_apply (mul_ne_zero hm hn), oddDivGenFn_apply hm, oddDivGenFn_apply hn,
    Nat.primeFactors_mul hm hn, Finset.prod_union hdisj]
  congr 1 <;> refine Finset.prod_congr rfl fun p hp ↦ ?_
  · have hnot : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd ↦
      Finset.disjoint_left.mp hdisj hp
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hn⟩)
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, hnot, add_zero]
  · have hnot : m.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd ↦
      Finset.disjoint_right.mp hdisj hp
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hm⟩)
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, hnot, zero_add]

private lemma oddDivGenFn_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    oddDivGenFn (p ^ k) = 2 ^ (k - 1) := by
  rw [oddDivGenFn_apply (pow_ne_zero k hp.ne_zero), Nat.primeFactors_prime_pow (by omega) hp,
    Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]

private lemma two_pow_cardFactors_eq_sum_divisors {m : ℕ} (hm : m ≠ 0) :
    2 ^ ArithmeticFunction.cardFactors m = ∑ d ∈ m.divisors, oddDivGenFn d := by
  let f : ArithmeticFunction ℕ :=
    ⟨fun k ↦ if k = 0 then 0 else 2 ^ ArithmeticFunction.cardFactors k, by simp⟩
  have hf_mult : f.IsMultiplicative := ⟨by simp [f], fun {a b} _ ↦ by
    rcases eq_or_ne a 0 with rfl | ha; · simp [f]
    rcases eq_or_ne b 0 with rfl | hb; · simp [f]
    simp [f, ha, hb, mul_ne_zero ha hb, ArithmeticFunction.cardFactors_mul ha hb, pow_add]⟩
  have hconv : oddDivGenFn * (ζ : ArithmeticFunction ℕ) = f := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
      (oddDivGenFn_isMultiplicative.mul ArithmeticFunction.isMultiplicative_zeta) f hf_mult]
    intro p k hp
    rw [ArithmeticFunction.mul_zeta_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    rcases k with _ | k
    · simp [f, oddDivGenFn_isMultiplicative.map_one]
    · rw [Finset.sum_range_succ', pow_zero, oddDivGenFn_isMultiplicative.map_one]
      have hgeom : ∀ n : ℕ, 1 + ∑ j ∈ Finset.range (n + 1), 2 ^ j = 2 ^ (n + 1) := fun n ↦ by
        induction n with
        | zero => norm_num
        | succ n ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; ring
      rw [Finset.sum_congr rfl (fun j _ ↦ by
          rw [oddDivGenFn_prime_pow hp (by omega), Nat.add_sub_cancel]),
        add_comm _ 1, hgeom k]
      simp [f, hp.ne_zero, ArithmeticFunction.cardFactors_apply_prime_pow hp]
  simpa only [ArithmeticFunction.mul_zeta_apply, f, ArithmeticFunction.coe_mk, hm, ↓reduceIte]
    using (congrArg (fun g : ArithmeticFunction ℕ ↦ g m) hconv).symm

private noncomputable def grosswaldOddC : ℝ :=
  Real.exp (EulerProduct.meisselMertensConstant + 15 / Real.log 2 +
    6 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2)

private lemma odd_primeFactors_subset {d M : ℕ} (hd : d ≤ M) (hodd : Odd d) :
    d.primeFactors ⊆ (Nat.primesLE M).filter (3 ≤ ·) := fun p hp ↦ by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd)
      (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
  exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr
    ⟨(Nat.le_of_mem_primeFactors hp).trans hd, hp_prime⟩, by have := hp_prime.two_le; omega⟩

private lemma sum_odd_oddDivGen_div_le_prod (M : ℕ) :
    (∑ d ∈ (Finset.Icc 1 M).filter Odd, (oddDivGenFn d : ℝ) / (d : ℝ)) ≤
      ∏ p ∈ (Nat.primesLE M).filter (3 ≤ ·),
        ∑ e ∈ Finset.range (M + 1), (oddDivGenFn (p ^ e) : ℝ) / (p : ℝ) ^ e := by
  let S := (Finset.Icc 1 M).filter Odd
  let P := (Nat.primesLE M).filter (3 ≤ ·)
  let t : ℕ → Finset ℕ := fun _ ↦ Finset.range (M + 1)
  let f : ℕ → ℕ → ℝ := fun p e ↦ (oddDivGenFn (p ^ e) : ℝ) / (p : ℝ) ^ e
  let emb : S ↪ (∀ p ∈ P, ℕ) :=
    ⟨fun d p _ ↦ d.1.factorization p, fun d₁ d₂ h ↦ by
      have hd₁ := Finset.mem_filter.mp d₁.2
      have hd₂ := Finset.mem_filter.mp d₂.2
      refine Subtype.ext (Nat.eq_of_factorization_eq
        (by rw [Finset.mem_Icc] at hd₁; omega) (by rw [Finset.mem_Icc] at hd₂; omega)
        fun p ↦ ?_)
      by_cases hp : p ∈ P
      · exact congrFun (congrFun h p) hp
      · have hzero : ∀ d : S, d.1.factorization p = 0 := fun d ↦ by
          have hd := Finset.mem_filter.mp d.2
          by_contra hnz
          have hp_mem : p ∈ d.1.primeFactors := by
            rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hnz
          exact hp (odd_primeFactors_subset (Finset.mem_Icc.mp hd.1).2 hd.2 hp_mem)
        rw [hzero d₁, hzero d₂]⟩
  have hmem : ∀ d ∈ S.attach, emb d ∈ P.pi t := fun d _ ↦ by
    rw [Finset.mem_pi]; intro p hp; simp only [t, Finset.mem_range]
    have hd := Finset.mem_filter.mp d.2
    have hp_prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
    have h1 : d.1.factorization p < 2 ^ d.1.factorization p := Nat.lt_two_pow_self
    have h2 : 2 ^ d.1.factorization p ≤ p ^ d.1.factorization p :=
      Nat.pow_le_pow_left hp_prime.two_le _
    have h3 : p ^ d.1.factorization p ≤ d.1 :=
      Nat.ordProj_le p (by rw [Finset.mem_Icc] at hd; omega)
    have := (Finset.mem_Icc.mp hd.1).2
    change d.1.factorization p < M + 1; omega
  have hterm_eq : ∀ d : S,
      (∏ x ∈ P.attach, f x.1 (emb d x.1 x.2)) = (oddDivGenFn d.1 : ℝ) / (d.1 : ℝ) := fun d ↦ by
    have hd := Finset.mem_filter.mp d.2
    have hd_ne : d.1 ≠ 0 := by rw [Finset.mem_Icc] at hd; omega
    have hsub := odd_primeFactors_subset (Finset.mem_Icc.mp hd.1).2 hd.2
    change (∏ x ∈ P.attach, f x.1 (d.1.factorization x.1)) = _
    rw [Finset.prod_attach P (fun p ↦ f p (d.1.factorization p)),
      (Finset.prod_subset hsub fun p _ hp_not ↦ by
        have hfac0 : d.1.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp_not)
        simp [f, hfac0, oddDivGenFn_isMultiplicative.map_one]).symm]
    dsimp only [f]; rw [Finset.prod_div_distrib]
    congr 1
    · rw [oddDivGenFn_apply hd_ne, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      rw [oddDivGenFn_prime_pow hp_prime
        (hp_prime.factorization_pos_of_dvd hd_ne (Nat.dvd_of_mem_primeFactors hp))]
    · simpa only [Nat.cast_prod, Nat.cast_pow] using
        (congrArg (Nat.cast (R := ℝ)) (Nat.prod_primeFactors_pow_factorization hd_ne)).symm
  have hsub_pi : S.attach.map emb ⊆ P.pi t := by
    intro φ hφ; rw [Finset.mem_map] at hφ; rcases hφ with ⟨d, hd, rfl⟩; exact hmem d hd
  calc (∑ d ∈ S, (oddDivGenFn d : ℝ) / (d : ℝ))
      = ∑ d ∈ S.attach, (oddDivGenFn d.1 : ℝ) / (d.1 : ℝ) := (Finset.sum_attach _ _).symm
    _ = ∑ d ∈ S.attach, ∏ x ∈ P.attach, f x.1 (emb d x.1 x.2) :=
        Finset.sum_congr rfl fun d _ ↦ (hterm_eq d).symm
    _ = ∑ φ ∈ S.attach.map emb, ∏ x ∈ P.attach, f x.1 (φ x.1 x.2) :=
        (Finset.sum_map S.attach emb (fun φ ↦ ∏ x ∈ P.attach, f x.1 (φ x.1 x.2))).symm
    _ ≤ ∑ φ ∈ P.pi t, ∏ x ∈ P.attach, f x.1 (φ x.1 x.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_pi
          (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
    _ = ∏ p ∈ P, ∑ e ∈ Finset.range (M + 1), f p e := (Finset.prod_sum P t f).symm

private lemma sum_odd_oddDivGen_div_le {y : ℝ} (hy : 2 ≤ y) :
    (∑ d ∈ (Finset.Icc 1 ⌊y⌋₊).filter Odd, (oddDivGenFn d : ℝ) / (d : ℝ)) ≤
      Real.log y * grosswaldOddC := by
  let M := ⌊y⌋₊
  let P := (Nat.primesLE M).filter (3 ≤ ·)
  have hfac_le : ∀ p ∈ P,
      (∑ e ∈ Finset.range (M + 1), (oddDivGenFn (p ^ e) : ℝ) / (p : ℝ) ^ e) ≤
        Real.exp (1 / (p : ℝ) + 6 / (p : ℝ) ^ 2) := fun p hp ↦ by
    have hp_prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hp_sub2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    rw [Finset.sum_range_succ', pow_zero, oddDivGenFn_isMultiplicative.map_one]
    have hgeom_eq :
        (∑ j ∈ Finset.range M, (oddDivGenFn (p ^ (j + 1)) : ℝ) / (p : ℝ) ^ (j + 1)) =
          (1 / (p : ℝ)) * ∑ j ∈ Finset.range M, (2 / (p : ℝ)) ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [oddDivGenFn_prime_pow hp_prime (by omega), Nat.add_sub_cancel, Nat.cast_pow,
        Nat.cast_ofNat, pow_succ', div_pow]
      ring
    have hgeom_le : ∑ j ∈ Finset.range M, (2 / (p : ℝ)) ^ j ≤ (p : ℝ) / ((p : ℝ) - 2) := by
      rw [geom_sum_eq (fun h ↦ by rw [div_eq_one_iff_eq hp_pos.ne'] at h; linarith)]
      have h1_sub : 0 < 1 - 2 / (p : ℝ) := by rw [sub_pos, div_lt_one hp_pos]; linarith
      have hpow_nn : 0 ≤ (2 / (p : ℝ)) ^ M := by positivity
      calc ((2 / (p : ℝ)) ^ M - 1) / (2 / (p : ℝ) - 1)
          = (1 - (2 / (p : ℝ)) ^ M) / (1 - 2 / (p : ℝ)) := by
            rw [← neg_sub 1 ((2 / (p : ℝ)) ^ M), ← neg_sub 1 (2 / (p : ℝ)), neg_div_neg_eq]
        _ ≤ 1 / (1 - 2 / (p : ℝ)) := div_le_div_of_nonneg_right (by linarith) h1_sub.le
        _ = (p : ℝ) / ((p : ℝ) - 2) := by field_simp
    have hstep1 : 1 + (1 / (p : ℝ)) * (∑ j ∈ Finset.range M, (2 / (p : ℝ)) ^ j) ≤
        1 + 1 / ((p : ℝ) - 2) := by
      have := mul_le_mul_of_nonneg_left hgeom_le (by positivity : 0 ≤ 1 / (p : ℝ))
      rw [show (1 / (p : ℝ)) * ((p : ℝ) / ((p : ℝ) - 2)) = 1 / ((p : ℝ) - 2) by
        field_simp [hp_pos.ne', hp_sub2.ne']] at this
      linarith
    have hstep2 : 1 / ((p : ℝ) - 2) ≤ 1 / (p : ℝ) + 6 / (p : ℝ) ^ 2 := by
      have hid : 1 / ((p : ℝ) - 2) - 1 / (p : ℝ) = 2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
        field_simp [hp_pos.ne', hp_sub2.ne']; ring
      have hbound : 2 / ((p : ℝ) * ((p : ℝ) - 2)) ≤ 6 / (p : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    calc (∑ j ∈ Finset.range M, (oddDivGenFn (p ^ (j + 1)) : ℝ) / (p : ℝ) ^ (j + 1)) +
          ((1 : ℕ) : ℝ) / 1
        = 1 + (1 / (p : ℝ)) * ∑ j ∈ Finset.range M, (2 / (p : ℝ)) ^ j := by
          rw [Nat.cast_one, div_one, hgeom_eq, add_comm]
      _ ≤ Real.exp (1 / (p : ℝ) + 6 / (p : ℝ) ^ 2) := by
          linarith [Real.add_one_le_exp (1 / (p : ℝ) + 6 / (p : ℝ) ^ 2)]
  have hmertens : ∑ p ∈ P, (1 / (p : ℝ)) ≤
      Real.log (Real.log y) + EulerProduct.meisselMertensConstant + 15 / Real.log 2 := by
    have hsub : ∑ p ∈ P, (1 / (p : ℝ)) ≤ EulerProduct.mertensSecondSum y := by
      rw [EulerProduct.mertensSecondSum_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ ↦ by positivity)
    have hdiv : 15 / Real.log y ≤ 15 / Real.log 2 :=
      div_le_div_of_nonneg_left (by norm_num) (Real.log_pos one_lt_two)
        (Real.log_le_log two_pos hy)
    have habs := (abs_le.mp
      (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hy)).2
    linarith
  have hsq : ∑ p ∈ P, (6 / (p : ℝ) ^ 2) ≤ 6 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := by
    have heq : ∑ p ∈ P, (6 / (p : ℝ) ^ 2) = 6 * ∑ p ∈ P, 1 / (p : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left
      ((Real.summable_one_div_nat_pow.mpr one_lt_two).sum_le_tsum P fun _ _ ↦ by positivity)
      (by norm_num)
  calc (∑ d ∈ (Finset.Icc 1 M).filter Odd, (oddDivGenFn d : ℝ) / (d : ℝ))
      ≤ ∏ p ∈ P, ∑ e ∈ Finset.range (M + 1), (oddDivGenFn (p ^ e) : ℝ) / (p : ℝ) ^ e :=
        sum_odd_oddDivGen_div_le_prod M
    _ ≤ ∏ p ∈ P, Real.exp (1 / (p : ℝ) + 6 / (p : ℝ) ^ 2) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hfac_le
    _ = Real.exp ((∑ p ∈ P, 1 / (p : ℝ)) + ∑ p ∈ P, 6 / (p : ℝ) ^ 2) := by
        rw [← Real.exp_sum, Finset.sum_add_distrib]
    _ ≤ Real.exp (Real.log (Real.log y) +
          (EulerProduct.meisselMertensConstant + 15 / Real.log 2 +
            6 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.log y * grosswaldOddC := by
        rw [Real.exp_add, Real.exp_log (Real.log_pos (by linarith))]; rfl

private lemma sum_odd_two_pow_cardFactors_le {x y : ℝ} (hx : 2 ≤ x) (hy1 : 1 ≤ y) (hyx : y ≤ x) :
    (∑ m ∈ (Finset.Icc 1 ⌊y⌋₊).filter Odd, (2 : ℝ) ^ ArithmeticFunction.cardFactors m) ≤
      max grosswaldOddC (1 / Real.log 2) * y * Real.log x := by
  let C₁ := max grosswaldOddC (1 / Real.log 2)
  rcases lt_or_ge y 2 with hy_lt | hy_ge
  · have hfloor : ⌊y⌋₊ = 1 :=
      Nat.floor_eq_iff (by linarith) |>.mpr ⟨by exact_mod_cast hy1, by exact_mod_cast hy_lt⟩
    have hset : (Finset.Icc 1 ⌊y⌋₊).filter Odd = {1} := by
      rw [hfloor]; ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      exact ⟨fun ⟨h, _⟩ ↦ by omega, by rintro rfl; exact ⟨⟨le_rfl, le_rfl⟩, odd_one⟩⟩
    rw [hset, Finset.sum_singleton, ArithmeticFunction.cardFactors_one, pow_zero]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    calc (1 : ℝ) = (1 / Real.log 2) * 1 * Real.log 2 := by field_simp [hlog2.ne']
      _ ≤ C₁ * y * Real.log x := mul_le_mul
          (mul_le_mul (le_max_right _ _) hy1 zero_le_one (by positivity))
          (Real.log_le_log two_pos hx) hlog2.le (by positivity)
  · let S := (Finset.Icc 1 ⌊y⌋₊).filter Odd
    have hswap :
        (∑ m ∈ S, (2 : ℝ) ^ ArithmeticFunction.cardFactors m) =
          ∑ d ∈ S, (oddDivGenFn d : ℝ) * ((S.filter (d ∣ ·)).card : ℝ) := by
      calc (∑ m ∈ S, (2 : ℝ) ^ ArithmeticFunction.cardFactors m)
          = ∑ m ∈ S, ∑ d ∈ m.divisors, (oddDivGenFn d : ℝ) :=
            Finset.sum_congr rfl fun m hm ↦ by
              have hm0 : m ≠ 0 := by
                have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1; omega
              simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum] using
                congrArg (Nat.cast (R := ℝ)) (two_pow_cardFactors_eq_sum_divisors hm0)
        _ = ∑ m ∈ S, ∑ d ∈ S, if d ∣ m then (oddDivGenFn d : ℝ) else 0 :=
            Finset.sum_congr rfl fun m hm ↦ by
              have hm_mem := Finset.mem_filter.mp hm
              have hm_le : m ≤ ⌊y⌋₊ := (Finset.mem_Icc.mp hm_mem.1).2
              have hm_ne : m ≠ 0 := by rw [Finset.mem_Icc] at hm_mem; omega
              have hsub : m.divisors ⊆ S := fun d hd ↦ by
                have hdvd := (Nat.mem_divisors.mp hd).1
                exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
                  ⟨Nat.pos_of_dvd_of_pos hdvd hm_ne.bot_lt,
                    (Nat.le_of_dvd hm_ne.bot_lt hdvd).trans hm_le⟩, hm_mem.2.of_dvd_nat hdvd⟩
              rw [← Finset.sum_filter]
              refine Finset.sum_congr (by
                ext d; simp only [Finset.mem_filter]
                exact ⟨fun hd ↦ ⟨hsub hd, (Nat.mem_divisors.mp hd).1⟩,
                  fun ⟨_, hdm⟩ ↦ Nat.mem_divisors.mpr ⟨hdm, hm_ne⟩⟩) fun _ _ ↦ rfl
        _ = ∑ d ∈ S, ∑ m ∈ S, if d ∣ m then (oddDivGenFn d : ℝ) else 0 := Finset.sum_comm
        _ = ∑ d ∈ S, (oddDivGenFn d : ℝ) * ((S.filter (d ∣ ·)).card : ℝ) :=
            Finset.sum_congr rfl fun d _ ↦ by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hcard_le : ∀ d ∈ S, ((S.filter (d ∣ ·)).card : ℝ) ≤ y / (d : ℝ) := fun d hd ↦ by
      have hd_pos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hsub : S.filter (d ∣ ·) ⊆ (Finset.Icc 1 (⌊y⌋₊ / d)).image (d * ·) := fun m hm ↦ by
        rw [Finset.mem_filter] at hm
        have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm.1).1
        exact Finset.mem_image.mpr ⟨m / d, Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd hm_icc.1 hm.2) hd_pos, Nat.div_le_div_right hm_icc.2⟩,
          Nat.mul_div_cancel' hm.2⟩
      have hle_nat : (S.filter (d ∣ ·)).card ≤ ⌊y⌋₊ / d :=
        (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [Nat.card_Icc]))
      have h1 : ((S.filter (d ∣ ·)).card : ℝ) ≤ ((⌊y⌋₊ / d : ℕ) : ℝ) := by exact_mod_cast hle_nat
      have h2 : ((⌊y⌋₊ / d : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) / (d : ℝ) :=
        (le_div_iff₀ (by exact_mod_cast hd_pos)).mpr
          (by exact_mod_cast Nat.div_mul_le_self ⌊y⌋₊ d)
      exact h1.trans (h2.trans (div_le_div_of_nonneg_right (Nat.floor_le (by linarith))
        (by positivity)))
    have hsum_bound : (∑ d ∈ S, (oddDivGenFn d : ℝ) * ((S.filter (d ∣ ·)).card : ℝ)) ≤
        y * ∑ d ∈ S, (oddDivGenFn d : ℝ) / (d : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun d hd ↦ ?_
      calc (oddDivGenFn d : ℝ) * ((S.filter (d ∣ ·)).card : ℝ)
          ≤ (oddDivGenFn d : ℝ) * (y / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left (hcard_le d hd) (Nat.cast_nonneg _)
        _ = y * ((oddDivGenFn d : ℝ) / (d : ℝ)) := by ring
    calc (∑ m ∈ S, (2 : ℝ) ^ ArithmeticFunction.cardFactors m)
        = ∑ d ∈ S, (oddDivGenFn d : ℝ) * ((S.filter (d ∣ ·)).card : ℝ) := hswap
      _ ≤ y * ∑ d ∈ S, (oddDivGenFn d : ℝ) / (d : ℝ) := hsum_bound
      _ ≤ y * (Real.log y * grosswaldOddC) :=
          mul_le_mul_of_nonneg_left (sum_odd_oddDivGen_div_le hy_ge) (by linarith)
      _ = grosswaldOddC * y * Real.log y := by ring
      _ ≤ C₁ * y * Real.log x :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
            (Real.log_le_log (by linarith) hyx) (Real.log_nonneg (by linarith)) (by positivity)

/-- **Grosswald's elementary upper bound for `2 ^ Ω(n)`**:
`∑_{1 ≤ n ≤ x} 2 ^ Ω(n) ≤ C * x * (log x) ^ 2` for `x ≥ 2`. -/
theorem grosswald_two_pow_bigOmega_bound :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (2 : ℝ) ^ (ArithmeticFunction.cardFactors n)) ≤
        C * x * (Real.log x) ^ 2 := by
  let C₁ := max grosswaldOddC (1 / Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨2 * C₁ / Real.log 2, by positivity, fun x hx ↦ ?_⟩
  let A := ⌊Real.log x / Real.log 2⌋₊
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
  have hmaps : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, n.factorization 2 ∈ Finset.range (A + 1) := fun n hn ↦ by
    rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]
    have h1 : (2 ^ (n.factorization 2) : ℕ) ≤ n := Nat.ordProj_le 2 (by omega)
    have h2 : (2 : ℝ) ^ (n.factorization 2) ≤ x := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        ((Nat.cast_le (α := ℝ)).mpr (h1.trans hn.2)).trans (Nat.floor_le (by linarith))
    have hlog_le : ((n.factorization 2 : ℕ) : ℝ) * Real.log 2 ≤ Real.log x := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2
    have hle_floor : n.factorization 2 ≤ A := Nat.le_floor ((le_div_iff₀ hlog2).mpr hlog_le)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ a ∈ Finset.range (A + 1),
      (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n.factorization 2 = a),
        (2 : ℝ) ^ (ArithmeticFunction.cardFactors n)) ≤ C₁ * x * Real.log x := fun a ha ↦ by
    have ha_le : (a : ℝ) ≤ Real.log x / Real.log 2 :=
      ((Nat.cast_le (α := ℝ)).mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))).trans
        (Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog2.le))
    have h2a_le : (2 : ℝ) ^ a ≤ x := by
      rw [← Real.log_le_log_iff (by positivity) (by linarith), Real.log_pow]
      exact (le_div_iff₀ hlog2).mp ha_le
    let Sa := (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n.factorization 2 = a)
    let Ta := (Finset.Icc 1 ⌊x / (2 : ℝ) ^ a⌋₊).filter Odd
    let partOdd : ℕ → ℕ := fun n ↦ n / 2 ^ (n.factorization 2)
    let emb : Sa ↪ ℕ := ⟨fun n ↦ partOdd n.1, fun n₁ n₂ heq ↦ by
      have hrec1 : 2 ^ a * partOdd n₁.1 = n₁.1 := by
        dsimp only [partOdd]; rw [← (Finset.mem_filter.mp n₁.2).2]
        exact Nat.ordProj_mul_ordCompl_eq_self n₁.1 2
      have hrec2 : 2 ^ a * partOdd n₂.1 = n₂.1 := by
        dsimp only [partOdd]; rw [← (Finset.mem_filter.mp n₂.2).2]
        exact Nat.ordProj_mul_ordCompl_eq_self n₂.1 2
      have heq' : partOdd n₁.1 = partOdd n₂.1 := heq
      exact Subtype.ext (by rw [← hrec1, ← hrec2, heq'])⟩
    have hsub_Ta : Sa.attach.map emb ⊆ Ta := by
      intro m hm; rw [Finset.mem_map] at hm; rcases hm with ⟨n, _, rfl⟩
      have hn := Finset.mem_filter.mp n.2
      have hn_icc := Finset.mem_Icc.mp hn.1
      have hn0 : n.1 ≠ 0 := by omega
      have hrec : 2 ^ a * partOdd n.1 = n.1 := by
        dsimp only [partOdd]; rw [← hn.2]; exact Nat.ordProj_mul_ordCompl_eq_self n.1 2
      have hm_real : ((partOdd n.1 : ℕ) : ℝ) ≤ x / (2 : ℝ) ^ a := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : (2 ^ a * partOdd n.1 : ℕ) ≤ ⌊x⌋₊ := by rw [hrec]; exact hn_icc.2
        simpa [Nat.cast_mul, Nat.cast_pow, mul_comm] using
          ((Nat.cast_le (α := ℝ)).mpr h1).trans (Nat.floor_le (by linarith))
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ordCompl_pos 2 hn0,
        Nat.le_floor hm_real⟩, Nat.not_even_iff_odd.mp
          (even_iff_two_dvd.not.mpr (Nat.not_dvd_ordCompl Nat.prime_two hn0))⟩
    have hterm_eq : ∀ n : Sa, (2 : ℝ) ^ (ArithmeticFunction.cardFactors n.1) =
        (2 : ℝ) ^ a * (2 : ℝ) ^ (ArithmeticFunction.cardFactors (emb n)) := fun n ↦ by
      have hn := Finset.mem_filter.mp n.2
      have hn0 : n.1 ≠ 0 := by rw [Finset.mem_Icc] at hn; omega
      have hrec : n.1 = 2 ^ a * partOdd n.1 := by
        dsimp only [partOdd]; rw [← hn.2]; exact (Nat.ordProj_mul_ordCompl_eq_self n.1 2).symm
      conv_lhs => rw [hrec]
      rw [ArithmeticFunction.cardFactors_mul (pow_ne_zero a two_ne_zero)
          (Nat.ordCompl_pos 2 hn0).ne',
        ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two, pow_add]
      rfl
    calc (∑ n ∈ Sa, (2 : ℝ) ^ (ArithmeticFunction.cardFactors n))
        = ∑ n ∈ Sa.attach, (2 : ℝ) ^ (ArithmeticFunction.cardFactors n.1) :=
          (Finset.sum_attach _ _).symm
      _ = ∑ n ∈ Sa.attach, (2 : ℝ) ^ a * (2 : ℝ) ^ (ArithmeticFunction.cardFactors (emb n)) :=
          Finset.sum_congr rfl fun n _ ↦ hterm_eq n
      _ = (2 : ℝ) ^ a * ∑ m ∈ Sa.attach.map emb,
            (2 : ℝ) ^ (ArithmeticFunction.cardFactors m) := by
          rw [← Finset.mul_sum, Finset.sum_map]
      _ ≤ (2 : ℝ) ^ a * ∑ m ∈ Ta, (2 : ℝ) ^ (ArithmeticFunction.cardFactors m) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_Ta fun _ _ _ ↦ by positivity)
            (by positivity)
      _ ≤ (2 : ℝ) ^ a * (C₁ * (x / (2 : ℝ) ^ a) * Real.log x) :=
          mul_le_mul_of_nonneg_left (sum_odd_two_pow_cardFactors_le hx
            ((one_le_div (by positivity)).mpr h2a_le)
            (div_le_self (by linarith) (by exact_mod_cast Nat.one_le_pow a 2 zero_lt_two)))
            (by positivity)
      _ = C₁ * x * Real.log x := by
          have h2a_ne : (2 : ℝ) ^ a ≠ 0 := by positivity
          field_simp [h2a_ne]
  have hA1 : ((A + 1 : ℕ) : ℝ) ≤ (2 / Real.log 2) * Real.log x := by
    have hA_le : (A : ℝ) ≤ Real.log x / Real.log 2 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog2.le)
    have h1_le : 1 ≤ Real.log x / Real.log 2 := (one_le_div hlog2).mpr hlogx
    rw [Nat.cast_add, Nat.cast_one]
    linarith [show (2 / Real.log 2) * Real.log x = 2 * (Real.log x / Real.log 2) by ring]
  calc (∑ a ∈ Finset.range (A + 1),
          ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n.factorization 2 = a),
            (2 : ℝ) ^ (ArithmeticFunction.cardFactors n))
      ≤ ∑ _ ∈ Finset.range (A + 1), (C₁ * x * Real.log x) := Finset.sum_le_sum hfiber
    _ = ((A + 1 : ℕ) : ℝ) * (C₁ * x * Real.log x) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((2 / Real.log 2) * Real.log x) * (C₁ * x * Real.log x) :=
        mul_le_mul_of_nonneg_right hA1
          (mul_nonneg (mul_nonneg hC₁_pos.le (by linarith)) (Real.log_nonneg (by linarith)))
    _ = (2 * C₁ / Real.log 2) * x * (Real.log x) ^ 2 := by ring

/-- Grosswald-style average-order upper bound for `2 ^ ω(n)` deduced from
`grosswald_two_pow_bigOmega_bound`. -/
theorem grosswald_two_pow_omega_bound :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (2 : ℝ) ^ n.primeFactors.card) ≤
        C * x * (Real.log x) ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ := grosswald_two_pow_bigOmega_bound
  refine ⟨C, hC_pos, fun x hx ↦ (Finset.sum_le_sum fun n _ ↦ ?_).trans (hC x hx)⟩
  have hle : n.primeFactors.card ≤ ArithmeticFunction.cardFactors n := by
    rw [← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
      ArithmeticFunction.cardDistinctFactors_eq_length_dedup_primeFactorsList,
      ArithmeticFunction.cardFactors_apply]
    exact (List.dedup_sublist n.primeFactorsList).length_le
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle

end GrosswaldBound

end Papers.arxiv_2012_11081
