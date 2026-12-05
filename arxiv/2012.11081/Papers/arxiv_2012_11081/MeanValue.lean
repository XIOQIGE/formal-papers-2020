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

public import Papers.arxiv_2012_11081.ImphMeanValue
public import Papers.arxiv_2012_11081.MainTheorem
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

/-!
# Mean Value of `𝒯(n)` and the Feller–Tornier Constant (Section 4)

This module completes the formalization of Section 4 of Mizan R. Khan and Riaz R. Khan, *"To count
clean triangles we count on $imph(n)$"* (`arXiv:2012.11081`), under standard Lean axioms:

1. **Summatory asymptotic for `𝒯(n)`**: `tendsto_sum_cleanTriangleCount_div_sq`
   and `tendsto_sum_cleanTriangleCount_div_sq_nat`, combining `MainTheorem`,
   `tendsto_sum_imph_div_sq`, and `grosswald_two_pow_omega_bound`.
2. **The Feller–Tornier constant**: `fellerTornierConstant`,
   `fellerTornierConstant_def`, `prod_primes_one_sub_two_div_sq_eq`,
   `fellerTornierConstant_eq_meanValue`, `fellerTornierConstant_eq_one_add_half_meanValue`, and
   `tendsto_sum_cleanTriangleCount_div_sq_fellerTornier`.
3. **Euler-product and `ζ(2)` identities**: `fellerTornierConstant_eq_pi_sq_prod` and
   `fellerTornierConstant_eq_zeta_two_prod`.
4. **Asymptotic density characterization**: `tendsto_density_evenPrimePowGtOne_eq_fellerTornier`,
   confirming via Wintner's mean-value theorem that `fellerTornierConstant` equals the natural
   density of positive integers having an even number of prime factors appearing with exponent
   at least `2`.

## Source correspondence

* `main.tex` (`arXiv:2012.11081`, Section 4):
  - Corollary (, `main.tex:487-498`):
    `tendsto_sum_cleanTriangleCount_div_sq`, `tendsto_sum_cleanTriangleCount_div_sq_nat`.
  - Feller–Tornier constant (, `main.tex:500-505`):
    `fellerTornierConstant`, `fellerTornierConstant_eq_meanValue`,
    `fellerTornierConstant_eq_one_add_half_meanValue`, `fellerTornierConstant_eq_pi_sq_prod`,
    `fellerTornierConstant_eq_zeta_two_prod`.
  - Density interpretation (`main.tex:504`):
    `tendsto_density_evenPrimePowGtOne_eq_fellerTornier`.

## Formalization Notes

None for the declarations in this module.
-/

public section

open Filter
open scoped Topology ArithmeticFunction.Moebius

namespace Papers.arxiv_2012_11081

/-! ### Mean-Value Asymptotic for `𝒯(n)` (, `main.tex:487-498`) -/

section CleanTriangleMeanValue

/-- Asymptotic formula for `∑_{1 ≤ n ≤ x} 𝒯(n) / x ^ 2` (,
`main.tex:487-498`). -/
theorem tendsto_sum_cleanTriangleCount_div_sq :
    Tendsto
      (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (cleanTriangleCount n : ℝ)) / x ^ 2)
      atTop
      (𝓝 ((1 / 24 : ℝ) *
        ∏' p : Nat.Primes, if 3 ≤ (p : ℕ) then 1 - 2 / (p : ℝ) ^ 2 else 1)) := by
  let L : ℝ :=
    (1 / 4 : ℝ) * ∏' p : Nat.Primes, if 3 ≤ (p : ℕ) then 1 - 2 / (p : ℝ) ^ 2 else 1
  obtain ⟨C, _, hC⟩ := grosswald_two_pow_omega_bound
  let lower : ℝ → ℝ := fun x ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (imph n : ℝ)) / x ^ 2
  let mid : ℝ → ℝ :=
    fun x ↦ 6 * ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (cleanTriangleCount n : ℝ)) / x ^ 2)
  let upper : ℝ → ℝ := fun x ↦
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (imph n : ℝ)) / x ^ 2 +
      (2 * C * (Real.log x ^ 2 / (1 * x)) + 3 / x)
  have hlower : Tendsto lower atTop (𝓝 L) := tendsto_sum_imph_div_sq
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x ^ 2 / (1 * x)) atTop (𝓝 0) := by
    simpa only [add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hinv : Tendsto (fun x : ℝ ↦ 3 / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have herr : Tendsto (fun x : ℝ ↦ 2 * C * (Real.log x ^ 2 / (1 * x)) + 3 / x)
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hlog.const_mul (2 * C)).add hinv
  have hupper : Tendsto upper atTop (𝓝 L) := by
    rw [← add_zero L]
    exact hlower.add herr
  have hle_lo : ∀ᶠ x in atTop, lower x ≤ mid x := by
    refine (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_
    have hx2 : 0 < x ^ 2 := by positivity
    dsimp only [lower, mid]
    rw [mul_div_assoc', Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ ↦ ?_) hx2.le
    linarith [(cleanTriangleCount_sub_imph_bound n).1]
  have hle_hi : ∀ᶠ x in atTop, mid x ≤ upper x := by
    refine (eventually_ge_atTop (2 : ℝ)).mono fun x hx ↦ ?_
    have hx0 : x ≠ 0 := by linarith
    have hx2 : 0 < x ^ 2 := by positivity
    dsimp only [mid, upper]
    rw [mul_div_assoc', Finset.mul_sum]
    have hsum_le :
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, 6 * (cleanTriangleCount n : ℝ)) ≤
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (imph n : ℝ)) +
            (2 * C * x * (Real.log x) ^ 2 + 3 * x) := by
      have hdiff_sum :
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (6 * (cleanTriangleCount n : ℝ) - (imph n : ℝ))) ≤
            ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (2 * (2 : ℝ) ^ n.primeFactors.card + 3) :=
        Finset.sum_le_sum fun n _ ↦ (cleanTriangleCount_sub_imph_bound n).2
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hdiff_sum
      simp only [← Finset.mul_sum] at hdiff_sum
      have h3_sum : (∑ _ ∈ Finset.Icc 1 ⌊x⌋₊, (3 : ℝ)) ≤ 3 * x := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_one_sub_one, nsmul_eq_mul]
        have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
        linarith
      rw [← Finset.mul_sum]
      linarith [hC x hx]
    have hdiv_le := div_le_div_of_nonneg_right hsum_le hx2.le
    have hsplit : ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (imph n : ℝ)) +
        (2 * C * x * (Real.log x) ^ 2 + 3 * x)) / x ^ 2 =
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (imph n : ℝ)) / x ^ 2 +
          (2 * C * (Real.log x ^ 2 / (1 * x)) + 3 / x) := by
      field_simp [hx0]
    exact hdiv_le.trans_eq hsplit
  have hmid : Tendsto mid atTop (𝓝 L) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper hle_lo hle_hi
  have hdiv6 := hmid.div_const (6 : ℝ)
  have heq_lim : L / 6 =
      (1 / 24 : ℝ) * ∏' p : Nat.Primes, if 3 ≤ (p : ℕ) then 1 - 2 / (p : ℝ) ^ 2 else 1 := by
    dsimp only [L]; ring
  rw [heq_lim] at hdiv6
  refine hdiv6.congr fun x ↦ ?_
  dsimp only [mid]
  ring

/-- Natural-number restriction of `tendsto_sum_cleanTriangleCount_div_sq`. -/
theorem tendsto_sum_cleanTriangleCount_div_sq_nat :
    Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (cleanTriangleCount n : ℝ)) / (N : ℝ) ^ 2)
      atTop
      (𝓝 ((1 / 24 : ℝ) *
        ∏' p : Nat.Primes, if 3 ≤ (p : ℕ) then 1 - 2 / (p : ℝ) ^ 2 else 1)) := by
  simpa only [Function.comp_def, Nat.floor_natCast] using
    tendsto_sum_cleanTriangleCount_div_sq.comp tendsto_natCast_atTop_atTop

end CleanTriangleMeanValue

/-! ### The Feller–Tornier Constant (, `main.tex:500-505`) -/

section FellerTornier

private lemma four_pow_omega_le_four_mul {n : ℕ} (hn : 1 ≤ n) :
    4 ^ n.primeFactors.card ≤ 4 * n := by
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
  have hS₁ : 4 ^ S₁.card ≤ 4 * ∏ p ∈ S₁, p := by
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
  calc 4 ^ S.card
      = 4 ^ S₁.card * 4 ^ S₂.card := by
        rw [← Finset.card_filter_add_card_filter_not (s := S) (p := (· ≤ 3)), pow_add]
    _ ≤ (4 * ∏ p ∈ S₁, p) * ∏ p ∈ S₂, p := Nat.mul_le_mul hS₁ hS₂
    _ = 4 * ∏ p ∈ S, p := by
        rw [mul_assoc, Finset.prod_filter_mul_prod_filter_not S (· ≤ 3) (fun p ↦ p)]
    _ ≤ 4 * n := Nat.mul_le_mul_left 4 hS_le_n

private noncomputable def moebiusTwoOmegaDivSq (n : ℕ) : ℝ :=
  if n = 0 then 0
  else (ArithmeticFunction.moebius n : ℝ) * (2 : ℝ) ^ n.primeFactors.card / (n : ℝ) ^ 2

private lemma moebiusTwoOmegaDivSq_zero : moebiusTwoOmegaDivSq 0 = 0 := by
  simp [moebiusTwoOmegaDivSq]

private lemma moebiusTwoOmegaDivSq_one : moebiusTwoOmegaDivSq 1 = 1 := by
  simp [moebiusTwoOmegaDivSq]

private lemma moebiusTwoOmegaDivSq_mul_of_coprime {m n : ℕ} (hcop : m.Coprime n) :
    moebiusTwoOmegaDivSq (m * n) = moebiusTwoOmegaDivSq m * moebiusTwoOmegaDivSq n := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [moebiusTwoOmegaDivSq_zero]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [moebiusTwoOmegaDivSq_zero]
  have hpf : (m * n).primeFactors.card = m.primeFactors.card + n.primeFactors.card := by
    rw [Nat.primeFactors_mul hm0 hn0, Finset.card_union_of_disjoint hcop.disjoint_primeFactors]
  simp only [moebiusTwoOmegaDivSq, mul_ne_zero hm0 hn0, hm0, hn0, ↓reduceIte,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
    Int.cast_mul, hpf, pow_add, Nat.cast_mul, mul_pow]
  ring

private lemma summable_norm_moebiusTwoOmegaDivSq :
    Summable fun n : ℕ ↦ ‖moebiusTwoOmegaDivSq n‖ := by
  refine ((Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left
    2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [moebiusTwoOmegaDivSq_zero]
  · have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h4 : (4 : ℝ) ^ n.primeFactors.card ≤ 4 * (n : ℝ) := by
      exact_mod_cast four_pow_omega_le_four_mul hn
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
    have hnorm : ‖moebiusTwoOmegaDivSq n‖ ≤ (2 : ℝ) ^ n.primeFactors.card / (n : ℝ) ^ 2 := by
      simp only [moebiusTwoOmegaDivSq, hn.ne', ↓reduceIte, Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ _),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) hmu) (by positivity)
    have hpow : (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_real]; norm_num
    have hpos : (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_real _).ne'
    calc ‖moebiusTwoOmegaDivSq n‖ ≤ (2 : ℝ) ^ n.primeFactors.card / (n : ℝ) ^ 2 := hnorm
      _ ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right h2 (by positivity)
      _ = 2 * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) := by rw [hpow]; field_simp [hpos]

private lemma moebiusTwoOmegaDivSq_prime_pow_tsum (p : Nat.Primes) :
    (∑' e : ℕ, moebiusTwoOmegaDivSq ((p : ℕ) ^ e)) = 1 - 2 / (p : ℝ) ^ 2 := by
  have hzero : ∀ e : ℕ, e ∉ ({0, 1} : Finset ℕ) →
      moebiusTwoOmegaDivSq ((p : ℕ) ^ e) = 0 := fun e he ↦ by
    have he2 : 2 ≤ e := by simp only [Finset.mem_insert, Finset.mem_singleton] at he; omega
    have hnsq : ¬ Squarefree ((p : ℕ) ^ e) := fun hsq ↦
      p.prop.ne_one (Nat.isUnit_iff.mp (hsq (p : ℕ) (sq (p : ℕ) ▸ Nat.pow_dvd_pow _ he2)))
    simp [moebiusTwoOmegaDivSq, ArithmeticFunction.moebius, hnsq]
  rw [tsum_eq_sum hzero, Finset.sum_pair zero_ne_one, pow_zero, pow_one,
    moebiusTwoOmegaDivSq_one]
  simp only [moebiusTwoOmegaDivSq, p.prop.ne_zero, ↓reduceIte,
    ArithmeticFunction.moebius_apply_prime p.prop, p.prop.primeFactors,
    Finset.card_singleton, pow_one]
  ring

private lemma prod_primes_one_sub_two_div_sq_hasProd :
    HasProd (fun p : Nat.Primes ↦ 1 - 2 / (p : ℝ) ^ 2)
      (∑' n : ℕ, moebiusTwoOmegaDivSq n) :=
  (EulerProduct.eulerProduct_hasProd moebiusTwoOmegaDivSq_one
    moebiusTwoOmegaDivSq_mul_of_coprime summable_norm_moebiusTwoOmegaDivSq
    moebiusTwoOmegaDivSq_zero).congr_fun fun p ↦ (moebiusTwoOmegaDivSq_prime_pow_tsum p).symm

/-- Splitting off `p = 2` expresses `∏' p, (1 - 2 / p ^ 2)` in terms of the odd-prime Euler
product (`main.tex:472, 502`). -/
theorem prod_primes_one_sub_two_div_sq_eq :
    (∏' p : Nat.Primes, (1 - 2 / (p : ℝ) ^ 2)) =
      (1 / 2 : ℝ) * ∏' p : Nat.Primes, if 3 ≤ (p : ℕ) then 1 - 2 / (p : ℝ) ^ 2 else 1 := by
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hmul := prod_primes_one_sub_two_div_sq_hasProd.mul (hasProd_ite_eq p₂ (2 : ℝ))
  have hcongr : HasProd (fun p : Nat.Primes ↦ if 3 ≤ (p : ℕ) then 1 - 2 / (p : ℝ) ^ 2 else 1)
      ((∑' n : ℕ, moebiusTwoOmegaDivSq n) * 2) := by
    refine hmul.congr_fun fun p ↦ ?_
    by_cases hp : p = p₂
    · subst hp
      have hnot3 : ¬ 3 ≤ (p₂ : ℕ) := by decide
      simp only [↓reduceIte, hnot3]
      norm_num [p₂]
    · have hp_ge3 : 3 ≤ (p : ℕ) := by
        have hp2 := p.prop.two_le
        have hne2 : (p : ℕ) ≠ 2 := fun h ↦ hp (Subtype.ext h)
        omega
      simp [hp, hp_ge3]
  rw [prod_primes_one_sub_two_div_sq_hasProd.tprod_eq, hcongr.tprod_eq]
  ring

/-- The **Feller–Tornier constant** `C_{FT} = 1/2 + (1/2) * ∏_{p} (1 - 2 / p ^ 2)`
(, `main.tex:500-503`). -/
noncomputable def fellerTornierConstant : ℝ :=
  1 / 2 + (1 / 2 : ℝ) * ∏' p : Nat.Primes, (1 - 2 / (p : ℝ) ^ 2)

/-- Definitional unfolding of `fellerTornierConstant`. -/
theorem fellerTornierConstant_def :
    fellerTornierConstant =
      1 / 2 + (1 / 2 : ℝ) * ∏' p : Nat.Primes, (1 - 2 / (p : ℝ) ^ 2) := by
  rfl

/-- `fellerTornierConstant` expressed via the odd-prime Euler product `M(imph(n) / n)`. -/
theorem fellerTornierConstant_eq_meanValue :
    fellerTornierConstant =
      1 / 2 + (1 / 2 : ℝ) *
        ((1 / 2 : ℝ) * ∏' p : Nat.Primes, if 3 ≤ (p : ℕ) then 1 - 2 / (p : ℝ) ^ 2 else 1) := by
  rw [fellerTornierConstant_def, prod_primes_one_sub_two_div_sq_eq]

/-- Direct limit identity connecting `fellerTornierConstant` with the mean value `M(imph(n) / n)`
(`main.tex:500-503`). -/
theorem fellerTornierConstant_eq_one_add_half_meanValue :
    Tendsto
      (fun x : ℝ ↦ 1 / 2 + (1 / 2 : ℝ) * ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (imph n : ℝ) / (n : ℝ)) / x))
      atTop (𝓝 fellerTornierConstant) := by
  rw [fellerTornierConstant_eq_meanValue]
  exact tendsto_const_nhds.add (imphDiv_tendsto_meanValue.const_mul (1 / 2))

/-- Reformulation of  in terms of `fellerTornierConstant`. -/
theorem tendsto_sum_cleanTriangleCount_div_sq_fellerTornier :
    Tendsto
      (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (cleanTriangleCount n : ℝ)) / x ^ 2)
      atTop (𝓝 ((2 * fellerTornierConstant - 1) / 12)) := by
  have heq : (2 * fellerTornierConstant - 1) / 12 =
      (1 / 24 : ℝ) * ∏' p : Nat.Primes, if 3 ≤ (p : ℕ) then 1 - 2 / (p : ℝ) ^ 2 else 1 := by
    rw [fellerTornierConstant_eq_meanValue]
    ring
  rw [heq]
  exact tendsto_sum_cleanTriangleCount_div_sq

private noncomputable def invSqMonoidHom : ℕ →*₀ ℝ where
  toFun n := if n = 0 then 0 else (n : ℝ)⁻¹ ^ 2
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    by_cases hm : m = 0
    · simp [hm]
    · by_cases hn : n = 0
      · simp [hn]
      · simp [hm, hn, mul_ne_zero hm hn, mul_pow]
        ring

/-- Real-valued `ζ(2)` equals `π ^ 2 / 6`. -/
theorem riemannZeta_two_re_eq : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
  rw [riemannZeta_two]
  have hcast : ((Real.pi : ℂ) ^ 2 / 6 : ℂ) = (((Real.pi ^ 2 / 6 : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hcast, Complex.ofReal_re]

/-- `π ^ 2 / 6` product identity for `fellerTornierConstant` (`main.tex:505`). -/
theorem fellerTornierConstant_eq_pi_sq_prod :
    fellerTornierConstant =
      (1 / 2 : ℝ) *
        (1 + (6 / Real.pi ^ 2) * ∏' p : Nat.Primes, (1 - 1 / ((p : ℝ) ^ 2 - 1))) := by
  have hsum_norm : Summable fun n : ℕ ↦ ‖invSqMonoidHom n‖ := by
    refine hasSum_zeta_two.summable.congr fun n ↦ ?_
    by_cases hn : n = 0
    · simp [invSqMonoidHom, hn]
    · simp [invSqMonoidHom, hn, one_div, inv_pow]
  have htsum_zeta : (∑' n : ℕ, invSqMonoidHom n) = Real.pi ^ 2 / 6 := by
    rw [← hasSum_zeta_two.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : n = 0
    · simp [invSqMonoidHom, hn]
    · simp [invSqMonoidHom, hn, one_div, inv_pow]
  have hzeta_prod :
      HasProd (fun p : Nat.Primes ↦ (1 - 1 / (p : ℝ) ^ 2)⁻¹) (Real.pi ^ 2 / 6) := by
    have h := EulerProduct.eulerProduct_completely_multiplicative_hasProd hsum_norm
    rw [htsum_zeta] at h
    refine h.congr_fun fun p ↦ ?_
    simp [invSqMonoidHom, p.prop.ne_zero, one_div, inv_pow]
  have hmul := prod_primes_one_sub_two_div_sq_hasProd.mul hzeta_prod
  have hprod_rel :
      HasProd (fun p : Nat.Primes ↦ 1 - 1 / ((p : ℝ) ^ 2 - 1))
        ((∑' n : ℕ, moebiusTwoOmegaDivSq n) * (Real.pi ^ 2 / 6)) := by
    refine hmul.congr_fun fun p ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
    have hp_sq : (p : ℝ) ^ 2 ≠ 0 := by positivity
    have hp_sub1 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [hp_sq, hp_sub1]
    ring
  have hpi_ne : Real.pi ^ 2 / 6 ≠ 0 := by positivity [Real.pi_pos]
  have heq_tprod :
      (6 / Real.pi ^ 2) * ∏' p : Nat.Primes, (1 - 1 / ((p : ℝ) ^ 2 - 1)) =
        ∏' p : Nat.Primes, (1 - 2 / (p : ℝ) ^ 2) := by
    rw [hprod_rel.tprod_eq, prod_primes_one_sub_two_div_sq_hasProd.tprod_eq]
    field_simp [Real.pi_ne_zero]
  rw [fellerTornierConstant_def, heq_tprod]
  ring

/-- Exact `ζ(2)` Euler-product representation of `fellerTornierConstant` (`main.tex:505`):
`C_{FT} = (1/2) * (1 + (1 / ζ(2)) * ∏_p (1 - 1 / (p ^ 2 - 1)))`. -/
theorem fellerTornierConstant_eq_zeta_two_prod :
    fellerTornierConstant =
      (1 / 2 : ℝ) *
        (1 + (1 / (riemannZeta 2).re) * ∏' p : Nat.Primes, (1 - 1 / ((p : ℝ) ^ 2 - 1))) := by
  rw [riemannZeta_two_re_eq, show (1 : ℝ) / (Real.pi ^ 2 / 6) = 6 / Real.pi ^ 2 by ring]
  exact fellerTornierConstant_eq_pi_sq_prod

end FellerTornier

/-! ### Asymptotic Density Characterization of `C_{FT}` (`main.tex:504`) -/

section FellerTornierDensity

private noncomputable def fellerSignFn : ArithmeticFunction ℂ :=
  ⟨fun n ↦ if n = 0 then 0
    else (-1 : ℂ) ^ (n.primeFactors.filter fun p ↦ 2 ≤ n.factorization p).card, by simp⟩

private lemma fellerSignFn_apply {n : ℕ} (hn : n ≠ 0) :
    fellerSignFn n =
      (-1 : ℂ) ^ (n.primeFactors.filter fun p ↦ 2 ≤ n.factorization p).card := by
  simp [fellerSignFn, hn]

private lemma fellerSignFn_isMultiplicative : fellerSignFn.IsMultiplicative := by
  refine ⟨by simp [fellerSignFn], fun {m n} hcop ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm0; · simp [fellerSignFn]
  rcases eq_or_ne n 0 with rfl | hn0; · simp [fellerSignFn]
  have hdisj := hcop.disjoint_primeFactors
  have hfilt :
      ((m * n).primeFactors.filter fun p ↦ 2 ≤ (m * n).factorization p) =
        (m.primeFactors.filter fun p ↦ 2 ≤ m.factorization p) ∪
          (n.primeFactors.filter fun p ↦ 2 ≤ n.factorization p) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Nat.primeFactors_mul hm0 hn0,
      Nat.factorization_mul hm0 hn0, Finsupp.add_apply]
    constructor
    · rintro ⟨hp | hp, hpow⟩
      · left
        have hn_fac : n.factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd ↦ Finset.disjoint_left.mp hdisj hp
            (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hn0⟩)
        exact ⟨hp, by omega⟩
      · right
        have hm_fac : m.factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd ↦ Finset.disjoint_right.mp hdisj hp
            (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hm0⟩)
        exact ⟨hp, by omega⟩
    · rintro (⟨hp, hpow⟩ | ⟨hp, hpow⟩)
      · exact ⟨Or.inl hp, by omega⟩
      · exact ⟨Or.inr hp, by omega⟩
  have hdisj_filt :
      Disjoint (m.primeFactors.filter fun p ↦ 2 ≤ m.factorization p)
        (n.primeFactors.filter fun p ↦ 2 ≤ n.factorization p) :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj
  rw [fellerSignFn_apply (mul_ne_zero hm0 hn0), fellerSignFn_apply hm0, fellerSignFn_apply hn0,
    hfilt, Finset.card_union_of_disjoint hdisj_filt, pow_add]

private lemma fellerSignFn_prime {p : ℕ} (hp : p.Prime) : fellerSignFn p = 1 := by
  have hfilt : (p.primeFactors.filter fun q ↦ 2 ≤ p.factorization q) = ∅ := by
    rw [hp.primeFactors, Finset.filter_eq_empty_iff]
    intro q hq
    rw [Finset.mem_singleton] at hq
    subst hq
    simp [hp.factorization_self]
  rw [fellerSignFn_apply hp.ne_zero, hfilt, Finset.card_empty, pow_zero]

private lemma fellerSignFn_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    fellerSignFn (p ^ k) = -1 := by
  have hfilt : ((p ^ k).primeFactors.filter fun q ↦ 2 ≤ (p ^ k).factorization q) = {p} := by
    rw [Nat.primeFactors_prime_pow (by omega) hp]
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun h ↦ h.1, fun hq ↦ ?_⟩
    subst hq
    refine ⟨rfl, ?_⟩
    simpa [hp.factorization_pow] using hk
  rw [fellerSignFn_apply (pow_ne_zero k hp.ne_zero), hfilt, Finset.card_singleton, pow_one]

private lemma prod_primes_one_sub_two_div_sq_complex :
    ((∏' p : Nat.Primes, (1 - 2 / (p : ℝ) ^ 2) : ℝ) : ℂ) =
      ∏' p : Nat.Primes, (1 - 2 / (p : ℂ) ^ 2) := by
  have hmap := prod_primes_one_sub_two_div_sq_hasProd.map
    Complex.ofRealHom Complex.continuous_ofReal
  rw [← prod_primes_one_sub_two_div_sq_hasProd.tprod_eq] at hmap
  exact (hmap.congr_fun fun p ↦ by simp [Complex.ofReal_sub, Complex.ofReal_div]).tprod_eq.symm

/-- `fellerTornierConstant` equals the asymptotic natural density of positive integers having an
even number of prime factors appearing with exponent at least `2` (`main.tex:504`). -/
theorem tendsto_density_evenPrimePowGtOne_eq_fellerTornier :
    Tendsto
      (fun x : ℝ ↦
        (((Finset.Icc 1 ⌊x⌋₊).filter fun n ↦
          Even (n.primeFactors.filter fun p ↦ 2 ≤ n.factorization p).card).card : ℝ) / x)
      atTop (𝓝 fellerTornierConstant) := by
  have hp1 : Summable fun p : Nat.Primes ↦ ‖fellerSignFn p - 1‖ / (p : ℝ) :=
    summable_zero.congr fun p ↦ by simp [fellerSignFn_prime p.prop]
  have hzeta_prod :
      Summable fun pk : Nat.Primes × ℕ ↦ (1 : ℝ) / (pk.1 : ℝ) ^ (pk.2 + 2) := by
    rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
    have hterm : ∀ (r : ℝ) (k : ℕ), (1 : ℝ) / r ^ (k + 2) = (1 / r ^ 2) * (r⁻¹) ^ k :=
      fun r k ↦ by rw [pow_add, inv_pow, div_eq_mul_inv, mul_inv]; ring
    have hp_sq : Summable fun p : Nat.Primes ↦ (1 : ℝ) / (p : ℝ) ^ 2 :=
      (hasSum_zeta_two.summable.comp_injective Nat.Primes.coe_nat_injective).congr
        fun p ↦ by simp
    refine ⟨fun p ↦ ((summable_geometric_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt))).mul_left
        (1 / (p : ℝ) ^ 2)).congr fun k ↦ (hterm (p : ℝ) k).symm,
      (hp_sq.mul_left 2).of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity)
        fun p ↦ ?_⟩
    have hp1' : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
    rw [tsum_congr (hterm (p : ℝ)), tsum_mul_left,
      tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1')]
    have hle : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 2 := by
      have : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ zero_lt_two hp2
      rw [inv_le_comm₀ (by linarith) zero_lt_two]; linarith
    calc (1 / (p : ℝ) ^ 2) * (1 - (p : ℝ)⁻¹)⁻¹ ≤ (1 / (p : ℝ) ^ 2) * 2 :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 2 * (1 / (p : ℝ) ^ 2) := mul_comm _ _
  have hp2 : Summable fun pk : Nat.Primes × ℕ ↦
      ‖fellerSignFn (pk.1 ^ (pk.2 + 2))‖ / (pk.1 : ℝ) ^ (pk.2 + 2) :=
    hzeta_prod.congr fun ⟨p, k⟩ ↦ by
      rw [fellerSignFn_prime_pow p.prop (by omega), norm_neg, norm_one]
  have hw := wintner_mean_value_theorem fellerSignFn_isMultiplicative hp1 hp2
  have hprod_eq : (∏' p : Nat.Primes,
      (1 + (fellerSignFn p - 1) / (p : ℂ) +
        ∑' k : ℕ, (fellerSignFn (p ^ (k + 2)) - fellerSignFn (p ^ (k + 1))) /
          (p : ℂ) ^ (k + 2))) =
      ∏' p : Nat.Primes, (1 - 2 / (p : ℂ) ^ 2) := by
    refine tprod_congr fun p ↦ ?_
    have htail : ∀ k : ℕ,
        (fellerSignFn (p ^ (k + 2)) - fellerSignFn (p ^ (k + 1))) / (p : ℂ) ^ (k + 2) =
          if k = 0 then -(2 / (p : ℂ) ^ 2) else 0 := fun k ↦ by
      rcases k with _ | k
      · simp only [zero_add, pow_one, ↓reduceIte]
        rw [fellerSignFn_prime_pow p.prop le_rfl, fellerSignFn_prime p.prop]
        ring
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        rw [fellerSignFn_prime_pow p.prop (by omega), fellerSignFn_prime_pow p.prop (by omega),
          sub_self, zero_div]
    simp_rw [htail, tsum_ite_eq, fellerSignFn_prime p.prop, sub_self, zero_div, add_zero]
    ring
  rw [hprod_eq, ← prod_primes_one_sub_two_div_sq_complex] at hw
  have hcomb := (ArithmeticFunction.hasMeanValue_one.add hw).const_mul (1 / 2 : ℂ)
  let ind : ℕ → ℝ := fun n ↦
    if Even (n.primeFactors.filter fun p ↦ 2 ≤ n.factorization p).card then 1 else 0
  have hind_mean :
      ArithmeticFunction.HasMeanValue (fun n ↦ (ind n : ℂ)) (fellerTornierConstant : ℂ) := by
    have hcongr : ArithmeticFunction.HasMeanValue (fun n ↦ (ind n : ℂ))
        ((1 / 2 : ℂ) * (1 + ((∏' p : Nat.Primes, (1 - 2 / (p : ℝ) ^ 2) : ℝ) : ℂ))) := by
      refine hcomb.congr_of_pos (fun n hn ↦ ?_)
      have hn0 : n ≠ 0 := by omega
      dsimp only [ind]
      rw [fellerSignFn_apply hn0]
      rcases Nat.even_or_odd
          (n.primeFactors.filter fun p ↦ 2 ≤ n.factorization p).card with hev | hodd
      · rw [hev.neg_one_pow]
        simp only [hev, ↓reduceIte, Complex.ofReal_one]
        norm_num
      · rw [hodd.neg_one_pow]
        simp only [Nat.not_even_iff_odd.mpr hodd, ↓reduceIte, Complex.ofReal_zero]
        norm_num
    have hftC : (fellerTornierConstant : ℂ) =
        (1 / 2 : ℂ) * (1 + ((∏' p : Nat.Primes, (1 - 2 / (p : ℝ) ^ 2) : ℝ) : ℂ)) := by
      rw [fellerTornierConstant_def]
      push_cast
      ring
    rw [hftC]
    exact hcongr
  have hreal := ArithmeticFunction.hasMeanValue_ofReal_iff.mp hind_mean
  refine hreal.congr fun x ↦ ?_
  dsimp only [ind]
  rw [Finset.sum_boole]

end FellerTornierDensity

end Papers.arxiv_2012_11081
