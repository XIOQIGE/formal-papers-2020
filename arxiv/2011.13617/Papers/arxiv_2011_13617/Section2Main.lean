module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry I. Khomovsky, "On natural densities
   of sets of some type integers", arXiv:2011.13617, https://arxiv.org/abs/2011.13617. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_13617.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Section 2 Main Theorems: Theorems 3 and 4 of `arXiv:2011.13617`

This module formalizes the main theorems and proof steps of Section 2 from Dmitry I. Khomovsky,
*On natural densities of sets of some type integers* (`arXiv:2011.13617v1`, `main.tex:93-120,
134-148`):

- `Papers.arxiv_2011_13617.primeExponentEulerFactor`: the local Euler factor
  $1 - \frac{p-1}{p} \sum_{i=1}^\infty \frac{h(i, p)}{p^i}$ for Theorem 4 (`main.tex:138, 146`).
- `Papers.arxiv_2011_13617.tendsto_countZeroPrimeExponentSum_div`,
  `Papers.arxiv_2011_13617.theorem4_tendsto_count_eq_zero_div`,
  `Papers.arxiv_2011_13617.hasAsymptoticDensity_primeExponentSum_zero`: Theorem 4 (Eq. (15),
  `main.tex:135-148`).
- `Papers.arxiv_2011_13617.dirichletGenSeries_primeExponentSum_eq_riemannZeta_mul_tprod`,
  `Papers.arxiv_2011_13617.dirichletGenSeries_exponentIndicator_eq_riemannZeta_mul_tprod`:
  repaired Dirichlet-series Euler-product factorizations for Eq. (16) and Eq. (6)
  (`main.tex:109, 143`, replacing the unexponentiated factor $(1 - 1/p)$ by
  $(1 - 1/p^s)$; see `Counterexamples.lean` and `README.md` `## Formalization Notes`).
- `Papers.arxiv_2011_13617.tendsto_mean_zpow_exponentSum_exponentIndicator`: the mean-value
  Euler-product identity Eq. (7) (`main.tex:114`).
- `Papers.arxiv_2011_13617.primeExponentEulerFactor_intervalUnion`,
  `Papers.arxiv_2011_13617.one_sub_inv_mul_one_add_tsum_intervalUnion`: the telescoping Euler
  factor identity Eq. (8) (`main.tex:117`).
- `Papers.arxiv_2011_13617.tendsto_countExponentSet_intervalUnion_div`,
  `Papers.arxiv_2011_13617.hasAsymptoticDensity_intervalUnion`: Theorem 3 (Eq. (4),
  `main.tex:97-101`).
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2011_13617

/-- Decidable membership in `intervalUnion n a b`. -/
local instance instDecidableMemIntervalUnion (n : ℕ) (a b : ℕ → ℕ) (k : ℕ) :
    Decidable (k ∈ intervalUnion n a b) :=
  decidable_of_iff (∃ j ∈ Finset.Icc 1 n, a j ≤ k ∧ k ≤ b j) mem_intervalUnion_iff.symm

/-! ### Local Euler Factor for Theorem 4 -/

/-- The local Euler factor at a prime $p$ for Theorem 4 (`main.tex:138, 146`):
$$1 - \frac{p - 1}{p} \sum_{i=1}^\infty \frac{h(i, p)}{p^i}.$$ -/
noncomputable def primeExponentEulerFactor (h : ℕ → ℕ → ℕ) (p : ℕ) : ℝ :=
  1 - ((p : ℝ) - 1) / (p : ℝ) * ∑' i : ℕ, (h (i + 1) p : ℝ) / (p : ℝ) ^ (i + 1)

/-- Definitional expansion of `primeExponentEulerFactor`. -/
theorem primeExponentEulerFactor_def (h : ℕ → ℕ → ℕ) (p : ℕ) :
    primeExponentEulerFactor h p =
      1 - ((p : ℝ) - 1) / (p : ℝ) * ∑' i : ℕ, (h (i + 1) p : ℝ) / (p : ℝ) ^ (i + 1) := by
  rfl

/-- For a prime $p$, the geometric series $\sum_{i=1}^\infty 1 / p^i$ is summable. -/
theorem summable_one_div_prime_pow_succ {p : ℕ} (hp : p.Prime) :
    Summable fun i : ℕ ↦ 1 / (p : ℝ) ^ (i + 1) := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlt : 1 / (p : ℝ) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hgeom : Summable fun i : ℕ ↦ (1 / (p : ℝ)) ^ i :=
    summable_geometric_of_lt_one (by positivity) hlt
  have hshift : Summable fun i : ℕ ↦ (1 / (p : ℝ)) ^ (i + 1) :=
    (_root_.summable_nat_add_iff 1).mpr hgeom
  refine hshift.congr fun i ↦ ?_
  rw [one_div_pow]

/-- For a prime $p$, $\sum_{i=1}^\infty 1 / p^i = 1 / (p - 1)$. -/
theorem tsum_one_div_prime_pow_succ {p : ℕ} (hp : p.Prime) :
    ∑' i : ℕ, 1 / (p : ℝ) ^ (i + 1) = 1 / ((p : ℝ) - 1) := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hsub0 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hlt : 1 / (p : ℝ) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hconv : (fun i : ℕ ↦ 1 / (p : ℝ) ^ (i + 1)) =
      fun i : ℕ ↦ (1 / (p : ℝ)) * (1 / (p : ℝ)) ^ i := by
    ext i
    rw [← pow_succ', one_div_pow]
  rw [hconv, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hlt]
  field_simp [hp0, hsub0]

/-- For a prime $p$ and $h(i, p) \in \{0, 1\}$, the series $\sum_{i=1}^\infty h(i, p) / p^i$ is
summable. -/
theorem summable_primeExponent_series {h : ℕ → ℕ → ℕ} {p : ℕ} (hp : p.Prime)
    (hh : ∀ i : ℕ, 1 ≤ i → h i p = 0 ∨ h i p = 1) :
    Summable fun i : ℕ ↦ (h (i + 1) p : ℝ) / (p : ℝ) ^ (i + 1) := by
  refine Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_)
    (summable_one_div_prime_pow_succ hp)
  have hle : (h (i + 1) p : ℝ) ≤ 1 := by
    rcases hh (i + 1) (by omega) with h0 | h0
    · simp [h0]
    · simp [h0]
  exact div_le_div_of_nonneg_right hle (by positivity)

/-- For $a \in \{0, 1\}$, $\lim_{z \to 0} z^a = 1 - a$ on `𝓝 0` (`main.tex:145`). -/
theorem tendsto_zpow_primeExponent_nhds_zero {a : ℕ} (ha : a = 0 ∨ a = 1) :
    Tendsto (fun z : ℂ ↦ z ^ a) (𝓝 0) (𝓝 (1 - (a : ℂ))) := by
  rcases ha with rfl | rfl
  · simp only [pow_zero, Nat.cast_zero, sub_zero]
    exact tendsto_const_nhds
  · simp only [pow_one, Nat.cast_one, sub_self]
    exact tendsto_id

/-- For $h(i, p) \in \{0, 1\}$, $\lim_{z \to 0, z \ne 0} z^{h(i, p)} = 1 - h(i, p)$
(`main.tex:145`). -/
theorem tendsto_zpow_primeExponent_nhdsWithin_zero {a : ℕ} (ha : a = 0 ∨ a = 1) :
    Tendsto (fun z : ℂ ↦ z ^ a) (𝓝[≠] 0) (𝓝 (1 - (a : ℂ))) :=
  (tendsto_zpow_primeExponent_nhds_zero ha).mono_left nhdsWithin_le_nhds

/-- Algebraic identity equating the two forms of the local Euler factor in Theorem 4
(`main.tex:143-146`). -/
theorem primeExponentEulerFactor_eq_one_sub_inv_mul {h : ℕ → ℕ → ℕ} {p : ℕ} (hp : p.Prime)
    (hh : ∀ i : ℕ, 1 ≤ i → h i p = 0 ∨ h i p = 1) :
    primeExponentEulerFactor h p =
      (1 - 1 / (p : ℝ)) *
        (1 + ∑' i : ℕ, (1 - (h (i + 1) p : ℝ)) / (p : ℝ) ^ (i + 1)) := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hsub0 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h1 := summable_one_div_prime_pow_succ hp
  have h2 := summable_primeExponent_series hp hh
  have hdiff : (fun i : ℕ ↦ (1 - (h (i + 1) p : ℝ)) / (p : ℝ) ^ (i + 1)) =
      fun i : ℕ ↦ 1 / (p : ℝ) ^ (i + 1) - (h (i + 1) p : ℝ) / (p : ℝ) ^ (i + 1) := by
    ext i
    ring
  rw [primeExponentEulerFactor_def, hdiff, h1.tsum_sub h2, tsum_one_div_prime_pow_succ hp]
  field_simp [hp0, hsub0]
  ring

/-- Lower bound $1 - 1/p \le \text{primeExponentEulerFactor } h\ p$ for prime $p$ and
$h(i, p) \in \{0, 1\}$. -/
theorem one_sub_inv_le_primeExponentEulerFactor {h : ℕ → ℕ → ℕ} {p : ℕ} (hp : p.Prime)
    (hh : ∀ i : ℕ, 1 ≤ i → h i p = 0 ∨ h i p = 1) :
    1 - 1 / (p : ℝ) ≤ primeExponentEulerFactor h p := by
  rw [primeExponentEulerFactor_eq_one_sub_inv_mul hp hh]
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hnonneg1 : 0 ≤ 1 - 1 / (p : ℝ) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  have hnonneg2 : 0 ≤ ∑' i : ℕ, (1 - (h (i + 1) p : ℝ)) / (p : ℝ) ^ (i + 1) := by
    refine tsum_nonneg fun i ↦ div_nonneg ?_ (by positivity)
    rcases hh (i + 1) (by omega) with h0 | h0
    · simp [h0]
    · simp [h0]
  nlinarith

/-- Upper bound $\text{primeExponentEulerFactor } h\ p \le 1$ for prime $p$. -/
theorem primeExponentEulerFactor_le_one (h : ℕ → ℕ → ℕ) {p : ℕ} (hp : p.Prime) :
    primeExponentEulerFactor h p ≤ 1 := by
  rw [primeExponentEulerFactor_def]
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hnonneg1 : 0 ≤ ((p : ℝ) - 1) / (p : ℝ) := by positivity
  have hnonneg2 : 0 ≤ ∑' i : ℕ, (h (i + 1) p : ℝ) / (p : ℝ) ^ (i + 1) :=
    tsum_nonneg fun _ ↦ by positivity
  linarith [mul_nonneg hnonneg1 hnonneg2]

/-! ### Multiplicative Indicator and Wintner Euler Factor Identity -/

/-- The multiplicative indicator arithmetic function of `{n ≥ 1 | primeExponentSum h n = 0}`. -/
noncomputable def zeroPrimeExponentIndicator (h : ℕ → ℕ → ℕ) : ArithmeticFunction ℂ :=
  ⟨fun n ↦ if n = 0 then 0 else if primeExponentSum h n = 0 then 1 else 0, by simp⟩

/-- Definitional expansion of `zeroPrimeExponentIndicator`. -/
theorem zeroPrimeExponentIndicator_def (h : ℕ → ℕ → ℕ) :
    zeroPrimeExponentIndicator h =
      ⟨fun n ↦ if n = 0 then 0 else if primeExponentSum h n = 0 then 1 else 0, by simp⟩ := by
  rfl

@[simp]
theorem zeroPrimeExponentIndicator_apply {h : ℕ → ℕ → ℕ} {n : ℕ} (hn : n ≠ 0) :
    zeroPrimeExponentIndicator h n = if primeExponentSum h n = 0 then 1 else 0 := by
  simp [zeroPrimeExponentIndicator, hn]

/-- `zeroPrimeExponentIndicator h` is a multiplicative arithmetic function. -/
theorem isMultiplicative_zeroPrimeExponentIndicator (h : ℕ → ℕ → ℕ) :
    (zeroPrimeExponentIndicator h).IsMultiplicative := by
  refine ⟨by simp [zeroPrimeExponentIndicator], fun {m n} hcop ↦ ?_⟩
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  rw [zeroPrimeExponentIndicator_apply hmn, zeroPrimeExponentIndicator_apply hm,
    zeroPrimeExponentIndicator_apply hn, primeExponentSum_mul_of_coprime h hm hn hcop]
  by_cases hm0 : primeExponentSum h m = 0
  · by_cases hn0 : primeExponentSum h n = 0
    · simp [hm0, hn0]
    · simp [hm0, hn0]
  · simp [hm0]

/-- Algebraic rearrangement converting a Wintner Euler factor into the $(1 - 1/p)$ factored form. -/
theorem wintner_eulerFactor_eq_one_sub_inv_mul {a : ℕ → ℂ} {p : ℕ}
    (ha : Summable fun i : ℕ ↦ a i / (p : ℂ) ^ (i + 1)) :
    1 + (a 0 - 1) / (p : ℂ) + ∑' k : ℕ, (a (k + 1) - a k) / (p : ℂ) ^ (k + 2) =
      (1 - 1 / (p : ℂ)) * (1 + ∑' i : ℕ, a i / (p : ℂ) ^ (i + 1)) := by
  have ha_shift : Summable fun k : ℕ ↦ a (k + 1) / (p : ℂ) ^ (k + 2) :=
    (_root_.summable_nat_add_iff 1).mpr ha
  have ha_div : Summable fun k : ℕ ↦ a k / (p : ℂ) ^ (k + 2) := by
    refine (ha.mul_left (1 / (p : ℂ))).congr fun k ↦ by ring
  have htsum_div : ∑' k : ℕ, a k / (p : ℂ) ^ (k + 2) =
      (1 / (p : ℂ)) * ∑' i : ℕ, a i / (p : ℂ) ^ (i + 1) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun k ↦ by ring
  have htsum_shift : ∑' k : ℕ, a (k + 1) / (p : ℂ) ^ (k + 2) =
      (∑' i : ℕ, a i / (p : ℂ) ^ (i + 1)) - a 0 / (p : ℂ) := by
    have h0 := ha.tsum_eq_zero_add
    simp only [zero_add, pow_one] at h0
    linear_combination -h0
  have hsub : (fun k : ℕ ↦ (a (k + 1) - a k) / (p : ℂ) ^ (k + 2)) =
      fun k : ℕ ↦ a (k + 1) / (p : ℂ) ^ (k + 2) - a k / (p : ℂ) ^ (k + 2) := by
    ext k
    ring
  rw [hsub, ha_shift.tsum_sub ha_div, htsum_shift, htsum_div]
  ring

/-- The local Euler factor of Theorem 4 equals the Wintner Euler factor of
`zeroPrimeExponentIndicator h` at a prime $p$. -/
theorem primeExponentEulerFactor_eq_wintner_factor {h : ℕ → ℕ → ℕ} {p : ℕ} (hp : p.Prime)
    (hh : ∀ i : ℕ, 1 ≤ i → h i p = 0 ∨ h i p = 1) :
    (primeExponentEulerFactor h p : ℂ) =
      1 + (zeroPrimeExponentIndicator h p - 1) / (p : ℂ) +
        ∑' k : ℕ,
          (zeroPrimeExponentIndicator h (p ^ (k + 2)) -
            zeroPrimeExponentIndicator h (p ^ (k + 1))) / (p : ℂ) ^ (k + 2) := by
  have hval : ∀ i : ℕ, 1 ≤ i →
      zeroPrimeExponentIndicator h (p ^ i) = 1 - (h i p : ℂ) := by
    intro i hi
    have hpi : p ^ i ≠ 0 := pow_ne_zero i hp.ne_zero
    rw [zeroPrimeExponentIndicator_apply hpi, primeExponentSum_prime_pow h hp hi]
    rcases hh i hi with h0 | h0
    · simp [h0]
    · simp [h0]
  have hp1 : zeroPrimeExponentIndicator h p = 1 - (h 1 p : ℂ) := by
    simpa using hval 1 le_rfl
  have hsum_real : Summable fun i : ℕ ↦ (1 - (h (i + 1) p : ℝ)) / (p : ℝ) ^ (i + 1) := by
    refine ((summable_one_div_prime_pow_succ hp).sub
      (summable_primeExponent_series hp hh)).congr fun i ↦ ?_
    ring
  have hsum_complex : Summable fun i : ℕ ↦ (1 - (h (i + 1) p : ℂ)) / (p : ℂ) ^ (i + 1) := by
    simpa using Complex.hasSum_ofReal.mpr hsum_real.hasSum |>.summable
  have hw := wintner_eulerFactor_eq_one_sub_inv_mul (a := fun i ↦ 1 - (h (i + 1) p : ℂ))
    hsum_complex
  rw [hp1]
  have hcongr : (∑' k : ℕ,
      (zeroPrimeExponentIndicator h (p ^ (k + 2)) -
        zeroPrimeExponentIndicator h (p ^ (k + 1))) / (p : ℂ) ^ (k + 2)) =
      ∑' k : ℕ, ((1 - (h (k + 2) p : ℂ)) - (1 - (h (k + 1) p : ℂ))) / (p : ℂ) ^ (k + 2) := by
    refine tsum_congr fun k ↦ ?_
    rw [hval (k + 2) (by omega), hval (k + 1) (by omega)]
  rw [hcongr, hw, primeExponentEulerFactor_eq_one_sub_inv_mul hp hh]
  push_cast
  congr 2

/-! ### Proof of Theorem 4 (Eq. (15), `main.tex:135-148`) -/

private lemma summable_zeroPrimeExponentIndicator_prime_pow_ge_two (h : ℕ → ℕ → ℕ) :
    Summable fun pk : Nat.Primes × ℕ ↦
      ‖zeroPrimeExponentIndicator h (pk.1 ^ (pk.2 + 2))‖ / (pk.1 : ℝ) ^ (pk.2 + 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun pk ↦ ?_)
    ArithmeticFunction.summable_pow_I_prime_pow_ge_two
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hpos : (0 : ℝ) < ((pk.1 ^ (pk.2 + 2) : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (pow_ne_zero (pk.2 + 2) pk.1.prop.ne_zero)
  have hnorm1 : ‖((pk.1 ^ (pk.2 + 2) : ℕ) : ℂ) ^ Complex.I‖ = 1 := by
    have hcast : ((pk.1 ^ (pk.2 + 2) : ℕ) : ℂ) = (((pk.1 ^ (pk.2 + 2) : ℕ) : ℝ) : ℂ) := by
      norm_cast
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.I_re, Real.rpow_zero]
  rw [hnorm1]
  by_cases h0 : (pk.1 : ℕ) ^ (pk.2 + 2) = 0
  · simp [zeroPrimeExponentIndicator, h0]
  · rw [zeroPrimeExponentIndicator_apply h0]
    by_cases hz0 : primeExponentSum h ((pk.1 : ℕ) ^ (pk.2 + 2)) = 0
    · simp [hz0]
    · simp [hz0]

private lemma tendsto_countZeroPrimeExponentSum_div_of_summable {h : ℕ → ℕ → ℕ}
    (hh : ∀ i : ℕ, 1 ≤ i → ∀ p : ℕ, p.Prime → h i p = 0 ∨ h i p = 1)
    (hp1 : Summable fun p : Nat.Primes ↦
      ‖zeroPrimeExponentIndicator h p - 1‖ / (p : ℝ)) :
    ∃ d : ℝ,
      HasProd (fun p : Nat.Primes ↦ primeExponentEulerFactor h p) d ∧
      Tendsto (fun x : ℝ ↦ (countZeroPrimeExponentSum h x : ℝ) / x) atTop (𝓝 d) := by
  have hf := isMultiplicative_zeroPrimeExponentIndicator h
  have hp2 := summable_zeroPrimeExponentIndicator_prime_pow_ge_two h
  obtain ⟨M, hmean, hprod⟩ := hf.hasMeanValue_eulerProduct_hasProd hp1 hp2
  have hprod_c : HasProd (fun p : Nat.Primes ↦ (primeExponentEulerFactor h p : ℂ)) M := by
    refine hprod.congr_fun fun p ↦ ?_
    exact primeExponentEulerFactor_eq_wintner_factor p.prop (fun i hi ↦ hh i hi p p.prop)
  have hprod_re : HasProd (fun p : Nat.Primes ↦ primeExponentEulerFactor h p) M.re := by
    have hre := (Complex.continuous_re.tendsto M).comp hprod_c
    refine hre.congr fun s ↦ ?_
    dsimp only [Function.comp_def]
    rw [← Complex.ofReal_prod, Complex.ofReal_re]
  have hprod_ofReal :
      HasProd (fun p : Nat.Primes ↦ (primeExponentEulerFactor h p : ℂ)) (M.re : ℂ) := by
    have hof := (Complex.continuous_ofReal.tendsto M.re).comp hprod_re
    refine hof.congr fun s ↦ ?_
    dsimp only [Function.comp_def]
    rw [Complex.ofReal_prod]
  have hM : M = (M.re : ℂ) := hprod_c.unique hprod_ofReal
  refine ⟨M.re, hprod_re, ?_⟩
  simp only [countZeroPrimeExponentSum_def]
  rw [tendsto_card_filter_Icc_div_iff_hasMeanValue]
  rw [hM] at hmean
  refine hmean.congr_of_pos fun n hn ↦ ?_
  have hn0 : n ≠ 0 := by omega
  rw [zeroPrimeExponentIndicator_apply hn0]

/-- If $0 \le u_p \le 1$ and $\sum_p u_p$ diverges, then $\prod_p (1 - u_p)$ converges to $0$. -/
theorem hasProd_one_sub_zero_of_not_summable {α : Type*} {u : α → ℝ}
    (hu0 : ∀ p, 0 ≤ u p) (hu1 : ∀ p, u p ≤ 1) (hnotsum : ¬ Summable u) :
    HasProd (fun p ↦ 1 - u p) 0 := by
  have hsum_atTop : Tendsto (fun s : Finset α ↦ ∑ p ∈ s, u p) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    have hex : ∃ s₀ : Finset α, b ≤ ∑ p ∈ s₀, u p := by
      by_contra! hlt
      exact hnotsum (summable_of_sum_le hu0 fun s ↦ le_of_lt (hlt s))
    rcases hex with ⟨s₀, hs₀⟩
    exact ⟨s₀, fun s hs ↦ hs₀.trans (Finset.sum_le_sum_of_subset_of_nonneg hs fun p _ _ ↦ hu0 p)⟩
  have hexp_zero : Tendsto (fun s : Finset α ↦ Real.exp (- ∑ p ∈ s, u p)) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp hsum_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_zero
    (fun s ↦ Finset.prod_nonneg fun p _ ↦ sub_nonneg.mpr (hu1 p)) (fun s ↦ ?_)
  calc
    ∏ p ∈ s, (1 - u p) ≤ ∏ p ∈ s, Real.exp (- u p) := by
      gcongr with p _
      · exact fun i _ ↦ sub_nonneg.mpr (hu1 i)
      · linarith [Real.add_one_le_exp (- u p)]
    _ = Real.exp (- ∑ p ∈ s, u p) := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib]

private noncomputable def truncPrimeExponent (h : ℕ → ℕ → ℕ) (s : Finset Nat.Primes)
    (i p : ℕ) : ℕ := by
  classical exact if ∃ q ∈ s, (q : ℕ) = p then h i p else 0

private lemma truncPrimeExponent_mem_zero_one {h : ℕ → ℕ → ℕ}
    (hh : ∀ i : ℕ, 1 ≤ i → ∀ p : ℕ, p.Prime → h i p = 0 ∨ h i p = 1)
    (s : Finset Nat.Primes) {i : ℕ} (hi : 1 ≤ i) {p : ℕ} (hp : p.Prime) :
    truncPrimeExponent h s i p = 0 ∨ truncPrimeExponent h s i p = 1 := by
  classical
  simp only [truncPrimeExponent]
  split_ifs
  · exact hh i hi p hp
  · left
    rfl

private lemma truncPrimeExponent_of_mem (h : ℕ → ℕ → ℕ) {s : Finset Nat.Primes}
    {p : Nat.Primes} (hp : p ∈ s) (i : ℕ) :
    truncPrimeExponent h s i p = h i p := by
  classical
  have hex : ∃ q ∈ s, (q : ℕ) = (p : ℕ) := ⟨p, hp, rfl⟩
  simp [truncPrimeExponent, hex]

private lemma truncPrimeExponent_of_notMem (h : ℕ → ℕ → ℕ) {s : Finset Nat.Primes}
    {p : Nat.Primes} (hp : p ∉ s) (i : ℕ) :
    truncPrimeExponent h s i p = 0 := by
  classical
  have hnot : ¬ ∃ q ∈ s, (q : ℕ) = (p : ℕ) := by
    rintro ⟨q, hqs, hqp⟩
    exact hp (Subtype.ext hqp ▸ hqs)
  simp [truncPrimeExponent, hnot]

private lemma primeExponentEulerFactor_trunc_of_mem (h : ℕ → ℕ → ℕ) {s : Finset Nat.Primes}
    {p : Nat.Primes} (hp : p ∈ s) :
    primeExponentEulerFactor (truncPrimeExponent h s) p = primeExponentEulerFactor h p := by
  simp only [primeExponentEulerFactor_def, truncPrimeExponent_of_mem h hp]

private lemma primeExponentEulerFactor_trunc_of_notMem (h : ℕ → ℕ → ℕ) {s : Finset Nat.Primes}
    {p : Nat.Primes} (hp : p ∉ s) :
    primeExponentEulerFactor (truncPrimeExponent h s) p = 1 := by
  simp [primeExponentEulerFactor_def, truncPrimeExponent_of_notMem h hp]

private lemma countZeroPrimeExponentSum_le_trunc (h : ℕ → ℕ → ℕ) (s : Finset Nat.Primes) (x : ℝ) :
    countZeroPrimeExponentSum h x ≤ countZeroPrimeExponentSum (truncPrimeExponent h s) x := by
  rw [countZeroPrimeExponentSum_def, countZeroPrimeExponentSum_def]
  refine Finset.card_le_card fun n hn ↦ ?_
  simp only [Finset.mem_filter] at hn ⊢
  refine ⟨hn.1, ?_⟩
  have hn2 := hn.2
  rw [primeExponentSum_eq_zero_iff] at hn2 ⊢
  intro p hp
  classical
  simp only [truncPrimeExponent]
  split_ifs
  · exact hn2 p hp
  · rfl

/-- **Theorem 4 (`HasProd` form, `main.tex:135-147`, Eqs. (15), (17))**:
For any $h : \mathbb{N} \to \mathbb{N} \to \mathbb{N}$ taking values in $\{0, 1\}$ on positive
exponents and primes, the Euler product $\prod_p \text{primeExponentEulerFactor } h\ p$ converges
unconditionally (`HasProd`) to a real density $d_0$, and $\lim_{x \to \infty} Q(x; h) / x = d_0$. -/
theorem exists_hasProd_and_tendsto_countZeroPrimeExponentSum_div {h : ℕ → ℕ → ℕ}
    (hh : ∀ i : ℕ, 1 ≤ i → ∀ p : ℕ, p.Prime → h i p = 0 ∨ h i p = 1) :
    ∃ d : ℝ,
      HasProd (fun p : Nat.Primes ↦ primeExponentEulerFactor h p) d ∧
      Tendsto (fun x : ℝ ↦ (countZeroPrimeExponentSum h x : ℝ) / x) atTop (𝓝 d) := by
  by_cases hp1 : Summable fun p : Nat.Primes ↦
      ‖zeroPrimeExponentIndicator h p - 1‖ / (p : ℝ)
  · exact tendsto_countZeroPrimeExponentSum_div_of_summable hh hp1
  · have hu0 : ∀ p : Nat.Primes, 0 ≤ 1 - primeExponentEulerFactor h p :=
      fun p ↦ sub_nonneg.mpr (primeExponentEulerFactor_le_one h p.prop)
    have hu1 : ∀ p : Nat.Primes, 1 - primeExponentEulerFactor h p ≤ 1 := by
      intro p
      have hle := one_sub_inv_le_primeExponentEulerFactor p.prop (fun i hi ↦ hh i hi p p.prop)
      have hp_gt : 1 < (p : ℝ) := by exact_mod_cast p.prop.one_lt
      have hpos : 0 ≤ 1 - 1 / (p : ℝ) := by
        rw [sub_nonneg, div_le_iff₀ (by positivity)]
        linarith
      linarith
    have hnotsum : ¬ Summable fun p : Nat.Primes ↦ 1 - primeExponentEulerFactor h p := by
      intro hsum_u
      apply hp1
      have hhalf : Summable fun p : Nat.Primes ↦
          (1 / 2 : ℝ) * (‖zeroPrimeExponentIndicator h p - 1‖ / (p : ℝ)) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) hsum_u
        have hnorm : ‖zeroPrimeExponentIndicator h p - 1‖ = (h 1 p : ℝ) := by
          rw [zeroPrimeExponentIndicator_apply p.prop.ne_zero, primeExponentSum_prime h p.prop]
          rcases hh 1 le_rfl p p.prop with h0 | h0
          · simp [h0]
          · simp [h0]
        rw [hnorm, primeExponentEulerFactor_def, sub_sub_cancel]
        have htsum_ge : (h 1 p : ℝ) / (p : ℝ) ≤
            ∑' i : ℕ, (h (i + 1) p : ℝ) / (p : ℝ) ^ (i + 1) := by
          simpa using (summable_primeExponent_series p.prop
            (fun i hi ↦ hh i hi p p.prop)).le_tsum 0 (fun j _ ↦ by positivity)
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
        have hcoef : (1 / 2 : ℝ) ≤ ((p : ℝ) - 1) / (p : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        calc
          (1 / 2 : ℝ) * ((h 1 p : ℝ) / (p : ℝ)) ≤
              (((p : ℝ) - 1) / (p : ℝ)) * ((h 1 p : ℝ) / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
          _ ≤ (((p : ℝ) - 1) / (p : ℝ)) *
              ∑' i : ℕ, (h (i + 1) p : ℝ) / (p : ℝ) ^ (i + 1) :=
            mul_le_mul_of_nonneg_left htsum_ge (by positivity)
      simpa using hhalf.mul_left 2
    have hprod0 : HasProd (fun p : Nat.Primes ↦ primeExponentEulerFactor h p) 0 := by
      simpa using hasProd_one_sub_zero_of_not_summable hu0 hu1 hnotsum
    refine ⟨0, hprod0, ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨s, hs⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hprod0 (ε / 2) (half_pos hε))
    have hs_lt : ∏ p ∈ s, primeExponentEulerFactor h p < ε / 2 := by
      have hdist := hs s le_rfl
      rw [Real.dist_eq, sub_zero] at hdist
      exact (le_abs_self _).trans_lt hdist
    have hhp1_s : Summable fun p : Nat.Primes ↦
        ‖zeroPrimeExponentIndicator (truncPrimeExponent h s) p - 1‖ / (p : ℝ) := by
      refine summable_of_ne_finset_zero (s := s) fun p hp ↦ ?_
      rw [zeroPrimeExponentIndicator_apply p.prop.ne_zero,
        primeExponentSum_prime _ p.prop, truncPrimeExponent_of_notMem h hp]
      simp
    obtain ⟨d_s, hprod_s, hlim_s⟩ := tendsto_countZeroPrimeExponentSum_div_of_summable
      (fun i hi p hp ↦ truncPrimeExponent_mem_zero_one hh s hi hp) hhp1_s
    have hd_s : d_s = ∏ p ∈ s, primeExponentEulerFactor h p := by
      rw [← hprod_s.tprod_eq, tprod_eq_prod (s := s)]
      · refine Finset.prod_congr rfl fun p hp ↦ ?_
        exact primeExponentEulerFactor_trunc_of_mem h hp
      · intro p hp
        exact primeExponentEulerFactor_trunc_of_notMem h hp
    rw [hd_s] at hlim_s
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      Metric.tendsto_nhds.mp hlim_s (ε / 2) (half_pos hε)] with x hx1 hx_s
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    rw [Real.dist_eq] at hx_s
    have hle_trunc : (countZeroPrimeExponentSum h x : ℝ) / x ≤
        (countZeroPrimeExponentSum (truncPrimeExponent h s) x : ℝ) / x := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast countZeroPrimeExponentSum_le_trunc h s x
    have hlt_s : (countZeroPrimeExponentSum (truncPrimeExponent h s) x : ℝ) / x < ε := by
      linarith [(le_abs_self _).trans_lt hx_s]
    exact hle_trunc.trans_lt hlt_s

/-- **Theorem 4** (`main.tex:135-139`, Eq. (15)): For any $h : \mathbb{N} \to
\mathbb{N} \to \mathbb{N}$ taking values in $\{0, 1\}$ on positive exponents and primes, the
asymptotic density of $\{n \ge 1 \mid \text{primeExponentSum } h\ n = 0\}$ is given by the Euler
product
$$\lim_{x \to \infty} \frac{Q(x; h)}{x} =
  \prod_p \left(1 - \frac{p - 1}{p} \sum_{i=1}^\infty \frac{h(i, p)}{p^i}\right).$$ -/
theorem tendsto_countZeroPrimeExponentSum_div {h : ℕ → ℕ → ℕ}
    (hh : ∀ i : ℕ, 1 ≤ i → ∀ p : ℕ, p.Prime → h i p = 0 ∨ h i p = 1) :
    Tendsto (fun x : ℝ ↦ (countZeroPrimeExponentSum h x : ℝ) / x) atTop
      (𝓝 (∏' p : Nat.Primes,
        (1 - ((p : ℝ) - 1) / (p : ℝ) *
          ∑' i : ℕ, (h (i + 1) p : ℝ) / (p : ℝ) ^ (i + 1)))) := by
  change Tendsto (fun x : ℝ ↦ (countZeroPrimeExponentSum h x : ℝ) / x) atTop
    (𝓝 (∏' p : Nat.Primes, primeExponentEulerFactor h p))
  obtain ⟨d, hprod, hlim⟩ := exists_hasProd_and_tendsto_countZeroPrimeExponentSum_div hh
  rwa [hprod.tprod_eq]

/-- **Theorem 4 (general-$g$ formulation, `main.tex:135-139`)**: If $g : \mathbb{N} \to \mathbb{N}$
satisfies $g(1) = 0$ and $g(u) = \sum_{p \mid u} h(v_p(u), p)$ for $u > 1$, where
$h : \mathbb{Z}_+ \times \mathbb{P} \to \{0, 1\}$, then the counting function of
$\{1 \le n \le x \mid g(n) = 0\}$ satisfies Eq. (15). -/
theorem theorem4_tendsto_count_eq_zero_div {g : ℕ → ℕ} {h : ℕ → ℕ → ℕ}
    (hg1 : g 1 = 0) (hg : ∀ u : ℕ, 1 < u → g u = primeExponentSum h u)
    (hh : ∀ i : ℕ, 1 ≤ i → ∀ p : ℕ, p.Prime → h i p = 0 ∨ h i p = 1) :
    Tendsto
      (fun x : ℝ ↦ (((Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ g n = 0).card : ℝ) / x) atTop
      (𝓝 (∏' p : Nat.Primes,
        (1 - ((p : ℝ) - 1) / (p : ℝ) *
          ∑' i : ℕ, (h (i + 1) p : ℝ) / (p : ℝ) ^ (i + 1)))) := by
  refine (tendsto_countZeroPrimeExponentSum_div hh).congr fun x ↦ ?_
  rw [countZeroPrimeExponentSum_def]
  congr 1
  congr 1
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, and_congr_right_iff]
  rintro ⟨h1, _⟩
  rcases eq_or_lt_of_le h1 with rfl | hgt
  · simp [hg1]
  · rw [hg n hgt]

/-- Asymptotic natural density formulation of Theorem 4 (Eq. (15), `main.tex:135-139`). -/
theorem hasAsymptoticDensity_primeExponentSum_zero {h : ℕ → ℕ → ℕ}
    (hh : ∀ i : ℕ, 1 ≤ i → ∀ p : ℕ, p.Prime → h i p = 0 ∨ h i p = 1) :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | 1 ≤ n ∧ primeExponentSum h n = 0}
      (∏' p : Nat.Primes,
        (1 - ((p : ℝ) - 1) / (p : ℝ) *
          ∑' i : ℕ, (h (i + 1) p : ℝ) / (p : ℝ) ^ (i + 1))) := by
  refine hasAsymptoticDensity_of_tendsto_card_Icc_div (fun n ↦ primeExponentSum h n = 0) ?_
  simpa only [countZeroPrimeExponentSum_def] using tendsto_countZeroPrimeExponentSum_div hh

/-! ### Dirichlet Series Factorizations Eq. (16) and Eq. (6) -/

private lemma natCast_prime_pow_cpow (p i : ℕ) (s : ℂ) :
    (((p ^ i : ℕ) : ℂ) ^ s) = ((p : ℂ) ^ s) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hmul : (((p ^ i * p : ℕ) : ℂ) ^ s) = (((p ^ i : ℕ) : ℂ) ^ s) * (p : ℂ) ^ s := by
      push_cast
      exact_mod_cast Complex.mul_cpow_ofReal_nonneg
        (Nat.cast_nonneg (p ^ i)) (Nat.cast_nonneg p) s
    rw [pow_succ, hmul, ih, pow_succ]

private lemma dirichletGenTerm_congr_of_primeExponentSum {g : ℕ → ℕ} {h : ℕ → ℕ → ℕ}
    (hg1 : g 1 = 0) (hg : ∀ u : ℕ, 1 < u → g u = primeExponentSum h u) (s z : ℂ) :
    dirichletGenTerm g s z = dirichletGenTerm (primeExponentSum h) s z := by
  ext n
  by_cases hn0 : n = 0
  · simp [hn0]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  rw [dirichletGenTerm_apply hn0, dirichletGenTerm_apply hn0]
  rcases eq_or_lt_of_le hn1 with rfl | hgt
  · simp [hg1]
  · rw [hg n hgt]

private lemma isMultiplicative_dirichletGenTerm_of_primeExponentSum {g : ℕ → ℕ} {h : ℕ → ℕ → ℕ}
    (hg1 : g 1 = 0) (hg : ∀ u : ℕ, 1 < u → g u = primeExponentSum h u) (s z : ℂ) :
    (dirichletGenTerm g s z).IsMultiplicative := by
  rw [dirichletGenTerm_congr_of_primeExponentSum hg1 hg s z]
  exact isMultiplicative_dirichletGenTerm (primeExponentSum_one h)
    (fun hm hn hcop ↦ primeExponentSum_mul_of_coprime h hm hn hcop) s z

private lemma tsum_dirichletGenTerm_prime_pow {g : ℕ → ℕ} {h : ℕ → ℕ → ℕ}
    (hg1 : g 1 = 0) (hg : ∀ u : ℕ, 1 < u → g u = primeExponentSum h u)
    {s z : ℂ} (hsum : Summable fun n : ℕ ↦ ‖dirichletGenTerm g s z n‖)
    {p : ℕ} (hp : p.Prime) :
    ∑' e : ℕ, dirichletGenTerm g s z (p ^ e) =
      1 + ∑' i : ℕ, z ^ h (i + 1) p / ((p : ℂ) ^ s) ^ (i + 1) := by
  have hfg := dirichletGenTerm_congr_of_primeExponentSum hg1 hg s z
  have hf := isMultiplicative_dirichletGenTerm_of_primeExponentSum hg1 hg s z
  have hsum_p : Summable fun e : ℕ ↦ dirichletGenTerm g s z (p ^ e) :=
    (hsum.of_norm.comp_injective (Nat.pow_right_injective hp.one_lt))
  rw [hsum_p.tsum_eq_zero_add, pow_zero, hf.map_one]
  congr 1
  refine tsum_congr fun i ↦ ?_
  have hpi0 : p ^ (i + 1) ≠ 0 := pow_ne_zero (i + 1) hp.ne_zero
  rw [hfg, dirichletGenTerm_apply hpi0, primeExponentSum_prime_pow h hp (by omega),
    natCast_prime_pow_cpow]

/-- Euler product for $\delta(s, z) = \sum_{n=1}^\infty z^{g(n)} / n^s$ when
$g(u) = \sum_{p \mid u} h(v_p(u), p)$ (`main.tex:141-143`). -/
theorem hasProd_dirichletGenTerm_primeExponentSum {g : ℕ → ℕ} {h : ℕ → ℕ → ℕ}
    (hg1 : g 1 = 0) (hg : ∀ u : ℕ, 1 < u → g u = primeExponentSum h u)
    {s z : ℂ} (hsum : Summable fun n : ℕ ↦ ‖dirichletGenTerm g s z n‖) :
    HasProd
      (fun p : Nat.Primes ↦
        1 + ∑' i : ℕ, z ^ h (i + 1) p / ((p : ℂ) ^ s) ^ (i + 1))
      (dirichletGenSeries g s z) := by
  rw [dirichletGenSeries_def]
  exact ((isMultiplicative_dirichletGenTerm_of_primeExponentSum hg1 hg s z).eulerProduct_hasProd
    hsum).congr_fun fun p ↦ (tsum_dirichletGenTerm_prime_pow hg1 hg hsum p.prop).symm

/-- **Dirichlet series factorization Eq. (16) (repaired)** (`main.tex:143`): For
$\mathrm{Re}(s) > 1$ and absolutely convergent $\delta(s, z) = \sum_{n=1}^\infty z^{g(n)} / n^s$,
$$\delta(s, z) = \zeta(s) \prod_p \left(1 - \frac{1}{p^s}\right)
  \left(1 + \sum_{i=1}^\infty \frac{z^{h(i, p)}}{(p^s)^i}\right).$$
(In `main.tex:143`, $(1 - 1/p^s)$ is misprinted as $(1 - 1/p)$; see `Counterexamples.lean` and
`README.md` `## Formalization Notes`.) -/
theorem dirichletGenSeries_primeExponentSum_eq_riemannZeta_mul_tprod
    {g : ℕ → ℕ} {h : ℕ → ℕ → ℕ}
    (hg1 : g 1 = 0) (hg : ∀ u : ℕ, 1 < u → g u = primeExponentSum h u)
    {s z : ℂ} (hs : 1 < s.re)
    (hsum : Summable fun n : ℕ ↦ ‖dirichletGenTerm g s z n‖) :
    dirichletGenSeries g s z =
      riemannZeta s *
        ∏' p : Nat.Primes,
          ((1 - 1 / (p : ℂ) ^ s) *
            (1 + ∑' i : ℕ, z ^ h (i + 1) p / ((p : ℂ) ^ s) ^ (i + 1))) := by
  have hzeta_inv : HasProd (fun p : Nat.Primes ↦ 1 - 1 / (p : ℂ) ^ s) (riemannZeta s)⁻¹ := by
    have hzeta := riemannZeta_eulerProduct_hasProd hs
    rw [HasProd] at hzeta ⊢
    refine (hzeta.inv₀ (riemannZeta_ne_zero_of_one_lt_re hs)).congr fun S ↦ ?_
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [inv_inv, Complex.cpow_neg, one_div]
  have hprod := hzeta_inv.mul (hasProd_dirichletGenTerm_primeExponentSum hg1 hg hsum)
  rw [hprod.tprod_eq, ← mul_assoc, mul_inv_cancel₀ (riemannZeta_ne_zero_of_one_lt_re hs), one_mul]

private lemma summable_one_div_prime_cpow_pow_succ {p : ℕ} (hp : p.Prime) {s : ℂ}
    (hs : 1 < s.re) :
    Summable fun i : ℕ ↦ 1 / ‖(p : ℂ) ^ s‖ ^ (i + 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hs0 : (0 : ℝ) < s.re := by linarith
  have hnorm : ‖(p : ℂ) ^ s‖ = (p : ℝ) ^ s.re := by
    have hcast : (p : ℂ) = ((p : ℝ) : ℂ) := by norm_cast
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
  have hgt1 : 1 < ‖(p : ℂ) ^ s‖ := by
    rw [hnorm]
    exact Real.one_lt_rpow hp1 hs0
  have hlt1 : 1 / ‖(p : ℂ) ^ s‖ < 1 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hgeom : Summable fun i : ℕ ↦ (1 / ‖(p : ℂ) ^ s‖) ^ (i + 1) :=
    (_root_.summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (by positivity) hlt1)
  refine hgeom.congr fun i ↦ ?_
  rw [one_div_pow]

/-- **Dirichlet series factorization Eq. (6) (repaired)** (`main.tex:109`): For
$\mathrm{Re}(s) > 1$, $I = \bigcup_{j=1}^n [a_j, b_j]$, and
$g(u) = \sum_{p \mid u} h_I(v_p(u))$,
$$\delta(s, z) = \zeta(s) \prod_p \left(1 - \frac{1}{p^s}\right)
  \left(1 + \sum_{i \in I} \frac{1}{(p^s)^i} + \sum_{i \notin I} \frac{z}{(p^s)^i}\right).$$
(In `main.tex:109`, $(1 - 1/p^s)$ is misprinted as $(1 - 1/p)$; see `Counterexamples.lean` and
`README.md` `## Formalization Notes`.) -/
theorem dirichletGenSeries_exponentIndicator_eq_riemannZeta_mul_tprod
    {n : ℕ} {a b : ℕ → ℕ} {g : ℕ → ℕ}
    (hg1 : g 1 = 0)
    (hg : ∀ u : ℕ, 1 < u → g u = exponentSum (exponentIndicator (intervalUnion n a b)) u)
    {s z : ℂ} (hs : 1 < s.re)
    (hsum : Summable fun m : ℕ ↦ ‖dirichletGenTerm g s z m‖) :
    dirichletGenSeries g s z =
      riemannZeta s *
        ∏' p : Nat.Primes,
          ((1 - 1 / (p : ℂ) ^ s) *
            (1 +
              (∑' i : ℕ,
                if i + 1 ∈ intervalUnion n a b then 1 / ((p : ℂ) ^ s) ^ (i + 1) else 0) +
              (∑' i : ℕ,
                if i + 1 ∉ intervalUnion n a b then z / ((p : ℂ) ^ s) ^ (i + 1) else 0))) := by
  have hg' : ∀ u : ℕ, 1 < u →
      g u = primeExponentSum (fun α _ ↦ exponentIndicator (intervalUnion n a b) α) u := by
    intro u hu
    rw [primeExponentSum_const_right, hg u hu]
  rw [dirichletGenSeries_primeExponentSum_eq_riemannZeta_mul_tprod hg1 hg' hs hsum]
  congr 1
  refine tprod_congr fun p ↦ ?_
  congr 1
  have hdom := summable_one_div_prime_cpow_pow_succ p.prop hs
  have hsum1 : Summable fun i : ℕ ↦
      if i + 1 ∈ intervalUnion n a b then 1 / ((p : ℂ) ^ s) ^ (i + 1) else 0 := by
    refine Summable.of_norm_bounded hdom fun i ↦ ?_
    by_cases hi : i + 1 ∈ intervalUnion n a b
    · simp [hi]
    · simp [hi]
  have hsum2 : Summable fun i : ℕ ↦
      if i + 1 ∉ intervalUnion n a b then z / ((p : ℂ) ^ s) ^ (i + 1) else 0 := by
    refine Summable.of_norm_bounded (hdom.mul_left ‖z‖) fun i ↦ ?_
    by_cases hi : i + 1 ∈ intervalUnion n a b
    · simp only [hi, not_true_eq_false, ↓reduceIte, norm_zero]
      positivity
    · simp [hi, div_eq_mul_inv]
  rw [add_assoc, ← hsum1.tsum_add hsum2]
  congr 1
  refine tsum_congr fun i ↦ ?_
  by_cases hi : i + 1 ∈ intervalUnion n a b
  · simp [hi]
  · simp [hi]

/-! ### Mean-Value Euler Product Identity Eq. (7) (`main.tex:114`) -/

/-- **Mean-value Euler-product identity Eq. (7)** (`main.tex:114`): For
$I = \bigcup_{j=1}^n [a_j, b_j]$ with $1 \in I$ and $z \in \mathbb{C}$ with $\|z\| \le 1$,
$$\lim_{m \to \infty} \frac{1}{m} \sum_{k=1}^m z^{g(k)} =
  \prod_p \left(1 - \frac{1}{p}\right)
    \left(1 + \sum_{i \in I} \frac{1}{p^i} + \sum_{i \notin I} \frac{z}{p^i}\right).$$ -/
theorem tendsto_mean_zpow_exponentSum_exponentIndicator
    {n : ℕ} {a b : ℕ → ℕ} (h1 : 1 ∈ intervalUnion n a b) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Tendsto
      (fun m : ℕ ↦
        (∑ k ∈ Finset.Icc 1 m,
          z ^ exponentSum (exponentIndicator (intervalUnion n a b)) k) / (m : ℂ))
      atTop
      (𝓝 (∏' p : Nat.Primes,
        ((1 - 1 / (p : ℂ)) *
          (1 +
            (∑' i : ℕ, if i + 1 ∈ intervalUnion n a b then 1 / (p : ℂ) ^ (i + 1) else 0) +
            (∑' i : ℕ, if i + 1 ∉ intervalUnion n a b then z / (p : ℂ) ^ (i + 1) else 0))))) := by
  let I := intervalUnion n a b
  let f := dirichletGenTerm (exponentSum (exponentIndicator I)) 0 z
  have hf : f.IsMultiplicative :=
    isMultiplicative_dirichletGenTerm (exponentSum_one _)
      (fun hm hn hcop ↦ exponentSum_mul_of_coprime _ hm hn hcop) 0 z
  have hf_apply : ∀ {k : ℕ}, k ≠ 0 → f k = z ^ exponentSum (exponentIndicator I) k := by
    intro k hk
    simp [f, dirichletGenTerm_apply hk]
  have hp1 : Summable fun p : Nat.Primes ↦ ‖f p - 1‖ / (p : ℝ) := by
    refine summable_zero.congr fun p ↦ ?_
    rw [hf_apply p.prop.ne_zero, exponentSum_prime _ p.prop, exponentIndicator_of_mem h1]
    simp
  have hp2 : Summable fun pk : Nat.Primes × ℕ ↦
      ‖f (pk.1 ^ (pk.2 + 2))‖ / (pk.1 : ℝ) ^ (pk.2 + 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun pk ↦ ?_)
      ArithmeticFunction.summable_pow_I_prime_pow_ge_two
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hpos : (0 : ℝ) < ((pk.1 ^ (pk.2 + 2) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (pow_ne_zero (pk.2 + 2) pk.1.prop.ne_zero)
    have hnorm1 : ‖((pk.1 ^ (pk.2 + 2) : ℕ) : ℂ) ^ Complex.I‖ = 1 := by
      have hcast : ((pk.1 ^ (pk.2 + 2) : ℕ) : ℂ) = (((pk.1 ^ (pk.2 + 2) : ℕ) : ℝ) : ℂ) := by
        norm_cast
      rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.I_re, Real.rpow_zero]
    rw [hnorm1, hf_apply (pow_ne_zero _ pk.1.prop.ne_zero), norm_pow]
    exact pow_le_one₀ (norm_nonneg z) hz
  have hmean := (hf.hasMeanValue_eulerProduct hp1 hp2).tendsto_nat
  have hmean' : Tendsto
      (fun m : ℕ ↦
        (∑ k ∈ Finset.Icc 1 m, z ^ exponentSum (exponentIndicator I) k) / (m : ℂ))
      atTop
      (𝓝 (∏' p : Nat.Primes,
        (1 + (f p - 1) / (p : ℂ) +
          ∑' k : ℕ, (f (p ^ (k + 2)) - f (p ^ (k + 1))) / (p : ℂ) ^ (k + 2)))) := by
    refine hmean.congr fun m ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_ge : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk0 : k ≠ 0 := by omega
    exact hf_apply hk0
  convert hmean' using 2
  refine tprod_congr fun p ↦ ?_
  have hdom : Summable fun i : ℕ ↦ 1 / (p : ℝ) ^ (i + 1) :=
    summable_one_div_prime_pow_succ p.prop
  have hsum1 : Summable fun i : ℕ ↦ if i + 1 ∈ I then 1 / (p : ℂ) ^ (i + 1) else 0 := by
    refine Summable.of_norm_bounded hdom fun i ↦ ?_
    by_cases hi : i + 1 ∈ I
    · simp [hi]
    · simp [hi]
  have hsum2 : Summable fun i : ℕ ↦ if i + 1 ∉ I then z / (p : ℂ) ^ (i + 1) else 0 := by
    refine Summable.of_norm_bounded (hdom.mul_left ‖z‖) fun i ↦ ?_
    by_cases hi : i + 1 ∈ I
    · simp only [hi, not_true_eq_false, ↓reduceIte, norm_zero]
      positivity
    · simp [hi, div_eq_mul_inv]
  have hsum_a : Summable fun i : ℕ ↦
      z ^ exponentIndicator I (i + 1) / (p : ℂ) ^ (i + 1) := by
    refine (hsum1.add hsum2).congr fun i ↦ ?_
    by_cases hi : i + 1 ∈ I
    · simp [hi]
    · simp [hi]
  have hw := wintner_eulerFactor_eq_one_sub_inv_mul
    (a := fun i ↦ z ^ exponentIndicator I (i + 1)) (p := p) hsum_a
  have hfp : f p = z ^ exponentIndicator I 1 := by
    rw [hf_apply p.prop.ne_zero, exponentSum_prime _ p.prop]
  have hfk : (∑' k : ℕ, (f (p ^ (k + 2)) - f (p ^ (k + 1))) / (p : ℂ) ^ (k + 2)) =
      ∑' k : ℕ,
        (z ^ exponentIndicator I (k + 2) - z ^ exponentIndicator I (k + 1)) /
          (p : ℂ) ^ (k + 2) := by
    refine tsum_congr fun k ↦ ?_
    rw [hf_apply (pow_ne_zero _ p.prop.ne_zero), hf_apply (pow_ne_zero _ p.prop.ne_zero),
      exponentSum_prime_pow _ p.prop (by omega), exponentSum_prime_pow _ p.prop (by omega)]
  rw [hfp, hfk, hw, add_assoc, ← hsum1.tsum_add hsum2]
  congr 2
  refine tsum_congr fun i ↦ ?_
  by_cases hi : i + 1 ∈ I
  · simp [hi]
  · simp [hi]

/-! ### Telescoping Euler Factor Eq. (8) and Theorem 3 (Eq. (4)) -/

private lemma one_sub_inv_mul_sum_Icc_pow {q : ℝ} {u v : ℕ} (huv : u ≤ v) :
    (1 - 1 / q) * ∑ i ∈ Finset.Icc u v, 1 / q ^ (i + 1) =
      1 / q ^ (u + 1) - 1 / q ^ (v + 2) := by
  induction v, huv using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, pow_succ']
    ring
  | succ v huv ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    simp only [pow_succ']
    ring

private lemma one_sub_inv_mul_tsum_Icc {p A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    (1 - 1 / (p : ℝ)) *
        (∑' i : ℕ, if i + 1 ∈ Set.Icc A B then 1 / (p : ℝ) ^ (i + 1) else 0) =
      1 / (p : ℝ) ^ A - 1 / (p : ℝ) ^ (B + 1) := by
  have htsum : (∑' i : ℕ, if i + 1 ∈ Set.Icc A B then 1 / (p : ℝ) ^ (i + 1) else 0) =
      ∑ i ∈ Finset.Icc (A - 1) (B - 1), 1 / (p : ℝ) ^ (i + 1) := by
    rw [tsum_eq_sum (s := Finset.Icc (A - 1) (B - 1))]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i + 1 ∈ Set.Icc A B := by
        rcases Finset.mem_Icc.mp hi with ⟨h1, h2⟩
        exact ⟨by omega, by omega⟩
      simp [hi']
    · intro i hi
      have hi' : i + 1 ∉ Set.Icc A B := by
        intro hmem
        rcases hmem with ⟨h1, h2⟩
        exact hi (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      simp [hi']
  rw [htsum, one_sub_inv_mul_sum_Icc_pow (by omega)]
  have hA1 : A - 1 + 1 = A := by omega
  have hB1 : B - 1 + 2 = B + 1 := by omega
  rw [hA1, hB1]

private lemma isOrderedIntervalSeq_init {n : ℕ} {a b : ℕ → ℕ}
    (hab : IsOrderedIntervalSeq (n + 1) a b) :
    IsOrderedIntervalSeq n a b := by
  rw [isOrderedIntervalSeq_iff] at hab ⊢
  rcases hab with ⟨ha0, hb0, hab_le, hab_lt⟩
  refine ⟨ha0, hb0, fun j hj ↦ hab_le j ?_, fun j hj1 hjn ↦ hab_lt j hj1 (by omega)⟩
  rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
  exact Finset.mem_Icc.mpr ⟨h1, by omega⟩

private lemma isOrderedIntervalSeq_b_mono {n : ℕ} {a b : ℕ → ℕ}
    (hab : IsOrderedIntervalSeq n a b) {j m : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) (hmn : m ≤ n) :
    b j ≤ b m := by
  rw [isOrderedIntervalSeq_iff] at hab
  induction m, hjm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hjm ih =>
    have hm1 : 1 ≤ m := le_trans hj1 hjm
    have hmn' : m < n := by omega
    have h1 : b j ≤ b m := ih (by omega)
    have h2 : b m < a (m + 1) := hab.2.2.2 m hm1 hmn'
    have h3 : a (m + 1) ≤ b (m + 1) :=
      (hab.2.2.1 (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hmn⟩)).2
    omega

private lemma isOrderedIntervalSeq_b_lt_a_succ {n : ℕ} {a b : ℕ → ℕ}
    (hab : IsOrderedIntervalSeq (n + 1) a b) {j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    b j < a (n + 1) := by
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
  have hbn : b j ≤ b n :=
    isOrderedIntervalSeq_b_mono (isOrderedIntervalSeq_init hab) hj1 hjn le_rfl
  rw [isOrderedIntervalSeq_iff] at hab
  have hlt : b n < a (n + 1) := hab.2.2.2 n (by omega) (by omega)
  omega

/-- **Telescoping Euler factor identity Eq. (8) (explicit series form)**
(`main.tex:117`): For $a_0 = b_0 = 0 < a_1 \le b_1 < a_2 \le b_2 < \dots \le b_n$ and prime $p$,
$$\left(1 - \frac{1}{p}\right)\left(1 + \sum_{i \in I} \frac{1}{p^i}\right) =
  \sum_{i=0}^n \left(\frac{1}{p^{a_i}} - \frac{1}{p^{b_i + 1}}\right).$$ -/
theorem one_sub_inv_mul_one_add_tsum_intervalUnion {n : ℕ} {a b : ℕ → ℕ}
    (hab : IsOrderedIntervalSeq n a b) {p : ℕ} (hp : p.Prime) :
    (1 - 1 / (p : ℝ)) *
        (1 + ∑' i : ℕ, if i + 1 ∈ intervalUnion n a b then 1 / (p : ℝ) ^ (i + 1) else 0) =
      ∑ i ∈ Finset.Icc 0 n, (1 / (p : ℝ) ^ a i - 1 / (p : ℝ) ^ (b i + 1)) := by
  induction n with
  | zero =>
    rw [isOrderedIntervalSeq_iff] at hab
    rcases hab with ⟨ha0, hb0, _, _⟩
    have hempty : ∀ k : ℕ, k ∉ intervalUnion 0 a b := by
      intro k hk
      rcases mem_intervalUnion_iff.mp hk with ⟨j, hj, _⟩
      rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
      omega
    simp [hempty, ha0, hb0]
  | succ n ih =>
    have hab_n : IsOrderedIntervalSeq n a b := isOrderedIntervalSeq_init hab
    have hdom := summable_one_div_prime_pow_succ hp
    have hsum1 : Summable fun i : ℕ ↦
        if i + 1 ∈ intervalUnion n a b then 1 / (p : ℝ) ^ (i + 1) else 0 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_) hdom
      by_cases hi : i + 1 ∈ intervalUnion n a b
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        positivity
    have hsum2 : Summable fun i : ℕ ↦
        if i + 1 ∈ Set.Icc (a (n + 1)) (b (n + 1)) then 1 / (p : ℝ) ^ (i + 1) else 0 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_) hdom
      by_cases hi : i + 1 ∈ Set.Icc (a (n + 1)) (b (n + 1))
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        positivity
    have hsplit : (fun i : ℕ ↦
        if i + 1 ∈ intervalUnion (n + 1) a b then 1 / (p : ℝ) ^ (i + 1) else 0) =
        fun i : ℕ ↦
          (if i + 1 ∈ intervalUnion n a b then 1 / (p : ℝ) ^ (i + 1) else 0) +
          (if i + 1 ∈ Set.Icc (a (n + 1)) (b (n + 1)) then 1 / (p : ℝ) ^ (i + 1) else 0) := by
      ext i
      have hiff : i + 1 ∈ intervalUnion (n + 1) a b ↔
          i + 1 ∈ intervalUnion n a b ∨ i + 1 ∈ Set.Icc (a (n + 1)) (b (n + 1)) := by
        simp only [mem_intervalUnion_iff, Set.mem_Icc]
        constructor
        · rintro ⟨j, hj, hja, hjb⟩
          rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn1⟩
          rcases eq_or_lt_of_le hjn1 with rfl | hlt
          · exact Or.inr ⟨hja, hjb⟩
          · exact Or.inl ⟨j, Finset.mem_Icc.mpr ⟨hj1, by omega⟩, hja, hjb⟩
        · rintro (⟨j, hj, hja, hjb⟩ | ⟨hja, hjb⟩)
          · rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
            exact ⟨j, Finset.mem_Icc.mpr ⟨hj1, by omega⟩, hja, hjb⟩
          · exact ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hja, hjb⟩
      have hdisj : ¬ (i + 1 ∈ intervalUnion n a b ∧
          i + 1 ∈ Set.Icc (a (n + 1)) (b (n + 1))) := by
        rintro ⟨hmem1, hja, _⟩
        rcases mem_intervalUnion_iff.mp hmem1 with ⟨j, hj, _, hjb⟩
        have hlt := isOrderedIntervalSeq_b_lt_a_succ hab hj
        omega
      by_cases h1 : i + 1 ∈ intervalUnion n a b
      · by_cases h2 : i + 1 ∈ Set.Icc (a (n + 1)) (b (n + 1))
        · exact False.elim (hdisj ⟨h1, h2⟩)
        · simp [hiff, h1, h2]
      · by_cases h2 : i + 1 ∈ Set.Icc (a (n + 1)) (b (n + 1))
        · simp [hiff, h1, h2]
        · simp [hiff, h1, h2]
    have han1 : 1 ≤ a (n + 1) ∧ a (n + 1) ≤ b (n + 1) := by
      have hab' := isOrderedIntervalSeq_iff.mp hab
      have h := hab'.2.2.1 (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      exact ⟨by omega, h.2⟩
    rw [hsplit, hsum1.tsum_add hsum2, ← add_assoc, mul_add, ih hab_n,
      one_sub_inv_mul_tsum_Icc han1.1 han1.2, Finset.sum_Icc_succ_top (by omega)]

/-- **Telescoping Euler factor identity Eq. (8)** (`main.tex:117`): The local Euler
factor of `exponentIndicator (intervalUnion n a b)` at a prime $p$ equals
$\sum_{i=0}^n (1 / p^{a_i} - 1 / p^{b_i + 1})$. -/
theorem primeExponentEulerFactor_intervalUnion {n : ℕ} {a b : ℕ → ℕ}
    (hab : IsOrderedIntervalSeq n a b) {p : ℕ} (hp : p.Prime) :
    primeExponentEulerFactor (fun α _ ↦ exponentIndicator (intervalUnion n a b) α) p =
      ∑ i ∈ Finset.Icc 0 n,
        (1 / (p : ℝ) ^ a i - 1 / (p : ℝ) ^ (b i + 1)) := by
  rw [primeExponentEulerFactor_eq_one_sub_inv_mul hp
    (fun i _ ↦ exponentIndicator_mem_zero_one (intervalUnion n a b) i)]
  rw [← one_sub_inv_mul_one_add_tsum_intervalUnion hab hp]
  congr 2
  refine tsum_congr fun i ↦ ?_
  by_cases hi : i + 1 ∈ intervalUnion n a b
  · simp [hi]
  · simp [hi]

/-- **Theorem 3 (`HasProd` form, `main.tex:97-101`, Eq. (4))**:
For $a_0 = b_0 = 0 < a_1 \le b_1 < a_2 \le b_2 < \dots \le b_n$, the Euler product
$\prod_p \sum_{i=0}^n (1 / p^{a_i} - 1 / p^{b_i + 1})$ converges unconditionally (`HasProd`) to a
real density $d_0$, and $\lim_{x \to \infty} Q(x; \bigcup_{j=1}^n [a_j, b_j]) / x = d_0$. -/
theorem exists_hasProd_and_tendsto_countExponentSet_intervalUnion_div {n : ℕ} {a b : ℕ → ℕ}
    (hab : IsOrderedIntervalSeq n a b) :
    ∃ d : ℝ,
      HasProd
        (fun p : Nat.Primes ↦
          ∑ i ∈ Finset.Icc 0 n, (1 / (p : ℝ) ^ a i - 1 / (p : ℝ) ^ (b i + 1))) d ∧
      Tendsto (fun x : ℝ ↦ (countExponentSet (intervalUnion n a b) x : ℝ) / x) atTop (𝓝 d) := by
  obtain ⟨d, hprod, hlim⟩ := exists_hasProd_and_tendsto_countZeroPrimeExponentSum_div
    (h := fun α _ ↦ exponentIndicator (intervalUnion n a b) α)
    (fun i _ _ _ ↦ exponentIndicator_mem_zero_one (intervalUnion n a b) i)
  refine ⟨d, ?_, ?_⟩
  · refine hprod.congr_fun fun p ↦ ?_
    exact (primeExponentEulerFactor_intervalUnion hab p.prop).symm
  · simpa only [countExponentSet_eq_countZeroPrimeExponentSum] using hlim

/-- **Theorem 3** (`main.tex:97-101`, Eq. (4)): Let
$a_0 = b_0 = 0 < a_1 \le b_1 < a_2 \le b_2 < \dots \le b_n$ be integers and
$I = \bigcup_{j=1}^n [a_j, b_j]$. Then the asymptotic density of integers whose prime-factorization
exponents all lie in $I$ is given by
$$\lim_{x \to \infty} \frac{Q\left(x; \bigcup_{j=1}^n [a_j, b_j]\right)}{x} =
  \prod_p \sum_{i=0}^n \left(\frac{1}{p^{a_i}} - \frac{1}{p^{b_i + 1}}\right).$$ -/
theorem tendsto_countExponentSet_intervalUnion_div {n : ℕ} {a b : ℕ → ℕ}
    (hab : IsOrderedIntervalSeq n a b) :
    Tendsto (fun x : ℝ ↦ (countExponentSet (intervalUnion n a b) x : ℝ) / x) atTop
      (𝓝 (∏' p : Nat.Primes,
        ∑ i ∈ Finset.Icc 0 n,
          (1 / (p : ℝ) ^ a i - 1 / (p : ℝ) ^ (b i + 1)))) := by
  obtain ⟨d, hprod, hlim⟩ := exists_hasProd_and_tendsto_countExponentSet_intervalUnion_div hab
  rwa [hprod.tprod_eq]

/-- Asymptotic natural density formulation of Theorem 3 (Eq. (4), `main.tex:97-101`). -/
theorem hasAsymptoticDensity_intervalUnion {n : ℕ} {a b : ℕ → ℕ}
    (hab : IsOrderedIntervalSeq n a b) :
    ProbabilityTheory.HasAsymptoticDensity
      {m : ℕ | 1 ≤ m ∧ ∀ p ∈ m.primeFactors, m.factorization p ∈ intervalUnion n a b}
      (∏' p : Nat.Primes,
        ∑ i ∈ Finset.Icc 0 n,
          (1 / (p : ℝ) ^ a i - 1 / (p : ℝ) ^ (b i + 1))) := by
  refine @hasAsymptoticDensity_of_tendsto_card_Icc_div
    (fun m ↦ ∀ p ∈ m.primeFactors, m.factorization p ∈ intervalUnion n a b)
    (Classical.decPred _) _ ?_
  simpa only [countExponentSet_def] using tendsto_countExponentSet_intervalUnion_div hab

end Papers.arxiv_2011_13617
