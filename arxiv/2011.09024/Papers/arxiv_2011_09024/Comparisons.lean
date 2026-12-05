module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Conlon, Cosmin Pohoata, and Dmitriy Zakharov, "Random multilinear maps and the Erdős box
problem", arXiv:2011.09024 (v3), https://arxiv.org/abs/2011.09024. Original paper copyright (c)
2020 D. Conlon, C. Pohoata, and D. Zakharov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.HypergraphTuran
public import PaperLib.Combinatorics.Hypergraph.TuranDensity
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2011_09024.MainTheorem

import Mathlib.Data.ZMod.Basic

/-!
# Comparisons, Deletion Bound, and Gunderson–Rödl–Sidorenko Bound (`arXiv:2011.09024v3`)

Formalization of the background extremal bounds, probabilistic deletion lower bound, and
Gunderson–Rödl–Sidorenko comparison from Section 1 of David Conlon, Cosmin Pohoata, and Dmitriy
Zakharov, *Random multilinear maps and the Erdős box problem*
(`pohoata2021_v3.tex`, `arXiv:2011.09024v3`):

1. **Erdős upper bounds (Eqs. (1)–(2)), `d = 2` tight order, and deletion bound (Eq. (3))**:
   - `rpow_singleTuranNumber_completeMultipartite_isBigO`:
     `ex_d(n, K^{(d)}_{s_1, …, s_d}) = O(n ^ (d - 1 / (s_1 ⋯ s_{d-1})))` for `d ≥ 2`.
   - `rpow_singleTuranNumber_boxHypergraph_isBigO`:
     `ex_d(n, K^{(d)}_{2, …, 2}) = O(n ^ (d - 1 / 2 ^ (d - 1)))` for `d ≥ 2`.
   - `singleTuranNumber_boxHypergraph_two_isTheta`:
     `ex_2(n, K_{2, 2}) = Θ(n ^ (3 / 2))`.
   - `rpow_isBigO_singleTuranNumber_boxHypergraph_deletion`:
     `ex_d(n, K^{(d)}_{2, …, 2}) = Ω(n ^ (d - d / (2 ^ d - 1)))` for `d ≥ 2`.
2. **Gunderson–Rödl–Sidorenko bound (Theorem 1) and comparison with Corollary 1**:
   - `grsParamExists`, `grsParamExists_def`, `grsParamExists_iff`, `grsParamExists_iff_coprime`,
     `grsParamExists_of_prime`, `grsParamExists_of_two_pow`, `not_grsParamExists_mul`,
     `not_grsParamExists_examples` (`d ∈ {6, 12, 18, 20, 21}`),
     `pos_proportion_not_grsParamExists`.
   - `grsParam`, `grsParam_def`, `one_le_grsParam`, `dvd_grsParam_mul_sub_one`,
     `grsParam_le_of_dvd`.
   - `rpow_isBigO_singleTuranNumber_boxHypergraph_grs`,
     `rpow_isBigO_singleTuranNumber_boxHypergraph_grsParam_of_exists`, and
     `rpow_isBigO_singleTuranNumber_boxHypergraph_grsParam`.
   - `ceil_exponent_ge_grs_exponent`, `ceil_exponent_lt_grs_exponent_of_not_two_pow`, and
     `ceil_exponent_eq_grs_exponent_of_two_pow`.

## Main declarations

- `Papers.arxiv_2011_09024.rpow_singleTuranNumber_completeMultipartite_isBigO`,
  `Papers.arxiv_2011_09024.rpow_singleTuranNumber_boxHypergraph_isBigO`,
  `Papers.arxiv_2011_09024.singleTuranNumber_boxHypergraph_two_isTheta`,
  `Papers.arxiv_2011_09024.rpow_isBigO_singleTuranNumber_boxHypergraph_deletion`
- `Papers.arxiv_2011_09024.grsParamExists`, `grsParamExists_iff_coprime`,
  `grsParamExists_of_prime`, `grsParamExists_of_two_pow`, `not_grsParamExists_mul`,
  `not_grsParamExists_examples`, `pos_proportion_not_grsParamExists`, `grsParam`,
  `one_le_grsParam`, `dvd_grsParam_mul_sub_one`, `grsParam_le_of_dvd`,
  `rpow_isBigO_singleTuranNumber_boxHypergraph_grs`,
  `rpow_isBigO_singleTuranNumber_boxHypergraph_grsParam_of_exists`,
  `rpow_isBigO_singleTuranNumber_boxHypergraph_grsParam`, `ceil_exponent_ge_grs_exponent`,
  `ceil_exponent_lt_grs_exponent_of_not_two_pow`, `ceil_exponent_eq_grs_exponent_of_two_pow`

## Source correspondence

- `pohoata2021_v3.tex` (`arXiv:2011.09024v3`):
  - Section 1 (`lines 115–127, 162`, Eqs. (1)–(3)):
    `rpow_singleTuranNumber_completeMultipartite_isBigO`,
    `rpow_singleTuranNumber_boxHypergraph_isBigO`, `singleTuranNumber_boxHypergraph_two_isTheta`,
    `rpow_isBigO_singleTuranNumber_boxHypergraph_deletion`.
  - Section 1 (`lines 130–163`, Theorem 1, Corollary 1): `grsParamExists`,
    `grsParamExists_iff_coprime`, `grsParamExists_of_prime`, `grsParamExists_of_two_pow`,
    `not_grsParamExists_mul`, `not_grsParamExists_examples`, `pos_proportion_not_grsParamExists`,
    `grsParam`, `rpow_isBigO_singleTuranNumber_boxHypergraph_grs`,
    `rpow_isBigO_singleTuranNumber_boxHypergraph_grsParam_of_exists`,
    `rpow_isBigO_singleTuranNumber_boxHypergraph_grsParam`, `ceil_exponent_ge_grs_exponent`,
    `ceil_exponent_lt_grs_exponent_of_not_two_pow`, `ceil_exponent_eq_grs_exponent_of_two_pow`.
-/

public section

open Finset Filter Asymptotics

namespace Papers.arxiv_2011_09024

open TauCeti TauCeti.UniformHypergraph

/-! ### 1. Erdős Upper Bounds, `d = 2` Tight Order, and Deletion Bound -/

section ErdosAndDeletionBounds

/-- **Erdős hypergraph Turán upper bound (Eq. (1))**: for every `d ≥ 2` and positive part
sizes `s : Fin d → ℕ`,
`ex_d(n, K^{(d)}_{s_1, …, s_d}) = O(n ^ (d - 1 / (s_1 ⋯ s_{d-1})))`. -/
theorem rpow_singleTuranNumber_completeMultipartite_isBigO
    {d : ℕ} (hd : 2 ≤ d) (s : Fin d → ℕ) (hs : ∀ i, 1 ≤ s i) :
    (fun n : ℕ ↦ (singleTuranNumber (completeMultipartite s) n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ((d : ℝ) - 1 / (∏ i : Fin (d - 1), (s ⟨i.1, by omega⟩ : ℝ))) := by
  obtain ⟨C, -, hC⟩ := exists_card_edges_le_of_not_embeds_completeMultipartite d hd s hs
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.Eventually.of_forall fun n ↦ ?_⟩
  have hnot_empty : ¬ (completeMultipartite s).Embeds (empty d (Fin n)) := by
    rw [embeds_completeMultipartite_iff]
    rintro ⟨f, -, hf⟩
    simpa using hf fun i ↦ ⟨0, hs i⟩
  obtain ⟨H, hH_free, hH_card⟩ := exists_not_embeds_card_edges_eq_singleTuranNumber hnot_empty
  have hbound := hC H hH_free
  rw [hH_card, Fintype.card_fin] at hbound
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hbound

/-- **Erdős upper bound (Eq. (2))**: for every `d ≥ 2`,
`ex_d(n, K^{(d)}_{2, …, 2}) = O(n ^ (d - 1 / 2 ^ (d - 1)))`. -/
theorem rpow_singleTuranNumber_boxHypergraph_isBigO {d : ℕ} (hd : 2 ≤ d) :
    (fun n : ℕ ↦ (singleTuranNumber (boxHypergraph d) n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ((d : ℝ) - 1 / (2 : ℝ) ^ (d - 1)) := by
  have h := rpow_singleTuranNumber_completeMultipartite_isBigO hd (fun _ ↦ 2) (fun _ ↦ by decide)
  have hprod : (∏ _i : Fin (d - 1), ((2 : ℕ) : ℝ)) = (2 : ℝ) ^ (d - 1) := by simp
  simpa only [boxHypergraph_def, hprod] using h

/-- **Tight quadratic box bound**: `ex_2(n, K_{2, 2}) = Θ(n ^ (3 / 2))`. -/
theorem singleTuranNumber_boxHypergraph_two_isTheta :
    (fun n : ℕ ↦ (singleTuranNumber (boxHypergraph 2) n : ℝ)) =Θ[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ((3 : ℝ) / 2) := by
  have hupper := rpow_singleTuranNumber_boxHypergraph_isBigO (d := 2) le_rfl
  have hexp : ((2 : ℕ) : ℝ) - 1 / (2 : ℝ) ^ (2 - 1) = (3 : ℝ) / 2 := by norm_num
  rw [hexp] at hupper
  exact hupper.antisymm rpow_isBigO_singleTuranNumber_boxHypergraph_two

/-- **Probabilistic deletion lower bound (Eq. (3))**: for every `d ≥ 2`,
`ex_d(n, K^{(d)}_{2, …, 2}) = Ω(n ^ (d - d / (2 ^ d - 1)))`. -/
theorem rpow_isBigO_singleTuranNumber_boxHypergraph_deletion {d : ℕ} (hd : 2 ≤ d) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((d : ℝ) - (d : ℝ) / ((2 ^ d - 1 : ℕ) : ℝ))) =O[Filter.atTop]
      fun n : ℕ ↦ (singleTuranNumber (boxHypergraph d) n : ℝ) := by
  have hceil := rpow_isBigO_singleTuranNumber_boxHypergraph_ceil hd
  rw [Asymptotics.isBigO_iff] at hceil ⊢
  obtain ⟨c, hc⟩ := hceil
  refine ⟨c, ?_⟩
  filter_upwards [hc, Filter.eventually_ge_atTop 1] with n hcn hn1
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hrpow : (n : ℝ) ^ ((d : ℝ) - (d : ℝ) / ((2 ^ d - 1 : ℕ) : ℝ)) ≤
      (n : ℝ) ^ ((d : ℝ) - (⌈((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ)⌉₊ : ℝ)⁻¹) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge (deletion_exponent_lt_ceil_exponent hd).le
  rw [Real.norm_of_nonneg (by positivity)] at hcn ⊢
  exact hrpow.trans hcn

end ErdosAndDeletionBounds

/-! ### 2. Gunderson–Rödl–Sidorenko Bound (Theorem 1) and Comparison with Corollary 1 -/

section GundersonRodlSidorenko

/-- Existence predicate for the Gunderson–Rödl–Sidorenko parameter `s` at uniformity `d`:
there exists `s ≥ 1` such that `2 ^ d - 1` divides `s * d - 1`. -/
def grsParamExists (d : ℕ) : Prop :=
  ∃ s : ℕ, 1 ≤ s ∧ (2 ^ d - 1) ∣ (s * d - 1)

/-- Definitional unfolding of `grsParamExists`. -/
theorem grsParamExists_def (d : ℕ) :
    grsParamExists d = ∃ s : ℕ, 1 ≤ s ∧ (2 ^ d - 1) ∣ (s * d - 1) := by rfl

/-- Characterization of `grsParamExists`. -/
@[simp, grind =]
theorem grsParamExists_iff {d : ℕ} :
    grsParamExists d ↔ ∃ s : ℕ, 1 ≤ s ∧ (2 ^ d - 1) ∣ (s * d - 1) := Iff.rfl

private lemma sub_one_dvd_pow_sub_one (a k : ℕ) : a - 1 ∣ a ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · have hk1 : 1 ≤ a ^ k := Nat.one_le_pow k a ha
      have hprod1 : 1 ≤ a ^ k * a := Nat.mul_pos hk1 ha
      have heq : a ^ (k + 1) - 1 = (a ^ k - 1) * a + (a - 1) := by
        rw [pow_succ]
        zify [hk1, ha, hprod1]
        ring
      rw [heq]
      exact Nat.dvd_add (ih.mul_right a) dvd_rfl

/-- For every `d ≥ 2`, the Gunderson–Rödl–Sidorenko parameter exists if and only if `d` and
`2 ^ d - 1` are coprime. -/
theorem grsParamExists_iff_coprime {d : ℕ} (hd : 2 ≤ d) :
    grsParamExists d ↔ Nat.Coprime d (2 ^ d - 1) := by
  rw [grsParamExists_iff]
  have hm3 : 3 ≤ 2 ^ d - 1 := by
    have h4 : 4 ≤ 2 ^ d := calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
    omega
  constructor
  · rintro ⟨s, hs, hdvd⟩
    have hsd : 1 ≤ s * d := by nlinarith
    have hg1 : d.gcd (2 ^ d - 1) ∣ s * d := (Nat.gcd_dvd_left d _).trans (dvd_mul_left d s)
    have hg2 : d.gcd (2 ^ d - 1) ∣ s * d - 1 := (Nat.gcd_dvd_right d _).trans hdvd
    have hgdvd : d.gcd (2 ^ d - 1) ∣ 1 := by
      simpa [show s * d - (s * d - 1) = 1 by omega] using Nat.dvd_sub hg1 hg2
    exact Nat.dvd_one.mp hgdvd
  · intro hcop
    let m := 2 ^ d - 1
    let _ : NeZero m := ⟨by omega⟩
    let u : (ZMod m)ˣ := ZMod.unitOfCoprime d hcop
    let s₀ : ℕ := ((u⁻¹ : (ZMod m)ˣ) : ZMod m).val
    refine ⟨s₀ + m, by omega, ?_⟩
    have hs₀_cast : (s₀ : ZMod m) = ((u⁻¹ : (ZMod m)ˣ) : ZMod m) := ZMod.natCast_zmod_val _
    have hu_cast : ((u : (ZMod m)ˣ) : ZMod m) = (d : ZMod m) := ZMod.coe_unitOfCoprime d hcop
    have hmul_zmod : (((s₀ + m) * d : ℕ) : ZMod m) = 1 := by
      push_cast
      rw [hs₀_cast, ZMod.natCast_self, add_zero, ← hu_cast, ← Units.val_mul, inv_mul_cancel,
        Units.val_one]
    have hsd : 1 ≤ (s₀ + m) * d := by nlinarith
    have hzero : (((s₀ + m) * d - 1 : ℕ) : ZMod m) = 0 := by
      rw [Nat.cast_sub hsd, Nat.cast_one, hmul_zmod, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ m).mp hzero

/-- Decidability of `grsParamExists`: for `d < 2`, `s = 1` witnesses existence, and for
`d ≥ 2`, `grsParamExists d ↔ Nat.Coprime d (2 ^ d - 1)`. -/
instance instDecidablePredGrsParamExists : DecidablePred grsParamExists := fun d ↦
  if hd : 2 ≤ d then
    decidable_of_iff (Nat.Coprime d (2 ^ d - 1)) (grsParamExists_iff_coprime hd).symm
  else
    isTrue (grsParamExists_iff.mpr ⟨1, le_rfl, by
      match d, hd with | 0, _ => simp | 1, _ => simp | d + 2, h => omega⟩)

/-- Whenever `d` is prime, the Gunderson–Rödl–Sidorenko parameter exists. -/
theorem grsParamExists_of_prime {d : ℕ} (hd : d.Prime) : grsParamExists d := by
  rw [grsParamExists_iff_coprime hd.two_le]
  exact hd.coprime_iff_not_dvd.mpr (not_dvd_two_pow_sub_one hd.two_le)

/-- Whenever `d = 2 ^ k` with `k ≥ 1`, the Gunderson–Rödl–Sidorenko parameter exists. -/
theorem grsParamExists_of_two_pow {k : ℕ} (hk : 1 ≤ k) : grsParamExists (2 ^ k) := by
  have hd : 2 ≤ 2 ^ k := calc
    2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  rw [grsParamExists_iff_coprime hd]
  have hodd : Nat.Coprime 2 (2 ^ (2 ^ k) - 1) := by
    refine Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ ?_
    have h2pow : 2 ∣ 2 ^ (2 ^ k) := dvd_pow_self 2 (by positivity)
    have h1 : 2 ^ (2 ^ k) - (2 ^ (2 ^ k) - 1) = 1 := by
      have : 1 ≤ 2 ^ (2 ^ k) := Nat.one_le_two_pow
      omega
    exact Nat.prime_two.not_dvd_one (h1 ▸ Nat.dvd_sub h2pow h2)
  exact hodd.pow_left k

/-- Persistence of coprimality failure under multiplication: if `d ≥ 2` and `¬ grsParamExists d`,
then `¬ grsParamExists (k * d)` for every `k ≥ 1`. -/
theorem not_grsParamExists_mul {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    (hnot : ¬ grsParamExists d) : ¬ grsParamExists (k * d) := by
  have hkd : 2 ≤ k * d := le_trans hd (Nat.le_mul_of_pos_left d hk)
  rw [grsParamExists_iff_coprime hd] at hnot
  rw [grsParamExists_iff_coprime hkd]
  intro hcop
  have hdvd_pow : 2 ^ d - 1 ∣ 2 ^ (k * d) - 1 := by
    rw [mul_comm k d, pow_mul]
    exact sub_one_dvd_pow_sub_one (2 ^ d) k
  exact hnot ((hcop.coprime_dvd_left (dvd_mul_left d k)).coprime_dvd_right hdvd_pow)

private lemma not_grsParamExists_of_prime_dvd {d p : ℕ} (hd : 2 ≤ d) (hp : p.Prime)
    (hpd : p ∣ d) (hpm : p ∣ 2 ^ d - 1) : ¬ grsParamExists d := by
  rw [grsParamExists_iff_coprime hd]
  intro hcop
  rw [Nat.Coprime] at hcop
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpd hpm)

/-- Explicit uniformities `d ∈ {6, 12, 18, 20, 21}` where the Gunderson–Rödl–Sidorenko condition
fails. -/
theorem not_grsParamExists_examples :
    ¬ grsParamExists 6 ∧ ¬ grsParamExists 12 ∧ ¬ grsParamExists 18 ∧
      ¬ grsParamExists 20 ∧ ¬ grsParamExists 21 := by
  have h6 : ¬ grsParamExists 6 :=
    not_grsParamExists_of_prime_dvd (by omega) Nat.prime_three (by decide) (by decide)
  have h12 : ¬ grsParamExists 12 :=
    not_grsParamExists_mul (d := 6) (k := 2) (by omega) (by omega) h6
  have h18 : ¬ grsParamExists 18 :=
    not_grsParamExists_mul (d := 6) (k := 3) (by omega) (by omega) h6
  have h20 : ¬ grsParamExists 20 := by
    refine not_grsParamExists_of_prime_dvd (p := 5) (by omega) (by decide) (by decide) ?_
    have h15 : 5 ∣ 2 ^ 4 - 1 := by decide
    have hpow : 2 ^ 4 - 1 ∣ 2 ^ 20 - 1 := by
      rw [show (20 : ℕ) = 4 * 5 by norm_num, pow_mul]
      exact sub_one_dvd_pow_sub_one (2 ^ 4) 5
    exact h15.trans hpow
  have h21 : ¬ grsParamExists 21 := by
    refine not_grsParamExists_of_prime_dvd (p := 7) (by omega) (by decide) (by decide) ?_
    have h7 : 7 ∣ 2 ^ 3 - 1 := by decide
    have hpow : 2 ^ 3 - 1 ∣ 2 ^ 21 - 1 := by
      rw [show (21 : ℕ) = 3 * 7 by norm_num, pow_mul]
      exact sub_one_dvd_pow_sub_one (2 ^ 3) 7
    exact h7.trans hpow
  exact ⟨h6, h12, h18, h20, h21⟩

/-- The Gunderson–Rödl–Sidorenko coprimality condition fails for a positive proportion of the
positive integers. -/
theorem pos_proportion_not_grsParamExists :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
      c * (n : ℝ) ≤ (#((Finset.Icc 1 n).filter fun d ↦ ¬ grsParamExists d) : ℝ) := by
  refine ⟨1 / 12, by norm_num, 6, fun n hn ↦ ?_⟩
  have h6 : ¬ grsParamExists 6 := not_grsParamExists_examples.1
  have hinj : Function.Injective (fun k : ℕ ↦ k * 6) := fun _ _ h ↦
    Nat.mul_right_cancel (by omega) h
  have hsub : (Finset.Icc 1 (n / 6)).image (fun k : ℕ ↦ k * 6) ⊆
      (Finset.Icc 1 n).filter fun d ↦ ¬ grsParamExists d := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
    · exact (Nat.mul_le_mul_right 6 hk.2).trans (Nat.div_mul_le_self n 6)
    · exact not_grsParamExists_mul (by omega) hk.1 h6
  have hcard_le : n / 6 ≤ #((Finset.Icc 1 n).filter fun d ↦ ¬ grsParamExists d) := by
    calc n / 6 = #(Finset.Icc 1 (n / 6)) := by rw [Nat.card_Icc]; omega
      _ = #((Finset.Icc 1 (n / 6)).image fun k : ℕ ↦ k * 6) :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ #((Finset.Icc 1 n).filter fun d ↦ ¬ grsParamExists d) := Finset.card_le_card hsub
  have hdiv_ge : (n : ℝ) ≤ 12 * ((n / 6 : ℕ) : ℝ) := by
    have hnat : n ≤ 12 * (n / 6) := by omega
    exact_mod_cast hnat
  have hcard_real : ((n / 6 : ℕ) : ℝ) ≤
      (#((Finset.Icc 1 n).filter fun d ↦ ¬ grsParamExists d) : ℝ) := by
    exact_mod_cast hcard_le
  linarith

/-- The minimal positive integer `s ≥ 1` such that `2 ^ d - 1` divides `s * d - 1` (or `0` when
no such `s` exists). -/
noncomputable def grsParam (d : ℕ) : ℕ :=
  sInf {s : ℕ | 1 ≤ s ∧ (2 ^ d - 1) ∣ (s * d - 1)}

/-- Definitional unfolding of `grsParam`. -/
theorem grsParam_def (d : ℕ) :
    grsParam d = sInf {s : ℕ | 1 ≤ s ∧ (2 ^ d - 1) ∣ (s * d - 1)} := by rfl

/-- When `grsParamExists d` holds, `1 ≤ grsParam d`. -/
theorem one_le_grsParam {d : ℕ} (hd : grsParamExists d) : 1 ≤ grsParam d := by
  rw [grsParam_def]
  have hne : ({s : ℕ | 1 ≤ s ∧ (2 ^ d - 1) ∣ (s * d - 1)} : Set ℕ).Nonempty :=
    grsParamExists_iff.mp hd
  exact (Nat.sInf_mem hne).1

/-- When `grsParamExists d` holds, `2 ^ d - 1` divides `grsParam d * d - 1`. -/
theorem dvd_grsParam_mul_sub_one {d : ℕ} (hd : grsParamExists d) :
    (2 ^ d - 1) ∣ (grsParam d * d - 1) := by
  rw [grsParam_def]
  have hne : ({s : ℕ | 1 ≤ s ∧ (2 ^ d - 1) ∣ (s * d - 1)} : Set ℕ).Nonempty :=
    grsParamExists_iff.mp hd
  exact (Nat.sInf_mem hne).2

/-- Minimality of `grsParam d`: any `s ≥ 1` with `(2 ^ d - 1) ∣ (s * d - 1)` satisfies
`grsParam d ≤ s`. -/
theorem grsParam_le_of_dvd {d s : ℕ} (hs : 1 ≤ s) (hdvd : (2 ^ d - 1) ∣ (s * d - 1)) :
    grsParam d ≤ s := by
  rw [grsParam_def]
  exact Nat.sInf_le ⟨hs, hdvd⟩

/-- **Gunderson–Rödl–Sidorenko bound (Theorem 1)**: for any `d ≥ 2` and `s ≥ 1` with
`(2 ^ d - 1) ∣ (s * d - 1)`,
`ex_d(n, K^{(d)}_{2, …, 2}) = Ω(n ^ (d - (d - s⁻¹) / (2 ^ d - 1)))`. -/
theorem rpow_isBigO_singleTuranNumber_boxHypergraph_grs
    {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) (hdvd : (2 ^ d - 1) ∣ (s * d - 1)) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((d : ℝ) - ((d : ℝ) - (s : ℝ)⁻¹) / ((2 ^ d - 1 : ℕ) : ℝ)))
      =O[Filter.atTop]
      fun n : ℕ ↦ (singleTuranNumber (boxHypergraph d) n : ℝ) := by
  let r := (s * d - 1) / (2 ^ d - 1)
  have hsd_ge : 2 ≤ s * d := by nlinarith
  have hsd_pos : 1 ≤ s * d - 1 := by omega
  have hm_pos : 0 < 2 ^ d - 1 := by
    have : 4 ≤ 2 ^ d := calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
    omega
  have hm_mul : (2 ^ d - 1) * r = s * d - 1 := Nat.mul_div_cancel' hdvd
  have hr : 1 ≤ r := by
    have hle : 2 ^ d - 1 ≤ s * d - 1 := Nat.le_of_dvd hsd_pos hdvd
    exact Nat.div_pos hle hm_pos
  have hcond : d * (s - 1) < (2 ^ d - 1) * r := by
    rw [hm_mul, Nat.mul_sub_left_distrib, mul_one, mul_comm d s]
    have hds : d ≤ s * d := Nat.le_mul_of_pos_left d hs
    omega
  have hs_ne : (s : ℝ) ≠ 0 := by positivity
  have hm_ne : ((2 ^ d - 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hr_cast : (r : ℝ) = ((s : ℝ) * (d : ℝ) - 1) / ((2 ^ d - 1 : ℕ) : ℝ) := by
    have h1 : ((2 ^ d - 1 : ℕ) : ℝ) * (r : ℝ) = (s : ℝ) * (d : ℝ) - 1 := by
      have hnat : ((2 ^ d - 1) * r : ℕ) = s * d - 1 := hm_mul
      have hcast : (((2 ^ d - 1) * r : ℕ) : ℝ) = ((s * d - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ s * d), Nat.cast_mul, Nat.cast_one] at hcast
      exact hcast
    exact eq_div_of_mul_eq hm_ne (by linarith)
  have hexp : (d : ℝ) - (r : ℝ) / (s : ℝ) =
      (d : ℝ) - ((d : ℝ) - (s : ℝ)⁻¹) / ((2 ^ d - 1 : ℕ) : ℝ) := by
    rw [hr_cast]
    field_simp [hs_ne, hm_ne]
  simpa only [hexp] using rpow_isBigO_singleTuranNumber_boxHypergraph hd hr hs hcond

/-- Specialization of the Gunderson–Rödl–Sidorenko bound (Theorem 1) to the minimal
parameter `grsParam d` whenever `grsParamExists d` holds for `d ≥ 2`. -/
theorem rpow_isBigO_singleTuranNumber_boxHypergraph_grsParam_of_exists
    {d : ℕ} (hd : 2 ≤ d) (hex : grsParamExists d) :
    (fun n : ℕ ↦
        (n : ℝ) ^ ((d : ℝ) - ((d : ℝ) - (grsParam d : ℝ)⁻¹) / ((2 ^ d - 1 : ℕ) : ℝ)))
      =O[Filter.atTop]
      fun n : ℕ ↦ (singleTuranNumber (boxHypergraph d) n : ℝ) :=
  rpow_isBigO_singleTuranNumber_boxHypergraph_grs hd (one_le_grsParam hex)
    (dvd_grsParam_mul_sub_one hex)

/-- Specialization of the Gunderson–Rödl–Sidorenko bound (Theorem 1) to the minimal
parameter `grsParam d` whenever `d ≥ 2` and `Nat.Coprime d (2 ^ d - 1)`. -/
theorem rpow_isBigO_singleTuranNumber_boxHypergraph_grsParam
    {d : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime d (2 ^ d - 1)) :
    (fun n : ℕ ↦
        (n : ℝ) ^ ((d : ℝ) - ((d : ℝ) - (grsParam d : ℝ)⁻¹) / ((2 ^ d - 1 : ℕ) : ℝ)))
      =O[Filter.atTop]
      fun n : ℕ ↦ (singleTuranNumber (boxHypergraph d) n : ℝ) :=
  rpow_isBigO_singleTuranNumber_boxHypergraph_grsParam_of_exists hd
    ((grsParamExists_iff_coprime hd).mpr hcop)

private lemma grs_sub_eq_quot_div {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s)
    (hdvd : (2 ^ d - 1) ∣ (s * d - 1)) :
    ((d : ℝ) - (s : ℝ)⁻¹) / ((2 ^ d - 1 : ℕ) : ℝ) =
      (((s * d - 1) / (2 ^ d - 1) : ℕ) : ℝ) / (s : ℝ) := by
  have hm_ne : ((2 ^ d - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 4 ≤ 2 ^ d := calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
    exact Nat.cast_ne_zero.mpr (by omega)
  have hs_ne : (s : ℝ) ≠ 0 := by positivity
  have hm_mul : (((2 ^ d - 1) * ((s * d - 1) / (2 ^ d - 1)) : ℕ) : ℝ) =
      ((s * d - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  rw [Nat.cast_mul, Nat.cast_sub (by nlinarith : 1 ≤ s * d), Nat.cast_mul, Nat.cast_one] at hm_mul
  field_simp [hs_ne, hm_ne]
  linarith

private lemma two_pow_le_mul_ceil_two_pow_sub_one_div {d : ℕ} (hd : 2 ≤ d) :
    2 ^ d ≤ d * ⌈((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ)⌉₊ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlt_real : ((2 ^ d - 1 : ℕ) : ℝ) <
      ((d * ⌈((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ)⌉₊ : ℕ) : ℝ) := by
    rw [Nat.cast_mul, mul_comm]
    exact (div_lt_iff₀ hd_pos).mp (div_lt_ceil_two_pow_sub_one_div hd)
  have hlt_nat : 2 ^ d - 1 < d * ⌈((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ)⌉₊ := by exact_mod_cast hlt_real
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  omega

private lemma grs_quot_pos_and_mul_eq {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s)
    (hdvd : (2 ^ d - 1) ∣ (s * d - 1)) :
    1 ≤ (s * d - 1) / (2 ^ d - 1) ∧
      ((s * d - 1) / (2 ^ d - 1)) * 2 ^ d =
        ((s * d - 1) / (2 ^ d - 1)) * (2 ^ d - 1) + (s * d - 1) / (2 ^ d - 1) ∧
      s * d = ((s * d - 1) / (2 ^ d - 1)) * (2 ^ d - 1) + 1 := by
  have hsd_ge : 2 ≤ s * d := by nlinarith
  have hm_pos : 0 < 2 ^ d - 1 := by
    have : 4 ≤ 2 ^ d := calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
    omega
  have hr_pos : 1 ≤ (s * d - 1) / (2 ^ d - 1) :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hm_pos
  have hm_mul : ((s * d - 1) / (2 ^ d - 1)) * (2 ^ d - 1) = s * d - 1 := by
    rw [mul_comm]
    exact Nat.mul_div_cancel' hdvd
  have h2d_eq : ((s * d - 1) / (2 ^ d - 1)) * 2 ^ d =
      ((s * d - 1) / (2 ^ d - 1)) * (2 ^ d - 1) + (s * d - 1) / (2 ^ d - 1) := by
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    zify [h1]
    ring
  exact ⟨hr_pos, h2d_eq, by omega⟩

private lemma one_le_ceil_two_pow_div {d : ℕ} (hd : 2 ≤ d) :
    1 ≤ ⌈((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ)⌉₊ := by
  have h4 : 4 ≤ 2 ^ d := calc
    4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
  have h1 : 0 < 2 ^ d - 1 := by omega
  exact Nat.ceil_pos.mpr (by positivity)

/-- The ceiling bound (Corollary 1) is always at least as strong as the
Gunderson–Rödl–Sidorenko bound (Theorem 1). -/
theorem ceil_exponent_ge_grs_exponent
    {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) (hdvd : (2 ^ d - 1) ∣ (s * d - 1)) :
    (⌈((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ)⌉₊ : ℝ)⁻¹ ≤
      ((d : ℝ) - (s : ℝ)⁻¹) / ((2 ^ d - 1 : ℕ) : ℝ) := by
  rw [grs_sub_eq_quot_div hd hs hdvd]
  let c := ⌈((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ)⌉₊
  let r := (s * d - 1) / (2 ^ d - 1)
  obtain ⟨hr_pos, h2d_eq, hsd_eq⟩ := grs_quot_pos_and_mul_eq hd hs hdvd
  have hc_pos : 1 ≤ c := one_le_ceil_two_pow_div hd
  have hle_mul : s ≤ r * c := by
    have h2d : 2 ^ d ≤ d * c := two_pow_le_mul_ceil_two_pow_sub_one_div hd
    have hle_d : s * d ≤ (r * c) * d := calc
      s * d = r * (2 ^ d - 1) + 1 := hsd_eq
      _ ≤ r * (2 ^ d - 1) + r := by omega
      _ = r * 2 ^ d := h2d_eq.symm
      _ ≤ r * (d * c) := Nat.mul_le_mul_left r h2d
      _ = (r * c) * d := by ring
    exact Nat.le_of_mul_le_mul_right hle_d (by omega)
  have hle_real : (s : ℝ) ≤ (r : ℝ) * (c : ℝ) := by exact_mod_cast hle_mul
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity : (0 : ℝ) < c) (by positivity : (0 : ℝ) < s),
    one_mul]
  exact hle_real

/-- When `d ≥ 2` is not a power of `2`, the ceiling bound (Corollary 1) strictly improves upon
every Gunderson–Rödl–Sidorenko bound (Theorem 1). -/
theorem ceil_exponent_lt_grs_exponent_of_not_two_pow
    {d s : ℕ} (hd : 2 ≤ d) (hnot : ¬ ∃ k : ℕ, d = 2 ^ k) (hs : 1 ≤ s)
    (hdvd : (2 ^ d - 1) ∣ (s * d - 1)) :
    (⌈((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ)⌉₊ : ℝ)⁻¹ <
      ((d : ℝ) - (s : ℝ)⁻¹) / ((2 ^ d - 1 : ℕ) : ℝ) := by
  rw [grs_sub_eq_quot_div hd hs hdvd]
  let c := ⌈((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ)⌉₊
  let r := (s * d - 1) / (2 ^ d - 1)
  obtain ⟨hr_pos, h2d_eq, hsd_eq⟩ := grs_quot_pos_and_mul_eq hd hs hdvd
  have hc_pos : 1 ≤ c := one_le_ceil_two_pow_div hd
  have hnot_dvd : ¬ d ∣ 2 ^ d := by
    intro hdiv
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
    exact hnot ⟨k, hk⟩
  have h2d_lt : 2 ^ d < d * c :=
    lt_of_le_of_ne (two_pow_le_mul_ceil_two_pow_sub_one_div hd) fun heq ↦
      hnot_dvd ⟨c, heq⟩
  have hlt_mul : s < r * c := by
    have hlt_d : s * d < (r * c) * d := calc
      s * d = r * (2 ^ d - 1) + 1 := hsd_eq
      _ ≤ r * (2 ^ d - 1) + r := by omega
      _ = r * 2 ^ d := h2d_eq.symm
      _ < r * (d * c) := Nat.mul_lt_mul_of_pos_left h2d_lt hr_pos
      _ = (r * c) * d := by ring
    exact Nat.lt_of_mul_lt_mul_right hlt_d
  have hlt_real : (s : ℝ) < (r : ℝ) * (c : ℝ) := by exact_mod_cast hlt_mul
  rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity : (0 : ℝ) < c) (by positivity : (0 : ℝ) < s),
    one_mul]
  exact hlt_real

/-- When `d = 2 ^ k` with `k ≥ 1`, `grsParam d = 2 ^ (2 ^ k - k)` and the ceiling bound
(Corollary 1) matches the Gunderson–Rödl–Sidorenko bound (Theorem 1) with equality. -/
theorem ceil_exponent_eq_grs_exponent_of_two_pow
    {d k : ℕ} (hk : 1 ≤ k) (hd : d = 2 ^ k) :
    grsParam d = 2 ^ (2 ^ k - k) ∧
      (⌈((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ)⌉₊ : ℝ)⁻¹ =
        ((d : ℝ) - (grsParam d : ℝ)⁻¹) / ((2 ^ d - 1 : ℕ) : ℝ) := by
  subst hd
  let s₀ := 2 ^ (2 ^ k - k)
  have hk_le : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
  have hs₀_mul : s₀ * 2 ^ k = 2 ^ (2 ^ k) := by
    dsimp only [s₀]
    rw [← pow_add, Nat.sub_add_cancel hk_le]
  have hdvd₀ : (2 ^ (2 ^ k) - 1) ∣ (s₀ * 2 ^ k - 1) := by
    rw [hs₀_mul]
  have hle : grsParam (2 ^ k) ≤ s₀ := grsParam_le_of_dvd Nat.one_le_two_pow hdvd₀
  have hex : grsParamExists (2 ^ k) := grsParamExists_of_two_pow hk
  have hge : s₀ ≤ grsParam (2 ^ k) := by
    have hd_pos : 2 ≤ 2 ^ k := calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have h1 : 1 ≤ grsParam (2 ^ k) := one_le_grsParam hex
    have hmul_pos : 0 < grsParam (2 ^ k) * 2 ^ k - 1 := by
      have : 2 ≤ grsParam (2 ^ k) * 2 ^ k := by nlinarith
      omega
    have hdvd_le : 2 ^ (2 ^ k) - 1 ≤ grsParam (2 ^ k) * 2 ^ k - 1 :=
      Nat.le_of_dvd hmul_pos (dvd_grsParam_mul_sub_one hex)
    have hpow_le : s₀ * 2 ^ k ≤ grsParam (2 ^ k) * 2 ^ k := by
      rw [hs₀_mul]
      have : 1 ≤ 2 ^ (2 ^ k) := Nat.one_le_two_pow
      omega
    exact Nat.le_of_mul_le_mul_right hpow_le (by positivity)
  have hgrs_eq : grsParam (2 ^ k) = s₀ := le_antisymm hle hge
  refine ⟨hgrs_eq, ?_⟩
  rw [hgrs_eq]
  have hd_ge2 : 2 ≤ 2 ^ k := calc
    2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hd_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hm_cast : ((2 ^ (2 ^ k) - 1 : ℕ) : ℝ) = (s₀ : ℝ) * ((2 ^ k : ℕ) : ℝ) - 1 := by
    rw [← hs₀_mul, Nat.cast_sub (by
      have : 1 ≤ s₀ := Nat.one_le_two_pow
      nlinarith), Nat.cast_mul, Nat.cast_one]
  have hceil : ⌈((2 ^ (2 ^ k) - 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)⌉₊ = s₀ := by
    have hle_c : ⌈((2 ^ (2 ^ k) - 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)⌉₊ ≤ s₀ := by
      refine Nat.ceil_le.mpr ?_
      rw [hm_cast, sub_div, mul_div_cancel_right₀ _ hd_pos.ne']
      have : 0 ≤ 1 / ((2 ^ k : ℕ) : ℝ) := by positivity
      linarith
    have hge_c : s₀ ≤ ⌈((2 ^ (2 ^ k) - 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)⌉₊ := by
      have hs₀1 : 1 ≤ s₀ := Nat.one_le_two_pow
      have hlt_c : s₀ - 1 < ⌈((2 ^ (2 ^ k) - 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)⌉₊ := by
        refine Nat.lt_ceil.mpr ?_
        rw [Nat.cast_sub hs₀1, Nat.cast_one, hm_cast, sub_div, mul_div_cancel_right₀ _ hd_pos.ne']
        have hinv_lt : 1 / ((2 ^ k : ℕ) : ℝ) < 1 := by
          rw [div_lt_one hd_pos]
          exact_mod_cast (by omega : 1 < 2 ^ k)
        linarith
      omega
    exact le_antisymm hle_c hge_c
  rw [hceil, hm_cast]
  have hs₀_ne : (s₀ : ℝ) ≠ 0 := by positivity
  have hm_ne : (s₀ : ℝ) * ((2 ^ k : ℕ) : ℝ) - 1 ≠ 0 := by
    have : 2 ≤ (s₀ : ℝ) * ((2 ^ k : ℕ) : ℝ) := by
      have h1 : 1 ≤ s₀ := Nat.one_le_two_pow
      exact_mod_cast (by nlinarith : 2 ≤ s₀ * 2 ^ k)
    linarith
  field_simp [hs₀_ne, hm_ne]

end GundersonRodlSidorenko

end Papers.arxiv_2011_09024
