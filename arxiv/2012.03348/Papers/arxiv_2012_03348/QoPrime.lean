module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tudor Giurgica-Tiron, Iordanis Kerenidis,
   Farrokh Labib, Anupam Prakash, William Zeng, "Low depth algorithms for quantum amplitude
   estimation", arXiv:2012.03348, https://arxiv.org/abs/2012.03348, DOI:
   https://doi.org/10.22331/q-2022-06-27-745. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ChineseRemainder
public import Papers.arxiv_2012_03348.Chernoff
public import Papers.arxiv_2012_03348.QuantumAmplitude
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QoPrime: Number-Theoretic Amplitude Estimation Algorithm (Section 3.1–3.2, 3.4)

Formalizes the core correctness theorems and noise analysis of the QoPrime algorithm from
Section 3 (`main.tex:464–676, 733–748`) of `arXiv:2012.03348`:

- **Theorem 3.1 (`crt`, `main.tex:468–483`)**: Chinese Remainder Theorem reconstruction
  (`crtReconstruct`, `crt_spec`, `crt_mod_eq`, `crt_unique`) and integer shift equivariance
  (`crt_int_modEq`, `crt_shift_equivariance`).
- **Trigonometric inversion (`main.tex:562–569`)**: exact identity `arccos_sqrt_cos_sq_mod` and
  uniform Lipschitz inversion bound `qoprime_arccos_est_error_lt` (proving strict error `< 0.25`
  for every `Nᵢ ≥ 1` whenever `|p̂ - p| < 1 / (10 Nᵢ)`).
- **Lemma 3.9 (`lem:two`, `main.tex:744–748`)** and **Lemma 3.4 (`lem:one`, `main.tex:609–626`)**:
  noisy (`qoprime_noisy_estimate_prob_bound`) and noiseless
  (`qoprime_noiseless_estimate_prob_bound`) sample-complexity guarantees (`m ≥ 100 c Nᵢ² e^{2 γ d}`)
  yielding strict `< 0.25` error with probability at least `1 - 2 e^{-c}`.
- **Proposition 3.5 (`p2`, `main.tex:632–634`)** and **Proposition 3.6 (`p3`, `main.tex:649–651`)**:
  Hadamard-basis parity gap (`hadamard_parity_prob_gap`), interior branch
  (`qoprime_branch_in_interval`), shifted-remainder inclusion
  (`shifted_remainder_mem_good_interval`), and exterior branch (`qoprime_branch_out_interval`).
- **Theorem 3.7 (QoPrime Main Theorem, `main.tex:657–676`)**: fractional-part alignment
  (`fractional_interval_intersection_nonempty`), deterministic CRT reconstruction under strict
  `< 0.25` group errors (`crt_fractional_reconstruction_exact`, achieving error `< π / (4 N) ≤ ε`),
  probabilistic union bound (`qoprime_main_theorem`), counterexamples to the non-strict `≤ 0.25`
  boundary (`qoprime_non_strict_quarter_counterexample`) and `0 ↔ N` wrap-around
  (`qoprime_boundary_wraparound_counterexample`), and an unconditional concrete non-vacuity witness
  (`qoprime_nonvacuity_witness`).
-/

public section

namespace Papers.arxiv_2012_03348

open Finset Function
open scoped ENNReal

/-! ### 1. Theorem 3.1: Chinese Remainder Theorem (`crt`, `main.tex:468–483`) -/

/-- Chinese Remainder Theorem reconstruction returning the unique `M < ∏ i, a i` satisfying
`M ≡ b i [MOD a i]` for pairwise coprime positive moduli `a : Fin k → ℕ` (`main.tex:468–483`). -/
def crtReconstruct {k : ℕ} (a : Fin k → ℕ) (ha_pos : ∀ i, a i ≠ 0)
    (hcop : Pairwise (Nat.Coprime on a)) (b : Fin k → ℕ) : ℕ :=
  (Nat.chineseRemainderOfFinset b a Finset.univ
    (fun i _ ↦ ha_pos i) (fun _ _ _ _ h ↦ hcop h)).1

/-- **Theorem 3.1 (`crt`, `main.tex:468–483`)**: `crtReconstruct` produces an integer
`M < ∏ i, a i` satisfying `M ≡ b i [MOD a i]` for all `i : Fin k`. -/
theorem crt_spec {k : ℕ} (a : Fin k → ℕ) (ha_pos : ∀ i, a i ≠ 0)
    (hcop : Pairwise (Nat.Coprime on a)) (b : Fin k → ℕ) :
    crtReconstruct a ha_pos hcop b < ∏ i : Fin k, a i ∧
      ∀ i : Fin k, crtReconstruct a ha_pos hcop b ≡ b i [MOD a i] := by
  refine ⟨Nat.chineseRemainderOfFinset_lt_prod (t := Finset.univ)
    (a := b) (s := a) (fun i _ ↦ ha_pos i) (fun _ _ _ _ h ↦ hcop h), fun i ↦ ?_⟩
  exact (Nat.chineseRemainderOfFinset b a Finset.univ
    (fun i _ ↦ ha_pos i) (fun _ _ _ _ h ↦ hcop h)).2 i (Finset.mem_univ i)

/-- When each residue satisfies `b i < a i`, `crtReconstruct ... % a i = b i`. -/
theorem crt_mod_eq {k : ℕ} (a : Fin k → ℕ) (ha_pos : ∀ i, a i ≠ 0)
    (hcop : Pairwise (Nat.Coprime on a)) (b : Fin k → ℕ) (hb : ∀ i, b i < a i) (i : Fin k) :
    crtReconstruct a ha_pos hcop b % a i = b i := by
  have hmod := (crt_spec a ha_pos hcop b).2 i
  rw [Nat.ModEq, Nat.mod_eq_of_lt (hb i)] at hmod
  exact hmod

/-- Integer Chinese Remainder uniqueness: if `x ≡ y [ZMOD a i]` for all `i` with pairwise coprime
moduli `a i`, then `x ≡ y [ZMOD ∏ i, a i]`. -/
theorem crt_int_modEq {k : ℕ} (a : Fin k → ℕ) (hcop : Pairwise (Nat.Coprime on a))
    {x y : ℤ} (h : ∀ i : Fin k, x ≡ y [ZMOD (a i : ℤ)]) :
    x ≡ y [ZMOD ((∏ i : Fin k, a i : ℕ) : ℤ)] := by
  rw [Int.modEq_iff_dvd]
  have hcopZ : Pairwise (IsCoprime on fun i : Fin k ↦ (a i : ℤ)) := fun i j hij ↦
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Nat.Coprime] using hcop hij)
  have hdvd : ∀ i : Fin k, (a i : ℤ) ∣ y - x := fun i ↦ (Int.modEq_iff_dvd.mp (h i))
  simpa [Nat.cast_prod] using Fintype.prod_dvd_of_coprime hcopZ hdvd

/-- Uniqueness of CRT reconstruction in `[0, ∏ i, a i)`. -/
theorem crt_unique {k : ℕ} (a : Fin k → ℕ) (ha_pos : ∀ i, a i ≠ 0)
    (hcop : Pairwise (Nat.Coprime on a)) (b : Fin k → ℕ) {m : ℕ}
    (hm_lt : m < ∏ i : Fin k, a i) (hm : ∀ i : Fin k, m ≡ b i [MOD a i]) :
    m = crtReconstruct a ha_pos hcop b := by
  have hspec := crt_spec a ha_pos hcop b
  have hmodZ : (m : ℤ) ≡ (crtReconstruct a ha_pos hcop b : ℤ)
      [ZMOD ((∏ i : Fin k, a i : ℕ) : ℤ)] := by
    refine crt_int_modEq a hcop fun i ↦ ?_
    exact Int.natCast_modEq_iff.mpr ((hm i).trans (hspec.2 i).symm)
  have hmodN : m ≡ crtReconstruct a ha_pos hcop b [MOD ∏ i : Fin k, a i] :=
    Int.natCast_modEq_iff.mp hmodZ
  rw [Nat.ModEq, Nat.mod_eq_of_lt hm_lt, Nat.mod_eq_of_lt hspec.1] at hmodN
  exact hmodN

/-- **CRT shift equivariance (`main.tex:663`)**: if every residue `M i` satisfies
`M i ≡ m + shift [ZMOD a i]`, then `crtReconstruct a _ _ M ≡ m + shift [ZMOD ∏ i, a i]`. -/
theorem crt_shift_equivariance {k : ℕ} (a : Fin k → ℕ) (ha_pos : ∀ i, a i ≠ 0)
    (hcop : Pairwise (Nat.Coprime on a)) (M : Fin k → ℕ) (m shift : ℤ)
    (h : ∀ i : Fin k, (M i : ℤ) ≡ m + shift [ZMOD (a i : ℤ)]) :
    (crtReconstruct a ha_pos hcop M : ℤ) ≡ m + shift [ZMOD ((∏ i : Fin k, a i : ℕ) : ℤ)] := by
  have hspec := crt_spec a ha_pos hcop M
  refine crt_int_modEq a hcop fun i ↦ ?_
  exact (Int.natCast_modEq_iff.mpr (hspec.2 i)).trans (h i)

/-! ### 2. Trigonometric Inversion & Lemmas 3.4 / 3.9 (`lem:one`, `lem:two`) -/

/-- QoPrime Step 5 / Step 12 estimator `l̂ = (2 Nᵢ / π) arccos(√p̂)` (`main.tex:558, 583, 639`). -/
noncomputable def qoprimeArccosEst (Ni : ℕ) (pHat : ℝ) : ℝ :=
  (2 * (Ni : ℝ) / Real.pi) * Real.arccos (Real.sqrt pHat)

/-- De-noised probability estimate under depolarizing noise rate `γ ≥ 0` at circuit depth `d`:
inverts `p_noisy = 1/2 + e^{-γ d} (p_clean - 1/2)` and clamps to `[0, 1]` (`main.tex:737`). -/
noncomputable def qoprimeDenoisedProb (γ d pHat : ℝ) : ℝ :=
  max 0 (min 1 (1 / 2 + Real.exp (γ * d) * (pHat - 1 / 2)))

/-- At zero noise (`γ = 0`), `qoprimeDenoisedProb 0 d pHat = pHat` for all `pHat ∈ [0, 1]`. -/
theorem qoprimeDenoisedProb_zero (d : ℝ) {pHat : ℝ} (hp0 : 0 ≤ pHat) (hp1 : pHat ≤ 1) :
    qoprimeDenoisedProb 0 d pHat = pHat := by
  unfold qoprimeDenoisedProb
  simp only [zero_mul, Real.exp_zero, one_mul]
  have h1 : 1 / 2 + (pHat - 1 / 2) = pHat := by ring
  rw [h1, min_eq_right hp1, max_eq_right hp0]

/-- `qoprimeDenoisedProb γ d pHat` always lies in `[0, 1]`. -/
theorem qoprimeDenoisedProb_mem_Icc (γ d pHat : ℝ) :
    0 ≤ qoprimeDenoisedProb γ d pHat ∧ qoprimeDenoisedProb γ d pHat ≤ 1 := by
  unfold qoprimeDenoisedProb
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Error amplification bound for `qoprimeDenoisedProb`: clamping to `[0, 1]` is 1-Lipschitz, so
`|p̂_clean - p_clean| ≤ e^{γ d} |p̂_noisy - p_noisy|`. -/
theorem abs_qoprimeDenoisedProb_sub_le (γ d pHat : ℝ) {pClean : ℝ}
    (hp0 : 0 ≤ pClean) (hp1 : pClean ≤ 1) :
    |qoprimeDenoisedProb γ d pHat - pClean| ≤
      Real.exp (γ * d) * |pHat - (1 / 2 + Real.exp (-(γ * d)) * (pClean - 1 / 2))| := by
  set y : ℝ := 1 / 2 + Real.exp (γ * d) * (pHat - 1 / 2)
  have hclamp : |max 0 (min 1 y) - pClean| ≤ |y - pClean| := by
    rw [abs_le]
    have hy_abs := le_abs_self (y - pClean)
    have hny_abs := neg_le_abs (y - pClean)
    constructor
    · by_cases h1 : y ≤ 1
      · rw [min_eq_right h1]
        by_cases h0 : 0 ≤ y
        · rw [max_eq_right h0]; linarith
        · rw [max_eq_left (le_of_not_ge h0)]; linarith
      · rw [min_eq_left (le_of_not_ge h1), max_eq_right zero_le_one]
        linarith [abs_nonneg (y - pClean)]
    · by_cases h1 : y ≤ 1
      · rw [min_eq_right h1]
        by_cases h0 : 0 ≤ y
        · rw [max_eq_right h0]; linarith
        · rw [max_eq_left (le_of_not_ge h0)]; linarith [abs_nonneg (y - pClean)]
      · rw [min_eq_left (le_of_not_ge h1), max_eq_right zero_le_one]
        linarith
  have hlin : y - pClean =
      Real.exp (γ * d) * (pHat - (1 / 2 + Real.exp (-(γ * d)) * (pClean - 1 / 2))) := by
    dsimp only [y]
    have hexp : Real.exp (γ * d) * Real.exp (-(γ * d)) = 1 := by
      rw [← Real.exp_add]; simp
    linear_combination (pClean - 1 / 2) * hexp
  refine hclamp.trans_eq ?_
  rw [hlin, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- Target signed remainder `(-1)^t l mod Nᵢ` on `[0, Nᵢ]`: equals `l` for even `t` and
`Nᵢ - l` for odd `t` (`main.tex:562–569`). -/
def qoprimeTargetSignedRem (Ni : ℕ) (t : ℤ) (l : ℝ) : ℝ :=
  if Even t then l else (Ni : ℝ) - l

private lemma cos_sq_qoprime_angle (Ni : ℕ) (hNi : 1 ≤ Ni) (t : ℤ) (l : ℝ) :
    Real.cos (((t : ℝ) * (Ni : ℝ) + l) * Real.pi / (2 * (Ni : ℝ))) ^ 2 =
      Real.cos (qoprimeTargetSignedRem Ni t l * Real.pi / (2 * (Ni : ℝ))) ^ 2 := by
  have hNi_ne : (Ni : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsplit : ((t : ℝ) * (Ni : ℝ) + l) * Real.pi / (2 * (Ni : ℝ)) =
      (t : ℝ) * (Real.pi / 2) + l * Real.pi / (2 * (Ni : ℝ)) := by
    field_simp
  rw [hsplit]
  by_cases ht : Even t
  · rcases ht with ⟨k, rfl⟩
    have harg : (((k + k : ℤ) : ℝ) * (Real.pi / 2) + l * Real.pi / (2 * (Ni : ℝ))) =
        l * Real.pi / (2 * (Ni : ℝ)) + (k : ℝ) * Real.pi := by
      push_cast; ring
    rw [harg, Real.cos_add_int_mul_pi, mul_pow, ← sq_abs ((-1 : ℝ) ^ k), abs_zpow, abs_neg,
      abs_one, one_zpow, one_pow, one_mul]
    have hev : Even (k + k) := ⟨k, rfl⟩
    simp [qoprimeTargetSignedRem, hev]
  · have hodd : Odd t := Int.not_even_iff_odd.mp ht
    rcases hodd with ⟨k, rfl⟩
    have harg1 : (((2 * k + 1 : ℤ) : ℝ) * (Real.pi / 2) + l * Real.pi / (2 * (Ni : ℝ))) =
        (l * Real.pi / (2 * (Ni : ℝ)) + Real.pi / 2) + (k : ℝ) * Real.pi := by
      push_cast; ring
    rw [harg1, Real.cos_add_int_mul_pi, mul_pow, ← sq_abs ((-1 : ℝ) ^ k), abs_zpow, abs_neg,
      abs_one, one_zpow, one_pow, one_mul, Real.cos_add_pi_div_two, neg_sq]
    have hnot_even : ¬ Even (2 * k + 1) := Int.not_even_iff_odd.mpr ⟨k, rfl⟩
    simp only [qoprimeTargetSignedRem, hnot_even, ↓reduceIte]
    have harg2 : ((Ni : ℝ) - l) * Real.pi / (2 * (Ni : ℝ)) =
        Real.pi / 2 - l * Real.pi / (2 * (Ni : ℝ)) := by
      field_simp
    rw [harg2, Real.cos_pi_div_two_sub]

/-- **Exact noiseless QoPrime inversion (`main.tex:562–569`)**:
For `Nᵢ ≥ 1`, `t : ℤ`, and `l ∈ [0, Nᵢ]`, evaluating `qoprimeArccosEst` on the exact Bernoulli
probability `p = cos²((t Nᵢ + l) π / (2 Nᵢ))` recovers `l` when `t` is even and `Nᵢ - l` when
`t` is odd. -/
theorem arccos_sqrt_cos_sq_mod {Ni : ℕ} (hNi : 1 ≤ Ni) (t : ℤ) {l : ℝ}
    (hl0 : 0 ≤ l) (hl1 : l ≤ (Ni : ℝ)) :
    qoprimeArccosEst Ni
        (Real.cos (((t : ℝ) * (Ni : ℝ) + l) * Real.pi / (2 * (Ni : ℝ))) ^ 2) =
      qoprimeTargetSignedRem Ni t l := by
  rw [cos_sq_qoprime_angle Ni hNi t l]
  set r : ℝ := qoprimeTargetSignedRem Ni t l
  have hr0 : 0 ≤ r := by
    dsimp only [r, qoprimeTargetSignedRem]; split_ifs <;> linarith
  have hr1 : r ≤ (Ni : ℝ) := by
    dsimp only [r, qoprimeTargetSignedRem]; split_ifs <;> linarith
  have hNi_pos : (0 : ℝ) < (Ni : ℝ) := Nat.cast_pos.mpr (by omega)
  have hφ0 : 0 ≤ r * Real.pi / (2 * (Ni : ℝ)) := by positivity
  have hφ1 : r * Real.pi / (2 * (Ni : ℝ)) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]
  have hcos_nn : 0 ≤ Real.cos (r * Real.pi / (2 * (Ni : ℝ))) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ1⟩
  unfold qoprimeArccosEst
  rw [Real.sqrt_sq hcos_nn, Real.arccos_cos hφ0 (by linarith [Real.pi_pos])]
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hNi_ne : (Ni : ℝ) ≠ 0 := ne_of_gt hNi_pos
  field_simp

private lemma sin_lower_five_pi_div_48 : (265 : ℝ) / 864 < Real.sin (5 * Real.pi / 48) := by
  have hgt := Real.sin_gt_sub_cube (x := 5 * Real.pi / 48) (by positivity)
  have hlo : (5 : ℝ) / 16 < 5 * Real.pi / 48 := by linarith [Real.pi_gt_three]
  have hhi : 5 * Real.pi / 48 < 1 / 3 := by linarith [Real.pi_lt_d2]
  have hcub : (5 * Real.pi / 48) ^ 2 < 1 / 9 := by nlinarith
  have hfac : (5 * Real.pi / 48) * (1 - 1 / 54) <
      (5 * Real.pi / 48) - (5 * Real.pi / 48) ^ 3 / 6 := by
    nlinarith [Real.pi_pos]
  nlinarith

private lemma sin_lower_pi_div_eight_N {Ni : ℕ} (hNi : 1 ≤ Ni) :
    73 / (200 * (Ni : ℝ)) < Real.sin (Real.pi / (8 * (Ni : ℝ))) := by
  have hNi_ge1 : (1 : ℝ) ≤ (Ni : ℝ) := Nat.one_le_cast.mpr hNi
  have hNi_pos : (0 : ℝ) < (Ni : ℝ) := by linarith
  set x : ℝ := Real.pi / (8 * (Ni : ℝ))
  have hx_pos : 0 < x := by positivity
  have hgt := Real.sin_gt_sub_cube hx_pos
  have hx_lo : 3 / (8 * (Ni : ℝ)) < x :=
    div_lt_div_of_pos_right Real.pi_gt_three (by positivity)
  have hx_hi : x < 2 / 5 := by
    have h1 : Real.pi / (8 * (Ni : ℝ)) ≤ Real.pi / 8 :=
      div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) (by linarith)
    linarith [Real.pi_lt_d2]
  have hx_sq : x ^ 2 < 4 / 25 := by nlinarith
  have hfac : x * (73 / 75) < x - x ^ 3 / 6 := by nlinarith
  have hfinal : 73 / (200 * (Ni : ℝ)) < x * (73 / 75) := by
    have hmul := mul_lt_mul_of_pos_right hx_lo (by norm_num : (0 : ℝ) < 73 / 75)
    have heq : 3 / (8 * (Ni : ℝ)) * (73 / 75) = 73 / (200 * (Ni : ℝ)) := by field_simp; ring
    linarith
  linarith

private lemma cos_sq_sub_cos_sq_gt_inv_ten {Ni : ℕ} (hNi : 1 ≤ Ni) {a b : ℝ}
    (hdiff : b - a = Real.pi / (8 * (Ni : ℝ)))
    (hsum_lo : 5 * Real.pi / 48 ≤ a + b) (hsum_hi : a + b ≤ 43 * Real.pi / 48) :
    1 / (10 * (Ni : ℝ)) < Real.cos a ^ 2 - Real.cos b ^ 2 := by
  have hNi_pos : (0 : ℝ) < (Ni : ℝ) := Nat.cast_pos.mpr (by omega)
  have hid : Real.cos a ^ 2 - Real.cos b ^ 2 = Real.sin (b - a) * Real.sin (a + b) := by
    have h1 := Real.sin_sub b a
    have h2 := Real.sin_add a b
    have hs1 := Real.cos_sq_add_sin_sq a
    have hs2 := Real.cos_sq_add_sin_sq b
    rw [h1, h2]
    linear_combination -Real.cos a ^ 2 * hs2 + Real.cos b ^ 2 * hs1
  rw [hid, hdiff]
  have hsin1 := sin_lower_pi_div_eight_N hNi
  have hsin2 : (265 : ℝ) / 864 < Real.sin (a + b) := by
    by_cases hmid : a + b ≤ Real.pi / 2
    · have hmono : Real.sin (5 * Real.pi / 48) ≤ Real.sin (a + b) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hmid hsum_lo
      linarith [sin_lower_five_pi_div_48]
    · push Not at hmid
      have hsym : Real.sin (a + b) = Real.sin (Real.pi - (a + b)) := (Real.sin_pi_sub _).symm
      rw [hsym]
      have hmono : Real.sin (5 * Real.pi / 48) ≤ Real.sin (Real.pi - (a + b)) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
          (by linarith)
      linarith [sin_lower_five_pi_div_48]
  have hprod : (73 / (200 * (Ni : ℝ))) * (265 / 864) <
      Real.sin (Real.pi / (8 * (Ni : ℝ))) * Real.sin (a + b) :=
    mul_lt_mul'' hsin1 hsin2 (by positivity) (by positivity)
  have hconst : 1 / (10 * (Ni : ℝ)) < (73 / (200 * (Ni : ℝ))) * (265 / 864) := by
    have h1 : (73 / (200 * (Ni : ℝ))) * (265 / 864) = 19345 / (172800 * (Ni : ℝ)) := by
      field_simp; ring
    rw [h1, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith

/-- Uniform deterministic inversion bound for `qoprimeArccosEst`:
for EVERY `Nᵢ ≥ 1`, `u ∈ [1/6, 5/6]`, and `p̂ ∈ [0, 1]`, if `|p̂ - cos²(u π / 2)| < 1 / (10 Nᵢ)`
then `|qoprimeArccosEst Nᵢ p̂ - Nᵢ u| < 1 / 4` (strict inequality `< 0.25`). -/
theorem qoprime_arccos_est_error_lt {Ni : ℕ} (hNi : 1 ≤ Ni) {u pHat : ℝ}
    (hu0 : 1 / 6 ≤ u) (hu1 : u ≤ 5 / 6) (hp0 : 0 ≤ pHat) (hp1 : pHat ≤ 1)
    (herr : |pHat - Real.cos (u * Real.pi / 2) ^ 2| < 1 / (10 * (Ni : ℝ))) :
    |qoprimeArccosEst Ni pHat - (Ni : ℝ) * u| < 1 / 4 := by
  have hNi_pos : (0 : ℝ) < (Ni : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNi_ge1 : (1 : ℝ) ≤ (Ni : ℝ) := Nat.one_le_cast.mpr hNi
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hcoef_pos : 0 < 2 * (Ni : ℝ) / Real.pi := by positivity
  have hsqrt_ge0 : 0 ≤ Real.sqrt pHat := Real.sqrt_nonneg _
  have hsqrt_le1 : Real.sqrt pHat ≤ 1 := (Real.sqrt_le_sqrt hp1).trans_eq Real.sqrt_one
  have harc_le : Real.arccos (Real.sqrt pHat) ≤ Real.pi / 2 :=
    Real.arccos_le_pi_div_two.mpr hsqrt_ge0
  have harc_ge : 0 ≤ Real.arccos (Real.sqrt pHat) := Real.arccos_nonneg _
  have hest_le : qoprimeArccosEst Ni pHat ≤ (Ni : ℝ) := by
    unfold qoprimeArccosEst
    have h1 := mul_le_mul_of_nonneg_left harc_le (le_of_lt hcoef_pos)
    have h2 : (2 * (Ni : ℝ) / Real.pi) * (Real.pi / 2) = (Ni : ℝ) := by field_simp
    linarith
  have hest_ge : 0 ≤ qoprimeArccosEst Ni pHat := by
    unfold qoprimeArccosEst; positivity
  rw [abs_lt]
  constructor
  · by_cases hlow : (Ni : ℝ) * u - 1 / 4 < 0
    · linarith
    · push Not at hlow
      set a : ℝ := (u - 1 / (4 * (Ni : ℝ))) * Real.pi / 2
      set b : ℝ := u * Real.pi / 2
      have ha_nn : 0 ≤ a := by
        dsimp only [a]
        have hu_sub : 0 ≤ u - 1 / (4 * (Ni : ℝ)) := by
          have : 1 / (4 * (Ni : ℝ)) ≤ u := by
            rw [div_le_iff₀ (by positivity)]; linarith
          linarith
        positivity
      have hb_le : b ≤ Real.pi / 2 := by
        dsimp only [b]; nlinarith
      have ha_le : a ≤ Real.pi / 2 := by
        have hab : a < b := by
          dsimp only [a, b]
          have : 0 < 1 / (4 * (Ni : ℝ)) := by positivity
          nlinarith
        linarith
      have hdiff : b - a = Real.pi / (8 * (Ni : ℝ)) := by
        dsimp only [a, b]; field_simp; ring
      have hsum_lo : 5 * Real.pi / 48 ≤ a + b := by
        have hsum_eq : a + b = u * Real.pi - Real.pi / (8 * (Ni : ℝ)) := by
          dsimp only [a, b]; field_simp; ring
        rw [hsum_eq]
        by_cases hNi1 : Ni = 1
        · subst hNi1
          have hu_ge : 1 / 4 ≤ u := by norm_num at hlow; linarith
          nlinarith
        · have hNi2 : (2 : ℝ) ≤ (Ni : ℝ) := by exact_mod_cast (show 2 ≤ Ni by omega)
          have hfrac : Real.pi / (8 * (Ni : ℝ)) ≤ Real.pi / 16 :=
            div_le_div_of_nonneg_left (le_of_lt hpi_pos) (by norm_num) (by linarith)
          nlinarith
      have hsum_hi : a + b ≤ 43 * Real.pi / 48 := by
        have hsum_eq : a + b = u * Real.pi - Real.pi / (8 * (Ni : ℝ)) := by
          dsimp only [a, b]; field_simp; ring
        rw [hsum_eq]
        have : 0 < Real.pi / (8 * (Ni : ℝ)) := by positivity
        nlinarith
      have hgap := cos_sq_sub_cos_sq_gt_inv_ten hNi hdiff hsum_lo hsum_hi
      have hp_lt : pHat < Real.cos a ^ 2 := by
        have := (abs_lt.mp herr).2
        dsimp only [b] at hgap; linarith
      have hcos_a_nn : 0 ≤ Real.cos a := Real.cos_nonneg_of_mem_Icc ⟨by linarith, ha_le⟩
      have hcos_a_pos : 0 < Real.cos a := lt_of_le_of_ne hcos_a_nn (fun h0 ↦ by
        rw [← h0, zero_pow (by norm_num)] at hp_lt; linarith)
      have hsq_lt : Real.sqrt pHat < Real.cos a := by
        rw [Real.sqrt_lt' hcos_a_pos]
        exact hp_lt
      have harc_gt : a < Real.arccos (Real.sqrt pHat) := by
        have h1 := Real.arccos_lt_arccos (by linarith) hsq_lt (Real.cos_le_one a)
        rwa [Real.arccos_cos ha_nn (by linarith)] at h1
      have hmul := mul_lt_mul_of_pos_left harc_gt hcoef_pos
      have hlhs : (2 * (Ni : ℝ) / Real.pi) * a = (Ni : ℝ) * u - 1 / 4 := by
        dsimp only [a]; field_simp
      unfold qoprimeArccosEst
      linarith
  · by_cases hhi : (Ni : ℝ) < (Ni : ℝ) * u + 1 / 4
    · linarith
    · push Not at hhi
      set a : ℝ := u * Real.pi / 2
      set b : ℝ := (u + 1 / (4 * (Ni : ℝ))) * Real.pi / 2
      have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
      have hb_le : b ≤ Real.pi / 2 := by
        dsimp only [b]
        have hu_add : u + 1 / (4 * (Ni : ℝ)) ≤ 1 := by
          have : 1 / (4 * (Ni : ℝ)) ≤ 1 - u := by
            rw [div_le_iff₀ (by positivity)]; linarith
          linarith
        nlinarith
      have hb_nn : 0 ≤ b := by dsimp only [b]; positivity
      have hdiff : b - a = Real.pi / (8 * (Ni : ℝ)) := by
        dsimp only [a, b]; field_simp; ring
      have hsum_lo : 5 * Real.pi / 48 ≤ a + b := by
        have hsum_eq : a + b = u * Real.pi + Real.pi / (8 * (Ni : ℝ)) := by
          dsimp only [a, b]; field_simp; ring
        rw [hsum_eq]
        have : 0 < Real.pi / (8 * (Ni : ℝ)) := by positivity
        nlinarith
      have hsum_hi : a + b ≤ 43 * Real.pi / 48 := by
        have hsum_eq : a + b = u * Real.pi + Real.pi / (8 * (Ni : ℝ)) := by
          dsimp only [a, b]; field_simp; ring
        rw [hsum_eq]
        by_cases hNi1 : Ni = 1
        · subst hNi1
          have hu_le : u ≤ 3 / 4 := by norm_num at hhi; linarith
          nlinarith
        · have hNi2 : (2 : ℝ) ≤ (Ni : ℝ) := by exact_mod_cast (show 2 ≤ Ni by omega)
          have hfrac : Real.pi / (8 * (Ni : ℝ)) ≤ Real.pi / 16 :=
            div_le_div_of_nonneg_left (le_of_lt hpi_pos) (by norm_num) (by linarith)
          nlinarith
      have hgap := cos_sq_sub_cos_sq_gt_inv_ten hNi hdiff hsum_lo hsum_hi
      have hp_gt : Real.cos b ^ 2 < pHat := by
        have := (abs_lt.mp herr).1
        dsimp only [a] at hgap; linarith
      have hcos_b_nn : 0 ≤ Real.cos b := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hb_le⟩
      have hsq_gt : Real.cos b < Real.sqrt pHat := by
        rw [Real.lt_sqrt hcos_b_nn]
        exact hp_gt
      have harc_lt : Real.arccos (Real.sqrt pHat) < b := by
        have h1 := Real.arccos_lt_arccos (by linarith) hsq_gt hsqrt_le1
        rwa [Real.arccos_cos hb_nn (by linarith)] at h1
      have hmul := mul_lt_mul_of_pos_left harc_lt hcoef_pos
      have hrhs : (2 * (Ni : ℝ) / Real.pi) * b = (Ni : ℝ) * u + 1 / 4 := by
        dsimp only [b]; field_simp
      unfold qoprimeArccosEst
      linarith

/-- Helper: `1 / 2 + e^{-γ d} (cos² φ - 1 / 2)` always lies in `[0, 1]` for `γ ≥ 0, d ≥ 0`. -/
theorem noisy_bernoulli_prob_mem_Icc {γ d φ : ℝ} (hγd : 0 ≤ γ * d) :
    0 ≤ 1 / 2 + Real.exp (-(γ * d)) * (Real.cos φ ^ 2 - 1 / 2) ∧
    1 / 2 + Real.exp (-(γ * d)) * (Real.cos φ ^ 2 - 1 / 2) ≤ 1 := by
  have he0 : 0 ≤ Real.exp (-(γ * d)) := le_of_lt (Real.exp_pos _)
  have he1 : Real.exp (-(γ * d)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hc0 : 0 ≤ Real.cos φ ^ 2 := sq_nonneg _
  have hc1 : Real.cos φ ^ 2 ≤ 1 := Real.cos_sq_le_one φ
  constructor <;> nlinarith

/-- **Lemma 3.9 (`lem:two`, `main.tex:744–748`, sharp noisy bound)**:
Under depolarizing noise rate `γ ≥ 0` at circuit depth `d ≥ 0` (in particular
`d = (N - Nᵢ) / (2 Nᵢ)`), if `l ∈ [Nᵢ / 6, 5 Nᵢ / 6]` (`Nᵢ ≥ 1`) and
`m ≥ 100 c Nᵢ² e^{2 γ d}` (`m > 0`), then de-noising the empirical frequency and applying Steps 4–5
yields a strict `< 0.25` estimate of `(-1)^t l mod Nᵢ` with probability at least `1 - 2 e^{-2 c}`
(for `c ≥ 0`) and at least `1 - 2 e^{-c}` for all `c : ℝ`. -/
theorem qoprime_noisy_estimate_prob_bound {Ni : ℕ} (hNi : 1 ≤ Ni) (t : ℤ) {l γ d c : ℝ}
    (hl0 : (Ni : ℝ) / 6 ≤ l) (hl1 : l ≤ 5 * (Ni : ℝ) / 6) (hγd : 0 ≤ γ * d)
    {m : ℕ} (hm : 0 < m)
    (hm_ge : 100 * c * (Ni : ℝ) ^ 2 * Real.exp (2 * γ * d) ≤ (m : ℝ)) :
    let pClean := Real.cos (((t : ℝ) * (Ni : ℝ) + l) * Real.pi / (2 * (Ni : ℝ))) ^ 2
    let pNoisy := 1 / 2 + Real.exp (-(γ * d)) * (pClean - 1 / 2)
    have hp := noisy_bernoulli_prob_mem_Icc
      (φ := ((t : ℝ) * (Ni : ℝ) + l) * Real.pi / (2 * (Ni : ℝ))) hγd
    (0 ≤ c → 1 - 2 * Real.exp (-2 * c) ≤
      ((bernoulliSamples m pNoisy hp.1 hp.2).toOuterMeasure
        {ω | |qoprimeArccosEst Ni (qoprimeDenoisedProb γ d (empiricalProb ω)) -
          qoprimeTargetSignedRem Ni t l| < 1 / 4}).toReal) ∧
    1 - 2 * Real.exp (-c) ≤
      ((bernoulliSamples m pNoisy hp.1 hp.2).toOuterMeasure
        {ω | |qoprimeArccosEst Ni (qoprimeDenoisedProb γ d (empiricalProb ω)) -
          qoprimeTargetSignedRem Ni t l| < 1 / 4}).toReal := by
  intro pClean pNoisy hp
  have hNi_pos : (0 : ℝ) < (Ni : ℝ) := Nat.cast_pos.mpr (by omega)
  set η : ℝ := Real.exp (-(γ * d)) / (10 * (Ni : ℝ))
  have hη_pos : 0 < η := by positivity
  set u : ℝ := qoprimeTargetSignedRem Ni t l / (Ni : ℝ)
  have hu0 : 1 / 6 ≤ u := by
    dsimp only [u, qoprimeTargetSignedRem]
    split_ifs <;> rw [le_div_iff₀ hNi_pos] <;> linarith
  have hu1 : u ≤ 5 / 6 := by
    dsimp only [u, qoprimeTargetSignedRem]
    split_ifs <;> rw [div_le_iff₀ hNi_pos] <;> linarith
  have hpClean_eq : pClean = Real.cos (u * Real.pi / 2) ^ 2 := by
    dsimp only [pClean]
    rw [cos_sq_qoprime_angle Ni hNi t l]
    congr 2; dsimp only [u]; field_simp
  have hu_mul : (Ni : ℝ) * u = qoprimeTargetSignedRem Ni t l := by
    dsimp only [u]; field_simp
  have hsub : {ω : Fin m → Bool |
      |qoprimeArccosEst Ni (qoprimeDenoisedProb γ d (empiricalProb ω)) -
        qoprimeTargetSignedRem Ni t l| < 1 / 4}ᶜ ⊆
      {ω : Fin m → Bool | η ≤ |empiricalProb ω - pNoisy|} := by
    intro ω hω
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_le] at hlt
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω
    have hpClean0 : 0 ≤ pClean := sq_nonneg _
    have hpClean1 : pClean ≤ 1 := Real.cos_sq_le_one _
    have hden := abs_qoprimeDenoisedProb_sub_le γ d (empiricalProb ω) hpClean0 hpClean1
    have hden_lt : |qoprimeDenoisedProb γ d (empiricalProb ω) - Real.cos (u * Real.pi / 2) ^ 2| <
        1 / (10 * (Ni : ℝ)) := by
      rw [← hpClean_eq]
      have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos (γ * d))
      have hrhs : Real.exp (γ * d) * η = 1 / (10 * (Ni : ℝ)) := by
        dsimp only [η]
        have hexp : Real.exp (γ * d) * Real.exp (-(γ * d)) = 1 := by
          rw [← Real.exp_add]; simp
        rw [mul_div_assoc', hexp]
      exact lt_of_le_of_lt hden (hrhs ▸ hmul)
    have hmem := qoprimeDenoisedProb_mem_Icc γ d (empiricalProb ω)
    have hinv := qoprime_arccos_est_error_lt hNi hu0 hu1 hmem.1 hmem.2 hden_lt
    rw [hu_mul] at hinv
    linarith
  have hhoeff := bernoulliSamples_empiricalProb_dev_le hm hp.1 hp.2 (le_of_lt hη_pos)
  have hbad : ((bernoulliSamples m pNoisy hp.1 hp.2).toOuterMeasure
      {ω | |qoprimeArccosEst Ni (qoprimeDenoisedProb γ d (empiricalProb ω)) -
        qoprimeTargetSignedRem Ni t l| < 1 / 4}ᶜ).toReal ≤
      2 * Real.exp (-2 * (m : ℝ) * η ^ 2) := by
    have hmono := (bernoulliSamples m pNoisy hp.1 hp.2).toOuterMeasure.mono hsub
    exact (ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _) hmono).trans hhoeff
  rw [pmf_toOuterMeasure_compl_toReal] at hbad
  have h2c : 0 ≤ c → 1 - 2 * Real.exp (-2 * c) ≤
      ((bernoulliSamples m pNoisy hp.1 hp.2).toOuterMeasure
        {ω | |qoprimeArccosEst Ni (qoprimeDenoisedProb γ d (empiricalProb ω)) -
          qoprimeTargetSignedRem Ni t l| < 1 / 4}).toReal := by
    intro _hc
    have hexp_sq : η ^ 2 = Real.exp (-(2 * γ * d)) / (100 * (Ni : ℝ) ^ 2) := by
      dsimp only [η]
      rw [div_pow, mul_pow, ← Real.exp_nat_mul]
      congr 1
      · congr 1; ring
      · ring
    have hexp_arg : -2 * (m : ℝ) * η ^ 2 ≤ -2 * c := by
      rw [hexp_sq]
      have hmul_exp : Real.exp (2 * γ * d) * Real.exp (-(2 * γ * d)) = 1 := by
        rw [← Real.exp_add]; simp
      have h1 : 100 * c * (Ni : ℝ) ^ 2 ≤ (m : ℝ) * Real.exp (-(2 * γ * d)) := by
        have := mul_le_mul_of_nonneg_right hm_ge (le_of_lt (Real.exp_pos (-(2 * γ * d))))
        calc 100 * c * (Ni : ℝ) ^ 2
            = 100 * c * (Ni : ℝ) ^ 2 * (Real.exp (2 * γ * d) * Real.exp (-(2 * γ * d))) := by
              rw [hmul_exp, mul_one]
          _ = 100 * c * (Ni : ℝ) ^ 2 * Real.exp (2 * γ * d) * Real.exp (-(2 * γ * d)) := by ring
          _ ≤ (m : ℝ) * Real.exp (-(2 * γ * d)) := this
      have hdiv : c ≤ (m : ℝ) * (Real.exp (-(2 * γ * d)) / (100 * (Ni : ℝ) ^ 2)) := by
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
        linarith
      linarith
    have hexp_le : Real.exp (-2 * (m : ℝ) * η ^ 2) ≤ Real.exp (-2 * c) :=
      Real.exp_le_exp.mpr hexp_arg
    linarith
  refine ⟨h2c, ?_⟩
  by_cases hc : 0 ≤ c
  · have h1 := h2c hc
    have h2 : Real.exp (-2 * c) ≤ Real.exp (-c) := Real.exp_le_exp.mpr (by linarith)
    linarith
  · push Not at hc
    have h1 : (1 : ℝ) ≤ Real.exp (-c) := Real.one_le_exp (by linarith)
    have hnn : 0 ≤ ((bernoulliSamples m pNoisy hp.1 hp.2).toOuterMeasure
        {ω | |qoprimeArccosEst Ni (qoprimeDenoisedProb γ d (empiricalProb ω)) -
          qoprimeTargetSignedRem Ni t l| < 1 / 4}).toReal := ENNReal.toReal_nonneg
    linarith

/-- **Lemma 3.4 (`lem:one`, `main.tex:609–626`, noiseless specialization)**:
If `l ∈ [Nᵢ / 6, 5 Nᵢ / 6]` (`Nᵢ ≥ 1`) and `m ≥ 100 c Nᵢ²` (`m > 0`), Steps 4–5 of QoPrime return
`l̂` with strict error `|l̂ - (-1)^t l mod Nᵢ| < 0.25` with probability at least `1 - 2 e^{-c}`
(and `1 - 2 e^{-2 c}` for `c ≥ 0`). -/
theorem qoprime_noiseless_estimate_prob_bound {Ni : ℕ} (hNi : 1 ≤ Ni) (t : ℤ) {l c : ℝ}
    (hl0 : (Ni : ℝ) / 6 ≤ l) (hl1 : l ≤ 5 * (Ni : ℝ) / 6) {m : ℕ} (hm : 0 < m)
    (hm_ge : 100 * c * (Ni : ℝ) ^ 2 ≤ (m : ℝ)) :
    let p := Real.cos (((t : ℝ) * (Ni : ℝ) + l) * Real.pi / (2 * (Ni : ℝ))) ^ 2
    have hp0 : 0 ≤ p := sq_nonneg _
    have hp1 : p ≤ 1 := Real.cos_sq_le_one _
    (0 ≤ c → 1 - 2 * Real.exp (-2 * c) ≤
      ((bernoulliSamples m p hp0 hp1).toOuterMeasure
        {ω | |qoprimeArccosEst Ni (empiricalProb ω) -
          qoprimeTargetSignedRem Ni t l| < 1 / 4}).toReal) ∧
    1 - 2 * Real.exp (-c) ≤
      ((bernoulliSamples m p hp0 hp1).toOuterMeasure
        {ω | |qoprimeArccosEst Ni (empiricalProb ω) -
          qoprimeTargetSignedRem Ni t l| < 1 / 4}).toReal := by
  intro p hp0 hp1
  have h := qoprime_noisy_estimate_prob_bound hNi t (γ := 0) (d := 0) hl0 hl1 (by norm_num) hm
    (by simpa using hm_ge)
  dsimp only at h
  have hp_eq : 1 / 2 + Real.exp (-(0 * 0 : ℝ)) * (p - 1 / 2) = p := by
    simp only [mul_zero, neg_zero, Real.exp_zero, one_mul]; ring
  have hprob_eq : ∀ ω : Fin m → Bool,
      qoprimeDenoisedProb 0 0 (empiricalProb ω) = empiricalProb ω := fun ω ↦
    qoprimeDenoisedProb_zero 0 (empiricalProb_mem_Icc hm ω).1 (empiricalProb_mem_Icc hm ω).2
  have hset_eq : {ω : Fin m → Bool |
      |qoprimeArccosEst Ni (qoprimeDenoisedProb 0 0 (empiricalProb ω)) -
        qoprimeTargetSignedRem Ni t l| < 1 / 4} =
      {ω : Fin m → Bool |
        |qoprimeArccosEst Ni (empiricalProb ω) - qoprimeTargetSignedRem Ni t l| < 1 / 4} := by
    ext ω; simp [hprob_eq ω]
  have hpmf_eq : bernoulliSamples m (1 / 2 + Real.exp (-(0 * 0 : ℝ)) * (p - 1 / 2))
      (noisy_bernoulli_prob_mem_Icc (by norm_num)).1
      (noisy_bernoulli_prob_mem_Icc (by norm_num)).2 = bernoulliSamples m p hp0 hp1 :=
    bernoulliSamples_congr _ _ hp0 hp1 hp_eq
  rw [hpmf_eq, hset_eq] at h
  exact h

/-! ### 3. Hadamard Parity & Propositions 3.5–3.6 (`p2`, `p3`, `main.tex:628–651`) -/

/-- **Hadamard-basis parity gap (`main.tex:628–630`, `QuantumAmplitude`)**:
For the true Hadamard-basis measurement probability `p₊ = cos²((t Nᵢ + l) π / (2 Nᵢ) - π / 4)`
(`measureProb_hadamardSecond_groverIterate_same_ancilla`), when `l ∈ [Nᵢ / 6, 5 Nᵢ / 6]` (`Nᵢ ≥ 1`):
- if `t` is even, `3 / 4 ≤ p₊` (so `|+⟩` is the majority outcome, matching Algorithm 2 line 586);
- if `t` is odd, `p₊ ≤ 1 / 4` (so `|-⟩` is the majority outcome). -/
theorem hadamard_parity_prob_gap {Ni : ℕ} (hNi : 1 ≤ Ni) (t : ℤ) {l : ℝ}
    (hl0 : (Ni : ℝ) / 6 ≤ l) (hl1 : l ≤ 5 * (Ni : ℝ) / 6) :
    let pPlus := Real.cos (((t : ℝ) * (Ni : ℝ) + l) * Real.pi / (2 * (Ni : ℝ)) - Real.pi / 4) ^ 2
    (Even t → 3 / 4 ≤ pPlus) ∧ (Odd t → pPlus ≤ 1 / 4) := by
  intro pPlus
  have hNi_pos : (0 : ℝ) < (Ni : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNi_ne : (Ni : ℝ) ≠ 0 := ne_of_gt hNi_pos
  set φ : ℝ := (l / (Ni : ℝ) - 1 / 2) * (Real.pi / 2)
  have hφ_abs : |φ| ≤ Real.pi / 6 := by
    dsimp only [φ]
    rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
    have hdiv_lo : 1 / 6 ≤ l / (Ni : ℝ) := by rw [le_div_iff₀ hNi_pos]; linarith
    have hdiv_hi : l / (Ni : ℝ) ≤ 5 / 6 := by rw [div_le_iff₀ hNi_pos]; linarith
    have h1 : |l / (Ni : ℝ) - 1 / 2| ≤ 1 / 3 := by rw [abs_le]; constructor <;> linarith
    nlinarith [Real.pi_pos]
  have hcos_ge : 3 / 4 ≤ Real.cos φ ^ 2 := by
    have habs := abs_le.mp hφ_abs
    have hcos_ge_pos : Real.cos (Real.pi / 6) ≤ Real.cos φ := by
      by_cases hφ0 : 0 ≤ φ
      · exact Real.cos_le_cos_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos]) habs.2
      · rw [← Real.cos_neg φ]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
          (by linarith)
    rw [Real.cos_pi_div_six] at hcos_ge_pos
    have hsq := pow_le_pow_left₀ (by positivity) hcos_ge_pos 2
    rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
    linarith
  constructor
  · rintro ⟨k, rfl⟩
    have harg : (((k + k : ℤ) : ℝ) * (Ni : ℝ) + l) * Real.pi / (2 * (Ni : ℝ)) - Real.pi / 4 =
        φ + (k : ℝ) * Real.pi := by
      dsimp only [φ]; push_cast; field_simp; ring
    dsimp only [pPlus]
    rw [harg, Real.cos_add_int_mul_pi, mul_pow, ← sq_abs ((-1 : ℝ) ^ k), abs_zpow, abs_neg,
      abs_one, one_zpow, one_pow, one_mul]
    exact hcos_ge
  · rintro ⟨k, rfl⟩
    have harg : (((2 * k + 1 : ℤ) : ℝ) * (Ni : ℝ) + l) * Real.pi / (2 * (Ni : ℝ)) - Real.pi / 4 =
        (φ + Real.pi / 2) + (k : ℝ) * Real.pi := by
      dsimp only [φ]; push_cast; field_simp; ring
    dsimp only [pPlus]
    rw [harg, Real.cos_add_int_mul_pi, mul_pow, ← sq_abs ((-1 : ℝ) ^ k), abs_zpow, abs_neg,
      abs_one, one_zpow, one_pow, one_mul, Real.cos_add_pi_div_two, neg_sq]
    linarith [Real.cos_sq_add_sin_sq φ]

/-- Product distribution of two independent `PMF`s. -/
noncomputable def pmfProd {α β : Type*} (P₁ : PMF α) (P₂ : PMF β) : PMF (α × β) :=
  P₁.bind fun a ↦ P₂.map fun b ↦ (a, b)

private lemma pmfProd_apply {α β : Type*} (P₁ : PMF α) (P₂ : PMF β) (a : α) (b : β) :
    pmfProd P₁ P₂ (a, b) = P₁ a * P₂ b := by
  classical
  simp only [pmfProd, PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single a]
  · rw [tsum_eq_single b]
    · simp
    · intro b' hb'
      simp [Ne.symm hb']
  · intro a' ha'
    simp [Ne.symm ha']

private lemma pmfProd_toOuterMeasure_fst {α β : Type*} [Finite α] [Finite β]
    (P₁ : PMF α) (P₂ : PMF β) (s : Set α) :
    (pmfProd P₁ P₂).toOuterMeasure (Prod.fst ⁻¹' s) = P₁.toOuterMeasure s := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  rw [PMF.toOuterMeasure_apply_fintype, PMF.toOuterMeasure_apply_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ s
  · have hterm : ∀ b : β, (Prod.fst ⁻¹' s).indicator (pmfProd P₁ P₂) (a, b) = P₁ a * P₂ b :=
      fun b ↦ by rw [Set.indicator_of_mem (show (a, b) ∈ Prod.fst ⁻¹' s from ha), pmfProd_apply]
    simp_rw [hterm]
    rw [Set.indicator_of_mem ha, ← Finset.mul_sum]
    have hsum : ∑ b : β, P₂ b = 1 := by simpa [tsum_fintype] using P₂.tsum_coe
    rw [hsum, mul_one]
  · have hterm : ∀ b : β, (Prod.fst ⁻¹' s).indicator (pmfProd P₁ P₂) (a, b) = 0 :=
      fun b ↦ Set.indicator_of_notMem (show (a, b) ∉ Prod.fst ⁻¹' s from ha) _
    simp_rw [hterm]
    simp [Set.indicator_of_notMem ha]

private lemma pmfProd_toOuterMeasure_snd {α β : Type*} [Finite α] [Finite β]
    (P₁ : PMF α) (P₂ : PMF β) (t : Set β) :
    (pmfProd P₁ P₂).toOuterMeasure (Prod.snd ⁻¹' t) = P₂.toOuterMeasure t := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  rw [PMF.toOuterMeasure_apply_fintype, PMF.toOuterMeasure_apply_fintype, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : b ∈ t
  · have hterm : ∀ a : α, (Prod.snd ⁻¹' t).indicator (pmfProd P₁ P₂) (a, b) = P₁ a * P₂ b :=
      fun a ↦ by rw [Set.indicator_of_mem (show (a, b) ∈ Prod.snd ⁻¹' t from hb), pmfProd_apply]
    simp_rw [hterm]
    rw [Set.indicator_of_mem hb, ← Finset.sum_mul]
    have hsum : ∑ a : α, P₁ a = 1 := by simpa [tsum_fintype] using P₁.tsum_coe
    rw [hsum, one_mul]
  · have hterm : ∀ a : α, (Prod.snd ⁻¹' t).indicator (pmfProd P₁ P₂) (a, b) = 0 :=
      fun a ↦ Set.indicator_of_notMem (show (a, b) ∉ Prod.snd ⁻¹' t from hb) _
    simp_rw [hterm]
    simp [Set.indicator_of_notMem hb]

private lemma pmf_toOuterMeasure_union_toReal_le {α : Type*} (P : PMF α) (s t : Set α) :
    (P.toOuterMeasure (s ∪ t)).toReal ≤
      (P.toOuterMeasure s).toReal + (P.toOuterMeasure t).toReal := by
  have hle : P.toOuterMeasure (s ∪ t) ≤ P.toOuterMeasure s + P.toOuterMeasure t :=
    MeasureTheory.measure_union_le s t
  have h1 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨pmf_toOuterMeasure_ne_top P s, pmf_toOuterMeasure_ne_top P t⟩) hle
  rwa [ENNReal.toReal_add (pmf_toOuterMeasure_ne_top P s) (pmf_toOuterMeasure_ne_top P t)] at h1

/-- Majority-vote parity estimator from Hadamard-basis measurements (`Algorithm 2`, lines 586, 592):
returns `false` (`t ≡ 0 mod 2`) if `|+⟩` is strictly the majority (`empiricalProb > 1 / 2`), and
`true` (`t ≡ 1 mod 2`) otherwise. -/
noncomputable def qoprimeParityEst {m₂ : ℕ} (ω₂ : Fin m₂ → Bool) : Bool :=
  decide (empiricalProb ω₂ ≤ 1 / 2)

/-- QoPrime Steps 4–9 remainder estimator `M̄ᵢ = (-1)^t̂ l̂ mod Nᵢ` (`main.tex:582–587`). -/
noncomputable def qoprimeBranchInEst (Ni : ℕ) {m₁ m₂ : ℕ}
    (ω₁ : Fin m₁ → Bool) (ω₂ : Fin m₂ → Bool) : ℝ :=
  if qoprimeParityEst ω₂ then (Ni : ℝ) - qoprimeArccosEst Ni (empiricalProb ω₁)
  else qoprimeArccosEst Ni (empiricalProb ω₁)

/-- **Proposition 3.5 (`p2`, `main.tex:632–634`)**:
If `l ∈ [Nᵢ / 6, 5 Nᵢ / 6]` (`Nᵢ ≥ 1`), with `m₁ ≥ 100 c Nᵢ²` (`m₁ > 0`) standard-basis shots and
`m₂ ≥ 8 c` (`m₂ > 0`) Hadamard-basis shots, Steps 4–9 of QoPrime return `M̄ᵢ` satisfying the strict
bound `|M̄ᵢ - l| < 0.25` with probability at least `1 - 2 e^{-c}` (for every `c : ℝ`). -/
theorem qoprime_branch_in_interval {Ni : ℕ} (hNi : 1 ≤ Ni) (t : ℤ) {l c : ℝ}
    (hl0 : (Ni : ℝ) / 6 ≤ l) (hl1 : l ≤ 5 * (Ni : ℝ) / 6)
    {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hm₁_ge : 100 * c * (Ni : ℝ) ^ 2 ≤ (m₁ : ℝ)) (hm₂_ge : 8 * c ≤ (m₂ : ℝ)) :
    let p₁ := Real.cos (((t : ℝ) * (Ni : ℝ) + l) * Real.pi / (2 * (Ni : ℝ))) ^ 2
    let p₂ := Real.cos (((t : ℝ) * (Ni : ℝ) + l) * Real.pi / (2 * (Ni : ℝ)) - Real.pi / 4) ^ 2
    have hp₁0 : 0 ≤ p₁ := sq_nonneg _
    have hp₁1 : p₁ ≤ 1 := Real.cos_sq_le_one _
    have hp₂0 : 0 ≤ p₂ := sq_nonneg _
    have hp₂1 : p₂ ≤ 1 := Real.cos_sq_le_one _
    1 - 2 * Real.exp (-c) ≤
      ((pmfProd (bernoulliSamples m₁ p₁ hp₁0 hp₁1)
          (bernoulliSamples m₂ p₂ hp₂0 hp₂1)).toOuterMeasure
        {ω | |qoprimeBranchInEst Ni ω.1 ω.2 - l| < 1 / 4}).toReal := by
  intro p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1
  set P₁ := bernoulliSamples m₁ p₁ hp₁0 hp₁1
  set P₂ := bernoulliSamples m₂ p₂ hp₂0 hp₂1
  set P := pmfProd P₁ P₂
  by_cases hc : Real.log 2 ≤ c
  · have hc0 : 0 ≤ c := (Real.log_nonneg (by norm_num)).trans hc
    have hlem := (qoprime_noiseless_estimate_prob_bound hNi t hl0 hl1 hm₁ hm₁_ge).1 hc0
    set B₁ : Set (Fin m₁ → Bool) :=
      {ω₁ | |qoprimeArccosEst Ni (empiricalProb ω₁) - qoprimeTargetSignedRem Ni t l| < 1 / 4}ᶜ
    set B₂ : Set (Fin m₂ → Bool) := {ω₂ | qoprimeParityEst ω₂ ≠ decide (Odd t)}
    have hB₁_le : (P₁.toOuterMeasure B₁).toReal ≤ 2 * Real.exp (-2 * c) := by
      have hcpl := pmf_toOuterMeasure_compl_toReal P₁
        {ω₁ | |qoprimeArccosEst Ni (empiricalProb ω₁) - qoprimeTargetSignedRem Ni t l| < 1 / 4}
      linarith
    have hgap := hadamard_parity_prob_gap hNi t hl0 hl1
    have hB₂_le : (P₂.toOuterMeasure B₂).toReal ≤ Real.exp (-c) := by
      have hexp_le : Real.exp (-2 * (m₂ : ℝ) * (1 / 4 : ℝ) ^ 2) ≤ Real.exp (-c) :=
        Real.exp_le_exp.mpr (by linarith)
      by_cases ht : Even t
      · have hnot_odd : ¬ Odd t := Int.not_odd_iff_even.mpr ht
        have hp₂_ge : 3 / 4 ≤ p₂ := hgap.1 ht
        have hsub2 : B₂ ⊆ {ω₂ : Fin m₂ → Bool | empiricalProb ω₂ ≤ p₂ - 1 / 4} := by
          intro ω₂ hω₂
          simp only [B₂, Set.mem_ofPred_eq, hnot_odd, decide_false, qoprimeParityEst,
            Bool.not_eq_false, decide_eq_true_eq] at hω₂
          simp only [Set.mem_ofPred_eq]
          linarith
        have h1 := bernoulliSamples_empiricalProb_le_sub hm₂ hp₂0 hp₂1
          (η := 1 / 4) (by norm_num)
        exact ((ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top P₂ _)
          (P₂.toOuterMeasure.mono hsub2)).trans h1).trans hexp_le
      · have hodd : Odd t := Int.not_even_iff_odd.mp ht
        have hp₂_le : p₂ ≤ 1 / 4 := hgap.2 hodd
        have hsub2 : B₂ ⊆ {ω₂ : Fin m₂ → Bool | p₂ + 1 / 4 ≤ empiricalProb ω₂} := by
          intro ω₂ hω₂
          simp only [B₂, Set.mem_ofPred_eq, hodd, decide_true, qoprimeParityEst,
            Bool.not_eq_true, decide_eq_false_iff_not, not_le] at hω₂
          simp only [Set.mem_ofPred_eq]
          linarith
        have h1 := bernoulliSamples_empiricalProb_ge_add hm₂ hp₂0 hp₂1
          (η := 1 / 4) (by norm_num)
        exact ((ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top P₂ _)
          (P₂.toOuterMeasure.mono hsub2)).trans h1).trans hexp_le
    have hsub : {ω : (Fin m₁ → Bool) × (Fin m₂ → Bool) |
        |qoprimeBranchInEst Ni ω.1 ω.2 - l| < 1 / 4}ᶜ ⊆
        (Prod.fst ⁻¹' B₁) ∪ (Prod.snd ⁻¹' B₂) := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_preimage, not_or, B₁, B₂, Set.mem_compl_iff,
        Set.mem_ofPred_eq, not_not] at hnot
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω
      obtain ⟨h1, h2⟩ := hnot
      have hdiff : qoprimeBranchInEst Ni ω.1 ω.2 - l =
          if Even t then qoprimeArccosEst Ni (empiricalProb ω.1) - l
          else -(qoprimeArccosEst Ni (empiricalProb ω.1) - ((Ni : ℝ) - l)) := by
        unfold qoprimeBranchInEst
        rw [h2]
        by_cases ht : Even t
        · simp [ht, Int.not_odd_iff_even.mpr ht]
        · have hodd : Odd t := Int.not_even_iff_odd.mp ht
          simp only [ht, hodd, decide_true, ↓reduceIte]; ring
      rw [hdiff] at hω
      by_cases ht : Even t
      · simp only [ht, ↓reduceIte] at hω
        simp only [qoprimeTargetSignedRem, ht, ↓reduceIte] at h1
        linarith
      · simp only [ht, ↓reduceIte, abs_neg] at hω
        simp only [qoprimeTargetSignedRem, ht, ↓reduceIte] at h1
        linarith
    have hbad : (P.toOuterMeasure {ω | |qoprimeBranchInEst Ni ω.1 ω.2 - l| < 1 / 4}ᶜ).toReal ≤
        2 * Real.exp (-2 * c) + Real.exp (-c) := by
      calc (P.toOuterMeasure {ω | |qoprimeBranchInEst Ni ω.1 ω.2 - l| < 1 / 4}ᶜ).toReal
          ≤ (P.toOuterMeasure ((Prod.fst ⁻¹' B₁) ∪ (Prod.snd ⁻¹' B₂))).toReal :=
            ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top P _) (P.toOuterMeasure.mono hsub)
        _ ≤ (P.toOuterMeasure (Prod.fst ⁻¹' B₁)).toReal +
              (P.toOuterMeasure (Prod.snd ⁻¹' B₂)).toReal :=
            pmf_toOuterMeasure_union_toReal_le P _ _
        _ = (P₁.toOuterMeasure B₁).toReal + (P₂.toOuterMeasure B₂).toReal := by
            rw [pmfProd_toOuterMeasure_fst, pmfProd_toOuterMeasure_snd]
        _ ≤ 2 * Real.exp (-2 * c) + Real.exp (-c) := add_le_add hB₁_le hB₂_le
    have h2exp : 2 * Real.exp (-2 * c) ≤ Real.exp (-c) := by
      have hle2 : (2 : ℝ) ≤ Real.exp c := by
        have := Real.exp_le_exp.mpr hc
        rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at this
      have hmul := mul_le_mul_of_nonneg_right hle2 (le_of_lt (Real.exp_pos (-2 * c)))
      have heq : Real.exp c * Real.exp (-2 * c) = Real.exp (-c) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    rw [pmf_toOuterMeasure_compl_toReal] at hbad
    linarith
  · push Not at hc
    have hlt2 : Real.exp c < 2 := by
      have := Real.exp_lt_exp.mpr hc
      rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at this
    have h1 : 1 / 2 < Real.exp (-c) := by
      have hmul : Real.exp c * Real.exp (-c) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-c)]
    have hnn : 0 ≤ (P.toOuterMeasure {ω | |qoprimeBranchInEst Ni ω.1 ω.2 - l| < 1 / 4}).toReal :=
      ENNReal.toReal_nonneg
    linarith

/-- **Shifted-remainder inclusion (`main.tex:642–643`)**:
When `N = q * Nᵢ` with `q` odd and `l ∈ [0, Nᵢ] \ [Nᵢ / 6, 5 Nᵢ / 6]`, shifting `t Nᵢ + l` by
`-N / 2` places the remainder `l₁` inside `(Nᵢ / 3, 2 Nᵢ / 3) ⊆ [Nᵢ / 6, 5 Nᵢ / 6]` with exact
identity `t Nᵢ + l - N / 2 = t₁ Nᵢ + l₁` and `l₁ + Nᵢ / 2 = l` or `l + Nᵢ`. -/
theorem shifted_remainder_mem_good_interval {Ni q : ℕ} (hq : Odd q)
    (t : ℤ) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ (Ni : ℝ))
    (hout : l < (Ni : ℝ) / 6 ∨ 5 * (Ni : ℝ) / 6 < l) :
    ∃ (t₁ : ℤ) (l₁ : ℝ),
      (Ni : ℝ) / 6 ≤ l₁ ∧ l₁ ≤ 5 * (Ni : ℝ) / 6 ∧
      (t : ℝ) * (Ni : ℝ) + l - ((q * Ni : ℕ) : ℝ) / 2 = (t₁ : ℝ) * (Ni : ℝ) + l₁ ∧
      (l₁ + (Ni : ℝ) / 2 = l ∨ l₁ + (Ni : ℝ) / 2 = l + (Ni : ℝ)) := by
  rcases hq with ⟨s, rfl⟩
  have hcast : (((2 * s + 1) * Ni : ℕ) : ℝ) / 2 = (s : ℝ) * (Ni : ℝ) + (Ni : ℝ) / 2 := by
    push_cast; ring
  rcases hout with hlo | hhi
  · refine ⟨t - (s : ℤ) - 1, l + (Ni : ℝ) / 2, by linarith, by linarith, ?_, Or.inr (by ring)⟩
    rw [hcast]; push_cast; ring
  · refine ⟨t - (s : ℤ), l - (Ni : ℝ) / 2, by linarith, by linarith, ?_, Or.inl (by ring)⟩
    rw [hcast]; push_cast; ring

/-- QoPrime Steps 11–15 shifted remainder estimator `M̄ᵢ = (-1)^t̂ l̂₁ + Nᵢ / 2`
(`main.tex:589–593`, equivalent modulo `Nᵢ` to `(-1)^t̂ l̂₁ + N / 2` whenever `N / Nᵢ` is odd). -/
noncomputable def qoprimeBranchOutEst (Ni : ℕ) {m₁ m₂ : ℕ}
    (ω₁ : Fin m₁ → Bool) (ω₂ : Fin m₂ → Bool) : ℝ :=
  qoprimeBranchInEst Ni ω₁ ω₂ + (Ni : ℝ) / 2

/-- **Proposition 3.6 (`p3`, `main.tex:649–651`)**:
When `N = q * Nᵢ` with `q` odd and `l ∈ [0, Nᵢ] \ [Nᵢ / 6, 5 Nᵢ / 6]` (`Nᵢ ≥ 1`), with
`m₁ ≥ 100 c Nᵢ²` (`m₁ > 0`) shifted standard-basis shots and `m₂ ≥ 8 c` (`m₂ > 0`) shifted
Hadamard-basis shots (corresponding to `|φ'_{(N - Nᵢ)/(2 Nᵢ)}⟩`, angle shifted by
`-N π / (4 Nᵢ)`), Steps 11–15 return `M̄ᵢ` within strict circular distance `< 0.25` of
`M = t Nᵢ + l` modulo `Nᵢ` with probability at least `1 - 2 e^{-c}`. -/
theorem qoprime_branch_out_interval {Ni q : ℕ} (hNi : 1 ≤ Ni) (hq : Odd q) (t : ℤ) {l c : ℝ}
    (hl0 : 0 ≤ l) (hl1 : l ≤ (Ni : ℝ)) (hout : l < (Ni : ℝ) / 6 ∨ 5 * (Ni : ℝ) / 6 < l)
    {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hm₁_ge : 100 * c * (Ni : ℝ) ^ 2 ≤ (m₁ : ℝ)) (hm₂_ge : 8 * c ≤ (m₂ : ℝ)) :
    let M := (t : ℝ) * (Ni : ℝ) + l
    let p₁ := Real.cos ((M - ((q * Ni : ℕ) : ℝ) / 2) * Real.pi / (2 * (Ni : ℝ))) ^ 2
    let p₂ :=
      Real.cos ((M - ((q * Ni : ℕ) : ℝ) / 2) * Real.pi / (2 * (Ni : ℝ)) - Real.pi / 4) ^ 2
    have hp₁0 : 0 ≤ p₁ := sq_nonneg _
    have hp₁1 : p₁ ≤ 1 := Real.cos_sq_le_one _
    have hp₂0 : 0 ≤ p₂ := sq_nonneg _
    have hp₂1 : p₂ ≤ 1 := Real.cos_sq_le_one _
    1 - 2 * Real.exp (-c) ≤
      ((pmfProd (bernoulliSamples m₁ p₁ hp₁0 hp₁1)
          (bernoulliSamples m₂ p₂ hp₂0 hp₂1)).toOuterMeasure
        {ω | ∃ k : ℤ,
          |qoprimeBranchOutEst Ni ω.1 ω.2 - (M - (k : ℝ) * (Ni : ℝ))| < 1 / 4}).toReal := by
  intro M p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1
  obtain ⟨t₁, l₁, hl₁0, hl₁1, hshift, hrem⟩ :=
    shifted_remainder_mem_good_interval hq t hl0 hl1 hout
  have hp2 := qoprime_branch_in_interval hNi t₁ hl₁0 hl₁1 hm₁ hm₂ hm₁_ge hm₂_ge
  dsimp only at hp2
  have hsub : {ω : (Fin m₁ → Bool) × (Fin m₂ → Bool) |
      |qoprimeBranchInEst Ni ω.1 ω.2 - l₁| < 1 / 4} ⊆
      {ω | ∃ k : ℤ, |qoprimeBranchOutEst Ni ω.1 ω.2 - (M - (k : ℝ) * (Ni : ℝ))| < 1 / 4} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rcases hrem with heq | heq
    · refine ⟨t, ?_⟩
      have hd : qoprimeBranchOutEst Ni ω.1 ω.2 - (M - (t : ℝ) * (Ni : ℝ)) =
          qoprimeBranchInEst Ni ω.1 ω.2 - l₁ := by
        unfold qoprimeBranchOutEst; dsimp only [M]; linarith
      rwa [hd]
    · refine ⟨t - 1, ?_⟩
      have hd : qoprimeBranchOutEst Ni ω.1 ω.2 - (M - ((t - 1 : ℤ) : ℝ) * (Ni : ℝ)) =
          qoprimeBranchInEst Ni ω.1 ω.2 - l₁ := by
        unfold qoprimeBranchOutEst; dsimp only [M]; push_cast; linarith
      rwa [hd]
  have hp₁_eq : Real.cos (((t₁ : ℝ) * (Ni : ℝ) + l₁) * Real.pi / (2 * (Ni : ℝ))) ^ 2 = p₁ := by
    dsimp only [p₁, M]; rw [hshift]
  have hp₂_eq :
      Real.cos (((t₁ : ℝ) * (Ni : ℝ) + l₁) * Real.pi / (2 * (Ni : ℝ)) - Real.pi / 4) ^ 2 = p₂ := by
    dsimp only [p₂, M]; rw [hshift]
  set P := pmfProd (bernoulliSamples m₁ p₁ hp₁0 hp₁1) (bernoulliSamples m₂ p₂ hp₂0 hp₂1)
  have hP_eq : pmfProd (bernoulliSamples m₁
        (Real.cos (((t₁ : ℝ) * (Ni : ℝ) + l₁) * Real.pi / (2 * (Ni : ℝ))) ^ 2)
        (sq_nonneg _) (Real.cos_sq_le_one _))
      (bernoulliSamples m₂
        (Real.cos (((t₁ : ℝ) * (Ni : ℝ) + l₁) * Real.pi / (2 * (Ni : ℝ)) - Real.pi / 4) ^ 2)
        (sq_nonneg _) (Real.cos_sq_le_one _)) = P := by
    dsimp only [P]
    rw [bernoulliSamples_congr _ _ hp₁0 hp₁1 hp₁_eq, bernoulliSamples_congr _ _ hp₂0 hp₂1 hp₂_eq]
  rw [hP_eq] at hp2
  exact hp2.trans (ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top P _) (P.toOuterMeasure.mono hsub))

/-! ### 4. Theorem 3.7: QoPrime Main Theorem (`main.tex:653–676`), Counterexamples & Witness -/

/-- **Step 17–18 intersection non-emptiness (`main.tex:654–656`)**:
If each group estimate `Mbar i` is within strict circular distance `< 0.25` of `M` modulo `Ni i`,
then `α = Int.fract M ∈ [0, 1)` belongs to every circular interval `[Mbar i - 0.25, Mbar i + 0.25]`
modulo `1` (witnessed by `β i ∈ (-0.25, 0.25)` with `Int.fract (Mbar i + β i) = Int.fract M`). -/
theorem fractional_interval_intersection_nonempty {r : ℕ} (Ni : Fin r → ℕ)
    (M : ℝ) (Mbar : Fin r → ℝ)
    (herr : ∀ i : Fin r, ∃ k : ℤ, |Mbar i - (M - (k : ℝ) * (Ni i : ℝ))| < 1 / 4) :
    ∃ (α : ℝ) (β : Fin r → ℝ),
      0 ≤ α ∧ α < 1 ∧ (∀ i : Fin r, |β i| < 1 / 4) ∧
      (∀ i : Fin r, Int.fract (Mbar i + β i) = α) := by
  choose k hk using herr
  refine ⟨Int.fract M, fun i ↦ (M - (k i : ℝ) * (Ni i : ℝ)) - Mbar i,
    Int.fract_nonneg M, Int.fract_lt_one M, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [abs_sub_comm]; exact hk i
  · have heq : Mbar i + (M - (k i : ℝ) * (Ni i : ℝ) - Mbar i) =
        M + (-(k i * (Ni i : ℤ)) : ℤ) := by push_cast; ring
    rw [heq, Int.fract_add_intCast]

/-- **QoPrime Step 18–21 deterministic CRT reconstruction (`main.tex:660–676`)**:
Suppose `r ≥ 1` pairwise coprime positive group moduli `Ni : Fin r → ℕ` have product
`N = ∏ i, Ni i`. Given any group estimates `Mbar : Fin r → ℝ` with strict circular error
`< 0.25` modulo `Ni i`, any `α ∈ [0, 1)` and shifts `β i ∈ [-0.25, 0.25]` satisfying
`Int.fract (Mbar i + β i) = α` (which always exist by `fractional_interval_intersection_nonempty`),
let `M_i = (⌊Mbar i + β i⌋ % Ni i).toNat` and `M_crt = crtReconstruct Ni ... M_i`. Then:
1. **Circular error mod `N` (for all `M : ℝ`)**: there exists `q : ℤ` with
   `|(M_crt + α) - M - q * N| < 1 / 2`, so `θ̂ = π (M_crt + α) / (2 N)` is within `< π / (4 N)`
   of `θ = π M / (2 N)` modulo `π / 2`.
2. **Exact real error (for all interior `M ∈ [1 / 2, N - 1 / 2]`)**: `|(M_crt + α) - M| < 1 / 2`,
   and hence `|π (M_crt + α) / (2 N) - π M / (2 N)| < π / (4 N)`. -/
theorem crt_fractional_reconstruction_exact {r : ℕ} (hr : 1 ≤ r) (Ni : Fin r → ℕ)
    (hNi_pos : ∀ i, Ni i ≠ 0) (hNi_cop : Pairwise (Nat.Coprime on Ni))
    (M : ℝ) (Mbar : Fin r → ℝ)
    (herr : ∀ i : Fin r, ∃ k : ℤ, |Mbar i - (M - (k : ℝ) * (Ni i : ℝ))| < 1 / 4)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (β : Fin r → ℝ) (hβ : ∀ i : Fin r, |β i| ≤ 1 / 4)
    (hfract : ∀ i : Fin r, Int.fract (Mbar i + β i) = α) :
    let N : ℕ := ∏ i : Fin r, Ni i
    let Mi : Fin r → ℕ := fun i ↦ (⌊Mbar i + β i⌋ % (Ni i : ℤ)).toNat
    let Mcrt : ℕ := crtReconstruct Ni hNi_pos hNi_cop Mi
    (∃ q : ℤ, |((Mcrt : ℝ) + α) - M - (q : ℝ) * (N : ℝ)| < 1 / 2) ∧
    (1 / 2 ≤ M → M ≤ (N : ℝ) - 1 / 2 →
      |((Mcrt : ℝ) + α) - M| < 1 / 2 ∧
      |Real.pi * ((Mcrt : ℝ) + α) / (2 * (N : ℝ)) - Real.pi * M / (2 * (N : ℝ))| <
        Real.pi / (4 * (N : ℝ))) := by
  intro N Mi Mcrt
  choose k hk using herr
  set e : Fin r → ℝ := fun i ↦ (Mbar i + β i) - (M - (k i : ℝ) * (Ni i : ℝ))
  have he_lt : ∀ i : Fin r, |e i| < 1 / 2 := fun i ↦ by
    have hsplit : e i = (Mbar i - (M - (k i : ℝ) * (Ni i : ℝ))) + β i := by
      dsimp only [e]; ring
    rw [hsplit]
    calc |(Mbar i - (M - (k i : ℝ) * (Ni i : ℝ))) + β i|
        ≤ |Mbar i - (M - (k i : ℝ) * (Ni i : ℝ))| + |β i| := abs_add_le _ _
      _ < 1 / 4 + 1 / 4 := by linarith [hk i, hβ i]
      _ = 1 / 2 := by norm_num
  set a : Fin r → ℤ := fun i ↦ ⌊Mbar i + β i⌋ - (⌊M⌋ - k i * (Ni i : ℤ))
  have ha_eq : ∀ i : Fin r, (a i : ℝ) + (α - Int.fract M) = e i := fun i ↦ by
    have h1 : Mbar i + β i = (⌊Mbar i + β i⌋ : ℝ) + α := by
      rw [← hfract i]; exact (Int.floor_add_fract _).symm
    have h2 : M = (⌊M⌋ : ℝ) + Int.fract M := (Int.floor_add_fract M).symm
    dsimp only [a, e]
    push_cast
    linarith
  have ha_const : ∀ i j : Fin r, a i = a j := fun i j ↦ by
    have hdiff : ((a i - a j : ℤ) : ℝ) = e i - e j := by
      push_cast; linarith [ha_eq i, ha_eq j]
    have habs : |((a i - a j : ℤ) : ℝ)| < 1 := by
      rw [hdiff]
      calc |e i - e j| ≤ |e i| + |e j| := abs_sub _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add (he_lt i) (he_lt j)
        _ = 1 := by norm_num
    have hzero : a i - a j = 0 := by
      by_contra hne
      have h1 : (1 : ℤ) ≤ |a i - a j| := Int.one_le_abs hne
      have h1R : (1 : ℝ) ≤ |((a i - a j : ℤ) : ℝ)| := by exact_mod_cast h1
      linarith
    omega
  let i₀ : Fin r := ⟨0, by omega⟩
  set shift : ℤ := a i₀
  have hshift_mod : ∀ i : Fin r, (Mi i : ℤ) ≡ ⌊M⌋ + shift [ZMOD (Ni i : ℤ)] := fun i ↦ by
    have hNi_posZ : (0 : ℤ) < (Ni i : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (hNi_pos i)
    have hnonneg : 0 ≤ ⌊Mbar i + β i⌋ % (Ni i : ℤ) := Int.emod_nonneg _ (ne_of_gt hNi_posZ)
    have hMi_eq : (Mi i : ℤ) = ⌊Mbar i + β i⌋ % (Ni i : ℤ) := Int.toNat_of_nonneg hnonneg
    rw [hMi_eq]
    have h1 : ⌊Mbar i + β i⌋ % (Ni i : ℤ) ≡ ⌊Mbar i + β i⌋ [ZMOD (Ni i : ℤ)] :=
      Int.mod_modEq _ _
    have h2 : ⌊Mbar i + β i⌋ = ⌊M⌋ + shift - k i * (Ni i : ℤ) := by
      have hconst := ha_const i i₀
      dsimp only [a, shift] at hconst ⊢
      omega
    refine h1.trans ?_
    rw [h2, Int.modEq_iff_dvd]
    exact ⟨k i, by ring⟩
  have hcrt_mod := crt_shift_equivariance Ni hNi_pos hNi_cop Mi ⌊M⌋ shift hshift_mod
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hcrt_mod.symm
  have hMcrt_eq : (Mcrt : ℝ) = (⌊M⌋ : ℝ) + (shift : ℝ) + (q : ℝ) * (N : ℝ) := by
    have hZ : (Mcrt : ℤ) = ⌊M⌋ + shift + (N : ℤ) * q := by linarith
    have hR : (Mcrt : ℝ) = ((⌊M⌋ + shift + (N : ℤ) * q : ℤ) : ℝ) := by exact_mod_cast hZ
    rw [hR]; push_cast; ring
  have hcirc : |((Mcrt : ℝ) + α) - M - (q : ℝ) * (N : ℝ)| < 1 / 2 := by
    have hdiff : ((Mcrt : ℝ) + α) - M - (q : ℝ) * (N : ℝ) = e i₀ := by
      have hM : M = (⌊M⌋ : ℝ) + Int.fract M := (Int.floor_add_fract M).symm
      linarith [hMcrt_eq, ha_eq i₀]
    rw [hdiff]
    exact he_lt i₀
  refine ⟨⟨q, hcirc⟩, fun hM0 hM1 ↦ ?_⟩
  have hMcrt_lt : Mcrt < N := (crt_spec Ni hNi_pos hNi_cop Mi).1
  have hMcrt_le : (Mcrt : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hMcrt_lt
  have hq0 : q = 0 := by
    have habs := abs_lt.mp hcirc
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hq_le : (q : ℝ) ≤ -1 := by exact_mod_cast (show q ≤ -1 by omega)
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have hMcrt_nn : (0 : ℝ) ≤ (Mcrt : ℝ) := Nat.cast_nonneg Mcrt
      nlinarith
    · have hq_ge : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
  subst hq0
  simp only [Int.cast_zero, zero_mul, sub_zero] at hcirc
  refine ⟨hcirc, ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have hprod : 0 < N := Finset.prod_pos fun i _ ↦ Nat.pos_of_ne_zero (hNi_pos i)
    exact_mod_cast hprod
  have hrew : Real.pi * ((Mcrt : ℝ) + α) / (2 * (N : ℝ)) - Real.pi * M / (2 * (N : ℝ)) =
      (Real.pi / (2 * (N : ℝ))) * (((Mcrt : ℝ) + α) - M) := by field_simp
  rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / (2 * (N : ℝ)))]
  calc (Real.pi / (2 * (N : ℝ))) * |((Mcrt : ℝ) + α) - M|
      < (Real.pi / (2 * (N : ℝ))) * (1 / 2) :=
        mul_lt_mul_of_pos_left hcirc (by positivity)
    _ = Real.pi / (4 * (N : ℝ)) := by ring

/-- **Theorem 3.7 (QoPrime Main Theorem, `main.tex:657–676`)**:
For `r ≤ k` (`r ≥ 1`) pairwise coprime positive group moduli `Ni : Fin r → ℕ` with product
`N = ∏ i, Ni i` satisfying `π / (4 N) ≤ ε` (in particular `π / N ≤ ε` as in Algorithm 2 line 579):
under any finite probability distribution `P` over runs `ω` where each group estimator `Mbar i ω`
has circular error `< 0.25` modulo `Ni i` except with probability at most `2 e^{-c}` (as proved by
Propositions 3.5 and 3.6), the QoPrime reconstruction outputs an angle estimate `θ̂(ω)` satisfying
`|θ̂(ω) - θ| < π / (4 N) ≤ ε` (for all interior `M ∈ [1 / 2, N - 1 / 2]`, and modulo `π / 2` for
all `M ∈ [0, N]`) with probability at least `1 - 2 k e^{-c}`. -/
theorem qoprime_main_theorem {Ω : Type*} [Finite Ω] (P : PMF Ω)
    {k r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    (Ni : Fin r → ℕ) (hNi_pos : ∀ i, Ni i ≠ 0) (hNi_cop : Pairwise (Nat.Coprime on Ni))
    {M ε c : ℝ} (hM0 : 1 / 2 ≤ M) (hM1 : M ≤ ((∏ i : Fin r, Ni i : ℕ) : ℝ) - 1 / 2)
    (hN_eps : Real.pi / (4 * ((∏ i : Fin r, Ni i : ℕ) : ℝ)) ≤ ε)
    (Mbar : Fin r → Ω → ℝ)
    (hgroup : ∀ i : Fin r,
      (P.toOuterMeasure
        {ω | ∃ j : ℤ, |Mbar i ω - (M - (j : ℝ) * (Ni i : ℝ))| < 1 / 4}ᶜ).toReal ≤
        2 * Real.exp (-c))
    (α : Ω → ℝ) (β : Fin r → Ω → ℝ)
    (hstep17 : ∀ ω,
      (∀ i : Fin r, ∃ j : ℤ, |Mbar i ω - (M - (j : ℝ) * (Ni i : ℝ))| < 1 / 4) →
      0 ≤ α ω ∧ α ω < 1 ∧ (∀ i : Fin r, |β i ω| ≤ 1 / 4) ∧
      (∀ i : Fin r, Int.fract (Mbar i ω + β i ω) = α ω)) :
    let N : ℕ := ∏ i : Fin r, Ni i
    let θHat : Ω → ℝ := fun ω ↦
      let Mi : Fin r → ℕ := fun i ↦ (⌊Mbar i ω + β i ω⌋ % (Ni i : ℤ)).toNat
      Real.pi * ((crtReconstruct Ni hNi_pos hNi_cop Mi : ℝ) + α ω) / (2 * (N : ℝ))
    1 - 2 * (k : ℝ) * Real.exp (-c) ≤
      (P.toOuterMeasure {ω | |θHat ω - Real.pi * M / (2 * (N : ℝ))| < ε}).toReal := by
  intro N θHat
  set B : Fin r → Set Ω := fun i ↦
    {ω | ∃ j : ℤ, |Mbar i ω - (M - (j : ℝ) * (Ni i : ℝ))| < 1 / 4}ᶜ
  have hsub : {ω | |θHat ω - Real.pi * M / (2 * (N : ℝ))| < ε}ᶜ ⊆ ⋃ i : Fin r, B i := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists, B, Set.mem_compl_iff, Set.mem_ofPred_eq] at hnot
    push Not at hnot
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω
    obtain ⟨hα0, hα1, hβ, hfract⟩ := hstep17 ω hnot
    have hrec := (crt_fractional_reconstruction_exact hr Ni hNi_pos hNi_cop M
      (fun i ↦ Mbar i ω) hnot hα0 hα1 (fun i ↦ β i ω) hβ hfract).2 hM0 hM1
    have hlt : |θHat ω - Real.pi * M / (2 * (N : ℝ))| < ε := lt_of_lt_of_le hrec.2 hN_eps
    linarith
  have hunion : (P.toOuterMeasure (⋃ i : Fin r, B i)).toReal ≤
      ∑ i : Fin r, (P.toOuterMeasure (B i)).toReal := by
    have hsum_le : ∀ s : Finset (Fin r),
        (P.toOuterMeasure (⋃ i ∈ s, B i)).toReal ≤ ∑ i ∈ s, (P.toOuterMeasure (B i)).toReal := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        exact (pmf_toOuterMeasure_union_toReal_le P (B a) (⋃ i ∈ s, B i)).trans
          (add_le_add le_rfl ih)
    have hfull : (⋃ i : Fin r, B i) = ⋃ i ∈ (Finset.univ : Finset (Fin r)), B i := by simp
    rw [hfull]
    exact hsum_le Finset.univ
  have hbad : (P.toOuterMeasure {ω | |θHat ω - Real.pi * M / (2 * (N : ℝ))| < ε}ᶜ).toReal ≤
      2 * (k : ℝ) * Real.exp (-c) := by
    calc (P.toOuterMeasure {ω | |θHat ω - Real.pi * M / (2 * (N : ℝ))| < ε}ᶜ).toReal
        ≤ (P.toOuterMeasure (⋃ i : Fin r, B i)).toReal :=
          ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top P _) (P.toOuterMeasure.mono hsub)
      _ ≤ ∑ i : Fin r, (P.toOuterMeasure (B i)).toReal := hunion
      _ ≤ ∑ _i : Fin r, (2 * Real.exp (-c)) := Finset.sum_le_sum fun i _ ↦ hgroup i
      _ = (r : ℝ) * (2 * Real.exp (-c)) := by simp
      _ ≤ (k : ℝ) * (2 * Real.exp (-c)) := by
          have hrkR : (r : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hrk
          nlinarith [Real.exp_pos (-c)]
      _ = 2 * (k : ℝ) * Real.exp (-c) := by ring
  rw [pmf_toOuterMeasure_compl_toReal] at hbad
  linarith

/-- **Counterexample to non-strict `≤ 0.25` error in Theorem 3.7 (`main.tex:610, 633, 650, 671`)**:
With `N₁ = 3, N₂ = 5` (`N = 15`), `M = 7.5`, `M̄₁ = 1.75` (`|1.75 - 1.5| = 0.25`),
`M̄₂ = 2.25` (`|2.25 - 2.5| = 0.25`), choosing `α = 0`, `β₁ = 0.25`, `β₂ = -0.25` satisfies
Steps 17–18 (`{M̄ᵢ + βᵢ} = 0`), yet `M₁ = ⌊2⌋ = 2`, `M₂ = ⌊2⌋ = 2`, `CRT(2, 2) = 2`, giving
reconstructed `M_crt + α = 2` at distance `5.5` from `M = 7.5` (modulo `15` as well as in `ℝ`),
breaking the `≤ 1.5` bound of `main.tex:672`. Strict `< 0.25` (proved in Lemmas 3.4 & 3.9 and
Propositions 3.5 & 3.6) eliminates this tie-breaking failure. -/
theorem qoprime_non_strict_quarter_counterexample :
    let Ni : Fin 2 → ℕ := ![3, 5]
    have hpos : ∀ i, Ni i ≠ 0 := by intro i; fin_cases i <;> decide
    have hcop : Pairwise (Nat.Coprime on Ni) := by
      intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
    let M : ℝ := 15 / 2
    let Mbar : Fin 2 → ℝ := ![7 / 4, 9 / 4]
    let β : Fin 2 → ℝ := ![1 / 4, -(1 / 4)]
    let α : ℝ := 0
    let Mi : Fin 2 → ℕ := fun i ↦ (⌊Mbar i + β i⌋ % (Ni i : ℤ)).toNat
    let Mcrt : ℕ := crtReconstruct Ni hpos hcop Mi
    (∀ i : Fin 2, ∃ k : ℤ, |Mbar i - (M - (k : ℝ) * (Ni i : ℝ))| ≤ 1 / 4) ∧
    (∀ i : Fin 2, |β i| ≤ 1 / 4 ∧ Int.fract (Mbar i + β i) = α) ∧
    Mcrt = 2 ∧
    ∀ q : ℤ, (11 / 2 : ℝ) ≤ |((Mcrt : ℝ) + α) - M - (q : ℝ) * 15| := by
  intro Ni hpos hcop M Mbar β α Mi Mcrt
  have hMcrt : Mcrt = 2 := by
    have huniq := crt_unique Ni hpos hcop Mi (m := 2) (by decide)
    symm; refine huniq fun i ↦ ?_
    fin_cases i
    · have h0 : Mbar 0 + β 0 = (2 : ℝ) := by norm_num [Mbar, β]
      have hMi0 : Mi 0 = 2 := by simp [Mi, h0, Ni]
      simp [hMi0, Ni, Nat.ModEq]
    · have h1 : Mbar 1 + β 1 = (2 : ℝ) := by norm_num [Mbar, β]
      have hMi1 : Mi 1 = 2 := by simp [Mi, h1, Ni]
      simp [hMi1, Ni, Nat.ModEq]
  refine ⟨?_, ?_, hMcrt, ?_⟩
  · intro i; fin_cases i
    · refine ⟨2, ?_⟩; norm_num [Mbar, M, Ni]
    · refine ⟨1, ?_⟩; norm_num [Mbar, M, Ni]
  · intro i; fin_cases i
    · refine ⟨by norm_num [β], ?_⟩
      change Int.fract (Mbar 0 + β 0) = α
      have h0 : Mbar 0 + β 0 = (2 : ℤ) := by norm_num [Mbar, β]
      rw [h0, Int.fract_intCast]
    · refine ⟨by norm_num [β], ?_⟩
      change Int.fract (Mbar 1 + β 1) = α
      have h1 : Mbar 1 + β 1 = (2 : ℤ) := by norm_num [Mbar, β]
      rw [h1, Int.fract_intCast]
  · intro q
    rw [hMcrt]
    dsimp only [α, M]
    rcases le_or_gt q (-1) with hle | hgt
    · have hq : (q : ℝ) ≤ -1 := by exact_mod_cast hle
      have hpos' : (11 / 2 : ℝ) ≤ ((2 : ℕ) : ℝ) + 0 - 15 / 2 - (q : ℝ) * 15 := by norm_num; linarith
      exact hpos'.trans (le_abs_self _)
    · have hge : (0 : ℤ) ≤ q := by omega
      have hq : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hge
      have hneg' : (11 / 2 : ℝ) ≤ -(((2 : ℕ) : ℝ) + 0 - 15 / 2 - (q : ℝ) * 15) := by
        norm_num; linarith
      exact hneg'.trans (neg_le_abs _)

/-- **Boundary wrap-around counterexample (`main.tex:579, 672`)**:
With `N₁ = 3, N₂ = 5` (`N = 15`) and exact boundary value `M = 0.05 ∈ [0, 0.5)` (`M̄₁ = M̄₂ = 0.05`,
zero estimation error), choosing `α = 0.9` with `β₁ = β₂ = -0.15 ∈ [-0.25, 0.25]` gives
`⌊M̄ᵢ + βᵢ⌋ = -1`, so `CRT(2, 4) = 14` and `M_crt + α = 14.9`: the circular error mod `15` is
`0.15 < 0.5`, while the ordinary real error `|14.9 - 0.05| = 14.85 > 1.5`. -/
theorem qoprime_boundary_wraparound_counterexample :
    let Ni : Fin 2 → ℕ := ![3, 5]
    have hpos : ∀ i, Ni i ≠ 0 := by intro i; fin_cases i <;> decide
    have hcop : Pairwise (Nat.Coprime on Ni) := by
      intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
    let M : ℝ := 1 / 20
    let Mbar : Fin 2 → ℝ := ![1 / 20, 1 / 20]
    let β : Fin 2 → ℝ := ![-(3 / 20), -(3 / 20)]
    let α : ℝ := 9 / 10
    let Mi : Fin 2 → ℕ := fun i ↦ (⌊Mbar i + β i⌋ % (Ni i : ℤ)).toNat
    let Mcrt : ℕ := crtReconstruct Ni hpos hcop Mi
    (∀ i : Fin 2, |Mbar i - M| = 0) ∧
    (∀ i : Fin 2, |β i| ≤ 1 / 4 ∧ Int.fract (Mbar i + β i) = α) ∧
    Mcrt = 14 ∧
    |((Mcrt : ℝ) + α) - M - 15| < 1 / 2 ∧
    (14 : ℝ) < |((Mcrt : ℝ) + α) - M| := by
  intro Ni hpos hcop M Mbar β α Mi Mcrt
  have hfl : ∀ i : Fin 2, ⌊Mbar i + β i⌋ = -1 := fun i ↦ by
    have hval : Mbar i + β i = -(1 / 10 : ℝ) := by fin_cases i <;> norm_num [Mbar, β]
    rw [hval, Int.floor_eq_iff]
    norm_num
  have hMcrt : Mcrt = 14 := by
    have huniq := crt_unique Ni hpos hcop Mi (m := 14) (by decide)
    symm; refine huniq fun i ↦ ?_
    fin_cases i
    · have hMi0 : Mi 0 = 2 := by simp [Mi, hfl 0, Ni]
      simp [hMi0, Ni, Nat.ModEq]
    · have hMi1 : Mi 1 = 4 := by simp [Mi, hfl 1, Ni]
      simp [hMi1, Ni, Nat.ModEq]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [Mbar, M], ?_, hMcrt, ?_, ?_⟩
  · intro i
    refine ⟨by fin_cases i <;> norm_num [β], ?_⟩
    rw [Int.fract, hfl i]
    fin_cases i <;> norm_num [Mbar, β, α]
  · rw [hMcrt]; norm_num [α, M]
  · rw [hMcrt]; norm_num [α, M]

/-- **Unconditional concrete non-vacuity witness for QoPrime (`Theorem 3.7`)**:
Concrete execution with `k = r = 2`, coprime odd moduli `N₁ = 3, N₂ = 5` (`N = 15`),
`M = 7.3 ∈ [0.5, 14.5]`, `M̄₁ = 1.4`, `M̄₂ = 2.2`, `α = 0.35`, `β₁ = -0.05`, `β₂ = 0.15`,
recovering `M_crt = 7`, `M_crt + α = 7.35`, `|7.35 - 7.3| = 0.05 < 1 / 2`, and angle error
`< π / 60`. -/
theorem qoprime_nonvacuity_witness :
    let Ni : Fin 2 → ℕ := ![3, 5]
    have hpos : ∀ i, Ni i ≠ 0 := by intro i; fin_cases i <;> decide
    have hcop : Pairwise (Nat.Coprime on Ni) := by
      intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
    let M : ℝ := 73 / 10
    let Mbar : Fin 2 → ℝ := ![14 / 10, 22 / 10]
    let β : Fin 2 → ℝ := ![-(1 / 20), 3 / 20]
    let α : ℝ := 7 / 20
    let Mi : Fin 2 → ℕ := fun i ↦ (⌊Mbar i + β i⌋ % (Ni i : ℤ)).toNat
    let Mcrt : ℕ := crtReconstruct Ni hpos hcop Mi
    (∀ i : Fin 2, ∃ k : ℤ, |Mbar i - (M - (k : ℝ) * (Ni i : ℝ))| < 1 / 4) ∧
    (0 ≤ α ∧ α < 1) ∧
    (∀ i : Fin 2, |β i| ≤ 1 / 4 ∧ Int.fract (Mbar i + β i) = α) ∧
    Mcrt = 7 ∧
    |Real.pi * ((Mcrt : ℝ) + α) / (2 * 15) - Real.pi * M / (2 * 15)| < Real.pi / (4 * 15) := by
  intro Ni hpos hcop M Mbar β α Mi Mcrt
  have herr : ∀ i : Fin 2, ∃ k : ℤ, |Mbar i - (M - (k : ℝ) * (Ni i : ℝ))| < 1 / 4 := by
    intro i; fin_cases i
    · exact ⟨2, by norm_num [Mbar, M, Ni]⟩
    · exact ⟨1, by norm_num [Mbar, M, Ni]⟩
  have hfl0 : ⌊Mbar 0 + β 0⌋ = 1 := by
    rw [Int.floor_eq_iff]; norm_num [Mbar, β]
  have hfl1 : ⌊Mbar 1 + β 1⌋ = 2 := by
    rw [Int.floor_eq_iff]; norm_num [Mbar, β]
  have hfract : ∀ i : Fin 2, Int.fract (Mbar i + β i) = α := fun i ↦ by
    fin_cases i
    · change Int.fract (Mbar 0 + β 0) = α
      rw [Int.fract, hfl0]; norm_num [Mbar, β, α]
    · change Int.fract (Mbar 1 + β 1) = α
      rw [Int.fract, hfl1]; norm_num [Mbar, β, α]
  have hβ : ∀ i : Fin 2, |β i| ≤ 1 / 4 := fun i ↦ by fin_cases i <;> norm_num [β]
  have hMcrt : Mcrt = 7 := by
    have huniq := crt_unique Ni hpos hcop Mi (m := 7) (by decide)
    symm; refine huniq fun i ↦ ?_
    fin_cases i
    · have hMi0 : Mi 0 = 1 := by simp [Mi, hfl0, Ni]
      simp [hMi0, Ni, Nat.ModEq]
    · have hMi1 : Mi 1 = 2 := by simp [Mi, hfl1, Ni]
      simp [hMi1, Ni, Nat.ModEq]
  have hrec := (crt_fractional_reconstruction_exact (by decide) Ni hpos hcop M Mbar herr
    (by norm_num [α]) (by norm_num [α]) β hβ hfract).2
    (by norm_num [M]) (by norm_num [M, Ni, Fin.prod_univ_two])
  refine ⟨herr, ⟨by norm_num [α], by norm_num [α]⟩, fun i ↦ ⟨hβ i, hfract i⟩, hMcrt, ?_⟩
  simpa [Ni, Fin.prod_univ_two] using hrec.2

end Papers.arxiv_2012_03348
