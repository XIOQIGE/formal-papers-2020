module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheetal Swain, Rakesh Mohanty, Debasis
   Dwibedy, "Results on Competitiveness of Online Shortest Remaining Processing Time(SRPT)
   Scheduling with Special Classes of Inputs", arXiv:2012.10307,
   https://arxiv.org/abs/2012.10307. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10307.SRPT

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Competitive Analysis of Online SRPT on Special Classes of Inputs

This module formalizes Theorems 3.1–3.5 and the special classes `S₁`–`S₅` of Swain, Mohanty, and
Dwibedy (`arXiv:2012.10307`, Section 3, `main.tex:89-181`), together with compiling
counterexamples for the intermediate formula discrepancies noted in
`Papers/arxiv_2012_10307/README.md` (`## Formalization Notes`).

## Main results

* **Theorem 3.1** (`main.tex:97-113`): `theorem_3_1`, `theorem_3_1_competitive`,
  `srptCompetitiveRatio_classS1_two_eq`, `theorem_3_1_sharp_two`, and
  `theorem_3_1_makespan_formula_counterexample`.
* **Theorem 3.2** (`main.tex:115-131`): `theorem_3_2` and `theorem_3_2_competitive`.
* **Theorem 3.3** (`main.tex:133-149`): `theorem_3_3_eq` (exact `m = n`), `theorem_3_3` (general
  `1 ≤ m ≤ n`), and `theorem_3_3_competitive`.
* **Theorem 3.4** (`main.tex:150-165`): `theorem_3_4` (general `1 ≤ m ≤ n` on literal `S₃`),
  `theorem_3_4_competitive`, `srptCompetitiveRatio_classS3_eq` (exact ratio `3/2 - 1/(2n)` on
  literal `S₃` with `m = n`), `theorem_3_4_proof_sketch_counterexample`, and
  `theorem_3_4_shifted` (exact companion `2 - 3/(n+2)` on `S₃'` with processing time `n + 2`).
* **Theorem 3.5** (`main.tex:166-181`): `theorem_3_5_eq` (exact `m = n`), `theorem_3_5` (general
  `1 ≤ m ≤ n`), and `theorem_3_5_competitive`.
* **Class `S₅`** (`main.tex:96`): `srptMakespan_classS5`, `optMakespan_classS5`, and
  `srptCompetitiveRatio_classS5`.
-/

public section

namespace Papers.arxiv_2012_10307

/-! ### Theorem 3.1 (`main.tex:97-113`): Class `S₁` with `m = 2` and even `n` -/

/-- Exact SRPT makespan on `S₁` with `m = 2` and even `n ≥ 2`: `w_SRPT = (n / 2) * n + 1`. -/
theorem srptMakespan_classS1_two {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    srptMakespan (classS1 2 n) Nat.two_pos = n / 2 * n + 1 := by
  rcases heven with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  have hsrpt := srptMakespan_uniform (m := 2) (N := k + k) (p := k + k)
    Nat.two_pos (by omega) (by omega)
  change srptMakespan (uniformInstance 2 (k + k) (k + k)) Nat.two_pos =
    (k + k) / 2 * (k + k) + 1
  rw [hsrpt]
  have hdiv1 : (k + k - 1) / 2 = k - 1 := by omega
  have hmod1 : (k + k - 1) % 2 = 1 := by omega
  have hdiv2 : (k + k) / 2 = k := by omega
  rw [hdiv1, hmod1, hdiv2]
  have hsucc : k - 1 + 1 = k := by omega
  rw [hsucc]

/-- Exact optimal offline makespan on `S₁` with `m = 2` and even `n ≥ 2`:
`w_OPT = (n / 2) * n` (`main.tex:106`). -/
theorem optMakespan_classS1_two {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    optMakespan (classS1 2 n) = n / 2 * n := by
  rcases heven with ⟨k, rfl⟩
  have hk : 0 < k := by omega
  have hmul : k + k = k * 2 := by ring
  change optMakespan (uniformInstance 2 (k + k) (k + k)) = (k + k) / 2 * (k + k)
  conv_lhs => rw [hmul]
  rw [optMakespan_uniform_mul Nat.two_pos hk]
  have hdiv : (k + k) / 2 = k := by omega
  rw [hdiv, hmul]

/-- Exact competitive ratio identity in Theorem 3.1 (`main.tex:113`):
`CR_SRPT = (n^2 + 2) / n^2 = 3 / 2 - (n^2 - 4) / (2 * n^2)`. -/
theorem srptCompetitiveRatio_classS1_two_eq {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    srptCompetitiveRatio (classS1 2 n) Nat.two_pos =
      3 / 2 - ((n : ℝ) ^ 2 - 4) / (2 * (n : ℝ) ^ 2) := by
  rw [srptCompetitiveRatio_eq_div, srptMakespan_classS1_two hn heven,
    optMakespan_classS1_two hn heven]
  rcases heven with ⟨k, rfl⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hdiv : (k + k) / 2 = k := by omega
  rw [hdiv]
  push_cast
  field_simp
  ring

/-- **Theorem 3.1** (`main.tex:97`): Algorithm SRPT is `1.5`-competitive (`3 / 2`-competitive) for
class `S₁` with `m = 2` processors and even `n ≥ 2`. -/
theorem theorem_3_1 {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    srptCompetitiveRatio (classS1 2 n) Nat.two_pos ≤ 3 / 2 := by
  rw [srptCompetitiveRatio_classS1_two_eq hn heven]
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnum : (0 : ℝ) ≤ (n : ℝ) ^ 2 - 4 := by nlinarith
  have hden : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by positivity
  have hnonneg : (0 : ℝ) ≤ ((n : ℝ) ^ 2 - 4) / (2 * (n : ℝ) ^ 2) := div_nonneg hnum hden
  linarith

/-- **Theorem 3.1** (`main.tex:97`) in `IsSRPTCompetitive` form. -/
theorem theorem_3_1_competitive {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    IsSRPTCompetitive (classS1 2 n) Nat.two_pos (3 / 2) := by
  have hopt : 0 < optMakespan (classS1 2 n) :=
    optMakespan_uniform_pos Nat.two_pos (by omega) (by omega)
  exact (isSRPTCompetitive_iff_ratio_le (classS1 2 n) Nat.two_pos hopt (3 / 2)).mpr
    (theorem_3_1 hn heven)

/-- Sharpness of Theorem 3.1 at `n = 2`: `CR_SRPT = 3 / 2`. -/
theorem theorem_3_1_sharp_two :
    srptCompetitiveRatio (classS1 2 2) Nat.two_pos = 3 / 2 := by
  rw [srptCompetitiveRatio_classS1_two_eq (by decide) ⟨1, rfl⟩]
  norm_num

/-- Counterexample to the intermediate formula `w_SRPT = (n / 2) * (n + 1)` written on
`main.tex:99, 113`: at `n = 4` (satisfying `m = 2`, `2 ≤ n`, `Even n`), the actual SRPT makespan
is `9 = 4 / 2 * 4 + 1`, not `4 / 2 * (4 + 1) = 10`. -/
theorem theorem_3_1_makespan_formula_counterexample :
    2 ≤ 4 ∧ Even 4 ∧
      srptMakespan (classS1 2 4) Nat.two_pos = 9 ∧
      srptMakespan (classS1 2 4) Nat.two_pos ≠ 4 / 2 * (4 + 1) := by
  have hmk : srptMakespan (classS1 2 4) Nat.two_pos = 9 := by
    simpa using srptMakespan_classS1_two (n := 4) (by decide) ⟨2, rfl⟩
  refine ⟨by decide, ⟨2, rfl⟩, hmk, ?_⟩
  omega

/-! ### Theorem 3.2 (`main.tex:115-131`): Class `S₁` with `m = n` -/

/-- Exact SRPT makespan on `S₁` with `m = n ≥ 1`: `w_SRPT = 2n - 1` (`main.tex:117`). -/
theorem srptMakespan_classS1_eq {n : ℕ} (hn : 1 ≤ n) :
    srptMakespan (classS1 n n) hn = 2 * n - 1 := by
  have hsrpt := srptMakespan_uniform (m := n) (N := n) (p := n) hn hn le_rfl
  change srptMakespan (uniformInstance n n n) hn = 2 * n - 1
  rw [hsrpt, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- Exact optimal offline makespan on `S₁` with `m = n ≥ 1`: `w_OPT = n` (`main.tex:124`). -/
theorem optMakespan_classS1_eq {n : ℕ} (hn : 1 ≤ n) :
    optMakespan (classS1 n n) = n := by
  change optMakespan (uniformInstance n n n) = n
  have h := optMakespan_uniform_mul (m := n) (k := 1) (p := n) hn Nat.one_pos
  simpa using h

/-- **Theorem 3.2** (`main.tex:115`): Algorithm SRPT achieves competitive ratio `2 - 1 / n` for
class `S₁` with `m = n ≥ 1`. -/
theorem theorem_3_2 {n : ℕ} (hn : 1 ≤ n) :
    srptCompetitiveRatio (classS1 n n) hn = 2 - 1 / (n : ℝ) := by
  rw [srptCompetitiveRatio_eq_div, srptMakespan_classS1_eq hn, optMakespan_classS1_eq hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsub : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [hsub]
  field_simp

/-- **Theorem 3.2** (`main.tex:115`) in `IsSRPTCompetitive` form. -/
theorem theorem_3_2_competitive {n : ℕ} (hn : 1 ≤ n) :
    IsSRPTCompetitive (classS1 n n) hn (2 - 1 / (n : ℝ)) := by
  have hopt : 0 < optMakespan (classS1 n n) := optMakespan_uniform_pos hn hn hn
  exact (isSRPTCompetitive_iff_ratio_le (classS1 n n) hn hopt _).mpr (le_of_eq (theorem_3_2 hn))

/-! ### Theorem 3.3 (`main.tex:133-149`): Class `S₂` -/

/-- Exact SRPT makespan on `S₂` with `m = n ≥ 1`: `w_SRPT = 2n` (`main.tex:135`). -/
theorem srptMakespan_classS2_eq {n : ℕ} (hn : 1 ≤ n) :
    srptMakespan (classS2 n n) hn = 2 * n := by
  have hsrpt := srptMakespan_uniform (m := n) (N := n) (p := n + 1) hn hn (by omega)
  change srptMakespan (uniformInstance n n (n + 1)) hn = 2 * n
  rw [hsrpt, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- Exact optimal offline makespan on `S₂` with `m = n ≥ 1`: `w_OPT = n + 1` (`main.tex:142`). -/
theorem optMakespan_classS2_eq {n : ℕ} (hn : 1 ≤ n) :
    optMakespan (classS2 n n) = n + 1 := by
  change optMakespan (uniformInstance n n (n + 1)) = n + 1
  have h := optMakespan_uniform_mul (m := n) (k := 1) (p := n + 1) hn Nat.one_pos
  simpa using h

/-- **Theorem 3.3** (`main.tex:133, 149`, exact case `m = n`): Algorithm SRPT achieves exact
competitive ratio `2 - 2 / (n + 1)` for class `S₂` with `m = n ≥ 1`. -/
theorem theorem_3_3_eq {n : ℕ} (hn : 1 ≤ n) :
    srptCompetitiveRatio (classS2 n n) hn = 2 - 2 / ((n : ℝ) + 1) := by
  rw [srptCompetitiveRatio_eq_div, srptMakespan_classS2_eq hn, optMakespan_classS2_eq hn]
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  push_cast
  field_simp
  ring

/-- **Theorem 3.3** (`main.tex:133`, general `1 ≤ m ≤ n`): Algorithm SRPT is
`(2 - 2 / (n + 1))`-competitive for class `S₂` for every number of processors `1 ≤ m ≤ n`,
attaining equality at `m = n`. -/
theorem theorem_3_3 {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    srptCompetitiveRatio (classS2 m n) hm ≤ 2 - 2 / ((n : ℝ) + 1) := by
  set q := (n - 1) / m
  set r := (n - 1) % m
  have hr : r < m := Nat.mod_lt (n - 1) hm
  have hdm : q * m + r = n - 1 := by rw [mul_comm]; exact Nat.div_add_mod (n - 1) m
  have hn_eq : n = q * m + r + 1 := by omega
  rcases Nat.eq_zero_or_pos q with hq0 | hqpos
  · have hmeq : m = n := by rw [hq0] at hn_eq; omega
    subst hmeq
    exact le_of_eq (theorem_3_3_eq hm)
  · set q' := q - 1
    have hq_eq : q = q' + 1 := by omega
    have hsrpt : srptMakespan (classS2 m n) hm = (q + 1) * (n + 1) + r := by
      have h := srptMakespan_uniform (m := m) (N := n) (p := n + 1) hm (by omega) (by omega)
      simpa [q, r] using h
    have hvol : n * (n + 1) ≤ m * optMakespan (classS2 m n) :=
      mul_optMakespan_ge_uniform hm
    have hopt_pos : 0 < optMakespan (classS2 m n) :=
      optMakespan_uniform_pos hm (by omega) (Nat.succ_pos n)
    have hpoly :
        m * ((q + 1) * (n + 1) + r) +
          (q' * (q' + 1) * m ^ 2 + (3 * q' * r + 2 * q' + r) * m + 2 * (r + 1) ^ 2) =
        2 * n ^ 2 := by
      rw [hn_eq, hq_eq]
      ring
    have hnat : m * ((q + 1) * (n + 1) + r) ≤ 2 * n * n := by nlinarith
    have hcross : m * (srptMakespan (classS2 m n) hm * (n + 1)) ≤
        m * (2 * n * optMakespan (classS2 m n)) := by
      rw [hsrpt]
      calc
        m * (((q + 1) * (n + 1) + r) * (n + 1))
            = (m * ((q + 1) * (n + 1) + r)) * (n + 1) := by ring
        _ ≤ (2 * n * n) * (n + 1) := Nat.mul_le_mul_right (n + 1) hnat
        _ = 2 * n * (n * (n + 1)) := by ring
        _ ≤ 2 * n * (m * optMakespan (classS2 m n)) := Nat.mul_le_mul_left (2 * n) hvol
        _ = m * (2 * n * optMakespan (classS2 m n)) := by ring
    have hcancel : srptMakespan (classS2 m n) hm * (n + 1) ≤
        2 * n * optMakespan (classS2 m n) := Nat.le_of_mul_le_mul_left hcross hm
    have hreal : (srptMakespan (classS2 m n) hm : ℝ) * ((n : ℝ) + 1) ≤
        2 * (n : ℝ) * (optMakespan (classS2 m n) : ℝ) := by
      exact_mod_cast hcancel
    have hopt_r : (0 : ℝ) < (optMakespan (classS2 m n) : ℝ) := by exact_mod_cast hopt_pos
    have hn1_r : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [srptCompetitiveRatio_eq_div]
    have hrhs : (2 : ℝ) - 2 / ((n : ℝ) + 1) = (2 * (n : ℝ)) / ((n : ℝ) + 1) := by
      field_simp
      ring
    rw [hrhs, div_le_div_iff₀ hopt_r hn1_r]
    linarith

/-- **Theorem 3.3** (`main.tex:133`) in `IsSRPTCompetitive` form for all `1 ≤ m ≤ n`. -/
theorem theorem_3_3_competitive {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    IsSRPTCompetitive (classS2 m n) hm (2 - 2 / ((n : ℝ) + 1)) := by
  have hopt : 0 < optMakespan (classS2 m n) :=
    optMakespan_uniform_pos hm (by omega) (Nat.succ_pos n)
  exact (isSRPTCompetitive_iff_ratio_le (classS2 m n) hm hopt _).mpr (theorem_3_3 hm hmn)

/-! ### Theorem 3.4 (`main.tex:150-165`): Class `S₃` and Shifted Companion `S₃'` -/

/-- Exact SRPT makespan on literal `S₃` (`n` jobs of processing time `2n`) with `m = n ≥ 1`:
`w_SRPT = 3n - 1`. -/
theorem srptMakespan_classS3_eq {n : ℕ} (hn : 1 ≤ n) :
    srptMakespan (classS3 n n) hn = 3 * n - 1 := by
  have hsrpt := srptMakespan_uniform (m := n) (N := n) (p := 2 * n) hn hn (by omega)
  change srptMakespan (uniformInstance n n (2 * n)) hn = 3 * n - 1
  rw [hsrpt, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- Exact optimal offline makespan on literal `S₃` (`n` jobs of processing time `2n`) with
`m = n ≥ 1`: `w_OPT = 2n`. -/
theorem optMakespan_classS3_eq {n : ℕ} (hn : 1 ≤ n) :
    optMakespan (classS3 n n) = 2 * n := by
  change optMakespan (uniformInstance n n (2 * n)) = 2 * n
  have h := optMakespan_uniform_mul (m := n) (k := 1) (p := 2 * n) hn Nat.one_pos
  simpa using h

/-- Exact competitive ratio on literal `S₃` (`n` jobs of processing time `2n`) with `m = n ≥ 1`:
`CR_SRPT = (3n - 1) / (2n) = 3 / 2 - 1 / (2n)`. -/
theorem srptCompetitiveRatio_classS3_eq {n : ℕ} (hn : 1 ≤ n) :
    srptCompetitiveRatio (classS3 n n) hn = 3 / 2 - 1 / (2 * (n : ℝ)) := by
  rw [srptCompetitiveRatio_eq_div, srptMakespan_classS3_eq hn, optMakespan_classS3_eq hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsub : ((3 * n - 1 : ℕ) : ℝ) = 3 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [hsub]
  push_cast
  field_simp

/-- **Theorem 3.4** (`main.tex:150`, general `1 ≤ m ≤ n` on literal `S₃`): Algorithm SRPT is
`(2 - 3 / (n + 2))`-competitive for class `S₃` (`n` jobs of processing time `2n`) for every
`1 ≤ m ≤ n`. -/
theorem theorem_3_4 {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    srptCompetitiveRatio (classS3 m n) hm ≤ 2 - 3 / ((n : ℝ) + 2) := by
  have hopt_pos : 0 < optMakespan (classS3 m n) :=
    optMakespan_uniform_pos hm (by omega) (by omega)
  have hopt_r : (0 : ℝ) < (optMakespan (classS3 m n) : ℝ) := by exact_mod_cast hopt_pos
  have hn2_r : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hrhs : (2 : ℝ) - 3 / ((n : ℝ) + 2) = (2 * (n : ℝ) + 1) / ((n : ℝ) + 2) := by
    field_simp
    ring
  rw [srptCompetitiveRatio_eq_div, hrhs, div_le_div_iff₀ hopt_r hn2_r]
  suffices hnat : srptMakespan (classS3 m n) hm * (n + 2) ≤
      (2 * n + 1) * optMakespan (classS3 m n) by
    exact_mod_cast hnat
  set q := (n - 1) / m
  set r := (n - 1) % m
  have hr : r < m := Nat.mod_lt (n - 1) hm
  have hdm : q * m + r = n - 1 := by rw [mul_comm]; exact Nat.div_add_mod (n - 1) m
  have hn_eq : n = q * m + r + 1 := by omega
  have hsrpt : srptMakespan (classS3 m n) hm = (q + 1) * (2 * n) + r := by
    have h := srptMakespan_uniform (m := m) (N := n) (p := 2 * n) hm (by omega) (by omega)
    simpa [q, r] using h
  have hvol : n * (2 * n) ≤ m * optMakespan (classS3 m n) :=
    mul_optMakespan_ge_uniform hm
  by_cases hm1 : m = 1
  · subst hm1
    have hsrpt1 : srptMakespan (classS3 1 n) Nat.one_pos = n * (2 * n) := by
      rw [hsrpt]
      have hq1 : q = n - 1 := by omega
      have hr1 : r = 0 := by omega
      rw [hq1, hr1]
      have : n - 1 + 1 = n := by omega
      rw [this, add_zero]
    rw [hsrpt1]
    have hopt1 : n * (2 * n) ≤ optMakespan (classS3 1 n) := by simpa using hvol
    have hcmp : n + 2 ≤ 2 * n + 1 := by omega
    calc
      n * (2 * n) * (n + 2)
          = (n + 2) * (n * (2 * n)) := by ring
      _ ≤ (2 * n + 1) * optMakespan (classS3 1 n) := Nat.mul_le_mul hcmp hopt1
  · have hm2 : 2 ≤ m := by omega
    rcases q with _ | _ | q'
    · have hmeq : m = n := by rw [zero_mul, zero_add] at hn_eq; omega
      subst hmeq
      rw [srptMakespan_classS3_eq hm, optMakespan_classS3_eq hm]
      have hsub : (3 * m - 1) * (m + 2) + (m + 2) = 3 * m * (m + 2) := by
        have : 3 * m - 1 + 1 = 3 * m := by omega
        calc
          (3 * m - 1) * (m + 2) + (m + 2) = (3 * m - 1 + 1) * (m + 2) := by ring
          _ = 3 * m * (m + 2) := by rw [this]
      nlinarith
    · have hopt_lb : 2 * n + 2 * r + 3 ≤ optMakespan (classS3 m n) := by
        have hstrict : m * (2 * n + 2 * r + 2) < n * (2 * n) := by
          have hident : m * (2 * n + 2 * r + 2) + 2 * (r + 1) ^ 2 = n * (2 * n) := by
            have hn1 : n = m + r + 1 := by omega
            rw [hn1]
            ring
          nlinarith
        have hlt : m * (2 * n + 2 * r + 2) < m * optMakespan (classS3 m n) :=
          lt_of_lt_of_le hstrict hvol
        have hlt' : 2 * n + 2 * r + 2 < optMakespan (classS3 m n) :=
          Nat.lt_of_mul_lt_mul_left hlt
        omega
      rw [hsrpt]
      have h1 : ((1 + 1) * (2 * n) + r) * (n + 2) ≤ (2 * n + 1) * (2 * n + 2 * r + 3) := by
        nlinarith
      exact h1.trans (Nat.mul_le_mul_left (2 * n + 1) hopt_lb)
    · have hn4 : 4 ≤ n := by nlinarith
      have hpoly :
          m * ((q' + 2 + 1) * (2 * n) + r) +
            ((q' + 2) * q' * m ^ 2 + (4 * q' * (r + 1) + 5 * r + 6) * m + 3 * (r + 1) ^ 2) =
          3 * n ^ 2 := by
        rw [hn_eq]
        ring
      have hnat3 : m * ((q' + 2 + 1) * (2 * n) + r) ≤ 3 * n ^ 2 := by omega
      have hcross : 2 * m * (srptMakespan (classS3 m n) hm * (n + 2)) ≤
          2 * m * ((2 * n + 1) * optMakespan (classS3 m n)) := by
        rw [hsrpt]
        have h34 : 3 * (n + 2) ≤ 2 * (2 * n + 1) := by omega
        calc
          2 * m * (((q' + 2 + 1) * (2 * n) + r) * (n + 2))
              = 2 * (n + 2) * (m * ((q' + 2 + 1) * (2 * n) + r)) := by ring
          _ ≤ 2 * (n + 2) * (3 * n ^ 2) := Nat.mul_le_mul_left _ hnat3
          _ = (3 * (n + 2)) * (n * (2 * n)) := by ring
          _ ≤ (2 * (2 * n + 1)) * (m * optMakespan (classS3 m n)) :=
              Nat.mul_le_mul h34 hvol
          _ = 2 * m * ((2 * n + 1) * optMakespan (classS3 m n)) := by ring
      exact Nat.le_of_mul_le_mul_left hcross (by omega)

/-- **Theorem 3.4** (`main.tex:150`) in `IsSRPTCompetitive` form for all `1 ≤ m ≤ n`. -/
theorem theorem_3_4_competitive {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    IsSRPTCompetitive (classS3 m n) hm (2 - 3 / ((n : ℝ) + 2)) := by
  have hopt : 0 < optMakespan (classS3 m n) :=
    optMakespan_uniform_pos hm (by omega) (by omega)
  exact (isSRPTCompetitive_iff_ratio_le (classS3 m n) hm hopt _).mpr (theorem_3_4 hm hmn)

/-- Counterexample to the proof-sketch equations `w_SRPT = 2n + 1`, `w_OPT = n + 2`, and
`CR_SRPT = 2 - 3 / (n + 2)` (`main.tex:151, 158, 165`) on literal class `S₃` (`n` jobs of
processing time `2n`): at `m = n = 3` (all standing constraints satisfied), `w_SRPT = 8 ≠ 7`,
`w_OPT = 6 ≠ 5`, and `CR_SRPT = 4 / 3 ≠ 7 / 5 = 2 - 3 / 5`. -/
theorem theorem_3_4_proof_sketch_counterexample :
    srptMakespan (classS3 3 3) (by decide) = 8 ∧
      srptMakespan (classS3 3 3) (by decide) ≠ 2 * 3 + 1 ∧
      optMakespan (classS3 3 3) = 6 ∧
      optMakespan (classS3 3 3) ≠ 3 + 2 ∧
      srptCompetitiveRatio (classS3 3 3) (by decide) = 4 / 3 ∧
      srptCompetitiveRatio (classS3 3 3) (by decide) ≠ 2 - 3 / ((3 : ℝ) + 2) := by
  have hsrpt : srptMakespan (classS3 3 3) (by decide) = 8 := by
    simpa using srptMakespan_classS3_eq (n := 3) (by decide)
  have hopt : optMakespan (classS3 3 3) = 6 := by
    simpa using optMakespan_classS3_eq (n := 3) (by decide)
  have hcr : srptCompetitiveRatio (classS3 3 3) (by decide) = 4 / 3 := by
    rw [srptCompetitiveRatio_classS3_eq (n := 3) (by decide)]
    norm_num
  refine ⟨hsrpt, by omega, hopt, by omega, hcr, ?_⟩
  rw [hcr]
  norm_num

/-- Exact SRPT makespan on shifted companion class `S₃'` (`n` jobs of processing time `n + 2`)
with `m = n ≥ 1`: `w_SRPT = 2n + 1`, matching `main.tex:151`. -/
theorem srptMakespan_classS3Shifted_eq {n : ℕ} (hn : 1 ≤ n) :
    srptMakespan (classS3Shifted n n) hn = 2 * n + 1 := by
  have hsrpt := srptMakespan_uniform (m := n) (N := n) (p := n + 2) hn hn (by omega)
  change srptMakespan (uniformInstance n n (n + 2)) hn = 2 * n + 1
  rw [hsrpt, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- Exact optimal offline makespan on shifted companion class `S₃'` (`n` jobs of processing time
`n + 2`) with `m = n ≥ 1`: `w_OPT = n + 2`, matching `main.tex:158`. -/
theorem optMakespan_classS3Shifted_eq {n : ℕ} (hn : 1 ≤ n) :
    optMakespan (classS3Shifted n n) = n + 2 := by
  change optMakespan (uniformInstance n n (n + 2)) = n + 2
  have h := optMakespan_uniform_mul (m := n) (k := 1) (p := n + 2) hn Nat.one_pos
  simpa using h

/-- Companion exact competitive ratio on `S₃'` (`n` jobs of processing time `n + 2`, `m = n ≥ 1`),
matching `main.tex:150-165`: `CR_SRPT = (2n + 1) / (n + 2) = 2 - 3 / (n + 2)`. -/
theorem theorem_3_4_shifted {n : ℕ} (hn : 1 ≤ n) :
    srptCompetitiveRatio (classS3Shifted n n) hn = 2 - 3 / ((n : ℝ) + 2) := by
  rw [srptCompetitiveRatio_eq_div, srptMakespan_classS3Shifted_eq hn,
    optMakespan_classS3Shifted_eq hn]
  have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  push_cast
  field_simp
  ring

/-! ### Theorem 3.5 (`main.tex:166-181`): Class `S₄` -/

/-- Exact SRPT makespan on `S₄` (`2n` jobs of processing time `n`) with `m = n ≥ 1`:
`w_SRPT = 3n - 1` (`main.tex:167`). -/
theorem srptMakespan_classS4_eq {n : ℕ} (hn : 1 ≤ n) :
    srptMakespan (classS4 n n) hn = 3 * n - 1 := by
  have hsrpt := srptMakespan_uniform (m := n) (N := 2 * n) (p := n) hn (by omega) le_rfl
  change srptMakespan (uniformInstance n (2 * n) n) hn = 3 * n - 1
  rw [hsrpt]
  have hrew : 2 * n - 1 = n * 1 + (n - 1) := by omega
  have hdiv : (2 * n - 1) / n = 1 := by
    rw [hrew, Nat.mul_add_div hn, Nat.div_eq_of_lt (by omega), add_zero]
  have hmod : (2 * n - 1) % n = n - 1 := by
    rw [hrew, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hdiv, hmod]
  omega

/-- Exact optimal offline makespan on `S₄` (`2n` jobs of processing time `n`) with `m = n ≥ 1`:
`w_OPT = 2n` (`main.tex:174`). -/
theorem optMakespan_classS4_eq {n : ℕ} (hn : 1 ≤ n) :
    optMakespan (classS4 n n) = 2 * n := by
  change optMakespan (uniformInstance n (2 * n) n) = 2 * n
  exact optMakespan_uniform_mul (m := n) (k := 2) (p := n) hn Nat.two_pos

/-- **Theorem 3.5** (`main.tex:166, 181`, exact case `m = n`): Algorithm SRPT achieves exact
competitive ratio `3 / 2 - 1 / (2n)` for class `S₄` with `m = n ≥ 1`. -/
theorem theorem_3_5_eq {n : ℕ} (hn : 1 ≤ n) :
    srptCompetitiveRatio (classS4 n n) hn = 3 / 2 - 1 / (2 * (n : ℝ)) := by
  rw [srptCompetitiveRatio_eq_div, srptMakespan_classS4_eq hn, optMakespan_classS4_eq hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsub : ((3 * n - 1 : ℕ) : ℝ) = 3 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [hsub]
  push_cast
  field_simp

/-- **Theorem 3.5** (`main.tex:166`, general `1 ≤ m ≤ n`): Algorithm SRPT is
`(3 / 2 - 1 / (2n))`-competitive for class `S₄` for every number of processors `1 ≤ m ≤ n`,
attaining equality at `m = n`. -/
theorem theorem_3_5 {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    srptCompetitiveRatio (classS4 m n) hm ≤ 3 / 2 - 1 / (2 * (n : ℝ)) := by
  set q := (2 * n - 1) / m
  set r := (2 * n - 1) % m
  have hdm : q * m + r = 2 * n - 1 := by rw [mul_comm]; exact Nat.div_add_mod (2 * n - 1) m
  have h2n : q * m + r + 1 = 2 * n := by omega
  have hsrpt : srptMakespan (classS4 m n) hm = (q + 1) * n + r := by
    have h := srptMakespan_uniform (m := m) (N := 2 * n) (p := n) hm (by omega) hmn
    simpa [q, r] using h
  have hvol : 2 * n * n ≤ m * optMakespan (classS4 m n) :=
    mul_optMakespan_ge_uniform hm
  have hopt_pos : 0 < optMakespan (classS4 m n) :=
    optMakespan_uniform_pos hm (by omega) (by omega)
  have hident : m * ((q + 1) * n + r) + n + (n - m) * (n + r) = 3 * n ^ 2 := by
    have h2n_z : (q : ℤ) * (m : ℤ) + (r : ℤ) + 1 = 2 * (n : ℤ) := by exact_mod_cast h2n
    zify [hmn]
    calc
      (m : ℤ) * (((q : ℤ) + 1) * (n : ℤ) + (r : ℤ)) + (n : ℤ) +
          ((n : ℤ) - (m : ℤ)) * ((n : ℤ) + (r : ℤ))
          = ((q : ℤ) * (m : ℤ) + (r : ℤ) + 1) * (n : ℤ) + (n : ℤ) ^ 2 := by ring
      _ = (2 * (n : ℤ)) * (n : ℤ) + (n : ℤ) ^ 2 := by rw [h2n_z]
      _ = 3 * (n : ℤ) ^ 2 := by ring
  have hnat : m * ((q + 1) * n + r) ≤ n * (3 * n - 1) := by
    have h3 : n * (3 * n - 1) + n = 3 * n ^ 2 := by
      have : 3 * n - 1 + 1 = 3 * n := by omega
      calc
        n * (3 * n - 1) + n = n * (3 * n - 1 + 1) := by ring
        _ = n * (3 * n) := by rw [this]
        _ = 3 * n ^ 2 := by ring
    omega
  have hcross : m * (srptMakespan (classS4 m n) hm * (2 * n)) ≤
      m * ((3 * n - 1) * optMakespan (classS4 m n)) := by
    rw [hsrpt]
    calc
      m * (((q + 1) * n + r) * (2 * n))
          = (m * ((q + 1) * n + r)) * (2 * n) := by ring
      _ ≤ (n * (3 * n - 1)) * (2 * n) := Nat.mul_le_mul_right (2 * n) hnat
      _ = (3 * n - 1) * (2 * n * n) := by ring
      _ ≤ (3 * n - 1) * (m * optMakespan (classS4 m n)) := Nat.mul_le_mul_left _ hvol
      _ = m * ((3 * n - 1) * optMakespan (classS4 m n)) := by ring
  have hcancel : srptMakespan (classS4 m n) hm * (2 * n) ≤
      (3 * n - 1) * optMakespan (classS4 m n) := Nat.le_of_mul_le_mul_left hcross hm
  have hreal : (srptMakespan (classS4 m n) hm : ℝ) * (2 * (n : ℝ)) ≤
      (3 * (n : ℝ) - 1) * (optMakespan (classS4 m n) : ℝ) := by
    have hsub : ((3 * n - 1 : ℕ) : ℝ) = 3 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    rw [← hsub]
    exact_mod_cast hcancel
  have hopt_r : (0 : ℝ) < (optMakespan (classS4 m n) : ℝ) := by exact_mod_cast hopt_pos
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h2n_r : (0 : ℝ) < 2 * (n : ℝ) := by linarith
  rw [srptCompetitiveRatio_eq_div]
  have hrhs : (3 : ℝ) / 2 - 1 / (2 * (n : ℝ)) = (3 * (n : ℝ) - 1) / (2 * (n : ℝ)) := by
    field_simp
  rw [hrhs, div_le_div_iff₀ hopt_r h2n_r]
  linarith

/-- **Theorem 3.5** (`main.tex:166`) in `IsSRPTCompetitive` form for all `1 ≤ m ≤ n`. -/
theorem theorem_3_5_competitive {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    IsSRPTCompetitive (classS4 m n) hm (3 / 2 - 1 / (2 * (n : ℝ))) := by
  have hopt : 0 < optMakespan (classS4 m n) :=
    optMakespan_uniform_pos hm (by omega) (by omega)
  exact (isSRPTCompetitive_iff_ratio_le (classS4 m n) hm hopt _).mpr (theorem_3_5 hm hmn)

/-! ### Class `S₅` (`main.tex:96`): `2n` jobs, `n` processors, processing time `2n` -/

/-- Exact SRPT makespan on `S₅` (`2n` jobs on `n ≥ 1` processors, each of processing time `2n`):
`w_SRPT = 5n - 1`. -/
theorem srptMakespan_classS5 {n : ℕ} (hn : 1 ≤ n) :
    srptMakespan (classS5 n) hn = 5 * n - 1 := by
  have hsrpt := srptMakespan_uniform (m := n) (N := 2 * n) (p := 2 * n) hn (by omega) (by omega)
  change srptMakespan (uniformInstance n (2 * n) (2 * n)) hn = 5 * n - 1
  rw [hsrpt]
  have hrew : 2 * n - 1 = n * 1 + (n - 1) := by omega
  have hdiv : (2 * n - 1) / n = 1 := by
    rw [hrew, Nat.mul_add_div hn, Nat.div_eq_of_lt (by omega), add_zero]
  have hmod : (2 * n - 1) % n = n - 1 := by
    rw [hrew, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hdiv, hmod]
  omega

/-- Exact optimal offline makespan on `S₅` (`2n` jobs on `n ≥ 1` processors, each of processing
time `2n`): `w_OPT = 4n`. -/
theorem optMakespan_classS5 {n : ℕ} (hn : 1 ≤ n) :
    optMakespan (classS5 n) = 4 * n := by
  change optMakespan (uniformInstance n (2 * n) (2 * n)) = 4 * n
  have h := optMakespan_uniform_mul (m := n) (k := 2) (p := 2 * n) hn Nat.two_pos
  omega

/-- Exact competitive ratio on class `S₅` (`main.tex:96`):
`CR_SRPT = (5n - 1) / (4n) = 5 / 4 - 1 / (4n)`. -/
theorem srptCompetitiveRatio_classS5 {n : ℕ} (hn : 1 ≤ n) :
    srptCompetitiveRatio (classS5 n) hn = 5 / 4 - 1 / (4 * (n : ℝ)) := by
  rw [srptCompetitiveRatio_eq_div, srptMakespan_classS5 hn, optMakespan_classS5 hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsub : ((5 * n - 1 : ℕ) : ℝ) = 5 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [hsub]
  push_cast
  field_simp

/-! ### Non-degenerate intended-domain witnesses -/

/-- Non-degenerate concrete witnesses confirming exact SRPT and OPT makespans and competitive
ratios across all five classes `S₁`–`S₅` on non-trivial instances (`n = 4, m = 2` and
`n = 3, m = 3`). -/
theorem nondegenerate_scheduling_witnesses :
    srptMakespan (classS1 2 4) Nat.two_pos = 9 ∧
      optMakespan (classS1 2 4) = 8 ∧
      srptCompetitiveRatio (classS1 2 4) Nat.two_pos = 9 / 8 ∧
      srptMakespan (classS1 3 3) (by decide) = 5 ∧
      optMakespan (classS1 3 3) = 3 ∧
      srptMakespan (classS2 3 3) (by decide) = 6 ∧
      optMakespan (classS2 3 3) = 4 ∧
      srptMakespan (classS3 3 3) (by decide) = 8 ∧
      optMakespan (classS3 3 3) = 6 ∧
      srptMakespan (classS4 3 3) (by decide) = 8 ∧
      optMakespan (classS4 3 3) = 6 ∧
      srptMakespan (classS5 3) (by decide) = 14 ∧
      optMakespan (classS5 3) = 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using srptMakespan_classS1_two (n := 4) (by decide) ⟨2, rfl⟩
  · simpa using optMakespan_classS1_two (n := 4) (by decide) ⟨2, rfl⟩
  · rw [srptCompetitiveRatio_classS1_two_eq (n := 4) (by decide) ⟨2, rfl⟩]; norm_num
  · simpa using srptMakespan_classS1_eq (n := 3) (by decide)
  · simpa using optMakespan_classS1_eq (n := 3) (by decide)
  · simpa using srptMakespan_classS2_eq (n := 3) (by decide)
  · simpa using optMakespan_classS2_eq (n := 3) (by decide)
  · simpa using srptMakespan_classS3_eq (n := 3) (by decide)
  · simpa using optMakespan_classS3_eq (n := 3) (by decide)
  · simpa using srptMakespan_classS4_eq (n := 3) (by decide)
  · simpa using optMakespan_classS4_eq (n := 3) (by decide)
  · simpa using srptMakespan_classS5 (n := 3) (by decide)
  · simpa using optMakespan_classS5 (n := 3) (by decide)

end Papers.arxiv_2012_10307
