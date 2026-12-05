module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Diab,
   "Sequence elimination function and the formulas of prime numbers",
   arXiv:2012.03052v3, https://arxiv.org/abs/2012.03052v3 (DOI: 10.17654/ME021010007).
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2012_03052.Elimination

/-!
# Explicit Small-Prime Interval Formulas (`arXiv:2012.03052v3`, Sections 3.1–3.4)

Lean 4 formalization of Sections 3.1–3.4 (Eqs. `(3.1)`–`(3.9)`) of Ahmed Diab,
*Sequence elimination function and the formulas of prime numbers*
(`Sequence_elimination_function_and_the_formulas_of_prime_numbers.tex`, `arXiv:2012.03052v3`),
establishing the explicit SEF formulas for primes `2`, `3`, `5`, and `7`, their explicit `isef`
inverses, and their prime-interval characterizations.
## Source correspondence

- Section 3:
  - Subsection 3.1 (Eqs. `(3.1)`–`(3.2)`): `formulaEq14`, `formulaEq15`, `invFormulaEq15`,
    and `formulaEq15_interval` for `]2, 3^2[`.
  - Subsection 3.2 (Eqs. `(3.3)`–`(3.4)`): `stepEq16`, `formulaEq17`, `invFormulaEq17`,
    and `formulaEq17_interval` for `]3, 5^2[`.
  - Subsection 3.3 (Eqs. `(3.5)`–`(3.8)`): `stepEq18`, `formulaEq19`, `invFormulaEq19`,
    `formulaEq19_at_seven`, `stepEq20`, `formulaEq21`, `invFormulaEq21`, and
    `formulaEq21_interval` for `]5, 7^2[`.
  - Subsection 3.4 (Eq. `(3.9)`): `kEq22`, `bEq22`, `formulaEq22`, `invFormulaEq22`,
    and `formulaEq22_interval` for `]7, 11^2[`.
- Section 3.5: `formulaEq15_interval`, `formulaEq17_interval`, `formulaEq19_interval`,
  `formulaEq21_interval`, and `formulaEq22_interval`.
-/

public section

namespace Papers.«arxiv_2012_03052»

private lemma add_zsmul_period {f : ℤ → ℤ} {d M : ℤ}
    (hper : ∀ n : ℤ, f (n + d) = f n + M) (k n : ℤ) :
    f (n + k * d) = f n + k * M := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 : n + ((k : ℤ) + 1) * d = (n + (k : ℤ) * d) + d := by ring
    rw [h1, hper, ih]
    ring
  | pred k ih =>
    have h1 : n + (-(k : ℤ) - 1) * d + d = n + (-(k : ℤ)) * d := by ring
    have h2 := hper (n + (-(k : ℤ) - 1) * d)
    rw [h1, ih] at h2
    linarith

private lemma dvd_periodic_iff {f : ℤ → ℤ} {d M q s : ℤ} (hd : 0 < d)
    (hper : ∀ n : ℤ, f (n + d) = f n + M) (hq : q ∣ M) (xs : List ℤ)
    (hbase : ∀ r ∈ List.range d.toNat,
      (q ∣ f (r : ℤ) - s) ↔ ¬ (∀ x ∈ xs, ¬ (d ∣ (r : ℤ) - x))) (m : ℤ) :
    (q ∣ f m - s) ↔ ¬ (∀ x ∈ xs, ¬ (d ∣ m - x)) := by
  have hr_nonneg : 0 ≤ m % d := Int.emod_nonneg m hd.ne'
  have hr_lt : m % d < d := Int.emod_lt_of_pos m hd
  have hr_nat : (m % d).toNat < d.toNat := by omega
  have hr_cast : (((m % d).toNat : ℤ)) = m % d := Int.toNat_of_nonneg hr_nonneg
  have hm_eq : m = m % d + (m / d) * d := by
    have h := Int.mul_ediv_add_emod m d
    linarith
  have hf_eq : f m = f (m % d) + (m / d) * M := by
    conv_lhs => rw [hm_eq]
    exact add_zsmul_period hper (m / d) (m % d)
  have hq_mul : q ∣ (m / d) * M := dvd_mul_of_dvd_right hq (m / d)
  have hdvd_lhs : (q ∣ f m - s) ↔ (q ∣ f (m % d) - s) := by
    rw [hf_eq, show f (m % d) + (m / d) * M - s = (f (m % d) - s) + (m / d) * M by ring]
    exact Int.dvd_add_left hq_mul
  have hdvd_rhs : (∀ x ∈ xs, ¬ (d ∣ m - x)) ↔ (∀ x ∈ xs, ¬ (d ∣ m % d - x)) := by
    refine forall₂_congr fun x _ ↦ not_congr ?_
    have hmx : m - x = (m % d - x) + (m / d) * d := by linarith
    rw [hmx]
    exact Int.dvd_add_left (dvd_mul_left d (m / d))
  rw [hdvd_lhs, hdvd_rhs, ← hr_cast]
  exact hbase (m % d).toNat (List.mem_range.mpr hr_nat)

private lemma comp_pos_image_eq {fg g h : ℤ → ℤ} {S Q : ℤ → Prop} (R : ℤ → Prop)
    (hfg : ∀ n : ℤ, fg n = g (h n))
    (hg : g '' {n : ℤ | 1 ≤ n} = {p : ℤ | S p})
    (hh : h '' {n : ℤ | 1 ≤ n} = {m : ℤ | 1 ≤ m ∧ Q m})
    (hQR : ∀ m : ℤ, Q m ↔ R (g m)) :
    fg '' {n : ℤ | 1 ≤ n} = {p : ℤ | S p ∧ R p} := by
  have hcomp : fg '' {n : ℤ | 1 ≤ n} = g '' {m : ℤ | 1 ≤ m ∧ Q m} := by
    have hfun : fg = g ∘ h := funext hfg
    rw [hfun, Set.image_comp, hh]
  rw [hcomp]
  ext p
  constructor
  · rintro ⟨m, ⟨hm1, hmQ⟩, rfl⟩
    have hgm : g m ∈ {p : ℤ | S p} := by
      rw [← hg]
      exact ⟨m, hm1, rfl⟩
    exact ⟨hgm, (hQR m).mp hmQ⟩
  · rintro ⟨hpS, hpR⟩
    have hpS' : p ∈ {p : ℤ | S p} := hpS
    rw [← hg] at hpS'
    obtain ⟨m, hm1, rfl⟩ := hpS'
    exact ⟨m, ⟨hm1, (hQR m).mpr hpR⟩, rfl⟩

private lemma right_inv_of_mem {f g : ℤ → ℤ} {S : Set ℤ}
    (hleft : ∀ n, g (f n) = n) (himg : f '' {n : ℤ | 1 ≤ n} = S)
    {p : ℤ} (hp : p ∈ S) : f (g p) = p := by
  rw [← himg] at hp
  obtain ⟨n, _, rfl⟩ := hp
  rw [hleft n]

private lemma pos_bijOn_of {f : ℤ → ℤ} {S : Set ℤ}
    (hmono : StrictMono f) (himg : f '' {n : ℤ | 1 ≤ n} = S) :
    Set.BijOn f {n : ℤ | 1 ≤ n} S := by
  rw [← himg]
  exact hmono.injective.injOn.bijOn_image

private lemma inv_pos_bijOn_of {f g : ℤ → ℤ} {S : Set ℤ}
    (hmono : StrictMono f) (himg : f '' {n : ℤ | 1 ≤ n} = S)
    (hleft : ∀ n, g (f n) = n) :
    Set.BijOn g S {n : ℤ | 1 ≤ n} := by
  have hinv : Set.InvOn g f {n : ℤ | 1 ≤ n} S :=
    ⟨fun n _ ↦ hleft n, fun _ hp ↦ right_inv_of_mem hleft himg hp⟩
  refine hinv.symm.bijOn (fun p hp ↦ ?_) (pos_bijOn_of hmono himg).mapsTo
  rw [← himg] at hp
  obtain ⟨n, hn, rfl⟩ := hp
  rwa [hleft n]

private lemma interval_prime_iff {a q : ℕ} {ps : List ℕ}
    (ha : 1 ≤ a) (hps_gt : ∀ s ∈ ps, 1 < s ∧ s ≤ a)
    (hps_cov : ∀ r ∈ List.range q, r.Prime → r ∈ ps)
    {p : ℕ} (hp : p ∈ Set.Ioo a (q ^ 2)) :
    (∀ s ∈ ps, ¬ ((s : ℤ) ∣ (p : ℤ))) ↔ p.Prime := by
  obtain ⟨hp_gt, hp_lt⟩ := hp
  constructor
  · intro hnd
    by_contra hnp
    have hp_pos : 0 < p := by omega
    have hp_ne1 : p ≠ 1 := by omega
    have hm_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self hp_pos hnp
    have hm_lt : p.minFac < q := by nlinarith
    have hm_prime : p.minFac.Prime := Nat.minFac_prime hp_ne1
    have hm_mem : p.minFac ∈ ps := hps_cov p.minFac (List.mem_range.mpr hm_lt) hm_prime
    exact hnd p.minFac hm_mem (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd p))
  · intro hp_prime s hs hsdvd
    obtain ⟨hs_gt, hs_le⟩ := hps_gt s hs
    have hs_dvd : s ∣ p := Int.natCast_dvd_natCast.mp hsdvd
    rcases (Nat.dvd_prime hp_prime).mp hs_dvd with rfl | rfl
    · omega
    · omega

private lemma interval_set_eq {f : ℤ → ℤ} {a q : ℕ} {ps : List ℕ}
    (ha : 1 ≤ a) (hps_gt : ∀ s ∈ ps, 1 < s ∧ s ≤ a)
    (hps_cov : ∀ r ∈ List.range q, r.Prime → r ∈ ps)
    (himg : ∀ p : ℕ, p ∈ Set.Ioo a (q ^ 2) → 1 < (p : ℤ) →
      ((p : ℤ) ∈ f '' {n : ℤ | 1 ≤ n} ↔ ∀ s ∈ ps, ¬ ((s : ℤ) ∣ (p : ℤ)))) :
    {p : ℕ | p ∈ Set.Ioo a (q ^ 2) ∧ ∃ n : ℤ, 1 ≤ n ∧ f n = p} =
      {p : ℕ | p ∈ Set.Ioo a (q ^ 2) ∧ p.Prime} := by
  ext p
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hp_mem, hn⟩
    have hp1 : 1 < (p : ℤ) := by
      have := hp_mem.1
      omega
    refine ⟨hp_mem, (interval_prime_iff ha hps_gt hps_cov hp_mem).mp ?_⟩
    exact (himg p hp_mem hp1).mp hn
  · rintro ⟨hp_mem, hp_prime⟩
    have hp1 : 1 < (p : ℤ) := by
      have := hp_mem.1
      omega
    refine ⟨hp_mem, (himg p hp_mem hp1).mpr ?_⟩
    exact (interval_prime_iff ha hps_gt hps_cov hp_mem).mpr hp_prime

section Prime2

/-- Positive-odd elimination formula: `formulaEq14 n = sef 1 (-1) n`, generating all odd
integers `2 * n - 1` (`1, 3, 5, ...`) for `1 ≤ n`. -/
@[expose] def formulaEq14 (n : ℤ) : ℤ :=
  sef 1 (-1) n

/-- Unfolding lemma for `formulaEq14`. -/
theorem formulaEq14_def (n : ℤ) :
    formulaEq14 n = sef 1 (-1) n :=
  rfl

/-- Explicit algebraic form `formulaEq14 n = 2 * n - 1`. -/
theorem formulaEq14_eq (n : ℤ) :
    formulaEq14 n = 2 * n - 1 := by
  rw [formulaEq14_def, sef_eq_ediv (by norm_num : (0 : ℤ) < 1)]
  norm_num [Int.ediv_one]
  ring

/-- Image of `{n : ℤ | 1 ≤ n}` under `formulaEq14` is the set of positive odd integers. -/
theorem formulaEq14_pos_image_eq :
    formulaEq14 '' {n : ℤ | 1 ≤ n} = {p : ℤ | 1 ≤ p ∧ ¬ (2 ∣ p)} := by
  have himg := sef_pos_image_eq (y := 1) (x₁ := 2) (by norm_num) (by norm_num) (by norm_num)
  have hfn : formulaEq14 = sef 1 (1 - 2) := by
    ext n
    rw [formulaEq14_def]
    norm_num
  rw [hfn, himg]
  ext p
  simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨hp1, hnd⟩ <;> refine ⟨hp1, fun ⟨k, hk⟩ ↦ hnd ?_⟩
  · exact ⟨k - 1, by linarith⟩
  · exact ⟨k + 1, by linarith⟩

/-- Shifted odd formula `formulaEq15 n = formulaEq14 (n + 1)`, omitting `1` and generating
`3, 5, 7, 9, ...` for `1 ≤ n`. -/
@[expose] def formulaEq15 (n : ℤ) : ℤ :=
  formulaEq14 (n + 1)

/-- Unfolding lemma for `formulaEq15`. -/
theorem formulaEq15_def (n : ℤ) :
    formulaEq15 n = formulaEq14 (n + 1) :=
  rfl

/-- Explicit algebraic form `formulaEq15 n = 2 * n + 1`. -/
theorem formulaEq15_eq (n : ℤ) :
    formulaEq15 n = 2 * n + 1 := by
  rw [formulaEq15_def, formulaEq14_eq]
  ring

/-- `formulaEq15` is strictly monotone on `ℤ`. -/
theorem formulaEq15_strictMono :
    StrictMono formulaEq15 := by
  intro a b hab
  rw [formulaEq15_eq, formulaEq15_eq]
  linarith

/-- Quasi-periodicity of `formulaEq15`: advancing `n` by `1` adds `2` to the output. -/
theorem formulaEq15_period (n : ℤ) :
    formulaEq15 (n + 1) = formulaEq15 n + 2 := by
  rw [formulaEq15_eq, formulaEq15_eq]
  ring

/-- Image of `{n : ℤ | 1 ≤ n}` under `formulaEq15` is the set of odd integers greater than `1`. -/
theorem formulaEq15_pos_image_eq :
    formulaEq15 '' {n : ℤ | 1 ≤ n} = {p : ℤ | 1 < p ∧ ¬ (2 ∣ p)} := by
  ext p
  constructor
  · rintro ⟨n, hn, rfl⟩
    change 1 ≤ n at hn
    rw [formulaEq15_eq]
    exact ⟨by omega, fun ⟨k, hk⟩ ↦ by omega⟩
  · rintro ⟨hp1, hp2⟩
    have hp_mem : p ∈ formulaEq14 '' {n : ℤ | 1 ≤ n} := by
      rw [formulaEq14_pos_image_eq]
      exact ⟨by omega, hp2⟩
    obtain ⟨m, hm1, hm_eq⟩ := hp_mem
    change 1 ≤ m at hm1
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm_one : m = 1 := by omega
      subst hm_one
      rw [formulaEq14_eq] at hm_eq
      omega
    refine ⟨m - 1, show 1 ≤ m - 1 by omega, ?_⟩
    rw [formulaEq15_def, sub_add_cancel, hm_eq]

/-- `formulaEq15` maps `{n : ℤ | 1 ≤ n}` bijectively onto `{p : ℤ | 1 < p ∧ ¬ (2 ∣ p)}`. -/
theorem formulaEq15_pos_bijOn :
    Set.BijOn formulaEq15 {n : ℤ | 1 ≤ n} {p : ℤ | 1 < p ∧ ¬ (2 ∣ p)} :=
  pos_bijOn_of formulaEq15_strictMono formulaEq15_pos_image_eq

/-- `formulaEq15` generates precisely all prime numbers in the open interval `]2, 3^2[`. -/
theorem formulaEq15_interval :
    {p : ℕ | p ∈ Set.Ioo 2 (3 ^ 2) ∧ ∃ n : ℤ, 1 ≤ n ∧ formulaEq15 n = p} =
      {p : ℕ | p ∈ Set.Ioo 2 (3 ^ 2) ∧ p.Prime} := by
  refine interval_set_eq (a := 2) (q := 3) (ps := [2]) (by norm_num) (by decide) (by decide)
    fun p _ hp1 ↦ ?_
  rw [formulaEq15_pos_image_eq]
  simp [hp1]

/-- Inverse of `formulaEq15`: `invFormulaEq15 p = isef 1 (-1) p - 1`. -/
@[expose] def invFormulaEq15 (p : ℤ) : ℤ :=
  isef 1 (-1) p - 1

/-- Unfolding lemma for `invFormulaEq15`. -/
theorem invFormulaEq15_def (p : ℤ) :
    invFormulaEq15 p = isef 1 (-1) p - 1 :=
  rfl

/-- `invFormulaEq15` is a left inverse to `formulaEq15` on `ℤ`. -/
@[simp]
theorem invFormulaEq15_formulaEq15 (n : ℤ) :
    invFormulaEq15 (formulaEq15 n) = n := by
  rw [invFormulaEq15_def, formulaEq15_def, formulaEq14_def, isef_sef (by norm_num)]
  ring

/-- `invFormulaEq15` is a right inverse to `formulaEq15` on odd integers greater than `1`. -/
theorem formulaEq15_invFormulaEq15_of_mem {p : ℤ} (hp1 : 1 < p) (hp2 : ¬ (2 ∣ p)) :
    formulaEq15 (invFormulaEq15 p) = p :=
  right_inv_of_mem invFormulaEq15_formulaEq15 formulaEq15_pos_image_eq ⟨hp1, hp2⟩

/-- `invFormulaEq15` maps `{p : ℤ | 1 < p ∧ ¬ (2 ∣ p)}` bijectively onto `{n : ℤ | 1 ≤ n}`. -/
theorem invFormulaEq15_pos_bijOn :
    Set.BijOn invFormulaEq15 {p : ℤ | 1 < p ∧ ¬ (2 ∣ p)} {n : ℤ | 1 ≤ n} :=
  inv_pos_bijOn_of formulaEq15_strictMono formulaEq15_pos_image_eq invFormulaEq15_formulaEq15

end Prime2

section Prime3

/-- Index elimination step for multiples of `3`: `stepEq16 n₁ = sef 2 1 n₁`. -/
@[expose] def stepEq16 (n₁ : ℤ) : ℤ :=
  sef 2 1 n₁

/-- Unfolding lemma for `stepEq16`. -/
theorem stepEq16_def (n₁ : ℤ) :
    stepEq16 n₁ = sef 2 1 n₁ :=
  rfl

/-- Real-valued floor representation `stepEq16 n₁ = ⌊(3 * n₁ + 1) / 2⌋`. -/
theorem stepEq16_eq_real_floor (n₁ : ℤ) :
    stepEq16 n₁ = ⌊(3 * (n₁ : ℝ) + 1) / 2⌋ := by
  rw [stepEq16_def, sef_eq_real_floor]
  push_cast
  norm_num

/-- Formula eliminating multiples of `2` and `3`: `formulaEq17 n₁ = formulaEq15 (stepEq16 n₁)`. -/
@[expose] def formulaEq17 (n₁ : ℤ) : ℤ :=
  formulaEq15 (stepEq16 n₁)

/-- Unfolding lemma for `formulaEq17`. -/
theorem formulaEq17_def (n₁ : ℤ) :
    formulaEq17 n₁ = formulaEq15 (stepEq16 n₁) :=
  rfl

/-- Real-valued floor representation `formulaEq17 n₁ = 2 * ⌊(3 * n₁ + 1) / 2⌋ + 1`. -/
theorem formulaEq17_eq_real_floor (n₁ : ℤ) :
    formulaEq17 n₁ = 2 * ⌊(3 * (n₁ : ℝ) + 1) / 2⌋ + 1 := by
  rw [formulaEq17_def, formulaEq15_eq, stepEq16_eq_real_floor]

/-- `formulaEq17` is strictly monotone on `ℤ`. -/
theorem formulaEq17_strictMono :
    StrictMono formulaEq17 :=
  formulaEq15_strictMono.comp (sef_strictMono (by norm_num : (0 : ℤ) < 2) 1)

/-- Quasi-periodicity of `formulaEq17`: advancing `n₁` by `2` adds `6` to the output. -/
theorem formulaEq17_period (n₁ : ℤ) :
    formulaEq17 (n₁ + 2) = formulaEq17 n₁ + 6 := by
  rw [formulaEq17_def, formulaEq17_def, stepEq16_def, sef_add_period (by norm_num : (0 : ℤ) < 2)]
  rw [formulaEq15_eq, formulaEq15_eq, stepEq16_def]
  ring

private lemma formulaEq17_eq_ediv (n₁ : ℤ) :
    formulaEq17 n₁ = 2 * ((3 * n₁ + 1) / 2) + 1 := by
  rw [formulaEq17_def, formulaEq15_eq, stepEq16_def, sef_eq_ediv (by norm_num : (0 : ℤ) < 2)]
  norm_num

/-- Image of `{n : ℤ | 1 ≤ n}` under `formulaEq17` is `{p : ℤ | 1 < p ∧ ¬ (2 ∣ p) ∧ ¬ (3 ∣ p)}`.
-/
theorem formulaEq17_pos_image_eq :
    formulaEq17 '' {n : ℤ | 1 ≤ n} = {p : ℤ | 1 < p ∧ ¬ (2 ∣ p) ∧ ¬ (3 ∣ p)} := by
  have hh : stepEq16 '' {n : ℤ | 1 ≤ n} = {m : ℤ | 1 ≤ m ∧ ¬ (3 ∣ m - 1)} := by
    have heq : stepEq16 = sef 2 (2 - 1) := by
      ext n
      rw [stepEq16_def]
      norm_num
    rw [heq]
    simpa using sef_pos_image_eq (y := 2) (x₁ := 1) (by norm_num) (by norm_num) (by norm_num)
  have hQR : ∀ m : ℤ, ¬ (3 ∣ m - 1) ↔ ¬ (3 ∣ formulaEq15 m) := by
    intro m
    refine not_congr ?_
    rw [formulaEq15_eq]
    constructor <;> rintro ⟨k, hk⟩
    · exact ⟨m - k, by linarith⟩
    · exact ⟨m - k, by linarith⟩
  simpa only [and_assoc] using
    comp_pos_image_eq (fun p : ℤ ↦ ¬ (3 ∣ p)) formulaEq17_def formulaEq15_pos_image_eq hh hQR

/-- `formulaEq17` maps `{n : ℤ | 1 ≤ n}` bijectively onto
`{p : ℤ | 1 < p ∧ ¬ (2 ∣ p) ∧ ¬ (3 ∣ p)}`. -/
theorem formulaEq17_pos_bijOn :
    Set.BijOn formulaEq17 {n : ℤ | 1 ≤ n} {p : ℤ | 1 < p ∧ ¬ (2 ∣ p) ∧ ¬ (3 ∣ p)} :=
  pos_bijOn_of formulaEq17_strictMono formulaEq17_pos_image_eq

/-- `formulaEq17` generates precisely all prime numbers in the open interval `]3, 5^2[`. -/
theorem formulaEq17_interval :
    {p : ℕ | p ∈ Set.Ioo 3 (5 ^ 2) ∧ ∃ n : ℤ, 1 ≤ n ∧ formulaEq17 n = p} =
      {p : ℕ | p ∈ Set.Ioo 3 (5 ^ 2) ∧ p.Prime} := by
  refine interval_set_eq (a := 3) (q := 5) (ps := [2, 3]) (by norm_num) (by decide) (by decide)
    fun p _ hp1 ↦ ?_
  rw [formulaEq17_pos_image_eq]
  simp [hp1]

/-- Inverse of `formulaEq17`: `invFormulaEq17 p = isef 2 1 (invFormulaEq15 p)`. -/
@[expose] def invFormulaEq17 (p : ℤ) : ℤ :=
  isef 2 1 (invFormulaEq15 p)

/-- Unfolding lemma for `invFormulaEq17`. -/
theorem invFormulaEq17_def (p : ℤ) :
    invFormulaEq17 p = isef 2 1 (invFormulaEq15 p) :=
  rfl

/-- `invFormulaEq17` is a left inverse to `formulaEq17` on `ℤ`. -/
@[simp]
theorem invFormulaEq17_formulaEq17 (n₁ : ℤ) :
    invFormulaEq17 (formulaEq17 n₁) = n₁ := by
  rw [invFormulaEq17_def, formulaEq17_def, invFormulaEq15_formulaEq15, stepEq16_def,
    isef_sef (by norm_num)]

/-- `invFormulaEq17` is a right inverse to `formulaEq17` on `{p | 1 < p ∧ ¬ (2 ∣ p) ∧ ¬ (3 ∣ p)}`.
-/
theorem formulaEq17_invFormulaEq17_of_mem {p : ℤ} (hp1 : 1 < p) (hp2 : ¬ (2 ∣ p))
    (hp3 : ¬ (3 ∣ p)) :
    formulaEq17 (invFormulaEq17 p) = p :=
  right_inv_of_mem invFormulaEq17_formulaEq17 formulaEq17_pos_image_eq ⟨hp1, hp2, hp3⟩

/-- `invFormulaEq17` maps `{p : ℤ | 1 < p ∧ ¬ (2 ∣ p) ∧ ¬ (3 ∣ p)}` bijectively onto
`{n : ℤ | 1 ≤ n}`. -/
theorem invFormulaEq17_pos_bijOn :
    Set.BijOn invFormulaEq17 {p : ℤ | 1 < p ∧ ¬ (2 ∣ p) ∧ ¬ (3 ∣ p)} {n : ℤ | 1 ≤ n} :=
  inv_pos_bijOn_of formulaEq17_strictMono formulaEq17_pos_image_eq invFormulaEq17_formulaEq17

end Prime3

section Prime5

/-- First index elimination step for multiples of `5` (`≡ 5 mod 30`):
`stepEq18 n₂ = sef 9 8 n₂`. -/
@[expose] def stepEq18 (n₂ : ℤ) : ℤ :=
  sef 9 8 n₂

/-- Unfolding lemma for `stepEq18`. -/
theorem stepEq18_def (n₂ : ℤ) :
    stepEq18 n₂ = sef 9 8 n₂ :=
  rfl

/-- Real-valued floor representation `stepEq18 n₂ = ⌊(10 * n₂ + 8) / 9⌋`. -/
theorem stepEq18_eq_real_floor (n₂ : ℤ) :
    stepEq18 n₂ = ⌊(10 * (n₂ : ℝ) + 8) / 9⌋ := by
  rw [stepEq18_def, sef_eq_real_floor]
  push_cast
  norm_num

/-- Formula eliminating multiples of `2`, `3`, and `5 mod 30`:
`formulaEq19 n₂ = formulaEq17 (stepEq18 n₂)`. -/
@[expose] def formulaEq19 (n₂ : ℤ) : ℤ :=
  formulaEq17 (stepEq18 n₂)

/-- Unfolding lemma for `formulaEq19`. -/
theorem formulaEq19_def (n₂ : ℤ) :
    formulaEq19 n₂ = formulaEq17 (stepEq18 n₂) :=
  rfl

/-- Real-valued floor representation of `formulaEq19`. -/
theorem formulaEq19_eq_real_floor (n₂ : ℤ) :
    formulaEq19 n₂ = 2 * ⌊(3 * (⌊(10 * (n₂ : ℝ) + 8) / 9⌋ : ℝ) + 1) / 2⌋ + 1 := by
  rw [formulaEq19_def, formulaEq17_eq_real_floor, stepEq18_eq_real_floor]

/-- `formulaEq19` is strictly monotone on `ℤ`. -/
theorem formulaEq19_strictMono :
    StrictMono formulaEq19 :=
  formulaEq17_strictMono.comp (sef_strictMono (by norm_num : (0 : ℤ) < 9) 8)

/-- Quasi-periodicity of `formulaEq19`: advancing `n₂` by `9` adds `30` to the output. -/
theorem formulaEq19_period (n₂ : ℤ) :
    formulaEq19 (n₂ + 9) = formulaEq19 n₂ + 30 := by
  rw [formulaEq19_def, formulaEq19_def, stepEq18_def, sef_add_period (by norm_num : (0 : ℤ) < 9)]
  have h10 : sef 9 8 n₂ + (9 + 1) = sef 9 8 n₂ + (5 : ℤ) * 2 := by ring
  rw [h10, add_zsmul_period formulaEq17_period 5 (sef 9 8 n₂), stepEq18_def]
  ring

private lemma formulaEq19_eq_ediv (n₂ : ℤ) :
    formulaEq19 n₂ = 2 * ((3 * ((10 * n₂ + 8) / 9) + 1) / 2) + 1 := by
  rw [formulaEq19_def, formulaEq17_eq_ediv, stepEq18_def, sef_eq_ediv (by norm_num : (0 : ℤ) < 9)]
  norm_num

/-- Evaluation `formulaEq19 7 = 25`, showing `5^2` remains before the second `5`-elimination
step. -/
theorem formulaEq19_at_seven :
    formulaEq19 7 = 25 := by
  rw [formulaEq19_eq_ediv]
  decide

/-- Image of `{n : ℤ | 1 ≤ n}` under `formulaEq19` omits integers `≤ 1`, multiples of `2` and
`3`, and integers congruent to `5` modulo `30`. -/
theorem formulaEq19_pos_image_eq :
    formulaEq19 '' {n : ℤ | 1 ≤ n} =
      {p : ℤ | 1 < p ∧ ¬ (2 ∣ p) ∧ ¬ (3 ∣ p) ∧ ¬ (30 ∣ p - 5)} := by
  have hh : stepEq18 '' {n : ℤ | 1 ≤ n} = {m : ℤ | 1 ≤ m ∧ ¬ (10 ∣ m - 1)} := by
    have heq : stepEq18 = sef 9 (9 - 1) := by
      ext n
      rw [stepEq18_def]
      norm_num
    rw [heq]
    simpa using sef_pos_image_eq (y := 9) (x₁ := 1) (by norm_num) (by norm_num) (by norm_num)
  have hper10 : ∀ m : ℤ, formulaEq17 (m + 10) = formulaEq17 m + 30 := fun m ↦ by
    simpa using add_zsmul_period formulaEq17_period 5 m
  have hbase : ∀ r ∈ List.range 10,
      ((30 : ℤ) ∣ formulaEq17 (r : ℤ) - 5) ↔
        ¬ (∀ x ∈ ([1] : List ℤ), ¬ ((10 : ℤ) ∣ (r : ℤ) - x)) := by
    simp only [formulaEq17_eq_ediv]
    decide
  have hQR : ∀ m : ℤ, ¬ (10 ∣ m - 1) ↔ ¬ (30 ∣ formulaEq17 m - 5) := by
    intro m
    have hdvd := dvd_periodic_iff (f := formulaEq17) (d := 10) (M := 30) (q := 30) (s := 5)
      (by norm_num) hper10 (dvd_refl 30) [1] hbase m
    simpa using not_congr hdvd.symm
  simpa only [and_assoc] using
    comp_pos_image_eq (fun p : ℤ ↦ ¬ (30 ∣ p - 5)) formulaEq19_def formulaEq17_pos_image_eq hh hQR

/-- `formulaEq19` maps `{n : ℤ | 1 ≤ n}` bijectively onto
`{p : ℤ | 1 < p ∧ ¬ (2 ∣ p) ∧ ¬ (3 ∣ p) ∧ ¬ (30 ∣ p - 5)}`. -/
theorem formulaEq19_pos_bijOn :
    Set.BijOn formulaEq19 {n : ℤ | 1 ≤ n}
      {p : ℤ | 1 < p ∧ ¬ (2 ∣ p) ∧ ¬ (3 ∣ p) ∧ ¬ (30 ∣ p - 5)} :=
  pos_bijOn_of formulaEq19_strictMono formulaEq19_pos_image_eq

/-- `formulaEq19` generates precisely all prime numbers in the open interval `]5, 5^2[`. -/
theorem formulaEq19_interval :
    {p : ℕ | p ∈ Set.Ioo 5 (5 ^ 2) ∧ ∃ n : ℤ, 1 ≤ n ∧ formulaEq19 n = p} =
      {p : ℕ | p ∈ Set.Ioo 5 (5 ^ 2) ∧ p.Prime} := by
  refine interval_set_eq (a := 5) (q := 5) (ps := [2, 3]) (by norm_num) (by decide) (by decide)
    fun p hp hp1 ↦ ?_
  rw [formulaEq19_pos_image_eq]
  have hp30 : ¬ (30 ∣ (p : ℤ) - 5) := by
    rintro ⟨k, hk⟩
    have hlo : 5 < p := hp.1
    have hhi : p < 5 ^ 2 := hp.2
    omega
  simp [hp1, hp30]

/-- Inverse of `formulaEq19`: `invFormulaEq19 p = isef 9 8 (invFormulaEq17 p)`. -/
@[expose] def invFormulaEq19 (p : ℤ) : ℤ :=
  isef 9 8 (invFormulaEq17 p)

/-- Unfolding lemma for `invFormulaEq19`. -/
theorem invFormulaEq19_def (p : ℤ) :
    invFormulaEq19 p = isef 9 8 (invFormulaEq17 p) :=
  rfl

/-- `invFormulaEq19` is a left inverse to `formulaEq19` on `ℤ`. -/
@[simp]
theorem invFormulaEq19_formulaEq19 (n₂ : ℤ) :
    invFormulaEq19 (formulaEq19 n₂) = n₂ := by
  rw [invFormulaEq19_def, formulaEq19_def, invFormulaEq17_formulaEq17, stepEq18_def,
    isef_sef (by norm_num)]

/-- `invFormulaEq19` is a right inverse to `formulaEq19` on the uneliminated set. -/
theorem formulaEq19_invFormulaEq19_of_mem {p : ℤ} (hp1 : 1 < p) (hp2 : ¬ (2 ∣ p))
    (hp3 : ¬ (3 ∣ p)) (hp30 : ¬ (30 ∣ p - 5)) :
    formulaEq19 (invFormulaEq19 p) = p :=
  right_inv_of_mem invFormulaEq19_formulaEq19 formulaEq19_pos_image_eq ⟨hp1, hp2, hp3, hp30⟩

/-- `invFormulaEq19` maps `{p : ℤ | 1 < p ∧ ¬ (2 ∣ p) ∧ ¬ (3 ∣ p) ∧ ¬ (30 ∣ p - 5)}` bijectively
onto `{n : ℤ | 1 ≤ n}`. -/
theorem invFormulaEq19_pos_bijOn :
    Set.BijOn invFormulaEq19 {p : ℤ | 1 < p ∧ ¬ (2 ∣ p) ∧ ¬ (3 ∣ p) ∧ ¬ (30 ∣ p - 5)}
      {n : ℤ | 1 ≤ n} :=
  inv_pos_bijOn_of formulaEq19_strictMono formulaEq19_pos_image_eq invFormulaEq19_formulaEq19

/-- Second index elimination step for multiples of `5` (`≡ 25 mod 30`):
`stepEq20 n₃ = sef 8 1 n₃`. -/
@[expose] def stepEq20 (n₃ : ℤ) : ℤ :=
  sef 8 1 n₃

/-- Unfolding lemma for `stepEq20`. -/
theorem stepEq20_def (n₃ : ℤ) :
    stepEq20 n₃ = sef 8 1 n₃ :=
  rfl

/-- Real-valued floor representation `stepEq20 n₃ = ⌊(9 * n₃ + 1) / 8⌋`. -/
theorem stepEq20_eq_real_floor (n₃ : ℤ) :
    stepEq20 n₃ = ⌊(9 * (n₃ : ℝ) + 1) / 8⌋ := by
  rw [stepEq20_def, sef_eq_real_floor]
  push_cast
  norm_num

/-- Formula eliminating multiples of `2`, `3`, and `5`:
`formulaEq21 n₃ = formulaEq19 (stepEq20 n₃)`. -/
@[expose] def formulaEq21 (n₃ : ℤ) : ℤ :=
  formulaEq19 (stepEq20 n₃)

/-- Unfolding lemma for `formulaEq21`. -/
theorem formulaEq21_def (n₃ : ℤ) :
    formulaEq21 n₃ = formulaEq19 (stepEq20 n₃) :=
  rfl

/-- Representation of `formulaEq21` in terms of `elimList 10 [1, 8]`. -/
theorem formulaEq21_eq_elimList (n₃ : ℤ) :
    formulaEq21 n₃ = formulaEq17 (elimList 10 [1, 8] n₃) := by
  rw [formulaEq21_def, formulaEq19_def, stepEq18_def, stepEq20_def]
  simp only [elimList_cons, elimList_nil, List.map_cons, List.map_nil]
  norm_num

/-- Real-valued floor representation of `formulaEq21`. -/
theorem formulaEq21_eq_real_floor (n₃ : ℤ) :
    formulaEq21 n₃ =
      2 * ⌊(3 * (⌊(10 * (⌊(9 * (n₃ : ℝ) + 1) / 8⌋ : ℝ) + 8) / 9⌋ : ℝ) + 1) / 2⌋ + 1 := by
  rw [formulaEq21_def, formulaEq19_eq_real_floor, stepEq20_eq_real_floor]

/-- `formulaEq21` is strictly monotone on `ℤ`. -/
theorem formulaEq21_strictMono :
    StrictMono formulaEq21 :=
  formulaEq19_strictMono.comp (sef_strictMono (by norm_num : (0 : ℤ) < 8) 1)

/-- Quasi-periodicity of `formulaEq21`: advancing `n₃` by `8` adds `30` to the output. -/
theorem formulaEq21_period (n₃ : ℤ) :
    formulaEq21 (n₃ + 8) = formulaEq21 n₃ + 30 := by
  rw [formulaEq21_def, formulaEq21_def, stepEq20_def, sef_add_period (by norm_num : (0 : ℤ) < 8)]
  have h9 : sef 8 1 n₃ + (8 + 1) = sef 8 1 n₃ + 9 := by ring
  rw [h9, formulaEq19_period, stepEq20_def]

private lemma formulaEq21_eq_ediv (n₃ : ℤ) :
    formulaEq21 n₃ = 2 * ((3 * ((10 * ((9 * n₃ + 1) / 8) + 8) / 9) + 1) / 2) + 1 := by
  rw [formulaEq21_def, formulaEq19_eq_ediv, stepEq20_def, sef_eq_ediv (by norm_num : (0 : ℤ) < 8)]
  norm_num

/-- Image of `{n : ℤ | 1 ≤ n}` under `formulaEq21` is
`{p : ℤ | 1 < p ∧ ¬ (2 ∣ p) ∧ ¬ (3 ∣ p) ∧ ¬ (5 ∣ p)}`. -/
theorem formulaEq21_pos_image_eq :
    formulaEq21 '' {n : ℤ | 1 ≤ n} =
      {p : ℤ | 1 < p ∧ ¬ (2 ∣ p) ∧ ¬ (3 ∣ p) ∧ ¬ (5 ∣ p)} := by
  have hh : elimList 10 [1, 8] '' {n : ℤ | 1 ≤ n} =
      {m : ℤ | 1 ≤ m ∧ ∀ x ∈ ([1, 8] : List ℤ), ¬ (10 ∣ m - x)} :=
    elimList_pos_image_eq (by decide) (by decide) (by norm_num)
  have hper10 : ∀ m : ℤ, formulaEq17 (m + 10) = formulaEq17 m + 30 := fun m ↦ by
    simpa using add_zsmul_period formulaEq17_period 5 m
  have hbase : ∀ r ∈ List.range 10,
      ((5 : ℤ) ∣ formulaEq17 (r : ℤ) - 0) ↔
        ¬ (∀ x ∈ ([1, 8] : List ℤ), ¬ ((10 : ℤ) ∣ (r : ℤ) - x)) := by
    simp only [formulaEq17_eq_ediv]
    decide
  have hQR : ∀ m : ℤ, (∀ x ∈ ([1, 8] : List ℤ), ¬ (10 ∣ m - x)) ↔ ¬ (5 ∣ formulaEq17 m) := by
    intro m
    have hdvd := dvd_periodic_iff (f := formulaEq17) (d := 10) (M := 30) (q := 5) (s := 0)
      (by norm_num) hper10 (by norm_num) [1, 8] hbase m
    simpa [sub_zero] using not_iff_not.mpr hdvd.symm
  simpa only [and_assoc] using
    comp_pos_image_eq (fun p : ℤ ↦ ¬ (5 ∣ p)) formulaEq21_eq_elimList
      formulaEq17_pos_image_eq hh hQR

/-- `formulaEq21` maps `{n : ℤ | 1 ≤ n}` bijectively onto
`{p : ℤ | 1 < p ∧ ¬ (2 ∣ p) ∧ ¬ (3 ∣ p) ∧ ¬ (5 ∣ p)}`. -/
theorem formulaEq21_pos_bijOn :
    Set.BijOn formulaEq21 {n : ℤ | 1 ≤ n}
      {p : ℤ | 1 < p ∧ ¬ (2 ∣ p) ∧ ¬ (3 ∣ p) ∧ ¬ (5 ∣ p)} :=
  pos_bijOn_of formulaEq21_strictMono formulaEq21_pos_image_eq

/-- `formulaEq21` generates precisely all prime numbers in the open interval `]5, 7^2[`. -/
theorem formulaEq21_interval :
    {p : ℕ | p ∈ Set.Ioo 5 (7 ^ 2) ∧ ∃ n : ℤ, 1 ≤ n ∧ formulaEq21 n = p} =
      {p : ℕ | p ∈ Set.Ioo 5 (7 ^ 2) ∧ p.Prime} := by
  refine interval_set_eq (a := 5) (q := 7) (ps := [2, 3, 5]) (by norm_num) (by decide)
    (by decide) fun p _ hp1 ↦ ?_
  rw [formulaEq21_pos_image_eq]
  simp [hp1]

/-- Inverse of `formulaEq21`: `invFormulaEq21 p = isef 8 1 (invFormulaEq19 p)`. -/
@[expose] def invFormulaEq21 (p : ℤ) : ℤ :=
  isef 8 1 (invFormulaEq19 p)

/-- Unfolding lemma for `invFormulaEq21`. -/
theorem invFormulaEq21_def (p : ℤ) :
    invFormulaEq21 p = isef 8 1 (invFormulaEq19 p) :=
  rfl

/-- Representation of `invFormulaEq21` in terms of `elimListInv 10 [1, 8]`. -/
theorem invFormulaEq21_eq_elimListInv (p : ℤ) :
    invFormulaEq21 p = elimListInv 10 [1, 8] (invFormulaEq17 p) := by
  rw [invFormulaEq21_def, invFormulaEq19_def]
  simp only [elimListInv_cons, elimListInv_nil, List.map_cons, List.map_nil]
  norm_num

/-- `invFormulaEq21` is a left inverse to `formulaEq21` on `ℤ`. -/
@[simp]
theorem invFormulaEq21_formulaEq21 (n₃ : ℤ) :
    invFormulaEq21 (formulaEq21 n₃) = n₃ := by
  rw [invFormulaEq21_def, formulaEq21_def, invFormulaEq19_formulaEq19, stepEq20_def,
    isef_sef (by norm_num)]

/-- `invFormulaEq21` is a right inverse to `formulaEq21` on
`{p | 1 < p ∧ ¬ (2 ∣ p) ∧ ¬ (3 ∣ p) ∧ ¬ (5 ∣ p)}`. -/
theorem formulaEq21_invFormulaEq21_of_mem {p : ℤ} (hp1 : 1 < p) (hp2 : ¬ (2 ∣ p))
    (hp3 : ¬ (3 ∣ p)) (hp5 : ¬ (5 ∣ p)) :
    formulaEq21 (invFormulaEq21 p) = p :=
  right_inv_of_mem invFormulaEq21_formulaEq21 formulaEq21_pos_image_eq ⟨hp1, hp2, hp3, hp5⟩

/-- `invFormulaEq21` maps `{p : ℤ | 1 < p ∧ ¬ (2 ∣ p) ∧ ¬ (3 ∣ p) ∧ ¬ (5 ∣ p)}` bijectively
onto `{n : ℤ | 1 ≤ n}`. -/
theorem invFormulaEq21_pos_bijOn :
    Set.BijOn invFormulaEq21 {p : ℤ | 1 < p ∧ ¬ (2 ∣ p) ∧ ¬ (3 ∣ p) ∧ ¬ (5 ∣ p)}
      {n : ℤ | 1 ≤ n} :=
  inv_pos_bijOn_of formulaEq21_strictMono formulaEq21_pos_image_eq invFormulaEq21_formulaEq21

end Prime5

section Prime7

/-- First auxiliary block `k` in the three-part decomposition for eliminating multiples of `7`:
`kEq22 n₄ = sef 49 13 (sef 48 1 n₄)`. -/
@[expose] def kEq22 (n₄ : ℤ) : ℤ :=
  sef 49 13 (sef 48 1 n₄)

/-- Unfolding lemma for `kEq22`. -/
theorem kEq22_def (n₄ : ℤ) :
    kEq22 n₄ = sef 49 13 (sef 48 1 n₄) :=
  rfl

/-- Real-valued floor representation of `kEq22`. -/
theorem kEq22_eq_real_floor (n₄ : ℤ) :
    kEq22 n₄ = ⌊(50 * (⌊(49 * (n₄ : ℝ) + 1) / 48⌋ : ℝ) + 13) / 49⌋ := by
  rw [kEq22_def, sef_eq_real_floor, sef_eq_real_floor]
  push_cast
  norm_num

/-- Second auxiliary block `b` in the three-part decomposition for eliminating multiples of `7`:
`bEq22 n₄ = sef 53 35 (sef 52 31 (sef 51 24 (sef 50 20 (kEq22 n₄))))`. -/
@[expose] def bEq22 (n₄ : ℤ) : ℤ :=
  sef 53 35 (sef 52 31 (sef 51 24 (sef 50 20 (kEq22 n₄))))

/-- Unfolding lemma for `bEq22`. -/
theorem bEq22_def (n₄ : ℤ) :
    bEq22 n₄ = sef 53 35 (sef 52 31 (sef 51 24 (sef 50 20 (kEq22 n₄)))) :=
  rfl

/-- Real-valued floor representation of `bEq22` in terms of `kEq22`. -/
theorem bEq22_eq_real_floor (n₄ : ℤ) :
    bEq22 n₄ =
      ⌊(54 * (⌊(53 * (⌊(52 * (⌊(51 * (kEq22 n₄ : ℝ) + 20) / 50⌋ : ℝ) + 24) / 51⌋ : ℝ) + 31) /
        52⌋ : ℝ) + 35) / 53⌋ := by
  rw [bEq22_def, sef_eq_real_floor, sef_eq_real_floor, sef_eq_real_floor, sef_eq_real_floor]
  push_cast
  norm_num

/-- Formula eliminating multiples of `2`, `3`, `5`, and `7`:
`formulaEq22 n₄ = formulaEq21 (sef 55 54 (sef 54 42 (bEq22 n₄)))`. -/
@[expose] def formulaEq22 (n₄ : ℤ) : ℤ :=
  formulaEq21 (sef 55 54 (sef 54 42 (bEq22 n₄)))

/-- Unfolding lemma for `formulaEq22`. -/
theorem formulaEq22_def (n₄ : ℤ) :
    formulaEq22 n₄ = formulaEq21 (sef 55 54 (sef 54 42 (bEq22 n₄))) :=
  rfl

/-- Real-valued floor representation of `formulaEq22` in terms of `bEq22`. -/
theorem formulaEq22_eq_real_floor (n₄ : ℤ) :
    formulaEq22 n₄ =
      2 * ⌊(3 * (⌊(10 * (⌊(9 * (⌊(56 * (⌊(55 * (bEq22 n₄ : ℝ) + 42) / 54⌋ : ℝ) + 54) /
        55⌋ : ℝ) + 1) / 8⌋ : ℝ) + 8) / 9⌋ : ℝ) + 1) / 2⌋ + 1 := by
  rw [formulaEq22_def, formulaEq21_eq_real_floor, sef_eq_real_floor, sef_eq_real_floor]
  push_cast
  norm_num

/-- Representation of `formulaEq22` in terms of `elimList 56 [1, 13, 20, 24, 31, 35, 42, 54]`. -/
theorem formulaEq22_eq_elimList (n₄ : ℤ) :
    formulaEq22 n₄ = formulaEq21 (elimList 56 [1, 13, 20, 24, 31, 35, 42, 54] n₄) := by
  rw [formulaEq22_def, bEq22_def, kEq22_def]
  simp only [elimList_cons, elimList_nil, List.map_cons, List.map_nil]
  norm_num

/-- `formulaEq22` is strictly monotone on `ℤ`. -/
theorem formulaEq22_strictMono :
    StrictMono formulaEq22 := by
  have hfn : formulaEq22 = fun n ↦ formulaEq21 (elimList 56 [1, 13, 20, 24, 31, 35, 42, 54] n) := by
    ext n
    exact formulaEq22_eq_elimList n
  rw [hfn]
  exact formulaEq21_strictMono.comp (elimList_strictMono (by norm_num))

/-- Quasi-periodicity of `formulaEq22`: advancing `n₄` by `48` adds `210` to the output. -/
theorem formulaEq22_period (n₄ : ℤ) :
    formulaEq22 (n₄ + 48) = formulaEq22 n₄ + 210 := by
  rw [formulaEq22_eq_elimList, formulaEq22_eq_elimList]
  have h48 : (n₄ + 48 : ℤ) = n₄ + (56 - ([1, 13, 20, 24, 31, 35, 42, 54] : List ℤ).length) := by
    norm_num
  rw [h48, elimList_add_period (by norm_num)]
  have h56 : elimList 56 [1, 13, 20, 24, 31, 35, 42, 54] n₄ + 56 =
      elimList 56 [1, 13, 20, 24, 31, 35, 42, 54] n₄ + (7 : ℤ) * 8 := by ring
  rw [h56, add_zsmul_period formulaEq21_period 7 _]
  ring

/-- Image of `{n : ℤ | 1 ≤ n}` under `formulaEq22` is
`{p : ℤ | 1 < p ∧ ¬ (2 ∣ p) ∧ ¬ (3 ∣ p) ∧ ¬ (5 ∣ p) ∧ ¬ (7 ∣ p)}`. -/
theorem formulaEq22_pos_image_eq :
    formulaEq22 '' {n : ℤ | 1 ≤ n} =
      {p : ℤ | 1 < p ∧ ¬ (2 ∣ p) ∧ ¬ (3 ∣ p) ∧ ¬ (5 ∣ p) ∧ ¬ (7 ∣ p)} := by
  have hh : elimList 56 [1, 13, 20, 24, 31, 35, 42, 54] '' {n : ℤ | 1 ≤ n} =
      {m : ℤ | 1 ≤ m ∧ ∀ x ∈ ([1, 13, 20, 24, 31, 35, 42, 54] : List ℤ), ¬ (56 ∣ m - x)} :=
    elimList_pos_image_eq (by decide) (by decide) (by norm_num)
  have hper56 : ∀ m : ℤ, formulaEq21 (m + 56) = formulaEq21 m + 210 := fun m ↦ by
    simpa using add_zsmul_period formulaEq21_period 7 m
  have hbase : ∀ r ∈ List.range 56,
      ((7 : ℤ) ∣ formulaEq21 (r : ℤ) - 0) ↔
        ¬ (∀ x ∈ ([1, 13, 20, 24, 31, 35, 42, 54] : List ℤ), ¬ ((56 : ℤ) ∣ (r : ℤ) - x)) := by
    simp only [formulaEq21_eq_ediv]
    decide
  have hQR : ∀ m : ℤ,
      (∀ x ∈ ([1, 13, 20, 24, 31, 35, 42, 54] : List ℤ), ¬ (56 ∣ m - x)) ↔
        ¬ (7 ∣ formulaEq21 m) := by
    intro m
    have hdvd := dvd_periodic_iff (f := formulaEq21) (d := 56) (M := 210) (q := 7) (s := 0)
      (by norm_num) hper56 (by norm_num) [1, 13, 20, 24, 31, 35, 42, 54] hbase m
    simpa [sub_zero] using not_iff_not.mpr hdvd.symm
  simpa only [and_assoc] using
    comp_pos_image_eq (fun p : ℤ ↦ ¬ (7 ∣ p)) formulaEq22_eq_elimList
      formulaEq21_pos_image_eq hh hQR

/-- `formulaEq22` maps `{n : ℤ | 1 ≤ n}` bijectively onto
`{p : ℤ | 1 < p ∧ ¬ (2 ∣ p) ∧ ¬ (3 ∣ p) ∧ ¬ (5 ∣ p) ∧ ¬ (7 ∣ p)}`. -/
theorem formulaEq22_pos_bijOn :
    Set.BijOn formulaEq22 {n : ℤ | 1 ≤ n}
      {p : ℤ | 1 < p ∧ ¬ (2 ∣ p) ∧ ¬ (3 ∣ p) ∧ ¬ (5 ∣ p) ∧ ¬ (7 ∣ p)} :=
  pos_bijOn_of formulaEq22_strictMono formulaEq22_pos_image_eq

/-- `formulaEq22` generates precisely all prime numbers in the open interval `]7, 11^2[`. -/
theorem formulaEq22_interval :
    {p : ℕ | p ∈ Set.Ioo 7 (11 ^ 2) ∧ ∃ n : ℤ, 1 ≤ n ∧ formulaEq22 n = p} =
      {p : ℕ | p ∈ Set.Ioo 7 (11 ^ 2) ∧ p.Prime} := by
  refine interval_set_eq (a := 7) (q := 11) (ps := [2, 3, 5, 7]) (by norm_num) (by decide)
    (by decide) fun p _ hp1 ↦ ?_
  rw [formulaEq22_pos_image_eq]
  simp [hp1]

/-- Inverse of `formulaEq22`:
`invFormulaEq22 p = elimListInv 56 [1, 13, 20, 24, 31, 35, 42, 54] (invFormulaEq21 p)`. -/
@[expose] def invFormulaEq22 (p : ℤ) : ℤ :=
  elimListInv 56 [1, 13, 20, 24, 31, 35, 42, 54] (invFormulaEq21 p)

/-- Unfolding lemma for `invFormulaEq22`. -/
theorem invFormulaEq22_def (p : ℤ) :
    invFormulaEq22 p = elimListInv 56 [1, 13, 20, 24, 31, 35, 42, 54] (invFormulaEq21 p) :=
  rfl

/-- `invFormulaEq22` is a left inverse to `formulaEq22` on `ℤ`. -/
@[simp]
theorem invFormulaEq22_formulaEq22 (n₄ : ℤ) :
    invFormulaEq22 (formulaEq22 n₄) = n₄ := by
  rw [invFormulaEq22_def, formulaEq22_eq_elimList, invFormulaEq21_formulaEq21,
    elimListInv_elimList (by norm_num)]

/-- `invFormulaEq22` is a right inverse to `formulaEq22` on
`{p | 1 < p ∧ ¬ (2 ∣ p) ∧ ¬ (3 ∣ p) ∧ ¬ (5 ∣ p) ∧ ¬ (7 ∣ p)}`. -/
theorem formulaEq22_invFormulaEq22_of_mem {p : ℤ} (hp1 : 1 < p) (hp2 : ¬ (2 ∣ p))
    (hp3 : ¬ (3 ∣ p)) (hp5 : ¬ (5 ∣ p)) (hp7 : ¬ (7 ∣ p)) :
    formulaEq22 (invFormulaEq22 p) = p :=
  right_inv_of_mem invFormulaEq22_formulaEq22 formulaEq22_pos_image_eq ⟨hp1, hp2, hp3, hp5, hp7⟩

/-- `invFormulaEq22` maps `{p : ℤ | 1 < p ∧ ¬ (2 ∣ p) ∧ ¬ (3 ∣ p) ∧ ¬ (5 ∣ p) ∧ ¬ (7 ∣ p)}`
bijectively onto `{n : ℤ | 1 ≤ n}`. -/
theorem invFormulaEq22_pos_bijOn :
    Set.BijOn invFormulaEq22
      {p : ℤ | 1 < p ∧ ¬ (2 ∣ p) ∧ ¬ (3 ∣ p) ∧ ¬ (5 ∣ p) ∧ ¬ (7 ∣ p)} {n : ℤ | 1 ≤ n} :=
  inv_pos_bijOn_of formulaEq22_strictMono formulaEq22_pos_image_eq invFormulaEq22_formulaEq22

end Prime7

end Papers.«arxiv_2012_03052»
