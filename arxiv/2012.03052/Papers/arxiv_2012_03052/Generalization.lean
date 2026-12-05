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

public import Papers.arxiv_2012_03052.IntervalTheorem
public import Papers.arxiv_2012_03052.SmallPrimes

/-!
# Section 3.6 Generalization Correspondence and Interval Witnesses (`arXiv:2012.03052v3`)

Lean 4 formalization of the Section 3.6 correspondence (Eqs. `(3.10)`–`(3.11)`) of Ahmed Diab,
*Sequence elimination function and the formulas of prime numbers*
(`Sequence_elimination_function_and_the_formulas_of_prime_numbers.tex`, `arXiv:2012.03052v3`),
bridging the general inductive engine in `IntervalTheorem.lean` with the explicit formulas
`(3.2)`, `(3.4)`, `(3.6)`, `(3.8)`, and `(3.9)` in `SmallPrimes.lean`.
## Source correspondence

- Section 3.6 (Eqs. `(3.10)`–`(3.11)`): `generalPrimeFormulaStage` and
  `generalPrimeFormulaStageInv` model partial-stage formulas `A(P_j)^M` and `A^{-1}(P_j)^M`;
  `generalPrimeFormula_zero_eq_formulaEq15` identifies `A(2)^1` with `(3.2)`,
  `generalPrimeFormula_one_eq_formulaEq17` identifies `A(3)^2` with `(3.4)`,
  `generalPrimeFormulaStage_one_one_eq_formulaEq19` identifies `A(5)^3` with `(3.6)`,
  `generalPrimeFormula_two_eq_formulaEq21` identifies `A(5)^4` with `(3.8)`, and
  `generalPrimeFormula_three_eq_formulaEq22` identifies `A(7)^{12}` with `(3.9)`, together with
  their five inverse identifications.
- Sections 3.1–3.5: `formulaEq15_values_interval`,
  `formulaEq17_values_interval`, `formulaEq21_values_interval`, and `formulaEq22_witnesses`
  verify the explicit prime values across `]2, 3^2[`, `]3, 5^2[`, `]5, 7^2[`, and `]7, 11^2[`
  together with the composite squares `3^2`, `5^2`, `7^2`, and `11^2` at the upper endpoints.
-/

public section

namespace Papers.«arxiv_2012_03052»

section SmallValues

private lemma nth_prime_eq_of_count {p k : ℕ} (hp : p.Prime)
    (hcount : Nat.count Nat.Prime p = k) :
    Nat.nth Nat.Prime k = p := by
  rw [← hcount, Nat.nth_count hp]

/-- The `0`-th prime `P_0` is `2`. -/
theorem nth_prime_zero_eq : Nat.nth Nat.Prime 0 = 2 :=
  nth_prime_eq_of_count (by decide) (by decide)

/-- The `1`-st prime `P_1` is `3`. -/
theorem nth_prime_one_eq : Nat.nth Nat.Prime 1 = 3 :=
  nth_prime_eq_of_count (by decide) (by decide)

/-- The `2`-nd prime `P_2` is `5`. -/
theorem nth_prime_two_eq : Nat.nth Nat.Prime 2 = 5 :=
  nth_prime_eq_of_count (by decide) (by decide)

/-- The `3`-rd prime `P_3` is `7`. -/
theorem nth_prime_three_eq : Nat.nth Nat.Prime 3 = 7 :=
  nth_prime_eq_of_count (by decide) (by decide)

/-- The `4`-th prime `P_4` is `11`. -/
theorem nth_prime_four_eq : Nat.nth Nat.Prime 4 = 11 :=
  nth_prime_eq_of_count (by decide) (by decide)

/-- Primorial up to `P_1 = 3`: `primorialUpTo 1 = 6`. -/
theorem primorialUpTo_one : primorialUpTo 1 = 6 := by
  rw [primorialUpTo_succ, primorialUpTo_zero, nth_prime_one_eq]

/-- Primorial up to `P_2 = 5`: `primorialUpTo 2 = 30`. -/
theorem primorialUpTo_two : primorialUpTo 2 = 30 := by
  rw [primorialUpTo_succ, primorialUpTo_one, nth_prime_two_eq]

/-- Primorial up to `P_3 = 7`: `primorialUpTo 3 = 210`. -/
theorem primorialUpTo_three : primorialUpTo 3 = 210 := by
  rw [primorialUpTo_succ, primorialUpTo_two, nth_prime_three_eq]

/-- Totient of the primorial up to `P_1 = 3`: `totientUpTo 1 = 2`. -/
theorem totientUpTo_one : totientUpTo 1 = 2 := by
  rw [totientUpTo_succ, totientUpTo_zero, nth_prime_one_eq]

/-- Totient of the primorial up to `P_2 = 5`: `totientUpTo 2 = 8`. -/
theorem totientUpTo_two : totientUpTo 2 = 8 := by
  rw [totientUpTo_succ, totientUpTo_one, nth_prime_two_eq]

/-- Totient of the primorial up to `P_3 = 7`: `totientUpTo 3 = 48`. -/
theorem totientUpTo_three : totientUpTo 3 = 48 := by
  rw [totientUpTo_succ, totientUpTo_two, nth_prime_three_eq]

/-- Eliminated sequence count at stage `1` (`A(3)^2`): `stageCount 1 = 2`. -/
theorem stageCount_one : stageCount 1 = 2 := by
  rw [stageCount_succ, stageCount_zero, totientUpTo_zero]

/-- Eliminated sequence count at stage `2` (`A(5)^4`): `stageCount 2 = 4`. -/
theorem stageCount_two : stageCount 2 = 4 := by
  rw [stageCount_succ, stageCount_one, totientUpTo_one]

/-- Eliminated sequence count at stage `3` (`A(7)^{12}`): `stageCount 3 = 12`. -/
theorem stageCount_three : stageCount 3 = 12 := by
  rw [stageCount_succ, stageCount_two, totientUpTo_two]

/-- Eliminated sequence count after eliminating the first residue at stage `1` (`A(5)^3`):
`stageCount 1 + 1 = 3`. -/
theorem stageCount_one_add_one : stageCount 1 + 1 = 3 := by
  rw [stageCount_one]

end SmallValues

section PartialStage

/-- Partial-stage iterated-SEF prime formula, eliminating only the first `k` residue sequences
of `generalPrimeFormulaResidues j` from `generalPrimeFormula j`. -/
@[expose] noncomputable def generalPrimeFormulaStage (j k : ℕ) (n : ℤ) : ℤ :=
  generalPrimeFormula j
    (elimList (Nat.nth Nat.Prime (j + 1) * totientUpTo j : ℕ)
      ((generalPrimeFormulaResidues j).take k) n)

/-- Partial-stage inverse `A^{-1}(P_j)^M` corresponding to `generalPrimeFormulaStage j k`. -/
@[expose] noncomputable def generalPrimeFormulaStageInv (j k : ℕ) (p : ℤ) : ℤ :=
  elimListInv (Nat.nth Nat.Prime (j + 1) * totientUpTo j : ℕ)
    ((generalPrimeFormulaResidues j).take k) (generalPrimeFormulaInv j p)

/-- Unfolding lemma for `generalPrimeFormulaStage`. -/
theorem generalPrimeFormulaStage_def (j k : ℕ) (n : ℤ) :
    generalPrimeFormulaStage j k n =
      generalPrimeFormula j
        (elimList (Nat.nth Nat.Prime (j + 1) * totientUpTo j : ℕ)
          ((generalPrimeFormulaResidues j).take k) n) :=
  rfl

/-- Unfolding lemma for `generalPrimeFormulaStageInv`. -/
theorem generalPrimeFormulaStageInv_def (j k : ℕ) (p : ℤ) :
    generalPrimeFormulaStageInv j k p =
      elimListInv (Nat.nth Nat.Prime (j + 1) * totientUpTo j : ℕ)
        ((generalPrimeFormulaResidues j).take k) (generalPrimeFormulaInv j p) :=
  rfl

/-- Taking `0` residues in `generalPrimeFormulaStage j 0` recovers `generalPrimeFormula j`. -/
@[simp]
theorem generalPrimeFormulaStage_zero (j : ℕ) (n : ℤ) :
    generalPrimeFormulaStage j 0 n = generalPrimeFormula j n := by
  rw [generalPrimeFormulaStage_def, List.take_zero, elimList_nil]

/-- Taking `0` residues in `generalPrimeFormulaStageInv j 0` recovers `generalPrimeFormulaInv j`.
-/
@[simp]
theorem generalPrimeFormulaStageInv_zero (j : ℕ) (p : ℤ) :
    generalPrimeFormulaStageInv j 0 p = generalPrimeFormulaInv j p := by
  rw [generalPrimeFormulaStageInv_def, List.take_zero, elimListInv_nil]

/-- Taking all `totientUpTo j ≤ k` residues in `generalPrimeFormulaStage j k` recovers
`generalPrimeFormula (j + 1)`. -/
theorem generalPrimeFormulaStage_full {j k : ℕ} (hk : totientUpTo j ≤ k) :
    generalPrimeFormulaStage j k = generalPrimeFormula (j + 1) := by
  ext n
  rw [generalPrimeFormulaStage_def, generalPrimeFormula_succ]
  have hlen : (generalPrimeFormulaResidues j).length ≤ k := by
    rw [generalPrimeFormulaResidues_length]
    exact hk
  rw [List.take_of_length_le hlen]

/-- Taking all `totientUpTo j ≤ k` residues in `generalPrimeFormulaStageInv j k` recovers
`generalPrimeFormulaInv (j + 1)`. -/
theorem generalPrimeFormulaStageInv_full {j k : ℕ} (hk : totientUpTo j ≤ k) :
    generalPrimeFormulaStageInv j k = generalPrimeFormulaInv (j + 1) := by
  ext p
  rw [generalPrimeFormulaStageInv_def, generalPrimeFormulaInv_succ]
  have hlen : (generalPrimeFormulaResidues j).length ≤ k := by
    rw [generalPrimeFormulaResidues_length]
    exact hk
  rw [List.take_of_length_le hlen]

private lemma take_residues_length_lt_mul (j k : ℕ) :
    (((generalPrimeFormulaResidues j).take k).length : ℤ) <
      ((Nat.nth Nat.Prime (j + 1) * totientUpTo j : ℕ) : ℤ) := by
  have htake : ((generalPrimeFormulaResidues j).take k).length ≤ totientUpTo j := by
    calc
      ((generalPrimeFormulaResidues j).take k).length =
          min k (generalPrimeFormulaResidues j).length := List.length_take
      _ ≤ (generalPrimeFormulaResidues j).length := Nat.min_le_right _ _
      _ = totientUpTo j := generalPrimeFormulaResidues_length j
  have hP : 1 < Nat.nth Nat.Prime (j + 1) := (Nat.prime_nth_prime (j + 1)).one_lt
  have hT : 0 < totientUpTo j := totientUpTo_pos j
  have hlt : totientUpTo j < Nat.nth Nat.Prime (j + 1) * totientUpTo j :=
    lt_mul_left hT hP
  exact_mod_cast htake.trans_lt hlt

private lemma add_mul_period_of_general {j : ℕ} (k : ℕ) (x : ℤ) :
    generalPrimeFormula j (x + (k : ℤ) * (totientUpTo j : ℤ)) =
      generalPrimeFormula j x + (k : ℤ) * (primorialUpTo j : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    calc
      generalPrimeFormula j (x + ((k : ℤ) + 1) * (totientUpTo j : ℤ)) =
          generalPrimeFormula j
            ((x + (k : ℤ) * (totientUpTo j : ℤ)) + (totientUpTo j : ℤ)) := by
        ring_nf
      _ = generalPrimeFormula j (x + (k : ℤ) * (totientUpTo j : ℤ)) +
          (primorialUpTo j : ℤ) :=
        generalPrimeFormula_add_period j _
      _ = generalPrimeFormula j x + (k : ℤ) * (primorialUpTo j : ℤ) +
          (primorialUpTo j : ℤ) := by
        rw [ih]
      _ = generalPrimeFormula j x + ((k : ℤ) + 1) * (primorialUpTo j : ℤ) := by
        ring

/-- `generalPrimeFormulaStage j k` is strictly monotone on `ℤ` for all `j, k : ℕ`. -/
theorem generalPrimeFormulaStage_strictMono (j k : ℕ) :
    StrictMono (generalPrimeFormulaStage j k) := by
  have hfn : generalPrimeFormulaStage j k =
      generalPrimeFormula j ∘
        elimList (Nat.nth Nat.Prime (j + 1) * totientUpTo j : ℕ)
          ((generalPrimeFormulaResidues j).take k) := by
    ext n
    exact generalPrimeFormulaStage_def j k n
  rw [hfn]
  exact (generalPrimeFormula_strictMono j).comp
    (elimList_strictMono (take_residues_length_lt_mul j k))

/-- Quasi-periodicity of `generalPrimeFormulaStage j k`: shifting the input by
`P_{j+1} * totientUpTo j - min k (totientUpTo j)` adds `primorialUpTo (j + 1)` to the output. -/
theorem generalPrimeFormulaStage_add_period (j k : ℕ) (n : ℤ) :
    generalPrimeFormulaStage j k
      (n + (((Nat.nth Nat.Prime (j + 1) * totientUpTo j : ℕ) : ℤ) -
        (min k (totientUpTo j) : ℤ))) =
      generalPrimeFormulaStage j k n + (primorialUpTo (j + 1) : ℤ) := by
  have hlen : (((generalPrimeFormulaResidues j).take k).length : ℤ) =
      (min k (totientUpTo j) : ℤ) := by
    rw [List.length_take, generalPrimeFormulaResidues_length, Nat.cast_min]
  rw [generalPrimeFormulaStage_def, generalPrimeFormulaStage_def, ← hlen,
    elimList_add_period (take_residues_length_lt_mul j k)]
  have hM : ((Nat.nth Nat.Prime (j + 1) * totientUpTo j : ℕ) : ℤ) =
      (Nat.nth Nat.Prime (j + 1) : ℤ) * (totientUpTo j : ℤ) := by
    push_cast
    rfl
  rw [hM, add_mul_period_of_general (Nat.nth Nat.Prime (j + 1))]
  have hQ : (primorialUpTo (j + 1) : ℤ) =
      (Nat.nth Nat.Prime (j + 1) : ℤ) * (primorialUpTo j : ℤ) := by
    rw [primorialUpTo_succ]
    push_cast
    ring
  rw [hQ]

/-- `generalPrimeFormulaStageInv j k` is a left inverse to `generalPrimeFormulaStage j k` on
all of `ℤ` for every `j, k : ℕ`. -/
@[simp]
theorem generalPrimeFormulaStageInv_generalPrimeFormulaStage (j k : ℕ) (n : ℤ) :
    generalPrimeFormulaStageInv j k (generalPrimeFormulaStage j k n) = n := by
  rw [generalPrimeFormulaStageInv_def, generalPrimeFormulaStage_def,
    generalPrimeFormulaInv_generalPrimeFormula]
  exact elimListInv_elimList (take_residues_length_lt_mul j k) n

private lemma take_residues_pairwise (j k : ℕ) :
    ((generalPrimeFormulaResidues j).take k).Pairwise (· < ·) :=
  (generalPrimeFormulaResidues_pairwise j).sublist (List.take_sublist _ _)

private lemma take_residues_mem_bounds (j k : ℕ) :
    ∀ x ∈ (generalPrimeFormulaResidues j).take k,
      1 ≤ x ∧ x ≤ ((Nat.nth Nat.Prime (j + 1) * totientUpTo j : ℕ) : ℤ) :=
  fun x hx ↦ generalPrimeFormulaResidues_mem_bounds j x (List.mem_of_mem_take hx)

/-- Exact image of `{n : ℤ | 1 ≤ n}` under `generalPrimeFormulaStage j k`: it consists of the
elements `m ∈ siftedSet j` whose `generalPrimeFormulaInv j m` avoids the first `k` residue
classes of `generalPrimeFormulaResidues j` modulo `P_{j+1} * totientUpTo j`. -/
theorem generalPrimeFormulaStage_pos_image_eq (j k : ℕ) :
    generalPrimeFormulaStage j k '' {n : ℤ | 1 ≤ n} =
      {p : ℤ | (∃ m ∈ siftedSet j, p = m) ∧
        ∀ x ∈ (generalPrimeFormulaResidues j).take k,
          ¬ (((Nat.nth Nat.Prime (j + 1) * totientUpTo j : ℕ) : ℤ) ∣
            generalPrimeFormulaInv j p - x)} := by
  have hfn : generalPrimeFormulaStage j k =
      generalPrimeFormula j ∘
        elimList (Nat.nth Nat.Prime (j + 1) * totientUpTo j : ℕ)
          ((generalPrimeFormulaResidues j).take k) := by
    ext n
    exact generalPrimeFormulaStage_def j k n
  rw [hfn, Set.image_comp,
    elimList_pos_image_eq (take_residues_pairwise j k) (take_residues_mem_bounds j k)
      (take_residues_length_lt_mul j k)]
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, ⟨hq1, hq_ndvd⟩, rfl⟩
    have hp_sift : ∃ m ∈ siftedSet j, generalPrimeFormula j q = m := by
      have him : generalPrimeFormula j q ∈ generalPrimeFormula j '' {n : ℤ | 1 ≤ n} :=
        ⟨q, hq1, rfl⟩
      rwa [generalPrimeFormula_pos_image_eq j] at him
    refine ⟨hp_sift, ?_⟩
    simpa [generalPrimeFormulaInv_generalPrimeFormula] using hq_ndvd
  · rintro ⟨⟨m, hm_sift, rfl⟩, hm_ndvd⟩
    have hm_img : (m : ℤ) ∈ generalPrimeFormula j '' {n : ℤ | 1 ≤ n} := by
      rw [generalPrimeFormula_pos_image_eq j]
      exact ⟨m, hm_sift, rfl⟩
    obtain ⟨q, hq1, hqm⟩ := hm_img
    refine ⟨q, ⟨hq1, ?_⟩, hqm⟩
    simpa [← hqm, generalPrimeFormulaInv_generalPrimeFormula] using hm_ndvd

/-- `generalPrimeFormulaStageInv j k` is a right inverse to `generalPrimeFormulaStage j k` on
the uneliminated partial-stage sifted set. -/
theorem generalPrimeFormulaStage_generalPrimeFormulaStageInv_of_mem (j k : ℕ) {m : ℕ}
    (hm : m ∈ siftedSet j)
    (hres : ∀ x ∈ (generalPrimeFormulaResidues j).take k,
      ¬ (((Nat.nth Nat.Prime (j + 1) * totientUpTo j : ℕ) : ℤ) ∣
        generalPrimeFormulaInv j m - x)) :
    generalPrimeFormulaStage j k (generalPrimeFormulaStageInv j k m) = m := by
  have him : (m : ℤ) ∈ generalPrimeFormulaStage j k '' {n : ℤ | 1 ≤ n} := by
    rw [generalPrimeFormulaStage_pos_image_eq j k]
    exact ⟨⟨m, hm, rfl⟩, hres⟩
  obtain ⟨n, _, hnm⟩ := him
  rw [← hnm, generalPrimeFormulaStageInv_generalPrimeFormulaStage]

/-- Two-sided inverse relation between `generalPrimeFormulaStageInv j k` and
`generalPrimeFormulaStage j k` on `{n : ℤ | 1 ≤ n}` and the partial-stage sifted image. -/
theorem generalPrimeFormulaStage_pos_invOn (j k : ℕ) :
    Set.InvOn (generalPrimeFormulaStageInv j k) (generalPrimeFormulaStage j k)
      {n : ℤ | 1 ≤ n}
      {p : ℤ | (∃ m ∈ siftedSet j, p = m) ∧
        ∀ x ∈ (generalPrimeFormulaResidues j).take k,
          ¬ (((Nat.nth Nat.Prime (j + 1) * totientUpTo j : ℕ) : ℤ) ∣
            generalPrimeFormulaInv j p - x)} :=
  ⟨fun n _ ↦ generalPrimeFormulaStageInv_generalPrimeFormulaStage j k n, by
    rintro p ⟨⟨m, hm, rfl⟩, hres⟩
    exact generalPrimeFormulaStage_generalPrimeFormulaStageInv_of_mem j k hm hres⟩

/-- Forward bijection of `generalPrimeFormulaStage j k` from `{n : ℤ | 1 ≤ n}` onto the
partial-stage sifted image. -/
theorem generalPrimeFormulaStage_pos_bijOn (j k : ℕ) :
    Set.BijOn (generalPrimeFormulaStage j k)
      {n : ℤ | 1 ≤ n}
      {p : ℤ | (∃ m ∈ siftedSet j, p = m) ∧
        ∀ x ∈ (generalPrimeFormulaResidues j).take k,
          ¬ (((Nat.nth Nat.Prime (j + 1) * totientUpTo j : ℕ) : ℤ) ∣
            generalPrimeFormulaInv j p - x)} := by
  rw [← generalPrimeFormulaStage_pos_image_eq j k]
  exact (generalPrimeFormulaStage_strictMono j k).injective.injOn.bijOn_image

/-- Inverse bijection `generalPrimeFormulaStageInv j k` from the partial-stage sifted image
onto `{n : ℤ | 1 ≤ n}`. -/
theorem generalPrimeFormulaStageInv_pos_bijOn (j k : ℕ) :
    Set.BijOn (generalPrimeFormulaStageInv j k)
      {p : ℤ | (∃ m ∈ siftedSet j, p = m) ∧
        ∀ x ∈ (generalPrimeFormulaResidues j).take k,
          ¬ (((Nat.nth Nat.Prime (j + 1) * totientUpTo j : ℕ) : ℤ) ∣
            generalPrimeFormulaInv j p - x)}
      {n : ℤ | 1 ≤ n} := by
  refine (generalPrimeFormulaStage_pos_invOn j k).symm.bijOn (fun p hp ↦ ?_)
    (generalPrimeFormulaStage_pos_bijOn j k).mapsTo
  have hp_img : p ∈ generalPrimeFormulaStage j k '' {n : ℤ | 1 ≤ n} := by
    rw [generalPrimeFormulaStage_pos_image_eq j k]
    exact hp
  obtain ⟨n, hn, rfl⟩ := hp_img
  rwa [generalPrimeFormulaStageInv_generalPrimeFormulaStage]

end PartialStage

section Section36Correspondence

private lemma formulaEq17_eq_ediv (n₁ : ℤ) :
    formulaEq17 n₁ = 2 * ((3 * n₁ + 1) / 2) + 1 := by
  rw [formulaEq17_def, formulaEq15_eq, stepEq16_def, sef_eq_ediv (by norm_num : (0 : ℤ) < 2)]
  norm_num

private lemma formulaEq21_eq_ediv (n₃ : ℤ) :
    formulaEq21 n₃ = 2 * ((3 * ((10 * ((9 * n₃ + 1) / 8) + 8) / 9) + 1) / 2) + 1 := by
  rw [formulaEq21_def, formulaEq19_def, stepEq18_def, stepEq20_def, formulaEq17_eq_ediv,
    sef_eq_ediv (by norm_num : (0 : ℤ) < 9), sef_eq_ediv (by norm_num : (0 : ℤ) < 8)]
  norm_num

private lemma formulaEq22_eq_ediv (n₄ : ℤ) :
    formulaEq22 n₄ =
      2 * ((3 * ((10 * ((9 * ((56 * ((55 * ((54 * ((53 * ((52 * ((51 * ((50 *
        ((49 * n₄ + 1) / 48) + 13) / 49) + 20) / 50) + 24) / 51) + 31) / 52) +
        35) / 53) + 42) / 54) + 54) / 55) + 1) / 8) + 8) / 9) + 1) / 2) + 1 := by
  rw [formulaEq22_def, formulaEq21_eq_ediv, bEq22_def, kEq22_def,
    sef_eq_ediv (by norm_num : (0 : ℤ) < 55),
    sef_eq_ediv (by norm_num : (0 : ℤ) < 54),
    sef_eq_ediv (by norm_num : (0 : ℤ) < 53),
    sef_eq_ediv (by norm_num : (0 : ℤ) < 52),
    sef_eq_ediv (by norm_num : (0 : ℤ) < 51),
    sef_eq_ediv (by norm_num : (0 : ℤ) < 50),
    sef_eq_ediv (by norm_num : (0 : ℤ) < 49),
    sef_eq_ediv (by norm_num : (0 : ℤ) < 48)]
  norm_num

/-- Exact residue list at stage `0` (`P_1 = 3`): `generalPrimeFormulaResidues 0 = [1]`. -/
theorem generalPrimeFormulaResidues_zero :
    generalPrimeFormulaResidues 0 = [1] := by
  rw [generalPrimeFormulaResidues_def, nth_prime_one_eq, totientUpTo_zero]
  simp only [generalPrimeFormula_zero_eq]
  decide

/-- Identification of stage `0` (`A(2)^1`) with `formulaEq15`. -/
theorem generalPrimeFormula_zero_eq_formulaEq15 (n : ℤ) :
    generalPrimeFormula 0 n = formulaEq15 n := by
  rw [generalPrimeFormula_zero, formulaEq15_def, formulaEq14_def]

/-- Identification of inverse stage `0` (`A^{-1}(2)^1`) with `invFormulaEq15`. -/
theorem generalPrimeFormulaInv_zero_eq_invFormulaEq15 (p : ℤ) :
    generalPrimeFormulaInv 0 p = invFormulaEq15 p := by
  rw [generalPrimeFormulaInv_zero, invFormulaEq15_def]

/-- Identification of stage `1` (`A(3)^2`) with `formulaEq17`. -/
theorem generalPrimeFormula_one_eq_formulaEq17 (n : ℤ) :
    generalPrimeFormula 1 n = formulaEq17 n := by
  rw [generalPrimeFormula_succ, nth_prime_one_eq, totientUpTo_zero,
    generalPrimeFormulaResidues_zero, generalPrimeFormula_zero_eq_formulaEq15]
  simp only [elimList_cons, elimList_nil, List.map_nil]
  rw [formulaEq17_def, stepEq16_def]
  norm_num

/-- Identification of inverse stage `1` (`A^{-1}(3)^2`) with `invFormulaEq17`. -/
theorem generalPrimeFormulaInv_one_eq_invFormulaEq17 (p : ℤ) :
    generalPrimeFormulaInv 1 p = invFormulaEq17 p := by
  rw [generalPrimeFormulaInv_succ, nth_prime_one_eq, totientUpTo_zero,
    generalPrimeFormulaResidues_zero, generalPrimeFormulaInv_zero_eq_invFormulaEq15]
  simp only [elimListInv_cons, elimListInv_nil, List.map_nil]
  rw [invFormulaEq17_def]
  norm_num

/-- Exact residue list at stage `1` (`P_2 = 5`): `generalPrimeFormulaResidues 1 = [1, 8]`. -/
theorem generalPrimeFormulaResidues_one :
    generalPrimeFormulaResidues 1 = [1, 8] := by
  rw [generalPrimeFormulaResidues_def, nth_prime_two_eq, totientUpTo_one]
  simp only [generalPrimeFormula_one_eq_formulaEq17, formulaEq17_eq_ediv]
  decide

/-- Identification of partial stage `(1, 1)` (`A(5)^3`) with `formulaEq19`. -/
theorem generalPrimeFormulaStage_one_one_eq_formulaEq19 (n : ℤ) :
    generalPrimeFormulaStage 1 1 n = formulaEq19 n := by
  rw [generalPrimeFormulaStage_def, nth_prime_two_eq, totientUpTo_one,
    generalPrimeFormulaResidues_one, generalPrimeFormula_one_eq_formulaEq17]
  simp only [List.take_succ_cons, List.take_zero, elimList_cons, elimList_nil, List.map_nil]
  rw [formulaEq19_def, stepEq18_def]
  norm_num

/-- Identification of inverse partial stage `(1, 1)` (`A^{-1}(5)^3`) with `invFormulaEq19`. -/
theorem generalPrimeFormulaStageInv_one_one_eq_invFormulaEq19 (p : ℤ) :
    generalPrimeFormulaStageInv 1 1 p = invFormulaEq19 p := by
  rw [generalPrimeFormulaStageInv_def, nth_prime_two_eq, totientUpTo_one,
    generalPrimeFormulaResidues_one, generalPrimeFormulaInv_one_eq_invFormulaEq17]
  simp only [List.take_succ_cons, List.take_zero, elimListInv_cons, elimListInv_nil, List.map_nil]
  rw [invFormulaEq19_def]
  norm_num

/-- Identification of stage `2` (`A(5)^4`) with `formulaEq21`. -/
theorem generalPrimeFormula_two_eq_formulaEq21 (n : ℤ) :
    generalPrimeFormula 2 n = formulaEq21 n := by
  rw [generalPrimeFormula_succ, nth_prime_two_eq, totientUpTo_one,
    generalPrimeFormulaResidues_one, generalPrimeFormula_one_eq_formulaEq17,
    formulaEq21_eq_elimList]
  norm_num

/-- Identification of inverse stage `2` (`A^{-1}(5)^4`) with `invFormulaEq21`. -/
theorem generalPrimeFormulaInv_two_eq_invFormulaEq21 (p : ℤ) :
    generalPrimeFormulaInv 2 p = invFormulaEq21 p := by
  rw [generalPrimeFormulaInv_succ, nth_prime_two_eq, totientUpTo_one,
    generalPrimeFormulaResidues_one, generalPrimeFormulaInv_one_eq_invFormulaEq17,
    invFormulaEq21_eq_elimListInv]
  norm_num

/-- Exact residue list at stage `2` (`P_3 = 7`):
`generalPrimeFormulaResidues 2 = [1, 13, 20, 24, 31, 35, 42, 54]`. -/
theorem generalPrimeFormulaResidues_two :
    generalPrimeFormulaResidues 2 = [1, 13, 20, 24, 31, 35, 42, 54] := by
  rw [generalPrimeFormulaResidues_def, nth_prime_three_eq, totientUpTo_two]
  simp only [generalPrimeFormula_two_eq_formulaEq21, formulaEq21_eq_ediv]
  decide

/-- Identification of stage `3` (`A(7)^{12}`) with `formulaEq22`. -/
theorem generalPrimeFormula_three_eq_formulaEq22 (n : ℤ) :
    generalPrimeFormula 3 n = formulaEq22 n := by
  rw [generalPrimeFormula_succ, nth_prime_three_eq, totientUpTo_two,
    generalPrimeFormulaResidues_two, generalPrimeFormula_two_eq_formulaEq21,
    formulaEq22_eq_elimList]
  norm_num

/-- Identification of inverse stage `3` (`A^{-1}(7)^{12}`) with `invFormulaEq22`. -/
theorem generalPrimeFormulaInv_three_eq_invFormulaEq22 (p : ℤ) :
    generalPrimeFormulaInv 3 p = invFormulaEq22 p := by
  rw [generalPrimeFormulaInv_succ, nth_prime_three_eq, totientUpTo_two,
    generalPrimeFormulaResidues_two, generalPrimeFormulaInv_two_eq_invFormulaEq21,
    invFormulaEq22_def]
  norm_num

end Section36Correspondence

section IntervalWitnesses

/-- Concrete prime evaluations of `formulaEq15` across `]2, 3^2[` (`[1, 2, 3] ↦ [3, 5, 7]`)
together with the composite upper-endpoint witness `formulaEq15 4 = 9 = 3^2`. -/
theorem formulaEq15_values_interval :
    ([1, 2, 3] : List ℤ).map formulaEq15 = [3, 5, 7] ∧
      formulaEq15 4 = 9 ∧ formulaEq15 4 = 3 ^ 2 ∧ ¬ Nat.Prime 9 := by
  simp only [List.map_cons, List.map_nil, formulaEq15_eq]
  decide

/-- Concrete prime evaluations of `formulaEq17` across `]3, 5^2[` (`1..7`) together with the
composite upper-endpoint witness `formulaEq17 8 = 25 = 5^2`. -/
theorem formulaEq17_values_interval :
    (List.range 7).map (fun k : ℕ ↦ formulaEq17 ((k : ℤ) + 1)) =
        [5, 7, 11, 13, 17, 19, 23] ∧
      formulaEq17 8 = 25 ∧ formulaEq17 8 = 5 ^ 2 ∧ ¬ Nat.Prime 25 := by
  simp only [formulaEq17_eq_ediv]
  decide

/-- Concrete prime evaluations of `formulaEq21` across `]5, 7^2[` (`1..12`) together with the
composite upper-endpoint witness `formulaEq21 13 = 49 = 7^2`. -/
theorem formulaEq21_values_interval :
    (List.range 12).map (fun k : ℕ ↦ formulaEq21 ((k : ℤ) + 1)) =
        [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] ∧
      formulaEq21 13 = 49 ∧ formulaEq21 13 = 7 ^ 2 ∧ ¬ Nat.Prime 49 := by
  simp only [formulaEq21_eq_ediv]
  decide

/-- Concrete witnesses for `formulaEq22` and `invFormulaEq22` on `]7, 11^2[` and its first
full period: `1 ↦ 11`, `26 ↦ 113` (prime), `27 ↦ 121` (composite `11^2`), `48 ↦ 211`, and
`invFormulaEq22 113 = 26`. -/
theorem formulaEq22_witnesses :
    formulaEq22 1 = 11 ∧ formulaEq22 26 = 113 ∧ formulaEq22 27 = 121 ∧
      formulaEq22 48 = 211 ∧ invFormulaEq22 113 = 26 ∧
      Nat.Prime 113 ∧ ¬ Nat.Prime 121 := by
  have hvals :
      formulaEq22 1 = 11 ∧ formulaEq22 26 = 113 ∧ formulaEq22 27 = 121 ∧
        formulaEq22 48 = 211 ∧ Nat.Prime 113 ∧ ¬ Nat.Prime 121 := by
    simp only [formulaEq22_eq_ediv]
    decide
  refine ⟨hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1, ?_, hvals.2.2.2.2.1, hvals.2.2.2.2.2⟩
  rw [← hvals.2.1, invFormulaEq22_formulaEq22]

end IntervalWitnesses

end Papers.«arxiv_2012_03052»
