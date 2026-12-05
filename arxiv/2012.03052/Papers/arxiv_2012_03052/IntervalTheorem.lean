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

public import Mathlib.NumberTheory.Primorial
public import Papers.arxiv_2012_03052.Elimination

/-!
# General Interval Theorem and Iterated-SEF Prime Formula (`arXiv:2012.03052v3`)

Lean 4 formalization of Sections 3.5–3.6 (Eqs. `(3.10)`–`(3.11)`) of Ahmed Diab,
*Sequence elimination function and the formulas of prime numbers*
(`Sequence_elimination_function_and_the_formulas_of_prime_numbers.tex`, `arXiv:2012.03052v3`).
## Source correspondence

- Section 3.5: `primorialUpTo`, `totientUpTo`, `siftedSet`, and
  `siftedSet_inter_Ioo_eq_primes` formalize the general open prime-generating interval
  `]P_j, P_{j+1}^2[` for every stage `j : ℕ`.
- Section 3.6 (Eqs. `(3.10)`–`(3.11)`): `generalPrimeFormula j` formalizes the
  generalized formula `A(P_j)^M`, `stageCount j` tracks the number `M` of eliminated residue
  sequences, `generalPrimeFormulaInv j` formalizes the inverse `A^{-1}(P_j)^M`, and
  `generalPrimeFormula_interval` proves that `generalPrimeFormula j` generates precisely all
  primes in `]P_j, P_{j+1}^2[` for all `j : ℕ`.
-/

public section

namespace Papers.«arxiv_2012_03052»

section SiftedInterval

/-- Product of the first `j + 1` primes: `primorialUpTo j = ∏ i ∈ Finset.range (j + 1), P_i`. -/
@[expose] noncomputable def primorialUpTo (j : ℕ) : ℕ :=
  ∏ i ∈ Finset.range (j + 1), Nat.nth Nat.Prime i

/-- Unfolding lemma for `primorialUpTo`. -/
theorem primorialUpTo_def (j : ℕ) :
    primorialUpTo j = ∏ i ∈ Finset.range (j + 1), Nat.nth Nat.Prime i :=
  rfl

/-- Base value `primorialUpTo 0 = 2`. -/
@[simp]
theorem primorialUpTo_zero : primorialUpTo 0 = 2 := by
  simp [primorialUpTo]

/-- Recursive step `primorialUpTo (j + 1) = primorialUpTo j * P_{j+1}`. -/
theorem primorialUpTo_succ (j : ℕ) :
    primorialUpTo (j + 1) = primorialUpTo j * Nat.nth Nat.Prime (j + 1) := by
  simp [primorialUpTo, Finset.prod_range_succ]

/-- Every `primorialUpTo j` is strictly positive. -/
theorem primorialUpTo_pos (j : ℕ) : 0 < primorialUpTo j := by
  rw [primorialUpTo_def]
  exact Finset.prod_pos fun i _ ↦ (Nat.prime_nth_prime i).pos

/-- Identification of `primorialUpTo j` with Mathlib's `primorial (Nat.nth Nat.Prime j)`. -/
theorem primorialUpTo_eq_primorial (j : ℕ) :
    primorialUpTo j = primorial (Nat.nth Nat.Prime j) := by
  rw [primorialUpTo_def, primorial_eq_prod_primesLE]
  have hinj : ∀ a ∈ Finset.range (j + 1), ∀ b ∈ Finset.range (j + 1),
      Nat.nth Nat.Prime a = Nat.nth Nat.Prime b → a = b :=
    fun _ _ _ _ h ↦ Nat.nth_injective Nat.infinite_setOfPred_prime h
  have hprod : ∏ i ∈ Finset.range (j + 1), Nat.nth Nat.Prime i =
      ∏ p ∈ (Finset.range (j + 1)).image (Nat.nth Nat.Prime), p :=
    (Finset.prod_image (f := id) hinj).symm
  rw [hprod]
  congr 1
  ext p
  simp only [Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff, Nat.mem_primesLE]
  constructor
  · rintro ⟨i, hij, rfl⟩
    exact ⟨(Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr hij, Nat.prime_nth_prime i⟩
  · rintro ⟨hp_le, hp⟩
    refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hp⟩
    rw [← Nat.nth_le_nth Nat.infinite_setOfPred_prime, Nat.nth_count hp]
    exact hp_le

/-- A prime `p` divides `primorialUpTo j` if and only if `p ≤ Nat.nth Nat.Prime j`. -/
theorem prime_dvd_primorialUpTo_iff (j : ℕ) {p : ℕ} (hp : p.Prime) :
    p ∣ primorialUpTo j ↔ p ≤ Nat.nth Nat.Prime j := by
  rw [primorialUpTo_eq_primorial]
  exact hp.dvd_primorial_iff

/-- The `i`-th prime divides `primorialUpTo j` if and only if `i ≤ j`. -/
theorem nth_prime_dvd_primorialUpTo_iff (i j : ℕ) :
    Nat.nth Nat.Prime i ∣ primorialUpTo j ↔ i ≤ j := by
  rw [prime_dvd_primorialUpTo_iff j (Nat.prime_nth_prime i),
    Nat.nth_le_nth Nat.infinite_setOfPred_prime]

/-- `primorialUpTo j` is coprime to the next prime `Nat.nth Nat.Prime (j + 1)`. -/
theorem coprime_primorialUpTo_nth_prime_succ (j : ℕ) :
    Nat.Coprime (primorialUpTo j) (Nat.nth Nat.Prime (j + 1)) := by
  rw [Nat.coprime_comm, (Nat.prime_nth_prime (j + 1)).coprime_iff_not_dvd,
    nth_prime_dvd_primorialUpTo_iff]
  omega

/-- Product of `P_i - 1` over the first `j + 1` primes, equal to `φ(primorialUpTo j)`. -/
@[expose] noncomputable def totientUpTo (j : ℕ) : ℕ :=
  ∏ i ∈ Finset.range (j + 1), (Nat.nth Nat.Prime i - 1)

/-- Unfolding lemma for `totientUpTo`. -/
theorem totientUpTo_def (j : ℕ) :
    totientUpTo j = ∏ i ∈ Finset.range (j + 1), (Nat.nth Nat.Prime i - 1) :=
  rfl

/-- Base value `totientUpTo 0 = 1`. -/
@[simp]
theorem totientUpTo_zero : totientUpTo 0 = 1 := by
  simp [totientUpTo]

/-- Recursive step `totientUpTo (j + 1) = totientUpTo j * (P_{j+1} - 1)`. -/
theorem totientUpTo_succ (j : ℕ) :
    totientUpTo (j + 1) = totientUpTo j * (Nat.nth Nat.Prime (j + 1) - 1) := by
  simp [totientUpTo, Finset.prod_range_succ]

/-- Every `totientUpTo j` is strictly positive. -/
theorem totientUpTo_pos (j : ℕ) : 0 < totientUpTo j := by
  rw [totientUpTo_def]
  refine Finset.prod_pos fun i _ ↦ ?_
  have h2 := (Nat.prime_nth_prime i).two_le
  omega

/-- For all `j : ℕ`, `totientUpTo j < primorialUpTo j`. -/
theorem totientUpTo_lt_primorialUpTo (j : ℕ) : totientUpTo j < primorialUpTo j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [totientUpTo_succ, primorialUpTo_succ]
    have hP : 2 ≤ Nat.nth Nat.Prime (j + 1) := (Nat.prime_nth_prime (j + 1)).two_le
    exact Nat.mul_lt_mul_of_lt_of_le' ih (Nat.sub_le _ 1) (by omega)

/-- Euler's totient of `primorialUpTo j` equals `totientUpTo j`. -/
theorem totient_primorialUpTo (j : ℕ) :
    Nat.totient (primorialUpTo j) = totientUpTo j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [primorialUpTo_succ, Nat.totient_mul (coprime_primorialUpTo_nth_prime_succ j),
      ih, Nat.totient_prime (Nat.prime_nth_prime (j + 1)), totientUpTo_succ]

/-- Set of integers `m > 1` not divisible by any of the first `j + 1` primes. -/
@[expose] def siftedSet (j : ℕ) : Set ℕ :=
  {m : ℕ | 1 < m ∧ ∀ i ≤ j, ¬ (Nat.nth Nat.Prime i ∣ m)}

/-- Unfolding lemma for `siftedSet`. -/
theorem siftedSet_def (j : ℕ) :
    siftedSet j = {m : ℕ | 1 < m ∧ ∀ i ≤ j, ¬ (Nat.nth Nat.Prime i ∣ m)} :=
  rfl

/-- Membership characterization for `siftedSet`. -/
theorem mem_siftedSet_iff (j m : ℕ) :
    m ∈ siftedSet j ↔ 1 < m ∧ ∀ i ≤ j, ¬ (Nat.nth Nat.Prime i ∣ m) :=
  Iff.rfl

/-- `siftedSet j` consists of integers `m > 1` coprime to `primorialUpTo j`. -/
theorem siftedSet_eq_coprime (j : ℕ) :
    siftedSet j = {m : ℕ | 1 < m ∧ Nat.Coprime m (primorialUpTo j)} := by
  ext m
  simp only [Set.mem_ofPred_eq, mem_siftedSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun hndvd ↦ ?_, fun hcop i hi hdvd ↦ ?_⟩
  · refine Nat.coprime_of_dvd fun p hp hpm hpdvd ↦ ?_
    have hle : p ≤ Nat.nth Nat.Prime j := (prime_dvd_primorialUpTo_iff j hp).mp hpdvd
    have hi : Nat.count Nat.Prime p ≤ j := by
      rw [← Nat.nth_le_nth Nat.infinite_setOfPred_prime, Nat.nth_count hp]
      exact hle
    exact hndvd (Nat.count Nat.Prime p) hi (by rwa [Nat.nth_count hp])
  · have h1 : Nat.nth Nat.Prime i ∣ primorialUpTo j :=
      (nth_prime_dvd_primorialUpTo_iff i j).mpr hi
    have h2 : Nat.nth Nat.Prime i ∣ Nat.gcd m (primorialUpTo j) := Nat.dvd_gcd hdvd h1
    rw [hcop] at h2
    exact (Nat.prime_nth_prime i).ne_one (Nat.dvd_one.mp h2)

/-- Inductive step for `siftedSet`: sifting by `P_{j+1}` removes multiples of `P_{j+1}`. -/
theorem siftedSet_succ (j : ℕ) :
    siftedSet (j + 1) = {m : ℕ | m ∈ siftedSet j ∧ ¬ (Nat.nth Nat.Prime (j + 1) ∣ m)} := by
  ext m
  simp only [Set.mem_ofPred_eq, mem_siftedSet_iff]
  constructor
  · rintro ⟨hm, h⟩
    exact ⟨⟨hm, fun i hi ↦ h i (Nat.le_succ_of_le hi)⟩, h (j + 1) le_rfl⟩
  · rintro ⟨⟨hm, h⟩, hsucc⟩
    refine ⟨hm, fun i hi ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hi with hlt | heq
    · exact h i (Nat.lt_succ_iff.mp hlt)
    · simpa [heq] using hsucc

/-- General open-interval prime theorem: inside `]P_j, P_{j+1}^2[`, the sifted set
`siftedSet j` coincides exactly with the prime numbers. -/
theorem siftedSet_inter_Ioo_eq_primes (j : ℕ) :
    {m : ℕ | m ∈ Set.Ioo (Nat.nth Nat.Prime j) (Nat.nth Nat.Prime (j + 1) ^ 2) ∧
        m ∈ siftedSet j} =
      {p : ℕ | p ∈ Set.Ioo (Nat.nth Nat.Prime j) (Nat.nth Nat.Prime (j + 1) ^ 2) ∧
        p.Prime} := by
  ext m
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun hm_int ↦ ⟨fun hm_sift ↦ ?_, fun hp_prime ↦ ?_⟩
  · have hm1 : 1 < m := ((mem_siftedSet_iff j m).mp hm_sift).1
    by_contra hnp
    set q := m.minFac
    have hq_prime : q.Prime := Nat.minFac_prime hm1.ne'
    obtain ⟨k, hk⟩ := Nat.minFac_dvd m
    have hk2 : 2 ≤ k := by
      by_contra hk_lt
      have hk_cases : k = 0 ∨ k = 1 := by omega
      rcases hk_cases with rfl | rfl
      · simp only [mul_zero] at hk
        omega
      · rw [mul_one] at hk
        exact hnp (hk ▸ hq_prime)
    have hqk : q ≤ k := Nat.minFac_le_of_dvd hk2 ⟨q, by rw [hk, mul_comm]⟩
    have hsq : q * q ≤ m := by
      rw [hk]
      exact Nat.mul_le_mul_left q hqk
    have hq_lt : q < Nat.nth Nat.Prime (j + 1) := by
      by_contra hle
      have hle' : Nat.nth Nat.Prime (j + 1) ≤ q := not_lt.mp hle
      have hpow : Nat.nth Nat.Prime (j + 1) ^ 2 ≤ q * q := by
        rw [sq]
        exact Nat.mul_le_mul hle' hle'
      exact not_lt_of_ge (hpow.trans hsq) hm_int.2
    have hi : Nat.count Nat.Prime q ≤ j := by
      have hlt : Nat.count Nat.Prime q < j + 1 := by
        rw [← Nat.nth_lt_nth Nat.infinite_setOfPred_prime, Nat.nth_count hq_prime]
        exact hq_lt
      omega
    exact ((mem_siftedSet_iff j m).mp hm_sift).2 (Nat.count Nat.Prime q) hi
      (by rw [Nat.nth_count hq_prime]; exact Nat.minFac_dvd m)
  · refine (mem_siftedSet_iff j m).mpr ⟨hp_prime.one_lt, fun i hi hdvd ↦ ?_⟩
    have hPi_lt : Nat.nth Nat.Prime i < m :=
      ((Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr hi).trans_lt hm_int.1
    have hPi_prime : (Nat.nth Nat.Prime i).Prime := Nat.prime_nth_prime i
    have heq : Nat.nth Nat.Prime i = m := (hp_prime.dvd_iff_eq hPi_prime.ne_one).mp hdvd |>.symm
    omega

end SiftedInterval

section Generalization

/-- General inductive iterated-SEF prime formula `A(P_j)^M`.
At `j = 0`, `generalPrimeFormula 0 n = sef 1 (-1) (n + 1)` (= `2 * n + 1`).
At `j + 1`, it composes `generalPrimeFormula j` with `elimList` over the multiples of
`P_{j+1}` occurring within one period `P_{j+1} * totientUpTo j`. -/
@[expose] noncomputable def generalPrimeFormula : ℕ → ℤ → ℤ
  | 0 => fun n ↦ sef 1 (-1) (n + 1)
  | j + 1 => fun n ↦
    generalPrimeFormula j
      (elimList (Nat.nth Nat.Prime (j + 1) * totientUpTo j : ℕ)
        (((List.range (Nat.nth Nat.Prime (j + 1) * totientUpTo j)).map
          (fun i : ℕ ↦ (i : ℤ) + 1)).filter
            (fun m ↦ (Nat.nth Nat.Prime (j + 1) : ℤ) ∣ generalPrimeFormula j m))
        n)

/-- Filtered list of residue indices `m ∈ {1, ..., P_{j+1} * totientUpTo j}` whose image under
`generalPrimeFormula j` is divisible by `P_{j+1}`. -/
@[expose] noncomputable def generalPrimeFormulaResidues (j : ℕ) : List ℤ :=
  ((List.range (Nat.nth Nat.Prime (j + 1) * totientUpTo j)).map
    (fun i : ℕ ↦ (i : ℤ) + 1)).filter
      (fun m ↦ (Nat.nth Nat.Prime (j + 1) : ℤ) ∣ generalPrimeFormula j m)

/-- Inductive inverse `A^{-1}(P_j)^M` of `generalPrimeFormula j`. -/
@[expose] noncomputable def generalPrimeFormulaInv : ℕ → ℤ → ℤ
  | 0 => fun p ↦ isef 1 (-1) p - 1
  | j + 1 => fun p ↦
    elimListInv (Nat.nth Nat.Prime (j + 1) * totientUpTo j : ℕ)
      (generalPrimeFormulaResidues j) (generalPrimeFormulaInv j p)

/-- Number `M` of eliminated residue sequences in `A(P_j)^M` at stage `j`. -/
@[expose] noncomputable def stageCount : ℕ → ℕ
  | 0 => 1
  | j + 1 => stageCount j + totientUpTo j

/-- Base-case evaluation of `generalPrimeFormula` at `j = 0`. -/
@[simp]
theorem generalPrimeFormula_zero (n : ℤ) :
    generalPrimeFormula 0 n = sef 1 (-1) (n + 1) :=
  rfl

/-- Recursive unfolding of `generalPrimeFormula` at `j + 1`. -/
theorem generalPrimeFormula_succ (j : ℕ) (n : ℤ) :
    generalPrimeFormula (j + 1) n =
      generalPrimeFormula j
        (elimList (Nat.nth Nat.Prime (j + 1) * totientUpTo j : ℕ)
          (generalPrimeFormulaResidues j) n) :=
  rfl

/-- Unfolding lemma for `generalPrimeFormulaResidues`. -/
theorem generalPrimeFormulaResidues_def (j : ℕ) :
    generalPrimeFormulaResidues j =
      ((List.range (Nat.nth Nat.Prime (j + 1) * totientUpTo j)).map
        (fun i : ℕ ↦ (i : ℤ) + 1)).filter
          (fun m ↦ (Nat.nth Nat.Prime (j + 1) : ℤ) ∣ generalPrimeFormula j m) :=
  rfl

/-- Base-case evaluation of `generalPrimeFormulaInv` at `j = 0`. -/
@[simp]
theorem generalPrimeFormulaInv_zero (p : ℤ) :
    generalPrimeFormulaInv 0 p = isef 1 (-1) p - 1 :=
  rfl

/-- Recursive unfolding of `generalPrimeFormulaInv` at `j + 1`. -/
theorem generalPrimeFormulaInv_succ (j : ℕ) (p : ℤ) :
    generalPrimeFormulaInv (j + 1) p =
      elimListInv (Nat.nth Nat.Prime (j + 1) * totientUpTo j : ℕ)
        (generalPrimeFormulaResidues j) (generalPrimeFormulaInv j p) :=
  rfl

/-- Base value `stageCount 0 = 1`. -/
@[simp]
theorem stageCount_zero : stageCount 0 = 1 :=
  rfl

/-- Recursive step `stageCount (j + 1) = stageCount j + totientUpTo j`. -/
theorem stageCount_succ (j : ℕ) :
    stageCount (j + 1) = stageCount j + totientUpTo j :=
  rfl

/-- Every `stageCount j` is strictly positive. -/
theorem stageCount_pos (j : ℕ) : 0 < stageCount j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [stageCount_succ]
    exact Nat.add_pos_left ih _

/-- Closed-form evaluation at stage `j = 0`: `generalPrimeFormula 0 n = 2 * n + 1`. -/
theorem generalPrimeFormula_zero_eq (n : ℤ) :
    generalPrimeFormula 0 n = 2 * n + 1 := by
  rw [generalPrimeFormula_zero, sef_eq_ediv (by norm_num : (0 : ℤ) < 1)]
  norm_num
  ring

/-- `generalPrimeFormulaResidues j` is strictly increasing. -/
theorem generalPrimeFormulaResidues_pairwise (j : ℕ) :
    (generalPrimeFormulaResidues j).Pairwise (· < ·) := by
  rw [generalPrimeFormulaResidues_def]
  refine List.Pairwise.filter _ ?_
  refine List.pairwise_lt_range.map _ fun a b hab ↦ ?_
  omega

/-- Every entry `x` of `generalPrimeFormulaResidues j` satisfies
`1 ≤ x ≤ Nat.nth Nat.Prime (j + 1) * totientUpTo j`. -/
theorem generalPrimeFormulaResidues_mem_bounds (j : ℕ) :
    ∀ x ∈ generalPrimeFormulaResidues j,
      1 ≤ x ∧ x ≤ (Nat.nth Nat.Prime (j + 1) * totientUpTo j : ℕ) := by
  intro x hx
  rw [generalPrimeFormulaResidues_def, List.mem_filter] at hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx.1
  rw [List.mem_range] at hi
  omega

private lemma add_mul_period_of_step {f : ℤ → ℤ} {T Q : ℕ}
    (hstep : ∀ x : ℤ, f (x + T) = f x + Q) (k : ℕ) (x : ℤ) :
    f (x + (k : ℤ) * T) = f x + (k : ℤ) * Q := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    calc
      f (x + ((k : ℤ) + 1) * T) = f ((x + (k : ℤ) * T) + T) := by ring_nf
      _ = f (x + (k : ℤ) * T) + Q := hstep _
      _ = f x + (k : ℤ) * Q + Q := by rw [ih]
      _ = f x + ((k : ℤ) + 1) * Q := by ring

private lemma residues_length_of_period (j : ℕ)
    (hper : ∀ n : ℤ, generalPrimeFormula j (n + totientUpTo j) =
      generalPrimeFormula j n + primorialUpTo j) :
    (generalPrimeFormulaResidues j).length = totientUpTo j := by
  set P := Nat.nth Nat.Prime (j + 1)
  set T := totientUpTo j
  set Q := primorialUpTo j
  have hP_pos : 0 < P := (Nat.prime_nth_prime (j + 1)).pos
  have hT_pos : 0 < T := totientUpTo_pos j
  have : NeZero P := ⟨hP_pos.ne'⟩
  have hcop : Nat.Coprime Q P := coprime_primorialUpTo_nth_prime_succ j
  let u : (ZMod P)ˣ := ZMod.unitOfCoprime Q hcop
  let kOf : ℕ → ℕ := fun a ↦
    ((-(generalPrimeFormula j ((a : ℤ) + 1) : ZMod P)) * ((u⁻¹ : (ZMod P)ˣ) : ZMod P)).val
  have hkOf_lt : ∀ a : ℕ, kOf a < P := fun a ↦ ZMod.val_lt _
  have hkOf_dvd : ∀ a : ℕ,
      (P : ℤ) ∣ generalPrimeFormula j (((a + T * kOf a : ℕ) : ℤ) + 1) := by
    intro a
    have heq : (((a + T * kOf a : ℕ) : ℤ) + 1) = ((a : ℤ) + 1) + (kOf a : ℤ) * T := by
      push_cast
      ring
    rw [heq, add_mul_period_of_step hper (kOf a) ((a : ℤ) + 1),
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hval : (kOf a : ZMod P) =
        (-(generalPrimeFormula j ((a : ℤ) + 1) : ZMod P)) * ((u⁻¹ : (ZMod P)ˣ) : ZMod P) := by
      simp [kOf]
    push_cast
    rw [hval]
    have hu : (Q : ZMod P) = (u : ZMod P) := rfl
    rw [hu, mul_assoc, Units.inv_mul, mul_one, add_neg_cancel]
  have hfilter_len : (generalPrimeFormulaResidues j).length =
      ((Finset.range (P * T)).filter
        (fun i : ℕ ↦ (P : ℤ) ∣ generalPrimeFormula j ((i : ℤ) + 1))).card := by
    rw [generalPrimeFormulaResidues_def]
    have hmap : ((List.range (P * T)).map (fun i : ℕ ↦ (i : ℤ) + 1)).filter
          (fun m ↦ decide ((P : ℤ) ∣ generalPrimeFormula j m)) =
        ((List.range (P * T)).filter
          (fun i : ℕ ↦ decide ((P : ℤ) ∣ generalPrimeFormula j ((i : ℤ) + 1)))).map
            (fun i : ℕ ↦ (i : ℤ) + 1) := by
      rw [List.filter_map (f := fun i : ℕ ↦ (i : ℤ) + 1)]
      rfl
    rw [hmap, List.length_map]
    have hnodup : ((List.range (P * T)).filter
        (fun i : ℕ ↦ decide ((P : ℤ) ∣ generalPrimeFormula j ((i : ℤ) + 1)))).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext i
    simp
  rw [hfilter_len]
  conv_rhs => rw [← Finset.card_range T]
  symm
  refine Finset.card_bij (fun a _ ↦ a + T * kOf a) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_range] at ha
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hkOf_dvd a⟩
    have hk : kOf a + 1 ≤ P := hkOf_lt a
    calc
      a + T * kOf a < T + T * kOf a := Nat.add_lt_add_right ha _
      _ = T * (kOf a + 1) := by ring
      _ ≤ T * P := Nat.mul_le_mul_left T hk
      _ = P * T := mul_comm T P
  · intro a₁ ha₁ a₂ ha₂ heq
    rw [Finset.mem_range] at ha₁ ha₂
    have hmod := congrArg (· % T) heq
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt ha₂] at hmod
    exact hmod
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    rcases hi with ⟨hi_lt, hi_dvd⟩
    refine ⟨i % T, Finset.mem_range.mpr (Nat.mod_lt i hT_pos), ?_⟩
    set a := i % T
    set k := i / T
    have hik : a + T * k = i := Nat.mod_add_div i T
    have hk_lt : k < P := by
      have hTk : T * k ≤ i := Nat.mul_div_le i T
      have hlt : T * k < T * P := lt_of_le_of_lt hTk (by simpa [mul_comm] using hi_lt)
      exact (Nat.mul_lt_mul_left hT_pos).mp hlt
    have hdvd_k : (P : ℤ) ∣ generalPrimeFormula j ((a : ℤ) + 1) + (k : ℤ) * Q := by
      have heq : ((i : ℤ) + 1) = ((a : ℤ) + 1) + (k : ℤ) * T := by
        have hik' : i = a + k * T := by linarith [hik]
        have hikZ : (i : ℤ) = (a : ℤ) + (k : ℤ) * T := by exact_mod_cast hik'
        linarith
      rw [heq, add_mul_period_of_step hper k ((a : ℤ) + 1)] at hi_dvd
      exact hi_dvd
    have hdvd_kOf : (P : ℤ) ∣ generalPrimeFormula j ((a : ℤ) + 1) + (kOf a : ℤ) * Q := by
      have h1 := hkOf_dvd a
      have heq : (((a + T * kOf a : ℕ) : ℤ) + 1) = ((a : ℤ) + 1) + (kOf a : ℤ) * T := by
        push_cast
        ring
      rw [heq, add_mul_period_of_step hper (kOf a) ((a : ℤ) + 1)] at h1
      exact h1
    have hz1 : ((generalPrimeFormula j ((a : ℤ) + 1) + (k : ℤ) * Q : ℤ) : ZMod P) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mpr hdvd_k
    have hz2 : ((generalPrimeFormula j ((a : ℤ) + 1) + (kOf a : ℤ) * Q : ℤ) : ZMod P) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mpr hdvd_kOf
    have hzsub : (((k : ZMod P) - (kOf a : ZMod P)) * (u : ZMod P)) = 0 := by
      have hdiff : ((generalPrimeFormula j ((a : ℤ) + 1) + (k : ℤ) * Q : ℤ) : ZMod P) -
          ((generalPrimeFormula j ((a : ℤ) + 1) + (kOf a : ℤ) * Q : ℤ) : ZMod P) = 0 := by
        rw [hz1, hz2, sub_zero]
      have hu : (Q : ZMod P) = (u : ZMod P) := rfl
      push_cast at hdiff
      rw [hu] at hdiff
      rw [← hdiff]
      ring
    have hkz : (k : ZMod P) = (kOf a : ZMod P) := by
      have hmul := congrArg (· * ((u⁻¹ : (ZMod P)ˣ) : ZMod P)) hzsub
      simp only [mul_assoc, Units.mul_inv, mul_one, zero_mul] at hmul
      exact sub_eq_zero.mp hmul
    have hk_eq : k = kOf a := by
      have h1 := ZMod.val_natCast_of_lt hk_lt
      have h2 := ZMod.val_natCast_of_lt (hkOf_lt a)
      rw [hkz] at h1
      omega
    rw [← hk_eq, hik]

private lemma elimList_length_lt_mul (j : ℕ)
    (hlen : (generalPrimeFormulaResidues j).length = totientUpTo j) :
    ((generalPrimeFormulaResidues j).length : ℤ) <
      ((Nat.nth Nat.Prime (j + 1) * totientUpTo j : ℕ) : ℤ) := by
  rw [hlen]
  have hP : 1 < Nat.nth Nat.Prime (j + 1) := (Nat.prime_nth_prime (j + 1)).one_lt
  have hT : 0 < totientUpTo j := totientUpTo_pos j
  exact_mod_cast (lt_mul_left hT hP)

private lemma residues_filter_iff (j : ℕ)
    (hper : ∀ n : ℤ, generalPrimeFormula j (n + totientUpTo j) =
      generalPrimeFormula j n + primorialUpTo j)
    {q : ℤ} (hq : 1 ≤ q) :
    (∀ x ∈ generalPrimeFormulaResidues j,
        ¬ (((Nat.nth Nat.Prime (j + 1) * totientUpTo j : ℕ) : ℤ) ∣ q - x)) ↔
      ¬ ((Nat.nth Nat.Prime (j + 1) : ℤ) ∣ generalPrimeFormula j q) := by
  set P := Nat.nth Nat.Prime (j + 1)
  set T := totientUpTo j
  set Q := primorialUpTo j
  set M : ℕ := P * T
  have hM_pos : (0 : ℤ) < (M : ℤ) := by
    exact_mod_cast Nat.mul_pos (Nat.prime_nth_prime (j + 1)).pos (totientUpTo_pos j)
  set r : ℤ := (q - 1) % (M : ℤ) + 1
  set kZ : ℤ := (q - 1) / (M : ℤ)
  have hkZ_nonneg : 0 ≤ kZ := Int.ediv_nonneg (by omega) hM_pos.le
  set k : ℕ := kZ.toNat
  have hk_eq : (k : ℤ) = kZ := Int.toNat_of_nonneg hkZ_nonneg
  have hr_bounds : 1 ≤ r ∧ r ≤ (M : ℤ) := by
    have hmod_lo : 0 ≤ (q - 1) % (M : ℤ) := Int.emod_nonneg _ hM_pos.ne'
    have hmod_hi : (q - 1) % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos _ hM_pos
    omega
  have hq_eq : q = r + (k : ℤ) * (M : ℤ) := by
    have hdiv := Int.emod_add_mul_ediv (q - 1) (M : ℤ)
    have hr1 : r - 1 = (q - 1) % (M : ℤ) := by ring
    have hmul : (M : ℤ) * kZ = (k : ℤ) * (M : ℤ) := by rw [hk_eq, mul_comm]
    linarith
  have hr_mem_map : r ∈ (List.range M).map (fun i : ℕ ↦ (i : ℤ) + 1) := by
    rw [List.mem_map]
    refine ⟨(r - 1).toNat, List.mem_range.mpr ?_, ?_⟩
    · have h0 : 0 ≤ r - 1 := by omega
      have hlt : r - 1 < (M : ℤ) := by omega
      exact_mod_cast (Int.toNat_of_nonneg h0 ▸ hlt)
    · have h0 : 0 ≤ r - 1 := by omega
      rw [Int.toNat_of_nonneg h0]
      ring
  have hdvd_per :
      ((P : ℤ) ∣ generalPrimeFormula j q) ↔ ((P : ℤ) ∣ generalPrimeFormula j r) := by
    have hkM : (k : ℤ) * (M : ℤ) = ((k * P : ℕ) : ℤ) * (T : ℤ) := by
      have hMP : (M : ℤ) = (P : ℤ) * (T : ℤ) := by exact_mod_cast rfl
      rw [hMP]
      push_cast
      ring
    have hq_step : q = r + ((k * P : ℕ) : ℤ) * (T : ℤ) := by
      rw [hq_eq, hkM]
    rw [hq_step, add_mul_period_of_step hper (k * P) r]
    have hmulP : ((k * P : ℕ) : ℤ) * (Q : ℤ) = (P : ℤ) * ((k : ℤ) * (Q : ℤ)) := by
      push_cast
      ring
    rw [hmulP]
    exact dvd_add_left (dvd_mul_right (P : ℤ) ((k : ℤ) * (Q : ℤ)))
  rw [hdvd_per]
  constructor
  · intro hforall hdvd
    have hr_mem : r ∈ generalPrimeFormulaResidues j := by
      rw [generalPrimeFormulaResidues_def, List.mem_filter]
      exact ⟨hr_mem_map, by simpa using hdvd⟩
    exact hforall r hr_mem ⟨k, by linarith⟩
  · intro hndvd x hx hdvd_qx
    have hx_bounds : 1 ≤ x ∧ x ≤ (M : ℤ) := generalPrimeFormulaResidues_mem_bounds j x hx
    have hdvd_rx : (M : ℤ) ∣ r - x := by
      obtain ⟨t, ht⟩ := hdvd_qx
      refine ⟨t - k, ?_⟩
      linarith
    obtain ⟨t, ht⟩ := hdvd_rx
    have ht0 : t = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with ht_neg | ht_pos
      · have hle : (M : ℤ) * t ≤ -(M : ℤ) := by nlinarith
        omega
      · have hge : (M : ℤ) ≤ (M : ℤ) * t := by nlinarith
        omega
    have hrx : r = x := by
      rw [ht0, mul_zero] at ht
      omega
    rw [← hrx, generalPrimeFormulaResidues_def, List.mem_filter] at hx
    exact hndvd (by simpa using hx.2)

private lemma sef_one_neg_one_pos_image :
    (fun n : ℤ ↦ sef 1 (-1) (n + 1)) '' {n : ℤ | 1 ≤ n} =
      {p : ℤ | ∃ m ∈ siftedSet 0, p = m} := by
  have hy : (0 : ℤ) < 1 := by norm_num
  have hx1 : (1 : ℤ) ≤ 2 := by norm_num
  have hx1' : (2 : ℤ) ≤ 1 + 1 := by norm_num
  have h1 : sef 1 (-1) 1 = 1 := by
    rw [sef_eq_ediv hy]
    norm_num
  have himg := sef_pos_image_eq hy hx1 hx1'
  have hsub : (1 : ℤ) - 2 = -1 := by norm_num
  rw [hsub] at himg
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn, rfl⟩
    have hlt : 1 < sef 1 (-1) (n + 1) := by
      have hlt' : sef 1 (-1) 1 < sef 1 (-1) (n + 1) :=
        sef_strictMono hy (-1) (show (1 : ℤ) < n + 1 by omega)
      rwa [h1] at hlt'
    have hmem : sef 1 (-1) (n + 1) ∈ sef 1 (-1) '' {k : ℤ | 1 ≤ k} :=
      ⟨n + 1, show (1 : ℤ) ≤ n + 1 by omega, rfl⟩
    rw [himg] at hmem
    have hp_ndvd2 : ¬ ((2 : ℤ) ∣ sef 1 (-1) (n + 1)) := by
      intro ⟨k, hk⟩
      apply hmem.2
      refine ⟨k - 1, ?_⟩
      linarith
    have hnonneg : 0 ≤ sef 1 (-1) (n + 1) := by omega
    have htoNat : ((sef 1 (-1) (n + 1)).toNat : ℤ) = sef 1 (-1) (n + 1) :=
      Int.toNat_of_nonneg hnonneg
    have hlt_z : (1 : ℤ) < ((sef 1 (-1) (n + 1)).toNat : ℤ) := by
      rw [htoNat]
      exact hlt
    refine ⟨(sef 1 (-1) (n + 1)).toNat, (mem_siftedSet_iff 0 _).mpr ⟨?_, ?_⟩, htoNat.symm⟩
    · exact_mod_cast hlt_z
    · intro i hi hdvd
      have hi0 : i = 0 := Nat.le_zero.mp hi
      subst hi0
      rw [Nat.nth_prime_zero_eq_two] at hdvd
      have hcast : (2 : ℤ) ∣ ((sef 1 (-1) (n + 1)).toNat : ℤ) := by exact_mod_cast hdvd
      rw [htoNat] at hcast
      exact hp_ndvd2 hcast
  · rintro ⟨m, hm, rfl⟩
    have hm_sift := (mem_siftedSet_iff 0 m).mp hm
    have hm_gt : (1 : ℤ) < (m : ℤ) := by exact_mod_cast hm_sift.1
    have hm_ndvd2 : ¬ ((2 : ℤ) ∣ (m : ℤ) - 2) := by
      intro ⟨k, hk⟩
      have hdvd2 : (2 : ℤ) ∣ (m : ℤ) := ⟨k + 1, by linarith⟩
      have hdvd2N : 2 ∣ m := by exact_mod_cast hdvd2
      exact hm_sift.2 0 le_rfl (by simpa [Nat.nth_prime_zero_eq_two] using hdvd2N)
    have hmem : (m : ℤ) ∈ {p : ℤ | 1 ≤ p ∧ ¬ ((1 + 1 : ℤ) ∣ p - 2)} :=
      ⟨by omega, by simpa using hm_ndvd2⟩
    rw [← himg] at hmem
    obtain ⟨k, hk1, hkp⟩ := hmem
    change 1 ≤ k at hk1
    have hk_ne : k ≠ 1 := by
      intro hk_eq
      rw [hk_eq, h1] at hkp
      omega
    refine ⟨k - 1, show (1 : ℤ) ≤ k - 1 by omega, ?_⟩
    simpa [sub_add_cancel] using hkp

private lemma generalPrimeFormula_props (j : ℕ) :
    StrictMono (generalPrimeFormula j) ∧
      (∀ n : ℤ, generalPrimeFormula j (n + totientUpTo j) =
        generalPrimeFormula j n + primorialUpTo j) ∧
      (generalPrimeFormula j '' {n : ℤ | 1 ≤ n} =
        {p : ℤ | ∃ m ∈ siftedSet j, p = m}) := by
  induction j with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · have hfn : generalPrimeFormula 0 = fun n ↦ sef 1 (-1) (n + 1) := by
        ext n
        exact generalPrimeFormula_zero n
      rw [hfn]
      exact (sef_strictMono (by norm_num : (0 : ℤ) < 1) (-1)).comp (strictMono_id.add_const 1)
    · intro n
      rw [generalPrimeFormula_zero, generalPrimeFormula_zero, totientUpTo_zero,
        primorialUpTo_zero]
      have hper := sef_add_period (by norm_num : (0 : ℤ) < 1) (-1) (n + 1)
      simpa [add_assoc] using hper
    · have hfn : generalPrimeFormula 0 = fun n ↦ sef 1 (-1) (n + 1) := by
        ext n
        exact generalPrimeFormula_zero n
      rw [hfn]
      exact sef_one_neg_one_pos_image
  | succ j ih =>
    obtain ⟨ih_mono, ih_per, ih_img⟩ := ih
    set P := Nat.nth Nat.Prime (j + 1)
    set T := totientUpTo j
    set Q := primorialUpTo j
    set M := P * T
    have hlen : (generalPrimeFormulaResidues j).length = T :=
      residues_length_of_period j ih_per
    have hM : ((generalPrimeFormulaResidues j).length : ℤ) < (M : ℤ) :=
      elimList_length_lt_mul j hlen
    have hpair := generalPrimeFormulaResidues_pairwise j
    have hbounds := generalPrimeFormulaResidues_mem_bounds j
    have hcomp : generalPrimeFormula (j + 1) =
        generalPrimeFormula j ∘ elimList (M : ℤ) (generalPrimeFormulaResidues j) := by
      ext n
      exact generalPrimeFormula_succ j n
    refine ⟨?_, ?_, ?_⟩
    · rw [hcomp]
      exact ih_mono.comp (elimList_strictMono hM)
    · intro n
      rw [generalPrimeFormula_succ, generalPrimeFormula_succ]
      have hP_pos : 1 ≤ P := (Nat.prime_nth_prime (j + 1)).one_lt.le
      have hper_diff : (totientUpTo (j + 1) : ℤ) =
          (M : ℤ) - ((generalPrimeFormulaResidues j).length : ℤ) := by
        rw [hlen, totientUpTo_succ]
        have hPsub : ((P - 1 : ℕ) : ℤ) = (P : ℤ) - 1 := Nat.cast_sub hP_pos
        push_cast [M]
        rw [hPsub]
        ring
      rw [hper_diff, elimList_add_period hM n]
      have hM_mul : (M : ℤ) = (P : ℤ) * (T : ℤ) := by exact_mod_cast rfl
      rw [hM_mul, add_mul_period_of_step ih_per P]
      have hQ_succ : (primorialUpTo (j + 1) : ℤ) = (P : ℤ) * (Q : ℤ) := by
        rw [primorialUpTo_succ]
        push_cast [Q]
        ring
      rw [hQ_succ]
    · rw [hcomp, Set.image_comp, elimList_pos_image_eq hpair hbounds hM]
      have hset : {q : ℤ | 1 ≤ q ∧
            ∀ x ∈ generalPrimeFormulaResidues j, ¬ ((M : ℤ) ∣ q - x)} =
          {q : ℤ | 1 ≤ q ∧ ¬ ((P : ℤ) ∣ generalPrimeFormula j q)} := by
        ext q
        simp only [Set.mem_ofPred_eq]
        exact and_congr_right fun hq ↦ residues_filter_iff j ih_per hq
      rw [hset]
      ext p
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨q, ⟨hq1, hq_ndvd⟩, rfl⟩
        have him : generalPrimeFormula j q ∈ generalPrimeFormula j '' {n : ℤ | 1 ≤ n} :=
          ⟨q, hq1, rfl⟩
        rw [ih_img] at him
        obtain ⟨m, hm, hm_eq⟩ := him
        refine ⟨m, ?_, hm_eq⟩
        rw [siftedSet_succ]
        refine ⟨hm, fun hdvd ↦ hq_ndvd ?_⟩
        rw [hm_eq]
        exact_mod_cast hdvd
      · rintro ⟨m, hm, rfl⟩
        rw [siftedSet_succ] at hm
        have him : (m : ℤ) ∈ {p : ℤ | ∃ m' ∈ siftedSet j, p = m'} := ⟨m, hm.1, rfl⟩
        rw [← ih_img] at him
        obtain ⟨q, hq1, hqm⟩ := him
        refine ⟨q, ⟨hq1, fun hdvd ↦ hm.2 ?_⟩, hqm⟩
        rw [hqm] at hdvd
        exact_mod_cast hdvd

/-- `generalPrimeFormula j` is strictly monotone on `ℤ` for all `j : ℕ`. -/
theorem generalPrimeFormula_strictMono (j : ℕ) :
    StrictMono (generalPrimeFormula j) :=
  (generalPrimeFormula_props j).1

/-- Quasi-periodicity of `generalPrimeFormula j`: shifting the input by `totientUpTo j` adds
`primorialUpTo j` to the output. -/
theorem generalPrimeFormula_add_period (j : ℕ) (n : ℤ) :
    generalPrimeFormula j (n + totientUpTo j) =
      generalPrimeFormula j n + primorialUpTo j :=
  (generalPrimeFormula_props j).2.1 n

/-- Exact image of `{n : ℤ | 1 ≤ n}` under `generalPrimeFormula j`: it equals `siftedSet j`
embedded in `ℤ`. -/
theorem generalPrimeFormula_pos_image_eq (j : ℕ) :
    generalPrimeFormula j '' {n : ℤ | 1 ≤ n} =
      {p : ℤ | ∃ m ∈ siftedSet j, p = m} :=
  (generalPrimeFormula_props j).2.2

/-- Exact residue-list length: `generalPrimeFormulaResidues j` has length `totientUpTo j`. -/
theorem generalPrimeFormulaResidues_length (j : ℕ) :
    (generalPrimeFormulaResidues j).length = totientUpTo j :=
  residues_length_of_period j (generalPrimeFormula_add_period j)

/-- For `1 ≤ n`, `1 ≤ generalPrimeFormula j n`. -/
theorem generalPrimeFormula_one_le (j : ℕ) {n : ℤ} (hn : 1 ≤ n) :
    1 ≤ generalPrimeFormula j n := by
  have him : generalPrimeFormula j n ∈ generalPrimeFormula j '' {k : ℤ | 1 ≤ k} :=
    ⟨n, hn, rfl⟩
  rw [generalPrimeFormula_pos_image_eq j] at him
  obtain ⟨m, hm, hm_eq⟩ := him
  have hm1 : 1 < m := ((mem_siftedSet_iff j m).mp hm).1
  omega

/-- Natural-number image of `{n : ℤ | 1 ≤ n}` under `generalPrimeFormula j` equals
`siftedSet j`. -/
theorem generalPrimeFormula_toNat_pos_image_eq (j : ℕ) :
    (fun n : ℤ ↦ (generalPrimeFormula j n).toNat) '' {n : ℤ | 1 ≤ n} = siftedSet j := by
  ext m
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn, rfl⟩
    have him : generalPrimeFormula j n ∈ generalPrimeFormula j '' {k : ℤ | 1 ≤ k} :=
      ⟨n, hn, rfl⟩
    rw [generalPrimeFormula_pos_image_eq j] at him
    obtain ⟨m', hm', hm'_eq⟩ := him
    simpa [hm'_eq] using hm'
  · intro hm
    have him : (m : ℤ) ∈ {p : ℤ | ∃ m' ∈ siftedSet j, p = m'} := ⟨m, hm, rfl⟩
    rw [← generalPrimeFormula_pos_image_eq j] at him
    obtain ⟨n, hn, hnm⟩ := him
    exact ⟨n, hn, by simp [hnm]⟩

/-- Evaluation at `n = 1` produces the next prime `Nat.nth Nat.Prime (j + 1)`. -/
theorem generalPrimeFormula_at_one (j : ℕ) :
    generalPrimeFormula j 1 = Nat.nth Nat.Prime (j + 1) := by
  have hP_sift : Nat.nth Nat.Prime (j + 1) ∈ siftedSet j := by
    refine (mem_siftedSet_iff j _).mpr ⟨(Nat.prime_nth_prime (j + 1)).one_lt, fun i hi hdvd ↦ ?_⟩
    have hlt : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (j + 1) :=
      (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (Nat.lt_succ_of_le hi)
    have hPi := Nat.prime_nth_prime i
    have hP1 := Nat.prime_nth_prime (j + 1)
    have heq := (hP1.dvd_iff_eq hPi.ne_one).mp hdvd
    omega
  have hP_img : (Nat.nth Nat.Prime (j + 1) : ℤ) ∈ generalPrimeFormula j '' {n : ℤ | 1 ≤ n} := by
    rw [generalPrimeFormula_pos_image_eq j]
    exact ⟨Nat.nth Nat.Prime (j + 1), hP_sift, rfl⟩
  obtain ⟨n, hn1, hne⟩ := hP_img
  have hle1 : generalPrimeFormula j 1 ≤ Nat.nth Nat.Prime (j + 1) := by
    rw [← hne]
    exact (generalPrimeFormula_strictMono j).monotone hn1
  have h1_img : generalPrimeFormula j 1 ∈ generalPrimeFormula j '' {n : ℤ | 1 ≤ n} :=
    ⟨1, show (1 : ℤ) ≤ 1 from le_rfl, rfl⟩
  rw [generalPrimeFormula_pos_image_eq j] at h1_img
  obtain ⟨m, hm_sift, hm_eq⟩ := h1_img
  have hm_sift' := (mem_siftedSet_iff j m).mp hm_sift
  set q := m.minFac
  have hq_prime : q.Prime := Nat.minFac_prime hm_sift'.1.ne'
  have hq_le_m : q ≤ m := Nat.minFac_le (by omega)
  have hj_le_count : j + 1 ≤ Nat.count Nat.Prime q := by
    by_contra hlt
    have hi : Nat.count Nat.Prime q ≤ j := by omega
    exact hm_sift'.2 (Nat.count Nat.Prime q) hi
      (by rw [Nat.nth_count hq_prime]; exact Nat.minFac_dvd m)
  have hP_le_q : Nat.nth Nat.Prime (j + 1) ≤ q := by
    rw [← Nat.nth_count hq_prime]
    exact (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr hj_le_count
  have hle2 : (Nat.nth Nat.Prime (j + 1) : ℤ) ≤ generalPrimeFormula j 1 := by
    rw [hm_eq]
    exact_mod_cast hP_le_q.trans hq_le_m
  exact le_antisymm hle1 hle2

/-- `generalPrimeFormulaInv j` is a left inverse to `generalPrimeFormula j` on all of `ℤ`. -/
@[simp]
theorem generalPrimeFormulaInv_generalPrimeFormula (j : ℕ) (n : ℤ) :
    generalPrimeFormulaInv j (generalPrimeFormula j n) = n := by
  induction j generalizing n with
  | zero =>
    rw [generalPrimeFormula_zero, generalPrimeFormulaInv_zero,
      isef_sef (by norm_num : (0 : ℤ) < 1)]
    ring
  | succ j ih =>
    rw [generalPrimeFormula_succ, generalPrimeFormulaInv_succ, ih]
    exact elimListInv_elimList
      (elimList_length_lt_mul j (generalPrimeFormulaResidues_length j)) n

/-- `generalPrimeFormulaInv j` is a right inverse to `generalPrimeFormula j` on `siftedSet j`. -/
theorem generalPrimeFormula_generalPrimeFormulaInv_of_mem (j : ℕ) {m : ℕ}
    (hm : m ∈ siftedSet j) :
    generalPrimeFormula j (generalPrimeFormulaInv j m) = m := by
  have him : (m : ℤ) ∈ generalPrimeFormula j '' {n : ℤ | 1 ≤ n} := by
    rw [generalPrimeFormula_pos_image_eq j]
    exact ⟨m, hm, rfl⟩
  obtain ⟨n, _, hnm⟩ := him
  rw [← hnm, generalPrimeFormulaInv_generalPrimeFormula]

/-- Main prime-interval formula theorem: for every `j : ℕ`, the positive-input
image of `generalPrimeFormula j` intersected with `]P_j, P_{j+1}^2[` equals precisely the set of
all primes in `]P_j, P_{j+1}^2[`. -/
theorem generalPrimeFormula_interval (j : ℕ) :
    {p : ℕ | p ∈ Set.Ioo (Nat.nth Nat.Prime j) (Nat.nth Nat.Prime (j + 1) ^ 2) ∧
        ∃ n : ℤ, 1 ≤ n ∧ generalPrimeFormula j n = p} =
      {p : ℕ | p ∈ Set.Ioo (Nat.nth Nat.Prime j) (Nat.nth Nat.Prime (j + 1) ^ 2) ∧
        p.Prime} := by
  have hmem : ∀ p : ℕ, (∃ n : ℤ, 1 ≤ n ∧ generalPrimeFormula j n = p) ↔ p ∈ siftedSet j := by
    intro p
    change (p : ℤ) ∈ generalPrimeFormula j '' {n : ℤ | 1 ≤ n} ↔ p ∈ siftedSet j
    rw [generalPrimeFormula_pos_image_eq j]
    simp
  simp_rw [hmem]
  exact siftedSet_inter_Ioo_eq_primes j

/-- Two-sided inverse relation between `generalPrimeFormulaInv j` and `generalPrimeFormula j` on
`{n : ℤ | 1 ≤ n}` and the embedded `siftedSet j`. -/
theorem generalPrimeFormula_pos_invOn (j : ℕ) :
    Set.InvOn (generalPrimeFormulaInv j) (generalPrimeFormula j)
      {n : ℤ | 1 ≤ n} {p : ℤ | ∃ m ∈ siftedSet j, p = m} :=
  ⟨fun n _ ↦ generalPrimeFormulaInv_generalPrimeFormula j n, by
    rintro p ⟨m, hm, rfl⟩
    exact generalPrimeFormula_generalPrimeFormulaInv_of_mem j hm⟩

/-- Forward bijection of `generalPrimeFormula j` from `{n : ℤ | 1 ≤ n}` onto the embedded
`siftedSet j`. -/
theorem generalPrimeFormula_pos_bijOn (j : ℕ) :
    Set.BijOn (generalPrimeFormula j)
      {n : ℤ | 1 ≤ n} {p : ℤ | ∃ m ∈ siftedSet j, p = m} := by
  rw [← generalPrimeFormula_pos_image_eq j]
  exact (generalPrimeFormula_strictMono j).injective.injOn.bijOn_image

/-- Inverse bijection `generalPrimeFormulaInv j` from the embedded `siftedSet j` onto
`{n : ℤ | 1 ≤ n}`. -/
theorem generalPrimeFormulaInv_pos_bijOn (j : ℕ) :
    Set.BijOn (generalPrimeFormulaInv j)
      {p : ℤ | ∃ m ∈ siftedSet j, p = m} {n : ℤ | 1 ≤ n} := by
  refine (generalPrimeFormula_pos_invOn j).symm.bijOn (fun p hp ↦ ?_)
    (generalPrimeFormula_pos_bijOn j).mapsTo
  have hp_img : p ∈ generalPrimeFormula j '' {n : ℤ | 1 ≤ n} := by
    rw [generalPrimeFormula_pos_image_eq j]
    exact hp
  obtain ⟨n, hn, rfl⟩ := hp_img
  rwa [generalPrimeFormulaInv_generalPrimeFormula]

end Generalization

end Papers.«arxiv_2012_03052»
