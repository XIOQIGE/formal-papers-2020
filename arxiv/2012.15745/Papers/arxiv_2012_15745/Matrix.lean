module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilshat Garipov, "About one matrix of
   composite numbers and her applications", arXiv:2012.15745 (v1),
   https://arxiv.org/abs/2012.15745v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.BigOperators
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Data.PNat.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.NumberTheory.AlmostPrime

import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Construction and Basic Properties of the $T$-Matrix

Formalization of Sections 1 and 2 of Ilshat Garipov's preprint *"About one matrix of composite
numbers and her applications"* (`arXiv:2012.15745v1`), proved under standard Lean axioms.

## Main declarations

- **Sequences and Hermite floor identities**:
  `shiftedPrime`, `shiftedPrime_def`, `shiftedPrime_one`, `shiftedPrime_eight`,
  `shiftedPrime_prime`, `five_le_shiftedPrime`, `shiftedPrime_strictMono`, `shiftedPrime_inj`,
  `exists_shiftedPrime_eq`, `sixCoprimeSeq`, `sixCoprimeSeq_def`, `sixCoprimeSeq_coe_int`,
  `sixCoprimeSeq_one`, `sixCoprimeSeq_strictMono`, `sixCoprimeSeq_inj`,
  `five_le_sixCoprimeSeq`, `not_two_dvd_sixCoprimeSeq`, `not_three_dvd_sixCoprimeSeq`,
  `hermite_floor_identity`, `hermite_floor_two`, `nat_sub_one_div_two_add_div_two`,
  `tMatrixEntry`, `tMatrixEntry_def`, `tMatrixEntry_one_one`,
  `tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq`, `tMatrixEntry_coe_int_eq`,
  `tMatrixEntry_strictMono_right`, `tMatrixEntry_strictMono_left`,
  `sixCoprimeSeq_odd`, `sixCoprimeSeq_even`, `mem_range_sixCoprimeSeq_iff`.
- **Matrices, submatrices, and element sets**:
  `tMatrix`, `tMatrixReal`, `tMatrixStar`, `finSuccPNat`, `tFiniteSubmatrix`,
  `tLeadingSubmatrix`, `tMatrixSet`, `IsDefining`, `definingSet`, `IsNotDefining`,
  `notDefiningSet`, `IsLeadingAt`, `leadingSet`, `leadingSet_eq_range`,
  `tMatrixEntry_mem_leadingSet_iff`, `rowDefiningSet`, `rowNotDefiningSet`,
  `definingSixAddOne`, `definingSixSubOne`, `notDefiningSixAddOne`, `notDefiningSixSubOne`,
  `IsSemiprime`, `isSemiprime_iff_exists_prime_mul_prime`.
- **Rank, infinite determinant, and structural properties**:
  `tMatrix_row_infinite`, `tMatrix_col_infinite`, `tLeadingSubmatrix_one_det`,
  `tMatrix_twoByTwo_det_eq_zero`, `tFiniteSubmatrix_rank_eq_one`,
  `tLeadingSubmatrix_rank_eq_one`, `HasInfiniteDet`,
  `hasInfiniteDet_zero_of_finite_pos_rank`, `infIdentity_rank_eq`,
  `infIdentity_not_hasInfiniteDet_zero`, `tMatrixReal_hasInfiniteDet_zero`,
  `first_row_notDefining_and_leading`, `tMatrixEntry_eight_nine_mem_leadingSet`,
  `exists_leading_off_diagonal`, `disjoint_definingSet_notDefiningSet`,
  `leadingSet_inter_notDefiningSet`, `shiftedPrime_sq_strictMono`,
  `isSemiprime_of_mem_definingSet`, `comment_25_semiprime_not_defining`.

## Source correspondence

- Section 1, Eq. (1)–(2): `tMatrixEntry`, `shiftedPrime`.
- Section 1, Eq. (4)–(6): `hermite_floor_identity`, `hermite_floor_two`,
  `nat_sub_one_div_two_add_div_two`.
- Section 1, Theorem 1.1 / Eq. (3): `tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq`,
  `tMatrixEntry_coe_int_eq`.
- Section 1, Definitions 1.1–1.4 / Eq. (7)–(8): `IsDefining`, `definingSet`, `IsNotDefining`,
  `notDefiningSet`, `IsLeadingAt`, `leadingSet`, `tMatrix`, `tMatrixSet`.
- Section 1, Lemma 1.1 / Eq. (9): `sixCoprimeSeq`, `sixCoprimeSeq_odd`, `sixCoprimeSeq_even`,
  `mem_range_sixCoprimeSeq_iff`.
- Section 2, Property 2.1: `tMatrix_row_infinite`, `tMatrix_col_infinite`.
- Section 2, Property 2.2: `tLeadingSubmatrix_one_det`, `tMatrix_twoByTwo_det_eq_zero`,
  `tFiniteSubmatrix_rank_eq_one`, `tLeadingSubmatrix_rank_eq_one`.
- Section 2, Theorem 2.1 and Property 2.3: `HasInfiniteDet`,
  `hasInfiniteDet_zero_of_finite_pos_rank`, `infIdentity_rank_eq`,
  `infIdentity_not_hasInfiniteDet_zero`, `tMatrixReal_hasInfiniteDet_zero`.
- Section 2, Property 2.4: `first_row_notDefining_and_leading`.
- Section 2, Property 2.5: `exists_leading_off_diagonal`, `tMatrixEntry_eight_nine_mem_leadingSet`.
- Section 2, Property 2.6: `disjoint_definingSet_notDefiningSet`.
- Section 2, Property 2.7: `leadingSet_inter_notDefiningSet`.
- Section 2, Property 2.8: `shiftedPrime_sq_strictMono`.
- Section 2, Definition 2.1, Property 2.9, and Comment: `IsSemiprime`,
  `isSemiprime_iff_exists_prime_mul_prime`, `isSemiprime_of_mem_definingSet`,
  `comment_25_semiprime_not_defining`.

## Formalization Notes

- **Theorem 2.1 (`arXiv:2012.15745v1`, Section 2)**: The source statement asserts that every
  infinite matrix of nonzero rank has an induced infinite determinant equal to $0$, omitting the
  finiteness assumption $0 < \mathrm{rank}(A) < \infty$. For the infinite identity matrix $I$,
  every $m \times m$ leading principal submatrix has rank $m$ (`infIdentity_rank_eq`) and
  determinant $1$, so the leading principal minors converge to $1 \neq 0$
  (`infIdentity_not_hasInfiniteDet_zero`). We formalize the repaired statement under uniformly
  bounded positive leading-submatrix rank in `hasInfiniteDet_zero_of_finite_pos_rank`.
-/

@[expose] public section

namespace Papers.arxiv_2012_15745

/-! ### 1. Shifted Primes and the $6h \pm 1$ Sequence -/

/-- The shifted prime sequence $p(k) = p_{k+2}$ in $1$-based indexing, so $p(1) = 5$. -/
noncomputable def shiftedPrime (k : ℕ+) : ℕ :=
  Nat.nth Nat.Prime ((k : ℕ) + 1)

/-- Definitional unfolding of `shiftedPrime`. -/
theorem shiftedPrime_def (k : ℕ+) : shiftedPrime k = Nat.nth Nat.Prime ((k : ℕ) + 1) :=
  rfl

/-- The first shifted prime is $p(1) = p_3 = 5$. -/
@[simp, grind =]
theorem shiftedPrime_one : shiftedPrime 1 = 5 := by
  rw [shiftedPrime_def]
  exact Nat.nth_prime_two_eq_five

/-- The eighth shifted prime is $p(8) = p_{10} = 29$. -/
@[simp, grind =]
theorem shiftedPrime_eight : shiftedPrime 8 = 29 := by
  have hp29 : Nat.Prime 29 := by decide
  have hcount : Nat.count Nat.Prime 29 = 9 := by decide
  rw [shiftedPrime_def]
  simpa [hcount] using Nat.nth_count hp29

/-- Every value of `shiftedPrime` is a prime number. -/
theorem shiftedPrime_prime (k : ℕ+) : (shiftedPrime k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime ((k : ℕ) + 1)

/-- The shifted prime sequence is strictly increasing. -/
theorem shiftedPrime_strictMono : StrictMono shiftedPrime := by
  intro k₁ k₂ hk
  rw [shiftedPrime_def, shiftedPrime_def]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.add_lt_add_right hk 1)

/-- The shifted prime sequence is injective. -/
theorem shiftedPrime_inj : Function.Injective shiftedPrime :=
  shiftedPrime_strictMono.injective

/-- Every shifted prime satisfies $5 \le p(k)$. -/
theorem five_le_shiftedPrime (k : ℕ+) : 5 ≤ shiftedPrime k := by
  have hk1 : (1 : ℕ+) ≤ k := k.pos
  calc
    5 = shiftedPrime 1 := shiftedPrime_one.symm
    _ ≤ shiftedPrime k := shiftedPrime_strictMono.monotone hk1

/-- Every prime $p \ge 5$ occurs in the range of `shiftedPrime`. -/
theorem exists_shiftedPrime_eq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ k : ℕ+, shiftedPrime k = p := by
  have hge2 : 2 ≤ Nat.count Nat.Prime p := by
    by_contra! hlt
    have hle1 : Nat.count Nat.Prime p ≤ 1 := by omega
    rw [Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime, Nat.nth_prime_one_eq_three] at hle1
    omega
  let k : ℕ+ := ⟨Nat.count Nat.Prime p - 1, by omega⟩
  refine ⟨k, ?_⟩
  rw [shiftedPrime_def]
  have hadd : (k : ℕ) + 1 = Nat.count Nat.Prime p := by
    change Nat.count Nat.Prime p - 1 + 1 = Nat.count Nat.Prime p
    omega
  rw [hadd, Nat.nth_count hp]

/-- The sequence $f(n) = 3n + \frac{3 - (-1)^n}{2}$ enumerating positive integers coprime to $6$. -/
def sixCoprimeSeq (n : ℕ+) : ℕ :=
  3 * (n : ℕ) + if Even (n : ℕ) then 1 else 2

/-- Definitional unfolding of `sixCoprimeSeq`. -/
theorem sixCoprimeSeq_def (n : ℕ+) :
    sixCoprimeSeq n = 3 * (n : ℕ) + if Even (n : ℕ) then 1 else 2 :=
  rfl

/-- Integer formula $(f(n) : \mathbb{Z}) = 3n + \frac{3 - (-1)^n}{2}$ for `sixCoprimeSeq`. -/
theorem sixCoprimeSeq_coe_int (n : ℕ+) :
    (sixCoprimeSeq n : ℤ) = 3 * (n : ℤ) + (3 - (-1 : ℤ) ^ (n : ℕ)) / 2 := by
  rw [sixCoprimeSeq_def]
  split_ifs with hn
  · rw [hn.neg_one_pow]
    push_cast
    ring
  · rw [(Nat.not_even_iff_odd.mp hn).neg_one_pow]
    push_cast
    ring

/-- The first element of `sixCoprimeSeq` is $f(1) = 5$. -/
@[simp, grind =]
theorem sixCoprimeSeq_one : sixCoprimeSeq 1 = 5 := by
  decide

/-- The sequence `sixCoprimeSeq` is strictly increasing. -/
theorem sixCoprimeSeq_strictMono : StrictMono sixCoprimeSeq := by
  intro m n hmn
  have hmn_nat : (m : ℕ) + 1 ≤ (n : ℕ) := hmn
  rw [sixCoprimeSeq_def, sixCoprimeSeq_def]
  split_ifs <;> omega

/-- The sequence `sixCoprimeSeq` is injective. -/
theorem sixCoprimeSeq_inj : Function.Injective sixCoprimeSeq :=
  sixCoprimeSeq_strictMono.injective

/-- Every term of `sixCoprimeSeq` satisfies $5 \le f(n)$. -/
theorem five_le_sixCoprimeSeq (n : ℕ+) : 5 ≤ sixCoprimeSeq n := by
  have hn1 : (1 : ℕ+) ≤ n := n.pos
  calc
    5 = sixCoprimeSeq 1 := sixCoprimeSeq_one.symm
    _ ≤ sixCoprimeSeq n := sixCoprimeSeq_strictMono.monotone hn1

/-- No term of `sixCoprimeSeq` is divisible by $2$. -/
theorem not_two_dvd_sixCoprimeSeq (n : ℕ+) : ¬ (2 ∣ sixCoprimeSeq n) := by
  rw [sixCoprimeSeq_def]
  split_ifs with hn
  · obtain ⟨k, hk⟩ := hn
    omega
  · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hn
    omega

/-- No term of `sixCoprimeSeq` is divisible by $3$. -/
theorem not_three_dvd_sixCoprimeSeq (n : ℕ+) : ¬ (3 ∣ sixCoprimeSeq n) := by
  rw [sixCoprimeSeq_def]
  split_ifs <;> omega

/-! ### 2. Hermite Floor Identities and Matrix Entries -/

/-- Hermite's floor identity $\lfloor m x \rfloor = \sum_{i=0}^{m-1} \lfloor x + i / m \rfloor$
for a real number $x$ and a positive natural number $m$. -/
theorem hermite_floor_identity (x : ℝ) {m : ℕ} (hm : 0 < m) :
    ⌊(m : ℝ) * x⌋ = ∑ i ∈ Finset.range m, ⌊x + (i : ℝ) / (m : ℝ)⌋ := by
  rcases Nat.eq_zero_or_pos m with hzero | hpos
  · exact absurd hzero hm.ne'
  · have hcast : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    simpa [hcast] using (Int.sum_floor_add_div x m).symm

/-- Binary case $\lfloor 2x \rfloor = \lfloor x \rfloor + \lfloor x + 1/2 \rfloor$ of Hermite's
identity. -/
theorem hermite_floor_two (x : ℝ) : ⌊2 * x⌋ = ⌊x⌋ + ⌊x + 1 / 2⌋ := by
  have h := hermite_floor_identity x (m := 2) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa [add_comm] using h

/-- Floor-complement identity $\lfloor (n - 1)/2 \rfloor + \lfloor n/2 \rfloor = n - 1$ for
$n \in \mathbb{N}^+$, derived via `hermite_floor_two`. -/
theorem nat_sub_one_div_two_add_div_two (n : ℕ+) :
    ((n : ℕ) - 1) / 2 + (n : ℕ) / 2 = (n : ℕ) - 1 := by
  have hn1 : 1 ≤ (n : ℕ) := n.pos
  have hreal : ⌊2 * (((n : ℝ) - 1) / 2)⌋ =
      ⌊((n : ℝ) - 1) / 2⌋ + ⌊((n : ℝ) - 1) / 2 + 1 / 2⌋ :=
    hermite_floor_two (((n : ℝ) - 1) / 2)
  have h2x : 2 * (((n : ℝ) - 1) / 2) = (((n : ℕ) - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn1, Nat.cast_one]
    ring
  have hx1 : ((n : ℝ) - 1) / 2 = ((((n : ℕ) - 1) / 2 : ℕ) : ℝ) +
      ((((n : ℕ) - 1) % 2 : ℕ) : ℝ) / 2 := by
    have hdiv : ((n : ℕ) : ℝ) - 1 =
        2 * ((((n : ℕ) - 1) / 2 : ℕ) : ℝ) + ((((n : ℕ) - 1) % 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod ((n : ℕ) - 1) 2).symm
    linarith
  have hx2 : ((n : ℝ) - 1) / 2 + 1 / 2 = (((n : ℕ) / 2 : ℕ) : ℝ) +
      (((n : ℕ) % 2 : ℕ) : ℝ) / 2 := by
    have hdiv : ((n : ℕ) : ℝ) =
        2 * (((n : ℕ) / 2 : ℕ) : ℝ) + (((n : ℕ) % 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod (n : ℕ) 2).symm
    linarith
  have hm1 : ((((n : ℕ) - 1) % 2 : ℕ) : ℝ) / 2 ∈ Set.Ico (0 : ℝ) 1 := by
    have hlt : ((n : ℕ) - 1) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hltR : ((((n : ℕ) - 1) % 2 : ℕ) : ℝ) < 2 := by exact_mod_cast hlt
    exact ⟨by positivity, by linarith⟩
  have hm2 : (((n : ℕ) % 2 : ℕ) : ℝ) / 2 ∈ Set.Ico (0 : ℝ) 1 := by
    have hlt : (n : ℕ) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hltR : (((n : ℕ) % 2 : ℕ) : ℝ) < 2 := by exact_mod_cast hlt
    exact ⟨by positivity, by linarith⟩
  have hf1 : ⌊((n : ℝ) - 1) / 2⌋ = (((n : ℕ) - 1) / 2 : ℕ) := by
    rw [hx1, Int.floor_natCast_add, Int.floor_eq_zero_iff.mpr hm1, add_zero]
  have hf2 : ⌊((n : ℝ) - 1) / 2 + 1 / 2⌋ = ((n : ℕ) / 2 : ℕ) := by
    rw [hx2, Int.floor_natCast_add, Int.floor_eq_zero_iff.mpr hm2, add_zero]
  rw [h2x, Int.floor_natCast, hf1, hf2] at hreal
  have hint : (((n : ℕ) - 1 : ℕ) : ℤ) =
      ((((n : ℕ) - 1) / 2 + (n : ℕ) / 2 : ℕ) : ℤ) := by
    simpa [Nat.cast_add] using hreal
  exact (Int.ofNat.inj hint).symm

/-- Entry $a(k; n) = p(k) \cdot (5 + 2 \lfloor n/2 \rfloor + 4 \lfloor (n-1)/2 \rfloor)$ of the
$T$-matrix. -/
noncomputable def tMatrixEntry (k n : ℕ+) : ℕ :=
  shiftedPrime k * (5 + 2 * ((n : ℕ) / 2) + 4 * (((n : ℕ) - 1) / 2))

/-- Definitional unfolding of `tMatrixEntry`. -/
theorem tMatrixEntry_def (k n : ℕ+) :
    tMatrixEntry k n = shiftedPrime k * (5 + 2 * ((n : ℕ) / 2) + 4 * (((n : ℕ) - 1) / 2)) :=
  rfl

/-- The top-left entry of the $T$-matrix is $a(1; 1) = 25$. -/
@[simp, grind =]
theorem tMatrixEntry_one_one : tMatrixEntry 1 1 = 25 := by
  rw [tMatrixEntry_def, shiftedPrime_one]
  norm_num

/-- Product formula $a(k; n) = p(k) \cdot f(n)$ in $\mathbb{N}$. -/
theorem tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq (k n : ℕ+) :
    tMatrixEntry k n = shiftedPrime k * sixCoprimeSeq n := by
  rw [tMatrixEntry_def, sixCoprimeSeq_def]
  congr 1
  have hsum := nat_sub_one_div_two_add_div_two n
  obtain ⟨v, hv⟩ : ∃ v : ℕ, (n : ℕ) = v := ⟨n, rfl⟩
  have hv1 : 1 ≤ v := hv ▸ n.pos
  rw [hv] at hsum ⊢
  split_ifs with hn
  · have hmod : v % 2 = 0 := Nat.even_iff.mp hn
    omega
  · have hmod : v % 2 = 1 := Nat.not_even_iff.mp hn
    omega

/-- Integer closed form $(a(k; n) : \mathbb{Z}) = p(k) \cdot \left(3n + \frac{3 - (-1)^n}{2}\right)$
for the entries of the $T$-matrix. -/
theorem tMatrixEntry_coe_int_eq (k n : ℕ+) :
    (tMatrixEntry k n : ℤ) =
      (shiftedPrime k : ℤ) * (3 * (n : ℤ) + (3 - (-1 : ℤ) ^ (n : ℕ)) / 2) := by
  rw [tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq, Nat.cast_mul, sixCoprimeSeq_coe_int]

/-- Every row $n \mapsto a(k; n)$ of the $T$-matrix is strictly increasing. -/
theorem tMatrixEntry_strictMono_right (k : ℕ+) : StrictMono (tMatrixEntry k) := by
  intro n₁ n₂ hn
  rw [tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq,
    tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq]
  exact Nat.mul_lt_mul_of_pos_left (sixCoprimeSeq_strictMono hn) (shiftedPrime_prime k).pos

/-- Every column $k \mapsto a(k; n)$ of the $T$-matrix is strictly increasing. -/
theorem tMatrixEntry_strictMono_left (n : ℕ+) : StrictMono (fun k ↦ tMatrixEntry k n) := by
  intro k₁ k₂ hk
  dsimp only
  rw [tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq,
    tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq]
  have hpos : 0 < sixCoprimeSeq n := by
    have h5 := five_le_sixCoprimeSeq n
    omega
  exact Nat.mul_lt_mul_of_pos_right (shiftedPrime_strictMono hk) hpos

/-- Every entry of the $T$-matrix is at least $25$. -/
private theorem twentyFive_le_tMatrixEntry (k n : ℕ+) : 25 ≤ tMatrixEntry k n := by
  rw [tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq]
  have hp := five_le_shiftedPrime k
  have hf := five_le_sixCoprimeSeq n
  nlinarith

/-- Odd-index evaluation $f(2h - 1) = 6h - 1$ for $h \in \mathbb{N}^+$. -/
theorem sixCoprimeSeq_odd (h : ℕ+) :
    sixCoprimeSeq (⟨2 * (h : ℕ) - 1, by have := h.pos; omega⟩ : ℕ+) = 6 * (h : ℕ) - 1 := by
  have hh : 1 ≤ (h : ℕ) := h.pos
  have hnot : ¬ Even (2 * (h : ℕ) - 1) := by
    rw [Nat.not_even_iff_odd]
    exact ⟨(h : ℕ) - 1, by omega⟩
  change 3 * (2 * (h : ℕ) - 1) + (if Even (2 * (h : ℕ) - 1) then 1 else 2) = 6 * (h : ℕ) - 1
  split_ifs
  omega

/-- Even-index evaluation $f(2h) = 6h + 1$ for $h \in \mathbb{N}^+$. -/
theorem sixCoprimeSeq_even (h : ℕ+) : sixCoprimeSeq (2 * h) = 6 * (h : ℕ) + 1 := by
  have hev : Even ((2 * h : ℕ+) : ℕ) := ⟨(h : ℕ), two_mul (h : ℕ)⟩
  change 3 * ((2 * h : ℕ+) : ℕ) + (if Even ((2 * h : ℕ+) : ℕ) then 1 else 2) = 6 * (h : ℕ) + 1
  split_ifs
  change 3 * (2 * (h : ℕ)) + 1 = 6 * (h : ℕ) + 1
  ring

/-- The range of `sixCoprimeSeq` consists precisely of all numbers $6h - 1$ and $6h + 1$ with
$h \in \mathbb{N}^+$. -/
theorem mem_range_sixCoprimeSeq_iff (m : ℕ) :
    m ∈ Set.range sixCoprimeSeq ↔ ∃ h : ℕ+, m = 6 * (h : ℕ) - 1 ∨ m = 6 * (h : ℕ) + 1 := by
  constructor
  · rintro ⟨n, rfl⟩
    by_cases hn : Even (n : ℕ)
    · obtain ⟨h, hh⟩ := hn
      have hn1 : 1 ≤ (n : ℕ) := n.pos
      have hhpos : 0 < h := by omega
      let hp : ℕ+ := ⟨h, hhpos⟩
      have hne : n = 2 * hp := by
        apply PNat.eq
        change (n : ℕ) = 2 * h
        omega
      refine ⟨hp, Or.inr ?_⟩
      rw [hne, sixCoprimeSeq_even]
    · obtain ⟨h, hh⟩ := Nat.not_even_iff_odd.mp hn
      let hp : ℕ+ := ⟨h + 1, Nat.succ_pos h⟩
      have hne : n = (⟨2 * (hp : ℕ) - 1, by have := hp.pos; omega⟩ : ℕ+) := by
        apply PNat.eq
        change (n : ℕ) = 2 * (h + 1) - 1
        omega
      refine ⟨hp, Or.inl ?_⟩
      rw [hne, sixCoprimeSeq_odd]
  · rintro ⟨h, rfl | rfl⟩
    · exact ⟨(⟨2 * (h : ℕ) - 1, by have := h.pos; omega⟩ : ℕ+), sixCoprimeSeq_odd h⟩
    · exact ⟨2 * h, sixCoprimeSeq_even h⟩

/-- Every natural number $m \ge 5$ coprime to $2$ and $3$ lies in the range of `sixCoprimeSeq`. -/
private theorem exists_sixCoprimeSeq_eq_of_not_dvd {m : ℕ} (hm5 : 5 ≤ m) (h2 : ¬ 2 ∣ m)
    (h3 : ¬ 3 ∣ m) : ∃ n : ℕ+, sixCoprimeSeq n = m := by
  rw [← Set.mem_range, mem_range_sixCoprimeSeq_iff]
  have hmod6 : m % 6 = 1 ∨ m % 6 = 5 := by omega
  rcases hmod6 with h1 | h5
  · refine ⟨(⟨m / 6, by omega⟩ : ℕ+), Or.inr ?_⟩
    change m = 6 * (m / 6) + 1
    omega
  · refine ⟨(⟨m / 6 + 1, Nat.succ_pos _⟩ : ℕ+), Or.inl ?_⟩
    change m = 6 * (m / 6 + 1) - 1
    omega

/-- Every shifted prime $p(k)$ occurs in `sixCoprimeSeq`. -/
private theorem exists_sixCoprimeSeq_eq_shiftedPrime (k : ℕ+) :
    ∃ n : ℕ+, sixCoprimeSeq n = shiftedPrime k := by
  have hp := shiftedPrime_prime k
  have hp5 := five_le_shiftedPrime k
  have h2 : ¬ 2 ∣ shiftedPrime k := by
    intro hdvd
    rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega
  have h3 : ¬ 3 ∣ shiftedPrime k := by
    intro hdvd
    rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega
  exact exists_sixCoprimeSeq_eq_of_not_dvd hp5 h2 h3

/-! ### 3. Matrices, Submatrices, and Element Sets -/

/-- The infinite matrix $T = (a(k; n))_{k, n \in \mathbb{N}^+}$ over $\mathbb{N}$. -/
noncomputable def tMatrix : Matrix ℕ+ ℕ+ ℕ :=
  Matrix.of fun k n ↦ tMatrixEntry k n

/-- Entrywise evaluation of `tMatrix`. -/
@[simp, grind =]
theorem tMatrix_apply (k n : ℕ+) : tMatrix k n = tMatrixEntry k n :=
  rfl

/-- Real-valued infinite matrix $T = (a(k; n))_{k, n \in \mathbb{N}^+}$ over $\mathbb{R}$. -/
noncomputable def tMatrixReal : Matrix ℕ+ ℕ+ ℝ :=
  Matrix.of fun k n ↦ (tMatrixEntry k n : ℝ)

/-- Entrywise evaluation of `tMatrixReal`. -/
@[simp, grind =]
theorem tMatrixReal_apply (k n : ℕ+) : tMatrixReal k n = (tMatrixEntry k n : ℝ) :=
  rfl

/-- The row-shifted matrix $T^*$ obtained from $T$ by deleting its first row. -/
noncomputable def tMatrixStar : Matrix ℕ+ ℕ+ ℕ :=
  Matrix.of fun k n ↦ tMatrixEntry (k + 1) n

/-- Entrywise evaluation of `tMatrixStar`. -/
@[simp, grind =]
theorem tMatrixStar_apply (k n : ℕ+) : tMatrixStar k n = tMatrixEntry (k + 1) n :=
  rfl

/-- Canonical order embedding $\mathrm{Fin}\,m \hookrightarrow_o \mathbb{N}^+$ sending
$i \mapsto i + 1$. -/
def finSuccPNat (m : ℕ) : Fin m ↪o ℕ+ where
  toFun i := ⟨(i : ℕ) + 1, Nat.succ_pos i⟩
  inj' i j h := by
    apply Fin.ext
    have h' : ((⟨(i : ℕ) + 1, Nat.succ_pos i⟩ : ℕ+) : ℕ) =
        ((⟨(j : ℕ) + 1, Nat.succ_pos j⟩ : ℕ+) : ℕ) := congrArg PNat.val h
    simpa using h'
  map_rel_iff' {i j} := Nat.succ_le_succ_iff

/-- Evaluation of `finSuccPNat` on `Fin m`. -/
@[simp, grind =]
theorem finSuccPNat_apply (m : ℕ) (i : Fin m) :
    ((finSuccPNat m i : ℕ+) : ℕ) = (i : ℕ) + 1 :=
  rfl

/-- Arbitrary $r \times c$ order-preserving finite submatrix of `tMatrixReal`. -/
noncomputable def tFiniteSubmatrix {r c : ℕ} (rowEmb : Fin r ↪o ℕ+) (colEmb : Fin c ↪o ℕ+) :
    Matrix (Fin r) (Fin c) ℝ :=
  tMatrixReal.submatrix rowEmb colEmb

/-- Entrywise evaluation of `tFiniteSubmatrix`. -/
@[simp, grind =]
theorem tFiniteSubmatrix_apply {r c : ℕ} (rowEmb : Fin r ↪o ℕ+) (colEmb : Fin c ↪o ℕ+)
    (i : Fin r) (j : Fin c) :
    tFiniteSubmatrix rowEmb colEmb i j = (tMatrixEntry (rowEmb i) (colEmb j) : ℝ) :=
  rfl

/-- Leading $m \times m$ principal submatrix of `tMatrixReal`. -/
noncomputable def tLeadingSubmatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  tFiniteSubmatrix (finSuccPNat m) (finSuccPNat m)

/-- Entrywise evaluation of `tLeadingSubmatrix`. -/
@[simp, grind =]
theorem tLeadingSubmatrix_apply (m : ℕ) (i j : Fin m) :
    tLeadingSubmatrix m i j = (tMatrixEntry (finSuccPNat m i) (finSuccPNat m j) : ℝ) :=
  rfl

/-- The set $\widetilde{T}$ of all entries appearing in the $T$-matrix. -/
def tMatrixSet : Set ℕ :=
  {a | ∃ k n : ℕ+, tMatrixEntry k n = a}

/-- Membership characterization for `tMatrixSet`. -/
@[simp, grind =]
theorem mem_tMatrixSet_iff {a : ℕ} : a ∈ tMatrixSet ↔ ∃ k n : ℕ+, tMatrixEntry k n = a :=
  Iff.rfl

/-- Every entry $a(k; n)$ belongs to $\widetilde{T}$. -/
theorem tMatrixEntry_mem_tMatrixSet (k n : ℕ+) : tMatrixEntry k n ∈ tMatrixSet :=
  ⟨k, n, rfl⟩

/-- Every entry $a(k; n)$ is divisible by $p(k)$. -/
theorem shiftedPrime_dvd_tMatrixEntry (k n : ℕ+) : shiftedPrime k ∣ tMatrixEntry k n := by
  rw [tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq]
  exact dvd_mul_right _ _

/-- A natural number is defining when it is not divisible by $5$ and is a product of two primes. -/
def IsDefining (a : ℕ) : Prop :=
  ¬ (5 ∣ a) ∧ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ a = p₁ * p₂

/-- Unfolding equivalence for `IsDefining`. -/
@[simp, grind =]
theorem isDefining_iff (a : ℕ) :
    IsDefining a ↔ ¬ (5 ∣ a) ∧ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ a = p₁ * p₂ :=
  Iff.rfl

/-- The set $D_T$ of all defining elements of the $T$-matrix. -/
def definingSet : Set ℕ :=
  {a ∈ tMatrixSet | IsDefining a}

/-- Membership characterization for `definingSet`. -/
@[simp, grind =]
theorem mem_definingSet_iff {a : ℕ} : a ∈ definingSet ↔ a ∈ tMatrixSet ∧ IsDefining a :=
  Iff.rfl

/-- A natural number is not defining when it fails `IsDefining`. -/
def IsNotDefining (a : ℕ) : Prop :=
  ¬ IsDefining a

/-- Unfolding equivalence for `IsNotDefining`. -/
@[simp, grind =]
theorem isNotDefining_iff (a : ℕ) : IsNotDefining a ↔ ¬ IsDefining a :=
  Iff.rfl

/-- The set $nD_T$ of all not defining elements of the $T$-matrix. -/
def notDefiningSet : Set ℕ :=
  {a ∈ tMatrixSet | IsNotDefining a}

/-- Membership characterization for `notDefiningSet`. -/
@[simp, grind =]
theorem mem_notDefiningSet_iff {a : ℕ} :
    a ∈ notDefiningSet ↔ a ∈ tMatrixSet ∧ IsNotDefining a :=
  Iff.rfl

/-- Every entry of $T$ belongs either to $D_T$ or to $nD_T$. -/
theorem definingSet_union_notDefiningSet : definingSet ∪ notDefiningSet = tMatrixSet := by
  ext a
  simp only [Set.mem_union, mem_definingSet_iff, mem_notDefiningSet_iff, isNotDefining_iff]
  tauto

/-- Predicate stating that position $(k, n)$ holds the leading element $p(k)^2$ of row $k$. -/
def IsLeadingAt (k n : ℕ+) : Prop :=
  tMatrixEntry k n = shiftedPrime k ^ 2

/-- Unfolding equivalence for `IsLeadingAt`. -/
@[simp, grind =]
theorem isLeadingAt_iff (k n : ℕ+) : IsLeadingAt k n ↔ tMatrixEntry k n = shiftedPrime k ^ 2 :=
  Iff.rfl

/-- Position $(k, n)$ is leading if and only if $f(n) = p(k)$. -/
theorem isLeadingAt_iff_sixCoprimeSeq_eq (k n : ℕ+) :
    IsLeadingAt k n ↔ sixCoprimeSeq n = shiftedPrime k := by
  rw [isLeadingAt_iff, tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq, sq]
  exact Nat.mul_left_cancel_iff (shiftedPrime_prime k).pos

/-- The set $M_T$ of all leading elements of the $T$-matrix. -/
def leadingSet : Set ℕ :=
  {a ∈ tMatrixSet | ∃ k : ℕ+, a = shiftedPrime k ^ 2}

/-- Membership characterization for `leadingSet`. -/
@[simp, grind =]
theorem mem_leadingSet_iff {a : ℕ} :
    a ∈ leadingSet ↔ a ∈ tMatrixSet ∧ ∃ k : ℕ+, a = shiftedPrime k ^ 2 :=
  Iff.rfl

/-- The set $M_T$ of leading elements equals the range of $k \mapsto p(k)^2$. -/
theorem leadingSet_eq_range : leadingSet = Set.range (fun k : ℕ+ ↦ shiftedPrime k ^ 2) := by
  ext a
  constructor
  · rintro ⟨_, k, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    refine ⟨?_, k, rfl⟩
    obtain ⟨n, hn⟩ := exists_sixCoprimeSeq_eq_shiftedPrime k
    refine ⟨k, n, ?_⟩
    rw [tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq, hn, ← sq]

/-- An entry $a(k; n)$ belongs to $M_T$ if and only if $(k, n)$ is a leading position. -/
theorem tMatrixEntry_mem_leadingSet_iff (k n : ℕ+) :
    tMatrixEntry k n ∈ leadingSet ↔ IsLeadingAt k n := by
  constructor
  · rintro ⟨_, k', hk'⟩
    rw [isLeadingAt_iff]
    have hmul : shiftedPrime k * sixCoprimeSeq n = shiftedPrime k' ^ 2 := by
      simpa [tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq] using hk'
    have hdvd : shiftedPrime k ∣ shiftedPrime k' ^ 2 := ⟨sixCoprimeSeq n, hmul.symm⟩
    have hdvd' : shiftedPrime k ∣ shiftedPrime k' :=
      (shiftedPrime_prime k).dvd_of_dvd_pow hdvd
    have heq : shiftedPrime k = shiftedPrime k' := by
      rcases (Nat.dvd_prime (shiftedPrime_prime k')).mp hdvd' with h1 | heq
      · exact absurd h1 (shiftedPrime_prime k).ne_one
      · exact heq
    rw [hk', heq]
  · intro hlead
    rw [isLeadingAt_iff] at hlead
    exact ⟨tMatrixEntry_mem_tMatrixSet k n, k, hlead⟩

/-- The set $D_{T_k}$ of defining elements in row $k$ of the $T$-matrix. -/
def rowDefiningSet (k : ℕ+) : Set ℕ :=
  {a | (∃ n : ℕ+, tMatrixEntry k n = a) ∧ IsDefining a}

/-- Membership characterization for `rowDefiningSet`. -/
@[simp, grind =]
theorem mem_rowDefiningSet_iff (k : ℕ+) {a : ℕ} :
    a ∈ rowDefiningSet k ↔ (∃ n : ℕ+, tMatrixEntry k n = a) ∧ IsDefining a :=
  Iff.rfl

/-- The set $nD_{T_k}$ of not defining elements in row $k$ of the $T$-matrix. -/
def rowNotDefiningSet (k : ℕ+) : Set ℕ :=
  {a | (∃ n : ℕ+, tMatrixEntry k n = a) ∧ IsNotDefining a}

/-- Membership characterization for `rowNotDefiningSet`. -/
@[simp, grind =]
theorem mem_rowNotDefiningSet_iff (k : ℕ+) {a : ℕ} :
    a ∈ rowNotDefiningSet k ↔ (∃ n : ℕ+, tMatrixEntry k n = a) ∧ IsNotDefining a :=
  Iff.rfl

/-- The set $D_{T, 6h+1}$ of defining elements of $T$ of the form $6h + 1$
($h \in \mathbb{N}^+$). -/
def definingSixAddOne : Set ℕ :=
  {a ∈ definingSet | ∃ h : ℕ+, a = 6 * (h : ℕ) + 1}

/-- Membership characterization for `definingSixAddOne`. -/
@[simp, grind =]
theorem mem_definingSixAddOne_iff {a : ℕ} :
    a ∈ definingSixAddOne ↔ a ∈ definingSet ∧ ∃ h : ℕ+, a = 6 * (h : ℕ) + 1 :=
  Iff.rfl

/-- The set $D_{T, 6h-1}$ of defining elements of $T$ of the form $6h - 1$
($h \in \mathbb{N}^+$). -/
def definingSixSubOne : Set ℕ :=
  {a ∈ definingSet | ∃ h : ℕ+, a = 6 * (h : ℕ) - 1}

/-- Membership characterization for `definingSixSubOne`. -/
@[simp, grind =]
theorem mem_definingSixSubOne_iff {a : ℕ} :
    a ∈ definingSixSubOne ↔ a ∈ definingSet ∧ ∃ h : ℕ+, a = 6 * (h : ℕ) - 1 :=
  Iff.rfl

/-- The set $nD_{T, 6h+1}$ of not defining elements of $T$ of the form $6h + 1$
($h \in \mathbb{N}^+$). -/
def notDefiningSixAddOne : Set ℕ :=
  {a ∈ notDefiningSet | ∃ h : ℕ+, a = 6 * (h : ℕ) + 1}

/-- Membership characterization for `notDefiningSixAddOne`. -/
@[simp, grind =]
theorem mem_notDefiningSixAddOne_iff {a : ℕ} :
    a ∈ notDefiningSixAddOne ↔ a ∈ notDefiningSet ∧ ∃ h : ℕ+, a = 6 * (h : ℕ) + 1 :=
  Iff.rfl

/-- The set $nD_{T, 6h-1}$ of not defining elements of $T$ of the form $6h - 1$
($h \in \mathbb{N}^+$). -/
def notDefiningSixSubOne : Set ℕ :=
  {a ∈ notDefiningSet | ∃ h : ℕ+, a = 6 * (h : ℕ) - 1}

/-- Membership characterization for `notDefiningSixSubOne`. -/
@[simp, grind =]
theorem mem_notDefiningSixSubOne_iff {a : ℕ} :
    a ∈ notDefiningSixSubOne ↔ a ∈ notDefiningSet ∧ ∃ h : ℕ+, a = 6 * (h : ℕ) - 1 :=
  Iff.rfl

/-- A semiprime number is a composite number greater than $1$ equal to the product of two
(possibly equal) prime numbers. -/
def IsSemiprime (a : ℕ) : Prop :=
  ¬ a.Prime ∧ 1 < a ∧ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ a = p₁ * p₂

/-- Characterization of `IsSemiprime` as a product of two primes. -/
@[simp, grind =]
theorem isSemiprime_iff_exists_prime_mul_prime (a : ℕ) :
    IsSemiprime a ↔ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ a = p₁ * p₂ := by
  constructor
  · rintro ⟨_, _, h⟩
    exact h
  · rintro ⟨p₁, p₂, hp₁, hp₂, rfl⟩
    refine ⟨Nat.not_prime_mul hp₁.ne_one hp₂.ne_one, ?_, p₁, p₂, hp₁, hp₂, rfl⟩
    have h1 := hp₁.two_le
    have h2 := hp₂.two_le
    nlinarith

/-- Compatibility between `IsSemiprime` and Mathlib's `Nat.IsSemiprime`. -/
theorem isSemiprime_iff_natIsSemiprime (a : ℕ) : IsSemiprime a ↔ Nat.IsSemiprime a := by
  rw [isSemiprime_iff_exists_prime_mul_prime]
  constructor
  · rintro ⟨p₁, p₂, hp₁, hp₂, rfl⟩
    exact hp₁.mul_isAlmostPrime_two hp₂
  · rintro ⟨ha0, hlen⟩
    change a.primeFactorsList.length = 2 at hlen
    obtain ⟨p₁, p₂, hp⟩ := List.length_eq_two.mp hlen
    have hp₁ : p₁.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hp]; simp)
    have hp₂ : p₂.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hp]; simp)
    have hprod : a = p₁ * p₂ := by
      simpa [hp] using (Nat.prod_primeFactorsList ha0).symm
    exact ⟨p₁, p₂, hp₁, hp₂, hprod⟩

/-! ### 4. Rank, Infinite Determinant, and Structural Properties -/

/-- Every row of the $T$-matrix has infinitely many distinct entries. -/
theorem tMatrix_row_infinite (k : ℕ+) : Set.Infinite (Set.range (tMatrix k)) :=
  Set.infinite_range_of_injective (tMatrixEntry_strictMono_right k).injective

/-- Every column of the $T$-matrix has infinitely many distinct entries. -/
theorem tMatrix_col_infinite (n : ℕ+) : Set.Infinite (Set.range (fun k ↦ tMatrix k n)) :=
  Set.infinite_range_of_injective (tMatrixEntry_strictMono_left n).injective

/-- The $1 \times 1$ leading principal minor of $T$ equals $25$. -/
theorem tLeadingSubmatrix_one_det : (tLeadingSubmatrix 1).det = 25 := by
  rw [Matrix.det_fin_one, tLeadingSubmatrix_apply]
  have h0 : finSuccPNat 1 0 = 1 := Subtype.ext rfl
  rw [h0, tMatrixEntry_one_one]
  norm_num

/-- Every $2 \times 2$ minor of $T$ vanishes identically. -/
theorem tMatrix_twoByTwo_det_eq_zero (k₁ k₂ n₁ n₂ : ℕ+) :
    (Matrix.of fun i j : Fin 2 ↦
      (tMatrixEntry (if i = 0 then k₁ else k₂) (if j = 0 then n₁ else n₂) : ℝ)).det = 0 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
    tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq, Nat.cast_mul]
  ring

/-- Every nonempty $r \times c$ finite submatrix of $T$ has rank $1$. -/
theorem tFiniteSubmatrix_rank_eq_one {r c : ℕ} (hr : 0 < r) (hc : 0 < c)
    (rowEmb : Fin r ↪o ℕ+) (colEmb : Fin c ↪o ℕ+) :
    (tFiniteSubmatrix rowEmb colEmb).rank = 1 := by
  have houter : tFiniteSubmatrix rowEmb colEmb =
      Matrix.vecMulVec (fun i : Fin r ↦ (shiftedPrime (rowEmb i) : ℝ))
        (fun j : Fin c ↦ (sixCoprimeSeq (colEmb j) : ℝ)) := by
    ext i j
    simp [tFiniteSubmatrix_apply, Matrix.vecMulVec_apply,
      tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq, Nat.cast_mul]
  have hle : (tFiniteSubmatrix rowEmb colEmb).rank ≤ 1 := by
    rw [houter]
    exact Matrix.rank_vecMulVec_le _ _
  have hge : 1 ≤ (tFiniteSubmatrix rowEmb colEmb).rank := by
    let i₀ : Fin r := ⟨0, hr⟩
    let j₀ : Fin c := ⟨0, hc⟩
    let sub1 : Matrix (Fin 1) (Fin 1) ℝ :=
      (tFiniteSubmatrix rowEmb colEmb).submatrix (fun _ ↦ i₀) (fun _ ↦ j₀)
    have hdet : sub1.det ≠ 0 := by
      rw [Matrix.det_fin_one]
      change (tMatrixEntry (rowEmb i₀) (colEmb j₀) : ℝ) ≠ 0
      have h25 := twentyFive_le_tMatrixEntry (rowEmb i₀) (colEmb j₀)
      positivity
    have hrank1 : sub1.rank = 1 := by
      simpa using Matrix.rank_of_det_ne_zero hdet
    calc
      1 = sub1.rank := hrank1.symm
      _ ≤ (tFiniteSubmatrix rowEmb colEmb).rank := Matrix.rank_submatrix_le _ _ _
  omega

/-- Every positive-order leading principal submatrix of $T$ has rank $1$. -/
theorem tLeadingSubmatrix_rank_eq_one {m : ℕ} (hm : 0 < m) :
    (tLeadingSubmatrix m).rank = 1 :=
  tFiniteSubmatrix_rank_eq_one hm hm (finSuccPNat m) (finSuccPNat m)

/-- An infinite matrix $A$ over $\mathbb{R}$ has infinite determinant $d$ when its $m \times m$
leading principal minors converge to $d$ as $m \to \infty$. -/
def HasInfiniteDet (A : Matrix ℕ+ ℕ+ ℝ) (d : ℝ) : Prop :=
  Filter.Tendsto (fun m : ℕ ↦ (A.submatrix (finSuccPNat m) (finSuccPNat m)).det)
    Filter.atTop (nhds d)

/-- If an infinite real matrix has at least one nonzero leading principal submatrix and uniformly
bounded leading-submatrix rank, then its infinite determinant equals $0$. -/
theorem hasInfiniteDet_zero_of_finite_pos_rank {A : Matrix ℕ+ ℕ+ ℝ}
    (hpos : ∃ m : ℕ, 0 < (A.submatrix (finSuccPNat m) (finSuccPNat m)).rank)
    (hbdd : ∃ r : ℕ, ∀ m : ℕ, (A.submatrix (finSuccPNat m) (finSuccPNat m)).rank ≤ r) :
    HasInfiniteDet A 0 := by
  obtain ⟨m₀, hm₀⟩ := hpos
  obtain ⟨r, hr⟩ := hbdd
  have hm₀_pos : 0 < m₀ := by
    by_contra h0
    have hmz : m₀ = 0 := by omega
    subst hmz
    have hle : (A.submatrix (finSuccPNat 0) (finSuccPNat 0)).rank ≤ 0 :=
      (A.submatrix (finSuccPNat 0) (finSuccPNat 0)).rank_le_width
    omega
  rw [HasInfiniteDet, Metric.tendsto_atTop]
  intro ε hε
  refine ⟨m₀ + r, fun m hm ↦ ?_⟩
  have hrm : (A.submatrix (finSuccPNat m) (finSuccPNat m)).rank < m := by
    have h1 := hr m
    omega
  have hdet : (A.submatrix (finSuccPNat m) (finSuccPNat m)).det = 0 := by
    by_contra hne
    have hrank := Matrix.rank_of_det_ne_zero hne
    rw [Fintype.card_fin] at hrank
    omega
  simpa [hdet] using hε

/-- Every $m \times m$ leading principal submatrix of the infinite identity matrix has rank $m$. -/
theorem infIdentity_rank_eq (m : ℕ) :
    ((1 : Matrix ℕ+ ℕ+ ℝ).submatrix (finSuccPNat m) (finSuccPNat m)).rank = m := by
  have hsub : (1 : Matrix ℕ+ ℕ+ ℝ).submatrix (finSuccPNat m) (finSuccPNat m) =
      (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext i j
    simp [Matrix.one_apply, (finSuccPNat m).injective.eq_iff]
  rw [hsub, Matrix.rank_one, Fintype.card_fin]

/-- The infinite identity matrix does not have infinite determinant $0$, showing that boundedness
of rank is necessary in `hasInfiniteDet_zero_of_finite_pos_rank`. -/
theorem infIdentity_not_hasInfiniteDet_zero : ¬ HasInfiniteDet (1 : Matrix ℕ+ ℕ+ ℝ) 0 := by
  intro hlim
  have hconst : (fun m : ℕ ↦
      ((1 : Matrix ℕ+ ℕ+ ℝ).submatrix (finSuccPNat m) (finSuccPNat m)).det) = fun _ ↦ (1 : ℝ) := by
    ext m
    have hsub : (1 : Matrix ℕ+ ℕ+ ℝ).submatrix (finSuccPNat m) (finSuccPNat m) =
        (1 : Matrix (Fin m) (Fin m) ℝ) := by
      ext i j
      simp [Matrix.one_apply, (finSuccPNat m).injective.eq_iff]
    rw [hsub, Matrix.det_one]
  rw [HasInfiniteDet] at hlim
  have hlim1 : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 0) :=
    hconst ▸ hlim
  have hlim0 : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 1) :=
    tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique hlim0 hlim1)

/-- The infinite determinant of `tMatrixReal` equals $0$. -/
theorem tMatrixReal_hasInfiniteDet_zero : HasInfiniteDet tMatrixReal 0 := by
  refine hasInfiniteDet_zero_of_finite_pos_rank ?_ ?_
  · refine ⟨1, ?_⟩
    change 0 < (tLeadingSubmatrix 1).rank
    rw [tLeadingSubmatrix_rank_eq_one (by decide)]
    decide
  · refine ⟨1, fun m ↦ ?_⟩
    change (tLeadingSubmatrix m).rank ≤ 1
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact (tLeadingSubmatrix 0).rank_le_width.trans (by decide)
    · exact (tLeadingSubmatrix_rank_eq_one hm).le

/-- Every entry in the first row of $T$ is not defining, while the corner entry $a(1; 1)$ is
leading. -/
theorem first_row_notDefining_and_leading :
    (∀ n : ℕ+, tMatrixEntry 1 n ∈ notDefiningSet) ∧ tMatrixEntry 1 1 ∈ leadingSet := by
  refine ⟨fun n ↦ ⟨tMatrixEntry_mem_tMatrixSet 1 n, ?_⟩, ?_⟩
  · rw [isNotDefining_iff, isDefining_iff, not_and]
    intro hnot5
    exfalso
    apply hnot5
    rw [tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq, shiftedPrime_one]
    exact dvd_mul_right 5 _
  · rw [tMatrixEntry_mem_leadingSet_iff, isLeadingAt_iff, shiftedPrime_one, tMatrixEntry_one_one]
    norm_num

/-- The off-diagonal entry $a(8; 9) = 29^2 = 841$ is a leading element of $T$. -/
theorem tMatrixEntry_eight_nine_mem_leadingSet : tMatrixEntry 8 9 ∈ leadingSet := by
  rw [tMatrixEntry_mem_leadingSet_iff, isLeadingAt_iff_sixCoprimeSeq_eq, shiftedPrime_eight]
  decide

/-- There exists a leading element of $T$ that does not lie on the main diagonal. -/
theorem exists_leading_off_diagonal : ∃ k n : ℕ+, tMatrixEntry k n ∈ leadingSet ∧ k ≠ n :=
  ⟨8, 9, tMatrixEntry_eight_nine_mem_leadingSet, by decide⟩

/-- The sets $D_T$ of defining elements and $nD_T$ of not defining elements are disjoint. -/
theorem disjoint_definingSet_notDefiningSet : Disjoint definingSet notDefiningSet := by
  rw [Set.disjoint_left]
  intro a ha hb
  exact hb.2 ha.2

/-- The intersection $M_T \cap nD_T$ of leading elements and not defining elements is $\{25\}$. -/
theorem leadingSet_inter_notDefiningSet : leadingSet ∩ notDefiningSet = {25} := by
  ext a
  simp only [Set.mem_inter_iff, mem_leadingSet_iff, mem_notDefiningSet_iff, isNotDefining_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, k, rfl⟩, ⟨_, hndef⟩⟩
    rw [isDefining_iff, not_and] at hndef
    have hdvd25 : 5 ∣ shiftedPrime k ^ 2 := by
      by_contra hnot5
      exact hndef hnot5 ⟨shiftedPrime k, shiftedPrime k,
        shiftedPrime_prime k, shiftedPrime_prime k, sq _⟩
    have hdvd5 : 5 ∣ shiftedPrime k := Nat.prime_five.dvd_of_dvd_pow hdvd25
    rcases (Nat.dvd_prime (shiftedPrime_prime k)).mp hdvd5 with h1 | h5
    · omega
    · rw [← h5]
      norm_num
  · rintro rfl
    refine ⟨⟨⟨1, 1, tMatrixEntry_one_one⟩, 1, by norm_num⟩,
      ⟨⟨1, 1, tMatrixEntry_one_one⟩, ?_⟩⟩
    rw [isDefining_iff, not_and]
    intro hnot5
    exact absurd ⟨5, rfl⟩ hnot5

/-- The sequence $k \mapsto p(k)^2$ of leading elements of $T$ is strictly increasing. -/
theorem shiftedPrime_sq_strictMono : StrictMono (fun k : ℕ+ ↦ shiftedPrime k ^ 2) := by
  intro k₁ k₂ hk
  have hlt := shiftedPrime_strictMono hk
  nlinarith

/-- Every defining element of the $T$-matrix is a semiprime number. -/
theorem isSemiprime_of_mem_definingSet {a : ℕ} (ha : a ∈ definingSet) : IsSemiprime a := by
  rw [mem_definingSet_iff, isDefining_iff] at ha
  exact (isSemiprime_iff_exists_prime_mul_prime a).mpr ha.2.2

/-- The number $25$ is semiprime, yet $25 \notin D_T$ because $5 \mid 25$. -/
theorem comment_25_semiprime_not_defining : IsSemiprime 25 ∧ 25 ∉ definingSet := by
  refine ⟨(isSemiprime_iff_exists_prime_mul_prime 25).mpr
    ⟨5, 5, Nat.prime_five, Nat.prime_five, rfl⟩, ?_⟩
  rw [mem_definingSet_iff, isDefining_iff]
  rintro ⟨_, hnot5, _⟩
  exact hnot5 ⟨5, rfl⟩

end Papers.arxiv_2012_15745
