module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Moucouf, "Arbitrary positive
   powers of semicirculant and r-circulant matrices", arXiv:2006.15048 (v1),
   https://arxiv.org/abs/2006.15048. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Papers.arxiv_2006_15048.SemicirculantPowers

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Powers of r-Circulant Matrices via Semicirculant Powers

Formalization of Section 4—together with the Feng–Jiang modular-residue index sets and unit-ring
inverse recurrence from Section 1—of Mohammed Moucouf, *Arbitrary positive powers of semicirculant
and r-circulant matrices*, `arXiv:2006.15048v1`.

Over an arbitrary commutative ring `R` with identity, this module develops:
- the explicit unit-ring inverse form of the Section 1 differential recurrence
  (`semicirculantPowEntry_eq_unit_inv_mul_sum`);
- the zero-padded infinite sequence `rCirculantExtSeq` associated with an `n × n` `r`-circulant
  matrix `C_{n,r}`, the Hadamard floor-power entry sequence `rCirculantHadamardEntry` (`b_m(k)`
  of `T_{n,r}([C_{n,r}]^k)`), and finite-support vanishing beyond `k * (n - 1)`;
- the multinomial fixed-weight slices `multinomialWeightSet` and Feng–Jiang modular-residue
  tuple sets `fengJiangSet`, their modular partition, and the strip formula for `C_{n,r}^k`
  (`strip_rCirculant_pow_eq_sum`, `strip_rCirculant_pow_eq_sum_hadamard`);
- **Theorem 4.1** (`rCirculant_pow_eq_sum_range`, `rCirculant_pow_eq_finsum`,
  `rCirculant_pow_eq_finsum_rCirculant`, `rCirculant_pow_eq_finsum_of_hadamardFloorPow`) expressing
  `C_{n,r}^k` as the block sum of `r`-circulant matrices formed from the entries of
  `T_{n,r}([C_{n,r}]^k)`;
- **Remarks 4.2** connecting `rCirculant n r c` to evaluation of `circulantPoly c` at
  `rCirculantShift n r` (`rCirculant_eq_aeval_circulantPoly`,
  `rCirculant_pow_eq_aeval_circulantPoly_pow`, `rCirculant_one_eq_transpose_circulant`) and
  exhibiting the geometric progression `r^m` along each strip;
- **Example 4.3** (`example4_3_mat_pow_three`) computing `[C]^3` and `C^3` for
  `C = circ_{5,-1}(5, 4, 3, 2, 1)` over `ℤ`;
- **Example 4.4** (`semicirculantPowEntry_twoStripVec`, `strip_rCirculant_twoStripVec_pow`,
  `strip_rCirculant_one_sub_one_pow`) deriving closed-form binomial strip formulas for two-strip
  `r`-circulant matrices `circ_{n,r}(0, ..., 0, a, 0, ..., 0, b, 0, ..., 0)`.

## Main declarations

- `semicirculantPowEntry_eq_unit_inv_mul_sum`: unit-ring inverse form of the Section 1
  differential recurrence.
- `rCirculantExtSeq`, `rCirculantHadamardEntry`,
  `hadamardFloorPow_infSemicirculant_rCirculantExtSeq_pow`,
  `semicirculantPowEntry_rCirculantExtSeq_eq_zero_of_lt`,
  `rCirculantSeq_hadamardEntry_eq_zero_of_lt`: associated infinite semicirculant sequence,
  Hadamard floor-power entries, and tail vanishing.
- `multinomialWeightSet`, `fengJiangSet`, `semicirculantPowEntry_rCirculantExtSeq_eq_sum`,
  `sum_fengJiangSet_eq_sum_range_multinomialWeightSet`, `strip_rCirculant_pow_eq_sum_fengJiangSet`,
  `strip_rCirculant_pow_eq_sum`, `strip_rCirculant_pow_eq_sum_hadamard`: multinomial weight
  decomposition and strip formulas for `C_{n,r}^k`.
- `rCirculant_pow_eq_sum_range`, `rCirculant_pow_eq_sum_range_rCirculant`,
  `rCirculant_pow_eq_finsum`, `rCirculant_pow_eq_finsum_rCirculant`,
  `rCirculant_pow_eq_finsum_of_hadamardFloorPow`: main `r`-circulant power theorem.
- `circulantPoly`, `circulantPoly_def`, `rCirculant_eq_aeval_circulantPoly`,
  `rCirculant_pow_eq_aeval_circulantPoly_pow`, `rCirculant_one_eq_transpose_circulant`:
  representer polynomial evaluation and `Matrix.circulant` transpose bridge.
- `example4_3_vec`, `example4_3_seq`, `example4_3_entry_zero`, `example4_3_entry_one`,
  `example4_3_entry_two`, `example4_3_entry_three`, `example4_3_entry_succ_of_ge`,
  `example4_3_pow_three_entries`, `example4_3_pow_three_vanish`,
  `example4_3_mat_pow_three_strips`, `example4_3_mat_pow_three`: worked example over `ℤ`.
- `twoStripVec`, `twoStripPowEntry`, `twoStripPowEntry_eq_pow_mul_choose`,
  `twoStripPowEntry_eq_zero_of_mul_lt`, `semicirculantPowEntry_twoStripVec`,
  `strip_rCirculant_twoStripVec_pow`, `strip_rCirculant_one_sub_one_pow`: two-strip
  `r`-circulant power formulas.

## Source correspondence

- `main.tex` (`arXiv:2006.15048v1`):
  - Section 1 (lines 125–130, Eq. (1.2)): Feng–Jiang modular constraints (`fengJiangSet`).
  - Section 1 (lines 155–161): unit-ring differential recurrence
    (`semicirculantPowEntry_eq_unit_inv_mul_sum`).
  - Section 1 (lines 172–192) & Section 4 (lines 575–632): Theorem 4.1
    (`rCirculant_pow_eq_sum_range`, `rCirculant_pow_eq_finsum`,
    `rCirculant_pow_eq_finsum_of_hadamardFloorPow`) and strip formulas
    (`strip_rCirculant_pow_eq_sum`, `strip_rCirculant_pow_eq_sum_hadamard`).
  - Section 4 (lines 633–647): Remarks 4.2(1)–(2) (`rCirculant_eq_aeval_circulantPoly`,
    `rCirculant_pow_eq_aeval_circulantPoly_pow`).
  - Section 4 (lines 649–687): Example 4.3 (`example4_3_mat_pow_three_strips`,
    `example4_3_mat_pow_three`).
  - Section 4 (lines 688–706, Eqs. (4.2)–(4.4)): Example 4.4
    (`semicirculantPowEntry_twoStripVec`, `strip_rCirculant_twoStripVec_pow`,
    `strip_rCirculant_one_sub_one_pow`).
-/

@[expose] public section

namespace Papers.arxiv_2006_15048

section UnitDifferentialRecurrence

variable {R : Type*} [CommRing R]

/-- Unit-ring inverse form of the Section 1 differential recurrence: when both `(m : R)` and
`a 0` are units in `R`, `a_m^(k)` equals `(m * a 0)⁻¹` times
`∑ i ∈ Icc 1 m, ((i * k - m + i : ℤ) : R) * a i * a_{m-i}^(k)`. -/
theorem semicirculantPowEntry_eq_unit_inv_mul_sum (a : ℕ → R) {m : ℕ}
    (hm : IsUnit (m : R)) (ha : IsUnit (a 0)) (k : ℕ) :
    semicirculantPowEntry a m k =
      (((hm.unit * ha.unit)⁻¹ : Rˣ) : R) *
        ∑ i ∈ Finset.Icc 1 m,
          ((i * k - m + i : ℤ) : R) * a i * semicirculantPowEntry a (m - i) k := by
  have hcle := natCast_mul_semicirculantPowEntry_eq_sum a m k
  have hunit : ((hm.unit * ha.unit : Rˣ) : R) = (m : R) * a 0 := by
    rw [Units.val_mul, hm.unit_spec, ha.unit_spec]
  rw [← hunit] at hcle
  calc
    semicirculantPowEntry a m k
      = 1 * semicirculantPowEntry a m k := (one_mul _).symm
    _ = (((hm.unit * ha.unit)⁻¹ * (hm.unit * ha.unit) : Rˣ) : R) *
          semicirculantPowEntry a m k := by rw [inv_mul_cancel, Units.val_one]
    _ = (((hm.unit * ha.unit)⁻¹ : Rˣ) : R) *
          (((hm.unit * ha.unit : Rˣ) : R) * semicirculantPowEntry a m k) := by
        rw [Units.val_mul, mul_assoc]
    _ = (((hm.unit * ha.unit)⁻¹ : Rˣ) : R) *
          ∑ i ∈ Finset.Icc 1 m,
            ((i * k - m + i : ℤ) : R) * a i * semicirculantPowEntry a (m - i) k := by
        rw [hcle]

end UnitDifferentialRecurrence

section AssociatedInfiniteSemicirculant

variable {R : Type*}

/-- Zero-padded infinite sequence `[c_0, ..., c_{n-1}, 0, 0, ...]` associated with a finite
vector `c : Fin n → R`. -/
def rCirculantExtSeq [Zero R] (n : ℕ) (c : Fin n → R) (m : ℕ) : R :=
  if h : m < n then c ⟨m, h⟩ else 0

/-- Definitional unfolding of `rCirculantExtSeq`. -/
lemma rCirculantExtSeq_def [Zero R] (n : ℕ) (c : Fin n → R) (m : ℕ) :
    rCirculantExtSeq n c m = if h : m < n then c ⟨m, h⟩ else 0 :=
  rfl

@[simp, grind =]
lemma rCirculantExtSeq_apply [Zero R] (n : ℕ) (c : Fin n → R) (m : ℕ) :
    rCirculantExtSeq n c m = if h : m < n then c ⟨m, h⟩ else 0 :=
  rfl

/-- Evaluation of `rCirculantExtSeq n c` at an index `m < n`. -/
lemma rCirculantExtSeq_of_lt [Zero R] {n m : ℕ} (c : Fin n → R) (h : m < n) :
    rCirculantExtSeq n c m = c ⟨m, h⟩ :=
  dite_eq_left h

/-- Vanishing of `rCirculantExtSeq n c` at an index `n ≤ m`. -/
lemma rCirculantExtSeq_of_ge [Zero R] {n m : ℕ} (c : Fin n → R) (h : n ≤ m) :
    rCirculantExtSeq n c m = 0 :=
  dite_eq_right (Nat.not_lt.mpr h)

/-- Restricting `rCirculantSeq n r (rCirculantExtSeq n c)` recovers `rCirculant n r c`. -/
@[simp]
theorem rCirculantSeq_rCirculantExtSeq [Mul R] [Zero R] (n : ℕ) (r : R) (c : Fin n → R) :
    rCirculantSeq n r (rCirculantExtSeq n c) = rCirculant n r c := by
  ext i j
  rw [rCirculantSeq_apply, rCirculant_apply]
  split_ifs with hij
  · rw [rCirculantExtSeq_of_lt c (by omega)]
  · rw [rCirculantExtSeq_of_lt c (by omega)]

/-- The `m`-th first-row entry of `T_{n,r}([C_{n,r}]^k)`, namely
`r ^ (m / n) * semicirculantPowEntry (rCirculantExtSeq n c) m k`. -/
def rCirculantHadamardEntry [CommRing R] (n : ℕ) (r : R) (c : Fin n → R) (m k : ℕ) : R :=
  r ^ (m / n) * semicirculantPowEntry (rCirculantExtSeq n c) m k

/-- Definitional unfolding of `rCirculantHadamardEntry`. -/
lemma rCirculantHadamardEntry_def [CommRing R] (n : ℕ) (r : R) (c : Fin n → R) (m k : ℕ) :
    rCirculantHadamardEntry n r c m k =
      r ^ (m / n) * semicirculantPowEntry (rCirculantExtSeq n c) m k :=
  rfl

@[simp, grind =]
lemma rCirculantHadamardEntry_apply [CommRing R] (n : ℕ) (r : R) (c : Fin n → R) (m k : ℕ) :
    rCirculantHadamardEntry n r c m k =
      r ^ (m / n) * semicirculantPowEntry (rCirculantExtSeq n c) m k :=
  rfl

/-- Applying `hadamardFloorPow n r` to `[C_{n,r}]^k` yields the infinite semicirculant matrix
generated by `rCirculantHadamardEntry n r c · k`. -/
theorem hadamardFloorPow_infSemicirculant_rCirculantExtSeq_pow [CommRing R]
    (n k : ℕ) (r : R) (c : Fin n → R) :
    hadamardFloorPow n r ((infSemicirculant (rCirculantExtSeq n c)) ^ k) =
      infSemicirculant (fun m ↦ rCirculantHadamardEntry n r c m k) := by
  rw [infSemicirculant_pow_eq, hadamardFloorPow_infSemicirculant]
  rfl

/-- The `(0, m)` entry of `T_{n,r}([C_{n,r}]^k)` equals `rCirculantHadamardEntry n r c m k`. -/
theorem hadamardFloorPow_infSemicirculant_rCirculantExtSeq_pow_apply [CommRing R]
    (n k m : ℕ) (r : R) (c : Fin n → R) :
    hadamardFloorPow n r ((infSemicirculant (rCirculantExtSeq n c)) ^ k) 0 m =
      rCirculantHadamardEntry n r c m k := by
  rw [hadamardFloorPow_infSemicirculant_rCirculantExtSeq_pow, infSemicirculant_apply]
  simp

/-- When `0 < n`, the `m`-th entry of `[C_{n,r}]^k` vanishes for all `m > k * (n - 1)`. -/
theorem semicirculantPowEntry_rCirculantExtSeq_eq_zero_of_lt [CommRing R]
    {n k m : ℕ} (hn : 0 < n) (c : Fin n → R) (h : k * (n - 1) < m) :
    semicirculantPowEntry (rCirculantExtSeq n c) m k = 0 := by
  refine semicirculantPowEntry_eq_zero_of_mul_lt (rCirculantExtSeq n c) (n - 1) ?_ h
  intro j hj
  exact rCirculantExtSeq_of_ge c (by omega)

/-- When `0 < n`, `rCirculantHadamardEntry n r c m k` vanishes for all `m > k * (n - 1)`. -/
theorem rCirculantHadamardEntry_eq_zero_of_lt [CommRing R]
    {n k m : ℕ} (hn : 0 < n) (r : R) (c : Fin n → R) (h : k * (n - 1) < m) :
    rCirculantHadamardEntry n r c m k = 0 := by
  rw [rCirculantHadamardEntry_apply,
    semicirculantPowEntry_rCirculantExtSeq_eq_zero_of_lt hn c h, mul_zero]

/-- For every `m > k`, the `m`-th `n × n` `r`-circulant block of `T_{n,r}([C_{n,r}]^k)` is
zero. -/
theorem rCirculantSeq_hadamardEntry_eq_zero_of_lt [CommRing R]
    (n : ℕ) {k m : ℕ} (hm : k < m) (r : R) (c : Fin n → R) :
    rCirculantSeq n r (fun j ↦ rCirculantHadamardEntry n r c (n * m + j) k) = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · ext i
    exact i.elim0
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    refine rCirculantSeq_eq_zero_of_forall_eq_zero n r fun j hj ↦ ?_
    refine rCirculantHadamardEntry_eq_zero_of_lt hn r c ?_
    have hmul1 : k * (n - 1) ≤ k * n := Nat.mul_le_mul_left k (Nat.sub_le n 1)
    have hmul2 : k * n + n ≤ m * n := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right n hm
    rw [mul_comm n m]
    omega

/-- Block `rCirculant` form of `rCirculantSeq_hadamardEntry_eq_zero_of_lt` for `m > k`. -/
theorem rCirculant_hadamardEntry_eq_zero_of_lt [CommRing R]
    (n : ℕ) {k m : ℕ} (hm : k < m) (r : R) (c : Fin n → R) :
    rCirculant n r (fun j : Fin n ↦ rCirculantHadamardEntry n r c (n * m + j.val) k) = 0 :=
  rCirculantSeq_hadamardEntry_eq_zero_of_lt n hm r c

end AssociatedInfiniteSemicirculant

section MultinomialPartitionAndStrips

variable {R : Type*} [CommRing R]

/-- The finite set of `n`-tuples `τ : Fin n → ℕ` with `∑ j, τ j = k` and
`∑ j, (j : ℕ) * τ j = s`. -/
def multinomialWeightSet (n k s : ℕ) : Finset (Fin n → ℕ) :=
  (Finset.piAntidiag Finset.univ k).filter (fun τ ↦ ∑ j : Fin n, (j : ℕ) * τ j = s)

/-- Definitional unfolding of `multinomialWeightSet`. -/
lemma multinomialWeightSet_def (n k s : ℕ) :
    multinomialWeightSet n k s =
      (Finset.piAntidiag Finset.univ k).filter (fun τ ↦ ∑ j : Fin n, (j : ℕ) * τ j = s) :=
  rfl

@[simp, grind =]
lemma mem_multinomialWeightSet {n k s : ℕ} {τ : Fin n → ℕ} :
    τ ∈ multinomialWeightSet n k s ↔
      (∑ j : Fin n, τ j = k ∧ ∑ j : Fin n, (j : ℕ) * τ j = s) := by
  simp [multinomialWeightSet]

/-- The Feng–Jiang constrained tuple set: all `n`-tuples `τ : Fin n → ℕ` with `∑ j, τ j = k`
and `(∑ j, (j : ℕ) * τ j) % n = p`. -/
def fengJiangSet (n k p : ℕ) : Finset (Fin n → ℕ) :=
  (Finset.piAntidiag Finset.univ k).filter (fun τ ↦ (∑ j : Fin n, (j : ℕ) * τ j) % n = p)

/-- Definitional unfolding of `fengJiangSet`. -/
lemma fengJiangSet_def (n k p : ℕ) :
    fengJiangSet n k p =
      (Finset.piAntidiag Finset.univ k).filter
        (fun τ ↦ (∑ j : Fin n, (j : ℕ) * τ j) % n = p) :=
  rfl

@[simp, grind =]
lemma mem_fengJiangSet {n k p : ℕ} {τ : Fin n → ℕ} :
    τ ∈ fengJiangSet n k p ↔
      (∑ j : Fin n, τ j = k ∧ (∑ j : Fin n, (j : ℕ) * τ j) % n = p) := by
  simp [fengJiangSet]

private lemma powerSeries_coeff_C_mul_X_pow (a : R) (d m : ℕ) :
    PowerSeries.coeff m (PowerSeries.C a * PowerSeries.X ^ d) = if m = d then a else 0 := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  by_cases h : m = d <;> simp [h]

private lemma powerSeries_mk_rCirculantExtSeq (n : ℕ) (c : Fin n → R) :
    PowerSeries.mk (rCirculantExtSeq n c) =
      ∑ j : Fin n, PowerSeries.C (c j) * PowerSeries.X ^ (j : ℕ) := by
  ext m
  have hsum :
      PowerSeries.coeff m (∑ j : Fin n, PowerSeries.C (c j) * PowerSeries.X ^ (j : ℕ)) =
        ∑ j : Fin n, PowerSeries.coeff m (PowerSeries.C (c j) * PowerSeries.X ^ (j : ℕ)) :=
    map_sum (PowerSeries.coeff m) _ _
  rw [PowerSeries.coeff_mk, hsum]
  simp_rw [powerSeries_coeff_C_mul_X_pow]
  by_cases hm : m < n
  · rw [rCirculantExtSeq_of_lt c hm, Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro j _ hj
      have hne : m ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · rw [rCirculantExtSeq_of_ge c (Nat.le_of_not_lt hm)]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h
    · exact False.elim (hm (h ▸ j.isLt))
    · rfl

/-- Multinomial expansion for the `(0, s)` entry of `[C_{n,r}]^k`:
`semicirculantPowEntry (rCirculantExtSeq n c) s k` equals the sum of
`(Nat.multinomial univ τ : R) * ∏ j, c j ^ τ j` over `τ ∈ multinomialWeightSet n k s`. -/
theorem semicirculantPowEntry_rCirculantExtSeq_eq_sum (n s k : ℕ) (c : Fin n → R) :
    semicirculantPowEntry (rCirculantExtSeq n c) s k =
      ∑ τ ∈ multinomialWeightSet n k s,
        (Nat.multinomial Finset.univ τ : R) * ∏ j : Fin n, c j ^ τ j := by
  have hpow := infSemicirculant_pow_eq (rCirculantExtSeq n c) k
  have heq : (infSemicirculant (rCirculantExtSeq n c) : ColFinite ℕ R) =
      (powerSeriesEquivInfSemicirculant R (PowerSeries.mk (rCirculantExtSeq n c)) :
        ColFinite ℕ R) := by
    rw [powerSeriesEquivInfSemicirculant_apply]
    congr 1
    ext m
    simp
  have hps :
      (powerSeriesEquivInfSemicirculant R ((PowerSeries.mk (rCirculantExtSeq n c)) ^ k) :
        ColFinite ℕ R) =
      infSemicirculant (fun m ↦ semicirculantPowEntry (rCirculantExtSeq n c) m k) := by
    rw [map_pow, Subring.coe_pow, ← heq, hpow]
  rw [powerSeriesEquivInfSemicirculant_apply] at hps
  have hs := congrFun (infSemicirculant_injective hps) s
  rw [← hs, powerSeries_mk_rCirculantExtSeq,
    Finset.sum_pow_eq_sum_piAntidiag Finset.univ
      (fun j : Fin n ↦ PowerSeries.C (c j) * PowerSeries.X ^ (j : ℕ)) k]
  have hterm : ∀ τ : Fin n → ℕ,
      (Nat.multinomial Finset.univ τ : PowerSeries R) *
          ∏ j : Fin n, (PowerSeries.C (c j) * PowerSeries.X ^ (j : ℕ)) ^ τ j =
        PowerSeries.C ((Nat.multinomial Finset.univ τ : R) * ∏ j : Fin n, c j ^ τ j) *
          PowerSeries.X ^ (∑ j : Fin n, (j : ℕ) * τ j) := by
    intro τ
    have hprod :
        ∏ j : Fin n, (PowerSeries.C (c j) * PowerSeries.X ^ (j : ℕ)) ^ τ j =
          PowerSeries.C (∏ j : Fin n, c j ^ τ j) *
            PowerSeries.X ^ (∑ j : Fin n, (j : ℕ) * τ j) := by
      simp_rw [mul_pow, ← map_pow, ← pow_mul]
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
    rw [hprod, ← map_natCast (PowerSeries.C (R := R)), ← mul_assoc, ← map_mul]
  simp_rw [hterm, map_sum (PowerSeries.coeff s), powerSeries_coeff_C_mul_X_pow]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext τ
  simp [multinomialWeightSet, eq_comm]

/-- Partitioning a sum over the Feng–Jiang constrained set `fengJiangSet n k p.val` into fixed
weight slices `multinomialWeightSet n k (p.val + n * m)` for `m ∈ Finset.range (k + 1)`. -/
theorem sum_fengJiangSet_eq_sum_range_multinomialWeightSet {M : Type*} [AddCommMonoid M]
    (n k : ℕ) [NeZero n] (p : Fin n) (f : (Fin n → ℕ) → M) :
    ∑ τ ∈ fengJiangSet n k p.val, f τ =
      ∑ m ∈ Finset.range (k + 1), ∑ τ ∈ multinomialWeightSet n k (p.val + n * m), f τ := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hp : p.val < n := p.isLt
  have hpart : fengJiangSet n k p.val =
      (Finset.range (k + 1)).biUnion (fun m ↦ multinomialWeightSet n k (p.val + n * m)) := by
    ext τ
    rw [Finset.mem_biUnion, mem_fengJiangSet]
    constructor
    · rintro ⟨hsum, hmod⟩
      let S : ℕ := ∑ j : Fin n, (j : ℕ) * τ j
      have hSle : S ≤ (n - 1) * k := by
        calc
          S ≤ ∑ j : Fin n, (n - 1) * τ j := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hj : (j : ℕ) ≤ n - 1 := Nat.le_pred_of_lt j.isLt
            exact Nat.mul_le_mul_right (τ j) hj
          _ = (n - 1) * ∑ j : Fin n, τ j := (Finset.mul_sum Finset.univ τ (n - 1)).symm
          _ = (n - 1) * k := by rw [hsum]
      have hSlt : S < n * (k + 1) := by
        have hmul : (n - 1) * k < n * (k + 1) := by
          have h1 : (n - 1) * k ≤ n * k := Nat.mul_le_mul_right k (Nat.sub_le n 1)
          have h2 : n * k < n * k + n := Nat.lt_add_of_pos_right hn
          rw [Nat.mul_succ]
          omega
        exact lt_of_le_of_lt hSle hmul
      refine ⟨S / n, Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hSlt), ?_⟩
      rw [mem_multinomialWeightSet]
      refine ⟨hsum, ?_⟩
      have hdiv := Nat.mod_add_div S n
      change S % n + n * (S / n) = S at hdiv
      rw [← hmod, hdiv]
    · rintro ⟨m, _, hτ⟩
      rw [mem_multinomialWeightSet] at hτ
      refine ⟨hτ.1, ?_⟩
      rw [hτ.2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
  have hdisj : Set.PairwiseDisjoint (Finset.range (k + 1) : Set ℕ)
      (fun m ↦ multinomialWeightSet n k (p.val + n * m)) := by
    intro m₁ _ m₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro τ h1 h2
    rw [mem_multinomialWeightSet] at h1 h2
    have heq : p.val + n * m₁ = p.val + n * m₂ := h1.2.symm.trans h2.2
    have hmul : n * m₁ = n * m₂ := Nat.add_left_cancel heq
    exact hne (Nat.mul_left_cancel hn hmul)
  rw [hpart, Finset.sum_biUnion hdisj]

/-- The representer polynomial `∑ j : Fin n, C (a j) * X ^ (j : ℕ)` associated to a vector
`a : Fin n → S` over a semiring `S`. -/
noncomputable def circulantPoly {S : Type*} [Semiring S] {n : ℕ} (a : Fin n → S) : Polynomial S :=
  ∑ j : Fin n, Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)

/-- Definitional unfolding of `circulantPoly`. -/
theorem circulantPoly_def {S : Type*} [Semiring S] {n : ℕ} (a : Fin n → S) :
    circulantPoly a = ∑ j : Fin n, Polynomial.C (a j) * Polynomial.X ^ (j : ℕ) :=
  rfl

/-- **Remark 4.2 (part 1a)**: Over any commutative semiring, `rCirculant n r c` equals the
evaluation of `circulantPoly c` at the basic `r`-circulant shift matrix
`rCirculantShift n r`. -/
theorem rCirculant_eq_aeval_circulantPoly {S : Type*} [CommSemiring S]
    (n : ℕ) (r : S) (c : Fin n → S) :
    rCirculant n r c = Polynomial.aeval (rCirculantShift n r) (circulantPoly c) := by
  rw [rCirculant_eq_sum_shift_pow, circulantPoly_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mul, one_mul]

/-- **Remark 4.2 (part 1b)**: For every `k : ℕ`, `(rCirculant n r c) ^ k` equals the
evaluation of `(circulantPoly c) ^ k` at `rCirculantShift n r`. -/
theorem rCirculant_pow_eq_aeval_circulantPoly_pow {S : Type*} [CommSemiring S]
    (n k : ℕ) (r : S) (c : Fin n → S) :
    (rCirculant n r c) ^ k =
      Polynomial.aeval (rCirculantShift n r) ((circulantPoly c) ^ k) := by
  rw [rCirculant_eq_aeval_circulantPoly, map_pow]

/-- Bridge to Mathlib's `Matrix.circulant`: `rCirculant n 1 c = (Matrix.circulant c)ᵀ`. -/
theorem rCirculant_one_eq_transpose_circulant {S : Type*} [MulOneClass S] (n : ℕ) (c : Fin n → S) :
    rCirculant n 1 c = Matrix.transpose (Matrix.circulant c) := by
  rw [← circulantMat_def, circulantMat_eq_transpose_circulant]

private theorem rCirculant_pow_eq_sum_piAntidiag
    (n k : ℕ) (r : R) (c : Fin n → R) :
    (rCirculant n r c) ^ k =
      ∑ τ ∈ Finset.piAntidiag Finset.univ k,
        ((Nat.multinomial Finset.univ τ : R) * ∏ j : Fin n, c j ^ τ j) •
          (rCirculantShift n r) ^ (∑ j : Fin n, (j : ℕ) * τ j) := by
  rw [rCirculant_pow_eq_aeval_circulantPoly_pow, circulantPoly_def,
    Finset.sum_pow_eq_sum_piAntidiag Finset.univ
      (fun j : Fin n ↦ Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) k]
  have hterm : ∀ τ : Fin n → ℕ,
      (Nat.multinomial Finset.univ τ : Polynomial R) *
          ∏ j : Fin n, (Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) ^ τ j =
        Polynomial.C ((Nat.multinomial Finset.univ τ : R) * ∏ j : Fin n, c j ^ τ j) *
          Polynomial.X ^ (∑ j : Fin n, (j : ℕ) * τ j) := by
    intro τ
    have hprod :
        ∏ j : Fin n, (Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) ^ τ j =
          Polynomial.C (∏ j : Fin n, c j ^ τ j) *
            Polynomial.X ^ (∑ j : Fin n, (j : ℕ) * τ j) := by
      simp_rw [mul_pow, ← map_pow, ← pow_mul]
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
    rw [hprod, ← map_natCast (Polynomial.C (R := R)), ← mul_assoc, ← map_mul]
  simp_rw [hterm, map_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mul, one_mul]

/-- Strip formula for `(rCirculant n r c) ^ k` indexed by the Feng–Jiang set
`fengJiangSet n k p.val`. -/
theorem strip_rCirculant_pow_eq_sum_fengJiangSet
    (n k : ℕ) [NeZero n] (r : R) (c : Fin n → R) (p : Fin n) :
    strip ((rCirculant n r c) ^ k) p =
      ∑ τ ∈ fengJiangSet n k p.val,
        ((Nat.multinomial Finset.univ τ : R) * ∏ j : Fin n, c j ^ τ j) *
          r ^ ((∑ j : Fin n, (j : ℕ) * τ j) / n) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [rCirculant_pow_eq_sum_piAntidiag, strip_sum, Finset.sum_apply]
  have hterm : ∀ τ : Fin n → ℕ,
      strip
        (((Nat.multinomial Finset.univ τ : R) * ∏ j : Fin n, c j ^ τ j) •
          (rCirculantShift n r) ^ (∑ j : Fin n, (j : ℕ) * τ j)) p =
      if (∑ j : Fin n, (j : ℕ) * τ j) % n = p.val then
        ((Nat.multinomial Finset.univ τ : R) * ∏ j : Fin n, c j ^ τ j) *
          r ^ ((∑ j : Fin n, (j : ℕ) * τ j) / n)
      else 0 := by
    intro τ
    let S : ℕ := ∑ j : Fin n, (j : ℕ) * τ j
    change strip (((Nat.multinomial Finset.univ τ : R) * ∏ j : Fin n, c j ^ τ j) •
      (rCirculantShift n r) ^ S) p = _
    rw [strip_smul, rCirculantShift_pow_eq, strip_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hrem : S % n < n := Nat.mod_lt S hn
    have hstrip : strip ((rCirculantShift n r) ^ (S % n)) p =
        if S % n = p.val then 1 else 0 := by
      rw [strip_apply, rCirculantShift_pow_apply_of_lt hrem]
      dsimp only
      rw [zero_add]
      by_cases h : S % n = p.val
      · rw [ite_eq_left h.symm, ite_eq_left h]
      · have hne1 : p.val ≠ S % n := fun h' ↦ h h'.symm
        have hne2 : S % n ≠ n + p.val := by omega
        rw [ite_eq_right hne1, ite_eq_right hne2, ite_eq_right h]
    rw [hstrip]
    by_cases h : S % n = p.val
    · rw [ite_eq_left h, ite_eq_left h, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]
  rw [fengJiangSet_def, Finset.sum_filter]
  exact Finset.sum_congr rfl fun τ _ ↦ hterm τ

/-- **Remark 4.2 (part 2)**: For `[NeZero n]` and every `p : Fin n`, the `p`-th strip of
`(rCirculant n r c) ^ k` is `∑ m ∈ range (k + 1), a_{p + n * m}^(k) * r ^ m`, where `a_s^(k)`
is the `s`-th entry of `[C_{n,r}]^k` and the weights `r ^ m` form a geometric progression with
common ratio `r`. -/
theorem strip_rCirculant_pow_eq_sum
    (n k : ℕ) [NeZero n] (r : R) (c : Fin n → R) (p : Fin n) :
    strip ((rCirculant n r c) ^ k) p =
      ∑ m ∈ Finset.range (k + 1),
        semicirculantPowEntry (rCirculantExtSeq n c) (p.val + n * m) k * r ^ m := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [strip_rCirculant_pow_eq_sum_fengJiangSet,
    sum_fengJiangSet_eq_sum_range_multinomialWeightSet]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hdiv : ∀ τ ∈ multinomialWeightSet n k (p.val + n * m),
      (∑ j : Fin n, (j : ℕ) * τ j) / n = m := by
    intro τ hτ
    rw [mem_multinomialWeightSet] at hτ
    rw [hτ.2, add_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt p.isLt, add_zero]
  have hcongr :
      ∑ τ ∈ multinomialWeightSet n k (p.val + n * m),
        ((Nat.multinomial Finset.univ τ : R) * ∏ j : Fin n, c j ^ τ j) *
          r ^ ((∑ j : Fin n, (j : ℕ) * τ j) / n) =
      ∑ τ ∈ multinomialWeightSet n k (p.val + n * m),
        ((Nat.multinomial Finset.univ τ : R) * ∏ j : Fin n, c j ^ τ j) * r ^ m := by
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    rw [hdiv τ hτ]
  rw [hcongr, ← Finset.sum_mul, semicirculantPowEntry_rCirculantExtSeq_eq_sum]

/-- Strip formula for `(rCirculant n r c) ^ k` in terms of `rCirculantHadamardEntry`:
`strip ((rCirculant n r c) ^ k) p = ∑ m ∈ range (k + 1), b_{p + n * m}(k)`. -/
theorem strip_rCirculant_pow_eq_sum_hadamard
    (n k : ℕ) [NeZero n] (r : R) (c : Fin n → R) (p : Fin n) :
    strip ((rCirculant n r c) ^ k) p =
      ∑ m ∈ Finset.range (k + 1), rCirculantHadamardEntry n r c (p.val + n * m) k := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [strip_rCirculant_pow_eq_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hdiv : (p.val + n * m) / n = m := by
    rw [add_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt p.isLt, add_zero]
  rw [rCirculantHadamardEntry_apply, hdiv, mul_comm]

end MultinomialPartitionAndStrips

section MainTheorem

variable {R : Type*} [CommRing R]

/-- **Theorem 4.1 (finite block-sum form)**: For any `n, k : ℕ`, `r : R`, and `c : Fin n → R`,
`(rCirculant n r c) ^ k = ∑ m ∈ range (k + 1), rCirculantSeq n r (fun j ↦ b (n * m + j))`
where `b s = rCirculantHadamardEntry n r c s k` is the `(0, s)` entry of
`T_{n,r}([C_{n,r}]^k)`. -/
theorem rCirculant_pow_eq_sum_range (n k : ℕ) (r : R) (c : Fin n → R) :
    (rCirculant n r c) ^ k =
      ∑ m ∈ Finset.range (k + 1),
        rCirculantSeq n r (fun j ↦ rCirculantHadamardEntry n r c (n * m + j) k) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · ext i
    exact i.elim0
  · have hne : NeZero n := ⟨hn0⟩
    rw [rCirculant_pow_eq_rCirculant]
    simp_rw [rCirculantSeq_def, ← rCirculant_sum]
    congr 1
    ext p
    rw [strip_rCirculant_pow_eq_sum_hadamard, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [add_comm p.val (n * m)]

/-- **Theorem 4.1 (`rCirculant` block form)**: Finite sum over `m ∈ range (k + 1)` of
`rCirculant n r (fun j : Fin n ↦ rCirculantHadamardEntry n r c (n * m + j.val) k)`. -/
theorem rCirculant_pow_eq_sum_range_rCirculant (n k : ℕ) (r : R) (c : Fin n → R) :
    (rCirculant n r c) ^ k =
      ∑ m ∈ Finset.range (k + 1),
        rCirculant n r (fun j : Fin n ↦ rCirculantHadamardEntry n r c (n * m + j.val) k) :=
  rCirculant_pow_eq_sum_range n k r c

/-- **Theorem 4.1 (`finsum` series form)**:
`(rCirculant n r c) ^ k = ∑ᶠ m : ℕ, rCirculantSeq n r (fun j ↦ b (n * m + j))`,
where the infinite sum has finite support contained in `Finset.range (k + 1)`. -/
theorem rCirculant_pow_eq_finsum (n k : ℕ) (r : R) (c : Fin n → R) :
    (rCirculant n r c) ^ k =
      ∑ᶠ m : ℕ,
        rCirculantSeq n r (fun j ↦ rCirculantHadamardEntry n r c (n * m + j) k) := by
  rw [rCirculant_pow_eq_sum_range]
  symm
  refine finsum_eq_sum_of_support_subset _ fun m hm ↦ ?_
  rw [Function.mem_support] at hm
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hlt
  exact hm (rCirculantSeq_hadamardEntry_eq_zero_of_lt n (Nat.not_lt.mp hlt) r c)

/-- **Theorem 4.1 (`finsum` `rCirculant` form)**:
`(rCirculant n r c) ^ k =
∑ᶠ m : ℕ, rCirculant n r (fun j : Fin n ↦ rCirculantHadamardEntry n r c (n * m + j.val) k)`. -/
theorem rCirculant_pow_eq_finsum_rCirculant (n k : ℕ) (r : R) (c : Fin n → R) :
    (rCirculant n r c) ^ k =
      ∑ᶠ m : ℕ,
        rCirculant n r (fun j : Fin n ↦ rCirculantHadamardEntry n r c (n * m + j.val) k) :=
  rCirculant_pow_eq_finsum n k r c

/-- **Theorem 4.1 (explicit `T_{n,r}([C_{n,r}]^k)` operator statement)**:
If `b : ℕ → R` satisfies
`hadamardFloorPow n r ((infSemicirculant (rCirculantExtSeq n c)) ^ k) = infSemicirculant b`,
then `(rCirculant n r c) ^ k = ∑ᶠ m : ℕ, rCirculantSeq n r (fun j ↦ b (n * m + j))`. -/
theorem rCirculant_pow_eq_finsum_of_hadamardFloorPow (n k : ℕ) (r : R) (c : Fin n → R)
    {b : ℕ → R}
    (hb : hadamardFloorPow n r ((infSemicirculant (rCirculantExtSeq n c)) ^ k) =
      infSemicirculant b) :
    (rCirculant n r c) ^ k =
      ∑ᶠ m : ℕ, rCirculantSeq n r (fun j ↦ b (n * m + j)) := by
  have hbeq : b = fun m ↦ rCirculantHadamardEntry n r c m k := by
    rw [hadamardFloorPow_infSemicirculant_rCirculantExtSeq_pow] at hb
    exact (infSemicirculant_injective hb).symm
  subst hbeq
  exact rCirculant_pow_eq_finsum n k r c

end MainTheorem

section Example4_3

/-- First-row vector `(5, 4, 3, 2, 1)` over `ℤ` for Example 4.3. -/
def example4_3_vec : Fin 5 → ℤ := ![5, 4, 3, 2, 1]

/-- Associated infinite semicirculant sequence `[5, 4, 3, 2, 1, 0, 0, ...]` over `ℤ`
for Example 4.3. -/
def example4_3_seq : ℕ → ℤ := rCirculantExtSeq 5 example4_3_vec

@[simp]
lemma example4_3_seq_zero : example4_3_seq 0 = 5 := rfl

@[simp]
lemma example4_3_seq_one : example4_3_seq 1 = 4 := rfl

@[simp]
lemma example4_3_seq_two : example4_3_seq 2 = 3 := rfl

@[simp]
lemma example4_3_seq_three : example4_3_seq 3 = 2 := rfl

@[simp]
lemma example4_3_seq_four : example4_3_seq 4 = 1 := rfl

@[simp]
lemma example4_3_seq_add_five (m : ℕ) : example4_3_seq (m + 5) = 0 :=
  rCirculantExtSeq_of_ge example4_3_vec (by omega)

/-- Example 4.3 (`c_0^(k)`): `c_0^(k) = 5^k \binom{k}{0}` over `ℤ`. -/
theorem example4_3_entry_zero (k : ℕ) :
    semicirculantPowEntry example4_3_seq 0 k = (5 : ℤ) ^ k * (Nat.choose k 0 : ℤ) := by
  simp [semicirculantPowEntry_def]

/-- Example 4.3 (`c_1^(k)`): `c_1^(k) = 4 \cdot 5^{k-1} \binom{k}{1}` over `ℤ`. -/
theorem example4_3_entry_one (k : ℕ) :
    semicirculantPowEntry example4_3_seq 1 k =
      4 * (5 : ℤ) ^ (k - 1) * (Nat.choose k 1 : ℤ) := by
  rw [semicirculantPowEntry_pos example4_3_seq le_rfl k, Finset.Icc_self, Finset.sum_singleton,
    bellPolyCoeff_one example4_3_seq le_rfl, powChoose_def]
  simp [mul_assoc]

/-- Example 4.3 (`c_2^(k)`):
`c_2^(k) = 4^2 \cdot 5^{k-2} \binom{k}{2} + 3 \cdot 5^{k-1} \binom{k}{1}` over `ℤ`. -/
theorem example4_3_entry_two (k : ℕ) :
    semicirculantPowEntry example4_3_seq 2 k =
      4 ^ 2 * (5 : ℤ) ^ (k - 2) * (Nat.choose k 2 : ℤ) +
        3 * (5 : ℤ) ^ (k - 1) * (Nat.choose k 1 : ℤ) := by
  rw [semicirculantPowEntry_pos example4_3_seq (by decide) k]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide), bellPolyCoeff_one example4_3_seq (by decide),
    bellPolyCoeff_self example4_3_seq 2]
  simp only [example4_3_seq_zero, example4_3_seq_one, example4_3_seq_two, powChoose_def]
  ring

/-- Example 4.3 (`c_3^(k)`):
`c_3^(k) = 4 (4^2 \cdot 5^{k-3} \binom{k}{3} + 3 \cdot 5^{k-2} \binom{k}{2}) +
3 \cdot 4 \cdot 5^{k-2} \binom{k}{2} + 2 \cdot 5^{k-1} \binom{k}{1}` over `ℤ`. -/
theorem example4_3_entry_three (k : ℕ) :
    semicirculantPowEntry example4_3_seq 3 k =
      4 * (4 ^ 2 * (5 : ℤ) ^ (k - 3) * (Nat.choose k 3 : ℤ) +
        3 * (5 : ℤ) ^ (k - 2) * (Nat.choose k 2 : ℤ)) +
        3 * 4 * (5 : ℤ) ^ (k - 2) * (Nat.choose k 2 : ℤ) +
        2 * (5 : ℤ) ^ (k - 1) * (Nat.choose k 1 : ℤ) := by
  rw [semicirculantPowEntry_pos example4_3_seq (by decide) k]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hbell2 : bellPolyCoeff example4_3_seq 3 2 = 24 := by
    rw [bellPolyCoeff_succ_succ example4_3_seq le_rfl (by decide)]
    have hIcc12 : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc12, Finset.sum_pair (by decide), bellPolyCoeff_one example4_3_seq (by decide),
      bellPolyCoeff_one example4_3_seq le_rfl]
    decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    bellPolyCoeff_one example4_3_seq (by decide), hbell2,
    bellPolyCoeff_self example4_3_seq 3]
  simp only [example4_3_seq_zero, example4_3_seq_one, example4_3_seq_three, powChoose_def]
  ring

/-- Example 4.3 higher-index recurrence: for all `m ≥ 3` and `k : ℕ`,
`c_{m+1}^(k) = 4 \hat{c}_m^(k) + 3 \hat{c}_{m-1}^(k) + 2 \hat{c}_{m-2}^(k) + \hat{c}_{m-3}^(k)`.
-/
theorem example4_3_entry_succ_of_ge {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    semicirculantPowEntry example4_3_seq (m + 1) k =
      4 * semicirculantPowHat example4_3_seq m k +
        3 * semicirculantPowHat example4_3_seq (m - 1) k +
        2 * semicirculantPowHat example4_3_seq (m - 2) k +
        semicirculantPowHat example4_3_seq (m - 3) k := by
  rw [semicirculantPowEntry_succ]
  have hsub : Finset.range 4 ⊆ Finset.range (m + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · have hr4 : Finset.range 4 = {0, 1, 2, 3} := by decide
    rw [hr4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    simp only [Nat.sub_zero, zero_add, Nat.reduceAdd, example4_3_seq_one, example4_3_seq_two,
      example4_3_seq_three, example4_3_seq_four, one_mul]
    ring
  · intro i hi hnot
    rw [Finset.mem_range] at hi hnot
    have hi4 : 4 ≤ i := Nat.not_lt.mp hnot
    obtain ⟨d, hd⟩ : ∃ d, i + 1 = d + 5 := ⟨i - 4, by omega⟩
    rw [hd, example4_3_seq_add_five, zero_mul]

/-- Example 4.3 (`[C]^3` nonzero entries): for `s < 13`, the `(0, s)` entry of `[C]^3` matches
`[125, 300, 465, 574, 594, 504, 369, 234, 126, 56, 21, 6, 1]`. -/
theorem example4_3_pow_three_entries (s : ℕ) (hs : s < 13) :
    semicirculantPowEntry example4_3_seq s 3 =
      (![125, 300, 465, 574, 594, 504, 369, 234, 126, 56, 21, 6, 1] : Fin 13 → ℤ) ⟨s, hs⟩ := by
  let P : Polynomial ℤ :=
    5 + 4 * Polynomial.X + 3 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 4
  let Q : Polynomial ℤ :=
    125 + 300 * Polynomial.X + 465 * Polynomial.X ^ 2 + 574 * Polynomial.X ^ 3 +
      594 * Polynomial.X ^ 4 + 504 * Polynomial.X ^ 5 + 369 * Polynomial.X ^ 6 +
      234 * Polynomial.X ^ 7 + 126 * Polynomial.X ^ 8 + 56 * Polynomial.X ^ 9 +
      21 * Polynomial.X ^ 10 + 6 * Polynomial.X ^ 11 + Polynomial.X ^ 12
  have hmk : PowerSeries.mk example4_3_seq = (P : PowerSeries ℤ) := by
    ext m
    rw [PowerSeries.coeff_mk, Polynomial.coeff_coe]
    rcases lt_or_ge m 5 with hm5 | hm5
    · interval_cases m <;> simp [P, Polynomial.coeff_X]
    · change rCirculantExtSeq 5 example4_3_vec m = P.coeff m
      rw [rCirculantExtSeq_of_ge example4_3_vec hm5]
      have hdeg : P.natDegree ≤ 4 := by
        dsimp [P]
        compute_degree!
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hm5)).symm
  have hpow : (PowerSeries.mk example4_3_seq) ^ 3 = (Q : PowerSeries ℤ) := by
    rw [hmk, ← Polynomial.coe_pow]
    congr 1
    dsimp [P, Q]
    ring
  have hinf := infSemicirculant_pow_eq example4_3_seq 3
  have heq : (infSemicirculant example4_3_seq : ColFinite ℕ ℤ) =
      (powerSeriesEquivInfSemicirculant ℤ (PowerSeries.mk example4_3_seq) :
        ColFinite ℕ ℤ) := by
    rw [powerSeriesEquivInfSemicirculant_apply]
    congr 1
    ext m
    simp
  have hps :
      (powerSeriesEquivInfSemicirculant ℤ ((PowerSeries.mk example4_3_seq) ^ 3) :
        ColFinite ℕ ℤ) =
      infSemicirculant (fun m ↦ semicirculantPowEntry example4_3_seq m 3) := by
    rw [map_pow, Subring.coe_pow, ← heq, hinf]
  rw [hpow, powerSeriesEquivInfSemicirculant_apply] at hps
  have hs_eq := congrFun (infSemicirculant_injective hps) s
  rw [← hs_eq, Polynomial.coeff_coe]
  interval_cases s <;> simp [Q, Polynomial.coeff_X]

/-- Example 4.3 (`[C]^3` vanishing): for all `s ≥ 13`, the `(0, s)` entry of `[C]^3` is `0`. -/
theorem example4_3_pow_three_vanish {s : ℕ} (hs : 13 ≤ s) :
    semicirculantPowEntry example4_3_seq s 3 = 0 :=
  semicirculantPowEntry_rCirculantExtSeq_eq_zero_of_lt (by decide) example4_3_vec (by omega)

/-- Example 4.3 (`C^3` strips): for `C = circ_{5,-1}(5, 4, 3, 2, 1)`, the strips of `C^3` are
`(-358, -63, 232, 448, 538)`. -/
theorem example4_3_mat_pow_three_strips :
    strip ((rCirculant 5 (-1) example4_3_vec) ^ 3) = ![-358, -63, 232, 448, 538] := by
  ext p
  rw [strip_rCirculant_pow_eq_sum]
  change ∑ m ∈ Finset.range 4, semicirculantPowEntry example4_3_seq (p.val + 5 * m) 3 * (-1) ^ m = _
  have hr4 : Finset.range 4 = {0, 1, 2, 3} := by decide
  rw [hr4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  fin_cases p
  · simp only [zero_add, mul_zero, mul_one]
    rw [example4_3_pow_three_entries 0 (by decide), example4_3_pow_three_entries 5 (by decide),
      example4_3_pow_three_entries 10 (by decide), example4_3_pow_three_vanish (by decide)]
    decide
  · dsimp only
    rw [example4_3_pow_three_entries 1 (by decide), example4_3_pow_three_entries 6 (by decide),
      example4_3_pow_three_entries 11 (by decide), example4_3_pow_three_vanish (by decide)]
    decide
  · dsimp only
    rw [example4_3_pow_three_entries 2 (by decide), example4_3_pow_three_entries 7 (by decide),
      example4_3_pow_three_entries 12 (by decide), example4_3_pow_three_vanish (by decide)]
    decide
  · have hp3 : (⟨3, by decide⟩ : Fin 5).val = 3 := rfl
    rw [hp3, example4_3_pow_three_entries 3 (by decide),
      example4_3_pow_three_entries 8 (by decide), example4_3_pow_three_vanish (by decide),
      example4_3_pow_three_vanish (by decide)]
    decide
  · have hp4 : (⟨4, by decide⟩ : Fin 5).val = 4 := rfl
    rw [hp4, example4_3_pow_three_entries 4 (by decide),
      example4_3_pow_three_entries 9 (by decide), example4_3_pow_three_vanish (by decide),
      example4_3_pow_three_vanish (by decide)]
    decide

/-- Example 4.3 (`C^3` matrix identity):
`circ_{5,-1}(5, 4, 3, 2, 1)^3 = circ_{5,-1}(-358, -63, 232, 448, 538)`. -/
theorem example4_3_mat_pow_three :
    (rCirculant 5 (-1) example4_3_vec) ^ 3 =
      rCirculant 5 (-1) ![-358, -63, 232, 448, 538] := by
  rw [rCirculant_pow_eq_rCirculant, example4_3_mat_pow_three_strips]

end Example4_3

section Example4_4

variable {R : Type*} [CommRing R]

/-- First-row vector `(0, ..., 0, a, 0, ..., 0, b, 0, ..., 0)` with `a` at index `p` and `b`
at index `q` (`p < q < n`) for Example 4.4. -/
def twoStripVec (n p q : ℕ) (a b : R) : Fin n → R :=
  fun j ↦ if (j : ℕ) = p then a else if (j : ℕ) = q then b else 0

/-- Definitional unfolding of `twoStripVec`. -/
lemma twoStripVec_def (n p q : ℕ) (a b : R) :
    twoStripVec n p q a b =
      fun j : Fin n ↦ if (j : ℕ) = p then a else if (j : ℕ) = q then b else 0 :=
  rfl

@[simp, grind =]
lemma twoStripVec_apply (n p q : ℕ) (a b : R) (j : Fin n) :
    twoStripVec n p q a b j = if (j : ℕ) = p then a else if (j : ℕ) = q then b else 0 :=
  rfl

/-- Closed-form `(0, m)` entry formula for `[C_{n,r}]^k` when `C_{n,r}` has only two nonzero
strips `a` and `b` at indices `p < q`:
`powChoose a k ((m - k * p) / (q - p)) * b ^ ((m - k * p) / (q - p))` if `k * p ≤ m` and
`(q - p) ∣ (m - k * p)`, and `0` otherwise. -/
def twoStripPowEntry (p q : ℕ) (a b : R) (m k : ℕ) : R :=
  if k * p ≤ m ∧ (q - p) ∣ (m - k * p) then
    powChoose a k ((m - k * p) / (q - p)) * b ^ ((m - k * p) / (q - p))
  else 0

/-- Definitional unfolding of `twoStripPowEntry`. -/
lemma twoStripPowEntry_def (p q : ℕ) (a b : R) (m k : ℕ) :
    twoStripPowEntry p q a b m k =
      if k * p ≤ m ∧ (q - p) ∣ (m - k * p) then
        powChoose a k ((m - k * p) / (q - p)) * b ^ ((m - k * p) / (q - p))
      else 0 :=
  rfl

/-- Explicit binomial evaluation of `twoStripPowEntry` when `k * p ≤ m` and
`(q - p) ∣ (m - k * p)`. -/
theorem twoStripPowEntry_eq_pow_mul_choose {p q m k : ℕ} (hkp : k * p ≤ m)
    (hdvd : (q - p) ∣ (m - k * p)) (a b : R) :
    twoStripPowEntry p q a b m k =
      a ^ (k - (m - k * p) / (q - p)) * b ^ ((m - k * p) / (q - p)) *
        (Nat.choose k ((m - k * p) / (q - p)) : R) := by
  rw [twoStripPowEntry_def, ite_eq_left ⟨hkp, hdvd⟩, powChoose_def]
  ring

/-- Vanishing of `twoStripPowEntry` when `k * q < m` (with `p < q`). -/
theorem twoStripPowEntry_eq_zero_of_mul_lt {p q m k : ℕ} (hpq : p < q)
    (h : k * q < m) (a b : R) :
    twoStripPowEntry p q a b m k = 0 := by
  rw [twoStripPowEntry_def]
  split_ifs with hcond
  · have hklt : k < (m - k * p) / (q - p) := by
      by_contra hle
      have hsk : (m - k * p) / (q - p) ≤ k := Nat.not_lt.mp hle
      have hmul1 : ((m - k * p) / (q - p)) * (q - p) = m - k * p :=
        Nat.div_mul_cancel hcond.2
      have hmul2 : ((m - k * p) / (q - p)) * (q - p) ≤ k * (q - p) :=
        Nat.mul_le_mul_right (q - p) hsk
      have hmul3 : k * (q - p) = k * q - k * p := Nat.mul_sub_left_distrib k q p
      have hkpq : k * p ≤ k * q := Nat.mul_le_mul_left k (Nat.le_of_lt hpq)
      have hkp : k * p ≤ m := hcond.1
      omega
    rw [powChoose_of_lt hklt, zero_mul]
  · rfl

private lemma rCirculantExtSeq_twoStripVec {n p q : ℕ} (hpq : p < q) (hqn : q < n)
    (a b : R) (m : ℕ) :
    rCirculantExtSeq n (twoStripVec n p q a b) m =
      if m = p then a else if m = q then b else 0 := by
  by_cases hmn : m < n
  · rw [rCirculantExtSeq_of_lt _ hmn, twoStripVec_apply]
  · have hnp : m ≠ p := by omega
    have hnq : m ≠ q := by omega
    rw [rCirculantExtSeq_of_ge _ (Nat.le_of_not_lt hmn), ite_eq_right hnp, ite_eq_right hnq]

/-- **Example 4.4 (equation `(4.2)`)**: For `p < q < n`, the `(0, m)` entry of `[C_{n,r}]^k`
for `C_{n,r} = circ_{n,r}(0, ..., 0, a, 0, ..., 0, b, 0, ..., 0)` equals
`twoStripPowEntry p q a b m k`. -/
theorem semicirculantPowEntry_twoStripVec {n p q : ℕ} (hpq : p < q) (hqn : q < n)
    (a b : R) (m k : ℕ) :
    semicirculantPowEntry (rCirculantExtSeq n (twoStripVec n p q a b)) m k =
      twoStripPowEntry p q a b m k := by
  have hmk : PowerSeries.mk (rCirculantExtSeq n (twoStripVec n p q a b)) =
      PowerSeries.C a * PowerSeries.X ^ p + PowerSeries.C b * PowerSeries.X ^ q := by
    ext s
    rw [PowerSeries.coeff_mk, map_add, powerSeries_coeff_C_mul_X_pow,
      powerSeries_coeff_C_mul_X_pow, rCirculantExtSeq_twoStripVec hpq hqn a b s]
    by_cases hsp : s = p
    · have hsq : s ≠ q := by omega
      rw [ite_eq_left hsp, ite_eq_left hsp, ite_eq_right hsq, add_zero]
    · by_cases hsq : s = q
      · rw [ite_eq_right hsp, ite_eq_left hsq, ite_eq_right hsp, zero_add]
      · rw [ite_eq_right hsp, ite_eq_right hsq, ite_eq_right hsp, add_zero]
  have hpow := infSemicirculant_pow_eq (rCirculantExtSeq n (twoStripVec n p q a b)) k
  have heq :
      (infSemicirculant (rCirculantExtSeq n (twoStripVec n p q a b)) : ColFinite ℕ R) =
        (powerSeriesEquivInfSemicirculant R
          (PowerSeries.mk (rCirculantExtSeq n (twoStripVec n p q a b))) :
          ColFinite ℕ R) := by
    rw [powerSeriesEquivInfSemicirculant_apply]
    congr 1
    ext s
    simp
  have hps :
      (powerSeriesEquivInfSemicirculant R
          ((PowerSeries.mk (rCirculantExtSeq n (twoStripVec n p q a b))) ^ k) :
          ColFinite ℕ R) =
        infSemicirculant
          (fun s ↦ semicirculantPowEntry (rCirculantExtSeq n (twoStripVec n p q a b)) s k) := by
    rw [map_pow, Subring.coe_pow, ← heq, hpow]
  rw [powerSeriesEquivInfSemicirculant_apply] at hps
  have hm := congrFun (infSemicirculant_injective hps) m
  rw [← hm, hmk, add_comm (PowerSeries.C a * PowerSeries.X ^ p), add_pow,
    map_sum (PowerSeries.coeff m)]
  have hterm : ∀ s ∈ Finset.range (k + 1),
      PowerSeries.coeff m
        ((PowerSeries.C b * PowerSeries.X ^ q) ^ s *
          (PowerSeries.C a * PowerSeries.X ^ p) ^ (k - s) *
          (Nat.choose k s : PowerSeries R)) =
      if m = k * p + (q - p) * s then
        a ^ (k - s) * b ^ s * (Nat.choose k s : R)
      else 0 := by
    intro s hs
    rw [Finset.mem_range] at hs
    have hsk : s ≤ k := Nat.lt_succ_iff.mp hs
    have hpq' : p ≤ q := Nat.le_of_lt hpq
    have hexp : p * (k - s) + q * s = k * p + (q - p) * s := by
      zify [hsk, hpq']
      ring
    have hfac :
        (PowerSeries.C b * PowerSeries.X ^ q) ^ s *
            (PowerSeries.C a * PowerSeries.X ^ p) ^ (k - s) *
            (Nat.choose k s : PowerSeries R) =
          PowerSeries.C (a ^ (k - s) * b ^ s * (Nat.choose k s : R)) *
            PowerSeries.X ^ (k * p + (q - p) * s) := by
      rw [mul_pow, mul_pow, ← map_pow, ← map_pow, ← pow_mul, ← pow_mul,
        ← map_natCast (PowerSeries.C (R := R)), ← hexp, pow_add]
      simp only [map_mul]
      ring
    rw [hfac, powerSeries_coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm]
  rw [twoStripPowEntry_def]
  split_ifs with hcond
  · rcases hcond with ⟨hkp, hdvd⟩
    let s₀ : ℕ := (m - k * p) / (q - p)
    have hpos : 0 < q - p := Nat.sub_pos_of_lt hpq
    have hm_eq : m = k * p + (q - p) * s₀ := by
      have hmul : (q - p) * s₀ = m - k * p := Nat.mul_div_cancel' hdvd
      omega
    have hiff : ∀ s : ℕ, m = k * p + (q - p) * s ↔ s = s₀ := by
      intro s
      rw [hm_eq]
      constructor
      · intro h
        exact (Nat.mul_left_cancel hpos (Nat.add_left_cancel h)).symm
      · rintro rfl
        rfl
    rcases le_or_gt s₀ k with hs₀ | hs₀
    · rw [Finset.sum_eq_single s₀]
      · rw [ite_eq_left ((hiff s₀).mpr rfl), powChoose_def]
        ring
      · intro s _ hs
        rw [ite_eq_right (fun h ↦ hs ((hiff s).mp h))]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hs₀)))
    · rw [powChoose_of_lt hs₀, zero_mul]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      have hne : s ≠ s₀ := by omega
      rw [ite_eq_right (fun h ↦ hne ((hiff s).mp h))]
  · refine Finset.sum_eq_zero fun s _ ↦ ?_
    refine ite_eq_right fun hm_eq ↦ ?_
    apply hcond
    refine ⟨by omega, ⟨s, ?_⟩⟩
    omega

/-- **Example 4.4 (equation `(4.3)`)**: For `p < q < n`, the `i`-th strip of
`circ_{n,r}(0, ..., 0, a, 0, ..., 0, b, 0, ..., 0)^k` equals
`∑ m ∈ range (k + 1), twoStripPowEntry p q a b (i + n * m) k * r ^ m`. -/
theorem strip_rCirculant_twoStripVec_pow {n p q : ℕ} (hpq : p < q) (hqn : q < n)
    (k : ℕ) (r a b : R) (i : Fin n) :
    strip ((rCirculant n r (twoStripVec n p q a b)) ^ k) i =
      ∑ m ∈ Finset.range (k + 1), twoStripPowEntry p q a b (i.val + n * m) k * r ^ m := by
  have hne : NeZero n := ⟨by omega⟩
  rw [strip_rCirculant_pow_eq_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [semicirculantPowEntry_twoStripVec hpq hqn]

/-- Simplified form of `twoStripPowEntry 1 (n - 1) a b m k` matching equation `(4.4)`:
`if k ≤ m ∧ (n - 2) ∣ (m - k) then powChoose a k ((m - k) / (n - 2)) * b ^ ((m - k) / (n - 2))
else 0`. -/
theorem twoStripPowEntry_one_sub_one (n : ℕ) (a b : R) (m k : ℕ) :
    twoStripPowEntry 1 (n - 1) a b m k =
      if k ≤ m ∧ (n - 2) ∣ (m - k) then
        powChoose a k ((m - k) / (n - 2)) * b ^ ((m - k) / (n - 2))
      else 0 := by
  rw [twoStripPowEntry_def, mul_one, Nat.sub_sub]

/-- **Example 4.4 (equation `(4.4)`)**: Specialization `p = 1` and `q = n - 1` (for `3 ≤ n`),
giving the `i`-th strip of `circ_{n,r}(0, a, 0, ..., 0, b)^k`. -/
theorem strip_rCirculant_one_sub_one_pow {n : ℕ} (hn : 3 ≤ n)
    (k : ℕ) (r a b : R) (i : Fin n) :
    strip ((rCirculant n r (twoStripVec n 1 (n - 1) a b)) ^ k) i =
      ∑ m ∈ Finset.range (k + 1),
        (if k ≤ i.val + n * m ∧ (n - 2) ∣ (i.val + n * m - k) then
          powChoose a k ((i.val + n * m - k) / (n - 2)) *
            b ^ ((i.val + n * m - k) / (n - 2))
        else 0) * r ^ m := by
  rw [strip_rCirculant_twoStripVec_pow (by omega) (by omega)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [twoStripPowEntry_one_sub_one]

end Example4_4

end Papers.arxiv_2006_15048
