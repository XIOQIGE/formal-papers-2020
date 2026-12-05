module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rakesh Barai, Anuradha S. Garge, "Trace and
   discriminant criteria for a matrix to be a sum of sixth and eighth powers of matrices",
   arXiv:2012.13855, https://arxiv.org/abs/2012.13855. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_13855.SixthPower
public import Papers.arxiv_2012_13855.EighthPower

/-!
# Section 5 Discriminant Criteria and Main Theorem (`arXiv:2012.13855`)

This module formalizes Section 5 (Lemma  and the discriminant criteria for sums
of sixth and eighth powers of matrices over an order in an algebraic number field) together with
the summarizing Introduction main theorem of Rakesh Barai and Anuradha S. Garge, *Trace and
discriminant criteria for a matrix to be a sum of sixth and eighth powers of matrices*,
`arXiv:2012.13855`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_13855.order_prime_pow_mod_tfae`: Garge's three-way equivalence between
  surjectivity of the $p$-th power map modulo $p\mathcal{O}$, reducedness of
  $\mathcal{O}/p\mathcal{O}$, and $(p, \mathrm{disc}(\mathcal{O})) = 1$.
* `Papers.arxiv_2012_13855.forall_mem_powerSum_six_iff_isCoprime_discr`: for $n \ge 2$, every
  matrix in $M_n(\mathcal{O})$ is a sum of sixth powers if and only if
  $(6, \mathrm{disc}(\mathcal{O})) = 1$.
* `Papers.arxiv_2012_13855.forall_mem_powerSum_eight_iff_isCoprime_discr`: for $n \ge 2$, every
  matrix in $M_n(\mathcal{O})$ is a sum of eighth powers if and only if
  $(2, \mathrm{disc}(\mathcal{O})) = 1$.
* `Papers.arxiv_2012_13855.main_theorem_part_a`,
  `Papers.arxiv_2012_13855.main_theorem_part_b`, and
  `Papers.arxiv_2012_13855.main_theorem`: the Introduction main theorem combining the sixth- and
  eighth-power trace and discriminant criteria for $n \ge 2$.

## Source correspondence

From `main.tex`:

* Section 1, unlabelled Main Theorem (`main.tex:155-171`): `main_theorem_part_a`,
  `main_theorem_part_b`, `main_theorem`.
* Section 5, Lemma  (`main.tex:444-451`, Garge Theorem 3.2):
  `order_prime_pow_mod_tfae`.
* Section 5, unlabelled Sixth-Power Discriminant Theorem (`main.tex:457-472`):
  `forall_mem_powerSum_six_iff_isCoprime_discr`.
* Section 5, unlabelled Eighth-Power Discriminant Theorem (`main.tex:473-493`):
  `forall_mem_powerSum_eight_iff_isCoprime_discr` (with the explicit hypothesis $n \ge 2$).

## Formalization Notes

* The Section 5 eighth-power discriminant theorem (`main.tex:473-476`) omits the explicit bound
  $n \ge 2$ (which is present in the Introduction main theorem and Theorem );
  the statement fails at $n = 1$ over $\mathbb{Z}$, as witnessed by
  `Papers.arxiv_2012_13855.erratum_discr_eight_fin_one`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2012_13855

open Matrix TauCeti.GlobalNumberFields

section SectionFive

private lemma mem_powerSum_of_dvd {R : Type*} [CommRing R] {n a b : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (hdvd : a ∣ b)
    (hM : M ∈ Matrix.powerSumAddSubmonoid (Fin n) R b) :
    M ∈ Matrix.powerSumAddSubmonoid (Fin n) R a := by
  obtain ⟨c, rfl⟩ := hdvd
  rw [Matrix.mem_powerSumAddSubmonoid_iff] at hM ⊢
  obtain ⟨l, rfl⟩ := hM
  refine ⟨l.map (· ^ c), ?_⟩
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun A _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← pow_mul, mul_comm]

/-- **Garge's power-residue criterion for orders in number fields** (Section 5, Lemma
; `\cite{ag}`, Theorem 3.2): for an order `O` in an algebraic number field `K`
and a rational prime `p`, the following are equivalent:
1. every element of `O` is a `p`-th power modulo `p * O`;
2. for `x ∈ O`, `x ^ p ∈ p * O` implies `x ∈ p * O`;
3. `IsCoprime (p : ℤ) O.discr`. -/
theorem order_prime_pow_mod_tfae {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) {p : ℕ} (hp : Nat.Prime p) :
    [∀ x : O.toSubalgebra, ∃ y z : O.toSubalgebra, x = y ^ p + (p : O.toSubalgebra) * z,
     ∀ x : O.toSubalgebra, (∃ z : O.toSubalgebra, x ^ p = (p : O.toSubalgebra) * z) →
       ∃ w : O.toSubalgebra, x = (p : O.toSubalgebra) * w,
     IsCoprime (p : ℤ) O.discr].TFAE :=
  PaperLib.NumberFieldOrder.tfae_isCoprime_prime_discr O hp

/-- **Discriminant criterion for sums of sixth powers** (Section 5, first unlabelled theorem,
`main.tex:457-472`): for an order `O` in an algebraic number field `K` and `2 ≤ n`, every matrix
in `Matrix (Fin n) (Fin n) O.toSubalgebra` is a sum of sixth powers if and only if
`IsCoprime (6 : ℤ) O.discr`. -/
theorem forall_mem_powerSum_six_iff_isCoprime_discr {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) {n : ℕ} (hn : 2 ≤ n) :
    (∀ M : Matrix (Fin n) (Fin n) O.toSubalgebra,
        M ∈ Matrix.powerSumAddSubmonoid (Fin n) O.toSubalgebra 6) ↔
      IsCoprime (6 : ℤ) O.discr := by
  constructor
  · intro hall
    have hall2 : ∀ M : Matrix (Fin n) (Fin n) O.toSubalgebra,
        M ∈ Matrix.powerSumAddSubmonoid (Fin n) O.toSubalgebra 2 :=
      fun M ↦ mem_powerSum_of_dvd (by decide : 2 ∣ 6) (hall M)
    have hall3 : ∀ M : Matrix (Fin n) (Fin n) O.toSubalgebra,
        M ∈ Matrix.powerSumAddSubmonoid (Fin n) O.toSubalgebra 3 :=
      fun M ↦ mem_powerSum_of_dvd (by decide : 3 ∣ 6) (hall M)
    have hcop2 : IsCoprime (2 : ℤ) O.discr :=
      ((katre_garge_discr_criteria_23457 O hn).1 2 (by decide)).mp hall2
    have hcop3 : IsCoprime (3 : ℤ) O.discr :=
      ((katre_garge_discr_criteria_23457 O hn).1 3 (by decide)).mp hall3
    simpa only [show (2 : ℤ) * 3 = 6 by norm_num] using hcop2.mul_left hcop3
  · intro hcop M
    have hcop2 : IsCoprime (2 : ℤ) O.discr := by
      obtain ⟨u, v, huv⟩ := hcop
      exact ⟨3 * u, v, by linear_combination huv⟩
    have hcop3 : IsCoprime (3 : ℤ) O.discr := by
      obtain ⟨u, v, huv⟩ := hcop
      exact ⟨2 * u, v, by linear_combination huv⟩
    have hpow2 : ∀ r : O.toSubalgebra, ∃ a b : O.toSubalgebra, r = a ^ 2 + 2 * b := by
      have h : ∀ x : O.toSubalgebra, ∃ y z : O.toSubalgebra,
          x = y ^ 2 + ((2 : ℕ) : O.toSubalgebra) * z :=
        ((order_prime_pow_mod_tfae O Nat.prime_two).out 3 1).mp (by simpa using hcop2)
      simpa using h
    have hpow3 : ∀ r : O.toSubalgebra, ∃ a b : O.toSubalgebra, r = a ^ 3 + 3 * b := by
      have h : ∀ x : O.toSubalgebra, ∃ y z : O.toSubalgebra,
          x = y ^ 3 + ((3 : ℕ) : O.toSubalgebra) * z :=
        ((order_prime_pow_mod_tfae O Nat.prime_three).out 3 1).mp (by simpa using hcop3)
      simpa using h
    obtain ⟨x, y', htr⟩ := hpow3 M.trace
    obtain ⟨a, b', hx⟩ := hpow2 x
    obtain ⟨u, v', hy⟩ := hpow2 (-y')
    let b : O.toSubalgebra := -b'
    let v : O.toSubalgebra := -v'
    have htr_sub : M.trace = x ^ 3 - 3 * (-y') := by rw [htr]; ring
    have hx_sub : x = a ^ 2 - 2 * b := by dsimp [b]; rw [hx]; ring
    have hy_sub : -y' = u ^ 2 - 2 * v := by dsimp [v]; rw [hy]; ring
    refine mem_powerSumAddSubmonoid_six_of_mem_sixthTraceModSet hn M ?_
    rw [mk_mem_sixthTraceModSet_iff]
    refine ⟨a, b, u, -(a ^ 4 * b) + 2 * a ^ 2 * b ^ 2 - b ^ 3 - u ^ 2 + v, ?_⟩
    rw [htr_sub, hx_sub, hy_sub]
    ring

/-- **Discriminant criterion for sums of eighth powers** (Section 5, second unlabelled theorem,
`main.tex:473-493`, with the required hypothesis `2 ≤ n`; see `README.md#formalization-notes` for
`n = 1`): for an
order `O` in an algebraic number field `K` and `2 ≤ n`, every matrix in
`Matrix (Fin n) (Fin n) O.toSubalgebra` is a sum of eighth powers if and only if
`IsCoprime (2 : ℤ) O.discr`. -/
theorem forall_mem_powerSum_eight_iff_isCoprime_discr {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) {n : ℕ} (hn : 2 ≤ n) :
    (∀ M : Matrix (Fin n) (Fin n) O.toSubalgebra,
        M ∈ Matrix.powerSumAddSubmonoid (Fin n) O.toSubalgebra 8) ↔
      IsCoprime (2 : ℤ) O.discr := by
  constructor
  · intro hall
    have hall2 : ∀ M : Matrix (Fin n) (Fin n) O.toSubalgebra,
        M ∈ Matrix.powerSumAddSubmonoid (Fin n) O.toSubalgebra 2 :=
      fun M ↦ mem_powerSum_of_dvd (by decide : 2 ∣ 8) (hall M)
    exact ((katre_garge_discr_criteria_23457 O hn).1 2 (by decide)).mp hall2
  · intro hcop M
    have hpow2 : ∀ r : O.toSubalgebra, ∃ a b : O.toSubalgebra, r = a ^ 2 + 2 * b := by
      have h : ∀ x : O.toSubalgebra, ∃ y z : O.toSubalgebra,
          x = y ^ 2 + ((2 : ℕ) : O.toSubalgebra) * z :=
        ((order_prime_pow_mod_tfae O Nat.prime_two).out 3 1).mp (by simpa using hcop)
      simpa using h
    obtain ⟨l, m, hlm⟩ := hpow2 M.trace
    obtain ⟨l₀, l₁, hl⟩ := hpow2 l
    obtain ⟨m₀, m₁, hm⟩ := hpow2 m
    let n₀ : O.toSubalgebra := l₀ ^ 2 * l₁ + l₁ ^ 2 + m₁
    have htr4 : M.trace = l₀ ^ 4 + 2 * m₀ ^ 2 + 4 * n₀ := by
      dsimp [n₀]
      rw [hlm, hl, hm]
      ring
    obtain ⟨a₀, a₁, ha⟩ := hpow2 l₀
    obtain ⟨b₀, b₁, hb⟩ := hpow2 m₀
    obtain ⟨c₀, c₁, hc⟩ := hpow2 n₀
    refine (mem_powerSumAddSubmonoid_eight_iff hn M).mpr ?_
    rw [mk_mem_eighthTraceModSet_iff]
    refine ⟨a₀, b₀, c₀,
      a₀ ^ 6 * a₁ + 3 * a₀ ^ 4 * a₁ ^ 2 + 4 * a₀ ^ 2 * a₁ ^ 3 + 2 * a₁ ^ 4 +
        b₀ ^ 2 * b₁ + b₁ ^ 2 + c₁, ?_⟩
    rw [htr4, ha, hb, hc]
    ring

end SectionFive

section MainTheorem

/-- **Introduction Main Theorem, part (a)** (`main.tex:155-165`): for any commutative ring `R`,
integer `2 ≤ n`, and order `O` in an algebraic number field `K`:
1. `M : Matrix (Fin 2) (Fin 2) R` is a sum of sixth powers iff `M.trace (mod 6R) ∈ S`;
2. `M : Matrix (Fin n) (Fin n) R` is a sum of sixth powers if `M.trace (mod 6R) ∈ S`;
3. every matrix in `Matrix (Fin n) (Fin n) O.toSubalgebra` is a sum of sixth powers iff
   `IsCoprime (6 : ℤ) O.discr`. -/
theorem main_theorem_part_a {R : Type*} [CommRing R] {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) {n : ℕ} (hn : 2 ≤ n) :
    (∀ M : Matrix (Fin 2) (Fin 2) R,
      M ∈ Matrix.powerSumAddSubmonoid (Fin 2) R 6 ↔
        Ideal.Quotient.mk (Ideal.span {(6 : R)}) M.trace ∈ sixthTraceModSet R) ∧
    (∀ M : Matrix (Fin n) (Fin n) R,
      Ideal.Quotient.mk (Ideal.span {(6 : R)}) M.trace ∈ sixthTraceModSet R →
        M ∈ Matrix.powerSumAddSubmonoid (Fin n) R 6) ∧
    ((∀ M : Matrix (Fin n) (Fin n) O.toSubalgebra,
        M ∈ Matrix.powerSumAddSubmonoid (Fin n) O.toSubalgebra 6) ↔
      IsCoprime (6 : ℤ) O.discr) :=
  ⟨mem_powerSumAddSubmonoid_six_fin_two_iff,
   mem_powerSumAddSubmonoid_six_of_mem_sixthTraceModSet hn,
   forall_mem_powerSum_six_iff_isCoprime_discr O hn⟩

/-- **Introduction Main Theorem, part (b)** (`main.tex:155-156, 166-171`): for any commutative
ring `R`, integer `2 ≤ n`, and order `O` in an algebraic number field `K`:
1. `M : Matrix (Fin n) (Fin n) R` is a sum of eighth powers iff `M.trace (mod 8R) ∈ S₁`;
2. every matrix in `Matrix (Fin n) (Fin n) O.toSubalgebra` is a sum of eighth powers iff
   `IsCoprime (2 : ℤ) O.discr`. -/
theorem main_theorem_part_b {R : Type*} [CommRing R] {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) {n : ℕ} (hn : 2 ≤ n) :
    (∀ M : Matrix (Fin n) (Fin n) R,
      M ∈ Matrix.powerSumAddSubmonoid (Fin n) R 8 ↔
        Ideal.Quotient.mk (Ideal.span {(8 : R)}) M.trace ∈ eighthTraceModSet R) ∧
    ((∀ M : Matrix (Fin n) (Fin n) O.toSubalgebra,
        M ∈ Matrix.powerSumAddSubmonoid (Fin n) O.toSubalgebra 8) ↔
      IsCoprime (2 : ℤ) O.discr) :=
  ⟨mem_powerSumAddSubmonoid_eight_iff hn,
   forall_mem_powerSum_eight_iff_isCoprime_discr O hn⟩

/-- **Introduction Main Theorem** (`main.tex:155-171`), combining parts `(a)` and `(b)`. -/
theorem main_theorem {R : Type*} [CommRing R] {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) {n : ℕ} (hn : 2 ≤ n) :
    ((∀ M : Matrix (Fin 2) (Fin 2) R,
        M ∈ Matrix.powerSumAddSubmonoid (Fin 2) R 6 ↔
          Ideal.Quotient.mk (Ideal.span {(6 : R)}) M.trace ∈ sixthTraceModSet R) ∧
      (∀ M : Matrix (Fin n) (Fin n) R,
        Ideal.Quotient.mk (Ideal.span {(6 : R)}) M.trace ∈ sixthTraceModSet R →
          M ∈ Matrix.powerSumAddSubmonoid (Fin n) R 6) ∧
      ((∀ M : Matrix (Fin n) (Fin n) O.toSubalgebra,
          M ∈ Matrix.powerSumAddSubmonoid (Fin n) O.toSubalgebra 6) ↔
        IsCoprime (6 : ℤ) O.discr)) ∧
    ((∀ M : Matrix (Fin n) (Fin n) R,
        M ∈ Matrix.powerSumAddSubmonoid (Fin n) R 8 ↔
          Ideal.Quotient.mk (Ideal.span {(8 : R)}) M.trace ∈ eighthTraceModSet R) ∧
      ((∀ M : Matrix (Fin n) (Fin n) O.toSubalgebra,
          M ∈ Matrix.powerSumAddSubmonoid (Fin n) O.toSubalgebra 8) ↔
        IsCoprime (2 : ℤ) O.discr)) :=
  ⟨main_theorem_part_a O hn, main_theorem_part_b O hn⟩

end MainTheorem

end Papers.arxiv_2012_13855
