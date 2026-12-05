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

public import Papers.arxiv_2012_13855.Defs

/-!
# Section 4: Trace Criterion for a Matrix to be a Sum of Eighth Powers (`arXiv:2012.13855`)

This module formalizes Section 4 of Rakesh Barai and Anuradha S. Garge,
*Trace and discriminant criteria for a matrix to be a sum of sixth and eighth powers of matrices*,
`arXiv:2012.13855`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_13855.prop_powerps` and `Papers.arxiv_2012_13855.prop_powerps_explicit`:
  Richman's closure of the Witt ghost subring $W(p, s, R)$ under addition and subtraction.
* `Papers.arxiv_2012_13855.prop_traceps`, `Papers.arxiv_2012_13855.prop_traceps_explicit`,
  and `Papers.arxiv_2012_13855.trace_pow_eight_exists`: Richman's theorem that
  $\mathrm{Tr}(M^{p^s}) \in W(p, s, R)$ and its $p = 2, s = 3$ specialization.
* `Papers.arxiv_2012_13855.eighthTraceModSubgroup`: the eighth-power trace residue set
  $S_1 = \{x_0^8 + 2 x_1^4 + 4 x_2^2 \pmod{8R} : x_0, x_1, x_2 \in R\}$ bundled as an
  `AddSubgroup (R ⧸ Ideal.span {(8 : R)})`.
* `Papers.arxiv_2012_13855.four_mul_sq_mem_tracePowerSum_eight` and
  `Papers.arxiv_2012_13855.eight_mul_mem_tracePowerSum_eight`: explicit decompositions of
  $4c^2$ and $8d$ as sums of traces of eighth powers of $2 \times 2$ matrices (embedded in
  $M_n(R)$ for $n \ge 2$).
* `Papers.arxiv_2012_13855.mem_powerSumAddSubmonoid_eight_iff`: for $n \ge 2$, a matrix
  $M \in M_n(R)$ is a sum of eighth powers if and only if $\mathrm{Tr}(M) \pmod{8R} \in S_1$.

## Source correspondence

From `main.tex` (Section 4):

* Proposition 4.1 (, `main.tex:326-328`):
  `prop_powerps`, `prop_powerps_explicit`.
* Proposition 4.2 (, `main.tex:330-332`):
  `prop_traceps`, `prop_traceps_explicit`, `trace_pow_eight_exists`.
* Subgroup structure of $S_1 = W(2, 3, R) \pmod{8R}$ (`main.tex:334-340`):
  `mk_mem_eighthTraceModSet_iff_mem_wittGhostSubring`,
  `trace_pow_eight_mem_eighthTraceModSet`, `eighthTraceModSubgroup`,
  `mem_eighthTraceModSubgroup_iff`.
* Theorem 4.3 (, `main.tex:344-440`):
  `four_mul_sq_mem_tracePowerSum_eight`, `eight_mul_mem_tracePowerSum_eight`,
  `mem_powerSumAddSubmonoid_eight_iff`.
-/

public section

namespace Papers.arxiv_2012_13855

open BigOperators Finset Matrix

section WittGhostResults

/-- **Closure of `W(p, s, R)` under addition and subtraction** (Richman, Proposition 3.1;
): for any commutative ring `R`, prime `p`, and `s : ℕ`, the Witt ghost
subring `Ring.wittGhostSubring p s R` is closed under addition and subtraction. -/
theorem prop_powerps {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] (s : ℕ) :
    (∀ {a b : R}, a ∈ Ring.wittGhostSubring p s R → b ∈ Ring.wittGhostSubring p s R →
      a + b ∈ Ring.wittGhostSubring p s R) ∧
    (∀ {a b : R}, a ∈ Ring.wittGhostSubring p s R → b ∈ Ring.wittGhostSubring p s R →
      a - b ∈ Ring.wittGhostSubring p s R) :=
  ⟨fun ha hb ↦ add_mem ha hb, fun ha hb ↦ sub_mem ha hb⟩

/-- Explicit Witt-polynomial sum form of `prop_powerps`: for any prime
`p` and `s : ℕ`, sums and differences of elements of the form
`∑ i : Fin (s + 1), p ^ i * x i ^ p ^ (s - i)` again have that form. -/
theorem prop_powerps_explicit {R : Type*} [CommRing R] {p : ℕ} (hp : Nat.Prime p) (s : ℕ)
    (x y : Fin (s + 1) → R) :
    (∃ z : Fin (s + 1) → R,
      (∑ i : Fin (s + 1), (p : R) ^ (i : ℕ) * x i ^ p ^ (s - (i : ℕ))) +
        (∑ i : Fin (s + 1), (p : R) ^ (i : ℕ) * y i ^ p ^ (s - (i : ℕ))) =
        ∑ i : Fin (s + 1), (p : R) ^ (i : ℕ) * z i ^ p ^ (s - (i : ℕ))) ∧
    (∃ w : Fin (s + 1) → R,
      (∑ i : Fin (s + 1), (p : R) ^ (i : ℕ) * x i ^ p ^ (s - (i : ℕ))) -
        (∑ i : Fin (s + 1), (p : R) ^ (i : ℕ) * y i ^ p ^ (s - (i : ℕ))) =
        ∑ i : Fin (s + 1), (p : R) ^ (i : ℕ) * w i ^ p ^ (s - (i : ℕ))) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hx := Ring.sum_pow_mul_pow_mem_wittGhostSubring p s x
  have hy := Ring.sum_pow_mul_pow_mem_wittGhostSubring p s y
  exact ⟨(Ring.mem_wittGhostSubring_iff p s _).mp ((prop_powerps s).1 hx hy),
    (Ring.mem_wittGhostSubring_iff p s _).mp ((prop_powerps s).2 hx hy)⟩

/-- **Trace of a prime-power matrix power lies in `W(p, s, R)`** (Richman, Proposition 3.2;
): for any commutative ring `R`, prime `p`, and `s, n : ℕ` (in particular
for `n ≥ 2` and `s ≥ 1`), `(M ^ p ^ s).trace ∈ Ring.wittGhostSubring p s R`. -/
theorem prop_traceps {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] (s n : ℕ)
    (M : Matrix (Fin n) (Fin n) R) :
    (M ^ p ^ s).trace ∈ Ring.wittGhostSubring p s R :=
  Matrix.trace_pow_prime_pow_mem_wittGhostSubring s n M

/-- Explicit Witt-polynomial sum form of `prop_traceps`: for any prime
`p`, `s, n : ℕ`, and `M : Matrix (Fin n) (Fin n) R`, there exists `x : Fin (s + 1) → R` such that
`(M ^ p ^ s).trace = ∑ i : Fin (s + 1), p ^ i * x i ^ p ^ (s - i)`. -/
theorem prop_traceps_explicit {R : Type*} [CommRing R] {p : ℕ} (hp : Nat.Prime p) (s n : ℕ)
    (M : Matrix (Fin n) (Fin n) R) :
    ∃ x : Fin (s + 1) → R,
      (M ^ p ^ s).trace =
        ∑ i : Fin (s + 1), (p : R) ^ (i : ℕ) * x i ^ p ^ (s - (i : ℕ)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact (Ring.mem_wittGhostSubring_iff p s _).mp (prop_traceps s n M)

/-- Specialization of `prop_traceps` to `p = 2, s = 3`: for any `M : Matrix (Fin n) (Fin n) R`,
there exist `x₀, x₁, x₂, x₃ : R` with
`(M ^ 8).trace = x₀ ^ 8 + 2 * x₁ ^ 4 + 4 * x₂ ^ 2 + 8 * x₃`. -/
theorem trace_pow_eight_exists {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    ∃ x₀ x₁ x₂ x₃ : R, (M ^ 8).trace = x₀ ^ 8 + 2 * x₁ ^ 4 + 4 * x₂ ^ 2 + 8 * x₃ := by
  rw [← Ring.mem_wittGhostSubring_two_three_iff]
  simpa only [show (2 : ℕ) ^ 3 = 8 by norm_num] using prop_traceps (p := 2) 3 n M

end WittGhostResults

section EighthTraceSubgroup

/-- Membership of a residue class in `eighthTraceModSet R` is equivalent to membership of its
representative in `Ring.wittGhostSubring 2 3 R`. -/
lemma mk_mem_eighthTraceModSet_iff_mem_wittGhostSubring {R : Type*} [CommRing R] (r : R) :
    Ideal.Quotient.mk (Ideal.span {(8 : R)}) r ∈ eighthTraceModSet R ↔
      r ∈ Ring.wittGhostSubring 2 3 R := by
  rw [mk_mem_eighthTraceModSet_iff, Ring.mem_wittGhostSubring_two_three_iff]

/-- The trace modulo `8R` of any eighth power of a matrix belongs to `eighthTraceModSet R`. -/
theorem trace_pow_eight_mem_eighthTraceModSet {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    Ideal.Quotient.mk (Ideal.span {(8 : R)}) (M ^ 8).trace ∈ eighthTraceModSet R := by
  rw [mk_mem_eighthTraceModSet_iff]
  exact trace_pow_eight_exists M

/-- The eighth-power trace residue set
`S₁ = {x₀ ^ 8 + 2 * x₁ ^ 4 + 4 * x₂ ^ 2 (mod 8R) : x₀, x₁, x₂ : R}` bundled as an additive
subgroup of `R ⧸ Ideal.span {(8 : R)}`, using additive closure of `Ring.wittGhostSubring 2 3 R`
and `-y = 7 • y` from `8 • y = 0`. -/
def eighthTraceModSubgroup (R : Type*) [CommRing R] :
    AddSubgroup (R ⧸ Ideal.span {(8 : R)}) where
  carrier := eighthTraceModSet R
  zero_mem' := by
    change Ideal.Quotient.mk (Ideal.span {(8 : R)}) 0 ∈ eighthTraceModSet R
    rw [mk_mem_eighthTraceModSet_iff_mem_wittGhostSubring]
    exact zero_mem _
  add_mem' := by
    intro a b ha hb
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_add, mk_mem_eighthTraceModSet_iff_mem_wittGhostSubring]
    rw [mk_mem_eighthTraceModSet_iff_mem_wittGhostSubring] at ha hb
    exact (prop_powerps (p := 2) 3).1 ha hb
  neg_mem' := by
    intro y hy
    have hadd : ∀ a b, a ∈ eighthTraceModSet R → b ∈ eighthTraceModSet R →
        a + b ∈ eighthTraceModSet R := by
      intro a b ha hb
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [← map_add, mk_mem_eighthTraceModSet_iff_mem_wittGhostSubring]
      rw [mk_mem_eighthTraceModSet_iff_mem_wittGhostSubring] at ha hb
      exact (prop_powerps (p := 2) 3).1 ha hb
    have h8 : (8 : R ⧸ Ideal.span {(8 : R)}) = 0 := by
      change Ideal.Quotient.mk (Ideal.span {(8 : R)}) 8 = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    have h8y : (8 : ℕ) • y = 0 := by
      rw [nsmul_eq_mul, Nat.cast_ofNat, h8, zero_mul]
    have hneg : -y = (7 : ℕ) • y := by
      apply neg_eq_of_add_eq_zero_right
      calc
        y + (7 : ℕ) • y = (1 : ℕ) • y + (7 : ℕ) • y := by rw [one_nsmul]
        _ = (8 : ℕ) • y := by rw [← add_nsmul]
        _ = 0 := h8y
    rw [hneg]
    have h2 : y + y ∈ eighthTraceModSet R := hadd y y hy hy
    have h4 : (y + y) + (y + y) ∈ eighthTraceModSet R := hadd _ _ h2 h2
    have h6 : ((y + y) + (y + y)) + (y + y) ∈ eighthTraceModSet R := hadd _ _ h4 h2
    have h7 : (((y + y) + (y + y)) + (y + y)) + y ∈ eighthTraceModSet R := hadd _ _ h6 hy
    have h7eq : (7 : ℕ) • y = (((y + y) + (y + y)) + (y + y)) + y := by
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rw [h7eq]
    exact h7

/-- Definitional carrier equality for `eighthTraceModSubgroup`. -/
lemma eighthTraceModSubgroup_coe (R : Type*) [CommRing R] :
    (eighthTraceModSubgroup R : Set (R ⧸ Ideal.span {(8 : R)})) = eighthTraceModSet R := by
  rfl

/-- Membership characterization for `eighthTraceModSubgroup`. -/
@[simp]
lemma mem_eighthTraceModSubgroup_iff {R : Type*} [CommRing R]
    (y : R ⧸ Ideal.span {(8 : R)}) :
    y ∈ eighthTraceModSubgroup R ↔ y ∈ eighthTraceModSet R := by
  rfl

end EighthTraceSubgroup

section TraceCriterionEight

private lemma trace_pow_eight_eq {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    (A ^ 8).trace =
      A.trace ^ 8 - 8 * A.trace ^ 6 * A.det + 20 * A.trace ^ 4 * A.det ^ 2 -
        16 * A.trace ^ 2 * A.det ^ 3 + 2 * A.det ^ 4 := by
  have h := trace_pow_fin_two A (n := 8) (by omega)
  have hIcc : Finset.Icc 1 (8 / 2) = {1, 2, 3, 4} := by decide
  rw [h, hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  norm_num [Nat.choose]
  ring

private lemma trace_pow_eight_fin_two {R : Type*} [CommRing R] (a b c d : R) :
    (Matrix.of ![![a, b], ![c, d]] ^ 8).trace =
      (a + d) ^ 8 - 8 * (a + d) ^ 6 * (a * d - b * c) +
        20 * (a + d) ^ 4 * (a * d - b * c) ^ 2 -
        16 * (a + d) ^ 2 * (a * d - b * c) ^ 3 +
        2 * (a * d - b * c) ^ 4 := by
  rw [trace_pow_eight_eq, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

private lemma trace_pow_eight_fin_two_mem_tracePowerSum {R : Type*} [CommRing R] {n : ℕ}
    (hn : 2 ≤ n) (A : Matrix (Fin 2) (Fin 2) R) :
    (A ^ 8).trace ∈ Matrix.tracePowerSumAddSubmonoid (Fin n) R 8 := by
  have htr : ((Matrix.embedBlock hn A) ^ 8).trace = (A ^ 8).trace := by
    rw [Matrix.embedBlock_pow hn A (by omega), Matrix.embedBlock_trace]
  rw [← htr]
  exact Matrix.trace_pow_mem_tracePowerSumAddSubmonoid 8 (Matrix.embedBlock hn A)

/-- Part (a) of Theorem : for any commutative ring `R`, `2 ≤ n`, and `c : R`,
`4 * c ^ 2` is a sum of traces of eighth powers in `Matrix (Fin n) (Fin n) R`, via the four
matrices `P₁, ..., P₄` and five auxiliary `2 × 2` matrices embedded into `Matrix (Fin n) (Fin n) R`.
-/
theorem four_mul_sq_mem_tracePowerSum_eight {R : Type*} [CommRing R] {n : ℕ}
    (hn : 2 ≤ n) (c : R) :
    4 * c ^ 2 ∈ Matrix.tracePowerSumAddSubmonoid (Fin n) R 8 := by
  let P₁ : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, -c], ![1, -1]]
  let P₂ : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, -c ^ 2 - 1], ![1, 0]]
  let P₃ : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, -c + 1], ![-1, 0]]
  let P₄ : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![c - 1, c], ![1, 1]]
  let Q₁ : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![c, c ^ 2], ![-1, 0]]
  let Q₂ : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, c ^ 4], ![-1, 0]]
  let Q₃ : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, 1], ![-1, 0]]
  let Q₄ : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, c ^ 3], ![-1, 0]]
  let Q₅ : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![c ^ 2, c ^ 4], ![-1, 0]]
  have hP₁ : (P₁ ^ 8).trace = 2 * c ^ 4 - 8 * c ^ 3 + 12 * c ^ 2 - 8 * c + 2 := by
    dsimp only [P₁]; rw [trace_pow_eight_fin_two]; ring
  have hP₂ : (P₂ ^ 8).trace = 2 * c ^ 8 - 8 * c ^ 6 - 16 * c ^ 4 - 8 * c ^ 2 - 1 := by
    dsimp only [P₂]; rw [trace_pow_eight_fin_two]; ring
  have hP₃ : (P₃ ^ 8).trace = 2 * c ^ 4 + 8 * c ^ 3 - 16 * c ^ 2 + 8 * c - 1 := by
    dsimp only [P₃]; rw [trace_pow_eight_fin_two]; ring
  have hP₄ : (P₄ ^ 8).trace = c ^ 8 + 8 * c ^ 6 + 20 * c ^ 4 + 16 * c ^ 2 + 2 := by
    dsimp only [P₄]; rw [trace_pow_eight_fin_two]; ring
  have hQ₁ : (Q₁ ^ 8).trace = -c ^ 8 := by
    dsimp only [Q₁]; rw [trace_pow_eight_fin_two]; ring
  have hQ₂ : (Q₂ ^ 8).trace = 1 - 8 * c ^ 4 + 20 * c ^ 8 - 16 * c ^ 12 + 2 * c ^ 16 := by
    dsimp only [Q₂]; rw [trace_pow_eight_fin_two]; ring
  have hQ₃ : (Q₃ ^ 8).trace = -1 := by
    dsimp only [Q₃]; rw [trace_pow_eight_fin_two]; ring
  have hQ₄ : (Q₄ ^ 8).trace = 2 * c ^ 12 := by
    dsimp only [Q₄]; rw [trace_pow_eight_fin_two]; ring
  have hQ₅ : (Q₅ ^ 8).trace = -c ^ 16 := by
    dsimp only [Q₅]; rw [trace_pow_eight_fin_two]; ring
  have hid :
      4 * c ^ 2 =
        (P₁ ^ 8).trace + (P₂ ^ 8).trace + (P₃ ^ 8).trace + (P₄ ^ 8).trace +
        23 • (Q₁ ^ 8).trace + (Q₂ ^ 8).trace + 3 • (Q₃ ^ 8).trace +
        8 • (Q₄ ^ 8).trace + 2 • (Q₅ ^ 8).trace := by
    rw [hP₁, hP₂, hP₃, hP₄, hQ₁, hQ₂, hQ₃, hQ₄, hQ₅]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hid]
  have hmem := fun A : Matrix (Fin 2) (Fin 2) R ↦ trace_pow_eight_fin_two_mem_tracePowerSum hn A
  refine add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
    (hmem P₁) (hmem P₂)) (hmem P₃)) (hmem P₄))
    (nsmul_mem (hmem Q₁) 23)) (hmem Q₂)) (nsmul_mem (hmem Q₃) 3))
    (nsmul_mem (hmem Q₄) 8)) (nsmul_mem (hmem Q₅) 2)

/-- Part (b) of Theorem : for any commutative ring `R`, `2 ≤ n`, and `d : R`,
`8 * d` is a sum of traces of eighth powers in `Matrix (Fin n) (Fin n) R`, via the eleven matrices
`M₁, ..., M₁₁` and three auxiliary `2 × 2` matrices embedded into `Matrix (Fin n) (Fin n) R`. -/
theorem eight_mul_mem_tracePowerSum_eight {R : Type*} [CommRing R] {n : ℕ}
    (hn : 2 ≤ n) (d : R) :
    8 * d ∈ Matrix.tracePowerSumAddSubmonoid (Fin n) R 8 := by
  let M₁ : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![-d, d + 1], ![-1, 0]]
  let M₂ : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![d + 1, -d ^ 2], ![1, 0]]
  let M₃ : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![d + 1, d + 1], ![-1, 0]]
  let M₄ : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![-d + 1, d - 1], ![1, 0]]
  let M₅ : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, -d], ![-1, 0]]
  let M₆ : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, -d - 1], ![-1, 0]]
  let M₇ : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, -2 * d - 2], ![1, 0]]
  let M₈ : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, d + 1], ![-1, 0]]
  let M₉ : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, -d ^ 2 - 1], ![1, 0]]
  let M₁₀ : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, -d + 1], ![-1, 0]]
  let M₁₁ : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, -d], ![1, -1]]
  let N₁ : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![d, d ^ 2], ![-1, 0]]
  let N₂ : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, d], ![-1, 0]]
  let N₃ : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, 1], ![-1, 0]]
  have hM₁ : (M₁ ^ 8).trace =
      d ^ 8 - 8 * d ^ 7 + 12 * d ^ 6 + 24 * d ^ 5 - 26 * d ^ 4 - 40 * d ^ 3 -
        4 * d ^ 2 + 8 * d + 2 := by
    dsimp only [M₁]; rw [trace_pow_eight_fin_two]; ring
  have hM₂ : (M₂ ^ 8).trace =
      -d ^ 8 + 8 * d ^ 7 + 12 * d ^ 6 - 24 * d ^ 5 - 30 * d ^ 4 + 8 * d ^ 3 +
        20 * d ^ 2 + 8 * d + 1 := by
    dsimp only [M₂]; rw [trace_pow_eight_fin_two]; ring
  have hM₃ : (M₃ ^ 8).trace =
      d ^ 8 - 8 * d ^ 6 - 8 * d ^ 5 + 12 * d ^ 4 + 24 * d ^ 3 + 12 * d ^ 2 - 1 := by
    dsimp only [M₃]; rw [trace_pow_eight_fin_two]; ring
  have hM₄ : (M₄ ^ 8).trace =
      d ^ 8 - 8 * d ^ 6 + 8 * d ^ 5 + 12 * d ^ 4 - 24 * d ^ 3 + 12 * d ^ 2 - 1 := by
    dsimp only [M₄]; rw [trace_pow_eight_fin_two]; ring
  have hM₅ : (M₅ ^ 8).trace = 2 * d ^ 4 + 16 * d ^ 3 + 20 * d ^ 2 + 8 * d + 1 := by
    dsimp only [M₅]; rw [trace_pow_eight_fin_two]; ring
  have hM₆ : (M₆ ^ 8).trace = 2 * d ^ 4 + 24 * d ^ 3 + 80 * d ^ 2 + 104 * d + 47 := by
    dsimp only [M₆]; rw [trace_pow_eight_fin_two]; ring
  have hM₇ : (M₇ ^ 8).trace = 32 * d ^ 4 - 112 * d ^ 2 - 112 * d - 31 := by
    dsimp only [M₇]; rw [trace_pow_eight_fin_two]; ring
  have hM₈ : (M₈ ^ 8).trace = 2 * d ^ 4 - 8 * d ^ 3 - 16 * d ^ 2 - 8 * d - 1 := by
    dsimp only [M₈]; rw [trace_pow_eight_fin_two]; ring
  have hM₉ : (M₉ ^ 8).trace = 2 * d ^ 8 - 8 * d ^ 6 - 16 * d ^ 4 - 8 * d ^ 2 - 1 := by
    dsimp only [M₉]; rw [trace_pow_eight_fin_two]; ring
  have hM₁₀ : (M₁₀ ^ 8).trace = 2 * d ^ 4 + 8 * d ^ 3 - 16 * d ^ 2 + 8 * d - 1 := by
    dsimp only [M₁₀]; rw [trace_pow_eight_fin_two]; ring
  have hM₁₁ : (M₁₁ ^ 8).trace = 2 * d ^ 4 - 8 * d ^ 3 + 12 * d ^ 2 - 8 * d + 2 := by
    dsimp only [M₁₁]; rw [trace_pow_eight_fin_two]; ring
  have hN₁ : (N₁ ^ 8).trace = -d ^ 8 := by
    dsimp only [N₁]; rw [trace_pow_eight_fin_two]; ring
  have hN₂ : (N₂ ^ 8).trace = 2 * d ^ 4 := by
    dsimp only [N₂]; rw [trace_pow_eight_fin_two]; ring
  have hN₃ : (N₃ ^ 8).trace = -1 := by
    dsimp only [N₃]; rw [trace_pow_eight_fin_two]; ring
  have hid :
      8 * d =
        (M₁ ^ 8).trace + (M₂ ^ 8).trace + (M₃ ^ 8).trace + (M₄ ^ 8).trace +
        (M₅ ^ 8).trace + (M₆ ^ 8).trace + (M₇ ^ 8).trace + (M₈ ^ 8).trace +
        (M₉ ^ 8).trace + (M₁₀ ^ 8).trace + (M₁₁ ^ 8).trace +
        4 • (N₁ ^ 8).trace + 3 • (N₂ ^ 8).trace + 17 • (N₃ ^ 8).trace := by
    rw [hM₁, hM₂, hM₃, hM₄, hM₅, hM₆, hM₇, hM₈, hM₉, hM₁₀, hM₁₁, hN₁, hN₂, hN₃]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hid]
  have hmem := fun A : Matrix (Fin 2) (Fin 2) R ↦ trace_pow_eight_fin_two_mem_tracePowerSum hn A
  refine add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
    (add_mem (add_mem (add_mem (add_mem
    (hmem M₁) (hmem M₂)) (hmem M₃)) (hmem M₄)) (hmem M₅)) (hmem M₆)) (hmem M₇))
    (hmem M₈)) (hmem M₉)) (hmem M₁₀)) (hmem M₁₁))
    (nsmul_mem (hmem N₁) 4)) (nsmul_mem (hmem N₂) 3)) (nsmul_mem (hmem N₃) 17)

/-- **Trace criterion for sums of eighth powers** (Section 4, Theorem ): for any
commutative ring `R` and `2 ≤ n`, a matrix `M : Matrix (Fin n) (Fin n) R` is a sum of eighth
powers in `Matrix (Fin n) (Fin n) R` if and only if
`Ideal.Quotient.mk (Ideal.span {(8 : R)}) M.trace ∈ eighthTraceModSet R`. -/
theorem mem_powerSumAddSubmonoid_eight_iff {R : Type*} [CommRing R] {n : ℕ}
    (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) R) :
    M ∈ Matrix.powerSumAddSubmonoid (Fin n) R 8 ↔
      Ideal.Quotient.mk (Ideal.span {(8 : R)}) M.trace ∈ eighthTraceModSet R := by
  constructor
  · intro hM
    have htr := (Matrix.mem_powerSumAddSubmonoid_iff_trace_mem hn (by omega) M).mp hM
    rw [Matrix.mem_tracePowerSumAddSubmonoid_iff] at htr
    obtain ⟨l, hl⟩ := htr
    rw [← mem_eighthTraceModSubgroup_iff, hl, map_list_sum]
    refine list_sum_mem ?_
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨r, hr, rfl⟩ := hy
    rw [List.mem_map] at hr
    obtain ⟨A, _, rfl⟩ := hr
    exact trace_pow_eight_mem_eighthTraceModSet A
  · intro htr
    rw [Matrix.mem_powerSumAddSubmonoid_iff_trace_mem hn (by omega) M]
    rw [mk_mem_eighthTraceModSet_iff] at htr
    obtain ⟨a, b, c, d, htr_eq⟩ := htr
    let A : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![a, 0], ![0, 0]]
    let B : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, b], ![-1, 0]]
    have hA : (A ^ 8).trace = a ^ 8 := by
      dsimp only [A]; rw [trace_pow_eight_fin_two]; ring
    have hB : (B ^ 8).trace = 2 * b ^ 4 := by
      dsimp only [B]; rw [trace_pow_eight_fin_two]; ring
    rw [htr_eq, ← hA, ← hB]
    exact add_mem (add_mem (add_mem
      (trace_pow_eight_fin_two_mem_tracePowerSum hn A)
      (trace_pow_eight_fin_two_mem_tracePowerSum hn B))
      (four_mul_sq_mem_tracePowerSum_eight hn c))
      (eight_mul_mem_tracePowerSum_eight hn d)

end TraceCriterionEight

end Papers.arxiv_2012_13855
