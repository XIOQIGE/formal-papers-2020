module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Sh. Tlyusten, V. B. Tlyachev, "On Cross
   Hyperoperatorial Migration of Properties, Related to Natural Number Division Operator",
   arXiv:2011.08118 (v1), https://arxiv.org/abs/2011.08118v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_08118.ExponentialDecomposition

/-!
# Section 4: The Rank-`r` Decomposability Hypothesis and Its Complete Resolution

This module formalizes Section 4 ("Conclusion, Open Problems") of V. Sh. Tlyusten and
V. B. Tlyachev, *On Cross Hyperoperatorial Migration of Properties, Related to Natural Number
Division Operator* (`arXiv:2011.08118v1`), under standard Lean axioms.

Section 4 poses the open *Hypothesis on `r`-decomposability*: for a given rank `r ≠ 1`, every
natural number `M > 1` is either `r`-prime itself or uniquely representable as an `r`-product of
`r`-prime components in a unique order. Formalizing this predicate `RDecomposabilityHypothesis r`
across all `r : ℕ`, we completely classify the ranks at which it holds:

* **`r = 0` (addition)**: `RDecomposabilityHypothesis 0` holds, because `1` is the sole `0`-prime
  and every `M > 1` has the unique `0`-prime representation `List.replicate M 1`.
* **`r = 1` (multiplication)**: `RDecomposabilityHypothesis 1` fails despite existence of prime
  factorizations (`exists_rmul_one_isRPrime`), because commutativity gives distinct ordered lists
  `[2, 3]` and `[3, 2]` with `rmul 1 [2, 3] = 6 = rmul 1 [3, 2]`.
* **`r = 2` (exponentiation)**: `RDecomposabilityHypothesis 2` holds by the Theorem on exponential
  bi-decomposability (`existsUnique_rmul_two_isBiprime`).
* **`r ≥ 3` (tetration and higher ranks)**: `RDecomposabilityHypothesis r` is false for every
  `r ≥ 3`. Every higher hyperoperator satisfies `hyperop r a x = a ^ k` for some `k ≥ 1`, and
  comparing base-`4` and base-`2` growth yields `hyperop r 2 3 < hyperop r 4 2 < hyperop r 2 4`.
  Consequently `M = hyperop r 4 2` (in particular `256` at `r = 3`) has the unique nontrivial
  decomposition `(a, x) = (4, 2)`. Since `4` is not `r`-prime, `hyperop r 4 2` is neither
  `r`-prime nor expressible as any `r`-product of `r`-primes.

Hence `RDecomposabilityHypothesis r ↔ r = 0 ∨ r = 2` across `ℕ`, and `RDecomposabilityHypothesis r ↔
r = 2` among positive ranks `r > 0`.

## Main declarations

* `Papers.arxiv_2011_08118.RDecomposabilityHypothesis`: the Section 4 `r`-decomposability
  hypothesis at rank `r`.
* `Papers.arxiv_2011_08118.rDecomposabilityHypothesis_iff_split`: equivalence with the explicit
  disjunction between `r`-primality and unique multi-factor `r`-prime decomposition.
* `Papers.arxiv_2011_08118.rDecomposabilityHypothesis_zero`,
  `Papers.arxiv_2011_08118.rDecomposabilityHypothesis_two`: proofs of the hypothesis at ranks `0`
  and `2`.
* `Papers.arxiv_2011_08118.exists_rmul_one_isRPrime`,
  `Papers.arxiv_2011_08118.not_rDecomposabilityHypothesis_one`: existence of `1`-prime
  factorizations and failure of ordered uniqueness at rank `1` on `M = 6`.
* `Papers.arxiv_2011_08118.exists_pow_eq_hyperop_of_two_le`,
  `Papers.arxiv_2011_08118.hyperop_eq_hyperop_four_two_iff`: power representation and unique
  decomposition of `hyperop r 4 2` for all `r ≥ 3`.
* `Papers.arxiv_2011_08118.not_exists_rmul_three_isRPrime_256`,
  `Papers.arxiv_2011_08118.not_rDecomposabilityHypothesis_of_three_le`,
  `Papers.arxiv_2011_08118.not_rDecomposabilityHypothesis_three`: refutation of the Section 4
  hypothesis for tetration (`M = 256`) and every higher rank `r ≥ 3`.
* `Papers.arxiv_2011_08118.rDecomposabilityHypothesis_iff`,
  `Papers.arxiv_2011_08118.rDecomposabilityHypothesis_iff_of_pos`,
  `Papers.arxiv_2011_08118.hyperop_not_assoc_gt_one_of_two_le`: sharp rank classifications and
  strict-above-`1` non-associativity for all `r ≥ 2`.

## Source correspondence

* Section 4 *Hypothesis (on `r`-decomposability)*: `RDecomposabilityHypothesis`,
  `rDecomposabilityHypothesis_def`, `rmul_eq_isRPrime_iff`,
  `rDecomposabilityHypothesis_iff_split`.
* Low-rank analysis (`r = 0`, `r = 1`, and `r = 2`): `rmul_zero_isRPrime_iff`,
  `rDecomposabilityHypothesis_zero`, `exists_rmul_one_isRPrime`,
  `rmul_one_two_three_eq_three_two`, `not_rDecomposabilityHypothesis_one`,
  `rDecomposabilityHypothesis_two`.
* Counterexamples, complete refutation for `r ≥ 3`, and sharp rank classification:
  `exists_pow_eq_hyperop_of_two_le`, `two_mul_hyperop_three_four_add_two_le`,
  `hyperop_four_add_two_le_hyperop_two_add_two`, `hyperop_two_three_lt_hyperop_four_two`,
  `hyperop_four_two_lt_hyperop_two_four`, `hyperop_eq_hyperop_four_two_iff`,
  `hyperop_three_four_two`, `isRDecomposable_three_256`, `not_isRPrime_three_256`,
  `not_exists_rmul_three_isRPrime_256`, `not_exists_rmul_isRPrime_hyperop_four_two`,
  `not_rDecomposabilityHypothesis_of_three_le`, `not_rDecomposabilityHypothesis_three`,
  `rDecomposabilityHypothesis_iff`, `rDecomposabilityHypothesis_iff_of_pos`,
  `hyperop_not_assoc_gt_one_of_two_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_08118

/-! ### The `r`-decomposability hypothesis -/

/-- The rank-`r` decomposability hypothesis: every natural number `M > 1` admits a unique nonempty
list `v` of `r`-prime natural numbers whose rank-`r` multiplicator `rmul r v` equals `M`. -/
def RDecomposabilityHypothesis (r : ℕ) : Prop :=
  ∀ M : ℕ, 1 < M → ∃! v : List ℕ, v ≠ [] ∧ (∀ a ∈ v, IsRPrime r a) ∧ rmul r v = M

/-- Unfolding characterization of `RDecomposabilityHypothesis`. -/
theorem rDecomposabilityHypothesis_def (r : ℕ) :
    RDecomposabilityHypothesis r ↔
      ∀ M : ℕ, 1 < M → ∃! v : List ℕ, v ≠ [] ∧ (∀ a ∈ v, IsRPrime r a) ∧ rmul r v = M := by
  rfl

/-- If `p` is `r`-prime, then the only nonempty sequence `v` of integers strictly exceeding
`sgn r` with `rmul r v = p` is the singleton `[p]`. -/
theorem rmul_eq_isRPrime_iff {r : ℕ} {v : List ℕ} {p : ℕ} (hne : v ≠ [])
    (hv : ∀ a ∈ v, sgn r < a) (hp : IsRPrime r p) : rmul r v = p ↔ v = [p] := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · induction v using List.reverseRecOn with
    | nil => exact absurd rfl hne
    | append_singleton xs a _ =>
      rw [rmul_concat] at heq
      rcases eq_or_ne xs [] with rfl | hxs_ne
      · rw [rmul_nil, hyperop_sgn_right] at heq
        subst heq
        rfl
      · exfalso
        have ha : sgn r < a := hv a (by simp)
        have hxs : ∀ x ∈ xs, sgn r < x := fun x hx ↦ hv x (List.mem_append_left [a] hx)
        have hrmul : sgn r < rmul r xs := sgn_lt_rmul hxs_ne hxs
        exact hp.not_isRDecomposable (isRDecomposable_iff_exists.mpr ⟨a, ha, rmul r xs, hrmul, heq⟩)
  · rintro rfl
    exact rmul_singleton r p

private lemma two_le_length_of_not_isRPrime {r M : ℕ} {v : List ℕ} (hne : v ≠ [])
    (hv : ∀ a ∈ v, IsRPrime r a) (heq : rmul r v = M) (hnp : ¬ IsRPrime r M) :
    2 ≤ v.length := by
  match v with
  | [] => exact absurd rfl hne
  | [a] =>
    rw [rmul_singleton] at heq
    subst heq
    exact absurd (hv a List.mem_cons_self) hnp
  | _ :: _ :: _ => simp

/-- Equivalent split form of `RDecomposabilityHypothesis`: every `M > 1` is either `r`-prime
with unique singleton `r`-prime representation `[M]`, or not `r`-prime with a unique `r`-product
representation of length at least `2` by `r`-primes. -/
theorem rDecomposabilityHypothesis_iff_split (r : ℕ) :
    RDecomposabilityHypothesis r ↔
      ∀ M : ℕ, 1 < M →
        (IsRPrime r M ∧
          ∀ v : List ℕ, v ≠ [] → (∀ a ∈ v, IsRPrime r a) → rmul r v = M → v = [M]) ∨
        (¬ IsRPrime r M ∧
          ∃! v : List ℕ, 2 ≤ v.length ∧ (∀ a ∈ v, IsRPrime r a) ∧ rmul r v = M) := by
  rw [rDecomposabilityHypothesis_def]
  refine ⟨fun H M hM ↦ ?_, fun H M hM ↦ ?_⟩
  · by_cases hp : IsRPrime r M
    · refine Or.inl ⟨hp, fun v hne hv heq ↦ ?_⟩
      exact (rmul_eq_isRPrime_iff hne (fun a ha ↦ (hv a ha).sgn_lt) hp).mp heq
    · obtain ⟨v, ⟨hne, hv, heq⟩, huniq⟩ := H M hM
      refine Or.inr ⟨hp, v, ⟨two_le_length_of_not_isRPrime hne hv heq hp, hv, heq⟩, ?_⟩
      intro w ⟨hw_len, hw_p, hw_eq⟩
      have hw_ne : w ≠ [] := fun h ↦ by simp [h] at hw_len
      exact huniq w ⟨hw_ne, hw_p, hw_eq⟩
  · rcases H M hM with ⟨hp, huniq⟩ | ⟨hnp, v, ⟨hv_len, hv_p, hv_eq⟩, hv_uniq⟩
    · refine ⟨[M], ⟨List.cons_ne_nil _ _, ?_, rmul_singleton r M⟩, ?_⟩
      · intro a ha
        simp only [List.mem_singleton] at ha
        subst ha
        exact hp
      · exact fun w ⟨hw_ne, hw_p, hw_eq⟩ ↦ huniq w hw_ne hw_p hw_eq
    · refine ⟨v, ⟨fun h ↦ by simp [h] at hv_len, hv_p, hv_eq⟩, ?_⟩
      intro w ⟨hw_ne, hw_p, hw_eq⟩
      exact hv_uniq w ⟨two_le_length_of_not_isRPrime hw_ne hw_p hw_eq hnp, hw_p, hw_eq⟩

/-! ### Ranks `r = 0`, `r = 1`, and `r = 2` -/

private lemma sum_eq_length_and_eq_replicate_one (u : List ℕ) (hu : ∀ a ∈ u, a = 1) :
    u.sum = u.length ∧ u = List.replicate u.length 1 := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    have hx : x = 1 := hu x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y = 1 := fun y hy ↦ hu y (List.mem_cons_of_mem x hy)
    obtain ⟨hsum, hrep⟩ := ih hxs
    refine ⟨?_, ?_⟩
    · simp only [List.sum_cons, List.length_cons, hx, hsum]
      omega
    · simp only [List.length_cons, List.replicate_succ, hx]
      exact congrArg (1 :: ·) hrep

/-- A nonempty sequence `v` consists of `0`-primes and satisfies `rmul 0 v = M` if and only if
`0 < M` and `v = List.replicate M 1`. -/
theorem rmul_zero_isRPrime_iff {v : List ℕ} {M : ℕ} (hne : v ≠ []) :
    (∀ a ∈ v, IsRPrime 0 a) ∧ rmul 0 v = M ↔ 0 < M ∧ v = List.replicate M 1 := by
  refine ⟨fun ⟨hp, heq⟩ ↦ ?_, ?_⟩
  · have hones : ∀ a ∈ v, a = 1 := fun a ha ↦ isRPrime_zero_iff.mp (hp a ha)
    obtain ⟨hsum, hrep⟩ := sum_eq_length_and_eq_replicate_one v hones
    rw [rmul_zero_eq_sum, hsum] at heq
    have hlen_pos : 0 < v.length := by
      cases v with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    subst heq
    exact ⟨hlen_pos, hrep⟩
  · rintro ⟨_, rfl⟩
    refine ⟨fun a ha ↦ ?_, ?_⟩
    · simp only [List.mem_replicate] at ha
      exact isRPrime_zero_iff.mpr ha.2
    · rw [rmul_zero_eq_sum]
      simp

/-- At rank `0` (addition), the `0`-decomposability hypothesis holds with unique representation
`List.replicate M 1` for every `M > 1`. -/
theorem rDecomposabilityHypothesis_zero : RDecomposabilityHypothesis 0 := by
  intro M hM
  refine ⟨List.replicate M 1, ?_, ?_⟩
  · have hne : List.replicate M 1 ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      simp at hlen
      omega
    exact ⟨hne, (rmul_zero_isRPrime_iff hne).mpr ⟨by omega, rfl⟩⟩
  · intro w ⟨hw_ne, hw_p, hw_eq⟩
    exact ((rmul_zero_isRPrime_iff hw_ne).mp ⟨hw_p, hw_eq⟩).2

/-- At rank `1` (multiplication), every integer `M > 1` admits a nonempty `1`-prime representation
(ordinary prime factorization). -/
theorem exists_rmul_one_isRPrime :
    ∀ M : ℕ, 1 < M → ∃ v : List ℕ, v ≠ [] ∧ (∀ a ∈ v, IsRPrime 1 a) ∧ rmul 1 v = M := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro hM
    obtain ⟨p, hp, x, rfl⟩ := Nat.exists_prime_and_dvd (by omega : M ≠ 1)
    rcases eq_or_ne x 1 with rfl | hx1
    · refine ⟨[p], List.cons_ne_nil _ _, ?_, by rw [rmul_singleton, Nat.mul_one]⟩
      intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      exact isRPrime_one_iff_prime.mpr hp
    · have hx_pos : 0 < x := by
        rcases Nat.eq_zero_or_pos x with rfl | hxpos
        · simp at hM
        · exact hxpos
      have hx_gt_one : 1 < x := by omega
      have hx_lt : x < p * x := calc
        x = 1 * x := (Nat.one_mul x).symm
        _ < p * x := Nat.mul_lt_mul_of_pos_right hp.one_lt hx_pos
      obtain ⟨v, hv_ne, hv_p, hv_eq⟩ := ih x hx_lt hx_gt_one
      refine ⟨v ++ [p], by simp, ?_, ?_⟩
      · intro a ha
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact hv_p a ha
        · exact isRPrime_one_iff_prime.mpr hp
      · rw [rmul_concat, hv_eq, hyperop_one_eq_mul p hx_pos]

/-- Both `[2, 3]` and `[3, 2]` evaluate to `6` under `rmul 1`. -/
theorem rmul_one_two_three_eq_three_two : rmul 1 [2, 3] = 6 ∧ rmul 1 [3, 2] = 6 := by
  refine ⟨?_, ?_⟩
  · rw [rmul_pair, hyperop_one_eq_mul 3 (by omega)]
  · rw [rmul_pair, hyperop_one_eq_mul 2 (by omega)]

/-- At rank `1` (multiplication), `RDecomposabilityHypothesis 1` fails because ordered `1`-prime
representations are not unique on `M = 6`. -/
theorem not_rDecomposabilityHypothesis_one : ¬ RDecomposabilityHypothesis 1 := by
  intro h
  obtain ⟨v, _, huniq⟩ := h 6 (by omega)
  have hp23 : ∀ a ∈ ([2, 3] : List ℕ), IsRPrime 1 a := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> rw [isRPrime_one_iff_prime]
    · exact Nat.prime_two
    · exact Nat.prime_three
  have hp32 : ∀ a ∈ ([3, 2] : List ℕ), IsRPrime 1 a := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> rw [isRPrime_one_iff_prime]
    · exact Nat.prime_three
    · exact Nat.prime_two
  have h23 : v = [2, 3] :=
    (huniq [2, 3] ⟨by simp, hp23, rmul_one_two_three_eq_three_two.1⟩).symm
  have h32 : v = [3, 2] :=
    (huniq [3, 2] ⟨by simp, hp32, rmul_one_two_three_eq_three_two.2⟩).symm
  have heq : ([2, 3] : List ℕ) = [3, 2] := h23.symm.trans h32
  simp at heq

/-- At rank `2` (exponentiation), `RDecomposabilityHypothesis 2` holds by unique biprime tower
decomposition. -/
theorem rDecomposabilityHypothesis_two : RDecomposabilityHypothesis 2 := by
  intro M hM
  simpa only [← isBiprime_def] using existsUnique_rmul_two_isBiprime hM

/-! ### Higher ranks `r ≥ 3` and disproof of the Section 4 hypothesis -/

/-- For every rank `r ≥ 2` and positive operands `a, x ≥ 1`, `hyperop r a x` is a positive power
`a ^ k` with `k ≥ 1`. -/
theorem exists_pow_eq_hyperop_of_two_le {r a x : ℕ} (hr : 2 ≤ r) (ha : 1 ≤ a) (hx : 1 ≤ x) :
    ∃ k ≥ 1, hyperop r a x = a ^ k := by
  induction r, hr using Nat.le_induction generalizing x with
  | base => exact ⟨x, hx, hyperop_two_eq_pow ha x⟩
  | succ r hr ih =>
    cases x with
    | zero => omega
    | succ m =>
      cases m with
      | zero => exact ⟨1, le_rfl, by rw [hyperop_succ_one, pow_one]⟩
      | succ k =>
        rw [hyperop_succ_add_two r a k]
        have hy : 1 ≤ hyperop (r + 1) a (k + 1) :=
          hyperop_pos_of_pos (Nat.succ_pos r) ha (k + 1)
        exact ih hy

/-- At rank `3` (tetration), `2 * hyperop 3 4 n + 2 ≤ hyperop 3 2 (n + 2)` holds for every
`n ≥ 1`. -/
theorem two_mul_hyperop_three_four_add_two_le {n : ℕ} (hn : 1 ≤ n) :
    2 * hyperop 3 4 n + 2 ≤ hyperop 3 2 (n + 2) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [hyperop_succ_one, hyperop_three_succ_of_one_le (by omega) (by omega),
        hyperop_two_two (by omega)]
      decide
    | succ k =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      have hih := ih hk1
      rw [hyperop_three_succ_of_one_le (by omega) hk1]
      have hstep : hyperop 3 2 ((k + 2) + 2) = 2 ^ hyperop 3 2 ((k + 1) + 2) :=
        hyperop_three_succ_of_one_le (by omega) (by omega)
      rw [hstep]
      have hpow_pos : 1 ≤ 4 ^ hyperop 3 4 (k + 1) := Nat.one_le_pow _ 4 (by omega)
      have hpow_le : 2 ^ (2 * hyperop 3 4 (k + 1) + 2) ≤ 2 ^ hyperop 3 2 ((k + 1) + 2) :=
        Nat.pow_le_pow_right (by omega) hih
      have h22 : (2 : ℕ) ^ 2 = 4 := rfl
      have hpow_eq : 2 ^ (2 * hyperop 3 4 (k + 1) + 2) = 4 * 4 ^ hyperop 3 4 (k + 1) := by
        rw [Nat.pow_add, Nat.pow_mul, h22]
        omega
      omega

/-- For every rank `r ≥ 3` and every `n ≥ 1`, `hyperop r 4 n + 2 ≤ hyperop r 2 (n + 2)`. -/
theorem hyperop_four_add_two_le_hyperop_two_add_two {r n : ℕ} (hr : 3 ≤ r) (hn : 1 ≤ n) :
    hyperop r 4 n + 2 ≤ hyperop r 2 (n + 2) := by
  induction r, hr using Nat.le_induction generalizing n with
  | base =>
    have h := two_mul_hyperop_three_four_add_two_le hn
    omega
  | succ r hr ih_r =>
    have hr_pos : 0 < r := by omega
    have h2_sgn : sgn r < 2 := by
      rw [sgn_of_pos hr_pos]
      omega
    induction n with
    | zero => omega
    | succ k ih_n =>
      cases k with
      | zero =>
        rw [hyperop_succ_one, hyperop_succ_add_two r 2 1, hyperop_two_two (Nat.succ_pos r)]
        have h23 : 4 < hyperop r 2 3 := by
          rw [← hyperop_two_two hr_pos]
          exact strictMono_hyperop_right h2_sgn (by omega : 2 < 3)
        have h34 : hyperop r 2 3 < hyperop r 2 4 :=
          strictMono_hyperop_right h2_sgn (by omega : 3 < 4)
        omega
      | succ m =>
        rw [hyperop_succ_add_two r 4 m]
        have hu_pos : 1 ≤ hyperop (r + 1) 4 (m + 1) :=
          hyperop_pos_of_pos (Nat.succ_pos r) (by omega) (m + 1)
        have h1 : hyperop r 4 (hyperop (r + 1) 4 (m + 1)) + 2 ≤
            hyperop r 2 (hyperop (r + 1) 4 (m + 1) + 2) := ih_r hu_pos
        have h2 : hyperop r 2 (hyperop (r + 1) 4 (m + 1) + 2) ≤
            hyperop r 2 (hyperop (r + 1) 2 ((m + 1) + 2)) :=
          (strictMono_hyperop_right h2_sgn).monotone (ih_n (Nat.succ_pos m))
        have h3 : hyperop r 2 (hyperop (r + 1) 2 ((m + 1) + 2)) =
            hyperop (r + 1) 2 ((m + 2) + 2) := by
          symm
          exact hyperop_succ_add_two r 2 (m + 2)
        exact le_trans h1 (le_trans h2 (le_of_eq h3))

/-- At every rank `r ≥ 3`, `hyperop r 2 3 < hyperop r 4 2`. -/
theorem hyperop_two_three_lt_hyperop_four_two {r : ℕ} (hr : 3 ≤ r) :
    hyperop r 2 3 < hyperop r 4 2 := by
  match r, hr with
  | r' + 1, _ =>
    rw [hyperop_succ_add_two r' 2 1, hyperop_two_two (Nat.succ_pos r'),
      hyperop_succ_add_two r' 4 0, hyperop_succ_one]
    exact hyperop_lt_hyperop_left (by omega) (by omega) (by omega)

/-- At every rank `r ≥ 3`, `hyperop r 4 2 < hyperop r 2 4`. -/
theorem hyperop_four_two_lt_hyperop_two_four {r : ℕ} (hr : 3 ≤ r) :
    hyperop r 4 2 < hyperop r 2 4 := by
  have h : hyperop r 4 2 + 2 ≤ hyperop r 2 (2 + 2) :=
    hyperop_four_add_two_le_hyperop_two_add_two hr (n := 2) (by omega)
  change hyperop r 4 2 + 2 ≤ hyperop r 2 4 at h
  omega

private lemma three_pow_mod_two (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

private lemma four_pow_mod_two {m : ℕ} (hm : 1 ≤ m) : 4 ^ m % 2 = 0 := by
  cases m with
  | zero => omega
  | succ n =>
    rw [pow_succ]
    omega

/-- For every rank `r ≥ 3`, the equation `hyperop r a x = hyperop r 4 2` with `1 < a` and `1 < x`
has the unique solution `(a, x) = (4, 2)`. -/
theorem hyperop_eq_hyperop_four_two_iff {r a x : ℕ} (hr : 3 ≤ r) (ha : 1 < a) (hx : 1 < x) :
    hyperop r a x = hyperop r 4 2 ↔ a = 4 ∧ x = 2 := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hr_pos : 0 < r := by omega
  have ha_sgn : sgn r < a := by
    rw [sgn_of_pos hr_pos]
    exact ha
  have h4_sgn : sgn r < 4 := by
    rw [sgn_of_pos hr_pos]
    omega
  have h2_sgn : sgn r < 2 := by
    rw [sgn_of_pos hr_pos]
    omega
  rcases eq_or_ne a 2 with rfl | ha2
  · exfalso
    rcases le_or_gt x 3 with hx3 | hx4
    · have hle : hyperop r 2 x ≤ hyperop r 2 3 := (strictMono_hyperop_right h2_sgn).monotone hx3
      have hlt : hyperop r 2 3 < hyperop r 4 2 := hyperop_two_three_lt_hyperop_four_two hr
      omega
    · have hlt : hyperop r 4 2 < hyperop r 2 4 := hyperop_four_two_lt_hyperop_two_four hr
      have hle : hyperop r 2 4 ≤ hyperop r 2 x := (strictMono_hyperop_right h2_sgn).monotone hx4
      omega
  · rcases eq_or_ne a 3 with rfl | ha3
    · exfalso
      obtain ⟨k, _, hk⟩ :=
        exists_pow_eq_hyperop_of_two_le (r := r) (a := 3) (x := x) (by omega) (by omega) (by omega)
      obtain ⟨m, hm1, hm⟩ :=
        exists_pow_eq_hyperop_of_two_le (r := r) (a := 4) (x := 2) (by omega) (by omega) (by omega)
      have hpow : 3 ^ k = 4 ^ m := hk.symm.trans (heq.trans hm)
      have hmod := congrArg (· % 2) hpow
      rw [three_pow_mod_two k, four_pow_mod_two hm1] at hmod
      omega
    · rcases eq_or_ne a 4 with rfl | ha4
      · exact ⟨rfl, hyperop_right_injective h4_sgn heq⟩
      · exfalso
        have h4a : 4 < a := by omega
        have hle : hyperop r 4 2 ≤ hyperop r 4 x :=
          (strictMono_hyperop_right h4_sgn).monotone (by omega : 2 ≤ x)
        have hlt : hyperop r 4 x < hyperop r a x :=
          hyperop_lt_hyperop_left (r := r) (a := 4) (b := a) (x := x) (by omega) h4a (by omega)
        omega

/-- At every rank `r`, `hyperop r 4 2` is `r`-decomposable. -/
theorem isRDecomposable_hyperop_four_two (r : ℕ) : IsRDecomposable r (hyperop r 4 2) := by
  rw [isRDecomposable_iff_exists]
  exact ⟨4, lt_of_le_of_lt (sgn_le_one r) (by omega),
    2, lt_of_le_of_lt (sgn_le_one r) (by omega), rfl⟩

/-- At every rank `r`, `hyperop r 4 2` is not `r`-prime. -/
theorem not_isRPrime_hyperop_four_two (r : ℕ) : ¬ IsRPrime r (hyperop r 4 2) :=
  (isRDecomposable_hyperop_four_two r).not_isRPrime

/-- For every rank `r ≥ 3`, `hyperop r 4 2` cannot be represented as any `r`-product of
`r`-primes. -/
theorem not_exists_rmul_isRPrime_hyperop_four_two {r : ℕ} (hr : 3 ≤ r) :
    ¬ ∃ v : List ℕ, v ≠ [] ∧ (∀ a ∈ v, IsRPrime r a) ∧ rmul r v = hyperop r 4 2 := by
  rintro ⟨v, hv_ne, hv_p, hv_eq⟩
  induction v using List.reverseRecOn with
  | nil => exact absurd rfl hv_ne
  | append_singleton xs a _ =>
    have ha_p : IsRPrime r a := hv_p a (by simp)
    rw [rmul_concat] at hv_eq
    rcases eq_or_ne xs [] with rfl | hxs_ne
    · rw [rmul_nil, hyperop_sgn_right] at hv_eq
      rw [hv_eq] at ha_p
      exact not_isRPrime_hyperop_four_two r ha_p
    · have hxs : ∀ x ∈ xs, sgn r < x := fun x hx ↦ (hv_p x (List.mem_append_left [a] hx)).sgn_lt
      have hsgn : sgn r = 1 := sgn_of_pos (by omega)
      have ha1 : 1 < a := by simpa only [hsgn] using ha_p.sgn_lt
      have hx1 : 1 < rmul r xs := by simpa only [hsgn] using sgn_lt_rmul hxs_ne hxs
      have ha4 : a = 4 := (hyperop_eq_hyperop_four_two_iff hr ha1 hx1).mp hv_eq |>.1
      subst ha4
      exact not_isRPrime_four (by omega : 0 < r) ha_p

/-- Under tetration (`r = 3`), `hyperop 3 4 2 = 256`. -/
theorem hyperop_three_four_two : hyperop 3 4 2 = 256 := by
  rw [hyperop_three_succ_of_one_le (by omega) (by omega), hyperop_succ_one]
  rfl

/-- Concrete tetration witness: `256` is `3`-decomposable via `hyperop 3 4 2 = 256`. -/
theorem isRDecomposable_three_256 : IsRDecomposable 3 256 := by
  rw [← hyperop_three_four_two]
  exact isRDecomposable_hyperop_four_two 3

/-- Concrete tetration witness: `256` is not `3`-prime. -/
theorem not_isRPrime_three_256 : ¬ IsRPrime 3 256 :=
  isRDecomposable_three_256.not_isRPrime

/-- Concrete tetration counterexample: `256` admits no representation as a `3`-product of
`3`-primes. -/
theorem not_exists_rmul_three_isRPrime_256 :
    ¬ ∃ v : List ℕ, v ≠ [] ∧ (∀ a ∈ v, IsRPrime 3 a) ∧ rmul 3 v = 256 := by
  rw [← hyperop_three_four_two]
  exact not_exists_rmul_isRPrime_hyperop_four_two (by omega)

/-- The rank-`r` decomposability hypothesis fails for every rank `r ≥ 3`, witnessed by
`M = hyperop r 4 2`. -/
theorem not_rDecomposabilityHypothesis_of_three_le {r : ℕ} (hr : 3 ≤ r) :
    ¬ RDecomposabilityHypothesis r := by
  intro h
  have hgt : 1 < hyperop r 4 2 := by
    have h1 := sgn_lt_hyperop (r := r) (a := 4) (x := 2)
      (by rw [sgn_of_pos (by omega)]; omega)
      (by rw [sgn_of_pos (by omega)]; omega)
    simpa only [sgn_of_pos (by omega : 0 < r)] using h1
  obtain ⟨v, hv, _⟩ := h (hyperop r 4 2) hgt
  exact not_exists_rmul_isRPrime_hyperop_four_two hr ⟨v, hv⟩

/-- In particular, the `3`-decomposability hypothesis fails for tetration (`r = 3`). -/
theorem not_rDecomposabilityHypothesis_three : ¬ RDecomposabilityHypothesis 3 :=
  not_rDecomposabilityHypothesis_of_three_le (by omega)

/-! ### Complete rank classification and non-associativity above `1` -/

/-- Across all ranks `r : ℕ`, `RDecomposabilityHypothesis r` holds if and only if `r = 0` or
`r = 2`. -/
@[simp, grind =]
theorem rDecomposabilityHypothesis_iff {r : ℕ} :
    RDecomposabilityHypothesis r ↔ r = 0 ∨ r = 2 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases r with _ | _ | _ | k
    · exact Or.inl rfl
    · exact absurd h not_rDecomposabilityHypothesis_one
    · exact Or.inr rfl
    · exact absurd h (not_rDecomposabilityHypothesis_of_three_le (by omega))
  · rintro (rfl | rfl)
    · exact rDecomposabilityHypothesis_zero
    · exact rDecomposabilityHypothesis_two

/-- Among positive ranks `r > 0`, `RDecomposabilityHypothesis r` holds if and only if `r = 2`. -/
theorem rDecomposabilityHypothesis_iff_of_pos {r : ℕ} (hr : 0 < r) :
    RDecomposabilityHypothesis r ↔ r = 2 := by
  rw [rDecomposabilityHypothesis_iff]
  omega

/-- For every rank `r ≥ 2`, `hyperop r` fails to be associative even on operands strictly
exceeding `1` (witnessed by `(2, 2, 3)` at rank `2` and `(2, 2, 2)` for `r ≥ 3`). -/
theorem hyperop_not_assoc_gt_one_of_two_le {r : ℕ} (hr : 2 ≤ r) :
    ∃ a > 1, ∃ b > 1, ∃ c > 1, hyperop r (hyperop r a b) c ≠ hyperop r a (hyperop r b c) := by
  rcases eq_or_lt_of_le hr with rfl | hr3
  · refine ⟨2, by omega, 2, by omega, 3, by omega, ?_⟩
    rw [hyperop_two_two (by omega), hyperop_two_eq_pow (a := 4) (by omega) 3,
      hyperop_two_eq_pow (a := 2) (by omega) 3,
      hyperop_two_eq_pow (a := 2) (by omega) (2 ^ 3)]
    decide
  · refine ⟨2, by omega, 2, by omega, 2, by omega, ?_⟩
    rw [hyperop_two_two (by omega)]
    exact ne_of_lt (hyperop_four_two_lt_hyperop_two_four hr3)

end Papers.arxiv_2011_08118
