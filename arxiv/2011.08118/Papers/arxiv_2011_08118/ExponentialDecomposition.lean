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

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Nat.Factorization.Defs
public import Papers.arxiv_2011_08118.Divisibility

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Exponential Decomposability and the Biprime Tower Theorem

This module formalizes Section 3 ("The exponential decomposability") of V. Sh. Tlyusten and
V. B. Tlyachev, *On Cross Hyperoperatorial Migration of Properties, Related to Natural Number
Division Operator* (`arXiv:2011.08118v1`), under standard Lean axioms.

We prove the biprime base-peeling lemma for bi-decomposable integers together with the prime
factorization gcd criterion for biprimality, the unsolvability of `a ^ x = b ^ y` over positive
integers for distinct biprimes `a ≠ b` (alongside the `(0, 0)` boundary witness in `ℕ`), and
both forms of the Theorem on exponential bi-decomposability: right-to-left `rmul 2` representations
and top-down right-associated exponential towers `powTower`.

In the source proof of the base-peeling lemma, substituting `d₁ = d₂ ^ c₂` into `D = d₁ ^ D₁` is
printed as `d₂ ^ (c₂ ^ D₁)` at the intermediate step before writing the actual product exponent
`c₂ * D₁`; our formalization uses `(d₂ ^ c₂) ^ D₁ = d₂ ^ (c₂ * D₁)` directly. Likewise, because
Lean's `ℕ` includes `0` whereas the source paper uses `ℕ = {1, 2, …}`, the positive-exponent
hypotheses `0 < x` and `0 < y` are stated explicitly and complemented by exact `iff` versions.

## Main declarations

* `Papers.arxiv_2011_08118.exists_isBiprime_pow_of_isBiDecomposable`: every bi-decomposable
  number `D` has the form `d₀ ^ D₀` with `d₀` biprime and `1 < D₀`.
* `Papers.arxiv_2011_08118.isBiprime_iff_gcd_factorization_eq_one`: a natural number `M > 1`
  is biprime if and only if the gcd of its prime-power exponents equals `1`.
* `Papers.arxiv_2011_08118.pow_ne_pow_of_isBiprime`,
  `Papers.arxiv_2011_08118.pow_eq_pow_iff_of_isBiprime`: for distinct biprimes `a ≠ b`,
  `a ^ x = b ^ y` has no positive solutions in `ℕ` (and holds in `ℕ` iff `x = 0 ∧ y = 0`).
* `Papers.arxiv_2011_08118.powTower`: top-down right-associated exponential tower on `List ℕ`,
  bridged to `rmul 2 u.reverse`.
* `Papers.arxiv_2011_08118.existsUnique_rmul_two_isBiprime`,
  `Papers.arxiv_2011_08118.existsUnique_powTower_isBiprime`,
  `Papers.arxiv_2011_08118.isBiprime_or_existsUnique_rmul_two_length_ge_two`,
  `Papers.arxiv_2011_08118.isBiprime_or_existsUnique_powTower_length_ge_two`:
  Theorem on exponential bi-decomposability (existence and uniqueness of the biprime tower
  decomposition for every `M > 1`).
* `Papers.arxiv_2011_08118.biprimeTower`, `Papers.arxiv_2011_08118.biprimeFactors`: canonical
  top-down and bottom-up biprime tower witnesses with concrete benchmarks at `6`, `9`, `16`, `36`,
  `81`, and `256`.

## Source correspondence

* Biprime base peeling (Lemma 1, , , ):
  `exists_isBiprime_pow_of_isBiDecomposable`, `exists_isBiprime_pow`,
  `isBiprime_pow_iff_eq_one`, `eq_one_iff_isBiprime_of_pow`,
  `isBiprime_iff_gcd_factorization_eq_one`, `exists_isBiprime_pow_gcd_factorization`.
* Exponential Diophantine unsolvability (Lemma 2, , ,
  , , ): `pow_ne_pow_of_isBiprime`,
  `not_exists_pos_pow_eq_pow_of_isBiprime`, `pow_eq_pow_iff_of_isBiprime`,
  `pow_zero_eq_pow_zero_two_three`, `hyperop_two_ne_hyperop_two_of_isBiprime`,
  `hyperop_two_eq_hyperop_two_iff_of_isBiprime`, `existsUnique_isBiprime_pow`,
  `existsUnique_isBiprime_pow_of_isBiDecomposable`.
* Right-associated exponential tower and Theorem on bi-decomposability (Theorem 1,
  , , , ):
  `powTower`, `powTower_eq_rmul_two_reverse`, `rmul_two_eq_powTower_reverse`,
  `powTower_injective_of_isBiprime`, `powTower_lt_powTower_append`,
  `existsUnique_powTower_isBiprime`, `existsUnique_rmul_two_isBiprime`,
  `isBiprime_or_existsUnique_rmul_two_length_ge_two`,
  `isBiprime_or_existsUnique_powTower_length_ge_two`, `biprimeTower`, `biprimeTower_def`,
  `biprimeFactors`, `biprimeFactors_def`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_08118

/-! ### Biprime base peeling and prime-factorization gcd characterization -/

/-- Every bi-decomposable natural number `D` can be written as `D = d₀ ^ D₀` for some biprime
`d₀` and integer `D₀ > 1`. -/
theorem exists_isBiprime_pow_of_isBiDecomposable {D : ℕ} (hD : IsBiDecomposable D) :
    ∃ d₀ D₀ : ℕ, IsBiprime d₀ ∧ 1 < D₀ ∧ D = d₀ ^ D₀ := by
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    obtain ⟨d₁, hd₁, D₁, hD₁, hpow⟩ := isBiDecomposable_iff_exists_pow.mp hD
    rcases isBiprime_or_isBiDecomposable hd₁ with hb | hcomp
    · exact ⟨d₁, D₁, hb, hD₁, hpow.symm⟩
    · have hd₁_lt : d₁ < D := by
        calc
          d₁ = d₁ ^ 1 := (pow_one d₁).symm
          _ < d₁ ^ D₁ := Nat.pow_lt_pow_right hd₁ hD₁
          _ = D := hpow
      obtain ⟨d₀, c, hb₀, hc, hd₁_eq⟩ := ih d₁ hd₁_lt hcomp
      refine ⟨d₀, c * D₁, hb₀, ?_, ?_⟩
      · calc
          1 < c := hc
          _ ≤ c * D₁ := Nat.le_mul_of_pos_right c (lt_trans Nat.zero_lt_one hD₁)
      · calc
          D = d₁ ^ D₁ := hpow.symm
          _ = (d₀ ^ c) ^ D₁ := by rw [hd₁_eq]
          _ = d₀ ^ (c * D₁) := (pow_mul d₀ c D₁).symm

/-- Every natural number `M > 1` admits a representation `M = d₀ ^ D₀` with `d₀` biprime and
`1 ≤ D₀`. -/
theorem exists_isBiprime_pow {M : ℕ} (hM : 1 < M) :
    ∃ d₀ D₀ : ℕ, IsBiprime d₀ ∧ 1 ≤ D₀ ∧ M = d₀ ^ D₀ := by
  rcases isBiprime_or_isBiDecomposable hM with hb | hcomp
  · exact ⟨M, 1, hb, le_rfl, (pow_one M).symm⟩
  · obtain ⟨d₀, D₀, hb, hD₀, heq⟩ := exists_isBiprime_pow_of_isBiDecomposable hcomp
    exact ⟨d₀, D₀, hb, Nat.le_of_lt hD₀, heq⟩

/-- When `d₀` is biprime, `d₀ ^ D₀` is biprime if and only if `D₀ = 1`. -/
@[simp, grind =]
theorem isBiprime_pow_iff_eq_one {d₀ D₀ : ℕ} (hb : IsBiprime d₀) :
    IsBiprime (d₀ ^ D₀) ↔ D₀ = 1 := by
  refine ⟨fun hpow ↦ hpow.eq_one_of_pow_eq hb.one_lt rfl, ?_⟩
  rintro rfl
  simpa using hb

/-- When `M = d₀ ^ D₀` with `d₀` biprime, `D₀ = 1` holds if and only if `M` is biprime. -/
theorem eq_one_iff_isBiprime_of_pow {M d₀ D₀ : ℕ} (hb : IsBiprime d₀) (hM : M = d₀ ^ D₀) :
    D₀ = 1 ↔ IsBiprime M := by
  rw [hM, isBiprime_pow_iff_eq_one hb]

/-- For every natural number `M > 1`, the gcd of its prime-factor multiplicities is positive. -/
theorem gcd_factorization_pos_of_one_lt {M : ℕ} (hM : 1 < M) :
    0 < M.primeFactors.gcd M.factorization := by
  have hM0 : M ≠ 0 := by omega
  have hp_mem : M.minFac ∈ M.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd M, hM0⟩
  have hfac_ne : M.factorization M.minFac ≠ 0 := Nat.factorization_minFac_ne_zero hM
  exact Nat.pos_of_ne_zero (Finset.gcd_ne_zero_iff.mpr ⟨M.minFac, hp_mem, hfac_ne⟩)

/-- Dividing every prime valuation of `M > 1` by the gcd `g` of all its prime valuations yields a
base `d` whose `g`-th power equals `M`. -/
theorem pow_gcd_factorization_eq_self {M : ℕ} (hM : 1 < M) :
    (∏ p ∈ M.primeFactors,
        p ^ (M.factorization p / M.primeFactors.gcd M.factorization)) ^
      (M.primeFactors.gcd M.factorization) = M := by
  set g := M.primeFactors.gcd M.factorization
  rw [← Finset.prod_pow]
  calc
    ∏ p ∈ M.primeFactors, (p ^ (M.factorization p / g)) ^ g
        = ∏ p ∈ M.primeFactors, p ^ (M.factorization p / g * g) := by
          refine Finset.prod_congr rfl fun p _ ↦ ?_
          rw [← pow_mul]
    _ = ∏ p ∈ M.primeFactors, p ^ M.factorization p := by
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          rw [Nat.div_mul_cancel (Finset.gcd_dvd hp)]
    _ = M := (Nat.prod_primeFactors_pow_factorization (by omega)).symm

/-- For every `M > 1`, setting `g = M.primeFactors.gcd M.factorization` and
`d = ∏ p ∈ M.primeFactors, p ^ (M.factorization p / g)` gives an explicit base-peeling pair with
`d` biprime, `0 < g`, and `d ^ g = M`. -/
theorem exists_isBiprime_pow_gcd_factorization {M : ℕ} (hM : 1 < M) :
    let g := M.primeFactors.gcd M.factorization
    let d := ∏ p ∈ M.primeFactors, p ^ (M.factorization p / g)
    IsBiprime d ∧ 0 < g ∧ d ^ g = M := by
  set g := M.primeFactors.gcd M.factorization
  set d := ∏ p ∈ M.primeFactors, p ^ (M.factorization p / g)
  have hg_pos : 0 < g := gcd_factorization_pos_of_one_lt hM
  have hd_pow : d ^ g = M := pow_gcd_factorization_eq_self hM
  have hd_gt : 1 < d := by
    by_contra hle
    have hpow := Nat.pow_le_pow_left (by omega : d ≤ 1) g
    rw [one_pow, hd_pow] at hpow
    omega
  refine ⟨?_, hg_pos, hd_pow⟩
  rw [isBiprime_iff_forall_pow_ne]
  refine ⟨hd_gt, fun a _ x hx hax ↦ ?_⟩
  have hm_eq : a ^ (x * g) = M := by
    rw [pow_mul, hax, hd_pow]
  have hxg_dvd : x * g ∣ g := by
    refine Finset.dvd_gcd fun p _ ↦ ?_
    have hp : M.factorization p = x * g * a.factorization p := by
      rw [← hm_eq, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hp]
    exact dvd_mul_right (x * g) _
  have hle : x * g ≤ g := Nat.le_of_dvd hg_pos hxg_dvd
  have hlt : g < x * g := lt_mul_of_one_lt_left hg_pos hx
  omega

/-- A natural number `M > 1` is biprime if and only if the gcd of its prime-factor multiplicities
equals `1`. -/
theorem isBiprime_iff_gcd_factorization_eq_one {M : ℕ} (hM : 1 < M) :
    IsBiprime M ↔ M.primeFactors.gcd M.factorization = 1 := by
  obtain ⟨hd_bp, _, hd_pow⟩ := exists_isBiprime_pow_gcd_factorization hM
  set g := M.primeFactors.gcd M.factorization
  set d := ∏ p ∈ M.primeFactors, p ^ (M.factorization p / g)
  change IsBiprime d at hd_bp
  change d ^ g = M at hd_pow
  refine ⟨fun hMp ↦ hMp.eq_one_of_pow_eq hd_bp.one_lt hd_pow, fun hg1 ↦ ?_⟩
  have hdm : d = M := by
    calc
      d = d ^ 1 := (pow_one d).symm
      _ = d ^ g := congrArg (d ^ ·) hg1.symm
      _ = M := hd_pow
  exact hdm ▸ hd_bp

/-- A natural number `M > 1` is bi-decomposable if and only if the gcd of its prime-factor
multiplicities strictly exceeds `1`. -/
theorem isBiDecomposable_iff_one_lt_gcd_factorization {M : ℕ} (hM : 1 < M) :
    IsBiDecomposable M ↔ 1 < M.primeFactors.gcd M.factorization := by
  have hg_pos : 0 < M.primeFactors.gcd M.factorization := gcd_factorization_pos_of_one_lt hM
  rw [← not_iff_not, not_lt]
  have hle : M.primeFactors.gcd M.factorization ≤ 1 ↔
      M.primeFactors.gcd M.factorization = 1 := by omega
  rw [hle, ← isBiprime_iff_gcd_factorization_eq_one hM, isBiprime_iff_not_isBiDecomposable]
  simp [hM]

/-! ### Unsolvability of `a ^ x = b ^ y` for distinct biprimes and uniqueness of base peeling -/

/-- For any two distinct biprimes `a ≠ b` and positive integers `x, y > 0`, `a ^ x ≠ b ^ y`. -/
theorem pow_ne_pow_of_isBiprime {a b : ℕ} (ha : IsBiprime a) (hb : IsBiprime b) (hab : a ≠ b)
    {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : a ^ x ≠ b ^ y := by
  intro heq
  obtain ⟨c, hca, hcb⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hx.ne') heq
  have hg_pos : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_left y hx
  have hx_div : 1 ≤ x / Nat.gcd x y := Nat.div_pos (Nat.gcd_le_left y hx) hg_pos
  have hy_div : 1 ≤ y / Nat.gcd x y := Nat.div_pos (Nat.gcd_le_right x hy) hg_pos
  have hc : 1 < c := by
    by_contra hle
    have hpow := Nat.pow_le_pow_left (by omega : c ≤ 1) (y / Nat.gcd x y)
    rw [one_pow, ← hca] at hpow
    exact absurd hpow (not_le_of_gt ha.one_lt)
  have hnc := areRCoprime_two_iff.mp (areRCoprime_two_of_isBiprime ha hb hab)
  exact hnc ⟨c, hc, y / Nat.gcd x y, hy_div, x / Nat.gcd x y, hx_div, hca.symm, hcb.symm⟩

/-- There do not exist positive integers `x, y > 0` satisfying `a ^ x = b ^ y` for distinct
biprimes `a ≠ b`. -/
theorem not_exists_pos_pow_eq_pow_of_isBiprime {a b : ℕ} (ha : IsBiprime a) (hb : IsBiprime b)
    (hab : a ≠ b) : ¬ ∃ x > 0, ∃ y > 0, a ^ x = b ^ y := by
  rintro ⟨x, hx, y, hy, heq⟩
  exact pow_ne_pow_of_isBiprime ha hb hab hx hy heq

/-- Over `ℕ` (including `0`), `a ^ x = b ^ y` holds for distinct biprimes `a ≠ b` if and only if
`x = 0 ∧ y = 0`. -/
theorem pow_eq_pow_iff_of_isBiprime {a b : ℕ} (ha : IsBiprime a) (hb : IsBiprime b) (hab : a ≠ b)
    {x y : ℕ} : a ^ x = b ^ y ↔ x = 0 ∧ y = 0 := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx0
    · refine ⟨rfl, ?_⟩
      by_contra hy0
      have hgt : 1 < b ^ y := Nat.one_lt_pow hy0 hb.one_lt
      rw [pow_zero] at heq
      omega
    · have hx : 0 < x := Nat.pos_of_ne_zero hx0
      have hgt : 1 < a ^ x := Nat.one_lt_pow hx0 ha.one_lt
      have hy : 0 < y := by
        by_contra hy0
        have hy_eq : y = 0 := by omega
        rw [hy_eq, pow_zero] at heq
        omega
      exact absurd heq (pow_ne_pow_of_isBiprime ha hb hab hx hy)
  · rintro ⟨rfl, rfl⟩
    simp

/-- Concrete zero-exponent boundary witness in `ℕ`: `2` and `3` are distinct biprimes satisfying
`2 ^ 0 = 3 ^ 0`. -/
theorem pow_zero_eq_pow_zero_two_three :
    IsBiprime 2 ∧ IsBiprime 3 ∧ (2 : ℕ) ≠ 3 ∧ (2 : ℕ) ^ 0 = 3 ^ 0 :=
  ⟨isBiprime_two, isBiprime_three, by decide, rfl⟩

/-- For any two distinct biprimes `a ≠ b` and positive integers `x, y > 0`,
`hyperop 2 a x ≠ hyperop 2 b y`. -/
theorem hyperop_two_ne_hyperop_two_of_isBiprime {a b : ℕ} (ha : IsBiprime a) (hb : IsBiprime b)
    (hab : a ≠ b) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    hyperop 2 a x ≠ hyperop 2 b y := by
  rw [hyperop_two_eq_pow (lt_trans Nat.zero_lt_one ha.one_lt),
    hyperop_two_eq_pow (lt_trans Nat.zero_lt_one hb.one_lt)]
  exact pow_ne_pow_of_isBiprime ha hb hab hx hy

/-- Hyperoperator rank-`2` form of the Diophantine unsolvability statement: for distinct biprimes
`a ≠ b`, `hyperop 2 a x = hyperop 2 b y` holds over `ℕ` if and only if `x = 0 ∧ y = 0`. -/
theorem hyperop_two_eq_hyperop_two_iff_of_isBiprime {a b : ℕ} (ha : IsBiprime a) (hb : IsBiprime b)
    (hab : a ≠ b) {x y : ℕ} : hyperop 2 a x = hyperop 2 b y ↔ x = 0 ∧ y = 0 := by
  rw [hyperop_two_eq_pow (lt_trans Nat.zero_lt_one ha.one_lt),
    hyperop_two_eq_pow (lt_trans Nat.zero_lt_one hb.one_lt)]
  exact pow_eq_pow_iff_of_isBiprime ha hb hab

/-- Uniqueness of the biprime base-peeling representation for every natural number `M > 1`. -/
theorem existsUnique_isBiprime_pow {M : ℕ} (hM : 1 < M) :
    ∃! p : ℕ × ℕ, IsBiprime p.1 ∧ 1 ≤ p.2 ∧ M = p.1 ^ p.2 := by
  obtain ⟨d₀, D₀, hb, hD₀, heq⟩ := exists_isBiprime_pow hM
  refine ⟨(d₀, D₀), ⟨hb, hD₀, heq⟩, fun ⟨a, x⟩ ⟨ha, hx, hax⟩ ↦ ?_⟩
  have hpow : a ^ x = d₀ ^ D₀ := hax.symm.trans heq
  have had : a = d₀ := by
    by_contra hne
    exact pow_ne_pow_of_isBiprime ha hb hne
      (lt_of_lt_of_le Nat.zero_lt_one hx) (lt_of_lt_of_le Nat.zero_lt_one hD₀) hpow
  subst had
  have hxD : x = D₀ := Nat.pow_right_injective ha.one_lt hpow
  subst hxD
  rfl

/-- Uniqueness of the biprime base-peeling representation for every bi-decomposable number `D`. -/
theorem existsUnique_isBiprime_pow_of_isBiDecomposable {D : ℕ} (hD : IsBiDecomposable D) :
    ∃! p : ℕ × ℕ, IsBiprime p.1 ∧ 1 < p.2 ∧ D = p.1 ^ p.2 := by
  obtain ⟨d₀, D₀, hb, hD₀, heq⟩ := exists_isBiprime_pow_of_isBiDecomposable hD
  refine ⟨(d₀, D₀), ⟨hb, hD₀, heq⟩, fun ⟨a, x⟩ ⟨ha, hx, hax⟩ ↦ ?_⟩
  exact (existsUnique_isBiprime_pow hD.one_lt).unique
    ⟨ha, Nat.le_of_lt hx, hax⟩ ⟨hb, Nat.le_of_lt hD₀, heq⟩

/-! ### Top-down exponential towers and the Theorem on exponential bi-decomposability -/

/-- Top-down right-associated exponential tower on a list `[a₁, …, aₛ]`, evaluating
`a₁ ^ (a₂ ^ (… ^ aₛ))` with empty-list base value `1`. -/
def powTower : List ℕ → ℕ
  | [] => 1
  | a :: u => a ^ powTower u

/-- Unfolding characterization of `powTower` as a right fold over exponentiation. -/
theorem powTower_def (u : List ℕ) : powTower u = u.foldr (· ^ ·) 1 := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [powTower, ih]

@[simp, grind =]
theorem powTower_nil : powTower [] = 1 := by
  rfl

@[simp, grind =]
theorem powTower_cons (a : ℕ) (u : List ℕ) : powTower (a :: u) = a ^ powTower u := by
  rfl

/-- Evaluating `powTower` on a singleton `[a]` returns `a`. -/
@[grind =]
theorem powTower_singleton (a : ℕ) : powTower [a] = a := by
  simp

/-- Top-down exponential towers agree with the rank-`2` multiplicator `rmul 2` on the reversed
list whenever every entry is positive. -/
theorem powTower_eq_rmul_two_reverse {u : List ℕ} (hu : ∀ a ∈ u, 0 < a) :
    powTower u = rmul 2 u.reverse := by
  induction u with
  | nil => simp
  | cons a u ih =>
    have ha : 0 < a := hu a List.mem_cons_self
    have hu' : ∀ x ∈ u, 0 < x := fun x hx ↦ hu x (List.mem_cons_of_mem a hx)
    rw [powTower_cons, ih hu', rmul_cons_reverse, hyperop_two_eq_pow ha]

/-- Reversing the list converts the rank-`2` multiplicator `rmul 2 v` into `powTower v.reverse`
whenever every entry of `v` is positive. -/
theorem rmul_two_eq_powTower_reverse {v : List ℕ} (hv : ∀ a ∈ v, 0 < a) :
    rmul 2 v = powTower v.reverse := by
  have hv' : ∀ a ∈ v.reverse, 0 < a := fun a ha ↦ hv a (List.mem_reverse.mp ha)
  rw [powTower_eq_rmul_two_reverse hv', List.reverse_reverse]

/-- Zero-boundary sharpness: `powTower [0, 2] = 0` differs from `rmul 2 [0, 2].reverse = 1`
because `hyperop 2 0 2 = 1 ≠ 0 ^ 2`. -/
theorem powTower_zero_two_ne_rmul_two : powTower [0, 2] ≠ rmul 2 [0, 2].reverse := by
  rw [powTower_cons, powTower_singleton, List.reverse_cons, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, rmul_pair, hyperop_succ_add_two 1 0 0, hyperop_succ_one,
    hyperop_succ_zero]
  decide

/-- Every exponential tower of positive integers is positive. -/
theorem powTower_pos {u : List ℕ} (hu : ∀ a ∈ u, 0 < a) : 0 < powTower u := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [powTower_cons]
    exact Nat.pow_pos (hu a List.mem_cons_self)

/-- Every nonempty exponential tower whose entries strictly exceed `1` strictly exceeds `1`. -/
theorem one_lt_powTower {u : List ℕ} (hne : u ≠ []) (hu : ∀ a ∈ u, 1 < a) : 1 < powTower u := by
  cases u with
  | nil => exact absurd rfl hne
  | cons a v =>
    rw [powTower_cons]
    have ha : 1 < a := hu a List.mem_cons_self
    have hv : 0 < powTower v :=
      powTower_pos fun x hx ↦ lt_trans Nat.zero_lt_one (hu x (List.mem_cons_of_mem a hx))
    exact Nat.one_lt_pow hv.ne' ha

/-- Prefix-extension strict inequality: appending `M > 1` to the top of any nonempty tower with
entries strictly greater than `1` strictly increases its value. -/
theorem powTower_lt_powTower_append {u : List ℕ} {M : ℕ}
    (hu_ne : u ≠ []) (hu : ∀ a ∈ u, 1 < a) (hM : 1 < M) :
    powTower u < powTower (u ++ [M]) := by
  induction u with
  | nil => exact absurd rfl hu_ne
  | cons a v ih =>
    have ha : 1 < a := hu a List.mem_cons_self
    rcases eq_or_ne v [] with rfl | hv_ne
    · simpa using Nat.pow_lt_pow_right ha hM
    · have hv : ∀ x ∈ v, 1 < x := fun x hx ↦ hu x (List.mem_cons_of_mem a hx)
      rw [List.cons_append, powTower_cons, powTower_cons]
      exact Nat.pow_lt_pow_right ha (ih hv_ne hv)

/-- A nonempty biprime exponential tower evaluates to a biprime `b` if and only if the tower is
the singleton `[b]`. -/
theorem powTower_eq_isBiprime_iff {u : List ℕ} {b : ℕ}
    (hne : u ≠ []) (hu : ∀ a ∈ u, IsBiprime a) (hb : IsBiprime b) :
    powTower u = b ↔ u = [b] := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · cases u with
    | nil => exact absurd rfl hne
    | cons a v =>
      have ha : IsBiprime a := hu a List.mem_cons_self
      rcases eq_or_ne v [] with rfl | hv_ne
      · rw [powTower_singleton] at heq
        rw [heq]
      · have hv : ∀ x ∈ v, 1 < x :=
          fun x hx ↦ (hu x (List.mem_cons_of_mem a hx)).one_lt
        have hv_gt : 1 < powTower v := one_lt_powTower hv_ne hv
        rw [powTower_cons] at heq
        have h1 : powTower v = 1 := hb.eq_one_of_pow_eq ha.one_lt heq
        omega
  · rintro rfl
    exact powTower_singleton b

/-- Injectivity of `powTower` on nonempty lists of biprimes. -/
theorem powTower_injective_of_isBiprime {u w : List ℕ}
    (hu_ne : u ≠ []) (hw_ne : w ≠ [])
    (hu : ∀ a ∈ u, IsBiprime a) (hw : ∀ b ∈ w, IsBiprime b)
    (heq : powTower u = powTower w) : u = w := by
  induction u generalizing w with
  | nil => exact absurd rfl hu_ne
  | cons a u' ih =>
    cases w with
    | nil => exact absurd rfl hw_ne
    | cons b w' =>
      have ha : IsBiprime a := hu a List.mem_cons_self
      have hb : IsBiprime b := hw b List.mem_cons_self
      have hu' : ∀ x ∈ u', IsBiprime x := fun x hx ↦ hu x (List.mem_cons_of_mem a hx)
      have hw' : ∀ x ∈ w', IsBiprime x := fun x hx ↦ hw x (List.mem_cons_of_mem b hx)
      rcases eq_or_ne u' [] with rfl | hu'_ne
      · rw [powTower_singleton] at heq
        have hbw : powTower (b :: w') = a := heq.symm
        exact ((powTower_eq_isBiprime_iff (List.cons_ne_nil b w') hw ha).mp hbw).symm
      · rcases eq_or_ne w' [] with rfl | hw'_ne
        · rw [powTower_singleton] at heq
          exact (powTower_eq_isBiprime_iff (List.cons_ne_nil a u') hu hb).mp heq
        · have hu'_gt : 1 < powTower u' :=
            one_lt_powTower hu'_ne fun x hx ↦ (hu' x hx).one_lt
          have hw'_gt : 1 < powTower w' :=
            one_lt_powTower hw'_ne fun x hx ↦ (hw' x hx).one_lt
          rw [powTower_cons, powTower_cons] at heq
          have hab : a = b := by
            by_contra hne
            exact pow_ne_pow_of_isBiprime ha hb hne
              (lt_trans Nat.zero_lt_one hu'_gt) (lt_trans Nat.zero_lt_one hw'_gt) heq
          subst hab
          have htail : powTower u' = powTower w' := Nat.pow_right_injective ha.one_lt heq
          rw [ih hu'_ne hw'_ne hu' hw' htail]

/-- Existence of a nonempty top-down biprime exponential tower representing any natural number
`M > 1`. -/
theorem exists_powTower_isBiprime {M : ℕ} (hM : 1 < M) :
    ∃ u : List ℕ, u ≠ [] ∧ (∀ a ∈ u, IsBiprime a) ∧ powTower u = M := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    rcases isBiprime_or_isBiDecomposable hM with hbp | hcomp
    · refine ⟨[M], List.cons_ne_nil M [], ?_, powTower_singleton M⟩
      intro a ha
      rw [List.mem_singleton.mp ha]
      exact hbp
    · obtain ⟨a, M₁, ha, hM₁, rfl⟩ := exists_isBiprime_pow_of_isBiDecomposable hcomp
      have hM₁_lt : M₁ < a ^ M₁ := Nat.lt_pow_self ha.one_lt
      obtain ⟨u, hu_ne, hu_bp, hu_eq⟩ := ih M₁ hM₁_lt hM₁
      refine ⟨a :: u, List.cons_ne_nil a u, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxu
        · exact ha
        · exact hu_bp x hxu
      · rw [powTower_cons, hu_eq]

/-- Theorem on exponential bi-decomposability (top-down exponential tower form): every natural
number `M > 1` has a unique nonempty list `u` of biprimes such that `powTower u = M`. -/
theorem existsUnique_powTower_isBiprime {M : ℕ} (hM : 1 < M) :
    ∃! u : List ℕ, u ≠ [] ∧ (∀ a ∈ u, IsBiprime a) ∧ powTower u = M := by
  obtain ⟨u, hu_ne, hu_bp, hu_eq⟩ := exists_powTower_isBiprime hM
  refine ⟨u, ⟨hu_ne, hu_bp, hu_eq⟩, fun w ⟨hw_ne, hw_bp, hw_eq⟩ ↦ ?_⟩
  exact powTower_injective_of_isBiprime hw_ne hu_ne hw_bp hu_bp (hw_eq.trans hu_eq.symm)

/-- Theorem on exponential bi-decomposability (`rmul 2` bottom-up form): every natural number
`M > 1` has a unique nonempty list `v` of biprimes such that `rmul 2 v = M`. -/
theorem existsUnique_rmul_two_isBiprime {M : ℕ} (hM : 1 < M) :
    ∃! v : List ℕ, v ≠ [] ∧ (∀ a ∈ v, IsBiprime a) ∧ rmul 2 v = M := by
  obtain ⟨u, ⟨hu_ne, hu_bp, hu_eq⟩, hu_uniq⟩ := existsUnique_powTower_isBiprime hM
  refine ⟨u.reverse, ⟨List.reverse_ne_nil_iff.mpr hu_ne, ?_, ?_⟩, fun w ⟨hw_ne, hw_bp, hw_eq⟩ ↦ ?_⟩
  · intro a ha
    exact hu_bp a (List.mem_reverse.mp ha)
  · have hu_pos : ∀ a ∈ u, 0 < a := fun a ha ↦ lt_trans Nat.zero_lt_one (hu_bp a ha).one_lt
    rw [← powTower_eq_rmul_two_reverse hu_pos, hu_eq]
  · have hw_pos : ∀ a ∈ w, 0 < a := fun a ha ↦ lt_trans Nat.zero_lt_one (hw_bp a ha).one_lt
    have hw_rev_eq : powTower w.reverse = M := by
      rw [← rmul_two_eq_powTower_reverse hw_pos, hw_eq]
    have hw_rev_bp : ∀ a ∈ w.reverse, IsBiprime a := fun a ha ↦ hw_bp a (List.mem_reverse.mp ha)
    have hrev : w.reverse = u :=
      hu_uniq w.reverse ⟨List.reverse_ne_nil_iff.mpr hw_ne, hw_rev_bp, hw_rev_eq⟩
    calc
      w = w.reverse.reverse := (List.reverse_reverse w).symm
      _ = u.reverse := congrArg List.reverse hrev

/-- Split form of the Theorem on exponential bi-decomposability: every natural number `M > 1`
either is biprime itself (with unique biprime `rmul 2` representation `[M]`) or admits a unique
biprime `rmul 2` representation of length at least `2`. -/
theorem isBiprime_or_existsUnique_rmul_two_length_ge_two {M : ℕ} (hM : 1 < M) :
    (IsBiprime M ∧
      ∀ v : List ℕ, v ≠ [] → (∀ a ∈ v, IsBiprime a) → rmul 2 v = M → v = [M]) ∨
    (¬ IsBiprime M ∧
      ∃! v : List ℕ, 2 ≤ v.length ∧ (∀ a ∈ v, IsBiprime a) ∧ rmul 2 v = M) := by
  obtain ⟨v, ⟨hv_ne, hv_bp, hv_eq⟩, hv_uniq⟩ := existsUnique_rmul_two_isBiprime hM
  rcases isBiprime_or_isBiDecomposable hM with hbp | hcomp
  · refine Or.inl ⟨hbp, fun w hw_ne hw_bp hw_eq ↦ ?_⟩
    have hw_v : w = v := hv_uniq w ⟨hw_ne, hw_bp, hw_eq⟩
    have hm_v : [M] = v :=
      hv_uniq [M] ⟨List.cons_ne_nil M [], by simpa using hbp, rmul_singleton 2 M⟩
    exact hw_v.trans hm_v.symm
  · refine Or.inr ⟨hcomp.not_isBiprime, v, ⟨?_, hv_bp, hv_eq⟩, fun w ⟨hw_len, hw_bp, hw_eq⟩ ↦ ?_⟩
    · by_contra hlt
      have hlen1 : v.length = 1 := by
        have hpos : 0 < v.length := List.length_pos_of_ne_nil hv_ne
        omega
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen1
      rw [rmul_singleton] at hv_eq
      subst hv_eq
      exact hcomp.not_isBiprime (hv_bp a List.mem_cons_self)
    · have hw_ne : w ≠ [] := by
        intro hw_nil
        subst hw_nil
        simp at hw_len
      exact hv_uniq w ⟨hw_ne, hw_bp, hw_eq⟩

/-- Split top-down form of exponential bi-decomposability: every natural number `M > 1` either is
biprime itself (with unique biprime `powTower` representation `[M]`) or admits a unique biprime
`powTower` representation of length at least `2`. -/
theorem isBiprime_or_existsUnique_powTower_length_ge_two {M : ℕ} (hM : 1 < M) :
    (IsBiprime M ∧
      ∀ u : List ℕ, u ≠ [] → (∀ a ∈ u, IsBiprime a) → powTower u = M → u = [M]) ∨
    (¬ IsBiprime M ∧
      ∃! u : List ℕ, 2 ≤ u.length ∧ (∀ a ∈ u, IsBiprime a) ∧ powTower u = M) := by
  obtain ⟨u, ⟨hu_ne, hu_bp, hu_eq⟩, hu_uniq⟩ := existsUnique_powTower_isBiprime hM
  rcases isBiprime_or_isBiDecomposable hM with hbp | hcomp
  · refine Or.inl ⟨hbp, fun w hw_ne hw_bp hw_eq ↦ ?_⟩
    have hw_u : w = u := hu_uniq w ⟨hw_ne, hw_bp, hw_eq⟩
    have hm_u : [M] = u :=
      hu_uniq [M] ⟨List.cons_ne_nil M [], by simpa using hbp, powTower_singleton M⟩
    exact hw_u.trans hm_u.symm
  · refine Or.inr ⟨hcomp.not_isBiprime, u, ⟨?_, hu_bp, hu_eq⟩, fun w ⟨hw_len, hw_bp, hw_eq⟩ ↦ ?_⟩
    · by_contra hlt
      have hlen1 : u.length = 1 := by
        have hpos : 0 < u.length := List.length_pos_of_ne_nil hu_ne
        omega
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen1
      rw [powTower_singleton] at hu_eq
      subst hu_eq
      exact hcomp.not_isBiprime (hu_bp a List.mem_cons_self)
    · have hw_ne : w ≠ [] := by
        intro hw_nil
        subst hw_nil
        simp at hw_len
      exact hu_uniq w ⟨hw_ne, hw_bp, hw_eq⟩

/-! ### Canonical biprime tower witnesses and intended-domain benchmarks -/

/-- The canonical top-down biprime exponential tower `biprimeTower M` for `M : ℕ` (returning `[]`
when `M ≤ 1`). -/
noncomputable def biprimeTower (M : ℕ) : List ℕ :=
  if hM : 1 < M then Classical.choose (exists_powTower_isBiprime hM) else []

/-- Unfolding characterization of `biprimeTower`. -/
theorem biprimeTower_def (M : ℕ) :
    biprimeTower M =
      if hM : 1 < M then Classical.choose (exists_powTower_isBiprime hM) else [] := by
  rfl

/-- The canonical bottom-up biprime factor sequence `biprimeFactors M` matching
`rmul 2 (biprimeFactors M) = M` for `M > 1`. -/
noncomputable def biprimeFactors (M : ℕ) : List ℕ :=
  (biprimeTower M).reverse

/-- Unfolding characterization of `biprimeFactors` as `(biprimeTower M).reverse`. -/
theorem biprimeFactors_def (M : ℕ) : biprimeFactors M = (biprimeTower M).reverse := by
  rfl

/-- For `M ≤ 1`, `biprimeTower M` defaults to `[]`. -/
theorem biprimeTower_of_le_one {M : ℕ} (hM : M ≤ 1) : biprimeTower M = [] := by
  have hnot : ¬ 1 < M := by omega
  simp [biprimeTower, hnot]

/-- For `M ≤ 1`, `biprimeFactors M` defaults to `[]`. -/
theorem biprimeFactors_of_le_one {M : ℕ} (hM : M ≤ 1) : biprimeFactors M = [] := by
  simp [biprimeFactors_def, biprimeTower_of_le_one hM]

/-- Specification of `biprimeTower M` for every `M > 1`: it is nonempty, consists entirely of
biprimes, and evaluates under `powTower` to `M`. -/
theorem biprimeTower_spec {M : ℕ} (hM : 1 < M) :
    biprimeTower M ≠ [] ∧ (∀ a ∈ biprimeTower M, IsBiprime a) ∧ powTower (biprimeTower M) = M := by
  simpa [biprimeTower, hM] using Classical.choose_spec (exists_powTower_isBiprime hM)

/-- For every `M > 1`, `biprimeTower M` is nonempty. -/
theorem biprimeTower_ne_nil {M : ℕ} (hM : 1 < M) : biprimeTower M ≠ [] :=
  (biprimeTower_spec hM).1

/-- Every entry of `biprimeTower M` is biprime. -/
theorem isBiprime_of_mem_biprimeTower {M a : ℕ} (ha : a ∈ biprimeTower M) : IsBiprime a := by
  by_cases hM : 1 < M
  · exact (biprimeTower_spec hM).2.1 a ha
  · simp [biprimeTower_of_le_one (by omega : M ≤ 1)] at ha

/-- For every `M > 1`, `powTower (biprimeTower M) = M`. -/
@[simp, grind =]
theorem powTower_biprimeTower {M : ℕ} (hM : 1 < M) : powTower (biprimeTower M) = M :=
  (biprimeTower_spec hM).2.2

/-- Characterization of `biprimeTower M = u` for `M > 1` as being a nonempty biprime tower
evaluating to `M`. -/
theorem biprimeTower_eq_iff {M : ℕ} (hM : 1 < M) {u : List ℕ} :
    biprimeTower M = u ↔ u ≠ [] ∧ (∀ a ∈ u, IsBiprime a) ∧ powTower u = M := by
  refine ⟨?_, fun hu ↦ ?_⟩
  · rintro rfl
    exact biprimeTower_spec hM
  · exact (existsUnique_powTower_isBiprime hM).unique (biprimeTower_spec hM) hu

/-- Any nonempty list `u` of biprimes with `powTower u = M` equals `biprimeTower M`. -/
theorem eq_biprimeTower_of_powTower {M : ℕ} {u : List ℕ}
    (hne : u ≠ []) (hu : ∀ a ∈ u, IsBiprime a) (heq : powTower u = M) :
    biprimeTower M = u := by
  have hM : 1 < M := by
    rw [← heq]
    exact one_lt_powTower hne fun a ha ↦ (hu a ha).one_lt
  exact (biprimeTower_eq_iff hM).mpr ⟨hne, hu, heq⟩

/-- If `M` is biprime, then `biprimeTower M = [M]`. -/
theorem biprimeTower_singleton_of_isBiprime {M : ℕ} (hM : IsBiprime M) :
    biprimeTower M = [M] :=
  eq_biprimeTower_of_powTower (List.cons_ne_nil M []) (by simpa using hM) (powTower_singleton M)

/-- `biprimeTower M = [M]` holds if and only if `M` is biprime. -/
@[simp, grind =]
theorem biprimeTower_eq_singleton_iff {M : ℕ} : biprimeTower M = [M] ↔ IsBiprime M := by
  refine ⟨fun h ↦ ?_, biprimeTower_singleton_of_isBiprime⟩
  have hmem : M ∈ biprimeTower M := by simp [h]
  exact isBiprime_of_mem_biprimeTower hmem

/-- Recursive step for `biprimeTower`: for a biprime `a` and `1 < x`,
`biprimeTower (a ^ x) = a :: biprimeTower x`. -/
theorem biprimeTower_pow_of_isBiprime {a x : ℕ} (ha : IsBiprime a) (hx : 1 < x) :
    biprimeTower (a ^ x) = a :: biprimeTower x := by
  obtain ⟨hx_ne, hx_bp, hx_eq⟩ := biprimeTower_spec hx
  refine eq_biprimeTower_of_powTower (List.cons_ne_nil a _) ?_ ?_
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hbx
    · exact ha
    · exact hx_bp b hbx
  · rw [powTower_cons, hx_eq]

/-- Specification of `biprimeFactors M` for every `M > 1`: it is nonempty, consists entirely of
biprimes, and evaluates under `rmul 2` to `M`. -/
theorem biprimeFactors_spec {M : ℕ} (hM : 1 < M) :
    biprimeFactors M ≠ [] ∧ (∀ a ∈ biprimeFactors M, IsBiprime a) ∧
      rmul 2 (biprimeFactors M) = M := by
  obtain ⟨h_ne, h_bp, h_eq⟩ := biprimeTower_spec hM
  have h_pos : ∀ a ∈ biprimeTower M, 0 < a :=
    fun a ha ↦ lt_trans Nat.zero_lt_one (h_bp a ha).one_lt
  refine ⟨?_, fun a ha ↦ ?_, ?_⟩
  · simpa [biprimeFactors_def] using h_ne
  · exact h_bp a (List.mem_reverse.mp (by simpa [biprimeFactors_def] using ha))
  · rw [biprimeFactors_def, ← powTower_eq_rmul_two_reverse h_pos, h_eq]

/-- For every `M > 1`, `biprimeFactors M` is nonempty. -/
theorem biprimeFactors_ne_nil {M : ℕ} (hM : 1 < M) : biprimeFactors M ≠ [] :=
  (biprimeFactors_spec hM).1

/-- Every entry of `biprimeFactors M` is biprime. -/
theorem isBiprime_of_mem_biprimeFactors {M a : ℕ} (ha : a ∈ biprimeFactors M) : IsBiprime a := by
  rw [biprimeFactors_def, List.mem_reverse] at ha
  exact isBiprime_of_mem_biprimeTower ha

/-- For every `M > 1`, `rmul 2 (biprimeFactors M) = M`. -/
@[simp, grind =]
theorem rmul_two_biprimeFactors {M : ℕ} (hM : 1 < M) : rmul 2 (biprimeFactors M) = M :=
  (biprimeFactors_spec hM).2.2

/-- Characterization of `biprimeFactors M = v` for `M > 1` as being a nonempty biprime list
evaluating under `rmul 2` to `M`. -/
theorem biprimeFactors_eq_iff {M : ℕ} (hM : 1 < M) {v : List ℕ} :
    biprimeFactors M = v ↔ v ≠ [] ∧ (∀ a ∈ v, IsBiprime a) ∧ rmul 2 v = M := by
  refine ⟨?_, fun hv ↦ ?_⟩
  · rintro rfl
    exact biprimeFactors_spec hM
  · exact (existsUnique_rmul_two_isBiprime hM).unique (biprimeFactors_spec hM) hv

/-- Any nonempty list `v` of biprimes with `rmul 2 v = M` equals `biprimeFactors M`. -/
theorem eq_biprimeFactors_of_rmul_two {M : ℕ} {v : List ℕ}
    (hne : v ≠ []) (hv : ∀ a ∈ v, IsBiprime a) (heq : rmul 2 v = M) :
    biprimeFactors M = v := by
  have hM : 1 < M := by
    have hv_sgn : ∀ a ∈ v, sgn 2 < a := by
      intro a ha
      simpa only [sgn_succ] using (hv a ha).one_lt
    have hsgn : sgn 2 < rmul 2 v := sgn_lt_rmul hne hv_sgn
    simpa only [sgn_succ, heq] using hsgn
  exact (biprimeFactors_eq_iff hM).mpr ⟨hne, hv, heq⟩

/-- If `M` is biprime, then `biprimeFactors M = [M]`. -/
theorem biprimeFactors_singleton_of_isBiprime {M : ℕ} (hM : IsBiprime M) :
    biprimeFactors M = [M] := by
  simp [biprimeFactors_def, biprimeTower_singleton_of_isBiprime hM]

/-- `biprimeFactors M = [M]` holds if and only if `M` is biprime. -/
@[simp, grind =]
theorem biprimeFactors_eq_singleton_iff {M : ℕ} : biprimeFactors M = [M] ↔ IsBiprime M := by
  rw [biprimeFactors_def, ← biprimeTower_eq_singleton_iff]
  exact ⟨fun h ↦ by simpa using congrArg List.reverse h,
    fun h ↦ by simpa using congrArg List.reverse h⟩

/-! #### Concrete intended-domain benchmarks -/

/-- Benchmark: the composite biprime `6` has singleton tower `[6]`. -/
theorem biprimeTower_six : biprimeTower 6 = [6] :=
  biprimeTower_singleton_of_isBiprime isBiprime_six

/-- Benchmark: the composite biprime `6` has singleton factor list `[6]`. -/
theorem biprimeFactors_six : biprimeFactors 6 = [6] :=
  biprimeFactors_singleton_of_isBiprime isBiprime_six

/-- Benchmark: `9 = 3 ^ 2` has top-down biprime tower `[3, 2]`. -/
theorem biprimeTower_nine : biprimeTower 9 = [3, 2] := by
  refine eq_biprimeTower_of_powTower (List.cons_ne_nil 3 [2]) ?_ ?_
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact isBiprime_three
    · rw [List.mem_singleton.mp ha']
      exact isBiprime_two
  · decide

/-- Benchmark: `9 = 3 ^ 2` has bottom-up biprime factor list `[2, 3]`. -/
theorem biprimeFactors_nine : biprimeFactors 9 = [2, 3] := by
  simp [biprimeFactors_def, biprimeTower_nine]

/-- Benchmark: `16 = 2 ^ (2 ^ 2)` has length-3 biprime tower `[2, 2, 2]`. -/
theorem biprimeTower_sixteen : biprimeTower 16 = [2, 2, 2] := by
  refine eq_biprimeTower_of_powTower (List.cons_ne_nil 2 [2, 2]) ?_ ?_
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact isBiprime_two
    · rcases List.mem_cons.mp ha' with rfl | ha''
      · exact isBiprime_two
      · rw [List.mem_singleton.mp ha'']
        exact isBiprime_two
  · decide

/-- Benchmark: `16 = 2 ^ (2 ^ 2)` has length-3 bottom-up factor list `[2, 2, 2]`. -/
theorem biprimeFactors_sixteen : biprimeFactors 16 = [2, 2, 2] := by
  simp [biprimeFactors_def, biprimeTower_sixteen]

/-- Benchmark: `36 = 6 ^ 2` has composite biprime `6` in its tower `[6, 2]`. -/
theorem biprimeTower_thirty_six : biprimeTower 36 = [6, 2] := by
  refine eq_biprimeTower_of_powTower (List.cons_ne_nil 6 [2]) ?_ ?_
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact isBiprime_six
    · rw [List.mem_singleton.mp ha']
      exact isBiprime_two
  · decide

/-- Benchmark: `36 = 6 ^ 2` has bottom-up biprime factor list `[2, 6]`. -/
theorem biprimeFactors_thirty_six : biprimeFactors 36 = [2, 6] := by
  simp [biprimeFactors_def, biprimeTower_thirty_six]

/-- Benchmark: `81 = 3 ^ (2 ^ 2)` has asymmetric length-3 biprime tower `[3, 2, 2]`. -/
theorem biprimeTower_eighty_one : biprimeTower 81 = [3, 2, 2] := by
  refine eq_biprimeTower_of_powTower (List.cons_ne_nil 3 [2, 2]) ?_ ?_
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact isBiprime_three
    · rcases List.mem_cons.mp ha' with rfl | ha''
      · exact isBiprime_two
      · rw [List.mem_singleton.mp ha'']
        exact isBiprime_two
  · decide

/-- Benchmark: `81 = 3 ^ (2 ^ 2)` has bottom-up biprime factor list `[2, 2, 3]`. -/
theorem biprimeFactors_eighty_one : biprimeFactors 81 = [2, 2, 3] := by
  simp [biprimeFactors_def, biprimeTower_eighty_one]

/-- Benchmark: `256 = 2 ^ (2 ^ 3)` has asymmetric length-3 biprime tower `[2, 2, 3]`. -/
theorem biprimeTower_two_hundred_fifty_six : biprimeTower 256 = [2, 2, 3] := by
  refine eq_biprimeTower_of_powTower (List.cons_ne_nil 2 [2, 3]) ?_ ?_
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact isBiprime_two
    · rcases List.mem_cons.mp ha' with rfl | ha''
      · exact isBiprime_two
      · rw [List.mem_singleton.mp ha'']
        exact isBiprime_three
  · decide

/-- Benchmark: `256 = 2 ^ (2 ^ 3)` has bottom-up biprime factor list `[3, 2, 2]`. -/
theorem biprimeFactors_two_hundred_fifty_six : biprimeFactors 256 = [3, 2, 2] := by
  simp [biprimeFactors_def, biprimeTower_two_hundred_fifty_six]

/-- Order-sensitivity benchmark: reversing `[3, 2, 2]` to `[2, 2, 3]` changes `3 ^ (2 ^ 2) = 81`
to `2 ^ (2 ^ 3) = 256`, illustrating that biprime tower decomposition is sensitive to factor
order. -/
theorem powTower_three_two_two_ne_two_two_three : powTower [3, 2, 2] ≠ powTower [2, 2, 3] := by
  decide

end Papers.arxiv_2011_08118
