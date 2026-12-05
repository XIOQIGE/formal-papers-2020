module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Hansol Park, "Emergent
   behaviors in group ring flocks", arXiv:2011.07717 (v1), https://arxiv.org/abs/2011.07717.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2011_07717.EquilibriumClassification

import Mathlib.Algebra.Field.ZMod
import TauCeti.Algebra.MonoidAlgebra.Basic

/-!
# Cyclic Group Equilibria, Skew-Shift Power Inclusions, and Hyperplane-Sphere Geometry

Detailed nullity formulas, skew-shift kernel inclusions, prime-order cyclic invariance, and
hyperplane-sphere geometry of the equilibrium set `Papers.arxiv_2011_07717.equilibriumSet ℝ G N` for
the real group-ring aggregation model:
- Explicit nullity formulas on finite cyclic groups `Multiplicative (ZMod n)` (`[NeZero n]`):
  `finrank ℝ (skewShiftNullSpace g) = n / Fintype.card (sqSubgroup g)`, closed-form greatest common
  divisor identities `Nat.gcd (2 * m) n` and `Int.gcd (2 * m) n` for cyclic representatives, and the
  dichotomy `if g = 1 then p else 1` for odd primes `3 ≤ p`.
- Step-two shift-matrix telescoping factorization
  `Papers.arxiv_2011_07717.shiftMatrix_sub_mul_geom_sum` and power monotonicity
  `skewShiftNullSpace g ≤ skewShiftNullSpace (g ^ n)` over arbitrary finite groups `G` and exponents
  `n : ℤ` or `n : ℕ`.
- Prime-order cyclic independence `skewShiftNullSpace g = skewShiftNullSpace h` and
  `equilibriumSetOne g N = equilibriumSetOne h N` for non-identity elements `g, h ≠ 1` in
  `Multiplicative (ZMod p)`, together with the constant-coefficient characterization of
  `skewShiftNullSpace g` when `3 ≤ p`.
- Decomposition of `equilibriumSet ℝ G N` into the disjoint union of
  `Papers.arxiv_2011_07717.linearNullEquilibriumSet` (`ℒ`) and
  `Papers.arxiv_2011_07717.circleEquilibriumSet` (`𝒞`), cardinality lower bound
  `3 ≤ Fintype.card G` whenever `𝒞` is inhabited, unconditional codimension-one hyperplane
  containment in `MonoidAlgebra ℝ G`, a compiling disproof of the unnormalized sphere claim on
  `ℝ[ℤ₃]`, the sharp equal-norm and unit-norm `(Fintype.card G - 2)`-sphere theorems, and a
  unit-norm `S³ ⊂ ℝ⁴` witness on `ℝ[ℤ₅]`.

## Main declarations

- `Papers.arxiv_2011_07717.sqSubgroup_zmod_nat`, `Papers.arxiv_2011_07717.card_sqSubgroup_zmod_nat`,
  `Papers.arxiv_2011_07717.finrank_skewShiftNullSpace_zmod_eq_div`,
  `Papers.arxiv_2011_07717.finrank_skewShiftNullSpace_zmod_nat`,
  `Papers.arxiv_2011_07717.finrank_skewShiftNullSpace_zmod_int`,
  `Papers.arxiv_2011_07717.finrank_skewShiftNullSpace_zmod_prime`.
- `Papers.arxiv_2011_07717.shiftMatrix_sub_mul_geom_sum`,
  `Papers.arxiv_2011_07717.skewShiftNullSpace_le_zpow`,
  `Papers.arxiv_2011_07717.skewShiftNullSpace_le_pow`.
- `Papers.arxiv_2011_07717.skewShiftNullSpace_zmod_eq_of_ne_one`,
  `Papers.arxiv_2011_07717.skewShiftNullSpace_zmod_eq_const_of_ne_one`,
  `Papers.arxiv_2011_07717.skewShiftNullSpace_zmod_eq_ite`,
  `Papers.arxiv_2011_07717.equilibriumSetOne_zmod_eq_of_ne_one`,
  `Papers.arxiv_2011_07717.mem_equilibriumSetOne_zmod_of_ne_one`.
- `Papers.arxiv_2011_07717.linearNullEquilibriumSet`,
  `Papers.arxiv_2011_07717.circleEquilibriumSet`,
  `Papers.arxiv_2011_07717.disjoint_linearNull_circleEquilibriumSet`,
  `Papers.arxiv_2011_07717.equilibriumSet_real_eq_linear_union_circle`,
  `Papers.arxiv_2011_07717.three_le_card_of_mem_circleEquilibriumSet`.
- `Papers.arxiv_2011_07717.exists_hyperplane_of_mem_circleEquilibriumSet`,
  `Papers.arxiv_2011_07717.not_exists_sphere_of_mem_circleEquilibriumSet_unequal_norm`,
  `Papers.arxiv_2011_07717.exists_sphere_of_mem_circleEquilibriumSet`,
  `Papers.arxiv_2011_07717.exists_unit_sphere_of_mem_circleEquilibriumSet`,
  `Papers.arxiv_2011_07717.zmod5_unit_circleEquilibriumSet_witness`.

## Source correspondence

- Source file: `GR.tex`.
- Section 4.4, Corollary 4.1: `Papers.arxiv_2011_07717.sqSubgroup_zmod_nat`,
  `Papers.arxiv_2011_07717.card_sqSubgroup_zmod_nat`,
  `Papers.arxiv_2011_07717.finrank_skewShiftNullSpace_zmod_eq_div`,
  `Papers.arxiv_2011_07717.finrank_skewShiftNullSpace_zmod_nat`,
  `Papers.arxiv_2011_07717.finrank_skewShiftNullSpace_zmod_int`,
  `Papers.arxiv_2011_07717.finrank_skewShiftNullSpace_zmod_prime`.
- Lemma 4.2, Eq. (4.22): `Papers.arxiv_2011_07717.shiftMatrix_sub_mul_geom_sum`,
  `Papers.arxiv_2011_07717.skewShiftNullSpace_le_zpow`,
  `Papers.arxiv_2011_07717.skewShiftNullSpace_le_pow`.
- Proposition 4.1: `Papers.arxiv_2011_07717.skewShiftNullSpace_zmod_eq_of_ne_one`.
- Remark 4.2: `Papers.arxiv_2011_07717.skewShiftNullSpace_zmod_eq_const_of_ne_one`,
  `Papers.arxiv_2011_07717.skewShiftNullSpace_zmod_eq_ite`,
  `Papers.arxiv_2011_07717.equilibriumSetOne_zmod_eq_of_ne_one`,
  `Papers.arxiv_2011_07717.mem_equilibriumSetOne_zmod_of_ne_one`.
- Proposition 4.2: `Papers.arxiv_2011_07717.linearNullEquilibriumSet`,
  `Papers.arxiv_2011_07717.circleEquilibriumSet`,
  `Papers.arxiv_2011_07717.disjoint_linearNull_circleEquilibriumSet`,
  `Papers.arxiv_2011_07717.equilibriumSet_real_eq_linear_union_circle`,
  `Papers.arxiv_2011_07717.three_le_card_of_mem_circleEquilibriumSet`,
  `Papers.arxiv_2011_07717.exists_hyperplane_of_mem_circleEquilibriumSet`,
  `Papers.arxiv_2011_07717.not_exists_sphere_of_mem_circleEquilibriumSet_unequal_norm`,
  `Papers.arxiv_2011_07717.exists_sphere_of_mem_circleEquilibriumSet`,
  `Papers.arxiv_2011_07717.exists_unit_sphere_of_mem_circleEquilibriumSet`,
  `Papers.arxiv_2011_07717.zmod5_unit_circleEquilibriumSet_witness`.

## Formalization notes

1. In Proposition 4.2(2) (`GR.tex`, lines 1015 and 1024), the set
   `𝒞 ⊆ ℝ[G]^N` imposes no norm constraint on individual agents `y^i`, yet assertion (2) states
   there exists a `(|G| - 2)`-dimensional sphere centered at `0_G` containing `{y^i}`. On
   `G = Multiplicative (ZMod 3)` (prime order `3 ≥ 3`) with `N = 2`, the ensemble
   `Y = (e - a, 2(e + a + a²))` lies in `circleEquilibriumSet (Multiplicative (ZMod 3)) 2` with
   agent norms `√2` and `√12`, so no sphere centered at `0` contains `{Y 0, Y 1}`
   (`Papers.arxiv_2011_07717.not_exists_sphere_of_mem_circleEquilibriumSet_unequal_norm`). Under
   equal agent norms `∀ i, ‖Y i‖ = r` (where `Y ∈ 𝒞` automatically forces `0 < r` and `3 ≤ |G|`) —
   and in particular on the unit-norm invariant flock manifold `‖Y i‖ = 1` — intersecting the
   `(|G| - 1)`-dimensional orthogonal-complement hyperplane `H` with `Metric.sphere 0 r` yields an
   isometrically identified `(|G| - 2)`-dimensional sphere of positive radius `r` containing all
   agents (`Papers.arxiv_2011_07717.exists_sphere_of_mem_circleEquilibriumSet` and
   `Papers.arxiv_2011_07717.exists_unit_sphere_of_mem_circleEquilibriumSet`).
2. In the proof display of Lemma 4.2 (`GR.tex`, line 969), the right factor is written with
   unit-step exponents `n - 1, …, 0, …, -(n - 1)` instead of step-two exponents `n - 1 - 2k`
   (`0 ≤ k < n`); `Papers.arxiv_2011_07717.shiftMatrix_sub_mul_geom_sum` establishes the exact
   step-two telescoping matrix identity
   `(A^g - A^{g⁻¹}) ∑_{k=0}^{n-1} A^{g^{n - 1 - 2k}} = A^{g^n} - A^{g^{-n}}`. Note also that
   Proposition 4.1 holds for every prime `p` (`[Fact p.Prime]`), whereas the dimension-one and
   constant-coefficient formulas of Corollary 4.1(2) and Remark 4.2 genuinely require `3 ≤ p`.
-/

public section

open scoped GroupStarAlgebra

namespace Papers.arxiv_2011_07717

open MonoidAlgebra

/-! ### Skew-shift nullity on finite cyclic groups `ℤ_n` and `ℤ_p` -/

section CyclicNullity

private lemma card_multiplicative_zmod (n : ℕ) [NeZero n] :
    Fintype.card (Multiplicative (ZMod n)) = n := by
  rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card n]

private lemma div_div_self_of_dvd {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    n / (n / d) = d := by
  rcases hd with ⟨k, rfl⟩
  have hne : d * k ≠ 0 := NeZero.ne (d * k)
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul hne)
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (right_ne_zero_of_mul hne)
  rw [Nat.mul_div_cancel_left k hd_pos, Nat.mul_div_cancel d hk_pos]

private lemma sq_ofAdd_zmod_nat {n : ℕ} (m : ℕ) :
    (Multiplicative.ofAdd (m : ZMod n)) ^ 2 =
      Multiplicative.ofAdd ((2 * m : ℕ) : ZMod n) := by
  apply Multiplicative.toAdd.injective
  change 2 • (m : ZMod n) = ((2 * m : ℕ) : ZMod n)
  rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]

private lemma sq_ofAdd_zmod_int {n : ℕ} (m : ℤ) :
    (Multiplicative.ofAdd (m : ZMod n)) ^ 2 =
      Multiplicative.ofAdd ((2 * m : ℤ) : ZMod n) := by
  apply Multiplicative.toAdd.injective
  change 2 • (m : ZMod n) = ((2 * m : ℤ) : ZMod n)
  rw [nsmul_eq_mul, Int.cast_mul, Nat.cast_ofNat, Int.cast_ofNat]

private lemma addOrderOf_intCast_zmod {n : ℕ} [NeZero n] (a : ℤ) :
    addOrderOf (a : ZMod n) = n / Int.gcd a n := by
  have hn0 : n ≠ 0 := NeZero.ne n
  cases a with
  | ofNat k =>
    simpa [Int.gcd, Nat.gcd_comm] using ZMod.addOrderOf_coe k hn0
  | negSucc k =>
    rw [Int.cast_negSucc, addOrderOf_neg, ZMod.addOrderOf_coe (k + 1) hn0]
    simp [Int.gcd, Nat.gcd_comm]

/-- For `m : ℕ` in `Multiplicative (ZMod n)`, the squared cyclic subgroup `sqSubgroup` generated by
`Multiplicative.ofAdd (m : ZMod n)` equals `Subgroup.zpowers` of `Multiplicative.ofAdd (2 * m)`. -/
theorem sqSubgroup_zmod_nat {n : ℕ} (m : ℕ) :
    sqSubgroup (Multiplicative.ofAdd (m : ZMod n)) =
      Subgroup.zpowers (Multiplicative.ofAdd ((2 * m : ℕ) : ZMod n)) := by
  rw [sqSubgroup_def, sq_ofAdd_zmod_nat]

/-- On `Multiplicative (ZMod n)` (`[NeZero n]`), the cardinality of `sqSubgroup` at the residue
class of `m : ℕ` equals `n / Nat.gcd (2 * m) n`. -/
theorem card_sqSubgroup_zmod_nat {n : ℕ} [NeZero n] (m : ℕ) :
    Fintype.card (sqSubgroup (Multiplicative.ofAdd (m : ZMod n))) = n / Nat.gcd (2 * m) n := by
  rw [card_sqSubgroup, sq_ofAdd_zmod_nat, orderOf_ofAdd_eq_addOrderOf,
    ZMod.addOrderOf_coe (2 * m) (NeZero.ne n), Nat.gcd_comm]

/-- On `Multiplicative (ZMod n)` (`[NeZero n]`), the real dimension of `skewShiftNullSpace g`
equals `n / Fintype.card (sqSubgroup g)`. -/
theorem finrank_skewShiftNullSpace_zmod_eq_div {n : ℕ} [NeZero n]
    (g : Multiplicative (ZMod n)) :
    Module.finrank ℝ (skewShiftNullSpace g) = n / Fintype.card (sqSubgroup g) := by
  rw [finrank_skewShiftNullSpace, card_multiplicative_zmod]

/-- On `Multiplicative (ZMod n)` (`[NeZero n]`), the real dimension of `skewShiftNullSpace` at the
residue class of `m : ℕ` equals `Nat.gcd (2 * m) n`. -/
theorem finrank_skewShiftNullSpace_zmod_nat {n : ℕ} [NeZero n] (m : ℕ) :
    Module.finrank ℝ (skewShiftNullSpace (Multiplicative.ofAdd (m : ZMod n))) =
      Nat.gcd (2 * m) n := by
  rw [finrank_skewShiftNullSpace_zmod_eq_div, card_sqSubgroup_zmod_nat]
  exact div_div_self_of_dvd (Nat.gcd_dvd_right (2 * m) n)

/-- On `Multiplicative (ZMod n)` (`[NeZero n]`), the real dimension of `skewShiftNullSpace` at the
integer residue class of `m : ℤ` equals `Int.gcd (2 * m) n`. -/
theorem finrank_skewShiftNullSpace_zmod_int {n : ℕ} [NeZero n] (m : ℤ) :
    Module.finrank ℝ (skewShiftNullSpace (Multiplicative.ofAdd (m : ZMod n))) =
      Int.gcd (2 * m) n := by
  rw [finrank_skewShiftNullSpace_zmod_eq_div, card_sqSubgroup, sq_ofAdd_zmod_int,
    orderOf_ofAdd_eq_addOrderOf, addOrderOf_intCast_zmod]
  have hdvd : Int.gcd (2 * m) n ∣ n := by
    simpa [Int.gcd] using Nat.gcd_dvd_right (2 * m).natAbs n
  exact div_div_self_of_dvd hdvd

/-- On `Multiplicative (ZMod p)` for a prime `p` satisfying `3 ≤ p`, the real dimension of
`skewShiftNullSpace g` equals `p` when `g = 1` and `1` otherwise. -/
theorem finrank_skewShiftNullSpace_zmod_prime {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (g : Multiplicative (ZMod p)) :
    Module.finrank ℝ (skewShiftNullSpace g) = if g = 1 then p else 1 := by
  have hp : p.Prime := Fact.out
  let m : ℕ := (Multiplicative.toAdd g).val
  have hg_eq : g = Multiplicative.ofAdd (m : ZMod p) := by
    apply Multiplicative.toAdd.injective
    change Multiplicative.toAdd g = (((Multiplicative.toAdd g).val : ℕ) : ZMod p)
    exact (ZMod.natCast_zmod_val (Multiplicative.toAdd g)).symm
  by_cases hg : g = 1
  · subst hg
    have h0 : (1 : Multiplicative (ZMod p)) = Multiplicative.ofAdd ((0 : ℕ) : ZMod p) := by simp
    simp only [↓reduceIte]
    rw [h0, finrank_skewShiftNullSpace_zmod_nat, mul_zero, Nat.gcd_zero_left]
  · simp only [hg, ↓reduceIte]
    rw [hg_eq, finrank_skewShiftNullSpace_zmod_nat, Nat.gcd_comm]
    have hm_ne : m ≠ 0 := by
      intro hm0
      apply hg
      rw [hg_eq, hm0, Nat.cast_zero]
      rfl
    have hm_lt : m < p := (Multiplicative.toAdd g).val_lt
    have hp_ndvd_two : ¬ p ∣ 2 :=
      Nat.not_dvd_of_pos_of_lt (by positivity) (by omega)
    have hp_ndvd_m : ¬ p ∣ m :=
      Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hm_ne) hm_lt
    have hp_ndvd_mul : ¬ p ∣ 2 * m := fun hdvd ↦
      (hp.dvd_mul.mp hdvd).elim hp_ndvd_two hp_ndvd_m
    exact hp.coprime_iff_not_dvd.mpr hp_ndvd_mul

end CyclicNullity

/-! ### Telescoping shift-matrix factorization and power monotonicity -/

noncomputable section PowerInclusion

/-- Step-two geometric telescoping identity for elementary shift matrices over a finite group `G`:
`(A^g - A^{g⁻¹}) * ∑_{k = 0}^{n - 1} A^{g^{n - 1 - 2k}} = A^{g^n} - A^{(g^n)⁻¹}`. -/
theorem shiftMatrix_sub_mul_geom_sum {G : Type*} [Group G] [Fintype G] (g : G) (n : ℕ) :
    (shiftMatrix g - shiftMatrix g⁻¹) *
        (∑ k ∈ Finset.range n, shiftMatrix (g ^ ((n : ℤ) - 1 - 2 * (k : ℤ)))) =
      shiftMatrix (g ^ n) - shiftMatrix (g ^ n)⁻¹ := by
  let f : ℕ → Matrix G G ℝ := fun k ↦ shiftMatrix (g ^ ((n : ℤ) - 2 * (k : ℤ)))
  have hterm : ∀ k : ℕ,
      (shiftMatrix g - shiftMatrix g⁻¹) * shiftMatrix (g ^ ((n : ℤ) - 1 - 2 * (k : ℤ))) =
        f k - f (k + 1) := fun k ↦ by
    rw [sub_mul, shiftMatrix_mul, shiftMatrix_mul]
    have h1 : g * g ^ ((n : ℤ) - 1 - 2 * (k : ℤ)) = g ^ ((n : ℤ) - 2 * (k : ℤ)) := by
      rw [← zpow_one_add, show (1 : ℤ) + ((n : ℤ) - 1 - 2 * (k : ℤ)) = (n : ℤ) - 2 * (k : ℤ) by
        ring]
    have h2 : g⁻¹ * g ^ ((n : ℤ) - 1 - 2 * (k : ℤ)) =
        g ^ ((n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) := by
      have hexp : (-1 : ℤ) + ((n : ℤ) - 1 - 2 * (k : ℤ)) = (n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [← zpow_neg_one, ← zpow_add, hexp]
    rw [h1, h2]
  rw [Finset.mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_range_sub' f n]
  have hf0 : f 0 = shiftMatrix (g ^ n) := by
    simp [f, zpow_natCast]
  have hfn : f n = shiftMatrix (g ^ n)⁻¹ := by
    dsimp [f]
    have hexp : (n : ℤ) - 2 * (n : ℤ) = -(n : ℤ) := by ring
    rw [hexp, zpow_neg, zpow_natCast]
  rw [hf0, hfn]

/-- Over any finite group `G`, the skew-shift null space `skewShiftNullSpace g` is contained in
`skewShiftNullSpace (g ^ n)` for every integer exponent `n : ℤ`. -/
theorem skewShiftNullSpace_le_zpow {G : Type*} [Group G] [Fintype G] (g : G) (n : ℤ) :
    skewShiftNullSpace g ≤ skewShiftNullSpace (g ^ n) := by
  intro x hx
  rw [mem_skewShiftNullSpace_iff]
  intro h
  have hpow : (g ^ n) ^ 2 = (g ^ 2) ^ n := by
    rw [← zpow_natCast (g ^ n) 2, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  rw [hpow]
  exact coeff_zpow_sq_mul_of_mem_skewShiftNullSpace hx n h

/-- Over any finite group `G`, the skew-shift null space `skewShiftNullSpace g` is contained in
`skewShiftNullSpace (g ^ n)` for every natural exponent `n : ℕ`. -/
theorem skewShiftNullSpace_le_pow {G : Type*} [Group G] [Fintype G] (g : G) (n : ℕ) :
    skewShiftNullSpace g ≤ skewShiftNullSpace (g ^ n) := by
  simpa only [zpow_natCast] using skewShiftNullSpace_le_zpow g (n : ℤ)

end PowerInclusion

/-! ### Prime-order cyclic invariance of skew-shift null spaces and `ℰ₁^g` -/

section PrimeCyclicInvariance

private lemma exists_zpow_eq_of_ne_one {p : ℕ} [Fact p.Prime]
    {g : Multiplicative (ZMod p)} (hg : g ≠ 1) (h : Multiplicative (ZMod p)) :
    ∃ n : ℤ, g ^ n = h := by
  let a : ZMod p := Multiplicative.toAdd g
  let b : ZMod p := Multiplicative.toAdd h
  have ha : a ≠ 0 := fun ha0 ↦ hg (Multiplicative.toAdd.injective ha0)
  let c : ZMod p := b * a⁻¹
  refine ⟨(c.val : ℤ), Multiplicative.toAdd.injective ?_⟩
  change ((c.val : ℤ) • a) = b
  rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact inv_mul_cancel_right₀ ha b

/-- On `Multiplicative (ZMod p)` for any prime `p`, all non-identity group elements `g, h ≠ 1`
share the same skew-shift null space `skewShiftNullSpace g = skewShiftNullSpace h`. -/
theorem skewShiftNullSpace_zmod_eq_of_ne_one {p : ℕ} [Fact p.Prime]
    {g h : Multiplicative (ZMod p)} (hg : g ≠ 1) (hh : h ≠ 1) :
    skewShiftNullSpace g = skewShiftNullSpace h := by
  obtain ⟨n₁, hn₁⟩ := exists_zpow_eq_of_ne_one hg h
  obtain ⟨n₂, hn₂⟩ := exists_zpow_eq_of_ne_one hh g
  exact le_antisymm (hn₁ ▸ skewShiftNullSpace_le_zpow g n₁) (hn₂ ▸ skewShiftNullSpace_le_zpow h n₂)

/-- On `Multiplicative (ZMod p)` for a prime `p` with `3 ≤ p`, the skew-shift null space of any
non-identity element `g ≠ 1` consists precisely of constant-coefficient elements in
`MonoidAlgebra ℝ (Multiplicative (ZMod p))`. -/
theorem skewShiftNullSpace_zmod_eq_const_of_ne_one {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {g : Multiplicative (ZMod p)} (hg : g ≠ 1) :
    (skewShiftNullSpace g : Set (MonoidAlgebra ℝ (Multiplicative (ZMod p)))) =
      {x | ∃ a : ℝ, ∀ h : Multiplicative (ZMod p), x.coeff h = a} := by
  have hp : p.Prime := Fact.out
  have htwo_ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    exact Nat.not_dvd_of_pos_of_lt (by positivity) (by omega) hdvd
  have hg2_ne : g ^ 2 ≠ 1 := by
    intro hg2
    have ha : Multiplicative.toAdd g ≠ 0 := fun ha0 ↦ hg (Multiplicative.toAdd.injective ha0)
    have hmul : (2 : ZMod p) * Multiplicative.toAdd g = 0 := by
      have h0 : Multiplicative.toAdd (g ^ 2) = 0 := by rw [hg2]; rfl
      simpa [nsmul_eq_mul] using h0
    exact (mul_eq_zero.mp hmul).elim htwo_ne ha
  ext x
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · intro hx
    refine ⟨x.coeff 1, fun h ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_zpow_eq_of_ne_one hg2_ne h
    simpa only [hk, mul_one] using coeff_zpow_sq_mul_of_mem_skewShiftNullSpace hx k 1
  · rintro ⟨a, ha⟩
    rw [mem_skewShiftNullSpace_iff]
    intro h
    rw [ha, ha]

/-- Piecewise characterization of `skewShiftNullSpace g` on `Multiplicative (ZMod p)` for a prime
`p` with `3 ≤ p`: `Set.univ` when `g = 1`, and the 1-dimensional subspace of constant-coefficient
elements when `g ≠ 1`. -/
theorem skewShiftNullSpace_zmod_eq_ite {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (g : Multiplicative (ZMod p)) :
    (skewShiftNullSpace g : Set (MonoidAlgebra ℝ (Multiplicative (ZMod p)))) =
      if g = 1 then Set.univ
      else {x | ∃ a : ℝ, ∀ h : Multiplicative (ZMod p), x.coeff h = a} := by
  by_cases hg : g = 1
  · subst hg
    simp
  · simp only [hg, ↓reduceIte]
    exact skewShiftNullSpace_zmod_eq_const_of_ne_one hp3 hg

/-- On `Multiplicative (ZMod p)` for any prime `p`, the first equilibrium branch piece
`equilibriumSetOne g N` is independent of the choice of non-identity group element `g ≠ 1`. -/
theorem equilibriumSetOne_zmod_eq_of_ne_one {p : ℕ} [Fact p.Prime] (N : ℕ)
    {g h : Multiplicative (ZMod p)} (hg : g ≠ 1) (hh : h ≠ 1) :
    equilibriumSetOne g N = equilibriumSetOne h N := by
  rw [equilibriumSetOne_eq_skewShiftNullSpace, equilibriumSetOne_eq_skewShiftNullSpace,
    skewShiftNullSpace_zmod_eq_of_ne_one hg hh]

/-- Transfer of membership in `equilibriumSetOne` across non-identity elements of
`Multiplicative (ZMod p)`. -/
theorem mem_equilibriumSetOne_zmod_of_ne_one {p : ℕ} [Fact p.Prime] {N : ℕ}
    {g h : Multiplicative (ZMod p)} {Y : FlockEnsemble ℝ (Multiplicative (ZMod p)) N}
    (hg : g ≠ 1) (hh : h ≠ 1) (hY : Y ∈ equilibriumSetOne g N) :
    Y ∈ equilibriumSetOne h N := by
  rwa [← equilibriumSetOne_zmod_eq_of_ne_one N hg hh]

end PrimeCyclicInvariance

/-! ### Decomposition into `ℒ` and `𝒞`, hyperplane containment, and sphere geometry -/

noncomputable section CircleEquilibriumGeometry

/-- Linear-null equilibrium subset `ℒ = {Y ∈ ℝ[G]^N | ∀ g, flockCentroid Y ∈ skewShiftNullSpace g}`
whose ensemble centroid lies in the common kernel of all skew-shift operators. -/
def linearNullEquilibriumSet (G : Type*) [Group G] [Fintype G] (N : ℕ) :
    Set (FlockEnsemble ℝ G N) :=
  {Y | ∀ g : G, flockCentroid Y ∈ skewShiftNullSpace g}

/-- Complementary coplanar/hyperplane equilibrium subset
`𝒞 = (⋂ g, {Y | ∀ i, (yᶜ (A^g - A^{g⁻¹})) ⬝ᵥ yⁱ = 0}) \ ℒ` of ensembles in `equilibriumSet ℝ G N`
whose centroid has at least one nonzero skew-shift image. -/
def circleEquilibriumSet (G : Type*) [Group G] [Fintype G] (N : ℕ) :
    Set (FlockEnsemble ℝ G N) :=
  (⋂ g : G, {Y | ∀ i : Fin N,
    dotProduct (Matrix.vecMul (flockCentroid Y).coeff (shiftMatrix g - shiftMatrix g⁻¹))
      (Y.ofLp i).coeff = 0}) \
    linearNullEquilibriumSet G N

/-- Definitional formula for `Papers.arxiv_2011_07717.linearNullEquilibriumSet`. -/
theorem linearNullEquilibriumSet_def (G : Type*) [Group G] [Fintype G] (N : ℕ) :
    linearNullEquilibriumSet G N = {Y | ∀ g : G, flockCentroid Y ∈ skewShiftNullSpace g} := (rfl)

/-- Definitional formula for `Papers.arxiv_2011_07717.circleEquilibriumSet`. -/
theorem circleEquilibriumSet_def (G : Type*) [Group G] [Fintype G] (N : ℕ) :
    circleEquilibriumSet G N =
      (⋂ g : G, {Y | ∀ i : Fin N,
        dotProduct (Matrix.vecMul (flockCentroid Y).coeff (shiftMatrix g - shiftMatrix g⁻¹))
          (Y.ofLp i).coeff = 0}) \
        linearNullEquilibriumSet G N := (rfl)

@[simp, grind =]
theorem mem_linearNullEquilibriumSet_iff {G : Type*} [Group G] [Fintype G] {N : ℕ}
    {Y : FlockEnsemble ℝ G N} :
    Y ∈ linearNullEquilibriumSet G N ↔ ∀ g : G, flockCentroid Y ∈ skewShiftNullSpace g := Iff.rfl

@[simp, grind =]
theorem mem_circleEquilibriumSet_iff {G : Type*} [Group G] [Fintype G] {N : ℕ}
    {Y : FlockEnsemble ℝ G N} :
    Y ∈ circleEquilibriumSet G N ↔
      (∀ (g : G) (i : Fin N),
        dotProduct (Matrix.vecMul (flockCentroid Y).coeff (shiftMatrix g - shiftMatrix g⁻¹))
          (Y.ofLp i).coeff = 0) ∧
        ¬ ∀ g : G, flockCentroid Y ∈ skewShiftNullSpace g := by
  simp [circleEquilibriumSet_def]

/-- `linearNullEquilibriumSet G N` and `circleEquilibriumSet G N` are disjoint. -/
theorem disjoint_linearNull_circleEquilibriumSet (G : Type*) [Group G] [Fintype G] (N : ℕ) :
    Disjoint (linearNullEquilibriumSet G N) (circleEquilibriumSet G N) :=
  disjoint_sdiff_self_right

/-- Over any finite group `G`, the real equilibrium set `equilibriumSet ℝ G N` decomposes as the
union `linearNullEquilibriumSet G N ∪ circleEquilibriumSet G N`. -/
theorem equilibriumSet_real_eq_linear_union_circle (G : Type*) [Group G] [Fintype G] (N : ℕ) :
    equilibriumSet ℝ G N = linearNullEquilibriumSet G N ∪ circleEquilibriumSet G N := by
  have hsub : linearNullEquilibriumSet G N ⊆
      ⋂ g : G, {Y : FlockEnsemble ℝ G N | ∀ i : Fin N,
        dotProduct (Matrix.vecMul (flockCentroid Y).coeff (shiftMatrix g - shiftMatrix g⁻¹))
          (Y.ofLp i).coeff = 0} := by
    intro Y hY
    refine Set.mem_iInter.mpr fun g i ↦ ?_
    rw [mem_skewShiftNullSpace_iff_vecMul.mp (hY g), zero_dotProduct]
  rw [circleEquilibriumSet_def, Set.union_sdiff_cancel hsub, equilibriumSet_real_eq_iInter]
  exact Set.iInter_congr fun g ↦ equilibriumSetSlice_eq_skewShift g N

/-- Whenever `circleEquilibriumSet G N` is inhabited, the finite group `G` has cardinality at least
`3` (since some `g : G` satisfies `g ^ 2 ≠ 1`, making `1, g, g⁻¹` pairwise distinct). -/
theorem three_le_card_of_mem_circleEquilibriumSet {G : Type*} [Group G] [Fintype G] {N : ℕ}
    {Y : FlockEnsemble ℝ G N} (hY : Y ∈ circleEquilibriumSet G N) :
    3 ≤ Fintype.card G := by
  have hnot := (mem_circleEquilibriumSet_iff.mp hY).2
  push Not at hnot
  obtain ⟨g, hg⟩ := hnot
  rw [mem_skewShiftNullSpace_iff] at hg
  push Not at hg
  obtain ⟨h, hh⟩ := hg
  have hsq : g ^ 2 ≠ 1 := fun h1 ↦ hh (by rw [h1, one_mul])
  have hg1 : g ≠ 1 := fun h1 ↦ hsq (by rw [h1, one_pow])
  have hginv1 : g⁻¹ ≠ 1 := inv_ne_one.mpr hg1
  have hgginv : g ≠ g⁻¹ := fun heq ↦ hsq (by rw [sq]; nth_rw 2 [heq]; exact mul_inv_cancel g)
  let f : Fin 3 → G := ![1, g, g⁻¹]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hg1 hij.symm)
    · exact False.elim (hginv1 hij.symm)
    · exact False.elim (hg1 hij)
    · rfl
    · exact False.elim (hgginv hij)
    · exact False.elim (hginv1 hij)
    · exact False.elim (hgginv hij.symm)
    · rfl
  simpa using Fintype.card_le_of_injective f hf_inj

private lemma finrank_monoidAlgebra_real (G : Type*) [Group G] [Fintype G] :
    Module.finrank ℝ (MonoidAlgebra ℝ G) = Fintype.card G := by
  rw [(frobeniusLinearIsometryEquiv ℝ G).toLinearEquiv.finrank_eq, finrank_euclideanSpace]

/-- Every ensemble `Y ∈ circleEquilibriumSet G N` over a finite group `G` lies in a codimension-one
linear hyperplane `H : Submodule ℝ (MonoidAlgebra ℝ G)` of dimension `Fintype.card G - 1`, with
`(Fintype.card G - 1) + 1 = Fintype.card G`. -/
theorem exists_hyperplane_of_mem_circleEquilibriumSet {G : Type*} [Group G] [Fintype G]
    {N : ℕ} {Y : FlockEnsemble ℝ G N} (hY : Y ∈ circleEquilibriumSet G N) :
    ∃ H : Submodule ℝ (MonoidAlgebra ℝ G),
      Module.finrank ℝ H = Fintype.card G - 1 ∧
      (Fintype.card G - 1) + 1 = Fintype.card G ∧
      ∀ i : Fin N, Y.ofLp i ∈ H := by
  have hcard3 : 3 ≤ Fintype.card G := three_le_card_of_mem_circleEquilibriumSet hY
  have hsub1 : (Fintype.card G - 1) + 1 = Fintype.card G := Nat.sub_add_cancel (by omega)
  obtain ⟨horth_all, hnot⟩ := mem_circleEquilibriumSet_iff.mp hY
  push Not at hnot
  obtain ⟨g, hg⟩ := hnot
  let v : MonoidAlgebra ℝ G := rowSkewShiftLinearMap g (flockCentroid Y)
  have hv_ne : v ≠ 0 := mt mem_skewShiftNullSpace_iff_rowSkewShift.mpr hg
  have _ : Fact (Module.finrank ℝ (MonoidAlgebra ℝ G) = (Fintype.card G - 1) + 1) :=
    ⟨(finrank_monoidAlgebra_real G).trans hsub1.symm⟩
  refine ⟨(ℝ ∙ v)ᗮ, Submodule.finrank_orthogonal_span_singleton hv_ne, hsub1, fun i ↦ ?_⟩
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← dotProduct_vecMul_skewShift_eq_inner]
  exact horth_all g i

/-! #### Group-sum helper for explicit `𝒞` witnesses and counterexamples -/

private def allOne (G : Type*) [Fintype G] : MonoidAlgebra ℝ G :=
  ∑ g : G, single g (1 : ℝ)

private lemma coeff_allOne {G : Type*} [Fintype G] (h : G) :
    (allOne G).coeff h = 1 := by
  classical
  simp [allOne, Finsupp.single_apply]

private lemma star_allOne (G : Type*) [Group G] [Fintype G] :
    star (allOne G) = allOne G := by
  ext h
  rw [coeff_star_of_group, star_trivial, coeff_allOne, coeff_allOne]

private lemma allOne_mul {G : Type*} [Group G] [Fintype G] (u : MonoidAlgebra ℝ G) :
    allOne G * u = (∑ k : G, u.coeff k) • allOne G := by
  ext h
  rw [coeff_mul_apply_right, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), coeff_smul,
    Finsupp.smul_apply, coeff_allOne, smul_eq_mul, mul_one]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_allOne, one_mul]

private lemma mul_allOne {G : Type*} [Group G] [Fintype G] (u : MonoidAlgebra ℝ G) :
    u * allOne G = (∑ k : G, u.coeff k) • allOne G := by
  ext h
  rw [coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), coeff_smul,
    Finsupp.smul_apply, coeff_allOne, smul_eq_mul, mul_one]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_allOne, mul_one]

private lemma allOne_mul_star_eq_mul_allOne {G : Type*} [Group G] [Fintype G]
    (u : MonoidAlgebra ℝ G) :
    allOne G * star u = u * allOne G := by
  rw [allOne_mul, mul_allOne]
  congr 1
  simp only [coeff_star_of_group, star_trivial]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun _ ↦ rfl

private lemma pair_allOne_mem_circleEquilibriumSet {G : Type*} [Group G] [Fintype G]
    (u : MonoidAlgebra ℝ G) (c : ℝ) {g : G} (hu : u.coeff (g ^ 2) ≠ u.coeff 1) :
    (WithLp.toLp 2 ![u, c • allOne G] : FlockEnsemble ℝ G 2) ∈ circleEquilibriumSet G 2 := by
  let Y : FlockEnsemble ℝ G 2 := WithLp.toLp 2 ![u, c • allOne G]
  have hcent : flockCentroid Y = (2 : ℝ)⁻¹ • (u + c • allOne G) := by
    rw [flockCentroid_def, Fin.sum_univ_two]
    rfl
  have heq_comm : Y ∈ commutatorEquilibriumSet ℝ G 2 := by
    rw [mem_commutatorEquilibriumSet_iff]
    intro i
    have hs2 : star ((2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ := rfl
    rw [hcent, star_smul, hs2, smul_mul_assoc, mul_smul_comm, ← smul_sub]
    refine smul_eq_zero_of_right _ ?_
    fin_cases i
    · change (u + c • allOne G) * star u - u * star (u + c • allOne G) = 0
      have hsc : star c = c := rfl
      rw [add_mul, smul_mul_assoc, star_add, star_smul, hsc, star_allOne, mul_add,
        mul_smul_comm, allOne_mul_star_eq_mul_allOne, sub_self]
    · change (u + c • allOne G) * star (c • allOne G) -
          (c • allOne G) * star (u + c • allOne G) = 0
      have hsc : star c = c := rfl
      simp only [star_add, star_smul, hsc, star_allOne, mul_smul_comm, smul_mul_assoc, add_mul,
        mul_add, smul_add, allOne_mul_star_eq_mul_allOne, sub_self]
  have heq : Y ∈ equilibriumSet ℝ G 2 := by
    rwa [equilibriumSet_eq_commutatorEquilibriumSet]
  rw [equilibriumSet_real_eq_linear_union_circle] at heq
  refine heq.resolve_left fun hlin ↦ ?_
  have hg_mem := mem_skewShiftNullSpace_iff.mp (hlin g) 1
  simp only [mul_one, hcent, coeff_smul, Finsupp.smul_apply, coeff_add, Finsupp.add_apply,
    coeff_allOne, smul_eq_mul] at hg_mem
  exact hu (by linarith)

private lemma norm_sq_smul_single_sub_single {G : Type*} [Group G] [Finite G] {g₁ g₂ : G}
    (hne : g₁ ≠ g₂) (a : ℝ) :
    ‖a • (single g₁ (1 : ℝ) - single g₂ 1)‖ ^ 2 = 2 * a ^ 2 := by
  classical
  cases nonempty_fintype G
  rw [frobenius_norm_sq_eq_sum]
  have hpair : (Finset.univ : Finset G) =
      insert g₁ (insert g₂ ((Finset.univ.erase g₁).erase g₂)) := by
    ext h
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]
    tauto
  rw [hpair, Finset.sum_insert (by simp [hne]), Finset.sum_insert (by simp),
    Finset.sum_eq_zero fun h hh ↦ ?_]
  · simp [Finsupp.single_eq_of_ne' hne, Finsupp.single_eq_of_ne' hne.symm]
    ring
  · simp only [Finset.mem_erase] at hh
    have h1 : g₁ ≠ h := Ne.symm hh.2.1
    have h2 : g₂ ≠ h := Ne.symm hh.1
    simp [Finsupp.single_eq_of_ne' h1, Finsupp.single_eq_of_ne' h2]

private lemma norm_sq_smul_allOne (G : Type*) [Group G] [Fintype G] (c : ℝ) :
    ‖c • allOne G‖ ^ 2 = (Fintype.card G : ℝ) * c ^ 2 := by
  rw [frobenius_norm_sq_eq_sum]
  simp [coeff_allOne]

/-- Unequal-norm disproof of the unnormalized sphere assertion on `Multiplicative (ZMod 3)`
(prime order `3 ≥ 3`, `N = 2`): the ensemble
`Y = (e - a, 2 • ∑ g, g)` belongs to `circleEquilibriumSet (Multiplicative (ZMod 3)) 2`, yet no
sphere centered at `0` (and hence no sphere intersected with a codimension-one hyperplane) contains
both agents. -/
theorem not_exists_sphere_of_mem_circleEquilibriumSet_unequal_norm :
    let Y : FlockEnsemble ℝ (Multiplicative (ZMod 3)) 2 :=
      WithLp.toLp 2
        ![single 1 1 - single (Multiplicative.ofAdd 1) 1,
          (2 : ℝ) • ∑ g : Multiplicative (ZMod 3), single g 1]
    Y ∈ circleEquilibriumSet (Multiplicative (ZMod 3)) 2 ∧
      (¬ ∃ r : ℝ,
        ∀ i : Fin 2,
          Y.ofLp i ∈ Metric.sphere (0 : MonoidAlgebra ℝ (Multiplicative (ZMod 3))) r) ∧
      (¬ ∃ (H : Submodule ℝ (MonoidAlgebra ℝ (Multiplicative (ZMod 3)))) (r : ℝ),
        Module.finrank ℝ H = Fintype.card (Multiplicative (ZMod 3)) - 1 ∧
          ∀ i : Fin 2, Y.ofLp i ∈ (H : Set _) ∩ Metric.sphere 0 r) := by
  dsimp only
  let G := Multiplicative (ZMod 3)
  let u : MonoidAlgebra ℝ G := single 1 1 - single (Multiplicative.ofAdd 1) 1
  let Y : FlockEnsemble ℝ G 2 := WithLp.toLp 2 ![u, (2 : ℝ) • allOne G]
  have h01 : (1 : G) ≠ Multiplicative.ofAdd 1 := by decide
  have h02 : (1 : G) ≠ Multiplicative.ofAdd 2 := by decide
  have h12 : Multiplicative.ofAdd (1 : ZMod 3) ≠ Multiplicative.ofAdd 2 := by decide
  have hg_sq : (Multiplicative.ofAdd (1 : ZMod 3)) ^ 2 = Multiplicative.ofAdd 2 := by decide
  have hu_ne : u.coeff ((Multiplicative.ofAdd (1 : ZMod 3)) ^ 2) ≠ u.coeff 1 := by
    rw [hg_sq]
    simp [u, Finsupp.single_eq_of_ne' h02, Finsupp.single_eq_of_ne' h12,
      Finsupp.single_eq_of_ne' h01.symm]
  have hmem : Y ∈ circleEquilibriumSet G 2 := pair_allOne_mem_circleEquilibriumSet u 2 hu_ne
  have hno_sphere : ¬ ∃ r : ℝ, ∀ i : Fin 2, Y.ofLp i ∈ Metric.sphere (0 : MonoidAlgebra ℝ G) r := by
    rintro ⟨r, hr⟩
    have hn0 : ‖Y.ofLp 0‖ = r := by simpa using hr 0
    have hn1 : ‖Y.ofLp 1‖ = r := by simpa using hr 1
    have hsq0 : ‖Y.ofLp 0‖ ^ 2 = 2 := by
      have hu1 : Y.ofLp 0 = (1 : ℝ) • (single 1 (1 : ℝ) - single (Multiplicative.ofAdd 1) 1) := by
        simp [Y, u]
      rw [hu1, norm_sq_smul_single_sub_single h01 1]
      ring
    have hsq1 : ‖Y.ofLp 1‖ ^ 2 = 12 := by
      change ‖(2 : ℝ) • allOne G‖ ^ 2 = 12
      rw [norm_sq_smul_allOne, card_multiplicative_zmod]
      norm_num
    linarith [hn0 ▸ hsq0, hn1 ▸ hsq1]
  refine ⟨hmem, hno_sphere, ?_⟩
  rintro ⟨_, r, -, hHr⟩
  exact hno_sphere ⟨r, fun i ↦ (hHr i).2⟩

/-- Equal-norm sphere theorem for `circleEquilibriumSet`: if `Y ∈ circleEquilibriumSet G N` and all
agents share a common Frobenius norm `r` (`∀ i, ‖Y i‖ = r`), then `0 < r` holds automatically and
there exist a `(Fintype.card G - 1)`-dimensional hyperplane `H ≤ MonoidAlgebra ℝ G` and a linear
isometry `e : H ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin ((Fintype.card G - 2) + 1))` mapping every agent onto
the `(Fintype.card G - 2)`-dimensional sphere `Metric.sphere 0 r`. -/
theorem exists_sphere_of_mem_circleEquilibriumSet {G : Type*} [Group G] [Fintype G]
    {N : ℕ} {Y : FlockEnsemble ℝ G N} {r : ℝ}
    (hY : Y ∈ circleEquilibriumSet G N) (hnorm : ∀ i : Fin N, ‖Y.ofLp i‖ = r) :
    0 < r ∧
      ∃ (H : Submodule ℝ (MonoidAlgebra ℝ G))
        (e : H ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin ((Fintype.card G - 2) + 1))),
        Module.finrank ℝ H = Fintype.card G - 1 ∧
        (Fintype.card G - 2) + 1 = Fintype.card G - 1 ∧
        ∀ i : Fin N,
          ∃ u : H,
            (u : MonoidAlgebra ℝ G) = Y.ofLp i ∧
            e u ∈ Metric.sphere 0 r ∧
            Y.ofLp i ∈ (H : Set (MonoidAlgebra ℝ G)) ∩ Metric.sphere 0 r := by
  have hcent_ne : flockCentroid Y ≠ 0 := by
    intro h0
    refine (mem_circleEquilibriumSet_iff.mp hY).2 fun g ↦ ?_
    rw [h0]
    exact Submodule.zero_mem _
  have hex_ne : ∃ i : Fin N, Y.ofLp i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hcent_ne
    rw [flockCentroid_def, Finset.sum_eq_zero fun i _ ↦ hall i, smul_zero]
  obtain ⟨i₀, hi₀⟩ := hex_ne
  have hr_pos : 0 < r := by
    rw [← hnorm i₀]
    exact norm_pos_iff.mpr hi₀
  have hcard3 : 3 ≤ Fintype.card G := three_le_card_of_mem_circleEquilibriumSet hY
  have hsub2 : (Fintype.card G - 2) + 1 = Fintype.card G - 1 := by omega
  obtain ⟨H, hdim, -, hmemH⟩ := exists_hyperplane_of_mem_circleEquilibriumSet hY
  let e : H ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin ((Fintype.card G - 2) + 1)) :=
    ((stdOrthonormalBasis ℝ H).reindex (finCongr (hdim.trans hsub2.symm))).repr
  refine ⟨hr_pos, H, e, hdim, hsub2, fun i ↦ ?_⟩
  let u : H := ⟨Y.ofLp i, hmemH i⟩
  have hnorm_u : ‖u‖ = r := hnorm i
  refine ⟨u, rfl, ?_, ⟨hmemH i, ?_⟩⟩
  · rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact hnorm_u
  · rw [mem_sphere_zero_iff_norm]
    exact hnorm i

/-- Unit-norm specialization of `exists_sphere_of_mem_circleEquilibriumSet`: every unit-norm
ensemble `Y ∈ circleEquilibriumSet G N` lies on a unit `(Fintype.card G - 2)`-dimensional sphere
inside a `(Fintype.card G - 1)`-dimensional hyperplane of `MonoidAlgebra ℝ G`. -/
theorem exists_unit_sphere_of_mem_circleEquilibriumSet {G : Type*} [Group G] [Fintype G]
    {N : ℕ} {Y : FlockEnsemble ℝ G N}
    (hY : Y ∈ circleEquilibriumSet G N) (hunit : ∀ i : Fin N, ‖Y.ofLp i‖ = 1) :
    ∃ (H : Submodule ℝ (MonoidAlgebra ℝ G))
      (e : H ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin ((Fintype.card G - 2) + 1))),
      Module.finrank ℝ H = Fintype.card G - 1 ∧
      (Fintype.card G - 2) + 1 = Fintype.card G - 1 ∧
      ∀ i : Fin N,
        ∃ u : H,
          (u : MonoidAlgebra ℝ G) = Y.ofLp i ∧
          e u ∈ Metric.sphere 0 1 ∧
          Y.ofLp i ∈ (H : Set (MonoidAlgebra ℝ G)) ∩ Metric.sphere 0 1 :=
  (exists_sphere_of_mem_circleEquilibriumSet hY hunit).2

/-- Intended-domain joint non-vacuity witness on `Multiplicative (ZMod 5)` (prime order `5 ≥ 3`):
exhibits a unit-norm `2`-agent ensemble in `circleEquilibriumSet (Multiplicative (ZMod 5)) 2`
contained in a unit `3`-sphere `S³ = Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1` inside a
`4`-dimensional hyperplane of `MonoidAlgebra ℝ (Multiplicative (ZMod 5))`. -/
theorem zmod5_unit_circleEquilibriumSet_witness :
    ∃ Y : FlockEnsemble ℝ (Multiplicative (ZMod 5)) 2,
      Y ∈ circleEquilibriumSet (Multiplicative (ZMod 5)) 2 ∧
      (∀ i : Fin 2, ‖Y.ofLp i‖ = 1) ∧
      ∃ (H : Submodule ℝ (MonoidAlgebra ℝ (Multiplicative (ZMod 5))))
        (e : H ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)),
        Module.finrank ℝ H = 4 ∧
        ∀ i : Fin 2,
          ∃ u : H,
            (u : MonoidAlgebra ℝ (Multiplicative (ZMod 5))) = Y.ofLp i ∧
            e u ∈ Metric.sphere 0 1 ∧
            Y.ofLp i ∈ (H : Set _) ∩ Metric.sphere 0 1 := by
  let G := Multiplicative (ZMod 5)
  let y₀ : MonoidAlgebra ℝ G :=
    (1 / √2) • (single 1 (1 : ℝ) - single (Multiplicative.ofAdd 1) 1)
  let y₁ : MonoidAlgebra ℝ G := (1 / √5) • allOne G
  let Y : FlockEnsemble ℝ G 2 := WithLp.toLp 2 ![y₀, y₁]
  have h01 : (1 : G) ≠ Multiplicative.ofAdd 1 := by decide
  have h02 : (1 : G) ≠ Multiplicative.ofAdd 2 := by decide
  have h12 : Multiplicative.ofAdd (1 : ZMod 5) ≠ Multiplicative.ofAdd 2 := by decide
  have hg_sq : (Multiplicative.ofAdd (1 : ZMod 5)) ^ 2 = Multiplicative.ofAdd 2 := by decide
  have hy₀_ne : y₀.coeff ((Multiplicative.ofAdd (1 : ZMod 5)) ^ 2) ≠ y₀.coeff 1 := by
    rw [hg_sq]
    simp only [y₀, coeff_smul, Finsupp.smul_apply, coeff_sub, Finsupp.sub_apply, coeff_single,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne' h02, Finsupp.single_eq_of_ne' h12,
      Finsupp.single_eq_of_ne' h01.symm, smul_eq_mul, sub_zero, mul_zero, mul_one, ne_eq]
    positivity
  have hmem : Y ∈ circleEquilibriumSet G 2 :=
    pair_allOne_mem_circleEquilibriumSet y₀ (1 / √5) hy₀_ne
  have hy₀_norm : ‖y₀‖ = 1 := by
    have hsq : ‖y₀‖ ^ 2 = 1 := by
      rw [norm_sq_smul_single_sub_single h01 (1 / √2), one_div, inv_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
      norm_num
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg y₀])
  have hy₁_norm : ‖y₁‖ = 1 := by
    have hsq : ‖y₁‖ ^ 2 = 1 := by
      rw [norm_sq_smul_allOne, card_multiplicative_zmod, one_div, inv_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 5)]
      norm_num
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg y₁])
  have hunit : ∀ i : Fin 2, ‖Y.ofLp i‖ = 1 := fun i ↦ by
    fin_cases i
    · exact hy₀_norm
    · exact hy₁_norm
  obtain ⟨H, e, hdim, -, hsp⟩ := exists_unit_sphere_of_mem_circleEquilibriumSet hmem hunit
  have hcard5 : Fintype.card G = 5 := card_multiplicative_zmod 5
  have hfin4 : (Fintype.card G - 2) + 1 = 4 := by omega
  have hdim4 : Fintype.card G - 1 = 4 := by omega
  refine ⟨Y, hmem, hunit, H,
    e.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hfin4)),
    hdim.trans hdim4, fun i ↦ ?_⟩
  obtain ⟨u, hu_eq, heu, hYi⟩ := hsp i
  refine ⟨u, hu_eq, ?_, hYi⟩
  rw [mem_sphere_zero_iff_norm] at heu ⊢
  simpa using heu

end CircleEquilibriumGeometry

end Papers.arxiv_2011_07717
