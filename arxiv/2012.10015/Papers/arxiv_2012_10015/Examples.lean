module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen Eischen and Stephan Ramon Garcia,
   "A Gallery of Gaussian Periods", arXiv:2012.10015 (v1), https://arxiv.org/abs/2012.10015v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2012_10015.Defs

/-!
# Small-Scale Examples and Source-Discrepancy Witnesses for Gaussian Periods

This module formalizes the two small-scale coloring examples from Eischen and Garcia
(`arXiv:2012.10015v1`, Examples 1 and 2) together with exact evaluations of all Gaussian periods,
plot sets, orbit partitions, and coloring constraints, as well as formal witnesses for two minor
source discrepancies.

## Main declarations

- **Example 1 ($n = 27, \omega = 2, c = 9$)**:
  - `Complex.orderOf_two_zmod_27`, `Complex.orbit_zero_zmod_27`,
    `Complex.orbit_eighteen_zmod_27`, `Complex.orbit_three_zmod_27`,
    `Complex.orbit_one_zmod_27`, `Complex.card_orbitRel_quotient_zmod_27`,
    `Complex.three_not_mem_orbit_eighteen_zmod_27`,
    `Complex.orbit_eighteen_ne_nonunit_nonzero_zmod_27`.
  - `Complex.gaussianPeriod_27_2_zero`, `Complex.gaussianPeriod_27_2_one`,
    `Complex.gaussianPeriod_27_2_three`, `Complex.gaussianPeriod_27_2_nine`,
    `Complex.gaussianPeriod_27_2_eighteen`, `Complex.gaussianPeriod_27_2_eq`,
    `Complex.gaussianPeriodSet_27_2`, `Complex.ncard_gaussianPeriodSet_27_2`.
  - `Complex.color_eq_27_2_9`, `Complex.color_18_eq_neg_9_of_compatible`,
    `Complex.exists_two_color_compatible_27_2_9`, `Complex.ncard_image_color_27_2_9_le_two`.
- **Example 2 ($n = 12, \omega = 5$, with $c = 3$ and $c = 4$)**:
  - `Complex.orderOf_five_zmod_12`, `Complex.orderOf_five_zmod_4`,
    `Complex.orderOf_five_zmod_3`, `Complex.gaussianPeriod_12_5_three_mul`,
    `Complex.gaussianPeriod_12_5_four_mul`, `Complex.gaussianPeriod_4_5`,
    `Complex.gaussianPeriodSet_4_5`, `Complex.two_mul_gaussianPeriodSet_4_5_subset`,
    `Complex.two_mul_gaussianPeriodSet_4_5_eq`, `Complex.gaussianPeriod_3_5_eq`,
    `Complex.gaussianPeriodSet_3_5`, `Complex.gaussianPeriodSet_3_5_subset`,
    `Complex.gaussianPeriod_12_5_eq`, `Complex.gaussianPeriodSet_12_5`,
    `Complex.ncard_gaussianPeriodSet_12_5`.
  - `Complex.color_eq_on_outer_diamond_12_5_3`, `Complex.exists_two_color_12_5_3`,
    `Complex.color_eq_on_G3_5_12_5_4`, `Complex.gaussianPeriodColorClass_12_5_4`,
    `Complex.gaussianPeriodSet_12_5_eq_iUnion_rotations`, `Complex.exists_four_color_12_5_4`.
- **Rescaling index counterexample**:
  - `Complex.gaussianPeriod_12_5_3_eq_two_mul_4_5_1`,
    `Complex.gaussianPeriod_12_5_3_not_pos_nat_mul_4_5_3`.

## Source correspondence

Formalizes Examples 1 and 2 and checks the introduction's rescaling remark from
`GaussianFinal.tex` (`arXiv:2012.10015v1`):
- Example 1 (`\label{example:small:a}`, lines 189–191): `Complex.orderOf_two_zmod_27`,
  `Complex.gaussianPeriodSet_27_2`, `Complex.ncard_gaussianPeriodSet_27_2`,
  `Complex.color_eq_27_2_9`, `Complex.exists_two_color_compatible_27_2_9`,
  `Complex.ncard_image_color_27_2_9_le_two`, and the corrected 4-orbit decomposition.
- Example 2 (`\label{example:small:b}`, lines 238–241): `Complex.orderOf_five_zmod_12`,
  `Complex.orderOf_five_zmod_4`, `Complex.gaussianPeriod_12_5_three_mul`,
  `Complex.gaussianPeriodSet_4_5`, `Complex.two_mul_gaussianPeriodSet_4_5_subset`,
  `Complex.color_eq_on_outer_diamond_12_5_3`, `Complex.exists_two_color_12_5_3`,
  `Complex.gaussianPeriodSet_3_5_subset`, `Complex.color_eq_on_G3_5_12_5_4`,
  `Complex.gaussianPeriodSet_12_5_eq_iUnion_rotations`, `Complex.exists_four_color_12_5_4`.
- Introduction rescaling remark (line 151): `Complex.gaussianPeriod_12_5_3_eq_two_mul_4_5_1`,
  `Complex.gaussianPeriod_12_5_3_not_pos_nat_mul_4_5_3`.

## Formalization notes

1. **Example 1 (`\label{example:small:a}`, line 190)**: The paper asserts that $\langle 2 \rangle$
   has three orbits on $\mathbb{Z}/27\mathbb{Z}$, claiming that
   $\mathcal{O}_{18} = \{[a] \in \mathbb{Z}/27\mathbb{Z} : 27 > \gcd(a, 27) > 1\}$. In fact,
   there are **four** orbits (`Complex.card_orbitRel_quotient_zmod_27`):
   $\{0\}$, $\{9, 18\}$, $\{3, 6, 12, 15, 21, 24\}$, and $(\mathbb{Z}/27\mathbb{Z})^\times$. The
   residue $[3]$ satisfies $1 < \gcd(3, 27) < 27$ but does not lie in the $\langle 2 \rangle$-orbit
   of $[18]$ (`Complex.three_not_mem_orbit_eighteen_zmod_27`). The plot-set and coloring
   conclusions remain valid because $\eta_{27, 2, 3} = 0 = \eta_{27, 2, 1}$.
2. **Introduction (line 151)**: The paper writes that $\eta_{n, \omega, k}$ is a positive integer
   multiple of $\eta_{n / \gcd(n, k), \omega, k}$, omitting the division of the third subscript $k$
   by $\gcd(n, k)$. For $n = 12, \omega = 5, k = 3$ (where $\gcd(12, 3) = 3$), we have
   $\eta_{12, 5, 3} = 2i = 2 \eta_{4, 5, 1}$, whereas $\eta_{4, 5, 3} = -i$, so $\eta_{12, 5, 3}$
   is not a positive integer multiple of $\eta_{4, 5, 3}$
   (`Complex.gaussianPeriod_12_5_3_not_pos_nat_mul_4_5_3`).
-/

public section

namespace Papers.arxiv_2012_10015

namespace Complex

/-! ### Private arithmetic and root-of-unity helpers -/

private theorem exp_two_pi_I_div_congr {n : ℕ} (hn : 0 < n) {a b : ℤ}
    (hab : a ≡ b [ZMOD (n : ℤ)]) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (n : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) / (n : ℂ)) := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hab.symm
  have ha : (a : ℂ) = (b : ℂ) + (t : ℂ) * (n : ℂ) := by
    have h1 : a = b + (n : ℤ) * t := by linarith
    push_cast [h1]
    ring
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [ha]
  have harg :
      2 * Real.pi * Complex.I * ((b : ℂ) + (t : ℂ) * (n : ℂ)) / (n : ℂ) =
        2 * Real.pi * Complex.I * (b : ℂ) / (n : ℂ) + (t : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp [hn0]
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem exp_two_pi_I_mul_div_three_ne_one {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / 3) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨k, hk⟩
  have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hcast : (a : ℂ) = ((3 * k : ℤ) : ℂ) := by
    push_cast
    apply mul_right_cancel₀ h2piI
    have h3 :
        2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) =
          3 * ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
      have := congrArg (fun z : ℂ ↦ (3 : ℂ) * z) hk
      linear_combination this
    linear_combination h3
  exact ha ⟨k, Int.cast_injective hcast⟩

private theorem one_add_exp_div_three_sum {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a) :
    1 + Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / 3) +
      Complex.exp (2 * Real.pi * Complex.I * ((2 * a : ℤ) : ℂ) / 3) = 0 := by
  set w := Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / 3) with hw_def
  have hw2 : Complex.exp (2 * Real.pi * Complex.I * ((2 * a : ℤ) : ℂ) / 3) = w ^ 2 := by
    rw [hw_def, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hw3 : w ^ 3 = 1 := by
    rw [hw_def, ← Complex.exp_nat_mul]
    have harg : (3 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / 3) =
        (a : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I a
  have hne : w - 1 ≠ 0 := sub_ne_zero.mpr (exp_two_pi_I_mul_div_three_ne_one ha)
  rw [hw2]
  apply mul_left_cancel₀ hne
  linear_combination hw3

private theorem orderOf_two_zmod_3 : orderOf (2 : ZMod 3) = 2 := by
  rw [orderOf_eq_iff (by norm_num)]
  decide

private theorem orderOf_two_zmod_9 : orderOf (2 : ZMod 9) = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  decide

private theorem gaussianPeriod_3_2_one : gaussianPeriod 3 2 1 = -1 := by
  rw [gaussianPeriod_def, Int.cast_ofNat, Nat.cast_ofNat, orderOf_two_zmod_3,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hsum := one_add_exp_div_three_sum (a := 1) (by omega)
  have h1 :
      Complex.exp (2 * Real.pi * Complex.I * ((2 ^ 0 * 1 : ℤ) : ℂ) / (3 : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / 3) := by
    norm_num
  have h2 :
      Complex.exp (2 * Real.pi * Complex.I * ((2 ^ 1 * 1 : ℤ) : ℂ) / (3 : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((2 * 1 : ℤ) : ℂ) / 3) := by
    norm_num
  rw [h1, h2]
  linear_combination hsum

private theorem not_three_dvd_two_pow (r : ℕ) : ¬ (3 : ℤ) ∣ (2 : ℤ) ^ r := by
  have hcop : Nat.Coprime 3 (2 ^ r) := (by decide : Nat.Coprime 3 2).pow_right r
  intro hdvd
  have hnat : 3 ∣ 2 ^ r := by
    have : (3 : ℤ) ∣ ((2 ^ r : ℕ) : ℤ) := by simpa using hdvd
    exact Int.natCast_dvd_natCast.mp this
  have hle : 3 ∣ Nat.gcd 3 (2 ^ r) := Nat.dvd_gcd dvd_rfl hnat
  rw [hcop.gcd_eq_one] at hle
  omega

private theorem gaussianPeriod_9_2_one : gaussianPeriod 9 2 1 = 0 := by
  rw [gaussianPeriod_def, Int.cast_ofNat, orderOf_two_zmod_9]
  have hsplit : (6 : ℕ) = 2 + 2 + 2 := rfl
  rw [hsplit, Finset.sum_range_add, Finset.sum_range_add,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have h2 : (2 : ℤ) ^ (2 + r) * 1 ≡ (2 : ℤ) ^ r + 3 * (2 : ℤ) ^ r [ZMOD (9 : ℤ)] := by
    have : (2 : ℤ) ^ (2 + r) * 1 = (2 : ℤ) ^ r + 3 * (2 : ℤ) ^ r := by
      rw [pow_add]
      ring
    rw [this]
  have h4 : (2 : ℤ) ^ (2 + 2 + r) * 1 ≡ (2 : ℤ) ^ r + 3 * (2 * (2 : ℤ) ^ r) [ZMOD (9 : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-(2 : ℤ) ^ r, ?_⟩
    rw [show 2 + 2 + r = 4 + r by omega, pow_add]
    ring
  rw [exp_two_pi_I_div_congr (by norm_num : 0 < 9) h2,
    exp_two_pi_I_div_congr (by norm_num : 0 < 9) h4]
  have ha1 :
      Complex.exp (2 * Real.pi * Complex.I * (((2 : ℤ) ^ r + 3 * (2 : ℤ) ^ r : ℤ) : ℂ) / 9) =
        Complex.exp (2 * Real.pi * Complex.I * (((2 : ℤ) ^ r * 1 : ℤ) : ℂ) / 9) *
          Complex.exp (2 * Real.pi * Complex.I * (((2 : ℤ) ^ r : ℤ) : ℂ) / 3) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have ha2 :
      Complex.exp
          (2 * Real.pi * Complex.I * (((2 : ℤ) ^ r + 3 * (2 * (2 : ℤ) ^ r) : ℤ) : ℂ) / 9) =
        Complex.exp (2 * Real.pi * Complex.I * (((2 : ℤ) ^ r * 1 : ℤ) : ℂ) / 9) *
          Complex.exp (2 * Real.pi * Complex.I * ((2 * (2 : ℤ) ^ r : ℤ) : ℂ) / 3) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [Nat.cast_ofNat, ha1, ha2]
  have hsum := one_add_exp_div_three_sum (not_three_dvd_two_pow r)
  linear_combination
    Complex.exp (2 * Real.pi * Complex.I * (((2 : ℤ) ^ r * 1 : ℤ) : ℂ) / 9) * hsum

/-! ### Example 1: $n = 27, \omega = 2, c = 9$ -/

/-- The multiplicative order of `2` modulo `27` is `18`. -/
theorem orderOf_two_zmod_27 : orderOf (2 : ZMod 27) = 18 := by
  rw [orderOf_eq_iff (by norm_num)]
  decide

private theorem mem_orbit_zmod_27_iff (x y : ZMod 27) :
    y ∈ MulAction.orbit (Subgroup.zpowers (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 27))) x ↔
      ∃ m < 18, (2 : ZMod 27) ^ m * x = y := by
  set u : (ZMod 27)ˣ := ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 27) with hu_def
  have hu_val : (u : ZMod 27) = 2 := by
    simp [hu_def, ZMod.coe_unitOfCoprime]
  have hu_ord : orderOf u = 18 := by
    rw [← orderOf_units, hu_val]
    exact orderOf_two_zmod_27
  constructor
  · rintro ⟨⟨g, ⟨k, rfl⟩⟩, rfl⟩
    refine ⟨(k % 18).toNat, ?_, ?_⟩
    · have h1 : 0 ≤ k % 18 := Int.emod_nonneg k (by norm_num)
      have h2 : k % 18 < 18 := Int.emod_lt_of_pos k (by norm_num)
      omega
    · have hpow : u ^ k = u ^ (k % 18).toNat := by
        have h18 : (18 : ℤ) = (orderOf u : ℤ) := by exact_mod_cast hu_ord.symm
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (by norm_num)),
          h18, zpow_mod_orderOf]
      change _ = (u ^ k : (ZMod 27)ˣ) • x
      rw [hpow, Units.smul_def, smul_eq_mul, Units.val_pow_eq_pow_val, hu_val]
  · rintro ⟨m, -, rfl⟩
    refine ⟨⟨u ^ (m : ℤ), ⟨m, rfl⟩⟩, ?_⟩
    change (u ^ (m : ℤ) : (ZMod 27)ˣ) • x = _
    rw [zpow_natCast, Units.smul_def, smul_eq_mul, Units.val_pow_eq_pow_val, hu_val]

/-- The $\langle 2 \rangle$-orbit of `0` in `ZMod 27` is `{0}`. -/
theorem orbit_zero_zmod_27 :
    MulAction.orbit (Subgroup.zpowers (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 27)))
      (0 : ZMod 27) = {0} := by
  ext y
  rw [mem_orbit_zmod_27_iff, Set.mem_singleton_iff]
  revert y
  decide

/-- The $\langle 2 \rangle$-orbit of `18` in `ZMod 27` is `{9, 18}`. -/
theorem orbit_eighteen_zmod_27 :
    MulAction.orbit (Subgroup.zpowers (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 27)))
      (18 : ZMod 27) = {9, 18} := by
  ext y
  rw [mem_orbit_zmod_27_iff]
  change (∃ m < 18, (2 : ZMod 27) ^ m * 18 = y) ↔ y = 9 ∨ y = 18
  revert y
  decide

/-- The $\langle 2 \rangle$-orbit of `3` in `ZMod 27` is `{3, 6, 12, 15, 21, 24}`. -/
theorem orbit_three_zmod_27 :
    MulAction.orbit (Subgroup.zpowers (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 27)))
      (3 : ZMod 27) = {3, 6, 12, 15, 21, 24} := by
  ext y
  rw [mem_orbit_zmod_27_iff]
  change (∃ m < 18, (2 : ZMod 27) ^ m * 3 = y) ↔
    y = 3 ∨ y = 6 ∨ y = 12 ∨ y = 15 ∨ y = 21 ∨ y = 24
  revert y
  decide

/-- The $\langle 2 \rangle$-orbit of `1` in `ZMod 27` consists of all units in `ZMod 27`. -/
theorem orbit_one_zmod_27 :
    MulAction.orbit (Subgroup.zpowers (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 27)))
      (1 : ZMod 27) = {a : ZMod 27 | IsUnit a} := by
  ext y
  rw [mem_orbit_zmod_27_iff]
  change (∃ m < 18, (2 : ZMod 27) ^ m * 1 = y) ↔ IsUnit y
  have hy : IsUnit y ↔ Nat.Coprime y.val 27 := by
    simpa [ZMod.natCast_zmod_val] using ZMod.isUnit_iff_coprime y.val 27
  rw [hy]
  revert y
  decide

/-- The action of $\langle 2 \rangle$ on `ZMod 27` has exactly `4` orbits. -/
theorem card_orbitRel_quotient_zmod_27 :
    Nat.card (MulAction.orbitRel.Quotient
      (Subgroup.zpowers (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 27))) (ZMod 27)) = 4 := by
  let cls : ZMod 27 → Fin 4 := fun y ↦
    if y = 0 then 0
    else if y = 9 ∨ y = 18 then 1
    else if y = 3 ∨ y = 6 ∨ y = 12 ∨ y = 15 ∨ y = 21 ∨ y = 24 then 2
    else 3
  have hcls_iff : ∀ x y : ZMod 27,
      (∃ m < 18, (2 : ZMod 27) ^ m * y = x) ↔ cls x = cls y := by
    decide
  have hrel_iff : ∀ x y : ZMod 27,
      (MulAction.orbitRel
        (Subgroup.zpowers (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 27)))
        (ZMod 27)) x y ↔ cls x = cls y := by
    intro x y
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g, hg⟩
      have hmem : x ∈ MulAction.orbit
          (Subgroup.zpowers (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 27))) y := ⟨g, hg⟩
      exact (hcls_iff x y).mp ((mem_orbit_zmod_27_iff y x).mp hmem)
    · intro hxy
      have hmem : x ∈ MulAction.orbit
          (Subgroup.zpowers (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 27))) y :=
        (mem_orbit_zmod_27_iff y x).mpr ((hcls_iff x y).mpr hxy)
      exact MulAction.mem_orbit_iff.mp hmem
  let toFin4 :
      MulAction.orbitRel.Quotient
        (Subgroup.zpowers (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 27))) (ZMod 27) →
          Fin 4 :=
    Quotient.lift cls (fun x y h ↦ (hrel_iff x y).mp h)
  have hbij : Function.Bijective toFin4 := by
    constructor
    · intro q₁ q₂ hq
      induction q₁ using Quotient.inductionOn with
      | h x =>
        induction q₂ using Quotient.inductionOn with
        | h y =>
          exact Quotient.sound ((hrel_iff x y).mpr hq)
    · intro i
      fin_cases i
      · exact ⟨Quotient.mk _ (0 : ZMod 27), rfl⟩
      · exact ⟨Quotient.mk _ (18 : ZMod 27), by change cls 18 = _; dsimp only [cls]; decide⟩
      · exact ⟨Quotient.mk _ (3 : ZMod 27), by change cls 3 = _; dsimp only [cls]; decide⟩
      · exact ⟨Quotient.mk _ (1 : ZMod 27), by change cls 1 = _; dsimp only [cls]; decide⟩
  rw [Nat.card_congr (Equiv.ofBijective toFin4 hbij), Nat.card_fin]

/-- The integer `3` satisfies `1 < gcd(3, 27) < 27`, yet `(3 : ZMod 27)` does not belong to the
$\langle 2 \rangle$-orbit of `18`. -/
theorem three_not_mem_orbit_eighteen_zmod_27 :
    1 < Nat.gcd 3 27 ∧ Nat.gcd 3 27 < 27 ∧
      (3 : ZMod 27) ∉
        MulAction.orbit
          (Subgroup.zpowers (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 27)))
          (18 : ZMod 27) := by
  refine ⟨by decide, by decide, ?_⟩
  rw [orbit_eighteen_zmod_27]
  decide

/-- The $\langle 2 \rangle$-orbit of `18` in `ZMod 27` is strictly smaller than the set of nonzero
non-units `{a : ZMod 27 | 1 < Nat.gcd a.val 27 ∧ Nat.gcd a.val 27 < 27}`. -/
theorem orbit_eighteen_ne_nonunit_nonzero_zmod_27 :
    MulAction.orbit
        (Subgroup.zpowers (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 27))) (18 : ZMod 27) ≠
      {a : ZMod 27 | 1 < Nat.gcd a.val 27 ∧ Nat.gcd a.val 27 < 27} := by
  intro heq
  have h3 : (3 : ZMod 27) ∈ {a : ZMod 27 | 1 < Nat.gcd a.val 27 ∧ Nat.gcd a.val 27 < 27} := by
    decide
  rw [← heq] at h3
  exact three_not_mem_orbit_eighteen_zmod_27.2.2 h3

/-- Evaluation of $\eta_{27, 2, 0} = 18$. -/
theorem gaussianPeriod_27_2_zero : gaussianPeriod 27 2 0 = 18 := by
  rw [gaussianPeriod_zero_right, Int.cast_ofNat, orderOf_two_zmod_27]
  norm_num

/-- Evaluation of $\eta_{27, 2, 1} = 0$. -/
theorem gaussianPeriod_27_2_one : gaussianPeriod 27 2 1 = 0 := by
  rw [gaussianPeriod_def, Int.cast_ofNat, orderOf_two_zmod_27]
  have hsplit : (18 : ℕ) = 6 + 6 + 6 := rfl
  rw [hsplit, Finset.sum_range_add, Finset.sum_range_add,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have h6 : (2 : ℤ) ^ (6 + r) * 1 ≡ (2 : ℤ) ^ r + 9 * (2 : ℤ) ^ r [ZMOD (27 : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-2 * (2 : ℤ) ^ r, ?_⟩
    rw [pow_add]
    ring
  have h12 : (2 : ℤ) ^ (6 + 6 + r) * 1 ≡ (2 : ℤ) ^ r + 9 * (2 * (2 : ℤ) ^ r) [ZMOD (27 : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-151 * (2 : ℤ) ^ r, ?_⟩
    rw [show 6 + 6 + r = 12 + r by omega, pow_add]
    ring
  rw [exp_two_pi_I_div_congr (by norm_num : 0 < 27) h6,
    exp_two_pi_I_div_congr (by norm_num : 0 < 27) h12]
  have ha1 :
      Complex.exp (2 * Real.pi * Complex.I * (((2 : ℤ) ^ r + 9 * (2 : ℤ) ^ r : ℤ) : ℂ) / 27) =
        Complex.exp (2 * Real.pi * Complex.I * (((2 : ℤ) ^ r * 1 : ℤ) : ℂ) / 27) *
          Complex.exp (2 * Real.pi * Complex.I * (((2 : ℤ) ^ r : ℤ) : ℂ) / 3) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have ha2 :
      Complex.exp
          (2 * Real.pi * Complex.I * (((2 : ℤ) ^ r + 9 * (2 * (2 : ℤ) ^ r) : ℤ) : ℂ) / 27) =
        Complex.exp (2 * Real.pi * Complex.I * (((2 : ℤ) ^ r * 1 : ℤ) : ℂ) / 27) *
          Complex.exp (2 * Real.pi * Complex.I * ((2 * (2 : ℤ) ^ r : ℤ) : ℂ) / 3) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [Nat.cast_ofNat, ha1, ha2]
  have hsum := one_add_exp_div_three_sum (not_three_dvd_two_pow r)
  linear_combination
    Complex.exp (2 * Real.pi * Complex.I * (((2 : ℤ) ^ r * 1 : ℤ) : ℂ) / 27) * hsum

/-- Evaluation of $\eta_{27, 2, 3} = 0$. -/
theorem gaussianPeriod_27_2_three : gaussianPeriod 27 2 3 = 0 := by
  have hcop : IsCoprime (2 : ℤ) (27 : ℤ) := ⟨14, -1, by norm_num⟩
  have h := gaussianPeriod_mul_divisor (n := 27) (c := 3) (by norm_num) (by norm_num)
    (by decide) hcop 1
  simp only [Nat.cast_ofNat, mul_one, show 27 / 3 = 9 from rfl, gaussianPeriod_9_2_one,
    mul_zero] at h
  exact h

/-- Evaluation of $\eta_{27, 2, 9} = -9$. -/
theorem gaussianPeriod_27_2_nine : gaussianPeriod 27 2 9 = -9 := by
  have hcop : IsCoprime (2 : ℤ) (27 : ℤ) := ⟨14, -1, by norm_num⟩
  have h := gaussianPeriod_mul_divisor (n := 27) (c := 9) (by norm_num) (by norm_num)
    (by decide) hcop 1
  have hord3 : orderOf ((2 : ℤ) : ZMod (27 / 9)) = 2 := by
    change orderOf ((2 : ℤ) : ZMod 3) = 2
    rw [Int.cast_ofNat, orderOf_two_zmod_3]
  rw [hord3] at h
  simp only [Nat.cast_ofNat, Int.cast_ofNat, mul_one, show 27 / 9 = 3 from rfl,
    orderOf_two_zmod_27, gaussianPeriod_3_2_one] at h
  norm_num at h
  exact h

/-- Evaluation of $\eta_{27, 2, 18} = -9$. -/
theorem gaussianPeriod_27_2_eighteen : gaussianPeriod 27 2 18 = -9 := by
  have hcop : IsCoprime (2 : ℤ) (27 : ℤ) := ⟨14, -1, by norm_num⟩
  have h18 : (18 : ℤ) = 9 * 2 ^ 1 := by norm_num
  rw [h18, gaussianPeriod_mul_pow (by norm_num) hcop 9 1, gaussianPeriod_27_2_nine]

/-- Complete closed-form evaluation of `gaussianPeriod 27 2 k` for every integer `k`. -/
theorem gaussianPeriod_27_2_eq (k : ℤ) :
    gaussianPeriod 27 2 k =
      if (27 : ℤ) ∣ k then 18 else if (9 : ℤ) ∣ k then -9 else 0 := by
  have hcop : IsCoprime (2 : ℤ) (27 : ℤ) := ⟨14, -1, by norm_num⟩
  have horb : ∀ x : ZMod 27,
      x = 0 ∨ (∃ j < 2, x = 9 * (2 : ZMod 27) ^ j) ∨
        (∃ j < 6, x = 3 * (2 : ZMod 27) ^ j) ∨ (∃ j < 18, x = 1 * (2 : ZMod 27) ^ j) := by
    decide
  rcases horb (k : ZMod 27) with h0 | ⟨j, hjlt, hj⟩ | ⟨j, -, hj⟩ | ⟨j, -, hj⟩
  · have h27 : (27 : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k 27).mp h0
    rw [ite_eq_left h27]
    have hmod : (k : ZMod 27) = ((0 : ℤ) : ZMod 27) := by simpa using h0
    rw [gaussianPeriod_congr_zmod_right (by norm_num) 2 hmod, gaussianPeriod_27_2_zero]
  · have hmod : (k : ZMod 27) = ((9 * (2 : ℤ) ^ j : ℤ) : ZMod 27) := by simpa using hj
    have h27 : ¬ (27 : ℤ) ∣ k := by
      intro hdvd
      have hk0 : (k : ZMod 27) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd k 27).mpr hdvd
      rw [hk0] at hj
      have hne : ∀ m < 2, (9 : ZMod 27) * (2 : ZMod 27) ^ m ≠ 0 := by decide
      exact hne j hjlt hj.symm
    have h9 : (9 : ℤ) ∣ k := by
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff k _ 27).mp hmod).symm
      refine ⟨(2 : ℤ) ^ j + 3 * t, ?_⟩
      have ht' : k - 9 * (2 : ℤ) ^ j = 27 * t := by simpa using ht
      linarith
    rw [ite_eq_right h27, ite_eq_left h9,
      gaussianPeriod_congr_zmod_right (by norm_num) 2 hmod,
      gaussianPeriod_mul_pow (by norm_num) hcop 9 j, gaussianPeriod_27_2_nine]
  · have hmod : (k : ZMod 27) = ((3 * (2 : ℤ) ^ j : ℤ) : ZMod 27) := by simpa using hj
    have h9 : ¬ (9 : ℤ) ∣ k := by
      intro hdvd
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff k _ 27).mp hmod).symm
      have ht' : k - 3 * (2 : ℤ) ^ j = 27 * t := by simpa using ht
      have h9dvd : (9 : ℤ) ∣ 3 * (2 : ℤ) ^ j := by
        obtain ⟨s, rfl⟩ := hdvd
        exact ⟨s - 3 * t, by linarith⟩
      have h3dvd : (3 : ℤ) ∣ (2 : ℤ) ^ j := by
        rcases h9dvd with ⟨s, hs⟩
        exact ⟨s, by linarith⟩
      exact not_three_dvd_two_pow j h3dvd
    have h27 : ¬ (27 : ℤ) ∣ k := fun h ↦ h9 (dvd_trans (by norm_num) h)
    rw [ite_eq_right h27, ite_eq_right h9,
      gaussianPeriod_congr_zmod_right (by norm_num) 2 hmod,
      gaussianPeriod_mul_pow (by norm_num) hcop 3 j, gaussianPeriod_27_2_three]
  · have hmod : (k : ZMod 27) = ((1 * (2 : ℤ) ^ j : ℤ) : ZMod 27) := by simpa using hj
    have h9 : ¬ (9 : ℤ) ∣ k := by
      intro hdvd
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff k _ 27).mp hmod).symm
      have ht' : k - 1 * (2 : ℤ) ^ j = 27 * t := by simpa using ht
      have h3dvd : (3 : ℤ) ∣ (2 : ℤ) ^ j := by
        obtain ⟨s, rfl⟩ := hdvd
        exact ⟨3 * s - 9 * t, by linarith⟩
      exact not_three_dvd_two_pow j h3dvd
    have h27 : ¬ (27 : ℤ) ∣ k := fun h ↦ h9 (dvd_trans (by norm_num) h)
    rw [ite_eq_right h27, ite_eq_right h9,
      gaussianPeriod_congr_zmod_right (by norm_num) 2 hmod,
      gaussianPeriod_mul_pow (by norm_num) hcop 1 j, gaussianPeriod_27_2_one]

/-- The plot set $\mathsf{G}(27, 2)$ equals `{18, 0, -9}`. -/
theorem gaussianPeriodSet_27_2 : gaussianPeriodSet 27 2 = {18, 0, -9} := by
  ext z
  rw [gaussianPeriodSet_eq_range_int (by norm_num)]
  constructor
  · rintro ⟨k, rfl⟩
    dsimp only
    rw [gaussianPeriod_27_2_eq]
    split_ifs <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, gaussianPeriod_27_2_zero⟩
    · exact ⟨1, gaussianPeriod_27_2_one⟩
    · exact ⟨9, gaussianPeriod_27_2_nine⟩

/-- The plot set $\mathsf{G}(27, 2)$ has cardinality `3`. -/
theorem ncard_gaussianPeriodSet_27_2 : (gaussianPeriodSet 27 2).ncard = 3 := by
  rw [gaussianPeriodSet_27_2]
  rw [Set.ncard_insert_of_notMem (by norm_num) (Set.toFinite _)]
  rw [Set.ncard_insert_of_notMem (by norm_num) (Set.toFinite _)]
  rw [Set.ncard_singleton]

/-- Any coloring compatible with `(n, ω, c) = (27, 2, 9)` assigns the same color to
$\eta_{27, 2, 0}$ and $\eta_{27, 2, 9}$. -/
theorem color_eq_27_2_9 {α : Type*} {κ : ℂ → α} (hκ : IsColoringCompatible 27 2 9 κ) :
    κ (gaussianPeriod 27 2 0) = κ (gaussianPeriod 27 2 9) := by
  rw [isColoringCompatible_iff (by norm_num)] at hκ
  exact hκ 0 9 (by decide)

/-- Any coloring compatible with `(n, ω, c) = (27, 2, 9)` assigns the same color to `18` and `-9`.
-/
theorem color_18_eq_neg_9_of_compatible {α : Type*} {κ : ℂ → α}
    (hκ : IsColoringCompatible 27 2 9 κ) :
    κ 18 = κ (-9) := by
  have h := color_eq_27_2_9 hκ
  rwa [gaussianPeriod_27_2_zero, gaussianPeriod_27_2_nine] at h

/-- There exists a `2`-coloring compatible with `(27, 2, 9)` that assigns a distinct color to
$\eta_{27, 2, 1}$ from $\eta_{27, 2, 0}$. -/
theorem exists_two_color_compatible_27_2_9 :
    ∃ κ : ℂ → Bool,
      IsColoringCompatible 27 2 9 κ ∧ κ (gaussianPeriod 27 2 1) ≠ κ (gaussianPeriod 27 2 0) := by
  refine ⟨fun z ↦ decide (z = 0), ?_, ?_⟩
  · rw [isColoringCompatible_iff (by norm_num)]
    intro k₁ k₂ hk
    rw [gaussianPeriod_27_2_eq k₁, gaussianPeriod_27_2_eq k₂]
    have hdvd_iff : (9 : ℤ) ∣ k₁ ↔ (9 : ℤ) ∣ k₂ := by
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hk
      have ht' : k₂ - k₁ = 9 * t := by simpa using ht
      constructor
      · rintro ⟨s, hs⟩
        exact ⟨s + t, by linarith⟩
      · rintro ⟨s, hs⟩
        exact ⟨s - t, by linarith⟩
    by_cases h9₁ : (9 : ℤ) ∣ k₁
    · have h9₂ : (9 : ℤ) ∣ k₂ := hdvd_iff.mp h9₁
      by_cases h27₁ : (27 : ℤ) ∣ k₁ <;> by_cases h27₂ : (27 : ℤ) ∣ k₂ <;>
        simp [h9₁, h9₂, h27₁, h27₂]
    · have h9₂ : ¬ (9 : ℤ) ∣ k₂ := fun h ↦ h9₁ (hdvd_iff.mpr h)
      have h27₁ : ¬ (27 : ℤ) ∣ k₁ := fun h ↦ h9₁ (dvd_trans (by norm_num) h)
      have h27₂ : ¬ (27 : ℤ) ∣ k₂ := fun h ↦ h9₂ (dvd_trans (by norm_num) h)
      simp [h9₁, h9₂, h27₁, h27₂]
  · rw [gaussianPeriod_27_2_one, gaussianPeriod_27_2_zero]
    norm_num

/-- Any coloring compatible with `(n, ω, c) = (27, 2, 9)` uses at most `2` colors on
$\mathsf{G}(27, 2)$. -/
theorem ncard_image_color_27_2_9_le_two {α : Type*} {κ : ℂ → α}
    (hκ : IsColoringCompatible 27 2 9 κ) :
    (κ '' gaussianPeriodSet 27 2).ncard ≤ 2 := by
  have heq : κ '' gaussianPeriodSet 27 2 = {κ 18, κ 0} := by
    rw [gaussianPeriodSet_27_2]
    ext y
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, rfl | rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl (color_18_eq_neg_9_of_compatible hκ).symm
    · rintro (rfl | rfl)
      · exact ⟨18, Or.inl rfl, rfl⟩
      · exact ⟨0, Or.inr (Or.inl rfl), rfl⟩
  rw [heq]
  exact le_trans (Set.ncard_insert_le _ _) (by simp [Set.ncard_singleton])

/-! ### Example 2: $n = 12, \omega = 5$, with $c = 3$ and $c = 4$ -/

/-- The multiplicative order of `5` modulo `12` is `2`. -/
theorem orderOf_five_zmod_12 : orderOf (5 : ZMod 12) = 2 := by
  rw [orderOf_eq_iff (by norm_num)]
  decide

/-- The multiplicative order of `5` modulo `4` is `1`. -/
theorem orderOf_five_zmod_4 : orderOf (5 : ZMod 4) = 1 := by
  rw [orderOf_eq_iff (by norm_num)]
  decide

/-- The multiplicative order of `5` modulo `3` is `2`. -/
theorem orderOf_five_zmod_3 : orderOf (5 : ZMod 3) = 2 := by
  rw [orderOf_eq_iff (by norm_num)]
  decide

/-- Rescaling identity $\eta_{12, 5, 3k} = 2 \eta_{4, 5, k}$ for all integers `k`. -/
theorem gaussianPeriod_12_5_three_mul (k : ℤ) :
    gaussianPeriod 12 5 (3 * k) = 2 * gaussianPeriod 4 5 k := by
  have hcop : IsCoprime (5 : ℤ) (12 : ℤ) := ⟨5, -2, by norm_num⟩
  have h := gaussianPeriod_mul_divisor (n := 12) (c := 3) (by norm_num) (by norm_num)
    (by decide) hcop k
  have hord4 : orderOf ((5 : ℤ) : ZMod (12 / 3)) = 1 := by
    change orderOf ((5 : ℤ) : ZMod 4) = 1
    rw [Int.cast_ofNat, orderOf_five_zmod_4]
  rw [hord4] at h
  simp only [Nat.cast_ofNat, Int.cast_ofNat, show 12 / 3 = 4 from rfl, orderOf_five_zmod_12] at h
  norm_num at h
  exact h

/-- Rescaling identity $\eta_{12, 5, 4k} = \eta_{3, 5, k}$ for all integers `k`. -/
theorem gaussianPeriod_12_5_four_mul (k : ℤ) :
    gaussianPeriod 12 5 (4 * k) = gaussianPeriod 3 5 k := by
  have hcop : IsCoprime (5 : ℤ) (12 : ℤ) := ⟨5, -2, by norm_num⟩
  have h := gaussianPeriod_mul_divisor (n := 12) (c := 4) (by norm_num) (by norm_num)
    (by decide) hcop k
  have hord3 : orderOf ((5 : ℤ) : ZMod (12 / 4)) = 2 := by
    change orderOf ((5 : ℤ) : ZMod 3) = 2
    rw [Int.cast_ofNat, orderOf_five_zmod_3]
  rw [hord3] at h
  simp only [Nat.cast_ofNat, Int.cast_ofNat, show 12 / 4 = 3 from rfl, orderOf_five_zmod_12] at h
  norm_num at h
  exact h

/-- Exact formula $\eta_{4, 5, k} = e^{2\pi i k / 4}$ for every integer `k`. -/
theorem gaussianPeriod_4_5 (k : ℤ) :
    gaussianPeriod 4 5 k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) := by
  rw [gaussianPeriod_def, Int.cast_ofNat, orderOf_five_zmod_4, Finset.sum_range_one]
  simp

private theorem gaussianPeriod_4_5_eval_0 : gaussianPeriod 4 5 0 = 1 := by
  rw [gaussianPeriod_4_5]
  simp

private theorem gaussianPeriod_4_5_eval_1 : gaussianPeriod 4 5 1 = Complex.I := by
  rw [gaussianPeriod_4_5]
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / 4 = (Real.pi / 2 : ℝ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I]
  simp

private theorem gaussianPeriod_4_5_eval_2 : gaussianPeriod 4 5 2 = -1 := by
  rw [gaussianPeriod_4_5]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((2 : ℤ) : ℂ) / 4 = Real.pi * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_pi_mul_I]

private theorem gaussianPeriod_4_5_eval_3 : gaussianPeriod 4 5 3 = -Complex.I := by
  rw [gaussianPeriod_4_5]
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((3 : ℤ) : ℂ) / 4 =
        Real.pi * Complex.I + (Real.pi / 2 : ℝ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_mul_I]
  simp

/-- The plot set $\mathsf{G}(4, 5)$ equals `{1, -1, i, -i}`. -/
theorem gaussianPeriodSet_4_5 : gaussianPeriodSet 4 5 = {1, -1, Complex.I, -Complex.I} := by
  ext z
  rw [gaussianPeriodSet_eq_range_int (by norm_num)]
  constructor
  · rintro ⟨k, rfl⟩
    dsimp only
    have hmod : k ≡ k % 4 [ZMOD (4 : ℤ)] := (Int.mod_modEq k 4).symm
    rw [gaussianPeriod_congr_mod_right (by norm_num) 5 hmod]
    have h0 : 0 ≤ k % 4 := Int.emod_nonneg k (by norm_num)
    have h4 : k % 4 < 4 := Int.emod_lt_of_pos k (by norm_num)
    have hcases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hcases with h | h | h | h <;> rw [h]
    · exact Or.inl gaussianPeriod_4_5_eval_0
    · exact Or.inr (Or.inr (Or.inl gaussianPeriod_4_5_eval_1))
    · exact Or.inr (Or.inl gaussianPeriod_4_5_eval_2)
    · exact Or.inr (Or.inr (Or.inr gaussianPeriod_4_5_eval_3))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, gaussianPeriod_4_5_eval_0⟩
    · exact ⟨2, gaussianPeriod_4_5_eval_2⟩
    · exact ⟨1, gaussianPeriod_4_5_eval_1⟩
    · exact ⟨3, gaussianPeriod_4_5_eval_3⟩

/-- The rescaled plot set $2 \cdot \mathsf{G}(4, 5)$ is contained in $\mathsf{G}(12, 5)$. -/
theorem two_mul_gaussianPeriodSet_4_5_subset :
    (fun z : ℂ ↦ (2 : ℂ) * z) '' gaussianPeriodSet 4 5 ⊆ gaussianPeriodSet 12 5 := by
  have hcop : IsCoprime (5 : ℤ) (12 : ℤ) := ⟨5, -2, by norm_num⟩
  have h := smul_gaussianPeriodSet_subset (n := 12) (c := 3) (by norm_num) (by norm_num)
    (by decide) hcop
  simpa [show 12 / 3 = 4 from rfl, orderOf_five_zmod_12, orderOf_five_zmod_4] using h

/-- Explicit description $2 \cdot \mathsf{G}(4, 5) = \{2, -2, 2i, -2i\}$. -/
theorem two_mul_gaussianPeriodSet_4_5_eq :
    (fun z : ℂ ↦ (2 : ℂ) * z) '' gaussianPeriodSet 4 5 =
      {2, -2, 2 * Complex.I, -2 * Complex.I} := by
  rw [gaussianPeriodSet_4_5]
  ext z
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, rfl | rfl | rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, Or.inl rfl, by ring⟩
    · exact ⟨-1, Or.inr (Or.inl rfl), by ring⟩
    · exact ⟨Complex.I, Or.inr (Or.inr (Or.inl rfl)), by ring⟩
    · exact ⟨-Complex.I, Or.inr (Or.inr (Or.inr rfl)), by ring⟩

/-- Closed-form evaluation of $\eta_{3, 5, k}$ for every integer `k`. -/
theorem gaussianPeriod_3_5_eq (k : ℤ) :
    gaussianPeriod 3 5 k = if (3 : ℤ) ∣ k then 2 else -1 := by
  have hmod52 : (5 : ℤ) ≡ 2 [ZMOD (3 : ℤ)] := by decide
  rw [gaussianPeriod_congr_mod_mid (by norm_num) hmod52 k]
  by_cases h3 : (3 : ℤ) ∣ k
  · rw [ite_eq_left h3]
    have hk0 : k ≡ 0 [ZMOD (3 : ℤ)] := Int.modEq_zero_iff_dvd.mpr h3
    rw [gaussianPeriod_congr_mod_right (by norm_num) 2 hk0, gaussianPeriod_zero_right,
      Int.cast_ofNat, orderOf_two_zmod_3]
    norm_num
  · rw [ite_eq_right h3]
    have h0 : 0 ≤ k % 3 := Int.emod_nonneg k (by norm_num)
    have h3lt : k % 3 < 3 := Int.emod_lt_of_pos k (by norm_num)
    have hne0 : k % 3 ≠ 0 := fun h ↦ h3 (Int.dvd_of_emod_eq_zero h)
    have hmod : k ≡ k % 3 [ZMOD (3 : ℤ)] := (Int.mod_modEq k 3).symm
    rw [gaussianPeriod_congr_mod_right (by norm_num) 2 hmod]
    have hcases : k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hcases with h | h <;> rw [h]
    · exact gaussianPeriod_3_2_one
    · have hcop : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
      have hmul := gaussianPeriod_mul_pow (n := 3) (by norm_num) hcop 1 1
      simpa using hmul.trans gaussianPeriod_3_2_one

/-- The plot set $\mathsf{G}(3, 5)$ equals `{2, -1}`. -/
theorem gaussianPeriodSet_3_5 : gaussianPeriodSet 3 5 = {2, -1} := by
  ext z
  rw [gaussianPeriodSet_eq_range_int (by norm_num)]
  constructor
  · rintro ⟨k, rfl⟩
    dsimp only
    rw [gaussianPeriod_3_5_eq]
    split_ifs <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, by dsimp only; rw [gaussianPeriod_3_5_eq]; simp⟩
    · exact ⟨1, by dsimp only; rw [gaussianPeriod_3_5_eq]; simp⟩

/-- The plot set $\mathsf{G}(3, 5)$ is contained in $\mathsf{G}(12, 5)$. -/
theorem gaussianPeriodSet_3_5_subset : gaussianPeriodSet 3 5 ⊆ gaussianPeriodSet 12 5 := by
  have hcop : IsCoprime (5 : ℤ) (12 : ℤ) := ⟨5, -2, by norm_num⟩
  have h := smul_gaussianPeriodSet_subset (n := 12) (c := 4) (by norm_num) (by norm_num)
    (by decide) hcop
  simpa [show 12 / 4 = 3 from rfl, orderOf_five_zmod_12, orderOf_five_zmod_3] using h

/-- Chinese Remainder Theorem factorization $\eta_{12, 5, k} = \eta_{3, 5, k} \cdot \eta_{4, 5, -k}$
for every integer `k`. -/
theorem gaussianPeriod_12_5_eq (k : ℤ) :
    gaussianPeriod 12 5 k = gaussianPeriod 3 5 k * gaussianPeriod 4 5 (-k) := by
  have hcop : IsCoprime (5 : ℤ) ((3 * 4 : ℕ) : ℤ) := ⟨5, -2, by norm_num⟩
  have hord : (orderOf (5 : ZMod 3)).Coprime (orderOf (5 : ZMod 4)) := by
    rw [orderOf_five_zmod_3, orderOf_five_zmod_4]
    decide
  have h := gaussianPeriod_mul_of_coprime (n₁ := 3) (n₂ := 4) (by norm_num) (by norm_num)
    (by decide) hcop hord (b₁ := 1) (b₂ := -1) (by decide) (by decide) k
  simpa using h

/-- Complete description of the plot set $\mathsf{G}(12, 5)$ as the union of the outer diamond
`{2, -2, 2i, -2i}` and the inner diamond `{1, -1, i, -i}`. -/
theorem gaussianPeriodSet_12_5 :
    gaussianPeriodSet 12 5 =
      {2, -2, 2 * Complex.I, -2 * Complex.I, 1, -1, Complex.I, -Complex.I} := by
  have hcop : IsCoprime (5 : ℤ) ((3 * 4 : ℕ) : ℤ) := ⟨5, -2, by norm_num⟩
  have hord : (orderOf (5 : ZMod 3)).Coprime (orderOf (5 : ZMod 4)) := by
    rw [orderOf_five_zmod_3, orderOf_five_zmod_4]
    decide
  have hprod := gaussianPeriodSet_mul_of_coprime (n₁ := 3) (n₂ := 4) (by norm_num) (by norm_num)
    (by decide) hcop hord
  rw [show 3 * 4 = 12 from rfl, gaussianPeriodSet_3_5, gaussianPeriodSet_4_5] at hprod
  rw [hprod]
  ext z
  simp only [Set.mem_image2, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, rfl | rfl, b, rfl | rfl | rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨2, Or.inl rfl, 1, Or.inl rfl, by ring⟩
    · exact ⟨2, Or.inl rfl, -1, Or.inr (Or.inl rfl), by ring⟩
    · exact ⟨2, Or.inl rfl, Complex.I, Or.inr (Or.inr (Or.inl rfl)), by ring⟩
    · exact ⟨2, Or.inl rfl, -Complex.I, Or.inr (Or.inr (Or.inr rfl)), by ring⟩
    · exact ⟨-1, Or.inr rfl, -1, Or.inr (Or.inl rfl), by ring⟩
    · exact ⟨-1, Or.inr rfl, 1, Or.inl rfl, by ring⟩
    · exact ⟨-1, Or.inr rfl, -Complex.I, Or.inr (Or.inr (Or.inr rfl)), by ring⟩
    · exact ⟨-1, Or.inr rfl, Complex.I, Or.inr (Or.inr (Or.inl rfl)), by ring⟩

/-- The plot set $\mathsf{G}(12, 5)$ has cardinality `8`. -/
theorem ncard_gaussianPeriodSet_12_5 : (gaussianPeriodSet 12 5).ncard = 8 := by
  rw [gaussianPeriodSet_12_5]
  rw [Set.ncard_insert_of_notMem (by simp [Complex.ext_iff]; norm_num) (Set.toFinite _)]
  rw [Set.ncard_insert_of_notMem (by simp [Complex.ext_iff]; norm_num) (Set.toFinite _)]
  rw [Set.ncard_insert_of_notMem (by simp [Complex.ext_iff]; norm_num) (Set.toFinite _)]
  rw [Set.ncard_insert_of_notMem (by simp [Complex.ext_iff]; norm_num) (Set.toFinite _)]
  rw [Set.ncard_insert_of_notMem (by simp [Complex.ext_iff]; norm_num) (Set.toFinite _)]
  rw [Set.ncard_insert_of_notMem (by simp [Complex.ext_iff]) (Set.toFinite _)]
  rw [Set.ncard_insert_of_notMem (by simp [Complex.ext_iff]; norm_num) (Set.toFinite _)]
  rw [Set.ncard_singleton]

/-- With coloring parameter `c = 3`, all points of the outer diamond `{2, -2, 2i, -2i}` must
receive the same color. -/
theorem color_eq_on_outer_diamond_12_5_3 {α : Type*} {κ : ℂ → α}
    (hκ : IsColoringCompatible 12 5 3 κ) :
    ∀ z ∈ ({2, -2, 2 * Complex.I, -2 * Complex.I} : Set ℂ),
      ∀ w ∈ ({2, -2, 2 * Complex.I, -2 * Complex.I} : Set ℂ), κ z = κ w := by
  have hcop : IsCoprime (5 : ℤ) (12 : ℤ) := ⟨5, -2, by norm_num⟩
  have hsub := smul_gaussianPeriodSet_subset_colorClass (n := 12) (c := 3) (by norm_num)
    (by norm_num) (by decide) hcop
  have hord4 : orderOf ((5 : ℤ) : ZMod (12 / 3)) = 1 := by
    change orderOf ((5 : ℤ) : ZMod 4) = 1
    rw [Int.cast_ofNat, orderOf_five_zmod_4]
  rw [hord4] at hsub
  simp only [show 12 / 3 = 4 from rfl, Int.cast_ofNat, orderOf_five_zmod_12,
    show 2 / 1 = 2 from rfl, Nat.cast_ofNat, two_mul_gaussianPeriodSet_4_5_eq] at hsub
  intro z hz w hw
  exact (isColoringCompatible_def 12 5 3 κ).mp hκ 3 (by decide) z (hsub hz) w (hsub hw)

/-- With coloring parameter `c = 3`, there exists a compatible `2`-coloring that separates the outer
diamond `{2, -2, 2i, -2i}` from the inner diamond `{1, -1, i, -i}`. -/
theorem exists_two_color_12_5_3 :
    ∃ κ : ℂ → Bool,
      IsColoringCompatible 12 5 3 κ ∧
        (∀ z ∈ ({2, -2, 2 * Complex.I, -2 * Complex.I} : Set ℂ), κ z = true) ∧
        (∀ z ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ), κ z = false) := by
  let κ : ℂ → Bool := fun z ↦
    decide (z = 2 ∨ z = -2 ∨ z = 2 * Complex.I ∨ z = -2 * Complex.I)
  have hval : ∀ k : ℤ, κ (gaussianPeriod 12 5 k) = decide ((3 : ℤ) ∣ k) := by
    intro k
    rw [gaussianPeriod_12_5_eq, gaussianPeriod_3_5_eq]
    have h4 : gaussianPeriod 4 5 (-k) ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := by
      rw [← gaussianPeriodSet_4_5]
      exact gaussianPeriod_mem_gaussianPeriodSet (by norm_num) 5 (-k)
    by_cases h3 : (3 : ℤ) ∣ k
    · rw [ite_eq_left h3, decide_eq_true h3]
      rcases h4 with h | h | h | h <;> rw [h] <;> simp [κ]
    · rw [ite_eq_right h3, decide_eq_false h3]
      rcases h4 with h | h | h | h
      · rw [h]; simp [κ, Complex.ext_iff]; norm_num
      · rw [h]; simp [κ, Complex.ext_iff]; norm_num
      · rw [h]; simp [κ, Complex.ext_iff]; norm_num
      · rw [Set.mem_singleton_iff.mp h]; simp [κ, Complex.ext_iff]; norm_num
  refine ⟨κ, ?_, ?_, ?_⟩
  · rw [isColoringCompatible_iff (by norm_num)]
    intro k₁ k₂ hk
    rw [hval k₁, hval k₂]
    have hdvd_iff : (3 : ℤ) ∣ k₁ ↔ (3 : ℤ) ∣ k₂ := by
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hk
      have ht' : k₂ - k₁ = 3 * t := by simpa using ht
      exact ⟨fun ⟨s, hs⟩ ↦ ⟨s + t, by linarith⟩, fun ⟨s, hs⟩ ↦ ⟨s - t, by linarith⟩⟩
    simp [hdvd_iff]
  · rintro z (rfl | rfl | rfl | rfl) <;> simp [κ]
  · rintro z (rfl | rfl | rfl | rfl)
    · simp [κ, Complex.ext_iff]; norm_num
    · simp [κ, Complex.ext_iff]; norm_num
    · simp [κ, Complex.ext_iff]; norm_num
    · simp [κ, Complex.ext_iff]; norm_num

/-- With coloring parameter `c = 4`, the pair of points in $\mathsf{G}(3, 5) = \{2, -1\}$ must
receive the same color. -/
theorem color_eq_on_G3_5_12_5_4 {α : Type*} {κ : ℂ → α}
    (hκ : IsColoringCompatible 12 5 4 κ) :
    ∀ z ∈ gaussianPeriodSet 3 5, ∀ w ∈ gaussianPeriodSet 3 5, κ z = κ w := by
  have hcop : IsCoprime (5 : ℤ) (12 : ℤ) := ⟨5, -2, by norm_num⟩
  have hsub := smul_gaussianPeriodSet_subset_colorClass (n := 12) (c := 4) (by norm_num)
    (by norm_num) (by decide) hcop
  have hord3 : orderOf ((5 : ℤ) : ZMod (12 / 4)) = 2 := by
    change orderOf ((5 : ℤ) : ZMod 3) = 2
    rw [Int.cast_ofNat, orderOf_five_zmod_3]
  rw [hord3] at hsub
  simp only [show 12 / 4 = 3 from rfl, Int.cast_ofNat, orderOf_five_zmod_12,
    show 2 / 2 = 1 from rfl, Nat.cast_one, one_mul, Set.image_id'] at hsub
  intro z hz w hw
  exact (isColoringCompatible_def 12 5 4 κ).mp hκ 4 (by decide) z (hsub hz) w (hsub hw)

/-- Each color class of `(12, 5, 4)` is the rotation of $\mathsf{G}(3, 5)$ by
$e^{-2\pi i j / 4}$. -/
theorem gaussianPeriodColorClass_12_5_4 (j : ℤ) :
    gaussianPeriodColorClass 12 5 4 j =
      (fun z : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * (-j : ℂ) / 4) * z) ''
        gaussianPeriodSet 3 5 := by
  ext z
  simp only [mem_gaussianPeriodColorClass_iff, Set.mem_image]
  constructor
  · rintro ⟨k, hkj, rfl⟩
    refine ⟨gaussianPeriod 3 5 k, gaussianPeriod_mem_gaussianPeriodSet (by norm_num) 5 k, ?_⟩
    rw [gaussianPeriod_12_5_eq, mul_comm, gaussianPeriod_congr_mod_right (by norm_num) 5 hkj.neg,
      gaussianPeriod_4_5]
    push_cast
    rfl
  · rintro ⟨w, hw, rfl⟩
    rw [gaussianPeriodSet_eq_range_int (by norm_num)] at hw
    rcases hw with ⟨m, rfl⟩
    refine ⟨4 * m - 3 * j, ?_, ?_⟩
    · rw [Int.modEq_iff_dvd]
      exact ⟨j - m, by ring⟩
    · rw [gaussianPeriod_12_5_eq]
      have hmod3 : 4 * m - 3 * j ≡ m [ZMOD (3 : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨j - m, by ring⟩
      have hmod4 : -(4 * m - 3 * j) ≡ -j [ZMOD (4 : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨m - j, by ring⟩
      rw [gaussianPeriod_congr_mod_right (by norm_num) 5 hmod3,
        gaussianPeriod_congr_mod_right (by norm_num) 5 hmod4, gaussianPeriod_4_5, mul_comm]
      push_cast
      rfl

/-- Rotation by $2\pi / 4$ agrees with rotation by $2\pi \cdot 5 / 4$, and $\mathsf{G}(12, 5)$ is
the union of the four quarter-turn rotations of $\mathsf{G}(3, 5)$. -/
theorem gaussianPeriodSet_12_5_eq_iUnion_rotations :
    Complex.exp (2 * Real.pi * Complex.I * 5 / 4) = Complex.exp (2 * Real.pi * Complex.I / 4) ∧
      gaussianPeriodSet 12 5 =
        ⋃ r : Fin 4,
          (fun z : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / 4) * z) ''
            gaussianPeriodSet 3 5 := by
  constructor
  · have hmod : (5 : ℤ) ≡ 1 [ZMOD (4 : ℤ)] := by decide
    have h := exp_two_pi_I_div_congr (by norm_num : 0 < 4) hmod
    simpa using h
  · ext z
    rw [Set.mem_iUnion, gaussianPeriodSet_eq_range_int (by norm_num)]
    constructor
    · rintro ⟨k, rfl⟩
      have h0 : 0 ≤ (-k) % 4 := Int.emod_nonneg (-k) (by norm_num)
      have h4 : (-k) % 4 < 4 := Int.emod_lt_of_pos (-k) (by norm_num)
      refine ⟨⟨((-k) % 4).toNat, by omega⟩, gaussianPeriod 3 5 k,
        gaussianPeriod_mem_gaussianPeriodSet (by norm_num) 5 k, ?_⟩
      dsimp only
      rw [gaussianPeriod_12_5_eq, mul_comm]
      congr 1
      have hmod : ((((-k) % 4).toNat : ℕ) : ℤ) ≡ -k [ZMOD (4 : ℤ)] := by
        rw [Int.toNat_of_nonneg h0]
        exact Int.mod_modEq (-k) 4
      rw [← gaussianPeriod_congr_mod_right (by norm_num) 5 hmod, gaussianPeriod_4_5]
      push_cast
      rfl
    · rintro ⟨r, w, hw, rfl⟩
      have hmem :
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / 4) * w ∈
            gaussianPeriodColorClass 12 5 4 (-(r : ℤ)) := by
        rw [gaussianPeriodColorClass_12_5_4]
        refine ⟨w, hw, ?_⟩
        simp
      have hsub := gaussianPeriodColorClass_subset_gaussianPeriodSet (by norm_num : 0 < 12) 5 4
        (-(r : ℤ)) hmem
      rwa [← gaussianPeriodSet_eq_range_int (by norm_num : 0 < 12) 5]

/-- With coloring parameter `c = 4`, there exists a compatible `4`-coloring assigning a distinct
color to each of the four quarter-turn rotations of $\mathsf{G}(3, 5)$. -/
theorem exists_four_color_12_5_4 :
    ∃ κ : ℂ → Fin 4,
      IsColoringCompatible 12 5 4 κ ∧
        ∀ r : Fin 4,
          ∀ z ∈ (fun w : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / 4) * w) ''
              gaussianPeriodSet 3 5,
            κ z = r := by
  let κ : ℂ → Fin 4 := fun z ↦
    if z = 2 ∨ z = -1 then 0
    else if z = 2 * Complex.I ∨ z = -Complex.I then 1
    else if z = -2 ∨ z = 1 then 2
    else 3
  have hrot_exp : ∀ r : Fin 4,
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / 4) =
        match r with
        | ⟨0, _⟩ => 1
        | ⟨1, _⟩ => Complex.I
        | ⟨2, _⟩ => -1
        | ⟨3, _⟩ => -Complex.I := by
    intro r
    fin_cases r
    · simp
    · simpa [gaussianPeriod_4_5] using gaussianPeriod_4_5_eval_1
    · simpa [gaussianPeriod_4_5] using gaussianPeriod_4_5_eval_2
    · simpa [gaussianPeriod_4_5] using gaussianPeriod_4_5_eval_3
  have hrot : ∀ r : Fin 4,
      ∀ z ∈ (fun w : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / 4) * w) ''
          gaussianPeriodSet 3 5,
        κ z = r := by
    intro r z hz
    rw [gaussianPeriodSet_3_5] at hz
    rcases hz with ⟨w, rfl | rfl, rfl⟩
    · dsimp only
      rw [hrot_exp r]
      fin_cases r <;> dsimp only <;> simp [κ, Complex.ext_iff] <;> norm_num
    · dsimp only
      rw [hrot_exp r]
      fin_cases r <;> dsimp only <;> simp [κ, Complex.ext_iff] <;> norm_num
  refine ⟨κ, ?_, hrot⟩
  rw [isColoringCompatible_iff (by norm_num)]
  intro k₁ k₂ hk
  have hmem : ∀ k : ℤ,
      gaussianPeriod 12 5 k ∈
        (fun w : ℂ ↦
            Complex.exp (2 * Real.pi * Complex.I * ((((-k) % 4).toNat : ℕ) : ℂ) / 4) * w) ''
          gaussianPeriodSet 3 5 := by
    intro k
    refine ⟨gaussianPeriod 3 5 k, gaussianPeriod_mem_gaussianPeriodSet (by norm_num) 5 k, ?_⟩
    dsimp only
    rw [gaussianPeriod_12_5_eq, mul_comm (gaussianPeriod 3 5 k) (gaussianPeriod 4 5 (-k))]
    congr 1
    have h0 : 0 ≤ (-k) % 4 := Int.emod_nonneg (-k) (by norm_num)
    have hmod : ((((-k) % 4).toNat : ℕ) : ℤ) ≡ -k [ZMOD (4 : ℤ)] := by
      rw [Int.toNat_of_nonneg h0]
      exact Int.mod_modEq (-k) 4
    rw [← gaussianPeriod_congr_mod_right (by norm_num) 5 hmod, gaussianPeriod_4_5]
    simp only [Int.cast_natCast]
  have hrem_eq : ((-k₁) % 4).toNat = ((-k₂) % 4).toNat := by
    have hneg : (-k₁) % 4 = (-k₂) % 4 := hk.neg
    rw [hneg]
  have hlt₁ : ((-k₁) % 4).toNat < 4 := by
    have h0 : 0 ≤ (-k₁) % 4 := Int.emod_nonneg (-k₁) (by norm_num)
    have h4 : (-k₁) % 4 < 4 := Int.emod_lt_of_pos (-k₁) (by norm_num)
    omega
  have hlt₂ : ((-k₂) % 4).toNat < 4 := by omega
  have hr₁ := hrot ⟨((-k₁) % 4).toNat, hlt₁⟩ _ (hmem k₁)
  have hr₂ := hrot ⟨((-k₂) % 4).toNat, hlt₂⟩ _ (hmem k₂)
  rw [hr₁, hr₂]
  exact Fin.ext hrem_eq

/-! ### Counterexample to the unstated quotient-by-gcd index typo -/

/-- True rescaling identity at `(n, ω, k) = (12, 5, 3)`: $\eta_{12, 5, 3} = 2 \eta_{4, 5, 1}$. -/
theorem gaussianPeriod_12_5_3_eq_two_mul_4_5_1 :
    gaussianPeriod 12 5 3 = 2 * gaussianPeriod 4 5 1 := by
  simpa using gaussianPeriod_12_5_three_mul 1

/-- For `(n, ω, k) = (12, 5, 3)` (where $\gcd(12, 3) = 3$), the Gaussian period
$\eta_{12, 5, 3} = 2i$ is not a positive natural multiple of $\eta_{4, 5, 3} = -i$. -/
theorem gaussianPeriod_12_5_3_not_pos_nat_mul_4_5_3 :
    ¬ ∃ m : ℕ, 0 < m ∧ gaussianPeriod 12 5 3 = (m : ℂ) * gaussianPeriod 4 5 3 := by
  rintro ⟨m, hm, heq⟩
  rw [gaussianPeriod_12_5_3_eq_two_mul_4_5_1, gaussianPeriod_4_5_eval_1,
    gaussianPeriod_4_5_eval_3] at heq
  have him := congrArg Complex.im heq
  simp only [Complex.mul_im, Complex.re_ofNat, Complex.I_im, mul_one, Complex.im_ofNat,
    Complex.I_re, mul_zero, add_zero, Complex.natCast_re, Complex.neg_im, Complex.natCast_im,
    Complex.neg_re, neg_zero] at him
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  linarith

end Complex

end Papers.arxiv_2012_10015
