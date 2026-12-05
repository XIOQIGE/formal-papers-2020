module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prasadini Mahapatra, Arpit Chandan Swain,
   Divya Singh, "Wavelet Sets and Generalized Scaling Sets on Vilenkin Group", arXiv:2008.06185,
   https://arxiv.org/abs/2008.06185. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Instances.ZMod

import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Group.Integral

/-!
# Compact Vilenkin Groups, Product Haar Measure, and Orthonormal Vilenkin Systems

This module provides the self-contained compact Vilenkin group infrastructure over Mathlib used
to realize the compact open unit subgroup $U \simeq \prod_{k = 0}^\infty \mathbb{Z}/p\mathbb{Z}$
of the locally compact Vilenkin group $G$, its normalized product Haar probability measure, its
clopen cylinder neighborhoods, and the complete orthonormal Vilenkin/Walsh system in $L^2(U)$
for Mahapatra, Swain, and Singh, *Wavelet Sets and Generalized Scaling Sets on Vilenkin Group*
(`arXiv:2008.06185v1`).

## Main declarations

- `Papers.arxiv_2008_06185.Vilenkin.radix`, `Papers.arxiv_2008_06185.Vilenkin.digit`: generalized
  radix sequence $M_0 = 1$, $M_{k + 1} = m_k M_k$ and base-$m$ digits.
- `Papers.arxiv_2008_06185.Vilenkin.Group`, `Papers.arxiv_2008_06185.Vilenkin.haarMeasure`:
  the compact abelian topological group $G_m = \prod_{k = 0}^\infty \mathbb{Z}/m_k\mathbb{Z}$ and
  its normalized left- and negation-invariant product Haar probability measure.
- `Papers.arxiv_2008_06185.Vilenkin.cylinder`, `Papers.arxiv_2008_06185.Vilenkin.zeroCylinder`:
  clopen cylinder neighborhoods $I_n(x)$ and $I_n = I_n(0)$.
- `Papers.arxiv_2008_06185.Vilenkin.rademacher`, `Papers.arxiv_2008_06185.Vilenkin.vilenkinFun`,
  `Papers.arxiv_2008_06185.Vilenkin.vilenkinL2`,
  `Papers.arxiv_2008_06185.Vilenkin.vilenkinHilbertBasis`: generalized Rademacher characters,
  Vilenkin functions, $L^2$ orthonormality, and Hilbert basis completeness.
- `Papers.arxiv_2008_06185.Vilenkin.fourierCoeff`, `Papers.arxiv_2008_06185.Vilenkin.partialSum`:
  Vilenkin--Fourier coefficients, termwise $L^1$-series exchange, and radix-scale cylinder
  averages.
-/

public section

namespace Papers.arxiv_2008_06185.Vilenkin

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace

/-! ### 1. Generalized Radix System -/

/-- The generalized radix sequence `M_0 = 1`, `M_{k + 1} = m k * M_k`. -/
def radix (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => m k * radix m k

/-- Base case `radix m 0 = 1`. -/
@[simp, grind =]
theorem radix_zero (m : ℕ → ℕ) : radix m 0 = 1 := by rfl

/-- Recursive step `radix m (k + 1) = m k * radix m k`. -/
@[simp, grind =]
theorem radix_succ (m : ℕ → ℕ) (k : ℕ) : radix m (k + 1) = m k * radix m k := by rfl

/-- Every generalized radix value is positive when all bases are positive. -/
theorem radix_pos {m : ℕ → ℕ} (hm : ∀ k, 0 < m k) (k : ℕ) : 0 < radix m k := by
  induction k with
  | zero => simp
  | succ k ih => exact Nat.mul_pos (hm k) ih

/-- Every generalized radix value is nonzero when all bases are positive. -/
theorem radix_ne_zero {m : ℕ → ℕ} (hm : ∀ k, 0 < m k) (k : ℕ) : radix m k ≠ 0 :=
  (radix_pos hm k).ne'

/-- Lower bound `2 ^ k ≤ radix m k` whenever `2 ≤ m k` for all `k`. -/
theorem two_pow_le_radix {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ) : 2 ^ k ≤ radix m k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      2 ^ (k + 1) = 2 * 2 ^ k := by ring
      _ ≤ m k * radix m k := Nat.mul_le_mul (hm k) ih
      _ = radix m (k + 1) := rfl

/-- Divisibility `radix m i ∣ radix m j` whenever `i ≤ j`. -/
theorem radix_dvd_of_le (m : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) : radix m i ∣ radix m j := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih =>
    rw [radix_succ]
    exact dvd_mul_of_dvd_right ih _

/-- Monotonicity `radix m i ≤ radix m j` for `i ≤ j` when all bases are positive. -/
theorem radix_le_radix {m : ℕ → ℕ} (hm : ∀ k, 0 < m k) {i j : ℕ} (hij : i ≤ j) :
    radix m i ≤ radix m j :=
  Nat.le_of_dvd (radix_pos hm j) (radix_dvd_of_le m hij)

/-- The `k`-th generalized radix digit `(n / radix m k) % m k` of `n : ℕ`. -/
def digit (m : ℕ → ℕ) (n k : ℕ) : ℕ :=
  (n / radix m k) % m k

/-- Unfolding lemma for `Vilenkin.digit`. -/
theorem digit_def (m : ℕ → ℕ) (n k : ℕ) : digit m n k = (n / radix m k) % m k := by rfl

/-- Every generalized radix digit of `0` is `0`. -/
@[simp, grind =]
theorem digit_zero (m : ℕ → ℕ) (k : ℕ) : digit m 0 k = 0 := by
  simp [digit_def]

/-- Every generalized radix digit at coordinate `k` lies strictly below `m k` when `0 < m k`. -/
theorem digit_lt {m : ℕ → ℕ} {k : ℕ} (hk : 0 < m k) (n : ℕ) : digit m n k < m k :=
  Nat.mod_lt _ hk

/-- Digits vanish at scales `radix m k` strictly exceeding `n`. -/
theorem digit_eq_zero_of_lt {m : ℕ → ℕ} {n k : ℕ} (h : n < radix m k) : digit m n k = 0 := by
  rw [digit_def, Nat.div_eq_of_lt h, Nat.zero_mod]

/-- Exact radix digit splitting at `n + s * radix m k` for `n < radix m k` and `s < m k`. -/
theorem digit_add_mul_radix {m : ℕ → ℕ} (hm : ∀ i, 0 < m i) {n s k : ℕ}
    (hn : n < radix m k) (hs : s < m k) (j : ℕ) :
    digit m (n + s * radix m k) j =
      if j < k then digit m n j else if j = k then s else 0 := by
  split_ifs with hjk hjk_eq
  · have hdvd : radix m (j + 1) ∣ radix m k := radix_dvd_of_le m hjk
    obtain ⟨t, ht⟩ := hdvd
    have hmul : s * radix m k = (s * t * m j) * radix m j := by
      rw [ht, radix_succ]
      ring
    rw [digit_def, hmul, Nat.add_mul_div_right _ _ (radix_pos hm j), Nat.add_mul_mod_self_right]
    rfl
  · subst hjk_eq
    rw [digit_def, Nat.add_mul_div_right _ _ (radix_pos hm j), Nat.div_eq_of_lt hn, zero_add,
      Nat.mod_eq_of_lt hs]
  · have hkj : k + 1 ≤ j := by omega
    have hlt : n + s * radix m k < radix m j := by
      calc
        n + s * radix m k < radix m k + s * radix m k := by omega
        _ = (s + 1) * radix m k := by ring
        _ ≤ m k * radix m k := Nat.mul_le_mul_right _ hs
        _ = radix m (k + 1) := rfl
        _ ≤ radix m j := radix_le_radix hm hkj
    exact digit_eq_zero_of_lt hlt

/-- Lower-coordinate invariance of `digit` for `j < k` under adding `s * radix m k`. -/
theorem digit_add_mul_radix_of_lt {m : ℕ → ℕ} (hm : ∀ i, 0 < m i) {n s k j : ℕ}
    (hn : n < radix m k) (hs : s < m k) (hjk : j < k) :
    digit m (n + s * radix m k) j = digit m n j := by
  rw [digit_add_mul_radix hm hn hs j, ite_eq_left hjk]

/-- Value of the `k`-th digit of `n + s * radix m k` for `n < radix m k` and `s < m k`. -/
theorem digit_add_mul_radix_self {m : ℕ → ℕ} (hm : ∀ i, 0 < m i) {n s k : ℕ}
    (hn : n < radix m k) (hs : s < m k) :
    digit m (n + s * radix m k) k = s := by
  rw [digit_add_mul_radix hm hn hs k, ite_eq_right (lt_irrefl k), ite_eq_left rfl]

/-- Finite generalized radix expansion `∑ k < N, digit m n k * radix m k = n` for
`n < radix m N`. -/
theorem sum_digit_mul_radix_eq {m : ℕ → ℕ} (hm : ∀ k, 0 < m k) :
    ∀ {n N : ℕ}, n < radix m N → ∑ k ∈ Finset.range N, digit m n k * radix m k = n
  | n, 0, hn => by
    rw [radix_zero] at hn
    obtain rfl : n = 0 := by omega
    simp
  | n, N + 1, hn => by
    rw [radix_succ] at hn
    have hpos : 0 < radix m N := radix_pos hm N
    set q := n / radix m N
    set r := n % radix m N
    have hq : q < m N := (Nat.div_lt_iff_lt_mul hpos).2 hn
    have hr : r < radix m N := Nat.mod_lt n hpos
    have hnr : r + q * radix m N = n := by
      dsimp only [q, r]
      rw [add_comm, mul_comm]
      exact Nat.div_add_mod n (radix m N)
    rw [Finset.sum_range_succ]
    have hsum :
        ∑ k ∈ Finset.range N, digit m n k * radix m k =
          ∑ k ∈ Finset.range N, digit m r k * radix m k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← hnr, digit_add_mul_radix_of_lt hm hr hq (Finset.mem_range.1 hk)]
    have htop : digit m n N = q := by
      rw [← hnr, digit_add_mul_radix_self hm hr hq]
    rw [hsum, sum_digit_mul_radix_eq hm hr, htop, hnr]

/-! ### 2. Compact Vilenkin Group, Product Haar Measure, and Cylinders -/

/-- The compact Vilenkin group `G_m = ∏_{k = 0}^∞ ℤ / m_k ℤ` associated with `m : ℕ → ℕ`. -/
abbrev Group (m : ℕ → ℕ) : Type :=
  ∀ k : ℕ, ZMod (m k)

/-- The normalized Haar product probability measure on `Vilenkin.Group m`. -/
noncomputable def haarMeasure (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) : Measure (Group m) :=
  Measure.infinitePi fun k ↦
    let _ : NeZero (m k) := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by omega) (hm k))⟩
    Measure.uniformOfFinset (Finset.univ : Finset (ZMod (m k)))

private lemma uniformOfFinset_zmod_eq (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (k : ℕ) :
    (let _ : NeZero (m k) := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by omega) (hm k))⟩
     Measure.uniformOfFinset (Finset.univ : Finset (ZMod (m k)))) =
      ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))) := by
  let _ : NeZero (m k) := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by omega) (hm k))⟩
  refine Measure.ext_iff_singleton.2 fun a ↦ ?_
  rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ a), smul_apply, smul_eq_mul,
    Measure.count_singleton a, mul_one, Finset.card_univ, ZMod.card]

/-- Definitional formula for `Vilenkin.haarMeasure` as the infinite product of uniform counting
measures `(m k : ℝ≥0∞)⁻¹ • Measure.count` on `ZMod (m k)`. -/
theorem haarMeasure_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    haarMeasure m hm =
      Measure.infinitePi fun k ↦ ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))) := by
  exact congrArg Measure.infinitePi (funext fun k ↦ uniformOfFinset_zmod_eq m hm k)

private lemma isProbabilityMeasure_coord (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (k : ℕ) :
    IsProbabilityMeasure ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))) := by
  let _ : NeZero (m k) := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by omega) (hm k))⟩
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_natCard,
    Nat.card_eq_fintype_card, ZMod.card, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (NeZero.ne (m k))) (ENNReal.natCast_ne_top _)

private lemma coord_singleton (m : ℕ → ℕ) (k : ℕ) (a : ZMod (m k)) :
    ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))) {a} = (m k : ℝ≥0∞)⁻¹ := by
  rw [smul_apply, smul_eq_mul, Measure.count_singleton a, mul_one]

/-- `Vilenkin.haarMeasure m hm` is a probability measure on `Vilenkin.Group m`. -/
instance isProbabilityMeasure_haarMeasure (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    IsProbabilityMeasure (haarMeasure m hm) := by
  let _ : ∀ k, IsProbabilityMeasure ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))) :=
    isProbabilityMeasure_coord m hm
  rw [haarMeasure_def]
  infer_instance

/-- `Vilenkin.haarMeasure m hm` is invariant under left addition on `Vilenkin.Group m`. -/
instance isAddLeftInvariant_haarMeasure (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    Measure.IsAddLeftInvariant (haarMeasure m hm) := by
  let _ : ∀ k, IsProbabilityMeasure ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))) :=
    isProbabilityMeasure_coord m hm
  refine ⟨fun g ↦ ?_⟩
  rw [haarMeasure_def]
  refine Measure.eq_infinitePi
    (fun k ↦ ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k)))) fun s t ht ↦ ?_
  rw [Measure.map_apply (measurable_const_add g)
    (MeasurableSet.pi s.countable_toSet fun k _ ↦ ht k)]
  have hpre : (g + ·) ⁻¹' (s : Set ℕ).pi t = (s : Set ℕ).pi fun k ↦ (g k + ·) ⁻¹' t k := by
    ext x
    simp
  rw [hpre, Measure.infinitePi_pi _ fun k _ ↦ (ht k).preimage (measurable_const_add (g k))]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, measure_preimage_add]

/-- `Vilenkin.haarMeasure m hm` is invariant under negation on `Vilenkin.Group m`. -/
instance isNegInvariant_haarMeasure (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    (haarMeasure m hm).IsNegInvariant := by
  let _ : ∀ k, IsProbabilityMeasure ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))) :=
    isProbabilityMeasure_coord m hm
  refine ⟨?_⟩
  rw [Measure.neg_def, haarMeasure_def]
  refine Measure.eq_infinitePi
    (fun k ↦ ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k)))) fun s t ht ↦ ?_
  rw [Measure.map_apply measurable_neg (MeasurableSet.pi s.countable_toSet fun k _ ↦ ht k)]
  have hpre : Neg.neg ⁻¹' (s : Set ℕ).pi t = (s : Set ℕ).pi fun k ↦ Neg.neg ⁻¹' t k := by
    ext x
    simp
  rw [hpre, Measure.infinitePi_pi _ fun k _ ↦ (ht k).preimage measurable_neg]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  congr 1
  exact Measure.measure_preimage_neg _ (t k)

/-- The `n`-th cylinder neighborhood `I_n(x) = {y ∈ G_m : ∀ k < n, y k = x k}` around `x`. -/
def cylinder (m : ℕ → ℕ) (n : ℕ) (x : Group m) : Set (Group m) :=
  {y | ∀ k < n, y k = x k}

/-- Membership characterization for `Vilenkin.cylinder`. -/
theorem mem_cylinder_iff {m : ℕ → ℕ} {n : ℕ} {x y : Group m} :
    y ∈ cylinder m n x ↔ ∀ k < n, y k = x k := by
  rfl

/-- Every point lies in its own cylinder `cylinder m n x`. -/
theorem mem_cylinder_self (m : ℕ → ℕ) (n : ℕ) (x : Group m) : x ∈ cylinder m n x := by
  exact fun _ _ ↦ rfl

/-- The `0`-th cylinder is the whole group `G_m`. -/
@[simp]
theorem cylinder_zero (m : ℕ → ℕ) (x : Group m) : cylinder m 0 x = Set.univ := by
  ext y
  simp [mem_cylinder_iff]

private lemma cylinder_succ (m : ℕ → ℕ) (n : ℕ) (x : Group m) :
    cylinder m (n + 1) x = cylinder m n x ∩ {y | y n = x n} := by
  ext y
  simp only [mem_cylinder_iff, mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h n (Nat.lt_succ_self n)⟩
  · rintro ⟨h₁, h₂⟩ k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
    · exact h₁ k hk'
    · exact h₂

private lemma cylinder_eq_pi (m : ℕ → ℕ) (n : ℕ) (x : Group m) :
    cylinder m n x =
      ((Finset.range n : Finset ℕ) : Set ℕ).pi fun k ↦ ({x k} : Set (ZMod (m k))) := by
  ext y
  simp [mem_cylinder_iff]

/-- Every cylinder `cylinder m n x` is measurable in `Vilenkin.Group m`. -/
@[measurability]
theorem measurableSet_cylinder (m : ℕ → ℕ) (n : ℕ) (x : Group m) :
    MeasurableSet (cylinder m n x) := by
  rw [cylinder_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun k _ ↦ measurableSet_singleton (x k)

/-- Every cylinder `cylinder m n x` is open in `Vilenkin.Group m`. -/
theorem isOpen_cylinder (m : ℕ → ℕ) (n : ℕ) (x : Group m) : IsOpen (cylinder m n x) := by
  rw [cylinder_eq_pi]
  exact isOpen_set_pi (Finset.finite_toSet _) fun k _ ↦ isOpen_discrete {x k}

/-- Every cylinder `cylinder m n x` is closed in `Vilenkin.Group m`. -/
theorem isClosed_cylinder (m : ℕ → ℕ) (n : ℕ) (x : Group m) : IsClosed (cylinder m n x) := by
  rw [cylinder_eq_pi]
  exact isClosed_set_pi fun k _ ↦ isClosed_discrete {x k}

/-- Two cylinders of the same level `n` are either equal or disjoint. -/
theorem cylinder_eq_cylinder_or_disjoint (m : ℕ → ℕ) (n : ℕ) (x y : Group m) :
    cylinder m n x = cylinder m n y ∨ Disjoint (cylinder m n x) (cylinder m n y) := by
  by_cases h : ∀ k < n, x k = y k
  · left
    ext z
    simp only [mem_cylinder_iff]
    exact ⟨fun hz k hk ↦ (hz k hk).trans (h k hk), fun hz k hk ↦ (hz k hk).trans (h k hk).symm⟩
  · right
    push Not at h
    obtain ⟨k, hk, hne⟩ := h
    exact Set.disjoint_left.2 fun z hzx hzy ↦ hne ((hzx k hk).symm.trans (hzy k hk))

/-- The `n`-th zero-centered cylinder neighborhood `I_n = I_n(0) = {y ∈ G_m : ∀ k < n, y k = 0}`. -/
def zeroCylinder (m : ℕ → ℕ) (n : ℕ) : Set (Group m) :=
  cylinder m n 0

/-- Membership characterization for `Vilenkin.zeroCylinder`. -/
theorem mem_zeroCylinder_iff {m : ℕ → ℕ} {n : ℕ} {y : Group m} :
    y ∈ zeroCylinder m n ↔ ∀ k < n, y k = 0 := by
  simp [zeroCylinder, mem_cylinder_iff]

private lemma mem_cylinder_iff_sub_mem_zeroCylinder {m : ℕ → ℕ} {n : ℕ} {x y : Group m} :
    y ∈ cylinder m n x ↔ y - x ∈ zeroCylinder m n := by
  simp [mem_cylinder_iff, mem_zeroCylinder_iff, sub_eq_zero]

private lemma neg_mem_zeroCylinder {m : ℕ → ℕ} {n : ℕ} {x : Group m}
    (hx : x ∈ zeroCylinder m n) : -x ∈ zeroCylinder m n :=
  mem_zeroCylinder_iff.2 fun k hk ↦ by simp [mem_zeroCylinder_iff.1 hx k hk]

/-- Every zero-centered cylinder `zeroCylinder m n` is open. -/
theorem isOpen_zeroCylinder (m : ℕ → ℕ) (n : ℕ) : IsOpen (zeroCylinder m n) :=
  isOpen_cylinder m n 0

private lemma prod_range_inv_radix (m : ℕ → ℕ) (n : ℕ) :
    ∏ k ∈ Finset.range n, (m k : ℝ≥0∞)⁻¹ = (radix m n : ℝ≥0∞)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, radix_succ, Nat.cast_mul, mul_comm, ENNReal.mul_inv]
    · right; exact ENNReal.natCast_ne_top _
    · left; exact ENNReal.natCast_ne_top _

private lemma prod_univ_coord_singleton (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (N : ℕ)
    (y : ∀ k : Finset.range N, ZMod (m k)) :
    Measure.pi
        (fun k : Finset.range N ↦ ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k)))) {y} =
      (radix m N : ℝ≥0∞)⁻¹ := by
  let _ : ∀ k, IsProbabilityMeasure ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))) :=
    isProbabilityMeasure_coord m hm
  have hpi :
      Measure.pi
          (fun k : Finset.range N ↦ ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k)))) {y} =
        ∏ k : Finset.range N,
          ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))) {y k} := by
    rw [← Set.univ_pi_singleton, Measure.pi_pi]
  rw [hpi]
  simp_rw [coord_singleton]
  have hprod :
      (∏ k : Finset.range N, (m k : ℝ≥0∞)⁻¹) = ∏ k ∈ Finset.range N, (m k : ℝ≥0∞)⁻¹ :=
    Finset.prod_coe_sort (Finset.range N) (fun k ↦ (m k : ℝ≥0∞)⁻¹)
  rw [hprod, prod_range_inv_radix]

private lemma integral_of_dependsOn_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {N : ℕ} {f : Group m → E}
    (hf : DependsOn f (Finset.range N)) :
    ∫ x, f x ∂haarMeasure m hm =
      (let _ : ∀ k, NeZero (m k) := fun k ↦ ⟨Nat.ne_of_gt (lt_of_lt_of_le (by omega) (hm k))⟩
       (radix m N : ℝ)⁻¹ •
         ∑ y : ∀ k : Finset.range N, ZMod (m k),
           f (Function.updateFinset 0 (Finset.range N) y)) := by
  let _ : ∀ k, NeZero (m k) := fun k ↦ ⟨Nat.ne_of_gt (lt_of_lt_of_le (by omega) (hm k))⟩
  let _ : ∀ k, IsProbabilityMeasure ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))) :=
    isProbabilityMeasure_coord m hm
  let s := Finset.range N
  let g : (∀ k : s, ZMod (m k)) → E := fun y ↦ f (Function.updateFinset 0 s y)
  have hfg : ∀ x, g (s.restrict x) = f x := fun x ↦ by
    refine (hf fun k hk ↦ ?_).symm
    have hks : k ∈ s := Finset.mem_coe.1 hk
    simp [Function.updateFinset, hks]
  have hg_sm : StronglyMeasurable g := StronglyMeasurable.of_discrete
  have hint_pi :
      Integrable g
        (Measure.pi fun k : s ↦ ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k)))) :=
    Integrable.of_finite
  rw [← integral_congr_ae (ae_of_all _ hfg), haarMeasure_def,
    integral_restrict_infinitePi
      (fun k ↦ ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))))
      hg_sm.aestronglyMeasurable]
  have huniv :
      (Set.univ : Set (∀ k : s, ZMod (m k))) =
        ⋃ y ∈ (Finset.univ : Finset (∀ k : s, ZMod (m k))), ({y} : Set _) := by
    ext z; simp
  have hsum :
      ∫ y, g y ∂Measure.pi
          (fun k : s ↦ ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k)))) =
        ∑ y : ∀ k : s, ZMod (m k),
          (Measure.pi
            (fun k : s ↦ ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))))).real {y} •
            g y := by
    rw [← setIntegral_univ, huniv,
      integral_biUnion_finset Finset.univ (fun y _ ↦ measurableSet_singleton y)
        (fun _ _ _ _ h ↦ Set.disjoint_singleton.2 h) (fun y _ ↦ hint_pi.integrableOn)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    exact integral_singleton' hg_sm y
  rw [hsum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [measureReal_def, prod_univ_coord_singleton m hm N y, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

private lemma sum_range_zmod {E : Type*} [AddCommMonoid E] (n : ℕ) [NeZero n]
    (g : ZMod n → E) :
    ∑ a ∈ Finset.range n, g (a : ZMod n) = ∑ a : ZMod n, g a := by
  refine Finset.sum_bij (fun a _ ↦ (a : ZMod n)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro a₁ ha₁ a₂ ha₂ h_eq
    have hval := congrArg ZMod.val h_eq
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.1 ha₁),
      ZMod.val_natCast_of_lt (Finset.mem_range.1 ha₂)] at hval
  · intro b _
    exact ⟨b.val, Finset.mem_range.2 (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩

private lemma integral_eq_sum_succ_of_dependsOn_range {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {N : ℕ}
    {f : Group m → E} (hf : DependsOn f (Finset.range (N + 1))) :
    ∫ x, f x ∂haarMeasure m hm =
      (m N : ℝ)⁻¹ • ∑ a ∈ Finset.range (m N),
        ∫ x, f (Function.update x N (a : ZMod (m N))) ∂haarMeasure m hm := by
  by_cases hE : CompleteSpace E
  · let _ : ∀ k, NeZero (m k) := fun k ↦ ⟨Nat.ne_of_gt (lt_of_lt_of_le (by omega) (hm k))⟩
    have hf_upd : ∀ a : ZMod (m N),
        DependsOn (fun x : Group m ↦ f (Function.update x N a)) (Finset.range N) := by
      intro a
      have heq : ((Finset.range (N + 1)).erase N : Set ℕ) = (Finset.range N : Set ℕ) := by
        ext k
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_range]
        omega
      simpa [heq] using hf.update N a
    rw [integral_of_dependsOn_range hm hf]
    dsimp only
    have hinner :
        (∑ a ∈ Finset.range (m N),
          ∫ x, f (Function.update x N (a : ZMod (m N))) ∂haarMeasure m hm) =
          ∑ a ∈ Finset.range (m N), (radix m N : ℝ)⁻¹ •
            ∑ z : ∀ k : Finset.range N, ZMod (m k),
              f (Function.update
                (Function.updateFinset 0 (Finset.range N) z) N (a : ZMod (m N))) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact integral_of_dependsOn_range hm (hf_upd (a : ZMod (m N)))
    rw [hinner, ← Finset.smul_sum, smul_smul, sum_range_zmod (m N)
      fun a ↦ ∑ z : ∀ k : Finset.range N, ZMod (m k),
        f (Function.update (Function.updateFinset 0 (Finset.range N) z) N a)]
    rw [← Fintype.sum_prod_type']
    let e : (ZMod (m N) × (∀ k : Finset.range N, ZMod (m k))) ≃
        (∀ k : Finset.range (N + 1), ZMod (m k)) :=
      { toFun := fun p k ↦
          if hk : k.1 < N then p.2 ⟨k.1, Finset.mem_range.2 hk⟩
          else cast (congrArg (fun t ↦ ZMod (m t))
            (show N = k.1 by have := Finset.mem_range.1 k.2; omega)) p.1
        invFun := fun y ↦
          (y ⟨N, Finset.mem_range.2 (Nat.lt_succ_self N)⟩,
            fun k ↦ y ⟨k.1, Finset.mem_range.2 (lt_trans (Finset.mem_range.1 k.2)
              (Nat.lt_succ_self N))⟩)
        left_inv := by
          rintro ⟨a, z⟩
          ext
          · simp
          · rename_i k
            simp [Finset.mem_range.1 k.2]
        right_inv := fun y ↦ by
          ext k
          by_cases hk : k.1 < N
          · simp [hk]
          · have hkN : k.1 = N := by have := Finset.mem_range.1 k.2; omega
            simp only [hk, ↓reduceDIte]
            cases k with
            | mk kv hkv =>
              dsimp only at hkN
              subst hkN
              rfl }
    have hsum_eq :
        (∑ p : ZMod (m N) × (∀ k : Finset.range N, ZMod (m k)),
          f (Function.update (Function.updateFinset 0 (Finset.range N) p.2) N p.1)) =
          ∑ y : ∀ k : Finset.range (N + 1), ZMod (m k),
            f (Function.updateFinset 0 (Finset.range (N + 1)) y) := by
      refine Fintype.sum_equiv e _ _ fun p ↦ ?_
      congr 1
      ext k
      by_cases hkn : k < N
      · have hk_ne : k ≠ N := hkn.ne
        simp [Function.update_of_ne hk_ne, Function.updateFinset, hkn, e,
          Nat.lt_succ_of_lt hkn]
      · by_cases hkN : k = N
        · subst hkN
          simp [Function.update_self, Function.updateFinset, e]
        · have hkn1 : ¬ k < N + 1 := by omega
          simp [Function.update_of_ne hkN, Function.updateFinset, hkn, hkn1]
    rw [hsum_eq, radix_succ, Nat.cast_mul, mul_inv]
  · simp [integral_of_not_completeSpace hE]

/-! ### 3. Generalized Rademacher Functions and Vilenkin Characters -/

/-- The `k`-th generalized Rademacher function `r_k(x) = exp (2 * π * I * (x k).val / m k)`. -/
noncomputable def rademacher (m : ℕ → ℕ) (k : ℕ) (x : Group m) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((x k).val : ℂ) / (m k : ℂ))

/-- Definitional unfolding of `Vilenkin.rademacher`. -/
theorem rademacher_def (m : ℕ → ℕ) (k : ℕ) (x : Group m) :
    rademacher m k x =
      Complex.exp (2 * Real.pi * Complex.I * ((x k).val : ℂ) / (m k : ℂ)) := by
  rfl

/-- Every generalized Rademacher function evaluates to `1` at `0 : Group m`. -/
@[simp, grind =]
theorem rademacher_zero_arg (m : ℕ → ℕ) (k : ℕ) : rademacher m k 0 = 1 := by simp [rademacher_def]

/-- Every value of `Vilenkin.rademacher` has complex norm `1`. -/
theorem norm_rademacher (m : ℕ → ℕ) (k : ℕ) (x : Group m) : ‖rademacher m k x‖ = 1 := by
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((x k).val : ℂ) / (m k : ℂ) =
        ((2 * Real.pi * ((x k).val : ℝ) / (m k : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [rademacher_def, harg]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Identification of `Vilenkin.rademacher m k` with `ZMod.stdAddChar` when `NeZero (m k)`. -/
theorem rademacher_eq_stdAddChar (m : ℕ → ℕ) (k : ℕ) [NeZero (m k)] (x : Group m) :
    rademacher m k x = ZMod.stdAddChar (x k) := by
  rw [rademacher_def]
  conv_rhs => rw [← ZMod.natCast_zmod_val (x k)]
  have hcast : ((x k).val : ZMod (m k)) = (((x k).val : ℤ) : ZMod (m k)) := by
    rw [Int.cast_natCast]
  rw [hcast, ZMod.stdAddChar_coe]
  push_cast; rfl

private lemma rademacher_add {m : ℕ → ℕ} {k : ℕ} (hk : 0 < m k) (x y : Group m) :
    rademacher m k (x + y) = rademacher m k x * rademacher m k y := by
  have hne : NeZero (m k) := ⟨hk.ne'⟩
  rw [rademacher_eq_stdAddChar, rademacher_eq_stdAddChar, rademacher_eq_stdAddChar,
    Pi.add_apply, AddChar.map_add_eq_mul]

private lemma star_rademacher_eq_inv (m : ℕ → ℕ) (k : ℕ) (x : Group m) :
    star (rademacher m k x) = (rademacher m k x)⁻¹ := by
  rw [Complex.star_def, ← Complex.inv_eq_conj (norm_rademacher m k x)]

private lemma rademacher_neg {m : ℕ → ℕ} {k : ℕ} (hk : 0 < m k) (x : Group m) :
    rademacher m k (-x) = (rademacher m k x)⁻¹ := by
  have hne : NeZero (m k) := ⟨hk.ne'⟩
  rw [rademacher_eq_stdAddChar, rademacher_eq_stdAddChar, Pi.neg_apply, AddChar.map_neg_eq_inv]

private lemma star_rademacher {m : ℕ → ℕ} {k : ℕ} (hk : 0 < m k) (x : Group m) :
    star (rademacher m k x) = rademacher m k (-x) := by
  rw [star_rademacher_eq_inv, rademacher_neg hk]

private lemma measurable_rademacher (m : ℕ → ℕ) (k : ℕ) : Measurable (rademacher m k) :=
  (Measurable.of_discrete :
    Measurable fun a : ZMod (m k) ↦
      Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (m k : ℂ))).comp (measurable_pi_apply k)

/-- The `n`-th Vilenkin function `\psi_n(x) = \prod_{k \le \lfloor \log_2 n \rfloor} r_k(x)^{n_k}`
on `Vilenkin.Group m`. -/
noncomputable def vilenkinFun (m : ℕ → ℕ) (n : ℕ) (x : Group m) : ℂ :=
  ∏ k ∈ Finset.range (Nat.log 2 n + 1), rademacher m k x ^ digit m n k

/-- Definitional unfolding of `Vilenkin.vilenkinFun`. -/
theorem vilenkinFun_def (m : ℕ → ℕ) (n : ℕ) (x : Group m) :
    vilenkinFun m n x =
      ∏ k ∈ Finset.range (Nat.log 2 n + 1), rademacher m k x ^ digit m n k := by
  rfl

private lemma vilenkinFun_eq_prod_of_lt {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n N : ℕ}
    (hn : n < radix m N) (x : Group m) :
    vilenkinFun m n x = ∏ k ∈ Finset.range N, rademacher m k x ^ digit m n k := by
  have hmpos : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by omega) (hm k)
  set M := max (Nat.log 2 n + 1) N
  have h1 :
      ∏ k ∈ Finset.range (Nat.log 2 n + 1), rademacher m k x ^ digit m n k =
        ∏ k ∈ Finset.range M, rademacher m k x ^ digit m n k := by
    refine Finset.prod_subset (Finset.range_mono (le_max_left _ _)) fun k _ hknot ↦ ?_
    have hkge : Nat.log 2 n + 1 ≤ k := by simpa [Finset.mem_range] using hknot
    have hlt2 : n < 2 ^ k :=
      lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n)
        (Nat.pow_le_pow_right (by norm_num) hkge)
    rw [digit_eq_zero_of_lt (lt_of_lt_of_le hlt2 (two_pow_le_radix hm k)), pow_zero]
  have h2 :
      ∏ k ∈ Finset.range N, rademacher m k x ^ digit m n k =
        ∏ k ∈ Finset.range M, rademacher m k x ^ digit m n k := by
    refine Finset.prod_subset (Finset.range_mono (le_max_right _ _)) fun k _ hknot ↦ ?_
    have hkge : N ≤ k := by simpa [Finset.mem_range] using hknot
    rw [digit_eq_zero_of_lt (lt_of_lt_of_le hn (radix_le_radix hmpos hkge)), pow_zero]
  rw [vilenkinFun_def, h1, h2]

/-- The `0`-th Vilenkin function is identically `1`. -/
@[simp, grind =]
theorem vilenkinFun_zero (m : ℕ → ℕ) (x : Group m) : vilenkinFun m 0 x = 1 := by
  simp [vilenkinFun_def]

/-- Every Vilenkin function evaluates to `1` at `0 : Group m`. -/
@[simp, grind =]
theorem vilenkinFun_zero_arg (m : ℕ → ℕ) (n : ℕ) : vilenkinFun m n 0 = 1 := by
  simp [vilenkinFun_def]

private lemma vilenkinFun_add_mul_radix {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n s k : ℕ}
    (hn : n < radix m k) (hs : s < m k) (x : Group m) :
    vilenkinFun m (n + s * radix m k) x = rademacher m k x ^ s * vilenkinFun m n x := by
  have hmpos : ∀ j, 0 < m j := fun j ↦ lt_of_lt_of_le (by omega) (hm j)
  have hlt : n + s * radix m k < radix m (k + 1) := by
    rw [radix_succ]
    calc
      n + s * radix m k < radix m k + s * radix m k := by omega
      _ = (s + 1) * radix m k := by ring
      _ ≤ m k * radix m k := Nat.mul_le_mul_right _ hs
  rw [vilenkinFun_eq_prod_of_lt hm hlt, Finset.prod_range_succ,
    digit_add_mul_radix_self hmpos hn hs]
  have hlow :
      (∏ j ∈ Finset.range k, rademacher m j x ^ digit m (n + s * radix m k) j) =
        vilenkinFun m n x := by
    rw [vilenkinFun_eq_prod_of_lt hm hn]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [digit_add_mul_radix_of_lt hmpos hn hs (Finset.mem_range.1 hj)]
  rw [hlow, mul_comm]

private lemma vilenkinFun_mul_radix {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {s k : ℕ} (hs : s < m k)
    (x : Group m) : vilenkinFun m (s * radix m k) x = rademacher m k x ^ s := by
  have hmpos : ∀ j, 0 < m j := fun j ↦ lt_of_lt_of_le (by omega) (hm j)
  simpa [vilenkinFun_zero] using vilenkinFun_add_mul_radix hm (radix_pos hmpos k) hs x

/-- Identification of `\psi_{M_k}` with the `k`-th generalized Rademacher function `r_k`. -/
theorem vilenkinFun_radix {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ) (x : Group m) :
    vilenkinFun m (radix m k) x = rademacher m k x := by
  have h1 : 1 < m k := lt_of_lt_of_le (by omega) (hm k)
  simpa using vilenkinFun_mul_radix hm h1 x

/-- Every value of `Vilenkin.vilenkinFun` has complex norm `1`. -/
theorem norm_vilenkinFun (m : ℕ → ℕ) (n : ℕ) (x : Group m) : ‖vilenkinFun m n x‖ = 1 := by
  rw [vilenkinFun_def, norm_prod]
  exact Finset.prod_eq_one fun k _ ↦ by rw [norm_pow, norm_rademacher, one_pow]

private lemma star_vilenkinFun_eq_inv (m : ℕ → ℕ) (n : ℕ) (x : Group m) :
    star (vilenkinFun m n x) = (vilenkinFun m n x)⁻¹ := by
  rw [Complex.star_def, ← Complex.inv_eq_conj (norm_vilenkinFun m n x)]

private lemma vilenkinFun_add {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) (x y : Group m) :
    vilenkinFun m n (x + y) = vilenkinFun m n x * vilenkinFun m n y := by
  simp only [vilenkinFun_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [rademacher_add (lt_of_lt_of_le (by omega) (hm k)), mul_pow]

private lemma vilenkinFun_neg {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) (x : Group m) :
    vilenkinFun m n (-x) = (vilenkinFun m n x)⁻¹ := by
  rw [vilenkinFun_def, vilenkinFun_def, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [rademacher_neg (lt_of_lt_of_le (by omega) (hm k)), inv_pow]

private lemma star_vilenkinFun {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) (x : Group m) :
    star (vilenkinFun m n x) = vilenkinFun m n (-x) := by
  rw [star_vilenkinFun_eq_inv, vilenkinFun_neg hm]

private lemma vilenkinFun_sub {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) (x y : Group m) :
    vilenkinFun m n (x - y) = vilenkinFun m n x * star (vilenkinFun m n y) := by
  rw [sub_eq_add_neg, vilenkinFun_add hm, star_vilenkinFun hm]

/-- Every Vilenkin function `vilenkinFun m n` is measurable on `Vilenkin.Group m`. -/
@[fun_prop]
theorem measurable_vilenkinFun (m : ℕ → ℕ) (n : ℕ) : Measurable (vilenkinFun m n) := by
  change Measurable fun x ↦ ∏ k ∈ Finset.range (Nat.log 2 n + 1), rademacher m k x ^ digit m n k
  exact Finset.measurable_prod _ fun k _ ↦ (measurable_rademacher m k).pow_const (digit m n k)

private lemma memLp_vilenkinFun {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) (p : ℝ≥0∞) :
    MemLp (vilenkinFun m n) p (haarMeasure m hm) :=
  MemLp.of_bound (measurable_vilenkinFun m n).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ (norm_vilenkinFun m n x).le)

private lemma dependsOn_vilenkinFun {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n N : ℕ}
    (hn : n < radix m N) : DependsOn (vilenkinFun m n) (Finset.range N) := fun x y hxy ↦ by
  rw [vilenkinFun_eq_prod_of_lt hm hn, vilenkinFun_eq_prod_of_lt hm hn]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [rademacher_def, rademacher_def, hxy k (Finset.mem_coe.2 hk)]

/-- For `n < radix m N`, `vilenkinFun m n` equals `1` everywhere on `zeroCylinder m N`. -/
theorem vilenkinFun_eq_one_of_mem_zeroCylinder {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n N : ℕ}
    (hn : n < radix m N) {x : Group m} (hx : x ∈ zeroCylinder m N) :
    vilenkinFun m n x = 1 := by
  simpa using dependsOn_vilenkinFun hm hn (y := (0 : Group m)) fun k hk ↦
    mem_zeroCylinder_iff.1 hx k (Finset.mem_range.1 (Finset.mem_coe.1 hk))

/-! ### 4. $L^2(G_m)$ Orthonormality and Hilbert Basis Completeness -/

private lemma sum_range_mul_radix {α : Type*} [AddCommMonoid α] (f : ℕ → α) (s M : ℕ) :
    ∑ n ∈ Finset.range (s * M), f n =
      ∑ k ∈ Finset.range s, ∑ r ∈ Finset.range M, f (r + k * M) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [add_comm]

private lemma sum_zmod_stdAddChar_mul (N : ℕ) [NeZero N] (c : ZMod N) :
    ∑ t : ZMod N, ZMod.stdAddChar (t * c) = if c = 0 then (N : ℂ) else 0 := by
  split_ifs with hc
  · simp [hc]
  · have hsum :
        ∑ t : ZMod N, ZMod.stdAddChar (t * c) =
          ∑ t : ZMod N, (ZMod.stdAddChar (N := N)).mulShift c t := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [AddChar.mulShift_apply, mul_comm]
    rw [hsum]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hc)

private lemma sum_range_stdAddChar_mul (N : ℕ) [NeZero N] (c : ZMod N) :
    ∑ s ∈ Finset.range N, ZMod.stdAddChar ((s : ZMod N) * c) = if c = 0 then (N : ℂ) else 0 := by
  have hbij :
      ∑ s ∈ Finset.range N, ZMod.stdAddChar ((s : ZMod N) * c) =
        ∑ t : ZMod N, ZMod.stdAddChar (t * c) := by
    refine Finset.sum_bij (fun s _ ↦ (s : ZMod N)) (fun _ _ ↦ Finset.mem_univ _)
      ?_ ?_ (fun _ _ ↦ rfl)
    · intro s₁ hs₁ s₂ hs₂ h_eq
      have hval := congrArg ZMod.val h_eq
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.1 hs₁),
        ZMod.val_natCast_of_lt (Finset.mem_range.1 hs₂)] at hval
    · intro t _
      exact ⟨t.val, Finset.mem_range.2 (ZMod.val_lt t), ZMod.natCast_zmod_val t⟩
  rw [hbij, sum_zmod_stdAddChar_mul]

private lemma sum_range_stdAddChar_pow_mul_conj (N : ℕ) [NeZero N] {q₁ q₂ : ℕ}
    (hq₁ : q₁ < N) (hq₂ : q₂ < N) :
    ∑ a ∈ Finset.range N,
        ZMod.stdAddChar (a : ZMod N) ^ q₁ * star (ZMod.stdAddChar (a : ZMod N) ^ q₂) =
      if q₁ = q₂ then (N : ℂ) else 0 := by
  have hpt :
      ∀ a ∈ Finset.range N,
        ZMod.stdAddChar (a : ZMod N) ^ q₁ * star (ZMod.stdAddChar (a : ZMod N) ^ q₂) =
          ZMod.stdAddChar ((a : ZMod N) * ((q₁ : ZMod N) - (q₂ : ZMod N))) := by
    intro a _
    have hnorm : ‖ZMod.stdAddChar (a : ZMod N)‖ = 1 := by
      rw [ZMod.stdAddChar_apply]
      exact (ZMod.toCircle (a : ZMod N)).norm_coe
    have hconj :
        star (ZMod.stdAddChar (a : ZMod N) ^ q₂) =
          ZMod.stdAddChar (-(a : ZMod N) * (q₂ : ZMod N)) := by
      rw [star_pow, Complex.star_def, ← Complex.inv_eq_conj hnorm, ← AddChar.map_neg_eq_inv,
        ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
      congr 1; ring
    rw [hconj, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1; ring
  rw [Finset.sum_congr rfl hpt, sum_range_stdAddChar_mul]
  have hiff : ((q₁ : ZMod N) - (q₂ : ZMod N) = 0) ↔ q₁ = q₂ := by
    rw [sub_eq_zero]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt hq₁, ZMod.val_natCast_of_lt hq₂] at hv
  simp [hiff]

private lemma sum_range_rademacher_pow_mul_conj {m : ℕ → ℕ} {k : ℕ} (hk : 0 < m k)
    (x y : Group m) :
    ∑ s ∈ Finset.range (m k), rademacher m k x ^ s * star (rademacher m k y ^ s) =
      if x k = y k then (m k : ℂ) else 0 := by
  have hne : NeZero (m k) := ⟨hk.ne'⟩
  have hpt :
      ∀ s ∈ Finset.range (m k),
        rademacher m k x ^ s * star (rademacher m k y ^ s) =
          ZMod.stdAddChar ((s : ZMod (m k)) * (x k - y k)) := fun s _ ↦ by
    rw [star_pow, star_rademacher hk, rademacher_eq_stdAddChar, rademacher_eq_stdAddChar,
      ← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul,
      Pi.neg_apply, nsmul_eq_mul, nsmul_eq_mul]
    congr 1; ring
  rw [Finset.sum_congr rfl hpt, sum_range_stdAddChar_mul]
  simp only [sub_eq_zero]

private lemma integral_vilenkinFun_mul_conj_of_lt {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) :
    ∀ {N n₁ n₂ : ℕ}, n₁ < radix m N → n₂ < radix m N →
      ∫ x, vilenkinFun m n₁ x * star (vilenkinFun m n₂ x) ∂haarMeasure m hm =
        if n₁ = n₂ then 1 else 0
  | 0, n₁, n₂, hn₁, hn₂ => by
    rw [radix_zero] at hn₁ hn₂
    obtain rfl : n₁ = 0 := by omega
    obtain rfl : n₂ = 0 := by omega
    simp
  | N + 1, n₁, n₂, hn₁, hn₂ => by
    have hmpos : ∀ j, 0 < m j := fun j ↦ lt_of_lt_of_le (by omega) (hm j)
    have hMpos : 0 < radix m N := radix_pos hmpos N
    rw [radix_succ] at hn₁ hn₂
    set q₁ := n₁ / radix m N
    set r₁ := n₁ % radix m N
    set q₂ := n₂ / radix m N
    set r₂ := n₂ % radix m N
    have hq₁ : q₁ < m N := (Nat.div_lt_iff_lt_mul hMpos).2 hn₁
    have hq₂ : q₂ < m N := (Nat.div_lt_iff_lt_mul hMpos).2 hn₂
    have hr₁ : r₁ < radix m N := Nat.mod_lt n₁ hMpos
    have hr₂ : r₂ < radix m N := Nat.mod_lt n₂ hMpos
    have hn₁_eq : r₁ + q₁ * radix m N = n₁ := by
      dsimp only [q₁, r₁]; rw [add_comm, mul_comm]; exact Nat.div_add_mod n₁ _
    have hn₂_eq : r₂ + q₂ * radix m N = n₂ := by
      dsimp only [q₂, r₂]; rw [add_comm, mul_comm]; exact Nat.div_add_mod n₂ _
    have hdep :
        DependsOn (fun x : Group m ↦ vilenkinFun m n₁ x * star (vilenkinFun m n₂ x))
          (Finset.range (N + 1)) := fun x y hxy ↦ by
      have h1 := dependsOn_vilenkinFun hm (by rw [radix_succ]; exact hn₁) hxy
      have h2 := dependsOn_vilenkinFun hm (by rw [radix_succ]; exact hn₂) hxy
      dsimp only; rw [h1, h2]
    rw [integral_eq_sum_succ_of_dependsOn_range hm hdep]
    have hNne : NeZero (m N) := ⟨(hmpos N).ne'⟩
    have hterm :
        ∀ a ∈ Finset.range (m N),
          (∫ x, vilenkinFun m n₁ (Function.update x N (a : ZMod (m N))) *
              star (vilenkinFun m n₂ (Function.update x N (a : ZMod (m N))))
            ∂haarMeasure m hm) =
            (ZMod.stdAddChar (a : ZMod (m N)) ^ q₁ *
              star (ZMod.stdAddChar (a : ZMod (m N)) ^ q₂)) *
              (∫ x, vilenkinFun m r₁ x * star (vilenkinFun m r₂ x) ∂haarMeasure m hm) := by
      intro a _
      have hupd_low :
          ∀ r < radix m N, ∀ x : Group m,
            vilenkinFun m r (Function.update x N (a : ZMod (m N))) = vilenkinFun m r x :=
        fun r hr x ↦ dependsOn_vilenkinFun hm hr fun k hk ↦
          Function.update_of_ne (Finset.mem_range.1 (Finset.mem_coe.1 hk)).ne _ x
      have hupd :
          ∀ x : Group m,
            vilenkinFun m n₁ (Function.update x N (a : ZMod (m N))) *
                star (vilenkinFun m n₂ (Function.update x N (a : ZMod (m N)))) =
              (ZMod.stdAddChar (a : ZMod (m N)) ^ q₁ *
                star (ZMod.stdAddChar (a : ZMod (m N)) ^ q₂)) *
                (vilenkinFun m r₁ x * star (vilenkinFun m r₂ x)) := by
        intro x
        rw [← hn₁_eq, ← hn₂_eq, vilenkinFun_add_mul_radix hm hr₁ hq₁,
          vilenkinFun_add_mul_radix hm hr₂ hq₂,
          rademacher_eq_stdAddChar, Function.update_self,
          hupd_low r₁ hr₁ x, hupd_low r₂ hr₂ x, star_mul']
        ring
      simp_rw [hupd, integral_const_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
      integral_vilenkinFun_mul_conj_of_lt hm hr₁ hr₂, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast, mul_left_comm, sum_range_stdAddChar_pow_mul_conj (m N) hq₁ hq₂]
    have hm_ne : (m N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hmpos N).ne'
    have hiff_n : n₁ = n₂ ↔ q₁ = q₂ ∧ r₁ = r₂ :=
      ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩,
        fun ⟨hq, hr⟩ ↦ by rw [← hn₁_eq, ← hn₂_eq, hq, hr]⟩
    by_cases hq : q₁ = q₂ <;> by_cases hr : r₁ = r₂ <;> simp [hq, hr, hiff_n, hm_ne]

/-- $L^2(G_m)$ orthonormality of the Vilenkin system:
`\int \psi_{n_1} \overline{\psi_{n_2}}\,d\mu = \delta_{n_1, n_2}`. -/
theorem integral_vilenkinFun_mul_conj {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n₁ n₂ : ℕ) :
    ∫ x, vilenkinFun m n₁ x * star (vilenkinFun m n₂ x) ∂haarMeasure m hm =
      if n₁ = n₂ then 1 else 0 := by
  set N := max n₁ n₂ + 1
  have hpow₁ : n₁ < 2 ^ N := lt_of_lt_of_le (by omega) (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  have hpow₂ : n₂ < 2 ^ N := lt_of_lt_of_le (by omega) (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  exact integral_vilenkinFun_mul_conj_of_lt hm
    (lt_of_lt_of_le hpow₁ (two_pow_le_radix hm N))
    (lt_of_lt_of_le hpow₂ (two_pow_le_radix hm N))

/-- The `n`-th Vilenkin function viewed as an element of `Lp ℂ 2 (haarMeasure m hm)`. -/
noncomputable def vilenkinL2 (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ) :
    Lp ℂ 2 (haarMeasure m hm) :=
  (memLp_vilenkinFun hm n 2).toLp (vilenkinFun m n)

/-- Almost-everywhere equality between `vilenkinL2 m hm n` and `vilenkinFun m n`. -/
theorem coeFn_vilenkinL2 (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ) :
    (vilenkinL2 m hm n : Group m → ℂ) =ᵐ[haarMeasure m hm] vilenkinFun m n := by
  exact (memLp_vilenkinFun hm n 2).coeFn_toLp

/-- $L^2(G_m)$ inner product of two Vilenkin basis functions:
`⟪vilenkinL2 m hm n₁, vilenkinL2 m hm n₂⟫_ℂ = δ_{n₁, n₂}`. -/
theorem inner_vilenkinL2 (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n₁ n₂ : ℕ) :
    ⟪vilenkinL2 m hm n₁, vilenkinL2 m hm n₂⟫_ℂ = if n₁ = n₂ then 1 else 0 := by
  rw [L2.inner_def]
  have hae :
      (fun x ↦ ⟪(vilenkinL2 m hm n₁ x : ℂ), (vilenkinL2 m hm n₂ x : ℂ)⟫_ℂ) =ᵐ[haarMeasure m hm]
        fun x ↦ vilenkinFun m n₂ x * star (vilenkinFun m n₁ x) := by
    filter_upwards [coeFn_vilenkinL2 m hm n₁, coeFn_vilenkinL2 m hm n₂] with x hx₁ hx₂
    rw [hx₁, hx₂, RCLike.inner_apply, Complex.star_def, mul_comm]
  rw [integral_congr_ae hae, integral_vilenkinFun_mul_conj hm n₂ n₁]
  by_cases h : n₁ = n₂ <;> simp [h, eq_comm]

private lemma orthonormal_vilenkinL2 (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    Orthonormal ℂ (vilenkinL2 m hm) :=
  (orthonormal_iff_ite (𝕜 := ℂ)).2 (inner_vilenkinL2 m hm)

private lemma sum_vilenkinFun_mul_conj_radix {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) :
    ∀ (N : ℕ) (x y : Group m),
      ∑ n ∈ Finset.range (radix m N), vilenkinFun m n x * star (vilenkinFun m n y) =
        (cylinder m N y).indicator (fun _ ↦ (radix m N : ℂ)) x
  | 0, x, y => by simp [cylinder_zero]
  | N + 1, x, y => by
    have hmpos : ∀ j, 0 < m j := fun j ↦ lt_of_lt_of_le (by omega) (hm j)
    rw [radix_succ, sum_range_mul_radix _ (m N) (radix m N)]
    have hsplit :
        ∀ s ∈ Finset.range (m N),
          (∑ r ∈ Finset.range (radix m N),
              vilenkinFun m (r + s * radix m N) x *
                star (vilenkinFun m (r + s * radix m N) y)) =
            (rademacher m N x ^ s * star (rademacher m N y ^ s)) *
              ∑ r ∈ Finset.range (radix m N), vilenkinFun m r x * star (vilenkinFun m r y) := by
      intro s hs
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [vilenkinFun_add_mul_radix hm (Finset.mem_range.1 hr) (Finset.mem_range.1 hs),
        vilenkinFun_add_mul_radix hm (Finset.mem_range.1 hr) (Finset.mem_range.1 hs), star_mul']
      ring
    rw [Finset.sum_congr rfl hsplit, ← Finset.sum_mul,
      sum_range_rademacher_pow_mul_conj (hmpos N), sum_vilenkinFun_mul_conj_radix hm N x y]
    have hmem : x ∈ cylinder m (N + 1) y ↔ x ∈ cylinder m N y ∧ x N = y N := by
      rw [cylinder_succ, Set.mem_inter_iff]; rfl
    by_cases h1 : x ∈ cylinder m (N + 1) y
    · obtain ⟨hxc, hxN⟩ := hmem.1 h1
      rw [ite_eq_left hxN, Set.indicator_of_mem hxc, Set.indicator_of_mem h1, Nat.cast_mul]
    · rw [Set.indicator_of_notMem h1]
      by_cases hxN : x N = y N
      · have hxc : x ∉ cylinder m N y := fun hc ↦ h1 (hmem.2 ⟨hc, hxN⟩)
        rw [ite_eq_left hxN, Set.indicator_of_notMem hxc, mul_zero]
      · rw [ite_eq_right hxN, zero_mul]

private lemma measurableCylinder_eq_biUnion {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (F : Finset ℕ)
    (S : Set (∀ i : F, ZMod (m i))) :
    ∃ s : Finset (∀ k : Finset.range (F.sup id + 1), ZMod (m k)),
      MeasureTheory.cylinder F S =
        ⋃ z ∈ s, cylinder m (F.sup id + 1)
          (Function.updateFinset (0 : Group m) (Finset.range (F.sup id + 1)) z) := by
  classical
  let _ : ∀ k, NeZero (m k) := fun k ↦ ⟨(lt_of_lt_of_le (by omega) (hm k)).ne'⟩
  set N := F.sup id + 1
  let embed : (∀ k : Finset.range N, ZMod (m k)) → Group m :=
    fun z ↦ Function.updateFinset (0 : Group m) (Finset.range N) z
  refine ⟨Finset.univ.filter (fun z ↦ embed z ∈ MeasureTheory.cylinder F S), ?_⟩
  ext x
  simp only [Set.mem_iUnion, mem_cylinder_iff, exists_prop]
  refine ⟨fun hx ↦ ⟨(Finset.range N).restrict x, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
      fun k hk ↦ ?_⟩, ?_⟩
  · have hres : F.restrict (embed ((Finset.range N).restrict x)) = F.restrict x := by
      ext ⟨i, hi⟩
      have hiN : i ∈ Finset.range N :=
        Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
      simp [embed, Function.updateFinset, hiN]
    simpa [MeasureTheory.mem_cylinder, hres] using hx
  · simp [Function.updateFinset, Finset.mem_range.2 hk]
  · rintro ⟨z, hz, hxz⟩
    have hres : F.restrict x = F.restrict (embed z) := by
      ext ⟨i, hi⟩
      exact hxz i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    simpa [MeasureTheory.mem_cylinder, hres] using (Finset.mem_filter.1 hz).2

/-- Completeness of the Vilenkin system in `L^2(G_m, \mu)`: the orthogonal complement of the span
of `(vilenkinL2 m hm)` is `⊥`. -/
theorem orthogonal_span_range_vilenkinL2_eq_bot (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    (Submodule.span ℂ (Set.range (vilenkinL2 m hm)))ᗮ = ⊥ := by
  classical
  rw [Submodule.eq_bot_iff]
  intro g hg
  have hcoeff : ∀ n, ∫ x, g x * star (vilenkinFun m n x) ∂haarMeasure m hm = 0 := by
    intro n
    have horth := (Submodule.mem_orthogonal _ _).1 hg _ (Submodule.subset_span ⟨n, rfl⟩)
    rw [L2.inner_def] at horth
    have hae :
        (fun x ↦ ⟪(vilenkinL2 m hm n x : ℂ), (g x : ℂ)⟫_ℂ) =ᵐ[haarMeasure m hm]
          fun x ↦ g x * star (vilenkinFun m n x) := by
      filter_upwards [coeFn_vilenkinL2 m hm n] with x hx
      rw [hx, RCLike.inner_apply, Complex.star_def, mul_comm]
    rwa [integral_congr_ae hae] at horth
  have hg_int : Integrable (g : Group m → ℂ) (haarMeasure m hm) :=
    (Lp.memLp g).integrable one_le_two
  have hcyl : ∀ (N : ℕ) (y : Group m),
      ∫ x in cylinder m N y, g x ∂haarMeasure m hm = 0 := by
    intro N y
    have hsum0 :
        ∑ n ∈ Finset.range (radix m N),
          vilenkinFun m n y * ∫ x, g x * star (vilenkinFun m n x) ∂haarMeasure m hm = 0 :=
      Finset.sum_eq_zero fun n _ ↦ by rw [hcoeff n, mul_zero]
    have hpull :
        ∀ n ∈ Finset.range (radix m N),
          vilenkinFun m n y * ∫ x, g x * star (vilenkinFun m n x) ∂haarMeasure m hm =
            ∫ x, g x * (vilenkinFun m n y * star (vilenkinFun m n x)) ∂haarMeasure m hm :=
      fun n _ ↦ by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    have hint_n :
        ∀ n ∈ Finset.range (radix m N),
          Integrable (fun x ↦ g x * (vilenkinFun m n y * star (vilenkinFun m n x)))
            (haarMeasure m hm) := fun n _ ↦
      hg_int.mul_bdd (c := 1)
        ((measurable_const.mul ((continuous_star (R := ℂ)).measurable.comp
          (measurable_vilenkinFun m n))).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [norm_mul, norm_vilenkinFun, one_mul, norm_star, norm_vilenkinFun])
    rw [Finset.sum_congr rfl hpull, ← integral_finsetSum _ hint_n] at hsum0
    have hker :
        (fun x ↦ ∑ n ∈ Finset.range (radix m N),
            g x * (vilenkinFun m n y * star (vilenkinFun m n x))) =
          (cylinder m N y).indicator fun x ↦ (radix m N : ℂ) * g x := by
      ext x
      rw [← Finset.mul_sum, sum_vilenkinFun_mul_conj_radix hm N y x]
      have hsymm : y ∈ cylinder m N x ↔ x ∈ cylinder m N y :=
        ⟨fun h k hk ↦ (h k hk).symm, fun h k hk ↦ (h k hk).symm⟩
      by_cases hx : x ∈ cylinder m N y
      · rw [Set.indicator_of_mem (hsymm.2 hx), Set.indicator_of_mem hx, mul_comm]
      · rw [Set.indicator_of_notMem (mt hsymm.1 hx), Set.indicator_of_notMem hx, mul_zero]
    rw [hker, integral_indicator (measurableSet_cylinder m N y), integral_const_mul] at hsum0
    have hmpos : ∀ j, 0 < m j := fun j ↦ lt_of_lt_of_le (by omega) (hm j)
    exact (mul_eq_zero.1 hsum0).resolve_left (Nat.cast_ne_zero.2 (radix_ne_zero hmpos N))
  have hall : ∀ (s : Set (Group m)), MeasurableSet s → ∫ x in s, g x ∂haarMeasure m hm = 0 := by
    intro s hs
    refine MeasurableSpace.induction_on_inter
      (C := fun t _ ↦ ∫ x in t, g x ∂haarMeasure m hm = 0)
      MeasureTheory.generateFrom_measurableCylinders.symm
      MeasureTheory.isPiSystem_measurableCylinders (by simp) ?_ ?_ ?_ s hs
    · intro t ht
      obtain ⟨F, S, _, rfl⟩ := (MeasureTheory.mem_measurableCylinders t).1 ht
      obtain ⟨u, hu_eq⟩ := measurableCylinder_eq_biUnion hm F S
      rw [hu_eq, integral_biUnion_finset u (fun _ _ ↦ measurableSet_cylinder m _ _)]
      · exact Finset.sum_eq_zero fun z _ ↦ hcyl (F.sup id + 1) _
      · intro z₁ _ z₂ _ hne
        rcases cylinder_eq_cylinder_or_disjoint m (F.sup id + 1)
            (Function.updateFinset (0 : Group m) (Finset.range (F.sup id + 1)) z₁)
            (Function.updateFinset (0 : Group m) (Finset.range (F.sup id + 1)) z₂) with
          heq | hdisj
        · exfalso; apply hne; ext k
          have hk := mem_cylinder_iff.1 (heq ▸ mem_cylinder_self m _ _) k.1 (Finset.mem_range.1 k.2)
          simpa [Function.updateFinset, k.2] using hk
        · exact hdisj
      · exact fun _ _ ↦ hg_int.integrableOn
    · intro t htm ht0
      have hadd := integral_add_compl htm hg_int
      have huniv : ∫ x, g x ∂haarMeasure m hm = 0 := by
        simpa [cylinder_zero] using hcyl 0 0
      rw [ht0, zero_add, huniv] at hadd
      exact hadd
    · intro f hdisj hfm hfi
      rw [integral_iUnion hfm hdisj hg_int.integrableOn]
      simp [hfi]
  have hae0 : (g : Group m → ℂ) =ᵐ[haarMeasure m hm] 0 :=
    Lp.ae_eq_zero_of_forall_setIntegral_eq_zero g (by norm_num) ENNReal.ofNat_ne_top
      (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ hall s hs)
  exact Lp.ext (hae0.trans (Lp.coeFn_zero ℂ 2 (haarMeasure m hm)).symm)

/-- The Vilenkin system bundled as a `HilbertBasis` of `Lp ℂ 2 (haarMeasure m hm)`. -/
noncomputable def vilenkinHilbertBasis (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    HilbertBasis ℕ ℂ (Lp ℂ 2 (haarMeasure m hm)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_vilenkinL2 m hm)
    (orthogonal_span_range_vilenkinL2_eq_bot m hm)

/-- Coercing `vilenkinHilbertBasis m hm` to `ℕ → Lp ℂ 2 (haarMeasure m hm)` yields
`vilenkinL2 m hm`. -/
@[simp, grind =]
theorem coe_vilenkinHilbertBasis (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    ⇑(vilenkinHilbertBasis m hm) = vilenkinL2 m hm := by
  exact HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-! ### 5. Fourier Coefficients and Radix-Scale Partial Sums -/

/-- The `k`-th Vilenkin--Fourier coefficient `\widehat{f}(k) = \int f(x) \overline{\psi_k(x)}`. -/
noncomputable def fourierCoeff (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (f : Group m → ℂ) (k : ℕ) : ℂ :=
  ∫ x, f x * star (vilenkinFun m k x) ∂haarMeasure m hm

/-- Definitional unfolding of `Vilenkin.fourierCoeff`. -/
theorem fourierCoeff_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (f : Group m → ℂ) (k : ℕ) :
    fourierCoeff m hm f k = ∫ x, f x * star (vilenkinFun m k x) ∂haarMeasure m hm := by
  rfl

private lemma integrable_mul_star_vilenkinFun {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {f : Group m → ℂ}
    (hf : Integrable f (haarMeasure m hm)) (k : ℕ) :
    Integrable (fun x ↦ f x * star (vilenkinFun m k x)) (haarMeasure m hm) :=
  hf.mul_bdd ((continuous_star (R := ℂ)).measurable.comp
      (measurable_vilenkinFun m k)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [norm_star, norm_vilenkinFun])

/-- Subtraction of Vilenkin--Fourier coefficients on integrable functions. -/
theorem fourierCoeff_sub {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {f g : Group m → ℂ}
    (hf : Integrable f (haarMeasure m hm)) (hg : Integrable g (haarMeasure m hm)) (k : ℕ) :
    fourierCoeff m hm (f - g) k = fourierCoeff m hm f k - fourierCoeff m hm g k := by
  simp only [fourierCoeff_def, Pi.sub_apply, sub_mul]
  exact integral_sub (integrable_mul_star_vilenkinFun hm hf k)
    (integrable_mul_star_vilenkinFun hm hg k)

/-- Almost-everywhere congruence for `Vilenkin.fourierCoeff`. -/
theorem fourierCoeff_congr_ae {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {f g : Group m → ℂ}
    (hfg : f =ᵐ[haarMeasure m hm] g) (k : ℕ) :
    fourierCoeff m hm f k = fourierCoeff m hm g k :=
  integral_congr_ae (hfg.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- The `k`-th Fourier coefficient of `\psi_n` is `\delta_{n, k}`. -/
theorem fourierCoeff_vilenkinFun (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n k : ℕ) :
    fourierCoeff m hm (vilenkinFun m n) k = if n = k then 1 else 0 := by
  exact integral_vilenkinFun_mul_conj hm n k

/-- Termwise exchange of `fourierCoeff` with an $L^1$-convergent countable series. -/
theorem fourierCoeff_tsum {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {ι : Type*} [Countable ι]
    {g : ι → Group m → ℂ} (hg_int : ∀ i, Integrable (g i) (haarMeasure m hm))
    (hg_sum : Summable fun i ↦ ∫ x, ‖g i x‖ ∂haarMeasure m hm) (k : ℕ) :
    fourierCoeff m hm (fun x ↦ ∑' i, g i x) k = ∑' i, fourierCoeff m hm (g i) k := by
  have hnorm_sum : ∑' i, eLpNorm (g i) 1 (haarMeasure m hm) ≠ ∞ := by
    have hterm :
        ∀ i, eLpNorm (g i) 1 (haarMeasure m hm) =
          ENNReal.ofReal (∫ x, ‖g i x‖ ∂haarMeasure m hm) := fun i ↦ by
      rw [eLpNorm_one_eq_lintegral_eNorm (hg_int i).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm (hg_int i)]
    simp_rw [hterm]
    exact hg_sum.tsum_ofReal_ne_top
  have hae_summ : ∀ᵐ x ∂haarMeasure m hm, Summable fun i ↦ g i x := by
    filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (μ := haarMeasure m hm) le_rfl
      hnorm_sum] with x hx
    exact Summable.of_norm hx
  have hae_mul :
      (fun x ↦ (∑' i, g i x) * star (vilenkinFun m k x)) =ᵐ[haarMeasure m hm]
        fun x ↦ ∑' i, g i x * star (vilenkinFun m k x) := by
    filter_upwards [hae_summ] with x hx
    exact (hx.tsum_mul_right _).symm
  have hF_sum :
      Summable fun i ↦ ∫ x, ‖g i x * star (vilenkinFun m k x)‖ ∂haarMeasure m hm := by
    refine hg_sum.congr fun i ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [norm_mul, norm_star, norm_vilenkinFun, mul_one]
  rw [fourierCoeff_def, integral_congr_ae hae_mul,
    ← integral_tsum_of_summable_integral_norm
      (fun i ↦ integrable_mul_star_vilenkinFun hm (hg_int i) k) hF_sum]
  rfl

/-- The `n`-th Vilenkin--Fourier partial sum `S_n f(x) = \sum_{k < n} \widehat{f}(k) \psi_k(x)`. -/
noncomputable def partialSum (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    (f : Group m → ℂ) (x : Group m) : ℂ :=
  ∑ k ∈ Finset.range n, fourierCoeff m hm f k * vilenkinFun m k x

/-- Vanishing of `partialSum m hm n f` when all Fourier coefficients below `n` vanish. -/
theorem partialSum_eq_zero_of_forall_fourierCoeff_eq_zero {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {n : ℕ} {f : Group m → ℂ} (h : ∀ k < n, fourierCoeff m hm f k = 0) (x : Group m) :
    partialSum m hm n f x = 0 := by
  exact Finset.sum_eq_zero fun k hk ↦ by rw [h k (Finset.mem_range.1 hk), zero_mul]

private noncomputable def dirichletKernel (m : ℕ → ℕ) (n : ℕ) (x : Group m) : ℂ :=
  ∑ k ∈ Finset.range n, vilenkinFun m k x

private lemma partialSum_eq_integral_dirichletKernel {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    {f : Group m → ℂ} (hf : Integrable f (haarMeasure m hm)) (x : Group m) :
    partialSum m hm n f x = ∫ y, f y * dirichletKernel m n (x - y) ∂haarMeasure m hm := by
  have hterm :
      ∀ k ∈ Finset.range n,
        fourierCoeff m hm f k * vilenkinFun m k x =
          ∫ y, f y * vilenkinFun m k (x - y) ∂haarMeasure m hm := fun k _ ↦ by
    rw [fourierCoeff_def, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [vilenkinFun_sub hm k x y]; ring
  have hint_k :
      ∀ k ∈ Finset.range n,
        Integrable (fun y ↦ f y * vilenkinFun m k (x - y)) (haarMeasure m hm) := fun k _ ↦ by
    have hm_sub : Measurable (fun y : Group m ↦ vilenkinFun m k (x - y)) := by
      have heq : (fun y : Group m ↦ vilenkinFun m k (x - y)) =
          vilenkinFun m k ∘ (fun y ↦ x + (-y)) := by
        ext y; rw [Function.comp_apply, sub_eq_add_neg]
      rw [heq]
      exact (measurable_vilenkinFun m k).comp ((measurable_const_add x).comp measurable_neg)
    exact hf.mul_bdd hm_sub.aestronglyMeasurable
      (ae_of_all _ fun y ↦ (norm_vilenkinFun m k _).le)
  rw [partialSum, Finset.sum_congr rfl hterm, ← integral_finsetSum _ hint_k]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [dirichletKernel, Finset.mul_sum]

private lemma dirichletKernel_radix {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) (x : Group m) :
    dirichletKernel m (radix m n) x =
      (zeroCylinder m n).indicator (fun _ ↦ (radix m n : ℂ)) x := by
  have h := sum_vilenkinFun_mul_conj_radix hm n x 0
  simpa [dirichletKernel, zeroCylinder] using h

/-- Conditional expectation / cylinder-average identity for radix-scale partial sums:
`S_{M_n} f(x) = M_n ∫_{I_n(x)} f(y)\,d\mu(y)`. -/
theorem partialSum_radix_eq_setAverage {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    {f : Group m → ℂ} (hf : Integrable f (haarMeasure m hm)) (x : Group m) :
    partialSum m hm (radix m n) f x =
      (radix m n : ℂ) * ∫ y in cylinder m n x, f y ∂haarMeasure m hm := by
  rw [partialSum_eq_integral_dirichletKernel hm (radix m n) hf x]
  have hpt :
      (fun y ↦ f y * dirichletKernel m (radix m n) (x - y)) =
        (cylinder m n x).indicator (fun y ↦ (radix m n : ℂ) * f y) := by
    ext y
    rw [dirichletKernel_radix hm n (x - y)]
    have hmem : x - y ∈ zeroCylinder m n ↔ y ∈ cylinder m n x := by
      rw [mem_cylinder_iff_sub_mem_zeroCylinder]
      exact ⟨fun h ↦ by simpa using neg_mem_zeroCylinder h,
        fun h ↦ by simpa using neg_mem_zeroCylinder h⟩
    by_cases hy : y ∈ cylinder m n x
    · rw [Set.indicator_of_mem (hmem.2 hy), Set.indicator_of_mem hy, mul_comm]
    · rw [Set.indicator_of_notMem (mt hmem.1 hy), Set.indicator_of_notMem hy, mul_zero]
  rw [hpt, integral_indicator (measurableSet_cylinder m n x), integral_const_mul]

end Papers.arxiv_2008_06185.Vilenkin
