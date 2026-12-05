module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbert Fokkink, Symeon Papavassiliou,
   Christos Pelekis, "On the monotonicity of tail probabilities" (arXiv metadata title: "Some
   inequalities on Binomial and Poisson probabilities"), arXiv:2011.11795 (arXiv:2011.11795v2),
   https://arxiv.org/abs/2011.11795. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# General Tail Comparison for Right-Skewed and Left-Loaded Random Variables

This module formalizes the general tail-comparison framework under standard Lean axioms for
independent `ℕ`-valued random variables from Fokkink, Papavassiliou, and Pelekis
(`arXiv:2011.11795v2`). Given independent non-negative integer random variables `S` and `X` where
`S` is unimodal and right-skewed with positive integer mode `s` and `X` is left-loaded with integer
mean `m` (`1 ≤ m ≤ s`), the tail probability `P.real {ω | s + m ≤ S ω + X ω}` is bounded above by
`P.real {ω | s ≤ S ω}`.

We also formalize the tail-balance series identity, the implication from sign-change left-loadedness
(`IsLeftLoadedL1`) to partial-sum left-loadedness (`IsLeftLoadedL2`), U-shaped sequences on finite
intervals, and a reusable U-shaped ratio sign-change criterion for establishing left-loadedness and
Simmons-type strict tail inequalities for concrete discrete distributions.

## Main declarations

* `Papers.«arxiv-2011.11795».IsUnimodalWithMode`: unimodality of an `ℕ`-valued random variable `S`
  with mode `s`, expressed via weak monotonicity of `k ↦ P.real {ω | S ω = k}` on `Set.Iic s` and
  weak antitonicity on `Set.Ici s`.
* `Papers.«arxiv-2011.11795».IsRightSkewedWithMode`: unimodality with mode `s` together with the
  symmetric reflection inequality `P(S = s - i) ≤ P(S = s + i - 1)` for all `i ∈ Finset.Icc 1 s`.
* `Papers.«arxiv-2011.11795».tailBalanceTerm`: the tail-balance quantity
  `α_i = P(X ≤ m - i) - P(X ≥ m + i)`.
* `Papers.«arxiv-2011.11795».IsLeftLoadedL1`, `Papers.«arxiv-2011.11795».IsLeftLoadedL2`,
  `Papers.«arxiv-2011.11795».IsLeftLoadedWithMean`: single-sign-change and nonnegative-partial-sum
  left-loadedness conditions, bundled with integrability and integer expectation `m`.
* `Papers.«arxiv-2011.11795».sum_tailBalanceTerm_eq_tsum`,
  `Papers.«arxiv-2011.11795».sum_tailBalanceTerm_nonneg`: the identity equating
  `∑_{i=1}^m (P(X ≤ m - i) - P(X ≥ m + i))` to `∑'_{i ≥ m + 1} P(X ≥ m + i)` and its nonnegativity.
* `Papers.«arxiv-2011.11795».isLeftLoadedL2_of_isLeftLoadedL1`: sign-change left-loadedness implies
  partial-sum left-loadedness for integrable `ℕ`-valued random variables of mean `m`.
* `Papers.«arxiv-2011.11795».IsUShaped` and
  `Papers.«arxiv-2011.11795».tailBalanceTerm_one_pos_and_isLeftLoadedL1_of_uShaped_ratio`:
  U-shaped finite sequences and the ratio sign-change criterion yielding
  `P(X ≥ m + 1) < P(X ≤ m - 1)`, `IsLeftLoadedL1`, and `IsLeftLoadedL2`.
* `Papers.«arxiv-2011.11795».measureReal_add_ge_le_of_rightSkewed_of_leftLoaded`: the main general
  tail comparison `P(S + X ≥ s + m) ≤ P(S ≥ s)`.

## Source correspondence

* Definition 1: `IsUnimodalWithMode`, `IsRightSkewedWithMode`.
* Definition 2: `tailBalanceTerm`, `IsLeftLoadedL1`, `IsLeftLoadedL2`,
  `IsLeftLoadedWithMean`.
* Theorem 1.1: `measureReal_add_ge_le_of_rightSkewed_of_leftLoaded`.
* Lemma 2.1: `summable_measureReal_ge_add`, `sum_tailBalanceTerm_eq_tsum`,
  `sum_tailBalanceTerm_nonneg`.
* Section 3 U-shaped sequence definition and ratio argument (Lemma 3.5): `IsUShaped`,
  `isUShaped_of_quadratic_threshold`,
  `tailBalanceTerm_one_pos_and_isLeftLoadedL1_of_uShaped_ratio`.
-/

@[expose] public section

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2011_11795

/-! ### 1. Unimodality and right-skewness -/

/-- An `ℕ`-valued random variable `S` under measure `P` is unimodal with mode `s` if its
probability mass function `k ↦ P.real {ω | S ω = k}` is non-decreasing on `{k | k ≤ s}` and
non-increasing on `{k | s ≤ k}`. -/
def IsUnimodalWithMode {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (S : Ω → ℕ)
    (s : ℕ) : Prop :=
  MonotoneOn (fun k : ℕ ↦ P.real {ω | S ω = k}) (Set.Iic s) ∧
    AntitoneOn (fun k : ℕ ↦ P.real {ω | S ω = k}) (Set.Ici s)

/-- Unfolding characterization of `IsUnimodalWithMode`. -/
@[simp, grind =]
theorem isUnimodalWithMode_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → ℕ}
    {s : ℕ} :
    IsUnimodalWithMode P S s ↔
      MonotoneOn (fun k : ℕ ↦ P.real {ω | S ω = k}) (Set.Iic s) ∧
        AntitoneOn (fun k : ℕ ↦ P.real {ω | S ω = k}) (Set.Ici s) :=
  Iff.rfl

/-- For `S` unimodal with mode `s`, `P(S = i) ≤ P(S = j)` whenever `i ≤ j ≤ s`. -/
theorem IsUnimodalWithMode.mono_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → ℕ}
    {s i j : ℕ} (h : IsUnimodalWithMode P S s) (hij : i ≤ j) (hjs : j ≤ s) :
    P.real {ω | S ω = i} ≤ P.real {ω | S ω = j} :=
  h.1 (Set.mem_Iic.mpr (hij.trans hjs)) (Set.mem_Iic.mpr hjs) hij

/-- For `S` unimodal with mode `s`, `P(S = j) ≤ P(S = i)` whenever `s ≤ i ≤ j`. -/
theorem IsUnimodalWithMode.anti_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → ℕ}
    {s i j : ℕ} (h : IsUnimodalWithMode P S s) (his : s ≤ i) (hij : i ≤ j) :
    P.real {ω | S ω = j} ≤ P.real {ω | S ω = i} :=
  h.2 (Set.mem_Ici.mpr his) (Set.mem_Ici.mpr (his.trans hij)) hij

/-- An `ℕ`-valued random variable `S` under `P` is right-skewed with mode `s` if it is unimodal
with mode `s` and satisfies `P(S = s - i) ≤ P(S = s + i - 1)` for all `1 ≤ i ≤ s`. -/
def IsRightSkewedWithMode {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (S : Ω → ℕ)
    (s : ℕ) : Prop :=
  IsUnimodalWithMode P S s ∧
    ∀ i ∈ Finset.Icc 1 s, P.real {ω | S ω = s - i} ≤ P.real {ω | S ω = s + i - 1}

/-- Unfolding characterization of `IsRightSkewedWithMode`. -/
@[simp, grind =]
theorem isRightSkewedWithMode_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → ℕ}
    {s : ℕ} :
    IsRightSkewedWithMode P S s ↔
      IsUnimodalWithMode P S s ∧
        ∀ i ∈ Finset.Icc 1 s, P.real {ω | S ω = s - i} ≤ P.real {ω | S ω = s + i - 1} :=
  Iff.rfl

/-- Right-skewness with mode `s` implies unimodality with mode `s`. -/
theorem IsRightSkewedWithMode.isUnimodalWithMode {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℕ} {s : ℕ} (h : IsRightSkewedWithMode P S s) :
    IsUnimodalWithMode P S s :=
  h.1

/-- Pointwise reflection inequality for a right-skewed random variable on `Finset.Icc 1 s`. -/
theorem IsRightSkewedWithMode.le_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℕ} {s i : ℕ} (h : IsRightSkewedWithMode P S s) (hi : i ∈ Finset.Icc 1 s) :
    P.real {ω | S ω = s - i} ≤ P.real {ω | S ω = s + i - 1} :=
  h.2 i hi

/-- Pointwise reflection inequality for a right-skewed random variable given `1 ≤ i` and `i ≤ s`. -/
theorem IsRightSkewedWithMode.le_of_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℕ} {s i : ℕ} (h : IsRightSkewedWithMode P S s) (hi1 : 1 ≤ i) (his : i ≤ s) :
    P.real {ω | S ω = s - i} ≤ P.real {ω | S ω = s + i - 1} :=
  h.2 i (Finset.mem_Icc.mpr ⟨hi1, his⟩)

/-- `IsUnimodalWithMode` is invariant under equality in law (`HasLaw`). -/
theorem isUnimodalWithMode_iff_of_hasLaw {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {S : Ω → ℕ} {S' : Ω' → ℕ} {μ : Measure ℕ} {s : ℕ}
    (hS : HasLaw S μ P) (hS' : HasLaw S' μ P') :
    IsUnimodalWithMode P S s ↔ IsUnimodalWithMode P' S' s := by
  have heq : ∀ k : ℕ, P.real {ω | S ω = k} = P'.real {ω' | S' ω' = k} := fun k ↦ by
    have hm : MeasurableSet {n : ℕ | n = k} := MeasurableSet.singleton k
    exact (hS.measureReal_eq hm).trans (hS'.measureReal_eq hm).symm
  simp only [isUnimodalWithMode_iff, heq]

/-- Characterization of `IsUnimodalWithMode P S s` in terms of the law `μ` on `ℕ`. -/
theorem isUnimodalWithMode_id_iff_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℕ} {μ : Measure ℕ} {s : ℕ} (hS : HasLaw S μ P) :
    IsUnimodalWithMode μ id s ↔ IsUnimodalWithMode P S s :=
  isUnimodalWithMode_iff_of_hasLaw HasLaw.id hS

/-- `IsRightSkewedWithMode` is invariant under equality in law (`HasLaw`). -/
theorem isRightSkewedWithMode_iff_of_hasLaw {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {S : Ω → ℕ} {S' : Ω' → ℕ}
    {μ : Measure ℕ} {s : ℕ} (hS : HasLaw S μ P) (hS' : HasLaw S' μ P') :
    IsRightSkewedWithMode P S s ↔ IsRightSkewedWithMode P' S' s := by
  have heq : ∀ k : ℕ, P.real {ω | S ω = k} = P'.real {ω' | S' ω' = k} := fun k ↦ by
    have hm : MeasurableSet {n : ℕ | n = k} := MeasurableSet.singleton k
    exact (hS.measureReal_eq hm).trans (hS'.measureReal_eq hm).symm
  simp only [isRightSkewedWithMode_iff, isUnimodalWithMode_iff_of_hasLaw hS hS', heq]

/-- Characterization of `IsRightSkewedWithMode P S s` in terms of the law `μ` on `ℕ`. -/
theorem isRightSkewedWithMode_id_iff_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℕ} {μ : Measure ℕ} {s : ℕ} (hS : HasLaw S μ P) :
    IsRightSkewedWithMode μ id s ↔ IsRightSkewedWithMode P S s :=
  isRightSkewedWithMode_iff_of_hasLaw HasLaw.id hS

/-! ### 2. Tail-balance terms and left-loadedness -/

/-- The tail-balance term `α_i = P(X ≤ m - i) - P(X ≥ m + i)` comparing the lower tail at `m - i`
against the upper tail at `m + i`. -/
noncomputable def tailBalanceTerm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℕ)
    (m i : ℕ) : ℝ :=
  P.real {ω | X ω ≤ m - i} - P.real {ω | m + i ≤ X ω}

/-- Definitional unfolding of `tailBalanceTerm`. -/
@[simp, grind =]
theorem tailBalanceTerm_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℕ)
    (m i : ℕ) :
    tailBalanceTerm P X m i = P.real {ω | X ω ≤ m - i} - P.real {ω | m + i ≤ X ω} :=
  rfl

/-- `tailBalanceTerm` depends only on the distribution of `X`. -/
theorem HasLaw.tailBalanceTerm_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {μ : Measure ℕ} (hX : HasLaw X μ P) (m i : ℕ) :
    tailBalanceTerm P X m i = tailBalanceTerm μ id m i := by
  have hm1 : MeasurableSet {n : ℕ | n ≤ m - i} := measurableSet_Iic
  have hm2 : MeasurableSet {n : ℕ | m + i ≤ n} := measurableSet_Ici
  simp only [tailBalanceTerm_def]
  rw [hX.measureReal_eq hm1, hX.measureReal_eq hm2]
  rfl

/-- Law-invariance of `tailBalanceTerm` between two random variables with the same law `μ`. -/
theorem tailBalanceTerm_eq_of_hasLaw {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {X : Ω → ℕ} {X' : Ω' → ℕ} {μ : Measure ℕ}
    (hX : HasLaw X μ P) (hX' : HasLaw X' μ P') (m i : ℕ) :
    tailBalanceTerm P X m i = tailBalanceTerm P' X' m i :=
  (HasLaw.tailBalanceTerm_eq hX m i).trans (HasLaw.tailBalanceTerm_eq hX' m i).symm

/-- One-step recurrence `α_{i+1} = α_i - P(X = m - i) + P(X = m + i)` for `i + 1 ≤ m`. -/
theorem tailBalanceTerm_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hX : AEMeasurable X P) {m i : ℕ}
    (him : i + 1 ≤ m) :
    tailBalanceTerm P X m (i + 1) =
      tailBalanceTerm P X m i - P.real {ω | X ω = m - i} + P.real {ω | X ω = m + i} := by
  have hlow_eq : {ω | X ω ≤ m - i} = {ω | X ω ≤ m - (i + 1)} ∪ {ω | X ω = m - i} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union]; omega
  have hlow_disj : Disjoint {ω | X ω ≤ m - (i + 1)} {ω | X ω = m - i} := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    omega
  have hhigh_eq : {ω | m + i ≤ X ω} = {ω | m + (i + 1) ≤ X ω} ∪ {ω | X ω = m + i} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union]; omega
  have hhigh_disj : Disjoint {ω | m + (i + 1) ≤ X ω} {ω | X ω = m + i} := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    omega
  have hnull_low : NullMeasurableSet {ω | X ω = m - i} P :=
    hX.nullMeasurableSet_preimage (MeasurableSet.singleton (m - i))
  have hnull_high : NullMeasurableSet {ω | X ω = m + i} P :=
    hX.nullMeasurableSet_preimage (MeasurableSet.singleton (m + i))
  have h1 : P.real {ω | X ω ≤ m - i} =
      P.real {ω | X ω ≤ m - (i + 1)} + P.real {ω | X ω = m - i} := by
    rw [hlow_eq, measureReal_union₀ hnull_low hlow_disj.aedisjoint]
  have h2 : P.real {ω | m + i ≤ X ω} =
      P.real {ω | m + (i + 1) ≤ X ω} + P.real {ω | X ω = m + i} := by
    rw [hhigh_eq, measureReal_union₀ hnull_high hhigh_disj.aedisjoint]
  simp only [tailBalanceTerm_def]
  linarith

/-- Sign-change left-loadedness (Condition `(L_1)`): there exists `l ∈ Finset.Icc 1 m` such that
`0 ≤ α_i` for `1 ≤ i ≤ l` and `α_i ≤ 0` for `l < i ≤ m`. -/
def IsLeftLoadedL1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℕ) (m : ℕ) : Prop :=
  ∃ l ∈ Finset.Icc 1 m,
    (∀ i ∈ Finset.Icc 1 m, i ≤ l → 0 ≤ tailBalanceTerm P X m i) ∧
      (∀ i ∈ Finset.Icc 1 m, l < i → tailBalanceTerm P X m i ≤ 0)

/-- Unfolding characterization of `IsLeftLoadedL1`. -/
@[simp, grind =]
theorem isLeftLoadedL1_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ} {m : ℕ} :
    IsLeftLoadedL1 P X m ↔
      ∃ l ∈ Finset.Icc 1 m,
        (∀ i ∈ Finset.Icc 1 m, i ≤ l → 0 ≤ tailBalanceTerm P X m i) ∧
          (∀ i ∈ Finset.Icc 1 m, l < i → tailBalanceTerm P X m i ≤ 0) :=
  Iff.rfl

/-- `IsLeftLoadedL1` is invariant under equality in law (`HasLaw`). -/
theorem isLeftLoadedL1_iff_of_hasLaw {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {X : Ω → ℕ} {X' : Ω' → ℕ} {μ : Measure ℕ} {m : ℕ}
    (hX : HasLaw X μ P) (hX' : HasLaw X' μ P') :
    IsLeftLoadedL1 P X m ↔ IsLeftLoadedL1 P' X' m := by
  simp only [isLeftLoadedL1_iff, tailBalanceTerm_eq_of_hasLaw hX hX' m]

/-- Characterization of `IsLeftLoadedL1 P X m` in terms of the law `μ` on `ℕ`. -/
theorem isLeftLoadedL1_id_iff_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {μ : Measure ℕ} {m : ℕ} (hX : HasLaw X μ P) :
    IsLeftLoadedL1 μ id m ↔ IsLeftLoadedL1 P X m :=
  isLeftLoadedL1_iff_of_hasLaw HasLaw.id hX

/-- Partial-sum left-loadedness (Condition `(L_2)`): for all `k ∈ Finset.Icc 1 m`, the cumulative
tail-balance sum `∑_{i=1}^k α_i` is non-negative. -/
def IsLeftLoadedL2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℕ) (m : ℕ) : Prop :=
  ∀ k ∈ Finset.Icc 1 m, 0 ≤ ∑ i ∈ Finset.Icc 1 k, tailBalanceTerm P X m i

/-- Unfolding characterization of `IsLeftLoadedL2`. -/
@[simp, grind =]
theorem isLeftLoadedL2_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ} {m : ℕ} :
    IsLeftLoadedL2 P X m ↔
      ∀ k ∈ Finset.Icc 1 m, 0 ≤ ∑ i ∈ Finset.Icc 1 k, tailBalanceTerm P X m i :=
  Iff.rfl

/-- `IsLeftLoadedL2` is invariant under equality in law (`HasLaw`). -/
theorem isLeftLoadedL2_iff_of_hasLaw {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {X : Ω → ℕ} {X' : Ω' → ℕ} {μ : Measure ℕ} {m : ℕ}
    (hX : HasLaw X μ P) (hX' : HasLaw X' μ P') :
    IsLeftLoadedL2 P X m ↔ IsLeftLoadedL2 P' X' m := by
  simp only [isLeftLoadedL2_iff, tailBalanceTerm_eq_of_hasLaw hX hX' m]

/-- Characterization of `IsLeftLoadedL2 P X m` in terms of the law `μ` on `ℕ`. -/
theorem isLeftLoadedL2_id_iff_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {μ : Measure ℕ} {m : ℕ} (hX : HasLaw X μ P) :
    IsLeftLoadedL2 μ id m ↔ IsLeftLoadedL2 P X m :=
  isLeftLoadedL2_iff_of_hasLaw HasLaw.id hX

/-- An `ℕ`-valued random variable `X` is left-loaded with integer mean `m` if `(X : Ω → ℝ)` is
`P`-integrable, its expectation equals `m`, and either `IsLeftLoadedL1 P X m` or
`IsLeftLoadedL2 P X m` holds. -/
def IsLeftLoadedWithMean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℕ)
    (m : ℕ) : Prop :=
  Integrable (fun ω ↦ (X ω : ℝ)) P ∧
    (∫ ω, (X ω : ℝ) ∂P = (m : ℝ)) ∧
    (IsLeftLoadedL1 P X m ∨ IsLeftLoadedL2 P X m)

/-- Unfolding characterization of `IsLeftLoadedWithMean`. -/
@[simp, grind =]
theorem isLeftLoadedWithMean_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ}
    {m : ℕ} :
    IsLeftLoadedWithMean P X m ↔
      Integrable (fun ω ↦ (X ω : ℝ)) P ∧
        (∫ ω, (X ω : ℝ) ∂P = (m : ℝ)) ∧
        (IsLeftLoadedL1 P X m ∨ IsLeftLoadedL2 P X m) :=
  Iff.rfl

/-- Construct `IsLeftLoadedWithMean` from `IsLeftLoadedL1`. -/
theorem IsLeftLoadedWithMean.of_l1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ}
    {m : ℕ} (hX_int : Integrable (fun ω ↦ (X ω : ℝ)) P) (hm : ∫ ω, (X ω : ℝ) ∂P = (m : ℝ))
    (hl1 : IsLeftLoadedL1 P X m) :
    IsLeftLoadedWithMean P X m :=
  ⟨hX_int, hm, Or.inl hl1⟩

/-- Construct `IsLeftLoadedWithMean` from `IsLeftLoadedL2`. -/
theorem IsLeftLoadedWithMean.of_l2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ}
    {m : ℕ} (hX_int : Integrable (fun ω ↦ (X ω : ℝ)) P) (hm : ∫ ω, (X ω : ℝ) ∂P = (m : ℝ))
    (hl2 : IsLeftLoadedL2 P X m) :
    IsLeftLoadedWithMean P X m :=
  ⟨hX_int, hm, Or.inr hl2⟩

/-- Extract integrability of `(X : Ω → ℝ)` from `IsLeftLoadedWithMean P X m`. -/
theorem IsLeftLoadedWithMean.integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {m : ℕ} (h : IsLeftLoadedWithMean P X m) :
    Integrable (fun ω ↦ (X ω : ℝ)) P :=
  h.1

/-- Extract the expectation identity `∫ ω, (X ω : ℝ) ∂P = m` from `IsLeftLoadedWithMean P X m`. -/
theorem IsLeftLoadedWithMean.integral_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {m : ℕ} (h : IsLeftLoadedWithMean P X m) :
    ∫ ω, (X ω : ℝ) ∂P = (m : ℝ) :=
  h.2.1

private theorem aemeasurable_of_integrable_natCast {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} (hX_int : Integrable (fun ω ↦ (X ω : ℝ)) P) :
    AEMeasurable X P :=
  (MeasurableEmbedding.natCast (α := ℝ)).aemeasurable_comp_iff.mp
    hX_int.aestronglyMeasurable.aemeasurable

/-- An integrable `ℕ`-valued random variable (in particular one satisfying `IsLeftLoadedWithMean`)
is `P`-almost-everywhere measurable. -/
theorem IsLeftLoadedWithMean.aemeasurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {m : ℕ} (h : IsLeftLoadedWithMean P X m) :
    AEMeasurable X P :=
  aemeasurable_of_integrable_natCast h.1

/-- `IsLeftLoadedWithMean` is invariant under equality in law (`HasLaw`). -/
theorem isLeftLoadedWithMean_iff_of_hasLaw {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {X : Ω → ℕ} {X' : Ω' → ℕ} {μ : Measure ℕ} {m : ℕ}
    (hX : HasLaw X μ P) (hX' : HasLaw X' μ P') :
    IsLeftLoadedWithMean P X m ↔ IsLeftLoadedWithMean P' X' m := by
  have hint : Integrable (fun ω ↦ (X ω : ℝ)) P ↔ Integrable (fun ω' ↦ (X' ω' : ℝ)) P' := by
    have h1 : Integrable (fun n : ℕ ↦ (n : ℝ)) (P.map X) ↔
        Integrable (fun ω ↦ (X ω : ℝ)) P :=
      integrable_map_measure (Measurable.of_discrete.aestronglyMeasurable) hX.aemeasurable
    have h2 : Integrable (fun n : ℕ ↦ (n : ℝ)) (P'.map X') ↔
        Integrable (fun ω' ↦ (X' ω' : ℝ)) P' :=
      integrable_map_measure (Measurable.of_discrete.aestronglyMeasurable) hX'.aemeasurable
    rw [← h1, hX.map_eq, ← hX'.map_eq, h2]
  have hexp : ∫ ω, (X ω : ℝ) ∂P = ∫ ω', (X' ω' : ℝ) ∂P' := by
    have h1 := hX.integral_comp (f := fun n : ℕ ↦ (n : ℝ))
      (Measurable.of_discrete.aestronglyMeasurable)
    have h2 := hX'.integral_comp (f := fun n : ℕ ↦ (n : ℝ))
      (Measurable.of_discrete.aestronglyMeasurable)
    exact h1.trans h2.symm
  simp only [isLeftLoadedWithMean_iff, hint, hexp, isLeftLoadedL1_iff_of_hasLaw hX hX',
    isLeftLoadedL2_iff_of_hasLaw hX hX']

/-- Characterization of `IsLeftLoadedWithMean P X m` in terms of the law `μ` on `ℕ`. -/
theorem isLeftLoadedWithMean_id_iff_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {μ : Measure ℕ} {m : ℕ} (hX : HasLaw X μ P) :
    IsLeftLoadedWithMean μ id m ↔ IsLeftLoadedWithMean P X m :=
  isLeftLoadedWithMean_iff_of_hasLaw HasLaw.id hX

/-! ### 3. Tail-sum expectation identity and left-loadedness implications -/

private theorem hasSum_measureReal_singleton_of_subset {μ : Measure ℕ} [IsFiniteMeasure μ]
    (s : Set ℕ) [DecidablePred (· ∈ s)] :
    HasSum (fun n : ℕ ↦ if n ∈ s then μ.real {n} else 0) (μ.real s) := by
  have hint : Integrable (s.indicator fun _ : ℕ ↦ (1 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (Set.Countable.measurableSet (Set.to_countable s))
  have hsum : Summable (fun n : ℕ ↦ if n ∈ s then μ.real {n} else 0) := by
    refine summable_of_sum_le (c := μ.real Set.univ) (fun n ↦ by split_ifs <;> positivity)
      (fun u ↦ ?_)
    calc
      ∑ n ∈ u, (if n ∈ s then μ.real {n} else 0)
        ≤ ∑ n ∈ u, μ.real {n} := Finset.sum_le_sum fun n _ ↦ by
            split_ifs <;> [exact le_rfl; exact measureReal_nonneg]
      _ = μ.real ↑u := sum_measureReal_singleton u
      _ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
  have hval : ∫ n, s.indicator (fun _ : ℕ ↦ (1 : ℝ)) n ∂μ = μ.real s := by
    rw [integral_indicator (Set.Countable.measurableSet (Set.to_countable s)), setIntegral_const,
      smul_eq_mul, mul_one]
  have htsum := integral_countable hint
  rw [hval] at htsum
  have hcongr : (fun n : ℕ ↦ if n ∈ s then μ.real {n} else 0) =
      (fun n : ℕ ↦ μ.real {n} • s.indicator (fun _ : ℕ ↦ (1 : ℝ)) n) := by
    ext n
    by_cases hn : n ∈ s <;> simp [hn]
  have hsum' : Summable (fun n : ℕ ↦ μ.real {n} • s.indicator (fun _ : ℕ ↦ (1 : ℝ)) n) :=
    hcongr ▸ hsum
  rw [hcongr, htsum]
  exact hsum'.hasSum

private theorem measureReal_Ici_eq_tsum {μ : Measure ℕ} [IsFiniteMeasure μ] (k : ℕ) :
    μ.real (Set.Ici k) = ∑' n : ℕ, (if k ≤ n then μ.real {n} else 0) :=
  (hasSum_measureReal_singleton_of_subset (Set.Ici k)).tsum_eq.symm

private theorem hasSum_row_tailIndicator {μ : Measure ℕ} (n : ℕ) :
    HasSum (fun i : ℕ ↦ if i + 1 ≤ n then μ.real {n} else 0) (μ.real {n} * (n : ℝ)) := by
  have hsupp : ∀ i ∉ Finset.range n, (if i + 1 ≤ n then μ.real {n} else 0) = 0 := fun i hi ↦ by
    simp only [Finset.mem_range, not_lt] at hi
    exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (by omega)
  have hval : ∑ i ∈ Finset.range n, (if i + 1 ≤ n then μ.real {n} else 0) =
      μ.real {n} * (n : ℝ) := by
    have hcongr : ∀ i ∈ Finset.range n,
        (if i + 1 ≤ n then μ.real {n} else 0) = μ.real {n} := fun i hi ↦ by
      simp only [Finset.mem_range] at hi
      exact ite_eq_left_iff.mpr fun hle ↦ absurd (by omega : i + 1 ≤ n) hle
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  rw [← hval]
  exact hasSum_sum_of_ne_finset_zero hsupp

private theorem summable_tailIndicator_prod {μ : Measure ℕ}
    (h_int : Integrable (fun n : ℕ ↦ (n : ℝ)) μ) :
    Summable (fun p : ℕ × ℕ ↦ if p.1 + 1 ≤ p.2 then μ.real {p.2} else 0) := by
  have hf_nn : ∀ p : ℕ × ℕ, 0 ≤ (if p.1 + 1 ≤ p.2 then μ.real {p.2} else 0) := fun p ↦ by
    split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
  have hf_swap : Summable (fun p : ℕ × ℕ ↦ if p.2 + 1 ≤ p.1 then μ.real {p.1} else 0) := by
    rw [summable_prod_of_nonneg (fun p ↦ hf_nn (p.2, p.1))]
    refine ⟨fun n ↦ (hasSum_row_tailIndicator n).summable, ?_⟩
    have hrow_eq : (fun n : ℕ ↦ ∑' i : ℕ, (if i + 1 ≤ n then μ.real {n} else 0)) =
        (fun n : ℕ ↦ μ.real {n} * (n : ℝ)) :=
      funext fun n ↦ (hasSum_row_tailIndicator n).tsum_eq
    rw [hrow_eq]
    refine summable_of_sum_le (c := ∫ n, (n : ℝ) ∂μ)
      (fun n ↦ mul_nonneg measureReal_nonneg (Nat.cast_nonneg n)) (fun u ↦ ?_)
    have hfin : ∑ n ∈ u, μ.real {n} * (n : ℝ) = ∫ n in ↑u, (n : ℝ) ∂μ := by
      rw [setIntegral_finset u h_int.integrableOn]
      rfl
    rw [hfin]
    exact setIntegral_le_integral h_int (ae_of_all _ fun n ↦ Nat.cast_nonneg n)
  exact (Equiv.prodComm ℕ ℕ).summable_iff.mp hf_swap

private theorem summable_measureReal_Ici_of_integrable {μ : Measure ℕ} [IsFiniteMeasure μ]
    (h_int : Integrable (fun n : ℕ ↦ (n : ℝ)) μ) :
    Summable (fun i : ℕ ↦ μ.real (Set.Ici (i + 1))) := by
  have hf_nn : ∀ p : ℕ × ℕ, 0 ≤ (if p.1 + 1 ≤ p.2 then μ.real {p.2} else 0) := fun p ↦ by
    split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
  have h1 := (summable_prod_of_nonneg hf_nn).mp (summable_tailIndicator_prod h_int)
  exact h1.2.congr fun i ↦ (measureReal_Ici_eq_tsum (i + 1)).symm

private theorem integral_natCast_eq_tsum_measureReal_Ici {μ : Measure ℕ} [IsFiniteMeasure μ]
    (h_int : Integrable (fun n : ℕ ↦ (n : ℝ)) μ) :
    ∫ n, (n : ℝ) ∂μ = ∑' i : ℕ, μ.real (Set.Ici (i + 1)) := by
  let g : ℕ → ℕ → ℝ := fun i n ↦ if i + 1 ≤ n then μ.real {n} else 0
  have hunc : Summable (Function.uncurry g) := summable_tailIndicator_prod h_int
  rw [integral_countable h_int]
  calc
    ∑' n : ℕ, μ.real {n} • (n : ℝ)
      = ∑' n : ℕ, ∑' i : ℕ, g i n := tsum_congr fun n ↦ by
          rw [smul_eq_mul, ← (hasSum_row_tailIndicator n).tsum_eq]
    _ = ∑' i : ℕ, ∑' n : ℕ, g i n := hunc.tsum_comm
    _ = ∑' i : ℕ, μ.real (Set.Ici (i + 1)) :=
        tsum_congr fun i ↦ (measureReal_Ici_eq_tsum (i + 1)).symm

/-- For an integrable `ℕ`-valued random variable `X`, the shifted upper-tail probabilities
`j ↦ P(2m + 1 + j ≤ X)` are summable. -/
theorem summable_measureReal_two_mul_add_one_add_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ}
    (hX_int : Integrable (fun ω ↦ (X ω : ℝ)) P) (m : ℕ) :
    Summable (fun j : ℕ ↦ P.real {ω | 2 * m + 1 + j ≤ X ω}) := by
  have hX : AEMeasurable X P := aemeasurable_of_integrable_natCast hX_int
  have hlaw : HasLaw X (P.map X) P := hasLaw_map hX
  have : IsProbabilityMeasure (P.map X) := hlaw.isProbabilityMeasure_iff.mp inferInstance
  have hmap_int : Integrable (fun n : ℕ ↦ (n : ℝ)) (P.map X) :=
    (integrable_map_measure (Measurable.of_discrete.aestronglyMeasurable) hX).mpr hX_int
  have hbase := summable_measureReal_Ici_of_integrable hmap_int
  have hshift : Summable (fun j : ℕ ↦ (P.map X).real (Set.Ici ((j + 2 * m) + 1))) :=
    (summable_nat_add_iff (2 * m)).mpr hbase
  refine hshift.congr fun j ↦ ?_
  have hm : MeasurableSet {n : ℕ | 2 * m + 1 + j ≤ n} := measurableSet_Ici
  have heq : (j + 2 * m) + 1 = 2 * m + 1 + j := by omega
  rw [heq]
  exact (hlaw.measureReal_eq hm).symm

/-- Subtype-indexed summability of `i ↦ P(m + i ≤ X)` over `{i : ℕ // m + 1 ≤ i}` for an
integrable `ℕ`-valued random variable `X`. -/
theorem summable_measureReal_ge_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hX_int : Integrable (fun ω ↦ (X ω : ℝ)) P) (m : ℕ) :
    Summable (fun i : {i : ℕ // m + 1 ≤ i} ↦ P.real {ω | m + i.1 ≤ X ω}) := by
  let e : ℕ ≃ {i : ℕ // m + 1 ≤ i} :=
    { toFun := fun j ↦ ⟨m + 1 + j, by omega⟩
      invFun := fun i ↦ i.1 - (m + 1)
      left_inv := fun j ↦ by simp
      right_inv := fun i ↦ Subtype.ext (by dsimp; omega) }
  rw [← e.summable_iff]
  refine (summable_measureReal_two_mul_add_one_add_le hX_int m).congr fun j ↦ ?_
  dsimp [e]
  have heq : 2 * m + 1 + j = m + (m + 1 + j) := by omega
  rw [heq]

/-- Shifted `ℕ`-indexed tail-balance sum identity: for an integrable `ℕ`-valued random variable `X`
with `E[X] = m`, `∑_{i=1}^m α_i = ∑'_{j=0}^∞ P(X ≥ 2m + 1 + j)`. -/
theorem sum_tailBalanceTerm_eq_tsum_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hX_int : Integrable (fun ω ↦ (X ω : ℝ)) P)
    {m : ℕ} (hm : ∫ ω, (X ω : ℝ) ∂P = (m : ℝ)) :
    ∑ i ∈ Finset.Icc 1 m, tailBalanceTerm P X m i =
      ∑' j : ℕ, P.real {ω | 2 * m + 1 + j ≤ X ω} := by
  have hX : AEMeasurable X P := aemeasurable_of_integrable_natCast hX_int
  have hlaw : HasLaw X (P.map X) P := hasLaw_map hX
  have : IsProbabilityMeasure (P.map X) := hlaw.isProbabilityMeasure_iff.mp inferInstance
  have hmap_int : Integrable (fun n : ℕ ↦ (n : ℝ)) (P.map X) :=
    (integrable_map_measure (Measurable.of_discrete.aestronglyMeasurable) hX).mpr hX_int
  have hmap_exp : ∫ n, (n : ℝ) ∂(P.map X) = (m : ℝ) := by
    have h1 := hlaw.integral_comp (f := fun n : ℕ ↦ (n : ℝ))
      (Measurable.of_discrete.aestronglyMeasurable)
    exact h1.symm.trans hm
  have htsum := integral_natCast_eq_tsum_measureReal_Ici hmap_int
  rw [hmap_exp] at htsum
  have hsum_all := summable_measureReal_Ici_of_integrable hmap_int
  have hsplit := hsum_all.sum_add_tsum_nat_add (2 * m)
  rw [← htsum] at hsplit
  have htail_eq : ∀ k : ℕ, (P.map X).real (Set.Ici k) = P.real {ω | k ≤ X ω} := fun k ↦
    (hlaw.measureReal_eq (measurableSet_Ici : MeasurableSet {n : ℕ | k ≤ n})).symm
  have hrange_split :
      ∑ k ∈ Finset.range (2 * m), (P.map X).real (Set.Ici (k + 1)) =
        (∑ i ∈ Finset.Icc 1 m, P.real {ω | m - i + 1 ≤ X ω}) +
          ∑ i ∈ Finset.Icc 1 m, P.real {ω | m + i ≤ X ω} := by
    have hr2m : 2 * m = m + m := Nat.two_mul m
    rw [hr2m, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_bij (fun k _ ↦ m - k) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_range] at hk
        simp only [Finset.mem_Icc]; omega
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_range] at hk₁ hk₂; omega
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        exact ⟨m - i, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk
        simp only [Finset.mem_range] at hk
        rw [htail_eq]
        have hk_eq : k + 1 = m - (m - k) + 1 := by omega
        -- wait: m - (m - k) = k, so k + 1 = k + 1! Wait: for i = m - k, m - i + 1 = k + 1!
        have hk_eq' : k + 1 = m - (m - k) + 1 := by omega
        rw [hk_eq']
    · refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_range] at hk
        simp only [Finset.mem_Icc]; omega
      · intro k₁ _ k₂ _ heq; omega
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _
        rw [htail_eq]
        have hk_eq : m + k + 1 = m + (k + 1) := by omega
        rw [hk_eq]
  have hcompl_sum :
      ∑ i ∈ Finset.Icc 1 m, P.real {ω | X ω ≤ m - i} =
        (m : ℝ) - ∑ i ∈ Finset.Icc 1 m, P.real {ω | m - i + 1 ≤ X ω} := by
    have hterm : ∀ i ∈ Finset.Icc 1 m,
        P.real {ω | X ω ≤ m - i} = 1 - P.real {ω | m - i + 1 ≤ X ω} := fun i _ ↦ by
      have hcompl : {ω | X ω ≤ m - i} = {ω | m - i + 1 ≤ X ω}ᶜ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]; omega
      have hnull : NullMeasurableSet {ω | m - i + 1 ≤ X ω} P :=
        hX.nullMeasurableSet_preimage measurableSet_Ici
      rw [hcompl, probReal_compl_eq_one_sub₀ hnull]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
    have hcard : m + 1 - 1 = m := by omega
    rw [hcard, nsmul_eq_mul, mul_one]
  have htsum_shift :
      ∑' j : ℕ, (P.map X).real (Set.Ici (j + 2 * m + 1)) =
        ∑' j : ℕ, P.real {ω | 2 * m + 1 + j ≤ X ω} := by
    refine tsum_congr fun j ↦ ?_
    rw [htail_eq]
    have hj : j + 2 * m + 1 = 2 * m + 1 + j := by omega
    rw [hj]
  have lhs_eq :
      ∑ i ∈ Finset.Icc 1 m, tailBalanceTerm P X m i =
        (∑ i ∈ Finset.Icc 1 m, P.real {ω | X ω ≤ m - i}) -
          ∑ i ∈ Finset.Icc 1 m, P.real {ω | m + i ≤ X ω} := by
    simp only [tailBalanceTerm_def, Finset.sum_sub_distrib]
  linarith [hsplit, hrange_split, hcompl_sum, htsum_shift]

/-- Tail-balance series identity: for an `ℕ`-valued random variable `X` with integer expectation
`m`, `∑_{i=1}^m (P(X ≤ m - i) - P(X ≥ m + i)) = ∑'_{i ≥ m + 1} P(X ≥ m + i)`. -/
theorem sum_tailBalanceTerm_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hX_int : Integrable (fun ω ↦ (X ω : ℝ)) P)
    {m : ℕ} (hm : ∫ ω, (X ω : ℝ) ∂P = (m : ℝ)) :
    ∑ i ∈ Finset.Icc 1 m, (P.real {ω | X ω ≤ m - i} - P.real {ω | m + i ≤ X ω}) =
      ∑' i : {i : ℕ // m + 1 ≤ i}, P.real {ω | m + i.1 ≤ X ω} := by
  have h1 := sum_tailBalanceTerm_eq_tsum_nat hX_int hm
  simp only [tailBalanceTerm_def] at h1
  rw [h1]
  let e : ℕ ≃ {i : ℕ // m + 1 ≤ i} :=
    { toFun := fun j ↦ ⟨m + 1 + j, by omega⟩
      invFun := fun i ↦ i.1 - (m + 1)
      left_inv := fun j ↦ by simp
      right_inv := fun i ↦ Subtype.ext (by dsimp; omega) }
  rw [← e.tsum_eq]
  refine tsum_congr fun j ↦ ?_
  dsimp [e]
  have hj : 2 * m + 1 + j = m + (m + 1 + j) := by omega
  rw [hj]

/-- Non-negativity of the full tail-balance sum `∑_{i=1}^m (P(X ≤ m - i) - P(X ≥ m + i))` when
`E[X] = m`. -/
theorem sum_tailBalanceTerm_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hX_int : Integrable (fun ω ↦ (X ω : ℝ)) P)
    {m : ℕ} (hm : ∫ ω, (X ω : ℝ) ∂P = (m : ℝ)) :
    0 ≤ ∑ i ∈ Finset.Icc 1 m, (P.real {ω | X ω ≤ m - i} - P.real {ω | m + i ≤ X ω}) := by
  rw [sum_tailBalanceTerm_eq_tsum hX_int hm]
  exact tsum_nonneg fun _ ↦ measureReal_nonneg

/-- Folded `tailBalanceTerm` non-negativity of `∑_{i=1}^m α_i` when `E[X] = m`. -/
theorem sum_tailBalanceTerm_nonneg' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hX_int : Integrable (fun ω ↦ (X ω : ℝ)) P)
    {m : ℕ} (hm : ∫ ω, (X ω : ℝ) ∂P = (m : ℝ)) :
    0 ≤ ∑ i ∈ Finset.Icc 1 m, tailBalanceTerm P X m i := by
  simpa only [tailBalanceTerm_def] using sum_tailBalanceTerm_nonneg hX_int hm

/-- Strict positivity of `∑_{i=1}^m α_i` whenever `E[X] = m` and `0 < P(2m + 1 ≤ X)`. -/
theorem sum_tailBalanceTerm_pos_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hX_int : Integrable (fun ω ↦ (X ω : ℝ)) P)
    {m : ℕ} (hm : ∫ ω, (X ω : ℝ) ∂P = (m : ℝ)) (hpos : 0 < P.real {ω | 2 * m + 1 ≤ X ω}) :
    0 < ∑ i ∈ Finset.Icc 1 m, tailBalanceTerm P X m i := by
  rw [sum_tailBalanceTerm_eq_tsum_nat hX_int hm]
  have hsum := summable_measureReal_two_mul_add_one_add_le hX_int m
  have hle : P.real {ω | 2 * m + 1 + 0 ≤ X ω} ≤
      ∑' j : ℕ, P.real {ω | 2 * m + 1 + j ≤ X ω} :=
    hsum.le_tsum 0 (fun _ _ ↦ measureReal_nonneg)
  simpa only [add_zero] using lt_of_lt_of_le hpos hle

/-- Sign-change left-loadedness (`IsLeftLoadedL1`) implies partial-sum left-loadedness
(`IsLeftLoadedL2`) for any integrable `ℕ`-valued random variable with mean `m`. -/
theorem isLeftLoadedL2_of_isLeftLoadedL1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hX_int : Integrable (fun ω ↦ (X ω : ℝ)) P)
    {m : ℕ} (hm : ∫ ω, (X ω : ℝ) ∂P = (m : ℝ)) (hL1 : IsLeftLoadedL1 P X m) :
    IsLeftLoadedL2 P X m := by
  rcases hL1 with ⟨l, hl_mem, hpos, hneg⟩
  rw [Finset.mem_Icc] at hl_mem
  intro k hk_mem
  rw [Finset.mem_Icc] at hk_mem
  by_cases hkl : k ≤ l
  · refine Finset.sum_nonneg fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    exact hpos i (Finset.mem_Icc.mpr ⟨hi.1, hi.2.trans (hkl.trans hl_mem.2)⟩) (hi.2.trans hkl)
  · have hsplit : Finset.Icc 1 m = Finset.Icc 1 k ∪ Finset.Icc (k + 1) m := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) m) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_Icc] at hi1 hi2; omega
    have hsum_split : ∑ i ∈ Finset.Icc 1 m, tailBalanceTerm P X m i =
        (∑ i ∈ Finset.Icc 1 k, tailBalanceTerm P X m i) +
          ∑ i ∈ Finset.Icc (k + 1) m, tailBalanceTerm P X m i := by
      rw [hsplit, Finset.sum_union hdisj]
    have htail_nonpos : ∑ i ∈ Finset.Icc (k + 1) m, tailBalanceTerm P X m i ≤ 0 := by
      refine Finset.sum_nonpos fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      exact hneg i (Finset.mem_Icc.mpr ⟨by omega, hi.2⟩) (by omega)
    have htotal := sum_tailBalanceTerm_nonneg' hX_int hm
    linarith

/-! ### 4. U-shaped sequences and reusable ratio sign-change criterion -/

/-- A real sequence `a` on `Finset.Icc 1 m` is U-shaped if there exists a turning point
`l ∈ Finset.Icc 1 m` such that `a` is non-increasing on `1, …, l` and non-decreasing on
`l, …, m`. -/
def IsUShaped (m : ℕ) (a : ℕ → ℝ) : Prop :=
  ∃ l ∈ Finset.Icc 1 m,
    (∀ i j, 1 ≤ i → i ≤ j → j ≤ l → a j ≤ a i) ∧
      (∀ i j, l ≤ i → i ≤ j → j ≤ m → a i ≤ a j)

/-- Unfolding characterization of `IsUShaped`. -/
@[simp, grind =]
theorem isUShaped_iff {m : ℕ} {a : ℕ → ℝ} :
    IsUShaped m a ↔
      ∃ l ∈ Finset.Icc 1 m,
        (∀ i j, 1 ≤ i → i ≤ j → j ≤ l → a j ≤ a i) ∧
          (∀ i j, l ≤ i → i ≤ j → j ≤ m → a i ≤ a j) :=
  Iff.rfl

private theorem quad_mono {i j : ℕ} (hij : i ≤ j) :
    (i : ℝ) ^ 2 + (i : ℝ) ≤ (j : ℝ) ^ 2 + (j : ℝ) := by
  have hcast : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  nlinarith

private theorem step_antitone_on {a : ℕ → ℝ} {b : ℕ}
    (hstep : ∀ k, 1 ≤ k → k + 1 ≤ b → a (k + 1) ≤ a k) :
    ∀ i j, 1 ≤ i → i ≤ j → j ≤ b → a j ≤ a i := by
  intro i j hi1 hij hjb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep_d : a (i + d + 1) ≤ a (i + d) := hstep (i + d) (by omega) (by omega)
    have hstep_d' : a (i + (d + 1)) ≤ a (i + d) := by simpa [Nat.add_assoc] using hstep_d
    exact hstep_d'.trans (ih (by omega) (by omega))

private theorem step_monotone_on {a : ℕ → ℝ} {l m : ℕ}
    (hstep : ∀ k, l ≤ k → k + 1 ≤ m → a k ≤ a (k + 1)) :
    ∀ i j, l ≤ i → i ≤ j → j ≤ m → a i ≤ a j := by
  intro i j hli hij hjm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep_d : a (i + d) ≤ a (i + d + 1) := hstep (i + d) (by omega) (by omega)
    have hstep_d' : a (i + d) ≤ a (i + (d + 1)) := by simpa [Nat.add_assoc] using hstep_d
    exact (ih (by omega) (by omega)).trans hstep_d'

/-- Any sequence `β : ℕ → ℝ` whose adjacent comparison `β i ≤ β (i + 1)` on `1 ≤ i < m` is
governed by a threshold `T ≤ i^2 + i` is U-shaped on `Finset.Icc 1 m`. -/
theorem isUShaped_of_quadratic_threshold {m : ℕ} (hm : 1 ≤ m) {β : ℕ → ℝ} {T : ℝ}
    (hratio : ∀ i, 1 ≤ i → i + 1 ≤ m → (β i ≤ β (i + 1) ↔ T ≤ (i : ℝ) ^ 2 + (i : ℝ))) :
    IsUShaped m β := by
  classical
  let S : Finset ℕ := (Finset.Icc 1 m).filter (fun i : ℕ ↦ T ≤ (i : ℝ) ^ 2 + (i : ℝ))
  by_cases hS : S.Nonempty
  · refine ⟨S.min' hS, Finset.mem_of_mem_filter _ (Finset.min'_mem S hS), ?_, ?_⟩
    · refine step_antitone_on fun k hk1 hkl ↦ ?_
      have hmin_mem := Finset.mem_Icc.mp (Finset.mem_of_mem_filter _ (Finset.min'_mem S hS))
      have hk_mem : k ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hk1, by omega⟩
      have hk_not : ¬ T ≤ (k : ℝ) ^ 2 + (k : ℝ) := by
        intro hT
        have hmemS : k ∈ S := Finset.mem_filter.mpr ⟨hk_mem, hT⟩
        exact absurd (Finset.min'_le S k hmemS) (by omega)
      have hnot_le : ¬ β k ≤ β (k + 1) := by
        rw [hratio k hk1 (by omega)]
        exact hk_not
      exact le_of_not_ge hnot_le
    · refine step_monotone_on fun k hlk hkm ↦ ?_
      have hmin_S := Finset.min'_mem S hS
      have hmin_T : T ≤ ((S.min' hS : ℕ) : ℝ) ^ 2 + ((S.min' hS : ℕ) : ℝ) :=
        (Finset.mem_filter.mp hmin_S).2
      have hk1 : 1 ≤ k := by
        have hmin_mem := Finset.mem_Icc.mp (Finset.mem_of_mem_filter _ hmin_S)
        omega
      exact (hratio k hk1 hkm).mpr (hmin_T.trans (quad_mono hlk))
  · refine ⟨m, Finset.mem_Icc.mpr ⟨hm, le_rfl⟩, ?_, ?_⟩
    · refine step_antitone_on fun k hk1 hkm ↦ ?_
      have hk_mem : k ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hk1, by omega⟩
      have hk_not : ¬ T ≤ (k : ℝ) ^ 2 + (k : ℝ) := fun hT ↦
        hS ⟨k, Finset.mem_filter.mpr ⟨hk_mem, hT⟩⟩
      exact le_of_not_ge fun hle ↦ hk_not ((hratio k hk1 hkm).mp hle)
    · intro i j hmi hij hjm
      have hij_eq : i = j := by omega
      rw [hij_eq]

private theorem upward_closed_one_le_of_quadratic_threshold {m : ℕ} {β : ℕ → ℝ} {T : ℝ}
    (hβ1 : β 1 < 1)
    (hratio : ∀ i, 1 ≤ i → i + 1 ≤ m → (β i ≤ β (i + 1) ↔ T ≤ (i : ℝ) ^ 2 + (i : ℝ))) :
    ∀ i j, 1 ≤ i → i ≤ j → j ≤ m → 1 ≤ β i → 1 ≤ β j := by
  intro i j hi1 hij hjm h1i
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simpa using h1i
  | succ d ih =>
    have h1_id : 1 ≤ β (i + d) := ih (by omega) (by omega)
    suffices hT : T ≤ ((i + d : ℕ) : ℝ) ^ 2 + ((i + d : ℕ) : ℝ) by
      have hle : β (i + d) ≤ β (i + d + 1) := (hratio (i + d) (by omega) (by omega)).mpr hT
      simpa [Nat.add_assoc] using h1_id.trans hle
    by_contra hnotT
    have hant : ∀ k, 1 ≤ k → k + 1 ≤ i + d → β (k + 1) ≤ β k := by
      intro k hk1 hk_le
      have hkT : ¬ T ≤ (k : ℝ) ^ 2 + (k : ℝ) := fun hTk ↦
        hnotT (hTk.trans (quad_mono (by omega : k ≤ i + d)))
      exact le_of_not_ge fun hle ↦ hkT ((hratio k hk1 (by omega)).mp hle)
    have hle1 : β (i + d) ≤ β 1 :=
      step_antitone_on hant 1 (i + d) le_rfl (by omega) le_rfl
    linarith

/-- Reusable U-shaped ratio sign-change criterion: for an integrable `ℕ`-valued random variable `X`
with positive integer mean `m`, positive tail `P(X ≥ 2m + 1) > 0`, positive lower probabilities
`P(X = m - i) > 0` for `1 ≤ i ≤ m`, and (when `2 ≤ m`) `P(X = m + 1) < P(X = m - 1)` together with
a threshold `T` governing adjacent PMF ratios `P(X = m + i) / P(X = m - i)` via `T ≤ i^2 + i`,
all three properties hold simultaneously:
`P(X ≥ m + 1) < P(X ≤ m - 1)`, `IsLeftLoadedL1 P X m`, and `IsLeftLoadedL2 P X m`. -/
theorem tailBalanceTerm_one_pos_and_isLeftLoadedL1_of_uShaped_ratio
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ}
    {m : ℕ} (hm1 : 1 ≤ m) (hX_int : Integrable (fun ω ↦ (X ω : ℝ)) P)
    (hm : ∫ ω, (X ω : ℝ) ∂P = (m : ℝ))
    (hpos_tail : 0 < P.real {ω | 2 * m + 1 ≤ X ω})
    (hpmf_pos : ∀ i ∈ Finset.Icc 1 m, 0 < P.real {ω | X ω = m - i})
    (h2 : 2 ≤ m →
      P.real {ω | X ω = m + 1} < P.real {ω | X ω = m - 1} ∧
        ∃ T : ℝ, ∀ i, 1 ≤ i → i + 1 ≤ m →
          (P.real {ω | X ω = m + i} / P.real {ω | X ω = m - i} ≤
              P.real {ω | X ω = m + (i + 1)} / P.real {ω | X ω = m - (i + 1)} ↔
            T ≤ (i : ℝ) ^ 2 + (i : ℝ))) :
    P.real {ω | m + 1 ≤ X ω} < P.real {ω | X ω ≤ m - 1} ∧
      IsLeftLoadedL1 P X m ∧ IsLeftLoadedL2 P X m := by
  classical
  have hsum_pos : 0 < ∑ i ∈ Finset.Icc 1 m, tailBalanceTerm P X m i :=
    sum_tailBalanceTerm_pos_of_pos hX_int hm hpos_tail
  suffices hmain : 0 < tailBalanceTerm P X m 1 ∧ IsLeftLoadedL1 P X m by
    refine ⟨?_, hmain.2, isLeftLoadedL2_of_isLeftLoadedL1 hX_int hm hmain.2⟩
    have h1 := hmain.1
    simp only [tailBalanceTerm_def] at h1
    linarith
  rcases eq_or_lt_of_le hm1 with rfl | hm2_lt
  · simp only [Finset.Icc_self, Finset.sum_singleton] at hsum_pos
    refine ⟨hsum_pos, 1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, ?_, ?_⟩
    · intro i hi _
      rw [Finset.mem_Icc] at hi
      have hi1 : i = 1 := by omega
      rw [hi1]; exact hsum_pos.le
    · intro i hi hli
      rw [Finset.mem_Icc] at hi
      omega
  · have hm2 : 2 ≤ m := hm2_lt
    obtain ⟨hpmf1, T, hratio⟩ := h2 hm2
    have hX_ae : AEMeasurable X P := aemeasurable_of_integrable_natCast hX_int
    let β : ℕ → ℝ := fun i ↦ P.real {ω | X ω = m + i} / P.real {ω | X ω = m - i}
    have hβ1 : β 1 < 1 := by
      have hp1 : 0 < P.real {ω | X ω = m - 1} :=
        hpmf_pos 1 (Finset.mem_Icc.mpr ⟨le_rfl, hm1⟩)
      exact (div_lt_one hp1).mpr hpmf1
    have hup := upward_closed_one_le_of_quadratic_threshold (m := m) (β := β) hβ1 hratio
    have hstep_neg : ∀ i, 1 ≤ i → i + 1 ≤ m → β i < 1 →
        tailBalanceTerm P X m (i + 1) < tailBalanceTerm P X m i := by
      intro i hi1 him hβi
      have hpi : 0 < P.real {ω | X ω = m - i} :=
        hpmf_pos i (Finset.mem_Icc.mpr ⟨hi1, by omega⟩)
      have hlt : P.real {ω | X ω = m + i} < P.real {ω | X ω = m - i} :=
        (div_lt_one hpi).mp hβi
      have hrec := tailBalanceTerm_succ hX_ae him
      linarith
    have hstep_pos : ∀ i, 1 ≤ i → i + 1 ≤ m → 1 ≤ β i →
        tailBalanceTerm P X m i ≤ tailBalanceTerm P X m (i + 1) := by
      intro i hi1 him hβi
      have hpi : 0 < P.real {ω | X ω = m - i} :=
        hpmf_pos i (Finset.mem_Icc.mpr ⟨hi1, by omega⟩)
      have hle : P.real {ω | X ω = m - i} ≤ P.real {ω | X ω = m + i} :=
        (one_le_div hpi).mp hβi
      have hrec := tailBalanceTerm_succ hX_ae him
      linarith
    let U : Finset ℕ := (Finset.Icc 1 (m - 1)).filter (fun i : ℕ ↦ 1 ≤ β i)
    by_cases hU : U.Nonempty
    · let r := U.min' hU
      have hr_mem : r ∈ U := Finset.min'_mem U hU
      have hr_Icc : 1 ≤ r ∧ r ≤ m - 1 := Finset.mem_Icc.mp (Finset.mem_of_mem_filter _ hr_mem)
      have hr_ge1 : 1 ≤ β r := (Finset.mem_filter.mp hr_mem).2
      have hr_gt1 : 1 < r := by
        by_contra hle1
        have hr1 : r = 1 := by omega
        rw [hr1] at hr_ge1
        linarith
      have hα_dec : ∀ i j, 1 ≤ i → i ≤ j → j ≤ r →
          tailBalanceTerm P X m j ≤ tailBalanceTerm P X m i := by
        refine step_antitone_on fun k hk1 hkr ↦ ?_
        have hk_not : ¬ 1 ≤ β k := fun h1k ↦ by
          have hkU : k ∈ U :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, by omega⟩, h1k⟩
          exact absurd (Finset.min'_le U k hkU) (by omega)
        exact (hstep_neg k hk1 (by omega) (lt_of_not_ge hk_not)).le
      have hα_inc : ∀ i j, r ≤ i → i ≤ j → j ≤ m →
          tailBalanceTerm P X m i ≤ tailBalanceTerm P X m j := by
        refine step_monotone_on fun k hrk hkm ↦ ?_
        exact hstep_pos k (by omega) hkm (hup r k hr_Icc.1 hrk (by omega) hr_ge1)
      have hαm_nonpos : tailBalanceTerm P X m m ≤ 0 := by
        have hβm : 1 ≤ β m := hup r m hr_Icc.1 (by omega) le_rfl hr_ge1
        have hpm : 0 < P.real {ω | X ω = m - m} :=
          hpmf_pos m (Finset.mem_Icc.mpr ⟨hm1, le_rfl⟩)
        have hle_eq : P.real {ω | X ω = m - m} ≤ P.real {ω | X ω = m + m} :=
          (one_le_div hpm).mp hβm
        have hlow_eq : {ω | X ω ≤ m - m} = {ω | X ω = m - m} := by
          ext ω; simp only [Set.mem_ofPred_eq]; omega
        have hhigh_sub : {ω | X ω = m + m} ⊆ {ω | m + m ≤ X ω} := by
          intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢; omega
        have hhigh_le : P.real {ω | X ω = m + m} ≤ P.real {ω | m + m ≤ X ω} :=
          measureReal_mono hhigh_sub
        simp only [tailBalanceTerm_def, hlow_eq]
        linarith
      have hα_tail_nonpos : ∀ j, r ≤ j → j ≤ m → tailBalanceTerm P X m j ≤ 0 := fun j hrj hjm ↦
        (hα_inc j m hrj hjm le_rfl).trans hαm_nonpos
      have hα1_pos : 0 < tailBalanceTerm P X m 1 := by
        by_contra hnot_pos
        push Not at hnot_pos
        have hall_nonpos : ∀ i ∈ Finset.Icc 1 m, tailBalanceTerm P X m i ≤ 0 := by
          intro i hi
          rw [Finset.mem_Icc] at hi
          by_cases hir : i ≤ r
          · exact (hα_dec 1 i le_rfl hi.1 hir).trans hnot_pos
          · exact hα_tail_nonpos i (by omega) hi.2
        have hsum_nonpos : ∑ i ∈ Finset.Icc 1 m, tailBalanceTerm P X m i ≤ 0 :=
          Finset.sum_nonpos hall_nonpos
        linarith
      let Pset : Finset ℕ :=
        (Finset.Icc 1 (r - 1)).filter (fun i : ℕ ↦ 0 ≤ tailBalanceTerm P X m i)
      have h1_memP : 1 ∈ Pset :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hα1_pos.le⟩
      have hP_ne : Pset.Nonempty := ⟨1, h1_memP⟩
      let l := Pset.max' hP_ne
      have hl_memP : l ∈ Pset := Finset.max'_mem Pset hP_ne
      have hl_Icc : 1 ≤ l ∧ l ≤ r - 1 := Finset.mem_Icc.mp (Finset.mem_of_mem_filter _ hl_memP)
      have hl_nonneg : 0 ≤ tailBalanceTerm P X m l := (Finset.mem_filter.mp hl_memP).2
      refine ⟨hα1_pos, l, Finset.mem_Icc.mpr ⟨hl_Icc.1, by omega⟩, ?_, ?_⟩
      · intro i hi hil
        rw [Finset.mem_Icc] at hi
        exact hl_nonneg.trans (hα_dec i l hi.1 hil (by omega))
      · intro i hi hli
        rw [Finset.mem_Icc] at hi
        by_cases hir : i ≤ r - 1
        · by_contra hpos_i
          push Not at hpos_i
          have hiP : i ∈ Pset :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi.1, hir⟩, hpos_i.le⟩
          exact absurd (Finset.le_max' Pset i hiP) (by omega)
        · exact hα_tail_nonpos i (by omega) hi.2
    · have hα_dec : ∀ i j, 1 ≤ i → i ≤ j → j ≤ m →
          tailBalanceTerm P X m j ≤ tailBalanceTerm P X m i := by
        refine step_antitone_on fun k hk1 hkm ↦ ?_
        have hk_not : ¬ 1 ≤ β k := fun h1k ↦
          hU ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, by omega⟩, h1k⟩⟩
        exact (hstep_neg k hk1 hkm (lt_of_not_ge hk_not)).le
      have hα1_pos : 0 < tailBalanceTerm P X m 1 := by
        by_contra hnot_pos
        push Not at hnot_pos
        have hsum_nonpos : ∑ i ∈ Finset.Icc 1 m, tailBalanceTerm P X m i ≤ 0 :=
          Finset.sum_nonpos fun i hi ↦ by
            rw [Finset.mem_Icc] at hi
            exact (hα_dec 1 i le_rfl hi.1 hi.2).trans hnot_pos
        linarith
      let Pset : Finset ℕ := (Finset.Icc 1 m).filter (fun i : ℕ ↦ 0 ≤ tailBalanceTerm P X m i)
      have hP_ne : Pset.Nonempty :=
        ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hm1⟩, hα1_pos.le⟩⟩
      let l := Pset.max' hP_ne
      have hl_memP : l ∈ Pset := Finset.max'_mem Pset hP_ne
      have hl_Icc : l ∈ Finset.Icc 1 m := Finset.mem_of_mem_filter _ hl_memP
      have hl_nonneg : 0 ≤ tailBalanceTerm P X m l := (Finset.mem_filter.mp hl_memP).2
      refine ⟨hα1_pos, l, hl_Icc, ?_, ?_⟩
      · intro i hi hil
        rw [Finset.mem_Icc] at hi hl_Icc
        exact hl_nonneg.trans (hα_dec i l hi.1 hil hl_Icc.2)
      · intro i hi hli
        by_contra hpos_i
        push Not at hpos_i
        have hiP : i ∈ Pset := Finset.mem_filter.mpr ⟨hi, hpos_i.le⟩
        exact absurd (Finset.le_max' Pset i hiP) (by omega)

/-! ### 5. General tail comparison theorem -/

private theorem sum_weighted_nonneg_of_antitone_of_l1 {m : ℕ} {Δ α : ℕ → ℝ}
    (hΔ_nonneg : ∀ i ∈ Finset.Icc 1 m, 0 ≤ Δ i)
    (hΔ_anti : ∀ i j, 1 ≤ i → i ≤ j → j ≤ m → Δ j ≤ Δ i)
    (hsum_α : 0 ≤ ∑ i ∈ Finset.Icc 1 m, α i)
    {l : ℕ} (hl : l ∈ Finset.Icc 1 m)
    (hpos : ∀ i ∈ Finset.Icc 1 m, i ≤ l → 0 ≤ α i)
    (hneg : ∀ i ∈ Finset.Icc 1 m, l < i → α i ≤ 0) :
    0 ≤ ∑ i ∈ Finset.Icc 1 m, Δ i * α i := by
  have hpoint : ∀ i ∈ Finset.Icc 1 m, Δ l * α i ≤ Δ i * α i := by
    intro i hi
    have hi_b := Finset.mem_Icc.mp hi
    have hl_b := Finset.mem_Icc.mp hl
    by_cases hil : i ≤ l
    · exact mul_le_mul_of_nonneg_right (hΔ_anti i l hi_b.1 hil hl_b.2) (hpos i hi hil)
    · have hli : l ≤ i := by omega
      exact mul_le_mul_of_nonpos_right (hΔ_anti l i hl_b.1 hli hi_b.2) (hneg i hi (by omega))
  calc
    0 ≤ Δ l * ∑ i ∈ Finset.Icc 1 m, α i := mul_nonneg (hΔ_nonneg l hl) hsum_α
    _ = ∑ i ∈ Finset.Icc 1 m, Δ l * α i := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ Finset.Icc 1 m, Δ i * α i := Finset.sum_le_sum hpoint

private theorem sum_Icc_one_by_parts (m : ℕ) (hm : 1 ≤ m) (Δ α : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 m, Δ i * α i =
      Δ m * (∑ j ∈ Finset.Icc 1 m, α j) +
        ∑ i ∈ Finset.Icc 1 (m - 1), (Δ i - Δ (i + 1)) * (∑ j ∈ Finset.Icc 1 i, α j) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  induction k with
  | zero =>
    have h1 : Finset.Icc 1 (0 + 1 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [h1, Finset.sum_empty, add_zero]
    simp only [zero_add, Finset.Icc_self, Finset.sum_singleton]
  | succ k ih =>
    have hsplit1 : Finset.Icc 1 (k + 1 + 1) =
        Insert.insert (k + 1 + 1) (Finset.Icc 1 (k + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : k + 1 + 1 ∉ Finset.Icc 1 (k + 1) := by simp only [Finset.mem_Icc]; omega
    have hsub1 : k + 1 + 1 - 1 = k + 1 := by omega
    have hsub0 : k + 1 - 1 = k := by omega
    have hsplit2 : Finset.Icc 1 (k + 1) = Insert.insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot2 : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
    have ih' := ih (by omega)
    rw [hsub0] at ih'
    have hsum_lhs : ∑ i ∈ Finset.Icc 1 (k + 1 + 1), Δ i * α i =
        Δ (k + 1 + 1) * α (k + 1 + 1) + ∑ i ∈ Finset.Icc 1 (k + 1), Δ i * α i := by
      rw [hsplit1, Finset.sum_insert hnot1]
    have hsum_α : ∑ j ∈ Finset.Icc 1 (k + 1 + 1), α j =
        α (k + 1 + 1) + ∑ j ∈ Finset.Icc 1 (k + 1), α j := by
      rw [hsplit1, Finset.sum_insert hnot1]
    have hsum_parts :
        ∑ i ∈ Finset.Icc 1 (k + 1), (Δ i - Δ (i + 1)) * (∑ j ∈ Finset.Icc 1 i, α j) =
          (Δ (k + 1) - Δ (k + 1 + 1)) * (∑ j ∈ Finset.Icc 1 (k + 1), α j) +
            ∑ i ∈ Finset.Icc 1 k, (Δ i - Δ (i + 1)) * (∑ j ∈ Finset.Icc 1 i, α j) := by
      conv_lhs => rw [hsplit2]
      rw [Finset.sum_insert hnot2]
    rw [hsum_lhs, ih', hsub1, hsum_α, hsum_parts]
    ring

private theorem sum_weighted_nonneg_of_antitone_of_l2 {m : ℕ} (hm : 1 ≤ m) {Δ α : ℕ → ℝ}
    (hΔ_nonneg : ∀ i ∈ Finset.Icc 1 m, 0 ≤ Δ i)
    (hΔ_anti : ∀ i j, 1 ≤ i → i ≤ j → j ≤ m → Δ j ≤ Δ i)
    (hL2 : ∀ k ∈ Finset.Icc 1 m, 0 ≤ ∑ j ∈ Finset.Icc 1 k, α j) :
    0 ≤ ∑ i ∈ Finset.Icc 1 m, Δ i * α i := by
  rw [sum_Icc_one_by_parts m hm Δ α]
  refine add_nonneg ?_ ?_
  · exact mul_nonneg (hΔ_nonneg m (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩))
      (hL2 m (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩))
  · refine Finset.sum_nonneg fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hdiff : 0 ≤ Δ i - Δ (i + 1) :=
      sub_nonneg.mpr (hΔ_anti i (i + 1) hi.1 (by omega) (by omega))
    exact mul_nonneg hdiff (hL2 i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩))

private theorem measureReal_add_ge_eq_prob_ge_add_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S X : Ω → ℕ}
    (hS : AEMeasurable S P) (hX : AEMeasurable X P) (hindep : IndepFun S X P) (N : ℕ) :
    P.real {ω | N ≤ S ω + X ω} =
      P.real {ω | N ≤ S ω} +
        ∑ i ∈ Finset.range N, P.real {ω | N - i ≤ X ω} * P.real {ω | S ω = i} := by
  have hdisj_top : Disjoint {ω | N ≤ S ω} {ω | S ω < N ∧ N ≤ S ω + X ω} := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    omega
  have hunion_top : {ω | N ≤ S ω + X ω} =
      {ω | N ≤ S ω} ∪ {ω | S ω < N ∧ N ≤ S ω + X ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union]; omega
  have hprod_ae : AEMeasurable (fun ω ↦ (S ω, X ω)) P := hS.prodMk hX
  have hnull_rem : NullMeasurableSet {ω | S ω < N ∧ N ≤ S ω + X ω} P :=
    hprod_ae.nullMeasurableSet_preimage
      (Set.Countable.measurableSet (Set.to_countable {p : ℕ × ℕ | p.1 < N ∧ N ≤ p.1 + p.2}))
  rw [hunion_top, measureReal_union₀ hnull_rem hdisj_top.aedisjoint]
  congr 1
  have hbiUnion : {ω | S ω < N ∧ N ≤ S ω + X ω} =
      ⋃ i ∈ Finset.range N, ({ω | S ω = i} ∩ {ω | N - i ≤ X ω}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff]
    constructor
    · intro ⟨hlt, hge⟩
      exact ⟨S ω, hlt, rfl, by omega⟩
    · rintro ⟨i, hlt, rfl, hge⟩
      exact ⟨hlt, by omega⟩
  have hpair : Set.Pairwise (↑(Finset.range N))
      (AEDisjoint P on fun i ↦ {ω | S ω = i} ∩ {ω | N - i ≤ X ω}) := by
    intro i _ j _ hij
    apply Disjoint.aedisjoint
    rw [Set.disjoint_iff_inter_eq_empty]
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hSi, _⟩, ⟨hSj, _⟩⟩
    exact hij (hSi.symm.trans hSj)
  have hnull_piece : ∀ i ∈ Finset.range N,
      NullMeasurableSet ({ω | S ω = i} ∩ {ω | N - i ≤ X ω}) P := fun i _ ↦
    (hS.nullMeasurableSet_preimage (MeasurableSet.singleton i)).inter
      (hX.nullMeasurableSet_preimage measurableSet_Ici)
  rw [hbiUnion, measureReal_biUnion_finset₀ hpair hnull_piece]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlaw_S : HasLaw S (P.map S) P := hasLaw_map hS
  have hlaw_X : HasLaw X (P.map X) P := hasLaw_map hX
  have hlaw_prod : HasLaw (fun ω ↦ (S ω, X ω)) ((P.map S).prod (P.map X)) P :=
    hindep.hasLaw_prod hlaw_S hlaw_X
  have hm_prod : MeasurableSet {p : ℕ × ℕ | p ∈ ({i} : Set ℕ) ×ˢ Set.Ici (N - i)} :=
    (MeasurableSet.singleton i).prod measurableSet_Ici
  have hpre : {ω | S ω = i} ∩ {ω | N - i ≤ X ω} =
      {ω | (S ω, X ω) ∈ ({i} : Set ℕ) ×ˢ Set.Ici (N - i)} := rfl
  have hprod_eq := hlaw_prod.measureReal_eq hm_prod
  change P.real {ω | (S ω, X ω) ∈ ({i} : Set ℕ) ×ˢ Set.Ici (N - i)} =
    ((P.map S).prod (P.map X)).real (({i} : Set ℕ) ×ˢ Set.Ici (N - i)) at hprod_eq
  rw [hpre, hprod_eq, measureReal_prod_prod]
  have h1 : (P.map S).real {i} = P.real {ω | S ω = i} :=
    (hlaw_S.measureReal_eq (MeasurableSet.singleton i)).symm
  have h2 : (P.map X).real (Set.Ici (N - i)) = P.real {ω | N - i ≤ X ω} :=
    (hlaw_X.measureReal_eq (measurableSet_Ici : MeasurableSet {n : ℕ | N - i ≤ n})).symm
  rw [h1, h2, mul_comm]

/-- For independent `ℕ`-valued random variables `S` and `X` with `1 ≤ m ≤ s`, if `S` is
right-skewed with mode `s` and `X` is left-loaded with integer mean `m`, then
`P(S + X ≥ s + m) ≤ P(S ≥ s)`. -/
theorem measureReal_add_ge_le_of_rightSkewed_of_leftLoaded
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {S X : Ω → ℕ}
    {s m : ℕ} (hm : 1 ≤ m) (hms : m ≤ s) (hS : AEMeasurable S P)
    (hindep : ProbabilityTheory.IndepFun S X P) (hS_skew : IsRightSkewedWithMode P S s)
    (hX_load : IsLeftLoadedWithMean P X m) :
    P.real {ω | s + m ≤ S ω + X ω} ≤ P.real {ω | s ≤ S ω} := by
  have hX : AEMeasurable X P := hX_load.aemeasurable
  rw [measureReal_add_ge_eq_prob_ge_add_sum hS hX hindep (s + m)]
  have hs_decomp : P.real {ω | s ≤ S ω} =
      P.real {ω | s + m ≤ S ω} + ∑ i ∈ Finset.Icc 1 m, P.real {ω | S ω = s + i - 1} := by
    have hunion_s : {ω | s ≤ S ω} =
        {ω | s + m ≤ S ω} ∪ ⋃ i ∈ Finset.Icc 1 m, {ω | S ω = s + i - 1} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Finset.mem_Icc]
      constructor
      · intro hge
        by_cases hge_sm : s + m ≤ S ω
        · exact Or.inl hge_sm
        · exact Or.inr ⟨S ω - s + 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (hge_sm | ⟨i, ⟨hi1, him⟩, heq⟩) <;> omega
    have hdisj_s : Disjoint {ω | s + m ≤ S ω} (⋃ i ∈ Finset.Icc 1 m, {ω | S ω = s + i - 1}) := by
      rw [Set.disjoint_iff_inter_eq_empty]
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨hge, i, ⟨hi1, him⟩, heq⟩
      omega
    have hnull_band : NullMeasurableSet (⋃ i ∈ Finset.Icc 1 m, {ω | S ω = s + i - 1}) P := by
      have hpre : (⋃ i ∈ Finset.Icc 1 m, {ω | S ω = s + i - 1}) =
          {ω | S ω ∈ ⋃ i ∈ Finset.Icc 1 m, ({s + i - 1} : Set ℕ)} := by
        ext ω; simp
      rw [hpre]
      exact hS.nullMeasurableSet_preimage (Set.Countable.measurableSet (Set.to_countable _))
    have hpair_band : Set.Pairwise (↑(Finset.Icc 1 m))
        (AEDisjoint P on fun i ↦ {ω | S ω = s + i - 1}) := by
      intro i hi j hj hij
      simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj
      apply Disjoint.aedisjoint
      rw [Set.disjoint_iff_inter_eq_empty]
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      omega
    have hnull_each : ∀ i ∈ Finset.Icc 1 m, NullMeasurableSet {ω | S ω = s + i - 1} P := fun i _ ↦
      hS.nullMeasurableSet_preimage (MeasurableSet.singleton (s + i - 1))
    rw [hunion_s,
      measureReal_union₀ hnull_band hdisj_s.aedisjoint (measure_ne_top P _) (measure_ne_top P _),
      measureReal_biUnion_finset₀ hpair_band hnull_each (fun _ _ ↦ measure_ne_top P _)]
  rw [hs_decomp]
  suffices hsum_le :
      ∑ k ∈ Finset.range (s + m), P.real {ω | s + m - k ≤ X ω} * P.real {ω | S ω = k} ≤
        ∑ i ∈ Finset.Icc 1 m, P.real {ω | S ω = s + i - 1} by linarith
  have hrange_split :
      ∑ k ∈ Finset.range (s + m), P.real {ω | s + m - k ≤ X ω} * P.real {ω | S ω = k} =
        (∑ i ∈ Finset.Icc 1 s, P.real {ω | S ω = s - i} * P.real {ω | m + i ≤ X ω}) +
          ∑ i ∈ Finset.Icc 1 m, P.real {ω | S ω = s + i - 1} * P.real {ω | m - i + 1 ≤ X ω} := by
    rw [Finset.sum_range_add]
    congr 1
    · refine Finset.sum_bij (fun k _ ↦ s - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
      · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_range] at hk₁ hk₂; omega
      · intro i hi; simp only [Finset.mem_Icc] at hi
        exact ⟨s - i, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk; simp only [Finset.mem_range] at hk
        have h1 : s - (s - k) = k := by omega
        have h2 : s + m - k = m + (s - k) := by omega
        rw [h1, h2, mul_comm]
    · refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
      · intro k₁ _ k₂ _ heq; omega
      · intro i hi; simp only [Finset.mem_Icc] at hi
        exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk; simp only [Finset.mem_range] at hk
        have h1 : s + (k + 1) - 1 = s + k := by omega
        have h2 : s + m - (s + k) = m - (k + 1) + 1 := by omega
        rw [h1, h2, mul_comm]
  have hrhs_compl :
      ∑ i ∈ Finset.Icc 1 m, P.real {ω | S ω = s + i - 1} -
        ∑ i ∈ Finset.Icc 1 m, P.real {ω | S ω = s + i - 1} * P.real {ω | m - i + 1 ≤ X ω} =
      ∑ i ∈ Finset.Icc 1 m, P.real {ω | S ω = s + i - 1} * P.real {ω | X ω ≤ m - i} := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcompl : {ω | X ω ≤ m - i} = {ω | m - i + 1 ≤ X ω}ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]; omega
    have hnull : NullMeasurableSet {ω | m - i + 1 ≤ X ω} P :=
      hX.nullMeasurableSet_preimage measurableSet_Ici
    rw [hcompl, probReal_compl_eq_one_sub₀ hnull]
    ring
  suffices henough :
      ∑ i ∈ Finset.Icc 1 s, P.real {ω | S ω = s - i} * P.real {ω | m + i ≤ X ω} ≤
        ∑ i ∈ Finset.Icc 1 m, P.real {ω | S ω = s + i - 1} * P.real {ω | X ω ≤ m - i} by
    linarith [hrange_split, hrhs_compl, henough]
  let L₁ : ℝ := ∑ i ∈ Finset.Icc 1 m, P.real {ω | S ω = s - i} * P.real {ω | m + i ≤ X ω}
  let R₁ : ℝ := ∑ i ∈ Finset.Icc 1 m, P.real {ω | S ω = s + i - 1} * P.real {ω | m + i ≤ X ω}
  let R₂ : ℝ := P.real {ω | S ω = s + m} * ∑ i ∈ Finset.Icc 1 m, tailBalanceTerm P X m i
  have hL₁_le_R₁ : L₁ ≤ R₁ := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    exact mul_le_mul_of_nonneg_right
      (hS_skew.le_of_bounds hi.1 (hi.2.trans hms)) measureReal_nonneg
  have hL_le_R₁_R₂ :
      ∑ i ∈ Finset.Icc 1 s, P.real {ω | S ω = s - i} * P.real {ω | m + i ≤ X ω} ≤ R₁ + R₂ := by
    have hsplit_s : Finset.Icc 1 s = Finset.Icc 1 m ∪ Finset.Icc (m + 1) s := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj_s : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) s) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2; simp only [Finset.mem_Icc] at hi1 hi2; omega
    rw [hsplit_s, Finset.sum_union hdisj_s]
    suffices hL₂_le_R₂ :
        ∑ i ∈ Finset.Icc (m + 1) s, P.real {ω | S ω = s - i} * P.real {ω | m + i ≤ X ω} ≤ R₂ by
      exact add_le_add hL₁_le_R₁ hL₂_le_R₂
    rcases eq_or_lt_of_le hms with rfl | hms_lt
    · have hemp : Finset.Icc (m + 1) m = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
      exact mul_nonneg measureReal_nonneg (sum_tailBalanceTerm_nonneg' hX_load.1 hX_load.2.1)
    · have hpoint_uni : ∀ i ∈ Finset.Icc (m + 1) s,
          P.real {ω | S ω = s - i} * P.real {ω | m + i ≤ X ω} ≤
            P.real {ω | S ω = s - (m + 1)} * P.real {ω | m + i ≤ X ω} := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        exact mul_le_mul_of_nonneg_right
          (hS_skew.isUnimodalWithMode.mono_le (by omega) (by omega)) measureReal_nonneg
      have hskew_m1 : P.real {ω | S ω = s - (m + 1)} ≤ P.real {ω | S ω = s + m} := by
        have h := hS_skew.le_of_bounds (i := m + 1) (by omega) (by omega)
        have heq : s + (m + 1) - 1 = s + m := by omega
        rwa [heq] at h
      have htail_le_tsum :
          ∑ i ∈ Finset.Icc (m + 1) s, P.real {ω | m + i ≤ X ω} ≤
            ∑ i ∈ Finset.Icc 1 m, tailBalanceTerm P X m i := by
        have htsum_eq := sum_tailBalanceTerm_eq_tsum_nat hX_load.1 hX_load.2.1
        rw [htsum_eq]
        have hsum_j := summable_measureReal_two_mul_add_one_add_le hX_load.1 m
        have hfin_eq :
            ∑ i ∈ Finset.Icc (m + 1) s, P.real {ω | m + i ≤ X ω} =
              ∑ j ∈ Finset.range (s - m), P.real {ω | 2 * m + 1 + j ≤ X ω} := by
          refine Finset.sum_bij (fun i _ ↦ i - (m + 1)) ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_Icc] at hi; simp only [Finset.mem_range]; omega
          · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_Icc] at hi₁ hi₂; omega
          · intro j hj; simp only [Finset.mem_range] at hj
            exact ⟨m + 1 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro i hi; simp only [Finset.mem_Icc] at hi
            have heq : m + i = 2 * m + 1 + (i - (m + 1)) := by omega
            rw [heq]
        rw [hfin_eq]
        exact hsum_j.sum_le_tsum (Finset.range (s - m)) (fun _ _ ↦ measureReal_nonneg)
      calc
        ∑ i ∈ Finset.Icc (m + 1) s, P.real {ω | S ω = s - i} * P.real {ω | m + i ≤ X ω}
          ≤ ∑ i ∈ Finset.Icc (m + 1) s,
              P.real {ω | S ω = s - (m + 1)} * P.real {ω | m + i ≤ X ω} :=
            Finset.sum_le_sum hpoint_uni
        _ = P.real {ω | S ω = s - (m + 1)} *
              ∑ i ∈ Finset.Icc (m + 1) s, P.real {ω | m + i ≤ X ω} :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ P.real {ω | S ω = s + m} *
              ∑ i ∈ Finset.Icc (m + 1) s, P.real {ω | m + i ≤ X ω} :=
            mul_le_mul_of_nonneg_right hskew_m1
              (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
        _ ≤ P.real {ω | S ω = s + m} * ∑ i ∈ Finset.Icc 1 m, tailBalanceTerm P X m i :=
            mul_le_mul_of_nonneg_left htail_le_tsum measureReal_nonneg
  let Δ : ℕ → ℝ := fun i ↦ P.real {ω | S ω = s + i - 1} - P.real {ω | S ω = s + m}
  have hdiff_eq :
      (∑ i ∈ Finset.Icc 1 m, P.real {ω | S ω = s + i - 1} * P.real {ω | X ω ≤ m - i}) -
        (R₁ + R₂) =
      ∑ i ∈ Finset.Icc 1 m, Δ i * tailBalanceTerm P X m i := by
    dsimp [R₁, R₂, Δ, tailBalanceTerm]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hΔ_nonneg : ∀ i ∈ Finset.Icc 1 m, 0 ≤ Δ i := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    dsimp [Δ]
    exact sub_nonneg.mpr (hS_skew.isUnimodalWithMode.anti_ge (by omega) (by omega))
  have hΔ_anti : ∀ i j, 1 ≤ i → i ≤ j → j ≤ m → Δ j ≤ Δ i := by
    intro i j hi1 hij _
    dsimp [Δ]
    have hle := hS_skew.isUnimodalWithMode.anti_ge (i := s + i - 1) (j := s + j - 1)
      (by omega) (by omega)
    linarith
  have hpos_sum : 0 ≤ ∑ i ∈ Finset.Icc 1 m, Δ i * tailBalanceTerm P X m i := by
    rcases hX_load.2.2 with ⟨l, hl, hpos, hneg⟩ | hL2
    · exact sum_weighted_nonneg_of_antitone_of_l1 hΔ_nonneg hΔ_anti
        (sum_tailBalanceTerm_nonneg' hX_load.1 hX_load.2.1) hl hpos hneg
    · exact sum_weighted_nonneg_of_antitone_of_l2 hm hΔ_nonneg hΔ_anti hL2
  linarith [hL_le_R₁_R₂, hdiff_eq, hpos_sum]

/-! ### 6. Positive and negative benchmark examples -/

/-- Negative benchmark: the point mass `Measure.dirac 0` on `ℕ` is not right-skewed with mode `1`,
because `P(S = 1 - 1) = P(S = 0) = 1 > 0 = P(S = 1 + 1 - 1)`. -/
theorem not_isRightSkewedWithMode_dirac_zero_one :
    ¬ IsRightSkewedWithMode (Measure.dirac (0 : ℕ)) id 1 := by
  intro h
  have hle := h.le_of_bounds (i := 1) le_rfl le_rfl
  have h0 : (Measure.dirac (0 : ℕ)).real {ω : ℕ | id ω = 1 - 1} = 1 := by simp
  have h1 : (Measure.dirac (0 : ℕ)).real {ω : ℕ | id ω = 1 + 1 - 1} = 0 := by simp
  linarith

/-- Concrete non-degenerate two-point probability measure `(1/3) δ_0 + (2/3) δ_1` on `ℕ`
(Bernoulli(`2/3`), mode `1`) for right-skewness benchmark verification. -/
noncomputable def bernoulliTwoThirdsMeasure : Measure ℕ :=
  ((1 : ℝ≥0) / 3) • Measure.dirac 0 + ((2 : ℝ≥0) / 3) • Measure.dirac 1

private theorem bernoulliTwoThirdsMeasure_isProb :
    IsProbabilityMeasure bernoulliTwoThirdsMeasure := by
  constructor
  rw [bernoulliTwoThirdsMeasure, FunLike.coe_add, Pi.add_apply, Measure.coe_nnreal_smul_apply,
    Measure.coe_nnreal_smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, mul_one, ← ENNReal.coe_add]
  norm_num

/-- `bernoulliTwoThirdsMeasure` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureBernoulliTwoThirds :
    IsProbabilityMeasure bernoulliTwoThirdsMeasure :=
  bernoulliTwoThirdsMeasure_isProb

private theorem bernoulliTwoThirdsMeasure_real_apply (s : Set ℕ) [DecidablePred (· ∈ s)] :
    bernoulliTwoThirdsMeasure.real s =
      (if 0 ∈ s then (1 : ℝ) / 3 else 0) + (if 1 ∈ s then (2 : ℝ) / 3 else 0) := by
  have h1 : (((1 : ℝ≥0) / 3) • Measure.dirac (0 : ℕ)) s ≠ ∞ := by finiteness
  have h2 : (((2 : ℝ≥0) / 3) • Measure.dirac (1 : ℕ)) s ≠ ∞ := by finiteness
  rw [bernoulliTwoThirdsMeasure, measureReal_add_apply h1 h2, measureReal_nnreal_smul_apply,
    measureReal_nnreal_smul_apply, Measure.dirac_real_apply, Measure.dirac_real_apply]
  push_cast
  by_cases h0 : (0 : ℕ) ∈ s <;> by_cases h3 : (1 : ℕ) ∈ s <;> simp [h0, h3]

/-- Positive benchmark: `bernoulliTwoThirdsMeasure` is right-skewed with mode `1`. -/
theorem isRightSkewedWithMode_bernoulliTwoThirds_one :
    IsRightSkewedWithMode bernoulliTwoThirdsMeasure id 1 := by
  rw [isRightSkewedWithMode_iff, isUnimodalWithMode_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a ha b hb hab
    rw [Set.mem_Iic] at ha hb
    change bernoulliTwoThirdsMeasure.real {ω : ℕ | id ω = a} ≤
      bernoulliTwoThirdsMeasure.real {ω : ℕ | id ω = b}
    have ha_eq : bernoulliTwoThirdsMeasure.real {ω : ℕ | id ω = a} =
        (if a = 0 then (1 : ℝ) / 3 else 0) + (if a = 1 then (2 : ℝ) / 3 else 0) := by
      simpa [eq_comm] using bernoulliTwoThirdsMeasure_real_apply {ω : ℕ | ω = a}
    have hb_eq : bernoulliTwoThirdsMeasure.real {ω : ℕ | id ω = b} =
        (if b = 0 then (1 : ℝ) / 3 else 0) + (if b = 1 then (2 : ℝ) / 3 else 0) := by
      simpa [eq_comm] using bernoulliTwoThirdsMeasure_real_apply {ω : ℕ | ω = b}
    rw [ha_eq, hb_eq]
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · norm_num
    · norm_num
    · omega
    · norm_num
  · intro a ha b hb hab
    rw [Set.mem_Ici] at ha hb
    change bernoulliTwoThirdsMeasure.real {ω : ℕ | id ω = b} ≤
      bernoulliTwoThirdsMeasure.real {ω : ℕ | id ω = a}
    have ha_eq : bernoulliTwoThirdsMeasure.real {ω : ℕ | id ω = a} =
        (if a = 0 then (1 : ℝ) / 3 else 0) + (if a = 1 then (2 : ℝ) / 3 else 0) := by
      simpa [eq_comm] using bernoulliTwoThirdsMeasure_real_apply {ω : ℕ | ω = a}
    have hb_eq : bernoulliTwoThirdsMeasure.real {ω : ℕ | id ω = b} =
        (if b = 0 then (1 : ℝ) / 3 else 0) + (if b = 1 then (2 : ℝ) / 3 else 0) := by
      simpa [eq_comm] using bernoulliTwoThirdsMeasure_real_apply {ω : ℕ | ω = b}
    rw [ha_eq, hb_eq]
    by_cases hb1 : b = 1
    · have ha1 : a = 1 := by omega
      subst ha1 hb1; norm_num
    · have hb0 : b ≠ 0 := by omega
      have ha0 : a ≠ 0 := by omega
      by_cases ha1 : a = 1 <;> norm_num [ha0, hb0, ha1, hb1]
  · intro i hi
    rw [Finset.mem_Icc] at hi
    have hi1 : i = 1 := by omega
    subst hi1
    have h0 : bernoulliTwoThirdsMeasure.real {ω : ℕ | id ω = 1 - 1} = 1 / 3 := by
      simpa using bernoulliTwoThirdsMeasure_real_apply {0}
    have h1 : bernoulliTwoThirdsMeasure.real {ω : ℕ | id ω = 1 + 1 - 1} = 2 / 3 := by
      simpa using bernoulliTwoThirdsMeasure_real_apply {1}
    linarith

/-- Concrete non-degenerate two-point probability measure `(2/3) δ_0 + (1/3) δ_3` on `ℕ` with
integer mean `1` for left-loadedness benchmark verification. -/
noncomputable def benchmarkLeftLoadedMeasure : Measure ℕ :=
  ((2 : ℝ≥0) / 3) • Measure.dirac 0 + ((1 : ℝ≥0) / 3) • Measure.dirac 3

private theorem benchmarkLeftLoadedMeasure_isProb :
    IsProbabilityMeasure benchmarkLeftLoadedMeasure := by
  constructor
  rw [benchmarkLeftLoadedMeasure, FunLike.coe_add, Pi.add_apply, Measure.coe_nnreal_smul_apply,
    Measure.coe_nnreal_smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, mul_one, ← ENNReal.coe_add]
  norm_num

/-- `benchmarkLeftLoadedMeasure` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureBenchmarkLeftLoaded :
    IsProbabilityMeasure benchmarkLeftLoadedMeasure :=
  benchmarkLeftLoadedMeasure_isProb

private theorem benchmarkLeftLoadedMeasure_real_apply (s : Set ℕ) [DecidablePred (· ∈ s)] :
    benchmarkLeftLoadedMeasure.real s =
      (if 0 ∈ s then (2 : ℝ) / 3 else 0) + (if 3 ∈ s then (1 : ℝ) / 3 else 0) := by
  have h1 : (((2 : ℝ≥0) / 3) • Measure.dirac (0 : ℕ)) s ≠ ∞ := by finiteness
  have h2 : (((1 : ℝ≥0) / 3) • Measure.dirac (3 : ℕ)) s ≠ ∞ := by finiteness
  rw [benchmarkLeftLoadedMeasure, measureReal_add_apply h1 h2, measureReal_nnreal_smul_apply,
    measureReal_nnreal_smul_apply, Measure.dirac_real_apply, Measure.dirac_real_apply]
  push_cast
  by_cases h0 : (0 : ℕ) ∈ s <;> by_cases h3 : (3 : ℕ) ∈ s <;> simp [h0, h3]

/-- Positive benchmark: `benchmarkLeftLoadedMeasure` satisfies `IsLeftLoadedWithMean` with mean
`m = 1` (and satisfies both `IsLeftLoadedL1` and `IsLeftLoadedL2`). -/
theorem isLeftLoadedWithMean_benchmarkLeftLoaded_one :
    IsLeftLoadedWithMean benchmarkLeftLoadedMeasure id 1 := by
  have h1_int : Integrable (fun n : ℕ ↦ (id n : ℝ)) (((2 : ℝ≥0) / 3) • Measure.dirac 0) := by
    rw [← Measure.coe_nnreal_smul]
    exact (integrable_dirac (by simp)).smul_measure (by finiteness)
  have h2_int : Integrable (fun n : ℕ ↦ (id n : ℝ)) (((1 : ℝ≥0) / 3) • Measure.dirac 3) := by
    rw [← Measure.coe_nnreal_smul]
    exact (integrable_dirac (by simp)).smul_measure (by finiteness)
  have hint : Integrable (fun n : ℕ ↦ (id n : ℝ)) benchmarkLeftLoadedMeasure :=
    h1_int.add_measure h2_int
  have hexp : ∫ n : ℕ, (id n : ℝ) ∂benchmarkLeftLoadedMeasure = ((1 : ℕ) : ℝ) := by
    rw [benchmarkLeftLoadedMeasure, integral_add_measure h1_int h2_int]
    simp only [integral_smul_nnreal_measure, integral_dirac, id_eq, NNReal.smul_def, smul_eq_mul]
    push_cast
    norm_num
  refine IsLeftLoadedWithMean.of_l1 hint hexp ?_
  refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, ?_, ?_⟩
  · intro i hi _
    rw [Finset.mem_Icc] at hi
    have hi1 : i = 1 := by omega
    subst hi1
    rw [tailBalanceTerm_def]
    have hlow : benchmarkLeftLoadedMeasure.real {ω : ℕ | id ω ≤ 1 - 1} = 2 / 3 := by
      simpa using benchmarkLeftLoadedMeasure_real_apply {ω : ℕ | ω ≤ 0}
    have hhigh : benchmarkLeftLoadedMeasure.real {ω : ℕ | 1 + 1 ≤ id ω} = 1 / 3 := by
      simpa using benchmarkLeftLoadedMeasure_real_apply {ω : ℕ | 2 ≤ ω}
    linarith
  · intro i hi hli
    rw [Finset.mem_Icc] at hi
    omega

/-- Joint intended-domain benchmark witness: on the product probability space
`(ℕ × ℕ, bernoulliTwoThirdsMeasure.prod benchmarkLeftLoadedMeasure)`, the coordinate projections
`Prod.fst` and `Prod.snd` simultaneously satisfy all hypotheses of
`measureReal_add_ge_le_of_rightSkewed_of_leftLoaded` at `s = 1`, `m = 1` and yield the tail bound
`P(S + X ≥ 2) ≤ P(S ≥ 1)`. -/
theorem benchmark_joint_tail_comparison :
    let P := bernoulliTwoThirdsMeasure.prod benchmarkLeftLoadedMeasure
    P.real {ω : ℕ × ℕ | 1 + 1 ≤ ω.1 + ω.2} ≤ P.real {ω : ℕ × ℕ | 1 ≤ ω.1} := by
  intro P
  have hlaw_S : HasLaw (Prod.fst : ℕ × ℕ → ℕ) bernoulliTwoThirdsMeasure P :=
    measurePreserving_fst.hasLaw
  have hlaw_X : HasLaw (Prod.snd : ℕ × ℕ → ℕ) benchmarkLeftLoadedMeasure P :=
    measurePreserving_snd.hasLaw
  have hindep : IndepFun (Prod.fst : ℕ × ℕ → ℕ) (Prod.snd : ℕ × ℕ → ℕ) P :=
    (indepFun_iff_hasLaw_prodMk_prod hlaw_S hlaw_X).mpr HasLaw.id
  have hskew : IsRightSkewedWithMode P Prod.fst 1 :=
    (isRightSkewedWithMode_id_iff_of_hasLaw hlaw_S).mp isRightSkewedWithMode_bernoulliTwoThirds_one
  have hload : IsLeftLoadedWithMean P Prod.snd 1 :=
    (isLeftLoadedWithMean_id_iff_of_hasLaw hlaw_X).mp isLeftLoadedWithMean_benchmarkLeftLoaded_one
  exact measureReal_add_ge_le_of_rightSkewed_of_leftLoaded
    le_rfl le_rfl measurable_fst.aemeasurable hindep hskew hload

end Papers.arxiv_2011_11795
