module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dene Lepine, "Explicit formulas for Eigenvalues of Capelli operators for the Lie superalgebra
\frak{osp}(1|2n)", arXiv:2011.08357v1, https://arxiv.org/abs/2011.08357.
Original paper copyright (c) 2020 Dene Lepine, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Combinatorial Partition Sets, Orderings, and Multiplicity Identities

Combinatorial index sets, total orderings, boundary decompositions, projections, Casimir
parameters, and multiplicity identities from Sections 2–4 of Dene Lepine, *Explicit formulas for
Eigenvalues of Capelli operators for the Lie superalgebra $\mathfrak{osp}(1|2n)$*
(`CdCalculation.tex`, `arXiv:2011.08357v1`).

## Main declarations

- **Partition index sets**: `partSize`, `IsPartition`, `partSet`, `dualPartSet`, `lambdaSet`,
  `dualLambdaSet`, `IsDualLambda`, `IsHarmonicIndex`, `card_partSet`, `card_dualPartSet`,
  `card_lambdaSet_eq_card_dualLambdaSet`.
- **Filtered subsets & boundaries**: `lambdaSub`, `dualLambdaSub`, `boundaryLambda`,
  `boundaryDualLambda`, `disjoint_lambdaSub_boundaryLambda`, `lambdaSub_eq_union_boundaryLambda`,
  `disjoint_dualLambdaSub_boundaryDualLambda`, `dualLambdaSub_eq_union_boundaryDualLambda`,
  `card_lambdaSub_eq_card_dualLambdaSub`.
- **Total orderings & bijections**: `lambdaLE`, `dualLambdaLE`, `lambdaSort`, `dualLambdaSort`,
  `lambdaSubSort`, `dualLambdaSubSort`, `lambdaOrderEquiv`, `dualLambdaOrderEquiv`,
  `lambdaEquivDualLambda`, `lambdaSubOrderEquiv`, `dualLambdaSubOrderEquiv`,
  `lambdaSubEquivDualLambdaSub`.
- **Casimir parameters & multiplicity counting**: `ellCoeff`, `nuProj`, `nuProj_nuProj`,
  `ellCoeff_ne_of_ne_of_partSize_eq`, `ellCoeff_ne_ellCoeff_nuProj`,
  `ellCoeff_add_sub_one_mem`, `pairCountK`, `pairCount`, `pairCount_eq_sum_pairCountK`,
  `eq_of_partner_eq`, `sum_pairCount_eq_sum_snd`.

## Source correspondence

- §2 (`lines 238–253, 307–309`, `IrredInK`, `IrredUptoD`, `CZPowersUpTod`): `partSize`,
  `IsPartition`, `partSet`, `dualPartSet`, `lambdaSet`, `dualLambdaSet`, `IsDualLambda`.
- §3 (`lines 334–378, 381–384, 467–493`, `Orderings`, `prelemma`, `Subindexes`,
  `BoundarySubindexes`, `LamdnjDecomp`, `EllCoeff`, `NuSubjCorollary`, `distNudistEll`,
  `EllvNotEllvj`): `lambdaLE`, `dualLambdaLE`, `card_lambdaSet_eq_card_dualLambdaSet`,
  `lambdaSub`, `dualLambdaSub`, `boundaryLambda`, `boundaryDualLambda`,
  `card_lambdaSub_eq_card_dualLambdaSub`, `ellCoeff`, `nuProj`, `nuProj_nuProj`,
  `ellCoeff_ne_of_ne_of_partSize_eq`, `ellCoeff_ne_ellCoeff_nuProj`.
- §4 (`lines 619–718, 881–919`, `EllsAdded`, `gks`, `SumEquality`): `ellCoeff_add_sub_one_mem`,
  `pairCountK`, `pairCount`, `pairCount_eq_sum_pairCountK`, `eq_of_partner_eq`,
  `sum_pairCount_eq_sum_snd`.
- §5 (`line 1039`): `IsHarmonicIndex`.
-/

@[expose] public section

namespace Papers.arxiv_2011_08357

/-! ### Partition sets on `ℕ × ℕ` -/

/-- Total size `ν.1 + ν.2` of a two-part pair `ν : ℕ × ℕ`. -/
def partSize (ν : ℕ × ℕ) : ℕ := ν.1 + ν.2

@[simp]
theorem partSize_apply (ν : ℕ × ℕ) : partSize ν = ν.1 + ν.2 := rfl

/-- Predicate expressing that `ν : ℕ × ℕ` is a two-part partition `ν.2 ≤ ν.1`. -/
def IsPartition (ν : ℕ × ℕ) : Prop := ν.2 ≤ ν.1

@[simp, grind =]
theorem isPartition_iff (ν : ℕ × ℕ) : IsPartition ν ↔ ν.2 ≤ ν.1 := Iff.rfl

/-- Decidability of `IsPartition`. -/
instance instDecidablePredIsPartition : DecidablePred IsPartition :=
  fun ν ↦ inferInstanceAs (Decidable (ν.2 ≤ ν.1))

/-- Finite set of two-part partitions of size `k` with second part at most `n`. -/
def partSet (k n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (min (k / 2) n + 1)).map ⟨fun m ↦ (k - m, m), fun _ _ h ↦ by injection h⟩

@[simp, grind =]
theorem mem_partSet_iff {k n : ℕ} {μ : ℕ × ℕ} :
    μ ∈ partSet k n ↔ μ.2 ≤ μ.1 ∧ μ.1 + μ.2 = k ∧ μ.2 ≤ n := by
  simp only [partSet, Finset.mem_map, Finset.mem_range]
  constructor
  · rintro ⟨m, hm, h⟩; change (k - m, m) = μ at h; subst h; exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩; refine ⟨μ.2, by omega, ?_⟩
    change (k - μ.2, μ.2) = μ; exact Prod.ext (by omega) rfl

/-- Every element of `partSet k n` is a two-part partition. -/
theorem mem_partSet_isPartition {k n : ℕ} {μ : ℕ × ℕ} (h : μ ∈ partSet k n) : IsPartition μ :=
  (mem_partSet_iff.mp h).1

/-- Every element of `partSet k n` has size `k`. -/
theorem partSize_of_mem_partSet {k n : ℕ} {μ : ℕ × ℕ} (h : μ ∈ partSet k n) : partSize μ = k :=
  (mem_partSet_iff.mp h).2.1

/-- Cardinality of `partSet k n`. -/
theorem card_partSet (k n : ℕ) : (partSet k n).card = min (k / 2) n + 1 := by
  rw [partSet, Finset.card_map, Finset.card_range]

/-- Sets `partSet k₁ n` and `partSet k₂ n` are disjoint when `k₁ ≠ k₂`. -/
theorem disjoint_partSet {k₁ k₂ n : ℕ} (h : k₁ ≠ k₂) : Disjoint (partSet k₁ n) (partSet k₂ n) := by
  rw [Finset.disjoint_left]; intro μ h1 h2
  exact h ((mem_partSet_iff.mp h1).2.1.symm.trans (mem_partSet_iff.mp h2).2.1)

/-- Sum of second coordinates over `partSet k n`. -/
theorem sum_snd_partSet (k n : ℕ) :
    ∑ μ ∈ partSet k n, μ.2 = ∑ m ∈ Finset.range (min (k / 2) n + 1), m := by
  rw [partSet, Finset.sum_map]; rfl

/-- Finite set of dual two-part partitions of size `k` satisfying `k / 2 ≤ ν.2 + n`. -/
def dualPartSet (k n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc (k / 2 - n) (k / 2)).map ⟨fun m ↦ (k - m, m), fun _ _ h ↦ by injection h⟩

@[simp, grind =]
theorem mem_dualPartSet_iff {k n : ℕ} {ν : ℕ × ℕ} :
    ν ∈ dualPartSet k n ↔ ν.2 ≤ ν.1 ∧ ν.1 + ν.2 = k ∧ k / 2 ≤ ν.2 + n := by
  simp only [dualPartSet, Finset.mem_map, Finset.mem_Icc]
  constructor
  · rintro ⟨m, ⟨hm1, hm2⟩, h⟩; change (k - m, m) = ν at h; subst h
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩; refine ⟨ν.2, ⟨by omega, by omega⟩, ?_⟩
    change (k - ν.2, ν.2) = ν; exact Prod.ext (by omega) rfl

/-- Membership in `dualPartSet k n` expressed via `ν.1 - ν.2 ≤ 2 * n + 1`. -/
theorem mem_dualPartSet_iff_sub_le {k n : ℕ} {ν : ℕ × ℕ} :
    ν ∈ dualPartSet k n ↔ ν.2 ≤ ν.1 ∧ ν.1 + ν.2 = k ∧ ν.1 - ν.2 ≤ 2 * n + 1 := by
  rw [mem_dualPartSet_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by omega⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by omega⟩⟩

/-- Every element of `dualPartSet k n` is a two-part partition. -/
theorem mem_dualPartSet_isPartition {k n : ℕ} {ν : ℕ × ℕ} (h : ν ∈ dualPartSet k n) :
    IsPartition ν :=
  (mem_dualPartSet_iff.mp h).1

/-- Every element of `dualPartSet k n` has size `k`. -/
theorem partSize_of_mem_dualPartSet {k n : ℕ} {ν : ℕ × ℕ} (h : ν ∈ dualPartSet k n) :
    partSize ν = k :=
  (mem_dualPartSet_iff.mp h).2.1

/-- Cardinality of `dualPartSet k n`. -/
theorem card_dualPartSet (k n : ℕ) : (dualPartSet k n).card = min (k / 2) n + 1 := by
  rw [dualPartSet, Finset.card_map, Nat.card_Icc]; omega

/-- Sets `dualPartSet k₁ n` and `dualPartSet k₂ n` are disjoint when `k₁ ≠ k₂`. -/
theorem disjoint_dualPartSet {k₁ k₂ n : ℕ} (h : k₁ ≠ k₂) :
    Disjoint (dualPartSet k₁ n) (dualPartSet k₂ n) := by
  rw [Finset.disjoint_left]; intro ν h1 h2
  exact h ((mem_dualPartSet_iff.mp h1).2.1.symm.trans (mem_dualPartSet_iff.mp h2).2.1)

/-- Finite set `Λ_{d,n}` of two-part partitions of size at most `d` and second part at most `n`. -/
def lambdaSet (d n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (d + 1)).biUnion fun k ↦ partSet k n

@[simp, grind =]
theorem mem_lambdaSet_iff {d n : ℕ} {μ : ℕ × ℕ} :
    μ ∈ lambdaSet d n ↔ μ.2 ≤ μ.1 ∧ μ.1 + μ.2 ≤ d ∧ μ.2 ≤ n := by
  simp only [lambdaSet, Finset.mem_biUnion, Finset.mem_range, mem_partSet_iff]
  exact ⟨fun ⟨_, hk, h1, h2, h3⟩ ↦ ⟨h1, by omega, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨μ.1 + μ.2, by omega, h1, rfl, h3⟩⟩

/-- Every element of `lambdaSet d n` is a two-part partition. -/
theorem mem_lambdaSet_isPartition {d n : ℕ} {μ : ℕ × ℕ} (h : μ ∈ lambdaSet d n) :
    IsPartition μ :=
  (mem_lambdaSet_iff.mp h).1

/-- Cardinality formula for `lambdaSet d n`. -/
theorem card_lambdaSet (d n : ℕ) :
    (lambdaSet d n).card = ∑ k ∈ Finset.range (d + 1), (min (k / 2) n + 1) := by
  rw [lambdaSet, Finset.card_biUnion fun _ _ _ _ hne ↦ disjoint_partSet hne]
  exact Finset.sum_congr rfl fun k _ ↦ card_partSet k n

/-- `partSet k n` is a subset of `lambdaSet d n` whenever `k ≤ d`. -/
theorem partSet_subset_lambdaSet {k d n : ℕ} (hk : k ≤ d) : partSet k n ⊆ lambdaSet d n := by
  intro μ hμ; rw [mem_partSet_iff] at hμ; rw [mem_lambdaSet_iff]; exact ⟨hμ.1, by omega, hμ.2.2⟩

/-- Monotonicity of `lambdaSet d n` in `d`. -/
theorem lambdaSet_mono_left {d₁ d₂ n : ℕ} (h : d₁ ≤ d₂) : lambdaSet d₁ n ⊆ lambdaSet d₂ n := by
  intro μ hμ; rw [mem_lambdaSet_iff] at hμ ⊢; exact ⟨hμ.1, hμ.2.1.trans h, hμ.2.2⟩

/-- Finite set `Λ_{d,n}^*` of dual two-part partitions of size at most `d`. -/
def dualLambdaSet (d n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (d + 1)).biUnion fun k ↦ dualPartSet k n

@[simp, grind =]
theorem mem_dualLambdaSet_iff {d n : ℕ} {ν : ℕ × ℕ} :
    ν ∈ dualLambdaSet d n ↔ ν.2 ≤ ν.1 ∧ ν.1 + ν.2 ≤ d ∧ (ν.1 + ν.2) / 2 ≤ ν.2 + n := by
  simp only [dualLambdaSet, Finset.mem_biUnion, Finset.mem_range, mem_dualPartSet_iff]
  exact ⟨fun ⟨_, hk, h1, h2, h3⟩ ↦ ⟨h1, by omega, by simpa [h2] using h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨ν.1 + ν.2, by omega, h1, rfl, h3⟩⟩

/-- Membership in `dualLambdaSet d n` expressed via `ν.1 - ν.2 ≤ 2 * n + 1`. -/
theorem mem_dualLambdaSet_iff_sub_le {d n : ℕ} {ν : ℕ × ℕ} :
    ν ∈ dualLambdaSet d n ↔ ν.2 ≤ ν.1 ∧ ν.1 + ν.2 ≤ d ∧ ν.1 - ν.2 ≤ 2 * n + 1 := by
  rw [mem_dualLambdaSet_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by omega⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by omega⟩⟩

/-- Every element of `dualLambdaSet d n` is a two-part partition. -/
theorem mem_dualLambdaSet_isPartition {d n : ℕ} {ν : ℕ × ℕ} (h : ν ∈ dualLambdaSet d n) :
    IsPartition ν :=
  (mem_dualLambdaSet_iff.mp h).1

/-- Cardinality formula for `dualLambdaSet d n`. -/
theorem card_dualLambdaSet (d n : ℕ) :
    (dualLambdaSet d n).card = ∑ k ∈ Finset.range (d + 1), (min (k / 2) n + 1) := by
  rw [dualLambdaSet, Finset.card_biUnion fun _ _ _ _ hne ↦ disjoint_dualPartSet hne]
  exact Finset.sum_congr rfl fun k _ ↦ card_dualPartSet k n

/-- `Λ_{d,n}` and `Λ_{d,n}^*` have the same cardinality. -/
theorem card_lambdaSet_eq_card_dualLambdaSet (d n : ℕ) :
    (lambdaSet d n).card = (dualLambdaSet d n).card := by
  rw [card_lambdaSet, card_dualLambdaSet]

/-- `dualPartSet k n` is a subset of `dualLambdaSet d n` whenever `k ≤ d`. -/
theorem dualPartSet_subset_dualLambdaSet {k d n : ℕ} (hk : k ≤ d) :
    dualPartSet k n ⊆ dualLambdaSet d n := by
  intro ν hν; rw [mem_dualPartSet_iff] at hν; rw [mem_dualLambdaSet_iff]
  exact ⟨hν.1, by omega, by simpa [hν.2.1] using hν.2.2⟩

/-- Monotonicity of `dualLambdaSet d n` in `d`. -/
theorem dualLambdaSet_mono_left {d₁ d₂ n : ℕ} (h : d₁ ≤ d₂) :
    dualLambdaSet d₁ n ⊆ dualLambdaSet d₂ n := by
  intro ν hν; rw [mem_dualLambdaSet_iff] at hν ⊢; exact ⟨hν.1, hν.2.1.trans h, hν.2.2⟩

/-- Membership predicate for the full dual index set `Λ_n^*`. -/
def IsDualLambda (n : ℕ) (ν : ℕ × ℕ) : Prop := ν.2 ≤ ν.1 ∧ ν.1 - ν.2 ≤ 2 * n + 1

@[simp, grind =]
theorem isDualLambda_iff (n : ℕ) (ν : ℕ × ℕ) :
    IsDualLambda n ν ↔ ν.2 ≤ ν.1 ∧ ν.1 - ν.2 ≤ 2 * n + 1 := Iff.rfl

/-- `ν` belongs to `Λ_n^*` if and only if `ν ∈ dualPartSet k n` for some `k`. -/
theorem isDualLambda_iff_exists_mem_dualPartSet {n : ℕ} {ν : ℕ × ℕ} :
    IsDualLambda n ν ↔ ∃ k, ν ∈ dualPartSet k n := by
  simp only [isDualLambda_iff, mem_dualPartSet_iff_sub_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨ν.1 + ν.2, h1, rfl, h2⟩, fun ⟨_, h1, _, h3⟩ ↦ ⟨h1, h3⟩⟩

/-- Membership in `dualLambdaSet d n` in terms of `IsDualLambda n`. -/
theorem mem_dualLambdaSet_iff_isDualLambda {d n : ℕ} {ν : ℕ × ℕ} :
    ν ∈ dualLambdaSet d n ↔ IsDualLambda n ν ∧ ν.1 + ν.2 ≤ d := by
  rw [mem_dualLambdaSet_iff_sub_le, isDualLambda_iff]; tauto

/-- Elements of `IsDualLambda n` of total size at most `d` lie in `dualLambdaSet d n`. -/
theorem IsDualLambda.mem_dualLambdaSet {d n : ℕ} {ν : ℕ × ℕ}
    (h : IsDualLambda n ν) (hd : ν.1 + ν.2 ≤ d) : ν ∈ dualLambdaSet d n :=
  mem_dualLambdaSet_iff_isDualLambda.mpr ⟨h, hd⟩

/-- Subtracting `(1, 1)` preserves `IsDualLambda n` when `1 ≤ ν.2`. -/
theorem IsDualLambda.sub_one_mem {n : ℕ} {ν : ℕ × ℕ}
    (h : IsDualLambda n ν) (h2 : 1 ≤ ν.2) : IsDualLambda n (ν.1 - 1, ν.2 - 1) := by
  rw [isDualLambda_iff] at h ⊢; omega

/-- Every two-part partition of size at most `2 * n + 1` satisfies `IsDualLambda n`. -/
theorem IsDualLambda.of_partSize_le {n : ℕ} {ν : ℕ × ℕ}
    (hpart : IsPartition ν) (hle : ν.1 + ν.2 ≤ 2 * n + 1) : IsDualLambda n ν := by
  rw [isPartition_iff] at hpart; rw [isDualLambda_iff]; omega

/-- For `d ≤ 2 * n + 1`, `dualLambdaSet d n` consists of all partitions of size at most `d`. -/
theorem mem_dualLambdaSet_iff_of_le_two_mul_add_one {d n : ℕ} (hd : d ≤ 2 * n + 1)
    {ν : ℕ × ℕ} : ν ∈ dualLambdaSet d n ↔ IsPartition ν ∧ ν.1 + ν.2 ≤ d := by
  rw [mem_dualLambdaSet_iff_sub_le, isPartition_iff]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, by omega⟩⟩

/-- Membership predicate for the harmonic index set `Λ_{n, H}^*`. -/
def IsHarmonicIndex (n : ℕ) (ν : ℕ × ℕ) : Prop := ν.2 = 0 ∧ ν.1 ≤ 2 * n + 1

@[simp, grind =]
theorem isHarmonicIndex_iff (n : ℕ) (ν : ℕ × ℕ) :
    IsHarmonicIndex n ν ↔ ν.2 = 0 ∧ ν.1 ≤ 2 * n + 1 := Iff.rfl

/-- Characterization of `IsHarmonicIndex n` inside `IsDualLambda n`. -/
theorem isHarmonicIndex_iff_isDualLambda {n : ℕ} {ν : ℕ × ℕ} :
    IsHarmonicIndex n ν ↔ IsDualLambda n ν ∧ ν.2 = 0 := by
  rw [isHarmonicIndex_iff, isDualLambda_iff]; omega

/-- Every harmonic index lies in `IsDualLambda n`. -/
theorem IsHarmonicIndex.isDualLambda {n : ℕ} {ν : ℕ × ℕ} (h : IsHarmonicIndex n ν) :
    IsDualLambda n ν :=
  (isHarmonicIndex_iff_isDualLambda.mp h).1

/-! ### Filtered subsets and boundary decompositions -/

/-- Filtered subset `Λ_{d,n,j} = { μ ∈ Λ_{d,n} : j ≤ μ.2 }`. -/
def lambdaSub (d n j : ℕ) : Finset (ℕ × ℕ) := (lambdaSet d n).filter fun μ ↦ j ≤ μ.2

@[simp, grind =]
theorem mem_lambdaSub_iff {d n j : ℕ} {μ : ℕ × ℕ} :
    μ ∈ lambdaSub d n j ↔ μ ∈ lambdaSet d n ∧ j ≤ μ.2 := Finset.mem_filter

/-- Inclusion `lambdaSub d n j ⊆ lambdaSet d n`. -/
theorem lambdaSub_subset_lambdaSet (d n j : ℕ) : lambdaSub d n j ⊆ lambdaSet d n :=
  Finset.filter_subset _ _

/-- Inclusion `lambdaSub d n (j + 1) ⊆ lambdaSub d n j`. -/
theorem lambdaSub_succ_subset (d n j : ℕ) : lambdaSub d n (j + 1) ⊆ lambdaSub d n j := by
  intro μ hμ; rw [mem_lambdaSub_iff] at hμ ⊢; exact ⟨hμ.1, Nat.le_of_succ_le hμ.2⟩

@[simp]
theorem lambdaSub_zero (d n : ℕ) : lambdaSub d n 0 = lambdaSet d n := by ext μ; simp

/-- Every element of `lambdaSub d n j` is a two-part partition. -/
theorem mem_lambdaSub_isPartition {d n j : ℕ} {μ : ℕ × ℕ} (h : μ ∈ lambdaSub d n j) :
    IsPartition μ :=
  mem_lambdaSet_isPartition (mem_lambdaSub_iff.mp h).1

/-- Any inhabitant of `lambdaSub d n j` forces `j ≤ min (d / 2) n`. -/
theorem le_min_of_mem_lambdaSub {d n j : ℕ} {μ : ℕ × ℕ} (h : μ ∈ lambdaSub d n j) :
    j ≤ min (d / 2) n := by
  rw [mem_lambdaSub_iff, mem_lambdaSet_iff] at h; omega

/-- Above `min (d / 2) n`, the filtered subset `lambdaSub d n j` is empty. -/
theorem lambdaSub_eq_empty_of_lt {d n j : ℕ} (hj : min (d / 2) n < j) : lambdaSub d n j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro μ hμ; exact absurd (le_min_of_mem_lambdaSub hμ) (Nat.not_le_of_gt hj)

/-- `lambdaSub d n (j + 1)` is empty when `j = min (d / 2) n`. -/
theorem lambdaSub_succ_eq_empty_of_eq_min {d n j : ℕ} (hj : j = min (d / 2) n) :
    lambdaSub d n (j + 1) = ∅ :=
  lambdaSub_eq_empty_of_lt (by omega)

/-- Filtered dual subset `Λ_{d,n,j}^* = { ν ∈ Λ_{d,n}^* : ν.2 + j ≤ (ν.1 + ν.2) / 2 }`. -/
def dualLambdaSub (d n j : ℕ) : Finset (ℕ × ℕ) :=
  (dualLambdaSet d n).filter fun ν ↦ ν.2 + j ≤ (ν.1 + ν.2) / 2

@[simp, grind =]
theorem mem_dualLambdaSub_iff {d n j : ℕ} {ν : ℕ × ℕ} :
    ν ∈ dualLambdaSub d n j ↔ ν ∈ dualLambdaSet d n ∧ ν.2 + j ≤ (ν.1 + ν.2) / 2 :=
  Finset.mem_filter

/-- Membership in `dualLambdaSub d n j` expressed via `2 * j ≤ ν.1 - ν.2`. -/
theorem mem_dualLambdaSub_iff_two_mul_le {d n j : ℕ} {ν : ℕ × ℕ} :
    ν ∈ dualLambdaSub d n j ↔ ν ∈ dualLambdaSet d n ∧ 2 * j ≤ ν.1 - ν.2 := by
  rw [mem_dualLambdaSub_iff]
  constructor
  · rintro ⟨h1, h2⟩; have hp := (mem_dualLambdaSet_iff.mp h1).1; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; have hp := (mem_dualLambdaSet_iff.mp h1).1; exact ⟨h1, by omega⟩

/-- Inclusion `dualLambdaSub d n j ⊆ dualLambdaSet d n`. -/
theorem dualLambdaSub_subset_dualLambdaSet (d n j : ℕ) : dualLambdaSub d n j ⊆ dualLambdaSet d n :=
  Finset.filter_subset _ _

/-- Inclusion `dualLambdaSub d n (j + 1) ⊆ dualLambdaSub d n j`. -/
theorem dualLambdaSub_succ_subset (d n j : ℕ) :
    dualLambdaSub d n (j + 1) ⊆ dualLambdaSub d n j := by
  intro ν hν; rw [mem_dualLambdaSub_iff] at hν ⊢; exact ⟨hν.1, by omega⟩

@[simp]
theorem dualLambdaSub_zero (d n : ℕ) : dualLambdaSub d n 0 = dualLambdaSet d n := by
  ext ν; rw [mem_dualLambdaSub_iff_two_mul_le]; simp

/-- Every element of `dualLambdaSub d n j` is a two-part partition. -/
theorem mem_dualLambdaSub_isPartition {d n j : ℕ} {ν : ℕ × ℕ} (h : ν ∈ dualLambdaSub d n j) :
    IsPartition ν :=
  mem_dualLambdaSet_isPartition (mem_dualLambdaSub_iff.mp h).1

/-- Any inhabitant of `dualLambdaSub d n j` forces `j ≤ min (d / 2) n`. -/
theorem le_min_of_mem_dualLambdaSub {d n j : ℕ} {ν : ℕ × ℕ} (h : ν ∈ dualLambdaSub d n j) :
    j ≤ min (d / 2) n := by
  rw [mem_dualLambdaSub_iff, mem_dualLambdaSet_iff] at h; omega

/-- Above `min (d / 2) n`, the filtered dual subset `dualLambdaSub d n j` is empty. -/
theorem dualLambdaSub_eq_empty_of_lt {d n j : ℕ} (hj : min (d / 2) n < j) :
    dualLambdaSub d n j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ν hν; exact absurd (le_min_of_mem_dualLambdaSub hν) (Nat.not_le_of_gt hj)

/-- `dualLambdaSub d n (j + 1)` is empty when `j = min (d / 2) n`. -/
theorem dualLambdaSub_succ_eq_empty_of_eq_min {d n j : ℕ} (hj : j = min (d / 2) n) :
    dualLambdaSub d n (j + 1) = ∅ :=
  dualLambdaSub_eq_empty_of_lt (by omega)

/-- Boundary subset `∂Λ_{d,n,j} = { (μ₁, j) : j ≤ μ₁ ≤ d - j }`. -/
def boundaryLambda (d _n j : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc j (d - j)).map ⟨fun μ₁ ↦ (μ₁, j), fun _ _ h ↦ by injection h⟩

@[simp, grind =]
theorem mem_boundaryLambda_iff {d n j : ℕ} {μ : ℕ × ℕ} :
    μ ∈ boundaryLambda d n j ↔ j ≤ μ.1 ∧ μ.1 ≤ d - j ∧ μ.2 = j := by
  simp only [boundaryLambda, Finset.mem_map, Finset.mem_Icc]
  constructor
  · rintro ⟨μ₁, ⟨h1, h2⟩, h⟩; change (μ₁, j) = μ at h; subst h; exact ⟨h1, h2, rfl⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨μ.1, ⟨h1, h2⟩, Prod.ext rfl h3.symm⟩

/-- Every element of `boundaryLambda d n j` is a two-part partition. -/
theorem mem_boundaryLambda_isPartition {d n j : ℕ} {μ : ℕ × ℕ} (h : μ ∈ boundaryLambda d n j) :
    IsPartition μ := by rw [mem_boundaryLambda_iff] at h; rw [isPartition_iff]; omega

/-- Inclusion `boundaryLambda d n j ⊆ lambdaSub d n j` for `j ≤ min (d / 2) n`. -/
theorem boundaryLambda_subset_lambdaSub {d n j : ℕ} (hj : j ≤ min (d / 2) n) :
    boundaryLambda d n j ⊆ lambdaSub d n j := by
  intro μ hμ; rw [mem_boundaryLambda_iff] at hμ; rw [mem_lambdaSub_iff, mem_lambdaSet_iff]
  have hjn : j ≤ n := hj.trans (min_le_right _ _); exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩

/-- Cardinality of `boundaryLambda d n j`. -/
theorem card_boundaryLambda (d n j : ℕ) : (boundaryLambda d n j).card = d + 1 - 2 * j := by
  rw [boundaryLambda, Finset.card_map, Nat.card_Icc]; omega

/-- Disjointness of `lambdaSub d n (j + 1)` and `boundaryLambda d n j`. -/
theorem disjoint_lambdaSub_boundaryLambda (d n j : ℕ) :
    Disjoint (lambdaSub d n (j + 1)) (boundaryLambda d n j) := by
  rw [Finset.disjoint_left]; intro μ h1 h2
  rw [mem_lambdaSub_iff] at h1; rw [mem_boundaryLambda_iff] at h2; omega

/-- Partition decomposition `Λ_{d,n,j} = Λ_{d,n,j+1} ∪ ∂Λ_{d,n,j}` for `j ≤ min (d / 2) n`. -/
theorem lambdaSub_eq_union_boundaryLambda {d n j : ℕ} (hj : j ≤ min (d / 2) n) :
    lambdaSub d n j = lambdaSub d n (j + 1) ∪ boundaryLambda d n j := by
  ext μ; simp only [Finset.mem_union, mem_lambdaSub_iff, mem_lambdaSet_iff, mem_boundaryLambda_iff]
  have hjn : j ≤ n := hj.trans (min_le_right _ _); omega

/-- At `j = min (d / 2) n`, `lambdaSub d n j` equals `boundaryLambda d n j`. -/
theorem lambdaSub_eq_boundaryLambda_of_eq_min {d n j : ℕ} (hj : j = min (d / 2) n) :
    lambdaSub d n j = boundaryLambda d n j := by
  rw [lambdaSub_eq_union_boundaryLambda (le_of_eq hj),
    lambdaSub_succ_eq_empty_of_eq_min hj, Finset.empty_union]

/-- Dual boundary subset `∂Λ_{d,n,j}^* = { (k - k / 2 + j, k / 2 - j) : 2 * j ≤ k ≤ d }`. -/
def boundaryDualLambda (d _n j : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc (2 * j) d).image fun k ↦ (k - k / 2 + j, k / 2 - j)

@[simp, grind =]
theorem mem_boundaryDualLambda_iff {d n j : ℕ} {ν : ℕ × ℕ} :
    ν ∈ boundaryDualLambda d n j ↔ ∃ k, 2 * j ≤ k ∧ k ≤ d ∧ (k - k / 2 + j, k / 2 - j) = ν := by
  simp only [boundaryDualLambda, Finset.mem_image, Finset.mem_Icc]
  exact ⟨fun ⟨k, ⟨hk1, hk2⟩, h⟩ ↦ ⟨k, hk1, hk2, h⟩, fun ⟨k, hk1, hk2, h⟩ ↦ ⟨k, ⟨hk1, hk2⟩, h⟩⟩

/-- Characterization of `boundaryDualLambda d n j` by `ν.2 + j = (ν.1 + ν.2) / 2`. -/
theorem mem_boundaryDualLambda_iff_eq {d n j : ℕ} {ν : ℕ × ℕ} :
    ν ∈ boundaryDualLambda d n j ↔ ν.2 ≤ ν.1 ∧ ν.1 + ν.2 ≤ d ∧ ν.2 + j = (ν.1 + ν.2) / 2 := by
  rw [mem_boundaryDualLambda_iff]
  exact ⟨fun ⟨k, hk1, hk2, h⟩ ↦ by subst h; exact ⟨by omega, by omega, by omega⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨ν.1 + ν.2, by omega, h2, Prod.ext (by omega) (by omega)⟩⟩

/-- Every element of `boundaryDualLambda d n j` is a two-part partition. -/
theorem mem_boundaryDualLambda_isPartition {d n j : ℕ} {ν : ℕ × ℕ}
    (h : ν ∈ boundaryDualLambda d n j) : IsPartition ν :=
  (mem_boundaryDualLambda_iff_eq.mp h).1

/-- Every `ν ∈ boundaryDualLambda d n j` satisfies `(ν.1 - ν.2) / 2 = j`. -/
theorem div_two_sub_eq_of_mem_boundaryDualLambda {d n j : ℕ} {ν : ℕ × ℕ}
    (h : ν ∈ boundaryDualLambda d n j) : (ν.1 - ν.2) / 2 = j := by
  rw [mem_boundaryDualLambda_iff_eq] at h; omega

/-- Inclusion `boundaryDualLambda d n j ⊆ dualLambdaSub d n j` for `j ≤ min (d / 2) n`. -/
theorem boundaryDualLambda_subset_dualLambdaSub {d n j : ℕ} (hj : j ≤ min (d / 2) n) :
    boundaryDualLambda d n j ⊆ dualLambdaSub d n j := by
  intro ν hν; rw [mem_boundaryDualLambda_iff_eq] at hν
  rw [mem_dualLambdaSub_iff, mem_dualLambdaSet_iff]
  have hjn : j ≤ n := hj.trans (min_le_right _ _); exact ⟨⟨hν.1, hν.2.1, by omega⟩, le_of_eq hν.2.2⟩

/-- Cardinality of `boundaryDualLambda d n j`. -/
theorem card_boundaryDualLambda (d n j : ℕ) : (boundaryDualLambda d n j).card = d + 1 - 2 * j := by
  rw [boundaryDualLambda, Finset.card_image_of_injOn, Nat.card_Icc]
  intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.coe_Icc, Set.mem_Icc] at hk₁ hk₂
  have hfst : k₁ - k₁ / 2 + j = k₂ - k₂ / 2 + j := congrArg Prod.fst h
  have hsnd : k₁ / 2 - j = k₂ / 2 - j := congrArg Prod.snd h
  omega

/-- Disjointness of `dualLambdaSub d n (j + 1)` and `boundaryDualLambda d n j`. -/
theorem disjoint_dualLambdaSub_boundaryDualLambda (d n j : ℕ) :
    Disjoint (dualLambdaSub d n (j + 1)) (boundaryDualLambda d n j) := by
  rw [Finset.disjoint_left]; intro ν h1 h2
  rw [mem_dualLambdaSub_iff] at h1; rw [mem_boundaryDualLambda_iff_eq] at h2; omega

/-- Partition decomposition `Λ_{d,n,j}^* = Λ_{d,n,j+1}^* ∪ ∂Λ_{d,n,j}^*` for `j ≤ min (d / 2) n`. -/
theorem dualLambdaSub_eq_union_boundaryDualLambda {d n j : ℕ} (hj : j ≤ min (d / 2) n) :
    dualLambdaSub d n j = dualLambdaSub d n (j + 1) ∪ boundaryDualLambda d n j := by
  ext ν; simp only [Finset.mem_union, mem_dualLambdaSub_iff, mem_dualLambdaSet_iff,
    mem_boundaryDualLambda_iff_eq]
  have hjn : j ≤ n := hj.trans (min_le_right _ _); omega

/-- At `j = min (d / 2) n`, `dualLambdaSub d n j` equals `boundaryDualLambda d n j`. -/
theorem dualLambdaSub_eq_boundaryDualLambda_of_eq_min {d n j : ℕ} (hj : j = min (d / 2) n) :
    dualLambdaSub d n j = boundaryDualLambda d n j := by
  rw [dualLambdaSub_eq_union_boundaryDualLambda (le_of_eq hj),
    dualLambdaSub_succ_eq_empty_of_eq_min hj, Finset.empty_union]

/-- Inductive cardinality equality `|Λ_{d,n,j}| = |Λ_{d,n,j}^*|` for `j ≤ min (d / 2) n`. -/
theorem card_lambdaSub_eq_card_dualLambdaSub (d n j : ℕ) (hj : j ≤ min (d / 2) n) :
    (lambdaSub d n j).card = (dualLambdaSub d n j).card := by
  induction j with
  | zero =>
    simpa [lambdaSub_zero, dualLambdaSub_zero] using card_lambdaSet_eq_card_dualLambdaSet d n
  | succ j ih =>
    have hj_le := Nat.le_of_succ_le hj
    have hcL : (lambdaSub d n j).card =
        (lambdaSub d n (j + 1)).card + (boundaryLambda d n j).card := by
      rw [lambdaSub_eq_union_boundaryLambda hj_le,
        Finset.card_union_of_disjoint (disjoint_lambdaSub_boundaryLambda d n j)]
    have hcR : (dualLambdaSub d n j).card =
        (dualLambdaSub d n (j + 1)).card + (boundaryDualLambda d n j).card := by
      rw [dualLambdaSub_eq_union_boundaryDualLambda hj_le,
        Finset.card_union_of_disjoint (disjoint_dualLambdaSub_boundaryDualLambda d n j)]
    have hcb : (boundaryLambda d n j).card = (boundaryDualLambda d n j).card := by
      rw [card_boundaryLambda, card_boundaryDualLambda]
    have hprev := ih hj_le; omega

/-! ### Total orderings, sorted lists, and order-preserving bijections -/

/-- Total order `⪯` on `Λ_{d,n}` (and all `ℕ × ℕ`): `μ.2 < μ'.2` or `(μ.2 = μ'.2 ∧ μ.1 ≤ μ'.1)`. -/
def lambdaLE (μ μ' : ℕ × ℕ) : Prop := μ.2 < μ'.2 ∨ (μ.2 = μ'.2 ∧ μ.1 ≤ μ'.1)

theorem lambdaLE_iff (μ μ' : ℕ × ℕ) :
    lambdaLE μ μ' ↔ μ.2 < μ'.2 ∨ (μ.2 = μ'.2 ∧ μ.1 ≤ μ'.1) := Iff.rfl

/-- Decidability of `lambdaLE`. -/
instance instDecidableRelLambdaLE : DecidableRel lambdaLE :=
  fun μ μ' ↦ inferInstanceAs (Decidable (μ.2 < μ'.2 ∨ (μ.2 = μ'.2 ∧ μ.1 ≤ μ'.1)))

/-- Reflexivity of `lambdaLE`. -/
theorem lambdaLE_refl (μ : ℕ × ℕ) : lambdaLE μ μ := Or.inr ⟨rfl, le_rfl⟩

/-- `Std.Refl` instance for `lambdaLE`. -/
instance instStdReflLambdaLE : Std.Refl lambdaLE := ⟨lambdaLE_refl⟩

/-- Transitivity of `lambdaLE`. -/
theorem lambdaLE_trans {μ₁ μ₂ μ₃ : ℕ × ℕ} (h₁ : lambdaLE μ₁ μ₂) (h₂ : lambdaLE μ₂ μ₃) :
    lambdaLE μ₁ μ₃ := by rw [lambdaLE_iff] at h₁ h₂ ⊢; omega

/-- `IsTrans` instance for `lambdaLE`. -/
instance instIsTransLambdaLE : IsTrans (ℕ × ℕ) lambdaLE := ⟨fun _ _ _ ↦ lambdaLE_trans⟩

/-- Antisymmetry of `lambdaLE` on `ℕ × ℕ`. -/
theorem lambdaLE_antisymm {μ μ' : ℕ × ℕ} (h₁ : lambdaLE μ μ') (h₂ : lambdaLE μ' μ) :
    μ = μ' := by rw [lambdaLE_iff] at h₁ h₂; exact Prod.ext (by omega) (by omega)

/-- `Std.Antisymm` instance for `lambdaLE`. -/
instance instStdAntisymmLambdaLE : Std.Antisymm lambdaLE := ⟨fun _ _ ↦ lambdaLE_antisymm⟩

/-- Totality of `lambdaLE` on `ℕ × ℕ`. -/
theorem lambdaLE_total (μ μ' : ℕ × ℕ) : lambdaLE μ μ' ∨ lambdaLE μ' μ := by
  rw [lambdaLE_iff, lambdaLE_iff]; omega

/-- `Std.Total` instance for `lambdaLE`. -/
instance instStdTotalLambdaLE : Std.Total lambdaLE := ⟨lambdaLE_total⟩

/-- Every element of `boundaryLambda d n j` precedes every element of `lambdaSub d n (j + 1)`. -/
theorem lambdaLE_of_mem_boundaryLambda_of_mem_lambdaSub {d n j : ℕ} {μ μ' : ℕ × ℕ}
    (hμ : μ ∈ boundaryLambda d n j) (hμ' : μ' ∈ lambdaSub d n (j + 1)) :
    lambdaLE μ μ' ∧ ¬ lambdaLE μ' μ := by
  rw [mem_boundaryLambda_iff] at hμ; rw [mem_lambdaSub_iff] at hμ'
  rw [lambdaLE_iff, lambdaLE_iff]; omega

/-- Preorder `⩽` on `Λ_{d,n}^*` (and all `ℕ × ℕ`), antisymmetric on two-part partitions. -/
def dualLambdaLE (ν ν' : ℕ × ℕ) : Prop :=
  (ν.1 - ν.2) / 2 < (ν'.1 - ν'.2) / 2 ∨
    ((ν.1 - ν.2) / 2 = (ν'.1 - ν'.2) / 2 ∧ ν.1 + ν.2 ≤ ν'.1 + ν'.2)

theorem dualLambdaLE_iff (ν ν' : ℕ × ℕ) :
    dualLambdaLE ν ν' ↔ (ν.1 - ν.2) / 2 < (ν'.1 - ν'.2) / 2 ∨
      ((ν.1 - ν.2) / 2 = (ν'.1 - ν'.2) / 2 ∧ ν.1 + ν.2 ≤ ν'.1 + ν'.2) := Iff.rfl

/-- Decidability of `dualLambdaLE`. -/
instance instDecidableRelDualLambdaLE : DecidableRel dualLambdaLE :=
  fun ν ν' ↦ inferInstanceAs (Decidable ((ν.1 - ν.2) / 2 < (ν'.1 - ν'.2) / 2 ∨
    ((ν.1 - ν.2) / 2 = (ν'.1 - ν'.2) / 2 ∧ ν.1 + ν.2 ≤ ν'.1 + ν'.2)))

/-- Reflexivity of `dualLambdaLE`. -/
theorem dualLambdaLE_refl (ν : ℕ × ℕ) : dualLambdaLE ν ν := Or.inr ⟨rfl, le_rfl⟩

/-- `Std.Refl` instance for `dualLambdaLE`. -/
instance instStdReflDualLambdaLE : Std.Refl dualLambdaLE := ⟨dualLambdaLE_refl⟩

/-- Transitivity of `dualLambdaLE`. -/
theorem dualLambdaLE_trans {ν₁ ν₂ ν₃ : ℕ × ℕ}
    (h₁ : dualLambdaLE ν₁ ν₂) (h₂ : dualLambdaLE ν₂ ν₃) : dualLambdaLE ν₁ ν₃ := by
  rw [dualLambdaLE_iff] at h₁ h₂ ⊢; omega

/-- `IsTrans` instance for `dualLambdaLE`. -/
instance instIsTransDualLambdaLE : IsTrans (ℕ × ℕ) dualLambdaLE :=
  ⟨fun _ _ _ ↦ dualLambdaLE_trans⟩

/-- Totality of `dualLambdaLE` on `ℕ × ℕ`. -/
theorem dualLambdaLE_total (ν ν' : ℕ × ℕ) : dualLambdaLE ν ν' ∨ dualLambdaLE ν' ν := by
  rw [dualLambdaLE_iff, dualLambdaLE_iff]; omega

/-- `Std.Total` instance for `dualLambdaLE`. -/
instance instStdTotalDualLambdaLE : Std.Total dualLambdaLE := ⟨dualLambdaLE_total⟩

/-- Antisymmetry of `dualLambdaLE` restricted to two-part partitions. -/
theorem dualLambdaLE_antisymm {ν ν' : ℕ × ℕ} (hν : IsPartition ν) (hν' : IsPartition ν')
    (h₁ : dualLambdaLE ν ν') (h₂ : dualLambdaLE ν' ν) : ν = ν' := by
  rw [isPartition_iff] at hν hν'; rw [dualLambdaLE_iff] at h₁ h₂
  exact Prod.ext (by omega) (by omega)

/-- Every element of `boundaryDualLambda d n j` precedes every element of
`dualLambdaSub d n (j + 1)`. -/
theorem dualLambdaLE_of_mem_boundaryDualLambda_of_mem_dualLambdaSub {d n j : ℕ} {ν ν' : ℕ × ℕ}
    (hν : ν ∈ boundaryDualLambda d n j) (hν' : ν' ∈ dualLambdaSub d n (j + 1)) :
    dualLambdaLE ν ν' ∧ ¬ dualLambdaLE ν' ν := by
  have hb := div_two_sub_eq_of_mem_boundaryDualLambda hν
  rw [mem_dualLambdaSub_iff_two_mul_le] at hν'; rw [dualLambdaLE_iff, dualLambdaLE_iff]; omega

/-- Canonical sorted list of `lambdaSet d n` under `lambdaLE`. -/
def lambdaSort (d n : ℕ) : List (ℕ × ℕ) := (lambdaSet d n).sort lambdaLE

/-- `lambdaSort d n` is sorted pairwise by `lambdaLE`. -/
theorem pairwise_lambdaSort (d n : ℕ) : (lambdaSort d n).Pairwise lambdaLE :=
  (lambdaSet d n).pairwise_sort lambdaLE

/-- `lambdaSort d n` has no duplicate elements. -/
theorem nodup_lambdaSort (d n : ℕ) : (lambdaSort d n).Nodup := (lambdaSet d n).sort_nodup lambdaLE

@[simp]
theorem mem_lambdaSort_iff {d n : ℕ} {μ : ℕ × ℕ} : μ ∈ lambdaSort d n ↔ μ ∈ lambdaSet d n :=
  (lambdaSet d n).mem_sort lambdaLE

@[simp]
theorem length_lambdaSort (d n : ℕ) : (lambdaSort d n).length = (lambdaSet d n).card :=
  (lambdaSet d n).length_sort lambdaLE

/-- Canonical sorted list of `lambdaSub d n j` under `lambdaLE`. -/
def lambdaSubSort (d n j : ℕ) : List (ℕ × ℕ) := (lambdaSub d n j).sort lambdaLE

/-- `lambdaSubSort d n j` is sorted pairwise by `lambdaLE`. -/
theorem pairwise_lambdaSubSort (d n j : ℕ) : (lambdaSubSort d n j).Pairwise lambdaLE :=
  (lambdaSub d n j).pairwise_sort lambdaLE

/-- `lambdaSubSort d n j` has no duplicate elements. -/
theorem nodup_lambdaSubSort (d n j : ℕ) : (lambdaSubSort d n j).Nodup :=
  (lambdaSub d n j).sort_nodup lambdaLE

@[simp]
theorem mem_lambdaSubSort_iff {d n j : ℕ} {μ : ℕ × ℕ} :
    μ ∈ lambdaSubSort d n j ↔ μ ∈ lambdaSub d n j :=
  (lambdaSub d n j).mem_sort lambdaLE

@[simp]
theorem length_lambdaSubSort (d n j : ℕ) :
    (lambdaSubSort d n j).length = (lambdaSub d n j).card :=
  (lambdaSub d n j).length_sort lambdaLE

@[simp]
theorem lambdaSubSort_zero (d n : ℕ) : lambdaSubSort d n 0 = lambdaSort d n := by
  simp [lambdaSubSort, lambdaSort]

/-- Sorts any finset of two-part partitions by `dualLambdaLE`. -/
def sortDualLambda (s : Finset (ℕ × ℕ)) (hs : ∀ ν ∈ s, IsPartition ν) : List (ℕ × ℕ) :=
  (@Finset.sort _ s.attach (fun a b ↦ dualLambdaLE a.1 b.1)
    (fun _ _ ↦ inferInstance)
    ⟨fun _ _ _ ↦ dualLambdaLE_trans⟩
    ⟨fun a b h₁ h₂ ↦ Subtype.ext (dualLambdaLE_antisymm (hs a.1 a.2) (hs b.1 b.2) h₁ h₂)⟩
    ⟨fun a b ↦ dualLambdaLE_total a.1 b.1⟩).map Subtype.val

private lemma sortDualLambda_spec (s : Finset (ℕ × ℕ)) (hs : ∀ ν ∈ s, IsPartition ν) :
    (sortDualLambda s hs).Pairwise dualLambdaLE ∧ (sortDualLambda s hs).Nodup ∧
      (∀ ν, ν ∈ sortDualLambda s hs ↔ ν ∈ s) ∧ (sortDualLambda s hs).length = s.card := by
  let r : ↥s → ↥s → Prop := fun a b ↦ dualLambdaLE a.1 b.1
  let d : DecidableRel r := fun _ _ ↦ inferInstance
  let t : IsTrans ↥s r := ⟨fun _ _ _ ↦ dualLambdaLE_trans⟩
  let a : Std.Antisymm r :=
    ⟨fun x y h₁ h₂ ↦ Subtype.ext (dualLambdaLE_antisymm (hs x.1 x.2) (hs y.1 y.2) h₁ h₂)⟩
  let tot : Std.Total r := ⟨fun x y ↦ dualLambdaLE_total x.1 y.1⟩
  have hraw : sortDualLambda s hs = (@Finset.sort _ s.attach r d t a tot).map Subtype.val := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hraw, List.pairwise_map]; exact @Finset.pairwise_sort _ s.attach r d t a tot
  · rw [hraw]; exact (@Finset.sort_nodup _ s.attach r d t a tot).map Subtype.val_injective
  · intro ν; rw [hraw, List.mem_map]
    exact ⟨fun ⟨x, _, hx⟩ ↦ hx ▸ x.2, fun hν ↦ ⟨⟨ν, hν⟩,
      (@Finset.mem_sort _ s.attach r d t a tot _).mpr (Finset.mem_attach s ⟨ν, hν⟩), rfl⟩⟩
  · rw [hraw, List.length_map, @Finset.length_sort _ s.attach r d t a tot, Finset.card_attach]

private theorem eq_sortDualLambda_of_pairwise {s : Finset (ℕ × ℕ)} (hs : ∀ ν ∈ s, IsPartition ν)
    {l : List (ℕ × ℕ)} (hnodup : l.Nodup) (hmem : ∀ ν, ν ∈ l ↔ ν ∈ s)
    (hpw : l.Pairwise dualLambdaLE) : l = sortDualLambda s hs := by
  have hspec := sortDualLambda_spec s hs
  have hperm : List.Perm l (sortDualLambda s hs) :=
    (List.perm_ext_iff_of_nodup hnodup hspec.2.1).mpr fun ν ↦ by rw [hmem, hspec.2.2.1]
  exact hperm.eq_of_pairwise (fun x y hx hy h₁ h₂ ↦
    dualLambdaLE_antisymm (hs x ((hmem x).mp hx)) (hs y ((hspec.2.2.1 y).mp hy)) h₁ h₂)
    hpw hspec.1

/-- Canonical sorted list of `dualLambdaSet d n` under `dualLambdaLE`. -/
def dualLambdaSort (d n : ℕ) : List (ℕ × ℕ) :=
  sortDualLambda (dualLambdaSet d n) fun _ ↦ mem_dualLambdaSet_isPartition

/-- `dualLambdaSort d n` is sorted pairwise by `dualLambdaLE`. -/
theorem pairwise_dualLambdaSort (d n : ℕ) : (dualLambdaSort d n).Pairwise dualLambdaLE :=
  (sortDualLambda_spec _ _).1

/-- `dualLambdaSort d n` has no duplicate elements. -/
theorem nodup_dualLambdaSort (d n : ℕ) : (dualLambdaSort d n).Nodup := (sortDualLambda_spec _ _).2.1

@[simp]
theorem mem_dualLambdaSort_iff {d n : ℕ} {ν : ℕ × ℕ} :
    ν ∈ dualLambdaSort d n ↔ ν ∈ dualLambdaSet d n :=
  (sortDualLambda_spec _ _).2.2.1 ν

@[simp]
theorem length_dualLambdaSort (d n : ℕ) :
    (dualLambdaSort d n).length = (dualLambdaSet d n).card :=
  (sortDualLambda_spec _ _).2.2.2

/-- Canonical sorted list of `dualLambdaSub d n j` under `dualLambdaLE`. -/
def dualLambdaSubSort (d n j : ℕ) : List (ℕ × ℕ) :=
  sortDualLambda (dualLambdaSub d n j) fun _ ↦ mem_dualLambdaSub_isPartition

/-- `dualLambdaSubSort d n j` is sorted pairwise by `dualLambdaLE`. -/
theorem pairwise_dualLambdaSubSort (d n j : ℕ) :
    (dualLambdaSubSort d n j).Pairwise dualLambdaLE :=
  (sortDualLambda_spec _ _).1

/-- `dualLambdaSubSort d n j` has no duplicate elements. -/
theorem nodup_dualLambdaSubSort (d n j : ℕ) : (dualLambdaSubSort d n j).Nodup :=
  (sortDualLambda_spec _ _).2.1

@[simp]
theorem mem_dualLambdaSubSort_iff {d n j : ℕ} {ν : ℕ × ℕ} :
    ν ∈ dualLambdaSubSort d n j ↔ ν ∈ dualLambdaSub d n j :=
  (sortDualLambda_spec _ _).2.2.1 ν

@[simp]
theorem length_dualLambdaSubSort (d n j : ℕ) :
    (dualLambdaSubSort d n j).length = (dualLambdaSub d n j).card :=
  (sortDualLambda_spec _ _).2.2.2

@[simp]
theorem dualLambdaSubSort_zero (d n : ℕ) : dualLambdaSubSort d n 0 = dualLambdaSort d n := by
  refine eq_sortDualLambda_of_pairwise (fun _ ↦ mem_dualLambdaSet_isPartition)
    (nodup_dualLambdaSubSort d n 0) (fun ν ↦ ?_) (pairwise_dualLambdaSubSort d n 0)
  simp

/-- Boundary-first decomposition of `lambdaSubSort d n j` for `j ≤ min (d / 2) n`. -/
theorem lambdaSubSort_eq_boundary_append {d n j : ℕ} (hj : j ≤ min (d / 2) n) :
    lambdaSubSort d n j =
      (List.range (d + 1 - 2 * j)).map (fun m ↦ (j + m, j)) ++ lambdaSubSort d n (j + 1) := by
  set b := (List.range (d + 1 - 2 * j)).map fun m ↦ (j + m, j)
  have hb_nodup : b.Nodup := List.nodup_range.map fun _ _ h ↦ by injection h with hfst _; omega
  have hb_mem : ∀ μ, μ ∈ b ↔ μ ∈ boundaryLambda d n j := by
    intro μ; simp only [b, List.mem_map, List.mem_range, mem_boundaryLambda_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ by subst h; exact ⟨by omega, by omega, rfl⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨μ.1 - j, by omega, Prod.ext (by omega) h3.symm⟩⟩
  have hb_pw : b.Pairwise lambdaLE := by
    rw [List.pairwise_map]; exact List.pairwise_lt_range.imp fun {x y} hxy ↦ Or.inr ⟨rfl, by omega⟩
  have hdisj : List.Disjoint b (lambdaSubSort d n (j + 1)) := fun μ h1 h2 ↦
    (Finset.disjoint_left.mp (disjoint_lambdaSub_boundaryLambda d n j))
      (mem_lambdaSubSort_iff.mp h2) ((hb_mem μ).mp h1)
  have hpw : (b ++ lambdaSubSort d n (j + 1)).Pairwise lambdaLE :=
    List.pairwise_append.mpr ⟨hb_pw, pairwise_lambdaSubSort d n (j + 1), fun μ hμ μ' hμ' ↦
      (lambdaLE_of_mem_boundaryLambda_of_mem_lambdaSub ((hb_mem μ).mp hμ)
        (mem_lambdaSubSort_iff.mp hμ')).1⟩
  have hperm : List.Perm (b ++ lambdaSubSort d n (j + 1)) (lambdaSubSort d n j) := by
    refine (List.perm_ext_iff_of_nodup (hb_nodup.append (nodup_lambdaSubSort d n (j + 1)) hdisj)
      (nodup_lambdaSubSort d n j)).mpr fun μ ↦ ?_
    rw [List.mem_append, hb_mem, mem_lambdaSubSort_iff, mem_lambdaSubSort_iff,
      lambdaSub_eq_union_boundaryLambda hj, Finset.mem_union]; tauto
  exact hperm.symm.eq_of_pairwise' (pairwise_lambdaSubSort d n j) hpw

/-- Boundary-first decomposition of `dualLambdaSubSort d n j` for `j ≤ min (d / 2) n`. -/
theorem dualLambdaSubSort_eq_boundary_append {d n j : ℕ} (hj : j ≤ min (d / 2) n) :
    dualLambdaSubSort d n j =
      (List.range (d + 1 - 2 * j)).map (fun m ↦ (2 * j + m - m / 2, m / 2)) ++
        dualLambdaSubSort d n (j + 1) := by
  set b := (List.range (d + 1 - 2 * j)).map fun m ↦ (2 * j + m - m / 2, m / 2)
  have hb_nodup : b.Nodup := by
    refine List.nodup_range.map fun x y h ↦ ?_
    have hfst : 2 * j + x - x / 2 = 2 * j + y - y / 2 := congrArg Prod.fst h
    have hsnd : x / 2 = y / 2 := congrArg Prod.snd h; omega
  have hb_mem : ∀ ν, ν ∈ b ↔ ν ∈ boundaryDualLambda d n j := by
    intro ν; simp only [b, List.mem_map, List.mem_range, mem_boundaryDualLambda_iff_eq]
    exact ⟨fun ⟨m, hm, h⟩ ↦ by subst h; exact ⟨by omega, by omega, by omega⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨ν.1 + ν.2 - 2 * j, by omega, Prod.ext (by omega) (by omega)⟩⟩
  have hb_pw : b.Pairwise dualLambdaLE := by
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun {x y} hxy ↦ Or.inr ⟨by omega, by omega⟩
  have hdisj : List.Disjoint b (dualLambdaSubSort d n (j + 1)) := fun ν h1 h2 ↦
    (Finset.disjoint_left.mp (disjoint_dualLambdaSub_boundaryDualLambda d n j))
      (mem_dualLambdaSubSort_iff.mp h2) ((hb_mem ν).mp h1)
  have hpw : (b ++ dualLambdaSubSort d n (j + 1)).Pairwise dualLambdaLE :=
    List.pairwise_append.mpr ⟨hb_pw, pairwise_dualLambdaSubSort d n (j + 1), fun ν hν ν' hν' ↦
      (dualLambdaLE_of_mem_boundaryDualLambda_of_mem_dualLambdaSub ((hb_mem ν).mp hν)
        (mem_dualLambdaSubSort_iff.mp hν')).1⟩
  have hmem : ∀ ν, ν ∈ b ++ dualLambdaSubSort d n (j + 1) ↔ ν ∈ dualLambdaSub d n j := by
    intro ν; rw [List.mem_append, hb_mem, mem_dualLambdaSubSort_iff,
      dualLambdaSub_eq_union_boundaryDualLambda hj, Finset.mem_union]; tauto
  exact (eq_sortDualLambda_of_pairwise (fun _ ↦ mem_dualLambdaSub_isPartition)
    (hb_nodup.append (nodup_dualLambdaSubSort d n (j + 1)) hdisj) hmem hpw).symm

/-- Builds an equivalence `Fin s.card ≃ ↥s` from a nodup list enumerating `s`. -/
def listOrderEquiv {s : Finset (ℕ × ℕ)} (l : List (ℕ × ℕ))
    (hlen : l.length = s.card) (hnodup : l.Nodup) (hmem : ∀ x, x ∈ l ↔ x ∈ s) :
    Fin s.card ≃ ↥s where
  toFun i := ⟨l[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm), (hmem _).mp (List.getElem_mem _)⟩
  invFun x :=
    ⟨l.idxOf x.1, Nat.lt_of_lt_of_eq (List.idxOf_lt_length_iff.mpr ((hmem _).mpr x.2)) hlen⟩
  left_inv i := Fin.ext (hnodup.idxOf_getElem i.1 (Nat.lt_of_lt_of_eq i.2 hlen.symm))
  right_inv x := Subtype.ext (List.getElem_idxOf
    (List.idxOf_lt_length_iff.mpr ((hmem _).mpr x.2)))

private theorem listOrderEquiv_apply_val {s : Finset (ℕ × ℕ)} (l : List (ℕ × ℕ))
    (hlen : l.length = s.card) (hnodup : l.Nodup) (hmem : ∀ x, x ∈ l ↔ x ∈ s) (i : Fin s.card) :
    (listOrderEquiv l hlen hnodup hmem i).1 = l[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm) := rfl

private theorem listOrderEquiv_le_iff {s : Finset (ℕ × ℕ)} {l : List (ℕ × ℕ)}
    {hlen : l.length = s.card} {hnodup : l.Nodup} {hmem : ∀ x, x ∈ l ↔ x ∈ s}
    {r : ℕ × ℕ → ℕ × ℕ → Prop} (hpw : l.Pairwise r)
    (hrefl : ∀ x ∈ s, r x x) (hanti : ∀ x ∈ s, ∀ y ∈ s, r x y → r y x → x = y)
    (i j : Fin s.card) :
    r (listOrderEquiv l hlen hnodup hmem i).1 (listOrderEquiv l hlen hnodup hmem j).1 ↔ i ≤ j := by
  let e := listOrderEquiv l hlen hnodup hmem
  constructor
  · intro hij; by_contra hlt; have hji : j < i := lt_of_not_ge hlt
    have hrji := (List.pairwise_iff_getElem.mp hpw) j.1 i.1
      (Nat.lt_of_lt_of_eq j.2 hlen.symm) (Nat.lt_of_lt_of_eq i.2 hlen.symm) hji
    exact ne_of_gt hji (e.injective (Subtype.ext (hanti _ (e i).2 _ (e j).2 hij hrji)))
  · intro hij; rcases lt_or_eq_of_le hij with hlt | rfl
    · exact (List.pairwise_iff_getElem.mp hpw) i.1 j.1
        (Nat.lt_of_lt_of_eq i.2 hlen.symm) (Nat.lt_of_lt_of_eq j.2 hlen.symm) hlt
    · exact hrefl _ (e i).2

private lemma getElem_eq_of_list_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : ℕ}
    (h₁ : i < l₁.length) (h₂ : i < l₂.length) : l₁[i]'h₁ = l₂[i]'h₂ := by subst h; rfl

/-- Order-preserving enumeration of `lambdaSet d n` under `lambdaLE`. -/
def lambdaOrderEquiv (d n : ℕ) : Fin (lambdaSet d n).card ≃ ↥(lambdaSet d n) :=
  listOrderEquiv (lambdaSort d n) (length_lambdaSort d n) (nodup_lambdaSort d n)
    fun _ ↦ mem_lambdaSort_iff

theorem lambdaOrderEquiv_apply_val {d n : ℕ} (i : Fin (lambdaSet d n).card) :
    (lambdaOrderEquiv d n i).1 = (lambdaSort d n)[i.1]'(by simp) := rfl

/-- `lambdaOrderEquiv d n` is order-preserving with respect to `lambdaLE`. -/
theorem lambdaLE_lambdaOrderEquiv_iff {d n : ℕ} (i j : Fin (lambdaSet d n).card) :
    lambdaLE (lambdaOrderEquiv d n i).1 (lambdaOrderEquiv d n j).1 ↔ i ≤ j :=
  listOrderEquiv_le_iff (pairwise_lambdaSort d n) (fun x _ ↦ lambdaLE_refl x)
    (fun _ _ _ _ ↦ lambdaLE_antisymm) i j

/-- Order-preserving enumeration of `dualLambdaSet d n` under `dualLambdaLE`. -/
def dualLambdaOrderEquiv (d n : ℕ) : Fin (dualLambdaSet d n).card ≃ ↥(dualLambdaSet d n) :=
  listOrderEquiv (dualLambdaSort d n) (length_dualLambdaSort d n) (nodup_dualLambdaSort d n)
    fun _ ↦ mem_dualLambdaSort_iff

theorem dualLambdaOrderEquiv_apply_val {d n : ℕ} (i : Fin (dualLambdaSet d n).card) :
    (dualLambdaOrderEquiv d n i).1 = (dualLambdaSort d n)[i.1]'(by simp) := rfl

/-- `dualLambdaOrderEquiv d n` is order-preserving with respect to `dualLambdaLE`. -/
theorem dualLambdaLE_dualLambdaOrderEquiv_iff {d n : ℕ} (i j : Fin (dualLambdaSet d n).card) :
    dualLambdaLE (dualLambdaOrderEquiv d n i).1 (dualLambdaOrderEquiv d n j).1 ↔ i ≤ j :=
  listOrderEquiv_le_iff (pairwise_dualLambdaSort d n) (fun x _ ↦ dualLambdaLE_refl x)
    (fun _ hx _ hy ↦ dualLambdaLE_antisymm (mem_dualLambdaSet_isPartition hx)
      (mem_dualLambdaSet_isPartition hy)) i j

/-- Order-preserving bijection `↥(lambdaSet d n) ≃ ↥(dualLambdaSet d n)`. -/
def lambdaEquivDualLambda (d n : ℕ) : ↥(lambdaSet d n) ≃ ↥(dualLambdaSet d n) :=
  (lambdaOrderEquiv d n).symm.trans
    ((⟨Fin.cast (card_lambdaSet_eq_card_dualLambdaSet d n),
        Fin.cast (card_lambdaSet_eq_card_dualLambdaSet d n).symm,
        fun _ ↦ rfl, fun _ ↦ rfl⟩ :
        Fin (lambdaSet d n).card ≃ Fin (dualLambdaSet d n).card).trans
      (dualLambdaOrderEquiv d n))

/-- `lambdaEquivDualLambda d n` preserves order from `lambdaLE` to `dualLambdaLE`. -/
theorem dualLambdaLE_lambdaEquivDualLambda_iff {d n : ℕ} (μ μ' : ↥(lambdaSet d n)) :
    dualLambdaLE (lambdaEquivDualLambda d n μ).1 (lambdaEquivDualLambda d n μ').1 ↔
      lambdaLE μ.1 μ'.1 := by
  simp only [lambdaEquivDualLambda, Equiv.trans_apply, Equiv.coe_fn_mk,
    dualLambdaLE_dualLambdaOrderEquiv_iff]
  rw [Fin.cast_le_cast, ← lambdaLE_lambdaOrderEquiv_iff]; simp

/-- Order-preserving enumeration of `lambdaSub d n j` under `lambdaLE`. -/
def lambdaSubOrderEquiv (d n j : ℕ) : Fin (lambdaSub d n j).card ≃ ↥(lambdaSub d n j) :=
  listOrderEquiv (lambdaSubSort d n j) (length_lambdaSubSort d n j) (nodup_lambdaSubSort d n j)
    fun _ ↦ mem_lambdaSubSort_iff

theorem lambdaSubOrderEquiv_apply_val {d n j : ℕ} (i : Fin (lambdaSub d n j).card) :
    (lambdaSubOrderEquiv d n j i).1 = (lambdaSubSort d n j)[i.1]'(by simp) := rfl

/-- `lambdaSubOrderEquiv d n k` is order-preserving with respect to `lambdaLE`. -/
theorem lambdaLE_lambdaSubOrderEquiv_iff {d n k : ℕ} (i j : Fin (lambdaSub d n k).card) :
    lambdaLE (lambdaSubOrderEquiv d n k i).1 (lambdaSubOrderEquiv d n k j).1 ↔ i ≤ j :=
  listOrderEquiv_le_iff (pairwise_lambdaSubSort d n k) (fun x _ ↦ lambdaLE_refl x)
    (fun _ _ _ _ ↦ lambdaLE_antisymm) i j

/-- Order-preserving enumeration of `dualLambdaSub d n j` under `dualLambdaLE`. -/
def dualLambdaSubOrderEquiv (d n j : ℕ) :
    Fin (dualLambdaSub d n j).card ≃ ↥(dualLambdaSub d n j) :=
  listOrderEquiv (dualLambdaSubSort d n j) (length_dualLambdaSubSort d n j)
    (nodup_dualLambdaSubSort d n j) fun _ ↦ mem_dualLambdaSubSort_iff

theorem dualLambdaSubOrderEquiv_apply_val {d n j : ℕ} (i : Fin (dualLambdaSub d n j).card) :
    (dualLambdaSubOrderEquiv d n j i).1 = (dualLambdaSubSort d n j)[i.1]'(by simp) := rfl

/-- `dualLambdaSubOrderEquiv d n k` is order-preserving with respect to `dualLambdaLE`. -/
theorem dualLambdaLE_dualLambdaSubOrderEquiv_iff {d n k : ℕ}
    (i j : Fin (dualLambdaSub d n k).card) :
    dualLambdaLE (dualLambdaSubOrderEquiv d n k i).1 (dualLambdaSubOrderEquiv d n k j).1 ↔
      i ≤ j :=
  listOrderEquiv_le_iff (pairwise_dualLambdaSubSort d n k) (fun x _ ↦ dualLambdaLE_refl x)
    (fun _ hx _ hy ↦ dualLambdaLE_antisymm (mem_dualLambdaSub_isPartition hx)
      (mem_dualLambdaSub_isPartition hy)) i j

/-- Order-preserving bijection `↥(lambdaSub d n j) ≃ ↥(dualLambdaSub d n j)` for
`j ≤ min (d / 2) n`. -/
def lambdaSubEquivDualLambdaSub (d n j : ℕ) (hj : j ≤ min (d / 2) n) :
    ↥(lambdaSub d n j) ≃ ↥(dualLambdaSub d n j) :=
  (lambdaSubOrderEquiv d n j).symm.trans
    ((⟨Fin.cast (card_lambdaSub_eq_card_dualLambdaSub d n j hj),
        Fin.cast (card_lambdaSub_eq_card_dualLambdaSub d n j hj).symm,
        fun _ ↦ rfl, fun _ ↦ rfl⟩ :
        Fin (lambdaSub d n j).card ≃ Fin (dualLambdaSub d n j).card).trans
      (dualLambdaSubOrderEquiv d n j))

/-- `lambdaSubEquivDualLambdaSub` preserves order from `lambdaLE` to `dualLambdaLE`. -/
theorem dualLambdaLE_lambdaSubEquivDualLambdaSub_iff {d n j : ℕ} (hj : j ≤ min (d / 2) n)
    (μ μ' : ↥(lambdaSub d n j)) :
    dualLambdaLE (lambdaSubEquivDualLambdaSub d n j hj μ).1
      (lambdaSubEquivDualLambdaSub d n j hj μ').1 ↔ lambdaLE μ.1 μ'.1 := by
  simp only [lambdaSubEquivDualLambdaSub, Equiv.trans_apply, Equiv.coe_fn_mk,
    dualLambdaLE_dualLambdaSubOrderEquiv_iff]
  rw [Fin.cast_le_cast, ← lambdaLE_lambdaSubOrderEquiv_iff]; simp

/-- At `j = 0`, `lambdaSubEquivDualLambdaSub` agrees with `lambdaEquivDualLambda`. -/
theorem lambdaSubEquivDualLambdaSub_zero_apply_val {d n : ℕ} (μ : ↥(lambdaSub d n 0)) :
    (lambdaSubEquivDualLambdaSub d n 0 (Nat.zero_le _) μ).1 =
      (lambdaEquivDualLambda d n ⟨μ.1, lambdaSub_subset_lambdaSet d n 0 μ.2⟩).1 := by
  let idx := (lambdaSubOrderEquiv d n 0).symm μ
  let idx0 := (lambdaOrderEquiv d n).symm ⟨μ.1, lambdaSub_subset_lambdaSet d n 0 μ.2⟩
  have hidx_lt : idx.1 < (lambdaSet d n).card := by simpa [lambdaSub_zero] using idx.2
  have hlen0 : idx.1 < (lambdaSubSort d n 0).length := by rw [length_lambdaSubSort]; exact idx.2
  have hlenS : idx.1 < (lambdaSort d n).length := by rw [length_lambdaSort]; exact hidx_lt
  have hlenS0 : idx0.1 < (lambdaSort d n).length := by rw [length_lambdaSort]; exact idx0.2
  have hidx : idx.1 = idx0.1 := by
    have hget : (lambdaSubSort d n 0)[idx.1]'hlen0 = (lambdaSort d n)[idx0.1]'hlenS0 := by
      rw [← lambdaSubOrderEquiv_apply_val, ← lambdaOrderEquiv_apply_val]; simp [idx, idx0]
    exact (List.Nodup.getElem_inj_iff (nodup_lambdaSort d n)).mp
      ((getElem_eq_of_list_eq (lambdaSubSort_zero d n) hlen0 hlenS).symm.trans hget)
  simp only [lambdaSubEquivDualLambdaSub, lambdaEquivDualLambda, Equiv.trans_apply, Equiv.coe_fn_mk]
  change (dualLambdaSubOrderEquiv d n 0 (Fin.cast _ idx)).1 =
    (dualLambdaOrderEquiv d n (Fin.cast _ idx0)).1
  rw [dualLambdaSubOrderEquiv_apply_val, dualLambdaOrderEquiv_apply_val]
  have hd0 : (Fin.cast (card_lambdaSub_eq_card_dualLambdaSub d n 0 (Nat.zero_le _)) idx).1 <
      (dualLambdaSubSort d n 0).length := by rw [length_dualLambdaSubSort]; exact Fin.isLt _
  have hd : idx.1 < (dualLambdaSort d n).length := by
    rw [length_dualLambdaSort, ← card_lambdaSet_eq_card_dualLambdaSet]; exact hidx_lt
  have heq := getElem_eq_of_list_eq (dualLambdaSubSort_zero d n) hd0 hd
  simp only [Fin.val_cast] at heq
  simp [Fin.val_cast, hidx]

/-! ### Casimir parameters `ellCoeff` and projections `nuProj` -/

/-- Casimir index coefficient `ℓ_ν = min (ν.1 - ν.2) (2 * n + 1 - (ν.1 - ν.2))`. -/
def ellCoeff (n : ℕ) (ν : ℕ × ℕ) : ℕ := min (ν.1 - ν.2) (2 * n + 1 - (ν.1 - ν.2))

theorem ellCoeff_def (n : ℕ) (ν : ℕ × ℕ) :
    ellCoeff n ν = min (ν.1 - ν.2) (2 * n + 1 - (ν.1 - ν.2)) := rfl

/-- The parameter `ellCoeff n ν` is always at most `n`. -/
theorem ellCoeff_le (n : ℕ) (ν : ℕ × ℕ) : ellCoeff n ν ≤ n := by rw [ellCoeff_def]; omega

/-- Subtracting `(1, 1)` leaves `ellCoeff n` unchanged when `1 ≤ ν.2`. -/
theorem ellCoeff_sub_one (n : ℕ) {ν : ℕ × ℕ} (h : 1 ≤ ν.2) :
    ellCoeff n (ν.1 - 1, ν.2 - 1) = ellCoeff n ν := by
  rw [ellCoeff_def, ellCoeff_def]; congr 1 <;> omega

/-- Projection `ν_{(j)} = (|ν| - ⌊|ν|/2⌋ + j, ⌊|ν|/2⌋ - j)` onto `∂Λ_{d,n,j}^*`. -/
def nuProj (ν : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
  (ν.1 + ν.2 - (ν.1 + ν.2) / 2 + j, (ν.1 + ν.2) / 2 - j)

theorem nuProj_def (ν : ℕ × ℕ) (j : ℕ) :
    nuProj ν j = (ν.1 + ν.2 - (ν.1 + ν.2) / 2 + j, (ν.1 + ν.2) / 2 - j) := rfl

/-- `nuProj ν j` preserves total size `ν.1 + ν.2` when `j ≤ (ν.1 + ν.2) / 2`. -/
theorem nuProj_partSize {ν : ℕ × ℕ} {j : ℕ} (hj : j ≤ (ν.1 + ν.2) / 2) :
    (nuProj ν j).1 + (nuProj ν j).2 = ν.1 + ν.2 := by rw [nuProj_def]; omega

/-- `nuProj ν j` is a two-part partition when `j ≤ (ν.1 + ν.2) / 2`. -/
theorem nuProj_isPartition {ν : ℕ × ℕ} {j : ℕ} (hj : j ≤ (ν.1 + ν.2) / 2) :
    IsPartition (nuProj ν j) := by rw [isPartition_iff, nuProj_def]; omega

/-- Repeated projection satisfies `(ν_{(j)})_{(k)} = ν_{(k)}` whenever `j ≤ (ν.1 + ν.2) / 2`. -/
theorem nuProj_nuProj {ν : ℕ × ℕ} {j : ℕ} (hj : j ≤ (ν.1 + ν.2) / 2) (k : ℕ) :
    nuProj (nuProj ν j) k = nuProj ν k := by rw [nuProj_def, nuProj_partSize hj, nuProj_def]

/-- Boundary elements are fixed by `nuProj · j`. -/
theorem nuProj_eq_self_of_mem_boundaryDualLambda {d n j : ℕ} {ν : ℕ × ℕ}
    (hν : ν ∈ boundaryDualLambda d n j) : nuProj ν j = ν := by
  rw [mem_boundaryDualLambda_iff_eq] at hν; rw [nuProj_def]; exact Prod.ext (by omega) (by omega)

/-- For `ν ∈ dualLambdaSub d n j`, `nuProj ν j` lies in `boundaryDualLambda d n j`. -/
theorem nuProj_mem_boundaryDualLambda {d n j : ℕ} {ν : ℕ × ℕ}
    (hν : ν ∈ dualLambdaSub d n j) : nuProj ν j ∈ boundaryDualLambda d n j := by
  rw [mem_dualLambdaSub_iff, mem_dualLambdaSet_iff] at hν
  rw [mem_boundaryDualLambda_iff_eq, nuProj_def]; omega

/-- If `ν ∈ dualLambdaSet d n` and `j ≤ min ((ν.1 + ν.2) / 2) n`, then
`nuProj ν j ∈ dualLambdaSet d n`. -/
theorem nuProj_mem_dualLambdaSet {d n j : ℕ} {ν : ℕ × ℕ}
    (hν : ν ∈ dualLambdaSet d n) (hj : j ≤ min ((ν.1 + ν.2) / 2) n) :
    nuProj ν j ∈ dualLambdaSet d n := by
  rw [mem_dualLambdaSet_iff] at hν ⊢; rw [nuProj_def]; omega

/-- If `ν ∈ dualLambdaSub d n j`, then `nuProj ν j ∈ dualLambdaSub d n j`. -/
theorem nuProj_mem_dualLambdaSub {d n j : ℕ} {ν : ℕ × ℕ}
    (hν : ν ∈ dualLambdaSub d n j) : nuProj ν j ∈ dualLambdaSub d n j :=
  boundaryDualLambda_subset_dualLambdaSub (le_min_of_mem_dualLambdaSub hν)
    (nuProj_mem_boundaryDualLambda hν)

/-- Distinct elements of `dualLambdaSet d n` of the same size have distinct `ellCoeff` values. -/
theorem ellCoeff_ne_of_ne_of_partSize_eq {d n : ℕ} {ν ν' : ℕ × ℕ}
    (hν : ν ∈ dualLambdaSet d n) (hν' : ν' ∈ dualLambdaSet d n)
    (hne : ν ≠ ν') (hsz : ν.1 + ν.2 = ν'.1 + ν'.2) :
    ellCoeff n ν ≠ ellCoeff n ν' := by
  rw [mem_dualLambdaSet_iff_sub_le] at hν hν'; rw [ellCoeff_def, ellCoeff_def]
  intro heq; exact hne (Prod.ext (by omega) (by omega))

/-- For `ν ∈ dualLambdaSub d n (j + 1)`, `ellCoeff n ν ≠ ellCoeff n (nuProj ν j)`. -/
theorem ellCoeff_ne_ellCoeff_nuProj {d n j : ℕ} {ν : ℕ × ℕ}
    (hν : ν ∈ dualLambdaSub d n (j + 1)) :
    ellCoeff n ν ≠ ellCoeff n (nuProj ν j) := by
  have hν_mem := dualLambdaSub_subset_dualLambdaSet d n (j + 1) hν
  have hj_le : j ≤ min ((ν.1 + ν.2) / 2) n := by
    rw [mem_dualLambdaSub_iff, mem_dualLambdaSet_iff] at hν; omega
  have hne : ν ≠ nuProj ν j := by
    intro heq; rw [mem_dualLambdaSub_iff] at hν
    have hsnd : ν.2 = (nuProj ν j).2 := congrArg Prod.snd heq
    rw [nuProj_def] at hsnd; omega
  exact ellCoeff_ne_of_ne_of_partSize_eq hν_mem (nuProj_mem_dualLambdaSet hν_mem hj_le) hne
    (nuProj_partSize (hj_le.trans (min_le_left _ _))).symm

/-- On `boundaryLambda d n j`, `lambdaSubEquivDualLambdaSub` maps `μ` to `nuProj μ j`. -/
theorem lambdaSubEquivDualLambdaSub_boundary_apply_val {d n j : ℕ} (hj : j ≤ min (d / 2) n)
    {μ : ℕ × ℕ} (hμ : μ ∈ boundaryLambda d n j) :
    (lambdaSubEquivDualLambdaSub d n j hj
      ⟨μ, boundaryLambda_subset_lambdaSub hj hμ⟩).1 = nuProj μ j := by
  have hμb := hμ; rw [mem_boundaryLambda_iff] at hμ
  let m := μ.1 - j
  have hm : m < d + 1 - 2 * j := by omega
  have hcardL : d + 1 - 2 * j ≤ (lambdaSub d n j).card := by
    rw [← length_lambdaSubSort, lambdaSubSort_eq_boundary_append hj, List.length_append,
      List.length_map, List.length_range]; omega
  let idx : Fin (lambdaSub d n j).card := ⟨m, lt_of_lt_of_le hm hcardL⟩
  have hlenL : m < (lambdaSubSort d n j).length := by rw [length_lambdaSubSort]; exact idx.2
  have hl : m < ((List.range (d + 1 - 2 * j)).map fun t ↦ (j + t, j)).length := by simpa using hm
  have hlen_appL : m < ((List.range (d + 1 - 2 * j)).map (fun t ↦ (j + t, j)) ++
      lambdaSubSort d n (j + 1)).length := by
    rw [List.length_append]; exact Nat.lt_of_lt_of_le hl (Nat.le_add_right _ _)
  have hidx_val : (lambdaSubOrderEquiv d n j idx).1 = μ := by
    rw [lambdaSubOrderEquiv_apply_val]
    have heq := getElem_eq_of_list_eq (lambdaSubSort_eq_boundary_append hj) hlenL hlen_appL
    change (lambdaSubSort d n j)[m]'hlenL = μ
    rw [heq, List.getElem_append_left hl, List.getElem_map, List.getElem_range]
    exact Prod.ext (by omega) hμ.2.2.symm
  have hsymm : (lambdaSubOrderEquiv d n j).symm ⟨μ, boundaryLambda_subset_lambdaSub hj hμb⟩ =
      idx := (lambdaSubOrderEquiv d n j).symm_apply_eq.mpr (Subtype.ext hidx_val.symm)
  simp only [lambdaSubEquivDualLambdaSub, Equiv.trans_apply, Equiv.coe_fn_mk, hsymm]
  change (dualLambdaSubOrderEquiv d n j
    (Fin.cast (card_lambdaSub_eq_card_dualLambdaSub d n j hj) idx)).1 = nuProj μ j
  rw [dualLambdaSubOrderEquiv_apply_val]
  have hlenR : m < (dualLambdaSubSort d n j).length := by
    rw [length_dualLambdaSubSort, ← card_lambdaSub_eq_card_dualLambdaSub d n j hj]; exact idx.2
  have hr : m < ((List.range (d + 1 - 2 * j)).map fun t ↦ (2 * j + t - t / 2, t / 2)).length := by
    simpa using hm
  have hlen_appR : m < ((List.range (d + 1 - 2 * j)).map (fun t ↦ (2 * j + t - t / 2, t / 2)) ++
      dualLambdaSubSort d n (j + 1)).length := by
    rw [List.length_append]; exact Nat.lt_of_lt_of_le hr (Nat.le_add_right _ _)
  have heq := getElem_eq_of_list_eq (dualLambdaSubSort_eq_boundary_append hj) hlenR hlen_appR
  simp only [Fin.val_cast]
  change (dualLambdaSubSort d n j)[m]'hlenR = nuProj μ j
  rw [heq, List.getElem_append_left hr, List.getElem_map, List.getElem_range, nuProj_def]
  exact Prod.ext (by omega) (by omega)

/-- On `lambdaSub d n (j + 1)`, `lambdaSubEquivDualLambdaSub d n j` agrees with
`lambdaSubEquivDualLambdaSub d n (j + 1)`. -/
theorem lambdaSubEquivDualLambdaSub_step_apply_val {d n j : ℕ} (hj : j ≤ min (d / 2) n)
    {μ : ℕ × ℕ} (hμ : μ ∈ lambdaSub d n (j + 1)) :
    (lambdaSubEquivDualLambdaSub d n j hj ⟨μ, lambdaSub_succ_subset d n j hμ⟩).1 =
    (lambdaSubEquivDualLambdaSub d n (j + 1) (le_min_of_mem_lambdaSub hμ) ⟨μ, hμ⟩).1 := by
  let idx1 := (lambdaSubOrderEquiv d n (j + 1)).symm ⟨μ, hμ⟩
  have hidx1_val : (lambdaSubOrderEquiv d n (j + 1) idx1).1 = μ := by simp [idx1]
  have hlenL : (lambdaSub d n j).card = (d + 1 - 2 * j) + (lambdaSub d n (j + 1)).card := by
    rw [← length_lambdaSubSort, lambdaSubSort_eq_boundary_append hj, List.length_append,
      List.length_map, List.length_range, length_lambdaSubSort]
  let idx : Fin (lambdaSub d n j).card := ⟨(d + 1 - 2 * j) + idx1.1, by omega⟩
  have hlenL_idx : idx.1 < (lambdaSubSort d n j).length := by rw [length_lambdaSubSort]; exact idx.2
  have hge : ((List.range (d + 1 - 2 * j)).map fun t ↦ (j + t, j)).length ≤ idx.1 := by simp [idx]
  have hlen_appL : idx.1 < ((List.range (d + 1 - 2 * j)).map (fun t ↦ (j + t, j)) ++
      lambdaSubSort d n (j + 1)).length := by
    rw [← lambdaSubSort_eq_boundary_append hj]; exact hlenL_idx
  have hidx_val : (lambdaSubOrderEquiv d n j idx).1 = μ := by
    rw [lambdaSubOrderEquiv_apply_val]
    have heq := getElem_eq_of_list_eq (lambdaSubSort_eq_boundary_append hj) hlenL_idx hlen_appL
    rw [heq, List.getElem_append_right hge]; simp only [List.length_map, List.length_range, idx]
    have hsub : d + 1 - 2 * j + idx1.1 - (d + 1 - 2 * j) = idx1.1 := by omega
    simp only [hsub, ← lambdaSubOrderEquiv_apply_val, hidx1_val]
  have hsymm : (lambdaSubOrderEquiv d n j).symm ⟨μ, lambdaSub_succ_subset d n j hμ⟩ = idx :=
    (lambdaSubOrderEquiv d n j).symm_apply_eq.mpr (Subtype.ext hidx_val.symm)
  simp only [lambdaSubEquivDualLambdaSub, Equiv.trans_apply, Equiv.coe_fn_mk, hsymm]
  change (dualLambdaSubOrderEquiv d n j
    (Fin.cast (card_lambdaSub_eq_card_dualLambdaSub d n j hj) idx)).1 =
    (dualLambdaSubOrderEquiv d n (j + 1)
      (Fin.cast (card_lambdaSub_eq_card_dualLambdaSub d n (j + 1)
        (le_min_of_mem_lambdaSub hμ)) idx1)).1
  rw [dualLambdaSubOrderEquiv_apply_val, dualLambdaSubOrderEquiv_apply_val]
  have hlenR : idx.1 < (dualLambdaSubSort d n j).length := by
    rw [length_dualLambdaSubSort, ← card_lambdaSub_eq_card_dualLambdaSub d n j hj]; exact idx.2
  have hgeR : ((List.range (d + 1 - 2 * j)).map
      fun t ↦ (2 * j + t - t / 2, t / 2)).length ≤ idx.1 := by simp [idx]
  have hlen_appR : idx.1 < ((List.range (d + 1 - 2 * j)).map
      (fun t ↦ (2 * j + t - t / 2, t / 2)) ++ dualLambdaSubSort d n (j + 1)).length := by
    rw [← dualLambdaSubSort_eq_boundary_append hj]; exact hlenR
  have heq := getElem_eq_of_list_eq (dualLambdaSubSort_eq_boundary_append hj) hlenR hlen_appR
  have hlenR1 : idx1.1 < (dualLambdaSubSort d n (j + 1)).length := by
    rw [length_dualLambdaSubSort,
      ← card_lambdaSub_eq_card_dualLambdaSub d n (j + 1) (le_min_of_mem_lambdaSub hμ)]
    exact idx1.2
  simp only [Fin.val_cast]
  change (dualLambdaSubSort d n j)[idx.1]'hlenR = (dualLambdaSubSort d n (j + 1))[idx1.1]'hlenR1
  rw [heq, List.getElem_append_right hgeR]; simp only [List.length_map, List.length_range, idx]
  have hsub : d + 1 - 2 * j + idx1.1 - (d + 1 - 2 * j) = idx1.1 := by omega
  simp only [hsub]

/-- Inverse of `lambdaSubEquivDualLambdaSub` on `boundaryDualLambda d n j`. -/
theorem lambdaSubEquivDualLambdaSub_symm_boundary_apply_val {d n j : ℕ}
    (hj : j ≤ min (d / 2) n) {ν : ℕ × ℕ} (hν : ν ∈ boundaryDualLambda d n j) :
    ((lambdaSubEquivDualLambdaSub d n j hj).symm
      ⟨ν, boundaryDualLambda_subset_dualLambdaSub hj hν⟩).1 = (ν.1 + ν.2 - j, j) := by
  have hνeq := mem_boundaryDualLambda_iff_eq.mp hν
  have hμb : (ν.1 + ν.2 - j, j) ∈ boundaryLambda d n j := by rw [mem_boundaryLambda_iff]; omega
  have him : lambdaSubEquivDualLambdaSub d n j hj ⟨(ν.1 + ν.2 - j, j),
      boundaryLambda_subset_lambdaSub hj hμb⟩ =
      ⟨ν, boundaryDualLambda_subset_dualLambdaSub hj hν⟩ := by
    ext1; rw [lambdaSubEquivDualLambdaSub_boundary_apply_val hj hμb, nuProj_def]; dsimp only
    exact Prod.ext (by omega) (by omega)
  exact congrArg Subtype.val ((lambdaSubEquivDualLambdaSub d n j hj).symm_apply_eq.mpr him.symm)

/-- Inverse of `lambdaSubEquivDualLambdaSub` on `dualLambdaSub d n (j + 1)`. -/
theorem lambdaSubEquivDualLambdaSub_symm_step_apply_val {d n j : ℕ}
    (hj : j ≤ min (d / 2) n) {ν : ℕ × ℕ} (hν : ν ∈ dualLambdaSub d n (j + 1)) :
    ((lambdaSubEquivDualLambdaSub d n j hj).symm
      ⟨ν, dualLambdaSub_succ_subset d n j hν⟩).1 =
    ((lambdaSubEquivDualLambdaSub d n (j + 1) (le_min_of_mem_dualLambdaSub hν)).symm
      ⟨ν, hν⟩).1 := by
  let hj1 := le_min_of_mem_dualLambdaSub hν
  let μ := (lambdaSubEquivDualLambdaSub d n (j + 1) hj1).symm ⟨ν, hν⟩
  have him : lambdaSubEquivDualLambdaSub d n j hj ⟨μ.1, lambdaSub_succ_subset d n j μ.2⟩ =
      ⟨ν, dualLambdaSub_succ_subset d n j hν⟩ := by
    ext1; rw [lambdaSubEquivDualLambdaSub_step_apply_val hj μ.2]
    exact congrArg Subtype.val
      ((lambdaSubEquivDualLambdaSub d n (j + 1) hj1).apply_symm_apply ⟨ν, hν⟩)
  exact congrArg Subtype.val ((lambdaSubEquivDualLambdaSub d n j hj).symm_apply_eq.mpr him.symm)

/-! ### Section 4 combinatorial lemmas -/

/-- For distinct `ν, ν' ∈ Λ_{d,n}^*` of the same size, `1 ≤ ℓ_ν + ℓ_{ν'}` and
`ℓ_ν + ℓ_{ν'} - 1 ≤ 2 * n - 2`. -/
theorem ellCoeff_add_sub_one_mem {d n : ℕ} {ν ν' : ℕ × ℕ}
    (hν : ν ∈ dualLambdaSet d n) (hν' : ν' ∈ dualLambdaSet d n)
    (hne : ν ≠ ν') (hsz : ν.1 + ν.2 = ν'.1 + ν'.2) :
    1 ≤ ellCoeff n ν + ellCoeff n ν' ∧ ellCoeff n ν + ellCoeff n ν' - 1 ≤ 2 * n - 2 := by
  have hne_ell := ellCoeff_ne_of_ne_of_partSize_eq hν hν' hne hsz
  have hle₁ := ellCoeff_le n ν; have hle₂ := ellCoeff_le n ν'; omega

/-- For distinct `ν, ν' ∈ Λ_{d,n}^*` of the same size, `ℓ_ν + ℓ_{ν'} - 1` lies in
`Finset.range (2 * n - 1)`. -/
theorem ellCoeff_add_sub_one_mem_range {d n : ℕ} {ν ν' : ℕ × ℕ}
    (hν : ν ∈ dualLambdaSet d n) (hν' : ν' ∈ dualLambdaSet d n)
    (hne : ν ≠ ν') (hsz : ν.1 + ν.2 = ν'.1 + ν'.2) :
    ellCoeff n ν + ellCoeff n ν' - 1 ∈ Finset.range (2 * n - 1) := by
  have hne_ell := ellCoeff_ne_of_ne_of_partSize_eq hν hν' hne hsz
  have hle₁ := ellCoeff_le n ν; have hle₂ := ellCoeff_le n ν'
  rw [Finset.mem_range]; omega

/-- Root multiplicity `g_k(s)` counting pairs `(ν, ν') ∈ ℙ_{k,n}^* × ℙ_{k,n}^*` with
`ℓ_{ν'} < ℓ_ν` and `ℓ_ν + ℓ_{ν'} = s + 1`. -/
def pairCountK (k n s : ℕ) : ℕ :=
  ((dualPartSet k n ×ˢ dualPartSet k n).filter fun p ↦
    ellCoeff n p.2 < ellCoeff n p.1 ∧ ellCoeff n p.1 + ellCoeff n p.2 = s + 1).card

theorem pairCountK_def (k n s : ℕ) :
    pairCountK k n s = ((dualPartSet k n ×ˢ dualPartSet k n).filter fun p ↦
      ellCoeff n p.2 < ellCoeff n p.1 ∧ ellCoeff n p.1 + ellCoeff n p.2 = s + 1).card := rfl

/-- Total root multiplicity `f(d, s)` counting pairs `(ν, ν') ∈ Λ_{d,n}^* × Λ_{d,n}^*` with
`|ν| = |ν'|`, `ℓ_{ν'} < ℓ_ν`, and `ℓ_ν + ℓ_{ν'} = s + 1`. -/
def pairCount (d n s : ℕ) : ℕ :=
  ((dualLambdaSet d n ×ˢ dualLambdaSet d n).filter fun p ↦
    p.1.1 + p.1.2 = p.2.1 + p.2.2 ∧
      ellCoeff n p.2 < ellCoeff n p.1 ∧ ellCoeff n p.1 + ellCoeff n p.2 = s + 1).card

theorem pairCount_def (d n s : ℕ) :
    pairCount d n s = ((dualLambdaSet d n ×ˢ dualLambdaSet d n).filter fun p ↦
      p.1.1 + p.1.2 = p.2.1 + p.2.2 ∧
        ellCoeff n p.2 < ellCoeff n p.1 ∧ ellCoeff n p.1 + ellCoeff n p.2 = s + 1).card := rfl

/-- Decomposition `f(d, s) = ∑_{k=0}^d g_k(s)`. -/
theorem pairCount_eq_sum_pairCountK (d n s : ℕ) :
    pairCount d n s = ∑ k ∈ Finset.range (d + 1), pairCountK k n s := by
  rw [pairCount_def]
  have hbi : (dualLambdaSet d n ×ˢ dualLambdaSet d n).filter (fun p ↦
      p.1.1 + p.1.2 = p.2.1 + p.2.2 ∧
        ellCoeff n p.2 < ellCoeff n p.1 ∧ ellCoeff n p.1 + ellCoeff n p.2 = s + 1) =
      (Finset.range (d + 1)).biUnion fun k ↦
        (dualPartSet k n ×ˢ dualPartSet k n).filter fun p ↦
          ellCoeff n p.2 < ellCoeff n p.1 ∧ ellCoeff n p.1 + ellCoeff n p.2 = s + 1 := by
    ext ⟨ν, ν'⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_range,
      mem_dualLambdaSet_iff, mem_dualPartSet_iff]
    exact ⟨fun ⟨⟨⟨h1, h2, h3⟩, ⟨h1', h2', h3'⟩⟩, hsz, hlt, hsum⟩ ↦
        ⟨ν.1 + ν.2, by omega, ⟨⟨h1, rfl, h3⟩, ⟨h1', hsz.symm, by omega⟩⟩, hlt, hsum⟩,
      fun ⟨k, hk, ⟨⟨h1, h2, h3⟩, ⟨h1', h2', h3'⟩⟩, hlt, hsum⟩ ↦
        ⟨⟨⟨h1, by omega, by omega⟩, ⟨h1', by omega, by omega⟩⟩, by omega, hlt, hsum⟩⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ (pairCountK_def k n s).symm
  · intro k₁ _ k₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_filter, Finset.mem_product, mem_dualPartSet_iff] at hp₁ hp₂
    exact hne (hp₁.1.1.2.1.symm.trans hp₂.1.1.2.1)

/-- Uniqueness of a same-size partner `νᵢ ∈ Λ_{d,n}^*` achieving `ℓ_ν + ℓ_{νᵢ} = s + 1`. -/
theorem eq_of_partner_eq {d n s : ℕ} {ν ν₁ ν₂ : ℕ × ℕ}
    (hν₁ : ν₁ ∈ dualLambdaSet d n) (hν₂ : ν₂ ∈ dualLambdaSet d n)
    (hsz₁ : ν.1 + ν.2 = ν₁.1 + ν₁.2) (hsz₂ : ν.1 + ν.2 = ν₂.1 + ν₂.2)
    (hell₁ : ellCoeff n ν + ellCoeff n ν₁ = s + 1)
    (hell₂ : ellCoeff n ν + ellCoeff n ν₂ = s + 1) : ν₁ = ν₂ := by
  by_contra hne
  have hne_ell := ellCoeff_ne_of_ne_of_partSize_eq hν₁ hν₂ hne (hsz₁.symm.trans hsz₂); omega

private lemma card_filter_lt_product (S : Finset ℕ) :
    ((S ×ˢ S).filter fun p ↦ p.2 < p.1).card = ∑ m ∈ Finset.range S.card, m := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hmax ih =>
    have ha : a ∉ S := fun h ↦ absurd (hmax a h) (lt_irrefl a)
    have hcard : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem ha
    have hsplit : (insert a S ×ˢ insert a S).filter (fun p ↦ p.2 < p.1) =
        (S ×ˢ S).filter (fun p ↦ p.2 < p.1) ∪ S.map
          ⟨fun b ↦ (a, b), fun _ _ h ↦ by injection h⟩ := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_union,
        Finset.mem_map]
      constructor
      · rintro ⟨⟨rfl | hx, rfl | hy⟩, hlt⟩
        · exact absurd hlt (lt_irrefl _)
        · exact Or.inr ⟨y, hy, rfl⟩
        · exact absurd (hlt.trans (hmax x hx)) (lt_irrefl _)
        · exact Or.inl ⟨⟨hx, hy⟩, hlt⟩
      · rintro (⟨⟨hx, hy⟩, hlt⟩ | ⟨b, hb, hpair⟩)
        · exact ⟨⟨Or.inr hx, Or.inr hy⟩, hlt⟩
        · rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩; exact ⟨⟨Or.inl rfl, Or.inr hb⟩, hmax b hb⟩
    have hdisj : Disjoint ((S ×ˢ S).filter fun p ↦ p.2 < p.1)
        (S.map ⟨fun b ↦ (a, b), fun _ _ h ↦ by injection h⟩) := by
      rw [Finset.disjoint_left]; rintro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map] at h1 h2
      rcases h2 with ⟨b, _, hpair⟩; rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩; exact ha h1.1.1
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, Finset.card_map, hcard,
      Finset.sum_range_succ]

private lemma sum_pairCountK_eq (k n : ℕ) :
    ∑ s ∈ Finset.range (2 * n - 1), pairCountK k n s =
      ∑ m ∈ Finset.range (min (k / 2) n + 1), m := by
  let P := (dualPartSet k n ×ˢ dualPartSet k n).filter fun p ↦ ellCoeff n p.2 < ellCoeff n p.1
  have hfib : ∑ s ∈ Finset.range (2 * n - 1), pairCountK k n s = P.card := by
    have hsum : P.card = ∑ s ∈ Finset.range (2 * n - 1),
        (P.filter fun p ↦ ellCoeff n p.1 + ellCoeff n p.2 - 1 = s).card := by
      refine Finset.card_eq_sum_card_fiberwise fun p hp ↦ ?_
      simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      exact ellCoeff_add_sub_one_mem_range (dualPartSet_subset_dualLambdaSet le_rfl hp.1.1)
        (dualPartSet_subset_dualLambdaSet le_rfl hp.1.2)
        (fun heq ↦ absurd (heq ▸ hp.2) (lt_irrefl _))
        ((mem_dualPartSet_iff.mp hp.1.1).2.1.trans (mem_dualPartSet_iff.mp hp.1.2).2.1.symm)
    rw [hsum]; refine Finset.sum_congr rfl fun s _ ↦ congrArg Finset.card ?_
    ext p; dsimp only [P]; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hp, hlt, heq⟩ ↦ ⟨⟨hp, hlt⟩, by omega⟩,
      fun ⟨⟨hp, hlt⟩, heq⟩ ↦ ⟨hp, hlt, by omega⟩⟩
  let S := (dualPartSet k n).image (ellCoeff n)
  have hinjOn : Set.InjOn (ellCoeff n) (dualPartSet k n) := by
    intro ν₁ h1 ν₂ h2 heq; by_contra hne
    exact ellCoeff_ne_of_ne_of_partSize_eq (dualPartSet_subset_dualLambdaSet le_rfl h1)
      (dualPartSet_subset_dualLambdaSet le_rfl h2) hne
      ((mem_dualPartSet_iff.mp h1).2.1.trans (mem_dualPartSet_iff.mp h2).2.1.symm) heq
  have hbij : P.card = ((S ×ˢ S).filter fun q ↦ q.2 < q.1).card := by
    refine Finset.card_bij (fun p _ ↦ (ellCoeff n p.1, ellCoeff n p.2))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun q hq ↦ ?_)
    · simp only [P, S, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
      exact ⟨⟨⟨p.1, hp.1.1, rfl⟩, ⟨p.2, hp.1.2, rfl⟩⟩, hp.2⟩
    · simp only [P, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      exact Prod.ext (hinjOn hp₁.1.1 hp₂.1.1 (congrArg Prod.fst heq))
        (hinjOn hp₁.1.2 hp₂.1.2 (congrArg Prod.snd heq))
    · simp only [P, S, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hq ⊢
      rcases hq with ⟨⟨⟨ν₁, h1, hq1⟩, ⟨ν₂, h2, hq2⟩⟩, hlt⟩
      exact ⟨(ν₁, ν₂), ⟨⟨h1, h2⟩, by rw [hq1, hq2]; exact hlt⟩, Prod.ext hq1 hq2⟩
  rw [hfib, hbij, card_filter_lt_product, Finset.card_image_of_injOn hinjOn, card_dualPartSet]

/-- Multiplicity sum identity `∑_{s=0}^{2n-2} f(d, s) = ∑_{μ ∈ Λ_{d,n}} μ.2`. -/
theorem sum_pairCount_eq_sum_snd (d n : ℕ) :
    ∑ s ∈ Finset.range (2 * n - 1), pairCount d n s = ∑ μ ∈ lambdaSet d n, μ.2 := by
  calc
    ∑ s ∈ Finset.range (2 * n - 1), pairCount d n s
        = ∑ s ∈ Finset.range (2 * n - 1), ∑ k ∈ Finset.range (d + 1), pairCountK k n s :=
      Finset.sum_congr rfl fun s _ ↦ pairCount_eq_sum_pairCountK d n s
    _ = ∑ k ∈ Finset.range (d + 1), ∑ s ∈ Finset.range (2 * n - 1), pairCountK k n s :=
      Finset.sum_comm
    _ = ∑ k ∈ Finset.range (d + 1), ∑ μ ∈ partSet k n, μ.2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sum_pairCountK_eq, sum_snd_partSet]
    _ = ∑ μ ∈ lambdaSet d n, μ.2 := by
      rw [lambdaSet, Finset.sum_biUnion fun _ _ _ _ hne ↦ disjoint_partSet hne]

end Papers.arxiv_2011_08357
