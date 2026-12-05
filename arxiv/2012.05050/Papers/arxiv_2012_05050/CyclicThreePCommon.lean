module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junru Ma, Jinquan Luo, "MDS Symbol-Pair
   Codes from Repeated-Root Cyclic Codes", arXiv:2012.05050 (v1),
   https://arxiv.org/abs/2012.05050. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.List.Sort
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2012_05050.CyclicSupport
public import Papers.arxiv_2012_05050.SymbolPairPreliminaries

/-!
# Length-`3p` Residue Supports, Stride-`3` Bounds, and Cyclotomic Helpers

This module consolidates the Section 3 infrastructure of Ma and Luo (`arXiv:2012.05050v1`) shared
by the distance-`10` and distance-`12` MDS symbol-pair code constructions of length `3p`, proved
under standard Lean axioms:

* The modulo-`3` residue vector `\mathcal{V}` (`modThreeVec`) and its nondecreasing rearrangement
  `\mathcal{CS}` (`sortedModThreeVec`, with the paper's example `\mathcal{CS}(5, 10, 4) = (1,1,2)`).
* Length-`3p` modulo-`3` residue support decomposition (`residueSupport`), cyclic shift behavior,
  and empty-class symbol-pair weight lower bounds.
* Stride-`3` polynomial support bounds (`card_support_stridePoly_three_eq_zero_or_ge_three`,
  `card_support_stridePoly_three_eq_zero_or_ge_four`, and `reducedGenPoly_three_of_factorization`).
* Cyclotomic cube-root-of-unity arithmetic and primitive third roots of unity in `ZMod p`.

## Main declarations

* `Papers.«arxiv-2012.05050».modThreeVec`, `Papers.«arxiv-2012.05050».sortedModThreeVec`,
  `Papers.«arxiv-2012.05050».sortedModThreeVec_example`.
* `Papers.«arxiv-2012.05050».residueSupport`,
  `Papers.«arxiv-2012.05050».hammingNorm_eq_sum_card_residueSupport`,
  `Papers.«arxiv-2012.05050».hammingNorm_add_card_residueSupport_le_symbolPairWeight_of_eq_empty`,
  `Papers.«arxiv-2012.05050».ne_zero_iff_cyclicShiftPerm_ne_zero_of_mod_three_eq_zero`.
* `Papers.«arxiv-2012.05050».card_residueSupport_eq_card_support_stridePoly`,
  `Papers.«arxiv-2012.05050».residueSupport_eq_empty_iff_stridePoly_eq_zero`,
  `Papers.«arxiv-2012.05050».card_support_stridePoly_three_eq_zero_or_ge_three`,
  `Papers.«arxiv-2012.05050».card_support_stridePoly_three_eq_zero_or_ge_four`,
  `Papers.«arxiv-2012.05050».reducedGenPoly_three_of_factorization`.
* `Papers.«arxiv-2012.05050».X_sub_one_pow_dvd_of_dvd_comp_X_cubed`,
  `Papers.«arxiv-2012.05050».seven_le_of_prime_of_odd_of_three_dvd_sub_one`,
  `Papers.«arxiv-2012.05050».exists_primThirdRoot_zmod`.

## Source correspondence

* `main.tex`: Section 3 (lines 303–308, 327–405, 520–620).
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2012_05050

/-! ### Section 3 notations: `\mathcal{V}` and `\mathcal{CS}` -/

section ModThreeOperators

/-- The modulo-`3` residue vector `\mathcal{V}(A_1, \dots, A_m) = (A_1 \bmod 3, \dots, A_m \bmod 3)`
from Section 3 (line 305). -/
def modThreeVec {m : ℕ} (A : Fin m → ℕ) : Fin m → ℕ := fun i ↦ A i % 3

/-- Definitional expansion of `modThreeVec`. -/
theorem modThreeVec_def {m : ℕ} (A : Fin m → ℕ) : modThreeVec A = fun i ↦ A i % 3 := by rfl

/-- Coordinate evaluation of `modThreeVec`. -/
@[simp, grind =] theorem modThreeVec_apply {m : ℕ} (A : Fin m → ℕ) (i : Fin m) :
    modThreeVec A i = A i % 3 := by rfl

/-- The nondecreasing rearrangement `\mathcal{CS}(A_1, \dots, A_m)` of
`\mathcal{V}(A_1, \dots, A_m)` from Section 3 (line 307). -/
def sortedModThreeVec {m : ℕ} (A : Fin m → ℕ) : List ℕ :=
  (List.ofFn (modThreeVec A)).mergeSort (· ≤ ·)

/-- Definitional expansion of `sortedModThreeVec`. -/
theorem sortedModThreeVec_def {m : ℕ} (A : Fin m → ℕ) :
    sortedModThreeVec A = (List.ofFn (modThreeVec A)).mergeSort (· ≤ ·) := by rfl

/-- The length of `sortedModThreeVec A` is `m`. -/
@[simp] theorem length_sortedModThreeVec {m : ℕ} (A : Fin m → ℕ) :
    (sortedModThreeVec A).length = m := by simp [sortedModThreeVec_def]

/-- `sortedModThreeVec A` is sorted in nondecreasing order. -/
theorem pairwise_le_sortedModThreeVec {m : ℕ} (A : Fin m → ℕ) :
    (sortedModThreeVec A).Pairwise (· ≤ ·) :=
  List.pairwise_mergeSort' (· ≤ ·) (List.ofFn (modThreeVec A))

/-- `sortedModThreeVec A` is a permutation of `List.ofFn (modThreeVec A)`. -/
theorem perm_sortedModThreeVec {m : ℕ} (A : Fin m → ℕ) :
    (sortedModThreeVec A).Perm (List.ofFn (modThreeVec A)) :=
  List.mergeSort_perm (List.ofFn (modThreeVec A)) (· ≤ ·)

/-- Paper example from Section 3 (line 308): `\mathcal{CS}(5, 10, 4) = (1, 1, 2)`. -/
theorem sortedModThreeVec_example : sortedModThreeVec ![5, 10, 4] = [1, 1, 2] := by
  rw [sortedModThreeVec_def, List.mergeSort_eq_insertionSort (· ≤ ·)]; simp [List.ofFn_succ]

end ModThreeOperators

/-! ### Length-`3p` residue-class support decomposition and empty-class weight bounds -/

section LengthThreePResidueSupport

/-- The subset of `wordSupport x` on a length-`3p` word `x : Fin (3 * p) → α` consisting of
coordinates congruent to `r : Fin 3` modulo `3`. -/
def residueSupport {p : ℕ} {α : Type*} [Zero α] [DecidableEq α] (x : Fin (3 * p) → α)
    (r : Fin 3) : Finset (Fin (3 * p)) :=
  (wordSupport x).filter fun i ↦ i.1 % 3 = r.1

/-- Definitional expansion of `residueSupport`. -/
theorem residueSupport_def {p : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (x : Fin (3 * p) → α) (r : Fin 3) :
    residueSupport x r = (wordSupport x).filter fun i ↦ i.1 % 3 = r.1 := by rfl

/-- Membership in `residueSupport x r`. -/
@[simp, grind =] theorem mem_residueSupport {p : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    {x : Fin (3 * p) → α} {r : Fin 3} {i : Fin (3 * p)} :
    i ∈ residueSupport x r ↔ x i ≠ 0 ∧ i.1 % 3 = r.1 := by simp [residueSupport_def]

/-- Decomposition of `hammingNorm x` for `x : Fin (3 * p) → α` into its three modulo-`3` residue
support cardinalities. -/
theorem hammingNorm_eq_sum_card_residueSupport {p : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (x : Fin (3 * p) → α) :
    hammingNorm x =
      (residueSupport x 0).card + (residueSupport x 1).card + (residueSupport x 2).card := by
  rw [← card_wordSupport_eq_hammingNorm]
  have hunion : wordSupport x = residueSupport x 0 ∪ residueSupport x 1 ∪ residueSupport x 2 := by
    ext i; simp only [Finset.mem_union, mem_residueSupport, mem_wordSupport, Fin.val_zero,
      Fin.val_one, Fin.val_two]
    have hmod : i.1 % 3 = 0 ∨ i.1 % 3 = 1 ∨ i.1 % 3 = 2 := by omega
    tauto
  have hdisj01 : Disjoint (residueSupport x 0) (residueSupport x 1) := by
    rw [Finset.disjoint_left]; intro i h0 h1; rw [mem_residueSupport] at h0 h1
    change _ ∧ i.1 % 3 = 0 at h0; change _ ∧ i.1 % 3 = 1 at h1; omega
  have hdisj01_2 : Disjoint (residueSupport x 0 ∪ residueSupport x 1) (residueSupport x 2) := by
    rw [Finset.disjoint_left]; intro i h01 h2
    rw [Finset.mem_union, mem_residueSupport, mem_residueSupport] at h01
    rw [mem_residueSupport] at h2
    change (_ ∧ i.1 % 3 = 0) ∨ (_ ∧ i.1 % 3 = 1) at h01; change _ ∧ i.1 % 3 = 2 at h2; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj01_2, Finset.card_union_of_disjoint hdisj01]

private lemma cyclicShiftPerm_three_mul_mod_three {p : ℕ} [NeZero p] (i : Fin (3 * p)) :
    (TauCeti.cyclicShiftPerm (3 * p) i : ℕ) % 3 = (i.1 + 1) % 3 := by
  have : NeZero (3 * p) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne p)⟩
  rw [TauCeti.cyclicShiftPerm_apply_val]; exact Nat.mod_mod_of_dvd (i.1 + 1) ⟨p, rfl⟩

/-- Right cyclic shifting `x : Fin (3 * p) → R` permutes the residue-class support cardinalities by
`TauCeti.cyclicShiftPerm 3`. -/
theorem card_residueSupport_cyclicShift {R : Type*} [Semiring R] [DecidableEq R] {p : ℕ}
    (x : Fin (3 * p) → R) (r : Fin 3) :
    (residueSupport (TauCeti.cyclicShift R (3 * p) x) r).card =
      (residueSupport x ((TauCeti.cyclicShiftPerm 3).symm r)).card := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have : IsEmpty (Fin (3 * 0)) := by change IsEmpty (Fin 0); infer_instance
    rw [Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _),
      Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)]
  · have : NeZero p := ⟨Nat.ne_of_gt hp⟩
    refine Finset.card_bij (fun i _ ↦ (TauCeti.cyclicShiftPerm (3 * p)).symm i)
      (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ (TauCeti.cyclicShiftPerm (3 * p)).symm.injective h)
      (fun j hj ↦ ⟨TauCeti.cyclicShiftPerm (3 * p) j, ?_, Equiv.symm_apply_apply _ j⟩)
    · rw [mem_residueSupport] at hi ⊢; rw [TauCeti.cyclicShift_apply] at hi; refine ⟨hi.1, ?_⟩
      have hmod := cyclicShiftPerm_three_mul_mod_three ((TauCeti.cyclicShiftPerm (3 * p)).symm i)
      rw [Equiv.apply_symm_apply, hi.2] at hmod
      have hr3 := TauCeti.cyclicShiftPerm_symm_apply_val (n := 3) r; omega
    · rw [mem_residueSupport] at hj ⊢
      rw [TauCeti.cyclicShift_apply, Equiv.symm_apply_apply]; refine ⟨hj.1, ?_⟩
      rw [cyclicShiftPerm_three_mul_mod_three, ← Nat.mod_add_mod, hj.2]
      have hr3 := TauCeti.cyclicShiftPerm_apply_val ((TauCeti.cyclicShiftPerm 3).symm r)
      rw [Equiv.apply_symm_apply] at hr3; exact hr3.symm

/-- Residue-`0` support cardinality of `cyclicShift R (3 * p) x` equals residue-`2` of `x`. -/
@[simp] theorem card_residueSupport_cyclicShift_zero {R : Type*} [Semiring R] [DecidableEq R]
    {p : ℕ} (x : Fin (3 * p) → R) :
    (residueSupport (TauCeti.cyclicShift R (3 * p) x) 0).card = (residueSupport x 2).card :=
  card_residueSupport_cyclicShift x 0

/-- Residue-`1` support cardinality of `cyclicShift R (3 * p) x` equals residue-`0` of `x`. -/
@[simp] theorem card_residueSupport_cyclicShift_one {R : Type*} [Semiring R] [DecidableEq R]
    {p : ℕ} (x : Fin (3 * p) → R) :
    (residueSupport (TauCeti.cyclicShift R (3 * p) x) 1).card = (residueSupport x 0).card :=
  card_residueSupport_cyclicShift x 1

/-- Residue-`2` support cardinality of `cyclicShift R (3 * p) x` equals residue-`1` of `x`. -/
@[simp] theorem card_residueSupport_cyclicShift_two {R : Type*} [Semiring R] [DecidableEq R]
    {p : ℕ} (x : Fin (3 * p) → R) :
    (residueSupport (TauCeti.cyclicShift R (3 * p) x) 2).card = (residueSupport x 1).card :=
  card_residueSupport_cyclicShift x 2

/-- If one modulo-`3` residue support class `residueSupport x r₀` of a length-`3p` word `x`
(`p ≠ 0`) is empty, then `hammingNorm x + (residueSupport x r).card ≤ symbolPairWeight x`. -/
theorem hammingNorm_add_card_residueSupport_le_symbolPairWeight_of_eq_empty
    {p : ℕ} [NeZero p] {α : Type*} [Zero α] [DecidableEq α] {x : Fin (3 * p) → α} {r₀ : Fin 3}
    (hempty : residueSupport x r₀ = ∅) (r : Fin 3) :
    hammingNorm x + (residueSupport x r).card ≤ symbolPairWeight x := by
  by_cases hrr₀ : r = r₀
  · subst hrr₀; rw [hempty, Finset.card_empty, add_zero, symbolPairWeight_eq_card_filter]
    refine Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, fun h0 ↦ (Finset.mem_filter.mp hi).2 (congrArg Prod.fst h0)⟩
  · by_cases hnext : (r.1 + 1) % 3 = r₀.1
    · rw [symbolPairWeight_eq_hammingNorm_add_card_ne_zero_succ]
      refine Nat.add_le_add_left (Finset.card_le_card fun i hi ↦ ?_) _
      rw [mem_residueSupport] at hi; refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.1, ?_⟩
      by_contra hne
      have hmem : TauCeti.cyclicShiftPerm (3 * p) i ∈ residueSupport x r₀ :=
        mem_residueSupport.mpr ⟨hne, (cyclicShiftPerm_three_mul_mod_three i).trans
          (by rw [← Nat.mod_add_mod, hi.2, hnext])⟩
      rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
    · have hprev : (r₀.1 + 1) % 3 = r.1 := by
        have := r.2; have := r₀.2; have : r.1 ≠ r₀.1 := fun h ↦ hrr₀ (Fin.ext h); omega
      rw [symbolPairWeight_eq_hammingNorm_add_card_zero_succ]
      refine Nat.add_le_add_left ?_ _
      have hsub :
          (residueSupport x r).image (TauCeti.cyclicShiftPerm (3 * p)).symm ⊆
            Finset.univ.filter fun i : Fin (3 * p) ↦
              x i = 0 ∧ x (TauCeti.cyclicShiftPerm (3 * p) i) ≠ 0 := by
        intro i hi; rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
        rw [mem_residueSupport] at hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simpa using hj.1⟩
        by_contra hne
        have hmem : (TauCeti.cyclicShiftPerm (3 * p)).symm j ∈ residueSupport x r₀ := by
          rw [mem_residueSupport]; refine ⟨hne, ?_⟩
          have hmod := cyclicShiftPerm_three_mul_mod_three
            ((TauCeti.cyclicShiftPerm (3 * p)).symm j)
          rw [Equiv.apply_symm_apply, hj.2] at hmod; omega
        rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
      rw [← Finset.card_image_of_injective _ (TauCeti.cyclicShiftPerm (3 * p)).symm.injective]
      exact Finset.card_le_card hsub

/-- When `residueSupport x 2 = ∅`, `(residueSupport x 0).card = (residueSupport x 1).card`, and
`symbolPairWeight x = hammingNorm x + (residueSupport x 0).card` (`p ≠ 0`), the residue-`1` support
equals the cyclic shift image of the residue-`0` support. -/
theorem residueSupport_one_eq_image_of_symbolPairWeight_eq
    {p : ℕ} [NeZero p] {α : Type*} [Zero α] [DecidableEq α] {x : Fin (3 * p) → α}
    (h2 : residueSupport x 2 = ∅)
    (hcard : (residueSupport x 0).card = (residueSupport x 1).card)
    (hwt : symbolPairWeight x = hammingNorm x + (residueSupport x 0).card) :
    residueSupport x 1 = (residueSupport x 0).image (TauCeti.cyclicShiftPerm (3 * p)) := by
  let T : Finset (Fin (3 * p)) :=
    Finset.univ.filter fun i : Fin (3 * p) ↦
      x i ≠ 0 ∧ x (TauCeti.cyclicShiftPerm (3 * p) i) = 0
  have hT_card : T.card = (residueSupport x 1).card := by
    have h := symbolPairWeight_eq_hammingNorm_add_card_ne_zero_succ x
    change symbolPairWeight x = hammingNorm x + T.card at h; omega
  have h1_sub_T : residueSupport x 1 ⊆ T := by
    intro i hi; rw [mem_residueSupport] at hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.1, ?_⟩
    by_contra hne
    have hmem : TauCeti.cyclicShiftPerm (3 * p) i ∈ residueSupport x 2 := by
      rw [mem_residueSupport]; refine ⟨hne, ?_⟩
      rw [cyclicShiftPerm_three_mul_mod_three, ← Nat.mod_add_mod, hi.2]; rfl
    rw [h2] at hmem; exact Finset.notMem_empty _ hmem
  have hT_eq : T = residueSupport x 1 :=
    (Finset.eq_of_subset_of_card_le h1_sub_T hT_card.le).symm
  have himg_sub : (residueSupport x 0).image (TauCeti.cyclicShiftPerm (3 * p)) ⊆
      residueSupport x 1 := by
    intro j hj; rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    have hi_not_T : i ∉ T := by
      rw [hT_eq, mem_residueSupport]; rw [mem_residueSupport] at hi; intro h1
      change _ ∧ i.1 % 3 = 0 at hi; change _ ∧ i.1 % 3 = 1 at h1; omega
    rw [mem_residueSupport] at hi ⊢
    refine ⟨fun h0 ↦ hi_not_T (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.1, h0⟩), ?_⟩
    rw [cyclicShiftPerm_three_mul_mod_three, ← Nat.mod_add_mod, hi.2]; rfl
  have himg_card :
      ((residueSupport x 0).image (TauCeti.cyclicShiftPerm (3 * p))).card =
        (residueSupport x 1).card := by
    rw [Finset.card_image_of_injective _ (TauCeti.cyclicShiftPerm (3 * p)).injective, hcard]
  exact (Finset.eq_of_subset_of_card_le himg_sub himg_card.ge).symm

/-- Pointwise consequence of `residueSupport_one_eq_image_of_symbolPairWeight_eq`: for every
coordinate `i : Fin (3 * p)` with `i.1 % 3 = 0`,
`x i ≠ 0 ↔ x (TauCeti.cyclicShiftPerm (3 * p) i) ≠ 0`. -/
theorem ne_zero_iff_cyclicShiftPerm_ne_zero_of_mod_three_eq_zero
    {p : ℕ} [NeZero p] {α : Type*} [Zero α] [DecidableEq α] {x : Fin (3 * p) → α}
    (h2 : residueSupport x 2 = ∅)
    (hcard : (residueSupport x 0).card = (residueSupport x 1).card)
    (hwt : symbolPairWeight x = hammingNorm x + (residueSupport x 0).card)
    {i : Fin (3 * p)} (hi : i.1 % 3 = 0) :
    x i ≠ 0 ↔ x (TauCeti.cyclicShiftPerm (3 * p) i) ≠ 0 := by
  have heq := residueSupport_one_eq_image_of_symbolPairWeight_eq h2 hcard hwt
  have h1 : TauCeti.cyclicShiftPerm (3 * p) i ∈ residueSupport x 1 ↔
      x (TauCeti.cyclicShiftPerm (3 * p) i) ≠ 0 := by
    rw [mem_residueSupport, cyclicShiftPerm_three_mul_mod_three, ← Nat.mod_add_mod, hi]
    exact and_iff_left rfl
  rw [← h1, heq, Finset.mem_image]
  refine ⟨fun hne ↦ ⟨i, mem_residueSupport.mpr ⟨hne, hi⟩, rfl⟩, fun ⟨j, hj, hij⟩ ↦ ?_⟩
  obtain rfl := (TauCeti.cyclicShiftPerm (3 * p)).injective hij
  exact (mem_residueSupport.mp hj).1

end LengthThreePResidueSupport

/-! ### Stride-`3` residue bridge, divisibility bounds, and cyclotomic helpers -/

section StrideThreeBridgeAndCyclotomicHelpers

/-- For any length-`3p` word `c : Fin (3 * p) → F` and residue class `r : Fin 3`, the cardinality
of `residueSupport c r` equals the support cardinality of `stridePoly 3 r.1 (codewordToPoly c)`. -/
theorem card_residueSupport_eq_card_support_stridePoly {p : ℕ} {F : Type*} [Semiring F]
    [DecidableEq F] (c : Fin (3 * p) → F) (r : Fin 3) :
    (residueSupport c r).card =
      (stridePoly 3 r.1 (TauCeti.codewordToPoly c)).support.card := by
  refine Finset.card_bij (fun (i : Fin (3 * p)) _ ↦ i.1 / 3)
    (fun i hi ↦ ?_)
    (fun i₁ hi₁ i₂ hi₂ _ ↦ ?_)
    (fun k hk ↦ ?_)
  · obtain ⟨hci, hmod⟩ := mem_residueSupport.mp hi
    rw [mem_support_iff, InformationTheory.coeff_stridePoly (by decide : 0 < 3)]
    have hidx : i.1 / 3 * 3 + r.1 = i.1 := by have := Nat.div_add_mod i.1 3; omega
    rw [hidx, TauCeti.coeff_codewordToPoly]; exact hci
  · obtain ⟨_, hmod₁⟩ := mem_residueSupport.mp hi₁
    obtain ⟨_, hmod₂⟩ := mem_residueSupport.mp hi₂
    have h1 := Nat.div_add_mod i₁.1 3
    have h2 := Nat.div_add_mod i₂.1 3
    exact Fin.ext (by omega)
  · rw [mem_support_iff, InformationTheory.coeff_stridePoly (by decide : 0 < 3)] at hk
    have hk_lt : k * 3 + r.1 < 3 * p := by
      by_contra hge
      exact hk (TauCeti.coeff_codewordToPoly_of_ge c (Nat.not_lt.mp hge))
    refine ⟨⟨k * 3 + r.1, hk_lt⟩, ?_, ?_⟩
    · rw [mem_residueSupport]
      refine ⟨?_, ?_⟩
      · rwa [← TauCeti.coeff_codewordToPoly c ⟨k * 3 + r.1, hk_lt⟩]
      · dsimp; have := r.2; omega
    · dsimp; have := r.2; omega

/-- `residueSupport c r` is empty iff `stridePoly 3 r.1 (TauCeti.codewordToPoly c) = 0`. -/
theorem residueSupport_eq_empty_iff_stridePoly_eq_zero {p : ℕ} {F : Type*} [Semiring F]
    [DecidableEq F] (c : Fin (3 * p) → F) (r : Fin 3) :
    residueSupport c r = ∅ ↔ stridePoly 3 r.1 (TauCeti.codewordToPoly c) = 0 := by
  rw [← Finset.card_eq_zero, card_residueSupport_eq_card_support_stridePoly,
    Finset.card_eq_zero, Polynomial.support_eq_empty]

/-- For `p > 3`, `f.degree < 3 * p`, `(X^3 - 1)^2 ∣ f`, and `j < 3`,
`#(stridePoly 3 j f).support = 0 ∨ 3 ≤ #(stridePoly 3 j f).support`. -/
theorem card_support_stridePoly_three_eq_zero_or_ge_three {F : Type*} [Field F] {p : ℕ}
    [CharP F p] (hp : 3 < p) {f : F[X]} (hf : f.degree < ((3 * p : ℕ) : WithBot ℕ))
    (hdvd : (X ^ 3 - 1) ^ 2 ∣ f) {j : ℕ} (hj : j < 3) :
    (stridePoly 3 j f).support.card = 0 ∨ 3 ≤ (stridePoly 3 j f).support.card := by
  by_cases h0 : stridePoly 3 j f = 0
  · exact Or.inl (by simp [h0])
  · refine Or.inr ?_
    have hdvd_j : (X - 1) ^ 2 ∣ stridePoly 3 j f :=
      (InformationTheory.X_pow_sub_one_pow_dvd_iff_forall_stridePoly (by omega) f).mp hdvd j hj
    have hnat_j : (stridePoly 3 j f).natDegree < p :=
      (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
        (InformationTheory.natDegree_stridePoly_lt (by omega) hf)
    exact InformationTheory.add_one_le_card_support_of_X_sub_one_pow_dvd
      (by omega) h0 hnat_j hdvd_j

/-- If `ω ≠ 1`, `ω^3 = 1`, `(X^3 - 1)^2 (X - 1)(X - C ω) ∣ f`, and `stridePoly 3 2 f = 0`, then
`(X - 1)^3` divides `stridePoly 3 0 f` and `stridePoly 3 1 f`. -/
theorem X_sub_one_cubed_dvd_stridePoly_three_of_stridePoly_two_eq_zero {F : Type*} [Field F]
    {ω : F} (hω1 : ω ≠ 1) (hω3 : ω ^ 3 = 1)
    {f : F[X]} (hdvd : (X ^ 3 - 1) ^ 2 * (X - 1) * (X - C ω) ∣ f)
    (h2 : stridePoly 3 2 f = 0) :
    (X - 1) ^ 3 ∣ stridePoly 3 0 f ∧ (X - 1) ^ 3 ∣ stridePoly 3 1 f := by
  have hdvd_sq : (X ^ 3 - 1) ^ 2 ∣ f := by
    refine dvd_trans ?_ hdvd; rw [mul_assoc]; exact dvd_mul_right _ _
  obtain ⟨q₀, hq₀⟩ : (X - 1) ^ 2 ∣ stridePoly 3 0 f :=
    (InformationTheory.X_pow_sub_one_pow_dvd_iff_forall_stridePoly (by omega) f).mp
      hdvd_sq 0 (by omega)
  obtain ⟨q₁, hq₁⟩ : (X - 1) ^ 2 ∣ stridePoly 3 1 f :=
    (InformationTheory.X_pow_sub_one_pow_dvd_iff_forall_stridePoly (by omega) f).mp
      hdvd_sq 1 (by omega)
  have hf_decomp : f = (X ^ 3 - 1) ^ 2 * (q₀.comp (X ^ 3) + X * q₁.comp (X ^ 3)) := by
    have hsum := (InformationTheory.sum_X_pow_mul_comp_stridePoly (l := 3) (by omega) f).symm
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
    change f = X ^ 0 * (stridePoly 3 0 f).comp (X ^ 3) +
      X ^ 1 * (stridePoly 3 1 f).comp (X ^ 3) + X ^ 2 * (stridePoly 3 2 f).comp (X ^ 3) at hsum
    rw [h2, hq₀, hq₁] at hsum
    simp only [zero_comp, mul_zero, add_zero, pow_zero, one_mul, pow_one, mul_comp, pow_comp,
      sub_comp, X_comp, one_comp] at hsum
    rw [hsum]; ring
  have hX3_ne : (X ^ 3 - 1 : F[X]) ^ 2 ≠ 0 := by
    have : (X ^ 3 - 1 : F[X]).Monic := by
      simpa only [C_1] using monic_X_pow_sub_C (1 : F) (by decide : 3 ≠ 0)
    exact (this.pow 2).ne_zero
  have hdvd_rem : (X - 1) * (X - C ω) ∣ q₀.comp (X ^ 3) + X * q₁.comp (X ^ 3) := by
    rw [hf_decomp, mul_assoc] at hdvd; exact (mul_dvd_mul_iff_left hX3_ne).mp hdvd
  have heval1 : q₀.eval 1 + q₁.eval 1 = 0 := by
    have h1 : X - 1 ∣ q₀.comp (X ^ 3) + X * q₁.comp (X ^ 3) :=
      dvd_trans (dvd_mul_right _ _) hdvd_rem
    rw [← C_1, dvd_iff_isRoot, IsRoot.def] at h1
    simpa only [eval_add, eval_mul, eval_X, eval_comp, eval_pow, one_pow, one_mul] using h1
  have hevalω : q₀.eval 1 + ω * q₁.eval 1 = 0 := by
    have hω : X - C ω ∣ q₀.comp (X ^ 3) + X * q₁.comp (X ^ 3) :=
      dvd_trans (dvd_mul_left _ _) hdvd_rem
    rw [dvd_iff_isRoot, IsRoot.def] at hω
    simpa only [eval_add, eval_mul, eval_X, eval_comp, eval_pow, hω3] using hω
  have hq₁_zero : q₁.eval 1 = 0 := (mul_eq_zero.mp (by
    rw [show (ω - 1) * q₁.eval 1 = (q₀.eval 1 + ω * q₁.eval 1) - (q₀.eval 1 + q₁.eval 1) by ring,
      hevalω, heval1, sub_self])).resolve_left (sub_ne_zero.mpr hω1)
  have hq₀_zero : q₀.eval 1 = 0 := by rw [hq₁_zero, add_zero] at heval1; exact heval1
  have hdvd_q₀ : X - 1 ∣ q₀ := by rw [← C_1, dvd_iff_isRoot, IsRoot.def]; exact hq₀_zero
  have hdvd_q₁ : X - 1 ∣ q₁ := by rw [← C_1, dvd_iff_isRoot, IsRoot.def]; exact hq₁_zero
  refine ⟨?_, ?_⟩
  · rw [hq₀, show (3 : ℕ) = 2 + 1 from rfl, pow_succ]; exact mul_dvd_mul_left _ hdvd_q₀
  · rw [hq₁, show (3 : ℕ) = 2 + 1 from rfl, pow_succ]; exact mul_dvd_mul_left _ hdvd_q₁

/-- For `p > 3`, `ω ≠ 1`, `ω^3 = 1`, `f.degree < 3 * p`, `(X^3 - 1)^2 (X - 1)(X - C ω) ∣ f`, and
`stridePoly 3 2 f = 0`, `#(stridePoly 3 j f).support = 0 ∨ 4 ≤ #(stridePoly 3 j f).support`. -/
theorem card_support_stridePoly_three_eq_zero_or_ge_four {F : Type*}
    [Field F] {p : ℕ} [CharP F p] (hp : 3 < p) {ω : F} (hω1 : ω ≠ 1) (hω3 : ω ^ 3 = 1)
    {f : F[X]} (hf : f.degree < ((3 * p : ℕ) : WithBot ℕ))
    (hdvd : (X ^ 3 - 1) ^ 2 * (X - 1) * (X - C ω) ∣ f)
    (h2 : stridePoly 3 2 f = 0) {j : ℕ} (hj : j < 3) :
    (stridePoly 3 j f).support.card = 0 ∨ 4 ≤ (stridePoly 3 j f).support.card := by
  by_cases h0 : stridePoly 3 j f = 0
  · exact Or.inl (by simp [h0])
  · refine Or.inr ?_
    obtain ⟨hdvd0, hdvd1⟩ :=
      X_sub_one_cubed_dvd_stridePoly_three_of_stridePoly_two_eq_zero hω1 hω3 hdvd h2
    have hdvd_j : (X - 1) ^ 3 ∣ stridePoly 3 j f := by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      exacts [hdvd0, hdvd1, absurd h2 h0]
    have hnat_j : (stridePoly 3 j f).natDegree < p :=
      (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
        (InformationTheory.natDegree_stridePoly_lt (by omega) hf)
    exact InformationTheory.add_one_le_card_support_of_X_sub_one_pow_dvd hp h0 hnat_j hdvd_j

/-- If `ω^2 + ω + 1 = 0`, then `ω^3 = 1`. -/
theorem omega_cubed_eq_one {F : Type*} [CommRing F] {ω : F} (hω_cyc : ω ^ 2 + ω + 1 = 0) :
    ω ^ 3 = 1 := by
  linear_combination (ω - 1) * hω_cyc

/-- Factorization `X^3 - 1 = (X - 1) * (X - C ω) * (X - C (ω^2))` when `ω^2 + ω + 1 = 0`. -/
theorem X_cubed_sub_one_eq_mul_linear {F : Type*} [CommRing F] {ω : F}
    (hω_cyc : ω ^ 2 + ω + 1 = 0) :
    (X ^ 3 - 1 : F[X]) = (X - 1) * (X - C ω) * (X - C (ω ^ 2)) := by
  have h1 : (X ^ 3 - 1 : F[X]) =
      (X - C 1) * (X - C ω) * (X - C (ω ^ 2)) + C (ω ^ 2 + ω + 1) * X ^ 2 -
        C (ω * (ω ^ 2 + ω + 1)) * X + C ((ω - 1) * (ω ^ 2 + ω + 1)) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_one]; ring
  rw [h1, hω_cyc, C_1]; simp

private lemma isCoprime_X_sub_C {F : Type*} [Field F] {a b : F} (hab : a ≠ b) :
    IsCoprime (X - C a) (X - C b) := by
  refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  calc
    C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b)
      = C ((b - a)⁻¹ * (b - a)) := by simp only [map_mul, map_sub]; ring
    _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]

private lemma isCoprime_pow_sub_min {R : Type*} [CommSemiring R] (p : R) (e m : ℕ) :
    IsCoprime (p ^ (e - min e m)) (p ^ (m - min e m)) := by
  rcases le_total e m with h | h
  · rw [Nat.min_eq_left h, Nat.sub_self, pow_zero]; exact isCoprime_one_left
  · rw [Nat.min_eq_right h, Nat.sub_self, pow_zero]; exact isCoprime_one_right

private lemma normalize_gcd_eq_of_isCoprime {F : Type*} [Field F] [DecidableEq F] {P A' B' : F[X]}
    (hP : P.Monic) (hcop : IsCoprime A' B') :
    normalize (EuclideanDomain.gcd (P * A') (P * B')) = P := by
  obtain ⟨u, v, huv⟩ := hcop
  have hdvd1 : P ∣ normalize (EuclideanDomain.gcd (P * A') (P * B')) :=
    (EuclideanDomain.dvd_gcd (dvd_mul_right P A') (dvd_mul_right P B')).trans
      (associated_normalize _).dvd
  have hdvd2 : normalize (EuclideanDomain.gcd (P * A') (P * B')) ∣ P := by
    have hP_eq : u * (P * A') + v * (P * B') = P := by
      rw [show u * (P * A') + v * (P * B') = P * (u * A' + v * B') by ring, huv, mul_one]
    have hdvd_sum :
        normalize (EuclideanDomain.gcd (P * A') (P * B')) ∣ u * (P * A') + v * (P * B') :=
      (associated_normalize _).symm.dvd.trans
        (dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left (P * A') (P * B')) u)
          (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right (P * A') (P * B')) v))
    rwa [hP_eq] at hdvd_sum
  have hmon_gcd : (normalize (EuclideanDomain.gcd (P * A') (P * B'))).Monic :=
    Polynomial.monic_normalize fun h0 ↦ by
      rw [h0, normalize_zero, zero_dvd_iff] at hdvd2; exact hP.ne_zero hdvd2
  exact Polynomial.eq_of_monic_of_associated hmon_gcd hP (associated_of_dvd_dvd hdvd2 hdvd1)

/-- Linear-factor formula for `reducedGenPoly 3 g t` when
`g = (X - 1)^e₀ * (X - C ω)^e₁ * (X - C (ω^2))^e₂` with `ω ≠ 1`, `ω^2 + ω + 1 = 0`. -/
theorem reducedGenPoly_three_of_factorization {F : Type*} [Field F] [DecidableEq F] {ω : F}
    (hω1 : ω ≠ 1) (hω_cyc : ω ^ 2 + ω + 1 = 0) (e₀ e₁ e₂ t : ℕ) :
    reducedGenPoly 3 ((X - 1) ^ e₀ * (X - C ω) ^ e₁ * (X - C (ω ^ 2)) ^ e₂) t =
      (if t < e₀ then X - 1 else 1) * (if t < e₁ then X - C ω else 1) *
        (if t < e₂ then X - C (ω ^ 2) else 1) := by
  have hω3 : ω ^ 3 = 1 := omega_cubed_eq_one hω_cyc
  have hω0 : ω ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by decide : 3 ≠ 0)] at hω3; exact zero_ne_one hω3
  have h1ω2 : (1 : F) ≠ ω ^ 2 := fun h ↦ by
    have hsq : ω ^ 2 = 1 := h.symm
    have h1 : ω + 2 = 0 := by linear_combination hω_cyc - hsq
    have h2 : (3 : F) = 0 := by linear_combination hsq - (ω - 2) * h1
    exact hω1 (by linear_combination h1 - h2)
  have hω_ω2 : ω ≠ ω ^ 2 := fun h ↦ hω1 (mul_left_cancel₀ hω0 (by rw [mul_one, ← sq, ← h]))
  have hX3_fac : (X ^ 3 - 1 : F[X]) = (X - 1) * (X - C ω) * (X - C (ω ^ 2)) :=
    X_cubed_sub_one_eq_mul_linear hω_cyc
  set g : F[X] := (X - 1) ^ e₀ * (X - C ω) ^ e₁ * (X - C (ω ^ 2)) ^ e₂
  let P : ℕ → F[X] := fun m ↦
    (X - 1) ^ min e₀ m * (X - C ω) ^ min e₁ m * (X - C (ω ^ 2)) ^ min e₂ m
  have hP_monic : ∀ m, (P m).Monic := fun m ↦ by
    have hm0 : (X - 1 : F[X]).Monic := by simpa only [C_1] using monic_X_sub_C (1 : F)
    exact ((hm0.pow _).mul ((monic_X_sub_C ω).pow _)).mul ((monic_X_sub_C (ω ^ 2)).pow _)
  have hgcd_eq : ∀ m, normalize (EuclideanDomain.gcd g ((X ^ 3 - 1 : F[X]) ^ m)) = P m :=
    fun m ↦ by
    let A' : F[X] :=
      (X - 1) ^ (e₀ - min e₀ m) * (X - C ω) ^ (e₁ - min e₁ m) * (X - C (ω ^ 2)) ^ (e₂ - min e₂ m)
    let B' : F[X] :=
      (X - 1) ^ (m - min e₀ m) * (X - C ω) ^ (m - min e₁ m) * (X - C (ω ^ 2)) ^ (m - min e₂ m)
    have hsplit : ∀ a₁ a₂ a₃ b₁ b₂ b₃ : ℕ,
        ((X - 1 : F[X]) ^ min a₁ b₁ * (X - C ω) ^ min a₂ b₂ * (X - C (ω ^ 2)) ^ min a₃ b₃) *
          ((X - 1) ^ (a₁ - min a₁ b₁) * (X - C ω) ^ (a₂ - min a₂ b₂) *
            (X - C (ω ^ 2)) ^ (a₃ - min a₃ b₃)) =
          (X - 1) ^ a₁ * (X - C ω) ^ a₂ * (X - C (ω ^ 2)) ^ a₃ := fun a₁ a₂ a₃ b₁ b₂ b₃ ↦ by
      have hr :
          ((X - 1 : F[X]) ^ min a₁ b₁ * (X - C ω) ^ min a₂ b₂ * (X - C (ω ^ 2)) ^ min a₃ b₃) *
            ((X - 1) ^ (a₁ - min a₁ b₁) * (X - C ω) ^ (a₂ - min a₂ b₂) *
              (X - C (ω ^ 2)) ^ (a₃ - min a₃ b₃)) =
            ((X - 1) ^ min a₁ b₁ * (X - 1) ^ (a₁ - min a₁ b₁)) *
              ((X - C ω) ^ min a₂ b₂ * (X - C ω) ^ (a₂ - min a₂ b₂)) *
              ((X - C (ω ^ 2)) ^ min a₃ b₃ * (X - C (ω ^ 2)) ^ (a₃ - min a₃ b₃)) := by ring
      rw [hr, ← pow_add, ← pow_add, ← pow_add, Nat.add_sub_of_le (Nat.min_le_left _ _),
        Nat.add_sub_of_le (Nat.min_le_left _ _), Nat.add_sub_of_le (Nat.min_le_left _ _)]
    have hg_eq : g = P m * A' := (hsplit e₀ e₁ e₂ m m m).symm
    have hB_eq : (X ^ 3 - 1 : F[X]) ^ m = P m * B' := by
      rw [hX3_fac, mul_pow, mul_pow, ← hsplit m m m e₀ e₁ e₂]; simp only [P, B', Nat.min_comm]
    have hc01 : IsCoprime (X - 1) (X - C ω) := by simpa only [C_1] using isCoprime_X_sub_C hω1.symm
    have hc02 : IsCoprime (X - 1) (X - C (ω ^ 2)) := by
      simpa only [C_1] using isCoprime_X_sub_C h1ω2
    have hc12 : IsCoprime (X - C ω) (X - C (ω ^ 2)) := isCoprime_X_sub_C hω_ω2
    have hcopA0 : IsCoprime ((X - 1) ^ (e₀ - min e₀ m)) B' :=
      ((isCoprime_pow_sub_min (X - 1 : F[X]) e₀ m).mul_right hc01.pow).mul_right hc02.pow
    have hcopA1 : IsCoprime ((X - C ω) ^ (e₁ - min e₁ m)) B' :=
      (hc01.symm.pow.mul_right (isCoprime_pow_sub_min (X - C ω : F[X]) e₁ m)).mul_right hc12.pow
    have hcopA2 : IsCoprime ((X - C (ω ^ 2)) ^ (e₂ - min e₂ m)) B' :=
      (hc02.symm.pow.mul_right hc12.symm.pow).mul_right
        (isCoprime_pow_sub_min (X - C (ω ^ 2) : F[X]) e₂ m)
    rw [hg_eq, hB_eq]
    exact normalize_gcd_eq_of_isCoprime (hP_monic m) ((hcopA0.mul_left hcopA1).mul_left hcopA2)
  have hstep : ∀ (q : F[X]) (e : ℕ),
      q ^ min e (t + 1) = q ^ min e t * (if t < e then q else 1) := fun q e ↦ by
    by_cases h : t < e
    · simp only [Nat.min_eq_right h, Nat.min_eq_right h.le, h, ↓reduceIte, pow_succ]
    · have hle : e ≤ t := Nat.not_lt.mp h
      simp only [Nat.min_eq_left (Nat.le_succ_of_le hle), Nat.min_eq_left hle, h, ↓reduceIte,
        mul_one]
  set Q : F[X] :=
    (if t < e₀ then X - 1 else 1) * (if t < e₁ then X - C ω else 1) *
      (if t < e₂ then X - C (ω ^ 2) else 1)
  have hP_succ : P (t + 1) = P t * Q := by
    dsimp only [P, Q]; rw [hstep (X - 1) e₀, hstep (X - C ω) e₁, hstep (X - C (ω ^ 2)) e₂]; ring
  rw [reducedGenPoly_def, hgcd_eq (t + 1), hgcd_eq t, hP_succ,
    Polynomial.mul_divByMonic_cancel_left Q (hP_monic t)]

/-- In characteristic `p > 3`, `(3 : F) ≠ 0`. -/
theorem three_ne_zero_of_three_lt {F : Type*} [Field F] {p : ℕ} [CharP F p] (hp : 3 < p) :
    (3 : F) ≠ 0 := by
  rw [show (3 : F) = ((3 : ℕ) : F) by norm_num, ne_eq, CharP.cast_eq_zero_iff F p]
  exact Nat.not_dvd_of_pos_of_lt (by decide) hp

private lemma isCoprime_X_sub_one_X_sq_add_X_add_one {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) :
    IsCoprime (X - 1 : F[X]) (X ^ 2 + X + 1) := by
  refine ⟨-C (3 : F)⁻¹ * (X + 2), C (3 : F)⁻¹, ?_⟩
  calc
    -C (3 : F)⁻¹ * (X + 2) * (X - 1) + C (3 : F)⁻¹ * (X ^ 2 + X + 1)
      = C (3 : F)⁻¹ * 3 := by ring
    _ = C ((3 : F)⁻¹ * 3) := by rw [← map_ofNat C 3, ← Polynomial.C_mul]
    _ = 1 := by rw [inv_mul_cancel₀ h3, map_one]

/-- Over a field `F` in which `3 ≠ 0`, if `(X - 1) ^ m` divides `A.comp (X ^ 3)`, then
`(X - 1) ^ m` divides `A`. -/
theorem X_sub_one_pow_dvd_of_dvd_comp_X_cubed {F : Type*} [Field F] (h3 : (3 : F) ≠ 0)
    {m : ℕ} {A : F[X]} (hdvd : (X - 1) ^ m ∣ A.comp (X ^ 3)) : (X - 1) ^ m ∣ A := by
  induction m generalizing A with
  | zero => rw [pow_zero]; exact one_dvd A
  | succ m ih =>
    have hdvd1 : X - 1 ∣ A.comp (X ^ 3) :=
      (dvd_pow_self (X - 1) (Nat.succ_ne_zero m)).trans hdvd
    have heval : A.eval 1 = 0 := by
      rw [← C_1, dvd_iff_isRoot, IsRoot.def, eval_comp, eval_pow, eval_X, one_pow] at hdvd1
      exact hdvd1
    have hdvdA : X - 1 ∣ A := by rwa [← C_1, dvd_iff_isRoot, IsRoot.def]
    obtain ⟨A₁, rfl⟩ := hdvdA
    have hcomp : ((X - 1) * A₁).comp (X ^ 3) =
        (X - 1) * ((X ^ 2 + X + 1) * A₁.comp (X ^ 3)) := by
      rw [mul_comp, sub_comp, X_comp, one_comp]; ring
    rw [pow_succ', hcomp] at hdvd
    have hX1_ne : (X - 1 : F[X]) ≠ 0 := by
      simpa only [C_1] using (monic_X_sub_C (1 : F)).ne_zero
    have hdvd_mul : (X - 1) ^ m ∣ (X ^ 2 + X + 1) * A₁.comp (X ^ 3) :=
      (mul_dvd_mul_iff_left hX1_ne).mp hdvd
    have hcop : IsCoprime ((X - 1 : F[X]) ^ m) (X ^ 2 + X + 1) :=
      (isCoprime_X_sub_one_X_sq_add_X_add_one h3).pow_left
    rw [pow_succ']
    exact mul_dvd_mul_left (X - 1) (ih (hcop.dvd_of_dvd_mul_left hdvd_mul))

/-- Any odd prime `p` satisfying `3 ∣ p - 1` satisfies `7 ≤ p`. -/
theorem seven_le_of_prime_of_odd_of_three_dvd_sub_one {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hdvd : 3 ∣ p - 1) : 7 ≤ p := by
  have hp2 : 2 ≤ p := hp.two_le
  by_contra hlt
  have hcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact hodd rfl
  · omega
  · exact absurd hp (by decide)
  · omega
  · exact absurd hp (by decide)

/-- For any odd prime `p` with `3 ∣ p - 1`, `ZMod p` contains a primitive third root of unity
`ω ≠ 1` satisfying `ω ^ 2 + ω + 1 = 0`. -/
theorem exists_primThirdRoot_zmod {p : ℕ} [hp : Fact p.Prime] (hodd : p ≠ 2)
    (hdvd : 3 ∣ p - 1) : ∃ ω : ZMod p, ω ≠ 1 ∧ ω ^ 2 + ω + 1 = 0 := by
  have hp7 : 7 ≤ p := seven_le_of_prime_of_odd_of_three_dvd_sub_one hp.out hodd hdvd
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
  let k : ℕ := (p - 1) / 3
  have hk_mul : k * 3 = p - 1 := Nat.div_mul_cancel hdvd
  have hk_pos : 0 < k := by omega
  let u : (ZMod p)ˣ := g ^ k
  have hu3 : u ^ 3 = 1 := by
    dsimp [u]; rw [← pow_mul, hk_mul, ← hord, pow_orderOf_eq_one]
  have hu_ne : u ≠ 1 := by
    intro hu1
    have hdvd_k : p - 1 ∣ k := by
      rw [← hord]; exact orderOf_dvd_iff_pow_eq_one.mpr hu1
    have hle : p - 1 ≤ k := Nat.le_of_dvd hk_pos hdvd_k
    omega
  let ω : ZMod p := (u : ZMod p)
  have hω1 : ω ≠ 1 := fun h ↦ hu_ne (Units.ext h)
  have hω3 : ω ^ 3 = 1 := by
    dsimp [ω]; rw [← Units.val_pow_eq_pow_val, hu3, Units.val_one]
  have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
    calc
      (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hω3
  exact ⟨ω, hω1, (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω1)⟩

end StrideThreeBridgeAndCyclotomicHelpers

end Papers.arxiv_2012_05050
