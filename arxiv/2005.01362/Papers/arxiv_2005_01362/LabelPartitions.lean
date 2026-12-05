module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. van Waaij, B. J. K. Kleijn, "Uncertainty
   quantification in the stochastic block model with an unknown number of classes",
   arXiv:2005.01362 (arXiv:2005.01362v1), https://arxiv.org/abs/2005.01362. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith

/-!
# Class Assignment Vectors, Label-Permutation Quotients, and Vertex Partitions

This module formalizes the class-assignment parameter spaces and partition quotient from Section 2
of van Waaij and Kleijn (`arXiv:2005.01362v1`) under standard Lean axioms:

1. **Ordered class-size vectors**: `classCount`, `IsClassSizeVector`, and `HasClassSizes`, encoding
   sorted positive block-size vectors `m = (m₁, …, m_ℓ)` summing to `n` and labelings matching `m`
   up to a permutation of labels.
2. **Label-permutation quotient and set partitions**: `labelSetoid`, `LabelClass`, fiber partitions
   `finpartitionOfLabelVec` and `finpartitionOfLabelClass`, the canonical equivalence
   `surjLabelClassEquivFinpartition` identifying surjective label-equivalence classes with
   `ℓ`-part `Finpartition`s of `Finset.univ : Finset (Fin n)`, and the partition parameter space
   `partTheta` ($\Theta_{\bm m}$) together with `labelClassSetEquivPartTheta` and nonemptiness.

## Main declarations

- `Papers.arxiv_2005_01362.classCount`,
  `Papers.arxiv_2005_01362.IsClassSizeVector`,
  `Papers.arxiv_2005_01362.HasClassSizes`.
- `Papers.arxiv_2005_01362.labelSetoid`,
  `Papers.arxiv_2005_01362.LabelClass`,
  `Papers.arxiv_2005_01362.finpartitionOfLabelVec`,
  `Papers.arxiv_2005_01362.finpartitionOfLabelClass`,
  `Papers.arxiv_2005_01362.surjLabelClassEquivFinpartition`.
- `Papers.arxiv_2005_01362.partTheta`,
  `Papers.arxiv_2005_01362.labelClassSetEquivPartTheta`,
  `Papers.arxiv_2005_01362.nonempty_partTheta_of_isClassSizeVector`.

## Source correspondence

- `hierarchicalprior.tex`: Section 2 (lines 459–518, Equation (2)).
-/

public section

namespace Papers.arxiv_2005_01362

open Finset

/-- Number of vertices assigned label `a : Fin ℓ` under class assignment vector `θ'`. -/
def classCount {n ℓ : ℕ} (θ' : Fin n → Fin ℓ) (a : Fin ℓ) : ℕ :=
  #(Finset.univ.filter fun i : Fin n ↦ θ' i = a)

/-- Definitional unfolding of `classCount`. -/
theorem classCount_def {n ℓ : ℕ} (θ' : Fin n → Fin ℓ) (a : Fin ℓ) :
    classCount θ' a = #(Finset.univ.filter fun i : Fin n ↦ θ' i = a) := by rfl

/-- Sum of `classCount` over all labels `a : Fin ℓ` equals `n`. -/
@[simp]
theorem sum_classCount {n ℓ : ℕ} (θ' : Fin n → Fin ℓ) :
    ∑ a : Fin ℓ, classCount θ' a = n := by
  simp only [classCount_def]
  have := Finset.card_eq_sum_card_fiberwise (f := θ') (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin ℓ))) (fun _ _ ↦ Finset.mem_univ _)
  simpa using this.symm

/-- `classCount` under post-composition by a label permutation `π : Equiv.Perm (Fin ℓ)`. -/
@[simp]
theorem classCount_perm_comp {n ℓ : ℕ} (π : Equiv.Perm (Fin ℓ)) (θ' : Fin n → Fin ℓ) (a : Fin ℓ) :
    classCount (fun i ↦ π (θ' i)) a = classCount θ' (π.symm a) := by
  simp only [classCount_def]
  congr 1; ext i; simp [π.eq_symm_apply]

/-- Predicate that `m : Fin ℓ → ℕ` is a sorted positive class-size vector partitioning `n` vertices
into `ℓ` nonempty classes (`1 ≤ m₀ ≤ ⋯ ≤ m_{ℓ-1}` and `∑ a, m a = n`). -/
def IsClassSizeVector (n ℓ : ℕ) (m : Fin ℓ → ℕ) : Prop :=
  (∀ a : Fin ℓ, 1 ≤ m a) ∧ Monotone m ∧ ∑ a : Fin ℓ, m a = n

/-- Definitional unfolding of `IsClassSizeVector`. -/
theorem isClassSizeVector_def (n ℓ : ℕ) (m : Fin ℓ → ℕ) :
    IsClassSizeVector n ℓ m =
      ((∀ a : Fin ℓ, 1 ≤ m a) ∧ Monotone m ∧ ∑ a : Fin ℓ, m a = n) := by rfl

/-- Equivalence characterization of `IsClassSizeVector`. -/
@[simp, grind =]
theorem isClassSizeVector_iff {n ℓ : ℕ} {m : Fin ℓ → ℕ} :
    IsClassSizeVector n ℓ m ↔ (∀ a : Fin ℓ, 1 ≤ m a) ∧ Monotone m ∧ ∑ a : Fin ℓ, m a = n := by
  rfl

/-- A class assignment vector `θ' : Fin n → Fin ℓ` has class sizes `m` if its label counts match
`m` up to a permutation of labels. -/
def HasClassSizes {n ℓ : ℕ} (m : Fin ℓ → ℕ) (θ' : Fin n → Fin ℓ) : Prop :=
  ∃ σ : Equiv.Perm (Fin ℓ), ∀ a : Fin ℓ, classCount θ' (σ a) = m a

/-- Definitional unfolding of `HasClassSizes`. -/
theorem hasClassSizes_def {n ℓ : ℕ} (m : Fin ℓ → ℕ) (θ' : Fin n → Fin ℓ) :
    HasClassSizes m θ' =
      (∃ σ : Equiv.Perm (Fin ℓ), ∀ a : Fin ℓ, classCount θ' (σ a) = m a) := by rfl

/-- Equivalence characterization of `HasClassSizes`. -/
@[simp, grind =]
theorem hasClassSizes_iff {n ℓ : ℕ} {m : Fin ℓ → ℕ} {θ' : Fin n → Fin ℓ} :
    HasClassSizes m θ' ↔ ∃ σ : Equiv.Perm (Fin ℓ), ∀ a : Fin ℓ, classCount θ' (σ a) = m a := by
  rfl

/-- `HasClassSizes` is invariant under permuting the labels of `θ'`. -/
theorem hasClassSizes_perm_comp_iff {n ℓ : ℕ} {m : Fin ℓ → ℕ} (π : Equiv.Perm (Fin ℓ))
    (θ' : Fin n → Fin ℓ) :
    HasClassSizes m (fun i ↦ π (θ' i)) ↔ HasClassSizes m θ' := by
  refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨π.symm * σ, fun a ↦ by simpa using hσ a⟩,
    fun ⟨σ, hσ⟩ ↦ ⟨π * σ, fun a ↦ by simpa using hσ a⟩⟩

/-- Every labeling satisfying `HasClassSizes m θ'` with `∀ a, 1 ≤ m a` is surjective. -/
theorem surjective_of_hasClassSizes {n ℓ : ℕ} {m : Fin ℓ → ℕ} (hm : ∀ a, 1 ≤ m a)
    {θ' : Fin n → Fin ℓ} (hθ : HasClassSizes m θ') : Function.Surjective θ' := by
  obtain ⟨σ, hσ⟩ := hθ
  intro a
  have hpos : 0 < classCount θ' a := by
    have := hσ (σ.symm a)
    simp only [Equiv.apply_symm_apply] at this
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (this ▸ hm (σ.symm a))
  rw [classCount_def, Finset.card_pos] at hpos
  obtain ⟨i, hi⟩ := hpos
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- Label-permutation equivalence relation on class assignment vectors `Fin n → Fin ℓ`. -/
def labelSetoid (n ℓ : ℕ) : Setoid (Fin n → Fin ℓ) where
  r θ₁' θ₂' := ∃ π : Equiv.Perm (Fin ℓ), ∀ i, θ₁' i = π (θ₂' i)
  iseqv :=
    { refl := fun _ ↦ ⟨1, fun _ ↦ rfl⟩
      symm := fun ⟨π, hπ⟩ ↦ ⟨π.symm, fun i ↦ by rw [hπ i, π.symm_apply_apply]⟩
      trans := fun ⟨π₁, h₁⟩ ⟨π₂, h₂⟩ ↦ ⟨π₁ * π₂, fun i ↦ by rw [h₁ i, h₂ i]; rfl⟩ }

/-- Characterization of equivalence under `labelSetoid`. -/
@[simp, grind =]
theorem labelSetoid_iff {n ℓ : ℕ} {θ₁' θ₂' : Fin n → Fin ℓ} :
    (labelSetoid n ℓ).r θ₁' θ₂' ↔ ∃ π : Equiv.Perm (Fin ℓ), ∀ i, θ₁' i = π (θ₂' i) := by rfl

/-- Space of equivalence classes of `ℓ`-labelings of `n` vertices modulo label permutations. -/
abbrev LabelClass (n ℓ : ℕ) : Type := Quotient (labelSetoid n ℓ)

/-- Predicate that a label equivalence class consists of surjective labelings. -/
def LabelClass.Surjective {n ℓ : ℕ} : LabelClass n ℓ → Prop :=
  Quotient.lift Function.Surjective fun _ _ ⟨π, hπ⟩ ↦ propext
    ⟨fun h b ↦ let ⟨i, hi⟩ := h (π b)
      ⟨i, π.injective (by rw [← hπ i, hi])⟩,
     fun h b ↦ let ⟨i, hi⟩ := h (π.symm b)
      ⟨i, by rw [hπ i, hi, π.apply_symm_apply]⟩⟩

@[simp]
theorem LabelClass.surjective_mk {n ℓ : ℕ} (θ' : Fin n → Fin ℓ) :
    LabelClass.Surjective (Quotient.mk (labelSetoid n ℓ) θ') ↔ Function.Surjective θ' := by rfl

/-- Finset $\Theta'_{\bm m}$ of class assignment vectors with class-size vector `m`. -/
noncomputable def labelVecSet {n ℓ : ℕ} (m : Fin ℓ → ℕ) : Finset (Fin n → Fin ℓ) := by
  classical
  exact Finset.univ.filter fun θ' ↦ HasClassSizes m θ'

@[simp]
theorem mem_labelVecSet_iff {n ℓ : ℕ} {m : Fin ℓ → ℕ} {θ' : Fin n → Fin ℓ} :
    θ' ∈ labelVecSet m ↔ HasClassSizes m θ' := by
  classical
  simp [labelVecSet]

/-- Finset $\Theta_{\bm m} = \Theta'_{\bm m} / {\sim}$ of label equivalence classes with sizes
`m`. -/
noncomputable def labelClassSet {n ℓ : ℕ} (m : Fin ℓ → ℕ) : Finset (LabelClass n ℓ) := by
  classical
  exact (labelVecSet m).image (Quotient.mk (labelSetoid n ℓ))

@[simp]
theorem mem_labelClassSet_iff {n ℓ : ℕ} {m : Fin ℓ → ℕ} {θ' : Fin n → Fin ℓ} :
    Quotient.mk (labelSetoid n ℓ) θ' ∈ labelClassSet m ↔ HasClassSizes m θ' := by
  classical
  simp only [labelClassSet, Finset.mem_image, mem_labelVecSet_iff]
  refine ⟨fun ⟨η', hη', heq⟩ ↦ ?_, fun h ↦ ⟨θ', h, rfl⟩⟩
  obtain ⟨π, hπ⟩ := Quotient.exact heq
  have hfun : θ' = fun i ↦ π.symm (η' i) := funext fun i ↦ by rw [hπ i, π.symm_apply_apply]
  rw [hfun, hasClassSizes_perm_comp_iff]
  exact hη'

/-- Finite set partition of `Finset.univ : Finset (Fin n)` induced by the fibers of a class
assignment vector `θ' : Fin n → Fin ℓ`. -/
noncomputable def finpartitionOfLabelVec {n ℓ : ℕ} (θ' : Fin n → Fin ℓ) :
    Finpartition (Finset.univ : Finset (Fin n)) := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker θ')

/-- Two vertices lie in the same part of `finpartitionOfLabelVec θ'` iff they carry the same label
under `θ'`. -/
@[simp]
theorem part_finpartitionOfLabelVec_eq_iff {n ℓ : ℕ} (θ' : Fin n → Fin ℓ) (i j : Fin n) :
    (finpartitionOfLabelVec θ').part i = (finpartitionOfLabelVec θ').part j ↔ θ' i = θ' j := by
  classical
  have hmem : ∀ x y : Fin n, y ∈ (finpartitionOfLabelVec θ').part x ↔ θ' y = θ' x := fun x y ↦ by
    unfold finpartitionOfLabelVec
    rw [Finpartition.mem_part_ofSetoid_iff_rel]
    exact eq_comm
  constructor
  · intro heq
    have hi : i ∈ (finpartitionOfLabelVec θ').part j := heq ▸
      (finpartitionOfLabelVec θ').mem_part (Finset.mem_univ i)
    exact (hmem j i).mp hi
  · intro hij
    ext y
    rw [hmem i y, hmem j y, hij]

/-- Parts of `finpartitionOfLabelVec θ'` are the nonempty fibers `{i | θ' i = a}` over the image of
`θ'`. -/
theorem parts_finpartitionOfLabelVec {n ℓ : ℕ} (θ' : Fin n → Fin ℓ) :
    (finpartitionOfLabelVec θ').parts =
      (Finset.univ.image θ').image fun a ↦ Finset.univ.filter fun i ↦ θ' i = a := by
  classical
  ext S
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hS
    obtain ⟨x, hx⟩ := (finpartitionOfLabelVec θ').nonempty_of_mem_parts hS
    have hpart := (finpartitionOfLabelVec θ').part_eq_of_mem hS hx
    refine ⟨θ' x, ⟨x, rfl⟩, ?_⟩
    rw [← hpart]
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold finpartitionOfLabelVec
    rw [Finpartition.mem_part_ofSetoid_iff_rel]
    exact eq_comm
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    have hx : (Finset.univ.filter fun i ↦ θ' i = θ' x) = (finpartitionOfLabelVec θ').part x := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold finpartitionOfLabelVec
      rw [Finpartition.mem_part_ofSetoid_iff_rel]
      exact eq_comm
    rw [hx]
    exact (finpartitionOfLabelVec θ').part_mem.2 (Finset.mem_univ x)

/-- `finpartitionOfLabelVec` is invariant under label-permutation equivalence. -/
theorem finpartitionOfLabelVec_eq_of_labelSetoid {n ℓ : ℕ} {θ₁' θ₂' : Fin n → Fin ℓ}
    (h : (labelSetoid n ℓ).r θ₁' θ₂') :
    finpartitionOfLabelVec θ₁' = finpartitionOfLabelVec θ₂' := by
  classical
  obtain ⟨π, hπ⟩ := h
  refine Finpartition.ext ?_
  rw [parts_finpartitionOfLabelVec, parts_finpartitionOfLabelVec]
  ext S
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨θ₂' x, ⟨x, rfl⟩, ?_⟩
    ext y; simp [hπ, π.apply_eq_iff_eq]
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨θ₁' x, ⟨x, rfl⟩, ?_⟩
    ext y; simp [hπ, π.apply_eq_iff_eq]

/-- Finite set partition induced by a label equivalence class in `LabelClass n ℓ`. -/
noncomputable def finpartitionOfLabelClass {n ℓ : ℕ} :
    LabelClass n ℓ → Finpartition (Finset.univ : Finset (Fin n)) :=
  Quotient.lift finpartitionOfLabelVec fun _ _ h ↦ finpartitionOfLabelVec_eq_of_labelSetoid h

@[simp]
theorem finpartitionOfLabelClass_mk {n ℓ : ℕ} (θ' : Fin n → Fin ℓ) :
    finpartitionOfLabelClass (Quotient.mk (labelSetoid n ℓ) θ') = finpartitionOfLabelVec θ' := by
  rfl

/-- When `θ' : Fin n → Fin ℓ` is surjective, `finpartitionOfLabelVec θ'` has `ℓ` parts. -/
theorem card_parts_finpartitionOfLabelVec_of_surjective {n ℓ : ℕ} {θ' : Fin n → Fin ℓ}
    (hθ : Function.Surjective θ') :
    (finpartitionOfLabelVec θ').parts.card = ℓ := by
  classical
  rw [parts_finpartitionOfLabelVec, Finset.image_univ_of_surjective hθ, Finset.card_image_of_injOn]
  · simp
  · intro a _ b _ hab
    obtain ⟨i, rfl⟩ := hθ a
    simpa using congrArg (i ∈ ·) hab

/-- Every finite partition `P` of `Fin n` with `P.parts.card = ℓ` admits a surjective labeling
representative `θ' : Fin n → Fin ℓ`. -/
theorem exists_surjective_labelVec_of_finpartition {n ℓ : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (hP : P.parts.card = ℓ) :
    ∃ θ' : Fin n → Fin ℓ, Function.Surjective θ' ∧ finpartitionOfLabelVec θ' = P := by
  classical
  let e : P.parts ≃ Fin ℓ := Fintype.equivFinOfCardEq (by simp [hP])
  let θ' : Fin n → Fin ℓ := fun i ↦ e ⟨P.part i, P.part_mem.2 (Finset.mem_univ i)⟩
  have hsurj : Function.Surjective θ' := by
    intro a
    let C : Finset (Fin n) := (e.symm a).1
    have hC : C ∈ P.parts := (e.symm a).2
    obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts hC
    refine ⟨i, ?_⟩
    dsimp [θ']
    have hpart : P.part i = C := P.part_eq_of_mem hC hi
    have hsub : (⟨P.part i, P.part_mem.2 (Finset.mem_univ i)⟩ : P.parts) = e.symm a :=
      Subtype.ext hpart
    rw [hsub, e.apply_symm_apply]
  refine ⟨θ', hsurj, Finpartition.ext ?_⟩
  rw [parts_finpartitionOfLabelVec, Finset.image_univ_of_surjective hsurj]
  ext S
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    have hEq : (Finset.univ.filter fun i : Fin n ↦ θ' i = a) = (e.symm a).1 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, θ']
      constructor
      · intro h
        have h1 : (⟨P.part i, P.part_mem.2 (Finset.mem_univ i)⟩ : P.parts) = e.symm a :=
          e.injective (by simpa using h)
        have hpart : P.part i = (e.symm a).1 := congrArg Subtype.val h1
        have hmem : i ∈ P.part i := P.mem_part (Finset.mem_univ i)
        rwa [hpart] at hmem
      · intro hi
        have hp : P.part i = (e.symm a).1 := P.part_eq_of_mem (e.symm a).2 hi
        have h1 : (⟨P.part i, P.part_mem.2 (Finset.mem_univ i)⟩ : P.parts) = e.symm a :=
          Subtype.ext hp
        rw [h1, e.apply_symm_apply]
    rw [hEq]
    exact (e.symm a).2
  · intro hS
    refine ⟨e ⟨S, hS⟩, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, θ']
    constructor
    · intro h
      have h1 : P.part i = S := congrArg Subtype.val (e.injective h)
      rw [← h1]
      exact P.mem_part (Finset.mem_univ i)
    · intro hi
      exact congrArg e (Subtype.ext (P.part_eq_of_mem hS hi))

/-- Two surjective class assignment vectors induce the same `Finpartition` iff they are equivalent
under `labelSetoid`. -/
theorem finpartitionOfLabelVec_eq_iff_labelSetoid {n ℓ : ℕ} {θ₁' θ₂' : Fin n → Fin ℓ}
    (h₁ : Function.Surjective θ₁') (h₂ : Function.Surjective θ₂') :
    finpartitionOfLabelVec θ₁' = finpartitionOfLabelVec θ₂' ↔ (labelSetoid n ℓ).r θ₁' θ₂' := by
  refine ⟨fun hEq ↦ ?_, finpartitionOfLabelVec_eq_of_labelSetoid⟩
  have hiff : ∀ i j, θ₁' i = θ₁' j ↔ θ₂' i = θ₂' j := fun i j ↦ by
    rw [← part_finpartitionOfLabelVec_eq_iff θ₁', hEq, part_finpartitionOfLabelVec_eq_iff θ₂']
  let inv₁ : Fin ℓ → Fin n := fun a ↦ (h₁ a).choose
  let inv₂ : Fin ℓ → Fin n := fun b ↦ (h₂ b).choose
  have hinv₁ : ∀ a, θ₁' (inv₁ a) = a := fun a ↦ (h₁ a).choose_spec
  have hinv₂ : ∀ b, θ₂' (inv₂ b) = b := fun b ↦ (h₂ b).choose_spec
  let π : Equiv.Perm (Fin ℓ) :=
    { toFun := fun b ↦ θ₁' (inv₂ b)
      invFun := fun a ↦ θ₂' (inv₁ a)
      left_inv := fun b ↦ by
        dsimp only
        have := (hiff (inv₁ (θ₁' (inv₂ b))) (inv₂ b)).mp (hinv₁ _)
        rw [this, hinv₂]
      right_inv := fun a ↦ by
        dsimp only
        have := (hiff (inv₂ (θ₂' (inv₁ a))) (inv₁ a)).mpr (hinv₂ _)
        rw [this, hinv₁] }
  refine ⟨π, fun i ↦ ?_⟩
  change θ₁' i = θ₁' (inv₂ (θ₂' i))
  exact (hiff i (inv₂ (θ₂' i))).mpr (hinv₂ (θ₂' i)).symm

/-- Canonical equivalence between surjective label equivalence classes in `LabelClass n ℓ` and
finite partitions of `Fin n` into `ℓ` nonempty blocks. -/
noncomputable def surjLabelClassEquivFinpartition (n ℓ : ℕ) :
    {θ : LabelClass n ℓ // LabelClass.Surjective θ} ≃
      {P : Finpartition (Finset.univ : Finset (Fin n)) // P.parts.card = ℓ} where
  toFun θ := ⟨finpartitionOfLabelClass θ.1, by
    obtain ⟨θ', hθ'⟩ := θ
    induction θ' using Quotient.ind with
    | _ v =>
      exact card_parts_finpartitionOfLabelVec_of_surjective ((LabelClass.surjective_mk v).mp hθ')⟩
  invFun P :=
    let ex := exists_surjective_labelVec_of_finpartition P.1 P.2
    ⟨Quotient.mk (labelSetoid n ℓ) ex.choose, (LabelClass.surjective_mk _).mpr ex.choose_spec.1⟩
  left_inv θ := Subtype.ext <| by
    obtain ⟨θ, hθ⟩ := θ
    induction θ using Quotient.ind with
    | _ θ' =>
      have hθ' : Function.Surjective θ' := (LabelClass.surjective_mk θ').mp hθ
      apply Quotient.sound
      dsimp only
      let ex := exists_surjective_labelVec_of_finpartition (finpartitionOfLabelVec θ')
        (card_parts_finpartitionOfLabelVec_of_surjective hθ')
      exact (finpartitionOfLabelVec_eq_iff_labelSetoid ex.choose_spec.1 hθ').mp
        ex.choose_spec.2
  right_inv P := Subtype.ext <| by
    dsimp only [finpartitionOfLabelClass_mk]
    exact (exists_surjective_labelVec_of_finpartition P.1 P.2).choose_spec.2

/-- Partition parameter space $\Theta_{\bm m} \subseteq \mathrm{Finpartition}(\mathrm{univ})$
associated with a class-size vector `m : Fin ℓ → ℕ`. -/
noncomputable def partTheta {n ℓ : ℕ} (m : Fin ℓ → ℕ) :
    Finset (Finpartition (Finset.univ : Finset (Fin n))) :=
  (labelClassSet m).image finpartitionOfLabelClass

@[simp]
theorem mem_partTheta_iff {n ℓ : ℕ} {m : Fin ℓ → ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} :
    P ∈ partTheta m ↔
      ∃ θ' : Fin n → Fin ℓ, HasClassSizes m θ' ∧ finpartitionOfLabelVec θ' = P := by
  simp [partTheta, labelClassSet]

/-- Every partition in `partTheta m` (when `∀ a, 1 ≤ m a`) has `ℓ` parts. -/
theorem card_parts_of_mem_partTheta {n ℓ : ℕ} {m : Fin ℓ → ℕ} (hm : ∀ a, 1 ≤ m a)
    {P : Finpartition (Finset.univ : Finset (Fin n))} (hP : P ∈ partTheta m) :
    P.parts.card = ℓ := by
  obtain ⟨θ', hθ', rfl⟩ := mem_partTheta_iff.mp hP
  exact card_parts_finpartitionOfLabelVec_of_surjective (surjective_of_hasClassSizes hm hθ')

/-- Equivalence between the quotient set `labelClassSet m` and `partTheta m` when `∀ a, 1 ≤ m a`. -/
noncomputable def labelClassSetEquivPartTheta {n ℓ : ℕ} {m : Fin ℓ → ℕ}
    (hm : ∀ a, 1 ≤ m a) :
    {θ : LabelClass n ℓ // θ ∈ labelClassSet m} ≃
      {P : Finpartition (Finset.univ : Finset (Fin n)) // P ∈ partTheta m} where
  toFun θ := ⟨finpartitionOfLabelClass θ.1, Finset.mem_image_of_mem _ θ.2⟩
  invFun P :=
    let h := mem_partTheta_iff.mp P.2
    ⟨Quotient.mk (labelSetoid n ℓ) h.choose, mem_labelClassSet_iff.mpr h.choose_spec.1⟩
  left_inv θ := Subtype.ext <| by
    obtain ⟨θ, hθ⟩ := θ
    induction θ using Quotient.ind with
    | _ θ' =>
      have hθ' := mem_labelClassSet_iff.mp hθ
      have hsurj := surjective_of_hasClassSizes hm hθ'
      let hP := mem_partTheta_iff.mp (Finset.mem_image_of_mem finpartitionOfLabelClass hθ)
      have hsurj2 := surjective_of_hasClassSizes hm hP.choose_spec.1
      apply Quotient.sound
      exact (finpartitionOfLabelVec_eq_iff_labelSetoid hsurj2 hsurj).mp hP.choose_spec.2
  right_inv P := Subtype.ext <| by
    obtain ⟨P, hP⟩ := P
    exact (mem_partTheta_iff.mp hP).choose_spec.2

/-- Every valid sorted class-size vector `IsClassSizeVector n ℓ m` yields a nonempty partition set
`partTheta m`. -/
theorem nonempty_partTheta_of_isClassSizeVector {n ℓ : ℕ} {m : Fin ℓ → ℕ}
    (hm : IsClassSizeVector n ℓ m) : (partTheta (n := n) m).Nonempty := by
  classical
  have hsum : ∑ a : Fin ℓ, m a = n := hm.2.2
  let prefixSum : ℕ → ℕ := fun k ↦ ∑ a : Fin ℓ, if a.1 < k then m a else 0
  have hprefix_mono : Monotone prefixSum := fun j k hjk ↦ Finset.sum_le_sum fun a _ ↦ by
    split_ifs <;> omega
  have hprefix_top : prefixSum ℓ = n := by
    simp only [prefixSum, ← hsum]
    refine Finset.sum_congr rfl fun a _ ↦ by simp [a.isLt]
  have hprefix_step : ∀ a : Fin ℓ, prefixSum a.1 + m a = prefixSum (a.1 + 1) := fun a ↦ by
    simp only [prefixSum]
    calc (∑ b : Fin ℓ, if b.1 < a.1 then m b else 0) + m a
        = ∑ b : Fin ℓ, ((if b.1 < a.1 then m b else 0) + if b = a then m a else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a (fun _ ↦ m a)]
          simp
      _ = ∑ b : Fin ℓ, if b.1 < a.1 + 1 then m b else 0 := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          by_cases hba : b = a
          · subst hba; simp
          · have hlt : b.1 < a.1 + 1 ↔ b.1 < a.1 := by
              have : b.1 ≠ a.1 := Fin.val_injective.ne hba
              omega
            simp [hba, hlt]
  have hex : ∀ i : Fin n, ∃ a : Fin ℓ, prefixSum a.1 ≤ i.1 ∧ i.1 < prefixSum (a.1 + 1) := by
    intro i
    have h0 : prefixSum 0 = 0 := by simp [prefixSum]
    let S := (Finset.univ : Finset (Fin ℓ)).filter fun a ↦ i.1 < prefixSum (a.1 + 1)
    have hS : S.Nonempty := by
      cases ℓ with
      | zero =>
        exfalso
        have hzero : 0 = n := by simpa using hsum
        exact Nat.not_lt_zero i.1 (hzero.symm ▸ i.isLt)
      | succ ℓ' =>
        refine ⟨⟨ℓ', Nat.lt_succ_self _⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [hprefix_top]; exact i.isLt
    let a := S.min' hS
    refine ⟨a, ?_, (Finset.mem_filter.mp (S.min'_mem hS)).2⟩
    by_cases ha0 : a.1 = 0
    · rw [ha0, h0]; exact Nat.zero_le _
    · let a' : Fin ℓ := ⟨a.1 - 1, by omega⟩
      have ha'lt : a' < a := by change a.1 - 1 < a.1; omega
      have ha'not : a' ∉ S := fun hmem ↦ (Finset.min'_le S a' hmem).not_gt ha'lt
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha'not
      rwa [show a'.1 + 1 = a.1 by change a.1 - 1 + 1 = a.1; omega] at ha'not
  let θ' : Fin n → Fin ℓ := fun i ↦ (hex i).choose
  have hθ'_bounds : ∀ i, prefixSum (θ' i).1 ≤ i.1 ∧ i.1 < prefixSum ((θ' i).1 + 1) :=
    fun i ↦ (hex i).choose_spec
  have hθ'_eq_iff : ∀ (i : Fin n) (a : Fin ℓ),
      θ' i = a ↔ prefixSum a.1 ≤ i.1 ∧ i.1 < prefixSum (a.1 + 1) := by
    intro i a
    refine ⟨fun h ↦ h ▸ hθ'_bounds i, fun ⟨h1, h2⟩ ↦ ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with hlt | hgt
    · have hle : prefixSum ((θ' i).1 + 1) ≤ prefixSum a.1 := hprefix_mono (Nat.succ_le_of_lt hlt)
      linarith [(hθ'_bounds i).2]
    · have hle : prefixSum (a.1 + 1) ≤ prefixSum (θ' i).1 := hprefix_mono (Nat.succ_le_of_lt hgt)
      linarith [(hθ'_bounds i).1]
  refine ⟨finpartitionOfLabelVec θ', mem_partTheta_iff.mpr ⟨θ', ⟨1, fun a ↦ ?_⟩, rfl⟩⟩
  simp only [Equiv.Perm.coe_one, id_eq, classCount_def]
  have hle_top : prefixSum (a.1 + 1) ≤ n := hprefix_top ▸ hprefix_mono a.isLt
  have hfilter : (Finset.univ.filter fun i : Fin n ↦ θ' i = a) =
      (Finset.Ico (prefixSum a.1) (prefixSum (a.1 + 1))).attach.map
        ⟨fun x ↦ ⟨x.1, (Finset.mem_Ico.mp x.2).2.trans_le hle_top⟩,
          fun x y h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hθ'_eq_iff, Finset.mem_map,
      Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨i.1, ⟨h1, h2⟩, Fin.ext rfl⟩,
      fun ⟨x, hx, hxi⟩ ↦ by subst hxi; exact hx⟩
  rw [hfilter, Finset.card_map, Finset.card_attach, Nat.card_Ico, ← hprefix_step a]
  omega

/-- Every block `C ∈ P.parts` of a partition `P ∈ partTheta m` has cardinality `m a` for some
`a : Fin ℓ`. -/
theorem card_part_mem_range_of_mem_partTheta {n ℓ : ℕ} {m : Fin ℓ → ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} (hP : P ∈ partTheta m)
    {C : Finset (Fin n)} (hC : C ∈ P.parts) :
    ∃ a : Fin ℓ, C.card = m a := by
  classical
  obtain ⟨θ', ⟨σ, hσ⟩, rfl⟩ := mem_partTheta_iff.mp hP
  rw [parts_finpartitionOfLabelVec, Finset.mem_image] at hC
  obtain ⟨b, _, rfl⟩ := hC
  refine ⟨σ.symm b, ?_⟩
  simpa [classCount_def] using hσ (σ.symm b)

end Papers.arxiv_2005_01362
