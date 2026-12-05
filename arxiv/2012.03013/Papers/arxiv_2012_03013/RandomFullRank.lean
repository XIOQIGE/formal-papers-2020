module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pavel Pudlák, "On matrices potentially useful for tree codes", arXiv:2012.03013 (v1),
https://arxiv.org/abs/2012.03013v1. Original paper copyright (c) 2020 the author(s), licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic
public import PaperLib.Analysis.TotalPositivity.PascalMatrix
public import PaperLib.InformationTheory.Coding.SeparableCode.EntropyBound
public import Papers.arxiv_2012_03013.BlockMatrices
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Random Block-Triangular Matrices and Total Full Rank

Formalizes Section 3 Proposition 2 (, Claim 1 , Claim 2) and Section 4
Proposition 3 randomized `(t + 1, t)`-block matrix bounds and existence from Pavel Pudlák,
*"On matrices potentially useful for tree codes"* (`arXiv:2012.03013v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2012_03013.pascalBlockMatrix`,
  `Papers.arxiv_2012_03013.isBlockConsistentWith_pascalBlockMatrix`,
  `Papers.arxiv_2012_03013.det_rowSelect_pascalBlockMatrix_ne_zero`,
  `Papers.arxiv_2012_03013.isBlockTriangularTotallyFullRank_pascalBlockMatrix`: characteristic-0
  `(2, 1)`-block Pascal construction (`matrices.tex:156`).
* `Papers.arxiv_2012_03013.consistentBlockMatrices`,
  `Papers.arxiv_2012_03013.uniformConsistentBlockPMF`,
  `Papers.arxiv_2012_03013.blockProb`, `Papers.arxiv_2012_03013.blockCondProb`,
  `Papers.arxiv_2012_03013.blockProb_submatrix_preimage`,
  `Papers.arxiv_2012_03013.card_filter_mem_submodule_le`,
  `Papers.arxiv_2012_03013.card_filter_mem_submodule_univ_eq`: uniform consistent block
  matrix probability space, submatrix marginal invariance, and subspace counting.
* `Papers.arxiv_2012_03013.blockProb_elementary_not_fullRank`,
  `Papers.arxiv_2012_03013.claim_one_condProb_not_fullRank`,
  `Papers.arxiv_2012_03013.claim_two_union_bound`,
  `Papers.arxiv_2012_03013.exists_isBlockTriangularTotallyFullRank_two_one`,
  `Papers.arxiv_2012_03013.prob_isBlockTriangularTotallyFullRank_two_one_tendsto_one`,
  `Papers.arxiv_2012_03013.blockProb_succ_elementary_not_fullRank_lt`,
  `Papers.arxiv_2012_03013.blockCondProb_succ_not_fullRank_lt`,
  `Papers.arxiv_2012_03013.prob_isBlockTriangularTotallyFullRank_succ_pos`,
  `Papers.arxiv_2012_03013.exists_isBlockTriangularTotallyFullRank_succ`: Proposition 2 and
  Proposition 3 (`matrices.tex:151-198, 221-232`).

## Formalization Notes

`blockProb_succ_elementary_not_fullRank_lt` and `blockCondProb_succ_not_fullRank_lt` state upper
bounds on the failure-to-have-full-rank event (`¬ Function.Injective ...`), correcting the event
polarity written in `matrices.tex` (`L225-L231`); see `Papers/arxiv_2012_03013/Errata.lean`.
-/

public section

namespace Papers.arxiv_2012_03013

open PaperLib
open scoped Matrix ENNReal

/-! ### 1. Characteristic-zero Pascal `(2, 1)`-block matrix -/

/-- The `n × n` `(2, 1)`-block matrix obtained from the `(2 * n) × (2 * n)` lower-triangular
Pascal matrix by retaining even-indexed 0-based columns `2 * j` (odd 1-based columns
`1, 3, ..., 2n - 1`). -/
def pascalBlockMatrix (n : ℕ) (F : Type*) [Semiring F] : BlockMatrix n n 2 1 F :=
  Matrix.of fun i j ↦ Matrix.of fun r _ ↦ ((2 * i.1 + r.1).choose (2 * j.1) : F)

/-- Definitional formula for `pascalBlockMatrix`. -/
theorem pascalBlockMatrix_def (n : ℕ) (F : Type*) [Semiring F] : pascalBlockMatrix n F =
    Matrix.of fun i j ↦ Matrix.of fun r _ ↦ ((2 * i.1 + r.1).choose (2 * j.1) : F) := by rfl

/-- Entrywise evaluation of `pascalBlockMatrix`. -/
@[simp]
theorem pascalBlockMatrix_apply (n : ℕ) (F : Type*) [Semiring F]
    (i j : Fin n) (r : Fin 2) (c : Fin 1) :
    pascalBlockMatrix n F i j r c = ((2 * i.1 + r.1).choose (2 * j.1) : F) := by rfl

/-- `pascalBlockMatrix n F` is consistent with `triangularPattern n`. -/
theorem isBlockConsistentWith_pascalBlockMatrix (n : ℕ) {F : Type*} [Semiring F] :
    IsBlockConsistentWith (pascalBlockMatrix n F) (triangularPattern n) := by
  rw [isBlockConsistentWith_def]; intro i j hij; ext r c
  have hijLt : i.1 < j.1 := by simpa using hij
  exact (pascalBlockMatrix_apply n F i j r c).trans (by
    simp [Nat.choose_eq_zero_of_lt (by have := r.2; omega : 2 * i.1 + r.1 < 2 * j.1)])

/-- Selecting one row `sel s` from each row block of an admissible `k × k` submatrix of
`pascalBlockMatrix n F` gives a `k × k` submatrix of the `(2 * n) × (2 * n)` lower-triangular
Pascal matrix with nonzero determinant in characteristic zero. -/
theorem det_rowSelect_pascalBlockMatrix_ne_zero {n k : ℕ} {F : Type*} [CommRing F] [CharZero F]
    {r c : Fin k → Fin n} (hr : StrictMono r) (hc : StrictMono c)
    (hAdm : IsAdmissible ((triangularPattern n).submatrix r c)) (sel : Fin k → Fin 2) :
    ((flattenBlockMatrix ((pascalBlockMatrix n F).submatrix r c)).submatrix
      (fun s ↦ (s, sel s)) (fun s ↦ (s, 0))).det ≠ 0 := by
  have hLe := (isAdmissible_submatrix_triangularPattern_iff hr hc).mp hAdm
  let rows' : Fin k → Fin (2 * n) :=
    fun s ↦ ⟨2 * (r s).1 + (sel s).1, by have := (r s).2; have := (sel s).2; omega⟩
  let cols' : Fin k → Fin (2 * n) := fun s ↦ ⟨2 * (c s).1, by have := (c s).2; omega⟩
  rw [show (flattenBlockMatrix ((pascalBlockMatrix n F).submatrix r c)).submatrix
      (fun s ↦ (s, sel s)) (fun s ↦ (s, 0)) =
      (Matrix.of fun (i j : Fin (2 * n)) ↦ (i.1.choose j.1 : F)).submatrix rows' cols' from by
    ext s t; simp [rows', cols']]
  exact Matrix.det_submatrix_lowerPascal_ne_zero
    (fun s₁ s₂ hs ↦ by have := hr hs; have := (sel s₁).2; simp [rows']; omega)
    (fun s₁ s₂ hs ↦ by have := hc hs; simp [cols']; omega)
    fun s ↦ by have := hLe s; simp [rows', cols']; omega

/-- Over any field of characteristic zero, `pascalBlockMatrix n F` is `(2, 1)`-block triangular
totally full rank (`matrices.tex:156`). -/
theorem isBlockTriangularTotallyFullRank_pascalBlockMatrix (n : ℕ) {F : Type*}
    [Field F] [CharZero F] : IsBlockTriangularTotallyFullRank (pascalBlockMatrix n F) := by
  rw [isBlockTriangularTotallyFullRank_def]
  refine ⟨isBlockConsistentWith_pascalBlockMatrix n, fun {k} {r c} hr hc hAdm x y hxy ↦ ?_⟩
  let B := (flattenBlockMatrix ((pascalBlockMatrix n F).submatrix r c)).submatrix
    (fun s : Fin k ↦ (s, (0 : Fin 2))) (fun s : Fin k ↦ (s, (0 : Fin 1)))
  have hInjB := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det B).mpr
    (isUnit_iff_ne_zero.mpr (det_rowSelect_pascalBlockMatrix_ne_zero hr hc hAdm (fun _ ↦ 0))))
  ext ⟨t, c₀⟩; fin_cases c₀; exact congrFun (hInjB (by
    ext s; simpa [B, Matrix.mulVec, dotProduct, Fintype.sum_prod_type] using
      congrFun hxy (s, (0 : Fin 2)))) t

/-! ### 2. Uniform consistent block matrix PMF and probability API -/

/-- The finite set of `(a, b)`-block matrices of block dimensions `m × n` with entries in `S`
consistent with `P`, built via `blockConsistentFinsetEquiv` when `0 ∈ S` (and `∅` otherwise). -/
def consistentBlockMatrices {m n a b : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (P : Pattern m n) (S : Finset R) : Finset (BlockMatrix m n a b R) :=
  if h0 : (0 : R) ∈ S then Finset.univ.map
    ⟨fun f : starPositions P × Fin a × Fin b → S ↦
        ((blockConsistentFinsetEquiv (a := a) (b := b) P S h0).symm f).1,
      fun _ _ hEq ↦ (blockConsistentFinsetEquiv (a := a) (b := b) P S h0).symm.injective
        (Subtype.ext hEq)⟩ else ∅

/-- Definitional formula for `consistentBlockMatrices`. -/
theorem consistentBlockMatrices_def {m n a b : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (P : Pattern m n) (S : Finset R) : consistentBlockMatrices (a := a) (b := b) P S =
      if h0 : (0 : R) ∈ S then Finset.univ.map
        ⟨fun f : starPositions P × Fin a × Fin b → S ↦
            ((blockConsistentFinsetEquiv (a := a) (b := b) P S h0).symm f).1,
          fun _ _ hEq ↦ (blockConsistentFinsetEquiv (a := a) (b := b) P S h0).symm.injective
            (Subtype.ext hEq)⟩ else ∅ := by by_cases h : (0 : R) ∈ S <;> rfl

/-- Membership criterion for `consistentBlockMatrices P S` when `0 ∈ S`. -/
@[simp]
theorem mem_consistentBlockMatrices_iff {m n a b : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    {P : Pattern m n} {S : Finset R} (h0 : (0 : R) ∈ S) {M : BlockMatrix m n a b R} :
    M ∈ consistentBlockMatrices P S ↔
      (∀ i j r c, M i j r c ∈ S) ∧ IsBlockConsistentWith M P := by
  rw [consistentBlockMatrices_def]; split_ifs; simp only [Finset.mem_map, Finset.mem_univ,
    true_and]
  exact ⟨fun ⟨f, hf⟩ ↦ hf ▸ ((blockConsistentFinsetEquiv (a := a) (b := b) P S h0).symm f).2,
    fun hM ↦ ⟨blockConsistentFinsetEquiv P S h0 ⟨M, hM⟩,
      congrArg Subtype.val ((blockConsistentFinsetEquiv P S h0).symm_apply_apply ⟨M, hM⟩)⟩⟩

/-- The zero block matrix belongs to `consistentBlockMatrices P S` whenever `0 ∈ S`. -/
theorem zero_mem_consistentBlockMatrices {m n a b : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (P : Pattern m n) {S : Finset R} (h0 : (0 : R) ∈ S) :
    (0 : BlockMatrix m n a b R) ∈ consistentBlockMatrices P S :=
  (mem_consistentBlockMatrices_iff h0).mpr ⟨fun _ _ _ _ ↦ h0,
    (isBlockConsistentWith_def _ _).mpr fun _ _ _ ↦ rfl⟩

/-- `consistentBlockMatrices P S` is nonempty whenever `0 ∈ S`. -/
theorem consistentBlockMatrices_nonempty {m n a b : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (P : Pattern m n) {S : Finset R} (h0 : (0 : R) ∈ S) :
    (consistentBlockMatrices (a := a) (b := b) P S).Nonempty :=
  ⟨0, zero_mem_consistentBlockMatrices P h0⟩

/-- Cardinality of `consistentBlockMatrices P S` when `0 ∈ S`. -/
theorem card_consistentBlockMatrices {m n a b : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (P : Pattern m n) {S : Finset R} (h0 : (0 : R) ∈ S) :
    (consistentBlockMatrices (a := a) (b := b) P S).card =
      S.card ^ ((starPositions P).card * a * b) := by
  rw [consistentBlockMatrices_def]; split_ifs
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin, Nat.mul_assoc]

/-- Uniform probability mass function over `consistentBlockMatrices P S` when `0 ∈ S`. -/
noncomputable def uniformConsistentBlockPMF {m n a b : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (P : Pattern m n) {S : Finset R} (h0 : (0 : R) ∈ S) : PMF (BlockMatrix m n a b R) :=
  PMF.uniformOfFinset (consistentBlockMatrices P S) (consistentBlockMatrices_nonempty P h0)

/-- Definitional formula for `uniformConsistentBlockPMF`. -/
theorem uniformConsistentBlockPMF_def {m n a b : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (P : Pattern m n) {S : Finset R} (h0 : (0 : R) ∈ S) :
    uniformConsistentBlockPMF (a := a) (b := b) P h0 =
      PMF.uniformOfFinset (consistentBlockMatrices P S)
        (consistentBlockMatrices_nonempty P h0) := by rfl

/-- Real-valued probability of an event `E` under `uniformConsistentBlockPMF P h0`. -/
noncomputable def blockProb {m n a b : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (P : Pattern m n) {S : Finset R} (h0 : (0 : R) ∈ S) (E : Set (BlockMatrix m n a b R)) : ℝ :=
  ((uniformConsistentBlockPMF P h0).toOuterMeasure E).toReal

/-- Definitional formula for `blockProb`. -/
theorem blockProb_def {m n a b : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (P : Pattern m n) {S : Finset R} (h0 : (0 : R) ∈ S) (E : Set (BlockMatrix m n a b R)) :
    blockProb P h0 E = ((uniformConsistentBlockPMF P h0).toOuterMeasure E).toReal := by rfl

/-- Conditional probability `Pr[A | B] = Pr[A ∩ B] / Pr[B]` under `uniformConsistentBlockPMF`. -/
noncomputable def blockCondProb {m n a b : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (P : Pattern m n) {S : Finset R} (h0 : (0 : R) ∈ S)
    (A B : Set (BlockMatrix m n a b R)) : ℝ := blockProb P h0 (A ∩ B) / blockProb P h0 B

/-- Definitional formula for `blockCondProb`. -/
theorem blockCondProb_def {m n a b : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (P : Pattern m n) {S : Finset R} (h0 : (0 : R) ∈ S) (A B : Set (BlockMatrix m n a b R)) :
    blockCondProb P h0 A B = blockProb P h0 (A ∩ B) / blockProb P h0 B := by rfl

/-- Finite-counting formula for `blockProb P h0 E`. -/
theorem blockProb_eq_card_filter_div {m n a b : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (P : Pattern m n) {S : Finset R} (h0 : (0 : R) ∈ S)
    (E : Set (BlockMatrix m n a b R)) [DecidablePred (· ∈ E)] :
    blockProb P h0 E = (((consistentBlockMatrices P S).filter (· ∈ E)).card : ℝ) /
      ((consistentBlockMatrices (a := a) (b := b) P S).card : ℝ) := by
  let Ω := consistentBlockMatrices (a := a) (b := b) P S
  let p := PMF.uniformOfFinset Ω (consistentBlockMatrices_nonempty P h0)
  have hp : ∀ M, p M = (Ω : Set (BlockMatrix m n a b R)).indicator
      (fun _ ↦ (Ω.card : ℝ≥0∞)⁻¹) M := fun M ↦ by
    simp [p, PaperLib.PMF.uniformOfFinset_def, PMF.ofFinset_apply]
  have hOuter : p.toOuterMeasure E = ((Ω.filter (· ∈ E)).card : ℝ≥0∞) * (Ω.card : ℝ≥0∞)⁻¹ := by
    rw [PMF.toOuterMeasure_apply, show E.indicator p = (↑(Ω.filter (· ∈ E)) : Set _).indicator p
        from by ext M; by_cases hMΩ : M ∈ Ω <;> by_cases hME : M ∈ E <;>
          simp [hp, hMΩ, hME],
      ← PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply_finset,
      Finset.sum_congr rfl (g := fun _ ↦ (Ω.card : ℝ≥0∞)⁻¹)
        fun x hx ↦ by simp [hp, (Finset.mem_filter.mp hx).1],
      Finset.sum_const, nsmul_eq_mul]
  rw [blockProb_def, uniformConsistentBlockPMF_def]; change (p.toOuterMeasure E).toReal = _
  rw [hOuter, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Finite-counting formula for conditional probability `blockCondProb P h0 A B`. -/
theorem blockCondProb_eq_card_filter_div {m n a b : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (P : Pattern m n) {S : Finset R} (h0 : (0 : R) ∈ S)
    (A B : Set (BlockMatrix m n a b R)) [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    blockCondProb P h0 A B =
      (((consistentBlockMatrices P S).filter (fun M ↦ M ∈ A ∧ M ∈ B)).card : ℝ) /
        (((consistentBlockMatrices P S).filter (· ∈ B)).card : ℝ) := by
  classical
  rw [blockCondProb_def, blockProb_eq_card_filter_div P h0 (A ∩ B),
    blockProb_eq_card_filter_div P h0 B, show (consistentBlockMatrices P S).filter (· ∈ A ∩ B) =
      (consistentBlockMatrices P S).filter (fun M ↦ M ∈ A ∧ M ∈ B) from by ext M; simp,
    div_div_div_cancel_right₀
      (Nat.cast_ne_zero.mpr (consistentBlockMatrices_nonempty P h0).card_ne_zero)]

/-- Nonnegativity of `blockProb`. -/
theorem blockProb_nonneg {m n a b : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (P : Pattern m n) {S : Finset R} (h0 : (0 : R) ∈ S)
    (E : Set (BlockMatrix m n a b R)) : 0 ≤ blockProb P h0 E := ENNReal.toReal_nonneg

/-- Upper bound `blockProb P h0 E ≤ 1`. -/
theorem blockProb_le_one {m n a b : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (P : Pattern m n) {S : Finset R} (h0 : (0 : R) ∈ S)
    (E : Set (BlockMatrix m n a b R)) : blockProb P h0 E ≤ 1 := by
  classical
  rw [blockProb_eq_card_filter_div P h0 E,
    div_le_one (Nat.cast_pos.mpr (consistentBlockMatrices_nonempty P h0).card_pos)]
  exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

/-- Complement rule `blockProb P h0 Eᶜ = 1 - blockProb P h0 E`. -/
theorem blockProb_compl {m n a b : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (P : Pattern m n) {S : Finset R} (h0 : (0 : R) ∈ S)
    (E : Set (BlockMatrix m n a b R)) : blockProb P h0 Eᶜ = 1 - blockProb P h0 E := by
  classical
  let Ω := consistentBlockMatrices (a := a) (b := b) P S
  rw [blockProb_eq_card_filter_div P h0 Eᶜ, blockProb_eq_card_filter_div P h0 E,
    show Ω.filter (· ∈ Eᶜ) = Ω.filter (fun M ↦ ¬ M ∈ E) from by ext M; simp, eq_sub_iff_add_eq,
    ← add_div, ← Nat.cast_add, add_comm, Finset.card_filter_add_card_filter_not (s := Ω),
    div_self (Nat.cast_ne_zero.mpr (consistentBlockMatrices_nonempty P h0).card_ne_zero)]

/-- Monotonicity of `blockProb`. -/
theorem blockProb_mono {m n a b : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (P : Pattern m n) {S : Finset R} (h0 : (0 : R) ∈ S)
    {E₁ E₂ : Set (BlockMatrix m n a b R)} (hSub : E₁ ⊆ E₂) :
    blockProb P h0 E₁ ≤ blockProb P h0 E₂ := by
  classical
  rw [blockProb_eq_card_filter_div P h0 E₁, blockProb_eq_card_filter_div P h0 E₂]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun M hM ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hM).1, hSub (Finset.mem_filter.mp hM).2⟩))
    (Nat.cast_nonneg _)

/-- Binary union bound for `blockProb`. -/
theorem blockProb_union_le {m n a b : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (P : Pattern m n) {S : Finset R} (h0 : (0 : R) ∈ S) (E₁ E₂ : Set (BlockMatrix m n a b R)) :
    blockProb P h0 (E₁ ∪ E₂) ≤ blockProb P h0 E₁ + blockProb P h0 E₂ := by
  classical
  rw [blockProb_eq_card_filter_div P h0 (E₁ ∪ E₂), blockProb_eq_card_filter_div P h0 E₁,
    blockProb_eq_card_filter_div P h0 E₂, ← add_div, ← Nat.cast_add,
    show (consistentBlockMatrices P S).filter (· ∈ E₁ ∪ E₂) = (consistentBlockMatrices P S).filter
      (· ∈ E₁) ∪ (consistentBlockMatrices P S).filter (· ∈ E₂) from by ext M; simp [and_or_left]]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_union_le _ _)) (by positivity)

/-- Finite indexed union bound for `blockProb`. -/
theorem blockProb_biUnion_le {m n a b : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    {ι : Type*} (P : Pattern m n) {S : Finset R} (h0 : (0 : R) ∈ S)
    (s : Finset ι) (E : ι → Set (BlockMatrix m n a b R)) :
    blockProb P h0 (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, blockProb P h0 (E i) := by
  classical
  rw [blockProb_eq_card_filter_div P h0 (⋃ i ∈ s, E i), show ∑ i ∈ s, blockProb P h0 (E i) =
      (∑ i ∈ s, (((consistentBlockMatrices P S).filter (· ∈ E i)).card : ℝ)) /
        ((consistentBlockMatrices (a := a) (b := b) P S).card : ℝ) from by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ blockProb_eq_card_filter_div _ _ _,
    show (consistentBlockMatrices P S).filter (· ∈ ⋃ i ∈ s, E i) =
      s.biUnion (fun i ↦ (consistentBlockMatrices P S).filter (· ∈ E i)) from by
      ext M; simp only [Finset.mem_filter, Finset.mem_biUnion, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨h1, i, hi, h2⟩ ↦ ⟨i, hi, h1, h2⟩, fun ⟨i, hi, h1, h2⟩ ↦ ⟨h1, i, hi, h2⟩⟩]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Nat.cast_sum]; exact Nat.cast_le.mpr Finset.card_biUnion_le

/-- Bound `Pr[A ∩ B] ≤ Pr[A | B]` (holding even when `Pr[B] = 0`). -/
theorem blockProb_inter_le_blockCondProb {m n a b : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (P : Pattern m n) {S : Finset R} (h0 : (0 : R) ∈ S) (A B : Set (BlockMatrix m n a b R)) :
    blockProb P h0 (A ∩ B) ≤ blockCondProb P h0 A B := by
  rw [blockCondProb_def]
  rcases eq_or_lt_of_le (blockProb_nonneg P h0 B) with hZero | hPos
  · simp [le_antisymm ((blockProb_mono P h0 Set.inter_subset_right).trans hZero.symm.le)
      (blockProb_nonneg P h0 (A ∩ B)), ← hZero]
  · exact (le_div_iff₀ hPos).mpr
      (mul_le_of_le_one_right (blockProb_nonneg P h0 (A ∩ B)) (blockProb_le_one P h0 B))

private lemma card_filter_precomp_embedding {α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] (emb : α ↪ β) (Q : (α → γ) → Prop)
    [DecidablePred Q] : (Finset.univ.filter (fun f : β → γ ↦ Q (f ∘ emb))).card =
      (Finset.univ.filter Q).card *
        (Fintype.card γ) ^ (Fintype.card {b : β // b ∉ Finset.univ.map emb}) := by
  let sImg := Finset.univ.map emb
  let eImg : α ≃ {b : β // b ∈ sImg} :=
    (Equiv.ofInjective emb emb.injective).trans (Equiv.subtypeEquivRight fun b ↦ by simp [sImg])
  let eDom := (Equiv.sumCongr eImg (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ sImg))
  let eFun :=
    (Equiv.arrowCongr eDom.symm (Equiv.refl γ)).trans (Equiv.sumArrowEquivProdArrow _ _ γ)
  have heFst : ∀ f : β → γ, (eFun f).1 = f ∘ emb := fun _ ↦ rfl
  rw [Finset.card_bij (t := Finset.univ.filter Q ×ˢ (Finset.univ : Finset (_ → γ)))
      (fun f _ ↦ eFun f) (fun f hf ↦ Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (heFst f).symm ▸ (Finset.mem_filter.mp hf).2⟩, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ eFun.injective h) (fun p hp ↦ ⟨eFun.symm p, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (congrArg Prod.fst (eFun.apply_symm_apply p) ▸
          heFst (eFun.symm p)) ▸ (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2⟩,
        eFun.apply_symm_apply p⟩), Finset.card_product, Finset.card_univ, Fintype.card_fun]

/-- Marginal preservation: the law of `M.submatrix rows cols` for `M ~ uniformConsistentBlockPMF
P h0` with strictly increasing `rows`, `cols` equals `uniformConsistentBlockPMF (P.submatrix rows
cols) h0`. -/
theorem blockProb_submatrix_preimage {m n k l a b : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (P : Pattern m n) {S : Finset R} (h0 : (0 : R) ∈ S)
    {rows : Fin k → Fin m} {cols : Fin l → Fin n} (hrows : StrictMono rows)
    (hcols : StrictMono cols) (E : Set (BlockMatrix k l a b R)) :
    blockProb P h0 {M | M.submatrix rows cols ∈ E} = blockProb (P.submatrix rows cols) h0 E := by
  classical
  let P' := P.submatrix rows cols
  let toMat {m₀ n₀ : ℕ} (Q : Pattern m₀ n₀) :
      (starPositions Q × Fin a × Fin b → S) ↪ BlockMatrix m₀ n₀ a b R :=
    { toFun := fun f ↦ Matrix.of fun i j ↦ if h : Q i j = true then
        Matrix.of fun r c ↦ (f (⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩, r, c)).1
      else 0
      inj' := fun _ _ hEq ↦ funext fun ⟨⟨⟨i, j⟩, hij⟩, r, c⟩ ↦ Subtype.ext <| by
        simpa [(Finset.mem_filter.mp hij).2]
          using congrFun (congrFun (congrFun (congrFun hEq i) j) r) c }
  have hMap : ∀ {m₀ n₀ : ℕ} (Q : Pattern m₀ n₀),
      consistentBlockMatrices (a := a) (b := b) Q S = Finset.univ.map (toMat Q) := fun Q ↦ by
    ext M; simp only [mem_consistentBlockMatrices_iff h0, Finset.mem_map, Finset.mem_univ,
      true_and, isBlockConsistentWith_def]
    refine ⟨fun ⟨hMem, hCons⟩ ↦ ⟨fun x ↦ ⟨M x.1.1.1 x.1.1.2 x.2.1 x.2.2, hMem _ _ _ _⟩, ?_⟩,
      fun ⟨f, hf⟩ ↦ hf ▸ ⟨fun i j r c ↦ ?_, fun i j hij ↦ ?_⟩⟩
    · ext i j r c; change (if h : Q i j = true then _ else (0 : Matrix _ _ R)) r c = M i j r c
      split_ifs with hp <;> [rfl; simp [hCons i j (Bool.eq_false_iff.mpr hp)]]
    · change (if h : Q i j = true then _ else (0 : Matrix _ _ R)) r c ∈ S
      split_ifs with hp <;> [exact (f _).2; simpa using h0]
    · change (if h : Q i j = true then _ else (0 : Matrix _ _ R)) = 0
      split_ifs with hp <;> [exact absurd (hij.symm.trans hp) Bool.false_ne_true; rfl]
  let emb : (starPositions P' × Fin a × Fin b) ↪ (starPositions P × Fin a × Fin b) :=
    ⟨fun x ↦ (⟨(rows x.1.1.1, cols x.1.1.2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.1.2).2⟩⟩, x.2.1, x.2.2),
     fun ⟨⟨⟨_, _⟩, _⟩, _, _⟩ ⟨⟨⟨_, _⟩, _⟩, _, _⟩ hEq ↦ by
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at hEq; rcases hEq with ⟨⟨h1, h2⟩, rfl, rfl⟩
      cases hrows.injective h1; cases hcols.injective h2; rfl⟩
  have hSubComm : ∀ f, (toMat P f).submatrix rows cols = toMat P' (f ∘ emb) := fun f ↦ by
    ext i' j' r c; change (if h : P (rows i') (cols j') = true then _ else (0 : Matrix _ _ R)) r c
      = (if h : P' i' j' = true then _ else (0 : Matrix _ _ R)) r c
    by_cases hP' : P' i' j' = true <;> [have hP : P (rows i') (cols j') = true := hP';
      have hP : ¬ P (rows i') (cols j') = true := hP'] <;> split_ifs <;> rfl
  let Q : (starPositions P' × Fin a × Fin b → S) → Prop := fun g ↦ toMat P' g ∈ E
  rw [blockProb_eq_card_filter_div P h0 _, blockProb_eq_card_filter_div P' h0 E, hMap P, hMap P',
    Finset.filter_map, Finset.filter_map, Finset.card_map, Finset.card_map, Finset.card_map,
    Finset.card_map]; simp only [Function.comp_def, Set.mem_ofPred_eq, hSubComm]
  change ((Finset.univ.filter (fun f ↦ Q (f ∘ emb))).card : ℝ) / ((Finset.univ : Finset _).card :
    ℝ) = ((Finset.univ.filter Q).card : ℝ) / ((Finset.univ : Finset _).card : ℝ)
  have hTot :=
    card_filter_precomp_embedding emb (fun _ : starPositions P' × Fin a × Fin b → S ↦ True)
  simp only [Finset.filter_true] at hTot
  rw [card_filter_precomp_embedding emb Q, hTot, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ (by
    rw [Fintype.card_coe]
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Finset.Nonempty.card_ne_zero ⟨0, h0⟩)))

/-! ### 3. Subspace-counting bound over finite subsets and finite fields -/

private lemma exists_coord_projection_bijective {F : Type*} [Field F] {ι : Type*} [Finite ι]
    (W : Submodule F (ι → F)) : ∃ emb : Fin (Module.finrank F W) ↪ ι,
      Function.Bijective (fun w : W ↦ fun k ↦ w.1 (emb k)) := by
  classical
  cases nonempty_fintype ι; let d := Module.finrank F W; let b := Module.finBasis F W
  let B : Matrix ι (Fin d) F := Matrix.of fun i k ↦ (b k).1 i
  have hRankB : d ≤ B.rank := by
    simpa [Fintype.card_fin] using ((Matrix.rank_eq_card_iff_mulVec_injective B).mpr
      fun c₁ c₂ hc ↦ funext fun k ↦ sub_eq_zero.mp (Fintype.linearIndependent_iff.mp
        b.linearIndependent (c₁ - c₂) (Subtype.ext (funext fun i ↦ by
          simpa [B, Matrix.mulVec, dotProduct, mul_comm] using
            congrFun (by simp [Matrix.mulVec_sub, hc] : B *ᵥ (c₁ - c₂) = 0) i)) k)).symm.le
  obtain ⟨emb, cEmb, hDet⟩ := (Matrix.le_rank_iff_exists_det_submatrix_ne_zero).mp hRankB
  have hInjSub : Function.Injective (B.submatrix emb id).mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective _).mp <| by
      rw [← Matrix.rank_submatrix (B.submatrix emb id) (Equiv.refl _)
        (Equiv.ofBijective cEmb (Finite.injective_iff_bijective.mp cEmb.injective))]
      exact Matrix.rank_of_det_ne_zero hDet
  obtain ⟨u, hu⟩ := Matrix.mulVec_injective_iff_isUnit.mp hInjSub
  have hBijSub : Function.Bijective (B.submatrix emb id).mulVec :=
    ⟨hInjSub, fun y ↦ ⟨((u⁻¹ : (Matrix (Fin d) (Fin d) F)ˣ) : Matrix _ _ _) *ᵥ y, by
      rw [← hu, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]⟩⟩
  refine ⟨emb, (show (fun w : W ↦ fun k ↦ w.1 (emb k)) =
      (B.submatrix emb id).mulVec ∘ b.equivFun from by
    ext w k; rw [← congrArg (fun u : W ↦ u.1 (emb k)) (b.sum_equivFun w)]
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, B,
      Matrix.of_apply, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) ▸
    hBijSub.comp b.equivFun.bijective⟩

/-- Upper bound on points in a finite product box `ι → S` lying in a subspace `W`. -/
theorem card_filter_mem_submodule_pi_le {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (S : Finset F) (W : Submodule F (ι → F)) [DecidablePred (· ∈ W)] :
    (Finset.univ.filter fun v : ι → S ↦ (fun i ↦ (v i : F)) ∈ W).card ≤
      S.card ^ Module.finrank F W := by
  obtain ⟨emb, hBij⟩ := exists_coord_projection_bijective W
  have hInj : Function.Injective (fun (v : {v : ι → S // (fun i ↦ (v i : F)) ∈ W}) k ↦
      v.1 (emb k)) := fun v₁ v₂ hEq ↦ Subtype.ext (funext fun i ↦ Subtype.ext
    (congrFun (congrArg Subtype.val (hBij.injective (a₁ := ⟨_, v₁.2⟩) (a₂ := ⟨_, v₂.2⟩)
      (funext fun k ↦ congrArg Subtype.val (congrFun hEq k)))) i))
  simpa [Fintype.card_subtype, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] using
    Fintype.card_le_of_injective _ hInj

/-- Specialization of `card_filter_mem_submodule_pi_le` to `Fin m → F`. -/
theorem card_filter_mem_submodule_le {m : ℕ} {F : Type*} [Field F] (S : Finset F)
    (W : Submodule F (Fin m → F)) [DecidablePred (· ∈ W)] :
    (Finset.univ.filter fun v : Fin m → S ↦ (fun i ↦ (v i : F)) ∈ W).card ≤
      S.card ^ Module.finrank F W := card_filter_mem_submodule_pi_le S W

/-- Exact cardinality of a subspace `W ≤ (ι → F)` over a finite field `F`. -/
theorem card_filter_mem_submodule_pi_univ_eq {F : Type*} [Field F] [Fintype F]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Submodule F (ι → F)) [DecidablePred (· ∈ W)] :
    (Finset.univ.filter fun v : ι → (Finset.univ : Finset F) ↦ (fun i ↦ (v i : F)) ∈ W).card =
      (Fintype.card F) ^ Module.finrank F W := by
  obtain ⟨emb, hBij⟩ := exists_coord_projection_bijective W
  let eUniv : {v : ι → (Finset.univ : Finset F) // (fun i ↦ (v i : F)) ∈ W} ≃ W :=
    ⟨fun v ↦ ⟨fun i ↦ (v.1 i : F), v.2⟩, fun w ↦ ⟨fun i ↦ ⟨w.1 i, Finset.mem_univ _⟩, w.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  simpa [Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_congr (eUniv.trans (Equiv.ofBijective (fun w k ↦ w.1 (emb k)) hBij))

/-- Specialization of `card_filter_mem_submodule_pi_univ_eq` to `Fin m → F`. -/
theorem card_filter_mem_submodule_univ_eq {m : ℕ} {F : Type*} [Field F] [Fintype F]
    (W : Submodule F (Fin m → F)) [DecidablePred (· ∈ W)] :
    (Finset.univ.filter fun v : Fin m → (Finset.univ : Finset F) ↦ (fun i ↦ (v i : F)) ∈ W).card =
      (Fintype.card F) ^ Module.finrank F W := card_filter_mem_submodule_pi_univ_eq W

/-! ### 4. Column-block decomposition, Claim 1, and `(t + 1, t)` conditional bounds -/

private lemma isAdmissible_first_col_true {m : ℕ} {P : Pattern (m + 1) (m + 1)}
    (hP : IsAdmissible P) (i : Fin (m + 1)) : P i 0 = true :=
  ((isLBPattern_def P).mp hP.isLBPattern) (Nat.zero_le i.1) le_rfl (hP.diag 0)

private lemma exists_fullRank_mem_consistentBlockMatrices {k a b : ℕ} {F : Type*}
    [Field F] [DecidableEq F] (hba : b ≤ a) {P : Pattern k k} (hP : IsAdmissible P)
    {S : Finset F} (h0 : (0 : F) ∈ S) (hS2 : 2 ≤ S.card) :
    ∃ M ∈ consistentBlockMatrices (a := a) (b := b) P S,
      Function.Injective (flattenBlockMatrix M).mulVec := by
  obtain ⟨u, huS, huNe⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) (0 : F)
  let M : BlockMatrix k k a b F := Matrix.of fun i j ↦
    if i = j then Matrix.of fun r c ↦ if r = Fin.castLE hba c then u else 0 else 0
  refine ⟨M, (mem_consistentBlockMatrices_iff h0).mpr ⟨fun i j r c ↦ ?_,
    (isBlockConsistentWith_def _ _).mpr fun i j hij ↦ ?_⟩, fun x y hxy ↦ ?_⟩
  · by_cases hij' : i = j
    · simp only [M, Matrix.of_apply, hij', ↓reduceIte]; split_ifs <;> assumption
    · simp [M, hij', h0]
  · change (if i = j then _ else (0 : Matrix (Fin a) (Fin b) F)) = 0
    split_ifs with heq <;> [subst heq; rfl]
    exact absurd (hij.symm.trans (hP.diag i)) Bool.false_ne_true
  · ext ⟨j, c⟩; have hEval : ∀ z : Fin k × Fin b → F,
        (flattenBlockMatrix M *ᵥ z) (j, Fin.castLE hba c) = u * z (j, c) := fun z ↦ by
      simp only [Matrix.mulVec, dotProduct, flattenBlockMatrix_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [M, hj'.symm]) (by simp),
        Finset.sum_eq_single c (fun c' _ hc' ↦ by
          simp [M, (Fin.castLE_injective hba).ne hc'.symm]) (by simp)]; simp [M]
    exact mul_left_cancel₀ huNe ((hEval x).symm.trans ((congrFun hxy _).trans (hEval y)))

private abbrev TopRowData {m a b : ℕ} {F : Type*} (P : Pattern (m + 1) (m + 1)) (S : Finset F) :=
  {j : Fin m // P 0 j.succ = true} × Fin a × Fin b → S

private abbrev ColTuple {m a b : ℕ} {F : Type*} (S : Finset F) :=
  Fin b → (Fin (m + 1) × Fin a → S)

private def assembleAdmissible {m a b : ℕ} {F : Type*} [Zero F] (P : Pattern (m + 1) (m + 1))
    (S : Finset F) (C₀ : ColTuple (m := m) (a := a) (b := b) S)
    (R₀ : TopRowData (m := m) (a := a) (b := b) P S) (M' : BlockMatrix m m a b F) :
    BlockMatrix (m + 1) (m + 1) a b F :=
  Matrix.of fun i j ↦ Fin.cases (Matrix.of fun r c ↦ (C₀ c (i, r)).1) (fun j' ↦ Fin.cases
    (if h : P 0 j'.succ = true then Matrix.of fun r c ↦ (R₀ (⟨j', h⟩, r, c)).1 else 0)
    (fun i' ↦ M' i' j') i) j

private abbrev SplitTailType {m a b : ℕ} {F : Type*} [Zero F] [DecidableEq F]
    (P : Pattern (m + 1) (m + 1)) (S : Finset F) :=
  TopRowData (m := m) (a := a) (b := b) P S ×
    {M' : BlockMatrix m m a b F // M' ∈ consistentBlockMatrices (P.submatrix Fin.succ Fin.succ) S}

private def admissibleSplitEquiv {m a b : ℕ} {F : Type*} [Zero F] [DecidableEq F]
    {P : Pattern (m + 1) (m + 1)} (hP : IsAdmissible P) {S : Finset F} (h0 : (0 : F) ∈ S) :
    {M : BlockMatrix (m + 1) (m + 1) a b F // M ∈ consistentBlockMatrices P S} ≃
      ColTuple (m := m) (a := a) (b := b) S × SplitTailType (a := a) (b := b) P S where
  toFun M :=
    have hM := (mem_consistentBlockMatrices_iff h0).mp M.2
    (fun c p ↦ ⟨M.1 p.1 0 p.2 c, hM.1 p.1 0 p.2 c⟩,
     (fun x ↦ ⟨M.1 0 x.1.1.succ x.2.1 x.2.2, hM.1 0 x.1.1.succ x.2.1 x.2.2⟩,
      ⟨M.1.submatrix Fin.succ Fin.succ, (mem_consistentBlockMatrices_iff h0).mpr
        ⟨fun i' j' r c ↦ hM.1 i'.succ j'.succ r c, hM.2.submatrix Fin.succ Fin.succ⟩⟩))
  invFun t := ⟨assembleAdmissible P S t.1 t.2.1 t.2.2.1, by
    have hM' := (mem_consistentBlockMatrices_iff h0).mp t.2.2.2
    rw [mem_consistentBlockMatrices_iff h0, isBlockConsistentWith_def]
    refine ⟨fun i j r c ↦ ?_, fun i j hij ↦ ?_⟩
    · refine Fin.cases (t.1 c (i, r)).2 (fun j' ↦ Fin.cases ?_ (fun i' ↦ hM'.1 i' j' r c) i) j
      change (if h : P 0 j'.succ = true then _ else (0 : Matrix (Fin a) (Fin b) F)) r c ∈ S
      split_ifs with hp <;> [exact (t.2.1 (⟨j', hp⟩, r, c)).2; simpa using h0]
    · revert hij; refine Fin.cases (fun hij ↦ absurd (hij.symm.trans
        (isAdmissible_first_col_true hP i)) Bool.false_ne_true) (fun j' ↦ Fin.cases ?_
          (fun i' hij ↦ ((isBlockConsistentWith_def _ _).mp hM'.2) i' j' hij) i) j
      intro hij; change (if h : P 0 j'.succ = true then _ else (0 : Matrix (Fin a) (Fin b) F)) = 0
      split_ifs with hp <;> [exact absurd (hij.symm.trans hp) Bool.false_ne_true; rfl]⟩
  left_inv M := by
    have hC := (isBlockConsistentWith_def _ _).mp ((mem_consistentBlockMatrices_iff h0).mp M.2).2
    apply Subtype.ext; ext i j r c; refine Fin.cases rfl (fun j' ↦ Fin.cases ?_ (fun _ ↦ rfl) i) j
    change (if h : P 0 j'.succ = true then Matrix.of fun r₀ c₀ ↦ M.1 0 j'.succ r₀ c₀ else 0) r c
      = M.1 0 j'.succ r c
    split_ifs with hp <;> [rfl; simp [hC 0 j'.succ (Bool.eq_false_iff.mpr hp)]]
  right_inv t := by
    rcases t with ⟨C₀, R₀, M', hM'⟩
    refine Prod.ext (by ext c ⟨i, r⟩; rfl) (Prod.ext ?_ (Subtype.ext (by ext i' j' r c; rfl)))
    ext ⟨⟨j', hp⟩, r, c⟩
    change (if h : P 0 j'.succ = true then Matrix.of fun r₀ c₀ ↦ (R₀ (⟨j', h⟩, r₀, c₀)).1 else 0)
      r c = (R₀ (⟨j', hp⟩, r, c)).1; simp only [hp, ↓reduceDIte, Matrix.of_apply]

private def tailColumnVec {m a b : ℕ} {F : Type*} [Zero F] (P : Pattern (m + 1) (m + 1))
    {S : Finset F} (R₀ : TopRowData (m := m) (a := a) (b := b) P S)
    (M' : BlockMatrix m m a b F) : Fin m × Fin b → (Fin (m + 1) × Fin a → F) := fun q p ↦
  Fin.cases (if h : P 0 q.1.succ = true then (R₀ (⟨q.1, h⟩, p.2, q.2)).1 else 0)
    (fun i' ↦ M' i' q.1 p.2 q.2) p.1

private lemma linearIndependent_tailColumnVec {m a b : ℕ} {F : Type*} [Field F]
    (P : Pattern (m + 1) (m + 1)) {S : Finset F}
    (R₀ : TopRowData (m := m) (a := a) (b := b) P S) {M' : BlockMatrix m m a b F}
    (hInj' : Function.Injective (flattenBlockMatrix M').mulVec) :
    LinearIndependent F (tailColumnVec P R₀ M') := by
  refine Fintype.linearIndependent_iff.mpr fun α hComb q ↦ ?_
  have hMul : flattenBlockMatrix M' *ᵥ α = 0 := by
    ext ⟨i', r⟩; simpa [tailColumnVec, Matrix.mulVec, dotProduct, mul_comm] using
      congrFun hComb (i'.succ, r)
  exact congrFun (hInj' (hMul.trans (Matrix.mulVec_zero _).symm)) q

private lemma not_injective_assembleAdmissible_iff {m a b : ℕ} {F : Type*} [Field F]
    (P : Pattern (m + 1) (m + 1)) {S : Finset F} (C₀ : ColTuple (m := m) (a := a) (b := b) S)
    (R₀ : TopRowData (m := m) (a := a) (b := b) P S) {M' : BlockMatrix m m a b F}
    (hInj' : Function.Injective (flattenBlockMatrix M').mulVec) :
    ¬ Function.Injective (flattenBlockMatrix (assembleAdmissible P S C₀ R₀ M')).mulVec ↔
      ∃ c : Fin b, (fun p ↦ (C₀ c p : F)) ∈
        Submodule.span F (Set.range (tailColumnVec P R₀ M')) ⊔ Submodule.span F
          (Set.range fun c' : {x : Fin b // x < c} ↦ fun p ↦ (C₀ c'.1 p : F)) := by
  classical
  let M := assembleAdmissible P S C₀ R₀ M'
  let v : Fin b → (Fin (m + 1) × Fin a → F) := fun c p ↦ (C₀ c p : F)
  let tCol := tailColumnVec P R₀ M'
  have hDecomp : ∀ x : Fin (m + 1) × Fin b → F, flattenBlockMatrix M *ᵥ x =
      (∑ c : Fin b, x (0, c) • v c) + ∑ q : Fin m × Fin b, x (q.1.succ, q.2) • tCol q := by
    intro x; ext ⟨i, r⟩; simp only [Matrix.mulVec, dotProduct, flattenBlockMatrix_apply,
      Fintype.sum_prod_type, Fin.sum_univ_succ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]; congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun d _ ↦ Fin.cases ?_
        (fun _ ↦ mul_comm _ _) i
      change (if h : P 0 j'.succ = true then Matrix.of fun r₀ c₀ ↦ (R₀ (⟨j', h⟩, r₀, c₀)).1
        else 0) r d * x (j'.succ, d) = x (j'.succ, d) *
          (if h : P 0 j'.succ = true then (R₀ (⟨j', h⟩, r, d)).1 else 0)
      split_ifs <;> exact mul_comm _ _
  have hSplitSum : ∀ (c : Fin b) (f : Fin b → F), (∀ d, c < d → f d = 0) →
      ∑ d : Fin b, f d • v d = f c • v c + ∑ c' : {d : Fin b // d < c}, f c'.1 • v c'.1 := by
    intro c f hGt; rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ c),
      Finset.sum_eq_zero (s := Finset.univ.filter (fun d ↦ ¬ d ≤ c)) (fun d hd ↦ by
        rw [hGt d (lt_of_not_ge (Finset.mem_filter.mp hd).2), zero_smul]), add_zero,
      show Finset.univ.filter (· ≤ c) = insert c (Finset.univ.filter (· < c)) from by
        ext d; simp [le_iff_eq_or_lt], Finset.sum_insert (by simp)]
    exact congrArg (f c • v c + ·)
      (Finset.sum_subtype (Finset.univ.filter (· < c)) (by simp) (fun d ↦ f d • v d))
  constructor
  · intro hNotInj
    obtain ⟨x, hxNz, hxMul⟩ : ∃ x, x ≠ 0 ∧ flattenBlockMatrix M *ᵥ x = 0 := by
      by_contra hAll; push Not at hAll; apply hNotInj; intro x₁ x₂ hEq; by_contra hNe
      exact hAll (x₁ - x₂) (sub_ne_zero.mpr hNe) (by rw [Matrix.mulVec_sub, hEq, sub_self])
    have hCol0Nz : ∃ c : Fin b, x (0, c) ≠ 0 := by
      by_contra hZero0; push Not at hZero0
      rw [hDecomp, Finset.sum_eq_zero (fun c _ ↦ by simp [hZero0 c]), zero_add] at hxMul
      have hTail0 := Fintype.linearIndependent_iff.mp (linearIndependent_tailColumnVec P R₀ hInj')
        (fun q ↦ x (q.1.succ, q.2)) hxMul
      exact hxNz (funext fun ⟨j, d⟩ ↦ Fin.cases (hZero0 d) (fun j' ↦ hTail0 (j', d)) j)
    let sNz := Finset.univ.filter fun c ↦ x (0, c) ≠ 0
    have hsNe : sNz.Nonempty := let ⟨c, hc⟩ := hCol0Nz; ⟨c, Finset.mem_filter.mpr ⟨by simp, hc⟩⟩
    let c := sNz.max' hsNe
    have hxc : x (0, c) ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem sNz hsNe)).2
    rw [hDecomp, hSplitSum c (fun d ↦ x (0, d)) fun d hd ↦ by_contra fun hxd ↦
      not_le_of_gt hd (Finset.le_max' sNz d (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxd⟩))]
      at hxMul
    have hVc := congrArg ((x (0, c))⁻¹ • ·) (show x (0, c) • v c =
        -((∑ q : Fin m × Fin b, x (q.1.succ, q.2) • tCol q) +
          ∑ c' : {d : Fin b // d < c}, x (0, c'.1) • v c'.1) from by
      rw [eq_neg_iff_add_eq_zero]; simpa [add_assoc, add_comm, add_left_comm] using hxMul)
    rw [smul_smul, inv_mul_cancel₀ hxc, one_smul, smul_neg, smul_add, neg_add, ← neg_smul,
      ← neg_smul] at hVc
    refine ⟨c, ?_⟩; change v c ∈ _; rw [hVc]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩))) (Submodule.smul_mem _ _
        (Submodule.sum_mem _ fun c' _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨c', rfl⟩)))
  · rintro ⟨c, hMem⟩; rw [Submodule.mem_sup] at hMem; obtain ⟨w₀, hw₀, w₁, hw₁, hwEq⟩ := hMem
    obtain ⟨α, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw₀
    obtain ⟨β, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw₁
    let x : Fin (m + 1) × Fin b → F := fun ⟨j, d⟩ ↦ Fin.cases
      (if hd : d < c then -β ⟨d, hd⟩ else if d = c then 1 else 0) (fun j' ↦ -α (j', d)) j
    intro hInj; have hMul0 : flattenBlockMatrix M *ᵥ x = flattenBlockMatrix M *ᵥ 0 := by
      have hwEq' : (α.sum fun q a ↦ a • tCol q) + (β.sum fun c' a ↦ a • v c'.1) = v c := hwEq
      rw [Matrix.mulVec_zero, hDecomp,
        show (∑ d : Fin b, x (0, d) • v d) = v c - (β.sum fun c' a ↦ a • v c'.1) from by
          rw [Finsupp.sum_fintype β (fun c' a ↦ a • v c'.1) (fun _ ↦ zero_smul _ _),
            hSplitSum c (fun d ↦ x (0, d)) fun d hd ↦ by simp [x, not_lt_of_gt hd, ne_of_gt hd],
            show x (0, c) • v c = v c by simp [x],
            show ∑ c' : {d : Fin b // d < c}, x (0, c'.1) • v c'.1 = -∑ c', β c' • v c'.1 from by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun c' _ ↦ by simp [x, c'.2, neg_smul], sub_eq_add_neg],
        show (∑ q : Fin m × Fin b, x (q.1.succ, q.2) • tCol q) =
            -(α.sum fun q a ↦ a • tCol q) from by
          rw [Finsupp.sum_fintype α (fun q a ↦ a • tCol q) (fun _ ↦ zero_smul _ _),
            ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun q _ ↦ by simp [x, neg_smul],
        ← hwEq']; abel
    have hx0 := congrFun (hInj hMul0) (0, c); simp [x] at hx0

private lemma card_admissible_split_pred {m a b : ℕ} {F : Type*} [Zero F] [DecidableEq F]
    {P : Pattern (m + 1) (m + 1)} (hP : IsAdmissible P) {S : Finset F} (h0 : (0 : F) ∈ S)
    (Q : ColTuple (m := m) (a := a) (b := b) S →
      TopRowData (m := m) (a := a) (b := b) P S → BlockMatrix m m a b F → Prop)
    (E : Set (BlockMatrix (m + 1) (m + 1) a b F)) [DecidablePred (· ∈ E)]
    (hEquiv : ∀ C₀ R₀ (M' : BlockMatrix m m a b F),
      M' ∈ consistentBlockMatrices (P.submatrix Fin.succ Fin.succ) S →
        (assembleAdmissible P S C₀ R₀ M' ∈ E ↔ Q C₀ R₀ M')) :
    ((consistentBlockMatrices P S).filter (· ∈ E)).card =
      ∑ g : SplitTailType (a := a) (b := b) P S,
        (@Finset.filter (ColTuple (m := m) (a := a) (b := b) S)
          (fun C₀ ↦ Q C₀ g.1 g.2.1) (Classical.decPred _) Finset.univ).card := by
  classical
  let eSplit := admissibleSplitEquiv (a := a) (b := b) hP h0
  let e1 : {M : {M // M ∈ consistentBlockMatrices P S} // M.1 ∈ E} ≃
      {p : ColTuple (m := m) (a := a) (b := b) S × SplitTailType P S // Q p.1 p.2.1 p.2.2.1} :=
    Equiv.subtypeEquiv eSplit fun M ↦ by
      rw [show M.1 = assembleAdmissible P S (eSplit M).1 (eSplit M).2.1 (eSplit M).2.2.1 from
        congrArg Subtype.val (eSplit.symm_apply_apply M).symm]
      exact hEquiv _ _ _ (eSplit M).2.2.2
  let e2 : {p : ColTuple (m := m) (a := a) (b := b) S × SplitTailType P S //
        Q p.1 p.2.1 p.2.2.1} ≃
      Σ g : SplitTailType P S, {C₀ : ColTuple (m := m) (a := a) (b := b) S // Q C₀ g.1 g.2.1} :=
    ⟨fun p ↦ ⟨p.1.2, ⟨p.1.1, p.2⟩⟩, fun p ↦ ⟨⟨p.2.1, p.1⟩, p.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Fintype.card_coe, show Fintype.card ((consistentBlockMatrices P S).filter (· ∈ E)) =
        Fintype.card {M : {M // M ∈ consistentBlockMatrices P S} // M.1 ∈ E} from
      Fintype.card_congr ⟨fun x ↦ ⟨⟨x.1, (Finset.mem_filter.mp x.2).1⟩,
        (Finset.mem_filter.mp x.2).2⟩, fun x ↦ ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2, x.2⟩⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩,
    Fintype.card_congr (e1.trans e2), Fintype.card_sigma]
  exact Finset.sum_congr rfl fun g _ ↦ Fintype.card_subtype _

private lemma blockCondProb_split_factor_aux {m a b : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (hba : b ≤ a) {P : Pattern (m + 1) (m + 1)} (hP : IsAdmissible P) {S : Finset F}
    (h0 : (0 : F) ∈ S) (hS2 : 2 ≤ S.card)
    (Q : ColTuple (m := m) (a := a) (b := b) S →
      TopRowData (m := m) (a := a) (b := b) P S → BlockMatrix m m a b F → Prop)
    (hQEquiv : ∀ C₀ R₀ M', M' ∈ consistentBlockMatrices (P.submatrix Fin.succ Fin.succ) S →
      Function.Injective (flattenBlockMatrix M').mulVec →
        (¬ Function.Injective (flattenBlockMatrix (assembleAdmissible P S C₀ R₀ M')).mulVec ↔
          Q C₀ R₀ M')) :
    ∃ goodG : Finset (SplitTailType (a := a) (b := b) P S), 0 < goodG.card ∧
      (∀ g ∈ goodG, Function.Injective (flattenBlockMatrix g.2.1).mulVec) ∧
      blockCondProb (a := a) (b := b) P h0
        {M | ¬ Function.Injective (flattenBlockMatrix M).mulVec}
        {M | Function.Injective (flattenBlockMatrix (M.submatrix Fin.succ Fin.succ)).mulVec} =
        ((∑ g ∈ goodG, (@Finset.filter (ColTuple (m := m) (a := a) (b := b) S)
            (fun C₀ ↦ Q C₀ g.1 g.2.1) (Classical.decPred _) Finset.univ).card : ℕ) : ℝ) /
          ((goodG.card * S.card ^ ((m + 1) * a * b) : ℕ) : ℝ) := by
  classical
  let A : Set (BlockMatrix (m + 1) (m + 1) a b F) :=
    {M | ¬ Function.Injective (flattenBlockMatrix M).mulVec}
  let B : Set (BlockMatrix (m + 1) (m + 1) a b F) :=
    {M | Function.Injective (flattenBlockMatrix (M.submatrix Fin.succ Fin.succ)).mulVec}
  let goodG := Finset.univ.filter fun g : SplitTailType (a := a) (b := b) P S ↦
    Function.Injective (flattenBlockMatrix g.2.1).mulVec
  let cardCol (P₀ : ColTuple (m := m) (a := a) (b := b) S → Prop) : ℕ :=
    (@Finset.filter _ P₀ (Classical.decPred _) Finset.univ).card
  obtain ⟨M₀, hM₀Mem, hM₀Inj⟩ := exists_fullRank_mem_consistentBlockMatrices hba
    ((isAdmissible_def _).mpr ⟨hP.isLBPattern.submatrix Fin.strictMono_succ.monotone
      Fin.strictMono_succ.monotone, fun i ↦ hP.diag i.succ⟩) h0 hS2
  refine ⟨goodG, Finset.card_pos.mpr
    ⟨(fun _ ↦ ⟨0, h0⟩, ⟨M₀, hM₀Mem⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM₀Inj⟩⟩,
    fun g hg ↦ (Finset.mem_filter.mp hg).2, ?_⟩
  have hSubAdm : ∀ C₀ R₀ (M' : BlockMatrix m m a b F),
      (assembleAdmissible P S C₀ R₀ M').submatrix Fin.succ Fin.succ = M' := fun _ _ _ ↦ rfl
  have hCountB : ((consistentBlockMatrices P S).filter (· ∈ B)).card =
      goodG.card * S.card ^ ((m + 1) * a * b) := by
    rw [card_admissible_split_pred hP h0
        (Q := fun _ _ M' ↦ Function.Injective (flattenBlockMatrix M').mulVec) B
        (fun _ _ _ _ ↦ by simp [B, hSubAdm]),
      Finset.sum_congr rfl fun g _ ↦ show cardCol (fun _ ↦ Function.Injective
          (flattenBlockMatrix g.2.1).mulVec) = if Function.Injective
          (flattenBlockMatrix g.2.1).mulVec then S.card ^ ((m + 1) * a * b) else 0 from by
        by_cases hg : Function.Injective (flattenBlockMatrix g.2.1).mulVec
        · rw [show cardCol _ = S.card ^ ((m + 1) * a * b) by
            simp [cardCol, @Finset.filter_true_of_mem _ _ (Classical.decPred _) Finset.univ
              fun _ _ ↦ hg, Fintype.card_prod, ← pow_mul, Nat.mul_assoc],
            ite_eq_left_iff.mpr (fun h ↦ absurd hg h)]
        · simp [cardCol, hg],
      Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
  have hCountAB : ((consistentBlockMatrices P S).filter (fun M ↦ M ∈ A ∧ M ∈ B)).card =
      ∑ g ∈ goodG, cardCol (fun C₀ ↦ Q C₀ g.1 g.2.1) := by
    rw [show (consistentBlockMatrices P S).filter (fun M ↦ M ∈ A ∧ M ∈ B) =
        (consistentBlockMatrices P S).filter (· ∈ A ∩ B) from by ext M; simp,
      card_admissible_split_pred hP h0
        (Q := fun C₀ R₀ M' ↦ Function.Injective (flattenBlockMatrix M').mulVec ∧ Q C₀ R₀ M')
        (A ∩ B) (fun C₀ R₀ M' hM' ↦ by
          simp only [Set.mem_inter_iff, A, B, Set.mem_ofPred_eq, hSubAdm]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, (hQEquiv C₀ R₀ M' hM' h2).mp h1⟩,
            fun ⟨h2, h1⟩ ↦ ⟨(hQEquiv C₀ R₀ M' hM' h2).mpr h1, h2⟩⟩),
      Finset.sum_congr rfl (g := fun g ↦ if Function.Injective (flattenBlockMatrix g.2.1).mulVec
          then cardCol (fun C₀ ↦ Q C₀ g.1 g.2.1) else 0) fun g _ ↦ by
        by_cases hg : Function.Injective (flattenBlockMatrix g.2.1).mulVec
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hg h)]; congr 1; ext C₀; simp [hg]
        · simp [cardCol, hg], ← Finset.sum_filter]
  rw [blockCondProb_eq_card_filter_div P h0 A B, hCountAB, hCountB]

private lemma card_bad_columnTuple_le {b : ℕ} {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Finset F} (h0 : (0 : F) ∈ S) (W₀ : Submodule F (ι → F)) :
    (@Finset.filter (Fin b → (ι → S))
      (fun C₀ ↦ ∃ c : Fin b, (fun p ↦ (C₀ c p : F)) ∈
        W₀ ⊔ Submodule.span F (Set.range fun c' : {x : Fin b // x < c} ↦ fun p ↦ (C₀ c'.1 p : F)))
      (Classical.decPred _) Finset.univ).card ≤
      ∑ c : Fin b, S.card ^ (Fintype.card ι * (b - 1) + Module.finrank F W₀ + c.1) := by
  classical
  let BadAt (c : Fin b) (C₀ : Fin b → (ι → S)) : Prop := (fun p ↦ (C₀ c p : F)) ∈
    W₀ ⊔ Submodule.span F (Set.range fun c' : {x : Fin b // x < c} ↦ fun p ↦ (C₀ c'.1 p : F))
  rw [show (@Finset.filter (Fin b → (ι → S)) (fun C₀ ↦ ∃ c : Fin b, BadAt c C₀)
      (Classical.decPred _) Finset.univ) = Finset.univ.biUnion (fun c ↦ Finset.univ.filter
      (BadAt c)) from by ext; simp [BadAt]]
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c _ ↦ ?_)
  let Rest := {x : Fin b // x ≠ c} → (ι → S)
  let eSplit : (Fin b → (ι → S)) ≃ Rest × (ι → S) :=
    ⟨fun C₀ ↦ (fun x ↦ C₀ x.1, C₀ c), fun p d ↦ if hd : d = c then p.2 else p.1 ⟨d, hd⟩,
      fun C₀ ↦ by ext d p; dsimp only; split_ifs with hd <;> simp [hd],
      fun ⟨r, v⟩ ↦ Prod.ext (by ext ⟨d, hd⟩; simp [hd]) (by simp)⟩
  let W_of (r : Rest) : Submodule F (ι → F) := W₀ ⊔ Submodule.span F
    (Set.range fun c' : {x : Fin b // x < c} ↦ fun p ↦ (r ⟨c'.1, ne_of_lt c'.2⟩ p : F))
  let eSub : {C₀ : Fin b → (ι → S) // BadAt c C₀} ≃
      Σ r : Rest, {v : ι → S // (fun p ↦ (v p : F)) ∈ W_of r} :=
    (Equiv.subtypeEquiv eSplit fun _ ↦ Iff.rfl).trans
      (Equiv.subtypeProdEquivSigmaSubtype (fun (r : Rest) (v : ι → S) ↦ (fun p ↦ (v p : F)) ∈
        W_of r))
  rw [← Fintype.card_subtype, Fintype.card_congr eSub, Fintype.card_sigma]
  refine (Finset.sum_le_sum fun r _ ↦ (by
    rw [Fintype.card_subtype]
    refine (card_filter_mem_submodule_pi_le S (W_of r)).trans (Nat.pow_le_pow_right
      (Finset.Nonempty.card_pos ⟨0, h0⟩) ?_)
    have hSup := Submodule.finrank_sup_add_finrank_inf_eq W₀ (Submodule.span F
      (Set.range fun c' : {x : Fin b // x < c} ↦ fun p ↦ (r ⟨c'.1, ne_of_lt c'.2⟩ p : F)))
    have hSpan : Module.finrank F (Submodule.span F
        (Set.range fun c' : {x : Fin b // x < c} ↦ fun p ↦ (r ⟨c'.1, ne_of_lt c'.2⟩ p : F))) ≤
        c.1 := (finrank_span_le_card _).trans (by
      rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by
        rw [Finset.card_univ, Fintype.card_of_subtype (Finset.Iio c) (fun _ ↦ Finset.mem_Iio),
          Fin.card_Iio]))
    change Module.finrank F (W_of r) ≤ Module.finrank F W₀ + c.1
    dsimp only [W_of]; omega : _ ≤ S.card ^ (Module.finrank F W₀ + c.1))).trans_eq ?_
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_coe, show Fintype.card {x : Fin b // x ≠ c} = b - 1 from by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique],
    ← pow_mul, ← pow_add, add_assoc]

private lemma sum_range_half_pow_add_one (m : ℕ) :
    ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ m := by
  induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; ring

private lemma sum_inv_pow_lt_one {q : ℝ} (hq : 2 ≤ q) (t : ℕ) :
    (∑ c : Fin t, (1 / q) ^ (t - c.1)) < 1 := by
  have hqPos : 0 < q := by linarith
  rw [show (∑ c : Fin t, (1 / q) ^ (t - c.1)) = ∑ j ∈ Finset.range t, (1 / q) ^ (j + 1) from
    Finset.sum_bij (fun c _ ↦ t - 1 - c.1)
      (fun c _ ↦ Finset.mem_range.mpr (by have := c.2; omega))
      (fun c₁ _ c₂ _ h ↦ Fin.ext (by have := c₁.2; have := c₂.2; omega))
      (fun j hj ↦ ⟨⟨t - 1 - j, by rw [Finset.mem_range] at hj; omega⟩, Finset.mem_univ _,
        by rw [Finset.mem_range] at hj; simp only; omega⟩)
      (fun c _ ↦ by congr 1; have := c.2; omega)]
  refine (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (div_nonneg zero_le_one hqPos.le)
    (one_div_le_one_div_of_le (by norm_num) hq) (j + 1)).trans_lt ?_
  rw [sum_range_half_pow_add_one t]
  linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ t from pow_pos (by norm_num) t]

/-- Elementary `k = 1` `(2, 1)`-block non-full-rank probability (`matrices.tex:188`):
for an admissible `1 × 1` pattern `P` over a finite field `F`, a uniform consistent `(2, 1)`-block
matrix fails to have full rank with probability `|F| ^ (-2)`. -/
theorem blockProb_elementary_not_fullRank {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {P : Pattern 1 1} (hP : IsAdmissible P) :
    blockProb (a := 2) (b := 1) P (Finset.mem_univ (0 : F))
      {M | ¬ Function.Injective (flattenBlockMatrix M).mulVec} =
      (Fintype.card F : ℝ) ^ (-2 : ℤ) := by
  classical
  have hStar : starPositions P = {(0, 0)} := by
    ext ⟨i, j⟩; fin_cases i; fin_cases j; simp [hP.diag 0]
  have hNotInjIff : ∀ M : BlockMatrix 1 1 2 1 F,
      ¬ Function.Injective (flattenBlockMatrix M).mulVec ↔ M = 0 := fun M ↦ ⟨fun hNotInj ↦
    by_contra fun hNz ↦ by
      obtain ⟨r, hr⟩ : ∃ r : Fin 2, M 0 0 r 0 ≠ 0 := by_contra fun hAll0 ↦ hNz (by
        push Not at hAll0; ext i j r c; fin_cases i; fin_cases j; fin_cases c; exact hAll0 r)
      exact hNotInj fun x y hxy ↦ by
        have hrow := congrFun hxy (0, r)
        simp only [Matrix.mulVec, dotProduct, flattenBlockMatrix_apply, Fintype.sum_prod_type,
          Fin.sum_univ_one] at hrow
        ext ⟨j, c⟩; fin_cases j; fin_cases c; exact mul_left_cancel₀ hr hrow,
    fun h ↦ h ▸ fun hInj ↦ one_ne_zero (congrFun (hInj (by
      simp : flattenBlockMatrix (0 : BlockMatrix 1 1 2 1 F) *ᵥ (fun _ ↦ (1 : F)) =
        flattenBlockMatrix 0 *ᵥ 0)) (0, 0))⟩
  rw [blockProb_eq_card_filter_div, card_consistentBlockMatrices P (Finset.mem_univ (0 : F)),
    show (consistentBlockMatrices (a := 2) (b := 1) P Finset.univ).filter
        (· ∈ {M : BlockMatrix 1 1 2 1 F | ¬ Function.Injective (flattenBlockMatrix M).mulVec}) =
      {0} from by
      ext M; simp only [Finset.mem_filter, Set.mem_ofPred_eq, hNotInjIff, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2,
        fun h ↦ ⟨h ▸ zero_mem_consistentBlockMatrices P (Finset.mem_univ 0), h⟩⟩,
    Finset.card_singleton, hStar, Finset.card_singleton, Finset.card_univ]; simp [zpow_neg]

/-- **Claim 1 (, `matrices.tex:166-171`)**: For any admissible `(m + 1) × (m + 1)`
pattern `P` (stated for block dimension `k = m + 1 ≥ 2` in the source and holding for all
`m : ℕ`) over a finite field `F`, the conditional probability that a uniform `(2, 1)`-block matrix
`M` consistent with `P` fails to have full rank given that `M.submatrix Fin.succ Fin.succ` has
full rank equals `|F| ^ (-k - 1)`. -/
theorem claim_one_condProb_not_fullRank {m : ℕ}
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {P : Pattern (m + 1) (m + 1)} (hP : IsAdmissible P) :
    blockCondProb (a := 2) (b := 1) P (Finset.mem_univ (0 : F))
      {M | ¬ Function.Injective (flattenBlockMatrix M).mulVec}
      {M | Function.Injective (flattenBlockMatrix (M.submatrix Fin.succ Fin.succ)).mulVec} =
      (Fintype.card F : ℝ) ^ (-((m + 1 : ℕ) : ℤ) - 1) := by
  classical
  let Q : ColTuple (m := m) (a := 2) (b := 1) (Finset.univ : Finset F) →
      TopRowData (m := m) (a := 2) (b := 1) P (Finset.univ : Finset F) →
      BlockMatrix m m 2 1 F → Prop :=
    fun C₀ R₀ M' ↦ (fun p ↦ (C₀ 0 p : F)) ∈ Submodule.span F (Set.range (tailColumnVec P R₀ M'))
  obtain ⟨goodG, hGoodPos, hGoodInj, hEq⟩ := blockCondProb_split_factor_aux (by decide : 1 ≤ 2) hP
    (Finset.mem_univ (0 : F)) (by rw [Finset.card_univ]; exact Fintype.one_lt_card) Q
    fun C₀ R₀ M' _ hInj' ↦ ⟨fun hNotInj ↦ by
        obtain ⟨c, hc⟩ := (not_injective_assembleAdmissible_iff P C₀ R₀ hInj').mp hNotInj
        rw [Subsingleton.elim c 0, show (Set.range fun c' : {x : Fin 1 // x < 0} ↦
          fun p ↦ (C₀ c'.1 p : F)) = ∅ from by ext y; simp, Submodule.span_empty, sup_bot_eq]
          at hc; exact hc,
      fun hMem ↦ (not_injective_assembleAdmissible_iff P C₀ R₀ hInj').mpr
        ⟨0, Submodule.mem_sup_left hMem⟩⟩
  have hK : ∀ g ∈ goodG, (@Finset.filter (ColTuple (m := m) (a := 2) (b := 1) Finset.univ)
      (fun C₀ ↦ Q C₀ g.1 g.2.1) (Classical.decPred _) Finset.univ).card = (Fintype.card F) ^ m :=
    fun g hg ↦ by
      let W := Submodule.span F (Set.range (tailColumnVec P g.1 g.2.1))
      rw [← Fintype.card_coe, show Fintype.card (@Finset.filter (Fin 1 → (Fin (m + 1) × Fin 2 →
            (Finset.univ : Finset F))) (fun C₀ ↦ (fun p ↦ (C₀ 0 p : F)) ∈ W)
            (Classical.decPred _) Finset.univ) = Fintype.card (Finset.univ.filter fun v :
            Fin (m + 1) × Fin 2 → (Finset.univ : Finset F) ↦ (fun p ↦ (v p : F)) ∈ W) from
          Fintype.card_congr ⟨fun x ↦ ⟨x.1 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp x.2).2⟩⟩, fun x ↦ ⟨fun _ ↦ x.1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.2).2⟩⟩,
            fun x ↦ Subtype.ext (funext fun c ↦ by fin_cases c; rfl), fun _ ↦ rfl⟩,
        Fintype.card_coe, card_filter_mem_submodule_pi_univ_eq W,
        finrank_span_eq_card (linearIndependent_tailColumnVec P g.1 (hGoodInj g hg)),
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_one]
  rw [hEq, Finset.sum_congr rfl hK, Finset.sum_const, smul_eq_mul, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hGoodPos.ne'), Nat.cast_pow, Finset.card_univ,
    Nat.cast_pow, ← zpow_natCast, ← zpow_natCast,
    ← zpow_sub₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]; congr 1; push_cast; ring

private lemma blockCondProb_succ_not_fullRank_subset_lt {t m : ℕ} (ht : 1 ≤ t)
    {F : Type*} [Field F] [DecidableEq F] {P : Pattern (m + 1) (m + 1)} (hP : IsAdmissible P)
    {S : Finset F} (h0 : (0 : F) ∈ S) (hS2 : 2 ≤ S.card) :
    blockCondProb (a := t + 1) (b := t) P h0
      {M | ¬ Function.Injective (flattenBlockMatrix M).mulVec}
      {M | Function.Injective (flattenBlockMatrix (M.submatrix Fin.succ Fin.succ)).mulVec} <
      (S.card : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by
  classical
  let q : ℝ := (S.card : ℝ); have hq2 : (2 : ℝ) ≤ q := Nat.cast_le.mpr hS2
  have hqPos : 0 < q := by linarith
  let Q : ColTuple (m := m) (a := t + 1) (b := t) S →
      TopRowData (m := m) (a := t + 1) (b := t) P S → BlockMatrix m m (t + 1) t F → Prop :=
    fun C₀ R₀ M' ↦ ∃ c : Fin t, (fun p ↦ (C₀ c p : F)) ∈
      Submodule.span F (Set.range (tailColumnVec P R₀ M')) ⊔
        Submodule.span F (Set.range fun c' : {x : Fin t // x < c} ↦ fun p ↦ (C₀ c'.1 p : F))
  obtain ⟨goodG, hGoodPos, hGoodInj, hEq⟩ := blockCondProb_split_factor_aux (Nat.le_succ t) hP h0
    hS2 Q fun C₀ R₀ M' _ hInj' ↦ not_injective_assembleAdmissible_iff P C₀ R₀ hInj'
  let K := ∑ c : Fin t, S.card ^ ((m + 1) * (t + 1) * (t - 1) + m * t + c.1)
  have hLe : blockCondProb (a := t + 1) (b := t) P h0
      {M | ¬ Function.Injective (flattenBlockMatrix M).mulVec}
      {M | Function.Injective (flattenBlockMatrix (M.submatrix Fin.succ Fin.succ)).mulVec} ≤
      (K : ℝ) / (S.card ^ ((m + 1) * (t + 1) * t) : ℝ) := by
    rw [hEq]
    refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr ((Finset.sum_le_sum fun g hg ↦ by
      let W := Submodule.span F (Set.range (tailColumnVec P g.1 g.2.1))
      refine (card_bad_columnTuple_le (b := t) (ι := Fin (m + 1) × Fin (t + 1)) h0 W).trans_eq ?_
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        finrank_span_eq_card (linearIndependent_tailColumnVec P g.1 (hGoodInj g hg)),
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul]))) (Nat.cast_nonneg _)).trans_eq ?_
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hGoodPos.ne'),
      Nat.cast_pow]
  refine lt_of_le_of_lt hLe ?_
  rw [show (K : ℝ) = ∑ c : Fin t, (S.card ^ ((m + 1) * (t + 1) * (t - 1) + m * t + c.1) : ℝ) by
      simp [K], Finset.sum_div, Finset.sum_congr rfl fun c _ ↦
      show (S.card ^ ((m + 1) * (t + 1) * (t - 1) + m * t + c.1) : ℝ) /
          (S.card ^ ((m + 1) * (t + 1) * t) : ℝ) =
          q ^ (-((m + 1 : ℕ) : ℤ)) * (1 / q) ^ (t - c.1) from by
        rw [← zpow_natCast q, ← zpow_natCast q, ← zpow_sub₀ hqPos.ne', one_div, inv_pow,
          ← zpow_neg_one, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hqPos.ne']
        congr 1; have hct : c.1 < t := c.2
        have h1 : ((m + 1) * (t + 1)) * (t - 1) + (m + 1) * (t + 1) = ((m + 1) * (t + 1)) * t :=
          by cases t with | zero => omega | succ t' => simp [Nat.mul_succ, Nat.add_comm]
        have h2 : (m + 1) * (t + 1) = m * t + (m + 1) + t := by ring
        omega, ← Finset.mul_sum]
  exact (mul_lt_mul_of_pos_left (sum_inv_pow_lt_one hq2 t)
    (zpow_pos hqPos _)).trans_eq (mul_one _)

private lemma blockProb_succ_elementary_not_fullRank_subset_lt {t : ℕ} (ht : 1 ≤ t)
    {F : Type*} [Field F] [DecidableEq F] {P : Pattern 1 1} (hP : IsAdmissible P)
    {S : Finset F} (h0 : (0 : F) ∈ S) (hS2 : 2 ≤ S.card) :
    blockProb (a := t + 1) (b := t) P h0
      {M | ¬ Function.Injective (flattenBlockMatrix M).mulVec} < (S.card : ℝ) ^ (-1 : ℤ) := by
  have hCond := blockCondProb_succ_not_fullRank_subset_lt (m := 0) ht hP h0 hS2
  rw [blockCondProb_def, show {M : BlockMatrix 1 1 (t + 1) t F | Function.Injective
      (flattenBlockMatrix (M.submatrix Fin.succ Fin.succ)).mulVec} = Set.univ from by
    ext M; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro x y _; ext ⟨i, _⟩; exact Fin.elim0 i, Set.inter_univ, show blockProb (a := t + 1)
      (b := t) P h0 (Set.univ : Set (BlockMatrix 1 1 (t + 1) t F)) = 1 from by
    classical
    rw [blockProb_eq_card_filter_div, show (consistentBlockMatrices (a := t + 1) (b := t) P
        S).filter (· ∈ (Set.univ : Set (BlockMatrix 1 1 (t + 1) t F))) =
        consistentBlockMatrices P S from by ext M; simp]
    exact div_self (Nat.cast_ne_zero.mpr (consistentBlockMatrices_nonempty P h0).card_ne_zero),
    div_one] at hCond
  simpa using hCond

/-- **Proposition 3 elementary bound (`matrices.tex:225, 231`)**: for `1 ≤ t` and an admissible
`1 × 1` pattern `P` over a finite field `F`, a uniform `(t + 1) × t` matrix fails to have full
column rank with probability strictly less than `|F| ^ (-1)`. -/
theorem blockProb_succ_elementary_not_fullRank_lt {t : ℕ} (ht : 1 ≤ t)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {P : Pattern 1 1} (hP : IsAdmissible P) :
    blockProb (a := t + 1) (b := t) P (Finset.mem_univ (0 : F))
      {M | ¬ Function.Injective (flattenBlockMatrix M).mulVec} <
      (Fintype.card F : ℝ) ^ (-1 : ℤ) := by
  simpa [Finset.card_univ] using blockProb_succ_elementary_not_fullRank_subset_lt ht hP
    (Finset.mem_univ (0 : F)) (by rw [Finset.card_univ]; exact Fintype.one_lt_card)

/-- **Proposition 3 conditional bound (`matrices.tex:226-231`)**: for `1 ≤ t`, all `m : ℕ` (stated
for `k = m + 1 ≥ 2` in the source), and an admissible `(m + 1) × (m + 1)` pattern `P` over a
finite field `F`, the conditional probability that a uniform `(t + 1, t)`-block matrix consistent
with `P` fails to have full column rank given that `M.submatrix Fin.succ Fin.succ` has full
column rank is strictly less than `|F| ^ (-k)`. -/
theorem blockCondProb_succ_not_fullRank_lt {t m : ℕ} (ht : 1 ≤ t)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {P : Pattern (m + 1) (m + 1)} (hP : IsAdmissible P) :
    blockCondProb (a := t + 1) (b := t) P (Finset.mem_univ (0 : F))
      {M | ¬ Function.Injective (flattenBlockMatrix M).mulVec}
      {M | Function.Injective (flattenBlockMatrix (M.submatrix Fin.succ Fin.succ)).mulVec} <
      (Fintype.card F : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by
  simpa [Finset.card_univ] using blockCondProb_succ_not_fullRank_subset_lt ht hP
    (Finset.mem_univ (0 : F)) (by rw [Finset.card_univ]; exact Fintype.one_lt_card)

/-! ### 5. Claim 2, Proposition 2, and Proposition 3 existence and probability bounds -/

/-- The finite set of all admissible `k × k` subpattern index pairs `(r, c)` of
`triangularPattern n`, represented by pairs of `k`-element subsets of `Fin n` whose order
embeddings satisfy `c s ≤ r s` for all `s : Fin k`. -/
def admissibleSubpatternIndexFinset (n k : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (Finset.powersetCard k (Finset.univ : Finset (Fin n)) ×ˢ
      Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter fun rc ↦
    ∃ (hr : rc.1.card = k) (hc : rc.2.card = k),
      ∀ s : Fin k, (rc.2.orderEmbOfFin hc s).1 ≤ (rc.1.orderEmbOfFin hr s).1

private abbrev badStepEvent {n a b : ℕ} {F : Type*} [Semiring F] (k : ℕ)
    (rc : Finset (Fin n) × Finset (Fin n)) : Set (BlockMatrix n n a b F) :=
  {M | ∃ (hr : rc.1.card = k) (hc : rc.2.card = k),
    ¬ Function.Injective (flattenBlockMatrix
      (M.submatrix (rc.1.orderEmbOfFin hr) (rc.2.orderEmbOfFin hc))).mulVec ∧
    Function.Injective (flattenBlockMatrix
      ((M.submatrix (rc.1.orderEmbOfFin hr) (rc.2.orderEmbOfFin hc)).submatrix
        (fun i : Fin (k - 1) ↦ ⟨i.1 + 1, by omega⟩)
        (fun i : Fin (k - 1) ↦ ⟨i.1 + 1, by omega⟩))).mulVec}

private lemma blockProb_not_totallyFullRank_union_bound_subset {n a b : ℕ} {F : Type*}
    [Field F] [DecidableEq F] {S : Finset F} (h0 : (0 : F) ∈ S) :
    blockProb (a := a) (b := b) (triangularPattern n) h0
      {M | ¬ IsBlockTriangularTotallyFullRank M} ≤
      (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.2 ≤ p.1),
        blockProb (a := a) (b := b) (triangularPattern n) h0
          {M | ¬ Function.Injective (flattenBlockMatrix
            (M.submatrix (fun _ : Fin 1 ↦ p.1) (fun _ : Fin 1 ↦ p.2))).mulVec}) +
      ∑ k ∈ Finset.Icc 2 n, ∑ rc ∈ admissibleSubpatternIndexFinset n k,
        blockProb (a := a) (b := b) (triangularPattern n) h0 (badStepEvent k rc) := by
  classical
  let E₁ : Fin n × Fin n → Set (BlockMatrix n n a b F) := fun p ↦
    {M | ¬ Function.Injective (flattenBlockMatrix
      (M.submatrix (fun _ : Fin 1 ↦ p.1) (fun _ : Fin 1 ↦ p.2))).mulVec}
  let S₁ := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.2 ≤ p.1)
  have hSub : {M : BlockMatrix n n a b F | M ∈ consistentBlockMatrices (triangularPattern n) S ∧
      ¬ IsBlockTriangularTotallyFullRank M} ⊆ (⋃ p ∈ S₁, E₁ p) ∪
      (⋃ k ∈ Finset.Icc 2 n, ⋃ rc ∈ admissibleSubpatternIndexFinset n k, badStepEvent k rc) := by
    rintro M ⟨hMMem, hNotTFR⟩; have hCons := ((mem_consistentBlockMatrices_iff h0).mp hMMem).2
    have hExBad : ∃ k : ℕ, ∃ (r c : Fin k → Fin n), StrictMono r ∧ StrictMono c ∧
        IsAdmissible ((triangularPattern n).submatrix r c) ∧
        ¬ Function.Injective (flattenBlockMatrix (M.submatrix r c)).mulVec := by
      by_contra hAll; push Not at hAll
      exact hNotTFR ((isBlockTriangularTotallyFullRank_def M).mpr
        ⟨hCons, fun {k} {r c} hr hc hAdm ↦ hAll k r c hr hc hAdm⟩)
    obtain ⟨k, hkDef⟩ : ∃ k, Nat.find hExBad = k := ⟨_, rfl⟩
    obtain ⟨r, c, hr, hc, hAdm, hNotInj⟩ := hkDef ▸ Nat.find_spec hExBad
    have hkPos : 1 ≤ k := by
      by_contra hk0; have hkEq : k = 0 := by omega
      subst hkEq; exact hNotInj fun x y _ ↦ by ext ⟨i, _⟩; exact Fin.elim0 i
    have hkLe : k ≤ n := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective r hr.injective
    by_cases hk1 : k = 1
    · left; subst hk1; refine Set.mem_iUnion₂.mpr ⟨(r 0, c 0), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (isAdmissible_submatrix_triangularPattern_iff hr hc).mp hAdm 0⟩, ?_⟩
      dsimp only [E₁]
      rwa [show (fun _ : Fin 1 ↦ r 0) = r from funext fun i ↦ by fin_cases i; rfl,
        show (fun _ : Fin 1 ↦ c 0) = c from funext fun i ↦ by fin_cases i; rfl]
    · right; let sR := Finset.univ.image r; let sC := Finset.univ.image c
      have hsR : sR.card = k := by
        rw [Finset.card_image_of_injective _ hr.injective, Finset.card_univ, Fintype.card_fin]
      have hsC : sC.card = k := by
        rw [Finset.card_image_of_injective _ hc.injective, Finset.card_univ, Fintype.card_fin]
      have hrEmb := Finset.orderEmbOfFin_unique hsR
        (fun x ↦ Finset.mem_image_of_mem r (Finset.mem_univ x)) hr
      have hcEmb := Finset.orderEmbOfFin_unique hsC
        (fun x ↦ Finset.mem_image_of_mem c (Finset.mem_univ x)) hc
      have hAdm' := (isAdmissible_submatrix_triangularPattern_iff hr hc).mp hAdm
      refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, hkLe⟩,
        Set.mem_iUnion₂.mpr ⟨(sR, sC), ?_, hsR, hsC,
          by simpa [← hrEmb, ← hcEmb] using hNotInj, ?_⟩⟩
      · simp only [admissibleSubpatternIndexFinset, Finset.mem_filter, Finset.mem_product,
          Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact ⟨⟨hsR, hsC⟩, hsR, hsC, by rw [← hrEmb, ← hcEmb]; exact hAdm'⟩
      · let r' : Fin (k - 1) → Fin n := r ∘ fun i ↦ ⟨i.1 + 1, by omega⟩
        let c' : Fin (k - 1) → Fin n := c ∘ fun i ↦ ⟨i.1 + 1, by omega⟩
        have hr' : StrictMono r' := fun _ _ hij ↦ hr (Nat.add_lt_add_right hij 1)
        have hc' : StrictMono c' := fun _ _ hij ↦ hc (Nat.add_lt_add_right hij 1)
        have hMin := Nat.find_min hExBad (by omega : k - 1 < Nat.find hExBad)
        push Not at hMin; rw [← hrEmb, ← hcEmb, Matrix.submatrix_submatrix]
        exact hMin r' c' hr' hc' ((isAdmissible_submatrix_triangularPattern_iff hr' hc').mpr
          fun i ↦ hAdm' ⟨i.1 + 1, by omega⟩)
  rw [show blockProb (a := a) (b := b) (triangularPattern n) h0
        {M | ¬ IsBlockTriangularTotallyFullRank M} = blockProb (a := a) (b := b)
      (triangularPattern n) h0 {M | M ∈ consistentBlockMatrices (triangularPattern n) S ∧
        ¬ IsBlockTriangularTotallyFullRank M} from by
    rw [blockProb_eq_card_filter_div, blockProb_eq_card_filter_div]
    exact congrArg (fun x : ℕ ↦ (x : ℝ) / _)
      (congrArg Finset.card (Finset.filter_congr fun M hM ↦ by simp [hM]))]
  refine (blockProb_mono _ h0 hSub).trans ((blockProb_union_le _ h0 _ _).trans (add_le_add
    (blockProb_biUnion_le _ h0 S₁ E₁) ((blockProb_biUnion_le _ h0 (Finset.Icc 2 n) _).trans
      (Finset.sum_le_sum fun k _ ↦ blockProb_biUnion_le _ h0 _ (badStepEvent k)))))

/-- **Claim 2 (`matrices.tex:173-183`)**: Union bound over all elementary `1 × 1` admissible
subpatterns and all `k × k` (`2 ≤ k ≤ n`) admissible subpatterns of `triangularPattern n`
(for all `n : ℕ`). -/
theorem claim_two_union_bound {n : ℕ}
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    blockProb (a := 2) (b := 1) (triangularPattern n) (Finset.mem_univ (0 : F))
      {M | ¬ IsBlockTriangularTotallyFullRank M} ≤
      (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.2 ≤ p.1),
        blockProb (a := 2) (b := 1) (triangularPattern n) (Finset.mem_univ (0 : F))
          {M | ¬ Function.Injective (flattenBlockMatrix
            (M.submatrix (fun _ : Fin 1 ↦ p.1) (fun _ : Fin 1 ↦ p.2))).mulVec}) +
      ∑ k ∈ Finset.Icc 2 n,
        ∑ rc ∈ admissibleSubpatternIndexFinset n k,
          blockProb (a := 2) (b := 1) (triangularPattern n) (Finset.mem_univ (0 : F))
            {M | ∃ (hr : rc.1.card = k) (hc : rc.2.card = k),
              ¬ Function.Injective (flattenBlockMatrix
                (M.submatrix (rc.1.orderEmbOfFin hr) (rc.2.orderEmbOfFin hc))).mulVec ∧
              Function.Injective (flattenBlockMatrix
                ((M.submatrix (rc.1.orderEmbOfFin hr) (rc.2.orderEmbOfFin hc)).submatrix
                  (fun i : Fin (k - 1) ↦ ⟨i.1 + 1, by omega⟩)
                  (fun i : Fin (k - 1) ↦ ⟨i.1 + 1, by omega⟩))).mulVec} :=
  blockProb_not_totallyFullRank_union_bound_subset (a := 2) (b := 1) (n := n) (F := F)
    (Finset.mem_univ (0 : F))

private lemma sum_choose_sq_mul_zpow_le {n : ℕ} {q : ℝ} (hqPos : 0 < q)
    (hRatio : (n : ℝ) ^ 2 / q ≤ 1 / 2) :
    ∑ k ∈ Finset.Icc 1 n, ((n.choose k : ℝ) ^ 2) * q ^ (-(k : ℤ)) ≤
      2 * ((n : ℝ) ^ 2 / q) * (1 - (1 / 2 : ℝ) ^ n) := by
  let r : ℝ := (n : ℝ) ^ 2 / q; have hrNonneg : 0 ≤ r := div_nonneg (sq_nonneg _) hqPos.le
  have hEach : ∀ k ∈ Finset.Icc 1 n,
      ((n.choose k : ℝ) ^ 2) * q ^ (-(k : ℤ)) ≤ r * (1 / 2 : ℝ) ^ (k - 1) := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hCh : (n.choose k : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * k) := by
      simpa only [← pow_mul, mul_comm, Nat.cast_pow] using pow_le_pow_left₀ (Nat.cast_nonneg _)
        ((Nat.cast_le (α := ℝ)).mpr (Nat.choose_le_pow n k)) 2
    calc ((n.choose k : ℝ) ^ 2) * q ^ (-(k : ℤ))
        ≤ (n : ℝ) ^ (2 * k) * q ^ (-(k : ℤ)) :=
          mul_le_mul_of_nonneg_right hCh (zpow_nonneg hqPos.le _)
      _ = r ^ k := by rw [pow_mul, zpow_neg, zpow_natCast, ← div_eq_mul_inv, ← div_pow]
      _ = r * r ^ (k - 1) := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      _ ≤ r * (1 / 2 : ℝ) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrNonneg hRatio (k - 1)) hrNonneg
  refine (Finset.sum_le_sum hEach).trans_eq ?_
  rw [← Finset.mul_sum, show ∑ k ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ (k - 1) =
      2 * ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ (j + 1) from by
    rw [Finset.mul_sum]; exact Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
      (fun k₁ hk₁ k₂ hk₂ hEq ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega), by omega⟩)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; rw [show k - 1 + 1 = (k - 1) + 1 from rfl, pow_succ']; ring),
    sum_range_half_pow_add_one n]; ring

private lemma blockProb_not_totallyFullRank_succ_subset_lt_sum {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {F : Type*} [Field F] [DecidableEq F] {S : Finset F} (h0 : (0 : F) ∈ S) (hS2 : 2 ≤ S.card) :
    blockProb (a := t + 1) (b := t) (triangularPattern n) h0
      {M | ¬ IsBlockTriangularTotallyFullRank M} <
      ∑ k ∈ Finset.Icc 1 n, ((n.choose k : ℝ) ^ 2) * (S.card : ℝ) ^ (-(k : ℤ)) := by
  classical
  let q : ℝ := (S.card : ℝ); have hqPos : 0 < q := Nat.cast_pos.mpr (by omega)
  let S₁ := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.2 ≤ p.1)
  have hTerm1 : ∑ p ∈ S₁, blockProb (a := t + 1) (b := t) (triangularPattern n) h0
        {M | ¬ Function.Injective (flattenBlockMatrix
          (M.submatrix (fun _ : Fin 1 ↦ p.1) (fun _ : Fin 1 ↦ p.2))).mulVec} <
      ((n.choose 1 : ℝ) ^ 2) * q ^ (-1 : ℤ) := by
    have hEach : ∀ p ∈ S₁, blockProb (a := t + 1) (b := t) (triangularPattern n) h0
          {M | ¬ Function.Injective (flattenBlockMatrix
            (M.submatrix (fun _ : Fin 1 ↦ p.1) (fun _ : Fin 1 ↦ p.2))).mulVec} < q ^ (-1 : ℤ) :=
      fun p hp ↦ by
        have hM1 : StrictMono (fun _ : Fin 1 ↦ p.1) :=
          fun i j h ↦ by fin_cases i; fin_cases j; simp at h
        have hM2 : StrictMono (fun _ : Fin 1 ↦ p.2) :=
          fun i j h ↦ by fin_cases i; fin_cases j; simp at h
        rw [show {M : BlockMatrix n n (t + 1) t F | ¬ Function.Injective (flattenBlockMatrix
            (M.submatrix (fun _ : Fin 1 ↦ p.1) (fun _ : Fin 1 ↦ p.2))).mulVec} =
            {M | M.submatrix (fun _ : Fin 1 ↦ p.1) (fun _ : Fin 1 ↦ p.2) ∈
              {N | ¬ Function.Injective (flattenBlockMatrix N).mulVec}} from rfl,
          blockProb_submatrix_preimage (triangularPattern n) h0 hM1 hM2]
        exact blockProb_succ_elementary_not_fullRank_subset_lt ht
          ((isAdmissible_submatrix_triangularPattern_iff hM1 hM2).mpr
            fun _ ↦ (Finset.mem_filter.mp hp).2) h0 hS2
    calc ∑ p ∈ S₁, _ < ∑ _p ∈ S₁, q ^ (-1 : ℤ) := Finset.sum_lt_sum_of_nonempty
          ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩ hEach
      _ = (S₁.card : ℝ) * q ^ (-1 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n.choose 1 : ℝ) ^ 2) * q ^ (-1 : ℤ) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_filter_le
            (Finset.univ : Finset (Fin n × Fin n)) _).trans_eq (by simp [sq]))
          (zpow_nonneg hqPos.le _)
  have hTermGe2 : ∀ k ∈ Finset.Icc 2 n, ∑ rc ∈ admissibleSubpatternIndexFinset n k,
        blockProb (a := t + 1) (b := t) (triangularPattern n) h0 (badStepEvent k rc) ≤
      ((n.choose k : ℝ) ^ 2) * q ^ (-(k : ℤ)) := fun k hk ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := (Finset.mem_Icc.mp hk).1; omega⟩
    have hEach : ∀ rc ∈ admissibleSubpatternIndexFinset n (m + 1),
        blockProb (a := t + 1) (b := t) (triangularPattern n) h0 (badStepEvent (m + 1) rc) ≤
          q ^ (-((m + 1 : ℕ) : ℤ)) := fun rc hrc ↦ by
      obtain ⟨hr, hc, hLe⟩ := (Finset.mem_filter.mp hrc).2
      let rEmb := rc.1.orderEmbOfFin hr; let cEmb := rc.2.orderEmbOfFin hc
      rw [show badStepEvent (a := t + 1) (b := t) (F := F) (m + 1) rc =
          {M : BlockMatrix n n (t + 1) t F | M.submatrix rEmb cEmb ∈
            ({N | ¬ Function.Injective (flattenBlockMatrix N).mulVec} ∩
              {N | Function.Injective (flattenBlockMatrix
                (N.submatrix Fin.succ Fin.succ)).mulVec})} from by
        ext M; simp only [badStepEvent, Set.mem_ofPred_eq, Set.mem_inter_iff]
        exact ⟨fun ⟨_, _, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hr, hc, h1, h2⟩⟩,
        blockProb_submatrix_preimage (triangularPattern n) h0 rEmb.strictMono cEmb.strictMono]
      exact (blockProb_inter_le_blockCondProb _ h0 _ _).trans
        (blockCondProb_succ_not_fullRank_subset_lt ht
          ((isAdmissible_submatrix_triangularPattern_iff
            rEmb.strictMono cEmb.strictMono).mpr hLe) h0 hS2).le
    calc ∑ rc ∈ admissibleSubpatternIndexFinset n (m + 1), _
        ≤ ∑ _rc ∈ admissibleSubpatternIndexFinset n (m + 1), q ^ (-((m + 1 : ℕ) : ℤ)) :=
          Finset.sum_le_sum hEach
      _ = ((admissibleSubpatternIndexFinset n (m + 1)).card : ℝ) * q ^ (-((m + 1 : ℕ) : ℤ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n.choose (m + 1) : ℝ) ^ 2) * q ^ (-((m + 1 : ℕ) : ℤ)) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by
            rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              sq])) (zpow_nonneg hqPos.le _)
  rw [show ∑ k ∈ Finset.Icc 1 n, ((n.choose k : ℝ) ^ 2) * q ^ (-(k : ℤ)) =
      ((n.choose 1 : ℝ) ^ 2) * q ^ (-1 : ℤ) +
        ∑ k ∈ Finset.Icc 2 n, ((n.choose k : ℝ) ^ 2) * q ^ (-(k : ℤ)) from by
    rw [show Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) from by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]; norm_num]
  exact lt_of_le_of_lt (blockProb_not_totallyFullRank_union_bound_subset h0)
    (add_lt_add_of_lt_of_le hTerm1 (Finset.sum_le_sum hTermGe2))

private lemma prob_isBlockTriangularTotallyFullRank_succ_subset_pos {t n : ℕ} (ht : 1 ≤ t)
    (hn : 1 ≤ n) {F : Type*} [Field F] [DecidableEq F] {S : Finset F} (h0 : (0 : F) ∈ S)
    (hS : 2 * n ^ 2 ≤ S.card) :
    0 < blockProb (a := t + 1) (b := t) (triangularPattern n) h0
      {M | IsBlockTriangularTotallyFullRank M} := by
  have hS2 : 2 ≤ S.card := le_trans (by nlinarith) hS
  have hqPos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (by omega)
  have hq : (2 * n ^ 2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
  have hRatio : (n : ℝ) ^ 2 / (S.card : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hqPos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hSumLt : ∑ k ∈ Finset.Icc 1 n, ((n.choose k : ℝ) ^ 2) * (S.card : ℝ) ^ (-(k : ℤ)) < 1 :=
    (sum_choose_sq_mul_zpow_le hqPos hRatio).trans_lt (by
      have h1 : 2 * ((n : ℝ) ^ 2 / (S.card : ℝ)) ≤ 1 := by linarith
      have h2 : (1 - (1 / 2 : ℝ) ^ n) < 1 := by
        linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ n from pow_pos (by norm_num) n]
      nlinarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (n := n)])
  have hLt := (blockProb_not_totallyFullRank_succ_subset_lt_sum hn ht h0 hS2).trans hSumLt
  have hCompl := blockProb_compl (a := t + 1) (b := t) (triangularPattern n) h0
    {M | IsBlockTriangularTotallyFullRank M}
  change blockProb (a := t + 1) (b := t) (triangularPattern n) h0
    {M | ¬ IsBlockTriangularTotallyFullRank M} = _ at hCompl; linarith

/-- **Proposition 3 positive probability (`matrices.tex:231`)**: for `1 ≤ t`, `1 ≤ n`, and any
finite field `F` with `2 * n ^ 2 ≤ |F|`, a uniform lower-triangular `(t + 1, t)`-block matrix of
block dimension `n` is totally full rank with strictly positive probability. -/
theorem prob_isBlockTriangularTotallyFullRank_succ_pos {t n : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : 2 * n ^ 2 ≤ Fintype.card F) :
    0 < blockProb (a := t + 1) (b := t) (triangularPattern n) (Finset.mem_univ (0 : F))
      {M | IsBlockTriangularTotallyFullRank M} :=
  prob_isBlockTriangularTotallyFullRank_succ_subset_pos ht hn (Finset.mem_univ (0 : F))
    (by simpa [Finset.card_univ] using hF)

/-- **Proposition 3 matrix existence (`matrices.tex:221-232`)**: for every `1 ≤ t`, `1 ≤ n`, and
every field `F` (finite or infinite) with `|F| ≥ 2 * n ^ 2`, there exists a lower-triangular
totally full rank `(t + 1, t)`-block matrix of block dimension `n` over `F`. -/
theorem exists_isBlockTriangularTotallyFullRank_succ {t n : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n)
    {F : Type*} [Field F] (hF : ((2 * n ^ 2 : ℕ) : ENat) ≤ ENat.card F) :
    ∃ M : BlockMatrix n n (t + 1) t F, IsBlockTriangularTotallyFullRank M := by
  classical
  have hm : 1 ≤ 2 * n ^ 2 := by nlinarith
  obtain ⟨S, h0, hSCard⟩ : ∃ S : Finset F, (0 : F) ∈ S ∧ S.card = 2 * n ^ 2 := by
    by_cases hFin : Finite F
    · cases nonempty_fintype F; rw [ENat.card_eq_coe_fintype_card, Nat.cast_le] at hF
      obtain ⟨S, hSub, hSCard⟩ :=
        Finset.exists_superset_card_eq (n := 2 * n ^ 2) (s := ({0} : Finset F)) (by simpa) hF
      exact ⟨S, Finset.singleton_subset_iff.mp hSub, hSCard⟩
    · have := not_finite_iff_infinite.mp hFin
      obtain ⟨S, hSub, hSCard⟩ :=
        Infinite.exists_superset_card_eq ({0} : Finset F) (2 * n ^ 2) (by simpa)
      exact ⟨S, Finset.singleton_subset_iff.mp hSub, hSCard⟩
  have hPos := prob_isBlockTriangularTotallyFullRank_succ_subset_pos ht hn h0 (by omega)
  rw [blockProb_eq_card_filter_div] at hPos
  have hCardPos : 0 < ((consistentBlockMatrices (a := t + 1) (b := t)
      (triangularPattern n) S).filter (fun M ↦ IsBlockTriangularTotallyFullRank M)).card := by
    by_contra hZero; simp [Nat.eq_zero_of_not_pos hZero] at hPos
  obtain ⟨M, hM⟩ := Finset.card_pos.mp hCardPos; exact ⟨M, (Finset.mem_filter.mp hM).2⟩

/-- **Proposition 2 existence (, `matrices.tex:151-152`)**: for every `1 ≤ n` and
every field `F` with `|F| ≥ 2 * n ^ 2`, there exists a lower-triangular totally full rank
`(2, 1)`-block matrix of block dimension `n` over `F`. (In characteristic zero,
`pascalBlockMatrix n F` gives an explicit construction without any cardinality restriction.) -/
theorem exists_isBlockTriangularTotallyFullRank_two_one {n : ℕ} (hn : 1 ≤ n)
    {F : Type*} [Field F] (hF : ((2 * n ^ 2 : ℕ) : ENat) ≤ ENat.card F) :
    ∃ M : BlockMatrix n n 2 1 F, IsBlockTriangularTotallyFullRank M :=
  exists_isBlockTriangularTotallyFullRank_succ (t := 1) le_rfl hn hF

/-- **Proposition 2 asymptotic probability (, `matrices.tex:153, 196-197`)**:
for any sequence of finite fields `F n` with `n^2 / |F n| → 0`, the probability that a uniform
lower-triangular `(2, 1)`-block matrix of block dimension `n` over `F n` is totally full rank
converges to `1` as `n → ∞`. -/
theorem prob_isBlockTriangularTotallyFullRank_two_one_tendsto_one
    (F : ℕ → Type*) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (hRate : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 / (Fintype.card (F n) : ℝ))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n : ℕ ↦ blockProb (a := 2) (b := 1) (triangularPattern n) (Finset.mem_univ (0 : F n))
        {M | IsBlockTriangularTotallyFullRank M}) Filter.atTop (nhds 1) := by
  have hEvHalf : ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ n ∧ (n : ℝ) ^ 2 / (Fintype.card (F n) : ℝ) ≤ 1 / 2 :=
    (Filter.eventually_ge_atTop 1).and
      ((hRate.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le)
  have hLower : ∀ᶠ n : ℕ in Filter.atTop,
      1 - 2 * ((n : ℝ) ^ 2 / (Fintype.card (F n) : ℝ)) ≤
        blockProb (a := 2) (b := 1) (triangularPattern n) (Finset.mem_univ (0 : F n))
          {M | IsBlockTriangularTotallyFullRank M} := by
    filter_upwards [hEvHalf] with n ⟨hn1, hrLe⟩
    let q : ℝ := (Fintype.card (F n) : ℝ); have hqPos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
    have hBound : blockProb (a := 2) (b := 1) (triangularPattern n) (Finset.mem_univ (0 : F n))
        {M | ¬ IsBlockTriangularTotallyFullRank M} ≤ 2 * ((n : ℝ) ^ 2 / q) :=
      (blockProb_not_totallyFullRank_succ_subset_lt_sum (t := 1) hn1 le_rfl
        (Finset.mem_univ (0 : F n))
        (by rw [Finset.card_univ]; exact Fintype.one_lt_card)).le.trans <| by
          simpa [q, Finset.card_univ] using (sum_choose_sq_mul_zpow_le hqPos hrLe).trans
            (mul_le_of_le_one_right (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) hqPos.le))
              (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]))
    have hCompl := blockProb_compl (a := 2) (b := 1) (triangularPattern n)
      (Finset.mem_univ (0 : F n)) {M | IsBlockTriangularTotallyFullRank M}
    change blockProb (a := 2) (b := 1) (triangularPattern n) (Finset.mem_univ (0 : F n))
      {M | ¬ IsBlockTriangularTotallyFullRank M} = _ at hCompl; linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
    simpa using (tendsto_const_nhds.sub (hRate.const_mul 2) :
      Filter.Tendsto (fun n : ℕ ↦ 1 - 2 * ((n : ℝ) ^ 2 / (Fintype.card (F n) : ℝ)))
        Filter.atTop (nhds (1 - 2 * 0)))) tendsto_const_nhds hLower
    (Filter.Eventually.of_forall fun n ↦ blockProb_le_one _ _ _)

end Papers.arxiv_2012_03013
