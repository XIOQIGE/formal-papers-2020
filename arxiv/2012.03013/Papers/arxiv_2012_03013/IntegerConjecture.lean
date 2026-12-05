module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pavel Pudlák, "On matrices potentially useful for tree codes", arXiv:2012.03013 (v1),
https://arxiv.org/abs/2012.03013v1. Original paper copyright (c) 2020 the author(s), licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.InformationTheory.Coding.SeparableCode.EntropyBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2012_03013.Patterns

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Pudlák's Random Integer Matrix Conjecture and Proposition 5

This module formalizes Section 5 (`matrices.tex`, lines 261–301) of
Pavel Pudlák, *"On matrices potentially useful for tree codes"* (`arXiv:2012.03013v1`), under
standard Lean axioms:

* The uniform probability distribution `uniformIntPatternPMF P m` on `n × n` integer matrices
  consistent with an `n × n` pattern `P` taking entries in `[-m, m]`, together with real-valued
  probabilities `intProb`, conditional probabilities `intCondProb`, positivity of the shifted
  submatrix nonsingularity event (`intProb_det_starSubpattern_ne_zero_pos`), and marginal
  preservation under submatrix extraction (`map_submatrix_uniformIntPatternPMF`,
  `intProb_submatrix_mem`, `intProb_submatrix_mem_strictMono`).
* `Papers.arxiv_2012_03013.PudlakRandomMatrixConjecture`: Pudlák's conditional singularity
  conjecture for irreducible left-bottom patterns over `[-m, m]`, and its specialization to
  minimal irreducible patterns (`intCondProb_minimalIrreduciblePattern_eq`).
* Proposition 5 (`exists_triangularTotallyNonsingular_int_of_conjecture`,
  `exists_int_triangular_admissible_det_ne_zero_of_conjecture`,
  `prob_triangularTotallyNonsingular_int_tendsto_one_of_conjecture`, and
  `prob_triangularTotallyNonsingular_int_pow_tendsto_one_of_conjecture`): assuming
  `PudlakRandomMatrixConjecture`, there exists `c` such that `n × n` triangular totally
  nonsingular integer matrices with entries in `[-n^c, n^c]` exist for all `n ≥ 1`, and for all
  sufficiently large `c` a random lower-triangular integer matrix with entries in `[-n^c, n^c]` is
  triangular totally nonsingular with probability tending to `1` as `n → ∞`.

## Source correspondence

Compiled source `matrices.tex` (`arXiv:2012.03013v1`):
* Section 5 (`L268-L276`): `PudlakRandomMatrixConjecture` and
  `intCondProb_minimalIrreduciblePattern_eq`.
* Section 5 (`L284-L301`): Proposition 5 conditional existence and asymptotic probability (`prob_*`,
  `exists_triangularTotallyNonsingular_int_of_conjecture`).

## Formalization Notes

None (the pattern irreducibility boundary notes at `L266, L292` are covered in
`Papers/arxiv_2012_03013/Patterns.lean` and `Papers/arxiv_2012_03013/Errata.lean`).
-/

public section

namespace Papers.arxiv_2012_03013

open PaperLib

/-! ### Integer Box and Consistent Matrix Finset -/

/-- The symmetric integer interval `[-m, m]` as a `Finset ℤ`. -/
def intBox (m : ℕ) : Finset ℤ := Finset.Icc (-(m : ℤ)) (m : ℤ)

/-- Definitional unfolding of `intBox`. -/
theorem intBox_def (m : ℕ) : intBox m = Finset.Icc (-(m : ℤ)) (m : ℤ) := by rfl

/-- Membership in `intBox m` holds iff `-m ≤ x ≤ m`. -/
@[simp]
theorem mem_intBox {m : ℕ} {x : ℤ} : x ∈ intBox m ↔ -(m : ℤ) ≤ x ∧ x ≤ (m : ℤ) := by
  rw [intBox_def, Finset.mem_Icc]

/-- Zero belongs to `intBox m` for every `m`. -/
theorem zero_mem_intBox (m : ℕ) : (0 : ℤ) ∈ intBox m := by
  simp [mem_intBox]

/-- `intBox m` is always nonempty. -/
theorem nonempty_intBox (m : ℕ) : (intBox m).Nonempty :=
  ⟨0, zero_mem_intBox m⟩

/-- `intBox m` has cardinality `2 * m + 1`. -/
@[simp]
theorem card_intBox (m : ℕ) : (intBox m).card = 2 * m + 1 := by
  rw [intBox_def, Int.card_Icc]
  omega

/-- Every element of `intBox m` has absolute value at most `m`. -/
theorem abs_le_of_mem_intBox {m : ℕ} {x : ℤ} (hx : x ∈ intBox m) : |x| ≤ (m : ℤ) :=
  abs_le.mpr (mem_intBox.mp hx)

/-- Every integer of absolute value at most `m` belongs to `intBox m`. -/
theorem mem_intBox_of_abs_le {m : ℕ} {x : ℤ} (hx : |x| ≤ (m : ℤ)) : x ∈ intBox m :=
  mem_intBox.mpr (abs_le.mp hx)

/-- For `1 ≤ m`, `1` belongs to `intBox m`. -/
theorem one_mem_intBox {m : ℕ} (hm : 1 ≤ m) : (1 : ℤ) ∈ intBox m := by
  simp only [mem_intBox]
  omega

/-- The finite set of `n × n` integer matrices consistent with `P` having entries in `[-m, m]`. -/
def consistentIntMatrices {n : ℕ} (P : Pattern n n) (m : ℕ) :
    Finset (Matrix (Fin n) (Fin n) ℤ) :=
  (Finset.univ : Finset (starPositions P → intBox m)).map
    ⟨fun f ↦ ((consistentFinsetEquiv P (intBox m) (zero_mem_intBox m)).symm f).1,
      fun _ _ h ↦
        (consistentFinsetEquiv P (intBox m) (zero_mem_intBox m)).symm.injective (Subtype.ext h)⟩

/-- Definitional unfolding of `consistentIntMatrices`. -/
theorem consistentIntMatrices_def {n : ℕ} (P : Pattern n n) (m : ℕ) :
    consistentIntMatrices P m =
      (Finset.univ : Finset (starPositions P → intBox m)).map
        ⟨fun f ↦ ((consistentFinsetEquiv P (intBox m) (zero_mem_intBox m)).symm f).1,
          fun _ _ h ↦
            (consistentFinsetEquiv P (intBox m) (zero_mem_intBox m)).symm.injective
              (Subtype.ext h)⟩ := by
  rfl

/-- Characterization of membership in `consistentIntMatrices P m`. -/
@[simp]
theorem mem_consistentIntMatrices {n : ℕ} {P : Pattern n n} {m : ℕ}
    {M : Matrix (Fin n) (Fin n) ℤ} :
    M ∈ consistentIntMatrices P m ↔ (∀ i j, M i j ∈ intBox m) ∧ IsConsistentWith M P := by
  rw [consistentIntMatrices_def, Finset.mem_map]
  constructor
  · rintro ⟨f, _, rfl⟩
    exact ((consistentFinsetEquiv P (intBox m) (zero_mem_intBox m)).symm f).2
  · intro hM
    refine ⟨consistentFinsetEquiv P (intBox m) (zero_mem_intBox m) ⟨M, hM⟩, Finset.mem_univ _, ?_⟩
    exact congrArg Subtype.val
      ((consistentFinsetEquiv P (intBox m) (zero_mem_intBox m)).symm_apply_apply ⟨M, hM⟩)

/-- The zero matrix belongs to `consistentIntMatrices P m`. -/
theorem zero_mem_consistentIntMatrices {n : ℕ} (P : Pattern n n) (m : ℕ) :
    (0 : Matrix (Fin n) (Fin n) ℤ) ∈ consistentIntMatrices P m :=
  mem_consistentIntMatrices.mpr
    ⟨fun _ _ ↦ zero_mem_intBox m, (isConsistentWith_def _ _).mpr fun _ _ _ ↦ rfl⟩

/-- `consistentIntMatrices P m` is nonempty. -/
theorem consistentIntMatrices_nonempty {n : ℕ} (P : Pattern n n) (m : ℕ) :
    (consistentIntMatrices P m).Nonempty :=
  ⟨0, zero_mem_consistentIntMatrices P m⟩

/-- Cardinality of `consistentIntMatrices P m` in terms of `(starPositions P).card`. -/
@[simp]
theorem card_consistentIntMatrices {n : ℕ} (P : Pattern n n) (m : ℕ) :
    (consistentIntMatrices P m).card = (2 * m + 1) ^ (starPositions P).card := by
  rw [consistentIntMatrices_def, Finset.card_map, Finset.card_univ, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_coe, card_intBox]

/-! ### Uniform Probability Model, Conditioning, and Marginals -/

/-- Uniform probability mass function on `consistentIntMatrices P m`. -/
noncomputable def uniformIntPatternPMF {n : ℕ} (P : Pattern n n) (m : ℕ) :
    PMF (Matrix (Fin n) (Fin n) ℤ) :=
  PMF.uniformOfFinset (consistentIntMatrices P m) (consistentIntMatrices_nonempty P m)

/-- Definitional unfolding of `uniformIntPatternPMF`. -/
theorem uniformIntPatternPMF_def {n : ℕ} (P : Pattern n n) (m : ℕ) :
    uniformIntPatternPMF P m =
      PMF.uniformOfFinset (consistentIntMatrices P m) (consistentIntMatrices_nonempty P m) := by
  rfl

/-- Pointwise evaluation of `uniformIntPatternPMF P m`. -/
@[simp]
theorem apply_uniformIntPatternPMF {n : ℕ} (P : Pattern n n) (m : ℕ)
    (M : Matrix (Fin n) (Fin n) ℤ) :
    uniformIntPatternPMF P m M =
      (consistentIntMatrices P m : Set (Matrix (Fin n) (Fin n) ℤ)).indicator
        (fun _ ↦ ((consistentIntMatrices P m).card : ENNReal)⁻¹) M := by
  rw [uniformIntPatternPMF_def, PaperLib.PMF.uniformOfFinset_def, PMF.ofFinset_apply]

/-- The support of `uniformIntPatternPMF P m` is `consistentIntMatrices P m`. -/
@[simp]
theorem uniformIntPatternPMF_support {n : ℕ} (P : Pattern n n) (m : ℕ) :
    (uniformIntPatternPMF P m).support =
      (consistentIntMatrices P m : Set (Matrix (Fin n) (Fin n) ℤ)) := by
  ext M
  rw [PMF.mem_support_iff, apply_uniformIntPatternPMF]
  by_cases hM : M ∈ consistentIntMatrices P m
  · have hMem : M ∈ (consistentIntMatrices P m : Set (Matrix (Fin n) (Fin n) ℤ)) :=
      Finset.mem_coe.mpr hM
    rw [Set.indicator_of_mem hMem]
    refine iff_of_true ?_ hMem
    intro hZero
    have hMul : ((consistentIntMatrices P m).card : ENNReal) *
        ((consistentIntMatrices P m).card : ENNReal)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel
        (Nat.cast_ne_zero.mpr (consistentIntMatrices_nonempty P m).card_ne_zero)
        (ENNReal.natCast_ne_top _)
    rw [hZero, mul_zero] at hMul
    exact zero_ne_one hMul
  · simp [hM]

/-- Real-valued probability of an event under `uniformIntPatternPMF P m`. -/
noncomputable def intProb {n : ℕ} (P : Pattern n n) (m : ℕ)
    (E : Set (Matrix (Fin n) (Fin n) ℤ)) : ℝ :=
  ((uniformIntPatternPMF P m).toOuterMeasure E).toReal

/-- Definitional unfolding of `intProb`. -/
theorem intProb_def {n : ℕ} (P : Pattern n n) (m : ℕ)
    (E : Set (Matrix (Fin n) (Fin n) ℤ)) :
    intProb P m E = ((uniformIntPatternPMF P m).toOuterMeasure E).toReal := by
  rfl

private lemma intProb_eq_card_filter_div {n : ℕ} (P : Pattern n n) (m : ℕ)
    (E : Set (Matrix (Fin n) (Fin n) ℤ)) [DecidablePred (· ∈ E)] :
    intProb P m E =
      (((consistentIntMatrices P m).filter (· ∈ E)).card : ℝ) /
        ((consistentIntMatrices P m).card : ℝ) := by
  rw [intProb_def, PMF.toOuterMeasure_apply]
  have hSum :
      (∑' M : Matrix (Fin n) (Fin n) ℤ, E.indicator (uniformIntPatternPMF P m) M) =
        ∑ M ∈ consistentIntMatrices P m, E.indicator (uniformIntPatternPMF P m) M := by
    refine tsum_eq_sum fun M hM ↦ ?_
    simp [Set.indicator_apply, hM]
  rw [hSum]
  have hFin :
      (∑ M ∈ consistentIntMatrices P m, E.indicator (uniformIntPatternPMF P m) M) =
        (((consistentIntMatrices P m).filter (· ∈ E)).card : ENNReal) *
          ((consistentIntMatrices P m).card : ENNReal)⁻¹ := by
    calc
      (∑ M ∈ consistentIntMatrices P m, E.indicator (uniformIntPatternPMF P m) M)
          = ∑ M ∈ consistentIntMatrices P m,
              if M ∈ E then ((consistentIntMatrices P m).card : ENNReal)⁻¹ else 0 := by
            refine Finset.sum_congr rfl fun M hM ↦ ?_
            by_cases hME : M ∈ E <;> simp [hME, hM]
      _ = (((consistentIntMatrices P m).filter (· ∈ E)).card : ENNReal) *
            ((consistentIntMatrices P m).card : ENNReal)⁻¹ := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hFin, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Nonnegativity of `intProb`. -/
theorem intProb_nonneg {n : ℕ} (P : Pattern n n) (m : ℕ)
    (E : Set (Matrix (Fin n) (Fin n) ℤ)) :
    0 ≤ intProb P m E := by
  rw [intProb_def]
  exact ENNReal.toReal_nonneg

/-- Upper bound `intProb P m E ≤ 1`. -/
theorem intProb_le_one {n : ℕ} (P : Pattern n n) (m : ℕ)
    (E : Set (Matrix (Fin n) (Fin n) ℤ)) :
    intProb P m E ≤ 1 := by
  classical
  rw [intProb_eq_card_filter_div]
  have hPos : (0 : ℝ) < ((consistentIntMatrices P m).card : ℝ) :=
    Nat.cast_pos.mpr (consistentIntMatrices_nonempty P m).card_pos
  rw [div_le_one hPos]
  exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

/-- Monotonicity of `intProb`. -/
theorem intProb_mono {n : ℕ} (P : Pattern n n) (m : ℕ)
    {A B : Set (Matrix (Fin n) (Fin n) ℤ)} (hAB : A ⊆ B) :
    intProb P m A ≤ intProb P m B := by
  classical
  rw [intProb_eq_card_filter_div, intProb_eq_card_filter_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (Finset.card_le_card fun M hM ↦ ?_)
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hM).1, hAB (Finset.mem_filter.mp hM).2⟩

/-- Two events agreeing on `consistentIntMatrices P m` have the same probability. -/
theorem intProb_congr_consistent {n : ℕ} (P : Pattern n n) (m : ℕ)
    {A B : Set (Matrix (Fin n) (Fin n) ℤ)}
    (hAB : ∀ M ∈ consistentIntMatrices P m, M ∈ A ↔ M ∈ B) :
    intProb P m A = intProb P m B := by
  classical
  rw [intProb_eq_card_filter_div, intProb_eq_card_filter_div]
  have hFilt :
      (consistentIntMatrices P m).filter (· ∈ A) =
        (consistentIntMatrices P m).filter (· ∈ B) := by
    ext M
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hM, hMA⟩ ↦ ⟨hM, (hAB M hM).mp hMA⟩,
      fun ⟨hM, hMB⟩ ↦ ⟨hM, (hAB M hM).mpr hMB⟩⟩
  rw [hFilt]

/-- The empty event has probability `0`. -/
@[simp]
theorem intProb_empty {n : ℕ} (P : Pattern n n) (m : ℕ) :
    intProb P m ∅ = 0 := by
  simp [intProb_def]

/-- The full space has probability `1`. -/
@[simp]
theorem intProb_univ {n : ℕ} (P : Pattern n n) (m : ℕ) :
    intProb P m Set.univ = 1 := by
  classical
  rw [intProb_eq_card_filter_div]
  have hEq : (consistentIntMatrices P m).filter (· ∈ (Set.univ : Set _)) =
      consistentIntMatrices P m :=
    Finset.filter_true_of_mem fun _ _ ↦ Set.mem_univ _
  rw [hEq]
  exact div_self (ne_of_gt (Nat.cast_pos.mpr (consistentIntMatrices_nonempty P m).card_pos))

/-- Complement rule `intProb P m Eᶜ = 1 - intProb P m E`. -/
theorem intProb_compl {n : ℕ} (P : Pattern n n) (m : ℕ)
    (E : Set (Matrix (Fin n) (Fin n) ℤ)) :
    intProb P m Eᶜ = 1 - intProb P m E := by
  classical
  rw [intProb_eq_card_filter_div, intProb_eq_card_filter_div]
  have hFiltEq :
      (consistentIntMatrices P m).filter (· ∈ Eᶜ) =
        (consistentIntMatrices P m).filter (fun M ↦ ¬ M ∈ E) := by
    ext M
    simp
  rw [hFiltEq]
  have hCard :
      ((consistentIntMatrices P m).filter (· ∈ E)).card +
        ((consistentIntMatrices P m).filter (fun M ↦ ¬ M ∈ E)).card =
        (consistentIntMatrices P m).card :=
    Finset.card_filter_add_card_filter_not (p := (· ∈ E))
  have hPos : ((consistentIntMatrices P m).card : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (consistentIntMatrices_nonempty P m).card_pos)
  have hReal :
      (((consistentIntMatrices P m).filter (· ∈ E)).card : ℝ) +
        (((consistentIntMatrices P m).filter (fun M ↦ ¬ M ∈ E)).card : ℝ) =
        ((consistentIntMatrices P m).card : ℝ) := by
    exact_mod_cast hCard
  rw [eq_sub_iff_add_eq, ← add_div, add_comm, hReal, div_self hPos]

/-- An event has strictly positive probability iff it contains a matrix in
`consistentIntMatrices P m`. -/
theorem pos_intProb_iff_exists_mem {n : ℕ} (P : Pattern n n) (m : ℕ)
    (E : Set (Matrix (Fin n) (Fin n) ℤ)) :
    0 < intProb P m E ↔ ∃ M ∈ consistentIntMatrices P m, M ∈ E := by
  classical
  rw [intProb_eq_card_filter_div]
  have hPos : (0 : ℝ) < ((consistentIntMatrices P m).card : ℝ) :=
    Nat.cast_pos.mpr (consistentIntMatrices_nonempty P m).card_pos
  rw [div_pos_iff_of_pos_right hPos, Nat.cast_pos, Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter]

/-- Finite union bound for `intProb` over a `Finset` index set. -/
theorem intProb_biUnion_le {n : ℕ} (P : Pattern n n) (m : ℕ) {ι : Type*} (s : Finset ι)
    (E : ι → Set (Matrix (Fin n) (Fin n) ℤ)) :
    intProb P m (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, intProb P m (E i) := by
  classical
  simp_rw [intProb_eq_card_filter_div]
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hSub :
      ((consistentIntMatrices P m).filter (· ∈ ⋃ i ∈ s, E i)) ⊆
        s.biUnion fun i ↦ (consistentIntMatrices P m).filter (· ∈ E i) := by
    intro M hM
    simp only [Finset.mem_filter, Set.mem_iUnion, exists_prop, Finset.mem_biUnion] at hM ⊢
    rcases hM with ⟨hMCons, i, his, hME⟩
    exact ⟨i, his, hMCons, hME⟩
  have hCard :
      ((consistentIntMatrices P m).filter (· ∈ ⋃ i ∈ s, E i)).card ≤
        ∑ i ∈ s, ((consistentIntMatrices P m).filter (· ∈ E i)).card :=
    (Finset.card_le_card hSub).trans Finset.card_biUnion_le
  exact_mod_cast hCard

/-- Binary union bound `intProb P m (A ∪ B) ≤ intProb P m A + intProb P m B`. -/
theorem intProb_union_le {n : ℕ} (P : Pattern n n) (m : ℕ)
    (A B : Set (Matrix (Fin n) (Fin n) ℤ)) :
    intProb P m (A ∪ B) ≤ intProb P m A + intProb P m B := by
  classical
  rw [intProb_eq_card_filter_div, intProb_eq_card_filter_div, intProb_eq_card_filter_div,
    ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hSub :
      (consistentIntMatrices P m).filter (· ∈ A ∪ B) ⊆
        (consistentIntMatrices P m).filter (· ∈ A) ∪
          (consistentIntMatrices P m).filter (· ∈ B) := by
    intro M hM
    simp only [Finset.mem_filter, Set.mem_union, Finset.mem_union] at hM ⊢
    rcases hM with ⟨hMCons, hMA | hMB⟩
    · exact Or.inl ⟨hMCons, hMA⟩
    · exact Or.inr ⟨hMCons, hMB⟩
  have hCard :
      ((consistentIntMatrices P m).filter (· ∈ A ∪ B)).card ≤
        ((consistentIntMatrices P m).filter (· ∈ A)).card +
          ((consistentIntMatrices P m).filter (· ∈ B)).card :=
    (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
  exact_mod_cast hCard

/-- Conditional probability `ℙ[A | B]` under `uniformIntPatternPMF P m`. -/
noncomputable def intCondProb {n : ℕ} (P : Pattern n n) (m : ℕ)
    (A B : Set (Matrix (Fin n) (Fin n) ℤ)) : ℝ :=
  intProb P m (A ∩ B) / intProb P m B

/-- Definitional unfolding of `intCondProb`. -/
theorem intCondProb_def {n : ℕ} (P : Pattern n n) (m : ℕ)
    (A B : Set (Matrix (Fin n) (Fin n) ℤ)) :
    intCondProb P m A B = intProb P m (A ∩ B) / intProb P m B := by
  rfl

/-- Nonnegativity of `intCondProb`. -/
theorem intCondProb_nonneg {n : ℕ} (P : Pattern n n) (m : ℕ)
    (A B : Set (Matrix (Fin n) (Fin n) ℤ)) :
    0 ≤ intCondProb P m A B := by
  rw [intCondProb_def]
  exact div_nonneg (intProb_nonneg P m _) (intProb_nonneg P m _)

/-- Joint probability is bounded above by conditional probability: `ℙ[A ∩ B] ≤ ℙ[A | B]`. -/
theorem intProb_inter_le_intCondProb {n : ℕ} (P : Pattern n n) (m : ℕ)
    (A B : Set (Matrix (Fin n) (Fin n) ℤ)) :
    intProb P m (A ∩ B) ≤ intCondProb P m A B := by
  rw [intCondProb_def]
  by_cases hB : intProb P m B = 0
  · have hLe : intProb P m (A ∩ B) ≤ intProb P m B :=
      intProb_mono P m Set.inter_subset_right
    have hEq : intProb P m (A ∩ B) = 0 :=
      le_antisymm (hLe.trans_eq hB) (intProb_nonneg P m _)
    simp [hB, hEq]
  · have hBPos : 0 < intProb P m B :=
      lt_of_le_of_ne (intProb_nonneg P m B) (Ne.symm hB)
    rw [le_div_iff₀ hBPos]
    exact mul_le_of_le_one_right (intProb_nonneg P m _) (intProb_le_one P m B)

private lemma card_fiber_submatrix_eq {n k : ℕ} (P : Pattern n n) (m : ℕ)
    (rows cols : Fin k → Fin n) (hrows : Function.Injective rows)
    (hcols : Function.Injective cols)
    {N : Matrix (Fin k) (Fin k) ℤ}
    (hN : N ∈ consistentIntMatrices (P.submatrix rows cols) m) :
    ((consistentIntMatrices P m).filter fun M ↦ M.submatrix rows cols = N).card =
      (2 * m + 1) ^ ((starPositions P).card - (starPositions (P.submatrix rows cols)).card) := by
  classical
  have hNProp := mem_consistentIntMatrices.mp hN
  let φ : Fin k × Fin k ↪ Fin n × Fin n :=
    ⟨fun p ↦ (rows p.1, cols p.2), fun p q hpq ↦
      Prod.ext (hrows (congrArg Prod.fst hpq)) (hcols (congrArg Prod.snd hpq))⟩
  let S := starPositions P
  let S' := starPositions (P.submatrix rows cols)
  let T : Finset (Fin n × Fin n) := S \ S'.map φ
  have hSub : S'.map φ ⊆ S := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨p, hp, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
  have hTCard : T.card = S.card - S'.card := by
    rw [Finset.card_sdiff_of_subset hSub, Finset.card_map]
  let fiber := (consistentIntMatrices P m).filter fun M ↦ M.submatrix rows cols = N
  let eqv : fiber ≃ (T → intBox m) :=
    { toFun := fun M x ↦
        ⟨M.1 x.1.1 x.1.2,
          (mem_consistentIntMatrices.mp (Finset.mem_filter.mp M.2).1).1 x.1.1 x.1.2⟩
      invFun := fun g ↦
        ⟨Matrix.of fun i j ↦
          if h : (i, j) ∈ T then (g ⟨(i, j), h⟩).1
          else if hrc : (∃ a, rows a = i) ∧ (∃ b, cols b = j) then
            N hrc.1.choose hrc.2.choose
          else 0,
          by
            refine Finset.mem_filter.mpr ⟨mem_consistentIntMatrices.mpr ⟨?_, ?_⟩, ?_⟩
            · intro i j
              dsimp only [Matrix.of_apply]
              split_ifs
              · exact (g _).2
              · exact hNProp.1 _ _
              · exact zero_mem_intBox m
            · rw [isConsistentWith_def]
              intro i j hij
              dsimp only [Matrix.of_apply]
              split_ifs with hT hrc
              · have hStar : P i j = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hT).1).2
                exact absurd (hij.symm.trans hStar) Bool.false_ne_true
              · have hPat : (P.submatrix rows cols) hrc.1.choose hrc.2.choose = false := by
                  simpa [Matrix.submatrix_apply, hrc.1.choose_spec, hrc.2.choose_spec] using hij
                exact (isConsistentWith_def _ _).mp hNProp.2 _ _ hPat
              · rfl
            · ext a b
              dsimp only [Matrix.submatrix_apply, Matrix.of_apply]
              have hNotT : (rows a, cols b) ∉ T := by
                intro hMem
                rcases Finset.mem_sdiff.mp hMem with ⟨hInS, hNotMap⟩
                have hStar : (P.submatrix rows cols) a b = true :=
                  (Finset.mem_filter.mp hInS).2
                have hInS' : (a, b) ∈ S' :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hStar⟩
                exact hNotMap (Finset.mem_map.mpr ⟨(a, b), hInS', rfl⟩)
              have hrc : (∃ a', rows a' = rows a) ∧ (∃ b', cols b' = cols b) :=
                ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
              split_ifs
              rw [hrows hrc.1.choose_spec, hcols hrc.2.choose_spec]⟩
      left_inv := fun M ↦ by
        ext i j
        have hMF := Finset.mem_filter.mp M.2
        have hMCons := mem_consistentIntMatrices.mp hMF.1
        dsimp only [Matrix.of_apply]
        split_ifs with hT hrc
        · rfl
        · have ha :
              M.1 (rows hrc.1.choose) (cols hrc.2.choose) =
                N hrc.1.choose hrc.2.choose := by
            have := congrFun (congrFun hMF.2 hrc.1.choose) hrc.2.choose
            simpa [Matrix.submatrix_apply] using this
          rw [hrc.1.choose_spec, hrc.2.choose_spec] at ha
          exact ha.symm
        · have hNotS : (i, j) ∉ S := by
            intro hInS
            by_cases hInMap : (i, j) ∈ S'.map φ
            · rcases Finset.mem_map.mp hInMap with ⟨p, _, hp⟩
              exact hrc ⟨⟨p.1, congrArg Prod.fst hp⟩, ⟨p.2, congrArg Prod.snd hp⟩⟩
            · exact hT (Finset.mem_sdiff.mpr ⟨hInS, hInMap⟩)
          have hPatFalse : P i j = false := by
            refine Bool.eq_false_iff.mpr fun hTrue ↦ hNotS ?_
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTrue⟩
          exact ((isConsistentWith_def _ _).mp hMCons.2 i j hPatFalse).symm
      right_inv := fun g ↦ by
        ext x
        dsimp only [Matrix.of_apply]
        have hxMem : (x.1.1, x.1.2) ∈ T := by simpa only [Prod.mk.eta] using x.2
        split_ifs
        congr 1 }
  rw [← Fintype.card_coe fiber, Fintype.card_congr eqv, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_coe, card_intBox, hTCard]

/-- Marginal preservation of `uniformIntPatternPMF` under extracting a square submatrix along
injective row and column index maps. -/
theorem map_submatrix_uniformIntPatternPMF {n k : ℕ} (P : Pattern n n) (m : ℕ)
    (rows cols : Fin k → Fin n) (hrows : Function.Injective rows)
    (hcols : Function.Injective cols) :
    (uniformIntPatternPMF P m).map (fun M ↦ M.submatrix rows cols) =
      uniformIntPatternPMF (P.submatrix rows cols) m := by
  classical
  ext N
  rw [PMF.map_apply, tsum_eq_sum (s := consistentIntMatrices P m) fun M hM ↦ by
    simp [hM, apply_uniformIntPatternPMF]]
  by_cases hN : N ∈ consistentIntMatrices (P.submatrix rows cols) m
  · trans (∑ M ∈ consistentIntMatrices P m,
        if M.submatrix rows cols = N then ((consistentIntMatrices P m).card : ENNReal)⁻¹ else 0)
    · refine Finset.sum_congr rfl fun M hM ↦ ?_
      by_cases hEq : M.submatrix rows cols = N
      · subst hEq
        simp [hM, apply_uniformIntPatternPMF]
      · have hEq' : N ≠ M.submatrix rows cols := fun h ↦ hEq h.symm
        simp [hEq, hEq']
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        card_fiber_submatrix_eq P m rows cols hrows hcols hN,
        apply_uniformIntPatternPMF, Set.indicator_of_mem hN,
        card_consistentIntMatrices, card_consistentIntMatrices]
      have hSubCard :
          (starPositions (P.submatrix rows cols)).card ≤ (starPositions P).card := by
        let φ : Fin k × Fin k ↪ Fin n × Fin n :=
          ⟨fun p ↦ (rows p.1, cols p.2), fun p q hpq ↦
            Prod.ext (hrows (congrArg Prod.fst hpq)) (hcols (congrArg Prod.snd hpq))⟩
        rw [← Finset.card_map φ]
        refine Finset.card_le_card fun x hx ↦ ?_
        rcases Finset.mem_map.mp hx with ⟨p, hp, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      let cS' : ENNReal :=
        (((2 * m + 1) ^ (starPositions (P.submatrix rows cols)).card : ℕ) : ENNReal)
      let cDiff : ENNReal :=
        (((2 * m + 1) ^
          ((starPositions P).card - (starPositions (P.submatrix rows cols)).card) : ℕ) : ENNReal)
      have hcS'Ne : cS' ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      have hcS'Top : cS' ≠ ⊤ := ENNReal.natCast_ne_top _
      have hcDiffNe : cDiff ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      have hcDiffTop : cDiff ≠ ⊤ := ENNReal.natCast_ne_top _
      have hPowSplit :
          (((2 * m + 1) ^ (starPositions P).card : ℕ) : ENNReal) = cS' * cDiff := by
        dsimp only [cS', cDiff]
        norm_cast
        rw [← pow_add, Nat.add_sub_of_le hSubCard]
      change cDiff * (((2 * m + 1) ^ (starPositions P).card : ℕ) : ENNReal)⁻¹ = cS'⁻¹
      rw [hPowSplit, ENNReal.mul_inv (Or.inl hcS'Ne) (Or.inl hcS'Top)]
      calc
        cDiff * (cS'⁻¹ * cDiff⁻¹) = (cDiff * cDiff⁻¹) * cS'⁻¹ := by ring
        _ = cS'⁻¹ := by rw [ENNReal.mul_inv_cancel hcDiffNe hcDiffTop, one_mul]
  · rw [apply_uniformIntPatternPMF, Set.indicator_of_notMem hN]
    refine Finset.sum_eq_zero fun M hM ↦ ?_
    split_ifs with hEq
    · have hSubM : M.submatrix rows cols ∈ consistentIntMatrices (P.submatrix rows cols) m :=
        mem_consistentIntMatrices.mpr
          ⟨fun a b ↦ (mem_consistentIntMatrices.mp hM).1 (rows a) (cols b),
            (mem_consistentIntMatrices.mp hM).2.submatrix rows cols⟩
      exact absurd (hEq ▸ hSubM) hN
    · rfl

/-- Marginal preservation of `intProb` under submatrix extraction along injective index maps. -/
theorem intProb_submatrix_mem {n k : ℕ} (P : Pattern n n) (m : ℕ)
    (rows cols : Fin k → Fin n) (hrows : Function.Injective rows)
    (hcols : Function.Injective cols) (E : Set (Matrix (Fin k) (Fin k) ℤ)) :
    intProb P m {M | M.submatrix rows cols ∈ E} = intProb (P.submatrix rows cols) m E := by
  rw [intProb_def, intProb_def, ← map_submatrix_uniformIntPatternPMF P m rows cols hrows hcols,
    PMF.toOuterMeasure_map_apply]
  rfl

/-- Marginal preservation of `intProb` under submatrix extraction along `StrictMono` index
maps. -/
theorem intProb_submatrix_mem_strictMono {n k : ℕ} (P : Pattern n n) (m : ℕ)
    {rows cols : Fin k → Fin n} (hrows : StrictMono rows) (hcols : StrictMono cols)
    (E : Set (Matrix (Fin k) (Fin k) ℤ)) :
    intProb P m {M | M.submatrix rows cols ∈ E} = intProb (P.submatrix rows cols) m E :=
  intProb_submatrix_mem P m rows cols hrows.injective hcols.injective E

/-- At any `*`-coordinate `(i, j)` of `P`, a uniform matrix in `consistentIntMatrices P m`
vanishes at `(i, j)` with probability `1 / (2 * m + 1)`. -/
theorem intProb_entry_eq_zero {n : ℕ} (P : Pattern n n) (m : ℕ) {i j : Fin n}
    (hStar : P i j = true) :
    intProb P m {M | M i j = 0} = 1 / (2 * (m : ℝ) + 1) := by
  classical
  let rows : Fin 1 → Fin n := fun _ ↦ i
  let cols : Fin 1 → Fin n := fun _ ↦ j
  have hSub :
      intProb P m {M | M i j = 0} =
        intProb (P.submatrix rows cols) m {N | N 0 0 = 0} :=
    intProb_submatrix_mem P m rows cols
      (fun a b _ ↦ Subsingleton.elim a b) (fun a b _ ↦ Subsingleton.elim a b)
      {N | N 0 0 = 0}
  rw [hSub]
  have hPat : P.submatrix rows cols = allStarPattern 1 1 := by
    ext a b
    simp [rows, cols, hStar]
  rw [hPat, intProb_eq_card_filter_div]
  have hFilter :
      ((consistentIntMatrices (allStarPattern 1 1) m).filter (· ∈ {N | N 0 0 = 0})) = {0} := by
    ext N
    simp only [Finset.mem_filter, Set.mem_ofPred_eq, Finset.mem_singleton,
      mem_consistentIntMatrices]
    constructor
    · rintro ⟨_, h0⟩
      ext a b
      rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
      exact h0
    · rintro rfl
      exact ⟨⟨fun _ _ ↦ zero_mem_intBox m, isConsistentWith_allStarPattern 0⟩, rfl⟩
  have hStarCard : (starPositions (allStarPattern 1 1)).card = 1 := by
    have : starPositions (allStarPattern 1 1) = Finset.univ := by
      ext x
      simp
    rw [this, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [hFilter, Finset.card_singleton, card_consistentIntMatrices, hStarCard, pow_one]
  push_cast
  rfl

/-- For `1 ≤ m` and any pattern `P` whose shifted subpattern `starSubpattern P` is admissible (in
particular, any irreducible `P`), the conditioning event `det M[0..n-2 | 1..n-1] ≠ 0` has strictly
positive probability. -/
theorem intProb_det_starSubpattern_ne_zero_pos {n m : ℕ} (hm : 1 ≤ m) {P : Pattern n n}
    (hAdm : IsAdmissible (starSubpattern P)) :
    0 < intProb P m
      {M | (M.submatrix (fun i : Fin (n - 1) ↦ ⟨i.1, by omega⟩)
        (fun j : Fin (n - 1) ↦ ⟨j.1 + 1, by omega⟩)).det ≠ 0} := by
  rw [pos_intProb_iff_exists_mem]
  let M₀ : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j ↦ if i.1 + 1 = j.1 then 1 else 0
  refine ⟨M₀, mem_consistentIntMatrices.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i j
    dsimp only [M₀, Matrix.of_apply]
    split_ifs
    · exact one_mem_intBox hm
    · exact zero_mem_intBox m
  · rw [isConsistentWith_def]
    intro i j hij
    dsimp only [M₀, Matrix.of_apply]
    split_ifs with hEq
    · have hiLt : i.1 < n - 1 := by omega
      have hStar : P ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = true :=
        hAdm.diag ⟨i.1, hiLt⟩
      have hIdx1 : (⟨i.1, by omega⟩ : Fin n) = i := Fin.ext rfl
      have hIdx2 : (⟨i.1 + 1, by omega⟩ : Fin n) = j := Fin.ext hEq
      rw [hIdx1, hIdx2, hij] at hStar
      exact absurd hStar Bool.false_ne_true
    · rfl
  · have hSub :
        M₀.submatrix (fun i : Fin (n - 1) ↦ ⟨i.1, by omega⟩)
          (fun j : Fin (n - 1) ↦ ⟨j.1 + 1, by omega⟩) = 1 := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.of_apply, M₀, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hValNe : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    rw [Set.mem_ofPred_eq, hSub, Matrix.det_one]
    exact one_ne_zero

/-! ### Pudlák's Section 5 Conjecture -/

/-- **Pudlák's Random Integer Matrix Conjecture**: there exist constants `ε > 0` and `c` such that
for every `n ≥ 1`, every `m ≥ max 1 (n ^ c)`, and every `n × n` irreducible lb-pattern `P`, a
uniform random matrix `M` consistent with `P` having entries in `[-m, m]` satisfies
`ℙ[M.det = 0 | (M[0..n-2 | 1..n-1]).det ≠ 0] < m ^ (-ε * n)`. -/
def PudlakRandomMatrixConjecture : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ,
    ∀ (n : ℕ), 1 ≤ n → ∀ (m : ℕ), 1 ≤ m → (n : ℝ) ^ c ≤ (m : ℝ) →
      ∀ (P : Pattern n n), IsIrreducible P →
        intCondProb P m {M | M.det = 0}
          {M | (M.submatrix (fun i : Fin (n - 1) ↦ ⟨i.1, by omega⟩)
            (fun j : Fin (n - 1) ↦ ⟨j.1 + 1, by omega⟩)).det ≠ 0} <
          (m : ℝ) ^ (-ε * (n : ℝ))

/-- Propositional unfolding of `PudlakRandomMatrixConjecture`. -/
theorem pudlakRandomMatrixConjecture_def :
    PudlakRandomMatrixConjecture =
      (∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ,
        ∀ (n : ℕ), 1 ≤ n → ∀ (m : ℕ), 1 ≤ m → (n : ℝ) ^ c ≤ (m : ℝ) →
          ∀ (P : Pattern n n), IsIrreducible P →
            intCondProb P m {M | M.det = 0}
              {M | (M.submatrix (fun i : Fin (n - 1) ↦ ⟨i.1, by omega⟩)
                (fun j : Fin (n - 1) ↦ ⟨j.1 + 1, by omega⟩)).det ≠ 0} <
              (m : ℝ) ^ (-ε * (n : ℝ))) := by
  rfl

/-- Logical equivalence unfolding `PudlakRandomMatrixConjecture`. -/
@[simp]
theorem pudlakRandomMatrixConjecture_iff :
    PudlakRandomMatrixConjecture ↔
      ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ,
        ∀ (n : ℕ), 1 ≤ n → ∀ (m : ℕ), 1 ≤ m → (n : ℝ) ^ c ≤ (m : ℝ) →
          ∀ (P : Pattern n n), IsIrreducible P →
            intCondProb P m {M | M.det = 0}
              {M | (M.submatrix (fun i : Fin (n - 1) ↦ ⟨i.1, by omega⟩)
                (fun j : Fin (n - 1) ↦ ⟨j.1 + 1, by omega⟩)).det ≠ 0} <
              (m : ℝ) ^ (-ε * (n : ℝ)) := by
  rw [pudlakRandomMatrixConjecture_def]

/-- For the minimal irreducible pattern, the conditioning event in `PudlakRandomMatrixConjecture`
reduces to requiring all superdiagonal entries `M_{i, i+1}` to be nonzero. -/
theorem intCondProb_minimalIrreduciblePattern_eq (n m : ℕ) :
    intCondProb (minimalIrreduciblePattern n) m {M | M.det = 0}
      {M | (M.submatrix (fun i : Fin (n - 1) ↦ ⟨i.1, by omega⟩)
        (fun j : Fin (n - 1) ↦ ⟨j.1 + 1, by omega⟩)).det ≠ 0} =
      intCondProb (minimalIrreduciblePattern n) m {M | M.det = 0}
        {M | ∀ i : Fin (n - 1), M ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ ≠ 0} := by
  have hSub :
      ∀ (A : Set (Matrix (Fin n) (Fin n) ℤ)),
        intProb (minimalIrreduciblePattern n) m
          (A ∩ {M | (M.submatrix (fun i : Fin (n - 1) ↦ ⟨i.1, by omega⟩)
            (fun j : Fin (n - 1) ↦ ⟨j.1 + 1, by omega⟩)).det ≠ 0}) =
          intProb (minimalIrreduciblePattern n) m
            (A ∩ {M | ∀ i : Fin (n - 1), M ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ ≠ 0}) := by
    intro A
    refine intProb_congr_consistent (minimalIrreduciblePattern n) m fun M hM ↦ ?_
    have hMCons := (mem_consistentIntMatrices.mp hM).2
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact and_congr_right fun _ ↦ det_starSubpattern_minimalIrreducible_ne_zero_iff hMCons
  rw [intCondProb_def, intCondProb_def, hSub {M | M.det = 0}]
  have hDen := hSub Set.univ
  simp only [Set.univ_inter] at hDen
  rw [hDen]

/-! ### Conditional Existence and Asymptotic Probability -/

/-- Characterization of triangular total nonsingularity of `M.map (Int.cast : ℤ → ℚ)` directly
in terms of consistency with `triangularPattern n` and nonzero integer minors on admissible
subpatterns. -/
theorem isTriangularTotallyNonsingular_intCast_iff {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℤ) :
    IsTriangularTotallyNonsingular (M.map (Int.cast : ℤ → ℚ)) ↔
      IsConsistentWith M (triangularPattern n) ∧
        ∀ (k : ℕ) (r c : Fin k → Fin n), StrictMono r → StrictMono c →
          IsAdmissible ((triangularPattern n).submatrix r c) → (M.submatrix r c).det ≠ 0 := by
  rw [isTriangularTotallyNonsingular_iff_field]
  constructor
  · rintro ⟨hConsQ, hAdmQ⟩
    refine ⟨(isConsistentWith_def _ _).mpr fun i j hij ↦ ?_, fun k r c hr hc hAdm ↦ ?_⟩
    · have h0 := (isConsistentWith_def _ _).mp hConsQ i j hij
      simpa [Matrix.map_apply] using h0
    · have hDetQ := hAdmQ k r c hr hc hAdm
      have hSubMap :
          (M.map (Int.cast : ℤ → ℚ)).submatrix r c =
            (M.submatrix r c).map (fun x : ℤ ↦ (x : ℚ)) := rfl
      rw [hSubMap, ← Int.cast_det] at hDetQ
      exact_mod_cast hDetQ
  · rintro ⟨hCons, hAdm⟩
    refine ⟨(isConsistentWith_def _ _).mpr fun i j hij ↦ ?_, fun k r c hr hc hAdmSub ↦ ?_⟩
    · simp [(isConsistentWith_def _ _).mp hCons i j hij]
    · have hSubMap :
          (M.map (Int.cast : ℤ → ℚ)).submatrix r c =
            (M.submatrix r c).map (fun x : ℤ ↦ (x : ℚ)) := rfl
      rw [hSubMap, ← Int.cast_det]
      exact_mod_cast hAdm k r c hr hc hAdmSub

private lemma strictMono_eq_of_image_eq {n k : ℕ} {r₁ r₂ : Fin k → Fin n}
    (hr₁ : StrictMono r₁) (hr₂ : StrictMono r₂)
    (hIm : Finset.univ.image r₁ = Finset.univ.image r₂) :
    r₁ = r₂ := by
  classical
  by_contra hNe
  let s : Finset (Fin k) := Finset.univ.filter fun i ↦ r₁ i ≠ r₂ i
  have hs : s.Nonempty := by
    rw [Finset.filter_nonempty_iff]
    by_contra hAll
    push Not at hAll
    exact hNe (funext fun i ↦ hAll i (Finset.mem_univ i))
  let i : Fin k := s.min' hs
  have hiMem : i ∈ s := Finset.min'_mem s hs
  have hiNe : r₁ i ≠ r₂ i := (Finset.mem_filter.mp hiMem).2
  have hiMin : ∀ j : Fin k, j < i → r₁ j = r₂ j := by
    intro j hj
    by_contra hjNe
    have hjMem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjNe⟩
    exact absurd (lt_of_lt_of_le hj (Finset.min'_le s j hjMem)) (lt_irrefl j)
  rcases lt_trichotomy (r₁ i) (r₂ i) with hlt | heq | hgt
  · have hMem : r₁ i ∈ Finset.univ.image r₂ := by
      rw [← hIm]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rcases Finset.mem_image.mp hMem with ⟨j, _, hjEq⟩
    rcases lt_or_ge j i with hji | hij
    · have hEqJ : r₁ j = r₂ j := hiMin j hji
      have hInjEq : r₁ j = r₁ i := hEqJ.trans hjEq
      exact absurd (hr₁.injective hInjEq) (ne_of_lt hji)
    · have hMono : r₂ i ≤ r₂ j := hr₂.monotone hij
      rw [hjEq] at hMono
      exact absurd (lt_of_le_of_lt hMono hlt) (lt_irrefl _)
  · exact hiNe heq
  · have hMem : r₂ i ∈ Finset.univ.image r₁ := by
      rw [hIm]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rcases Finset.mem_image.mp hMem with ⟨j, _, hjEq⟩
    rcases lt_or_ge j i with hji | hij
    · have hEqJ : r₁ j = r₂ j := hiMin j hji
      have hInjEq : r₂ j = r₂ i := hEqJ.symm.trans hjEq
      exact absurd (hr₂.injective hInjEq) (ne_of_lt hji)
    · have hMono : r₁ i ≤ r₁ j := hr₁.monotone hij
      rw [hjEq] at hMono
      exact absurd (lt_of_le_of_lt hMono hgt) (lt_irrefl _)

private lemma card_strictMono_le_pow {n k : ℕ} :
    (Fintype.card {r : Fin k → Fin n // StrictMono r} : ℝ) ≤ (n : ℝ) ^ k := by
  classical
  let f : {r : Fin k → Fin n // StrictMono r} → (Finset.univ : Finset (Fin n)).powersetCard k :=
    fun r ↦ ⟨Finset.univ.image r.1, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by
        rw [Finset.card_image_of_injective _ r.2.injective, Finset.card_univ, Fintype.card_fin]⟩⟩
  have hfInj : Function.Injective f := by
    intro r₁ r₂ hEq
    exact Subtype.ext (strictMono_eq_of_image_eq r₁.2 r₂.2 (congrArg Subtype.val hEq))
  have hCardLe :
      Fintype.card {r : Fin k → Fin n // StrictMono r} ≤ Nat.choose n k := by
    calc
      Fintype.card {r : Fin k → Fin n // StrictMono r}
          ≤ Fintype.card ((Finset.univ : Finset (Fin n)).powersetCard k) :=
            Fintype.card_le_of_injective f hfInj
      _ = Nat.choose n k := by
          rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hChoose : Nat.choose n k ≤ n ^ k := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow n k)
  exact_mod_cast hCardLe.trans hChoose

private lemma not_totallyNonsingular_decomposition {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hCons : IsConsistentWith M (triangularPattern n))
    (hFail : ¬ (∀ (k : ℕ) (r c : Fin k → Fin n), StrictMono r → StrictMono c →
      IsAdmissible ((triangularPattern n).submatrix r c) → (M.submatrix r c).det ≠ 0)) :
    (∃ i j : Fin n, j.1 ≤ i.1 ∧ M i j = 0) ∨
      ∃ k ∈ Finset.Icc 2 n, ∃ r c : {f : Fin k → Fin n // StrictMono f},
        IsIrreducible ((triangularPattern n).submatrix r.1 c.1) ∧
          (M.submatrix r.1 c.1).det = 0 ∧
          ((M.submatrix r.1 c.1).submatrix
            (fun i : Fin (k - 1) ↦ ⟨i.1, by omega⟩)
            (fun j : Fin (k - 1) ↦ ⟨j.1 + 1, by omega⟩)).det ≠ 0 := by
  classical
  rw [forall_admissible_det_ne_zero_iff_forall_irreducible hCons] at hFail
  have hEx :
      ∃ k : ℕ, ∃ r c : Fin k → Fin n, StrictMono r ∧ StrictMono c ∧
        IsIrreducible ((triangularPattern n).submatrix r c) ∧ (M.submatrix r c).det = 0 := by
    push Not at hFail
    exact hFail
  let k₀ : ℕ := Nat.find hEx
  obtain ⟨r₀, c₀, hr₀, hc₀, hIrr₀, hDet₀⟩ := Nat.find_spec hEx
  have hk0NeZero : k₀ ≠ 0 := by
    intro hk0
    have hDet1 : (M.submatrix r₀ c₀).det = 1 := by
      have : ∀ (A : Matrix (Fin k₀) (Fin k₀) ℤ), A.det = 1 := by
        rw [hk0]
        intro A
        exact Matrix.det_isEmpty
      exact this (M.submatrix r₀ c₀)
    rw [hDet1] at hDet₀
    exact one_ne_zero hDet₀
  have hk0Ge1 : 1 ≤ k₀ := Nat.pos_of_ne_zero hk0NeZero
  have hk0LeN : k₀ ≤ n := by
    have hCard := Fintype.card_le_of_injective r₀ hr₀.injective
    simpa only [Fintype.card_fin] using hCard
  rcases eq_or_lt_of_le hk0Ge1 with hk1 | hk2
  · left
    let e : Fin k₀ ≃ Fin 1 := finCongr hk1.symm
    refine ⟨r₀ (e.symm 0), c₀ (e.symm 0), ?_, ?_⟩
    · have hAdm₀ : IsAdmissible ((triangularPattern n).submatrix r₀ c₀) :=
        ((isIrreducible_def _).mp hIrr₀).1
      have hDiag : ((triangularPattern n).submatrix r₀ c₀) (e.symm 0) (e.symm 0) = true :=
        hAdm₀.diag (e.symm 0)
      simpa using hDiag
    · rw [← Matrix.det_reindex_self e, Matrix.det_fin_one] at hDet₀
      simpa [e] using hDet₀
  · right
    refine ⟨k₀, Finset.mem_Icc.mpr ⟨hk2, hk0LeN⟩, ⟨r₀, hr₀⟩, ⟨c₀, hc₀⟩, hIrr₀, hDet₀, ?_⟩
    have hAdmStar : IsAdmissible (starSubpattern ((triangularPattern n).submatrix r₀ c₀)) :=
      isAdmissible_starSubpattern hIrr₀
    obtain ⟨blocks, hDec⟩ := exists_irreducibleDecomposition hAdmStar
    have hConsStar :
        IsConsistentWith
          ((M.submatrix r₀ c₀).submatrix
            (fun i : Fin (k₀ - 1) ↦ ⟨i.1, by omega⟩)
            (fun j : Fin (k₀ - 1) ↦ ⟨j.1 + 1, by omega⟩))
          (starSubpattern ((triangularPattern n).submatrix r₀ c₀)) :=
      (hCons.submatrix r₀ c₀).submatrix _ _
    rw [det_ne_zero_iff_of_isIrreducibleDecomposition hDec hConsStar]
    intro b hb
    have hbBound := b.bound
    have hbPos := b.pos_len
    have hbLt : b.len < k₀ := by omega
    let r₁ : Fin b.len → Fin n := fun i ↦ r₀ ⟨b.start + i.1, by omega⟩
    let c₁ : Fin b.len → Fin n := fun j ↦ c₀ ⟨b.start + j.1 + 1, by omega⟩
    have hr₁ : StrictMono r₁ := fun i₁ i₂ hi ↦
      hr₀ (Fin.mk_lt_mk.mpr (by omega))
    have hc₁ : StrictMono c₁ := fun j₁ j₂ hj ↦
      hc₀ (Fin.mk_lt_mk.mpr (by omega))
    have hPatEq :
        (triangularPattern n).submatrix r₁ c₁ =
          principalBlock (starSubpattern ((triangularPattern n).submatrix r₀ c₀))
            b.start b.len b.start b.len b.bound b.bound := by
      ext i j
      rfl
    have hIrrB : IsIrreducible ((triangularPattern n).submatrix r₁ c₁) := by
      rw [hPatEq]
      exact (isIrreducibleDecomposition_def _ _).mp hDec |>.1 b hb
    have hNotFind := Nat.find_min hEx hbLt
    push Not at hNotFind
    have hDetB : (M.submatrix r₁ c₁).det ≠ 0 := hNotFind r₁ c₁ hr₁ hc₁ hIrrB
    have hMatEq :
        principalBlock
          ((M.submatrix r₀ c₀).submatrix
            (fun i : Fin (k₀ - 1) ↦ ⟨i.1, by omega⟩)
            (fun j : Fin (k₀ - 1) ↦ ⟨j.1 + 1, by omega⟩))
          b.start b.len b.start b.len b.bound b.bound =
        M.submatrix r₁ c₁ := by
      ext i j
      rfl
    rw [hMatEq]
    exact hDetB

private lemma geom_sum_Icc_two_le (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr14 : r ≤ 1 / 4) :
    ∑ k ∈ Finset.Icc 2 n, r ^ k ≤ (4 / 3 : ℝ) * r ^ 2 := by
  by_cases hn2 : n < 2
  · have hEmpty : Finset.Icc 2 n = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hEmpty, Finset.sum_empty]
    positivity
  · have hnGe2 : 2 ≤ n := not_lt.mp hn2
    have hShift :
        ∑ k ∈ Finset.Icc 2 n, r ^ k =
          r ^ 2 * ∑ j ∈ Finset.range (n - 1), r ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ k - 2) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        simp only [Finset.mem_range]
        omega
      · intro k₁ hk₁ k₂ hk₂ hEq
        simp only [Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        refine ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        rw [← pow_add, Nat.add_sub_of_le hk.1]
    rw [hShift]
    have hSumLe :
        ∑ j ∈ Finset.range (n - 1), r ^ j ≤ ∑ j ∈ Finset.range (n - 1), (1 / 4 : ℝ) ^ j :=
      Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ hr0 hr14 j
    have hGeom :
        ∑ j ∈ Finset.range (n - 1), (1 / 4 : ℝ) ^ j ≤ 4 / 3 := by
      rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
      have hPowNonneg : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (n - 1) := by positivity
      have hEq : ((1 / 4 : ℝ) ^ (n - 1) - 1) / (1 / 4 - 1) =
          (1 - (1 / 4 : ℝ) ^ (n - 1)) * (4 / 3) := by ring
      rw [hEq]
      linarith
    calc
      r ^ 2 * ∑ j ∈ Finset.range (n - 1), r ^ j ≤ r ^ 2 * (4 / 3) :=
        mul_le_mul_of_nonneg_left (hSumLe.trans hGeom) (sq_nonneg r)
      _ = (4 / 3 : ℝ) * r ^ 2 := mul_comm _ _

private lemma failure_prob_bound_of_conjecture
    {ε cConj : ℝ} (hε : 0 < ε)
    (hConj : ∀ (n : ℕ), 1 ≤ n → ∀ (m : ℕ), 1 ≤ m → (n : ℝ) ^ cConj ≤ (m : ℝ) →
      ∀ (P : Pattern n n), IsIrreducible P →
        intCondProb P m {M | M.det = 0}
          {M | (M.submatrix (fun i : Fin (n - 1) ↦ ⟨i.1, by omega⟩)
            (fun j : Fin (n - 1) ↦ ⟨j.1 + 1, by omega⟩)).det ≠ 0} <
          (m : ℝ) ^ (-ε * (n : ℝ)))
    {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hmConj : (n : ℝ) ^ (max cConj 0) ≤ (m : ℝ))
    (hmEps : (n : ℝ) ^ (4 / ε) ≤ (m : ℝ))
    (hmCube : (n : ℝ) ^ 3 ≤ (m : ℝ)) :
    intProb (triangularPattern n) m
      ({M | IsConsistentWith M (triangularPattern n) ∧
        ∀ (k : ℕ) (r c' : Fin k → Fin n), StrictMono r → StrictMono c' →
          IsAdmissible ((triangularPattern n).submatrix r c') →
            (M.submatrix r c').det ≠ 0}ᶜ) ≤
      1 / (2 * (n : ℝ)) + (4 / 3 : ℝ) / (n : ℝ) ^ 4 := by
  classical
  let Good : Set (Matrix (Fin n) (Fin n) ℤ) :=
    {M | IsConsistentWith M (triangularPattern n) ∧
      ∀ (k : ℕ) (r c' : Fin k → Fin n), StrictMono r → StrictMono c' →
        IsAdmissible ((triangularPattern n).submatrix r c') → (M.submatrix r c').det ≠ 0}
  let E₁ : Fin n × Fin n → Set (Matrix (Fin n) (Fin n) ℤ) :=
    fun p ↦ {M | M p.1 p.2 = 0}
  let diagPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.2.1 ≤ p.1.1
  let E₂ : ∀ k : ℕ, {f : Fin k → Fin n // StrictMono f} × {f : Fin k → Fin n // StrictMono f} →
      Set (Matrix (Fin n) (Fin n) ℤ) :=
    fun k rc ↦
      if IsIrreducible ((triangularPattern n).submatrix rc.1.1 rc.2.1) then
        {M | (M.submatrix rc.1.1 rc.2.1).det = 0 ∧
          ((M.submatrix rc.1.1 rc.2.1).submatrix
            (fun i : Fin (k - 1) ↦ ⟨i.1, by omega⟩)
            (fun j : Fin (k - 1) ↦ ⟨j.1 + 1, by omega⟩)).det ≠ 0}
      else ∅
  let Bad : Set (Matrix (Fin n) (Fin n) ℤ) :=
    (⋃ p ∈ diagPairs, E₁ p) ∪
      ⋃ k ∈ Finset.Icc 2 n, ⋃ rc ∈ (Finset.univ : Finset _), E₂ k rc
  have hSubFail :
      intProb (triangularPattern n) m Goodᶜ ≤ intProb (triangularPattern n) m Bad := by
    rw [intProb_eq_card_filter_div, intProb_eq_card_filter_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine Nat.cast_le.mpr (Finset.card_le_card fun M hM ↦ ?_)
    rcases Finset.mem_filter.mp hM with ⟨hMMat, hNotGood⟩
    have hMCons : IsConsistentWith M (triangularPattern n) :=
      (mem_consistentIntMatrices.mp hMMat).2
    have hFail :
        ¬ (∀ (k : ℕ) (r c' : Fin k → Fin n), StrictMono r → StrictMono c' →
          IsAdmissible ((triangularPattern n).submatrix r c') → (M.submatrix r c').det ≠ 0) :=
      fun hAll ↦ hNotGood ⟨hMCons, hAll⟩
    refine Finset.mem_filter.mpr ⟨hMMat, ?_⟩
    rcases not_totallyNonsingular_decomposition hMCons hFail with
      ⟨i, j, hij, hMij⟩ | ⟨k, hk, r, c, hIrr, hDet0, hDetStar⟩
    · left
      refine Set.mem_iUnion.mpr ⟨(i, j), Set.mem_iUnion.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, hMij⟩⟩
    · right
      refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk, ?_⟩⟩
      refine Set.mem_iUnion.mpr ⟨(r, c), Set.mem_iUnion.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      dsimp only [E₂]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hIrr h]
      exact ⟨hDet0, hDetStar⟩
  have hBadLe :
      intProb (triangularPattern n) m Bad ≤
        (∑ p ∈ diagPairs, intProb (triangularPattern n) m (E₁ p)) +
          ∑ k ∈ Finset.Icc 2 n,
            ∑ rc : {f : Fin k → Fin n // StrictMono f} × {f : Fin k → Fin n // StrictMono f},
              intProb (triangularPattern n) m (E₂ k rc) := by
    refine (intProb_union_le (triangularPattern n) m _ _).trans ?_
    refine add_le_add (intProb_biUnion_le _ _ _ _) ?_
    refine (intProb_biUnion_le _ _ _ _).trans ?_
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact intProb_biUnion_le _ _ _ _
  have hTerm1 :
      ∑ p ∈ diagPairs, intProb (triangularPattern n) m (E₁ p) ≤ 1 / (2 * (n : ℝ)) := by
    have hEach : ∀ p ∈ diagPairs,
        intProb (triangularPattern n) m (E₁ p) = 1 / (2 * (m : ℝ) + 1) := by
      intro p hp
      have hpLe : p.2.1 ≤ p.1.1 := (Finset.mem_filter.mp hp).2
      exact intProb_entry_eq_zero (triangularPattern n) m (by simpa using hpLe)
    rw [Finset.sum_congr rfl hEach, Finset.sum_const, nsmul_eq_mul]
    have hDiagCard : (diagPairs.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : diagPairs.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card :=
        Finset.card_filter_le _ _
      have : diagPairs.card ≤ n * n := by simpa using this
      exact_mod_cast (by simpa [sq] using this : diagPairs.card ≤ n ^ 2)
    have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
    have hDenom : 2 * (n : ℝ) ^ 3 ≤ 2 * (m : ℝ) + 1 := by linarith
    have hTermLe : (n : ℝ) ^ 2 / (2 * (m : ℝ) + 1) ≤ 1 / (2 * (n : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        (n : ℝ) ^ 2 * (2 * (n : ℝ)) = 1 * (2 * (n : ℝ) ^ 3) := by ring
        _ ≤ 1 * (2 * (m : ℝ) + 1) := mul_le_mul_of_nonneg_left hDenom zero_le_one
    calc
      (diagPairs.card : ℝ) * (1 / (2 * (m : ℝ) + 1))
          ≤ (n : ℝ) ^ 2 * (1 / (2 * (m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hDiagCard (by positivity)
      _ = (n : ℝ) ^ 2 / (2 * (m : ℝ) + 1) := by ring
      _ ≤ 1 / (2 * (n : ℝ)) := hTermLe
  have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
  have hmPos : (0 : ℝ) < (m : ℝ) := by positivity
  have hmInvLe : (m : ℝ) ^ (-ε) ≤ (n : ℝ) ^ (-4 : ℝ) := by
    have h1 : (m : ℝ) ^ (-ε) ≤ ((n : ℝ) ^ (4 / ε)) ^ (-ε) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hmEps (by linarith)
    have h2 : ((n : ℝ) ^ (4 / ε)) ^ (-ε) = (n : ℝ) ^ ((4 / ε) * (-ε)) := by
      rw [← Real.rpow_mul hnPos.le]
    have h3 : (4 / ε) * (-ε) = -4 := by
      field_simp [hε.ne']
    rw [h2, h3] at h1
    exact h1
  have hTerm2 :
      ∑ k ∈ Finset.Icc 2 n,
        ∑ rc : {f : Fin k → Fin n // StrictMono f} × {f : Fin k → Fin n // StrictMono f},
          intProb (triangularPattern n) m (E₂ k rc) ≤ (4 / 3 : ℝ) / (n : ℝ) ^ 4 := by
    have hEachK :
        ∀ k ∈ Finset.Icc 2 n,
          ∑ rc : {f : Fin k → Fin n // StrictMono f} × {f : Fin k → Fin n // StrictMono f},
            intProb (triangularPattern n) m (E₂ k rc) ≤ ((n : ℝ) ^ (-2 : ℝ)) ^ k := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      have hk1 : 1 ≤ k := by omega
      have hkPos : (0 : ℝ) < (k : ℝ) := by positivity
      have hkConj : (k : ℝ) ^ cConj ≤ (m : ℝ) := by
        have h1 : (k : ℝ) ^ cConj ≤ (k : ℝ) ^ (max cConj 0) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) (le_max_left _ _)
        have h2 : (k : ℝ) ^ (max cConj 0) ≤ (n : ℝ) ^ (max cConj 0) :=
          Real.rpow_le_rpow hkPos.le (by exact_mod_cast hkn) (le_max_right _ _)
        exact h1.trans (h2.trans hmConj)
      have hEachRC :
          ∀ rc : {f : Fin k → Fin n // StrictMono f} × {f : Fin k → Fin n // StrictMono f},
            intProb (triangularPattern n) m (E₂ k rc) ≤ (n : ℝ) ^ (-4 * (k : ℝ)) := by
        intro rc
        by_cases hIrr : IsIrreducible ((triangularPattern n).submatrix rc.1.1 rc.2.1)
        · dsimp only [E₂]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hIrr h]
          have hEventEq :
              ({M : Matrix (Fin n) (Fin n) ℤ |
                (M.submatrix rc.1.1 rc.2.1).det = 0 ∧
                  ((M.submatrix rc.1.1 rc.2.1).submatrix
                    (fun i : Fin (k - 1) ↦ ⟨i.1, by omega⟩)
                    (fun j : Fin (k - 1) ↦ ⟨j.1 + 1, by omega⟩)).det ≠ 0}) =
                {M | M.submatrix rc.1.1 rc.2.1 ∈
                  ({N : Matrix (Fin k) (Fin k) ℤ | N.det = 0} ∩
                    {N | (N.submatrix (fun i : Fin (k - 1) ↦ ⟨i.1, by omega⟩)
                      (fun j : Fin (k - 1) ↦ ⟨j.1 + 1, by omega⟩)).det ≠ 0})} := rfl
          rw [hEventEq, intProb_submatrix_mem_strictMono (triangularPattern n) m rc.1.2 rc.2.2]
          have h1 := intProb_inter_le_intCondProb
            ((triangularPattern n).submatrix rc.1.1 rc.2.1) m {N | N.det = 0}
            {N | (N.submatrix (fun i : Fin (k - 1) ↦ ⟨i.1, by omega⟩)
              (fun j : Fin (k - 1) ↦ ⟨j.1 + 1, by omega⟩)).det ≠ 0}
          have h2 := hConj k hk1 m hm hkConj _ hIrr
          have h3 : (m : ℝ) ^ (-ε * (k : ℝ)) ≤ (n : ℝ) ^ (-4 * (k : ℝ)) := by
            have ha : (m : ℝ) ^ (-ε * (k : ℝ)) = ((m : ℝ) ^ (-ε)) ^ (k : ℝ) := by
              rw [Real.rpow_mul hmPos.le]
            have hb : ((n : ℝ) ^ (-4 : ℝ)) ^ (k : ℝ) = (n : ℝ) ^ (-4 * (k : ℝ)) := by
              rw [← Real.rpow_mul hnPos.le]
            rw [ha, ← hb]
            exact Real.rpow_le_rpow (by positivity) hmInvLe hkPos.le
          exact h1.trans (le_of_lt (h2.trans_le h3))
        · dsimp only [E₂]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hIrr, intProb_empty]
          positivity
      have hSumLe :
          ∑ rc : {f : Fin k → Fin n // StrictMono f} × {f : Fin k → Fin n // StrictMono f},
            intProb (triangularPattern n) m (E₂ k rc) ≤
            (Fintype.card
              ({f : Fin k → Fin n // StrictMono f} × {f : Fin k → Fin n // StrictMono f}) : ℝ) *
              (n : ℝ) ^ (-4 * (k : ℝ)) := by
        calc
          ∑ rc : _, intProb (triangularPattern n) m (E₂ k rc)
              ≤ ∑ _rc : _, (n : ℝ) ^ (-4 * (k : ℝ)) := Finset.sum_le_sum fun rc _ ↦ hEachRC rc
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hCardProd :
          (Fintype.card
            ({f : Fin k → Fin n // StrictMono f} × {f : Fin k → Fin n // StrictMono f}) : ℝ) ≤
            (n : ℝ) ^ (2 * k) := by
        rw [Fintype.card_prod, Nat.cast_mul, mul_comm 2 k, pow_mul, sq]
        exact mul_le_mul card_strictMono_le_pow card_strictMono_le_pow
          (by positivity) (by positivity)
      have hPowMerge :
          (n : ℝ) ^ (2 * k) * (n : ℝ) ^ (-4 * (k : ℝ)) = ((n : ℝ) ^ (-2 : ℝ)) ^ k := by
        rw [← Real.rpow_natCast (n : ℝ) (2 * k), ← Real.rpow_add hnPos,
          ← Real.rpow_natCast ((n : ℝ) ^ (-2 : ℝ)) k, ← Real.rpow_mul hnPos.le]
        congr 1
        push_cast
        ring
      calc
        ∑ rc : _, intProb (triangularPattern n) m (E₂ k rc)
            ≤ (Fintype.card _ : ℝ) * (n : ℝ) ^ (-4 * (k : ℝ)) := hSumLe
        _ ≤ (n : ℝ) ^ (2 * k) * (n : ℝ) ^ (-4 * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hCardProd (by positivity)
        _ = ((n : ℝ) ^ (-2 : ℝ)) ^ k := hPowMerge
    have hSumK := Finset.sum_le_sum hEachK
    have hr14 : (n : ℝ) ^ (-2 : ℝ) ≤ 1 / 4 := by
      have h2Le : (4 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
        have hPow2 : (4 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
          have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith
        simpa [Real.rpow_ofNat] using hPow2
      rw [Real.rpow_neg hnPos.le, one_div]
      exact inv_anti₀ (by norm_num) h2Le
    have hGeom := geom_sum_Icc_two_le n (by positivity) hr14
    have hSq : ((n : ℝ) ^ (-2 : ℝ)) ^ 2 = (1 : ℝ) / (n : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-2 : ℝ)) 2, ← Real.rpow_mul hnPos.le,
        show (-2 : ℝ) * ((2 : ℕ) : ℝ) = -4 by norm_num, Real.rpow_neg hnPos.le,
        Real.rpow_ofNat, one_div]
    calc
      ∑ k ∈ Finset.Icc 2 n, ∑ rc : _, intProb (triangularPattern n) m (E₂ k rc)
          ≤ ∑ k ∈ Finset.Icc 2 n, ((n : ℝ) ^ (-2 : ℝ)) ^ k := hSumK
      _ ≤ (4 / 3 : ℝ) * ((n : ℝ) ^ (-2 : ℝ)) ^ 2 := hGeom
      _ = (4 / 3 : ℝ) / (n : ℝ) ^ 4 := by rw [hSq]; ring
  exact hSubFail.trans (hBadLe.trans (add_le_add hTerm1 hTerm2))

private lemma failure_prob_bound_n_eq_one {m : ℕ} :
    intProb (triangularPattern 1) m
      ({M | IsConsistentWith M (triangularPattern 1) ∧
        ∀ (k : ℕ) (r c' : Fin k → Fin 1), StrictMono r → StrictMono c' →
          IsAdmissible ((triangularPattern 1).submatrix r c') →
            (M.submatrix r c').det ≠ 0}ᶜ) ≤
      1 / (2 * (m : ℝ) + 1) := by
  classical
  let Good : Set (Matrix (Fin 1) (Fin 1) ℤ) :=
    {M | IsConsistentWith M (triangularPattern 1) ∧
      ∀ (k : ℕ) (r c' : Fin k → Fin 1), StrictMono r → StrictMono c' →
        IsAdmissible ((triangularPattern 1).submatrix r c') → (M.submatrix r c').det ≠ 0}
  have hSub :
      intProb (triangularPattern 1) m Goodᶜ ≤
        intProb (triangularPattern 1) m {M | M 0 0 = 0} := by
    rw [intProb_eq_card_filter_div, intProb_eq_card_filter_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine Nat.cast_le.mpr (Finset.card_le_card fun M hM ↦ ?_)
    rcases Finset.mem_filter.mp hM with ⟨hMMat, hNotGood⟩
    have hMCons := (mem_consistentIntMatrices.mp hMMat).2
    have hFail :
        ¬ (∀ (k : ℕ) (r c' : Fin k → Fin 1), StrictMono r → StrictMono c' →
          IsAdmissible ((triangularPattern 1).submatrix r c') → (M.submatrix r c').det ≠ 0) :=
      fun hAll ↦ hNotGood ⟨hMCons, hAll⟩
    refine Finset.mem_filter.mpr ⟨hMMat, ?_⟩
    rcases not_totallyNonsingular_decomposition hMCons hFail with
      ⟨i, j, _, hMij⟩ | ⟨k, hk, _⟩
    · rwa [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j] at hMij
    · simp only [Finset.mem_Icc] at hk
      omega
  have hZero :
      intProb (triangularPattern 1) m {M | M 0 0 = 0} = 1 / (2 * (m : ℝ) + 1) :=
    intProb_entry_eq_zero (triangularPattern 1) m (by simp)
  exact hSub.trans_eq hZero

/-- Assuming `PudlakRandomMatrixConjecture`, for all sufficiently large `c`, a random `n × n`
lower-triangular integer matrix with entries in `[-⌊n^c⌋, ⌊n^c⌋]` is triangular totally
nonsingular with probability tending to `1` as `n → ∞`. -/
theorem prob_triangularTotallyNonsingular_int_tendsto_one_of_conjecture
    (hConj : PudlakRandomMatrixConjecture) :
    ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c →
      Filter.Tendsto
        (fun n ↦ intProb (triangularPattern n) ⌊(n : ℝ) ^ c⌋₊
          {M | IsConsistentWith M (triangularPattern n) ∧
            ∀ (k : ℕ) (r c' : Fin k → Fin n), StrictMono r → StrictMono c' →
              IsAdmissible ((triangularPattern n).submatrix r c') →
                (M.submatrix r c').det ≠ 0})
        Filter.atTop (nhds 1) := by
  obtain ⟨ε, hε, cConj, hConj⟩ := pudlakRandomMatrixConjecture_iff.mp hConj
  let c₀ : ℝ := max (max cConj 0 + 1) (max (4 / ε + 1) 4)
  refine ⟨c₀, fun c hc ↦ ?_⟩
  let Good : ∀ n : ℕ, Set (Matrix (Fin n) (Fin n) ℤ) := fun n ↦
    {M | IsConsistentWith M (triangularPattern n) ∧
      ∀ (k : ℕ) (r c' : Fin k → Fin n), StrictMono r → StrictMono c' →
        IsAdmissible ((triangularPattern n).submatrix r c') → (M.submatrix r c').det ≠ 0}
  have hEvBound :
      ∀ᶠ n : ℕ in Filter.atTop,
        1 - (1 / (2 * (n : ℝ)) + (4 / 3 : ℝ) / (n : ℝ) ^ 4) ≤
          intProb (triangularPattern n) ⌊(n : ℝ) ^ c⌋₊ (Good n) := by
    rw [Filter.eventually_atTop]
    refine ⟨2, fun n hn ↦ ?_⟩
    have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
    have hnGe1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hc1 : max cConj 0 + 1 ≤ c := (le_max_left _ _).trans hc
    have hcEps : 4 / ε + 1 ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
    have hc4 : 4 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
    have hcGe1 : 1 ≤ c := by linarith [(le_max_right cConj 0 : 0 ≤ max cConj 0)]
    have hPowGe2 : (2 : ℝ) ≤ (n : ℝ) ^ c := by
      have h1 : (2 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := by simpa using (by exact_mod_cast hn : (2 : ℝ) ≤ n)
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hnGe1 hcGe1)
    have hmHalf : (n : ℝ) ^ c / 2 ≤ (⌊(n : ℝ) ^ c⌋₊ : ℝ) := by
      have hLt := Nat.lt_floor_add_one ((n : ℝ) ^ c)
      linarith
    have hm1 : 1 ≤ ⌊(n : ℝ) ^ c⌋₊ := by
      rw [Nat.one_le_floor_iff]
      linarith
    have hmConj : (n : ℝ) ^ (max cConj 0) ≤ (⌊(n : ℝ) ^ c⌋₊ : ℝ) := by
      have h1 : (n : ℝ) ^ (max cConj 0) * 2 ≤ (n : ℝ) ^ (max cConj 0) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)
      have h2 : (n : ℝ) ^ (max cConj 0) * (n : ℝ) = (n : ℝ) ^ (max cConj 0 + 1) := by
        rw [Real.rpow_add hnPos, Real.rpow_one]
      have h3 : (n : ℝ) ^ (max cConj 0 + 1) ≤ (n : ℝ) ^ c :=
        Real.rpow_le_rpow_of_exponent_le hnGe1 hc1
      linarith
    have hmEps : (n : ℝ) ^ (4 / ε) ≤ (⌊(n : ℝ) ^ c⌋₊ : ℝ) := by
      have h1 : (n : ℝ) ^ (4 / ε) * 2 ≤ (n : ℝ) ^ (4 / ε) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)
      have h2 : (n : ℝ) ^ (4 / ε) * (n : ℝ) = (n : ℝ) ^ (4 / ε + 1) := by
        rw [Real.rpow_add hnPos, Real.rpow_one]
      have h3 : (n : ℝ) ^ (4 / ε + 1) ≤ (n : ℝ) ^ c :=
        Real.rpow_le_rpow_of_exponent_le hnGe1 hcEps
      linarith
    have hmCube : (n : ℝ) ^ 3 ≤ (⌊(n : ℝ) ^ c⌋₊ : ℝ) := by
      have h1 : (n : ℝ) ^ 3 * 2 ≤ (n : ℝ) ^ (4 : ℕ) := by
        calc
          (n : ℝ) ^ 3 * 2 ≤ (n : ℝ) ^ 3 * (n : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)
          _ = (n : ℝ) ^ (4 : ℕ) := by ring
      have h3 : (n : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) ^ c := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hnGe1 (by norm_num; exact hc4)
      linarith
    have hFail := failure_prob_bound_of_conjecture hε hConj hn hm1 hmConj hmEps hmCube
    linarith [intProb_compl (triangularPattern n) ⌊(n : ℝ) ^ c⌋₊ (Good n)]
  have hEvLe1 :
      ∀ᶠ n : ℕ in Filter.atTop,
        intProb (triangularPattern n) ⌊(n : ℝ) ^ c⌋₊ (Good n) ≤ 1 :=
    Filter.Eventually.of_forall fun n ↦ intProb_le_one _ _ _
  have hTendsto1 :
      Filter.Tendsto (fun n : ℕ ↦ 1 - (1 / (2 * (n : ℝ)) + (4 / 3 : ℝ) / (n : ℝ) ^ 4))
        Filter.atTop (nhds 1) := by
    have hNat : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop
    have hInv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hNat
    have hTerm1 : Filter.Tendsto (fun n : ℕ ↦ 1 / (2 * (n : ℝ))) Filter.atTop (nhds 0) := by
      have : (fun n : ℕ ↦ 1 / (2 * (n : ℝ))) = fun n : ℕ ↦ (1 / 2 : ℝ) * (n : ℝ)⁻¹ := by
        ext n; ring
      rw [this]
      simpa using hInv.const_mul (1 / 2 : ℝ)
    have hTerm2 :
        Filter.Tendsto (fun n : ℕ ↦ (4 / 3 : ℝ) / (n : ℝ) ^ 4) Filter.atTop (nhds 0) := by
      have : (fun n : ℕ ↦ (4 / 3 : ℝ) / (n : ℝ) ^ 4) =
          fun n : ℕ ↦ (4 / 3 : ℝ) * ((n : ℝ)⁻¹) ^ 4 := by
        ext n; ring
      rw [this]
      simpa using ((hInv.pow 4).const_mul (4 / 3 : ℝ))
    simpa using tendsto_const_nhds.sub (hTerm1.add hTerm2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hTendsto1 tendsto_const_nhds hEvBound hEvLe1

/-- Natural-exponent variant of `prob_triangularTotallyNonsingular_int_tendsto_one_of_conjecture`
using `m = n ^ c` directly and `IsTriangularTotallyNonsingular (M.map (Int.cast : ℤ → ℚ))`. -/
theorem prob_triangularTotallyNonsingular_int_pow_tendsto_one_of_conjecture
    (hConj : PudlakRandomMatrixConjecture) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
      Filter.Tendsto
        (fun n ↦ intProb (triangularPattern n) (n ^ c)
          {M | IsTriangularTotallyNonsingular (M.map (Int.cast : ℤ → ℚ))})
        Filter.atTop (nhds 1) := by
  obtain ⟨c₀R, hc₀R⟩ := prob_triangularTotallyNonsingular_int_tendsto_one_of_conjecture hConj
  refine ⟨Nat.ceil (max c₀R 0), fun c hc ↦ ?_⟩
  have hcReal : c₀R ≤ (c : ℝ) :=
    (le_max_left c₀R 0).trans (Nat.ceil_le.mp hc)
  have hT := hc₀R (c : ℝ) hcReal
  refine hT.congr fun n ↦ ?_
  have hFloor : ⌊(n : ℝ) ^ (c : ℝ)⌋₊ = n ^ c := by
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.floor_natCast (n ^ c)
  rw [hFloor]
  refine intProb_congr_consistent (triangularPattern n) (n ^ c) fun M _ ↦ ?_
  exact (isTriangularTotallyNonsingular_intCast_iff M).symm

/-- Assuming `PudlakRandomMatrixConjecture`, there exists `c : ℕ` such that for every `n ≥ 1`,
there exists an `n × n` integer matrix `M` with entries in `[-n^c, n^c]` such that `M` (viewed
over `ℚ`) is triangular totally nonsingular. -/
theorem exists_triangularTotallyNonsingular_int_of_conjecture
    (hConj : PudlakRandomMatrixConjecture) :
    ∃ c : ℕ, ∀ (n : ℕ), 1 ≤ n →
      ∃ M : Matrix (Fin n) (Fin n) ℤ,
        IsTriangularTotallyNonsingular (M.map (Int.cast : ℤ → ℚ)) ∧
        (∀ i j, |M i j| ≤ ((n ^ c : ℕ) : ℤ)) := by
  obtain ⟨ε, hε, cConj, hConj⟩ := pudlakRandomMatrixConjecture_iff.mp hConj
  let c₀ : ℝ := max (max cConj 0 + 1) (max (4 / ε + 1) 4)
  let c : ℕ := Nat.ceil c₀
  refine ⟨c, fun n hn ↦ ?_⟩
  have hcGe : c₀ ≤ (c : ℝ) := Nat.le_ceil c₀
  have hmPos : 1 ≤ n ^ c := Nat.one_le_pow c n hn
  let Good : Set (Matrix (Fin n) (Fin n) ℤ) :=
    {M | IsConsistentWith M (triangularPattern n) ∧
      ∀ (k : ℕ) (r c' : Fin k → Fin n), StrictMono r → StrictMono c' →
        IsAdmissible ((triangularPattern n).submatrix r c') → (M.submatrix r c').det ≠ 0}
  have hFailLt1 : intProb (triangularPattern n) (n ^ c) Goodᶜ < 1 := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have hB := failure_prob_bound_n_eq_one (m := 1 ^ c)
      have hLt : (1 : ℝ) / (2 * ((1 ^ c : ℕ) : ℝ) + 1) < 1 := by
        rw [one_pow]
        norm_num
      exact lt_of_le_of_lt hB hLt
    · have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
      have hnGe1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hc1 : max cConj 0 ≤ (c : ℝ) :=
        le_trans (by linarith [(le_max_left _ _ : max cConj 0 + 1 ≤ c₀)]) hcGe
      have hcEps : 4 / ε ≤ (c : ℝ) := by
        have h := ((le_max_left _ _).trans (le_max_right _ _) : 4 / ε + 1 ≤ c₀)
        linarith
      have hc3 : (3 : ℝ) ≤ (c : ℝ) :=
        le_trans (by linarith [((le_max_right _ _).trans (le_max_right _ _) : 4 ≤ c₀)]) hcGe
      have hmReal : ((n ^ c : ℕ) : ℝ) = (n : ℝ) ^ (c : ℝ) := by
        rw [Nat.cast_pow, Real.rpow_natCast]
      have hmConj : (n : ℝ) ^ (max cConj 0) ≤ ((n ^ c : ℕ) : ℝ) := by
        rw [hmReal]
        exact Real.rpow_le_rpow_of_exponent_le hnGe1 hc1
      have hmEps : (n : ℝ) ^ (4 / ε) ≤ ((n ^ c : ℕ) : ℝ) := by
        rw [hmReal]
        exact Real.rpow_le_rpow_of_exponent_le hnGe1 hcEps
      have hmCube : (n : ℝ) ^ 3 ≤ ((n ^ c : ℕ) : ℝ) := by
        rw [hmReal, ← Real.rpow_natCast (n : ℝ) 3]
        exact Real.rpow_le_rpow_of_exponent_le hnGe1 hc3
      have hB := failure_prob_bound_of_conjecture hε hConj hn2 hmPos hmConj hmEps hmCube
      have h1 : 1 / (2 * (n : ℝ)) ≤ 1 / 4 := by
        have : (4 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * n)
        exact div_le_div_of_nonneg_left zero_le_one (by norm_num) this
      have h2 : (4 / 3 : ℝ) / (n : ℝ) ^ 4 ≤ 1 / 12 := by
        have h16 : (16 : ℝ) ≤ (n : ℝ) ^ 4 := by
          have : (2 : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 := by
            gcongr
            exact_mod_cast hn2
          norm_num at this
          exact this
        calc
          (4 / 3 : ℝ) / (n : ℝ) ^ 4 ≤ (4 / 3 : ℝ) / 16 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) h16
          _ = 1 / 12 := by norm_num
      linarith
  have hGoodPos : 0 < intProb (triangularPattern n) (n ^ c) Good := by
    linarith [intProb_compl (triangularPattern n) (n ^ c) Good, hFailLt1]
  obtain ⟨M, hMCons, hMGood⟩ := (pos_intProb_iff_exists_mem _ _ _).mp hGoodPos
  have hMem := mem_consistentIntMatrices.mp hMCons
  refine ⟨M, (isTriangularTotallyNonsingular_intCast_iff M).mpr hMGood, fun i j ↦ ?_⟩
  exact abs_le_of_mem_intBox (hMem.1 i j)

/-- Integer-determinant variant of `exists_triangularTotallyNonsingular_int_of_conjecture`
avoiding the cast to `ℚ`. -/
theorem exists_int_triangular_admissible_det_ne_zero_of_conjecture
    (hConj : PudlakRandomMatrixConjecture) :
    ∃ c : ℕ, ∀ (n : ℕ), 1 ≤ n →
      ∃ M : Matrix (Fin n) (Fin n) ℤ,
        IsConsistentWith M (triangularPattern n) ∧
        (∀ (k : ℕ) (r c' : Fin k → Fin n), StrictMono r → StrictMono c' →
          IsAdmissible ((triangularPattern n).submatrix r c') → (M.submatrix r c').det ≠ 0) ∧
        (∀ i j, |M i j| ≤ ((n ^ c : ℕ) : ℤ)) := by
  obtain ⟨c, hc⟩ := exists_triangularTotallyNonsingular_int_of_conjecture hConj
  refine ⟨c, fun n hn ↦ ?_⟩
  obtain ⟨M, hTTN, hBound⟩ := hc n hn
  obtain ⟨hCons, hDet⟩ := (isTriangularTotallyNonsingular_intCast_iff M).mp hTTN
  exact ⟨M, hCons, hDet, hBound⟩

end Papers.arxiv_2012_03013
