module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Jia, B. M. Shali, H. J. van Waarde, M.
   K. Camlibel, H. L. Trentelman, "Scalable controllability analysis of structured networks",
   arXiv:2012.09087 (v1), https://arxiv.org/abs/2012.09087v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_09087.PatternMatrix

/-!
# SISO Node Classification, Standard Node Systems, and Kernel Simulation

This module formalizes single-input single-output (SISO) structured node systems, the four
pattern vector independence properties `(S1)`–`(S4)`, the mutually exclusive six-way node
classification `(C1)`–`(C6)`, the canonical $1$- and $2$-dimensional standard node systems,
network block assembly, and the Appendix A left-kernel simulation criterion from "Scalable
controllability analysis of structured networks" (J. Jia, B. M. Shali, H. J. van Waarde, M. K.
Camlibel, and H. L. Trentelman, `arXiv:2012.09087v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_09087.SisoNode`, `Papers.arxiv_2012_09087.SisoNode.diagModify`,
  `Papers.arxiv_2012_09087.SisoNode.IsUnitStar`: SISO structured node systems
  $(\mathcal{A}_k, \mathcal{B}_k, \mathcal{C}_k)$, diagonal modification $\bar{\mathcal{A}}_k$,
  unique input/output $\ast$-indices (`inputIdx`, `outputIdx`), and row partition
  (`inputRow`, `otherRows`, `hasFullRowRank_fromCols_iff_otherRows`).
* `Papers.arxiv_2012_09087.SisoNode.SatisfiesS1`–`SatisfiesS4`,
  `Papers.arxiv_2012_09087.NodeCondition`,
  `Papers.arxiv_2012_09087.SisoNode.SatisfiesCondition`,
  `Papers.arxiv_2012_09087.SisoNode.existsUnique_satisfiesCondition`,
  `Papers.arxiv_2012_09087.SisoNode.conditionOf`: properties `(S1)`–`(S4)`, mutual exclusions,
  and unique 6-way classification `(C1)`–`(C6)`.
* `Papers.arxiv_2012_09087.standardNode`, `Papers.arxiv_2012_09087.auxDimTwoNode`: $1$- and
  $2$-dimensional canonical representatives satisfying each condition `(C1)`–`(C6)` together with
  unit-$\ast$ and full-row-rank proofs (for both $\mathcal{A}$ and $\bar{\mathcal{A}}$).
* `Papers.arxiv_2012_09087.sisoBlockA`, `Papers.arxiv_2012_09087.sisoBlockB`,
  `Papers.arxiv_2012_09087.sisoBlockC`, `Papers.arxiv_2012_09087.sisoAugmentedMatrix`,
  `Papers.arxiv_2012_09087.replaceNode`, `Papers.arxiv_2012_09087.SimulatesLeftKernel`,
  `Papers.arxiv_2012_09087.hasFullRowRank_of_simulatesLeftKernel`: network block assembly,
  single-node replacement, and the Appendix A left-kernel simulation lemma.

## Source correspondence

* Section IV, Assumptions 7–8 (, , lines 645–659): `SisoNode`,
  `IsUnitStar`, `inputIdx`, `outputIdx`.
* Section V (lines 926–948): `inputRow`, `otherRows`, `hasFullRowRank_fromCols_iff_otherRows`,
  `SatisfiesS1`–`SatisfiesS4`, `NodeCondition`, `SatisfiesCondition`,
  `existsUnique_satisfiesCondition`, `conditionOf`.
* Section V (`\eqref{eq:standard_A}`, `\eqref{eq:standard_BC}`, lines 955–988) and Appendix B
  (`proofs.tex` lines 168–189): `NodeCondition.stdDim`, `standardNode`, `auxDimTwoNode`.
* Section V (`\eqref{eq:blkdiagpatterns}`, lines 889–915) and Appendices A–B (Lemma 24,
  , `proofs.tex` lines 6–84 and 175–188): `sisoBlockA`, `sisoBlockB`,
  `sisoBlockC`, `sisoAugmentedMatrix`, `replaceNode`, `SimulatesLeftKernel`,
  `hasFullRowRank_of_simulatesLeftKernel`, `simulatesLeftKernel_auxDimTwo_standard`,
  `simulatesLeftKernel_standard_auxDimTwo`.

## Formalization Notes

None in the scope of this module.
-/

@[expose] public section

open scoped Matrix Pointwise

namespace Papers.arxiv_2012_09087

/-! ### 1. SISO node systems and single-`star` input/output decomposition -/

/-- A single-input single-output (SISO) structured node system $(\mathcal{A}, \mathcal{B},
\mathcal{C})$ of state-space dimension `n`. -/
@[ext] structure SisoNode (n : ℕ) where
  /-- State dynamics pattern matrix $\mathcal{A} \in \{0,\ast,?\}^{n \times n}$. -/
  A : PatternMatrix (Fin n) (Fin n)
  /-- Input pattern matrix $\mathcal{B} \in \{0,\ast,?\}^{n \times 1}$. -/
  B : PatternMatrix (Fin n) (Fin 1)
  /-- Output pattern matrix $\mathcal{C} \in \{0,\ast,?\}^{1 \times n}$. -/
  C : PatternMatrix (Fin 1) (Fin n)

/-- Diagonal modification $\bar{\mathcal{S}} = (\bar{\mathcal{A}}, \mathcal{B}, \mathcal{C})$
replacing $\mathcal{A}$ with $\bar{\mathcal{A}} = \mathcal{A} + I$. -/
def SisoNode.diagModify {n : ℕ} (sys : SisoNode n) : SisoNode n :=
  { A := Papers.arxiv_2012_09087.diagModify sys.A, B := sys.B, C := sys.C }

/-- State matrix of `sys.diagModify`. -/
@[simp, grind =] lemma SisoNode.diagModify_A {n : ℕ} (sys : SisoNode n) :
    sys.diagModify.A = Papers.arxiv_2012_09087.diagModify sys.A := rfl

/-- Input matrix of `sys.diagModify`. -/
@[simp, grind =] lemma SisoNode.diagModify_B {n : ℕ} (sys : SisoNode n) :
    sys.diagModify.B = sys.B := rfl

/-- Output matrix of `sys.diagModify`. -/
@[simp, grind =] lemma SisoNode.diagModify_C {n : ℕ} (sys : SisoNode n) :
    sys.diagModify.C = sys.C := rfl

/-- Single-$\ast$ I/O hypothesis: `sys.B` has one `star` and `0` elsewhere, and `sys.C` has one
`star` and `0` elsewhere. -/
def SisoNode.IsUnitStar {n : ℕ} (sys : SisoNode n) : Prop :=
  HasUnitStarCols sys.B ∧ HasUnitStarRows sys.C

/-- Definitional unfolding of `SisoNode.IsUnitStar`. -/
lemma SisoNode.isUnitStar_def {n : ℕ} (sys : SisoNode n) :
    sys.IsUnitStar = (HasUnitStarCols sys.B ∧ HasUnitStarRows sys.C) := rfl

/-- Diagonal modification preserves `IsUnitStar`. -/
@[simp, grind =] lemma SisoNode.isUnitStar_diagModify_iff {n : ℕ} (sys : SisoNode n) :
    sys.diagModify.IsUnitStar ↔ sys.IsUnitStar := Iff.rfl

/-- Any SISO node satisfying `IsUnitStar` has positive dimension `0 < n`. -/
lemma SisoNode.IsUnitStar.pos {n : ℕ} {sys : SisoNode n} (h : sys.IsUnitStar) : 0 < n := by
  obtain ⟨i, _⟩ := h.1 0; exact i.pos

/-- Unique row index of the `star` entry in `sys.B`. -/
noncomputable def SisoNode.inputIdx {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar) : Fin n :=
  Classical.choose (h.1 0)

/-- Unique column index of the `star` entry in `sys.C`. -/
noncomputable def SisoNode.outputIdx {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar) : Fin n :=
  Classical.choose (h.2 0)

/-- Entry `sys.B (sys.inputIdx h) 0` equals `star`. -/
lemma SisoNode.inputIdx_spec {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar) :
    sys.B (sys.inputIdx h) 0 = .star := (Classical.choose_spec (h.1 0)).1

/-- Entries of `sys.B` outside row `sys.inputIdx h` are `0`. -/
lemma SisoNode.B_eq_zero_of_ne_inputIdx {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar)
    {i : Fin n} (hi : i ≠ sys.inputIdx h) : sys.B i 0 = 0 :=
  (Classical.choose_spec (h.1 0)).2 i hi

/-- Any row index where `sys.B i 0 = .star` equals `sys.inputIdx h`. -/
lemma SisoNode.eq_inputIdx_of_star {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar)
    {i : Fin n} (hi : sys.B i 0 = .star) : i = sys.inputIdx h := by
  by_contra hne; exact absurd (sys.B_eq_zero_of_ne_inputIdx h hne ▸ hi) PatternEntry.zero_ne_star

/-- `diagModify` preserves `inputIdx`. -/
@[simp] lemma SisoNode.inputIdx_diagModify {n : ℕ} (sys : SisoNode n)
    (h : sys.diagModify.IsUnitStar) :
    sys.diagModify.inputIdx h = sys.inputIdx (sys.isUnitStar_diagModify_iff.mp h) :=
  (sys.eq_inputIdx_of_star (sys.isUnitStar_diagModify_iff.mp h)
    (sys.diagModify.inputIdx_spec h)).symm

/-- Entry `sys.C 0 (sys.outputIdx h)` equals `star`. -/
lemma SisoNode.outputIdx_spec {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar) :
    sys.C 0 (sys.outputIdx h) = .star := (Classical.choose_spec (h.2 0)).1

/-- Entries of `sys.C` outside column `sys.outputIdx h` are `0`. -/
lemma SisoNode.C_eq_zero_of_ne_outputIdx {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar)
    {j : Fin n} (hj : j ≠ sys.outputIdx h) : sys.C 0 j = 0 :=
  (Classical.choose_spec (h.2 0)).2 j hj

/-- Any column index where `sys.C 0 j = .star` equals `sys.outputIdx h`. -/
lemma SisoNode.eq_outputIdx_of_star {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar)
    {j : Fin n} (hj : sys.C 0 j = .star) : j = sys.outputIdx h := by
  by_contra hne; exact absurd (sys.C_eq_zero_of_ne_outputIdx h hne ▸ hj) PatternEntry.zero_ne_star

/-- `diagModify` preserves `outputIdx`. -/
@[simp] lemma SisoNode.outputIdx_diagModify {n : ℕ} (sys : SisoNode n)
    (h : sys.diagModify.IsUnitStar) :
    sys.diagModify.outputIdx h = sys.outputIdx (sys.isUnitStar_diagModify_iff.mp h) :=
  (sys.eq_outputIdx_of_star (sys.isUnitStar_diagModify_iff.mp h)
    (sys.diagModify.outputIdx_spec h)).symm

private lemma B_inputIdx_ne_zero {n : ℕ} {sys : SisoNode n} (h : sys.IsUnitStar)
    {B : Matrix (Fin n) (Fin 1) ℝ} (hB : B ∈ patternClass sys.B) : B (sys.inputIdx h) 0 ≠ 0 := by
  have hm := (mem_patternClass_iff.mp hB) (sys.inputIdx h) 0
  rwa [sys.inputIdx_spec h, PatternEntry.matches_star] at hm

private lemma B_realization_eq_zero {n : ℕ} {sys : SisoNode n} (h : sys.IsUnitStar)
    {B : Matrix (Fin n) (Fin 1) ℝ} (hB : B ∈ patternClass sys.B)
    {i : Fin n} (hi : i ≠ sys.inputIdx h) : B i 0 = 0 := by
  have hm := (mem_patternClass_iff.mp hB) i 0
  rwa [sys.B_eq_zero_of_ne_inputIdx h hi, PatternEntry.matches_zero] at hm

private lemma C_outputIdx_ne_zero {n : ℕ} {sys : SisoNode n} (h : sys.IsUnitStar)
    {C : Matrix (Fin 1) (Fin n) ℝ} (hC : C ∈ patternClass sys.C) : C 0 (sys.outputIdx h) ≠ 0 := by
  have hm := (mem_patternClass_iff.mp hC) 0 (sys.outputIdx h)
  rwa [sys.outputIdx_spec h, PatternEntry.matches_star] at hm

/-- Distinguished row $\mathcal{A}_{k,1}$ of `sys.A` at `sys.inputIdx h`. -/
noncomputable def SisoNode.inputRow {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar) :
    PatternMatrix (Fin 1) (Fin n) :=
  Matrix.of fun _ j ↦ sys.A (sys.inputIdx h) j

/-- Complementary row block $\mathcal{A}_{k,2}$ obtained from `sys.A` by deleting `inputRow`. -/
noncomputable def SisoNode.otherRows {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar) :
    PatternMatrix {i : Fin n // i ≠ sys.inputIdx h} (Fin n) :=
  Matrix.of fun i j ↦ sys.A i.1 j

private def splitIdxEquiv {n : ℕ} (idx : Fin n) :
    Fin 1 ⊕ {i : Fin n // i ≠ idx} ≃ Fin n where
  toFun
    | Sum.inl _ => idx
    | Sum.inr i => i.1
  invFun i := if hi : i = idx then Sum.inl 0 else Sum.inr ⟨i, hi⟩
  left_inv x := by rcases x with i | ⟨i, hi⟩ <;> [simp [Fin.eq_zero i]; simp [hi]]
  right_inv i := by by_cases hi : i = idx <;> simp [hi]

private lemma submatrix_splitIdxEquiv_A {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar) :
    sys.A.submatrix (splitIdxEquiv (sys.inputIdx h)) id =
      Matrix.fromRows (sys.inputRow h) (sys.otherRows h) := by
  ext (i | ⟨i, hi⟩) j <;> rfl

/-- Full row rank of $[\mathcal{A}_k\;\mathcal{B}_k]$ is equivalent to full row rank of
$\mathcal{A}_{k,2}$ (`sys.otherRows h`). -/
theorem SisoNode.hasFullRowRank_fromCols_iff_otherRows {n : ℕ} {sys : SisoNode n}
    (h : sys.IsUnitStar) :
    HasFullRowRank (Matrix.fromCols sys.A sys.B) ↔ HasFullRowRank (sys.otherRows h) := by
  rw [hasFullRowRank_iff_forall_vecMul_eq_zero, hasFullRowRank_iff_forall_vecMul_eq_zero]
  constructor
  · intro hrank A₂ hA₂ z₂ hz₂
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
      if hi : i = sys.inputIdx h then canonicalMatrix ℝ sys.A i j else A₂ ⟨i, hi⟩ j
    have hA : A ∈ patternClass sys.A := fun i j ↦ by
      dsimp only [A, Matrix.of_apply]; split_ifs with hi
      · exact canonicalMatrix_mem_patternClass sys.A i j
      · exact (mem_patternClass_iff.mp hA₂) ⟨i, hi⟩ j
    let T := Matrix.fromCols A (canonicalMatrix ℝ sys.B)
    have hT : T ∈ patternClass (Matrix.fromCols sys.A sys.B) :=
      fromCols_mem_patternClass_iff.mpr ⟨hA, canonicalMatrix_mem_patternClass sys.B⟩
    let z : Fin n → ℝ := fun i ↦ if hi : i = sys.inputIdx h then 0 else z₂ ⟨i, hi⟩
    have hz : z ᵥ* T = 0 := by
      ext (j | j)
      · rw [Matrix.vecMul_fromCols, Sum.elim_inl, Pi.zero_apply, Matrix.vecMul, dotProduct]
        have hsum : (∑ i : Fin n, z i * A i j) =
            ∑ i : {i : Fin n // i ≠ sys.inputIdx h}, z₂ i * A₂ i j := by
          rw [← (splitIdxEquiv (sys.inputIdx h)).sum_comp, Fintype.sum_sum_type, Fin.sum_univ_one]
          have h0 : z (splitIdxEquiv (sys.inputIdx h) (Sum.inl 0)) *
              A (splitIdxEquiv (sys.inputIdx h) (Sum.inl 0)) j = 0 := by simp [splitIdxEquiv, z]
          rw [h0, zero_add]
          exact Finset.sum_congr rfl fun x _ ↦ by simp [splitIdxEquiv, z, A, x.2]
        rw [hsum]; exact congr_fun hz₂ j
      · rw [Matrix.vecMul_fromCols, Sum.elim_inr, Pi.zero_apply, Matrix.vecMul, dotProduct,
          Fin.eq_zero j]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hi : i = sys.inputIdx h
        · simp [z, hi]
        · rw [B_realization_eq_zero h (canonicalMatrix_mem_patternClass sys.B) hi, mul_zero]
    have hzero := hrank T hT z hz
    ext ⟨i, hi⟩; simpa [z, hi] using congr_fun hzero i
  · intro hrank T hT z hz
    have hblocks := mem_patternClass_fromCols_iff.mp hT
    rw [← Matrix.fromCols_toCols T, Matrix.vecMul_fromCols] at hz
    have hzA : z ᵥ* T.toCols₁ = 0 := funext fun j ↦ by simpa using congr_fun hz (Sum.inl j)
    have hzB : z ᵥ* T.toCols₂ = 0 := funext fun j ↦ by simpa using congr_fun hz (Sum.inr j)
    have hzB0 := congr_fun hzB 0
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hzB0
    rw [Finset.sum_eq_single (sys.inputIdx h)] at hzB0
    · have hz_idx : z (sys.inputIdx h) = 0 :=
        (mul_eq_zero.mp hzB0).resolve_right (B_inputIdx_ne_zero h hblocks.2)
      let A₂ : Matrix {i : Fin n // i ≠ sys.inputIdx h} (Fin n) ℝ :=
        T.toCols₁.submatrix Subtype.val id
      have hA₂ : A₂ ∈ patternClass (sys.otherRows h) :=
        fun ⟨i, _⟩ j ↦ (mem_patternClass_iff.mp hblocks.1) i j
      let z₂ : {i : Fin n // i ≠ sys.inputIdx h} → ℝ := fun i ↦ z i.1
      have hz₂ : z₂ ᵥ* A₂ = 0 := by
        ext j; have hAj := congr_fun hzA j
        simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hAj ⊢
        have hsum : (∑ i : Fin n, z i * T.toCols₁ i j) =
            ∑ i : {i : Fin n // i ≠ sys.inputIdx h}, z₂ i * A₂ i j := by
          rw [← (splitIdxEquiv (sys.inputIdx h)).sum_comp, Fintype.sum_sum_type, Fin.sum_univ_one]
          have h0 : z (splitIdxEquiv (sys.inputIdx h) (Sum.inl 0)) *
              T.toCols₁ (splitIdxEquiv (sys.inputIdx h) (Sum.inl 0)) j = 0 := by
            simp [splitIdxEquiv, hz_idx]
          rw [h0, zero_add]; rfl
        rw [← hsum]; exact hAj
      have hz2_zero := hrank A₂ hA₂ z₂ hz₂
      ext i
      by_cases hi : i = sys.inputIdx h <;> [exact hi ▸ hz_idx; exact congr_fun hz2_zero ⟨i, hi⟩]
    · intro i _ hi; rw [B_realization_eq_zero h hblocks.2 hi, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-! ### 2. Properties `(S1)`–`(S4)` and unique classification `(C1)`–`(C6)` -/

/-- Property `(S1)`: $\mathcal{A}_{k,1}$ is pattern-independent of
$\mathrm{col}(\mathcal{A}_{k,2}, \mathcal{C}_k)$. -/
def SisoNode.SatisfiesS1 {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar) : Prop :=
  IsPatternIndependent (sys.inputRow h) (Matrix.fromRows (sys.otherRows h) sys.C)

/-- Definitional unfolding of `SisoNode.SatisfiesS1`. -/
lemma SisoNode.satisfiesS1_def {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar) :
    sys.SatisfiesS1 h =
      IsPatternIndependent (sys.inputRow h) (Matrix.fromRows (sys.otherRows h) sys.C) := rfl

/-- Property `(S2)`: $\mathcal{A}_{k,1}$ is pattern-independent of $\mathcal{A}_{k,2}$. -/
def SisoNode.SatisfiesS2 {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar) : Prop :=
  IsPatternIndependent (sys.inputRow h) (sys.otherRows h)

/-- Definitional unfolding of `SisoNode.SatisfiesS2`. -/
lemma SisoNode.satisfiesS2_def {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar) :
    sys.SatisfiesS2 h = IsPatternIndependent (sys.inputRow h) (sys.otherRows h) := rfl

/-- Property `(S3)`: $\mathcal{C}_k$ is pattern-independent of $\mathcal{A}_k$, formulated via
`Matrix.fromRows (sys.inputRow h) (sys.otherRows h)` (see `satisfiesS3_iff`). -/
def SisoNode.SatisfiesS3 {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar) : Prop :=
  IsPatternIndependent sys.C (Matrix.fromRows (sys.inputRow h) (sys.otherRows h))

/-- Definitional unfolding of `SisoNode.SatisfiesS3`. -/
lemma SisoNode.satisfiesS3_def {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar) :
    sys.SatisfiesS3 h =
      IsPatternIndependent sys.C (Matrix.fromRows (sys.inputRow h) (sys.otherRows h)) := rfl

/-- Equivalent formulation of `SatisfiesS3` directly in terms of `sys.A`. -/
theorem SisoNode.satisfiesS3_iff {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar) :
    sys.SatisfiesS3 h ↔ IsPatternIndependent sys.C sys.A := by
  rw [satisfiesS3_def, ← submatrix_splitIdxEquiv_A sys h]
  exact isPatternIndependent_submatrix_row_iff (splitIdxEquiv (sys.inputIdx h)) sys.C sys.A

/-- Property `(S4)`: $\mathcal{C}_k$ is pattern-independent of $\mathcal{A}_{k,2}$. -/
def SisoNode.SatisfiesS4 {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar) : Prop :=
  IsPatternIndependent sys.C (sys.otherRows h)

/-- Definitional unfolding of `SisoNode.SatisfiesS4`. -/
lemma SisoNode.satisfiesS4_def {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar) :
    sys.SatisfiesS4 h = IsPatternIndependent sys.C (sys.otherRows h) := rfl

/-- Property `(S1)` implies property `(S2)`. -/
theorem SisoNode.SatisfiesS1.satisfiesS2 {n : ℕ} {sys : SisoNode n} {h : sys.IsUnitStar}
    (h1 : sys.SatisfiesS1 h) : sys.SatisfiesS2 h := by
  rw [satisfiesS1_def, isPatternIndependent_def] at h1
  rw [satisfiesS2_def, isPatternIndependent_def]
  intro M hM N hN z₁ z₂ hz
  refine h1 M hM (Matrix.fromRows N (canonicalMatrix ℝ sys.C))
    (fromRows_mem_patternClass_iff.mpr ⟨hN, canonicalMatrix_mem_patternClass sys.C⟩)
    z₁ (Sum.elim z₂ 0) ?_
  rw [Matrix.vecMul_fromRows, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_vecMul, add_zero]
  exact hz

/-- Property `(S3)` implies property `(S4)`. -/
theorem SisoNode.SatisfiesS3.satisfiesS4 {n : ℕ} {sys : SisoNode n} {h : sys.IsUnitStar}
    (h3 : sys.SatisfiesS3 h) : sys.SatisfiesS4 h := by
  rw [satisfiesS3_def, isPatternIndependent_def] at h3
  rw [satisfiesS4_def, isPatternIndependent_def]
  intro M hM N hN z₁ z₂ hz
  refine h3 M hM (Matrix.fromRows (canonicalMatrix ℝ (sys.inputRow h)) N)
    (fromRows_mem_patternClass_iff.mpr ⟨canonicalMatrix_mem_patternClass _, hN⟩)
    z₁ (Sum.elim 0 z₂) ?_
  rw [Matrix.vecMul_fromRows, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_vecMul, zero_add]
  exact hz

/-- Under full row rank of $[\mathcal{A}_k\;\mathcal{B}_k]$, property `(S2)` holds if and only
if $\mathcal{A}_k$ has full row rank. -/
theorem SisoNode.satisfiesS2_iff_hasFullRowRank {n : ℕ} {sys : SisoNode n} (h : sys.IsUnitStar)
    (hrank : HasFullRowRank (Matrix.fromCols sys.A sys.B)) :
    sys.SatisfiesS2 h ↔ HasFullRowRank sys.A := by
  have hrank2 : HasFullRowRank (sys.otherRows h) :=
    (sys.hasFullRowRank_fromCols_iff_otherRows h).mp hrank
  rw [← hasFullRowRank_submatrix_iff (splitIdxEquiv (sys.inputIdx h)) (Equiv.refl (Fin n)) sys.A]
  simp_rw [Equiv.coe_refl, submatrix_splitIdxEquiv_A sys h]
  rw [satisfiesS2_def, isPatternIndependent_iff_fromRows, hasFullRowRank_iff_forall_vecMul_eq_zero]
  constructor
  · intro h2 T hT z hz
    have hz0 := h2 T hT z hz; have hblocks := mem_patternClass_fromRows_iff.mp hT
    rw [← Matrix.fromRows_toRows T, Matrix.vecMul_fromRows] at hz
    have htop : (z ∘ Sum.inl) ᵥ* T.toRows₁ = 0 := by ext j; simp [Matrix.vecMul, dotProduct, hz0]
    rw [htop, zero_add] at hz
    have hbot := (hasFullRowRank_iff_forall_vecMul_eq_zero (sys.otherRows h)).mp hrank2
      T.toRows₂ hblocks.2 (z ∘ Sum.inr) hz
    ext (i | i) <;> [exact (Fin.eq_zero i) ▸ hz0; exact congr_fun hbot i]
  · intro hfull T hT z hz; exact congr_fun (hfull T hT z hz) (Sum.inl 0)

private lemma vecMul_surjective_of_injective {p q : Type*} [Fintype p] [Fintype q]
    (hcard : Fintype.card p = Fintype.card q) {M : Matrix p q ℝ}
    (hinj : Function.Injective M.vecMul) : Function.Surjective M.vecMul := by
  have hker : LinearMap.ker M.vecMulLinear = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hker0 : Module.finrank ℝ (LinearMap.ker M.vecMulLinear) = 0 :=
    Submodule.finrank_eq_zero.mpr hker
  have hdim := LinearMap.finrank_range_add_finrank_ker M.vecMulLinear
  have hq : Module.finrank ℝ (q → ℝ) = Fintype.card q := Module.finrank_fintype_fun_eq_card ℝ
  rw [hker0, add_zero, Module.finrank_fintype_fun_eq_card, hcard, ← hq] at hdim
  have htop : LinearMap.range M.vecMulLinear = ⊤ := Submodule.eq_top_of_finrank_eq hdim
  intro y; have hy : y ∈ LinearMap.range M.vecMulLinear := htop ▸ Submodule.mem_top
  simpa [Matrix.coe_vecMulLinear] using hy

/-- Properties `(S2)` and `(S3)` are mutually exclusive whenever $[\mathcal{A}_k\;\mathcal{B}_k]$
has full row rank. -/
theorem SisoNode.not_satisfiesS2_and_satisfiesS3 {n : ℕ} {sys : SisoNode n}
    (h : sys.IsUnitStar) (hrank : HasFullRowRank (Matrix.fromCols sys.A sys.B)) :
    ¬ (sys.SatisfiesS2 h ∧ sys.SatisfiesS3 h) := by
  rintro ⟨h2, h3⟩
  have hfullA : HasFullRowRank sys.A := (sys.satisfiesS2_iff_hasFullRowRank h hrank).mp h2
  rw [hasFullRowRank_def] at hfullA
  let A : Matrix (Fin n) (Fin n) ℝ := canonicalMatrix ℝ sys.A
  let C : Matrix (Fin 1) (Fin n) ℝ := canonicalMatrix ℝ sys.C
  have hsurj : Function.Surjective A.vecMul :=
    vecMul_surjective_of_injective rfl (hfullA A (canonicalMatrix_mem_patternClass sys.A))
  obtain ⟨z, hz⟩ := hsurj (-(C 0))
  have hz' : z ᵥ* A = -(C 0) := hz
  have h3' := (sys.satisfiesS3_iff h).mp h3
  rw [isPatternIndependent_def] at h3'
  have hsum : (1 : ℝ) • C 0 + z ᵥ* A = 0 := by rw [one_smul, hz', add_neg_cancel]
  exact one_ne_zero (h3' C (canonicalMatrix_mem_patternClass sys.C)
    A (canonicalMatrix_mem_patternClass sys.A) 1 z hsum)

/-- Properties `(S1)` and `(S4)` are mutually exclusive whenever $[\mathcal{A}_k\;\mathcal{B}_k]$
has full row rank. -/
theorem SisoNode.not_satisfiesS1_and_satisfiesS4 {n : ℕ} {sys : SisoNode n}
    (h : sys.IsUnitStar) (hrank : HasFullRowRank (Matrix.fromCols sys.A sys.B)) :
    ¬ (sys.SatisfiesS1 h ∧ sys.SatisfiesS4 h) := by
  rintro ⟨h1, h4⟩
  have hrank2 : HasFullRowRank (sys.otherRows h) :=
    (sys.hasFullRowRank_fromCols_iff_otherRows h).mp hrank
  rw [hasFullRowRank_iff_forall_vecMul_eq_zero] at hrank2
  rw [satisfiesS4_def, isPatternIndependent_def] at h4
  let A₂ : Matrix {i : Fin n // i ≠ sys.inputIdx h} (Fin n) ℝ :=
    canonicalMatrix ℝ (sys.otherRows h)
  let C : Matrix (Fin 1) (Fin n) ℝ := canonicalMatrix ℝ sys.C
  let A₁ : Matrix (Fin 1) (Fin n) ℝ := canonicalMatrix ℝ (sys.inputRow h)
  let T : Matrix ({i : Fin n // i ≠ sys.inputIdx h} ⊕ Fin 1) (Fin n) ℝ := Matrix.fromRows A₂ C
  have hinj : Function.Injective T.vecMul := by
    rw [← Matrix.coe_vecMulLinear, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz; simp only [LinearMap.mem_ker, Matrix.coe_vecMulLinear] at hz
    rw [Matrix.vecMul_fromRows] at hz
    have hC0 : (z ∘ Sum.inr) ᵥ* C = z (Sum.inr 0) • C 0 := by
      ext j; simp [Matrix.vecMul, dotProduct]
    have h4sum : z (Sum.inr 0) • C 0 + (z ∘ Sum.inl) ᵥ* A₂ = 0 := by rw [add_comm, ← hC0]; exact hz
    have hzinr : z (Sum.inr 0) = 0 := h4 C (canonicalMatrix_mem_patternClass sys.C)
      A₂ (canonicalMatrix_mem_patternClass _) (z (Sum.inr 0)) (z ∘ Sum.inl) h4sum
    rw [hzinr, zero_smul, zero_add] at h4sum
    have hzinl := hrank2 A₂ (canonicalMatrix_mem_patternClass _) (z ∘ Sum.inl) h4sum
    ext (i | i) <;> [exact congr_fun hzinl i; exact (Fin.eq_zero i) ▸ hzinr]
  have hcard : Fintype.card ({i : Fin n // i ≠ sys.inputIdx h} ⊕ Fin 1) = Fintype.card (Fin n) :=
    Fintype.card_congr ((Equiv.sumComm _ _).trans (splitIdxEquiv (sys.inputIdx h)))
  obtain ⟨z₂, hz₂⟩ := vecMul_surjective_of_injective hcard hinj (-(A₁ 0))
  have hz₂' : z₂ ᵥ* T = -(A₁ 0) := hz₂
  rw [satisfiesS1_def, isPatternIndependent_def] at h1
  have hsum : (1 : ℝ) • A₁ 0 + z₂ ᵥ* T = 0 := by rw [one_smul, hz₂', add_neg_cancel]
  exact one_ne_zero (h1 A₁ (canonicalMatrix_mem_patternClass _) T
    (fromRows_mem_patternClass_iff.mpr
      ⟨canonicalMatrix_mem_patternClass _, canonicalMatrix_mem_patternClass _⟩)
    1 z₂ hsum)

/-- Every $1$-dimensional SISO node satisfying `IsUnitStar` has full row rank for
$[\mathcal{A}_k\;\mathcal{B}_k]$. -/
theorem SisoNode.hasFullRowRank_of_dim_one {sys : SisoNode 1} (h : sys.IsUnitStar) :
    HasFullRowRank (Matrix.fromCols sys.A sys.B) := by
  rw [sys.hasFullRowRank_fromCols_iff_otherRows h, hasFullRowRank_iff_forall_vecMul_eq_zero]
  intro _ _ z _; ext ⟨i, hi⟩; exact absurd (Subsingleton.elim i (sys.inputIdx h)) hi

/-- Every $1$-dimensional SISO node satisfying `IsUnitStar` satisfies `(S4)`. -/
theorem SisoNode.satisfiesS4_of_dim_one {sys : SisoNode 1} (h : sys.IsUnitStar) :
    sys.SatisfiesS4 h := by
  rw [satisfiesS4_def, isPatternIndependent_def]
  intro M hM _ _ z₁ z₂ hz
  have hz2 : z₂ = 0 := by ext ⟨i, hi⟩; exact absurd (Subsingleton.elim i (sys.inputIdx h)) hi
  rw [hz2, Matrix.zero_vecMul, add_zero] at hz
  have hcomp := congr_fun hz (sys.outputIdx h)
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcomp
  exact (mul_eq_zero.mp hcomp).resolve_right (C_outputIdx_ne_zero h hM)

/-- Every $1$-dimensional SISO node satisfying `IsUnitStar` fails `(S1)`. -/
theorem SisoNode.not_satisfiesS1_of_dim_one {sys : SisoNode 1} (h : sys.IsUnitStar) :
    ¬ sys.SatisfiesS1 h :=
  fun h1 ↦ sys.not_satisfiesS1_and_satisfiesS4 h (sys.hasFullRowRank_of_dim_one h)
    ⟨h1, sys.satisfiesS4_of_dim_one h⟩

/-- The six mutually exclusive classification conditions `(C1)`–`(C6)` for a SISO node. -/
inductive NodeCondition : Type
  | C1 | C2 | C3 | C4 | C5 | C6
  deriving DecidableEq, Repr

/-- Default `Inhabited` instance on `NodeCondition`. -/
instance instInhabitedNodeCondition : Inhabited NodeCondition := ⟨.C1⟩

/-- Finite enumeration of `NodeCondition`. -/
instance instFintypeNodeCondition : Fintype NodeCondition where
  elems := {.C1, .C2, .C3, .C4, .C5, .C6}
  complete x := by cases x <;> simp

/-- There are `6` node classification conditions. -/
@[simp, grind =] theorem card_nodeCondition : Fintype.card NodeCondition = 6 := rfl

/-- Classification predicate specifying when `sys` satisfies condition `c : NodeCondition`. -/
def SisoNode.SatisfiesCondition {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar) :
    NodeCondition → Prop
  | .C1 => sys.SatisfiesS1 h
  | .C2 => sys.SatisfiesS3 h
  | .C3 => sys.SatisfiesS2 h ∧ sys.SatisfiesS4 h
  | .C4 => sys.SatisfiesS2 h ∧ ¬ sys.SatisfiesS1 h ∧ ¬ sys.SatisfiesS4 h
  | .C5 => sys.SatisfiesS4 h ∧ ¬ sys.SatisfiesS2 h ∧ ¬ sys.SatisfiesS3 h
  | .C6 => ¬ sys.SatisfiesS2 h ∧ ¬ sys.SatisfiesS4 h

/-- Simplification of `SatisfiesCondition` at `.C1`. -/
@[simp] lemma SisoNode.satisfiesCondition_C1 {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar) :
    sys.SatisfiesCondition h .C1 ↔ sys.SatisfiesS1 h := Iff.rfl

/-- Simplification of `SatisfiesCondition` at `.C2`. -/
@[simp] lemma SisoNode.satisfiesCondition_C2 {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar) :
    sys.SatisfiesCondition h .C2 ↔ sys.SatisfiesS3 h := Iff.rfl

/-- Simplification of `SatisfiesCondition` at `.C3`. -/
@[simp] lemma SisoNode.satisfiesCondition_C3 {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar) :
    sys.SatisfiesCondition h .C3 ↔ sys.SatisfiesS2 h ∧ sys.SatisfiesS4 h := Iff.rfl

/-- Simplification of `SatisfiesCondition` at `.C4`. -/
@[simp] lemma SisoNode.satisfiesCondition_C4 {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar) :
    sys.SatisfiesCondition h .C4 ↔
      sys.SatisfiesS2 h ∧ ¬ sys.SatisfiesS1 h ∧ ¬ sys.SatisfiesS4 h := Iff.rfl

/-- Simplification of `SatisfiesCondition` at `.C5`. -/
@[simp] lemma SisoNode.satisfiesCondition_C5 {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar) :
    sys.SatisfiesCondition h .C5 ↔
      sys.SatisfiesS4 h ∧ ¬ sys.SatisfiesS2 h ∧ ¬ sys.SatisfiesS3 h := Iff.rfl

/-- Simplification of `SatisfiesCondition` at `.C6`. -/
@[simp] lemma SisoNode.satisfiesCondition_C6 {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar) :
    sys.SatisfiesCondition h .C6 ↔ ¬ sys.SatisfiesS2 h ∧ ¬ sys.SatisfiesS4 h := Iff.rfl

/-- Under `IsUnitStar` and full row rank of $[\mathcal{A}_k\;\mathcal{B}_k]$, every SISO node
satisfies **exactly one** of the six conditions `(C1)`–`(C6)`. -/
theorem SisoNode.existsUnique_satisfiesCondition {n : ℕ} {sys : SisoNode n}
    (h : sys.IsUnitStar) (hrank : HasFullRowRank (Matrix.fromCols sys.A sys.B)) :
    ∃! c : NodeCondition, sys.SatisfiesCondition h c := by
  have h23 := sys.not_satisfiesS2_and_satisfiesS3 h hrank
  have h14 := sys.not_satisfiesS1_and_satisfiesS4 h hrank
  have h12 : sys.SatisfiesS1 h → sys.SatisfiesS2 h := SisoNode.SatisfiesS1.satisfiesS2
  have h34 : sys.SatisfiesS3 h → sys.SatisfiesS4 h := SisoNode.SatisfiesS3.satisfiesS4
  by_cases h1 : sys.SatisfiesS1 h
  · refine ⟨.C1, h1, fun c' hc' ↦ ?_⟩; cases c' <;> simp at hc' <;> tauto
  · by_cases h3 : sys.SatisfiesS3 h
    · refine ⟨.C2, h3, fun c' hc' ↦ ?_⟩; cases c' <;> simp at hc' <;> tauto
    · by_cases h2 : sys.SatisfiesS2 h
      · by_cases h4 : sys.SatisfiesS4 h
        · refine ⟨.C3, ⟨h2, h4⟩, fun c' hc' ↦ ?_⟩; cases c' <;> simp at hc' <;> tauto
        · refine ⟨.C4, ⟨h2, h1, h4⟩, fun c' hc' ↦ ?_⟩; cases c' <;> simp at hc' <;> tauto
      · by_cases h4 : sys.SatisfiesS4 h
        · refine ⟨.C5, ⟨h4, h2, h3⟩, fun c' hc' ↦ ?_⟩; cases c' <;> simp at hc' <;> tauto
        · refine ⟨.C6, ⟨h2, h4⟩, fun c' hc' ↦ ?_⟩; cases c' <;> simp at hc' <;> tauto

/-- The unique `NodeCondition` satisfied by `sys`. -/
noncomputable def SisoNode.conditionOf {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar)
    (hrank : HasFullRowRank (Matrix.fromCols sys.A sys.B)) : NodeCondition :=
  Classical.choose (sys.existsUnique_satisfiesCondition h hrank).exists

/-- Specification of `SisoNode.conditionOf`: `sys` satisfies `sys.conditionOf h hrank`. -/
lemma SisoNode.conditionOf_spec {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar)
    (hrank : HasFullRowRank (Matrix.fromCols sys.A sys.B)) :
    sys.SatisfiesCondition h (sys.conditionOf h hrank) :=
  Classical.choose_spec (sys.existsUnique_satisfiesCondition h hrank).exists

/-- Equivalence characterizing `sys.conditionOf h hrank = c`. -/
lemma SisoNode.conditionOf_eq_iff {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar)
    (hrank : HasFullRowRank (Matrix.fromCols sys.A sys.B)) {c : NodeCondition} :
    sys.conditionOf h hrank = c ↔ sys.SatisfiesCondition h c :=
  ⟨fun heq ↦ heq ▸ sys.conditionOf_spec h hrank,
   fun hc ↦ (sys.existsUnique_satisfiesCondition h hrank).unique
     (sys.conditionOf_spec h hrank) hc⟩

/-! ### 3. Standard node systems (`standardNode`) and 2D auxiliary nodes (`auxDimTwoNode`) -/

/-- State-space dimension of the canonical standard node system for condition `c`: `2` for
`C1`, `C4`, `C6` and `1` for `C2`, `C3`, `C5`. -/
@[reducible] def NodeCondition.stdDim : NodeCondition → ℕ
  | .C1 | .C4 | .C6 => 2
  | .C2 | .C3 | .C5 => 1

/-- Standard dimension for `.C1` is `2`. -/
@[grind =] lemma NodeCondition.stdDim_C1 : NodeCondition.C1.stdDim = 2 := rfl

/-- Standard dimension for `.C2` is `1`. -/
@[grind =] lemma NodeCondition.stdDim_C2 : NodeCondition.C2.stdDim = 1 := rfl

/-- Standard dimension for `.C3` is `1`. -/
@[grind =] lemma NodeCondition.stdDim_C3 : NodeCondition.C3.stdDim = 1 := rfl

/-- Standard dimension for `.C4` is `2`. -/
@[grind =] lemma NodeCondition.stdDim_C4 : NodeCondition.C4.stdDim = 2 := rfl

/-- Standard dimension for `.C5` is `1`. -/
@[grind =] lemma NodeCondition.stdDim_C5 : NodeCondition.C5.stdDim = 1 := rfl

/-- Standard dimension for `.C6` is `2`. -/
@[grind =] lemma NodeCondition.stdDim_C6 : NodeCondition.C6.stdDim = 2 := rfl

/-- Every standard node dimension is strictly positive. -/
lemma NodeCondition.stdDim_pos (c : NodeCondition) : 0 < c.stdDim := by cases c <;> decide

/-- Every standard node dimension is at most `2`. -/
lemma NodeCondition.stdDim_le_two (c : NodeCondition) : c.stdDim ≤ 2 := by cases c <;> decide

/-- Canonical $1$- or $2$-dimensional standard SISO node system for each condition `(C1)`–`(C6)`. -/
def standardNode : (c : NodeCondition) → SisoNode c.stdDim
  | .C1 =>
    { A := Matrix.of ![![0, .star], ![.star, 0]]
      B := Matrix.of ![![.star], ![0]]
      C := Matrix.of ![![.star, 0]] }
  | .C2 =>
    { A := Matrix.of ![![0]], B := Matrix.of ![![.star]], C := Matrix.of ![![.star]] }
  | .C3 =>
    { A := Matrix.of ![![.star]], B := Matrix.of ![![.star]], C := Matrix.of ![![.star]] }
  | .C4 =>
    { A := Matrix.of ![![0, .star], ![.star, .qmark]]
      B := Matrix.of ![![.star], ![0]]
      C := Matrix.of ![![.star, 0]] }
  | .C5 =>
    { A := Matrix.of ![![.qmark]], B := Matrix.of ![![.star]], C := Matrix.of ![![.star]] }
  | .C6 =>
    { A := Matrix.of ![![0, 0], ![.star, 0]]
      B := Matrix.of ![![.star], ![0]]
      C := Matrix.of ![![.star, 0]] }

/-- $2$-dimensional auxiliary SISO node system for each condition `(C1)`–`(C6)`, matching
`standardNode` on `C1`, `C4`, `C6` and lifting `C2`, `C3`, `C5` to dimension `2`. -/
def auxDimTwoNode : NodeCondition → SisoNode 2
  | .C1 => standardNode .C1
  | .C2 =>
    { A := Matrix.of ![![0, 0], ![.star, .star]]
      B := Matrix.of ![![.star], ![0]]
      C := Matrix.of ![![.star, 0]] }
  | .C3 =>
    { A := Matrix.of ![![.star, 0], ![.star, .star]]
      B := Matrix.of ![![.star], ![0]]
      C := Matrix.of ![![.star, 0]] }
  | .C4 => standardNode .C4
  | .C5 =>
    { A := Matrix.of ![![.qmark, 0], ![.star, .star]]
      B := Matrix.of ![![.star], ![0]]
      C := Matrix.of ![![.star, 0]] }
  | .C6 => standardNode .C6

private lemma isUnitStar_dimOne {sys : SisoNode 1}
    (hB : sys.B = Matrix.of ![![.star]]) (hC : sys.C = Matrix.of ![![.star]]) : sys.IsUnitStar :=
  ⟨fun j ↦ ⟨0, by simp [hB, Fin.eq_zero j], fun i' hi' ↦ absurd (Fin.eq_zero i') hi'⟩,
   fun i ↦ ⟨0, by simp [hC, Fin.eq_zero i], fun j' hj' ↦ absurd (Fin.eq_zero j') hj'⟩⟩

private lemma isUnitStar_dimTwo {sys : SisoNode 2}
    (hB : sys.B = Matrix.of ![![.star], ![0]])
    (hC : sys.C = Matrix.of ![![.star, 0]]) : sys.IsUnitStar := by
  constructor
  · intro j; rw [Fin.eq_zero j]; refine ⟨0, by simp [hB], fun i' hi' ↦ ?_⟩
    fin_cases i' <;> [exact absurd rfl hi'; simp [hB]]
  · intro i; rw [Fin.eq_zero i]; refine ⟨0, by simp [hC], fun j' hj' ↦ ?_⟩
    fin_cases j' <;> [exact absurd rfl hj'; simp [hC]]

private lemma hasFullRowRank_dimTwo_of_star {sys : SisoNode 2} (h : sys.IsUnitStar)
    (hB : sys.B 0 0 = .star) (hA : sys.A 1 0 = .star) :
    HasFullRowRank (Matrix.fromCols sys.A sys.B) := by
  rw [sys.hasFullRowRank_fromCols_iff_otherRows h, hasFullRowRank_iff_forall_vecMul_eq_zero]
  intro M hM z hz
  have hidx : sys.inputIdx h = 0 := (sys.eq_inputIdx_of_star h hB).symm
  have huniq : ∀ x : {i : Fin 2 // i ≠ sys.inputIdx h}, x = ⟨1, by simp [hidx]⟩ := by
    rintro ⟨i, hi⟩; fin_cases i <;> [exact absurd hidx.symm hi; rfl]
  let x₁ : {i : Fin 2 // i ≠ sys.inputIdx h} := ⟨1, by simp [hidx]⟩
  have hz0 := congr_fun hz 0
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hz0
  rw [Finset.sum_eq_single x₁] at hz0
  · have hm : (sys.A 1 0).Matches (M x₁ 0) := (mem_patternClass_iff.mp hM) x₁ 0
    rw [hA, PatternEntry.matches_star] at hm
    have zx1 : z x₁ = 0 := (mul_eq_zero.mp hz0).resolve_right hm
    ext x; rw [huniq x]; exact zx1
  · intro y _ hy; exact absurd (huniq y) hy
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma hasFullRowRank_diagModify_dimTwo_of_star {sys : SisoNode 2} (h : sys.IsUnitStar)
    (hB : sys.B 0 0 = .star) (hA : sys.A 1 0 = .star) :
    HasFullRowRank (Matrix.fromCols (diagModify sys.A) sys.B) := by
  rw [← sys.diagModify_A, ← sys.diagModify_B]
  exact hasFullRowRank_dimTwo_of_star (sys.isUnitStar_diagModify_iff.mpr h) hB
    (by rw [sys.diagModify_A, diagModify_apply_offDiag _ (by decide)]; exact hA)

/-- Every standard node system `standardNode c` satisfies `IsUnitStar`. -/
theorem isUnitStar_standardNode (c : NodeCondition) : (standardNode c).IsUnitStar := by
  cases c
  · exact isUnitStar_dimTwo rfl rfl
  · exact isUnitStar_dimOne rfl rfl
  · exact isUnitStar_dimOne rfl rfl
  · exact isUnitStar_dimTwo rfl rfl
  · exact isUnitStar_dimOne rfl rfl
  · exact isUnitStar_dimTwo rfl rfl

/-- Every standard node system `standardNode c` has full row rank for
$[\hat{\mathcal{A}}\;\hat{\mathcal{B}}]$. -/
theorem hasFullRowRank_standardNode (c : NodeCondition) :
    HasFullRowRank (Matrix.fromCols (standardNode c).A (standardNode c).B) := by
  cases c
  · exact hasFullRowRank_dimTwo_of_star (isUnitStar_standardNode .C1) rfl rfl
  · exact SisoNode.hasFullRowRank_of_dim_one (isUnitStar_standardNode .C2)
  · exact SisoNode.hasFullRowRank_of_dim_one (isUnitStar_standardNode .C3)
  · exact hasFullRowRank_dimTwo_of_star (isUnitStar_standardNode .C4) rfl rfl
  · exact SisoNode.hasFullRowRank_of_dim_one (isUnitStar_standardNode .C5)
  · exact hasFullRowRank_dimTwo_of_star (isUnitStar_standardNode .C6) rfl rfl

/-- The diagonal modification of every standard node system has full row rank. -/
theorem hasFullRowRank_diagModify_standardNode (c : NodeCondition) :
    HasFullRowRank (Matrix.fromCols (diagModify (standardNode c).A) (standardNode c).B) := by
  cases c
  · exact hasFullRowRank_diagModify_dimTwo_of_star (isUnitStar_standardNode .C1) rfl rfl
  · exact (standardNode .C2).diagModify.hasFullRowRank_of_dim_one
      ((standardNode .C2).isUnitStar_diagModify_iff.mpr (isUnitStar_standardNode .C2))
  · exact (standardNode .C3).diagModify.hasFullRowRank_of_dim_one
      ((standardNode .C3).isUnitStar_diagModify_iff.mpr (isUnitStar_standardNode .C3))
  · exact hasFullRowRank_diagModify_dimTwo_of_star (isUnitStar_standardNode .C4) rfl rfl
  · exact (standardNode .C5).diagModify.hasFullRowRank_of_dim_one
      ((standardNode .C5).isUnitStar_diagModify_iff.mpr (isUnitStar_standardNode .C5))
  · exact hasFullRowRank_diagModify_dimTwo_of_star (isUnitStar_standardNode .C6) rfl rfl

/-- Every 2D auxiliary node system `auxDimTwoNode c` satisfies `IsUnitStar`. -/
theorem isUnitStar_auxDimTwoNode (c : NodeCondition) : (auxDimTwoNode c).IsUnitStar := by
  cases c <;> exact isUnitStar_dimTwo rfl rfl

/-- Every 2D auxiliary node system `auxDimTwoNode c` has full row rank. -/
theorem hasFullRowRank_auxDimTwoNode (c : NodeCondition) :
    HasFullRowRank (Matrix.fromCols (auxDimTwoNode c).A (auxDimTwoNode c).B) := by
  cases c <;> exact hasFullRowRank_dimTwo_of_star (isUnitStar_auxDimTwoNode _) rfl rfl

/-- The diagonal modification of every 2D auxiliary node system has full row rank. -/
theorem hasFullRowRank_diagModify_auxDimTwoNode (c : NodeCondition) :
    HasFullRowRank (Matrix.fromCols (diagModify (auxDimTwoNode c).A) (auxDimTwoNode c).B) := by
  cases c <;> exact hasFullRowRank_diagModify_dimTwo_of_star (isUnitStar_auxDimTwoNode _) rfl rfl

private lemma vecMul_otherRows_dimTwo {sys : SisoNode 2} (h : sys.IsUnitStar)
    (hidx : sys.inputIdx h = 0) (z₂ : {i : Fin 2 // i ≠ sys.inputIdx h} → ℝ)
    (N : Matrix {i : Fin 2 // i ≠ sys.inputIdx h} (Fin 2) ℝ) (j : Fin 2) :
    (z₂ ᵥ* N) j = z₂ ⟨1, by simp [hidx]⟩ * N ⟨1, by simp [hidx]⟩ j := by
  let x₁ : {i : Fin 2 // i ≠ sys.inputIdx h} := ⟨1, by simp [hidx]⟩
  simp only [Matrix.vecMul, dotProduct]
  refine Finset.sum_eq_single x₁ (fun ⟨i, hi⟩ _ hy ↦ ?_) (fun hm ↦ absurd (Finset.mem_univ _) hm)
  fin_cases i <;> [exact absurd hidx.symm hi; exact absurd rfl hy]

private lemma satisfiesS4_dimTwo_of_star {sys : SisoNode 2} (h : sys.IsUnitStar)
    (hB : sys.B 0 0 = .star) (hA11 : sys.A 1 1 = .star)
    (hC0 : sys.C 0 0 = .star) (hC1 : sys.C 0 1 = 0) : sys.SatisfiesS4 h := by
  have hidx : sys.inputIdx h = 0 := (sys.eq_inputIdx_of_star h hB).symm
  rw [SisoNode.satisfiesS4_def, isPatternIndependent_def]
  intro M hM N hN z₁ z₂ hz
  let x₁ : {i : Fin 2 // i ≠ sys.inputIdx h} := ⟨1, by simp [hidx]⟩
  have hsum1 := congr_fun hz 1; have hsum0 := congr_fun hz 0
  have hM01 : M 0 1 = 0 := by
    have hm := (mem_patternClass_iff.mp hM) 0 1; rwa [hC1, PatternEntry.matches_zero] at hm
  have hM00 : M 0 0 ≠ 0 := by
    have hm := (mem_patternClass_iff.mp hM) 0 0; rwa [hC0, PatternEntry.matches_star] at hm
  have hN11 : N x₁ 1 ≠ 0 := by
    have hm : (sys.A 1 1).Matches (N x₁ 1) := (mem_patternClass_iff.mp hN) x₁ 1
    rwa [hA11, PatternEntry.matches_star] at hm
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hM01, mul_zero, zero_add,
    vecMul_otherRows_dimTwo h hidx z₂ N 1, vecMul_otherRows_dimTwo h hidx z₂ N 0,
    Pi.zero_apply] at hsum1 hsum0
  have zx1 : z₂ x₁ = 0 := (mul_eq_zero.mp hsum1).resolve_right hN11
  rw [zx1, zero_mul, add_zero] at hsum0
  exact (mul_eq_zero.mp hsum0).resolve_right hM00

private lemma not_satisfiesS2_dimTwo_clean {sys : SisoNode 2} (h : sys.IsUnitStar)
    (hB : sys.B 0 0 = .star) (hA00 : (sys.A 0 0).Matches (0 : ℝ)) (hA01 : sys.A 0 1 = 0) :
    ¬ sys.SatisfiesS2 h := by
  have hidx : sys.inputIdx h = 0 := (sys.eq_inputIdx_of_star h hB).symm
  intro h2; rw [SisoNode.satisfiesS2_def, isPatternIndependent_def] at h2
  let M : Matrix (Fin 1) (Fin 2) ℝ := 0
  have hM : M ∈ patternClass (sys.inputRow h) := fun i j ↦ by
    rw [Fin.eq_zero i]; change (sys.A (sys.inputIdx h) j).Matches (0 : ℝ); rw [hidx]
    fin_cases j <;> [exact hA00; simp [hA01]]
  exact one_ne_zero (h2 M hM _ (canonicalMatrix_mem_patternClass _) 1 0 (by ext j; simp [M]))

private lemma not_satisfiesS4_dimTwo_clean {sys : SisoNode 2} (h : sys.IsUnitStar)
    (hB : sys.B 0 0 = .star) (hC0 : sys.C 0 0 = .star) (hC1 : sys.C 0 1 = 0)
    (hA10 : sys.A 1 0 = .star) (hA11 : (sys.A 1 1).Matches (0 : ℝ)) : ¬ sys.SatisfiesS4 h := by
  have hidx : sys.inputIdx h = 0 := (sys.eq_inputIdx_of_star h hB).symm
  intro h4; rw [SisoNode.satisfiesS4_def, isPatternIndependent_def] at h4
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  let N₂ : Matrix {i : Fin 2 // i ≠ sys.inputIdx h} (Fin 2) ℝ :=
    Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hC : C ∈ patternClass sys.C := fun i j ↦ by
    rw [Fin.eq_zero i]; fin_cases j <;> simp [C, hC0, hC1]
  have hN₂ : N₂ ∈ patternClass (sys.otherRows h) := by
    rintro ⟨i, hi⟩ j; have hi1 : i = 1 := by fin_cases i <;> [exact absurd hidx.symm hi; rfl]
    subst hi1; change (sys.A 1 j).Matches (if j = 0 then 1 else 0)
    fin_cases j <;> [simp [hA10]; simpa using hA11]
  have hz : (1 : ℝ) • C 0 + (fun _ ↦ (-1 : ℝ)) ᵥ* N₂ = 0 := by
    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      vecMul_otherRows_dimTwo h hidx (fun _ ↦ (-1 : ℝ)) N₂ j, Pi.zero_apply]
    fin_cases j <;> simp [C, N₂]
  exact one_ne_zero (h4 C hC N₂ hN₂ 1 _ hz)

/-- Every standard node system `standardNode c` satisfies classification condition `c`. -/
theorem satisfiesCondition_standardNode (c : NodeCondition) :
    (standardNode c).SatisfiesCondition (isUnitStar_standardNode c) c := by
  cases c
  · have h := isUnitStar_standardNode .C1
    have hidx : (standardNode .C1).inputIdx h = 0 :=
      ((standardNode .C1).eq_inputIdx_of_star h rfl).symm
    rw [SisoNode.satisfiesCondition_C1, SisoNode.satisfiesS1_def, isPatternIndependent_def]
    intro M hM N hN z₁ z₂ hz
    have hm : ((standardNode .C1).A ((standardNode .C1).inputIdx h) 1).Matches (M 0 1) :=
      (mem_patternClass_iff.mp hM) 0 1
    rw [hidx] at hm
    have hM01 : M 0 1 ≠ 0 := (PatternEntry.matches_star (M 0 1)).mp hm
    have hN1 : ∀ r, N r 1 = 0 := by
      rintro (⟨i, hi⟩ | i)
      · have hi1 : i = 1 := by fin_cases i <;> [exact absurd hidx.symm hi; rfl]
        subst hi1
        exact (PatternEntry.matches_zero _).mp ((mem_patternClass_iff.mp hN) (Sum.inl ⟨1, hi⟩) 1)
      · rw [Fin.eq_zero i]
        exact (PatternEntry.matches_zero _).mp ((mem_patternClass_iff.mp hN) (Sum.inr 0) 1)
    have hcomp := congr_fun hz 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct] at hcomp
    have hsum0 : (∑ r, z₂ r * N r 1) = 0 := Finset.sum_eq_zero fun r _ ↦ by rw [hN1 r, mul_zero]
    rw [hsum0, add_zero] at hcomp; exact (mul_eq_zero.mp hcomp).resolve_right hM01
  · rw [SisoNode.satisfiesCondition_C2, SisoNode.satisfiesS3_iff, isPatternIndependent_def]
    intro M hM N hN z₁ z₂ hz
    have hM00 : M 0 0 ≠ 0 := (PatternEntry.matches_star _).mp ((mem_patternClass_iff.mp hM) 0 0)
    have hN00 : N 0 0 = 0 := (PatternEntry.matches_zero _).mp ((mem_patternClass_iff.mp hN) 0 0)
    have hcomp := congr_fun hz 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hN00, mul_zero,
      add_zero, Pi.zero_apply] at hcomp
    exact (mul_eq_zero.mp hcomp).resolve_right hM00
  · have h := isUnitStar_standardNode .C3
    have hidx : (standardNode .C3).inputIdx h = 0 :=
      ((standardNode .C3).eq_inputIdx_of_star h rfl).symm
    refine ⟨?_, (standardNode .C3).satisfiesS4_of_dim_one h⟩
    rw [SisoNode.satisfiesS2_def, isPatternIndependent_def]
    intro M hM _ _ z₁ z₂ hz
    have hm : ((standardNode .C3).A ((standardNode .C3).inputIdx h) 0).Matches (M 0 0) :=
      (mem_patternClass_iff.mp hM) 0 0
    rw [hidx] at hm
    have hM00 : M 0 0 ≠ 0 := (PatternEntry.matches_star _).mp hm
    have hz2 : z₂ = 0 := by ext ⟨i, hi⟩; exact absurd (Subsingleton.elim i _) hi
    rw [hz2, Matrix.zero_vecMul, add_zero] at hz
    have hcomp := congr_fun hz 0
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcomp
    exact (mul_eq_zero.mp hcomp).resolve_right hM00
  · have h := isUnitStar_standardNode .C4
    have hidx : (standardNode .C4).inputIdx h = 0 :=
      ((standardNode .C4).eq_inputIdx_of_star h rfl).symm
    refine ⟨?_, ?_, not_satisfiesS4_dimTwo_clean h rfl rfl rfl rfl (by simp [standardNode])⟩
    · rw [SisoNode.satisfiesS2_def, isPatternIndependent_def]
      intro M hM N hN z₁ z₂ hz
      let x₁ : {i : Fin 2 // i ≠ (standardNode .C4).inputIdx h} := ⟨1, by simp [hidx]⟩
      have hm0 : ((standardNode .C4).A ((standardNode .C4).inputIdx h) 0).Matches (M 0 0) :=
        (mem_patternClass_iff.mp hM) 0 0
      have hm1 : ((standardNode .C4).A ((standardNode .C4).inputIdx h) 1).Matches (M 0 1) :=
        (mem_patternClass_iff.mp hM) 0 1
      rw [hidx] at hm0 hm1
      have hM00 : M 0 0 = 0 := (PatternEntry.matches_zero _).mp hm0
      have hM01 : M 0 1 ≠ 0 := (PatternEntry.matches_star _).mp hm1
      have hN10 : N x₁ 0 ≠ 0 := (PatternEntry.matches_star _).mp ((mem_patternClass_iff.mp hN) x₁ 0)
      have hsum0 := congr_fun hz 0; have hsum1 := congr_fun hz 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hM00, mul_zero, zero_add,
        vecMul_otherRows_dimTwo h hidx z₂ N 0, vecMul_otherRows_dimTwo h hidx z₂ N 1,
        Pi.zero_apply] at hsum0 hsum1
      have zx1 : z₂ x₁ = 0 := (mul_eq_zero.mp hsum0).resolve_right hN10
      rw [zx1, zero_mul, add_zero] at hsum1
      exact (mul_eq_zero.mp hsum1).resolve_right hM01
    · intro h1; rw [SisoNode.satisfiesS1_def, isPatternIndependent_def] at h1
      let M : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
      let N₂ : Matrix {i : Fin 2 // i ≠ (standardNode .C4).inputIdx h} (Fin 2) ℝ :=
        Matrix.of fun _ _ ↦ 1
      let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
      have hM : M ∈ patternClass ((standardNode .C4).inputRow h) := fun i j ↦ by
        rw [Fin.eq_zero i]; change ((standardNode .C4).A ((standardNode .C4).inputIdx h) j).Matches
          (M 0 j); rw [hidx]; fin_cases j <;> simp [M, standardNode]
      have hN₂ : N₂ ∈ patternClass ((standardNode .C4).otherRows h) := by
        rintro ⟨i, hi⟩ j; have hi1 : i = 1 := by fin_cases i <;> [exact absurd hidx.symm hi; rfl]
        subst hi1; change ((standardNode .C4).A 1 j).Matches (1 : ℝ)
        fin_cases j <;> simp [standardNode]
      have hC : C ∈ patternClass (standardNode .C4).C := fun i j ↦ by
        rw [Fin.eq_zero i]; fin_cases j <;> simp [C, standardNode]
      have hz : (1 : ℝ) • M 0 + Sum.elim (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ)) ᵥ*
          Matrix.fromRows N₂ C = 0 := by
        rw [Matrix.vecMul_fromRows, Sum.elim_comp_inl, Sum.elim_comp_inr]
        have hdot : ∀ c, ((fun _ ↦ (-1 : ℝ)) ᵥ* N₂) c = -1 := fun c ↦ by
          rw [vecMul_otherRows_dimTwo h hidx]; simp [N₂]
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, hdot j, Pi.zero_apply]
        fin_cases j <;> simp [M, C, Matrix.vecMul, dotProduct]
      exact one_ne_zero (h1 M hM (Matrix.fromRows N₂ C)
        (fromRows_mem_patternClass_iff.mpr ⟨hN₂, hC⟩) 1 _ hz)
  · have h := isUnitStar_standardNode .C5
    have hidx : (standardNode .C5).inputIdx h = 0 :=
      ((standardNode .C5).eq_inputIdx_of_star h rfl).symm
    refine ⟨(standardNode .C5).satisfiesS4_of_dim_one h, ?_, ?_⟩
    · intro h2; rw [SisoNode.satisfiesS2_def, isPatternIndependent_def] at h2
      have hM : (0 : Matrix (Fin 1) (Fin 1) ℝ) ∈ patternClass ((standardNode .C5).inputRow h) :=
        fun i j ↦ by
          rw [Fin.eq_zero i, Fin.eq_zero j]
          change ((standardNode .C5).A ((standardNode .C5).inputIdx h) 0).Matches (0 : ℝ)
          rw [hidx]; simp [standardNode]
      exact one_ne_zero (h2 0 hM 0 (fun ⟨i, hi⟩ _ ↦ absurd (Subsingleton.elim i _) hi) 1 0
        (by ext j; simp))
    · intro h3
      have h3' := ((standardNode .C5).satisfiesS3_iff h).mp h3
      rw [isPatternIndependent_def] at h3'
      let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
      let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
      have hC : C ∈ patternClass (standardNode .C5).C := fun i j ↦ by
        rw [Fin.eq_zero i, Fin.eq_zero j]; simp [C, standardNode]
      have hA : A ∈ patternClass (standardNode .C5).A := fun i j ↦ by
        rw [Fin.eq_zero i, Fin.eq_zero j]; simp [A, standardNode]
      have hz : (1 : ℝ) • C 0 + (fun _ ↦ (-1 : ℝ)) ᵥ* A = 0 := by
        ext j; rw [Fin.eq_zero j]; simp [C, A]
      exact one_ne_zero (h3' C hC A hA 1 _ hz)
  · have h := isUnitStar_standardNode .C6
    exact ⟨not_satisfiesS2_dimTwo_clean h rfl (by simp [standardNode]) rfl,
      not_satisfiesS4_dimTwo_clean h rfl rfl rfl rfl (by simp [standardNode])⟩

/-- The computed classification condition of `standardNode c` equals `c`. -/
@[simp] theorem conditionOf_standardNode (c : NodeCondition) :
    (standardNode c).conditionOf (isUnitStar_standardNode c) (hasFullRowRank_standardNode c) =
      c :=
  ((standardNode c).conditionOf_eq_iff _ _).mpr (satisfiesCondition_standardNode c)

/-- Every 2D auxiliary node system `auxDimTwoNode c` satisfies classification condition `c`. -/
theorem satisfiesCondition_auxDimTwoNode (c : NodeCondition) :
    (auxDimTwoNode c).SatisfiesCondition (isUnitStar_auxDimTwoNode c) c := by
  cases c
  · exact satisfiesCondition_standardNode .C1
  · rw [SisoNode.satisfiesCondition_C2, SisoNode.satisfiesS3_iff, isPatternIndependent_def]
    intro M hM N hN z₁ z₂ hz
    have hM00 : M 0 0 ≠ 0 := (PatternEntry.matches_star _).mp ((mem_patternClass_iff.mp hM) 0 0)
    have hM01 : M 0 1 = 0 := (PatternEntry.matches_zero _).mp ((mem_patternClass_iff.mp hM) 0 1)
    have hN01 : N 0 1 = 0 := (PatternEntry.matches_zero _).mp ((mem_patternClass_iff.mp hN) 0 1)
    have hN11 : N 1 1 ≠ 0 := (PatternEntry.matches_star _).mp ((mem_patternClass_iff.mp hN) 1 1)
    have hN00 : N 0 0 = 0 := (PatternEntry.matches_zero _).mp ((mem_patternClass_iff.mp hN) 0 0)
    have h1 := congr_fun hz 1; have h0 := congr_fun hz 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, hM01, hN01, mul_zero, zero_add, hN00, Pi.zero_apply] at h1 h0
    have hz21 : z₂ 1 = 0 := (mul_eq_zero.mp h1).resolve_right hN11
    rw [hz21, zero_mul, add_zero] at h0; exact (mul_eq_zero.mp h0).resolve_right hM00
  · have h := isUnitStar_auxDimTwoNode .C3
    have hidx : (auxDimTwoNode .C3).inputIdx h = 0 :=
      ((auxDimTwoNode .C3).eq_inputIdx_of_star h rfl).symm
    refine ⟨?_, satisfiesS4_dimTwo_of_star h rfl rfl rfl rfl⟩
    rw [SisoNode.satisfiesS2_def, isPatternIndependent_def]
    intro M hM N hN z₁ z₂ hz
    let x₁ : {i : Fin 2 // i ≠ (auxDimTwoNode .C3).inputIdx h} := ⟨1, by simp [hidx]⟩
    have hm0 : ((auxDimTwoNode .C3).A ((auxDimTwoNode .C3).inputIdx h) 0).Matches (M 0 0) :=
      (mem_patternClass_iff.mp hM) 0 0
    have hm1 : ((auxDimTwoNode .C3).A ((auxDimTwoNode .C3).inputIdx h) 1).Matches (M 0 1) :=
      (mem_patternClass_iff.mp hM) 0 1
    rw [hidx] at hm0 hm1
    have hM00 : M 0 0 ≠ 0 := (PatternEntry.matches_star _).mp hm0
    have hM01 : M 0 1 = 0 := (PatternEntry.matches_zero _).mp hm1
    have hN11 : N x₁ 1 ≠ 0 := (PatternEntry.matches_star _).mp ((mem_patternClass_iff.mp hN) x₁ 1)
    have h1 := congr_fun hz 1; have h0 := congr_fun hz 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hM01, mul_zero, zero_add,
      vecMul_otherRows_dimTwo h hidx z₂ N 1, vecMul_otherRows_dimTwo h hidx z₂ N 0,
      Pi.zero_apply] at h1 h0
    have zx1 : z₂ x₁ = 0 := (mul_eq_zero.mp h1).resolve_right hN11
    rw [zx1, zero_mul, add_zero] at h0; exact (mul_eq_zero.mp h0).resolve_right hM00
  · exact satisfiesCondition_standardNode .C4
  · have h := isUnitStar_auxDimTwoNode .C5
    refine ⟨satisfiesS4_dimTwo_of_star h rfl rfl rfl rfl,
      not_satisfiesS2_dimTwo_clean h rfl (by simp [auxDimTwoNode]) rfl, ?_⟩
    intro h3; have h3' := ((auxDimTwoNode .C5).satisfiesS3_iff h).mp h3
    rw [isPatternIndependent_def] at h3'
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
    have hC : C ∈ patternClass (auxDimTwoNode .C5).C := fun i j ↦ by
      rw [Fin.eq_zero i]; fin_cases j <;> simp [C, auxDimTwoNode]
    have hA : A ∈ patternClass (auxDimTwoNode .C5).A := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [A, auxDimTwoNode]
    have hz : (1 : ℝ) • C 0 + ![-1, 0] ᵥ* A = 0 := by ext j; fin_cases j <;> simp [C, A]
    exact one_ne_zero (h3' C hC A hA 1 ![-1, 0] hz)
  · exact satisfiesCondition_standardNode .C6

/-- The computed classification condition of `auxDimTwoNode c` equals `c`. -/
@[simp] theorem conditionOf_auxDimTwoNode (c : NodeCondition) :
    (auxDimTwoNode c).conditionOf (isUnitStar_auxDimTwoNode c)
      (hasFullRowRank_auxDimTwoNode c) = c :=
  ((auxDimTwoNode c).conditionOf_eq_iff _ _).mpr (satisfiesCondition_auxDimTwoNode c)

/-! ### 4. SISO network block assembly, single-node replacement, and Appendix A simulation lemma -/

/-- Block-diagonal state pattern matrix $\mathcal{A} = \mathrm{bdiag}(\mathcal{A}_1, \ldots,
\mathcal{A}_N)$ of a family of SISO nodes. -/
def sisoBlockA {N : ℕ} {n : Fin N → ℕ} (nodes : ∀ k : Fin N, SisoNode (n k)) :
    PatternMatrix (Σ k, Fin (n k)) (Σ k, Fin (n k)) :=
  Matrix.blockDiagonal' fun k ↦ (nodes k).A

/-- Block-diagonal input pattern matrix $\mathcal{B} = \mathrm{bdiag}(\mathcal{B}_1, \ldots,
\mathcal{B}_N)$ with column indices compressed to `Fin N`. -/
def sisoBlockB {N : ℕ} {n : Fin N → ℕ} (nodes : ∀ k : Fin N, SisoNode (n k)) :
    PatternMatrix (Σ k, Fin (n k)) (Fin N) :=
  (Matrix.blockDiagonal' fun k ↦ (nodes k).B).submatrix id fun k ↦ ⟨k, 0⟩

/-- Block-diagonal output pattern matrix $\mathcal{C} = \mathrm{bdiag}(\mathcal{C}_1, \ldots,
\mathcal{C}_N)$ with row indices compressed to `Fin N`. -/
def sisoBlockC {N : ℕ} {n : Fin N → ℕ} (nodes : ∀ k : Fin N, SisoNode (n k)) :
    PatternMatrix (Fin N) (Σ k, Fin (n k)) :=
  (Matrix.blockDiagonal' fun k ↦ (nodes k).C).submatrix (fun k ↦ ⟨k, 0⟩) id

/-- Augmented network pattern matrix $[\mathcal{A} + \mathcal{B}\mathcal{W}\mathcal{C}\;\;
\mathcal{B}\mathcal{H}]$ of a SISO structured network. -/
def sisoAugmentedMatrix {N m : ℕ} {n : Fin N → ℕ} (nodes : ∀ k : Fin N, SisoNode (n k))
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    PatternMatrix (Σ k, Fin (n k)) ((Σ k, Fin (n k)) ⊕ Fin m) :=
  Matrix.fromCols (sisoBlockA nodes + sisoBlockB nodes * 𝓦 * sisoBlockC nodes)
    (sisoBlockB nodes * 𝓗)

/-- If every node satisfies `IsUnitStar`, then `sisoBlockB nodes` has unit-`star` columns. -/
theorem hasUnitStarCols_sisoBlockB {N : ℕ} {n : Fin N → ℕ} {nodes : ∀ k : Fin N, SisoNode (n k)}
    (h : ∀ k, (nodes k).IsUnitStar) : HasUnitStarCols (sisoBlockB nodes) := by
  intro j; refine ⟨⟨j, (nodes j).inputIdx (h j)⟩, ?_, ?_⟩
  · simpa [sisoBlockB] using (nodes j).inputIdx_spec (h j)
  · rintro ⟨k, i⟩ hne
    obtain rfl | hkj := eq_or_ne k j
    · have hi : i ≠ (nodes k).inputIdx (h k) := fun heq ↦ hne (congrArg (Sigma.mk k) heq)
      simpa [sisoBlockB] using (nodes k).B_eq_zero_of_ne_inputIdx (h k) hi
    · exact Matrix.blockDiagonal'_apply_ne (fun k ↦ (nodes k).B) i 0 hkj

/-- If every node satisfies `IsUnitStar`, then `sisoBlockC nodes` has unit-`star` rows. -/
theorem hasUnitStarRows_sisoBlockC {N : ℕ} {n : Fin N → ℕ} {nodes : ∀ k : Fin N, SisoNode (n k)}
    (h : ∀ k, (nodes k).IsUnitStar) : HasUnitStarRows (sisoBlockC nodes) := by
  intro i; refine ⟨⟨i, (nodes i).outputIdx (h i)⟩, ?_, ?_⟩
  · simpa [sisoBlockC] using (nodes i).outputIdx_spec (h i)
  · rintro ⟨k, j⟩ hne
    obtain rfl | hik := eq_or_ne i k
    · have hj : j ≠ (nodes i).outputIdx (h i) := fun heq ↦ hne (congrArg (Sigma.mk i) heq)
      simpa [sisoBlockC] using (nodes i).C_eq_zero_of_ne_outputIdx (h i) hj
    · exact Matrix.blockDiagonal'_apply_ne (fun k ↦ (nodes k).C) 0 j hik

/-- Diagonal modification distributes over `sisoBlockA`. -/
@[simp, grind =] theorem diagModify_sisoBlockA {N : ℕ} {n : Fin N → ℕ}
    (nodes : ∀ k : Fin N, SisoNode (n k)) :
    diagModify (sisoBlockA nodes) = sisoBlockA fun k ↦ (nodes k).diagModify :=
  diagModify_blockDiagonal' fun k ↦ (nodes k).A

/-- `sisoBlockB` is unchanged when replacing each node with `diagModify`. -/
@[simp] theorem sisoBlockB_diagModify {N : ℕ} {n : Fin N → ℕ}
    (nodes : ∀ k : Fin N, SisoNode (n k)) :
    (sisoBlockB fun k ↦ (nodes k).diagModify) = sisoBlockB nodes := rfl

/-- `sisoBlockC` is unchanged when replacing each node with `diagModify`. -/
@[simp] theorem sisoBlockC_diagModify {N : ℕ} {n : Fin N → ℕ}
    (nodes : ∀ k : Fin N, SisoNode (n k)) :
    (sisoBlockC fun k ↦ (nodes k).diagModify) = sisoBlockC nodes := rfl

/-- Diagonal modification of the state block of `sisoAugmentedMatrix` equals nodewise
`SisoNode.diagModify`. -/
theorem sisoAugmentedMatrix_diagModify {N m : ℕ} {n : Fin N → ℕ}
    (nodes : ∀ k : Fin N, SisoNode (n k))
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    Matrix.fromCols (diagModify (sisoBlockA nodes + sisoBlockB nodes * 𝓦 * sisoBlockC nodes))
      (sisoBlockB nodes * 𝓗) =
      sisoAugmentedMatrix (fun k ↦ (nodes k).diagModify) 𝓦 𝓗 := by
  rw [diagModify_add, diagModify_sisoBlockA]; rfl

/-- Cast the state-space dimension of a `SisoNode` along `a = b`. -/
def SisoNode.cast {a b : ℕ} (h : a = b) (sys : SisoNode a) : SisoNode b where
  A := sys.A.submatrix (Fin.cast h.symm) (Fin.cast h.symm)
  B := sys.B.submatrix (Fin.cast h.symm) id
  C := sys.C.submatrix id (Fin.cast h.symm)

/-- Entrywise `A` of `sys.cast h`. -/
@[simp, grind =] lemma SisoNode.cast_A {a b : ℕ} (h : a = b) (sys : SisoNode a) (i j : Fin b) :
    (sys.cast h).A i j = sys.A (Fin.cast h.symm i) (Fin.cast h.symm j) := rfl

/-- Entrywise `B` of `sys.cast h`. -/
@[simp, grind =] lemma SisoNode.cast_B {a b : ℕ} (h : a = b) (sys : SisoNode a)
    (i : Fin b) (j : Fin 1) : (sys.cast h).B i j = sys.B (Fin.cast h.symm i) j := rfl

/-- Entrywise `C` of `sys.cast h`. -/
@[simp, grind =] lemma SisoNode.cast_C {a b : ℕ} (h : a = b) (sys : SisoNode a)
    (i : Fin 1) (j : Fin b) : (sys.cast h).C i j = sys.C i (Fin.cast h.symm j) := rfl

/-- `SisoNode.cast` along `rfl` is the identity. -/
@[simp] lemma SisoNode.cast_rfl {a : ℕ} (sys : SisoNode a) : sys.cast rfl = sys := by
  ext i j <;> rfl

/-- Dimension-update function replacing node `k`'s dimension with `n'`. -/
def replaceNodeDim {N : ℕ} (n : Fin N → ℕ) (k : Fin N) (n' : ℕ) : Fin N → ℕ :=
  Function.update n k n'

/-- At `k`, `replaceNodeDim n k n' k = n'`. -/
@[simp, grind =] lemma replaceNodeDim_self {N : ℕ} (n : Fin N → ℕ) (k : Fin N) (n' : ℕ) :
    replaceNodeDim n k n' k = n' := by simp [replaceNodeDim]

/-- At `i ≠ k`, `replaceNodeDim n k n' i = n i`. -/
@[simp, grind =] lemma replaceNodeDim_of_ne {N : ℕ} {n : Fin N → ℕ} {k i : Fin N} (n' : ℕ)
    (hi : i ≠ k) : replaceNodeDim n k n' i = n i := by simp [replaceNodeDim, hi]

/-- Single-node replacement in a family of SISO node systems. -/
def replaceNode {N : ℕ} {n : Fin N → ℕ} (nodes : ∀ i, SisoNode (n i)) (k : Fin N)
    {n' : ℕ} (sys' : SisoNode n') (i : Fin N) : SisoNode (replaceNodeDim n k n' i) :=
  if hik : i = k then sys'.cast (by simp [hik]) else (nodes i).cast (by simp [hik])

/-- At index `k`, `replaceNode nodes k sys' k` equals `sys'.cast _`. -/
@[simp] lemma replaceNode_self {N : ℕ} {n : Fin N → ℕ} (nodes : ∀ i, SisoNode (n i)) (k : Fin N)
    {n' : ℕ} (sys' : SisoNode n') :
    replaceNode nodes k sys' k = sys'.cast (replaceNodeDim_self n k n').symm := dite_eq_left rfl

/-- At index `i ≠ k`, `replaceNode nodes k sys' i` equals `(nodes i).cast _`. -/
@[simp] lemma replaceNode_of_ne {N : ℕ} {n : Fin N → ℕ} (nodes : ∀ i, SisoNode (n i)) (k : Fin N)
    {n' : ℕ} (sys' : SisoNode n') {i : Fin N} (hi : i ≠ k) :
    replaceNode nodes k sys' i = (nodes i).cast (replaceNodeDim_of_ne n' hi).symm :=
  dite_eq_right hi

/-- `SisoNode.cast` preserves `IsUnitStar`. -/
@[simp, grind =] lemma isUnitStar_cast_iff {a b : ℕ} (h : a = b) (sys : SisoNode a) :
    (sys.cast h).IsUnitStar ↔ sys.IsUnitStar := by subst h; simp

/-- Single-node replacement preserves `IsUnitStar` when `sys'` satisfies `IsUnitStar`. -/
lemma isUnitStar_replaceNode {N : ℕ} {n : Fin N → ℕ} {nodes : ∀ i, SisoNode (n i)}
    (hnodes : ∀ i, (nodes i).IsUnitStar) (k : Fin N) {n' : ℕ} {sys' : SisoNode n'}
    (hsys' : sys'.IsUnitStar) : ∀ i, (replaceNode nodes k sys' i).IsUnitStar := fun i ↦ by
  obtain rfl | hik := eq_or_ne i k
  · simp [hsys']
  · simp [hik, hnodes i]

private def realizeBlockA {N : ℕ} {n : Fin N → ℕ}
    (A_blk : ∀ i : Fin N, Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    Matrix (Σ k, Fin (n k)) (Σ k, Fin (n k)) ℝ := Matrix.blockDiagonal' A_blk

private def realizeBlockB {N : ℕ} {n : Fin N → ℕ}
    (B_blk : ∀ i : Fin N, Matrix (Fin (n i)) (Fin 1) ℝ) :
    Matrix (Σ k, Fin (n k)) (Fin N) ℝ :=
  (Matrix.blockDiagonal' B_blk).submatrix id fun k ↦ ⟨k, 0⟩

private def realizeBlockC {N : ℕ} {n : Fin N → ℕ}
    (C_blk : ∀ i : Fin N, Matrix (Fin 1) (Fin (n i)) ℝ) :
    Matrix (Fin N) (Σ k, Fin (n k)) ℝ :=
  (Matrix.blockDiagonal' C_blk).submatrix (fun k ↦ ⟨k, 0⟩) id

private lemma realizeBlockA_mem {N : ℕ} {n : Fin N → ℕ} {nodes : ∀ k, SisoNode (n k)}
    {A_blk : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hA : ∀ i, A_blk i ∈ patternClass (nodes i).A) :
    realizeBlockA A_blk ∈ patternClass (sisoBlockA nodes) :=
  blockDiagonal'_mem_patternClass_iff.mpr hA

private lemma realizeBlockB_mem {N : ℕ} {n : Fin N → ℕ} {nodes : ∀ k, SisoNode (n k)}
    {B_blk : ∀ i, Matrix (Fin (n i)) (Fin 1) ℝ}
    (hB : ∀ i, B_blk i ∈ patternClass (nodes i).B) :
    realizeBlockB B_blk ∈ patternClass (sisoBlockB nodes) := by
  rw [mem_patternClass_iff]; rintro ⟨k, r⟩ j
  obtain rfl | hkj := eq_or_ne k j
  · simpa [realizeBlockB, sisoBlockB] using (mem_patternClass_iff.mp (hB k)) r 0
  · dsimp [realizeBlockB, sisoBlockB]
    rw [Matrix.blockDiagonal'_apply_ne B_blk r 0 hkj,
      Matrix.blockDiagonal'_apply_ne (fun k ↦ (nodes k).B) r 0 hkj]
    exact (PatternEntry.matches_zero 0).mpr rfl

private lemma realizeBlockC_mem {N : ℕ} {n : Fin N → ℕ} {nodes : ∀ k, SisoNode (n k)}
    {C_blk : ∀ i, Matrix (Fin 1) (Fin (n i)) ℝ}
    (hC : ∀ i, C_blk i ∈ patternClass (nodes i).C) :
    realizeBlockC C_blk ∈ patternClass (sisoBlockC nodes) := by
  rw [mem_patternClass_iff]; rintro i ⟨k, c⟩
  obtain rfl | hik := eq_or_ne i k
  · simpa [realizeBlockC, sisoBlockC] using (mem_patternClass_iff.mp (hC i)) 0 c
  · dsimp [realizeBlockC, sisoBlockC]
    rw [Matrix.blockDiagonal'_apply_ne C_blk 0 c hik,
      Matrix.blockDiagonal'_apply_ne (fun k ↦ (nodes k).C) 0 c hik]
    exact (PatternEntry.matches_zero 0).mpr rfl

private lemma vecMul_realizeBlockA {N : ℕ} {n : Fin N → ℕ}
    (A_blk : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (y : (Σ i, Fin (n i)) → ℝ) (i : Fin N) (c : Fin (n i)) :
    (y ᵥ* realizeBlockA A_blk) ⟨i, c⟩ = ((fun r ↦ y ⟨i, r⟩) ᵥ* A_blk i) c := by
  simp only [realizeBlockA, Matrix.vecMul, dotProduct, Fintype.sum_sigma]
  rw [Fintype.sum_eq_single i]
  · simp
  · intro i' hi'; exact Finset.sum_eq_zero fun r _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne A_blk r c hi', mul_zero]

private lemma vecMul_realizeBlockB {N : ℕ} {n : Fin N → ℕ}
    (B_blk : ∀ i, Matrix (Fin (n i)) (Fin 1) ℝ) (y : (Σ i, Fin (n i)) → ℝ) (j : Fin N) :
    (y ᵥ* realizeBlockB B_blk) j = ((fun r ↦ y ⟨j, r⟩) ᵥ* B_blk j) 0 := by
  simp only [realizeBlockB, Matrix.vecMul, dotProduct, Fintype.sum_sigma]
  rw [Fintype.sum_eq_single j]
  · simp
  · intro i hi; exact Finset.sum_eq_zero fun r _ ↦ by
      simp [Matrix.blockDiagonal'_apply_ne B_blk r 0 hi]

private lemma vecMul_realizeBlockC {N : ℕ} {n : Fin N → ℕ}
    (C_blk : ∀ i, Matrix (Fin 1) (Fin (n i)) ℝ) (u : Fin N → ℝ) (i : Fin N) (c : Fin (n i)) :
    (u ᵥ* realizeBlockC C_blk) ⟨i, c⟩ = u i * C_blk i 0 c := by
  simp only [realizeBlockC, Matrix.vecMul, dotProduct]
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hj; simp [Matrix.blockDiagonal'_apply_ne C_blk 0 c hj]

/-- One-way left-kernel simulation relation between two SISO nodes `sys₁` and `sys₂`. -/
def SimulatesLeftKernel {n₁ n₂ : ℕ} (sys₁ : SisoNode n₁) (sys₂ : SisoNode n₂) : Prop :=
  ∀ A₁ ∈ patternClass sys₁.A, ∀ B₁ ∈ patternClass sys₁.B, ∀ C₁ ∈ patternClass sys₁.C,
    ∀ (x : Fin n₁ → ℝ) (lam : ℝ), x ≠ 0 → x ᵥ* A₁ = lam • C₁ 0 →
      ∃ A₂ ∈ patternClass sys₂.A, ∃ B₂ ∈ patternClass sys₂.B, ∃ C₂ ∈ patternClass sys₂.C,
        ∃ y : Fin n₂ → ℝ, y ≠ 0 ∧ y ᵥ* A₂ = lam • C₂ 0 ∧ (y ᵥ* B₂) 0 = (x ᵥ* B₁) 0

/-- Definitional unfolding of `SimulatesLeftKernel`. -/
lemma simulatesLeftKernel_def {n₁ n₂ : ℕ} (sys₁ : SisoNode n₁) (sys₂ : SisoNode n₂) :
    SimulatesLeftKernel sys₁ sys₂ =
      (∀ A₁ ∈ patternClass sys₁.A, ∀ B₁ ∈ patternClass sys₁.B, ∀ C₁ ∈ patternClass sys₁.C,
        ∀ (x : Fin n₁ → ℝ) (lam : ℝ), x ≠ 0 → x ᵥ* A₁ = lam • C₁ 0 →
          ∃ A₂ ∈ patternClass sys₂.A, ∃ B₂ ∈ patternClass sys₂.B,
            ∃ C₂ ∈ patternClass sys₂.C,
            ∃ y : Fin n₂ → ℝ, y ≠ 0 ∧ y ᵥ* A₂ = lam • C₂ 0 ∧ (y ᵥ* B₂) 0 = (x ᵥ* B₁) 0) := rfl

/-- `SimulatesLeftKernel` is reflexive. -/
lemma simulatesLeftKernel_refl {n : ℕ} (sys : SisoNode n) : SimulatesLeftKernel sys sys :=
  fun A hA B hB C hC x _ hx heq ↦ ⟨A, hA, B, hB, C, hC, x, hx, heq, rfl⟩

/-- `SimulatesLeftKernel` is transitive. -/
lemma simulatesLeftKernel_trans {n₁ n₂ n₃ : ℕ} {sys₁ : SisoNode n₁} {sys₂ : SisoNode n₂}
    {sys₃ : SisoNode n₃} (h12 : SimulatesLeftKernel sys₁ sys₂)
    (h23 : SimulatesLeftKernel sys₂ sys₃) : SimulatesLeftKernel sys₁ sys₃ := by
  intro A₁ hA₁ B₁ hB₁ C₁ hC₁ x lam hx heq
  obtain ⟨A₂, hA₂, B₂, hB₂, C₂, hC₂, y, hy, hyA, hyB⟩ := h12 A₁ hA₁ B₁ hB₁ C₁ hC₁ x lam hx heq
  obtain ⟨A₃, hA₃, B₃, hB₃, C₃, hC₃, z, hz, hzA, hzB⟩ := h23 A₂ hA₂ B₂ hB₂ C₂ hC₂ y lam hy hyA
  exact ⟨A₃, hA₃, B₃, hB₃, C₃, hC₃, z, hz, hzA, hzB.trans hyB⟩

private def castMatrix {a b c d : ℕ} (h1 : a = b) (h2 : c = d)
    (M : Matrix (Fin a) (Fin c) ℝ) : Matrix (Fin b) (Fin d) ℝ :=
  M.submatrix (Fin.cast h1.symm) (Fin.cast h2.symm)

private lemma vecMul_castMatrix {a b c d : ℕ} (h1 : a = b) (h2 : c = d)
    (y : Fin a → ℝ) (M : Matrix (Fin a) (Fin c) ℝ) (j : Fin d) :
    ((fun r ↦ y (Fin.cast h1.symm r)) ᵥ* castMatrix h1 h2 M) j =
      (y ᵥ* M) (Fin.cast h2.symm j) := by subst h1 h2; rfl

/-- Single-node left-kernel simulation lemma: if node `k` of a single-$\ast$ SISO network is
simulated on the left kernel by `sys'` (`SimulatesLeftKernel (nodes k) sys'`), then full row rank
of the network with `nodes k` replaced by `sys'` implies full row rank of the original network. -/
theorem hasFullRowRank_of_simulatesLeftKernel {N m : ℕ} {n : Fin N → ℕ}
    {nodes : ∀ i : Fin N, SisoNode (n i)} (hUnit : ∀ i, (nodes i).IsUnitStar)
    (k : Fin N) {n' : ℕ} {sys' : SisoNode n'}
    (hSim : SimulatesLeftKernel (nodes k) sys')
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    HasFullRowRank (sisoAugmentedMatrix (replaceNode nodes k sys') 𝓦 𝓗) →
      HasFullRowRank (sisoAugmentedMatrix nodes 𝓦 𝓗) := by
  intro hRed; rw [hasFullRowRank_iff_forall_vecMul_eq_zero] at hRed ⊢
  intro X hX x hx; have hXblocks := mem_patternClass_fromCols_iff.mp hX
  obtain ⟨A, hA, B, hB, C, hC, W, hW, H, hH, hX1, hX2⟩ :=
    exists_common_realization_of_unitStar (hasUnitStarCols_sisoBlockB hUnit)
      (hasUnitStarRows_sisoBlockC hUnit) hXblocks.1 hXblocks.2
  rw [← Matrix.fromCols_toCols X, Matrix.vecMul_fromCols, hX1, hX2] at hx
  have hx1 : x ᵥ* (A + B * W * C) = 0 := funext fun j ↦ by simpa using congr_fun hx (Sum.inl j)
  have hx2 : x ᵥ* (B * H) = 0 := funext fun j ↦ by simpa using congr_fun hx (Sum.inr j)
  let A_blk : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ := fun i ↦ Matrix.blockDiag' A i
  have hA_blk : ∀ i, A_blk i ∈ patternClass (nodes i).A :=
    (mem_patternClass_blockDiagonal'_iff.mp hA).1
  have hA_eq : A = realizeBlockA A_blk := eq_blockDiagonal'_of_mem_patternClass_blockDiagonal' hA
  let B_blk : ∀ i, Matrix (Fin (n i)) (Fin 1) ℝ := fun i ↦ Matrix.of fun r _ ↦ B ⟨i, r⟩ i
  have hB_blk : ∀ i, B_blk i ∈ patternClass (nodes i).B := fun i r c ↦ by
    rw [Fin.eq_zero c]; simpa [B_blk, sisoBlockB] using (mem_patternClass_iff.mp hB) ⟨i, r⟩ i
  have hB_eq : B = realizeBlockB B_blk := by
    ext ⟨i, r⟩ j; obtain rfl | hij := eq_or_ne i j
    · simp [realizeBlockB, B_blk]
    · have h0 := (mem_patternClass_iff.mp hB) ⟨i, r⟩ j
      have hb0 : sisoBlockB nodes ⟨i, r⟩ j = 0 :=
        Matrix.blockDiagonal'_apply_ne (fun k ↦ (nodes k).B) r 0 hij
      rw [hb0, PatternEntry.matches_zero] at h0
      simp [realizeBlockB, Matrix.blockDiagonal'_apply_ne B_blk r 0 hij, h0]
  let C_blk : ∀ i, Matrix (Fin 1) (Fin (n i)) ℝ := fun i ↦ Matrix.of fun _ c ↦ C i ⟨i, c⟩
  have hC_blk : ∀ i, C_blk i ∈ patternClass (nodes i).C := fun i r c ↦ by
    rw [Fin.eq_zero r]; simpa [C_blk, sisoBlockC] using (mem_patternClass_iff.mp hC) i ⟨i, c⟩
  have hC_eq : C = realizeBlockC C_blk := by
    ext i ⟨j, c⟩; obtain rfl | hij := eq_or_ne i j
    · simp [realizeBlockC, C_blk]
    · have h0 := (mem_patternClass_iff.mp hC) i ⟨j, c⟩
      have hc0 : sisoBlockC nodes i ⟨j, c⟩ = 0 :=
        Matrix.blockDiagonal'_apply_ne (fun k ↦ (nodes k).C) 0 c hij
      rw [hc0, PatternEntry.matches_zero] at h0
      simp [realizeBlockC, Matrix.blockDiagonal'_apply_ne C_blk 0 c hij, h0]
  let x_blk : ∀ i, Fin (n i) → ℝ := fun i r ↦ x ⟨i, r⟩
  let lam_fn : Fin N → ℝ := fun i ↦ -(∑ j : Fin N, (x_blk j ᵥ* B_blk j) 0 * W j i)
  have hx_node : ∀ i : Fin N, x_blk i ᵥ* A_blk i = lam_fn i • C_blk i 0 := fun i ↦ by
    ext c; have hcomp := congr_fun hx1 ⟨i, c⟩
    rw [Pi.zero_apply, Matrix.vecMul_add, Pi.add_apply, hA_eq, vecMul_realizeBlockA,
      Matrix.mul_assoc, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hB_eq, hC_eq,
      vecMul_realizeBlockC] at hcomp
    have hW_i : ((x ᵥ* realizeBlockB B_blk) ᵥ* W) i =
        ∑ j : Fin N, (x_blk j ᵥ* B_blk j) 0 * W j i := by
      change ∑ j : Fin N, (x ᵥ* realizeBlockB B_blk) j * W j i = _
      exact Finset.sum_congr rfl fun j _ ↦ by rw [vecMul_realizeBlockB B_blk x j]
    rw [hW_i] at hcomp; simp only [Pi.smul_apply, smul_eq_mul, lam_fn]; linarith
  have hsim_k : ∃ (A'_k : Matrix (Fin n') (Fin n') ℝ) (B'_k : Matrix (Fin n') (Fin 1) ℝ)
      (C'_k : Matrix (Fin 1) (Fin n') ℝ) (y_k : Fin n' → ℝ),
      A'_k ∈ patternClass sys'.A ∧ B'_k ∈ patternClass sys'.B ∧ C'_k ∈ patternClass sys'.C ∧
      (y_k = 0 ↔ x_blk k = 0) ∧ y_k ᵥ* A'_k = lam_fn k • C'_k 0 ∧
      (y_k ᵥ* B'_k) 0 = (x_blk k ᵥ* B_blk k) 0 := by
    by_cases hxk : x_blk k = 0
    · have hlam0 : lam_fn k = 0 := by
        have hnodek := hx_node k; rw [hxk, Matrix.zero_vecMul] at hnodek
        have h0 := congr_fun hnodek ((nodes k).outputIdx (hUnit k))
        simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h0
        exact (mul_eq_zero.mp h0.symm).resolve_right (C_outputIdx_ne_zero (hUnit k) (hC_blk k))
      refine ⟨canonicalMatrix ℝ sys'.A, canonicalMatrix ℝ sys'.B, canonicalMatrix ℝ sys'.C, 0,
        canonicalMatrix_mem_patternClass _, canonicalMatrix_mem_patternClass _,
        canonicalMatrix_mem_patternClass _, by simp [hxk], ?_, ?_⟩
      · rw [hlam0, zero_smul, Matrix.zero_vecMul]
      · rw [hxk, Matrix.zero_vecMul, Matrix.zero_vecMul]
    · obtain ⟨A'_k, hA'_k, B'_k, hB'_k, C'_k, hC'_k, y_k, hy_k, hyA, hyB⟩ :=
        hSim (A_blk k) (hA_blk k) (B_blk k) (hB_blk k) (C_blk k) (hC_blk k)
          (x_blk k) (lam_fn k) hxk (hx_node k)
      exact ⟨A'_k, B'_k, C'_k, y_k, hA'_k, hB'_k, hC'_k,
        ⟨fun h ↦ absurd h hy_k, fun h ↦ absurd h hxk⟩, hyA, hyB⟩
  rcases hsim_k with ⟨A'_k, B'_k, C'_k, y_k, hA'_k, hB'_k, hC'_k, hyk_iff, hyA_k, hyB_k⟩
  let nodes' := replaceNode nodes k sys'
  let A''_blk : ∀ i, Matrix (Fin (replaceNodeDim n k n' i)) (Fin (replaceNodeDim n k n' i)) ℝ :=
    fun i ↦ if hik : i = k then castMatrix (by simp [hik]) (by simp [hik]) A'_k
    else castMatrix (by simp [hik]) (by simp [hik]) (A_blk i)
  let B''_blk : ∀ i, Matrix (Fin (replaceNodeDim n k n' i)) (Fin 1) ℝ := fun i ↦
    if hik : i = k then castMatrix (by simp [hik]) rfl B'_k
    else castMatrix (by simp [hik]) rfl (B_blk i)
  let C''_blk : ∀ i, Matrix (Fin 1) (Fin (replaceNodeDim n k n' i)) ℝ := fun i ↦
    if hik : i = k then castMatrix rfl (by simp [hik]) C'_k
    else castMatrix rfl (by simp [hik]) (C_blk i)
  let y_blk : ∀ i, Fin (replaceNodeDim n k n' i) → ℝ := fun i r ↦
    if hik : i = k then y_k (Fin.cast (by simp [hik]) r)
    else x_blk i (Fin.cast (by simp [hik]) r)
  have hA''_blk : ∀ i, A''_blk i ∈ patternClass (nodes' i).A := fun i r c ↦ by
    obtain rfl | hik := eq_or_ne i k
    · dsimp [A''_blk, castMatrix, nodes']; simp only [dite_eq_left, replaceNode_self,
        SisoNode.cast_A]; exact hA'_k _ _
    · dsimp [A''_blk, castMatrix, nodes']; simp only [dite_eq_right hik,
        replaceNode_of_ne nodes k sys' hik, SisoNode.cast_A]; exact hA_blk i _ _
  have hB''_blk : ∀ i, B''_blk i ∈ patternClass (nodes' i).B := fun i r c ↦ by
    obtain rfl | hik := eq_or_ne i k
    · dsimp [B''_blk, castMatrix, nodes']; simp only [dite_eq_left, replaceNode_self,
        SisoNode.cast_B]; exact hB'_k _ _
    · dsimp [B''_blk, castMatrix, nodes']; simp only [dite_eq_right hik,
        replaceNode_of_ne nodes k sys' hik, SisoNode.cast_B]; exact hB_blk i _ _
  have hC''_blk : ∀ i, C''_blk i ∈ patternClass (nodes' i).C := fun i r c ↦ by
    obtain rfl | hik := eq_or_ne i k
    · dsimp [C''_blk, castMatrix, nodes']; simp only [dite_eq_left, replaceNode_self,
        SisoNode.cast_C]; exact hC'_k _ _
    · dsimp [C''_blk, castMatrix, nodes']; simp only [dite_eq_right hik,
        replaceNode_of_ne nodes k sys' hik, SisoNode.cast_C]; exact hC_blk i _ _
  let A'' := realizeBlockA A''_blk
  let B'' := realizeBlockB B''_blk
  let C'' := realizeBlockC C''_blk
  let Y := Matrix.fromCols (A'' + B'' * W * C'') (B'' * H)
  have hY : Y ∈ patternClass (sisoAugmentedMatrix nodes' 𝓦 𝓗) := by
    refine fromCols_mem_patternClass_iff.mpr ⟨?_, ?_⟩
    · rw [← patternClass_add]
      refine Set.add_mem_add (realizeBlockA_mem hA''_blk) ?_
      exact patternClass_mul_subset _ _ ⟨B'' * W,
        patternClass_mul_subset _ _ ⟨B'', realizeBlockB_mem hB''_blk, W, hW, rfl⟩,
        C'', realizeBlockC_mem hC''_blk, rfl⟩
    · exact patternClass_mul_subset _ _ ⟨B'', realizeBlockB_mem hB''_blk, H, hH, rfl⟩
  let y : (Σ i, Fin (replaceNodeDim n k n' i)) → ℝ := fun ⟨i, r⟩ ↦ y_blk i r
  have hyB_eq : ∀ i, (y_blk i ᵥ* B''_blk i) 0 = (x_blk i ᵥ* B_blk i) 0 := fun i ↦ by
    obtain rfl | hik := eq_or_ne i k
    · have h1 : y_blk i = fun r ↦ y_k (Fin.cast (replaceNodeDim_self n i n') r) :=
        funext fun r ↦ dite_eq_left rfl
      have h2 : B''_blk i = castMatrix (replaceNodeDim_self n i n').symm rfl B'_k :=
        dite_eq_left rfl
      rw [h1, h2, vecMul_castMatrix]; exact hyB_k
    · have h1 : y_blk i = fun r ↦ x_blk i (Fin.cast (replaceNodeDim_of_ne n' hik) r) :=
        funext fun r ↦ dite_eq_right hik
      have h2 : B''_blk i = castMatrix (replaceNodeDim_of_ne n' hik).symm rfl (B_blk i) :=
        dite_eq_right hik
      rw [h1, h2, vecMul_castMatrix]; rfl
  have hy : y ᵥ* Y = 0 := by
    ext (⟨i, c⟩ | l)
    · rw [Matrix.vecMul_fromCols, Sum.elim_inl, Pi.zero_apply, Matrix.vecMul_add, Pi.add_apply,
        vecMul_realizeBlockA, Matrix.mul_assoc, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
        vecMul_realizeBlockC]
      have hW_i : ((y ᵥ* B'') ᵥ* W) i = ∑ j : Fin N, (x_blk j ᵥ* B_blk j) 0 * W j i := by
        change ∑ j : Fin N, (y ᵥ* B'') j * W j i = _
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [vecMul_realizeBlockB B''_blk y j, hyB_eq j]
      rw [hW_i]
      have hy_i : (fun r ↦ y ⟨i, r⟩) = y_blk i := rfl
      rw [hy_i]
      obtain rfl | hik := eq_or_ne i k
      · have h1 : y_blk i = fun r ↦ y_k (Fin.cast (replaceNodeDim_self n i n') r) :=
          funext fun r ↦ dite_eq_left rfl
        have h2 : A''_blk i = castMatrix (replaceNodeDim_self n i n').symm
            (replaceNodeDim_self n i n').symm A'_k := dite_eq_left rfl
        have hCcomp : C''_blk i 0 c = C'_k 0 (Fin.cast (replaceNodeDim_self n i n') c) := by
          simp [C''_blk, castMatrix]
        rw [h1, h2, vecMul_castMatrix, hCcomp, congr_fun hyA_k _]; simp [lam_fn]
      · have h1 : y_blk i = fun r ↦ x_blk i (Fin.cast (replaceNodeDim_of_ne n' hik) r) :=
          funext fun r ↦ dite_eq_right hik
        have h2 : A''_blk i = castMatrix (replaceNodeDim_of_ne n' hik).symm
            (replaceNodeDim_of_ne n' hik).symm (A_blk i) := dite_eq_right hik
        have hCcomp : C''_blk i 0 c = C_blk i 0 (Fin.cast (replaceNodeDim_of_ne n' hik) c) := by
          simp [C''_blk, castMatrix, hik]
        rw [h1, h2, vecMul_castMatrix, hCcomp, congr_fun (hx_node i) _]; simp [lam_fn]
    · rw [Matrix.vecMul_fromCols, Sum.elim_inr, Pi.zero_apply, ← Matrix.vecMul_vecMul]
      have hB_eq' : y ᵥ* B'' = x ᵥ* B := by
        ext j
        have h1 : (y ᵥ* B'') j = (y_blk j ᵥ* B''_blk j) 0 := vecMul_realizeBlockB B''_blk y j
        have h2 : (x ᵥ* B) j = (x_blk j ᵥ* B_blk j) 0 := by
          rw [hB_eq]; exact vecMul_realizeBlockB B_blk x j
        rw [h1, h2, hyB_eq j]
      rw [hB_eq', Matrix.vecMul_vecMul]; exact congr_fun hx2 l
  have hy_zero := hRed Y hY y hy
  ext ⟨i, r⟩
  obtain rfl | hik := eq_or_ne i k
  · have hyk0 : y_k = 0 := by
      ext r'
      have h0 := congr_fun hy_zero ⟨i, Fin.cast (replaceNodeDim_self n i n').symm r'⟩
      simpa [y, y_blk] using h0
    exact congr_fun (hyk_iff.mp hyk0) r
  · have h0 := congr_fun hy_zero ⟨i, Fin.cast (replaceNodeDim_of_ne n' hik).symm r⟩
    simpa [y, y_blk, hik] using h0

private lemma simulatesLeftKernel_std_aux_dimOne
    {a : PatternEntry} {sys₁ : SisoNode 1} {sys₂ : SisoNode 2}
    (hA₁ : sys₁.A = Matrix.of ![![a]]) (hB₁ : sys₁.B = Matrix.of ![![.star]])
    (hC₁ : sys₁.C = Matrix.of ![![.star]])
    (hA₂ : sys₂.A = Matrix.of ![![a, 0], ![.star, .star]])
    (hB₂ : sys₂.B = Matrix.of ![![.star], ![0]]) (hC₂ : sys₂.C = Matrix.of ![![.star, 0]]) :
    SimulatesLeftKernel sys₁ sys₂ := by
  intro A₁ hA B₁ hB C₁ hC x lam hx heq
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![A₁ 0 0, 0], ![1, 1]]
  let B₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![B₁ 0 0], ![0]]
  let C₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![C₁ 0 0, 0]]
  refine ⟨A₂, ?_, B₂, ?_, C₂, ?_, ![x 0, 0], ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j
    · simpa [A₂, hA₁, hA₂] using (mem_patternClass_iff.mp hA) 0 0
    · simp [A₂, hA₂]
    · simp [A₂, hA₂]
    · simp [A₂, hA₂]
  · intro i j; rw [Fin.eq_zero j]; fin_cases i
    · simpa [B₂, hB₁, hB₂] using (mem_patternClass_iff.mp hB) 0 0
    · simp [B₂, hB₂]
  · intro i j; rw [Fin.eq_zero i]; fin_cases j
    · simpa [C₂, hC₁, hC₂] using (mem_patternClass_iff.mp hC) 0 0
    · simp [C₂, hC₂]
  · intro h0; apply hx; ext i; rw [Fin.eq_zero i]; exact congr_fun h0 0
  · ext j; fin_cases j
    · have h0 := congr_fun heq 0; simpa [A₂, C₂, Matrix.vecMul, dotProduct] using h0
    · simp [A₂, C₂, Matrix.vecMul, dotProduct]
  · simp [B₂, Matrix.vecMul, dotProduct]

private lemma simulatesLeftKernel_aux_std_dimOne
    {a : PatternEntry} {sys₁ : SisoNode 2} {sys₂ : SisoNode 1}
    (hA₁ : sys₁.A = Matrix.of ![![a, 0], ![.star, .star]])
    (hB₁ : sys₁.B = Matrix.of ![![.star], ![0]]) (hC₁ : sys₁.C = Matrix.of ![![.star, 0]])
    (hA₂ : sys₂.A = Matrix.of ![![a]]) (hB₂ : sys₂.B = Matrix.of ![![.star]])
    (hC₂ : sys₂.C = Matrix.of ![![.star]]) : SimulatesLeftKernel sys₁ sys₂ := by
  intro A₁ hA B₁ hB C₁ hC x lam hx heq
  have hA01 : A₁ 0 1 = 0 := by simpa [hA₁] using (mem_patternClass_iff.mp hA) 0 1
  have hA11 : A₁ 1 1 ≠ 0 := by simpa [hA₁] using (mem_patternClass_iff.mp hA) 1 1
  have hC01 : C₁ 0 1 = 0 := by simpa [hC₁] using (mem_patternClass_iff.mp hC) 0 1
  have hB10 : B₁ 1 0 = 0 := by simpa [hB₁] using (mem_patternClass_iff.mp hB) 1 0
  have h1 := congr_fun heq 1
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hA01, mul_zero, zero_add,
    Pi.smul_apply, smul_eq_mul, hC01] at h1
  have hx1 : x 1 = 0 := (mul_eq_zero.mp h1).resolve_right hA11
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
  let A₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![A₁ 0 0]]
  let B₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![B₁ 0 0]]
  let C₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![C₁ 0 0]]
  refine ⟨A₂, ?_, B₂, ?_, C₂, ?_, ![x 0], ?_, ?_, ?_⟩
  · intro i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    simpa [A₂, hA₁, hA₂] using (mem_patternClass_iff.mp hA) 0 0
  · intro i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    simpa [B₂, hB₁, hB₂] using (mem_patternClass_iff.mp hB) 0 0
  · intro i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    simpa [C₂, hC₁, hC₂] using (mem_patternClass_iff.mp hC) 0 0
  · intro h0; exact hx0 (congr_fun h0 0)
  · ext j; rw [Fin.eq_zero j]
    have h0 := congr_fun heq 0; simpa [A₂, C₂, Matrix.vecMul, dotProduct, hx1] using h0
  · simp [B₂, Matrix.vecMul, dotProduct, hx1, hB10]

/-- For every `c : NodeCondition`, the 2D auxiliary node `auxDimTwoNode c` simulates the left
kernel of `standardNode c`. -/
theorem simulatesLeftKernel_standard_auxDimTwo (c : NodeCondition) :
    SimulatesLeftKernel (standardNode c) (auxDimTwoNode c) := by
  cases c
  · exact simulatesLeftKernel_refl (standardNode .C1)
  · exact simulatesLeftKernel_std_aux_dimOne rfl rfl rfl rfl rfl rfl
  · exact simulatesLeftKernel_std_aux_dimOne rfl rfl rfl rfl rfl rfl
  · exact simulatesLeftKernel_refl (standardNode .C4)
  · exact simulatesLeftKernel_std_aux_dimOne rfl rfl rfl rfl rfl rfl
  · exact simulatesLeftKernel_refl (standardNode .C6)

/-- For every `c : NodeCondition`, `standardNode c` simulates the left kernel of
`auxDimTwoNode c`. -/
theorem simulatesLeftKernel_auxDimTwo_standard (c : NodeCondition) :
    SimulatesLeftKernel (auxDimTwoNode c) (standardNode c) := by
  cases c
  · exact simulatesLeftKernel_refl (standardNode .C1)
  · exact simulatesLeftKernel_aux_std_dimOne rfl rfl rfl rfl rfl rfl
  · exact simulatesLeftKernel_aux_std_dimOne rfl rfl rfl rfl rfl rfl
  · exact simulatesLeftKernel_refl (standardNode .C4)
  · exact simulatesLeftKernel_aux_std_dimOne rfl rfl rfl rfl rfl rfl
  · exact simulatesLeftKernel_refl (standardNode .C6)

end Papers.arxiv_2012_09087
