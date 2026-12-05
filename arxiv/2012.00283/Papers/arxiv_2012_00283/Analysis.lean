module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chris Monico and Ayan Mahalanobis, "A remark on MAKE -- a Matrix Action Key Exchange",
arXiv:2012.00283 (v1), https://arxiv.org/abs/2012.00283. Original paper copyright (c) 2020 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Echelon.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2012_00283.Attack
import PaperLib.LinearAlgebra.Matrix.RowEchelon
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Echelon.RowReduce

/-!
# Analysis of the Attack: Augmented Row-Reduction Kernel Basis (Section 4)

This module formalizes Section 4 (*Analysis of the attack*) of Chris Monico and Ayan Mahalanobis,
"A remark on MAKE -- a Matrix Action Key Exchange" (`arXiv:2012.00283v1`,
`make_paper.tex`, lines 128–171).

1. **Flattened $2k \times k^2$ matrix and $2k \times (k^2 + 2k)$ augmented matrix**: Flattening
   $M, HM, \ldots, H^{k-1}M$ and $-Z, -ZH, \ldots, -ZH^{k-1}$ into row vectors yields the
   $2k \times k^2$ matrix `makeFlattenedMatrix M H m` whose left kernel corresponds via
   `makeCoeffEquiv` to `makeSolutionSubmodule M H m`. Augmenting on the right with the
   $2k \times 2k$ identity matrix gives `makeAugmentedMatrix M H m`.
2. **Row-reduction kernel basis theorem**: Multiplying the augmented matrix on the left by an
   invertible $2k \times 2k$ matrix $E$ that reduces the left block $E L$ to row-echelon form
   places a basis of the left kernel on the right-hand side as the rows of $E$ whose corresponding
   left-hand rows are zero (`leftKernelBasis_of_isRowEchelon`, `makeSolutionBasis_of_isRowEchelon`,
   `finrank_makeSolutionSubmodule_eq_natCard_zero_rows`). Over any field, such an invertible
   reducing matrix $E$ always exists (`exists_isUnit_isReducedRowEchelon`).
3. **Four-step attack key recovery**: For any solution $(f, g)$ with $g(H)$ invertible, computing
   $R = f(H)$, $S = g(H)^{-1}$, and $K = R B S + A$ recovers Alice and Bob's shared secret key
   (`makeAttackKey`, `makeAttackKey_eq_makeSharedKey`,
   `makeAttackKey_eq_makeSharedKey_of_finrank_eq_one`).

## Main declarations

* `Papers.arxiv_2012_00283.makeFlattenedLinearSystemMap`,
  `Papers.arxiv_2012_00283.ker_makeFlattenedLinearSystemMap_eq`: Flattened $k^2$-equation
  linear map whose kernel equals `makeSolutionSubmodule`.
* `Papers.arxiv_2012_00283.makeCoeffEquiv`, `Papers.arxiv_2012_00283.makeFlattenedMatrix`,
  `Papers.arxiv_2012_00283.makeAugmentedMatrix`: The $2k \times k^2$ flattened row-vector matrix
  and the $2k \times (k^2 + 2k)$ augmented matrix $[L \mid I_{2k}]$.
* `Papers.arxiv_2012_00283.linearIndependent_nonzero_rows_of_isRowEchelon`,
  `Papers.arxiv_2012_00283.leftKernelBasis_of_isRowEchelon`,
  `Papers.arxiv_2012_00283.makeSolutionBasis_of_isRowEchelon`,
  `Papers.arxiv_2012_00283.finrank_makeSolutionSubmodule_eq_natCard_zero_rows`,
  `Papers.arxiv_2012_00283.exists_isUnit_isReducedRowEchelon`: Row-reduction kernel basis
  extraction and existence of invertible row-reducing matrices over any field.
* `Papers.arxiv_2012_00283.makeAttackKey`,
  `Papers.arxiv_2012_00283.makeAttackKey_eq_makeSharedKey`,
  `Papers.arxiv_2012_00283.makeAttackKey_eq_makeSharedKey_of_finrank_eq_one`: The four-step
  attack key-recovery formula $f(H) B g(H)^{-1} + A = K$.

## Source correspondence

* Section 4, four-step attack algorithm (lines 129–136): `makeAttackKey`,
  `makeAttackKey_eq_makeSharedKey`, `makeAttackKey_eq_makeSharedKey_of_finrank_eq_one`.
* Section 4, flattened $2k \times k^2$ matrix, $2k \times (k^2 + 2k)$ augmented matrix, and
  row-reduction kernel basis extraction (lines 141–153): `makeFlattenedLinearSystemMap`,
  `ker_makeFlattenedLinearSystemMap_eq`, `makeCoeffEquiv`, `makeFlattenedMatrix`,
  `makeAugmentedMatrix`, `linearIndependent_nonzero_rows_of_isRowEchelon`,
  `leftKernelBasis_of_isRowEchelon`, `makeSolutionBasis_of_isRowEchelon`,
  `finrank_makeSolutionSubmodule_eq_natCard_zero_rows`, `exists_isUnit_isReducedRowEchelon`.
-/

public section

namespace Papers.arxiv_2012_00283

open scoped Matrix

section FlattenedSystem

variable {k : ℕ} {R : Type*} [CommRing R]

/-- The flattened linear map $R^k \times R^k \to R^{k \times k}$ representing Equation (2) as a
homogeneous system of $k^2$ scalar equations in $2k$ unknowns (`make_paper.tex` lines 111–112 and
145–152). -/
def makeFlattenedLinearSystemMap (M H : Matrix (Fin k) (Fin k) R) (m : ℕ) :
    ((Fin k → R) × (Fin k → R)) →ₗ[R] (Fin k × Fin k → R) where
  toFun v ij := makeLinearSystemMap M H m v ij.1 ij.2
  map_add' u v := by
    ext ⟨i, j⟩
    simp [map_add]
  map_smul' c v := by
    ext ⟨i, j⟩
    simp [map_smul]

@[simp, grind =]
theorem makeFlattenedLinearSystemMap_apply (M H : Matrix (Fin k) (Fin k) R) (m : ℕ)
    (v : (Fin k → R) × (Fin k → R)) (ij : Fin k × Fin k) :
    makeFlattenedLinearSystemMap M H m v ij = makeLinearSystemMap M H m v ij.1 ij.2 := by
  rfl

/-- The kernel of the flattened $k^2$-equation linear map coincides with `makeSolutionSubmodule`. -/
theorem ker_makeFlattenedLinearSystemMap_eq (M H : Matrix (Fin k) (Fin k) R) (m : ℕ) :
    LinearMap.ker (makeFlattenedLinearSystemMap M H m) = makeSolutionSubmodule M H m := by
  ext v
  simp only [LinearMap.mem_ker, mem_makeSolutionSubmodule_iff, isMAKELinearSolution_iff_evalTrunc]
  constructor
  · intro h
    ext i j
    have hij := congrFun h (i, j)
    simpa [sub_eq_zero] using hij
  · intro h
    ext ⟨i, j⟩
    simp [h]

end FlattenedSystem

/-- Linear equivalence identifying coefficient pairs $(f, g) \in R^k \times R^k$ with vectors in
$R^{2k}$. -/
def makeCoeffEquiv (R : Type*) [CommRing R] (k : ℕ) :
    ((Fin k → R) × (Fin k → R)) ≃ₗ[R] (Fin (k + k) → R) where
  toFun v := Fin.addCases v.1 v.2
  invFun u := (fun i ↦ u (Fin.castAdd k i), fun i ↦ u (Fin.natAdd k i))
  left_inv v := by
    ext i
    · dsimp
      exact Fin.addCases_left i
    · dsimp
      exact Fin.addCases_right i
  right_inv u := by
    ext r
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) r
    · exact Fin.addCases_left i
    · exact Fin.addCases_right i
  map_add' u v := by
    ext r
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) r
    · simp only [Pi.add_apply, Prod.fst_add, Fin.addCases_left]
    · simp only [Pi.add_apply, Prod.snd_add, Fin.addCases_right]
  map_smul' c v := by
    ext r
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) r
    · simp only [RingHom.id_apply, Pi.smul_apply, Prod.smul_fst, Fin.addCases_left]
    · simp only [RingHom.id_apply, Pi.smul_apply, Prod.smul_snd, Fin.addCases_right]

section FlattenedMatrix

variable {k : ℕ} {R : Type*} [CommRing R]

@[simp, grind =]
theorem makeCoeffEquiv_apply_castAdd (v : (Fin k → R) × (Fin k → R)) (i : Fin k) :
    makeCoeffEquiv R k v (Fin.castAdd k i) = v.1 i := by
  dsimp [makeCoeffEquiv]
  exact Fin.addCases_left i

@[grind =]
theorem makeCoeffEquiv_apply_natAdd (v : (Fin k → R) × (Fin k → R)) (i : Fin k) :
    makeCoeffEquiv R k v (Fin.natAdd k i) = v.2 i := by
  dsimp [makeCoeffEquiv]
  exact Fin.addCases_right i

@[simp, grind =]
theorem makeCoeffEquiv_symm_fst (u : Fin (k + k) → R) (i : Fin k) :
    ((makeCoeffEquiv R k).symm u).1 i = u (Fin.castAdd k i) := by
  rfl

@[simp, grind =]
theorem makeCoeffEquiv_symm_snd (u : Fin (k + k) → R) (i : Fin k) :
    ((makeCoeffEquiv R k).symm u).2 i = u (Fin.natAdd k i) := by
  rfl

/-- The $2k \times k^2$ matrix whose first $k$ rows are the flattened matrices
$M, HM, \ldots, H^{k-1}M$ and whose last $k$ rows are the flattened matrices
$-Z, -ZH, \ldots, -ZH^{k-1}$ (`make_paper.tex` lines 141–148). -/
def makeFlattenedMatrix (M H : Matrix (Fin k) (Fin k) R) (m : ℕ) :
    Matrix (Fin (k + k)) (Fin (k * k)) R :=
  Matrix.of fun r c ↦
    let ij := finProdFinEquiv.symm c
    Fin.addCases
      (fun i ↦ (H ^ (i : ℕ) * M) ij.1 ij.2)
      (fun i ↦ -(makeZ M H m * H ^ (i : ℕ)) ij.1 ij.2) r

@[simp, grind =]
theorem makeFlattenedMatrix_castAdd (M H : Matrix (Fin k) (Fin k) R) (m : ℕ)
    (i : Fin k) (c : Fin (k * k)) :
    makeFlattenedMatrix M H m (Fin.castAdd k i) c =
      (H ^ (i : ℕ) * M) (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2 := by
  dsimp [makeFlattenedMatrix]
  exact Fin.addCases_left i

@[grind =]
theorem makeFlattenedMatrix_natAdd (M H : Matrix (Fin k) (Fin k) R) (m : ℕ)
    (i : Fin k) (c : Fin (k * k)) :
    makeFlattenedMatrix M H m (Fin.natAdd k i) c =
      -(makeZ M H m * H ^ (i : ℕ)) (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2 := by
  dsimp [makeFlattenedMatrix]
  exact Fin.addCases_right i

/-- Multiplying `makeFlattenedMatrix M H m` on the left by `makeCoeffEquiv R k v` evaluates the
flattened $k^2$ entries of `makeLinearSystemMap M H m v`. -/
theorem vecMul_makeFlattenedMatrix_apply (M H : Matrix (Fin k) (Fin k) R) (m : ℕ)
    (v : (Fin k → R) × (Fin k → R)) (c : Fin (k * k)) :
    (makeCoeffEquiv R k v ᵥ* makeFlattenedMatrix M H m) c =
      makeLinearSystemMap M H m v (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2 := by
  rw [Matrix.vecMul, dotProduct, Fin.sum_univ_add]
  simp only [makeCoeffEquiv_apply_castAdd, makeCoeffEquiv_apply_natAdd,
    makeFlattenedMatrix_castAdd, makeFlattenedMatrix_natAdd, mul_neg, Finset.sum_neg_distrib,
    ← sub_eq_add_neg, makeLinearSystemMap_apply, Matrix.sub_apply]
  congr 1
  · rw [evalTrunc_def, Finset.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  · rw [evalTrunc_def, Finset.mul_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp

/-- Left-kernel membership for `makeFlattenedMatrix M H m` is equivalent to membership in
`makeSolutionSubmodule M H m`. -/
theorem vecMul_makeFlattenedMatrix_eq_zero_iff (M H : Matrix (Fin k) (Fin k) R) (m : ℕ)
    (u : Fin (k + k) → R) :
    u ᵥ* makeFlattenedMatrix M H m = 0 ↔
      (makeCoeffEquiv R k).symm u ∈ makeSolutionSubmodule M H m := by
  have hu : u = makeCoeffEquiv R k ((makeCoeffEquiv R k).symm u) :=
    ((makeCoeffEquiv R k).apply_symm_apply u).symm
  rw [mem_makeSolutionSubmodule_iff, isMAKELinearSolution_iff_evalTrunc]
  constructor
  · intro h
    ext a b
    have hc := congrFun h (finProdFinEquiv (a, b))
    rw [hu, vecMul_makeFlattenedMatrix_apply] at hc
    simpa [sub_eq_zero] using hc
  · intro h
    ext c
    rw [hu, vecMul_makeFlattenedMatrix_apply, makeLinearSystemMap_apply, h, sub_self]
    rfl

/-- The $2k \times (k^2 + 2k)$ augmented matrix $[L \mid I_{2k}]$ formed by placing
`makeFlattenedMatrix M H m` on the left and the $2k \times 2k$ identity matrix on the right
(`make_paper.tex` lines 146–148). -/
def makeAugmentedMatrix (M H : Matrix (Fin k) (Fin k) R) (m : ℕ) :
    Matrix (Fin (k + k)) (Fin (k * k + (k + k))) R :=
  Matrix.of fun r c ↦
    Fin.addCases
      (fun j ↦ makeFlattenedMatrix M H m r j)
      (fun j ↦ (1 : Matrix (Fin (k + k)) (Fin (k + k)) R) r j) c

@[simp, grind =]
theorem makeAugmentedMatrix_left (M H : Matrix (Fin k) (Fin k) R) (m : ℕ)
    (r : Fin (k + k)) (j : Fin (k * k)) :
    makeAugmentedMatrix M H m r (Fin.castAdd (k + k) j) = makeFlattenedMatrix M H m r j := by
  dsimp [makeAugmentedMatrix]
  exact Fin.addCases_left j

@[simp, grind =]
theorem makeAugmentedMatrix_right (M H : Matrix (Fin k) (Fin k) R) (m : ℕ)
    (r j : Fin (k + k)) :
    makeAugmentedMatrix M H m r (Fin.natAdd (k * k) j) =
      (1 : Matrix (Fin (k + k)) (Fin (k + k)) R) r j := by
  dsimp [makeAugmentedMatrix]
  exact Fin.addCases_right j

/-- Left-multiplying the augmented matrix $[L \mid I_{2k}]$ by $E$ produces $E L$ in the left
$2k \times k^2$ block. -/
@[simp, grind =]
theorem mul_makeAugmentedMatrix_left (M H : Matrix (Fin k) (Fin k) R) (m : ℕ)
    (E : Matrix (Fin (k + k)) (Fin (k + k)) R) (r : Fin (k + k)) (j : Fin (k * k)) :
    (E * makeAugmentedMatrix M H m) r (Fin.castAdd (k + k) j) =
      (E * makeFlattenedMatrix M H m) r j := by
  simp [Matrix.mul_apply]

/-- Left-multiplying the augmented matrix $[L \mid I_{2k}]$ by $E$ produces $E$ in the right
$2k \times 2k$ block. -/
@[simp, grind =]
theorem mul_makeAugmentedMatrix_right (M H : Matrix (Fin k) (Fin k) R) (m : ℕ)
    (E : Matrix (Fin (k + k)) (Fin (k + k)) R) (r j : Fin (k + k)) :
    (E * makeAugmentedMatrix M H m) r (Fin.natAdd (k * k) j) = E r j := by
  have h : (E * (1 : Matrix (Fin (k + k)) (Fin (k + k)) R)) r j = E r j := by simp
  simpa [Matrix.mul_apply] using h

end FlattenedMatrix

section RowReductionBasis

variable {F : Type*} [Field F]

/-- The nonzero rows of any matrix in row-echelon form over a field are linearly independent. -/
theorem linearIndependent_nonzero_rows_of_isRowEchelon {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) F} (hA : A.IsRowEchelon) :
    LinearIndependent F (fun i : {i : Fin m // A i ≠ 0} ↦ A i.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  let s : Finset {i : Fin m // A i ≠ 0} := Finset.univ.filter (fun i ↦ c i ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i₀ : {i : Fin m // A i ≠ 0} := s.min' hs
  have hi₀_mem : i₀ ∈ s := Finset.min'_mem s hs
  have hi₀_ne : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  obtain ⟨p₀, hp₀⟩ := Matrix.row_ne_zero_iff_exists_isLeadingEntry.mp i₀.2
  have hsum := congrFun hc p₀
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsum
  have hsingle : ∑ i : {i : Fin m // A i ≠ 0}, c i * A i.1 p₀ = c i₀ * A i₀.1 p₀ := by
    refine Finset.sum_eq_single i₀ ?_ ?_
    · intro i _ hi_ne
      by_cases hci : c i = 0
      · simp [hci]
      · have hi_mem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
        have hle : i₀ ≤ i := Finset.min'_le s i hi_mem
        have hlt : i₀.1 < i.1 := lt_of_le_of_ne hle (fun h ↦ hi_ne (Subtype.ext h.symm))
        have hzero : A i.1 p₀ = 0 := hA hlt hp₀.1
        simp [hzero]
    · intro h
      exact absurd (Finset.mem_univ i₀) h
  rw [hsingle] at hsum
  exact mul_ne_zero hi₀_ne hp₀.2 hsum

private theorem vecMulLinear_injective_of_isUnit {m : ℕ}
    {E : Matrix (Fin m) (Fin m) F} (hE : IsUnit E) :
    Function.Injective (Matrix.vecMulLinear E) := by
  obtain ⟨Einv, hEEinv, _⟩ := isUnit_iff_exists.mp hE
  intro u v huv
  have h1 : (u ᵥ* E) ᵥ* Einv = (v ᵥ* E) ᵥ* Einv := congrArg (· ᵥ* Einv) huv
  simpa [Matrix.vecMul_vecMul, hEEinv] using h1

private theorem leftKernel_li_helper {m n : ℕ}
    {L : Matrix (Fin m) (Fin n) F} {E : Matrix (Fin m) (Fin m) F}
    (hE : IsUnit E)
    (hmem : ∀ i : {i : Fin m // (E * L) i = 0},
      E i.1 ∈ LinearMap.ker (Matrix.vecMulLinear L)) :
    LinearIndependent F (fun i : {i : Fin m // (E * L) i = 0} ↦
      (⟨E i.1, hmem i⟩ : LinearMap.ker (Matrix.vecMulLinear L))) := by
  classical
  let A : Matrix (Fin m) (Fin n) F := E * L
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hval : ∑ j : {j : Fin m // A j = 0}, c j • E j.1 = 0 := by
    simpa [A] using congrArg Subtype.val hc
  let w : Fin m → F := fun r ↦ if hr : A r = 0 then c ⟨r, hr⟩ else 0
  have hwE : w ᵥ* E = 0 := by
    ext j
    rw [Matrix.vecMul, dotProduct]
    have h1 := congrFun hval j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    rw [← Fintype.sum_subtype_add_sum_subtype (fun r : Fin m ↦ A r = 0) (fun r ↦ w r * E r j)]
    have hzero : ∑ r : {r : Fin m // ¬A r = 0}, w r.1 * E r.1 j = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by simp [w, r.2]
    have hsame : ∑ r : {r : Fin m // A r = 0}, w r.1 * E r.1 j =
        ∑ r : {r : Fin m // A r = 0}, c r * E r.1 j :=
      Finset.sum_congr rfl fun r _ ↦ by simp [w, r.2]
    rw [hzero, add_zero, hsame, h1]
    rfl
  have hw0 : w = 0 := by
    apply vecMulLinear_injective_of_isUnit hE
    simpa [Matrix.vecMulLinear_apply] using hwE
  have hwi := congrFun hw0 i.1
  simpa [w, A, i.2] using hwi

private theorem eq_zero_of_vecMul_eq_zero_of_isRowEchelon {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) F} (hA : A.IsRowEchelon)
    {c : Fin m → F} (hc : c ᵥ* A = 0) {r : Fin m} (hr : A r ≠ 0) :
    c r = 0 := by
  classical
  by_contra hcr
  let s : Finset (Fin m) := Finset.univ.filter (fun i ↦ c i ≠ 0 ∧ A i ≠ 0)
  have hs : s.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcr, hr⟩⟩
  let i₀ : Fin m := s.min' hs
  have hi₀ : c i₀ ≠ 0 ∧ A i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  obtain ⟨p₀, hp₀⟩ := Matrix.row_ne_zero_iff_exists_isLeadingEntry.mp hi₀.2
  have hsum := congrFun hc p₀
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hsum
  have hsingle : ∑ i : Fin m, c i * A i p₀ = c i₀ * A i₀ p₀ := by
    refine Finset.sum_eq_single i₀ ?_ (fun h ↦ absurd (Finset.mem_univ i₀) h)
    intro i _ hi_ne
    by_cases hci : c i = 0
    · simp [hci]
    · by_cases hAi : A i = 0
      · simp [hAi]
      · have hle : i₀ ≤ i :=
          Finset.min'_le s i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci, hAi⟩)
        have hlt : i₀ < i := lt_of_le_of_ne hle hi_ne.symm
        simp [hA hlt hp₀.1]
  rw [hsingle] at hsum
  exact mul_ne_zero hi₀.1 hp₀.2 hsum

private theorem leftKernel_span_helper {m n : ℕ}
    {L : Matrix (Fin m) (Fin n) F} {E : Matrix (Fin m) (Fin m) F}
    (hE : IsUnit E) (hEL : (E * L).IsRowEchelon)
    (hmem : ∀ i : {i : Fin m // (E * L) i = 0},
      E i.1 ∈ LinearMap.ker (Matrix.vecMulLinear L)) :
    ⊤ ≤ Submodule.span F (Set.range fun i : {i : Fin m // (E * L) i = 0} ↦
      (⟨E i.1, hmem i⟩ : LinearMap.ker (Matrix.vecMulLinear L))) := by
  classical
  intro ⟨v, hv⟩ _
  obtain ⟨Einv, _, hEinvE⟩ := isUnit_iff_exists.mp hE
  let c : Fin m → F := v ᵥ* Einv
  have hvE : c ᵥ* E = v := by
    simp [c, Matrix.vecMul_vecMul, hEinvE]
  have hcEL : c ᵥ* (E * L) = 0 := by
    rw [← Matrix.vecMul_vecMul, hvE]
    exact hv
  have hc_zero : ∀ r : Fin m, (E * L) r ≠ 0 → c r = 0 := fun r hr ↦
    eq_zero_of_vecMul_eq_zero_of_isRowEchelon hEL hcEL hr
  have hv_eq : (⟨v, hv⟩ : LinearMap.ker (Matrix.vecMulLinear L)) =
      ∑ i : {i : Fin m // (E * L) i = 0}, c i.1 • ⟨E i.1, hmem i⟩ := by
    ext j
    rw [Submodule.coe_sum, Finset.sum_apply]
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
    have hj := congrFun hvE j
    rw [Matrix.vecMul, dotProduct] at hj
    have hsplit := Fintype.sum_subtype_add_sum_subtype (fun r : Fin m ↦ (E * L) r = 0)
      (fun r ↦ c r * E r j)
    have hpart1 : ∑ r : {r : Fin m // ¬(E * L) r = 0}, c r.1 * E r.1 j = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by rw [hc_zero r.1 r.2, zero_mul]
    rw [hpart1, add_zero] at hsplit
    exact hj.symm.trans hsplit.symm
  rw [hv_eq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- If an invertible matrix $E$ reduces $L$ so that $E L$ is in row-echelon form, then the rows
of $E$ whose corresponding rows in $E L$ are zero form a basis of the left kernel
$\{v \mid v L = 0\}$ (`make_paper.tex` lines 149–152). -/
noncomputable def leftKernelBasis_of_isRowEchelon {m n : ℕ}
    (L : Matrix (Fin m) (Fin n) F) (E : Matrix (Fin m) (Fin m) F)
    (hE : IsUnit E) (hEL : (E * L).IsRowEchelon) :
    Module.Basis {i : Fin m // (E * L) i = 0} F (LinearMap.ker (Matrix.vecMulLinear L)) := by
  have hmem : ∀ i : {i : Fin m // (E * L) i = 0},
      E i.1 ∈ LinearMap.ker (Matrix.vecMulLinear L) := by
    intro i
    rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply]
    ext j
    have hrow : (E i.1 ᵥ* L) j = (E * L) i.1 j := by
      simp [Matrix.vecMul, dotProduct, Matrix.mul_apply]
    rw [hrow, i.2]
  exact Module.Basis.mk (v := fun i ↦ ⟨E i.1, hmem i⟩)
    (leftKernel_li_helper hE hmem) (leftKernel_span_helper hE hEL hmem)

@[simp, grind =]
theorem leftKernelBasis_of_isRowEchelon_apply {m n : ℕ}
    (L : Matrix (Fin m) (Fin n) F) (E : Matrix (Fin m) (Fin m) F)
    (hE : IsUnit E) (hEL : (E * L).IsRowEchelon)
    (i : {i : Fin m // (E * L) i = 0}) :
    (leftKernelBasis_of_isRowEchelon L E hE hEL i).1 = E i.1 := by
  simp [leftKernelBasis_of_isRowEchelon]

/-- The right-hand rows of the row-reduced augmented matrix $[E L \mid E]$ corresponding to zero
rows of $E L$ form a basis of `makeSolutionSubmodule M H m` (`make_paper.tex` Section 4, lines
145–152). -/
noncomputable def makeSolutionBasis_of_isRowEchelon {k : ℕ}
    (M H : Matrix (Fin k) (Fin k) F) (m : ℕ)
    (E : Matrix (Fin (k + k)) (Fin (k + k)) F)
    (hE : IsUnit E) (hEL : (E * makeFlattenedMatrix M H m).IsRowEchelon) :
    Module.Basis {i : Fin (k + k) // (E * makeFlattenedMatrix M H m) i = 0} F
      (makeSolutionSubmodule M H m) := by
  let e : LinearMap.ker (Matrix.vecMulLinear (makeFlattenedMatrix M H m)) ≃ₗ[F]
      makeSolutionSubmodule M H m :=
    (LinearEquiv.ofEq _ _ (by
      ext u
      simp only [LinearMap.mem_ker, Matrix.vecMulLinear_apply, Submodule.mem_comap]
      exact vecMul_makeFlattenedMatrix_eq_zero_iff M H m u))
    |>.trans (LinearEquiv.ofSubmodule' (makeCoeffEquiv F k).symm (makeSolutionSubmodule M H m))
  exact (leftKernelBasis_of_isRowEchelon (makeFlattenedMatrix M H m) E hE hEL).map e

@[simp, grind =]
theorem makeSolutionBasis_of_isRowEchelon_apply {k : ℕ}
    (M H : Matrix (Fin k) (Fin k) F) (m : ℕ)
    (E : Matrix (Fin (k + k)) (Fin (k + k)) F)
    (hE : IsUnit E) (hEL : (E * makeFlattenedMatrix M H m).IsRowEchelon)
    (i : {i : Fin (k + k) // (E * makeFlattenedMatrix M H m) i = 0}) :
    (makeSolutionBasis_of_isRowEchelon M H m E hE hEL i).1 =
      (makeCoeffEquiv F k).symm (E i.1) := by
  simp [makeSolutionBasis_of_isRowEchelon]

/-- The dimension of `makeSolutionSubmodule M H m` equals the number of zero rows in the
row-reduced left block $E L$. -/
theorem finrank_makeSolutionSubmodule_eq_natCard_zero_rows {k : ℕ}
    (M H : Matrix (Fin k) (Fin k) F) (m : ℕ)
    (E : Matrix (Fin (k + k)) (Fin (k + k)) F)
    (hE : IsUnit E) (hEL : (E * makeFlattenedMatrix M H m).IsRowEchelon) :
    Module.finrank F (makeSolutionSubmodule M H m) =
      Nat.card {i : Fin (k + k) // (E * makeFlattenedMatrix M H m) i = 0} := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact Module.finrank_eq_card_basis (makeSolutionBasis_of_isRowEchelon M H m E hE hEL)

/-- Over any field $F$, every matrix $L \in F^{m \times n}$ can be reduced to reduced row-echelon
form by left multiplication with an invertible matrix $E \in \mathrm{GL}_m(F)$, justifying the
row-reduction step of Section 4 (`make_paper.tex` lines 149–152). -/
theorem exists_isUnit_isReducedRowEchelon {m n : ℕ}
    (L : Matrix (Fin m) (Fin n) F) :
    ∃ E : Matrix (Fin m) (Fin m) F, IsUnit E ∧ (E * L).IsReducedRowEchelon := by
  classical
  let rows : List (Fin n → F) := List.ofFn L
  let r : ℕ := (TauCeti.rowReduce rows).length
  let R₀ : Matrix (Fin r) (Fin n) F := TauCeti.rowReduceMatrix rows
  have hR₀_rref : R₀.IsReducedRowEchelon := TauCeti.isReducedRowEchelon_rowReduceMatrix rows
  have hR₀_nz : ∀ i : Fin r, R₀ i ≠ 0 := fun i ↦
    (TauCeti.isLeadingEntry_rowReduceMatrix rows i).row_ne_zero
  have hR₀_li : LinearIndependent F R₀ :=
    PaperLib.Matrix.IsReducedRowEchelon.linearIndependent hR₀_rref hR₀_nz
  have hspan_rows : Submodule.span F (Set.range R₀) = Submodule.span F (Set.range L) := by
    have h1 : Set.range R₀ = {v | v ∈ (TauCeti.rowReduce rows).map Prod.snd} :=
      TauCeti.range_row_rowReduceMatrix rows
    have h2 : {v | v ∈ rows} = Set.range L := by
      ext v
      exact List.mem_ofFn
    rw [h1, TauCeti.span_rowReduce rows, h2]
  have hspan_range : Submodule.span F (Set.range L) = LinearMap.range (Matrix.vecMulLinear L) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      ext j
      simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    · rintro _ ⟨u, rfl⟩
      have hu : Matrix.vecMulLinear L u = ∑ i : Fin m, u i • L i := by
        ext j
        simp [Matrix.vecMul, dotProduct]
      rw [hu]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hu_exists : ∀ i : Fin r, ∃ u : Fin m → F, u ᵥ* L = R₀ i := by
    intro i
    have hmem : R₀ i ∈ LinearMap.range (Matrix.vecMulLinear L) := by
      rw [← hspan_range, ← hspan_rows]
      exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨u, hu⟩ := hmem
    exact ⟨u, hu⟩
  choose u hu using hu_exists
  let K : Submodule F (Fin m → F) := LinearMap.ker (Matrix.vecMulLinear L)
  let d : ℕ := Module.finrank F K
  let bK : Module.Basis (Fin d) F K := Module.finBasis F K
  have hrd : r + d = m := by
    have hr_eq : r = Module.finrank F (LinearMap.range (Matrix.vecMulLinear L)) := by
      rw [← hspan_range, ← hspan_rows]
      exact (PaperLib.Matrix.IsReducedRowEchelon.finrank_span_range hR₀_rref hR₀_nz).symm
    have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.vecMulLinear L)
    rw [Module.finrank_fin_fun] at hrn
    dsimp only [d, K]
    rw [hr_eq]
    exact hrn
  let eIdx : Fin (r + d) ≃ Fin m := finCongr hrd
  let E : Matrix (Fin m) (Fin m) F :=
    Matrix.of fun i ↦ Fin.addCases u (fun j ↦ (bK j).1) (eIdx.symm i)
  have hEL_row : ∀ i : Fin m, (E * L) i =
      Fin.addCases (fun a ↦ R₀ a) (fun _ : Fin d ↦ (0 : Fin n → F)) (eIdx.symm i) := by
    intro i
    have hmul : (E * L) i = E i ᵥ* L := by
      ext c
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
    rw [hmul]
    change (Fin.addCases u (fun j ↦ (bK j).1) (eIdx.symm i)) ᵥ* L = _
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) (eIdx.symm i)
    · rw [Fin.addCases_left, Fin.addCases_left]
      exact hu a
    · rw [Fin.addCases_right, Fin.addCases_right]
      exact (bK b).2
  have hE_unit : IsUnit E := by
    have hinj : Function.Injective (Matrix.vecMulLinear E) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hsumE : ∑ a : Fin r, v (eIdx (Fin.castAdd d a)) • u a +
          ∑ b : Fin d, v (eIdx (Fin.natAdd r b)) • (bK b).1 = 0 := by
        ext c
        have hvc := congrFun hv c
        simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.zero_apply] at hvc
        rw [← Equiv.sum_comp eIdx, Fin.sum_univ_add] at hvc
        simpa [E] using hvc
      have hv1 : ∀ a : Fin r, v (eIdx (Fin.castAdd d a)) = 0 := by
        have hL0 : ∑ a : Fin r, v (eIdx (Fin.castAdd d a)) • R₀ a = 0 := by
          have hmap := congrArg (Matrix.vecMulLinear L) hsumE
          simp only [map_add, map_sum, map_smul, map_zero] at hmap
          have hterm1 : ∀ a : Fin r, Matrix.vecMulLinear L (u a) = R₀ a := hu
          have hterm2 : ∀ b : Fin d, Matrix.vecMulLinear L (bK b).1 = 0 := fun b ↦ (bK b).2
          simpa [hterm1, hterm2] using hmap
        exact Fintype.linearIndependent_iff.mp hR₀_li _ hL0
      have hv2 : ∀ b : Fin d, v (eIdx (Fin.natAdd r b)) = 0 := by
        have hK0 : ∑ b : Fin d, v (eIdx (Fin.natAdd r b)) • bK b = 0 := by
          apply Subtype.ext
          rw [Submodule.coe_sum]
          simpa [hv1] using hsumE
        exact Fintype.linearIndependent_iff.mp bK.linearIndependent _ hK0
      ext i
      have hi : i = eIdx (eIdx.symm i) := (eIdx.apply_symm_apply i).symm
      rw [hi]
      refine Fin.addCases hv1 hv2 (eIdx.symm i)
    have hdet : E.det ≠ 0 := by
      intro hdet0
      have hdetT : Eᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdet0
      obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
      have hwE : Matrix.vecMulLinear E w = 0 := by
        ext j
        have h := congrFun hw j
        simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
          using h
      exact hw0 (hinj (by simpa using hwE))
    exact (Matrix.isUnit_iff_isUnit_det E).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hEL_lt : ∀ i : Fin m, (hi : i.1 < r) → (E * L) i = R₀ ⟨i.1, hi⟩ := by
    intro i hi
    rw [hEL_row i]
    have hsymm : eIdx.symm i = Fin.castAdd d ⟨i.1, hi⟩ := by
      apply Fin.ext
      simp [eIdx]
    rw [hsymm]
    exact Fin.addCases_left ⟨i.1, hi⟩
  have hEL_ge : ∀ i : Fin m, r ≤ i.1 → (E * L) i = 0 := by
    intro i hi
    rw [hEL_row i]
    have hsymm : eIdx.symm i = Fin.natAdd r ⟨i.1 - r, by omega⟩ := by
      apply Fin.ext
      simp [eIdx]
      omega
    rw [hsymm]
    exact Fin.addCases_right ⟨i.1 - r, by omega⟩
  have hEL_rref : (E * L).IsReducedRowEchelon := by
    refine ⟨?_, ?_, ?_⟩
    · intro i₁ i₂ hlt j₁ hj₁
      by_cases hi₂ : i₂.1 < r
      · have hi₁ : i₁.1 < r := lt_trans hlt hi₂
        rw [hEL_lt i₂ hi₂]
        have hj₁' : ∀ j₂ < j₁, R₀ ⟨i₁.1, hi₁⟩ j₂ = 0 := by
          intro j₂ hj₂
          simpa [hEL_lt i₁ hi₁] using hj₁ j₂ hj₂
        exact hR₀_rref.isRowEchelon (show (⟨i₁.1, hi₁⟩ : Fin r) < ⟨i₂.1, hi₂⟩ from hlt) hj₁'
      · rw [hEL_ge i₂ (Nat.le_of_not_lt hi₂)]
        rfl
    · intro i c hc
      by_cases hi : i.1 < r
      · have hc' : R₀.IsLeadingEntry ⟨i.1, hi⟩ c := by
          simpa [Matrix.IsLeadingEntry, hEL_lt i hi] using hc
        simpa [hEL_lt i hi] using hR₀_rref.eq_one hc'
      · exfalso
        exact hc.row_ne_zero (hEL_ge i (Nat.le_of_not_lt hi))
    · intro i₁ i₂ c hlt hc
      by_cases hi₂ : i₂.1 < r
      · have hi₁ : i₁.1 < r := lt_trans hlt hi₂
        have hc' : R₀.IsLeadingEntry ⟨i₂.1, hi₂⟩ c := by
          simpa [Matrix.IsLeadingEntry, hEL_lt i₂ hi₂] using hc
        simpa [hEL_lt i₁ hi₁] using
          hR₀_rref.eq_zero (show (⟨i₁.1, hi₁⟩ : Fin r) < ⟨i₂.1, hi₂⟩ from hlt) hc'
      · exfalso
        exact hc.row_ne_zero (hEL_ge i₂ (Nat.le_of_not_lt hi₂))
  exact ⟨E, hE_unit, hEL_rref⟩

end RowReductionBasis

section AttackKey

variable {k : ℕ} {R : Type*} [CommRing R]

/-- The four-step attack key recovery formula $K = f(H) B g(H)^{-1} + A$ from Section 4 of
Monico–Mahalanobis (`make_paper.tex` lines 129–136). -/
noncomputable def makeAttackKey (H A B : Matrix (Fin k) (Fin k) R) (f g : Fin k → R) :
    Matrix (Fin k) (Fin k) R :=
  evalTrunc H f * B * (evalTrunc H g)⁻¹ + A

/-- Unfolding lemma for `makeAttackKey`. -/
@[grind =]
theorem makeAttackKey_def (H A B : Matrix (Fin k) (Fin k) R) (f g : Fin k → R) :
    makeAttackKey H A B f g = evalTrunc H f * B * (evalTrunc H g)⁻¹ + A := by
  rfl

/-- Any solution $(f, g) \in \mathrm{makeSolutionSubmodule}(M, H, m)$ with
$\mathrm{evalTrunc}(H, g)$ invertible recovers Alice and Bob's shared secret key
$K = \mathrm{makeSharedKey}(M, H, m, n)$ from the public matrices $A = \mathrm{makeSum}(M, H, m)$
and $B = \mathrm{makeSum}(M, H, n)$ (`make_paper.tex` Sections 3–4, lines 102–117 and 129–136). -/
theorem makeAttackKey_eq_makeSharedKey (M H : Matrix (Fin k) (Fin k) R) (m n : ℕ)
    (f g : Fin k → R) (hsol : (f, g) ∈ makeSolutionSubmodule M H m)
    (hg : IsUnit (evalTrunc H g)) :
    makeAttackKey H (makeSum M H m) (makeSum M H n) f g = makeSharedKey M H m n := by
  have hdet : IsUnit (evalTrunc H g).det := (Matrix.isUnit_iff_isUnit_det _).mp hg
  have hR_inv : evalTrunc H g * (evalTrunc H g)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hL_inv : (evalTrunc H g)⁻¹ * evalTrunc H g = 1 := Matrix.nonsing_inv_mul _ hdet
  have hRH : Commute (evalTrunc H f) H := commute_evalTrunc H f
  have hGH : Commute (evalTrunc H g) H := commute_evalTrunc H g
  have hSH : Commute (evalTrunc H g)⁻¹ H := by
    change (evalTrunc H g)⁻¹ * H = H * (evalTrunc H g)⁻¹
    calc
      (evalTrunc H g)⁻¹ * H
        = (evalTrunc H g)⁻¹ * H * (evalTrunc H g * (evalTrunc H g)⁻¹) := by
          rw [hR_inv, mul_one]
      _ = (evalTrunc H g)⁻¹ * (H * evalTrunc H g) * (evalTrunc H g)⁻¹ := by
          simp only [mul_assoc]
      _ = (evalTrunc H g)⁻¹ * (evalTrunc H g * H) * (evalTrunc H g)⁻¹ := by
          rw [hGH.eq]
      _ = ((evalTrunc H g)⁻¹ * evalTrunc H g) * H * (evalTrunc H g)⁻¹ := by
          simp only [mul_assoc]
      _ = H * (evalTrunc H g)⁻¹ := by rw [hL_inv, one_mul]
  have hfeq : evalTrunc H f * M = makeZ M H m * evalTrunc H g := by
    simpa using hsol
  have hRMS : evalTrunc H f * M * (evalTrunc H g)⁻¹ =
      H * makeSum M H m * H + M - makeSum M H m := by
    rw [hfeq, mul_assoc, hR_inv, mul_one, makeZ_def]
  exact lemma_RS M H (evalTrunc H f) (evalTrunc H g)⁻¹ m n hRH hSH hRMS

/-- When the solution space `makeSolutionSubmodule M H m` has dimension $1$ over a finite field
$F$, every nonzero solution $v = (f, g)$ directly recovers the shared key $K$ via `makeAttackKey`
(`make_paper.tex` lines 122–124 and 131–136). -/
theorem makeAttackKey_eq_makeSharedKey_of_finrank_eq_one [NeZero k] {F : Type*} [Field F] [Finite F]
    (M H : Matrix (Fin k) (Fin k) F) (m n : ℕ) (hH : IsUnit H)
    (hdim : Module.finrank F (makeSolutionSubmodule M H m) = 1)
    {v : (Fin k → F) × (Fin k → F)} (hv : v ∈ makeSolutionSubmodule M H m) (hne : v ≠ 0) :
    makeAttackKey H (makeSum M H m) (makeSum M H n) v.1 v.2 = makeSharedKey M H m n :=
  makeAttackKey_eq_makeSharedKey M H m n v.1 v.2 hv
    (isUnit_evalTrunc_of_finrank_makeSolutionSubmodule_eq_one M H m hH hdim hv hne)

end AttackKey

end Papers.arxiv_2012_00283
