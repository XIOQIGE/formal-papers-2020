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
public import Papers.arxiv_2012_03013.BlockMatrices
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Tree Code Construction from Totally Full Rank Block Matrices and Singleton Bound

This module formalizes the tree code construction of Section 3 (Proposition 1), its generalization
to `(2t + 1, t)`-codes in Section 4 (the distance part of Proposition 3), and the asymptotic
Singleton bound for linear `(s, t)`-tree codes in Section 4 (Proposition 4) of Pavel Pudlák,
*"On matrices potentially useful for tree codes"* (`arXiv:2012.03013v1`), on canonical `Matrix`
and `TauCeti.LinearCode` carriers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_03013.normalFormExtend`,
  `Papers.arxiv_2012_03013.interleaveIdentity`,
  `Papers.arxiv_2012_03013.normalFormExtendSucc`: normal-form extension of `(s - t, t)`-block
  matrices to `(s, t)`-block matrices by placing `t × t` identity blocks on the diagonal and zero
  blocks off the diagonal, with `(3, 1)` and `(2t + 1, t)` specializations.
* `Papers.arxiv_2012_03013.isNormalFormBlockMatrix_normalFormExtend`,
  `Papers.arxiv_2012_03013.isLinearTreeCode_blockColCode_normalFormExtend`,
  `Papers.arxiv_2012_03013.treeCodeRate_blockColCode_normalFormExtend`: normal-form,
  prefix-injectivity, linear tree code, and rate properties of normal-form extensions.
* `Papers.arxiv_2012_03013.lt_half_treeCodeMinRelDist_blockColCode_normalFormExtend`,
  `Papers.arxiv_2012_03013.lt_half_treeCodeMinRelDist_of_normalFormExtend`,
  `Papers.arxiv_2012_03013.exists_linearTreeCode_two_mul_add_one`,
  `Papers.arxiv_2012_03013.proposition_one_treeCode`: strict lower bound `1 / 2 < δ` on the
  minimum block relative distance of tree codes constructed from totally full rank
  lower-triangular block matrices, yielding rate `1 / 3` and distance `> 1 / 2` for `t = 1` and
  rate + distance `≥ 1 - 1 / (4t + 2)` for `(2t + 1, t)`.
* `Papers.arxiv_2012_03013.linearTreeCode_singleton_bound`: asymptotic Singleton bound
  `r + δ ≤ 1 + 1 / (c * n)` for linear `(s, t)`-tree codes (`0 < t < s`).

## Source correspondence

Compiled source `matrices.tex` (`arXiv:2012.03013v1`):
* Section 3, Proposition 1 (, `L110-L145`): `(3, 1)` linear tree code of rate `1 / 3`
  and minimum relative distance `> 1 / 2` from a `(2, 1)`-block triangular totally full rank
  matrix.
* Section 4, Proposition 3 (`L213-L234`, `L233` deterministic distance bound): `(2t + 1, t)`
  normal-form extension with rate `t / (2t + 1)`, minimum relative distance `> 1 / 2` (hence
  `≥ 1 / 2`), and sum `≥ 1 - 1 / (4t + 2)`.
* Section 4, Proposition 4 (`L238-L257`): asymptotic Singleton bound `r + δ ≤ 1 + 1 / (c_{s,t} n)`
  for linear `(s, t)`-tree codes (`0 < t < s`).

## Formalization Notes

`linearTreeCode_singleton_bound` uses the valid lower bound `(s - t) * (l + 1) ≥ k * t` in place
of the reversed intermediate inequalities in `matrices.tex` (`L248-L254`); see
`Papers/arxiv_2012_03013/Errata.lean`.
-/

public section

namespace Papers.arxiv_2012_03013

open scoped Matrix

/-! ### Normal-form extension of lower-triangular block matrices -/

/-- Extend an `n × n` `(s - t, t)`-block matrix `M` (`t ≤ s`) to an `(s, t)`-block matrix in
normal form by placing the `t × t` identity matrix in the top `t` rows of each diagonal block,
the `t × t` zero matrix in the top `t` rows of each off-diagonal block, and `M` in the remaining
`s - t` rows of every block. -/
def normalFormExtend {n s t : ℕ} (ht : t ≤ s) {F : Type*} [Zero F] [One F]
    (M : BlockMatrix n n (s - t) t F) : BlockMatrix n n s t F :=
  Matrix.of fun i j ↦ Matrix.of fun r c ↦
    if h : r.1 < t then
      if i = j then (1 : Matrix (Fin t) (Fin t) F) ⟨r.1, h⟩ c else 0
    else
      M i j ⟨r.1 - t, by omega⟩ c

/-- Unapplied definitional equation for `normalFormExtend`. -/
theorem normalFormExtend_def {n s t : ℕ} (ht : t ≤ s) {F : Type*} [Zero F] [One F]
    (M : BlockMatrix n n (s - t) t F) :
    normalFormExtend ht M =
      Matrix.of fun i j ↦ Matrix.of fun r c ↦
        if h : r.1 < t then
          if i = j then (1 : Matrix (Fin t) (Fin t) F) ⟨r.1, h⟩ c else 0
        else
          M i j ⟨r.1 - t, by omega⟩ c := by
  rfl

/-- Pointwise evaluation formula for `normalFormExtend`. -/
@[simp]
theorem normalFormExtend_apply {n s t : ℕ} (ht : t ≤ s) {F : Type*} [Zero F] [One F]
    (M : BlockMatrix n n (s - t) t F) (i j : Fin n) (r : Fin s) (c : Fin t) :
    normalFormExtend ht M i j r c =
      if h : r.1 < t then
        if i = j then (1 : Matrix (Fin t) (Fin t) F) ⟨r.1, h⟩ c else 0
      else
        M i j ⟨r.1 - t, by omega⟩ c := by
  rfl

/-- The top `t` rows of each diagonal block of `normalFormExtend ht M` form the `t × t` identity
matrix. -/
@[simp]
theorem normalFormExtend_submatrix_top_diag {n s t : ℕ} (ht : t ≤ s) {F : Type*} [Zero F] [One F]
    (M : BlockMatrix n n (s - t) t F) (i : Fin n) :
    ((normalFormExtend ht M) i i).submatrix (Fin.castLE ht) id = 1 := by
  ext r c
  simp only [Matrix.submatrix_apply, id_eq, normalFormExtend_apply, Fin.val_castLE, r.isLt,
    ↓reduceDIte, ↓reduceIte]
  rfl

/-- The top `t` rows of each off-diagonal block of `normalFormExtend ht M` form the `t × t` zero
matrix. -/
theorem normalFormExtend_submatrix_top_of_ne {n s t : ℕ} (ht : t ≤ s) {F : Type*} [Zero F] [One F]
    (M : BlockMatrix n n (s - t) t F) {i j : Fin n} (hij : i ≠ j) :
    ((normalFormExtend ht M) i j).submatrix (Fin.castLE ht) id = 0 := by
  ext r c
  simp [Fin.val_castLE, r.isLt, hij]

/-- The bottom `s - t` rows of block `(i, j)` of `normalFormExtend ht M` recover `M i j`. -/
theorem normalFormExtend_apply_add_left {n s t : ℕ} (ht : t ≤ s) {F : Type*} [Zero F] [One F]
    (M : BlockMatrix n n (s - t) t F) (i j : Fin n) (r : Fin (s - t)) (c : Fin t) :
    normalFormExtend ht M i j ⟨t + r.1, by omega⟩ c = M i j r c := by
  have hNotLt : ¬ t + r.1 < t := by omega
  simp [hNotLt]

/-- Consistency with `triangularPattern n` is preserved under `normalFormExtend`. -/
theorem isBlockConsistentWith_normalFormExtend {n s t : ℕ} (ht : t ≤ s)
    {F : Type*} [Zero F] [One F] {M : BlockMatrix n n (s - t) t F}
    (hM : IsBlockConsistentWith M (triangularPattern n)) :
    IsBlockConsistentWith (normalFormExtend ht M) (triangularPattern n) := by
  rw [isBlockConsistentWith_def] at hM ⊢
  intro i j hij
  have hijLt : i < j := by simpa using hij
  have hijNe : i ≠ j := hijLt.ne
  ext r c
  simp [normalFormExtend_apply, hijNe, hM i j hij]

/-- Extending a lower-triangular `(s - t, t)`-block matrix via `normalFormExtend` produces a block
matrix in normal form. -/
theorem isNormalFormBlockMatrix_normalFormExtend {n s t : ℕ} (ht : t ≤ s)
    {F : Type*} [Field F] {M : BlockMatrix n n (s - t) t F}
    (hM : IsBlockConsistentWith M (triangularPattern n)) :
    IsNormalFormBlockMatrix ht (normalFormExtend ht M) := by
  rw [isNormalFormBlockMatrix_def]
  exact ⟨isBlockConsistentWith_normalFormExtend ht hM,
    normalFormExtend_submatrix_top_diag ht M,
    fun i j hji ↦ normalFormExtend_submatrix_top_of_ne ht M hji.ne'⟩

/-- Every normal-form extension of a lower-triangular block matrix is prefix-injective. -/
theorem isPrefixInjectiveBlockMatrix_normalFormExtend {n s t : ℕ} (ht : t ≤ s)
    {F : Type*} [Field F] {M : BlockMatrix n n (s - t) t F}
    (hM : IsBlockConsistentWith M (triangularPattern n)) :
    IsPrefixInjectiveBlockMatrix (normalFormExtend ht M) :=
  (isNormalFormBlockMatrix_normalFormExtend ht hM).isPrefixInjective

/-- The column code of `normalFormExtend ht M` for a lower-triangular block matrix `M` is a linear
`(s, t)`-tree code of block length `n`. -/
theorem isLinearTreeCode_blockColCode_normalFormExtend {n s t : ℕ} (ht : t ≤ s)
    {F : Type*} [Field F] {M : BlockMatrix n n (s - t) t F}
    (hM : IsBlockConsistentWith M (triangularPattern n)) :
    IsLinearTreeCode n s t (blockColCode (normalFormExtend ht M)) :=
  (isLinearTreeCode_def n s t _).mpr ⟨normalFormExtend ht M,
    isBlockConsistentWith_normalFormExtend ht hM,
    isPrefixInjectiveBlockMatrix_normalFormExtend ht hM, rfl⟩

/-- The rate of the linear tree code generated by `normalFormExtend ht M` is `t / s`. -/
theorem treeCodeRate_blockColCode_normalFormExtend {n s t : ℕ}
    (hn : 1 ≤ n) (ht : t ≤ s)
    {F : Type*} [Field F] {M : BlockMatrix n n (s - t) t F}
    (hM : IsBlockConsistentWith M (triangularPattern n)) :
    treeCodeRate (blockColCode (normalFormExtend ht M)) = (t : ℝ) / (s : ℝ) :=
  treeCodeRate_eq_of_isLinearTreeCode hn
    (isLinearTreeCode_blockColCode_normalFormExtend ht hM)

/-- Interleave an `n × n` `(2, 1)`-block matrix `M` with the identity matrix by placing `1` at the
top of each diagonal block and `0` at the top of each off-diagonal block, yielding a
`(3, 1)`-block matrix. -/
abbrev interleaveIdentity {n : ℕ} {F : Type*} [Zero F] [One F]
    (M : BlockMatrix n n 2 1 F) : BlockMatrix n n 3 1 F :=
  normalFormExtend (by decide : 1 ≤ 3) M

/-- Extend an `n × n` `(t + 1, t)`-block matrix `M` to a `(2t + 1, t)`-block matrix in normal
form. -/
def normalFormExtendSucc {n t : ℕ} {F : Type*} [Zero F] [One F]
    (M : BlockMatrix n n (t + 1) t F) : BlockMatrix n n (2 * t + 1) t F :=
  normalFormExtend (by omega : t ≤ 2 * t + 1)
    (Matrix.of fun i j ↦ (M i j).submatrix (finCongr (by omega : 2 * t + 1 - t = t + 1)) id)

/-- Unapplied definitional equation for `normalFormExtendSucc`. -/
theorem normalFormExtendSucc_def {n t : ℕ} {F : Type*} [Zero F] [One F]
    (M : BlockMatrix n n (t + 1) t F) :
    normalFormExtendSucc M =
      normalFormExtend (by omega : t ≤ 2 * t + 1)
        (Matrix.of fun i j ↦
          (M i j).submatrix (finCongr (by omega : 2 * t + 1 - t = t + 1)) id) := by
  rfl

/-! ### Minimum relative distance bound for normal-form extensions -/

private lemma flattenBlockMatrix_mulVec_apply {m n a b : ℕ} {R : Type*} [Semiring R]
    (M : BlockMatrix m n a b R) (x : Fin n × Fin b → R) (i : Fin m) (r : Fin a) :
    ((flattenBlockMatrix M) *ᵥ x) (i, r) =
      ∑ j : Fin n, ((M i j) *ᵥ fun c ↦ x (j, c)) r := by
  simp only [Matrix.mulVec, dotProduct, flattenBlockMatrix_apply]
  rw [Fintype.sum_prod_type]

private lemma normalFormExtend_mulVec_top {n s t : ℕ} (ht : t ≤ s) {F : Type*} [Semiring F]
    (M : BlockMatrix n n (s - t) t F) (x : Fin n × Fin t → F) (i : Fin n) (c : Fin t) :
    ((flattenBlockMatrix (normalFormExtend ht M)) *ᵥ x) (i, Fin.castLE ht c) = x (i, c) := by
  rw [flattenBlockMatrix_mulVec_apply]
  have hTerm : ∀ j : Fin n,
      (((normalFormExtend ht M) i j) *ᵥ fun d ↦ x (j, d)) (Fin.castLE ht c) =
        if i = j then x (i, c) else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.mulVec, dotProduct, normalFormExtend_apply, Fin.val_castLE, c.isLt,
        ↓reduceDIte, ↓reduceIte, Fin.eta, Matrix.one_apply]
      simp
    · simp [Matrix.mulVec, dotProduct, normalFormExtend_apply, Fin.val_castLE, c.isLt, hij]
  simp [hTerm]

private lemma normalFormExtend_mulVec_bottom {n s t : ℕ} (ht : t ≤ s) {F : Type*} [Semiring F]
    (M : BlockMatrix n n (s - t) t F) (x : Fin n × Fin t → F) (i : Fin n) (r : Fin (s - t)) :
    ((flattenBlockMatrix (normalFormExtend ht M)) *ᵥ x) (i, ⟨t + r.1, by omega⟩) =
      ((flattenBlockMatrix M) *ᵥ x) (i, r) := by
  rw [flattenBlockMatrix_mulVec_apply, flattenBlockMatrix_mulVec_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.mulVec, dotProduct]

private lemma blockFirstNonzero_normalFormExtend_mulVec {n s t : ℕ} (ht : t ≤ s)
    {F : Type*} [Field F] {M : BlockMatrix n n (s - t) t F}
    (hM : IsBlockConsistentWith M (triangularPattern n))
    {x : Fin n × Fin t → F} (hx : x ≠ 0)
    (hy : (flattenBlockMatrix (normalFormExtend ht M)) *ᵥ x ≠ 0) :
    blockFirstNonzero ((flattenBlockMatrix (normalFormExtend ht M)) *ᵥ x) hy =
      blockFirstNonzero x hx := by
  let N := normalFormExtend ht M
  have hNCons : IsBlockConsistentWith N (triangularPattern n) :=
    isBlockConsistentWith_normalFormExtend ht hM
  refine le_antisymm ?_ ?_
  · obtain ⟨c, hc⟩ := blockFirstNonzero_exists_apply_ne_zero x hx
    refine blockFirstNonzero_le_of_ne_zero hy (i := blockFirstNonzero x hx)
      (r := Fin.castLE ht c) ?_
    rwa [normalFormExtend_mulVec_top]
  · refine le_of_not_gt fun hlt ↦ ?_
    obtain ⟨r, hr⟩ := blockFirstNonzero_exists_apply_ne_zero ((flattenBlockMatrix N) *ᵥ x) hy
    apply hr
    rw [flattenBlockMatrix_mulVec_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j < blockFirstNonzero x hx
    · have hxj : (fun c ↦ x (j, c)) = 0 := by
        ext c
        exact blockFirstNonzero_apply_lt_eq_zero x hx hj c
      rw [hxj, Matrix.mulVec_zero, Pi.zero_apply]
    · have hij : blockFirstNonzero ((flattenBlockMatrix N) *ᵥ x) hy < j :=
        lt_of_lt_of_le hlt (not_lt.mp hj)
      have hPat : triangularPattern n
          (blockFirstNonzero ((flattenBlockMatrix N) *ᵥ x) hy) j = false := by
        simpa using hij
      rw [(isBlockConsistentWith_def _ _).mp hNCons _ _ hPat, Matrix.zero_mulVec, Pi.zero_apply]

private lemma blockColCode_ne_bot_of_isPrefixInjective {n s t : ℕ} (hn : 1 ≤ n) (ht1 : 1 ≤ t)
    {F : Type*} [Field F] {N : BlockMatrix n n s t F}
    (hPref : IsPrefixInjectiveBlockMatrix N) :
    blockColCode N ≠ ⊥ := by
  intro hBot
  let p₀ : Fin n × Fin t := (⟨0, hn⟩, ⟨0, ht1⟩)
  let x : Fin n × Fin t → F := fun p ↦ if p = p₀ then (1 : F) else 0
  have hx : x ≠ 0 := fun h0 ↦ one_ne_zero (α := F) (by simpa [x] using congrFun h0 p₀)
  have hyMem : (flattenBlockMatrix N) *ᵥ x ∈ blockColCode N := mem_blockColCode_iff.mpr ⟨x, rfl⟩
  rw [hBot, Submodule.mem_bot] at hyMem
  exact hx (hPref.injective_mulVec (hyMem.trans (Matrix.mulVec_zero _).symm))

private lemma exists_leading_admissible_and_right_zero {k : ℕ} (hk : 0 < k)
    {P : Pattern k k} (hLB : IsLBPattern P) (h00 : P ⟨0, hk⟩ ⟨0, hk⟩ = true) :
    ∃ m : ℕ, 0 < m ∧ ∃ hm : m ≤ k,
      IsAdmissible (principalBlock P 0 m 0 m (by omega) (by omega)) ∧
      ∀ (a : Fin m) (b : Fin (k - m)),
        P ⟨a.1, lt_of_lt_of_le a.2 hm⟩
          ⟨m + b.1, Nat.add_comm m b.1 ▸ Nat.add_lt_of_lt_sub b.2⟩ = false := by
  by_cases hAdm : IsAdmissible P
  · refine ⟨k, hk, le_rfl, ?_, fun _ b ↦ Fin.elim0 (finCongr (Nat.sub_self k) b)⟩
    have hEq : principalBlock P 0 k 0 k (by omega) (by omega) = P := by
      ext i j
      simp [principalBlock]
    rwa [hEq]
  · obtain ⟨m, hm0, hmk, hAdmSub, _, hZero⟩ :=
      exists_leading_admissible_and_zero_block_of_not_isAdmissible hk hLB h00 hAdm
    exact ⟨m, hm0, hmk.le, hAdmSub, hZero⟩

/-- For any `1 ≤ n`, `1 ≤ t ≤ s`, and any `(s - t, t)`-block triangular totally full rank matrix
`M` over a field `F`, the linear `(s, t)`-tree code generated by `normalFormExtend ht M` has
minimum block relative distance strictly greater than `1 / 2`. -/
theorem lt_half_treeCodeMinRelDist_blockColCode_normalFormExtend {n s t : ℕ}
    (hn : 1 ≤ n) (ht1 : 1 ≤ t) (ht : t ≤ s) {F : Type*} [Field F]
    {M : BlockMatrix n n (s - t) t F} (hM : IsBlockTriangularTotallyFullRank M) :
    1 / 2 < treeCodeMinRelDist (blockColCode (normalFormExtend ht M)) := by
  classical
  let N := normalFormExtend ht M
  have hPref : IsPrefixInjectiveBlockMatrix N :=
    isPrefixInjectiveBlockMatrix_normalFormExtend ht hM.isBlockConsistentWith
  have hNeBot : blockColCode N ≠ ⊥ := blockColCode_ne_bot_of_isPrefixInjective hn ht1 hPref
  rw [lt_treeCodeMinRelDist_iff hNeBot]
  intro y hyMem hy
  obtain ⟨x, rfl⟩ := mem_blockColCode_iff.mp hyMem
  have hx : x ≠ 0 := fun hx0 ↦ hy (by simp [hx0])
  rw [lt_blockRelWeight_iff hy]
  have hjEq : blockFirstNonzero ((flattenBlockMatrix N) *ᵥ x) hy = blockFirstNonzero x hx :=
    blockFirstNonzero_normalFormExtend_mulVec ht hM.isBlockConsistentWith hx hy
  rw [hjEq]
  let j₀ : Fin n := blockFirstNonzero x hx
  intro l hl
  have hjlLt : j₀.1 + l < n := by omega
  let W : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ j₀.1 ≤ i.1 ∧ i.1 ≤ j₀.1 + l
  let Ynz : Finset (Fin n) :=
    W.filter fun i ↦ ∃ r : Fin s, ((flattenBlockMatrix N) *ᵥ x) (i, r) ≠ 0
  let S : Finset (Fin n) :=
    W.filter fun i ↦ ¬ ∃ r : Fin s, ((flattenBlockMatrix N) *ᵥ x) (i, r) ≠ 0
  have hWCard : W.card = l + 1 := by
    have hBij : W.card = (Finset.Icc j₀.1 (j₀.1 + l)).card := by
      refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ hEq
        exact Fin.ext hEq
      · intro m hm
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1, hm2⟩, rfl⟩
    rw [hBij, Nat.card_Icc]
    omega
  have hPart : Ynz.card + S.card = l + 1 := by
    have hSumOne := Finset.sum_filter_add_sum_filter_not W
      (fun i ↦ ∃ r : Fin s, ((flattenBlockMatrix N) *ᵥ x) (i, r) ≠ 0) (fun _ ↦ 1)
    simpa [Ynz, S, hWCard] using hSumOne
  have hWinEq : windowNonzeroBlocks ((flattenBlockMatrix N) *ᵥ x) j₀.1 l = Ynz.card := by
    rw [windowNonzeroBlocks_eq_card_filter]
    congr 1
    ext i
    simp [Ynz, W, and_assoc]
  suffices hNat : l + 1 < 2 * Ynz.card by
    rw [hWinEq]
    have hReal : ((l + 1 : ℕ) : ℝ) < 2 * (Ynz.card : ℝ) := by exact_mod_cast hNat
    have hDenPos : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_div_iff₀ (by norm_num) hDenPos]
    linarith
  let J : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n ↦ j.1 ≤ j₀.1 + l ∧ ∃ c : Fin t, x (j, c) ≠ 0
  have hj₀MemJ : j₀ ∈ J :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _,
      blockFirstNonzero_exists_apply_ne_zero x hx⟩
  have hJSubYnz : J ⊆ Ynz := by
    intro j hj
    rcases (Finset.mem_filter.mp hj).2 with ⟨hjLe, c, hc⟩
    have hjGe : j₀ ≤ j := blockFirstNonzero_le_of_ne_zero hx hc
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjGe, hjLe⟩,
      Fin.castLE ht c, ?_⟩
    rwa [normalFormExtend_mulVec_top]
  let k : ℕ := J.card
  have hkPos : 0 < k := Finset.card_pos.mpr ⟨j₀, hj₀MemJ⟩
  have hkLeYnz : k ≤ Ynz.card := Finset.card_le_card hJSubYnz
  by_cases hkHalf : l + 1 < 2 * k
  · omega
  · by_contra hNotGt
    have hkLeS : k ≤ S.card := by omega
    let jEmb : Fin k ↪o Fin n := J.orderEmbOfFin rfl
    let sFull : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
    let sEmb : Fin k → Fin n := fun a ↦ sFull (Fin.castLE hkLeS a)
    have hjMono : StrictMono jEmb := jEmb.strictMono
    have hsMono : StrictMono sEmb := fun _ _ hab ↦ sFull.strictMono hab
    have hjEmbZero : jEmb ⟨0, hkPos⟩ = j₀ := by
      rw [Finset.orderEmbOfFin_zero rfl hkPos]
      refine le_antisymm (Finset.min'_le J j₀ hj₀MemJ) ?_
      refine Finset.le_min' J _ _ fun j hj ↦ ?_
      rcases (Finset.mem_filter.mp hj).2 with ⟨_, c, hc⟩
      exact blockFirstNonzero_le_of_ne_zero hx hc
    have hsEmbMem : ∀ a : Fin k, sEmb a ∈ S := fun a ↦
      Finset.orderEmbOfFin_mem S rfl (Fin.castLE hkLeS a)
    let P' : Pattern k k := (triangularPattern n).submatrix sEmb jEmb
    have hP'LB : IsLBPattern P' :=
      (isLBPattern_triangularPattern n).submatrix hsMono.monotone hjMono.monotone
    have hP'00 : P' ⟨0, hkPos⟩ ⟨0, hkPos⟩ = true := by
      have hs0W : sEmb ⟨0, hkPos⟩ ∈ W := (Finset.mem_filter.mp (hsEmbMem ⟨0, hkPos⟩)).1
      have hj0Le : j₀.1 ≤ (sEmb ⟨0, hkPos⟩).1 := (Finset.mem_filter.mp hs0W).2.1
      simpa [P', hjEmbZero] using hj0Le
    obtain ⟨m, hmPos, hmk, hAdmSub, hZeroRight⟩ :=
      exists_leading_admissible_and_right_zero hkPos hP'LB hP'00
    let r' : Fin m → Fin n := fun a ↦ sEmb ⟨a.1, lt_of_lt_of_le a.2 hmk⟩
    let c' : Fin m → Fin n := fun a ↦ jEmb ⟨a.1, lt_of_lt_of_le a.2 hmk⟩
    have hr'Mono : StrictMono r' := fun _ _ hab ↦ hsMono hab
    have hc'Mono : StrictMono c' := fun _ _ hab ↦ hjMono hab
    have hAdm' : IsAdmissible ((triangularPattern n).submatrix r' c') := by
      have hEq : (triangularPattern n).submatrix r' c' =
          principalBlock P' 0 m 0 m (by omega) (by omega) := by
        ext a b
        simp [P', principalBlock, r', c']
      rwa [hEq]
    have hInj := hM.injective_mulVec_of_isAdmissible hr'Mono hc'Mono hAdm'
    let xSub : Fin m × Fin t → F := fun p ↦ x (c' p.1, p.2)
    have hxSubNe : xSub ≠ 0 := by
      have hc0Eq : c' ⟨0, hmPos⟩ = j₀ := hjEmbZero
      obtain ⟨d, hd⟩ := blockFirstNonzero_exists_apply_ne_zero x hx
      intro h0
      have hd0 : x (c' ⟨0, hmPos⟩, d) = 0 := congrFun h0 (⟨0, hmPos⟩, d)
      rw [hc0Eq] at hd0
      exact hd hd0
    have hMulZero : (flattenBlockMatrix (M.submatrix r' c')) *ᵥ xSub = 0 := by
      ext ⟨a, row⟩
      rw [Pi.zero_apply, flattenBlockMatrix_mulVec_apply]
      let aK : Fin k := ⟨a.1, lt_of_lt_of_le a.2 hmk⟩
      have hiMemS : r' a ∈ S := hsEmbMem aK
      have hiLe : (r' a).1 ≤ j₀.1 + l :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hiMemS).1).2.2
      have hiZero : ∀ rFull : Fin s, ((flattenBlockMatrix N) *ᵥ x) (r' a, rFull) = 0 := by
        have hNotEx := (Finset.mem_filter.mp hiMemS).2
        push Not at hNotEx
        exact hNotEx
      have hBotZero : ((flattenBlockMatrix M) *ᵥ x) (r' a, row) = 0 := by
        rw [← normalFormExtend_mulVec_bottom ht M x (r' a) row]
        exact hiZero ⟨t + row.1, by omega⟩
      rw [flattenBlockMatrix_mulVec_apply] at hBotZero
      have hSumJ : (∑ j : Fin n, ((M (r' a) j) *ᵥ fun d ↦ x (j, d)) row) =
          ∑ j ∈ J, ((M (r' a) j) *ᵥ fun d ↦ x (j, d)) row := by
        rw [← Finset.sum_subset (Finset.subset_univ J)]
        intro j _ hjNotMem
        by_cases hjWin : j.1 ≤ j₀.1 + l
        · have hxj0 : (fun d ↦ x (j, d)) = 0 := by
            ext d
            by_contra hxd
            exact hjNotMem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjWin, d, hxd⟩)
          rw [hxj0, Matrix.mulVec_zero, Pi.zero_apply]
        · have hij : r' a < j := Fin.mk_lt_mk.mpr (lt_of_le_of_lt hiLe (Nat.lt_of_not_le hjWin))
          have hPat : triangularPattern n (r' a) j = false := by simpa using hij
          rw [(isBlockConsistentWith_def _ _).mp hM.isBlockConsistentWith _ _ hPat,
            Matrix.zero_mulVec, Pi.zero_apply]
      rw [hSumJ] at hBotZero
      have hMapJ : Finset.univ.map jEmb.toEmbedding = J := by
        ext j
        simp only [Finset.mem_map, Finset.mem_univ, true_and, jEmb]
        exact ⟨fun ⟨b, hb⟩ ↦ hb ▸ Finset.orderEmbOfFin_mem J rfl b, fun hj ↦ by
          have hSub : Finset.univ.image jEmb ⊆ J := by
            intro z hz
            obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hz
            exact Finset.orderEmbOfFin_mem J rfl b
          have hCardEq : (Finset.univ.image jEmb).card = J.card := by
            rw [Finset.card_image_of_injective _ jEmb.injective, Finset.card_fin]
          have hImgEq := Finset.eq_of_subset_of_card_le hSub hCardEq.ge
          rw [← hImgEq] at hj
          obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
          exact ⟨b, rfl⟩⟩
      rw [← hMapJ, Finset.sum_map] at hBotZero
      have hBotZero' : (∑ b : Fin k, ((M (r' a) (jEmb b)) *ᵥ fun d ↦ x (jEmb b, d)) row) = 0 :=
        hBotZero
      have hSplitK : (∑ b : Fin k, ((M (r' a) (jEmb b)) *ᵥ fun d ↦ x (jEmb b, d)) row) =
          ∑ q : Fin m, ((M (r' a) (c' q)) *ᵥ fun d ↦ x (c' q, d)) row := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin k ↦ b.1 < m)]
        have hTailZero : ∑ b ∈ Finset.univ.filter (fun b : Fin k ↦ ¬ b.1 < m),
            ((M (r' a) (jEmb b)) *ᵥ fun d ↦ x (jEmb b, d)) row = 0 := by
          refine Finset.sum_eq_zero fun b hb ↦ ?_
          have hmb : m ≤ b.1 := not_lt.mp (Finset.mem_filter.mp hb).2
          let bRem : Fin (k - m) := ⟨b.1 - m, by omega⟩
          have hPFalse := hZeroRight a bRem
          have hbEq : (⟨m + bRem.1,
              Nat.add_comm m bRem.1 ▸ Nat.add_lt_of_lt_sub bRem.2⟩ : Fin k) = b := by
            ext
            simp [bRem]
            omega
          rw [hbEq] at hPFalse
          have hPatFalse : triangularPattern n (r' a) (jEmb b) = false := hPFalse
          rw [(isBlockConsistentWith_def _ _).mp hM.isBlockConsistentWith _ _ hPatFalse,
            Matrix.zero_mulVec, Pi.zero_apply]
        rw [hTailZero, add_zero]
        refine Finset.sum_bij
          (fun b hb ↦ (⟨b.1, (Finset.mem_filter.mp hb).2⟩ : Fin m)) ?_ ?_ ?_ ?_
        · intro _ _
          exact Finset.mem_univ _
        · intro b₁ _ b₂ _ hEq
          exact Fin.ext (Fin.mk.inj hEq)
        · intro q _
          exact ⟨⟨q.1, lt_of_lt_of_le q.2 hmk⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩
        · intro b hb
          rfl
      have hRes : (∑ q : Fin m, ((M (r' a) (c' q)) *ᵥ fun d ↦ x (c' q, d)) row) = 0 :=
        hSplitK.symm.trans hBotZero'
      exact hRes
    exact hxSubNe (hInj (hMulZero.trans (Matrix.mulVec_zero _).symm))

private lemma isBlockTriangularTotallyFullRank_reindex_rows {n a a' b : ℕ} (ha : a' = a)
    {F : Type*} [Field F] {M : BlockMatrix n n a b F}
    (hM : IsBlockTriangularTotallyFullRank M) :
    IsBlockTriangularTotallyFullRank
      (Matrix.of fun i j ↦ (M i j).submatrix (finCongr ha) id) := by
  rw [isBlockTriangularTotallyFullRank_def]
  refine ⟨?_, fun {k} {r c} hr hc hAdm ↦ ?_⟩
  · rw [isBlockConsistentWith_def]
    intro i j hij
    simp only [Matrix.of_apply,
      (isBlockConsistentWith_def _ _).mp hM.isBlockConsistentWith i j hij]
    ext row col
    simp
  · have hInj := hM.injective_mulVec_of_isAdmissible hr hc hAdm
    intro x y hxy
    apply hInj
    ext ⟨i, row⟩
    have hEq := congrFun hxy (i, (finCongr ha).symm row)
    simpa [Matrix.mulVec, dotProduct] using hEq

/-- For any `(t + 1, t)`-block triangular totally full rank matrix `M` (`1 ≤ t`, `1 ≤ n`), its
`(2t + 1, t)` normal-form extension generates a linear tree code of rate `t / (2t + 1)` and
minimum relative distance strictly greater than `1 / 2` (hence `≥ 1 / 2`, with rate plus distance
at least `1 - 1 / (4t + 2)`). -/
theorem lt_half_treeCodeMinRelDist_of_normalFormExtend {n t : ℕ}
    (ht : 1 ≤ t) (hn : 1 ≤ n) {F : Type*} [Field F]
    {M : BlockMatrix n n (t + 1) t F} (hM : IsBlockTriangularTotallyFullRank M) :
    let C := blockColCode (normalFormExtendSucc M)
    IsLinearTreeCode n (2 * t + 1) t C ∧
      treeCodeRate C = (t : ℝ) / ((2 * t + 1 : ℕ) : ℝ) ∧
      1 / 2 < treeCodeMinRelDist C ∧
      1 / 2 ≤ treeCodeMinRelDist C ∧
      1 - 1 / ((4 * t + 2 : ℕ) : ℝ) ≤ treeCodeRate C + treeCodeMinRelDist C := by
  dsimp only
  rw [normalFormExtendSucc_def]
  have ha : 2 * t + 1 - t = t + 1 := by omega
  have hts : t ≤ 2 * t + 1 := by omega
  have hM' : IsBlockTriangularTotallyFullRank
      (Matrix.of fun i j ↦ (M i j).submatrix (finCongr ha) id) :=
    isBlockTriangularTotallyFullRank_reindex_rows ha hM
  have hCode : IsLinearTreeCode n (2 * t + 1) t
      (blockColCode (normalFormExtend hts _)) :=
    isLinearTreeCode_blockColCode_normalFormExtend hts hM'.isBlockConsistentWith
  have hRate : treeCodeRate (blockColCode (normalFormExtend hts _)) =
      (t : ℝ) / ((2 * t + 1 : ℕ) : ℝ) :=
    treeCodeRate_blockColCode_normalFormExtend hn hts hM'.isBlockConsistentWith
  have hDistLt : 1 / 2 < treeCodeMinRelDist (blockColCode (normalFormExtend hts _)) :=
    lt_half_treeCodeMinRelDist_blockColCode_normalFormExtend hn ht hts hM'
  have hDistLe : 1 / 2 ≤ treeCodeMinRelDist (blockColCode (normalFormExtend hts _)) :=
    hDistLt.le
  refine ⟨hCode, hRate, hDistLt, hDistLe, ?_⟩
  rw [hRate]
  have hEq : (1 : ℝ) - 1 / ((4 * t + 2 : ℕ) : ℝ) =
      (t : ℝ) / ((2 * t + 1 : ℕ) : ℝ) + 1 / 2 := by
    have hDen1 : 2 * (t : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hDen1]
    ring
  linarith

/-- Existential packaging of the `(2t + 1, t)` linear tree code constructed from a `(t + 1, t)`
lower-triangular totally full rank block matrix. -/
theorem exists_linearTreeCode_two_mul_add_one {n t : ℕ}
    (ht : 1 ≤ t) (hn : 1 ≤ n) {F : Type*} [Field F]
    {M : BlockMatrix n n (t + 1) t F} (hM : IsBlockTriangularTotallyFullRank M) :
    ∃ C : TauCeti.LinearCode F (Fin n × Fin (2 * t + 1)),
      IsLinearTreeCode n (2 * t + 1) t C ∧
        treeCodeRate C = (t : ℝ) / ((2 * t + 1 : ℕ) : ℝ) ∧
        1 / 2 < treeCodeMinRelDist C ∧
        1 / 2 ≤ treeCodeMinRelDist C ∧
        1 - 1 / ((4 * t + 2 : ℕ) : ℝ) ≤ treeCodeRate C + treeCodeMinRelDist C :=
  ⟨blockColCode (normalFormExtendSucc M), lt_half_treeCodeMinRelDist_of_normalFormExtend ht hn hM⟩

/-- From any `(2, 1)`-block triangular totally full rank matrix `M` of block dimension `n ≥ 1`
over a field `F`, interleaving with the identity matrix constructs a linear `(3, 1)`-tree code of
block length `n`, rate `1 / 3`, and minimum block relative distance strictly greater than
`1 / 2`. -/
theorem proposition_one_treeCode {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F]
    {M : BlockMatrix n n 2 1 F} (hM : IsBlockTriangularTotallyFullRank M) :
    ∃ C : TauCeti.LinearCode F (Fin n × Fin 3),
      IsLinearTreeCode n 3 1 C ∧
        treeCodeRate C = 1 / 3 ∧
        1 / 2 < treeCodeMinRelDist C := by
  refine ⟨blockColCode (interleaveIdentity M),
    isLinearTreeCode_blockColCode_normalFormExtend (by decide : 1 ≤ 3) hM.isBlockConsistentWith,
    ?_,
    lt_half_treeCodeMinRelDist_blockColCode_normalFormExtend hn (by decide) (by decide) hM⟩
  have hRate := treeCodeRate_blockColCode_normalFormExtend hn (by decide : 1 ≤ 3)
    hM.isBlockConsistentWith
  simpa using hRate

/-! ### Asymptotic Singleton bound for linear tree codes -/

private lemma treeCodeMinRelDist_le_of_normalForm {n s t k l : ℕ}
    (hts : t < s) (hk : 1 ≤ k) (hkl : k + l ≤ n) (hlt : (s - t) * l < k * t)
    {F : Type*} [Field F] {N : BlockMatrix n n s t F}
    (hN : IsNormalFormBlockMatrix hts.le N) :
    treeCodeMinRelDist (blockColCode N) ≤ (k : ℝ) / ((k + l : ℕ) : ℝ) := by
  classical
  let B : BlockMatrix l k (s - t) t F :=
    Matrix.of fun a b ↦ Matrix.of fun r c ↦
      N ⟨k + a.1, by omega⟩ ⟨b.1, by omega⟩ ⟨t + r.1, by omega⟩ c
  have hDimLt :
      Module.finrank F (Fin l × Fin (s - t) → F) <
        Module.finrank F (Fin k × Fin t → F) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin]
    rw [Nat.mul_comm l (s - t)]
    exact hlt
  have hKerNeBot : LinearMap.ker (flattenBlockMatrix B).mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt hDimLt
  have ⟨x₀, hx₀Ker, hx₀Ne⟩ :
      ∃ x₀ ∈ LinearMap.ker (flattenBlockMatrix B).mulVecLin, x₀ ≠ 0 := by
    by_contra! hAll
    exact hKerNeBot (eq_bot_iff.mpr fun z hz ↦ by simpa using hAll z hz)
  have hx₀Zero : (flattenBlockMatrix B) *ᵥ x₀ = 0 := LinearMap.mem_ker.mp hx₀Ker
  let x : Fin n × Fin t → F := fun p ↦
    if h : p.1.1 < k then x₀ (⟨p.1.1, h⟩, p.2) else 0
  have hxNe : x ≠ 0 := by
    intro hx0
    apply hx₀Ne
    ext ⟨b, c⟩
    have hb : (⟨b.1, by omega⟩ : Fin n).1 < k := b.2
    have hVal := congrFun hx0 (⟨b.1, by omega⟩, c)
    simpa [x, hb] using hVal
  let y : Fin n × Fin s → F := (flattenBlockMatrix N) *ᵥ x
  have hyMem : y ∈ blockColCode N := mem_blockColCode_iff.mpr ⟨x, rfl⟩
  have hyNe : y ≠ 0 := fun hy0 ↦
    hxNe (hN.isPrefixInjective.injective_mulVec (hy0.trans (Matrix.mulVec_zero _).symm))
  have hj₀Lt : (blockFirstNonzero y hyNe).1 < k := by
    by_contra hNotLt
    have hkGe : k ≤ (blockFirstNonzero y hyNe).1 := not_lt.mp hNotLt
    let m : Fin n := ⟨k - 1, by omega⟩
    have hyPrefZero : ∀ i : Fin n, i ≤ m → ∀ r : Fin s, y (i, r) = 0 := by
      intro i hi r
      have hiLe : i.1 ≤ k - 1 := Fin.le_iff_val_le_val.mp hi
      have hiLt : i < blockFirstNonzero y hyNe := Fin.mk_lt_mk.mpr (by omega)
      exact blockFirstNonzero_apply_lt_eq_zero y hyNe hiLt r
    have hxPrefZero :=
      ((isPrefixInjectiveBlockMatrix_def N).mp hN.isPrefixInjective) m x hyPrefZero
    apply hxNe
    ext ⟨j, c⟩
    by_cases hjk : j.1 < k
    · exact hxPrefZero j (Fin.mk_le_mk.mpr (by omega)) c
    · simp [x, hjk]
  have hyMidZero : ∀ (i : Fin n), k ≤ i.1 → i.1 < k + l → ∀ r : Fin s, y (i, r) = 0 := by
    have hkn : k ≤ n := le_trans (Nat.le_add_right k l) hkl
    intro i hik hikl r
    change ((flattenBlockMatrix N) *ᵥ x) (i, r) = 0
    rw [flattenBlockMatrix_mulVec_apply]
    have hSumK : (∑ j : Fin n, ((N i j) *ᵥ fun c ↦ x (j, c)) r) =
        ∑ b : Fin k, ((N i ⟨b.1, lt_of_lt_of_le b.2 hkn⟩) *ᵥ fun c ↦ x₀ (b, c)) r := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.1 < k)]
      have hTail : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < k),
          ((N i j) *ᵥ fun c ↦ x (j, c)) r = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjk : ¬ j.1 < k := (Finset.mem_filter.mp hj).2
        have hxj : (fun c ↦ x (j, c)) = 0 := by ext c; simp [x, hjk]
        rw [hxj, Matrix.mulVec_zero, Pi.zero_apply]
      rw [hTail, add_zero]
      refine Finset.sum_bij (fun j hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin k)) ?_ ?_ ?_ ?_
      · intro _ _
        exact Finset.mem_univ _
      · intro j₁ _ j₂ _ hEq
        exact Fin.ext (Fin.mk.inj hEq)
      · intro b _
        exact ⟨⟨b.1, lt_of_lt_of_le b.2 hkn⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩
      · intro j hj
        have hjk : j.1 < k := (Finset.mem_filter.mp hj).2
        have hxj : (fun c ↦ x (j, c)) = fun c ↦ x₀ (⟨j.1, hjk⟩, c) := by
          ext c
          simp [x, hjk]
        rw [hxj]
    rw [hSumK]
    by_cases hrt : r.1 < t
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hijNe : i ≠ ⟨b.1, lt_of_lt_of_le b.2 hkn⟩ := fun hEq ↦ by
        have hVal := congrArg Fin.val hEq
        dsimp only at hVal
        omega
      have hTopZero := hN.topSubmatrix_offDiag hijNe
      have hrEq : r = Fin.castLE hts.le ⟨r.1, hrt⟩ := rfl
      rw [hrEq]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hEntry : N i ⟨b.1, lt_of_lt_of_le b.2 hkn⟩ (Fin.castLE hts.le ⟨r.1, hrt⟩) c = 0 :=
        congrFun (congrFun hTopZero ⟨r.1, hrt⟩) c
      rw [hEntry, zero_mul]
    · let a : Fin l := ⟨i.1 - k, by omega⟩
      let r' : Fin (s - t) := ⟨r.1 - t, by omega⟩
      have hiEq : i = ⟨k + a.1, by omega⟩ := by ext; simp [a]; omega
      have hrEq : r = ⟨t + r'.1, by omega⟩ := by ext; simp [r']; omega
      have hBEq : (∑ b : Fin k,
          ((N i ⟨b.1, lt_of_lt_of_le b.2 hkn⟩) *ᵥ fun c ↦ x₀ (b, c)) r) =
          ((flattenBlockMatrix B) *ᵥ x₀) (a, r') := by
        rw [flattenBlockMatrix_mulVec_apply]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hiEq, hrEq]
        rfl
      rw [hBEq, hx₀Zero, Pi.zero_apply]
  let j₀ : Fin n := blockFirstNonzero y hyNe
  let w : ℕ := k + l - 1 - j₀.1
  have hwLt : w < n - j₀.1 := by omega
  have hMinLe : treeCodeMinRelDist (blockColCode N) ≤
      (windowNonzeroBlocks y j₀.1 w : ℝ) / ((w + 1 : ℕ) : ℝ) :=
    (treeCodeMinRelDist_le hyMem hyNe).trans (blockRelWeight_le hyNe hwLt)
  have hWinLe : windowNonzeroBlocks y j₀.1 w ≤ k - j₀.1 := by
    let winSet : Finset (Fin n) := Finset.univ.filter
      fun i : Fin n ↦ j₀.1 ≤ i.1 ∧ i.1 ≤ j₀.1 + w ∧ ∃ r : Fin s, y (i, r) ≠ 0
    have hWinCard : windowNonzeroBlocks y j₀.1 w = winSet.card := by
      rw [windowNonzeroBlocks_eq_card_filter]
      congr 1
      ext i
      simp [winSet]
    rw [hWinCard]
    have hBound : winSet.card ≤ (Finset.Icc j₀.1 (k - 1)).card := by
      refine Finset.card_le_card_of_injOn Fin.val ?_ (fun _ _ _ _ hEq ↦ Fin.ext hEq)
      intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hiGe, hiLe, r, hir⟩
      refine Finset.mem_Icc.mpr ⟨hiGe, ?_⟩
      by_contra hNotLe
      have hik : k ≤ i.1 := by omega
      have hikl : i.1 < k + l := by omega
      exact hir (hyMidZero i hik hikl r)
    rw [Nat.card_Icc] at hBound
    omega
  have hw1Eq : w + 1 = k + l - j₀.1 := by omega
  have hFracLe : (windowNonzeroBlocks y j₀.1 w : ℝ) / ((w + 1 : ℕ) : ℝ) ≤
      (k : ℝ) / ((k + l : ℕ) : ℝ) := by
    have hStep1 : (windowNonzeroBlocks y j₀.1 w : ℝ) / ((w + 1 : ℕ) : ℝ) ≤
        ((k - j₀.1 : ℕ) : ℝ) / ((k + l - j₀.1 : ℕ) : ℝ) := by
      rw [hw1Eq]
      gcongr
    refine hStep1.trans ?_
    have hDen1 : (0 : ℝ) < ((k + l - j₀.1 : ℕ) : ℝ) := by
      have : 0 < k + l - j₀.1 := by omega
      positivity
    have hDen2 : (0 : ℝ) < ((k + l : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hDen1 hDen2]
    have hMulNat : (k - j₀.1) * (k + l) ≤ k * (k + l - j₀.1) := by
      have hkSub : (k - j₀.1) * (k + l) = k * (k + l) - j₀.1 * (k + l) := Nat.sub_mul _ _ _
      have hklSub : k * (k + l - j₀.1) = k * (k + l) - k * j₀.1 := Nat.mul_sub _ _ _
      have hkjLe : k * j₀.1 ≤ j₀.1 * (k + l) := by
        rw [Nat.mul_comm k j₀.1]
        exact Nat.mul_le_mul_left j₀.1 (Nat.le_add_right k l)
      omega
    exact_mod_cast hMulNat
  exact hMinLe.trans hFracLe

/-- Asymptotic Singleton bound for linear `(s, t)`-tree codes (`0 < t < s`): there exists a
positive constant `c > 0` depending only on `s` and `t` such that for every block length `n ≥ 1`,
every field `F`, and every linear `(s, t)`-tree code `C` of block length `n` over `F`,
`treeCodeRate C + treeCodeMinRelDist C ≤ 1 + 1 / (c * n)`. -/
theorem linearTreeCode_singleton_bound {s t : ℕ} (ht : 0 < t) (hts : t < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (F : Type*) [Field F]
      (C : TauCeti.LinearCode F (Fin n × Fin s)),
      IsLinearTreeCode n s t C →
        treeCodeRate C + treeCodeMinRelDist C ≤ 1 + 1 / (c * (n : ℝ)) := by
  have hsPos : 0 < s := lt_trans ht hts
  have hs2 : 2 ≤ s := by omega
  refine ⟨1 / (s : ℝ), by positivity, ?_⟩
  intro n hn F _ C hC
  have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsPosR : (0 : ℝ) < (s : ℝ) := by positivity
  have hRhsEq : 1 / ((1 / (s : ℝ)) * (n : ℝ)) = (s : ℝ) / (n : ℝ) := by
    field_simp
  rw [hRhsEq]
  have hRate : treeCodeRate C = (t : ℝ) / (s : ℝ) :=
    treeCodeRate_eq_of_isLinearTreeCode hn hC
  by_cases hns : n < s
  · have hRateLe : treeCodeRate C ≤ 1 := by
      rw [hRate]
      exact div_le_one_of_le₀ (by exact_mod_cast hts.le) hsPosR.le
    have hDistLe : treeCodeMinRelDist C ≤ 1 := treeCodeMinRelDist_le_one C
    have hOneLe : (1 : ℝ) ≤ (s : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hnPos, one_mul]
      exact_mod_cast hns.le
    linarith
  · have hsn : s ≤ n := not_lt.mp hns
    let d : ℕ := s - t
    have hdPos : 0 < d := by omega
    let k : ℕ := (d * n) / s
    have hdnGeS : s ≤ d * n := by
      calc s = 1 * s := (one_mul s).symm
        _ ≤ d * n := Nat.mul_le_mul hdPos hsn
    have hk1 : 1 ≤ k := Nat.div_pos hdnGeS hsPos
    let l : ℕ := (k * t - 1) / d
    have hktPos : 1 ≤ k * t := Nat.mul_pos hk1 ht
    have hdlLt : d * l < k * t := by
      have hLe : d * l ≤ k * t - 1 := Nat.mul_div_le (k * t - 1) d
      omega
    have hktLe : k * t ≤ d * (l + 1) := by
      have hLt : k * t - 1 < d * (l + 1) := Nat.lt_mul_div_succ (k * t - 1) hdPos
      omega
    have hklLeN : k + l ≤ n := by
      have hskLe : s * k ≤ d * n := Nat.mul_div_le (d * n) s
      have hdklLt : d * (k + l) < d * n := by
        calc d * (k + l) = d * k + d * l := Nat.mul_add d k l
          _ < d * k + k * t := Nat.add_lt_add_left hdlLt (d * k)
          _ = s * k := by
            have hds : d + t = s := by omega
            calc d * k + k * t = (d + t) * k := by ring
              _ = s * k := by rw [hds]
          _ ≤ d * n := hskLe
      exact (Nat.lt_of_mul_lt_mul_left hdklLt).le
    have hdnLe2 : d * n ≤ 2 * s * (k + l) := by
      have hMod : d * n < s * k + s := by
        have hDivMod := Nat.div_add_mod (d * n) s
        have hModLt := Nat.mod_lt (d * n) hsPos
        change s * k + (d * n) % s = d * n at hDivMod
        omega
      have hsLeSk : s ≤ s * k := Nat.le_mul_of_pos_right s hk1
      have hkLeKl : k ≤ k + l := Nat.le_add_right k l
      calc d * n ≤ s * k + s := hMod.le
        _ ≤ s * k + s * k := Nat.add_le_add_left hsLeSk (s * k)
        _ = 2 * s * k := by ring
        _ ≤ 2 * s * (k + l) := Nat.mul_le_mul_left (2 * s) hkLeKl
    obtain ⟨N₀, hCons₀, hPref₀, rfl⟩ := (isLinearTreeCode_def n s t C).mp hC
    obtain ⟨π, N', hNorm', hCodeEq⟩ :=
      exists_normalForm_of_isPrefixInjective hts.le hCons₀ hPref₀
    have hDistEq :
        treeCodeMinRelDist (blockColCode N') = treeCodeMinRelDist (blockColCode N₀) := by
      rw [hCodeEq, treeCodeMinRelDist_map_prodCongrRight]
    have hDistBound : treeCodeMinRelDist (blockColCode N₀) ≤ (k : ℝ) / ((k + l : ℕ) : ℝ) := by
      rw [← hDistEq]
      exact treeCodeMinRelDist_le_of_normalForm hts hk1 hklLeN hdlLt hNorm'
    have hklPosR : (0 : ℝ) < ((k + l : ℕ) : ℝ) := by
      have : 0 < k + l := Nat.add_pos_left hk1 l
      positivity
    have hSumBound : (t : ℝ) / (s : ℝ) + (k : ℝ) / ((k + l : ℕ) : ℝ) ≤ 1 + 2 / (n : ℝ) := by
      have hIdent : (t : ℝ) / (s : ℝ) + (k : ℝ) / ((k + l : ℕ) : ℝ) - 1 =
          ((k : ℝ) * (t : ℝ) - (d : ℝ) * (l : ℝ)) / ((s : ℝ) * ((k + l : ℕ) : ℝ)) := by
        have hds : (s : ℝ) = (t : ℝ) + (d : ℝ) := by
          have : s = t + d := by omega
          exact_mod_cast this
        have hklCast : ((k + l : ℕ) : ℝ) = (k : ℝ) + (l : ℝ) := by push_cast; rfl
        field_simp [hsPosR.ne', hklPosR.ne']
        rw [hklCast, hds]
        ring
      have hNumLe : (k : ℝ) * (t : ℝ) - (d : ℝ) * (l : ℝ) ≤ (d : ℝ) := by
        have hReal : (k : ℝ) * (t : ℝ) ≤ (d : ℝ) * ((l : ℝ) + 1) := by exact_mod_cast hktLe
        linarith
      have hDenGe : (d : ℝ) * (n : ℝ) ≤ 2 * ((s : ℝ) * ((k + l : ℕ) : ℝ)) := by
        have hReal : ((d * n : ℕ) : ℝ) ≤ ((2 * s * (k + l) : ℕ) : ℝ) :=
          Nat.cast_le.mpr hdnLe2
        push_cast at hReal ⊢
        linarith
      have hDiffLe : ((k : ℝ) * (t : ℝ) - (d : ℝ) * (l : ℝ)) / ((s : ℝ) * ((k + l : ℕ) : ℝ)) ≤
          2 / (n : ℝ) := by
        have hDenPos : (0 : ℝ) < (s : ℝ) * ((k + l : ℕ) : ℝ) := mul_pos hsPosR hklPosR
        rw [div_le_div_iff₀ hDenPos hnPos]
        have hdPosR : (0 : ℝ) < (d : ℝ) := by positivity
        nlinarith
      linarith
    have hTwoLeS : 2 / (n : ℝ) ≤ (s : ℝ) / (n : ℝ) := by
      gcongr
      exact_mod_cast hs2
    linarith [hRate, hDistBound, hSumBound, hTwoLeS]

end Papers.arxiv_2012_03013
