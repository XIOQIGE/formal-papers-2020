module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paria Abbasi, Andreas Klingler, Tim Netzer,
   "Approximate completely positive semidefinite factorizations and their ranks",
   arXiv:2012.06471, https://arxiv.org/abs/2012.06471, DOI:
   https://doi.org/10.1016/j.laa.2023.08.005. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06471.MainResult

/-!
# Unit-Diagonal Completely Positive Matrices and the Shaked–Monderer Family

This module formalizes the completely positive matrix benchmark families at the end of Section 3 of
Paria Abbasi, Andreas Klingler, and Tim Netzer, *Approximate Completely Positive Semidefinite Rank*
(`arXiv:2012.06471`, `main.tex`, lines 422–442):

1. **Unit-diagonal completely positive matrices**: nonnegative unit-vector Gram representations and
   $O(n \max_i \|v_i\|_1^2 / \varepsilon^2)$ completely positive approximations.
2. **Shaked–Monderer Kronecker family**: $V = (b \otimes C \mid D \otimes a)$ generating
   $M = V^t V \in \mathcal{CP}^{2n}$ with $\mathrm{cp\text{-}rank}(M) = n^2$ for positive
   $a, b, c, d$, and its geometric specialization ($0 < q < 1$) admitting completely positive
   $\varepsilon$-approximations of `completelyPosRank` at most
   $2n \lceil 9 / (2 \varepsilon^2) \rceil$ (with strict compression below $n^2$ at $n = 4000$,
   $q = 1 / 2$, $\varepsilon = 1 / 20$).

## Main declarations

- `Papers.arxiv_2012_06471.exists_unit_vec_gram_of_isCompletelyPos_unit_diag`,
  `Papers.arxiv_2012_06471.exists_completelyPosRank_approx_of_unit_diag`,
  `Papers.arxiv_2012_06471.exists_completelyPosRank_approx_of_unit_diag_of_lt`.
- `Papers.arxiv_2012_06471.shakedMondererFactor`,
  `Papers.arxiv_2012_06471.shakedMondererMatrix`,
  `Papers.arxiv_2012_06471.isCompletelyPos_shakedMondererMatrix`,
  `Papers.arxiv_2012_06471.completelyPosRank_shakedMondererMatrix`,
  `Papers.arxiv_2012_06471.shakedMondererGeom`,
  `Papers.arxiv_2012_06471.isCompletelyPos_shakedMondererGeom`,
  `Papers.arxiv_2012_06471.completelyPosRank_shakedMondererGeom`,
  `Papers.arxiv_2012_06471.sum_shakedMondererFactor_geom`,
  `Papers.arxiv_2012_06471.sum_shakedMondererFactor_geom_le_one`,
  `Papers.arxiv_2012_06471.shakedMondererGeom_diag_le_one`,
  `Papers.arxiv_2012_06471.exists_completelyPosRank_approx_shakedMondererGeom`,
  `Papers.arxiv_2012_06471.exists_completelyPosRank_approx_shakedMondererGeom_reindex`,
  `Papers.arxiv_2012_06471.exists_completelyPosRank_lt_shakedMondererGeom_4000`.

## Source correspondence

`main.tex`, Section 3 (lines 422–442):
- Unit-diagonal CP example ($i$) (lines 422–426):
  `exists_unit_vec_gram_of_isCompletelyPos_unit_diag`,
  `exists_completelyPosRank_approx_of_unit_diag`,
  `exists_completelyPosRank_approx_of_unit_diag_of_lt`.
- Shaked–Monderer Kronecker example ($ii$) (lines 427–442): `shakedMondererFactor`,
  `shakedMondererMatrix`, `isCompletelyPos_shakedMondererMatrix`,
  `completelyPosRank_shakedMondererMatrix`, `shakedMondererGeom`,
  `completelyPosRank_shakedMondererGeom`, `sum_shakedMondererFactor_geom`,
  `exists_completelyPosRank_approx_shakedMondererGeom`,
  `exists_completelyPosRank_approx_shakedMondererGeom_reindex`,
  `exists_completelyPosRank_lt_shakedMondererGeom_4000`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_06471

open Matrix

/-! ### 1. Unit-diagonal completely positive matrices -/

section UnitDiagonalCp

/-- **Nonnegative unit-vector and diagonal PSD Gram representation of unit-diagonal CP matrices**:
every completely positive `M : Matrix (Fin n) (Fin n) ℝ` (`[NeZero n]`) with unit diagonal admits
entrywise nonnegative unit vectors `v : Fin n → Fin d → ℝ` (`1 ≤ d`, `∑ k, v i k ^ 2 = 1`) whose
diagonal matrices `Matrix.diagonal (v i)` form a cpsd representation of `M`. -/
theorem exists_unit_vec_gram_of_isCompletelyPos_unit_diag {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsCompletelyPos M) (hdiag : ∀ i, M i i = 1) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ v : Fin n → Fin d → ℝ,
      (∀ i k, 0 ≤ v i k) ∧ (∀ i, ∑ k, v i k ^ 2 = 1) ∧ (∀ i j, M i j = ∑ k, v i k * v j k) ∧
      (∀ i, (Matrix.diagonal (v i)).PosSemidef) ∧
      (∀ i j, M i j = (Matrix.diagonal (v i) * Matrix.diagonal (v j)).trace) ∧
      (∀ i, (Matrix.diagonal (v i)).trace = ∑ k, v i k) ∧
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ M i i) = 1 := by
  obtain ⟨d, hd, v, hv, hMv⟩ := isCompletelyPos_iff.mp hM
  refine ⟨d, hd, v, hv, fun i ↦ ?_, hMv, fun i ↦ PosSemidef.diagonal (hv i),
    fun i j ↦ by rw [hMv i j, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal],
    fun i ↦ Matrix.trace_diagonal (v i), ?_⟩
  · simp_rw [sq, ← hMv i i, hdiag i]
  · simp_rw [hdiag]; exact Finset.sup'_const Finset.univ_nonempty 1

/-- **Completely positive rank approximation for unit-diagonal CP matrices**: given a nonnegative
unit-vector Gram representation `v : Fin n → Fin d → ℝ` of `M : Matrix (Fin n) (Fin n) ℝ`
(`[NeZero n]`) and any `ε > 0`, there exists `N` with `IsCompletelyPos N`,
`cpsdRank N ≤ completelyPosRank N`,
`completelyPosRank N ≤ n * ⌈9 * (sup'_i ∑ k, v i k) ^ 2 / (2 * ε ^ 2)⌉₊`, and
`|M i j - N i j| < ε`. -/
theorem exists_completelyPosRank_approx_of_unit_diag {n d : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → Fin d → ℝ}
    (hv : ∀ i k, 0 ≤ v i k) (hunit : ∀ i, ∑ k, v i k ^ 2 = 1)
    (hM : ∀ i j, M i j = ∑ k, v i k * v j k) {ε : ℝ} (hε₀ : 0 < ε) :
    ∃ N : Matrix (Fin n) (Fin n) ℝ, IsCompletelyPos N ∧ cpsdRank N ≤ completelyPosRank N ∧
      completelyPosRank N ≤
        n * ⌈9 * (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ k, v i k) ^ 2 / (2 * ε ^ 2)⌉₊ ∧
      ∀ i j, |M i j - N i j| < ε := by
  have hdiag : ∀ i : Fin n, M i i = 1 := fun i ↦ by rw [hM i i]; simp_rw [← sq]; exact hunit i
  have hM_ne : M ≠ 0 := fun h0 ↦ by have h1 := hdiag 0; simp [h0] at h1
  have hL : (Finset.univ.sup' Finset.univ_nonempty fun i ↦ M i i) = 1 := by
    simp_rw [hdiag]; exact Finset.sup'_const Finset.univ_nonempty 1
  obtain ⟨N, hN_cp, hN_rank, hN_err⟩ := exists_completelyPosRank_approx_of_pos hv hM hM_ne hε₀
  exact ⟨N, hN_cp, hN_cp.cpsdRank_le_completelyPosRank,
    by simpa only [Fintype.card_fin, hL, mul_one] using hN_rank, hN_err⟩

/-- **Specialization via `exists_completelyPosRank_approx` on unit-diagonal CP matrices**: under
`0 < ε < (1 / 2) * min ((sup'_i ∑ k, v i k) ^ 2) 1`, applying `exists_completelyPosRank_approx` to
`Matrix.diagonal (v i)` yields `IsCompletelyPos N`, `cpsdRank N ≤ completelyPosRank N`, and the
unit-diagonal `completelyPosRank` bound. -/
theorem exists_completelyPosRank_approx_of_unit_diag_of_lt {n d : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → Fin d → ℝ}
    (hv : ∀ i k, 0 ≤ v i k) (hunit : ∀ i, ∑ k, v i k ^ 2 = 1)
    (hM : ∀ i j, M i j = ∑ k, v i k * v j k) {ε : ℝ} (hε₀ : 0 < ε)
    (hε : ε < (1 / 2 : ℝ) *
      min ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ k, v i k) ^ 2) 1) :
    ∃ N : Matrix (Fin n) (Fin n) ℝ, IsCompletelyPos N ∧ cpsdRank N ≤ completelyPosRank N ∧
      completelyPosRank N ≤
        n * ⌈9 * (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ k, v i k) ^ 2 / (2 * ε ^ 2)⌉₊ ∧
      ∀ i j, |M i j - N i j| < ε := by
  have hdiag : ∀ i : Fin n, M i i = 1 := fun i ↦ by rw [hM i i]; simp_rw [← sq]; exact hunit i
  have hL : (Finset.univ.sup' Finset.univ_nonempty fun i ↦ M i i) = 1 := by
    simp_rw [hdiag]; exact Finset.sup'_const Finset.univ_nonempty 1
  have hM_tr : ∀ i j, M i j = (Matrix.diagonal (v i) * Matrix.diagonal (v j)).trace := fun i j ↦ by
    rw [hM i j, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  have hε' : ε < (1 / 2 : ℝ) *
      min ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ (Matrix.diagonal (v i)).trace) ^ 2)
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ M i i) := by
    simpa only [Matrix.trace_diagonal, hL] using hε
  obtain ⟨N, hN_cp, hN_rank, hN_err⟩ :=
    exists_completelyPosRank_approx (fun i ↦ PosSemidef.diagonal (hv i)) hM_tr hε₀ hε'
  exact ⟨N, hN_cp, hN_cp.cpsdRank_le_completelyPosRank,
    by simpa only [Matrix.trace_diagonal, hL, mul_one] using hN_rank, hN_err⟩

end UnitDiagonalCp

/-! ### 2. Shaked–Monderer Kronecker family and geometric-series compression -/

section ShakedMonderer

/-- The `n² × 2n` Kronecker factor matrix $V = (b \otimes \mathrm{diag}(c) \mid \mathrm{diag}(d)
\otimes a)$ indexed by rows `Fin n × Fin n` and columns `Fin n ⊕ Fin n`. -/
def shakedMondererFactor {n : ℕ} (a b c d : Fin n → ℝ) :
    Matrix (Fin n × Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun p u ↦ match u with
    | Sum.inl i => b p.1 * if p.2 = i then c i else 0
    | Sum.inr j => (if p.1 = j then d j else 0) * a p.2

/-- Definitional expansion of `shakedMondererFactor`. -/
lemma shakedMondererFactor_def {n : ℕ} (a b c d : Fin n → ℝ) :
    shakedMondererFactor a b c d = Matrix.of fun p u ↦ match u with
      | Sum.inl i => b p.1 * if p.2 = i then c i else 0
      | Sum.inr j => (if p.1 = j then d j else 0) * a p.2 := by rfl

@[simp, grind =] lemma shakedMondererFactor_apply_inl {n : ℕ} (a b c d : Fin n → ℝ)
    (p : Fin n × Fin n) (i : Fin n) :
    shakedMondererFactor a b c d p (Sum.inl i) = b p.1 * if p.2 = i then c i else 0 := by rfl

@[simp, grind =] lemma shakedMondererFactor_apply_inr {n : ℕ} (a b c d : Fin n → ℝ)
    (p : Fin n × Fin n) (j : Fin n) :
    shakedMondererFactor a b c d p (Sum.inr j) = (if p.1 = j then d j else 0) * a p.2 := by rfl

private lemma shakedMondererFactor_nonneg {n : ℕ} {a b c d : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i)
    (p : Fin n × Fin n) (u : Fin n ⊕ Fin n) :
    0 ≤ shakedMondererFactor a b c d p u := by
  cases u with
  | inl i => simp only [shakedMondererFactor_apply_inl]; split_ifs <;> positivity [hb p.1, hc i]
  | inr j => simp only [shakedMondererFactor_apply_inr]; split_ifs <;> positivity [hd j, ha p.2]

/-- The `2n × 2n` Shaked–Monderer matrix $M = V^t V$ generated by `shakedMondererFactor`. -/
def shakedMondererMatrix {n : ℕ} (a b c d : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  (shakedMondererFactor a b c d)ᵀ * shakedMondererFactor a b c d

/-- Definitional expansion of `shakedMondererMatrix`. -/
lemma shakedMondererMatrix_def {n : ℕ} (a b c d : Fin n → ℝ) :
    shakedMondererMatrix a b c d =
      (shakedMondererFactor a b c d)ᵀ * shakedMondererFactor a b c d := by rfl

@[simp, grind =] lemma shakedMondererMatrix_apply_inl_inl {n : ℕ} (a b c d : Fin n → ℝ)
    (i i' : Fin n) : shakedMondererMatrix a b c d (Sum.inl i) (Sum.inl i') =
      if i = i' then (∑ r : Fin n, b r ^ 2) * c i ^ 2 else 0 := by
  rw [shakedMondererMatrix_def, Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hii' : i = i'
  · subst hii'
    simp only [↓reduceIte, Matrix.transpose_apply, shakedMondererFactor_apply_inl]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [sq]; ring
    · intro s _ hsi; simp [hsi]
    · exact fun h ↦ False.elim (h (Finset.mem_univ i))
  · simp only [hii', ↓reduceIte, Matrix.transpose_apply, shakedMondererFactor_apply_inl]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hsi : s = i
    · subst hsi; simp [hii']
    · simp [hsi]

@[simp, grind =] lemma shakedMondererMatrix_apply_inr_inr {n : ℕ} (a b c d : Fin n → ℝ)
    (j j' : Fin n) : shakedMondererMatrix a b c d (Sum.inr j) (Sum.inr j') =
      if j = j' then d j ^ 2 * ∑ s : Fin n, a s ^ 2 else 0 := by
  rw [shakedMondererMatrix_def, Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hjj' : j = j'
  · subst hjj'
    simp only [↓reduceIte, Matrix.transpose_apply, shakedMondererFactor_apply_inr]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    · intro r _ hrj; simp [hrj]
    · exact fun h ↦ False.elim (h (Finset.mem_univ j))
  · simp only [hjj', ↓reduceIte, Matrix.transpose_apply, shakedMondererFactor_apply_inr]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hrj : r = j
    · subst hrj; simp [hjj']
    · simp [hrj]

@[simp, grind =] lemma shakedMondererMatrix_apply_inl_inr {n : ℕ} (a b c d : Fin n → ℝ)
    (i j : Fin n) : shakedMondererMatrix a b c d (Sum.inl i) (Sum.inr j) =
      b j * c i * d j * a i := by
  rw [shakedMondererMatrix_def, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply, shakedMondererFactor_apply_inl, shakedMondererFactor_apply_inr]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp; ring
    · intro s _ hsi; simp [hsi]
    · exact fun h ↦ False.elim (h (Finset.mem_univ i))
  · intro r _ hrj; exact Finset.sum_eq_zero fun s _ ↦ by simp [hrj]
  · exact fun h ↦ False.elim (h (Finset.mem_univ j))

@[simp, grind =] lemma shakedMondererMatrix_apply_inr_inl {n : ℕ} (a b c d : Fin n → ℝ)
    (j i : Fin n) : shakedMondererMatrix a b c d (Sum.inr j) (Sum.inl i) =
      b j * c i * d j * a i := by
  have hsymm : (shakedMondererMatrix a b c d)ᵀ = shakedMondererMatrix a b c d := by
    rw [shakedMondererMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [← shakedMondererMatrix_apply_inl_inr]; nth_rw 1 [← hsymm]; rfl

/-- For entrywise nonnegative `a, b, c, d : Fin n → ℝ`, `shakedMondererMatrix a b c d` is
completely positive. -/
theorem isCompletelyPos_shakedMondererMatrix {n : ℕ} {a b c d : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i) :
    IsCompletelyPos (shakedMondererMatrix a b c d) := by
  let e : Fin n × Fin n ≃ Fin (n ^ 2) := finProdFinEquiv.trans (finCongr (sq n).symm)
  refine isCompletelyPos_iff_exists_nat.mpr
    ⟨n ^ 2, fun u k ↦ shakedMondererFactor a b c d (e.symm k) u,
      fun u k ↦ shakedMondererFactor_nonneg ha hb hc hd (e.symm k) u, fun u w ↦ ?_⟩
  rw [shakedMondererMatrix_def, Matrix.mul_apply, ← e.sum_comp]
  exact Finset.sum_congr rfl fun p _ ↦ by simp

/-- **Exact completely positive rank of the Shaked–Monderer family**: for `[NeZero n]` and strictly
positive vectors `a, b, c, d : Fin n → ℝ`,
`completelyPosRank (shakedMondererMatrix a b c d) = n ^ 2`. -/
theorem completelyPosRank_shakedMondererMatrix {n : ℕ} [NeZero n] {a b c d : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i) :
    completelyPosRank (shakedMondererMatrix a b c d) = n ^ 2 := by
  let M := shakedMondererMatrix a b c d
  let e : Fin n × Fin n ≃ Fin (n ^ 2) := finProdFinEquiv.trans (finCongr (sq n).symm)
  refine le_antisymm ?_ ?_
  · refine completelyPosRank_le_of_repr (Nat.one_le_pow 2 n (NeZero.pos n))
      (v := fun u k ↦ shakedMondererFactor a b c d (e.symm k) u)
      (fun u k ↦ shakedMondererFactor_nonneg (fun i ↦ (ha i).le) (fun i ↦ (hb i).le)
        (fun i ↦ (hc i).le) (fun i ↦ (hd i).le) (e.symm k) u) fun u w ↦ ?_
    rw [shakedMondererMatrix_def, Matrix.mul_apply, ← e.sum_comp]
    exact Finset.sum_congr rfl fun p _ ↦ by simp
  · have hM_cp : IsCompletelyPos M := isCompletelyPos_shakedMondererMatrix
      (fun i ↦ (ha i).le) (fun i ↦ (hb i).le) (fun i ↦ (hc i).le) (fun i ↦ (hd i).le)
    obtain ⟨f, hf_nn, hMf⟩ := hM_cp.exists_completelyPosRank_repr
    have hex : ∀ p : Fin n × Fin n, ∃ k : Fin (completelyPosRank M),
        0 < f (Sum.inl p.1) k ∧ 0 < f (Sum.inr p.2) k := fun p ↦ by
      have hpos :
          0 < ∑ k : Fin (completelyPosRank M), f (Sum.inl p.1) k * f (Sum.inr p.2) k := by
        rw [← hMf (Sum.inl p.1) (Sum.inr p.2)]
        dsimp only [M]; rw [shakedMondererMatrix_apply_inl_inr]
        positivity [hb p.2, hc p.1, hd p.2, ha p.1]
      obtain ⟨k, -, hk_pos⟩ := Finset.sum_pos_iff_of_nonneg
        (fun k _ ↦ mul_nonneg (hf_nn _ k) (hf_nn _ k)) |>.mp hpos
      exact ⟨k, lt_of_le_of_ne (hf_nn _ k) fun h0 ↦ by simp [← h0] at hk_pos,
        lt_of_le_of_ne (hf_nn _ k) fun h0 ↦ by simp [← h0] at hk_pos⟩
    choose g hg_inl hg_inr using hex
    have hg_inj : Function.Injective g := fun p₁ p₂ hg_eq ↦ by
      apply Prod.ext
      · by_contra hp₁₂
        have hzero :
            ∑ k : Fin (completelyPosRank M), f (Sum.inl p₁.1) k * f (Sum.inl p₂.1) k = 0 := by
          rw [← hMf (Sum.inl p₁.1) (Sum.inl p₂.1)]; dsimp only [M]; simp [hp₁₂]
        have hle := (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hf_nn _ k) (hf_nn _ k))
          (Finset.mem_univ (g p₁))).trans_eq hzero
        linarith [mul_pos (hg_inl p₁) (hg_eq ▸ hg_inl p₂)]
      · by_contra hp₁₂
        have hzero :
            ∑ k : Fin (completelyPosRank M), f (Sum.inr p₁.2) k * f (Sum.inr p₂.2) k = 0 := by
          rw [← hMf (Sum.inr p₁.2) (Sum.inr p₂.2)]; dsimp only [M]; simp [hp₁₂]
        have hle := (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hf_nn _ k) (hf_nn _ k))
          (Finset.mem_univ (g p₁))).trans_eq hzero
        linarith [mul_pos (hg_inr p₁) (hg_eq ▸ hg_inr p₂)]
    simpa [Fintype.card_prod, sq] using Fintype.card_le_of_injective g hg_inj

/-- Geometric-series specialization of `shakedMondererMatrix` with
`a = b = fun k : Fin n ↦ (1 - q) * q ^ (k : ℕ)` and `c = d = 1`. -/
def shakedMondererGeom (n : ℕ) (q : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  shakedMondererMatrix (fun k : Fin n ↦ (1 - q) * q ^ (k : ℕ))
    (fun k : Fin n ↦ (1 - q) * q ^ (k : ℕ)) 1 1

/-- Definitional expansion of `shakedMondererGeom`. -/
lemma shakedMondererGeom_def (n : ℕ) (q : ℝ) :
    shakedMondererGeom n q =
      shakedMondererMatrix (fun k : Fin n ↦ (1 - q) * q ^ (k : ℕ))
        (fun k : Fin n ↦ (1 - q) * q ^ (k : ℕ)) 1 1 := by rfl

@[simp, grind =] lemma shakedMondererGeom_apply_inl_inl (n : ℕ) (q : ℝ) (i i' : Fin n) :
    shakedMondererGeom n q (Sum.inl i) (Sum.inl i') =
      if i = i' then ∑ r : Fin n, ((1 - q) * q ^ (r : ℕ)) ^ 2 else 0 := by
  simp [shakedMondererGeom_def]

@[simp, grind =] lemma shakedMondererGeom_apply_inr_inr (n : ℕ) (q : ℝ) (j j' : Fin n) :
    shakedMondererGeom n q (Sum.inr j) (Sum.inr j') =
      if j = j' then ∑ s : Fin n, ((1 - q) * q ^ (s : ℕ)) ^ 2 else 0 := by
  simp [shakedMondererGeom_def]

@[simp, grind =] lemma shakedMondererGeom_apply_inl_inr (n : ℕ) (q : ℝ) (i j : Fin n) :
    shakedMondererGeom n q (Sum.inl i) (Sum.inr j) =
      (1 - q) * q ^ (j : ℕ) * ((1 - q) * q ^ (i : ℕ)) := by
  rw [shakedMondererGeom_def, shakedMondererMatrix_apply_inl_inr]; simp

@[simp, grind =] lemma shakedMondererGeom_apply_inr_inl (n : ℕ) (q : ℝ) (j i : Fin n) :
    shakedMondererGeom n q (Sum.inr j) (Sum.inl i) =
      (1 - q) * q ^ (j : ℕ) * ((1 - q) * q ^ (i : ℕ)) := by
  rw [shakedMondererGeom_def, shakedMondererMatrix_apply_inr_inl]; simp

/-- For `0 ≤ q ≤ 1`, `shakedMondererGeom n q` is completely positive. -/
theorem isCompletelyPos_shakedMondererGeom {n : ℕ} {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    IsCompletelyPos (shakedMondererGeom n q) := by
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq₁
  exact isCompletelyPos_shakedMondererMatrix
    (fun k ↦ mul_nonneg h1q (pow_nonneg hq₀ _)) (fun k ↦ mul_nonneg h1q (pow_nonneg hq₀ _))
    (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)

/-- For `[NeZero n]` and `0 < q < 1`, `completelyPosRank (shakedMondererGeom n q) = n ^ 2`. -/
theorem completelyPosRank_shakedMondererGeom {n : ℕ} [NeZero n] {q : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) :
    completelyPosRank (shakedMondererGeom n q) = n ^ 2 := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  exact completelyPosRank_shakedMondererMatrix
    (fun k ↦ mul_pos h1q (pow_pos hq₀ _)) (fun k ↦ mul_pos h1q (pow_pos hq₀ _))
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)

/-- **Column $\ell_1$-norm identity for the geometric Shaked–Monderer factor**: every column `u`
sums to `1 - q ^ n`. -/
theorem sum_shakedMondererFactor_geom {n : ℕ} (q : ℝ) (u : Fin n ⊕ Fin n) :
    (∑ p : Fin n × Fin n,
      shakedMondererFactor (fun k : Fin n ↦ (1 - q) * q ^ (k : ℕ))
        (fun k : Fin n ↦ (1 - q) * q ^ (k : ℕ)) 1 1 p u) = 1 - q ^ n := by
  have hgeom : (∑ k : Fin n, (1 - q) * q ^ (k : ℕ)) = 1 - q ^ n := by
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun m ↦ q ^ m) n, mul_comm, geom_sum_mul_neg]
  rw [Fintype.sum_prod_type]
  cases u with
  | inl i =>
    have hrow : ∀ r : Fin n,
        (∑ s : Fin n, (1 - q) * q ^ (r : ℕ) * if s = i then (1 : ℝ) else 0) =
          (1 - q) * q ^ (r : ℕ) := fun r ↦ by
      rw [Finset.sum_eq_single i]
      · simp
      · intro s _ hsi; simp [hsi]
      · exact fun h ↦ False.elim (h (Finset.mem_univ i))
    simp only [shakedMondererFactor_apply_inl, Pi.one_apply, hrow, hgeom]
  | inr j =>
    rw [Finset.sum_eq_single j]
    · simp [hgeom]
    · intro r _ hrj; simp [hrj]
    · exact fun h ↦ False.elim (h (Finset.mem_univ j))

/-- For `0 ≤ q`, every column sum of the geometric Shaked–Monderer factor is at most `1`
(`ℓ ≤ 1`). -/
theorem sum_shakedMondererFactor_geom_le_one {n : ℕ} {q : ℝ} (hq₀ : 0 ≤ q) (u : Fin n ⊕ Fin n) :
    (∑ p : Fin n × Fin n,
      shakedMondererFactor (fun k : Fin n ↦ (1 - q) * q ^ (k : ℕ))
        (fun k : Fin n ↦ (1 - q) * q ^ (k : ℕ)) 1 1 p u) ≤ 1 := by
  rw [sum_shakedMondererFactor_geom]; exact sub_le_self 1 (pow_nonneg hq₀ n)

/-- For `0 ≤ q ≤ 1`, every diagonal entry of `shakedMondererGeom n q` is at most `1` (`L ≤ 1`). -/
theorem shakedMondererGeom_diag_le_one {n : ℕ} {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (u : Fin n ⊕ Fin n) : shakedMondererGeom n q u u ≤ 1 := by
  have h1q_nn : 0 ≤ 1 - q := sub_nonneg.mpr hq₁
  have hterm_le : ∀ k : Fin n, ((1 - q) * q ^ (k : ℕ)) ^ 2 ≤ (1 - q) * q ^ (k : ℕ) := fun k ↦ by
    have hx_nn : 0 ≤ (1 - q) * q ^ (k : ℕ) := mul_nonneg h1q_nn (pow_nonneg hq₀ _)
    have hx_le : (1 - q) * q ^ (k : ℕ) ≤ 1 := by
      calc (1 - q) * q ^ (k : ℕ) ≤ 1 * 1 :=
            mul_le_mul (by linarith) (pow_le_one₀ hq₀ hq₁) (pow_nonneg hq₀ _) zero_le_one
        _ = 1 := one_mul 1
    nlinarith
  have hsum_sq : (∑ k : Fin n, ((1 - q) * q ^ (k : ℕ)) ^ 2) ≤ 1 := by
    refine (Finset.sum_le_sum fun k _ ↦ hterm_le k).trans ?_
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun m ↦ q ^ m) n, mul_comm, geom_sum_mul_neg]
    exact sub_le_self 1 (pow_nonneg hq₀ n)
  cases u with
  | inl i => simpa using hsum_sq
  | inr j => simpa using hsum_sq

private lemma isCompletelyPos_reindex {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) {A : Matrix ι₁ ι₁ ℝ}
    (hA : IsCompletelyPos A) : IsCompletelyPos (A.reindex e e) := by
  obtain ⟨d, hd, v, hv, hAv⟩ := isCompletelyPos_iff.mp hA
  exact isCompletelyPos_iff.mpr ⟨d, hd, fun i k ↦ v (e.symm i) k, fun i k ↦ hv _ k,
    fun i j ↦ hAv (e.symm i) (e.symm j)⟩

private lemma completelyPosRank_reindex_le {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) {A : Matrix ι₁ ι₁ ℝ}
    (hA : IsCompletelyPos A) : completelyPosRank (A.reindex e e) ≤ completelyPosRank A := by
  obtain ⟨v, hv, hAv⟩ := hA.exists_completelyPosRank_repr
  exact completelyPosRank_le_of_repr hA.one_le_completelyPosRank
    (v := fun i k ↦ v (e.symm i) k) (fun i k ↦ hv _ k) fun i j ↦ hAv (e.symm i) (e.symm j)

private lemma completelyPosRank_reindex_eq {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) {A : Matrix ι₁ ι₁ ℝ}
    (hA : IsCompletelyPos A) : completelyPosRank (A.reindex e e) = completelyPosRank A := by
  refine le_antisymm (completelyPosRank_reindex_le e hA) ?_
  have hre : (A.reindex e e).reindex e.symm e.symm = A := by ext i j; simp
  simpa [hre] using completelyPosRank_reindex_le e.symm (isCompletelyPos_reindex e hA)

/-- **Linear-in-$n$ completely positive rank approximation for `shakedMondererGeom`**: for
`[NeZero n]`, `0 < q < 1`, and any `ε > 0`, while
`completelyPosRank (shakedMondererGeom n q) = n ^ 2`, there exists
`N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ` with `IsCompletelyPos N`,
`cpsdRank N ≤ completelyPosRank N ≤ 2 * n * ⌈9 / (2 * ε ^ 2)⌉₊`, and entrywise error `< ε`. -/
theorem exists_completelyPosRank_approx_shakedMondererGeom {n : ℕ} [NeZero n] {q : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) {ε : ℝ} (hε₀ : 0 < ε) :
    ∃ N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ, IsCompletelyPos N ∧
      cpsdRank N ≤ completelyPosRank N ∧
      completelyPosRank N ≤ 2 * n * ⌈9 / (2 * ε ^ 2)⌉₊ ∧
      ∀ u w, |shakedMondererGeom n q u w - N u w| < ε := by
  have hne : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl 0⟩
  let g : Fin n → ℝ := fun k ↦ (1 - q) * q ^ (k : ℕ)
  let e : Fin n × Fin n ≃ Fin (n ^ 2) := finProdFinEquiv.trans (finCongr (sq n).symm)
  let v : (Fin n ⊕ Fin n) → Fin (n ^ 2) → ℝ :=
    fun u k ↦ shakedMondererFactor g g 1 1 (e.symm k) u
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hv_nn : ∀ u k, 0 ≤ v u k := fun u k ↦
    shakedMondererFactor_nonneg (fun i ↦ mul_nonneg h1q.le (pow_nonneg hq₀.le _))
      (fun i ↦ mul_nonneg h1q.le (pow_nonneg hq₀.le _))
      (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) (e.symm k) u
  have hMv : ∀ u w, shakedMondererGeom n q u w = ∑ k, v u k * v w k := fun u w ↦ by
    rw [shakedMondererGeom_def, shakedMondererMatrix_def, Matrix.mul_apply, ← e.sum_comp]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [v, g]
  have hM_ne : shakedMondererGeom n q ≠ 0 := fun h0 ↦ by
    have hpos : 0 < shakedMondererGeom n q (Sum.inl 0) (Sum.inr 0) := by
      rw [shakedMondererGeom_apply_inl_inr]; positivity
    rw [h0] at hpos; norm_num at hpos
  obtain ⟨N, hN_cp, hN_rank, hN_err⟩ := exists_completelyPosRank_approx_of_pos hv_nn hMv hM_ne hε₀
  have hℓ_le : (Finset.univ.sup' Finset.univ_nonempty fun u ↦ ∑ k, v u k) ≤ 1 := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ ?_
    have hsum : (∑ k : Fin (n ^ 2), v u k) =
        ∑ p : Fin n × Fin n, shakedMondererFactor g g 1 1 p u := by
      rw [← e.sum_comp]; exact Finset.sum_congr rfl fun p _ ↦ by simp [v]
    rw [hsum]; exact sum_shakedMondererFactor_geom_le_one hq₀.le u
  have hL_le : (Finset.univ.sup' Finset.univ_nonempty fun u ↦ shakedMondererGeom n q u u) ≤ 1 :=
    Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ shakedMondererGeom_diag_le_one hq₀.le hq₁.le u
  have hℓ_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun u ↦ ∑ k, v u k :=
    (Finset.sum_nonneg fun k _ ↦ hv_nn (Sum.inl 0) k).trans
      (Finset.le_sup' (fun u ↦ ∑ k, v u k) (Finset.mem_univ (Sum.inl 0)))
  have hL_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun u ↦ shakedMondererGeom n q u u := by
    have h00 : 0 ≤ shakedMondererGeom n q (Sum.inl 0) (Sum.inl 0) := by
      rw [hMv]; exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
    exact h00.trans (Finset.le_sup' (fun u ↦ shakedMondererGeom n q u u)
      (Finset.mem_univ (Sum.inl 0)))
  have hceil_le : ⌈9 * (Finset.univ.sup' Finset.univ_nonempty fun u ↦ shakedMondererGeom n q u u) *
      (Finset.univ.sup' Finset.univ_nonempty fun u ↦ ∑ k, v u k) ^ 2 / (2 * ε ^ 2)⌉₊ ≤
      ⌈9 / (2 * ε ^ 2)⌉₊ := by
    refine Nat.ceil_mono (div_le_div_of_nonneg_right ?_ (by positivity))
    have hsq : (Finset.univ.sup' Finset.univ_nonempty fun u ↦ ∑ k, v u k) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hcard : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by
    rw [Fintype.card_sum, Fintype.card_fin, two_mul]
  exact ⟨N, hN_cp, hN_cp.cpsdRank_le_completelyPosRank,
    hN_rank.trans (hcard ▸ Nat.mul_le_mul_left _ hceil_le), hN_err⟩

/-- **Reindexed `Fin (2 * n)` form of `exists_completelyPosRank_approx_shakedMondererGeom`**: the
`2n × 2n` reindexed matrix `(shakedMondererGeom n q).reindex e e` has `completelyPosRank = n ^ 2`,
while admitting for every `ε > 0` a completely positive `N : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ`
with `cpsdRank N ≤ completelyPosRank N ≤ 2 * n * ⌈9 / (2 * ε ^ 2)⌉₊` and entrywise error `< ε`. -/
theorem exists_completelyPosRank_approx_shakedMondererGeom_reindex {n : ℕ} [NeZero n] {q : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) {ε : ℝ} (hε₀ : 0 < ε) :
    let e : Fin n ⊕ Fin n ≃ Fin (2 * n) := finSumFinEquiv.trans (finCongr (two_mul n).symm)
    let M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := (shakedMondererGeom n q).reindex e e
    completelyPosRank M = n ^ 2 ∧
      ∃ N : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ, IsCompletelyPos N ∧
        cpsdRank N ≤ completelyPosRank N ∧
        completelyPosRank N ≤ 2 * n * ⌈9 / (2 * ε ^ 2)⌉₊ ∧
        ∀ i j, |M i j - N i j| < ε := by
  intro e M
  have hM0_cp := isCompletelyPos_shakedMondererGeom (n := n) hq₀.le hq₁.le
  refine ⟨(completelyPosRank_reindex_eq e hM0_cp).trans
    (completelyPosRank_shakedMondererGeom hq₀ hq₁), ?_⟩
  obtain ⟨N₀, hN₀_cp, _, hN₀_rank, hN₀_err⟩ :=
    exists_completelyPosRank_approx_shakedMondererGeom (n := n) hq₀ hq₁ hε₀
  let N := N₀.reindex e e
  have hN_cp : IsCompletelyPos N := isCompletelyPos_reindex e hN₀_cp
  exact ⟨N, hN_cp, hN_cp.cpsdRank_le_completelyPosRank,
    (completelyPosRank_reindex_eq e hN₀_cp).trans_le hN₀_rank,
    fun i j ↦ by simpa [M, N, Matrix.reindex_apply] using hN₀_err (e.symm i) (e.symm j)⟩

/-- **Concrete strict CP-rank compression at $n = 4000$, $q = 1 / 2$, $\varepsilon = 1 / 20$
(instantiating `exists_completelyPosRank_approx`)**: jointly witnessing all hypotheses of
`exists_completelyPosRank_approx` inside `0 < ε < (1 / 2) * min (ℓ ^ 2) L`, there exists a
completely positive `N` with `cpsdRank N ≤ completelyPosRank N ≤ 14400000 < 16000000 =
completelyPosRank (shakedMondererGeom 4000 (1 / 2))` and entrywise error `< 1 / 20`. -/
theorem exists_completelyPosRank_lt_shakedMondererGeom_4000 :
    ∃ N : Matrix (Fin 4000 ⊕ Fin 4000) (Fin 4000 ⊕ Fin 4000) ℝ,
      IsCompletelyPos N ∧ cpsdRank N ≤ completelyPosRank N ∧ completelyPosRank N ≤ 14400000 ∧
      completelyPosRank N < completelyPosRank (shakedMondererGeom 4000 (1 / 2)) ∧
      ∀ u w, |shakedMondererGeom 4000 (1 / 2) u w - N u w| < 1 / 20 := by
  let e : Fin 4000 ⊕ Fin 4000 ≃ Fin (2 * 4000) :=
    finSumFinEquiv.trans (finCongr (two_mul 4000).symm)
  let e_row : Fin 4000 × Fin 4000 ≃ Fin (4000 ^ 2) :=
    finProdFinEquiv.trans (finCongr (sq 4000).symm)
  let g : Fin 4000 → ℝ := fun k ↦ (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (k : ℕ)
  let M := (shakedMondererGeom 4000 (1 / 2)).reindex e e
  let v : Fin (2 * 4000) → Fin (4000 ^ 2) → ℝ :=
    fun i k ↦ shakedMondererFactor g g 1 1 (e_row.symm k) (e.symm i)
  have hv_nn : ∀ i k, 0 ≤ v i k := fun i k ↦
    shakedMondererFactor_nonneg (fun _ ↦ by positivity) (fun _ ↦ by positivity)
      (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) (e_row.symm k) (e.symm i)
  have hM_diag : ∀ i j, M i j = (Matrix.diagonal (v i) * Matrix.diagonal (v j)).trace :=
    fun i j ↦ by
      rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]; dsimp only [M, v]
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, shakedMondererGeom_def,
        shakedMondererMatrix_def, Matrix.mul_apply, ← e_row.sum_comp]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [g]
  have htr_eq : ∀ i : Fin (2 * 4000), (Matrix.diagonal (v i)).trace = 1 - (1 / 2 : ℝ) ^ 4000 :=
    fun i ↦ by
      rw [Matrix.trace_diagonal, show (∑ k : Fin (4000 ^ 2), v i k) =
          ∑ p : Fin 4000 × Fin 4000, shakedMondererFactor g g 1 1 p (e.symm i) by
        rw [← e_row.sum_comp]; exact Finset.sum_congr rfl fun p _ ↦ by simp [v]]
      exact sum_shakedMondererFactor_geom (1 / 2) (e.symm i)
  let ℓ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ (Matrix.diagonal (v i)).trace
  let L : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ M i i
  have hℓ_val : ℓ = 1 - (1 / 2 : ℝ) ^ 4000 := by
    dsimp only [ℓ]; simp_rw [htr_eq]; exact Finset.sup'_const Finset.univ_nonempty _
  have hℓ_gt : (1 / 2 : ℝ) < ℓ := by
    have hpow_lt : (1 / 2 : ℝ) ^ 4000 < (1 / 2 : ℝ) ^ 1 :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    rw [pow_one] at hpow_lt; rw [hℓ_val, lt_sub_iff_add_lt]
    exact (add_lt_add_right hpow_lt (1 / 2)).trans_eq (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  have hℓ_le : ℓ ≤ 1 := hℓ_val ▸ sub_le_self 1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 4000)
  have hL_ge : (1 / 4 : ℝ) ≤ L := by
    have hi₀ : M (e (Sum.inl 0)) (e (Sum.inl 0)) = ∑ r : Fin 4000, (g r) ^ 2 := by simp [M, g]
    have h0_ge : (1 / 4 : ℝ) ≤ ∑ r : Fin 4000, (g r) ^ 2 := by
      have hterm0 : (g 0) ^ 2 = 1 / 4 := by dsimp [g]; norm_num
      exact hterm0 ▸ Finset.single_le_sum (fun r _ ↦ sq_nonneg (g r)) (Finset.mem_univ 0)
    exact (hi₀ ▸ h0_ge).trans (Finset.le_sup' (fun i ↦ M i i) (Finset.mem_univ (e (Sum.inl 0))))
  have hL_le : L ≤ 1 := Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by
    simpa [M] using shakedMondererGeom_diag_le_one (by norm_num) (by norm_num) (e.symm i)
  have hε_bound : (1 / 20 : ℝ) < (1 / 2 : ℝ) * min (ℓ ^ 2) L := by
    have hℓ_sq : (1 / 4 : ℝ) < ℓ ^ 2 := by nlinarith
    linarith [le_min hℓ_sq.le hL_ge]
  obtain ⟨N_fin, hN_fin_cp, hN_fin_rank, hN_fin_err⟩ :=
    exists_completelyPosRank_approx (fun i ↦ PosSemidef.diagonal (hv_nn i)) hM_diag
      (by norm_num : (0 : ℝ) < 1 / 20) hε_bound
  have hN_fin_le : completelyPosRank N_fin ≤ 14400000 := by
    have hceil_le : ⌈9 * L * ℓ ^ 2 / (2 * (1 / 20 : ℝ) ^ 2)⌉₊ ≤ 1800 := by
      rw [← show ⌈(9 / (2 * (1 / 20 : ℝ) ^ 2) : ℝ)⌉₊ = 1800 by norm_num]
      refine Nat.ceil_mono (div_le_div_of_nonneg_right ?_ (by positivity))
      have hℓ_sq_le : ℓ ^ 2 ≤ 1 := by nlinarith
      nlinarith
    exact hN_fin_rank.trans ((Nat.mul_le_mul_left (2 * 4000) hceil_le).trans_eq (by norm_num))
  let N := N_fin.reindex e.symm e.symm
  have hN_cp : IsCompletelyPos N := isCompletelyPos_reindex e.symm hN_fin_cp
  have hN_rank : completelyPosRank N ≤ 14400000 :=
    (completelyPosRank_reindex_eq e.symm hN_fin_cp).trans_le hN_fin_le
  refine ⟨N, hN_cp, hN_cp.cpsdRank_le_completelyPosRank, hN_rank, ?_, fun u w ↦ ?_⟩
  · rw [completelyPosRank_shakedMondererGeom (by norm_num) (by norm_num)]
    exact hN_rank.trans_lt (by norm_num)
  · simpa [N, M, Matrix.reindex_apply] using hN_fin_err (e u) (e w)

end ShakedMonderer

end Papers.arxiv_2012_06471
