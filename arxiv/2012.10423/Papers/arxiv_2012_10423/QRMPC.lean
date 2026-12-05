module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad and Gionata Cimini,
   "Reduction of the Number of Variables in Parametric Constrained Least-Squares Problems",
   arXiv:2012.10423 (v1), https://arxiv.org/abs/2012.10423v1. Original paper copyright (c) 2020
   Alberto Bemporad and Gionata Cimini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2012_10423.MPCCondensing
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

/-!
# Givens-Based QR-MPC Factorization and In-Place/Zero-Skip Optimizations

Lean 4 formalization of Section 5.1 (`\label{eq:QRimpl}`, `\label{algo:QRmod}`,
`\label{eq:r_sparsity}`, `\label{eq:q_sparsity}`, and `\label{rmk:qr_improve}`) of Alberto
Bemporad and Gionata Cimini, *"Reduction of the Number of Variables in Parametric Constrained
Least-Squares Problems"*, `arXiv:2012.10423v1`. (The over-relaxed ADMM algorithm
`\label{eq:ADMMiter}` and quality/throughput metrics `\label{ex:QR-efficiency}`, `\label{eq:SGM}`
are formalized in `Papers.«arxiv-2012.10423».QRMPCBenchmark`.)

## Main declarations

- **QR-MPC Givens sweep (`\label{algo:QRmod}`, `\label{eq:r_sparsity}`, `\label{eq:q_sparsity}`)**:
  `qrMpcRowEnd`, `qrMpcGivensStep`, `qrMpcColSweep`, `qrMpcLoop`, `qrMpcQ`, `qrMpcR`,
  `qrMpcQ_mem_unitaryGroup`, `qrMpcLoop_factorization`, `qrMpcR_isUpperTrapezoidal`,
  `qrMpcR_diag_nonneg`, `qrMpcR₁`, `qrMpcRDiagBlock`, `qrMpcR₁_isUpperBidiagonal`,
  `qrMpcQ₁`, `qrMpcQ₂`, `qrMpcQ₁_block_bottom_zero`, `qrMpcQ₁DiagBlock_isUpperTriangular`,
  `qrMpcQ₂_block_top_zero`, `qrMpcQ₂DiagBlock_isLowerTriangular`.
- **In-place and zero-skip optimizations (`\label{rmk:qr_improve}`)**:
  `qrMpcInPlaceStep`, `qrMpcInPlaceLoop`, `qrMpcInPlaceLoop_eq_qrMpcLoop`,
  `givensMatrix_zero_skip_right`, `signedSwap2`, `signedSwap2_mem_unitaryGroup`,
  `det_signedSwap2`, `signedSwap2_mulVec_zero_first`,
  `givensMatrix_signedSwap_mem_unitaryGroup_and_det`, `givensMatrix_signedSwap_mul_of_zero`.

## Formalization Notes

1. **Stage index `k` vs column index `j` in `algo:QRmod` (`arXiv:2012.10423v1`, Sec. 5.1,
   L1061–1064)**: Steps 3.4.2–3.4.3 print `R_{i, k}` and `R_{i-1, k}` using the stage index
   `k = \lfloor (j - 1) / n_x \rfloor` rather than the active column index `j`;
   `qrMpc_printed_stage_index_counterexample` exhibits a concrete failure of annihilation.
2. **Height of `\tilde Q_{2, i}` in `\eqref{eq:q_sparsity}` (`arXiv:2012.10423v1`, Sec. 5.1,
   L875)**: The row count of `\tilde Q_{2, i}` is printed as `n_u + (n_x + n_u)(T - i)` instead
   of `n_x + (n_x + n_u)(T - i)` (`qrMpc_q2_tail_height_eq`, `qrMpc_q2_printed_height_ne`).
-/

@[expose] public section

namespace Papers.arxiv_2012_10423

open scoped Matrix InnerProductSpace

/-! ### 1. Givens-Based QR-MPC Factorization (`algo:QRmod`, `eq:r_sparsity`, `eq:q_sparsity`) -/

section QRMPCFactorization

/-- Bounded `ℕ`-indexed loop recursion used by the `QR-MPC` Givens sweep. -/
def qrMpcIterate {α : Type*} (f : ℕ → α → α) (init : α) : ℕ → α
  | 0 => init
  | k + 1 => f k (qrMpcIterate f init k)

/-- Last active row index `r₁(j) = j + (⌊j / n_x⌋ + 1) n_u` (0-based) in column `j` of
`(mpcEqualityMatrixFin A B)ᵀ` (`algo:QRmod`, Step 3.2). -/
def qrMpcRowEnd (nu nx j : ℕ) : ℕ := j + (j / nx + 1) * nu

/-- Definitional unfolding of `qrMpcRowEnd`. -/
theorem qrMpcRowEnd_def (nu nx j : ℕ) : qrMpcRowEnd nu nx j = j + (j / nx + 1) * nu := rfl

/-- For `j < T * nx`, `qrMpcRowEnd nu nx j` lies strictly below `T * (nu + nx)`. -/
theorem qrMpcRowEnd_lt {T nx nu j : ℕ} (hj : j < T * nx) : qrMpcRowEnd nu nx j < T * (nu + nx) := by
  have hnx : 0 < nx := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hj
  have hkT : j / nx < T := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hj)
  have hj_lt : j < (j / nx + 1) * nx := by
    have := Nat.mod_lt j hnx; have := Nat.div_add_mod j nx; linarith [Nat.succ_mul (j / nx) nx]
  have hmul : (j / nx + 1) * (nu + nx) ≤ T * (nu + nx) := Nat.mul_le_mul_right _ hkT
  rw [qrMpcRowEnd_def]; rw [Nat.mul_add] at hmul; omega

private lemma mpcEqRowEquiv_apply_val (T nx : ℕ) (b : Fin T) (c : Fin nx) :
    (mpcEqRowEquiv T nx (b, c)).1 = nx * b.1 + c.1 := by
  have hs := Equiv.symm_apply_apply (mpcEqRowEquiv T nx) (b, c)
  have h1 : ((mpcEqRowEquiv T nx).symm (mpcEqRowEquiv T nx (b, c))).1.1 = b.1 :=
    congrArg (fun p ↦ p.1.1) hs
  have h2 : ((mpcEqRowEquiv T nx).symm (mpcEqRowEquiv T nx (b, c))).2.1 = c.1 :=
    congrArg (fun p ↦ p.2.1) hs
  refine (Nat.div_add_mod (mpcEqRowEquiv T nx (b, c)).1 nx).symm.trans ?_
  rw [show (mpcEqRowEquiv T nx (b, c)).1 / nx = b.1 from h1,
    show (mpcEqRowEquiv T nx (b, c)).1 % nx = c.1 from h2]

private lemma mpcInputEquiv_apply_val (T nu : ℕ) (b : Fin T) (u : Fin nu) :
    (mpcInputEquiv T nu (b, u)).1 = nu * b.1 + u.1 := by
  have hs := Equiv.symm_apply_apply (mpcInputEquiv T nu) (b, u)
  have h1 : ((mpcInputEquiv T nu).symm (mpcInputEquiv T nu (b, u))).1.1 = b.1 :=
    congrArg (fun p ↦ p.1.1) hs
  have h2 : ((mpcInputEquiv T nu).symm (mpcInputEquiv T nu (b, u))).2.1 = u.1 :=
    congrArg (fun p ↦ p.2.1) hs
  refine (Nat.div_add_mod (mpcInputEquiv T nu (b, u)).1 nu).symm.trans ?_
  rw [show (mpcInputEquiv T nu (b, u)).1 / nu = b.1 from h1,
    show (mpcInputEquiv T nu (b, u)).1 % nu = u.1 from h2]

private lemma mpcVarEquiv_inl_val (T nu nx : ℕ) (b : Fin T) (i : Fin nu) :
    (mpcVarEquiv T nu nx (b, Sum.inl i)).1 = (nu + nx) * b.1 + i.1 := by
  have hs := Equiv.symm_apply_apply (mpcVarEquiv T nu nx) (b, Sum.inl i)
  have h1 : ((mpcVarEquiv T nu nx).symm (mpcVarEquiv T nu nx (b, Sum.inl i))).1.1 = b.1 :=
    congrArg (fun p ↦ p.1.1) hs
  have h2 := congrArg (fun p ↦ (finSumFinEquiv p.2).1) hs
  simp only [finSumFinEquiv_apply_left, Fin.val_castAdd] at h2
  have hmod : (mpcVarEquiv T nu nx (b, Sum.inl i)).1 % (nu + nx) =
      (finSumFinEquiv ((mpcVarEquiv T nu nx).symm (mpcVarEquiv T nu nx (b, Sum.inl i))).2).1 := by
    change ((finProdFinEquiv.symm (mpcVarEquiv T nu nx (b, Sum.inl i))).2).1 =
      (finSumFinEquiv (finSumFinEquiv.symm
        (finProdFinEquiv.symm (mpcVarEquiv T nu nx (b, Sum.inl i))).2)).1
    rw [Equiv.apply_symm_apply finSumFinEquiv]
  refine (Nat.div_add_mod (mpcVarEquiv T nu nx (b, Sum.inl i)).1 (nu + nx)).symm.trans ?_
  rw [show (mpcVarEquiv T nu nx (b, Sum.inl i)).1 / (nu + nx) = b.1 from h1, hmod, h2]

private lemma mpcVarEquiv_inr_val (T nu nx : ℕ) (b : Fin T) (i : Fin nx) :
    (mpcVarEquiv T nu nx (b, Sum.inr i)).1 = (nu + nx) * b.1 + (nu + i.1) := by
  have hs := Equiv.symm_apply_apply (mpcVarEquiv T nu nx) (b, Sum.inr i)
  have h1 : ((mpcVarEquiv T nu nx).symm (mpcVarEquiv T nu nx (b, Sum.inr i))).1.1 = b.1 :=
    congrArg (fun p ↦ p.1.1) hs
  have h2 := congrArg (fun p ↦ (finSumFinEquiv p.2).1) hs
  simp only [finSumFinEquiv_apply_right, Fin.val_natAdd] at h2
  have hmod : (mpcVarEquiv T nu nx (b, Sum.inr i)).1 % (nu + nx) =
      (finSumFinEquiv ((mpcVarEquiv T nu nx).symm (mpcVarEquiv T nu nx (b, Sum.inr i))).2).1 := by
    change ((finProdFinEquiv.symm (mpcVarEquiv T nu nx (b, Sum.inr i))).2).1 =
      (finSumFinEquiv (finSumFinEquiv.symm
        (finProdFinEquiv.symm (mpcVarEquiv T nu nx (b, Sum.inr i))).2)).1
    rw [Equiv.apply_symm_apply finSumFinEquiv]
  refine (Nat.div_add_mod (mpcVarEquiv T nu nx (b, Sum.inr i)).1 (nu + nx)).symm.trans ?_
  rw [show (mpcVarEquiv T nu nx (b, Sum.inr i)).1 / (nu + nx) = b.1 from h1, hmod, h2]

private lemma mpcVarEquiv_symm_snd_lt {T nu nx : ℕ} (row : Fin (T * (nu + nx)))
    (hrem : row.1 % (nu + nx) < nu) :
    ((mpcVarEquiv T nu nx).symm row).2 = Sum.inl ⟨row.1 % (nu + nx), hrem⟩ :=
  finSumFinEquiv.injective (by
    change finSumFinEquiv (finSumFinEquiv.symm (finProdFinEquiv.symm row).2) = _
    rw [Equiv.apply_symm_apply finSumFinEquiv]; rfl)

private lemma mpcVarEquiv_symm_snd_ge {T nu nx : ℕ} (row : Fin (T * (nu + nx)))
    (hrem : nu ≤ row.1 % (nu + nx)) :
    ((mpcVarEquiv T nu nx).symm row).2 =
      Sum.inr ⟨row.1 % (nu + nx) - nu, by
        have hlt := (finProdFinEquiv.symm row).2.2
        change row.1 % (nu + nx) < nu + nx at hlt; omega⟩ :=
  finSumFinEquiv.injective (by
    change finSumFinEquiv (finSumFinEquiv.symm (finProdFinEquiv.symm row).2) = _
    rw [Equiv.apply_symm_apply finSumFinEquiv]; ext
    change row.1 % (nu + nx) = nu + (row.1 % (nu + nx) - nu); omega)

/-- Every entry of `(mpcEqualityMatrixFin A B)ᵀ` strictly below `qrMpcRowEnd nu nx col.1` is
zero. -/
theorem mpcEqualityMatrixFin_transpose_eq_zero_of_row_gt {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    {row : Fin (T * (nu + nx))} {col : Fin (T * nx)} (hgt : qrMpcRowEnd nu nx col.1 < row.1) :
    (mpcEqualityMatrixFin (T := T) A B)ᵀ row col = 0 := by
  simp only [Matrix.transpose_apply, mpcEqualityMatrixFin_def, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  have hnx : 0 < nx := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 col
  have hnunx : 0 < nu + nx := by omega
  have hcol_eq : col.1 = nx * (col.1 / nx) + col.1 % nx := (Nat.div_add_mod col.1 nx).symm
  have hrow_eq : row.1 = (nu + nx) * (row.1 / (nu + nx)) + row.1 % (nu + nx) :=
    (Nat.div_add_mod row.1 (nu + nx)).symm
  have hmul_nu : (col.1 / nx + 1) * nu = (col.1 / nx) * nu + nu := by rw [Nat.add_mul, one_mul]
  have hmul_nunx : (nu + nx) * (col.1 / nx) = nu * (col.1 / nx) + nx * (col.1 / nx) :=
    Nat.add_mul nu nx _
  have hcomm : (col.1 / nx) * nu = nu * (col.1 / nx) := Nat.mul_comm _ _
  rw [qrMpcRowEnd_def] at hgt
  rw [← Prod.mk.eta (p := (mpcEqRowEquiv T nx).symm col),
    ← Prod.mk.eta (p := (mpcVarEquiv T nu nx).symm row)]
  by_cases hrem : row.1 % (nu + nx) < nu
  · rw [mpcVarEquiv_symm_snd_lt row hrem, mpcEqualityMatrix_apply_inl]
    split_ifs with hbk
    · have hbe : row.1 / (nu + nx) = col.1 / nx := congrArg Fin.val hbk
      rw [hbe] at hrow_eq; omega
    · rfl
  · have hge : nu ≤ row.1 % (nu + nx) := Nat.not_lt.mp hrem
    rw [mpcVarEquiv_symm_snd_ge row hge, mpcEqualityMatrix_apply_inr]
    split_ifs with hbk hbk1
    · have hbe : row.1 / (nu + nx) = col.1 / nx := congrArg Fin.val hbk
      rw [hbe] at hrow_eq
      have hne : ((mpcEqRowEquiv T nx).symm col).2 ≠
          ⟨row.1 % (nu + nx) - nu, by have := Nat.mod_lt row.1 hnunx; omega⟩ := fun heq ↦ by
        have hv : col.1 % nx = row.1 % (nu + nx) - nu := congrArg Fin.val heq; omega
      simp [hne]
    · have hbe1 : row.1 / (nu + nx) + 1 = col.1 / nx := hbk1
      have hmul_step : (nu + nx) * (row.1 / (nu + nx)) + (nu + nx) = (nu + nx) * (col.1 / nx) := by
        have h1 := Nat.mul_add (nu + nx) (row.1 / (nu + nx)) 1
        rw [mul_one] at h1; rw [← h1, hbe1]
      have hmod_lt := Nat.mod_lt row.1 hnunx; omega
    · rfl

/-- The pivot entry at row `qrMpcRowEnd nu nx col.1` of `(mpcEqualityMatrixFin A B)ᵀ` is `-1`. -/
theorem mpcEqualityMatrixFin_transpose_rowEnd_eq_neg_one {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (col : Fin (T * nx)) :
    (mpcEqualityMatrixFin (T := T) A B)ᵀ ⟨qrMpcRowEnd nu nx col.1, qrMpcRowEnd_lt col.2⟩ col =
      -1 := by
  simp only [Matrix.transpose_apply, mpcEqualityMatrixFin_def, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  have hnx : 0 < nx := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 col
  have hnunx : 0 < nu + nx := by omega
  have hcol_eq : col.1 = nx * (col.1 / nx) + col.1 % nx := (Nat.div_add_mod col.1 nx).symm
  have hrem_lt : nu + col.1 % nx < nu + nx := Nat.add_lt_add_left (Nat.mod_lt col.1 hnx) nu
  have hrow_id : qrMpcRowEnd nu nx col.1 = (nu + nx) * (col.1 / nx) + (nu + col.1 % nx) := by
    rw [qrMpcRowEnd_def]; nlinarith
  have hdiv : qrMpcRowEnd nu nx col.1 / (nu + nx) = col.1 / nx := by
    rw [hrow_id, Nat.mul_add_div hnunx, Nat.div_eq_of_lt hrem_lt, add_zero]
  have hmod : qrMpcRowEnd nu nx col.1 % (nu + nx) = nu + col.1 % nx := by
    rw [hrow_id, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  let rowFin : Fin (T * (nu + nx)) := ⟨qrMpcRowEnd nu nx col.1, qrMpcRowEnd_lt col.2⟩
  have hge : nu ≤ rowFin.1 % (nu + nx) := by simp only [rowFin, hmod]; omega
  rw [← Prod.mk.eta (p := (mpcEqRowEquiv T nx).symm col),
    ← Prod.mk.eta (p := (mpcVarEquiv T nu nx).symm rowFin),
    mpcVarEquiv_symm_snd_ge rowFin hge, mpcEqualityMatrix_apply_inr]
  have hbk : ((mpcVarEquiv T nu nx).symm rowFin).1 = ((mpcEqRowEquiv T nx).symm col).1 := by
    ext; change rowFin.1 / (nu + nx) = col.1 / nx; simp only [rowFin, hdiv]
  have hidx : ((mpcEqRowEquiv T nx).symm col).2 =
      ⟨rowFin.1 % (nu + nx) - nu, by
        have hlt := Nat.mod_lt col.1 hnx; simp only [rowFin, hmod]; omega⟩ := by
    ext; change col.1 % nx = rowFin.1 % (nu + nx) - nu; simp only [rowFin, hmod]; omega
  split_ifs; simp [hidx, Matrix.one_apply]

/-- Every entry of `(mpcEqualityMatrixFin A B)ᵀ` in column `col` (stage `k = col.1 / nx ≥ 1`) at a
row strictly above stage `k - 1` (`row.1 < (k - 1) * (nu + nx)`) is zero. -/
theorem mpcEqualityMatrixFin_transpose_eq_zero_of_block_lt {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    {row : Fin (T * (nu + nx))} {col : Fin (T * nx)}
    (hk1 : 1 ≤ col.1 / nx) (hlt : row.1 < (col.1 / nx - 1) * (nu + nx)) :
    (mpcEqualityMatrixFin (T := T) A B)ᵀ row col = 0 := by
  simp only [Matrix.transpose_apply, mpcEqualityMatrixFin_def, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  have hb_lt : row.1 / (nu + nx) < col.1 / nx - 1 :=
    Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hlt)
  rw [← Prod.mk.eta (p := (mpcEqRowEquiv T nx).symm col),
    ← Prod.mk.eta (p := (mpcVarEquiv T nu nx).symm row)]
  by_cases hrem : row.1 % (nu + nx) < nu
  · rw [mpcVarEquiv_symm_snd_lt row hrem, mpcEqualityMatrix_apply_inl]
    split_ifs with hbk
    · have hv : row.1 / (nu + nx) = col.1 / nx := congrArg Fin.val hbk; omega
    · rfl
  · rw [mpcVarEquiv_symm_snd_ge row (Nat.not_lt.mp hrem), mpcEqualityMatrix_apply_inr]
    split_ifs with hbk hbk1
    · have hv : row.1 / (nu + nx) = col.1 / nx := congrArg Fin.val hbk; omega
    · have hv : row.1 / (nu + nx) + 1 = col.1 / nx := hbk1; omega
    · rfl

/-- Single planar Givens rotation update `(Q, R) ↦ (Q * Gᵀ, G * R)` annihilating `R q col`
against `R p col` (`algo:QRmod`, Steps 3.4.2–3.4.5). -/
noncomputable def qrMpcGivensStep {m n : ℕ} (p q : Fin m) (col : Fin n)
    (state : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin n) ℝ :=
  let c := Matrix.givensCos (state.2 p col) (state.2 q col)
  let s := Matrix.givensSin (state.2 p col) (state.2 q col)
  let G := Matrix.givensMatrix p q c s
  (state.1 * Gᵀ, G * state.2)

/-- Definitional unfolding of `qrMpcGivensStep`. -/
theorem qrMpcGivensStep_def {m n : ℕ} (p q : Fin m) (col : Fin n)
    (state : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin n) ℝ) :
    qrMpcGivensStep p q col state =
      let c := Matrix.givensCos (state.2 p col) (state.2 q col)
      let s := Matrix.givensSin (state.2 p col) (state.2 q col)
      let G := Matrix.givensMatrix p q c s
      (state.1 * Gᵀ, G * state.2) := rfl

private lemma qrMpcGivensStep_preserves_unitary_and_prod {m n : ℕ} {p q : Fin m} (hpq : p ≠ q)
    (col : Fin n) {C : Matrix (Fin m) (Fin n) ℝ}
    {state : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin n) ℝ}
    (hQ : state.1 ∈ Matrix.unitaryGroup (Fin m) ℝ) (hprod : C = state.1 * state.2) :
    (qrMpcGivensStep p q col state).1 ∈ Matrix.unitaryGroup (Fin m) ℝ ∧
      C = (qrMpcGivensStep p q col state).1 * (qrMpcGivensStep p q col state).2 := by
  dsimp only [qrMpcGivensStep]
  set G := Matrix.givensMatrix p q
    (Matrix.givensCos (state.2 p col) (state.2 q col))
    (Matrix.givensSin (state.2 p col) (state.2 q col))
  have hG : G ∈ Matrix.unitaryGroup (Fin m) ℝ :=
    Matrix.givensMatrix_mem_unitaryGroup hpq (Matrix.norm_sq_givensCos_add_norm_sq_givensSin _ _)
  have hGTG : Gᵀ * G = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hG
  have hGT : Gᵀ ∈ Matrix.unitaryGroup (Fin m) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    exact hGTG
  refine ⟨Submonoid.mul_mem _ hQ hGT, ?_⟩
  rw [hprod, Matrix.mul_assoc, ← Matrix.mul_assoc Gᵀ G, hGTG, Matrix.one_mul]

private lemma sum_univ_erase_two {m : ℕ} {p q : Fin m} (hpq : p ≠ q) (f : Fin m → ℝ) :
    ∑ r : Fin m, f r = f p + f q + ∑ r ∈ (Finset.univ.erase p).erase q, f r := by
  have h1 := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ p)).symm
  have h2 := (Finset.add_sum_erase (Finset.univ.erase p) f
    (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)).symm
  linarith

private lemma givensMatrix_mul_apply_p {m n : ℕ} {p q : Fin m} (hpq : p ≠ q) (c s : ℝ)
    (R : Matrix (Fin m) (Fin n) ℝ) (col : Fin n) :
    (Matrix.givensMatrix p q c s * R) p col = c * R p col + s * R q col := by
  rw [Matrix.mul_apply, sum_univ_erase_two hpq,
    Matrix.givensMatrix_apply_pp, Matrix.givensMatrix_apply_pq hpq]
  have h0 : ∑ r ∈ (Finset.univ.erase p).erase q,
      Matrix.givensMatrix p q c s p r * R r col = 0 := Finset.sum_eq_zero fun r hr ↦ by
    have hrq := (Finset.mem_erase.mp hr).1
    have hrp := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    rw [Matrix.givensMatrix_apply_of_ne_col hrp hrq]; split_ifs with h
    · exact absurd h.symm hrp
    · ring
  linarith

private lemma givensMatrix_mul_apply_q {m n : ℕ} {p q : Fin m} (hpq : p ≠ q) (c s : ℝ)
    (R : Matrix (Fin m) (Fin n) ℝ) (col : Fin n) :
    (Matrix.givensMatrix p q c s * R) q col = -s * R p col + c * R q col := by
  rw [Matrix.mul_apply, sum_univ_erase_two hpq, Matrix.givensMatrix_apply_qp hpq,
    Matrix.givensMatrix_apply_qq hpq, star_trivial c, star_trivial s]
  have h0 : ∑ r ∈ (Finset.univ.erase p).erase q,
      Matrix.givensMatrix p q c s q r * R r col = 0 := Finset.sum_eq_zero fun r hr ↦ by
    have hrq := (Finset.mem_erase.mp hr).1
    have hrp := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    rw [Matrix.givensMatrix_apply_of_ne_col hrp hrq]; split_ifs with h
    · exact absurd h.symm hrq
    · ring
  linarith

private lemma givensMatrix_mul_apply_other {m n : ℕ} {p q r : Fin m} (hrp : r ≠ p) (hrq : r ≠ q)
    (c s : ℝ) (R : Matrix (Fin m) (Fin n) ℝ) (col : Fin n) :
    (Matrix.givensMatrix p q c s * R) r col = R r col := by
  rw [Matrix.mul_apply, Finset.sum_eq_single r]
  · rw [Matrix.givensMatrix_apply_of_ne_row hrp hrq]; split_ifs with h <;> simp_all
  · intro k _ hkr; rw [Matrix.givensMatrix_apply_of_ne_row hrp hrq]
    split_ifs with h
    · exact absurd h.symm hkr
    · ring
  · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma givensMatrix_mul_eq_of_zero {m n : ℕ} {p q : Fin m} (hpq : p ≠ q) (c s : ℝ)
    {R : Matrix (Fin m) (Fin n) ℝ} {col : Fin n} (hRp : R p col = 0) (hRq : R q col = 0)
    (r : Fin m) : (Matrix.givensMatrix p q c s * R) r col = R r col := by
  by_cases hrp : r = p
  · subst hrp; rw [givensMatrix_mul_apply_p hpq, hRp, hRq]; ring
  · by_cases hrq : r = q
    · subst hrq; rw [givensMatrix_mul_apply_q hpq, hRp, hRq]; ring
    · exact givensMatrix_mul_apply_other hrp hrq c s R col

private lemma mul_givensMatrix_transpose_apply_p {m : ℕ} {p q : Fin m} (hpq : p ≠ q) (c s : ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (row : Fin m) :
    (Q * (Matrix.givensMatrix p q c s)ᵀ) row p = c * Q row p + s * Q row q := by
  rw [Matrix.mul_apply, sum_univ_erase_two hpq, Matrix.transpose_apply, Matrix.transpose_apply,
    Matrix.givensMatrix_apply_pp, Matrix.givensMatrix_apply_pq hpq]
  have h0 : ∑ k ∈ (Finset.univ.erase p).erase q,
      Q row k * (Matrix.givensMatrix p q c s)ᵀ k p = 0 := Finset.sum_eq_zero fun k hk ↦ by
    have hkq := (Finset.mem_erase.mp hk).1
    have hkp := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [Matrix.transpose_apply, Matrix.givensMatrix_apply_of_ne_col hkp hkq]
    split_ifs with h <;> simp_all
  linarith [mul_comm (Q row p) c, mul_comm (Q row q) s]

private lemma mul_givensMatrix_transpose_apply_q {m : ℕ} {p q : Fin m} (hpq : p ≠ q) (c s : ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (row : Fin m) :
    (Q * (Matrix.givensMatrix p q c s)ᵀ) row q = -s * Q row p + c * Q row q := by
  rw [Matrix.mul_apply, sum_univ_erase_two hpq, Matrix.transpose_apply, Matrix.transpose_apply,
    Matrix.givensMatrix_apply_qp hpq, Matrix.givensMatrix_apply_qq hpq,
    star_trivial c, star_trivial s]
  have h0 : ∑ k ∈ (Finset.univ.erase p).erase q,
      Q row k * (Matrix.givensMatrix p q c s)ᵀ k q = 0 := Finset.sum_eq_zero fun k hk ↦ by
    have hkq := (Finset.mem_erase.mp hk).1
    have hkp := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [Matrix.transpose_apply, Matrix.givensMatrix_apply_of_ne_col hkp hkq]
    split_ifs with h <;> simp_all
  linarith [mul_comm (Q row p) (-s), mul_comm (Q row q) c]

private lemma mul_givensMatrix_transpose_apply_other {m : ℕ} {p q col : Fin m}
    (hcp : col ≠ p) (hcq : col ≠ q) (c s : ℝ) (Q : Matrix (Fin m) (Fin m) ℝ) (row : Fin m) :
    (Q * (Matrix.givensMatrix p q c s)ᵀ) row col = Q row col := by
  rw [Matrix.mul_apply, Finset.sum_eq_single col]
  · rw [Matrix.transpose_apply, Matrix.givensMatrix_apply_of_ne_row hcp hcq]
    split_ifs with h <;> simp_all
  · intro k _ hk; rw [Matrix.transpose_apply, Matrix.givensMatrix_apply_of_ne_row hcp hcq]
    split_ifs with h <;> simp_all
  · intro hc; exact absurd (Finset.mem_univ col) hc

private lemma mul_givensMatrix_transpose_eq_of_zero {m : ℕ} {p q : Fin m} (hpq : p ≠ q) (c s : ℝ)
    {Q : Matrix (Fin m) (Fin m) ℝ} {row : Fin m} (hQp : Q row p = 0) (hQq : Q row q = 0)
    (col : Fin m) : (Q * (Matrix.givensMatrix p q c s)ᵀ) row col = Q row col := by
  by_cases hcp : col = p
  · subst hcp; rw [mul_givensMatrix_transpose_apply_p hpq, hQp, hQq]; ring
  · by_cases hcq : col = q
    · subst hcq; rw [mul_givensMatrix_transpose_apply_q hpq, hQp, hQq]; ring
    · exact mul_givensMatrix_transpose_apply_other hcp hcq c s Q row

/-- Step `s` (`0 ≤ s < (j / nx + 1) * nu`) of the downward Givens sweep on column `j`. -/
noncomputable def qrMpcSweepStep (T nx nu : ℕ) (j : Fin (T * nx)) (s : ℕ)
    (state : Matrix (Fin (T * (nu + nx))) (Fin (T * (nu + nx))) ℝ ×
      Matrix (Fin (T * (nu + nx))) (Fin (T * nx)) ℝ) :
    Matrix (Fin (T * (nu + nx))) (Fin (T * (nu + nx))) ℝ ×
      Matrix (Fin (T * (nu + nx))) (Fin (T * nx)) ℝ :=
  let qVal := qrMpcRowEnd nu nx j.1 - s
  let pVal := qVal - 1
  have hq : qVal < T * (nu + nx) := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (qrMpcRowEnd_lt j.2)
  have hp : pVal < T * (nu + nx) := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hq
  qrMpcGivensStep ⟨pVal, hp⟩ ⟨qVal, hq⟩ j state

/-- Downward Givens sweep for column `j` (`i` running downward from `qrMpcRowEnd nu nx j.1` down to
`j.1 + 1`, `algo:QRmod`, Step 3.4). -/
noncomputable def qrMpcColSweep (T nx nu : ℕ) (j : Fin (T * nx))
    (state : Matrix (Fin (T * (nu + nx))) (Fin (T * (nu + nx))) ℝ ×
      Matrix (Fin (T * (nu + nx))) (Fin (T * nx)) ℝ) :
    Matrix (Fin (T * (nu + nx))) (Fin (T * (nu + nx))) ℝ ×
      Matrix (Fin (T * (nu + nx))) (Fin (T * nx)) ℝ :=
  qrMpcIterate (qrMpcSweepStep T nx nu j) state ((j.1 / nx + 1) * nu)

/-- Definitional unfolding of `qrMpcColSweep`. -/
theorem qrMpcColSweep_def (T nx nu : ℕ) (j : Fin (T * nx))
    (state : Matrix (Fin (T * (nu + nx))) (Fin (T * (nu + nx))) ℝ ×
      Matrix (Fin (T * (nu + nx))) (Fin (T * nx)) ℝ) :
    qrMpcColSweep T nx nu j state =
      qrMpcIterate (qrMpcSweepStep T nx nu j) state ((j.1 / nx + 1) * nu) := rfl

private lemma qrMpcColSweep_ind {T nx nu : ℕ} (j : Fin (T * nx))
    (P : ℕ → Matrix (Fin (T * (nu + nx))) (Fin (T * (nu + nx))) ℝ →
         Matrix (Fin (T * (nu + nx))) (Fin (T * nx)) ℝ → Prop)
    (hstep : ∀ (s : ℕ) (_hs : s < (j.1 / nx + 1) * nu)
      (p q : Fin (T * (nu + nx)))
      (_hp_val : p.1 = qrMpcRowEnd nu nx j.1 - s - 1)
      (_hq_val : q.1 = qrMpcRowEnd nu nx j.1 - s)
      (_hpq : p ≠ q) (_hp_ge : j.1 ≤ p.1) (_hq_le : q.1 ≤ qrMpcRowEnd nu nx j.1)
      (Q : Matrix (Fin (T * (nu + nx))) (Fin (T * (nu + nx))) ℝ)
      (R : Matrix (Fin (T * (nu + nx))) (Fin (T * nx)) ℝ),
      P s Q R → P (s + 1) (qrMpcGivensStep p q j (Q, R)).1 (qrMpcGivensStep p q j (Q, R)).2)
    (Q : Matrix (Fin (T * (nu + nx))) (Fin (T * (nu + nx))) ℝ)
    (R : Matrix (Fin (T * (nu + nx))) (Fin (T * nx)) ℝ) (h0 : P 0 Q R) :
    P ((j.1 / nx + 1) * nu)
      (qrMpcColSweep T nx nu j (Q, R)).1 (qrMpcColSweep T nx nu j (Q, R)).2 := by
  rw [qrMpcColSweep_def]
  suffices h : ∀ s ≤ (j.1 / nx + 1) * nu,
      P s (qrMpcIterate (qrMpcSweepStep T nx nu j) (Q, R) s).1
          (qrMpcIterate (qrMpcSweepStep T nx nu j) (Q, R) s).2 from h _ le_rfl
  intro s hs
  induction s with
  | zero => exact h0
  | succ s ih =>
    dsimp only [qrMpcIterate, qrMpcSweepStep]
    have hpq : (⟨qrMpcRowEnd nu nx j.1 - s - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _)
          (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (qrMpcRowEnd_lt j.2))⟩ :
        Fin (T * (nu + nx))) ≠
      ⟨qrMpcRowEnd nu nx j.1 - s, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (qrMpcRowEnd_lt j.2)⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp only [qrMpcRowEnd] at hv; omega
    exact hstep s hs _ _ rfl rfl hpq (by dsimp only [qrMpcRowEnd]; omega) (Nat.sub_le _ _) _ _
      (ih (Nat.le_of_succ_le hs))

/-- Complete `QR-MPC` Givens sweep (`algo:QRmod`) over columns `j = 0, ..., T * nx - 1`,
initialized at `(Q₀, R₀) = (1, (mpcEqualityMatrixFin A B)ᵀ)`. -/
noncomputable def qrMpcLoop (T nx nu : ℕ) (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) :
    Matrix (Fin (T * (nu + nx))) (Fin (T * (nu + nx))) ℝ ×
      Matrix (Fin (T * (nu + nx))) (Fin (T * nx)) ℝ :=
  qrMpcIterate (fun j st ↦ if hj : j < T * nx then qrMpcColSweep T nx nu ⟨j, hj⟩ st else st)
    (1, (mpcEqualityMatrixFin (T := T) A B)ᵀ) (T * nx)

/-- Definitional unfolding of `qrMpcLoop`. -/
theorem qrMpcLoop_def (T nx nu : ℕ) (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) :
    qrMpcLoop T nx nu A B =
      qrMpcIterate (fun j st ↦ if hj : j < T * nx then qrMpcColSweep T nx nu ⟨j, hj⟩ st else st)
        (1, (mpcEqualityMatrixFin (T := T) A B)ᵀ) (T * nx) := rfl

/-- Orthogonal factor `Q ∈ O(T(n_u + n_x))` produced by `qrMpcLoop`. -/
noncomputable def qrMpcQ (T nx nu : ℕ) (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) :
    Matrix (Fin (T * (nu + nx))) (Fin (T * (nu + nx))) ℝ := (qrMpcLoop T nx nu A B).1

/-- Definitional unfolding of `qrMpcQ`. -/
theorem qrMpcQ_def (T nx nu : ℕ) (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) :
    qrMpcQ T nx nu A B = (qrMpcLoop T nx nu A B).1 := rfl

/-- Upper-trapezoidal factor `R ∈ ℝ^{(T(n_u + n_x)) × (T n_x)}` produced by `qrMpcLoop`. -/
noncomputable def qrMpcR (T nx nu : ℕ) (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) :
    Matrix (Fin (T * (nu + nx))) (Fin (T * nx)) ℝ := (qrMpcLoop T nx nu A B).2

/-- Definitional unfolding of `qrMpcR`. -/
theorem qrMpcR_def (T nx nu : ℕ) (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) :
    qrMpcR T nx nu A B = (qrMpcLoop T nx nu A B).2 := rfl

private lemma qrMpcLoop_prefix_ind {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (P : ℕ → Matrix (Fin (T * (nu + nx))) (Fin (T * (nu + nx))) ℝ →
         Matrix (Fin (T * (nu + nx))) (Fin (T * nx)) ℝ → Prop)
    (h0 : P 0 1 (mpcEqualityMatrixFin (T := T) A B)ᵀ)
    (hstep : ∀ (j : Fin (T * nx)) Q R, P j.1 Q R →
      P (j.1 + 1) (qrMpcColSweep T nx nu j (Q, R)).1 (qrMpcColSweep T nx nu j (Q, R)).2)
    (hpure : ∀ m (_hm : ¬ m < T * nx) Q R, P m Q R → P (m + 1) Q R) (m : ℕ) :
    P m
      (qrMpcIterate (fun j st ↦ if hj : j < T * nx then qrMpcColSweep T nx nu ⟨j, hj⟩ st else st)
        (1, (mpcEqualityMatrixFin (T := T) A B)ᵀ) m).1
      (qrMpcIterate (fun j st ↦ if hj : j < T * nx then qrMpcColSweep T nx nu ⟨j, hj⟩ st else st)
        (1, (mpcEqualityMatrixFin (T := T) A B)ᵀ) m).2 := by
  induction m with
  | zero => exact h0
  | succ m ih =>
    dsimp only [qrMpcIterate]; split_ifs with hm
    · exact hstep ⟨m, hm⟩ _ _ ih
    · exact hpure m hm _ _ ih

private lemma qrMpcLoop_ind {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (P : ℕ → Matrix (Fin (T * (nu + nx))) (Fin (T * (nu + nx))) ℝ →
         Matrix (Fin (T * (nu + nx))) (Fin (T * nx)) ℝ → Prop)
    (h0 : P 0 1 (mpcEqualityMatrixFin (T := T) A B)ᵀ)
    (hstep : ∀ (j : Fin (T * nx)) Q R, P j.1 Q R →
      P (j.1 + 1) (qrMpcColSweep T nx nu j (Q, R)).1 (qrMpcColSweep T nx nu j (Q, R)).2)
    (hpure : ∀ m (_hm : ¬ m < T * nx) Q R, P m Q R → P (m + 1) Q R) :
    P (T * nx) (qrMpcQ T nx nu A B) (qrMpcR T nx nu A B) :=
  qrMpcLoop_prefix_ind A B P h0 hstep hpure (T * nx)

private lemma qrMpcLoop_unitary_and_factorization (T nx nu : ℕ)
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) :
    qrMpcQ T nx nu A B ∈ Matrix.unitaryGroup (Fin (T * (nu + nx))) ℝ ∧
      (mpcEqualityMatrixFin (T := T) A B)ᵀ = qrMpcQ T nx nu A B * qrMpcR T nx nu A B :=
  qrMpcLoop_ind A B
    (fun _ Q R ↦ Q ∈ Matrix.unitaryGroup _ ℝ ∧ (mpcEqualityMatrixFin (T := T) A B)ᵀ = Q * R)
    ⟨Submonoid.one_mem _, (Matrix.one_mul _).symm⟩
    (fun j Q R ih ↦ qrMpcColSweep_ind j
      (fun _ Q R ↦ Q ∈ Matrix.unitaryGroup _ ℝ ∧ (mpcEqualityMatrixFin (T := T) A B)ᵀ = Q * R)
      (fun _ _ _ _ _ _ hpq _ _ _ _ h ↦ qrMpcGivensStep_preserves_unitary_and_prod hpq _ h.1 h.2)
      Q R ih)
    (fun _ _ _ _ h ↦ h)

/-- **Orthogonality of `qrMpcQ`**: `qrMpcQ T nx nu A B ∈ Matrix.unitaryGroup _ ℝ`. -/
theorem qrMpcQ_mem_unitaryGroup (T nx nu : ℕ) (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) :
    qrMpcQ T nx nu A B ∈ Matrix.unitaryGroup (Fin (T * (nu + nx))) ℝ :=
  (qrMpcLoop_unitary_and_factorization T nx nu A B).1

/-- **Exact QR factorization identity (`algo:QRmod`)**:
`(mpcEqualityMatrixFin A B)ᵀ = qrMpcQ * qrMpcR`. -/
theorem qrMpcLoop_factorization (T nx nu : ℕ) (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) :
    (mpcEqualityMatrixFin (T := T) A B)ᵀ = qrMpcQ T nx nu A B * qrMpcR T nx nu A B :=
  (qrMpcLoop_unitary_and_factorization T nx nu A B).2

private lemma qrMpcColSweep_col_invariant {T nx nu : ℕ} (j : Fin (T * nx))
    {R : Matrix (Fin (T * (nu + nx))) (Fin (T * nx)) ℝ}
    (hR_prev : ∀ (col : Fin (T * nx)) (row : Fin (T * (nu + nx))),
      col.1 < j.1 → col.1 < row.1 → R row col = 0)
    (hR_bound : ∀ (col : Fin (T * nx)) (row : Fin (T * (nu + nx))),
      j.1 ≤ col.1 → qrMpcRowEnd nu nx col.1 < row.1 → R row col = 0)
    (Q : Matrix (Fin (T * (nu + nx))) (Fin (T * (nu + nx))) ℝ) :
    let R' := (qrMpcColSweep T nx nu j (Q, R)).2
    (∀ (col : Fin (T * nx)) (row : Fin (T * (nu + nx))), col.1 < j.1 → R' row col = R row col) ∧
    (∀ row : Fin (T * (nu + nx)), j.1 < row.1 → R' row j = 0) ∧
    (0 < nu → 0 ≤ R' ⟨j.1, Nat.lt_of_lt_of_le j.2 (mpcEqualityMatrixFin_dim_le T nu nx)⟩ j) ∧
    (∀ (col : Fin (T * nx)) (row : Fin (T * (nu + nx))),
      j.1 + 1 ≤ col.1 → qrMpcRowEnd nu nx col.1 < row.1 → R' row col = 0) := by
  have hinv := qrMpcColSweep_ind j
    (fun s _ R_s ↦
      (∀ (col : Fin (T * nx)) (row : Fin (T * (nu + nx))), col.1 < j.1 → R_s row col = R row col) ∧
      (∀ row : Fin (T * (nu + nx)), qrMpcRowEnd nu nx j.1 - s < row.1 → R_s row j = 0) ∧
      (∀ (col : Fin (T * nx)) (row : Fin (T * (nu + nx))),
        j.1 + 1 ≤ col.1 → qrMpcRowEnd nu nx col.1 < row.1 → R_s row col = 0))
    (fun s _ p q hp_val hq_val hpq hp_ge _ _ R_s ⟨hprev_s, hj_s, htail_s⟩ ↦ by
      dsimp only [qrMpcGivensStep]
      refine ⟨fun col row hcol ↦ ?_, fun row hrow ↦ ?_, fun col row hcol hrow ↦ ?_⟩
      · rw [givensMatrix_mul_eq_of_zero hpq _ _
          (by rw [hprev_s col _ hcol]; exact hR_prev col _ hcol (by omega))
          (by rw [hprev_s col _ hcol]; exact hR_prev col _ hcol (by omega)), hprev_s col row hcol]
      · by_cases hrq : row = q
        · subst hrq; rw [givensMatrix_mul_apply_q hpq]
          simpa using Matrix.neg_star_givensSin_mul_add_star_givensCos_mul (R_s p j) (R_s row j)
        · have hrp : row ≠ p := fun h ↦ by subst h; omega
          rw [givensMatrix_mul_apply_other hrp hrq, hj_s row (by omega)]
      · have hq_le_end : q.1 ≤ qrMpcRowEnd nu nx col.1 := by
          have hk : j.1 / nx ≤ col.1 / nx := Nat.div_le_div_right (c := nx) (by omega)
          have hmul : (j.1 / nx + 1) * nu ≤ (col.1 / nx + 1) * nu :=
            Nat.mul_le_mul_right nu (Nat.add_le_add_right hk 1)
          rw [hq_val, qrMpcRowEnd_def, qrMpcRowEnd_def]; omega
        rw [givensMatrix_mul_apply_other
          (fun h ↦ by have := congrArg Fin.val h; omega)
          (fun h ↦ by have := congrArg Fin.val h; omega), htail_s col row hcol hrow])
    Q R ⟨fun _ _ _ ↦ rfl, fun row hrow ↦ hR_bound j row le_rfl (by simpa using hrow),
      fun col row hcol hrow ↦ hR_bound col row (by omega) hrow⟩
  obtain ⟨hprev_end, hj_end, htail_end⟩ := hinv
  have hend_sub : qrMpcRowEnd nu nx j.1 - (j.1 / nx + 1) * nu = j.1 := by
    rw [qrMpcRowEnd_def]; omega
  refine ⟨hprev_end, fun row hrow ↦ hj_end row (by omega), fun hnu ↦ ?_, htail_end⟩
  set nSteps := (j.1 / nx + 1) * nu
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, nSteps = s₀ + 1 :=
    ⟨nSteps - 1, (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) hnu)).symm⟩
  rw [qrMpcColSweep_def]
  change 0 ≤ (qrMpcIterate (qrMpcSweepStep T nx nu j) (Q, R) nSteps).2
    ⟨j.1, Nat.lt_of_lt_of_le j.2 (mpcEqualityMatrixFin_dim_le T nu nx)⟩ j
  rw [hs₀]; dsimp only [qrMpcIterate, qrMpcSweepStep, qrMpcGivensStep]
  set qVal := qrMpcRowEnd nu nx j.1 - s₀
  set pVal := qVal - 1
  have hq : qVal < T * (nu + nx) := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (qrMpcRowEnd_lt j.2)
  have hp : pVal < T * (nu + nx) := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hq
  have hp_eq : (⟨j.1, Nat.lt_of_lt_of_le j.2 (mpcEqualityMatrixFin_dim_le T nu nx)⟩ :
      Fin (T * (nu + nx))) = ⟨pVal, hp⟩ := by
    ext; dsimp [pVal, qVal]; rw [qrMpcRowEnd_def]; dsimp [nSteps] at hs₀; omega
  have hpq : (⟨pVal, hp⟩ : Fin (T * (nu + nx))) ≠ ⟨qVal, hq⟩ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [pVal, qVal] at hv; rw [qrMpcRowEnd_def] at hv; omega
  rw [hp_eq, givensMatrix_mul_apply_p hpq, Matrix.givensCos_mul_add_givensSin_mul]
  exact Real.sqrt_nonneg _

private lemma qrMpcLoop_prefix_triangular (T nx nu : ℕ)
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) (m : ℕ) :
    let R_m := (qrMpcIterate
      (fun j st ↦ if hj : j < T * nx then qrMpcColSweep T nx nu ⟨j, hj⟩ st else st)
      (1, (mpcEqualityMatrixFin (T := T) A B)ᵀ) m).2
    (∀ (col : Fin (T * nx)) (row : Fin (T * (nu + nx))),
      col.1 < m → col.1 < row.1 → R_m row col = 0) ∧
    (0 < nu → ∀ col : Fin (T * nx), col.1 < m →
      0 ≤ R_m ⟨col.1, Nat.lt_of_lt_of_le col.2 (mpcEqualityMatrixFin_dim_le T nu nx)⟩ col) ∧
    (∀ (col : Fin (T * nx)) (row : Fin (T * (nu + nx))),
      m ≤ col.1 → qrMpcRowEnd nu nx col.1 < row.1 → R_m row col = 0) :=
  qrMpcLoop_prefix_ind A B
    (fun k _ R_k ↦
      (∀ (col : Fin (T * nx)) (row : Fin (T * (nu + nx))),
        col.1 < k → col.1 < row.1 → R_k row col = 0) ∧
      (0 < nu → ∀ col : Fin (T * nx), col.1 < k →
        0 ≤ R_k ⟨col.1, Nat.lt_of_lt_of_le col.2 (mpcEqualityMatrixFin_dim_le T nu nx)⟩ col) ∧
      (∀ (col : Fin (T * nx)) (row : Fin (T * (nu + nx))),
        k ≤ col.1 → qrMpcRowEnd nu nx col.1 < row.1 → R_k row col = 0))
    ⟨fun _ _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ _ hgt ↦ mpcEqualityMatrixFin_transpose_eq_zero_of_row_gt A B hgt⟩
    (fun j Q _ ⟨htri, hdiag, hbound⟩ ↦ by
      obtain ⟨hprev, hcol_m, hdiag_m, htail⟩ := qrMpcColSweep_col_invariant j htri hbound Q
      refine ⟨fun col row hcol hrow ↦ ?_, fun hnu col hcol ↦ ?_, htail⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hcol with hlt | heq
        · rw [hprev col row hlt]; exact htri col row hlt hrow
        · have hcj : col = j := Fin.ext heq; subst hcj; exact hcol_m row hrow
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hcol with hlt | heq
        · rw [hprev col _ hlt]; exact hdiag hnu col hlt
        · have hcj : col = j := Fin.ext heq; subst hcj; exact hdiag_m hnu)
    (fun _ hm _ _ ⟨htri, hdiag, hbound⟩ ↦
      ⟨fun col row _ hr ↦ htri col row (by have := col.2; omega) hr,
        fun hnu col _ ↦ hdiag hnu col (by have := col.2; omega),
        fun col row hc hr ↦ hbound col row (by omega) hr⟩) m

/-- **Upper-trapezoidal structure of `qrMpcR` (`algo:QRmod`)**: `qrMpcR T nx nu A B` is upper
trapezoidal (`R_{i, j} = 0` whenever `j < i`). -/
theorem qrMpcR_isUpperTrapezoidal (T nx nu : ℕ) (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) :
    (qrMpcR T nx nu A B).IsUpperTrapezoidal := by
  rw [qrMpcR_def, qrMpcLoop_def, Matrix.isUpperTrapezoidal_iff]
  exact fun row col hlt ↦ (qrMpcLoop_prefix_triangular T nx nu A B (T * nx)).1 col row col.2 hlt

/-- **Nonnegative diagonal entries of `qrMpcR`**: when `0 < nu`, every diagonal entry
`qrMpcR j j` (`j < T * nx`) is nonnegative. -/
theorem qrMpcR_diag_nonneg {T nx nu : ℕ} (hnu : 0 < nu)
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (j : Fin (T * nx)) :
    0 ≤ qrMpcR T nx nu A B (Fin.castLE (mpcEqualityMatrixFin_dim_le T nu nx) j) j := by
  rw [qrMpcR_def, qrMpcLoop_def]
  exact (qrMpcLoop_prefix_triangular T nx nu A B (T * nx)).2.1 hnu j j.2

/-- **Block-lower zero structure of `qrMpcR`**: for stage `k = col.1 / nx ≥ 1`, every entry in
rows `< (k - 1) * nx` is zero. -/
theorem qrMpcR_block_lower_zero {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    {row : Fin (T * (nu + nx))} {col : Fin (T * nx)}
    (hk1 : 1 ≤ col.1 / nx) (hrow : row.1 < (col.1 / nx - 1) * nx) :
    qrMpcR T nx nu A B row col = 0 := by
  have hnx : 0 < nx := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 col
  have hinv := qrMpcLoop_ind A B
    (fun m _ R_m ↦ ∀ (c : Fin (T * nx)) (r : Fin (T * (nu + nx))), 1 ≤ c.1 / nx →
      r.1 < (if m ≤ (c.1 / nx - 1) * nx then (c.1 / nx - 1) * (nu + nx)
             else (c.1 / nx - 1) * nx) → R_m r c = 0)
    (fun _ _ hk hr ↦ by
      simp only [Nat.zero_le, ↓reduceIte] at hr
      exact mpcEqualityMatrixFin_transpose_eq_zero_of_block_lt A B hk hr)
    (fun j Q R ih ↦ qrMpcColSweep_ind j
      (fun _ _ R_s ↦ ∀ (c : Fin (T * nx)) (r : Fin (T * (nu + nx))), 1 ≤ c.1 / nx →
        r.1 < (if j.1 + 1 ≤ (c.1 / nx - 1) * nx then (c.1 / nx - 1) * (nu + nx)
               else (c.1 / nx - 1) * nx) → R_s r c = 0)
      (fun _ _ p q _ hq_val hpq hp_ge _ _ R_s ih' c r hk hr ↦ by
        dsimp only [qrMpcGivensStep]
        by_cases hm_lt : j.1 < (c.1 / nx - 1) * nx
        · have hk_m : j.1 / nx + 1 ≤ c.1 / nx - 1 :=
            Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hm_lt)
          have hq_lt : q.1 < (c.1 / nx - 1) * (nu + nx) := by
            have hmul : (j.1 / nx + 1) * nu ≤ (c.1 / nx - 1) * nu := Nat.mul_le_mul_right nu hk_m
            have h1 := Nat.mul_add (c.1 / nx - 1) nu nx
            rw [hq_val, qrMpcRowEnd_def] at *; omega
          have hcond : j.1 + 1 ≤ (c.1 / nx - 1) * nx := hm_lt
          rw [givensMatrix_mul_eq_of_zero hpq _ _
            (ih' c _ hk (by simp only [hcond, ↓reduceIte]; omega))
            (ih' c _ hk (by simp only [hcond, ↓reduceIte]; exact hq_lt)), ih' c r hk hr]
        · have hle : (c.1 / nx - 1) * nx ≤ j.1 := Nat.not_lt.mp hm_lt
          have hnot : ¬ (j.1 + 1 ≤ (c.1 / nx - 1) * nx) := by omega
          simp only [hnot, ↓reduceIte] at hr
          rw [givensMatrix_mul_apply_other
            (fun h ↦ by subst h; omega) (fun h ↦ by subst h; omega),
            ih' c r hk (by simp only [hnot, ↓reduceIte]; exact hr)])
      Q R (fun c r hk hr ↦ by
        refine ih c r hk ?_
        split_ifs at hr ⊢ with h1 h2
        · exact hr
        · exact lt_of_lt_of_le hr (Nat.mul_le_mul_left (c.1 / nx - 1) (Nat.le_add_left nx nu))
        · omega
        · exact hr))
    (fun m _ _ _ ih c r hk hr ↦ by
      refine ih c r hk ?_
      split_ifs at hr ⊢ with h1 h2
      · exact hr
      · exact lt_of_lt_of_le hr (Nat.mul_le_mul_left (c.1 / nx - 1) (Nat.le_add_left nx nu))
      · omega
      · exact hr) col row hk1
  have hnot_end : ¬ (T * nx ≤ (col.1 / nx - 1) * nx) := by
    have h1 : (col.1 / nx - 1) * nx ≤ (col.1 / nx) * nx := Nat.mul_le_mul_right nx (Nat.sub_le _ _)
    have h2 : nx * (col.1 / nx) ≤ col.1 := Nat.mul_div_le col.1 nx
    have h3 := col.2; nlinarith [Nat.mul_comm nx (col.1 / nx)]
  exact hinv (by simp only [hnot_end, ↓reduceIte]; exact hrow)

/-- Leading square block `R₁ ∈ ℝ^{(T n_x) × (T n_x)}` of `qrMpcR` (`\eqref{eq:r_sparsity}`). -/
noncomputable def qrMpcR₁ (T nx nu : ℕ) (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) : Matrix (Fin (T * nx)) (Fin (T * nx)) ℝ :=
  (qrMpcR T nx nu A B).submatrix (Fin.castLE (mpcEqualityMatrixFin_dim_le T nu nx)) id

/-- Stage-`b` diagonal block `U_b ∈ ℝ^{n_x × n_x}` of `qrMpcR₁` (`\eqref{eq:r_sparsity}`). -/
noncomputable def qrMpcRDiagBlock (T nx nu : ℕ) (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) (b : Fin T) : Matrix (Fin nx) (Fin nx) ℝ :=
  Matrix.of fun i j ↦ qrMpcR₁ T nx nu A B (mpcEqRowEquiv T nx (b, i)) (mpcEqRowEquiv T nx (b, j))

/-- **Block upper-bidiagonal sparsity of `R₁` (`\eqref{eq:r_sparsity}`)**: `qrMpcR₁` vanishes
outside the main block diagonal `(b, b)` and first superdiagonal `(b, b + 1)`, and each diagonal
block `U_b = qrMpcRDiagBlock T nx nu A B b` is upper triangular. -/
theorem qrMpcR₁_isUpperBidiagonal (T nx nu : ℕ) (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) :
    (∀ row col : Fin (T * nx),
      row.1 / nx ≠ col.1 / nx → row.1 / nx + 1 ≠ col.1 / nx → qrMpcR₁ T nx nu A B row col = 0) ∧
    (∀ b : Fin T, (qrMpcRDiagBlock T nx nu A B b).IsUpperTriangular) := by
  refine ⟨fun row col hne1 hne2 ↦ ?_, fun b ⦃i j⦄ hji ↦ ?_⟩
  · have hnx : 0 < nx := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 row
    by_cases hgt : (col : ℕ) / nx < (row : ℕ) / nx
    · have hcol_lt_row : col.1 < row.1 := by
        have h1 : ((col : ℕ) / nx + 1) * nx ≤ ((row : ℕ) / nx) * nx := Nat.mul_le_mul_right nx hgt
        have h2 := Nat.mod_lt col.1 hnx; have h3 := Nat.div_add_mod col.1 nx
        have h4 := Nat.div_add_mod row.1 nx; have h5 := Nat.add_mul ((col : ℕ) / nx) 1 nx
        rw [one_mul] at h5; rw [Nat.mul_comm nx] at h3 h4
        linarith [Nat.zero_le (row.1 % nx)]
      exact Matrix.isUpperTrapezoidal_iff.mp (qrMpcR_isUpperTrapezoidal T nx nu A B) _ _ hcol_lt_row
    · obtain ⟨a, ha⟩ : ∃ a, a = row.1 / nx := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, b = col.1 / nx := ⟨_, rfl⟩
      rw [← ha] at hne1 hne2 hgt
      rw [← hb] at hne1 hne2 hgt
      have hle : a ≤ b := Nat.not_lt.mp hgt
      have hk1 : 1 ≤ b := by omega
      have hab1 : a + 1 ≤ b - 1 := by omega
      have hrow_lt : row.1 < (b - 1) * nx := by
        have h1 : (a + 1) * nx ≤ (b - 1) * nx := Nat.mul_le_mul_right nx hab1
        have h2 := Nat.mod_lt row.1 hnx
        have h3 : nx * a + row.1 % nx = row.1 := ha ▸ Nat.div_add_mod row.1 nx
        have h4 := Nat.add_mul a 1 nx
        rw [one_mul] at h4; rw [Nat.mul_comm nx] at h3; linarith
      exact qrMpcR_block_lower_zero A B (hb ▸ hk1) (hb ▸ hrow_lt)
  · have hji' : j.1 < i.1 := hji
    have hlt : (mpcEqRowEquiv T nx (b, j)).1 < (mpcEqRowEquiv T nx (b, i)).1 := by
      rw [mpcEqRowEquiv_apply_val, mpcEqRowEquiv_apply_val]; omega
    exact Matrix.isUpperTrapezoidal_iff.mp (qrMpcR_isUpperTrapezoidal T nx nu A B) _ _ hlt

/-- Exact column-index upper bound on nonzero entries in row `row` of `Q` after `m` column sweeps
of `qrMpcLoop`. -/
def qrMpcRowColBound (nu nx : ℕ) : ℕ → ℕ → ℕ
  | 0, row => row
  | j + 1, row =>
      let u := qrMpcRowColBound nu nx j row
      if j ≤ u ∧ u < j + (j / nx + 1) * nu then u + 1 else u

private lemma qrMpcRowColBound_le_succ (nu nx j row : ℕ) :
    qrMpcRowColBound nu nx j row ≤ qrMpcRowColBound nu nx (j + 1) row := by
  simp only [qrMpcRowColBound]; split_ifs <;> omega

private lemma qrMpcQ_eq_zero_of_rowColBound_lt {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    {row col : Fin (T * (nu + nx))} (hcol : qrMpcRowColBound nu nx (T * nx) row.1 < col.1) :
    qrMpcQ T nx nu A B row col = 0 :=
  qrMpcLoop_ind A B
    (fun (m : ℕ) (Q_m : Matrix (Fin (T * (nu + nx))) (Fin (T * (nu + nx))) ℝ) _ ↦
      ∀ (r c : Fin (T * (nu + nx))), qrMpcRowColBound nu nx m r.1 < c.1 → Q_m r c = 0)
    (fun r c hc ↦ by simp [show r ≠ c from fun h ↦ by subst h; simp [qrMpcRowColBound] at hc])
    (fun j Q R ih ↦ by
      have hinv := qrMpcColSweep_ind j
        (fun s (Q_s : Matrix (Fin (T * (nu + nx))) (Fin (T * (nu + nx))) ℝ) _ ↦
          ∀ (r : Fin (T * (nu + nx))),
            let u := qrMpcRowColBound nu nx j.1 r.1
            (∀ c : Fin (T * (nu + nx)), qrMpcRowColBound nu nx (j.1 + 1) r.1 < c.1 → Q_s r c = 0) ∧
            (j.1 ≤ u ∧ u < j.1 + (j.1 / nx + 1) * nu →
              ∀ c : Fin (T * (nu + nx)), u < c.1 → c.1 ≤ qrMpcRowEnd nu nx j.1 - s →
                Q_s r c = 0))
        (fun s _ p q hp_val hq_val hpq hp_ge hq_le Q_s _ ih' r ↦ by
          dsimp only [qrMpcGivensStep]
          set u := qrMpcRowColBound nu nx j.1 r.1
          obtain ⟨ih_all, ih_front⟩ := ih' r
          by_cases hcond : j.1 ≤ u ∧ u < j.1 + (j.1 / nx + 1) * nu
          · have hu1 : qrMpcRowColBound nu nx (j.1 + 1) r.1 = u + 1 := by
              simp [qrMpcRowColBound, u, hcond]
            have hfront := ih_front hcond
            refine ⟨fun c hc ↦ ?_, fun _ c huc hcle ↦ ?_⟩
            · rw [hu1] at hc
              by_cases hcp : c = p
              · subst hcp; rw [mul_givensMatrix_transpose_apply_p hpq,
                  hfront _ (by omega) (by omega), hfront _ (by omega) (by omega)]; ring
              · by_cases hcq : c = q
                · subst hcq; rw [mul_givensMatrix_transpose_apply_q hpq,
                    hfront _ (by omega) (by omega), hfront _ (by omega) (by omega)]; ring
                · rw [mul_givensMatrix_transpose_apply_other hcp hcq,
                    ih_all c (by rw [hu1]; exact hc)]
            · by_cases hcp : c = p
              · subst hcp; rw [mul_givensMatrix_transpose_apply_p hpq,
                  hfront _ huc (by omega), hfront _ (by omega) (by omega)]; ring
              · have hcq : c ≠ q := fun h ↦ by subst h; omega
                rw [mul_givensMatrix_transpose_apply_other hcp hcq,
                  hfront c huc (by omega)]
          · have hu0 : qrMpcRowColBound nu nx (j.1 + 1) r.1 = u := by
              simp [qrMpcRowColBound, u, hcond]
            refine ⟨fun c hc ↦ ?_, fun hcontra ↦ absurd hcontra hcond⟩
            rcases not_and_or.mp hcond with hlt_j | hge_end
            · have hu_lt : u < j.1 := Nat.not_le.mp hlt_j
              rw [mul_givensMatrix_transpose_eq_of_zero hpq _ _
                (ih_all _ (by rw [hu0]; omega)) (ih_all _ (by rw [hu0]; omega)), ih_all c hc]
            · have hu_ge : j.1 + (j.1 / nx + 1) * nu ≤ u := Nat.not_lt.mp hge_end
              rw [qrMpcRowEnd_def] at hq_le
              rw [mul_givensMatrix_transpose_apply_other (fun h ↦ by subst h; omega)
                (fun h ↦ by subst h; omega), ih_all c hc])
        Q R (fun r ↦ ⟨fun c hc ↦
            ih r c (lt_of_le_of_lt (qrMpcRowColBound_le_succ nu nx j.1 r.1) hc),
          fun _ c huc _ ↦ ih r c huc⟩)
      exact fun r c hc ↦ (hinv r).1 c hc)
    (fun m _ _ _ ih r c hc ↦ ih r c (lt_of_le_of_lt (qrMpcRowColBound_le_succ nu nx m r.1) hc))
    row col hcol

private lemma qrMpcRowColBound_prefix_of_ge {nx nu b rem m : ℕ}
    (_hrem : rem < nu + nx) (hm : m ≤ b * nx) :
    qrMpcRowColBound nu nx m (b * (nu + nx) + rem) = b * (nu + nx) + rem := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [qrMpcRowColBound, ih (Nat.le_of_succ_le hm)]
    have hnx : 0 < nx := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hm
    have hm_div : m / nx < b := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hm)
    have hmul : (m / nx + 1) * nu ≤ b * nu := Nat.mul_le_mul_right nu hm_div
    have h1 := Nat.mul_add b nu nx
    have h2 : (m / nx + 1) * nu = (m / nx) * nu + nu := by rw [Nat.add_mul, one_mul]
    rw [h1, h2]; split_ifs <;> omega

private lemma qrMpcRowColBound_input_row {T nx nu b u : ℕ} (hb : b < T) (hu : u < nu) :
    qrMpcRowColBound nu nx (T * nx) (b * (nu + nx) + u) = T * nx + b * nu + u := by
  rcases Nat.eq_zero_or_pos nx with rfl | hnx
  · simp [qrMpcRowColBound]
  · have hrem_lt : u < nu + nx := Nat.lt_add_right nx hu
    have hstep : ∀ d ≤ T * nx - b * nx,
        qrMpcRowColBound nu nx (b * nx + d) (b * (nu + nx) + u) = b * nx + d + b * nu + u := by
      intro d hd
      induction d with
      | zero =>
        rw [add_zero, qrMpcRowColBound_prefix_of_ge hrem_lt le_rfl, Nat.mul_add]; ring
      | succ d ih =>
        rw [← Nat.add_assoc, qrMpcRowColBound, ih (Nat.le_of_succ_le hd)]
        have hdiv : b ≤ (b * nx + d) / nx := by
          rw [Nat.mul_comm b nx, Nat.mul_add_div hnx]; exact Nat.le_add_right b (d / nx)
        have hmul : (b + 1) * nu ≤ ((b * nx + d) / nx + 1) * nu :=
          Nat.mul_le_mul_right nu (Nat.add_le_add_right hdiv 1)
        have h1 := Nat.add_mul b 1 nu; split_ifs <;> omega
    have hle : b * nx ≤ T * nx := Nat.mul_le_mul_right nx (Nat.le_of_lt hb)
    simpa [Nat.add_sub_of_le hle] using hstep (T * nx - b * nx) le_rfl

private lemma qrMpcRowColBound_state_row_le {T nx nu b x : ℕ}
    (hb : b < T) (hx : x < nx) (hnu : 1 ≤ nu) :
    qrMpcRowColBound nu nx (T * nx) (b * (nu + nx) + nu + x) ≤ T * nx + (b + 1) * nu - 1 := by
  have hnx : 0 < nx := by omega
  have hnu_pos : 1 ≤ (b + 1) * nu := Nat.mul_pos (Nat.succ_pos b) hnu
  have h1 : ∀ d ≤ x,
      qrMpcRowColBound nu nx (b * nx + d) (b * (nu + nx) + nu + x) =
        b * nx + x + (b + 1) * nu := by
    intro d hd
    induction d with
    | zero =>
      rw [add_zero, show b * (nu + nx) + nu + x = b * (nu + nx) + (nu + x) by omega,
        qrMpcRowColBound_prefix_of_ge (by omega) le_rfl, Nat.mul_add, Nat.add_mul, one_mul]; omega
    | succ d ih =>
      rw [← Nat.add_assoc, qrMpcRowColBound, ih (Nat.le_of_succ_le hd)]
      have hdiv : (b * nx + d) / nx = b := by
        rw [Nat.mul_comm b nx, Nat.mul_add_div hnx, Nat.div_eq_of_lt (by omega), add_zero]
      rw [hdiv]; split_ifs <;> omega
  have hx1 : qrMpcRowColBound nu nx (b * nx + (x + 1)) (b * (nu + nx) + nu + x) =
      b * nx + x + (b + 1) * nu := by
    rw [← Nat.add_assoc, qrMpcRowColBound, h1 x le_rfl]
    have hdiv : (b * nx + x) / nx = b := by
      rw [Nat.mul_comm b nx, Nat.mul_add_div hnx, Nat.div_eq_of_lt hx, add_zero]
    rw [hdiv]; split_ifs <;> omega
  have h2 : ∀ d ≤ T * nx - b * nx, x + 1 ≤ d →
      qrMpcRowColBound nu nx (b * nx + d) (b * (nu + nx) + nu + x) =
        b * nx + (d - 1) + (b + 1) * nu := by
    intro d hd hxd
    induction d with
    | zero => omega
    | succ d ih =>
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hxd) with rfl | hlt
      · simpa using hx1
      · rw [← Nat.add_assoc, qrMpcRowColBound, ih (Nat.le_of_succ_le hd) hlt]
        have hdiv : b ≤ (b * nx + d) / nx := by
          rw [Nat.mul_comm b nx, Nat.mul_add_div hnx]; exact Nat.le_add_right b (d / nx)
        have hmul : (b + 1) * nu ≤ ((b * nx + d) / nx + 1) * nu :=
          Nat.mul_le_mul_right nu (Nat.add_le_add_right hdiv 1)
        have h1' : ((b * nx + d) / nx + 1) * nu = ((b * nx + d) / nx) * nu + nu := by
          rw [Nat.add_mul, one_mul]
        rw [h1']; split_ifs <;> omega
  have hle : b * nx ≤ T * nx := Nat.mul_le_mul_right nx (Nat.le_of_lt hb)
  have hx1_le : x + 1 ≤ T * nx - b * nx := by
    have : (b + 1) * nx ≤ T * nx := Nat.mul_le_mul_right nx hb
    rw [Nat.add_mul, one_mul] at this; omega
  have hfin := h2 (T * nx - b * nx) le_rfl hx1_le
  rw [Nat.add_sub_of_le hle] at hfin; omega

private def qrMpcPrefixColMaxRow (nu nx k c : ℕ) : ℕ :=
  if c < k then qrMpcRowEnd nu nx c
  else if 0 < k ∧ c ≤ qrMpcRowEnd nu nx (k - 1) then qrMpcRowEnd nu nx (k - 1)
  else c

private lemma qrMpcRowEnd_mono {nu nx a b : ℕ} (hab : a ≤ b) :
    qrMpcRowEnd nu nx a ≤ qrMpcRowEnd nu nx b := by
  have hd : a / nx ≤ b / nx := Nat.div_le_div_right hab
  have hmul : (a / nx + 1) * nu ≤ (b / nx + 1) * nu :=
    Nat.mul_le_mul_right nu (Nat.add_le_add_right hd 1)
  rw [qrMpcRowEnd_def, qrMpcRowEnd_def]; omega

private lemma qrMpcPrefixColMaxRow_le_succ (nu nx k c : ℕ) :
    qrMpcPrefixColMaxRow nu nx k c ≤ qrMpcPrefixColMaxRow nu nx (k + 1) c := by
  dsimp only [qrMpcPrefixColMaxRow]
  simp only [Nat.add_sub_cancel, Nat.succ_pos, true_and]
  have hmono : qrMpcRowEnd nu nx (k - 1) ≤ qrMpcRowEnd nu nx k := qrMpcRowEnd_mono (Nat.sub_le _ _)
  by_cases hck : c < k
  · have hck1 : c < k + 1 := Nat.lt_succ_of_lt hck
    simp [hck, hck1]
  · have hge : k ≤ c := Nat.not_lt.mp hck
    by_cases hceq : c = k
    · subst hceq
      simp only [lt_irrefl, ↓reduceIte, Nat.lt_succ_self]
      split_ifs with h0
      · exact hmono
      · rw [qrMpcRowEnd_def]; omega
    · have hnot1 : ¬ c < k + 1 := by omega
      simp only [hck, hnot1, ↓reduceIte]
      by_cases h2 : c ≤ qrMpcRowEnd nu nx k
      · simp only [h2, ↓reduceIte]
        split_ifs
        · exact hmono
        · exact h2
      · have hnot0 : ¬ (0 < k ∧ c ≤ qrMpcRowEnd nu nx (k - 1)) :=
          fun h ↦ h2 (le_trans h.2 hmono)
        simp [h2, hnot0]

private lemma qrMpcPrefixColMaxRow_le_rowEnd_of_le {nu nx m c : ℕ}
    (hc : c ≤ qrMpcRowEnd nu nx m) :
    qrMpcPrefixColMaxRow nu nx m c ≤ qrMpcRowEnd nu nx m := by
  dsimp only [qrMpcPrefixColMaxRow]
  split_ifs with h1 h2
  · exact qrMpcRowEnd_mono (Nat.le_of_lt h1)
  · exact qrMpcRowEnd_mono (Nat.sub_le _ _)
  · exact hc

private lemma qrMpcLoop_prefix_col_maxRow (T nx nu : ℕ)
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) (m : ℕ) :
    let Q_m := (qrMpcIterate
      (fun j st ↦ if hj : j < T * nx then qrMpcColSweep T nx nu ⟨j, hj⟩ st else st)
      (1, (mpcEqualityMatrixFin (T := T) A B)ᵀ) m).1
    ∀ (c r : Fin (T * (nu + nx))),
      qrMpcPrefixColMaxRow nu nx m c.1 < r.1 → Q_m r c = 0 :=
  qrMpcLoop_prefix_ind A B
    (fun k (Q_k : Matrix (Fin (T * (nu + nx))) (Fin (T * (nu + nx))) ℝ) _ ↦
      ∀ (c r : Fin (T * (nu + nx))),
        qrMpcPrefixColMaxRow nu nx k c.1 < r.1 → Q_k r c = 0)
    (fun c r hcr ↦ by
      simp only [qrMpcPrefixColMaxRow, Nat.not_lt_zero, Nat.lt_irrefl, false_and, ↓reduceIte] at hcr
      simp [show r ≠ c from fun h ↦ by subst h; omega])
    (fun j Q₀ R₀ ih ↦ by
      have hinv := qrMpcColSweep_ind j
        (fun _ (Q_s : Matrix (Fin (T * (nu + nx))) (Fin (T * (nu + nx))) ℝ) _ ↦
          (∀ (c r : Fin (T * (nu + nx))), c.1 < j.1 → Q_s r c = Q₀ r c) ∧
          (∀ (c r : Fin (T * (nu + nx))),
            j.1 ≤ c.1 → c.1 ≤ qrMpcRowEnd nu nx j.1 → qrMpcRowEnd nu nx j.1 < r.1 → Q_s r c = 0) ∧
          (∀ (c r : Fin (T * (nu + nx))),
            qrMpcRowEnd nu nx j.1 < c.1 → c.1 < r.1 → Q_s r c = 0))
        (fun _ _ p q hp_val hq_val hpq hp_ge hq_le Q_s _ ⟨hprev_s, hmid_s, htop_s⟩ ↦ by
          dsimp only [qrMpcGivensStep]
          refine ⟨fun c r hc ↦ ?_, fun c r hc1 hc2 hr ↦ ?_, fun c r hc hr ↦ ?_⟩
          · rw [mul_givensMatrix_transpose_apply_other (fun h ↦ by subst h; omega)
              (fun h ↦ by subst h; omega), hprev_s c r hc]
          · by_cases hcp : c = p
            · subst hcp; rw [mul_givensMatrix_transpose_apply_p hpq,
                hmid_s _ r hp_ge (by omega) hr, hmid_s _ r (by omega) hq_le hr]; ring
            · by_cases hcq : c = q
              · subst hcq; rw [mul_givensMatrix_transpose_apply_q hpq,
                  hmid_s _ r hp_ge (by omega) hr, hmid_s _ r (by omega) hq_le hr]; ring
              · rw [mul_givensMatrix_transpose_apply_other hcp hcq, hmid_s c r hc1 hc2 hr]
          · rw [mul_givensMatrix_transpose_apply_other (fun h ↦ by subst h; omega)
              (fun h ↦ by subst h; omega), htop_s c r hc hr])
        Q₀ R₀ ⟨fun _ _ _ ↦ rfl,
          fun c r _ hc2 hr ↦ ih c r (lt_of_le_of_lt (qrMpcPrefixColMaxRow_le_rowEnd_of_le hc2) hr),
          fun c r hc hr ↦ ih c r (by
            have hle : qrMpcPrefixColMaxRow nu nx j.1 c.1 ≤ c.1 := by
              dsimp only [qrMpcPrefixColMaxRow]
              have hmono := qrMpcRowEnd_mono (nu := nu) (nx := nx) (Nat.sub_le j.1 1)
              have hgt1 : qrMpcRowEnd nu nx (j.1 - 1) < c.1 := lt_of_le_of_lt hmono hc
              split_ifs with h1 h2
              · exact le_of_lt (lt_of_le_of_lt (qrMpcRowEnd_mono (Nat.le_of_lt h1)) hc)
              · exact le_of_lt hgt1
              · exact le_rfl
            exact lt_of_le_of_lt hle hr)⟩
      intro c r hr
      by_cases hcj : c.1 < j.1
      · rw [hinv.1 c r hcj]
        refine ih c r ?_
        dsimp only [qrMpcPrefixColMaxRow] at hr ⊢
        have hlt_succ : c.1 < j.1 + 1 := Nat.lt_succ_of_lt hcj
        simp only [hcj, hlt_succ, ↓reduceIte] at hr ⊢; exact hr
      · have hge : j.1 ≤ c.1 := Nat.not_lt.mp hcj
        by_cases hcle : c.1 ≤ qrMpcRowEnd nu nx j.1
        · refine hinv.2.1 c r hge hcle ?_
          dsimp only [qrMpcPrefixColMaxRow] at hr
          split_ifs at hr with h1 h2
          · by_cases hceq : c.1 = j.1
            · rwa [hceq] at hr
            · omega
          · exact hr
          · exact absurd ⟨Nat.succ_pos j.1, hcle⟩ h2
        · refine hinv.2.2 c r (Nat.not_le.mp hcle) ?_
          dsimp only [qrMpcPrefixColMaxRow] at hr
          have hnot_succ : ¬ c.1 < j.1 + 1 := by rw [qrMpcRowEnd_def] at hcle; omega
          simp only [Nat.add_sub_cancel, hnot_succ, hcle, and_false, ↓reduceIte] at hr; exact hr)
    (fun k _ _ _ ih c r hr ↦
      ih c r (lt_of_le_of_lt (qrMpcPrefixColMaxRow_le_succ nu nx k c.1) hr)) m

private lemma qrMpcQ_eq_zero_of_col_bound_lt {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    {row : Fin (T * (nu + nx))} {col : Fin (T * nx)} (hrow : qrMpcRowEnd nu nx col.1 < row.1) :
    qrMpcQ T nx nu A B row
      (Fin.castLE (mpcEqualityMatrixFin_dim_le T nu nx) col) = 0 := by
  rw [qrMpcQ_def, qrMpcLoop_def]
  have h := qrMpcLoop_prefix_col_maxRow T nx nu A B (T * nx)
    (Fin.castLE (mpcEqualityMatrixFin_dim_le T nu nx) col) row
  have hcol_lt : (Fin.castLE (mpcEqualityMatrixFin_dim_le T nu nx) col).1 < T * nx := col.2
  simp only [qrMpcPrefixColMaxRow, hcol_lt, ↓reduceIte] at h
  exact h hrow

/-- Left block `Q₁ ∈ ℝ^{(T(n_u + n_x)) × (T n_x)}` of `qrMpcQ` (`\eqref{eq:q_sparsity}`). -/
noncomputable def qrMpcQ₁ (T nx nu : ℕ) (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) : Matrix (Fin (T * (nu + nx))) (Fin (T * nx)) ℝ :=
  (qrMpcQ T nx nu A B).submatrix id (Fin.castLE (mpcEqualityMatrixFin_dim_le T nu nx))

/-- Right block `Q₂ ∈ ℝ^{(T(n_u + n_x)) × (T n_u)}` of `qrMpcQ` (`\eqref{eq:q_sparsity}`). -/
noncomputable def qrMpcQ₂ (T nx nu : ℕ) (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) : Matrix (Fin (T * (nu + nx))) (Fin (T * nu)) ℝ :=
  (qrMpcQ T nx nu A B).submatrix id fun u : Fin (T * nu) ↦
    ⟨T * nx + u.1, by rw [Nat.mul_add]; omega⟩

/-- **Bottom zero block of `Q_{1, b}` (`\eqref{eq:q_sparsity}`)**: in stage-`b` columns of `Q₁`,
every entry in rows `≥ (b + 1) * (nu + nx)` is zero. -/
theorem qrMpcQ₁_block_bottom_zero (T nx nu : ℕ) (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) (b : Fin T) (c : Fin nx)
    {row : Fin (T * (nu + nx))} (hrow : (b.1 + 1) * (nu + nx) ≤ row.1) :
    qrMpcQ₁ T nx nu A B row (mpcEqRowEquiv T nx (b, c)) = 0 := by
  simp only [qrMpcQ₁, Matrix.submatrix_apply, id_eq]
  have hnx : 0 < nx := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 c
  have hcol := mpcEqRowEquiv_apply_val T nx b c
  have hdiv : (nx * b.1 + c.1) / nx = b.1 := by
    rw [Nat.mul_add_div hnx, Nat.div_eq_of_lt c.2, add_zero]
  have hgt : qrMpcRowEnd nu nx (mpcEqRowEquiv T nx (b, c)).1 < row.1 := by
    rw [qrMpcRowEnd_def, hcol, hdiv, Nat.add_mul, one_mul]; nlinarith [c.2]
  exact qrMpcQ_eq_zero_of_col_bound_lt A B hgt

/-- Middle `n_x × n_x` block `\tilde U_b` of `Q_{1, b}` (`\eqref{eq:q_sparsity}`). -/
noncomputable def qrMpcQ₁DiagBlock (T nx nu : ℕ) (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) (b : Fin T) : Matrix (Fin nx) (Fin nx) ℝ :=
  Matrix.of fun i j ↦
    qrMpcQ₁ T nx nu A B (mpcVarEquiv T nu nx (b, Sum.inr i)) (mpcEqRowEquiv T nx (b, j))

/-- **Upper triangularity of `\tilde U_b` (`\eqref{eq:q_sparsity}`)**: for every stage `b : Fin T`,
`qrMpcQ₁DiagBlock T nx nu A B b` is upper triangular. -/
theorem qrMpcQ₁DiagBlock_isUpperTriangular (T nx nu : ℕ) (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) (b : Fin T) :
    (qrMpcQ₁DiagBlock T nx nu A B b).IsUpperTriangular := by
  intro i j hji
  have hji' : j.1 < i.1 := hji
  simp only [qrMpcQ₁DiagBlock, Matrix.of_apply, qrMpcQ₁, Matrix.submatrix_apply, id_eq]
  have hnx : 0 < nx := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 i
  have hcol := mpcEqRowEquiv_apply_val T nx b j
  have hrow := mpcVarEquiv_inr_val T nu nx b i
  have hdiv : (nx * b.1 + j.1) / nx = b.1 := by
    rw [Nat.mul_add_div hnx, Nat.div_eq_of_lt j.2, add_zero]
  have hgt : qrMpcRowEnd nu nx (mpcEqRowEquiv T nx (b, j)).1 <
      (mpcVarEquiv T nu nx (b, Sum.inr i)).1 := by
    rw [qrMpcRowEnd_def, hcol, hrow, hdiv, Nat.add_mul, one_mul]; nlinarith
  exact qrMpcQ_eq_zero_of_col_bound_lt A B hgt

/-- **Top zero block of `Q_{2, b}` (`\eqref{eq:q_sparsity}`)**: in stage-`b` columns of `Q₂`,
every entry in the top `b * (nx + nu)` rows is zero. -/
theorem qrMpcQ₂_block_top_zero (T nx nu : ℕ) (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) (b : Fin T) (u : Fin nu)
    {row : Fin (T * (nu + nx))} (hrow : row.1 < b.1 * (nx + nu)) :
    qrMpcQ₂ T nx nu A B row (mpcInputEquiv T nu (b, u)) = 0 := by
  simp only [qrMpcQ₂, Matrix.submatrix_apply, id_eq]
  have hnu : 1 ≤ nu := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 u
  have hnunx : 0 < nu + nx := by omega
  set b' := row.1 / (nu + nx)
  set rem := row.1 % (nu + nx)
  have hb'_lt : b' < b.1 := Nat.div_lt_of_lt_mul (by
    have : row.1 < b.1 * (nu + nx) := by simpa [Nat.add_comm] using hrow
    simpa [Nat.mul_comm] using this)
  have hrow_decomp : row.1 = b' * (nu + nx) + rem := by
    have h1 := (Nat.div_add_mod row.1 (nu + nx)).symm
    have h2 := Nat.mul_comm (nu + nx) (row.1 / (nu + nx))
    dsimp [b', rem]; omega
  have hub_le : qrMpcRowColBound nu nx (T * nx) row.1 ≤ T * nx + (b' + 1) * nu - 1 := by
    rw [hrow_decomp]
    by_cases hrem : rem < nu
    · rw [qrMpcRowColBound_input_row (hb'_lt.trans b.2) hrem, Nat.add_mul, one_mul]; omega
    · have hge : nu ≤ rem := Nat.not_lt.mp hrem
      have hrem_lt := Nat.mod_lt row.1 hnunx
      rw [show b' * (nu + nx) + rem = b' * (nu + nx) + nu + (rem - nu) by omega]
      exact qrMpcRowColBound_state_row_le (hb'_lt.trans b.2) (by omega) hnu
  have hmul : (b' + 1) * nu ≤ nu * b.1 := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right nu hb'_lt
  have h1 : 1 ≤ (b' + 1) * nu := Nat.mul_pos (Nat.succ_pos b') hnu
  have hinp := mpcInputEquiv_apply_val T nu b u
  have hlt_val : T * nx + (b' + 1) * nu - 1 < T * nx + (nu * b.1 + u.1) := by omega
  have hlt : qrMpcRowColBound nu nx (T * nx) row.1 <
      (⟨T * nx + (mpcInputEquiv T nu (b, u)).1, by rw [Nat.mul_add]; omega⟩ :
        Fin (T * (nu + nx))).1 := by
    change qrMpcRowColBound nu nx (T * nx) row.1 < T * nx + (mpcInputEquiv T nu (b, u)).1
    rw [hinp]; omega
  exact qrMpcQ_eq_zero_of_rowColBound_lt A B hlt

/-- Middle `n_u × n_u` block `L_b` of `Q_{2, b}` (`\eqref{eq:q_sparsity}`). -/
noncomputable def qrMpcQ₂DiagBlock (T nx nu : ℕ) (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) (b : Fin T) : Matrix (Fin nu) (Fin nu) ℝ :=
  Matrix.of fun i j ↦
    qrMpcQ₂ T nx nu A B (mpcVarEquiv T nu nx (b, Sum.inl i)) (mpcInputEquiv T nu (b, j))

/-- **Lower triangularity of `L_b` (`\eqref{eq:q_sparsity}`)**: for every stage `b : Fin T`,
`L_b` vanishes strictly above its diagonal (`i < j → L_b i j = 0`). -/
theorem qrMpcQ₂DiagBlock_isLowerTriangular (T nx nu : ℕ) (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) (b : Fin T) {i j : Fin nu} (hij : i < j) :
    qrMpcQ₂DiagBlock T nx nu A B b i j = 0 := by
  have hij' : i.1 < j.1 := hij
  simp only [qrMpcQ₂DiagBlock, Matrix.of_apply, qrMpcQ₂, Matrix.submatrix_apply, id_eq]
  have hrow : (mpcVarEquiv T nu nx (b, Sum.inl i)).1 = b.1 * (nu + nx) + i.1 := by
    rw [mpcVarEquiv_inl_val]; ring
  have hcol := mpcInputEquiv_apply_val T nu b j
  have hub : qrMpcRowColBound nu nx (T * nx) (mpcVarEquiv T nu nx (b, Sum.inl i)).1 =
      T * nx + b.1 * nu + i.1 := by
    rw [hrow]; exact qrMpcRowColBound_input_row b.2 i.2
  have hcomm : b.1 * nu = nu * b.1 := Nat.mul_comm _ _
  have hlt : qrMpcRowColBound nu nx (T * nx) (mpcVarEquiv T nu nx (b, Sum.inl i)).1 <
      T * nx + (mpcInputEquiv T nu (b, j)).1 := by omega
  exact qrMpcQ_eq_zero_of_rowColBound_lt A B hlt

/-- **Erratum counterexample for `algo:QRmod` L1061–1064 (`R_{i, k}` vs `R_{i, j}`)**:
For `T = 2, nx = 2, nu = 1`, at active column `j = 2` (stage `k = j / nx = 1`), reading pivot
entries from column `k = 1` (`R 3 1 = 1, R 4 1 = 0`) instead of active column `j = 2`
(`R 3 2 = 0, R 4 2 = -1`) yields the identity rotation `1`, leaving `(G * R) 4 2 = -1 ≠ 0`,
whereas using `j = 2` annihilates `(G * R) 4 2 = 0`. -/
theorem qrMpc_printed_stage_index_counterexample :
    let R : Matrix (Fin 6) (Fin 4) ℝ := Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0],
      ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]
    let G_printed := Matrix.givensMatrix (3 : Fin 6) 4
      (Matrix.givensCos (R 3 1) (R 4 1)) (Matrix.givensSin (R 3 1) (R 4 1))
    let G_repaired := Matrix.givensMatrix (3 : Fin 6) 4
      (Matrix.givensCos (R 3 2) (R 4 2)) (Matrix.givensSin (R 3 2) (R 4 2))
    (G_printed * R) 4 2 ≠ 0 ∧ (G_repaired * R) 4 2 = 0 := by
  intro R G_printed G_repaired
  have hR31 : R 3 1 = 1 := rfl
  have hR41 : R 4 1 = 0 := rfl
  have hR32 : R 3 2 = 0 := rfl
  have hR42 : R 4 2 = -1 := rfl
  have hGp : G_printed = 1 := by
    ext a b; dsimp only [G_printed]
    rw [hR31, hR41, Matrix.givensCos_def, Matrix.givensSin_def, Matrix.givensMatrix_def]
    fin_cases a <;> fin_cases b <;> simp
  have hGr42 : (G_repaired * R) 4 2 = 0 := by
    rw [givensMatrix_mul_apply_q (by decide : (3 : Fin 6) ≠ 4)]
    simpa [G_repaired] using Matrix.neg_star_givensSin_mul_add_star_givensCos_mul (R 3 2) (R 4 2)
  refine ⟨?_, hGr42⟩; rw [hGp, Matrix.one_mul, hR42]; norm_num

/-- **Exact row-partition height of `\tilde Q_{2, b}` (`\eqref{eq:q_sparsity}`, L875)**:
for `b < T`, `b * (nx + nu) + nu + (nx + (nx + nu) * (T - 1 - b)) = T * (nu + nx)`. -/
theorem qrMpc_q2_tail_height_eq {T nx nu b : ℕ} (hb : b < T) :
    b * (nx + nu) + nu + (nx + (nx + nu) * (T - 1 - b)) = T * (nu + nx) := by
  have h1 : b + 1 + (T - 1 - b) = T := by omega
  calc b * (nx + nu) + nu + (nx + (nx + nu) * (T - 1 - b))
      = (b + 1 + (T - 1 - b)) * (nu + nx) := by ring
    _ = T * (nu + nx) := by rw [h1]

/-- Whenever `nu ≠ nx` and `b < T`, the L875 printed height `nu + (nx + nu) * (T - 1 - b)` of
`\tilde Q_{2, b}` fails to sum with the top and `L_b` blocks to `T * (nu + nx)`. -/
theorem qrMpc_q2_printed_height_ne {T nx nu b : ℕ} (hb : b < T) (hne : nu ≠ nx) :
    b * (nx + nu) + nu + (nu + (nx + nu) * (T - 1 - b)) ≠ T * (nu + nx) := by
  have heq := qrMpc_q2_tail_height_eq (nx := nx) (nu := nu) hb; omega

end QRMPCFactorization

/-! ### 2. In-Place Memory Update and Zero-Skip Optimization (`rmk:qr_improve`) -/

section QRImprove

/-- In-place planar Givens step updating `R` only on active columns `col ≥ j` and `Q` only on
active rows `row ≤ qrMpcRowEnd nu nx j.1` (`rmk:qr_improve`, L1018–1019, and `algo:QRmod`
Steps 3.4.4–3.4.5). -/
noncomputable def qrMpcInPlaceStep {T nx nu : ℕ}
    (p q : Fin (T * (nu + nx))) (j : Fin (T * nx))
    (state : Matrix (Fin (T * (nu + nx))) (Fin (T * (nu + nx))) ℝ ×
      Matrix (Fin (T * (nu + nx))) (Fin (T * nx)) ℝ) :
    Matrix (Fin (T * (nu + nx))) (Fin (T * (nu + nx))) ℝ ×
      Matrix (Fin (T * (nu + nx))) (Fin (T * nx)) ℝ :=
  let c := Matrix.givensCos (state.2 p j) (state.2 q j)
  let s := Matrix.givensSin (state.2 p j) (state.2 q j)
  let Q' := Matrix.of fun row col ↦
    if row.1 ≤ qrMpcRowEnd nu nx j.1 then
      if col = p then c * state.1 row p + s * state.1 row q
      else if col = q then -s * state.1 row p + c * state.1 row q
      else state.1 row col
    else state.1 row col
  let R' := Matrix.of fun row col ↦
    if j.1 ≤ col.1 then
      if row = p then c * state.2 p col + s * state.2 q col
      else if row = q then -s * state.2 p col + c * state.2 q col
      else state.2 row col
    else state.2 row col
  (Q', R')

/-- Downward sweep step using `qrMpcInPlaceStep` (`rmk:qr_improve`). -/
noncomputable def qrMpcInPlaceSweepStep (T nx nu : ℕ) (j : Fin (T * nx)) (s : ℕ)
    (state : Matrix (Fin (T * (nu + nx))) (Fin (T * (nu + nx))) ℝ ×
      Matrix (Fin (T * (nu + nx))) (Fin (T * nx)) ℝ) :
    Matrix (Fin (T * (nu + nx))) (Fin (T * (nu + nx))) ℝ ×
      Matrix (Fin (T * (nu + nx))) (Fin (T * nx)) ℝ :=
  let qVal := qrMpcRowEnd nu nx j.1 - s
  let pVal := qVal - 1
  have hq : qVal < T * (nu + nx) := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (qrMpcRowEnd_lt j.2)
  have hp : pVal < T * (nu + nx) := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hq
  qrMpcInPlaceStep ⟨pVal, hp⟩ ⟨qVal, hq⟩ j state

/-- In-place `QR-MPC` sweep using `qrMpcInPlaceStep` (`rmk:qr_improve`). -/
noncomputable def qrMpcInPlaceLoop (T nx nu : ℕ) (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) :
    Matrix (Fin (T * (nu + nx))) (Fin (T * (nu + nx))) ℝ ×
      Matrix (Fin (T * (nu + nx))) (Fin (T * nx)) ℝ :=
  qrMpcIterate
    (fun j st ↦
      if hj : j < T * nx then
        qrMpcIterate (qrMpcInPlaceSweepStep T nx nu ⟨j, hj⟩) st ((j / nx + 1) * nu)
      else st)
    (1, (mpcEqualityMatrixFin (T := T) A B)ᵀ) (T * nx)

private lemma qrMpcInPlaceStep_eq_givensStep {T nx nu : ℕ}
    {p q : Fin (T * (nu + nx))} (hpq : p ≠ q) (j : Fin (T * nx))
    {Q : Matrix (Fin (T * (nu + nx))) (Fin (T * (nu + nx))) ℝ}
    {R : Matrix (Fin (T * (nu + nx))) (Fin (T * nx)) ℝ}
    (hQ_zero : ∀ row : Fin (T * (nu + nx)),
      qrMpcRowEnd nu nx j.1 < row.1 → Q row p = 0 ∧ Q row q = 0)
    (hR_zero : ∀ col : Fin (T * nx), col.1 < j.1 → R p col = 0 ∧ R q col = 0) :
    qrMpcInPlaceStep p q j (Q, R) = qrMpcGivensStep p q j (Q, R) := by
  dsimp only [qrMpcInPlaceStep, qrMpcGivensStep]
  set c := Matrix.givensCos (R p j) (R q j)
  set s := Matrix.givensSin (R p j) (R q j)
  ext1
  · ext row col; simp only [Matrix.of_apply]
    by_cases hrow : row.1 ≤ qrMpcRowEnd nu nx j.1
    · by_cases hcp : col = p
      · split_ifs; subst hcp; exact (mul_givensMatrix_transpose_apply_p hpq c s Q row).symm
      · by_cases hcq : col = q
        · split_ifs; subst hcq; exact (mul_givensMatrix_transpose_apply_q hpq c s Q row).symm
        · split_ifs; exact (mul_givensMatrix_transpose_apply_other hcp hcq c s Q row).symm
    · obtain ⟨hQp, hQq⟩ := hQ_zero row (Nat.not_le.mp hrow)
      split_ifs; exact (mul_givensMatrix_transpose_eq_of_zero hpq c s hQp hQq col).symm
  · ext row col; simp only [Matrix.of_apply]
    by_cases hcol : j.1 ≤ col.1
    · by_cases hrp : row = p
      · split_ifs; subst hrp; exact (givensMatrix_mul_apply_p hpq c s R col).symm
      · by_cases hrq : row = q
        · split_ifs; subst hrq; exact (givensMatrix_mul_apply_q hpq c s R col).symm
        · split_ifs; exact (givensMatrix_mul_apply_other hrp hrq c s R col).symm
    · obtain ⟨hRp, hRq⟩ := hR_zero col (Nat.not_le.mp hcol)
      split_ifs; exact (givensMatrix_mul_eq_of_zero hpq c s hRp hRq row).symm

/-- **Equivalence of in-place QR-MPC update (`rmk:qr_improve`, L1018–1019)**: restricting updates
to active columns `col ≥ j` of `R` and active rows `row ≤ qrMpcRowEnd nu nx j` of `Q` produces
the exact same `(Q, R)` factors as `qrMpcLoop`. -/
theorem qrMpcInPlaceLoop_eq_qrMpcLoop (T nx nu : ℕ) (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) :
    qrMpcInPlaceLoop T nx nu A B = qrMpcLoop T nx nu A B := by
  rw [qrMpcInPlaceLoop, qrMpcLoop_def]
  suffices h : ∀ m,
      qrMpcIterate
        (fun j st ↦
          if hj : j < T * nx then
            qrMpcIterate (qrMpcInPlaceSweepStep T nx nu ⟨j, hj⟩) st ((j / nx + 1) * nu)
          else st)
        (1, (mpcEqualityMatrixFin (T := T) A B)ᵀ) m =
      qrMpcIterate
        (fun j st ↦ if hj : j < T * nx then qrMpcColSweep T nx nu ⟨j, hj⟩ st else st)
        (1, (mpcEqualityMatrixFin (T := T) A B)ᵀ) m from h (T * nx)
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [qrMpcIterate]; rw [ih]
    split_ifs with hm
    · rw [qrMpcColSweep_def]
      set st₀ := qrMpcIterate
        (fun j st ↦ if hj : j < T * nx then qrMpcColSweep T nx nu ⟨j, hj⟩ st else st)
        (1, (mpcEqualityMatrixFin (T := T) A B)ᵀ) m
      have hQ₀ := qrMpcLoop_prefix_col_maxRow T nx nu A B m
      have hR₀ := (qrMpcLoop_prefix_triangular T nx nu A B m).1
      suffices hs : ∀ s ≤ (m / nx + 1) * nu,
          let stG := qrMpcIterate (qrMpcSweepStep T nx nu ⟨m, hm⟩) st₀ s
          qrMpcIterate (qrMpcInPlaceSweepStep T nx nu ⟨m, hm⟩) st₀ s = stG ∧
          (∀ (c r : Fin (T * (nu + nx))),
            c.1 ≤ qrMpcRowEnd nu nx m → qrMpcRowEnd nu nx m < r.1 → stG.1 r c = 0) ∧
          (∀ (col : Fin (T * nx)) (r : Fin (T * (nu + nx))),
            col.1 < m → col.1 < r.1 → stG.2 r col = 0) from (hs _ le_rfl).1
      intro s hs
      induction s with
      | zero =>
        exact ⟨rfl, fun c r hc hr ↦
          hQ₀ c r (lt_of_le_of_lt (qrMpcPrefixColMaxRow_le_rowEnd_of_le hc) hr), hR₀⟩
      | succ s ihs =>
        obtain ⟨heq_s, hQ_s, hR_s⟩ := ihs (Nat.le_of_succ_le hs)
        dsimp only [qrMpcIterate, qrMpcInPlaceSweepStep, qrMpcSweepStep]; rw [heq_s]
        set qVal := qrMpcRowEnd nu nx m - s
        set pVal := qVal - 1
        have hq : qVal < T * (nu + nx) := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (qrMpcRowEnd_lt hm)
        have hp : pVal < T * (nu + nx) := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hq
        have hpq : (⟨pVal, hp⟩ : Fin (T * (nu + nx))) ≠ ⟨qVal, hq⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp only [pVal, qVal, qrMpcRowEnd] at hv; omega
        have hp_le_end : pVal ≤ qrMpcRowEnd nu nx m := by dsimp [pVal, qVal]; omega
        have hq_le_end : qVal ≤ qrMpcRowEnd nu nx m := Nat.sub_le _ _
        have hp_ge_m : m ≤ pVal := by dsimp [pVal, qVal]; rw [qrMpcRowEnd_def]; omega
        have hq_ge_m : m ≤ qVal := by dsimp [pVal, qVal] at hp_ge_m ⊢; omega
        refine ⟨qrMpcInPlaceStep_eq_givensStep hpq ⟨m, hm⟩
          (fun r hr ↦ ⟨hQ_s ⟨pVal, hp⟩ r hp_le_end hr, hQ_s ⟨qVal, hq⟩ r hq_le_end hr⟩)
          (fun col hcol ↦ ⟨hR_s col ⟨pVal, hp⟩ hcol (lt_of_lt_of_le hcol hp_ge_m),
            hR_s col ⟨qVal, hq⟩ hcol (lt_of_lt_of_le hcol hq_ge_m)⟩),
          fun c r hc hr ↦ ?_, fun col r hcol hcr ↦ ?_⟩
        · dsimp only [qrMpcGivensStep]
          rw [mul_givensMatrix_transpose_eq_of_zero hpq _ _
            (hQ_s _ r hp_le_end hr) (hQ_s _ r hq_le_end hr), hQ_s c r hc hr]
        · dsimp only [qrMpcGivensStep]
          rw [givensMatrix_mul_eq_of_zero hpq _ _
            (hR_s col _ hcol (lt_of_lt_of_le hcol hp_ge_m))
            (hR_s col _ hcol (lt_of_lt_of_le hcol hq_ge_m)),
            hR_s col r hcol hcr]
    · rfl

/-- **Zero-skip when `b = 0` and `0 ≤ a` (`rmk:qr_improve`, L1019–1021)**:
`givensCos a 0 = 1`, `givensSin a 0 = 0`, and
`givensMatrix p q (givensCos a 0) (givensSin a 0) = 1`. -/
theorem givensMatrix_zero_skip_right {I : Type*} [DecidableEq I] (p q : I) {a : ℝ} (ha : 0 ≤ a) :
    Matrix.givensCos a 0 = 1 ∧ Matrix.givensSin a 0 = 0 ∧
      Matrix.givensMatrix p q (Matrix.givensCos a 0) (Matrix.givensSin a 0) = 1 := by
  have hcos : Matrix.givensCos a 0 = 1 := by
    by_cases ha0 : a = 0
    · subst ha0; simp
    · simp only [Matrix.givensCos_def, ha0, false_and, ↓reduceIte, star_trivial, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.norm_eq_abs,
        abs_of_nonneg ha, Real.sqrt_sq ha]
      exact div_self ha0
  have hsin : Matrix.givensSin a 0 = 0 := by simp [Matrix.givensSin_def]
  refine ⟨hcos, hsin, ?_⟩
  rw [hcos, hsin]
  ext i j
  by_cases hip : i = p
  · by_cases hj : j = p
    · rw [hip, hj, Matrix.givensMatrix_apply_pp, Matrix.one_apply_eq]
    · by_cases hjq : j = q
      · have hpq : p ≠ q := fun h ↦ hj (hjq.trans h.symm)
        rw [hip, hjq, Matrix.givensMatrix_apply_pq hpq, Matrix.one_apply_ne hpq]
      · rw [Matrix.givensMatrix_apply_of_ne_col hj hjq, Matrix.one_apply]
  · by_cases hiq : i = q
    · have hpq : p ≠ q := fun h ↦ hip (hiq.trans h.symm)
      by_cases hjp : j = p
      · rw [hiq, hjp, Matrix.givensMatrix_apply_qp hpq, Matrix.one_apply_ne hpq.symm]; norm_num
      · by_cases hjq : j = q
        · rw [hiq, hjq, Matrix.givensMatrix_apply_qq hpq, Matrix.one_apply_eq]; norm_num
        · rw [Matrix.givensMatrix_apply_of_ne_col hjp hjq, Matrix.one_apply]
    · rw [Matrix.givensMatrix_apply_of_ne_row hip hiq, Matrix.one_apply]

/-- 2×2 signed-swap rotation `G_r = ![![0, -1], ![1, 0]]` used when `|C_{k, i-1}| < ε₀`
(`rmk:qr_improve`, L1019–1020). -/
def signedSwap2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]

/-- `signedSwap2` belongs to `Matrix.unitaryGroup (Fin 2) ℝ`. -/
theorem signedSwap2_mem_unitaryGroup : signedSwap2 ∈ Matrix.unitaryGroup (Fin 2) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j; fin_cases i <;> fin_cases j <;> simp [signedSwap2, Matrix.mul_apply, Fin.sum_univ_two]

/-- `signedSwap2` has determinant `1`. -/
theorem det_signedSwap2 : signedSwap2.det = 1 := by
  rw [Matrix.det_fin_two]; simp [signedSwap2]

/-- `signedSwap2` maps `[0, b]ᵀ` to `[-b, 0]ᵀ`, annihilating the second component via signed
swap. -/
theorem signedSwap2_mulVec_zero_first (b : ℝ) : signedSwap2 *ᵥ ![0, b] = ![-b, 0] := by
  ext i; fin_cases i <;> simp [signedSwap2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Embedded `n × n` signed-swap rotation `givensMatrix p q 0 (-1)` is orthogonal with determinant
`1` (`rmk:qr_improve`, L1019–1020). -/
theorem givensMatrix_signedSwap_mem_unitaryGroup_and_det {I : Type*} [Fintype I] [DecidableEq I]
    {p q : I} (hpq : p ≠ q) :
    Matrix.givensMatrix p q (0 : ℝ) (-1) ∈ Matrix.unitaryGroup I ℝ ∧
      (Matrix.givensMatrix p q (0 : ℝ) (-1)).det = 1 := by
  have hcs : ‖(0 : ℝ)‖ ^ 2 + ‖(-1 : ℝ)‖ ^ 2 = 1 := by norm_num
  exact ⟨Matrix.givensMatrix_mem_unitaryGroup hpq hcs, Matrix.det_givensMatrix hpq hcs⟩

/-- When `R p col = 0`, left-multiplying by `givensMatrix p q 0 (-1)` annihilates `(G * R) q col`
and places `-R q col` in `(G * R) p col` (`rmk:qr_improve`, L1019–1020). -/
theorem givensMatrix_signedSwap_mul_of_zero {m n : ℕ} {p q : Fin m} (hpq : p ≠ q)
    (R : Matrix (Fin m) (Fin n) ℝ) (col : Fin n) (hRp : R p col = 0) :
    (Matrix.givensMatrix p q (0 : ℝ) (-1) * R) p col = -R q col ∧
      (Matrix.givensMatrix p q (0 : ℝ) (-1) * R) q col = 0 := by
  rw [givensMatrix_mul_apply_p hpq, givensMatrix_mul_apply_q hpq, hRp]; constructor <;> ring

end QRImprove

end Papers.arxiv_2012_10423
