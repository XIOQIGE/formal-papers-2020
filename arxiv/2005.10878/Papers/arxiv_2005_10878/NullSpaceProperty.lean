module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamideh Sadat Fazael Ardakani, Sajad Daei,
   Farzan Haddadi, "Multi-weight Nuclear Norm Minimization for Low-rank Matrix Recovery in
   Presence of Subspace Prior Information", arXiv:2005.10878 (v2),
   https://arxiv.org/abs/2005.10878, DOI: https://doi.org/10.1109/TSP.2022.3169896. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2005_10878.ErrorBounds
public import Papers.arxiv_2005_10878.SpectralBlockBounds

import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Auxiliary Subspace `\widetilde{T}` and Multi-Weight Null Space Property (Appendix C)

This module formalizes the auxiliary subspace `\widetilde{T}` (Eq. (71)), the weighted Null Space
Property of Appendix C (Eqs. (57)–(73)), the classical unweighted Null Space Property, and the
Eftekhari uniform-weight parameter comparisons from Hamideh Sadat Fazael Ardakani, Sajad Daei, and
Farzan Haddadi, *Multi-weight Nuclear Norm Minimization for Low-rank Matrix Recovery in Presence
of Subspace Prior Information* (`arXiv:2005.10878v2`), all under standard Lean axioms.

## Main declarations

- **Auxiliary subspace `\widetilde{T}` (Eqs. (61), (71))**:
  `Papers.arxiv_2005_10878.coordTildeProj`, `Papers.arxiv_2005_10878.tildeProj`,
  `Papers.arxiv_2005_10878.tildeSubspace`, `Papers.arxiv_2005_10878.rank_coordTildeProj_le`,
  `Papers.arxiv_2005_10878.rank_tildeProj_le`,
  `Papers.arxiv_2005_10878.tildeSubspace_le_orthogonal_supportSubspace`,
  `Papers.arxiv_2005_10878.trace_transpose_supportOrthProj_mul_tildeProj`.
- **Appendix C weighted Null Space Property (Eqs. (57)–(73))**:
  `Papers.arxiv_2005_10878.weighted_nsp_top_rows_bound` (Eq. (65)),
  `Papers.arxiv_2005_10878.weighted_nsp_prime_diff_bound` (Eq. (68)),
  `Papers.arxiv_2005_10878.weighted_nsp_of_bases` (Eq. (73)),
  `Papers.arxiv_2005_10878.weighted_nsp_exists_tilde`.
- **Unweighted NSP and Eftekhari parameter reductions**:
  `Papers.arxiv_2005_10878.unweighted_nsp`,
  `Papers.arxiv_2005_10878.alpha3_le_eftekhariAlpha1`,
  `Papers.arxiv_2005_10878.alpha4_le_eftekhariAlpha2`,
  `Papers.arxiv_2005_10878.eftekhariRIPBound_two_zero_lt_unweighted`.

## Source correspondence

- `multiweight_main.tex` (`arXiv:2005.10878v2`):
  - Appendix C (`Null Space Property`, L923–1146): optimality inequality Eq. (57) (L926–929),
    upper/lower bounds Eqs. (58)–(63) (L931–996), polarization split Eqs. (65)–(68) (L1015–1106),
    auxiliary subspace `\widetilde{T}` (Eq. (71), L1123–1131), and weighted null-space inequality
    Eq. (73) (L1142–1144).
  - Theorem 1 vs Theorem 2 parameters (Eqs. (10)–(12), L295–311; Remark 1, L313–315).

## Formalization notes

- In Eq. (61) (`multiweight_main.tex`, L965, L972), the `(2, 4)` block is printed as
  `\overline{H}_{23}` instead of `\overline{H}_{24}`; `coordTildeProj` and `coordSupportOrthProj`
  implement the intended block masks matching Eqs. (43) and (71).
- In Eqs. (58) and (62) (`multiweight_main.tex`, L943, L987), `\overline{X}` is a typographical
  slip for `\overline{X}_r`, matching Eq. (34).
-/

public section

noncomputable section

namespace Papers.arxiv_2005_10878

open Matrix Submodule
open scoped InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Auxiliary Subspace `\widetilde{T}` (Appendix C, Eqs. (61), (71)) -/

section AuxiliarySubspaceTilde

private lemma nuclearNorm_mul_le_opNorm_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    nuclearNorm (A * B) ≤ ‖A‖ * nuclearNorm B := by
  obtain ⟨G, hG, htr⟩ := Matrix.exists_polar_factor_trace_eq (A * B)
  have h1 : nuclearNorm (A * B) = ((Aᵀ * G)ᵀ * B).trace := by
    rw [← htr, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have h2 := (le_abs_self ((Aᵀ * G)ᵀ * B).trace).trans
    (Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm (Aᵀ * G) B)
  have hnorm : ‖Aᵀ * G‖ ≤ ‖A‖ := by
    calc ‖Aᵀ * G‖ ≤ ‖Aᵀ‖ * ‖G‖ := Matrix.l2_opNorm_mul Aᵀ G
      _ = ‖Aᴴ‖ * ‖G‖ := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      _ = ‖A‖ * ‖G‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left hG (norm_nonneg A)
      _ = ‖A‖ := mul_one _
  exact h1 ▸ h2.trans (mul_le_mul_of_nonneg_right hnorm (Matrix.nuclearNorm_nonneg B))

private lemma nuclearNorm_mul_le_mul_opNorm {n : ℕ} (A C : Matrix (Fin n) (Fin n) ℝ) :
    nuclearNorm (A * C) ≤ nuclearNorm A * ‖C‖ := by
  rw [← Matrix.nuclearNorm_transpose (A * C), Matrix.transpose_mul]
  have h := nuclearNorm_mul_le_opNorm_mul Cᵀ Aᵀ
  rwa [Matrix.nuclearNorm_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.l2_opNorm_conjTranspose, mul_comm] at h

private lemma nuclearNorm_conj_orthogonal {n : ℕ} {B_L B_R : Matrix (Fin n) (Fin n) ℝ}
    (hBL : B_Lᵀ * B_L = 1) (hBR : B_Rᵀ * B_R = 1) (M : Matrix (Fin n) (Fin n) ℝ) :
    nuclearNorm (B_L * M * B_Rᵀ) = nuclearNorm M := by
  rw [Matrix.nuclearNorm_mul_transpose_of_transpose_mul_self hBR (B_L * M),
    Matrix.nuclearNorm_mul_left_of_transpose_mul_self hBL M]

private lemma trace_conj_orthogonal_mul {n : ℕ} {B_L B_R : Matrix (Fin n) (Fin n) ℝ}
    (hBL : B_Lᵀ * B_L = 1) (hBR : B_Rᵀ * B_R = 1) (A B : Matrix (Fin n) (Fin n) ℝ) :
    ((B_L * A * B_Rᵀ)ᵀ * (B_L * B * B_Rᵀ)).trace = (Aᵀ * B).trace := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    show B_R * (Aᵀ * B_Lᵀ) * (B_L * B * B_Rᵀ) =
      B_R * (Aᵀ * (B_Lᵀ * B_L) * B) * B_Rᵀ by simp only [Matrix.mul_assoc],
    hBL, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc B_Rᵀ B_R, hBR, Matrix.one_mul]

/-- Coordinate projection `\overline{Z}'` retaining blocks `\{2, 3, 4\} \times \{2, 3, 4\} \setminus
\{(4, 4)\}`, i.e. entries `(i, j)` with `r \le i`, `r \le j`, and `(i < r + r' \lor j < r + r')`
(Eqs. (61), (71), `multiweight_main.tex`, L962–977, L1123–1131). -/
def coordTildeProj {n : ℕ} (r r' : ℕ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if r ≤ i.1 ∧ r ≤ j.1 ∧ (i.1 < r + r' ∨ j.1 < r + r') then Z i j else 0

theorem coordTildeProj_def {n : ℕ} (r r' : ℕ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    coordTildeProj r r' Z =
      Matrix.of fun i j ↦
        if r ≤ i.1 ∧ r ≤ j.1 ∧ (i.1 < r + r' ∨ j.1 < r + r') then Z i j else 0 := by rfl

@[simp]
theorem coordTildeProj_apply {n : ℕ} (r r' : ℕ) (Z : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    coordTildeProj r r' Z i j =
      if r ≤ i.1 ∧ r ≤ j.1 ∧ (i.1 < r + r' ∨ j.1 < r + r') then Z i j else 0 := by rfl

@[simp]
theorem coordTildeProj_zero {n : ℕ} (r r' : ℕ) :
    coordTildeProj (n := n) r r' 0 = 0 := by
  ext i j; simp [coordTildeProj_apply]

theorem coordTildeProj_add {n : ℕ} (r r' : ℕ) (Z₁ Z₂ : Matrix (Fin n) (Fin n) ℝ) :
    coordTildeProj r r' (Z₁ + Z₂) = coordTildeProj r r' Z₁ + coordTildeProj r r' Z₂ := by
  ext i j; simp only [coordTildeProj_apply, Matrix.add_apply]; split_ifs <;> ring

theorem coordTildeProj_smul {n : ℕ} (r r' : ℕ) (c : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    coordTildeProj r r' (c • Z) = c • coordTildeProj r r' Z := by
  ext i j; simp only [coordTildeProj_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring

@[simp]
theorem coordTildeProj_idem {n : ℕ} (r r' : ℕ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    coordTildeProj r r' (coordTildeProj r r' Z) = coordTildeProj r r' Z := by
  ext i j; simp only [coordTildeProj_apply]; split_ifs <;> rfl

/-- Rank bound `\mathrm{rank}(\overline{Z}') \le 2 r'` via row-band plus column-band split. -/
theorem rank_coordTildeProj_le {n : ℕ} (r r' : ℕ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    (coordTildeProj r r' Z).rank ≤ 2 * r' := by
  let A : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if r ≤ i.1 ∧ i.1 < r + r' ∧ r ≤ j.1 then Z i j else 0
  let B : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if r + r' ≤ i.1 ∧ r ≤ j.1 ∧ j.1 < r + r' then Z i j else 0
  have hsplit : coordTildeProj r r' Z = A + B := by
    ext i j
    simp only [coordTildeProj_apply, Matrix.add_apply, A, B, Matrix.of_apply]
    by_cases hir : r ≤ i.1
    · by_cases hjr : r ≤ j.1
      · by_cases hi' : i.1 < r + r' <;> by_cases hj' : j.1 < r + r'
        · have hnot : ¬ (r + r' ≤ i.1) := by omega
          simp [hir, hjr, hi', hj', hnot]
        · simp [hir, hjr, hi', hj']
        · have hle : r + r' ≤ i.1 := by omega
          simp [hir, hjr, hi', hj', hle]
        · simp [hir, hjr, hi', hj']
      · simp [hjr]
    · have hnot : ¬ (r + r' ≤ i.1) := by omega
      simp [hir, hnot]
  let P_row : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal fun i : Fin n ↦ if r ≤ i.1 ∧ i.1 < r + r' then 1 else 0
  let P_col : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal fun j : Fin n ↦ if r ≤ j.1 ∧ j.1 < r + r' then 1 else 0
  have hPA : P_row * A = A := by
    ext i j
    simp only [P_row, Matrix.diagonal_mul, A, Matrix.of_apply]
    by_cases hi1 : r ≤ i.1 <;> by_cases hi2 : i.1 < r + r' <;> by_cases hj : r ≤ j.1 <;>
      simp [hi1, hi2, hj]
  have hBP : B * P_col = B := by
    ext i j
    simp only [P_col, Matrix.mul_diagonal, B, Matrix.of_apply]
    by_cases hi : r + r' ≤ i.1 <;> by_cases hj1 : r ≤ j.1 <;> by_cases hj2 : j.1 < r + r' <;>
      simp [hi, hj1, hj2]
  have hcard_band : (Finset.univ.filter fun i : Fin n ↦ r ≤ i.1 ∧ i.1 < r + r').card ≤ r' := by
    let S := Finset.univ.filter fun i : Fin n ↦ r ≤ i.1 ∧ i.1 < r + r'
    have hinj : ∀ a ∈ S, ∀ b ∈ S, a.1 - r = b.1 - r → a = b := fun a ha b hb h ↦ by
      have ha' := (Finset.mem_filter.mp ha).2.1
      have hb' := (Finset.mem_filter.mp hb).2.1
      exact Fin.ext (by omega)
    have hmaps : ∀ a ∈ S, a.1 - r ∈ Finset.range r' := fun a ha ↦ by
      have ha' := (Finset.mem_filter.mp ha).2
      exact Finset.mem_range.mpr (by omega)
    exact (Finset.card_le_card_of_injOn (fun i : Fin n ↦ i.1 - r) hmaps hinj).trans
      (Finset.card_range r').le
  have hrank_P : ∀ P : Matrix (Fin n) (Fin n) ℝ,
      P = Matrix.diagonal (fun i : Fin n ↦ if r ≤ i.1 ∧ i.1 < r + r' then (1 : ℝ) else 0) →
      P.rank ≤ r' := by
    intro P hP
    rw [hP, Matrix.rank_diagonal, Fintype.card_subtype]
    refine (Finset.card_le_card fun i hi ↦ ?_).trans hcard_band
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ i, ?_⟩
    by_contra hnot
    exact hi.2 (by simp [hnot])
  have hrank_A : A.rank ≤ r' := by
    rw [← hPA]
    exact (Matrix.rank_mul_le_left _ _).trans (hrank_P P_row rfl)
  have hrank_B : B.rank ≤ r' := by
    rw [← hBP]
    exact (Matrix.rank_mul_le_right _ _).trans (hrank_P P_col rfl)
  rw [hsplit]
  exact (Matrix.rank_add_le A B).trans (by omega)

/-- Orthogonal projection `\mathcal{P}_{\widetilde{T}}(Z) =
B_L \mathrm{coordTildeProj}(r, r', B_L^\top Z B_R) B_R^\top` onto `\widetilde{T}`
(Eqs. (71)–(72), `multiweight_main.tex`, L1123–1138). -/
def tildeProj {n : ℕ} (B_L B_R : Matrix (Fin n) (Fin n) ℝ) (r r' : ℕ)
    (Z : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  B_L * coordTildeProj r r' (B_Lᵀ * Z * B_R) * B_Rᵀ

theorem tildeProj_def {n : ℕ} (B_L B_R : Matrix (Fin n) (Fin n) ℝ) (r r' : ℕ)
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    tildeProj B_L B_R r r' Z = B_L * coordTildeProj r r' (B_Lᵀ * Z * B_R) * B_Rᵀ := by rfl

/-- Auxiliary linear subspace `\widetilde{T} \subset T^\perp` defined in Eq. (71)
(`multiweight_main.tex`, L1123–1131). -/
def tildeSubspace {n : ℕ} (B_L B_R : Matrix (Fin n) (Fin n) ℝ) (r r' : ℕ) :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {Z | ∃ Z_bar : Matrix (Fin n) (Fin n) ℝ,
    coordTildeProj r r' Z_bar = Z_bar ∧ Z = B_L * Z_bar * B_Rᵀ}
  zero_mem' := ⟨0, coordTildeProj_zero r r', by simp⟩
  add_mem' {Z₁ Z₂} h₁ h₂ := by
    rcases h₁ with ⟨A₁, hA₁, rfl⟩
    rcases h₂ with ⟨A₂, hA₂, rfl⟩
    refine ⟨A₁ + A₂, by rw [coordTildeProj_add, hA₁, hA₂], ?_⟩
    simp only [Matrix.mul_add, Matrix.add_mul]
  smul_mem' c {Z} hZ := by
    rcases hZ with ⟨A, hA, rfl⟩
    refine ⟨c • A, by rw [coordTildeProj_smul, hA], ?_⟩
    simp only [Matrix.mul_smul, Matrix.smul_mul]

@[simp]
theorem mem_tildeSubspace_iff {n : ℕ} {B_L B_R : Matrix (Fin n) (Fin n) ℝ} {r r' : ℕ}
    {Z : Matrix (Fin n) (Fin n) ℝ} :
    Z ∈ tildeSubspace B_L B_R r r' ↔
      ∃ Z_bar : Matrix (Fin n) (Fin n) ℝ,
        coordTildeProj r r' Z_bar = Z_bar ∧ Z = B_L * Z_bar * B_Rᵀ := by rfl

theorem tildeProj_mem_tildeSubspace {n : ℕ} (B_L B_R : Matrix (Fin n) (Fin n) ℝ) (r r' : ℕ)
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    tildeProj B_L B_R r r' Z ∈ tildeSubspace B_L B_R r r' :=
  ⟨coordTildeProj r r' (B_Lᵀ * Z * B_R), coordTildeProj_idem r r' _, rfl⟩

theorem mem_tildeSubspace_iff_tildeProj_eq_self {n : ℕ}
    {B_L B_R : Matrix (Fin n) (Fin n) ℝ} (hBL : B_Lᵀ * B_L = 1) (hBR : B_Rᵀ * B_R = 1)
    {r r' : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ} :
    Z ∈ tildeSubspace B_L B_R r r' ↔ tildeProj B_L B_R r r' Z = Z := by
  constructor
  · rintro ⟨Z_bar, hZ_idem, rfl⟩
    rw [tildeProj_def]
    have hconj : B_Lᵀ * (B_L * Z_bar * B_Rᵀ) * B_R = Z_bar := by
      calc B_Lᵀ * (B_L * Z_bar * B_Rᵀ) * B_R
          = (B_Lᵀ * B_L) * Z_bar * (B_Rᵀ * B_R) := by simp only [Matrix.mul_assoc]
        _ = Z_bar := by rw [hBL, hBR, Matrix.one_mul, Matrix.mul_one]
    rw [hconj, hZ_idem]
  · intro h
    rw [← h]
    exact tildeProj_mem_tildeSubspace B_L B_R r r' Z

/-- Containment `\widetilde{T} \subset T^\perp` (Appendix C, Eq. (71), `multiweight_main.tex`,
L1121). -/
theorem tildeSubspace_le_orthogonal_supportSubspace {n r r' : ℕ}
    {U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {B_L B_R : Matrix (Fin n) (Fin n) ℝ}
    (hBL : B_Lᵀ * B_L = 1) (hBR : B_Rᵀ * B_R = 1)
    (hPU : subspaceProjMatrix U =
      B_L * Matrix.diagonal (fun i : Fin n ↦ if i.1 < r then (1 : ℝ) else 0) * B_Lᵀ)
    (hPV : subspaceProjMatrix V =
      B_R * Matrix.diagonal (fun i : Fin n ↦ if i.1 < r then (1 : ℝ) else 0) * B_Rᵀ)
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z ∈ tildeSubspace B_L B_R r r') :
    supportProj U V Z = 0 := by
  rcases mem_tildeSubspace_iff.mp hZ with ⟨Z_bar, hZ_idem, rfl⟩
  rw [supportProj_conj_orthogonal hBL hBR hPU hPV]
  have hT0 : coordSupportProj r Z_bar = 0 := by
    ext i j
    rw [← hZ_idem]
    simp only [coordSupportProj_apply, coordTildeProj_apply, Matrix.zero_apply]
    split_ifs <;> first | rfl | omega
  rw [hT0, Matrix.mul_zero, Matrix.zero_mul]

/-- Rank bound `\mathrm{rank}(\mathcal{P}_{\widetilde{T}}(Z)) \le 2 r'` (Eq. (71)). -/
theorem rank_tildeProj_le {n : ℕ} {B_L B_R : Matrix (Fin n) (Fin n) ℝ}
    (hBL : B_Lᵀ * B_L = 1) (hBR : B_Rᵀ * B_R = 1)
    (r r' : ℕ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    (tildeProj B_L B_R r r' Z).rank ≤ 2 * r' := by
  rw [tildeProj_def, Matrix.rank_mul_transpose_of_transpose_mul_self hBR,
    Matrix.rank_mul_left_of_transpose_mul_self hBL]
  exact rank_coordTildeProj_le r r' _

/-- Rotational invariance `\|\mathcal{P}_{\widetilde{T}}(Z)\|_* = \|\overline{Z}'\|_*`
(Eq. (72), `multiweight_main.tex`, L1135–1138). -/
theorem nuclearNorm_tildeProj_eq {n : ℕ} {B_L B_R : Matrix (Fin n) (Fin n) ℝ}
    (hBL : B_Lᵀ * B_L = 1) (hBR : B_Rᵀ * B_R = 1)
    (r r' : ℕ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    nuclearNorm (tildeProj B_L B_R r r' Z) = nuclearNorm (coordTildeProj r r' (B_Lᵀ * Z * B_R)) :=
  nuclearNorm_conj_orthogonal hBL hBR _

/-- Von Neumann trace-projection identity for `\mathcal{P}_{\widetilde{T}}(H)` inside
`\mathcal{P}_{T^\perp}(H)`: `\mathrm{Tr}(\mathcal{P}_{T^\perp}(H)^\top
\mathcal{P}_{\widetilde{T}}(H)) = \|\mathcal{P}_{\widetilde{T}}(H)\|_F^2`
(Appendix B, `multiweight_main.tex`, L861). -/
theorem trace_transpose_supportOrthProj_mul_tildeProj {n r r' : ℕ}
    {U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {B_L B_R : Matrix (Fin n) (Fin n) ℝ}
    (hBL : B_Lᵀ * B_L = 1) (hBR : B_Rᵀ * B_R = 1)
    (hPU : subspaceProjMatrix U =
      B_L * Matrix.diagonal (fun i : Fin n ↦ if i.1 < r then (1 : ℝ) else 0) * B_Lᵀ)
    (hPV : subspaceProjMatrix V =
      B_R * Matrix.diagonal (fun i : Fin n ↦ if i.1 < r then (1 : ℝ) else 0) * B_Rᵀ)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    ((supportOrthProj U V H)ᵀ * tildeProj B_L B_R r r' H).trace =
      matrixFrobNorm (tildeProj B_L B_R r r' H) ^ 2 := by
  refine trace_transpose_mul_eq_matrixFrobNorm_sq_of_sub_orth ?_
  have hBLt : B_L * B_Lᵀ = 1 := mul_eq_one_comm.mp hBL
  have hBRt : B_R * B_Rᵀ = 1 := mul_eq_one_comm.mp hBR
  let H_bar := B_Lᵀ * H * B_R
  have hH : H = B_L * H_bar * B_Rᵀ := by
    calc H = (B_L * B_Lᵀ) * H * (B_R * B_Rᵀ) := by rw [hBLt, hBRt, Matrix.one_mul, Matrix.mul_one]
      _ = B_L * H_bar * B_Rᵀ := by simp only [H_bar, Matrix.mul_assoc]
  have hW : supportOrthProj U V H = B_L * coordSupportOrthProj r H_bar * B_Rᵀ := by
    conv_lhs => rw [hH]
    exact supportOrthProj_conj_orthogonal hBL hBR hPU hPV H_bar
  have hsub : supportOrthProj U V H - tildeProj B_L B_R r r' H =
      B_L * (coordSupportOrthProj r H_bar - coordTildeProj r r' H_bar) * B_Rᵀ := by
    rw [hW, tildeProj_def]
    change B_L * coordSupportOrthProj r H_bar * B_Rᵀ - B_L * coordTildeProj r r' H_bar * B_Rᵀ = _
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub, tildeProj_def]
  change ((B_L * (coordSupportOrthProj r H_bar - coordTildeProj r r' H_bar) * B_Rᵀ)ᵀ *
      (B_L * coordTildeProj r r' H_bar * B_Rᵀ)).trace = 0
  rw [trace_conj_orthogonal_mul hBL hBR]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.sub_apply, coordSupportOrthProj_apply, coordTildeProj_apply]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hir : r ≤ i.1 <;> by_cases hjr : r ≤ j.1 <;>
    by_cases hi' : i.1 < r + r' <;> by_cases hj' : j.1 < r + r' <;>
    simp [hir, hjr, hi', hj']

end AuxiliarySubspaceTilde

/-! ### 2. Appendix C Weighted Null Space Property (Eqs. (57)–(73)) -/

section WeightedNullSpaceProperty

/-- For an orthonormal basis `B` whose first `r` columns span `U`,
`subspaceProjMatrix U = B * diag(i < r) * Bᵀ`. -/
theorem subspaceProjMatrix_eq_basis_diag {n r : ℕ} (hr : r ≤ n)
    {U : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : Bᵀ * B = 1) (hspan : colSubspace (basisBlock1 r hr B) = U) :
    subspaceProjMatrix U =
      B * Matrix.diagonal (fun i : Fin n ↦ if i.1 < r then (1 : ℝ) else 0) * Bᵀ := by
  have horth : (basisBlock1 r hr B).IsOrthonormalCols := isOrthonormalCols_basisBlock1 r hr hB
  rw [← hspan, subspaceProjMatrix_eq_mul_transpose horth]
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hr0 : r = 0
  · subst hr0
    simp
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    have h1 : (∑ k : Fin r, basisBlock1 r hr B i k * (basisBlock1 r hr B)ᵀ k j) =
        ∑ k ∈ Finset.univ.filter (fun m : Fin n ↦ m.1 < r), B i k * B j k := by
      refine Finset.sum_nbij' (fun k : Fin r ↦ ⟨k.1, Nat.lt_of_lt_of_le k.2 hr⟩)
        (fun m : Fin n ↦ if hm : m.1 < r then ⟨m.1, hm⟩ else ⟨0, hr_pos⟩) ?_ ?_ ?_ ?_ ?_
      · intro k _; simp [Finset.mem_filter, k.2]
      · intro m _; exact Finset.mem_univ _
      · intro k _; simp [k.2]
      · intro m hm
        have hm' := (Finset.mem_filter.mp hm).2
        simp [hm']
      · intro k _; simp [basisBlock1_apply]
    have h2 : (∑ x : Fin n,
        (B * Matrix.diagonal (fun m : Fin n ↦ if m.1 < r then (1 : ℝ) else 0)) i x * Bᵀ x j) =
        ∑ x ∈ Finset.univ.filter (fun m : Fin n ↦ m.1 < r), B i x * B j x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]
      split_ifs <;> ring
    exact h1.trans h2.symm

private lemma upperFactorL_mul_tail44_mul_transpose {n r r' : ℕ} (hr : r ≤ r')
    (θ_u θ_v : Fin r → ℝ) (lam1 gam1 : Fin r → ℝ)
    (lam2 gam2 : Fin (r' - r) → ℝ) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j : Fin n, M i j ≠ 0 → r + r' ≤ i.1 ∧ r + r' ≤ j.1) :
    upperFactorL n r r' θ_u lam1 lam2 * M *
        (upperFactorL n r r' θ_v gam1 gam2)ᵀ = M := by
  have hL : upperFactorL n r r' θ_u lam1 lam2 * M = M := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hj : r + r' ≤ j.1
    · by_cases hi : r + r' ≤ i.1
      · rw [Finset.sum_eq_single i]
        · have hi1 : ¬ (i.1 < r) := by omega
          have hi2 : ¬ (i.1 < 2 * r) := by omega
          have hi3 : ¬ (i.1 < r + r') := by omega
          simp [upperFactorL_apply, hi1, hi2, hi3]
        · intro x _ hx
          by_cases hx_tail : r + r' ≤ x.1
          · have hL0 : upperFactorL n r r' θ_u lam1 lam2 i x = 0 := by
              rw [upperFactorL_apply]
              have hne : x.1 ≠ i.1 := fun h ↦ hx (Fin.ext h)
              split_ifs <;> first | rfl | (exfalso; omega)
            rw [hL0, zero_mul]
          · have hM0 : M x j = 0 := by
              by_contra hne
              exact hx_tail (hM x j hne).1
            rw [hM0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      · have hM0 : M i j = 0 := by
          by_contra hne
          exact hi (hM i j hne).1
        rw [hM0]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hx_tail : r + r' ≤ x.1
        · have hL0 : upperFactorL n r r' θ_u lam1 lam2 i x = 0 := by
            rw [upperFactorL_apply]
            split_ifs <;> first | rfl | (exfalso; omega)
          rw [hL0, zero_mul]
        · have hMx0 : M x j = 0 := by
            by_contra hne
            exact hx_tail (hM x j hne).1
          rw [hMx0, mul_zero]
    · have hM0 : M i j = 0 := by
        by_contra hne
        exact hj (hM i j hne).2
      rw [hM0]
      exact Finset.sum_eq_zero fun x _ ↦ by
        have hMx0 : M x j = 0 := by
          by_contra hne
          exact hj (hM x j hne).2
        rw [hMx0, mul_zero]
  rw [hL]
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : r + r' ≤ i.1
  · by_cases hj : r + r' ≤ j.1
    · rw [Finset.sum_eq_single j]
      · have hj1 : ¬ (j.1 < r) := by omega
        have hj2 : ¬ (j.1 < 2 * r) := by omega
        have hj3 : ¬ (j.1 < r + r') := by omega
        simp [Matrix.transpose_apply, upperFactorL_apply, hj1, hj2, hj3]
      · intro y _ hy
        by_cases hy_tail : r + r' ≤ y.1
        · have hR0 : upperFactorL n r r' θ_v gam1 gam2 j y = 0 := by
            rw [upperFactorL_apply]
            have hne : y.1 ≠ j.1 := fun h ↦ hy (Fin.ext h)
            split_ifs <;> first | rfl | (exfalso; omega)
          rw [Matrix.transpose_apply, hR0, mul_zero]
        · have hM0 : M i y = 0 := by
            by_contra hne
            exact hy_tail (hM i y hne).2
          rw [hM0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j) h
    · have hM0 : M i j = 0 := by
        by_contra hne
        exact hj (hM i j hne).2
      rw [hM0]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hy_tail : r + r' ≤ y.1
      · have hR0 : upperFactorL n r r' θ_v gam1 gam2 j y = 0 := by
          rw [upperFactorL_apply]
          split_ifs <;> first | rfl | (exfalso; omega)
        rw [Matrix.transpose_apply, hR0, mul_zero]
      · have hMy0 : M i y = 0 := by
          by_contra hne
          exact hy_tail (hM i y hne).2
        rw [hMy0, zero_mul]
  · have hM0 : M i j = 0 := by
      by_contra hne
      exact hi (hM i j hne).1
    rw [hM0]
    exact Finset.sum_eq_zero fun y _ ↦ by
      have hMy0 : M i y = 0 := by
        by_contra hne
        exact hi (hM i y hne).1
      rw [hMy0, zero_mul]

private lemma upperFactorLLowerDiag_mul_coordSupportProj_mul_transpose {n r r' : ℕ}
    (θ_u θ_v : Fin r → ℝ) (lam1 gam1 : Fin r → ℝ) (lam2 gam2 : Fin (r' - r) → ℝ)
    (H_bar : Matrix (Fin n) (Fin n) ℝ) :
    upperFactorLLowerDiag n r r' θ_u lam1 lam2 * coordSupportProj r H_bar *
        (upperFactorLLowerDiag n r r' θ_v gam1 gam2)ᵀ = 0 := by
  ext i j
  rw [upperFactorLLowerDiag_def, upperFactorLLowerDiag_def, Matrix.diagonal_transpose,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.zero_apply, coordSupportProj_apply]
  by_cases hi : i.1 < r <;> by_cases hj : j.1 < r <;> simp [hi, hj]

private lemma upperFactorLHeadI_mul_coordTildeProj_mul_transpose {n r r' : ℕ}
    (θ_u θ_v : Fin r → ℝ) (lam1 gam1 : Fin r → ℝ) (H_bar : Matrix (Fin n) (Fin n) ℝ) :
    upperFactorLHeadI n r θ_u lam1 * coordTildeProj r r' H_bar *
        (upperFactorLHeadI n r θ_v gam1)ᵀ = coordTildeProj r r' H_bar := by
  ext i j
  rw [upperFactorLHeadI_def, upperFactorLHeadI_def, Matrix.diagonal_transpose,
    Matrix.mul_diagonal, Matrix.diagonal_mul, coordTildeProj_apply]
  by_cases hi : i.1 < r <;> by_cases hj : j.1 < r
  · have hnr : ¬ (r ≤ i.1) := by omega
    simp [hi, hj, hnr]
  · have hnr : ¬ (r ≤ i.1) := by omega
    simp [hi, hj, hnr]
  · have hnr : ¬ (r ≤ j.1) := by omega
    simp [hi, hj, hnr]
  · simp [hi, hj]

private lemma nuclearNorm_topLeftBlockEmbed_add_coordSupportOrthProj {n r : ℕ}
    (A11 : Matrix (Fin r) (Fin r) ℝ) (H_bar : Matrix (Fin n) (Fin n) ℝ) :
    nuclearNorm (topLeftBlockEmbed (n := n) A11 + coordSupportOrthProj r H_bar) =
      nuclearNorm (topLeftBlockEmbed (n := n) A11) +
        nuclearNorm (coordSupportOrthProj r H_bar) := by
  refine Matrix.nuclearNorm_add_eq_of_mul_transpose_eq_zero ?_ ?_
  · ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [topLeftBlockEmbed_apply, Matrix.transpose_apply, coordSupportOrthProj_apply]
    by_cases hx : x.1 < r
    · have hnr : ¬ (r ≤ x.1) := by omega
      simp [hx, hnr]
    · simp [hx]
  · ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [Matrix.transpose_apply, topLeftBlockEmbed_apply, coordSupportOrthProj_apply]
    by_cases hx : x.1 < r
    · have hnr : ¬ (r ≤ x.1) := by omega
      simp [hx, hnr]
    · simp [hx]

/-- **Eq. (65)** (Appendix C, `multiweight_main.tex`, L1015–1053): spectral-polarization upper
bound on `\|L \mathcal{P}_{\overline{T}}(\overline{H}) R^\top\|_*`. -/
theorem weighted_nsp_top_rows_bound {n r r' : ℕ} (hr : r ≤ r') (hrr' : r + r' ≤ n)
    (θ_u θ_v lam1 gam1 : Fin r → ℝ) (lam2 gam2 : Fin (r' - r) → ℝ)
    (hlam1 : ∀ i, lam1 i ∈ Set.Icc 0 1) (hlam2 : ∀ k, lam2 k ∈ Set.Icc 0 1)
    (hgam1 : ∀ i, gam1 i ∈ Set.Icc 0 1) (hgam2 : ∀ k, gam2 k ∈ Set.Icc 0 1)
    (H_bar : Matrix (Fin n) (Fin n) ℝ) :
    nuclearNorm (upperFactorL n r r' θ_u lam1 lam2 * coordSupportProj r H_bar *
        (upperFactorL n r r' θ_v gam1 gam2)ᵀ) ≤
      alpha3 θ_u θ_v lam1 gam1 * nuclearNorm (coordSupportProj r H_bar) := by
  let L := upperFactorL n r r' θ_u lam1 lam2
  let R := upperFactorL n r r' θ_v gam1 gam2
  let L_top := upperFactorLTopRows n r r' θ_u lam1 lam2
  let L_low := upperFactorLLowerDiag n r r' θ_u lam1 lam2
  let R_top := upperFactorLTopRows n r r' θ_v gam1 gam2
  let R_low := upperFactorLLowerDiag n r r' θ_v gam1 gam2
  let HT := coordSupportProj r H_bar
  have hL_eq : L = L_top + L_low := upperFactorL_eq_topRows_add_lowerDiag n r r' θ_u lam1 lam2
  have hR_eq : R = R_top + R_low := upperFactorL_eq_topRows_add_lowerDiag n r r' θ_v gam1 gam2
  have hzero : L_low * HT * R_lowᵀ = 0 :=
    upperFactorLLowerDiag_mul_coordSupportProj_mul_transpose θ_u θ_v lam1 gam1 lam2 gam2 H_bar
  have hid : L * HT * Rᵀ = L_top * HT * Rᵀ + L_low * HT * R_topᵀ := by
    calc L * HT * Rᵀ = (L_top + L_low) * HT * Rᵀ := by rw [hL_eq]
      _ = L_top * HT * Rᵀ + L_low * HT * Rᵀ := by simp only [Matrix.add_mul]
      _ = L_top * HT * Rᵀ + L_low * HT * (R_top + R_low)ᵀ := by rw [hR_eq]
      _ = L_top * HT * Rᵀ + (L_low * HT * R_topᵀ + L_low * HT * R_lowᵀ) := by
          rw [Matrix.transpose_add, Matrix.mul_add]
      _ = L_top * HT * Rᵀ + L_low * HT * R_topᵀ := by rw [hzero, add_zero]
  have h1 : nuclearNorm (L_top * HT * Rᵀ) ≤
      ‖L_top‖ * nuclearNorm HT * ‖R‖ := by
    calc nuclearNorm (L_top * HT * Rᵀ)
        ≤ nuclearNorm (L_top * HT) * ‖Rᵀ‖ := nuclearNorm_mul_le_mul_opNorm _ _
      _ ≤ (‖L_top‖ * nuclearNorm HT) * ‖Rᵀ‖ :=
          mul_le_mul_of_nonneg_right (nuclearNorm_mul_le_opNorm_mul L_top HT) (norm_nonneg _)
      _ = ‖L_top‖ * nuclearNorm HT * ‖R‖ := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  have h2 : nuclearNorm (L_low * HT * R_topᵀ) ≤
      ‖L_low‖ * nuclearNorm HT * ‖R_top‖ := by
    calc nuclearNorm (L_low * HT * R_topᵀ)
        ≤ nuclearNorm (L_low * HT) * ‖R_topᵀ‖ := nuclearNorm_mul_le_mul_opNorm _ _
      _ ≤ (‖L_low‖ * nuclearNorm HT) * ‖R_topᵀ‖ :=
          mul_le_mul_of_nonneg_right (nuclearNorm_mul_le_opNorm_mul L_low HT) (norm_nonneg _)
      _ = ‖L_low‖ * nuclearNorm HT * ‖R_top‖ := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  have hR_le : ‖R‖ ≤ 1 := l2_opNorm_upperFactorL_le_one hr hrr' θ_v gam1 gam2 hgam1 hgam2
  have hL_low_le : ‖L_low‖ ≤ 1 := l2_opNorm_upperFactorLLowerDiag_le_one θ_u lam1 lam2 hlam1 hlam2
  have hL_top_eq : ‖L_top‖ = finMaxNonneg (fun i ↦ alpha3Term (lam1 i) (θ_u i)) :=
    l2_opNorm_upperFactorLTopRows (by omega) θ_u lam1 lam2
  have hR_top_eq : ‖R_top‖ = finMaxNonneg (fun i ↦ alpha3Term (gam1 i) (θ_v i)) :=
    l2_opNorm_upperFactorLTopRows (by omega) θ_v gam1 gam2
  have ht_nn : 0 ≤ nuclearNorm HT := Matrix.nuclearNorm_nonneg HT
  have h1' : nuclearNorm (L_top * HT * Rᵀ) ≤ ‖L_top‖ * nuclearNorm HT :=
    h1.trans (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) ht_nn) hR_le)
  have h2' : nuclearNorm (L_low * HT * R_topᵀ) ≤ ‖R_top‖ * nuclearNorm HT := by
    have ha : ‖L_low‖ * nuclearNorm HT * ‖R_top‖ ≤ (1 * nuclearNorm HT) * ‖R_top‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL_low_le ht_nn) (norm_nonneg _)
    linarith
  calc nuclearNorm (L * HT * Rᵀ)
      = nuclearNorm (L_top * HT * Rᵀ + L_low * HT * R_topᵀ) := by rw [hid]
    _ ≤ nuclearNorm (L_top * HT * Rᵀ) + nuclearNorm (L_low * HT * R_topᵀ) :=
        Matrix.nuclearNorm_add_le _ _
    _ ≤ ‖L_top‖ * nuclearNorm HT + ‖R_top‖ * nuclearNorm HT := add_le_add h1' h2'
    _ = alpha3 θ_u θ_v lam1 gam1 * nuclearNorm HT := by
        rw [alpha3_def, hL_top_eq, hR_top_eq]; ring

/-- **Eq. (68)** (Appendix C, `multiweight_main.tex`, L1083–1106): spectral-polarization upper
bound on `\|L \overline{H}' R^\top - \overline{H}'\|_*`. -/
theorem weighted_nsp_prime_diff_bound {n r r' : ℕ} (hr : r ≤ r') (hrr' : r + r' ≤ n)
    (θ_u θ_v lam1 gam1 : Fin r → ℝ) (lam2 gam2 : Fin (r' - r) → ℝ)
    (hlam1 : ∀ i, lam1 i ∈ Set.Icc 0 1) (_hlam2 : ∀ k, lam2 k ∈ Set.Icc 0 1)
    (hgam1 : ∀ i, gam1 i ∈ Set.Icc 0 1) (hgam2 : ∀ k, gam2 k ∈ Set.Icc 0 1)
    (H_bar : Matrix (Fin n) (Fin n) ℝ) :
    nuclearNorm (upperFactorL n r r' θ_u lam1 lam2 * coordTildeProj r r' H_bar *
        (upperFactorL n r r' θ_v gam1 gam2)ᵀ - coordTildeProj r r' H_bar) ≤
      alpha4 θ_u θ_v lam1 gam1 lam2 gam2 * nuclearNorm (coordTildeProj r r' H_bar) := by
  let L := upperFactorL n r r' θ_u lam1 lam2
  let R := upperFactorL n r r' θ_v gam1 gam2
  let L_head := upperFactorLHeadI n r θ_u lam1
  let R_head := upperFactorLHeadI n r θ_v gam1
  let L_prime := upperFactorLPrime n r r' θ_u lam1 lam2
  let R_prime := upperFactorLPrime n r r' θ_v gam1 gam2
  let Hp := coordTildeProj r r' H_bar
  have hL_sub : L - L_head = L_prime := upperFactorL_sub_headI_eq_prime n r r' θ_u lam1 lam2
  have hR_sub : R - R_head = R_prime := upperFactorL_sub_headI_eq_prime n r r' θ_v gam1 gam2
  have hhead : L_head * Hp * R_headᵀ = Hp :=
    upperFactorLHeadI_mul_coordTildeProj_mul_transpose θ_u θ_v lam1 gam1 H_bar
  have hid : L * Hp * Rᵀ - Hp = L_prime * Hp * Rᵀ + L_head * Hp * R_primeᵀ := by
    calc L * Hp * Rᵀ - Hp = L * Hp * Rᵀ - L_head * Hp * R_headᵀ := by rw [hhead]
      _ = (L - L_head) * Hp * Rᵀ + L_head * Hp * (R - R_head)ᵀ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub]
          abel
      _ = L_prime * Hp * Rᵀ + L_head * Hp * R_primeᵀ := by rw [hL_sub, hR_sub]
  have h1 : nuclearNorm (L_prime * Hp * Rᵀ) ≤ ‖L_prime‖ * nuclearNorm Hp * ‖R‖ := by
    calc nuclearNorm (L_prime * Hp * Rᵀ)
        ≤ nuclearNorm (L_prime * Hp) * ‖Rᵀ‖ := nuclearNorm_mul_le_mul_opNorm _ _
      _ ≤ (‖L_prime‖ * nuclearNorm Hp) * ‖Rᵀ‖ :=
          mul_le_mul_of_nonneg_right (nuclearNorm_mul_le_opNorm_mul L_prime Hp) (norm_nonneg _)
      _ = ‖L_prime‖ * nuclearNorm Hp * ‖R‖ := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  have h2 : nuclearNorm (L_head * Hp * R_primeᵀ) ≤
      ‖L_head‖ * nuclearNorm Hp * ‖R_prime‖ := by
    calc nuclearNorm (L_head * Hp * R_primeᵀ)
        ≤ nuclearNorm (L_head * Hp) * ‖R_primeᵀ‖ := nuclearNorm_mul_le_mul_opNorm _ _
      _ ≤ (‖L_head‖ * nuclearNorm Hp) * ‖R_primeᵀ‖ :=
          mul_le_mul_of_nonneg_right (nuclearNorm_mul_le_opNorm_mul L_head Hp) (norm_nonneg _)
      _ = ‖L_head‖ * nuclearNorm Hp * ‖R_prime‖ := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  have hR_le : ‖R‖ ≤ 1 := l2_opNorm_upperFactorL_le_one hr hrr' θ_v gam1 gam2 hgam1 hgam2
  have hL_head_le : ‖L_head‖ ≤ 1 := l2_opNorm_upperFactorLHeadI_le_one θ_u lam1 hlam1
  have hL_prime_eq : ‖L_prime‖ = Real.sqrt (dMax θ_u lam1 lam2) :=
    l2_opNorm_upperFactorLPrime hr hrr' θ_u lam1 lam2
  have hR_prime_eq : ‖R_prime‖ = Real.sqrt (dMax θ_v gam1 gam2) :=
    l2_opNorm_upperFactorLPrime hr hrr' θ_v gam1 gam2
  have hp_nn : 0 ≤ nuclearNorm Hp := Matrix.nuclearNorm_nonneg Hp
  have h1' : nuclearNorm (L_prime * Hp * Rᵀ) ≤ ‖L_prime‖ * nuclearNorm Hp :=
    h1.trans (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) hp_nn) hR_le)
  have h2' : nuclearNorm (L_head * Hp * R_primeᵀ) ≤ ‖R_prime‖ * nuclearNorm Hp := by
    have ha : ‖L_head‖ * nuclearNorm Hp * ‖R_prime‖ ≤ (1 * nuclearNorm Hp) * ‖R_prime‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL_head_le hp_nn) (norm_nonneg _)
    linarith
  calc nuclearNorm (L * Hp * Rᵀ - Hp)
      = nuclearNorm (L_prime * Hp * Rᵀ + L_head * Hp * R_primeᵀ) := by rw [hid]
    _ ≤ nuclearNorm (L_prime * Hp * Rᵀ) + nuclearNorm (L_head * Hp * R_primeᵀ) :=
        Matrix.nuclearNorm_add_le _ _
    _ ≤ ‖L_prime‖ * nuclearNorm Hp + ‖R_prime‖ * nuclearNorm Hp := add_le_add h1' h2'
    _ = alpha4 θ_u θ_v lam1 gam1 lam2 gam2 * nuclearNorm Hp := by
        rw [alpha4_def, hL_prime_eq, hR_prime_eq]; ring

private lemma nuclearNorm_coordSupportOrthProj_eq {n r : ℕ} (hr : r ≤ n)
    {U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {B_L B_R : Matrix (Fin n) (Fin n) ℝ} (hBL : B_Lᵀ * B_L = 1) (hBR : B_Rᵀ * B_R = 1)
    (hU_span : colSubspace (basisBlock1 r hr B_L) = U)
    (hV_span : colSubspace (basisBlock1 r hr B_R) = V)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    nuclearNorm (coordSupportOrthProj r (B_Lᵀ * H * B_R)) =
      nuclearNorm (supportOrthProj U V H) := by
  have hPU := subspaceProjMatrix_eq_basis_diag hr hBL hU_span
  have hPV := subspaceProjMatrix_eq_basis_diag hr hBR hV_span
  have hH_conj : H = B_L * (B_Lᵀ * H * B_R) * B_Rᵀ := by
    calc H = (B_L * B_Lᵀ) * H * (B_R * B_Rᵀ) := by
          rw [mul_eq_one_comm.mp hBL, mul_eq_one_comm.mp hBR, Matrix.one_mul, Matrix.mul_one]
      _ = B_L * (B_Lᵀ * H * B_R) * B_Rᵀ := by simp only [Matrix.mul_assoc]
  conv_rhs => rw [hH_conj, supportOrthProj_conj_orthogonal hBL hBR hPU hPV]
  exact (nuclearNorm_conj_orthogonal hBL hBR _).symm

private lemma nuclearNorm_coordSupportProj_eq {n r : ℕ} (hr : r ≤ n)
    {U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {B_L B_R : Matrix (Fin n) (Fin n) ℝ} (hBL : B_Lᵀ * B_L = 1) (hBR : B_Rᵀ * B_R = 1)
    (hU_span : colSubspace (basisBlock1 r hr B_L) = U)
    (hV_span : colSubspace (basisBlock1 r hr B_R) = V)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    nuclearNorm (coordSupportProj r (B_Lᵀ * H * B_R)) = nuclearNorm (supportProj U V H) := by
  have hPU := subspaceProjMatrix_eq_basis_diag hr hBL hU_span
  have hPV := subspaceProjMatrix_eq_basis_diag hr hBR hV_span
  have hH_conj : H = B_L * (B_Lᵀ * H * B_R) * B_Rᵀ := by
    calc H = (B_L * B_Lᵀ) * H * (B_R * B_Rᵀ) := by
          rw [mul_eq_one_comm.mp hBL, mul_eq_one_comm.mp hBR, Matrix.one_mul, Matrix.mul_one]
      _ = B_L * (B_Lᵀ * H * B_R) * B_Rᵀ := by simp only [Matrix.mul_assoc]
  conv_rhs => rw [hH_conj, supportProj_conj_orthogonal hBL hBR hPU hPV]
  exact (nuclearNorm_conj_orthogonal hBL hBR _).symm

private lemma trace_transpose_supportOrthProj_mul_tildeProj_of_span {n r r' : ℕ} (hr : r ≤ n)
    {U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {B_L B_R : Matrix (Fin n) (Fin n) ℝ} (hBL : B_Lᵀ * B_L = 1) (hBR : B_Rᵀ * B_R = 1)
    (hU_span : colSubspace (basisBlock1 r hr B_L) = U)
    (hV_span : colSubspace (basisBlock1 r hr B_R) = V)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    ((supportOrthProj U V H)ᵀ * tildeProj B_L B_R r r' H).trace =
      matrixFrobNorm (tildeProj B_L B_R r r' H) ^ 2 :=
  trace_transpose_supportOrthProj_mul_tildeProj hBL hBR
    (subspaceProjMatrix_eq_basis_diag hr hBL hU_span)
    (subspaceProjMatrix_eq_basis_diag hr hBR hV_span) H

/-- **Weighted Null Space Property (block-split form for super-subspaces)**: for any
`r`-dimensional subspaces `U, V` containing `colSubspace (X.truncatedSVD r)` and
`rowSubspace (X.truncatedSVD r)`, adapted orthonormal bases `(B_L, B_R)` spanning `(U, V)`, and
multi-weight optimality pair `(X, X_hat)`, bounds `\|\mathcal{P}_{T^\perp}(H)\|_*` directly by the
`L * HT * Rᵀ` and `L * Hp * Rᵀ - Hp` block nuclear norms plus `2 \|X_{r^+}\|_*`. -/
theorem weighted_nsp_block_split_of_bases_super {n r r' : ℕ} (hr : r ≤ r') (hrr' : r + r' ≤ n)
    {X X_hat : Matrix (Fin n) (Fin n) ℝ}
    {U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hU_le : colSubspace (X.truncatedSVD r) ≤ U)
    (hV_le : rowSubspace (X.truncatedSVD r) ≤ V)
    {U_prior V_prior : Matrix (Fin n) (Fin r') ℝ}
    {B_L B_R : Matrix (Fin n) (Fin n) ℝ}
    (hBL : B_Lᵀ * B_L = 1) (hBR : B_Rᵀ * B_R = 1)
    (hU_span : colSubspace (basisBlock1 r (by omega) B_L) = U)
    (hV_span : colSubspace (basisBlock1 r (by omega) B_R) = V)
    {θ_u θ_v : Fin r → ℝ}
    (hUp : U_prior = B_L * priorCoordMatrix n r r' θ_u)
    (hVp : V_prior = B_R * priorCoordMatrix n r r' θ_v)
    {lam gam : Fin r' → ℝ}
    (hlam : ∀ j, lam j ∈ Set.Icc 0 1) (hgam : ∀ j, gam j ∈ Set.Icc 0 1)
    (hopt : nuclearNorm (multiWeightMatrix U_prior lam * X_hat * multiWeightMatrix V_prior gam) ≤
      nuclearNorm (multiWeightMatrix U_prior lam * X * multiWeightMatrix V_prior gam)) :
    let H := X_hat - X
    let H_bar := B_Lᵀ * H * B_R
    let L := upperFactorL n r r' θ_u (splitWeights1 hr lam) (splitWeights2 r lam)
    let R := upperFactorL n r r' θ_v (splitWeights1 hr gam) (splitWeights2 r gam)
    nuclearNorm (supportOrthProj U V H) ≤
      nuclearNorm (L * coordSupportProj r H_bar * Rᵀ) +
      nuclearNorm (L * coordTildeProj r r' H_bar * Rᵀ - coordTildeProj r r' H_bar) +
      2 * nuclearNorm (truncatedSVDResidual X r) := by
  intro H H_bar L R
  let X_r := X.truncatedSVD r
  let lam1 := splitWeights1 hr lam
  let gam1 := splitWeights1 hr gam
  let Q_U := multiWeightMatrix U_prior lam
  let Q_V := multiWeightMatrix V_prior gam
  let O_L := orthFactorO n r θ_u lam1
  let O_R := orthFactorO n r θ_v gam1
  let X_res := truncatedSVDResidual X r
  let X_r_bar := B_Lᵀ * X_r * B_R
  let A_core : Matrix (Fin n) (Fin n) ℝ :=
    topLeftBlockEmbed
      (Matrix.diagonal (deltaDiag θ_u lam1) * topLeftBlock r (by omega) X_r_bar *
        Matrix.diagonal (deltaDiag θ_v gam1))
  have h2r : 2 * r ≤ n := by omega
  have hOL : O_Lᵀ * O_L = 1 := orthFactorO_transpose_mul_self h2r θ_u lam1
  have hOR : O_Rᵀ * O_R = 1 := orthFactorO_transpose_mul_self h2r θ_v gam1
  have hBOL : (B_L * O_L)ᵀ * (B_L * O_L) = 1 := by
    calc (B_L * O_L)ᵀ * (B_L * O_L)
        = O_Lᵀ * (B_Lᵀ * B_L) * O_L := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hBL, Matrix.mul_one, hOL]
  have hBOR : (B_R * O_R)ᵀ * (B_R * O_R) = 1 := by
    calc (B_R * O_R)ᵀ * (B_R * O_R)
        = O_Rᵀ * (B_Rᵀ * B_R) * O_R := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hBR, Matrix.mul_one, hOR]
  have hU_orth : U_prior.IsOrthonormalCols := by
    rw [hUp, Matrix.isOrthonormalCols_iff, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc B_Lᵀ B_L, hBL, Matrix.one_mul]
    exact Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_priorCoordMatrix hrr' θ_u)
  have hV_orth : V_prior.IsOrthonormalCols := by
    rw [hVp, Matrix.isOrthonormalCols_iff, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc B_Rᵀ B_R, hBR, Matrix.one_mul]
    exact Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_priorCoordMatrix hrr' θ_v)
  have hQU_norm : ‖Q_U‖ ≤ 1 := l2_opNorm_multiWeightMatrix_le_one hU_orth hlam
  have hQV_norm : ‖Q_V‖ ≤ 1 := l2_opNorm_multiWeightMatrix_le_one hV_orth hgam
  have hres_bound : nuclearNorm (Q_U * X_res * Q_V) ≤ nuclearNorm X_res := by
    calc nuclearNorm (Q_U * X_res * Q_V)
        ≤ nuclearNorm (Q_U * X_res) * ‖Q_V‖ := nuclearNorm_mul_le_mul_opNorm _ _
      _ ≤ (‖Q_U‖ * nuclearNorm X_res) * ‖Q_V‖ :=
          mul_le_mul_of_nonneg_right (nuclearNorm_mul_le_opNorm_mul Q_U X_res) (norm_nonneg _)
      _ ≤ (1 * nuclearNorm X_res) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hQU_norm (Matrix.nuclearNorm_nonneg _)) hQV_norm
            (norm_nonneg _) (mul_nonneg zero_le_one (Matrix.nuclearNorm_nonneg _))
      _ = nuclearNorm X_res := by ring
  have hU_sub : colSubspace X_r ≤ colSubspace (basisBlock1 r (by omega) B_L) :=
    hU_le.trans_eq hU_span.symm
  have hV_sub : rowSubspace X_r ≤ colSubspace (basisBlock1 r (by omega) B_R) :=
    hV_le.trans_eq hV_span.symm
  have hcore_eq : L * X_r_bar * Rᵀ = A_core :=
    upperFactorL_mul_basis_conj_lowRank_mul_transpose hr hBL hBR hU_sub hV_sub θ_u θ_v lam gam
  have hQXrQ : Q_U * X_r * Q_V = (B_L * O_L) * A_core * (B_R * O_R)ᵀ := by
    dsimp only [Q_U, Q_V]
    rw [multiWeightMatrix_mul_lowRank_mul_eq hr hrr' hBL hBR hUp hVp hU_sub hV_sub lam gam]
    dsimp only [O_L, O_R, A_core, X_r_bar, X_r, lam1, gam1]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hQ_Xr_nuc : nuclearNorm (Q_U * X_r * Q_V) = nuclearNorm A_core := by
    rw [hQXrQ]
    exact nuclearNorm_conj_orthogonal hBOL hBOR A_core
  have hRHS : nuclearNorm (Q_U * X * Q_V) ≤
      nuclearNorm A_core + nuclearNorm (Q_U * X_res * Q_V) := by
    have hsplit : Q_U * X * Q_V = Q_U * X_r * Q_V + Q_U * X_res * Q_V := by
      rw [← truncatedSVD_add_residual X r, Matrix.mul_add, Matrix.add_mul]
    rw [hsplit, ← hQ_Xr_nuc]
    exact Matrix.nuclearNorm_add_le _ _
  have hQXrH : Q_U * (X_r + H) * Q_V =
      (B_L * O_L) * (L * (X_r_bar + H_bar) * Rᵀ) * (B_R * O_R)ᵀ := by
    dsimp only [Q_U, Q_V]
    rw [multiWeightMatrix_mul_mul_eq_qr hr hrr' hBL hBR hUp hVp lam gam (X_r + H)]
    have hconj : B_Lᵀ * (X_r + H) * B_R = X_r_bar + H_bar := by
      simp only [X_r_bar, H_bar, Matrix.mul_add, Matrix.add_mul]
    rw [hconj]
    dsimp only [O_L, O_R, L, R, lam1, gam1]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hLHS1 : nuclearNorm (L * (X_r_bar + H_bar) * Rᵀ) - nuclearNorm (Q_U * X_res * Q_V) ≤
      nuclearNorm (Q_U * X_hat * Q_V) := by
    have hsplit : Q_U * (X_r + H) * Q_V = Q_U * X_hat * Q_V - Q_U * X_res * Q_V := by
      have hXH : X_r + H = X_hat - X_res := by
        dsimp [X_r, H, X_res]
        rw [truncatedSVDResidual_def]
        abel
      rw [hXH, Matrix.mul_sub, Matrix.sub_mul]
    have htri : nuclearNorm (Q_U * (X_r + H) * Q_V) ≤
        nuclearNorm (Q_U * X_hat * Q_V) + nuclearNorm (Q_U * X_res * Q_V) := by
      rw [hsplit, sub_eq_add_neg, ← Matrix.nuclearNorm_neg (Q_U * X_res * Q_V)]
      exact Matrix.nuclearNorm_add_le _ _
    have heq_nuc : nuclearNorm (Q_U * (X_r + H) * Q_V) =
        nuclearNorm (L * (X_r_bar + H_bar) * Rᵀ) := by
      rw [hQXrH]
      exact nuclearNorm_conj_orthogonal hBOL hBOR _
    linarith
  let HT := coordSupportProj r H_bar
  let HTp := coordSupportOrthProj r H_bar
  let Hp := coordTildeProj r r' H_bar
  let H44 := HTp - Hp
  have hH_split : H_bar = HT + Hp + H44 := by
    have hsum : HT + HTp = H_bar := by
      ext i j
      simp only [HT, HTp, Matrix.add_apply, coordSupportProj_apply, coordSupportOrthProj_apply]
      by_cases hi : i.1 < r <;> by_cases hj : j.1 < r
      · simp [hi, not_le.mpr hi]
      · simp [hi, not_le.mpr hi]
      · simp [hj, not_le.mpr hj]
      · simp [hi, hj, not_lt.mp hi, not_lt.mp hj]
    dsimp [H44]
    rw [← hsum]
    abel
  have hH44_prop : ∀ i j : Fin n, H44 i j ≠ 0 → r + r' ≤ i.1 ∧ r + r' ≤ j.1 := by
    intro i j hij
    dsimp [H44, HTp, Hp] at hij
    simp only [coordSupportOrthProj_apply, coordTildeProj_apply] at hij
    by_contra hnot
    push Not at hnot
    by_cases hir : r ≤ i.1 <;> by_cases hjr : r ≤ j.1
    · by_cases hi' : i.1 < r + r'
      · exact hij (by simp [hir, hjr, hi'])
      · have hj' : j.1 < r + r' := hnot (by omega)
        exact hij (by simp [hir, hjr, hj'])
    · exact hij (by simp [hir, hjr])
    · exact hij (by simp [hir, hjr])
    · exact hij (by simp [hir, hjr])
  have hLH44 : L * H44 * Rᵀ = H44 :=
    upperFactorL_mul_tail44_mul_transpose hr θ_u θ_v lam1 gam1
      (splitWeights2 r lam) (splitWeights2 r gam) hH44_prop
  have hcore_id : A_core + HTp =
      L * (X_r_bar + H_bar) * Rᵀ + (-(L * HT * Rᵀ)) + (-(L * Hp * Rᵀ - Hp)) := by
    conv_lhs => rw [← hcore_eq]
    have h1 : L * (X_r_bar + H_bar) * Rᵀ =
        L * X_r_bar * Rᵀ + L * HT * Rᵀ + L * Hp * Rᵀ + L * H44 * Rᵀ := by
      conv_lhs => rw [hH_split]
      simp only [Matrix.mul_add, Matrix.add_mul]
      abel
    rw [h1, hLH44]
    have h44 : H44 + Hp = HTp := sub_add_cancel HTp Hp
    rw [← h44]
    abel
  have hcore_tri : nuclearNorm A_core + nuclearNorm HTp ≤
      nuclearNorm (L * (X_r_bar + H_bar) * Rᵀ) + nuclearNorm (L * HT * Rᵀ) +
        nuclearNorm (L * Hp * Rᵀ - Hp) := by
    rw [← nuclearNorm_topLeftBlockEmbed_add_coordSupportOrthProj _ H_bar]
    change nuclearNorm (A_core + HTp) ≤ _
    rw [hcore_id]
    have htri1 := Matrix.nuclearNorm_add_le
      (L * (X_r_bar + H_bar) * Rᵀ + -(L * HT * Rᵀ)) (-(L * Hp * Rᵀ - Hp))
    have htri2 := Matrix.nuclearNorm_add_le (L * (X_r_bar + H_bar) * Rᵀ) (-(L * HT * Rᵀ))
    rw [Matrix.nuclearNorm_neg] at htri1
    rw [Matrix.nuclearNorm_neg] at htri2
    linarith
  have h53 : nuclearNorm HTp ≤
      nuclearNorm (L * HT * Rᵀ) + nuclearNorm (L * Hp * Rᵀ - Hp) +
        2 * nuclearNorm (Q_U * X_res * Q_V) := by linarith
  have hHTp_eq : nuclearNorm HTp = nuclearNorm (supportOrthProj U V H) :=
    nuclearNorm_coordSupportOrthProj_eq (by omega) hBL hBR hU_span hV_span H
  rw [← hHTp_eq]
  change nuclearNorm HTp ≤ nuclearNorm (L * HT * Rᵀ) + nuclearNorm (L * Hp * Rᵀ - Hp) +
    2 * nuclearNorm X_res
  linarith

/-- **Weighted Null Space Property (Eq. (73), super-subspace basis form)**
(Appendix C, `multiweight_main.tex`, L923–1146): version of `weighted_nsp_of_bases` allowing
`r`-dimensional super-subspaces `U ⊇ colSubspace (X.truncatedSVD r)` and
`V ⊇ rowSubspace (X.truncatedSVD r)` (e.g., when `X.rank < r`). -/
theorem weighted_nsp_of_bases_super {n r r' : ℕ} (hr : r ≤ r') (hrr' : r + r' ≤ n)
    {X X_hat : Matrix (Fin n) (Fin n) ℝ}
    {U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hU_le : colSubspace (X.truncatedSVD r) ≤ U)
    (hV_le : rowSubspace (X.truncatedSVD r) ≤ V)
    {U_prior V_prior : Matrix (Fin n) (Fin r') ℝ}
    {B_L B_R : Matrix (Fin n) (Fin n) ℝ}
    (hBL : B_Lᵀ * B_L = 1) (hBR : B_Rᵀ * B_R = 1)
    (hU_span : colSubspace (basisBlock1 r (by omega) B_L) = U)
    (hV_span : colSubspace (basisBlock1 r (by omega) B_R) = V)
    {θ_u θ_v : Fin r → ℝ}
    (hUp : U_prior = B_L * priorCoordMatrix n r r' θ_u)
    (hVp : V_prior = B_R * priorCoordMatrix n r r' θ_v)
    {lam gam : Fin r' → ℝ}
    (hlam : ∀ j, lam j ∈ Set.Icc 0 1) (hgam : ∀ j, gam j ∈ Set.Icc 0 1)
    (hopt : nuclearNorm (multiWeightMatrix U_prior lam * X_hat * multiWeightMatrix V_prior gam) ≤
      nuclearNorm (multiWeightMatrix U_prior lam * X * multiWeightMatrix V_prior gam)) :
    let H := X_hat - X
    let lam1 := splitWeights1 hr lam
    let lam2 := splitWeights2 r lam
    let gam1 := splitWeights1 hr gam
    let gam2 := splitWeights2 r gam
    nuclearNorm (supportOrthProj U V H) ≤
      alpha3 θ_u θ_v lam1 gam1 * nuclearNorm (supportProj U V H) +
      alpha4 θ_u θ_v lam1 gam1 lam2 gam2 * nuclearNorm (tildeProj B_L B_R r r' H) +
      2 * nuclearNorm (truncatedSVDResidual X r) := by
  intro H lam1 lam2 gam1 gam2
  let H_bar := B_Lᵀ * H * B_R
  have hsplit := weighted_nsp_block_split_of_bases_super hr hrr' hU_le hV_le hBL hBR
    hU_span hV_span hUp hVp hlam hgam hopt
  dsimp only at hsplit
  have hlam1_bd : ∀ i, lam1 i ∈ Set.Icc 0 1 := fun i ↦ by
    dsimp [lam1]; rw [splitWeights1_apply]; exact hlam _
  have hlam2_bd : ∀ k, lam2 k ∈ Set.Icc 0 1 := fun k ↦ by
    dsimp [lam2]; rw [splitWeights2_apply]; exact hlam _
  have hgam1_bd : ∀ i, gam1 i ∈ Set.Icc 0 1 := fun i ↦ by
    dsimp [gam1]; rw [splitWeights1_apply]; exact hgam _
  have hgam2_bd : ∀ k, gam2 k ∈ Set.Icc 0 1 := fun k ↦ by
    dsimp [gam2]; rw [splitWeights2_apply]; exact hgam _
  have h55 := weighted_nsp_top_rows_bound hr hrr' θ_u θ_v lam1 gam1 lam2 gam2
    hlam1_bd hlam2_bd hgam1_bd hgam2_bd H_bar
  have h57 := weighted_nsp_prime_diff_bound hr hrr' θ_u θ_v lam1 gam1 lam2 gam2
    hlam1_bd hlam2_bd hgam1_bd hgam2_bd H_bar
  have hHT_eq : nuclearNorm (coordSupportProj r H_bar) = nuclearNorm (supportProj U V H) :=
    nuclearNorm_coordSupportProj_eq (by omega) hBL hBR hU_span hV_span H
  have hHp_eq : nuclearNorm (coordTildeProj r r' H_bar) = nuclearNorm (tildeProj B_L B_R r r' H) :=
    (nuclearNorm_tildeProj_eq hBL hBR r r' H).symm
  rw [← hHT_eq, ← hHp_eq]
  linarith

/-- **Weighted Null Space Property (Eq. (73), explicit adapted-basis form)**
(Appendix C, `multiweight_main.tex`, L923–1146): for any multi-weight optimality pair `(X, X_hat)`
with weights in `[0, 1]` and adapted orthonormal bases `(B_L, B_R)` from Lemma 1,
`\|\mathcal{P}_{T^\perp}(H)\|_* \le \alpha_3 \|\mathcal{P}_T(H)\|_* +
\alpha_4 \|\mathcal{P}_{\widetilde{T}}(H)\|_* + 2 \|X_{r^+}\|_*`. -/
theorem weighted_nsp_of_bases {n r r' : ℕ} (hr : r ≤ r') (hrr' : r + r' ≤ n)
    {X X_hat : Matrix (Fin n) (Fin n) ℝ}
    {U_prior V_prior : Matrix (Fin n) (Fin r') ℝ}
    {B_L B_R : Matrix (Fin n) (Fin n) ℝ}
    (hBL : B_Lᵀ * B_L = 1) (hBR : B_Rᵀ * B_R = 1)
    (hU_span : colSubspace (basisBlock1 r (by omega) B_L) = colSubspace (X.truncatedSVD r))
    (hV_span : colSubspace (basisBlock1 r (by omega) B_R) = rowSubspace (X.truncatedSVD r))
    {θ_u θ_v : Fin r → ℝ}
    (hUp : U_prior = B_L * priorCoordMatrix n r r' θ_u)
    (hVp : V_prior = B_R * priorCoordMatrix n r r' θ_v)
    {lam gam : Fin r' → ℝ}
    (hlam : ∀ j, lam j ∈ Set.Icc 0 1) (hgam : ∀ j, gam j ∈ Set.Icc 0 1)
    (hopt : nuclearNorm (multiWeightMatrix U_prior lam * X_hat * multiWeightMatrix V_prior gam) ≤
      nuclearNorm (multiWeightMatrix U_prior lam * X * multiWeightMatrix V_prior gam)) :
    let X_r := X.truncatedSVD r
    let U := colSubspace X_r
    let V := rowSubspace X_r
    let H := X_hat - X
    let lam1 := splitWeights1 hr lam
    let lam2 := splitWeights2 r lam
    let gam1 := splitWeights1 hr gam
    let gam2 := splitWeights2 r gam
    nuclearNorm (supportOrthProj U V H) ≤
      alpha3 θ_u θ_v lam1 gam1 * nuclearNorm (supportProj U V H) +
      alpha4 θ_u θ_v lam1 gam1 lam2 gam2 * nuclearNorm (tildeProj B_L B_R r r' H) +
      2 * nuclearNorm (truncatedSVDResidual X r) :=
  weighted_nsp_of_bases_super hr hrr' le_rfl le_rfl hBL hBR hU_span hV_span hUp hVp hlam hgam hopt

/-- **Weighted Null Space Property (existential `\widetilde{T}` witness for super-subspaces)**:
given `r`-dimensional subspaces `U ⊇ colSubspace (X.truncatedSVD r)`,
`V ⊇ rowSubspace (X.truncatedSVD r)`, aligned prior bases `(U_prior, V_prior)`, and
`r + r' ≤ n`, constructs `Z_aux` with `Z_aux.rank ≤ 2 * r'` and the weighted null-space
inequality Eq. (73) (Appendix C, `multiweight_main.tex`, L923–1146). -/
theorem weighted_nsp_exists_tilde_super {n r r' : ℕ} (hrr' : r + r' ≤ n)
    {X X_hat : Matrix (Fin n) (Fin n) ℝ}
    {U V U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hU_le : colSubspace (X.truncatedSVD r) ≤ U)
    (hV_le : rowSubspace (X.truncatedSVD r) ≤ V)
    {U_prior V_prior : Matrix (Fin n) (Fin r') ℝ}
    (hAlignedU : IsPrincipalAlignedBasis r U U_tilde U_prior)
    (hAlignedV : IsPrincipalAlignedBasis r V V_tilde V_prior)
    {lam gam : Fin r' → ℝ}
    (hlam : ∀ j, lam j ∈ Set.Icc 0 1) (hgam : ∀ j, gam j ∈ Set.Icc 0 1)
    (hopt : nuclearNorm (multiWeightMatrix U_prior lam * X_hat * multiWeightMatrix V_prior gam) ≤
      nuclearNorm (multiWeightMatrix U_prior lam * X * multiWeightMatrix V_prior gam)) :
    let H := X_hat - X
    let hr : r ≤ r' := ((isPrincipalAlignedBasis_def r U U_tilde U_prior).mp hAlignedU).1
    let θ_u : Fin r → ℝ := fun i ↦ U.principalAngles U_tilde i.1
    let θ_v : Fin r → ℝ := fun i ↦ V.principalAngles V_tilde i.1
    let lam1 := splitWeights1 hr lam
    let lam2 := splitWeights2 r lam
    let gam1 := splitWeights1 hr gam
    let gam2 := splitWeights2 r gam
    ∃ Z_aux : Matrix (Fin n) (Fin n) ℝ,
      ((supportOrthProj U V H)ᵀ * Z_aux).trace = matrixFrobNorm Z_aux ^ 2 ∧
      Z_aux.rank ≤ 2 * r' ∧
      nuclearNorm (supportOrthProj U V H) ≤
        alpha3 θ_u θ_v lam1 gam1 * nuclearNorm (supportProj U V H) +
        alpha4 θ_u θ_v lam1 gam1 lam2 gam2 * nuclearNorm Z_aux +
        2 * nuclearNorm (truncatedSVDResidual X r) := by
  intro H hr θ_u θ_v lam1 lam2 gam1 gam2
  obtain ⟨B_L, hBL, _, hU_span, hUp⟩ :=
    exists_orthogonal_basis_of_isPrincipalAlignedBasis hAlignedU hrr'
  obtain ⟨B_R, hBR, _, hV_span, hVp⟩ :=
    exists_orthogonal_basis_of_isPrincipalAlignedBasis hAlignedV hrr'
  refine ⟨tildeProj B_L B_R r r' H,
    trace_transpose_supportOrthProj_mul_tildeProj_of_span (by omega) hBL hBR hU_span hV_span H,
    rank_tildeProj_le hBL hBR r r' H, ?_⟩
  exact weighted_nsp_of_bases_super hr hrr' hU_le hV_le hBL hBR hU_span hV_span hUp hVp
    hlam hgam hopt

/-- **Weighted Null Space Property (existential `\widetilde{T}` witness from aligned bases)**:
given principal-aligned prior bases `U_prior, V_prior` satisfying `IsPrincipalAlignedBasis` and
`r + r' ≤ n`, constructs `Z_aux` satisfying the Von Neumann trace projection identity,
`Z_aux.rank ≤ 2 * r'`, and the weighted null-space inequality Eq. (73) (Appendix C,
`multiweight_main.tex`, L923–1146). -/
theorem weighted_nsp_exists_tilde {n r r' : ℕ} (hrr' : r + r' ≤ n)
    {X X_hat : Matrix (Fin n) (Fin n) ℝ}
    {U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {U_prior V_prior : Matrix (Fin n) (Fin r') ℝ}
    (hAlignedU : IsPrincipalAlignedBasis r (colSubspace (X.truncatedSVD r)) U_tilde U_prior)
    (hAlignedV : IsPrincipalAlignedBasis r (rowSubspace (X.truncatedSVD r)) V_tilde V_prior)
    {lam gam : Fin r' → ℝ}
    (hlam : ∀ j, lam j ∈ Set.Icc 0 1) (hgam : ∀ j, gam j ∈ Set.Icc 0 1)
    (hopt : nuclearNorm (multiWeightMatrix U_prior lam * X_hat * multiWeightMatrix V_prior gam) ≤
      nuclearNorm (multiWeightMatrix U_prior lam * X * multiWeightMatrix V_prior gam)) :
    let X_r := X.truncatedSVD r
    let U := colSubspace X_r
    let V := rowSubspace X_r
    let H := X_hat - X
    let hr : r ≤ r' := ((isPrincipalAlignedBasis_def r U U_tilde U_prior).mp hAlignedU).1
    let θ_u : Fin r → ℝ := fun i ↦ U.principalAngles U_tilde i.1
    let θ_v : Fin r → ℝ := fun i ↦ V.principalAngles V_tilde i.1
    let lam1 := splitWeights1 hr lam
    let lam2 := splitWeights2 r lam
    let gam1 := splitWeights1 hr gam
    let gam2 := splitWeights2 r gam
    ∃ Z_aux : Matrix (Fin n) (Fin n) ℝ,
      ((supportOrthProj U V H)ᵀ * Z_aux).trace = matrixFrobNorm Z_aux ^ 2 ∧
      Z_aux.rank ≤ 2 * r' ∧
      nuclearNorm (supportOrthProj U V H) ≤
        alpha3 θ_u θ_v lam1 gam1 * nuclearNorm (supportProj U V H) +
        alpha4 θ_u θ_v lam1 gam1 lam2 gam2 * nuclearNorm Z_aux +
        2 * nuclearNorm (truncatedSVDResidual X r) :=
  weighted_nsp_exists_tilde_super hrr' le_rfl le_rfl hAlignedU hAlignedV hlam hgam hopt

end WeightedNullSpaceProperty

/-! ### 3. Unweighted Null Space Property and Eftekhari Uniform-Weight Reductions -/

section UnweightedAndEftekhariNSP

private lemma subspaceOrthProjMatrix_colSubspace_mul_self {n : ℕ}
    (X_r : Matrix (Fin n) (Fin n) ℝ) :
    subspaceOrthProjMatrix (colSubspace X_r) * X_r = 0 := by
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun v ↦ ?_
  rw [map_zero, LinearMap.zero_apply]
  have hcomp : (subspaceOrthProjMatrix (colSubspace X_r) * X_r).toEuclideanLin v =
      (subspaceOrthProjMatrix (colSubspace X_r)).toEuclideanLin (X_r.toEuclideanLin v) :=
    DFunLike.congr_fun
      (Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2)
        (subspaceOrthProjMatrix (colSubspace X_r)) X_r) v
  rw [hcomp, ← subspaceProjMatrix_orthogonal, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    toEuclideanCLM_subspaceProjMatrix, ContinuousLinearMap.coe_coe]
  have hmem : X_r.toEuclideanLin v ∈ colSubspace X_r := by
    rw [colSubspace_def]
    exact LinearMap.mem_range_self _ v
  exact (Submodule.starProjection_apply_eq_zero_iff (colSubspace X_r)ᗮ).mpr
    (by simpa [Submodule.orthogonal_orthogonal] using hmem)

private lemma mul_subspaceOrthProjMatrix_rowSubspace_self {n : ℕ}
    (X_r : Matrix (Fin n) (Fin n) ℝ) :
    X_r * subspaceOrthProjMatrix (rowSubspace X_r) = 0 := by
  have hcol : rowSubspace X_r = colSubspace X_rᵀ := by
    rw [rowSubspace_def, colSubspace_def]
  have h := congr_arg Matrix.transpose (subspaceOrthProjMatrix_colSubspace_mul_self X_rᵀ)
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero,
    subspaceOrthProjMatrix_transpose, ← hcol] at h
  exact h

/-- **Classical unweighted Null Space Property** (`\lambda = \gamma = 1`): whenever
`\| \widehat{X} \|_* \le \| X \|_*` and `H = \widehat{X} - X`, pinching `X_r = X.truncatedSVD r`
with `\mathcal{P}_{T^\perp}(H)` gives
`\|\mathcal{P}_{T^\perp}(H)\|_* \le \|\mathcal{P}_T(H)\|_* + 2 \|X_{r^+}\|_*`. -/
theorem unweighted_nsp {n : ℕ} (r : ℕ) {X X_hat : Matrix (Fin n) (Fin n) ℝ}
    (hopt : nuclearNorm X_hat ≤ nuclearNorm X) :
    let X_r := X.truncatedSVD r
    let U := colSubspace X_r
    let V := rowSubspace X_r
    let H := X_hat - X
    nuclearNorm (supportOrthProj U V H) ≤
      nuclearNorm (supportProj U V H) + 2 * nuclearNorm (truncatedSVDResidual X r) := by
  intro X_r U V H
  let X_res := truncatedSVDResidual X r
  let W := supportOrthProj U V H
  have hL0 : X_r * Wᵀ = 0 := by
    dsimp [W]
    rw [supportOrthProj_def, Matrix.transpose_mul, Matrix.transpose_mul,
      subspaceOrthProjMatrix_transpose, ← Matrix.mul_assoc,
      mul_subspaceOrthProjMatrix_rowSubspace_self X_r, Matrix.zero_mul]
  have hR0 : X_rᵀ * W = 0 := by
    have h1 := congr_arg Matrix.transpose (subspaceOrthProjMatrix_colSubspace_mul_self X_r)
    rw [Matrix.transpose_mul, subspaceOrthProjMatrix_transpose, Matrix.transpose_zero] at h1
    dsimp [W]
    rw [supportOrthProj_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.zero_mul,
      Matrix.zero_mul]
  have hadd_orth : nuclearNorm (X_r + W) = nuclearNorm X_r + nuclearNorm W :=
    Matrix.nuclearNorm_add_eq_of_mul_transpose_eq_zero hL0 hR0
  have hsplit : X_r + W = X_hat + (-X_res) + (-supportProj U V H) := by
    have hW_eq : W = X_hat - X - supportProj U V H :=
      eq_sub_of_add_eq' (supportProj_add_supportOrthProj U V H)
    have hX_eq : X_r = X - X_res := eq_sub_of_add_eq (truncatedSVD_add_residual X r)
    rw [hX_eq, hW_eq]
    abel
  have hX_tri : nuclearNorm X ≤ nuclearNorm X_r + nuclearNorm X_res := by
    conv_lhs => rw [← truncatedSVD_add_residual X r]
    exact Matrix.nuclearNorm_add_le X_r X_res
  have htri : nuclearNorm (X_r + W) ≤
      nuclearNorm X_hat + nuclearNorm X_res + nuclearNorm (supportProj U V H) := by
    rw [hsplit]
    have h1 := Matrix.nuclearNorm_add_le (X_hat + (-X_res)) (-supportProj U V H)
    have h2 := Matrix.nuclearNorm_add_le X_hat (-X_res)
    rw [Matrix.nuclearNorm_neg] at h1
    rw [Matrix.nuclearNorm_neg] at h2
    linarith
  linarith

/-- **Theorem 1 / Remark 4 parameter comparison (`\alpha_3 \le \alpha_1`)**: for uniform weights
`c₁, c₂ ∈ [0, 1]` and `0 < r`, `alpha3` on all principal angles is bounded above by
`eftekhariAlpha1` evaluated at the maximum principal angles `\theta_u(0), \theta_v(0)`
(Eqs. (12), (14), `multiweight_main.tex`, L306–307, L343–344). -/
theorem alpha3_le_eftekhariAlpha1 {n r : ℕ} (hr : 0 < r)
    (U U_tilde V V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Set.Icc 0 1) (hc₂ : c₂ ∈ Set.Icc 0 1) :
    let θ_u : Fin r → ℝ := fun i ↦ U.principalAngles U_tilde i.1
    let θ_v : Fin r → ℝ := fun i ↦ V.principalAngles V_tilde i.1
    alpha3 θ_u θ_v (fun _ ↦ c₁) (fun _ ↦ c₂) ≤
      eftekhariAlpha1 c₁ c₂ (θ_u ⟨0, hr⟩) (θ_v ⟨0, hr⟩) := by
  intro θ_u θ_v
  rw [alpha3_def, eftekhariAlpha1_def]
  have hu : finMaxNonneg (fun i ↦ alpha3Term c₁ (θ_u i)) ≤ alpha3Term c₁ (θ_u ⟨0, hr⟩) := by
    rw [finMaxNonneg_le_iff]
    refine ⟨alpha3Term_nonneg c₁ _, fun i ↦ ?_⟩
    exact alpha3Term_mono_angle hc₁ (Submodule.principalAngles_nonneg U U_tilde i.1)
      (Submodule.principalAngles_antitone U U_tilde (Nat.zero_le i.1))
      (Submodule.principalAngles_le_pi_div_two U U_tilde 0)
  have hv : finMaxNonneg (fun i ↦ alpha3Term c₂ (θ_v i)) ≤ alpha3Term c₂ (θ_v ⟨0, hr⟩) := by
    rw [finMaxNonneg_le_iff]
    refine ⟨alpha3Term_nonneg c₂ _, fun i ↦ ?_⟩
    exact alpha3Term_mono_angle hc₂ (Submodule.principalAngles_nonneg V V_tilde i.1)
      (Submodule.principalAngles_antitone V V_tilde (Nat.zero_le i.1))
      (Submodule.principalAngles_le_pi_div_two V V_tilde 0)
  exact add_le_add hu hv

/-- **Theorem 1 / Remark 4 parameter comparison (`\alpha_4 \le \alpha_2`)**: for `r' = r`, uniform
weights `c₁, c₂ ∈ [0, 1]`, and `0 < r`, `alpha4` is bounded above by `eftekhariAlpha2` evaluated
at the maximum principal angles `\theta_u(0), \theta_v(0)` (Eqs. (12), (15)–(17),
`multiweight_main.tex`, L308–310, L345–348). -/
theorem alpha4_le_eftekhariAlpha2 {n r : ℕ} (hr : 0 < r)
    (U U_tilde V V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Set.Icc 0 1) (hc₂ : c₂ ∈ Set.Icc 0 1)
    (lam2 gam2 : Fin (r - r) → ℝ) :
    let θ_u : Fin r → ℝ := fun i ↦ U.principalAngles U_tilde i.1
    let θ_v : Fin r → ℝ := fun i ↦ V.principalAngles V_tilde i.1
    alpha4 θ_u θ_v (fun _ ↦ c₁) (fun _ ↦ c₂) lam2 gam2 ≤
      eftekhariAlpha2 c₁ c₂ (θ_u ⟨0, hr⟩) (θ_v ⟨0, hr⟩) := by
  intro θ_u θ_v
  rw [alpha4_def, eftekhariAlpha2_def]
  have hd2_empty : ∀ f : Fin (r - r) → ℝ, d2 f = 0 := fun f ↦ by
    rw [d2_def]
    refine le_antisymm ?_ (finMaxNonneg_nonneg _)
    rw [finMaxNonneg_le_iff]
    exact ⟨le_rfl, fun k ↦ False.elim (Nat.not_lt_zero k.1 (Nat.sub_self r ▸ k.2))⟩
  have hsub : ∀ (W W_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
      (c : ℝ) (hc : c ∈ Set.Icc 0 1) (f2 : Fin (r - r) → ℝ),
      Real.sqrt (dMax (fun i : Fin r ↦ W.principalAngles W_tilde i.1) (fun _ ↦ c) f2) ≤
        eftekhariAlpha2Term c (W.principalAngles W_tilde 0) := by
    intro W W_tilde c hc f2
    rw [dMax_def, hd2_empty f2, max_eq_left (by rw [d1_def]; exact finMaxNonneg_nonneg _)]
    have hd1_le : d1 (fun i : Fin r ↦ W.principalAngles W_tilde i.1) (fun _ ↦ c) ≤
        eftekhariAlpha2Term c (W.principalAngles W_tilde 0) ^ 2 := by
      rw [d1_def, finMaxNonneg_le_iff]
      refine ⟨sq_nonneg _, fun i ↦ ?_⟩
      have h1 := d1Term_le_eftekhariAlpha2Term_sq hc (W.principalAngles W_tilde i.1)
      have h2 := eftekhariAlpha2Term_mono_angle hc (Submodule.principalAngles_nonneg W W_tilde i.1)
        (Submodule.principalAngles_antitone W W_tilde (Nat.zero_le i.1))
        (Submodule.principalAngles_le_pi_div_two W W_tilde 0)
      have hsq : eftekhariAlpha2Term c (W.principalAngles W_tilde i.1) ^ 2 ≤
          eftekhariAlpha2Term c (W.principalAngles W_tilde 0) ^ 2 :=
        pow_le_pow_left₀ (eftekhariAlpha2Term_nonneg _ _) h2 2
      exact h1.trans hsq
    exact (Real.sqrt_le_sqrt hd1_le).trans_eq (Real.sqrt_sq (eftekhariAlpha2Term_nonneg _ _))
  exact add_le_add (hsub U U_tilde c₁ hc₁ lam2) (hsub V V_tilde c₂ hc₂ gam2)

/-- Strict comparison `eftekhariRIPBound 2 0 < multiWeightRIPBound (ripRatio 1 0)`: Eftekhari's
unweighted threshold (`\approx 0.42276`) lies strictly below `(1 - 1/\sqrt{15}) / (1 + 1/\sqrt{15})
\approx 0.58957` (Remark 1, `multiweight_main.tex`, L313–315). -/
theorem eftekhariRIPBound_two_zero_lt_unweighted :
    eftekhariRIPBound 2 0 < multiWeightRIPBound (ripRatio 1 0) := by
  have hs15_lo : (387 : ℝ) / 100 < Real.sqrt 15 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 387 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrho_lt : ripRatio 1 0 < (26 : ℝ) / 100 := by
    rw [ripRatio_def, show ((1 : ℝ) ^ 2 + (0 : ℝ) ^ 2) / 15 = 1 / 15 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hdiv : 1 / Real.sqrt 15 < 1 / ((387 : ℝ) / 100) :=
      div_lt_div_of_pos_left zero_lt_one (by norm_num) hs15_lo
    linarith
  have hrho_nn : 0 ≤ ripRatio 1 0 := by rw [ripRatio_def]; exact Real.sqrt_nonneg _
  have hmw_gt : (43 : ℝ) / 100 < multiWeightRIPBound (ripRatio 1 0) := by
    have hanti := multiWeightRIPBound_anti hrho_nn hrho_lt.le
    have hval : (43 : ℝ) / 100 < multiWeightRIPBound (26 / 100) := by
      rw [multiWeightRIPBound_def]
      norm_num
    linarith
  exact eftekhariRIPBound_one_one_gt.2.trans hmw_gt

end UnweightedAndEftekhariNSP

end Papers.arxiv_2005_10878

end
