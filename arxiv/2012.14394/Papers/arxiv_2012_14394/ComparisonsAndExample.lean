module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wan, Hua Sun, Mingyue Ji, Daniela
   Tuninetti, Giuseppe Caire, "Cache-aided General Linear Function Retrieval", arXiv:2012.14394
   (v1), https://arxiv.org/abs/2012.14394v1, DOI: https://doi.org/10.3390/e23010025. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_14394.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparisons, Scalar Function Retrieval Embedding, and Illustrative Example

Formalizes the connections and concrete example from Section II–III of Kai Wan, Hua Sun, Mingyue
Ji, Daniela Tuninetti, and Giuseppe Caire, *Cache-aided General Linear Function Retrieval*
(`arXiv:2012.14394v1`):

1. **Remark 1** (`rem:cover scalar function retrieval`): embedding of cache-aided scalar linear
   function retrieval (`D_k = [y_{k,1} I_L, ..., y_{k,N} I_L]`, Kronecker product form, and YMA
   normalized load `ymaScalarLoad`).
2. **Remark 5** (`rem:better than baseline`): proof that `rhoAchCase1` and `rhoAchCase2` never
   exceed `normalizedBaselineLoad`.
3. **Remark 6** (`rem:cover scalar function retrieval` connection): proof that the grouped scalar
   scheme load `groupedScalarAttemptLoad` for `t ∈ {1, ..., g - 2}` is always at least
   `normalizedBaselineLoad`.
4. **Example 1** (`ex:example alpha>0`): parameter identities for `K = 6, g = 2, μ = 47/72,
   α = 1/12, λ = 1/12`, strict improvement `5/24 < 25/72` over the baseline, and explicit
   finite-length `F_len = 72, L = 6, M = 47, R = 15` protocols achieving both `ρ₁ = 5/24` (over
   any ring) and `ρ₂ = 5/24` (over any field).

## Main declarations

- `Papers.arxiv_2012_14394.scalarDemandMatrix`, `Papers.arxiv_2012_14394.ymaScalarLoad`
- `Papers.arxiv_2012_14394.rhoAchCase1_le_baseline`,
  `Papers.arxiv_2012_14394.rhoAchCase2_le_baseline`
- `Papers.arxiv_2012_14394.groupedScalarAttemptLoad`,
  `Papers.arxiv_2012_14394.groupedScalarAttemptLoad_ge_baseline`
- `Papers.arxiv_2012_14394.example1_rhoAchCase1_lt_baseline`,
  `Papers.arxiv_2012_14394.example1_rho1_isUncodedAchievable`,
  `Papers.arxiv_2012_14394.example1_rho2_isUncodedAchievable`

## Source correspondence

- `arxiv_revised_manuscript_entropy_cachefunction_v5.tex`:
  Remark 1 (lines 359–401, eqs. `(15)`–`(16)`), Remark 5 (lines 638–662, eqs. `(33)`–`(34)`),
  Remark 6 (lines 666–728, eqs. `(35)`–`(38)`), and Example 1 (lines 780–1009, eqs. `(39)`–`(56)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_14394

section ScalarEmbedding

/-- Demand matrix `D_k = [y_1 I_L, ..., y_N I_L] ∈ F^{L × (N * L)}` encoding the scalar linear
function `y_1 W_1 + ... + y_N W_N` over `N` files of length `L`. -/
@[expose] def scalarDemandMatrix (N L : ℕ) {F : Type*} [Semiring F] (y : Fin N → F) :
    Matrix (Fin L) (Fin (N * L)) F :=
  Matrix.of fun r c ↦ if r = (finProdFinEquiv.symm c).2 then y (finProdFinEquiv.symm c).1 else 0

/-- Definitional unfolding of `scalarDemandMatrix`. -/
lemma scalarDemandMatrix_def (N L : ℕ) {F : Type*} [Semiring F] (y : Fin N → F) :
    scalarDemandMatrix N L y =
      Matrix.of fun r c ↦
        if r = (finProdFinEquiv.symm c).2 then y (finProdFinEquiv.symm c).1 else 0 := rfl

/-- Entrywise evaluation of `scalarDemandMatrix`. -/
@[simp] lemma scalarDemandMatrix_apply (N L : ℕ) {F : Type*} [Semiring F] (y : Fin N → F)
    (r : Fin L) (c : Fin (N * L)) :
    scalarDemandMatrix N L y r c =
      if r = (finProdFinEquiv.symm c).2 then y (finProdFinEquiv.symm c).1 else 0 := rfl

/-- Block-coordinate entry evaluation of `scalarDemandMatrix`. -/
lemma scalarDemandMatrix_apply_finProdFinEquiv (N L : ℕ) {F : Type*} [Semiring F]
    (y : Fin N → F) (r l : Fin L) (i : Fin N) :
    scalarDemandMatrix N L y r (finProdFinEquiv (i, l)) = if r = l then y i else 0 := by simp

/-- `scalarDemandMatrix N L y` coincides with the Kronecker product of the `1 × N` row vector `y`
and the `L × L` identity matrix. -/
lemma scalarDemandMatrix_eq_kronecker (N L : ℕ) {F : Type*} [Semiring F] (y : Fin N → F)
    (r l : Fin L) (i : Fin N) :
    scalarDemandMatrix N L y r (finProdFinEquiv (i, l)) =
      Matrix.kronecker (Matrix.of fun (_ : Fin 1) j ↦ y j)
        (1 : Matrix (Fin L) (Fin L) F) (0, r) (i, l) := by simp [Matrix.one_apply]

/-- Multiplying `scalarDemandMatrix N L y` by `w : Fin (N * L) → F` evaluates the scalar linear
combination `∑ i, y i * w_{i, r}` at every file entry `r : Fin L`. -/
theorem scalarDemandMatrix_mulVec (N L : ℕ) {F : Type*} [Semiring F] (y : Fin N → F)
    (w : Fin (N * L) → F) (r : Fin L) :
    ((scalarDemandMatrix N L y).mulVec w) r = ∑ i : Fin N, y i * w (finProdFinEquiv (i, r)) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [scalarDemandMatrix_apply_finProdFinEquiv]
  rw [Finset.sum_eq_single r]
  · simp
  · intro l _ hlr; simp [Ne.symm hlr]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- Any protocol solving the general linear function retrieval problem for `(K, N * L, L)` also
decodes every scalar linear function retrieval instance `y_k ∈ F^N`. -/
theorem LinearRetrievalCode.DecodesAll.decodes_scalarDemands
    {K N L M R : ℕ} {F : Type*} [Semiring F]
    {c : LinearRetrievalCode K (N * L) L M R F} (hc : c.DecodesAll)
    (y : Fin K → Fin N → F) (w : Fin (N * L) → F) (k : Fin K) (r : Fin L) :
    let D : Fin K → Matrix (Fin L) (Fin (N * L)) F := fun j ↦ scalarDemandMatrix N L (y j)
    c.decode k D (c.place k w) (c.encode D w) r =
      ∑ i : Fin N, y k i * w (finProdFinEquiv (i, r)) := by
  intro D; rw [congr_fun (hc D w k) r]; exact scalarDemandMatrix_mulVec N L (y k) w r

/-- Normalized YMA scalar linear function retrieval load `ρ_scalar(t/K)` from eq. `(16b)`, with
`λ = 1 / N` and `μ = t / K`. -/
@[expose] noncomputable def ymaScalarLoad (K N t : ℕ) : ℝ :=
  (1 / (N : ℝ)) * (((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - min K N) (t + 1) : ℝ)) /
    (Nat.choose K t : ℝ))

/-- Definitional unfolding of `ymaScalarLoad`. -/
lemma ymaScalarLoad_def (K N t : ℕ) :
    ymaScalarLoad K N t = (1 / (N : ℝ)) *
      (((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - min K N) (t + 1) : ℝ)) /
        (Nat.choose K t : ℝ)) := rfl

/-- `ymaScalarLoad K N t` is always non-negative. -/
lemma ymaScalarLoad_nonneg (K N t : ℕ) : 0 ≤ ymaScalarLoad K N t := by
  rw [ymaScalarLoad_def]
  have hle : (Nat.choose (K - min K N) (t + 1) : ℝ) ≤ (Nat.choose K (t + 1) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose (t + 1) (Nat.sub_le K (min K N))
  have hnum :
      (0 : ℝ) ≤ (Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - min K N) (t + 1) : ℝ) := by linarith
  positivity

/-- Multiplying `ymaScalarLoad K N t` by `N > 0` recovers the YMA load-per-file formula
`R_scalar / L` from eq. `(16a)`. -/
lemma mul_ymaScalarLoad_eq {K N t : ℕ} (hN : 0 < N) :
    (N : ℝ) * ymaScalarLoad K N t =
      ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - min K N) (t + 1) : ℝ)) /
        (Nat.choose K t : ℝ) := by
  rw [ymaScalarLoad_def]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  field_simp [hN0]

/-- At `t = 0` (`μ = 0`), `ymaScalarLoad K N 0` equals `normalizedBaselineLoad K 0 (1 / N)`. -/
lemma ymaScalarLoad_zero (K : ℕ) {N : ℕ} (hN : 0 < N) :
    ymaScalarLoad K N 0 = normalizedBaselineLoad K 0 (1 / (N : ℝ)) := by
  rw [ymaScalarLoad_def, normalizedBaselineLoad_def]
  simp only [zero_add, Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, div_one,
    sub_zero]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rcases le_total K N with hKN | hNK
  · have hsub : K - min K N = 0 := by rw [min_eq_left hKN, Nat.sub_self]
    rw [hsub, Nat.cast_zero, sub_zero, one_div, mul_comm, ← div_eq_mul_inv, min_eq_left]
    rw [div_le_one hN_pos]; exact_mod_cast hKN
  · have hsub : K - min K N = K - N := by rw [min_eq_right hNK]
    rw [hsub, Nat.cast_sub hNK, sub_sub_cancel, one_div, inv_mul_cancel₀ hN_pos.ne', min_eq_right]
    rw [← div_eq_mul_inv, one_le_div hN_pos]; exact_mod_cast hNK

/-- At `t = K` (`μ = 1`), `ymaScalarLoad K N K = 0`. -/
lemma ymaScalarLoad_self (K N : ℕ) : ymaScalarLoad K N K = 0 := by
  rw [ymaScalarLoad_def]
  have h2 : Nat.choose (K - min K N) (K + 1) = 0 :=
    Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (Nat.sub_le K _) (Nat.lt_succ_self K))
  simp [h2]

end ScalarEmbedding

section BaselineComparison

private lemma ceilDiv_mono_den (K : ℕ) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ceilDiv K b ≤ ceilDiv K a := by
  rw [← natCeil_div_eq_ceilDiv K ha, ← natCeil_div_eq_ceilDiv K (lt_of_lt_of_le ha hab)]
  exact Nat.ceil_mono (div_le_div_of_nonneg_left (Nat.cast_nonneg K)
    (by exact_mod_cast ha) (by exact_mod_cast hab))

private lemma ceilDiv_le_num (K : ℕ) {g : ℕ} (hg : 1 ≤ g) : ceilDiv K g ≤ K := by
  rw [ceilDiv_def]
  simp only [show g ≠ 0 by omega, ↓reduceIte, Nat.div_le_iff_le_mul_add_pred hg]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · have h1 : K ≤ g * K := Nat.le_mul_of_pos_left K hg; omega

/-- In Case 1 with `μ = α (g - 1) / g + (1 - α) g / (g + 1)` (`1 ≤ g`), we have
`α / g + (1 - α) / (g + 1) = 1 - μ`. -/
lemma one_sub_mu_case1 {g : ℕ} (hg : 1 ≤ g) (α μ : ℝ)
    (hμ : μ = α * ((g : ℝ) - 1) / (g : ℝ) + (1 - α) * (g : ℝ) / ((g + 1 : ℕ) : ℝ)) :
    α / (g : ℝ) + (1 - α) / ((g + 1 : ℕ) : ℝ) = 1 - μ := by
  have hg0 : (g : ℝ) ≠ 0 := by positivity
  have hcast : ((g + 1 : ℕ) : ℝ) = (g : ℝ) + 1 := by push_cast; ring
  have hg1 : (g : ℝ) + 1 ≠ 0 := by positivity
  rw [hμ, hcast]; field_simp [hg0, hg1]; ring

/-- First inequality of eq. `(33)` in Remark 5: `rhoAchCase1 K g α lam ≤ ⌈K / g⌉ * lam`
whenever `1 ≤ g`. -/
theorem rhoAchCase1_le_ceilDiv_mul_lam (K : ℕ) {g : ℕ} (hg : 1 ≤ g) (α lam : ℝ) :
    rhoAchCase1 K g α lam ≤ (ceilDiv K g : ℝ) * lam := by
  rw [rhoAchCase1_def]
  split_ifs with h
  · exact le_rfl
  · refine le_trans (min_le_right _ _) ?_
    rw [rho2_def]
    have hcd : (ceilDiv K (g + 1) : ℝ) ≤ (ceilDiv K g : ℝ) := by
      exact_mod_cast ceilDiv_mono_den K hg (Nat.le_succ g)
    by_cases hlam : lam ≤ α / (g : ℝ)
    · rw [min_eq_right hlam, max_eq_right (sub_nonpos.mpr hlam), mul_zero]
      linarith [min_le_left (0 : ℝ) ((1 - α) / ((g + 1 : ℕ) : ℝ))]
    · have hlt : α / (g : ℝ) < lam := lt_of_not_ge hlam
      have hsub : 0 ≤ lam - α / (g : ℝ) := sub_nonneg.mpr hlt.le
      rw [min_eq_left hlt.le, max_eq_left hsub]
      have h1 : (ceilDiv K (g + 1) : ℝ) * (lam - α / (g : ℝ)) ≤
          (ceilDiv K g : ℝ) * (lam - α / (g : ℝ)) := mul_le_mul_of_nonneg_right hcd hsub
      have h2 := min_le_left ((ceilDiv K (g + 1) : ℝ) * (lam - α / (g : ℝ)))
        ((1 - α) / ((g + 1 : ℕ) : ℝ))
      linarith

/-- Second inequality of eq. `(33)` in Remark 5: `⌈K / g⌉ * lam ≤ K * lam` when `1 ≤ g` and
`0 ≤ lam`. -/
lemma ceilDiv_mul_lam_le_K_mul_lam (K : ℕ) {g : ℕ} (hg : 1 ≤ g) {lam : ℝ} (hlam : 0 ≤ lam) :
    (ceilDiv K g : ℝ) * lam ≤ (K : ℝ) * lam :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast ceilDiv_le_num K hg) hlam

/-- Inequality in eq. `(34)` of Remark 5: `rhoAchCase1 K g α lam ≤ α / g + (1 - α) / (g + 1)`
when `α ≤ 1`. -/
theorem rhoAchCase1_le_one_sub_mu_aux (K g : ℕ) {α : ℝ} (hα : α ≤ 1) (lam : ℝ) :
    rhoAchCase1 K g α lam ≤ α / (g : ℝ) + (1 - α) / ((g + 1 : ℕ) : ℝ) := by
  rw [rhoAchCase1_def]
  split_ifs with h
  · have hrem : 0 ≤ (1 - α) / ((g + 1 : ℕ) : ℝ) := div_nonneg (sub_nonneg.mpr hα) (by positivity)
    linarith
  · refine le_trans (min_le_left _ _) ?_; rw [rho1_def]
    linarith [min_le_right ((ceilDiv K (g + 1) : ℝ) * lam) ((1 - α) / ((g + 1 : ℕ) : ℝ))]

/-- Remark 5, Case 1: for `1 ≤ g`, `α ≤ 1`, `0 ≤ lam`, and
`μ = α (g - 1) / g + (1 - α) g / (g + 1)`, the proposed achievable load `rhoAchCase1 K g α lam`
is at most `normalizedBaselineLoad K μ lam`. -/
theorem rhoAchCase1_le_baseline (K : ℕ) {g : ℕ} (hg : 1 ≤ g) {α lam μ : ℝ}
    (hα : α ≤ 1) (hlam : 0 ≤ lam)
    (hμ : μ = α * ((g : ℝ) - 1) / (g : ℝ) + (1 - α) * (g : ℝ) / ((g + 1 : ℕ) : ℝ)) :
    rhoAchCase1 K g α lam ≤ normalizedBaselineLoad K μ lam := by
  rw [normalizedBaselineLoad_def]
  refine le_min (le_trans (rhoAchCase1_le_ceilDiv_mul_lam K hg α lam)
    (ceilDiv_mul_lam_le_K_mul_lam K hg hlam)) ?_
  rw [← one_sub_mu_case1 hg α μ hμ]; exact rhoAchCase1_le_one_sub_mu_aux K g hα lam

/-- In Case 2 with `μ = α (K - 1) / K + (1 - α)` (`0 < K`), we have `α / K = 1 - μ`. -/
lemma one_sub_mu_case2 {K : ℕ} (hK : 0 < K) (α μ : ℝ)
    (hμ : μ = α * ((K : ℝ) - 1) / (K : ℝ) + (1 - α)) : α / (K : ℝ) = 1 - μ := by
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  rw [hμ]; field_simp [hK0]; ring

/-- Remark 5, Case 2: for `0 < K`, `0 ≤ lam`, and `μ = α (K - 1) / K + (1 - α)`,
`rhoAchCase2 K α lam ≤ normalizedBaselineLoad K μ lam`. -/
theorem rhoAchCase2_le_baseline {K : ℕ} (hK : 0 < K) {α lam μ : ℝ}
    (hlam : 0 ≤ lam) (hμ : μ = α * ((K : ℝ) - 1) / (K : ℝ) + (1 - α)) :
    rhoAchCase2 K α lam ≤ normalizedBaselineLoad K μ lam := by
  rw [rhoAchCase2_def, normalizedBaselineLoad_def, one_sub_mu_case2 hK α μ hμ]
  exact le_min (le_trans (min_le_right _ _) (le_mul_of_one_le_left hlam (by exact_mod_cast hK)))
    (min_le_left _ _)

end BaselineComparison

section GroupedScalarAttempt

/-- Normalized load `ρ' = λ * ⌈K / g⌉ * C(g, t + 1)` from eq. `(36)` of Remark 6, obtained by
applying the scalar delivery idea to `g` groups at memory `μ = t / g`. -/
@[expose] noncomputable def groupedScalarAttemptLoad (K g t : ℕ) (lam : ℝ) : ℝ :=
  lam * (ceilDiv K g : ℝ) * (Nat.choose g (t + 1) : ℝ)

/-- Definitional unfolding of `groupedScalarAttemptLoad`. -/
lemma groupedScalarAttemptLoad_def (K g t : ℕ) (lam : ℝ) :
    groupedScalarAttemptLoad K g t lam =
      lam * (ceilDiv K g : ℝ) * (Nat.choose g (t + 1) : ℝ) := rfl

/-- For `1 ≤ k` and `k + 1 ≤ g`, `g ≤ C(g, k)`. -/
lemma le_choose_of_lt : ∀ {g k : ℕ}, 1 ≤ k → k + 1 ≤ g → g ≤ Nat.choose g k
  | 0, _, _, hkg => by omega
  | g + 1, k, hk1, hkg => by
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · simp
    · rcases eq_or_lt_of_le (show k ≤ g by omega) with rfl | hkl
      · simp [Nat.choose_succ_self_right]
      · cases k with
        | zero => omega
        | succ j =>
          rw [Nat.choose_succ_succ]
          have h1 : g ≤ Nat.choose g j := le_choose_of_lt (by omega) (by omega)
          have h2 : 1 ≤ Nat.choose g j.succ := by
            rw [Nat.succ_eq_add_one]; exact Nat.choose_pos (by omega)
          omega

/-- For `0 < g`, `K ≤ ceilDiv K g * g`. -/
lemma le_ceilDiv_mul (K : ℕ) {g : ℕ} (hg : 0 < g) : K ≤ ceilDiv K g * g := by
  rw [ceilDiv_def]; simp only [Nat.pos_iff_ne_zero.mp hg, ↓reduceIte]
  have hdiv := Nat.div_add_mod (K + g - 1) g
  have hmod := Nat.mod_lt (K + g - 1) hg
  have hmul : g * ((K + g - 1) / g) = ((K + g - 1) / g) * g := mul_comm _ _
  omega

/-- First step `(38a)` of Remark 6: `K * λ * (C(g, t + 1) / g) ≤ groupedScalarAttemptLoad K g t λ`
whenever `1 ≤ g` and `0 ≤ λ`. -/
lemma groupedScalarAttemptLoad_ge_intermediate (K : ℕ) {g : ℕ} (hg : 1 ≤ g) (t : ℕ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (K : ℝ) * lam * ((Nat.choose g (t + 1) : ℝ) / (g : ℝ)) ≤
      groupedScalarAttemptLoad K g t lam := by
  rw [groupedScalarAttemptLoad_def]
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  have hceil : (K : ℝ) / (g : ℝ) ≤ (ceilDiv K g : ℝ) := by
    rw [div_le_iff₀ hg_pos]
    exact_mod_cast le_ceilDiv_mul K hg
  have h1 : lam * ((K : ℝ) / (g : ℝ)) * (Nat.choose g (t + 1) : ℝ) ≤
      lam * (ceilDiv K g : ℝ) * (Nat.choose g (t + 1) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hceil hlam) (Nat.cast_nonneg _)
  have heq : (K : ℝ) * lam * ((Nat.choose g (t + 1) : ℝ) / (g : ℝ)) =
      lam * ((K : ℝ) / (g : ℝ)) * (Nat.choose g (t + 1) : ℝ) := by ring
  linarith

/-- Second step `(38b)` of Remark 6: `K * λ ≤ groupedScalarAttemptLoad K g t λ` when `t + 2 ≤ g`
and `0 ≤ λ`. -/
theorem groupedScalarAttemptLoad_ge_K_mul_lam (K g t : ℕ) {lam : ℝ}
    (ht : t + 2 ≤ g) (hlam : 0 ≤ lam) :
    (K : ℝ) * lam ≤ groupedScalarAttemptLoad K g t lam := by
  have hg : 1 ≤ g := by omega
  have hdiv : 1 ≤ (Nat.choose g (t + 1) : ℝ) / (g : ℝ) :=
    (one_le_div (Nat.cast_pos.mpr hg)).mpr (by exact_mod_cast le_choose_of_lt (by omega) (by omega))
  have hstep := le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg K) hlam) hdiv
  exact le_trans hstep (groupedScalarAttemptLoad_ge_intermediate K hg t hlam)

/-- Remark 6 (`rem:cover scalar function retrieval` connection, eq. `(38)`): for `t + 2 ≤ g`
(in particular `t ∈ {1, ..., g - 2}`) and `0 ≤ λ`, the grouped scalar attempt load at `μ = t / g`
is at least `normalizedBaselineLoad K (t / g) λ`. -/
theorem groupedScalarAttemptLoad_ge_baseline (K g t : ℕ) (lam : ℝ)
    (ht : t + 2 ≤ g) (hlam : 0 ≤ lam) :
    normalizedBaselineLoad K ((t : ℝ) / (g : ℝ)) lam ≤
      groupedScalarAttemptLoad K g t lam := by
  rw [normalizedBaselineLoad_def]
  exact le_trans (min_le_left _ _) (groupedScalarAttemptLoad_ge_K_mul_lam K g t ht hlam)

end GroupedScalarAttempt

section Example1Identities

/-- Eq. `(39)`: for `α = 1 / 12` and `g = 2`,
`μ = α (g - 1) / g + (1 - α) g / (g + 1) = 47 / 72`. -/
theorem example1_mu_eq :
    (1 / 12 : ℝ) * (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) +
        (1 - 1 / 12) * ((2 : ℕ) : ℝ) / (((2 + 1 : ℕ) : ℝ)) = 47 / 72 := by norm_num

/-- Eq. `(48)` / Remark in Example 1: `rho1 6 2 (1 / 12) (1 / 12) = 5 / 24`. -/
theorem example1_rho1_eq : rho1 6 2 (1 / 12) (1 / 12) = 5 / 24 := by
  simp only [rho1_def, ceilDiv_def]; norm_num

/-- Eq. `(56)` / Remark in Example 1: `rho2 6 2 (1 / 12) (1 / 12) = 5 / 24`. -/
theorem example1_rho2_eq : rho2 6 2 (1 / 12) (1 / 12) = 5 / 24 := by
  simp only [rho2_def, ceilDiv_def]; norm_num

/-- Example 1 conclusion: `rhoAchCase1 6 2 (1 / 12) (1 / 12) = 5 / 24`. -/
theorem example1_rhoAchCase1_eq : rhoAchCase1 6 2 (1 / 12) (1 / 12) = 5 / 24 := by
  rw [rhoAchCase1_def]
  have hcond : ¬((ceilDiv 6 2 : ℝ) * (1 / 12 : ℝ) ≤ (1 / 12 : ℝ) / ((2 : ℕ) : ℝ)) := by
    rw [ceilDiv_def]; norm_num
  simp only [hcond, ↓reduceIte, example1_rho1_eq, example1_rho2_eq, min_self]

/-- Baseline load for Example 1 (`K = 6`, `μ = 47 / 72`, `λ = 1 / 12`): `25 / 72`. -/
theorem example1_baseline_eq : normalizedBaselineLoad 6 (47 / 72) (1 / 12) = 25 / 72 := by
  rw [normalizedBaselineLoad_def]; norm_num

/-- Example 1 achieves a strict improvement over the baseline (`5 / 24 < 25 / 72`). -/
theorem example1_rhoAchCase1_lt_baseline :
    rhoAchCase1 6 2 (1 / 12) (1 / 12) < normalizedBaselineLoad 6 (47 / 72) (1 / 12) := by
  rw [example1_rhoAchCase1_eq, example1_baseline_eq]; norm_num

/-- Example 1 also improves strictly over the naive MAN-on-`B_k` strategy (`5 / 24 < 1 / 4`). -/
theorem example1_rhoAchCase1_lt_man_blocks :
    rhoAchCase1 6 2 (1 / 12) (1 / 12) < (1 / 4 : ℝ) := by
  rw [example1_rhoAchCase1_eq]; norm_num

end Example1Identities

section Example1Schemes

private def e47 : Fin 3 ⊕ Fin 22 ⊕ Fin 22 ≃ Fin 47 :=
  ((Equiv.refl (Fin 3)).sumCongr finSumFinEquiv).trans finSumFinEquiv

private def e72 : Fin 3 ⊕ Fin 3 ⊕ Fin 22 ⊕ Fin 22 ⊕ Fin 22 ≃ Fin 72 :=
  ((Equiv.refl (Fin 3)).sumCongr ((Equiv.refl (Fin 3)).sumCongr
    ((Equiv.refl (Fin 22)).sumCongr finSumFinEquiv))).trans
    (((Equiv.refl (Fin 3)).sumCongr ((Equiv.refl (Fin 3)).sumCongr finSumFinEquiv)).trans
      (((Equiv.refl (Fin 3)).sumCongr finSumFinEquiv).trans finSumFinEquiv))

private def e15Rho1 : Fin 3 ⊕ Fin 6 ⊕ Fin 6 ≃ Fin 15 :=
  ((Equiv.refl (Fin 3)).sumCongr finSumFinEquiv).trans finSumFinEquiv

private def e15Rho2 : Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ Fin 3 ≃ Fin 15 :=
  ((Equiv.refl (Fin 3)).sumCongr ((Equiv.refl (Fin 3)).sumCongr
    ((Equiv.refl (Fin 3)).sumCongr finSumFinEquiv))).trans
    (((Equiv.refl (Fin 3)).sumCongr ((Equiv.refl (Fin 3)).sumCongr finSumFinEquiv)).trans
      (((Equiv.refl (Fin 3)).sumCongr finSumFinEquiv).trans finSumFinEquiv))

private def idx11 (j : Fin 3) : Fin 72 := e72 (Sum.inl j)
private def idx12 (j : Fin 3) : Fin 72 := e72 (Sum.inr (Sum.inl j))
private def idx212 (j : Fin 22) : Fin 72 := e72 (Sum.inr (Sum.inr (Sum.inl j)))
private def idx213 (j : Fin 22) : Fin 72 := e72 (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
private def idx223 (j : Fin 22) : Fin 72 := e72 (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))

private def subMat {F : Type*} (A : Matrix (Fin 6) (Fin 72) F) {n : ℕ}
    (idx : Fin n → Fin 72) : Matrix (Fin 6) (Fin n) F := Matrix.of fun r j ↦ A r (idx j)

private def subVec {F : Type*} (w : Fin 72 → F) {n : ℕ} (idx : Fin n → Fin 72) : Fin n → F :=
  fun j ↦ w (idx j)

private lemma mulVec_split72 {F : Type*} [Semiring F] (A : Matrix (Fin 6) (Fin 72) F)
    (w : Fin 72 → F) :
    A.mulVec w = (subMat A idx11).mulVec (subVec w idx11) +
      (subMat A idx12).mulVec (subVec w idx12) + (subMat A idx212).mulVec (subVec w idx212) +
      (subMat A idx213).mulVec (subVec w idx213) + (subMat A idx223).mulVec (subVec w idx223) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, subMat, subVec, Matrix.of_apply]
  rw [← Equiv.sum_comp e72]
  simp only [Fintype.sum_sum_type, idx11, idx12, idx212, idx213, idx223, add_assoc]

private def example1PlaceIdx (k : Fin 6) (m : Fin 47) : Fin 72 :=
  match e47.symm m with
  | Sum.inl j => if k.1 % 2 = 0 then idx11 j else idx12 j
  | Sum.inr (Sum.inl j) => if k.1 % 3 = 2 then idx213 j else idx212 j
  | Sum.inr (Sum.inr j) => if k.1 % 3 = 0 then idx213 j else idx223 j

private def example1Place {F : Type*} (k : Fin 6) (w : Fin 72 → F) (m : Fin 47) : F :=
  w (example1PlaceIdx k m)

private def cacheW1 {F : Type*} (Z : Fin 47 → F) (j : Fin 3) : F := Z (e47 (Sum.inl j))
private def cacheW2a {F : Type*} (Z : Fin 47 → F) (j : Fin 22) : F :=
  Z (e47 (Sum.inr (Sum.inl j)))
private def cacheW2b {F : Type*} (Z : Fin 47 → F) (j : Fin 22) : F :=
  Z (e47 (Sum.inr (Sum.inr j)))

@[simp]
private lemma cacheW1_place {F : Type*} (k : Fin 6) (w : Fin 72 → F) :
    cacheW1 (example1Place k w) = if k.1 % 2 = 0 then subVec w idx11 else subVec w idx12 := by
  ext j; simp only [cacheW1, example1Place, example1PlaceIdx, Equiv.symm_apply_apply]
  split_ifs <;> rfl

@[simp]
private lemma cacheW2a_place {F : Type*} (k : Fin 6) (w : Fin 72 → F) :
    cacheW2a (example1Place k w) = if k.1 % 3 = 2 then subVec w idx213 else subVec w idx212 := by
  ext j; simp only [cacheW2a, example1Place, example1PlaceIdx, Equiv.symm_apply_apply]
  split_ifs <;> rfl

@[simp]
private lemma cacheW2b_place {F : Type*} (k : Fin 6) (w : Fin 72 → F) :
    cacheW2b (example1Place k w) = if k.1 % 3 = 0 then subVec w idx213 else subVec w idx223 := by
  ext j; simp only [cacheW2b, example1Place, example1PlaceIdx, Equiv.symm_apply_apply]
  split_ifs <;> rfl

private def missIdx1 (k : Fin 6) : Fin 3 → Fin 72 := if k.1 % 2 = 0 then idx12 else idx11
private def missIdx2 (k : Fin 6) : Fin 22 → Fin 72 :=
  if k.1 % 3 = 0 then idx223 else if k.1 % 3 = 1 then idx213 else idx212

private def c2Vec {F : Type*} [Semiring F] (D : Fin 6 → Matrix (Fin 6) (Fin 72) F)
    (w : Fin 72 → F) (k : Fin 6) : Fin 6 → F :=
  (subMat (D k) (missIdx2 k)).mulVec (subVec w (missIdx2 k))

private def example1EncodeRho1 {F : Type*} [Ring F]
    (D : Fin 6 → Matrix (Fin 6) (Fin 72) F) (w : Fin 72 → F) (x : Fin 15) : F :=
  match e15Rho1.symm x with
  | Sum.inl j => (subVec w idx11 + subVec w idx12) j
  | Sum.inr (Sum.inl r) => (c2Vec D w 0 + c2Vec D w 1 + c2Vec D w 2) r
  | Sum.inr (Sum.inr r) => (c2Vec D w 3 + c2Vec D w 4 + c2Vec D w 5) r

private def cachedDemands {F : Type*} [Semiring F] (k : Fin 6)
    (D : Fin 6 → Matrix (Fin 6) (Fin 72) F) (Z : Fin 47 → F) : Fin 6 → F :=
  (subMat (D k) (if k.1 % 2 = 0 then idx11 else idx12)).mulVec (cacheW1 Z) +
    (subMat (D k) (if k.1 % 3 = 2 then idx213 else idx212)).mulVec (cacheW2a Z) +
    (subMat (D k) (if k.1 % 3 = 0 then idx213 else idx223)).mulVec (cacheW2b Z)

private def example1DecodeRho1 {F : Type*} [Ring F] (k : Fin 6)
    (D : Fin 6 → Matrix (Fin 6) (Fin 72) F) (Z : Fin 47 → F) (X : Fin 15 → F) : Fin 6 → F :=
  let x1 : Fin 3 → F := fun j ↦ X (e15Rho1 (Sum.inl j))
  let x2a : Fin 6 → F := fun r ↦ X (e15Rho1 (Sum.inr (Sum.inl r)))
  let x2b : Fin 6 → F := fun r ↦ X (e15Rho1 (Sum.inr (Sum.inr r)))
  let c2Self : Fin 6 → F := match k with
    | ⟨0, _⟩ => x2a - (subMat (D 1) idx213).mulVec (cacheW2b Z) -
        (subMat (D 2) idx212).mulVec (cacheW2a Z)
    | ⟨1, _⟩ => x2a - (subMat (D 0) idx223).mulVec (cacheW2b Z) -
        (subMat (D 2) idx212).mulVec (cacheW2a Z)
    | ⟨2, _⟩ => x2a - (subMat (D 0) idx223).mulVec (cacheW2b Z) -
        (subMat (D 1) idx213).mulVec (cacheW2a Z)
    | ⟨3, _⟩ => x2b - (subMat (D 4) idx213).mulVec (cacheW2b Z) -
        (subMat (D 5) idx212).mulVec (cacheW2a Z)
    | ⟨4, _⟩ => x2b - (subMat (D 3) idx223).mulVec (cacheW2b Z) -
        (subMat (D 5) idx212).mulVec (cacheW2a Z)
    | ⟨5, _⟩ => x2b - (subMat (D 3) idx223).mulVec (cacheW2b Z) -
        (subMat (D 4) idx213).mulVec (cacheW2a Z)
  (subMat (D k) (missIdx1 k)).mulVec (x1 - cacheW1 Z) + c2Self + cachedDemands k D Z

/-- Concrete finite-length `(6, 72, 6, 47, 15)` protocol achieving `ρ₁ = 5 / 24` in Example 1 over
any ring `F`. -/
def example1CodeRho1 (F : Type*) [Ring F] : LinearRetrievalCode 6 72 6 47 15 F where
  place := example1Place
  encode := example1EncodeRho1
  decode := example1DecodeRho1

/-- `example1CodeRho1 F` uses uncoded cache placement. -/
theorem example1CodeRho1_isUncoded (F : Type*) [Ring F] : (example1CodeRho1 F).IsUncoded :=
  ⟨example1PlaceIdx, fun _ _ _ ↦ rfl⟩

/-- `example1CodeRho1 F` exactly decodes every worst-case demand over any ring `F`. -/
theorem example1CodeRho1_decodesAll (F : Type*) [Ring F] : (example1CodeRho1 F).DecodesAll := by
  intro D w k
  change example1DecodeRho1 k D (example1Place k w) (example1EncodeRho1 D w) = (D k).mulVec w
  rw [mulVec_split72 (D k) w]
  have hx1 : (fun j : Fin 3 ↦ example1EncodeRho1 D w (e15Rho1 (Sum.inl j))) =
      subVec w idx11 + subVec w idx12 := by ext j; simp [example1EncodeRho1]
  have hx2a : (fun r : Fin 6 ↦ example1EncodeRho1 D w (e15Rho1 (Sum.inr (Sum.inl r)))) =
      c2Vec D w 0 + c2Vec D w 1 + c2Vec D w 2 := by ext r; simp [example1EncodeRho1]
  have hx2b : (fun r : Fin 6 ↦ example1EncodeRho1 D w (e15Rho1 (Sum.inr (Sum.inr r)))) =
      c2Vec D w 3 + c2Vec D w 4 + c2Vec D w 5 := by ext r; simp [example1EncodeRho1]
  fin_cases k <;>
    · simp only [example1DecodeRho1, cachedDemands, cacheW1_place, cacheW2a_place,
        cacheW2b_place, missIdx1, missIdx2, hx1, hx2a, hx2b, c2Vec]
      norm_num; abel

/-- Finite-length uncoded achievability of `(M = 47, R = 15)` for `(K = 6, F_len = 72, L = 6)`
via `example1CodeRho1` over any ring `F`. -/
theorem example1_rho1_isUncodedAchievable (F : Type*) [Ring F] :
    IsUncodedAchievable 6 72 6 47 15 F :=
  ⟨example1CodeRho1 F, example1CodeRho1_isUncoded F, example1CodeRho1_decodesAll F⟩

/-- Normalized achievability of `(μ = 47 / 72, ρ = 5 / 24)` at `λ = 1 / 12` for `K = 6` via
`example1CodeRho1` over any ring `F`. -/
theorem example1_rho1_isNormalizedAchievable (F : Type*) [Ring F] :
    IsNormalizedAchievable 6 (47 / 72) (1 / 12) (5 / 24) F :=
  ⟨72, 47, 6, 15, by norm_num, by norm_num, by norm_num, by norm_num,
    example1_rho1_isUncodedAchievable F⟩

private theorem exists_invertible_row_elim {L n₁ : ℕ} (hn : n₁ ≤ L) {F : Type*} [Field F]
    (A₁ : Matrix (Fin L) (Fin n₁) F) :
    ∃ T Tinv : Matrix (Fin L) (Fin L) F,
      Tinv * T = 1 ∧ T * Tinv = 1 ∧
      ∀ (i : Fin L) (j : Fin n₁), n₁ ≤ i.1 → (T * A₁) i j = 0 := by
  let φ : (Fin L → F) →ₗ[F] (Fin n₁ → F) := Matrix.mulVecLin (Matrix.transpose A₁)
  let K : Submodule F (Fin L → F) := LinearMap.ker φ
  have hrank : Module.finrank F (LinearMap.range φ) + Module.finrank F K = L := by
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_range_add_finrank_ker φ
  have hrange : Module.finrank F (LinearMap.range φ) ≤ n₁ := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range φ)
  have hd_ge : L - n₁ ≤ Module.finrank F K := by omega
  obtain ⟨K', hKK'⟩ := Submodule.exists_isCompl K
  have hcompl : Module.finrank F K + Module.finrank F K' = L := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_add_eq_of_isCompl hKK'
  let d := Module.finrank F K; let d' := Module.finrank F K'
  let bK : Module.Basis (Fin d) F K := Module.finBasis F K
  let bK' : Module.Basis (Fin d') F K' := Module.finBasis F K'
  let eIso := Submodule.prodEquivOfIsCompl K K' hKK'
  let bSum : Module.Basis (Fin d ⊕ Fin d') F (Fin L → F) := (bK.prod bK').map eIso
  let σ : Fin L ≃ Fin d ⊕ Fin d' :=
    Fin.revPerm.trans (finSumFinEquiv.trans (finCongr hcompl)).symm
  let b' : Module.Basis (Fin L) F (Fin L → F) := bSum.reindex σ.symm
  let eStd : Module.Basis (Fin L) F (Fin L → F) := Pi.basisFun F (Fin L)
  let M : Matrix (Fin L) (Fin L) F := eStd.toMatrix b'
  let _ : Invertible M := Module.Basis.invertibleToMatrix eStd b'
  refine ⟨Matrix.transpose M, Matrix.transpose (⅟M), ?_, ?_, ?_⟩
  · rw [← Matrix.transpose_mul, mul_invOf_self, Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, invOf_mul_self, Matrix.transpose_one]
  · intro i j hi
    have hrev_lt : (Fin.rev i).1 < d := by have hi_lt : i.1 < L := i.2; simp; omega
    let q : Fin d := ⟨(Fin.rev i).1, hrev_lt⟩
    have hσ : σ i = Sum.inl q := by
      apply (finSumFinEquiv.trans (finCongr hcompl)).injective
      simp only [σ, Equiv.trans_apply, Fin.revPerm_apply, Equiv.apply_symm_apply]; ext; simp [q]
    have hb'_mem : b' i ∈ K := by
      have hb'i : b' i = bSum (σ i) := by simp [b']
      rw [hb'i, hσ]
      simp only [bSum, eIso, Module.Basis.map_apply, Submodule.coe_prodEquivOfIsCompl',
        Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inl_snd, ZeroMemClass.coe_zero,
        add_zero]
      exact (bK q).2
    have hkj : (Matrix.transpose M * A₁) i j = (φ (b' i)) j := by
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply, φ, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hMki : M k i = (b' i) k := by
        simp [M, Module.Basis.toMatrix_apply, eStd, Pi.basisFun_repr]
      rw [hMki, mul_comm]
    rw [hkj, LinearMap.mem_ker.mp hb'_mem, Pi.zero_apply]

private noncomputable def elimMat {F : Type*} [Field F] (A₁ : Matrix (Fin 6) (Fin 3) F) :
    Matrix (Fin 6) (Fin 6) F :=
  Classical.choose (exists_invertible_row_elim (by omega : 3 ≤ 6) A₁)

private noncomputable def elimMatInv {F : Type*} [Field F] (A₁ : Matrix (Fin 6) (Fin 3) F) :
    Matrix (Fin 6) (Fin 6) F :=
  Classical.choose (Classical.choose_spec (exists_invertible_row_elim (by omega : 3 ≤ 6) A₁))

private lemma elimMatInv_mul {F : Type*} [Field F] (A₁ : Matrix (Fin 6) (Fin 3) F) :
    elimMatInv A₁ * elimMat A₁ = 1 :=
  (Classical.choose_spec (Classical.choose_spec
    (exists_invertible_row_elim (by omega : 3 ≤ 6) A₁))).1

private lemma elimMat_mul_bot_zero {F : Type*} [Field F] (A₁ : Matrix (Fin 6) (Fin 3) F)
    (r j : Fin 3) : (elimMat A₁ * A₁) (Fin.natAdd 3 r) j = 0 :=
  (Classical.choose_spec (Classical.choose_spec
    (exists_invertible_row_elim (by omega : 3 ≤ 6) A₁))).2.2 (Fin.natAdd 3 r) j (by simp)

private noncomputable def bPrimeTop {F : Type*} [Field F]
    (D : Fin 6 → Matrix (Fin 6) (Fin 72) F) (k : Fin 6) (v1 : Fin 3 → F) (v2 : Fin 22 → F) :
    Fin 3 → F := fun r ↦
  let T := elimMat (subMat (D k) (missIdx1 k))
  ((T * subMat (D k) (missIdx1 k)).mulVec v1 +
    (T * subMat (D k) (missIdx2 k)).mulVec v2) (Fin.castAdd 3 r)

private noncomputable def bPrimeBot {F : Type*} [Field F]
    (D : Fin 6 → Matrix (Fin 6) (Fin 72) F) (k : Fin 6) (v2 : Fin 22 → F) : Fin 3 → F := fun r ↦
  let T := elimMat (subMat (D k) (missIdx1 k))
  ((T * subMat (D k) (missIdx2 k)).mulVec v2) (Fin.natAdd 3 r)

private noncomputable def example1EncodeRho2 {F : Type*} [Field F]
    (D : Fin 6 → Matrix (Fin 6) (Fin 72) F) (w : Fin 72 → F) (x : Fin 15) : F :=
  let top (k : Fin 6) := bPrimeTop D k (subVec w (missIdx1 k)) (subVec w (missIdx2 k))
  let bot (k : Fin 6) := bPrimeBot D k (subVec w (missIdx2 k))
  match e15Rho2.symm x with
  | Sum.inl r => (top 0 + top 1) r
  | Sum.inr (Sum.inl r) => (top 2 + top 3) r
  | Sum.inr (Sum.inr (Sum.inl r)) => (top 4 + top 5) r
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl r))) => (bot 0 + bot 1 + bot 2) r
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr r))) => (bot 3 + bot 4 + bot 5) r

private noncomputable def decodeRho2Top {F : Type*} [Field F] (k : Fin 6)
    (D : Fin 6 → Matrix (Fin 6) (Fin 72) F) (Z : Fin 47 → F) (X : Fin 15 → F) : Fin 3 → F :=
  let x1a := fun r ↦ X (e15Rho2 (Sum.inl r))
  let x1b := fun r ↦ X (e15Rho2 (Sum.inr (Sum.inl r)))
  let x1c := fun r ↦ X (e15Rho2 (Sum.inr (Sum.inr (Sum.inl r))))
  match k with
  | ⟨0, _⟩ => x1a - bPrimeTop D 1 (cacheW1 Z) (cacheW2b Z)
  | ⟨1, _⟩ => x1a - bPrimeTop D 0 (cacheW1 Z) (cacheW2b Z)
  | ⟨2, _⟩ => x1b - bPrimeTop D 3 (cacheW1 Z) (cacheW2b Z)
  | ⟨3, _⟩ => x1b - bPrimeTop D 2 (cacheW1 Z) (cacheW2a Z)
  | ⟨4, _⟩ => x1c - bPrimeTop D 5 (cacheW1 Z) (cacheW2a Z)
  | ⟨5, _⟩ => x1c - bPrimeTop D 4 (cacheW1 Z) (cacheW2a Z)

private noncomputable def decodeRho2Bot {F : Type*} [Field F] (k : Fin 6)
    (D : Fin 6 → Matrix (Fin 6) (Fin 72) F) (Z : Fin 47 → F) (X : Fin 15 → F) : Fin 3 → F :=
  let x2a := fun r ↦ X (e15Rho2 (Sum.inr (Sum.inr (Sum.inr (Sum.inl r)))))
  let x2b := fun r ↦ X (e15Rho2 (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))))
  match k with
  | ⟨0, _⟩ => x2a - bPrimeBot D 1 (cacheW2b Z) - bPrimeBot D 2 (cacheW2a Z)
  | ⟨1, _⟩ => x2a - bPrimeBot D 0 (cacheW2b Z) - bPrimeBot D 2 (cacheW2a Z)
  | ⟨2, _⟩ => x2a - bPrimeBot D 0 (cacheW2b Z) - bPrimeBot D 1 (cacheW2a Z)
  | ⟨3, _⟩ => x2b - bPrimeBot D 4 (cacheW2b Z) - bPrimeBot D 5 (cacheW2a Z)
  | ⟨4, _⟩ => x2b - bPrimeBot D 3 (cacheW2b Z) - bPrimeBot D 5 (cacheW2a Z)
  | ⟨5, _⟩ => x2b - bPrimeBot D 3 (cacheW2b Z) - bPrimeBot D 4 (cacheW2a Z)

private noncomputable def example1DecodeRho2 {F : Type*} [Field F] (k : Fin 6)
    (D : Fin 6 → Matrix (Fin 6) (Fin 72) F) (Z : Fin 47 → F) (X : Fin 15 → F) : Fin 6 → F :=
  let bPrime : Fin 6 → F := fun r ↦ match (finSumFinEquiv (m := 3) (n := 3)).symm r with
    | Sum.inl i => decodeRho2Top k D Z X i | Sum.inr i => decodeRho2Bot k D Z X i
  (elimMatInv (subMat (D k) (missIdx1 k))).mulVec bPrime + cachedDemands k D Z

/-- Concrete finite-length `(6, 72, 6, 47, 15)` protocol achieving `ρ₂ = 5 / 24` in Example 1 via
linear row elimination `T_k` and two-stage delivery over any field `F`. -/
noncomputable def example1CodeRho2 (F : Type*) [Field F] :
    LinearRetrievalCode 6 72 6 47 15 F where
  place := example1Place
  encode := example1EncodeRho2
  decode := example1DecodeRho2

/-- `example1CodeRho2 F` uses uncoded cache placement. -/
theorem example1CodeRho2_isUncoded (F : Type*) [Field F] : (example1CodeRho2 F).IsUncoded :=
  ⟨example1PlaceIdx, fun _ _ _ ↦ rfl⟩

private lemma bPrime_stack_eq_elim_mulVec {F : Type*} [Field F]
    (D : Fin 6 → Matrix (Fin 6) (Fin 72) F) (w : Fin 72 → F) (k : Fin 6) :
    (fun r : Fin 6 ↦ match (finSumFinEquiv (m := 3) (n := 3)).symm r with
      | Sum.inl i => bPrimeTop D k (subVec w (missIdx1 k)) (subVec w (missIdx2 k)) i
      | Sum.inr i => bPrimeBot D k (subVec w (missIdx2 k)) i) =
      (elimMat (subMat (D k) (missIdx1 k))).mulVec
        ((subMat (D k) (missIdx1 k)).mulVec (subVec w (missIdx1 k)) +
          (subMat (D k) (missIdx2 k)).mulVec (subVec w (missIdx2 k))) := by
  ext r; rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := 3) (n := 3)).surjective r
  rw [Equiv.symm_apply_apply]
  rcases s with i | i
  · rw [finSumFinEquiv_apply_left]; rfl
  · rw [finSumFinEquiv_apply_right]; simp only [bPrimeBot, Pi.add_apply]
    have hzero : ((elimMat (subMat (D k) (missIdx1 k)) * subMat (D k) (missIdx1 k)).mulVec
        (subVec w (missIdx1 k))) (Fin.natAdd 3 i) = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [elimMat_mul_bot_zero, zero_mul]
    rw [hzero, zero_add]

private lemma decodeRho2Top_eq {F : Type*} [Field F]
    (D : Fin 6 → Matrix (Fin 6) (Fin 72) F) (w : Fin 72 → F) (k : Fin 6) :
    decodeRho2Top k D (example1Place k w) (example1EncodeRho2 D w) =
      bPrimeTop D k (subVec w (missIdx1 k)) (subVec w (missIdx2 k)) := by
  have hx1a : (fun r ↦ example1EncodeRho2 D w (e15Rho2 (Sum.inl r))) =
      bPrimeTop D 0 (subVec w (missIdx1 0)) (subVec w (missIdx2 0)) +
        bPrimeTop D 1 (subVec w (missIdx1 1)) (subVec w (missIdx2 1)) := by
    ext r; simp [example1EncodeRho2]
  have hx1b : (fun r ↦ example1EncodeRho2 D w (e15Rho2 (Sum.inr (Sum.inl r)))) =
      bPrimeTop D 2 (subVec w (missIdx1 2)) (subVec w (missIdx2 2)) +
        bPrimeTop D 3 (subVec w (missIdx1 3)) (subVec w (missIdx2 3)) := by
    ext r; simp [example1EncodeRho2]
  have hx1c : (fun r ↦ example1EncodeRho2 D w (e15Rho2 (Sum.inr (Sum.inr (Sum.inl r))))) =
      bPrimeTop D 4 (subVec w (missIdx1 4)) (subVec w (missIdx2 4)) +
        bPrimeTop D 5 (subVec w (missIdx1 5)) (subVec w (missIdx2 5)) := by
    ext r; simp [example1EncodeRho2]
  fin_cases k <;> (
    simp only [decodeRho2Top, cacheW1_place, cacheW2a_place, cacheW2b_place,
      missIdx1, missIdx2, hx1a, hx1b, hx1c]
    norm_num)

private lemma decodeRho2Bot_eq {F : Type*} [Field F]
    (D : Fin 6 → Matrix (Fin 6) (Fin 72) F) (w : Fin 72 → F) (k : Fin 6) :
    decodeRho2Bot k D (example1Place k w) (example1EncodeRho2 D w) =
      bPrimeBot D k (subVec w (missIdx2 k)) := by
  have hx2a : (fun r ↦
      example1EncodeRho2 D w (e15Rho2 (Sum.inr (Sum.inr (Sum.inr (Sum.inl r)))))) =
      bPrimeBot D 0 (subVec w (missIdx2 0)) + bPrimeBot D 1 (subVec w (missIdx2 1)) +
        bPrimeBot D 2 (subVec w (missIdx2 2)) := by ext r; simp [example1EncodeRho2]
  have hx2b : (fun r ↦
      example1EncodeRho2 D w (e15Rho2 (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))))) =
      bPrimeBot D 3 (subVec w (missIdx2 3)) + bPrimeBot D 4 (subVec w (missIdx2 4)) +
        bPrimeBot D 5 (subVec w (missIdx2 5)) := by ext r; simp [example1EncodeRho2]
  fin_cases k <;> (
    simp only [decodeRho2Bot, cacheW2a_place, cacheW2b_place, missIdx2, hx2a, hx2b]
    norm_num; abel)

/-- `example1CodeRho2 F` exactly decodes every worst-case demand over any field `F`. -/
theorem example1CodeRho2_decodesAll (F : Type*) [Field F] : (example1CodeRho2 F).DecodesAll := by
  intro D w k
  change example1DecodeRho2 k D (example1Place k w) (example1EncodeRho2 D w) = (D k).mulVec w
  rw [mulVec_split72 (D k) w]
  have hstack : (fun r : Fin 6 ↦
      match (finSumFinEquiv (m := 3) (n := 3)).symm r with
      | Sum.inl i => decodeRho2Top k D (example1Place k w) (example1EncodeRho2 D w) i
      | Sum.inr i => decodeRho2Bot k D (example1Place k w) (example1EncodeRho2 D w) i) =
      (elimMat (subMat (D k) (missIdx1 k))).mulVec
        ((subMat (D k) (missIdx1 k)).mulVec (subVec w (missIdx1 k)) +
          (subMat (D k) (missIdx2 k)).mulVec (subVec w (missIdx2 k))) := by
    simp only [decodeRho2Top_eq, decodeRho2Bot_eq]
    exact bPrime_stack_eq_elim_mulVec D w k
  have hcancel : (elimMatInv (subMat (D k) (missIdx1 k))).mulVec
      ((elimMat (subMat (D k) (missIdx1 k))).mulVec
        ((subMat (D k) (missIdx1 k)).mulVec (subVec w (missIdx1 k)) +
          (subMat (D k) (missIdx2 k)).mulVec (subVec w (missIdx2 k)))) =
      (subMat (D k) (missIdx1 k)).mulVec (subVec w (missIdx1 k)) +
        (subMat (D k) (missIdx2 k)).mulVec (subVec w (missIdx2 k)) := by
    rw [Matrix.mulVec_mulVec, elimMatInv_mul, Matrix.one_mulVec]
  dsimp only [example1DecodeRho2]; rw [hstack, hcancel]
  fin_cases k <;> (
    simp only [cachedDemands, cacheW1_place, cacheW2a_place, cacheW2b_place, missIdx1, missIdx2]
    norm_num; abel)

/-- Finite-length uncoded achievability of `(M = 47, R = 15)` for `(K = 6, F_len = 72, L = 6)`
via `example1CodeRho2` over any field `F`. -/
theorem example1_rho2_isUncodedAchievable (F : Type*) [Field F] :
    IsUncodedAchievable 6 72 6 47 15 F :=
  ⟨example1CodeRho2 F, example1CodeRho2_isUncoded F, example1CodeRho2_decodesAll F⟩

/-- Normalized achievability of `(μ = 47 / 72, ρ = 5 / 24)` at `λ = 1 / 12` for `K = 6` via
`example1CodeRho2` over any field `F`. -/
theorem example1_rho2_isNormalizedAchievable (F : Type*) [Field F] :
    IsNormalizedAchievable 6 (47 / 72) (1 / 12) (5 / 24) F :=
  ⟨72, 47, 6, 15, by norm_num, by norm_num, by norm_num, by norm_num,
    example1_rho2_isUncodedAchievable F⟩

end Example1Schemes

end Papers.arxiv_2012_14394
