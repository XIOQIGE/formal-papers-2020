module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adiel Statman, Liat Rozenberg, Dan Feldman,
   "Faster Projective Clustering Approximation of Big Data", arXiv:2011.13476,
   https://arxiv.org/abs/2011.13476. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2011_13476.Coreset
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic
import PaperLib.LinearAlgebra.Matrix.OrderedSVD.WeylMirskyEckart
import Papers.arxiv_2011_13476.BSS
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Fixed-Size Subspace Coresets (`Lemma \ref{cnw2}` and `Algorithm \ref{5}`, `arXiv:2011.13476`)

This module proves Cohen–Elder–Musco–Musco–Persu (2015) Lemma 11 (`Lemma \ref{cnw2}`,
`main.tex:833-835`) and the two-stage fixed-size coreset composition (`Algorithm \ref{5}`,
`main.tex:878-889`) unconditionally under standard Lean axioms, together with a concrete witness
documenting the literal parameter discrepancy in `Lemma \ref{cnw2}` / `Algorithm \ref{4}`
(`main.tex:834, 852`).

## Main results

- `Papers.arxiv_2011_13476.matrix_cnw_sparsifier`: pure matrix projection-cost-preserving
  coreset of size `≤ ⌈3200 k / ε²⌉` via Batson–Spielman–Srivastava sparsification and ordered SVD.
- `Papers.arxiv_2011_13476.lemma_cnw2_repaired`: repaired `Lemma \ref{cnw2}` (CEMMP 2015
  Lemma 11) producing a weighted subset `(C, u)` with `C ⊆ P`, `|C| ≤ ⌈3200 k / ε²⌉`, and
  `IsSingleSubspaceCoreset P w C u k ε`.
- `Papers.arxiv_2011_13476.isSubspaceCoreset_comp`,
  `Papers.arxiv_2011_13476.isSingleSubspaceCoreset_comp`,
  `Papers.arxiv_2011_13476.theorem_algorithm5_fixed_size_coreset`: exact coreset composition
  and fixed-size `O(k / ε²)` single-`k`-subspace coreset via `Algorithm \ref{5}`.
- `Papers.arxiv_2011_13476.lemma_cnw2_literal_param_discrepancy`: witness that literal
  `Algorithm \ref{4}` sets `δ_ℓ = ε - 2 ε² = -18/25 < 0` at `ε = 9/10` (within `Lemma \ref{cnw2}`'s
  literal interval `(0, 9/10]`) and `1 / (9/10)² = 100/81 ∉ ℤ`.
-/

public section

namespace Papers.arxiv_2011_13476

open scoped Matrix MatrixOrder

/-! ### Orthogonal projection matrices and Frobenius-trace identities -/

private noncomputable def orthProjMatrix {d : ℕ} (U : Submodule ℝ (Euc d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ (U.starProjection (EuclideanSpace.single j 1)) i

private theorem euc_sum_single {d : ℕ} (x : Euc d) :
    ∑ j : Fin d, x j • EuclideanSpace.single j (1 : ℝ) = x := by
  ext i
  simp [Pi.single_apply]

private theorem orthProjMatrix_mulVec {d : ℕ} (U : Submodule ℝ (Euc d)) (x : Euc d) :
    orthProjMatrix U *ᵥ x.ofLp = (U.starProjection x).ofLp := by
  ext i
  have hlin : U.starProjection x =
      ∑ j : Fin d, x j • U.starProjection (EuclideanSpace.single j 1) := by
    conv_lhs => rw [← euc_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]
  rw [hlin]
  simp [Matrix.mulVec, dotProduct, orthProjMatrix, mul_comm]

private theorem orthProjMatrix_transpose {d : ℕ} (U : Submodule ℝ (Euc d)) :
    (orthProjMatrix U)ᵀ = orthProjMatrix U := by
  ext i j
  simp only [Matrix.transpose_apply, orthProjMatrix, Matrix.of_apply]
  have h1 : (U.starProjection (EuclideanSpace.single i 1)) j =
      inner ℝ (EuclideanSpace.single j (1 : ℝ)) (U.starProjection (EuclideanSpace.single i 1)) := by
    rw [EuclideanSpace.inner_single_left]; simp
  have h2 : (U.starProjection (EuclideanSpace.single j 1)) i =
      inner ℝ (U.starProjection (EuclideanSpace.single j 1)) (EuclideanSpace.single i (1 : ℝ)) := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [h1, h2]
  exact (U.starProjection_isSymmetric (EuclideanSpace.single j 1)
    (EuclideanSpace.single i 1)).symm

private theorem orthProjMatrix_mul_self {d : ℕ} (U : Submodule ℝ (Euc d)) :
    orthProjMatrix U * orthProjMatrix U = orthProjMatrix U := by
  ext i j
  have hmv := congrFun (orthProjMatrix_mulVec U (U.starProjection (EuclideanSpace.single j 1))) i
  have hidem : U.starProjection (U.starProjection (EuclideanSpace.single j 1)) =
      U.starProjection (EuclideanSpace.single j 1) :=
    U.starProjection_eq_self_iff.mpr (U.starProjection_apply_mem _)
  rw [hidem] at hmv
  have hcol : (U.starProjection (EuclideanSpace.single j 1)).ofLp =
      fun k ↦ orthProjMatrix U k j := by
    ext k; simp [orthProjMatrix]
  rw [hcol] at hmv
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, orthProjMatrix] using hmv

private theorem orthProjMatrix_add_orthogonal {d : ℕ} (U : Submodule ℝ (Euc d)) :
    orthProjMatrix U + orthProjMatrix Uᗮ = 1 := by
  ext i j
  have h := congrFun (congrArg WithLp.ofLp
    (U.starProjection_add_starProjection_orthogonal (EuclideanSpace.single j (1 : ℝ)))) i
  change (U.starProjection (EuclideanSpace.single j (1 : ℝ))) i +
    (Uᗮ.starProjection (EuclideanSpace.single j (1 : ℝ))) i =
    (EuclideanSpace.single j (1 : ℝ)) i at h
  simp only [Matrix.add_apply, orthProjMatrix, Matrix.of_apply, Matrix.one_apply, h]
  simp

private theorem orthProjMatrix_rank {d : ℕ} (U : Submodule ℝ (Euc d)) :
    (orthProjMatrix U).rank = Module.finrank ℝ U := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
  have hrange : LinearMap.range (Matrix.toEuclideanLin (orthProjMatrix U)) = U := by
    ext x
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      have heq : Matrix.toEuclideanLin (orthProjMatrix U) y = U.starProjection y := by
        ext i
        have := congrFun (orthProjMatrix_mulVec U y) i
        simpa [Matrix.toLpLin_apply] using this
      rw [heq]
      exact Submodule.starProjection_apply_mem U y
    · intro hx
      refine ⟨x, ?_⟩
      ext i
      have hmv := congrFun (orthProjMatrix_mulVec U x) i
      have hfix : U.starProjection x = x := U.starProjection_eq_self_iff.mpr hx
      rw [hfix] at hmv
      simpa [Matrix.toLpLin_apply] using hmv
  rw [hrange]

private theorem trace_idempotent_hermitian_eq_rank {d : ℕ}
    {P : Matrix (Fin d) (Fin d) ℝ} (hH : P.IsHermitian) (hidem : P * P = P) :
    P.trace = (P.rank : ℝ) := by
  rw [hH.trace_eq_sum_eigenvalues, hH.rank_eq_card_non_zero_eigs]
  have heig01 : ∀ i : Fin d, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
    intro i
    let v : Fin d → ℝ := hH.eigenvectorBasis i
    have hv_ne : v ≠ 0 := by
      intro h0
      have hnorm : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
      have hv0 : hH.eigenvectorBasis i = 0 := by
        ext j; exact congrFun h0 j
      rw [hv0, norm_zero] at hnorm
      norm_num at hnorm
    have h1 : P *ᵥ v = hH.eigenvalues i • v := hH.mulVec_eigenvectorBasis i
    have h2 : P *ᵥ (P *ᵥ v) = (hH.eigenvalues i * hH.eigenvalues i) • v := by
      rw [h1, Matrix.mulVec_smul, h1, smul_smul]
    rw [Matrix.mulVec_mulVec, hidem, h1] at h2
    have hsub : (hH.eigenvalues i * hH.eigenvalues i - hH.eigenvalues i) • v = 0 := by
      rw [sub_smul, sub_eq_zero]; exact h2.symm
    have hsc : hH.eigenvalues i * hH.eigenvalues i - hH.eigenvalues i = 0 :=
      (smul_eq_zero.mp hsub).resolve_right hv_ne
    have hfac : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1'
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  have hsum : ∑ i : Fin d, hH.eigenvalues i =
      ∑ i : Fin d, if hH.eigenvalues i ≠ 0 then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases heig01 i with h0 | h1
    · simp [h0]
    · simp [h1]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [hsum, Finset.sum_boole]
  congr 1
  rw [Fintype.card_subtype]

private theorem trace_transpose_mul_self_eq_sum_sq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    (Xᵀ * X).trace = ∑ i : Fin m, ∑ j : Fin n, (X i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [Finset.sum_comm]

private theorem frobenius_norm_sq_eq_trace {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖X‖ ^ 2) = (Xᵀ * X).trace := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, trace_transpose_mul_self_eq_sum_sq]
  have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, ‖X i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

private theorem sum_sq_singVal_eq_trace {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    ∑ j : Fin (min m n), (Matrix.OrderedSVD.singVal X j) ^ 2 = (Xᵀ * X).trace := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.OrderedSVD.sum_sq_singVal_eq_frobenius_norm_sq X, frobenius_norm_sq_eq_trace]

private theorem abs_quad_le_of_posSemidef_bounds {d : ℕ} {E : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hlo : (E + c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hhi : (c • (1 : Matrix (Fin d) (Fin d) ℝ) - E).PosSemidef) (x : Fin d → ℝ) :
    |x ⬝ᵥ (E *ᵥ x)| ≤ c * (x ⬝ᵥ x) := by
  have h1 := hlo.dotProduct_mulVec_nonneg x
  have h2 := hhi.dotProduct_mulVec_nonneg x
  simp only [star_trivial, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem abs_trace_transpose_mul_mul_le {m d : ℕ} {E : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hlo : (E + c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hhi : (c • (1 : Matrix (Fin d) (Fin d) ℝ) - E).PosSemidef)
    (M : Matrix (Fin d) (Fin m) ℝ) :
    |(Mᵀ * E * M).trace| ≤ c * (Mᵀ * M).trace := by
  have htr : (Mᵀ * E * M).trace = ∑ r : Fin m, (Mᵀ r) ⬝ᵥ (E *ᵥ (Mᵀ r)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have htr2 : (Mᵀ * M).trace = ∑ r : Fin m, (Mᵀ r) ⬝ᵥ (Mᵀ r) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      dotProduct]
  rw [htr, htr2, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun r _ ↦ abs_quad_le_of_posSemidef_bounds hlo hhi (Mᵀ r))

private theorem singVal_le_of_posSemidef_bounds {d : ℕ} {E : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hH : E.IsHermitian)
    (hlo : (E + c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hhi : (c • (1 : Matrix (Fin d) (Fin d) ℝ) - E).PosSemidef)
    (k : Fin (min d d)) : Matrix.OrderedSVD.singVal E k ≤ c := by
  have hle_op := Matrix.OrderedSVD.singVal_le_spectralOpNorm E k
  refine hle_op.trans ?_
  have hE_spec : E = (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
      Matrix.diagonal hH.eigenvalues *
      ((hH.eigenvectorUnitary⁻¹ : Matrix.unitaryGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) := by
    have hinv : ((hH.eigenvectorUnitary⁻¹ : Matrix.unitaryGroup (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ) = (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
      simp [Matrix.star_eq_conjTranspose]
    rw [hinv]
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  rw [hE_spec, Matrix.OrderedSVD.spectralOpNorm_unitary_mul_mul_unitary,
    Matrix.OrderedSVD.spectralOpNorm_eq_opNorm_toEuclideanLin]
  have heig_abs : ∀ i : Fin d, |hH.eigenvalues i| ≤ c := fun i ↦ by
    let v : Fin d → ℝ := hH.eigenvectorBasis i
    have hv_norm : v ⬝ᵥ v = 1 := by
      have h1 : ‖hH.eigenvectorBasis i‖ ^ 2 = 1 := by
        rw [hH.eigenvectorBasis.orthonormal.1 i, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [v, dotProduct, sq] using h1
    have hq : v ⬝ᵥ (E *ᵥ v) = hH.eigenvalues i := by
      rw [hH.mulVec_eigenvectorBasis i, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
    have hb := abs_quad_le_of_posSemidef_bounds hlo hhi v
    rwa [hq, hv_norm, mul_one] at hb
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦ ?_
  have hsq : ‖(Matrix.toEuclideanLin (Matrix.diagonal hH.eigenvalues)) x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs, mul_pow]
    have hle : (hH.eigenvalues i) ^ 2 ≤ c ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hc]; exact heig_abs i)
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  change ‖(Matrix.toEuclideanLin (Matrix.diagonal hH.eigenvalues)) x‖ ≤ c * ‖x‖
  nlinarith only [hsq, norm_nonneg ((Matrix.toEuclideanLin (Matrix.diagonal hH.eigenvalues)) x),
    mul_nonneg hc (norm_nonneg x)]

private theorem trace_posSemidef_mul_le {d : ℕ} {M A B : Matrix (Fin d) (Fin d) ℝ}
    (hBA : (B - A).PosSemidef) :
    (Mᵀ * A * M).trace ≤ (Mᵀ * B * M).trace := by
  have hdiff : (Mᵀ * B * M).trace - (Mᵀ * A * M).trace = (Mᵀ * (B - A) * M).trace := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
  have hpsd : (Mᵀ * (B - A) * M).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hBA.conjTranspose_mul_mul_same M
  linarith [hpsd.trace_nonneg]

/-! ### Pure matrix Cohen–Elder–Musco–Musco–Persu (2015) Lemma 11 -/

/-- Helper combining the three trace error terms `T1`, `T2`, `T3` in Case 2 of CEMMP (2015) Lemma
11 (`matrix_cnw_sparsifier`). -/
private theorem matrix_cnw_case2_error_bound {d k : ℕ}
    {E PQ PS D1 Pi2 : Matrix (Fin d) (Fin d) ℝ} {η μ tailK costAQ : ℝ}
    (hη0 : 0 < η) (hμ_pos : 0 < μ) (hEY : tailK ≤ costAQ) (hAQ_nn : 0 ≤ costAQ)
    (hkμ : (k : ℝ) * μ = tailK)
    (hE_herm : E.IsHermitian)
    (hE_lo : (E + (2 * η) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hE_hi : ((2 * η) • (1 : Matrix (Fin d) (Fin d) ℝ) - E).PosSemidef)
    (hPQ_t : PQᵀ = PQ) (hPQ2 : PQ * PQ = PQ)
    (hPS_t : PSᵀ = PS) (hPS2 : PS * PS = PS) (hPS_add_PQ : PS + PQ = 1)
    (hPS_rank : PS.rank ≤ k) (hPS_tr : PS.trace ≤ (k : ℝ))
    (hD1_t : D1ᵀ = D1) (hPi2_t : Pi2ᵀ = Pi2) (hPi2_sq : Pi2 * Pi2 = Pi2)
    (h1Pi2 : ((1 : Matrix (Fin d) (Fin d) ℝ) - Pi2).PosSemidef)
    (hPi2_D1 : Pi2 * D1 = 0)
    (hhead_le : (PQ * D1 * D1 * PQ).trace ≤ costAQ)
    (hPi2E_tr : |(Pi2 * E * Pi2).trace| ≤ 2 * η * (k : ℝ)) :
    let D2 : Matrix (Fin d) (Fin d) ℝ := Real.sqrt μ • Pi2
    |(PQ * D1 * E * D1 * PQ).trace + (PQ * D2 * E * D2 * PQ).trace +
        2 * (PQ * D1 * E * D2 * PQ).trace| ≤ 10 * η * costAQ := by
  intro D2
  have hsqμ : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ_pos.le
  let T1 : ℝ := (PQ * D1 * E * D1 * PQ).trace
  let T2 : ℝ := (PQ * D2 * E * D2 * PQ).trace
  let T3 : ℝ := (PQ * D1 * E * D2 * PQ).trace
  have hT1 : |T1| ≤ 2 * η * costAQ := by
    have hM1 : (D1 * PQ)ᵀ * E * (D1 * PQ) = PQ * D1 * E * D1 * PQ := by
      simp only [Matrix.transpose_mul, hD1_t, hPQ_t, Matrix.mul_assoc]
    have hM2 : (D1 * PQ)ᵀ * (D1 * PQ) = PQ * D1 * D1 * PQ := by
      simp only [Matrix.transpose_mul, hD1_t, hPQ_t, Matrix.mul_assoc]
    have hb := abs_trace_transpose_mul_mul_le hE_lo hE_hi (D1 * PQ)
    rw [hM1, hM2] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hhead_le (by positivity))
  have hT2 : |T2| ≤ 4 * η * costAQ := by
    have hstep1 : T2 = μ * (Pi2 * E * Pi2 * PQ).trace := by
      dsimp only [T2, D2]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      rw [← mul_assoc, hsqμ]
      congr 1
      calc (PQ * Pi2 * E * Pi2 * PQ).trace
          = (PQ * (PQ * Pi2 * E * Pi2)).trace := Matrix.trace_mul_comm _ _
        _ = ((PQ * PQ) * Pi2 * E * Pi2).trace := by simp only [Matrix.mul_assoc]
        _ = (PQ * (Pi2 * E * Pi2)).trace := by rw [hPQ2]; simp only [Matrix.mul_assoc]
        _ = (Pi2 * E * Pi2 * PQ).trace := Matrix.trace_mul_comm _ _
    have hstep2 : (Pi2 * E * Pi2 * PQ).trace =
        (Pi2 * E * Pi2).trace - (PS * Pi2 * E * Pi2 * PS).trace := by
      have hPQ_sub : PQ = 1 - PS := by rw [← hPS_add_PQ]; abel
      rw [hPQ_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
      congr 1
      calc (Pi2 * E * Pi2 * PS).trace
          = (Pi2 * E * Pi2 * (PS * PS)).trace := by rw [hPS2]
        _ = ((Pi2 * E * Pi2 * PS) * PS).trace := by simp only [Matrix.mul_assoc]
        _ = (PS * (Pi2 * E * Pi2 * PS)).trace := Matrix.trace_mul_comm _ _
        _ = (PS * Pi2 * E * Pi2 * PS).trace := by simp only [Matrix.mul_assoc]
    have hT2_split : T2 = μ * (Pi2 * E * Pi2).trace - μ * (PS * Pi2 * E * Pi2 * PS).trace := by
      rw [hstep1, hstep2]; ring
    have hpart1 : |μ * (Pi2 * E * Pi2).trace| ≤ 2 * η * tailK := by
      rw [abs_mul, abs_of_pos hμ_pos]
      have h1 := mul_le_mul_of_nonneg_left hPi2E_tr hμ_pos.le
      calc μ * |(Pi2 * E * Pi2).trace| ≤ μ * (2 * η * (k : ℝ)) := h1
        _ = 2 * η * ((k : ℝ) * μ) := by ring
        _ = 2 * η * tailK := by rw [hkμ]
    have hpart2 : |μ * (PS * Pi2 * E * Pi2 * PS).trace| ≤ 2 * η * tailK := by
      rw [abs_mul, abs_of_pos hμ_pos]
      have hM1 : (Pi2 * PS)ᵀ * E * (Pi2 * PS) = PS * Pi2 * E * Pi2 * PS := by
        simp only [Matrix.transpose_mul, hPi2_t, hPS_t, Matrix.mul_assoc]
      have hM2 : (Pi2 * PS)ᵀ * (Pi2 * PS) = PS * Pi2 * PS := by
        simp only [Matrix.transpose_mul, hPi2_t, hPS_t, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Pi2 Pi2, hPi2_sq]
      have hb := abs_trace_transpose_mul_mul_le hE_lo hE_hi (Pi2 * PS)
      rw [hM1, hM2] at hb
      have hle_PS : (PS * Pi2 * PS).trace ≤ PS.trace := by
        have h1 := trace_posSemidef_mul_le (M := PS) (A := Pi2) (B := 1) h1Pi2
        simpa [hPS_t, hPS2] using h1
      have hle_k : |(PS * Pi2 * E * Pi2 * PS).trace| ≤ 2 * η * (k : ℝ) :=
        hb.trans (mul_le_mul_of_nonneg_left (hle_PS.trans hPS_tr) (by positivity))
      calc μ * |(PS * Pi2 * E * Pi2 * PS).trace|
          ≤ μ * (2 * η * (k : ℝ)) := mul_le_mul_of_nonneg_left hle_k hμ_pos.le
        _ = 2 * η * ((k : ℝ) * μ) := by ring
        _ = 2 * η * tailK := by rw [hkμ]
    rw [hT2_split]
    calc |μ * (Pi2 * E * Pi2).trace - μ * (PS * Pi2 * E * Pi2 * PS).trace|
        ≤ |μ * (Pi2 * E * Pi2).trace| + |μ * (PS * Pi2 * E * Pi2 * PS).trace| := abs_sub _ _
      _ ≤ 2 * η * tailK + 2 * η * tailK := add_le_add hpart1 hpart2
      _ = 4 * η * tailK := by ring
      _ ≤ 4 * η * costAQ := mul_le_mul_of_nonneg_left hEY (by positivity)
  have hT3 : |T3| ≤ 2 * η * costAQ := by
    let X : Matrix (Fin d) (Fin d) ℝ := D2 * PQ * D1
    have hT3_eq : T3 = (Eᴴ * X).trace := by
      rw [hE_herm.eq]
      dsimp only [T3, X]
      calc (PQ * D1 * E * D2 * PQ).trace
          = ((PQ * D1 * E) * (D2 * PQ)).trace := by simp only [Matrix.mul_assoc]
        _ = ((D2 * PQ) * (PQ * D1 * E)).trace := Matrix.trace_mul_comm _ _
        _ = (D2 * (PQ * PQ) * D1 * E).trace := by simp only [Matrix.mul_assoc]
        _ = (E * (D2 * PQ * D1)).trace := by rw [hPQ2, Matrix.trace_mul_comm]
    have hX_rank : X.rank ≤ k := by
      have hD2D1 : D2 * D1 = 0 := by
        dsimp only [D2]
        rw [Matrix.smul_mul, hPi2_D1, smul_zero]
      have hX_neg : X = (-1 : Matrix (Fin d) (Fin d) ℝ) * (D2 * PS * D1) := by
        have hPQ_sub : PQ = 1 - PS := by rw [← hPS_add_PQ]; abel
        dsimp only [X]
        rw [hPQ_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hD2D1, zero_sub]
        simp
      rw [hX_neg]
      exact (Matrix.rank_mul_le_right _ _).trans
        ((Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hPS_rank))
    have hX_frob : (Xᵀ * X).trace ≤ μ * costAQ := by
      have hD2_sq : D2 * D2 = μ • Pi2 := by
        dsimp only [D2]
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsqμ, hPi2_sq]
      have hXtX : Xᵀ * X = μ • ((PQ * D1)ᵀ * Pi2 * (PQ * D1)) := by
        dsimp only [X, D2]
        simp only [Matrix.transpose_mul, Matrix.transpose_smul, hD1_t, hPi2_t, hPQ_t,
          Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsqμ, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Pi2 Pi2, hPi2_sq]
      have hle := trace_posSemidef_mul_le (M := PQ * D1) (A := Pi2) (B := 1) h1Pi2
      rw [hXtX, Matrix.trace_smul, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ hμ_pos.le
      have htr1 : ((PQ * D1)ᵀ * 1 * (PQ * D1)).trace = (PQ * D1 * D1 * PQ).trace := by
        simp only [Matrix.mul_one, Matrix.transpose_mul, hD1_t, hPQ_t]
        calc (D1 * PQ * (PQ * D1)).trace
            = (D1 * (PQ * PQ) * D1).trace := by simp only [Matrix.mul_assoc]
          _ = ((D1 * PQ) * D1).trace := by rw [hPQ2]
          _ = (D1 * (D1 * PQ)).trace := Matrix.trace_mul_comm _ _
          _ = (D1 * D1 * (PQ * PQ)).trace := by rw [hPQ2]; simp only [Matrix.mul_assoc]
          _ = ((D1 * D1 * PQ) * PQ).trace := by simp only [Matrix.mul_assoc]
          _ = (PQ * (D1 * D1 * PQ)).trace := Matrix.trace_mul_comm _ _
          _ = (PQ * D1 * D1 * PQ).trace := by simp only [Matrix.mul_assoc]
      rw [htr1] at hle
      exact hle.trans hhead_le
    have hvn := Matrix.OrderedSVD.vonNeumann_abs_re_trace_le E X
    rw [RCLike.re_to_real] at hvn
    rw [hT3_eq]
    have hsingE : ∀ j : Fin (min d d), Matrix.OrderedSVD.singVal E j ≤ 2 * η :=
      singVal_le_of_posSemidef_bounds (by positivity) hE_herm hE_lo hE_hi
    have hsum_singX : ∑ j : Fin (min d d), Matrix.OrderedSVD.singVal X j ≤ costAQ := by
      let Sk : Finset (Fin (min d d)) := Finset.univ.filter fun j ↦ (j : ℕ) < k
      have hSk_card : Sk.card ≤ k := by
        have hsub : Sk.image (fun j : Fin (min d d) ↦ (j : ℕ)) ⊆ Finset.range k := by
          intro x hx
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        calc Sk.card = (Sk.image (fun j : Fin (min d d) ↦ (j : ℕ))).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.range k).card := Finset.card_le_card hsub
          _ = k := Finset.card_range k
      have hsum_eq : ∑ j : Fin (min d d), Matrix.OrderedSVD.singVal X j =
          ∑ j ∈ Sk, Matrix.OrderedSVD.singVal X j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        have hge : k ≤ (j : ℕ) := by
          simp only [Sk, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj; exact hj
        exact (Matrix.OrderedSVD.singVal_eq_zero_iff_rank_le X j).mpr (hX_rank.trans hge)
      have hcs : (∑ j ∈ Sk, Matrix.OrderedSVD.singVal X j) ^ 2 ≤
          (Sk.card : ℝ) * ∑ j ∈ Sk, (Matrix.OrderedSVD.singVal X j) ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Sk (fun _ ↦ (1 : ℝ))
          (fun j ↦ Matrix.OrderedSVD.singVal X j)
        simpa using h
      have hsq_sum : ∑ j ∈ Sk, (Matrix.OrderedSVD.singVal X j) ^ 2 ≤ (Xᵀ * X).trace := by
        calc ∑ j ∈ Sk, (Matrix.OrderedSVD.singVal X j) ^ 2
            ≤ ∑ j : Fin (min d d), (Matrix.OrderedSVD.singVal X j) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg _
          _ = (Xᵀ * X).trace := sum_sq_singVal_eq_trace X
      have hsq_le : (∑ j : Fin (min d d), Matrix.OrderedSVD.singVal X j) ^ 2 ≤ costAQ ^ 2 := by
        rw [hsum_eq]
        calc (∑ j ∈ Sk, Matrix.OrderedSVD.singVal X j) ^ 2
            ≤ (Sk.card : ℝ) * ∑ j ∈ Sk, (Matrix.OrderedSVD.singVal X j) ^ 2 := hcs
          _ ≤ (k : ℝ) * (Xᵀ * X).trace := by
              have hcard_r : (Sk.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hSk_card
              have hnn_s : 0 ≤ ∑ j ∈ Sk, (Matrix.OrderedSVD.singVal X j) ^ 2 :=
                Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
              exact mul_le_mul hcard_r hsq_sum hnn_s (by positivity)
          _ ≤ (k : ℝ) * (μ * costAQ) := mul_le_mul_of_nonneg_left hX_frob (by positivity)
          _ = tailK * costAQ := by rw [← mul_assoc, hkμ]
          _ ≤ costAQ * costAQ := mul_le_mul_of_nonneg_right hEY hAQ_nn
          _ = costAQ ^ 2 := (sq _).symm
      have hsum_nn : 0 ≤ ∑ j : Fin (min d d), Matrix.OrderedSVD.singVal X j :=
        Finset.sum_nonneg fun j _ ↦ Matrix.OrderedSVD.singVal_nonneg X j
      nlinarith only [hsq_le, hsum_nn, hAQ_nn]
    calc |(Eᴴ * X).trace|
        ≤ ∑ j : Fin (min d d), Matrix.OrderedSVD.singVal E j * Matrix.OrderedSVD.singVal X j :=
          hvn
      _ ≤ ∑ j : Fin (min d d), (2 * η) * Matrix.OrderedSVD.singVal X j :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (hsingE j) (Matrix.OrderedSVD.singVal_nonneg X j)
      _ = (2 * η) * ∑ j : Fin (min d d), Matrix.OrderedSVD.singVal X j :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * η) * costAQ := mul_le_mul_of_nonneg_left hsum_singX (by positivity)
  have h2T3 : |2 * T3| = 2 * |T3| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc |T1 + T2 + 2 * T3|
      ≤ |T1 + T2| + |2 * T3| := abs_add_le _ _
    _ ≤ |T1| + |T2| + 2 * |T3| := by linarith only [abs_add_le T1 T2, h2T3]
    _ ≤ 2 * η * costAQ + 4 * η * costAQ + 2 * (2 * η * costAQ) := by linarith only [hT1, hT2, hT3]
    _ = 10 * η * costAQ := by ring

/-- **Pure matrix CEMMP (2015) Lemma 11** (`Lemma \ref{cnw2}`, repaired):
for any `n × d` real matrix `A`, `k ≥ 1`, and `ε ∈ (0, 1]`, there exist nonnegative row weights
`s : Fin n → ℝ` supported on at most `⌈3200 k / ε²⌉` rows such that for every orthogonal
projection matrix `Q` onto a codimension-`≤ k` subspace (`Qᵀ = Q`, `Q² = Q`, `(1 - Q).rank ≤ k`,
`(1 - Q).trace ≤ k`),
`|‖diag(√s) A Q‖_F² - ‖A Q‖_F²| ≤ ε ‖A Q‖_F²`. -/
theorem matrix_cnw_sparsifier {n d k : ℕ} (hk : 1 ≤ k) (A : Matrix (Fin n) (Fin d) ℝ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i) ∧
      (Finset.univ.filter fun i ↦ s i ≠ 0).card ≤ Nat.ceil (3200 * (k : ℝ) / ε ^ 2) ∧
      ∀ Q : Matrix (Fin d) (Fin d) ℝ, Qᵀ = Q → Q * Q = Q →
        Matrix.rank (1 - Q) ≤ k → ((1 : Matrix (Fin d) (Fin d) ℝ) - Q).trace ≤ (k : ℝ) →
        |((Matrix.diagonal (fun i ↦ Real.sqrt (s i)) * A * Q)ᵀ *
            (Matrix.diagonal (fun i ↦ Real.sqrt (s i)) * A * Q)).trace -
          ((A * Q)ᵀ * (A * Q)).trace| ≤ ε * ((A * Q)ᵀ * (A * Q)).trace := by
  classical
  obtain ⟨U, V, hSVD⟩ := Matrix.OrderedSVD.exists_svd_factorization A
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hSVD
  let Um : Matrix (Fin n) (Fin n) ℝ := U
  let Vm : Matrix (Fin d) (Fin d) ℝ := V
  let σ : Fin (min n d) → ℝ := Matrix.OrderedSVD.singVal A
  have hU_orth : Umᵀ * Um = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp U.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hV_orth_l : Vmᵀ * Vm = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp V.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hV_orth_r : Vm * Vmᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp V.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hAV : A * Vm = Um * Matrix.OrderedSVD.rectDiag n d σ := by
    rw [hSVD, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc, hV_orth_l,
      Matrix.mul_one]
  have hAV_entry : ∀ (i : Fin n) (j : Fin d),
      (A * Vm) i j = if h : (j : ℕ) < min n d then
        Um i ⟨j, lt_of_lt_of_le h (Nat.min_le_left n d)⟩ * σ ⟨j, h⟩ else 0 := by
    intro i j
    rw [hAV, Matrix.mul_apply]
    by_cases hj : (j : ℕ) < min n d
    · rw [dite_eq_left_of_eq_true (eq_true hj)]
      let jn : Fin n := ⟨j, lt_of_lt_of_le hj (Nat.min_le_left n d)⟩
      rw [Finset.sum_eq_single jn]
      · simp [jn, Matrix.OrderedSVD.rectDiag_apply]
      · intro l _ hlj
        have hne : (l : ℕ) ≠ (j : ℕ) := fun heq ↦ hlj (Fin.ext heq)
        rw [Matrix.OrderedSVD.rectDiag_apply_of_ne n d σ hne, mul_zero]
      · intro habs; exact absurd (Finset.mem_univ jn) habs
    · rw [dite_eq_right_of_eq_false (eq_false hj)]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hne : (l : ℕ) ≠ (j : ℕ) := by
        intro heq
        exact hj (Nat.lt_min.mpr ⟨heq ▸ l.isLt, j.isLt⟩)
      rw [Matrix.OrderedSVD.rectDiag_apply_of_ne n d σ hne, mul_zero]
  have hσ_nn : ∀ j, 0 ≤ σ j := Matrix.OrderedSVD.singVal_nonneg A
  have hσ_anti : Antitone σ := Matrix.OrderedSVD.singVal_antitone A
  -- Helper rewriting `‖diag(√s) A Q‖_F²` via `weightedGram`.
  have hdiag_sq : ∀ (s : Fin n → ℝ), (∀ i, 0 ≤ s i) →
      (Matrix.diagonal (fun i ↦ Real.sqrt (s i)))ᵀ *
        Matrix.diagonal (fun i ↦ Real.sqrt (s i)) = Matrix.diagonal s := fun s hs ↦ by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact Real.mul_self_sqrt (hs i)
  by_cases hrank : A.rank ≤ 2 * k
  · -- Case 1: `A.rank ≤ 2 k` — sparsify the first `r = A.rank` left singular columns directly.
    let r : ℕ := A.rank
    have hr_le_min : r ≤ min n d := by
      have h1 : A.rank ≤ n := Matrix.rank_le_height A
      have h2 : A.rank ≤ d := Matrix.rank_le_width A
      omega
    let B : Matrix (Fin n) (Fin r) ℝ :=
      Matrix.of fun i j ↦ Um i ⟨j, lt_of_lt_of_le j.isLt (hr_le_min.trans (Nat.min_le_left n d))⟩
    have hBtB : Bᵀ * B = 1 := by
      ext a b
      have h := congrFun (congrFun hU_orth
        ⟨a, lt_of_lt_of_le a.isLt (hr_le_min.trans (Nat.min_le_left n d))⟩)
        ⟨b, lt_of_lt_of_le b.isLt (hr_le_min.trans (Nat.min_le_left n d))⟩
      simp only [Matrix.mul_apply, Matrix.transpose_apply, B, Matrix.of_apply,
        Matrix.one_apply, Fin.ext_iff] at h ⊢
      exact h
    have htr_le : (Bᵀ * B).trace ≤ 2 * (k : ℝ) := by
      rw [hBtB, Matrix.trace_one, Fintype.card_fin]
      exact_mod_cast hrank
    have hτ : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    obtain ⟨s, hs_nn, hs_card, hlo, hhi⟩ :=
      bss_spectral_sparsifier B hτ (by linarith : 0 < ε / 2) (by linarith : ε / 2 ≤ 1 / 2) htr_le
    refine ⟨s, hs_nn, hs_card.trans (Nat.ceil_mono ?_), ?_⟩
    · have h1 : 8 * (2 * (k : ℝ)) / (ε / 2) ^ 2 = 64 * (k : ℝ) / ε ^ 2 := by
        field_simp [hε0.ne']; ring
      rw [h1]
      gcongr
      norm_num
    · intro Q hQt hQ2 _ _
      let S_r : Matrix (Fin r) (Fin d) ℝ :=
        Matrix.of fun a j ↦ σ ⟨a, lt_of_lt_of_le a.isLt hr_le_min⟩ * Vm j ⟨a,
          lt_of_lt_of_le a.isLt (hr_le_min.trans (Nat.min_le_right n d))⟩
      have hA_fac : A = B * S_r := by
        have h1 : A * Vm = B * (S_r * Vm) := by
          ext i j
          rw [hAV_entry i j]
          have hSrV : ∀ a : Fin r, (S_r * Vm) a j =
              if (a : ℕ) = (j : ℕ) then σ ⟨a, lt_of_lt_of_le a.isLt hr_le_min⟩ else 0 := by
            intro a
            let ad : Fin d := ⟨a, lt_of_lt_of_le a.isLt (hr_le_min.trans (Nat.min_le_right n d))⟩
            have horth := congrFun (congrFun hV_orth_l ad) j
            simp only [Matrix.mul_apply, Matrix.transpose_apply, S_r, Matrix.of_apply,
              Matrix.one_apply, ad, Fin.ext_iff] at horth ⊢
            simp_rw [mul_assoc]
            rw [← Finset.mul_sum, horth]
            split_ifs <;> ring
          rw [Matrix.mul_apply]
          simp_rw [hSrV]
          by_cases hjr : (j : ℕ) < r
          · have hjm : (j : ℕ) < min n d := lt_of_lt_of_le hjr hr_le_min
            rw [dite_eq_left_of_eq_true (eq_true hjm)]
            rw [Finset.sum_eq_single (⟨j, hjr⟩ : Fin r)]
            · simp [B]
            · intro a _ ha
              have hne : (a : ℕ) ≠ (j : ℕ) := fun h ↦ ha (Fin.ext h)
              simp [hne]
            · intro habs; exact absurd (Finset.mem_univ _) habs
          · have hzero_sum : ∑ a : Fin r, B i a *
                (if (a : ℕ) = (j : ℕ) then σ ⟨a, lt_of_lt_of_le a.isLt hr_le_min⟩ else 0) = 0 := by
              refine Finset.sum_eq_zero fun a _ ↦ ?_
              have hne : (a : ℕ) ≠ (j : ℕ) := by omega
              simp [hne]
            rw [hzero_sum]
            split_ifs with hjm
            · have hσ0 : σ ⟨j, hjm⟩ = 0 :=
                (Matrix.OrderedSVD.singVal_eq_zero_iff_rank_le A ⟨j, hjm⟩).mpr
                  (show A.rank ≤ (j : ℕ) by omega)
              simp [hσ0]
            · rfl
        calc A = (A * Vm) * Vmᵀ := by rw [Matrix.mul_assoc, hV_orth_r, Matrix.mul_one]
          _ = (B * (S_r * Vm)) * Vmᵀ := by rw [h1]
          _ = B * S_r := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hV_orth_r, Matrix.mul_one]
      let M : Matrix (Fin r) (Fin d) ℝ := S_r * Q
      have htrA : ((A * Q)ᵀ * (A * Q)).trace = (Mᵀ * M).trace := by
        rw [hA_fac, Matrix.mul_assoc B S_r Q]
        change ((B * M)ᵀ * (B * M)).trace = _
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ B M, hBtB, Matrix.one_mul]
      have htrC : ((Matrix.diagonal (fun i ↦ Real.sqrt (s i)) * A * Q)ᵀ *
          (Matrix.diagonal (fun i ↦ Real.sqrt (s i)) * A * Q)).trace =
          (Mᵀ * weightedGram B s * M).trace := by
        have hM : Matrix.diagonal (fun i ↦ Real.sqrt (s i)) * A * Q =
            Matrix.diagonal (fun i ↦ Real.sqrt (s i)) * B * M := by
          rw [hA_fac]; simp only [M, Matrix.mul_assoc]
        rw [hM]
        have h1 : (Matrix.diagonal (fun i ↦ Real.sqrt (s i)) * B * M)ᵀ *
            (Matrix.diagonal (fun i ↦ Real.sqrt (s i)) * B * M) =
            Mᵀ * weightedGram B s * M := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (Matrix.diagonal _)ᵀ (Matrix.diagonal _), hdiag_sq s hs_nn]
          simp only [weightedGram_eq_transpose_mul_diagonal_mul, Matrix.mul_assoc]
        rw [h1]
      rw [htrA, htrC]
      have hlo' : (weightedGram B s - 1 + ε • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef := by
        rw [hBtB] at hlo
        have hpad : ((ε / 2) • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef :=
          Matrix.PosSemidef.one.smul (by linarith)
        have hsum := hlo.add hpad
        have heq : (weightedGram B s - (1 - (ε / 2) • (1 : Matrix (Fin r) (Fin r) ℝ))) +
            (ε / 2) • (1 : Matrix (Fin r) (Fin r) ℝ) =
            weightedGram B s - 1 + ε • (1 : Matrix (Fin r) (Fin r) ℝ) := by
          ext a b
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        rwa [heq] at hsum
      have hhi' : (ε • (1 : Matrix (Fin r) (Fin r) ℝ) - (weightedGram B s - 1)).PosSemidef := by
        rw [hBtB] at hhi
        have heq : ((1 + ε / 2) • (1 : Matrix (Fin r) (Fin r) ℝ) +
            (ε / 2) • (1 : Matrix (Fin r) (Fin r) ℝ)) - weightedGram B s =
            ε • (1 : Matrix (Fin r) (Fin r) ℝ) - (weightedGram B s - 1) := by
          ext a b; simp [add_smul]; ring
        rwa [heq] at hhi
      have hdiff : (Mᵀ * weightedGram B s * M).trace - (Mᵀ * M).trace =
          (Mᵀ * (weightedGram B s - 1) * M).trace := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.trace_sub]
      rw [hdiff]
      exact abs_trace_transpose_mul_mul_le hlo' hhi' M
  · -- Case 2: `2 * k < A.rank` — full CEMMP (2015) Lemma 11 spectral + tail-norm sparsifier.
    push Not at hrank
    have hr_le_min : A.rank ≤ min n d :=
      Nat.le_min.mpr ⟨Matrix.rank_le_height A, Matrix.rank_le_width A⟩
    have h2k_lt_min : 2 * k < min n d := lt_of_lt_of_le hrank hr_le_min
    have hk_lt_min : k < min n d := by omega
    let tailK : ℝ := ∑ j : Fin (min n d), if k ≤ (j : ℕ) then (σ j) ^ 2 else 0
    have hσk_pos : 0 < σ ⟨k, hk_lt_min⟩ :=
      (Matrix.OrderedSVD.singVal_pos_iff_lt_rank A ⟨k, hk_lt_min⟩).mpr (show k < A.rank by omega)
    have htailK_pos : 0 < tailK := by
      have hterm : 0 < (if k ≤ ((⟨k, hk_lt_min⟩ : Fin (min n d)) : ℕ) then
          (σ ⟨k, hk_lt_min⟩) ^ 2 else 0) := by
        simp [sq_pos_of_pos hσk_pos]
      exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun j : Fin (min n d) ↦
        if k ≤ (j : ℕ) then (σ j) ^ 2 else 0) (fun j _ ↦ by
        split_ifs <;> positivity) (Finset.mem_univ (⟨k, hk_lt_min⟩ : Fin (min n d))))
    let μ : ℝ := tailK / (k : ℝ)
    have hμ_pos : 0 < μ := div_pos htailK_pos (by positivity)
    have hsqμ : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ_pos.le
    have hσ_tail_le : ∀ j : Fin (min n d), 2 * k ≤ (j : ℕ) → (σ j) ^ 2 ≤ μ := by
      intro j hj
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < k)]
      let I : Finset (Fin (min n d)) := Finset.univ.filter fun l ↦ k ≤ (l : ℕ) ∧ (l : ℕ) < 2 * k
      have hI_card : I.card = k := by
        have hbij : I = (Finset.Ico k (2 * k)).attach.image fun x ↦
            ⟨x.1, lt_of_lt_of_le (Finset.mem_Ico.mp x.2).2 h2k_lt_min.le⟩ := by
          ext l
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico, Fin.ext_iff]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨l.1, ⟨h1, h2⟩, rfl⟩
          · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
        rw [hbij, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Nat.card_Ico]; omega
        · intro a b h; exact Subtype.ext (by simpa [Fin.ext_iff] using h)
      have hle_sum : (σ j) ^ 2 * (k : ℝ) ≤ ∑ l ∈ I, (σ l) ^ 2 := by
        rw [← hI_card, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun l hl ↦ ?_
        have hl2 : (l : ℕ) < 2 * k := (Finset.mem_filter.mp hl).2.2
        have hlj : l ≤ j := Fin.le_iff_val_le_val.mpr (by omega)
        have hanti : σ j ≤ σ l := hσ_anti hlj
        exact sq_le_sq.mpr (by rw [abs_of_nonneg (hσ_nn j), abs_of_nonneg (hσ_nn l)]; exact hanti)
      have hsub_tail : ∑ l ∈ I, (σ l) ^ 2 ≤ tailK := by
        dsimp only [tailK]
        calc ∑ l ∈ I, (σ l) ^ 2
            = ∑ l ∈ I, (if k ≤ (l : ℕ) then (σ l) ^ 2 else 0) :=
              Finset.sum_congr rfl fun l hl ↦ by simp [(Finset.mem_filter.mp hl).2.1]
          _ ≤ ∑ l : Fin (min n d), (if k ≤ (l : ℕ) then (σ l) ^ 2 else 0) :=
              Finset.sum_le_univ_sum_of_nonneg fun l ↦ by split_ifs <;> positivity
      linarith
    -- Construct augmented matrix `B̃ : Matrix (Fin n) (Fin d ⊕ Unit) ℝ`.
    let B0 : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun i j ↦
      if h : (j : ℕ) < min n d then
        if (j : ℕ) < 2 * k then Um i ⟨j, lt_of_lt_of_le h (Nat.min_le_left n d)⟩
        else (σ ⟨j, h⟩ / Real.sqrt μ) * Um i ⟨j, lt_of_lt_of_le h (Nat.min_le_left n d)⟩
      else 0
    let beta : Fin n → ℝ := fun i ↦
      Real.sqrt (∑ j : Fin (min n d), if 2 * k ≤ (j : ℕ) then
        (σ j / Real.sqrt μ * Um i ⟨j, lt_of_lt_of_le j.isLt (Nat.min_le_left n d)⟩) ^ 2 else 0)
    let Btilde : Matrix (Fin n) (Fin d ⊕ Unit) ℝ := Matrix.of fun i c ↦
      match c with
      | Sum.inl j => B0 i j
      | Sum.inr () => beta i
    -- Compute `M0 = B0ᵀ * B0` (diagonal with entries in `[0, 1]`).
    let m0diag : Fin d → ℝ := fun j ↦
      if h : (j : ℕ) < min n d then
        if (j : ℕ) < 2 * k then 1 else (σ ⟨j, h⟩) ^ 2 / μ
      else 0
    have hM0_eq : B0ᵀ * B0 = Matrix.diagonal m0diag := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
      by_cases ha : (a : ℕ) < min n d
      · by_cases hb : (b : ℕ) < min n d
        · let an : Fin n := ⟨a, lt_of_lt_of_le ha (Nat.min_le_left n d)⟩
          let bn : Fin n := ⟨b, lt_of_lt_of_le hb (Nat.min_le_left n d)⟩
          have horth : ∑ i : Fin n, Um i an * Um i bn = if a = b then 1 else 0 := by
            have h := congrFun (congrFun hU_orth an) bn
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, an, bn,
              Fin.ext_iff] at h ⊢
            exact h
          by_cases ha2 : (a : ℕ) < 2 * k <;> by_cases hb2 : (b : ℕ) < 2 * k
          · simp only [B0, Matrix.of_apply, ha, hb, ha2, hb2, ↓reduceDIte, ↓reduceIte, m0diag]
            exact horth
          · have hab : a ≠ b := fun h ↦ hb2 (h ▸ ha2)
            simp only [B0, Matrix.of_apply, ha, hb, ha2, hb2, ↓reduceDIte, ↓reduceIte, hab]
            calc ∑ i : Fin n, Um i an * (σ ⟨b, hb⟩ / Real.sqrt μ * Um i bn)
                = (σ ⟨b, hb⟩ / Real.sqrt μ) * ∑ i : Fin n, Um i an * Um i bn := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
              _ = 0 := by simp [horth, hab]
          · have hab : a ≠ b := fun h ↦ ha2 (h.symm ▸ hb2)
            simp only [B0, Matrix.of_apply, ha, hb, ha2, hb2, ↓reduceDIte, ↓reduceIte, hab]
            calc ∑ i : Fin n, (σ ⟨a, ha⟩ / Real.sqrt μ * Um i an) * Um i bn
                = (σ ⟨a, ha⟩ / Real.sqrt μ) * ∑ i : Fin n, Um i an * Um i bn := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
              _ = 0 := by simp [horth, hab]
          · simp only [B0, Matrix.of_apply, ha, hb, ha2, hb2, ↓reduceDIte, ↓reduceIte, m0diag]
            calc ∑ i : Fin n, (σ ⟨a, ha⟩ / Real.sqrt μ * Um i an) *
                    (σ ⟨b, hb⟩ / Real.sqrt μ * Um i bn)
                = (σ ⟨a, ha⟩ / Real.sqrt μ) * (σ ⟨b, hb⟩ / Real.sqrt μ) *
                    ∑ i : Fin n, Um i an * Um i bn := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
              _ = if a = b then (σ ⟨a, ha⟩) ^ 2 / μ else 0 := by
                  rw [horth]
                  split_ifs with hab
                  · subst hab; rw [mul_one, div_mul_div_comm, ← sq, hsqμ]
                  · simp
        · have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
          have hbn : ¬ (b : ℕ) < n := by omega
          simp [B0, hbn, hab]
      · have han : ¬ (a : ℕ) < n := by omega
        simp [B0, han, m0diag]
    have htail2k_le : ∑ j : Fin (min n d), (if 2 * k ≤ (j : ℕ) then (σ j) ^ 2 else 0) ≤ tailK := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs <;> first | exact le_refl _ | positivity | omega
    have hbeta_sq_sum : ∑ i : Fin n, (beta i) ^ 2 =
        (∑ j : Fin (min n d), if 2 * k ≤ (j : ℕ) then (σ j) ^ 2 else 0) / μ := by
      have hsq_beta : ∀ i : Fin n, (beta i) ^ 2 =
          ∑ j : Fin (min n d), if 2 * k ≤ (j : ℕ) then
            (σ j / Real.sqrt μ * Um i ⟨j, lt_of_lt_of_le j.isLt (Nat.min_le_left n d)⟩) ^ 2
          else 0 := fun i ↦ Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity)
      simp_rw [hsq_beta]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · let jn : Fin n := ⟨j, lt_of_lt_of_le j.isLt (Nat.min_le_left n d)⟩
        have hcol1 : ∑ i : Fin n, (Um i jn) ^ 2 = 1 := by
          have h := congrFun (congrFun hU_orth jn) jn
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] at h ⊢
          exact h
        calc ∑ i : Fin n, (σ j / Real.sqrt μ * Um i jn) ^ 2
            = ((σ j) ^ 2 / μ) * ∑ i : Fin n, (Um i jn) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [mul_pow, div_pow, Real.sq_sqrt hμ_pos.le]
          _ = (σ j) ^ 2 / μ := by rw [hcol1, mul_one]
      · simp
    have htr_Btilde : (Btildeᵀ * Btilde).trace ≤ 4 * (k : ℝ) := by
      have htr_split : (Btildeᵀ * Btilde).trace = (B0ᵀ * B0).trace + ∑ i : Fin n, (beta i) ^ 2 := by
        simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, Finset.univ_unique,
          Finset.sum_singleton, Matrix.mul_apply, Matrix.transpose_apply, Btilde, Matrix.of_apply,
          sq]
      rw [htr_split, hM0_eq, Matrix.trace_diagonal, hbeta_sq_sum]
      have hm0_sum : ∑ j : Fin d, m0diag j =
          2 * (k : ℝ) + (∑ j : Fin (min n d), if 2 * k ≤ (j : ℕ) then (σ j) ^ 2 else 0) / μ := by
        have h1 : ∑ j : Fin d, m0diag j =
            ∑ j : Fin (min n d), if (j : ℕ) < 2 * k then (1 : ℝ) else (σ j) ^ 2 / μ := by
          have hsub : ∑ j : Fin d, m0diag j =
              ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < min n d), m0diag j := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs with h
            · rfl
            · have hjn : ¬ (j : ℕ) < n := by omega
              simp [m0diag, hjn]
          rw [hsub]
          refine (Finset.sum_nbij (fun j : Fin (min n d) ↦
            (⟨j.1, lt_of_lt_of_le j.isLt (Nat.min_le_right n d)⟩ : Fin d)) ?_ ?_ ?_ ?_).symm
          · intro j _
            have hjn : (j : ℕ) < n := lt_of_lt_of_le j.isLt (Nat.min_le_left n d)
            simp [hjn]
          · intro a _ b _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
          · intro j hj
            have hjm : (j : ℕ) < min n d := (Finset.mem_filter.mp hj).2
            exact ⟨⟨j.1, hjm⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro j _
            have hjn : (j : ℕ) < n := lt_of_lt_of_le j.isLt (Nat.min_le_left n d)
            simp [m0diag, hjn]
        rw [h1]
        have hsplit : ∀ j : Fin (min n d),
            (if (j : ℕ) < 2 * k then (1 : ℝ) else (σ j) ^ 2 / μ) =
              (if (j : ℕ) < 2 * k then (1 : ℝ) else 0) +
              (if 2 * k ≤ (j : ℕ) then (σ j) ^ 2 / μ else 0) := fun j ↦ by
          by_cases h : (j : ℕ) < 2 * k
          · have h2 : ¬ 2 * k ≤ (j : ℕ) := by omega
            simp [h, h2]
          · have h2 : 2 * k ≤ (j : ℕ) := by omega
            simp [h, h2]
        simp_rw [hsplit, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_boole]
          have hcard : (Finset.univ.filter fun j : Fin (min n d) ↦ (j : ℕ) < 2 * k).card =
              2 * k := by
            have hbij : (Finset.univ.filter fun j : Fin (min n d) ↦ (j : ℕ) < 2 * k) =
                (Finset.range (2 * k)).attach.image fun x ↦
                  ⟨x.1, lt_trans (Finset.mem_range.mp x.2) h2k_lt_min⟩ := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range, Fin.ext_iff]
              exact ⟨fun h ↦ ⟨j.1, h, rfl⟩, fun ⟨x, hx, heq⟩ ↦ heq ▸ hx⟩
            rw [hbij, Finset.card_image_of_injective]
            · rw [Finset.card_attach, Finset.card_range]
            · intro a b h; exact Subtype.ext (by simpa [Fin.ext_iff] using h)
          rw [hcard]; push_cast; ring
        · rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      rw [hm0_sum]
      have hdiv_le : (∑ j : Fin (min n d), if 2 * k ≤ (j : ℕ) then (σ j) ^ 2 else 0) / μ ≤ k := by
        rw [div_le_iff₀ hμ_pos]
        have hkμ : (k : ℝ) * μ = tailK := by
          dsimp only [μ]; field_simp [(by positivity : (k : ℝ) ≠ 0)]
        linarith
      linarith
    -- Run BSS on `Btilde` with `τ = 4 k` and `η = ε / 10`.
    let η : ℝ := ε / 10
    have hη0 : 0 < η := by dsimp only [η]; linarith
    have hη1 : η ≤ 1 / 2 := by dsimp only [η]; linarith
    obtain ⟨s, hs_nn, hs_card, hlo_all, hhi_all⟩ :=
      bss_spectral_sparsifier Btilde (by positivity : (0 : ℝ) < 4 * k) hη0 hη1 htr_Btilde
    refine ⟨s, hs_nn, hs_card.trans (Nat.ceil_mono ?_), ?_⟩
    · have heq : 8 * (4 * (k : ℝ)) / η ^ 2 = 3200 * (k : ℝ) / ε ^ 2 := by
        dsimp only [η]; field_simp [hε0.ne']; ring
      rw [heq]
    · -- Extract block `(1, 1)` error `E = Z0 - M0` and block `(2, 2)` scalar tail error.
      let M0 : Matrix (Fin d) (Fin d) ℝ := B0ᵀ * B0
      let Z0 : Matrix (Fin d) (Fin d) ℝ := weightedGram B0 s
      let E : Matrix (Fin d) (Fin d) ℝ := Z0 - M0
      have hB11 : (Btildeᵀ * Btilde).toBlocks₁₁ = M0 := by
        ext a b; simp [Matrix.toBlocks₁₁, Btilde, M0, Matrix.mul_apply]
      have hZ11 : (weightedGram Btilde s).toBlocks₁₁ = Z0 := by
        ext a b; simp [Matrix.toBlocks₁₁, Btilde, Z0, weightedGram_apply]
      have hE_herm : E.IsHermitian := by
        have hM0h : M0.IsHermitian := by
          simpa [M0, Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.isHermitian_conjTranspose_mul_self B0
        have hZ0h : Z0.IsHermitian := by
          ext a b
          simp [Z0, Matrix.conjTranspose_apply, weightedGram_apply, mul_comm]
        exact hZ0h.sub hM0h
      have hE_lo : (E + (2 * η) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
        have h1 := hlo_all.toBlocks₁₁
        have hpad : (η • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
          Matrix.PosSemidef.one.smul hη0.le
        have hsum := h1.add hpad
        have heq : (weightedGram Btilde s - (Btildeᵀ * Btilde - η • 1)).toBlocks₁₁ +
            η • (1 : Matrix (Fin d) (Fin d) ℝ) =
            E + (2 * η) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
          ext a b
          have h11 := congrFun (congrFun hB11 a) b
          have h22 := congrFun (congrFun hZ11 a) b
          simp only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
            Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Sum.inl.injEq, E] at h11 h22 ⊢
          rw [h11, h22]; ring
        rwa [heq] at hsum
      have hE_hi : ((2 * η) • (1 : Matrix (Fin d) (Fin d) ℝ) - E).PosSemidef := by
        have h1 := hhi_all.toBlocks₁₁
        have h1m0 : (1 - M0).PosSemidef := by
          dsimp only [M0]
          rw [hM0_eq]
          have hdiag : (1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.diagonal m0diag =
              Matrix.diagonal (fun j ↦ 1 - m0diag j) := by
            ext a b; by_cases hab : a = b <;> simp [hab]
          rw [hdiag]
          refine Matrix.PosSemidef.diagonal fun j ↦ ?_
          simp only [Pi.zero_apply, m0diag]
          split_ifs with h1' h2'
          · linarith
          · have hle := hσ_tail_le ⟨j, h1'⟩ (show 2 * k ≤ (j : ℕ) by omega)
            have : (σ ⟨j, h1'⟩) ^ 2 / μ ≤ 1 := (div_le_one hμ_pos).mpr hle
            linarith
          · linarith
        have hsum := h1.add (h1m0.smul hη0.le)
        have heq : (((1 + η) • (Btildeᵀ * Btilde) + η • 1) - weightedGram Btilde s).toBlocks₁₁ +
            η • (1 - M0) = (2 * η) • (1 : Matrix (Fin d) (Fin d) ℝ) - E := by
          ext a b
          have h11 := congrFun (congrFun hB11 a) b
          have h22 := congrFun (congrFun hZ11 a) b
          simp only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
            Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Sum.inl.injEq, E] at h11 h22 ⊢
          rw [h11, h22]; ring
        rwa [heq] at hsum
      -- Block `(2, 2)` scalar bound: `|∑ i, s i * beta i ^ 2 - ∑ i, beta i ^ 2| ≤ 2 η k`.
      have htail_err : |(∑ i : Fin n, s i * (beta i) ^ 2) - ∑ i : Fin n, (beta i) ^ 2| ≤
          2 * η * (k : ℝ) := by
        have hlo22 := hlo_all.toBlocks₂₂.dotProduct_mulVec_nonneg (fun _ ↦ (1 : ℝ))
        have hhi22 := hhi_all.toBlocks₂₂.dotProduct_mulVec_nonneg (fun _ ↦ (1 : ℝ))
        have hM22 : (Btildeᵀ * Btilde) (Sum.inr ()) (Sum.inr ()) = ∑ i : Fin n, (beta i) ^ 2 := by
          simp [Matrix.mul_apply, Btilde, sq]
        have hZ22 : weightedGram Btilde s (Sum.inr ()) (Sum.inr ()) =
            ∑ i : Fin n, s i * (beta i) ^ 2 := by
          simp [weightedGram_apply, Btilde, sq]
        simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.univ_unique,
          Finset.sum_singleton, one_mul, mul_one, Matrix.toBlocks₂₂, Matrix.of_apply,
          Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
          hM22, hZ22] at hlo22 hhi22
        have hM22_le : ∑ i : Fin n, (beta i) ^ 2 ≤ (k : ℝ) := by
          rw [hbeta_sq_sum, div_le_iff₀ hμ_pos]
          have hkμ : (k : ℝ) * μ = tailK := by
            dsimp only [μ]; field_simp [(by positivity : (k : ℝ) ≠ 0)]
          linarith
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      -- Now prove the projection-cost bound for any symmetric idempotent `Q`.
      intro Q hQt hQ2 hrankS htrS
      let PQ : Matrix (Fin d) (Fin d) ℝ := Vmᵀ * Q * Vm
      let PS : Matrix (Fin d) (Fin d) ℝ := Vmᵀ * (1 - Q) * Vm
      have hPQ_t : PQᵀ = PQ := by
        simp [PQ, Matrix.transpose_mul, hQt, Matrix.mul_assoc]
      have hPS_t : PSᵀ = PS := by
        simp [PS, Matrix.transpose_mul, hQt, Matrix.mul_assoc]
      have hPQ2 : PQ * PQ = PQ := by
        calc (Vmᵀ * Q * Vm) * (Vmᵀ * Q * Vm)
            = Vmᵀ * Q * (Vm * Vmᵀ) * Q * Vm := by simp only [Matrix.mul_assoc]
          _ = Vmᵀ * (Q * Q) * Vm := by rw [hV_orth_r, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = PQ := by rw [hQ2]
      have hPS_add_PQ : PS + PQ = 1 := by
        dsimp only [PS, PQ]
        rw [← Matrix.add_mul, ← Matrix.mul_add, sub_add_cancel, Matrix.mul_one, hV_orth_l]
      have hPS_rank : PS.rank ≤ k :=
        (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hrankS)
      have hPS_tr : PS.trace ≤ (k : ℝ) := by
        dsimp only [PS]
        rw [Matrix.trace_mul_cycle, hV_orth_r, Matrix.one_mul]
        exact htrS
      -- Diagonal scaling `D = D1 + D2` with `B0 * D = A * Vm`.
      let d1f : Fin d → ℝ := fun j ↦
        if h : (j : ℕ) < min n d then if (j : ℕ) < 2 * k then σ ⟨j, h⟩ else 0 else 0
      let d2f : Fin d → ℝ := fun j ↦ if 2 * k ≤ (j : ℕ) then Real.sqrt μ else 0
      let D1 : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal d1f
      let D2 : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal d2f
      let D : Matrix (Fin d) (Fin d) ℝ := D1 + D2
      let Pi2 : Matrix (Fin d) (Fin d) ℝ :=
        Matrix.diagonal fun j ↦ if 2 * k ≤ (j : ℕ) then (1 : ℝ) else 0
      have hD2_eq : D2 = Real.sqrt μ • Pi2 := by
        ext a b; by_cases hab : a = b <;> simp [D2, Pi2, d2f, hab]
      have hB0D : B0 * D = A * Vm := by
        ext i j
        have hD_diag : D = Matrix.diagonal (fun l ↦ d1f l + d2f l) := by
          ext a b; by_cases hab : a = b <;> simp [D, D1, D2, hab]
        rw [hD_diag, Matrix.mul_diagonal, hAV_entry i j]
        dsimp only [B0, Matrix.of_apply, d1f, d2f]
        by_cases hjm : (j : ℕ) < min n d
        · by_cases hj2 : (j : ℕ) < 2 * k
          · have hnot : ¬ 2 * k ≤ (j : ℕ) := by omega
            simp [hjm, hj2, hnot]
          · have hge : 2 * k ≤ (j : ℕ) := by omega
            simp only [hjm, hj2, hge, ↓reduceDIte, ↓reduceIte, zero_add]
            have hsqrt_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
            field_simp [hsqrt_ne]
        · simp [hjm]
      have htrA_eq : ((A * Q)ᵀ * (A * Q)).trace = (PQ * D * M0 * D * PQ).trace := by
        have h1 : A * Q = B0 * D * PQ * Vmᵀ := by
          rw [hB0D]
          dsimp only [PQ]
          calc A * Q = A * (Vm * Vmᵀ) * Q * (Vm * Vmᵀ) := by
                rw [hV_orth_r, Matrix.mul_one, Matrix.mul_one]
            _ = A * Vm * (Vmᵀ * Q * Vm) * Vmᵀ := by simp only [Matrix.mul_assoc]
        rw [h1]
        have hDt : Dᵀ = D := by simp [D, D1, D2]
        have hprod : (B0 * D * PQ * Vmᵀ)ᵀ * (B0 * D * PQ * Vmᵀ) =
            Vm * (PQ * D * M0 * D * PQ) * Vmᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hPQ_t, hDt, M0,
            Matrix.mul_assoc]
        rw [hprod, Matrix.trace_mul_cycle, hV_orth_l, Matrix.one_mul]
      have htrC_eq : ((Matrix.diagonal (fun i ↦ Real.sqrt (s i)) * A * Q)ᵀ *
          (Matrix.diagonal (fun i ↦ Real.sqrt (s i)) * A * Q)).trace =
          (PQ * D * Z0 * D * PQ).trace := by
        have h1 : Matrix.diagonal (fun i ↦ Real.sqrt (s i)) * A * Q =
            (Matrix.diagonal (fun i ↦ Real.sqrt (s i)) * B0) * D * PQ * Vmᵀ := by
          have hAQ : A * Q = B0 * D * PQ * Vmᵀ := by
            rw [hB0D]
            dsimp only [PQ]
            calc A * Q = A * (Vm * Vmᵀ) * Q * (Vm * Vmᵀ) := by
                  rw [hV_orth_r, Matrix.mul_one, Matrix.mul_one]
              _ = A * Vm * (Vmᵀ * Q * Vm) * Vmᵀ := by simp only [Matrix.mul_assoc]
          rw [Matrix.mul_assoc, hAQ]
          simp only [Matrix.mul_assoc]
        rw [h1]
        have hDt : Dᵀ = D := by simp [D, D1, D2]
        have hprod : ((Matrix.diagonal (fun i ↦ Real.sqrt (s i)) * B0) * D * PQ * Vmᵀ)ᵀ *
            ((Matrix.diagonal (fun i ↦ Real.sqrt (s i)) * B0) * D * PQ * Vmᵀ) =
            Vm * (PQ * D * Z0 * D * PQ) * Vmᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hPQ_t, hDt,
            Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (Matrix.diagonal _)ᵀ (Matrix.diagonal _), hdiag_sq s hs_nn]
          simp only [Z0, weightedGram_eq_transpose_mul_diagonal_mul, Matrix.mul_assoc]
        rw [hprod, Matrix.trace_mul_cycle, hV_orth_l, Matrix.one_mul]
      -- Eckart–Young lower bound: `tailK = k * μ ≤ ‖A * Q‖_F²`.
      have hEY : tailK ≤ ((A * Q)ᵀ * (A * Q)).trace := by
        have hsub : A - A * (1 - Q) = A * Q := by
          rw [Matrix.mul_sub, Matrix.mul_one, sub_sub_cancel]
        have hrk : (A * (1 - Q)).rank ≤ k := (Matrix.rank_mul_le_right A (1 - Q)).trans hrankS
        have h := Matrix.OrderedSVD.tail_sum_sq_singVal_le_frobenius_norm_sub_sq_of_rank_le
          A (A * (1 - Q)) hrk
        rw [hsub, frobenius_norm_sq_eq_trace] at h
        exact h
      -- Head cost bound: `tr(PQ * D1² * PQ) ≤ ‖A * Q‖_F²`.
      have hhead_le : (PQ * D1 * D1 * PQ).trace ≤ ((A * Q)ᵀ * (A * Q)).trace := by
        rw [htrA_eq]
        have hD1M0 : D1 * M0 * D1 = D1 * D1 := by
          dsimp only [M0]
          rw [hM0_eq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
            Matrix.diagonal_mul_diagonal]
          congr 1; ext j
          dsimp only [d1f, m0diag]
          split_ifs <;> ring
        have hDM0D : D * M0 * D = D1 * M0 * D1 + D2 * M0 * D2 := by
          have h12 : D1 * M0 * D2 = 0 := by
            dsimp only [M0]
            rw [hM0_eq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            ext a b; by_cases hab : a = b
            · subst hab; simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, d1f, d2f]
              split_ifs <;> first | (exfalso; omega) | ring
            · simp [hab]
          have h21 : D2 * M0 * D1 = 0 := by
            dsimp only [M0]
            rw [hM0_eq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            ext a b; by_cases hab : a = b
            · subst hab; simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, d1f, d2f]
              split_ifs <;> first | (exfalso; omega) | ring
            · simp [hab]
          dsimp only [D]
          simp only [Matrix.add_mul, Matrix.mul_add, h12, h21, add_zero, zero_add]
        have hD2M0_psd : (D2 * M0 * D2).PosSemidef := by
          have hM0_psd : M0.PosSemidef := by
            simpa [M0, Matrix.conjTranspose_eq_transpose_of_trivial] using
              Matrix.posSemidef_conjTranspose_mul_self B0
          have h := hM0_psd.conjTranspose_mul_mul_same D2
          simpa [D2, Matrix.conjTranspose_eq_transpose_of_trivial] using h
        have hle := trace_posSemidef_mul_le (M := PQ) (A := D1 * M0 * D1) (B := D * M0 * D) (by
          rw [hDM0D, add_sub_cancel_left]; exact hD2M0_psd)
        rw [hPQ_t] at hle
        simpa [hD1M0, Matrix.mul_assoc] using hle
      -- Split `tr(PQ * D * E * D * PQ) = T1 + T2 + 2 * T3` and apply helper.
      have hdiff_split : ((Matrix.diagonal (fun i ↦ Real.sqrt (s i)) * A * Q)ᵀ *
          (Matrix.diagonal (fun i ↦ Real.sqrt (s i)) * A * Q)).trace -
          ((A * Q)ᵀ * (A * Q)).trace =
          (PQ * D1 * E * D1 * PQ).trace + (PQ * D2 * E * D2 * PQ).trace +
            2 * (PQ * D1 * E * D2 * PQ).trace := by
        rw [htrC_eq, htrA_eq]
        have hsub : (PQ * D * Z0 * D * PQ).trace - (PQ * D * M0 * D * PQ).trace =
            (PQ * D * E * D * PQ).trace := by
          rw [← Matrix.trace_sub]
          congr 1
          dsimp only [E]
          simp only [Matrix.mul_sub, Matrix.sub_mul]
        rw [hsub]
        have hexp : PQ * D * E * D * PQ =
            PQ * D1 * E * D1 * PQ + PQ * D1 * E * D2 * PQ +
            PQ * D2 * E * D1 * PQ + PQ * D2 * E * D2 * PQ := by
          dsimp only [D]
          simp only [Matrix.mul_add, Matrix.add_mul]
          abel
        have hsym3 : (PQ * D2 * E * D1 * PQ).trace = (PQ * D1 * E * D2 * PQ).trace := by
          have hEt : Eᵀ = E := by
            simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hE_herm.eq
          rw [← Matrix.trace_transpose]
          simp only [Matrix.transpose_mul, hPQ_t, hEt, D1, D2, Matrix.diagonal_transpose,
            Matrix.mul_assoc]
        rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, hsym3]
        ring
      have hPS2 : PS * PS = PS := by
        have h1Q : (1 - Q) * (1 - Q) = 1 - Q := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hQ2]; abel
        calc (Vmᵀ * (1 - Q) * Vm) * (Vmᵀ * (1 - Q) * Vm)
            = Vmᵀ * (1 - Q) * (Vm * Vmᵀ) * (1 - Q) * Vm := by simp only [Matrix.mul_assoc]
          _ = Vmᵀ * ((1 - Q) * (1 - Q)) * Vm := by
            rw [hV_orth_r, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = PS := by rw [h1Q]
      have hPi2E_tr : |(Pi2 * E * Pi2).trace| ≤ 2 * η * (k : ℝ) := by
        have htr_diag : ∀ X : Matrix (Fin d) (Fin d) ℝ,
            (Pi2 * X * Pi2).trace = ∑ j : Fin d, if 2 * k ≤ (j : ℕ) then X j j else 0 :=
              fun X ↦ by
          simp only [Matrix.trace, Matrix.diag_apply, Pi2, Matrix.diagonal_mul,
            Matrix.mul_diagonal]
          refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
        have hsq_beta : ∀ i : Fin n, (beta i) ^ 2 =
            ∑ j : Fin d, if 2 * k ≤ (j : ℕ) then (B0 i j) ^ 2 else 0 := by
          intro i
          rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity)]
          have hfilt : ∑ j : Fin d, (if 2 * k ≤ (j : ℕ) then (B0 i j) ^ 2 else 0) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < min n d),
                if 2 * k ≤ (j : ℕ) then (B0 i j) ^ 2 else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs with h1' h2'
            · rfl
            · have hjn : ¬ (j : ℕ) < n := by omega
              simp [B0, hjn]
            · rfl
            · rfl
          rw [hfilt]
          refine Finset.sum_nbij (fun j : Fin (min n d) ↦
            (⟨j.1, lt_of_lt_of_le j.isLt (Nat.min_le_right n d)⟩ : Fin d)) ?_ ?_ ?_ ?_
          · intro j _
            have hjn : (j : ℕ) < n := lt_of_lt_of_le j.isLt (Nat.min_le_left n d)
            simp [hjn]
          · intro a _ b _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
          · intro j hj
            have hjm : (j : ℕ) < min n d := (Finset.mem_filter.mp hj).2
            exact ⟨⟨j.1, hjm⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro j _
            split_ifs with hj2
            · have hnot : ¬ (j : ℕ) < 2 * k := by omega
              have hjn : (j : ℕ) < n := lt_of_lt_of_le j.isLt (Nat.min_le_left n d)
              simp [B0, hjn, hnot]
            · rfl
        have hZ_tail : ∑ j : Fin d, (if 2 * k ≤ (j : ℕ) then Z0 j j else 0) =
            ∑ i : Fin n, s i * (beta i) ^ 2 := by
          simp_rw [hsq_beta, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with hj
          · simp [Z0, weightedGram_apply, sq]
          · simp
        have hM_tail : ∑ j : Fin d, (if 2 * k ≤ (j : ℕ) then M0 j j else 0) =
            ∑ i : Fin n, (beta i) ^ 2 := by
          simp_rw [hsq_beta]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with hj
          · simp [M0, Matrix.mul_apply, sq]
          · simp
        have htr_eq : (Pi2 * E * Pi2).trace =
            (∑ i : Fin n, s i * (beta i) ^ 2) - ∑ i : Fin n, (beta i) ^ 2 := by
          rw [htr_diag E, ← hZ_tail, ← hM_tail, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [E]
        rw [htr_eq]
        exact htail_err
      have hAQ_nn : 0 ≤ ((A * Q)ᵀ * (A * Q)).trace := by
        rw [trace_transpose_mul_self_eq_sum_sq]
        exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      have hkμ : (k : ℝ) * μ = tailK := by
        dsimp only [μ]; field_simp [(by positivity : (k : ℝ) ≠ 0)]
      have hPi2_sq : Pi2 * Pi2 = Pi2 := by
        rw [Matrix.diagonal_mul_diagonal]; congr 1; ext j; split_ifs <;> ring
      have h1Pi2 : ((1 : Matrix (Fin d) (Fin d) ℝ) - Pi2).PosSemidef := by
        have hd : (1 : Matrix (Fin d) (Fin d) ℝ) - Pi2 =
            Matrix.diagonal fun j : Fin d ↦ if 2 * k ≤ (j : ℕ) then (0 : ℝ) else 1 := by
          ext a b; by_cases hab : a = b
          · subst hab; simp only [Matrix.sub_apply, Matrix.one_apply_eq, Pi2,
              Matrix.diagonal_apply_eq]; split_ifs <;> norm_num
          · simp [Pi2, hab]
        rw [hd]
        refine Matrix.PosSemidef.diagonal fun j ↦ ?_
        simp only [Pi.zero_apply]
        split_ifs <;> norm_num
      have hPi2_D1 : Pi2 * D1 = 0 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext a b; by_cases hab : a = b
        · subst hab; simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, d1f]
          split_ifs <;> first | (exfalso; omega) | ring
        · simp [hab]
      have hbound := matrix_cnw_case2_error_bound hη0 hμ_pos hEY hAQ_nn hkμ hE_herm hE_lo hE_hi
        hPQ_t hPQ2 hPS_t hPS2 hPS_add_PQ hPS_rank hPS_tr (Matrix.diagonal_transpose d1f)
        (Matrix.diagonal_transpose _) hPi2_sq h1Pi2 hPi2_D1 hhead_le hPi2E_tr
      have h10η : 10 * η = ε := by dsimp only [η]; ring
      rw [hdiff_split, hD2_eq]
      simpa only [h10η] using hbound

/-! ### Repaired `Lemma \ref{cnw2}` (CEMMP 2015 Lemma 11) for Weighted Point Sets -/

/-- **Lemma `\ref{cnw2}` (repaired; Lemma 11 of `[cohen2015dimensionality]`, `main.tex:833-835`)**:
for any finite weighted point set `(P, w)` in `ℝ^d` with nonnegative weights `w`, any integer
`k ≥ 1`, and any `ε ∈ (0, 1]`, there exists a weighted subset `(C, u)` with `C ⊆ P`, nonnegative
weights `u`, `|C| ≤ ⌈3200 k / ε²⌉`, and `IsSingleSubspaceCoreset P w C u k ε`. -/
theorem lemma_cnw2_repaired {d k : ℕ} (hk : 1 ≤ k)
    (P : Finset (Euc d)) {w : Euc d → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (C : Finset (Euc d)) (u : Euc d → ℝ),
      C ⊆ P ∧ (∀ p ∈ C, 0 ≤ u p) ∧
      C.card ≤ Nat.ceil (3200 * (k : ℝ) / ε ^ 2) ∧
      IsSingleSubspaceCoreset P w C u k ε := by
  classical
  let e : Fin P.card ≃ P := P.equivFin.symm
  let A : Matrix (Fin P.card) (Fin d) ℝ :=
    Matrix.of fun i j ↦ Real.sqrt (w (e i).1) * (e i).1 j
  obtain ⟨s, hs_nn, hs_card, hspec⟩ := matrix_cnw_sparsifier hk A hε0 hε1
  let u : Euc d → ℝ := fun p ↦ if hp : p ∈ P then s (e.symm ⟨p, hp⟩) * w p else 0
  let C : Finset (Euc d) := P.filter fun p ↦ if hp : p ∈ P then s (e.symm ⟨p, hp⟩) ≠ 0 else False
  have hCP : C ⊆ P := Finset.filter_subset _ P
  have hu_nn : ∀ p ∈ C, 0 ≤ u p := fun p hp ↦ by
    have hpP : p ∈ P := hCP hp
    simp only [u, hpP, ↓reduceDIte]
    exact mul_nonneg (hs_nn _) (hw p hpP)
  have hC_card : C.card ≤ Nat.ceil (3200 * (k : ℝ) / ε ^ 2) := by
    have hbij : C.card ≤ (Finset.univ.filter fun i : Fin P.card ↦ s i ≠ 0).card := by
      have himg : C = (Finset.univ.filter fun i : Fin P.card ↦ s i ≠ 0).image fun i ↦ (e i).1 := by
        ext p
        simp only [C, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hpP, hne⟩
          simp only [hpP, ↓reduceDIte] at hne
          exact ⟨e.symm ⟨p, hpP⟩, hne, by simp⟩
        · rintro ⟨i, hi, rfl⟩
          refine ⟨(e i).2, ?_⟩
          simp [(e i).2, hi]
      rw [himg]
      exact Finset.card_image_le
    exact hbij.trans hs_card
  refine ⟨C, u, hCP, hu_nn, hC_card, ?_⟩
  rw [isSingleSubspaceCoreset_iff]
  intro U hU
  let Q : Matrix (Fin d) (Fin d) ℝ := orthProjMatrix Uᗮ
  have hQt : Qᵀ = Q := orthProjMatrix_transpose Uᗮ
  have hQ2 : Q * Q = Q := orthProjMatrix_mul_self Uᗮ
  have h1Q : (1 : Matrix (Fin d) (Fin d) ℝ) - Q = orthProjMatrix U := by
    have := orthProjMatrix_add_orthogonal U
    exact (eq_sub_of_add_eq this).symm
  have hrank : Matrix.rank ((1 : Matrix (Fin d) (Fin d) ℝ) - Q) ≤ k := by
    rw [h1Q, orthProjMatrix_rank, mem_subspaceFamily_iff.mp hU]
  have htr : ((1 : Matrix (Fin d) (Fin d) ℝ) - Q).trace ≤ (k : ℝ) := by
    rw [h1Q]
    have hH : (orthProjMatrix U).IsHermitian := by
      change (orthProjMatrix U)ᴴ = orthProjMatrix U
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, orthProjMatrix_transpose]
    rw [trace_idempotent_hermitian_eq_rank hH (orthProjMatrix_mul_self U), orthProjMatrix_rank,
      mem_subspaceFamily_iff.mp hU]
  have hrow_sq : ∀ (i : Fin P.card),
      ∑ j : Fin d, ((A * Q) i j) ^ 2 = w (e i).1 * sqDistToSubspace (e i).1 U := by
    intro i
    have hQmv : ∀ j : Fin d, (A * Q) i j =
        Real.sqrt (w (e i).1) * (Uᗮ.starProjection (e i).1) j := by
      intro j
      have hmv := congrFun (orthProjMatrix_mulVec Uᗮ (e i).1) j
      simp only [Matrix.mul_apply, A, Matrix.of_apply]
      have hqt_j : ∀ l : Fin d, Q l j = Q j l := fun l ↦ by
        have := congrFun (congrFun hQt l) j
        simpa [Matrix.transpose_apply] using this.symm
      calc ∑ l : Fin d, Real.sqrt (w (e i).1) * (e i).1 l * Q l j
          = Real.sqrt (w (e i).1) * ∑ l : Fin d, Q j l * (e i).1 l := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ by rw [hqt_j l]; ring
        _ = Real.sqrt (w (e i).1) * (Uᗮ.starProjection (e i).1) j :=
            congrArg (Real.sqrt (w (e i).1) * ·) hmv
    simp_rw [hQmv, mul_pow, Real.sq_sqrt (hw (e i).1 (e i).2), ← Finset.mul_sum]
    congr 1
    rw [sqDistToSubspace_eq_norm_sub_sq]
    have horth_eq : (e i).1 - U.starProjection (e i).1 = Uᗮ.starProjection (e i).1 := by
      have h := U.starProjection_add_starProjection_orthogonal (e i).1
      exact sub_eq_of_eq_add' h.symm
    rw [horth_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hcost_sing : ∀ (R : Finset (Euc d)) (v : Euc d → ℝ),
      cost0 R v {U} = ∑ p ∈ R, v p * sqDistToSubspace p U := fun R v ↦ by
    rw [cost0_eq_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [sqDistToSubspaces_nonempty p (Finset.singleton_nonempty U), Finset.inf'_singleton]
  have hcostP : cost0 P w {U} = ((A * Q)ᵀ * (A * Q)).trace := by
    rw [hcost_sing, trace_transpose_mul_self_eq_sum_sq, ← Finset.sum_attach P]
    simp_rw [hrow_sq]
    exact (Finset.sum_equiv e (fun _ ↦ by simp) (fun _ _ ↦ rfl)).symm
  have hcostC : cost0 C u {U} =
      ((Matrix.diagonal (fun i ↦ Real.sqrt (s i)) * A * Q)ᵀ *
        (Matrix.diagonal (fun i ↦ Real.sqrt (s i)) * A * Q)).trace := by
    rw [hcost_sing, trace_transpose_mul_self_eq_sum_sq]
    have hrowC : ∀ i : Fin P.card,
        ∑ j : Fin d, ((Matrix.diagonal (fun i ↦ Real.sqrt (s i)) * A * Q) i j) ^ 2 =
          s i * (w (e i).1 * sqDistToSubspace (e i).1 U) := by
      intro i
      rw [Matrix.mul_assoc]
      simp only [Matrix.diagonal_mul, mul_pow, Real.sq_sqrt (hs_nn i), ← Finset.mul_sum, hrow_sq]
    simp_rw [hrowC]
    have hsumP : ∑ p ∈ C, u p * sqDistToSubspace p U = ∑ p ∈ P, u p * sqDistToSubspace p U := by
      refine Finset.sum_subset hCP fun p hpP hpC ↦ ?_
      have hs0 : s (e.symm ⟨p, hpP⟩) = 0 := by
        simp only [C, Finset.mem_filter, hpP, true_and, ↓reduceDIte, not_not] at hpC
        exact hpC
      simp [u, hpP, hs0]
    rw [hsumP, ← Finset.sum_attach P]
    refine (Finset.sum_equiv e (fun _ ↦ by simp) fun i _ ↦ ?_).symm
    simp only [u, (e i).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
    ring
  rw [hcostP, hcostC, abs_sub_comm]
  exact hspec Q hQt hQ2 hrank htr

/-! ### Coreset composition and `Algorithm \ref{5}` (`main.tex:878-889`) -/

/-- Composition of two `k`-subspace coresets: if `(Q, v)` is an `(ε₁, 𝕊(j))`-coreset for `(P, w)`
and `(C, u)` is an `(ε₂, 𝕊(j))`-coreset for `(Q, v)`, then `(C, u)` is an
`(ε₁ + ε₂ + ε₁ ε₂, 𝕊(j))`-coreset for `(P, w)`. -/
theorem isSubspaceCoreset_comp {d k j : ℕ}
    {P Q C : Finset (Euc d)} {w v u : Euc d → ℝ} {ε₁ ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    (h1 : IsSubspaceCoreset P w Q v k j ε₁)
    (h2 : IsSubspaceCoreset Q v C u k j ε₂) :
    IsSubspaceCoreset P w C u k j (ε₁ + ε₂ + ε₁ * ε₂) := by
  rw [isSubspaceCoreset_iff]
  intro S hSfam hScard
  have hb1 := isSubspaceCoreset_iff.mp h1 S hSfam hScard
  have hb2 := isSubspaceCoreset_iff.mp h2 S hSfam hScard
  have hQle : cost0 Q v S ≤ (1 + ε₁) * cost0 P w S := by
    have := (abs_le.mp hb1).1
    linarith
  calc |cost0 P w S - cost0 C u S|
      = |(cost0 P w S - cost0 Q v S) + (cost0 Q v S - cost0 C u S)| := by ring_nf
    _ ≤ |cost0 P w S - cost0 Q v S| + |cost0 Q v S - cost0 C u S| := abs_add_le _ _
    _ ≤ ε₁ * cost0 P w S + ε₂ * cost0 Q v S := add_le_add hb1 hb2
    _ ≤ ε₁ * cost0 P w S + ε₂ * ((1 + ε₁) * cost0 P w S) := by
        gcongr
    _ = (ε₁ + ε₂ + ε₁ * ε₂) * cost0 P w S := by ring

/-- Composition of two single-`k`-subspace coresets. -/
theorem isSingleSubspaceCoreset_comp {d k : ℕ}
    {P Q C : Finset (Euc d)} {w v u : Euc d → ℝ} {ε₁ ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    (h1 : IsSingleSubspaceCoreset P w Q v k ε₁)
    (h2 : IsSingleSubspaceCoreset Q v C u k ε₂) :
    IsSingleSubspaceCoreset P w C u k (ε₁ + ε₂ + ε₁ * ε₂) := by
  rw [isSingleSubspaceCoreset_iff]
  intro U hU
  have hb1 := isSingleSubspaceCoreset_iff.mp h1 U hU
  have hb2 := isSingleSubspaceCoreset_iff.mp h2 U hU
  have hQle : cost0 Q v {U} ≤ (1 + ε₁) * cost0 P w {U} := by
    have := (abs_le.mp hb1).1
    linarith
  calc |cost0 P w {U} - cost0 C u {U}|
      = |(cost0 P w {U} - cost0 Q v {U}) + (cost0 Q v {U} - cost0 C u {U})| := by ring_nf
    _ ≤ |cost0 P w {U} - cost0 Q v {U}| + |cost0 Q v {U} - cost0 C u {U}| := abs_add_le _ _
    _ ≤ ε₁ * cost0 P w {U} + ε₂ * cost0 Q v {U} := add_le_add hb1 hb2
    _ ≤ ε₁ * cost0 P w {U} + ε₂ * ((1 + ε₁) * cost0 P w {U}) := by gcongr
    _ = (ε₁ + ε₂ + ε₁ * ε₂) * cost0 P w {U} := by ring

/-- **Algorithm `\ref{5}` (repaired two-stage fixed-size coreset, `main.tex:878-889`)**:
given a first-stage `(ε / 3, 𝕊(k))`-coreset `(Q, v)` (such as the projected-and-collapsed output of
`theorem_mainth_coreset` with `k = 1`, `j = k_sub`, and `ε₁ = ε / 3`), applying repaired CNW
(`lemma_cnw2_repaired`) at accuracy `ε / 3` produces a weighted subset `(C, u)` of `Q` of fixed
size `|C| ≤ ⌈28800 k / ε²⌉` that is an `(ε, 𝕊(k))`-coreset for `(P, w)` (since
`ε/3 + ε/3 + ε²/9 ≤ (7/9) ε ≤ ε` for all `ε ∈ (0, 1]`). -/
theorem theorem_algorithm5_fixed_size_coreset {d k : ℕ} (hk : 1 ≤ k)
    {P Q : Finset (Euc d)} {w v : Euc d → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) (hv : ∀ q ∈ Q, 0 ≤ v q)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hstage1 : IsSingleSubspaceCoreset P w Q v k (ε / 3)) :
    ∃ (C : Finset (Euc d)) (u : Euc d → ℝ),
      C ⊆ Q ∧ (∀ p ∈ C, 0 ≤ u p) ∧
      C.card ≤ Nat.ceil (28800 * (k : ℝ) / ε ^ 2) ∧
      IsSingleSubspaceCoreset P w C u k ε := by
  obtain ⟨C, u, hCQ, hu_nn, hCcard, hstage2⟩ :=
    lemma_cnw2_repaired hk Q hv (by linarith : 0 < ε / 3) (by linarith : ε / 3 ≤ 1)
  have hcomp := isSingleSubspaceCoreset_comp (by linarith : 0 ≤ ε / 3) hstage1 hstage2
  refine ⟨C, u, hCQ, hu_nn, ?_, ?_⟩
  · refine hCcard.trans (Nat.ceil_mono ?_)
    have heq : 3200 * (k : ℝ) / (ε / 3) ^ 2 = 28800 * (k : ℝ) / ε ^ 2 := by
      field_simp [hε0.ne']; ring
    rw [heq]
  · rw [isSingleSubspaceCoreset_iff]
    intro U hU
    have hnn : 0 ≤ cost0 P w {U} := cost0_nonneg hw {U}
    have hcoeff : ε / 3 + ε / 3 + ε / 3 * (ε / 3) ≤ ε := by nlinarith
    exact (isSingleSubspaceCoreset_iff.mp hcomp U hU).trans (mul_le_mul_of_nonneg_right hcoeff hnn)

/-! ### Witness to literal `Lemma \ref{cnw2}` / `Algorithm \ref{4}` parameter discrepancies -/

/-- Witness documenting two literal parameter discrepancies in `Lemma \ref{cnw2}` /
`Algorithm \ref{4}` (`main.tex:834, 852`): at `ε = 9/10` (the right endpoint of `Lemma \ref{cnw2}`'s
interval `(0, 9/10]`), Algorithm `\ref{4}`'s lower step size `δ_ℓ = ε - 2 ε²` is strictly negative
(`-18/25 < 0`), and the literal exact cardinality formula `k / ε²` at `k = 1, ε = 9/10` equals
`100/81`, which is not an integer. -/
theorem lemma_cnw2_literal_param_discrepancy :
    let ε : ℝ := 9 / 10
    0 < ε ∧ ε ≤ 9 / 10 ∧ ε - 2 * ε ^ 2 < 0 ∧ ¬ ∃ m : ℕ, (m : ℝ) = (1 : ℝ) / ε ^ 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨m, hm⟩
  have h1 : (m : ℝ) = 100 / 81 := by norm_num at hm; linarith
  have hlt1 : (1 : ℝ) < (m : ℝ) := by linarith
  have hlt2 : (m : ℝ) < 2 := by linarith
  have hm1 : 1 < m := by exact_mod_cast hlt1
  have hm2 : m < 2 := by exact_mod_cast hlt2
  omega

end Papers.arxiv_2011_13476
