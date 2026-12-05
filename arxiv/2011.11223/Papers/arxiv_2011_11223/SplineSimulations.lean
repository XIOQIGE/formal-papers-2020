module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazar Emirov, Cheng Cheng, Qiyu Sun, Zhihua
   Qu, "Distributed algorithms to determine eigenvectors of matrices on spatially distributed
   networks", arXiv:2011.11223 (v1), https://arxiv.org/abs/2011.11223v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_11223.PGDA
public import Papers.arxiv_2011_11223.PolynomialFilter
public import Papers.arxiv_2011_11223.SPGDA
public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
public import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic.FinCases

/-!
# Proximity Graphs, Lowpass Spline Filters, and Schur-Norm Gradient Descent

This module formalizes Section 5 of Nazar Emirov, Cheng Cheng, Qiyu Sun, and Zhihua Qu,
*"Distributed algorithms to determine eigenvectors of matrices on spatially distributed networks"*
(`arXiv:2011.11223v1`), covering proximity graphs $\mathcal{G}_N$ on $[0, 1]^2$, lowpass spline
graph filters $\mathbf{H}_{0, m}^{\mathrm{spln}} = (\mathbf{I} - \frac{1}{2}
\mathbf{L}^{\mathrm{sym}})^m$ with spectral enclosure in $[0, 1]$ and maximal eigenvalue $1$,
the Schur norm $\|\mathbf{A}\|_{\mathcal{S}}$ with `GDASchur` and `SGDASchur` reductions,
logarithmic convergence errors and normalized residues, and a concrete non-complete 4-cycle
proximity witness on $[0, 1]^2$.

## Main declarations

- **Proximity graphs on $[0, 1]^2$**: `Papers.arxiv_2011_11223.InUnitSquare`,
  `Papers.arxiv_2011_11223.proximityGraph`,
  `Papers.arxiv_2011_11223.proximityGraph_adj_iff`, and
  `Papers.arxiv_2011_11223.isUnitDiskGraph_proximityGraph`.
- **Lowpass spline filters**: `Papers.arxiv_2011_11223.splineLowpassStep`,
  `Papers.arxiv_2011_11223.splineLowpassFilter`,
  `Papers.arxiv_2011_11223.isGraphShift_normLapMatrix`,
  `Papers.arxiv_2011_11223.hasGeodesicWidthLe_splineLowpassFilter`,
  `Papers.arxiv_2011_11223.hasGeodesicWidthLe_one_sub_splineLowpassFilter`,
  `Papers.arxiv_2011_11223.isHermitian_splineLowpassFilter`,
  `Papers.arxiv_2011_11223.isHermitian_splineLowpassFilterC`,
  `Papers.arxiv_2011_11223.posSemidef_splineLowpassFilter`,
  `Papers.arxiv_2011_11223.posSemidef_one_sub_splineLowpassFilter`,
  `Papers.arxiv_2011_11223.eigenvalue_splineLowpassFilter_mem_Icc`,
  `Papers.arxiv_2011_11223.exists_eigenvalue_one_splineLowpassFilter`,
  `Papers.arxiv_2011_11223.eigenvalues₀_splineLowpassFilter_zero`,
  `Papers.arxiv_2011_11223.posSemidef_one_sub_splineLowpassFilterC`,
  `Papers.arxiv_2011_11223.exists_ne_zero_mulVec_one_sub_splineLowpassFilterC`,
  `Papers.arxiv_2011_11223.pgda_splineLowpassFilter_converges`, and
  `Papers.arxiv_2011_11223.pgda_splineLowpassFilter_ae_ne_zero`.
- **Schur norm and centralized reductions**: `Papers.arxiv_2011_11223.schurNorm`,
  `Papers.arxiv_2011_11223.precondDiag_le_schurNorm`,
  `Papers.arxiv_2011_11223.schurNorm_nonneg`,
  `Papers.arxiv_2011_11223.distPrecondDiag_eq_of_schurNorm_le`,
  `Papers.arxiv_2011_11223.distPrecondMatrix_eq_smul_one_of_schurNorm_le`,
  `Papers.arxiv_2011_11223.distPrecondMatrixC_eq_smul_one_of_schurNorm_le`,
  `Papers.arxiv_2011_11223.pgdaStep_distPrecondMatrixC_of_schurNorm_le`,
  `Papers.arxiv_2011_11223.pgdaStep_gdaSchur`,
  `Papers.arxiv_2011_11223.symRowSum_le_schurNorm`, and
  `Papers.arxiv_2011_11223.max_symRowSum_eq_of_schurNorm_le`.
- **Convergence error and normalized residue metrics**:
  `Papers.arxiv_2011_11223.vecL2Norm`, `Papers.arxiv_2011_11223.unitNormalize`,
  `Papers.arxiv_2011_11223.convergenceError`,
  `Papers.arxiv_2011_11223.normalizedResidue`,
  `Papers.arxiv_2011_11223.tendsto_unitNormalize_of_tendsto`,
  `Papers.arxiv_2011_11223.tendsto_vecL2Norm_unitNormalize_sub_zero`, and
  `Papers.arxiv_2011_11223.tendsto_vecL2Norm_mulVec_unitNormalize_zero`.
- **Concrete 4-cycle proximity witness**: `Papers.arxiv_2011_11223.squareCycleVertices`,
  `Papers.arxiv_2011_11223.squareCycleVertices_inUnitSquare`,
  `Papers.arxiv_2011_11223.proximityGraph_squareCycleVertices_connected`, and
  `Papers.arxiv_2011_11223.splineLowpass_squareCycle_joint_witness`.

## Source correspondence

- Section 5 (`EigenvaluesArXiv3.tex`, lines 620–626): proximity graphs $\mathcal{G}_N$ on
  $[0, 1]^2$ (`InUnitSquare`, `proximityGraph`, `proximityGraph_adj_iff`,
  `isUnitDiskGraph_proximityGraph`).
- Section 5 (`EigenvaluesArXiv3.tex`, lines 627–640, 662–667, 691): lowpass spline filters
  $\mathbf{H}_{0, m}^{\mathrm{spln}}$, spectral enclosure in $[0, 1]$ with maximal
  eigenvalue $1$, and PGDA convergence (`splineLowpassStep`, `splineLowpassFilter`,
  `posSemidef_splineLowpassFilter`, `posSemidef_one_sub_splineLowpassFilter`,
  `exists_eigenvalue_one_splineLowpassFilter`, `eigenvalues₀_splineLowpassFilter_zero`,
  `pgda_splineLowpassFilter_converges`, `pgda_splineLowpassFilter_ae_ne_zero`).
- Section 5 (`EigenvaluesArXiv3.tex`, lines 643–652): convergence errors $\mathrm{CE}(n)$ and
  normalized residues $\mathrm{NR}(n)$ (`vecL2Norm`, `unitNormalize`, `convergenceError`,
  `normalizedResidue`, `tendsto_unitNormalize_of_tendsto`,
  `tendsto_vecL2Norm_unitNormalize_sub_zero`, `tendsto_vecL2Norm_mulVec_unitNormalize_zero`).
- Section 5 (`EigenvaluesArXiv3.tex`, lines 672–689): Schur norm $\|\mathbf{A}\|_{\mathcal{S}}$
  and `GDASchur` / `SGDASchur` diagonal reductions (`schurNorm`,
  `distPrecondDiag_eq_of_schurNorm_le`, `pgdaStep_distPrecondMatrixC_of_schurNorm_le`,
  `pgdaStep_gdaSchur`, `max_symRowSum_eq_of_schurNorm_le`).

## Formalization Notes

None in this module.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace Papers.arxiv_2011_11223

private lemma mulVec_assoc' {m n o α : Type*} [Fintype n] [Fintype o] [Semiring α]
    (M : Matrix m n α) (N : Matrix n o α) (v : o → α) :
    (M * N) *ᵥ v = M *ᵥ (N *ᵥ v) :=
  (Matrix.mulVec_mulVec v M N).symm

/-! ### 1. Proximity Graphs $\mathcal{G}_N$ on $[0, 1]^2$ -/

section ProximityGraph

/-- Membership predicate for a planar point `p : EuclideanSpace ℝ (Fin 2)` lying in the unit
square `[0, 1]^2`. -/
def InUnitSquare (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1

/-- Definitional expansion of `InUnitSquare`. -/
theorem inUnitSquare_def (p : EuclideanSpace ℝ (Fin 2)) :
    InUnitSquare p ↔ p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- Simplification equivalence for `InUnitSquare`. -/
@[simp, grind =]
theorem inUnitSquare_iff (p : EuclideanSpace ℝ (Fin 2)) :
    InUnitSquare p ↔ p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- Proximity graph on a finite vertex set `V` embedded via `x : V → EuclideanSpace ℝ (Fin 2)`,
connecting distinct vertices at Euclidean distance at most `Real.sqrt (2 / Fintype.card V)`. -/
noncomputable def proximityGraph {V : Type*} [Fintype V]
    (x : V → EuclideanSpace ℝ (Fin 2)) : SimpleGraph V :=
  SimpleGraph.geometricGraph x (Real.sqrt (2 / (Fintype.card V : ℝ)))

/-- Definitional expansion of `proximityGraph`. -/
theorem proximityGraph_def {V : Type*} [Fintype V]
    (x : V → EuclideanSpace ℝ (Fin 2)) :
    proximityGraph x = SimpleGraph.geometricGraph x (Real.sqrt (2 / (Fintype.card V : ℝ))) :=
  rfl

/-- Classical decidability of adjacency in `proximityGraph`. -/
noncomputable instance instDecidableRelProximityGraphAdj {V : Type*} [Fintype V]
    (x : V → EuclideanSpace ℝ (Fin 2)) : DecidableRel (proximityGraph x).Adj :=
  SimpleGraph.instDecidableRelGeometricGraphAdj x _

/-- Adjacency characterization for `proximityGraph`: distinct vertices `u ≠ v` are adjacent if and
only if `dist (x u) (x v) ≤ Real.sqrt (2 / Fintype.card V)`. -/
theorem proximityGraph_adj_iff {V : Type*} [Fintype V]
    (x : V → EuclideanSpace ℝ (Fin 2)) {u v : V} (huv : u ≠ v) :
    (proximityGraph x).Adj u v ↔ dist (x u) (x v) ≤ Real.sqrt (2 / (Fintype.card V : ℝ)) := by
  rw [proximityGraph_def, SimpleGraph.geometricGraph_adj, and_iff_right huv]

/-- Every proximity graph on a nonempty finite vertex set is a planar unit disk graph. -/
theorem isUnitDiskGraph_proximityGraph {V : Type*} [Fintype V] [Nonempty V]
    (x : V → EuclideanSpace ℝ (Fin 2)) :
    (proximityGraph x).IsUnitDiskGraph := by
  rw [SimpleGraph.isUnitDiskGraph_iff_exists_realization]
  have hr : 0 < Real.sqrt (2 / (Fintype.card V : ℝ)) :=
    Real.sqrt_pos.mpr (div_pos two_pos (Nat.cast_pos.mpr Fintype.card_pos))
  refine ⟨x, Real.sqrt (2 / (Fintype.card V : ℝ)), ?_⟩
  rw [SimpleGraph.isGeometricGraphRealization_iff]
  exact ⟨hr, proximityGraph_def x⟩

end ProximityGraph

/-! ### 2. Lowpass Spline Filters $\mathbf{H}_{0, m}^{\mathrm{spln}}$ and Spectral Enclosure -/

section SplineLowpassFilter

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single lowpass spline step `I - (1 / 2) • L^sym` on a finite simple graph `G`. -/
noncomputable def splineLowpassStep (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  1 - (2⁻¹ : ℝ) • G.normLapMatrix

/-- Definitional expansion of `splineLowpassStep`. -/
theorem splineLowpassStep_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    splineLowpassStep G = 1 - (2⁻¹ : ℝ) • G.normLapMatrix :=
  rfl

/-- Lowpass spline filter of order `m`: `(I - (1 / 2) • L^sym) ^ m`. -/
noncomputable def splineLowpassFilter (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) : Matrix V V ℝ :=
  (splineLowpassStep G) ^ m

/-- Definitional expansion of `splineLowpassFilter`. -/
theorem splineLowpassFilter_def (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    splineLowpassFilter G m = (splineLowpassStep G) ^ m :=
  rfl

/-- Zeroth-order lowpass spline filter is the identity matrix. -/
@[simp]
theorem splineLowpassFilter_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    splineLowpassFilter G 0 = 1 :=
  pow_zero _

/-- Inductive step for `splineLowpassFilter`. -/
@[simp]
theorem splineLowpassFilter_succ (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    splineLowpassFilter G (m + 1) = splineLowpassFilter G m * splineLowpassStep G :=
  pow_succ _ m

/-- The symmetric normalized Laplacian `G.normLapMatrix` is an elementary graph shift
(`HasGeodesicWidthLe G G.normLapMatrix 1`). -/
theorem isGraphShift_normLapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsGraphShift G G.normLapMatrix := by
  intro i j hij
  have hne : i ≠ j := by
    rintro rfl
    simp at hij
  have hnadj : ¬ G.Adj i j := by
    intro hadj
    rw [G.edist_eq_one_iff_adj.mpr hadj] at hij
    exact absurd hij (lt_irrefl _)
  exact G.normLapMatrix_apply_of_ne_not_adj hne hnadj

/-- The single-step lowpass spline filter `splineLowpassStep G` is an elementary graph shift. -/
theorem isGraphShift_splineLowpassStep (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsGraphShift G (splineLowpassStep G) := by
  rw [isGraphShift_iff, splineLowpassStep_def]
  exact ((hasGeodesicWidthLe_one G).mono zero_le_one).sub
    ((isGraphShift_normLapMatrix G).smul (2⁻¹ : ℝ))

/-- The `m`-th order lowpass spline filter `splineLowpassFilter G m` has geodesic-width at most
`m`. -/
theorem hasGeodesicWidthLe_splineLowpassFilter (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    HasGeodesicWidthLe G (splineLowpassFilter G m) m := by
  rw [splineLowpassFilter_def]
  simpa using (isGraphShift_splineLowpassStep G).pow m

/-- The shifted spline filter `1 - splineLowpassFilter G m` has geodesic-width at most `m`. -/
theorem hasGeodesicWidthLe_one_sub_splineLowpassFilter (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) :
    HasGeodesicWidthLe G (1 - splineLowpassFilter G m) m :=
  ((hasGeodesicWidthLe_one G).mono (Nat.zero_le m)).sub (hasGeodesicWidthLe_splineLowpassFilter G m)

/-- `splineLowpassStep G` is Hermitian. -/
theorem isHermitian_splineLowpassStep (G : SimpleGraph V) [DecidableRel G.Adj] :
    (splineLowpassStep G).IsHermitian := by
  rw [splineLowpassStep_def]
  exact Matrix.isHermitian_one.sub (G.isHermitian_normLapMatrix.smul (star_trivial (2⁻¹ : ℝ)))

private lemma isHermitian_pow_real {H : Matrix V V ℝ} (hH : H.IsHermitian) (m : ℕ) :
    (H ^ m).IsHermitian := by
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [Matrix.IsHermitian]
    conv_lhs => rw [pow_succ, Matrix.conjTranspose_mul, hH.eq, ihm.eq, ← pow_succ']

/-- `splineLowpassFilter G m` is Hermitian for every order `m`. -/
theorem isHermitian_splineLowpassFilter (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    (splineLowpassFilter G m).IsHermitian :=
  isHermitian_pow_real (isHermitian_splineLowpassStep G) m

/-- The complexified lowpass spline filter `(splineLowpassFilter G m).map Complex.ofReal` is
Hermitian. -/
theorem isHermitian_splineLowpassFilterC (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    ((splineLowpassFilter G m).map Complex.ofReal).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  have h := congrFun (congrFun (isHermitian_splineLowpassFilter G m).eq i) j
  simpa [Matrix.conjTranspose_apply] using h

/-- `splineLowpassStep G` is positive semidefinite. -/
theorem posSemidef_splineLowpassStep (G : SimpleGraph V) [DecidableRel G.Adj] :
    (splineLowpassStep G).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_splineLowpassStep G) fun y ↦ ?_
  rw [star_trivial, splineLowpassStep_def, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  linarith [G.dotProduct_normLapMatrix_mulVec_le_two_mul y]

/-- `1 - splineLowpassStep G` is positive semidefinite. -/
theorem posSemidef_one_sub_splineLowpassStep (G : SimpleGraph V) [DecidableRel G.Adj] :
    (1 - splineLowpassStep G).PosSemidef := by
  have heq : 1 - splineLowpassStep G = (2⁻¹ : ℝ) • G.normLapMatrix := by
    rw [splineLowpassStep_def, sub_sub_cancel]
  rw [heq]
  exact G.posSemidef_normLapMatrix.smul (by norm_num)

private lemma posSemidef_unitary_conj_diagonal {U : Matrix.unitaryGroup V ℝ} {d : V → ℝ}
    (hd : ∀ i : V, 0 ≤ d i) :
    (Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) U (Matrix.diagonal d)).PosSemidef := by
  have hD : (Matrix.diagonal d).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hd
  have hconj := hD.conjTranspose_mul_mul_same (star U : Matrix V V ℝ)
  have heq : (star U : Matrix V V ℝ)ᴴ * Matrix.diagonal d * (star U : Matrix V V ℝ) =
      Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) U (Matrix.diagonal d) := by
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
  exact heq ▸ hconj

private lemma diagonal_pow_real {d : V → ℝ} (m : ℕ) :
    (Matrix.diagonal d) ^ m = Matrix.diagonal (fun i ↦ d i ^ m) := by
  induction m with
  | zero =>
    ext i j
    by_cases hij : i = j <;> simp [hij]
  | succ m ih =>
    rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]
    rfl

private lemma splineLowpassFilter_eq_unitary_conj (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) :
    splineLowpassFilter G m =
      Unitary.conjStarAlgAut ℝ (Matrix V V ℝ)
        (isHermitian_splineLowpassStep G).eigenvectorUnitary
        (Matrix.diagonal (fun i ↦ (isHermitian_splineLowpassStep G).eigenvalues i ^ m)) := by
  rw [splineLowpassFilter_def]
  conv_lhs => rw [(isHermitian_splineLowpassStep G).spectral_theorem]
  rw [← map_pow, diagonal_pow_real]
  simp

/-- For every order `m`, `splineLowpassFilter G m` is positive semidefinite. -/
theorem posSemidef_splineLowpassFilter (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    (splineLowpassFilter G m).PosSemidef := by
  have hmem := eigenvalues_mem_Icc_of_posSemidef
    (posSemidef_splineLowpassStep G) (posSemidef_one_sub_splineLowpassStep G)
  rw [splineLowpassFilter_eq_unitary_conj G m]
  exact posSemidef_unitary_conj_diagonal fun i ↦ pow_nonneg (hmem i).1 m

/-- For every order `m`, `1 - splineLowpassFilter G m` is positive semidefinite. -/
theorem posSemidef_one_sub_splineLowpassFilter (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    (1 - splineLowpassFilter G m).PosSemidef := by
  have hH1 := isHermitian_splineLowpassStep G
  have hmem := eigenvalues_mem_Icc_of_posSemidef
    (posSemidef_splineLowpassStep G) (posSemidef_one_sub_splineLowpassStep G)
  have hspec : 1 - splineLowpassFilter G m =
      Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hH1.eigenvectorUnitary
        (Matrix.diagonal (fun i ↦ 1 - hH1.eigenvalues i ^ m)) := by
    have h1 : (1 : Matrix V V ℝ) =
        Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hH1.eigenvectorUnitary 1 :=
      (map_one _).symm
    rw [h1, splineLowpassFilter_eq_unitary_conj G m, ← map_sub]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hspec]
  exact posSemidef_unitary_conj_diagonal fun i ↦
    sub_nonneg.mpr (pow_le_one₀ (hmem i).1 (hmem i).2)

/-- Every indexed spectral eigenvalue of `splineLowpassFilter G m` lies in `[0, 1]`. -/
theorem eigenvalues_splineLowpassFilter_mem_Icc (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (i : V) :
    (isHermitian_splineLowpassFilter G m).eigenvalues i ∈ Set.Icc (0 : ℝ) 1 :=
  eigenvalues_mem_Icc_of_posSemidef
    (posSemidef_splineLowpassFilter G m) (posSemidef_one_sub_splineLowpassFilter G m) i

/-- Every sorted eigenvalue of `splineLowpassFilter G m` lies in `[0, 1]`. -/
theorem eigenvalues₀_splineLowpassFilter_mem_Icc (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (i : Fin (Fintype.card V)) :
    (isHermitian_splineLowpassFilter G m).eigenvalues₀ i ∈ Set.Icc (0 : ℝ) 1 := by
  let j : V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) i
  have heq : (isHermitian_splineLowpassFilter G m).eigenvalues₀ i =
      (isHermitian_splineLowpassFilter G m).eigenvalues j := by
    simp [Matrix.IsHermitian.eigenvalues, j]
  rw [heq]
  exact eigenvalues_splineLowpassFilter_mem_Icc G m j

/-- Every real eigenvalue `μ` of `splineLowpassFilter G m` satisfies `0 ≤ μ ∧ μ ≤ 1`. -/
theorem eigenvalue_splineLowpassFilter_mem_Icc (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) {μ : ℝ} (hμ : ∃ v : V → ℝ, v ≠ 0 ∧ splineLowpassFilter G m *ᵥ v = μ • v) :
    0 ≤ μ ∧ μ ≤ 1 := by
  obtain ⟨v, hv_ne, hv_eig⟩ := hμ
  have hvv_pos : 0 < dotProduct v v := by
    by_contra hle
    have hle' : dotProduct v v ≤ 0 := not_lt.mp hle
    have hnn : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    have h0 : ∑ i : V, v i * v i = 0 := le_antisymm hle' hnn
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (v i)] at h0
    apply hv_ne
    ext i
    exact mul_self_eq_zero.mp (h0 i (Finset.mem_univ i))
  have hpos1 : 0 ≤ dotProduct v (splineLowpassFilter G m *ᵥ v) := by
    have h := (posSemidef_splineLowpassFilter G m).dotProduct_mulVec_nonneg v
    simpa [star_trivial] using h
  have hpos2 : 0 ≤ dotProduct v ((1 - splineLowpassFilter G m) *ᵥ v) := by
    have h := (posSemidef_one_sub_splineLowpassFilter G m).dotProduct_mulVec_nonneg v
    simpa [star_trivial] using h
  rw [hv_eig, dotProduct_smul, smul_eq_mul] at hpos1
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv_eig, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at hpos2
  refine ⟨nonneg_of_mul_nonneg_left hpos1 hvv_pos, ?_⟩
  have hsub : 0 ≤ (1 - μ) * dotProduct v v := by linarith
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hsub hvv_pos)

private lemma splineLowpassFilter_mulVec_eq_self_of_normLap_zero (G : SimpleGraph V)
    [DecidableRel G.Adj] {v : V → ℝ} (hv : G.normLapMatrix *ᵥ v = 0) (m : ℕ) :
    splineLowpassFilter G m *ᵥ v = v := by
  have hstep : splineLowpassStep G *ᵥ v = v := by
    rw [splineLowpassStep_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hv,
      smul_zero, sub_zero]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [splineLowpassFilter_succ, mulVec_assoc', hstep, ih]

/-- On any nonempty finite graph `G`, `1` is an eigenvalue of `splineLowpassFilter G m`. -/
theorem exists_eigenvalue_one_splineLowpassFilter [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : ℕ) :
    ∃ v : V → ℝ, v ≠ 0 ∧ splineLowpassFilter G m *ᵥ v = (1 : ℝ) • v := by
  classical
  by_cases hG : G = ⊥
  · refine ⟨fun _ ↦ 1, ?_, ?_⟩
    · obtain ⟨u₀⟩ := ‹Nonempty V›
      intro h0
      simpa using congr_fun h0 u₀
    · rw [one_smul]
      refine splineLowpassFilter_mulVec_eq_self_of_normLap_zero G ?_ m
      subst hG
      simp
  · refine ⟨fun u ↦ Real.sqrt (G.degree u), ?_, ?_⟩
    · have hex : ∃ u w : V, G.Adj u w := by
        by_contra hno
        apply hG
        ext u w
        simp only [SimpleGraph.bot_adj, iff_false]
        exact fun hadj ↦ hno ⟨u, w, hadj⟩
      obtain ⟨u, w, huw⟩ := hex
      have hdeg_pos : 0 < G.degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset u w).mpr huw⟩
      intro h0
      have hu0 := congr_fun h0 u
      simp only [Pi.zero_apply, Real.sqrt_eq_zero', Nat.cast_nonpos] at hu0
      omega
    · rw [one_smul]
      exact splineLowpassFilter_mulVec_eq_self_of_normLap_zero G
        G.normLapMatrix_mulVec_sqrtDeg_eq_zero m

/-- On any nonempty finite graph `G`, the largest sorted eigenvalue of `splineLowpassFilter G m`
equals `1`. -/
theorem eigenvalues₀_splineLowpassFilter_zero [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : ℕ) :
    (isHermitian_splineLowpassFilter G m).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1 := by
  let H := splineLowpassFilter G m
  let hH := isHermitian_splineLowpassFilter G m
  have hle : hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ 1 :=
    (eigenvalues₀_splineLowpassFilter_mem_Icc G m ⟨0, Fintype.card_pos⟩).2
  obtain ⟨v, hv_ne, hv_eig⟩ := exists_eigenvalue_one_splineLowpassFilter G m
  rw [one_smul] at hv_eig
  by_contra hne
  have hlt : hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ < 1 := lt_of_le_of_ne hle hne
  have hall_lt : ∀ x : V, hH.eigenvalues x < 1 := by
    intro x
    let idx := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm x
    have hx_eq : hH.eigenvalues x = hH.eigenvalues₀ idx := rfl
    rw [hx_eq]
    exact (hH.eigenvalues₀_antitone (Fin.zero_le idx)).trans_lt hlt
  let U : Matrix V V ℝ := (hH.eigenvectorUnitary : Matrix V V ℝ)
  let Ustar : Matrix V V ℝ :=
    ((star hH.eigenvectorUnitary : Matrix.unitaryGroup V ℝ) : Matrix V V ℝ)
  let z : V → ℝ := Ustar *ᵥ v
  have hUUstar : U * Ustar = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUstarU : Ustar * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : H = U * Matrix.diagonal hH.eigenvalues * Ustar := by
    simpa [U, Ustar, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hDz : Matrix.diagonal hH.eigenvalues *ᵥ z = z := by
    have h1 : Ustar *ᵥ (U *ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ z)) =
        Matrix.diagonal hH.eigenvalues *ᵥ z := by
      rw [← mulVec_assoc' Ustar U, hUstarU, one_mulVec]
    rw [← h1]
    dsimp only [z]
    rw [← mulVec_assoc' U (Matrix.diagonal hH.eigenvalues) (Ustar *ᵥ v),
      ← mulVec_assoc' (U * Matrix.diagonal hH.eigenvalues) Ustar v, ← hspec, hv_eig]
  have hz0 : z = 0 := by
    ext x
    have hzx : hH.eigenvalues x * z x = z x := by
      simpa [Matrix.mulVec_diagonal] using congr_fun hDz x
    have hne0 : 1 - hH.eigenvalues x ≠ 0 := sub_ne_zero.mpr (hall_lt x).ne.symm
    have hmul : (1 - hH.eigenvalues x) * z x = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hne0
  have hv0 : v = 0 := by
    calc v = (U * Ustar) *ᵥ v := by rw [hUUstar, one_mulVec]
      _ = U *ᵥ z := mulVec_assoc' U Ustar v
      _ = 0 := by rw [hz0, Matrix.mulVec_zero]
  exact hv_ne hv0

omit [Fintype V] [DecidableEq V] in
private lemma posSemidef_map_ofReal {M : Matrix V V ℝ} (hM : M.PosSemidef) :
    (M.map Complex.ofReal).PosSemidef := by
  refine ⟨?_, fun z ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
    have h := congrFun (congrFun hM.isHermitian.eq i) j
    simpa [Matrix.conjTranspose_apply] using h
  · rw [Complex.nonneg_iff]
    let rx : V →₀ ℝ := z.mapRange Complex.re rfl
    let ry : V →₀ ℝ := z.mapRange Complex.im rfl
    have hrx : rx.sum (fun i a ↦ rx.sum fun j b ↦ star a * M i j * b) =
        ∑ i ∈ z.support, ∑ j ∈ z.support, (z i).re * M i j * (z j).re := by
      rw [Finsupp.sum_of_support_subset _ Finsupp.support_mapRange _ (fun _ _ ↦ by simp)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_of_support_subset _ Finsupp.support_mapRange _ (fun _ _ ↦ by simp)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    have hry : ry.sum (fun i a ↦ ry.sum fun j b ↦ star a * M i j * b) =
        ∑ i ∈ z.support, ∑ j ∈ z.support, (z i).im * M i j * (z j).im := by
      rw [Finsupp.sum_of_support_subset _ Finsupp.support_mapRange _ (fun _ _ ↦ by simp)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_of_support_subset _ Finsupp.support_mapRange _ (fun _ _ ↦ by simp)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    have hre_eq :
        (z.sum fun i zi ↦ z.sum fun j zj ↦ star zi * (M.map Complex.ofReal i j) * zj).re =
          (rx.sum fun i a ↦ rx.sum fun j b ↦ star a * M i j * b) +
          (ry.sum fun i a ↦ ry.sum fun j b ↦ star a * M i j * b) := by
      rw [hrx, hry, ← Finset.sum_add_distrib]
      simp only [Finsupp.sum, Complex.re_sum, Matrix.map_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have him_eq :
        (z.sum fun i zi ↦ z.sum fun j zj ↦ star zi * (M.map Complex.ofReal i j) * zj).im =
          ∑ i ∈ z.support, ∑ j ∈ z.support,
            M i j * ((z i).re * (z j).im - (z i).im * (z j).re) := by
      simp only [Finsupp.sum, Complex.im_sum, Matrix.map_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Complex.mul_im, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have him_zero :
        (∑ i ∈ z.support, ∑ j ∈ z.support,
          M i j * ((z i).re * (z j).im - (z i).im * (z j).re)) = 0 := by
      have hswap :
          (∑ i ∈ z.support, ∑ j ∈ z.support,
            M i j * ((z i).re * (z j).im - (z i).im * (z j).re)) =
          -(∑ i ∈ z.support, ∑ j ∈ z.support,
            M i j * ((z i).re * (z j).im - (z i).im * (z j).re)) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hMji : M j i = M i j := by
          have h := congrFun (congrFun hM.isHermitian.eq j) i
          simpa [Matrix.conjTranspose_apply] using h.symm
        rw [hMji]
        ring
      linarith
    exact ⟨hre_eq ▸ add_nonneg (hM.2 rx) (hM.2 ry), (him_eq.trans him_zero).symm⟩

/-- The complexified lowpass spline filter `(splineLowpassFilter G m).map Complex.ofReal` is
positive semidefinite. -/
theorem posSemidef_splineLowpassFilterC (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    ((splineLowpassFilter G m).map Complex.ofReal).PosSemidef :=
  posSemidef_map_ofReal (posSemidef_splineLowpassFilter G m)

/-- The shifted complexified lowpass spline filter
`1 - (splineLowpassFilter G m).map Complex.ofReal` is positive semidefinite. -/
theorem posSemidef_one_sub_splineLowpassFilterC (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    (1 - (splineLowpassFilter G m).map Complex.ofReal).PosSemidef := by
  have heq : 1 - (splineLowpassFilter G m).map Complex.ofReal =
      (1 - splineLowpassFilter G m).map Complex.ofReal := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [heq]
  exact posSemidef_map_ofReal (posSemidef_one_sub_splineLowpassFilter G m)

/-- On any nonempty finite graph `G`, `1 - (splineLowpassFilter G m).map Complex.ofReal` has a
nonzero kernel vector (corresponding to eigenvalue `1` of `splineLowpassFilter G m`). -/
theorem exists_ne_zero_mulVec_one_sub_splineLowpassFilterC [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    ∃ v : V → ℂ, v ≠ 0 ∧ (1 - (splineLowpassFilter G m).map Complex.ofReal) *ᵥ v = 0 := by
  obtain ⟨v, hv_ne, hv_eig⟩ := exists_eigenvalue_one_splineLowpassFilter G m
  rw [one_smul] at hv_eig
  refine ⟨Complex.ofReal ∘ v, ?_, ?_⟩
  · intro h0
    apply hv_ne
    ext i
    exact Complex.ofReal_eq_zero.mp (congr_fun h0 i)
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
    ext i
    have hi := congr_fun hv_eig i
    simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Matrix.map_apply,
      Function.comp_apply] at hi ⊢
    exact_mod_cast hi.symm

/-- PGDA with constructive distributed preconditioner `distPrecondMatrixC hG A c` (`0 < c`)
applied to `A = 1 - (splineLowpassFilter G m).map Complex.ofReal` on a connected graph `G`
converges exponentially to a `1`-eigenvector of `(splineLowpassFilter G m).map Complex.ofReal`. -/
theorem pgda_splineLowpassFilter_converges {G : SimpleGraph V} (hG : G.Connected)
    [DecidableRel G.Adj] (m : ℕ) {c : ℝ} (hc : 0 < c) :
    let Hc := (splineLowpassFilter G m).map Complex.ofReal
    let A := 1 - Hc
    let Q := distPrecondMatrixC hG A c
    geodesicWidth hG A ≤ m ∧
      ∃ r : ℝ, (0 ≤ r ∧ r < 1) ∧ ∀ x₀ : V → ℂ,
        let u := pgdaLimit hG (distPrecondMatrixC_isDiag hG A c)
          (isUnit_distPrecondMatrixC hG A hc) (posSemidef_distPrecondMatrixC_sub hG A c) x₀
        Hc *ᵥ u = u ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
          Real.sqrt (∑ i : V, ‖pgdaIter Q A x₀ n i - u i‖ ^ 2) ≤ C * r ^ n) ∧
        Filter.Tendsto (pgdaIter Q A x₀) Filter.atTop (nhds u) := by
  intro Hc A Q
  have hwidth : geodesicWidth hG A ≤ m := by
    refine geodesicWidth_le hG fun i j hij ↦ ?_
    have hr : (1 - splineLowpassFilter G m) i j = 0 :=
      hasGeodesicWidthLe_one_sub_splineLowpassFilter G m i j hij
    have hAij : A i j = Complex.ofReal ((1 - splineLowpassFilter G m) i j) := by
      dsimp only [A, Hc]
      by_cases heq : i = j <;> simp [heq]
    rw [hAij, hr, Complex.ofReal_zero]
  refine ⟨hwidth, ?_⟩
  obtain ⟨r, hr, hconv⟩ := pgda_distPrecond_converges hG A hc
  refine ⟨r, hr, fun x₀ ↦ ?_⟩
  obtain ⟨hAu, hbound, htend⟩ := hconv x₀
  have hHu : Hc *ᵥ pgdaLimit hG (distPrecondMatrixC_isDiag hG A c)
      (isUnit_distPrecondMatrixC hG A hc) (posSemidef_distPrecondMatrixC_sub hG A c) x₀ =
      pgdaLimit hG (distPrecondMatrixC_isDiag hG A c)
        (isUnit_distPrecondMatrixC hG A hc) (posSemidef_distPrecondMatrixC_sub hG A c) x₀ := by
    have hsub := hAu
    dsimp only [A] at hsub
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
    exact hsub.symm
  exact ⟨hHu, hbound, htend⟩

/-- On a connected graph `G`, PGDA applied to
`A = 1 - (splineLowpassFilter G m).map Complex.ofReal` with i.i.d. `Uniform[0, 1]` initialization
almost surely converges to a nonzero `1`-eigenvector of
`(splineLowpassFilter G m).map Complex.ofReal`. -/
theorem pgda_splineLowpassFilter_ae_ne_zero {G : SimpleGraph V} (hG : G.Connected)
    [DecidableRel G.Adj] (m : ℕ) {c : ℝ} (hc : 0 < c) :
    let Hc := (splineLowpassFilter G m).map Complex.ofReal
    let A := 1 - Hc
    ∀ᵐ x₀ ∂(uniform01PiMeasure V),
      let u := pgdaLimit hG (distPrecondMatrixC_isDiag hG A c)
        (isUnit_distPrecondMatrixC hG A hc) (posSemidef_distPrecondMatrixC_sub hG A c)
        (Complex.ofReal ∘ x₀)
      u ≠ 0 ∧ Hc *ᵥ u = u := by
  intro Hc A
  let _ : Nonempty V := hG.nonempty
  have hker : ∃ v : V → ℂ, v ≠ 0 ∧ A *ᵥ v = 0 :=
    exists_ne_zero_mulVec_one_sub_splineLowpassFilterC G m
  have hae := pgdaLimit_ae_ne_zero hG (distPrecondMatrixC_isDiag hG A c)
    (isUnit_distPrecondMatrixC hG A hc) (posSemidef_distPrecondMatrixC_sub hG A c) hker
  refine hae.mono fun x₀ hx₀ ↦ ⟨hx₀, ?_⟩
  have hAu := mulVec_pgdaLimit_eq_zero hG (distPrecondMatrixC_isDiag hG A c)
    (isUnit_distPrecondMatrixC hG A hc) (posSemidef_distPrecondMatrixC_sub hG A c)
    (Complex.ofReal ∘ x₀)
  dsimp only [A] at hAu
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hAu
  exact hAu.symm

/-- On a connected graph `G`, SPGDA applied to the positive semidefinite matrix
`A = 1 - (splineLowpassFilter G m).map Complex.ofReal` with `0 < c` converges exponentially to a
`1`-eigenvector of `(splineLowpassFilter G m).map Complex.ofReal`. -/
theorem spgda_splineLowpassFilter_converges {G : SimpleGraph V} (hG : G.Connected)
    [DecidableRel G.Adj] (m : ℕ) {c : ℝ} (hc : 0 < c) :
    let Hc := (splineLowpassFilter G m).map Complex.ofReal
    let A := 1 - Hc
    have hA : A.PosSemidef := posSemidef_one_sub_splineLowpassFilterC G m
    ∃ r : ℝ, (0 ≤ r ∧ r < 1) ∧ ∀ x₀ : V → ℂ,
      let Qsym := distSymPrecondMatrixC hG A c
      let u := spgdaLimit hG hA (distSymPrecondMatrixC_isDiag hG A c)
        (isUnit_distSymPrecondMatrixC hG A hc) (distSymPrecondMatrixC_dom hG A c) x₀
      Hc *ᵥ u = u ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
        Real.sqrt (∑ i : V, ‖spgdaIter Qsym A x₀ n i - u i‖ ^ 2) ≤ C * r ^ n) ∧
      Filter.Tendsto (spgdaIter Qsym A x₀) Filter.atTop (nhds u) := by
  intro Hc A hA
  obtain ⟨r, hr, hconv⟩ := spgda_distSymPrecond_converges hG hA hc
  refine ⟨r, hr, fun x₀ ↦ ?_⟩
  obtain ⟨hAu, hbound, htend⟩ := hconv x₀
  have hHu : Hc *ᵥ spgdaLimit hG hA (distSymPrecondMatrixC_isDiag hG A c)
      (isUnit_distSymPrecondMatrixC hG A hc) (distSymPrecondMatrixC_dom hG A c) x₀ =
      spgdaLimit hG hA (distSymPrecondMatrixC_isDiag hG A c)
        (isUnit_distSymPrecondMatrixC hG A hc) (distSymPrecondMatrixC_dom hG A c) x₀ := by
    dsimp only [A] at hAu
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hAu
    exact hAu.symm
  exact ⟨hHu, hbound, htend⟩

/-- On a connected graph `G`, SPGDA applied to
`A = 1 - (splineLowpassFilter G m).map Complex.ofReal` with i.i.d. `Uniform[0, 1]` initialization
almost surely converges to a nonzero `1`-eigenvector of
`(splineLowpassFilter G m).map Complex.ofReal`. -/
theorem spgda_splineLowpassFilter_ae_ne_zero {G : SimpleGraph V} (hG : G.Connected)
    [DecidableRel G.Adj] (m : ℕ) {c : ℝ} (hc : 0 < c) :
    let Hc := (splineLowpassFilter G m).map Complex.ofReal
    let A := 1 - Hc
    have hA : A.PosSemidef := posSemidef_one_sub_splineLowpassFilterC G m
    ∀ᵐ x₀ ∂(uniform01PiMeasure V),
      let u := spgdaLimit hG hA (distSymPrecondMatrixC_isDiag hG A c)
        (isUnit_distSymPrecondMatrixC hG A hc) (distSymPrecondMatrixC_dom hG A c)
        (Complex.ofReal ∘ x₀)
      u ≠ 0 ∧ Hc *ᵥ u = u := by
  intro Hc A hA
  let _ : Nonempty V := hG.nonempty
  have hker : ∃ v : V → ℂ, v ≠ 0 ∧ A *ᵥ v = 0 :=
    exists_ne_zero_mulVec_one_sub_splineLowpassFilterC G m
  have hae := spgdaLimit_ae_ne_zero hG hA (distSymPrecondMatrixC_isDiag hG A c)
    (isUnit_distSymPrecondMatrixC hG A hc) (distSymPrecondMatrixC_dom hG A c) hker
  refine hae.mono fun x₀ hx₀ ↦ ⟨hx₀, ?_⟩
  have hAu := mulVec_spgdaLimit_eq_zero hG hA (distSymPrecondMatrixC_isDiag hG A c)
    (isUnit_distSymPrecondMatrixC hG A hc) (distSymPrecondMatrixC_dom hG A c)
    (Complex.ofReal ∘ x₀)
  dsimp only [A] at hAu
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hAu
  exact hAu.symm

end SplineLowpassFilter

/-! ### 3. Schur Norm $\|\mathbf{A}\|_{\mathcal{S}}$, `GDASchur`, and `SGDASchur` -/

section SchurNorm

variable {V 𝕜 : Type*} [Fintype V] [Nonempty V] [RCLike 𝕜]

/-- The Schur norm `‖A‖_S = max_{i ∈ V} P_A(i, i)` of a matrix `A` on a connected finite graph
`G`. -/
noncomputable def schurNorm {G : SimpleGraph V} (hG : G.Connected) (A : Matrix V V 𝕜) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (precondDiag G A (geodesicWidth hG A))

/-- Definitional expansion of `schurNorm`. -/
theorem schurNorm_def {G : SimpleGraph V} (hG : G.Connected) (A : Matrix V V 𝕜) :
    schurNorm hG A =
      Finset.univ.sup' Finset.univ_nonempty (precondDiag G A (geodesicWidth hG A)) :=
  rfl

/-- Every diagonal entry `precondDiag G A (geodesicWidth hG A) i` is bounded above by
`schurNorm hG A`. -/
theorem precondDiag_le_schurNorm {G : SimpleGraph V} (hG : G.Connected) (A : Matrix V V 𝕜)
    (i : V) :
    precondDiag G A (geodesicWidth hG A) i ≤ schurNorm hG A :=
  Finset.le_sup' (precondDiag G A (geodesicWidth hG A)) (Finset.mem_univ i)

/-- The Schur norm `schurNorm hG A` is always nonnegative. -/
theorem schurNorm_nonneg {G : SimpleGraph V} (hG : G.Connected) (A : Matrix V V 𝕜) :
    0 ≤ schurNorm hG A := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  exact (precondDiag_nonneg G A (geodesicWidth hG A) i₀).trans
    (precondDiag_le_schurNorm hG A i₀)

/-- Upper-bound characterization of `schurNorm`. -/
@[simp, grind =]
theorem schurNorm_le_iff {G : SimpleGraph V} (hG : G.Connected) (A : Matrix V V 𝕜) {c : ℝ} :
    schurNorm hG A ≤ c ↔ ∀ i : V, precondDiag G A (geodesicWidth hG A) i ≤ c := by
  simp [schurNorm_def]

/-- When `schurNorm hG A ≤ c`, every diagonal entry of the distributed preconditioner `Q_c` equals
`c`. -/
theorem distPrecondDiag_eq_of_schurNorm_le {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) {c : ℝ} (hc : schurNorm hG A ≤ c) (i : V) :
    distPrecondDiag G A (geodesicWidth hG A) c i = c := by
  rw [distPrecondDiag_def]
  exact max_eq_right ((precondDiag_le_schurNorm hG A i).trans hc)

/-- When `schurNorm hG A ≤ c`, `distPrecondMatrix hG A c` reduces to the scalar multiple `c • 1`.
-/
theorem distPrecondMatrix_eq_smul_one_of_schurNorm_le [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (A : Matrix V V 𝕜) {c : ℝ} (hc : schurNorm hG A ≤ c) :
    distPrecondMatrix hG A c = c • (1 : Matrix V V ℝ) := by
  rw [distPrecondMatrix_def]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [distPrecondDiag_eq_of_schurNorm_le hG A hc i]
  · simp [hij]

/-- When `schurNorm hG A ≤ c`, `distPrecondMatrixC hG A c` reduces to `(c : ℂ) • 1`. -/
theorem distPrecondMatrixC_eq_smul_one_of_schurNorm_le [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (A : Matrix V V ℂ) {c : ℝ} (hc : schurNorm hG A ≤ c) :
    distPrecondMatrixC hG A c = (c : ℂ) • (1 : Matrix V V ℂ) := by
  rw [distPrecondMatrixC_def]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [distPrecondDiag_eq_of_schurNorm_le hG A hc i]
  · simp [hij]

/-- `GDASchur` reduction: when `schurNorm hG A ≤ c` (in particular for `c = schurNorm hG A`),
one step of PGDA with preconditioner `distPrecondMatrixC hG A c` reduces to centralized gradient
descent `x ↦ (1 - ((c : ℂ)⁻¹ ^ 2) • (Aᴴ * A)) *ᵥ x`. -/
theorem pgdaStep_distPrecondMatrixC_of_schurNorm_le [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (A : Matrix V V ℂ) {c : ℝ} (hc : schurNorm hG A ≤ c) (x : V → ℂ) :
    pgdaStep (distPrecondMatrixC hG A c) A x =
      (1 - ((c : ℂ)⁻¹ ^ 2) • (Aᴴ * A)) *ᵥ x := by
  rw [pgdaStep_def, distPrecondMatrixC_eq_smul_one_of_schurNorm_le hG A hc]
  have hinv : ((c : ℂ) • (1 : Matrix V V ℂ))⁻¹ = (c : ℂ)⁻¹ • (1 : Matrix V V ℂ) := by
    by_cases hc0 : (c : ℂ) = 0
    · simp [hc0]
    · refine Matrix.inv_eq_left_inv ?_
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hc0, one_mul, one_smul]
  rw [hinv, smul_pow, one_pow, smul_mul_assoc, one_mul, smul_mul_assoc]

/-- `GDASchur` step identity at `c = schurNorm hG A`. -/
theorem pgdaStep_gdaSchur [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V ℂ) (x : V → ℂ) :
    pgdaStep (distPrecondMatrixC hG A (schurNorm hG A)) A x =
      (1 - ((schurNorm hG A : ℂ)⁻¹ ^ 2) • (Aᴴ * A)) *ᵥ x :=
  pgdaStep_distPrecondMatrixC_of_schurNorm_le hG A le_rfl x

/-- The `ω(A)`-hop row `ℓ¹` sum at every vertex `i` is bounded above by `schurNorm hG A`. -/
theorem symRowSum_le_schurNorm {G : SimpleGraph V} (hG : G.Connected) (A : Matrix V V 𝕜)
    (i : V) :
    ∑ j ∈ hopBall G i (geodesicWidth hG A), ‖A i j‖ ≤ schurNorm hG A := by
  have h1 : ∑ j ∈ hopBall G i (geodesicWidth hG A), ‖A i j‖ ≤
      precondDiag G A (geodesicWidth hG A) i := by
    rw [precondDiag_def]
    exact le_trans (le_max_right _ _)
      (Finset.le_sup' (f := fun k ↦ max (∑ j ∈ hopBall G k (geodesicWidth hG A), ‖A j k‖)
        (∑ j ∈ hopBall G k (geodesicWidth hG A), ‖A k j‖))
        (self_mem_hopBall G i (geodesicWidth hG A)))
  exact h1.trans (precondDiag_le_schurNorm hG A i)

/-- `SGDASchur` diagonal entry reduction: when `schurNorm hG A ≤ c` (in particular for
`c = schurNorm hG A`), every diagonal entry
`max (∑ j ∈ hopBall G i (geodesicWidth hG A), ‖A i j‖) c` of `Q_c^sym` equals `c`. -/
theorem max_symRowSum_eq_of_schurNorm_le {G : SimpleGraph V} (hG : G.Connected) (A : Matrix V V 𝕜)
    {c : ℝ} (hc : schurNorm hG A ≤ c) (i : V) :
    max (∑ j ∈ hopBall G i (geodesicWidth hG A), ‖A i j‖) c = c :=
  max_eq_right ((symRowSum_le_schurNorm hG A i).trans hc)

/-- When `schurNorm hG A ≤ c`, every diagonal entry of `distSymPrecondDiag` equals `c`. -/
theorem distSymPrecondDiag_eq_of_schurNorm_le {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) {c : ℝ} (hc : schurNorm hG A ≤ c) (i : V) :
    distSymPrecondDiag G A (geodesicWidth hG A) c i = c := by
  rw [distSymPrecondDiag_def]
  exact max_symRowSum_eq_of_schurNorm_le hG A hc i

/-- When `schurNorm hG A ≤ c`, `distSymPrecondMatrix hG A c` reduces to `c • 1`. -/
theorem distSymPrecondMatrix_eq_smul_one_of_schurNorm_le [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (A : Matrix V V 𝕜) {c : ℝ} (hc : schurNorm hG A ≤ c) :
    distSymPrecondMatrix hG A c = c • (1 : Matrix V V ℝ) := by
  rw [distSymPrecondMatrix_def]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [distSymPrecondDiag_eq_of_schurNorm_le hG A hc i]
  · simp [hij]

/-- When `schurNorm hG A ≤ c`, `distSymPrecondMatrixC hG A c` reduces to `(c : ℂ) • 1`. -/
theorem distSymPrecondMatrixC_eq_smul_one_of_schurNorm_le [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (A : Matrix V V ℂ) {c : ℝ} (hc : schurNorm hG A ≤ c) :
    distSymPrecondMatrixC hG A c = (c : ℂ) • (1 : Matrix V V ℂ) := by
  rw [distSymPrecondMatrixC_def]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [distSymPrecondDiag_eq_of_schurNorm_le hG A hc i]
  · simp [hij]

/-- `SGDASchur` reduction: when `schurNorm hG A ≤ c` (in particular for `c = schurNorm hG A`),
one step of SPGDA with preconditioner `distSymPrecondMatrixC hG A c` reduces to symmetric
gradient descent `x ↦ (1 - (c : ℂ)⁻¹ • A) *ᵥ x`. -/
theorem spgdaStep_distSymPrecondMatrixC_of_schurNorm_le [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (A : Matrix V V ℂ) {c : ℝ} (hc : schurNorm hG A ≤ c) (x : V → ℂ) :
    spgdaStep (distSymPrecondMatrixC hG A c) A x =
      (1 - (c : ℂ)⁻¹ • A) *ᵥ x := by
  rw [spgdaStep_def, distSymPrecondMatrixC_eq_smul_one_of_schurNorm_le hG A hc]
  have hinv : ((c : ℂ) • (1 : Matrix V V ℂ))⁻¹ = (c : ℂ)⁻¹ • (1 : Matrix V V ℂ) := by
    by_cases hc0 : (c : ℂ) = 0
    · simp [hc0]
    · refine Matrix.inv_eq_left_inv ?_
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hc0, one_mul, one_smul]
  rw [hinv, smul_mul_assoc, one_mul]

/-- `SGDASchur` step identity at `c = schurNorm hG A`. -/
theorem spgdaStep_sgdaSchur [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V ℂ) (x : V → ℂ) :
    spgdaStep (distSymPrecondMatrixC hG A (schurNorm hG A)) A x =
      (1 - (schurNorm hG A : ℂ)⁻¹ • A) *ᵥ x :=
  spgdaStep_distSymPrecondMatrixC_of_schurNorm_le hG A le_rfl x

end SchurNorm

/-! ### 4. Convergence Errors $\mathrm{CE}(n)$ and Normalized Residues $\mathrm{NR}(n)$ -/

section ConvergenceMetrics

variable {V 𝕜 : Type*} [Fintype V] [RCLike 𝕜]

/-- Euclidean `ℓ²` norm `‖x‖₂ = (∑ j ∈ V, ‖x j‖ ^ 2) ^ (1 / 2)` of a vector `x : V → 𝕜`. -/
noncomputable def vecL2Norm (x : V → 𝕜) : ℝ :=
  Real.sqrt (∑ j : V, ‖x j‖ ^ 2)

/-- Definitional expansion of `vecL2Norm`. -/
theorem vecL2Norm_def (x : V → 𝕜) :
    vecL2Norm x = Real.sqrt (∑ j : V, ‖x j‖ ^ 2) :=
  rfl

/-- `vecL2Norm x` is always nonnegative. -/
theorem vecL2Norm_nonneg (x : V → 𝕜) : 0 ≤ vecL2Norm x :=
  Real.sqrt_nonneg _

/-- `vecL2Norm 0 = 0`. -/
@[simp]
theorem vecL2Norm_zero : vecL2Norm (0 : V → 𝕜) = 0 := by
  simp [vecL2Norm_def]

/-- `vecL2Norm x = 0` if and only if `x = 0`. -/
theorem vecL2Norm_eq_zero_iff (x : V → 𝕜) : vecL2Norm x = 0 ↔ x = 0 := by
  rw [vecL2Norm_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [funext_iff]

/-- Homogeneity of `vecL2Norm`: `vecL2Norm (c • x) = ‖c‖ * vecL2Norm x`. -/
theorem vecL2Norm_smul (c : 𝕜) (x : V → 𝕜) :
    vecL2Norm (c • x) = ‖c‖ * vecL2Norm x := by
  rw [vecL2Norm_def, vecL2Norm_def]
  have hsum : ∑ j : V, ‖(c • x) j‖ ^ 2 = ‖c‖ ^ 2 * ∑ j : V, ‖x j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Unit-norm normalization `x / ‖x‖₂` of a vector `x : V → 𝕜`. -/
noncomputable def unitNormalize (x : V → 𝕜) : V → 𝕜 :=
  (vecL2Norm x : 𝕜)⁻¹ • x

/-- Definitional expansion of `unitNormalize`. -/
theorem unitNormalize_def (x : V → 𝕜) :
    unitNormalize x = (vecL2Norm x : 𝕜)⁻¹ • x :=
  rfl

/-- Every nonzero vector `x ≠ 0` has `vecL2Norm (unitNormalize x) = 1`. -/
theorem vecL2Norm_unitNormalize_eq_one {x : V → 𝕜} (hx : x ≠ 0) :
    vecL2Norm (unitNormalize x) = 1 := by
  have hne : vecL2Norm x ≠ 0 := mt (vecL2Norm_eq_zero_iff x).mp hx
  rw [unitNormalize_def, vecL2Norm_smul, norm_inv, RCLike.norm_ofReal,
    abs_of_nonneg (vecL2Norm_nonneg x)]
  exact inv_mul_cancel₀ hne

/-- Logarithmic convergence error `CE(x, u) = log₁₀ ‖x / ‖x‖₂ - u / ‖u‖₂‖₂`. -/
noncomputable def convergenceError (x u : V → 𝕜) : ℝ :=
  Real.logb 10 (vecL2Norm (unitNormalize x - unitNormalize u))

/-- Definitional expansion of `convergenceError`. -/
theorem convergenceError_def (x u : V → 𝕜) :
    convergenceError x u = Real.logb 10 (vecL2Norm (unitNormalize x - unitNormalize u)) :=
  rfl

/-- Logarithmic normalized residue `NR(A, x) = log₁₀ ‖A *ᵥ (x / ‖x‖₂)‖₂`. -/
noncomputable def normalizedResidue (A : Matrix V V 𝕜) (x : V → 𝕜) : ℝ :=
  Real.logb 10 (vecL2Norm (A *ᵥ unitNormalize x))

/-- Definitional expansion of `normalizedResidue`. -/
theorem normalizedResidue_def (A : Matrix V V 𝕜) (x : V → 𝕜) :
    normalizedResidue A x = Real.logb 10 (vecL2Norm (A *ᵥ unitNormalize x)) :=
  rfl

private lemma continuous_vecL2Norm : Continuous (vecL2Norm : (V → 𝕜) → ℝ) := by
  unfold vecL2Norm
  fun_prop

/-- If `x n → u` with `u ≠ 0`, then the normalized sequence `unitNormalize (x n)` converges to
`unitNormalize u`. -/
theorem tendsto_unitNormalize_of_tendsto {x : ℕ → V → 𝕜} {u : V → 𝕜}
    (hx : Filter.Tendsto x Filter.atTop (nhds u)) (hu : u ≠ 0) :
    Filter.Tendsto (fun n ↦ unitNormalize (x n)) Filter.atTop (nhds (unitNormalize u)) := by
  have hnorm_ne : (vecL2Norm u : 𝕜) ≠ 0 := by
    rw [ne_eq, RCLike.ofReal_eq_zero]
    exact mt (vecL2Norm_eq_zero_iff u).mp hu
  have hcont_ofReal : ContinuousAt (fun y : V → 𝕜 ↦ (vecL2Norm y : 𝕜)) u :=
    (RCLike.continuous_ofReal (K := 𝕜)).continuousAt.comp
      (continuous_vecL2Norm.continuousAt (x := u))
  have hcont_inv : ContinuousAt (fun y : V → 𝕜 ↦ (vecL2Norm y : 𝕜)⁻¹) u :=
    hcont_ofReal.inv₀ hnorm_ne
  have hcont_unit : ContinuousAt (unitNormalize : (V → 𝕜) → V → 𝕜) u :=
    hcont_inv.smul continuousAt_id
  exact hcont_unit.tendsto.comp hx

/-- If `x n → u` with `u ≠ 0`, then `vecL2Norm (unitNormalize (x n) - unitNormalize u) → 0`. -/
theorem tendsto_vecL2Norm_unitNormalize_sub_zero {x : ℕ → V → 𝕜} {u : V → 𝕜}
    (hx : Filter.Tendsto x Filter.atTop (nhds u)) (hu : u ≠ 0) :
    Filter.Tendsto (fun n ↦ vecL2Norm (unitNormalize (x n) - unitNormalize u))
      Filter.atTop (nhds 0) := by
  have hcont : Continuous (fun y : V → 𝕜 ↦ vecL2Norm (y - unitNormalize u)) :=
    continuous_vecL2Norm.comp (continuous_id.sub continuous_const)
  have htend : Filter.Tendsto (fun n ↦ vecL2Norm (unitNormalize (x n) - unitNormalize u))
      Filter.atTop (nhds (vecL2Norm (unitNormalize u - unitNormalize u))) :=
    (hcont.continuousAt (x := unitNormalize u)).tendsto.comp
      (tendsto_unitNormalize_of_tendsto hx hu)
  rwa [sub_self, vecL2Norm_zero] at htend

/-- If `A *ᵥ u = 0` with `u ≠ 0` and `x n → u`, then `vecL2Norm (A *ᵥ unitNormalize (x n)) → 0`.
-/
theorem tendsto_vecL2Norm_mulVec_unitNormalize_zero (A : Matrix V V 𝕜) {x : ℕ → V → 𝕜}
    {u : V → 𝕜} (hAu : A *ᵥ u = 0) (hu : u ≠ 0)
    (hx : Filter.Tendsto x Filter.atTop (nhds u)) :
    Filter.Tendsto (fun n ↦ vecL2Norm (A *ᵥ unitNormalize (x n))) Filter.atTop (nhds 0) := by
  have hAu_unit : A *ᵥ unitNormalize u = 0 := by
    rw [unitNormalize_def, Matrix.mulVec_smul, hAu, smul_zero]
  have hcont_mul : Continuous (fun y : V → 𝕜 ↦ A *ᵥ y) := by
    rw [continuous_pi_iff]
    intro i
    simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply]
    fun_prop
  have hcont_res : Continuous (fun y : V → 𝕜 ↦ vecL2Norm (A *ᵥ y)) :=
    continuous_vecL2Norm.comp hcont_mul
  have htend : Filter.Tendsto (fun n ↦ vecL2Norm (A *ᵥ unitNormalize (x n)))
      Filter.atTop (nhds (vecL2Norm (A *ᵥ unitNormalize u))) :=
    (hcont_res.continuousAt (x := unitNormalize u)).tendsto.comp
      (tendsto_unitNormalize_of_tendsto hx hu)
  rwa [hAu_unit, vecL2Norm_zero] at htend

end ConvergenceMetrics

/-! ### 5. Concrete Non-Degenerate 4-Cycle Proximity Witness on $[0, 1]^2$ -/

section SquareCycleWitness

/-- Four vertices placed at `(0, 0)`, `(3/5, 0)`, `(3/5, 3/5)`, and `(0, 3/5)` in `[0, 1]^2`. -/
noncomputable def squareCycleVertices : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0]
  | 1 => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3 / 5, 0]
  | 2 => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3 / 5, 3 / 5]
  | 3 => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 3 / 5]

/-- Every vertex of `squareCycleVertices` lies in `[0, 1]^2`. -/
theorem squareCycleVertices_inUnitSquare (i : Fin 4) :
    InUnitSquare (squareCycleVertices i) := by
  fin_cases i <;> simp [inUnitSquare_iff, squareCycleVertices] <;> norm_num

private lemma dist_sq_euclid2 (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma proximityGraph_squareCycle_adj_iff_sq {i j : Fin 4} (hij : i ≠ j) :
    (proximityGraph squareCycleVertices).Adj i j ↔
      (squareCycleVertices i 0 - squareCycleVertices j 0) ^ 2 +
        (squareCycleVertices i 1 - squareCycleVertices j 1) ^ 2 ≤ 1 / 2 := by
  rw [proximityGraph_adj_iff squareCycleVertices hij, Fintype.card_fin]
  have hsq : dist (squareCycleVertices i) (squareCycleVertices j) ^ 2 =
      (squareCycleVertices i 0 - squareCycleVertices j 0) ^ 2 +
        (squareCycleVertices i 1 - squareCycleVertices j 1) ^ 2 :=
    dist_sq_euclid2 _ _
  have hhalf : (2 : ℝ) / ((4 : ℕ) : ℝ) = 1 / 2 := by norm_num
  rw [hhalf]
  constructor
  · intro h
    calc (squareCycleVertices i 0 - squareCycleVertices j 0) ^ 2 +
          (squareCycleVertices i 1 - squareCycleVertices j 1) ^ 2
        = dist (squareCycleVertices i) (squareCycleVertices j) ^ 2 := hsq.symm
      _ ≤ (Real.sqrt (1 / 2)) ^ 2 := pow_le_pow_left₀ dist_nonneg h 2
      _ = 1 / 2 := Real.sq_sqrt (by norm_num)
  · intro h
    rw [← Real.sqrt_sq dist_nonneg, hsq]
    exact Real.sqrt_le_sqrt h

/-- Adjacency `0 ~ 1` in `proximityGraph squareCycleVertices`. -/
theorem proximityGraph_squareCycleVertices_adj_01 :
    (proximityGraph squareCycleVertices).Adj 0 1 :=
  (proximityGraph_squareCycle_adj_iff_sq (by decide)).mpr (by norm_num [squareCycleVertices])

/-- Adjacency `1 ~ 2` in `proximityGraph squareCycleVertices`. -/
theorem proximityGraph_squareCycleVertices_adj_12 :
    (proximityGraph squareCycleVertices).Adj 1 2 :=
  (proximityGraph_squareCycle_adj_iff_sq (by decide)).mpr (by norm_num [squareCycleVertices])

/-- Adjacency `2 ~ 3` in `proximityGraph squareCycleVertices`. -/
theorem proximityGraph_squareCycleVertices_adj_23 :
    (proximityGraph squareCycleVertices).Adj 2 3 :=
  (proximityGraph_squareCycle_adj_iff_sq (by decide)).mpr (by norm_num [squareCycleVertices])

/-- Adjacency `3 ~ 0` in `proximityGraph squareCycleVertices`. -/
theorem proximityGraph_squareCycleVertices_adj_30 :
    (proximityGraph squareCycleVertices).Adj 3 0 :=
  (proximityGraph_squareCycle_adj_iff_sq (by decide)).mpr (by norm_num [squareCycleVertices])

/-- Non-adjacency `¬ Adj 0 2` in `proximityGraph squareCycleVertices` (non-complete 4-cycle). -/
theorem proximityGraph_squareCycleVertices_not_adj_02 :
    ¬ (proximityGraph squareCycleVertices).Adj 0 2 := by
  rw [proximityGraph_squareCycle_adj_iff_sq (by decide)]
  norm_num [squareCycleVertices]

/-- Non-adjacency `¬ Adj 1 3` in `proximityGraph squareCycleVertices` (non-complete 4-cycle). -/
theorem proximityGraph_squareCycleVertices_not_adj_13 :
    ¬ (proximityGraph squareCycleVertices).Adj 1 3 := by
  rw [proximityGraph_squareCycle_adj_iff_sq (by decide)]
  norm_num [squareCycleVertices]

/-- The 4-cycle proximity graph `proximityGraph squareCycleVertices` is connected. -/
theorem proximityGraph_squareCycleVertices_connected :
    (proximityGraph squareCycleVertices).Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have hreach0 : ∀ w : Fin 4, (proximityGraph squareCycleVertices).Reachable 0 w := by
    intro w
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact proximityGraph_squareCycleVertices_adj_01.reachable
    · exact proximityGraph_squareCycleVertices_adj_01.reachable.trans
        proximityGraph_squareCycleVertices_adj_12.reachable
    · exact proximityGraph_squareCycleVertices_adj_30.symm.reachable
  exact (hreach0 u).symm.trans (hreach0 v)

private lemma squareCycle_adj_iff (a b : Fin 4) :
    (proximityGraph squareCycleVertices).Adj a b ↔ b = a + 1 ∨ b = a + 3 := by
  fin_cases a <;> fin_cases b <;>
    simp [proximityGraph_squareCycle_adj_iff_sq, squareCycleVertices] <;> norm_num

private lemma squareCycle_degree_eq_two (u : Fin 4) :
    (proximityGraph squareCycleVertices).degree u = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (proximityGraph squareCycleVertices).neighborFinset u = {u + 1, u + 3} := by
    ext z
    simp [SimpleGraph.mem_neighborFinset, squareCycle_adj_iff u z]
  have hne : u + 1 ≠ u + 3 := by
    fin_cases u <;> decide
  rw [hset, Finset.card_pair hne]

/-- Joint non-vacuity witness on the connected 4-cycle proximity graph in `[0, 1]^2` for the
2nd-order lowpass spline filter (`c = 1 / 100`), verifying all PGDA hypotheses and the kernel
eigenvector `1`. -/
theorem splineLowpass_squareCycle_joint_witness :
    let G := proximityGraph squareCycleVertices
    let hG := proximityGraph_squareCycleVertices_connected
    let A : Matrix (Fin 4) (Fin 4) ℂ := 1 - (splineLowpassFilter G 2).map Complex.ofReal
    let c : ℝ := 1 / 100
    0 < c ∧
    A.PosSemidef ∧
    IsUnit (distPrecondMatrixC hG A c) ∧
    (distPrecondMatrixC hG A c - precondMatrixC hG A).PosSemidef ∧
    IsUnit (distSymPrecondMatrixC hG A c) ∧
    (distSymPrecondMatrixC hG A c - A).PosSemidef ∧
    (fun _ : Fin 4 ↦ (1 : ℂ)) ≠ 0 ∧
    A *ᵥ (fun _ : Fin 4 ↦ (1 : ℂ)) = 0 := by
  intro G hG A c
  have hA : A.PosSemidef := posSemidef_one_sub_splineLowpassFilterC G 2
  refine ⟨by norm_num, hA,
    isUnit_distPrecondMatrixC hG A (by norm_num),
    posSemidef_distPrecondMatrixC_sub hG A c,
    isUnit_distSymPrecondMatrixC hG A (by norm_num),
    posSemidef_distSymPrecondMatrixC_sub hG hA c,
    fun h ↦ by simpa using congr_fun h 0, ?_⟩
  have hsqrt_vec : (fun u : Fin 4 ↦ Real.sqrt (G.degree u)) =
      Real.sqrt 2 • (fun _ : Fin 4 ↦ (1 : ℝ)) := by
    ext u
    simp [G, squareCycle_degree_eq_two u]
  have hnormLap1 : G.normLapMatrix *ᵥ (fun _ : Fin 4 ↦ (1 : ℝ)) = 0 := by
    have h0 := G.normLapMatrix_mulVec_sqrtDeg_eq_zero
    rw [hsqrt_vec, Matrix.mulVec_smul] at h0
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    exact (smul_eq_zero.mp h0).resolve_left hne
  have hspln1 : splineLowpassFilter G 2 *ᵥ (fun _ : Fin 4 ↦ (1 : ℝ)) = fun _ ↦ 1 :=
    splineLowpassFilter_mulVec_eq_self_of_normLap_zero G hnormLap1 2
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  ext i
  have hi := congr_fun hspln1 i
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Matrix.map_apply,
    mul_one] at hi ⊢
  exact_mod_cast hi.symm

end SquareCycleWitness

end Papers.arxiv_2011_11223
