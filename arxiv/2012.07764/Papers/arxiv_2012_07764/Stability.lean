module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Guigues, "Concerning Iterative
   Graph Normalization and Maximum Weight Independent Sets", arXiv:2012.07764 (v1),
   https://arxiv.org/abs/2012.07764. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Papers.arxiv_2012_07764.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Order.Filter.Finite

/-!
# Iterative Graph Normalization: Jacobian, Spectrum, Attractivity, and Repulsion

Local stability of $\mathcal{N}_{G,h}$ around independent sets (`arXiv:2012.07764v1`, §5.3.2 &
Appendix): Jacobian formula, MIS spectral radius, attractivity & quadratic convergence, $K_2$ and
$P_3$ counterexamples, and non-maximal independent set repulsion.

## Main declarations
* `actGraphNormJacobian`, `hasFDerivAt_actGraphNorm`, `toLin'_actGraphNormJacobian_ones_eq_fderiv`,
  `actGraphNormJacobian_ones`, `actGraphNormJacobian_spectralRadius_of_mis`: Jacobian matrix,
  Fréchet bridge, weighted Laplacian identity, and MIS spectral radius `h'(0) / subsetDensity G S`.
* `mis_attractive_of_deriv_zero_lt_density`, `mis_attractive_of_deriv_zero_lt_one`,
  `P3_mis_spectral_stability`: MIS local attractivity criteria.
* `mis_off_support_quadratic_and_two_step_quadratic`, `not_one_step_quadratic_K2_sq`,
  `not_two_step_quadratic_K2_rpow`: repaired quadratic convergence and `K_2` counterexamples.
* `non_maximal_isIndepSet_unstable`, `not_tendsto_non_maximal_isIndepSet`,
  `P3_boundary_converges_to_non_maximal`, `P3_jacobian_trace_bounded_along_curve`:
  non-maximal repulsion and `P_3` boundary/trace counterexamples.

## Source correspondence
* `IterativeGraphNormalization.tex` §5.3.2 (L889--1041), Appendix L2008--2096
  (`\ref{ref_thmisspectralradius}`, `\ref{ref_coro_attraction}`, `\ref{ref_thnmisrepulsive}`).

## Formalization Notes
* `\ref{ref_coro_attraction}` (3): single-step (`h = t^2`) and 2-step (`h = t^{5/4}`) quadratic
  convergence fail on `K_2`; repaired under `h(t) = O(t^2)` near `0` and Lipschitz near `1`.
* `\ref{ref_thnmisrepulsive}`: boundary points `![1, δ, 0]` on `P_3` converge to non-maximal `{0}`
  and `Tr(J)` stays bounded along `![0, δ^2, δ]`; repaired via `x > 0` perturbations & `x_{i₀} > 0`.
-/

namespace Papers.arxiv_2012_07764
public section
open SimpleGraph Matrix
open scoped NNReal ENNReal

section Jacobian
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Jacobian matrix `J(x) = H(x) * (W(x) - diagonal x * A)` of `actGraphNorm G h` at `x`. -/
noncomputable def actGraphNormJacobian (G : SimpleGraph V) [DecidableRel G.Adj]
    (h' : ℝ → ℝ) (x : V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun i ↦ h' (graphNorm G x i) / ((shiftedAdjMatrix G *ᵥ x) i) ^ 2) *
    (Matrix.diagonal (fun i ↦ (G.adjMatrix ℝ *ᵥ x) i) - Matrix.diagonal x * G.adjMatrix ℝ)

theorem actGraphNormJacobian_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (h' : ℝ → ℝ) (x : V → ℝ) :
    actGraphNormJacobian G h' x =
      Matrix.diagonal (fun i ↦ h' (graphNorm G x i) / ((shiftedAdjMatrix G *ᵥ x) i) ^ 2) *
        (Matrix.diagonal (fun i ↦ (G.adjMatrix ℝ *ᵥ x) i) -
          Matrix.diagonal x * G.adjMatrix ℝ) := by unfold actGraphNormJacobian; rfl

/-- Diagonal entry `J_{ii}(x)` of `actGraphNormJacobian`. -/
theorem actGraphNormJacobian_apply_self (G : SimpleGraph V) [DecidableRel G.Adj]
    (h' : ℝ → ℝ) (x : V → ℝ) (i : V) :
    actGraphNormJacobian G h' x i i = h' (graphNorm G x i) * (∑ j ∈ G.neighborFinset i, x j) /
      (x i + ∑ j ∈ G.neighborFinset i, x j) ^ 2 := by
  rw [actGraphNormJacobian_def, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.diagonal_apply_eq,
    Matrix.diagonal_mul, SimpleGraph.adjMatrix_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h (G.loopless.irrefl i), mul_zero, sub_zero,
    SimpleGraph.adjMatrix_mulVec_apply, shiftedAdjMatrix_mulVec_apply]; ring

/-- Off-diagonal entry `J_{ij}(x)` (`i ≠ j`) of `actGraphNormJacobian`. -/
theorem actGraphNormJacobian_apply_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    (h' : ℝ → ℝ) (x : V → ℝ) {i j : V} (hij : i ≠ j) :
    actGraphNormJacobian G h' x i j = h' (graphNorm G x i) *
      (-x i * (if G.Adj i j then 1 else 0)) / (x i + ∑ k ∈ G.neighborFinset i, x k) ^ 2 := by
  rw [actGraphNormJacobian_def, Matrix.diagonal_mul, Matrix.sub_apply,
    Matrix.diagonal_apply_ne _ hij, zero_sub, Matrix.diagonal_mul,
    SimpleGraph.adjMatrix_apply, shiftedAdjMatrix_mulVec_apply]; ring

/-- At `1`, `actGraphNormJacobian G h' 1` is a diagonally weighted Laplacian `H(1) * L(G)`. -/
theorem actGraphNormJacobian_ones (G : SimpleGraph V) [DecidableRel G.Adj] (h' : ℝ → ℝ) :
    actGraphNormJacobian G h' 1 = Matrix.diagonal (fun i ↦
      h' (1 / ((G.degree i : ℝ) + 1)) / ((G.degree i : ℝ) + 1) ^ 2) * G.lapMatrix ℝ := by
  rw [actGraphNormJacobian_def]; change _ = _ * (G.degMatrix ℝ - G.adjMatrix ℝ)
  rw [show Matrix.diagonal (fun i ↦ (G.adjMatrix ℝ *ᵥ (1 : V → ℝ)) i) = G.degMatrix ℝ from by
      ext i j; simp [Matrix.diagonal_apply, SimpleGraph.degMatrix,
        SimpleGraph.adjMatrix_mulVec_apply, SimpleGraph.card_neighborFinset_eq_degree],
    show Matrix.diagonal (1 : V → ℝ) = 1 from by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply], one_mul]
  congr 1; ext i j; simp [Matrix.diagonal_apply, shiftedAdjMatrix_mulVec_apply, graphNorm_apply,
    SimpleGraph.card_neighborFinset_eq_degree, add_comm]

/-- Fréchet differentiability of `actGraphNorm G h` at normalizable `x` when `h` is
differentiable at every `graphNorm G x i`. -/
theorem hasFDerivAt_actGraphNorm (G : SimpleGraph V) [DecidableRel G.Adj] {h h' : ℝ → ℝ}
    {x : V → ℝ} (hx : IsNormalizable G x)
    (hh : ∀ i, HasDerivAt h (h' (graphNorm G x i)) (graphNorm G x i)) :
    HasFDerivAt (actGraphNorm G h)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (actGraphNormJacobian G h' x))) x := by
  refine hasFDerivAt_pi'.mpr fun i ↦ ?_
  let pr (j : V) : (V → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let den := x i + ∑ j ∈ G.neighborFinset i, x j
  have hden_ne : den ≠ 0 := (((isNormalizable_iff G x).mp hx).2 i).ne'
  have hpr (j : V) := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : V ↦ ℝ) j x
  have hquot : HasFDerivAt (fun y : V → ℝ ↦ graphNorm G y i)
      (x i • (-(den ^ 2)⁻¹ • (pr i + ∑ j ∈ G.neighborFinset i, pr j)) + den⁻¹ • pr i) x := by
    rw [show (fun y : V → ℝ ↦ graphNorm G y i) =
      fun y ↦ y i * (y i + ∑ j ∈ G.neighborFinset i, y j)⁻¹ from by
        ext y; rw [graphNorm_apply, div_eq_mul_inv]]
    exact (hpr i).mul ((hasDerivAt_inv hden_ne).comp_hasFDerivAt x
      ((hpr i).add (HasFDerivAt.fun_sum fun j _ ↦ hpr j)))
  rw [show (fun y : V → ℝ ↦ actGraphNorm G h y i) = h ∘ fun y ↦ graphNorm G y i from by
    ext y; rw [actGraphNorm_apply]; rfl]
  refine ((hh i).comp_hasFDerivAt x hquot).congr_fderiv ?_; ext v
  simp only [pr, ContinuousLinearMap.comp_apply, smul_apply, add_apply,
    ContinuousLinearMap.proj_apply, sum_apply, smul_eq_mul]
  change _ = (actGraphNormJacobian G h' x *ᵥ v) i
  rw [actGraphNormJacobian_def, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
    Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal, SimpleGraph.adjMatrix_mulVec_apply,
    SimpleGraph.adjMatrix_mulVec_apply, shiftedAdjMatrix_mulVec_apply]
  dsimp [den] at *; field_simp [hden_ne]; ring

/-- For unactivated graph normalization (`h = id`, `h' = 1`), `Matrix.toLin'` of
`actGraphNormJacobian` equals `(fderiv ℝ (graphNorm G) x).toLinearMap`. -/
theorem toLin'_actGraphNormJacobian_ones_eq_fderiv (G : SimpleGraph V) [DecidableRel G.Adj]
    {x : V → ℝ} (hx : IsNormalizable G x) :
    Matrix.toLin' (actGraphNormJacobian G (fun _ ↦ 1) x) =
      (fderiv ℝ (graphNorm G) x).toLinearMap := by
  have hact : actGraphNorm G id = graphNorm G := by ext y i; simp [actGraphNorm_apply]
  have hf := hasFDerivAt_actGraphNorm G (h := id) (h' := fun _ ↦ 1) hx
    (fun i ↦ hasDerivAt_id (graphNorm G x i))
  rw [hact] at hf; rw [hf.fderiv]; rfl

end Jacobian

section MISSpectrum

private lemma subsetDensity_pos_of_mis {V : Type*} [Finite V] {G : SimpleGraph V} {S : Set V}
    (hmax : Maximal G.IsIndepSet S) (hne : (Sᶜ).Nonempty) : 0 < subsetDensity G S := by
  rw [← supp_indVec S]; exact (isNormalizable_iff_subsetDensity_pos (indVec_nonneg S)
    (by simpa [supp_indVec] using hne)).mp
    ((isNormalizable_indVec_iff_maximal_isIndepSet hmax.prop).mpr hmax)

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma neighbor_mem_filter_nonempty_of_notMem {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} [DecidablePred (· ∈ S)] (hmax : Maximal G.IsIndepSet S) {i : V} (hi : i ∉ S) :
    (G.neighborFinset i ∩ Finset.univ.filter (· ∈ S)).Nonempty := by
  rcases ((isNormalizable_def G _).mp
    ((isNormalizable_indVec_iff_maximal_isIndepSet hmax.prop).mpr hmax)).2 i with
      hp | ⟨j, hij, hp⟩
  · simp [indVec_apply_notMem hi] at hp
  · have hj : j ∈ S := by by_contra hjS; simp [indVec_apply_notMem hjS] at hp
    exact ⟨j, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset i j).mpr hij, by simp [hj]⟩⟩

omit [DecidableEq V] in
private lemma sum_neighbor_indVec_of_mem {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} (hS : G.IsIndepSet S) {i : V} (hi : i ∈ S) :
    ∑ j ∈ G.neighborFinset i, indVec S j = 0 :=
  Finset.sum_eq_zero fun j hj ↦ indVec_apply_notMem fun hjS ↦
    have hadj := (G.mem_neighborFinset i j).mp hj; hS hi hjS (G.ne_of_adj hadj) hadj

private lemma sum_neighbor_indVec_of_notMem {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} [DecidablePred (· ∈ S)] (i : V) :
    ∑ j ∈ G.neighborFinset i, indVec S j =
      ((G.neighborFinset i ∩ Finset.univ.filter (· ∈ S)).card : ℝ) := by
  rw [Finset.sum_congr rfl (fun j _ ↦ by by_cases hj : j ∈ S <;> simp [hj] :
    ∀ j ∈ G.neighborFinset i, indVec S j = if j ∈ Finset.univ.filter (· ∈ S) then 1 else 0),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.filter_mem_eq_inter, Finset.inter_comm]

/-- Diagonal entry of `actGraphNormJacobian G h' (indVec S)` for `i ∈ S` is `0`. -/
theorem actGraphNormJacobian_indVec_mem_self (G : SimpleGraph V) [DecidableRel G.Adj]
    (h' : ℝ → ℝ) {S : Set V} (hS : G.IsIndepSet S) {i : V} (hi : i ∈ S) :
    actGraphNormJacobian G h' (indVec S) i i = 0 := by
  rw [actGraphNormJacobian_apply_self, sum_neighbor_indVec_of_mem hS hi]; simp

/-- Upper-left block `(i ∈ S, j ∈ S)` of `actGraphNormJacobian G h' (indVec S)` vanishes. -/
theorem actGraphNormJacobian_indVec_mem_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    (h' : ℝ → ℝ) {S : Set V} (hS : G.IsIndepSet S) {i j : V} (hi : i ∈ S) (hj : j ∈ S) :
    actGraphNormJacobian G h' (indVec S) i j = 0 := by
  by_cases hij : i = j
  · subst hij; exact actGraphNormJacobian_indVec_mem_self G h' hS hi
  · rw [actGraphNormJacobian_apply_ne G h' (indVec S) hij]; simp [fun hadj ↦ hS hi hj hij hadj]

/-- Upper-right block `(i ∈ S, j ∉ S)` of `actGraphNormJacobian G h' (indVec S)`. -/
theorem actGraphNormJacobian_indVec_mem_notMem (G : SimpleGraph V) [DecidableRel G.Adj]
    (h' : ℝ → ℝ) {S : Set V} (hS : G.IsIndepSet S) {i j : V} (hi : i ∈ S) (hj : j ∉ S) :
    actGraphNormJacobian G h' (indVec S) i j = -h' 1 * (if G.Adj i j then 1 else 0) := by
  rw [actGraphNormJacobian_apply_ne G h' (indVec S) (fun (hij : i = j) ↦ hj (hij ▸ hi)),
    graphNorm_apply, sum_neighbor_indVec_of_mem hS hi, indVec_apply_mem hi]; norm_num

/-- Diagonal entry of `actGraphNormJacobian G h' (indVec S)` for `i ∉ S`. -/
theorem actGraphNormJacobian_indVec_notMem_self (G : SimpleGraph V) [DecidableRel G.Adj]
    (h' : ℝ → ℝ) {S : Set V} [DecidablePred (· ∈ S)] (hmax : Maximal G.IsIndepSet S)
    {i : V} (hi : i ∉ S) :
    actGraphNormJacobian G h' (indVec S) i i =
      h' 0 / ((G.neighborFinset i ∩ Finset.univ.filter (· ∈ S)).card : ℝ) := by
  have hpos : (0 : ℝ) < (G.neighborFinset i ∩ Finset.univ.filter (· ∈ S)).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (neighbor_mem_filter_nonempty_of_notMem hmax hi))
  rw [actGraphNormJacobian_apply_self, graphNorm_apply, indVec_apply_notMem hi, zero_div,
    sum_neighbor_indVec_of_notMem, zero_add]; field_simp [hpos.ne']

/-- Off-diagonal entry in row `i ∉ S` of `actGraphNormJacobian G h' (indVec S)` vanishes. -/
theorem actGraphNormJacobian_indVec_notMem_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    (h' : ℝ → ℝ) {S : Set V} {i j : V} (hi : i ∉ S) (hij : i ≠ j) :
    actGraphNormJacobian G h' (indVec S) i j = 0 := by
  rw [actGraphNormJacobian_apply_ne G h' (indVec S) hij, indVec_apply_notMem hi]; simp

/-- Lower-left block `(i ∉ S, j ∈ S)` of `actGraphNormJacobian G h' (indVec S)` vanishes. -/
theorem actGraphNormJacobian_indVec_notMem_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    (h' : ℝ → ℝ) {S : Set V} {i j : V} (hi : i ∉ S) (hj : j ∈ S) :
    actGraphNormJacobian G h' (indVec S) i j = 0 :=
  actGraphNormJacobian_indVec_notMem_ne G h' hi (fun h ↦ hi (h ▸ hj))

/-- Characteristic polynomial of `actGraphNormJacobian G h' (indVec S)` at an MIS `S`. -/
theorem actGraphNormJacobian_charpoly_of_mis (G : SimpleGraph V) [DecidableRel G.Adj]
    (h' : ℝ → ℝ) {S : Set V} [DecidablePred (· ∈ S)] (hmax : Maximal G.IsIndepSet S) :
    (actGraphNormJacobian G h' (indVec S)).charpoly =
      Polynomial.X ^ (Finset.univ.filter (· ∈ S)).card *
        ∏ i ∈ Finset.univ.filter (· ∉ S), (Polynomial.X - Polynomial.C
          (h' 0 / ((G.neighborFinset i ∩ Finset.univ.filter (· ∈ S)).card : ℝ))) := by
  classical
  let e : V ≃ {i : V // i ∈ S} ⊕ {i : V // i ∉ S} := (Equiv.sumCompl (· ∈ S)).symm
  let J := actGraphNormJacobian G h' (indVec S)
  let M₁₂ : Matrix {i : V // i ∈ S} {i : V // i ∉ S} ℝ := fun i j ↦ J i.1 j.1
  let d : {i : V // i ∉ S} → ℝ :=
    fun i ↦ h' 0 / ((G.neighborFinset i.1 ∩ Finset.univ.filter (· ∈ S)).card : ℝ)
  have hblocks : Matrix.reindex e e J = Matrix.fromBlocks 0 M₁₂ 0 (Matrix.diagonal d) := by
    ext (i | i) (j | j)
    · exact actGraphNormJacobian_indVec_mem_mem G h' hmax.prop i.prop j.prop
    · rfl
    · exact actGraphNormJacobian_indVec_notMem_mem G h' i.prop j.prop
    · dsimp [e, J, d]; by_cases hij : i = j
      · subst hij; simp [actGraphNormJacobian_indVec_notMem_self G h' hmax i.prop]
      · simp [hij, actGraphNormJacobian_indVec_notMem_ne G h' i.prop (Subtype.coe_ne_coe.mpr hij)]
  rw [← Matrix.charpoly_reindex e J, hblocks, Matrix.charpoly_fromBlocks_zero₂₁,
    Matrix.charpoly_zero, Matrix.charpoly_diagonal, Fintype.card_subtype]
  exact congr_arg _ (Finset.prod_subtype (Finset.univ.filter (· ∉ S)) (p := (· ∉ S))
    (fun _ ↦ by simp) fun i ↦ Polynomial.X - Polynomial.C
      (h' 0 / ((G.neighborFinset i ∩ Finset.univ.filter (· ∈ S)).card : ℝ))).symm

omit [Fintype V] [DecidableEq V] in
private lemma nonempty_of_mis_compl_nonempty {G : SimpleGraph V}
    {S : Set V} (hmax : Maximal G.IsIndepSet S) (hne : (Sᶜ).Nonempty) : S.Nonempty := by
  by_contra hS; rw [Set.not_nonempty_iff_eq_empty] at hS; subst hS; obtain ⟨i, hi⟩ := hne
  exact hi (hmax.2 (fun _ ha _ hb hab ↦ by
    simp only [Set.mem_singleton_iff] at ha hb; exact absurd (ha.trans hb.symm) hab)
    (Set.empty_subset _) (Set.mem_singleton i))

private lemma charpoly_ne_zero_of_mis (G : SimpleGraph V) [DecidableRel G.Adj]
    (h' : ℝ → ℝ) {S : Set V} (hmax : Maximal G.IsIndepSet S) :
    (actGraphNormJacobian G h' (indVec S)).charpoly ≠ 0 := by
  classical
  rw [actGraphNormJacobian_charpoly_of_mis G h' hmax]
  exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)

/-- Exact eigenvalues (`charpoly.roots`) of `actGraphNormJacobian G h' (indVec S)` when
`S ≠ Set.univ`. -/
theorem actGraphNormJacobian_roots_charpoly_of_mis (G : SimpleGraph V) [DecidableRel G.Adj]
    (h' : ℝ → ℝ) {S : Set V} [DecidablePred (· ∈ S)] (hmax : Maximal G.IsIndepSet S)
    (hne : (Sᶜ).Nonempty) (r : ℝ) :
    r ∈ (actGraphNormJacobian G h' (indVec S)).charpoly.roots ↔ r = 0 ∨ ∃ i ∉ S,
      r = h' 0 / ((G.neighborFinset i ∩ Finset.univ.filter (· ∈ S)).card : ℝ) := by
  have ⟨s, hs⟩ := nonempty_of_mis_compl_nonempty hmax hne
  have hcard : (Finset.univ.filter (· ∈ S)).card ≠ 0 :=
    (Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩).ne'
  rw [Polynomial.mem_roots (charpoly_ne_zero_of_mis G h' hmax), Polynomial.IsRoot.def,
    actGraphNormJacobian_charpoly_of_mis G h' hmax, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_prod, mul_eq_zero, pow_eq_zero_iff hcard,
    Finset.prod_eq_zero_iff]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero,
    Finset.mem_filter, Finset.mem_univ, true_and]

/-- Exact real spectrum of `actGraphNormJacobian G h' (indVec S)` when `S ≠ Set.univ`. -/
theorem actGraphNormJacobian_spectrum_of_mis (G : SimpleGraph V) [DecidableRel G.Adj]
    (h' : ℝ → ℝ) {S : Set V} [DecidablePred (· ∈ S)] (hmax : Maximal G.IsIndepSet S)
    (hne : (Sᶜ).Nonempty) (r : ℝ) :
    r ∈ spectrum ℝ (actGraphNormJacobian G h' (indVec S)) ↔ r = 0 ∨ ∃ i ∉ S,
      r = h' 0 / ((G.neighborFinset i ∩ Finset.univ.filter (· ∈ S)).card : ℝ) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    ← Polynomial.mem_roots (charpoly_ne_zero_of_mis G h' hmax)]
  exact actGraphNormJacobian_roots_charpoly_of_mis G h' hmax hne r

/-- Exact real spectrum of `actGraphNormJacobian G h' (indVec Set.univ)` when `Nonempty V`. -/
theorem actGraphNormJacobian_spectrum_of_mis_univ (G : SimpleGraph V) [DecidableRel G.Adj]
    (h' : ℝ → ℝ) [Nonempty V] (hmax : Maximal G.IsIndepSet (Set.univ : Set V)) (r : ℝ) :
    r ∈ spectrum ℝ (actGraphNormJacobian G h' (indVec Set.univ)) ↔ r = 0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    actGraphNormJacobian_charpoly_of_mis G h' hmax]; simp [pow_eq_zero_iff Fintype.card_ne_zero]

/-- Spectral radius formula at a maximal independent set: when `S ≠ Set.univ` and `0 ≤ h' 0`,
the largest absolute eigenvalue of `actGraphNormJacobian G h' (indVec S)` equals
`h' 0 / subsetDensity G S`. -/
theorem actGraphNormJacobian_spectralRadius_of_mis (G : SimpleGraph V) [DecidableRel G.Adj]
    (h' : ℝ → ℝ) {S : Set V} (hmax : Maximal G.IsIndepSet S)
    (hne : (Sᶜ).Nonempty) (hh0 : 0 ≤ h' 0) :
    IsGreatest (abs '' spectrum ℝ (actGraphNormJacobian G h' (indVec S)))
      (h' 0 / (subsetDensity G S : ℝ)) := by
  classical
  have hd_rpos : (0 : ℝ) < subsetDensity G S :=
    Nat.cast_pos.mpr (subsetDensity_pos_of_mis hmax hne)
  refine ⟨?_, ?_⟩
  · obtain ⟨i₀, hi₀, heq⟩ := exists_eq_subsetDensity G hne
    have hcard : (G.neighborSet i₀ ∩ S).ncard =
        (G.neighborFinset i₀ ∩ Finset.univ.filter (· ∈ S)).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext j; simp
    exact ⟨_, (actGraphNormJacobian_spectrum_of_mis G h' hmax hne _).mpr
      (Or.inr ⟨i₀, hi₀, by rw [← heq, hcard]⟩), abs_of_nonneg (div_nonneg hh0 hd_rpos.le)⟩
  · rintro _ ⟨r, hr, rfl⟩
    rcases (actGraphNormJacobian_spectrum_of_mis G h' hmax hne r).mp hr with rfl | ⟨i, hi, rfl⟩
    · simpa using div_nonneg hh0 hd_rpos.le
    · have hle := le_card_inter_of_subsetDensity G hi
      rw [abs_of_nonneg (div_nonneg hh0 (lt_of_lt_of_le hd_rpos (Nat.cast_le.mpr hle)).le)]
      exact div_le_div_of_nonneg_left hh0 hd_rpos (Nat.cast_le.mpr hle)

/-- Complex `spectralRadius` form of `actGraphNormJacobian_spectralRadius_of_mis`. -/
theorem actGraphNormJacobian_complex_spectralRadius_of_mis (G : SimpleGraph V)
    [DecidableRel G.Adj] (h' : ℝ → ℝ) {S : Set V}
    (hmax : Maximal G.IsIndepSet S) (hne : (Sᶜ).Nonempty) (hh0 : 0 ≤ h' 0) :
    spectralRadius ℂ ((actGraphNormJacobian G h' (indVec S)).map (algebraMap ℝ ℂ)) =
      ENNReal.ofReal (h' 0 / (subsetDensity G S : ℝ)) := by
  classical
  have ⟨s, hs⟩ := nonempty_of_mis_compl_nonempty hmax hne
  have hcard : (Finset.univ.filter (· ∈ S)).card ≠ 0 :=
    (Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩).ne'
  have hspec (z : ℂ) : z ∈ spectrum ℂ ((actGraphNormJacobian G h' (indVec S)).map
      (algebraMap ℝ ℂ)) ↔ ∃ r ∈ spectrum ℝ (actGraphNormJacobian G h' (indVec S)),
      (r : ℂ) = z := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.charpoly_map,
      actGraphNormJacobian_charpoly_of_mis G h' hmax]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_prod,
      Polynomial.map_sub, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C,
      mul_eq_zero, pow_eq_zero_iff hcard, Finset.prod_eq_zero_iff, Finset.mem_filter,
      Finset.mem_univ, true_and, Complex.coe_algebraMap, sub_eq_zero,
      actGraphNormJacobian_spectrum_of_mis G h' hmax hne]
    exact ⟨fun h ↦ h.elim (fun hz ↦ ⟨0, Or.inl rfl, hz.symm⟩)
        fun ⟨i, hi, hz⟩ ↦ ⟨_, Or.inr ⟨i, hi, rfl⟩, hz.symm⟩,
      fun ⟨r, hr, hz⟩ ↦ hr.elim (fun h0 ↦ Or.inl (by rw [← hz, h0, Complex.ofReal_zero]))
        fun ⟨i, hi, heq⟩ ↦ Or.inr ⟨i, hi, by rw [← hz, heq]⟩⟩
  have hgr := actGraphNormJacobian_spectralRadius_of_mis G h' hmax hne hh0
  have hcoe (r : ℝ) : (‖(r : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal |r| := by
    rw [ENNReal.ofReal]; exact congr_arg _ (NNReal.coe_injective (by simp))
  rw [spectralRadius_eq_of_unital]; refine le_antisymm (iSup₂_le fun z hz ↦ ?_) ?_
  · obtain ⟨r, hr, rfl⟩ := (hspec z).mp hz
    exact hcoe r ▸ ENNReal.ofReal_le_ofReal (hgr.2 ⟨r, hr, rfl⟩)
  · obtain ⟨r, hr, hrabs⟩ := hgr.1; rw [← hrabs, ← hcoe r]
    exact le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ ((actGraphNormJacobian G h' (indVec S)).map
      (algebraMap ℝ ℂ))) ↦ (‖z‖₊ : ℝ≥0∞)) (r : ℂ) ((hspec (r : ℂ)).mpr ⟨r, hr, rfl⟩)

end MISSpectrum

private lemma isNormalizable_nonneg {V : Type*} {G : SimpleGraph V} {x : V → ℝ}
    (hx : IsNormalizable G x) (i : V) : 0 ≤ x i := ((isNormalizable_def G x).mp hx).1 i

section MISAttractivity

private lemma IsActivationFun.lt_self_of_mem_Ioo {h : ℝ → ℝ} (hh : IsActivationFun h)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) : h t < t := by
  rcases hh.convex_or_sigmoid with hconv | ⟨hhalf, hconv, _⟩
  · simpa [smul_eq_mul, hh.map_zero, hh.map_one] using hconv.2 ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩ zero_ne_one (sub_pos.mpr (by linarith : t < 1)) ht0 (by ring)
  · have hlt := hconv.2 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
      (sub_pos.mpr (by linarith : 2 * t < 1)) (by linarith) (by ring : (1 - 2 * t) + 2 * t = 1)
    rw [show (1 - 2 * t) • (0 : ℝ) + (2 * t) • (1 / 2 : ℝ) = t by simp; ring,
      smul_eq_mul, smul_eq_mul, hh.map_zero, hhalf, mul_zero, zero_add] at hlt; linarith

private lemma tendsto_slope_Ioi_of_hasDerivWithinAt {h : ℝ → ℝ} {h0 : ℝ}
    (hd0 : HasDerivWithinAt h h0 (Set.Ici 0) 0) :
    Filter.Tendsto (slope h 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds h0) := by
  have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hd0
  rwa [show Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 by ext; simp [lt_iff_le_and_ne, ne_comm]] at h1

private lemma slope_le_of_hasDerivWithinAt {h : ℝ → ℝ} (h0_eq : h 0 = 0) {h0 c : ℝ}
    (hd0 : HasDerivWithinAt h h0 (Set.Ici 0) 0) (hlt : h0 < c) :
    ∃ t₀ > 0, ∀ t ∈ Set.Icc 0 t₀, h t ≤ c * t := by
  obtain ⟨t₀', _, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    ((tendsto_slope_Ioi_of_hasDerivWithinAt hd0).eventually (gt_mem_nhds hlt))
  refine ⟨t₀' / 2, by positivity, fun t ⟨ht0, ht2⟩ ↦ ?_⟩
  rcases eq_or_lt_of_le ht0 with rfl | htp
  · simp [h0_eq]
  · have hsl : slope h 0 t < c :=
      hsub ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos htp]; linarith, htp⟩
    rw [slope_def_field, sub_zero, h0_eq, sub_zero, div_lt_iff₀ htp] at hsl; exact hsl.le

private lemma slope_ge_of_hasDerivWithinAt {h : ℝ → ℝ} (h0_eq : h 0 = 0) {h0 c : ℝ}
    (hd0 : HasDerivWithinAt h h0 (Set.Ici 0) 0) (hgt : c < h0) :
    ∃ t₀ > 0, t₀ ≤ 1 ∧ ∀ t ∈ Set.Icc 0 t₀, c * t ≤ h t := by
  obtain ⟨t₀', _, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    ((tendsto_slope_Ioi_of_hasDerivWithinAt hd0).eventually (lt_mem_nhds hgt))
  refine ⟨min (t₀' / 2) 1, by positivity, min_le_right _ _, fun t ⟨ht0, ht2⟩ ↦ ?_⟩
  rcases eq_or_lt_of_le ht0 with rfl | htp
  · simp [h0_eq]
  · have ht_half : t ≤ t₀' / 2 := ht2.trans (min_le_left _ _)
    have hsl : c < slope h 0 t :=
      hsub ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos htp]; linarith, htp⟩
    rw [slope_def_field, sub_zero, h0_eq, sub_zero, lt_div_iff₀ htp] at hsl; exact hsl.le

private lemma continuousWithinAt_one_ge {h : ℝ → ℝ} (h1_eq : h 1 = 1)
    (hc1 : ContinuousWithinAt h (Set.Iic 1) 1) {c : ℝ} (hc : c < 1) :
    ∃ ρ > 0, ∀ t ∈ Set.Iic 1, |t - 1| < ρ → c ≤ h t := by
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (hc1.tendsto.eventually (lt_mem_nhds (h1_eq.symm ▸ hc)))
  exact ⟨ρ, hρ, fun t ht d ↦ (hsub ⟨by simpa [Metric.mem_ball, Real.dist_eq] using d, ht⟩).le⟩

/-- Any right-derivative `h0` of an activation function at `0` is nonnegative. -/
theorem IsActivationFun.hasDerivWithinAt_zero_nonneg {h : ℝ → ℝ} (hh : IsActivationFun h)
    {h0 : ℝ} (hd0 : HasDerivWithinAt h h0 (Set.Ici 0) 0) : 0 ≤ h0 := by
  refine ge_of_tendsto (tendsto_slope_Ioi_of_hasDerivWithinAt hd0)
    (Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))) fun t ht ↦ ?_)
  change 0 ≤ slope h 0 t; rw [slope_def_field, sub_zero, hh.map_zero, sub_zero]
  exact div_nonneg (hh.mapsTo ⟨ht.1.le, ht.2.le⟩).1 ht.1.le

/-- Every activation function has right-derivative strictly less than `1` at `0`. -/
theorem IsActivationFun.hasDerivWithinAt_zero_lt_one {h : ℝ → ℝ} (hh : IsActivationFun h)
    {h0 : ℝ} (hd0 : HasDerivWithinAt h h0 (Set.Ici 0) 0) : h0 < 1 := by
  have hconv : ConvexOn ℝ (Set.Icc 0 (1 / 2)) h := hh.convex_or_sigmoid.elim
    (fun hc ↦ hc.convexOn.subset (Set.Icc_subset_Icc_right (by norm_num)) (convex_Icc 0 _))
    fun ⟨_, hc, _⟩ ↦ hc.convexOn
  have hle : h0 ≤ 4 * h (1 / 4) := by
    refine le_of_tendsto (tendsto_slope_Ioi_of_hasDerivWithinAt hd0)
      (Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))) fun t ht ↦ ?_)
    have ht0 : 0 < t := ht.1; have ht4 : t < 1 / 4 := ht.2
    have hcx := hconv.2 (by norm_num : (0 : ℝ) ∈ Set.Icc 0 (1 / 2))
      (by norm_num : (1 / 4 : ℝ) ∈ Set.Icc 0 (1 / 2))
      (by linarith : 0 ≤ 1 - 4 * t) (by linarith : 0 ≤ 4 * t) (by ring)
    rw [show (1 - 4 * t) • (0 : ℝ) + (4 * t) • (1 / 4 : ℝ) = t by simp; ring,
      smul_eq_mul, smul_eq_mul, hh.map_zero, mul_zero, zero_add] at hcx
    change slope h 0 t ≤ 4 * h (1 / 4)
    rw [slope_def_field, sub_zero, hh.map_zero, sub_zero, div_le_iff₀ ht0]; linarith
  linarith [hh.lt_self_of_mem_Ioo (t := 1 / 4) (by norm_num) (by norm_num)]

private lemma isNormalizable_of_mem_ge {V : Type*} {G : SimpleGraph V}
    {S : Set V} (hmax : Maximal G.IsIndepSet S) {η : ℝ} (hη : η < 1) {x : V → ℝ}
    (hx_nn : ∀ i, 0 ≤ x i) (hx_mem : ∀ i ∈ S, 1 - η ≤ x i) : IsNormalizable G x := by
  have hxn := ((isNormalizable_def G _).mp
    ((isNormalizable_indVec_iff_maximal_isIndepSet hmax.prop).mpr hmax)).2
  refine (isNormalizable_def G x).mpr ⟨hx_nn, fun i ↦ ?_⟩
  by_cases hi : i ∈ S
  · exact Or.inl (by linarith [hx_mem i hi])
  · rcases hxn i with h0 | ⟨j, hij, hj⟩
    · simp [indVec_apply_notMem hi] at h0
    · have hjS : j ∈ S := by by_contra h; simp [indVec_apply_notMem h] at hj
      exact Or.inr ⟨j, hij, by linarith [hx_mem j hjS]⟩

private lemma graphNorm_notMem_le_of_mem_ge {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Set V} (hmax : Maximal G.IsIndepSet S) {η : ℝ} (hη : η < 1) {x : V → ℝ}
    (hx_nn : ∀ i, 0 ≤ x i) (hx_mem : ∀ i ∈ S, 1 - η ≤ x i) {i : V} (hi : i ∉ S) :
    graphNorm G x i ≤ x i / ((subsetDensity G S : ℝ) * (1 - η)) := by
  classical
  let T := G.neighborFinset i ∩ Finset.univ.filter (· ∈ S)
  have hpos : 0 < (subsetDensity G S : ℝ) * (1 - η) :=
    mul_pos (Nat.cast_pos.mpr (subsetDensity_pos_of_mis hmax ⟨i, hi⟩)) (sub_pos.mpr hη)
  have hsum_ge : (subsetDensity G S : ℝ) * (1 - η) ≤ ∑ j ∈ G.neighborFinset i, x j := calc
    (subsetDensity G S : ℝ) * (1 - η) ≤ (T.card : ℝ) * (1 - η) := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (le_card_inter_of_subsetDensity G hi)) (sub_pos.mpr hη).le
    _ = ∑ _j ∈ T, (1 - η) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ T, x j :=
        Finset.sum_le_sum fun j hj ↦ hx_mem j (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
    _ ≤ ∑ j ∈ G.neighborFinset i, x j :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun j _ _ ↦ hx_nn j
  rw [graphNorm_apply]; exact div_le_div_of_nonneg_left (hx_nn i) hpos (by linarith [hx_nn i])

private lemma one_sub_graphNorm_mem_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Set V} (hS : G.IsIndepSet S) {η m : ℝ} (hη : η < 1) (hm : 0 ≤ m)
    {x : V → ℝ} (hx_nn : ∀ i, 0 ≤ x i) (hx_mem : ∀ i ∈ S, 1 - η ≤ x i)
    (hx_off : ∀ j ∉ S, x j ≤ m) {i : V} (hi : i ∈ S) :
    1 - graphNorm G x i ≤ (Fintype.card V : ℝ) * m / (1 - η) := by
  classical
  have hsum_nn : 0 ≤ ∑ j ∈ G.neighborFinset i, x j := Finset.sum_nonneg fun j _ ↦ hx_nn j
  have hden : 0 < x i + ∑ j ∈ G.neighborFinset i, x j := by linarith [hx_mem i hi]
  have hsum_le : ∑ j ∈ G.neighborFinset i, x j ≤ (Fintype.card V : ℝ) * m :=
    (Finset.sum_le_sum fun j hj ↦ hx_off j fun hjS ↦
      have a := (G.mem_neighborFinset i j).mp hj; hS hi hjS (G.ne_of_adj a) a).trans <| by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) hm
  rw [graphNorm_apply, one_sub_div hden.ne', add_sub_cancel_left]
  exact div_le_div₀ (by positivity) hsum_le (sub_pos.mpr hη) (by linarith [hx_mem i hi])

private lemma actGraphNormIter_univ_const {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hmax : Maximal G.IsIndepSet (Set.univ : Set V)) {h : ℝ → ℝ} (hh : IsActivationFun h)
    {x : V → ℝ} (hx : ∀ i, 0 < x i) {k : ℕ} (hk : 1 ≤ k) :
    actGraphNormIter G h k x = indVec Set.univ := by
  classical
  have hstep (y : V → ℝ) (hy : ∀ i, 0 < y i) : actGraphNorm G h y = indVec Set.univ := by
    ext i; have hne : G.neighborFinset i = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦
      have a := (G.mem_neighborFinset i j).mp hj
      hmax.prop (Set.mem_univ i) (Set.mem_univ j) (G.ne_of_adj a) a
    simp [actGraphNorm_apply, graphNorm_apply, hne, div_self (hy i).ne', hh.map_one]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  induction m with
  | zero => simpa [actGraphNormIter_succ] using hstep x hx
  | succ m ih => rw [actGraphNormIter_succ, ih (Nat.succ_pos _)]; exact hstep _ fun i ↦ by simp

private lemma box_of_norm_lt {V : Type*} [Fintype V] {S : Set V} {δ : ℝ} {x : V → ℝ}
    (hx : ‖x - indVec S‖ < δ) : (∀ i ∈ S, 1 - δ ≤ x i) ∧ (∀ i ∉ S, x i ≤ δ) := by
  have hc (i) : |x i - indVec S i| < δ := by
    simpa [Pi.sub_apply, Real.norm_eq_abs] using lt_of_le_of_lt (norm_le_pi_norm _ i) hx
  exact ⟨fun i hi ↦ by linarith [(abs_lt.mp (by simpa [hi] using hc i)).1],
    fun i hi ↦ (abs_lt.mp (by simpa [hi] using hc i)).2.le⟩

/-- Local attractivity of a maximal independent set `S`: if `S = Set.univ` or
`h0 < subsetDensity G S`, then `indVec S` is locally attractive for `actGraphNorm G h`. -/
theorem mis_attractive_of_deriv_zero_lt_density {V : Type*} [Fintype V] (G : SimpleGraph V)
    {S : Set V} (hmax : Maximal G.IsIndepSet S) {h : ℝ → ℝ} (hh : IsActivationFun h)
    (hc1 : ContinuousWithinAt h (Set.Iic 1) 1) {h0 : ℝ}
    (hd0 : HasDerivWithinAt h h0 (Set.Ici 0) 0)
    (hcond : S = Set.univ ∨ h0 < (subsetDensity G S : ℝ)) :
    ∃ δ > 0, ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → ‖x - indVec S‖ < δ →
      IsNormalizable G x ∧
        Filter.Tendsto (fun k ↦ actGraphNormIter G h k x) Filter.atTop (nhds (indVec S)) := by
  classical
  by_cases hU : S = Set.univ
  · subst hU; refine ⟨1 / 2, by norm_num, fun x _ hx_dist ↦ ?_⟩
    have hx_pos (i : V) : 0 < x i := by linarith [(box_of_norm_lt hx_dist).1 i (Set.mem_univ i)]
    exact ⟨IsNormalizable.of_pos hx_pos, tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr
      ⟨1, fun k hk ↦ (actGraphNormIter_univ_const hmax hh hx_pos hk).symm⟩)⟩
  · have hne : (Sᶜ).Nonempty := Set.nonempty_compl.mpr hU
    have hd_rpos : (0 : ℝ) < subsetDensity G S :=
      Nat.cast_pos.mpr (subsetDensity_pos_of_mis hmax hne)
    have h0_nn := hh.hasDerivWithinAt_zero_nonneg hd0
    let d : ℝ := subsetDensity G S; let θ : ℝ := (1 + h0 / d) / 2
    let θ' : ℝ := (h0 / d + θ) / 2; let η₀ : ℝ := min (1 / 2) ((1 - θ' / θ) / 2)
    have hhd : h0 / d < 1 := (div_lt_one hd_rpos).mpr (hcond.resolve_left hU)
    have hθ_pos : 0 < θ := by dsimp [θ]; positivity
    have hθ_lt1 : θ < 1 := by dsimp [θ]; linarith
    have hη_pos : 0 < η₀ := lt_min (by norm_num)
      (by have : θ' < θ := by dsimp [θ', θ]; linarith
          linarith [(div_lt_one hθ_pos).mpr this])
    have hη_lt1 : η₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hη_ratio : θ' / (1 - η₀) ≤ θ := (div_le_iff₀ (sub_pos.mpr hη_lt1)).mpr <| by
      have h2 : θ' / θ ≤ 1 - η₀ := by linarith [min_le_right (1 / 2 : ℝ) ((1 - θ' / θ) / 2)]
      nlinarith [div_mul_cancel₀ θ' hθ_pos.ne']
    obtain ⟨t₀, ht₀, ht₀_le⟩ := slope_le_of_hasDerivWithinAt hh.map_zero hd0
      ((div_lt_iff₀ hd_rpos).mp (by dsimp [θ', θ]; linarith) : h0 < θ' * d)
    obtain ⟨ρ, hρ, hρ_prop⟩ :=
      continuousWithinAt_one_ge hh.map_one hc1 (by linarith : 1 - η₀ < 1)
    have ⟨i_c, _⟩ := hne; let n : ℝ := Fintype.card V
    have hV_pos : 0 < n := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i_c⟩)
    let ε₀ : ℝ := min η₀ (min (t₀ * (d * (1 - η₀))) (ρ / (4 * n)))
    have hε₀ : 0 < ε₀ := lt_min hη_pos
      (lt_min (mul_pos ht₀ (mul_pos hd_rpos (sub_pos.mpr hη_lt1))) (by positivity))
    refine ⟨ε₀, hε₀, fun x hx_nn hx_dist ↦ ?_⟩
    let xk (k : ℕ) := actGraphNormIter G h k x
    have hbox : ∀ k, IsNormalizable G (xk k) ∧
        (∀ i ∈ S, 1 - η₀ ≤ xk k i) ∧ (∀ i ∉ S, xk k i ≤ θ ^ k * ε₀) := fun k ↦ by
      induction k with
      | zero =>
        have hb := box_of_norm_lt hx_dist
        have hm0 : ∀ i ∈ S, 1 - η₀ ≤ x i := fun i hi ↦ by
          have := min_le_left η₀ (min (t₀ * (d * (1 - η₀))) (ρ / (4 * n)))
          linarith [hb.1 i hi]
        rw [show xk 0 = x from actGraphNormIter_zero _ _ _]
        exact ⟨isNormalizable_of_mem_ge hmax hη_lt1 hx_nn hm0, hm0,
          fun i hi ↦ by simpa using hb.2 i hi⟩
      | succ k ih =>
        obtain ⟨hn, hm, ho⟩ := ih; have hnn := isNormalizable_nonneg hn
        have hθk : θ ^ k ≤ 1 := pow_le_one₀ hθ_pos.le hθ_lt1.le
        have hx1_nn (i) : 0 ≤ xk (k + 1) i := by
          dsimp [xk]; rw [actGraphNormIter_succ]; exact (hn.actGraphNorm_mem_Icc hh i).1
        have hm1 (i) (hi : i ∈ S) : 1 - η₀ ≤ xk (k + 1) i := by
          have h1 := one_sub_graphNorm_mem_le hmax.prop hη_lt1
            (mul_nonneg (pow_nonneg hθ_pos.le k) hε₀.le) hnn hm ho hi
          have h3 : n * (θ ^ k * ε₀) / (1 - η₀) ≤ 2 * n * ε₀ := by
            calc n * (θ ^ k * ε₀) / (1 - η₀) ≤ (n * ε₀) / (1 / 2) :=
                  div_le_div₀ (by positivity)
                    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hε₀.le hθk) hV_pos.le)
                    (by norm_num) (by linarith [min_le_left (1 / 2 : ℝ) ((1 - θ' / θ) / 2)])
              _ = 2 * n * ε₀ := by ring
          have hε_ρ : ε₀ * (4 * n) ≤ ρ := (le_div_iff₀ (by positivity : 0 < 4 * n)).mp
            ((min_le_right _ _).trans (min_le_right _ _))
          dsimp [xk]; rw [actGraphNormIter_succ, actGraphNorm_apply]
          exact hρ_prop _ (hn.graphNorm_le_one i) <| by
            rw [abs_of_nonpos (sub_nonpos.mpr (hn.graphNorm_le_one i)), neg_sub]
            linarith [mul_pos hV_pos hε₀]
        have ho1 (i) (hi : i ∉ S) : xk (k + 1) i ≤ θ ^ (k + 1) * ε₀ := by
          have hgn := graphNorm_notMem_le_of_mem_ge hmax hη_lt1 hnn hm hi
          have hgn_t₀ : graphNorm G (xk k) i ≤ t₀ := hgn.trans <|
            (div_le_iff₀ (mul_pos hd_rpos (sub_pos.mpr hη_lt1))).mpr <|
              (ho i hi).trans ((mul_le_of_le_one_left hε₀.le hθk).trans
                ((min_le_right _ _).trans (min_le_left _ _)))
          dsimp [xk]; rw [actGraphNormIter_succ, actGraphNorm_apply]
          calc h (graphNorm G (xk k) i) ≤ (θ' * d) * graphNorm G (xk k) i :=
                ht₀_le _ ⟨hn.graphNorm_nonneg i, hgn_t₀⟩
            _ ≤ (θ' * d) * (xk k i / (d * (1 - η₀))) :=
                mul_le_mul_of_nonneg_left hgn (by positivity)
            _ = (θ' / (1 - η₀)) * xk k i := by dsimp [d]; field_simp [hd_rpos.ne']
            _ ≤ θ * (θ ^ k * ε₀) := mul_le_mul hη_ratio (ho i hi) (hnn i) hθ_pos.le
            _ = θ ^ (k + 1) * ε₀ := by rw [pow_succ']; ring
        exact ⟨isNormalizable_of_mem_ge hmax hη_lt1 hx1_nn hm1, hm1, ho1⟩
    refine ⟨by simpa [xk, actGraphNormIter_zero] using (hbox 0).1, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
    have hpow0 : Filter.Tendsto (fun k : ℕ ↦ θ ^ k * ε₀) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt1).mul_const ε₀
    by_cases hi : i ∈ S
    · rw [indVec_apply_mem hi]
      have hlo_lim : Filter.Tendsto (fun k : ℕ ↦ 1 - n * (θ ^ k * ε₀) / (1 - η₀))
          Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub ((hpow0.const_mul n).div_const (1 - η₀))
      have hlo (k : ℕ) : 1 - n * (θ ^ k * ε₀) / (1 - η₀) ≤ graphNorm G (xk k) i := by
        linarith [one_sub_graphNorm_mem_le hmax.prop hη_lt1
          (mul_nonneg (pow_nonneg hθ_pos.le k) hε₀.le) (isNormalizable_nonneg (hbox k).1)
          (hbox k).2.1 (hbox k).2.2 hi]
      have h1 := hc1.tendsto.comp <| tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim tendsto_const_nhds hlo
          fun k ↦ (hbox k).1.graphNorm_le_one i)
        (Filter.Eventually.of_forall fun k ↦ (hbox k).1.graphNorm_le_one i)
      rw [hh.map_one] at h1
      exact (Filter.tendsto_add_atTop_iff_nat 1).mp
        (h1.congr fun k ↦ by simp [xk, actGraphNormIter_succ, actGraphNorm_apply])
    · rw [indVec_apply_notMem hi]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow0
        (fun k ↦ isNormalizable_nonneg (hbox k).1 i) (fun k ↦ (hbox k).2.2 i hi)

/-- Local attractivity of all maximal independent sets when `h0 < 1`. -/
theorem mis_attractive_of_deriv_zero_lt_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    {S : Set V} (hmax : Maximal G.IsIndepSet S) {h : ℝ → ℝ} (hh : IsActivationFun h)
    (hc1 : ContinuousWithinAt h (Set.Iic 1) 1) {h0 : ℝ}
    (hd0 : HasDerivWithinAt h h0 (Set.Ici 0) 0) (hh0 : h0 < 1) :
    ∃ δ > 0, ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → ‖x - indVec S‖ < δ →
      IsNormalizable G x ∧
        Filter.Tendsto (fun k ↦ actGraphNormIter G h k x) Filter.atTop (nhds (indVec S)) := by
  by_cases hU : S = Set.univ
  · exact mis_attractive_of_deriv_zero_lt_density G hmax hh hc1 hd0 (Or.inl hU)
  · have h1 : (1 : ℝ) ≤ subsetDensity G S := by
      exact_mod_cast subsetDensity_pos_of_mis hmax (Set.nonempty_compl.mpr hU)
    exact mis_attractive_of_deriv_zero_lt_density G hmax hh hc1 hd0 (Or.inr (by linarith))

private lemma pathGraph3_neighborFinset_zero :
    (SimpleGraph.pathGraph 3).neighborFinset 0 = {1} := by
  ext j; fin_cases j <;> simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
private lemma pathGraph3_neighborFinset_one :
    (SimpleGraph.pathGraph 3).neighborFinset 1 = {0, 2} := by
  ext j; fin_cases j <;> simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
private lemma pathGraph3_neighborFinset_two : (SimpleGraph.pathGraph 3).neighborFinset 2 = {1} := by
  ext j; fin_cases j <;> simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]

private lemma pathGraph3_mis_zero_two :
    Maximal (SimpleGraph.pathGraph 3).IsIndepSet ({0, 2} : Set (Fin 3)) := by
  refine ⟨fun a ha b hb hab _ ↦ ?_, fun T hT hsub x hx ↦ ?_⟩
  · fin_cases a <;> fin_cases b <;> simp_all [SimpleGraph.pathGraph_adj]
  · fin_cases x <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
    · exact Or.inl rfl
    · exact False.elim (hT (hsub (Or.inl rfl)) hx (by decide)
        (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)))
    · exact Or.inr rfl

private lemma pathGraph3_mis_one :
    Maximal (SimpleGraph.pathGraph 3).IsIndepSet ({1} : Set (Fin 3)) := by
  refine ⟨fun a ha b hb hab ↦ ?_, fun T hT hsub x hx ↦ ?_⟩
  · simp only [Set.mem_singleton_iff] at ha hb; exact absurd (ha.trans hb.symm) hab
  · fin_cases x
    · exact False.elim (hT hx (hsub rfl) (by decide) (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)))
    · rfl
    · exact False.elim (hT (hsub rfl) hx (by decide) (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)))

private lemma pathGraph3_subsetDensity (S : Finset (Fin 3))
    (h : (Finset.univ.filter (· ∉ S)).Nonempty) :
    subsetDensity (SimpleGraph.pathGraph 3) (S : Set (Fin 3)) =
      (Finset.univ.filter (· ∉ S)).inf' h fun i ↦
        ((SimpleGraph.pathGraph 3).neighborFinset i ∩ S).card := by
  rw [@subsetDensity_eq_inf' (Fin 3) _ _ (SimpleGraph.pathGraph 3) _ (S : Set (Fin 3))
    (fun x ↦ inferInstanceAs (Decidable (x ∈ S))) (by simpa using h)]
  congr 1; ext j; simp

/-- Spectral stability thresholds on `P_3` (§5.3.2): `{0, 2}` has density `2` (spectral radius
`h'(0) / 2`, attractive for `h'(0) < 2`), while `{1}` has density `1` (spectral radius `h'(0)`,
attractive for `h'(0) < 1`). -/
theorem P3_mis_spectral_stability :
    subsetDensity (SimpleGraph.pathGraph 3) ({0, 2} : Set (Fin 3)) = 2 ∧
      subsetDensity (SimpleGraph.pathGraph 3) ({1} : Set (Fin 3)) = 1 ∧
      (∀ h' : ℝ → ℝ, 0 ≤ h' 0 →
        IsGreatest (abs '' spectrum ℝ (actGraphNormJacobian (SimpleGraph.pathGraph 3) h'
          (indVec ({0, 2} : Set (Fin 3))))) (h' 0 / 2) ∧
        IsGreatest (abs '' spectrum ℝ (actGraphNormJacobian (SimpleGraph.pathGraph 3) h'
          (indVec ({1} : Set (Fin 3))))) (h' 0)) ∧
      (∀ {h : ℝ → ℝ} {h0 : ℝ}, IsActivationFun h → ContinuousWithinAt h (Set.Iic 1) 1 →
        HasDerivWithinAt h h0 (Set.Ici 0) 0 →
        (h0 < 2 → ∃ δ > 0, ∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) →
          ‖x - indVec ({0, 2} : Set (Fin 3))‖ < δ → IsNormalizable (SimpleGraph.pathGraph 3) x ∧
          Filter.Tendsto (fun k ↦ actGraphNormIter (SimpleGraph.pathGraph 3) h k x)
            Filter.atTop (nhds (indVec ({0, 2} : Set (Fin 3))))) ∧
        (h0 < 1 → ∃ δ > 0, ∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) →
          ‖x - indVec ({1} : Set (Fin 3))‖ < δ → IsNormalizable (SimpleGraph.pathGraph 3) x ∧
          Filter.Tendsto (fun k ↦ actGraphNormIter (SimpleGraph.pathGraph 3) h k x)
            Filter.atTop (nhds (indVec ({1} : Set (Fin 3)))))) := by
  have hd02 : subsetDensity (SimpleGraph.pathGraph 3) ({0, 2} : Set (Fin 3)) = 2 := by
    rw [show ({0, 2} : Set (Fin 3)) = ↑({0, 2} : Finset (Fin 3)) by simp,
      pathGraph3_subsetDensity _ ⟨1, by decide⟩]; decide
  have hd1 : subsetDensity (SimpleGraph.pathGraph 3) ({1} : Set (Fin 3)) = 1 := by
    rw [show ({1} : Set (Fin 3)) = ↑({1} : Finset (Fin 3)) by simp,
      pathGraph3_subsetDensity _ ⟨0, by decide⟩]; decide
  refine ⟨hd02, hd1, fun h' hh0 ↦ ?_, fun hh hc1 hd0 ↦ ⟨fun hlt2 ↦ ?_, fun hlt1 ↦ ?_⟩⟩
  · have hsr02 := actGraphNormJacobian_spectralRadius_of_mis (SimpleGraph.pathGraph 3) h'
      pathGraph3_mis_zero_two ⟨1, by simp⟩ hh0
    have hsr1 := actGraphNormJacobian_spectralRadius_of_mis (SimpleGraph.pathGraph 3) h'
      pathGraph3_mis_one ⟨0, by simp⟩ hh0
    rw [hd02] at hsr02; rw [hd1, Nat.cast_one, div_one] at hsr1
    exact ⟨by norm_num at hsr02 ⊢; exact hsr02, hsr1⟩
  · exact mis_attractive_of_deriv_zero_lt_density (SimpleGraph.pathGraph 3)
      pathGraph3_mis_zero_two hh hc1 hd0 (Or.inr (by rw [hd02]; exact_mod_cast hlt2))
  · exact mis_attractive_of_deriv_zero_lt_density (SimpleGraph.pathGraph 3)
      pathGraph3_mis_one hh hc1 hd0 (Or.inr (by rw [hd1]; exact_mod_cast hlt1))

private lemma quad_off_supp_step {V : Type*} [Fintype V] (G : SimpleGraph V)
    {S : Set V} (hmax : Maximal G.IsIndepSet S) (hne : (Sᶜ).Nonempty) {h : ℝ → ℝ} {C₂ η₀ : ℝ}
    (hC₂ : 0 < C₂) (hquad : ∀ t ∈ Set.Icc 0 η₀, h t ≤ C₂ * t ^ 2) {η m : ℝ} (hη_half : η ≤ 1 / 2)
    (hm_nn : 0 ≤ m) (hm_bd : 2 * m ≤ η₀) {y : V → ℝ} (hy_norm : IsNormalizable G y)
    (hy_mem : ∀ j ∈ S, 1 - η ≤ y j) (hy_off : ∀ j ∉ S, y j ≤ m) {i : V} (hi : i ∉ S) :
    actGraphNorm G h y i ≤ (4 * C₂) * m ^ 2 := by
  have hd1 : (1 : ℝ) ≤ subsetDensity G S := by exact_mod_cast subsetDensity_pos_of_mis hmax hne
  have hgn_2m : graphNorm G y i ≤ 2 * m := calc
    graphNorm G y i ≤ y i / ((subsetDensity G S : ℝ) * (1 - η)) :=
        graphNorm_notMem_le_of_mem_ge hmax (by linarith) (isNormalizable_nonneg hy_norm) hy_mem hi
    _ ≤ m / (1 / 2) := div_le_div₀ hm_nn (hy_off i hi) (by norm_num) (by nlinarith)
    _ = 2 * m := by ring
  rw [actGraphNorm_apply]
  calc h (graphNorm G y i) ≤ C₂ * (graphNorm G y i) ^ 2 :=
        hquad _ ⟨hy_norm.graphNorm_nonneg i, hgn_2m.trans hm_bd⟩
    _ ≤ C₂ * (2 * m) ^ 2 := mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith [hy_norm.graphNorm_nonneg i]) hgn_2m) hC₂.le
    _ = (4 * C₂) * m ^ 2 := by ring

private lemma lip_mem_step {V : Type*} [Fintype V] (G : SimpleGraph V)
    {S : Set V} (hmax : Maximal G.IsIndepSet S) {h : ℝ → ℝ} (hh : IsActivationFun h)
    {L η₁ : ℝ} (hL : 0 < L) (hlip : ∀ t ∈ Set.Icc (1 - η₁) 1, 1 - h t ≤ L * (1 - t))
    {η m : ℝ} (hη_half : η ≤ 1 / 2) (hm_nn : 0 ≤ m)
    (hm_bd : 2 * (Fintype.card V : ℝ) * m ≤ η₁) {y : V → ℝ} (hy_norm : IsNormalizable G y)
    (hy_mem : ∀ j ∈ S, 1 - η ≤ y j) (hy_off : ∀ j ∉ S, y j ≤ m) {i : V} (hi : i ∈ S) :
    1 - L * (2 * (Fintype.card V : ℝ) * m) ≤ actGraphNorm G h y i ∧ actGraphNorm G h y i ≤ 1 := by
  have h1_sub := one_sub_graphNorm_mem_le hmax.prop (by linarith) hm_nn
    (isNormalizable_nonneg hy_norm) hy_mem hy_off hi
  have h2n : (Fintype.card V : ℝ) * m / (1 - η) ≤ 2 * (Fintype.card V : ℝ) * m := calc
    (Fintype.card V : ℝ) * m / (1 - η) ≤ (Fintype.card V : ℝ) * m / (1 / 2) :=
        div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hm_nn) (by norm_num) (by linarith)
    _ = 2 * (Fintype.card V : ℝ) * m := by ring
  have hlip_i := hlip _ ⟨by linarith, hy_norm.graphNorm_le_one i⟩
  rw [actGraphNorm_apply]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left (h1_sub.trans h2n) hL.le],
    (hh.mapsTo (hy_norm.graphNorm_mem_Icc i)).2⟩

private lemma finset_sup_nnnorm_le {V : Type*} (s : Finset V) (v : V → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hv : ∀ j ∈ s, ‖v j‖ ≤ B) : ((s.sup fun j ↦ ‖v j‖₊ : ℝ≥0) : ℝ) ≤ B := by
  rw [← Real.coe_toNNReal B hB, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro j hj; rw [← NNReal.coe_le_coe, Real.coe_toNNReal B hB]; exact hv j hj

/-- Off-support quadratic decay and two-step quadratic convergence near `indVec S`: when
`h(t) ≤ C₂ t²` near `0` and `1 - h(t) ≤ L(1 - t)` near `1`, off-support coordinates converge
quadratically at every step and the full vector converges 2-step quadratically near `indVec S`. -/
theorem mis_off_support_quadratic_and_two_step_quadratic {V : Type*} [Fintype V]
    (G : SimpleGraph V) {S : Set V} [DecidablePred (· ∈ S)] (hmax : Maximal G.IsIndepSet S)
    {h : ℝ → ℝ} (hh : IsActivationFun h)
    (hquad : ∃ C₂ > 0, ∃ η₀ > 0, ∀ t ∈ Set.Icc 0 η₀, h t ≤ C₂ * t ^ 2)
    (hlip : ∃ L > 0, ∃ η₁ > 0, ∀ t ∈ Set.Icc (1 - η₁) 1, 1 - h t ≤ L * (1 - t)) :
    ∃ δ > 0, ∃ C > 0, ∃ C' > 0, ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → ‖x - indVec S‖ < δ →
      IsNormalizable G x ∧
      ∀ k : ℕ,
        (∀ i ∉ S, actGraphNormIter G h (k + 1) x i ≤
          C * (((Finset.univ.filter (· ∉ S)).sup
            (fun j ↦ ‖actGraphNormIter G h k x j‖₊) : ℝ≥0) : ℝ) ^ 2) ∧
        ‖actGraphNormIter G h (k + 2) x - indVec S‖ ≤
          C' * ‖actGraphNormIter G h k x - indVec S‖ ^ 2 := by
  classical
  by_cases hU : S = Set.univ
  · subst hU; refine ⟨1 / 2, by norm_num, 1, one_pos, 1, one_pos, fun x _ hx_dist ↦ ?_⟩
    have hx_pos (i : V) : 0 < x i := by linarith [(box_of_norm_lt hx_dist).1 i (Set.mem_univ i)]
    refine ⟨IsNormalizable.of_pos hx_pos, fun k ↦ ⟨fun i hi ↦ absurd (Set.mem_univ i) hi, ?_⟩⟩
    rw [actGraphNormIter_univ_const hmax hh hx_pos (by omega), sub_self, norm_zero, one_mul]
    exact sq_nonneg _
  · obtain ⟨C₂, hC₂, η₀, hη₀, hquad_bd⟩ := hquad; obtain ⟨L, hL, η₁, hlip_pos, hlip_bd⟩ := hlip
    have hne : (Sᶜ).Nonempty := Set.nonempty_compl.mpr hU; have ⟨i_c, _⟩ := hne
    let n : ℝ := Fintype.card V; let η : ℝ := min (1 / 2) η₁
    have hV_pos : 0 < n := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i_c⟩)
    have hη_pos : 0 < η := lt_min (by norm_num) hlip_pos
    have hη_half : η ≤ 1 / 2 := min_le_left _ _; have hη_lt1 : η < 1 := by linarith
    let C : ℝ := 4 * C₂; have hC_pos : 0 < C := by positivity
    let C' : ℝ := max C (2 * L * n * C)
    have hC'_pos : 0 < C' := lt_of_lt_of_le hC_pos (le_max_left _ _)
    let δ : ℝ := min η (min (η₀ / 2) (min (1 / (2 * C)) (min (η / (2 * n)) (η / (2 * L * n)))))
    have hδ_pos : 0 < δ := lt_min hη_pos (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
    have hδη : δ ≤ η := min_le_left _ _
    have hδη₀ : δ ≤ η₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδC : δ ≤ 1 / (2 * C) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hδ2n : δ ≤ η / (2 * n) := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hδ2Ln : δ ≤ η / (2 * L * n) := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    let m (v : V → ℝ) : ℝ := (((Finset.univ.filter (· ∉ S)).sup (fun j ↦ ‖v j‖₊) : ℝ≥0) : ℝ)
    have hm_nn (v) : 0 ≤ m v := NNReal.coe_nonneg _
    have hm_ge (v) (j) (hj : j ∉ S) : v j ≤ m v := le_trans (le_abs_self _) (by
      simpa [Real.norm_eq_abs] using NNReal.coe_le_coe.mpr
        (Finset.le_sup (f := fun j ↦ ‖v j‖₊) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)))
    have hstep : ∀ y : V → ℝ, IsNormalizable G y → (∀ i ∈ S, 1 - η ≤ y i) → m y ≤ δ →
        IsNormalizable G (actGraphNorm G h y) ∧ (∀ i ∈ S, 1 - η ≤ actGraphNorm G h y i) ∧
        m (actGraphNorm G h y) ≤ δ ∧ (∀ i ∉ S, actGraphNorm G h y i ≤ C * (m y) ^ 2) ∧
        m (actGraphNorm G h y) ≤ C * (m y) ^ 2 ∧ m (actGraphNorm G h y) ≤ m y ∧
        (∀ i ∈ S, 1 - 2 * L * n * m y ≤ actGraphNorm G h y i ∧ actGraphNorm G h y i ≤ 1) := by
      intro y hy_norm hy_mem hmy_le
      have hy1_nn (i) : 0 ≤ actGraphNorm G h y i := (hy_norm.actGraphNorm_mem_Icc hh i).1
      have h2n_bd : 2 * n * m y ≤ η₁ := (mul_le_mul_of_nonneg_left (hmy_le.trans hδ2n)
        (by positivity)).trans_eq (mul_div_cancel₀ η (mul_ne_zero two_ne_zero hV_pos.ne'))
        |>.trans (min_le_right _ _)
      have hmem_bd (i) (hi : i ∈ S) :
          1 - 2 * L * n * m y ≤ actGraphNorm G h y i ∧ actGraphNorm G h y i ≤ 1 := by
        have hs := lip_mem_step G hmax hh hL hlip_bd hη_half (hm_nn y) h2n_bd hy_norm hy_mem
          (hm_ge y) hi
        rwa [show L * (2 * (Fintype.card V : ℝ) * m y) = 2 * L * n * m y by dsimp [n]; ring] at hs
      have hL_bd : 2 * L * n * m y ≤ η := (mul_le_mul_of_nonneg_left (hmy_le.trans hδ2Ln)
        (by positivity)).trans_eq
        (mul_div_cancel₀ η (mul_ne_zero (mul_ne_zero two_ne_zero hL.ne') hV_pos.ne'))
      have hmem1 (i) (hi : i ∈ S) : 1 - η ≤ actGraphNorm G h y i := by linarith [(hmem_bd i hi).1]
      have hoff1 (i) (hi : i ∉ S) : actGraphNorm G h y i ≤ C * (m y) ^ 2 :=
        quad_off_supp_step G hmax hne hC₂ hquad_bd hη_half (hm_nn y)
          (by linarith [hmy_le, hδη₀]) hy_norm hy_mem (hm_ge y) hi
      have hm1_sq : m (actGraphNorm G h y) ≤ C * (m y) ^ 2 := finset_sup_nnnorm_le _ _
        (mul_nonneg hC_pos.le (sq_nonneg _)) fun j hj ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hy1_nn j)]; exact hoff1 j (Finset.mem_filter.mp hj).2
      have hCm : C * m y ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (hmy_le.trans hδC) hC_pos.le).trans_eq
          (by field_simp [hC_pos.ne'])
      have hm1_le : m (actGraphNorm G h y) ≤ m y := calc
        m (actGraphNorm G h y) ≤ (C * m y) * m y := by linarith
        _ ≤ 1 * m y := mul_le_mul_of_nonneg_right (by linarith) (hm_nn y)
        _ = m y := one_mul _
      exact ⟨isNormalizable_of_mem_ge hmax hη_lt1 hy1_nn hmem1, hmem1, hm1_le.trans hmy_le,
        hoff1, hm1_sq, hm1_le, hmem_bd⟩
    refine ⟨δ, hδ_pos, C, hC_pos, C', hC'_pos, fun x hx_nn hx_dist ↦ ?_⟩
    let xk (k : ℕ) := actGraphNormIter G h k x
    have hinv (k : ℕ) : IsNormalizable G (xk k) ∧ (∀ i ∈ S, 1 - η ≤ xk k i) ∧ m (xk k) ≤ δ := by
      induction k with
      | zero =>
        have hb := box_of_norm_lt (lt_of_lt_of_le hx_dist hδη)
        have hm0 : m x ≤ δ := finset_sup_nnnorm_le _ _ hδ_pos.le fun j hj ↦ by
          simpa [indVec_apply_notMem (Finset.mem_filter.mp hj).2] using
            (lt_of_le_of_lt (norm_le_pi_norm (x - indVec S) j) hx_dist).le
        rw [show xk 0 = x from actGraphNormIter_zero _ _ _]
        exact ⟨isNormalizable_of_mem_ge hmax hη_lt1 hx_nn hb.1, hb.1, hm0⟩
      | succ k ih =>
        dsimp [xk]; rw [actGraphNormIter_succ]
        have hs := hstep _ ih.1 ih.2.1 ih.2.2; exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
    refine ⟨by simpa [xk, actGraphNormIter_zero] using (hinv 0).1, fun k ↦ ?_⟩
    obtain ⟨_, _, _, hs1_off, hs1_sq, hs1_le, _⟩ := hstep _ (hinv k).1 (hinv k).2.1 (hinv k).2.2
    obtain ⟨hs2_norm, _, _, hs2_off, _, _, hs2_bd⟩ :=
      hstep _ (hinv (k + 1)).1 (hinv (k + 1)).2.1 (hinv (k + 1)).2.2
    have hmk_norm : m (xk k) ≤ ‖xk k - indVec S‖ :=
      finset_sup_nnnorm_le _ _ (norm_nonneg _) fun j hj ↦ by
        simpa [indVec_apply_notMem (Finset.mem_filter.mp hj).2] using
          norm_le_pi_norm (xk k - indVec S) j
    have hsq_norm : m (xk k) ^ 2 ≤ ‖xk k - indVec S‖ ^ 2 :=
      sq_le_sq' (by linarith [hm_nn (xk k), norm_nonneg (xk k - indVec S)]) hmk_norm
    refine ⟨fun i hi ↦ by rw [actGraphNormIter_succ]; exact hs1_off i hi, ?_⟩
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC'_pos.le (sq_nonneg _))]
    intro i; rw [Pi.sub_apply, Real.norm_eq_abs, show k + 2 = (k + 1) + 1 by ring,
      actGraphNormIter_succ]
    by_cases hi : i ∈ S
    · have hb := hs2_bd i hi
      rw [indVec_apply_mem hi, abs_of_nonpos (sub_nonpos.mpr hb.2), neg_sub]
      calc 1 - actGraphNorm G h (xk (k + 1)) i ≤ (2 * L * n) * m (xk (k + 1)) := by linarith [hb.1]
        _ ≤ (2 * L * n) * (C * m (xk k) ^ 2) := mul_le_mul_of_nonneg_left
            (by simpa [xk, actGraphNormIter_succ] using hs1_sq) (by positivity)
        _ = (2 * L * n * C) * m (xk k) ^ 2 := by ring
        _ ≤ C' * ‖xk k - indVec S‖ ^ 2 :=
            mul_le_mul (le_max_right _ _) hsq_norm (sq_nonneg _) hC'_pos.le
    · rw [indVec_apply_notMem hi, sub_zero, abs_of_nonneg (isNormalizable_nonneg hs2_norm i)]
      have hm12 : m (xk (k + 1)) ^ 2 ≤ m (xk k) ^ 2 :=
        sq_le_sq' (by linarith [hm_nn (xk (k + 1)), hm_nn (xk k)])
          (by simpa [xk, actGraphNormIter_succ] using hs1_le)
      calc actGraphNorm G h (xk (k + 1)) i ≤ C * m (xk (k + 1)) ^ 2 := hs2_off i hi
        _ ≤ C * m (xk k) ^ 2 := mul_le_mul_of_nonneg_left hm12 hC_pos.le
        _ ≤ C' * ‖xk k - indVec S‖ ^ 2 :=
            mul_le_mul (le_max_left _ _) hsq_norm (sq_nonneg _) hC'_pos.le

private lemma K2_neighborFinset_zero : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by
  ext j; fin_cases j <;> simp
private lemma K2_neighborFinset_one : (⊤ : SimpleGraph (Fin 2)).neighborFinset 1 = {0} := by
  ext j; fin_cases j <;> simp

private lemma norm_sub_indVec_zero_fin2 {ε : ℝ} (hε : 0 ≤ ε) :
    ‖![1, ε] - indVec ({0} : Set (Fin 2))‖ = ε :=
  le_antisymm ((pi_norm_le_iff_of_nonneg hε).mpr fun i ↦ by
    fin_cases i <;> simp [indVec_apply_mem, indVec_apply_notMem, Real.norm_eq_abs, hε,
      abs_of_nonneg]) (by
    simpa [indVec_apply_notMem, Real.norm_eq_abs, abs_of_nonneg hε] using
      norm_le_pi_norm (![1, ε] - indVec ({0} : Set (Fin 2))) 1)

/-- `K_2` counterexample 1: for `h(t) = t^2` (`powerActivation 2 0`, `C^∞` with `h'(0) = 0`),
single-step quadratic convergence fails around `indVec {0}` since
`‖𝒩(![1, ε]) - indVec {0}‖ > ε`. -/
theorem not_one_step_quadratic_K2_sq :
    (∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
      ‖![1, ε] - indVec ({0} : Set (Fin 2))‖ = ε ∧
      ε < ‖actGraphNorm (⊤ : SimpleGraph (Fin 2)) (powerActivation 2 0) ![1, ε] -
        indVec ({0} : Set (Fin 2))‖) ∧
    ¬ ∃ C > 0, ∃ δ > 0, ∀ x : Fin 2 → ℝ, (∀ i, 0 ≤ x i) →
      ‖x - indVec ({0} : Set (Fin 2))‖ < δ →
        ‖actGraphNorm (⊤ : SimpleGraph (Fin 2)) (powerActivation 2 0) x -
          indVec ({0} : Set (Fin 2))‖ ≤
          C * ‖x - indVec ({0} : Set (Fin 2))‖ ^ 2 := by
  have hpt (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
      ‖![1, ε] - indVec ({0} : Set (Fin 2))‖ = ε ∧
      ε < ‖actGraphNorm (⊤ : SimpleGraph (Fin 2)) (powerActivation 2 0) ![1, ε] -
        indVec ({0} : Set (Fin 2))‖ := by
    refine ⟨norm_sub_indVec_zero_fin2 hε0.le, ?_⟩
    have h0 : actGraphNorm (⊤ : SimpleGraph (Fin 2)) (powerActivation 2 0) ![1, ε] 0 =
        (1 / (1 + ε)) ^ 2 := by
      rw [actGraphNorm_apply, graphNorm_apply, K2_neighborFinset_zero, Finset.sum_singleton]
      simp [powerActivation_apply]
    have hgt : ε < 1 - (1 / (1 + ε)) ^ 2 := by
      have hden : 0 < (1 + ε) ^ 2 := by positivity
      rw [show 1 - (1 / (1 + ε)) ^ 2 = ε * (2 + ε) / (1 + ε) ^ 2 by
        field_simp [hden.ne']; ring, lt_div_iff₀ hden]
      nlinarith [mul_pos hε0 (by nlinarith : 0 < 1 - ε - ε ^ 2)]
    have hle := norm_le_pi_norm (actGraphNorm (⊤ : SimpleGraph (Fin 2))
      (powerActivation 2 0) ![1, ε] - indVec ({0} : Set (Fin 2))) 0
    simp only [Pi.sub_apply, h0, indVec_apply_mem (Set.mem_singleton (0 : Fin 2)),
      Real.norm_eq_abs] at hle
    rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hle; exact lt_of_lt_of_le hgt hle
  refine ⟨hpt, ?_⟩; rintro ⟨C, hC, δ, hδ, hbound⟩
  let ε : ℝ := min (1 / 8) (min (δ / 2) (1 / (2 * C)))
  have hε0 : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  obtain ⟨hn, hgt⟩ := hpt ε hε0 (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
  have hbd := hbound ![1, ε] (fun i ↦ by fin_cases i <;> simp [hε0.le]) (by
    rw [hn]; exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith))
  have hCε : C * ε ^ 2 ≤ ε / 2 := calc
    C * ε ^ 2 = (C * ε) * ε := by ring
    _ ≤ (C * (1 / (2 * C))) * ε := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hC.le) hε0.le
    _ = ε / 2 := by field_simp [hC.ne']
  rw [hn] at hbd; linarith

/-- `K_2` counterexample 2: `h(t) = t^{5/4}` (`powerActivation (5 / 4) 0`) is a continuous
activation function with `h'(0) = 0`, yet even two-step quadratic convergence fails around
`indVec {0}`. -/
theorem not_two_step_quadratic_K2_rpow :
    let G : SimpleGraph (Fin 2) := ⊤
    let h : ℝ → ℝ := powerActivation (5 / 4) 0
    IsActivationFun h ∧ ContinuousOn h (Set.Ici 0) ∧
      HasDerivWithinAt h 0 (Set.Ici 0) 0 ∧
      ∀ C > 0, ∀ δ > 0, ∃ x : Fin 2 → ℝ, (∀ i, 0 < x i) ∧
        ‖x - indVec ({0} : Set (Fin 2))‖ < δ ∧
        C * ‖x - indVec ({0} : Set (Fin 2))‖ ^ 2 <
          ‖actGraphNormIter G h 2 x - indVec ({0} : Set (Fin 2))‖ := by
  intro G h
  have hh := isActivationFun_powerActivation (a := 5 / 4) (t := 0) (by norm_num) le_rfl
  refine ⟨hh, continuousOn_powerActivation (by norm_num) le_rfl,
    hasDerivWithinAt_powerActivation_zero (by norm_num), fun C hC δ hδ ↦ ?_⟩
  let r : ℝ := min (1 / 2) (min (δ / 2) (1 / (16 * C + 1)))
  have hr_pos : 0 < r := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hr_lt1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let ε : ℝ := r ^ 4; have hε_pos : 0 < ε := pow_pos hr_pos 4; let x : Fin 2 → ℝ := ![1, ε]
  have hx_pos (i : Fin 2) : 0 < x i := by fin_cases i <;> [exact one_pos; exact hε_pos]
  have hnorm_x : ‖x - indVec ({0} : Set (Fin 2))‖ = ε := norm_sub_indVec_zero_fin2 hε_pos.le
  have hr4_le_r : r ^ 4 ≤ r :=
    (pow_le_pow_of_le_one hr_pos.le hr_lt1.le (by omega : 1 ≤ 4)).trans (pow_one r).le
  have hnorm_lt : ‖x - indVec ({0} : Set (Fin 2))‖ < δ := by
    rw [hnorm_x]; exact lt_of_le_of_lt (hr4_le_r.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (by linarith)
  have hsimp (t : ℝ) : h t = t ^ (5 / 4 : ℝ) := by simp [h, powerActivation_apply]
  let y := actGraphNorm G h x
  have hy_norm : IsNormalizable G y := (IsNormalizable.of_pos hx_pos).actGraphNorm hh
  have hy1_eq : y 1 = (ε / (1 + ε)) ^ (5 / 4 : ℝ) := by
    dsimp [y]; rw [actGraphNorm_apply, graphNorm_apply, K2_neighborFinset_one, Finset.sum_singleton]
    simp [x, hsimp, add_comm]
  have hy1_ge : (1 / 4 : ℝ) * r ^ 5 ≤ y 1 := by
    have hε1 : ε ≤ 1 := hr4_le_r.trans hr_lt1.le
    have hpow_r : (r ^ 4) ^ (5 / 4 : ℝ) = r ^ 5 := by
      rw [← Real.rpow_natCast r 4, ← Real.rpow_mul hr_pos.le, Nat.cast_ofNat,
        show (4 : ℝ) * (5 / 4) = (5 : ℕ) by norm_num, Real.rpow_natCast]
    have hhalf_ge : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (5 / 4 : ℝ) :=
      (by norm_num : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ)) ▸
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    calc (1 / 4 : ℝ) * r ^ 5 ≤ (1 / 2 : ℝ) ^ (5 / 4 : ℝ) * r ^ 5 :=
          mul_le_mul_of_nonneg_right hhalf_ge (pow_nonneg hr_pos.le 5)
      _ = (ε / 2) ^ (5 / 4 : ℝ) := by
          rw [show ε / 2 = ε * (1 / 2) by ring, Real.mul_rpow hε_pos.le (by norm_num), hpow_r]; ring
      _ ≤ y 1 := by
          rw [hy1_eq]
          exact Real.rpow_le_rpow (by positivity)
            (div_le_div_of_nonneg_left hε_pos.le (by positivity) (by linarith)) (by norm_num)
  let z := actGraphNormIter G h 2 x
  have hz_eq : z = actGraphNorm G h y := by dsimp [z, y]; rw [actGraphNormIter_def]; rfl
  have hz0_le_gn : z 0 ≤ graphNorm G y 0 := by
    rw [hz_eq, actGraphNorm_apply, hsimp]; have hm := hy_norm.graphNorm_mem_Icc 0
    rcases eq_or_lt_of_le hm.1 with h0 | hpos
    · rw [← h0]; norm_num
    · exact (Real.rpow_le_rpow_of_exponent_ge hpos hm.2 (by norm_num)).trans (Real.rpow_one _).le
  have h1_sub_z0 : (1 / 8 : ℝ) * r ^ 5 ≤ 1 - z 0 := by
    have hy0_pos : 0 < y 0 := ((IsNormalizable.of_pos hx_pos).actGraphNorm_pos_iff hh 0).mpr one_pos
    have hy0_le : y 0 ≤ 1 := ((IsNormalizable.of_pos hx_pos).actGraphNorm_mem_Icc hh 0).2
    have hy1_pos : 0 < y 1 := lt_of_lt_of_le (by positivity) hy1_ge
    have hy1_le : y 1 ≤ 1 := ((IsNormalizable.of_pos hx_pos).actGraphNorm_mem_Icc hh 1).2
    have hgn_eq : 1 - graphNorm G y 0 = y 1 / (y 0 + y 1) := by
      rw [graphNorm_apply, K2_neighborFinset_zero, Finset.sum_singleton]
      field_simp [(add_pos hy0_pos hy1_pos).ne']; ring
    calc (1 / 8 : ℝ) * r ^ 5 = (1 / 4 * r ^ 5) / 2 := by ring
      _ ≤ y 1 / 2 := div_le_div_of_nonneg_right hy1_ge (by norm_num)
      _ ≤ y 1 / (y 0 + y 1) :=
          div_le_div_of_nonneg_left hy1_pos.le (add_pos hy0_pos hy1_pos) (by linarith)
      _ ≤ 1 - z 0 := by linarith [hgn_eq]
  have hCr3 : C * r ^ 3 < 1 / 8 := calc
    C * r ^ 3 ≤ C * r := mul_le_mul_of_nonneg_left
        ((pow_le_pow_of_le_one hr_pos.le hr_lt1.le (by omega : 1 ≤ 3)).trans (pow_one r).le) hC.le
    _ ≤ C * (1 / (16 * C + 1)) :=
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hC.le
    _ < 1 / 8 := by
        rw [← mul_div_assoc, mul_one, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨x, hx_pos, hnorm_lt, ?_⟩; rw [hnorm_x]
  have hle_norm : 1 - z 0 ≤ ‖z - indVec ({0} : Set (Fin 2))‖ := by
    have h0 := norm_le_pi_norm (z - indVec ({0} : Set (Fin 2))) 0
    simp only [Pi.sub_apply, indVec_apply_mem (Set.mem_singleton (0 : Fin 2)),
      Real.norm_eq_abs] at h0
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
      (by rw [hz_eq]; exact (hy_norm.actGraphNorm_mem_Icc hh 0).2))] at h0
  calc C * ε ^ 2 = (C * r ^ 3) * r ^ 5 := by dsimp [ε]; ring
    _ < (1 / 8 : ℝ) * r ^ 5 := mul_lt_mul_of_pos_right hCr3 (pow_pos hr_pos 5)
    _ ≤ ‖z - indVec ({0} : Set (Fin 2))‖ := h1_sub_z0.trans hle_norm

end MISAttractivity

section NonMaximalRepulsion

private lemma exists_notMem_no_adj_of_not_maximal {V : Type*} {G : SimpleGraph V}
    {S : Set V} (hS : G.IsIndepSet S) (hnmax : ¬ Maximal G.IsIndepSet S) :
    ∃ i₀ ∉ S, ∀ j ∈ S, ¬ G.Adj i₀ j := by
  by_contra hnone; push Not at hnone
  exact hnmax ⟨hS, fun T hT hST i hiT ↦ by_contra fun hiS ↦
    let ⟨j, hjS, hadj⟩ := hnone i hiS; hT hiT (hST hjS) (G.ne_of_adj hadj) hadj⟩

/-- Lyapunov instability of every non-maximal independent set: arbitrarily close to `indVec S`
there exist strictly positive vectors `x` whose image under one step of `actGraphNorm G h` jumps
by more than `1 / 2` away from `indVec S`. -/
theorem non_maximal_isIndepSet_unstable {V : Type*} [Fintype V] (G : SimpleGraph V)
    {S : Set V} (hS : G.IsIndepSet S) (hnmax : ¬ Maximal G.IsIndepSet S)
    {h : ℝ → ℝ} (hh : IsActivationFun h) (hc1 : ContinuousWithinAt h (Set.Iic 1) 1) :
    ∀ δ > 0, ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ (∀ i, |x i - indVec S i| < δ) ∧
      ∃ i₀, 1 / 2 < |actGraphNorm G h x i₀ - indVec S i₀| := by
  classical
  obtain ⟨i₀, hi₀, hadj₀⟩ := exists_notMem_no_adj_of_not_maximal hS hnmax
  obtain ⟨ρ', _, hρ'_prop⟩ := Metric.mem_nhdsWithin_iff.mp
    (hc1.tendsto.eventually (lt_mem_nhds (by rw [hh.map_one]; norm_num : (1 / 2 : ℝ) < h 1)))
  intro δ hδ
  let ε₁ := min (δ / 2) (1 / 2); let n : ℝ := Fintype.card V
  let ε₂ := min (δ / 2) (ρ' * ε₁ / (2 * (n + 1)))
  have hε₁ : 0 < ε₁ := lt_min (by positivity) (by norm_num)
  have hε₂ : 0 < ε₂ := lt_min (by positivity) (by positivity)
  let x (i : V) : ℝ := if i ∈ S then 1 else if i = i₀ then ε₁ else ε₂
  have hx_pos i : 0 < x i := by dsimp [x]; split_ifs <;> positivity
  refine ⟨x, hx_pos, fun i ↦ ?_, i₀, ?_⟩
  · dsimp [x]; split_ifs with hiS _
    · simp [indVec_apply_mem hiS, hδ]
    · rw [indVec_apply_notMem hiS, sub_zero, abs_of_pos hε₁]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · rw [indVec_apply_notMem hiS, sub_zero, abs_of_pos hε₂]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · have hgn_le1 := (IsNormalizable.of_pos (G := G) hx_pos).graphNorm_le_one i₀
    have hsum_le : ∑ j ∈ G.neighborFinset i₀, x j ≤ n * ε₂ :=
      (Finset.sum_le_sum fun j hj ↦ by
        have a := (G.mem_neighborFinset i₀ j).mp hj
        have hjS : j ∉ S := fun h ↦ hadj₀ j h a
        change x j ≤ ε₂; simp [x, hjS, a.ne']).trans <| by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) hε₂.le
    have hxi₀ : x i₀ = ε₁ := by simp [x, hi₀]
    have hsum_nn : 0 ≤ ∑ j ∈ G.neighborFinset i₀, x j :=
      Finset.sum_nonneg (s := G.neighborFinset i₀) fun j _ ↦ (hx_pos j).le
    have h1_sub : 1 - graphNorm G x i₀ < ρ' := by
      rw [graphNorm_apply, one_sub_div (by linarith : x i₀ + ∑ j ∈ G.neighborFinset i₀, x j ≠ 0),
        add_sub_cancel_left]
      have hmin : ε₂ ≤ ρ' * ε₁ / (2 * (n + 1)) := min_le_right _ _
      have hn1 : n / (n + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      calc (∑ j ∈ G.neighborFinset i₀, x j) / (x i₀ + ∑ j ∈ G.neighborFinset i₀, x j)
          ≤ (n * ε₂) / ε₁ := div_le_div₀ (by positivity) hsum_le hε₁ (by linarith)
        _ ≤ n * (ρ' * ε₁ / (2 * (n + 1))) / ε₁ := by gcongr
        _ = (ρ' / 2) * (n / (n + 1)) := by field_simp [hε₁.ne']
        _ < ρ' := by nlinarith
    have hact : 1 / 2 < actGraphNorm G h x i₀ := by
      rw [actGraphNorm_apply]; exact hρ'_prop ⟨by
        rwa [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hgn_le1), neg_sub],
        hgn_le1⟩
    rw [indVec_apply_notMem hi₀, sub_zero, abs_of_pos (by linarith)]; exact hact

private lemma div_card_mul_le_graphNorm {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {y : V → ℝ} (hy_nn : ∀ j, 0 ≤ y j) {i : V} {M : ℝ} (hM : 0 < M)
    (hy_i : 0 < y i) (hi_le : y i ≤ M) (hnb : ∀ j ∈ G.neighborFinset i, y j ≤ M) :
    y i / ((Fintype.card V : ℝ) * M) ≤ graphNorm G y i := by
  have hcard : ((G.neighborFinset i).card : ℝ) + 1 ≤ Fintype.card V := by
    have hni : i ∉ G.neighborFinset i := by simp [SimpleGraph.mem_neighborFinset]
    exact_mod_cast Finset.card_lt_card
      ⟨Finset.subset_univ _, fun hsub ↦ hni (hsub (Finset.mem_univ i))⟩
  have hsum_le : ∑ j ∈ G.neighborFinset i, y j ≤ ((G.neighborFinset i).card : ℝ) * M :=
    (Finset.sum_le_sum hnb).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hden : 0 < y i + ∑ j ∈ G.neighborFinset i, y j :=
    by linarith [Finset.sum_nonneg (s := G.neighborFinset i) fun j _ ↦ hy_nn j]
  rw [graphNorm_apply]; exact div_le_div_of_nonneg_left hy_i.le hden (by nlinarith [hM.le])

/-- Non-convergence to non-maximal independent sets: if `0 < h'(0)` and `x` is normalizable
with `x i₀ > 0` at a vertex `i₀ ∉ S` having no neighbor in `S`, then `actGraphNormIter G h k x`
cannot converge to `indVec S`. -/
theorem not_tendsto_non_maximal_isIndepSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    {S : Set V} (_hS : G.IsIndepSet S) {h : ℝ → ℝ} (hh : IsActivationFun h) {h0 : ℝ}
    (hd0 : HasDerivWithinAt h h0 (Set.Ici 0) 0) (hh0 : 0 < h0) {x : V → ℝ}
    (hx : IsNormalizable G x) {i₀ : V} (hi₀ : i₀ ∉ S) (hadj : ∀ j ∈ S, ¬ G.Adj i₀ j)
    (hxi₀ : 0 < x i₀) :
    ¬ Filter.Tendsto (fun k ↦ actGraphNormIter G h k x) Filter.atTop (nhds (indVec S)) := by
  classical
  intro htend
  let U_fin := Finset.univ.filter fun i : V ↦ i ∉ S ∧ (∀ j ∈ S, ¬ G.Adj i j) ∧ 0 < x i
  have hU_ne : U_fin.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀, hadj, hxi₀⟩⟩
  let W_fin := Finset.univ.filter fun w : V ↦ w ∉ S ∧ (∃ j ∈ S, G.Adj w j) ∧ 0 < x w
  let n : ℝ := Fintype.card V
  have hn_pos : 0 < n := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i₀⟩)
  obtain ⟨t₀, ht₀_pos, ht₀_le1, ht₀_ge⟩ :=
    slope_ge_of_hasDerivWithinAt hh.map_zero hd0 (by linarith : h0 / 2 < h0)
  let xk (k : ℕ) := actGraphNormIter G h k x
  have hxk_norm k : IsNormalizable G (xk k) := hx.actGraphNormIter hh k
  have hxk_nn k i : 0 ≤ xk k i := isNormalizable_nonneg (hxk_norm k) i
  have hxk_pos k i : 0 < xk k i ↔ 0 < x i := by
    simpa [mem_supp_iff] using Set.ext_iff.mp (hx.supp_actGraphNormIter hh k) i
  let MU k := U_fin.sup' hU_ne fun i ↦ xk k i
  have hMU_pos k : 0 < MU k := by
    obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hU_ne fun i ↦ xk k i
    dsimp [MU]; rw [heq, hxk_pos]; exact (Finset.mem_filter.mp hi).2.2.2
  have hcoord := tendsto_pi_nhds.mp htend
  have hinv_le1 : 1 / n ≤ 1 :=
    div_le_one_of_le₀ (Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨i₀⟩)) hn_pos.le
  let ε_bd := min (h (1 / n)) (h t₀)
  have hε_pos : 0 < ε_bd :=
    lt_min (hh.map_pos (by positivity) hinv_le1) (hh.map_pos ht₀_pos ht₀_le1)
  have hlow (k : ℕ) (i : V) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (he : ε_bd ≤ h t)
      (hg : t ≤ graphNorm G (xk k) i) (hlt : xk (k + 1) i < ε_bd) : False := by
    have hx1 : h t ≤ xk (k + 1) i := by
      dsimp [xk]; rw [actGraphNormIter_succ, actGraphNorm_apply]
      exact hh.monoOn ⟨ht0, ht1⟩ ((hxk_norm k).graphNorm_mem_Icc i) hg
    linarith
  have hdom k (s : V) (hs : xk k s = MU k) (hnb : ∀ j ∈ G.neighborFinset s, xk k j ≤ MU k)
      (hlt : xk (k + 1) s < ε_bd) : False := by
    have h1 := div_card_mul_le_graphNorm G (hxk_nn k) (hMU_pos k) (hs ▸ hMU_pos k) hs.le hnb
    rw [show xk k s / ((Fintype.card V : ℝ) * MU k) = 1 / n by
      dsimp [n]; rw [hs]; field_simp [(hMU_pos k).ne', hn_pos.ne']] at h1
    exact hlow k s (1 / n) (by positivity) hinv_le1 (min_le_left _ _) h1 hlt
  have hlim0 {i : V} (hi : i ∉ S) {b : ℝ} (hb : 0 < b) : ∀ᶠ k in Filter.atTop, xk k i < b := by
    have h' := hcoord i; rw [indVec_apply_notMem hi] at h'; exact h'.eventually (gt_mem_nhds hb)
  by_cases hW : W_fin.Nonempty
  · have hh0_lt1 := hh.hasDerivWithinAt_zero_lt_one hd0
    let θ := (1 + h0) / 2; let θ' := (h0 + θ) / 2; let η := 1 - θ' / θ
    have hθ_pos : 0 < θ := by dsimp [θ]; linarith
    have hθ'_pos : 0 < θ' := by dsimp [θ', θ]; linarith
    have h1η_eq : 1 - η = θ' / θ := by dsimp [η]; ring
    have h1η_pos : 0 < 1 - η := by rw [h1η_eq]; positivity
    have hη_pos : 0 < η := by dsimp [η]; rw [sub_pos, div_lt_one hθ_pos]; dsimp [θ', θ]; linarith
    obtain ⟨t₁, ht₁_pos, ht₁_le⟩ :=
      slope_le_of_hasDerivWithinAt hh.map_zero hd0 (by dsimp [θ', θ]; linarith : h0 < θ')
    let MW k := W_fin.sup' hW fun w ↦ xk k w
    have hMW_pos k : 0 < MW k := by
      obtain ⟨w, hw, heq⟩ := Finset.exists_mem_eq_sup' hW fun w ↦ xk k w
      dsimp [MW]; rw [heq, hxk_pos]; exact (Finset.mem_filter.mp hw).2.2.2
    have hS_ev : ∀ᶠ k in Filter.atTop, ∀ s ∈ S, 1 - η ≤ xk k s :=
      Filter.eventually_all.mpr fun s ↦ by
        by_cases hs : s ∈ S
        · exact ((hcoord s).eventually (lt_mem_nhds
            (by simpa [indVec_apply_mem hs] using sub_lt_self 1 hη_pos))).mono fun _ h _ ↦ h.le
        · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hs
    have hoff_ev : ∀ᶠ k in Filter.atTop, ∀ i ∉ S, xk k i < ε_bd :=
      Filter.eventually_all.mpr fun i ↦ by
        by_cases hi : i ∈ S
        · exact Filter.Eventually.of_forall fun _ h ↦ absurd hi h
        · exact (hlim0 hi hε_pos).mono fun _ h _ ↦ h
    have hW_ev : ∀ᶠ k in Filter.atTop,
        ∀ w ∈ W_fin, xk k w ≤ min ((1 - η) * t₁) (h0 / (4 * n * θ)) :=
      (Filter.eventually_all_finset W_fin).mpr fun w hw ↦
        (hlim0 (Finset.mem_filter.mp hw).2.1
          (lt_min (mul_pos h1η_pos ht₁_pos) (by positivity))).mono fun _ ↦ le_of_lt
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hS_ev.and (hoff_ev.and hW_ev))
    have hstep : ∀ k ≥ K, MU k < MW k ∧ MU (k + 1) / MW (k + 1) ≥ 2 * (MU k / MW k) := by
      intro k hk
      obtain ⟨hSk, _, hWk⟩ := hK k hk; obtain ⟨_, hoffk1, _⟩ := hK (k + 1) (by omega)
      obtain ⟨iStar, hiStar_mem, hiStar_eq⟩ := Finset.exists_mem_eq_sup' hU_ne fun i ↦ xk k i
      have hstar : xk k iStar = MU k := hiStar_eq.symm
      have hiP := (Finset.mem_filter.mp hiStar_mem).2
      have hnb_bd j (hj : j ∈ G.neighborFinset iStar) : xk k j ≤ max (MU k) (MW k) := by
        have hjS : j ∉ S := fun h ↦ hiP.2.1 j h ((G.mem_neighborFinset iStar j).mp hj)
        by_cases hj_pos : 0 < x j
        · by_cases hj_adjS : ∃ s ∈ S, G.Adj j s
          · exact (Finset.le_sup' (fun w ↦ xk k w) (Finset.mem_filter.mpr
              ⟨Finset.mem_univ j, hjS, hj_adjS, hj_pos⟩)).trans (le_max_right _ _)
          · push Not at hj_adjS; exact (Finset.le_sup' (fun i ↦ xk k i) (Finset.mem_filter.mpr
              ⟨Finset.mem_univ j, hjS, hj_adjS, hj_pos⟩)).trans (le_max_left _ _)
        · rw [le_antisymm (not_lt.mp fun hp ↦ hj_pos ((hxk_pos k j).mp hp)) (hxk_nn k j)]
          exact (hMU_pos k).le.trans (le_max_left _ _)
      have hlt : MU k < MW k := by
        by_contra hle; push Not at hle
        exact hdom k iStar hstar (fun j hj ↦ by simpa [max_eq_left hle] using hnb_bd j hj)
          (hoffk1 iStar hiP.1)
      have hgn_ge : MU k / (n * MW k) ≤ graphNorm G (xk k) iStar := by
        simpa [hstar, show (Fintype.card V : ℝ) = n from rfl] using div_card_mul_le_graphNorm G
          (hxk_nn k) (hMW_pos k) ((hxk_pos k iStar).mpr hiP.2.2) (hstar ▸ hlt.le)
          fun j hj ↦ by simpa [max_eq_right hlt.le] using hnb_bd j hj
      have hgn_lt : graphNorm G (xk k) iStar < t₀ := by
        by_contra hge; push Not at hge
        exact hlow k iStar t₀ ht₀_pos.le ht₀_le1 (min_le_right _ _) hge (hoffk1 iStar hiP.1)
      have hMU_succ : (h0 / (2 * n)) * (MU k / MW k) ≤ MU (k + 1) := by
        refine le_trans ?_ (Finset.le_sup' (fun i ↦ xk (k + 1) i) hiStar_mem)
        dsimp [xk]; rw [actGraphNormIter_succ, actGraphNorm_apply]
        calc (h0 / (2 * n)) * (MU k / MW k) = (h0 / 2) * (MU k / (n * MW k)) := by ring
          _ ≤ (h0 / 2) * graphNorm G (xk k) iStar :=
              mul_le_mul_of_nonneg_left hgn_ge (by positivity)
          _ ≤ h (graphNorm G (xk k) iStar) :=
              ht₀_ge _ ⟨(hxk_norm k).graphNorm_nonneg iStar, hgn_lt.le⟩
      have hMW_succ : MW (k + 1) ≤ θ * MW k := by
        dsimp [MW]; rw [Finset.sup'_le_iff]; intro w hw
        obtain ⟨s, hsS, hws⟩ := (Finset.mem_filter.mp hw).2.2.1
        have hgn_w : graphNorm G (xk k) w ≤ xk k w / (1 - η) := by
          rw [graphNorm_apply]
          have := (hSk s hsS).trans
            (Finset.single_le_sum (fun j _ ↦ hxk_nn k j) ((G.mem_neighborFinset w s).mpr hws))
          exact div_le_div_of_nonneg_left (hxk_nn k w) h1η_pos (by linarith [hxk_nn k w])
        have hx1 : xk (k + 1) w ≤ θ * xk k w := by
          dsimp [xk]; rw [actGraphNormIter_succ, actGraphNorm_apply]
          calc h (graphNorm G (xk k) w) ≤ θ' * graphNorm G (xk k) w := ht₁_le _
                ⟨(hxk_norm k).graphNorm_nonneg w, hgn_w.trans ((div_le_iff₀ h1η_pos).mpr
                  (by linarith [(hWk w hw).trans (min_le_left _ _)]))⟩
            _ ≤ θ' * (xk k w / (1 - η)) := mul_le_mul_of_nonneg_left hgn_w hθ'_pos.le
            _ = θ * xk k w := by rw [h1η_eq]; field_simp [hθ'_pos.ne', hθ_pos.ne']
        exact hx1.trans (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun u ↦ xk k u) hw) hθ_pos.le)
      have h2θ : 2 * θ * MW k ≤ h0 / (2 * n) := by
        have hMWk : MW k ≤ h0 / (4 * n * θ) :=
          Finset.sup'_le hW _ fun w hw ↦ (hWk w hw).trans (min_le_right _ _)
        have := mul_le_mul_of_nonneg_left hMWk (by positivity : 0 ≤ 2 * θ)
        rwa [show 2 * θ * (h0 / (4 * n * θ)) = h0 / (2 * n) by
          field_simp [hθ_pos.ne']; ring] at this
      have hr_nn : 0 ≤ MU k / MW k := div_nonneg (hMU_pos k).le (hMW_pos k).le
      refine ⟨hlt, ?_⟩; rw [ge_iff_le, le_div_iff₀ (hMW_pos (k + 1))]
      calc 2 * (MU k / MW k) * MW (k + 1) ≤ 2 * (MU k / MW k) * (θ * MW k) :=
            mul_le_mul_of_nonneg_left hMW_succ (mul_nonneg zero_le_two hr_nn)
        _ = (2 * θ * MW k) * (MU k / MW k) := by ring
        _ ≤ (h0 / (2 * n)) * (MU k / MW k) := mul_le_mul_of_nonneg_right h2θ hr_nn
        _ ≤ MU (k + 1) := hMU_succ
    have hgeom (m : ℕ) : 2 ^ m * (MU K / MW K) ≤ MU (K + m) / MW (K + m) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show K + (m + 1) = (K + m) + 1 by ring, pow_succ']
        linarith [(hstep (K + m) (by omega)).2]
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (MW K / MU K) (by norm_num : (1 : ℝ) < 2)
    have h1_lt : 1 < 2 ^ m * (MU K / MW K) := by
      have := mul_lt_mul_of_pos_right hm (div_pos (hMU_pos K) (hMW_pos K))
      rwa [show (MW K / MU K) * (MU K / MW K) = 1 by
        field_simp [(hMU_pos K).ne', (hMW_pos K).ne']] at this
    have h1_le : 1 ≤ MU (K + m) / MW (K + m) := h1_lt.le.trans (hgeom m)
    rw [le_div_iff₀ (hMW_pos (K + m)), one_mul] at h1_le; linarith [(hstep (K + m) (by omega)).1]
  · obtain ⟨K', hK'⟩ := Filter.eventually_atTop.mp
      ((Filter.eventually_all_finset U_fin).mpr
        fun i hi ↦ hlim0 (Finset.mem_filter.mp hi).2.1 hε_pos)
    obtain ⟨iStar, hiStar_mem, hiStar_eq⟩ := Finset.exists_mem_eq_sup' hU_ne fun i ↦ xk K' i
    have hiP := (Finset.mem_filter.mp hiStar_mem).2
    refine hdom K' iStar hiStar_eq.symm (fun j hj ↦ ?_) (hK' (K' + 1) (by omega) iStar hiStar_mem)
    have hjS : j ∉ S := fun h ↦ hiP.2.1 j h ((G.mem_neighborFinset iStar j).mp hj)
    by_cases hj_pos : 0 < x j
    · exact Finset.le_sup' (fun i ↦ xk K' i) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjS,
        fun s hs a ↦ hW ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjS, ⟨s, hs, a⟩, hj_pos⟩⟩,
        hj_pos⟩)
    · rw [le_antisymm (not_lt.mp fun hp ↦ hj_pos ((hxk_pos K' j).mp hp)) (hxk_nn K' j)]
      exact (hMU_pos K').le

/-- Strictly positive trajectories cannot converge to a non-maximal independent set when
`0 < h'(0)`. -/
theorem not_tendsto_non_maximal_isIndepSet_of_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    {S : Set V} (hS : G.IsIndepSet S) (hnmax : ¬ Maximal G.IsIndepSet S)
    {h : ℝ → ℝ} (hh : IsActivationFun h) {h0 : ℝ}
    (hd0 : HasDerivWithinAt h h0 (Set.Ici 0) 0) (hh0 : 0 < h0) {x : V → ℝ} (hx : ∀ i, 0 < x i) :
    ¬ Filter.Tendsto (fun k ↦ actGraphNormIter G h k x) Filter.atTop (nhds (indVec S)) := by
  obtain ⟨i₀, hi₀, hadj₀⟩ := exists_notMem_no_adj_of_not_maximal hS hnmax
  exact not_tendsto_non_maximal_isIndepSet G hS hh hd0 hh0 (IsNormalizable.of_pos hx)
    hi₀ hadj₀ (hx i₀)

/-- Boundary convergence on `P_3` to a non-maximal independent set: for any activation function
left-continuous at `1` (even with `h' > 0` everywhere on `[0, 1]`), the trajectory from
`![1, δ, 0]` (`0 < δ < 1 / 2`) converges to `indVec {0}`. -/
theorem P3_boundary_converges_to_non_maximal {h : ℝ → ℝ} (hh : IsActivationFun h)
    (hc1 : ContinuousWithinAt h (Set.Iic 1) 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    Filter.Tendsto (fun k ↦ actGraphNormIter (SimpleGraph.pathGraph 3) h k ![1, δ, 0])
      Filter.atTop (nhds (indVec ({0} : Set (Fin 3)))) := by
  let G := SimpleGraph.pathGraph 3; let x₀ : Fin 3 → ℝ := ![1, δ, 0]
  have hx₀_norm : IsNormalizable G x₀ := by
    rw [isNormalizable_def]
    refine ⟨fun i ↦ by fin_cases i <;> simp [x₀, hδ0.le], fun i ↦ ?_⟩
    fin_cases i
    · exact Or.inl (by simp [x₀])
    · exact Or.inl (by simpa [x₀] using hδ0)
    · exact Or.inr ⟨1, SimpleGraph.pathGraph_adj.mpr (Or.inr rfl), by simpa [x₀] using hδ0⟩
  let xk k := actGraphNormIter G h k x₀
  have hxk_norm k := hx₀_norm.actGraphNormIter hh k
  have hxk_supp k : supp (xk k) = supp x₀ := hx₀_norm.supp_actGraphNormIter hh k
  have hxk2 k : xk k 2 = 0 := le_antisymm
    (not_lt.mp ((mem_supp_iff _ _).not.mp (by rw [hxk_supp k, mem_supp_iff]; simp [x₀])))
    (isNormalizable_nonneg (hxk_norm k) 2)
  have hxk0_pos k : 0 < xk k 0 :=
    (mem_supp_iff _ _).mp (by rw [hxk_supp k, mem_supp_iff]; simp [x₀])
  have hxk1_pos k : 0 < xk k 1 :=
    (mem_supp_iff _ _).mp (by rw [hxk_supp k, mem_supp_iff]; simpa [x₀] using hδ0)
  let r k := xk k 1 / xk k 0; have hr_pos k : 0 < r k := div_pos (hxk1_pos k) (hxk0_pos k)
  have hgn0 k : graphNorm G (xk k) 0 = 1 / (1 + r k) := by
    rw [graphNorm_apply, pathGraph3_neighborFinset_zero, Finset.sum_singleton]
    dsimp [r]; field_simp [(hxk0_pos k).ne']
  have hgn1 k : graphNorm G (xk k) 1 = r k / (1 + r k) := by
    rw [graphNorm_apply, pathGraph3_neighborFinset_one, Finset.sum_pair (by decide), hxk2 k,
      add_zero]; dsimp [r]; field_simp [(hxk0_pos k).ne']; ring
  have hr_step k (hrk1 : r k < 1) : r (k + 1) < r k := by
    let u := r k / (1 + r k); let v := 1 / (1 + r k)
    have hu0 : 0 < u := div_pos (hr_pos k) (by linarith [hr_pos k])
    have huhalf : u < 1 / 2 := by
      dsimp [u]; rw [div_lt_div_iff₀ (by linarith [hr_pos k]) (by norm_num)]; linarith
    have hv1 : v ≤ 1 := (div_le_one (by linarith [hr_pos k])).mpr (by linarith [hr_pos k])
    have hhv_pos : 0 < h v := hh.map_pos (div_pos one_pos (by linarith [hr_pos k])) hv1
    have hr_succ : r (k + 1) = h u / h v := by
      dsimp [r, xk]; rw [actGraphNormIter_succ, actGraphNorm_apply, actGraphNorm_apply, hgn0, hgn1]
    rw [hr_succ, div_lt_iff₀ hhv_pos]
    calc h u < (h v / v) * u :=
          hh.secant_lt hu0 huhalf (div_lt_div_of_pos_right hrk1 (by linarith [hr_pos k])) hv1
      _ = r k * h v := by dsimp [u, v]; field_simp [(by linarith [hr_pos k] : 1 + r k ≠ 0)]
  have hr_lt1 k : r k < 1 := by
    induction k with
    | zero => simpa [r, xk, x₀] using lt_trans hδ1 (by norm_num)
    | succ k ih => exact lt_trans (hr_step k ih) ih
  have hr_lim : Filter.Tendsto r Filter.atTop (nhds (⨅ k, r k)) :=
    tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k ↦ (hr_step k (hr_lt1 k)).le)
      ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ (hr_pos k).le⟩
  let L := ⨅ k, r k
  have hL_nn : 0 ≤ L := le_ciInf fun k ↦ (hr_pos k).le
  have hL_lt1 : L < 1 := lt_of_le_of_lt
    ((ciInf_le ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ (hr_pos k).le⟩ 0).trans_eq (by simp [r, xk, x₀]))
    (lt_trans hδ1 (by norm_num))
  have hL_eq0 : L = 0 := by
    by_contra hL0
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL0)
    let uStar := L / (1 + L); let vStar := 1 / (1 + L)
    have hu_pos : 0 < uStar := div_pos hL_pos (by linarith)
    have hu_half : uStar < 1 / 2 := by
      dsimp [uStar]; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hv_half : 1 / 2 < vStar := by
      dsimp [vStar]; rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hv_lt1 : vStar < 1 := by dsimp [vStar]; rw [div_lt_one (by linarith)]; linarith
    have hcont : ContinuousAt h uStar ∧ ContinuousAt h vStar := by
      rcases hh.convex_or_sigmoid with hconv | ⟨_, hc1', hc2'⟩
      · have hc := IsActivationFun.continuousOn_of_strictConvexOn hconv
        exact ⟨hc.continuousAt (Ioo_mem_nhds hu_pos (by linarith)),
          hc.continuousAt (Ioo_mem_nhds (by linarith) hv_lt1)⟩
      · have hc := IsActivationFun.continuousOn_Ioo_of_sigmoid hc1' hc2'
        exact ⟨hc.1.continuousAt (Ioo_mem_nhds hu_pos hu_half),
          hc.2.continuousAt (Ioo_mem_nhds hv_half hv_lt1)⟩
    have hhv_pos : 0 < h vStar := hh.map_pos (by linarith) hv_lt1.le
    have hsucc : Filter.Tendsto (fun k ↦ r (k + 1)) Filter.atTop (nhds (h uStar / h vStar)) := by
      rw [show (fun k ↦ r (k + 1)) = fun k ↦ h (r k / (1 + r k)) / h (1 / (1 + r k)) from by
        ext k; dsimp [r, xk]
        rw [actGraphNormIter_succ, actGraphNorm_apply, actGraphNorm_apply, hgn0 k, hgn1 k]]
      exact (hcont.1.tendsto.comp (hr_lim.div (tendsto_const_nhds.add hr_lim) (by linarith))).div
        (hcont.2.tendsto.comp (tendsto_const_nhds.div (tendsto_const_nhds.add hr_lim)
          (by linarith))) hhv_pos.ne'
    have hL_eq := tendsto_nhds_unique ((Filter.tendsto_add_atTop_iff_nat 1).mpr hr_lim) hsucc
    rw [eq_div_iff hhv_pos.ne'] at hL_eq
    have hlt : h uStar < h vStar * L := calc
      h uStar < (h vStar / vStar) * uStar :=
          hh.secant_lt hu_pos hu_half (div_lt_div_of_pos_right hL_lt1 (by linarith)) hv_lt1.le
      _ = h vStar * L := by dsimp [uStar, vStar]; field_simp [(by linarith : 1 + L ≠ 0)]
    linarith
  have hr0 : Filter.Tendsto r Filter.atTop (nhds 0) := hL_eq0 ▸ hr_lim
  refine tendsto_pi_nhds.mpr fun i ↦ ?_; fin_cases i <;> dsimp
  · rw [indVec_apply_mem (Set.mem_singleton (0 : Fin 3))]
    have hv_lim : Filter.Tendsto (fun k ↦ 1 / (1 + r k)) Filter.atTop (nhdsWithin 1 (Set.Iic 1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
        convert (tendsto_const_nhds (x := (1 : ℝ))).div (tendsto_const_nhds.add hr0)
          (by norm_num : (1 : ℝ) + 0 ≠ 0) using 1; norm_num)
        (Filter.Eventually.of_forall fun k ↦ by
          rw [Set.mem_Iic, div_le_one (by linarith [hr_pos k])]; linarith [hr_pos k])
    have h1 := hc1.tendsto.comp hv_lim; rw [hh.map_one] at h1
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp
      (h1.congr fun k ↦ by dsimp [xk]; rw [actGraphNormIter_succ, actGraphNorm_apply, hgn0 k])
  · rw [indVec_apply_notMem (by decide : (1 : Fin 3) ∉ ({0} : Set (Fin 3)))]
    have hu_lim : Filter.Tendsto (fun k ↦ r k / (1 + r k)) Filter.atTop (nhds 0) := by
      convert hr0.div (tendsto_const_nhds.add hr0) (by norm_num : (1 : ℝ) + 0 ≠ 0) using 1; norm_num
    refine (Filter.tendsto_add_atTop_iff_nat 1).mp (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hu_lim (fun k ↦ (hxk1_pos (k + 1)).le) fun k ↦ ?_)
    dsimp [xk]; rw [actGraphNormIter_succ, actGraphNorm_apply, hgn1 k]
    exact (hh.lt_self_of_mem_Ioo (div_pos (hr_pos k) (by linarith [hr_pos k])) (by
      rw [div_lt_div_iff₀ (by linarith [hr_pos k]) (by norm_num)]; linarith [hr_lt1 k])).le
  · rw [indVec_apply_notMem (by decide : (2 : Fin 3) ∉ ({0} : Set (Fin 3))),
      show (fun k ↦ xk k 2) = fun _ ↦ 0 from funext hxk2]; exact tendsto_const_nhds

/-- Explicit `P_3` boundary instance with `h = powerActivation 2 1`, where `∀ y ∈ [0, 1]`,
`h'(y) > 0`, yet `![1, δ, 0]` converges to the non-maximal independent set `indVec {0}`. -/
theorem P3_boundary_converges_powerActivation_two_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < deriv (powerActivation 2 1) y) ∧
      Filter.Tendsto
        (fun k ↦ actGraphNormIter (SimpleGraph.pathGraph 3) (powerActivation 2 1) k ![1, δ, 0])
        Filter.atTop (nhds (indVec ({0} : Set (Fin 3)))) := by
  refine ⟨fun y hy ↦ ?_, P3_boundary_converges_to_non_maximal
    (isActivationFun_powerActivation one_lt_two zero_le_one)
    (continuousWithinAt_powerActivation_one one_lt_two zero_le_one) hδ0 hδ1⟩
  rw [(hasDerivAt_powerActivation (a := 2) (t := 1) (x := y) one_lt_two).deriv]
  exact div_pos (mul_pos two_pos (Real.rpow_pos_of_pos (by linarith [hy.1]) _)) (by norm_num)

/-- Boundedness of the Jacobian trace along the curve `indVec {0} + ![0, δ², δ]` (`0 < δ ≤ 1`):
on `P_3`, `|Tr(J(indVec {0} + ![0, δ², δ]))| ≤ 4 * M` whenever `|h'| ≤ M` on `[0, 1]`. -/
theorem P3_jacobian_trace_bounded_along_curve (h' : ℝ → ℝ) (M : ℝ)
    (hM : ∀ t ∈ Set.Icc 0 1, |h' t| ≤ M) :
    ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      |Matrix.trace (actGraphNormJacobian (SimpleGraph.pathGraph 3) h'
        (indVec ({0} : Set (Fin 3)) + ![0, δ ^ 2, δ]))| ≤ 4 * M := by
  intro δ ⟨hδ0, hδ1⟩
  let G := SimpleGraph.pathGraph 3; let y := indVec ({0} : Set (Fin 3)) + ![0, δ ^ 2, δ]
  have hy0 : y 0 = 1 := by
    dsimp [y]; rw [indVec_apply_mem (Set.mem_singleton (0 : Fin 3))]; norm_num
  have hy1 : y 1 = δ ^ 2 := by
    dsimp [y]; rw [indVec_apply_notMem (by decide : (1 : Fin 3) ∉ ({0} : Set (Fin 3)))]; norm_num
  have hy2 : y 2 = δ := by
    dsimp [y]; rw [indVec_apply_notMem (by decide : (2 : Fin 3) ∉ ({0} : Set (Fin 3)))]; norm_num
  have hgn (i : Fin 3) : |h' (graphNorm G y i)| ≤ M := hM _ ((IsNormalizable.of_pos (G := G) fun j ↦
    by fin_cases j <;> dsimp <;> simp only [hy0, hy1, hy2] <;> positivity).graphNorm_mem_Icc i)
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hgn 0)
  have hJ00 : |actGraphNormJacobian G h' y 0 0| ≤ M := by
    rw [actGraphNormJacobian_apply_self, pathGraph3_neighborFinset_zero, Finset.sum_singleton,
      hy0, hy1, abs_div, abs_mul, mul_div_assoc]
    refine (mul_le_mul (hgn 0) ?_ (by positivity) hM_nn).trans (by rw [mul_one])
    rw [abs_of_nonneg (sq_nonneg δ), abs_of_pos (by positivity), div_le_one (by positivity)]
    nlinarith [sq_nonneg δ]
  have hJ11 : |actGraphNormJacobian G h' y 1 1| ≤ 2 * M := by
    rw [actGraphNormJacobian_apply_self, pathGraph3_neighborFinset_one,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), hy0, hy1, hy2, abs_div, abs_mul, mul_div_assoc]
    have hfr : |1 + δ| / |(δ ^ 2 + (1 + δ)) ^ 2| ≤ 2 := by
      rw [abs_of_pos (by linarith), abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg δ]
    linarith [mul_le_mul (hgn 1) hfr (by positivity) hM_nn]
  have hJ22 : |actGraphNormJacobian G h' y 2 2| ≤ M := by
    rw [actGraphNormJacobian_apply_self, pathGraph3_neighborFinset_two, Finset.sum_singleton,
      hy1, hy2, abs_div, abs_mul, mul_div_assoc]
    refine (mul_le_mul (hgn 2) ?_ (by positivity) hM_nn).trans (by rw [mul_one])
    rw [abs_of_nonneg (sq_nonneg δ), abs_of_pos (by positivity), div_le_one (by positivity),
      show (δ + δ ^ 2) ^ 2 = δ ^ 2 * (1 + δ) ^ 2 by ring]; nlinarith [sq_nonneg δ]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
  linarith [abs_add_le (actGraphNormJacobian G h' y 0 0 + actGraphNormJacobian G h' y 1 1)
    (actGraphNormJacobian G h' y 2 2),
    abs_add_le (actGraphNormJacobian G h' y 0 0) (actGraphNormJacobian G h' y 1 1)]

/-- Boundedness of the Jacobian trace along `indVec {0} + ![0, δ², δ]` for any `h'` continuous
on `[0, 1]`. -/
theorem P3_jacobian_trace_bounded_of_continuousOn {h' : ℝ → ℝ}
    (hc : ContinuousOn h' (Set.Icc 0 1)) :
    ∃ B : ℝ, ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      |Matrix.trace (actGraphNormJacobian (SimpleGraph.pathGraph 3) h'
        (indVec ({0} : Set (Fin 3)) + ![0, δ ^ 2, δ]))| ≤ B := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hc.abs).bddAbove
  exact ⟨4 * M, P3_jacobian_trace_bounded_along_curve h' M (fun t ht ↦ hM ⟨t, ht, rfl⟩)⟩

end NonMaximalRepulsion

end

end Papers.arxiv_2012_07764
