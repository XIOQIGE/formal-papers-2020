module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Pesquet, Audrey Repetti,
   Matthieu Terris, Yves Wiaux, "Learning Maximally Monotone Operators for Image Recovery",
   arXiv:2012.13247v2, https://arxiv.org/abs/2012.13247. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_13247.MaximallyMonotoneNN
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup

import TauCeti.Data.EReal.Operations

/-!
# Examples and Closure Properties of Stationary Maximally Monotone Operators

This module formalizes Examples 2.7–2.11 and Appendix B of Jean-Christophe Pesquet, Audrey
Repetti, Matthieu Terris, and Yves Wiaux, *Learning Maximally Monotone Operators for Image
Recovery* (`arXiv:2012.13247v2`):

- **Unitary conjugation and coordinate decimation**: `conjUnitaryOp`, `piLpProj`, and the
  completeness identity $\sum_{k=1}^K \Pi_k^* \Pi_k = \mathrm{Id}$
  (`sum_piLpProj_adjoint_comp`).
- **Unitary conjugation of product MMOs (Example 2.7)**:
  $U^* (B_1 \times \cdots \times B_K) U$ is a stationary MMO (`example_2_7`,
  `example_2_7_linearIsometryEquiv`).
- **Separable convex potentials precomposed with orthogonal matrices (Example 2.8)**: exact
  subdifferential chain rule
  $\partial (g \circ U) = U^* (\partial \varphi_1 \times \cdots \times \partial \varphi_K) U$
  (`subdifferential_separablePotential_comp_matrixToEuclideanCLM`) and stationarity of
  $\partial (g \circ U)$ (`example_2_8`).
- **Monotone bounded affine operators (Example 2.9)**: every bounded affine operator
  $x \mapsto B x + c$ with $B + B^* \ge 0$, $B^* = -B$, or $B$ cocoercive is a stationary MMO
  (`example_2_9`).
- **Relational inversion (Example 2.10)**: if $A$ is a stationary MMO, then $A^{-1}$ is a
  stationary MMO (`example_2_10`).
- **Scalar rescaling (Example 2.11)**: if $A$ is a stationary MMO and $\rho \neq 0$, then
  $\rho A(\cdot / \rho)$ is a stationary MMO (`example_2_11`).
- **Intended-domain non-vacuity witness**: an explicit $2$-dimensional rotation witness on
  $\mathbb{R}^2$ (`exists_nontrivial_example_2_7_orthogonal_witness`) that is stationary yet not
  separable in the standard coordinate basis.

## Main declarations

- `Papers.arxiv_2012_13247.conjUnitaryOp`
- `Papers.arxiv_2012_13247.piLpProj`, `Papers.arxiv_2012_13247.sum_piLpProj_adjoint_comp`
- `Papers.arxiv_2012_13247.example_2_7`,
  `Papers.arxiv_2012_13247.example_2_7_linearIsometryEquiv`
- `Papers.arxiv_2012_13247.separablePotential`,
  `Papers.arxiv_2012_13247.adjoint_matrixToEuclideanCLM`,
  `Papers.arxiv_2012_13247.subdifferential_separablePotential_comp_matrixToEuclideanCLM`,
  `Papers.arxiv_2012_13247.example_2_8`
- `Papers.arxiv_2012_13247.resolvent_affine_eq`, `Papers.arxiv_2012_13247.example_2_9`
- `Papers.arxiv_2012_13247.resolvent_opInv_one`, `Papers.arxiv_2012_13247.example_2_10`
- `Papers.arxiv_2012_13247.isMaximalMonotone_opSmul_compSmulOp`,
  `Papers.arxiv_2012_13247.resolvent_opSmul_compSmulOp_one`,
  `Papers.arxiv_2012_13247.example_2_11`
- `Papers.arxiv_2012_13247.exists_nontrivial_example_2_7_orthogonal_witness`

## Source correspondence

- Example 2.7 and Appendix B: `conjUnitaryOp`, `piLpProj`, `sum_piLpProj_adjoint_comp`,
  `example_2_7`, `example_2_7_linearIsometryEquiv`.
- Example 2.8 and Appendix B: `separablePotential`, `adjoint_matrixToEuclideanCLM`,
  `subdifferential_separablePotential_comp_matrixToEuclideanCLM`, `example_2_8`.
- Example 2.9 and Appendix B: `resolvent_affine_eq`, `example_2_9`.
- Example 2.10 and Appendix B: `resolvent_opInv_one`, `example_2_10`.
- Example 2.11 and Appendix B: `isMaximalMonotone_opSmul_compSmulOp`,
  `resolvent_opSmul_compSmulOp_one`, `example_2_11`.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2012_13247

/-! ### Unitary Conjugation and Coordinate Projections -/

section UnitaryAndProjections

/-- Conjugation of a set-valued operator $B : E \to \mathcal{P}(E)$ by a bounded linear operator
$U : E \to_L E$, defined by $(U^* B U)(x) = U^*(B(U x))$. -/
noncomputable def conjUnitaryOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (U : E →L[ℝ] E) (B : E → Set E) (x : E) : Set E :=
  U.adjoint '' B (U x)

/-- Definitional unfolding of `conjUnitaryOp`. -/
theorem conjUnitaryOp_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (U : E →L[ℝ] E) (B : E → Set E) (x : E) :
    conjUnitaryOp U B x = U.adjoint '' B (U x) :=
  rfl

/-- Membership characterization for `conjUnitaryOp`. -/
@[simp, grind =]
theorem mem_conjUnitaryOp_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {U : E →L[ℝ] E} {B : E → Set E} {x y : E} :
    y ∈ conjUnitaryOp U B x ↔ ∃ u ∈ B (U x), U.adjoint u = y :=
  Iff.rfl

/-- When $U$ is unitary ($U^* U = \mathrm{Id}$ and $U U^* = \mathrm{Id}$), membership
$y \in (U^* B U)(x)$ is equivalent to $U y \in B(U x)$. -/
theorem mem_conjUnitaryOp_iff_of_unitary {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {U : E →L[ℝ] E}
    (hU_left : U.adjoint.comp U = ContinuousLinearMap.id ℝ E)
    (hU_right : U.comp U.adjoint = ContinuousLinearMap.id ℝ E)
    {B : E → Set E} {x y : E} :
    y ∈ conjUnitaryOp U B x ↔ U y ∈ B (U x) := by
  rw [mem_conjUnitaryOp_iff]
  refine ⟨?_, fun hy ↦ ⟨U y, hy, DFunLike.congr_fun hU_left y⟩⟩
  rintro ⟨u, hu, rfl⟩
  have heq : U (U.adjoint u) = u := DFunLike.congr_fun hU_right u
  rwa [heq]

/-- Coordinate projection $\Pi_k : \mathcal{H}_1 \times \cdots \times \mathcal{H}_K \to_L
\mathcal{H}_k$ on a finite $L^2$-Hilbert product space `PiLp 2 H`. -/
def piLpProj {K : ℕ} (H : Fin K → Type*) [∀ k, NormedAddCommGroup (H k)]
    [∀ k, InnerProductSpace ℝ (H k)] (k : Fin K) : PiLp 2 H →L[ℝ] H k where
  toFun x := x k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 H k

/-- Definitional unfolding of `piLpProj`. -/
theorem piLpProj_def {K : ℕ} (H : Fin K → Type*) [∀ k, NormedAddCommGroup (H k)]
    [∀ k, InnerProductSpace ℝ (H k)] (k : Fin K) :
    (piLpProj H k : PiLp 2 H → H k) = fun x ↦ x k :=
  rfl

/-- Pointwise evaluation of `piLpProj`. -/
@[simp, grind =]
theorem piLpProj_apply {K : ℕ} (H : Fin K → Type*) [∀ k, NormedAddCommGroup (H k)]
    [∀ k, InnerProductSpace ℝ (H k)] (k : Fin K) (x : PiLp 2 H) :
    piLpProj H k x = x k :=
  rfl

/-- Completeness of the coordinate projections on a finite $L^2$-Hilbert product:
$\sum_{k=1}^K \Pi_k^* \Pi_k = \mathrm{Id}$. -/
theorem sum_piLpProj_adjoint_comp {K : ℕ} (H : Fin K → Type*)
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
    [∀ k, CompleteSpace (H k)] :
    ∑ k : Fin K, (piLpProj H k).adjoint.comp (piLpProj H k) =
      ContinuousLinearMap.id ℝ (PiLp 2 H) := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun z ↦ ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, sum_inner, ContinuousLinearMap.adjoint_inner_left,
    piLpProj_apply, PiLp.inner_apply]

end UnitaryAndProjections

/-! ### Unitary Conjugation of Product Maximally Monotone Operators -/

section UnitaryProductMMO

private lemma sum_comp_piLpProj_adjoint_comp {K : ℕ} {H : Fin K → Type*}
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
    [∀ k, CompleteSpace (H k)] (U : PiLp 2 H →L[ℝ] PiLp 2 H)
    (hU_left : U.adjoint.comp U = ContinuousLinearMap.id ℝ (PiLp 2 H)) :
    ∑ k : Fin K, ((piLpProj H k).comp U).adjoint.comp ((piLpProj H k).comp U) =
      ContinuousLinearMap.id ℝ (PiLp 2 H) := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun z ↦ ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, sum_inner, ContinuousLinearMap.adjoint_inner_left,
    piLpProj_apply]
  have hU_inner : ⟪U x, U z⟫_ℝ = ⟪x, z⟫_ℝ := by
    calc ⟪U x, U z⟫_ℝ
        = ⟪(U.adjoint.comp U) x, z⟫_ℝ := by
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪x, z⟫_ℝ := by rw [hU_left, ContinuousLinearMap.id_apply]
  rw [← hU_inner, PiLp.inner_apply]

/-- If $(B_k)_{1 \le k \le K}$ are maximally monotone operators on real Hilbert spaces
$(\mathcal{H}_k)_{1 \le k \le K}$ and $U : \mathcal{H} \to_L \mathcal{H}$ is unitary on
$\mathcal{H} = \mathcal{H}_1 \times \cdots \times \mathcal{H}_K$, then
$U^* (B_1 \times \cdots \times B_K) U$ is a stationary maximally monotone operator. -/
theorem example_2_7 {K : ℕ} {H : Fin K → Type*}
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
    [∀ k, CompleteSpace (H k)]
    (B : (k : Fin K) → H k → Set (H k))
    (hB : ∀ k : Fin K, MonotoneOperator.IsMaximalMonotone (B k))
    (U : PiLp 2 H →L[ℝ] PiLp 2 H)
    (hU_left : U.adjoint.comp U = ContinuousLinearMap.id ℝ (PiLp 2 H))
    (hU_right : U.comp U.adjoint = ContinuousLinearMap.id ℝ (PiLp 2 H)) :
    IsStationaryMMO H (conjUnitaryOp U (piLpProdOp B)) := by
  let P : (k : Fin K) → PiLp 2 H →L[ℝ] H k := fun k ↦ (piLpProj H k).comp U
  have hP : ∑ k : Fin K, (P k).adjoint.comp (P k) = ContinuousLinearMap.id ℝ (PiLp 2 H) :=
    sum_comp_piLpProj_adjoint_comp U hU_left
  have hB_max : MonotoneOperator.IsMaximalMonotone (piLpProdOp B) :=
    isMaximalMonotone_piLpProdOp hB
  have hsurj : ∀ y : PiLp 2 H, ∃ x : PiLp 2 H, y - x ∈ conjUnitaryOp U (piLpProdOp B) x := by
    intro y
    let z : PiLp 2 H := MonotoneOperator.resolvent (piLpProdOp B) 1 (U y)
    refine ⟨U.adjoint z, (mem_conjUnitaryOp_iff_of_unitary hU_left hU_right).mpr ?_⟩
    have hUz : U (U.adjoint z) = z := DFunLike.congr_fun hU_right z
    rw [map_sub, hUz]
    simpa [z] using hB_max.sub_resolvent_mem one_pos (U y)
  have hmonk : ∀ k : Fin K, ∀ p q p' q' : PiLp 2 H,
      p' ∈ conjUnitaryOp U (piLpProdOp B) p →
      q' ∈ conjUnitaryOp U (piLpProdOp B) q →
      0 ≤ ⟪P k (p - q), P k (p' - q')⟫_ℝ := by
    intro k p q p' q' hp' hq'
    rw [mem_conjUnitaryOp_iff_of_unitary hU_left hU_right, mem_piLpProdOp_iff] at hp' hq'
    simp only [P, ContinuousLinearMap.comp_apply, map_sub, piLpProj_apply]
    exact (hB k).isSetMonotone (hp' k) (hq' k)
  exact isStationaryMMO_of_resolvent_range P hP hsurj hmonk

/-- Unitary-equivalence form of `example_2_7`: if $(B_k)_{1 \le k \le K}$ are maximally monotone
operators on real Hilbert spaces $(\mathcal{H}_k)_{1 \le k \le K}$ and
$U : \mathcal{H} \simeq_{li} \mathcal{H}$ is a linear isometry equivalence on
$\mathcal{H} = \mathcal{H}_1 \times \cdots \times \mathcal{H}_K$, then
$U^* (B_1 \times \cdots \times B_K) U$ is a stationary maximally monotone operator. -/
theorem example_2_7_linearIsometryEquiv {K : ℕ} {H : Fin K → Type*}
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
    [∀ k, CompleteSpace (H k)]
    (B : (k : Fin K) → H k → Set (H k))
    (hB : ∀ k : Fin K, MonotoneOperator.IsMaximalMonotone (B k))
    (U : PiLp 2 H ≃ₗᵢ[ℝ] PiLp 2 H) :
    IsStationaryMMO H
      (conjUnitaryOp U.toContinuousLinearEquiv.toContinuousLinearMap (piLpProdOp B)) := by
  let Uclm : PiLp 2 H →L[ℝ] PiLp 2 H := U.toContinuousLinearEquiv.toContinuousLinearMap
  have hadj : Uclm.adjoint = U.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪x, U y⟫_ℝ = ⟪U.symm x, y⟫_ℝ
    simpa only [LinearIsometryEquiv.apply_symm_apply] using U.inner_map_map (U.symm x) y
  have hU_left : Uclm.adjoint.comp Uclm = ContinuousLinearMap.id ℝ (PiLp 2 H) := by
    rw [hadj]
    ext x
    simp [Uclm]
  have hU_right : Uclm.comp Uclm.adjoint = ContinuousLinearMap.id ℝ (PiLp 2 H) := by
    rw [hadj]
    ext x
    simp [Uclm]
  exact example_2_7 B hB Uclm hU_left hU_right

end UnitaryProductMMO

/-! ### Separable Convex Potentials Precomposed with Orthogonal Matrices -/

section SeparablePotential

/-- Separable extended-real potential $g(x) = \sum_{k=1}^K \varphi_k(x^{(k)})$ on
$\mathbb{R}^K$. -/
noncomputable def separablePotential {K : ℕ} (φ : Fin K → ℝ → EReal)
    (x : EuclideanSpace ℝ (Fin K)) : EReal :=
  ∑ k : Fin K, φ k (x k)

/-- Definitional unfolding of `separablePotential`. -/
theorem separablePotential_def {K : ℕ} (φ : Fin K → ℝ → EReal)
    (x : EuclideanSpace ℝ (Fin K)) :
    separablePotential φ x = ∑ k : Fin K, φ k (x k) :=
  rfl

/-- Pointwise evaluation of `separablePotential`. -/
@[simp, grind =]
theorem separablePotential_apply {K : ℕ} (φ : Fin K → ℝ → EReal)
    (x : EuclideanSpace ℝ (Fin K)) :
    separablePotential φ x = ∑ k : Fin K, φ k (x k) :=
  rfl

/-- The Hilbert-space adjoint of `NeuralNetwork.matrixToEuclideanCLM W` is
`NeuralNetwork.matrixToEuclideanCLM Wᵀ`. -/
theorem adjoint_matrixToEuclideanCLM {r c : ℕ} (W : Matrix (Fin r) (Fin c) ℝ) :
    (NeuralNetwork.matrixToEuclideanCLM W).adjoint = NeuralNetwork.matrixToEuclideanCLM Wᵀ := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
  simp only [NeuralNetwork.matrixToEuclideanCLM_apply, RCLike.inner_apply, conj_trivial,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Composition of matrix-induced continuous linear maps on Euclidean spaces corresponds to
matrix multiplication. -/
theorem matrixToEuclideanCLM_mul {p q s : ℕ}
    (A : Matrix (Fin p) (Fin q) ℝ) (B : Matrix (Fin q) (Fin s) ℝ) :
    (NeuralNetwork.matrixToEuclideanCLM A).comp (NeuralNetwork.matrixToEuclideanCLM B) =
      NeuralNetwork.matrixToEuclideanCLM (A * B) := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply, NeuralNetwork.matrixToEuclideanCLM_apply,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The identity matrix induces the identity continuous linear map on Euclidean space. -/
theorem matrixToEuclideanCLM_one {n : ℕ} :
    NeuralNetwork.matrixToEuclideanCLM (1 : Matrix (Fin n) (Fin n) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  ext x i
  simp [NeuralNetwork.matrixToEuclideanCLM_apply, Matrix.one_apply]

private lemma ereal_add_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ := by
  induction a using EReal.rec <;> induction b using EReal.rec <;> simp_all [← EReal.coe_add]

private lemma ereal_coe_add_le_coe_add_iff {r : ℝ} {u v : EReal} :
    (r : EReal) + u ≤ (r : EReal) + v ↔ u ≤ v := by
  induction u using EReal.rec <;> induction v using EReal.rec <;> simp [← EReal.coe_add]

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact ereal_add_ne_bot (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma ereal_ne_top_of_sum_ne_top {ι : Type*} {s : Finset ι} {f : ι → EReal}
    (hbot : ∀ i ∈ s, f i ≠ ⊥) (hsum : ∑ i ∈ s, f i ≠ ⊤) {i : ι} (hi : i ∈ s) :
    f i ≠ ⊤ := by
  classical
  intro htop
  apply hsum
  rw [← Finset.add_sum_erase s f hi, htop]
  exact EReal.top_add_of_ne_bot
    (ereal_sum_ne_bot (s.erase i) fun j hj ↦ hbot j (Finset.mem_of_mem_erase hj))

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma ereal_sum_eq_coe_sum_toReal {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hbot : ∀ i ∈ s, f i ≠ ⊥) (htop : ∀ i ∈ s, f i ≠ ⊤) :
    ∑ i ∈ s, f i = ((∑ i ∈ s, (f i).toReal : ℝ) : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add,
      EReal.coe_toReal (htop a (Finset.mem_insert_self a t))
        (hbot a (Finset.mem_insert_self a t)),
      ih (fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ htop i (Finset.mem_insert_of_mem hi))]

/-- Subdifferential chain rule for a separable proper potential precomposed with an orthogonal
matrix: $\partial(g \circ U) = U^* (\partial \varphi_1 \times \cdots \times \partial \varphi_K) U$.
-/
theorem subdifferential_separablePotential_comp_matrixToEuclideanCLM {K : ℕ}
    (φ : Fin K → ℝ → EReal)
    (hφ : ∀ k : Fin K, VariationalAnalysis.IsProperPotential (φ k))
    (U : Matrix (Fin K) (Fin K) ℝ)
    (hU_left : Uᵀ * U = 1) (hU_right : U * Uᵀ = 1) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin K)))
        (fun x ↦ separablePotential φ (NeuralNetwork.matrixToEuclideanCLM U x)) =
      conjUnitaryOp (NeuralNetwork.matrixToEuclideanCLM U)
        (piLpProdOp fun k ↦ TauCeti.subdifferential (innerₗ ℝ) (φ k)) := by
  let Uclm : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
    NeuralNetwork.matrixToEuclideanCLM U
  have hUclm_left : Uclm.adjoint.comp Uclm =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K)) := by
    rw [show Uclm = NeuralNetwork.matrixToEuclideanCLM U from rfl,
      adjoint_matrixToEuclideanCLM, matrixToEuclideanCLM_mul, hU_left, matrixToEuclideanCLM_one]
  have hUclm_right : Uclm.comp Uclm.adjoint =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K)) := by
    rw [show Uclm = NeuralNetwork.matrixToEuclideanCLM U from rfl,
      adjoint_matrixToEuclideanCLM, matrixToEuclideanCLM_mul, hU_right, matrixToEuclideanCLM_one]
  funext x
  ext u
  rw [TauCeti.mem_subdifferential_iff, mem_conjUnitaryOp_iff_of_unitary hUclm_left hUclm_right,
    mem_piLpProdOp_iff]
  simp only [separablePotential_apply, TauCeti.mem_subdifferential_iff, innerₗ_apply_apply]
  let z : EuclideanSpace ℝ (Fin K) := Uclm x
  let w : EuclideanSpace ℝ (Fin K) := Uclm u
  have hz_bot : ∀ k ∈ Finset.univ, φ k (z k) ≠ ⊥ := fun k _ ↦ (hφ k).ne_bot (z k)
  constructor
  · rintro ⟨_, hsum_top, hineq⟩
    have hz_top : ∀ k : Fin K, φ k (z k) ≠ ⊤ := fun k ↦
      ereal_ne_top_of_sum_ne_top hz_bot hsum_top (Finset.mem_univ k)
    intro k
    refine ⟨(hφ k).ne_bot (z k), hz_top k, fun t ↦ ?_⟩
    let z' : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 (Function.update (fun j ↦ z j) k t)
    let y : EuclideanSpace ℝ (Fin K) := Uclm.adjoint z'
    have hUy : Uclm y = z' := DFunLike.congr_fun hUclm_right z'
    have hsub : y - x = Uclm.adjoint (z' - z) := by
      have hx : x = Uclm.adjoint z := (DFunLike.congr_fun hUclm_left x).symm
      rw [hx, ← map_sub]
    have hinner_eq : ⟪y - x, u⟫_ℝ = ⟪t - z k, w k⟫_ℝ := by
      rw [hsub, ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply]
      change ∑ j : Fin K, ⟪z' j - z j, w j⟫_ℝ = ⟪t - z k, w k⟫_ℝ
      rw [Finset.sum_eq_single k]
      · simp [z']
      · intro j _ hjk
        simp [z', hjk]
      · intro hk
        exact (hk (Finset.mem_univ k)).elim
    have hineq_y := hineq y
    change (∑ j : Fin K, φ j (z j)) + (⟪y - x, u⟫_ℝ : EReal) ≤
        ∑ j : Fin K, φ j ((Uclm y) j) at hineq_y
    rw [hUy, hinner_eq] at hineq_y
    let sRest : EReal := ∑ j ∈ Finset.univ.erase k, φ j (z j)
    have hsRest_bot : sRest ≠ ⊥ :=
      ereal_sum_ne_bot _ fun j hj ↦ (hφ j).ne_bot (z j)
    have hsRest_top : sRest ≠ ⊤ :=
      ereal_ne_top_of_sum_ne_top hz_bot hsum_top (Finset.mem_univ k) |> fun _ ↦ by
        intro htop
        apply hsum_top
        rw [← Finset.sum_erase_add Finset.univ (fun j ↦ φ j (z j)) (Finset.mem_univ k)]
        change sRest + φ k (z k) = ⊤
        rw [htop]
        exact EReal.top_add_of_ne_bot ((hφ k).ne_bot (z k))
    have hsum_z : ∑ j : Fin K, φ j (z j) = sRest + φ k (z k) := by
      rw [← Finset.sum_erase_add Finset.univ (fun j ↦ φ j (z j)) (Finset.mem_univ k)]
    have hsum_z' : ∑ j : Fin K, φ j (z' j) = sRest + φ k t := by
      rw [← Finset.sum_erase_add Finset.univ (fun j ↦ φ j (z' j)) (Finset.mem_univ k)]
      have hcongr : ∑ j ∈ Finset.univ.erase k, φ j (z' j) = sRest := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        simp [z', hjk]
      have hk_eq : z' k = t := by simp [z']
      rw [hcongr, hk_eq]
    rw [hsum_z, hsum_z', add_assoc] at hineq_y
    have hsRest_coe : sRest = ((sRest.toReal : ℝ) : EReal) :=
      (EReal.coe_toReal hsRest_top hsRest_bot).symm
    rw [hsRest_coe] at hineq_y
    exact ereal_coe_add_le_coe_add_iff.mp hineq_y
  · intro hk
    have hz_top : ∀ k ∈ Finset.univ, φ k (z k) ≠ ⊤ := fun k _ ↦ (hk k).2.1
    refine ⟨ereal_sum_ne_bot Finset.univ hz_bot, ?_, fun y ↦ ?_⟩
    · rw [ereal_sum_eq_coe_sum_toReal Finset.univ hz_bot hz_top]
      exact EReal.coe_ne_top _
    · let z' : EuclideanSpace ℝ (Fin K) := Uclm y
      have hinner_eq : ⟪y - x, u⟫_ℝ = ∑ k : Fin K, ⟪z' k - z k, w k⟫_ℝ := by
        calc ⟪y - x, u⟫_ℝ
            = ⟪y - x, Uclm.adjoint w⟫_ℝ := by
              congr 1
              exact (DFunLike.congr_fun hUclm_left u).symm
          _ = ⟪Uclm (y - x), w⟫_ℝ := ContinuousLinearMap.adjoint_inner_right Uclm (y - x) w
          _ = ⟪z' - z, w⟫_ℝ := by rw [map_sub]
          _ = ∑ k : Fin K, ⟪z' k - z k, w k⟫_ℝ := PiLp.inner_apply (z' - z) w
      have hcoord_le : ∀ k : Fin K,
          ((φ k (z k)).toReal : EReal) + (⟪z' k - z k, w k⟫_ℝ : EReal) ≤ φ k (z' k) := fun k ↦ by
        rw [EReal.coe_toReal (hz_top k (Finset.mem_univ k)) (hz_bot k (Finset.mem_univ k))]
        exact (hk k).2.2 (z' k)
      have hsum_lhs : (∑ k : Fin K, φ k (z k)) + (⟪y - x, u⟫_ℝ : EReal) =
          ∑ k : Fin K, (((φ k (z k)).toReal : EReal) + (⟪z' k - z k, w k⟫_ℝ : EReal)) := by
        rw [ereal_sum_eq_coe_sum_toReal Finset.univ hz_bot hz_top, hinner_eq,
          ereal_coe_finset_sum, ← ereal_coe_finset_sum, ← EReal.coe_add,
          ← Finset.sum_add_distrib, ereal_coe_finset_sum]
        simp only [EReal.coe_add]
      rw [hsum_lhs]
      exact Finset.sum_le_sum fun k _ ↦ hcoord_le k

/-- For proper, epigraph-convex, lower-semicontinuous functions
$(\varphi_k)_{1 \le k \le K}$ on $\mathbb{R}$ and an orthogonal matrix
$U \in \mathbb{R}^{K \times K}$ (`U ∈ Matrix.orthogonalGroup (Fin K) ℝ`), the subdifferential of
$g \circ U$ where $g(x) = \sum_{k=1}^K \varphi_k(x^{(k)})$ is a stationary maximally monotone
operator. -/
theorem example_2_8 {K : ℕ}
    (φ : Fin K → ℝ → EReal)
    (hφ : ∀ k : Fin K, VariationalAnalysis.IsProperPotential (φ k))
    (hconv : ∀ k : Fin K, Convex ℝ {q : ℝ × ℝ | (φ k) q.1 ≤ q.2})
    (hlsc : ∀ k : Fin K, LowerSemicontinuous (φ k))
    (U : Matrix (Fin K) (Fin K) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin K) ℝ) :
    IsStationaryMMO (fun _ : Fin K ↦ ℝ)
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin K)))
        (fun x ↦ separablePotential φ (Matrix.toEuclideanLin U x))) := by
  have hU_left : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin K) ℝ).mp hU
  have hU_right : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin K) ℝ).mp hU
  have heq_lin : (fun x ↦ separablePotential φ (Matrix.toEuclideanLin U x)) =
      fun x ↦ separablePotential φ (NeuralNetwork.matrixToEuclideanCLM U x) := rfl
  rw [heq_lin, subdifferential_separablePotential_comp_matrixToEuclideanCLM φ hφ U hU_left hU_right]
  let Uclm : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
    NeuralNetwork.matrixToEuclideanCLM U
  have hUclm_left : Uclm.adjoint.comp Uclm =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K)) := by
    rw [show Uclm = NeuralNetwork.matrixToEuclideanCLM U from rfl,
      adjoint_matrixToEuclideanCLM, matrixToEuclideanCLM_mul, hU_left, matrixToEuclideanCLM_one]
  have hUclm_right : Uclm.comp Uclm.adjoint =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K)) := by
    rw [show Uclm = NeuralNetwork.matrixToEuclideanCLM U from rfl,
      adjoint_matrixToEuclideanCLM, matrixToEuclideanCLM_mul, hU_right, matrixToEuclideanCLM_one]
  exact example_2_7 (H := fun _ : Fin K ↦ ℝ)
    (fun k ↦ TauCeti.subdifferential (innerₗ ℝ) (φ k))
    (fun k ↦ MonotoneOperator.isMaximalMonotone_subdifferential (hφ k) (hconv k) (hlsc k))
    Uclm hUclm_left hUclm_right

end SeparablePotential

/-! ### Monotone Bounded Affine Operators -/

section MonotoneLinearity

/-- If $B + B^*$ is nonnegative, then $\langle x, B x \rangle \ge 0$ for all $x$. -/
theorem inner_nonneg_of_add_adjoint_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {B : E →L[ℝ] E}
    (hB : ∀ x : E, 0 ≤ ⟪x, (B + B.adjoint) x⟫_ℝ) (x : E) :
    0 ≤ ⟪x, B x⟫_ℝ := by
  have hx := hB x
  simp only [add_apply, inner_add_right] at hx
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm x (B x)] at hx
  linarith

/-- If $B$ is skew-adjoint ($B^* = -B$), then $\langle x, B x \rangle \ge 0$ for all $x$. -/
theorem inner_nonneg_of_adjoint_eq_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {B : E →L[ℝ] E}
    (hB : B.adjoint = -B) (x : E) :
    0 ≤ ⟪x, B x⟫_ℝ := by
  have h0 : ⟪x, B x⟫_ℝ = -⟪x, B x⟫_ℝ := by
    calc ⟪x, B x⟫_ℝ
        = ⟪B.adjoint x, x⟫_ℝ := (ContinuousLinearMap.adjoint_inner_left B x x).symm
      _ = ⟪-B x, x⟫_ℝ := by rw [hB, neg_apply]
      _ = -⟪B x, x⟫_ℝ := inner_neg_left _ _
      _ = -⟪x, B x⟫_ℝ := by rw [real_inner_comm]
  linarith

/-- If $B$ is $\beta$-cocoercive with $\beta > 0$, then $\langle x, B x \rangle \ge 0$ for all
$x$. -/
theorem inner_nonneg_of_isCocoercive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {B : E →L[ℝ] E} {β : ℝ} (hβ : 0 < β)
    (hB : IsCocoercive β B) (x : E) :
    0 ≤ ⟪x, B x⟫_ℝ := by
  have hm := hB.isMonotoneOperator hβ.le x 0
  simpa [real_inner_comm] using hm

/-- Every bounded linear operator $B$ satisfying $B + B^* \ge 0$, $B^* = -B$, or
$\beta$-cocoercivity ($\beta > 0$) satisfies $\langle x, B x \rangle \ge 0$ for all $x$. -/
theorem inner_nonneg_of_linearity_cases {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {B : E →L[ℝ] E}
    (hB : (∀ x, 0 ≤ ⟪x, (B + B.adjoint) x⟫_ℝ) ∨ (B.adjoint = -B) ∨
      (∃ β > 0, IsCocoercive β B)) (x : E) :
    0 ≤ ⟪x, B x⟫_ℝ := by
  rcases hB with h1 | h2 | ⟨β, hβ, h3⟩
  · exact inner_nonneg_of_add_adjoint_nonneg h1 x
  · exact inner_nonneg_of_adjoint_eq_neg h2 x
  · exact inner_nonneg_of_isCocoercive hβ h3 x

/-- For a monotone continuous linear operator $B : E \to_L E$ on a real Hilbert space,
$\mathrm{Id} + B$ is a continuous linear equivalence $E \simeq_L E$. -/
noncomputable def idAddCLMEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) (hB : ∀ x : E, 0 ≤ ⟪x, B x⟫_ℝ) :
    E ≃L[ℝ] E := by
  let L : E →L[ℝ] E := ContinuousLinearMap.id ℝ E + B
  have hnorm : ∀ x : E, ‖x‖ ≤ ‖L x‖ := fun x ↦ by
    have hsq : ‖x‖ ^ 2 ≤ ‖x‖ * ‖L x‖ := by
      calc ‖x‖ ^ 2
          = ⟪x, x⟫_ℝ := (real_inner_self_eq_norm_sq x).symm
        _ ≤ ⟪x, x⟫_ℝ + ⟪x, B x⟫_ℝ := le_add_of_nonneg_right (hB x)
        _ = ⟪x, L x⟫_ℝ := by
          simp only [L, add_apply, ContinuousLinearMap.id_apply, inner_add_right]
        _ ≤ ‖x‖ * ‖L x‖ := real_inner_le_norm x (L x)
    rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hxpos
    · rw [← hx0]
      exact norm_nonneg _
    · nlinarith
  have hinj : Function.Injective L := fun x y hxy ↦ by
    have h0 : ‖x - y‖ ≤ 0 := by
      calc ‖x - y‖ ≤ ‖L (x - y)‖ := hnorm (x - y)
        _ = ‖L x - L y‖ := by rw [map_sub]
        _ = 0 := by rw [hxy, sub_self, norm_zero]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  have hsurj : Function.Surjective L := fun y ↦ by
    obtain ⟨x, hx⟩ :=
      (MonotoneOperator.isMaximalMonotone_ofFun_continuousLinearMap hB).surjective_id_add y
    rw [MonotoneOperator.mem_ofFun_iff] at hx
    exact ⟨x, by simp only [L, add_apply, ContinuousLinearMap.id_apply]; rw [← hx]; abel⟩
  exact ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)

@[simp]
theorem idAddCLMEquiv_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) (hB : ∀ x : E, 0 ≤ ⟪x, B x⟫_ℝ) (x : E) :
    idAddCLMEquiv B hB x = x + B x := by
  simp [idAddCLMEquiv]

/-- Unit-step resolvent of a monotone bounded affine operator $x \mapsto B x + c$:
$J_{B + c}(x) = (\mathrm{Id} + B)^{-1}(x - c)$. -/
theorem resolvent_affine_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) (hB : ∀ x : E, 0 ≤ ⟪x, B x⟫_ℝ) (c x : E) :
    MonotoneOperator.resolvent (MonotoneOperator.ofFun fun z ↦ B z + c) 1 x =
      (idAddCLMEquiv B hB).symm (x - c) := by
  have hmax : MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.ofFun fun z ↦ B z + c) := by
    refine MonotoneOperator.isMaximalMonotone_ofFun_of_continuous (fun u v ↦ ?_)
      (B.continuous.add continuous_const)
    simp only [add_sub_add_right_eq_sub, ← map_sub]
    rw [real_inner_comm]
    exact hB (u - v)
  symm
  rw [hmax.eq_resolvent_iff_mem one_pos, inv_one, one_smul, MonotoneOperator.mem_ofFun_iff]
  set p := (idAddCLMEquiv B hB).symm (x - c)
  have hp : p + B p = x - c := by
    simpa only [idAddCLMEquiv_apply] using (idAddCLMEquiv B hB).apply_symm_apply (x - c)
  calc x - p = (x - c) - p + c := by abel
    _ = (p + B p) - p + c := by rw [hp]
    _ = B p + c := by abel

/-- Unit-step resolvent of a monotone continuous linear operator $B$:
$J_B(x) = (\mathrm{Id} + B)^{-1}(x)$. -/
theorem resolvent_clm_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) (hB : ∀ x : E, 0 ≤ ⟪x, B x⟫_ℝ) (x : E) :
    MonotoneOperator.resolvent (MonotoneOperator.ofFun B) 1 x =
      (idAddCLMEquiv B hB).symm x := by
  simpa using resolvent_affine_eq B hB 0 x

private lemma norm_reflectedResolvent_clm_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (B : E →L[ℝ] E) (hB : ∀ x : E, 0 ≤ ⟪x, B x⟫_ℝ) :
    ‖(2 : ℝ) • (idAddCLMEquiv B hB).symm.toContinuousLinearMap -
      ContinuousLinearMap.id ℝ E‖ ≤ 1 := by
  let Q : E →L[ℝ] E :=
    (2 : ℝ) • (idAddCLMEquiv B hB).symm.toContinuousLinearMap - ContinuousLinearMap.id ℝ E
  refine ContinuousLinearMap.opNorm_le_bound Q zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  let p : E := (idAddCLMEquiv B hB).symm x
  have hp : p + B p = x := by
    simpa only [idAddCLMEquiv_apply] using (idAddCLMEquiv B hB).apply_symm_apply x
  have hQp : Q x = p - B p := by
    calc Q x = (2 : ℝ) • p - x := rfl
      _ = (2 : ℝ) • p - (p + B p) := by rw [hp]
      _ = p - B p := by rw [two_smul]; abel
  rw [hQp, ← hp, norm_sub_sq_real p (B p), norm_add_sq_real p (B p)]
  linarith [hB p]

/-- Let $(\mathcal{H}_k)_{1 \le k \le K}$ be real Hilbert spaces and let $B : \mathcal{H} \to_L
\mathcal{H}$ be a bounded linear operator on $\mathcal{H} = \mathcal{H}_1 \times \cdots \times
\mathcal{H}_K$ such that $B + B^* \ge 0$, $B^* = -B$, or $B$ is cocoercive. Then for every
$c \in \mathcal{H}$, the affine operator $x \mapsto B x + c$ is a stationary maximally monotone
operator. -/
theorem example_2_9 {K : ℕ} {H : Fin K → Type*}
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
    [∀ k, CompleteSpace (H k)]
    (B : PiLp 2 H →L[ℝ] PiLp 2 H)
    (hB : (∀ x, 0 ≤ ⟪x, (B + B.adjoint) x⟫_ℝ) ∨ (B.adjoint = -B) ∨
      (∃ β > 0, IsCocoercive β B))
    (c : PiLp 2 H) :
    IsStationaryMMO H (MonotoneOperator.ofFun fun x ↦ B x + c) := by
  have hB_mono : ∀ x : PiLp 2 H, 0 ≤ ⟪x, B x⟫_ℝ := inner_nonneg_of_linearity_cases hB
  let L : PiLp 2 H ≃L[ℝ] PiLp 2 H := idAddCLMEquiv B hB_mono
  let Q : PiLp 2 H →L[ℝ] PiLp 2 H :=
    (2 : ℝ) • L.symm.toContinuousLinearMap - ContinuousLinearMap.id ℝ (PiLp 2 H)
  have hQ_norm : ‖Q‖ ≤ 1 := norm_reflectedResolvent_clm_le_one B hB_mono
  let P : (k : Fin K) → PiLp 2 H →L[ℝ] H k := piLpProj H
  let Ω : (k : Fin K) → PiLp 2 H →L[ℝ] PiLp 2 H :=
    fun k ↦ Q.adjoint.comp ((P k).adjoint.comp ((P k).comp Q))
  have hmax : MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.ofFun fun x ↦ B x + c) := by
    refine MonotoneOperator.isMaximalMonotone_ofFun_of_continuous (fun u v ↦ ?_)
      (B.continuous.add continuous_const)
    simp only [add_sub_add_right_eq_sub, ← map_sub]
    rw [real_inner_comm]
    exact hB_mono (u - v)
  rw [isStationaryMMO_iff_resolvent]
  refine ⟨hmax, P, Ω, ?_, ?_, sum_piLpProj_adjoint_comp H, ?_, ?_⟩
  · intro k
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪Q.adjoint ((P k).adjoint (P k (Q x))), y⟫_ℝ =
      ⟪x, Q.adjoint ((P k).adjoint (P k (Q y)))⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  · intro k x
    change 0 ≤ ⟪x, Q.adjoint ((P k).adjoint (P k (Q x)))⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  · have hsum_Ω : ∑ k : Fin K, Ω k = Q.adjoint.comp Q := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      simp only [Ω, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]
      rw [← map_sum]
      congr 1
      have hid := DFunLike.congr_fun (sum_piLpProj_adjoint_comp H) (Q x)
      simpa only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply] using hid
    rw [hsum_Ω]
    have hQ_adj_norm : ‖Q.adjoint‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound Q.adjoint zero_le_one fun x ↦ ?_
      rw [one_mul]
      have hsq : ‖Q.adjoint x‖ ^ 2 ≤ ‖Q.adjoint x‖ * ‖x‖ := by
        calc ‖Q.adjoint x‖ ^ 2
            = ⟪Q.adjoint x, Q.adjoint x⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
          _ = ⟪x, Q (Q.adjoint x)⟫_ℝ := ContinuousLinearMap.adjoint_inner_left Q (Q.adjoint x) x
          _ ≤ ‖x‖ * ‖Q (Q.adjoint x)‖ := real_inner_le_norm _ _
          _ ≤ ‖x‖ * (‖Q‖ * ‖Q.adjoint x‖) :=
            mul_le_mul_of_nonneg_left (Q.le_opNorm _) (norm_nonneg x)
          _ ≤ ‖x‖ * (1 * ‖Q.adjoint x‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hQ_norm (norm_nonneg _)) (norm_nonneg x)
          _ = ‖Q.adjoint x‖ * ‖x‖ := by ring
      rcases eq_or_lt_of_le (norm_nonneg (Q.adjoint x)) with hx0 | hxpos
      · rw [← hx0]
        exact norm_nonneg _
      · nlinarith
    calc ‖Q.adjoint.comp Q‖
        ≤ ‖Q.adjoint‖ * ‖Q‖ := ContinuousLinearMap.opNorm_comp_le Q.adjoint Q
      _ ≤ 1 * 1 := mul_le_mul hQ_adj_norm hQ_norm (norm_nonneg Q) zero_le_one
      _ = 1 := one_mul 1
  · intro k x y
    rw [resolvent_affine_eq B hB_mono c x, resolvent_affine_eq B hB_mono c y]
    have hvec : (2 : ℝ) • L.symm (x - c) - x - (2 : ℝ) • L.symm (y - c) + y = Q (x - y) := by
      simp only [Q, sub_apply, smul_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.id_apply, map_sub]
      module
    have hrhs : ⟪x - y, Ω k (x - y)⟫_ℝ = ‖P k (Q (x - y))‖ ^ 2 := by
      change ⟪x - y, Q.adjoint ((P k).adjoint (P k (Q (x - y))))⟫_ℝ = ‖P k (Q (x - y))‖ ^ 2
      rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
        real_inner_self_eq_norm_sq]
    rw [hvec, hrhs]

end MonotoneLinearity

/-! ### Relational Inverse of a Stationary Maximally Monotone Operator -/

section InverseStationaryMMO

/-- Unit-step resolvent identity for the relational inverse of a maximally monotone operator:
$J_{A^{-1}}(x) = x - J_A(x)$. -/
theorem resolvent_opInv_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {A : E → Set E} (hA : MonotoneOperator.IsMaximalMonotone A) (x : E) :
    MonotoneOperator.resolvent (MonotoneOperator.opInv A) 1 x =
      x - MonotoneOperator.resolvent A 1 x := by
  symm
  rw [hA.opInv.eq_resolvent_iff_mem one_pos, inv_one, one_smul, MonotoneOperator.mem_opInv_iff,
    sub_sub_cancel]
  simpa using hA.sub_resolvent_mem one_pos x

/-- If $A$ is a stationary maximally monotone operator on
$\mathcal{H} = \mathcal{H}_1 \times \cdots \times \mathcal{H}_K$, then its relational inverse
$A^{-1}$ is also a stationary maximally monotone operator. -/
theorem example_2_10 {K : ℕ} {H : Fin K → Type*}
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
    [∀ k, CompleteSpace (H k)]
    {A : PiLp 2 H → Set (PiLp 2 H)} (hA : IsStationaryMMO H A) :
    IsStationaryMMO H (MonotoneOperator.opInv A) := by
  obtain ⟨hA_max, P, Ω, hΩ_sa, hΩ_nn, hP, hΩ_norm, hineq⟩ :=
    isStationaryMMO_iff_resolvent.mp hA
  rw [isStationaryMMO_iff_resolvent]
  refine ⟨hA_max.opInv, P, Ω, hΩ_sa, hΩ_nn, hP, hΩ_norm, fun k x y ↦ ?_⟩
  rw [resolvent_opInv_one hA_max x, resolvent_opInv_one hA_max y]
  have hneg : (2 : ℝ) • (x - MonotoneOperator.resolvent A 1 x) - x -
      (2 : ℝ) • (y - MonotoneOperator.resolvent A 1 y) + y =
      -((2 : ℝ) • MonotoneOperator.resolvent A 1 x - x -
        (2 : ℝ) • MonotoneOperator.resolvent A 1 y + y) := by
    module
  rw [hneg, map_neg, norm_neg]
  exact hineq k x y

end InverseStationaryMMO

/-! ### Scalar Rescaling of a Stationary Maximally Monotone Operator -/

section RescaledStationaryMMO

/-- For every maximally monotone operator $A$ on a real Hilbert space and every $\rho \neq 0$,
the rescaled operator $B(x) = \rho A(\rho^{-1} x)$ is maximally monotone. -/
theorem isMaximalMonotone_opSmul_compSmulOp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {A : E → Set E} (hA : MonotoneOperator.IsMaximalMonotone A)
    {ρ : ℝ} (hρ : ρ ≠ 0) :
    MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.opSmul ρ (MonotoneOperator.compSmulOp ρ⁻¹ A)) := by
  let B := MonotoneOperator.opSmul ρ (MonotoneOperator.compSmulOp ρ⁻¹ A)
  have hmem_B : ∀ x u : E, u ∈ B x ↔ ρ⁻¹ • u ∈ A (ρ⁻¹ • x) := fun x u ↦ by
    simp only [B, MonotoneOperator.mem_opSmul_iff, MonotoneOperator.mem_compSmulOp_iff]
    exact ⟨fun ⟨v, hv, heq⟩ ↦ by rw [← heq, inv_smul_smul₀ hρ]; exact hv,
      fun hu ↦ ⟨ρ⁻¹ • u, hu, smul_inv_smul₀ hρ u⟩⟩
  have hmono : MonotoneOperator.IsSetMonotone B := fun x y u v hu hv ↦ by
    rw [hmem_B] at hu hv
    have hA_mono := hA.isSetMonotone hu hv
    have hx : x - y = ρ • (ρ⁻¹ • x - ρ⁻¹ • y) := by
      rw [smul_sub, smul_inv_smul₀ hρ, smul_inv_smul₀ hρ]
    have hu_eq : u - v = ρ • (ρ⁻¹ • u - ρ⁻¹ • v) := by
      rw [smul_sub, smul_inv_smul₀ hρ, smul_inv_smul₀ hρ]
    rw [hx, hu_eq, real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
    exact mul_nonneg (mul_self_nonneg ρ) hA_mono
  refine hmono.isMaximalMonotone_of_surjective_id_add fun y ↦ ?_
  let z : E := MonotoneOperator.resolvent A 1 (ρ⁻¹ • y)
  refine ⟨ρ • z, (hmem_B (ρ • z) (y - ρ • z)).mpr ?_⟩
  rw [inv_smul_smul₀ hρ, smul_sub, inv_smul_smul₀ hρ]
  simpa [z] using hA.sub_resolvent_mem one_pos (ρ⁻¹ • y)

/-- Unit-step resolvent identity for the rescaled operator $B(x) = \rho A(\rho^{-1} x)$
($\rho \neq 0$): $J_B(x) = \rho J_A(\rho^{-1} x)$. -/
theorem resolvent_opSmul_compSmulOp_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {A : E → Set E} (hA : MonotoneOperator.IsMaximalMonotone A)
    {ρ : ℝ} (hρ : ρ ≠ 0) (x : E) :
    MonotoneOperator.resolvent
        (MonotoneOperator.opSmul ρ (MonotoneOperator.compSmulOp ρ⁻¹ A)) 1 x =
      ρ • MonotoneOperator.resolvent A 1 (ρ⁻¹ • x) := by
  have hB_max := isMaximalMonotone_opSmul_compSmulOp hA hρ
  symm
  rw [hB_max.eq_resolvent_iff_mem one_pos, inv_one, one_smul,
    MonotoneOperator.mem_opSmul_iff]
  refine ⟨ρ⁻¹ • x - MonotoneOperator.resolvent A 1 (ρ⁻¹ • x), ?_, ?_⟩
  · rw [MonotoneOperator.mem_compSmulOp_iff, inv_smul_smul₀ hρ]
    simpa using hA.sub_resolvent_mem one_pos (ρ⁻¹ • x)
  · rw [smul_sub, smul_inv_smul₀ hρ]

/-- If $A$ is a stationary maximally monotone operator on
$\mathcal{H} = \mathcal{H}_1 \times \cdots \times \mathcal{H}_K$ and $\rho \in \mathbb{R}
\setminus \{0\}$, then $\rho A(\rho^{-1} \cdot)$ is also a stationary maximally monotone
operator. -/
theorem example_2_11 {K : ℕ} {H : Fin K → Type*}
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
    [∀ k, CompleteSpace (H k)]
    {A : PiLp 2 H → Set (PiLp 2 H)} (hA : IsStationaryMMO H A)
    {ρ : ℝ} (hρ : ρ ≠ 0) :
    IsStationaryMMO H (MonotoneOperator.opSmul ρ (MonotoneOperator.compSmulOp ρ⁻¹ A)) := by
  obtain ⟨hA_max, P, Ω, hΩ_sa, hΩ_nn, hP, hΩ_norm, hineq⟩ :=
    isStationaryMMO_iff_resolvent.mp hA
  have hB_max := isMaximalMonotone_opSmul_compSmulOp hA_max hρ
  rw [isStationaryMMO_iff_resolvent]
  refine ⟨hB_max, P, Ω, hΩ_sa, hΩ_nn, hP, hΩ_norm, fun k x y ↦ ?_⟩
  rw [resolvent_opSmul_compSmulOp_one hA_max hρ x, resolvent_opSmul_compSmulOp_one hA_max hρ y]
  have hvec : (2 : ℝ) • (ρ • MonotoneOperator.resolvent A 1 (ρ⁻¹ • x)) - x -
      (2 : ℝ) • (ρ • MonotoneOperator.resolvent A 1 (ρ⁻¹ • y)) + y =
      ρ • ((2 : ℝ) • MonotoneOperator.resolvent A 1 (ρ⁻¹ • x) - ρ⁻¹ • x -
        (2 : ℝ) • MonotoneOperator.resolvent A 1 (ρ⁻¹ • y) + ρ⁻¹ • y) := by
    simp only [smul_add, smul_sub, smul_inv_smul₀ hρ, smul_comm (2 : ℝ) ρ]
  rw [hvec, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hineq_scaled := mul_le_mul_of_nonneg_left (hineq k (ρ⁻¹ • x) (ρ⁻¹ • y)) (sq_nonneg ρ)
  have hrhs : ρ ^ 2 * ⟪ρ⁻¹ • x - ρ⁻¹ • y, Ω k (ρ⁻¹ • x - ρ⁻¹ • y)⟫_ℝ =
      ⟪x - y, Ω k (x - y)⟫_ℝ := by
    rw [← smul_sub, map_smul, real_inner_smul_left, real_inner_smul_right]
    have hcoef : ρ ^ 2 * (ρ⁻¹ * (ρ⁻¹ * ⟪x - y, Ω k (x - y)⟫_ℝ)) =
        (ρ ^ 2 * (ρ⁻¹ * ρ⁻¹)) * ⟪x - y, Ω k (x - y)⟫_ℝ := by ring
    rw [hcoef, show ρ ^ 2 * (ρ⁻¹ * ρ⁻¹) = 1 by field_simp, one_mul]
  exact hineq_scaled.trans_eq hrhs

end RescaledStationaryMMO

/-! ### Intended-Domain Non-Vacuity Witness -/

section Witnesses

/-- Concrete $2$-dimensional non-vacuity witness on $\mathbb{R}^2$: conjugating the product of
nontrivial coordinatewise monotone operators $B_0(t) = \{2t\}$ and $B_1(t) = \{3t\}$ by the
$\pi/4$ orthogonal rotation matrix $U = \frac{1}{\sqrt{2}}\begin{pmatrix} 1 & -1 \\ 1 & 1
\end{pmatrix}$ yields a stationary maximally monotone operator on $\mathbb{R}^2$ that is not
separable in the standard coordinates. -/
theorem exists_nontrivial_example_2_7_orthogonal_witness :
    ∃ (B : (k : Fin 2) → ℝ → Set ℝ)
      (U : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      (∀ k, MonotoneOperator.IsMaximalMonotone (B k)) ∧
      U.adjoint.comp U = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      U.comp U.adjoint = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      IsStationaryMMO (fun _ : Fin 2 ↦ ℝ) (conjUnitaryOp U (piLpProdOp B)) ∧
      (¬ ∃ B' : (k : Fin 2) → ℝ → Set ℝ,
        conjUnitaryOp U (piLpProdOp B) = piLpProdOp B') := by
  let B : (k : Fin 2) → ℝ → Set ℝ := fun k x ↦
    match k with
    | ⟨0, _⟩ => {2 * x}
    | ⟨1, _⟩ => {3 * x}
  let r : ℝ := (Real.sqrt 2)⁻¹
  let Umat : Matrix (Fin 2) (Fin 2) ℝ := !![r, -r; r, r]
  let U : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    NeuralNetwork.matrixToEuclideanCLM Umat
  have hr2 : r * r = (2 : ℝ)⁻¹ := by
    dsimp only [r]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hU_mat_left : Umatᵀ * Umat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Umat, Matrix.mul_apply, hr2] <;> ring
  have hU_mat_right : Umat * Umatᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Umat, Matrix.mul_apply, hr2] <;> ring
  have hU_left : U.adjoint.comp U = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [show U = NeuralNetwork.matrixToEuclideanCLM Umat from rfl,
      adjoint_matrixToEuclideanCLM, matrixToEuclideanCLM_mul, hU_mat_left,
      matrixToEuclideanCLM_one]
  have hU_right : U.comp U.adjoint = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [show U = NeuralNetwork.matrixToEuclideanCLM Umat from rfl,
      adjoint_matrixToEuclideanCLM, matrixToEuclideanCLM_mul, hU_mat_right,
      matrixToEuclideanCLM_one]
  have hB : ∀ k, MonotoneOperator.IsMaximalMonotone (B k) := by
    intro k
    fin_cases k
    · have hB0 : B ⟨0, by norm_num⟩ =
          MonotoneOperator.ofFun ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) := by
        funext x; ext y; simp [B, smul_eq_mul]
      rw [hB0]
      refine MonotoneOperator.isMaximalMonotone_ofFun_continuousLinearMap fun x ↦ ?_
      simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      positivity
    · have hB1 : B ⟨1, by norm_num⟩ =
          MonotoneOperator.ofFun ((3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) := by
        funext x; ext y; simp [B, smul_eq_mul]
      rw [hB1]
      refine MonotoneOperator.isMaximalMonotone_ofFun_continuousLinearMap fun x ↦ ?_
      simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      positivity
  have hstat : IsStationaryMMO (fun _ : Fin 2 ↦ ℝ) (conjUnitaryOp U (piLpProdOp B)) :=
    example_2_7 B hB U hU_left hU_right
  refine ⟨B, U, hB, hU_left, hU_right, hstat, ?_⟩
  rintro ⟨B', hsep⟩
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let u₀ : EuclideanSpace ℝ (Fin 2) := 0
  have hu₀_mem : u₀ ∈ conjUnitaryOp U (piLpProdOp B) x₀ := by
    rw [mem_conjUnitaryOp_iff_of_unitary hU_left hU_right, mem_piLpProdOp_iff]
    intro k
    fin_cases k <;> simp [B, x₀, u₀]
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 5]
  have hu₁_mem : u₁ ∈ conjUnitaryOp U (piLpProdOp B) x₁ := by
    rw [mem_conjUnitaryOp_iff_of_unitary hU_left hU_right, mem_piLpProdOp_iff]
    intro k
    fin_cases k
    · simp [B, U, Umat, NeuralNetwork.matrixToEuclideanCLM_apply, Fin.sum_univ_two, x₁, u₁]
      ring
    · simp [B, U, Umat, NeuralNetwork.matrixToEuclideanCLM_apply, Fin.sum_univ_two, x₁, u₁]
      ring
  rw [hsep, mem_piLpProdOp_iff] at hu₀_mem hu₁_mem
  have h0_in_B'0 : (0 : ℝ) ∈ B' 0 0 := by simpa [x₀, u₀] using hu₀_mem 0
  have h0_in_B'1 : (0 : ℝ) ∈ B' 1 0 := by simpa [x₀, u₀] using hu₀_mem 1
  have h1_in_B'0 : (1 : ℝ) ∈ B' 0 0 := by simpa [x₁, u₁] using hu₁_mem 0
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hw_sep : w ∈ piLpProdOp B' x₀ := by
    rw [mem_piLpProdOp_iff]
    intro k
    fin_cases k
    · simpa [w, x₀] using h1_in_B'0
    · simpa [w, x₀] using h0_in_B'1
  rw [← hsep, mem_conjUnitaryOp_iff_of_unitary hU_left hU_right, mem_piLpProdOp_iff] at hw_sep
  have hw0 := hw_sep 0
  have hr0 : r = 0 := by
    simpa [B, U, Umat, NeuralNetwork.matrixToEuclideanCLM_apply, Fin.sum_univ_two, x₀, w]
      using hw0
  have hr_ne : r ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  exact hr_ne hr0

end Witnesses

end Papers.arxiv_2012_13247
