module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Scarabel, Odo Diekmann, Rossana
   Vermiglio, "Numerical bifurcation analysis of renewal equations via pseudospectral
   approximation", arXiv:2012.05364, https://arxiv.org/abs/2012.05364. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.ChebyshevL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2012_05364.Defs
public import Papers.arxiv_2012_05364.Stieltjes
public import Papers.arxiv_2012_05364.Volterra

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pseudospectral Discretization, Equilibria, and Linearization Commutation

Formalizes Section 3.1–3.2 (lines 477–600) of `arXiv:2012.05364`: collocation meshes
`CollocMesh M τ` and shifted Chebyshev zero mesh `chebMesh`, Lagrange bases `augBasis` and
`innerBasis` with derivative identities, discretization operators `liftNBV` ($P_M$),
`restrictNodes` ($R_M$), `diffMatrix`/`diffOp` ($D_M$), and `discrRHS` ($F_M$), equilibrium
correspondence (Theorem 1), and linearization-discretization commutation (Theorem 2).

## Main declarations

* `CollocMesh`, `chebMesh`, `augBasis`, `innerBasis`: meshes and Lagrange bases
  (eq. (3.15), `augBasis_succ_eq`).
* `liftNBV`, `liftNBVDerivative`, `restrictNodes`, `diffMatrix`, `diffOp`, `evalPolyDerivative`,
  `discrRHS`: pseudospectral discretization operators `P_M`, `R_M`, `D_M`, and `F_M`.
* `equil_correspondence`, `linearization_commutes_discretization`, `fderiv_odeRHS_eq`:
  Theorem 1 (eq. (3.14)) and Theorem 2 (eq. (3.17)).

## Source correspondence

`arXiv:2012.05364`, Section 3.1–3.2, lines 477–600.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Polynomial Topology

namespace Papers.arxiv_2012_05364

/-! ### Collocation Meshes and Shifted Chebyshev Zero Nodes -/

/-- A collocation mesh of size `M > 0` on `[-τ, 0)`, consisting of strictly decreasing nodes
`-\tau \le \theta_{M-1} < \dots < \theta_0 < 0` (0-indexed). -/
structure CollocMesh (M : ℕ) (τ : ℝ) where
  /-- Positivity of the discretization index `M`. -/
  pos : 0 < M
  /-- The `M` collocation nodes in `[-τ, 0)`. -/
  nodes : Fin M → ℝ
  /-- Strict decreasing ordering `θ_{M-1} < ... < θ_0` matching `0 = θ₀ > θ₁ > ... > θ_M`. -/
  strictAnti : StrictAnti nodes
  /-- Every collocation node lies in `[-τ, 0)`. -/
  mem_Ico : ∀ j : Fin M, nodes j ∈ Set.Ico (-τ) 0

namespace CollocMesh

variable {M : ℕ} {τ : ℝ}

/-- Any `CollocMesh M τ` forces `0 < τ`. -/
theorem tau_pos (m : CollocMesh M τ) : 0 < τ := by
  have h := m.mem_Ico ⟨0, m.pos⟩; linarith [h.1, h.2]

/-- The collocation nodes are pairwise distinct. -/
theorem injective (m : CollocMesh M τ) : Function.Injective m.nodes := m.strictAnti.injective

/-- Every collocation node is strictly negative. -/
theorem nodes_neg (m : CollocMesh M τ) (j : Fin M) : m.nodes j < 0 := (m.mem_Ico j).2

/-- Every collocation node is nonzero (`0 ∉ Θ_M`). -/
theorem nodes_ne_zero (m : CollocMesh M τ) (j : Fin M) : m.nodes j ≠ 0 := (m.nodes_neg j).ne

/-- Every collocation node lies in `[-τ, 0]`. -/
theorem nodes_mem_Icc (m : CollocMesh M τ) (j : Fin M) : m.nodes j ∈ Set.Icc (-τ) 0 :=
  Set.Ico_subset_Icc_self (m.mem_Ico j)

/-- Augmented node vector `Fin.cons 0 m.nodes : Fin (M + 1) → ℝ` prepending `θ₀ = 0`. -/
def augNodes (m : CollocMesh M τ) : Fin (M + 1) → ℝ := Fin.cons 0 m.nodes

/-- Definitional formula for `CollocMesh.augNodes`. -/
theorem augNodes_def (m : CollocMesh M τ) : m.augNodes = Fin.cons 0 m.nodes := by rfl

/-- The zeroth augmented node is `0`. -/
@[simp] theorem augNodes_zero (m : CollocMesh M τ) : m.augNodes 0 = 0 := by rfl

/-- Successor augmented nodes agree with `m.nodes`. -/
@[simp] theorem augNodes_succ (m : CollocMesh M τ) (j : Fin M) :
    m.augNodes j.succ = m.nodes j := by rfl

/-- The augmented node vector `0 > θ₀ > ... > θ_{M-1}` is strictly decreasing. -/
theorem strictAnti_augNodes (m : CollocMesh M τ) : StrictAnti m.augNodes := by
  intro i j hij
  cases i using Fin.cases with
  | zero => cases j using Fin.cases with
    | zero => exact (lt_irrefl _ hij).elim
    | succ k => simpa [augNodes_zero, augNodes_succ] using m.nodes_neg k
  | succ k => cases j using Fin.cases with
    | zero => exact (Nat.not_lt_zero _ hij).elim
    | succ l => simpa [augNodes_succ] using m.strictAnti (Fin.succ_lt_succ_iff.mp hij)

/-- The augmented nodes `{0} ∪ Θ_M` are pairwise distinct. -/
theorem injective_augNodes (m : CollocMesh M τ) : Function.Injective m.augNodes :=
  m.strictAnti_augNodes.injective

/-- Every augmented node lies in `[-τ, 0]`. -/
theorem augNodes_mem_Icc (m : CollocMesh M τ) (j : Fin (M + 1)) :
    m.augNodes j ∈ Set.Icc (-τ) 0 :=
  j.cases (Set.right_mem_Icc.mpr (neg_nonpos.mpr m.tau_pos.le)) m.nodes_mem_Icc

end CollocMesh

private theorem chebNode_mem_Ioo {M : ℕ} (hM : 0 < M) {τ : ℝ} (hτ : 0 < τ) (j : Fin M) :
    (τ / 2) * (Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * (M : ℝ))) - 1) ∈
      Set.Ioo (-τ) 0 := by
  let α : ℝ := ((2 * (j : ℝ) + 1) * Real.pi) / (2 * (M : ℝ))
  have hj_lt : 2 * (j : ℝ) + 1 < 2 * (M : ℝ) := by exact_mod_cast (by omega : 2 * j.1 + 1 < 2 * M)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt : α < Real.pi := by
    dsimp [α]; rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hcos_lt : Real.cos α < 1 :=
    Real.cos_zero ▸ Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hα_pos.le, hα_lt.le⟩ hα_pos
  have hcos_gt : -1 < Real.cos α :=
    Real.cos_pi ▸ Real.strictAntiOn_cos ⟨hα_pos.le, hα_lt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hα_lt
  change (τ / 2) * (Real.cos α - 1) ∈ Set.Ioo (-τ) 0; constructor <;> nlinarith

private theorem affineChebNode_eq {M : ℕ} (hM : 0 < M) (τ : ℝ) (j : Fin M) :
    Polynomial.Chebyshev.affineChebyshevZeroNode (-τ) 0 (M - 1)
        (j.cast (Nat.sub_add_cancel hM).symm) =
      (τ / 2) * (Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * (M : ℝ))) - 1) := by
  rw [Polynomial.Chebyshev.affineChebyshevZeroNode_def,
    Polynomial.Chebyshev.chebyshevZeroNode_def]
  have hM_eq : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM
  change _ = _; rw [show ((j.cast (Nat.sub_add_cancel hM).symm : Fin ((M - 1) + 1)) : ℕ) = j.1
    from rfl, hM_eq]; ring

/-- The Chebyshev zero collocation mesh on `(-τ, 0)` of size `M > 0`, constructed by affine
transplantation `Polynomial.Chebyshev.affineChebyshevZeroNode (-τ) 0 (M - 1)`. -/
def chebMesh (M : ℕ) (hM : 0 < M) (τ : ℝ) (hτ : 0 < τ) : CollocMesh M τ where
  pos := hM
  nodes j := Polynomial.Chebyshev.affineChebyshevZeroNode (-τ) 0 (M - 1)
    (j.cast (Nat.sub_add_cancel hM).symm)
  strictAnti _ _ hij :=
    Polynomial.Chebyshev.strictAnti_affineChebyshevZeroNode (by linarith) (M - 1) hij
  mem_Ico j := by
    rw [affineChebNode_eq hM τ j]; exact Set.Ioo_subset_Ico_self (chebNode_mem_Ioo hM hτ j)

/-- Explicit trigonometric formula for the shifted Chebyshev zero nodes. -/
theorem chebMesh_apply (M : ℕ) (hM : 0 < M) (τ : ℝ) (hτ : 0 < τ) (j : Fin M) :
    (chebMesh M hM τ hτ).nodes j =
      (τ / 2) * (Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * (M : ℝ))) - 1) :=
  affineChebNode_eq hM τ j

/-- Every Chebyshev zero node lies strictly inside `(-τ, 0)`. -/
theorem chebMesh_mem_Ioo (M : ℕ) (hM : 0 < M) (τ : ℝ) (hτ : 0 < τ) (j : Fin M) :
    (chebMesh M hM τ hτ).nodes j ∈ Set.Ioo (-τ) 0 :=
  (chebMesh_apply M hM τ hτ j).symm ▸ chebNode_mem_Ioo hM hτ j

/-! ### Lagrange Bases and Differentiation Identities -/

section LagrangeBases

variable {M : ℕ} {τ : ℝ}

/-- Augmented Lagrange basis polynomials `ℓ_j` (`j : Fin (M + 1)`) associated with `{0} ∪ Θ_M`. -/
def augBasis (m : CollocMesh M τ) (j : Fin (M + 1)) : ℝ[X] :=
  Lagrange.basis Finset.univ m.augNodes j

/-- Definitional formula for `augBasis`. -/
theorem augBasis_def (m : CollocMesh M τ) (j : Fin (M + 1)) :
    augBasis m j = Lagrange.basis Finset.univ m.augNodes j := by rfl

/-- Interior Lagrange basis polynomials `ℓ̃_j` (`j : Fin M`) associated with `Θ_M`. -/
def innerBasis (m : CollocMesh M τ) (j : Fin M) : ℝ[X] :=
  Lagrange.basis Finset.univ m.nodes j

/-- Definitional formula for `innerBasis`. -/
theorem innerBasis_def (m : CollocMesh M τ) (j : Fin M) :
    innerBasis m j = Lagrange.basis Finset.univ m.nodes j := by rfl

/-- Kronecker delta property `ℓ_i(θ_j) = δ_{ij}` on `{0} ∪ Θ_M`. -/
@[simp] theorem eval_augBasis_node (m : CollocMesh M τ) (i j : Fin (M + 1)) :
    (augBasis m i).eval (m.augNodes j) = if i = j then 1 else 0 := by
  rw [augBasis_def]; split_ifs with h
  · subst h; exact Lagrange.eval_basis_self m.injective_augNodes.injOn (Finset.mem_univ _)
  · exact Lagrange.eval_basis_of_ne h (Finset.mem_univ _)

/-- Evaluation of `ℓ₀` at `0` equals `1`. -/
@[simp] theorem eval_augBasis_zero (m : CollocMesh M τ) : (augBasis m 0).eval 0 = 1 := by
  simpa using eval_augBasis_node m 0 0

/-- Every `ℓ_{j+1}` vanishes at `0`. -/
@[simp] theorem eval_augBasis_succ_zero (m : CollocMesh M τ) (j : Fin M) :
    (augBasis m j.succ).eval 0 = 0 := by
  simpa [Fin.succ_ne_zero j] using eval_augBasis_node m j.succ 0

/-- Evaluation of `ℓ_{j+1}` at interior node `m.nodes k`. -/
@[simp] theorem eval_augBasis_succ_node (m : CollocMesh M τ) (j k : Fin M) :
    (augBasis m j.succ).eval (m.nodes k) = if j = k then 1 else 0 := by
  simpa [Fin.succ_inj] using eval_augBasis_node m j.succ k.succ

/-- Kronecker delta property `ℓ̃_j(θ_k) = δ_{jk}` on `Θ_M`. -/
@[simp] theorem eval_innerBasis_node (m : CollocMesh M τ) (j k : Fin M) :
    (innerBasis m j).eval (m.nodes k) = if j = k then 1 else 0 := by
  rw [innerBasis_def]; split_ifs with h
  · subst h; exact Lagrange.eval_basis_self m.injective.injOn (Finset.mem_univ _)
  · exact Lagrange.eval_basis_of_ne h (Finset.mem_univ _)

/-- Degree of `augBasis m j` equals `M`. -/
theorem natDegree_augBasis (m : CollocMesh M τ) (j : Fin (M + 1)) :
    (augBasis m j).natDegree = M := by
  rw [augBasis_def, Lagrange.natDegree_basis m.injective_augNodes.injOn (Finset.mem_univ j)]; simp

/-- Degree of `innerBasis m j` equals `M - 1`. -/
theorem natDegree_innerBasis (m : CollocMesh M τ) (j : Fin M) :
    (innerBasis m j).natDegree = M - 1 := by
  rw [innerBasis_def, Lagrange.natDegree_basis m.injective.injOn (Finset.mem_univ j)]; simp

/-- Partition of unity `∑ j, ℓ_j = 1`. -/
theorem sum_augBasis_eq_one (m : CollocMesh M τ) : ∑ j : Fin (M + 1), augBasis m j = 1 := by
  simp_rw [augBasis_def]; exact Lagrange.sum_basis m.injective_augNodes.injOn Finset.univ_nonempty

/-- Pointwise partition of unity `∑ j, ℓ_j(θ) = 1`. -/
@[simp] theorem sum_eval_augBasis_eq_one (m : CollocMesh M τ) (θ : ℝ) :
    ∑ j : Fin (M + 1), (augBasis m j).eval θ = 1 := by
  rw [← Polynomial.eval_finsetSum, sum_augBasis_eq_one, Polynomial.eval_one]

/-- Partition of unity for interior basis `∑ j, ℓ̃_j = 1`. -/
theorem sum_innerBasis_eq_one (m : CollocMesh M τ) : ∑ j : Fin M, innerBasis m j = 1 := by
  have : Nonempty (Fin M) := ⟨⟨0, m.pos⟩⟩
  simp_rw [innerBasis_def]; exact Lagrange.sum_basis m.injective.injOn Finset.univ_nonempty

/-- Derivative sum identity `∑ j, ℓ_j' = 0`. -/
theorem sum_derivative_augBasis_eq_zero (m : CollocMesh M τ) :
    ∑ j : Fin (M + 1), (augBasis m j).derivative = 0 := by
  simpa [Polynomial.derivative_sum] using congrArg Polynomial.derivative (sum_augBasis_eq_one m)

/-- Pointwise derivative sum identity `∑ j, ℓ_j'(θ) = 0`. -/
@[simp] theorem sum_eval_derivative_augBasis_eq_zero (m : CollocMesh M τ) (θ : ℝ) :
    ∑ j : Fin (M + 1), (augBasis m j).derivative.eval θ = 0 := by
  rw [← Polynomial.eval_finsetSum, sum_derivative_augBasis_eq_zero, Polynomial.eval_zero]

/-- Exact polynomial interpolation of `X` on `{0} ∪ Θ_M`: `∑ j, θ_j ℓ_j = X`. -/
theorem sum_nodes_mul_augBasis_eq_X (m : CollocMesh M τ) :
    ∑ j : Fin M, Polynomial.C (m.nodes j) * augBasis m j.succ = Polynomial.X := by
  have hdeg : (Polynomial.X : ℝ[X]).degree < (Finset.univ : Finset (Fin (M + 1))).card := by
    rw [Polynomial.degree_X, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.succ_lt_succ m.pos
  have hinterp := (Lagrange.eq_interpolate m.injective_augNodes.injOn hdeg).symm
  rw [Lagrange.interpolate_apply, Fin.sum_univ_succ] at hinterp
  simpa [augBasis_def, CollocMesh.augNodes_zero, CollocMesh.augNodes_succ] using hinterp

/-- Polynomial differentiation identity: `∑ j, θ_j ℓ_j' = 1`. -/
theorem sum_nodes_mul_derivative_augBasis_eq_one_poly (m : CollocMesh M τ) :
    ∑ j : Fin M, Polynomial.C (m.nodes j) * (augBasis m j.succ).derivative = 1 := by
  simpa [Polynomial.derivative_sum] using
    congrArg Polynomial.derivative (sum_nodes_mul_augBasis_eq_X m)

/-- Pointwise differentiation identity: `∑ j, θ_j ℓ_j'(θ) = 1`. -/
@[simp] theorem sum_nodes_mul_derivative_augBasis_eq_one (m : CollocMesh M τ) (θ : ℝ) :
    ∑ j : Fin M, m.nodes j * (augBasis m j.succ).derivative.eval θ = 1 := by
  simpa [Polynomial.eval_finsetSum] using
    congrArg (Polynomial.eval θ) (sum_nodes_mul_derivative_augBasis_eq_one_poly m)

/-- Polynomial relation between `ℓ_{j+1}` and `ℓ̃_j`: `ℓ_{j+1}(X) = (X / θ_j) ℓ̃_j(X)`. -/
theorem augBasis_succ_eq_poly (m : CollocMesh M τ) (j : Fin M) :
    augBasis m j.succ = Polynomial.C (m.nodes j)⁻¹ * Polynomial.X * innerBasis m j := by
  rw [augBasis_def, innerBasis_def, Lagrange.basis, Lagrange.basis]
  have herase : Finset.univ.erase j.succ =
      insert (0 : Fin (M + 1)) ((Finset.univ.erase j).image Fin.succ) := by
    ext k; cases k using Fin.cases with
    | zero => simp [eq_comm, Fin.succ_ne_zero]
    | succ l => simp [Fin.succ_inj]
  rw [herase, Finset.prod_insert (by simp [Fin.succ_ne_zero]),
    Finset.prod_image (fun a _ b _ h ↦ Fin.succ_injective _ h),
    show Lagrange.basisDivisor (m.augNodes j.succ) (m.augNodes 0) =
      Polynomial.C (m.nodes j)⁻¹ * Polynomial.X by simp [Lagrange.basisDivisor]]
  congr 1

/-- Pointwise relation `ℓ_{j+1}(θ) = (θ / θ_j) ℓ̃_j(θ)`. -/
theorem augBasis_succ_eq (m : CollocMesh M τ) (j : Fin M) (θ : ℝ) :
    (augBasis m j.succ).eval θ = (θ / m.nodes j) * (innerBasis m j).eval θ := by
  rw [augBasis_succ_eq_poly]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring

end LagrangeBases

/-! ### Discretization Operators `P_M`, `R_M`, `D_M`, `F_M` -/

section DiscretizationOps

variable {M : ℕ} {τ : ℝ}

private theorem intervalIntegrable_poly {𝕜 : Type*} [RCLike 𝕜] (p : ℝ[X]) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ algebraMap ℝ 𝕜 (p.eval s)) volume a b :=
  ((RCLike.continuous_ofReal.comp p.continuous).congr fun s ↦ by
    simp [RCLike.algebraMap_eq_ofReal]).intervalIntegrable a b

private theorem integral_poly_deriv_to_zero {𝕜 : Type*} [RCLike 𝕜] (p : ℝ[X]) (x : ℝ) :
    ∫ s in x..0, algebraMap ℝ 𝕜 (p.derivative.eval s) = algebraMap ℝ 𝕜 (p.eval 0 - p.eval x) := by
  have hd : ∀ s ∈ Set.uIcc x 0, HasDerivAt (fun t ↦ algebraMap ℝ 𝕜 (p.eval t))
      (algebraMap ℝ 𝕜 (p.derivative.eval s)) s := fun s _ ↦ by
    simpa [Algebra.algebraMap_eq_smul_one] using (p.hasDerivAt s).smul_const (1 : 𝕜)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_poly _ x 0), map_sub]

private theorem volterraOfIntegrable_poly_deriv {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)]
    (p : ℝ[X]) (θ : ℝ) : volterraOfIntegrable hτ.out.le
      (intervalIntegrable_poly (𝕜 := 𝕜) p.derivative (-τ) 0) θ =
    algebraMap ℝ 𝕜
      (p.eval (Set.projIcc (-τ) 0 (by linarith [hτ.out]) θ).1 - p.eval 0) := by
  have hle : -τ ≤ 0 := by linarith [hτ.out]
  have h_mem : ∀ x ∈ Set.Icc (-τ) 0,
      volterraOfIntegrable hτ.out.le (intervalIntegrable_poly (𝕜 := 𝕜) p.derivative (-τ) 0) x =
        algebraMap ℝ 𝕜 (p.eval x - p.eval 0) := fun x hx ↦ by
    rw [volterraOfIntegrable_apply, volterraFun_of_mem hx, integral_poly_deriv_to_zero,
      ← map_neg, neg_sub]
  rcases le_total θ (-τ) with h1 | h1
  · rw [Set.projIcc_of_le_left hle h1, (volterraOfIntegrable hτ.out.le _).apply_of_le_neg h1]
    exact h_mem (-τ) (Set.left_mem_Icc.mpr hle)
  · rcases le_total 0 θ with h2 | h2
    · rw [Set.projIcc_of_right_le hle h2,
        (volterraOfIntegrable hτ.out.le _).apply_of_nonneg h2, sub_self, map_zero]
    · rw [Set.projIcc_of_mem hle ⟨h1, h2⟩]; exact h_mem θ ⟨h1, h2⟩

private theorem clm_sum_proj_apply {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (f : Fin M → E) (y : Fin M → 𝕜) :
    (∑ j : Fin M, (ContinuousLinearMap.proj (R := 𝕜) j).smulRight (f j)) y =
      ∑ j : Fin M, y j • f j := by
  simp [ContinuousLinearMap.proj_apply]

private theorem nbv_finset_sum_apply {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} (s : Finset ι)
    (f : ι → NBVFun τ 𝕜) (θ : ℝ) : (∑ i ∈ s, f i) θ = ∑ i ∈ s, f i θ := by
  classical
  induction s using Finset.induction_on <;> simp_all [Finset.sum_insert]

private theorem nbv_sum_proj_apply {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)]
    (b : Fin M → NBVFun τ 𝕜) (y : Fin M → 𝕜) (θ : ℝ) :
    (∑ j : Fin M, (ContinuousLinearMap.proj (R := 𝕜) j).smulRight (b j)) y θ =
      ∑ j : Fin M, y j * b j θ := by
  rw [clm_sum_proj_apply, nbv_finset_sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ NBVFun.smul_apply _ _ _

private def liftNBVBasis (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜] [hτ : Fact (0 < τ)]
    (j : Fin M) : NBVFun τ 𝕜 :=
  volterraOfIntegrable hτ.out.le
    (intervalIntegrable_poly (𝕜 := 𝕜) (augBasis m j.succ).derivative (-τ) 0)

private def liftNBVDerivativeBasis (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜]
    [hτ : Fact (0 < τ)] (j : Fin M) : NBVFun τ 𝕜 :=
  volterraOfIntegrable hτ.out.le
    (intervalIntegrable_poly (𝕜 := 𝕜) (augBasis m j.succ).derivative.derivative (-τ) 0) -
    algebraMap ℝ 𝕜 ((augBasis m j.succ).derivative.eval 0) • heavisideQ τ 𝕜

private theorem liftNBVDerivativeBasis_apply (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜]
    [hτ : Fact (0 < τ)] (j : Fin M) (θ : ℝ) :
    liftNBVDerivativeBasis m 𝕜 j θ = if θ < 0 then
      algebraMap ℝ 𝕜 ((augBasis m j.succ).derivative.eval (max (-τ) θ)) else 0 := by
  rw [liftNBVDerivativeBasis, NBVFun.sub_apply, NBVFun.smul_apply, heavisideQ_apply,
    volterraOfIntegrable_poly_deriv]
  have hle : -τ ≤ 0 := by linarith [hτ.out]
  split_ifs with hθ
  · simp only [mul_neg, mul_one, sub_neg_eq_add, map_sub, sub_add_cancel]
    rcases le_total θ (-τ) with h1 | h1
    · rw [Set.projIcc_of_le_left hle h1, max_eq_left h1]
    · rw [Set.projIcc_of_mem hle ⟨h1, hθ.le⟩, max_eq_right h1]
  · simp [Set.projIcc_of_right_le hle (le_of_not_gt hθ)]

/-- Pseudospectral polynomial lifting operator `P_M : (Fin M → 𝕜) →L[𝕜] NBVFun τ 𝕜`. -/
def liftNBV (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜] [Fact (0 < τ)] :
    (Fin M → 𝕜) →L[𝕜] NBVFun τ 𝕜 :=
  ∑ j : Fin M, (ContinuousLinearMap.proj (R := 𝕜) j).smulRight (liftNBVBasis m 𝕜 j)

/-- Pointwise evaluation of `liftNBV m 𝕜 y` on `ℝ`. -/
theorem liftNBV_apply (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜] [hτ : Fact (0 < τ)]
    (y : Fin M → 𝕜) (θ : ℝ) :
    liftNBV m 𝕜 y θ = ∑ j : Fin M, y j * algebraMap ℝ 𝕜
      ((augBasis m j.succ).eval (Set.projIcc (-τ) 0 (by linarith [hτ.out]) θ).1) := by
  rw [liftNBV, nbv_sum_proj_apply]
  simp_rw [liftNBVBasis, volterraOfIntegrable_poly_deriv, eval_augBasis_succ_zero, sub_zero]

/-- Evaluation of `liftNBV m 𝕜 y` on `Set.Icc (-τ) 0`. -/
theorem liftNBV_apply_mem (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜] [hτ : Fact (0 < τ)]
    (y : Fin M → 𝕜) {θ : ℝ} (hθ : θ ∈ Set.Icc (-τ) 0) :
    liftNBV m 𝕜 y θ = ∑ j : Fin M, y j * algebraMap ℝ 𝕜 ((augBasis m j.succ).eval θ) := by
  rw [liftNBV_apply, Set.projIcc_of_mem (by linarith [hτ.out]) hθ]

/-- Evaluation of `liftNBV m 𝕜 y` at node `m.nodes k` recovers `y k`. -/
@[simp] theorem liftNBV_apply_node (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜] [hτ : Fact (0 < τ)]
    (y : Fin M → 𝕜) (k : Fin M) : liftNBV m 𝕜 y (m.nodes k) = y k := by
  rw [liftNBV_apply_mem m 𝕜 y (m.nodes_mem_Icc k)]; simp [eval_augBasis_succ_node]

/-- Canonical derivative representative of `C₀(P_M y)` in `NBVFun τ 𝕜`, equal to `∑ y_j ℓ_j'` on
`[-τ, 0)` and `0` at `θ ≥ 0`. -/
def liftNBVDerivative (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜] [Fact (0 < τ)] :
    (Fin M → 𝕜) →L[𝕜] NBVFun τ 𝕜 :=
  ∑ j : Fin M, (ContinuousLinearMap.proj (R := 𝕜) j).smulRight (liftNBVDerivativeBasis m 𝕜 j)

/-- Pointwise evaluation of `liftNBVDerivative m 𝕜 y` on `ℝ`. -/
@[simp] theorem liftNBVDerivative_apply (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜]
    [hτ : Fact (0 < τ)] (y : Fin M → 𝕜) (θ : ℝ) :
    liftNBVDerivative m 𝕜 y θ = if θ < 0 then
      ∑ j : Fin M, y j * algebraMap ℝ 𝕜 ((augBasis m j.succ).derivative.eval (max (-τ) θ))
    else 0 := by
  rw [liftNBVDerivative, nbv_sum_proj_apply]
  simp_rw [liftNBVDerivativeBasis_apply]; split_ifs <;> simp

/-- Evaluation of `liftNBVDerivative m 𝕜 y` on `[-τ, 0)`. -/
theorem liftNBVDerivative_apply_mem (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜]
    [hτ : Fact (0 < τ)] (y : Fin M → 𝕜) {θ : ℝ} (hθ : θ ∈ Set.Ico (-τ) 0) :
    liftNBVDerivative m 𝕜 y θ =
      ∑ j : Fin M, y j * algebraMap ℝ 𝕜 ((augBasis m j.succ).derivative.eval θ) := by
  simp [hθ.2, max_eq_right hθ.1]

/-- Evaluation of `liftNBVDerivative m 𝕜 y` at collocation node `m.nodes k`. -/
theorem liftNBVDerivative_apply_node (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜]
    [Fact (0 < τ)] (y : Fin M → 𝕜) (k : Fin M) :
    liftNBVDerivative m 𝕜 y (m.nodes k) =
      ∑ j : Fin M, y j * algebraMap ℝ 𝕜 ((augBasis m j.succ).derivative.eval (m.nodes k)) :=
  liftNBVDerivative_apply_mem m 𝕜 y (m.mem_Ico k)

/-- `volterraNBV (liftNBVDerivative m 𝕜 y) = liftNBV m 𝕜 y`. -/
theorem volterraNBV_liftNBVDerivative (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜]
    [hτ : Fact (0 < τ)] (y : Fin M → 𝕜) :
    volterraNBV τ 𝕜 (liftNBVDerivative m 𝕜 y) = liftNBV m 𝕜 y := by
  apply NBVFun.ext_Icc hτ.out.le; intro θ hθ
  rw [volterraNBV_apply, volterraFun_of_mem hθ, liftNBV_apply_mem m 𝕜 y hθ]
  have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc θ 0 → (liftNBVDerivative m 𝕜 y) s =
      ∑ j : Fin M, y j * algebraMap ℝ 𝕜 ((augBasis m j.succ).derivative.eval s) := by
    filter_upwards [show ∀ᵐ s : ℝ, s ≠ 0 by rw [ae_iff]; simp] with s hs0 hs
    rw [Set.uIoc_of_le hθ.2] at hs
    exact liftNBVDerivative_apply_mem m 𝕜 y ⟨hθ.1.trans hs.1.le, lt_of_le_of_ne hs.2 hs0⟩
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_finsetSum (fun j _ ↦
    (intervalIntegrable_poly (𝕜 := 𝕜) (augBasis m j.succ).derivative θ 0).const_mul (y j))]
  have hint : ∀ j : Fin M,
      ∫ s in θ..0, y j * algebraMap ℝ 𝕜 ((augBasis m j.succ).derivative.eval s) =
        -(y j * algebraMap ℝ 𝕜 ((augBasis m j.succ).eval θ)) := fun j ↦ by
    rw [intervalIntegral.integral_const_mul, integral_poly_deriv_to_zero,
      eval_augBasis_succ_zero, zero_sub, map_neg, mul_neg]
  simp_rw [hint, Finset.sum_neg_distrib, neg_neg]

/-- `liftNBVDerivative m 𝕜 y` belongs to `C0Set (liftNBV m 𝕜 y)`. -/
theorem liftNBVDerivative_mem_C0Set (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜]
    [Fact (0 < τ)] (y : Fin M → 𝕜) :
    liftNBVDerivative m 𝕜 y ∈ C0Set (liftNBV m 𝕜 y) :=
  (mem_C0Set_iff _ _).mpr (volterraNBV_liftNBVDerivative m 𝕜 y)

/-- `liftNBV m 𝕜 y` lies in the generator domain `D(C₀)`. -/
theorem liftNBV_mem_C0Domain (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜]
    [Fact (0 < τ)] (y : Fin M → 𝕜) : liftNBV m 𝕜 y ∈ C0Domain τ 𝕜 :=
  (mem_C0Domain_iff _).mpr ⟨liftNBVDerivative m 𝕜 y, volterraNBV_liftNBVDerivative m 𝕜 y⟩

/-- Every `liftNBV m 𝕜 y` belongs to `AC₀`. -/
theorem isAC0_liftNBV (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜] [hτ : Fact (0 < τ)]
    (y : Fin M → 𝕜) : IsAC0 (liftNBV m 𝕜 y) := by
  rw [← volterraNBV_liftNBVDerivative m 𝕜 y]; exact isAC0_volterraNBV _

/-- Any element `φ ∈ C0Set (liftNBV m 𝕜 y)` agrees with `liftNBVDerivative m 𝕜 y` on `(-τ, 0)`. -/
theorem eqOn_Ioo_liftNBVDerivative_of_mem_C0Set (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜]
    [hτ : Fact (0 < τ)] {y : Fin M → 𝕜} {φ : NBVFun τ 𝕜} (hφ : φ ∈ C0Set (liftNBV m 𝕜 y))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (-τ) 0) : φ θ = liftNBVDerivative m 𝕜 y θ := by
  rw [mem_C0Set_iff] at hφ
  let ψ : NBVFun τ 𝕜 := φ - liftNBVDerivative m 𝕜 y
  have hV : volterraNBV τ 𝕜 ψ = 0 := by rw [map_sub, hφ, volterraNBV_liftNBVDerivative, sub_self]
  have hint : ∀ {a b : ℝ}, -τ ≤ a → a ≤ b → b ≤ 0 → IntervalIntegrable ψ volume a b :=
    fun ha hab hb ↦ ψ.intervalIntegrable.mono_set (by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by linarith [hτ.out])]
      exact Set.Icc_subset_Icc ha hb)
  have h_zero : ∀ x ∈ Set.Icc (-τ) 0, ∫ s in x..0, ψ s = 0 := fun x hx ↦ by
    have hx0 := congrArg (fun f : NBVFun τ 𝕜 ↦ f x) hV
    simpa [volterraNBV_apply, volterraFun_of_mem hx] using hx0
  have h_int_zero : ∀ u ∈ Set.Ioo θ 0, ∫ s in θ..u, ψ s = 0 := fun u hu ↦ by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint hθ.1.le hu.1.le hu.2.le) (hint (hθ.1.le.trans hu.1.le) hu.2.le le_rfl)
    rw [h_zero θ (Set.Ioo_subset_Icc_self hθ),
      h_zero u ⟨hθ.1.le.trans hu.1.le, hu.2.le⟩, add_zero] at hadd; exact hadd
  by_contra hne
  have hpos : 0 < ‖ψ θ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (ψ.rightContinuousOn hθ)
    (‖ψ θ‖ / 2) (half_pos hpos)
  let u : ℝ := θ + min (δ / 2) ((-θ) / 2)
  have hu_gt : θ < u := by
    dsimp [u]; linarith [lt_min (half_pos hδ_pos) (half_pos (neg_pos.mpr hθ.2))]
  have hu_lt : u < 0 := by dsimp [u]; linarith [min_le_right (δ / 2) ((-θ) / 2)]
  have hint_diff : ∫ s in θ..u, (ψ θ - ψ s) = (u - θ) • ψ θ := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hint hθ.1.le hu_gt.le hu_lt.le),
      intervalIntegral.integral_const, h_int_zero u ⟨hu_gt, hu_lt⟩, sub_zero]
  have hbound : ‖(u - θ) • ψ θ‖ ≤ (‖ψ θ‖ / 2) * |u - θ| := by
    rw [← hint_diff]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [Set.uIoc_of_le hu_gt.le] at hs; rw [norm_sub_rev, ← dist_eq_norm]
    refine (hδ (show s ∈ Set.Ici θ from hs.1.le) ?_).le
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
    dsimp [u] at *; linarith [hs.2, min_le_left (δ / 2) ((-θ) / 2)]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hu_gt)] at hbound
  nlinarith [sub_pos.mpr hu_gt]

/-- Restriction operator `R_M : NBVFun τ 𝕜 →L[𝕜] (Fin M → 𝕜)`, `(R_M φ)_j = φ(θ_j)`. -/
def restrictNodes (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜] [hτ : Fact (0 < τ)] :
    NBVFun τ 𝕜 →L[𝕜] (Fin M → 𝕜) :=
  LinearMap.mkContinuous (⟨⟨fun φ j ↦ φ (m.nodes j), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ :
    NBVFun τ 𝕜 →ₗ[𝕜] (Fin M → 𝕜)) 1 fun φ ↦ by
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg φ)]
    exact fun j ↦ φ.norm_apply_le_norm (m.nodes j)

/-- Pointwise evaluation of `restrictNodes`. -/
@[simp] theorem restrictNodes_apply (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜]
    [hτ : Fact (0 < τ)] (φ : NBVFun τ 𝕜) (j : Fin M) :
    restrictNodes m 𝕜 φ j = φ (m.nodes j) := by rfl

/-- Operator norm bound `‖R_M‖ ≤ 1`. -/
theorem norm_restrictNodes_le_one (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜]
    [Fact (0 < τ)] : ‖restrictNodes m 𝕜‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Left-inverse property `R_M P_M = I`. -/
@[simp] theorem restrictNodes_liftNBV (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜]
    [hτ : Fact (0 < τ)] (y : Fin M → 𝕜) : restrictNodes m 𝕜 (liftNBV m 𝕜 y) = y := by
  ext j; rw [restrictNodes_apply, liftNBV_apply_node]

/-- Collocation differentiation matrix `(D_M)_{kj} = ℓ_{j+1}'(θ_k)`. -/
def diffMatrix (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜] : Matrix (Fin M) (Fin M) 𝕜 :=
  Matrix.of fun k j ↦ algebraMap ℝ 𝕜 ((augBasis m j.succ).derivative.eval (m.nodes k))

/-- Entry formula for `diffMatrix`. -/
@[simp] theorem diffMatrix_apply (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜] (k j : Fin M) :
    diffMatrix m 𝕜 k j =
      algebraMap ℝ 𝕜 ((augBasis m j.succ).derivative.eval (m.nodes k)) := by rfl

/-- Pseudospectral differentiation operator `D_M : (Fin M → 𝕜) →L[𝕜] (Fin M → 𝕜)`. -/
def diffOp (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜] : (Fin M → 𝕜) →L[𝕜] (Fin M → 𝕜) :=
  ∑ j : Fin M, (ContinuousLinearMap.proj (R := 𝕜) j).smulRight (fun k ↦ diffMatrix m 𝕜 k j)

/-- Definitional formula for `diffOp`. -/
theorem diffOp_def (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜] : diffOp m 𝕜 = ∑ j : Fin M,
    (ContinuousLinearMap.proj (R := 𝕜) j).smulRight (fun k ↦ diffMatrix m 𝕜 k j) := by rfl

/-- Componentwise formula `(D_M y)_k = ∑ j, (D_M)_{kj} y_j`. -/
@[simp] theorem diffOp_apply (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜] (y : Fin M → 𝕜)
    (k : Fin M) : diffOp m 𝕜 y k = ∑ j : Fin M, diffMatrix m 𝕜 k j * y j := by
  rw [diffOp_def]; simp [smul_eq_mul, mul_comm]

/-- Matrix-vector action identity `D_M y = diffMatrix m 𝕜 *ᵥ y`. -/
theorem diffOp_eq_mulVec (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜] (y : Fin M → 𝕜) :
    diffOp m 𝕜 y = (diffMatrix m 𝕜).mulVec y := by
  ext k; simp [Matrix.mulVec, dotProduct]

/-- `D_M y = R_M (liftNBVDerivative m 𝕜 y)`. -/
theorem diffOp_eq_restrictNodes_liftNBVDerivative (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜]
    [hτ : Fact (0 < τ)] (y : Fin M → 𝕜) :
    diffOp m 𝕜 y = restrictNodes m 𝕜 (liftNBVDerivative m 𝕜 y) := by
  ext k; rw [diffOp_apply, restrictNodes_apply, liftNBVDerivative_apply_node]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [diffMatrix_apply, mul_comm]

/-- When all nodes lie in `(-τ, 0)`, `D_M y = R_M φ` for every `φ ∈ C₀(P_M y)`. -/
theorem diffOp_eq_restrictNodes_of_mem_C0Set (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜]
    [hτ : Fact (0 < τ)] (hm_int : ∀ k : Fin M, m.nodes k ∈ Set.Ioo (-τ) 0)
    {y : Fin M → 𝕜} {φ : NBVFun τ 𝕜} (hφ : φ ∈ C0Set (liftNBV m 𝕜 y)) :
    restrictNodes m 𝕜 φ = diffOp m 𝕜 y := by
  rw [diffOp_eq_restrictNodes_liftNBVDerivative]; ext k
  exact eqOn_Ioo_liftNBVDerivative_of_mem_C0Set m 𝕜 hφ (hm_int k)

private theorem sum_nodes_mul_deriv_eq_𝕜 (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜]
    (b : 𝕜) (θ : ℝ) :
    ∑ j : Fin M, (b * algebraMap ℝ 𝕜 (m.nodes j)) *
        algebraMap ℝ 𝕜 ((augBasis m j.succ).derivative.eval θ) = b := by
  calc ∑ j : Fin M, (b * algebraMap ℝ 𝕜 (m.nodes j)) *
        algebraMap ℝ 𝕜 ((augBasis m j.succ).derivative.eval θ)
      = b * algebraMap ℝ 𝕜 (∑ j : Fin M, m.nodes j * (augBasis m j.succ).derivative.eval θ) := by
        rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]; ring
    _ = b := by rw [sum_nodes_mul_derivative_augBasis_eq_one, map_one, mul_one]

/-- Action of `D_M` on `k ↦ b * θ_k` yields the constant vector `k ↦ b`. -/
theorem diffOp_const_mul_nodes (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜] (b : 𝕜) :
    diffOp m 𝕜 (fun j ↦ b * algebraMap ℝ 𝕜 (m.nodes j)) = fun _ ↦ b := by
  ext k
  simpa [diffOp_apply, diffMatrix_apply, mul_comm] using sum_nodes_mul_deriv_eq_𝕜 m 𝕜 b (m.nodes k)

private theorem memLp_poly {τ : ℝ} (𝕜 : Type*) [RCLike 𝕜] (p : ℝ[X]) :
    MemLp (fun θ : ℝ ↦ algebraMap ℝ 𝕜 (p.eval θ)) 1 (volume.restrict (Set.Icc (-τ) 0)) :=
  MeasureTheory.memLp_one_iff_integrable.mpr <|
    ((RCLike.continuous_ofReal.comp p.continuous).congr fun θ ↦ by
      simp [RCLike.algebraMap_eq_ofReal]).continuousOn.integrableOn_Icc

private def basisDerivLp (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜] (j : Fin M) :
    MeasureTheory.Lp 𝕜 1 (volume.restrict (Set.Icc (-τ) 0)) :=
  (memLp_poly 𝕜 (augBasis m j.succ).derivative).toLp _

/-- Continuous linear map sending `y : Fin M → 𝕜` to `∑ y_j ℓ_j'` in `L¹([-τ, 0], 𝕜)`. -/
def evalPolyDerivative (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜] :
    (Fin M → 𝕜) →L[𝕜] MeasureTheory.Lp 𝕜 1 (volume.restrict (Set.Icc (-τ) 0)) :=
  ∑ j : Fin M, (ContinuousLinearMap.proj (R := 𝕜) j).smulRight (basisDerivLp m 𝕜 j)

/-- Almost-everywhere evaluation of `evalPolyDerivative m 𝕜 y` on `[-τ, 0]`. -/
theorem coeFn_evalPolyDerivative (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜] (y : Fin M → 𝕜) :
    (evalPolyDerivative m 𝕜 y : ℝ → 𝕜) =ᵐ[volume.restrict (Set.Icc (-τ) 0)]
      fun θ ↦ ∑ j : Fin M, y j * algebraMap ℝ 𝕜 ((augBasis m j.succ).derivative.eval θ) := by
  let μ := volume.restrict (Set.Icc (-τ) 0)
  have h1 := MeasureTheory.Lp.coeFn_fun_finsetSum (μ := μ) Finset.univ
    (fun j : Fin M ↦ y j • basisDerivLp m 𝕜 j)
  have h2 : ∀ j : Fin M, (⇑(y j • basisDerivLp m 𝕜 j) : ℝ → 𝕜) =ᵐ[μ]
      fun θ ↦ y j * algebraMap ℝ 𝕜 ((augBasis m j.succ).derivative.eval θ) := fun j ↦ by
    filter_upwards [MeasureTheory.Lp.coeFn_smul (y j) (basisDerivLp m 𝕜 j),
      MeasureTheory.MemLp.coeFn_toLp (memLp_poly 𝕜 (augBasis m j.succ).derivative)] with
        θ hθ hb
    simpa [basisDerivLp, smul_eq_mul, hb] using hθ
  filter_upwards [h1, ae_all_iff.mpr h2] with θ hθ1 hθ2
  rw [show evalPolyDerivative m 𝕜 y = ∑ j : Fin M, y j • basisDerivLp m 𝕜 j from
    clm_sum_proj_apply (basisDerivLp m 𝕜) y, hθ1]
  exact Finset.sum_congr rfl fun j _ ↦ hθ2 j

/-- `evalPolyDerivative m 𝕜 y` agrees almost everywhere on `[-τ, 0]` with `liftNBVDerivative`. -/
theorem coeFn_evalPolyDerivative_eq_liftNBVDerivative (m : CollocMesh M τ) (𝕜 : Type*)
    [RCLike 𝕜] [hτ : Fact (0 < τ)] (y : Fin M → 𝕜) :
    (evalPolyDerivative m 𝕜 y : ℝ → 𝕜) =ᵐ[volume.restrict (Set.Icc (-τ) 0)]
      (liftNBVDerivative m 𝕜 y : ℝ → 𝕜) := by
  filter_upwards [coeFn_evalPolyDerivative m 𝕜 y, ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (show ∀ᵐ θ : ℝ, θ ≠ 0 by rw [ae_iff]; simp)] with θ hθ_p hθ_m hθ_n
  rw [hθ_p]; exact (liftNBVDerivative_apply_mem m 𝕜 y ⟨hθ_m.1, lt_of_le_of_ne hθ_m.2 hθ_n⟩).symm

/-- `volterraLp τ 𝕜 (evalPolyDerivative m 𝕜 y) = liftNBV m 𝕜 y`. -/
theorem volterraLp_evalPolyDerivative (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜]
    [hτ : Fact (0 < τ)] (y : Fin M → 𝕜) :
    volterraLp τ 𝕜 (evalPolyDerivative m 𝕜 y) = liftNBV m 𝕜 y := by
  apply NBVFun.ext_Icc hτ.out.le; intro θ hθ
  rw [volterraLp_apply, volterraFun_of_mem hθ, ← volterraNBV_liftNBVDerivative m 𝕜 y,
    volterraNBV_apply, volterraFun_of_mem hθ, intervalIntegral.integral_of_le hθ.2,
    intervalIntegral.integral_of_le hθ.2, integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      ((Set.Ioc_subset_Ioc_left hθ.1).trans Set.Ioc_subset_Icc_self)
      (coeFn_evalPolyDerivative_eq_liftNBVDerivative m 𝕜 y))]

/-- `evalPolyDerivative` on `j ↦ b * θ_j` equals the constant `L¹` function `constL1 τ b`. -/
theorem evalPolyDerivative_const_mul_nodes (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜] (b : 𝕜) :
    evalPolyDerivative m 𝕜 (fun j ↦ b * algebraMap ℝ 𝕜 (m.nodes j)) = constL1 τ b := by
  apply MeasureTheory.Lp.ext
  filter_upwards [coeFn_evalPolyDerivative m 𝕜 (fun j ↦ b * algebraMap ℝ 𝕜 (m.nodes j)),
    coeFn_constL1 τ b] with θ hθ1 hθ2
  rw [hθ1, hθ2, sum_nodes_mul_deriv_eq_𝕜]

/-- Discretized right-hand side `F_M(y) = F(∑ j, y_j ℓ_{j+1}')`. -/
def discrRHS {𝕜 : Type*} [RCLike 𝕜] (m : CollocMesh M τ)
    (F : MeasureTheory.Lp 𝕜 1 (volume.restrict (Set.Icc (-τ) 0)) → 𝕜) (y : Fin M → 𝕜) : 𝕜 :=
  F (evalPolyDerivative m 𝕜 y)

/-- Definitional formula for `discrRHS`. -/
theorem discrRHS_def {𝕜 : Type*} [RCLike 𝕜] (m : CollocMesh M τ)
    (F : MeasureTheory.Lp 𝕜 1 (volume.restrict (Set.Icc (-τ) 0)) → 𝕜) :
    discrRHS m F = fun y ↦ F (evalPolyDerivative m 𝕜 y) := by rfl

/-- Pointwise evaluation of `discrRHS`. -/
@[simp] theorem discrRHS_apply {𝕜 : Type*} [RCLike 𝕜] (m : CollocMesh M τ)
    (F : MeasureTheory.Lp 𝕜 1 (volume.restrict (Set.Icc (-τ) 0)) → 𝕜) (y : Fin M → 𝕜) :
    discrRHS m F y = F (evalPolyDerivative m 𝕜 y) := by rfl

end DiscretizationOps

/-! ### Theorem 1 (Equilibrium Correspondence) and Theorem 2 (Linearization Commutation) -/

section EquilibriaAndLinearization

variable {M : ℕ} {τ : ℝ}

private theorem evalPolyDerivative_const_mul_nodes_real (m : CollocMesh M τ) (bbar : ℝ) :
    evalPolyDerivative m ℝ (fun j ↦ bbar * m.nodes j) = constL1 τ bbar := by
  simpa using evalPolyDerivative_const_mul_nodes m ℝ bbar

/-- Forward equilibrium correspondence: an equilibrium `b̄ = F(b̄)` of the renewal equation induces
an equilibrium `x̄_j = b̄ θ_j` of the discretized ODE `D_M x - F_M(x) 1 = 0`. -/
theorem equil_forward (m : CollocMesh M τ)
    (F : MeasureTheory.Lp ℝ 1 (volume.restrict (Set.Icc (-τ) 0)) → ℝ)
    {bbar : ℝ} (hb : bbar = F (constL1 τ bbar)) :
    let xbar : Fin M → ℝ := fun j ↦ bbar * m.nodes j
    diffOp m ℝ xbar - (fun _ ↦ discrRHS m F xbar) = 0 := by
  intro xbar
  rw [show diffOp m ℝ xbar = fun _ ↦ bbar by simpa [xbar] using diffOp_const_mul_nodes m ℝ bbar,
    discrRHS_apply, evalPolyDerivative_const_mul_nodes_real m bbar, ← hb, sub_self]

/-- Converse equilibrium correspondence: an equilibrium `x̄` of the discretized ODE satisfies
`x̄_j / θ_j = b̄` independently of `j` and `b̄ = F(b̄)` for `b̄ = F_M(x̄)`. -/
theorem equil_backward (m : CollocMesh M τ)
    (F : MeasureTheory.Lp ℝ 1 (volume.restrict (Set.Icc (-τ) 0)) → ℝ)
    {xbar : Fin M → ℝ} (hx : diffOp m ℝ xbar - (fun _ ↦ discrRHS m F xbar) = 0) :
    (∀ j : Fin M, xbar j / m.nodes j = discrRHS m F xbar) ∧
      discrRHS m F xbar = F (constL1 τ (discrRHS m F xbar)) := by
  let bbar : ℝ := discrRHS m F xbar
  let pbar : ℝ[X] := ∑ j : Fin M, Polynomial.C (xbar j) * (augBasis m j.succ).derivative
  have hpbar_deg : pbar.degree < (Finset.univ : Finset (Fin M)).card := by
    rw [Finset.card_univ, Fintype.card_fin, Nat.cast_withBot]
    refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (by simp)).mpr fun j _ ↦
      Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr <|
        ((Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_derivative_le
          (p := augBasis m j.succ)).trans (by rw [natDegree_augBasis]))).trans_lt
          (Nat.sub_lt m.pos Nat.zero_lt_one)))
  have hC_deg : (Polynomial.C bbar).degree < (Finset.univ : Finset (Fin M)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast m.pos)
  have heval : ∀ k ∈ (Finset.univ : Finset (Fin M)),
      pbar.eval (m.nodes k) = (Polynomial.C bbar).eval (m.nodes k) := fun k _ ↦ by
    have hdiff_k : diffOp m ℝ xbar k = bbar := sub_eq_zero.mp (congrFun hx k)
    rw [← hdiff_k, diffOp_apply]; simp [pbar, Polynomial.eval_finsetSum, mul_comm]
  have hpbar_eq : pbar = Polynomial.C bbar :=
    Polynomial.eq_of_degrees_lt_of_eval_index_eq
      Finset.univ m.injective.injOn hpbar_deg hC_deg heval
  let q : ℝ[X] := ∑ j : Fin M, Polynomial.C (xbar j) * augBasis m j.succ
  have hq_eq : q = Polynomial.C bbar * Polynomial.X := by
    have hqd : (q - Polynomial.C bbar * Polynomial.X).derivative = 0 := by
      rw [Polynomial.derivative_sub, show q.derivative = pbar by simp [q, pbar], hpbar_eq]; simp
    have hC := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hqd)
    have h0 : (q - Polynomial.C bbar * Polynomial.X).eval 0 = 0 := by
      simp [q, Polynomial.eval_finsetSum]
    rw [Polynomial.coeff_zero_eq_eval_zero, h0, map_zero] at hC; exact sub_eq_zero.mp hC
  have hx_eq : ∀ j : Fin M, xbar j = bbar * m.nodes j := fun j ↦ by
    simpa [q, Polynomial.eval_finsetSum] using congrArg (Polynomial.eval (m.nodes j)) hq_eq
  refine ⟨fun j ↦ by rw [hx_eq j, mul_div_cancel_right₀ _ (m.nodes_ne_zero j)], ?_⟩
  change F (evalPolyDerivative m ℝ xbar) = F (constL1 τ bbar)
  rw [show xbar = fun j ↦ bbar * m.nodes j from funext hx_eq,
    evalPolyDerivative_const_mul_nodes_real]

/-- One-to-one correspondence between equilibria of the renewal equation `b̄ = F(b̄)` and
equilibria of the pseudospectral ODE `D_M x̄ - F_M(x̄) 1 = 0`. -/
theorem equil_correspondence (m : CollocMesh M τ)
    (F : MeasureTheory.Lp ℝ 1 (volume.restrict (Set.Icc (-τ) 0)) → ℝ) :
    (∀ bbar : ℝ, bbar = F (constL1 τ bbar) →
      let xbar : Fin M → ℝ := fun j ↦ bbar * m.nodes j
      diffOp m ℝ xbar - (fun _ ↦ discrRHS m F xbar) = 0) ∧
    (∀ xbar : Fin M → ℝ, diffOp m ℝ xbar - (fun _ ↦ discrRHS m F xbar) = 0 →
      (∀ j : Fin M, xbar j / m.nodes j = discrRHS m F xbar) ∧
        discrRHS m F xbar = F (constL1 τ (discrRHS m F xbar))) :=
  ⟨fun _ hb ↦ equil_forward m F hb, fun _ hx ↦ equil_backward m F hx⟩

private theorem hasFDerivAt_discrRHS (m : CollocMesh M τ)
    {F : MeasureTheory.Lp ℝ 1 (volume.restrict (Set.Icc (-τ) 0)) → ℝ} {bbar : ℝ}
    (hF : DifferentiableAt ℝ F (constL1 τ bbar)) :
    HasFDerivAt (discrRHS m F) ((fderiv ℝ F (constL1 τ bbar)).comp (evalPolyDerivative m ℝ))
      (fun j ↦ bbar * m.nodes j) := by
  have hF' : HasFDerivAt F (fderiv ℝ F (constL1 τ bbar))
      (evalPolyDerivative m ℝ (fun j ↦ bbar * m.nodes j)) := by
    rw [evalPolyDerivative_const_mul_nodes_real]; exact hF.hasFDerivAt
  exact hF'.comp _ (evalPolyDerivative m ℝ).hasFDerivAt

/-- Differentiability of `discrRHS m F` at `x̄ = (b̄ θ_j)` when `F` is differentiable at `b̄`. -/
theorem differentiableAt_discrRHS (m : CollocMesh M τ)
    {F : MeasureTheory.Lp ℝ 1 (volume.restrict (Set.Icc (-τ) 0)) → ℝ} {bbar : ℝ}
    (hF : DifferentiableAt ℝ F (constL1 τ bbar)) :
    DifferentiableAt ℝ (discrRHS m F) (fun j ↦ bbar * m.nodes j) :=
  (hasFDerivAt_discrRHS m hF).differentiableAt

/-- Chain-rule formula for the Fréchet derivative of `discrRHS m F` at `x̄ = (b̄ θ_j)`. -/
theorem fderiv_discrRHS (m : CollocMesh M τ)
    {F : MeasureTheory.Lp ℝ 1 (volume.restrict (Set.Icc (-τ) 0)) → ℝ} {bbar : ℝ}
    (hF : DifferentiableAt ℝ F (constL1 τ bbar)) :
    fderiv ℝ (discrRHS m F) (fun j ↦ bbar * m.nodes j) =
      (fderiv ℝ F (constL1 τ bbar)).comp (evalPolyDerivative m ℝ) :=
  (hasFDerivAt_discrRHS m hF).fderiv

/-- Linearization around an equilibrium commutes with pseudospectral discretization:
differentiating `F_M` around `x̄ = (b̄ θ_j)` yields the discretization `(DF(b̄))_M` of the
linearized renewal operator. -/
theorem linearization_commutes_discretization (m : CollocMesh M τ)
    {F : MeasureTheory.Lp ℝ 1 (volume.restrict (Set.Icc (-τ) 0)) → ℝ} {bbar : ℝ}
    (hF : DifferentiableAt ℝ F (constL1 τ bbar)) (y : Fin M → ℝ) :
    fderiv ℝ (discrRHS m F) (fun j ↦ bbar * m.nodes j) y =
      discrRHS m (fderiv ℝ F (constL1 τ bbar)) y := by
  rw [fderiv_discrRHS m hF, ContinuousLinearMap.comp_apply, discrRHS_apply]

/-- Full ODE linearization identity: the Fréchet derivative of `x ↦ D_M x - F_M(x) 1` at
`x̄ = (b̄ θ_j)` equals `y ↦ D_M y - (DF(b̄))_M(y) 1`. -/
theorem fderiv_odeRHS_eq (m : CollocMesh M τ)
    {F : MeasureTheory.Lp ℝ 1 (volume.restrict (Set.Icc (-τ) 0)) → ℝ} {bbar : ℝ}
    (hF : DifferentiableAt ℝ F (constL1 τ bbar)) (y : Fin M → ℝ) :
    fderiv ℝ (fun x ↦ diffOp m ℝ x - (fun _ ↦ discrRHS m F x)) (fun j ↦ bbar * m.nodes j) y =
      diffOp m ℝ y - (fun _ ↦ discrRHS m (fderiv ℝ F (constL1 τ bbar)) y) := by
  have h1 : HasFDerivAt (fun x ↦ diffOp m ℝ x - (fun _ ↦ discrRHS m F x))
      (diffOp m ℝ - (ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ).comp
        ((fderiv ℝ F (constL1 τ bbar)).comp (evalPolyDerivative m ℝ)))
      (fun j ↦ bbar * m.nodes j) :=
    (diffOp m ℝ).hasFDerivAt.sub
      ((ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.comp _
        (hasFDerivAt_discrRHS m hF))
  rw [h1.fderiv]; ext k; simp

end EquilibriaAndLinearization

end Papers.arxiv_2012_05364
