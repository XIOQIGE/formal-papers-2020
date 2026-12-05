module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Motamed, "Hierarchical Low-Rank
   Approximation of Regularized Wasserstein Distance", arXiv:2004.12511 (v1),
   https://arxiv.org/abs/2004.12511. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_12511.Basic
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Data.Matrix.EntropicTransport
public import TauCeti.Data.Matrix.Scaling.Basic
public import TauCeti.Data.Matrix.Sinkhorn.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Optimal Transport, Entropy Regularization, and Sinkhorn Scaling

This module formalizes Section 2 of Mohammad Motamed, *Hierarchical Low-Rank Approximation of
Regularized Wasserstein Distance* (`arXiv:2004.12511v1`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2004_12511.kantorovichCost`: the Kantorovich optimal transport cost
  $T_C(f, g) = \inf_{P \in U(f, g)} \langle P, C \rangle$.
* `Papers.arxiv_2004_12511.kantorovichOptimalSet`: the optimal face
  $\{P \in U(f, g) : \langle P, C \rangle = T_C(f, g)\}$ of the transport polytope.
* `Papers.arxiv_2004_12511.wassersteinDist`: the $p$-Wasserstein distance
  $W_p(f, g) = (T_C(f, g))^{1/p}$.
* `Papers.arxiv_2004_12511.discreteEntropy`: the discrete matrix entropy
  $H(P) = -\sum_{i,j} P_{ij}(\log P_{ij} - 1)$.
* `Papers.arxiv_2004_12511.regObjective` and `Papers.arxiv_2004_12511.regOptimalCost`:
  the entropy-regularized objective $\langle P, C \rangle - \lambda^{-1} H(P)$ and its infimum
  $T_C^\lambda(f, g)$ over $U(f, g)$.
* `Papers.arxiv_2004_12511.regOptimalPlan`: the unique regularized optimal transport plan
  $P_\lambda \in U(f, g)$.
* `Papers.arxiv_2004_12511.maxEntropyOptimalPlan`: the unique maximum-entropy Kantorovich
  optimal transport plan $P^* = \mathrm{argmin}_{P \in U(f, g), \langle P, C \rangle = T_C(f, g)}
  (-H(P))$.
* `Papers.arxiv_2004_12511.sinkhornDivergence`: the $p$-Sinkhorn divergence
  $S_{p, \lambda}(f, g) = \langle P_\lambda, C \rangle^{1/p}$.
* `Papers.arxiv_2004_12511.sinkhornStoppingResidual`: the max-norm marginal residual
  $\max\{\|u \odot (Q v) - f\|_\infty, \|v \odot (Q^\top u) - g\|_\infty\}$.

## Main results

* `Papers.arxiv_2004_12511.exists_isMinOn_kantorovich`: attainment of the Kantorovich minimum
  on $U(f, g)$.
* `Papers.arxiv_2004_12511.wassersteinDist_self_eq_zero`: vanishing of $W_p(h, h)$ for any
  nonnegative zero-diagonal cost matrix and $p > 0$.
* `Papers.arxiv_2004_12511.regObjective_eq_relEntropy_gibbsKernel`: exact equivalence between
  the regularized objective and relative entropy against the Gibbs kernel $Q = \exp[-\lambda C]$.
* `Papers.arxiv_2004_12511.strictConvexOn_regObjective` and
  `Papers.arxiv_2004_12511.existsUnique_isMinOn_regObjective`: strict convexity on nonnegative
  matrices and existence and uniqueness of the regularized minimizer $P_\lambda$.
* `Papers.arxiv_2004_12511.wassersteinDist_le_sinkhornDivergence`: Proposition 1 of the paper,
  $W_p(f, g) \le S_{p, \lambda}(f, g)$.
* `Papers.arxiv_2004_12511.exists_pos_scaling_regOptimalPlan` and
  `Papers.arxiv_2004_12511.regOptimalPlan_eq_of_pos_scaling`: diagonal scaling characterization
  $P_\lambda = \mathrm{diag}(u) Q \mathrm{diag}(v)$, nonlinear scaling equations, and Lagrangian
  stationarity.
* `Papers.arxiv_2004_12511.sinkhornDivergence_eq_rpow_quadForm`: quadratic-form formula
  $S_{p, \lambda}(f, g) = (u^\top \hat{Q} v)^{1/p}$ with $\hat{Q} = Q \odot C$.
* `Papers.arxiv_2004_12511.tendsto_sinkhornPlan_regOptimalPlan`: convergence of Sinkhorn's
  algorithm to $P_\lambda$.
* `Papers.arxiv_2004_12511.tendsto_regOptimalPlan_atTop`,
  `Papers.arxiv_2004_12511.tendsto_regOptimalCost_atTop`,
  `Papers.arxiv_2004_12511.tendsto_sinkhornDivergence_atTop`, and
  `Papers.arxiv_2004_12511.tendsto_regOptimalPlan_nhdsGT_zero`: regularization limits
  $P_\lambda \to P^*$, $T_C^\lambda(f, g) \to T_C(f, g)$,
  $S_{p, \lambda}(f, g) \to W_p(f, g)$ as $\lambda \to \infty$, and
  $P_\lambda \to f g^\top$ as $\lambda \to 0^+$.

## Source correspondence

* Section 2.1 (`Fast_Sink.tex`): transport polytope, Kantorovich cost (Eq. (1)), and Wasserstein
  distance (Eq. (3)).
* Section 2.2 (`Fast_Sink.tex`): discrete entropy (Eq. (5)), regularized problem (Eq. (4)),
  regularization limits ($\lambda \to \infty$ and $\lambda \to 0^+$), Sinkhorn divergence
  (Eq. (6)), Proposition 1 (Eq. (7)), diagonal scaling (Eqs. (8)–(9)), nonlinear scaling system
  (Eqs. (10)–(11)), Sinkhorn iteration (Eq. (12)), stopping criterion (Eq. (13)), and weighted
  Gibbs quadratic form (Eq. (14)).

## Formalization notes

Strictly positive marginals (`∀ i, 0 < f i`, `∀ j, 0 < g j`) are required for the positive
diagonal scaling characterization (Eqs. (8)–(11)) and Sinkhorn iteration convergence
(Eqs. (12)–(13)), as verified by `pos_marginals_of_pos_scaling` and
`not_exists_pos_scaling_boundary_simplex`. See `README.md` (`## Formalization Notes`).
-/

public section

open Filter Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2004_12511

section KantorovichAndWasserstein

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The transport polytope $U(f, g)$ consists precisely of the entrywise nonnegative matrices $P$
satisfying $P \mathbf{1} = f$ and $P^\top \mathbf{1} = g$. -/
theorem mem_transportPolytope_iff_mulVec {P : Matrix ι κ ℝ} {f : ι → ℝ} {g : κ → ℝ} :
    P ∈ Matrix.transportPolytope f g ↔
      (∀ i j, 0 ≤ P i j) ∧ P *ᵥ (fun _ ↦ (1 : ℝ)) = f ∧ Pᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = g := by
  rw [Matrix.mem_transportPolytope, Matrix.hasMarginals_def]
  constructor
  · rintro ⟨hP, hrow, hcol⟩
    refine ⟨hP, funext fun i ↦ ?_, funext fun j ↦ ?_⟩
    · simp [Matrix.mulVec, dotProduct, hrow i]
    · simp [Matrix.mulVec, dotProduct, hcol j]
  · rintro ⟨hP, hrow, hcol⟩
    refine ⟨hP, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi := congrFun hrow i
      simpa [Matrix.mulVec, dotProduct] using hi
    · have hj := congrFun hcol j
      simpa [Matrix.mulVec, dotProduct] using hj

/-- The outer product $f g^\top$ lies in the transport polytope $U(f, g)$ whenever $f$ and $g$ are
probability vectors. -/
theorem vecMulVec_mem_transportPolytope {f : ι → ℝ} {g : κ → ℝ}
    (hf : f ∈ probSimplex ι) (hg : g ∈ probSimplex κ) :
    Matrix.vecMulVec f g ∈ Matrix.transportPolytope f g := by
  rw [mem_probSimplex] at hf hg
  rw [Matrix.mem_transportPolytope, Matrix.hasMarginals_def]
  refine ⟨fun i j ↦ mul_nonneg (hf.1 i) (hg.1 j), fun i ↦ ?_, fun j ↦ ?_⟩
  · simp [Matrix.vecMulVec_apply, ← Finset.mul_sum, hg.2]
  · simp [Matrix.vecMulVec_apply, ← Finset.sum_mul, hf.2]

/-- The transport polytope $U(f, g)$ is nonempty for probability vectors $f$ and $g$. -/
theorem transportPolytope_nonempty {f : ι → ℝ} {g : κ → ℝ}
    (hf : f ∈ probSimplex ι) (hg : g ∈ probSimplex κ) :
    (Matrix.transportPolytope f g).Nonempty :=
  ⟨Matrix.vecMulVec f g, vecMulVec_mem_transportPolytope hf hg⟩

/-- The transport polytope $U(f, g)$ is compact. -/
theorem isCompact_transportPolytope (f : ι → ℝ) (g : κ → ℝ) :
    IsCompact (Matrix.transportPolytope f g) := by
  have h : Matrix.transportPolytope f g =
      {P : Matrix ι κ ℝ | (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P f g} := by
    ext P
    exact Matrix.mem_transportPolytope
  rw [h]
  exact Matrix.isCompact_setOf_nonneg_hasMarginals f g

/-- The transport polytope $U(f, g)$ is convex. -/
theorem convex_transportPolytope (f : ι → ℝ) (g : κ → ℝ) :
    Convex ℝ (Matrix.transportPolytope f g) := by
  have h : Matrix.transportPolytope f g =
      {P : Matrix ι κ ℝ | (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P f g} := by
    ext P
    exact Matrix.mem_transportPolytope
  rw [h]
  exact Matrix.convex_setOf_nonneg_hasMarginals f g

/-- The Kantorovich optimal transport cost
$T_C(f, g) = \inf_{P \in U(f, g)} \langle P, C \rangle$. -/
noncomputable def kantorovichCost (C : Matrix ι κ ℝ) (f : ι → ℝ) (g : κ → ℝ) : ℝ :=
  sInf ((fun P ↦ ⟪P, C⟫_ℝ) '' Matrix.transportPolytope f g)

/-- Definitional unfolding of `kantorovichCost`. -/
theorem kantorovichCost_def (C : Matrix ι κ ℝ) (f : ι → ℝ) (g : κ → ℝ) :
    kantorovichCost C f g = sInf ((fun P ↦ ⟪P, C⟫_ℝ) '' Matrix.transportPolytope f g) := by
  rfl

/-- Continuity of the linear transport cost functional $P \mapsto \langle P, C \rangle$. -/
private theorem continuous_inner_cost (C : Matrix ι κ ℝ) :
    Continuous (fun P : Matrix ι κ ℝ ↦ ⟪P, C⟫_ℝ) := by
  have h : (fun P : Matrix ι κ ℝ ↦ ⟪P, C⟫_ℝ) = fun P ↦ ∑ i, ∑ j, P i j * C i j := by
    ext P
    exact Matrix.frobenius_real_inner_eq_sum_mul P C
  rw [h]
  fun_prop

/-- Attainment of the Kantorovich minimum on the transport polytope $U(f, g)$ for probability
vectors $f$ and $g$. -/
theorem exists_isMinOn_kantorovich (C : Matrix ι κ ℝ) {f : ι → ℝ} {g : κ → ℝ}
    (hf : f ∈ probSimplex ι) (hg : g ∈ probSimplex κ) :
    ∃ P ∈ Matrix.transportPolytope f g,
      IsMinOn (fun Q ↦ ⟪Q, C⟫_ℝ) (Matrix.transportPolytope f g) P := by
  exact (isCompact_transportPolytope f g).exists_isMinOn
    (transportPolytope_nonempty hf hg) (continuous_inner_cost C).continuousOn

/-- Any minimizing plan $P \in U(f, g)$ realizes the Kantorovich cost $T_C(f, g)$. -/
theorem kantorovichCost_eq_of_isMinOn {C : Matrix ι κ ℝ} {f : ι → ℝ} {g : κ → ℝ}
    {P : Matrix ι κ ℝ} (hP : P ∈ Matrix.transportPolytope f g)
    (hmin : IsMinOn (fun Q ↦ ⟪Q, C⟫_ℝ) (Matrix.transportPolytope f g) P) :
    kantorovichCost C f g = ⟪P, C⟫_ℝ := by
  rw [kantorovichCost_def]
  exact IsLeast.csInf_eq ⟨⟨P, hP, rfl⟩, by
    rintro _ ⟨Q, hQ, rfl⟩
    exact isMinOn_iff.1 hmin Q hQ⟩

/-- The Kantorovich optimal cost is bounded above by the cost $\langle P, C \rangle$ of any
admissible transport plan $P \in U(f, g)$. -/
theorem kantorovichCost_le {C : Matrix ι κ ℝ} {f : ι → ℝ} {g : κ → ℝ}
    {P : Matrix ι κ ℝ} (hP : P ∈ Matrix.transportPolytope f g) :
    kantorovichCost C f g ≤ ⟪P, C⟫_ℝ := by
  obtain ⟨P₀, hP₀, hmin⟩ := (isCompact_transportPolytope f g).exists_isMinOn
    ⟨P, hP⟩ (continuous_inner_cost C).continuousOn
  rw [kantorovichCost_eq_of_isMinOn hP₀ hmin]
  exact isMinOn_iff.1 hmin P hP

/-- For a nonnegative cost matrix $C$ and probability vectors $f, g$, the Frobenius cost of any
admissible transport plan is nonnegative. -/
theorem inner_nonneg_of_mem_transportPolytope {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {f : ι → ℝ} {g : κ → ℝ} {P : Matrix ι κ ℝ} (hP : P ∈ Matrix.transportPolytope f g) :
    0 ≤ ⟪P, C⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  rw [Matrix.mem_transportPolytope] at hP
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hP.1 i j) (hC i j)

/-- For a nonnegative cost matrix $C$, the Kantorovich optimal cost $T_C(f, g)$ is nonnegative. -/
theorem kantorovichCost_nonneg {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    (f : ι → ℝ) (g : κ → ℝ) :
    0 ≤ kantorovichCost C f g := by
  rw [kantorovichCost_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨P, hP, rfl⟩
  exact inner_nonneg_of_mem_transportPolytope hC hP

/-- The Wasserstein distance of order $p$, defined as $W_p(f, g) = (T_C(f, g))^{1/p}$. -/
noncomputable def wassersteinDist (C : Matrix ι κ ℝ) (p : ℝ) (f : ι → ℝ) (g : κ → ℝ) : ℝ :=
  (kantorovichCost C f g) ^ (1 / p)

/-- Definitional unfolding of `wassersteinDist`. -/
theorem wassersteinDist_def (C : Matrix ι κ ℝ) (p : ℝ) (f : ι → ℝ) (g : κ → ℝ) :
    wassersteinDist C p f g = (kantorovichCost C f g) ^ (1 / p) := by
  rfl

/-- The Wasserstein distance is nonnegative whenever the cost matrix is nonnegative. -/
theorem wassersteinDist_nonneg {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j) (p : ℝ)
    (f : ι → ℝ) (g : κ → ℝ) :
    0 ≤ wassersteinDist C p f g := by
  rw [wassersteinDist_def]
  exact Real.rpow_nonneg (kantorovichCost_nonneg hC f g) _

/-- The $p$-Wasserstein distance from a probability vector to itself vanishes for any nonnegative
cost matrix with zero diagonal and any $p > 0$. -/
theorem wassersteinDist_self_eq_zero {C : Matrix ι ι ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hdiag : ∀ i, C i i = 0) {p : ℝ} (hp : 0 < p)
    {h : ι → ℝ} (hh : h ∈ probSimplex ι) :
    wassersteinDist C p h h = 0 := by
  classical
  have hmem : Matrix.diagonal h ∈ Matrix.transportPolytope h h := by
    rw [Matrix.mem_transportPolytope, Matrix.hasMarginals_def]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · by_cases hij : i = j
      · subst hij; simp [(mem_probSimplex.mp hh).1 i]
      · simp [hij]
    · simp [Matrix.diagonal_apply]
    · simp [Matrix.diagonal_apply]
  have hinner : ⟪Matrix.diagonal h, C⟫_ℝ = 0 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      rw [hdiag i, mul_zero]
    · rw [Matrix.diagonal_apply_ne _ hij, zero_mul]
  have hcost : kantorovichCost C h h = 0 :=
    le_antisymm (hinner ▸ kantorovichCost_le hmem) (kantorovichCost_nonneg hC h h)
  rw [wassersteinDist_def, hcost, Real.zero_rpow (one_div_pos.mpr hp).ne']

/-- For any metric cost matrix $C \in \mathcal{M}^{\iota \times \iota}$, the $p$-Wasserstein
self-distance $W_p(f, f)$ vanishes for every probability vector $f \in \Sigma_\iota$ and
$p > 0$. -/
theorem wassersteinDist_self_eq_zero_of_mem_metricMatrixCone {C : Matrix ι ι ℝ}
    (hC : C ∈ metricMatrixCone ι) {p : ℝ} (hp : 0 < p) {f : ι → ℝ} (hf : f ∈ probSimplex ι) :
    wassersteinDist C p f f = 0 :=
  wassersteinDist_self_eq_zero (mem_metricMatrixCone.mp hC).1 (metricMatrixCone_diag_eq_zero hC)
    hp hf

end KantorovichAndWasserstein

section MetricSpaceCosts

/-- Any distance matrix $C_{ij} = d(x_i, x_j)$ generated by an injective family of points in a
metric space belongs to the metric matrix cone $\mathcal{M}^{\iota \times \iota}$. -/
theorem distMatrix_mem_metricMatrixCone {ι X : Type*} [MetricSpace X] {x : ι → X}
    (hx : Function.Injective x) :
    Matrix.of (fun i j ↦ dist (x i) (x j)) ∈ metricMatrixCone ι := by
  rw [mem_metricMatrixCone]
  refine ⟨fun i j ↦ dist_nonneg, fun i j ↦ ?_, fun i j k ↦ dist_triangle (x i) (x k) (x j)⟩
  simp only [Matrix.of_apply, dist_eq_zero]
  exact ⟨fun h ↦ hx h, fun h ↦ congrArg x h⟩

/-- Every $p$-th power distance cost matrix $C_{ij} = d(x_i, y_j)^p$ is entrywise nonnegative. -/
theorem rpow_distMatrix_nonneg {ι κ X : Type*} [PseudoMetricSpace X] (x : ι → X) (y : κ → X)
    (p : ℝ) :
    ∀ i j, 0 ≤ (Matrix.of fun a b ↦ dist (x a) (y b) ^ p) i j := by
  intro i j
  simp only [Matrix.of_apply]
  exact Real.rpow_nonneg dist_nonneg p

end MetricSpaceCosts

section EntropicRegularization

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The discrete entropy of a transport matrix $P$,
$H(P) = -\sum_{i,j} P_{ij} (\log P_{ij} - 1)$. -/
noncomputable def discreteEntropy (P : Matrix ι κ ℝ) : ℝ :=
  - ∑ i, ∑ j, P i j * (Real.log (P i j) - 1)

/-- Definitional unfolding of `discreteEntropy`. -/
theorem discreteEntropy_def (P : Matrix ι κ ℝ) :
    discreteEntropy P = - ∑ i, ∑ j, P i j * (Real.log (P i j) - 1) := by
  rfl

/-- The entropy-regularized optimal transport objective
$\langle P, C \rangle - \lambda^{-1} H(P)$. -/
noncomputable def regObjective (C : Matrix ι κ ℝ) (lam : ℝ) (P : Matrix ι κ ℝ) : ℝ :=
  ⟪P, C⟫_ℝ - (1 / lam) * discreteEntropy P

/-- Definitional unfolding of `regObjective`. -/
theorem regObjective_def (C : Matrix ι κ ℝ) (lam : ℝ) (P : Matrix ι κ ℝ) :
    regObjective C lam P = ⟪P, C⟫_ℝ - (1 / lam) * discreteEntropy P := by
  rfl

/-- The optimal value $T_C^\lambda(f, g)$ of the entropy-regularized optimal transport problem. -/
noncomputable def regOptimalCost (C : Matrix ι κ ℝ) (lam : ℝ) (f : ι → ℝ) (g : κ → ℝ) : ℝ :=
  sInf (regObjective C lam '' Matrix.transportPolytope f g)

/-- Definitional unfolding of `regOptimalCost`. -/
theorem regOptimalCost_def (C : Matrix ι κ ℝ) (lam : ℝ) (f : ι → ℝ) (g : κ → ℝ) :
    regOptimalCost C lam f g = sInf (regObjective C lam '' Matrix.transportPolytope f g) := by
  rfl

/-- Entrywise expansion of `regObjective` in terms of $P_{ij} C_{ij}$ and $P_{ij} \log P_{ij}$. -/
theorem regObjective_eq_sum (C : Matrix ι κ ℝ) (lam : ℝ) (P : Matrix ι κ ℝ) :
    regObjective C lam P =
      ∑ i, ∑ j, (P i j * C i j + lam⁻¹ * (P i j * Real.log (P i j) - P i j)) := by
  rw [regObjective_def, Matrix.frobenius_real_inner_eq_sum_mul, discreteEntropy_def]
  simp only [one_div, mul_neg, sub_neg_eq_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Bridge between the paper's entropy-regularized objective and `Matrix.relEntropy` against the
Gibbs kernel $Q = \exp[-\lambda C]$: for $\lambda \neq 0$ and any $P \in U(f, g)$ with
$\sum_i f_i = 1$,
$$\langle P, C \rangle - \frac{1}{\lambda} H(P) =
  \frac{1}{\lambda} \mathrm{KL}(P \| Q) - \frac{1}{\lambda}.$$ -/
theorem regObjective_eq_relEntropy_gibbsKernel {C : Matrix ι κ ℝ} {lam : ℝ} (hlam : lam ≠ 0)
    {f : ι → ℝ} {g : κ → ℝ} (hf : ∑ i, f i = 1) {P : Matrix ι κ ℝ}
    (hP : P ∈ Matrix.transportPolytope f g) :
    regObjective C lam P = lam⁻¹ * Matrix.relEntropy P (gibbsKernel C lam) - lam⁻¹ := by
  rw [Matrix.mem_transportPolytope] at hP
  have hmass : ∑ i, ∑ j, P i j = 1 := by
    rw [hP.2.sum_sum_eq, hf]
  rw [regObjective_eq_sum, Matrix.relEntropy_def]
  have hlog : ∀ i j, Real.log (gibbsKernel C lam i j) = -(lam * C i j) := fun i j ↦ by
    rw [gibbsKernel_apply, Real.log_exp]
  simp_rw [hlog]
  rw [Finset.mul_sum]
  have h1 : ∑ i, ∑ j, (P i j * C i j + lam⁻¹ * (P i j * Real.log (P i j) - P i j)) =
      (∑ i, ∑ j, lam⁻¹ * (P i j * Real.log (P i j) - P i j * -(lam * C i j))) -
        lam⁻¹ * (∑ i, ∑ j, P i j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hlam]
    ring
  rw [h1, hmass, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]

/-- Continuity of the entropy-regularized objective $P \mapsto \langle P, C \rangle - \lambda^{-1}
H(P)$. -/
theorem continuous_regObjective (C : Matrix ι κ ℝ) (lam : ℝ) :
    Continuous (regObjective C lam) := by
  have h : regObjective C lam =
      fun P ↦ ∑ i, ∑ j, (P i j * C i j + lam⁻¹ * (P i j * Real.log (P i j) - P i j)) := by
    ext P
    exact regObjective_eq_sum C lam P
  rw [h]
  fun_prop

/-- For $\lambda > 0$, the regularized objective is strictly convex on the cone of entrywise
nonnegative matrices. -/
theorem strictConvexOn_regObjective (C : Matrix ι κ ℝ) {lam : ℝ} (hlam : 0 < lam) :
    StrictConvexOn ℝ {P : Matrix ι κ ℝ | ∀ i j, 0 ≤ P i j} (regObjective C lam) := by
  refine ⟨?_, ?_⟩
  · intro P hP Q hQ a b ha hb hab i j
    exact add_nonneg (mul_nonneg ha (hP i j)) (mul_nonneg hb (hQ i j))
  · intro P hP Q hQ hPQ a b ha hb hab
    have hdiff : ∃ i j, P i j ≠ Q i j := by
      by_contra h
      push Not at h
      exact hPQ (Matrix.ext h)
    obtain ⟨i₀, j₀, hne⟩ := hdiff
    have hsc := Real.strictConvexOn_mul_log
    have hconv := hsc.convexOn
    have hterm_le : ∀ i j,
        ((a • P + b • Q) i j * C i j +
          lam⁻¹ * ((a • P + b • Q) i j * Real.log ((a • P + b • Q) i j) -
            (a • P + b • Q) i j)) ≤
        a * (P i j * C i j + lam⁻¹ * (P i j * Real.log (P i j) - P i j)) +
          b * (Q i j * C i j + lam⁻¹ * (Q i j * Real.log (Q i j) - Q i j)) := by
      intro i j
      have hml := hconv.2 (hP i j) (hQ i j) ha.le hb.le hab
      simp only [smul_eq_mul] at hml
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hinv : 0 < lam⁻¹ := inv_pos.mpr hlam
      have hmul : lam⁻¹ * ((a * P i j + b * Q i j) * Real.log (a * P i j + b * Q i j)) ≤
          lam⁻¹ * (a * (P i j * Real.log (P i j)) + b * (Q i j * Real.log (Q i j))) :=
        mul_le_mul_of_nonneg_left hml hinv.le
      linarith
    have hterm_lt :
        ((a • P + b • Q) i₀ j₀ * C i₀ j₀ +
          lam⁻¹ * ((a • P + b • Q) i₀ j₀ * Real.log ((a • P + b • Q) i₀ j₀) -
            (a • P + b • Q) i₀ j₀)) <
        a * (P i₀ j₀ * C i₀ j₀ + lam⁻¹ * (P i₀ j₀ * Real.log (P i₀ j₀) - P i₀ j₀)) +
          b * (Q i₀ j₀ * C i₀ j₀ + lam⁻¹ * (Q i₀ j₀ * Real.log (Q i₀ j₀) - Q i₀ j₀)) := by
      have hml := hsc.2 (hP i₀ j₀) (hQ i₀ j₀) hne ha hb hab
      simp only [smul_eq_mul] at hml
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hinv : 0 < lam⁻¹ := inv_pos.mpr hlam
      have hmul : lam⁻¹ * ((a * P i₀ j₀ + b * Q i₀ j₀) * Real.log (a * P i₀ j₀ + b * Q i₀ j₀)) <
          lam⁻¹ * (a * (P i₀ j₀ * Real.log (P i₀ j₀)) + b * (Q i₀ j₀ * Real.log (Q i₀ j₀))) :=
        mul_lt_mul_of_pos_left hml hinv
      linarith
    rw [regObjective_eq_sum, regObjective_eq_sum, regObjective_eq_sum]
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_le i j) ?_
    refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
    exact Finset.sum_lt_sum (fun j _ ↦ hterm_le i₀ j) ⟨j₀, Finset.mem_univ j₀, hterm_lt⟩

/-- Existence and uniqueness of the minimizer $P_\lambda \in U(f, g)$ of the entropy-regularized
optimal transport problem for $\lambda > 0$ and probability vectors $f, g$. -/
theorem existsUnique_isMinOn_regObjective (C : Matrix ι κ ℝ) {lam : ℝ} (hlam : 0 < lam)
    {f : ι → ℝ} {g : κ → ℝ} (hf : f ∈ probSimplex ι) (hg : g ∈ probSimplex κ) :
    ∃! P, P ∈ Matrix.transportPolytope f g ∧
      IsMinOn (regObjective C lam) (Matrix.transportPolytope f g) P := by
  obtain ⟨P, hP, hmin⟩ := (isCompact_transportPolytope f g).exists_isMinOn
    (transportPolytope_nonempty hf hg) (continuous_regObjective C lam).continuousOn
  refine ⟨P, ⟨hP, hmin⟩, ?_⟩
  rintro Q ⟨hQ, hQmin⟩
  by_contra hne
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_add : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hmid_mem : (1 / 2 : ℝ) • Q + (1 / 2 : ℝ) • P ∈ Matrix.transportPolytope f g :=
    convex_transportPolytope f g hQ hP hhalf_pos.le hhalf_pos.le hhalf_add
  have hsc := strictConvexOn_regObjective C hlam
  have hlt := hsc.2 (Matrix.mem_transportPolytope.1 hQ).1 (Matrix.mem_transportPolytope.1 hP).1
    hne hhalf_pos hhalf_pos hhalf_add
  simp only [smul_eq_mul] at hlt
  have hleP : regObjective C lam P ≤ regObjective C lam ((1 / 2 : ℝ) • Q + (1 / 2 : ℝ) • P) :=
    isMinOn_iff.1 hmin _ hmid_mem
  have hPQ_eq : regObjective C lam Q = regObjective C lam P :=
    le_antisymm (isMinOn_iff.1 hQmin P hP) (isMinOn_iff.1 hmin Q hQ)
  linarith

/-- The unique entropy-regularized optimal transport plan $P_\lambda \in U(f, g)$ when
$\lambda > 0$ and $f, g$ are probability vectors (and $0$ outside that domain). -/
noncomputable def regOptimalPlan (C : Matrix ι κ ℝ) (lam : ℝ) (f : ι → ℝ) (g : κ → ℝ) :
    Matrix ι κ ℝ := by
  classical
  exact if h : 0 < lam ∧ f ∈ probSimplex ι ∧ g ∈ probSimplex κ then
    (existsUnique_isMinOn_regObjective C h.1 h.2.1 h.2.2).choose
  else 0

/-- The regularized optimal plan $P_\lambda$ belongs to the transport polytope $U(f, g)$. -/
theorem regOptimalPlan_mem (C : Matrix ι κ ℝ) {lam : ℝ} (hlam : 0 < lam)
    {f : ι → ℝ} {g : κ → ℝ} (hf : f ∈ probSimplex ι) (hg : g ∈ probSimplex κ) :
    regOptimalPlan C lam f g ∈ Matrix.transportPolytope f g := by
  rw [regOptimalPlan]
  split_ifs with h
  · exact (existsUnique_isMinOn_regObjective C h.1 h.2.1 h.2.2).choose_spec.1.1
  · exact absurd ⟨hlam, hf, hg⟩ h

/-- The regularized optimal plan $P_\lambda$ minimizes `regObjective C lam` on $U(f, g)$. -/
theorem regOptimalPlan_isMinOn (C : Matrix ι κ ℝ) {lam : ℝ} (hlam : 0 < lam)
    {f : ι → ℝ} {g : κ → ℝ} (hf : f ∈ probSimplex ι) (hg : g ∈ probSimplex κ) :
    IsMinOn (regObjective C lam) (Matrix.transportPolytope f g) (regOptimalPlan C lam f g) := by
  rw [regOptimalPlan]
  split_ifs with h
  · exact (existsUnique_isMinOn_regObjective C h.1 h.2.1 h.2.2).choose_spec.1.2
  · exact absurd ⟨hlam, hf, hg⟩ h

/-- Uniqueness characterization: any minimizer of `regObjective C lam` on $U(f, g)$ equals
`regOptimalPlan C lam f g`. -/
theorem eq_regOptimalPlan_of_isMinOn {C : Matrix ι κ ℝ} {lam : ℝ} (hlam : 0 < lam)
    {f : ι → ℝ} {g : κ → ℝ} (hf : f ∈ probSimplex ι) (hg : g ∈ probSimplex κ)
    {P : Matrix ι κ ℝ} (hP : P ∈ Matrix.transportPolytope f g)
    (hmin : IsMinOn (regObjective C lam) (Matrix.transportPolytope f g) P) :
    P = regOptimalPlan C lam f g := by
  rw [regOptimalPlan]
  split_ifs with h
  · exact (existsUnique_isMinOn_regObjective C h.1 h.2.1 h.2.2).choose_spec.2 P ⟨hP, hmin⟩
  · exact absurd ⟨hlam, hf, hg⟩ h

/-- The regularized optimal cost equals the objective evaluated at `regOptimalPlan C lam f g`. -/
theorem regOptimalCost_eq_regObjective_regOptimalPlan (C : Matrix ι κ ℝ) {lam : ℝ} (hlam : 0 < lam)
    {f : ι → ℝ} {g : κ → ℝ} (hf : f ∈ probSimplex ι) (hg : g ∈ probSimplex κ) :
    regOptimalCost C lam f g = regObjective C lam (regOptimalPlan C lam f g) := by
  rw [regOptimalCost_def]
  refine IsLeast.csInf_eq ⟨⟨regOptimalPlan C lam f g, regOptimalPlan_mem C hlam hf hg, rfl⟩, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact isMinOn_iff.1 (regOptimalPlan_isMinOn C hlam hf hg) Q hQ

/-- The Sinkhorn divergence of order $p$,
$S_{p, \lambda}(f, g) = \langle P_\lambda, C \rangle^{1/p}$. -/
noncomputable def sinkhornDivergence (C : Matrix ι κ ℝ) (p lam : ℝ) (f : ι → ℝ) (g : κ → ℝ) : ℝ :=
  ⟪regOptimalPlan C lam f g, C⟫_ℝ ^ (1 / p)

/-- Definitional unfolding of `sinkhornDivergence`. -/
theorem sinkhornDivergence_def (C : Matrix ι κ ℝ) (p lam : ℝ) (f : ι → ℝ) (g : κ → ℝ) :
    sinkhornDivergence C p lam f g = ⟪regOptimalPlan C lam f g, C⟫_ℝ ^ (1 / p) := by
  rfl

/-- Nonnegativity of the Sinkhorn divergence for a nonnegative cost matrix. -/
theorem sinkhornDivergence_nonneg {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j) (p lam : ℝ)
    (f : ι → ℝ) (g : κ → ℝ) :
    0 ≤ sinkhornDivergence C p lam f g := by
  rw [sinkhornDivergence_def]
  refine Real.rpow_nonneg ?_ _
  by_cases h : 0 < lam ∧ f ∈ probSimplex ι ∧ g ∈ probSimplex κ
  · exact inner_nonneg_of_mem_transportPolytope hC (regOptimalPlan_mem C h.1 h.2.1 h.2.2)
  · have hzero : regOptimalPlan C lam f g = 0 := by
      rw [regOptimalPlan]
      split_ifs
      rfl
    rw [hzero, inner_zero_left]

/-- The Sinkhorn divergence is an upper bound for the Wasserstein distance,
$W_p(f, g) \le S_{p, \lambda}(f, g)$. -/
theorem wassersteinDist_le_sinkhornDivergence {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) {f : ι → ℝ} {g : κ → ℝ}
    (hf : f ∈ probSimplex ι) (hg : g ∈ probSimplex κ) :
    wassersteinDist C p f g ≤ sinkhornDivergence C p lam f g := by
  rw [wassersteinDist_def, sinkhornDivergence_def]
  have hmem := regOptimalPlan_mem C hlam hf hg
  have hle : kantorovichCost C f g ≤ ⟪regOptimalPlan C lam f g, C⟫_ℝ :=
    kantorovichCost_le hmem
  have hnonneg : 0 ≤ kantorovichCost C f g := kantorovichCost_nonneg hC f g
  have hpow : 0 ≤ 1 / p := by positivity
  exact Real.rpow_le_rpow hnonneg hle hpow

end EntropicRegularization

section SinkhornScaling

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Diagonal scaling $P_{ij} = u_i Q_{ij} v_j$ is equivalent to the matrix factorization
$P = \mathrm{diag}(u) \, Q \, \mathrm{diag}(v)$. -/
theorem isDiagonalScaling_iff_diagonal_mul_mul_diagonal [DecidableEq ι] [DecidableEq κ]
    {P Q : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ} :
    Matrix.IsDiagonalScaling P Q u v ↔ P = Matrix.diagonal u * Q * Matrix.diagonal v := by
  rw [Matrix.isDiagonalScaling_def]
  constructor
  · intro h
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, h i j]
  · intro h i j
    rw [h, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- The marginal constraints on $\mathrm{diag}(u) Q \mathrm{diag}(v)$ are equivalent to the
nonlinear Hadamard scaling equations $u \odot (Q v) = f$ and $v \odot (Q^\top u) = g$. -/
theorem hasMarginals_diagonal_mul_iff_hadamard [DecidableEq ι] [DecidableEq κ]
    {Q : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ} {f : ι → ℝ} {g : κ → ℝ} :
    Matrix.HasMarginals (Matrix.diagonal u * Q * Matrix.diagonal v) f g ↔
      (fun i ↦ u i * (Q *ᵥ v) i) = f ∧ (fun j ↦ v j * (Qᵀ *ᵥ u) j) = g := by
  rw [Matrix.hasMarginals_def]
  constructor
  · rintro ⟨hrow, hcol⟩
    refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
    · have hi := hrow i
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hi
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      simpa [mul_assoc] using hi
    · have hj := hcol j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hj
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
      calc ∑ i, v j * (Q i j * u i) = ∑ i, u i * Q i j * v j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
        _ = g j := hj
  · rintro ⟨hrow, hcol⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi := congrFun hrow i
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum] at hi
      simpa [mul_assoc] using hi
    · have hj := congrFun hcol j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum] at hj
      calc ∑ i, u i * Q i j * v j = ∑ i, v j * (Q i j * u i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
        _ = g j := hj

/-- Equivalence between the matrix-vector marginal equations
$\mathrm{diag}(u) Q \mathrm{diag}(v) \mathbf{1} = f$,
$\mathrm{diag}(v) Q^\top \mathrm{diag}(u) \mathbf{1} = g$, and `Matrix.HasMarginals`. -/
theorem hasMarginals_diagonal_mul_iff_mulVec [DecidableEq ι] [DecidableEq κ]
    {Q : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ} {f : ι → ℝ} {g : κ → ℝ} :
    Matrix.HasMarginals (Matrix.diagonal u * Q * Matrix.diagonal v) f g ↔
      (Matrix.diagonal u * Q * Matrix.diagonal v) *ᵥ (fun _ ↦ (1 : ℝ)) = f ∧
      (Matrix.diagonal v * Qᵀ * Matrix.diagonal u) *ᵥ (fun _ ↦ (1 : ℝ)) = g := by
  have htr : (Matrix.diagonal u * Q * Matrix.diagonal v)ᵀ =
      Matrix.diagonal v * Qᵀ * Matrix.diagonal u := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [Matrix.hasMarginals_def]
  constructor
  · rintro ⟨hrow, hcol⟩
    refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
    · simp only [Matrix.mulVec, dotProduct, mul_one, hrow i]
    · rw [← htr]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one, hcol j]
  · rintro ⟨hrow, hcol⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi := congrFun hrow i
      simpa only [Matrix.mulVec, dotProduct, mul_one] using hi
    · rw [← htr] at hcol
      have hj := congrFun hcol j
      simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one] using hj

/-- Existence of positive Sinkhorn scaling vectors $(u, v)$ for the regularized optimal plan
$P_\lambda$ when $f, g$ are strictly positive probability vectors, satisfying the diagonal
factorization $P_\lambda = \mathrm{diag}(u) Q \mathrm{diag}(v)$, the nonlinear Hadamard scaling
equations $u \odot (Q v) = f$ and $v \odot (Q^\top u) = g$, and the Lagrangian stationarity
condition $C_{ij} + \lambda^{-1} \log (P_\lambda)_{ij} - \hat{f}_i - \hat{g}_j = 0$ with
$\hat{f}_i = \lambda^{-1} \log u_i$ and $\hat{g}_j = \lambda^{-1} \log v_j$. -/
theorem exists_pos_scaling_regOptimalPlan [DecidableEq ι] [DecidableEq κ]
    (C : Matrix ι κ ℝ) {lam : ℝ} (hlam : 0 < lam)
    {f : ι → ℝ} {g : κ → ℝ} (hf : f ∈ probSimplex ι) (hg : g ∈ probSimplex κ)
    (hfpos : ∀ i, 0 < f i) (hgpos : ∀ j, 0 < g j) :
    ∃ (u : ι → ℝ) (v : κ → ℝ),
      (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
      regOptimalPlan C lam f g =
        Matrix.diagonal u * gibbsKernel C lam * Matrix.diagonal v ∧
      (fun i ↦ u i * (gibbsKernel C lam *ᵥ v) i) = f ∧
      (fun j ↦ v j * ((gibbsKernel C lam)ᵀ *ᵥ u) j) = g ∧
      ∀ i j, C i j + lam⁻¹ * Real.log (regOptimalPlan C lam f g i j) -
        lam⁻¹ * Real.log (u i) - lam⁻¹ * Real.log (v j) = 0 := by
  have hPmem := regOptimalPlan_mem C hlam hf hg
  have hPmin := regOptimalPlan_isMinOn C hlam hf hg
  have hP0 : ∀ i j, 0 ≤ regOptimalPlan C lam f g i j := (Matrix.mem_transportPolytope.1 hPmem).1
  have hPm : Matrix.HasMarginals (regOptimalPlan C lam f g) f g :=
    (Matrix.mem_transportPolytope.1 hPmem).2
  have hrelmin : ∀ R : Matrix ι κ ℝ, (∀ i j, 0 ≤ R i j) → Matrix.HasMarginals R f g →
      Matrix.relEntropy (regOptimalPlan C lam f g) (gibbsKernel C lam) ≤
        Matrix.relEntropy R (gibbsKernel C lam) := by
    intro R hR0 hRm
    have hRmem : R ∈ Matrix.transportPolytope f g := Matrix.mem_transportPolytope.2 ⟨hR0, hRm⟩
    have hle := isMinOn_iff.1 hPmin R hRmem
    rw [regObjective_eq_relEntropy_gibbsKernel hlam.ne' (mem_probSimplex.1 hf).2 hPmem,
      regObjective_eq_relEntropy_gibbsKernel hlam.ne' (mem_probSimplex.1 hf).2 hRmem] at hle
    have hinv : 0 < lam⁻¹ := inv_pos.mpr hlam
    nlinarith
  have hQpos : ∀ i j, 0 < gibbsKernel C lam i j := gibbsKernel_pos C lam
  obtain ⟨u, v, hu, hv, hscal⟩ :=
    (Matrix.relEntropy_minOn_iff_exists_isDiagonalScaling hQpos hfpos hgpos hP0 hPm).1 hrelmin
  have hfact : regOptimalPlan C lam f g =
      Matrix.diagonal u * gibbsKernel C lam * Matrix.diagonal v :=
    isDiagonalScaling_iff_diagonal_mul_mul_diagonal.1 hscal
  have hmarg : (fun i ↦ u i * (gibbsKernel C lam *ᵥ v) i) = f ∧
      (fun j ↦ v j * ((gibbsKernel C lam)ᵀ *ᵥ u) j) = g := by
    rw [← hasMarginals_diagonal_mul_iff_hadamard, ← hfact]
    exact hPm
  refine ⟨u, v, hu, hv, hfact, hmarg.1, hmarg.2, fun i j ↦ ?_⟩
  have hij : regOptimalPlan C lam f g i j = u i * gibbsKernel C lam i j * v j :=
    (Matrix.isDiagonalScaling_def _ _ _ _).1 hscal i j
  rw [hij, Real.log_mul (mul_ne_zero (hu i).ne' (hQpos i j).ne') (hv j).ne',
    Real.log_mul (hu i).ne' (hQpos i j).ne', gibbsKernel_apply, Real.log_exp]
  field_simp [hlam.ne']
  ring

/-- Converse scaling characterization: any positive diagonal scaling
$P = \mathrm{diag}(u) Q \mathrm{diag}(v)$ of the Gibbs kernel $Q = \exp[-\lambda C]$ with
marginals $(f, g)$ coincides with the unique regularized optimal plan $P_\lambda$. -/
theorem regOptimalPlan_eq_of_pos_scaling [DecidableEq ι] [DecidableEq κ]
    {C : Matrix ι κ ℝ} {lam : ℝ} (hlam : 0 < lam)
    {f : ι → ℝ} {g : κ → ℝ} (hf : f ∈ probSimplex ι) (hg : g ∈ probSimplex κ)
    {P : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hP : P = Matrix.diagonal u * gibbsKernel C lam * Matrix.diagonal v)
    (hPm : Matrix.HasMarginals P f g) :
    regOptimalPlan C lam f g = P := by
  have hscal : Matrix.IsDiagonalScaling P (gibbsKernel C lam) u v :=
    isDiagonalScaling_iff_diagonal_mul_mul_diagonal.2 hP
  have hQpos : ∀ i j, 0 < gibbsKernel C lam i j := gibbsKernel_pos C lam
  have hP0 : ∀ i j, 0 ≤ P i j := fun i j ↦ (hscal.pos hQpos hu hv i j).le
  have hPmem : P ∈ Matrix.transportPolytope f g := Matrix.mem_transportPolytope.2 ⟨hP0, hPm⟩
  have hPmin : IsMinOn (regObjective C lam) (Matrix.transportPolytope f g) P := by
    rw [isMinOn_iff]
    intro R hRmem
    have hR0 := (Matrix.mem_transportPolytope.1 hRmem).1
    have hRm := (Matrix.mem_transportPolytope.1 hRmem).2
    have hrel := hscal.relEntropy_le hQpos hu hv hPm hR0 hRm
    rw [regObjective_eq_relEntropy_gibbsKernel hlam.ne' (mem_probSimplex.1 hf).2 hPmem,
      regObjective_eq_relEntropy_gibbsKernel hlam.ne' (mem_probSimplex.1 hf).2 hRmem]
    have hinv : 0 < lam⁻¹ := inv_pos.mpr hlam
    nlinarith
  exact (eq_regOptimalPlan_of_isMinOn hlam hf hg hPmem hPmin).symm

/-- Converse scaling characterization directly from the nonlinear Hadamard scaling equations
$u \odot (Q v) = f$ and $v \odot (Q^\top u) = g$. -/
theorem regOptimalPlan_eq_of_scaling_eqns [DecidableEq ι] [DecidableEq κ]
    {C : Matrix ι κ ℝ} {lam : ℝ} (hlam : 0 < lam)
    {f : ι → ℝ} {g : κ → ℝ} (hf : f ∈ probSimplex ι) (hg : g ∈ probSimplex κ)
    {u : ι → ℝ} {v : κ → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hrow : (fun i ↦ u i * (gibbsKernel C lam *ᵥ v) i) = f)
    (hcol : (fun j ↦ v j * ((gibbsKernel C lam)ᵀ *ᵥ u) j) = g) :
    regOptimalPlan C lam f g = Matrix.diagonal u * gibbsKernel C lam * Matrix.diagonal v :=
  regOptimalPlan_eq_of_pos_scaling hlam hf hg hu hv rfl
    (hasMarginals_diagonal_mul_iff_hadamard.2 ⟨hrow, hcol⟩)

/-- For a diagonal scaling $\mathrm{diag}(u) Q \mathrm{diag}(v)$ of the Gibbs kernel
$Q = \exp[-\lambda C]$, the Frobenius transport cost equals the quadratic form
$u^\top \hat{Q} v$ where $\hat{Q} = Q \odot C$ is the cost-weighted Gibbs kernel. -/
theorem inner_diagonal_mul_eq_dotProduct_weightedGibbs [DecidableEq ι] [DecidableEq κ]
    (C : Matrix ι κ ℝ) (lam : ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    ⟪Matrix.diagonal u * gibbsKernel C lam * Matrix.diagonal v, C⟫_ℝ =
      u ⬝ᵥ (weightedGibbsKernel C lam *ᵥ v) := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, dotProduct, Matrix.mulVec,
    weightedGibbsKernel_apply, gibbsKernel_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Quadratic-form formula for the $p$-Sinkhorn divergence: if
$P_\lambda = \mathrm{diag}(u) Q \mathrm{diag}(v)$, then
$S_{p, \lambda}(f, g) = (u^\top \hat{Q} v)^{1/p}$. -/
theorem sinkhornDivergence_eq_rpow_quadForm [DecidableEq ι] [DecidableEq κ]
    {C : Matrix ι κ ℝ} {p lam : ℝ} {f : ι → ℝ} {g : κ → ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (hP : regOptimalPlan C lam f g = Matrix.diagonal u * gibbsKernel C lam * Matrix.diagonal v) :
    sinkhornDivergence C p lam f g = (u ⬝ᵥ (weightedGibbsKernel C lam *ᵥ v)) ^ (1 / p) := by
  rw [sinkhornDivergence_def, hP, inner_diagonal_mul_eq_dotProduct_weightedGibbs]

/-- The Sinkhorn stopping residual
$\max \{ \|u \odot (Q v) - f\|_\infty, \|v \odot (Q^\top u) - g\|_\infty \}$, using the sup norm
on finite real vectors. -/
noncomputable def sinkhornStoppingResidual (Q : Matrix ι κ ℝ) (f : ι → ℝ) (g : κ → ℝ)
    (u : ι → ℝ) (v : κ → ℝ) : ℝ :=
  max ‖(fun i ↦ u i * (Q *ᵥ v) i) - f‖ ‖(fun j ↦ v j * (Qᵀ *ᵥ u) j) - g‖

/-- Definitional unfolding of `sinkhornStoppingResidual`. -/
theorem sinkhornStoppingResidual_def (Q : Matrix ι κ ℝ) (f : ι → ℝ) (g : κ → ℝ)
    (u : ι → ℝ) (v : κ → ℝ) :
    sinkhornStoppingResidual Q f g u v =
      max ‖(fun i ↦ u i * (Q *ᵥ v) i) - f‖ ‖(fun j ↦ v j * (Qᵀ *ᵥ u) j) - g‖ := by
  rfl

/-- The Sinkhorn stopping residual is always nonnegative. -/
theorem sinkhornStoppingResidual_nonneg (Q : Matrix ι κ ℝ) (f : ι → ℝ) (g : κ → ℝ)
    (u : ι → ℝ) (v : κ → ℝ) :
    0 ≤ sinkhornStoppingResidual Q f g u v := by
  rw [sinkhornStoppingResidual_def]
  exact le_max_of_le_left (norm_nonneg _)

/-- The Sinkhorn stopping residual vanishes if and only if $(u, v)$ solves the nonlinear scaling
equations $u \odot (Q v) = f$ and $v \odot (Q^\top u) = g$. -/
theorem sinkhornStoppingResidual_eq_zero_iff (Q : Matrix ι κ ℝ) (f : ι → ℝ) (g : κ → ℝ)
    (u : ι → ℝ) (v : κ → ℝ) :
    sinkhornStoppingResidual Q f g u v = 0 ↔
      (fun i ↦ u i * (Q *ᵥ v) i) = f ∧ (fun j ↦ v j * (Qᵀ *ᵥ u) j) = g := by
  rw [sinkhornStoppingResidual_def]
  constructor
  · intro h
    have h1 : ‖(fun i ↦ u i * (Q *ᵥ v) i) - f‖ ≤ 0 := h ▸ le_max_left _ _
    have h2 : ‖(fun j ↦ v j * (Qᵀ *ᵥ u) j) - g‖ ≤ 0 := h ▸ le_max_right _ _
    exact ⟨sub_eq_zero.1 (norm_le_zero_iff.1 h1), sub_eq_zero.1 (norm_le_zero_iff.1 h2)⟩
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

/-- The Sinkhorn stopping residual vanishes if and only if $\mathrm{diag}(u) Q \mathrm{diag}(v)$
has marginals $(f, g)$. -/
theorem sinkhornStoppingResidual_eq_zero_iff_hasMarginals [DecidableEq ι] [DecidableEq κ]
    (Q : Matrix ι κ ℝ) (f : ι → ℝ) (g : κ → ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    sinkhornStoppingResidual Q f g u v = 0 ↔
      Matrix.HasMarginals (Matrix.diagonal u * Q * Matrix.diagonal v) f g := by
  rw [sinkhornStoppingResidual_eq_zero_iff, hasMarginals_diagonal_mul_iff_hadamard]

/-- Entrywise characterization of the Sinkhorn stopping criterion: the stopping residual is at most
$\varepsilon_S$ (for $\varepsilon_S \ge 0$) if and only if every row and column marginal error has
absolute value at most $\varepsilon_S$. -/
theorem sinkhornStoppingResidual_le_iff {Q : Matrix ι κ ℝ} {f : ι → ℝ} {g : κ → ℝ}
    {u : ι → ℝ} {v : κ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) :
    sinkhornStoppingResidual Q f g u v ≤ ε ↔
      (∀ i, |u i * (Q *ᵥ v) i - f i| ≤ ε) ∧ (∀ j, |v j * (Qᵀ *ᵥ u) j - g j| ≤ ε) := by
  rw [sinkhornStoppingResidual_def, max_le_iff, pi_norm_le_iff_of_nonneg hε,
    pi_norm_le_iff_of_nonneg hε]
  simp [Real.norm_eq_abs]

/-- Convergence of Sinkhorn's algorithm to the regularized optimal plan $P_\lambda$:
starting from any strictly positive initial vector $u_0$, the sequence of Sinkhorn plans for the
Gibbs kernel $Q = \exp[-\lambda C]$ converges to `regOptimalPlan C lam f g`. -/
theorem tendsto_sinkhornPlan_regOptimalPlan (C : Matrix ι κ ℝ) {lam : ℝ} (hlam : 0 < lam)
    {f : ι → ℝ} {g : κ → ℝ} (hf : f ∈ probSimplex ι) (hg : g ∈ probSimplex κ)
    (hfpos : ∀ i, 0 < f i) (hgpos : ∀ j, 0 < g j)
    {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    Tendsto
      (fun n ↦ (gibbsKernel C lam).sinkhornPlan f g
        (((gibbsKernel C lam).sinkhornStep f g)^[n] u₀))
      atTop (𝓝 (regOptimalPlan C lam f g)) := by
  classical
  have hQpos : ∀ i j, 0 < gibbsKernel C lam i j := gibbsKernel_pos C lam
  have hPmem := regOptimalPlan_mem C hlam hf hg
  have hPm : Matrix.HasMarginals (regOptimalPlan C lam f g) f g :=
    (Matrix.mem_transportPolytope.1 hPmem).2
  obtain ⟨u, v, _, hv, hfact, _, _, _⟩ :=
    exists_pos_scaling_regOptimalPlan C hlam hf hg hfpos hgpos
  have hscal : Matrix.IsDiagonalScaling (regOptimalPlan C lam f g) (gibbsKernel C lam) u v :=
    isDiagonalScaling_iff_diagonal_mul_mul_diagonal.2 hfact
  exact Matrix.tendsto_sinkhornPlan_iterate hQpos hfpos hscal hPm hv hu₀

/-- Necessity of strictly positive marginals for positive diagonal scaling: any positive diagonal
scaling `diag(u) Q diag(v)` of the strictly positive Gibbs kernel `Q = exp[-λ C]` over nonempty
index sets has strictly positive row and column marginals. -/
theorem pos_marginals_of_pos_scaling [DecidableEq ι] [DecidableEq κ]
    [Nonempty ι] [Nonempty κ] {C : Matrix ι κ ℝ} {lam : ℝ}
    {f : ι → ℝ} {g : κ → ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hPm : Matrix.HasMarginals (Matrix.diagonal u * gibbsKernel C lam * Matrix.diagonal v) f g) :
    (∀ i, 0 < f i) ∧ (∀ j, 0 < g j) := by
  have hQpos := gibbsKernel_pos C lam
  have hm := (Matrix.hasMarginals_def _ f g).1 hPm
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [← hm.1 i]
    refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact mul_pos (mul_pos (hu i) (hQpos i j)) (hv j)
  · rw [← hm.2 j]
    refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact mul_pos (mul_pos (hu i) (hQpos i j)) (hv j)

/-- Boundary simplex witness showing that strict positivity of marginals cannot be omitted from
the positive diagonal scaling characterization in Section 2.2 (Eqs. (8)–(11)): for the boundary
probability vector `f = ![1, 0] ∈ probSimplex (Fin 2)` and `g = ![1 / 2, 1 / 2]`, no strictly
positive scaling vectors `u, v > 0` satisfy `HasMarginals (diag(u) Q diag(v)) f g`. -/
theorem not_exists_pos_scaling_boundary_simplex (C : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) :
    (![1, 0] : Fin 2 → ℝ) ∈ probSimplex (Fin 2) ∧
    (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ probSimplex (Fin 2) ∧
    ¬ ∃ (u v : Fin 2 → ℝ), (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
      Matrix.HasMarginals (Matrix.diagonal u * gibbsKernel C lam * Matrix.diagonal v)
        ![1, 0] ![1 / 2, 1 / 2] := by
  refine ⟨mem_probSimplex.2 ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]⟩,
    mem_probSimplex.2 ⟨fun j ↦ by fin_cases j <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩,
    ?_⟩
  rintro ⟨u, v, hu, hv, hPm⟩
  have hpos := (pos_marginals_of_pos_scaling hu hv hPm).1 1
  simp at hpos

/-- Convergence of the Sinkhorn stopping residual to $0$ along the Sinkhorn iteration. -/
theorem tendsto_sinkhornStoppingResidual_zero (C : Matrix ι κ ℝ) {lam : ℝ} (hlam : 0 < lam)
    {f : ι → ℝ} {g : κ → ℝ} (hf : f ∈ probSimplex ι) (hg : g ∈ probSimplex κ)
    (hfpos : ∀ i, 0 < f i) (hgpos : ∀ j, 0 < g j)
    {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    Tendsto
      (fun n ↦ sinkhornStoppingResidual (gibbsKernel C lam) f g
        ((gibbsKernel C lam).sinkhornStep f g (((gibbsKernel C lam).sinkhornStep f g)^[n] u₀))
        ((gibbsKernel C lam)ᵀ.sinkhornUpdate g (((gibbsKernel C lam).sinkhornStep f g)^[n] u₀)))
      atTop (𝓝 0) := by
  set Q := gibbsKernel C lam
  set P := regOptimalPlan C lam f g
  have htend := tendsto_sinkhornPlan_regOptimalPlan C hlam hf hg hfpos hgpos hu₀
  have hPm : (∀ i, ∑ j, P i j = f i) ∧ (∀ j, ∑ i, P i j = g j) :=
    (Matrix.hasMarginals_def P f g).1
      (Matrix.mem_transportPolytope.1 (regOptimalPlan_mem C hlam hf hg)).2
  have hrow_eq : ∀ n i,
      Q.sinkhornStep f g ((Q.sinkhornStep f g)^[n] u₀) i *
        (Q *ᵥ Qᵀ.sinkhornUpdate g ((Q.sinkhornStep f g)^[n] u₀)) i =
      ∑ j, Q.sinkhornPlan f g ((Q.sinkhornStep f g)^[n] u₀) i j := by
    intro n i
    simp only [Matrix.sinkhornPlan_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hcol_eq : ∀ n j,
      Qᵀ.sinkhornUpdate g ((Q.sinkhornStep f g)^[n] u₀) j *
        (Qᵀ *ᵥ Q.sinkhornStep f g ((Q.sinkhornStep f g)^[n] u₀)) j =
      ∑ i, Q.sinkhornPlan f g ((Q.sinkhornStep f g)^[n] u₀) i j := by
    intro n j
    simp only [Matrix.sinkhornPlan_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hrow_tend : Tendsto
      (fun n ↦ (fun i ↦ Q.sinkhornStep f g ((Q.sinkhornStep f g)^[n] u₀) i *
        (Q *ᵥ Qᵀ.sinkhornUpdate g ((Q.sinkhornStep f g)^[n] u₀)) i) - f)
      atTop (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun i ↦ ?_
    have hcont : Continuous (fun M : Matrix ι κ ℝ ↦ ∑ j, M i j) := by fun_prop
    have hsum : Tendsto
        (fun n ↦ ∑ j, Q.sinkhornPlan f g ((Q.sinkhornStep f g)^[n] u₀) i j)
        atTop (𝓝 (∑ j, P i j)) :=
      hcont.continuousAt.tendsto.comp htend
    have hsub := hsum.sub_const (f i)
    rw [hPm.1 i, sub_self] at hsub
    exact hsub.congr fun n ↦ by simp only [Pi.sub_apply, hrow_eq n i]
  have hcol_tend : Tendsto
      (fun n ↦ (fun j ↦ Qᵀ.sinkhornUpdate g ((Q.sinkhornStep f g)^[n] u₀) j *
        (Qᵀ *ᵥ Q.sinkhornStep f g ((Q.sinkhornStep f g)^[n] u₀)) j) - g)
      atTop (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun j ↦ ?_
    have hcont : Continuous (fun M : Matrix ι κ ℝ ↦ ∑ i, M i j) := by fun_prop
    have hsum : Tendsto
        (fun n ↦ ∑ i, Q.sinkhornPlan f g ((Q.sinkhornStep f g)^[n] u₀) i j)
        atTop (𝓝 (∑ i, P i j)) :=
      hcont.continuousAt.tendsto.comp htend
    have hsub := hsum.sub_const (g j)
    rw [hPm.2 j, sub_self] at hsub
    exact hsub.congr fun n ↦ by simp only [Pi.sub_apply, hcol_eq n j]
  have h1 : Tendsto
      (fun n ↦ ‖(fun i ↦ Q.sinkhornStep f g ((Q.sinkhornStep f g)^[n] u₀) i *
        (Q *ᵥ Qᵀ.sinkhornUpdate g ((Q.sinkhornStep f g)^[n] u₀)) i) - f‖)
      atTop (𝓝 0) := by
    simpa only [norm_zero] using hrow_tend.norm
  have h2 : Tendsto
      (fun n ↦ ‖(fun j ↦ Qᵀ.sinkhornUpdate g ((Q.sinkhornStep f g)^[n] u₀) j *
        (Qᵀ *ᵥ Q.sinkhornStep f g ((Q.sinkhornStep f g)^[n] u₀)) j) - g‖)
      atTop (𝓝 0) := by
    simpa only [norm_zero] using hcol_tend.norm
  simpa only [sinkhornStoppingResidual_def, max_self] using h1.max h2

end SinkhornScaling

section RegularizationLimits

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The optimal face of the transport polytope $U(f, g)$ consisting of all Kantorovich optimal
transport plans: $\{P \in U(f, g) : \langle P, C \rangle = T_C(f, g)\}$. -/
noncomputable def kantorovichOptimalSet (C : Matrix ι κ ℝ) (f : ι → ℝ) (g : κ → ℝ) :
    Set (Matrix ι κ ℝ) :=
  {P ∈ Matrix.transportPolytope f g | ⟪P, C⟫_ℝ = kantorovichCost C f g}

/-- Definitional unfolding of `kantorovichOptimalSet`. -/
theorem kantorovichOptimalSet_def (C : Matrix ι κ ℝ) (f : ι → ℝ) (g : κ → ℝ) :
    kantorovichOptimalSet C f g =
      {P ∈ Matrix.transportPolytope f g | ⟪P, C⟫_ℝ = kantorovichCost C f g} := by
  rfl

/-- Membership characterization for `kantorovichOptimalSet`. -/
@[simp]
theorem mem_kantorovichOptimalSet {C : Matrix ι κ ℝ} {f : ι → ℝ} {g : κ → ℝ}
    {P : Matrix ι κ ℝ} :
    P ∈ kantorovichOptimalSet C f g ↔
      P ∈ Matrix.transportPolytope f g ∧ ⟪P, C⟫_ℝ = kantorovichCost C f g := by
  exact Iff.rfl

/-- The Kantorovich optimal face $\{P \in U(f, g) : \langle P, C \rangle = T_C(f, g)\}$ is
compact. -/
theorem isCompact_kantorovichOptimalSet (C : Matrix ι κ ℝ) (f : ι → ℝ) (g : κ → ℝ) :
    IsCompact (kantorovichOptimalSet C f g) := by
  have h : kantorovichOptimalSet C f g =
      Matrix.transportPolytope f g ∩ (fun P ↦ ⟪P, C⟫_ℝ) ⁻¹' {kantorovichCost C f g} := by
    ext P
    simp [mem_kantorovichOptimalSet]
  rw [h]
  exact (isCompact_transportPolytope f g).inter_right
    (isClosed_singleton.preimage (continuous_inner_cost C))

/-- The Kantorovich optimal face $\{P \in U(f, g) : \langle P, C \rangle = T_C(f, g)\}$ is
convex. -/
theorem convex_kantorovichOptimalSet (C : Matrix ι κ ℝ) (f : ι → ℝ) (g : κ → ℝ) :
    Convex ℝ (kantorovichOptimalSet C f g) := by
  intro P hP Q hQ a b ha hb hab
  refine ⟨convex_transportPolytope f g hP.1 hQ.1 ha hb hab, ?_⟩
  have hsum : ⟪a • P + b • Q, C⟫_ℝ = a * ⟪P, C⟫_ℝ + b * ⟪Q, C⟫_ℝ := by
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, hP.2, hQ.2]
  linear_combination kantorovichCost C f g * hab

/-- The Kantorovich optimal face is nonempty whenever $f$ and $g$ are probability vectors. -/
theorem kantorovichOptimalSet_nonempty (C : Matrix ι κ ℝ) {f : ι → ℝ} {g : κ → ℝ}
    (hf : f ∈ probSimplex ι) (hg : g ∈ probSimplex κ) :
    (kantorovichOptimalSet C f g).Nonempty := by
  obtain ⟨P, hP, hmin⟩ := exists_isMinOn_kantorovich C hf hg
  exact ⟨P, hP, (kantorovichCost_eq_of_isMinOn hP hmin).symm⟩

/-- Continuity of the discrete matrix entropy $H(P) = -\sum_{i,j} P_{ij} (\log P_{ij} - 1)$. -/
theorem continuous_discreteEntropy : Continuous (discreteEntropy (ι := ι) (κ := κ)) := by
  have h : (discreteEntropy (ι := ι) (κ := κ)) = fun P ↦ -regObjective (0 : Matrix ι κ ℝ) 1 P := by
    ext P; simp [regObjective_def]
  exact h ▸ (continuous_regObjective (0 : Matrix ι κ ℝ) 1).neg

/-- The negative discrete entropy $-H$ is strictly convex on the cone of entrywise nonnegative
matrices. -/
theorem strictConvexOn_neg_discreteEntropy :
    StrictConvexOn ℝ {P : Matrix ι κ ℝ | ∀ i j, 0 ≤ P i j} (fun P ↦ -discreteEntropy P) := by
  have h : (fun P : Matrix ι κ ℝ ↦ -discreteEntropy P) = regObjective 0 1 := by
    ext P; simp [regObjective_def]
  exact h ▸ strictConvexOn_regObjective 0 one_pos

/-- Uniqueness of minimizers of the negative discrete entropy $-H$ on any convex subset of
entrywise nonnegative matrices. -/
private theorem eq_of_isMinOn_neg_discreteEntropy {S : Set (Matrix ι κ ℝ)}
    (hconv : Convex ℝ S) (hnonneg : ∀ P ∈ S, ∀ i j, 0 ≤ P i j)
    {P Q : Matrix ι κ ℝ} (hP : P ∈ S) (hQ : Q ∈ S)
    (hPmin : IsMinOn (fun R ↦ -discreteEntropy R) S P)
    (hQmin : IsMinOn (fun R ↦ -discreteEntropy R) S Q) : P = Q := by
  by_contra hne
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_add : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hmid_mem : (1 / 2 : ℝ) • P + (1 / 2 : ℝ) • Q ∈ S :=
    hconv hP hQ hhalf_pos.le hhalf_pos.le hhalf_add
  have hlt := strictConvexOn_neg_discreteEntropy.2 (hnonneg P hP) (hnonneg Q hQ) hne
    hhalf_pos hhalf_pos hhalf_add
  simp only [smul_eq_mul] at hlt
  have hleQ := isMinOn_iff.1 hQmin _ hmid_mem
  have hPQ_eq := le_antisymm (isMinOn_iff.1 hPmin Q hQ) (isMinOn_iff.1 hQmin P hP)
  linarith

/-- Existence and uniqueness of the maximum-entropy Kantorovich optimal transport plan
$P^* \in \mathrm{argmin}_{P \in U(f, g), \langle P, C \rangle = T_C(f, g)} (-H(P))$. -/
theorem existsUnique_isMinOn_neg_discreteEntropy_kantorovichOptimalSet
    (C : Matrix ι κ ℝ) {f : ι → ℝ} {g : κ → ℝ}
    (hf : f ∈ probSimplex ι) (hg : g ∈ probSimplex κ) :
    ∃! P, P ∈ kantorovichOptimalSet C f g ∧
      IsMinOn (fun Q ↦ -discreteEntropy Q) (kantorovichOptimalSet C f g) P := by
  obtain ⟨P, hP, hmin⟩ := (isCompact_kantorovichOptimalSet C f g).exists_isMinOn
    (kantorovichOptimalSet_nonempty C hf hg) continuous_discreteEntropy.neg.continuousOn
  refine ⟨P, ⟨hP, hmin⟩, fun Q ⟨hQ, hQmin⟩ ↦ ?_⟩
  exact eq_of_isMinOn_neg_discreteEntropy (convex_kantorovichOptimalSet C f g)
    (fun _ hR ↦ (Matrix.mem_transportPolytope.1 hR.1).1) hQ hP hQmin hmin

/-- The unique maximum-entropy Kantorovich optimal transport plan
$P^* \in \mathrm{argmin}_{P \in U(f, g), \langle P, C \rangle = T_C(f, g)} (-H(P))$
when $f, g$ are probability vectors (and $0$ outside that domain). -/
noncomputable def maxEntropyOptimalPlan (C : Matrix ι κ ℝ) (f : ι → ℝ) (g : κ → ℝ) :
    Matrix ι κ ℝ := by
  classical
  exact if h : f ∈ probSimplex ι ∧ g ∈ probSimplex κ then
    (existsUnique_isMinOn_neg_discreteEntropy_kantorovichOptimalSet C h.1 h.2).choose
  else 0

/-- The maximum-entropy optimal plan $P^*$ belongs to the Kantorovich optimal face. -/
theorem maxEntropyOptimalPlan_mem (C : Matrix ι κ ℝ) {f : ι → ℝ} {g : κ → ℝ}
    (hf : f ∈ probSimplex ι) (hg : g ∈ probSimplex κ) :
    maxEntropyOptimalPlan C f g ∈ kantorovichOptimalSet C f g := by
  rw [maxEntropyOptimalPlan]
  split_ifs with h
  · exact (existsUnique_isMinOn_neg_discreteEntropy_kantorovichOptimalSet C h.1 h.2).choose_spec.1.1
  · exact absurd ⟨hf, hg⟩ h

/-- The maximum-entropy optimal plan $P^*$ belongs to the transport polytope $U(f, g)$. -/
theorem maxEntropyOptimalPlan_mem_transportPolytope (C : Matrix ι κ ℝ) {f : ι → ℝ} {g : κ → ℝ}
    (hf : f ∈ probSimplex ι) (hg : g ∈ probSimplex κ) :
    maxEntropyOptimalPlan C f g ∈ Matrix.transportPolytope f g :=
  (maxEntropyOptimalPlan_mem C hf hg).1

/-- The maximum-entropy optimal plan $P^*$ attains the Kantorovich optimal cost $T_C(f, g)$. -/
theorem maxEntropyOptimalPlan_inner_eq (C : Matrix ι κ ℝ) {f : ι → ℝ} {g : κ → ℝ}
    (hf : f ∈ probSimplex ι) (hg : g ∈ probSimplex κ) :
    ⟪maxEntropyOptimalPlan C f g, C⟫_ℝ = kantorovichCost C f g :=
  (maxEntropyOptimalPlan_mem C hf hg).2

/-- The maximum-entropy optimal plan $P^*$ minimizes $-H$ on the Kantorovich optimal face. -/
theorem maxEntropyOptimalPlan_isMinOn (C : Matrix ι κ ℝ) {f : ι → ℝ} {g : κ → ℝ}
    (hf : f ∈ probSimplex ι) (hg : g ∈ probSimplex κ) :
    IsMinOn (fun Q ↦ -discreteEntropy Q) (kantorovichOptimalSet C f g)
      (maxEntropyOptimalPlan C f g) := by
  rw [maxEntropyOptimalPlan]
  split_ifs with h
  · exact (existsUnique_isMinOn_neg_discreteEntropy_kantorovichOptimalSet C h.1 h.2).choose_spec.1.2
  · exact absurd ⟨hf, hg⟩ h

/-- Uniqueness characterization: any minimizer of $-H$ on the Kantorovich optimal face equals
`maxEntropyOptimalPlan C f g`. -/
theorem eq_maxEntropyOptimalPlan_of_isMinOn {C : Matrix ι κ ℝ} {f : ι → ℝ} {g : κ → ℝ}
    (hf : f ∈ probSimplex ι) (hg : g ∈ probSimplex κ) {P : Matrix ι κ ℝ}
    (hP : P ∈ kantorovichOptimalSet C f g)
    (hmin : IsMinOn (fun Q ↦ -discreteEntropy Q) (kantorovichOptimalSet C f g) P) :
    P = maxEntropyOptimalPlan C f g := by
  rw [maxEntropyOptimalPlan]
  split_ifs with h
  · exact (existsUnique_isMinOn_neg_discreteEntropy_kantorovichOptimalSet C h.1 h.2).choose_spec.2
      P ⟨hP, hmin⟩
  · exact absurd ⟨hf, hg⟩ h

/-- Large-regularization limit of the optimal transport plan: as $\lambda \to \infty$, the
regularized optimal plan $P_\lambda$ converges to the maximum-entropy Kantorovich optimal plan
$P^*$. -/
theorem tendsto_regOptimalPlan_atTop (C : Matrix ι κ ℝ) {f : ι → ℝ} {g : κ → ℝ}
    (hf : f ∈ probSimplex ι) (hg : g ∈ probSimplex κ) :
    Tendsto (fun lam ↦ regOptimalPlan C lam f g) atTop (𝓝 (maxEntropyOptimalPlan C f g)) := by
  set Pstar := maxEntropyOptimalPlan C f g
  have hPstar_opt : Pstar ∈ kantorovichOptimalSet C f g := maxEntropyOptimalPlan_mem C hf hg
  have hPstar_min : IsMinOn (fun Q ↦ -discreteEntropy Q) (kantorovichOptimalSet C f g) Pstar :=
    maxEntropyOptimalPlan_isMinOn C hf hg
  refine (isCompact_transportPolytope f g).tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact regOptimalPlan_mem C hlam hf hg
  · intro Q hQmem hQcl
    obtain ⟨U, hU_le, hU_tend⟩ := mapClusterPt_iff_ultrafilter.1 hQcl
    have hpos : ∀ᶠ lam : ℝ in U, 0 < lam := hU_le (Filter.eventually_gt_atTop 0)
    have hinv : Tendsto (fun lam : ℝ ↦ 1 / lam) U (𝓝 0) :=
      (tendsto_const_nhds.div_atTop tendsto_id).mono_left hU_le
    have hcost_tend : Tendsto (fun lam ↦ ⟪regOptimalPlan C lam f g, C⟫_ℝ) U (𝓝 ⟪Q, C⟫_ℝ) :=
      (continuous_inner_cost C).continuousAt.tendsto.comp hU_tend
    have hent_tend :
        Tendsto (fun lam ↦ discreteEntropy (regOptimalPlan C lam f g)) U (𝓝 (discreteEntropy Q)) :=
      continuous_discreteEntropy.continuousAt.tendsto.comp hU_tend
    have hobj_le : ∀ᶠ lam : ℝ in U,
        ⟪regOptimalPlan C lam f g, C⟫_ℝ - (1 / lam) * discreteEntropy (regOptimalPlan C lam f g) ≤
          ⟪Pstar, C⟫_ℝ - (1 / lam) * discreteEntropy Pstar := by
      filter_upwards [hpos] with lam hlam
      exact isMinOn_iff.1 (regOptimalPlan_isMinOn C hlam hf hg) Pstar hPstar_opt.1
    have hcost_le : ⟪Q, C⟫_ℝ ≤ ⟪Pstar, C⟫_ℝ := by
      simpa using le_of_tendsto_of_tendsto (hcost_tend.sub (hinv.mul hent_tend))
        (tendsto_const_nhds.sub (hinv.mul tendsto_const_nhds)) hobj_le
    have hQopt : Q ∈ kantorovichOptimalSet C f g :=
      ⟨hQmem, le_antisymm (hPstar_opt.2 ▸ hcost_le) (kantorovichCost_le hQmem)⟩
    have hneg_ent_le : -discreteEntropy Q ≤ -discreteEntropy Pstar := by
      refine le_of_tendsto hent_tend.neg ?_
      filter_upwards [hpos] with lam hlam
      have hopt := isMinOn_iff.1 (regOptimalPlan_isMinOn C hlam hf hg) Pstar hPstar_opt.1
      rw [regObjective_def, regObjective_def] at hopt
      have hkc : ⟪Pstar, C⟫_ℝ ≤ ⟪regOptimalPlan C lam f g, C⟫_ℝ :=
        hPstar_opt.2.symm ▸ kantorovichCost_le (regOptimalPlan_mem C hlam hf hg)
      have hinv_pos : 0 < 1 / lam := one_div_pos.mpr hlam
      nlinarith
    exact eq_maxEntropyOptimalPlan_of_isMinOn hf hg hQopt
      (isMinOn_iff.2 fun R hR ↦ hneg_ent_le.trans (isMinOn_iff.1 hPstar_min R hR))

/-- Large-regularization limit of the transport cost $\langle P_\lambda, C \rangle$: as
$\lambda \to \infty$, $\langle P_\lambda, C \rangle \to T_C(f, g)$. -/
theorem tendsto_inner_regOptimalPlan_atTop (C : Matrix ι κ ℝ) {f : ι → ℝ} {g : κ → ℝ}
    (hf : f ∈ probSimplex ι) (hg : g ∈ probSimplex κ) :
    Tendsto (fun lam ↦ ⟪regOptimalPlan C lam f g, C⟫_ℝ) atTop (𝓝 (kantorovichCost C f g)) := by
  rw [← maxEntropyOptimalPlan_inner_eq C hf hg]
  exact (continuous_inner_cost C).continuousAt.tendsto.comp
    (tendsto_regOptimalPlan_atTop C hf hg)

/-- Large-regularization limit of the regularized optimal cost: as $\lambda \to \infty$,
$T_C^\lambda(f, g) \to T_C(f, g)$. -/
theorem tendsto_regOptimalCost_atTop (C : Matrix ι κ ℝ) {f : ι → ℝ} {g : κ → ℝ}
    (hf : f ∈ probSimplex ι) (hg : g ∈ probSimplex κ) :
    Tendsto (fun lam ↦ regOptimalCost C lam f g) atTop (𝓝 (kantorovichCost C f g)) := by
  have hinv : Tendsto (fun lam : ℝ ↦ 1 / lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hent : Tendsto (fun lam ↦ discreteEntropy (regOptimalPlan C lam f g)) atTop
      (𝓝 (discreteEntropy (maxEntropyOptimalPlan C f g))) :=
    continuous_discreteEntropy.continuousAt.tendsto.comp (tendsto_regOptimalPlan_atTop C hf hg)
  have hobj : Tendsto
      (fun lam ↦ ⟪regOptimalPlan C lam f g, C⟫_ℝ -
        (1 / lam) * discreteEntropy (regOptimalPlan C lam f g))
      atTop (𝓝 (kantorovichCost C f g)) := by
    simpa using (tendsto_inner_regOptimalPlan_atTop C hf hg).sub (hinv.mul hent)
  refine hobj.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
  rw [regOptimalCost_eq_regObjective_regOptimalPlan C hlam hf hg, regObjective_def]

/-- Large-regularization limit of the $p$-Sinkhorn divergence: for a nonnegative cost matrix $C$
and $p > 0$, $S_{p, \lambda}(f, g) \to W_p(f, g)$ as $\lambda \to \infty$. -/
theorem tendsto_sinkhornDivergence_atTop {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {p : ℝ} (hp : 0 < p) {f : ι → ℝ} {g : κ → ℝ}
    (hf : f ∈ probSimplex ι) (hg : g ∈ probSimplex κ) :
    Tendsto (fun lam ↦ sinkhornDivergence C p lam f g) atTop (𝓝 (wassersteinDist C p f g)) := by
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact lt_of_lt_of_le hb (wassersteinDist_le_sinkhornDivergence hC hp hlam hf hg)
  · have hW_nn : 0 ≤ wassersteinDist C p f g := wassersteinDist_nonneg hC p f g
    have hb_pos : 0 < b := lt_of_le_of_lt hW_nn hb
    have hcost_nn : 0 ≤ kantorovichCost C f g := kantorovichCost_nonneg hC f g
    have hcost_lt : kantorovichCost C f g < b ^ p := by
      have hlt := Real.rpow_lt_rpow hW_nn hb hp
      rwa [wassersteinDist_def, ← Real.rpow_mul hcost_nn, one_div_mul_cancel hp.ne',
        Real.rpow_one] at hlt
    have hev_lt : ∀ᶠ lam in atTop, ⟪regOptimalPlan C lam f g, C⟫_ℝ < b ^ p :=
      (tendsto_inner_regOptimalPlan_atTop C hf hg).eventually (gt_mem_nhds hcost_lt)
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hev_lt] with lam hlam hlt
    have hinner_nn : 0 ≤ ⟪regOptimalPlan C lam f g, C⟫_ℝ :=
      inner_nonneg_of_mem_transportPolytope hC (regOptimalPlan_mem C hlam hf hg)
    have hrpow := Real.rpow_lt_rpow hinner_nn hlt (one_div_pos.mpr hp)
    rwa [← Real.rpow_mul hb_pos.le, mul_one_div_cancel hp.ne', Real.rpow_one,
      ← sinkhornDivergence_def] at hrpow

/-- The outer product $f g^\top$ minimizes the negative discrete entropy $-H$ over the transport
polytope $U(f, g)$ for any probability vectors $f$ and $g$. -/
theorem isMinOn_neg_discreteEntropy_vecMulVec {f : ι → ℝ} {g : κ → ℝ}
    (hf : f ∈ probSimplex ι) (hg : g ∈ probSimplex κ) :
    IsMinOn (fun P ↦ -discreteEntropy P) (Matrix.transportPolytope f g) (Matrix.vecMulVec f g) := by
  rw [isMinOn_iff]
  intro P hP
  have hP0 : ∀ i j, 0 ≤ P i j := (Matrix.mem_transportPolytope.1 hP).1
  have hPm := (Matrix.hasMarginals_def P f g).1 (Matrix.mem_transportPolytope.1 hP).2
  have hf' := mem_probSimplex.1 hf
  have hg' := mem_probSimplex.1 hg
  have hmass_P : ∑ i, ∑ j, P i j = 1 := by simp_rw [hPm.1, hf'.2]
  have hmass_fg : ∑ i, ∑ j, f i * g j = 1 := by simp_rw [← Finset.mul_sum, hg'.2, mul_one, hf'.2]
  have hlog_eq : ∑ i, ∑ j, P i j * Real.log (f i * g j) =
      ∑ i, ∑ j, (f i * g j) * Real.log (f i * g j) := by
    have h1 : ∀ i j, P i j * Real.log (f i * g j) =
        P i j * Real.log (f i) + P i j * Real.log (g j) := fun i j ↦ by
      rcases eq_or_lt_of_le (hP0 i j) with h0 | hpos
      · simp [← h0]
      · have hfi : 0 < f i := lt_of_lt_of_le hpos
          (hPm.1 i ▸ Finset.single_le_sum (fun j' _ ↦ hP0 i j') (Finset.mem_univ j))
        have hgj : 0 < g j := lt_of_lt_of_le hpos
          (hPm.2 j ▸ Finset.single_le_sum (fun i' _ ↦ hP0 i' j) (Finset.mem_univ i))
        rw [Real.log_mul hfi.ne' hgj.ne']; ring
    have h2 : ∀ i j, (f i * g j) * Real.log (f i * g j) =
        (f i * Real.log (f i)) * g j + f i * (g j * Real.log (g j)) := fun i j ↦ by
      by_cases hfi : f i = 0
      · simp [hfi]
      · by_cases hgj : g j = 0
        · simp [hgj]
        · rw [Real.log_mul hfi hgj]; ring
    simp_rw [h1, h2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hf'.2, hg'.2,
      mul_one, one_mul]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [hPm.1 i]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, hPm.2 j]
  have hkl : 0 ≤ ∑ i, ∑ j,
      (P i j * Real.log (P i j) - P i j * Real.log (f i * g j) - P i j + f i * g j) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    rcases eq_or_lt_of_le (hP0 i j) with h0 | hpos
    · rw [← h0]; simp [mul_nonneg (hf'.1 i) (hg'.1 j)]
    · have hfi : 0 < f i := lt_of_lt_of_le hpos
        (hPm.1 i ▸ Finset.single_le_sum (fun j' _ ↦ hP0 i j') (Finset.mem_univ j))
      have hgj : 0 < g j := lt_of_lt_of_le hpos
        (hPm.2 j ▸ Finset.single_le_sum (fun i' _ ↦ hP0 i' j) (Finset.mem_univ i))
      have hfg_pos : 0 < f i * g j := mul_pos hfi hgj
      have hle := Real.log_le_sub_one_of_pos (div_pos hfg_pos hpos)
      rw [Real.log_div hfg_pos.ne' hpos.ne'] at hle
      have hmul := mul_le_mul_of_nonneg_left hle hpos.le
      have hdiv : P i j * ((f i * g j) / P i j - 1) = f i * g j - P i j := by
        field_simp [hpos.ne']
      linarith
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hlog_eq, hmass_P, hmass_fg] at hkl
  simp only [discreteEntropy_def, neg_neg, Matrix.vecMulVec_apply, mul_sub, mul_one,
    Finset.sum_sub_distrib, hmass_P, hmass_fg]
  linarith

/-- Uniqueness of the maximum-entropy transport plan in $U(f, g)$: any minimizer of $-H$ on
$U(f, g)$ equals the outer product $f g^\top$. -/
theorem eq_vecMulVec_of_isMinOn_neg_discreteEntropy {f : ι → ℝ} {g : κ → ℝ}
    (hf : f ∈ probSimplex ι) (hg : g ∈ probSimplex κ) {P : Matrix ι κ ℝ}
    (hP : P ∈ Matrix.transportPolytope f g)
    (hmin : IsMinOn (fun Q ↦ -discreteEntropy Q) (Matrix.transportPolytope f g) P) :
    P = Matrix.vecMulVec f g :=
  eq_of_isMinOn_neg_discreteEntropy (convex_transportPolytope f g)
    (fun _ hQ ↦ (Matrix.mem_transportPolytope.1 hQ).1) hP (vecMulVec_mem_transportPolytope hf hg)
    hmin (isMinOn_neg_discreteEntropy_vecMulVec hf hg)

/-- Small-regularization limit of the optimal transport plan: as $\lambda \to 0^+$, the
regularized optimal plan $P_\lambda$ converges to the independent outer product $f g^\top$. -/
theorem tendsto_regOptimalPlan_nhdsGT_zero (C : Matrix ι κ ℝ) {f : ι → ℝ} {g : κ → ℝ}
    (hf : f ∈ probSimplex ι) (hg : g ∈ probSimplex κ) :
    Tendsto (fun lam ↦ regOptimalPlan C lam f g) (𝓝[>] 0) (𝓝 (Matrix.vecMulVec f g)) := by
  set P₀ := Matrix.vecMulVec f g
  have hP₀_mem : P₀ ∈ Matrix.transportPolytope f g := vecMulVec_mem_transportPolytope hf hg
  have hP₀_min : IsMinOn (fun Q ↦ -discreteEntropy Q) (Matrix.transportPolytope f g) P₀ :=
    isMinOn_neg_discreteEntropy_vecMulVec hf hg
  refine (isCompact_transportPolytope f g).tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact regOptimalPlan_mem C hlam hf hg
  · intro Q hQmem hQcl
    obtain ⟨U, hU_le, hU_tend⟩ := mapClusterPt_iff_ultrafilter.1 hQcl
    have hlam_zero : Tendsto (fun lam : ℝ ↦ lam) U (𝓝 0) :=
      (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left (hU_le.trans nhdsWithin_le_nhds)
    have hcost_tend : Tendsto (fun lam ↦ ⟪regOptimalPlan C lam f g, C⟫_ℝ) U (𝓝 ⟪Q, C⟫_ℝ) :=
      (continuous_inner_cost C).continuousAt.tendsto.comp hU_tend
    have hent_tend : Tendsto (fun lam ↦ -discreteEntropy (regOptimalPlan C lam f g)) U
        (𝓝 (-discreteEntropy Q)) :=
      continuous_discreteEntropy.neg.continuousAt.tendsto.comp hU_tend
    have hscaled_le : ∀ᶠ lam : ℝ in U,
        lam * ⟪regOptimalPlan C lam f g, C⟫_ℝ + (-discreteEntropy (regOptimalPlan C lam f g)) ≤
          lam * ⟪P₀, C⟫_ℝ + (-discreteEntropy P₀) := by
      filter_upwards [hU_le self_mem_nhdsWithin] with lam (hlam : 0 < lam)
      have hopt := isMinOn_iff.1 (regOptimalPlan_isMinOn C hlam hf hg) P₀ hP₀_mem
      rw [regObjective_def, regObjective_def] at hopt
      have hmul := mul_le_mul_of_nonneg_left hopt hlam.le
      have hcancel : ∀ a b : ℝ, lam * (a - (1 / lam) * b) = lam * a + (-b) := fun a b ↦ by
        field_simp [hlam.ne']; ring
      rwa [hcancel, hcancel] at hmul
    have hneg_ent_le : -discreteEntropy Q ≤ -discreteEntropy P₀ := by
      simpa using le_of_tendsto_of_tendsto ((hlam_zero.mul hcost_tend).add hent_tend)
        ((hlam_zero.mul tendsto_const_nhds).add tendsto_const_nhds) hscaled_le
    exact eq_vecMulVec_of_isMinOn_neg_discreteEntropy hf hg hQmem
      (isMinOn_iff.2 fun R hR ↦ hneg_ent_le.trans (isMinOn_iff.1 hP₀_min R hR))

end RegularizationLimits

end Papers.arxiv_2004_12511
