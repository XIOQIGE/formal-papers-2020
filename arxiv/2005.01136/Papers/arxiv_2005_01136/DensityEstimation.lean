module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Coey, Lea Kapelevich, Juan Pablo
   Vielma, "Solving natural conic formulations with Hypatia.jl", arXiv:2005.01136,
   https://arxiv.org/abs/2005.01136. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2005_01136.PolynomialMinimization

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Nonparametric Smooth Polynomial Density Estimation on the Hypercube

This module formalizes under standard Lean axioms nonparametric maximum-likelihood smooth
polynomial density estimation over $\mathcal{D} = [-1, 1]^m$ via the logarithm cone and
interpolant-basis Putinar weighted sum-of-squares cone from Coey, Kapelevich, and Vielma,
*Solving natural conic formulations with Hypatia.jl* (`arXiv:2005.01136`, Subsection 5.6):

1. **Natural and extended conic formulations (`densityEstNF`, `densityEstEF`)**: natural
   $\mathcal{K}_{\log} \times \mathcal{K}_{\mathrm{SOS}(P)}$ conic program, exact primal
   feasibility characterization `mem_primalFeasible_densityEstNF_iff`, and standard-cone extended
   formulation via `logConeEF` and `wsosConeEF`.
2. **Infinite-dimensional Lebesgue density soundness (`densityEstNF_repaired_sound`)**: every
   primal-feasible solution with the square-root Putinar matrix family `putinarMatrices` yields a
   polynomial $f$ of degree $\le 2k$ that is nonnegative on $[-1, 1]^m$, integrates to $1$ with
   respect to Lebesgue measure on $[-1, 1]^m$, is strictly positive at all $N$ observations, and
   lower-bounds the log-likelihood $\sum_{i=1}^N \log f(z_i)$, together with a concrete bivariate
   `m = 2, k = 1` witness `densityEst_witness_m2_k1`.
3. **Formulation-statistics identities and inherited raw-matrix counterexample**: general $N = 500$
   dimension and barrier-parameter identities `densityEst_formStats_identities`, concrete benchmark
   checks (`densityEst_benchmark_m1_2k250`, `densityEst_benchmark_m2_2k20`), and the univariate
   Chebyshev counterexample `densityEst_raw_counterexample_m1_k1` showing that `putinarMatricesRaw`
   admits a primal-feasible unit-integral polynomial taking value $-3/14 < 0$ on $[-1, 1]$.

## Main declarations

- `Papers.arxiv_2005_01136.hypercubeSet_measurableSet`,
  `Papers.arxiv_2005_01136.hypercubeSet_volume`,
  `Papers.arxiv_2005_01136.densityEstNF`,
  `Papers.arxiv_2005_01136.mem_primalFeasible_densityEstNF_iff`,
  `Papers.arxiv_2005_01136.densityEstNF_repaired_sound`,
  `Papers.arxiv_2005_01136.densityEst_witness_m2_k1`,
  `Papers.arxiv_2005_01136.densityEstEF`,
  `Papers.arxiv_2005_01136.densityEst_formStats_identities`,
  `Papers.arxiv_2005_01136.densityEst_benchmark_m1_2k250`,
  `Papers.arxiv_2005_01136.densityEst_benchmark_m2_2k20`,
  `Papers.arxiv_2005_01136.densityEstQuadWeights_m1_k1`,
  `Papers.arxiv_2005_01136.densityEstQuadWeights_m1_k1_eq_integral`,
  `Papers.arxiv_2005_01136.densityEst_raw_counterexample_m1_k1`.

## Source correspondence

- `sections/testing/densityest.tex` (,
  , , ,
  , lines 1–49) and `tables/densityest.tex`: `densityEstNF`, `mem_primalFeasible_densityEstNF_iff`,
  `densityEstNF_repaired_sound`, `densityEstEF`, `densityEst_formStats_identities`,
  `densityEst_benchmark_m1_2k250`, `densityEst_benchmark_m2_2k20`,
  `densityEst_raw_counterexample_m1_k1`.

## Formalization Notes

- Because `sections/testing/densityest.tex` (line 20, `arXiv:2005.01136`) constructs $P$ via the
  Putinar weight-matrix rule from  (line 13), omitting the square root
  on $1 - o_{u, i}^2$ propagates to : as proved in
  `densityEst_raw_counterexample_m1_k1`, for $m = 1$, $k = 1$, Chebyshev zeros
  $o = (-\sqrt{3}/2, 0, \sqrt{3}/2) \in [-1, 1]^3$, exact Lebesgue quadrature weights
  $\mu = (4/9, 10/9, 4/9)$, and observation $z_0 = 0 \in [-1, 1]$, the point
  $(\psi, \rho) = (\log(6/7), \frac{6}{7}(1/16, 1, 1/16))$ is primal feasible for `densityEstNF`
  with `putinarMatricesRaw` and integrates to $1$ on $[-1, 1]$, yet its degree-$2$ Lagrange
  interpolant $f(x_1) = \frac{6}{7} - \frac{15}{14} x_1^2$ evaluates to $f(1) = -3/14 < 0$ on
  $[-1, 1]$, violating density nonnegativity in . Replacing
  `putinarMatricesRaw` by `putinarMatrices` guarantees valid nonnegative unit-integral polynomial
  densities (`densityEstNF_repaired_sound`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2005_01136

/-- Measurability of the unit hypercube `hypercubeSet m = [-1, 1]^m`. -/
theorem hypercubeSet_measurableSet (m : ℕ) : MeasurableSet (hypercubeSet m) :=
  (hypercubeSet_isCompact m).measurableSet

/-- Lebesgue volume `2 ^ m` of the unit hypercube `hypercubeSet m = [-1, 1]^m`. -/
theorem hypercubeSet_volume (m : ℕ) :
    MeasureTheory.volume (hypercubeSet m) = (2 : ENNReal) ^ m := by
  rw [hypercubeSet_eq_pi, MeasureTheory.volume_pi_pi]
  have h1 : MeasureTheory.volume (Set.Icc (-1 : ℝ) 1) = 2 := by
    rw [Real.volume_Icc]; norm_num
  simp [h1]

/-- Natural conic formulation of smooth polynomial density estimation on
$(\psi, \rho) \in \mathbb{R}^{1 + U}$: minimize $-\psi$ (maximizing $\psi$) subject to
$\langle \mu, \rho \rangle = 1$, $(\psi, 1, B \rho) \in \mathcal{K}_{\log}$, and
$\rho \in \mathcal{K}_{\mathrm{SOS}(P)}$. -/
noncomputable def densityEstNF {r U N : ℕ} (hN : 0 < N) {s : Fin r → ℕ}
    (P : ∀ l : Fin r, Matrix (Fin U) (Fin (s l)) ℝ)
    (μ : EuclideanSpace ℝ (Fin U))
    (B : Matrix (Fin N) (Fin U) ℝ) :
    ConicProgram (1 + U) 1 ((2 + N) + U) where
  c := pairVec (-1) 0
  A := pairVecCLM ((innerSL ℝ μ).comp (tailVecCLM U))
    (0 : EuclideanSpace ℝ (Fin (1 + U)) →L[ℝ] EuclideanSpace ℝ (Fin 0))
  b := pairVec 1 (0 : EuclideanSpace ℝ (Fin 0))
  G := appendCLM
    (tripleVecCLM (-headCoordCLM U) 0 (-(matMulVecCLM B).comp (tailVecCLM U)))
    (-tailVecCLM U)
  h := appendVec (tripleVec 0 1 0) 0
  K := prodProperCone (logCone N hN) (wsosCone P)

/-- Objective value of `densityEstNF` at `pairVec ψ ρ` equals `-ψ`. -/
theorem densityEstNF_primalObj {r U N : ℕ} (hN : 0 < N) {s : Fin r → ℕ}
    (P : ∀ l : Fin r, Matrix (Fin U) (Fin (s l)) ℝ)
    (μ : EuclideanSpace ℝ (Fin U)) (B : Matrix (Fin N) (Fin U) ℝ)
    (ψ : ℝ) (ρ : EuclideanSpace ℝ (Fin U)) :
    (densityEstNF hN P μ B).primalObj (pairVec ψ ρ) = -ψ := by
  change inner ℝ (pairVec (-1) 0) (pairVec ψ ρ) = -ψ
  rw [inner_pairVec, inner_zero_left, add_zero, neg_one_mul]

/-- Primal feasibility characterization for `pairVec ψ ρ` in `densityEstNF`:
$\langle \mu, \rho \rangle = 1$, strict positivity $(B \rho)_i > 0$ at all observations,
log-likelihood bound $\psi \le \sum_i \log((B \rho)_i)$, and
$\rho \in \mathcal{K}_{\mathrm{SOS}(P)}$. -/
theorem mem_primalFeasible_densityEstNF_iff {r U N : ℕ} (hN : 0 < N) {s : Fin r → ℕ}
    (P : ∀ l : Fin r, Matrix (Fin U) (Fin (s l)) ℝ)
    (μ : EuclideanSpace ℝ (Fin U)) (B : Matrix (Fin N) (Fin U) ℝ)
    (ψ : ℝ) (ρ : EuclideanSpace ℝ (Fin U)) :
    pairVec ψ ρ ∈ (densityEstNF hN P μ B).primalFeasible ↔
      inner ℝ μ ρ = 1 ∧
        (∀ i : Fin N, 0 < (B *ᵥ ρ.ofLp) i) ∧
        ψ ≤ ∑ i : Fin N, Real.log ((B *ᵥ ρ.ofLp) i) ∧
        ρ ∈ wsosCone P := by
  rw [ConicProgram.mem_primalFeasible_iff]
  change pairVec 1 (0 : EuclideanSpace ℝ (Fin 0)) -
        pairVec (inner ℝ μ (tailVec (pairVec ψ ρ))) (0 : EuclideanSpace ℝ (Fin 0)) = 0 ∧
      appendVec (tripleVec 0 1 0) 0 -
        appendVec
          (tripleVec (-headCoord (pairVec ψ ρ)) 0
            (-WithLp.toLp 2 (B *ᵥ (tailVec (pairVec ψ ρ)).ofLp)))
          (-tailVec (pairVec ψ ρ)) ∈
        prodProperCone (logCone N hN) (wsosCone P) ↔ _
  rw [headCoord_pairVec, tailVec_pairVec]
  have heq : pairVec 1 (0 : EuclideanSpace ℝ (Fin 0)) -
        pairVec (inner ℝ μ ρ) (0 : EuclideanSpace ℝ (Fin 0)) = 0 ↔ inner ℝ μ ρ = 1 := by
    rw [← pairVec_sub, sub_zero, ← pairVec_zero 0, pairVec_inj, sub_eq_zero, eq_comm]
    simp
  have hcone : appendVec (tripleVec 0 1 (0 : EuclideanSpace ℝ (Fin N)))
        (0 : EuclideanSpace ℝ (Fin U)) -
        appendVec (tripleVec (-ψ) 0 (-WithLp.toLp 2 (B *ᵥ ρ.ofLp))) (-ρ) =
      appendVec (tripleVec ψ 1 (WithLp.toLp 2 (B *ᵥ ρ.ofLp))) ρ := by
    rw [← appendVec_sub, ← tripleVec_sub, sub_neg_eq_add, zero_add, sub_zero,
      sub_neg_eq_add, zero_add, sub_neg_eq_add, zero_add]
  have hlog : tripleVec ψ 1 (WithLp.toLp 2 (B *ᵥ ρ.ofLp)) ∈ logCone N hN ↔
      (∀ i : Fin N, 0 < (B *ᵥ ρ.ofLp) i) ∧ ψ ≤ ∑ i : Fin N, Real.log ((B *ᵥ ρ.ofLp) i) := by
    rw [mem_logCone_iff, fstCoord_tripleVec, sndCoord_tripleVec, restVec_tripleVec]
    constructor
    · rintro (⟨_, hpos, hle⟩ | ⟨h10, _⟩)
      · refine ⟨hpos, hle.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
        rw [one_mul, div_one]
      · norm_num at h10
    · rintro ⟨hpos, hle⟩
      refine Or.inl ⟨zero_lt_one, hpos, hle.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
      rw [div_one, one_mul]
  rw [heq, hcone, mem_prodProperCone_iff, hlog]
  tauto

theorem densityEstNF_mem_primalFeasible_iff {r U N : ℕ} (hN : 0 < N) {s : Fin r → ℕ}
    (P : ∀ l : Fin r, Matrix (Fin U) (Fin (s l)) ℝ)
    (μ : EuclideanSpace ℝ (Fin U)) (B : Matrix (Fin N) (Fin U) ℝ)
    (x : EuclideanSpace ℝ (Fin (1 + U))) :
    x ∈ (densityEstNF hN P μ B).primalFeasible ↔
      inner ℝ μ (tailVec x) = 1 ∧
        (∀ i : Fin N, 0 < (B *ᵥ (tailVec x).ofLp) i) ∧
        headCoord x ≤ ∑ i : Fin N, Real.log ((B *ᵥ (tailVec x).ofLp) i) ∧
        tailVec x ∈ wsosCone P := by
  conv_lhs => rw [← pairVec_headCoord_tailVec x]
  exact mem_primalFeasible_densityEstNF_iff hN P μ B (headCoord x) (tailVec x)

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨MeasureTheory.integrable_zero _ _ _, MeasureTheory.integral_zero α ℝ⟩
  | insert a s ha ih =>
    obtain ⟨hint_s, hsum_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hint_a := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    exact ⟨hint_a.add hint_s, (MeasureTheory.integral_add hint_a hint_s).trans (by rw [hsum_s])⟩

private lemma integrableOn_mvPoly_hypercubeSet {m : ℕ} (p : MvPolynomial (Fin m) ℝ) :
    MeasureTheory.IntegrableOn (fun x : Fin m → ℝ ↦ MvPolynomial.eval x p) (hypercubeSet m) :=
  (MvPolynomial.continuous_eval p).continuousOn.integrableOn_compact (hypercubeSet_isCompact m)

private lemma integral_interpolant_eq_inner {m U : ℕ}
    (lagr : Fin U → MvPolynomial (Fin m) ℝ)
    {μ : EuclideanSpace ℝ (Fin U)}
    (hμ : ∀ u : Fin U, μ u = ∫ x in hypercubeSet m, MvPolynomial.eval x (lagr u))
    (ρ : EuclideanSpace ℝ (Fin U)) :
    ∫ x in hypercubeSet m, MvPolynomial.eval x (∑ u : Fin U, MvPolynomial.C (ρ u) * lagr u) =
      inner ℝ μ ρ := by
  have hfun : (fun x : Fin m → ℝ ↦
      MvPolynomial.eval x (∑ u : Fin U, MvPolynomial.C (ρ u) * lagr u)) =
      fun x : Fin m → ℝ ↦ ∑ u : Fin U, ρ u * MvPolynomial.eval x (lagr u) := by
    ext x; simp [map_sum, map_mul, MvPolynomial.eval_C]
  rw [hfun, (integrable_finset_sum_real Finset.univ fun u _ ↦
    (integrableOn_mvPoly_hypercubeSet (lagr u)).const_mul (ρ u)).2, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, ← hμ u, RCLike.inner_apply, conj_trivial]

/-- **Repaired Infinite-Dimensional Density Soundness Theorem**: when `P` is the repaired Putinar
matrix family `putinarMatrices g gtilde o`, `μ` stores the exact Lebesgue integrals of the Lagrange
basis over `hypercubeSet m`, and `B i u = eval (z i) (lagr u)`, every primal-feasible solution
`pairVec ψ ρ` of `densityEstNF` defines a degree-`≤ 2 * k` polynomial density
`f = ∑ u, C (ρ u) * lagr u` that is nonnegative on `hypercubeSet m`, integrates to `1` over
`hypercubeSet m`, is strictly positive at every observation `z i`, and satisfies
`ψ ≤ ∑ i, Real.log (eval (z i) f)`. -/
theorem densityEstNF_repaired_sound {m k U L Ltilde N : ℕ} (hk : 1 ≤ k) (hN : 0 < N)
    {o : Fin U → (Fin m → ℝ)} (ho : ∀ u : Fin U, o u ∈ hypercubeSet m)
    {g : Fin L → MvPolynomial (Fin m) ℝ} (hg : ∀ j : Fin L, (g j).totalDegree ≤ k)
    {gtilde : Fin Ltilde → MvPolynomial (Fin m) ℝ}
    (hgtilde : ∀ j : Fin Ltilde, (gtilde j).totalDegree ≤ k - 1)
    {lagr : Fin U → MvPolynomial (Fin m) ℝ} (hlagr : IsUnisolventLagrangeBasis (2 * k) o lagr)
    {μ : EuclideanSpace ℝ (Fin U)}
    (hμ : ∀ u : Fin U, μ u = ∫ x in hypercubeSet m, MvPolynomial.eval x (lagr u))
    {z : Fin N → (Fin m → ℝ)} {B : Matrix (Fin N) (Fin U) ℝ}
    (hB : ∀ (i : Fin N) (u : Fin U), B i u = MvPolynomial.eval (z i) (lagr u))
    {ψ : ℝ} {ρ : EuclideanSpace ℝ (Fin U)}
    (hfeas : pairVec ψ ρ ∈ (densityEstNF hN (putinarMatrices g gtilde o) μ B).primalFeasible) :
    let f : MvPolynomial (Fin m) ℝ := ∑ u : Fin U, MvPolynomial.C (ρ u) * lagr u
    f.totalDegree ≤ 2 * k ∧
      (∀ x ∈ hypercubeSet m, 0 ≤ MvPolynomial.eval x f) ∧
      (∫ x in hypercubeSet m, MvPolynomial.eval x f) = 1 ∧
      (∀ i : Fin N, 0 < MvPolynomial.eval (z i) f) ∧
      ψ ≤ ∑ i : Fin N, Real.log (MvPolynomial.eval (z i) f) := by
  dsimp only
  obtain ⟨hμρ, hpos, hlog, hwsos⟩ :=
    (mem_primalFeasible_densityEstNF_iff hN _ μ B ψ ρ).mp hfeas
  obtain ⟨hdeg, _, hnn⟩ := putinar_wsosCone_eval_nonneg hk ho hg hgtilde hlagr hwsos
  let f : MvPolynomial (Fin m) ℝ := ∑ u : Fin U, MvPolynomial.C (ρ u) * lagr u
  have heval_z : ∀ i : Fin N, (B *ᵥ ρ.ofLp) i = MvPolynomial.eval (z i) f := fun i ↦ by
    simp only [f, Matrix.mulVec, dotProduct, hB i, map_sum, map_mul, MvPolynomial.eval_C]
    exact Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
  refine ⟨hdeg, hnn, (integral_interpolant_eq_inner lagr hμ ρ).trans hμρ,
    fun i ↦ heval_z i ▸ hpos i, ?_⟩
  refine hlog.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [heval_z i]

/-- Concrete non-degenerate bivariate degree-`2` (`m = 2, k = 1, U = 6, L = 3, Ltilde = 1, N = 2`)
intended-domain witness on `hypercubeSet 2 = [-1, 1]^2` inhabiting all hypotheses of
`densityEstNF_repaired_sound` via the uniform polynomial density $f(x_0, x_1) = 1 / 4$. -/
theorem densityEst_witness_m2_k1 :
    ∃ (o : Fin 6 → (Fin 2 → ℝ))
      (lagr : Fin 6 → MvPolynomial (Fin 2) ℝ)
      (g : Fin 3 → MvPolynomial (Fin 2) ℝ)
      (gtilde : Fin 1 → MvPolynomial (Fin 2) ℝ)
      (μ : EuclideanSpace ℝ (Fin 6))
      (z : Fin 2 → (Fin 2 → ℝ))
      (B : Matrix (Fin 2) (Fin 6) ℝ)
      (ρ : EuclideanSpace ℝ (Fin 6)),
      (∀ u : Fin 6, o u ∈ hypercubeSet 2) ∧
      IsUnisolventLagrangeBasis 2 o lagr ∧
      (∀ u : Fin 6, μ u = ∫ x in hypercubeSet 2, MvPolynomial.eval x (lagr u)) ∧
      (∀ i : Fin 2, z i ∈ hypercubeSet 2) ∧
      pairVec (2 * Real.log (1 / 4)) ρ ∈
        (densityEstNF (by decide : 0 < 2) (putinarMatrices g gtilde o) μ B).primalFeasible ∧
      (∫ x in hypercubeSet 2,
        MvPolynomial.eval x (∑ u : Fin 6, MvPolynomial.C (ρ u) * lagr u)) = 1 ∧
      ∀ x ∈ hypercubeSet 2,
        0 ≤ MvPolynomial.eval x (∑ u : Fin 6, MvPolynomial.C (ρ u) * lagr u) := by
  have h6 : (2 + 2).choose 2 = 6 := by decide
  obtain ⟨o, lagr, ho, hlagr⟩ := h6 ▸ exists_unisolventLagrangeBasis 2 2
  let g : Fin 3 → MvPolynomial (Fin 2) ℝ := ![1, MvPolynomial.X 0, MvPolynomial.X 1]
  have hg : ∀ j : Fin 3, (g j).totalDegree ≤ 1 := fun j ↦ by
    fin_cases j <;> simp [g, MvPolynomial.totalDegree_X]
  let gtilde : Fin 1 → MvPolynomial (Fin 2) ℝ := ![1]
  have hgtilde : ∀ j : Fin 1, (gtilde j).totalDegree ≤ 0 := fun j ↦ by
    fin_cases j; simp [gtilde]
  let μ : EuclideanSpace ℝ (Fin 6) :=
    WithLp.toLp 2 fun u ↦ ∫ x in hypercubeSet 2, MvPolynomial.eval x (lagr u)
  let z : Fin 2 → (Fin 2 → ℝ) := ![![0, 0], ![1 / 2, -1 / 2]]
  have hz : ∀ i : Fin 2, z i ∈ hypercubeSet 2 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [z] <;> norm_num
  let B : Matrix (Fin 2) (Fin 6) ℝ := Matrix.of fun i u ↦ MvPolynomial.eval (z i) (lagr u)
  let ρ : EuclideanSpace ℝ (Fin 6) := (1 / 4 : ℝ) • onesVec 6
  have hf_eq : (∑ u : Fin 6, MvPolynomial.C (ρ u) * lagr u) = MvPolynomial.C (1 / 4 : ℝ) := by
    have hρ : ∀ u : Fin 6, ρ u = 1 / 4 := fun u ↦ by simp [ρ]
    simp_rw [hρ, ← Finset.mul_sum, hlagr.sum_lagr_eq_one, mul_one]
  have hint_one : (∫ x in hypercubeSet 2,
      MvPolynomial.eval x (∑ u : Fin 6, MvPolynomial.C (ρ u) * lagr u)) = 1 := by
    rw [hf_eq]
    simp only [MvPolynomial.eval_C, MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def,
      hypercubeSet_volume 2, smul_eq_mul]
    norm_num
  have hμρ : inner ℝ μ ρ = 1 :=
    (integral_interpolant_eq_inner lagr (fun _ ↦ rfl) ρ).symm.trans hint_one
  have hBρ : ∀ i : Fin 2, (B *ᵥ ρ.ofLp) i = 1 / 4 := fun i ↦ by
    have hsum : (B *ᵥ ρ.ofLp) i =
        MvPolynomial.eval (z i) (∑ u : Fin 6, MvPolynomial.C (ρ u) * lagr u) := by
      simp only [B, Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum, map_mul,
        MvPolynomial.eval_C]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hsum, hf_eq, MvPolynomial.eval_C]
  have hwsos : ρ ∈ wsosCone (putinarMatrices g gtilde o) := by
    let Θ : ∀ l : Fin 3, Matrix (Fin (putinarColSizes 2 3 1 l))
        (Fin (putinarColSizes 2 3 1 l)) ℝ :=
      Fin.cases (Matrix.diagonal ![1 / 4, 0, 0]) (fun _ ↦ 0)
    refine mem_wsosCone_iff.mpr ⟨Θ, Fin.forall_fin_succ.mpr
      ⟨Matrix.PosSemidef.diagonal (fun j ↦ by fin_cases j <;> simp),
        fun _ ↦ Matrix.PosSemidef.zero⟩, fun u ↦ ?_⟩
    rw [Fin.sum_univ_succ]
    have htail : (∑ i : Fin 2,
        (putinarMatrices g gtilde o i.succ * Θ i.succ *
          (putinarMatrices g gtilde o i.succ)ᵀ) u u) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        let Pᵢ : Matrix (Fin 6) (Fin 1) ℝ := putinarMatrices g gtilde o i.succ
        change (Pᵢ * (0 : Matrix (Fin 1) (Fin 1) ℝ) * Pᵢᵀ) u u = 0
        rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
    rw [htail, add_zero]
    let P₀ : Matrix (Fin 6) (Fin 3) ℝ := putinarMatrices g gtilde o 0
    have hdiag0 : (P₀ * Matrix.diagonal ![(1 / 4 : ℝ), 0, 0] * P₀ᵀ) u u =
        (1 / 4 : ℝ) * P₀ u 0 * P₀ u 0 := by
      have hc2 : (![(1 / 4 : ℝ), 0, 0] : Fin 3 → ℝ) 2 = 0 := rfl
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        Fin.sum_univ_three, Fin.isValue, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        hc2, zero_ne_one, Fin.reduceEq, mul_zero, zero_mul, add_zero]
      ring
    change ρ u = (P₀ * Matrix.diagonal ![(1 / 4 : ℝ), 0, 0] * P₀ᵀ) u u
    rw [hdiag0]
    simp [ρ, P₀, g]
  have hfeas : pairVec (2 * Real.log (1 / 4)) ρ ∈
      (densityEstNF (by decide : 0 < 2) (putinarMatrices g gtilde o) μ B).primalFeasible := by
    rw [mem_primalFeasible_densityEstNF_iff]
    refine ⟨hμρ, fun i ↦ by rw [hBρ i]; norm_num, ?_, hwsos⟩
    rw [Fin.sum_univ_two, hBρ 0, hBρ 1]; linarith
  have hsound := densityEstNF_repaired_sound (le_rfl : 1 ≤ 1) (by decide : 0 < 2) ho hg hgtilde
    hlagr (fun _ ↦ rfl) (fun _ _ ↦ rfl) hfeas
  exact ⟨o, lagr, g, gtilde, μ, z, B, ρ, ho, hlagr, fun _ ↦ rfl, hz, hfeas, hsound.2.2.1,
    hsound.2.1⟩

/-- Standard-cone extended formulation of `densityEstNF` built from the repaired exponential-cone
`logConeEF N hN` and the positive-semidefinite `wsosConeEF P`. -/
noncomputable def densityEstEF {r U N : ℕ} (hN : 0 < N) {s : Fin r → ℕ}
    (P : ∀ l : Fin r, Matrix (Fin U) (Fin (s l)) ℝ)
    (μ : EuclideanSpace ℝ (Fin U))
    (B : Matrix (Fin N) (Fin U) ℝ) :
    ConicProgram ((1 + U) + (N + ∑ l : Fin r, sdim (s l)))
      (1 + (0 + U)) ((1 + 3 * N) + ∑ l : Fin r, sdim (s l)) :=
  (densityEstNF hN P μ B).toExtended ((logConeEF N hN).prod (wsosConeEF P))

@[simp] theorem densityEstEF_primalOptVal {r U N : ℕ} (hN : 0 < N) {s : Fin r → ℕ}
    (P : ∀ l : Fin r, Matrix (Fin U) (Fin (s l)) ℝ)
    (μ : EuclideanSpace ℝ (Fin U))
    (B : Matrix (Fin N) (Fin U) ℝ) :
    (densityEstEF hN P μ B).primalOptVal = (densityEstNF hN P μ B).primalOptVal :=
  ConicProgram.primalOptVal_toExtended _ _

/-- Exact natural-versus-extended formulation dimension and barrier-parameter identities for smooth
density estimation with sample size $N = 500$:
$p = 1$, $\bar{p} = n = 1 + U$, $q = 501 + n$, $\bar{q} = 1001 + \bar{n} - n$, and
$\bar{\nu} = 999 + \nu$. -/
theorem densityEst_formStats_identities (U r : ℕ) (s : Fin r → ℕ) :
    let N := 500
    let n := 1 + U
    let p := 1
    let q := (2 + N) + U
    let stLog := logConeStats N
    let stSos := wsosConeStats U r s
    let ν := stLog.ν + stSos.ν
    let νBar := stLog.νBar + stSos.νBar
    let nBar := n + (stLog.nAux + stSos.nAux)
    let pBar := p + (stLog.pAux + stSos.pAux)
    let qBar := stLog.qBar + stSos.qBar
    p = 1 ∧
      pBar = n ∧
      q = 501 + n ∧
      qBar = 1001 + nBar - n ∧
      νBar = 999 + ν := by
  dsimp only
  rw [logConeStats_def, wsosConeStats_def]
  dsimp only
  omega

/-- Concrete formulation-statistics verification for univariate degree-`250` density estimation
(`m = 1, k = 125, 2k = 250, N = 500`): $\nu = 753$, $n = 252$, and $\bar{n} = 16628$. -/
theorem densityEst_benchmark_m1_2k250 :
    let m := 1
    let k := 125
    let N := 500
    let U := putinarU m k
    let s := putinarColSizes m (putinarL m k) (putinarLtilde m k)
    let stLog := logConeStats N
    let stSos := wsosConeStats U (m + 1) s
    stLog.ν + stSos.ν = 753 ∧
      1 + U = 252 ∧
      (1 + U) + (stLog.nAux + stSos.nAux) = 16628 := by
  dsimp only
  rw [logConeStats_def, wsosConeStats_def, putinarU_def, putinarL_def, putinarLtilde_def,
    putinarColSizes_def]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cases_zero, Fin.cases_succ, sdim_def,
    Nat.choose_one_right]
  norm_num

/-- Concrete formulation-statistics verification for bivariate degree-`20` density estimation
(`m = 2, k = 10, 2k = 20, N = 500`): $\nu = 678$, $n = 232$, and $\bar{n} = 6023$. -/
theorem densityEst_benchmark_m2_2k20 :
    let m := 2
    let k := 10
    let N := 500
    let U := putinarU m k
    let s := putinarColSizes m (putinarL m k) (putinarLtilde m k)
    let stLog := logConeStats N
    let stSos := wsosConeStats U (m + 1) s
    stLog.ν + stSos.ν = 678 ∧
      1 + U = 232 ∧
      (1 + U) + (stLog.nAux + stSos.nAux) = 6023 := by
  dsimp only
  rw [logConeStats_def, wsosConeStats_def, putinarU_def, putinarL_def, putinarLtilde_def,
    putinarColSizes_def]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cases_zero, Fin.cases_succ, sdim_def]
  decide

/-- Exact Lebesgue quadrature weights $\mu = (4/9, 10/9, 4/9)$ of `polyminChebLagr_m1_k1` over
`hypercubeSet 1`. -/
noncomputable def densityEstQuadWeights_m1_k1 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![4 / 9, 10 / 9, 4 / 9]

private lemma integral_hypercubeSet_one (F : (Fin 1 → ℝ) → ℝ) :
    ∫ x in hypercubeSet 1, F x = ∫ t in (-1 : ℝ)..1, F (fun _ ↦ t) := by
  let g : ℝ → ℝ := fun t ↦ F (fun _ ↦ t)
  have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Icc (-1 : ℝ) 1 = hypercubeSet 1 := by
    ext x
    simp only [Set.mem_preimage, MeasurableEquiv.funUnique_apply, hypercubeSet_mem_iff]
    exact ⟨fun h i ↦ by rw [Subsingleton.elim i 0]; exact h, fun h ↦ h 0⟩
  have hcomp : (fun x : Fin 1 → ℝ ↦ g (MeasurableEquiv.funUnique (Fin 1) ℝ x)) = F := by
    ext x
    change F (fun _ ↦ x 0) = F x
    exact congrArg F (funext fun i ↦ by rw [Subsingleton.elim i 0])
  have heq := (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) g (Set.Icc (-1 : ℝ) 1)
  rw [hpre, hcomp] at heq
  exact heq.trans (by
    rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)])

private lemma intervalIntegral_quad (c₀ c₁ c₂ : ℝ) :
    (∫ t in (-1 : ℝ)..1, (c₀ + c₁ * t + c₂ * t ^ 2)) = 2 * c₀ + (2 / 3) * c₂ := by
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ c₀) MeasureTheory.volume (-1) 1 :=
    intervalIntegrable_const
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ c₁ * t) MeasureTheory.volume (-1) 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ c₂ * t ^ 2) MeasureTheory.volume (-1) 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi0.add hi1) hi2, intervalIntegral.integral_add hi0 hi1,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  norm_num; ring

/-- Verification that `densityEstQuadWeights_m1_k1` equals the exact Lebesgue integral of each
Lagrange basis polynomial `polyminChebLagr_m1_k1 u` over `hypercubeSet 1`. -/
theorem densityEstQuadWeights_m1_k1_eq_integral :
    ∀ u : Fin 3, densityEstQuadWeights_m1_k1 u =
      ∫ x in hypercubeSet 1, MvPolynomial.eval x (polyminChebLagr_m1_k1 u) := by
  intro u
  fin_cases u
  · change densityEstQuadWeights_m1_k1 0 =
        ∫ x in hypercubeSet 1, MvPolynomial.eval x (polyminChebLagr_m1_k1 0)
    rw [integral_hypercubeSet_one]
    have h0 : polyminChebLagr_m1_k1 0 = MvPolynomial.C (2 / 3 : ℝ) * MvPolynomial.X 0 ^ 2 -
        MvPolynomial.C (Real.sqrt 3 / 3) * MvPolynomial.X 0 := rfl
    rw [h0]
    simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hrew : (fun t : ℝ ↦ (2 / 3 : ℝ) * t ^ 2 - Real.sqrt 3 / 3 * t) =
        fun t : ℝ ↦ 0 + (-Real.sqrt 3 / 3) * t + (2 / 3) * t ^ 2 := by ext t; ring
    rw [hrew, intervalIntegral_quad]
    change (4 / 9 : ℝ) = _
    norm_num
  · change densityEstQuadWeights_m1_k1 1 =
        ∫ x in hypercubeSet 1, MvPolynomial.eval x (polyminChebLagr_m1_k1 1)
    rw [integral_hypercubeSet_one]
    have h1 : polyminChebLagr_m1_k1 1 = 1 - MvPolynomial.C (4 / 3 : ℝ) * MvPolynomial.X 0 ^ 2 := rfl
    rw [h1]
    simp only [map_sub, map_one, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hrew : (fun t : ℝ ↦ (1 : ℝ) - (4 / 3 : ℝ) * t ^ 2) =
        fun t : ℝ ↦ 1 + 0 * t + (-4 / 3) * t ^ 2 := by ext t; ring
    rw [hrew, intervalIntegral_quad]
    change (10 / 9 : ℝ) = _
    norm_num
  · change densityEstQuadWeights_m1_k1 2 =
        ∫ x in hypercubeSet 1, MvPolynomial.eval x (polyminChebLagr_m1_k1 2)
    rw [integral_hypercubeSet_one]
    have h2 : polyminChebLagr_m1_k1 2 = MvPolynomial.C (2 / 3 : ℝ) * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C (Real.sqrt 3 / 3) * MvPolynomial.X 0 := rfl
    rw [h2]
    simp only [map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hrew : (fun t : ℝ ↦ (2 / 3 : ℝ) * t ^ 2 + Real.sqrt 3 / 3 * t) =
        fun t : ℝ ↦ 0 + (Real.sqrt 3 / 3) * t + (2 / 3) * t ^ 2 := by ext t; ring
    rw [hrew, intervalIntegral_quad]
    change (4 / 9 : ℝ) = _
    norm_num

/-- **Inherited Un-Square-Rooted Putinar Matrix Counterexample for Smooth Density Estimation**
(`m = 1, k = 1, N = 1`): for the Chebyshev nodes $o = (-\sqrt{3}/2, 0, \sqrt{3}/2) \in [-1, 1]^3$,
exact quadrature weights $\mu = (4/9, 10/9, 4/9)$, and observation $z_0 = 0 \in [-1, 1]$, the pair
$(\log(6/7), \frac{6}{7}(1/16, 1, 1/16))$ is primal feasible for `densityEstNF` with
`putinarMatricesRaw` and its degree-$2$ interpolant $f = \sum_u \rho_u \ell_u$ integrates to $1$ on
`hypercubeSet 1`, yet $f(1) = -3/14 < 0$ on `hypercubeSet 1`. -/
theorem densityEst_raw_counterexample_m1_k1 :
    let o := polyminChebNodes_m1_k1
    let g := polyminChebBasisG_m1_k1
    let gtilde := polyminChebBasisGtilde_m1_k1
    let lagr := polyminChebLagr_m1_k1
    let Praw := putinarMatricesRaw g gtilde o
    let μ := densityEstQuadWeights_m1_k1
    let z : Fin 1 → (Fin 1 → ℝ) := fun _ _ ↦ 0
    let B : Matrix (Fin 1) (Fin 3) ℝ :=
      Matrix.of fun i u ↦ MvPolynomial.eval (z i) (lagr u)
    let ρ : EuclideanSpace ℝ (Fin 3) :=
      (6 / 7 : ℝ) • WithLp.toLp 2 ![1 / 16, 1, 1 / 16]
    let ψ : ℝ := Real.log (6 / 7)
    let f : MvPolynomial (Fin 1) ℝ := ∑ u : Fin 3, MvPolynomial.C (ρ u) * lagr u
    let xStar : Fin 1 → ℝ := fun _ ↦ 1
    (∀ u : Fin 3, o u ∈ hypercubeSet 1) ∧
      IsUnisolventLagrangeBasis 2 o lagr ∧
      (∀ u : Fin 3, μ u = ∫ x in hypercubeSet 1, MvPolynomial.eval x (lagr u)) ∧
      (∀ i : Fin 1, z i ∈ hypercubeSet 1) ∧
      pairVec ψ ρ ∈ (densityEstNF zero_lt_one Praw μ B).primalFeasible ∧
      (∫ x in hypercubeSet 1, MvPolynomial.eval x f) = 1 ∧
      xStar ∈ hypercubeSet 1 ∧
      MvPolynomial.eval xStar f = -3 / 14 ∧
      MvPolynomial.eval xStar f < 0 := by
  dsimp only
  obtain ⟨ho, _, _, hlagr⟩ := polyminCheb_m1_k1_standing_assumptions
  let o := polyminChebNodes_m1_k1
  let g := polyminChebBasisG_m1_k1
  let gtilde := polyminChebBasisGtilde_m1_k1
  let lagr := polyminChebLagr_m1_k1
  let Praw := putinarMatricesRaw g gtilde o
  let μ := densityEstQuadWeights_m1_k1
  let z : Fin 1 → (Fin 1 → ℝ) := fun _ _ ↦ 0
  let B : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun i u ↦ MvPolynomial.eval (z i) (lagr u)
  let ρ : EuclideanSpace ℝ (Fin 3) := (6 / 7 : ℝ) • WithLp.toLp 2 ![1 / 16, 1, 1 / 16]
  let ψ : ℝ := Real.log (6 / 7)
  let f : MvPolynomial (Fin 1) ℝ := ∑ u : Fin 3, MvPolynomial.C (ρ u) * lagr u
  let xStar : Fin 1 → ℝ := fun _ ↦ 1
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hμ : ∀ u : Fin 3, μ u = ∫ x in hypercubeSet 1, MvPolynomial.eval x (lagr u) :=
    densityEstQuadWeights_m1_k1_eq_integral
  have hz : ∀ i : Fin 1, z i ∈ hypercubeSet 1 := fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  have hxStar : xStar ∈ hypercubeSet 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hμρ : inner ℝ μ ρ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    change (6 / 7 * (1 / 16 : ℝ)) * (4 / 9) + (6 / 7 * 1) * (10 / 9) +
      (6 / 7 * (1 / 16)) * (4 / 9) = 1
    norm_num
  have hBρ : (B *ᵥ ρ.ofLp) 0 = 6 / 7 := by
    have hz_eq : z 0 = o 1 := by ext i; rw [Subsingleton.elim i 0]; rfl
    have hev0 : MvPolynomial.eval (z 0) (lagr 0) = 0 := by rw [hz_eq, hlagr.2.1 1 0]; norm_num
    have hev1 : MvPolynomial.eval (z 0) (lagr 1) = 1 := by rw [hz_eq, hlagr.2.1 1 1]; norm_num
    have hev2 : MvPolynomial.eval (z 0) (lagr 2) = 0 := by rw [hz_eq, hlagr.2.1 1 2]; norm_num
    simp only [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, hev0, hev1, hev2]
    change 0 * (6 / 7 * (1 / 16 : ℝ)) + 1 * (6 / 7 * 1) + 0 * (6 / 7 * (1 / 16)) = 6 / 7
    norm_num
  have hwsos : ρ ∈ wsosCone Praw := by
    let i1 : Fin 1 := 0
    let j0 : Fin (putinarColSizes 1 2 1 i1.succ) := ⟨0, by decide⟩
    let Θ : ∀ l : Fin 2, Matrix (Fin (putinarColSizes 1 2 1 l))
        (Fin (putinarColSizes 1 2 1 l)) ℝ :=
      Fin.cases 0 (fun _ ↦ Matrix.diagonal ![(6 / 7 : ℝ)])
    refine mem_wsosCone_iff.mpr ⟨Θ, Fin.forall_fin_succ.mpr ⟨Matrix.PosSemidef.zero,
      fun _ ↦ Matrix.PosSemidef.diagonal (fun j ↦ by fin_cases j; simp; norm_num)⟩, ?_⟩
    intro u
    have hdiag1 : (∑ l : Fin 2, (Praw l * Θ l * (Praw l)ᵀ) u u) =
        (6 / 7 : ℝ) * Praw i1.succ u j0 * Praw i1.succ u j0 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_one]
      simp only [Θ, Fin.cases_zero, Fin.cases_succ, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.zero_apply, zero_add]
      let P₁ : Matrix (Fin 3) (Fin 1) ℝ := Praw i1.succ
      change (P₁ * Matrix.diagonal ![(6 / 7 : ℝ)] * P₁ᵀ) u u = (6 / 7 : ℝ) * P₁ u 0 * P₁ u 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_one,
        ↓reduceIte, Matrix.cons_val_zero]
      ring
    rw [hdiag1]
    fin_cases u
    · change ρ.ofLp 0 = (6 / 7 : ℝ) *
        (MvPolynomial.eval (o 0) (gtilde 0) * (1 - (o 0 0) ^ 2)) *
        (MvPolynomial.eval (o 0) (gtilde 0) * (1 - (o 0 0) ^ 2))
      have ho0 : o 0 0 = -Real.sqrt 3 / 2 := rfl
      have hg0 : gtilde 0 = 1 := rfl
      rw [ho0, hg0, map_one, one_mul]
      have hsq : (-Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 := by ring
      rw [hsq, hsq3]
      change (6 / 7 : ℝ) * (1 / 16) = 6 / 7 * (1 - 3 / 4) * (1 - 3 / 4)
      norm_num
    · change ρ.ofLp 1 = (6 / 7 : ℝ) *
        (MvPolynomial.eval (o 1) (gtilde 0) * (1 - (o 1 0) ^ 2)) *
        (MvPolynomial.eval (o 1) (gtilde 0) * (1 - (o 1 0) ^ 2))
      have ho1 : o 1 0 = 0 := rfl
      have hg0 : gtilde 0 = 1 := rfl
      rw [ho1, hg0, map_one, one_mul]
      change (6 / 7 : ℝ) * 1 = 6 / 7 * (1 - 0 ^ 2) * (1 - 0 ^ 2)
      norm_num
    · change ρ.ofLp 2 = (6 / 7 : ℝ) *
        (MvPolynomial.eval (o 2) (gtilde 0) * (1 - (o 2 0) ^ 2)) *
        (MvPolynomial.eval (o 2) (gtilde 0) * (1 - (o 2 0) ^ 2))
      have ho2 : o 2 0 = Real.sqrt 3 / 2 := rfl
      have hg0 : gtilde 0 = 1 := rfl
      rw [ho2, hg0, map_one, one_mul]
      have hsq : (Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 := by ring
      rw [hsq, hsq3]
      change (6 / 7 : ℝ) * (1 / 16) = 6 / 7 * (1 - 3 / 4) * (1 - 3 / 4)
      norm_num
  have hfeas : pairVec ψ ρ ∈ (densityEstNF zero_lt_one Praw μ B).primalFeasible := by
    rw [mem_primalFeasible_densityEstNF_iff]
    refine ⟨hμρ, Fin.forall_fin_one.mpr ?_, ?_, hwsos⟩
    · rw [hBρ]; norm_num
    · rw [Fin.sum_univ_one, hBρ]
  have hint : (∫ x in hypercubeSet 1, MvPolynomial.eval x f) = 1 :=
    (integral_interpolant_eq_inner lagr hμ ρ).trans hμρ
  have hevalStar : MvPolynomial.eval xStar f = -3 / 14 := by
    have hl0 : lagr 0 = MvPolynomial.C (2 / 3 : ℝ) * MvPolynomial.X 0 ^ 2 -
        MvPolynomial.C (Real.sqrt 3 / 3) * MvPolynomial.X 0 := rfl
    have hl1 : lagr 1 = 1 - MvPolynomial.C (4 / 3 : ℝ) * MvPolynomial.X 0 ^ 2 := rfl
    have hl2 : lagr 2 = MvPolynomial.C (2 / 3 : ℝ) * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C (Real.sqrt 3 / 3) * MvPolynomial.X 0 := rfl
    simp only [f, xStar, Fin.sum_univ_three, map_add, map_mul, MvPolynomial.eval_C, hl0, hl1, hl2,
      map_sub, map_one, map_pow, MvPolynomial.eval_X]
    change (6 / 7 * (1 / 16 : ℝ)) * (2 / 3 * 1 ^ 2 - Real.sqrt 3 / 3 * 1) +
        (6 / 7 * 1) * (1 - 4 / 3 * 1 ^ 2) +
        (6 / 7 * (1 / 16)) * (2 / 3 * 1 ^ 2 + Real.sqrt 3 / 3 * 1) = -3 / 14
    ring
  exact ⟨ho, hlagr, hμ, hz, hfeas, hint, hxStar, hevalStar, by linarith⟩

end Papers.arxiv_2005_01136
