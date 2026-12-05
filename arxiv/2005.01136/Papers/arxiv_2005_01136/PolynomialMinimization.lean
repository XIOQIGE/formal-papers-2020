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

public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import Papers.arxiv_2005_01136.MatrixApplications
public import Papers.arxiv_2005_01136.WeightedSOSCones

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Multivariate Polynomial Minimization and Putinar Hypercube Interpolant Bases

This module formalizes under standard Lean axioms the interpolant-basis Putinar weighted
sum-of-squares (WSOS) infrastructure over the unit hypercube $\mathcal{D} = [-1, 1]^m$ and the
global multivariate polynomial minimization formulations from Coey, Kapelevich, and Vielma,
*Solving natural conic formulations with Hypatia.jl* (`arXiv:2005.01136`, Subsection 5.5):

1. **Unit hypercube, bounded-degree dimensions, Putinar matrices, and Lagrange unisolvence**:
   `hypercubeSet`, `convex_hypercubeSet`, `putinarU`, `putinarL`, `putinarLtilde` (proved equal to
   the cardinalities of `Optimization.SumOfSquares.BoundedDegreeIndex (Fin m)` at degrees `2 * k`,
   `k`, and `k - 1`), both the repaired Putinar weight-matrix family `putinarMatrices` (using
   $\sqrt{1 - o_{u, i}^2}$) and the literal printed matrix family `putinarMatricesRaw` (using
   $1 - o_{u, i}^2$), Lagrange unisolvence `IsUnisolventLagrangeBasis` together with general
   dimension-based unisolvence `isUnisolventLagrangeBasis_of_card_eq` and multivariate existence
   `exists_unisolventLagrangeBasis` on `[-1, 1]^m` for all `(m, d)`, and the fundamental repaired
   nonnegativity theorem `putinar_wsosCone_eval_nonneg` on `MvPolynomial (Fin m) ℝ`.
2. **Polynomial minimization (`polyminNF`, `polyminEF`)**: natural dual-WSOS conic formulation and
   standard-cone PSD extended formulation, formulation-statistics identities and concrete benchmark
   verifications, point-evaluation primal feasibility `polyminEvalVec_mem_primalFeasible`, global
   lower-bound soundness `polyminNF_repaired_le_eval` (together with primal-optimal and
   dual-feasible lower bounds and a bivariate `m = 2, k = 2` intended-domain witness), and the exact
   univariate quadratic Chebyshev counterexample `polymin_raw_counterexample_m1_k1` paired with
   `polymin_repaired_exact_m1_k1`.

## Main declarations

- `Papers.arxiv_2005_01136.hypercubeSet`, `Papers.arxiv_2005_01136.convex_hypercubeSet`,
  `Papers.arxiv_2005_01136.putinarU`, `Papers.arxiv_2005_01136.putinarL`,
  `Papers.arxiv_2005_01136.putinarLtilde`,
  `Papers.arxiv_2005_01136.putinarU_eq_card_boundedDegreeIndex`,
  `Papers.arxiv_2005_01136.putinarL_eq_card_boundedDegreeIndex`,
  `Papers.arxiv_2005_01136.putinarLtilde_eq_card_boundedDegreeIndex`,
  `Papers.arxiv_2005_01136.putinarColSizes`, `Papers.arxiv_2005_01136.putinarMatrices`,
  `Papers.arxiv_2005_01136.putinarMatricesRaw`,
  `Papers.arxiv_2005_01136.IsUnisolventLagrangeBasis`,
  `Papers.arxiv_2005_01136.isUnisolventLagrangeBasis_of_card_eq`,
  `Papers.arxiv_2005_01136.exists_unisolventLagrangeBasis`,
  `Papers.arxiv_2005_01136.putinar_wsosCone_eval_nonneg`.
- `Papers.arxiv_2005_01136.polyminNF`, `Papers.arxiv_2005_01136.polyminEF`,
  `Papers.arxiv_2005_01136.polymin_formStats_identities`,
  `Papers.arxiv_2005_01136.polymin_benchmark_m1_k100`,
  `Papers.arxiv_2005_01136.polymin_benchmark_m2_k15`,
  `Papers.arxiv_2005_01136.polyminEvalVec`,
  `Papers.arxiv_2005_01136.polyminEvalVec_mem_primalFeasible`,
  `Papers.arxiv_2005_01136.polyminNF_repaired_le_eval`,
  `Papers.arxiv_2005_01136.polyminNF_repaired_isPrimalOptimal_le_eval`,
  `Papers.arxiv_2005_01136.polyminNF_repaired_dualObj_le_eval`,
  `Papers.arxiv_2005_01136.polymin_witness_m2_k2`,
  `Papers.arxiv_2005_01136.polymin_raw_counterexample_m1_k1`,
  `Papers.arxiv_2005_01136.polymin_repaired_exact_m1_k1`.

## Source correspondence

- `sections/testing/polymin.tex` (, ,
  , lines 1–37) and `tables/polymin.tex`:
  `hypercubeSet`, `putinarU`, `putinarL`, `putinarLtilde`, `putinarColSizes`, `putinarMatrices`,
  `putinarMatricesRaw`, `IsUnisolventLagrangeBasis`, `exists_unisolventLagrangeBasis`,
  `putinar_wsosCone_eval_nonneg`, `polyminNF`, `polyminEF`, `polymin_formStats_identities`,
  `polymin_benchmark_m1_k100`, `polymin_benchmark_m2_k15`, `polyminEvalVec_mem_primalFeasible`,
  `polyminNF_repaired_le_eval`, `polymin_raw_counterexample_m1_k1`, `polymin_repaired_exact_m1_k1`.

## Formalization Notes

- In `sections/testing/polymin.tex` (line 13, `arXiv:2005.01136`), the Putinar weight matrix for
  the box factors $1 - x_i^2$ on $\mathcal{D} = [-1, 1]^m$ is written as
  $(P_{1 + i})_{u, j} = g_j(o_u)(1 - o_{u, i}^2)$ instead of
  $(P_{1 + i})_{u, j} = g_j(o_u)\sqrt{1 - o_{u, i}^2}$ (compare Papp and Yıldız, *Sum-of-squares
  optimization without semidefinite programming*, SIAM J. Optim. 29(1), 2019, Section 3). Because
  $\mathcal{K}_{\mathrm{SOS}(P)}$ forms diagonal entries of $P_l \Theta_l P_l^\top$, omitting the
  square root squares the weight a second time and represents polynomials of the form
  $\sigma_0(x) + \sum_{i=1}^m (1 - x_i^2)^2 \sigma_i(x)$ (which have degree up to $2k + 2$ rather
  than $2k$, so node evaluations at $U = \binom{m + 2k}{m}$ points no longer determine the degree
  $2k$ interpolant's sign on $[-1, 1]^m$). As proved in `polymin_raw_counterexample_m1_k1`, for
  $m = 1$, $k = 1$, Chebyshev zeros $o = (-\sqrt{3}/2, 0, \sqrt{3}/2) \in [-1, 1]^3$, Chebyshev
  basis $g = (1, x_1)$ and $\tilde{g} = (1)$, and $f(x_1) = -x_1^2$ ($\min_{x \in [-1, 1]} f(x) =
  f(1) = -1$),  with `putinarMatricesRaw` has exact optimal value
  $-4/5 > -1 = f(1)$. Replacing $1 - o_{u,i}^2$ by $\sqrt{1 - o_{u,i}^2}$ (`putinarMatrices`)
  restores the global lower bound for all $m, k \ge 1$ (`polyminNF_repaired_le_eval`) and recovers
  the exact value $-1$ on the same instance (`polymin_repaired_exact_m1_k1`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2005_01136

/-! ### 1. Unit hypercube, Putinar dimensions, weight matrices, and Lagrange unisolvence -/

/-- The $m$-dimensional unit hypercube $\mathcal{D} = [-1, 1]^m \subset \mathbb{R}^m$. -/
def hypercubeSet (m : ℕ) : Set (Fin m → ℝ) :=
  {x | ∀ i : Fin m, x i ∈ Set.Icc (-1 : ℝ) 1}

lemma hypercubeSet_def (m : ℕ) :
    hypercubeSet m = {x | ∀ i : Fin m, x i ∈ Set.Icc (-1 : ℝ) 1} := rfl

@[simp, grind =] lemma hypercubeSet_mem_iff {m : ℕ} {x : Fin m → ℝ} :
    x ∈ hypercubeSet m ↔ ∀ i : Fin m, x i ∈ Set.Icc (-1 : ℝ) 1 := .rfl

/-- The hypercube domain $[-1, 1]^m$ is convex for every dimension $m$. -/
theorem convex_hypercubeSet (m : ℕ) : Convex ℝ (hypercubeSet m) :=
  fun _ hx _ hy _ _ ha hb hab i ↦ convex_Icc (-1 : ℝ) 1 (hx i) (hy i) ha hb hab

theorem hypercubeSet_eq_pi (m : ℕ) :
    hypercubeSet m = Set.univ.pi fun _ : Fin m ↦ Set.Icc (-1 : ℝ) 1 := by
  ext x; simp only [hypercubeSet_mem_iff, Set.mem_pi, Set.mem_univ, forall_true_left]

theorem hypercubeSet_isCompact (m : ℕ) : IsCompact (hypercubeSet m) := by
  rw [hypercubeSet_eq_pi]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem hypercubeSet_zero_mem (m : ℕ) : (0 : Fin m → ℝ) ∈ hypercubeSet m :=
  fun _ ↦ ⟨by norm_num, by norm_num⟩

theorem hypercubeSet_sub_sq_nonneg {m : ℕ} {x : Fin m → ℝ} (hx : x ∈ hypercubeSet m)
    (i : Fin m) : 0 ≤ 1 - x i ^ 2 := by
  obtain ⟨hlo, hhi⟩ := hx i
  nlinarith

/-- Combinatorial dimension $U = \binom{m + 2k}{m}$ of $m$-variate polynomials of total degree at
most $2k$. -/
def putinarU (m k : ℕ) : ℕ := (m + 2 * k).choose m

lemma putinarU_def (m k : ℕ) : putinarU m k = (m + 2 * k).choose m := rfl

/-- Combinatorial dimension $L = \binom{m + k}{m}$ of $m$-variate polynomials of total degree at
most $k$. -/
def putinarL (m k : ℕ) : ℕ := (m + k).choose m

lemma putinarL_def (m k : ℕ) : putinarL m k = (m + k).choose m := rfl

/-- Combinatorial dimension $\tilde{L} = \binom{m + k - 1}{m}$ of $m$-variate polynomials of total
degree at most $k - 1$ (for $k \ge 1$). -/
def putinarLtilde (m k : ℕ) : ℕ := (m + k - 1).choose m

lemma putinarLtilde_def (m k : ℕ) : putinarLtilde m k = (m + k - 1).choose m := rfl

/-- Exact equality between `Fintype.card (BoundedDegreeIndex (Fin m) (2 * k))` and `putinarU m k`.
-/
theorem putinarU_eq_card_boundedDegreeIndex (m k : ℕ) :
    Fintype.card (Optimization.SumOfSquares.BoundedDegreeIndex (Fin m) (2 * k)) =
      putinarU m k := by
  rw [Optimization.SumOfSquares.card_boundedDegreeIndex, Fintype.card_fin, Nat.add_comm]; rfl

/-- Exact equality between `Fintype.card (BoundedDegreeIndex (Fin m) k)` and `putinarL m k`. -/
theorem putinarL_eq_card_boundedDegreeIndex (m k : ℕ) :
    Fintype.card (Optimization.SumOfSquares.BoundedDegreeIndex (Fin m) k) =
      putinarL m k := by
  rw [Optimization.SumOfSquares.card_boundedDegreeIndex, Fintype.card_fin, Nat.add_comm]; rfl

/-- For `1 ≤ k`, `Fintype.card (BoundedDegreeIndex (Fin m) (k - 1))` equals `putinarLtilde m k`. -/
theorem putinarLtilde_eq_card_boundedDegreeIndex (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (Optimization.SumOfSquares.BoundedDegreeIndex (Fin m) (k - 1)) =
      putinarLtilde m k := by
  rw [Optimization.SumOfSquares.card_boundedDegreeIndex, Fintype.card_fin,
    show k - 1 + m = m + k - 1 by omega]
  rfl

/-- Column sizes $(L, \tilde{L}, \dots, \tilde{L})$ across the $1 + m$ Putinar weight blocks on
$[-1, 1]^m$, sending index `0` to `L` and `i.succ` (`i : Fin m`) to `Ltilde`. -/
def putinarColSizes (m L Ltilde : ℕ) : Fin (m + 1) → ℕ :=
  Fin.cases L (fun _ ↦ Ltilde)

lemma putinarColSizes_def (m L Ltilde : ℕ) :
    putinarColSizes m L Ltilde = Fin.cases L (fun _ ↦ Ltilde) := rfl

@[simp, grind =] lemma putinarColSizes_zero (m L Ltilde : ℕ) :
    putinarColSizes m L Ltilde 0 = L := rfl

@[simp, grind =] lemma putinarColSizes_succ (m L Ltilde : ℕ) (i : Fin m) :
    putinarColSizes m L Ltilde i.succ = Ltilde := rfl

/-- Repaired Putinar interpolant weight matrices $P = (P_0, P_1, \dots, P_m)$ on $[-1, 1]^m$ using
the square-root box weights $\sqrt{1 - o_{u, i}^2}$:
- $(P_0)_{u, j} = g_j(o_u)$ for $j \in \mathrm{Fin}\,L$,
- $(P_{i.\mathrm{succ}})_{u, j} = \tilde{g}_j(o_u) \sqrt{1 - o_{u, i}^2}$ for
  $j \in \mathrm{Fin}\,\tilde{L}$. -/
noncomputable def putinarMatrices {m U L Ltilde : ℕ}
    (g : Fin L → MvPolynomial (Fin m) ℝ)
    (gtilde : Fin Ltilde → MvPolynomial (Fin m) ℝ)
    (o : Fin U → (Fin m → ℝ)) :
    ∀ l : Fin (m + 1), Matrix (Fin U) (Fin (putinarColSizes m L Ltilde l)) ℝ :=
  Fin.cases
    (Matrix.of fun u j ↦ MvPolynomial.eval (o u) (g j))
    (fun i ↦ Matrix.of fun u j ↦
      MvPolynomial.eval (o u) (gtilde j) * Real.sqrt (1 - (o u i) ^ 2))

lemma putinarMatrices_def {m U L Ltilde : ℕ}
    (g : Fin L → MvPolynomial (Fin m) ℝ)
    (gtilde : Fin Ltilde → MvPolynomial (Fin m) ℝ)
    (o : Fin U → (Fin m → ℝ)) :
    putinarMatrices g gtilde o =
      Fin.cases
        (Matrix.of fun u j ↦ MvPolynomial.eval (o u) (g j))
        (fun i ↦ Matrix.of fun u j ↦
          MvPolynomial.eval (o u) (gtilde j) * Real.sqrt (1 - (o u i) ^ 2)) := rfl

@[simp, grind =] lemma putinarMatrices_zero_apply {m U L Ltilde : ℕ}
    (g : Fin L → MvPolynomial (Fin m) ℝ)
    (gtilde : Fin Ltilde → MvPolynomial (Fin m) ℝ)
    (o : Fin U → (Fin m → ℝ)) (u : Fin U) (j : Fin L) :
    putinarMatrices g gtilde o 0 u j = MvPolynomial.eval (o u) (g j) := rfl

@[simp, grind =] lemma putinarMatrices_succ_apply {m U L Ltilde : ℕ}
    (g : Fin L → MvPolynomial (Fin m) ℝ)
    (gtilde : Fin Ltilde → MvPolynomial (Fin m) ℝ)
    (o : Fin U → (Fin m → ℝ)) (i : Fin m) (u : Fin U) (j : Fin Ltilde) :
    putinarMatrices g gtilde o i.succ u j =
      MvPolynomial.eval (o u) (gtilde j) * Real.sqrt (1 - (o u i) ^ 2) := rfl

/-- Un-square-rooted Putinar weight matrices $P_{\mathrm{raw}}$ using $1 - o_{u, i}^2$ directly in
place of $\sqrt{1 - o_{u, i}^2}$ on the box blocks $i.\mathrm{succ}$. -/
noncomputable def putinarMatricesRaw {m U L Ltilde : ℕ}
    (g : Fin L → MvPolynomial (Fin m) ℝ)
    (gtilde : Fin Ltilde → MvPolynomial (Fin m) ℝ)
    (o : Fin U → (Fin m → ℝ)) :
    ∀ l : Fin (m + 1), Matrix (Fin U) (Fin (putinarColSizes m L Ltilde l)) ℝ :=
  Fin.cases
    (Matrix.of fun u j ↦ MvPolynomial.eval (o u) (g j))
    (fun i ↦ Matrix.of fun u j ↦
      MvPolynomial.eval (o u) (gtilde j) * (1 - (o u i) ^ 2))

lemma putinarMatricesRaw_def {m U L Ltilde : ℕ}
    (g : Fin L → MvPolynomial (Fin m) ℝ)
    (gtilde : Fin Ltilde → MvPolynomial (Fin m) ℝ)
    (o : Fin U → (Fin m → ℝ)) :
    putinarMatricesRaw g gtilde o =
      Fin.cases
        (Matrix.of fun u j ↦ MvPolynomial.eval (o u) (g j))
        (fun i ↦ Matrix.of fun u j ↦
          MvPolynomial.eval (o u) (gtilde j) * (1 - (o u i) ^ 2)) := rfl

@[simp, grind =] lemma putinarMatricesRaw_zero_apply {m U L Ltilde : ℕ}
    (g : Fin L → MvPolynomial (Fin m) ℝ)
    (gtilde : Fin Ltilde → MvPolynomial (Fin m) ℝ)
    (o : Fin U → (Fin m → ℝ)) (u : Fin U) (j : Fin L) :
    putinarMatricesRaw g gtilde o 0 u j = MvPolynomial.eval (o u) (g j) := rfl

@[simp, grind =] lemma putinarMatricesRaw_succ_apply {m U L Ltilde : ℕ}
    (g : Fin L → MvPolynomial (Fin m) ℝ)
    (gtilde : Fin Ltilde → MvPolynomial (Fin m) ℝ)
    (o : Fin U → (Fin m → ℝ)) (i : Fin m) (u : Fin U) (j : Fin Ltilde) :
    putinarMatricesRaw g gtilde o i.succ u j =
      MvPolynomial.eval (o u) (gtilde j) * (1 - (o u i) ^ 2) := rfl

private lemma totalDegree_finset_sum_le {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) {d : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_finset_prod_le {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) :
    (∏ k ∈ s, f k).totalDegree ≤ ∑ k ∈ s, (f k).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k t hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private lemma totalDegree_C_mul_le {σ : Type*} (c : ℝ) (p : MvPolynomial σ ℝ) :
    (MvPolynomial.C c * p).totalDegree ≤ p.totalDegree :=
  (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_C])

private lemma totalDegree_neg_le {σ : Type*} (p : MvPolynomial σ ℝ) :
    (-p).totalDegree ≤ p.totalDegree := by
  rw [show -p = MvPolynomial.C (-1 : ℝ) * p by simp]
  exact totalDegree_C_mul_le (-1) p

private lemma totalDegree_sub_le {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le (le_max_left _ _) ((totalDegree_neg_le q).trans (le_max_right _ _)))

private lemma totalDegree_one_sub_X_sq_le {m : ℕ} (i : Fin m) :
    ((1 : MvPolynomial (Fin m) ℝ) - MvPolynomial.X i ^ 2).totalDegree ≤ 2 := by
  refine (totalDegree_sub_le _ _).trans (max_le (by simp) ?_)
  exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp [MvPolynomial.totalDegree_X])

/-- Unisolvence and Lagrange basis property of degree at most `d` for interpolation nodes
`o : Fin U → (Fin m → ℝ)`: each `lagr v` has `totalDegree ≤ d`, evaluates to the Kronecker delta at
`o u`, and expands every polynomial of `totalDegree ≤ d` from its values at `o`. -/
def IsUnisolventLagrangeBasis {m U : ℕ} (d : ℕ) (o : Fin U → (Fin m → ℝ))
    (lagr : Fin U → MvPolynomial (Fin m) ℝ) : Prop :=
  (∀ v : Fin U, (lagr v).totalDegree ≤ d) ∧
    (∀ u v : Fin U, MvPolynomial.eval (o u) (lagr v) = if u = v then 1 else 0) ∧
    ∀ p : MvPolynomial (Fin m) ℝ, p.totalDegree ≤ d →
      p = ∑ u : Fin U, MvPolynomial.C (MvPolynomial.eval (o u) p) * lagr u

lemma isUnisolventLagrangeBasis_def {m U : ℕ} (d : ℕ) (o : Fin U → (Fin m → ℝ))
    (lagr : Fin U → MvPolynomial (Fin m) ℝ) :
    IsUnisolventLagrangeBasis d o lagr =
      ((∀ v : Fin U, (lagr v).totalDegree ≤ d) ∧
        (∀ u v : Fin U, MvPolynomial.eval (o u) (lagr v) = if u = v then 1 else 0) ∧
        ∀ p : MvPolynomial (Fin m) ℝ, p.totalDegree ≤ d →
          p = ∑ u : Fin U, MvPolynomial.C (MvPolynomial.eval (o u) p) * lagr u) := rfl

@[simp, grind =] lemma isUnisolventLagrangeBasis_iff {m U : ℕ} {d : ℕ}
    {o : Fin U → (Fin m → ℝ)} {lagr : Fin U → MvPolynomial (Fin m) ℝ} :
    IsUnisolventLagrangeBasis d o lagr ↔
      (∀ v : Fin U, (lagr v).totalDegree ≤ d) ∧
        (∀ u v : Fin U, MvPolynomial.eval (o u) (lagr v) = if u = v then 1 else 0) ∧
        ∀ p : MvPolynomial (Fin m) ℝ, p.totalDegree ≤ d →
          p = ∑ u : Fin U, MvPolynomial.C (MvPolynomial.eval (o u) p) * lagr u := .rfl

namespace IsUnisolventLagrangeBasis

theorem totalDegree_interpolant_le {m U d : ℕ} {o : Fin U → (Fin m → ℝ)}
    {lagr : Fin U → MvPolynomial (Fin m) ℝ} (hlagr : IsUnisolventLagrangeBasis d o lagr)
    (w : Fin U → ℝ) :
    (∑ u : Fin U, MvPolynomial.C (w u) * lagr u).totalDegree ≤ d :=
  totalDegree_finset_sum_le Finset.univ _ fun u _ ↦
    (totalDegree_C_mul_le (w u) (lagr u)).trans (hlagr.1 u)

theorem eval_interpolant {m U d : ℕ} {o : Fin U → (Fin m → ℝ)}
    {lagr : Fin U → MvPolynomial (Fin m) ℝ} (hlagr : IsUnisolventLagrangeBasis d o lagr)
    (w : Fin U → ℝ) (u : Fin U) :
    MvPolynomial.eval (o u) (∑ v : Fin U, MvPolynomial.C (w v) * lagr v) = w u := by
  simp only [map_sum, map_mul, MvPolynomial.eval_C, hlagr.2.1 u, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem eq_of_eval_eq {m U d : ℕ} {o : Fin U → (Fin m → ℝ)}
    {lagr : Fin U → MvPolynomial (Fin m) ℝ} (hlagr : IsUnisolventLagrangeBasis d o lagr)
    {p q : MvPolynomial (Fin m) ℝ} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d)
    (heval : ∀ u : Fin U, MvPolynomial.eval (o u) p = MvPolynomial.eval (o u) q) : p = q := by
  rw [hlagr.2.2 p hp, hlagr.2.2 q hq]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [heval u]

theorem sum_lagr_eq_one {m U d : ℕ} {o : Fin U → (Fin m → ℝ)}
    {lagr : Fin U → MvPolynomial (Fin m) ℝ} (hlagr : IsUnisolventLagrangeBasis d o lagr) :
    (∑ u : Fin U, lagr u) = 1 := by
  have h1 := hlagr.2.2 1 (by simp)
  simpa using h1.symm

end IsUnisolventLagrangeBasis

/-- **Dimension-Based Multivariate Lagrange Unisolvence**: if
`lagr : Fin U → MvPolynomial (Fin m) ℝ` has cardinality `U = (m + d).choose m`, total degree at
most `d`, and satisfies the Kronecker delta condition `eval (o u) (lagr v) = δ_{u, v}`, then
`(o, lagr)` is a unisolvent Lagrange basis of `restrictTotalDegree (Fin m) ℝ d`. -/
theorem isUnisolventLagrangeBasis_of_card_eq {m d U : ℕ} {o : Fin U → (Fin m → ℝ)}
    {lagr : Fin U → MvPolynomial (Fin m) ℝ} (hU : U = (m + d).choose m)
    (hdeg : ∀ v : Fin U, (lagr v).totalDegree ≤ d)
    (heval : ∀ u v : Fin U, MvPolynomial.eval (o u) (lagr v) = if u = v then 1 else 0) :
    IsUnisolventLagrangeBasis d o lagr := by
  refine ⟨hdeg, heval, fun p hp ↦ ?_⟩
  have hU_pos : 0 < U := hU ▸ Nat.choose_pos (Nat.le_add_right m d)
  let _ : Nonempty (Fin U) := ⟨⟨0, hU_pos⟩⟩
  let V := MvPolynomial.restrictTotalDegree (Fin m) ℝ d
  let b : Fin U → V := fun v ↦
    ⟨lagr v, (MvPolynomial.mem_restrictTotalDegree (Fin m) d (lagr v)).mpr (hdeg v)⟩
  have hlin : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc u
    have hcoe := congrArg V.subtype hc
    simp only [map_sum, map_smul, map_zero, Submodule.coe_subtype, b,
      MvPolynomial.smul_eq_C_mul] at hcoe
    have hev := congrArg (MvPolynomial.eval (o u)) hcoe
    simp only [map_sum, map_mul, MvPolynomial.eval_C, map_zero, heval u, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hev
    exact hev
  have hcard : Fintype.card (Fin U) = Module.finrank ℝ V := by
    rw [Fintype.card_fin, hU, TauCeti.finrank_restrictTotalDegree, Fintype.card_fin,
      Nat.add_comm d m]
  let B : Module.Basis (Fin U) ℝ V := basisOfLinearIndependentOfCardEqFinrank hlin hcard
  let pV : V := ⟨p, (MvPolynomial.mem_restrictTotalDegree (Fin m) d p).mpr hp⟩
  have hp_repr : p = ∑ v : Fin U, MvPolynomial.C (B.repr pV v) * lagr v := by
    have hval := congrArg V.subtype (B.sum_repr pV)
    rw [map_sum] at hval
    refine hval.symm.trans (Finset.sum_congr rfl fun v _ ↦ ?_)
    rw [map_smul, Submodule.coe_subtype, MvPolynomial.smul_eq_C_mul]
    have hb_eq : B v = b v := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin hcard) v
    rw [hb_eq]
  have hcoeff : ∀ u : Fin U, B.repr pV u = MvPolynomial.eval (o u) p := fun u ↦ by
    have hev := congrArg (MvPolynomial.eval (o u)) hp_repr
    simp only [map_sum, map_mul, MvPolynomial.eval_C, heval u, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hev
    exact hev.symm
  simp_rw [← hcoeff]
  exact hp_repr

private noncomputable def simplexCoordPoly {m : ℕ} (D : ℕ) (i : Fin m) :
    MvPolynomial (Fin m) ℝ :=
  MvPolynomial.C ((D : ℝ) / 2) * (MvPolynomial.X i + 1)

private lemma totalDegree_simplexCoordPoly_le {m : ℕ} (D : ℕ) (i : Fin m) :
    (simplexCoordPoly D i).totalDegree ≤ 1 :=
  (totalDegree_C_mul_le _ _).trans
    ((MvPolynomial.totalDegree_add _ _).trans (max_le (by simp [MvPolynomial.totalDegree_X])
      (by simp)))

private lemma totalDegree_sub_C_le_one {m : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hp : p.totalDegree ≤ 1) (c : ℝ) :
    (p - MvPolynomial.C c).totalDegree ≤ 1 :=
  (totalDegree_sub_le _ _).trans (max_le hp (by rw [MvPolynomial.totalDegree_C]; omega))

/-- **Existence of Unisolvent Multivariate Lagrange Bases in $[-1, 1]^m$**: for every dimension
$m$ and maximum total degree $d$, there exist $U = \binom{m + d}{m}$ nodes `o` in `hypercubeSet m`
and polynomials `lagr` satisfying `IsUnisolventLagrangeBasis d o lagr`. -/
theorem exists_unisolventLagrangeBasis (m d : ℕ) :
    ∃ (o : Fin ((m + d).choose m) → (Fin m → ℝ))
      (lagr : Fin ((m + d).choose m) → MvPolynomial (Fin m) ℝ),
      (∀ u, o u ∈ hypercubeSet m) ∧
      IsUnisolventLagrangeBasis d o lagr := by
  classical
  cases d with
  | zero =>
    refine ⟨fun _ _ ↦ 0, fun _ ↦ 1, fun _ _ ↦ ⟨by norm_num, by norm_num⟩,
      isUnisolventLagrangeBasis_of_card_eq rfl (fun _ ↦ by simp) fun u v ↦ ?_⟩
    have hcard : (m + 0).choose m = 1 := by simp
    have huv : u = v := Fin.ext (by have := u.2; have := v.2; omega)
    simp [huv]
  | succ D' =>
    let D := D' + 1
    have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
    have hD_ne : (D : ℝ) ≠ 0 := hD_pos.ne'
    have hcard : Fintype.card (Optimization.SumOfSquares.BoundedDegreeIndex (Fin m) D) =
        (m + D).choose m := by
      rw [Optimization.SumOfSquares.card_boundedDegreeIndex, Fintype.card_fin, Nat.add_comm]
    let e : Fin ((m + D).choose m) ≃ Optimization.SumOfSquares.BoundedDegreeIndex (Fin m) D :=
      (Fintype.equivFinOfCardEq hcard).symm
    let o : Fin ((m + D).choose m) → (Fin m → ℝ) := fun u i ↦
      -1 + 2 * ((e u).1 i : ℝ) / (D : ℝ)
    let lagr : Fin ((m + D).choose m) → MvPolynomial (Fin m) ℝ := fun v ↦
      let β := (e v).1
      (∏ i : Fin m, ∏ r ∈ Finset.range (β i),
        MvPolynomial.C (1 / ((β i : ℝ) - (r : ℝ))) *
          (simplexCoordPoly D i - MvPolynomial.C (r : ℝ))) *
      (∏ r ∈ Finset.range (D - β.degree),
        MvPolynomial.C (1 / (((D - β.degree : ℕ) : ℝ) - (r : ℝ))) *
          (MvPolynomial.C (D : ℝ) - (∑ i : Fin m, simplexCoordPoly D i) -
            MvPolynomial.C (r : ℝ)))
    have ho_box : ∀ u, o u ∈ hypercubeSet m := fun u i ↦ by
      have hα_le : (e u).1 i ≤ D := by
        have hsum := (e u).2
        rw [Finsupp.degree_eq_sum] at hsum
        exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hsum
      have hα_real : ((e u).1 i : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hα_le
      have hdiv_nn : 0 ≤ 2 * ((e u).1 i : ℝ) / (D : ℝ) := by positivity
      have hdiv_le : 2 * ((e u).1 i : ℝ) / (D : ℝ) ≤ 2 := (div_le_iff₀ hD_pos).mpr (by linarith)
      exact ⟨by linarith, by linarith⟩
    have hlagr_deg : ∀ v, (lagr v).totalDegree ≤ D := fun v ↦ by
      let β := (e v).1
      have hβ : β.degree ≤ D := (e v).2
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 : (∏ i : Fin m, ∏ r ∈ Finset.range (β i),
          MvPolynomial.C (1 / ((β i : ℝ) - (r : ℝ))) *
            (simplexCoordPoly D i - MvPolynomial.C (r : ℝ))).totalDegree ≤ β.degree := by
        calc _ ≤ ∑ i : Fin m, (∏ r ∈ Finset.range (β i),
              MvPolynomial.C (1 / ((β i : ℝ) - (r : ℝ))) *
                (simplexCoordPoly D i - MvPolynomial.C (r : ℝ))).totalDegree :=
              totalDegree_finset_prod_le Finset.univ _
          _ ≤ ∑ i : Fin m, ∑ _r ∈ Finset.range (β i), 1 := by
              refine Finset.sum_le_sum fun i _ ↦ (totalDegree_finset_prod_le _ _).trans ?_
              refine Finset.sum_le_sum fun r _ ↦ (totalDegree_C_mul_le _ _).trans ?_
              exact totalDegree_sub_C_le_one (totalDegree_simplexCoordPoly_le D i) _
          _ = β.degree := by simp [Finsupp.degree_eq_sum]
      have hsum_coord : (∑ i : Fin m, simplexCoordPoly D i).totalDegree ≤ 1 :=
        totalDegree_finset_sum_le Finset.univ _ fun i _ ↦ totalDegree_simplexCoordPoly_le D i
      have hrem_lin : (MvPolynomial.C (D : ℝ) - ∑ i : Fin m, simplexCoordPoly D i).totalDegree ≤
          1 :=
        (totalDegree_sub_le _ _).trans
          (max_le (by rw [MvPolynomial.totalDegree_C]; omega) hsum_coord)
      have h2 : (∏ r ∈ Finset.range (D - β.degree),
          MvPolynomial.C (1 / (((D - β.degree : ℕ) : ℝ) - (r : ℝ))) *
            (MvPolynomial.C (D : ℝ) - (∑ i : Fin m, simplexCoordPoly D i) -
              MvPolynomial.C (r : ℝ))).totalDegree ≤ D - β.degree := by
        calc _ ≤ ∑ _r ∈ Finset.range (D - β.degree), 1 := by
              refine (totalDegree_finset_prod_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
              exact (totalDegree_C_mul_le _ _).trans (totalDegree_sub_C_le_one hrem_lin _)
          _ = D - β.degree := by simp
      exact (Nat.add_le_add h1 h2).trans (by omega)
    have hcoord_eval : ∀ (u : Fin ((m + D).choose m)) (i : Fin m),
        MvPolynomial.eval (o u) (simplexCoordPoly D i) = ((e u).1 i : ℝ) := fun u i ↦ by
      simp only [simplexCoordPoly, o, map_mul, map_add, map_one, MvPolynomial.eval_C,
        MvPolynomial.eval_X]
      field_simp [hD_ne]; ring
    have hlagr_eval : ∀ u v, MvPolynomial.eval (o u) (lagr v) = if u = v then 1 else 0 :=
      fun u v ↦ by
        let α := (e u).1; let β := (e v).1
        have hα_deg : α.degree ≤ D := (e u).2
        simp only [lagr, map_mul, map_prod, map_sub, map_sum, MvPolynomial.eval_C, hcoord_eval]
        have hsum_α : (∑ i : Fin m, (α i : ℝ)) = (α.degree : ℝ) := by
          rw [Finsupp.degree_eq_sum]; push_cast; rfl
        rw [hsum_α]
        by_cases huv : u = v
        · subst huv; simp only [↓reduceIte]
          have hp1 : (∏ i : Fin m, ∏ r ∈ Finset.range (α i),
              1 / ((α i : ℝ) - (r : ℝ)) * ((α i : ℝ) - (r : ℝ))) = 1 :=
            Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun r hr ↦ by
              have hr_lt : (r : ℝ) < (α i : ℝ) := Nat.cast_lt.mpr (Finset.mem_range.mp hr)
              exact one_div_mul_cancel (by linarith)
          have hp2 : (∏ r ∈ Finset.range (D - α.degree),
              1 / (((D - α.degree : ℕ) : ℝ) - (r : ℝ)) *
                ((D : ℝ) - (α.degree : ℝ) - (r : ℝ))) = 1 :=
            Finset.prod_eq_one fun r hr ↦ by
              have hcast : ((D - α.degree : ℕ) : ℝ) = (D : ℝ) - (α.degree : ℝ) :=
                Nat.cast_sub hα_deg
              have hr_lt : (r : ℝ) < ((D - α.degree : ℕ) : ℝ) :=
                Nat.cast_lt.mpr (Finset.mem_range.mp hr)
              rw [hcast] at hr_lt ⊢
              exact one_div_mul_cancel (by linarith)
          rw [hp1, hp2, mul_one]
        · simp only [huv, ↓reduceIte]
          by_cases hlt : ∃ i : Fin m, α i < β i
          · obtain ⟨i₀, hi₀⟩ := hlt
            have hp0 : (∏ r ∈ Finset.range (β i₀),
                1 / ((β i₀ : ℝ) - (r : ℝ)) * ((α i₀ : ℝ) - (r : ℝ))) = 0 :=
              Finset.prod_eq_zero (Finset.mem_range.mpr hi₀) (by simp)
            rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hp0, zero_mul]
          · push Not at hlt
            have hdeg_lt : β.degree < α.degree := by
              rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
              refine lt_of_le_of_ne (Finset.sum_le_sum fun i _ ↦ hlt i) fun heq ↦ huv ?_
              have hall_eq := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hlt i).mp heq
              exact e.injective
                (Subtype.ext (Finsupp.ext fun i ↦ (hall_eq i (Finset.mem_univ i)).symm))
            have hr_mem : D - α.degree ∈ Finset.range (D - β.degree) :=
              Finset.mem_range.mpr (by omega)
            have hcast : ((D - α.degree : ℕ) : ℝ) = (D : ℝ) - (α.degree : ℝ) :=
              Nat.cast_sub hα_deg
            have hp2 : (∏ r ∈ Finset.range (D - β.degree),
                1 / (((D - β.degree : ℕ) : ℝ) - (r : ℝ)) *
                  ((D : ℝ) - (α.degree : ℝ) - (r : ℝ))) = 0 :=
              Finset.prod_eq_zero hr_mem (by rw [hcast]; ring)
            rw [hp2, mul_zero]
    exact ⟨o, lagr, ho_box, isUnisolventLagrangeBasis_of_card_eq rfl hlagr_deg hlagr_eval⟩

private noncomputable def quadFormPoly {m n : ℕ} (Θ : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → MvPolynomial (Fin m) ℝ) : MvPolynomial (Fin m) ℝ :=
  ∑ a : Fin n, ∑ c : Fin n, MvPolynomial.C (Θ a c) * b a * b c

private lemma totalDegree_quadFormPoly_le {m n d : ℕ} (Θ : Matrix (Fin n) (Fin n) ℝ)
    {b : Fin n → MvPolynomial (Fin m) ℝ} (hb : ∀ a : Fin n, (b a).totalDegree ≤ d) :
    (quadFormPoly Θ b).totalDegree ≤ 2 * d := by
  refine totalDegree_finset_sum_le Finset.univ _ fun a _ ↦
    totalDegree_finset_sum_le Finset.univ _ fun c _ ↦ ?_
  calc (MvPolynomial.C (Θ a c) * b a * b c).totalDegree
      ≤ (MvPolynomial.C (Θ a c) * b a).totalDegree + (b c).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ (b a).totalDegree + (b c).totalDegree :=
        Nat.add_le_add_right (totalDegree_C_mul_le _ _) _
    _ ≤ d + d := Nat.add_le_add (hb a) (hb c)
    _ = 2 * d := (two_mul d).symm

private lemma eval_quadFormPoly_eq {m n : ℕ} (Θ : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → MvPolynomial (Fin m) ℝ) (x : Fin m → ℝ) :
    MvPolynomial.eval x (quadFormPoly Θ b) =
      star (fun a ↦ MvPolynomial.eval x (b a)) ⬝ᵥ
        (Θ *ᵥ fun a ↦ MvPolynomial.eval x (b a)) := by
  simp only [quadFormPoly, map_sum, map_mul, MvPolynomial.eval_C, star_trivial, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

private lemma eval_quadFormPoly_nonneg {m n : ℕ} {Θ : Matrix (Fin n) (Fin n) ℝ}
    (hΘ : Θ.PosSemidef) (b : Fin n → MvPolynomial (Fin m) ℝ) (x : Fin m → ℝ) :
    0 ≤ MvPolynomial.eval x (quadFormPoly Θ b) := by
  rw [eval_quadFormPoly_eq]
  exact hΘ.dotProduct_mulVec_nonneg _

private lemma sandwich_diag_eq_sum {U n : ℕ} (A : Matrix (Fin U) (Fin n) ℝ)
    (Θ : Matrix (Fin n) (Fin n) ℝ) (u : Fin U) :
    (A * Θ * Aᵀ) u u = ∑ a : Fin n, ∑ c : Fin n, Θ a c * A u a * A u c := by
  rw [Matrix.mul_apply]
  trans ∑ c : Fin n, ∑ a : Fin n, Θ a c * A u a * A u c
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  · exact Finset.sum_comm

private lemma transpose_mul_diagonal_mul_apply {U n : ℕ} (A : Matrix (Fin U) (Fin n) ℝ)
    (v : Fin U → ℝ) (a b : Fin n) :
    (Aᵀ * Matrix.diagonal v * A) a b = ∑ u : Fin U, v u * A u a * A u b := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun u _ ↦ by ring

private lemma posSemidef_diag_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (i : Fin n) : 0 ≤ M i i := by
  have h := hM.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h

/-- **Fundamental Repaired Putinar WSOS Nonnegativity Theorem**: when $1 \le k$, the nodes `o u`
lie in `hypercubeSet m`, the polynomial bases `g` and `gtilde` have total degrees at most `k` and
`k - 1`, and `lagr` is a unisolvent Lagrange basis of degree `2 * k`, every vector
`w ∈ wsosCone (putinarMatrices g gtilde o)` defines a unique degree-`≤ 2 * k` interpolant
`p = ∑ u, C (w u) * lagr u` satisfying `eval (o u) p = w u` and `0 ≤ eval x p` for every
`x ∈ hypercubeSet m`. -/
theorem putinar_wsosCone_eval_nonneg {m k U L Ltilde : ℕ} (hk : 1 ≤ k)
    {o : Fin U → (Fin m → ℝ)} (ho : ∀ u : Fin U, o u ∈ hypercubeSet m)
    {g : Fin L → MvPolynomial (Fin m) ℝ} (hg : ∀ j : Fin L, (g j).totalDegree ≤ k)
    {gtilde : Fin Ltilde → MvPolynomial (Fin m) ℝ}
    (hgtilde : ∀ j : Fin Ltilde, (gtilde j).totalDegree ≤ k - 1)
    {lagr : Fin U → MvPolynomial (Fin m) ℝ} (hlagr : IsUnisolventLagrangeBasis (2 * k) o lagr)
    {w : EuclideanSpace ℝ (Fin U)} (hw : w ∈ wsosCone (putinarMatrices g gtilde o)) :
    let p : MvPolynomial (Fin m) ℝ := ∑ u : Fin U, MvPolynomial.C (w u) * lagr u
    p.totalDegree ≤ 2 * k ∧
      (∀ u : Fin U, MvPolynomial.eval (o u) p = w u) ∧
      ∀ x ∈ hypercubeSet m, 0 ≤ MvPolynomial.eval x p := by
  dsimp only
  let p : MvPolynomial (Fin m) ℝ := ∑ u : Fin U, MvPolynomial.C (w u) * lagr u
  have hp_deg : p.totalDegree ≤ 2 * k := hlagr.totalDegree_interpolant_le w.ofLp
  have hp_eval : ∀ u : Fin U, MvPolynomial.eval (o u) p = w u := hlagr.eval_interpolant w.ofLp
  obtain ⟨Θ, hΘ, hdiag⟩ := mem_wsosCone_iff.mp hw
  let q : MvPolynomial (Fin m) ℝ :=
    quadFormPoly (Θ 0) g +
      ∑ i : Fin m, ((1 : MvPolynomial (Fin m) ℝ) - MvPolynomial.X i ^ 2) *
        quadFormPoly (Θ i.succ) gtilde
  have hq_deg : q.totalDegree ≤ 2 * k := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le
      (totalDegree_quadFormPoly_le (Θ 0) hg) ?_)
    refine totalDegree_finset_sum_le Finset.univ _ fun i _ ↦ ?_
    calc (((1 : MvPolynomial (Fin m) ℝ) - MvPolynomial.X i ^ 2) *
            quadFormPoly (Θ i.succ) gtilde).totalDegree
        ≤ ((1 : MvPolynomial (Fin m) ℝ) - MvPolynomial.X i ^ 2).totalDegree +
            (quadFormPoly (Θ i.succ) gtilde).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ 2 + 2 * (k - 1) := Nat.add_le_add (totalDegree_one_sub_X_sq_le i)
          (totalDegree_quadFormPoly_le (Θ i.succ) hgtilde)
      _ = 2 * k := by omega
  have hq_eval_o : ∀ u : Fin U, MvPolynomial.eval (o u) q = w u := fun u ↦ by
    rw [hdiag u, Fin.sum_univ_succ]
    simp only [q, map_add, map_sum, map_mul, map_sub, map_one, map_pow, MvPolynomial.eval_X]
    congr 1
    · rw [sandwich_diag_eq_sum]
      simp only [quadFormPoly, map_sum, map_mul, MvPolynomial.eval_C]
      rfl
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sandwich_diag_eq_sum]
      have hsq : Real.sqrt (1 - (o u i) ^ 2) * Real.sqrt (1 - (o u i) ^ 2) =
          1 - (o u i) ^ 2 := Real.mul_self_sqrt (hypercubeSet_sub_sq_nonneg (ho u) i)
      simp only [quadFormPoly, map_sum, map_mul, MvPolynomial.eval_C, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      change (1 - (o u i) ^ 2) *
          (Θ i.succ a c * MvPolynomial.eval (o u) (gtilde a) *
            MvPolynomial.eval (o u) (gtilde c)) =
        Θ i.succ a c *
          (MvPolynomial.eval (o u) (gtilde a) * Real.sqrt (1 - (o u i) ^ 2)) *
          (MvPolynomial.eval (o u) (gtilde c) * Real.sqrt (1 - (o u i) ^ 2))
      linear_combination
        Θ i.succ a c * MvPolynomial.eval (o u) (gtilde a) *
          MvPolynomial.eval (o u) (gtilde c) * hsq.symm
  have hpq : p = q := hlagr.eq_of_eval_eq hp_deg hq_deg fun u ↦ (hp_eval u).trans (hq_eval_o u).symm
  refine ⟨hp_deg, hp_eval, fun x hx ↦ ?_⟩
  change 0 ≤ MvPolynomial.eval x p
  rw [hpq]
  simp only [q, map_add, map_sum, map_mul, map_sub, map_one, map_pow, MvPolynomial.eval_X]
  refine add_nonneg (eval_quadFormPoly_nonneg (hΘ 0) g x) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact mul_nonneg (hypercubeSet_sub_sq_nonneg hx i)
    (eval_quadFormPoly_nonneg (hΘ i.succ) gtilde x)

/-! ### 2. Polynomial minimization NF & EF, global lower bound, and Chebyshev counterexample -/

/-- Natural conic formulation of interpolant-basis polynomial minimization over
$\rho \in \mathbb{R}^U$: minimize $\langle \bar{f}, \rho \rangle$ subject to
$\langle e, \rho \rangle = 1$ and $\rho \in \mathcal{K}_{\mathrm{SOS}(P)}^\ast$. -/
noncomputable def polyminNF {r U : ℕ} {s : Fin r → ℕ}
    (P : ∀ l : Fin r, Matrix (Fin U) (Fin (s l)) ℝ)
    (fBar : EuclideanSpace ℝ (Fin U)) :
    ConicProgram U 1 U where
  c := fBar
  A := pairVecCLM (innerSL ℝ (onesVec U))
    (0 : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin 0))
  b := pairVec 1 (0 : EuclideanSpace ℝ (Fin 0))
  G := -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin U))
  h := 0
  K := wsosDualCone P

/-- Objective value of `polyminNF P fBar` at `ρ` equals `⟨fBar, ρ⟩`. -/
theorem polyminNF_primalObj {r U : ℕ} {s : Fin r → ℕ}
    (P : ∀ l : Fin r, Matrix (Fin U) (Fin (s l)) ℝ)
    (fBar ρ : EuclideanSpace ℝ (Fin U)) :
    (polyminNF P fBar).primalObj ρ = inner ℝ fBar ρ := rfl

theorem polyminNF_mem_primalFeasible_iff {r U : ℕ} {s : Fin r → ℕ}
    (P : ∀ l : Fin r, Matrix (Fin U) (Fin (s l)) ℝ)
    (fBar ρ : EuclideanSpace ℝ (Fin U)) :
    ρ ∈ (polyminNF P fBar).primalFeasible ↔
      inner ℝ (onesVec U) ρ = 1 ∧ ρ ∈ wsosDualCone P := by
  rw [ConicProgram.mem_primalFeasible_iff]
  change pairVec 1 (0 : EuclideanSpace ℝ (Fin 0)) -
      pairVec (inner ℝ (onesVec U) ρ) (0 : EuclideanSpace ℝ (Fin 0)) = 0 ∧
    (0 : EuclideanSpace ℝ (Fin U)) - (-ρ) ∈ wsosDualCone P ↔ _
  rw [← pairVec_sub, sub_zero, ← pairVec_zero 0, pairVec_inj, sub_eq_zero, eq_comm,
    sub_neg_eq_add, zero_add]
  simp

/-- Standard-cone PSD extended formulation of `polyminNF P fBar` via `wsosDualConeEF P`, preserving
variable dimension `U` and equality dimension `1` while mapping into `psdProdVecCone s` of
dimension `∑ l, sdim (s l)`. -/
noncomputable def polyminEF {r U : ℕ} {s : Fin r → ℕ}
    (P : ∀ l : Fin r, Matrix (Fin U) (Fin (s l)) ℝ)
    (fBar : EuclideanSpace ℝ (Fin U)) :
    ConicProgram U 1 (∑ l : Fin r, sdim (s l)) :=
  (polyminNF P fBar).toExtended (wsosDualConeEF P)

@[simp] theorem polyminEF_primalOptVal {r U : ℕ} {s : Fin r → ℕ}
    (P : ∀ l : Fin r, Matrix (Fin U) (Fin (s l)) ℝ)
    (fBar : EuclideanSpace ℝ (Fin U)) :
    (polyminEF P fBar).primalOptVal = (polyminNF P fBar).primalOptVal :=
  ConicProgram.primalOptVal_toExtended _ _

/-- Exact natural-versus-extended formulation dimension and barrier-parameter identities for
`polyminNF` and `polyminEF`: $\nu = \bar{\nu} = \sum_l s_l$, $p = \bar{p} = 1$, $n = \bar{n} = q =
U$, and $\bar{q} = \sum_l \mathrm{sd}(s_l)$. -/
theorem polymin_formStats_identities (U r : ℕ) (s : Fin r → ℕ) :
    let st := wsosDualConeStats U r s
    st.ν = st.νBar ∧
      1 + st.pAux = 1 ∧
      U + st.nAux = U ∧
      st.q = U ∧
      st.qBar = ∑ l : Fin r, sdim (s l) := by
  dsimp only
  rw [wsosDualConeStats_def]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Concrete formulation-statistics verification for univariate degree-`200` (`m = 1, k = 100`):
$\nu = 201$, $n = 201$, and $\bar{q} = 10201$. -/
theorem polymin_benchmark_m1_k100 :
    let m := 1; let k := 100
    let U := putinarU m k
    let s := putinarColSizes m (putinarL m k) (putinarLtilde m k)
    let st := wsosDualConeStats U (m + 1) s
    st.ν = 201 ∧ U = 201 ∧ st.qBar = 10201 := by
  decide

/-- Concrete formulation-statistics verification for bivariate degree-`30` (`m = 2, k = 15`):
$\nu = 376$, $n = 496$, and $\bar{q} = 23836$. -/
theorem polymin_benchmark_m2_k15 :
    let m := 2; let k := 15
    let U := putinarU m k
    let s := putinarColSizes m (putinarL m k) (putinarLtilde m k)
    let st := wsosDualConeStats U (m + 1) s
    st.ν = 376 ∧ U = 496 ∧ st.qBar = 23836 := by
  decide

/-- Point-evaluation moment vector $\rho_x = (\ell_u(x))_{u \in \mathrm{Fin}\,U} \in \mathbb{R}^U$
induced by a Lagrange basis `lagr` at a point `x : Fin m → ℝ`. -/
noncomputable def polyminEvalVec {m U : ℕ} (lagr : Fin U → MvPolynomial (Fin m) ℝ)
    (x : Fin m → ℝ) : EuclideanSpace ℝ (Fin U) :=
  WithLp.toLp 2 fun u : Fin U ↦ MvPolynomial.eval x (lagr u)

lemma polyminEvalVec_def {m U : ℕ} (lagr : Fin U → MvPolynomial (Fin m) ℝ)
    (x : Fin m → ℝ) :
    polyminEvalVec lagr x = WithLp.toLp 2 fun u : Fin U ↦ MvPolynomial.eval x (lagr u) := rfl

@[simp, grind =] lemma polyminEvalVec_apply {m U : ℕ} (lagr : Fin U → MvPolynomial (Fin m) ℝ)
    (x : Fin m → ℝ) (u : Fin U) :
    polyminEvalVec lagr x u = MvPolynomial.eval x (lagr u) := rfl

/-- For every point `x ∈ hypercubeSet m`, the Lagrange point-evaluation vector
`polyminEvalVec lagr x` is primal feasible for `polyminNF (putinarMatrices g gtilde o) fBar` and
achieves objective value `MvPolynomial.eval x f`. -/
theorem polyminEvalVec_mem_primalFeasible {m k U L Ltilde : ℕ} (hk : 1 ≤ k)
    {o : Fin U → (Fin m → ℝ)} (ho : ∀ u : Fin U, o u ∈ hypercubeSet m)
    {g : Fin L → MvPolynomial (Fin m) ℝ} (hg : ∀ j : Fin L, (g j).totalDegree ≤ k)
    {gtilde : Fin Ltilde → MvPolynomial (Fin m) ℝ}
    (hgtilde : ∀ j : Fin Ltilde, (gtilde j).totalDegree ≤ k - 1)
    {lagr : Fin U → MvPolynomial (Fin m) ℝ} (hlagr : IsUnisolventLagrangeBasis (2 * k) o lagr)
    {f : MvPolynomial (Fin m) ℝ} (hf : f.totalDegree ≤ 2 * k)
    {fBar : EuclideanSpace ℝ (Fin U)}
    (hfBar : ∀ u : Fin U, fBar u = MvPolynomial.eval (o u) f)
    {x : Fin m → ℝ} (hx : x ∈ hypercubeSet m) :
    polyminEvalVec lagr x ∈ (polyminNF (putinarMatrices g gtilde o) fBar).primalFeasible ∧
      (polyminNF (putinarMatrices g gtilde o) fBar).primalObj (polyminEvalVec lagr x) =
        MvPolynomial.eval x f := by
  refine ⟨(polyminNF_mem_primalFeasible_iff _ _ _).mpr ⟨?_, ?_⟩, ?_⟩
  · rw [inner_onesVec_left]
    have hsum : (∑ u : Fin U, MvPolynomial.eval x (lagr u)) =
        MvPolynomial.eval x (∑ u : Fin U, lagr u) := (map_sum _ _ _).symm
    simp only [polyminEvalVec_apply]
    rw [hsum, hlagr.sum_lagr_eq_one, map_one]
  · rw [← innerDual_wsosCone, ProperCone.mem_innerDual]
    intro w hw
    have hnn := (putinar_wsosCone_eval_nonneg hk ho hg hgtilde hlagr hw).2.2 x hx
    convert hnn using 1
    rw [PiLp.inner_apply, map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, polyminEvalVec_apply, map_mul, MvPolynomial.eval_C,
      mul_comm]
  · rw [polyminNF_primalObj, PiLp.inner_apply]
    conv_rhs => rw [hlagr.2.2 f hf]
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, polyminEvalVec_apply, hfBar u, map_mul,
      MvPolynomial.eval_C, mul_comm]

/-- **Repaired Global Lower-Bound Soundness Theorem**: with the square-root Putinar matrices
`putinarMatrices g gtilde o`, the optimal value `primalOptVal` of `polyminNF` is a valid global
lower bound on `MvPolynomial.eval x f` at every point `x ∈ hypercubeSet m`. -/
theorem polyminNF_repaired_le_eval {m k U L Ltilde : ℕ} (hk : 1 ≤ k)
    {o : Fin U → (Fin m → ℝ)} (ho : ∀ u : Fin U, o u ∈ hypercubeSet m)
    {g : Fin L → MvPolynomial (Fin m) ℝ} (hg : ∀ j : Fin L, (g j).totalDegree ≤ k)
    {gtilde : Fin Ltilde → MvPolynomial (Fin m) ℝ}
    (hgtilde : ∀ j : Fin Ltilde, (gtilde j).totalDegree ≤ k - 1)
    {lagr : Fin U → MvPolynomial (Fin m) ℝ} (hlagr : IsUnisolventLagrangeBasis (2 * k) o lagr)
    {f : MvPolynomial (Fin m) ℝ} (hf : f.totalDegree ≤ 2 * k)
    {fBar : EuclideanSpace ℝ (Fin U)}
    (hfBar : ∀ u : Fin U, fBar u = MvPolynomial.eval (o u) f)
    {x : Fin m → ℝ} (hx : x ∈ hypercubeSet m) :
    (polyminNF (putinarMatrices g gtilde o) fBar).primalOptVal ≤
      (MvPolynomial.eval x f : EReal) := by
  obtain ⟨hfeas, hobj⟩ :=
    polyminEvalVec_mem_primalFeasible hk ho hg hgtilde hlagr hf hfBar hx
  exact hobj ▸ ConicProgram.primalOptVal_le_of_mem hfeas

/-- Every primal-optimal solution `ρ` of `polyminNF (putinarMatrices g gtilde o) fBar` has
objective value bounded above by `MvPolynomial.eval x f` for all `x ∈ hypercubeSet m`. -/
theorem polyminNF_repaired_isPrimalOptimal_le_eval {m k U L Ltilde : ℕ} (hk : 1 ≤ k)
    {o : Fin U → (Fin m → ℝ)} (ho : ∀ u : Fin U, o u ∈ hypercubeSet m)
    {g : Fin L → MvPolynomial (Fin m) ℝ} (hg : ∀ j : Fin L, (g j).totalDegree ≤ k)
    {gtilde : Fin Ltilde → MvPolynomial (Fin m) ℝ}
    (hgtilde : ∀ j : Fin Ltilde, (gtilde j).totalDegree ≤ k - 1)
    {lagr : Fin U → MvPolynomial (Fin m) ℝ} (hlagr : IsUnisolventLagrangeBasis (2 * k) o lagr)
    {f : MvPolynomial (Fin m) ℝ} (hf : f.totalDegree ≤ 2 * k)
    {fBar : EuclideanSpace ℝ (Fin U)}
    (hfBar : ∀ u : Fin U, fBar u = MvPolynomial.eval (o u) f)
    {ρ : EuclideanSpace ℝ (Fin U)}
    (hopt : (polyminNF (putinarMatrices g gtilde o) fBar).IsPrimalOptimal ρ)
    {x : Fin m → ℝ} (hx : x ∈ hypercubeSet m) :
    (polyminNF (putinarMatrices g gtilde o) fBar).primalObj ρ ≤ MvPolynomial.eval x f := by
  obtain ⟨hfeas, hobj⟩ :=
    polyminEvalVec_mem_primalFeasible hk ho hg hgtilde hlagr hf hfBar hx
  exact hobj ▸ hopt.2 (polyminEvalVec lagr x) hfeas

/-- Every dual-feasible certificate `yz` of `polyminNF (putinarMatrices g gtilde o) fBar` gives a
certified global lower bound `dualObj yz ≤ MvPolynomial.eval x f` on `hypercubeSet m`. -/
theorem polyminNF_repaired_dualObj_le_eval {m k U L Ltilde : ℕ} (hk : 1 ≤ k)
    {o : Fin U → (Fin m → ℝ)} (ho : ∀ u : Fin U, o u ∈ hypercubeSet m)
    {g : Fin L → MvPolynomial (Fin m) ℝ} (hg : ∀ j : Fin L, (g j).totalDegree ≤ k)
    {gtilde : Fin Ltilde → MvPolynomial (Fin m) ℝ}
    (hgtilde : ∀ j : Fin Ltilde, (gtilde j).totalDegree ≤ k - 1)
    {lagr : Fin U → MvPolynomial (Fin m) ℝ} (hlagr : IsUnisolventLagrangeBasis (2 * k) o lagr)
    {f : MvPolynomial (Fin m) ℝ} (hf : f.totalDegree ≤ 2 * k)
    {fBar : EuclideanSpace ℝ (Fin U)}
    (hfBar : ∀ u : Fin U, fBar u = MvPolynomial.eval (o u) f)
    {yz : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin U)}
    (hyz : yz ∈ (polyminNF (putinarMatrices g gtilde o) fBar).dualFeasible)
    {x : Fin m → ℝ} (hx : x ∈ hypercubeSet m) :
    (polyminNF (putinarMatrices g gtilde o) fBar).dualObj yz ≤ MvPolynomial.eval x f := by
  obtain ⟨hfeas, hobj⟩ :=
    polyminEvalVec_mem_primalFeasible hk ho hg hgtilde hlagr hf hfBar hx
  exact hobj ▸ ConicProgram.dualObj_le_primalObj hfeas hyz

/-- Concrete non-degenerate bivariate degree-`4` (`m = 2, k = 2, U = 15, L = 6, Ltilde = 3`)
intended-domain witness inhabiting all hypotheses of `polyminNF_repaired_le_eval` on
`hypercubeSet 2` for $f(x_0, x_1) = x_0^4 + x_1^4 - x_0^2 - x_1^2$. -/
theorem polymin_witness_m2_k2 :
    ∃ (o : Fin 15 → (Fin 2 → ℝ))
      (lagr : Fin 15 → MvPolynomial (Fin 2) ℝ)
      (g : Fin 6 → MvPolynomial (Fin 2) ℝ)
      (gtilde : Fin 3 → MvPolynomial (Fin 2) ℝ)
      (f : MvPolynomial (Fin 2) ℝ)
      (fBar : EuclideanSpace ℝ (Fin 15)),
      (∀ u : Fin 15, o u ∈ hypercubeSet 2) ∧
      IsUnisolventLagrangeBasis 4 o lagr ∧
      (∀ j : Fin 6, (g j).totalDegree ≤ 2) ∧
      (∀ j : Fin 3, (gtilde j).totalDegree ≤ 1) ∧
      f.totalDegree ≤ 4 ∧
      (∀ u : Fin 15, fBar u = MvPolynomial.eval (o u) f) ∧
      ∀ x ∈ hypercubeSet 2,
        (polyminNF (putinarMatrices g gtilde o) fBar).primalOptVal ≤
          (MvPolynomial.eval x f : EReal) := by
  have h15 : (2 + 4).choose 2 = 15 := by decide
  obtain ⟨o, lagr, ho, hlagr⟩ := h15 ▸ exists_unisolventLagrangeBasis 2 4
  let g : Fin 6 → MvPolynomial (Fin 2) ℝ :=
    ![1, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 0 ^ 2,
      MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2]
  have hg : ∀ j : Fin 6, (g j).totalDegree ≤ 2 := fun j ↦ by
    fin_cases j
    · simp [g]
    · simp [g, MvPolynomial.totalDegree_X]
    · simp [g, MvPolynomial.totalDegree_X]
    · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp [MvPolynomial.totalDegree_X])
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
    · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp [MvPolynomial.totalDegree_X])
  let gtilde : Fin 3 → MvPolynomial (Fin 2) ℝ := ![1, MvPolynomial.X 0, MvPolynomial.X 1]
  have hgtilde : ∀ j : Fin 3, (gtilde j).totalDegree ≤ 1 := fun j ↦ by
    fin_cases j <;> simp [gtilde, MvPolynomial.totalDegree_X]
  let f : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 4 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2
  have hf : f.totalDegree ≤ 4 := by
    refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_) <;>
          exact (MvPolynomial.totalDegree_pow _ 4).trans (by simp [MvPolynomial.totalDegree_X])
      · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp [MvPolynomial.totalDegree_X])
    · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp [MvPolynomial.totalDegree_X])
  let fBar : EuclideanSpace ℝ (Fin 15) := WithLp.toLp 2 fun u ↦ MvPolynomial.eval (o u) f
  refine ⟨o, lagr, g, gtilde, f, fBar, ho, hlagr, hg, hgtilde, hf, fun _ ↦ rfl, fun x hx ↦ ?_⟩
  exact polyminNF_repaired_le_eval (by decide : 1 ≤ 2) ho hg hgtilde hlagr hf (fun _ ↦ rfl) hx

/-- Zeros $(-\sqrt{3}/2, 0, \sqrt{3}/2)$ of the cubic Chebyshev polynomial $T_3$ in $[-1, 1]^1$
($m = 1, k = 1, U = 3$). -/
noncomputable def polyminChebNodes_m1_k1 : Fin 3 → (Fin 1 → ℝ) :=
  ![fun _ ↦ -Real.sqrt 3 / 2, fun _ ↦ 0, fun _ ↦ Real.sqrt 3 / 2]

/-- First-kind Chebyshev basis $(T_0, T_1) = (1, X_0)$ of degree at most $1$ ($m = 1, L = 2$). -/
noncomputable def polyminChebBasisG_m1_k1 : Fin 2 → MvPolynomial (Fin 1) ℝ :=
  ![1, MvPolynomial.X 0]

/-- Truncated Chebyshev basis $(T_0) = (1)$ of degree at most $0$ ($m = 1, \tilde{L} = 1$). -/
noncomputable def polyminChebBasisGtilde_m1_k1 : Fin 1 → MvPolynomial (Fin 1) ℝ :=
  ![1]

/-- Degree-$2$ Lagrange interpolation basis for the Chebyshev nodes $(-\sqrt{3}/2, 0, \sqrt{3}/2)$:
$\ell_0(x) = \frac{2}{3} x^2 - \frac{\sqrt{3}}{3} x$, $\ell_1(x) = 1 - \frac{4}{3} x^2$, and
$\ell_2(x) = \frac{2}{3} x^2 + \frac{\sqrt{3}}{3} x$. -/
noncomputable def polyminChebLagr_m1_k1 : Fin 3 → MvPolynomial (Fin 1) ℝ :=
  ![MvPolynomial.C (2 / 3 : ℝ) * MvPolynomial.X 0 ^ 2 -
      MvPolynomial.C (Real.sqrt 3 / 3) * MvPolynomial.X 0,
    1 - MvPolynomial.C (4 / 3 : ℝ) * MvPolynomial.X 0 ^ 2,
    MvPolynomial.C (2 / 3 : ℝ) * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (Real.sqrt 3 / 3) * MvPolynomial.X 0]

@[simp] private lemma polyminChebNodes_zero :
    polyminChebNodes_m1_k1 0 = fun _ ↦ -Real.sqrt 3 / 2 := rfl
@[simp] private lemma polyminChebNodes_one :
    polyminChebNodes_m1_k1 1 = fun _ ↦ 0 := rfl
@[simp] private lemma polyminChebNodes_two :
    polyminChebNodes_m1_k1 2 = fun _ ↦ Real.sqrt 3 / 2 := rfl
@[simp] private lemma polyminChebLagr_zero :
    polyminChebLagr_m1_k1 0 = MvPolynomial.C (2 / 3 : ℝ) * MvPolynomial.X 0 ^ 2 -
      MvPolynomial.C (Real.sqrt 3 / 3) * MvPolynomial.X 0 := rfl
@[simp] private lemma polyminChebLagr_one :
    polyminChebLagr_m1_k1 1 = 1 - MvPolynomial.C (4 / 3 : ℝ) * MvPolynomial.X 0 ^ 2 := rfl
@[simp] private lemma polyminChebLagr_two :
    polyminChebLagr_m1_k1 2 = MvPolynomial.C (2 / 3 : ℝ) * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (Real.sqrt 3 / 3) * MvPolynomial.X 0 := rfl

private lemma forall_fin_three {P : Fin 3 → Prop} :
    (∀ u : Fin 3, P u) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ ↦
    Fin.forall_fin_succ.mpr ⟨h0, Fin.forall_fin_two.mpr ⟨h1, h2⟩⟩⟩

/-- Verification that the `m = 1, k = 1` Chebyshev nodes, Chebyshev basis polynomials, and Lagrange
basis satisfy all standing assumptions (`o u ∈ hypercubeSet 1`, degree bounds `≤ 1` and `≤ 0`, and
`IsUnisolventLagrangeBasis 2`). -/
theorem polyminCheb_m1_k1_standing_assumptions :
    (∀ u : Fin 3, polyminChebNodes_m1_k1 u ∈ hypercubeSet 1) ∧
      (∀ j : Fin 2, (polyminChebBasisG_m1_k1 j).totalDegree ≤ 1) ∧
      (∀ j : Fin 1, (polyminChebBasisGtilde_m1_k1 j).totalDegree ≤ 0) ∧
      IsUnisolventLagrangeBasis 2 polyminChebNodes_m1_k1 polyminChebLagr_m1_k1 := by
  have hsqrt_nn : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hsqrt_le : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hmul3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hdegX2 : (MvPolynomial.X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_pow _ 2).trans (by simp [MvPolynomial.totalDegree_X])
  have hdegX1 : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 2 := by
    simp [MvPolynomial.totalDegree_X]
  refine ⟨forall_fin_three.mpr ⟨fun _ ↦ ⟨by change -1 ≤ -Real.sqrt 3 / 2; linarith,
      by change -Real.sqrt 3 / 2 ≤ 1; linarith⟩,
    fun _ ↦ ⟨by change (-1 : ℝ) ≤ 0; norm_num, by change (0 : ℝ) ≤ 1; norm_num⟩,
    fun _ ↦ ⟨by change -1 ≤ Real.sqrt 3 / 2; linarith,
      by change Real.sqrt 3 / 2 ≤ 1; linarith⟩⟩,
    Fin.forall_fin_two.mpr ⟨by simp [polyminChebBasisG_m1_k1],
      by simp [polyminChebBasisG_m1_k1, MvPolynomial.totalDegree_X]⟩,
    Fin.forall_fin_one.mpr (by simp [polyminChebBasisGtilde_m1_k1]),
    isUnisolventLagrangeBasis_of_card_eq (by decide) (forall_fin_three.mpr ⟨?_, ?_, ?_⟩) ?_⟩
  · exact (totalDegree_sub_le _ _).trans
      (max_le ((totalDegree_C_mul_le _ _).trans hdegX2)
        ((totalDegree_C_mul_le _ _).trans hdegX1))
  · exact (totalDegree_sub_le _ _).trans
      (max_le (by simp) ((totalDegree_C_mul_le _ _).trans hdegX2))
  · exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((totalDegree_C_mul_le _ _).trans hdegX2)
        ((totalDegree_C_mul_le _ _).trans hdegX1))
  · refine forall_fin_three.mpr ⟨forall_fin_three.mpr ⟨?_, ?_, ?_⟩,
      forall_fin_three.mpr ⟨?_, ?_, ?_⟩, forall_fin_three.mpr ⟨?_, ?_, ?_⟩⟩
    · simp only [polyminChebNodes_zero, polyminChebLagr_zero, map_sub, map_mul, map_pow,
        MvPolynomial.eval_C, MvPolynomial.eval_X, ↓reduceIte]
      linear_combination (1 : ℝ) / 6 * hsq3 + (1 : ℝ) / 6 * hmul3
    · simp only [polyminChebNodes_zero, polyminChebLagr_one, map_sub, map_one, map_mul, map_pow,
        MvPolynomial.eval_C, MvPolynomial.eval_X, Fin.reduceEq, ↓reduceIte]
      linear_combination -(1 : ℝ) / 3 * hsq3
    · simp only [polyminChebNodes_zero, polyminChebLagr_two, map_add, map_mul, map_pow,
        MvPolynomial.eval_C, MvPolynomial.eval_X, Fin.reduceEq, ↓reduceIte]
      linear_combination (1 : ℝ) / 6 * hsq3 - (1 : ℝ) / 6 * hmul3
    · simp [polyminChebNodes_one, polyminChebLagr_zero]
    · simp [polyminChebNodes_one, polyminChebLagr_one]
    · simp [polyminChebNodes_one, polyminChebLagr_two]
    · simp only [polyminChebNodes_two, polyminChebLagr_zero, map_sub, map_mul, map_pow,
        MvPolynomial.eval_C, MvPolynomial.eval_X, Fin.reduceEq, ↓reduceIte]
      linear_combination (1 : ℝ) / 6 * hsq3 - (1 : ℝ) / 6 * hmul3
    · simp only [polyminChebNodes_two, polyminChebLagr_one, map_sub, map_one, map_mul, map_pow,
        MvPolynomial.eval_C, MvPolynomial.eval_X, Fin.reduceEq, ↓reduceIte]
      linear_combination -(1 : ℝ) / 3 * hsq3
    · simp only [polyminChebNodes_two, polyminChebLagr_two, map_add, map_mul, map_pow,
        MvPolynomial.eval_C, MvPolynomial.eval_X, ↓reduceIte]
      linear_combination (1 : ℝ) / 6 * hsq3 + (1 : ℝ) / 6 * hmul3

/-- **Un-Square-Rooted Putinar Matrix Counterexample for Polynomial Minimization** (`m = 1, k = 1`):
for Chebyshev nodes $o = (-\sqrt{3}/2, 0, \sqrt{3}/2) \in [-1, 1]^3$, Chebyshev basis
$g = (1, X_0)$ and $\tilde{g} = (1)$, and $f(X_0) = -X_0^2$ (whose true minimum on $[-1, 1]$ is
$f(1) = -1$), every standing assumption holds, yet `polyminNF` with `putinarMatricesRaw` has
optimal solution $\rho^\star = (8/15, -1/15, 8/15)$ and exact optimal value $-4/5 > -1 = f(1)$. -/
theorem polymin_raw_counterexample_m1_k1 :
    let o := polyminChebNodes_m1_k1
    let g := polyminChebBasisG_m1_k1
    let gtilde := polyminChebBasisGtilde_m1_k1
    let lagr := polyminChebLagr_m1_k1
    let f : MvPolynomial (Fin 1) ℝ := -(MvPolynomial.X 0 ^ 2)
    let fBar : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 fun u ↦ MvPolynomial.eval (o u) f
    let Praw := putinarMatricesRaw g gtilde o
    let ρStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![8 / 15, -1 / 15, 8 / 15]
    let xStar : Fin 1 → ℝ := fun _ ↦ 1
    (∀ u : Fin 3, o u ∈ hypercubeSet 1) ∧
      IsUnisolventLagrangeBasis 2 o lagr ∧
      f.totalDegree ≤ 2 ∧
      xStar ∈ hypercubeSet 1 ∧
      MvPolynomial.eval xStar f = -1 ∧
      (polyminNF Praw fBar).IsPrimalOptimal ρStar ∧
      (polyminNF Praw fBar).primalObj ρStar = -4 / 5 ∧
      (polyminNF Praw fBar).primalOptVal = ((-4 / 5 : ℝ) : EReal) ∧
      (MvPolynomial.eval xStar f : EReal) < (polyminNF Praw fBar).primalOptVal := by
  dsimp only
  obtain ⟨ho, _, _, hlagr⟩ := polyminCheb_m1_k1_standing_assumptions
  let o := polyminChebNodes_m1_k1
  let g := polyminChebBasisG_m1_k1
  let gtilde := polyminChebBasisGtilde_m1_k1
  let f : MvPolynomial (Fin 1) ℝ := -(MvPolynomial.X 0 ^ 2)
  let fBar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun u ↦ MvPolynomial.eval (o u) f
  let Praw := putinarMatricesRaw g gtilde o
  let ρStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![8 / 15, -1 / 15, 8 / 15]
  let xStar : Fin 1 → ℝ := fun _ ↦ 1
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hmul3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hf_deg : f.totalDegree ≤ 2 :=
    (totalDegree_neg_le _).trans
      ((MvPolynomial.totalDegree_pow _ 2).trans (by simp [MvPolynomial.totalDegree_X]))
  have hxStar : xStar ∈ hypercubeSet 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hevalStar : MvPolynomial.eval xStar f = -1 := by simp [f, xStar]
  have hfBar0 : MvPolynomial.eval (o 0) f = -3 / 4 := by
    simp only [f, o, polyminChebNodes_zero, map_neg, map_pow, MvPolynomial.eval_X]
    have : (-Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 := by ring
    rw [this, hsq3]; norm_num
  have hfBar1 : MvPolynomial.eval (o 1) f = 0 := by simp [f, o, polyminChebNodes_one]
  have hfBar2 : MvPolynomial.eval (o 2) f = -3 / 4 := by
    simp only [f, o, polyminChebNodes_two, map_neg, map_pow, MvPolynomial.eval_X]
    have : (Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 := by ring
    rw [this, hsq3]; norm_num
  let i1 : Fin 1 := 0
  let j0 : Fin (putinarColSizes 1 2 1 i1.succ) := ⟨0, by decide⟩
  have hPraw1_0 : Praw i1.succ 0 j0 = 1 / 4 := by
    change MvPolynomial.eval (o 0) (gtilde 0) * (1 - (o 0 0) ^ 2) = 1 / 4
    simp only [gtilde, polyminChebBasisGtilde_m1_k1, o, polyminChebNodes_zero,
      Matrix.cons_val_zero, map_one, one_mul]
    have : (-Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 := by ring
    rw [this, hsq3]; norm_num
  have hPraw1_1 : Praw i1.succ 1 j0 = 1 := by
    change MvPolynomial.eval (o 1) (gtilde 0) * (1 - (o 1 0) ^ 2) = 1
    simp [gtilde, polyminChebBasisGtilde_m1_k1, o, polyminChebNodes_one]
  have hPraw1_2 : Praw i1.succ 2 j0 = 1 / 4 := by
    change MvPolynomial.eval (o 2) (gtilde 0) * (1 - (o 2 0) ^ 2) = 1 / 4
    simp only [gtilde, polyminChebBasisGtilde_m1_k1, o, polyminChebNodes_two,
      Matrix.cons_val_zero, map_one, one_mul]
    have : (Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 := by ring
    rw [this, hsq3]; norm_num
  have hlow : ∀ ρ ∈ (polyminNF Praw fBar).primalFeasible,
      -4 / 5 ≤ (polyminNF Praw fBar).primalObj ρ := fun ρ hρ ↦ by
    obtain ⟨hone, hdual⟩ := (polyminNF_mem_primalFeasible_iff Praw fBar ρ).mp hρ
    rw [inner_onesVec_left, Fin.sum_univ_three] at hone
    have hM1 := posSemidef_diag_nonneg (hdual i1.succ) j0
    rw [transpose_mul_diagonal_mul_apply, Fin.sum_univ_three, hPraw1_0, hPraw1_1, hPraw1_2] at hM1
    change ρ 0 + ρ 1 + ρ 2 = 1 at hone
    change 0 ≤ ρ 0 * (1 / 4) * (1 / 4) + ρ 1 * 1 * 1 + ρ 2 * (1 / 4) * (1 / 4) at hM1
    rw [polyminNF_primalObj, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, fBar]
    change -4 / 5 ≤ ρ.ofLp 0 * MvPolynomial.eval (o 0) f +
      ρ.ofLp 1 * MvPolynomial.eval (o 1) f + ρ.ofLp 2 * MvPolynomial.eval (o 2) f
    rw [hfBar0, hfBar1, hfBar2]; linarith
  have hStar_feas : ρStar ∈ (polyminNF Praw fBar).primalFeasible := by
    rw [polyminNF_mem_primalFeasible_iff]
    refine ⟨?_, Fin.forall_fin_succ.mpr ⟨?_, Fin.forall_fin_one.mpr ?_⟩⟩
    · rw [inner_onesVec_left, Fin.sum_univ_three]
      change (8 / 15 : ℝ) + (-1 / 15) + 8 / 15 = 1; norm_num
    · let P₀ : Matrix (Fin 3) (Fin 2) ℝ := Praw 0
      change (P₀ᵀ * Matrix.diagonal ρStar.ofLp * P₀).PosSemidef
      have hM0 : P₀ᵀ * Matrix.diagonal ρStar.ofLp * P₀ = Matrix.diagonal ![1, 4 / 5] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          rw [transpose_mul_diagonal_mul_apply, Fin.sum_univ_three] <;>
          simp only [P₀, Praw, putinarMatricesRaw_zero_apply, g, polyminChebBasisG_m1_k1, o,
            polyminChebNodes_zero, polyminChebNodes_one, polyminChebNodes_two, ρStar,
            Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, map_one,
            MvPolynomial.eval_X, Matrix.diagonal_apply, ↓reduceIte, Fin.reduceEq]
        · change (8 / 15 : ℝ) * 1 * 1 + (-1 / 15) * 1 * 1 + (8 / 15) * 1 * 1 = 1; norm_num
        · change (8 / 15 : ℝ) * 1 * (-Real.sqrt 3 / 2) + (-1 / 15) * 1 * 0 +
            (8 / 15) * 1 * (Real.sqrt 3 / 2) = 0; ring
        · change (8 / 15 : ℝ) * (-Real.sqrt 3 / 2) * 1 + (-1 / 15) * 0 * 1 +
            (8 / 15) * (Real.sqrt 3 / 2) * 1 = 0; ring
        · change (8 / 15 : ℝ) * (-Real.sqrt 3 / 2) * (-Real.sqrt 3 / 2) +
            (-1 / 15) * 0 * 0 + (8 / 15) * (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 4 / 5
          linear_combination (4 : ℝ) / 15 * hmul3
      rw [hM0]
      exact Matrix.PosSemidef.diagonal (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)
    · let P₁ : Matrix (Fin 3) (Fin 1) ℝ := Praw i1.succ
      change (P₁ᵀ * Matrix.diagonal ρStar.ofLp * P₁).PosSemidef
      have hM1 : P₁ᵀ * Matrix.diagonal ρStar.ofLp * P₁ = 0 := by
        ext i j; fin_cases i; fin_cases j
        rw [transpose_mul_diagonal_mul_apply, Fin.sum_univ_three]
        change ρStar.ofLp 0 * Praw i1.succ 0 j0 * Praw i1.succ 0 j0 +
            ρStar.ofLp 1 * Praw i1.succ 1 j0 * Praw i1.succ 1 j0 +
            ρStar.ofLp 2 * Praw i1.succ 2 j0 * Praw i1.succ 2 j0 = 0
        rw [hPraw1_0, hPraw1_1, hPraw1_2]
        change (8 / 15 : ℝ) * (1 / 4) * (1 / 4) + (-1 / 15) * 1 * 1 +
          (8 / 15) * (1 / 4) * (1 / 4) = 0
        norm_num
      rw [hM1]; exact Matrix.PosSemidef.zero
  have hStar_obj : (polyminNF Praw fBar).primalObj ρStar = -4 / 5 := by
    rw [polyminNF_primalObj, PiLp.inner_apply, Fin.sum_univ_three]
    change ρStar.ofLp 0 * MvPolynomial.eval (o 0) f +
        ρStar.ofLp 1 * MvPolynomial.eval (o 1) f +
        ρStar.ofLp 2 * MvPolynomial.eval (o 2) f = -4 / 5
    rw [hfBar0, hfBar1, hfBar2]
    change (8 / 15 : ℝ) * (-3 / 4) + (-1 / 15) * 0 + (8 / 15) * (-3 / 4) = -4 / 5
    norm_num
  have hStar_opt : (polyminNF Praw fBar).IsPrimalOptimal ρStar :=
    ⟨hStar_feas, fun ρ hρ ↦ hStar_obj ▸ hlow ρ hρ⟩
  have hOptVal : (polyminNF Praw fBar).primalOptVal = ((-4 / 5 : ℝ) : EReal) :=
    hStar_obj ▸ (ConicProgram.isPrimalOptimal_iff_primalOptVal_eq.mp hStar_opt).2
  refine ⟨ho, hlagr, hf_deg, hxStar, hevalStar, hStar_opt, hStar_obj, hOptVal, ?_⟩
  rw [hevalStar, hOptVal]
  exact EReal.coe_lt_coe_iff.mpr (by norm_num)

/-- On the exact same `m = 1, k = 1` Chebyshev instance, replacing `putinarMatricesRaw` by the
repaired `putinarMatrices` yields the exact minimum `primalOptVal = -1 = eval (fun _ ↦ 1) f`. -/
theorem polymin_repaired_exact_m1_k1 :
    let o := polyminChebNodes_m1_k1
    let g := polyminChebBasisG_m1_k1
    let gtilde := polyminChebBasisGtilde_m1_k1
    let f : MvPolynomial (Fin 1) ℝ := -(MvPolynomial.X 0 ^ 2)
    let fBar : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 fun u ↦ MvPolynomial.eval (o u) f
    let Prep := putinarMatrices g gtilde o
    (polyminNF Prep fBar).primalOptVal = ((-1 : ℝ) : EReal) := by
  dsimp only
  obtain ⟨ho, hg, hgtilde, hlagr⟩ := polyminCheb_m1_k1_standing_assumptions
  let o := polyminChebNodes_m1_k1
  let g := polyminChebBasisG_m1_k1
  let gtilde := polyminChebBasisGtilde_m1_k1
  let f : MvPolynomial (Fin 1) ℝ := -(MvPolynomial.X 0 ^ 2)
  let fBar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun u ↦ MvPolynomial.eval (o u) f
  let Prep := putinarMatrices g gtilde o
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hf_deg : f.totalDegree ≤ 2 :=
    (totalDegree_neg_le _).trans
      ((MvPolynomial.totalDegree_pow _ 2).trans (by simp [MvPolynomial.totalDegree_X]))
  have hle : (polyminNF Prep fBar).primalOptVal ≤ ((-1 : ℝ) : EReal) := by
    have h1 := polyminNF_repaired_le_eval (le_rfl : 1 ≤ 1) ho hg hgtilde hlagr hf_deg
      (fBar := fBar) (fun _ ↦ rfl) (x := fun _ ↦ 1) (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    simpa [f] using h1
  refine le_antisymm hle ?_
  rw [ConicProgram.primalOptVal_def, le_sInf_iff, Set.forall_mem_image]
  intro ρ hρ
  rw [EReal.coe_le_coe_iff]
  obtain ⟨hone, hdual⟩ := (polyminNF_mem_primalFeasible_iff Prep fBar ρ).mp hρ
  let i1 : Fin 1 := 0
  let j0 : Fin (putinarColSizes 1 2 1 i1.succ) := ⟨0, by decide⟩
  have hPrep1_0 : Prep i1.succ 0 j0 = 1 / 2 := by
    change MvPolynomial.eval (o 0) (gtilde 0) * Real.sqrt (1 - (o 0 0) ^ 2) = 1 / 2
    simp only [gtilde, polyminChebBasisGtilde_m1_k1, o, polyminChebNodes_zero,
      Matrix.cons_val_zero, map_one, one_mul]
    have : 1 - (-Real.sqrt 3 / 2) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      have h : (-Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 := by ring
      rw [h, hsq3]; norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hPrep1_1 : Prep i1.succ 1 j0 = 1 := by
    change MvPolynomial.eval (o 1) (gtilde 0) * Real.sqrt (1 - (o 1 0) ^ 2) = 1
    simp [gtilde, polyminChebBasisGtilde_m1_k1, o, polyminChebNodes_one]
  have hPrep1_2 : Prep i1.succ 2 j0 = 1 / 2 := by
    change MvPolynomial.eval (o 2) (gtilde 0) * Real.sqrt (1 - (o 2 0) ^ 2) = 1 / 2
    simp only [gtilde, polyminChebBasisGtilde_m1_k1, o, polyminChebNodes_two,
      Matrix.cons_val_zero, map_one, one_mul]
    have : 1 - (Real.sqrt 3 / 2) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      have h : (Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 := by ring
      rw [h, hsq3]; norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hM1 := posSemidef_diag_nonneg (hdual i1.succ) j0
  rw [transpose_mul_diagonal_mul_apply, Fin.sum_univ_three, hPrep1_0, hPrep1_1, hPrep1_2] at hM1
  rw [inner_onesVec_left, Fin.sum_univ_three] at hone
  change ρ.ofLp 0 + ρ.ofLp 1 + ρ.ofLp 2 = 1 at hone
  change 0 ≤ ρ.ofLp 0 * (1 / 2) * (1 / 2) + ρ.ofLp 1 * 1 * 1 + ρ.ofLp 2 * (1 / 2) * (1 / 2) at hM1
  have hfBar0 : MvPolynomial.eval (o 0) f = -3 / 4 := by
    simp only [f, o, polyminChebNodes_zero, map_neg, map_pow, MvPolynomial.eval_X]
    have : (-Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 := by ring
    rw [this, hsq3]; norm_num
  have hfBar1 : MvPolynomial.eval (o 1) f = 0 := by simp [f, o, polyminChebNodes_one]
  have hfBar2 : MvPolynomial.eval (o 2) f = -3 / 4 := by
    simp only [f, o, polyminChebNodes_two, map_neg, map_pow, MvPolynomial.eval_X]
    have : (Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 := by ring
    rw [this, hsq3]; norm_num
  rw [polyminNF_primalObj, PiLp.inner_apply, Fin.sum_univ_three]
  change -1 ≤ ρ.ofLp 0 * MvPolynomial.eval (o 0) f +
    ρ.ofLp 1 * MvPolynomial.eval (o 1) f + ρ.ofLp 2 * MvPolynomial.eval (o 2) f
  rw [hfBar0, hfBar1, hfBar2]; linarith

end Papers.arxiv_2005_01136
