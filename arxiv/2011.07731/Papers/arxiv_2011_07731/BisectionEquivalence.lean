/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vinesha Peiris, Nadezda Sukhorukova, "The extension of linear inequality method for generalised
rational Chebyshev approximation to approximation by general quasilinear functions",
arXiv:2011.07731 (v1), https://arxiv.org/abs/2011.07731. Original paper copyright (c) 2020
Vinesha Peiris and Nadezda Sukhorukova, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2011_07731.QuasiconvexProblem
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Bisection Equivalence and Linear Inequality Method (Section 4)

Formalization of Section 4 of Vinesha Peiris and Nadezda Sukhorukova,
*The extension of linear inequality method for generalised rational Chebyshev approximation to
approximation by general quasilinear functions* (`Paper_August.tex`, `arXiv:2011.07731v1`):

1. **Sublevel representation and convex feasibility (Equations `(9)`–`(14)`)**:
   * `discreteQuasilinearFeasSet`: the discrete quasilinear feasibility set
     `{A ∈ D | ∀ i, f(t_i) - F(A, t_i) ≤ z ∧ F(A, t_i) - f(t_i) ≤ z}`
     (Equations `(19)`–`(21)`), proved convex whenever `F(·, t_i)` is quasilinear on `D`.
   * `discreteRationalLPFeasSet`: the discrete generalised rational linear programming constraints
     (Equations `(15)`–`(18)`), proved convex in `(A, B, u)` and shown equivalent (at `u = 0`) to
     the discrete rational sublevel set.
2. **Equivalence of the linear inequality method and quasiconvex bisection (`Algorithm 1`)**:
   * `linearInequalityIter` and `quasiconvexBisectionIter`: the iterative bisection sequences
     driven respectively by the linear inequality method (Equations `(4)`–`(6)`) and by the
     quasiconvex sublevel feasibility oracle for `genRationalObj`.
   * `linearInequalityIter_eq_quasiconvexBisectionIter`: exact step-by-step identity between the
     two algorithms for every iteration `k : ℕ`, showing that the linear inequality method is
     identical to quasiconvex bisection.
   * `linearInequalityIter_eq_strictDeltaLP`: equivalence with the `δ`-strengthened feasibility
     oracle.
   * `quasilinearBisection_convergence` and `quasilinearBisection_termination`: bracket invariants,
     `O(2^{-k})` suboptimality decay, and finite termination to any tolerance `ε > 0` for
     general quasilinear Chebyshev approximation.

## Main declarations

* `Papers.arxiv_2011_07731.discreteQuasilinearFeasSet`,
  `Papers.arxiv_2011_07731.convex_discreteQuasilinearFeasSet`,
  `Papers.arxiv_2011_07731.discreteRationalLPFeasSet`,
  `Papers.arxiv_2011_07731.convex_discreteRationalLPFeasSet`,
  `Papers.arxiv_2011_07731.discreteRationalLP_feasible_iff_chebyshevDeviation_le`.
* `Papers.arxiv_2011_07731.linearInequalityIter`,
  `Papers.arxiv_2011_07731.quasiconvexBisectionIter`,
  `Papers.arxiv_2011_07731.linearInequalityIter_eq_quasiconvexBisectionIter`,
  `Papers.arxiv_2011_07731.linearInequalityIter_eq_strictDeltaLP`,
  `Papers.arxiv_2011_07731.quasilinearBisection_convergence`,
  `Papers.arxiv_2011_07731.quasilinearBisection_termination`,
  `Papers.arxiv_2011_07731.errata_alg1_while_le_zero_steps`.

## Source correspondence

`Paper_August.tex` (`arXiv:2011.07731v1`), Section 4:
* Sublevel representation & constrained convex feasibility (Equations `(9)`–`(14)`):
  `Optimization.IsConvexSublevelRep.convex_feasibleSet`,
  `Optimization.convex_constrainedFeasibleSet`.
* Discrete rational LP (Equations `(15)`–`(18)`):
  `discreteRationalLPFeasSet`, `convex_discreteRationalLPFeasSet`,
  `discreteRationalLP_feasible_iff_chebyshevDeviation_le`.
* Discrete quasilinear feasibility (Equations `(19)`–`(21)`):
  `discreteQuasilinearFeasSet`, `convex_discreteQuasilinearFeasSet`.
* Algorithm 1 & equivalence theorem:
  `linearInequalityIter`, `quasiconvexBisectionIter`,
  `linearInequalityIter_eq_quasiconvexBisectionIter`,
  `linearInequalityIter_eq_strictDeltaLP`,
  `quasilinearBisection_convergence`, `quasilinearBisection_termination`.

## Formalization notes

See `README.md` (`## Formalization Notes`, Item 2) for the termination-loop inequality typo in
Algorithm 1 (line 350 of `Paper_August.tex`: `u - l ≤ ε` printed in place of `u - l ≥ ε`),
witnessed by `errata_alg1_while_le_zero_steps`.
-/

public section

open Set PaperLib

namespace Papers.arxiv_2011_07731

/-! ### 1. Discrete Quasilinear Feasibility and Rational LP -/

section Feasibility

/-- The `z`-level feasible parameter set for discrete Chebyshev approximation by a parametric
family `F(A, t)` at nodes `t : Fin N → ℝ`. -/
def discreteQuasilinearFeasSet {E : Type*} {N : ℕ} (D : Set E)
    (F : E → ℝ → ℝ) (f : ℝ → ℝ) (t : Fin N → ℝ) (z : ℝ) : Set E :=
  {A ∈ D | ∀ i : Fin N, f (t i) - F A (t i) ≤ z ∧ F A (t i) - f (t i) ≤ z}

/-- Unfolding identity for `discreteQuasilinearFeasSet`. -/
theorem discreteQuasilinearFeasSet_def {E : Type*} {N : ℕ} (D : Set E)
    (F : E → ℝ → ℝ) (f : ℝ → ℝ) (t : Fin N → ℝ) (z : ℝ) :
    discreteQuasilinearFeasSet D F f t z =
      {A ∈ D | ∀ i : Fin N, f (t i) - F A (t i) ≤ z ∧ F A (t i) - f (t i) ≤ z} := by
  unfold discreteQuasilinearFeasSet; rfl

@[simp, grind =]
theorem mem_discreteQuasilinearFeasSet_iff {E : Type*} {N : ℕ} {D : Set E}
    {F : E → ℝ → ℝ} {f : ℝ → ℝ} {t : Fin N → ℝ} {z : ℝ} {A : E} :
    A ∈ discreteQuasilinearFeasSet D F f t z ↔
      A ∈ D ∧ ∀ i : Fin N, f (t i) - F A (t i) ≤ z ∧ F A (t i) - f (t i) ≤ z := by
  unfold discreteQuasilinearFeasSet; rfl

/-- Convexity of the discrete quasilinear feasibility set when `A ↦ F(A, t_i)` is quasilinear on
`D` for every node `t_i`. -/
theorem convex_discreteQuasilinearFeasSet {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {N : ℕ} {D : Set E} (hD : Convex ℝ D)
    {F : E → ℝ → ℝ} (f : ℝ → ℝ) (t : Fin N → ℝ) (z : ℝ)
    (hql : ∀ i : Fin N, QuasilinearOn ℝ D (fun A ↦ F A (t i))) :
    Convex ℝ (discreteQuasilinearFeasSet D F f t z) := by
  have hset : discreteQuasilinearFeasSet D F f t z =
      D ∩ ⋂ i : Fin N, ({A ∈ D | f (t i) - F A (t i) ≤ z} ∩
        {A ∈ D | F A (t i) - f (t i) ≤ z}) := by
    ext A
    simp only [mem_discreteQuasilinearFeasSet_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨hA, hle⟩
      exact ⟨hA, fun i ↦ ⟨⟨hA, (hle i).1⟩, ⟨hA, (hle i).2⟩⟩⟩
    · rintro ⟨hA, hle⟩
      exact ⟨hA, fun i ↦ ⟨(hle i).1.2, (hle i).2.2⟩⟩
  rw [hset]
  refine hD.inter (convex_iInter fun i ↦ Convex.inter ?_ ?_)
  · exact (Optimization.quasilinearOn_const_sub (hql i) (f (t i))).1 z
  · exact (Optimization.quasilinearOn_sub_const (hql i) (f (t i))).1 z

/-- When `N > 0`, membership in `discreteQuasilinearFeasSet` coincides with the discrete
Chebyshev deviation being at most `z`. -/
theorem mem_discreteQuasilinearFeasSet_iff_chebyshevDeviation_le {E : Type*} {N : ℕ} [NeZero N]
    {D : Set E} {F : E → ℝ → ℝ} {f : ℝ → ℝ} {t : Fin N → ℝ} {z : ℝ} {A : E} :
    A ∈ discreteQuasilinearFeasSet D F f t z ↔
      A ∈ D ∧ Optimization.chebyshevDeviation F f (range t) A ≤ z := by
  have hK : (range t).Nonempty := ⟨t 0, mem_range_self 0⟩
  have hbdd : BddAbove ((fun s ↦ |F A s - f s|) '' range t) := by
    have hfin : ((fun s ↦ |F A s - f s|) '' range t).Finite :=
      (Set.finite_range t).image (fun s ↦ |F A s - f s|)
    exact hfin.bddAbove
  rw [mem_discreteQuasilinearFeasSet_iff, Optimization.chebyshevDeviation_le_iff hK hbdd]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro h _ ⟨i, rfl⟩
    exact ⟨(h i).2, (h i).1⟩
  · intro h i
    have hi := h (t i) (mem_range_self i)
    exact ⟨hi.2, hi.1⟩

/-- The feasible polyhedron of the discrete rational linear program in variables `(A, B, u)`:
1. `(f(t_i) - z) Bᵀ H(t_i) - Aᵀ G(t_i) ≤ u`,
2. `Aᵀ G(t_i) - (f(t_i) + z) Bᵀ H(t_i) ≤ u`,
3. `δ ≤ Bᵀ H(t_i)`. -/
def discreteRationalLPFeasSet {n m N : ℕ}
    (G : Fin (n + 1) → ℝ → ℝ) (H : Fin (m + 1) → ℝ → ℝ)
    (f : ℝ → ℝ) (t : Fin N → ℝ) (δ z : ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (m + 1)) × ℝ) :=
  {ABu | ∀ i : Fin N,
    (f (t i) - z) * linearFormEval ABu.2.1 H (t i) - linearFormEval ABu.1 G (t i) ≤ ABu.2.2 ∧
    linearFormEval ABu.1 G (t i) - (f (t i) + z) * linearFormEval ABu.2.1 H (t i) ≤ ABu.2.2 ∧
    δ ≤ linearFormEval ABu.2.1 H (t i)}

/-- Unfolding identity for `discreteRationalLPFeasSet`. -/
theorem discreteRationalLPFeasSet_def {n m N : ℕ}
    (G : Fin (n + 1) → ℝ → ℝ) (H : Fin (m + 1) → ℝ → ℝ)
    (f : ℝ → ℝ) (t : Fin N → ℝ) (δ z : ℝ) :
    discreteRationalLPFeasSet G H f t δ z =
      {ABu | ∀ i : Fin N,
        (f (t i) - z) * linearFormEval ABu.2.1 H (t i) - linearFormEval ABu.1 G (t i) ≤ ABu.2.2 ∧
        linearFormEval ABu.1 G (t i) - (f (t i) + z) * linearFormEval ABu.2.1 H (t i) ≤ ABu.2.2 ∧
        δ ≤ linearFormEval ABu.2.1 H (t i)} := by
  unfold discreteRationalLPFeasSet; rfl

@[simp, grind =]
theorem mem_discreteRationalLPFeasSet_iff {n m N : ℕ}
    {G : Fin (n + 1) → ℝ → ℝ} {H : Fin (m + 1) → ℝ → ℝ}
    {f : ℝ → ℝ} {t : Fin N → ℝ} {δ z : ℝ}
    {ABu : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (m + 1)) × ℝ} :
    ABu ∈ discreteRationalLPFeasSet G H f t δ z ↔
      ∀ i : Fin N,
        (f (t i) - z) * linearFormEval ABu.2.1 H (t i) - linearFormEval ABu.1 G (t i) ≤ ABu.2.2 ∧
        linearFormEval ABu.1 G (t i) - (f (t i) + z) * linearFormEval ABu.2.1 H (t i) ≤ ABu.2.2 ∧
        δ ≤ linearFormEval ABu.2.1 H (t i) := by
  unfold discreteRationalLPFeasSet; rfl

/-- Every constraint set of the discrete rational linear program is a convex polyhedron in
`(A, B, u)`. -/
theorem convex_discreteRationalLPFeasSet {n m N : ℕ}
    (G : Fin (n + 1) → ℝ → ℝ) (H : Fin (m + 1) → ℝ → ℝ)
    (f : ℝ → ℝ) (t : Fin N → ℝ) (δ z : ℝ) :
    Convex ℝ (discreteRationalLPFeasSet G H f t δ z) := by
  intro x hx y hy a b ha hb hab i
  rcases hx i with ⟨hx1, hx2, hx3⟩
  rcases hy i with ⟨hy1, hy2, hy3⟩
  have h1 : ∀ M₁ M₂ : ℝ, M₁ ≤ x.2.2 → M₂ ≤ y.2.2 →
      a * M₁ + b * M₂ ≤ a * x.2.2 + b * y.2.2 := fun M₁ M₂ hM₁ hM₂ ↦ by
    nlinarith
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
    linearFormEval_add, linearFormEval_smul]
  refine ⟨?_, ?_, ?_⟩
  · have := h1 _ _ hx1 hy1
    linarith
  · have := h1 _ _ hx2 hy2
    linarith
  · calc δ = (a + b) * δ := by rw [hab, one_mul]
      _ = a * δ + b * δ := by ring
      _ ≤ a * linearFormEval x.2.1 H (t i) + b * linearFormEval y.2.1 H (t i) := by nlinarith

/-- Equivalence between solvability of the discrete rational linear program at `u = 0` (i.e.
existence of `(A, B, 0) ∈ discreteRationalLPFeasSet`) and existence of `(A, B)` achieving discrete
Chebyshev deviation `≤ z` with positive denominators on the finite grid `{t_i}`. -/
theorem discreteRationalLP_feasible_iff_chebyshevDeviation_le {n m N : ℕ} [NeZero N]
    {G : Fin (n + 1) → ℝ → ℝ} {H : Fin (m + 1) → ℝ → ℝ}
    {f : ℝ → ℝ} {t : Fin N → ℝ} {δ z : ℝ} (hδ : 0 < δ) :
    (∃ A B, (A, B, (0 : ℝ)) ∈ discreteRationalLPFeasSet G H f t δ z) ↔
      ∃ A : EuclideanSpace ℝ (Fin (n + 1)), ∃ B : EuclideanSpace ℝ (Fin (m + 1)),
        (∀ i : Fin N, 0 < linearFormEval B H (t i)) ∧
        Optimization.chebyshevDeviation (genRationalEval G H) f (range t) (A, B) ≤ z := by
  have hK : (range t).Nonempty := ⟨t 0, mem_range_self 0⟩
  constructor
  · rintro ⟨A, B, hLP⟩
    have hpos : ∀ i : Fin N, 0 < linearFormEval B H (t i) := fun i ↦
      lt_of_lt_of_le hδ (hLP i).2.2
    refine ⟨A, B, hpos, ?_⟩
    have hbdd : BddAbove ((fun s ↦ |genRationalEval G H (A, B) s - f s|) '' range t) :=
      ((Set.finite_range t).image _).bddAbove
    rw [Optimization.chebyshevDeviation_le_iff hK hbdd]
    rintro _ ⟨i, rfl⟩
    obtain ⟨h1, h2, _⟩ := hLP i
    rw [genRationalEval_def]
    constructor
    · rw [sub_le_iff_le_add, div_le_iff₀ (hpos i)]
      linarith
    · have hle : f (t i) - z ≤ linearFormEval A G (t i) / linearFormEval B H (t i) := by
        rw [le_div_iff₀ (hpos i)]
        linarith
      linarith
  · rintro ⟨A, B, hpos, hdev⟩
    have hbdd : BddAbove ((fun s ↦ |genRationalEval G H (A, B) s - f s|) '' range t) :=
      ((Set.finite_range t).image _).bddAbove
    rw [Optimization.chebyshevDeviation_le_iff hK hbdd] at hdev
    have hm_pos : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ i : Fin N, m₀ ≤ linearFormEval B H (t i) := by
      let S : Finset ℝ := Finset.univ.image (fun i : Fin N ↦ linearFormEval B H (t i))
      have hSne : S.Nonempty :=
        ⟨linearFormEval B H (t 0), Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
      refine ⟨S.min' hSne, ?_, fun i ↦ S.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (S.min'_mem hSne)
      rw [← hi]
      exact hpos i
    obtain ⟨m₀, hm₀, hmin⟩ := hm_pos
    set κ : ℝ := δ / m₀
    have hκ : 0 < κ := div_pos hδ hm₀
    refine ⟨κ • A, κ • B, fun i ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hdev (t i) (mem_range_self i)
    rw [genRationalEval_def] at h1 h2
    have hdiv1 : linearFormEval A G (t i) ≤ (f (t i) + z) * linearFormEval B H (t i) := by
      have hle : linearFormEval A G (t i) / linearFormEval B H (t i) ≤ f (t i) + z := by linarith
      exact (div_le_iff₀ (hpos i)).mp hle
    have hdiv2 : (f (t i) - z) * linearFormEval B H (t i) ≤ linearFormEval A G (t i) := by
      have hle : f (t i) - z ≤ linearFormEval A G (t i) / linearFormEval B H (t i) := by linarith
      exact (le_div_iff₀ (hpos i)).mp hle
    simp only [linearFormEval_smul]
    refine ⟨?_, ?_, ?_⟩
    · have hle : (f (t i) - z) * (κ * linearFormEval B H (t i)) ≤ κ * linearFormEval A G (t i) := by
        calc (f (t i) - z) * (κ * linearFormEval B H (t i))
            = κ * ((f (t i) - z) * linearFormEval B H (t i)) := by ring
          _ ≤ κ * linearFormEval A G (t i) := mul_le_mul_of_nonneg_left hdiv2 hκ.le
      linarith
    · have hle : κ * linearFormEval A G (t i) ≤
          (f (t i) + z) * (κ * linearFormEval B H (t i)) := by
        calc κ * linearFormEval A G (t i)
            ≤ κ * ((f (t i) + z) * linearFormEval B H (t i)) :=
              mul_le_mul_of_nonneg_left hdiv1 hκ.le
          _ = (f (t i) + z) * (κ * linearFormEval B H (t i)) := by ring
      linarith
    · calc δ = κ * m₀ := by simp [κ]; field_simp [ne_of_gt hm₀]
        _ ≤ κ * linearFormEval B H (t i) := mul_le_mul_of_nonneg_left (hmin i) hκ.le

end Feasibility

/-! ### 2. Equivalence Between Linear Inequality Method and Quasiconvex Bisection -/

section BisectionEquivalence

/-- The `k`-th bracket `(M_l, M_u)` produced by the linear inequality method starting from
`(Ml₀, Mu₀)` for approximating `f` on `[c, d]` with bases `(G, H)`. -/
noncomputable def linearInequalityIter {n m : ℕ}
    (G : Fin (n + 1) → ℝ → ℝ) (H : Fin (m + 1) → ℝ → ℝ)
    (f : ℝ → ℝ) (c d Ml₀ Mu₀ : ℝ) (k : ℕ) : ℝ × ℝ :=
  Optimization.bisectionIter (genRationalFeas G H f c d) Ml₀ Mu₀ k

/-- Unfolding identity for `linearInequalityIter`. -/
theorem linearInequalityIter_def {n m : ℕ}
    (G : Fin (n + 1) → ℝ → ℝ) (H : Fin (m + 1) → ℝ → ℝ)
    (f : ℝ → ℝ) (c d Ml₀ Mu₀ : ℝ) (k : ℕ) :
    linearInequalityIter G H f c d Ml₀ Mu₀ k =
      Optimization.bisectionIter (genRationalFeas G H f c d) Ml₀ Mu₀ k := by
  unfold linearInequalityIter; rfl

/-- The `k`-th bracket `(l_k, u_k)` produced by the bisection method for quasiconvex optimization
applied to `genRationalObj G H f c d` over `Set.univ ×ˢ genRationalPosDom H c d`. -/
noncomputable def quasiconvexBisectionIter {n m : ℕ}
    (G : Fin (n + 1) → ℝ → ℝ) (H : Fin (m + 1) → ℝ → ℝ)
    (f : ℝ → ℝ) (c d l₀ u₀ : ℝ) (k : ℕ) : ℝ × ℝ :=
  let Ω : Set (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (m + 1))) :=
    univ ×ˢ genRationalPosDom H c d
  Optimization.bisectionIter (fun z ↦ ∃ AB ∈ Ω, genRationalObj G H f c d AB ≤ z) l₀ u₀ k

/-- Unfolding identity for `quasiconvexBisectionIter`. -/
theorem quasiconvexBisectionIter_def {n m : ℕ}
    (G : Fin (n + 1) → ℝ → ℝ) (H : Fin (m + 1) → ℝ → ℝ)
    (f : ℝ → ℝ) (c d l₀ u₀ : ℝ) (k : ℕ) :
    quasiconvexBisectionIter G H f c d l₀ u₀ k =
      let Ω : Set (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (m + 1))) :=
        univ ×ˢ genRationalPosDom H c d
      Optimization.bisectionIter (fun z ↦ ∃ AB ∈ Ω, genRationalObj G H f c d AB ≤ z) l₀ u₀ k := by
  unfold quasiconvexBisectionIter; rfl

/-- Step-by-step equivalence between the linear inequality method and quasiconvex bisection: for any
initial bracket `(l₀, u₀)` and any iteration index `k : ℕ`, `linearInequalityIter` produces the
exact same bracket as `quasiconvexBisectionIter` applied to `genRationalObj G H f c d`. -/
theorem linearInequalityIter_eq_quasiconvexBisectionIter {n m : ℕ}
    {G : Fin (n + 1) → ℝ → ℝ} {H : Fin (m + 1) → ℝ → ℝ}
    {f : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hf : ContinuousOn f (Icc c d))
    (hG : ∀ i, ContinuousOn (G i) (Icc c d))
    (hH : ∀ j, ContinuousOn (H j) (Icc c d))
    (l₀ u₀ : ℝ) (k : ℕ) :
    linearInequalityIter G H f c d l₀ u₀ k =
      quasiconvexBisectionIter G H f c d l₀ u₀ k := by
  rw [linearInequalityIter_def, quasiconvexBisectionIter_def]
  exact Optimization.bisectionIter_congr
    (fun _ ↦ genRationalFeas_iff_exists_obj_le hcd hf hG hH) l₀ u₀ k

/-- The continuous `δ`-strengthened linear inequality bisection sequence also coincides identically
with `linearInequalityIter` (and hence with `quasiconvexBisectionIter`) for any `δ > 0`. -/
theorem linearInequalityIter_eq_strictDeltaLP {n m : ℕ}
    {G : Fin (n + 1) → ℝ → ℝ} {H : Fin (m + 1) → ℝ → ℝ}
    {f : ℝ → ℝ} {c d δ : ℝ} (hcd : c ≤ d) (hδ : 0 < δ)
    (hH : ∀ j, ContinuousOn (H j) (Icc c d))
    (l₀ u₀ : ℝ) (k : ℕ) :
    Optimization.bisectionIter (genRationalStrictDeltaFeas G H f c d δ) l₀ u₀ k =
      linearInequalityIter G H f c d l₀ u₀ k :=
  Optimization.bisectionIter_congr
    (fun _ ↦ genRationalStrictDeltaFeas_iff_genRationalFeas hcd hδ hH) l₀ u₀ k

/-- Correctness and geometric convergence of the quasiconvex bisection method for general Chebyshev
approximation by a parametric family `F(A, t)` over a parameter set `D`: every iterate `k` brackets
the optimal value `p* = inf_{A ∈ D} Φ(A)` and yields a feasible `A ∈ D` with deviation at most
`p* + (u₀ - l₀) / 2 ^ k`. -/
theorem quasilinearBisection_convergence {E : Type*}
    {D : Set E} (hD : D.Nonempty)
    {F : E → ℝ → ℝ} {f : ℝ → ℝ} {c d l₀ u₀ : ℝ} (hcd : c ≤ d)
    (hf : ContinuousOn f (Icc c d))
    (hF_cont : ∀ A ∈ D, ContinuousOn (F A) (Icc c d)) :
    let Φ := Optimization.chebyshevDeviation F f (Icc c d)
    let P := fun z ↦ ∃ A ∈ D, Φ A ≤ z
    l₀ ≤ sInf (Φ '' D) → P u₀ → ∀ k : ℕ,
      (Optimization.bisectionIter P l₀ u₀ k).1 ≤ sInf (Φ '' D) ∧
      sInf (Φ '' D) ≤ (Optimization.bisectionIter P l₀ u₀ k).2 ∧
      (∃ A ∈ D, Φ A ≤ sInf (Φ '' D) + (u₀ - l₀) / (2 : ℝ) ^ k) := by
  intro Φ P hl₀ hu₀ k
  have hIcc : (Icc c d).Nonempty := nonempty_Icc.mpr hcd
  have hbdd : BddBelow (Φ '' D) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨A, hA, rfl⟩
    have hcont : ContinuousOn (fun t ↦ |F A t - f t|) (Icc c d) :=
      ((hF_cont A hA).sub hf).abs
    exact Optimization.chebyshevDeviation_nonneg hIcc
      (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  have hbr := Optimization.bisectionIter_brackets_sInf hD hbdd (fun _ ↦ Iff.rfl) hl₀ hu₀ k
  have hfeas := Optimization.bisectionIter_exists_feasible_le hD hbdd (fun _ ↦ Iff.rfl) hl₀ hu₀ k
  obtain ⟨A, hAD, _, hbound⟩ := hfeas
  exact ⟨hbr.1, hbr.2.1, A, hAD, hbound⟩

/-- Finite termination of quasiconvex bisection for any prescribed tolerance `ε > 0`: after `N`
steps, the bracket width and suboptimality gap are strictly less than `ε`. -/
theorem quasilinearBisection_termination {E : Type*} {D : Set E} (hD : D.Nonempty)
    {Φ : E → ℝ} (hbdd : BddBelow (Φ '' D))
    {l₀ u₀ ε : ℝ} (hl₀ : l₀ ≤ sInf (Φ '' D))
    (hu₀ : ∃ A ∈ D, Φ A ≤ u₀) (hε : 0 < ε) :
    let P := fun z ↦ ∃ A ∈ D, Φ A ≤ z
    ∃ N : ℕ,
      (Optimization.bisectionIter P l₀ u₀ N).2 - (Optimization.bisectionIter P l₀ u₀ N).1 < ε ∧
      (Optimization.bisectionIter P l₀ u₀ N).2 - sInf (Φ '' D) < ε ∧
      ∃ A ∈ D, Φ A < sInf (Φ '' D) + ε := by
  intro P
  obtain ⟨N, hN⟩ := Optimization.exists_bisectionIter_width_lt P l₀ u₀ hε
  have hbr := Optimization.bisectionIter_brackets_sInf hD hbdd (fun _ ↦ Iff.rfl) hl₀ hu₀ N
  have hsub : (Optimization.bisectionIter P l₀ u₀ N).2 - sInf (Φ '' D) < ε := by linarith
  obtain ⟨A, hAD, hΦA⟩ := hbr.2.2
  exact ⟨N, hN, hsub, A, hAD, by linarith⟩

/-- Concrete sharpness witness for the bisection continuation guard: on the generalised rational
approximation instance `f(t) = t` on `[0, 1]` with constant bases `G₀ = H₀ = 1`, initial bracket
`(0, 1)`, and tolerance `ε = 1/8 > 0`, the initial width violates `u₀ - l₀ ≤ ε` (so a literal
`while u - l ≤ ε` loop executes zero iterations with width `1 > ε`), whereas `4` iterations of
`linearInequalityIter` reduce the bracket width to `1/16 < ε`. -/
theorem errata_alg1_while_le_zero_steps :
    let G : Fin 1 → ℝ → ℝ := monomialBasis 0
    let H : Fin 1 → ℝ → ℝ := monomialBasis 0
    let f : ℝ → ℝ := id
    let l₀ : ℝ := 0
    let u₀ : ℝ := 1
    let ε : ℝ := 1 / 8
    0 < ε ∧ ¬ (u₀ - l₀ ≤ ε) ∧
      (linearInequalityIter G H f 0 1 l₀ u₀ 0).2 -
        (linearInequalityIter G H f 0 1 l₀ u₀ 0).1 > ε ∧
      (linearInequalityIter G H f 0 1 l₀ u₀ 4).2 -
        (linearInequalityIter G H f 0 1 l₀ u₀ 4).1 < ε := by
  intro G H f l₀ u₀ ε
  refine ⟨by norm_num [ε], by norm_num [l₀, u₀, ε], ?_, ?_⟩
  · rw [linearInequalityIter_def, Optimization.bisectionIter_zero]
    norm_num [l₀, u₀, ε]
  · rw [linearInequalityIter_def, Optimization.bisectionIter_width]
    norm_num [l₀, u₀, ε]

end BisectionEquivalence

end Papers.arxiv_2011_07731
