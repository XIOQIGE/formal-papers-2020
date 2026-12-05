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

public import PaperLib.Optimization.Convex.QuasiconvexBisection.Basic
public import PaperLib.Optimization.Convex.QuasiconvexBisection.Bisection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.Compact

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic

/-!
# Generalised Rational Chebyshev Approximation and Quasiconvexity Foundations

Formalization of Sections 2 and 3 of Vinesha Peiris and Nadezda Sukhorukova,
*The extension of linear inequality method for generalised rational Chebyshev approximation to
approximation by general quasilinear functions* (`Paper_August.tex`,
`arXiv:2011.07731v1`), using genuine real Euclidean spaces `EuclideanSpace ℝ (Fin _)` and
canonical Mathlib convexity/quasiconvexity predicates (`Convex`, `QuasiconvexOn`, `QuasiconcaveOn`,
`QuasilinearOn`):

1. **Generalised rational and polynomial rational forms (Section 2.1)**:
   * `monomialBasis`: the monomial basis `(1, t, ..., t^n)` on `ℝ`.
   * `linearFormEval`: linear combinations `Aᵀ G(t) = ∑ i, A i * G i t` on
     `EuclideanSpace ℝ (Fin (n + 1))`.
   * `genRationalEval`: ratio `(Aᵀ G(t)) / (Bᵀ H(t))`.
   * `genRationalPosDom`: the strict denominator-positivity constraint set
     `{B : EuclideanSpace ℝ (Fin (m + 1)) | ∀ t ∈ Set.Icc c d, 0 < Bᵀ H(t)}`, proved to be convex
     and (when `H` is continuous on `[c, d]`) open in `EuclideanSpace ℝ (Fin (m + 1))`.
   * `genRationalObj`: uniform Chebyshev deviation on `[c, d]`, specializing to classical `(n, m)`
     rational Chebyshev approximation when `G` and `H` are monomial bases.
2. **Linear inequality method and discretised linear programs (Section 2.2)**:
   * `genRationalFeas`, `genRationalStrictDeltaFeas`, `genRationalInftyBounds_bracket`: the sublevel
     feasibility system `f(t) - Aᵀ G(t) / Bᵀ H(t) ≤ z`, `Aᵀ G(t) / Bᵀ H(t) - f(t) ≤ z`,
     `Bᵀ H(t) > 0` on `[c, d]`, its `δ`-strengthened variant, and initial bracket
     `[0, max f - min f]`.
3. **Quasiconvexity equivalences and Chebyshev approximation lemma (Sections 3.1–3.2)**:
   * `quasiconvex_def1_iff_def2`: equivalence of de Finetti's convex-combination inequality
     (Definition 1) and convex sublevel sets (Definition 2).
   * `quasiconcave_iff_superlevel_convex`: superlevel characterization of quasiconcavity
     (Definition 3).
   * `genRationalEval_quasilinearOn`: quasilinearity of `genRationalEval` on
     `Set.univ ×ˢ genRationalPosDom H c d`.
   * `genRationalObj_quasiconvexOn`: quasiconvexity of the generalised rational Chebyshev objective
     (Equation `(2)`) on `Set.univ ×ˢ genRationalPosDom H c d`.
   * `chebyshev_quasilinear_quasiconvexOn`: formalization of Lemma 1 (Equation `(8)`): Chebyshev
     approximation by any family `F(A, t)` quasilinear in `A` is quasiconvex on the parameter set
     `D`.

## Main declarations

* `Papers.arxiv_2011_07731.monomialBasis`, `Papers.arxiv_2011_07731.linearFormEval`,
  `Papers.arxiv_2011_07731.genRationalEval`, `Papers.arxiv_2011_07731.genRationalPosDom`,
  `Papers.arxiv_2011_07731.genRationalObj`, `Papers.arxiv_2011_07731.genRationalFeas`,
  `Papers.arxiv_2011_07731.genRationalStrictDeltaFeas`.
* `Papers.arxiv_2011_07731.convex_genRationalPosDom`,
  `Papers.arxiv_2011_07731.isOpen_genRationalPosDom`,
  `Papers.arxiv_2011_07731.genRationalObj_monomialBasis_eq`,
  `Papers.arxiv_2011_07731.genRationalInftyBounds_bracket`,
  `Papers.arxiv_2011_07731.genRationalInftyBounds_bracket_monomial`.
* `Papers.arxiv_2011_07731.quasiconvex_def1_iff_def2`,
  `Papers.arxiv_2011_07731.quasiconcave_iff_superlevel_convex`,
  `Papers.arxiv_2011_07731.genRationalEval_quasilinearOn`,
  `Papers.arxiv_2011_07731.genRationalObj_quasiconvexOn`,
  `Papers.arxiv_2011_07731.chebyshev_quasilinear_quasiconvexOn`,
  `Papers.arxiv_2011_07731.chebyshev_quasilinear_quasiconvexOn_discrete`.

## Source correspondence

`Paper_August.tex` (`arXiv:2011.07731v1`):
* Section 2.1 (Equations `(1)`–`(3)`):
  `monomialBasis`, `linearFormEval`, `genRationalEval`, `genRationalPosDom`,
  `convex_genRationalPosDom`, `isOpen_genRationalPosDom`, `genRationalObj`,
  `genRationalObj_monomialBasis_eq`.
* Section 2.2 (Step 0 and Equations `(4)`–`(7)`): `genRationalFeas`, `genRationalStrictDeltaFeas`,
  `genRationalInftyBounds_bracket`, `genRationalInftyBounds_bracket_monomial`.
* Section 3.1 (Definitions 1–4):
  `quasiconvex_def1_iff_def2`, `quasiconcave_iff_superlevel_convex`,
  `genRationalEval_quasilinearOn`, `genRationalObj_quasiconvexOn`.
* Section 3.2 (Lemma 1 and Equation `(8)`):
  `chebyshev_quasilinear_quasiconvexOn`, `chebyshev_quasilinear_quasiconvexOn_discrete`.

## Formalization notes

See `README.md` (`## Formalization Notes`, Item 1) regarding the constant-representability
hypotheses (`hB₀`, `hconst`) in `genRationalInftyBounds_bracket` for Section 2.2 Step 0 in the
generalized rational setting (alongside the minor `[a, b]` vs `[c, d]` interval typo), and the
unconditional monomial specialization `genRationalInftyBounds_bracket_monomial`.
-/

public section

open Set PaperLib

namespace Papers.arxiv_2011_07731

/-! ### 1. Generalised Rational Approximation Formulation -/

section Formulation

/-- Classical monomial basis `(1, t, ..., t^n)` of degree `n` on `ℝ`. -/
def monomialBasis (n : ℕ) (i : Fin (n + 1)) (t : ℝ) : ℝ := t ^ (i : ℕ)

@[simp, grind =]
theorem monomialBasis_apply (n : ℕ) (i : Fin (n + 1)) (t : ℝ) :
    monomialBasis n i t = t ^ (i : ℕ) := by
  unfold monomialBasis; rfl

/-- Evaluation `Aᵀ G(t) = ∑ i, A i * G i t` of a linear combination of basis functions `G` with
parameter vector `A : EuclideanSpace ℝ (Fin (n + 1))`. -/
noncomputable def linearFormEval {n : ℕ} (A : EuclideanSpace ℝ (Fin (n + 1)))
    (G : Fin (n + 1) → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin (n + 1), A i * G i t

/-- Unfolding identity for `linearFormEval`. -/
theorem linearFormEval_def {n : ℕ} (A : EuclideanSpace ℝ (Fin (n + 1)))
    (G : Fin (n + 1) → ℝ → ℝ) (t : ℝ) :
    linearFormEval A G t = ∑ i : Fin (n + 1), A i * G i t := by
  unfold linearFormEval; rfl

@[simp, grind =]
theorem linearFormEval_add {n : ℕ} (A₁ A₂ : EuclideanSpace ℝ (Fin (n + 1)))
    (G : Fin (n + 1) → ℝ → ℝ) (t : ℝ) :
    linearFormEval (A₁ + A₂) G t = linearFormEval A₁ G t + linearFormEval A₂ G t := by
  simp only [linearFormEval_def, PiLp.add_apply, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem linearFormEval_smul {n : ℕ} (c : ℝ) (A : EuclideanSpace ℝ (Fin (n + 1)))
    (G : Fin (n + 1) → ℝ → ℝ) (t : ℝ) :
    linearFormEval (c • A) G t = c * linearFormEval A G t := by
  simp only [linearFormEval_def, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Continuous dependence of `t ↦ linearFormEval A G t` on `[c, d]` when each basis function
`G i` is continuous on `[c, d]`. -/
theorem continuousOn_linearFormEval {n : ℕ} (A : EuclideanSpace ℝ (Fin (n + 1)))
    {G : Fin (n + 1) → ℝ → ℝ} {c d : ℝ} (hG : ∀ i, ContinuousOn (G i) (Icc c d)) :
    ContinuousOn (linearFormEval A G) (Icc c d) := by
  have hfun : linearFormEval A G = fun t ↦ ∑ i : Fin (n + 1), A i * G i t :=
    funext (linearFormEval_def A G)
  rw [hfun]
  fun_prop

/-- Continuity of `A ↦ linearFormEval A G t` in the parameter vector `A`. -/
theorem continuous_linearFormEval_param {n : ℕ} (G : Fin (n + 1) → ℝ → ℝ) (t : ℝ) :
    Continuous (fun A : EuclideanSpace ℝ (Fin (n + 1)) ↦ linearFormEval A G t) := by
  have hfun : (fun A : EuclideanSpace ℝ (Fin (n + 1)) ↦ linearFormEval A G t) =
      fun A ↦ ∑ i : Fin (n + 1), A i * G i t := funext fun A ↦ linearFormEval_def A G t
  rw [hfun]
  fun_prop

/-- Evaluation of a generalised rational approximant `(Aᵀ G(t)) / (Bᵀ H(t))`. -/
noncomputable def genRationalEval {n m : ℕ}
    (G : Fin (n + 1) → ℝ → ℝ) (H : Fin (m + 1) → ℝ → ℝ)
    (AB : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (m + 1))) (t : ℝ) : ℝ :=
  linearFormEval AB.1 G t / linearFormEval AB.2 H t

/-- Unfolding identity for `genRationalEval`. -/
theorem genRationalEval_def {n m : ℕ}
    (G : Fin (n + 1) → ℝ → ℝ) (H : Fin (m + 1) → ℝ → ℝ)
    (AB : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (m + 1))) (t : ℝ) :
    genRationalEval G H AB t = linearFormEval AB.1 G t / linearFormEval AB.2 H t := by
  unfold genRationalEval; rfl

/-- The denominator positivity constraint set `{B | ∀ t ∈ [c, d], 0 < Bᵀ H(t)}` for generalised
rational approximation on `[c, d]`. -/
def genRationalPosDom {m : ℕ} (H : Fin (m + 1) → ℝ → ℝ) (c d : ℝ) :
    Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {B | ∀ t ∈ Icc c d, 0 < linearFormEval B H t}

/-- Unfolding identity for `genRationalPosDom`. -/
theorem genRationalPosDom_def {m : ℕ} (H : Fin (m + 1) → ℝ → ℝ) (c d : ℝ) :
    genRationalPosDom H c d = {B | ∀ t ∈ Icc c d, 0 < linearFormEval B H t} := by
  unfold genRationalPosDom; rfl

@[simp, grind =]
theorem mem_genRationalPosDom_iff {m : ℕ} {H : Fin (m + 1) → ℝ → ℝ} {c d : ℝ}
    {B : EuclideanSpace ℝ (Fin (m + 1))} :
    B ∈ genRationalPosDom H c d ↔ ∀ t ∈ Icc c d, 0 < linearFormEval B H t := by
  unfold genRationalPosDom; rfl

/-- The strict linear inequality constraint set `genRationalPosDom H c d` is convex in `B`. -/
theorem convex_genRationalPosDom {m : ℕ} (H : Fin (m + 1) → ℝ → ℝ) (c d : ℝ) :
    Convex ℝ (genRationalPosDom H c d) := by
  intro B₁ hB₁ B₂ hB₂ a b ha hb hab t ht
  rw [mem_genRationalPosDom_iff] at hB₁ hB₂
  rw [linearFormEval_add, linearFormEval_smul, linearFormEval_smul]
  have h1 := hB₁ t ht
  have h2 := hB₂ t ht
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1, zero_mul, zero_add, one_mul]
    exact h2
  · have hm1 : 0 < a * linearFormEval B₁ H t := mul_pos ha' h1
    have hm2 : 0 ≤ b * linearFormEval B₂ H t := mul_nonneg hb (le_of_lt h2)
    linarith

/-- When the denominator basis functions `H` are continuous on `[c, d]`, the strict positivity set
`genRationalPosDom H c d` is open in `EuclideanSpace ℝ (Fin (m + 1))`. -/
theorem isOpen_genRationalPosDom {m : ℕ} {H : Fin (m + 1) → ℝ → ℝ} {c d : ℝ}
    (hH : ∀ j, ContinuousOn (H j) (Icc c d)) :
    IsOpen (genRationalPosDom H c d) := by
  rw [isOpen_iff_forall_mem_open]
  intro B₀ hB₀
  rcases lt_or_ge d c with hdc | hcd
  · refine ⟨univ, fun _ _ t ht ↦ absurd (ht.1.trans ht.2) (not_le_of_gt hdc),
      isOpen_univ, mem_univ _⟩
  · have hIcc : (Icc c d).Nonempty := nonempty_Icc.mpr hcd
    have hcont_t : ContinuousOn (linearFormEval B₀ H) (Icc c d) :=
      continuousOn_linearFormEval B₀ hH
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hIcc hcont_t
    set δ : ℝ := linearFormEval B₀ H t₀
    have hδ : 0 < δ := hB₀ t₀ ht₀
    have hcont_H_bd : ∀ j : Fin (m + 1), ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc c d, |H j t| ≤ M := by
      intro j
      have hcont_abs : ContinuousOn (fun t ↦ |H j t|) (Icc c d) := (hH j).abs
      obtain ⟨tⱼ, htⱼ, hmaxⱼ⟩ := isCompact_Icc.exists_isMaxOn hIcc hcont_abs
      exact ⟨|H j tⱼ| + 1, by positivity, fun t ht ↦ le_trans (hmaxⱼ ht) (by linarith)⟩
    choose M hM_nonneg hM_bd using hcont_H_bd
    set Msum : ℝ := ∑ j : Fin (m + 1), M j + 1
    have hMsum : 0 < Msum := by
      have : 0 ≤ ∑ j : Fin (m + 1), M j := Finset.sum_nonneg fun j _ ↦ hM_nonneg j
      linarith
    refine ⟨Metric.ball B₀ (δ / (2 * Msum)), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by positivity)⟩
    intro B hB t ht
    have hdist : dist B B₀ < δ / (2 * Msum) := Metric.mem_ball.mp hB
    have hcoord : ∀ j : Fin (m + 1), |B j - B₀ j| < δ / (2 * Msum) := fun j ↦ by
      have hle : ‖B j - B₀ j‖ ≤ ‖B - B₀‖ := by
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (p := 2) (B - B₀) j
      rw [Real.norm_eq_abs] at hle
      rw [dist_eq_norm] at hdist
      exact lt_of_le_of_lt hle hdist
    have hdiff : |linearFormEval B H t - linearFormEval B₀ H t| ≤
        ∑ j : Fin (m + 1), (δ / (2 * Msum)) * M j := by
      have hsub : linearFormEval B H t - linearFormEval B₀ H t =
          ∑ j : Fin (m + 1), (B j - B₀ j) * H j t := by
        simp only [linearFormEval_def, ← Finset.sum_sub_distrib, sub_mul]
      rw [hsub]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul (le_of_lt (hcoord j)) (hM_bd j t ht) (abs_nonneg _) (by positivity)
    have hsum_le : ∑ j : Fin (m + 1), (δ / (2 * Msum)) * M j ≤ δ / 2 := by
      rw [← Finset.mul_sum]
      have h1 : ∑ j : Fin (m + 1), M j ≤ Msum := by linarith
      calc (δ / (2 * Msum)) * ∑ j : Fin (m + 1), M j
          ≤ (δ / (2 * Msum)) * Msum := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = δ / 2 := by field_simp [ne_of_gt hMsum]
    have hB₀t : δ ≤ linearFormEval B₀ H t := hmin ht
    have hdiff' : linearFormEval B₀ H t - linearFormEval B H t ≤ δ / 2 := by
      have hab : |linearFormEval B H t - linearFormEval B₀ H t| ≤ δ / 2 :=
        le_trans hdiff hsum_le
      linarith [(abs_le.mp hab).1]
    linarith

/-- Uniform Chebyshev deviation objective for generalised rational approximation on `[c, d]`,
specializing to classical degree-`(n, m)` rational Chebyshev approximation when
`G = monomialBasis n` and `H = monomialBasis m`. -/
noncomputable def genRationalObj {n m : ℕ}
    (G : Fin (n + 1) → ℝ → ℝ) (H : Fin (m + 1) → ℝ → ℝ)
    (f : ℝ → ℝ) (c d : ℝ)
    (AB : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  Optimization.chebyshevDeviation (genRationalEval G H) f (Icc c d) AB

/-- Unfolding identity for `genRationalObj`. -/
theorem genRationalObj_def {n m : ℕ}
    (G : Fin (n + 1) → ℝ → ℝ) (H : Fin (m + 1) → ℝ → ℝ)
    (f : ℝ → ℝ) (c d : ℝ)
    (AB : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (m + 1))) :
    genRationalObj G H f c d AB =
      Optimization.chebyshevDeviation (genRationalEval G H) f (Icc c d) AB := by
  unfold genRationalObj; rfl

/-- Continuity of `t ↦ genRationalEval G H AB t` on `[c, d]` when `G`, `H` are continuous and
`AB.2 ∈ genRationalPosDom H c d`. -/
theorem continuousOn_genRationalEval {n m : ℕ}
    {G : Fin (n + 1) → ℝ → ℝ} {H : Fin (m + 1) → ℝ → ℝ} {c d : ℝ}
    (hG : ∀ i, ContinuousOn (G i) (Icc c d)) (hH : ∀ j, ContinuousOn (H j) (Icc c d))
    {AB : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (m + 1))}
    (hB : AB.2 ∈ genRationalPosDom H c d) :
    ContinuousOn (genRationalEval G H AB) (Icc c d) := by
  have hfun : genRationalEval G H AB = fun t ↦ linearFormEval AB.1 G t / linearFormEval AB.2 H t :=
    funext (genRationalEval_def G H AB)
  rw [hfun]
  exact (continuousOn_linearFormEval AB.1 hG).div (continuousOn_linearFormEval AB.2 hH)
    fun t ht ↦ ne_of_gt (hB t ht)

/-- When `G = monomialBasis n` and `H = monomialBasis m`, the generalised rational Chebyshev
objective `genRationalObj` reduces to classical rational Chebyshev approximation by ratios of
degree-`n` and degree-`m` polynomials. -/
theorem genRationalObj_monomialBasis_eq (n m : ℕ) (f : ℝ → ℝ) (c d : ℝ)
    (PQ : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (m + 1))) :
    genRationalObj (monomialBasis n) (monomialBasis m) f c d PQ =
      sSup ((fun t ↦ |f t - (∑ i : Fin (n + 1), PQ.1 i * t ^ (i : ℕ)) /
        (∑ j : Fin (m + 1), PQ.2 j * t ^ (j : ℕ))|) '' Icc c d) := by
  rw [genRationalObj_def, Optimization.chebyshevDeviation_def]
  congr 1
  ext y
  simp only [mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ht, ?_⟩
    rw [genRationalEval_def, linearFormEval_def, linearFormEval_def, abs_sub_comm]
    simp only [monomialBasis_apply]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ht, ?_⟩
    rw [genRationalEval_def, linearFormEval_def, linearFormEval_def, abs_sub_comm]
    simp only [monomialBasis_apply]

end Formulation

/-! ### 2. Linear Inequality Method Feasibility & Bounds -/

section InequalityMethod

/-- The `z`-level feasibility predicate for the generalised rational linear inequality method on
`[c, d]`: existence of `(A, B)` with `B ∈ genRationalPosDom H c d` and
`|f(t) - Aᵀ G(t) / Bᵀ H(t)| ≤ z` on `[c, d]`. -/
def genRationalFeas {n m : ℕ}
    (G : Fin (n + 1) → ℝ → ℝ) (H : Fin (m + 1) → ℝ → ℝ)
    (f : ℝ → ℝ) (c d z : ℝ) : Prop :=
  ∃ A : EuclideanSpace ℝ (Fin (n + 1)), ∃ B ∈ genRationalPosDom H c d,
    ∀ t ∈ Icc c d, f t - genRationalEval G H (A, B) t ≤ z ∧
      genRationalEval G H (A, B) t - f t ≤ z

/-- Unfolding identity for `genRationalFeas`. -/
theorem genRationalFeas_def {n m : ℕ}
    (G : Fin (n + 1) → ℝ → ℝ) (H : Fin (m + 1) → ℝ → ℝ)
    (f : ℝ → ℝ) (c d z : ℝ) :
    genRationalFeas G H f c d z =
      (∃ A : EuclideanSpace ℝ (Fin (n + 1)), ∃ B ∈ genRationalPosDom H c d,
        ∀ t ∈ Icc c d, f t - genRationalEval G H (A, B) t ≤ z ∧
          genRationalEval G H (A, B) t - f t ≤ z) := by
  unfold genRationalFeas; rfl

/-- The `δ`-strengthened linearised feasibility predicate requiring `Bᵀ H(t) ≥ δ` on `[c, d]` and
`(f(t) - z) Bᵀ H(t) - Aᵀ G(t) ≤ 0`, `Aᵀ G(t) - (f(t) + z) Bᵀ H(t) ≤ 0`. -/
def genRationalStrictDeltaFeas {n m : ℕ}
    (G : Fin (n + 1) → ℝ → ℝ) (H : Fin (m + 1) → ℝ → ℝ)
    (f : ℝ → ℝ) (c d δ z : ℝ) : Prop :=
  ∃ A : EuclideanSpace ℝ (Fin (n + 1)), ∃ B : EuclideanSpace ℝ (Fin (m + 1)),
    (∀ t ∈ Icc c d, δ ≤ linearFormEval B H t) ∧
    (∀ t ∈ Icc c d, (f t - z) * linearFormEval B H t - linearFormEval A G t ≤ 0 ∧
      linearFormEval A G t - (f t + z) * linearFormEval B H t ≤ 0)

/-- Under `δ > 0`, `genRationalStrictDeltaFeas` implies `genRationalFeas`, and conversely when
`[c, d]` is nonempty and `H` is continuous on `[c, d]`, any solution of `genRationalFeas` can be
rescaled positively to satisfy `genRationalStrictDeltaFeas` for any `δ > 0`. -/
theorem genRationalStrictDeltaFeas_iff_genRationalFeas {n m : ℕ}
    {G : Fin (n + 1) → ℝ → ℝ} {H : Fin (m + 1) → ℝ → ℝ}
    {f : ℝ → ℝ} {c d δ z : ℝ} (hcd : c ≤ d) (hδ : 0 < δ)
    (hH : ∀ j, ContinuousOn (H j) (Icc c d)) :
    genRationalStrictDeltaFeas G H f c d δ z ↔ genRationalFeas G H f c d z := by
  constructor
  · rintro ⟨A, B, hBδ, hlin⟩
    refine ⟨A, B, fun t ht ↦ lt_of_lt_of_le hδ (hBδ t ht), fun t ht ↦ ?_⟩
    have hpos : 0 < linearFormEval B H t := lt_of_lt_of_le hδ (hBδ t ht)
    obtain ⟨hl1, hl2⟩ := hlin t ht
    rw [genRationalEval_def]
    constructor
    · have h1 : f t - z ≤ linearFormEval A G t / linearFormEval B H t := by
        rw [le_div_iff₀ hpos]
        linarith
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hpos]
      linarith
  · rintro ⟨A, B, hBpos, hineq⟩
    have hIcc : (Icc c d).Nonempty := nonempty_Icc.mpr hcd
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hIcc (continuousOn_linearFormEval B hH)
    set m₀ : ℝ := linearFormEval B H t₀
    have hm₀ : 0 < m₀ := hBpos t₀ ht₀
    set κ : ℝ := δ / m₀
    have hκ : 0 < κ := div_pos hδ hm₀
    refine ⟨κ • A, κ • B, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [linearFormEval_smul]
      have hge : m₀ ≤ linearFormEval B H t := hmin ht
      calc δ = κ * m₀ := by simp [κ]; field_simp [ne_of_gt hm₀]
        _ ≤ κ * linearFormEval B H t := mul_le_mul_of_nonneg_left hge hκ.le
    · obtain ⟨hi1, hi2⟩ := hineq t ht
      have hpos : 0 < linearFormEval B H t := hBpos t ht
      rw [genRationalEval_def] at hi1 hi2
      have hdiv1 : (f t - z) * linearFormEval B H t ≤ linearFormEval A G t := by
        have hle : f t - z ≤ linearFormEval A G t / linearFormEval B H t := by linarith
        exact (le_div_iff₀ hpos).mp hle
      have hdiv2 : linearFormEval A G t ≤ (f t + z) * linearFormEval B H t := by
        have hle : linearFormEval A G t / linearFormEval B H t ≤ f t + z := by linarith
        exact (div_le_iff₀ hpos).mp hle
      rw [linearFormEval_smul, linearFormEval_smul]
      constructor
      · have h1 : (f t - z) * (κ * linearFormEval B H t) ≤ κ * linearFormEval A G t := by
          calc (f t - z) * (κ * linearFormEval B H t)
              = κ * ((f t - z) * linearFormEval B H t) := by ring
            _ ≤ κ * linearFormEval A G t := mul_le_mul_of_nonneg_left hdiv1 hκ.le
        linarith
      · have h2 : κ * linearFormEval A G t ≤ (f t + z) * (κ * linearFormEval B H t) := by
          calc κ * linearFormEval A G t
              ≤ κ * ((f t + z) * linearFormEval B H t) := mul_le_mul_of_nonneg_left hdiv2 hκ.le
            _ = (f t + z) * (κ * linearFormEval B H t) := by ring
        linarith

/-- Equivalence between the linear inequality feasibility system `genRationalFeas` and sublevel
membership `genRationalObj G H f c d (A, B) ≤ z` on `[c, d]`. -/
theorem genRationalFeas_iff_exists_obj_le {n m : ℕ}
    {G : Fin (n + 1) → ℝ → ℝ} {H : Fin (m + 1) → ℝ → ℝ}
    {f : ℝ → ℝ} {c d z : ℝ} (hcd : c ≤ d)
    (hf : ContinuousOn f (Icc c d))
    (hG : ∀ i, ContinuousOn (G i) (Icc c d))
    (hH : ∀ j, ContinuousOn (H j) (Icc c d)) :
    genRationalFeas G H f c d z ↔
      ∃ AB ∈ (univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ genRationalPosDom H c d,
        genRationalObj G H f c d AB ≤ z := by
  have hIcc : (Icc c d).Nonempty := nonempty_Icc.mpr hcd
  constructor
  · rintro ⟨A, B, hB, hineq⟩
    refine ⟨(A, B), ⟨mem_univ A, hB⟩, ?_⟩
    have hcont : ContinuousOn (fun t ↦ |genRationalEval G H (A, B) t - f t|) (Icc c d) :=
      ((continuousOn_genRationalEval hG hH hB).sub hf).abs
    have hbdd : BddAbove ((fun t ↦ |genRationalEval G H (A, B) t - f t|) '' Icc c d) :=
      (isCompact_Icc.image_of_continuousOn hcont).bddAbove
    rw [genRationalObj_def, Optimization.chebyshevDeviation_le_iff hIcc hbdd]
    intro t ht
    exact ⟨(hineq t ht).2, (hineq t ht).1⟩
  · rintro ⟨⟨A, B⟩, ⟨_, hB⟩, hobj⟩
    have hcont : ContinuousOn (fun t ↦ |genRationalEval G H (A, B) t - f t|) (Icc c d) :=
      ((continuousOn_genRationalEval hG hH hB).sub hf).abs
    have hbdd : BddAbove ((fun t ↦ |genRationalEval G H (A, B) t - f t|) '' Icc c d) :=
      (isCompact_Icc.image_of_continuousOn hcont).bddAbove
    rw [genRationalObj_def, Optimization.chebyshevDeviation_le_iff hIcc hbdd] at hobj
    exact ⟨A, B, hB, fun t ht ↦ ⟨(hobj t ht).2, (hobj t ht).1⟩⟩

/-- Initial bracket validity for the linear inequality method: `0` is always a lower bound on the
optimal Chebyshev deviation, and whenever constant functions are representable via `(A₀, B₀)` with
`A₀ᵀ G(t) = B₀ᵀ H(t) > 0` on `[c, d]`, the oscillation
`M_u := sSup (f '' [c, d]) - sInf (f '' [c, d])` is a valid feasible upper bound. -/
theorem genRationalInftyBounds_bracket {n m : ℕ}
    {G : Fin (n + 1) → ℝ → ℝ} {H : Fin (m + 1) → ℝ → ℝ}
    {f : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hf : ContinuousOn f (Icc c d))
    (hG : ∀ i, ContinuousOn (G i) (Icc c d))
    (hH : ∀ j, ContinuousOn (H j) (Icc c d))
    {A₀ : EuclideanSpace ℝ (Fin (n + 1))} {B₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (hB₀ : B₀ ∈ genRationalPosDom H c d)
    (hconst : ∀ t ∈ Icc c d, linearFormEval A₀ G t = linearFormEval B₀ H t) :
    let Mu : ℝ := sSup (f '' Icc c d) - sInf (f '' Icc c d)
    let Ω := (univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ genRationalPosDom H c d
    (0 : ℝ) ≤ sInf (genRationalObj G H f c d '' Ω) ∧
      genRationalFeas G H f c d Mu := by
  intro Mu Ω
  have hIcc : (Icc c d).Nonempty := nonempty_Icc.mpr hcd
  have hΩ_ne : Ω.Nonempty := ⟨(A₀, B₀), mem_univ A₀, hB₀⟩
  have hnonneg : ∀ AB ∈ Ω, 0 ≤ genRationalObj G H f c d AB := by
    rintro ⟨A, B⟩ ⟨_, hB⟩
    have hcont : ContinuousOn (fun t ↦ |genRationalEval G H (A, B) t - f t|) (Icc c d) :=
      ((continuousOn_genRationalEval hG hH hB).sub hf).abs
    have hbdd : BddAbove ((fun t ↦ |genRationalEval G H (A, B) t - f t|) '' Icc c d) :=
      (isCompact_Icc.image_of_continuousOn hcont).bddAbove
    exact Optimization.chebyshevDeviation_nonneg hIcc hbdd
  have h0_le : 0 ≤ sInf (genRationalObj G H f c d '' Ω) := by
    refine le_csInf (hΩ_ne.image _) ?_
    rintro _ ⟨AB, hAB, rfl⟩
    exact hnonneg AB hAB
  obtain ⟨tmin, htmin, _⟩ := isCompact_Icc.exists_isMinOn hIcc hf
  have hfbdd_above : BddAbove (f '' Icc c d) := (isCompact_Icc.image_of_continuousOn hf).bddAbove
  have hfbdd_below : BddBelow (f '' Icc c d) := (isCompact_Icc.image_of_continuousOn hf).bddBelow
  have hf_le_max : ∀ t ∈ Icc c d, f t ≤ sSup (f '' Icc c d) := fun t ht ↦
    le_csSup hfbdd_above ⟨t, ht, rfl⟩
  have hmin_le_f : ∀ t ∈ Icc c d, sInf (f '' Icc c d) ≤ f t := fun t ht ↦
    csInf_le hfbdd_below ⟨t, ht, rfl⟩
  set mid : ℝ := (sSup (f '' Icc c d) + sInf (f '' Icc c d)) / 2
  refine ⟨h0_le, mid • A₀, B₀, hB₀, fun t ht ↦ ?_⟩
  have heval : genRationalEval G H (mid • A₀, B₀) t = mid := by
    rw [genRationalEval_def, linearFormEval_smul, hconst t ht]
    have hne : linearFormEval B₀ H t ≠ 0 := ne_of_gt (hB₀ t ht)
    field_simp [hne]
  rw [heval]
  have hf_upper := hf_le_max t ht
  have hf_lower := hmin_le_f t ht
  have hMu_eq : Mu = sSup (f '' Icc c d) - sInf (f '' Icc c d) := rfl
  have hmid_eq : mid = (sSup (f '' Icc c d) + sInf (f '' Icc c d)) / 2 := rfl
  have hMu_nonneg : 0 ≤ sSup (f '' Icc c d) - sInf (f '' Icc c d) := by
    have : sInf (f '' Icc c d) ≤ sSup (f '' Icc c d) :=
      le_trans (hmin_le_f tmin htmin) (hf_le_max tmin htmin)
    linarith
  rw [hMu_eq, hmid_eq]
  constructor <;> linarith

private lemma linearFormEval_single_zero_monomial (k : ℕ) (t : ℝ) :
    linearFormEval (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ))
      (monomialBasis k) t = 1 := by
  rw [linearFormEval_def, Fin.sum_univ_succ]
  simp [monomialBasis_apply]

/-- Initial bracket `[0, max f - min f]` for classical `(n, m)` rational Chebyshev approximation
using the constant polynomial `1` as the initial reference approximant. -/
theorem genRationalInftyBounds_bracket_monomial (n m : ℕ)
    {f : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d) (hf : ContinuousOn f (Icc c d)) :
    let Mu : ℝ := sSup (f '' Icc c d) - sInf (f '' Icc c d)
    let Ω := (univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ
      genRationalPosDom (monomialBasis m) c d
    (0 : ℝ) ≤ sInf (genRationalObj (monomialBasis n) (monomialBasis m) f c d '' Ω) ∧
      genRationalFeas (monomialBasis n) (monomialBasis m) f c d Mu := by
  have hmon : ∀ k : ℕ, ∀ i : Fin (k + 1), ContinuousOn (monomialBasis k i) (Icc c d) := by
    intro k i
    have hfun : monomialBasis k i = fun t : ℝ ↦ t ^ (i : ℕ) :=
      funext (monomialBasis_apply k i)
    rw [hfun]
    fun_prop
  refine genRationalInftyBounds_bracket hcd hf (hmon n) (hmon m)
    (A₀ := EuclideanSpace.single 0 1) (B₀ := EuclideanSpace.single 0 1) ?_ ?_
  · intro t _
    rw [linearFormEval_single_zero_monomial]
    norm_num
  · intro t _
    rw [linearFormEval_single_zero_monomial, linearFormEval_single_zero_monomial]

end InequalityMethod

/-! ### 3. Quasiconvexity Equivalences and Main Theorems -/

section Quasiconvexity

/-- Equivalence between de Finetti's convex-combination maximum inequality and convexity of all
sublevel sets (`QuasiconvexOn ℝ D f`). -/
theorem quasiconvex_def1_iff_def2 {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (D : Set E) (f : E → ℝ) :
    (Convex ℝ D ∧ ∀ x ∈ D, ∀ y ∈ D, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) ≤ max (f x) (f y)) ↔
      QuasiconvexOn ℝ D f :=
  quasiconvexOn_iff_le_max.symm

/-- Quasiconvexity of `-f` on `D` holds if and only if every superlevel set `{x ∈ D | α ≤ f x}`
is convex (quasiconcavity of `f` on `D`). -/
theorem quasiconcave_iff_superlevel_convex {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (D : Set E) (f : E → ℝ) :
    QuasiconvexOn ℝ D (-f) ↔ ∀ α : ℝ, Convex ℝ {x ∈ D | α ≤ f x} :=
  Optimization.quasiconcaveOn_iff_quasiconvexOn_neg.symm

/-- For every fixed `t ∈ [c, d]`, the generalised rational function
`(A, B) ↦ (Aᵀ G(t)) / (Bᵀ H(t))` is quasilinear (quasiaffine) on
`Set.univ ×ˢ genRationalPosDom H c d`. -/
theorem genRationalEval_quasilinearOn {n m : ℕ}
    (G : Fin (n + 1) → ℝ → ℝ) (H : Fin (m + 1) → ℝ → ℝ)
    {c d : ℝ} {t : ℝ} (ht : t ∈ Icc c d) :
    QuasilinearOn ℝ ((univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ genRationalPosDom H c d)
      (fun AB ↦ genRationalEval G H AB t) := by
  let pLin : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (m + 1))) →ₗ[ℝ] ℝ :=
    { toFun := fun AB ↦ linearFormEval AB.1 G t
      map_add' := fun x y ↦ linearFormEval_add x.1 y.1 G t
      map_smul' := fun r x ↦ by
        simp only [Prod.smul_fst, linearFormEval_smul, RingHom.id_apply, smul_eq_mul] }
  let qLin : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (m + 1))) →ₗ[ℝ] ℝ :=
    { toFun := fun AB ↦ linearFormEval AB.2 H t
      map_add' := fun x y ↦ linearFormEval_add x.2 y.2 H t
      map_smul' := fun r x ↦ by
        simp only [Prod.smul_snd, linearFormEval_smul, RingHom.id_apply, smul_eq_mul] }
  have hD : Convex ℝ
      ((univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ genRationalPosDom H c d) :=
    convex_univ.prod (convex_genRationalPosDom H c d)
  have hpos : ∀ AB ∈ ((univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ genRationalPosDom H c d),
      0 < qLin.toAffineMap AB := fun AB hAB ↦ hAB.2 t ht
  exact Optimization.quasilinearOn_affineMap_div pLin.toAffineMap qLin.toAffineMap hD hpos

/-- The generalised rational Chebyshev approximation objective is quasiconvex on the parameter
domain `Set.univ ×ˢ genRationalPosDom H c d`. -/
theorem genRationalObj_quasiconvexOn {n m : ℕ}
    {G : Fin (n + 1) → ℝ → ℝ} {H : Fin (m + 1) → ℝ → ℝ}
    {f : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hf : ContinuousOn f (Icc c d))
    (hG : ∀ i, ContinuousOn (G i) (Icc c d))
    (hH : ∀ j, ContinuousOn (H j) (Icc c d)) :
    QuasiconvexOn ℝ
      ((univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ genRationalPosDom H c d)
      (genRationalObj G H f c d) := by
  have hcont : ∀ AB ∈ ((univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ genRationalPosDom H c d),
      ContinuousOn (genRationalEval G H AB) (Icc c d) := fun AB hAB ↦
    continuousOn_genRationalEval hG hH hAB.2
  have hql : ∀ t ∈ Icc c d, QuasilinearOn ℝ
      ((univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ genRationalPosDom H c d)
      (fun AB ↦ genRationalEval G H AB t) := fun _ ht ↦
    genRationalEval_quasilinearOn G H ht
  exact (Optimization.quasiconvexOn_chebyshevDeviation_Icc hcd hf hcont hql).1

/-- If the parametric approximation `F(A, t)` is quasilinear in `A` on a parameter set `D` for each
`t ∈ [c, d]`, and `f` and `F(A, ·)` are continuous on `[c, d]` (`c ≤ d`), then the uniform
Chebyshev approximation objective `Φ(A) = sup_{t ∈ [c, d]} |F(A, t) - f(t)|` is quasiconvex on
`D`. -/
theorem chebyshev_quasilinear_quasiconvexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {D : Set E} {F : E → ℝ → ℝ} {f : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hf : ContinuousOn f (Icc c d))
    (hF_cont : ∀ A ∈ D, ContinuousOn (F A) (Icc c d))
    (hql : ∀ t ∈ Icc c d, QuasilinearOn ℝ D (fun A ↦ F A t)) :
    QuasiconvexOn ℝ D (Optimization.chebyshevDeviation F f (Icc c d)) :=
  (Optimization.quasiconvexOn_chebyshevDeviation_Icc hcd hf hF_cont hql).1

/-- On a nonempty finite set of nodes `S : Finset ℝ`, if `A ↦ F A t` is quasilinear on `D` for each
`t ∈ S`, then the discrete Chebyshev deviation `A ↦ S.sup' hS (fun t ↦ |F A t - f t|)` is
quasiconvex on `D`. -/
theorem chebyshev_quasilinear_quasiconvexOn_discrete {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {D : Set E} {F : E → ℝ → ℝ} {f : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty)
    (hql : ∀ t ∈ S, QuasilinearOn ℝ D (fun A ↦ F A t)) :
    QuasiconvexOn ℝ D (fun A ↦ S.sup' hS (fun t ↦ |F A t - f t|)) :=
  Optimization.quasiconvexOn_finset_sup' hS fun t ht ↦
    Optimization.quasiconvexOn_abs_sub_of_quasilinearOn (hql t ht) (f t)

end Quasiconvexity

end Papers.arxiv_2011_07731
