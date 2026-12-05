module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey P. Shary, Behnam Moradi, "Solving
   interval linear least squares problems by PPS-methods", arXiv:2001.07146,
   https://arxiv.org/abs/2001.07146. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2001_07146.BasicEnclosure
public import Papers.arxiv_2001_07146.CornerExtrema
public import Papers.arxiv_2001_07146.IntervalMatrix
public import Papers.arxiv_2001_07146.Sensitivity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Mean-Value Identities, Value Differences, and Sensitivity Subdivision Scores

This module formalizes Section 4.2 of Shary and Moradi (*Solving interval linear least squares
problems by PPS-methods*, `arXiv:2001.07146`) under standard Lean axioms:

1. **Lagrange mean-value identities (`\eqref{Lag1}` and `\eqref{Lag2}`)**:
   Mean-value representation of `(Q₁⁻¹ *ᵥ r) ν - (Q₂⁻¹ *ᵥ r) ν` when `Q₁` and `Q₂` are symmetric
   matrices differing only in entries `(k, l)` and `(l, k)`, and exact linear-difference formula
   for `(Q⁻¹ *ᵥ r₁) ν - (Q⁻¹ *ᵥ r₂) ν` when `r₁` and `r₂` differ only in coordinate `k`.
2. **Optimal-value differences across descendant subdivisions (`\eqref{val1}` and `\eqref{val2}`)**:
   - Exact representation of `min { x ν | x ∈ symSolSet (halveSymRight Q k l) r } - min { x ν |
     x ∈ symSolSet (halveSymLeft Q k l) r }` as `symMatrixPartialDeriv Q_sharp r_sharp k l ν *
     (Q k l).rad` (equivalently `(Q k l).wid / 2`), together with a `1 × 1` counterexample
     refuting the source paper's `(Q k l).wid` factor.
   - Exact representation of `min { x ν | x ∈ symSolSet Q (splitRhsRight r k) } - min { x ν |
     x ∈ symSolSet Q (splitRhsLeft r k) }` as `rhsPartialDeriv Q_grave k ν * (r k).wid`.
   - Quantitative absolute-difference bounds under interval derivative enclosures.
3. **Subdivision targets and derivative-weighted selection scores**:
   `SubdivTarget`, `subdivWidth`, `subdivDerivScore`, `applySubdivLeft`, `applySubdivRight`, and
   unified descendant lower-bound improvement `applySubdiv_descendant_bound`.

## Main declarations

- `lagrange_symMatrix_diff`, `lagrange_symMatrix_diff_of_mem`,
  `inv_mulVec_sub_eq_rhsPartialDeriv`, `lagrange_rhs_diff`.
- `isLeast_halveSymRight_sub_halveSymLeft`,
  `isLeast_halveSymRight_sub_halveSymLeft_wid_div_two`,
  `exists_counterexample_val1_wid_multiplier`, `isLeast_splitRhsRight_sub_splitRhsLeft`,
  `abs_halveSym_diff_le`, `abs_splitRhs_diff_le`.
- `SubdivTarget`, `subdivWidth`, `subdivDerivScore`, `subdivWidth_nonneg`,
  `subdivDerivScore_nonneg`, `exists_max_subdivWidth`, `exists_max_subdivDerivScore`,
  `applySubdivLeft`, `applySubdivRight`, `applySubdiv_descendant_bound`.

## Source correspondence

From `SharyMoradi-IntervalLSQ-PPS.tex`, Section 4.2
(lines 1461–1604):
- Equations `\eqref{Lag1}`–`\eqref{Lag2}` (lines 1524–1554): `lagrange_symMatrix_diff`,
  `lagrange_symMatrix_diff_of_mem`, `inv_mulVec_sub_eq_rhsPartialDeriv`, `lagrange_rhs_diff`.
- Equation `\eqref{val1}` (lines 1556–1572): `isLeast_halveSymRight_sub_halveSymLeft`,
  `isLeast_halveSymRight_sub_halveSymLeft_wid_div_two`,
  `exists_counterexample_val1_wid_multiplier`.
- Equation `\eqref{val2}` (lines 1573–1591): `isLeast_splitRhsRight_sub_splitRhsLeft`.
- Lines 1592–1604: `SubdivTarget`, `subdivWidth`, `subdivDerivScore`,
  `exists_max_subdivDerivScore`.

## Formalization Notes

- Section 4.2, eq. `\eqref{val1}` writes
  `\min\{x_\nu \mid x \in \Xi(\hat{\mathbf{Q}}, \mathbf{r})\} - \min\{x_\nu \mid x \in
  \Xi(\check{\mathbf{Q}}, \mathbf{r})\} = (\partial x_\nu(\acute{Q}, \acute{r}) / \partial q_{kl})
  \cdot \mathrm{wid}(\mathbf{q}_{kl})` with factor `\mathrm{wid}(\mathbf{q}_{kl})` instead of
  `\mathrm{rad}(\mathbf{q}_{kl}) = \frac{1}{2}\mathrm{wid}(\mathbf{q}_{kl})`. On the `1 × 1`
  system `[1, 3] x = [2, 2]`, the minimum difference equals `-1 / 3` whereas
  `(-2 / q^2) * 2 ≤ -4 / 9 < -1 / 3` for every `q ∈ [1, 3]` (formalized in
  `exists_counterexample_val1_wid_multiplier` and repaired in
  `isLeast_halveSymRight_sub_halveSymLeft`).
-/

@[expose] public section

namespace Papers.arxiv_2001_07146

open Matrix NumericalAnalysis

/-! ### Lagrange mean-value identities for symmetric matrix and RHS perturbations -/

section LagrangeMeanValue

variable {n : Type*} [DecidableEq n]

private lemma symMatrix_line_mem {Q : IntervalMatrix n n} (hQ : Q.IsSymmetric)
    {M : Matrix n n ℝ} (hM : Q.mem M) (hMsym : M.IsSymm) (k l : n) {t : ℝ}
    (ht : (Q k l).mem t) :
    let base : Matrix n n ℝ :=
      Matrix.of fun i j ↦ if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then 0 else M i j
    Q.mem (base + t • symMatrixBasis k l) ∧ (base + t • symMatrixBasis k l).IsSymm := by
  intro base
  have hbase_sym : base.IsSymm := Matrix.IsSymm.ext fun i j ↦ by
    simp only [base, Matrix.of_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; exact h2 (by tauto)
    · exfalso; exact h1 (by tauto)
    · exact (hMsym.apply j i).symm
  refine ⟨fun i j ↦ ?_, isSymm_add_smul_symMatrixBasis hbase_sym k l t⟩
  rw [add_smul_symMatrixBasis_apply]
  dsimp only [base]
  rw [Matrix.of_apply]
  split_ifs with hij
  · rw [zero_add]
    rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact ht
    · rw [h1, h2, ← hQ k l]; exact ht
  · rw [add_zero]; exact hM i j

private lemma symMatrix_line_eq_self {M : Matrix n n ℝ} (hMsym : M.IsSymm) (k l : n) :
    let base : Matrix n n ℝ :=
      Matrix.of fun i j ↦ if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then 0 else M i j
    base + M k l • symMatrixBasis k l = M := by
  intro base
  ext i j
  rw [add_smul_symMatrixBasis_apply]
  dsimp only [base]
  rw [Matrix.of_apply]
  split_ifs with hij
  · rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; simp
    · rw [h1, h2, zero_add]; exact hMsym.apply l k
  · simp

variable [Fintype n]

/-- **Lagrange mean-value formula for symmetric matrix perturbations**: if symmetric matrices
`Q₁` and `Q₂` agree outside entries `(k, l)` and `(l, k)`, and every symmetric matrix along the
line segment connecting them is invertible, then there exists a symmetric matrix `Q_tilde` in their
interval hull (and on the connecting segment) such that
`(Q₁⁻¹ *ᵥ r) ν - (Q₂⁻¹ *ᵥ r) ν = symMatrixPartialDeriv Q_tilde r k l ν * (Q₁ k l - Q₂ k l)`. -/
theorem lagrange_symMatrix_diff (Q₁ Q₂ : Matrix n n ℝ) (hQ₁ : Q₁.IsSymm) (hQ₂ : Q₂.IsSymm)
    (k l ν : n) (r : n → ℝ)
    (hagree : ∀ i j, ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k)) → Q₁ i j = Q₂ i j)
    (hseg : ∀ t : ℝ, min (Q₁ k l) (Q₂ k l) ≤ t → t ≤ max (Q₁ k l) (Q₂ k l) →
      IsUnit (Matrix.of fun i j ↦
        if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then t else Q₁ i j)) :
    ∃ Q_tilde : Matrix n n ℝ,
      Q_tilde.IsSymm ∧ IsUnit Q_tilde ∧
      (∀ i j, min (Q₁ i j) (Q₂ i j) ≤ Q_tilde i j ∧ Q_tilde i j ≤ max (Q₁ i j) (Q₂ i j)) ∧
      (∀ i j, ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k)) → Q_tilde i j = Q₁ i j) ∧
      (Q₁⁻¹ *ᵥ r) ν - (Q₂⁻¹ *ᵥ r) ν =
        symMatrixPartialDeriv Q_tilde r k l ν * (Q₁ k l - Q₂ k l) := by
  let base : Matrix n n ℝ :=
    Matrix.of fun i j ↦ if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then 0 else Q₁ i j
  have hbase_sym : base.IsSymm := Matrix.IsSymm.ext fun i j ↦ by
    simp only [base, Matrix.of_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; exact h2 (by tauto)
    · exfalso; exact h1 (by tauto)
    · exact (hQ₁.apply j i).symm
  let M_of : ℝ → Matrix n n ℝ := fun t ↦ base + t • symMatrixBasis k l
  have hM_of_eq : ∀ t : ℝ, M_of t = Matrix.of fun i j ↦
      if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then t else Q₁ i j := fun t ↦ by
    ext i j
    simp only [M_of, base, add_smul_symMatrixBasis_apply, Matrix.of_apply]
    split_ifs <;> ring
  have hM₁ : M_of (Q₁ k l) = Q₁ := symMatrix_line_eq_self hQ₁ k l
  have hM₂ : M_of (Q₂ k l) = Q₂ := by
    rw [hM_of_eq]
    ext i j
    rw [Matrix.of_apply]
    split_ifs with hij
    · rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]; exact hQ₂.apply l k
    · exact hagree i j hij
  have hunit_of : ∀ t ∈ Set.Icc (min (Q₁ k l) (Q₂ k l)) (max (Q₁ k l) (Q₂ k l)),
      IsUnit (M_of t) := fun t ht ↦ by
    rw [hM_of_eq]
    exact hseg t ht.1 ht.2
  let f : ℝ → ℝ := fun t ↦ ((M_of t)⁻¹ *ᵥ r) ν
  have hderiv : ∀ t ∈ Set.Icc (min (Q₁ k l) (Q₂ k l)) (max (Q₁ k l) (Q₂ k l)),
      HasDerivAt f (symMatrixPartialDeriv (M_of t) r k l ν) t := fun t ht ↦
    hasDerivAt_inv_mulVec_symPerturb_at base k l ν r t (hunit_of t ht)
  have finish_c : ∀ c : ℝ, min (Q₁ k l) (Q₂ k l) ≤ c → c ≤ max (Q₁ k l) (Q₂ k l) →
      (Q₁⁻¹ *ᵥ r) ν - (Q₂⁻¹ *ᵥ r) ν = symMatrixPartialDeriv (M_of c) r k l ν * (Q₁ k l - Q₂ k l) →
      ∃ Q_tilde : Matrix n n ℝ,
        Q_tilde.IsSymm ∧ IsUnit Q_tilde ∧
        (∀ i j, min (Q₁ i j) (Q₂ i j) ≤ Q_tilde i j ∧ Q_tilde i j ≤ max (Q₁ i j) (Q₂ i j)) ∧
        (∀ i j, ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k)) → Q_tilde i j = Q₁ i j) ∧
        (Q₁⁻¹ *ᵥ r) ν - (Q₂⁻¹ *ᵥ r) ν =
          symMatrixPartialDeriv Q_tilde r k l ν * (Q₁ k l - Q₂ k l) := by
    intro c hc1 hc2 heq
    refine ⟨M_of c, isSymm_add_smul_symMatrixBasis hbase_sym k l c, hunit_of c ⟨hc1, hc2⟩,
      ?_, ?_, heq⟩
    · intro i j
      rw [hM_of_eq, Matrix.of_apply]
      split_ifs with hij
      · rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact ⟨hc1, hc2⟩
        · rw [h1, h2, ← hQ₁.apply l k, ← hQ₂.apply l k]; exact ⟨hc1, hc2⟩
      · rw [hagree i j hij]; exact ⟨min_le_right _ _, le_max_right _ _⟩
    · intro i j hij
      rw [hM_of_eq, Matrix.of_apply]
      simp [hij]
  rcases lt_trichotomy (Q₁ k l) (Q₂ k l) with hlt | heq | hgt
  · have hsub :
        Set.Icc (Q₁ k l) (Q₂ k l) = Set.Icc (min (Q₁ k l) (Q₂ k l)) (max (Q₁ k l) (Q₂ k l)) := by
      rw [min_eq_left hlt.le, max_eq_right hlt.le]
    have hcont : ContinuousOn f (Set.Icc (Q₁ k l) (Q₂ k l)) := fun t ht ↦
      (hderiv t (hsub ▸ ht)).continuousAt.continuousWithinAt
    have hd : ∀ t ∈ Set.Ioo (Q₁ k l) (Q₂ k l),
        HasDerivAt f (symMatrixPartialDeriv (M_of t) r k l ν) t := fun t ht ↦
      hderiv t (hsub ▸ Set.Ioo_subset_Icc_self ht)
    obtain ⟨c, hc, hc_eq⟩ :=
      exists_hasDerivAt_eq_slope f (fun t ↦ symMatrixPartialDeriv (M_of t) r k l ν) hlt hcont hd
    have hdiff_ne : Q₂ k l - Q₁ k l ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hmul : symMatrixPartialDeriv (M_of c) r k l ν * (Q₂ k l - Q₁ k l) =
        f (Q₂ k l) - f (Q₁ k l) := (eq_div_iff hdiff_ne).mp hc_eq
    have hf1 : f (Q₁ k l) = (Q₁⁻¹ *ᵥ r) ν := by simp [f, hM₁]
    have hf2 : f (Q₂ k l) = (Q₂⁻¹ *ᵥ r) ν := by simp [f, hM₂]
    have heq_main : (Q₁⁻¹ *ᵥ r) ν - (Q₂⁻¹ *ᵥ r) ν =
        symMatrixPartialDeriv (M_of c) r k l ν * (Q₁ k l - Q₂ k l) := by
      rw [← hf1, ← hf2]
      linarith [hmul]
    exact finish_c c (by rw [min_eq_left hlt.le]; exact hc.1.le)
      (by rw [max_eq_right hlt.le]; exact hc.2.le) heq_main
  · refine finish_c (Q₁ k l) (min_le_left _ _) (le_max_left _ _) ?_
    have hQeq : Q₁ = Q₂ := by
      ext i j
      by_cases hij : (i = k ∧ j = l) ∨ (i = l ∧ j = k)
      · rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact heq
        · rw [h1, h2, ← hQ₁.apply l k, ← hQ₂.apply l k]; exact heq
      · exact hagree i j hij
    simp [hQeq]
  · have hsub :
        Set.Icc (Q₂ k l) (Q₁ k l) = Set.Icc (min (Q₁ k l) (Q₂ k l)) (max (Q₁ k l) (Q₂ k l)) := by
      rw [min_eq_right hgt.le, max_eq_left hgt.le]
    have hcont : ContinuousOn f (Set.Icc (Q₂ k l) (Q₁ k l)) := fun t ht ↦
      (hderiv t (hsub ▸ ht)).continuousAt.continuousWithinAt
    have hd : ∀ t ∈ Set.Ioo (Q₂ k l) (Q₁ k l),
        HasDerivAt f (symMatrixPartialDeriv (M_of t) r k l ν) t := fun t ht ↦
      hderiv t (hsub ▸ Set.Ioo_subset_Icc_self ht)
    obtain ⟨c, hc, hc_eq⟩ :=
      exists_hasDerivAt_eq_slope f (fun t ↦ symMatrixPartialDeriv (M_of t) r k l ν) hgt hcont hd
    have hdiff_ne : Q₁ k l - Q₂ k l ≠ 0 := sub_ne_zero.mpr hgt.ne'
    have hmul : symMatrixPartialDeriv (M_of c) r k l ν * (Q₁ k l - Q₂ k l) =
        f (Q₁ k l) - f (Q₂ k l) := (eq_div_iff hdiff_ne).mp hc_eq
    have hf1 : f (Q₁ k l) = (Q₁⁻¹ *ᵥ r) ν := by simp [f, hM₁]
    have hf2 : f (Q₂ k l) = (Q₂⁻¹ *ᵥ r) ν := by simp [f, hM₂]
    have heq_main : (Q₁⁻¹ *ᵥ r) ν - (Q₂⁻¹ *ᵥ r) ν =
        symMatrixPartialDeriv (M_of c) r k l ν * (Q₁ k l - Q₂ k l) := by
      rw [← hf1, ← hf2]
      exact hmul.symm
    exact finish_c c (by rw [min_eq_right hgt.le]; exact hc.1.le)
      (by rw [max_eq_left hgt.le]; exact hc.2.le) heq_main

/-- Box-level corollary of `lagrange_symMatrix_diff`: if symmetric matrices `Q₁, Q₂ ∈ Q` agree off
entries `(k, l)` and `(l, k)` in a symmetrically regular symmetric interval matrix `Q`, then the
mean-value matrix `Q_tilde` lies in `Q`. -/
theorem lagrange_symMatrix_diff_of_mem {Q : IntervalMatrix n n} (hQ : Q.IsSymmetric)
    (hreg : ∀ M : Matrix n n ℝ, Q.mem M → M.IsSymm → IsUnit M)
    {Q₁ Q₂ : Matrix n n ℝ} (hQ₁mem : Q.mem Q₁) (hQ₁sym : Q₁.IsSymm)
    (hQ₂mem : Q.mem Q₂) (hQ₂sym : Q₂.IsSymm) (k l ν : n) (r : n → ℝ)
    (hagree : ∀ i j, ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k)) → Q₁ i j = Q₂ i j) :
    ∃ Q_tilde : Matrix n n ℝ,
      Q.mem Q_tilde ∧ Q_tilde.IsSymm ∧
      (∀ i j, min (Q₁ i j) (Q₂ i j) ≤ Q_tilde i j ∧ Q_tilde i j ≤ max (Q₁ i j) (Q₂ i j)) ∧
      (Q₁⁻¹ *ᵥ r) ν - (Q₂⁻¹ *ᵥ r) ν =
        symMatrixPartialDeriv Q_tilde r k l ν * (Q₁ k l - Q₂ k l) := by
  have hseg : ∀ t : ℝ, min (Q₁ k l) (Q₂ k l) ≤ t → t ≤ max (Q₁ k l) (Q₂ k l) →
      IsUnit (Matrix.of fun i j ↦
        if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then t else Q₁ i j) := by
    intro t ht1 ht2
    have ht_mem : (Q k l).mem t := by
      have h1 := hQ₁mem k l
      have h2 := hQ₂mem k l
      exact ⟨le_trans (le_min h1.1 h2.1) ht1, le_trans ht2 (max_le h1.2 h2.2)⟩
    have hline := symMatrix_line_mem hQ hQ₁mem hQ₁sym k l ht_mem
    have hmat : Matrix.of (fun i j ↦ if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then t else Q₁ i j) =
        (Matrix.of fun i j ↦ if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then 0 else Q₁ i j) +
          t • symMatrixBasis k l := by
      ext i j; rw [Matrix.of_apply, add_smul_symMatrixBasis_apply, Matrix.of_apply]
      split_ifs <;> ring
    rw [hmat]
    exact hreg _ hline.1 hline.2
  obtain ⟨Q_tilde, hsym, _, hhull, hrest, heq⟩ :=
    lagrange_symMatrix_diff Q₁ Q₂ hQ₁sym hQ₂sym k l ν r hagree hseg
  have hmem : Q.mem Q_tilde := fun i j ↦ by
    have h1 := hQ₁mem i j
    have h2 := hQ₂mem i j
    exact ⟨le_trans (le_min h1.1 h2.1) (hhull i j).1, le_trans (hhull i j).2 (max_le h1.2 h2.2)⟩
  exact ⟨Q_tilde, hmem, hsym, hhull, heq⟩

/-- Exact linear difference identity for right-hand side perturbations differing only at coordinate
`k`. -/
theorem inv_mulVec_sub_eq_rhsPartialDeriv (Q : Matrix n n ℝ) {r₁ r₂ : n → ℝ} {k : n}
    (hagree : ∀ i, i ≠ k → r₁ i = r₂ i) (ν : n) :
    (Q⁻¹ *ᵥ r₁) ν - (Q⁻¹ *ᵥ r₂) ν = rhsPartialDeriv Q k ν * (r₁ k - r₂ k) := by
  have hsub : r₁ - r₂ = (r₁ k - r₂ k) • Pi.single k (1 : ℝ) := by
    ext i
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik, hagree i hik]
  have hmul : (Q⁻¹ *ᵥ r₁) ν - (Q⁻¹ *ᵥ r₂) ν = (Q⁻¹ *ᵥ (r₁ - r₂)) ν := by
    rw [Matrix.mulVec_sub, Pi.sub_apply]
  rw [hmul, hsub, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, rhsPartialDeriv_def, mul_comm]
  congr 1
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- **Lagrange mean-value formula for right-hand side perturbations**: if `r₁` and `r₂` agree away
from coordinate `k`, there exists `r_tilde` in the interval hull of `{r₁, r₂}` satisfying
`(Q⁻¹ *ᵥ r₁) ν - (Q⁻¹ *ᵥ r₂) ν = rhsPartialDeriv Q k ν * (r₁ k - r₂ k)`. -/
theorem lagrange_rhs_diff (Q : Matrix n n ℝ) (r₁ r₂ : n → ℝ) (k ν : n)
    (hagree : ∀ i, i ≠ k → r₁ i = r₂ i) :
    ∃ r_tilde : n → ℝ,
      (∀ i, min (r₁ i) (r₂ i) ≤ r_tilde i ∧ r_tilde i ≤ max (r₁ i) (r₂ i)) ∧
      (Q⁻¹ *ᵥ r₁) ν - (Q⁻¹ *ᵥ r₂) ν = rhsPartialDeriv Q k ν * (r₁ k - r₂ k) :=
  ⟨r₁, fun _ ↦ ⟨min_le_left _ _, le_max_left _ _⟩,
    inv_mulVec_sub_eq_rhsPartialDeriv Q hagree ν⟩

end LagrangeMeanValue

/-! ### Optimal-value difference identities across descendant subdivisions -/

section OptimalValueDifferences

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma inv_mulVec_sub_symShift_eq {Q : IntervalMatrix n n} (hQ : Q.IsSymmetric)
    (hreg : ∀ M : Matrix n n ℝ, Q.mem M → M.IsSymm → IsUnit M)
    {M : Matrix n n ℝ} (hM_mem : Q.mem M) (hM_sym : M.IsSymm) (k l ν : n) (v : n → ℝ)
    (t : ℝ) (ht_mem : (Q k l).mem t) :
    let Mt : Matrix n n ℝ :=
      Matrix.of fun i j ↦ if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then t else M i j
    ∃ Q_tilde : Matrix n n ℝ,
      Q.mem Q_tilde ∧ Q_tilde.IsSymm ∧
      (Mt⁻¹ *ᵥ v) ν - (M⁻¹ *ᵥ v) ν = symMatrixPartialDeriv Q_tilde v k l ν * (t - M k l) := by
  intro Mt
  have hMt_mem : Q.mem Mt := fun i j ↦ by
    simp only [Mt, Matrix.of_apply]
    split_ifs with hij
    · rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact ht_mem
      · rw [h1, h2, ← hQ k l]; exact ht_mem
    · exact hM_mem i j
  have hMt_sym : Mt.IsSymm := Matrix.IsSymm.ext fun i j ↦ by
    simp only [Mt, Matrix.of_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; exact h2 (by tauto)
    · exfalso; exact h1 (by tauto)
    · exact (hM_sym.apply j i).symm
  have hagree : ∀ i j, ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k)) → Mt i j = M i j := fun i j hij ↦ by
    simp [Mt, hij]
  obtain ⟨Q_tilde, hQt_mem, hQt_sym, -, heq⟩ :=
    lagrange_symMatrix_diff_of_mem hQ hreg hMt_mem hMt_sym hM_mem hM_sym k l ν v hagree
  have hMtkl : Mt k l = t := by simp [Mt]
  rw [hMtkl] at heq
  exact ⟨Q_tilde, hQt_mem, hQt_sym, heq⟩

private lemma continuousOn_symMatrixPartialDeriv_segment {Q : IntervalMatrix n n}
    (hreg : ∀ M : Matrix n n ℝ, Q.mem M → M.IsSymm → IsUnit M)
    {M₀ M₁ : Matrix n n ℝ} (hM₀ : Q.mem M₀) (hM₀sym : M₀.IsSymm)
    (hM₁ : Q.mem M₁) (hM₁sym : M₁.IsSymm)
    {v₀ v₁ : n → ℝ} (k l ν : n) :
    ContinuousOn
      (fun t : ℝ ↦ symMatrixPartialDeriv ((1 - t) • M₀ + t • M₁) ((1 - t) • v₀ + t • v₁) k l ν)
      (Set.Icc 0 1) := by
  let M : ℝ → Matrix n n ℝ := fun t ↦ (1 - t) • M₀ + t • M₁
  let v : ℝ → n → ℝ := fun t ↦ (1 - t) • v₀ + t • v₁
  have hM_cont : Continuous M := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hv_cont : ∀ i, Continuous (fun t ↦ v t i) := fun i ↦ by
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have hM_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (M t) := fun t ht ↦ by
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hmem : Q.mem (M t) := fun i j ↦ by
      have h0 := hM₀ i j
      have h1 := hM₁ i j
      change (Q i j).lo ≤ (1 - t) * M₀ i j + t * M₁ i j ∧
        (1 - t) * M₀ i j + t * M₁ i j ≤ (Q i j).hi
      constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2]
    have hsym : (M t).IsSymm := (hM₀sym.smul (1 - t)).add (hM₁sym.smul t)
    exact hreg (M t) hmem hsym
  have hinv_cont : ContinuousOn (fun t : ℝ ↦ (M t)⁻¹) (Set.Icc 0 1) :=
    continuousOn_matrix_inv.comp hM_cont.continuousOn fun t ht ↦ hM_unit t ht
  have hentry_cont : ∀ i j, ContinuousOn (fun t : ℝ ↦ (M t)⁻¹ i j) (Set.Icc 0 1) := fun i j ↦
    ((continuous_apply j).comp
      (continuous_apply i : Continuous fun A : Matrix n n ℝ ↦ A i)).comp_continuousOn hinv_cont
  have hsol_cont : ∀ a, ContinuousOn (fun t : ℝ ↦ ((M t)⁻¹ *ᵥ v t) a) (Set.Icc 0 1) := fun a ↦ by
    simp only [Matrix.mulVec, dotProduct]
    refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
    exact (hentry_cont a j).mul (hv_cont j).continuousOn
  simp only [symMatrixPartialDeriv_def]
  split_ifs
  · exact (hentry_cont ν k).neg.mul (hsol_cont k)
  · exact ((hentry_cont ν k).neg.mul (hsol_cont l)).sub ((hentry_cont ν l).mul (hsol_cont k))

private lemma continuousOn_rhsPartialDeriv_segment {Q : IntervalMatrix n n}
    (hreg : ∀ M : Matrix n n ℝ, Q.mem M → M.IsSymm → IsUnit M)
    {M₀ M₁ : Matrix n n ℝ} (hM₀ : Q.mem M₀) (hM₀sym : M₀.IsSymm)
    (hM₁ : Q.mem M₁) (hM₁sym : M₁.IsSymm) (k ν : n) :
    ContinuousOn (fun t : ℝ ↦ rhsPartialDeriv ((1 - t) • M₀ + t • M₁) k ν) (Set.Icc 0 1) := by
  let M : ℝ → Matrix n n ℝ := fun t ↦ (1 - t) • M₀ + t • M₁
  have hM_cont : Continuous M := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hM_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (M t) := fun t ht ↦ by
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hmem : Q.mem (M t) := fun i j ↦ by
      have h0 := hM₀ i j
      have h1 := hM₁ i j
      change (Q i j).lo ≤ (1 - t) * M₀ i j + t * M₁ i j ∧
        (1 - t) * M₀ i j + t * M₁ i j ≤ (Q i j).hi
      constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2]
    have hsym : (M t).IsSymm := (hM₀sym.smul (1 - t)).add (hM₁sym.smul t)
    exact hreg (M t) hmem hsym
  have hinv_cont : ContinuousOn (fun t : ℝ ↦ (M t)⁻¹) (Set.Icc 0 1) :=
    continuousOn_matrix_inv.comp hM_cont.continuousOn fun t ht ↦ hM_unit t ht
  simp only [rhsPartialDeriv_def]
  change ContinuousOn (fun t : ℝ ↦ (M t)⁻¹ ν k) (Set.Icc 0 1)
  exact ((continuous_apply k).comp
    (continuous_apply ν : Continuous fun A : Matrix n n ℝ ↦ A ν)).comp_continuousOn hinv_cont

/-- **Repaired optimal-value difference formula for symmetric matrix halving**:
the difference between the coordinate minima of `symSolSet (halveSymRight Q k l) r` and
`symSolSet (halveSymLeft Q k l) r` equals `symMatrixPartialDeriv Q_sharp r_sharp k l ν *
(Q k l).rad` for some symmetric `Q_sharp ∈ Q` and `r_sharp ∈ r`. -/
theorem isLeast_halveSymRight_sub_halveSymLeft {Q : IntervalMatrix n n} {r : IntervalVec n}
    (hQ : Q.IsSymmetric) (hreg : ∀ M : Matrix n n ℝ, Q.mem M → M.IsSymm → IsUnit M)
    (k l ν : n) {m₁ m₂ : ℝ}
    (hm₁ : IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet (halveSymLeft Q k l) r) m₁)
    (hm₂ : IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet (halveSymRight Q k l) r) m₂) :
    ∃ (Q_sharp : Matrix n n ℝ) (r_sharp : n → ℝ),
      Q.mem Q_sharp ∧ Q_sharp.IsSymm ∧ r.mem r_sharp ∧
      m₂ - m₁ = symMatrixPartialDeriv Q_sharp r_sharp k l ν * (Q k l).rad := by
  let QL := halveSymLeft Q k l
  let QR := halveSymRight Q k l
  have hQL_sub : QL.Subset Q := halveSymLeft_subset hQ k l
  have hQR_sub : QR.Subset Q := halveSymRight_subset hQ k l
  have hregL : ∀ M : Matrix n n ℝ, QL.mem M → M.IsSymm → IsUnit M :=
    fun M hM hsym ↦ hreg M (IntervalMatrix.mem_of_subset hQL_sub hM) hsym
  have hregR : ∀ M : Matrix n n ℝ, QR.mem M → M.IsSymm → IsUnit M :=
    fun M hM hsym ↦ hreg M (IntervalMatrix.mem_of_subset hQR_sub hM) hsym
  by_cases hrad0 : (Q k l).rad = 0
  · have hwid0 : (Q k l).wid = 0 := by rw [(Q k l).wid_eq_two_mul_rad, hrad0, mul_zero]
    have hlo_eq_hi : (Q k l).lo = (Q k l).hi := by linarith [(Q k l).wid_def]
    have hmid_eq : (Q k l).mid = (Q k l).lo := by rw [RealInterval.mid_def, hlo_eq_hi]; ring
    have hL_eq_R : halveSymLeft Q k l = halveSymRight Q k l := by
      funext i j
      simp only [halveSymLeft_apply, halveSymRight_apply]
      split_ifs
      · exact RealInterval.ext hmid_eq.symm (hmid_eq.trans hlo_eq_hi)
      · rfl
    have hm₂' : IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet (halveSymLeft Q k l) r) m₂ := by
      rwa [hL_eq_R]
    have heq : m₁ = m₂ := hm₁.unique hm₂'
    exact ⟨Q.midMatrix, r.midVec, Q.mem_midMatrix, hQ.midMatrix_isSymm, r.mem_midVec, by
      rw [heq, sub_self, hrad0, mul_zero]⟩
  have hrad_pos : 0 < (Q k l).rad := lt_of_le_of_ne (Q k l).rad_nonneg (Ne.symm hrad0)
  obtain ⟨x₁, hx₁, hx₁_val⟩ := hm₁.1
  rw [symSolSet_eq_iUnion_inv_mulVec r hregL] at hx₁
  obtain ⟨M₁, v₁, hM₁, hv₁, hM₁sym, rfl⟩ := hx₁
  obtain ⟨x₂, hx₂, hx₂_val⟩ := hm₂.1
  rw [symSolSet_eq_iUnion_inv_mulVec r hregR] at hx₂
  obtain ⟨M₂, v₂, hM₂, hv₂, hM₂sym, rfl⟩ := hx₂
  have hM₁_mem : Q.mem M₁ := IntervalMatrix.mem_of_subset hQL_sub hM₁
  have hM₂_mem : Q.mem M₂ := IntervalMatrix.mem_of_subset hQR_sub hM₂
  let ρ := (Q k l).rad
  let M₁_shift : Matrix n n ℝ := Matrix.of fun i j ↦
    if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then M₁ k l + ρ else M₁ i j
  have hM₁s_mem_R : QR.mem M₁_shift := fun i j ↦ by
    simp only [M₁_shift, Matrix.of_apply, QR, halveSymRight_apply]
    split_ifs with hij
    · have hm : (halveIntervalLeft (Q k l)).mem (M₁ k l) := by simpa [QL] using hM₁ k l
      rw [RealInterval.mem_def, halveIntervalLeft_lo, halveIntervalLeft_hi] at hm
      simp only [RealInterval.mem_def, halveIntervalRight_lo, halveIntervalRight_hi]
      have hlo : (Q k l).lo + ρ = (Q k l).mid := by
        rw [RealInterval.mid_def, show ρ = ((Q k l).hi - (Q k l).lo) / 2 by rfl]; ring
      have hhi : (Q k l).mid + ρ = (Q k l).hi := by
        rw [RealInterval.mid_def, show ρ = ((Q k l).hi - (Q k l).lo) / 2 by rfl]; ring
      constructor <;> linarith
    · have h := hM₁ i j
      simp only [QL, halveSymLeft_apply, hij, ↓reduceIte] at h
      exact h
  have hM₁s_sym : M₁_shift.IsSymm := Matrix.IsSymm.ext fun i j ↦ by
    simp only [M₁_shift, Matrix.of_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; exact h2 (by tauto)
    · exfalso; exact h1 (by tauto)
    · exact (hM₁sym.apply j i).symm
  have hm₂_le : m₂ ≤ (M₁_shift⁻¹ *ᵥ v₁) ν :=
    le_inv_mulVec_of_isLeast_symSolSet hregR hm₂ hM₁s_mem_R hM₁s_sym hv₁
  obtain ⟨QA, hQA_mem, hQA_sym, hdiffA⟩ :=
    inv_mulVec_sub_symShift_eq hQ hreg hM₁_mem hM₁sym k l ν v₁ (M₁ k l + ρ) (hQR_sub k l |> fun h ↦
      RealInterval.mem_of_le h.1 h.2 (by simpa [M₁_shift] using hM₁s_mem_R k l))
  have hupper : m₂ - m₁ ≤ symMatrixPartialDeriv QA v₁ k l ν * ρ := by
    have hshift : (M₁_shift⁻¹ *ᵥ v₁) ν - (M₁⁻¹ *ᵥ v₁) ν =
        symMatrixPartialDeriv QA v₁ k l ν * ρ := by
      simpa [add_sub_cancel_left] using hdiffA
    linarith
  let M₂_shift : Matrix n n ℝ := Matrix.of fun i j ↦
    if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then M₂ k l - ρ else M₂ i j
  have hM₂s_mem_L : QL.mem M₂_shift := fun i j ↦ by
    simp only [M₂_shift, Matrix.of_apply, QL, halveSymLeft_apply]
    split_ifs with hij
    · have hm : (halveIntervalRight (Q k l)).mem (M₂ k l) := by simpa [QR] using hM₂ k l
      rw [RealInterval.mem_def, halveIntervalRight_lo, halveIntervalRight_hi] at hm
      simp only [RealInterval.mem_def, halveIntervalLeft_lo, halveIntervalLeft_hi]
      have hlo : (Q k l).mid - ρ = (Q k l).lo := by
        rw [RealInterval.mid_def, show ρ = ((Q k l).hi - (Q k l).lo) / 2 by rfl]; ring
      have hhi : (Q k l).hi - ρ = (Q k l).mid := by
        rw [RealInterval.mid_def, show ρ = ((Q k l).hi - (Q k l).lo) / 2 by rfl]; ring
      constructor <;> linarith
    · have h := hM₂ i j
      simp only [QR, halveSymRight_apply, hij, ↓reduceIte] at h
      exact h
  have hM₂s_sym : M₂_shift.IsSymm := Matrix.IsSymm.ext fun i j ↦ by
    simp only [M₂_shift, Matrix.of_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; exact h2 (by tauto)
    · exfalso; exact h1 (by tauto)
    · exact (hM₂sym.apply j i).symm
  have hm₁_le : m₁ ≤ (M₂_shift⁻¹ *ᵥ v₂) ν :=
    le_inv_mulVec_of_isLeast_symSolSet hregL hm₁ hM₂s_mem_L hM₂s_sym hv₂
  obtain ⟨QB, hQB_mem, hQB_sym, hdiffB⟩ :=
    inv_mulVec_sub_symShift_eq hQ hreg hM₂_mem hM₂sym k l ν v₂ (M₂ k l - ρ) (hQL_sub k l |> fun h ↦
      RealInterval.mem_of_le h.1 h.2 (by simpa [M₂_shift] using hM₂s_mem_L k l))
  have hlower : symMatrixPartialDeriv QB v₂ k l ν * ρ ≤ m₂ - m₁ := by
    have hshift : (M₂⁻¹ *ᵥ v₂) ν - (M₂_shift⁻¹ *ᵥ v₂) ν =
        symMatrixPartialDeriv QB v₂ k l ν * ρ := by
      have hneg := hdiffB
      have hsub : M₂ k l - ρ - M₂ k l = -ρ := by ring
      rw [hsub] at hneg
      linarith
    linarith
  let g : ℝ → ℝ := fun t ↦
    symMatrixPartialDeriv ((1 - t) • QB + t • QA) ((1 - t) • v₂ + t • v₁) k l ν
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    continuousOn_symMatrixPartialDeriv_segment hreg hQB_mem hQB_sym hQA_mem hQA_sym k l ν
  have hg0 : g 0 ≤ (m₂ - m₁) / ρ := by
    have heq0 : g 0 = symMatrixPartialDeriv QB v₂ k l ν := by simp [g]
    rw [heq0, le_div_iff₀ hrad_pos]
    exact hlower
  have hg1 : (m₂ - m₁) / ρ ≤ g 1 := by
    have heq1 : g 1 = symMatrixPartialDeriv QA v₁ k l ν := by simp [g]
    rw [heq1, div_le_iff₀ hrad_pos]
    exact hupper
  obtain ⟨t, ht, ht_eq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg_cont ⟨hg0, hg1⟩
  let Q_sharp := (1 - t) • QB + t • QA
  let r_sharp := (1 - t) • v₂ + t • v₁
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hQs_mem : Q.mem Q_sharp := fun i j ↦ by
    have h0 := hQB_mem i j
    have h1 := hQA_mem i j
    change (Q i j).lo ≤ (1 - t) * QB i j + t * QA i j ∧
      (1 - t) * QB i j + t * QA i j ≤ (Q i j).hi
    constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2]
  have hQs_sym : Q_sharp.IsSymm := (hQB_sym.smul (1 - t)).add (hQA_sym.smul t)
  have hrs_mem : r.mem r_sharp := fun i ↦ by
    have h0 := hv₂ i
    have h1 := hv₁ i
    change (r i).lo ≤ (1 - t) * v₂ i + t * v₁ i ∧
      (1 - t) * v₂ i + t * v₁ i ≤ (r i).hi
    constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2]
  refine ⟨Q_sharp, r_sharp, hQs_mem, hQs_sym, hrs_mem, ?_⟩
  have hval : symMatrixPartialDeriv Q_sharp r_sharp k l ν = (m₂ - m₁) / ρ := ht_eq
  rw [hval, div_mul_cancel₀ _ hrad_pos.ne']

/-- Width form of `isLeast_halveSymRight_sub_halveSymLeft`, replacing `(Q k l).rad` by
`(Q k l).wid / 2`. -/
theorem isLeast_halveSymRight_sub_halveSymLeft_wid_div_two {Q : IntervalMatrix n n}
    {r : IntervalVec n} (hQ : Q.IsSymmetric)
    (hreg : ∀ M : Matrix n n ℝ, Q.mem M → M.IsSymm → IsUnit M) (k l ν : n) {m₁ m₂ : ℝ}
    (hm₁ : IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet (halveSymLeft Q k l) r) m₁)
    (hm₂ : IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet (halveSymRight Q k l) r) m₂) :
    ∃ (Q_sharp : Matrix n n ℝ) (r_sharp : n → ℝ),
      Q.mem Q_sharp ∧ Q_sharp.IsSymm ∧ r.mem r_sharp ∧
      m₂ - m₁ = symMatrixPartialDeriv Q_sharp r_sharp k l ν * ((Q k l).wid / 2) := by
  obtain ⟨Qs, rs, hQs, hQssym, hrs, heq⟩ :=
    isLeast_halveSymRight_sub_halveSymLeft hQ hreg k l ν hm₁ hm₂
  rw [show (Q k l).rad = (Q k l).wid / 2 by rw [(Q k l).wid_eq_two_mul_rad]; ring] at heq
  exact ⟨Qs, rs, hQs, hQssym, hrs, heq⟩

/-- **Counterexample refuting the `wid` factor in the symmetric halving difference formula**:
for the `1 × 1` interval system `[1, 3] x = [2, 2]`, the minimum over `[2, 3]` minus the minimum
over `[1, 2]` equals `2 / 3 - 1 = -1 / 3`, whereas `symMatrixPartialDeriv M v 0 0 0 * wid([1, 3])
= (-2 / q^2) * 2 ≤ -4 / 9 < -1 / 3` for every `q ∈ [1, 3]`. -/
theorem exists_counterexample_val1_wid_multiplier :
    ∃ (Q : IntervalMatrix (Fin 1) (Fin 1)) (r : IntervalVec (Fin 1)) (m₁ m₂ : ℝ),
      Q.IsSymmetric ∧
      (∀ M : Matrix (Fin 1) (Fin 1) ℝ, Q.mem M → M.IsSymm → IsUnit M) ∧
      IsLeast ((fun x : Fin 1 → ℝ ↦ x 0) '' symSolSet (halveSymLeft Q 0 0) r) m₁ ∧
      IsLeast ((fun x : Fin 1 → ℝ ↦ x 0) '' symSolSet (halveSymRight Q 0 0) r) m₂ ∧
      ∀ (M : Matrix (Fin 1) (Fin 1) ℝ) (v : Fin 1 → ℝ),
        Q.mem M → M.IsSymm → r.mem v →
          m₂ - m₁ ≠ symMatrixPartialDeriv M v 0 0 0 * (Q 0 0).wid := by
  let Q : IntervalMatrix (Fin 1) (Fin 1) := Matrix.of ![ ![⟨1, 3, by norm_num⟩] ]
  let r : IntervalVec (Fin 1) := ![RealInterval.singleton 2]
  have hQsym : Q.IsSymmetric := fun i j ↦ by fin_cases i; fin_cases j; rfl
  have hreg : ∀ M : Matrix (Fin 1) (Fin 1) ℝ, Q.mem M → M.IsSymm → IsUnit M := by
    intro M hM _
    have h00 : 1 ≤ M 0 0 ∧ M 0 0 ≤ 3 := by simpa [Q, RealInterval.mem_def] using hM 0 0
    have hdet : M.det = M 0 0 := Matrix.det_fin_one M
    rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact Ne.isUnit (by linarith)
  have hm₁ : IsLeast ((fun x : Fin 1 → ℝ ↦ x 0) '' symSolSet (halveSymLeft Q 0 0) r) 1 := by
    refine ⟨⟨![1], ⟨Matrix.of ![ ![2] ], ![2], ?_, ?_, ?_, ?_⟩, rfl⟩, ?_⟩
    · intro i j; fin_cases i; fin_cases j
      have hlo : (Q 0 0).lo = 1 := rfl
      have hhi : (Q 0 0).hi = 3 := rfl
      simp [halveSymLeft_apply, RealInterval.mid_def, RealInterval.mem_def, hlo, hhi]
      norm_num
    · intro i; fin_cases i; simp [r]
    · ext i j; fin_cases i; fin_cases j; rfl
    · ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]
    · rintro y ⟨x, ⟨M, v, hM, hv, -, hMx⟩, rfl⟩
      have hM00 := hM 0 0
      have hlo : (Q 0 0).lo = 1 := rfl
      have hhi : (Q 0 0).hi = 3 := rfl
      simp only [halveSymLeft_apply, and_self, or_self, ↓reduceIte,
        RealInterval.mem_def, halveIntervalLeft_lo, halveIntervalLeft_hi,
        RealInterval.mid_def, hlo, hhi] at hM00
      have hv0 : v 0 = 2 := by simpa [r] using hv 0
      have hmul : M 0 0 * x 0 = 2 := by
        simpa [Matrix.mulVec, dotProduct, hv0] using congrFun hMx 0
      nlinarith [hM00.1, hM00.2]
  have hm₂ : IsLeast ((fun x : Fin 1 → ℝ ↦ x 0) '' symSolSet (halveSymRight Q 0 0) r) (2 / 3) := by
    refine ⟨⟨![2 / 3], ⟨Matrix.of ![ ![3] ], ![2], ?_, ?_, ?_, ?_⟩, rfl⟩, ?_⟩
    · intro i j; fin_cases i; fin_cases j
      have hlo : (Q 0 0).lo = 1 := rfl
      have hhi : (Q 0 0).hi = 3 := rfl
      simp [halveSymRight_apply, RealInterval.mid_def, RealInterval.mem_def, hlo, hhi]
      norm_num
    · intro i; fin_cases i; simp [r]
    · ext i j; fin_cases i; fin_cases j; rfl
    · ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]; norm_num
    · rintro y ⟨x, ⟨M, v, hM, hv, -, hMx⟩, rfl⟩
      have hM00 := hM 0 0
      have hlo : (Q 0 0).lo = 1 := rfl
      have hhi : (Q 0 0).hi = 3 := rfl
      simp only [halveSymRight_apply, and_self, or_self, ↓reduceIte,
        RealInterval.mem_def, halveIntervalRight_lo, halveIntervalRight_hi,
        RealInterval.mid_def, hlo, hhi] at hM00
      have hv0 : v 0 = 2 := by simpa [r] using hv 0
      have hmul : M 0 0 * x 0 = 2 := by
        simpa [Matrix.mulVec, dotProduct, hv0] using congrFun hMx 0
      nlinarith [hM00.1, hM00.2]
  refine ⟨Q, r, 1, 2 / 3, hQsym, hreg, hm₁, hm₂, ?_⟩
  intro M v hM _ hv heq
  have hM00 : 1 ≤ M 0 0 ∧ M 0 0 ≤ 3 := by simpa [Q, RealInterval.mem_def] using hM 0 0
  have hv0 : v 0 = 2 := by simpa [r] using hv 0
  have hMpos : 0 < M 0 0 := by linarith
  have hinv : M⁻¹ 0 0 = (M 0 0)⁻¹ := by
    have hdet : M.det = M 0 0 := Matrix.det_fin_one M
    have hmul := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp (hreg M hM (by
      ext i j; fin_cases i; fin_cases j; rfl)))
    have h00 := congrFun (congrFun hmul 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at h00
    exact eq_inv_of_mul_eq_one_right h00
  have hderiv : symMatrixPartialDeriv M v 0 0 0 = -(2 / (M 0 0) ^ 2) := by
    rw [symMatrixPartialDeriv_def]
    simp only [↓reduceIte, Matrix.mulVec, dotProduct, Fin.sum_univ_one, hinv, hv0]
    field_simp [hMpos.ne']
  have hwid : (Q 0 0).wid = 2 := by norm_num [Q, RealInterval.wid_def]
  rw [hderiv, hwid] at heq
  have hsq : (M 0 0) ^ 2 ≤ 9 := by nlinarith [hM00.1, hM00.2]
  have hsq_pos : 0 < (M 0 0) ^ 2 := sq_pos_of_pos hMpos
  have heq' : 2 / 3 - 1 = -(4 / (M 0 0) ^ 2) := by rw [heq]; ring
  have hcross : (M 0 0) ^ 2 = 12 := by
    field_simp [hsq_pos.ne'] at heq'
    linarith
  linarith

/-- **Optimal-value difference formula for right-hand side endpoint splitting**:
the difference between the coordinate minima of `symSolSet Q (splitRhsRight r k)` and
`symSolSet Q (splitRhsLeft r k)` equals `rhsPartialDeriv Q_grave k ν * (r k).wid` for some
symmetric `Q_grave ∈ Q` (and `r_grave ∈ r`). -/
theorem isLeast_splitRhsRight_sub_splitRhsLeft {Q : IntervalMatrix n n} {r : IntervalVec n}
    (hQ : Q.IsSymmetric) (hreg : ∀ M : Matrix n n ℝ, Q.mem M → M.IsSymm → IsUnit M)
    (k ν : n) {m₁ m₂ : ℝ}
    (hm₁ : IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet Q (splitRhsLeft r k)) m₁)
    (hm₂ : IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet Q (splitRhsRight r k)) m₂) :
    ∃ (Q_grave : Matrix n n ℝ) (r_grave : n → ℝ),
      Q.mem Q_grave ∧ Q_grave.IsSymm ∧ r.mem r_grave ∧
      m₂ - m₁ = rhsPartialDeriv Q_grave k ν * (r k).wid := by
  let rL := splitRhsLeft r k
  let rR := splitRhsRight r k
  by_cases hwid0 : (r k).wid = 0
  · have hlo_eq_hi : (r k).lo = (r k).hi := by linarith [(r k).wid_def]
    have hr_eq : splitRhsLeft r k = splitRhsRight r k := by
      funext i
      simp only [splitRhsLeft_apply, splitRhsRight_apply]
      split_ifs
      · exact RealInterval.ext hlo_eq_hi hlo_eq_hi
      · rfl
    have hm₂' : IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet Q (splitRhsLeft r k)) m₂ := by
      rwa [hr_eq]
    have heq : m₁ = m₂ := hm₁.unique hm₂'
    exact ⟨Q.midMatrix, r.midVec, Q.mem_midMatrix, hQ.midMatrix_isSymm, r.mem_midVec, by
      rw [heq, sub_self, hwid0, mul_zero]⟩
  have hwid_pos : 0 < (r k).wid := lt_of_le_of_ne (r k).wid_nonneg (Ne.symm hwid0)
  obtain ⟨x₁, hx₁, hx₁_val⟩ := hm₁.1
  rw [symSolSet_eq_iUnion_inv_mulVec rL hreg] at hx₁
  obtain ⟨M₁, v₁, hM₁, hv₁, hM₁sym, rfl⟩ := hx₁
  obtain ⟨x₂, hx₂, hx₂_val⟩ := hm₂.1
  rw [symSolSet_eq_iUnion_inv_mulVec rR hreg] at hx₂
  obtain ⟨M₂, v₂, hM₂, hv₂, hM₂sym, rfl⟩ := hx₂
  let v₁_hi := Function.update v₁ k (r k).hi
  have hv₁_hi : rR.mem v₁_hi := fun i ↦ by
    by_cases hik : i = k
    · subst hik; simp [v₁_hi, rR]
    · have hi1 := hv₁ i
      simp only [rL, splitRhsLeft_apply, hik, ite_false] at hi1
      simp [v₁_hi, rR, hik, hi1]
  have hm₂_le : m₂ ≤ (M₁⁻¹ *ᵥ v₁_hi) ν :=
    le_inv_mulVec_of_isLeast_symSolSet hreg hm₂ hM₁ hM₁sym hv₁_hi
  have hv₁k : v₁ k = (r k).lo := by
    have h := hv₁ k
    simpa [rL] using h
  have hupper : m₂ - m₁ ≤ rhsPartialDeriv M₁ k ν * (r k).wid := by
    have hdiff := inv_mulVec_sub_eq_rhsPartialDeriv M₁ (r₁ := v₁_hi) (r₂ := v₁) (k := k)
      (fun i hi ↦ by simp [v₁_hi, hi]) ν
    have hk_eq : v₁_hi k - v₁ k = (r k).wid := by
      simp [v₁_hi, hv₁k, RealInterval.wid_def]
    rw [hk_eq] at hdiff
    linarith
  let v₂_lo := Function.update v₂ k (r k).lo
  have hv₂_lo : rL.mem v₂_lo := fun i ↦ by
    by_cases hik : i = k
    · subst hik; simp [v₂_lo, rL]
    · have hi2 := hv₂ i
      simp only [rR, splitRhsRight_apply, hik, ite_false] at hi2
      simp [v₂_lo, rL, hik, hi2]
  have hm₁_le : m₁ ≤ (M₂⁻¹ *ᵥ v₂_lo) ν :=
    le_inv_mulVec_of_isLeast_symSolSet hreg hm₁ hM₂ hM₂sym hv₂_lo
  have hv₂k : v₂ k = (r k).hi := by
    have h := hv₂ k
    simpa [rR] using h
  have hlower : rhsPartialDeriv M₂ k ν * (r k).wid ≤ m₂ - m₁ := by
    have hdiff := inv_mulVec_sub_eq_rhsPartialDeriv M₂ (r₁ := v₂) (r₂ := v₂_lo) (k := k)
      (fun i hi ↦ by simp [v₂_lo, hi]) ν
    have hk_eq : v₂ k - v₂_lo k = (r k).wid := by
      simp [v₂_lo, hv₂k, RealInterval.wid_def]
    rw [hk_eq] at hdiff
    linarith
  let g : ℝ → ℝ := fun t ↦ rhsPartialDeriv ((1 - t) • M₂ + t • M₁) k ν
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    continuousOn_rhsPartialDeriv_segment hreg hM₂ hM₂sym hM₁ hM₁sym k ν
  have hg0 : g 0 ≤ (m₂ - m₁) / (r k).wid := by
    have heq0 : g 0 = rhsPartialDeriv M₂ k ν := by simp [g]
    rw [heq0, le_div_iff₀ hwid_pos]
    exact hlower
  have hg1 : (m₂ - m₁) / (r k).wid ≤ g 1 := by
    have heq1 : g 1 = rhsPartialDeriv M₁ k ν := by simp [g]
    rw [heq1, div_le_iff₀ hwid_pos]
    exact hupper
  obtain ⟨t, ht, ht_eq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg_cont ⟨hg0, hg1⟩
  let Q_grave := (1 - t) • M₂ + t • M₁
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hQg_mem : Q.mem Q_grave := fun i j ↦ by
    have h0 := hM₂ i j
    have h1 := hM₁ i j
    change (Q i j).lo ≤ (1 - t) * M₂ i j + t * M₁ i j ∧
      (1 - t) * M₂ i j + t * M₁ i j ≤ (Q i j).hi
    constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2]
  have hQg_sym : Q_grave.IsSymm := (hM₂sym.smul (1 - t)).add (hM₁sym.smul t)
  refine ⟨Q_grave, r.midVec, hQg_mem, hQg_sym, r.mem_midVec, ?_⟩
  have hval : rhsPartialDeriv Q_grave k ν = (m₂ - m₁) / (r k).wid := ht_eq
  rw [hval, div_mul_cancel₀ _ hwid_pos.ne']

/-- Upper bound on `|m₂ - m₁|` for symmetric matrix halving in terms of any sound derivative
enclosure `D k l`. -/
theorem abs_halveSym_diff_le {Q : IntervalMatrix n n} {r : IntervalVec n} (hQ : Q.IsSymmetric)
    (hreg : ∀ M : Matrix n n ℝ, Q.mem M → M.IsSymm → IsUnit M) (D : RealInterval) (k l ν : n)
    (hD : ∀ (M : Matrix n n ℝ) (v : n → ℝ),
      Q.mem M → M.IsSymm → r.mem v → D.mem (symMatrixPartialDeriv M v k l ν))
    {m₁ m₂ : ℝ}
    (hm₁ : IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet (halveSymLeft Q k l) r) m₁)
    (hm₂ : IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet (halveSymRight Q k l) r) m₂) :
    |m₂ - m₁| ≤ D.abs.hi * (Q k l).rad := by
  obtain ⟨Qs, rs, hQs, hQssym, hrs, heq⟩ :=
    isLeast_halveSymRight_sub_halveSymLeft hQ hreg k l ν hm₁ hm₂
  rw [heq, abs_mul, abs_of_nonneg (Q k l).rad_nonneg]
  exact mul_le_mul_of_nonneg_right (D.abs_le_of_mem (hD Qs rs hQs hQssym hrs)) (Q k l).rad_nonneg

/-- Upper bound on `|m₂ - m₁|` for right-hand side endpoint splitting in terms of any sound
derivative enclosure `Dr k`. -/
theorem abs_splitRhs_diff_le {Q : IntervalMatrix n n} {r : IntervalVec n} (hQ : Q.IsSymmetric)
    (hreg : ∀ M : Matrix n n ℝ, Q.mem M → M.IsSymm → IsUnit M) (Dr : RealInterval) (k ν : n)
    (hDr : ∀ M : Matrix n n ℝ, Q.mem M → M.IsSymm → Dr.mem (rhsPartialDeriv M k ν))
    {m₁ m₂ : ℝ}
    (hm₁ : IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet Q (splitRhsLeft r k)) m₁)
    (hm₂ : IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet Q (splitRhsRight r k)) m₂) :
    |m₂ - m₁| ≤ Dr.abs.hi * (r k).wid := by
  obtain ⟨Qg, -, hQg, hQgsym, -, heq⟩ :=
    isLeast_splitRhsRight_sub_splitRhsLeft hQ hreg k ν hm₁ hm₂
  rw [heq, abs_mul, abs_of_nonneg (r k).wid_nonneg]
  exact mul_le_mul_of_nonneg_right (Dr.abs_le_of_mem (hDr Qg hQg hQgsym)) (r k).wid_nonneg

end OptimalValueDifferences

/-! ### Subdivision targets, sensitivity scores, and descendant application -/

section SubdivisionTargets

/-- Identifier for the next element to subdivide in a symmetric interval system `(Q, r)`: either a
symmetric pair `(k, l), (l, k)` of matrix entries or a right-hand side component `k`. -/
inductive SubdivTarget (n : Type*)
  | matrixEntry (k l : n)
  | rhsEntry (k : n)
  deriving DecidableEq

/-- Finiteness instance for `SubdivTarget n` when `n` is finite with decidable equality. -/
instance {n : Type*} [Fintype n] [DecidableEq n] : Fintype (SubdivTarget n) where
  elems :=
    (Finset.univ.map ⟨fun p : n × n ↦ SubdivTarget.matrixEntry p.1 p.2,
      fun ⟨a, b⟩ ⟨c, d⟩ h ↦ by cases h; rfl⟩) ∪
    (Finset.univ.map ⟨SubdivTarget.rhsEntry, fun a b h ↦ by cases h; rfl⟩)
  complete x := by
    cases x with
    | matrixEntry k l =>
      exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨(k, l), Finset.mem_univ _, rfl⟩)
    | rhsEntry k =>
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩)

/-- `SubdivTarget n` is finite whenever `n` is finite. -/
instance {n : Type*} [Finite n] : Finite (SubdivTarget n) :=
  Finite.of_equiv (n × n ⊕ n)
    { toFun := Sum.elim (fun p ↦ SubdivTarget.matrixEntry p.1 p.2) SubdivTarget.rhsEntry
      invFun := fun
        | .matrixEntry k l => Sum.inl (k, l)
        | .rhsEntry k => Sum.inr k
      left_inv := by rintro (⟨k, l⟩ | k) <;> rfl
      right_inv := by rintro (⟨k, l⟩ | k) <;> rfl }

/-- `SubdivTarget n` is nonempty whenever `n` is nonempty. -/
instance {n : Type*} [Nonempty n] : Nonempty (SubdivTarget n) :=
  ⟨SubdivTarget.rhsEntry (Classical.arbitrary n)⟩

/-- Width of the element selected by `t : SubdivTarget n` in `(Q, r)`. -/
noncomputable def subdivWidth {n : Type*} (Q : IntervalMatrix n n) (r : IntervalVec n) :
    SubdivTarget n → ℝ
  | .matrixEntry k l => (Q k l).wid
  | .rhsEntry k => (r k).wid

/-- Derivative-weighted subdivision score `|D| · wid` of `t : SubdivTarget n` for selecting the
next split element in the modified PPS-method. -/
noncomputable def subdivDerivScore {n : Type*} (Q : IntervalMatrix n n) (r : IntervalVec n)
    (D : Matrix n n RealInterval) (Dr : n → RealInterval) : SubdivTarget n → ℝ
  | .matrixEntry k l => (D k l).abs.hi * (Q k l).wid
  | .rhsEntry k => (Dr k).abs.hi * (r k).wid

/-- `subdivWidth` is always nonnegative. -/
theorem subdivWidth_nonneg {n : Type*} (Q : IntervalMatrix n n) (r : IntervalVec n)
    (t : SubdivTarget n) : 0 ≤ subdivWidth Q r t := by
  cases t with
  | matrixEntry k l => exact (Q k l).wid_nonneg
  | rhsEntry k => exact (r k).wid_nonneg

/-- `subdivDerivScore` is always nonnegative. -/
theorem subdivDerivScore_nonneg {n : Type*} (Q : IntervalMatrix n n) (r : IntervalVec n)
    (D : Matrix n n RealInterval) (Dr : n → RealInterval) (t : SubdivTarget n) :
    0 ≤ subdivDerivScore Q r D Dr t := by
  cases t with
  | matrixEntry k l =>
    exact mul_nonneg (by rw [(D k l).abs_hi_eq_max_abs]; exact le_max_of_le_left (abs_nonneg _))
      (Q k l).wid_nonneg
  | rhsEntry k =>
    exact mul_nonneg (by rw [(Dr k).abs_hi_eq_max_abs]; exact le_max_of_le_left (abs_nonneg _))
      (r k).wid_nonneg

/-- Existence of a subdivision target maximizing `subdivWidth` when `n` is finite and nonempty. -/
theorem exists_max_subdivWidth {n : Type*} [Finite n] [Nonempty n]
    (Q : IntervalMatrix n n) (r : IntervalVec n) :
    ∃ t : SubdivTarget n, ∀ s : SubdivTarget n, subdivWidth Q r s ≤ subdivWidth Q r t :=
  Finite.exists_max (subdivWidth Q r)

/-- Existence of a subdivision target maximizing `subdivDerivScore` when `n` is finite and
nonempty. -/
theorem exists_max_subdivDerivScore {n : Type*} [Finite n] [Nonempty n]
    (Q : IntervalMatrix n n) (r : IntervalVec n)
    (D : Matrix n n RealInterval) (Dr : n → RealInterval) :
    ∃ t : SubdivTarget n,
      ∀ s : SubdivTarget n, subdivDerivScore Q r D Dr s ≤ subdivDerivScore Q r D Dr t :=
  Finite.exists_max (subdivDerivScore Q r D Dr)

/-- Left descendant `(Q', r')` produced by applying subdivision target `t` to `(Q, r)`. -/
noncomputable def applySubdivLeft {n : Type*} [DecidableEq n]
    (Q : IntervalMatrix n n) (r : IntervalVec n) :
    SubdivTarget n → IntervalMatrix n n × IntervalVec n
  | .matrixEntry k l => (halveSymLeft Q k l, r)
  | .rhsEntry k => (Q, splitRhsLeft r k)

/-- Right descendant `(Q'', r'')` produced by applying subdivision target `t` to `(Q, r)`. -/
noncomputable def applySubdivRight {n : Type*} [DecidableEq n]
    (Q : IntervalMatrix n n) (r : IntervalVec n) :
    SubdivTarget n → IntervalMatrix n n × IntervalVec n
  | .matrixEntry k l => (halveSymRight Q k l, r)
  | .rhsEntry k => (Q, splitRhsRight r k)

/-- Unified symmetry, containment, and lower-bound improvement theorem for `applySubdivLeft` and
`applySubdivRight` on any target `t : SubdivTarget n`. -/
theorem applySubdiv_descendant_bound {n : Type*} [Fintype n] [DecidableEq n]
    (E : BasicEnclosureMethod n) {Q : IntervalMatrix n n} {r X : IntervalVec n}
    (hQ : Q.IsSymmetric) (hreg : ∀ M : Matrix n n ℝ, Q.mem M → M.IsSymm → IsUnit M)
    (hX : E.encl Q r = some X) (t : SubdivTarget n) (ν : n) :
    let descL := applySubdivLeft Q r t
    let descR := applySubdivRight Q r t
    descL.1.IsSymmetric ∧ descR.1.IsSymmetric ∧
    descL.1.Subset Q ∧ descL.2.Subset r ∧
    descR.1.Subset Q ∧ descR.2.Subset r ∧
    ∃ (X' X'' : IntervalVec n) (l_min : ℝ),
      E.encl descL.1 descL.2 = some X' ∧
      E.encl descR.1 descR.2 = some X'' ∧
      IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet Q r) l_min ∧
      (X ν).lo ≤ min (X' ν).lo (X'' ν).lo ∧
      min (X' ν).lo (X'' ν).lo ≤ l_min := by
  cases t with
  | matrixEntry k l =>
    refine ⟨halveSymLeft_isSymmetric hQ k l, halveSymRight_isSymmetric hQ k l,
      halveSymLeft_subset hQ k l, IntervalVec.subset_refl r,
      halveSymRight_subset hQ k l, IntervalVec.subset_refl r, ?_⟩
    exact halveSym_descendant_bound E hQ hreg hX k l ν
  | rhsEntry k =>
    refine ⟨hQ, hQ, IntervalMatrix.subset_refl Q, splitRhsLeft_subset r k,
      IntervalMatrix.subset_refl Q, splitRhsRight_subset r k, ?_⟩
    exact splitRhs_descendant_bound E hQ hreg hX k ν

end SubdivisionTargets

end Papers.arxiv_2001_07146
