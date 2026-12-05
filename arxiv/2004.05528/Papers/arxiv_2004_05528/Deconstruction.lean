module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingwang Zhao, "Analytical Expression and
   Deconstruction of the Volume of the Controllability Ellipsoid", arXiv:2004.05528 (v1),
   https://arxiv.org/abs/2004.05528. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_05528.RealEigenvalues

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Deconstruction of the Controllability Ellipsoid: Shape Factors and Circumscribed Boxes

This module formalizes Section 3 (Eqs. (22)–(26), subsections 3.1–3.4) of `arXiv:2004.05528v1`
(`paper02v2.tex`), analyzing the geometric and spectral meaning of the deconstructed volume
factors $F_1$, $F_{1, i, j}$, and $F_{2, i}$:

1. **Ellipsoid shape factor and 2D section shape factors** (Eqs. (22), (26)):
   multiplicative decomposition $F_1 = \prod_{1 \le i < j \le n} F_{1, i, j}$, sharp bounds
   $0 \le F_{1, i, j} < 1$ and $0 \le F_1 < 1$ ($n \ge 2$), vanishing iff two eigenvalues coincide,
   and strict monotonicity of $F_{1, i, j}$ with respect to eigenvalue separation.
2. **Eigen-space quadratic form and semi-axes** (Eqs. (23)–(25)):
   diagonal entries $(\overline{G}_\infty)_{ii} = F_{2, i}^2$ and quadratic-form representation
   $x^{\mathrm{T}} \overline{G}_\infty^{-1} x \le 1$.
3. **Circumscribed hypercube and circumscribed parallelotope ("rhomboid")** (Section 3.4):
   definitions of `circumscribedHypercube` $[-F_{2, 1}, F_{2, 1}] \times \cdots \times
   [-F_{2, n}, F_{2, n}]$ and `circumscribedParallelotope` $P([-F_{2, i}, F_{2, i}])$, exact
   volumes $2^n \prod_{i=1}^n F_{2, i}$ and $|\det P| 2^n \prod_{i=1}^n F_{2, i}$, tight
   inclusion $\overline{E}_\infty \subseteq \mathrm{Hypercube}(F_2)$ with boundary contact at
   $x_i = \pm F_{2, i}$, and original-space inclusion
   $E_\infty \subseteq P(\mathrm{Hypercube}(F_2))$.
4. **Volume decomposition and comparative monotonicity** (Section 3.4 (1)–(2)):
   $\mathrm{vol}(E_\infty) = \frac{H_n}{2^n} F_1 \mathrm{vol}(P(\mathrm{Hypercube}(F_2)))$ and
   monotonicity of $\mathrm{vol}(E_\infty)$ with respect to $F_1$ (and pairwise $F_{1, i, j}$)
   and the circumscribed parallelotope volume.

## Main declarations

* `ellipsoidShapeFactor_eq_prod_sectionShapeFactor2D`, `sectionShapeFactor2D_nonneg`,
  `sectionShapeFactor2D_lt_one`, `sectionShapeFactor2D_eq_zero_iff`,
  `ellipsoidShapeFactor_pos_of_injective`, `ellipsoidShapeFactor_lt_one_of_two_le`,
  `sectionShapeFactor2D_strictMono_right`
* `infiniteControllabilityGramian_diagonal_diag_eq_sq`,
  `mem_controllabilityEllipsoid_diagonal_iff_quadForm`
* `circumscribedHypercube`, `circumscribedParallelotope`, `volume_circumscribedHypercube`,
  `volume_circumscribedParallelotope`, `mem_circumscribedHypercube_of_mem_diagonal_ellipsoid`,
  `directionalSizeFactor_attained_on_diagonal_ellipsoid`,
  `controllabilityEllipsoid_subset_circumscribedParallelotope`
* `volume_eq_hypersphere_mul_shape_mul_hypercube`,
  `volume_eq_hypersphere_mul_shape_mul_parallelotope`,
  `ellipsoidShapeFactor_lt_of_sectionShapeFactor2D_le`,
  `volume_lt_of_shapeFactor_lt_of_same_parallelotope`,
  `volume_lt_of_parallelotope_lt_of_same_shapeFactor`

## Source correspondence

* `paper02v2.tex` (`arXiv:2004.05528v1`):
  - Eqs. (22), (26) -> `ellipsoidShapeFactor_eq_prod_sectionShapeFactor2D`,
    `sectionShapeFactor2D_lt_one`, `sectionShapeFactor2D_strictMono_right`
  - Eq. (23) -> `infiniteControllabilityGramian_diagonal_diag_eq_sq`,
    `directionalSizeFactor_attained_on_diagonal_ellipsoid`
  - Eqs. (24)–(25) -> `mem_controllabilityEllipsoid_diagonal_iff_quadForm`
  - Section 3.4 -> `circumscribedHypercube`, `circumscribedParallelotope`,
    `volume_circumscribedHypercube`, `volume_circumscribedParallelotope`,
    `mem_circumscribedHypercube_of_mem_diagonal_ellipsoid`,
    `controllabilityEllipsoid_subset_circumscribedParallelotope`,
    `volume_eq_hypersphere_mul_shape_mul_parallelotope`,
    `volume_lt_of_shapeFactor_lt_of_same_parallelotope`,
    `volume_lt_of_parallelotope_lt_of_same_shapeFactor`

## Formalization notes

* Eqs. (24)–(25) write $x^{\mathrm{T}} \overline{G}_N^{-1/2} x \le 1$; the exact quadratic form is
  $x^{\mathrm{T}} \overline{G}_\infty^{-1} x \le 1$
  (`mem_controllabilityEllipsoid_diagonal_iff_quadForm`).
-/

public section

namespace Papers.arxiv_2004_05528

open scoped Matrix

/-! ### 1. Shape factor decomposition and eigenvalue evenness properties -/

section ShapeFactors

private lemma one_sub_prod_pos' {a b : ℝ} (ha : -1 < a ∧ a < 1) (hb : -1 < b ∧ b < 1) :
    0 < 1 - a * b := by
  have ha' : |a| < 1 := abs_lt.mpr ha
  have hb' : |b| < 1 := abs_lt.mpr hb
  have hab : |a * b| < 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg a, abs_nonneg b]
  linarith [(abs_lt.mp hab).2]

/-- Multiplicative decomposition of the ellipsoid shape factor into 2D section shape factors
(Eqs. (22), (26)):
$F_1 = \prod_{1 \le i < j \le n} F_{1, i, j}$. -/
theorem ellipsoidShapeFactor_eq_prod_sectionShapeFactor2D {n : ℕ} (lam : Fin n → ℝ) :
    ellipsoidShapeFactor lam =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, sectionShapeFactor2D lam i j := by
  rw [ellipsoidShapeFactor_def, Finset.abs_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.abs_prod]
  exact Finset.prod_congr rfl fun j _ ↦ (sectionShapeFactor2D_def lam i j).symm

/-- Nonnegativity $0 \le F_{1, i, j}$. -/
theorem sectionShapeFactor2D_nonneg {n : ℕ} (lam : Fin n → ℝ) (i j : Fin n) :
    0 ≤ sectionShapeFactor2D lam i j := by
  rw [sectionShapeFactor2D_def]
  exact abs_nonneg _

/-- Strict upper bound $F_{1, i, j} < 1$ whenever $\lambda_i, \lambda_j \in (-1, 1)$. -/
theorem sectionShapeFactor2D_lt_one {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i : Fin n, -1 < lam i ∧ lam i < 1) (i j : Fin n) :
    sectionShapeFactor2D lam i j < 1 := by
  rw [sectionShapeFactor2D_def, abs_div]
  have hden_pos : 0 < 1 - lam i * lam j := one_sub_prod_pos' (hlam i) (hlam j)
  rw [abs_of_pos hden_pos, div_lt_one hden_pos]
  have hi_sq : lam i ^ 2 < 1 := by nlinarith [(hlam i).1, (hlam i).2]
  have hj_sq : lam j ^ 2 < 1 := by nlinarith [(hlam j).1, (hlam j).2]
  have hdiff : (lam j - lam i) ^ 2 < (1 - lam i * lam j) ^ 2 := by
    have hid : (1 - lam i * lam j) ^ 2 - (lam j - lam i) ^ 2 =
        (1 - lam i ^ 2) * (1 - lam j ^ 2) := by ring
    nlinarith [sub_pos.mpr hi_sq, sub_pos.mpr hj_sq]
  have habs_sq : |lam j - lam i| ^ 2 < (1 - lam i * lam j) ^ 2 := by
    simpa [sq_abs] using hdiff
  nlinarith [abs_nonneg (lam j - lam i)]

/-- Vanishing criterion $F_{1, i, j} = 0 \iff \lambda_i = \lambda_j$ for
$\lambda_i, \lambda_j \in (-1, 1)$. -/
theorem sectionShapeFactor2D_eq_zero_iff {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i : Fin n, -1 < lam i ∧ lam i < 1) (i j : Fin n) :
    sectionShapeFactor2D lam i j = 0 ↔ lam i = lam j := by
  have hden_ne : 1 - lam i * lam j ≠ 0 := (one_sub_prod_pos' (hlam i) (hlam j)).ne'
  rw [sectionShapeFactor2D_def, abs_eq_zero, div_eq_zero_iff, sub_eq_zero, eq_comm]
  simp [hden_ne]

/-- Nonnegativity $0 \le F_1$. -/
theorem ellipsoidShapeFactor_nonneg {n : ℕ} (lam : Fin n → ℝ) :
    0 ≤ ellipsoidShapeFactor lam := by
  rw [ellipsoidShapeFactor_def]
  exact abs_nonneg _

/-- Strict positivity $0 < F_1$ when $\lambda_1, \dots, \lambda_n \in (-1, 1)$ are distinct. -/
theorem ellipsoidShapeFactor_pos_of_injective {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i : Fin n, -1 < lam i ∧ lam i < 1) (hinj : Function.Injective lam) :
    0 < ellipsoidShapeFactor lam := by
  rw [ellipsoidShapeFactor_eq_prod_sectionShapeFactor2D]
  refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
  have hne : sectionShapeFactor2D lam i j ≠ 0 := by
    intro h0
    have hij := (sectionShapeFactor2D_eq_zero_iff hlam i j).mp h0
    exact (Finset.mem_Ioi.mp hj).ne (hinj hij)
  exact lt_of_le_of_ne (sectionShapeFactor2D_nonneg lam i j) hne.symm

private lemma prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- Upper bound $F_1 \le 1$ for any eigenvalues in $(-1, 1)$. -/
theorem ellipsoidShapeFactor_le_one {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i : Fin n, -1 < lam i ∧ lam i < 1) :
    ellipsoidShapeFactor lam ≤ 1 := by
  rw [ellipsoidShapeFactor_eq_prod_sectionShapeFactor2D]
  refine prod_le_one_of_nonneg Finset.univ _
    (fun i _ ↦ Finset.prod_nonneg fun j _ ↦ sectionShapeFactor2D_nonneg lam i j)
    (fun i _ ↦ prod_le_one_of_nonneg (Finset.Ioi i) _
      (fun j _ ↦ sectionShapeFactor2D_nonneg lam i j)
      (fun j _ ↦ (sectionShapeFactor2D_lt_one hlam i j).le))

/-- Strict upper bound $F_1 < 1$ for $n \ge 2$ when all eigenvalues lie in $(-1, 1)$. -/
theorem ellipsoidShapeFactor_lt_one_of_two_le {n : ℕ} (hn : 2 ≤ n) {lam : Fin n → ℝ}
    (hlam : ∀ i : Fin n, -1 < lam i ∧ lam i < 1) :
    ellipsoidShapeFactor lam < 1 := by
  rw [ellipsoidShapeFactor_eq_prod_sectionShapeFactor2D]
  let i0 : Fin n := ⟨0, by omega⟩
  let j0 : Fin n := ⟨1, by omega⟩
  have hj0_mem : j0 ∈ Finset.Ioi i0 := Finset.mem_Ioi.mpr (by simp [i0, j0])
  have hinner_lt : (∏ j ∈ Finset.Ioi i0, sectionShapeFactor2D lam i0 j) < 1 := by
    rw [← Finset.mul_prod_erase (Finset.Ioi i0) _ hj0_mem]
    have h1 := sectionShapeFactor2D_nonneg lam i0 j0
    have h2 := sectionShapeFactor2D_lt_one hlam i0 j0
    have hrest_nonneg :
        0 ≤ ∏ j ∈ (Finset.Ioi i0).erase j0, sectionShapeFactor2D lam i0 j :=
      Finset.prod_nonneg fun j _ ↦ sectionShapeFactor2D_nonneg lam i0 j
    have hrest_le :
        (∏ j ∈ (Finset.Ioi i0).erase j0, sectionShapeFactor2D lam i0 j) ≤ 1 :=
      prod_le_one_of_nonneg ((Finset.Ioi i0).erase j0) _
        (fun j _ ↦ sectionShapeFactor2D_nonneg lam i0 j)
        (fun j _ ↦ (sectionShapeFactor2D_lt_one hlam i0 j).le)
    nlinarith
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
  have hinner_nonneg : 0 ≤ ∏ j ∈ Finset.Ioi i0, sectionShapeFactor2D lam i0 j :=
    Finset.prod_nonneg fun j _ ↦ sectionShapeFactor2D_nonneg lam i0 j
  have houter_nonneg :
      0 ≤ ∏ i ∈ Finset.univ.erase i0, ∏ j ∈ Finset.Ioi i, sectionShapeFactor2D lam i j :=
    Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦
      sectionShapeFactor2D_nonneg lam i j
  have houter_le :
      (∏ i ∈ Finset.univ.erase i0, ∏ j ∈ Finset.Ioi i, sectionShapeFactor2D lam i j) ≤ 1 :=
    prod_le_one_of_nonneg (Finset.univ.erase i0) _
      (fun i _ ↦ Finset.prod_nonneg fun j _ ↦ sectionShapeFactor2D_nonneg lam i j)
      (fun i _ ↦ prod_le_one_of_nonneg (Finset.Ioi i) _
        (fun j _ ↦ sectionShapeFactor2D_nonneg lam i j)
        (fun j _ ↦ (sectionShapeFactor2D_lt_one hlam i j).le))
  nlinarith

/-- Strict monotonicity of the 2D section shape factor with respect to eigenvalue separation:
for $-1 < a \le b_1 < b_2 < 1$,
$\left|\frac{b_1 - a}{1 - a b_1}\right| < \left|\frac{b_2 - a}{1 - a b_2}\right|$. -/
theorem sectionShapeFactor2D_strictMono_right {a b₁ b₂ : ℝ}
    (ha : -1 < a ∧ a < 1) (hab₁ : a ≤ b₁) (hb₁₂ : b₁ < b₂) (hb₂ : b₂ < 1) :
    |(b₁ - a) / (1 - a * b₁)| < |(b₂ - a) / (1 - a * b₂)| := by
  have hb₁_bound : -1 < b₁ ∧ b₁ < 1 := ⟨by linarith [ha.1], by linarith⟩
  have hb₂_bound : -1 < b₂ ∧ b₂ < 1 := ⟨by linarith [ha.1], hb₂⟩
  have hd₁ : 0 < 1 - a * b₁ := one_sub_prod_pos' ha hb₁_bound
  have hd₂ : 0 < 1 - a * b₂ := one_sub_prod_pos' ha hb₂_bound
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab₁) hd₁.le),
    abs_of_pos (div_pos (by linarith) hd₂), div_lt_div_iff₀ hd₁ hd₂]
  have ha_sq : a ^ 2 < 1 := by nlinarith [ha.1, ha.2]
  have hid : (b₂ - a) * (1 - a * b₁) - (b₁ - a) * (1 - a * b₂) =
      (b₂ - b₁) * (1 - a ^ 2) := by ring
  nlinarith [sub_pos.mpr hb₁₂, sub_pos.mpr ha_sq]

end ShapeFactors

/-! ### 2. Eigen-space diagonal Gramian entries and quadratic form -/

section EigenSpaceQuadForm

/-- In the invariant eigen-space, the $i$-th diagonal entry of $\overline{G}_\infty$ equals
$F_{2, i}^2 = \frac{b_i^2}{1 - \lambda_i^2}$ (Eq. (23)). -/
theorem infiniteControllabilityGramian_diagonal_diag_eq_sq {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i : Fin n, -1 < lam i ∧ lam i < 1) (b : Fin n → ℝ) (i : Fin n) :
    (infiniteControllabilityGramian
      (Matrix.diagonal lam) (Matrix.replicateCol (Fin 1) b)) i i =
      directionalSizeFactor lam b i ^ 2 := by
  have h1 : 0 < 1 - lam i ^ 2 := by
    have := one_sub_prod_pos' (hlam i) (hlam i)
    linarith [show lam i * lam i = lam i ^ 2 by ring]
  rw [infiniteControllabilityGramian_diagonal_apply hlam b i i, directionalSizeFactor_def,
    div_pow, sq_abs, Real.sq_sqrt h1.le]
  ring

/-- Quadratic-form characterization $x^{\mathrm{T}} \overline{G}_\infty^{-1} x \le 1$ of the
eigen-space controllability ellipsoid $\overline{E}_\infty$ (repairing Eq. (25)). -/
theorem mem_controllabilityEllipsoid_diagonal_iff_quadForm {n : ℕ} {lam : Fin n → ℝ}
    (_hlam : ∀ i : Fin n, -1 < lam i ∧ lam i < 1) (b : Fin n → ℝ)
    (hG : (infiniteControllabilityGramian
      (Matrix.diagonal lam) (Matrix.replicateCol (Fin 1) b)).PosSemidef)
    (hG_pd : (infiniteControllabilityGramian
      (Matrix.diagonal lam) (Matrix.replicateCol (Fin 1) b)).PosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ controllabilityEllipsoid
        (infiniteControllabilityGramian
          (Matrix.diagonal lam) (Matrix.replicateCol (Fin 1) b)) hG ↔
      x.ofLp ⬝ᵥ ((infiniteControllabilityGramian
        (Matrix.diagonal lam) (Matrix.replicateCol (Fin 1) b))⁻¹ *ᵥ x.ofLp) ≤ 1 :=
  mem_controllabilityEllipsoid_iff_quadForm _ hG hG_pd x

end EigenSpaceQuadForm

/-! ### 3. Circumscribed hypercube and circumscribed parallelotope ("rhomboid") -/

section CircumscribedBoxes

/-- The axis-aligned circumscribed hypercube
$[-r_1, r_1] \times \cdots \times [-r_n, r_n] \subseteq \mathbb{R}^n$ with side lengths $2 r_i$
(Section 3.4). -/
def circumscribedHypercube {n : ℕ} (r : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, |x.ofLp i| ≤ r i}

/-- The circumscribed parallelotope ("circumscribed rhomboid" in Section 3.4)
$P([-r_1, r_1] \times \cdots \times [-r_n, r_n])$ in original state coordinates. -/
noncomputable def circumscribedParallelotope {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (Matrix.toEuclideanLin P) '' circumscribedHypercube r

/-- Exact Lebesgue volume of the circumscribed hypercube:
$\mathrm{vol}(\mathrm{Hypercube}(r)) = 2^n \prod_{i=1}^n r_i$ (Section 3.4). -/
theorem volume_circumscribedHypercube {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i : Fin n, 0 ≤ r i) :
    MeasureTheory.volume.real (circumscribedHypercube r) = 2 ^ n * ∏ i : Fin n, r i := by
  have hpre :
      (WithLp.toLp 2) ⁻¹' (circumscribedHypercube r) =
        Set.pi Set.univ (fun i : Fin n ↦ Set.Icc (-r i) (r i)) := by
    ext y
    simp [circumscribedHypercube, abs_le, Pi.le_def, forall_and]
  have hclosed : IsClosed (circumscribedHypercube r) := by
    have heq : circumscribedHypercube r =
        ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | |x.ofLp i| ≤ r i} := by
      ext x; simp [circumscribedHypercube]
    rw [heq]
    refine isClosed_iInter fun i ↦ ?_
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ |x.ofLp i|) :=
      continuous_abs.comp ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))
    exact isClosed_le hcont continuous_const
  have hmp := (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
    hclosed.measurableSet.nullMeasurableSet
  rw [MeasureTheory.Measure.real, ← hmp, hpre, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul]
  rw [ENNReal.toReal_prod]
  simp only [ENNReal.toReal_ofReal (mul_nonneg zero_le_two (hr _)), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact Lebesgue volume of the circumscribed parallelotope:
$\mathrm{vol}(P(\mathrm{Hypercube}(r))) = |\det P| \, 2^n \prod_{i=1}^n r_i$. -/
theorem volume_circumscribedParallelotope {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    {r : Fin n → ℝ} (hr : ∀ i : Fin n, 0 ≤ r i) :
    MeasureTheory.volume.real (circumscribedParallelotope P r) =
      |P.det| * (2 ^ n * ∏ i : Fin n, r i) := by
  rw [circumscribedParallelotope, MeasureTheory.Measure.real,
    MeasureTheory.Measure.addHaar_image_linearMap]
  have hdet : LinearMap.det (Matrix.toEuclideanLin P) = P.det := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  rw [hdet, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    ← MeasureTheory.Measure.real, volume_circumscribedHypercube hr]

/-- Tight containment in eigen-space: every point $x \in \overline{E}_\infty$ satisfies
$|x_i| \le F_{2, i}$ for every coordinate $i \in \mathrm{Fin}\, n$ (Section 3.4). -/
theorem mem_circumscribedHypercube_of_mem_diagonal_ellipsoid {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i : Fin n, -1 < lam i ∧ lam i < 1) (b : Fin n → ℝ)
    (hG : (infiniteControllabilityGramian
      (Matrix.diagonal lam) (Matrix.replicateCol (Fin 1) b)).PosSemidef)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ controllabilityEllipsoid
      (infiniteControllabilityGramian
        (Matrix.diagonal lam) (Matrix.replicateCol (Fin 1) b)) hG) :
    x ∈ circumscribedHypercube (directionalSizeFactor lam b) := by
  intro i
  obtain ⟨z, hz, rfl⟩ := (mem_controllabilityEllipsoid_iff _ hG x).mp hx
  let G := infiniteControllabilityGramian
    (Matrix.diagonal lam) (Matrix.replicateCol (Fin 1) b)
  let M := psdMatrixSqrt G hG
  have hMM : M * M = G := psdMatrixSqrt_mul_self G hG
  have hM_symm : Mᵀ = M := isSymm_psdMatrixSqrt G hG
  have hrow_sq : (∑ k : Fin n, M i k ^ 2) = directionalSizeFactor lam b i ^ 2 := by
    have hdiag_ii : (M * M) i i = G i i := congr_fun (congr_fun hMM i) i
    rw [Matrix.mul_apply] at hdiag_ii
    have hsum : (∑ k : Fin n, M i k ^ 2) = G i i := by
      rw [← hdiag_ii]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hki : M k i = M i k := (congr_fun (congr_fun hM_symm k) i).symm
      rw [hki, sq]
    rw [hsum]
    dsimp only [G]
    exact infiniteControllabilityGramian_diagonal_diag_eq_sq hlam b i
  have hz_sq : (∑ k : Fin n, z.ofLp k ^ 2) ≤ 1 := by
    have hnorm : ‖z‖ ^ 2 = ∑ k : Fin n, z.ofLp k ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp [sq]
    nlinarith [norm_nonneg z]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun k ↦ M i k) (fun k ↦ z.ofLp k)
  change |(M *ᵥ z.ofLp) i| ≤ directionalSizeFactor lam b i
  have hxi : (M *ᵥ z.ofLp) i = ∑ k : Fin n, M i k * z.ofLp k := rfl
  rw [hxi]
  rw [hrow_sq] at hcs
  have hF2_nonneg : 0 ≤ directionalSizeFactor lam b i := by
    rw [directionalSizeFactor_def]
    exact div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hprod_le : directionalSizeFactor lam b i ^ 2 * (∑ k : Fin n, z.ofLp k ^ 2) ≤
      directionalSizeFactor lam b i ^ 2 := by
    nlinarith [sq_nonneg (directionalSizeFactor lam b i)]
  have hsq_le : |(∑ k : Fin n, M i k * z.ofLp k)| ^ 2 ≤ directionalSizeFactor lam b i ^ 2 := by
    rw [sq_abs]
    exact hcs.trans hprod_le
  nlinarith [abs_nonneg (∑ k : Fin n, M i k * z.ofLp k)]

/-- Boundary contact (tightness of the circumscribed hypercube): for every coordinate $i$,
there exists a point $x \in \overline{E}_\infty$ achieving $x_i = F_{2, i}$ (Section 3.4). -/
theorem directionalSizeFactor_attained_on_diagonal_ellipsoid {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i : Fin n, -1 < lam i ∧ lam i < 1) (b : Fin n → ℝ)
    (hG : (infiniteControllabilityGramian
      (Matrix.diagonal lam) (Matrix.replicateCol (Fin 1) b)).PosSemidef)
    (i : Fin n) :
    ∃ x ∈ controllabilityEllipsoid
      (infiniteControllabilityGramian
        (Matrix.diagonal lam) (Matrix.replicateCol (Fin 1) b)) hG,
      x.ofLp i = directionalSizeFactor lam b i := by
  let G := infiniteControllabilityGramian
    (Matrix.diagonal lam) (Matrix.replicateCol (Fin 1) b)
  let M := psdMatrixSqrt G hG
  have hMM : M * M = G := psdMatrixSqrt_mul_self G hG
  have hM_symm : Mᵀ = M := isSymm_psdMatrixSqrt G hG
  have hrow_sq : (∑ k : Fin n, M i k ^ 2) = directionalSizeFactor lam b i ^ 2 := by
    have hdiag_ii : (M * M) i i = G i i := congr_fun (congr_fun hMM i) i
    rw [Matrix.mul_apply] at hdiag_ii
    have hsum : (∑ k : Fin n, M i k ^ 2) = G i i := by
      rw [← hdiag_ii]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hki : M k i = M i k := (congr_fun (congr_fun hM_symm k) i).symm
      rw [hki, sq]
    rw [hsum]
    dsimp only [G]
    exact infiniteControllabilityGramian_diagonal_diag_eq_sq hlam b i
  have hF2_nonneg : 0 ≤ directionalSizeFactor lam b i := by
    rw [directionalSizeFactor_def]
    exact div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  by_cases hF2_zero : directionalSizeFactor lam b i = 0
  · refine ⟨0, ?_, by simp [hF2_zero]⟩
    rw [mem_controllabilityEllipsoid_iff]
    exact ⟨0, by simp, by simp⟩
  · have hF2_pos : 0 < directionalSizeFactor lam b i := lt_of_le_of_ne hF2_nonneg (Ne.symm hF2_zero)
    let z : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun k : Fin n ↦ (directionalSizeFactor lam b i)⁻¹ * M i k)
    refine ⟨Matrix.toEuclideanLin M z, ?_, ?_⟩
    · rw [mem_controllabilityEllipsoid_iff]
      refine ⟨z, ?_, rfl⟩
      have hnorm_sq : ‖z‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simp only [z, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum, hrow_sq]
        field_simp [hF2_pos.ne']
      nlinarith [norm_nonneg z]
    · simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, z]
      have hsum :
          (∑ k : Fin n, M i k * ((directionalSizeFactor lam b i)⁻¹ * M i k)) =
            (directionalSizeFactor lam b i)⁻¹ * ∑ k : Fin n, M i k ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum, hrow_sq]
      field_simp [hF2_pos.ne']

/-- Original-space inclusion: for any controllable diagonalizable system with positive-definite
$G_\infty$, the controllability ellipsoid $E_\infty$ is contained in the circumscribed
parallelotope $P(\mathrm{Hypercube}(F_2))$ (Section 3.4). -/
theorem controllabilityEllipsoid_subset_circumscribedParallelotope {n : ℕ}
    (A P Q : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    {lam : Fin n → ℝ} (hlam : ∀ i : Fin n, -1 < lam i ∧ lam i < 1)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hdiag : Q * A * P = Matrix.diagonal lam)
    (hG : (infiniteControllabilityGramian A B).PosSemidef)
    (hG_pd : (infiniteControllabilityGramian A B).PosDef) :
    controllabilityEllipsoid (infiniteControllabilityGramian A B) hG ⊆
      circumscribedParallelotope P (directionalSizeFactor lam (leftEigProj Q B)) := by
  have hA := isSchurStable_of_conj_diagonal hlam hPQ hQP hdiag
  have hconj := infiniteControllabilityGramian_conj hA B hPQ hQP
  have hQB : Q * B = Matrix.replicateCol (Fin 1) (leftEigProj Q B) := by
    ext i j
    fin_cases j
    rfl
  rw [hdiag, hQB] at hconj
  let G := infiniteControllabilityGramian A B
  let Gbar := infiniteControllabilityGramian
    (Matrix.diagonal lam) (Matrix.replicateCol (Fin 1) (leftEigProj Q B))
  change Gbar = Q * G * Qᵀ at hconj
  have hGbar_psd : Gbar.PosSemidef :=
    posSemidef_infiniteControllabilityGramian (isSchurStable_diagonal hlam) _
  have hcongr := controllabilityEllipsoid_congr_of_posDef
    G P Q hG hG_pd (hconj ▸ hGbar_psd) hPQ hQP
  intro x hx
  have hQx_mem : Matrix.toEuclideanLin Q x ∈
      controllabilityEllipsoid (Q * G * Qᵀ) (hconj ▸ hGbar_psd) := by
    rw [hcongr]
    exact ⟨x, hx, rfl⟩
  have hQx_bar : Matrix.toEuclideanLin Q x ∈ controllabilityEllipsoid Gbar hGbar_psd := by
    convert hQx_mem using 2
  have hcube := mem_circumscribedHypercube_of_mem_diagonal_ellipsoid hlam (leftEigProj Q B)
    hGbar_psd hQx_bar
  refine ⟨Matrix.toEuclideanLin Q x, hcube, ?_⟩
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  change (P *ᵥ (Q *ᵥ x.ofLp)) i = x.ofLp i
  rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]

end CircumscribedBoxes

/-! ### 4. Volume decomposition via circumscribed boxes and monotonicity comparisons -/

section VolumeComparisons

/-- Factorization of the controllability ellipsoid volume in terms of the hypersphere volume
coefficient, shape factor $F_1$, $|\det P|$, and the circumscribed hypercube volume
(Section 3.4). -/
theorem volume_eq_hypersphere_mul_shape_mul_hypercube {n : ℕ}
    (A P Q : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    {lam : Fin n → ℝ} (hlam : ∀ i : Fin n, -1 < lam i ∧ lam i < 1)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hdiag : Q * A * P = Matrix.diagonal lam)
    (hG : (infiniteControllabilityGramian A B).PosSemidef) :
    MeasureTheory.volume.real
        (controllabilityEllipsoid (infiniteControllabilityGramian A B) hG) =
      (hypersphereVolumeCoeff n / 2 ^ n) * |P.det| * ellipsoidShapeFactor lam *
        MeasureTheory.volume.real
          (circumscribedHypercube (directionalSizeFactor lam (leftEigProj Q B))) := by
  have hr : ∀ i : Fin n, 0 ≤ directionalSizeFactor lam (leftEigProj Q B) i := fun i ↦ by
    rw [directionalSizeFactor_def]
    exact div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  rw [theorem2_volume_infiniteControllabilityEllipsoid A P Q B hlam hPQ hQP hdiag hG,
    volume_circumscribedHypercube hr]
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  field_simp [h2]

/-- Factorization of the controllability ellipsoid volume in terms of $H_n / 2^n$, the shape
factor $F_1$, and the circumscribed parallelotope volume (Section 3.4). -/
theorem volume_eq_hypersphere_mul_shape_mul_parallelotope {n : ℕ}
    (A P Q : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    {lam : Fin n → ℝ} (hlam : ∀ i : Fin n, -1 < lam i ∧ lam i < 1)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hdiag : Q * A * P = Matrix.diagonal lam)
    (hG : (infiniteControllabilityGramian A B).PosSemidef) :
    MeasureTheory.volume.real
        (controllabilityEllipsoid (infiniteControllabilityGramian A B) hG) =
      (hypersphereVolumeCoeff n / 2 ^ n) * ellipsoidShapeFactor lam *
        MeasureTheory.volume.real
          (circumscribedParallelotope P (directionalSizeFactor lam (leftEigProj Q B))) := by
  have hr : ∀ i : Fin n, 0 ≤ directionalSizeFactor lam (leftEigProj Q B) i := fun i ↦ by
    rw [directionalSizeFactor_def]
    exact div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  rw [volume_eq_hypersphere_mul_shape_mul_hypercube A P Q B hlam hPQ hQP hdiag hG,
    volume_circumscribedParallelotope P hr, volume_circumscribedHypercube hr]
  ring

/-- Pairwise dominance of 2D section shape factors ($F_{1, i, j}(\lambda) \le F_{1, i, j}(\mu)$
for all $i < j$, strict for at least one pair, with $\lambda$ injective) implies
$F_1(\lambda) < F_1(\mu)$ (Section 3.4 (1)). -/
theorem ellipsoidShapeFactor_lt_of_sectionShapeFactor2D_le {n : ℕ} {lam mu : Fin n → ℝ}
    (hlam : ∀ i : Fin n, -1 < lam i ∧ lam i < 1) (hinj : Function.Injective lam)
    (hle : ∀ i : Fin n, ∀ j ∈ Finset.Ioi i,
      sectionShapeFactor2D lam i j ≤ sectionShapeFactor2D mu i j)
    (hex : ∃ i : Fin n, ∃ j ∈ Finset.Ioi i,
      sectionShapeFactor2D lam i j < sectionShapeFactor2D mu i j) :
    ellipsoidShapeFactor lam < ellipsoidShapeFactor mu := by
  rw [ellipsoidShapeFactor_eq_prod_sectionShapeFactor2D,
    ellipsoidShapeFactor_eq_prod_sectionShapeFactor2D]
  have hpos_entry : ∀ i : Fin n, ∀ j ∈ Finset.Ioi i, 0 < sectionShapeFactor2D lam i j := by
    intro i j hj
    have hne : sectionShapeFactor2D lam i j ≠ 0 := fun h0 ↦
      (Finset.mem_Ioi.mp hj).ne (hinj ((sectionShapeFactor2D_eq_zero_iff hlam i j).mp h0))
    exact lt_of_le_of_ne (sectionShapeFactor2D_nonneg lam i j) hne.symm
  have hprod_le : ∀ i : Fin n,
      (∏ j ∈ Finset.Ioi i, sectionShapeFactor2D lam i j) ≤
        ∏ j ∈ Finset.Ioi i, sectionShapeFactor2D mu i j := by
    intro i
    have h0 : ∀ j ∈ Finset.Ioi i, 0 ≤ sectionShapeFactor2D lam i j :=
      fun j hj ↦ (hpos_entry i j hj).le
    have h1 := hle i
    generalize Finset.Ioi i = S at h0 h1 ⊢
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha0 := h0 a (Finset.mem_insert_self a s)
      have ha1 := h1 a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∏ j ∈ s, sectionShapeFactor2D lam i j :=
        Finset.prod_nonneg fun j hj ↦ h0 j (Finset.mem_insert_of_mem hj)
      have hs1 := ih (fun j hj ↦ h0 j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ h1 j (Finset.mem_insert_of_mem hj))
      exact mul_le_mul ha1 hs1 hs0 (ha0.trans ha1)
  obtain ⟨i0, j0, hj0, hlt0⟩ := hex
  have hinner_lt :
      (∏ j ∈ Finset.Ioi i0, sectionShapeFactor2D lam i0 j) <
        ∏ j ∈ Finset.Ioi i0, sectionShapeFactor2D mu i0 j := by
    rw [← Finset.mul_prod_erase (Finset.Ioi i0) _ hj0,
      ← Finset.mul_prod_erase (Finset.Ioi i0) _ hj0]
    have hrest_pos :
        0 < ∏ j ∈ (Finset.Ioi i0).erase j0, sectionShapeFactor2D lam i0 j :=
      Finset.prod_pos fun j hj ↦ hpos_entry i0 j (Finset.mem_of_mem_erase hj)
    have hrest_le :
        (∏ j ∈ (Finset.Ioi i0).erase j0, sectionShapeFactor2D lam i0 j) ≤
          ∏ j ∈ (Finset.Ioi i0).erase j0, sectionShapeFactor2D mu i0 j := by
      have h0 : ∀ j ∈ (Finset.Ioi i0).erase j0, 0 ≤ sectionShapeFactor2D lam i0 j :=
        fun j hj ↦ (hpos_entry i0 j (Finset.mem_of_mem_erase hj)).le
      have h1 : ∀ j ∈ (Finset.Ioi i0).erase j0,
          sectionShapeFactor2D lam i0 j ≤ sectionShapeFactor2D mu i0 j :=
        fun j hj ↦ hle i0 j (Finset.mem_of_mem_erase hj)
      generalize (Finset.Ioi i0).erase j0 = S at h0 h1 ⊢
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha0 := h0 a (Finset.mem_insert_self a s)
        have ha1 := h1 a (Finset.mem_insert_self a s)
        have hs0 : 0 ≤ ∏ j ∈ s, sectionShapeFactor2D lam i0 j :=
          Finset.prod_nonneg fun j hj ↦ h0 j (Finset.mem_insert_of_mem hj)
        have hs1 := ih (fun j hj ↦ h0 j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ h1 j (Finset.mem_insert_of_mem hj))
        exact mul_le_mul ha1 hs1 hs0 (ha0.trans ha1)
    exact (mul_lt_mul_of_pos_right hlt0 hrest_pos).trans_le
      (mul_le_mul_of_nonneg_left hrest_le
        ((sectionShapeFactor2D_nonneg lam i0 j0).trans hlt0.le))
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
  have houter_pos :
      0 < ∏ i ∈ Finset.univ.erase i0, ∏ j ∈ Finset.Ioi i, sectionShapeFactor2D lam i j :=
    Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ hpos_entry i j hj
  have houter_le :
      (∏ i ∈ Finset.univ.erase i0, ∏ j ∈ Finset.Ioi i, sectionShapeFactor2D lam i j) ≤
        ∏ i ∈ Finset.univ.erase i0, ∏ j ∈ Finset.Ioi i, sectionShapeFactor2D mu i j := by
    have h0 : ∀ i ∈ Finset.univ.erase i0,
        0 ≤ ∏ j ∈ Finset.Ioi i, sectionShapeFactor2D lam i j :=
      fun i _ ↦ Finset.prod_nonneg fun j hj ↦ (hpos_entry i j hj).le
    have h1 : ∀ i ∈ Finset.univ.erase i0,
        (∏ j ∈ Finset.Ioi i, sectionShapeFactor2D lam i j) ≤
          ∏ j ∈ Finset.Ioi i, sectionShapeFactor2D mu i j :=
      fun i _ ↦ hprod_le i
    generalize Finset.univ.erase i0 = S at h0 h1 ⊢
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha0 := h0 a (Finset.mem_insert_self a s)
      have ha1 := h1 a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∏ i ∈ s, ∏ j ∈ Finset.Ioi i, sectionShapeFactor2D lam i j :=
        Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
      have hs1 := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul ha1 hs1 hs0 (ha0.trans ha1)
  have hinner_nonneg : 0 ≤ ∏ j ∈ Finset.Ioi i0, sectionShapeFactor2D lam i0 j :=
    Finset.prod_nonneg fun j hj ↦ (hpos_entry i0 j hj).le
  exact (mul_lt_mul_of_pos_right hinner_lt houter_pos).trans_le
    (mul_le_mul_of_nonneg_left houter_le (hinner_nonneg.trans hinner_lt.le))

/-- Comparative volume monotonicity (Section 3.4 (1)): when two systems have equal circumscribed
parallelotope volumes $V_{\mathrm{par}} > 0$, a strictly larger shape factor $F_1$ yields a
strictly larger controllability ellipsoid volume. -/
theorem volume_lt_of_shapeFactor_lt_of_same_parallelotope {n : ℕ}
    {V_par F1_a F1_b : ℝ} (hV : 0 < V_par) (hF : F1_a < F1_b) :
    (hypersphereVolumeCoeff n / 2 ^ n) * F1_a * V_par <
      (hypersphereVolumeCoeff n / 2 ^ n) * F1_b * V_par := by
  have hc : 0 < hypersphereVolumeCoeff n / 2 ^ n :=
    div_pos (hypersphereVolumeCoeff_pos n) (by positivity)
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hF hc) hV

/-- Comparative volume monotonicity (Section 3.4 (2)): when two systems have equal shape factor
$F_1 > 0$, a strictly larger circumscribed parallelotope volume yields a strictly larger
controllability ellipsoid volume. -/
theorem volume_lt_of_parallelotope_lt_of_same_shapeFactor {n : ℕ}
    {F1 V_par_a V_par_b : ℝ} (hF : 0 < F1) (hV : V_par_a < V_par_b) :
    (hypersphereVolumeCoeff n / 2 ^ n) * F1 * V_par_a <
      (hypersphereVolumeCoeff n / 2 ^ n) * F1 * V_par_b := by
  have hc : 0 < hypersphereVolumeCoeff n / 2 ^ n :=
    div_pos (hypersphereVolumeCoeff_pos n) (by positivity)
  exact mul_lt_mul_of_pos_left hV (mul_pos hc hF)

end VolumeComparisons

end Papers.arxiv_2004_05528
