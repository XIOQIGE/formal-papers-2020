module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Rocha, "Lp-improving properties of
   certain singular measures on the Heisenberg group", arXiv:2001.06936v2,
   https://arxiv.org/abs/2001.06936v2. Original paper copyright (c) 2020 Pablo Rocha, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_06936.RightConvolution
public import TauCeti.MeasureTheory.Function.AreaFormula.Graph

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.LinearAlgebra.Determinant

/-!
# Symplectic Determinants and Graph Surface Measure Equivalence

This module formalizes Lemma 1 and Proposition 2 from Section 2 of Pablo Rocha,
*"$L^p$-improving properties of certain singular measures on the Heisenberg group"*
(`arXiv:2001.06936v2`):

- **Lemma 1** (`det_diagonal_add_symplecticJ`, `det_diagonal_sub_symplecticJ`): for any
  $2n \times 2n$ real diagonal matrix $A = \mathrm{diag}(a_1, \dots, a_{2n})$,
  $\det(A \pm J) = \prod_{j=1}^n (a_j a_{n+j} + 1)$. Also records symmetry invariance
  `det_sub_symplecticJ_eq_det_add_symplecticJ`.
- **Proposition 2** (`subgroupClosure_graph_eq_top`, `nuZero_equiv_surfaceMeasure`): for $1 \le n$
  and any real symmetric $2n \times 2n$ matrix $A$, the graph of $\varphi_A(y) = y^T A y$ generates
  all of $\mathbb{H}^n$, and the cut-off graph measure $\nu_0 = \eta \mu_A$ is equivalent to
  $\eta \sigma$ where $\sigma$ is the $2n$-dimensional Euclidean Hausdorff surface measure on the
  graph of $\varphi_A$ (`TauCeti.MeasureTheory.Function.AreaFormula.Graph`), yielding
  `typeSet_nuZero_eq_typeSet_surfaceMeasure`.

## Main declarations

- `Papers.arxiv_2001_06936.det_sub_symplecticJ_eq_det_add_symplecticJ`,
  `Papers.arxiv_2001_06936.det_diagonal_add_symplecticJ`,
  `Papers.arxiv_2001_06936.det_diagonal_sub_symplecticJ`.
- `Papers.arxiv_2001_06936.subgroupClosure_graph_eq_top`,
  `Papers.arxiv_2001_06936.graphSurfaceMeasure`,
  `Papers.arxiv_2001_06936.cutoffGraphSurfaceMeasure`,
  `Papers.arxiv_2001_06936.nuZero_equiv_surfaceMeasure`,
  `Papers.arxiv_2001_06936.typeSet_nuZero_eq_typeSet_surfaceMeasure`.

## Source correspondence

- `main.tex` (`arXiv:2001.06936v2`):
  - Section 2, Lemma 1 (`L182–L193`): `det_diagonal_add_symplecticJ`,
    `det_diagonal_sub_symplecticJ`.
  - Section 2, Proposition 2 (`L195–L218`) & Section 1 (`L125–L126`):
    `subgroupClosure_graph_eq_top`, `nuZero_equiv_surfaceMeasure`,
    `typeSet_nuZero_eq_typeSet_surfaceMeasure`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2001_06936

/-! ### 1. Lemma 1: Determinant of `A ± J` for Diagonal Matrices -/

section Determinants

/-- For any real symmetric $2n \times 2n$ matrix $A$, $\det(A - J) = \det(A + J)$. -/
theorem det_sub_symplecticJ_eq_det_add_symplecticJ {n : ℕ}
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hA : A.IsSymm) :
    (A - symplecticJ n).det = (A + symplecticJ n).det := by
  rw [← Matrix.det_transpose, Matrix.transpose_sub, hA.eq, symplecticJ_transpose, sub_neg_eq_add]

/-- **Lemma 1** (plus sign): for any diagonal matrix $A = \mathrm{diag}(a)$,
$\det(A + J) = \prod_{j=0}^{n-1} (a_j a_{n+j} + 1)$. -/
theorem det_diagonal_add_symplecticJ (n : ℕ) (a : Fin (2 * n) → ℝ) :
    (Matrix.diagonal a + symplecticJ n).det =
      ∏ j : Fin n, (a ⟨j.val, by omega⟩ * a ⟨n + j.val, by omega⟩ + 1) := by
  let aL : Fin n → ℝ := fun j ↦ a ⟨j.val, by omega⟩
  let aR : Fin n → ℝ := fun j ↦ a ⟨n + j.val, by omega⟩
  let AL : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal aL
  let AR : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal aR
  have hdiag : (Matrix.diagonal a).submatrix (sumEquivTwoMul n) (sumEquivTwoMul n) =
      Matrix.fromBlocks AL 0 0 AR := by
    ext x y
    rcases x with i | i <;> rcases y with j | j <;>
      simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, AL, AR]
    · by_cases hij : i = j
      · subst hij
        have hval : sumEquivTwoMul n (Sum.inl i) = ⟨i.val, by omega⟩ :=
          Fin.ext (sumEquivTwoMul_apply_left n i)
        simp [aL, hval]
      · have hne : sumEquivTwoMul n (Sum.inl i) ≠ sumEquivTwoMul n (Sum.inl j) :=
          (sumEquivTwoMul n).injective.ne (by simp [hij])
        simp [hne, hij]
    · have hne : sumEquivTwoMul n (Sum.inl i) ≠ sumEquivTwoMul n (Sum.inr j) :=
        (sumEquivTwoMul n).injective.ne (by simp)
      simp [hne]
    · have hne : sumEquivTwoMul n (Sum.inr i) ≠ sumEquivTwoMul n (Sum.inl j) :=
        (sumEquivTwoMul n).injective.ne (by simp)
      simp [hne]
    · by_cases hij : i = j
      · subst hij
        have hval : sumEquivTwoMul n (Sum.inr i) = ⟨n + i.val, by omega⟩ :=
          Fin.ext (sumEquivTwoMul_apply_right n i)
        simp [aR, hval]
      · have hne : sumEquivTwoMul n (Sum.inr i) ≠ sumEquivTwoMul n (Sum.inr j) :=
          (sumEquivTwoMul n).injective.ne (by simp [hij])
        simp [hne, hij]
  have hsub : (Matrix.diagonal a + symplecticJ n).submatrix (sumEquivTwoMul n)
      (sumEquivTwoMul n) = Matrix.fromBlocks AL 1 (-1) AR := by
    change (Matrix.diagonal a).submatrix (sumEquivTwoMul n) (sumEquivTwoMul n) +
        (symplecticJ n).submatrix (sumEquivTwoMul n) (sumEquivTwoMul n) = _
    rw [hdiag, symplecticJ_submatrix_sumEquivTwoMul, Matrix.fromBlocks_add]
    simp
  let Z : Matrix (Fin n) (Fin n) ℝ := 0
  let I : Matrix (Fin n) (Fin n) ℝ := 1
  have hprod : Matrix.fromBlocks I AL Z I *
      Matrix.fromBlocks AL I (-I) AR *
      Matrix.fromBlocks I AR Z I *
      Matrix.fromBlocks I (-I) Z I *
      Matrix.fromBlocks I Z I I *
      Matrix.fromBlocks I (-I) Z I =
      Matrix.fromBlocks (AL * AR + I) Z Z I := by
    dsimp only [Z, I]
    simp only [Matrix.fromBlocks_multiply, one_mul, mul_one, zero_mul,
      mul_zero, neg_mul, mul_neg, add_zero, zero_add, add_neg_cancel]
    congr 1 <;> abel
  have hdet := congrArg Matrix.det hprod
  dsimp only [Z, I] at hdet
  simp only [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, mul_one, one_mul] at hdet
  have hdet_sub : (Matrix.diagonal a + symplecticJ n).det =
      (Matrix.fromBlocks AL 1 (-1) AR).det := by
    rw [← hsub]
    exact (Matrix.det_reindex_self (sumEquivTwoMul n).symm
      (Matrix.diagonal a + symplecticJ n)).symm
  rw [hdet_sub, hdet]
  have hALR : AL * AR + 1 = Matrix.diagonal fun j : Fin n ↦ aL j * aR j + 1 := by
    ext i j
    simp only [AL, AR, Matrix.add_apply, Matrix.diagonal_mul_diagonal, Matrix.one_apply,
      Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [hALR, Matrix.det_diagonal]

/-- **Lemma 1** (minus sign): for any diagonal matrix $A = \mathrm{diag}(a)$,
$\det(A - J) = \prod_{j=0}^{n-1} (a_j a_{n+j} + 1)$. -/
theorem det_diagonal_sub_symplecticJ (n : ℕ) (a : Fin (2 * n) → ℝ) :
    (Matrix.diagonal a - symplecticJ n).det =
      ∏ j : Fin n, (a ⟨j.val, by omega⟩ * a ⟨n + j.val, by omega⟩ + 1) := by
  rw [det_sub_symplecticJ_eq_det_add_symplecticJ (Matrix.isSymm_diagonal a),
    det_diagonal_add_symplecticJ]

end Determinants

/-! ### 2. Proposition 2: Group Generation and Graph Surface Measure Equivalence -/

section GraphGeometry

private lemma quadForm_eq_zero_imp_zero {n : ℕ}
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hA : A.IsSymm)
    (h0 : ∀ y : EuclideanSpace ℝ (Fin (2 * n)), quadForm A y = 0) : A = 0 := by
  ext i j
  let ei : EuclideanSpace ℝ (Fin (2 * n)) := EuclideanSpace.single i 1
  let ej : EuclideanSpace ℝ (Fin (2 * n)) := EuclideanSpace.single j 1
  have hpol := congrArg₂ (· - ·) (h0 (ei + ej)) (h0 (ei - ej))
  rw [quadForm_add hA, quadForm_sub hA] at hpol
  have hei_dot : ei.ofLp ⬝ᵥ (A *ᵥ ej.ofLp) = A i j := by
    change Pi.single (M := fun _ : Fin (2 * n) ↦ ℝ) i 1 ⬝ᵥ
      (A *ᵥ Pi.single (M := fun _ : Fin (2 * n) ↦ ℝ) j 1) = A i j
    simp
  rw [Matrix.zero_apply]
  linarith [hei_dot]

/-- **Proposition 2 (part 1)**: for $1 \le n$ and any real symmetric $2n \times 2n$ matrix $A$, the
graph $\{(y, y^T A y) : y \in \mathbb{R}^{2n}\}$ generates the entire Heisenberg group
$\mathbb{H}^n$. -/
theorem subgroupClosure_graph_eq_top {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hA : A.IsSymm) :
    Subgroup.closure (Set.range (graphMap A)) = ⊤ := by
  rw [eq_top_iff]
  intro p _
  let G := Subgroup.closure (Set.range (graphMap A))
  have hgr (x : EuclideanSpace ℝ (Fin (2 * n))) : (⟨x, quadForm A x⟩ : HeisenbergGroup n) ∈ G :=
    Subgroup.subset_closure ⟨x, graphMap_def A x⟩
  have hvert : ∀ t : ℝ, (⟨0, t⟩ : HeisenbergGroup n) ∈ G := by
    by_cases hAz : A = 0
    · intro t
      let x₀ : EuclideanSpace ℝ (Fin (2 * n)) := EuclideanSpace.single ⟨0, by omega⟩ 1
      let y₀ : EuclideanSpace ℝ (Fin (2 * n)) := EuclideanSpace.single ⟨n, by omega⟩ 1
      have hx0 : (⟨x₀, 0⟩ : HeisenbergGroup n) ∈ G := by
        simpa [hAz, quadForm_def] using hgr x₀
      have hy0 : (⟨t • y₀, 0⟩ : HeisenbergGroup n) ∈ G := by
        simpa [hAz, quadForm_def] using hgr (t • y₀)
      have hxy0 : (⟨-x₀ - t • y₀, 0⟩ : HeisenbergGroup n) ∈ G := by
        simpa [hAz, quadForm_def] using hgr (-x₀ - t • y₀)
      have hsymp : symplecticForm n x₀ y₀ = 1 := by
        rw [symplecticForm_eq_sub]
        have h1 : ∑ k : Fin n, x₀ ⟨k.val, by omega⟩ * y₀ ⟨n + k.val, by omega⟩ = 1 := by
          rw [Finset.sum_eq_single ⟨0, hn⟩]
          · simp [x₀, y₀]
          · intro k _ hk
            have hk0 : (⟨k.val, by omega⟩ : Fin (2 * n)) ≠ ⟨0, by omega⟩ := by
              intro h; apply hk; ext; simpa using congrArg Fin.val h
            simp [x₀, hk0]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        have h2 : ∑ k : Fin n, x₀ ⟨n + k.val, by omega⟩ * y₀ ⟨k.val, by omega⟩ = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hne : (⟨n + k.val, by omega⟩ : Fin (2 * n)) ≠ ⟨0, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [x₀, hne]
        rw [h1, h2, sub_zero]
      have hprod : (⟨x₀, 0⟩ : HeisenbergGroup n) * ⟨t • y₀, 0⟩ * ⟨-x₀ - t • y₀, 0⟩ = ⟨0, t⟩ := by
        ext
        · simp [sub_eq_add_neg]; abel
        · simp only [HeisenbergGroup.mul_x, HeisenbergGroup.mul_t, zero_add, sub_eq_add_neg,
            symplecticForm_add_left, symplecticForm_add_right, symplecticForm_smul_left,
            symplecticForm_smul_right, symplecticForm_neg_right, symplecticForm_self,
            symplecticForm_skew n y₀ x₀, hsymp]
          ring
      rw [← hprod]
      exact G.mul_mem (G.mul_mem hx0 hy0) hxy0
    · have hex : ∃ x₀ : EuclideanSpace ℝ (Fin (2 * n)), quadForm A x₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hAz (quadForm_eq_zero_imp_zero hA h)
      obtain ⟨x₀, hx₀⟩ := hex
      have hpos : ∀ s : ℝ, 0 < s → (⟨0, s⟩ : HeisenbergGroup n) ∈ G := by
        intro s hs
        let c : ℝ := Real.sqrt (s / (2 * |quadForm A x₀|))
        have hc_sq : 2 * c ^ 2 * |quadForm A x₀| = s := by
          have hc0 : 0 ≤ s / (2 * |quadForm A x₀|) := div_nonneg hs.le (by positivity)
          rw [Real.sq_sqrt hc0]
          have hq : (2 * |quadForm A x₀|) ≠ 0 := by positivity
          field_simp [hq]
        have hmul : (⟨c • x₀, quadForm A (c • x₀)⟩ : HeisenbergGroup n) *
            ⟨-(c • x₀), quadForm A (-(c • x₀))⟩ =
            ⟨0, 2 * c ^ 2 * quadForm A x₀⟩ := by
          ext
          · simp
          · simp [quadForm_smul]; ring
        have hmem : (⟨0, 2 * c ^ 2 * quadForm A x₀⟩ : HeisenbergGroup n) ∈ G := by
          rw [← hmul]; exact G.mul_mem (hgr _) (hgr _)
        rcases lt_or_gt_of_ne hx₀ with hlt | hgt
        · have habs : |quadForm A x₀| = -quadForm A x₀ := abs_of_neg hlt
          have hinv : (⟨0, 2 * c ^ 2 * quadForm A x₀⟩ : HeisenbergGroup n)⁻¹ = ⟨0, s⟩ := by
            ext
            · simp
            · simp only [HeisenbergGroup.inv_t]
              rw [habs] at hc_sq
              linarith
          rw [← hinv]
          exact G.inv_mem hmem
        · have habs : |quadForm A x₀| = quadForm A x₀ := abs_of_pos hgt
          rw [habs] at hc_sq
          rwa [hc_sq] at hmem
      intro t
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · have hinv : (⟨0, -t⟩ : HeisenbergGroup n)⁻¹ = ⟨0, t⟩ := by ext <;> simp
        rw [← hinv]
        exact G.inv_mem (hpos (-t) (neg_pos.mpr ht))
      · exact G.one_mem
      · exact hpos t ht
  have hx_mem : (⟨p.x, 0⟩ : HeisenbergGroup n) ∈ G := by
    have hmul : (⟨p.x, quadForm A p.x⟩ : HeisenbergGroup n) * ⟨0, -quadForm A p.x⟩ =
        ⟨p.x, 0⟩ := by
      ext <;> simp
    rw [← hmul]
    exact G.mul_mem (hgr p.x) (hvert (-quadForm A p.x))
  have hp_eq : (⟨p.x, 0⟩ : HeisenbergGroup n) * ⟨0, p.t⟩ = p := by
    ext <;> simp
  rw [← hp_eq]
  exact G.mul_mem hx_mem (hvert p.t)

/-- Homeomorphism identifying the $L^2$-product graph space `WithLp 2 (ℝ × ℝ^{2n})` with
`HeisenbergGroup n` via `(t, y) ↦ (y, t)`. -/
noncomputable def toWithLpGraph (n : ℕ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 * n))) ≃ₜ HeisenbergGroup n where
  toFun p := ⟨p.snd, p.fst⟩
  invFun a := WithLp.toLp 2 (a.t, a.x)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    HeisenbergGroup.continuous_mk.comp
      ((WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin (2 * n)))).continuous.prodMk
        (WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin (2 * n)))).continuous)
  continuous_invFun :=
    (WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin (2 * n)))).symm
      |>.toContinuousLinearEquiv.continuous.comp
        (HeisenbergGroup.continuous_t.prodMk HeisenbergGroup.continuous_x)

@[simp]
theorem toWithLpGraph_normalGraphEmbedding (n : ℕ)
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (y : EuclideanSpace ℝ (Fin (2 * n))) :
    toWithLpGraph n (TauCeti.normalGraphEmbedding (quadForm A) y) = graphMap A y := by
  rw [graphMap_def]
  change (⟨(TauCeti.normalGraphEmbedding (quadForm A) y).snd,
    (TauCeti.normalGraphEmbedding (quadForm A) y).fst⟩ : HeisenbergGroup n) = _
  rw [TauCeti.normalGraphEmbedding_snd, TauCeti.normalGraphEmbedding_fst]

/-- The $2n$-dimensional Euclidean Hausdorff surface measure $\sigma$ on the graph of $\varphi_A$,
pushed forward to `HeisenbergGroup n`. -/
noncomputable def graphSurfaceMeasure (n : ℕ)
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) : Measure (HeisenbergGroup n) :=
  Measure.map (toWithLpGraph n)
    ((μHE[2 * n]).restrict (Set.range (TauCeti.normalGraphEmbedding (quadForm A))))

/-- Cut-off graph surface measure $\eta \sigma$ on `HeisenbergGroup n`. -/
noncomputable def cutoffGraphSurfaceMeasure (n : ℕ)
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ) : Measure (HeisenbergGroup n) :=
  (graphSurfaceMeasure n A).withDensity fun p ↦ ENNReal.ofReal (η p.x)

/-- Exact surface-area integral formula for `cutoffGraphSurfaceMeasure`. -/
theorem lintegral_cutoffGraphSurfaceMeasure (n : ℕ)
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : Measurable η)
    {f : HeisenbergGroup n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(cutoffGraphSurfaceMeasure n A η) =
      ∫⁻ y, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (quadForm A) y‖ ^ 2)) *
        (f (graphMap A y) * ENNReal.ofReal (η y)) := by
  have hd_meas : Measurable (fun p : HeisenbergGroup n ↦ ENNReal.ofReal (η p.x)) :=
    (hη.comp HeisenbergGroup.measurable_x).ennreal_ofReal
  rw [cutoffGraphSurfaceMeasure, graphSurfaceMeasure,
    lintegral_withDensity_eq_lintegral_mul₀ hd_meas.aemeasurable hf.aemeasurable,
    lintegral_map (hd_meas.mul hf) (toWithLpGraph n).continuous.measurable,
    ← setLIntegral_univ, Measure.restrict_restrict MeasurableSet.univ, Set.univ_inter,
    ← Set.image_univ]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n))) = 2 * n := by
    simp [finrank_euclideanSpace]
  have hdiff : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin (2 * n)))),
      DifferentiableAt ℝ (quadForm A) y := fun y _ ↦
    ((contDiff_quadForm A (m := (1 : ℕ))).differentiable (by simp)).differentiableAt
  have hres :=
    TauCeti.lintegral_normalGraphEmbedding_image_eq_lintegral_sqrt_one_add_norm_fderiv_sq_mul
      MeasurableSet.univ hdiff
      (fun x ↦ ((fun p : HeisenbergGroup n ↦ ENNReal.ofReal (η p.x)) * f) (toWithLpGraph n x))
  rw [hfin] at hres
  rw [hres]
  refine setLIntegral_univ _ |>.trans (lintegral_congr fun y ↦ ?_)
  simp only [Pi.mul_apply, toWithLpGraph_normalGraphEmbedding, graphMap_x,
    mul_comm (ENNReal.ofReal (η y))]

/-- **Proposition 2 (part 2)**: $\nu_0 = \eta \mu_A$ and $\eta \sigma$ are equivalent measures on
$\mathbb{H}^n$, satisfying $\nu_0 \le \eta \sigma \le C \nu_0$ for some constant $C \ge 1$ and
mutual absolute continuity. -/
theorem nuZero_equiv_surfaceMeasure (n : ℕ)
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η) :
    nuGamma A η 0 ≤ cutoffGraphSurfaceMeasure n A η ∧
      (∃ C : ℝ≥0, 1 ≤ C ∧ cutoffGraphSurfaceMeasure n A η ≤ (C : ℝ≥0∞) • nuGamma A η 0) ∧
      (nuGamma A η 0 ≪ cutoffGraphSurfaceMeasure n A η ∧
        cutoffGraphSurfaceMeasure n A η ≪ nuGamma A η 0) := by
  have hcont_fderiv : Continuous (fderiv ℝ (quadForm A)) :=
    (contDiff_quadForm A (m := (2 : ℕ))).continuous_fderiv (by norm_num)
  have hcont_jac : Continuous fun y : EuclideanSpace ℝ (Fin (2 * n)) ↦
      Real.sqrt (1 + ‖fderiv ℝ (quadForm A) y‖ ^ 2) :=
    (continuous_const.add (hcont_fderiv.norm.pow 2)).sqrt
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 2).bddAbove_image
    hcont_jac.continuousOn
  let C : ℝ≥0 := ⟨max 1 M, le_trans zero_le_one (le_max_left 1 M)⟩
  have hC1 : 1 ≤ C := le_max_left 1 M
  have hC_bound : ∀ y, ‖y‖ ≤ 2 → Real.sqrt (1 + ‖fderiv ℝ (quadForm A) y‖ ^ 2) ≤ C :=
    fun y hy ↦ (hM ⟨y, by simpa [Metric.mem_closedBall] using hy, rfl⟩).trans (le_max_right 1 M)
  have hle1 : nuGamma A η 0 ≤ cutoffGraphSurfaceMeasure n A η := by
    refine Measure.le_iff.2 fun E hE ↦ ?_
    rw [nuGamma_apply A hη.measurable 0 hE, ← lintegral_indicator_one hE,
      lintegral_cutoffGraphSurfaceMeasure n A hη.measurable (measurable_one.indicator hE)]
    refine lintegral_mono fun y ↦ ?_
    simp only [neg_zero, Real.rpow_zero, mul_one]
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (quadForm A) y‖ ^ 2)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _)))
    calc E.indicator 1 (graphMap A y) * ENNReal.ofReal (η y)
        = 1 * (E.indicator 1 (graphMap A y) * ENNReal.ofReal (η y)) := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (quadForm A) y‖ ^ 2)) *
            (E.indicator 1 (graphMap A y) * ENNReal.ofReal (η y)) :=
          mul_le_mul_of_nonneg_right h1 zero_le
  have hle2 : cutoffGraphSurfaceMeasure n A η ≤ (C : ℝ≥0∞) • nuGamma A η 0 := by
    refine Measure.le_iff.2 fun E hE ↦ ?_
    rw [smul_apply, smul_eq_mul, nuGamma_apply A hη.measurable 0 hE,
      ← lintegral_indicator_one hE,
      lintegral_cutoffGraphSurfaceMeasure n A hη.measurable (measurable_one.indicator hE)]
    simp only [neg_zero, Real.rpow_zero, mul_one]
    have hm_int : Measurable fun y ↦ E.indicator (1 : HeisenbergGroup n → ℝ≥0∞) (graphMap A y) *
        ENNReal.ofReal (η y) :=
      ((measurable_one.indicator hE).comp (continuous_graphMap A).measurable).mul
        hη.measurable.ennreal_ofReal
    rw [← lintegral_const_mul _ hm_int]
    refine lintegral_mono fun y ↦ ?_
    by_cases hy2 : ‖y‖ ≤ 2
    · have hle : ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (quadForm A) y‖ ^ 2)) ≤ C := by
        simpa [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal (hC_bound y hy2)
      exact mul_le_mul_of_nonneg_right hle zero_le
    · simp [hη.eq_zero_of_two_le_norm (not_le.mp hy2).le]
  refine ⟨hle1, ⟨C, hC1, hle2⟩, Measure.absolutelyContinuous_of_le hle1, ?_⟩
  exact Measure.absolutelyContinuous_of_le_smul (c := (C : ℝ≥0∞)) (by simpa using hle2)

theorem isFiniteMeasure_cutoffGraphSurfaceMeasure (n : ℕ)
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η) :
    IsFiniteMeasure (cutoffGraphSurfaceMeasure n A η) := by
  have := isFiniteMeasure_nuZero n A hη
  obtain ⟨_, ⟨C, _, hle2⟩, _⟩ := nuZero_equiv_surfaceMeasure n A hη
  constructor
  have h : cutoffGraphSurfaceMeasure n A η Set.univ ≤ (C : ℝ≥0∞) * nuGamma A η 0 Set.univ := by
    simpa [smul_apply, smul_eq_mul] using Measure.le_iff.1 hle2 Set.univ MeasurableSet.univ
  exact h.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _))

/-- Consequently, $\nu_0 = \eta \mu_A$ and $\eta \sigma_{\mathrm{gr}(\varphi)}$ have identical
type sets: $E_{\eta \mu_A} = E_{\eta \sigma_{\mathrm{gr}(\varphi)}}$. -/
theorem typeSet_nuZero_eq_typeSet_surfaceMeasure (n : ℕ)
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η) :
    typeSet n (nuGamma A η 0) = typeSet n (cutoffGraphSurfaceMeasure n A η) := by
  have := isFiniteMeasure_nuZero n A hη
  have := isFiniteMeasure_cutoffGraphSurfaceMeasure n A hη
  obtain ⟨hle1, ⟨C, _, hle2⟩, _⟩ := nuZero_equiv_surfaceMeasure n A hη
  ext ⟨x, y⟩
  simp only [mem_typeSet_iff]
  have hy0 : (ENNReal.ofReal y)⁻¹ ≠ 0 := by
    by_cases hy : ENNReal.ofReal y = 0 <;> simp [hy]
  constructor
  · rintro ⟨hx, hy, hB⟩
    exact ⟨hx, hy, hasLpBoundedness_mono_measure hle2 hy0 hB⟩
  · rintro ⟨hx, hy, hB⟩
    refine ⟨hx, hy, hasLpBoundedness_mono_measure (K := 1) ?_ hy0 hB⟩
    simpa using hle1

end GraphGeometry

end Papers.arxiv_2001_06936
