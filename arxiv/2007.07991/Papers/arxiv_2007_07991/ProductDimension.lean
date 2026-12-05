module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Soltanifar, "A Generalization of the
   Hausdorff Dimension Theorem for Fractals", arXiv:2007.07991v1 (submitted 2020-07-15, updated
   2021-06-05), https://arxiv.org/abs/2007.07991, DOI: https://doi.org/10.3390/math9131546.
   Original paper copyright (c) 2020-2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_07991.Dimensions

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Properties and Product Formula for Hausdorff Dimension (`Theorem 2.7`)

Formalization of Section 2.3 (`Theorem 2.7(i)–(vi)`) of Mohsen Soltanifar, *A Generalization of
the Hausdorff Dimension Theorem for Fractals* (`arXiv:2007.07991v1`).

## Main declarations

- `dimH_mem_Icc_euclidean`: Theorem 2.7(i), $0 \le \dim_H(C) \le n$ for $C \subseteq \mathbb{R}^n$.
- `dimH_mono_subset`: Theorem 2.7(ii), monotonicity $\dim_H(C_1) \le \dim_H(C_2)$ for
  $C_1 \subseteq C_2$.
- `dimH_affine_image_real`, `dimH_affine_image_euclidean`, `dimH_diag_affine_image_euclidean`:
  Theorem 2.7(iii), invariance of Hausdorff dimension under non-degenerate scalar and diagonal
  affine transformations.
- `dimH_iUnion_countable`: Theorem 2.7(iv), countable stability
  $\dim_H(\bigcup_{i \in I} C_i) = \sup_{i \in I} \dim_H(C_i)$.
- `dimH_euclideanBox_geometricCantor`: Theorem 2.7(v), finite product formula
  $\dim_H(\prod_{j=1}^n C_j) = \sum_{j=1}^n \dim_H(C_j)$ for geometric Uniform Cantor sets,
  together with the counterexample `not_theorem_2_7_v_unrestricted` for an unrestricted factor.
- `dimH_eq_finrank_of_volume_pos`: Theorem 2.7(vi), $\dim_H(C) = n$ whenever $\lambda_n(C) > 0$.

## Source correspondence

- `Theorem 2.7` (`main.tex:166-175`): `dimH_mem_Icc_euclidean`, `dimH_mono_subset`,
  `dimH_affine_image_real`, `dimH_affine_image_euclidean`, `dimH_iUnion_countable`,
  `dimH_euclideanBox_geometricCantor`, `not_theorem_2_7_v_unrestricted`,
  `dimH_eq_finrank_of_volume_pos`.

## Formalization Notes

- `Theorem 2.7(v)` (`main.tex:173`) states $\dim_H(\prod_{i \in I} C_i) = \sum_{i \in I}
  \dim_H(C_i)$ whenever $I$ is finite and one of $C_i$ is a Uniform Cantor set; this fails in
  general (e.g., if another factor $C_1 = \emptyset$, formalized in
  `not_theorem_2_7_v_unrestricted`, or for non-regular / Besicovitch–Tricot factors), and is
  formalized in `dimH_euclideanBox_geometricCantor` for finite products of geometric Uniform Cantor
  sets.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2007_07991

/-! ### Theorem 2.7(i)–(iv) and (vi): Core Hausdorff Dimension Properties -/

/-- Theorem 2.7(i) (`main.tex:169`): for any $C \subseteq \mathbb{R}^n$,
$0 \le \dim_H(C) \le n$. -/
theorem dimH_mem_Icc_euclidean (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) :
    (0 : ℝ≥0∞) ≤ dimH C ∧ dimH C ≤ (n : ℝ≥0∞) := by
  refine ⟨by simp, ?_⟩
  calc dimH C ≤ dimH (univ : Set (EuclideanSpace ℝ (Fin n))) := dimH_mono (subset_univ C)
    _ = (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞) :=
      Real.dimH_univ_eq_finrank (EuclideanSpace ℝ (Fin n))
    _ = (n : ℝ≥0∞) := by simp

/-- Theorem 2.7(ii) (`main.tex:170`): monotonicity of Hausdorff dimension under inclusion. -/
theorem dimH_mono_subset {X : Type*} [EMetricSpace X] {C₁ C₂ : Set X} (hsub : C₁ ⊆ C₂) :
    dimH C₁ ≤ dimH C₂ :=
  dimH_mono hsub

/-- Theorem 2.7(iii) (`main.tex:171`, $\mathbb{R}$): affine invariance of Hausdorff dimension under
$x \mapsto c x + d$ for $c \ne 0$. -/
theorem dimH_affine_image_real {c : ℝ} (hc : c ≠ 0) (d : ℝ) (C : Set ℝ) :
    dimH ((fun x : ℝ ↦ c * x + d) '' C) = dimH C := by
  let f : ℝ → ℝ := fun x ↦ c * x + d
  let g : ℝ → ℝ := fun y ↦ c⁻¹ * (y - d)
  have hf : LipschitzWith ‖c‖₊ f := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [f, Real.dist_eq, coe_nnNorm, Real.norm_eq_abs]
    have hsub : c * x + d - (c * y + d) = c * (x - y) := by ring
    rw [hsub, abs_mul]
  have hg : LipschitzWith ‖c⁻¹‖₊ g := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [g, Real.dist_eq, coe_nnNorm, Real.norm_eq_abs]
    have hsub : c⁻¹ * (x - d) - c⁻¹ * (y - d) = c⁻¹ * (x - y) := by ring
    rw [hsub, abs_mul]
  have hinv : g '' (f '' C) = C := by
    ext x
    simp only [mem_image, exists_exists_and_eq_and, f, g]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have : c⁻¹ * (c * y + d - d) = y := by
        rw [add_sub_cancel_right]
        field_simp [hc]
      rwa [this]
    · intro hx
      exact ⟨x, hx, by
        rw [add_sub_cancel_right]
        field_simp [hc]⟩
  apply le_antisymm (hf.dimH_image_le C)
  calc dimH C = dimH (g '' (f '' C)) := by rw [hinv]
    _ ≤ dimH (f '' C) := hg.dimH_image_le _

/-- Theorem 2.7(iii) (`main.tex:171`, $\mathbb{R}^n$): affine invariance of Hausdorff dimension
under $x \mapsto c \cdot x + d$ for $c \ne 0$. -/
theorem dimH_affine_image_euclidean {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (d : EuclideanSpace ℝ (Fin n)) (C : Set (EuclideanSpace ℝ (Fin n))) :
    dimH ((fun x ↦ c • x + d) '' C) = dimH C := by
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ c • x + d
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ c⁻¹ • (y - d)
  have hf : LipschitzWith ‖c‖₊ f := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [f, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul, coe_nnNorm]
    exact le_rfl
  have hg : LipschitzWith ‖c⁻¹‖₊ g := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [g, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, coe_nnNorm]
    exact le_rfl
  have hinv : g '' (f '' C) = C := by
    ext x
    simp only [mem_image, exists_exists_and_eq_and, f, g, add_sub_cancel_right,
      inv_smul_smul₀ hc, exists_eq_right]
  apply le_antisymm (hf.dimH_image_le C)
  calc dimH C = dimH (g '' (f '' C)) := by rw [hinv]
    _ ≤ dimH (f '' C) := hg.dimH_image_le _

/-- Coordinate-wise diagonal affine invariance of Hausdorff dimension in $\mathbb{R}^n$ under
$x \mapsto (c_j x_j + d_j)_j$ with $c_j \ne 0$. -/
theorem dimH_diag_affine_image_euclidean {n : ℕ} (c : Fin n → ℝ) (hc : ∀ j, c j ≠ 0)
    (d : EuclideanSpace ℝ (Fin n)) (C : Set (EuclideanSpace ℝ (Fin n))) :
    dimH ((fun x : EuclideanSpace ℝ (Fin n) ↦
      (EuclideanSpace.equiv (Fin n) ℝ).symm (fun j ↦ c j * x j + d j)) '' C) = dimH C := by
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (fun j ↦ c j * x j + d j)
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (fun j ↦ (c j)⁻¹ * (y j - d j))
  have hlip_diag : ∀ (a : Fin n → ℝ) (b : EuclideanSpace ℝ (Fin n)),
      ∃ K : ℝ≥0, LipschitzWith K
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          (EuclideanSpace.equiv (Fin n) ℝ).symm (fun j ↦ a j * x j + b j)) := by
    intro a b
    refine ⟨Real.toNNReal (Real.sqrt (∑ j : Fin n, ‖a j‖ ^ 2)), ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    have hcoord : ∀ j : Fin n,
        ‖((EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ a i * x i + b i) -
          (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ a i * y i + b i)) j‖ ≤
          ‖a j‖ * ‖x - y‖ := by
      intro j
      change |a j * x.ofLp j + b.ofLp j - (a j * y.ofLp j + b.ofLp j)| ≤ |a j| * ‖x - y‖
      have hsub : a j * x.ofLp j + b.ofLp j - (a j * y.ofLp j + b.ofLp j) =
          a j * (x.ofLp j - y.ofLp j) := by ring
      rw [hsub, abs_mul]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (x - y) j) (abs_nonneg _)
    have hsq : ∑ j : Fin n,
        ‖((EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ a i * x i + b i) -
          (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ a i * y i + b i)) j‖ ^ 2 ≤
        (∑ j : Fin n, ‖a j‖ ^ 2) * ‖x - y‖ ^ 2 := by
      calc ∑ j : Fin n,
            ‖((EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ a i * x i + b i) -
              (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ a i * y i + b i)) j‖ ^ 2
          ≤ ∑ j : Fin n, (‖a j‖ * ‖x - y‖) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦
              sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _),
                abs_of_nonneg (by positivity)]; exact hcoord j)
        _ = (∑ j : Fin n, ‖a j‖ ^ 2) * ‖x - y‖ ^ 2 := by
            simp_rw [mul_pow]
            rw [← Finset.sum_mul]
    calc ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ a i * x i + b i) -
            (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ a i * y i + b i)‖
        = Real.sqrt (∑ j : Fin n,
            ‖((EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ a i * x i + b i) -
              (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ a i * y i + b i)) j‖ ^ 2) :=
          EuclideanSpace.norm_eq _
      _ ≤ Real.sqrt ((∑ j : Fin n, ‖a j‖ ^ 2) * ‖x - y‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (∑ j : Fin n, ‖a j‖ ^ 2) * ‖x - y‖ := by
          rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨Kf, hf⟩ := hlip_diag c d
  have heq_g : g = fun y : EuclideanSpace ℝ (Fin n) ↦
      (EuclideanSpace.equiv (Fin n) ℝ).symm (fun j ↦ (c j)⁻¹ * y j + (-(c j)⁻¹ * d j)) := by
    ext y j; simp [g]; ring
  obtain ⟨Kg, hg0⟩ := hlip_diag (fun j ↦ (c j)⁻¹)
    ((EuclideanSpace.equiv (Fin n) ℝ).symm fun j ↦ -(c j)⁻¹ * d j)
  have hg : LipschitzWith Kg g := by
    convert hg0 using 1
    rw [heq_g]
    ext y j
    simp
  have hinv : g '' (f '' C) = C := by
    ext x
    simp only [mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨y, hy, rfl⟩
      convert hy using 1
      ext j
      simp [f, g]
      field_simp [hc j]
    · intro hx
      refine ⟨x, hx, ?_⟩
      ext j
      simp [f, g]
      field_simp [hc j]
  apply le_antisymm (hf.dimH_image_le C)
  calc dimH C = dimH (g '' (f '' C)) := by rw [hinv]
    _ ≤ dimH (f '' C) := hg.dimH_image_le _

/-- Theorem 2.7(iv) (`main.tex:172`): countable stability of Hausdorff dimension. -/
theorem dimH_iUnion_countable {X : Type*} [EMetricSpace X] {ι : Type*} [Countable ι]
    (C : ι → Set X) :
    dimH (⋃ i, C i) = ⨆ i, dimH (C i) :=
  dimH_iUnion C

/-- Theorem 2.7(vi) (`main.tex:174`): any subset $C \subseteq \mathbb{R}^n$ with positive
$n$-dimensional Lebesgue measure $\lambda_n(C) > 0$ has $\dim_H(C) = n$. -/
theorem dimH_eq_finrank_of_volume_pos {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hvol : 0 < volume C) :
    dimH C = (n : ℝ≥0∞) := by
  apply le_antisymm (dimH_mem_Icc_euclidean n C).2
  have hhaar : (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))).IsAddHaarMeasure := by
    simpa using MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := EuclideanSpace ℝ (Fin n))
  have hfactor : Measure.addHaarScalarFactor (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin n)))
      volume ≠ 0 := by
    intro h0
    have heq := Measure.isAddLeftInvariant_eq_smul
      (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))) volume
    have hball : (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))) (Metric.ball 0 1) = 0 := by
      rw [heq, h0, zero_smul, FunLike.coe_zero, Pi.zero_apply]
    exact (Metric.measure_ball_pos (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))) 0
      zero_lt_one).ne' hball
  have hμH_ne : (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))) C ≠ 0 := by
    have heq := Measure.isAddLeftInvariant_eq_smul
      (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))) volume
    rw [heq]
    simp [hfactor, hvol.ne']
  exact le_dimH_of_hausdorffMeasure_ne_zero hμH_ne

/-! ### Theorem 2.7(v): Product Formula for Geometric Uniform Cantor Sets -/

/-- Coordinate-level branch limit map `(ℕ → Fin (s + 1)) → ℝ` for the geometric Uniform Cantor set
with $l = 0$ is separated by $\delta \beta^k$ at index $k$. -/
private lemma cantorBranchLimit_geometric_zero_sep {s : ℕ} (hs : 1 ≤ s) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1 / (s + 1 : ℝ)) (α γ : ℕ → Fin (s + 1)) (k : ℕ) (hne : α k ≠ γ k) :
    ((1 - (s + 1 : ℝ) * β) / (s : ℝ)) * β ^ k ≤
      dist (cantorBranchLimit (geometricRemovingSeq s β 0) s α)
        (cantorBranchLimit (geometricRemovingSeq s β 0) s γ) := by
  have hrem := isRemovingSeq_geometricRemovingSeq hβ0 hβ1 le_rfl zero_lt_one
  have hs1 : (1 : ℝ) < s + 1 := by
    have : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
    linarith
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hβ_lt_one : β < 1 := lt_trans hβ1 (by rw [div_lt_one (by positivity)]; exact hs1)
  have hr1 : (s + 1 : ℝ) * β < 1 := by
    have := (mul_lt_mul_iff_of_pos_left (by positivity : (0 : ℝ) < s + 1)).mpr hβ1
    rwa [mul_one_div_cancel (by positivity)] at this
  obtain ⟨m, hmk, hpre, hm_ne⟩ := Dynamics.exists_first_ne_of_ne hne
  have hinit : Fin.init (fun j : Fin (m + 1) ↦ α j.1) =
      Fin.init (fun j : Fin (m + 1) ↦ γ j.1) := by
    ext j
    exact congr_arg Fin.val (hpre j.1 j.2)
  have hgap : cantorGapLen (geometricRemovingSeq s β 0) s m ≤
      dist (cantorBranchLimit (geometricRemovingSeq s β 0) s α)
        (cantorBranchLimit (geometricRemovingSeq s β 0) s γ) := by
    rw [Real.dist_eq]
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hm_ne) with hlt | hgt
    · have hsib := cantorBranch_sibling_sep hrem hs m hinit hlt
      have hα_mem := cantorBranchLimit_mem_cantorInterval hrem hs α (m + 1)
      have hγ_mem := cantorBranchLimit_mem_cantorInterval hrem hs γ (m + 1)
      rw [mem_cantorInterval_iff] at hα_mem hγ_mem
      rw [abs_sub_comm, abs_of_nonneg (by linarith [cantorGapLen_pos hrem hs m])]
      linarith [hα_mem.2, hγ_mem.1]
    · have hsib := cantorBranch_sibling_sep hrem hs m hinit.symm hgt
      have hα_mem := cantorBranchLimit_mem_cantorInterval hrem hs α (m + 1)
      have hγ_mem := cantorBranchLimit_mem_cantorInterval hrem hs γ (m + 1)
      rw [mem_cantorInterval_iff] at hα_mem hγ_mem
      rw [abs_of_nonneg (by linarith [cantorGapLen_pos hrem hs m])]
      linarith [hα_mem.1, hγ_mem.2]
  have hgap_ge : ((1 - (s + 1 : ℝ) * β) / (s : ℝ)) * β ^ k ≤
      cantorGapLen (geometricRemovingSeq s β 0) s m := by
    rw [cantorGapLen_def, geometricRemovingSeq_succ]
    simp only [sub_zero, mul_one]
    have hβ_pow : β ^ k ≤ β ^ m := pow_le_pow_of_le_one (le_of_lt hβ0) (le_of_lt hβ_lt_one) hmk
    have hc_nonneg : 0 ≤ (1 - (s + 1 : ℝ) * β) / (s : ℝ) :=
      div_nonneg (le_of_lt (sub_pos.mpr hr1)) (le_of_lt hs_pos)
    have hsimp : ((s + 1 : ℝ) * β) ^ m * (1 - (s + 1 : ℝ) * β) /
        ((s : ℝ) * (s + 1 : ℝ) ^ m) =
        ((1 - (s + 1 : ℝ) * β) / (s : ℝ)) * β ^ m := by
      have hs1_ne : (s + 1 : ℝ) ≠ 0 := by positivity
      have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
      rw [mul_pow]
      field_simp [hs1_ne, hs_ne]
    rw [hsimp]
    exact mul_le_mul_of_nonneg_left hβ_pow hc_nonneg
  exact le_trans hgap_ge hgap

/-- Coordinate-wise Frostman measure on `[0, 1]` for a geometric Uniform Cantor set
$C_{\{\beta_n(s,\beta,l)\}}(s, l)$ ($0 \le l < 1$), assigning full mass $1$ to the Cantor set
and scaling as $K \cdot (\mathrm{diam}\,U)^d$ on intervals of small diameter. -/
private lemma exists_frostman_measure_geometricCantor {s : ℕ} (hs : 1 ≤ s) {β l : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1 / (s + 1 : ℝ)) (hl0 : 0 ≤ l) (hl1 : l < 1) :
    ∃ (μ : Measure ℝ) (K r₀ : ℝ),
      IsProbabilityMeasure μ ∧
      0 < K ∧ 0 < r₀ ∧
      μ (uniformCantorSet (geometricRemovingSeq s β l) s) = 1 ∧
      ∀ U : Set ℝ, Metric.ediam U ≤ ENNReal.ofReal r₀ →
        μ U ≤ ENNReal.ofReal K *
          Metric.ediam U ^ (dimH (uniformCantorSet (geometricRemovingSeq s β l) s)).toReal := by
  have hrem := isRemovingSeq_geometricRemovingSeq hβ0 hβ1 hl0 hl1
  rcases eq_or_lt_of_le hl0 with rfl | hl_pos
  · -- Zero-measure case `l = 0`: push forward `Dynamics.uniformCylinderMeasure (s + 1)`
    have hN : 2 ≤ s + 1 := by omega
    have : NeZero (s + 1) := ⟨by omega⟩
    let f : (ℕ → Fin (s + 1)) → ℝ := cantorBranchLimit (geometricRemovingSeq s β 0) s
    have hf_cont : Continuous f := continuous_cantorBranchLimit hrem hs
    have hf_range : Set.range f ⊆ uniformCantorSet (geometricRemovingSeq s β 0) s := by
      rintro _ ⟨α, rfl⟩
      exact cantorBranchLimit_mem hrem hs α
    have hs1 : (1 : ℝ) < s + 1 := by
      have : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
      linarith
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    have hβ_lt_one : β < 1 := lt_trans hβ1 (by rw [div_lt_one (by positivity)]; exact hs1)
    have hr1 : (s + 1 : ℝ) * β < 1 := by
      have := (mul_lt_mul_iff_of_pos_left (by positivity : (0 : ℝ) < s + 1)).mpr hβ1
      rwa [mul_one_div_cancel (by positivity)] at this
    set δ : ℝ := (1 - (s + 1 : ℝ) * β) / (s : ℝ)
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hr1) hs_pos
    set d₀ : ℝ := Real.log (s + 1 : ℝ) / (-Real.log β)
    have hd₀_pos : 0 < d₀ := div_pos (Real.log_pos hs1) (neg_pos.mpr (Real.log_neg hβ0 hβ_lt_one))
    have hd₀_eq : -Real.log ((s + 1 : ℕ) : ℝ) / Real.log β = d₀ := by
      dsimp [d₀]
      rw [Nat.cast_add, Nat.cast_one, div_neg, neg_div]
    refine ⟨(Dynamics.uniformCylinderMeasure (s + 1)).map f,
      ((δ * β)⁻¹) ^ d₀, δ * β, inferInstance,
      Real.rpow_pos_of_pos (inv_pos.mpr (mul_pos hδ_pos hβ0)) d₀,
      mul_pos hδ_pos hβ0, ?_, ?_⟩
    · have huniv : f ⁻¹' uniformCantorSet (geometricRemovingSeq s β 0) s = univ :=
        eq_univ_of_forall fun α ↦ hf_range ⟨α, rfl⟩
      rw [Measure.map_apply hf_cont.measurable (measurableSet_uniformCantorSet _ s), huniv,
        measure_univ]
    · intro U hdiam
      rw [dimH_geometricUniformCantorSet_zero hs hβ0 hβ1, ENNReal.toReal_ofReal (le_of_lt hd₀_pos)]
      have hle := Dynamics.map_uniformCylinderMeasure_apply_le_of_ediam_le hN hδ_pos hβ0 hβ_lt_one
        hf_cont (cantorBranchLimit_geometric_zero_sep hs hβ0 hβ1) hdiam
      rwa [hd₀_eq] at hle
  · -- Positive-measure case `0 < l < 1`: normalized restriction of Lebesgue measure
    set C := uniformCantorSet (geometricRemovingSeq s β l) s
    have hvolC : volume C = ENNReal.ofReal l := volume_uniformCantorSet hrem hs
    let μ : Measure ℝ := (ENNReal.ofReal l)⁻¹ • volume.restrict C
    have hμ_univ : μ univ = 1 := by
      simp [μ, hvolC, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hl_pos).ne'
        ENNReal.ofReal_ne_top]
    have : IsProbabilityMeasure μ := ⟨hμ_univ⟩
    refine ⟨μ, 2 / l, 1, inferInstance, div_pos zero_lt_two hl_pos, zero_lt_one, ?_, ?_⟩
    · simp [μ, hvolC, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hl_pos).ne'
        ENNReal.ofReal_ne_top]
    · intro U hdiam
      rw [dimH_geometricUniformCantorSet_pos hs hβ0 hβ1 hl_pos hl1, ENNReal.toReal_one,
        ENNReal.rpow_one]
      rcases Set.eq_empty_or_nonempty U with rfl | ⟨x₀, hx₀⟩
      · simp
      · have hne_top : Metric.ediam U ≠ ⊤ := (hdiam.trans_lt ENNReal.ofReal_lt_top).ne
        have hsub : U ⊆ Icc (x₀ - (Metric.ediam U).toReal) (x₀ + (Metric.ediam U).toReal) := by
          intro x hx
          have hedist : edist x x₀ ≤ ENNReal.ofReal (Metric.ediam U).toReal :=
            (Metric.ediam_le_iff.mp (ENNReal.ofReal_toReal hne_top).ge) x hx x₀ hx₀
          have hdist : dist x x₀ ≤ (Metric.ediam U).toReal := by
            rw [dist_edist]
            exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hedist).trans_eq
              (ENNReal.toReal_ofReal ENNReal.toReal_nonneg)
          rw [Real.dist_eq, abs_le] at hdist
          exact ⟨by linarith, by linarith⟩
        calc μ U ≤ μ (Icc (x₀ - (Metric.ediam U).toReal) (x₀ + (Metric.ediam U).toReal)) :=
              measure_mono hsub
          _ ≤ (ENNReal.ofReal l)⁻¹ *
              volume (Icc (x₀ - (Metric.ediam U).toReal) (x₀ + (Metric.ediam U).toReal)) := by
              simp only [μ, smul_apply, smul_eq_mul]
              exact mul_le_mul_of_nonneg_left (Measure.restrict_apply_le _ _) zero_le
          _ = (ENNReal.ofReal l)⁻¹ * ENNReal.ofReal (2 * (Metric.ediam U).toReal) := by
              rw [Real.volume_Icc]
              ring_nf
          _ = ENNReal.ofReal (2 / l) * Metric.ediam U := by
              rw [div_eq_mul_inv, ENNReal.ofReal_mul zero_le_two,
                ← ENNReal.ofReal_inv_of_pos hl_pos, ENNReal.ofReal_mul zero_le_two,
                ENNReal.ofReal_toReal hne_top]
              ring

/-- Lower bound in Theorem 2.7(v): for a finite product of geometric Uniform Cantor sets
$C_j = C_{\{\beta_n(s_j,\beta_j,l_j)\}}(s_j, l_j)$ in $\mathbb{R}^n$,
$\sum_{j=1}^n \dim_H(C_j) \le \dim_H(\prod_{j=1}^n C_j)$. -/
theorem sum_le_dimH_euclideanBox_geometricCantor {n : ℕ} (s : Fin n → ℕ) (hs : ∀ j, 1 ≤ s j)
    (β l : Fin n → ℝ) (hβ0 : ∀ j, 0 < β j) (hβ1 : ∀ j, β j < 1 / (s j + 1 : ℝ))
    (hl0 : ∀ j, 0 ≤ l j) (hl1 : ∀ j, l j < 1) :
    (∑ j : Fin n, dimH (uniformCantorSet (geometricRemovingSeq (s j) (β j) (l j)) (s j))) ≤
      dimH {x : EuclideanSpace ℝ (Fin n) |
        ∀ j : Fin n, x j ∈ uniformCantorSet (geometricRemovingSeq (s j) (β j) (l j)) (s j)} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let C : Fin n → Set ℝ := fun j ↦
    uniformCantorSet (geometricRemovingSeq (s j) (β j) (l j)) (s j)
  let box : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ j, x j ∈ C j}
  have hfrost : ∀ j : Fin n, ∃ (μ : Measure ℝ) (K r₀ : ℝ),
      IsProbabilityMeasure μ ∧ 0 < K ∧ 0 < r₀ ∧ μ (C j) = 1 ∧
      ∀ U : Set ℝ, Metric.ediam U ≤ ENNReal.ofReal r₀ →
        μ U ≤ ENNReal.ofReal K * Metric.ediam U ^ (dimH (C j)).toReal :=
    fun j ↦ exists_frostman_measure_geometricCantor (hs j) (hβ0 j) (hβ1 j) (hl0 j) (hl1 j)
  choose μ K r₀ hprob hK_pos hr₀_pos hμC hμ_diam using hfrost
  have hdim_ne_top : ∀ j, dimH (C j) ≠ ⊤ := by
    intro j
    have hle : dimH (C j) ≤ (1 : ℝ≥0∞) := by
      calc dimH (C j) ≤ dimH (univ : Set ℝ) := dimH_mono (subset_univ _)
        _ = (Module.finrank ℝ ℝ : ℝ≥0∞) := Real.dimH_univ_eq_finrank ℝ
        _ = 1 := by simp
    exact (hle.trans_lt ENNReal.one_lt_top).ne
  set d_sum : ℝ := ∑ j : Fin n, (dimH (C j)).toReal
  have hd_sum_eq : (∑ j : Fin n, dimH (C j)) = ENNReal.ofReal d_sum := by
    dsimp [d_sum]
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (ENNReal.ofReal_toReal (hdim_ne_top j)).symm
  rw [hd_sum_eq]
  let e : (Fin n → ℝ) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.symm
  let μ_box : Measure (EuclideanSpace ℝ (Fin n)) := (Measure.pi μ).map e
  have hμ_box_apply : ∀ A : Fin n → Set ℝ, (∀ j, MeasurableSet (A j)) →
      μ_box {x : EuclideanSpace ℝ (Fin n) | ∀ j, x j ∈ A j} = ∏ j : Fin n, μ j (A j) := by
    intro A hA
    have hpre : e ⁻¹' {x : EuclideanSpace ℝ (Fin n) | ∀ j, x j ∈ A j} =
        Set.univ.pi A := by
      ext f
      simp [e]
    rw [Measure.map_apply e.continuous.measurable
      (by
        have hpre' : {x : EuclideanSpace ℝ (Fin n) | ∀ j, x j ∈ A j} =
            (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' (Set.univ.pi A) := by
          ext x; simp
        rw [hpre']
        exact (MeasurableSet.univ_pi hA).preimage
          (EuclideanSpace.equiv (Fin n) ℝ).continuous.measurable),
      hpre, Measure.pi_pi]
  have hμ_box_mem : μ_box box = 1 := by
    rw [hμ_box_apply C fun j ↦ measurableSet_uniformCantorSet _ (s j)]
    simp [hμC]
  have hμ_ne : μ_box box ≠ 0 := by
    rw [hμ_box_mem]
    exact one_ne_zero
  set r_min : ℝ := Finset.univ.inf' Finset.univ_nonempty r₀
  have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hr₀_pos j
  set K_tot : ℝ := ∏ j : Fin n, K j * (2 : ℝ) ^ (dimH (C j)).toReal
  have hK_tot_pos : 0 < K_tot := Finset.prod_pos fun j _ ↦
    mul_pos (hK_pos j) (Real.rpow_pos_of_pos zero_lt_two _)
  have hK_ne : (⟨K_tot, le_of_lt hK_tot_pos⟩ : ℝ≥0) ≠ 0 := by
    intro h0
    exact (ne_of_gt hK_tot_pos) (congr_arg Subtype.val h0)
  have hbox_cap : ∀ (U : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ),
      0 < r → r ≤ r_min / 2 → Metric.ediam U ≤ ENNReal.ofReal r →
      μ_box U ≤ ENNReal.ofReal K_tot * ENNReal.ofReal r ^ d_sum := by
    intro U r hr_pos hr_le hU_le
    rcases Set.eq_empty_or_nonempty U with rfl | ⟨x₀, hx₀⟩
    · simp
    let I : Fin n → Set ℝ := fun j ↦ Icc (x₀ j - r) (x₀ j + r)
    have hU_sub : U ⊆ {x : EuclideanSpace ℝ (Fin n) | ∀ j, x j ∈ I j} := by
      intro x hx j
      have hcoord : dist (x j) (x₀ j) ≤ dist x x₀ := by
        calc dist (x j) (x₀ j) = ‖(x - x₀) j‖ := by
              rw [PiLp.sub_apply, Real.norm_eq_abs, Real.dist_eq]
          _ ≤ ‖x - x₀‖ := PiLp.norm_apply_le (x - x₀) j
          _ = dist x x₀ := (dist_eq_norm x x₀).symm
      have hedist : edist x x₀ ≤ ENNReal.ofReal r := (Metric.ediam_le_iff.mp hU_le) x hx x₀ hx₀
      have hdist : dist x x₀ ≤ r := by
        rw [dist_edist]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hedist).trans_eq
          (ENNReal.toReal_ofReal (le_of_lt hr_pos))
      rw [Real.dist_eq, abs_le] at hcoord
      exact ⟨by linarith, by linarith⟩
    have hI_diam : ∀ j : Fin n, Metric.ediam (I j) ≤ ENNReal.ofReal (r₀ j) := by
      intro j
      have hr_le_j : r_min ≤ r₀ j := Finset.inf'_le r₀ (Finset.mem_univ j)
      rw [Real.ediam_Icc]
      have hlen : x₀ j + r - (x₀ j - r) = 2 * r := by ring
      rw [hlen]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc μ_box U ≤ μ_box {x : EuclideanSpace ℝ (Fin n) | ∀ j, x j ∈ I j} := measure_mono hU_sub
      _ = ∏ j : Fin n, μ j (I j) := hμ_box_apply I fun _ ↦ measurableSet_Icc
      _ ≤ ∏ j : Fin n, (ENNReal.ofReal (K j) * Metric.ediam (I j) ^ (dimH (C j)).toReal) :=
          Finset.prod_le_prod fun j _ ↦ hμ_diam j (I j) (hI_diam j)
      _ = ENNReal.ofReal K_tot * ENNReal.ofReal r ^ d_sum := by
          have hterm : ∀ j : Fin n,
              ENNReal.ofReal (K j) * Metric.ediam (I j) ^ (dimH (C j)).toReal =
              ENNReal.ofReal (K j * (2 : ℝ) ^ (dimH (C j)).toReal * r ^ (dimH (C j)).toReal) := by
            intro j
            rw [Real.ediam_Icc]
            have hlen : x₀ j + r - (x₀ j - r) = 2 * r := by ring
            rw [hlen, ENNReal.ofReal_rpow_of_pos (mul_pos zero_lt_two hr_pos),
              ← ENNReal.ofReal_mul (le_of_lt (hK_pos j)),
              Real.mul_rpow zero_le_two (le_of_lt hr_pos), ← mul_assoc]
          simp_rw [hterm]
          rw [← ENNReal.ofReal_prod_of_nonneg fun j _ ↦
            mul_nonneg (mul_nonneg (le_of_lt (hK_pos j)) (Real.rpow_nonneg zero_le_two _))
              (Real.rpow_nonneg (le_of_lt hr_pos) _)]
          have hprod_split : (∏ j : Fin n,
              K j * (2 : ℝ) ^ (dimH (C j)).toReal * r ^ (dimH (C j)).toReal) =
              K_tot * r ^ d_sum := by
            rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hr_pos]
          rw [hprod_split, ENNReal.ofReal_mul (le_of_lt hK_tot_pos),
            ENNReal.ofReal_rpow_of_pos hr_pos]
  refine Dynamics.le_dimH_of_forall_ediam_le
    (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) μ_box hμ_ne hK_ne
    (ε := ENNReal.ofReal (r_min / 2)) (ENNReal.ofReal_pos.mpr (half_pos hr_min_pos))
    fun U hU_le ↦ ?_
  have hU_ne_top : Metric.ediam U ≠ ⊤ := (hU_le.trans_lt ENNReal.ofReal_lt_top).ne
  rcases eq_zero_or_pos (Metric.ediam U) with hU0 | hU_pos
  · rw [hU0]
    have hd_sum_pos : 0 < d_sum := by
      refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
      dsimp only [C]
      rcases eq_or_lt_of_le (hl0 j) with hlj | hlj
      · have hs1 : (1 : ℝ) < s j + 1 := by
          have : (1 : ℝ) ≤ s j := Nat.one_le_cast.mpr (hs j); linarith
        have hβ_lt : β j < 1 := lt_trans (hβ1 j) (by rw [div_lt_one (by positivity)]; exact hs1)
        have hd_pos : 0 < Real.log (s j + 1 : ℝ) / (-Real.log (β j)) :=
          div_pos (Real.log_pos hs1) (neg_pos.mpr (Real.log_neg (hβ0 j) hβ_lt))
        rw [← hlj, dimH_geometricUniformCantorSet_zero (hs j) (hβ0 j) (hβ1 j),
          ENNReal.toReal_ofReal (le_of_lt hd_pos)]
        exact hd_pos
      · rw [dimH_geometricUniformCantorSet_pos (hs j) (hβ0 j) (hβ1 j) hlj (hl1 j),
          ENNReal.toReal_one]
        exact zero_lt_one
    rw [ENNReal.zero_rpow_of_pos hd_sum_pos, mul_zero, nonpos_iff_eq_zero]
    have htend0 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal K_tot *
        ENNReal.ofReal ((r_min / 2) * (1 / 2 : ℝ) ^ m) ^ d_sum) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ (r_min / 2) * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (r_min / 2)
      have h2 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((r_min / 2) * (1 / 2 : ℝ) ^ m)) atTop (𝓝 0) :=
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1).trans (by simp)
      have h3 : Tendsto (fun m : ℕ ↦
          ENNReal.ofReal ((r_min / 2) * (1 / 2 : ℝ) ^ m) ^ d_sum) atTop (𝓝 0) := by
        simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hd_sum_pos] using
          ((ENNReal.continuous_rpow_const (y := d_sum)).tendsto (0 : ℝ≥0∞)).comp h2
      simpa using ENNReal.Tendsto.const_mul h3 (Or.inr ENNReal.ofReal_ne_top)
    refine le_antisymm (ge_of_tendsto htend0 (Eventually.of_forall fun m ↦ ?_)) zero_le
    have hr_m_pos : 0 < (r_min / 2) * (1 / 2 : ℝ) ^ m := by positivity
    have hr_m_le : (r_min / 2) * (1 / 2 : ℝ) ^ m ≤ r_min / 2 :=
      mul_le_of_le_one_right (le_of_lt (half_pos hr_min_pos))
        (pow_le_one₀ (by norm_num) (by norm_num))
    exact hbox_cap U _ hr_m_pos hr_m_le (by simp [hU0])
  · have hu_pos : 0 < (Metric.ediam U).toReal := ENNReal.toReal_pos hU_pos.ne' hU_ne_top
    have hu_le : (Metric.ediam U).toReal ≤ r_min / 2 :=
      ENNReal.toReal_le_of_le_ofReal (le_of_lt (half_pos hr_min_pos)) hU_le
    calc μ_box U ≤ ENNReal.ofReal K_tot * ENNReal.ofReal (Metric.ediam U).toReal ^ d_sum :=
          hbox_cap U (Metric.ediam U).toReal hu_pos hu_le (ENNReal.ofReal_toReal hU_ne_top).ge
      _ = ENNReal.ofNNReal ⟨K_tot, le_of_lt hK_tot_pos⟩ * Metric.ediam U ^ d_sum := by
          rw [ENNReal.ofReal_toReal hU_ne_top, ENNReal.ofReal_eq_coe_nnreal (le_of_lt hK_tot_pos)]
          rfl

/-- Dyadic-scale box cover bound for Theorem 2.7(v) upper bound: each geometric Uniform Cantor set
$C_{\{\beta_n(s,\beta,l)\}}(s, l)$ is covered at resolution $2^{-m}$ by at most
$(s + 1) \cdot (2^m)^d$ intervals of diameter $\le 2^{-m}$. -/
private lemma exists_dyadic_cover_geometricCantor {s : ℕ} (hs : 1 ≤ s) {β l : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1 / (s + 1 : ℝ)) (hl0 : 0 ≤ l) (hl1 : l < 1) (m : ℕ) :
    ∃ (N : ℕ) (I : Fin N → Set ℝ),
      (N : ℝ) ≤ (s + 1 : ℝ) *
        ((2 : ℝ) ^ m) ^ (dimH (uniformCantorSet (geometricRemovingSeq s β l) s)).toReal ∧
      (∀ i, Metric.ediam (I i) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m)) ∧
      uniformCantorSet (geometricRemovingSeq s β l) s ⊆ ⋃ i, I i := by
  have hrem := isRemovingSeq_geometricRemovingSeq hβ0 hβ1 hl0 hl1
  rcases eq_or_lt_of_le hl0 with rfl | hl_pos
  · -- Zero-measure case `l = 0`: pick minimal `k` with `β^k ≤ (1/2)^m`
    have hs1 : (1 : ℝ) < s + 1 := by
      have : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
      linarith
    have hβ_lt_one : β < 1 := lt_trans hβ1 (by rw [div_lt_one (by positivity)]; exact hs1)
    have hneglog_pos : 0 < -Real.log β := neg_pos.mpr (Real.log_neg hβ0 hβ_lt_one)
    have hlog_ne : Real.log β ≠ 0 := neg_ne_zero.mp (ne_of_gt hneglog_pos)
    set d₀ : ℝ := Real.log (s + 1 : ℝ) / (-Real.log β)
    have hd₀_pos : 0 < d₀ := div_pos (Real.log_pos hs1) hneglog_pos
    have hex : ∃ k : ℕ, β ^ k ≤ (1 / 2 : ℝ) ^ m := by
      obtain ⟨k, hk⟩ := eventually_atTop.mp ((tendsto_order.mp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hβ0) hβ_lt_one)).2
        ((1 / 2 : ℝ) ^ m) (by positivity))
      exact ⟨k, le_of_lt (hk k le_rfl)⟩
    classical
    let k := Nat.find hex
    have hk_le : β ^ k ≤ (1 / 2 : ℝ) ^ m := Nat.find_spec hex
    have hprev_gt : (1 / 2 : ℝ) ^ m ≤ β ^ (k - 1) := by
      by_cases hk0 : k = 0
      · simp only [hk0, Nat.zero_sub, pow_zero]
        exact pow_le_one₀ (by positivity) (by norm_num)
      · exact le_of_not_ge (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one))
    have hpow_d₀ : (s + 1 : ℝ) * β ^ d₀ = 1 := by
      rw [Real.rpow_def_of_pos hβ0]
      have hmul : Real.log β * d₀ = -Real.log (s + 1 : ℝ) := by
        dsimp [d₀]; field_simp [hlog_ne]
      rw [hmul, Real.exp_neg, Real.exp_log (by positivity), mul_inv_cancel₀ (by positivity)]
    have hcard : (((s + 1) ^ k : ℕ) : ℝ) ≤ (s + 1 : ℝ) * ((2 : ℝ) ^ m) ^ d₀ := by
      have hk_split : ((s + 1 : ℝ) ^ k) ≤ (s + 1 : ℝ) * (s + 1 : ℝ) ^ (k - 1) := by
        cases k with
        | zero => simp
        | succ k' => simp [pow_succ']
      have hrel : (s + 1 : ℝ) ^ (k - 1) * (β ^ (k - 1)) ^ d₀ = 1 := by
        rw [← Real.rpow_natCast β (k - 1), ← Real.rpow_mul (le_of_lt hβ0), mul_comm _ d₀,
          Real.rpow_mul (le_of_lt hβ0), Real.rpow_natCast, ← mul_pow, hpow_d₀, one_pow]
      have hpow_two : ((2 : ℝ) ^ m) ^ d₀ * ((1 / 2 : ℝ) ^ m) ^ d₀ = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity), ← mul_pow]
        norm_num
      have hle_d₀ : ((1 / 2 : ℝ) ^ m) ^ d₀ ≤ (β ^ (k - 1)) ^ d₀ :=
        Real.rpow_le_rpow (by positivity) hprev_gt (le_of_lt hd₀_pos)
      have hpos_half : 0 < ((1 / 2 : ℝ) ^ m) ^ d₀ := Real.rpow_pos_of_pos (by positivity) d₀
      have hprod_le : (s + 1 : ℝ) ^ (k - 1) * ((1 / 2 : ℝ) ^ m) ^ d₀ ≤
          ((2 : ℝ) ^ m) ^ d₀ * ((1 / 2 : ℝ) ^ m) ^ d₀ := by
        calc (s + 1 : ℝ) ^ (k - 1) * ((1 / 2 : ℝ) ^ m) ^ d₀
            ≤ (s + 1 : ℝ) ^ (k - 1) * (β ^ (k - 1)) ^ d₀ :=
              mul_le_mul_of_nonneg_left hle_d₀ (by positivity)
          _ = ((2 : ℝ) ^ m) ^ d₀ * ((1 / 2 : ℝ) ^ m) ^ d₀ := hrel.trans hpow_two.symm
      have hbound : (s + 1 : ℝ) ^ (k - 1) ≤ ((2 : ℝ) ^ m) ^ d₀ :=
        le_of_mul_le_mul_right hprod_le hpos_half
      push_cast
      nlinarith
    let e : Fin ((s + 1) ^ k) ≃ (Fin k → Fin (s + 1)) :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    refine ⟨(s + 1) ^ k, fun i ↦ cantorInterval (geometricRemovingSeq s β 0) s k (e i),
      ?_, ?_, ?_⟩
    · rw [dimH_geometricUniformCantorSet_zero hs hβ0 hβ1, ENNReal.toReal_ofReal (le_of_lt hd₀_pos)]
      exact hcard
    · intro i
      dsimp only
      rw [cantorInterval_def, Real.ediam_Icc, add_sub_cancel_left,
        cantorStepLen_geometricRemovingSeq_zero s hβ1 k]
      exact ENNReal.ofReal_le_ofReal hk_le
    · intro x hx
      rcases mem_uniformCantorStage_iff.mp (mem_uniformCantorSet_iff.mp hx k) with ⟨w, hw⟩
      refine mem_iUnion.mpr ⟨e.symm w, ?_⟩
      simpa using hw
  · -- Positive-measure case `0 < l < 1`: cover `[0, 1]` by `2^m` dyadic subintervals
    refine ⟨2 ^ m, fun i : Fin (2 ^ m) ↦
      Icc ((i.1 : ℝ) * (1 / 2 : ℝ) ^ m) (((i.1 : ℝ) + 1) * (1 / 2 : ℝ) ^ m), ?_, ?_, ?_⟩
    · rw [dimH_geometricUniformCantorSet_pos hs hβ0 hβ1 hl_pos hl1, ENNReal.toReal_one,
        Real.rpow_one]
      push_cast
      have hs1 : (1 : ℝ) ≤ s + 1 := by
        have : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
        linarith
      nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) m]
    · intro i
      rw [Real.ediam_Icc]
      have hlen : ((i.1 : ℝ) + 1) * (1 / 2 : ℝ) ^ m - (i.1 : ℝ) * (1 / 2 : ℝ) ^ m =
          (1 / 2 : ℝ) ^ m := by ring
      rw [hlen]
    · intro x hx
      have hx01 : x ∈ Icc (0 : ℝ) 1 := by
        rcases mem_uniformCantorStage_iff.mp (mem_uniformCantorSet_iff.mp hx 0) with ⟨w, hw⟩
        exact cantorInterval_subset_unit hrem hs 0 w hw
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
      let idx : ℕ := min (Nat.floor (x / (1 / 2 : ℝ) ^ m)) (2 ^ m - 1)
      have hidx_lt : idx < 2 ^ m := Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
        (Nat.sub_lt (Nat.two_pow_pos m) zero_lt_one)
      refine mem_iUnion.mpr ⟨⟨idx, hidx_lt⟩, mem_Icc.mpr ⟨?_, ?_⟩⟩
      · have hle_fl : (idx : ℝ) ≤ x / (1 / 2 : ℝ) ^ m := by
          calc (idx : ℝ) ≤ (Nat.floor (x / (1 / 2 : ℝ) ^ m) : ℝ) :=
                Nat.cast_le.mpr (Nat.min_le_left _ _)
            _ ≤ x / (1 / 2 : ℝ) ^ m :=
                Nat.floor_le (div_nonneg hx01.1 (le_of_lt hpos))
        exact (le_div_iff₀ hpos).mp hle_fl
      · by_cases hcap : Nat.floor (x / (1 / 2 : ℝ) ^ m) ≤ 2 ^ m - 1
        · have hidx_eq : idx = Nat.floor (x / (1 / 2 : ℝ) ^ m) := Nat.min_eq_left hcap
          have hlt_fl : x / (1 / 2 : ℝ) ^ m < (idx : ℝ) + 1 := by
            rw [hidx_eq]
            exact Nat.lt_floor_add_one _
          exact le_of_lt ((div_lt_iff₀ hpos).mp hlt_fl)
        · have hidx_eq : idx = 2 ^ m - 1 := Nat.min_eq_right (le_of_not_ge hcap)
          have hcast : ((idx : ℝ) + 1) * (1 / 2 : ℝ) ^ m = 1 := by
            rw [hidx_eq, Nat.cast_sub (Nat.one_le_two_pow)]
            push_cast
            ring_nf
            rw [← mul_pow]
            norm_num
          rw [hcast]
          exact hx01.2

/-- Upper bound in Theorem 2.7(v): for a finite product of geometric Uniform Cantor sets
$C_j = C_{\{\beta_n(s_j,\beta_j,l_j)\}}(s_j, l_j)$ in $\mathbb{R}^n$,
$\dim_H(\prod_{j=1}^n C_j) \le \sum_{j=1}^n \dim_H(C_j)$. -/
theorem dimH_euclideanBox_geometricCantor_le {n : ℕ} (s : Fin n → ℕ) (hs : ∀ j, 1 ≤ s j)
    (β l : Fin n → ℝ) (hβ0 : ∀ j, 0 < β j) (hβ1 : ∀ j, β j < 1 / (s j + 1 : ℝ))
    (hl0 : ∀ j, 0 ≤ l j) (hl1 : ∀ j, l j < 1) :
    dimH {x : EuclideanSpace ℝ (Fin n) |
      ∀ j : Fin n, x j ∈ uniformCantorSet (geometricRemovingSeq (s j) (β j) (l j)) (s j)} ≤
      ∑ j : Fin n, dimH (uniformCantorSet (geometricRemovingSeq (s j) (β j) (l j)) (s j)) := by
  let C : Fin n → Set ℝ := fun j ↦
    uniformCantorSet (geometricRemovingSeq (s j) (β j) (l j)) (s j)
  have hdim_ne_top : ∀ j, dimH (C j) ≠ ⊤ := by
    intro j
    have hle : dimH (C j) ≤ (1 : ℝ≥0∞) := by
      calc dimH (C j) ≤ dimH (univ : Set ℝ) := dimH_mono (subset_univ _)
        _ = (Module.finrank ℝ ℝ : ℝ≥0∞) := Real.dimH_univ_eq_finrank ℝ
        _ = 1 := by simp
    exact (hle.trans_lt ENNReal.one_lt_top).ne
  set d_sum : ℝ := ∑ j : Fin n, (dimH (C j)).toReal
  have hd_sum_eq : (∑ j : Fin n, dimH (C j)) = ENNReal.ofReal d_sum := by
    dsimp [d_sum]
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (ENNReal.ofReal_toReal (hdim_ne_top j)).symm
  rw [hd_sum_eq]
  have hcov_all : ∀ m : ℕ, ∃ (N : Fin n → ℕ) (I : ∀ j : Fin n, Fin (N j) → Set ℝ),
      (∀ j, (N j : ℝ) ≤ (s j + 1 : ℝ) * ((2 : ℝ) ^ m) ^ (dimH (C j)).toReal) ∧
      (∀ j i, Metric.ediam (I j i) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m)) ∧
      (∀ j, C j ⊆ ⋃ i, I j i) := by
    intro m
    choose N I hN hdiam hsub using fun j ↦
      exists_dyadic_cover_geometricCantor (hs j) (hβ0 j) (hβ1 j) (hl0 j) (hl1 j) m
    exact ⟨N, I, hN, hdiam, hsub⟩
  choose N I hN_le hI_diam hI_sub using hcov_all
  set scale : ℝ := Real.sqrt (n : ℝ) + 1
  have hscale_pos : 0 < scale := by positivity
  set M_const : ℝ := (∏ j : Fin n, (s j + 1 : ℝ)) * scale ^ d_sum
  have hM_pos : 0 < M_const := mul_pos
    (Finset.prod_pos fun j _ ↦ by positivity) (Real.rpow_pos_of_pos hscale_pos d_sum)
  have hbox_diam : ∀ (m : ℕ) (α : ∀ j : Fin n, Fin (N m j)),
      Metric.ediam {x : EuclideanSpace ℝ (Fin n) | ∀ j, x j ∈ I m j (α j)} ≤
        ENNReal.ofReal (scale * (1 / 2 : ℝ) ^ m) := by
    intro m α
    refine Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦ ?_
    have hcoord : ∀ j : Fin n, ‖(x - y) j‖ ≤ (1 / 2 : ℝ) ^ m := by
      intro j
      rw [PiLp.sub_apply, Real.norm_eq_abs, ← Real.dist_eq]
      have hne_top : Metric.ediam (I m j (α j)) ≠ ⊤ :=
        ((hI_diam m j (α j)).trans_lt ENNReal.ofReal_lt_top).ne
      have hedist : edist (x j) (y j) ≤ ENNReal.ofReal (Metric.ediam (I m j (α j))).toReal :=
        (Metric.ediam_le_iff.mp (ENNReal.ofReal_toReal hne_top).ge) (x j) (hx j) (y j) (hy j)
      calc dist (x j) (y j) ≤ (Metric.ediam (I m j (α j))).toReal := by
            rw [dist_edist]
            exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hedist).trans_eq
              (ENNReal.toReal_ofReal ENNReal.toReal_nonneg)
        _ ≤ (1 / 2 : ℝ) ^ m :=
            ENNReal.toReal_le_of_le_ofReal (by positivity) (hI_diam m j (α j))
    have hnorm : ‖x - y‖ ≤ scale * (1 / 2 : ℝ) ^ m := by
      have hsq : ∑ j : Fin n, ‖(x - y) j‖ ^ 2 ≤ (n : ℝ) * ((1 / 2 : ℝ) ^ m) ^ 2 := by
        calc ∑ j : Fin n, ‖(x - y) j‖ ^ 2
            ≤ ∑ _ : Fin n, ((1 / 2 : ℝ) ^ m) ^ 2 :=
              Finset.sum_le_sum fun j _ ↦
                sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _),
                  abs_of_nonneg (by positivity)]; exact hcoord j)
          _ = (n : ℝ) * ((1 / 2 : ℝ) ^ m) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
      calc ‖x - y‖ = Real.sqrt (∑ j : Fin n, ‖(x - y) j‖ ^ 2) := EuclideanSpace.norm_eq (x - y)
        _ ≤ Real.sqrt ((n : ℝ) * ((1 / 2 : ℝ) ^ m) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (n : ℝ) * (1 / 2 : ℝ) ^ m := by
            rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (by positivity)]
        _ ≤ scale * (1 / 2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right (by dsimp [scale]; linarith) (by positivity)
    rwa [dist_eq_norm]
  refine Dynamics.dimH_le_of_forall_ediam_le_tsum
    (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    (r := fun m : ℕ ↦ ENNReal.ofReal (scale * (1 / 2 : ℝ) ^ m))
    (hr := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul scale)).trans
      (by simp [mul_zero]))
    (t := fun m (α : ∀ j : Fin n, Fin (N m j)) ↦
      {x : EuclideanSpace ℝ (Fin n) | ∀ j, x j ∈ I m j (α j)})
    (M := ENNReal.ofReal M_const) ENNReal.ofReal_ne_top
    (ht := fun m α ↦ hbox_diam m α)
    (hcov := fun m x hx ↦ by
      have hex : ∀ j : Fin n, ∃ i : Fin (N m j), x j ∈ I m j i :=
        fun j ↦ mem_iUnion.mp (hI_sub m j (hx j))
      choose α hα using hex
      exact mem_iUnion.mpr ⟨α, hα⟩)
    (hsum := fun m ↦ by
      calc ∑' α : ∀ j : Fin n, Fin (N m j),
            Metric.ediam {x : EuclideanSpace ℝ (Fin n) | ∀ j, x j ∈ I m j (α j)} ^ d_sum
          ≤ ∑' _ : ∀ j : Fin n, Fin (N m j),
            ENNReal.ofReal (scale * (1 / 2 : ℝ) ^ m) ^ d_sum :=
            tsum_le_tsum fun α ↦
              ENNReal.rpow_le_rpow (hbox_diam m α)
                (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
        _ = ENNReal.ofReal ((∏ j : Fin n, (N m j : ℝ)) * (scale * (1 / 2 : ℝ) ^ m) ^ d_sum) := by
            rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, Nat.cast_prod,
              ENNReal.ofReal_rpow_of_pos (mul_pos hscale_pos (by positivity)),
              ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
            simp only [Fintype.card_fin]
        _ ≤ ENNReal.ofReal M_const := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hprod_le : (∏ j : Fin n, (N m j : ℝ)) ≤
                (∏ j : Fin n, (s j + 1 : ℝ)) * ((2 : ℝ) ^ m) ^ d_sum := by
              have hfin : ∀ S : Finset (Fin n),
                  (∏ j ∈ S, (N m j : ℝ)) ≤
                    ∏ j ∈ S, ((s j + 1 : ℝ) * ((2 : ℝ) ^ m) ^ (dimH (C j)).toReal) := by
                intro S
                induction S using Finset.induction_on with
                | empty => simp
                | @insert a S ha ih =>
                  rw [Finset.prod_insert ha, Finset.prod_insert ha]
                  exact mul_le_mul (hN_le m a) ih
                    (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
              calc (∏ j : Fin n, (N m j : ℝ))
                  ≤ ∏ j : Fin n, ((s j + 1 : ℝ) * ((2 : ℝ) ^ m) ^ (dimH (C j)).toReal) :=
                    hfin Finset.univ
                _ = (∏ j : Fin n, (s j + 1 : ℝ)) * ((2 : ℝ) ^ m) ^ d_sum := by
                    rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos (by positivity)]
            calc (∏ j : Fin n, (N m j : ℝ)) * (scale * (1 / 2 : ℝ) ^ m) ^ d_sum
                ≤ ((∏ j : Fin n, (s j + 1 : ℝ)) * ((2 : ℝ) ^ m) ^ d_sum) *
                    (scale * (1 / 2 : ℝ) ^ m) ^ d_sum :=
                  mul_le_mul_of_nonneg_right hprod_le
                    (Real.rpow_nonneg (mul_nonneg (le_of_lt hscale_pos) (by positivity)) d_sum)
              _ = (∏ j : Fin n, (s j + 1 : ℝ)) * scale ^ d_sum *
                    (((2 : ℝ) ^ m) ^ d_sum * ((1 / 2 : ℝ) ^ m) ^ d_sum) := by
                  rw [Real.mul_rpow (le_of_lt hscale_pos) (by positivity)]
                  ring
              _ = M_const := by
                  have hcancel : ((2 : ℝ) ^ m) ^ d_sum * ((1 / 2 : ℝ) ^ m) ^ d_sum = 1 := by
                    rw [← Real.mul_rpow (by positivity) (by positivity), ← mul_pow]
                    norm_num
                  rw [hcancel, mul_one])

/-- Theorem 2.7(v) (`main.tex:173`, geometric Uniform Cantor factors): Hausdorff dimension of a
finite product of geometric Uniform Cantor sets in $\mathbb{R}^n$ equals the sum of the
coordinate Hausdorff dimensions: $\dim_H(\prod_{j=1}^n C_j) = \sum_{j=1}^n \dim_H(C_j)$. -/
theorem dimH_euclideanBox_geometricCantor {n : ℕ} (s : Fin n → ℕ) (hs : ∀ j, 1 ≤ s j)
    (β l : Fin n → ℝ) (hβ0 : ∀ j, 0 < β j) (hβ1 : ∀ j, β j < 1 / (s j + 1 : ℝ))
    (hl0 : ∀ j, 0 ≤ l j) (hl1 : ∀ j, l j < 1) :
    dimH {x : EuclideanSpace ℝ (Fin n) |
      ∀ j : Fin n, x j ∈ uniformCantorSet (geometricRemovingSeq (s j) (β j) (l j)) (s j)} =
      ∑ j : Fin n, dimH (uniformCantorSet (geometricRemovingSeq (s j) (β j) (l j)) (s j)) :=
  le_antisymm
    (dimH_euclideanBox_geometricCantor_le s hs β l hβ0 hβ1 hl0 hl1)
    (sum_le_dimH_euclideanBox_geometricCantor s hs β l hβ0 hβ1 hl0 hl1)

/-- Counterexample showing why literal Theorem 2.7(v) (`main.tex:173`) fails without extra
hypotheses: choosing $C_0$ to be the middle-third Uniform Cantor set ($s = 1$, $\beta = 1/3$,
$l = 0$) and $C_1 = \emptyset$ gives $\dim_H(C_0 \times C_1) = 0 \ne \frac{\log 2}{\log 3} =
\dim_H(C_0) + \dim_H(C_1)$. -/
theorem not_theorem_2_7_v_unrestricted :
    ∃ C : Fin 2 → Set ℝ,
      IsRemovingSeq (geometricRemovingSeq 1 (1 / 3 : ℝ) 0) 0 ∧
      C 0 = uniformCantorSet (geometricRemovingSeq 1 (1 / 3 : ℝ) 0) 1 ∧
      dimH {x : EuclideanSpace ℝ (Fin 2) | ∀ j, x j ∈ C j} ≠ ∑ j : Fin 2, dimH (C j) := by
  let C₀ : Set ℝ := uniformCantorSet (geometricRemovingSeq 1 (1 / 3 : ℝ) 0) 1
  have his : IsRemovingSeq (geometricRemovingSeq 1 (1 / 3 : ℝ) 0) 0 :=
    isRemovingSeq_geometricRemovingSeq (by norm_num) (by norm_num) le_rfl zero_lt_one
  refine ⟨![C₀, ∅], his, rfl, ?_⟩
  have hbox_empty :
      {x : EuclideanSpace ℝ (Fin 2) | ∀ j : Fin 2, x j ∈ ![C₀, ∅] j} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
    exact ⟨1, by simp⟩
  rw [hbox_empty, dimH_empty, Fin.sum_univ_two]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [dimH_empty, add_zero,
    dimH_geometricUniformCantorSet_zero (s := 1) le_rfl (by norm_num) (by norm_num)]
  have hpos : 0 < Real.log (((1 : ℕ) : ℝ) + 1) / (-Real.log (1 / 3 : ℝ)) := by
    apply div_pos (Real.log_pos (by norm_num))
    have : Real.log (1 / 3 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    linarith
  exact (ENNReal.ofReal_pos.mpr hpos).ne

end Papers.arxiv_2007_07991
