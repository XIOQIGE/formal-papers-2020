module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Victoria Hernández-Mederos,
Dimas Martínez-Morera, Jorge Estrada-Sarlabous, Valia Guerra-Ones,
"Farthest sampling segmentation of triangulated surfaces",
arXiv:2012.00478 (v1), https://arxiv.org/abs/2012.00478v1.
Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Topology.MetricSpace.JaccardMetric
public import Papers.arxiv_2012_00478.FarthestSampling

/-!
# Initial-Face Stability, Row Normalization, and Evaluation Metrics (`arXiv:2012.00478v1`)

This module formalizes initial-face stability of farthest-point sampling (Lemma 2, including the
counterexample to the unmatched same-index inequality and the repaired matched-landmark $L^\infty$
and full-sample $L^2$ stability theorems), $\ell_2$ row normalization onto $\mathbb{S}^{k-1}$,
the distance evaluation count $\frac{1}{2} k(2n - k - 1)$, cosine distance on $\mathbb{S}^{k-1}$,
and the Rand and Jaccard segmentation similarity indexes and distances from Victoria
Hernández-Mederos, Dimas Martínez-Morera, Jorge Estrada-Sarlabous, and Valia Guerra-Ones,
*"Farthest sampling segmentation of triangulated surfaces"* (`arXiv:2012.00478v1`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Initial-face stability (Section 4.2, Lemma 2)**:
   `tildeBeta` ($\widetilde{\beta}_k = \max\{\beta_k, \overline{\beta}_k\}$), the concrete
   counterexample `exists_same_index_fpSample_gt_tildeBeta_tetrahedron` on `tetrahedronSurface`
   refuting the unmatched same-index step $|d_{i, j_r} - d_{i, \overline{j}_r}| \le
   \widetilde{\beta}_k$, the repaired matched-landmark bounds (`exists_landmark_dist_le_tildeBeta`,
   `abs_dist_sub_le_tildeBeta`), uniform $L^\infty$ stability
   (`abs_sup_abs_dist_sub_le_two_mul_tildeBeta`, `abs_sup_abs_sampledAffinityMatrix_sub_le`), and
   exact Euclidean ($L^2$) row-difference equality at $k = |F|$ (`sampledSigma_eq_at_card`,
   `norm_fssAffinityMatrix_row_sub_eq_at_card`, `lemma2_initial_face_stability`).
2. **Row normalization onto $\mathbb{S}^{k-1}$ and complexity (Section 4.3)**:
   `normalizeRow` with unit-norm proof for nonzero rows (`norm_normalizeRow_eq_one`) and for
   positive-sample `fssAffinityMatrix` rows (`norm_normalizeRow_fssAffinityMatrix_row_eq_one`),
   and the exact distance evaluation count $\sum_{l=1}^k (n - l) = \frac{1}{2}k(2n - k - 1)$
   (`two_mul_sum_sub_eq`, `sum_dist_evals_eq`).
3. **Cosine distance on $\mathbb{S}^{k-1}$ (Section 5.2)**:
   `cosineDist` ($1 - \langle u, v \rangle / (\|u\|\|v\|)$), symmetry, unit-sphere range $[0, 2]$,
   and equality characterization `cosineDist u v = 0 ↔ u = v` (`cosineDist_eq_zero_iff_of_unit`).
4. **Rand and Jaccard segmentation metrics (Section 5.3)**:
   `sameClusterPairs`, `randIndex`, `randDist`, `jaccardIndex`, and `jaccardDist` bridged directly
   to `PaperLib.Topology.MetricSpace.JaccardMetric` (`Finset.jaccardSimilarity`,
   `Finset.jaccardDist`), with $[0, 1]$ bounds, symmetry, reflexivity, partition-equality
   characterizations, metric triangle inequalities (`randDist_triangle`, `jaccardDist_triangle`),
   and a concrete non-degenerate 4-face witness (`exists_segmentation_metrics_witness_fin_four`).

## Main declarations

* `Papers.arxiv_2012_00478.tildeBeta`,
  `Papers.arxiv_2012_00478.exists_same_index_fpSample_gt_tildeBeta_tetrahedron`,
  `Papers.arxiv_2012_00478.exists_landmark_dist_le_tildeBeta`,
  `Papers.arxiv_2012_00478.abs_dist_sub_le_tildeBeta`,
  `Papers.arxiv_2012_00478.abs_sup_abs_dist_sub_le_two_mul_tildeBeta`,
  `Papers.arxiv_2012_00478.abs_sup_abs_sampledAffinityMatrix_sub_le`,
  `Papers.arxiv_2012_00478.sampledSigma_eq_at_card`,
  `Papers.arxiv_2012_00478.norm_fssAffinityMatrix_row_sub_eq_at_card`,
  `Papers.arxiv_2012_00478.lemma2_initial_face_stability`.
* `Papers.arxiv_2012_00478.normalizeRow`,
  `Papers.arxiv_2012_00478.norm_normalizeRow_eq_one`,
  `Papers.arxiv_2012_00478.norm_normalizeRow_fssAffinityMatrix_row_eq_one`,
  `Papers.arxiv_2012_00478.two_mul_sum_sub_eq`,
  `Papers.arxiv_2012_00478.sum_dist_evals_eq`.
* `Papers.arxiv_2012_00478.cosineDist`,
  `Papers.arxiv_2012_00478.cosineDist_self_of_ne_zero`,
  `Papers.arxiv_2012_00478.cosineDist_comm`,
  `Papers.arxiv_2012_00478.cosineDist_nonneg_of_unit`,
  `Papers.arxiv_2012_00478.cosineDist_le_two_of_unit`,
  `Papers.arxiv_2012_00478.cosineDist_eq_zero_iff_of_unit`.
* `Papers.arxiv_2012_00478.sameClusterPairs`,
  `Papers.arxiv_2012_00478.randIndex`, `Papers.arxiv_2012_00478.randDist`,
  `Papers.arxiv_2012_00478.jaccardIndex`, `Papers.arxiv_2012_00478.jaccardDist`,
  `Papers.arxiv_2012_00478.randIndex_eq_one_iff_jaccardIndex_eq_one`,
  `Papers.arxiv_2012_00478.randDist_triangle`, `Papers.arxiv_2012_00478.jaccardDist_triangle`,
  `Papers.arxiv_2012_00478.exists_segmentation_metrics_witness_fin_four`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.00478v1`):
* Section 4.2 (Lemma 2, lines 522–538): `tildeBeta`,
  `exists_same_index_fpSample_gt_tildeBeta_tetrahedron`, `exists_landmark_dist_le_tildeBeta`,
  `abs_dist_sub_le_tildeBeta`, `abs_sup_abs_dist_sub_le_two_mul_tildeBeta`,
  `abs_sup_abs_sampledAffinityMatrix_sub_le`, `sampledSigma_eq_at_card`,
  `norm_fssAffinityMatrix_row_sub_eq_at_card`, `lemma2_initial_face_stability`.
* Section 4.3 (lines 564–586): `normalizeRow`, `norm_normalizeRow_eq_one`,
  `norm_normalizeRow_fssAffinityMatrix_row_eq_one`, `two_mul_sum_sub_eq`, `sum_dist_evals_eq`.
* Section 5.2 (lines 689–690): `cosineDist` and its unit-sphere properties.
* Section 5.3 (lines 764–772): `sameClusterPairs`, `randIndex`, `randDist`, `jaccardIndex`,
  `jaccardDist`, metric properties, and `exists_segmentation_metrics_witness_fin_four`.

## Formalization Notes

See `Papers/arxiv_2012_00478/README.md` (`## Formalization Notes`) for the Case 1 note on the
unmatched same-index step in the proof of Lemma 2 (`main.tex`, lines 528–535), refuted by
`exists_same_index_fpSample_gt_tildeBeta_tetrahedron` on `tetrahedronSurface` and repaired via
matched-landmark $L^\infty$ stability and full-sample $L^2$ equality.
-/

public section

namespace Papers.arxiv_2012_00478

open Matrix
open scoped InnerProductSpace

/-! ### 1. Section 4.2 Lemma 2: Initial-Face Stability and Case 1 Counterexample -/

section Lemma2InitialFaceStability

variable {F : Type*}

/-- Joint max-min radius $\widetilde{\beta}_k = \max\{\beta_k, \overline{\beta}_k\}$ for two
farthest-point samples `j₁` and `j₂` of sample size `k` ($k \ge 1$). -/
@[expose] def tildeBeta [Fintype F] [Nonempty F] (D : Matrix F F ℝ) (j₁ j₂ : ℕ → F) (k : ℕ)
    [NeZero k] : ℝ :=
  max (fpBeta D j₁ k) (fpBeta D j₂ k)

/-- Definitional equation for `tildeBeta`. -/
theorem tildeBeta_def [Fintype F] [Nonempty F] (D : Matrix F F ℝ) (j₁ j₂ : ℕ → F) :
    (fun (k : ℕ) [NeZero k] ↦ tildeBeta D j₁ j₂ k) =
      fun k [NeZero k] ↦ max (fpBeta D j₁ k) (fpBeta D j₂ k) := by
  rfl

/-- Evaluation of `tildeBeta`. -/
@[simp, grind =]
theorem tildeBeta_apply [Fintype F] [Nonempty F] (D : Matrix F F ℝ) (j₁ j₂ : ℕ → F)
    (k : ℕ) [NeZero k] :
    tildeBeta D j₁ j₂ k = max (fpBeta D j₁ k) (fpBeta D j₂ k) := by
  rfl

/-- Nonnegativity of `tildeBeta` whenever all entries of `D` are nonnegative. -/
theorem tildeBeta_nonneg [Fintype F] [Nonempty F] {D : Matrix F F ℝ}
    (hnonneg : ∀ i m, 0 ≤ D i m) (j₁ j₂ : ℕ → F) (k : ℕ) [NeZero k] :
    0 ≤ tildeBeta D j₁ j₂ k := by
  rw [tildeBeta_apply]
  exact le_max_of_le_left (fpBeta_nonneg hnonneg j₁ k)

/-- Symmetry of `tildeBeta` in the two landmark sequences `j₁` and `j₂`. -/
theorem tildeBeta_comm [Fintype F] [Nonempty F] (D : Matrix F F ℝ) (j₁ j₂ : ℕ → F)
    (k : ℕ) [NeZero k] :
    tildeBeta D j₁ j₂ k = tildeBeta D j₂ j₁ k := by
  rw [tildeBeta_apply, tildeBeta_apply, max_comm]

/-- Vanishing of `tildeBeta` at full sample size $k = |F|$ for two greedy farthest-point
samples on a nonnegative distance matrix with zero diagonal. -/
theorem tildeBeta_card_eq_zero [Fintype F] [Nonempty F] {D : Matrix F F ℝ}
    {j₁ j₂ : ℕ → F} (hj₁ : IsFPSample D j₁) (hj₂ : IsFPSample D j₂)
    (hdiag : ∀ i, D i i = 0) (hnonneg : ∀ i m, 0 ≤ D i m) :
    tildeBeta D j₁ j₂ (Fintype.card F) = 0 := by
  rw [tildeBeta_apply, hj₁.fpBeta_card_eq_zero hdiag hnonneg,
    hj₂.fpBeta_card_eq_zero hdiag hnonneg, max_self]

/-- **Case 1 counterexample on `tetrahedronSurface`**: for the angular dual-graph
shortest-path distance matrix $D$ on `Fin 4` (which equals `0` on the diagonal and `4 / 3` off the
diagonal), the greedy farthest-point samples `j₁ := greedyFPSample D 0` and
`j₂ := greedyFPSample D 1` satisfy $j_1(0) \ne j_2(0)$ and $\widetilde{\beta}_4 = 0$, yet at
index $r = 0$ and face $i = 0$ one has $|D_{0, j_1(0)} - D_{0, j_2(0)}| = 4 / 3 >
\widetilde{\beta}_4$, refuting the unmatched same-index inequality in the proof of Lemma 2
(`main.tex`, lines 528–535). -/
theorem exists_same_index_fpSample_gt_tildeBeta_tetrahedron :
    let D := dualDistMatrix tetrahedronSurface.dualGraph
      (regDualWeight (angularFaceDist 1 tetrahedronSurface.normal) (1 / 10))
    ∃ j₁ j₂ : ℕ → Fin 4,
      j₁ 0 ≠ j₂ 0 ∧
      IsFPSample D j₁ ∧
      IsFPSample D j₂ ∧
      tildeBeta D j₁ j₂ 4 = 0 ∧
      |D 0 (j₁ 0) - D 0 (j₂ 0)| = 4 / 3 ∧
      tildeBeta D j₁ j₂ 4 < |D 0 (j₁ 0) - D 0 (j₂ 0)| := by
  intro D
  let j₁ : ℕ → Fin 4 := greedyFPSample D 0
  let j₂ : ℕ → Fin 4 := greedyFPSample D 1
  have hdiag : ∀ i : Fin 4, D i i = 0 := fun i ↦ by
    dsimp only [D]
    rw [tetrahedronSurface_angular_dualDistMatrix_eq]
    simp
  have hnonneg : ∀ i m : Fin 4, 0 ≤ D i m := fun i m ↦ by
    dsimp only [D]
    rw [tetrahedronSurface_angular_dualDistMatrix_eq]
    split_ifs <;> norm_num
  have hj₁ : IsFPSample D j₁ := isFPSample_greedyFPSample D 0
  have hj₂ : IsFPSample D j₂ := isFPSample_greedyFPSample D 1
  have hne0 : j₁ 0 ≠ j₂ 0 := by
    simp only [j₁, j₂, greedyFPSample_zero]
    decide
  have htilde : tildeBeta D j₁ j₂ 4 = 0 :=
    tildeBeta_card_eq_zero hj₁ hj₂ hdiag hnonneg
  have habs : |D 0 (j₁ 0) - D 0 (j₂ 0)| = 4 / 3 := by
    dsimp only [j₁, j₂, D]
    rw [greedyFPSample_zero, greedyFPSample_zero,
      tetrahedronSurface_angular_dualDistMatrix_eq,
      tetrahedronSurface_angular_dualDistMatrix_eq]
    norm_num
  refine ⟨j₁, j₂, hne0, hj₁, hj₂, htilde, habs, ?_⟩
  linarith

/-- **Matched-landmark proximity**: for any $k \ge 1$ and any landmark `r : Fin k` of `j₁`,
there exists a matched landmark `r' : Fin k` of `j₂` within distance `tildeBeta D j₁ j₂ k`. -/
theorem exists_landmark_dist_le_tildeBeta [Fintype F] [Nonempty F] (D : Matrix F F ℝ)
    (j₁ j₂ : ℕ → F) (k : ℕ) [NeZero k] (r : Fin k) :
    ∃ r' : Fin k, D (j₁ r) (j₂ r') ≤ tildeBeta D j₁ j₂ k := by
  obtain ⟨r', hr'⟩ := exists_landmark_dist_le_fpBeta D j₂ k (j₁ r)
  rw [tildeBeta_apply]
  exact ⟨r', le_trans hr' (le_max_right _ _)⟩

/-- **Matched-landmark distance stability**: for any $k \ge 1$, any faces `i, l : F`, and any
landmark `r : Fin k` of `j₁`, there exists a matched landmark `r' : Fin k` of `j₂` such that
$|D_{i, j_1(r)} - D_{i, j_2(r')}| \le \widetilde{\beta}_k$,
$|D_{l, j_1(r)} - D_{l, j_2(r')}| \le \widetilde{\beta}_k$, and
$\big||D_{i, j_1(r)} - D_{l, j_1(r)}| - |D_{i, j_2(r')} - D_{l, j_2(r')}|\big| \le
2\widetilde{\beta}_k$. -/
theorem abs_dist_sub_le_tildeBeta [Fintype F] [Nonempty F] {D : Matrix F F ℝ}
    (hsymm : D.IsSymm) (htri : ∀ a b c, D a c ≤ D a b + D b c)
    (j₁ j₂ : ℕ → F) (k : ℕ) [NeZero k] (i l : F) (r : Fin k) :
    ∃ r' : Fin k,
      |D i (j₁ r) - D i (j₂ r')| ≤ tildeBeta D j₁ j₂ k ∧
      |D l (j₁ r) - D l (j₂ r')| ≤ tildeBeta D j₁ j₂ k ∧
      abs (|D i (j₁ r) - D l (j₁ r)| - |D i (j₂ r') - D l (j₂ r')|) ≤
        2 * tildeBeta D j₁ j₂ k := by
  obtain ⟨r', hr'⟩ := exists_landmark_dist_le_tildeBeta D j₁ j₂ k r
  have hi : |D i (j₁ r) - D i (j₂ r')| ≤ tildeBeta D j₁ j₂ k := by
    rw [← hsymm.apply i (j₁ r), ← hsymm.apply i (j₂ r')]
    exact le_trans (abs_dist_sub_le hsymm htri (j₁ r) (j₂ r') i) hr'
  have hl : |D l (j₁ r) - D l (j₂ r')| ≤ tildeBeta D j₁ j₂ k := by
    rw [← hsymm.apply l (j₁ r), ← hsymm.apply l (j₂ r')]
    exact le_trans (abs_dist_sub_le hsymm htri (j₁ r) (j₂ r') l) hr'
  have hdiff : abs (|D i (j₁ r) - D l (j₁ r)| - |D i (j₂ r') - D l (j₂ r')|) ≤
      2 * tildeBeta D j₁ j₂ k := by
    have h1 := abs_abs_sub_abs_le_abs_sub (D i (j₁ r) - D l (j₁ r)) (D i (j₂ r') - D l (j₂ r'))
    have h2 : |(D i (j₁ r) - D l (j₁ r)) - (D i (j₂ r') - D l (j₂ r'))| ≤
        |D i (j₁ r) - D i (j₂ r')| + |D l (j₁ r) - D l (j₂ r')| := by
      have hid : (D i (j₁ r) - D l (j₁ r)) - (D i (j₂ r') - D l (j₂ r')) =
          (D i (j₁ r) - D i (j₂ r')) - (D l (j₁ r) - D l (j₂ r')) := by ring
      rw [hid]
      exact abs_sub _ _
    linarith
  exact ⟨r', hi, hl, hdiff⟩

private theorem abs_sup'_sub_sup'_le {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f g : α → ℝ) (C : ℝ)
    (hfg : ∀ r ∈ s, ∃ r' ∈ s, f r - g r' ≤ C)
    (hgf : ∀ r' ∈ s, ∃ r ∈ s, g r' - f r ≤ C) :
    |s.sup' hs f - s.sup' hs g| ≤ C := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · refine sub_le_iff_le_add'.mpr (Finset.sup'_le hs f fun r hr ↦ ?_)
    obtain ⟨r', hr', hle⟩ := hfg r hr
    have hsup : g r' ≤ s.sup' hs g := Finset.le_sup' g hr'
    linarith
  · refine sub_le_iff_le_add'.mpr (Finset.sup'_le hs g fun r' hr' ↦ ?_)
    obtain ⟨r, hr, hle⟩ := hgf r' hr'
    have hsup : f r ≤ s.sup' hs f := Finset.le_sup' f hr
    linarith

/-- **Uniform $L^\infty$ distance-difference stability**: for any $k \ge 1$ and any faces
`i, l : F`, the $\ell_\infty$ row-difference norms of $X^k$ and $\overline{X}^k$ differ by at
most $2\widetilde{\beta}_k$. -/
theorem abs_sup_abs_dist_sub_le_two_mul_tildeBeta [Fintype F] [Nonempty F] {D : Matrix F F ℝ}
    (hsymm : D.IsSymm) (htri : ∀ a b c, D a c ≤ D a b + D b c)
    (j₁ j₂ : ℕ → F) (k : ℕ) [NeZero k] (i l : F) :
    |(Finset.univ.sup' Finset.univ_nonempty fun r : Fin k ↦ |D i (j₁ r) - D l (j₁ r)|) -
      (Finset.univ.sup' Finset.univ_nonempty fun r : Fin k ↦ |D i (j₂ r) - D l (j₂ r)|)| ≤
      2 * tildeBeta D j₁ j₂ k := by
  refine abs_sup'_sub_sup'_le Finset.univ Finset.univ_nonempty _ _ (2 * tildeBeta D j₁ j₂ k)
    (fun r _ ↦ ?_) (fun r' _ ↦ ?_)
  · obtain ⟨r', _, _, hdiff⟩ := abs_dist_sub_le_tildeBeta hsymm htri j₁ j₂ k i l r
    exact ⟨r', Finset.mem_univ r', le_trans (le_abs_self _) hdiff⟩
  · obtain ⟨r, _, _, hdiff⟩ := abs_dist_sub_le_tildeBeta hsymm htri j₂ j₁ k i l r'
    rw [tildeBeta_comm D j₂ j₁ k] at hdiff
    exact ⟨r, Finset.mem_univ r, le_trans (le_abs_self _) hdiff⟩

private theorem abs_exp_neg_sub_exp_neg_le {a b c : ℝ} (t : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) (hab : |a - b| ≤ c) :
    |Real.exp (-a / t) - Real.exp (-b / t)| ≤ 1 - Real.exp (-c / t) := by
  wlog hle : a ≤ b generalizing a b
  · rw [abs_sub_comm] at hab ⊢
    exact this hb ha hab (le_of_not_ge hle)
  have hba : b - a ≤ c := by
    have h1 : -(a - b) ≤ |a - b| := neg_le_abs (a - b)
    linarith
  have hexp_le : Real.exp (-b / t) ≤ Real.exp (-a / t) := by
    refine Real.exp_le_exp.mpr ?_
    exact div_le_div_of_nonneg_right (neg_le_neg hle) ht.le
  rw [abs_of_nonneg (sub_nonneg.mpr hexp_le)]
  have hexp_split : Real.exp (-b / t) = Real.exp (-a / t) * Real.exp (-(b - a) / t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp_split, ← mul_one_sub]
  have ha_le_one : Real.exp (-a / t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) ht.le
  have hc_le : Real.exp (-c / t) ≤ Real.exp (-(b - a) / t) := by
    refine Real.exp_le_exp.mpr ?_
    exact div_le_div_of_nonneg_right (neg_le_neg hba) ht.le
  have h1_sub_nonneg : 0 ≤ 1 - Real.exp (-(b - a) / t) := by
    have : Real.exp (-(b - a) / t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hle)) ht.le
    linarith
  nlinarith

private theorem abs_sampledAffinityMatrix_sub_le_tildeBeta [Fintype F] [Nonempty F]
    {D : Matrix F F ℝ} (hsymm : D.IsSymm) (htri : ∀ a b c, D a c ≤ D a b + D b c)
    (hnonneg : ∀ a b, 0 ≤ D a b) (j₁ j₂ : ℕ → F) (k : ℕ) [NeZero k]
    {σ : ℝ} (hσ : 0 < σ) (i l : F) (r : Fin k) :
    ∃ r' : Fin k,
      abs (|sampledAffinityMatrix D j₁ k σ i r - sampledAffinityMatrix D j₁ k σ l r| -
        |sampledAffinityMatrix D j₂ k σ i r' - sampledAffinityMatrix D j₂ k σ l r'|) ≤
        2 * (1 - Real.exp (-tildeBeta D j₁ j₂ k / (2 * σ ^ 2))) := by
  obtain ⟨r', hi, hl, _⟩ := abs_dist_sub_le_tildeBeta hsymm htri j₁ j₂ k i l r
  have hden : 0 < 2 * σ ^ 2 := by positivity
  have hai : |sampledAffinityMatrix D j₁ k σ i r - sampledAffinityMatrix D j₂ k σ i r'| ≤
      1 - Real.exp (-tildeBeta D j₁ j₂ k / (2 * σ ^ 2)) := by
    rw [sampledAffinityMatrix_apply, sampledAffinityMatrix_apply]
    exact abs_exp_neg_sub_exp_neg_le (2 * σ ^ 2) (hnonneg i (j₁ r)) (hnonneg i (j₂ r')) hden hi
  have hal : |sampledAffinityMatrix D j₁ k σ l r - sampledAffinityMatrix D j₂ k σ l r'| ≤
      1 - Real.exp (-tildeBeta D j₁ j₂ k / (2 * σ ^ 2)) := by
    rw [sampledAffinityMatrix_apply, sampledAffinityMatrix_apply]
    exact abs_exp_neg_sub_exp_neg_le (2 * σ ^ 2) (hnonneg l (j₁ r)) (hnonneg l (j₂ r')) hden hl
  have h1 := abs_abs_sub_abs_le_abs_sub
    (sampledAffinityMatrix D j₁ k σ i r - sampledAffinityMatrix D j₁ k σ l r)
    (sampledAffinityMatrix D j₂ k σ i r' - sampledAffinityMatrix D j₂ k σ l r')
  have h2 : |(sampledAffinityMatrix D j₁ k σ i r - sampledAffinityMatrix D j₁ k σ l r) -
      (sampledAffinityMatrix D j₂ k σ i r' - sampledAffinityMatrix D j₂ k σ l r')| ≤
      |sampledAffinityMatrix D j₁ k σ i r - sampledAffinityMatrix D j₂ k σ i r'| +
      |sampledAffinityMatrix D j₁ k σ l r - sampledAffinityMatrix D j₂ k σ l r'| := by
    have hid : (sampledAffinityMatrix D j₁ k σ i r - sampledAffinityMatrix D j₁ k σ l r) -
        (sampledAffinityMatrix D j₂ k σ i r' - sampledAffinityMatrix D j₂ k σ l r') =
        (sampledAffinityMatrix D j₁ k σ i r - sampledAffinityMatrix D j₂ k σ i r') -
        (sampledAffinityMatrix D j₁ k σ l r - sampledAffinityMatrix D j₂ k σ l r') := by ring
    rw [hid]
    exact abs_sub _ _
  exact ⟨r', by linarith⟩

/-- **Uniform $L^\infty$ affinity-difference stability**: for any $k \ge 1$, scale $\sigma > 0$,
and faces `i, l : F`, the $\ell_\infty$ row-difference norms of `sampledAffinityMatrix D j₁ k σ` and
`sampledAffinityMatrix D j₂ k σ` differ by at most
$2(1 - \exp(-\widetilde{\beta}_k / (2\sigma^2)))$. -/
theorem abs_sup_abs_sampledAffinityMatrix_sub_le [Fintype F] [Nonempty F] {D : Matrix F F ℝ}
    (hsymm : D.IsSymm) (htri : ∀ a b c, D a c ≤ D a b + D b c)
    (hnonneg : ∀ a b, 0 ≤ D a b) (j₁ j₂ : ℕ → F) (k : ℕ) [NeZero k]
    {σ : ℝ} (hσ : 0 < σ) (i l : F) :
    |(Finset.univ.sup' Finset.univ_nonempty fun r : Fin k ↦
        |sampledAffinityMatrix D j₁ k σ i r - sampledAffinityMatrix D j₁ k σ l r|) -
      (Finset.univ.sup' Finset.univ_nonempty fun r : Fin k ↦
        |sampledAffinityMatrix D j₂ k σ i r - sampledAffinityMatrix D j₂ k σ l r|)| ≤
      2 * (1 - Real.exp (-tildeBeta D j₁ j₂ k / (2 * σ ^ 2))) := by
  refine abs_sup'_sub_sup'_le Finset.univ Finset.univ_nonempty _ _
    (2 * (1 - Real.exp (-tildeBeta D j₁ j₂ k / (2 * σ ^ 2))))
    (fun r _ ↦ ?_) (fun r' _ ↦ ?_)
  · obtain ⟨r', hdiff⟩ :=
      abs_sampledAffinityMatrix_sub_le_tildeBeta hsymm htri hnonneg j₁ j₂ k hσ i l r
    exact ⟨r', Finset.mem_univ r', le_trans (le_abs_self _) hdiff⟩
  · obtain ⟨r, hdiff⟩ :=
      abs_sampledAffinityMatrix_sub_le_tildeBeta hsymm htri hnonneg j₂ j₁ k hσ i l r'
    rw [tildeBeta_comm D j₂ j₁ k] at hdiff
    exact ⟨r, Finset.mem_univ r, le_trans (le_abs_self _) hdiff⟩

/-- **Exact empirical-scale equality at full sample size $k = |F|$**: for any two greedy
farthest-point samples `j₁` and `j₂` on a finite metric face set, their empirical Gaussian scales
`sampledSigma D j₁ (Fintype.card F)` and `sampledSigma D j₂ (Fintype.card F)` coincide. -/
theorem sampledSigma_eq_at_card [Fintype F] [Nonempty F] {D : Matrix F F ℝ}
    {j₁ j₂ : ℕ → F} (hj₁ : IsFPSample D j₁) (hj₂ : IsFPSample D j₂)
    (hdiag : ∀ i, D i i = 0) (hpos : ∀ i m, i ≠ m → 0 < D i m) :
    sampledSigma D j₁ (Fintype.card F) = sampledSigma D j₂ (Fintype.card F) := by
  rw [sampledSigma_apply, sampledSigma_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : ∑ r : Fin (Fintype.card F), D i (j₁ r) = ∑ m : F, D i m :=
    Fintype.sum_bijective (fun r : Fin (Fintype.card F) ↦ j₁ r)
      (hj₁.bijective_at_card hdiag hpos) _ _ fun _ ↦ rfl
  have h2 : ∑ r : Fin (Fintype.card F), D i (j₂ r) = ∑ m : F, D i m :=
    Fintype.sum_bijective (fun r : Fin (Fintype.card F) ↦ j₂ r)
      (hj₂.bijective_at_card hdiag hpos) _ _ fun _ ↦ rfl
  exact h1.trans h2.symm

/-- **Exact Euclidean ($L^2$) row-difference equality at full sample size $k = |F|$ (fixed scale)**:
for any two greedy farthest-point samples `j₁` and `j₂`, the $\ell_2$ row differences in
`sampledAffinityMatrix` at $k = |F|$ are identical. -/
theorem norm_sampledAffinityMatrix_row_sub_eq_at_card [Fintype F] [Nonempty F]
    {D : Matrix F F ℝ} {j₁ j₂ : ℕ → F} (hj₁ : IsFPSample D j₁) (hj₂ : IsFPSample D j₂)
    (hdiag : ∀ i, D i i = 0) (hpos : ∀ i m, i ≠ m → 0 < D i m) (σ : ℝ) (i l : F) :
    ‖WithLp.toLp 2 (sampledAffinityMatrix D j₁ (Fintype.card F) σ l) -
        WithLp.toLp 2 (sampledAffinityMatrix D j₁ (Fintype.card F) σ i)‖ -
      ‖WithLp.toLp 2 (sampledAffinityMatrix D j₂ (Fintype.card F) σ l) -
        WithLp.toLp 2 (sampledAffinityMatrix D j₂ (Fintype.card F) σ i)‖ = 0 := by
  rw [sub_eq_zero, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  let f : F → ℝ := fun m ↦
    |Real.exp (-D l m / (2 * σ ^ 2)) - Real.exp (-D i m / (2 * σ ^ 2))| ^ 2
  have h1 : ∑ r : Fin (Fintype.card F),
      ‖(WithLp.toLp 2 (sampledAffinityMatrix D j₁ (Fintype.card F) σ l) -
          WithLp.toLp 2 (sampledAffinityMatrix D j₁ (Fintype.card F) σ i)) r‖ ^ 2 =
      ∑ m : F, f m := by
    refine Fintype.sum_bijective (fun r : Fin (Fintype.card F) ↦ j₁ r)
      (hj₁.bijective_at_card hdiag hpos) _ f fun r ↦ ?_
    simp [f, PiLp.sub_apply, Real.norm_eq_abs, sampledAffinityMatrix_apply]
  have h2 : ∑ r : Fin (Fintype.card F),
      ‖(WithLp.toLp 2 (sampledAffinityMatrix D j₂ (Fintype.card F) σ l) -
          WithLp.toLp 2 (sampledAffinityMatrix D j₂ (Fintype.card F) σ i)) r‖ ^ 2 =
      ∑ m : F, f m := by
    refine Fintype.sum_bijective (fun r : Fin (Fintype.card F) ↦ j₂ r)
      (hj₂.bijective_at_card hdiag hpos) _ f fun r ↦ ?_
    simp [f, PiLp.sub_apply, Real.norm_eq_abs, sampledAffinityMatrix_apply]
  exact h1.trans h2.symm

/-- **Exact Euclidean ($L^2$) row-difference equality at full sample size $k = |F|$ (empirical
scale)**: for any two greedy farthest-point samples `j₁` and `j₂`, the $\ell_2$ row differences in
`fssAffinityMatrix` at $k = |F|$ satisfy
$\|W^{|F|}_{l, \cdot} - W^{|F|}_{i, \cdot}\|_2 -
\|\overline{W}^{|F|}_{l, \cdot} - \overline{W}^{|F|}_{i, \cdot}\|_2 = 0$. -/
theorem norm_fssAffinityMatrix_row_sub_eq_at_card [Fintype F] [Nonempty F]
    {D : Matrix F F ℝ} {j₁ j₂ : ℕ → F} (hj₁ : IsFPSample D j₁) (hj₂ : IsFPSample D j₂)
    (hdiag : ∀ i, D i i = 0) (hpos : ∀ i m, i ≠ m → 0 < D i m) (i l : F) :
    ‖WithLp.toLp 2 (fssAffinityMatrix D j₁ (Fintype.card F) l) -
        WithLp.toLp 2 (fssAffinityMatrix D j₁ (Fintype.card F) i)‖ -
      ‖WithLp.toLp 2 (fssAffinityMatrix D j₂ (Fintype.card F) l) -
        WithLp.toLp 2 (fssAffinityMatrix D j₂ (Fintype.card F) i)‖ = 0 := by
  have hσ : sampledSigma D j₁ (Fintype.card F) = sampledSigma D j₂ (Fintype.card F) :=
    sampledSigma_eq_at_card hj₁ hj₂ hdiag hpos
  simp only [fssAffinityMatrix_def, ← hσ]
  exact norm_sampledAffinityMatrix_row_sub_eq_at_card hj₁ hj₂ hdiag hpos
    (sampledSigma D j₁ (Fintype.card F)) i l

/-- **Initial-face stability in $\varepsilon$-threshold form**: for any two greedy farthest-point
samples `j₁` and `j₂` on a finite face set `F` with zero diagonal and positive off-diagonal
distances, and for any faces `i, l : F` and tolerance $\varepsilon > 0$, there exists a threshold
$k^* < |F|$ such that for all sample sizes $k$ with $k^* < k \le |F|$, the Euclidean ($\ell_2$)
row differences of the sampled affinity matrices differ by less than $\varepsilon$. -/
theorem lemma2_initial_face_stability [Fintype F] [Nonempty F]
    {D : Matrix F F ℝ} {j₁ j₂ : ℕ → F} (hj₁ : IsFPSample D j₁) (hj₂ : IsFPSample D j₂)
    (hdiag : ∀ i, D i i = 0) (hpos : ∀ i m, i ≠ m → 0 < D i m) (i l : F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ kStar : ℕ, kStar < Fintype.card F ∧ ∀ k : ℕ, kStar < k → k ≤ Fintype.card F →
      |‖WithLp.toLp 2 (fssAffinityMatrix D j₁ k l) -
          WithLp.toLp 2 (fssAffinityMatrix D j₁ k i)‖ -
        ‖WithLp.toLp 2 (fssAffinityMatrix D j₂ k l) -
          WithLp.toLp 2 (fssAffinityMatrix D j₂ k i)‖| < ε := by
  refine ⟨Fintype.card F - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos, fun k hk1 hk2 ↦ ?_⟩
  have hk : k = Fintype.card F := by omega
  subst hk
  rw [norm_fssAffinityMatrix_row_sub_eq_at_card hj₁ hj₂ hdiag hpos i l, abs_zero]
  exact hε

end Lemma2InitialFaceStability

/-! ### 2. Section 4.3: Row Normalization onto $\mathbb{S}^{k-1}$ and Distance Count -/

section FSSNormalizationAndComplexity

/-- $\ell_2$ row normalization `(‖v‖)⁻¹ • v` mapping nonzero rows of $W^k$ onto the unit
sphere $\mathbb{S}^{k-1} \subset \mathbb{R}^k$. -/
@[expose] noncomputable def normalizeRow {k : Type*} [Fintype k] (v : EuclideanSpace ℝ k) :
    EuclideanSpace ℝ k :=
  (‖v‖)⁻¹ • v

/-- Definitional equation for `normalizeRow`. -/
theorem normalizeRow_def {k : Type*} [Fintype k] :
    (normalizeRow : EuclideanSpace ℝ k → EuclideanSpace ℝ k) = fun v ↦ (‖v‖)⁻¹ • v := by
  rfl

/-- Evaluation of `normalizeRow`. -/
@[simp, grind =]
theorem normalizeRow_apply {k : Type*} [Fintype k] (v : EuclideanSpace ℝ k) :
    normalizeRow v = (‖v‖)⁻¹ • v := by
  rfl

/-- Any nonzero vector `v : EuclideanSpace ℝ k` is mapped by `normalizeRow` to a unit vector
on $\mathbb{S}^{k-1}$. -/
theorem norm_normalizeRow_eq_one {k : Type*} [Fintype k] {v : EuclideanSpace ℝ k}
    (hv : v ≠ 0) : ‖normalizeRow v‖ = 1 := by
  rw [normalizeRow_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- For every sample size `k > 0` and every face `i`, the normalized row of `fssAffinityMatrix`
lies on the unit sphere $\mathbb{S}^{k-1}$ (`‖normalizeRow ...‖ = 1`). -/
theorem norm_normalizeRow_fssAffinityMatrix_row_eq_one {F : Type*} [Fintype F]
    (D : Matrix F F ℝ) (j : ℕ → F) (k : ℕ) (hk : 0 < k) (i : F) :
    ‖normalizeRow (WithLp.toLp 2 (fssAffinityMatrix D j k i))‖ = 1 := by
  refine norm_normalizeRow_eq_one fun hzero ↦ ?_
  let r₀ : Fin k := ⟨0, hk⟩
  have hpos : 0 < fssAffinityMatrix D j k i r₀ := fssAffinityMatrix_pos D j k i r₀
  have hcoord : (WithLp.toLp 2 (fssAffinityMatrix D j k i)) r₀ = 0 := by
    rw [hzero]
    rfl
  exact hpos.ne' hcoord

private theorem two_mul_sum_sub_eq_int (n k : ℕ) (hk : k ≤ n) :
    ((2 * ∑ l ∈ Finset.Icc 1 k, (n - l) : ℕ) : ℤ) =
      (k : ℤ) * (2 * (n : ℤ) - (k : ℤ) - 1) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), mul_add, Nat.cast_add, ih hk_le,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hk]
    push_cast
    ring

/-- **Natural-number distance evaluation identity**: twice the number of pairwise face distance
evaluations required by FSS over $k \le n$ sampling steps equals $k(2n - k - 1)$. -/
theorem two_mul_sum_sub_eq (n k : ℕ) (hk : k ≤ n) :
    2 * ∑ l ∈ Finset.Icc 1 k, (n - l) = k * (2 * n - k - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · have h2n : k + 1 ≤ 2 * n := by omega
    have hsub1 : 1 ≤ 2 * n - k := by omega
    have hint := two_mul_sum_sub_eq_int n k hk
    have hrhs : ((k * (2 * n - k - 1) : ℕ) : ℤ) =
        (k : ℤ) * (2 * (n : ℤ) - (k : ℤ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hsub1, Nat.cast_sub (by omega : k ≤ 2 * n)]
      push_cast
      ring
    exact Int.ofNat.inj (hint.trans hrhs.symm)

/-- **FSS distance evaluation count (`main.tex`, line 583)**: computing $k \le n$ columns of the
sampled matrix requires $\sum_{l=1}^k (n - l) = \frac{1}{2} k(2n - k - 1)$ pairwise distance
evaluations. -/
theorem sum_dist_evals_eq (n k : ℕ) (hk : k ≤ n) :
    (∑ l ∈ Finset.Icc 1 k, (n - l) : ℝ) =
      (1 / 2 : ℝ) * (k : ℝ) * (2 * (n : ℝ) - (k : ℝ) - 1) := by
  have hsum_cast : ((∑ l ∈ Finset.Icc 1 k, (n - l) : ℕ) : ℝ) =
      ∑ l ∈ Finset.Icc 1 k, ((n : ℝ) - (l : ℝ)) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n := le_trans (Finset.mem_Icc.mp hl).2 hk
    rw [Nat.cast_sub hln]
  have hnat : ((2 * ∑ l ∈ Finset.Icc 1 k, (n - l) : ℕ) : ℝ) =
      ((k * (2 * n - k - 1) : ℕ) : ℝ) := by
    exact_mod_cast two_mul_sum_sub_eq n k hk
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · have h2n : k + 1 ≤ 2 * n := by omega
    have hsub1 : 1 ≤ 2 * n - k := by omega
    rw [Nat.cast_mul, Nat.cast_ofNat, hsum_cast, Nat.cast_mul, Nat.cast_sub hsub1,
      Nat.cast_sub (by omega : k ≤ 2 * n)] at hnat
    push_cast at hnat
    linarith

/-- **Full-matrix specialization ($k = n$)**: specializing `sum_dist_evals_eq` (`main.tex`,
line 583) to $k = n$ gives $\frac{1}{2} n(n - 1)$ pairwise distance evaluations, illustrating the
$O(n^2)$ full-matrix comparison (`main.tex`, lines 584, 586). -/
theorem sum_full_dist_evals_eq (n : ℕ) :
    (∑ l ∈ Finset.Icc 1 n, (n - l) : ℝ) = (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) := by
  rw [sum_dist_evals_eq n n le_rfl]
  ring

end FSSNormalizationAndComplexity

/-! ### 3. Section 5.2: Cosine Distance on $\mathbb{S}^{k-1}$ -/

section CosineDistance

/-- Cosine distance $1 - \langle u, v \rangle / (\|u\|\|v\|)$ between two vectors in
$\mathbb{R}^k$ (`main.tex`, lines 689–690). -/
@[expose] noncomputable def cosineDist {k : Type*} [Fintype k] (u v : EuclideanSpace ℝ k) : ℝ :=
  1 - ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)

/-- Definitional equation for `cosineDist`. -/
theorem cosineDist_def {k : Type*} [Fintype k] :
    (cosineDist : EuclideanSpace ℝ k → EuclideanSpace ℝ k → ℝ) =
      fun u v ↦ 1 - ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) := by
  rfl

/-- Evaluation of `cosineDist`. -/
@[simp, grind =]
theorem cosineDist_apply {k : Type*} [Fintype k] (u v : EuclideanSpace ℝ k) :
    cosineDist u v = 1 - ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) := by
  rfl

/-- Every nonzero vector has zero cosine distance to itself. -/
theorem cosineDist_self_of_ne_zero {k : Type*} [Fintype k] {v : EuclideanSpace ℝ k}
    (hv : v ≠ 0) : cosineDist v v = 0 := by
  rw [cosineDist_apply, real_inner_self_eq_norm_sq, sq,
    div_self (mul_self_ne_zero.mpr (norm_ne_zero_iff.mpr hv)), sub_self]

/-- Symmetry of `cosineDist`. -/
theorem cosineDist_comm {k : Type*} [Fintype k] (u v : EuclideanSpace ℝ k) :
    cosineDist u v = cosineDist v u := by
  rw [cosineDist_apply, cosineDist_apply, real_inner_comm, mul_comm ‖u‖ ‖v‖]

/-- Nonnegativity of `cosineDist` on the unit sphere $\mathbb{S}^{k-1}$. -/
theorem cosineDist_nonneg_of_unit {k : Type*} [Fintype k] {u v : EuclideanSpace ℝ k}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : 0 ≤ cosineDist u v := by
  rw [cosineDist_apply, hu, hv, mul_one, div_one, sub_nonneg]
  calc ⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
    _ = 1 := by rw [hu, hv, mul_one]

/-- Upper bound `cosineDist u v ≤ 2` on the unit sphere $\mathbb{S}^{k-1}$. -/
theorem cosineDist_le_two_of_unit {k : Type*} [Fintype k] {u v : EuclideanSpace ℝ k}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : cosineDist u v ≤ 2 := by
  rw [cosineDist_apply, hu, hv, mul_one, div_one]
  have habs : |⟪u, v⟫_ℝ| ≤ 1 := by
    calc |⟪u, v⟫_ℝ| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
      _ = 1 := by rw [hu, hv, mul_one]
  linarith [(abs_le.mp habs).1]

/-- Chordal-distance identity on the unit sphere $\mathbb{S}^{k-1}$:
$\|u - v\|^2 = 2\,\mathrm{cosineDist}(u, v)$. -/
theorem norm_sub_sq_eq_two_mul_cosineDist_of_unit {k : Type*} [Fintype k]
    {u v : EuclideanSpace ℝ k} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u - v‖ ^ 2 = 2 * cosineDist u v := by
  rw [cosineDist_apply, hu, hv, mul_one, div_one, norm_sub_sq_real, hu, hv]
  ring

/-- Definiteness of `cosineDist` on $\mathbb{S}^{k-1}$: for unit vectors `u, v`,
`cosineDist u v = 0 ↔ u = v`. -/
theorem cosineDist_eq_zero_iff_of_unit {k : Type*} [Fintype k] {u v : EuclideanSpace ℝ k}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : cosineDist u v = 0 ↔ u = v := by
  have hsq : 2 * cosineDist u v = ‖u - v‖ ^ 2 :=
    (norm_sub_sq_eq_two_mul_cosineDist_of_unit hu hv).symm
  constructor
  · intro h
    have h0 : ‖u - v‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  · rintro rfl
    have h0 : ‖u - u‖ ^ 2 = 0 := by simp
    linarith

/-- Scale invariance of `cosineDist` under $\ell_2$ row normalization `normalizeRow` for
nonzero vectors. -/
theorem cosineDist_normalizeRow {k : Type*} [Fintype k] {u v : EuclideanSpace ℝ k}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    cosineDist (normalizeRow u) (normalizeRow v) = cosineDist u v := by
  rw [cosineDist_apply, norm_normalizeRow_eq_one hu, norm_normalizeRow_eq_one hv,
    mul_one, div_one, normalizeRow_apply, normalizeRow_apply,
    real_inner_smul_left, real_inner_smul_right, cosineDist_apply]
  ring

end CosineDistance

/-! ### 4. Section 5.3: Rand and Jaccard Segmentation Indexes and Distances -/

section SegmentationMetrics

variable {F C C₁ C₂ C₃ : Type*}

/-- Set of ordered off-diagonal face pairs `(i, j)` (`i ≠ j`) assigned to the same cluster by
segmentation `s : F → C`. -/
@[expose] def sameClusterPairs [Fintype F] [DecidableEq C] (s : F → C) :
    Finset (F × F) :=
  (Finset.univ : Finset F).offDiag.filter fun p ↦ s p.1 = s p.2

/-- Definitional equation for `sameClusterPairs`. -/
theorem sameClusterPairs_def [Fintype F] [DecidableEq C] (s : F → C) :
    sameClusterPairs s = (Finset.univ : Finset F).offDiag.filter fun p ↦ s p.1 = s p.2 := by
  rfl

/-- Membership characterization for `sameClusterPairs`. -/
@[simp, grind =]
theorem mem_sameClusterPairs [Fintype F] [DecidableEq C] (s : F → C)
    (p : F × F) :
    p ∈ sameClusterPairs s ↔ p.1 ≠ p.2 ∧ s p.1 = s p.2 := by
  rw [sameClusterPairs_def, Finset.mem_filter, Finset.mem_offDiag]
  simp

/-- Rand similarity index $RI(s_a, s_b)$ between two face segmentations `sa` and `sb`, defined
as the fraction of ordered off-diagonal face pairs `(i, j)` (`i ≠ j`) on which
`sa i = sa j ↔ sb i = sb j` (returning `1` when `Fintype.card F ≤ 1`). -/
@[expose] noncomputable def randIndex [Fintype F] [DecidableEq C₁]
    [DecidableEq C₂] (sa : F → C₁) (sb : F → C₂) : ℝ :=
  if Fintype.card F ≤ 1 then 1
  else (((Finset.univ : Finset F).offDiag.filter
    fun p ↦ (sa p.1 = sa p.2 ↔ sb p.1 = sb p.2)).card : ℝ) /
    ((Finset.univ : Finset F).offDiag.card : ℝ)

/-- Definitional equation for `randIndex`. -/
theorem randIndex_def [Fintype F] [DecidableEq C₁] [DecidableEq C₂] :
    (randIndex : (F → C₁) → (F → C₂) → ℝ) = fun sa sb ↦
      if Fintype.card F ≤ 1 then 1
      else (((Finset.univ : Finset F).offDiag.filter
        fun p ↦ (sa p.1 = sa p.2 ↔ sb p.1 = sb p.2)).card : ℝ) /
        ((Finset.univ : Finset F).offDiag.card : ℝ) := by
  rfl

/-- Evaluation of `randIndex`. -/
@[grind =]
theorem randIndex_apply [Fintype F] [DecidableEq C₁] [DecidableEq C₂]
    (sa : F → C₁) (sb : F → C₂) :
    randIndex sa sb =
      if Fintype.card F ≤ 1 then 1
      else (((Finset.univ : Finset F).offDiag.filter
        fun p ↦ (sa p.1 = sa p.2 ↔ sb p.1 = sb p.2)).card : ℝ) /
        ((Finset.univ : Finset F).offDiag.card : ℝ) := by
  rfl

/-- Rand distance $d_R(s_a, s_b) := 1 - RI(s_a, s_b)$ (`main.tex`, line 771). -/
@[expose] noncomputable def randDist [Fintype F] [DecidableEq C₁]
    [DecidableEq C₂] (sa : F → C₁) (sb : F → C₂) : ℝ :=
  1 - randIndex sa sb

/-- Definitional equation for `randDist`. -/
theorem randDist_def [Fintype F] [DecidableEq C₁] [DecidableEq C₂] :
    (randDist : (F → C₁) → (F → C₂) → ℝ) = fun sa sb ↦ 1 - randIndex sa sb := by
  rfl

/-- Evaluation of `randDist`. -/
@[grind =]
theorem randDist_apply [Fintype F] [DecidableEq C₁] [DecidableEq C₂]
    (sa : F → C₁) (sb : F → C₂) :
    randDist sa sb = 1 - randIndex sa sb := by
  rfl

/-- Jaccard similarity index $JI(s_a, s_b)$ between two face segmentations `sa` and `sb`,
defined via `Finset.jaccardSimilarity` on `sameClusterPairs`. -/
@[expose] noncomputable def jaccardIndex [Fintype F] [DecidableEq F] [DecidableEq C₁]
  [DecidableEq C₂]
    (sa : F → C₁) (sb : F → C₂) : ℝ :=
  Finset.jaccardSimilarity (sameClusterPairs sa) (sameClusterPairs sb)

/-- Definitional equation for `jaccardIndex`. -/
theorem jaccardIndex_def [Fintype F] [DecidableEq F] [DecidableEq C₁] [DecidableEq C₂] :
    (jaccardIndex : (F → C₁) → (F → C₂) → ℝ) =
      fun sa sb ↦ Finset.jaccardSimilarity (sameClusterPairs sa) (sameClusterPairs sb) := by
  rfl

/-- Evaluation of `jaccardIndex`. -/
@[grind =]
theorem jaccardIndex_apply [Fintype F] [DecidableEq F] [DecidableEq C₁] [DecidableEq C₂]
    (sa : F → C₁) (sb : F → C₂) :
    jaccardIndex sa sb = Finset.jaccardSimilarity (sameClusterPairs sa) (sameClusterPairs sb) := by
  rfl

/-- Bridge identity equating `jaccardIndex` to `Finset.jaccardSimilarity` from
`PaperLib.Topology.MetricSpace.JaccardMetric`. -/
theorem jaccardIndex_eq_finset_jaccardSimilarity
    [Fintype F] [DecidableEq F] [DecidableEq C₁] [DecidableEq C₂]
    (sa : F → C₁) (sb : F → C₂) :
    jaccardIndex sa sb = Finset.jaccardSimilarity (sameClusterPairs sa) (sameClusterPairs sb) := by
  rfl

/-- Jaccard distance $d_J(s_a, s_b) := 1 - JI(s_a, s_b)$, defined via `Finset.jaccardDist` on
`sameClusterPairs`. -/
@[expose] noncomputable def jaccardDist [Fintype F] [DecidableEq F] [DecidableEq C₁]
  [DecidableEq C₂]
    (sa : F → C₁) (sb : F → C₂) : ℝ :=
  Finset.jaccardDist (sameClusterPairs sa) (sameClusterPairs sb)

/-- Definitional equation for `jaccardDist`. -/
theorem jaccardDist_def [Fintype F] [DecidableEq F] [DecidableEq C₁] [DecidableEq C₂] :
    (jaccardDist : (F → C₁) → (F → C₂) → ℝ) =
      fun sa sb ↦ Finset.jaccardDist (sameClusterPairs sa) (sameClusterPairs sb) := by
  rfl

/-- Evaluation of `jaccardDist`. -/
@[grind =]
theorem jaccardDist_apply [Fintype F] [DecidableEq F] [DecidableEq C₁] [DecidableEq C₂]
    (sa : F → C₁) (sb : F → C₂) :
    jaccardDist sa sb = Finset.jaccardDist (sameClusterPairs sa) (sameClusterPairs sb) := by
  rfl

/-- Bridge identity equating `jaccardDist` to `Finset.jaccardDist` from
`PaperLib.Topology.MetricSpace.JaccardMetric`. -/
theorem jaccardDist_eq_finset_jaccardDist
    [Fintype F] [DecidableEq F] [DecidableEq C₁] [DecidableEq C₂]
    (sa : F → C₁) (sb : F → C₂) :
    jaccardDist sa sb = Finset.jaccardDist (sameClusterPairs sa) (sameClusterPairs sb) := by
  rfl

/-- Complementary formula `jaccardDist sa sb = 1 - jaccardIndex sa sb`. -/
theorem jaccardDist_eq_one_sub [Fintype F] [DecidableEq F] [DecidableEq C₁] [DecidableEq C₂]
    (sa : F → C₁) (sb : F → C₂) :
    jaccardDist sa sb = 1 - jaccardIndex sa sb :=
  rfl

/-- Nonnegativity of `randIndex`. -/
theorem randIndex_nonneg [Fintype F] [DecidableEq C₁] [DecidableEq C₂]
    (sa : F → C₁) (sb : F → C₂) : 0 ≤ randIndex sa sb := by
  rw [randIndex_apply]
  split_ifs
  · exact zero_le_one
  · positivity

/-- Upper bound `randIndex sa sb ≤ 1`. -/
theorem randIndex_le_one [Fintype F] [DecidableEq C₁] [DecidableEq C₂]
    (sa : F → C₁) (sb : F → C₂) : randIndex sa sb ≤ 1 := by
  rw [randIndex_apply]
  split_ifs with hcard
  · exact le_rfl
  · have hlt : 1 < Fintype.card F := Nat.lt_of_not_ge hcard
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hlt
    have hU_pos : (0 : ℝ) < ((Finset.univ : Finset F).offDiag.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr
        ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b, hab⟩⟩)
    have hle : (((Finset.univ : Finset F).offDiag.filter
        fun p ↦ (sa p.1 = sa p.2 ↔ sb p.1 = sb p.2)).card : ℝ) ≤
        ((Finset.univ : Finset F).offDiag.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    exact (div_le_one hU_pos).mpr hle

/-- Nonnegativity of `randDist`. -/
theorem randDist_nonneg [Fintype F] [DecidableEq C₁] [DecidableEq C₂]
    (sa : F → C₁) (sb : F → C₂) : 0 ≤ randDist sa sb :=
  sub_nonneg.mpr (randIndex_le_one sa sb)

/-- Upper bound `randDist sa sb ≤ 1`. -/
theorem randDist_le_one [Fintype F] [DecidableEq C₁] [DecidableEq C₂]
    (sa : F → C₁) (sb : F → C₂) : randDist sa sb ≤ 1 :=
  sub_le_self 1 (randIndex_nonneg sa sb)

/-- Symmetry of `randIndex`. -/
theorem randIndex_comm [Fintype F] [DecidableEq C₁] [DecidableEq C₂]
    (sa : F → C₁) (sb : F → C₂) : randIndex sa sb = randIndex sb sa := by
  rw [randIndex_apply, randIndex_apply]
  split_ifs
  · rfl
  · congr 2
    refine congrArg Finset.card ?_
    ext p
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ ↦ iff_comm

/-- Symmetry of `randDist`. -/
theorem randDist_comm [Fintype F] [DecidableEq C₁] [DecidableEq C₂]
    (sa : F → C₁) (sb : F → C₂) : randDist sa sb = randDist sb sa := by
  rw [randDist_apply, randDist_apply, randIndex_comm]

/-- Reflexivity of `randIndex`: `randIndex s s = 1`. -/
@[simp, grind =]
theorem randIndex_self [Fintype F] [DecidableEq C] (s : F → C) :
    randIndex s s = 1 := by
  rw [randIndex_apply]
  split_ifs with hcard
  · rfl
  · have hlt : 1 < Fintype.card F := Nat.lt_of_not_ge hcard
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hlt
    have hU_ne : ((Finset.univ : Finset F).offDiag.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
        ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b, hab⟩⟩).ne'
    have hfilt : ((Finset.univ : Finset F).offDiag.filter
        fun p ↦ (s p.1 = s p.2 ↔ s p.1 = s p.2)) = (Finset.univ : Finset F).offDiag := by
      ext p
      simp
    rw [hfilt, div_self hU_ne]

/-- Reflexivity of `randDist`: `randDist s s = 0`. -/
@[simp, grind =]
theorem randDist_self [Fintype F] [DecidableEq C] (s : F → C) :
    randDist s s = 0 := by
  rw [randDist_apply, randIndex_self, sub_self]

/-- Nonnegativity of `jaccardIndex`. -/
theorem jaccardIndex_nonneg [Fintype F] [DecidableEq F] [DecidableEq C₁] [DecidableEq C₂]
    (sa : F → C₁) (sb : F → C₂) : 0 ≤ jaccardIndex sa sb :=
  Finset.jaccardSimilarity_nonneg _ _

/-- Upper bound `jaccardIndex sa sb ≤ 1`. -/
theorem jaccardIndex_le_one [Fintype F] [DecidableEq F] [DecidableEq C₁] [DecidableEq C₂]
    (sa : F → C₁) (sb : F → C₂) : jaccardIndex sa sb ≤ 1 :=
  Finset.jaccardSimilarity_le_one _ _

/-- Nonnegativity of `jaccardDist`. -/
theorem jaccardDist_nonneg [Fintype F] [DecidableEq F] [DecidableEq C₁] [DecidableEq C₂]
    (sa : F → C₁) (sb : F → C₂) : 0 ≤ jaccardDist sa sb :=
  Finset.jaccardDist_nonneg _ _

/-- Upper bound `jaccardDist sa sb ≤ 1`. -/
theorem jaccardDist_le_one [Fintype F] [DecidableEq F] [DecidableEq C₁] [DecidableEq C₂]
    (sa : F → C₁) (sb : F → C₂) : jaccardDist sa sb ≤ 1 :=
  Finset.jaccardDist_le_one _ _

/-- Symmetry of `jaccardIndex`. -/
theorem jaccardIndex_comm [Fintype F] [DecidableEq F] [DecidableEq C₁] [DecidableEq C₂]
    (sa : F → C₁) (sb : F → C₂) : jaccardIndex sa sb = jaccardIndex sb sa :=
  Finset.jaccardSimilarity_comm _ _

/-- Symmetry of `jaccardDist`. -/
theorem jaccardDist_comm [Fintype F] [DecidableEq F] [DecidableEq C₁] [DecidableEq C₂]
    (sa : F → C₁) (sb : F → C₂) : jaccardDist sa sb = jaccardDist sb sa :=
  Finset.jaccardDist_comm _ _

/-- Reflexivity of `jaccardIndex`: `jaccardIndex s s = 1`. -/
@[simp, grind =]
theorem jaccardIndex_self [Fintype F] [DecidableEq F] [DecidableEq C] (s : F → C) :
    jaccardIndex s s = 1 :=
  Finset.jaccardSimilarity_self _

/-- Reflexivity of `jaccardDist`: `jaccardDist s s = 0`. -/
@[simp, grind =]
theorem jaccardDist_self [Fintype F] [DecidableEq F] [DecidableEq C] (s : F → C) :
    jaccardDist s s = 0 :=
  Finset.jaccardDist_self _

/-- Partition-equality characterization for `randIndex`: `randIndex sa sb = 1` if and only if
`sa` and `sb` induce the same equivalence relation on faces (`main.tex`, line 769). -/
theorem randIndex_eq_one_iff [Fintype F] [DecidableEq C₁] [DecidableEq C₂]
    (sa : F → C₁) (sb : F → C₂) :
    randIndex sa sb = 1 ↔ ∀ i j : F, sa i = sa j ↔ sb i = sb j := by
  rw [randIndex_apply]
  split_ifs with hcard
  · have hsub : Subsingleton F := Fintype.card_le_one_iff_subsingleton.mp hcard
    refine iff_of_true rfl fun i j ↦ ?_
    rw [Subsingleton.elim i j]
    simp only [eq_self]
  · have hlt : 1 < Fintype.card F := Nat.lt_of_not_ge hcard
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hlt
    let U : Finset (F × F) := (Finset.univ : Finset F).offDiag
    let A : Finset (F × F) := U.filter fun p ↦ (sa p.1 = sa p.2 ↔ sb p.1 = sb p.2)
    have hU_pos : (0 : ℝ) < (U.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr
        ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b, hab⟩⟩)
    change (A.card : ℝ) / (U.card : ℝ) = 1 ↔ ∀ i j : F, sa i = sa j ↔ sb i = sb j
    rw [div_eq_one_iff_eq hU_pos.ne', Nat.cast_inj]
    have hsub : A ⊆ U := Finset.filter_subset _ _
    constructor
    · intro hcard_eq i j
      by_cases hij : i = j
      · subst hij
        simp only [eq_self]
      · have hAU : A = U := Finset.eq_of_subset_of_card_le hsub (by omega)
        have hijU : (i, j) ∈ U :=
          Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩
        have hijA : (i, j) ∈ A := hAU ▸ hijU
        exact (Finset.mem_filter.mp hijA).2
    · intro hall
      have hAU : A = U := by
        ext p
        simp only [A, Finset.mem_filter]
        exact and_iff_left_of_imp fun _ ↦ hall p.1 p.2
      rw [hAU]

/-- Partition-equality characterization for `jaccardIndex`: `jaccardIndex sa sb = 1` if and only
if `sa` and `sb` induce the same equivalence relation on faces (`main.tex`, line 769). -/
theorem jaccardIndex_eq_one_iff [Fintype F] [DecidableEq F] [DecidableEq C₁] [DecidableEq C₂]
    (sa : F → C₁) (sb : F → C₂) :
    jaccardIndex sa sb = 1 ↔ ∀ i j : F, sa i = sa j ↔ sb i = sb j := by
  rw [jaccardIndex_eq_finset_jaccardSimilarity, Finset.jaccardSimilarity_eq_one_iff,
    Finset.ext_iff]
  constructor
  · intro h i j
    by_cases hij : i = j
    · subst hij
      simp only [eq_self]
    · have hp := h (i, j)
      simpa only [mem_sameClusterPairs, ne_eq, hij, not_false_eq_true, true_and] using hp
  · intro hall p
    simp only [mem_sameClusterPairs]
    exact and_congr_right fun _ ↦ hall p.1 p.2

/-- Equivalence of maximal Rand similarity and maximal Jaccard similarity (`main.tex`,
line 769). -/
theorem randIndex_eq_one_iff_jaccardIndex_eq_one
    [Fintype F] [DecidableEq F] [DecidableEq C₁] [DecidableEq C₂]
    (sa : F → C₁) (sb : F → C₂) :
    randIndex sa sb = 1 ↔ jaccardIndex sa sb = 1 := by
  rw [randIndex_eq_one_iff, jaccardIndex_eq_one_iff]

/-- Zero-distance characterization for `randDist`. -/
theorem randDist_eq_zero_iff [Fintype F] [DecidableEq C₁] [DecidableEq C₂]
    (sa : F → C₁) (sb : F → C₂) :
    randDist sa sb = 0 ↔ ∀ i j : F, sa i = sa j ↔ sb i = sb j := by
  rw [randDist_apply, sub_eq_zero, eq_comm, randIndex_eq_one_iff]

/-- Zero-distance characterization for `jaccardDist`. -/
theorem jaccardDist_eq_zero_iff [Fintype F] [DecidableEq F] [DecidableEq C₁] [DecidableEq C₂]
    (sa : F → C₁) (sb : F → C₂) :
    jaccardDist sa sb = 0 ↔ ∀ i j : F, sa i = sa j ↔ sb i = sb j := by
  rw [jaccardDist_eq_one_sub, sub_eq_zero, eq_comm, jaccardIndex_eq_one_iff]

/-- Equivalence of zero Rand distance and zero Jaccard distance. -/
theorem randDist_eq_zero_iff_jaccardDist_eq_zero
    [Fintype F] [DecidableEq F] [DecidableEq C₁] [DecidableEq C₂]
    (sa : F → C₁) (sb : F → C₂) :
    randDist sa sb = 0 ↔ jaccardDist sa sb = 0 := by
  rw [randDist_eq_zero_iff, jaccardDist_eq_zero_iff]

private theorem randDist_eq_disagree_div [Fintype F]
    [DecidableEq C₁] [DecidableEq C₂] (sa : F → C₁) (sb : F → C₂)
    (hlt : 1 < Fintype.card F) :
    randDist sa sb =
      (((Finset.univ : Finset F).offDiag.filter
        fun p ↦ ¬ (sa p.1 = sa p.2 ↔ sb p.1 = sb p.2)).card : ℝ) /
        ((Finset.univ : Finset F).offDiag.card : ℝ) := by
  have hnot : ¬ Fintype.card F ≤ 1 := Nat.not_le_of_gt hlt
  rw [randDist_apply, randIndex_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  let U : Finset (F × F) := (Finset.univ : Finset F).offDiag
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hlt
  have hU_ne : (U.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
      ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b, hab⟩⟩).ne'
  have hsum : (U.filter fun p ↦ (sa p.1 = sa p.2 ↔ sb p.1 = sb p.2)).card +
      (U.filter fun p ↦ ¬ (sa p.1 = sa p.2 ↔ sb p.1 = sb p.2)).card = U.card :=
    Finset.card_filter_add_card_filter_not _
  have hreal : ((U.filter fun p ↦ (sa p.1 = sa p.2 ↔ sb p.1 = sb p.2)).card : ℝ) +
      ((U.filter fun p ↦ ¬ (sa p.1 = sa p.2 ↔ sb p.1 = sb p.2)).card : ℝ) = (U.card : ℝ) := by
    exact_mod_cast hsum
  dsimp only [U] at hreal hU_ne
  field_simp [hU_ne]
  linarith

/-- Triangle inequality for `randDist`: `randDist sa sc ≤ randDist sa sb + randDist sb sc`. -/
theorem randDist_triangle [Fintype F]
    [DecidableEq C₁] [DecidableEq C₂] [DecidableEq C₃]
    (sa : F → C₁) (sb : F → C₂) (sc : F → C₃) :
    randDist sa sc ≤ randDist sa sb + randDist sb sc := by
  classical
  by_cases hcard : Fintype.card F ≤ 1
  · simp [randDist_apply, randIndex_apply, hcard]
  · have hlt : 1 < Fintype.card F := Nat.lt_of_not_ge hcard
    rw [randDist_eq_disagree_div sa sc hlt, randDist_eq_disagree_div sa sb hlt,
      randDist_eq_disagree_div sb sc hlt]
    let U : Finset (F × F) := (Finset.univ : Finset F).offDiag
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hlt
    have hU_pos : (0 : ℝ) < (U.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr
        ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b, hab⟩⟩)
    let Dab := U.filter fun p ↦ ¬ (sa p.1 = sa p.2 ↔ sb p.1 = sb p.2)
    let Dbc := U.filter fun p ↦ ¬ (sb p.1 = sb p.2 ↔ sc p.1 = sc p.2)
    let Dac := U.filter fun p ↦ ¬ (sa p.1 = sa p.2 ↔ sc p.1 = sc p.2)
    have hsub : Dac ⊆ Dab ∪ Dbc := by
      intro p hp
      simp only [Dac, Dab, Dbc, Finset.mem_filter, Finset.mem_union] at hp ⊢
      tauto
    have hcard_le : Dac.card ≤ Dab.card + Dbc.card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le Dab Dbc)
    have hreal_le : (Dac.card : ℝ) ≤ (Dab.card : ℝ) + (Dbc.card : ℝ) := by
      exact_mod_cast hcard_le
    rw [← add_div]
    exact div_le_div_of_nonneg_right hreal_le hU_pos.le

/-- Triangle inequality for `jaccardDist`, derived directly from `Finset.jaccardDist_triangle`
in `PaperLib.Topology.MetricSpace.JaccardMetric`. -/
theorem jaccardDist_triangle [Fintype F] [DecidableEq F]
    [DecidableEq C₁] [DecidableEq C₂] [DecidableEq C₃]
    (sa : F → C₁) (sb : F → C₂) (sc : F → C₃) :
    jaccardDist sa sc ≤ jaccardDist sa sb + jaccardDist sb sc := by
  rw [jaccardDist_eq_finset_jaccardDist, jaccardDist_eq_finset_jaccardDist,
    jaccardDist_eq_finset_jaccardDist]
  exact Finset.jaccardDist_triangle (sameClusterPairs sa) (sameClusterPairs sb)
    (sameClusterPairs sc)

/-- **Concrete non-degenerate 4-face segmentation witness**: on `Fin 4` with two non-trivial
2-cluster partitions `sa` (`{0, 1} ⊔ {2, 3}`) and `sb` (`{0, 1, 2} ⊔ {3}`), both `randDist sa sb`
and `jaccardDist sa sb` lie strictly between `0` and `1` (`randDist = 1 / 2`,
`jaccardDist = 3 / 4`). -/
theorem exists_segmentation_metrics_witness_fin_four :
    ∃ sa sb : Fin 4 → Fin 2,
      randDist sa sb = 1 / 2 ∧
      jaccardDist sa sb = 3 / 4 ∧
      0 < randDist sa sb ∧ randDist sa sb < 1 ∧
      0 < jaccardDist sa sb ∧ jaccardDist sa sb < 1 := by
  let sa : Fin 4 → Fin 2 := fun i ↦ if i.val < 2 then 0 else 1
  let sb : Fin 4 → Fin 2 := fun i ↦ if i.val < 3 then 0 else 1
  have hrand : randDist sa sb = 1 / 2 := by
    have hcard_lt : ¬ (Fintype.card (Fin 4) ≤ 1) := by decide
    rw [randDist_apply, randIndex_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hcard_lt]
    have hnum : ((Finset.univ : Finset (Fin 4)).offDiag.filter
        fun p ↦ (sa p.1 = sa p.2 ↔ sb p.1 = sb p.2)).card = 6 := by
      decide
    have hden : (Finset.univ : Finset (Fin 4)).offDiag.card = 12 := by
      decide
    rw [hnum, hden]
    norm_num
  have hjacc : jaccardDist sa sb = 3 / 4 := by
    rw [jaccardDist_eq_one_sub, jaccardIndex_eq_finset_jaccardSimilarity,
      sameClusterPairs_def, sameClusterPairs_def]
    set A := (Finset.univ : Finset (Fin 4)).offDiag.filter fun p ↦ sa p.1 = sa p.2
    set B := (Finset.univ : Finset (Fin 4)).offDiag.filter fun p ↦ sb p.1 = sb p.2
    have hne : (A ∪ B).Nonempty := by
      refine ⟨(0, 1), Finset.mem_union_left B ?_⟩
      decide
    rw [Finset.jaccardSimilarity_eq_div_union hne]
    have hinter : (A ∩ B).card = 2 := by decide
    have hunion : (A ∪ B).card = 8 := by decide
    rw [hinter, hunion]
    norm_num
  refine ⟨sa, sb, hrand, hjacc, ?_, ?_, ?_, ?_⟩ <;> linarith

end SegmentationMetrics

end Papers.arxiv_2012_00478
