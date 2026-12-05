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

public import Papers.arxiv_2001_06936.FractionalTypeSet
public import Papers.arxiv_2001_06936.GraphGeometry
public import Papers.arxiv_2001_06936.MainConvolutionBound

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Type Set Characterizations, Corollary 5, and Remarks 7–8 on $\mathbb{H}^n$

This module completes the main results of Section 3 of Pablo Rocha,
*"$L^p$-improving properties of certain singular measures on the Heisenberg group"*
(`arXiv:2001.06936v2`) under standard Lean axioms alone:

- **Theorem 4** (`typeSet_nuZero_eq_typeTriangle`): for $1 \le n$ and real symmetric $A$ with
  $\det(2A \pm J) \ne 0$, $E_{\nu_0} = \mathrm{typeTriangle}\,n$, and the same holds for the
  cut-off graph surface measure $\eta \sigma_{\mathrm{gr}(\varphi)}$
  (`typeSet_surfaceMeasure_eq_typeTriangle`).
- **Corollary 5 & Erratum 1**: parabolic dilation scaling
  `dilation_exponent_eq_of_hasLpBoundedness_muA` shows both that literal $L^p \to L^p$ boundedness
  of $T_{\mu_A}$ fails for every $1 \le p \le \infty$ (`not_hasLpBoundedness_muA_self`, with
  concrete $n = 1, A = I_2, p = 2$ counterexample `erratum1_counterexample_L2`), and that the
  repaired $L^p \to L^q$ equivalence (`hasLpBoundedness_muA_iff`) holds if and only if
  $p = \frac{2n+2}{2n+1}$ and $q = 2n + 2$.
- **Theorem 6** (`typeTrapezoid_sdiff_segment_subset_typeSet_nuGamma`,
  `interior_typeSet_nuGamma_eq_interior_typeTrapezoid`, `interior_typeSet_nuGamma_nonempty`): for
  $1 \le n$, $0 < \gamma < 2n$, and $\det(2A \pm J) \ne 0$, $E_{\nu_\gamma}$ contains
  $\mathrm{typeTrapezoid}\,n\,\gamma \setminus [D, D']$ (and is contained in
  $\mathrm{typeTrapezoid}\,n\,\gamma$ by `typeSet_nuGamma_subset_typeTrapezoid`), so
  $\mathrm{int}(E_{\nu_\gamma}) = \mathrm{int}(\mathrm{typeTrapezoid}\,n\,\gamma) \ne \emptyset$.
- **Remark 7** (`interior_typeSet_nuZero_nonempty`, `interior_typeSet_surfaceMeasure_nonempty`):
  via Pool's universal vertical-$L^2$ off-diagonal vertex `pool_midVertex_mem_typeSet_nuZero`,
  $\mathrm{int}(E_{\nu_0}) \ne \emptyset$ and $\mathrm{int}(E_{\eta \sigma}) \ne \emptyset$ hold
  unconditionally for every real $2n \times 2n$ matrix $A$, including when $\det(2A \pm J) = 0$.
- **Remark 8** (`interior_typeSet_degenerateDiagMatrix_nonempty`, `symplecticPairDiagMatrix`,
  `typeSet_nuZero_symplecticPairDiagMatrix`): non-empty interior of the degenerate diagonal examples
  `degenerateDiagMatrix n`, plus the symplectic-pair diagonal characterization
  $A = \mathrm{diag}(\alpha_1, \dots, \alpha_n, \alpha_1, \dots, \alpha_n)$ matching Godoy–Rocha
  (2013), together with concrete joint-satisfiability witnesses.

## Main declarations

- `Papers.arxiv_2001_06936.typeSet_nuZero_eq_typeTriangle`,
  `Papers.arxiv_2001_06936.typeSet_surfaceMeasure_eq_typeTriangle`.
- `Papers.arxiv_2001_06936.not_hasLpBoundedness_muA_self`,
  `Papers.arxiv_2001_06936.erratum1_counterexample_L2`,
  `Papers.arxiv_2001_06936.hasLpBoundedness_muA_iff`.
- `Papers.arxiv_2001_06936.typeTrapezoid_sdiff_segment_subset_typeSet_nuGamma`,
  `Papers.arxiv_2001_06936.interior_typeSet_nuGamma_eq_interior_typeTrapezoid`,
  `Papers.arxiv_2001_06936.interior_typeSet_nuGamma_nonempty`.
- `Papers.arxiv_2001_06936.interior_typeSet_nuZero_nonempty`,
  `Papers.arxiv_2001_06936.interior_typeSet_surfaceMeasure_nonempty`.
- `Papers.arxiv_2001_06936.interior_typeSet_degenerateDiagMatrix_nonempty`,
  `Papers.arxiv_2001_06936.symplecticPairDiagMatrix`,
  `Papers.arxiv_2001_06936.typeSet_nuZero_symplecticPairDiagMatrix`.
- `Papers.arxiv_2001_06936.witness_theorems_three_four_six`,
  `Papers.arxiv_2001_06936.witness_erratum2_consecutivePair`.

## Source correspondence

- `main.tex` (`arXiv:2001.06936v2`):
  - Section 3, Theorem 4 (`L299–L305`): `typeSet_nuZero_eq_typeTriangle`.
  - Section 3, Corollary 5 (`L307–L323`): `not_hasLpBoundedness_muA_self`,
    `hasLpBoundedness_muA_iff`.
  - Section 3, Theorem 6 (`L325–L378`, `L156–L157`):
    `typeTrapezoid_sdiff_segment_subset_typeSet_nuGamma`,
    `interior_typeSet_nuGamma_eq_interior_typeTrapezoid`, `interior_typeSet_nuGamma_nonempty`.
  - Section 3, Remark 7 (`L382–L384`): `interior_typeSet_nuZero_nonempty`,
    `interior_typeSet_surfaceMeasure_nonempty`.
  - Section 3, Remark 8 (`L386–L391`, `L108`): `interior_typeSet_degenerateDiagMatrix_nonempty`,
    `symplecticPairDiagMatrix`, `typeSet_nuZero_symplecticPairDiagMatrix`.

## Implementation notes

- At `main.tex` `L308`, Corollary 5 prints "$L^p(\mathbb{H}^n)$ into $L^p(\mathbb{H}^n)$" in place
  of "$L^p(\mathbb{H}^n)$ into $L^q(\mathbb{H}^n)$"; the literal $L^p \to L^p$ statement is false
  for every $1 \le n$, every $A$, and every $1 \le p \le \infty$ (`not_hasLpBoundedness_muA_self`,
  `erratum1_counterexample_L2`), while the intended $L^p \to L^q$ statement holds
  (`hasLpBoundedness_muA_iff`).
- At `main.tex` `L333`, Theorem 6 writes "contained in" instead of "contains" while stating the
  exception $[D, D']$; `typeSet_nuGamma_subset_typeTrapezoid` and
  `typeTrapezoid_sdiff_segment_subset_typeSet_nuGamma` formalize the exact upper and lower bounds,
  yielding `interior_typeSet_nuGamma_eq_interior_typeTrapezoid` as announced in `L156–L157`.
- At `main.tex` `L387–L391`, Remark 8 invokes Godoy–Rocha (2013) whose block-diagonal symplectic
  form pairs $(y_{2j-1}, y_{2j})$ rather than Eq. (1)'s $(y_j, y_{n+j})$. Under Eq. (1),
  symplectic-pair diagonal matrices satisfy `typeSet_nuZero_symplecticPairDiagMatrix`, whereas
  the literal consecutive-pair matrix at $n = 2$ violates `typeTriangle 2`
  (`witness_erratum2_consecutivePair`).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2001_06936

/-! ### 1. Theorem 4: Exact Characterization of $E_{\nu_0}$ -/

section Theorem4

variable {n : ℕ}

/-- **Theorem 4** (`main.tex` L299–L305): for $1 \le n$, if $A$ is real symmetric with
$\det(2A \pm J) \ne 0$, then $E_{\nu_0} = \mathrm{typeTriangle}\,n$. -/
theorem typeSet_nuZero_eq_typeTriangle (hn : 1 ≤ n)
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hA : A.IsSymm)
    (hdet : ((2 : ℝ) • A + symplecticJ n).det ≠ 0)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η) :
    typeSet n (nuGamma A η 0) = typeTriangle n := by
  have : IsFiniteMeasure (nuGamma A η 0) := isFiniteMeasure_nuZero n A hη
  refine subset_antisymm (typeSet_nuZero_subset_typeTriangle hn A hη) ?_
  rw [typeTriangle_def]
  refine convexHull_min (fun z hz ↦ ?_) (convex_typeSet n (nuGamma A η 0))
  rcases hz with rfl | rfl | rfl
  · exact mem_typeSet_diag_of_isFiniteMeasure _ ⟨le_rfl, zero_le_one⟩
  · exact mem_typeSet_diag_of_isFiniteMeasure _ ⟨zero_le_one, le_rfl⟩
  · exact bestVertex_mem_typeSet_nuZero hn hA hdet hη

/-- Equivalent surface-measure form of **Theorem 4** via Proposition 2 (`L125–L126`, `L299`):
$E_{\eta \sigma_{\mathrm{gr}(\varphi)}} = \mathrm{typeTriangle}\,n$ when $\det(2A \pm J) \ne 0$. -/
theorem typeSet_surfaceMeasure_eq_typeTriangle (hn : 1 ≤ n)
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hA : A.IsSymm)
    (hdet : ((2 : ℝ) • A + symplecticJ n).det ≠ 0)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η) :
    typeSet n (cutoffGraphSurfaceMeasure n A η) = typeTriangle n := by
  rw [← typeSet_nuZero_eq_typeSet_surfaceMeasure n A hη]
  exact typeSet_nuZero_eq_typeTriangle hn hA hdet hη

end Theorem4

/-! ### 2. Parabolic Dilation Scaling, Corollary 5, and Erratum 1 Counterexample -/

section Corollary5

variable {n : ℕ}

private lemma map_volume_dilation {r : ℝ} (hr : 0 < r) :
    Measure.map (HeisenbergGroup.dilation r) (volume : Measure (HeisenbergGroup n)) =
      ENNReal.ofReal (r ^ (-(2 * n + 2 : ℝ))) • volume := by
  have hdil_meas : Measurable (HeisenbergGroup.dilation (n := n) r) :=
    (HeisenbergGroup.continuous_dilation r).measurable
  ext s hs
  have h := HeisenbergGroup.lintegral_comp_dilation hr (measurable_one.indicator hs)
  rw [Measure.map_apply hdil_meas hs, smul_apply, smul_eq_mul,
    ← lintegral_indicator_one (hdil_meas hs), ← lintegral_indicator_one hs, ← h]
  refine lintegral_congr fun a ↦ ?_
  by_cases ha : HeisenbergGroup.dilation r a ∈ s <;> simp [ha]

private lemma eLpNorm_comp_dilation {r : ℝ} (hr : 0 < r) {f : HeisenbergGroup n → ℂ}
    (hf : Measurable f) (p : ℝ≥0∞) :
    eLpNorm (f ∘ HeisenbergGroup.dilation r) p volume =
      ENNReal.ofReal (r ^ (-(2 * n + 2 : ℝ) * p⁻¹.toReal)) * eLpNorm f p volume := by
  have hdil_meas : Measurable (HeisenbergGroup.dilation (n := n) r) :=
    (HeisenbergGroup.continuous_dilation r).measurable
  have hc0 : ENNReal.ofReal (r ^ (-(2 * n + 2 : ℝ))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne'
  rw [← eLpNorm_map_measure (μ := volume) (f := HeisenbergGroup.dilation r)
      hf.aestronglyMeasurable hdil_meas.aemeasurable,
    map_volume_dilation hr, eLpNorm_smul_measure_of_ne_zero hc0, smul_eq_mul, one_div,
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _), ← Real.rpow_mul hr.le]

private lemma hBox_eq_shearedBox (M : ℕ) :
    hBox n M = shearedBox (n := n) 0 M M := by
  ext p
  simp [mem_hBox_iff, mem_shearedBox_iff]

private lemma volume_hBox_pos {M : ℕ} (hM : 1 ≤ M) :
    0 < (volume : Measure (HeisenbergGroup n)) (hBox n M) := by
  rw [hBox_eq_shearedBox, volume_shearedBox (φ := 0) continuous_const (Nat.cast_nonneg M)]
  have hvol : 0 < unitBallVol n := unitBallVol_pos n
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  exact ENNReal.ofReal_pos.mpr (by positivity)

private lemma volume_hBox_lt_top (M : ℕ) :
    (volume : Measure (HeisenbergGroup n)) (hBox n M) < ⊤ := by
  rw [hBox_eq_shearedBox, volume_shearedBox (φ := 0) continuous_const (Nat.cast_nonneg M)]
  exact ENNReal.ofReal_lt_top

private lemma dilation_exponent_eq_of_hasLpBoundedness_muA
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (hB : HasLpBoundedness n (muA A) p q) :
    -(2 * (n : ℝ) + 2) * q⁻¹.toReal = 2 * (n : ℝ) - (2 * (n : ℝ) + 2) * p⁻¹.toReal := by
  obtain ⟨C, hC⟩ := hasLpBoundedness_iff_exists_hasLpBoundWith.mp hB
  obtain ⟨Mq, hMq⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1).bddAbove_image
    (contDiff_quadForm (m := 0) A).continuous.abs.continuousOn
  have hs_cont : Continuous (fun w : EuclideanSpace ℝ (Fin (2 * n)) ×
      EuclideanSpace ℝ (Fin (2 * n)) ↦ |symplecticForm n w.1 w.2|) :=
    (continuous_symplecticForm n).abs
  obtain ⟨Ms, hMs⟩ :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1).prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1)).bddAbove_image
      hs_cont.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_ge (max 2 (1 + max 0 Mq + max 0 Ms))
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ (N : ℝ) := le_trans (by norm_num) ((le_max_left _ _).trans hN)
    exact_mod_cast this
  let f : HeisenbergGroup n → ℂ := (hBox n N).indicator fun _ ↦ (1 : ℂ)
  have hf_meas : Measurable f := measurable_const.indicator (measurableSet_hBox n N)
  have hVN_pos : volume (hBox n N) ≠ 0 := (volume_hBox_pos (n := n) hN1).ne'
  have hVN_lt : volume (hBox n N) < ⊤ := volume_hBox_lt_top N
  have hfp_eq : eLpNorm f p volume = volume (hBox n N) ^ p⁻¹.toReal := by
    simpa [f, one_div] using eLpNorm_indicator_const' (measurableSet_hBox n N).nullMeasurableSet
      hVN_pos hp0 (c := (1 : ℂ))
  have hfp_pos : 0 < eLpNorm f p volume := by
    rw [hfp_eq]
    exact ENNReal.rpow_pos (volume_hBox_pos hN1) hVN_lt.ne
  have hfp_top : eLpNorm f p volume < ⊤ := by
    rw [hfp_eq]
    exact ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hVN_lt.ne
  have hrc_low : ∀ a ∈ hBox n 1, ENNReal.ofReal (unitBallVol n) ≤ ‖rightConv (muA A) f a‖ₑ := by
    intro a ha
    have ha1 := mem_hBox_iff.mp ha
    rw [Nat.cast_one] at ha1
    let φa : EuclideanSpace ℝ (Fin (2 * n)) → ℝ :=
      fun y ↦ (hBox n N).indicator (fun _ ↦ (1 : ℝ)) (a * (graphMap A y)⁻¹)
    let K : Set (EuclideanSpace ℝ (Fin (2 * n))) := Metric.closedBall 0 (1 + (N : ℝ))
    have hK_meas : MeasurableSet K := measurableSet_closedBall
    have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin (2 * n)))).restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
    have hφa_meas : Measurable φa :=
      (measurable_const.indicator (measurableSet_hBox n N)).comp
        ((measurable_const (a := a)).mul
          ((continuous_graphMap A).measurable.inv))
    have hφa_on : IntegrableOn φa K volume :=
      Integrable.of_bound hφa_meas.aestronglyMeasurable.restrict 1
        (ae_of_all _ fun y ↦ by
          by_cases hy : a * (graphMap A y)⁻¹ ∈ hBox n N
          · simp [φa, hy]
          · simp [φa, hy])
    have hφa_int : Integrable φa volume := by
      refine hφa_on.integrable_of_forall_notMem_eq_zero fun y hyK ↦ ?_
      have hy_gt : 1 + (N : ℝ) < ‖y‖ := by
        simpa [K, Metric.mem_closedBall, dist_zero_right] using hyK
      have hx_gt : (N : ℝ) < ‖(a * (graphMap A y)⁻¹).x‖ := by
        simp only [HeisenbergGroup.mul_x, HeisenbergGroup.inv_x, graphMap_x]
        have htri : ‖y‖ - ‖a.x‖ ≤ ‖a.x + -y‖ := by
          have := norm_sub_le (a.x + -y) a.x
          rw [show a.x + -y - a.x = -y by abel, norm_neg] at this
          linarith
        linarith [ha1.1]
      have hnot : a * (graphMap A y)⁻¹ ∉ hBox n N := fun h ↦ hx_gt.not_ge (mem_hBox_iff.mp h).1
      simp [φa, hnot]
    have hrc_eq : rightConv (muA A) f a = ((∫ y, φa y : ℝ) : ℂ) := by
      rw [rightConv_def, muA_def, integral_map (f := fun q ↦ f (a * q⁻¹))
        (continuous_graphMap A).measurable.aemeasurable
        (hf_meas.comp ((measurable_const (a := a)).mul measurable_inv)).aestronglyMeasurable]
      have hcoe : (fun y ↦ f (a * (graphMap A y)⁻¹)) = fun y ↦ (φa y : ℂ) := by
        ext y; by_cases hy : a * (graphMap A y)⁻¹ ∈ hBox n N <;> simp [f, φa, hy]
      rw [hcoe]
      exact integral_ofReal
    have hφa_nn : ∀ y, 0 ≤ φa y := fun y ↦ by
      by_cases hy : a * (graphMap A y)⁻¹ ∈ hBox n N <;> simp [φa, hy]
    have hrc_enorm : ‖rightConv (muA A) f a‖ₑ = ∫⁻ y, ENNReal.ofReal (φa y) := by
      rw [hrc_eq, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg hφa_nn),
        ofReal_integral_eq_lintegral_ofReal hφa_int (ae_of_all _ hφa_nn)]
    rw [hrc_enorm]
    have hind_le : ∀ y : EuclideanSpace ℝ (Fin (2 * n)),
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1).indicator (fun _ ↦ 1) y ≤
          ENNReal.ofReal (φa y) := by
      intro y
      by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1
      · have hy1 : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
        have hbox_mem : a * (graphMap A y)⁻¹ ∈ hBox n N := by
          refine mem_hBox_iff.mpr ⟨?_, ?_⟩
          · simp only [HeisenbergGroup.mul_x, HeisenbergGroup.inv_x, graphMap_x]
            have h2N : (2 : ℝ) ≤ (N : ℝ) := (le_max_left _ _).trans hN
            calc ‖a.x + -y‖ ≤ ‖a.x‖ + ‖-y‖ := norm_add_le _ _
              _ ≤ 1 + 1 := add_le_add ha1.1 (by simpa using hy1)
              _ ≤ (N : ℝ) := by linarith
          · simp only [HeisenbergGroup.mul_t, HeisenbergGroup.inv_x, HeisenbergGroup.inv_t,
              graphMap_x, graphMap_t, symplecticForm_neg_right]
            have hq : |quadForm A y| ≤ max 0 Mq := (hMq ⟨y, hy, rfl⟩).trans (le_max_right _ _)
            have hax1 : a.x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1 := by
              simpa [Metric.mem_closedBall, dist_zero_right] using ha1.1
            have hs : |symplecticForm n a.x y| ≤ max 0 Ms :=
              (hMs ⟨(a.x, y), ⟨hax1, hy⟩, rfl⟩).trans (le_max_right _ _)
            have htri : |a.t + -quadForm A y + -symplecticForm n a.x y| ≤
                |a.t| + |quadForm A y| + |symplecticForm n a.x y| :=
              ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_eq
                (by simp)
            exact htri.trans (by
              have : 1 + max 0 Mq + max 0 Ms ≤ (N : ℝ) := (le_max_right _ _).trans hN
              linarith [ha1.2])
        simp [φa, hy, hbox_mem]
      · simp [hy]
    calc ENNReal.ofReal (unitBallVol n)
        = volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1) := by
            rw [unitBallVol_def,
              ENNReal.ofReal_toReal (isCompact_closedBall _ 1).measure_lt_top.ne]
      _ = ∫⁻ y, (Metric.closedBall 0 1).indicator (fun _ ↦ 1) y :=
            (lintegral_indicator_one measurableSet_closedBall).symm
      _ ≤ ∫⁻ y, ENNReal.ofReal (φa y) := lintegral_mono hind_le
  let g : HeisenbergGroup n → ℂ := (hBox n 1).indicator fun _ ↦ (unitBallVol n : ℂ)
  have hg_meas : Measurable g := measurable_const.indicator (measurableSet_hBox n 1)
  have hV1_pos : volume (hBox n 1) ≠ 0 := (volume_hBox_pos (n := n) le_rfl).ne'
  have hgp_eq : eLpNorm g q volume =
      ENNReal.ofReal (unitBallVol n) * volume (hBox n 1) ^ q⁻¹.toReal := by
    have hnorm : ‖(unitBallVol n : ℂ)‖ₑ = ENNReal.ofReal (unitBallVol n) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (unitBallVol_pos n).le]
    simpa [g, hnorm, one_div] using eLpNorm_indicator_const'
      (measurableSet_hBox n 1).nullMeasurableSet hV1_pos hq0 (c := (unitBallVol n : ℂ))
  have hg_pos : 0 < eLpNorm g q volume := by
    rw [hgp_eq]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (unitBallVol_pos n)).ne'
      (ENNReal.rpow_pos (volume_hBox_pos le_rfl) (volume_hBox_lt_top 1).ne).ne'
  have hg_le : eLpNorm g q volume ≤ eLpNorm (rightConv (muA A) f) q volume :=
    eLpNorm_mono_eNorm hg_meas.aestronglyMeasurable fun a ↦ by
      by_cases ha : a ∈ hBox n 1
      · simpa [g, ha, ← ofReal_norm, Real.norm_of_nonneg (unitBallVol_pos n).le] using
          hrc_low a ha
      · simp [g, ha]
  have hrc_pos : 0 < eLpNorm (rightConv (muA A) f) q volume := hg_pos.trans_le hg_le
  have hrc_top : eLpNorm (rightConv (muA A) f) q volume < ⊤ :=
    (hasLpBoundWith_iff.mp hC f hf_meas hfp_top).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hfp_top)
  let Aq : ℝ := (eLpNorm (rightConv (muA A) f) q volume).toReal
  let Ap : ℝ := (eLpNorm f p volume).toReal
  have hAq_pos : 0 < Aq := ENNReal.toReal_pos hrc_pos.ne' hrc_top.ne
  have hAp_pos : 0 < Ap := ENNReal.toReal_pos hfp_pos.ne' hfp_top.ne
  have hr_ineq (r : ℝ) (hr : 0 < r) :
      Aq * r ^ (-(2 * (n : ℝ) + 2) * q⁻¹.toReal) ≤
        ((C : ℝ) * Ap) * r ^ (2 * (n : ℝ) - (2 * (n : ℝ) + 2) * p⁻¹.toReal) := by
    let fr : HeisenbergGroup n → ℂ := f ∘ HeisenbergGroup.dilation r
    have hfr_meas : Measurable fr := hf_meas.comp (HeisenbergGroup.continuous_dilation r).measurable
    have hfr_norm : eLpNorm fr p volume =
        ENNReal.ofReal (r ^ (-(2 * (n : ℝ) + 2) * p⁻¹.toReal)) * eLpNorm f p volume := by
      simpa [fr] using eLpNorm_comp_dilation hr hf_meas p
    have hfr_top : eLpNorm fr p volume < ⊤ := by
      rw [hfr_norm]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfp_top
    have hrc_dil : (rightConv (muA A) f) ∘ HeisenbergGroup.dilation r =
        (r ^ (2 * n) : ℝ) • rightConv (muA A) fr := by
      ext a
      exact rightConv_muA_dilation A hr hf_meas a
    have h_lhs : eLpNorm ((rightConv (muA A) f) ∘ HeisenbergGroup.dilation r) q volume =
        ENNReal.ofReal (r ^ (-(2 * (n : ℝ) + 2) * q⁻¹.toReal)) *
          eLpNorm (rightConv (muA A) f) q volume := by
      simpa using eLpNorm_comp_dilation hr (measurable_rightConv hf_meas) q
    have h_rhs : eLpNorm ((r ^ (2 * n) : ℝ) • rightConv (muA A) fr) q volume =
        ENNReal.ofReal (r ^ (2 * n)) * eLpNorm (rightConv (muA A) fr) q volume := by
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
    have h_bd : eLpNorm (rightConv (muA A) fr) q volume ≤ (C : ℝ≥0∞) * eLpNorm fr p volume :=
      hasLpBoundWith_iff.mp hC fr hfr_meas hfr_top
    have hineq : ENNReal.ofReal (r ^ (-(2 * (n : ℝ) + 2) * q⁻¹.toReal)) *
          eLpNorm (rightConv (muA A) f) q volume ≤
        ENNReal.ofReal (r ^ (2 * n)) *
          ((C : ℝ≥0∞) * (ENNReal.ofReal (r ^ (-(2 * (n : ℝ) + 2) * p⁻¹.toReal)) *
            eLpNorm f p volume)) := by
      rw [← h_lhs, hrc_dil, h_rhs, ← hfr_norm]
      exact mul_le_mul_of_nonneg_left h_bd zero_le
    rw [← ENNReal.ofReal_toReal hrc_top.ne, ← ENNReal.ofReal_toReal hfp_top.ne,
      ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg C),
      ← ENNReal.ofReal_mul (pow_nonneg hr.le _)] at hineq
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hineq
    have hexp : r ^ (2 * n) * ((C : ℝ) * (r ^ (-(2 * (n : ℝ) + 2) * p⁻¹.toReal) * Ap)) =
        ((C : ℝ) * Ap) * r ^ (2 * (n : ℝ) - (2 * (n : ℝ) + 2) * p⁻¹.toReal) := by
      rw [sub_eq_add_neg, ← neg_mul, Real.rpow_add hr, ← Real.rpow_natCast r (2 * n), Nat.cast_mul,
        Nat.cast_two]
      ring
    rwa [mul_comm (r ^ _), hexp] at hreal
  have h1 : 2 * (n : ℝ) - (2 * (n : ℝ) + 2) * p⁻¹.toReal ≤ -(2 * (n : ℝ) + 2) * q⁻¹.toReal :=
    le_of_small_pos_rpow hAq_pos fun δ hδ _ ↦ hr_ineq δ hδ
  have h2 : -(2 * (n : ℝ) + 2) * q⁻¹.toReal ≤ 2 * (n : ℝ) - (2 * (n : ℝ) + 2) * p⁻¹.toReal := by
    have hsmall := le_of_small_pos_rpow hAq_pos (α := -(-(2 * (n : ℝ) + 2) * q⁻¹.toReal))
        (β := -(2 * (n : ℝ) - (2 * (n : ℝ) + 2) * p⁻¹.toReal)) fun δ hδ _ ↦ by
      have hi := hr_ineq δ⁻¹ (inv_pos.mpr hδ)
      rwa [Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le,
        Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le] at hi
    linarith
  exact le_antisymm h2 h1

/-- **Erratum 1 (disproof of the literal `L^p → L^p` print typo in `main.tex` L308)**:
for every $1 \le n$, every $2n \times 2n$ matrix $A$, and every $1 \le p \le \infty$, the
convolution operator $T_{\mu_A}$ is NOT bounded from $L^p(\mathbb{H}^n)$ into
$L^p(\mathbb{H}^n)$. -/
theorem not_hasLpBoundedness_muA_self {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ¬ HasLpBoundedness n (muA A) p p := by
  intro hB
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hscale := dilation_exponent_eq_of_hasLpBoundedness_muA A hp0 hp0 hB
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  linarith

/-- Concrete non-vacuous counterexample to the literal $L^p \to L^p$ print typo of Corollary 5
(`main.tex` L308) with $n = 1$, curved paraboloid matrix $A = I_2$ (`det(2A + J) = 5 ≠ 0`), and
$p = 2$. -/
theorem erratum1_counterexample_L2 :
    (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ).IsSymm ∧
      ((2 : ℝ) • (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ) + symplecticJ 1).det ≠ 0 ∧
      ¬ HasLpBoundedness 1 (muA (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ)) 2 2 := by
  refine ⟨Matrix.isSymm_one, ?_, not_hasLpBoundedness_muA_self le_rfl 1 (by norm_num)⟩
  rw [show (2 : ℝ) • (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ) =
      Matrix.diagonal (fun _ ↦ (2 : ℝ)) by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]]
  rw [det_diagonal_add_symplecticJ]
  norm_num

/-- **Corollary 5** (repaired $L^p \to L^q$ characterization, `main.tex` L307–L323): for $1 \le n$,
symmetric $A$ with $\det(2A \pm J) \ne 0$, and $1 \le p, q \le \infty$, $T_{\mu_A}$ is bounded from
$L^p(\mathbb{H}^n)$ into $L^q(\mathbb{H}^n)$ if and only if
$p = \frac{2n+2}{2n+1}$ and $q = 2n + 2$. -/
theorem hasLpBoundedness_muA_iff {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hA : A.IsSymm)
    (hdet : ((2 : ℝ) • A + symplecticJ n).det ≠ 0)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    HasLpBoundedness n (muA A) p q ↔
      p = ENNReal.ofReal ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1)) ∧
        q = ENNReal.ofReal (2 * (n : ℝ) + 2) := by
  constructor
  · intro hB
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    have hscale := dilation_exponent_eq_of_hasLpBoundedness_muA A hp0 hq0 hB
    let x₁ : ℝ := p⁻¹.toReal
    let x₂ : ℝ := q⁻¹.toReal
    have hp_inv_top : p⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hp0
    have hq_inv_top : q⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hq0
    have hp_inv_le : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp
    have hq_inv_le : q⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hq
    have hx₁_Icc : x₁ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨ENNReal.toReal_nonneg, by simpa [x₁] using ENNReal.toReal_mono ENNReal.one_ne_top hp_inv_le⟩
    have hx₂_Icc : x₂ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨ENNReal.toReal_nonneg, by simpa [x₂] using ENNReal.toReal_mono ENNReal.one_ne_top hq_inv_le⟩
    have hp_eq : (ENNReal.ofReal x₁)⁻¹ = p := by
      simp only [x₁, ENNReal.ofReal_toReal hp_inv_top, inv_inv]
    have hq_eq : (ENNReal.ofReal x₂)⁻¹ = q := by
      simp only [x₂, ENNReal.ofReal_toReal hq_inv_top, inv_inv]
    obtain ⟨η, hη⟩ := exists_isCutoff n
    have : IsFiniteMeasure (nuGamma A η 0) := isFiniteMeasure_nuZero n A hη
    have hmem_nu0 : (x₁, x₂) ∈ typeSet n (nuGamma A η 0) := by
      rw [mem_typeSet_iff]
      refine ⟨hx₁_Icc, hx₂_Icc, ?_⟩
      rw [hp_eq, hq_eq]
      exact hasLpBoundedness_mono_measure (K := 1)
        (by simpa only [ENNReal.coe_one, one_smul] using nuZero_le_muA A hη) hq0 hB
    have htri : (x₁, x₂) ∈ typeTriangle n := by
      rwa [typeSet_nuZero_eq_typeTriangle hn hA hdet hη] at hmem_nu0
    obtain ⟨_, hsteep, hgentle⟩ := (mem_typeTriangle_iff hn).mp htri
    dsimp only at hsteep hgentle
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h2n1 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    have h2n2 : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
    have hdiff : x₂ = x₁ - 2 * (n : ℝ) / (2 * (n : ℝ) + 2) := by
      dsimp [x₁, x₂]
      field_simp [h2n2.ne']
      linarith [hscale]
    rw [hdiff] at hsteep hgentle
    have hx₁_le : x₁ ≤ (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) := by
      have hmul : 2 * (n : ℝ) * x₁ ≤ 2 * (n : ℝ) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) := by
        have hstep : 2 * (n : ℝ) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) =
            2 * (n : ℝ) - 2 * (n : ℝ) / (2 * (n : ℝ) + 2) := by
          field_simp [h2n2.ne']; ring
        linarith
      exact (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * (n : ℝ))).mp hmul
    have hx₁_ge : (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) ≤ x₁ := by
      rw [div_le_iff₀ h2n1] at hgentle
      have hgentle' : (2 * (n : ℝ) + 2) * x₁ ≤
          ((2 * (n : ℝ) + 2) * x₁ - 2 * (n : ℝ)) * (2 * (n : ℝ) + 1) := by
        have h1 : (2 * (n : ℝ) + 2) * ((x₁ - 2 * (n : ℝ) / (2 * (n : ℝ) + 2)) *
            (2 * (n : ℝ) + 1)) =
            ((2 * (n : ℝ) + 2) * x₁ - 2 * (n : ℝ)) * (2 * (n : ℝ) + 1) := by
          field_simp [h2n2.ne']
        have h2 := mul_le_mul_of_nonneg_left hgentle h2n2.le
        rwa [h1] at h2
      have hmul : 2 * (n : ℝ) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) ≤ 2 * (n : ℝ) * x₁ := by
        have hstep : 2 * (n : ℝ) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) =
            (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) / (2 * (n : ℝ) + 2) := by ring
        rw [hstep, div_le_iff₀ h2n2]
        nlinarith
      exact (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * (n : ℝ))).mp hmul
    have hx₁_val : x₁ = (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) := le_antisymm hx₁_le hx₁_ge
    have hx₂_val : x₂ = 1 / (2 * (n : ℝ) + 2) := by
      rw [hdiff, hx₁_val]; field_simp [h2n2.ne']; ring
    refine ⟨?_, ?_⟩
    · rw [← hp_eq, hx₁_val, ← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]
    · rw [← hq_eq, hx₂_val, ← ENNReal.ofReal_inv_of_pos (by positivity), one_div, inv_inv]
  · rintro ⟨rfl, rfl⟩
    exact hasLpBoundedness_muA hA hdet

end Corollary5

/-! ### 3. Theorem 6: Fractional Type Set $E_{\nu_\gamma}$ -/

section Theorem6

variable {n : ℕ}

/-- **Theorem 6** (`main.tex` L325–L378): for $1 \le n$, $0 < \gamma < 2n$, and real symmetric $A$
with $\det(2A \pm J) \ne 0$, $E_{\nu_\gamma}$ contains $\mathrm{typeTrapezoid}\,n\,\gamma \setminus
[D, D']$ (while $E_{\nu_\gamma} \subseteq \mathrm{typeTrapezoid}\,n\,\gamma$ by
`typeSet_nuGamma_subset_typeTrapezoid`). -/
theorem typeTrapezoid_sdiff_segment_subset_typeSet_nuGamma (hn : 1 ≤ n)
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hA : A.IsSymm)
    (hdet : ((2 : ℝ) • A + symplecticJ n).det ≠ 0)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ : γ < 2 * n) :
    typeTrapezoid n γ \ segment ℝ (vertexD n γ) (vertexDPrime n γ) ⊆
      typeSet n (nuGamma A η γ) :=
  typeTrapezoid_sdiff_segment_subset_typeSet_of_bestVertex hn A hη hγ₀ hγ
    (bestVertex_mem_typeSet_nuZero hn hA hdet hη)
    (bestVertex_mem_typeSet_nuZero hn hA.neg
      (by rwa [det_two_smul_neg_add_symplecticJ hA]) hη.comp_neg)

/-- Interior characterization for $E_{\nu_\gamma}$ (`main.tex` L156–L157, Theorem 6):
$\mathrm{int}(E_{\nu_\gamma}) = \mathrm{int}(\mathrm{typeTrapezoid}\,n\,\gamma)$. -/
theorem interior_typeSet_nuGamma_eq_interior_typeTrapezoid (hn : 1 ≤ n)
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hA : A.IsSymm)
    (hdet : ((2 : ℝ) • A + symplecticJ n).det ≠ 0)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ : γ < 2 * n) :
    interior (typeSet n (nuGamma A η γ)) = interior (typeTrapezoid n γ) :=
  interior_typeSet_eq_interior_typeTrapezoid hn A hη hγ₀ hγ
    (bestVertex_mem_typeSet_nuZero hn hA hdet hη)
    (bestVertex_mem_typeSet_nuZero hn hA.neg
      (by rwa [det_two_smul_neg_add_symplecticJ hA]) hη.comp_neg)

/-- Nonemptiness of the interior of $E_{\nu_\gamma}$ under the hypotheses of Theorem 6. -/
theorem interior_typeSet_nuGamma_nonempty (hn : 1 ≤ n)
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hA : A.IsSymm)
    (hdet : ((2 : ℝ) • A + symplecticJ n).det ≠ 0)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ : γ < 2 * n) :
    (interior (typeSet n (nuGamma A η γ))).Nonempty :=
  interior_typeSet_nonempty hn A hη hγ₀ hγ
    (bestVertex_mem_typeSet_nuZero hn hA hdet hη)
    (bestVertex_mem_typeSet_nuZero hn hA.neg
      (by rwa [det_two_smul_neg_add_symplecticJ hA]) hη.comp_neg)

end Theorem6

/-! ### 4. Remark 7: Non-Empty Interior of $E_{\nu_0}$ for Arbitrary Matrices -/

section Remark7

variable {n : ℕ}

/-- **Remark 7** (`main.tex` L382–L384, strengthened unconditionally without any determinant
assumption): for every $1 \le n$, every $2n \times 2n$ real matrix $A$ (including when
$\det(2A \pm J) = 0$), and every smooth cut-off $\eta$, the type set $E_{\nu_0(A, \eta)}$ has
non-empty interior (proved under standard Lean axioms via Pool's universal vertical-$L^2$
off-diagonal vertex `pool_midVertex_mem_typeSet_nuZero`). -/
theorem interior_typeSet_nuZero_nonempty (hn : 1 ≤ n)
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η) :
    (interior (typeSet n (nuGamma A η 0))).Nonempty := by
  have : IsFiniteMeasure (nuGamma A η 0) := isFiniteMeasure_nuZero n A hη
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  let U : Set (ℝ × ℝ) :=
    {z | z.2 < z.1 ∧ ((n : ℝ) + 1) * z.1 - (n : ℝ) < z.2 ∧ z.1 / ((n : ℝ) + 1) < z.2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_snd continuous_fst).inter
      ((isOpen_lt (by fun_prop) continuous_snd).inter (isOpen_lt (by fun_prop) continuous_snd))
  let P : ℝ × ℝ := (((n : ℝ) + 1) / ((n : ℝ) + 2), 1 / ((n : ℝ) + 2))
  have h0_mem : ((0, 0) : ℝ × ℝ) ∈ typeSet n (nuGamma A η 0) :=
    mem_typeSet_diag_of_isFiniteMeasure _ ⟨le_rfl, zero_le_one⟩
  have h1_mem : ((1, 1) : ℝ × ℝ) ∈ typeSet n (nuGamma A η 0) :=
    mem_typeSet_diag_of_isFiniteMeasure _ ⟨zero_le_one, le_rfl⟩
  have hP_mem : P ∈ typeSet n (nuGamma A η 0) :=
    pool_midVertex_mem_typeSet_nuZero hn A hη
  have hconv := convex_typeSet n (nuGamma A η 0)
  have hU_sub : U ⊆ typeSet n (nuGamma A η 0) := by
    intro z ⟨h1, h2, h3⟩
    rw [div_lt_iff₀ hn1] at h3
    let w₀ : ℝ := ((n : ℝ) + z.2 - ((n : ℝ) + 1) * z.1) / (n : ℝ)
    let w₁ : ℝ := (((n : ℝ) + 1) * z.2 - z.1) / (n : ℝ)
    let w₂ : ℝ := ((n : ℝ) + 2) * (z.1 - z.2) / (n : ℝ)
    have hw₀ : 0 ≤ w₀ := div_nonneg (by linarith) hn_pos.le
    have hw₁ : 0 ≤ w₁ := div_nonneg (by linarith) hn_pos.le
    have hw₂ : 0 < w₂ := div_pos (mul_pos hn2 (sub_pos.mpr h1)) hn_pos
    have h12_pos : 0 < w₁ + w₂ := add_pos_of_nonneg_of_pos hw₁ hw₂
    have hsum : w₀ + w₁ + w₂ = 1 := by dsimp [w₀, w₁, w₂]; field_simp [hn_pos.ne']; ring
    have hq_mem : (w₁ / (w₁ + w₂)) • ((1, 1) : ℝ × ℝ) + (w₂ / (w₁ + w₂)) • P ∈
        typeSet n (nuGamma A η 0) :=
      hconv h1_mem hP_mem (div_nonneg hw₁ h12_pos.le) (div_nonneg hw₂.le h12_pos.le)
        (by rw [← add_div, div_self h12_pos.ne'])
    have hz_mem := hconv h0_mem hq_mem hw₀ h12_pos.le (by linarith)
    have heq : w₀ • ((0, 0) : ℝ × ℝ) + (w₁ + w₂) •
        ((w₁ / (w₁ + w₂)) • ((1, 1) : ℝ × ℝ) + (w₂ / (w₁ + w₂)) • P) = z := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12_pos.ne',
        mul_div_cancel₀ _ h12_pos.ne']
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, P, w₀, w₁, w₂]
        field_simp [hn_pos.ne', hn2.ne']; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, P, w₀, w₁, w₂]
        field_simp [hn_pos.ne', hn2.ne']; ring
    rwa [heq] at hz_mem
  let z₀ : ℝ × ℝ :=
    ((1 / 4 : ℝ) + (1 / 2 : ℝ) * (((n : ℝ) + 1) / ((n : ℝ) + 2)),
      (1 / 4 : ℝ) + (1 / 2 : ℝ) * (1 / ((n : ℝ) + 2)))
  have hz₀_mem : z₀ ∈ U := by
    refine ⟨?_, ?_, ?_⟩
    · have hsub : z₀.1 - z₀.2 = (n : ℝ) / (2 * ((n : ℝ) + 2)) := by
        dsimp [z₀]; field_simp [hn2.ne']; ring
      have : 0 < (n : ℝ) / (2 * ((n : ℝ) + 2)) := by positivity
      linarith
    · have hsub : z₀.2 - (((n : ℝ) + 1) * z₀.1 - (n : ℝ)) = (n : ℝ) / 4 := by
        dsimp [z₀]; field_simp [hn2.ne']; ring
      have : 0 < (n : ℝ) / 4 := by positivity
      linarith
    · rw [div_lt_iff₀ hn1]
      have hsub : z₀.2 * ((n : ℝ) + 1) - z₀.1 = (n : ℝ) / 4 := by
        dsimp [z₀]; field_simp [hn2.ne']; ring
      have : 0 < (n : ℝ) / 4 := by positivity
      linarith
  exact ⟨z₀, interior_maximal hU_sub hU_open hz₀_mem⟩

/-- Surface-measure form of **Remark 7** (`main.tex` L383, via Proposition 2):
$\mathrm{int}(E_{\eta \sigma_{\mathrm{gr}(\varphi)}}) \ne \emptyset$ unconditionally for every
$A$. -/
theorem interior_typeSet_surfaceMeasure_nonempty (hn : 1 ≤ n)
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η) :
    (interior (typeSet n (cutoffGraphSurfaceMeasure n A η))).Nonempty := by
  rw [← typeSet_nuZero_eq_typeSet_surfaceMeasure n A hη]
  exact interior_typeSet_nuZero_nonempty hn A hη

end Remark7

/-! ### 5. Remark 8: Degenerate Diagonal Examples and Symplectic-Pair Characterization -/

section Remark8

variable {n : ℕ}

/-- **Remark 8** (degenerate diagonal examples from Lemma 1, `main.tex` L386–L388): for $1 \le n$,
`degenerateDiagMatrix n` satisfies $\det(2A \pm J) = 0$ while $E_{\nu_0(A, \eta)}$ has non-empty
interior. -/
theorem interior_typeSet_degenerateDiagMatrix_nonempty (hn : 1 ≤ n)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η) :
    ((2 : ℝ) • degenerateDiagMatrix n + symplecticJ n).det = 0 ∧
      ((2 : ℝ) • degenerateDiagMatrix n - symplecticJ n).det = 0 ∧
      (interior (typeSet n (nuGamma (degenerateDiagMatrix n) η 0))).Nonempty :=
  ⟨det_two_smul_degenerateDiagMatrix_add_symplecticJ hn,
    det_two_smul_degenerateDiagMatrix_sub_symplecticJ hn,
    interior_typeSet_nuZero_nonempty hn (degenerateDiagMatrix n) hη⟩

/-- Symplectic-pair diagonal matrix $A_\alpha = \mathrm{diag}(\alpha, \alpha)$ with equal
diagonal entries $a_j = a_{n+j} = \alpha_j$ on each symplectic pair $(j, n + j)$, corresponding to
Godoy–Rocha's quadratic form $\varphi(y) = \sum_{j=0}^{n-1} \alpha_j (y_j^2 + y_{n+j}^2)$. -/
noncomputable def symplecticPairDiagMatrix {n : ℕ} (α : Fin n → ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.diagonal fun i : Fin (2 * n) ↦
    if h : i.val < n then α ⟨i.val, h⟩ else α ⟨i.val - n, by omega⟩

theorem symplecticPairDiagMatrix_def (α : Fin n → ℝ) :
    symplecticPairDiagMatrix α = Matrix.diagonal fun i : Fin (2 * n) ↦
      if h : i.val < n then α ⟨i.val, h⟩ else α ⟨i.val - n, by omega⟩ := by rfl

/-- `symplecticPairDiagMatrix α` is symmetric for every $\alpha : \mathrm{Fin}\,n \to \mathbb{R}$.
-/
theorem isSymm_symplecticPairDiagMatrix (α : Fin n → ℝ) :
    (symplecticPairDiagMatrix α).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Coordinate decomposition $\varphi(y) = \sum_{j=0}^{n-1} \alpha_j (y_j^2 + y_{n+j}^2)$ for
`symplecticPairDiagMatrix α`. -/
theorem quadForm_symplecticPairDiagMatrix (α : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin (2 * n))) :
    quadForm (symplecticPairDiagMatrix α) y =
      ∑ j : Fin n, α j * (y ⟨j.val, by omega⟩ ^ 2 + y ⟨n + j.val, by omega⟩ ^ 2) := by
  simp only [quadForm_def, symplecticPairDiagMatrix_def, dotProduct, Matrix.mulVec_diagonal]
  rw [← (sumEquivTwoMul n).sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hl : sumEquivTwoMul n (Sum.inl j) = ⟨j.val, by omega⟩ :=
    Fin.ext (sumEquivTwoMul_apply_left n j)
  have hr : sumEquivTwoMul n (Sum.inr j) = ⟨n + j.val, by omega⟩ :=
    Fin.ext (sumEquivTwoMul_apply_right n j)
  rw [hl, hr]
  simp only [Fin.is_lt, ↓reduceDIte, show ¬ n + j.val < n by omega, add_tsub_cancel_left,
    Fin.eta]
  ring

/-- Nondegeneracy $\det(2 A_\alpha + J) \ge 1 > 0$ for every symplectic-pair diagonal matrix. -/
theorem det_two_smul_symplecticPairDiagMatrix_add_symplecticJ_pos (α : Fin n → ℝ) :
    1 ≤ ((2 : ℝ) • symplecticPairDiagMatrix α + symplecticJ n).det := by
  rw [symplecticPairDiagMatrix_def, det_two_smul_diagonal_add_symplecticJ]
  refine Finset.prod_induction _ (fun t : ℝ ↦ 1 ≤ t)
    (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun j _ ↦ ?_
  simp only [Fin.is_lt, ↓reduceDIte, show ¬ n + j.val < n by omega, add_tsub_cancel_left,
    Fin.eta]
  nlinarith [sq_nonneg (α j)]

/-- Nondegeneracy $\det(2 A_\alpha - J) \ge 1 > 0$ for every symplectic-pair diagonal matrix. -/
theorem det_two_smul_symplecticPairDiagMatrix_sub_symplecticJ_pos (α : Fin n → ℝ) :
    1 ≤ ((2 : ℝ) • symplecticPairDiagMatrix α - symplecticJ n).det := by
  rw [det_sub_symplecticJ_eq_det_add_symplecticJ
    (Matrix.IsSymm.smul (isSymm_symplecticPairDiagMatrix α) 2)]
  exact det_two_smul_symplecticPairDiagMatrix_add_symplecticJ_pos α

/-- **Remark 8** (symplectic-pair diagonal characterization, `main.tex` L387–L391 & L108): for
every $1 \le n$, every $\alpha : \mathrm{Fin}\,n \to \mathbb{R}$, and every smooth cut-off
$\eta$, $E_{\nu_0(A_\alpha, \eta)} = \mathrm{typeTriangle}\,n$. Under Eq. (1)'s symplectic matrix
$J$, $\det(2A_\alpha \pm J) \ge 1 > 0$ holds automatically for all $\alpha$, whereas the literal
consecutive-pair ordering violates this at $n = 2$ (`witness_erratum2_consecutivePair`). -/
theorem typeSet_nuZero_symplecticPairDiagMatrix (hn : 1 ≤ n) (α : Fin n → ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η) :
    typeSet n (nuGamma (symplecticPairDiagMatrix α) η 0) = typeTriangle n :=
  typeSet_nuZero_eq_typeTriangle hn (isSymm_symplecticPairDiagMatrix α)
    (by linarith [det_two_smul_symplecticPairDiagMatrix_add_symplecticJ_pos α]) hη

end Remark8

/-! ### 6. Concrete Joint-Satisfiability Witnesses -/

section JointWitnesses

/-- Concrete non-degenerate joint-satisfiability witness for **Theorems 3, 4, and 6** on
$\mathbb{H}^1$ with curved symmetric paraboloid matrix $A = I_2$ ($\varphi(y) = y_0^2 + y_1^2 \ne
0$, $\det(2I_2 + J) = 5 \ne 0$) and $\gamma = 1 \in (0, 2)$. -/
theorem witness_theorems_three_four_six :
    ∃ (A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ) (η : EuclideanSpace ℝ (Fin (2 * 1)) → ℝ),
      A.IsSymm ∧ ((2 : ℝ) • A + symplecticJ 1).det ≠ 0 ∧ IsCutoff 1 η ∧
        IsLpImproving 1 (muA A) ∧
        typeSet 1 (nuGamma A η 0) = typeTriangle 1 ∧
        interior (typeSet 1 (nuGamma A η 1)) = interior (typeTrapezoid 1 1) := by
  let A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ := 1
  have hA : A.IsSymm := Matrix.isSymm_one
  have hdet : ((2 : ℝ) • A + symplecticJ 1).det ≠ 0 := by
    have h1 : A = symplecticPairDiagMatrix (fun _ : Fin 1 ↦ 1) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, symplecticPairDiagMatrix_def]
    rw [h1]
    linarith [det_two_smul_symplecticPairDiagMatrix_add_symplecticJ_pos (fun _ : Fin 1 ↦ 1)]
  obtain ⟨η, hη⟩ := exists_isCutoff 1
  exact ⟨A, η, hA, hdet, hη, isLpImproving_muA le_rfl hA hdet,
    typeSet_nuZero_eq_typeTriangle le_rfl hA hdet hη,
    interior_typeSet_nuGamma_eq_interior_typeTrapezoid le_rfl hA hdet hη zero_lt_one (by norm_num)⟩

/-- Concrete non-vacuous witness for **Erratum 2** (`main.tex` L387–L391): at $n = 2$, the
consecutive-pair matrix $A_{\mathrm{consec}} = \mathrm{diag}(1/2, 1/2, -1/2, -1/2)$ satisfies all
standing hypotheses ($A$ symmetric, $\varphi(y) = \frac{1}{2}|y_1|^2 - \frac{1}{2}|y_2|^2$), yet
$\det(2A_{\mathrm{consec}} + J) = 0$, `bestVertex 2 ∉ E_{ν₀}`,
$E_{\nu_0} \ne \mathrm{typeTriangle}\,2$, and still $\mathrm{int}(E_{\nu_0}) \ne \emptyset$. -/
theorem witness_erratum2_consecutivePair :
    ∃ η : EuclideanSpace ℝ (Fin (2 * 2)) → ℝ,
      IsCutoff 2 η ∧
      consecutivePairMatrixTwo.IsSymm ∧
      ((2 : ℝ) • consecutivePairMatrixTwo + symplecticJ 2).det = 0 ∧
      bestVertex 2 ∉ typeSet 2 (nuGamma consecutivePairMatrixTwo η 0) ∧
      typeSet 2 (nuGamma consecutivePairMatrixTwo η 0) ≠ typeTriangle 2 ∧
      (interior (typeSet 2 (nuGamma consecutivePairMatrixTwo η 0))).Nonempty := by
  obtain ⟨η, hη⟩ := exists_isCutoff 2
  exact ⟨η, hη, isSymm_consecutivePairMatrixTwo,
    det_two_smul_consecutivePairMatrixTwo_add_symplecticJ,
    bestVertex_notMem_typeSet_consecutivePairMatrixTwo hη,
    typeSet_consecutivePairMatrixTwo_ne_typeTriangle hη,
    interior_typeSet_nuZero_nonempty (by norm_num) consecutivePairMatrixTwo hη⟩

end JointWitnesses

end Papers.arxiv_2001_06936
