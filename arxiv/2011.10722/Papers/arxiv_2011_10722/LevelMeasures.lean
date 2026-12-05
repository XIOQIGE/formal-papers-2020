module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Coons and James Evans, "A sequential
   view of self--similar measures, or, What the ghosts of Mahler and Cantor can teach us about
   dimension", arXiv:2011.10722 (v1), https://arxiv.org/abs/2011.10722v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.OpenSetCondition.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Papers.arxiv_2011_10722.MahlerDimension

import PaperLib.Dynamics.IteratedFunctionSystem.OpenSetCondition.StoppingWords
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Level-Set Mass Distributions, Pure-Point Ghost Approximations, and Weak Limits

This module formalizes the measure-theoretic constructions of Section 1 and Section 3 of Michael
Coons and James Evans, *"A sequential view of self--similar measures, or, What the ghosts of Mahler
and Cantor can teach us about dimension"* (`arXiv:2011.10722v1`,
`CoonsEvansIFSghostarXiv.tex`).

All declarations live in `namespace Papers.arxiv_2011_10722` and are proved under standard Lean
axioms:

1. **Level-set mass distributions $\nu_{F,k}$**: definition of `levelMeasure q A k : Measure ℝ` and
   `levelProbMeasure`, initial condition $\nu_{F,0} = \lambda|_{[0, 1]}$, recursive restriction
   formula $\nu_{F,k+1} = \frac{q}{|A|} \nu_{F,k}|_{E_{k+1}}$, absolute continuity
   with respect to Lebesgue measure, self-similar branch decomposition
   $\nu_{F,k+1} = \sum_{a \in A} |A|^{-1} (S_a)_* \nu_{F,k}$, and Bochner integral expansion over
   base-$q$ cylinders.
2. **Pure-point ghost approximations $\mu_{f,k}$**: definition of
   `ghostApproxMeasure q A k : Measure ℝ` and `ghostProbMeasure` as normalized Dirac sums
   $|A|^{-k} \sum_{j=0}^{q^k-1} f(j) \delta_{j/q^k}$ supported on $[0, 1)$, together with their
   Bochner integral expansion.
3. **Weak limits $\nu_F$ and $\mu_f$ and Hutchinson self-similar identification**: weak convergence
   of `levelProbMeasure` and `ghostProbMeasure` in `ProbabilityMeasure ℝ`, canonical unbundled
   Borel measures `fractalMassDist q A : Measure ℝ` ($\nu_F$) and `ghostMeasure q A : Measure ℝ`
   ($\mu_f$), concentration $\nu_F(F) = 1$, identification of $\nu_F$ with
   `Dynamics.naturalSelfSimilarMeasure`, atomlessness when $|A| \ge 2$, and singularity with respect
   to Lebesgue measure when $|A| < q$.

## Main declarations

- `levelMeasure`, `levelMeasure_zero`, `levelMeasure_succ`, `levelMeasure_absolutelyContinuous`,
  `isProbabilityMeasure_levelMeasure`, `levelProbMeasure`, `levelMeasure_succ_eq_sum_map`,
  `integral_levelMeasure`.
- `ghostApproxMeasure`, `ghostApproxMeasure_compl_Ico`, `isProbabilityMeasure_ghostApproxMeasure`,
  `ghostProbMeasure`, `integral_ghostApproxMeasure`.
- `ghostProbMeasureLimit`, `ghostMeasure`, `tendsto_ghostProbMeasure`,
  `fractalProbMeasure`, `fractalMassDist`, `tendsto_levelProbMeasure`,
  `fractalMassDist_compl_missingDigitSet`, `fractalMassDist_missingDigitSet`,
  `fractalMassDist_eq_sum_map`, `fractalMassDist_eq_naturalSelfSimilarMeasure`,
  `nullSingletonClass_fractalMassDist`, `mutuallySingular_fractalMassDist_volume`.

## Source correspondence

- Introduction (`CoonsEvansIFSghostarXiv.tex`, lines 99, 160–165):
  `fractalMassDist`, `ghostMeasure`, `nullSingletonClass_fractalMassDist`,
  `mutuallySingular_fractalMassDist_volume`.
- Section 3 (`CoonsEvansIFSghostarXiv.tex`, lines 198–210,
  ): `levelMeasure`, `levelMeasure_zero`, `levelMeasure_succ`,
  `levelMeasure_absolutelyContinuous`, `levelMeasure_succ_eq_sum_map`, `ghostApproxMeasure`,
  `tendsto_levelProbMeasure`, `tendsto_ghostProbMeasure`, `fractalMassDist_missingDigitSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2011_10722

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, add_apply, ih]

/-! ### 1. Level-Set Mass Distributions $\nu_{F,k}$ -/

section LevelMeasures

/-- The $k$-th level-set measure $\nu_{F,k} = (q / |A|)^k \cdot \lambda|_{E_k}$ on $\mathbb{R}$
associated to base $q$ and digit set $A$. -/
noncomputable def levelMeasure (q : ℕ) (A : Finset ℕ) (k : ℕ) : Measure ℝ :=
  ENNReal.ofReal (((q : ℝ) / (A.card : ℝ)) ^ k) • volume.restrict (digitLevelSet q A k)

/-- Definitional unfolding of `levelMeasure`. -/
theorem levelMeasure_def (q : ℕ) (A : Finset ℕ) (k : ℕ) :
    levelMeasure q A k =
      ENNReal.ofReal (((q : ℝ) / (A.card : ℝ)) ^ k) • volume.restrict (digitLevelSet q A k) :=
  rfl

/-- At level $k = 0$, $\nu_{F,0} = \lambda|_{[0, 1]}$ is Lebesgue measure restricted to
$[0, 1]$. -/
@[simp, grind =]
theorem levelMeasure_zero (q : ℕ) (A : Finset ℕ) :
    levelMeasure q A 0 = volume.restrict (Icc 0 1) := by
  simp [levelMeasure_def]

/-- **Recursive relation for level-set measures** (, Section 3, line 198): for
$A \subseteq \{0, \ldots, q - 1\}$,
$$\nu_{F, k+1} = \frac{q}{|A|} \cdot \nu_{F, k}\big|_{E_{k+1}}.$$ -/
theorem levelMeasure_succ {q : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range q) (k : ℕ) :
    levelMeasure q A (k + 1) =
      ENNReal.ofReal ((q : ℝ) / (A.card : ℝ)) •
        (levelMeasure q A k).restrict (digitLevelSet q A (k + 1)) := by
  rw [levelMeasure_def, levelMeasure_def, Measure.restrict_smul, smul_smul,
    Measure.restrict_restrict (measurableSet_digitLevelSet q A (k + 1)),
    inter_eq_left.mpr (digitLevelSet_succ_subset hA k), pow_succ',
    ENNReal.ofReal_mul (by positivity)]

/-- Each level-set measure `levelMeasure q A k` is absolutely continuous with respect to Lebesgue
measure (`volume`). -/
theorem levelMeasure_absolutelyContinuous (q : ℕ) (A : Finset ℕ) (k : ℕ) :
    levelMeasure q A k ≪ volume :=
  Measure.AbsolutelyContinuous.mk fun _ _ ht ↦ by
    rw [levelMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_le_self.absolutelyContinuous ht, mul_zero]

/-- `levelMeasure q A k` assigns zero measure to `(digitLevelSet q A k)ᶜ`. -/
theorem levelMeasure_compl_digitLevelSet (q : ℕ) (A : Finset ℕ) (k : ℕ) :
    levelMeasure q A k (digitLevelSet q A k)ᶜ = 0 := by
  rw [levelMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' (measurableSet_digitLevelSet q A k), compl_inter_self, measure_empty,
    mul_zero]

/-- When $A \subseteq \{0, \ldots, q - 1\}$, `levelMeasure q A k` is supported in $[0, 1]$. -/
theorem levelMeasure_compl_Icc {q : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range q) (k : ℕ) :
    levelMeasure q A k (Icc (0 : ℝ) 1)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.mpr (digitLevelSet_subset_Icc hA k))
    (levelMeasure_compl_digitLevelSet q A k)

/-- Each level-set measure `levelMeasure q A k` is a probability measure on $\mathbb{R}$ when
$q \ge 2$, $A \subseteq \{0, \ldots, q - 1\}$, and $0 \in A$. -/
theorem isProbabilityMeasure_levelMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (k : ℕ) :
    IsProbabilityMeasure (levelMeasure q A k) where
  measure_univ := by
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hm_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0⟩)
    rw [levelMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply_univ, volume_digitLevelSet hq hA k]
    have hcoe :
        ((A.card : ℝ≥0∞) / (q : ℝ≥0∞)) ^ k = ENNReal.ofReal (((A.card : ℝ) / (q : ℝ)) ^ k) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos hq_pos,
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    rw [hcoe, ← ENNReal.ofReal_mul (by positivity)]
    have hmul1 : ((q : ℝ) / (A.card : ℝ)) ^ k * ((A.card : ℝ) / (q : ℝ)) ^ k = 1 := by
      rw [← mul_pow]
      field_simp [hq_pos.ne', hm_pos.ne']
      exact one_pow k
    rw [hmul1, ENNReal.ofReal_one]

/-- The $k$-th level-set probability measure
$\nu_{F,k} \in \mathrm{ProbabilityMeasure}\,\mathbb{R}$. -/
noncomputable def levelProbMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (k : ℕ) : ProbabilityMeasure ℝ :=
  ⟨levelMeasure q A k, isProbabilityMeasure_levelMeasure hq hA h0 k⟩

@[simp, grind =]
theorem coe_levelProbMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (k : ℕ) :
    (levelProbMeasure hq hA h0 k : Measure ℝ) = levelMeasure q A k :=
  rfl

/-- Pushforward of restricted Lebesgue measure under `digitContraction q a`. -/
private lemma map_digitContraction_restrict_volume {q : ℕ} (hq : 0 < q) (a : ℕ) (E : Set ℝ) :
    (volume.restrict E).map (digitContraction q a) =
      ENNReal.ofReal (q : ℝ) • volume.restrict (digitContraction q a '' E) := by
  ext s hs
  rw [Measure.map_apply (measurable_digitContraction q a) hs, Measure.restrict_apply
    ((measurable_digitContraction q a) hs), smul_apply, smul_eq_mul, Measure.restrict_apply hs]
  have himg :
      digitContraction q a '' (digitContraction q a ⁻¹' s ∩ E) =
        s ∩ digitContraction q a '' E := by
    ext y
    simp only [mem_image, mem_inter_iff, mem_preimage]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, ⟨hxs, hxE⟩, rfl⟩
      exact ⟨hxs, x, hxE, rfl⟩
    · rintro ⟨hys, x, hxE, rfl⟩
      exact ⟨x, ⟨hys, hxE⟩, rfl⟩
  rw [← himg, volume_image_digitContraction hq a, ENNReal.ofReal_natCast, mul_comm,
    ENNReal.div_mul_cancel (Nat.cast_ne_zero.mpr hq.ne') (ENNReal.natCast_ne_top q)]

/-- **Self-similar branch decomposition of $\nu_{F,k+1}$** (Section 3, lines 215–216):
$$\nu_{F,k+1} = \sum_{a \in A} \frac{1}{|A|} (S_a)_* \nu_{F,k}.$$ -/
theorem levelMeasure_succ_eq_sum_map {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (k : ℕ) :
    levelMeasure q A (k + 1) =
      ∑ a : A, ENNReal.ofReal ((A.card : ℝ)⁻¹) •
        (levelMeasure q A k).map (digitIFS q A a) := by
  have hq_pos : 0 < q := by omega
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hmR : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0⟩)
  ext s hs
  rw [finset_sum_measure_apply]
  have hrestrict_union :
      volume.restrict (digitLevelSet q A (k + 1)) s =
        ∑ a : A, volume.restrict (digitContraction q (a : ℕ) '' digitLevelSet q A k) s := by
    have hunion :
        digitLevelSet q A (k + 1) =
          ⋃ a : A, digitContraction q (a : ℕ) '' digitLevelSet q A k := by
      rw [digitLevelSet_succ_eq_iUnion]
      ext x; simp
    have hae :
        Pairwise (AEDisjoint volume on fun a : A ↦
          digitContraction q (a : ℕ) '' digitLevelSet q A k) := by
      intro a₁ a₂ hne
      exact volume_inter_image_digitLevelSet hq_pos hA (fun h ↦ hne (Subtype.ext h)) k
    have hmeas_img (a : A) :
        NullMeasurableSet (digitContraction q (a : ℕ) '' digitLevelSet q A k) volume :=
      ((isCompact_digitLevelSet q A k).image
        (continuous_digitContraction q (a : ℕ))).isClosed.measurableSet.nullMeasurableSet
    rw [hunion, Measure.restrict_iUnion_ae hae hmeas_img, Measure.sum_fintype,
      finset_sum_measure_apply]
  rw [levelMeasure_def, smul_apply, smul_eq_mul, hrestrict_union, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hmap_smul :
      (levelMeasure q A k).map (digitIFS q A a) =
        ENNReal.ofReal (((q : ℝ) / (A.card : ℝ)) ^ k * (q : ℝ)) •
          volume.restrict (digitContraction q (a : ℕ) '' digitLevelSet q A k) := by
    rw [levelMeasure_def, show digitIFS q A a = digitContraction q (a : ℕ) from rfl,
      Measure.map_smul _ (measurable_digitContraction q (a : ℕ)).aemeasurable,
      map_digitContraction_restrict_volume hq_pos (a : ℕ) (digitLevelSet q A k),
      smul_smul, ← ENNReal.ofReal_mul (by positivity)]
  rw [smul_apply, smul_eq_mul, hmap_smul, smul_apply, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [pow_succ']
  field_simp [hqR.ne', hmR.ne']

private lemma digits_digitWordNat_subset {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) {k : ℕ} (w : Fin k → A) :
    ∀ d ∈ Nat.digits q (digitWordNat q (fun i ↦ (w i : ℕ))), d ∈ A := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsnoc : (fun i : Fin (k + 1) ↦ (w i : ℕ)) =
        Fin.snoc (fun i : Fin k ↦ (w i.castSucc : ℕ)) (w (Fin.last k) : ℕ) := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    rw [hsnoc, digitWordNat_snoc]
    set m := digitWordNat q (fun i : Fin k ↦ (w i.castSucc : ℕ))
    rw [show m * q + (w (Fin.last k) : ℕ) = (w (Fin.last k) : ℕ) + q * m by ring]
    rcases eq_or_ne m 0 with hz | hnz
    · rw [hz, mul_zero, add_zero]
      rcases eq_or_ne (w (Fin.last k) : ℕ) 0 with hw0 | hwnz
      · simp [hw0]
      · rw [Nat.digits_of_lt q _ hwnz (Finset.mem_range.mp (hA (w (Fin.last k)).2))]
        simp [(w (Fin.last k)).2]
    · rw [Nat.digits_add q hq _ _ (Finset.mem_range.mp (hA (w (Fin.last k)).2)) (Or.inr hnz)]
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact (w (Fin.last k)).2
      · exact ih (fun i ↦ w i.castSucc) d hd'

private lemma image_digitWordNat_eq_filter {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (k : ℕ) :
    Finset.univ.image (fun w : Fin k → A ↦ digitWordNat q (fun i ↦ (w i : ℕ))) =
      (Finset.range (q ^ k)).filter (fun j ↦ digitSeq q A j = 1) := by
  refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_) ?_
  · obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨digitWordNat_lt_pow_of_subset_range hA w,
      (digitSeq_eq_one_iff_digits hq h0 _).mpr (digits_digitWordNat_subset hq hA w)⟩
  · rw [Finset.card_image_of_injective _ (digitWordNat_injective_of_subset_range hA),
      Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    have hsum :
        ∑ j ∈ Finset.range (q ^ k), digitSeq q A j =
          ((Finset.range (q ^ k)).filter (fun j ↦ digitSeq q A j = 1)).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases digitSeq_eq_zero_or_one q A j with h | h <;> simp [h]
    rw [← hsum, sum_range_pow_digitSeq hq hA h0 k]

/-- **Bochner integral expansion of $\nu_{F,k}$**: for any continuous function
$g : \mathbb{R} \to E$ into a Banach space $E$,
$$\int_{\mathbb{R}} g(x)\,\mathrm{d}\nu_{F,k}(x)
  = |A|^{-k} \sum_{j=0}^{q^k - 1} f(j) \int_0^1 g\!\left(\frac{y + j}{q^k}\right)\mathrm{d}y.$$ -/
theorem integral_levelMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ} (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (k : ℕ)
    {g : ℝ → E} (hg : Continuous g) :
    ∫ x, g x ∂(levelMeasure q A k) =
      ((A.card : ℝ) ^ k)⁻¹ •
        ∑ j ∈ Finset.range (q ^ k),
          (digitSeq q A j : ℝ) • ∫ y in (0 : ℝ)..1, g ((y + (j : ℝ)) / (q : ℝ) ^ k) := by
  have hq_pos : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hq_pos) k
  have hrestrict :
      volume.restrict (digitLevelSet q A k) =
        ∑ w : Fin k → A, volume.restrict (digitCylinder q (fun i ↦ (w i : ℕ))) := by
    rw [digitLevelSet_eq_iUnion_digitCylinder hq_pos,
      Measure.restrict_iUnion_ae
        (fun _ _ hne ↦ volume_inter_digitCylinder_of_subset_range hA hne)
        (fun _ ↦ (measurableSet_digitCylinder q _).nullMeasurableSet),
      Measure.sum_fintype]
  have hcyl_int (m : ℕ) :
      ∫ x in Icc ((m : ℝ) / (q : ℝ) ^ k) (((m : ℝ) + 1) / (q : ℝ) ^ k), g x =
        ((q : ℝ) ^ k)⁻¹ • ∫ y in (0 : ℝ)..1, g ((y + (m : ℝ)) / (q : ℝ) ^ k) := by
    have hab : (m : ℝ) / (q : ℝ) ^ k ≤ ((m : ℝ) + 1) / (q : ℝ) ^ k :=
      div_le_div_of_nonneg_right (by linarith) hqR.le
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    have hcomp :=
      intervalIntegral.integral_comp_mul_add (f := g) (a := (0 : ℝ)) (b := 1)
        (c := ((q : ℝ) ^ k)⁻¹) (d := (m : ℝ) / (q : ℝ) ^ k) (inv_ne_zero hqR.ne')
    have heq_fn :
        (fun y : ℝ ↦ g (((q : ℝ) ^ k)⁻¹ * y + (m : ℝ) / (q : ℝ) ^ k)) =
          (fun y : ℝ ↦ g ((y + (m : ℝ)) / (q : ℝ) ^ k)) := by
      ext y; congr 1; field_simp [hqR.ne']
    have h0_pt :
        ((q : ℝ) ^ k)⁻¹ * (0 : ℝ) + (m : ℝ) / (q : ℝ) ^ k = (m : ℝ) / (q : ℝ) ^ k := by
      ring
    have h1_pt :
        ((q : ℝ) ^ k)⁻¹ * (1 : ℝ) + (m : ℝ) / (q : ℝ) ^ k =
          ((m : ℝ) + 1) / (q : ℝ) ^ k := by
      field_simp [hqR.ne']; ring
    rw [heq_fn, h0_pt, h1_pt, inv_inv] at hcomp
    rw [hcomp, smul_smul, inv_mul_cancel₀ hqR.ne', one_smul]
  rw [levelMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    hrestrict, integral_finsetSum_measure fun w _ ↦
      hg.continuousOn.integrableOn_compact (isCompact_digitCylinder q _)]
  simp_rw [digitCylinder_def, hcyl_int]
  have hscalar : ((q : ℝ) / (A.card : ℝ)) ^ k * ((q : ℝ) ^ k)⁻¹ = ((A.card : ℝ) ^ k)⁻¹ := by
    rw [div_pow]; field_simp [hqR.ne']
  rw [← Finset.smul_sum, smul_smul, hscalar]
  congr 1
  have himg := image_digitWordNat_eq_filter hq hA h0 k
  have hsum_img :
      ∑ w : Fin k → A,
          ∫ y in (0 : ℝ)..1,
            g ((y + (digitWordNat q (fun i ↦ (w i : ℕ)) : ℝ)) / (q : ℝ) ^ k) =
        ∑ j ∈ (Finset.range (q ^ k)).filter (fun j ↦ digitSeq q A j = 1),
          ∫ y in (0 : ℝ)..1, g ((y + (j : ℝ)) / (q : ℝ) ^ k) := by
    rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ digitWordNat_injective_of_subset_range hA h)]
  rw [hsum_img, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases digitSeq_eq_zero_or_one q A j with h | h <;> simp [h]

end LevelMeasures

/-! ### 2. Pure-Point Ghost Approximations $\mu_{f,k}$ -/

section GhostApproximations

/-- The $k$-th pure-point ghost approximation measure
$\mu_{f,k} = |A|^{-k} \sum_{j=0}^{q^k - 1} f(j) \delta_{j/q^k}$ on $\mathbb{R}$. -/
noncomputable def ghostApproxMeasure (q : ℕ) (A : Finset ℕ) (k : ℕ) : Measure ℝ :=
  ENNReal.ofReal (((A.card : ℝ) ^ k)⁻¹) •
    ∑ j ∈ Finset.range (q ^ k),
      ENNReal.ofReal (digitSeq q A j : ℝ) • Measure.dirac ((j : ℝ) / (q : ℝ) ^ k)

/-- Definitional unfolding of `ghostApproxMeasure`. -/
theorem ghostApproxMeasure_def (q : ℕ) (A : Finset ℕ) (k : ℕ) :
    ghostApproxMeasure q A k =
      ENNReal.ofReal (((A.card : ℝ) ^ k)⁻¹) •
        ∑ j ∈ Finset.range (q ^ k),
          ENNReal.ofReal (digitSeq q A j : ℝ) • Measure.dirac ((j : ℝ) / (q : ℝ) ^ k) :=
  rfl

/-- `ghostApproxMeasure q A k` assigns zero measure to $[0, 1)^c$ when $q > 0$. -/
theorem ghostApproxMeasure_compl_Ico {q : ℕ} (hq : 0 < q) (A : Finset ℕ) (k : ℕ) :
    ghostApproxMeasure q A k (Ico (0 : ℝ) 1)ᶜ = 0 := by
  have hqR : (0 : ℝ) < (q : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hq) k
  rw [ghostApproxMeasure_def, smul_apply, smul_eq_mul, finset_sum_measure_apply]
  suffices h0 :
      (∑ j ∈ Finset.range (q ^ k),
        (ENNReal.ofReal (digitSeq q A j : ℝ) • Measure.dirac ((j : ℝ) / (q : ℝ) ^ k))
          (Ico (0 : ℝ) 1)ᶜ) = 0 by
    rw [h0, mul_zero]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj_lt : (j : ℝ) < (q : ℝ) ^ k := by exact_mod_cast Finset.mem_range.mp hj
  have hmem : (j : ℝ) / (q : ℝ) ^ k ∈ Ico (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg j) hqR.le, (div_lt_one hqR).mpr hj_lt⟩
  simp [smul_apply, Measure.dirac_apply' _ measurableSet_Ico.compl, hmem]

/-- `ghostApproxMeasure q A k` is supported in $[0, 1]$ when $q > 0$. -/
theorem ghostApproxMeasure_compl_Icc {q : ℕ} (hq : 0 < q) (A : Finset ℕ) (k : ℕ) :
    ghostApproxMeasure q A k (Icc (0 : ℝ) 1)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.mpr Ico_subset_Icc_self)
    (ghostApproxMeasure_compl_Ico hq A k)

/-- Each pure-point ghost approximation `ghostApproxMeasure q A k` is a probability measure on
$\mathbb{R}$ when $q \ge 2$, $A \subseteq \{0, \ldots, q - 1\}$, and $0 \in A$. -/
theorem isProbabilityMeasure_ghostApproxMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (k : ℕ) :
    IsProbabilityMeasure (ghostApproxMeasure q A k) where
  measure_univ := by
    have hm_pos : (0 : ℝ) < (A.card : ℝ) ^ k :=
      pow_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0⟩)) k
    rw [ghostApproxMeasure_def, smul_apply, smul_eq_mul, finset_sum_measure_apply]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _), mul_one]
    have hsum :
        (∑ j ∈ Finset.range (q ^ k), ENNReal.ofReal (digitSeq q A j : ℝ)) =
          ENNReal.ofReal ((A.card : ℝ) ^ k) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Nat.cast_nonneg _)]
      congr 1
      exact_mod_cast sum_range_pow_digitSeq hq hA h0 k
    rw [hsum, ← ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le), inv_mul_cancel₀ hm_pos.ne',
      ENNReal.ofReal_one]

/-- The $k$-th ghost probability measure $\mu_{f,k} \in \mathrm{ProbabilityMeasure}\,\mathbb{R}$. -/
noncomputable def ghostProbMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (k : ℕ) : ProbabilityMeasure ℝ :=
  ⟨ghostApproxMeasure q A k, isProbabilityMeasure_ghostApproxMeasure hq hA h0 k⟩

@[simp, grind =]
theorem coe_ghostProbMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (k : ℕ) :
    (ghostProbMeasure hq hA h0 k : Measure ℝ) = ghostApproxMeasure q A k :=
  rfl

/-- **Bochner integral formula for $\mu_{f,k}$**: for any continuous function $g : \mathbb{R} \to E$
into a Banach space $E$,
$$\int_{\mathbb{R}} g(x)\,\mathrm{d}\mu_{f,k}(x)
  = |A|^{-k} \sum_{j=0}^{q^k - 1} f(j)\,g\!\left(\frac{j}{q^k}\right).$$ -/
theorem integral_ghostApproxMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (q : ℕ) (A : Finset ℕ) (k : ℕ) {g : ℝ → E} (hg : Continuous g) :
    ∫ x, g x ∂(ghostApproxMeasure q A k) =
      ((A.card : ℝ) ^ k)⁻¹ •
        ∑ j ∈ Finset.range (q ^ k),
          (digitSeq q A j : ℝ) • g ((j : ℝ) / (q : ℝ) ^ k) := by
  have hint (j : ℕ) :
      Integrable g (ENNReal.ofReal (digitSeq q A j : ℝ) • Measure.dirac ((j : ℝ) / (q : ℝ) ^ k)) :=
    (Integrable.of_bound hg.aestronglyMeasurable ‖g ((j : ℝ) / (q : ℝ) ^ k)‖
      ((ae_dirac_iff (hg.norm.measurable measurableSet_Iic)).mpr le_rfl)).smul_measure
      ENNReal.ofReal_ne_top
  rw [ghostApproxMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    integral_finsetSum_measure fun j _ ↦ hint j]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (Nat.cast_nonneg _), integral_dirac]

end GhostApproximations

/-! ### 3. Weak Convergence of $\nu_{F,k}$ and $\mu_{f,k}$ and Self-Similar Identification -/

section WeakLimits

/-- Multiplicative shift identity `digitSeq q A (q^d m + r) = digitSeq q A m * digitSeq q A r` for
`r < q^d`. -/
theorem digitSeq_pow_mul_add {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ} (h0 : 0 ∈ A)
    (d m : ℕ) {r : ℕ} (hr : r < q ^ d) :
    digitSeq q A (q ^ d * m + r) = digitSeq q A m * digitSeq q A r := by
  induction d generalizing r with
  | zero =>
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    simp [digitSeq_zero_of_ne_zero (show q ≠ 0 by omega)]
  | succ d ih =>
    have hq_pos : 0 < q := by omega
    have hdiv_lt : r / q < q ^ d :=
      (Nat.div_lt_iff_lt_mul hq_pos).mpr (by simpa [pow_succ] using hr)
    have hmod_lt : r % q < q := Nat.mod_lt r hq_pos
    have hdecomp : q ^ (d + 1) * m + r = q * (q ^ d * m + r / q) + r % q := by
      rw [pow_succ]; linarith [Nat.div_add_mod r q]
    have hr_decomp : r = q * (r / q) + r % q := (Nat.div_add_mod r q).symm
    rw [hdecomp, digitSeq_mul_add_eq_mul hq h0 _ hmod_lt, ih hdiv_lt]
    conv_rhs => rw [hr_decomp, digitSeq_mul_add_eq_mul hq h0 _ hmod_lt]
    ring

private lemma tendsto_integral_levelMeasure_sub_ghostApproxMeasure {q : ℕ} (hq : 2 ≤ q)
    {A : Finset ℕ} (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (g : ℝ →ᵇ ℝ) :
    Tendsto
      (fun k : ℕ ↦
        (∫ x, g x ∂(levelMeasure q A k)) - (∫ x, g x ∂(ghostApproxMeasure q A k)))
      atTop (𝓝 0) := by
  have hm_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0⟩)
  have hq_gt1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq_pos : (0 : ℝ) < q := zero_lt_one.trans hq_gt1
  have hunif : UniformContinuousOn g (Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous g.continuous.continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  have htend_pow : Tendsto (fun k : ℕ ↦ ((q : ℝ)⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq_pos.le) (inv_lt_one_of_one_lt₀ hq_gt1)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend_pow) δ hδ_pos
  refine ⟨K, fun k hk ↦ ?_⟩
  have hqk_pos : (0 : ℝ) < (q : ℝ) ^ k := pow_pos hq_pos k
  have hqk_inv_lt : ((q : ℝ) ^ k)⁻¹ < δ := by
    have hk' := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hq_pos.le) k),
      inv_pow] at hk'
    exact hk'
  rw [Real.dist_eq, sub_zero, integral_levelMeasure hq hA h0 k g.continuous,
    integral_ghostApproxMeasure q A k g.continuous]
  simp only [smul_eq_mul]
  rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hm_pos.le k)),
    ← Finset.sum_sub_distrib]
  have hterm_le (j : ℕ) (hj : j ∈ Finset.range (q ^ k)) :
      |(digitSeq q A j : ℝ) * (∫ y in (0 : ℝ)..1, g ((y + (j : ℝ)) / (q : ℝ) ^ k)) -
          (digitSeq q A j : ℝ) * g ((j : ℝ) / (q : ℝ) ^ k)| ≤
        (digitSeq q A j : ℝ) * (ε / 2) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hcont_shift : Continuous (fun y : ℝ ↦ g ((y + (j : ℝ)) / (q : ℝ) ^ k)) :=
      g.continuous.comp ((continuous_id.add continuous_const).div_const _)
    have hconst : g ((j : ℝ) / (q : ℝ) ^ k) =
        ∫ _ in (0 : ℝ)..1, g ((j : ℝ) / (q : ℝ) ^ k) := by simp
    rw [hconst, ← intervalIntegral.integral_sub
      (hcont_shift.intervalIntegrable 0 1) intervalIntegrable_const]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    have hpt :
        ∀ y ∈ Icc (0 : ℝ) 1,
          |g ((y + (j : ℝ)) / (q : ℝ) ^ k) - g ((j : ℝ) / (q : ℝ) ^ k)| ≤ ε / 2 := by
      intro y hy
      have hj_lt : (j : ℝ) < (q : ℝ) ^ k := by exact_mod_cast Finset.mem_range.mp hj
      have hj1 : (j : ℝ) + 1 ≤ (q : ℝ) ^ k := by
        exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
      have hu_mem : (y + (j : ℝ)) / (q : ℝ) ^ k ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hy.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) hqk_pos.le,
          (div_le_one hqk_pos).mpr (by linarith [hy.2, hj1])⟩
      have hv_mem : (j : ℝ) / (q : ℝ) ^ k ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg j) hqk_pos.le, (div_le_one hqk_pos).mpr (by linarith)⟩
      have hdist : dist ((y + (j : ℝ)) / (q : ℝ) ^ k) ((j : ℝ) / (q : ℝ) ^ k) < δ := by
        rw [Real.dist_eq]
        have hsub :
            (y + (j : ℝ)) / (q : ℝ) ^ k - (j : ℝ) / (q : ℝ) ^ k = y * ((q : ℝ) ^ k)⁻¹ := by
          field_simp [hqk_pos.ne']; ring
        rw [hsub, abs_mul, abs_of_nonneg hy.1, abs_of_pos (inv_pos.mpr hqk_pos)]
        exact (mul_le_of_le_one_left (inv_pos.mpr hqk_pos).le hy.2).trans_lt hqk_inv_lt
      exact (hδ _ hu_mem _ hv_mem hdist).le
    have hmono :=
      intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        ((hcont_shift.sub continuous_const).abs.intervalIntegrable 0 1)
        intervalIntegrable_const hpt
    simpa using hmono
  calc ((A.card : ℝ) ^ k)⁻¹ *
        |∑ j ∈ Finset.range (q ^ k),
          ((digitSeq q A j : ℝ) * (∫ y in (0 : ℝ)..1, g ((y + (j : ℝ)) / (q : ℝ) ^ k)) -
            (digitSeq q A j : ℝ) * g ((j : ℝ) / (q : ℝ) ^ k))|
      ≤ ((A.card : ℝ) ^ k)⁻¹ *
          ∑ j ∈ Finset.range (q ^ k),
            |(digitSeq q A j : ℝ) * (∫ y in (0 : ℝ)..1, g ((y + (j : ℝ)) / (q : ℝ) ^ k)) -
              (digitSeq q A j : ℝ) * g ((j : ℝ) / (q : ℝ) ^ k)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ ((A.card : ℝ) ^ k)⁻¹ * ∑ j ∈ Finset.range (q ^ k), (digitSeq q A j : ℝ) * (ε / 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
    _ = ((A.card : ℝ) ^ k)⁻¹ * ((A.card : ℝ) ^ k * (ε / 2)) := by
        rw [← Finset.sum_mul]
        congr 2
        exact_mod_cast sum_range_pow_digitSeq hq hA h0 k
    _ = ε / 2 := by field_simp [pow_ne_zero k hm_pos.ne']
    _ < ε := half_lt_self hε

private lemma cauchySeq_integral_ghostApproxMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (g : ℝ →ᵇ ℝ) :
    CauchySeq (fun k : ℕ ↦ ∫ x, g x ∂(ghostApproxMeasure q A k)) := by
  have hm_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0⟩)
  have hq_gt1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq_pos : (0 : ℝ) < q := zero_lt_one.trans hq_gt1
  have hunif : UniformContinuousOn g (Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous g.continuous.continuousOn
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  have htend_pow : Tendsto (fun k : ℕ ↦ ((q : ℝ)⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq_pos.le) (inv_lt_one_of_one_lt₀ hq_gt1)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend_pow) δ hδ_pos
  refine ⟨K, fun k' hk' ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk'
  have hqk_pos : (0 : ℝ) < (q : ℝ) ^ K := pow_pos hq_pos K
  have hqd_pos : (0 : ℝ) < (q : ℝ) ^ d := pow_pos hq_pos d
  have hqkd_pos : (0 : ℝ) < (q : ℝ) ^ (K + d) := pow_pos hq_pos (K + d)
  have hqk_inv_lt : ((q : ℝ) ^ K)⁻¹ < δ := by
    have hk' := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hq_pos.le) K),
      inv_pow] at hk'
    exact hk'
  have hsum_split :
      (∑ n ∈ Finset.range (q ^ (K + d)),
          (digitSeq q A n : ℝ) * g ((n : ℝ) / (q : ℝ) ^ (K + d))) =
        ∑ m ∈ Finset.range (q ^ K), ∑ r ∈ Finset.range (q ^ d),
          (digitSeq q A m : ℝ) * (digitSeq q A r : ℝ) *
            g (((q ^ d * m + r : ℕ) : ℝ) / (q : ℝ) ^ (K + d)) := by
    rw [pow_add, mul_comm ((q : ℕ) ^ K) ((q : ℕ) ^ d)]
    have hrange (M N : ℕ) (φ : ℕ → ℝ) :
        ∑ n ∈ Finset.range (N * M), φ n =
          ∑ m ∈ Finset.range M, ∑ r ∈ Finset.range N, φ (N * m + r) := by
      induction M with
      | zero => simp
      | succ M ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    rw [hrange]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r hr ↦ ?_
    rw [digitSeq_pow_mul_add hq h0 d m (Finset.mem_range.mp hr)]
    push_cast
    rfl
  rw [Real.dist_eq, integral_ghostApproxMeasure q A (K + d) g.continuous,
    integral_ghostApproxMeasure q A K g.continuous]
  simp only [smul_eq_mul]
  have houter_diff :
      ((A.card : ℝ) ^ (K + d))⁻¹ *
          (∑ n ∈ Finset.range (q ^ (K + d)),
            (digitSeq q A n : ℝ) * g ((n : ℝ) / (q : ℝ) ^ (K + d))) -
        ((A.card : ℝ) ^ K)⁻¹ *
          (∑ m ∈ Finset.range (q ^ K),
            (digitSeq q A m : ℝ) * g ((m : ℝ) / (q : ℝ) ^ K)) =
      ((A.card : ℝ) ^ K)⁻¹ *
        ∑ m ∈ Finset.range (q ^ K),
          (digitSeq q A m : ℝ) *
            (((A.card : ℝ) ^ d)⁻¹ *
              ∑ r ∈ Finset.range (q ^ d),
                (digitSeq q A r : ℝ) *
                  (g (((q ^ d * m + r : ℕ) : ℝ) / (q : ℝ) ^ (K + d)) -
                    g ((m : ℝ) / (q : ℝ) ^ K))) := by
    rw [hsum_split, pow_add, mul_inv, mul_assoc, Finset.mul_sum, ← mul_sub,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hs : ∑ r ∈ Finset.range (q ^ d), (digitSeq q A r : ℝ) = (A.card : ℝ) ^ d := by
      exact_mod_cast sum_range_pow_digitSeq hq hA h0 d
    have hcard_d :
        ((A.card : ℝ) ^ d)⁻¹ * ∑ r ∈ Finset.range (q ^ d), (digitSeq q A r : ℝ) = 1 := by
      rw [hs, inv_mul_cancel₀ (pow_ne_zero d hm_pos.ne')]
    have h1 :
        ((A.card : ℝ) ^ d)⁻¹ *
            ∑ r ∈ Finset.range (q ^ d),
              (digitSeq q A m : ℝ) * (digitSeq q A r : ℝ) *
                g (((q ^ d * m + r : ℕ) : ℝ) / (q : ℝ) ^ (K + d)) =
          (digitSeq q A m : ℝ) *
            (((A.card : ℝ) ^ d)⁻¹ *
              ∑ r ∈ Finset.range (q ^ d),
                (digitSeq q A r : ℝ) *
                  g (((q ^ d * m + r : ℕ) : ℝ) / (q : ℝ) ^ (K + d))) := by
      rw [← mul_assoc, mul_comm ((digitSeq q A m : ℝ)), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    have h2 :
        (digitSeq q A m : ℝ) * g ((m : ℝ) / (q : ℝ) ^ K) =
          (digitSeq q A m : ℝ) *
            (((A.card : ℝ) ^ d)⁻¹ *
              ∑ r ∈ Finset.range (q ^ d),
                (digitSeq q A r : ℝ) * g ((m : ℝ) / (q : ℝ) ^ K)) := by
      rw [← Finset.sum_mul, ← mul_assoc _ _ (g _), hcard_d, one_mul]
    rw [h1, h2, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 2
    exact Finset.sum_congr rfl fun r _ ↦ (mul_sub _ _ _).symm
  rw [houter_diff, abs_mul, abs_of_nonneg (by positivity)]
  have hbound_m (m : ℕ) (hm : m ∈ Finset.range (q ^ K)) :
      |(digitSeq q A m : ℝ) *
          (((A.card : ℝ) ^ d)⁻¹ *
            ∑ r ∈ Finset.range (q ^ d),
              (digitSeq q A r : ℝ) *
                (g (((q ^ d * m + r : ℕ) : ℝ) / (q : ℝ) ^ (K + d)) -
                  g ((m : ℝ) / (q : ℝ) ^ K)))| ≤
        (digitSeq q A m : ℝ) * (ε / 2) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hbound_r (r : ℕ) (hr : r ∈ Finset.range (q ^ d)) :
        |(digitSeq q A r : ℝ) *
            (g (((q ^ d * m + r : ℕ) : ℝ) / (q : ℝ) ^ (K + d)) -
              g ((m : ℝ) / (q : ℝ) ^ K))| ≤
          (digitSeq q A r : ℝ) * (ε / 2) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hm_lt : (m : ℝ) < (q : ℝ) ^ K := by exact_mod_cast Finset.mem_range.mp hm
      have hr_lt : (r : ℝ) < (q : ℝ) ^ d := by exact_mod_cast Finset.mem_range.mp hr
      have hnum_lt : (((q ^ d * m + r : ℕ) : ℝ)) < (q : ℝ) ^ (K + d) := by
        exact_mod_cast (show q ^ d * m + r < q ^ (K + d) by
          rw [pow_add, mul_comm (q ^ K)]
          nlinarith [Finset.mem_range.mp hm, Finset.mem_range.mp hr])
      have hu_mem : (((q ^ d * m + r : ℕ) : ℝ)) / (q : ℝ) ^ (K + d) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hqkd_pos.le, (div_le_one hqkd_pos).mpr hnum_lt.le⟩
      have hv_mem : (m : ℝ) / (q : ℝ) ^ K ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hqk_pos.le, (div_le_one hqk_pos).mpr hm_lt.le⟩
      have hdist :
          dist (((q ^ d * m + r : ℕ) : ℝ) / (q : ℝ) ^ (K + d)) ((m : ℝ) / (q : ℝ) ^ K) < δ := by
        rw [Real.dist_eq]
        have hsub :
            (((q ^ d * m + r : ℕ) : ℝ)) / (q : ℝ) ^ (K + d) - (m : ℝ) / (q : ℝ) ^ K =
              (r : ℝ) / (q : ℝ) ^ (K + d) := by
          push_cast; rw [pow_add]; field_simp [hqk_pos.ne', hqd_pos.ne']; ring
        rw [hsub, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hqkd_pos.le), pow_add,
          mul_comm ((q : ℝ) ^ K) ((q : ℝ) ^ d), ← div_div, div_lt_iff₀ hqk_pos]
        calc (r : ℝ) / (q : ℝ) ^ d < 1 := (div_lt_one hqd_pos).mpr hr_lt
          _ < δ * (q : ℝ) ^ K := by rwa [← inv_lt_iff_one_lt_mul₀ hqk_pos]
      exact (hδ _ hu_mem _ hv_mem hdist).le
    calc ((A.card : ℝ) ^ d)⁻¹ *
          |∑ r ∈ Finset.range (q ^ d),
            (digitSeq q A r : ℝ) *
              (g (((q ^ d * m + r : ℕ) : ℝ) / (q : ℝ) ^ (K + d)) -
                g ((m : ℝ) / (q : ℝ) ^ K))|
        ≤ ((A.card : ℝ) ^ d)⁻¹ *
            ∑ r ∈ Finset.range (q ^ d),
              |(digitSeq q A r : ℝ) *
                (g (((q ^ d * m + r : ℕ) : ℝ) / (q : ℝ) ^ (K + d)) -
                  g ((m : ℝ) / (q : ℝ) ^ K))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ ((A.card : ℝ) ^ d)⁻¹ * ∑ r ∈ Finset.range (q ^ d), (digitSeq q A r : ℝ) * (ε / 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbound_r) (by positivity)
      _ = ε / 2 := by
          rw [← Finset.sum_mul]
          have hs : ∑ r ∈ Finset.range (q ^ d), (digitSeq q A r : ℝ) = (A.card : ℝ) ^ d := by
            exact_mod_cast sum_range_pow_digitSeq hq hA h0 d
          rw [hs]; field_simp [pow_ne_zero d hm_pos.ne']
  calc ((A.card : ℝ) ^ K)⁻¹ *
        |∑ m ∈ Finset.range (q ^ K),
          (digitSeq q A m : ℝ) *
            (((A.card : ℝ) ^ d)⁻¹ *
              ∑ r ∈ Finset.range (q ^ d),
                (digitSeq q A r : ℝ) *
                  (g (((q ^ d * m + r : ℕ) : ℝ) / (q : ℝ) ^ (K + d)) -
                    g ((m : ℝ) / (q : ℝ) ^ K)))|
      ≤ ((A.card : ℝ) ^ K)⁻¹ *
          ∑ m ∈ Finset.range (q ^ K),
            |(digitSeq q A m : ℝ) *
              (((A.card : ℝ) ^ d)⁻¹ *
                ∑ r ∈ Finset.range (q ^ d),
                  (digitSeq q A r : ℝ) *
                    (g (((q ^ d * m + r : ℕ) : ℝ) / (q : ℝ) ^ (K + d)) -
                      g ((m : ℝ) / (q : ℝ) ^ K)))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ ((A.card : ℝ) ^ K)⁻¹ * ∑ m ∈ Finset.range (q ^ K), (digitSeq q A m : ℝ) * (ε / 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbound_m) (by positivity)
    _ = ε / 2 := by
        rw [← Finset.sum_mul]
        have hs : ∑ m ∈ Finset.range (q ^ K), (digitSeq q A m : ℝ) = (A.card : ℝ) ^ K := by
          exact_mod_cast sum_range_pow_digitSeq hq hA h0 K
        rw [hs]; field_simp [pow_ne_zero K hm_pos.ne']
    _ < ε := half_lt_self hε

private theorem exists_tendsto_ghostProbMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    ∃ μ : ProbabilityMeasure ℝ,
      Tendsto (ghostProbMeasure hq hA h0) atTop (𝓝 μ) := by
  have hq_pos : 0 < q := by omega
  let S : Set (ProbabilityMeasure ℝ) :=
    {μ : ProbabilityMeasure ℝ | ∀ _ : ℕ, μ (Icc (0 : ℝ) 1)ᶜ ≤ 0}
  have hS_comp : IsCompact S :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      tendsto_const_nhds (fun _ ↦ isCompact_Icc) (Or.inr monotone_const)
  have hmem_S : ∀ᶠ k in atTop, ghostProbMeasure hq hA h0 k ∈ S :=
    Eventually.of_forall fun k _ ↦ by
      have h0' := ghostApproxMeasure_compl_Icc hq_pos A k
      exact nonpos_iff_eq_zero.mpr
        ((ENNReal.toNNReal_eq_zero_iff _).mpr (Or.inl h0'))
  obtain ⟨μ, -, hcl⟩ := hS_comp.exists_clusterPt
    (show Filter.map (ghostProbMeasure hq hA h0) atTop ≤ Filter.principal S from
      Filter.le_principal_iff.mpr hmem_S)
  refine ⟨μ, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g ↦ ?_⟩
  have hcont_g : Continuous (fun ν : ProbabilityMeasure ℝ ↦ ∫ x, g x ∂(ν : Measure ℝ)) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction g
  have hcl_g :
      MapClusterPt (∫ x, g x ∂(μ : Measure ℝ)) atTop
        (fun k ↦ ∫ x, g x ∂(ghostApproxMeasure q A k)) :=
    hcl.map hcont_g.continuousAt tendsto_map
  obtain ⟨L, hL⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_integral_ghostApproxMeasure hq hA h0 g)
  have hne : (𝓝 (∫ x, g x ∂(μ : Measure ℝ)) ⊓ 𝓝 L).NeBot :=
    hcl_g.neBot.mono (inf_le_inf_left _ hL)
  rwa [eq_of_nhds_neBot hne]

private instance instNonemptyProbabilityMeasureReal : Nonempty (ProbabilityMeasure ℝ) :=
  ⟨⟨Measure.dirac 0, inferInstance⟩⟩

/-- Bundled ghost probability measure $\mu_f \in \mathrm{ProbabilityMeasure}\,\mathbb{R}$, defined
as the weak limit of `ghostProbMeasure hq hA h0`. -/
noncomputable def ghostProbMeasureLimit {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) : ProbabilityMeasure ℝ :=
  limUnder atTop (ghostProbMeasure hq hA h0)

/-- **Ghost measure $\mu_f$** of the missing-digit automatic sequence $f = \mathrm{digitSeq}(q, A)$
on $\mathbb{R}$, defined as the weak limit of the pure-point approximations $\mu_{f,k}$ when
$q \ge 2$, $A \subseteq \{0, \ldots, q - 1\}$, and $0 \in A$ (and $0$ otherwise). -/
noncomputable def ghostMeasure (q : ℕ) (A : Finset ℕ) : Measure ℝ :=
  @dite (Measure ℝ) (2 ≤ q ∧ A ⊆ Finset.range q ∧ 0 ∈ A) (Classical.propDecidable _)
    (fun h ↦ (ghostProbMeasureLimit h.1 h.2.1 h.2.2 : Measure ℝ))
    (fun _ ↦ 0)

/-- Unfolding of `ghostMeasure` in the valid missing-digit regime. -/
@[simp, grind =]
theorem coe_ghostProbMeasureLimit {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    (ghostProbMeasureLimit hq hA h0 : Measure ℝ) = ghostMeasure q A := by
  rw [ghostMeasure, dite_eq_left ⟨hq, hA, h0⟩]

/-- `ghostMeasure q A` is a Borel probability measure on $\mathbb{R}$ when $q \ge 2$,
$A \subseteq \{0, \ldots, q - 1\}$, and $0 \in A$. -/
theorem isProbabilityMeasure_ghostMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    IsProbabilityMeasure (ghostMeasure q A) := by
  rw [← coe_ghostProbMeasureLimit hq hA h0]
  exact (ghostProbMeasureLimit hq hA h0).prop

/-- The pure-point approximations `ghostProbMeasure hq hA h0 k` converge weakly in
`ProbabilityMeasure ℝ` to `ghostProbMeasureLimit hq hA h0`. -/
theorem tendsto_ghostProbMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    Tendsto (ghostProbMeasure hq hA h0) atTop (𝓝 (ghostProbMeasureLimit hq hA h0)) :=
  tendsto_nhds_limUnder (exists_tendsto_ghostProbMeasure hq hA h0)

private theorem exists_tendsto_levelProbMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    ∃ ν : ProbabilityMeasure ℝ,
      Tendsto (levelProbMeasure hq hA h0) atTop (𝓝 ν) := by
  refine ⟨ghostProbMeasureLimit hq hA h0, ?_⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  have hghost := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_ghostProbMeasure hq hA h0)) g
  have hdiff := tendsto_integral_levelMeasure_sub_ghostApproxMeasure hq hA h0 g
  simpa using hdiff.add hghost

/-- Bundled standard fractal mass distribution
$\nu_F \in \mathrm{ProbabilityMeasure}\,\mathbb{R}$, defined as the weak limit of
`levelProbMeasure hq hA h0`. -/
noncomputable def fractalProbMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) : ProbabilityMeasure ℝ :=
  limUnder atTop (levelProbMeasure hq hA h0)

/-- **Standard fractal mass distribution $\nu_F$** supported on the missing-digit attractor $F$,
defined as the weak limit of the level-set measures $\nu_{F,k}$ when $q \ge 2$,
$A \subseteq \{0, \ldots, q - 1\}$, and $0 \in A$ (and $0$ otherwise). -/
noncomputable def fractalMassDist (q : ℕ) (A : Finset ℕ) : Measure ℝ :=
  @dite (Measure ℝ) (2 ≤ q ∧ A ⊆ Finset.range q ∧ 0 ∈ A) (Classical.propDecidable _)
    (fun h ↦ (fractalProbMeasure h.1 h.2.1 h.2.2 : Measure ℝ))
    (fun _ ↦ 0)

/-- Unfolding of `fractalMassDist` in the valid missing-digit regime. -/
@[simp, grind =]
theorem coe_fractalProbMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    (fractalProbMeasure hq hA h0 : Measure ℝ) = fractalMassDist q A := by
  rw [fractalMassDist, dite_eq_left ⟨hq, hA, h0⟩]

/-- `fractalMassDist q A` is a Borel probability measure on $\mathbb{R}$ when $q \ge 2$,
$A \subseteq \{0, \ldots, q - 1\}$, and $0 \in A$. -/
theorem isProbabilityMeasure_fractalMassDist {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    IsProbabilityMeasure (fractalMassDist q A) := by
  rw [← coe_fractalProbMeasure hq hA h0]
  exact (fractalProbMeasure hq hA h0).prop

/-- The level-set measures `levelProbMeasure hq hA h0 k` converge weakly in
`ProbabilityMeasure ℝ` to `fractalProbMeasure hq hA h0`. -/
theorem tendsto_levelProbMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    Tendsto (levelProbMeasure hq hA h0) atTop (𝓝 (fractalProbMeasure hq hA h0)) :=
  tendsto_nhds_limUnder (exists_tendsto_levelProbMeasure hq hA h0)

/-- Self-similarity equation $\nu_F = \sum_{a \in A} |A|^{-1} (S_a)_* \nu_F$ for
`fractalMassDist`. -/
theorem fractalMassDist_eq_sum_map {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    fractalMassDist q A =
      ∑ a : A, ENNReal.ofReal ((A.card : ℝ)⁻¹) •
        (fractalMassDist q A).map (digitIFS q A a) := by
  have hm_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0⟩)
  have hprob_rhs :
      IsProbabilityMeasure
        (∑ a : A, ENNReal.ofReal ((A.card : ℝ)⁻¹) •
          (fractalMassDist q A).map (digitIFS q A a)) := by
    have _ := isProbabilityMeasure_fractalMassDist hq hA h0
    refine ⟨?_⟩
    rw [finset_sum_measure_apply]
    have hterm (a : A) :
        (ENNReal.ofReal ((A.card : ℝ)⁻¹) • (fractalMassDist q A).map (digitIFS q A a)) univ =
          ENNReal.ofReal ((A.card : ℝ)⁻¹) := by
      rw [smul_apply, smul_eq_mul, show digitIFS q A a = digitContraction q (a : ℕ) from rfl,
        Measure.map_apply (continuous_digitContraction q (a : ℕ)).measurable MeasurableSet.univ,
        preimage_univ, measure_univ, mul_one]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      mul_inv_cancel₀ hm_pos.ne', ENNReal.ofReal_one]
  let νR : ProbabilityMeasure ℝ :=
    ⟨∑ a : A, ENNReal.ofReal ((A.card : ℝ)⁻¹) • (fractalMassDist q A).map (digitIFS q A a),
      hprob_rhs⟩
  suffices hsub : fractalProbMeasure hq hA h0 = νR by
    simpa [νR] using congrArg (fun μ : ProbabilityMeasure ℝ ↦ (μ : Measure ℝ)) hsub
  suffices htend : Tendsto (fun _ : ℕ ↦ fractalProbMeasure hq hA h0) atTop (𝓝 νR) by
    exact tendsto_const_nhds_iff.mp htend
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  rw [tendsto_const_nhds_iff]
  have hlhs := ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_levelProbMeasure hq hA h0)) g).comp (tendsto_add_atTop_nat 1)
  have hrhs_fn (k : ℕ) :
      ∫ x, g x ∂(levelMeasure q A (k + 1)) =
        ∑ a : A, (A.card : ℝ)⁻¹ *
          ∫ x, g x ∂((levelProbMeasure hq hA h0 k).map (digitIFS q A a) : Measure ℝ) := by
    rw [levelMeasure_succ_eq_sum_map hq hA h0 k,
      integral_finsetSum_measure fun a _ ↦ by
        have _ : IsProbabilityMeasure ((levelMeasure q A k).map (digitIFS q A a)) :=
          (Measure.isProbabilityMeasure_map_iff
            (measurable_digitContraction q (a : ℕ)).aemeasurable).mpr
            (isProbabilityMeasure_levelMeasure hq hA h0 k)
        exact (g.integrable _).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    rfl
  have hrhs_lim :
      Tendsto
        (fun k : ℕ ↦ ∑ a : A, (A.card : ℝ)⁻¹ *
          ∫ x, g x ∂((levelProbMeasure hq hA h0 k).map (digitIFS q A a) : Measure ℝ))
        atTop
        (𝓝 (∑ a : A, (A.card : ℝ)⁻¹ *
          ∫ x, g x ∂((fractalProbMeasure hq hA h0).map (digitIFS q A a) : Measure ℝ))) := by
    have hterm_lim (a : A) :
        Tendsto
          (fun k : ℕ ↦ (A.card : ℝ)⁻¹ *
            ∫ x, g x ∂((levelProbMeasure hq hA h0 k).map (digitIFS q A a) : Measure ℝ))
          atTop
          (𝓝 ((A.card : ℝ)⁻¹ *
            ∫ x, g x ∂((fractalProbMeasure hq hA h0).map (digitIFS q A a) : Measure ℝ))) := by
      refine Tendsto.const_mul _ ?_
      have hmap_tend :=
        ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
          (tendsto_levelProbMeasure hq hA h0) (continuous_digitContraction q (a : ℕ))
      exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hmap_tend) g
    suffices hfin : ∀ s : Finset A,
        Tendsto
          (fun k : ℕ ↦ ∑ a ∈ s, (A.card : ℝ)⁻¹ *
            ∫ x, g x ∂((levelProbMeasure hq hA h0 k).map (digitIFS q A a) : Measure ℝ))
          atTop
          (𝓝 (∑ a ∈ s, (A.card : ℝ)⁻¹ *
            ∫ x, g x ∂((fractalProbMeasure hq hA h0).map (digitIFS q A a) : Measure ℝ))) from
      hfin Finset.univ
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      exact (hterm_lim a).add ih
  have hνR_int :
      ∫ x, g x ∂(νR : Measure ℝ) =
        ∑ a : A, (A.card : ℝ)⁻¹ *
          ∫ x, g x ∂((fractalProbMeasure hq hA h0).map (digitIFS q A a) : Measure ℝ) := by
    change ∫ x, g x ∂(∑ a : A, ENNReal.ofReal ((A.card : ℝ)⁻¹) •
      (fractalMassDist q A).map (digitIFS q A a)) = _
    rw [integral_finsetSum_measure fun a _ ↦ by
      have _ : IsProbabilityMeasure ((fractalMassDist q A).map (digitIFS q A a)) :=
        (Measure.isProbabilityMeasure_map_iff
          (measurable_digitContraction q (a : ℕ)).aemeasurable).mpr
          (isProbabilityMeasure_fractalMassDist hq hA h0)
      exact (g.integrable _).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      ← coe_fractalProbMeasure hq hA h0]
    rfl
  rw [hνR_int]
  have hlhs' :
      Tendsto (fun k : ℕ ↦ ∫ x, g x ∂(levelMeasure q A (k + 1))) atTop
        (𝓝 (∫ x, g x ∂(fractalProbMeasure hq hA h0 : Measure ℝ))) := hlhs
  rw [funext hrhs_fn] at hlhs'
  exact tendsto_nhds_unique hlhs' hrhs_lim

/-- **Identification with the canonical Hutchinson self-similar measure**: for $q \ge 2$,
$A \subseteq \{0, \ldots, q - 1\}$, and $0 \in A$, `fractalMassDist q A` coincides with
`Dynamics.naturalSelfSimilarMeasure (digitIFS q A) (fun _ ↦ (q : ℝ)⁻¹) (Real.logb q A.card)`. -/
theorem fractalMassDist_eq_naturalSelfSimilarMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    fractalMassDist q A =
      Dynamics.naturalSelfSimilarMeasure (digitIFS q A)
        (fun _ ↦ (q : ℝ)⁻¹) (Real.logb q A.card) := by
  have _ : Nonempty A := ⟨⟨0, h0⟩⟩
  have _ := isProbabilityMeasure_fractalMassDist hq hA h0
  have hqR_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqR_ne1 : (q : ℝ) ≠ 1 := by exact_mod_cast (by omega : q ≠ 1)
  have hmR_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0⟩)
  have hrpow : ((q : ℝ)⁻¹) ^ Real.logb q A.card = (A.card : ℝ)⁻¹ := by
    rw [Real.inv_rpow hqR_pos.le, Real.rpow_logb hqR_pos hqR_ne1 hmR_pos]
  have hdim : (∑ _a : A, ((q : ℝ)⁻¹) ^ Real.logb q A.card) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, hrpow,
      mul_inv_cancel₀ hmR_pos.ne']
  refine Dynamics.eq_naturalSelfSimilarMeasure_of_eq_sum_map
    (isContractingSimilarity_digitIFS hq A) hdim ?_
  simp_rw [hrpow]
  exact fractalMassDist_eq_sum_map hq hA h0

/-- The fractal mass distribution $\nu_F$ assigns zero measure to the complement of $F$. -/
theorem fractalMassDist_compl_missingDigitSet {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    fractalMassDist q A (missingDigitSet q A)ᶜ = 0 := by
  have _ : Nonempty A := ⟨⟨0, h0⟩⟩
  have hsim := isContractingSimilarity_digitIFS hq A
  have hattr_eq :
      ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) =
        missingDigitSet q A := by
    rw [Dynamics.IsHyperbolicIFSWith.attractor_eq, missingDigitSet_eq_attractor hq hA]
  rw [fractalMassDist_eq_naturalSelfSimilarMeasure hq hA h0, ← hattr_eq]
  exact Dynamics.naturalSelfSimilarMeasure_attractor_compl hsim (Real.logb q A.card)

/-- The fractal mass distribution $\nu_F$ is supported on $F$: $\nu_F(F) = 1$. -/
theorem fractalMassDist_missingDigitSet {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    fractalMassDist q A (missingDigitSet q A) = 1 := by
  have _ := isProbabilityMeasure_fractalMassDist hq hA h0
  have htot := measure_add_measure_compl
    (μ := fractalMassDist q A) (measurableSet_missingDigitSet q A)
  rw [fractalMassDist_compl_missingDigitSet hq hA h0, add_zero, measure_univ] at htot
  exact htot

/-- When $q \ge 2$, $A \subseteq \{0, \ldots, q - 1\}$, $0 \in A$, and $2 \le |A|$, the fractal
mass distribution $\nu_F$ is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_fractalMassDist {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (hcard : 2 ≤ A.card) :
    NullSingletonClass (fractalMassDist q A) := by
  have _ : Nonempty A := ⟨⟨0, h0⟩⟩
  have hqR_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqR_ne1 : (q : ℝ) ≠ 1 := by exact_mod_cast (by omega : q ≠ 1)
  have hmR_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0⟩)
  have hs0 : 0 < Real.logb q A.card :=
    Real.logb_pos (by exact_mod_cast hq) (by exact_mod_cast hcard)
  have hdim : (∑ _a : A, ((q : ℝ)⁻¹) ^ Real.logb q A.card) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      Real.inv_rpow hqR_pos.le, Real.rpow_logb hqR_pos hqR_ne1 hmR_pos,
      mul_inv_cancel₀ hmR_pos.ne']
  rw [fractalMassDist_eq_naturalSelfSimilarMeasure hq hA h0]
  exact Dynamics.nullSingletonClass_naturalSelfSimilarMeasure
    (isContractingSimilarity_digitIFS hq A)
    (fun a ↦ mapsTo_digitContraction_Icc (Finset.mem_range.mp (hA a.2)))
    hs0 hdim (satisfiesOSC_digitIFS hA)

/-- When $q \ge 2$, $A \subseteq \{0, \ldots, q - 1\}$, $0 \in A$, and $|A| < q$, the fractal mass
distribution $\nu_F$ and Lebesgue measure `volume` are mutually singular. -/
theorem mutuallySingular_fractalMassDist_volume {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (hcard : A.card < q) :
    Measure.MutuallySingular (fractalMassDist q A) volume :=
  ⟨(missingDigitSet q A)ᶜ, (measurableSet_missingDigitSet q A).compl,
    fractalMassDist_compl_missingDigitSet hq hA h0,
    by rw [compl_compl]; exact volume_missingDigitSet_eq_zero hq hA hcard⟩

end WeakLimits

end Papers.arxiv_2011_10722
