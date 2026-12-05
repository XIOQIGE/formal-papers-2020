module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Tzamos, Emmanouil-Vasileios
   Vlatakis-Gkaragkounis, Ilias Zadik, "Optimal Private Median Estimation under Minimal
   Distributional Assumptions", arXiv:2011.06202v1, https://arxiv.org/abs/2011.06202. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2011_06202.Defs

import PaperLib.InformationTheory.DifferentialPrivacy.GroupPrivacy
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.Statistics.Nonparametric.MinimaxLowerBound
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Minimax and Private Sample-Complexity Lower Bounds (`arXiv:2011.06202v1`)

Formalization of the non-private statistical lower bound, the local and global pure
`ε`-differentially private lower bounds, and the combined minimax sample-complexity lower bound
over `(L, R, r)`-admissible distributions.

## Main declarations

- `Papers.arxiv_2011_06202.propLB1_pinsker`, `Papers.arxiv_2011_06202.propLB1_log`:
  non-private Pinsker and Bretagnolle–Huber sample-complexity lower bounds.
- `Papers.arxiv_2011_06202.propLB2_exact`, `Papers.arxiv_2011_06202.propLB2_of_le`:
  local pure `ε`-DP sample-complexity lower bounds via Hamming-coupled shift distributions.
- `Papers.arxiv_2011_06202.propLB3`, `Papers.arxiv_2011_06202.propLB3_of_le`:
  global pure `ε`-DP sample-complexity lower bounds via Markov conditioning on a packing.
- `Papers.arxiv_2011_06202.minimaxRisk_le_implies_sample_ge`,
  `Papers.arxiv_2011_06202.minimax_sampleComplexity_lower_bound`:
  combined minimax risk and sample-complexity lower bounds.

## Source correspondence

Formalized from `arXiv:2011.06202v1`:
- `Proposition 3.7` (`MainStatistical.tex:108-110`, `AppendixMedian.tex:329-353`):
  `propLB1_pinsker`, `propLB1_log`.
- `Proposition 3.8` (`MainStatistical.tex:114-117`, `AppendixMedian.tex:360-375`):
  `propLB2_exact`, `propLB2_of_le`.
- `Proposition 3.9` (`MainStatistical.tex:123-126`, `AppendixMedian.tex:379-404`):
  `propLB3`, `propLB3_of_le`.
- `Theorem 3.1` (`MainStatistical.tex:19-24`):
  `minimaxRisk_le_implies_sample_ge`, `minimax_sampleComplexity_lower_bound`.

## Formalization notes

- `AppendixMedian.tex:346` omits mass on `(r, m + r]` in its Bernoulli-mixture witness for
  `Proposition 3.7`; `propLB1_pinsker` and `propLB1_log` repair this using two-piece admissible
  densities on `[-α - r, α + r]` with two outer atoms.
- `AppendixMedian.tex:367, 397` treat coupled output events as independent of the coupling;
  `propLB2_exact` uses `w * (1 - q) ≥ w - q` and `propLB3` uses Markov conditioning on the
  number of shifted coordinates.
- `Proposition 3.9` holds with a universal constant under `2 * α < R ∨ β ≤ 1 / 4`, and for all
  `0 < β ≤ β₀ < 1 / 2` with a `β₀`-dependent constant (`propLB3_of_le`).
-/

public section

open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2011_06202

/-! ### Common Atom-plus-Density Carriers, Binding Integrals, and Coupling -/

section AtomDensityHelpers

private noncomputable def atomDensityDist (M aL aR : ℝ) (g : ℝ → ℝ) : Measure ℝ :=
  ENNReal.ofReal aL • Measure.dirac (-M) + ENNReal.ofReal aR • Measure.dirac M +
    volume.withDensity fun x ↦ ENNReal.ofReal (g x)

private lemma setLIntegral_ofReal_const_on {T : Set ℝ} (hT : MeasurableSet T)
    {f : ℝ → ℝ} {c : ℝ} (hf : ∀ x ∈ T, f x = c) :
    ∫⁻ x in T, ENNReal.ofReal (f x) ∂volume = ENNReal.ofReal c * volume T := by
  rw [setLIntegral_congr_fun hT fun x hx ↦ by rw [hf x hx], setLIntegral_const]

private lemma setLIntegral_ofReal_indicator (T S : Set ℝ) (hS : MeasurableSet S) (f : ℝ → ℝ) :
    ∫⁻ x in T, ENNReal.ofReal (S.indicator f x) ∂volume =
      ∫⁻ x in S ∩ T, ENNReal.ofReal (f x) ∂volume := by
  have hfun : (fun x ↦ ENNReal.ofReal (S.indicator f x)) =
      S.indicator fun x ↦ ENNReal.ofReal (f x) := by
    ext x; by_cases hx : x ∈ S <;> simp [hx]
  rw [hfun, lintegral_indicator hS, Measure.restrict_restrict hS]

private lemma lintegral_ofReal_indicator_const (S T : Set ℝ) (hS : MeasurableSet S) (c : ℝ) :
    ∫⁻ x in T, ENNReal.ofReal (S.indicator (fun _ ↦ c) x) ∂volume =
      ENNReal.ofReal c * volume (S ∩ T) := by
  rw [setLIntegral_ofReal_indicator T S hS, setLIntegral_const]

private lemma lintegral_ofReal_two_pieces {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hdisj : Disjoint A B) (f : ℝ → ℝ) (c₁ c₂ v₁ v₂ : ℝ)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (hvolA : volume A = ENNReal.ofReal v₁) (hvolB : volume B = ENNReal.ofReal v₂)
    (hfA : ∀ x ∈ A, f x = c₁) (hfB : ∀ x ∈ B, f x = c₂) :
    ∫⁻ x in A ∪ B, ENNReal.ofReal (f x) ∂volume = ENNReal.ofReal (c₁ * v₁ + c₂ * v₂) := by
  rw [lintegral_union hB hdisj, setLIntegral_ofReal_const_on hA hfA,
    setLIntegral_ofReal_const_on hB hfB, hvolA, hvolB, ← ENNReal.ofReal_mul hc₁,
    ← ENNReal.ofReal_mul hc₂, ENNReal.ofReal_add (mul_nonneg hc₁ hv₁) (mul_nonneg hc₂ hv₂)]

private lemma isProbabilityMeasure_atomDensityDist {M aL aR : ℝ} {g : ℝ → ℝ}
    (haL : 0 ≤ aL) (haR : 0 ≤ aR) (hsum : aL + aR ≤ 1)
    (hg : ∫⁻ x, ENNReal.ofReal (g x) ∂volume = ENNReal.ofReal (1 - aL - aR)) :
    IsProbabilityMeasure (atomDensityDist M aL aR g) := ⟨by
  simp only [atomDensityDist, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, hg]
  rw [← ENNReal.ofReal_add haL haR, ← ENNReal.ofReal_add (add_nonneg haL haR) (by linarith)]
  simp [add_sub_cancel]⟩

private lemma cdf_atomDensityDist {M aL aR m : ℝ} {g : ℝ → ℝ}
    (hMm1 : -M < m) (hMm2 : m < M) (haL : 0 ≤ aL) (haL_half : aL ≤ 1 / 2)
    (hprob : IsProbabilityMeasure (atomDensityDist M aL aR g))
    (hg_half : ∫⁻ x in Set.Iic m, ENNReal.ofReal (g x) ∂volume = ENNReal.ofReal (1 / 2 - aL)) :
    ProbabilityTheory.cdf (atomDensityDist M aL aR g) m = 1 / 2 := by
  have _ := hprob
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, atomDensityDist]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply, Set.mem_Iic, Pi.one_apply,
    hMm1.le, ↓reduceIte, not_le.mpr hMm2, mul_one, mul_zero, add_zero,
    withDensity_apply _ measurableSet_Iic, hg_half]
  rw [← ENNReal.ofReal_add haL (sub_nonneg.mpr haL_half), add_sub_cancel,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private lemma restrict_atomDensityDist {M aL aR m r : ℝ} {g : ℝ → ℝ}
    (hlo : -M < m - r) (hhi : m + r < M) :
    (atomDensityDist M aL aR g).restrict (Set.Icc (m - r) (m + r)) =
      (volume.restrict (Set.Icc (m - r) (m + r))).withDensity fun x ↦ ENNReal.ofReal (g x) := by
  have hdirac (x₀ c : ℝ) (hx₀ : x₀ ∉ Set.Icc (m - r) (m + r)) :
      (ENNReal.ofReal c • Measure.dirac x₀).restrict (Set.Icc (m - r) (m + r)) = 0 := by
    rw [Measure.restrict_eq_zero, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Icc, Set.indicator_of_notMem hx₀]; simp
  rw [atomDensityDist, Measure.restrict_add, Measure.restrict_add,
    restrict_withDensity measurableSet_Icc,
    hdirac (-M) aL (fun h ↦ by linarith [h.1]), hdirac M aR (fun h ↦ by linarith [h.2]),
    zero_add, zero_add]

private noncomputable def shiftAdmissible (L R r m : ℝ) : Measure ℝ :=
  atomDensityDist (R + r + 2) (1 / 2 - L * r) (1 / 2 - L * r)
    ((Set.Icc (m - r) (m + r)).indicator fun _ ↦ L)

private lemma shiftAdmissible_isAdmissibleDist {L R r m : ℝ} (hL : 0 < L) (hR : 0 < R)
    (hr : 0 < r) (hLr : L * r ≤ 1 / 2) (hm : m ∈ Set.Icc (-R) R) :
    IsAdmissibleDist L R r (shiftAdmissible L R r m) ∧
      popMedian (shiftAdmissible L R r m) = m := by
  have ha : 0 ≤ 1 / 2 - L * r := by linarith
  have htot : ∫⁻ x, ENNReal.ofReal ((Set.Icc (m - r) (m + r)).indicator (fun _ ↦ L) x) ∂volume =
      ENNReal.ofReal (1 - (1 / 2 - L * r) - (1 / 2 - L * r)) := by
    have h := lintegral_ofReal_indicator_const (Set.Icc (m - r) (m + r)) Set.univ
      measurableSet_Icc L
    rw [Measure.restrict_univ, Set.inter_univ, Real.volume_Icc, ← ENNReal.ofReal_mul hL.le] at h
    rw [h]; congr 1; ring
  have hprob : IsProbabilityMeasure (shiftAdmissible L R r m) :=
    isProbabilityMeasure_atomDensityDist ha ha (by linarith [mul_pos hL hr]) htot
  have hhalf : ∫⁻ x in Set.Iic m,
      ENNReal.ofReal ((Set.Icc (m - r) (m + r)).indicator (fun _ ↦ L) x) ∂volume =
      ENNReal.ofReal (1 / 2 - (1 / 2 - L * r)) := by
    rw [lintegral_ofReal_indicator_const _ _ measurableSet_Icc, show Set.Icc (m - r) (m + r) ∩
        Set.Iic m = Set.Icc (m - r) m from Set.ext fun _ ↦
        ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by linarith⟩, h2⟩⟩,
      Real.volume_Icc, ← ENNReal.ofReal_mul hL.le]; congr 1; ring
  have hcdf : ProbabilityTheory.cdf (shiftAdmissible L R r m) m = 1 / 2 :=
    cdf_atomDensityDist (by linarith [hm.1]) (by linarith [hm.2]) ha
      (by linarith [mul_pos hL hr]) hprob hhalf
  exact isAdmissibleDist_of_median hL hR hr hLr hm hcdf
    ⟨(Set.Icc (m - r) (m + r)).indicator fun _ ↦ L, measurable_const.indicator measurableSet_Icc,
      fun u hu ↦ by simp [Set.indicator_of_mem hu],
      restrict_atomDensityDist (by linarith [hm.1]) (by linarith [hm.2])⟩

private lemma shiftAdmissible_real_Icc_or_Ico {L R r m : ℝ} (hL : 0 < L)
    (hm : m ∈ Set.Icc (-R) R) (a b : ℝ) (ha_lo : m - r ≤ a) (hab : a ≤ b) (hb_hi : b ≤ m + r) :
    (shiftAdmissible L R r m).real (Set.Ico a b) = L * (b - a) ∧
      (shiftAdmissible L R r m).real (Set.Icc a b) = L * (b - a) := by
  have heval (T : Set ℝ) (hT : MeasurableSet T) (hTsub : T ⊆ Set.Icc (m - r) (m + r)) :
      (shiftAdmissible L R r m).real T = L * (volume T).toReal := by
    have hM1 : -(R + r + 2) ∉ T := fun h ↦ by linarith [(hTsub h).1, hm.1]
    have hM2 : R + r + 2 ∉ T := fun h ↦ by linarith [(hTsub h).2, hm.2]
    rw [measureReal_def, shiftAdmissible, atomDensityDist]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hT, Set.indicator_of_notMem hM1, Set.indicator_of_notMem hM2,
      mul_zero, zero_add, withDensity_apply _ hT,
      lintegral_ofReal_indicator_const _ _ measurableSet_Icc, Set.inter_eq_right.mpr hTsub,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hL.le]
  exact ⟨by rw [heval _ measurableSet_Ico fun _ hx ↦ ⟨ha_lo.trans hx.1, hx.2.le.trans hb_hi⟩,
      Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)],
    by rw [heval _ measurableSet_Icc fun _ hx ↦ ⟨ha_lo.trans hx.1, hx.2.trans hb_hi⟩,
      Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]⟩

private noncomputable def shiftMap (S : Set ℝ) (c x : ℝ) : ℝ :=
  @ite ℝ (x ∈ S) (Classical.propDecidable _) (x + c) x

private lemma measurable_shiftMap {S : Set ℝ} (hS : MeasurableSet S) (c : ℝ) :
    Measurable (shiftMap S c) := by
  classical
  change Measurable (fun x ↦ if x ∈ S then x + c else x)
  exact Measurable.ite hS (measurable_id.add_const c) measurable_id

private lemma volume_map_add_right_restrict (S : Set ℝ) (c : ℝ) :
    (volume.restrict S).map (fun x ↦ x + c) = volume.restrict ((fun x ↦ x + c) '' S) := by
  have hmeas : Measurable (fun x : ℝ ↦ x + c) := measurable_id.add_const c
  ext E hE
  rw [Measure.map_apply hmeas hE, Measure.restrict_apply (hmeas hE), Measure.restrict_apply hE,
    ← show (fun x : ℝ ↦ x + c) ⁻¹' (E ∩ (fun x ↦ x + c) '' S) = (fun x ↦ x + c) ⁻¹' E ∩ S from
      Set.ext fun _ ↦ by simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_image,
        add_left_inj, exists_eq_right], measure_preimage_add_right]

private lemma image_add_Icc (a b c : ℝ) :
    (fun x ↦ x + c) '' Set.Icc a b = Set.Icc (a + c) (b + c) :=
  Set.ext fun y ↦ ⟨fun ⟨_, hx, hxy⟩ ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    fun hy ↦ ⟨y - c, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by ring⟩⟩

private lemma image_add_Ico (a b c : ℝ) :
    (fun x ↦ x + c) '' Set.Ico a b = Set.Ico (a + c) (b + c) :=
  Set.ext fun y ↦ ⟨fun ⟨_, hx, hxy⟩ ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    fun hy ↦ ⟨y - c, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by ring⟩⟩

private lemma map_shiftAdmissible {L R r m₁ m₂ c : ℝ} (S R' : Set ℝ)
    (hS : MeasurableSet S) (hR' : MeasurableSet R')
    (hDisj1 : Disjoint S R') (hUnion1 : (S ∪ R' : Set ℝ) =ᵐ[volume] Set.Icc (m₁ - r) (m₁ + r))
    (hDisj2 : Disjoint ((fun x ↦ x + c) '' S) R')
    (hUnion2 : (((fun x ↦ x + c) '' S) ∪ R' : Set ℝ) =ᵐ[volume] Set.Icc (m₂ - r) (m₂ + r))
    (hMneg : -(R + r + 2) ∉ S) (hMpos : R + r + 2 ∉ S) :
    (shiftAdmissible L R r m₁).map (shiftMap S c) = shiftAdmissible L R r m₂ := by
  have hT_meas : Measurable (shiftMap S c) := measurable_shiftMap hS c
  have hwd (m : ℝ) : (volume.withDensity fun x ↦
        ENNReal.ofReal ((Set.Icc (m - r) (m + r)).indicator (fun _ ↦ L) x)) =
      ENNReal.ofReal L • volume.restrict (Set.Icc (m - r) (m + r)) := by
    rw [show (fun x ↦ ENNReal.ofReal ((Set.Icc (m - r) (m + r)).indicator (fun _ ↦ L) x)) =
        (Set.Icc (m - r) (m + r)).indicator fun _ ↦ ENNReal.ofReal L from
        funext fun x ↦ by by_cases hx : x ∈ Set.Icc (m - r) (m + r) <;> simp [hx],
      withDensity_indicator measurableSet_Icc, withDensity_const]
  rw [shiftAdmissible, shiftAdmissible, atomDensityDist, atomDensityDist, hwd m₁, hwd m₂,
    Measure.map_add _ _ hT_meas, Measure.map_add _ _ hT_meas,
    Measure.map_smul _ hT_meas.aemeasurable, Measure.map_smul _ hT_meas.aemeasurable,
    Measure.map_smul _ hT_meas.aemeasurable,
    Measure.map_dirac (-(R + r + 2)), Measure.map_dirac (R + r + 2)]
  have hmap_vol : (volume.restrict (Set.Icc (m₁ - r) (m₁ + r))).map (shiftMap S c) =
      volume.restrict (Set.Icc (m₂ - r) (m₂ + r)) := by
    rw [← Measure.restrict_congr_set hUnion1, Measure.restrict_union hDisj1 hR',
      Measure.map_add _ _ hT_meas]
    have h1 : (volume.restrict S).map (shiftMap S c) = (volume.restrict S).map (fun x ↦ x + c) :=
      Measure.map_congr (by filter_upwards [ae_restrict_mem hS] with x hx; simp [shiftMap, hx])
    have h2 : (volume.restrict R').map (shiftMap S c) = volume.restrict R' := by
      conv_rhs => rw [← Measure.map_id (μ := volume.restrict R')]
      exact Measure.map_congr (by
        filter_upwards [ae_restrict_mem hR'] with x hx
        simp [shiftMap, Set.disjoint_right.mp hDisj1 hx])
    rw [h1, h2, volume_map_add_right_restrict, ← Measure.restrict_union hDisj2 hR',
      Measure.restrict_congr_set hUnion2]
  rw [show shiftMap S c (-(R + r + 2)) = -(R + r + 2) from ite_eq_right hMneg,
    show shiftMap S c (R + r + 2) = R + r + 2 from ite_eq_right hMpos, hmap_vol]

private lemma map_shiftAdmissible_full {L R r m₁ m₂ : ℝ} (hm₁ : m₁ ∈ Set.Icc (-R) R) :
    (shiftAdmissible L R r m₁).map (shiftMap (Set.Icc (m₁ - r) (m₁ + r)) (m₂ - m₁)) =
      shiftAdmissible L R r m₂ :=
  map_shiftAdmissible (Set.Icc (m₁ - r) (m₁ + r)) ∅ measurableSet_Icc
    MeasurableSet.empty (Set.disjoint_empty _) (by simp) (Set.disjoint_empty _)
    (by rw [image_add_Icc, Set.union_empty, show m₁ - r + (m₂ - m₁) = m₂ - r by ring,
      show m₁ + r + (m₂ - m₁) = m₂ + r by ring])
    (fun h ↦ by linarith [h.1, hm₁.1]) (fun h ↦ by linarith [h.2, hm₁.2])

private lemma bind_eq_comp_toKernel {n : ℕ} {P : Measure (Fin n → ℝ)}
    {A : (Fin n → ℝ) → Measure ℝ} (hA : IsRandomizedAlg A) : P.bind A = hA.toKernel ∘ₘ P := by
  rcases (isRandomizedAlg_iff A).mp hA with ⟨_, hmeas⟩; ext s hs
  rw [Measure.bind_apply hs hmeas.aemeasurable,
    Measure.bind_apply hs hA.toKernel.measurable.aemeasurable]
  simp_rw [IsRandomizedAlg.toKernel_apply]

private lemma integrable_alg_real {n : ℕ} {P : Measure (Fin n → ℝ)} [IsFiniteMeasure P]
    {A : (Fin n → ℝ) → Measure ℝ} (hA : IsRandomizedAlg A)
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hT : Measurable T) {E : Set ℝ} (hE : MeasurableSet E) :
    Integrable (fun X ↦ (A (T X)).real E) P := by
  rcases (isRandomizedAlg_iff A).mp hA with ⟨hprob, hmeas⟩
  exact Integrable.of_bound
    ((Measure.measurable_coe hE).comp (hmeas.comp hT)).ennreal_toReal.aestronglyMeasurable 1
    (ae_of_all P fun X ↦ by have _ := hprob (T X); rw [Real.norm_of_nonneg measureReal_nonneg]
                            exact measureReal_le_one)

private lemma bind_real_eq_integral {n : ℕ} {P : Measure (Fin n → ℝ)} [IsProbabilityMeasure P]
    {A : (Fin n → ℝ) → Measure ℝ} (hA : IsRandomizedAlg A) {E : Set ℝ} (hE : MeasurableSet E) :
    (P.bind A).real E = ∫ X : Fin n → ℝ, (A X).real E ∂P := by
  rcases (isRandomizedAlg_iff A).mp hA with ⟨hprob, hmeas⟩
  have _ : IsProbabilityMeasure (P.bind A) := by rw [bind_eq_comp_toKernel hA]; infer_instance
  have hf_int : Integrable (fun X : Fin n → ℝ ↦ (A X).real E) P :=
    integrable_alg_real (P := P) hA measurable_id hE
  have hlint : ∫⁻ X : Fin n → ℝ, A X E ∂P = ∫⁻ X : Fin n → ℝ, ENNReal.ofReal ((A X).real E) ∂P :=
    lintegral_congr fun X ↦ by have _ := hprob X; exact (ofReal_measureReal).symm
  rw [measureReal_def, Measure.bind_apply hE hmeas.aemeasurable, hlint,
    ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all P fun _ ↦ measureReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]

private lemma map_bind_real_eq_integral {n : ℕ} {D₁ D₂ : Measure ℝ}
    [IsProbabilityMeasure D₁] [IsProbabilityMeasure D₂] {T : ℝ → ℝ} (hT : Measurable T)
    (hD : D₁.map T = D₂) {A : (Fin n → ℝ) → Measure ℝ} (hA : IsRandomizedAlg A)
    {E : Set ℝ} (hE : MeasurableSet E) :
    ((Measure.pi fun _ : Fin n ↦ D₂).bind A).real E =
      ∫ X : Fin n → ℝ, (A (fun i ↦ T (X i))).real E ∂(Measure.pi fun _ : Fin n ↦ D₁) := by
  rcases (isRandomizedAlg_iff A).mp hA with ⟨_, hmeas⟩
  have hTn : Measurable (fun X : Fin n → ℝ ↦ fun i ↦ T (X i)) :=
    Measurable.of_eval fun i ↦ hT.comp (measurable_pi_apply i)
  have hpi : (Measure.pi fun _ : Fin n ↦ D₁).map (fun X i ↦ T (X i)) =
      Measure.pi fun _ : Fin n ↦ D₂ := by
    rw [Measure.pi_map_pi fun _ ↦ hT.aemeasurable]; simp [hD]
  have hf : Measurable (fun X : Fin n → ℝ ↦ (A X).real E) :=
    ((Measure.measurable_coe hE).comp hmeas).ennreal_toReal
  rw [bind_real_eq_integral hA hE, ← hpi, integral_map hTn.aemeasurable hf.aestronglyMeasurable]

private lemma measurableSet_abs_sub_lt (m α : ℝ) : MeasurableSet {ω : ℝ | |ω - m| < α} :=
  measurableSet_lt (continuous_abs.measurable.comp (measurable_id.sub_const m)) measurable_const

private lemma ball_real_ge_of_estRisk_le {n : ℕ} {D : Measure ℝ} [IsProbabilityMeasure D]
    {A : (Fin n → ℝ) → Measure ℝ} (hA : IsRandomizedAlg A) {α β : ℝ}
    (hrisk : estRisk D A α ≤ β) :
    1 - β ≤ ((Measure.pi fun _ : Fin n ↦ D).bind A).real {ω : ℝ | |ω - popMedian D| < α} := by
  let P := Measure.pi fun _ : Fin n ↦ D
  have _ : IsProbabilityMeasure (P.bind A) := by rw [bind_eq_comp_toKernel hA]; infer_instance
  have hcomp := probReal_compl_eq_one_sub (μ := P.bind A) (measurableSet_abs_sub_lt (popMedian D) α)
  rw [show ({ω : ℝ | |ω - popMedian D| < α})ᶜ = {ω : ℝ | α ≤ |ω - popMedian D|} from
    Set.ext fun _ ↦ by simp, ← estRisk_def] at hcomp; linarith

private lemma real_ball_subset_abs_ge {m₁ m₂ α : ℝ} (hsep : 2 * α < |m₁ - m₂|) :
    {ω : ℝ | |ω - m₂| < α} ⊆ {ω : ℝ | α ≤ |ω - m₁|} := fun ω hω ↦ by
  change α ≤ |ω - m₁|; change |ω - m₂| < α at hω
  have htri := abs_sub (ω - m₂) (ω - m₁)
  rw [show ω - m₂ - (ω - m₁) = m₁ - m₂ by ring] at htri; linarith

private lemma shiftMap_hammingDist_le {n : ℕ} (S : Set ℝ) [DecidablePred (· ∈ S)]
    (c : ℝ) (X : Fin n → ℝ) :
    hammingDist X (fun i ↦ shiftMap S c (X i)) ≤
      (Finset.univ.filter fun i : Fin n ↦ X i ∈ S).card := by
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  by_contra hni; exact hi (by simp [shiftMap, hni])

private lemma shiftMap_hammingDist_eq {n : ℕ} (S : Set ℝ) [DecidablePred (· ∈ S)]
    {c : ℝ} (hc : c ≠ 0) (X : Fin n → ℝ) :
    hammingDist X (fun i ↦ shiftMap S c (X i)) =
      (Finset.univ.filter fun i : Fin n ↦ X i ∈ S).card := by
  rw [hammingDist]; refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  by_cases hi : X i ∈ S
  · rw [shiftMap, ite_eq_left hi]; exact ⟨fun _ ↦ hi, fun _ h ↦ hc (by linarith)⟩
  · rw [shiftMap, ite_eq_right hi]; exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hi⟩

end AtomDensityHelpers

/-! ### Non-Private Statistical Lower Bound (`propLB1`) -/

section PropLB1

private lemma atomDensityDist_eq_ref_withDensity {M : ℝ} {f : ℝ → ℝ}
    (hf_meas : Measurable f) {J : Set ℝ} (hJ : MeasurableSet J) :
    atomDensityDist M (f (-M)) (f M) (J.indicator f) =
      (Measure.dirac (-M) + Measure.dirac M + volume.restrict J).withDensity
        fun x ↦ ENNReal.ofReal (f x) := by
  have hfun : (fun x ↦ ENNReal.ofReal (J.indicator f x)) =
      J.indicator fun x ↦ ENNReal.ofReal (f x) := by ext x; by_cases hx : x ∈ J <;> simp [hx]
  rw [withDensity_add_measure, withDensity_add_measure,
    dirac_withDensity' hf_meas.ennreal_ofReal, dirac_withDensity' hf_meas.ennreal_ofReal,
    ← withDensity_indicator hJ, ← hfun, atomDensityDist]

private lemma klDiv_atomDensity_ref {M : ℝ} {J : Set ℝ} (hJ : MeasurableSet J)
    {fL fR : ℝ → ℝ} (hfL_meas : Measurable fL) (hfR_meas : Measurable fR)
    (hfL_nn : ∀ x, 0 ≤ fL x) (hfR_pos : ∀ x, 0 < fR x)
    (_hProbL : IsProbabilityMeasure (atomDensityDist M (fL (-M)) (fL M) (J.indicator fL)))
    (_hProbR : IsProbabilityMeasure (atomDensityDist M (fR (-M)) (fR M) (J.indicator fR))) :
    klDiv (atomDensityDist M (fL (-M)) (fL M) (J.indicator fL))
        (atomDensityDist M (fR (-M)) (fR M) (J.indicator fR)) =
      ENNReal.ofReal (fR (-M) * klFun (fL (-M) / fR (-M))) +
        ENNReal.ofReal (fR M * klFun (fL M / fR M)) +
        ∫⁻ x in J, ENNReal.ofReal (fR x * klFun (fL x / fR x)) ∂volume := by
  let μ_ref : Measure ℝ := Measure.dirac (-M) + Measure.dirac M + volume.restrict J
  let DL := atomDensityDist M (fL (-M)) (fL M) (J.indicator fL)
  let DR := atomDensityDist M (fR (-M)) (fR M) (J.indicator fR)
  let ratio : ℝ → ℝ := fun x ↦ fL x / fR x
  have hratio_meas : Measurable ratio := hfL_meas.div hfR_meas
  have hDL_eq : DL = μ_ref.withDensity fun x ↦ ENNReal.ofReal (fL x) :=
    atomDensityDist_eq_ref_withDensity hfL_meas hJ
  have hDR_eq : DR = μ_ref.withDensity fun x ↦ ENNReal.ofReal (fR x) :=
    atomDensityDist_eq_ref_withDensity hfR_meas hJ
  have hD_mul : DL = DR.withDensity fun x ↦ ENNReal.ofReal (ratio x) := by
    rw [hDL_eq, hDR_eq, ← withDensity_mul μ_ref hfR_meas.ennreal_ofReal hratio_meas.ennreal_ofReal]
    congr 1; ext x
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hfR_pos x).le, mul_div_cancel₀ _ (hfR_pos x).ne']
  have hkl1 : klDiv DL DR = ∫⁻ x, ENNReal.ofReal (klFun (ratio x)) ∂DR := by
    rw [klDiv_eq_lintegral_klFun_of_ac (hD_mul ▸ withDensity_absolutelyContinuous DR _)]
    refine lintegral_congr_ae ?_
    filter_upwards [hD_mul ▸ Measure.rnDeriv_withDensity DR hratio_meas.ennreal_ofReal] with x hx
    rw [hx, ENNReal.toReal_ofReal (div_nonneg (hfL_nn x) (hfR_pos x).le)]
  have hkl2 : klDiv DL DR = ∫⁻ x, ENNReal.ofReal (fR x * klFun (ratio x)) ∂μ_ref := by
    have hkl_meas : Measurable fun x ↦ ENNReal.ofReal (klFun (ratio x)) :=
      (continuous_klFun.measurable.comp hratio_meas).ennreal_ofReal
    rw [hkl1, hDR_eq, lintegral_withDensity_eq_lintegral_mul μ_ref hfR_meas.ennreal_ofReal hkl_meas]
    exact lintegral_congr fun x ↦ by rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hfR_pos x).le]
  rw [hkl2]; simp only [μ_ref, lintegral_add_measure, lintegral_dirac]; rfl

private lemma klFun_swap_le_caseA {a b : ℝ} (ha : 0 < a) (hb : a / 2 ≤ b) (hba : b ≤ a) :
    b * klFun (a / b) + a * klFun (b / a) ≤ 2 * (a - b) ^ 2 / a := by
  have hb_pos : 0 < b := lt_of_lt_of_le (half_pos ha) hb
  have h_eq : b * klFun (a / b) + a * klFun (b / a) = (a - b) * Real.log (a / b) := by
    simp only [klFun]; rw [show a / b = (b / a)⁻¹ by rw [inv_div], Real.log_inv]
    field_simp [hb_pos.ne', ha.ne']; ring
  have hlog : Real.log (a / b) ≤ (a - b) / b := by
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hb_pos ha); rw [inv_div] at h1
    have h2 : Real.log (b / a) = -Real.log (a / b) := by
      rw [show b / a = (a / b)⁻¹ by rw [inv_div], Real.log_inv]
    simpa [div_sub_one hb_pos.ne'] using (by linarith : Real.log (a / b) ≤ a / b - 1)
  have hdiv : (a - b) / b ≤ 2 * (a - b) / a := by rw [div_le_div_iff₀ hb_pos ha]; nlinarith
  calc b * klFun (a / b) + a * klFun (b / a) = (a - b) * Real.log (a / b) := h_eq
    _ ≤ (a - b) * ((a - b) / b) := mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hba)
    _ ≤ (a - b) * (2 * (a - b) / a) := mul_le_mul_of_nonneg_left hdiv (sub_nonneg.mpr hba)
    _ = 2 * (a - b) ^ 2 / a := by ring

private lemma propLB1_pair_of_params {L R r α a₂ q : ℝ} (hL : 0 < L) (hR : 0 < R) (hr : 0 < r)
    (hLr : L * r < 1 / 2) (hα0 : 0 < α) (hα : α < min r R)
    (ha₂_pos : 0 < a₂) (hq_pos : 0 < q) (_hq_le : q ≤ L)
    (ha₂q : a₂ + 2 * α * q = (1 - 2 * L * r) / 2) :
    ∃ Dneg Dpos : Measure ℝ,
      IsAdmissibleDist L R r Dneg ∧ popMedian Dneg = -α ∧
      IsAdmissibleDist L R r Dpos ∧ popMedian Dpos = α ∧
      klDiv Dneg Dpos = ENNReal.ofReal
        (a₂ * klFun ((1 - 2 * L * r) / 2 / a₂) +
          (1 - 2 * L * r) / 2 * klFun (a₂ / ((1 - 2 * L * r) / 2)) +
          2 * α * q * klFun (L / q) + 2 * α * L * klFun (q / L)) := by
  have hαr : α < r := lt_of_lt_of_le hα (min_le_left r R)
  have hαR : α < R := lt_of_lt_of_le hα (min_le_right r R)
  set w : ℝ := 1 - 2 * L * r; have hw_pos : 0 < w := by dsimp [w]; linarith
  set a₁ : ℝ := w / 2; have ha₁_pos : 0 < a₁ := half_pos hw_pos
  set M : ℝ := R + r + 2
  set J : Set ℝ := Set.Icc (-α - r) (α + r); set J₁ : Set ℝ := Set.Ico (-α - r) (α - r)
  set J₂ : Set ℝ := Set.Icc (α - r) (r - α); set J₃ : Set ℝ := Set.Ioc (r - α) (α + r)
  classical
  let fL : ℝ → ℝ := fun x ↦ if x = -M then a₁ else if x = M then a₂ else if x ∈ J₃ then q else L
  let fR : ℝ → ℝ := fun x ↦ if x = -M then a₂ else if x = M then a₁ else if x ∈ J₁ then q else L
  have hfL_meas : Measurable fL :=
    Measurable.ite (measurableSet_singleton (-M)) measurable_const
      (Measurable.ite (measurableSet_singleton M) measurable_const
        (Measurable.ite measurableSet_Ioc measurable_const measurable_const))
  have hfR_meas : Measurable fR :=
    Measurable.ite (measurableSet_singleton (-M)) measurable_const
      (Measurable.ite (measurableSet_singleton M) measurable_const
        (Measurable.ite measurableSet_Ico measurable_const measurable_const))
  have hfL_nn : ∀ x, 0 ≤ fL x := fun x ↦ by
    dsimp [fL]; split_ifs <;> linarith [ha₁_pos, ha₂_pos, hq_pos, hL]
  have hfR_pos : ∀ x, 0 < fR x := fun x ↦ by
    dsimp [fR]; split_ifs <;> linarith [ha₁_pos, ha₂_pos, hq_pos, hL]
  have hM_ne : -M ≠ M := by linarith
  have hfL_negM : fL (-M) = a₁ := by simp [fL]
  have hfL_posM : fL M = a₂ := by simp [fL, hM_ne.symm]
  have hfR_negM : fR (-M) = a₂ := by simp [fR]
  have hfR_posM : fR M = a₁ := by simp [fR, hM_ne.symm]
  let Dneg := atomDensityDist M (fL (-M)) (fL M) (J.indicator fL)
  let Dpos := atomDensityDist M (fR (-M)) (fR M) (J.indicator fR)
  have hsum_le : a₁ + a₂ ≤ 1 := by
    have : 0 < 2 * α * q := by positivity
    dsimp [a₁, w] at *; linarith [mul_pos hL hr]
  have hfL_eq_L : ∀ x ∈ Set.Icc (-α - r) (r - α), fL x = L := fun x hx ↦ by
    dsimp [fL]; rw [ite_eq_right (by linarith [hx.1]), ite_eq_right (by linarith [hx.2]),
      ite_eq_right fun h ↦ by linarith [hx.2, h.1]]
  have hfL_eq_q : ∀ x ∈ J₃, fL x = q := fun x hx ↦ by
    dsimp [fL]; rw [ite_eq_right (by linarith [hx.1]), ite_eq_right (by linarith [hx.2]),
      ite_eq_left hx]
  have hfR_eq_q : ∀ x ∈ J₁, fR x = q := fun x hx ↦ by
    dsimp [fR]; rw [ite_eq_right (by linarith [hx.1]), ite_eq_right (by linarith [hx.2]),
      ite_eq_left hx]
  have hfR_eq_L : ∀ x ∈ Set.Icc (α - r) (α + r), fR x = L := fun x hx ↦ by
    dsimp [fR]; rw [ite_eq_right (by linarith [hx.1]), ite_eq_right (by linarith [hx.2]),
      ite_eq_right fun h ↦ by linarith [hx.1, h.2]]
  have hprobL : IsProbabilityMeasure Dneg := by
    refine isProbabilityMeasure_atomDensityDist (hfL_nn _) (hfL_nn _)
      (by rwa [hfL_negM, hfL_posM]) ?_
    have hJ : J = Set.Icc (-α - r) (r - α) ∪ J₃ := (Set.Icc_union_Ioc_eq_Icc
      (by linarith : -α - r ≤ r - α) (by linarith : r - α ≤ α + r)).symm
    rw [← Measure.restrict_univ (μ := volume),
      setLIntegral_ofReal_indicator Set.univ J measurableSet_Icc fL, Set.inter_univ, hJ,
      lintegral_ofReal_two_pieces measurableSet_Icc measurableSet_Ioc
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1) fL L q (2 * r) (2 * α)
        hL.le hq_pos.le (by linarith) (by linarith) (by rw [Real.volume_Icc]; congr 1; ring)
        (by rw [Real.volume_Ioc]; congr 1; ring) hfL_eq_L hfL_eq_q,
      hfL_negM, hfL_posM]
    congr 1; dsimp [a₁, w] at *; linarith
  have hprobR : IsProbabilityMeasure Dpos := by
    refine isProbabilityMeasure_atomDensityDist (hfR_pos _).le (hfR_pos _).le
      (by rw [hfR_negM, hfR_posM]; linarith) ?_
    have hJ : J = J₁ ∪ Set.Icc (α - r) (α + r) := (Set.Ico_union_Icc_eq_Icc
      (by linarith : -α - r ≤ α - r) (by linarith : α - r ≤ α + r)).symm
    rw [← Measure.restrict_univ (μ := volume),
      setLIntegral_ofReal_indicator Set.univ J measurableSet_Icc fR, Set.inter_univ, hJ,
      lintegral_ofReal_two_pieces measurableSet_Ico measurableSet_Icc
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1.2 h2.1) fR q L (2 * α) (2 * r)
        hq_pos.le hL.le (by linarith) (by linarith) (by rw [Real.volume_Ico]; congr 1; ring)
        (by rw [Real.volume_Icc]; congr 1; ring) hfR_eq_q hfR_eq_L,
      hfR_negM, hfR_posM]
    congr 1; dsimp [a₁, w] at *; linarith
  have hcdfL : ProbabilityTheory.cdf Dneg (-α) = 1 / 2 := by
    refine cdf_atomDensityDist (by linarith) (by linarith) (hfL_nn _)
      (by rw [hfL_negM]; dsimp [a₁, w]; linarith [mul_pos hL hr]) hprobL ?_
    have hi : J ∩ Set.Iic (-α) = Set.Icc (-α - r) (-α) :=
      Set.ext fun _ ↦ ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by linarith⟩, h2⟩⟩
    rw [setLIntegral_ofReal_indicator _ _ measurableSet_Icc, hi,
      setLIntegral_ofReal_const_on measurableSet_Icc
        fun x hx ↦ hfL_eq_L x ⟨hx.1, hx.2.trans (by linarith)⟩,
      Real.volume_Icc, ← ENNReal.ofReal_mul hL.le, hfL_negM]
    congr 1; dsimp [a₁, w]; ring
  have hcdfR : ProbabilityTheory.cdf Dpos α = 1 / 2 := by
    refine cdf_atomDensityDist (by linarith) (by linarith) (hfR_pos _).le ?_ hprobR ?_
    · rw [hfR_negM]; have : 0 < 2 * α * q := by positivity
      dsimp [w] at *; linarith [mul_pos hL hr]
    · have hi : J ∩ Set.Iic α = J₁ ∪ Set.Icc (α - r) α := by
        rw [Set.Ico_union_Icc_eq_Icc (by linarith : -α - r ≤ α - r) (by linarith : α - r ≤ α)]
        ext x; exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by linarith⟩, h2⟩⟩
      rw [setLIntegral_ofReal_indicator _ _ measurableSet_Icc, hi,
        lintegral_ofReal_two_pieces measurableSet_Ico measurableSet_Icc
          (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1.2 h2.1) fR q L (2 * α) r
          hq_pos.le hL.le (by linarith) hr.le (by rw [Real.volume_Ico]; congr 1; ring)
          (by rw [Real.volume_Icc]; congr 1; ring) hfR_eq_q
          (fun x hx ↦ hfR_eq_L x ⟨hx.1, hx.2.trans (by linarith)⟩),
        hfR_negM]
      congr 1; dsimp [a₁, w] at *; linarith [ha₂q]
  have hadmL : IsAdmissibleDist L R r Dneg ∧ popMedian Dneg = -α :=
    isAdmissibleDist_of_median hL hR hr hLr.le ⟨by linarith, by linarith⟩ hcdfL
      ⟨J.indicator fL, hfL_meas.indicator measurableSet_Icc, fun u hu ↦ by
        rw [Set.indicator_of_mem (s := J) ⟨hu.1, hu.2.trans (by linarith)⟩,
          hfL_eq_L u ⟨hu.1, by linarith [hu.2]⟩],
        restrict_atomDensityDist (by linarith) (by linarith)⟩
  have hadmR : IsAdmissibleDist L R r Dpos ∧ popMedian Dpos = α :=
    isAdmissibleDist_of_median hL hR hr hLr.le ⟨by linarith, by linarith⟩ hcdfR
      ⟨J.indicator fR, hfR_meas.indicator measurableSet_Icc, fun u hu ↦ by
        rw [Set.indicator_of_mem (s := J) ⟨(by linarith : -α - r ≤ α - r).trans hu.1, hu.2⟩,
          hfR_eq_L u hu],
        restrict_atomDensityDist (by linarith) (by linarith)⟩
  have hkl : klDiv Dneg Dpos = ENNReal.ofReal
      (a₂ * klFun (w / 2 / a₂) + w / 2 * klFun (a₂ / (w / 2)) +
        2 * α * q * klFun (L / q) + 2 * α * L * klFun (q / L)) := by
    have hkl_eq := klDiv_atomDensity_ref measurableSet_Icc hfL_meas hfR_meas hfL_nn hfR_pos
      hprobL hprobR
    have hJ_eq : J = (J₁ ∪ J₂) ∪ J₃ := by
      rw [Set.Ico_union_Icc_eq_Icc (by linarith : -α - r ≤ α - r) (by linarith : α - r ≤ r - α)]
      exact (Set.Icc_union_Ioc_eq_Icc (by linarith : -α - r ≤ r - α)
        (by linarith : r - α ≤ α + r)).symm
    have hdisj12 : Disjoint J₁ J₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1.2 h2.1
    have hdisj123 : Disjoint (J₁ ∪ J₂) J₃ := Set.disjoint_left.mpr fun _ h12 h3 ↦ by
      rcases h12 with h | h <;> linarith [h.2, h3.1]
    have h0 : ∀ x ∈ J₂, fR x * klFun (fL x / fR x) = 0 := fun x hx ↦ by
      rw [hfL_eq_L x ⟨(by linarith : -α - r ≤ α - r).trans hx.1, hx.2⟩,
        hfR_eq_L x ⟨hx.1, hx.2.trans (by linarith)⟩, div_self hL.ne', klFun_one, mul_zero]
    have hI₂ : ∫⁻ x in J₂, ENNReal.ofReal (fR x * klFun (fL x / fR x)) ∂volume = 0 := by
      rw [setLIntegral_ofReal_const_on measurableSet_Icc h0]; simp
    have hint_J : ∫⁻ x in J, ENNReal.ofReal (fR x * klFun (fL x / fR x)) ∂volume =
        ENNReal.ofReal (2 * α * q * klFun (L / q)) +
          ENNReal.ofReal (2 * α * L * klFun (q / L)) := by
      rw [hJ_eq, lintegral_union measurableSet_Ioc hdisj123,
        lintegral_union measurableSet_Icc hdisj12, hI₂, add_zero,
        setLIntegral_ofReal_const_on measurableSet_Ico fun x hx ↦ by
          rw [hfL_eq_L x ⟨hx.1, hx.2.le.trans (by linarith)⟩, hfR_eq_q x hx],
        setLIntegral_ofReal_const_on measurableSet_Ioc fun x hx ↦ by
          rw [hfL_eq_q x hx, hfR_eq_L x ⟨(by linarith : α - r ≤ r - α).trans hx.1.le, hx.2⟩],
        Real.volume_Ico, Real.volume_Ioc,
        ← ENNReal.ofReal_mul (mul_nonneg hq_pos.le (klFun_nonneg (by positivity))),
        ← ENNReal.ofReal_mul (mul_nonneg hL.le (klFun_nonneg (by positivity)))]
      congr 2 <;> ring
    have hnn {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) := mul_nonneg hu (klFun_nonneg hv)
    have h12 := hnn ha₂_pos.le (by positivity : 0 ≤ a₁ / a₂)
    have h21 := hnn ha₁_pos.le (by positivity : 0 ≤ a₂ / a₁)
    have h34 := hnn (by positivity : 0 ≤ 2 * α * q) (by positivity : 0 ≤ L / q)
    have h43 := hnn (by positivity : 0 ≤ 2 * α * L) (by positivity : 0 ≤ q / L)
    change klDiv Dneg Dpos = _; dsimp only [Dneg, Dpos]
    rw [hkl_eq, hint_J, hfL_negM, hfR_negM, hfL_posM, hfR_posM, ← ENNReal.ofReal_add h12 h21,
      ← ENNReal.ofReal_add h34 h43,
      ← ENNReal.ofReal_add (add_nonneg h12 h21) (add_nonneg h34 h43)]
    congr 1; dsimp [a₁]; ring
  exact ⟨Dneg, Dpos, hadmL.1, hadmL.2, hadmR.1, hadmR.2, hkl⟩

private lemma exists_propLB1_pair {L R r α : ℝ} (hL : 0 < L) (hR : 0 < R) (hr : 0 < r)
    (hLr : L * r < 1 / 2) (hα0 : 0 < α) (hα : α < min r R) :
    ∃ Dneg Dpos : Measure ℝ,
      IsAdmissibleDist L R r Dneg ∧ popMedian Dneg = -α ∧
      IsAdmissibleDist L R r Dpos ∧ popMedian Dpos = α ∧
      klDiv Dneg Dpos ≤ ENNReal.ofReal (16 * L ^ 2 * α ^ 2 / (1 - 2 * L * r)) := by
  set w : ℝ := 1 - 2 * L * r
  have hw_pos : 0 < w := by dsimp [w]; linarith
  have hw0 : 1 - 2 * L * r ≠ 0 := by linarith
  by_cases hcase : L * α ≤ w / 8
  · set b : ℝ := w / 2 - 2 * L * α
    have hb_ge : w / 4 ≤ b := by dsimp [b]; linarith
    obtain ⟨Dneg, Dpos, h1, h2, h3, h4, hkl⟩ := propLB1_pair_of_params hL hR hr hLr hα0 hα
      (lt_of_lt_of_le (by positivity) hb_ge) hL le_rfl (by dsimp [b, w]; ring)
    refine ⟨Dneg, Dpos, h1, h2, h3, h4, hkl.le.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    simp only [div_self hL.ne', klFun_one, mul_zero, add_zero]
    exact (klFun_swap_le_caseA (a := w / 2) (b := b) (half_pos hw_pos)
      (by dsimp [b]; linarith) (by dsimp [b]; linarith [mul_pos hL hα0])).trans_eq
      (by dsimp [b, w]; field_simp [hw0]; ring)
  · push Not at hcase
    set q : ℝ := w / (8 * α)
    have hq_pos : 0 < q := div_pos hw_pos (by positivity)
    have hq_lt : q < L := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have h2aq : 2 * α * q = w / 4 := by dsimp [q]; field_simp [hα0.ne']; ring
    obtain ⟨Dneg, Dpos, h1, h2, h3, h4, hkl⟩ := propLB1_pair_of_params hL hR hr hLr hα0 hα
      (by positivity : 0 < w / 4) hq_pos hq_lt.le (by dsimp [w] at *; linarith)
    refine ⟨Dneg, Dpos, h1, h2, h3, h4, hkl.le.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    set u : ℝ := L / q
    have hu1 : 1 < u := (one_lt_div hq_pos).mpr hq_lt
    have hsum_eq : w / 4 * klFun ((1 - 2 * L * r) / 2 / (w / 4)) +
        (1 - 2 * L * r) / 2 * klFun (w / 4 / ((1 - 2 * L * r) / 2)) +
        2 * α * q * klFun (L / q) + 2 * α * L * klFun (q / L) =
        (w / 4) * (Real.log 2 + (u - 1) * Real.log u) := by
      have hw1 : (1 - 2 * L * r) / 2 / (w / 4) = 2 := by dsimp [w]; field_simp [hw0]; ring
      have hw2 : w / 4 / ((1 - 2 * L * r) / 2) = (2 : ℝ)⁻¹ := by dsimp [w]; field_simp [hw0]; ring
      have hu2 : 2 * α * L = (w / 4) * u := by
        dsimp [u]; rw [← mul_div_assoc, ← h2aq]; field_simp [hq_pos.ne']
      rw [hw1, hw2, h2aq, hu2, show L / q = u from rfl, show q / L = u⁻¹ by dsimp [u]; rw [inv_div],
        show (1 - 2 * L * r) / 2 = w / 2 from rfl]
      simp only [klFun, Real.log_inv]; field_simp [show u ≠ 0 by positivity]; ring
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hu_bound : Real.log 2 + (u - 1) * Real.log u ≤ u ^ 2 := by
      have hsub : (u - 1) * Real.log u ≤ (u - 1) ^ 2 :=
        (mul_le_mul_of_nonneg_left hlogu (sub_nonneg.mpr hu1.le)).trans_eq (sq (u - 1)).symm
      nlinarith [sq_nonneg (u - 1)]
    calc _ = (w / 4) * (Real.log 2 + (u - 1) * Real.log u) := hsum_eq
      _ ≤ (w / 4) * u ^ 2 := mul_le_mul_of_nonneg_left hu_bound (by positivity)
      _ = 16 * L ^ 2 * α ^ 2 / w := by dsimp [u, q, w]; field_simp [hw0, hα0.ne']; ring

private lemma propLB1_kl_bounds {L R r α β : ℝ} {n : ℕ} {A : (Fin n → ℝ) → Measure ℝ}
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r < 1 / 2)
    (hα0 : 0 < α) (hα : α < min r R) (hA : IsRandomizedAlg A)
    (hrisk : ∀ μ, IsAdmissibleDist L R r μ → estRisk μ A α ≤ β) :
    ∃ kl : ℝ, 0 ≤ kl ∧ kl ≤ (n : ℝ) * (16 * L ^ 2 * α ^ 2 / (1 - 2 * L * r)) ∧
      (1 - Real.sqrt (kl / 2)) / 2 ≤ β ∧ (1 / 4 : ℝ) * Real.exp (-kl) ≤ β := by
  obtain ⟨Dneg, Dpos, hAdmNeg, hMedNeg, hAdmPos, hMedPos, hkl⟩ :=
    exists_propLB1_pair hL hR hr hLr hα0 hα
  have _ := hAdmNeg.prob; have _ := hAdmPos.prob; have hw_pos : 0 < 1 - 2 * L * r := by linarith
  let P0 : Measure ℝ := hA.toKernel ∘ₘ (Measure.pi fun _ : Fin n ↦ Dpos)
  let P1 : Measure ℝ := hA.toKernel ∘ₘ (Measure.pi fun _ : Fin n ↦ Dneg)
  have hpi_fin := klDiv_pi_const_ne_top (ι := Fin n) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl)
  have hcomp := klDiv_comp_right_le (Measure.pi fun _ : Fin n ↦ Dneg)
    (Measure.pi fun _ : Fin n ↦ Dpos) hA.toKernel
  have hkl_real : (klDiv P1 P0).toReal ≤ (n : ℝ) * (16 * L ^ 2 * α ^ 2 / (1 - 2 * L * r)) :=
    (ENNReal.toReal_mono hpi_fin hcomp).trans ((toReal_klDiv_pi_fin_const Dneg Dpos n).le.trans
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) hkl)
        (Nat.cast_nonneg n)))
  have hsep : 2 * α ≤ dist α (-α) := by
    rw [Real.dist_eq, sub_neg_eq_add, abs_of_pos (by linarith)]; linarith
  have hmeas : MeasurableSet {x : ℝ | α ≤ dist (id x) α} :=
    measurableSet_le measurable_const (measurable_id.dist measurable_const)
  have hmax : max (P0.real {x : ℝ | α ≤ dist (id x) α})
      (P1.real {x : ℝ | α ≤ dist (id x) (-α)}) ≤ β := max_le
    (by simpa [P0, ← bind_eq_comp_toKernel hA, Real.dist_eq, estRisk_def, hMedPos] using
      hrisk Dpos hAdmPos)
    (by simpa [P1, ← bind_eq_comp_toKernel hA, Real.dist_eq, estRisk_def, hMedNeg] using
      hrisk Dneg hAdmNeg)
  exact ⟨(klDiv P1 P0).toReal, ENNReal.toReal_nonneg, hkl_real,
    (two_hypotheses_pinsker_lower_bound P0 P1 hsep (ne_top_of_le_ne_top hpi_fin hcomp) id
      hmeas).trans hmax,
    (two_hypotheses_bretagnolleHuber_lower_bound P0 P1 hsep (ne_top_of_le_ne_top hpi_fin hcomp) id
      hmeas).trans hmax⟩

/-- Pinsker non-private minimax sample-complexity lower bound: for any `0 < L, R, r` with
`L * r < 1 / 2`, `α ∈ (0, min r R)`, `β ∈ (0, 1 / 2)`, and any measurable randomized algorithm `A`
with estimation risk at most `β` on every `(L, R, r)`-admissible distribution,
`n ≥ (1 - 2 * L * r) * (1 - 2 * β) ^ 2 / (16 * L ^ 2 * α ^ 2)`. -/
theorem propLB1_pinsker {L R r α β : ℝ} {n : ℕ} {A : (Fin n → ℝ) → Measure ℝ}
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r < 1 / 2)
    (hα0 : 0 < α) (hα : α < min r R) (_hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hA : IsRandomizedAlg A)
    (hrisk : ∀ μ, IsAdmissibleDist L R r μ → estRisk μ A α ≤ β) :
    (1 - 2 * L * r) * (1 - 2 * β) ^ 2 / (16 * L ^ 2 * α ^ 2) ≤ (n : ℝ) := by
  obtain ⟨kl, _, hkl_le, hpin, _⟩ := propLB1_kl_bounds hL hR hr hLr hα0 hα hA hrisk
  have hw_pos : 0 < 1 - 2 * L * r := by linarith
  have hsq : (1 - 2 * β) ^ 2 ≤ kl / 2 :=
    (pow_le_pow_left₀ (by linarith) (by linarith : 1 - 2 * β ≤ Real.sqrt (kl / 2)) 2).trans_eq
      (Real.sq_sqrt (by positivity))
  have hmul := mul_le_mul_of_nonneg_left (by linarith :
    (1 - 2 * β) ^ 2 ≤ (n : ℝ) * (16 * L ^ 2 * α ^ 2 / (1 - 2 * L * r))) hw_pos.le
  have heq : (1 - 2 * L * r) * ((n : ℝ) * (16 * L ^ 2 * α ^ 2 / (1 - 2 * L * r))) =
      (n : ℝ) * (16 * L ^ 2 * α ^ 2) := by field_simp [hw_pos.ne']
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

/-- Logarithmic non-private minimax sample-complexity lower bound: for any `β₀ ∈ (0, 1 / 2)`,
there exists `c > 0` depending only on `β₀` such that whenever `0 < L, R, r`, `L * r < 1 / 2`,
`α ∈ (0, min r R)`, `0 < β ≤ β₀`, and a measurable randomized algorithm `A` has estimation risk
at most `β` on every `(L, R, r)`-admissible distribution,
`n ≥ c * (1 - 2 * L * r) * Real.log (1 / β) / (L ^ 2 * α ^ 2)`. -/
theorem propLB1_log {β₀ : ℝ} (_hβ₀0 : 0 < β₀) (hβ₀ : β₀ < 1 / 2) :
    ∃ c > 0, ∀ {L R r α β : ℝ} {n : ℕ} {A : (Fin n → ℝ) → Measure ℝ},
      0 < L → 0 < R → 0 < r → L * r < 1 / 2 →
      0 < α → α < min r R → 0 < β → β ≤ β₀ →
      IsRandomizedAlg A →
      (∀ μ, IsAdmissibleDist L R r μ → estRisk μ A α ≤ β) →
      c * (1 - 2 * L * r) * Real.log (1 / β) / (L ^ 2 * α ^ 2) ≤ (n : ℝ) := by
  have h12β₀ : 0 < 1 - 2 * β₀ := by linarith
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  refine ⟨min (1 / 48 : ℝ) ((1 - 2 * β₀) ^ 2 / (16 * Real.log 8)),
    lt_min (by norm_num) (by positivity), ?_⟩
  intro L R r α β n A hL hR hr hLr hα0 hα hβ0 hβ_le hA hrisk
  have hβ : β < 1 / 2 := lt_of_le_of_lt hβ_le hβ₀
  have hw_pos : 0 < 1 - 2 * L * r := by linarith
  have hlogβ_pos : 0 < Real.log (1 / β) := Real.log_pos ((one_lt_div hβ0).mpr (by linarith))
  by_cases hsmall : β ≤ 1 / 8
  · obtain ⟨kl, _, hkl_le, _, hbh⟩ := propLB1_kl_bounds hL hR hr hLr hα0 hα hA hrisk
    have hlog_le : -kl ≤ Real.log (4 * β) :=
      (Real.log_le_log (Real.exp_pos _) (by linarith)).trans_eq' (Real.log_exp _)
    have hlog4 : 3 * Real.log 4 ≤ 2 * Real.log (1 / β) := by
      have h64 : (4 : ℝ) ^ 3 ≤ (1 / β) ^ 2 := (by norm_num : (4 : ℝ) ^ 3 = 8 ^ 2).trans_le
        (pow_le_pow_left₀ (by norm_num) ((le_div_iff₀ hβ0).mpr (by linarith)) 2)
      simpa [Real.log_pow] using Real.log_le_log (by norm_num) h64
    have heq : -Real.log (4 * β) = Real.log (1 / β) - Real.log 4 := by
      rw [Real.log_mul (by norm_num) hβ0.ne', one_div, Real.log_inv]; ring
    have h13 : (1 / 3 : ℝ) * Real.log (1 / β) ≤
        (n : ℝ) * (16 * L ^ 2 * α ^ 2 / (1 - 2 * L * r)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left h13 hw_pos.le
    have heq' : (1 - 2 * L * r) * ((n : ℝ) * (16 * L ^ 2 * α ^ 2 / (1 - 2 * L * r))) =
        (n : ℝ) * (16 * L ^ 2 * α ^ 2) := by field_simp [hw_pos.ne']
    refine le_trans (b := (1 / 48 : ℝ) * (1 - 2 * L * r) * Real.log (1 / β) / (L ^ 2 * α ^ 2))
      (by gcongr; exact min_le_left _ _) ((div_le_iff₀ (by positivity)).mpr (by linarith))
  · push Not at hsmall
    have hlog_le8 : Real.log (1 / β) ≤ Real.log 8 :=
      Real.log_le_log (by positivity) ((div_le_iff₀ hβ0).mpr (by linarith))
    have hpin := propLB1_pinsker hL hR hr hLr hα0 hα hβ0 hβ hA hrisk
    have hsq : (1 - 2 * β₀) ^ 2 ≤ (1 - 2 * β) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hrat : Real.log (1 / β) / Real.log 8 ≤ 1 := (div_le_one hlog8).mpr hlog_le8
    have hnum : ((1 - 2 * β₀) ^ 2 / (16 * Real.log 8)) * (1 - 2 * L * r) * Real.log (1 / β) ≤
        (1 - 2 * L * r) * (1 - 2 * β) ^ 2 / 16 := calc
      ((1 - 2 * β₀) ^ 2 / (16 * Real.log 8)) * (1 - 2 * L * r) * Real.log (1 / β)
          = ((1 - 2 * L * r) * (1 - 2 * β₀) ^ 2 / 16) * (Real.log (1 / β) / Real.log 8) := by
            field_simp [hlog8.ne']
      _ ≤ ((1 - 2 * L * r) * (1 - 2 * β) ^ 2 / 16) * 1 := by gcongr
      _ = (1 - 2 * L * r) * (1 - 2 * β) ^ 2 / 16 := mul_one _
    exact (by gcongr; exact min_le_right _ _ : _ ≤ ((1 - 2 * β₀) ^ 2 / (16 * Real.log 8)) *
      (1 - 2 * L * r) * Real.log (1 / β) / (L ^ 2 * α ^ 2)).trans
      (((div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring)).trans hpin)

end PropLB1

/-! ### Local Pure-DP Lower Bound (`propLB2`) -/

section PropLB2

private lemma propLB2_core {L R r ε α β : ℝ} {n : ℕ} {A : (Fin n → ℝ) → Measure ℝ}
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r ≤ 1 / 2)
    (hε : 0 < ε) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hA : IsPureDPAlg A ε) (hrisk : ∀ μ, IsAdmissibleDist L R r μ → estRisk μ A α ≤ β)
    {m₁ m₂ c : ℝ} (hm₁ : m₁ ∈ Set.Icc (-R) R) (hm₂ : m₂ ∈ Set.Icc (-R) R)
    (hsep : 2 * α < |m₁ - m₂|) (S R' : Set ℝ) (hc_ne : c ≠ 0)
    (hS : MeasurableSet S) (hR' : MeasurableSet R')
    (hDisj1 : Disjoint S R') (hUnion1 : (S ∪ R' : Set ℝ) =ᵐ[volume] Set.Icc (m₁ - r) (m₁ + r))
    (hDisj2 : Disjoint ((fun x ↦ x + c) '' S) R')
    (hUnion2 : (((fun x ↦ x + c) '' S) ∪ R' : Set ℝ) =ᵐ[volume] Set.Icc (m₂ - r) (m₂ + r))
    (hMneg : -(R + r + 2) ∉ S) (hMpos : R + r + 2 ∉ S)
    (hS_pos : 0 < (shiftAdmissible L R r m₁).real S) :
    Real.log (1 / (2 * β)) / ((shiftAdmissible L R r m₁).real S * ε) ≤ (n : ℝ) := by
  rcases (isPureDPAlg_iff A ε).mp hA with ⟨hArand, hAdp⟩
  rcases (isRandomizedAlg_iff A).mp hArand with ⟨hAprob, _⟩
  obtain ⟨hAdm₁, hMed₁⟩ := shiftAdmissible_isAdmissibleDist hL hR hr hLr hm₁
  obtain ⟨hAdm₂, hMed₂⟩ := shiftAdmissible_isAdmissibleDist hL hR hr hLr hm₂
  have _ := hAdm₁.prob; have _ := hAdm₂.prob
  let D₁ := shiftAdmissible L R r m₁; let D₂ := shiftAdmissible L R r m₂
  let P₁ : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ D₁
  let P₂ : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ D₂
  have _ : IsProbabilityMeasure (P₁.bind A) := by rw [bind_eq_comp_toKernel hArand]; infer_instance
  let Tn : (Fin n → ℝ) → (Fin n → ℝ) := fun X i ↦ shiftMap S c (X i)
  have hT_meas : Measurable (shiftMap S c) := measurable_shiftMap hS c
  have hTn_meas : Measurable Tn := Measurable.of_eval fun i ↦ hT_meas.comp (measurable_pi_apply i)
  have hD_map : D₁.map (shiftMap S c) = D₂ :=
    map_shiftAdmissible S R' hS hR' hDisj1 hUnion1 hDisj2 hUnion2 hMneg hMpos
  let E₂ : Set ℝ := {ω : ℝ | |ω - m₂| < α}
  have hE₂ : MeasurableSet E₂ := measurableSet_abs_sub_lt m₂ α
  have hP₁_E₂ : (P₁.bind A).real E₂ ≤ β :=
    ((by rw [estRisk_def, hMed₁]; exact measureReal_mono (real_ball_subset_abs_ge hsep) :
      (P₁.bind A).real E₂ ≤ estRisk D₁ A α)).trans (hrisk D₁ hAdm₁)
  have hP₂_E₂ : 1 - β ≤ (P₂.bind A).real E₂ := by
    have hMed₂' : popMedian D₂ = m₂ := hMed₂
    dsimp [P₂]; simpa [E₂, hMed₂'] using ball_real_ge_of_estRisk_le hArand (hrisk D₂ hAdm₂)
  classical
  let f1 : ℝ → ℝ := fun y ↦ if y ∈ S then Real.exp (-ε) else 1
  let w : (Fin n → ℝ) → ℝ := fun X ↦ Real.exp (-ε * (hammingDist X (Tn X) : ℝ))
  let q : (Fin n → ℝ) → ℝ := fun X ↦ 1 - (A (Tn X)).real E₂
  have hw_eq_prod : ∀ X, w X = ∏ i : Fin n, f1 (X i) := fun X ↦ by
    have hpow : -ε * (hammingDist X (Tn X) : ℝ) = ∑ i : Fin n, if X i ∈ S then -ε else 0 := by
      rw [shiftMap_hammingDist_eq S hc_ne X, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    dsimp [w]; rw [hpow, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by dsimp [f1]; split_ifs <;> simp
  have hw_bnd : ∀ X, 0 ≤ w X ∧ w X ≤ 1 := fun X ↦ ⟨(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))⟩
  have hw_int : Integrable w P₁ := Integrable.of_bound (Measurable.aestronglyMeasurable <| by
    rw [show w = fun X ↦ ∏ i : Fin n, f1 (X i) from funext hw_eq_prod]
    exact Finset.measurable_prod Finset.univ fun i _ ↦
      (Measurable.ite hS measurable_const measurable_const).comp (measurable_pi_apply i))
    1 (ae_of_all P₁ fun X ↦ by rw [Real.norm_of_nonneg (hw_bnd X).1]; exact (hw_bnd X).2)
  have hAT_int := integrable_alg_real (P := P₁) hArand hTn_meas hE₂
  have hA_int : Integrable (fun X : Fin n → ℝ ↦ (A X).real E₂) P₁ :=
    integrable_alg_real (P := P₁) hArand measurable_id hE₂
  have hq_int : Integrable q P₁ := (integrable_const 1).sub hAT_int
  have hpt : ∀ X : Fin n → ℝ, w X - q X ≤ (A X).real E₂ := fun X ↦ by
    have _ := hAprob (Tn X); have _ := hAprob X
    have hdp := ((hAdp.isApproxIndistinguishable_hammingDist_zero (Tn X)
      X).approxIndistinguishableReal hE₂).1
    rw [hammingDist_comm] at hdp; simp only [add_zero] at hdp
    have hmul : w X * (A (Tn X)).real E₂ ≤ (A X).real E₂ :=
      (mul_le_mul_of_nonneg_left hdp (hw_bnd X).1).trans_eq
        (by dsimp [w]; rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp)
    have hq_nn : 0 ≤ q X := sub_nonneg.mpr measureReal_le_one
    exact (by dsimp [q]; nlinarith [(hw_bnd X).2] : w X - q X ≤ w X * (A (Tn X)).real E₂).trans
      hmul
  have hint_q : ∫ X, q X ∂P₁ ≤ β := by
    rw [integral_sub (integrable_const 1) hAT_int, integral_const, probReal_univ, smul_eq_mul,
      mul_one, ← map_bind_real_eq_integral hT_meas hD_map hArand hE₂]; linarith
  have hint_w : ∫ X, w X ∂P₁ ≤ 2 * β := by
    have h1 := (integral_sub hw_int hq_int).symm.trans_le (integral_mono (hw_int.sub hq_int)
      hA_int hpt)
    rw [← bind_real_eq_integral hArand hE₂] at h1; linarith
  have hf1_eval : ∫ y, f1 y ∂D₁ = 1 - D₁.real S * (1 - Real.exp (-ε)) := by
    rw [show f1 = fun y ↦ 1 - (1 - Real.exp (-ε)) * S.indicator (fun _ ↦ 1) y from funext
        fun y ↦ by dsimp [f1]; split_ifs with hy <;> simp [hy],
      integral_sub (integrable_const 1) (((integrable_const 1).indicator hS).const_mul _),
      integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul,
      integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]; ring
  have hw_eval : ∫ X, w X ∂P₁ = (1 - D₁.real S * (1 - Real.exp (-ε))) ^ n := by
    rw [show w = fun X ↦ ∏ i : Fin n, f1 (X i) from funext hw_eq_prod,
      MeasureTheory.integral_fintype_prod_eq_pow (μ := D₁) f1, Fintype.card_fin, hf1_eval]
  set p₁ : ℝ := D₁.real S
  have hconv : Real.exp (-p₁ * ε) ≤ 1 - p₁ * (1 - Real.exp (-ε)) := by
    have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-ε))
      (sub_nonneg.mpr measureReal_le_one) hS_pos.le (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
    linarith [show Real.exp (-p₁ * ε) = Real.exp (p₁ * (-ε)) by ring_nf]
  have hpow : Real.exp (-(n : ℝ) * p₁ * ε) ≤ 2 * β :=
    ((by rw [← Real.exp_nat_mul]; congr 1; ring : Real.exp (-(n : ℝ) * p₁ * ε) =
      (Real.exp (-p₁ * ε)) ^ n).le.trans (pow_le_pow_left₀ (Real.exp_pos _).le hconv n)).trans
      (hw_eval ▸ hint_w)
  have hlog := (Real.log_le_log (Real.exp_pos _) hpow).trans_eq' (Real.log_exp _)
  rw [show Real.log (2 * β) = -Real.log (1 / (2 * β)) by rw [one_div, Real.log_inv, neg_neg]]
    at hlog
  exact (div_le_iff₀ (mul_pos hS_pos hε)).mpr (by linarith)

private lemma propLB2_ico_shift {L R r ε α β m₁ δ : ℝ} {n : ℕ}
    {A : (Fin n → ℝ) → Measure ℝ}
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r ≤ 1 / 2)
    (hε : 0 < ε) (hα0 : 0 < α) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hA : IsPureDPAlg A ε) (hrisk : ∀ μ, IsAdmissibleDist L R r μ → estRisk μ A α ≤ β)
    (hm₁ : m₁ ∈ Set.Icc (-R) R) (hm₂ : m₁ + δ ∈ Set.Icc (-R) R)
    (hsep : 2 * α < δ) (hδ2r : δ < 2 * r) :
    Real.log (1 / (2 * β)) / (L * δ * ε) ≤ (n : ℝ) := by
  have hδ0 : 0 < δ := by linarith
  set S : Set ℝ := Set.Ico (m₁ - r) (m₁ - r + δ); set R' : Set ℝ := Set.Ico (m₁ - r + δ) (m₁ + r)
  have himg : (fun x ↦ x + 2 * r) '' S = Set.Ico (m₁ + r) (m₁ + r + δ) := by
    rw [image_add_Ico]; congr 1 <;> ring
  have hunion2 : (((fun x ↦ x + 2 * r) '' S) ∪ R' : Set ℝ) =ᵐ[volume]
      Set.Icc ((m₁ + δ) - r) ((m₁ + δ) + r) := by
    rw [himg, Set.union_comm, show R' = Set.Ico ((m₁ + δ) - r) (m₁ + r) by dsimp [R']; ring_nf,
      show m₁ + r + δ = (m₁ + δ) + r by ring,
      Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)]
    exact Ico_ae_eq_Icc
  have hS_eval : (shiftAdmissible L R r m₁).real S = L * δ := by
    rw [(shiftAdmissible_real_Icc_or_Ico hL hm₁ (m₁ - r) (m₁ - r + δ)
      le_rfl (by linarith) (by linarith)).1]; ring
  simpa [hS_eval] using propLB2_core hL hR hr hLr hε hβ0 hβ hA hrisk hm₁ hm₂
    (by rw [show m₁ - (m₁ + δ) = -δ by ring, abs_neg, abs_of_pos hδ0]; exact hsep) S R'
    (by linarith : 2 * r ≠ 0) measurableSet_Ico measurableSet_Ico
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1.2 h2.1)
    (by rw [Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)]; exact Ico_ae_eq_Icc)
    (by rw [himg]; exact Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.1 h2.2) hunion2
    (fun h ↦ by linarith [h.1, hm₁.1]) (fun h ↦ by linarith [h.2, hm₁.2, hδ2r])
    (by rw [hS_eval]; positivity)

/-- Exact pure-DP local sample-complexity lower bound: for all `0 < L, R, r` with `L * r ≤ 1 / 2`,
`0 < ε`, `α ∈ (0, min r R)`, `β ∈ (0, 1 / 2)`, and any pure `ε`-DP randomized algorithm `A`
achieving risk at most `β` on every `(L, R, r)`-admissible distribution,
`n ≥ Real.log (1 / (2 * β)) / (4 * ε * L * α)`. -/
theorem propLB2_exact {L R r ε α β : ℝ} {n : ℕ} {A : (Fin n → ℝ) → Measure ℝ}
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r ≤ 1 / 2)
    (hε : 0 < ε) (hα0 : 0 < α) (hα : α < min r R) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hA : IsPureDPAlg A ε)
    (hrisk : ∀ μ, IsAdmissibleDist L R r μ → estRisk μ A α ≤ β) :
    Real.log (1 / (2 * β)) / (4 * ε * L * α) ≤ (n : ℝ) := by
  have hαr : α < r := lt_of_lt_of_le hα (min_le_left r R)
  have hαR : α < R := lt_of_lt_of_le hα (min_le_right r R)
  have hlog_pos : 0 < Real.log (1 / (2 * β)) :=
    Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith))
  by_cases h2αR : 2 * α < R
  · set η : ℝ := min α (min ((R - 2 * α) / 2) (r - α))
    have hη_pos : 0 < η := lt_min hα0 (lt_min (by linarith) (by linarith))
    have hη1 : η ≤ α := min_le_left _ _
    have hη2 : η ≤ (R - 2 * α) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hη3 : η ≤ r - α := (min_le_right _ _).trans (min_le_right _ _)
    exact (div_le_div_of_nonneg_left hlog_pos.le (by positivity)
      (by nlinarith [mul_pos hL hε] : L * (2 * α + η) * ε ≤ 4 * ε * L * α)).trans
      (propLB2_ico_shift hL hR hr hLr hε hα0 hβ0 hβ hA hrisk (m₁ := 0) (δ := 2 * α + η)
        ⟨by linarith, hR.le⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  · push Not at h2αR
    by_cases hRr : R < r
    · exact (div_le_div_of_nonneg_left hlog_pos.le (by positivity)
        (by nlinarith [mul_pos hL hε] : L * (2 * R) * ε ≤ 4 * ε * L * α)).trans
        (propLB2_ico_shift hL hR hr hLr hε hα0 hβ0 hβ hA hrisk (m₁ := -R) (δ := 2 * R)
          ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
    · push Not at hRr
      set S : Set ℝ := Set.Icc (-R - r) (-R + r)
      have hS_eval : (shiftAdmissible L R r (-R)).real S = 2 * L * r := by
        rw [(shiftAdmissible_real_Icc_or_Ico hL ⟨le_rfl, by linarith⟩ (-R - r) (-R + r)
          le_rfl (by linarith) le_rfl).2]; ring
      have hcore := propLB2_core hL hR hr hLr hε hβ0 hβ hA hrisk
        ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
        (by rw [show -R - R = -(2 * R) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
        S ∅ (by linarith : 2 * R ≠ 0) measurableSet_Icc MeasurableSet.empty
        (Set.disjoint_empty S) (by simp [S]) (Set.disjoint_empty _)
        (by rw [image_add_Icc, Set.union_empty, show -R - r + 2 * R = R - r by ring,
          show -R + r + 2 * R = R + r by ring])
        (fun h ↦ by linarith [h.1]) (fun h ↦ by linarith [h.2]) (by rw [hS_eval]; positivity)
      rw [hS_eval] at hcore
      exact (div_le_div_of_nonneg_left hlog_pos.le (by positivity)
        (by nlinarith [mul_pos hL hε] : 2 * L * r * ε ≤ 4 * ε * L * α)).trans hcore

/-- Uniform pure-DP local lower bound: for any `β₀ ∈ (0, 1 / 2)`, there exists `c > 0` depending
only on `β₀` such that whenever `0 < L, R, r` with `L * r ≤ 1 / 2`, `0 < ε`, `α ∈ (0, min r R)`,
`0 < β ≤ β₀`, and `A` is pure `ε`-DP with risk at most `β` on every `(L, R, r)`-admissible
distribution, `n ≥ c * Real.log (1 / β) / (ε * L * α)`. -/
theorem propLB2_of_le {β₀ : ℝ} (hβ₀0 : 0 < β₀) (hβ₀ : β₀ < 1 / 2) :
    ∃ c > 0, ∀ {L R r ε α β : ℝ} {n : ℕ} {A : (Fin n → ℝ) → Measure ℝ},
      0 < L → 0 < R → 0 < r → L * r ≤ 1 / 2 →
      0 < ε → 0 < α → α < min r R → 0 < β → β ≤ β₀ →
      IsPureDPAlg A ε →
      (∀ μ, IsAdmissibleDist L R r μ → estRisk μ A α ≤ β) →
      c * Real.log (1 / β) / (ε * L * α) ≤ (n : ℝ) := by
  have hlogβ₀ : 0 < Real.log (1 / β₀) := Real.log_pos ((one_lt_div hβ₀0).mpr (by linarith))
  have hlog2β₀ : 0 < Real.log (1 / (2 * β₀)) :=
    Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith))
  refine ⟨Real.log (1 / (2 * β₀)) / (4 * Real.log (1 / β₀)), by positivity, ?_⟩
  intro L R r ε α β n A hL hR hr hLr hε hα0 hα hβ0 hβ_le hA hrisk
  have hβ : β < 1 / 2 := lt_of_le_of_lt hβ_le hβ₀
  have hsplit (t : ℝ) (ht : 0 < t) : Real.log (1 / (2 * t)) = Real.log (1 / t) - Real.log 2 := by
    rw [show 1 / (2 * t) = (1 / t) / 2 by ring, Real.log_div (by positivity) (by norm_num)]
  have h2 : Real.log 2 * Real.log (1 / β₀) ≤ Real.log 2 * Real.log (1 / β) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left zero_le_one hβ0 hβ_le)) (Real.log_nonneg (by norm_num))
  have hnum : (Real.log (1 / (2 * β₀)) / (4 * Real.log (1 / β₀))) * Real.log (1 / β) ≤
      Real.log (1 / (2 * β)) / 4 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num),
      hsplit β₀ hβ₀0, hsplit β hβ0]; linarith
  exact ((div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring)).trans
    (propLB2_exact hL hR hr hLr hε hα0 hα hβ0 hβ hA hrisk)

end PropLB2

/-! ### Global Pure-DP Lower Bound (`propLB3`) -/

section PropLB3

private lemma propLB3_core {L R r ε α β : ℝ} {n : ℕ} {A : (Fin n → ℝ) → Measure ℝ}
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r ≤ 1 / 2)
    (hε : 0 < ε) (_hα0 : 0 < α) (hA : IsPureDPAlg A ε)
    (hrisk : ∀ μ, IsAdmissibleDist L R r μ → estRisk μ A α ≤ β)
    {N : ℕ} (hN : 2 ≤ N) (m : Fin N → ℝ) (hm_mem : ∀ j, m j ∈ Set.Icc (-R) R)
    (hm_sep : ∀ i j, i ≠ j → 2 * α ≤ |m i - m j|)
    {p : ℝ} (hp0 : 0 < p) (hNbp : 1 < (N : ℝ) * (1 - β - p)) :
    p * Real.log ((N : ℝ) * (1 - β - p)) / (2 * ε * L * r) ≤ (n : ℝ) := by
  classical
  rcases (isPureDPAlg_iff A ε).mp hA with ⟨hArand, hAdp⟩
  rcases (isRandomizedAlg_iff A).mp hArand with ⟨hAprob, _⟩
  have _ : NeZero N := ⟨by omega⟩
  have h1bp_pos : 0 < 1 - β - p := by_contra fun h ↦ by
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) (not_lt.mp h)]
  let D : Fin N → Measure ℝ := fun j ↦ shiftAdmissible L R r (m j)
  have hAdm : ∀ j, IsAdmissibleDist L R r (D j) ∧ popMedian (D j) = m j := fun j ↦
    shiftAdmissible_isAdmissibleDist hL hR hr hLr (hm_mem j)
  have _ : ∀ j, IsProbabilityMeasure (D j) := fun j ↦ (hAdm j).1.prob
  let P : Fin N → Measure (Fin n → ℝ) := fun j ↦ Measure.pi fun _ ↦ D j
  let S : Set ℝ := Set.Icc (m 0 - r) (m 0 + r); have hS : MeasurableSet S := measurableSet_Icc
  let Tn : Fin N → (Fin n → ℝ) → (Fin n → ℝ) := fun j X i ↦ shiftMap S (m j - m 0) (X i)
  have hTn_meas : ∀ j, Measurable (Tn j) := fun j ↦
    Measurable.of_eval fun i ↦ (measurable_shiftMap hS _).comp (measurable_pi_apply i)
  have hD_map : ∀ j, (D 0).map (shiftMap S (m j - m 0)) = D j :=
    fun j ↦ map_shiftAdmissible_full (hm_mem 0)
  let ind : ℝ → ℝ := S.indicator fun _ ↦ 1
  let K : (Fin n → ℝ) → ℝ := fun X ↦ ∑ i : Fin n, ind (X i)
  have hK_meas : Measurable K := Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_const.indicator hS).comp (measurable_pi_apply i)
  have hK_bnd : ∀ X, 0 ≤ K X ∧ K X ≤ (n : ℝ) := fun X ↦
    ⟨Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (X i),
      calc K X ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
            Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
        _ = (n : ℝ) := by simp⟩
  have hK_int : Integrable K (P 0) := Integrable.of_bound hK_meas.aestronglyMeasurable (n : ℝ)
    (ae_of_all (P 0) fun X ↦ by rw [Real.norm_of_nonneg (hK_bnd X).1]; exact (hK_bnd X).2)
  have hD0_S : (D 0).real S = 2 * L * r := by
    rw [(shiftAdmissible_real_Icc_or_Ico hL (hm_mem 0) (m 0 - r) (m 0 + r)
      le_rfl (by linarith) le_rfl).2]; ring
  have hK_mean : ∫ X, K X ∂(P 0) = 2 * L * r * (n : ℝ) := by
    have hcoord (i : Fin n) : Integrable (fun X : Fin n → ℝ ↦ ind (X i)) (P 0) :=
      Integrable.of_bound ((measurable_const.indicator hS).comp
        (measurable_pi_apply i)).aestronglyMeasurable 1 (ae_of_all (P 0) fun X ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (X i))]
        exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one))
    have hsum_int : ∀ s : Finset (Fin n),
        Integrable (fun X ↦ ∑ i ∈ s, ind (X i)) (P 0) ∧
          ∫ X, (∑ i ∈ s, ind (X i)) ∂(P 0) = ∑ i ∈ s, ∫ X, ind (X i) ∂(P 0) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => exact ⟨integrable_zero _ _ _, by simp⟩
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ⟨(hcoord a).add ih.1, (integral_add (hcoord a) ih.1).trans (by rw [ih.2])⟩
    have heval (i : Fin n) : ∫ X : Fin n → ℝ, ind (X i) ∂(P 0) = 2 * L * r := by
      rw [MeasureTheory.integral_comp_eval ((measurable_const.indicator hS).aestronglyMeasurable),
        integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one, hD0_S]
    change ∫ X, (∑ i ∈ Finset.univ, ind (X i)) ∂(P 0) = _
    rw [(hsum_int Finset.univ).2]; simp_rw [heval, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  let M_bd : ℝ := 2 * L * r * (n : ℝ) / p; let G : Set (Fin n → ℝ) := {X | K X ≤ M_bd}
  have hG_meas : MeasurableSet G := measurableSet_le hK_meas measurable_const
  have hmarkov : (P 0).real Gᶜ ≤ p := by
    rw [show Gᶜ = {X | M_bd < K X} by ext X; simp [G]]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [show {X : Fin 0 → ℝ | M_bd < K X} = ∅ by ext X; simp [M_bd, K], measureReal_empty]
      exact hp0.le
    · have hM_pos : 0 < M_bd := by dsimp [M_bd]; positivity
      exact (mul_le_mul_iff_right₀ hM_pos).mp ((mul_le_mul_of_nonneg_left (measureReal_mono
        (Set.ofPred_subset_ofPred.mpr fun _ hX ↦ le_of_lt hX)) hM_pos.le).trans
        ((mul_meas_ge_le_integral_of_nonneg (ae_of_all (P 0) fun X ↦ (hK_bnd X).1) hK_int
          M_bd).trans_eq (by rw [hK_mean]; dsimp [M_bd]; field_simp [hp0.ne'])))
  let B : Fin N → Set ℝ := fun j ↦ {ω : ℝ | |ω - m j| < α}
  have hB_meas : ∀ j, MeasurableSet (B j) := fun j ↦ measurableSet_abs_sub_lt (m j) α
  have hB_disj : Pairwise fun i j ↦ Disjoint (B i) (B j) := fun i j hij ↦
    Set.disjoint_left.mpr fun ω hωi hωj ↦ by
      have htri := abs_sub (ω - m j) (ω - m i)
      rw [show ω - m j - (ω - m i) = m i - m j by ring] at htri
      linarith [hm_sep i j hij, show |ω - m i| < α from hωi, show |ω - m j| < α from hωj]
  have hB_lower (j : Fin N) :
      (1 - β - p) * Real.exp (-M_bd * ε) ≤ ((P 0).bind A).real (B j) := by
    have hPj_B : 1 - β ≤ ((P j).bind A).real (B j) := by
      dsimp [P]
      simpa [B, (hAdm j).2] using ball_real_ge_of_estRisk_le hArand (hrisk (D j) (hAdm j).1)
    have hmap_int : ((P j).bind A).real (B j) = ∫ X, (A (Tn j X)).real (B j) ∂(P 0) :=
      map_bind_real_eq_integral (measurable_shiftMap hS _) (hD_map j) hArand (hB_meas j)
    have hAT_int := integrable_alg_real (P := P 0) hArand (hTn_meas j) (hB_meas j)
    have hA_int : Integrable (fun X : Fin n → ℝ ↦ (A X).real (B j)) (P 0) :=
      integrable_alg_real (P := P 0) hArand measurable_id (hB_meas j)
    have hsplit := (integral_add_compl hG_meas hAT_int).symm
    have hGc_le : ∫ X in Gᶜ, (A (Tn j X)).real (B j) ∂(P 0) ≤ (P 0).real Gᶜ := by
      simpa [Measure.real, smul_eq_mul, mul_one] using setIntegral_mono_on hAT_int.integrableOn
        (integrableOn_const (C := (1 : ℝ))) hG_meas.compl fun X _ ↦ by
          have _ := hAprob (Tn j X); exact measureReal_le_one
    have hG_le : ∫ X in G, (A (Tn j X)).real (B j) ∂(P 0) ≤
        Real.exp (M_bd * ε) * ((P 0).bind A).real (B j) := by
      have hdp_on : ∀ X ∈ G,
          (A (Tn j X)).real (B j) ≤ Real.exp (M_bd * ε) * (A X).real (B j) := fun X hX ↦ by
        have _ := hAprob (Tn j X); have _ := hAprob X
        have hdp := ((hAdp.isApproxIndistinguishable_hammingDist_zero (Tn j X)
          X).approxIndistinguishableReal (hB_meas j)).1
        simp only [add_zero] at hdp
        have hKeq : K X = ((Finset.univ.filter fun i ↦ X i ∈ S).card : ℝ) := by
          rw [Finset.card_filter]; simp only [K, ind, Set.indicator_apply, Nat.cast_sum,
            Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        have hham_le : (hammingDist (Tn j X) X : ℝ) ≤ M_bd := by
          rw [hammingDist_comm]
          exact ((by rw [hKeq]; exact_mod_cast shiftMap_hammingDist_le S (m j - m 0) X :
            (hammingDist X (Tn j X) : ℝ) ≤ K X)).trans hX
        exact hdp.trans (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hham_le hε.le)) measureReal_nonneg)
      have hmono := setIntegral_mono_on hAT_int.integrableOn (hA_int.const_mul _).integrableOn
        hG_meas hdp_on
      rw [integral_const_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left
        ((setIntegral_le_integral hA_int (ae_of_all _ fun _ ↦ measureReal_nonneg)).trans_eq
          (bind_real_eq_integral hArand (hB_meas j)).symm) (Real.exp_pos _).le)
    have hmul : 1 - β - p ≤ Real.exp (M_bd * ε) * ((P 0).bind A).real (B j) := by linarith
    exact (mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-M_bd * ε)).le).trans_eq
      (by rw [mul_comm, ← mul_assoc, ← Real.exp_add]; ring_nf; simp)
  have hsum_le : (N : ℝ) * (1 - β - p) * Real.exp (-M_bd * ε) ≤ 1 := by
    have _ : IsProbabilityMeasure ((P 0).bind A) := by
      rw [bind_eq_comp_toKernel hArand]; infer_instance
    exact ((Finset.sum_le_sum fun j _ ↦ hB_lower j).trans_eq' (by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc])).trans
      ((measureReal_iUnion_fintype (μ := (P 0).bind A) hB_disj hB_meas).symm.trans_le
        measureReal_le_one)
  have hexp_le : Real.exp (-M_bd * ε) ≤ 1 / ((N : ℝ) * (1 - β - p)) :=
    (le_div_iff₀ (by positivity : 0 < (N : ℝ) * (1 - β - p))).mpr (by linarith)
  have hlog : Real.log ((N : ℝ) * (1 - β - p)) ≤ M_bd * ε := by
    have h1 := (Real.log_le_log (Real.exp_pos _) hexp_le).trans_eq' (Real.log_exp _)
    rw [one_div, Real.log_inv] at h1; linarith
  rw [show M_bd * ε = (2 * ε * L * r * (n : ℝ)) / p by dsimp [M_bd]; ring,
    le_div_iff₀ hp0] at hlog
  exact (div_le_iff₀ (by positivity : 0 < 2 * ε * L * r)).mpr (by linarith)

private lemma propLB3_large_R {L R r ε α β : ℝ} {n : ℕ} {A : (Fin n → ℝ) → Measure ℝ}
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r ≤ 1 / 2)
    (hε : 0 < ε) (hα0 : 0 < α) (hβ : β < 1 / 2)
    (h2αR : 2 * α < R) (hA : IsPureDPAlg A ε)
    (hrisk : ∀ μ, IsAdmissibleDist L R r μ → estRisk μ A α ≤ β) :
    (1 / 192 : ℝ) * Real.log (R / α + 1) / (ε * L * r) ≤ (n : ℝ) := by
  let k : ℕ := Nat.floor (R / α)
  have hk_ge2 : 2 ≤ k := Nat.le_floor (by norm_num; rw [le_div_iff₀ hα0]; linarith)
  let N : ℕ := k + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let m : Fin N → ℝ := fun j ↦ -R + (j : ℝ) * (2 * R / (k : ℝ))
  have hm_mem : ∀ j, m j ∈ Set.Icc (-R) R := fun j ↦ by
    have h1 : (j : ℝ) * (2 * R / (k : ℝ)) ≤ (k : ℝ) * (2 * R / (k : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ j.2)
        (div_nonneg (by positivity) hk_pos.le)
    rw [mul_div_cancel₀ _ hk_pos.ne'] at h1
    exact ⟨by dsimp [m]; linarith [show 0 ≤ (j : ℝ) * (2 * R / (k : ℝ)) by positivity],
      by dsimp [m]; linarith⟩
  have hm_sep : ∀ i j, i ≠ j → 2 * α ≤ |m i - m j| := fun i j hij ↦ by
    have hdiff_ge1 : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
      have hne : (i : ℤ) - (j : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hij)
      exact_mod_cast Int.one_le_abs hne
    have hstep : 2 * α ≤ 2 * R / (k : ℝ) := (le_div_iff₀ hk_pos).mpr (by
      have hmul := mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg hR.le hα0.le))
        (by positivity : 0 ≤ 2 * α)
      rw [show 2 * α * (R / α) = 2 * R by field_simp [hα0.ne']] at hmul; linarith)
    have heq : |m i - m j| = |(i : ℝ) - (j : ℝ)| * (2 * R / (k : ℝ)) := by
      rw [show m i - m j = ((i : ℝ) - (j : ℝ)) * (2 * R / (k : ℝ)) by dsimp [m]; ring,
        abs_mul, abs_of_pos (div_pos (by positivity) hk_pos)]
    rw [heq]; nlinarith [div_pos (by positivity : 0 < 2 * R) hk_pos]
  have hN_ge : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
  have hpow6 : R / α + 1 < ((N : ℝ) * (7 / 16 : ℝ)) ^ 6 := by
    have hRa : R / α < (N : ℝ) := by
      simpa [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (R / α)
    have hmul : (N : ℝ) + 1 ≤ ((N : ℝ) * (7 / 16 : ℝ)) ^ 6 := calc
      (N : ℝ) + 1 ≤ (N : ℝ) * (4 / 3 : ℝ) := by linarith
      _ ≤ (N : ℝ) * ((3 : ℝ) ^ 5 * (7 / 16 : ℝ) ^ 6) :=
          mul_le_mul_of_nonneg_left (by norm_num) (by linarith)
      _ ≤ (N : ℝ) * ((N : ℝ) ^ 5 * (7 / 16 : ℝ) ^ 6) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hN_ge 5) (by positivity))
          (by linarith)
      _ = ((N : ℝ) * (7 / 16 : ℝ)) ^ 6 := by ring
    linarith
  have hcore := propLB3_core hL hR hr hLr hε hα0 hA hrisk (by omega : 2 ≤ N) m hm_mem hm_sep
    (p := 1 / 16) (by norm_num) (by nlinarith)
  have hlog_ge : (1 / 6 : ℝ) * Real.log (R / α + 1) ≤ Real.log ((N : ℝ) * (1 - β - 1 / 16)) := by
    have h1 := Real.log_le_log (by positivity) hpow6.le; rw [Real.log_pow] at h1
    linarith [Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith : 7 / 16 ≤ 1 - β - 1 / 16) (Nat.cast_nonneg N))]
  refine le_trans ?_ hcore
  rw [show (1 / 192 : ℝ) * Real.log (R / α + 1) / (ε * L * r) =
    (1 / 16 : ℝ) * ((1 / 6 : ℝ) * Real.log (R / α + 1)) / (2 * ε * L * r) by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_ge (by norm_num)) (by positivity)

private lemma propLB3_two_point_core {L R r ε α β p : ℝ} {n : ℕ}
    {A : (Fin n → ℝ) → Measure ℝ}
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r ≤ 1 / 2)
    (hε : 0 < ε) (hα0 : 0 < α) (hαR : α < R) (hA : IsPureDPAlg A ε)
    (hrisk : ∀ μ, IsAdmissibleDist L R r μ → estRisk μ A α ≤ β)
    (hp0 : 0 < p) (hbp : 1 < (2 : ℝ) * (1 - β - p)) :
    p * Real.log ((2 : ℝ) * (1 - β - p)) / (2 * ε * L * r) ≤ (n : ℝ) := by
  let m : Fin 2 → ℝ := ![-R, R]
  have hm_mem : ∀ j : Fin 2, m j ∈ Set.Icc (-R) R := fun j ↦ by
    fin_cases j <;> exact ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hm_sep : ∀ i j : Fin 2, i ≠ j → 2 * α ≤ |m i - m j| := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    · dsimp [m]; rw [show -R - R = -(2 * R) by ring, abs_neg, abs_of_pos (by linarith)]; linarith
    · dsimp [m]; rw [show R - -R = 2 * R by ring, abs_of_pos (by linarith)]; linarith
  simpa using propLB3_core hL hR hr hLr hε hα0 hA hrisk (le_rfl : 2 ≤ 2) m hm_mem hm_sep hp0
    (by norm_num; exact hbp)

/-- Global pure-DP sample-complexity lower bound: for all `0 < L, R, r` with `L * r ≤ 1 / 2`,
`0 < ε`, `α ∈ (0, min r R)`, `β ∈ (0, 1 / 2)` satisfying `2 * α < R ∨ β ≤ 1 / 4`, and any pure
`ε`-DP randomized algorithm `A` achieving risk at most `β` on every `(L, R, r)`-admissible
distribution, `n ≥ (1 / 192) * Real.log (R / α + 1) / (ε * L * r)`. -/
theorem propLB3 {L R r ε α β : ℝ} {n : ℕ} {A : (Fin n → ℝ) → Measure ℝ}
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r ≤ 1 / 2)
    (hε : 0 < ε) (hα0 : 0 < α) (hα : α < min r R) (_hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hreg : 2 * α < R ∨ β ≤ 1 / 4) (hA : IsPureDPAlg A ε)
    (hrisk : ∀ μ, IsAdmissibleDist L R r μ → estRisk μ A α ≤ β) :
    (1 / 192 : ℝ) * Real.log (R / α + 1) / (ε * L * r) ≤ (n : ℝ) := by
  by_cases h2αR : 2 * α < R
  · exact propLB3_large_R hL hR hr hLr hε hα0 hβ h2αR hA hrisk
  · push Not at h2αR
    have hβ_le : β ≤ 1 / 4 := hreg.resolve_left (not_lt.mpr h2αR)
    have hcore := propLB3_two_point_core hL hR hr hLr hε hα0
      (lt_of_lt_of_le hα (min_le_right r R)) hA hrisk (p := 1 / 8) (by norm_num) (by linarith)
    have hpow5 : R / α + 1 ≤ ((2 : ℝ) * (1 - β - 1 / 8)) ^ 5 :=
      (by linarith [(div_le_iff₀ hα0).mpr (by linarith : R ≤ 2 * α)] : R / α + 1 ≤ 3).trans
        ((by norm_num : (3 : ℝ) ≤ (5 / 4 : ℝ) ^ 5).trans
          (pow_le_pow_left₀ (by norm_num) (by linarith : (5 / 4 : ℝ) ≤ 2 * (1 - β - 1 / 8)) 5))
    have hlog_ge : (1 / 5 : ℝ) * Real.log (R / α + 1) ≤ Real.log (2 * (1 - β - 1 / 8)) := by
      have h1 := Real.log_le_log (by positivity) hpow5
      rw [Real.log_pow] at h1; norm_num at h1 ⊢; linarith
    have hlog_nn : 0 ≤ Real.log (R / α + 1) := Real.log_nonneg (by linarith [div_pos hR hα0])
    calc (1 / 192 : ℝ) * Real.log (R / α + 1) / (ε * L * r)
        ≤ (1 / 8 : ℝ) * ((1 / 5 : ℝ) * Real.log (R / α + 1)) / (2 * ε * L * r) := by
          rw [show (1 / 8 : ℝ) * ((1 / 5 : ℝ) * Real.log (R / α + 1)) / (2 * ε * L * r) =
            (1 / 80 : ℝ) * Real.log (R / α + 1) / (ε * L * r) by ring]; gcongr; norm_num
      _ ≤ (1 / 8 : ℝ) * Real.log (2 * (1 - β - 1 / 8)) / (2 * ε * L * r) := by gcongr
      _ ≤ (n : ℝ) := hcore

/-- Full-range uniform global pure-DP lower bound: for any `β₀ ∈ (0, 1 / 2)`, there exists `c > 0`
depending only on `β₀` such that for all `0 < L, R, r` with `L * r ≤ 1 / 2`, `0 < ε`,
`α ∈ (0, min r R)`, `0 < β ≤ β₀`, and any pure `ε`-DP randomized algorithm `A` achieving risk at
most `β` on every `(L, R, r)`-admissible distribution, `n ≥ c * Real.log (R / α + 1) / (ε * L * r)`.
-/
theorem propLB3_of_le {β₀ : ℝ} (_hβ₀0 : 0 < β₀) (hβ₀ : β₀ < 1 / 2) :
    ∃ c > 0, ∀ {L R r ε α β : ℝ} {n : ℕ} {A : (Fin n → ℝ) → Measure ℝ},
      0 < L → 0 < R → 0 < r → L * r ≤ 1 / 2 →
      0 < ε → 0 < α → α < min r R → 0 < β → β ≤ β₀ →
      IsPureDPAlg A ε →
      (∀ μ, IsAdmissibleDist L R r μ → estRisk μ A α ≤ β) →
      c * Real.log (R / α + 1) / (ε * L * r) ≤ (n : ℝ) := by
  set p₀ : ℝ := (1 - 2 * β₀) / 4; have hp₀_pos : 0 < p₀ := by dsimp [p₀]; linarith
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog12p : 0 < Real.log (1 + 2 * p₀) := Real.log_pos (by linarith)
  refine ⟨min (1 / 192 : ℝ) (p₀ * Real.log (1 + 2 * p₀) / (2 * Real.log 3)),
    lt_min (by norm_num) (by positivity), ?_⟩
  intro L R r ε α β n A hL hR hr hLr hε hα0 hα hβ0 hβ_le hA hrisk
  have hβ : β < 1 / 2 := lt_of_le_of_lt hβ_le hβ₀
  have hlog_nn : 0 ≤ Real.log (R / α + 1) := Real.log_nonneg (by linarith [div_pos hR hα0])
  by_cases h2αR : 2 * α < R
  · refine le_trans (b := (1 / 192 : ℝ) * Real.log (R / α + 1) / (ε * L * r))
      (by gcongr; exact min_le_left _ _)
      (propLB3 hL hR hr hLr hε hα0 hα hβ0 hβ (Or.inl h2αR) hA hrisk)
  · push Not at h2αR
    have hcore := propLB3_two_point_core hL hR hr hLr hε hα0
      (lt_of_lt_of_le hα (min_le_right r R)) hA hrisk hp₀_pos (by dsimp [p₀]; linarith)
    have hlog_le3 : Real.log (R / α + 1) ≤ Real.log 3 := Real.log_le_log (by positivity)
      (by linarith [(div_le_iff₀ hα0).mpr (by linarith : R ≤ 2 * α)])
    have hlog_ge : Real.log (1 + 2 * p₀) ≤ Real.log (2 * (1 - β - p₀)) :=
      Real.log_le_log (by linarith) (by dsimp [p₀]; linarith)
    have hrat : Real.log (R / α + 1) / Real.log 3 ≤ 1 := (div_le_one hlog3).mpr hlog_le3
    have hnum : (p₀ * Real.log (1 + 2 * p₀) / (2 * Real.log 3)) * Real.log (R / α + 1) ≤
        p₀ * Real.log (2 * (1 - β - p₀)) / 2 :=
      ((by field_simp [hlog3.ne'] : (p₀ * Real.log (1 + 2 * p₀) / (2 * Real.log 3)) *
        Real.log (R / α + 1) = (p₀ * Real.log (1 + 2 * p₀) / 2) *
          (Real.log (R / α + 1) / Real.log 3)).le.trans
        (mul_le_mul_of_nonneg_left hrat (by positivity))).trans
        (by rw [mul_one]; gcongr)
    refine le_trans
      (b := (p₀ * Real.log (1 + 2 * p₀) / (2 * Real.log 3)) * Real.log (R / α + 1) / (ε * L * r))
      (by gcongr; exact min_le_right _ _)
      (((div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring)).trans hcore)

end PropLB3

/-! ### Combined Minimax Sample-Complexity Lower Bound -/

section MinimaxSampleComplexity

private lemma exists_pureDP_of_minimaxRisk_lt {n : ℕ} {ε L R r α β' : ℝ}
    (hε : 0 ≤ ε) (hlt : minimaxRisk n ε L R r α < β') :
    ∃ A : (Fin n → ℝ) → Measure ℝ,
      IsPureDPAlg A ε ∧ ∀ μ, IsAdmissibleDist L R r μ → estRisk μ A α ≤ β' := by
  by_contra hnot; push Not at hnot
  have hge : β' ≤ minimaxRisk n ε L R r α :=
    le_minimaxRisk_of_forall hε fun A hA ↦ let ⟨μ, hμ, hr⟩ := hnot A hA; ⟨μ, hμ, hr.le⟩
  linarith

/-- Combined minimax risk lower-bound implication: for any fixed `c₀ ∈ (0, 1 / 2)` and
`β₀ ∈ (0, 1 / 2)`, there exists `c > 0` depending only on `(c₀, β₀)` such that whenever
`0 < L, R, r` with `L * r ≤ 1 / 2 - c₀`, `0 < ε`, `α ∈ (0, min r R)`, `0 < β ≤ β₀`, and
`minimaxRisk n ε L R r α ≤ β`, the sample size satisfies
`n ≥ c * (log (1 / β) / (L ^ 2 * α ^ 2) + log (1 / β) / (ε * L * α) +`
`log (R / α + 1) / (ε * L * r))`. -/
theorem minimaxRisk_le_implies_sample_ge {c₀ β₀ : ℝ} (hc₀0 : 0 < c₀) (_hc₀ : c₀ < 1 / 2)
    (hβ₀0 : 0 < β₀) (hβ₀ : β₀ < 1 / 2) :
    ∃ c > 0, ∀ {L R r ε α β : ℝ} {n : ℕ},
      0 < L → 0 < R → 0 < r → L * r ≤ 1 / 2 - c₀ →
      0 < ε → 0 < α → α < min r R → 0 < β → β ≤ β₀ →
      minimaxRisk n ε L R r α ≤ β →
      c * (Real.log (1 / β) / (L ^ 2 * α ^ 2) +
        Real.log (1 / β) / (ε * L * α) +
        Real.log (R / α + 1) / (ε * L * r)) ≤ (n : ℝ) := by
  set β₁ : ℝ := (β₀ + 1 / 2) / 2
  have hβ₁0 : 0 < β₁ := by dsimp [β₁]; linarith
  have hβ₀_lt_β₁ : β₀ < β₁ := by dsimp [β₁]; linarith
  have hβ₁_lt : β₁ < 1 / 2 := by dsimp [β₁]; linarith
  obtain ⟨c₁, hc₁, hLB1⟩ := propLB1_log hβ₁0 hβ₁_lt
  obtain ⟨c₂, hc₂, hLB2⟩ := propLB2_of_le hβ₁0 hβ₁_lt
  obtain ⟨c₃, hc₃, hLB3⟩ := propLB3_of_le hβ₁0 hβ₁_lt
  let c : ℝ := min (2 * c₀ * c₁) (min c₂ c₃) / 3
  refine ⟨c, div_pos (lt_min (by positivity) (lt_min hc₂ hc₃)) (by norm_num), ?_⟩
  intro L R r ε α β n hL hR hr hLr hε hα0 hα hβ0 hβ_le hmini
  have hLr_lt : L * r < 1 / 2 := by linarith
  have hT₃ : c₃ * Real.log (R / α + 1) / (ε * L * r) ≤ (n : ℝ) := by
    obtain ⟨A, hA, hrisk⟩ := exists_pureDP_of_minimaxRisk_lt hε.le
      (lt_of_le_of_lt hmini (lt_of_le_of_lt hβ_le hβ₀_lt_β₁))
    exact hLB3 hL hR hr hLr_lt.le hε hα0 hα hβ₁0 le_rfl hA hrisk
  let seq : ℕ → ℝ := fun k ↦ β + (β₁ - β) / ((k : ℝ) + 1)
  have hseq_tend : Tendsto seq atTop (nhds β) := by
    simpa [seq] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop).atTop_add
        tendsto_const_nhds))
  have hseq_mem (k : ℕ) : β < seq k ∧ seq k ≤ β₁ :=
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    ⟨by dsimp [seq]; linarith [div_pos (by linarith : 0 < β₁ - β) (by linarith : 0 < (k : ℝ) + 1)],
      by dsimp [seq]; linarith [div_le_self (by linarith : 0 ≤ β₁ - β) hk1]⟩
  have hcont_log : ContinuousAt (fun t : ℝ ↦ Real.log (1 / t)) β :=
    (continuousAt_const.div continuousAt_id hβ0.ne').log (div_pos one_pos hβ0).ne'
  have hlimit (K D : ℝ) (hK : ∀ k : ℕ, K * Real.log (1 / seq k) / D ≤ (n : ℝ)) :
      K * Real.log (1 / β) / D ≤ (n : ℝ) :=
    le_of_tendsto_of_tendsto ((tendsto_const_nhds.mul (hcont_log.tendsto.comp hseq_tend)).div_const
      _) tendsto_const_nhds (Eventually.of_forall hK)
  have hT₁ := hlimit (2 * c₀ * c₁) (L ^ 2 * α ^ 2) fun k ↦ by
    obtain ⟨hk_gt, hk_le⟩ := hseq_mem k
    obtain ⟨A, hA, hrisk⟩ := exists_pureDP_of_minimaxRisk_lt hε.le (lt_of_le_of_lt hmini hk_gt)
    have hlog_nn : 0 ≤ Real.log (1 / seq k) :=
      Real.log_nonneg ((one_le_div (hβ0.trans hk_gt)).mpr (by linarith [hk_le.trans hβ₁_lt.le]))
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) hlog_nn)
      (by positivity)).trans (hLB1 hL hR hr hLr_lt hα0 hα (hβ0.trans hk_gt) hk_le
        ((isPureDPAlg_iff A ε).mp hA).1 hrisk)
  have hT₂ := hlimit c₂ (ε * L * α) fun k ↦ by
    obtain ⟨hk_gt, hk_le⟩ := hseq_mem k
    obtain ⟨A, hA, hrisk⟩ := exists_pureDP_of_minimaxRisk_lt hε.le (lt_of_le_of_lt hmini hk_gt)
    exact hLB2 hL hR hr hLr_lt.le hε hα0 hα (hβ0.trans hk_gt) hk_le hA hrisk
  have hlogβ_nn : 0 ≤ Real.log (1 / β) := Real.log_nonneg ((one_le_div hβ0).mpr (by linarith))
  have hlogR_nn : 0 ≤ Real.log (R / α + 1) := Real.log_nonneg (by linarith [div_pos hR hα0])
  have hterm {K num den : ℝ} (hden : 0 ≤ den) (hnum : 0 ≤ num)
      (hcK : 3 * c ≤ K) (hbd : K * num / den ≤ (n : ℝ)) : 3 * c * (num / den) ≤ (n : ℝ) :=
    ((mul_le_mul_of_nonneg_right hcK (div_nonneg hnum hden)).trans_eq (by ring)).trans hbd
  have hle : 3 * c ≤ 2 * c₀ * c₁ ∧ 3 * c ≤ c₂ ∧ 3 * c ≤ c₃ := by
    dsimp [c]; exact ⟨by linarith [min_le_left (2 * c₀ * c₁) (min c₂ c₃)],
      by linarith [(min_le_right (2 * c₀ * c₁) (min c₂ c₃)).trans (min_le_left c₂ c₃)],
      by linarith [(min_le_right (2 * c₀ * c₁) (min c₂ c₃)).trans (min_le_right c₂ c₃)]⟩
  linarith [hterm (by positivity) hlogβ_nn hle.1 hT₁,
    hterm (by positivity) hlogβ_nn hle.2.1 hT₂, hterm (by positivity) hlogR_nn hle.2.2 hT₃]

/-- Combined minimax sample-complexity lower bound: for any fixed `c₀ ∈ (0, 1 / 2)` and
`β₀ ∈ (0, 1 / 2)`, there exists `c > 0` depending only on `(c₀, β₀)` such that whenever
`0 < L, R, r` with `L * r ≤ 1 / 2 - c₀`, `0 < ε`, `α ∈ (0, min r R)`, `0 < β ≤ β₀`, and
`{n : ℕ | minimaxRisk n ε L R r α ≤ β}` is nonempty, the sample complexity satisfies
`sampleComplexity α β R L r ε ≥ c * (log (1 / β) / (L ^ 2 * α ^ 2) +`
`log (1 / β) / (ε * L * α) + log (R / α + 1) / (ε * L * r))`. -/
theorem minimax_sampleComplexity_lower_bound {c₀ β₀ : ℝ} (hc₀0 : 0 < c₀) (hc₀ : c₀ < 1 / 2)
    (hβ₀0 : 0 < β₀) (hβ₀ : β₀ < 1 / 2) :
    ∃ c > 0, ∀ {L R r ε α β : ℝ},
      0 < L → 0 < R → 0 < r → L * r ≤ 1 / 2 - c₀ →
      0 < ε → 0 < α → α < min r R → 0 < β → β ≤ β₀ →
      {n : ℕ | minimaxRisk n ε L R r α ≤ β}.Nonempty →
      c * (Real.log (1 / β) / (L ^ 2 * α ^ 2) +
        Real.log (1 / β) / (ε * L * α) +
        Real.log (R / α + 1) / (ε * L * r)) ≤
        (sampleComplexity α β R L r ε : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := minimaxRisk_le_implies_sample_ge hc₀0 hc₀ hβ₀0 hβ₀
  refine ⟨c, hc, fun hL hR hr hLr hε hα0 hα hβ0 hβ_le hne ↦ ?_⟩
  rw [sampleComplexity_def]
  exact hbound hL hR hr hLr hε hα0 hα hβ0 hβ_le (Nat.sInf_mem hne)

end MinimaxSampleComplexity

end Papers.arxiv_2011_06202
