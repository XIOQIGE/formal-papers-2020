module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongxin Li, Bo Sun, Yue Chen, Zixin Ye,
   Steven H. Low, Adam Wierman, "Learning-Based Predictive Control via Real-Time Aggregate
   Flexibility", arXiv:2012.11261 (updated 2022-05-31), https://arxiv.org/abs/2012.11261, DOI:
   https://doi.org/10.1109/TSG.2021.3094719. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import Papers.arxiv_2012_11261.Defs

import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Maximum Entropy Feedback: Optimality, Uniqueness, Feasibility, and Flexibility

Formalizes the core properties of the explicit maximum entropy feedback (MEF) conditional density
family `mefDensity S`, the chain rule bridging conditional differential entropies to
`InformationTheory.relDiffEntropy`, optimality and a.e. uniqueness of MEF (Lemma 2), and its
feasibility and flexibility guarantees (Corollary III.1).

## Main declarations

- Part A (Explicit MEF density & uniform joint measure): `measurable_mefDensity`,
  `mefDensity_eq_zero_of_not_mem`, `integrable_mefDensity`, `integral_mefDensity_eq_one`,
  `prefixJointDensity_mefDensity_of_pos`, `jointDensity_mefDensity_of_mem_positiveCore`,
  `jointDensity_mefDensity_of_not_mem_positiveCore`, `volume_diff_positiveCore_eq_zero`,
  `jointDensity_mefDensity_ae_eq_uniform`, `jointMeasure_mefDensity_eq_uniform`,
  `isProbabilityMeasure_jointMeasure_mefDensity`, `isValidCondDensity_mefDensity`.
- Part B (Chain rule, Lemma 2 optimality, attainment, and a.e. uniqueness):
  `isProbabilityMeasure_jointMeasure`, `integrable_jointDensity_mul_prefix`,
  `prefixJointDensity_eq_marginal`, `integrable_jointDensity_mul_log`,
  `sum_condDiffEntropy_eq_neg_integral`, `sum_condDiffEntropy_eq_relDiffEntropy`,
  `lemma_explicit_relDiffEntropy_le`, `lemma_explicit_relDiffEntropy_eq_iff`,
  `lemma_explicit_relDiffEntropy_mef`, `lemma_explicit_upper_bound`,
  `integrable_condDiffEntropy_mefDensity`, `lemma_explicit_mef_attains`,
  `lemma_explicit_unique_ae`.
- Part C (Corollary III.1 & Remark 4 on zero-measure sections):
  `mem_positiveCore_of_mefDensity_pos`,
  `coro_property_feasibility`, `coro_property_flexibility`,
  `coro_property_flexibility_of_volume_lt_top`, `ae_volume_subsequentSet_snoc_eq_zero`.

## Source correspondence

Formalizes `bare_jrnl.tex` (`arXiv:2012.11261`), Section III:
- Definition III.1 (`def:MEF`, L1058–1063),
- Lemma 2 (`lemma:explicit`, `eq:optimal`, L1126–1136; Appendix B `app:proof_MEF`, L1917–1935),
- Remark 4 (zero-measure denominators, L1138–1139),
- Corollary III.1 (`coro:property`, L1167–1188; Appendix C `app:proof_feasibility`, L1938–1943).

## Formalization notes

Uniqueness of the optimal conditional densities in Lemma 2 holds Lebesgue-almost everywhere on
positive-measure prefixes (rather than pointwise everywhere), and Remark 4 (L1138–1139) holds for
Lebesgue-a.e. action `u` rather than every `u`; see `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2012_11261

open MeasureTheory ENNReal

public section

/-! ### Part A: Explicit MEF density properties and uniform joint measure -/

private lemma measurable_volume_subsequentSet_snoc {T : ℕ} {S : Set (Fin T → ℝ)}
    (hS : MeasurableSet S) (t : Fin T) :
    Measurable (fun q : (Fin t.1 → ℝ) × ℝ ↦
      volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc q.1 q.2))) := by
  have h : (fun q : (Fin t.1 → ℝ) × ℝ ↦
      volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc q.1 q.2))) =
      (fun x ↦ volume (subsequentSet S (t.1 + 1) t.2 x)) ∘
        (prefixStepEquiv (α := ℝ) t.1).symm :=
    funext fun q ↦ by simp [prefixStepEquiv_symm_apply]
  rw [h]
  exact (measurable_volume_subsequentSet hS (t.1 + 1) t.2).comp
    (prefixStepEquiv (α := ℝ) t.1).symm.measurable

/-- Joint measurability of the explicit MEF density `(uPrev, u) ↦ mefDensity S t uPrev u`. -/
theorem measurable_mefDensity {T : ℕ} {S : Set (Fin T → ℝ)} (hS : MeasurableSet S) (t : Fin T) :
    Measurable (fun q : (Fin t.1 → ℝ) × ℝ ↦ mefDensity S t q.1 q.2) := by
  have hfun : (fun q : (Fin t.1 → ℝ) × ℝ ↦ mefDensity S t q.1 q.2) =
      fun q ↦ if volume (subsequentSet S t.1 t.2.le q.1) = 0 ∨
          volume (subsequentSet S t.1 t.2.le q.1) = ⊤ then 0
        else (volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc q.1 q.2))).toReal /
          (volume (subsequentSet S t.1 t.2.le q.1)).toReal :=
    funext fun q ↦ mefDensity_def S t q.1 q.2
  rw [hfun]
  have hf : Measurable (fun q : (Fin t.1 → ℝ) × ℝ ↦ volume (subsequentSet S t.1 t.2.le q.1)) :=
    (measurable_volume_subsequentSet hS t.1 t.2.le).comp measurable_fst
  have hg := measurable_volume_subsequentSet_snoc hS t
  have hcond : MeasurableSet {q : (Fin t.1 → ℝ) × ℝ |
      volume (subsequentSet S t.1 t.2.le q.1) = 0 ∨
        volume (subsequentSet S t.1 t.2.le q.1) = ⊤} :=
    (hf (measurableSet_singleton 0)).union (hf (measurableSet_singleton ⊤))
  exact Measurable.ite hcond measurable_const (hg.ennreal_toReal.div hf.ennreal_toReal)

/-- When `S ⊆ U^T`, the explicit MEF density vanishes outside `U`. -/
theorem mefDensity_eq_zero_of_not_mem {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    (hSU : S ⊆ Set.univ.pi fun _ : Fin T ↦ U) (t : Fin T)
    (uPrev : Fin t.1 → ℝ) {u : ℝ} (hu : u ∉ U) :
    mefDensity S t uPrev u = 0 := by
  have hempty : subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u) = ∅ := by
    ext v
    simp only [mem_subsequentSet_iff, Set.mem_empty_iff_false, iff_false]
    intro hv
    have hmem := hSU hv t (Set.mem_univ _)
    rw [joinVec_apply_lt (t.1 + 1) t.2 (Fin.snoc uPrev u) v (Nat.lt_succ_self t.1),
      snoc_last_eq] at hmem
    exact hu hmem
  rw [mefDensity_def, hempty, measure_empty, ENNReal.toReal_zero, zero_div]
  split_ifs <;> rfl

private lemma lintegral_mefDensity_eq_one {T : ℕ} {S : Set (Fin T → ℝ)} (hS : MeasurableSet S)
    {t : Fin T} {uPrev : Fin t.1 → ℝ}
    (hpos : 0 < volume (subsequentSet S t.1 t.2.le uPrev))
    (htop : volume (subsequentSet S t.1 t.2.le uPrev) ≠ ⊤) :
    ∫⁻ u : ℝ, ENNReal.ofReal (mefDensity S t uPrev u) = 1 := by
  let f : ℝ → ℝ≥0∞ := fun u ↦ volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u))
  have hf_meas : Measurable f :=
    (measurable_volume_subsequentSet_snoc hS t).comp (measurable_const.prodMk measurable_id)
  have hlint : ∫⁻ u : ℝ, f u = volume (subsequentSet S t.1 t.2.le uPrev) :=
    lintegral_volume_subsequentSet_snoc hS t uPrev
  have hae_lt : ∀ᵐ u ∂volume, f u < ⊤ := ae_lt_top hf_meas (by rw [hlint]; exact htop)
  have hc_pos : 0 < (volume (subsequentSet S t.1 t.2.le uPrev)).toReal :=
    ENNReal.toReal_pos hpos.ne' htop
  have hae_eq : (fun u : ℝ ↦ ENNReal.ofReal (mefDensity S t uPrev u)) =ᵐ[volume]
      fun u ↦ f u / volume (subsequentSet S t.1 t.2.le uPrev) := by
    filter_upwards [hae_lt] with u hu
    rw [mefDensity_of_pos_ne_top hpos htop u, ENNReal.ofReal_div_of_pos hc_pos,
      ENNReal.ofReal_toReal hu.ne, ENNReal.ofReal_toReal htop]
  rw [lintegral_congr_ae hae_eq]
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const _ hf_meas, hlint, ENNReal.mul_inv_cancel hpos.ne' htop]

/-- On a positive finite-measure prefix section, `mefDensity S t uPrev` is integrable. -/
theorem integrable_mefDensity {T : ℕ} {S : Set (Fin T → ℝ)} (hS : MeasurableSet S)
    {t : Fin T} {uPrev : Fin t.1 → ℝ}
    (hpos : 0 < volume (subsequentSet S t.1 t.2.le uPrev))
    (htop : volume (subsequentSet S t.1 t.2.le uPrev) ≠ ⊤) :
    Integrable (mefDensity S t uPrev) volume := by
  have hmeas : Measurable (mefDensity S t uPrev) :=
    (measurable_mefDensity hS t).comp (measurable_const.prodMk measurable_id)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : (fun u ↦ ‖mefDensity S t uPrev u‖ₑ) =
      fun u ↦ ENNReal.ofReal (mefDensity S t uPrev u) :=
    funext fun u ↦ Real.eNorm_eq_ofReal (mefDensity_nonneg S t uPrev u)
  rw [hcongr, lintegral_mefDensity_eq_one hS hpos htop]
  exact ENNReal.one_lt_top

/-- On a positive finite-measure prefix section, `mefDensity S t uPrev` integrates to `1`. -/
theorem integral_mefDensity_eq_one {T : ℕ} {S : Set (Fin T → ℝ)} (hS : MeasurableSet S)
    {t : Fin T} {uPrev : Fin t.1 → ℝ}
    (hpos : 0 < volume (subsequentSet S t.1 t.2.le uPrev))
    (htop : volume (subsequentSet S t.1 t.2.le uPrev) ≠ ⊤) :
    ∫ u : ℝ, mefDensity S t uPrev u = 1 := by
  have hmeas : Measurable (mefDensity S t uPrev) :=
    (measurable_mefDensity hS t).comp (measurable_const.prodMk measurable_id)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (mefDensity_nonneg S t uPrev))
    hmeas.aestronglyMeasurable, lintegral_mefDensity_eq_one hS hpos htop, ENNReal.toReal_one]

/-- Telescoping product formula for the prefix joint density of `mefDensity S` on prefixes whose
strict sub-prefixes all have positive finite subsequent measure. -/
theorem prefixJointDensity_mefDensity_of_pos {T : ℕ} {S : Set (Fin T → ℝ)}
    (k : ℕ) (hk : k ≤ T) (uPrev : Fin k → ℝ)
    (hSpos : 0 < volume S) (hStop : volume S ≠ ⊤)
    (hpos : ∀ l : Fin k,
      0 < volume (subsequentSet S l.1 (le_trans l.2.le hk) (prefixVec l.1 l.2.le uPrev)) ∧
      volume (subsequentSet S l.1 (le_trans l.2.le hk) (prefixVec l.1 l.2.le uPrev)) ≠ ⊤) :
    prefixJointDensity (mefDensity S) k hk uPrev =
      (volume (subsequentSet S k hk uPrev)).toReal / (volume S).toReal := by
  induction k with
  | zero =>
    rw [prefixJointDensity_zero, volume_subsequentSet_zero,
      div_self (ENNReal.toReal_pos hSpos.ne' hStop).ne']
  | succ k ih =>
    let u' : Fin k → ℝ := prefixVec k (Nat.le_succ k) uPrev
    let a : ℝ := uPrev ⟨k, Nat.lt_succ_self k⟩
    have hsnoc : Fin.snoc u' a = uPrev := by
      simpa [u', a, prefixStepEquiv_apply, prefixStepEquiv_symm_apply] using
        (prefixStepEquiv (α := ℝ) k).left_inv uPrev
    have hpos' : ∀ l : Fin k,
        0 < volume (subsequentSet S l.1 (le_trans l.2.le (Nat.le_of_succ_le hk))
          (prefixVec l.1 l.2.le u')) ∧
        volume (subsequentSet S l.1 (le_trans l.2.le (Nat.le_of_succ_le hk))
          (prefixVec l.1 l.2.le u')) ≠ ⊤ := fun l ↦ by
      simpa [u', prefixVec_prefixVec] using hpos l.castSucc
    have hlast := hpos (Fin.last k)
    have hlast_ne : (volume (subsequentSet S k (Nat.le_of_succ_le hk) u')).toReal ≠ 0 :=
      (ENNReal.toReal_pos hlast.1.ne' hlast.2).ne'
    rw [← hsnoc, prefixJointDensity_snoc (mefDensity S) ⟨k, hk⟩ u' a,
      ih (Nat.le_of_succ_le hk) u' hpos', mefDensity_of_pos_ne_top hlast.1 hlast.2 a, hsnoc]
    field_simp [hlast_ne]

private lemma mefDensity_last_eq_zero_of_not_mem {T : ℕ} (hT : 0 < T)
    {S : Set (Fin T → ℝ)} {u : Fin T → ℝ} (hu : u ∉ S) :
    let t : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩
    mefDensity S t (prefixVec t.1 t.2.le u) (u t) = 0 := by
  intro t
  have hempty : subsequentSet S (t.1 + 1) t.2
      (Fin.snoc (prefixVec t.1 t.2.le u) (u t)) = ∅ := by
    ext v
    simp only [mem_subsequentSet_iff, Set.mem_empty_iff_false, iff_false, snoc_prefixVec_apply]
    intro hv
    have heq : joinVec (t.1 + 1) t.2 (prefixVec (t.1 + 1) t.2 u, v) = u := by
      funext i
      rw [joinVec_apply_lt (t.1 + 1) t.2 _ v (by dsimp [t]; omega), prefixVec_apply]
    rw [heq] at hv
    exact hu hv
  rw [mefDensity_def, hempty, measure_empty, ENNReal.toReal_zero, zero_div]
  split_ifs <;> rfl

/-- On `positiveCore S`, the full MEF joint density equals `(volume.real S)⁻¹`. -/
theorem jointDensity_mefDensity_of_mem_positiveCore {T : ℕ} (hT : 0 < T)
    {S : Set (Fin T → ℝ)} {u : Fin T → ℝ} (hu : u ∈ positiveCore S) :
    jointDensity (mefDensity S) u = (volume.real S)⁻¹ := by
  rw [mem_positiveCore_iff] at hu
  rcases hu with ⟨huS, hcore⟩
  have h0 := hcore ⟨0, hT⟩
  rw [volume_subsequentSet_zero] at h0
  rw [← prefixJointDensity_top,
    prefixJointDensity_mefDensity_of_pos T le_rfl u h0.1 h0.2 hcore,
    volume_subsequentSet_top_of_mem huS, ENNReal.toReal_one, one_div, measureReal_def]

/-- Outside `positiveCore S`, the full MEF joint density vanishes identically. -/
theorem jointDensity_mefDensity_of_not_mem_positiveCore {T : ℕ} (hT : 0 < T)
    {S : Set (Fin T → ℝ)} {u : Fin T → ℝ} (hu : u ∉ positiveCore S) :
    jointDensity (mefDensity S) u = 0 := by
  rw [jointDensity_def]
  by_cases huS : u ∈ S
  · rw [mem_positiveCore_iff] at hu
    push Not at hu
    rcases hu huS with ⟨t, ht⟩
    refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
    have hbad : volume (subsequentSet S t.1 t.2.le (prefixVec t.1 t.2.le u)) = 0 ∨
        volume (subsequentSet S t.1 t.2.le (prefixVec t.1 t.2.le u)) = ⊤ :=
      (eq_or_ne _ 0).imp_right fun h0 ↦ ht (pos_iff_ne_zero.mpr h0)
    simp [mefDensity_def, hbad]
  · exact Finset.prod_eq_zero (Finset.mem_univ ⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩)
      (mefDensity_last_eq_zero_of_not_mem hT huS)

/-- For any measurable finite-measure set `S`, the complement `S \ positiveCore S` is null. -/
theorem volume_diff_positiveCore_eq_zero {T : ℕ} {S : Set (Fin T → ℝ)}
    (hS : MeasurableSet S) (hStop : volume S ≠ ⊤) :
    volume (S \ positiveCore S) = 0 := by
  let bad (t : Fin T) : Set (Fin t.1 → ℝ) :=
    {uPrev | volume (subsequentSet S t.1 t.2.le uPrev) = 0 ∨
      volume (subsequentSet S t.1 t.2.le uPrev) = ⊤}
  have hsub : S \ positiveCore S ⊆ ⋃ t : Fin T, S ∩ prefixVec t.1 t.2.le ⁻¹' bad t := by
    intro u ⟨huS, hnot⟩
    rw [mem_positiveCore_iff] at hnot
    push Not at hnot
    rcases hnot huS with ⟨t, ht⟩
    exact Set.mem_iUnion.mpr ⟨t, huS, (eq_or_ne _ 0).imp_right fun h0 ↦ ht (pos_iff_ne_zero.mpr h0)⟩
  refine measure_mono_null hsub (measure_iUnion_null fun t ↦ ?_)
  have hf := measurable_volume_subsequentSet hS t.1 t.2.le
  have hA_meas : MeasurableSet (S ∩ prefixVec t.1 t.2.le ⁻¹' bad t) :=
    hS.inter (((hf (measurableSet_singleton 0)).union
      (hf (measurableSet_singleton ⊤))).preimage (measurable_prefixVec t.1 t.2.le))
  have hmp := (volume_preserving_splitEquiv t.1 t.2.le).symm
  have hpre : MeasurableSet ((splitEquiv (α := ℝ) t.1 t.2.le).symm ⁻¹'
      (S ∩ prefixVec t.1 t.2.le ⁻¹' bad t)) :=
    hA_meas.preimage (splitEquiv (α := ℝ) t.1 t.2.le).symm.measurable
  rw [← hmp.measure_preimage hA_meas.nullMeasurableSet, Measure.prod_apply hpre]
  have hae_lt : ∀ᵐ uPrev ∂volume, volume (subsequentSet S t.1 t.2.le uPrev) < ⊤ :=
    ae_lt_top hf (by rw [lintegral_volume_subsequentSet hS t.1 t.2.le]; exact hStop)
  have hae_zero : (fun uPrev : Fin t.1 → ℝ ↦
      volume (Prod.mk uPrev ⁻¹' ((splitEquiv (α := ℝ) t.1 t.2.le).symm ⁻¹'
        (S ∩ prefixVec t.1 t.2.le ⁻¹' bad t)))) =ᵐ[volume] fun _ ↦ 0 := by
    filter_upwards [hae_lt] with uPrev huPrev
    by_cases hb : uPrev ∈ bad t
    · have hsec : Prod.mk uPrev ⁻¹' ((splitEquiv (α := ℝ) t.1 t.2.le).symm ⁻¹'
          (S ∩ prefixVec t.1 t.2.le ⁻¹' bad t)) = subsequentSet S t.1 t.2.le uPrev := by
        ext v; simp [splitEquiv_symm_apply, mem_subsequentSet_iff, prefixVec_joinVec, hb]
      rw [hsec, hb.resolve_right huPrev.ne]
    · have hsec : Prod.mk uPrev ⁻¹' ((splitEquiv (α := ℝ) t.1 t.2.le).symm ⁻¹'
          (S ∩ prefixVec t.1 t.2.le ⁻¹' bad t)) = ∅ := by
        ext v; simp [splitEquiv_symm_apply, prefixVec_joinVec, hb]
      rw [hsec, measure_empty]
  rw [lintegral_congr_ae hae_zero, lintegral_zero]

/-- The full MEF joint density agrees Lebesgue-a.e. with the uniform density on `S`. -/
theorem jointDensity_mefDensity_ae_eq_uniform {T : ℕ} (hT : 0 < T)
    {S : Set (Fin T → ℝ)} (hS : MeasurableSet S) (hStop : volume S ≠ ⊤) :
    jointDensity (mefDensity S) =ᵐ[volume] S.indicator fun _ ↦ (volume.real S)⁻¹ := by
  have hnull : ∀ᵐ u ∂volume, u ∉ S \ positiveCore S :=
    compl_mem_ae_iff.mpr (by simpa using volume_diff_positiveCore_eq_zero hS hStop)
  filter_upwards [hnull] with u hu
  by_cases huS : u ∈ S
  · have hcore : u ∈ positiveCore S := by by_contra hnot; exact hu ⟨huS, hnot⟩
    rw [jointDensity_mefDensity_of_mem_positiveCore hT hcore, Set.indicator_of_mem huS]
  · rw [jointDensity_mefDensity_of_not_mem_positiveCore hT fun hc ↦ huS (positiveCore_subset S hc),
      Set.indicator_of_notMem huS]

/-- The joint measure induced by `mefDensity S` is the normalized uniform measure on `S`. -/
theorem jointMeasure_mefDensity_eq_uniform {T : ℕ} (hT : 0 < T)
    {S : Set (Fin T → ℝ)} (hS : MeasurableSet S)
    (hSpos : 0 < volume S) (hStop : volume S ≠ ⊤) :
    jointMeasure (mefDensity S) = (volume S)⁻¹ • volume.restrict S := by
  rw [jointMeasure_def]
  have hae : (fun u ↦ ENNReal.ofReal (jointDensity (mefDensity S) u)) =ᵐ[volume]
      S.indicator fun _ ↦ (volume S)⁻¹ := by
    filter_upwards [jointDensity_mefDensity_ae_eq_uniform hT hS hStop] with u hu
    rw [hu]
    by_cases huS : u ∈ S
    · rw [Set.indicator_of_mem huS, Set.indicator_of_mem huS, measureReal_def,
        ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hSpos.ne' hStop),
        ENNReal.ofReal_toReal hStop]
    · simp [Set.indicator_of_notMem huS]
  rw [withDensity_congr_ae hae, withDensity_indicator hS, withDensity_const]

/-- The MEF joint measure on a positive finite-measure Borel set `S` is a probability measure. -/
theorem isProbabilityMeasure_jointMeasure_mefDensity {T : ℕ} (hT : 0 < T)
    {S : Set (Fin T → ℝ)} (hS : MeasurableSet S)
    (hSpos : 0 < volume S) (hStop : volume S ≠ ⊤) :
    IsProbabilityMeasure (jointMeasure (mefDensity S)) := by
  rw [jointMeasure_mefDensity_eq_uniform hT hS hSpos hStop]
  exact ⟨by simp [ENNReal.inv_mul_cancel hSpos.ne' hStop]⟩

private lemma volume_subsequentSet_pos_ne_top_of_prefix_pos {T : ℕ} {S : Set (Fin T → ℝ)}
    (hSpos : 0 < volume S) (hStop : volume S ≠ ⊤)
    (k : ℕ) (hk : k ≤ T) (uPrev : Fin k → ℝ)
    (hpos : 0 < prefixJointDensity (mefDensity S) k hk uPrev) :
    0 < volume (subsequentSet S k hk uPrev) ∧ volume (subsequentSet S k hk uPrev) ≠ ⊤ := by
  cases k with
  | zero => rw [volume_subsequentSet_zero]; exact ⟨hSpos, hStop⟩
  | succ k =>
    let u' : Fin k → ℝ := prefixVec k (Nat.le_succ k) uPrev
    let a : ℝ := uPrev ⟨k, Nat.lt_succ_self k⟩
    have hsnoc : Fin.snoc u' a = uPrev := by
      simpa [u', a, prefixStepEquiv_apply, prefixStepEquiv_symm_apply] using
        (prefixStepEquiv (α := ℝ) k).left_inv uPrev
    rw [← hsnoc, prefixJointDensity_snoc (mefDensity S) ⟨k, hk⟩ u' a] at hpos
    have hmef_pos : 0 < mefDensity S ⟨k, hk⟩ u' a := by
      by_contra hle
      have h0 : mefDensity S ⟨k, hk⟩ u' a = 0 :=
        le_antisymm (not_lt.mp hle) (mefDensity_nonneg S _ _ _)
      rw [h0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    rw [mefDensity_def] at hmef_pos
    split_ifs at hmef_pos with hbad
    · exact absurd hmef_pos (lt_irrefl 0)
    · have hnum_pos : 0 < (volume (subsequentSet S (k + 1) hk (Fin.snoc u' a))).toReal :=
        pos_of_mul_pos_left (by simpa [div_eq_mul_inv] using hmef_pos)
          (inv_nonneg.mpr ENNReal.toReal_nonneg)
      rw [hsnoc, ENNReal.toReal_pos_iff] at hnum_pos
      exact ⟨hnum_pos.1, hnum_pos.2.ne⟩

/-- The explicit MEF family `mefDensity S` is a valid causal conditional density on `U`
supported on `S`. -/
theorem isValidCondDensity_mefDensity {T : ℕ} (hT : 0 < T) {U : Set ℝ}
    {S : Set (Fin T → ℝ)} (hS : MeasurableSet S)
    (hSU : S ⊆ Set.univ.pi fun _ : Fin T ↦ U)
    (hSpos : 0 < volume S) (hStop : volume S ≠ ⊤) :
    IsValidCondDensity U S (mefDensity S) := by
  rw [isValidCondDensity_def]
  refine ⟨measurable_mefDensity hS, mefDensity_nonneg S,
    fun t uPrev _ hu ↦ mefDensity_eq_zero_of_not_mem hSU t uPrev hu, fun t uPrev ↦ ?_, ?_⟩
  · refine ⟨fun hpos_pref ↦ ?_, fun _ ↦ ?_⟩
    · have ⟨hpos, htop⟩ :=
        volume_subsequentSet_pos_ne_top_of_prefix_pos hSpos hStop t.1 t.2.le uPrev hpos_pref
      exact ⟨integrable_mefDensity hS hpos htop, integral_mefDensity_eq_one hS hpos htop⟩
    · by_cases hbad : volume (subsequentSet S t.1 t.2.le uPrev) = 0 ∨
          volume (subsequentSet S t.1 t.2.le uPrev) = ⊤
      · exact Or.inr fun u ↦ by simp [mefDensity_def, hbad]
      · push Not at hbad
        have hpos : 0 < volume (subsequentSet S t.1 t.2.le uPrev) := pos_iff_ne_zero.mpr hbad.1
        exact Or.inl ⟨integral_mefDensity_eq_one hS hpos hbad.2,
          integrable_mefDensity hS hpos hbad.2⟩
  · exact Filter.Eventually.of_forall fun u hu ↦
      jointDensity_mefDensity_of_not_mem_positiveCore hT fun hc ↦ hu (positiveCore_subset S hc)

/-! ### Part B: Chain rule, Lemma 2 optimality, attainment, and a.e. uniqueness -/

private lemma isValid_meas {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    {p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ} (hp : IsValidCondDensity U S p) (t : Fin T) :
    Measurable fun q : (Fin t.1 → ℝ) × ℝ ↦ p t q.1 q.2 :=
  ((isValidCondDensity_def U S p).mp hp).1 t

private lemma isValid_nonneg {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    {p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ} (hp : IsValidCondDensity U S p)
    (t : Fin T) (uPrev : Fin t.1 → ℝ) (u : ℝ) : 0 ≤ p t uPrev u :=
  ((isValidCondDensity_def U S p).mp hp).2.1 t uPrev u

private lemma isValid_norm_pos {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    {p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ} (hp : IsValidCondDensity U S p)
    (t : Fin T) (uPrev : Fin t.1 → ℝ) (hpos : 0 < prefixJointDensity p t.1 t.2.le uPrev) :
    Integrable (p t uPrev) volume ∧ ∫ u : ℝ, p t uPrev u = 1 :=
  (((isValidCondDensity_def U S p).mp hp).2.2.2.1 t uPrev).1 hpos

private lemma isValid_ae_zero {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    {p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ} (hp : IsValidCondDensity U S p) :
    ∀ᵐ u ∂volume, u ∉ S → jointDensity p u = 0 :=
  ((isValidCondDensity_def U S p).mp hp).2.2.2.2

private lemma measurable_prefixJointDensity {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    {p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ} (hp : IsValidCondDensity U S p)
    (k : ℕ) (hk : k ≤ T) :
    Measurable (prefixJointDensity p k hk) := by
  have hfun : prefixJointDensity p k hk = fun uPrev ↦
      ∏ l : Fin k, p ⟨l.1, lt_of_lt_of_le l.2 hk⟩ (prefixVec l.1 l.2.le uPrev) (uPrev l) :=
    funext fun uPrev ↦ prefixJointDensity_def p k hk uPrev
  rw [hfun]
  exact Finset.measurable_prod Finset.univ fun l _ ↦
    (isValid_meas hp ⟨l.1, lt_of_lt_of_le l.2 hk⟩).comp
      ((measurable_prefixVec l.1 l.2.le).prodMk (measurable_pi_apply l))

private lemma measurable_jointDensity {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    {p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ} (hp : IsValidCondDensity U S p) :
    Measurable (jointDensity p) := by
  have h : jointDensity p = prefixJointDensity p T le_rfl :=
    funext fun u ↦ (prefixJointDensity_top p u).symm
  rw [h]
  exact measurable_prefixJointDensity hp T le_rfl

private lemma prefixJointDensity_nonneg {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    {p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ} (hp : IsValidCondDensity U S p)
    (k : ℕ) (hk : k ≤ T) (uPrev : Fin k → ℝ) :
    0 ≤ prefixJointDensity p k hk uPrev := by
  rw [prefixJointDensity_def]
  exact Finset.prod_nonneg fun l _ ↦ isValid_nonneg hp _ _ _

private lemma jointDensity_nonneg {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    {p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ} (hp : IsValidCondDensity U S p)
    (u : Fin T → ℝ) :
    0 ≤ jointDensity p u := by
  rw [← prefixJointDensity_top]
  exact prefixJointDensity_nonneg hp T le_rfl u

private def suffixCondDensity {T : ℕ}
    (p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ) (k : ℕ) (hk : k ≤ T)
    (uPrev : Fin k → ℝ) (w : Fin (T - k) → ℝ) : ℝ :=
  let u := joinVec k hk (uPrev, w)
  ∏ i : Fin (T - k),
    let t : Fin T := ⟨k + i.1, by omega⟩
    p t (prefixVec t.1 t.2.le u) (u t)

private lemma cond_factor_congr {T : ℕ} (p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ)
    {t₁ t₂ : Fin T} (ht : t₁ = t₂) {u₁ u₂ : Fin T → ℝ} (hu : u₁ = u₂) :
    p t₁ (prefixVec t₁.1 t₁.2.le u₁) (u₁ t₁) = p t₂ (prefixVec t₂.1 t₂.2.le u₂) (u₂ t₂) := by
  subst ht; subst hu; rfl

private lemma suffixCondDensity_nonneg {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    {p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ} (hp : IsValidCondDensity U S p)
    (k : ℕ) (hk : k ≤ T) (uPrev : Fin k → ℝ) (w : Fin (T - k) → ℝ) :
    0 ≤ suffixCondDensity p k hk uPrev w :=
  Finset.prod_nonneg fun _ _ ↦ isValid_nonneg hp _ _ _

private lemma measurable_suffixCondDensity {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    {p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ} (hp : IsValidCondDensity U S p)
    (k : ℕ) (hk : k ≤ T) (uPrev : Fin k → ℝ) :
    Measurable (suffixCondDensity p k hk uPrev) := by
  have hjoin : Measurable (fun w : Fin (T - k) → ℝ ↦ joinVec k hk (uPrev, w)) :=
    (measurable_joinVec k hk).comp (measurable_const.prodMk measurable_id)
  exact Finset.measurable_prod Finset.univ fun i _ ↦
    (isValid_meas hp ⟨k + i.1, by omega⟩).comp
      (((measurable_prefixVec (k + i.1) (by omega)).comp hjoin).prodMk
        ((measurable_pi_apply (⟨k + i.1, by omega⟩ : Fin T)).comp hjoin))

private lemma jointDensity_joinVec_eq {T : ℕ}
    (p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ) (k : ℕ) (hk : k ≤ T)
    (uPrev : Fin k → ℝ) (w : Fin (T - k) → ℝ) :
    jointDensity p (joinVec k hk (uPrev, w)) =
      prefixJointDensity p k hk uPrev * suffixCondDensity p k hk uPrev w := by
  let u := joinVec k hk (uPrev, w)
  let e : Fin k ⊕ Fin (T - k) ≃ Fin T :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  rw [jointDensity_def, ← Equiv.prod_comp e, Fintype.prod_sum_type, prefixJointDensity_def]
  congr 1
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  have ht : e (Sum.inl l) = ⟨l.1, lt_of_lt_of_le l.2 hk⟩ := by ext; rfl
  have h1 := cond_factor_congr p ht (u₁ := u) (u₂ := u) rfl
  have hpref : prefixVec l.1 (le_trans l.2.le hk) u = prefixVec l.1 l.2.le uPrev := by
    funext i
    rw [prefixVec_apply, prefixVec_apply]
    dsimp only [u]
    exact joinVec_apply_lt k hk uPrev w (lt_of_lt_of_le i.2 l.2.le)
  have hu : u ⟨l.1, lt_of_lt_of_le l.2 hk⟩ = uPrev l := joinVec_apply_lt k hk uPrev w l.2
  simpa [hpref, hu] using h1

private lemma suffixCondDensity_step {T : ℕ}
    (p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ) (t : Fin T)
    (uPrev : Fin t.1 → ℝ) (a : ℝ) (w : Fin (T - (t.1 + 1)) → ℝ) :
    suffixCondDensity p t.1 t.2.le uPrev ((splitStepEquiv t).symm (a, w)) =
      p t uPrev a * suffixCondDensity p (t.1 + 1) t.2 (Fin.snoc uPrev a) w := by
  let v := (splitStepEquiv t).symm (a, w)
  let u := joinVec t.1 t.2.le (uPrev, v)
  let e : Fin ((T - (t.1 + 1)) + 1) ≃ Fin (T - t.1) := finCongr (by omega)
  change ∏ i : Fin (T - t.1),
      p ⟨t.1 + i.1, by omega⟩ (prefixVec (t.1 + i.1) (by omega) u) (u ⟨t.1 + i.1, by omega⟩) = _
  rw [← Equiv.prod_comp e, Fin.prod_univ_succ]
  congr 1
  · have ht : (⟨t.1 + (e 0).1, by omega⟩ : Fin T) = t := by ext; simp [e]
    have h1 := cond_factor_congr p ht (u₁ := u) (u₂ := u) rfl
    have hpref : prefixVec t.1 t.2.le u = uPrev := prefixVec_joinVec t.1 t.2.le uPrev v
    have hut : u t = a := by
      dsimp only [u]
      rw [joinVec_apply_ge t.1 t.2.le uPrev v le_rfl]
      simp [v, splitStepEquiv_symm_apply]
    simpa [hpref, hut] using h1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have ht : (⟨t.1 + (e j.succ).1, by omega⟩ : Fin T) = ⟨t.1 + 1 + j.1, by omega⟩ := by
      ext; dsimp [e]; omega
    exact cond_factor_congr p ht (joinVec_snoc_eq t uPrev a w).symm

private lemma lintegral_suffixCondDensity_eq_one {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    {p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ} (hp : IsValidCondDensity U S p)
    (k : ℕ) (hk : k ≤ T) (uPrev : Fin k → ℝ)
    (hpos : 0 < prefixJointDensity p k hk uPrev) :
    ∫⁻ w : Fin (T - k) → ℝ, ENNReal.ofReal (suffixCondDensity p k hk uPrev w) = 1 := by
  suffices ∀ d (k : ℕ) (hk : k ≤ T) (_ : T - k = d) (uPrev : Fin k → ℝ),
      0 < prefixJointDensity p k hk uPrev →
      ∫⁻ w : Fin (T - k) → ℝ, ENNReal.ofReal (suffixCondDensity p k hk uPrev w) = 1 from
    this (T - k) k hk rfl uPrev hpos
  intro d
  induction d with
  | zero =>
    intro k hk hd uPrev _
    have hempty : IsEmpty (Fin (T - k)) := by rw [hd]; infer_instance
    have h1 : (fun w : Fin (T - k) → ℝ ↦ ENNReal.ofReal (suffixCondDensity p k hk uPrev w)) =
        fun _ ↦ 1 := funext fun w ↦ by
      rw [show suffixCondDensity p k hk uPrev w = 1 from
        Finset.prod_eq_one fun i _ ↦ (hempty.false i).elim, ENNReal.ofReal_one]
    rw [h1, lintegral_const, one_mul,
      show (Set.univ : Set (Fin (T - k) → ℝ)) = Set.univ.pi fun _ ↦ Set.univ from by ext; simp,
      volume_pi_pi]
    exact Finset.prod_eq_one fun i _ ↦ (hempty.false i).elim
  | succ d ih =>
    intro k hk hd uPrev hpos
    have hk_lt : k < T := by omega
    let t : Fin T := ⟨k, hk_lt⟩
    have hmp := (volume_preserving_splitStepEquiv t).symm
    have hmeas_q : Measurable (fun q : ℝ × (Fin (T - (k + 1)) → ℝ) ↦
        ENNReal.ofReal (suffixCondDensity p k hk uPrev ((splitStepEquiv t).symm q))) :=
      (measurable_suffixCondDensity hp k hk uPrev).ennreal_ofReal.comp
        (splitStepEquiv (α := ℝ) t).symm.measurable
    rw [← hmp.lintegral_comp_emb (splitStepEquiv (α := ℝ) t).symm.measurableEmbedding,
      lintegral_prod _ hmeas_q.aemeasurable]
    have hinner : ∀ a : ℝ,
        ∫⁻ w : Fin (T - (k + 1)) → ℝ,
          ENNReal.ofReal (suffixCondDensity p k hk uPrev ((splitStepEquiv t).symm (a, w))) =
          ENNReal.ofReal (p t uPrev a) := by
      intro a
      have hstep : (fun w : Fin (T - (k + 1)) → ℝ ↦
          ENNReal.ofReal (suffixCondDensity p k hk uPrev ((splitStepEquiv t).symm (a, w)))) =
          fun w ↦ ENNReal.ofReal (p t uPrev a) *
            ENNReal.ofReal (suffixCondDensity p (k + 1) hk_lt (Fin.snoc uPrev a) w) :=
        funext fun w ↦ by
          rw [suffixCondDensity_step p t uPrev a w,
            ENNReal.ofReal_mul (isValid_nonneg hp t uPrev a)]
      rw [hstep, lintegral_const_mul _
        (measurable_suffixCondDensity hp (k + 1) hk_lt (Fin.snoc uPrev a)).ennreal_ofReal]
      rcases (isValid_nonneg hp t uPrev a).eq_or_lt with ha0 | ha_pos
      · rw [← ha0, ENNReal.ofReal_zero, zero_mul]
      · have hpos_next : 0 < prefixJointDensity p (k + 1) hk_lt (Fin.snoc uPrev a) := by
          rw [prefixJointDensity_snoc p t uPrev a]; exact mul_pos hpos ha_pos
        rw [ih (k + 1) hk_lt (by omega) (Fin.snoc uPrev a) hpos_next, mul_one]
    simp_rw [hinner]
    have ⟨hint, hEq⟩ := isValid_norm_pos hp t uPrev hpos
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall (isValid_nonneg hp t uPrev)), hEq, ENNReal.ofReal_one]

private lemma lintegral_jointDensity_joinVec_eq {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    {p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ} (hp : IsValidCondDensity U S p)
    (k : ℕ) (hk : k ≤ T) (uPrev : Fin k → ℝ) :
    ∫⁻ w : Fin (T - k) → ℝ, ENNReal.ofReal (jointDensity p (joinVec k hk (uPrev, w))) =
      ENNReal.ofReal (prefixJointDensity p k hk uPrev) := by
  have hfun : (fun w : Fin (T - k) → ℝ ↦
      ENNReal.ofReal (jointDensity p (joinVec k hk (uPrev, w)))) =
      fun w ↦ ENNReal.ofReal (prefixJointDensity p k hk uPrev) *
        ENNReal.ofReal (suffixCondDensity p k hk uPrev w) := funext fun w ↦ by
    rw [jointDensity_joinVec_eq, ENNReal.ofReal_mul (prefixJointDensity_nonneg hp k hk uPrev)]
  rw [hfun, lintegral_const_mul _ (measurable_suffixCondDensity hp k hk uPrev).ennreal_ofReal]
  rcases (prefixJointDensity_nonneg hp k hk uPrev).eq_or_lt with h0 | hpos
  · rw [← h0, ENNReal.ofReal_zero, zero_mul]
  · rw [lintegral_suffixCondDensity_eq_one hp k hk uPrev hpos, mul_one]

/-- Every valid causal conditional density family induces a joint probability measure. -/
theorem isProbabilityMeasure_jointMeasure {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    {p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ} (hp : IsValidCondDensity U S p) :
    IsProbabilityMeasure (jointMeasure p) := by
  refine ⟨?_⟩
  rw [jointMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hfun : (fun u : Fin T → ℝ ↦ ENNReal.ofReal (jointDensity p u)) =
      fun w : Fin (T - 0) → ℝ ↦
        ENNReal.ofReal (jointDensity p (joinVec 0 (Nat.zero_le T) (![], w))) := by
    funext w
    congr 2
    funext i
    rw [joinVec_apply_ge 0 (Nat.zero_le T) ![] w (Nat.zero_le i.1)]
    rfl
  rw [hfun, lintegral_jointDensity_joinVec_eq hp 0 (Nat.zero_le T) ![],
    prefixJointDensity_zero, ENNReal.ofReal_one]

/-- Pulling back an integrable prefix functional along `prefixVec k hk` preserves integrability
under `jointDensity p`. -/
theorem integrable_jointDensity_mul_prefix {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    {p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ} (hp : IsValidCondDensity U S p)
    (k : ℕ) (hk : k ≤ T) {g : (Fin k → ℝ) → ℝ} (hg : Measurable g)
    (hint : Integrable (fun uPrev : Fin k → ℝ ↦ prefixJointDensity p k hk uPrev * g uPrev)
      volume) :
    Integrable (fun u : Fin T → ℝ ↦ jointDensity p u * g (prefixVec k hk u)) volume := by
  have hmeas : Measurable (fun u : Fin T → ℝ ↦ jointDensity p u * g (prefixVec k hk u)) :=
    (measurable_jointDensity hp).mul (hg.comp (measurable_prefixVec k hk))
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hmp := (volume_preserving_splitEquiv k hk).symm
  have hmeas_q : Measurable (fun q : (Fin k → ℝ) × (Fin (T - k) → ℝ) ↦
      ‖jointDensity p ((splitEquiv (α := ℝ) k hk).symm q) *
        g (prefixVec k hk ((splitEquiv (α := ℝ) k hk).symm q))‖ₑ) :=
    hmeas.eNorm.comp (splitEquiv (α := ℝ) k hk).symm.measurable
  rw [← hmp.lintegral_comp_emb (splitEquiv (α := ℝ) k hk).symm.measurableEmbedding,
    lintegral_prod _ hmeas_q.aemeasurable]
  have hinner : ∀ uPrev : Fin k → ℝ,
      ∫⁻ w : Fin (T - k) → ℝ,
        ‖jointDensity p (joinVec k hk (uPrev, w)) *
          g (prefixVec k hk (joinVec k hk (uPrev, w)))‖ₑ =
        ‖prefixJointDensity p k hk uPrev * g uPrev‖ₑ := by
    intro uPrev
    have hfun : (fun w : Fin (T - k) → ℝ ↦
        ‖jointDensity p (joinVec k hk (uPrev, w)) *
          g (prefixVec k hk (joinVec k hk (uPrev, w)))‖ₑ) =
        fun w ↦ ENNReal.ofReal (jointDensity p (joinVec k hk (uPrev, w))) * ‖g uPrev‖ₑ :=
      funext fun w ↦ by
        rw [prefixVec_joinVec, eNorm_mul,
          Real.eNorm_eq_ofReal (jointDensity_nonneg hp (joinVec k hk (uPrev, w)))]
    have hmeas_w : Measurable (fun w : Fin (T - k) → ℝ ↦
        ENNReal.ofReal (jointDensity p (joinVec k hk (uPrev, w)))) :=
      ((measurable_jointDensity hp).comp
        ((measurable_joinVec k hk).comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
    rw [hfun, lintegral_mul_const _ hmeas_w, lintegral_jointDensity_joinVec_eq hp k hk uPrev,
      ← Real.eNorm_eq_ofReal (prefixJointDensity_nonneg hp k hk uPrev), ← eNorm_mul]
  simp only [splitEquiv_symm_apply]
  simp_rw [hinner]
  exact hint.hasFiniteIntegral

/-- Marginalization identity: integrating `jointDensity p u * g (prefixVec k hk u)` over
`Fin T → ℝ` equals integrating `prefixJointDensity p k hk uPrev * g uPrev` over `Fin k → ℝ`. -/
theorem prefixJointDensity_eq_marginal {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    {p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ} (hp : IsValidCondDensity U S p)
    (k : ℕ) (hk : k ≤ T) {g : (Fin k → ℝ) → ℝ} (hg : Measurable g)
    (hint : Integrable (fun uPrev : Fin k → ℝ ↦ prefixJointDensity p k hk uPrev * g uPrev)
      volume) :
    ∫ u : Fin T → ℝ, jointDensity p u * g (prefixVec k hk u) =
      ∫ uPrev : Fin k → ℝ, prefixJointDensity p k hk uPrev * g uPrev := by
  have hH_int := integrable_jointDensity_mul_prefix hp k hk hg hint
  have hmp := (volume_preserving_splitEquiv k hk).symm
  have hcomp_int : Integrable (fun q : (Fin k → ℝ) × (Fin (T - k) → ℝ) ↦
      jointDensity p ((splitEquiv (α := ℝ) k hk).symm q) *
        g (prefixVec k hk ((splitEquiv (α := ℝ) k hk).symm q))) (volume.prod volume) :=
    (hmp.integrable_comp_emb (splitEquiv (α := ℝ) k hk).symm.measurableEmbedding).mpr hH_int
  rw [← hmp.integral_comp' (g := fun u ↦ jointDensity p u * g (prefixVec k hk u)),
    MeasureTheory.integral_prod _ hcomp_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun uPrev ↦ ?_)
  simp only [splitEquiv_symm_apply]
  have hfun : (fun w : Fin (T - k) → ℝ ↦
      jointDensity p (joinVec k hk (uPrev, w)) *
        g (prefixVec k hk (joinVec k hk (uPrev, w)))) =
      fun w ↦ (prefixJointDensity p k hk uPrev * g uPrev) *
        suffixCondDensity p k hk uPrev w := funext fun w ↦ by
    rw [prefixVec_joinVec, jointDensity_joinVec_eq]; ring
  rw [hfun, integral_const_mul]
  rcases (prefixJointDensity_nonneg hp k hk uPrev).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, zero_mul]
  · have hint_suf : ∫ w : Fin (T - k) → ℝ, suffixCondDensity p k hk uPrev w = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall (suffixCondDensity_nonneg hp k hk uPrev))
        (measurable_suffixCondDensity hp k hk uPrev).aestronglyMeasurable,
        lintegral_suffixCondDensity_eq_one hp k hk uPrev hpos, ENNReal.toReal_one]
    rw [hint_suf, mul_one]

private lemma jointDensity_mul_log_eq_sum {T : ℕ}
    (p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ) (u : Fin T → ℝ) :
    jointDensity p u * Real.log (jointDensity p u) =
      ∑ t : Fin T, jointDensity p u * Real.log (p t (prefixVec t.1 t.2.le u) (u t)) := by
  by_cases hzero : ∃ t : Fin T, p t (prefixVec t.1 t.2.le u) (u t) = 0
  · rcases hzero with ⟨t₀, ht₀⟩
    have hj0 : jointDensity p u = 0 := by
      rw [jointDensity_def]; exact Finset.prod_eq_zero (Finset.mem_univ t₀) ht₀
    simp [hj0]
  · push Not at hzero
    rw [← Finset.mul_sum, jointDensity_def, Real.log_prod fun t _ ↦ hzero t]

private lemma measurable_log_cond {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    {p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ} (hp : IsValidCondDensity U S p) (t : Fin T) :
    Measurable (fun uLe : Fin (t.1 + 1) → ℝ ↦
      Real.log (p t (prefixVec t.1 (Nat.le_succ t.1) uLe) (uLe ⟨t.1, Nat.lt_succ_self t.1⟩))) :=
  Real.measurable_log.comp ((isValid_meas hp t).comp
    ((measurable_prefixVec t.1 (Nat.le_succ t.1)).prodMk
      (measurable_pi_apply (⟨t.1, Nat.lt_succ_self t.1⟩ : Fin (t.1 + 1)))))

/-- Integrability of `jointDensity p * log (jointDensity p)` from integrability of each
conditional entropy term. -/
theorem integrable_jointDensity_mul_log {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    {p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ} (hp : IsValidCondDensity U S p)
    (hint : ∀ t : Fin T, Integrable (fun uLe : Fin (t.1 + 1) → ℝ ↦
      prefixJointDensity p (t.1 + 1) t.2 uLe *
        Real.log (p t (prefixVec t.1 (Nat.le_succ t.1) uLe)
          (uLe ⟨t.1, Nat.lt_succ_self t.1⟩))) volume) :
    Integrable (fun u : Fin T → ℝ ↦ jointDensity p u * Real.log (jointDensity p u)) volume := by
  have hfun : (fun u : Fin T → ℝ ↦ jointDensity p u * Real.log (jointDensity p u)) =
      fun u ↦ ∑ t : Fin T, jointDensity p u * Real.log (p t (prefixVec t.1 t.2.le u) (u t)) :=
    funext (jointDensity_mul_log_eq_sum p)
  rw [hfun]
  refine integrable_finsetSum Finset.univ fun t _ ↦ ?_
  simpa [prefixVec_prefixVec, prefixVec_apply] using
    integrable_jointDensity_mul_prefix hp (t.1 + 1) t.2 (measurable_log_cond hp t) (hint t)

/-- **Chain rule for differential conditional entropy**:
`∑ t, H(U_t | U_{<t}) = -∫ jointDensity p u * log (jointDensity p u) du`. -/
theorem sum_condDiffEntropy_eq_neg_integral {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    {p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ} (hp : IsValidCondDensity U S p)
    (hint : ∀ t : Fin T, Integrable (fun uLe : Fin (t.1 + 1) → ℝ ↦
      prefixJointDensity p (t.1 + 1) t.2 uLe *
        Real.log (p t (prefixVec t.1 (Nat.le_succ t.1) uLe)
          (uLe ⟨t.1, Nat.lt_succ_self t.1⟩))) volume) :
    ∑ t : Fin T, condDiffEntropy p t =
      -∫ u : Fin T → ℝ, jointDensity p u * Real.log (jointDensity p u) := by
  have hterm_int : ∀ t : Fin T, Integrable (fun u : Fin T → ℝ ↦
      jointDensity p u * Real.log (p t (prefixVec t.1 t.2.le u) (u t))) volume := fun t ↦ by
    simpa [prefixVec_prefixVec, prefixVec_apply] using
      integrable_jointDensity_mul_prefix hp (t.1 + 1) t.2 (measurable_log_cond hp t) (hint t)
  have hterm_eq : ∀ t : Fin T, condDiffEntropy p t =
      -∫ u : Fin T → ℝ, jointDensity p u * Real.log (p t (prefixVec t.1 t.2.le u) (u t)) := by
    intro t
    rw [condDiffEntropy_def]
    simp_rw [neg_mul]
    rw [integral_neg]
    congr 1
    simpa [prefixVec_prefixVec, prefixVec_apply] using
      (prefixJointDensity_eq_marginal hp (t.1 + 1) t.2 (measurable_log_cond hp t) (hint t)).symm
  simp_rw [hterm_eq, Finset.sum_neg_distrib]
  congr 1
  rw [← integral_finsetSum Finset.univ fun t _ ↦ hterm_int t]
  exact integral_congr_ae
    (Filter.Eventually.of_forall fun u ↦ (jointDensity_mul_log_eq_sum p u).symm)

/-- Bridge between the sum of conditional differential entropies and canonical relative
differential entropy `InformationTheory.relDiffEntropy (volume.restrict S) (jointMeasure p)`. -/
theorem sum_condDiffEntropy_eq_relDiffEntropy {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    (hS : MeasurableSet S) {p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ}
    (hp : IsValidCondDensity U S p)
    (hint : ∀ t : Fin T, Integrable (fun uLe : Fin (t.1 + 1) → ℝ ↦
      prefixJointDensity p (t.1 + 1) t.2 uLe *
        Real.log (p t (prefixVec t.1 (Nat.le_succ t.1) uLe)
          (uLe ⟨t.1, Nat.lt_succ_self t.1⟩))) volume) :
    ((∑ t : Fin T, condDiffEntropy p t : ℝ) : EReal) =
      InformationTheory.relDiffEntropy (volume.restrict S) (jointMeasure p) := by
  let m : Measure (Fin T → ℝ) := volume.restrict S
  let f : (Fin T → ℝ) → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (jointDensity p u)
  have hwd : jointMeasure p = m.withDensity f := by
    rw [jointMeasure_def]
    have hae : f =ᵐ[volume] S.indicator f := by
      filter_upwards [isValid_ae_zero hp] with u hu
      by_cases huS : u ∈ S
      · rw [Set.indicator_of_mem huS]
      · rw [Set.indicator_of_notMem huS, show f u = 0 by simp [f, hu huS]]
    rw [withDensity_congr_ae hae, withDensity_indicator hS]
  have hac : jointMeasure p ≪ m := hwd ▸ withDensity_absolutelyContinuous m f
  have hrn : (jointMeasure p).rnDeriv m =ᵐ[m] f :=
    hwd ▸ Measure.rnDeriv_withDensity m (measurable_jointDensity hp).ennreal_ofReal
  let F : (Fin T → ℝ) → ℝ := fun u ↦ jointDensity p u * Real.log (jointDensity p u)
  have hF_ae_ind : F =ᵐ[volume] S.indicator F := by
    filter_upwards [isValid_ae_zero hp] with u hu
    by_cases huS : u ∈ S
    · rw [Set.indicator_of_mem huS]
    · rw [Set.indicator_of_notMem huS, show F u = 0 by simp [F, hu huS]]
  have hrn_ae : (fun u ↦ ((jointMeasure p).rnDeriv m u).toReal *
      Real.log ((jointMeasure p).rnDeriv m u).toReal) =ᵐ[m] F := by
    filter_upwards [hrn] with u hu
    dsimp only [F, f] at hu ⊢
    rw [hu, ENNReal.toReal_ofReal (jointDensity_nonneg hp u)]
  have hi_m : Integrable (fun u ↦ ((jointMeasure p).rnDeriv m u).toReal *
      Real.log ((jointMeasure p).rnDeriv m u).toReal) m :=
    (integrable_jointDensity_mul_log hp hint).restrict.congr hrn_ae.symm
  rw [InformationTheory.relDiffEntropy_of_integrable hac hi_m,
    sum_condDiffEntropy_eq_neg_integral hp hint, integral_congr_ae hrn_ae]
  congr 2
  rw [← integral_indicator hS, ← integral_congr_ae hF_ae_ind]

private lemma neZero_restrict_of_pos {T : ℕ} {S : Set (Fin T → ℝ)} (hSpos : 0 < volume S) :
    NeZero (volume.restrict S) :=
  ⟨fun h ↦ by
    have h0 := congrArg (fun ν : Measure (Fin T → ℝ) ↦ ν Set.univ) h
    rw [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] at h0
    exact hSpos.ne' h0⟩

/-- Unconditional `EReal` differential entropy upper bound: for every valid conditional density
family `p` supported on `S`,
`relDiffEntropy (volume.restrict S) (jointMeasure p) ≤ log (volume.real S)`. -/
theorem lemma_explicit_relDiffEntropy_le {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    (hSpos : 0 < volume S) (hStop : volume S ≠ ⊤)
    {p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ} (hp : IsValidCondDensity U S p) :
    InformationTheory.relDiffEntropy (volume.restrict S) (jointMeasure p) ≤
      (Real.log (volume.real S) : EReal) := by
  let _ : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hStop.lt_top⟩
  let _ : NeZero (volume.restrict S) := neZero_restrict_of_pos hSpos
  let _ : IsProbabilityMeasure (jointMeasure p) := isProbabilityMeasure_jointMeasure hp
  simpa [measureReal_def, Measure.restrict_apply_univ] using
    InformationTheory.relDiffEntropy_le_log_measureReal_univ (volume.restrict S) (jointMeasure p)

/-- Unconditional `EReal` equality characterization: equality in
`relDiffEntropy (volume.restrict S) (jointMeasure p) ≤ log (volume.real S)` holds iff
`jointMeasure p` is the uniform probability measure on `S`. -/
theorem lemma_explicit_relDiffEntropy_eq_iff {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    (hSpos : 0 < volume S) (hStop : volume S ≠ ⊤)
    {p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ} (hp : IsValidCondDensity U S p) :
    InformationTheory.relDiffEntropy (volume.restrict S) (jointMeasure p) =
        (Real.log (volume.real S) : EReal) ↔
      jointMeasure p = (volume S)⁻¹ • volume.restrict S := by
  let _ : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hStop.lt_top⟩
  let _ : NeZero (volume.restrict S) := neZero_restrict_of_pos hSpos
  let _ : IsProbabilityMeasure (jointMeasure p) := isProbabilityMeasure_jointMeasure hp
  simpa [measureReal_def, Measure.restrict_apply_univ] using
    InformationTheory.relDiffEntropy_eq_log_measureReal_univ_iff
      (volume.restrict S) (jointMeasure p)

/-- Unconditional `EReal` capacity attainment by MEF:
`relDiffEntropy (volume.restrict S) (jointMeasure (mefDensity S)) = log (volume.real S)`. -/
theorem lemma_explicit_relDiffEntropy_mef {T : ℕ} (hT : 0 < T) {S : Set (Fin T → ℝ)}
    (hS : MeasurableSet S) (hSpos : 0 < volume S) (hStop : volume S ≠ ⊤) :
    InformationTheory.relDiffEntropy (volume.restrict S) (jointMeasure (mefDensity S)) =
      (Real.log (volume.real S) : EReal) := by
  have hmef := isValidCondDensity_mefDensity hT hS (fun _ _ _ _ ↦ Set.mem_univ _) hSpos hStop
  exact (lemma_explicit_relDiffEntropy_eq_iff hSpos hStop hmef).mpr
    (jointMeasure_mefDensity_eq_uniform hT hS hSpos hStop)

/-- Conditional entropy sum upper bound: every valid conditional density family with integrable
conditional entropies satisfies `∑ t, H(U_t | U_{<t}) ≤ log (volume.real S)`. -/
theorem lemma_explicit_upper_bound {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    (hS : MeasurableSet S) (hSpos : 0 < volume S) (hStop : volume S ≠ ⊤)
    {p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ} (hp : IsValidCondDensity U S p)
    (hint : ∀ t : Fin T, Integrable (fun uLe : Fin (t.1 + 1) → ℝ ↦
      prefixJointDensity p (t.1 + 1) t.2 uLe *
        Real.log (p t (prefixVec t.1 (Nat.le_succ t.1) uLe)
          (uLe ⟨t.1, Nat.lt_succ_self t.1⟩))) volume) :
    ∑ t : Fin T, condDiffEntropy p t ≤ Real.log (volume.real S) := by
  rw [← EReal.coe_le_coe_iff, sum_condDiffEntropy_eq_relDiffEntropy hS hp hint]
  exact lemma_explicit_relDiffEntropy_le hSpos hStop hp

private lemma volume_ne_top_of_subset_pi {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    (hSU : S ⊆ Set.univ.pi fun _ : Fin T ↦ U) (hUtop : volume U ≠ ⊤) :
    volume S ≠ ⊤ := by
  have hle := volume_subsequentSet_le_pow hSU 0 (Nat.zero_le T) ![]
  rw [volume_subsequentSet_zero] at hle
  exact ne_top_of_le_ne_top (ENNReal.pow_ne_top hUtop) hle

private lemma abs_mul_log_le {x M : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    |x * Real.log x| ≤ 1 + M * M := by
  have hM0 : 0 ≤ M := le_trans hx0 hxM
  rcases hx0.eq_or_lt with rfl | hx
  · simp only [Real.log_zero, mul_zero, abs_zero]; positivity
  · by_cases hx1 : x ≤ 1
    · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx0 (Real.log_nonpos hx0 hx1))]
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
      rw [Real.log_inv] at hinv
      have h1 : x * (-Real.log x) ≤ x * (x⁻¹ - 1) := mul_le_mul_of_nonneg_left hinv hx0
      have h2 : x * (x⁻¹ - 1) = 1 - x := by field_simp
      nlinarith
    · push Not at hx1
      rw [abs_of_nonneg (mul_nonneg hx0 (Real.log_nonneg hx1.le))]
      have h1 : x * Real.log x ≤ x * (x - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) hx0
      nlinarith

private lemma measurable_abs_vol_mul_log {T : ℕ} {S : Set (Fin T → ℝ)} (hS : MeasurableSet S)
    (k : ℕ) (hk : k ≤ T) :
    Measurable (fun uPrev : Fin k → ℝ ↦
      ENNReal.ofReal |(volume (subsequentSet S k hk uPrev)).toReal *
        Real.log (volume (subsequentSet S k hk uPrev)).toReal|) := by
  have hv := (measurable_volume_subsequentSet hS k hk).ennreal_toReal
  exact (continuous_abs.measurable.comp (hv.mul (Real.measurable_log.comp hv))).ennreal_ofReal

private lemma lintegral_abs_vol_mul_log_lt_top {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    (hSU : S ⊆ Set.univ.pi fun _ : Fin T ↦ U) (hUtop : volume U ≠ ⊤) (k : ℕ) (hk : k ≤ T) :
    ∫⁻ uPrev : Fin k → ℝ,
      ENNReal.ofReal |(volume (subsequentSet S k hk uPrev)).toReal *
        Real.log (volume (subsequentSet S k hk uPrev)).toReal| < ⊤ := by
  let M : ℝ := (volume.real U) ^ (T - k)
  let A : Set (Fin k → ℝ) := {uPrev | 0 < volume (subsequentSet S k hk uPrev)}
  have hA_sub : A ⊆ Set.univ.pi fun _ : Fin k ↦ U := by
    intro uPrev huPrev i _
    rcases nonempty_of_measure_ne_zero (Set.mem_ofPred.mp huPrev).ne' with ⟨v, hv⟩
    have hmem := hSU (mem_subsequentSet_iff.mp hv) ⟨i.1, lt_of_lt_of_le i.2 hk⟩ (Set.mem_univ _)
    rwa [joinVec_apply_lt k hk uPrev v i.2] at hmem
  have hA_lt : volume A < ⊤ := by
    calc volume A
        ≤ volume (Set.univ.pi fun _ : Fin k ↦ U) := measure_mono hA_sub
      _ = (volume U) ^ k := by rw [volume_pi_pi]; simp
      _ < ⊤ := (ENNReal.pow_ne_top hUtop).lt_top
  have hle : ∀ uPrev : Fin k → ℝ,
      ENNReal.ofReal |(volume (subsequentSet S k hk uPrev)).toReal *
        Real.log (volume (subsequentSet S k hk uPrev)).toReal| ≤
        A.indicator (fun _ ↦ ENNReal.ofReal (1 + M * M)) uPrev := by
    intro uPrev
    by_cases hmem : uPrev ∈ A
    · rw [Set.indicator_of_mem hmem]
      refine ENNReal.ofReal_le_ofReal (abs_mul_log_le ENNReal.toReal_nonneg ?_)
      calc (volume (subsequentSet S k hk uPrev)).toReal
          ≤ ((volume U) ^ (T - k)).toReal :=
            ENNReal.toReal_mono (ENNReal.pow_ne_top hUtop)
              (volume_subsequentSet_le_pow hSU k hk uPrev)
        _ = M := by simp [M, measureReal_def]
    · have hz : volume (subsequentSet S k hk uPrev) = 0 := by
        simpa [A, pos_iff_ne_zero] using hmem
      simp [Set.indicator_of_notMem hmem, hz]
  calc ∫⁻ uPrev : Fin k → ℝ,
        ENNReal.ofReal |(volume (subsequentSet S k hk uPrev)).toReal *
          Real.log (volume (subsequentSet S k hk uPrev)).toReal|
      ≤ ∫⁻ uPrev : Fin k → ℝ, A.indicator (fun _ ↦ ENNReal.ofReal (1 + M * M)) uPrev :=
        lintegral_mono hle
    _ ≤ ENNReal.ofReal (1 + M * M) * volume A := lintegral_indicator_const_le A _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA_lt

/-- When `S ⊆ U^T` with `volume U < ⊤` and `0 < volume S`, every conditional entropy integrand of
`mefDensity S` is Lebesgue integrable. -/
theorem integrable_condDiffEntropy_mefDensity {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    (hS : MeasurableSet S) (hSU : S ⊆ Set.univ.pi fun _ : Fin T ↦ U)
    (hUtop : volume U ≠ ⊤) (hSpos : 0 < volume S) (t : Fin T) :
    Integrable (fun uLe : Fin (t.1 + 1) → ℝ ↦
      prefixJointDensity (mefDensity S) (t.1 + 1) t.2 uLe *
        Real.log (mefDensity S t (prefixVec t.1 (Nat.le_succ t.1) uLe)
          (uLe ⟨t.1, Nat.lt_succ_self t.1⟩))) volume := by
  have hStop : volume S ≠ ⊤ := volume_ne_top_of_subset_pi hSU hUtop
  let F : (Fin (t.1 + 1) → ℝ) → ℝ := fun uLe ↦
    prefixJointDensity (mefDensity S) (t.1 + 1) t.2 uLe *
      Real.log (mefDensity S t (prefixVec t.1 (Nat.le_succ t.1) uLe)
        (uLe ⟨t.1, Nat.lt_succ_self t.1⟩))
  have hmeas_pref : Measurable (prefixJointDensity (mefDensity S) (t.1 + 1) t.2) := by
    rw [show prefixJointDensity (mefDensity S) (t.1 + 1) t.2 = fun uLe ↦
        ∏ l : Fin (t.1 + 1), mefDensity S ⟨l.1, lt_of_lt_of_le l.2 t.2⟩
          (prefixVec l.1 l.2.le uLe) (uLe l) from
      funext fun uLe ↦ prefixJointDensity_def (mefDensity S) (t.1 + 1) t.2 uLe]
    exact Finset.measurable_prod Finset.univ fun l _ ↦
      (measurable_mefDensity hS ⟨l.1, lt_of_lt_of_le l.2 t.2⟩).comp
        ((measurable_prefixVec l.1 l.2.le).prodMk (measurable_pi_apply l))
  have hmeas_F : Measurable F :=
    hmeas_pref.mul (Real.measurable_log.comp ((measurable_mefDensity hS t).comp
      ((measurable_prefixVec t.1 (Nat.le_succ t.1)).prodMk
        (measurable_pi_apply (⟨t.1, Nat.lt_succ_self t.1⟩ : Fin (t.1 + 1))))))
  refine ⟨hmeas_F.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  let V : ℝ := (volume S).toReal
  have hVpos : 0 < V := ENNReal.toReal_pos hSpos.ne' hStop
  let G₁ : (Fin (t.1 + 1) → ℝ) → ℝ≥0∞ := fun uLe ↦
    ENNReal.ofReal V⁻¹ * ENNReal.ofReal |(volume (subsequentSet S (t.1 + 1) t.2 uLe)).toReal *
      Real.log (volume (subsequentSet S (t.1 + 1) t.2 uLe)).toReal|
  let G₂ : (Fin (t.1 + 1) → ℝ) → ℝ≥0∞ := fun uLe ↦
    ENNReal.ofReal (V⁻¹ * ((volume (subsequentSet S (t.1 + 1) t.2 uLe)).toReal *
      |Real.log (volume (subsequentSet S t.1 t.2.le
        (prefixVec t.1 (Nat.le_succ t.1) uLe))).toReal|))
  have hpt : ∀ uLe : Fin (t.1 + 1) → ℝ, ‖F uLe‖ₑ ≤ G₁ uLe + G₂ uLe := by
    intro uLe
    have hG1_eq : G₁ uLe = ENNReal.ofReal (V⁻¹ *
        |(volume (subsequentSet S (t.1 + 1) t.2 uLe)).toReal *
          Real.log (volume (subsequentSet S (t.1 + 1) t.2 uLe)).toReal|) :=
      (ENNReal.ofReal_mul (inv_nonneg.mpr hVpos.le)).symm
    rw [Real.eNorm_eq_ofReal_abs, hG1_eq, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hp_nonneg : 0 ≤ prefixJointDensity (mefDensity S) (t.1 + 1) t.2 uLe := by
      rw [prefixJointDensity_def]; exact Finset.prod_nonneg fun _ _ ↦ mefDensity_nonneg S _ _ _
    rcases hp_nonneg.eq_or_lt with h0 | hpos
    · rw [show F uLe = 0 by simp [F, ← h0], abs_zero]; positivity
    · have hcore : ∀ l : Fin (t.1 + 1),
          0 < volume (subsequentSet S l.1 (le_trans l.2.le t.2) (prefixVec l.1 l.2.le uLe)) ∧
          volume (subsequentSet S l.1 (le_trans l.2.le t.2) (prefixVec l.1 l.2.le uLe)) ≠ ⊤ := by
        intro l
        have hfac_pos : 0 < mefDensity S ⟨l.1, lt_of_lt_of_le l.2 t.2⟩
            (prefixVec l.1 l.2.le uLe) (uLe l) := by
          by_contra hle
          have hfac0 : mefDensity S ⟨l.1, lt_of_lt_of_le l.2 t.2⟩
              (prefixVec l.1 l.2.le uLe) (uLe l) = 0 :=
            le_antisymm (not_lt.mp hle) (mefDensity_nonneg S _ _ _)
          have hprod0 : prefixJointDensity (mefDensity S) (t.1 + 1) t.2 uLe = 0 := by
            rw [prefixJointDensity_def]; exact Finset.prod_eq_zero (Finset.mem_univ l) hfac0
          linarith
        rw [mefDensity_def] at hfac_pos
        split_ifs at hfac_pos with hbad
        · exact absurd hfac_pos (lt_irrefl 0)
        · push Not at hbad; exact ⟨pos_iff_ne_zero.mpr hbad.1, hbad.2⟩
      have hpref_eq := prefixJointDensity_mefDensity_of_pos (t.1 + 1) t.2 uLe hSpos hStop hcore
      have hlast := hcore ⟨t.1, Nat.lt_succ_self t.1⟩
      have hsnoc : Fin.snoc (prefixVec t.1 (Nat.le_succ t.1) uLe)
          (uLe ⟨t.1, Nat.lt_succ_self t.1⟩) = uLe := by
        simpa [prefixStepEquiv_apply, prefixStepEquiv_symm_apply] using
          (prefixStepEquiv (α := ℝ) t.1).left_inv uLe
      set v₁ := (volume (subsequentSet S (t.1 + 1) t.2 uLe)).toReal
      set v₀ := (volume (subsequentSet S t.1 t.2.le (prefixVec t.1 (Nat.le_succ t.1) uLe))).toReal
      have hmef_eq : mefDensity S t (prefixVec t.1 (Nat.le_succ t.1) uLe)
          (uLe ⟨t.1, Nat.lt_succ_self t.1⟩) = v₁ / v₀ := by
        rw [mefDensity_of_pos_ne_top hlast.1 hlast.2, hsnoc]
      have hv₁_pos : 0 < v₁ := by
        rw [hpref_eq] at hpos
        exact pos_of_mul_pos_left (by simpa [div_eq_mul_inv] using hpos) (inv_nonneg.mpr hVpos.le)
      have hv₀_pos : 0 < v₀ := ENNReal.toReal_pos hlast.1.ne' hlast.2
      have hF_rw : F uLe = V⁻¹ * (v₁ * Real.log v₁) - V⁻¹ * (v₁ * Real.log v₀) := by
        dsimp only [F]; rw [hpref_eq, hmef_eq, Real.log_div hv₁_pos.ne' hv₀_pos.ne']; ring
      rw [hF_rw]
      calc |V⁻¹ * (v₁ * Real.log v₁) - V⁻¹ * (v₁ * Real.log v₀)|
          ≤ |V⁻¹ * (v₁ * Real.log v₁)| + |V⁻¹ * (v₁ * Real.log v₀)| := abs_sub _ _
        _ = V⁻¹ * |v₁ * Real.log v₁| + V⁻¹ * (v₁ * |Real.log v₀|) := by
            rw [abs_mul V⁻¹, abs_mul V⁻¹, abs_mul v₁ (Real.log v₀),
              abs_of_pos (inv_pos.mpr hVpos), abs_of_pos hv₁_pos]
  have hG₁_meas : Measurable G₁ :=
    measurable_const.mul (measurable_abs_vol_mul_log hS (t.1 + 1) t.2)
  have hG₁_lt : ∫⁻ uLe, G₁ uLe < ⊤ := by
    rw [lintegral_const_mul _ (measurable_abs_vol_mul_log hS (t.1 + 1) t.2)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lintegral_abs_vol_mul_log_lt_top hSU hUtop (t.1 + 1) t.2)
  have hG₂_lt : ∫⁻ uLe, G₂ uLe < ⊤ := by
    have hv1 := (measurable_volume_subsequentSet hS (t.1 + 1) t.2).ennreal_toReal
    have hv0 := ((measurable_volume_subsequentSet hS t.1 t.2.le).comp
      (measurable_prefixVec t.1 (Nat.le_succ t.1))).ennreal_toReal
    have hG₂_meas : Measurable G₂ :=
      (measurable_const.mul (hv1.mul (continuous_abs.measurable.comp
        (Real.measurable_log.comp hv0)))).ennreal_ofReal
    have hmp := (volume_preserving_prefixStepEquiv t.1).symm
    have hG₂_comp : Measurable (fun q : (Fin t.1 → ℝ) × ℝ ↦
        G₂ ((prefixStepEquiv (α := ℝ) t.1).symm q)) :=
      hG₂_meas.comp (prefixStepEquiv (α := ℝ) t.1).symm.measurable
    rw [← hmp.lintegral_comp_emb (prefixStepEquiv (α := ℝ) t.1).symm.measurableEmbedding,
      lintegral_prod _ hG₂_comp.aemeasurable]
    have hinner : ∀ uPrev : Fin t.1 → ℝ,
        ∫⁻ a : ℝ, G₂ (Fin.snoc uPrev a) =
          ENNReal.ofReal V⁻¹ *
            ENNReal.ofReal |(volume (subsequentSet S t.1 t.2.le uPrev)).toReal *
              Real.log (volume (subsequentSet S t.1 t.2.le uPrev)).toReal| := by
      intro uPrev
      have hfun : (fun a : ℝ ↦ G₂ (Fin.snoc uPrev a)) =
          fun a ↦ (ENNReal.ofReal V⁻¹ *
            ENNReal.ofReal |Real.log (volume (subsequentSet S t.1 t.2.le uPrev)).toReal|) *
              volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev a)) := funext fun a ↦ by
        have hv1_ne_top : volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev a)) ≠ ⊤ :=
          ne_top_of_le_ne_top (ENNReal.pow_ne_top hUtop)
            (volume_subsequentSet_le_pow hSU (t.1 + 1) t.2 (Fin.snoc uPrev a))
        dsimp only [G₂]
        rw [prefixVec_snoc, ENNReal.ofReal_mul (inv_nonneg.mpr hVpos.le),
          ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hv1_ne_top]
        ring
      have hmeas_a : Measurable (fun a : ℝ ↦
          volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev a))) :=
        (measurable_volume_subsequentSet_snoc hS t).comp (measurable_const.prodMk measurable_id)
      have hv0_ne_top : volume (subsequentSet S t.1 t.2.le uPrev) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.pow_ne_top hUtop)
          (volume_subsequentSet_le_pow hSU t.1 t.2.le uPrev)
      rw [hfun, lintegral_const_mul _ hmeas_a, lintegral_volume_subsequentSet_snoc hS t uPrev,
        mul_assoc]
      congr 1
      set c := (volume (subsequentSet S t.1 t.2.le uPrev)).toReal
      have hc : volume (subsequentSet S t.1 t.2.le uPrev) = ENNReal.ofReal c :=
        (ENNReal.ofReal_toReal hv0_ne_top).symm
      rw [hc, ← ENNReal.ofReal_mul (abs_nonneg _), mul_comm |Real.log c|, abs_mul,
        abs_of_nonneg ENNReal.toReal_nonneg]
    simp_rw [prefixStepEquiv_symm_apply, hinner]
    rw [lintegral_const_mul _ (measurable_abs_vol_mul_log hS t.1 t.2.le)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lintegral_abs_vol_mul_log_lt_top hSU hUtop t.1 t.2.le)
  calc ∫⁻ uLe, ‖F uLe‖ₑ
      ≤ ∫⁻ uLe, (G₁ uLe + G₂ uLe) := lintegral_mono hpt
    _ = (∫⁻ uLe, G₁ uLe) + (∫⁻ uLe, G₂ uLe) := lintegral_add_left hG₁_meas G₂
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hG₁_lt, hG₂_lt⟩

/-- Attainment of the upper bound by the maximum entropy feedback density:
when `S ⊆ U^T` with `volume U < ⊤` and `0 < volume S`, `mefDensity S` achieves total conditional
differential entropy `∑ t, condDiffEntropy (mefDensity S) t = Real.log (volume.real S)`. -/
theorem lemma_explicit_mef_attains {T : ℕ} (hT : 0 < T) {U : Set ℝ} {S : Set (Fin T → ℝ)}
    (hS : MeasurableSet S) (hSU : S ⊆ Set.univ.pi fun _ : Fin T ↦ U)
    (hUtop : volume U ≠ ⊤) (hSpos : 0 < volume S) :
    ∑ t : Fin T, condDiffEntropy (mefDensity S) t = Real.log (volume.real S) := by
  have hStop : volume S ≠ ⊤ := volume_ne_top_of_subset_pi hSU hUtop
  have hmef := isValidCondDensity_mefDensity hT hS hSU hSpos hStop
  have hint := integrable_condDiffEntropy_mefDensity hS hSU hUtop hSpos
  exact EReal.coe_eq_coe_iff.mp
    ((sum_condDiffEntropy_eq_relDiffEntropy hS hmef hint).trans
      (lemma_explicit_relDiffEntropy_mef hT hS hSpos hStop))

/-- Almost-everywhere uniqueness of the maximum entropy feedback density:
any valid conditional density family with integrable conditional entropies achieving
`∑ t, condDiffEntropy p t = Real.log (volume.real S)` induces the uniform probability measure on
`S`, agrees a.e. in joint and all prefix marginal densities with `mefDensity S`, and agrees a.e.
with `mefDensity S t uPrev` for a.e. positive-measure prefix `uPrev`. -/
theorem lemma_explicit_unique_ae {T : ℕ} (hT : 0 < T) {U : Set ℝ} {S : Set (Fin T → ℝ)}
    (hS : MeasurableSet S) (hSpos : 0 < volume S) (hStop : volume S ≠ ⊤)
    {p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ} (hp : IsValidCondDensity U S p)
    (hint : ∀ t : Fin T, Integrable (fun uLe : Fin (t.1 + 1) → ℝ ↦
      prefixJointDensity p (t.1 + 1) t.2 uLe *
        Real.log (p t (prefixVec t.1 (Nat.le_succ t.1) uLe)
          (uLe ⟨t.1, Nat.lt_succ_self t.1⟩))) volume)
    (heq : ∑ t : Fin T, condDiffEntropy p t = Real.log (volume.real S)) :
    (jointMeasure p = (volume S)⁻¹ • volume.restrict S ∧
      jointDensity p =ᵐ[volume] jointDensity (mefDensity S)) ∧
    (∀ (k : ℕ) (hk : k ≤ T),
      prefixJointDensity p k hk =ᵐ[volume] prefixJointDensity (mefDensity S) k hk) ∧
    (∀ t : Fin T, ∀ᵐ uPrev ∂volume,
      0 < volume (subsequentSet S t.1 t.2.le uPrev) →
        p t uPrev =ᵐ[volume] mefDensity S t uPrev) := by
  have hmef := isValidCondDensity_mefDensity hT hS (fun _ _ _ _ ↦ Set.mem_univ _) hSpos hStop
  have hmeas_eq : jointMeasure p = (volume S)⁻¹ • volume.restrict S :=
    (lemma_explicit_relDiffEntropy_eq_iff hSpos hStop hp).mp
      (by rw [← sum_condDiffEntropy_eq_relDiffEntropy hS hp hint, heq])
  have hjm_eq : jointMeasure p = jointMeasure (mefDensity S) :=
    hmeas_eq.trans (jointMeasure_mefDensity_eq_uniform hT hS hSpos hStop).symm
  have hjd_ae : jointDensity p =ᵐ[volume] jointDensity (mefDensity S) := by
    have hrn1 := Measure.rnDeriv_withDensity (volume : Measure (Fin T → ℝ))
      (measurable_jointDensity hp).ennreal_ofReal
    have hrn2 := Measure.rnDeriv_withDensity (volume : Measure (Fin T → ℝ))
      (measurable_jointDensity hmef).ennreal_ofReal
    rw [← jointMeasure_def] at hrn1 hrn2
    rw [hjm_eq] at hrn1
    filter_upwards [hrn1.symm.trans hrn2] with u hu
    exact (ENNReal.ofReal_eq_ofReal_iff (jointDensity_nonneg hp u)
      (jointDensity_nonneg hmef u)).mp hu
  have hpref_ae : ∀ (k : ℕ) (hk : k ≤ T),
      prefixJointDensity p k hk =ᵐ[volume] prefixJointDensity (mefDensity S) k hk := by
    intro k hk
    have hprod : ∀ᵐ q : (Fin k → ℝ) × (Fin (T - k) → ℝ) ∂(volume.prod volume),
        jointDensity p (joinVec k hk q) = jointDensity (mefDensity S) (joinVec k hk q) :=
      ((volume_preserving_splitEquiv k hk).symm.quasiMeasurePreserving.ae_eq_comp hjd_ae).mono
        fun _ hq ↦ by simpa only [Function.comp_apply, splitEquiv_symm_apply] using hq
    filter_upwards [Measure.ae_ae_of_ae_prod hprod] with uPrev huPrev
    have hof : ENNReal.ofReal (prefixJointDensity p k hk uPrev) =
        ENNReal.ofReal (prefixJointDensity (mefDensity S) k hk uPrev) := by
      rw [← lintegral_jointDensity_joinVec_eq hp k hk uPrev,
        ← lintegral_jointDensity_joinVec_eq hmef k hk uPrev]
      exact lintegral_congr_ae (huPrev.mono fun _ hw ↦ by dsimp only; rw [hw])
    exact (ENNReal.ofReal_eq_ofReal_iff (prefixJointDensity_nonneg hp k hk uPrev)
      (prefixJointDensity_nonneg hmef k hk uPrev)).mp hof
  refine ⟨⟨hmeas_eq, hjd_ae⟩, hpref_ae, fun t ↦ ?_⟩
  have hsnoc_ae : ∀ᵐ q : (Fin t.1 → ℝ) × ℝ ∂(volume.prod volume),
      prefixJointDensity p (t.1 + 1) t.2 (Fin.snoc q.1 q.2) =
        prefixJointDensity (mefDensity S) (t.1 + 1) t.2 (Fin.snoc q.1 q.2) :=
    ((volume_preserving_prefixStepEquiv t.1).symm.quasiMeasurePreserving.ae_eq_comp
      (hpref_ae (t.1 + 1) t.2)).mono fun _ hq ↦ by
        simpa only [Function.comp_apply, prefixStepEquiv_symm_apply] using hq
  have hunif_prod : ∀ᵐ q : (Fin t.1 → ℝ) × (Fin (T - t.1) → ℝ) ∂(volume.prod volume),
      jointDensity (mefDensity S) (joinVec t.1 t.2.le q) =
        S.indicator (fun _ ↦ (volume.real S)⁻¹) (joinVec t.1 t.2.le q) :=
    ((volume_preserving_splitEquiv t.1 t.2.le).symm.quasiMeasurePreserving.ae_eq_comp
      (jointDensity_mefDensity_ae_eq_uniform hT hS hStop)).mono fun _ hq ↦ by
        simpa only [Function.comp_apply, splitEquiv_symm_apply] using hq
  filter_upwards [Measure.ae_ae_of_ae_prod hsnoc_ae, hpref_ae t.1 t.2.le,
    Measure.ae_ae_of_ae_prod hunif_prod] with uPrev hu_snoc hu_pref hu_unif hvol_pos
  have hpref_mef_pos : 0 < prefixJointDensity (mefDensity S) t.1 t.2.le uPrev := by
    have hof_eq : ENNReal.ofReal (prefixJointDensity (mefDensity S) t.1 t.2.le uPrev) =
        (volume S)⁻¹ * volume (subsequentSet S t.1 t.2.le uPrev) := by
      rw [← lintegral_jointDensity_joinVec_eq hmef t.1 t.2.le uPrev]
      have hae_w : (fun w : Fin (T - t.1) → ℝ ↦
          ENNReal.ofReal (jointDensity (mefDensity S) (joinVec t.1 t.2.le (uPrev, w)))) =ᵐ[volume]
          (subsequentSet S t.1 t.2.le uPrev).indicator fun _ ↦ (volume S)⁻¹ := by
        filter_upwards [hu_unif] with w hw
        rw [hw]
        by_cases hmem : w ∈ subsequentSet S t.1 t.2.le uPrev
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (mem_subsequentSet_iff.mp hmem),
            measureReal_def, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hSpos.ne' hStop),
            ENNReal.ofReal_toReal hStop]
        · rw [Set.indicator_of_notMem hmem,
            Set.indicator_of_notMem (by rwa [← mem_subsequentSet_iff]), ENNReal.ofReal_zero]
      rw [lintegral_congr_ae hae_w,
        lintegral_indicator_const (measurableSet_subsequentSet hS t.1 t.2.le uPrev)]
    exact ENNReal.ofReal_pos.mp
      (hof_eq ▸ ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hStop) hvol_pos.ne')
  filter_upwards [hu_snoc] with u hu
  rw [prefixJointDensity_snoc p t uPrev u, prefixJointDensity_snoc (mefDensity S) t uPrev u,
    hu_pref] at hu
  exact mul_left_cancel₀ hpref_mef_pos.ne' hu

/-! ### Part C: Corollary III.1 (feasibility and flexibility) and Remark 4 (zero-section) -/

/-- If `mefDensity S` is strictly positive along every step of `u`, then `u ∈ positiveCore S`. -/
theorem mem_positiveCore_of_mefDensity_pos {T : ℕ} (hT : 0 < T)
    {S : Set (Fin T → ℝ)} {u : Fin T → ℝ}
    (hpos : ∀ t : Fin T, 0 < mefDensity S t (prefixVec t.1 t.2.le u) (u t)) :
    u ∈ positiveCore S := by
  rw [mem_positiveCore_iff]
  refine ⟨?_, fun t ↦ ?_⟩
  · by_contra huS
    have h0 := mefDensity_last_eq_zero_of_not_mem hT huS
    exact absurd (hpos ⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩) (by rw [h0]; exact lt_irrefl 0)
  · have ht := hpos t
    rw [mefDensity_def] at ht
    split_ifs at ht with hbad
    · exact absurd ht (lt_irrefl 0)
    · push Not at hbad; exact ⟨pos_iff_ne_zero.mpr hbad.1, hbad.2⟩

/-- Feasibility from positive MEF densities: any trajectory with strictly positive MEF conditional
densities at every time step belongs to `S`. -/
theorem coro_property_feasibility {T : ℕ} (hT : 0 < T)
    {S : Set (Fin T → ℝ)} {u : Fin T → ℝ}
    (hpos : ∀ t : Fin T, 0 < mefDensity S t (prefixVec t.1 t.2.le u) (u t)) :
    u ∈ S :=
  positiveCore_subset S (mem_positiveCore_of_mefDensity_pos hT hpos)

/-- Flexibility monotonicity of the MEF density: on a positive finite-measure prefix section, higher
MEF conditional density corresponds to a larger subsequent feasible volume. -/
theorem coro_property_flexibility {T : ℕ} {S : Set (Fin T → ℝ)} (t : Fin T)
    (uPrev : Fin t.1 → ℝ) {u u' : ℝ}
    (hpos : 0 < volume (subsequentSet S t.1 t.2.le uPrev))
    (htop : volume (subsequentSet S t.1 t.2.le uPrev) ≠ ⊤)
    (hu_top : volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) ≠ ⊤)
    (hu'_top : volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u')) ≠ ⊤)
    (hle : mefDensity S t uPrev u' ≤ mefDensity S t uPrev u) :
    volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u')) ≤
      volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) := by
  rw [mefDensity_of_pos_ne_top hpos htop u', mefDensity_of_pos_ne_top hpos htop u,
    div_le_div_iff_of_pos_right (ENNReal.toReal_pos hpos.ne' htop)] at hle
  exact (ENNReal.toReal_le_toReal hu'_top hu_top).mp hle

/-- Flexibility monotonicity under a finite-measure action space `U`: automatically discharges the
section finiteness hypotheses whenever `S ⊆ U^T` and `volume U < ⊤`. -/
theorem coro_property_flexibility_of_volume_lt_top {T : ℕ} {U : Set ℝ}
    {S : Set (Fin T → ℝ)} (hSU : S ⊆ Set.univ.pi fun _ : Fin T ↦ U)
    (hUtop : volume U ≠ ⊤) (t : Fin T) (uPrev : Fin t.1 → ℝ) {u u' : ℝ}
    (hpos : 0 < volume (subsequentSet S t.1 t.2.le uPrev))
    (hle : mefDensity S t uPrev u' ≤ mefDensity S t uPrev u) :
    volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u')) ≤
      volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) :=
  coro_property_flexibility t uPrev hpos
    (ne_top_of_le_ne_top (ENNReal.pow_ne_top hUtop)
      (volume_subsequentSet_le_pow hSU t.1 t.2.le uPrev))
    (ne_top_of_le_ne_top (ENNReal.pow_ne_top hUtop)
      (volume_subsequentSet_le_pow hSU (t.1 + 1) t.2 (Fin.snoc uPrev u)))
    (ne_top_of_le_ne_top (ENNReal.pow_ne_top hUtop)
      (volume_subsequentSet_le_pow hSU (t.1 + 1) t.2 (Fin.snoc uPrev u')))
    hle

/-- Almost-everywhere vanishing of subsequent sections above a null prefix section:
if `volume (subsequentSet S t uPrev) = 0`, then
`volume (subsequentSet S (t + 1) (snoc uPrev u)) = 0` for Lebesgue-almost every `u : ℝ`. -/
theorem ae_volume_subsequentSet_snoc_eq_zero {T : ℕ} {S : Set (Fin T → ℝ)}
    (hS : MeasurableSet S) (t : Fin T) {uPrev : Fin t.1 → ℝ}
    (hz : volume (subsequentSet S t.1 t.2.le uPrev) = 0) :
    ∀ᵐ u ∂volume, volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) = 0 := by
  have hmeas : Measurable (fun u : ℝ ↦
      volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u))) :=
    (measurable_volume_subsequentSet_snoc hS t).comp (measurable_const.prodMk measurable_id)
  have hlint : ∫⁻ u : ℝ, volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) = 0 := by
    rw [lintegral_volume_subsequentSet_snoc hS t uPrev, hz]
  exact (lintegral_eq_zero_iff hmeas).mp hlint

end

end Papers.arxiv_2012_11261
