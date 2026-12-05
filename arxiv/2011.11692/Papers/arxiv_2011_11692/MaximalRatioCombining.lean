module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Kumar, Barry Cardiff, Mark F.
   Flanagan, "NOMA-Based Cooperative Relaying with Receive Diversity in Nakagami-m Fading
   Channels", arXiv:2011.11692 (v1), https://arxiv.org/abs/2011.11692. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.IncompleteGammaLaplace
public import Papers.arxiv_2011_11692.SystemModel
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.Nakagami.Basic

import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Relations

/-!
# Maximal-Ratio Combining Performance Analysis for CRS-NOMA in Nakagami-$m$ Fading

Formalization of the maximal-ratio combining (MRC) channel-gain distributions, exact closed-form
ergodic rates, Rayleigh special-case reductions, and exact closed-form outage probability from
Sections IV-A, IV-C, and Appendix B of *NOMA-Based Cooperative Relaying with Receive Diversity in
Nakagami-$m$ Fading Channels* (`arXiv:2011.11692v1`).

## Main results

* `hasLaw_mrcGain_gammaMeasure`: the MRC sum-of-squares link gain
  $\mathfrak{g} = \sum_{i=1}^N |h_i|^2$ of $N$ independent $\mathrm{Nakagami}(m, \Omega)$
  branches follows $\mathrm{Gamma}(m N, m / \Omega)$ (Appendix B).
* `cdf_mrcGain_eq_regularizedGamma` and `cdf_mrcGain_eq_one_sub_sum`: regularized incomplete Gamma
  and finite Erlang series forms of the MRC link-gain CDF (Eq. (31)).
* `one_sub_cdf_mrcMinGain1` and `one_sub_cdf_mrcMinGain2`: complementary CDFs of the bottleneck
  MRC gains $\mathcal{X} = \min\{\mathfrak{g}_{sr}, \mathfrak{g}_{sd}\}$ (Eq. (32)) and
  $\mathcal{Y} = \min\{\mathfrak{g}_{sr} a_2, \mathfrak{g}_{rd}\}$ (Eq. (21)).
* `ergodicRateS1MRC_eq_closed` (Theorem 2, Eq. (18)), `ergodicRateS2MRC_eq_closed`
  (Proposition 2, Eq. (20)), and `ergodicRateMRC_eq_closed` (Eq. (22)): exact closed-form
  ergodic rates in terms of $\Gamma(-\mu - \nu, \cdot)$, together with their Rayleigh ($m = 1$)
  and single-antenna Rayleigh ($m = N = 1$) reductions (Section IV-A).
* `outageProbMRC_eq_closed`: exact closed-form outage probability $P_{\mathrm{MRC}}$ in terms of
  regularized lower incomplete Gamma functions (Section IV-C, Eq. (28)).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2011_11692

open MeasureTheory ProbabilityTheory Set

/-! ### Private Independence, Gamma, and Integral Helpers -/

private theorem iIndepFun_linkGain {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {ι : Type*} {h : ι → Ω₀ → ℂ} (hindep : ProbabilityTheory.iIndepFun h P) :
    ProbabilityTheory.iIndepFun (fun i ω ↦ linkGain (h i) ω) P := by
  have hcomp := hindep.comp (fun _ (z : ℂ) ↦ ‖z‖ ^ 2)
    (fun _ ↦ continuous_norm.measurable.pow_const 2)
  refine hcomp.congr fun i ↦ Filter.Eventually.of_forall fun ω ↦ ?_
  simp only [Function.comp_apply, linkGain_apply]

private theorem indepFun_finset_sum_of_notMem_ae
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {ι : Type*}
    {Z : ι → Ω₀ → ℝ} (hindep : ProbabilityTheory.iIndepFun Z P)
    (hZm : ∀ i, AEMeasurable (Z i) P) {t : Finset ι} {a : ι} (ha : a ∉ t) :
    ProbabilityTheory.IndepFun (Z a) (fun ω ↦ ∑ i ∈ t, Z i ω) P := by
  let Z' : ι → Ω₀ → ℝ := fun i ↦ (hZm i).mk (Z i)
  have hZ'_meas : ∀ i, Measurable (Z' i) := fun i ↦ (hZm i).measurable_mk
  have hZ'_ae : ∀ i, Z i =ᵐ[P] Z' i := fun i ↦ (hZm i).ae_eq_mk
  have hindep' : ProbabilityTheory.iIndepFun Z' P := hindep.congr hZ'_ae
  let m₀ : ι → MeasurableSpace Ω₀ :=
    fun i ↦ (inferInstance : MeasurableSpace ℝ).comap (Z' i)
  have hm₀_le : ∀ i, m₀ i ≤ ‹MeasurableSpace Ω₀› := fun i ↦ (hZ'_meas i).comap_le
  have hdisj : Disjoint ({a} : Set ι) (t : Set ι) :=
    Set.disjoint_singleton_left.mpr ha
  have hind_sup : ProbabilityTheory.Indep
      (⨆ i ∈ ({a} : Set ι), m₀ i) (⨆ i ∈ (t : Set ι), m₀ i) P :=
    ProbabilityTheory.indep_iSup_of_disjoint hm₀_le hindep'.iIndep hdisj
  have ha_meas : Measurable[⨆ i ∈ ({a} : Set ι), m₀ i] (Z' a) :=
    (comap_measurable (Z' a)).mono (le_biSup (f := m₀) (s := ({a} : Set ι)) rfl) le_rfl
  have ht_meas : Measurable[⨆ i ∈ (t : Set ι), m₀ i] (fun ω ↦ ∑ i ∈ t, Z' i ω) :=
    Finset.measurable_fun_sum t fun i hi ↦
      (comap_measurable (Z' i)).mono (le_biSup (f := m₀) (s := (t : Set ι)) hi) le_rfl
  have hind_Z' : ProbabilityTheory.IndepFun (Z' a) (fun ω ↦ ∑ i ∈ t, Z' i ω) P := by
    rw [ProbabilityTheory.IndepFun_iff_Indep]
    exact ProbabilityTheory.indep_of_indep_of_le_left
      (ProbabilityTheory.indep_of_indep_of_le_right hind_sup ht_meas.comap_le) ha_meas.comap_le
  have hsum_ae : (fun ω ↦ ∑ i ∈ t, Z i ω) =ᵐ[P] (fun ω ↦ ∑ i ∈ t, Z' i ω) := by
    have hall : ∀ᵐ ω ∂P, ∀ i ∈ t, Z i ω = Z' i ω :=
      (Filter.eventually_all_finset t).mpr fun i _ ↦ hZ'_ae i
    filter_upwards [hall] with ω hω
    exact Finset.sum_congr rfl fun i hi ↦ hω i hi
  exact hind_Z'.congr (hZ'_ae a).symm hsum_ae.symm

private theorem indepFun_sum_elim_blocks_ae
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {N₁ N₂ : ℕ}
    {Z₁ : Fin N₁ → Ω₀ → ℝ} {Z₂ : Fin N₂ → Ω₀ → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim Z₁ Z₂) P)
    (hm₁ : ∀ i, AEMeasurable (Z₁ i) P) (hm₂ : ∀ j, AEMeasurable (Z₂ j) P)
    {Φ₁ : (Fin N₁ → ℝ) → ℝ} {Φ₂ : (Fin N₂ → ℝ) → ℝ}
    (hΦ₁ : Measurable Φ₁) (hΦ₂ : Measurable Φ₂) :
    ProbabilityTheory.IndepFun
      (fun ω ↦ Φ₁ (fun i ↦ Z₁ i ω)) (fun ω ↦ Φ₂ (fun j ↦ Z₂ j ω)) P := by
  let Z₁' : Fin N₁ → Ω₀ → ℝ := fun i ↦ (hm₁ i).mk (Z₁ i)
  let Z₂' : Fin N₂ → Ω₀ → ℝ := fun j ↦ (hm₂ j).mk (Z₂ j)
  have hZ₁'_meas : ∀ i, Measurable (Z₁' i) := fun i ↦ (hm₁ i).measurable_mk
  have hZ₂'_meas : ∀ j, Measurable (Z₂' j) := fun j ↦ (hm₂ j).measurable_mk
  have hsum_ae : ∀ idx : Fin N₁ ⊕ Fin N₂, Sum.elim Z₁ Z₂ idx =ᵐ[P] Sum.elim Z₁' Z₂' idx := by
    rintro (i | j)
    · exact (hm₁ i).ae_eq_mk
    · exact (hm₂ j).ae_eq_mk
  have hindep' : ProbabilityTheory.iIndepFun (Sum.elim Z₁' Z₂') P := hindep.congr hsum_ae
  let m₀ : Fin N₁ ⊕ Fin N₂ → MeasurableSpace Ω₀ :=
    fun idx ↦ (inferInstance : MeasurableSpace ℝ).comap (Sum.elim Z₁' Z₂' idx)
  have hm₀_le : ∀ idx, m₀ idx ≤ ‹MeasurableSpace Ω₀› := by
    rintro (i | j)
    · exact (hZ₁'_meas i).comap_le
    · exact (hZ₂'_meas j).comap_le
  have hdisj : Disjoint (Set.range (Sum.inl : Fin N₁ → Fin N₁ ⊕ Fin N₂))
      (Set.range (Sum.inr : Fin N₂ → Fin N₁ ⊕ Fin N₂)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, rfl⟩ ⟨_, h⟩
    cases h
  have hind_sup : ProbabilityTheory.Indep
      (⨆ idx ∈ Set.range (Sum.inl : Fin N₁ → Fin N₁ ⊕ Fin N₂), m₀ idx)
      (⨆ idx ∈ Set.range (Sum.inr : Fin N₂ → Fin N₁ ⊕ Fin N₂), m₀ idx) P :=
    ProbabilityTheory.indep_iSup_of_disjoint hm₀_le hindep'.iIndep hdisj
  have h1_meas : Measurable[⨆ idx ∈ Set.range (Sum.inl : Fin N₁ → Fin N₁ ⊕ Fin N₂), m₀ idx]
      (fun ω ↦ Φ₁ (fun i ↦ Z₁' i ω)) :=
    hΦ₁.comp (@Measurable.of_eval _ _ _
      (⨆ idx ∈ Set.range (Sum.inl : Fin N₁ → Fin N₁ ⊕ Fin N₂), m₀ idx) _ _ fun i ↦
        (comap_measurable (Sum.elim Z₁' Z₂' (Sum.inl i))).mono
          (le_biSup (f := m₀) (s := Set.range Sum.inl) ⟨i, rfl⟩) le_rfl)
  have h2_meas : Measurable[⨆ idx ∈ Set.range (Sum.inr : Fin N₂ → Fin N₁ ⊕ Fin N₂), m₀ idx]
      (fun ω ↦ Φ₂ (fun j ↦ Z₂' j ω)) :=
    hΦ₂.comp (@Measurable.of_eval _ _ _
      (⨆ idx ∈ Set.range (Sum.inr : Fin N₂ → Fin N₁ ⊕ Fin N₂), m₀ idx) _ _ fun j ↦
        (comap_measurable (Sum.elim Z₁' Z₂' (Sum.inr j))).mono
          (le_biSup (f := m₀) (s := Set.range Sum.inr) ⟨j, rfl⟩) le_rfl)
  have hind_Φ' : ProbabilityTheory.IndepFun
      (fun ω ↦ Φ₁ (fun i ↦ Z₁' i ω)) (fun ω ↦ Φ₂ (fun j ↦ Z₂' j ω)) P := by
    rw [ProbabilityTheory.IndepFun_iff_Indep]
    exact ProbabilityTheory.indep_of_indep_of_le_left
      (ProbabilityTheory.indep_of_indep_of_le_right hind_sup h2_meas.comap_le) h1_meas.comap_le
  have hΦ₁_ae : (fun ω ↦ Φ₁ (fun i ↦ Z₁ i ω)) =ᵐ[P] (fun ω ↦ Φ₁ (fun i ↦ Z₁' i ω)) := by
    have hall : ∀ᵐ ω ∂P, ∀ i, Z₁ i ω = Z₁' i ω :=
      ae_all_iff.mpr fun i ↦ (hm₁ i).ae_eq_mk
    filter_upwards [hall] with ω hω
    congr 1; exact funext hω
  have hΦ₂_ae : (fun ω ↦ Φ₂ (fun j ↦ Z₂ j ω)) =ᵐ[P] (fun ω ↦ Φ₂ (fun j ↦ Z₂' j ω)) := by
    have hall : ∀ᵐ ω ∂P, ∀ j, Z₂ j ω = Z₂' j ω :=
      ae_all_iff.mpr fun j ↦ (hm₂ j).ae_eq_mk
    filter_upwards [hall] with ω hω
    congr 1; exact funext hω
  exact hind_Φ'.congr hΦ₁_ae.symm hΦ₂_ae.symm

private theorem iIndepFun_fin_two_of_indepFun
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {X Y : Ω₀ → ℝ} (hXY : X ⟂ᵢ[P] Y) :
    ProbabilityTheory.iIndepFun ![X, Y] P := by
  rw [ProbabilityTheory.iIndepFun_iff]
  intro S sets hsets
  rw [ProbabilityTheory.IndepFun_iff] at hXY
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · have hS : S = Finset.univ := by ext i; fin_cases i <;> simp [h0, h1]
    subst hS
    rw [Fin.prod_univ_two]
    have hinter : (⋂ i ∈ (Finset.univ : Finset (Fin 2)), sets i) = sets 0 ∩ sets 1 := by
      ext ω; simp [Fin.forall_fin_two]
    rw [hinter]
    exact hXY _ _ (hsets 0 (Finset.mem_univ 0)) (hsets 1 (Finset.mem_univ 1))
  · have hS : S = {0} := by ext i; fin_cases i <;> simp [h0, h1]
    subst hS; simp
  · have hS : S = {1} := by ext i; fin_cases i <;> simp [h0, h1]
    subst hS; simp
  · have hS : S = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
    subst hS; simp

private theorem hasLaw_finset_sum_linkGain_gammaMeasure
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {N m : ℕ}
    (hm : 1 ≤ m) {Ω : ℝ} (hΩ : 0 < Ω) {h : Fin N → Ω₀ → ℂ}
    (hindep : ProbabilityTheory.iIndepFun h P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (fun ω ↦ ‖h i ω‖)
      (TauCeti.Probability.nakagamiMeasure m Ω) P)
    (s : Finset (Fin N)) (hs : s.Nonempty) :
    ProbabilityTheory.HasLaw (fun ω ↦ ∑ i ∈ s, linkGain (h i) ω)
      (ProbabilityTheory.gammaMeasure ((m * s.card : ℕ) : ℝ) ((m : ℝ) / Ω)) P := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (m : ℝ) / Ω := div_pos hm_pos hΩ
  have hindep_gain := iIndepFun_linkGain hindep
  have hlaw_gain : ∀ i, ProbabilityTheory.HasLaw (linkGain (h i))
      (ProbabilityTheory.gammaMeasure (m : ℝ) ((m : ℝ) / Ω)) P := by
    intro i
    have hg := TauCeti.Probability.hasLaw_gammaMeasure_of_hasLaw_nakagamiMeasure hm_pos hΩ (hlaw i)
    refine hg.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [linkGain_apply]
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    have h1 : (fun ω ↦ ∑ i ∈ ({a} : Finset (Fin N)), linkGain (h i) ω) = linkGain (h a) := by
      ext ω; simp
    rw [h1, Finset.card_singleton, mul_one]
    exact hlaw_gain a
  | cons a t ha ht ih =>
    have ha_pos : (0 : ℝ) < ((m * t.card : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (by omega) (Finset.card_pos.mpr ht))
    have hind_at : ProbabilityTheory.IndepFun (linkGain (h a))
        (fun ω ↦ ∑ i ∈ t, linkGain (h i) ω) P :=
      indepFun_finset_sum_of_notMem_ae hindep_gain (fun i ↦ (hlaw_gain i).aemeasurable) ha
    have hsum_law := hind_at.hasLaw_fun_add (hlaw_gain a) ih
    rw [TauCeti.Probability.gammaMeasure_conv_gammaMeasure hm_pos ha_pos hr_pos] at hsum_law
    have hcard : (m : ℝ) + ((m * t.card : ℕ) : ℝ) =
        ((m * (Finset.cons a t ha).card : ℕ) : ℝ) := by
      rw [Finset.card_cons]
      push_cast
      ring
    rw [hcard] at hsum_law
    refine hsum_law.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Finset.sum_cons]

private theorem measurable_sum_real {N : ℕ} :
    Measurable (fun v : Fin N → ℝ ↦ ∑ i : Fin N, v i) :=
  Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i

private theorem iIndepFun_left_of_sum_elim
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {ι₁ ι₂ : Type*}
    {h₁ : ι₁ → Ω₀ → ℂ} {h₂ : ι₂ → Ω₀ → ℂ}
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h₁ h₂) P) :
    ProbabilityTheory.iIndepFun h₁ P :=
  (hindep.precomp Sum.inl_injective).congr fun _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl

private theorem iIndepFun_right_of_sum_elim
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {ι₁ ι₂ : Type*}
    {h₁ : ι₁ → Ω₀ → ℂ} {h₂ : ι₂ → Ω₀ → ℂ}
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h₁ h₂) P) :
    ProbabilityTheory.iIndepFun h₂ P :=
  (hindep.precomp Sum.inr_injective).congr fun _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl

private theorem integrableOn_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {S : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem setIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {S : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    ∫ x in S, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in S, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_int : IntegrableOn (f a) S := hf a (Finset.mem_insert_self a t)
    have ht_int : IntegrableOn (fun x ↦ ∑ i ∈ t, f i x) S :=
      integrableOn_finset_sum t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [MeasureTheory.integral_add ha_int ht_int,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem integrable_id_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable id (ProbabilityTheory.gammaMeasure a r) := by
  let _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha hr
  exact (TauCeti.Probability.memLp_id_gammaMeasure ha hr).integrable one_le_two

/-! ### MRC Link-Gain Gamma Convolution and CDF (Appendix B, eqs. 452, 456, 460, 464, 293) -/

/-- Gamma law of the MRC effective channel gain $\mathfrak{g} = \sum_{i=1}^N |h_i|^2$ for $N$
independent $\mathrm{Nakagami}(m, \Omega)$ fading branches (Appendix B):
$$\mathfrak{g} \sim \mathrm{Gamma}\!\left(m N,\, \frac{m}{\Omega}\right).$$ -/
theorem hasLaw_mrcGain_gammaMeasure
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {N m : ℕ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) {Ω : ℝ} (hΩ : 0 < Ω) {h : Fin N → Ω₀ → ℂ}
    (hindep : ProbabilityTheory.iIndepFun h P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (fun ω ↦ ‖h i ω‖)
      (TauCeti.Probability.nakagamiMeasure m Ω) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ ∑ i : Fin N, linkGain (h i) ω)
      (ProbabilityTheory.gammaMeasure ((m * N : ℕ) : ℝ) ((m : ℝ) / Ω)) P := by
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩
  simpa only [Finset.card_univ, Fintype.card_fin] using
    hasLaw_finset_sum_linkGain_gammaMeasure hm hΩ hindep hlaw Finset.univ huniv

/-- Gamma law of the MRC effective channel gain $\mathfrak{g}_{sr}$ on the $S \to R$ link. -/
theorem hasLaw_mrcGainSr_gammaMeasure
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {N_r m_sr : ℕ}
    (hNr : 1 ≤ N_r) (hm_sr : 1 ≤ m_sr) {Ω_sr : ℝ} (hΩ_sr : 0 < Ω_sr)
    {h_sr : Fin N_r → Ω₀ → ℂ} (hindep : ProbabilityTheory.iIndepFun h_sr P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_sr i ω‖)
      (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P) :
    ProbabilityTheory.HasLaw (mrcGainSr h_sr)
      (ProbabilityTheory.gammaMeasure ((m_sr * N_r : ℕ) : ℝ) ((m_sr : ℝ) / Ω_sr)) P := by
  simpa only [mrcGainSr_def] using hasLaw_mrcGain_gammaMeasure hNr hm_sr hΩ_sr hindep hlaw

/-- Gamma law of the MRC effective channel gain $\mathfrak{g}_{sd}$ on the $S \to D$ link. -/
theorem hasLaw_mrcGainSd_gammaMeasure
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {N_d m_sd : ℕ}
    (hNd : 1 ≤ N_d) (hm_sd : 1 ≤ m_sd) {Ω_sd : ℝ} (hΩ_sd : 0 < Ω_sd)
    {h_sd : Fin N_d → Ω₀ → ℂ} (hindep : ProbabilityTheory.iIndepFun h_sd P)
    (hlaw : ∀ j, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_sd j ω‖)
      (TauCeti.Probability.nakagamiMeasure m_sd Ω_sd) P) :
    ProbabilityTheory.HasLaw (mrcGainSd h_sd)
      (ProbabilityTheory.gammaMeasure ((m_sd * N_d : ℕ) : ℝ) ((m_sd : ℝ) / Ω_sd)) P := by
  simpa only [mrcGainSd_def] using hasLaw_mrcGain_gammaMeasure hNd hm_sd hΩ_sd hindep hlaw

/-- Gamma law of the MRC effective channel gain $\mathfrak{g}_{rd}$ on the $R \to D$ link. -/
theorem hasLaw_mrcGainRd_gammaMeasure
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {N_d m_rd : ℕ}
    (hNd : 1 ≤ N_d) (hm_rd : 1 ≤ m_rd) {Ω_rd : ℝ} (hΩ_rd : 0 < Ω_rd)
    {h_rd : Fin N_d → Ω₀ → ℂ} (hindep : ProbabilityTheory.iIndepFun h_rd P)
    (hlaw : ∀ k, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_rd k ω‖)
      (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    ProbabilityTheory.HasLaw (mrcGainRd h_rd)
      (ProbabilityTheory.gammaMeasure ((m_rd * N_d : ℕ) : ℝ) ((m_rd : ℝ) / Ω_rd)) P := by
  simpa only [mrcGainRd_def] using hasLaw_mrcGain_gammaMeasure hNd hm_rd hΩ_rd hindep hlaw

/-- Continuity of the CDF of an MRC link gain under Nakagami-$m$ fading. -/
theorem continuous_cdf_mrcGain
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {N m : ℕ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) {Ω : ℝ} (hΩ : 0 < Ω) {h : Fin N → Ω₀ → ℂ}
    (hindep : ProbabilityTheory.iIndepFun h P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (fun ω ↦ ‖h i ω‖)
      (TauCeti.Probability.nakagamiMeasure m Ω) P) :
    Continuous (ProbabilityTheory.cdf (P.map (fun ω ↦ ∑ i : Fin N, linkGain (h i) ω))) := by
  rw [(hasLaw_mrcGain_gammaMeasure hN hm hΩ hindep hlaw).map_eq]
  exact TauCeti.Probability.continuous_cdf_gammaMeasure
    (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega)))
    (div_pos (Nat.cast_pos.mpr (by omega)) hΩ)

/-- Regularized lower incomplete Gamma representation of the MRC link-gain CDF:
$$F_{\mathfrak{g}}(x) = P\!\left(m N,\, \frac{m}{\Omega} x\right).$$ -/
theorem cdf_mrcGain_eq_regularizedGamma
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {N m : ℕ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) {Ω : ℝ} (hΩ : 0 < Ω) {h : Fin N → Ω₀ → ℂ}
    (hindep : ProbabilityTheory.iIndepFun h P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (fun ω ↦ ‖h i ω‖)
      (TauCeti.Probability.nakagamiMeasure m Ω) P) (x : ℝ) :
    ProbabilityTheory.cdf (P.map (fun ω ↦ ∑ i : Fin N, linkGain (h i) ω)) x =
      TauCeti.regularizedGamma ((m * N : ℕ) : ℝ) (((m : ℝ) / Ω) * x) := by
  rw [(hasLaw_mrcGain_gammaMeasure hN hm hΩ hindep hlaw).map_eq]
  exact TauCeti.Probability.cdf_gammaMeasure_eq
    (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega)))
    (div_pos (Nat.cast_pos.mpr (by omega)) hΩ) x

/-- Finite Erlang sum representation of the MRC link-gain CDF for $x \ge 0$
(Appendix B, Eq. (31)):
$$F_{\mathfrak{g}}(x) = 1 - \exp\!\left(-\frac{m x}{\Omega}\right)
  \sum_{\mu = 0}^{m N - 1} \frac{m^\mu x^\mu}{\Omega^\mu \mu!}.$$ -/
theorem cdf_mrcGain_eq_one_sub_sum
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {N m : ℕ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) {Ω : ℝ} (hΩ : 0 < Ω) {h : Fin N → Ω₀ → ℂ}
    (hindep : ProbabilityTheory.iIndepFun h P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (fun ω ↦ ‖h i ω‖)
      (TauCeti.Probability.nakagamiMeasure m Ω) P) {x : ℝ} (hx : 0 ≤ x) :
    ProbabilityTheory.cdf (P.map (fun ω ↦ ∑ i : Fin N, linkGain (h i) ω)) x =
      1 - Real.exp (-((m : ℝ) * x / Ω)) *
        ∑ μ ∈ Finset.range (m * N), ((m : ℝ) ^ μ * x ^ μ) / (Ω ^ μ * (μ.factorial : ℝ)) := by
  have hmN : m * N ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))
  have harg : 0 ≤ ((m : ℝ) / Ω) * x :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg m) hΩ.le) hx
  rw [cdf_mrcGain_eq_regularizedGamma hN hm hΩ hindep hlaw x,
    TauCeti.regularizedGamma_natCast hmN harg]
  have hdiv : ((m : ℝ) / Ω) * x = (m : ℝ) * x / Ω := by ring
  rw [hdiv]
  congr 2
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [div_pow, mul_pow]
  field_simp [hΩ.ne']

/-- Complementary CDF of the bottleneck MRC gain
$\mathcal{X} = \min\{\mathfrak{g}_{sr}, \mathfrak{g}_{sd}\}$ for $x \ge 0$
(Appendix B, Eq. (32)):
$$1 - F_{\mathcal{X}}(x) = \exp(-\Phi x)
  \sum_{\mu = 0}^{m_{sr} N_r - 1} \sum_{\nu = 0}^{m_{sd} N_d - 1}
  \frac{m_{sr}^\mu m_{sd}^\nu x^{\mu + \nu}}{\Omega_{sr}^\mu \Omega_{sd}^\nu \mu! \nu!},$$
where $\Phi = m_{sr}/\Omega_{sr} + m_{sd}/\Omega_{sd}$. -/
theorem one_sub_cdf_mrcMinGain1
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {N_r N_d m_sr m_sd : ℕ}
    (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (hm_sr : 1 ≤ m_sr) (hm_sd : 1 ≤ m_sd)
    {Ω_sr Ω_sd : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_sd : 0 < Ω_sd)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd : Fin N_d → Ω₀ → ℂ}
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr h_sd) P)
    (hlaw_sr : ∀ i, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_sr i ω‖)
      (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_sd : ∀ j, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_sd j ω‖)
      (TauCeti.Probability.nakagamiMeasure m_sd Ω_sd) P)
    {x : ℝ} (hx : 0 ≤ x) :
    1 - ProbabilityTheory.cdf (P.map (mrcMinGain1 h_sr h_sd)) x =
      Real.exp (-(((m_sr : ℝ) / Ω_sr + (m_sd : ℝ) / Ω_sd) * x)) *
        ∑ μ ∈ Finset.range (m_sr * N_r), ∑ ν ∈ Finset.range (m_sd * N_d),
          ((m_sr : ℝ) ^ μ * (m_sd : ℝ) ^ ν * x ^ (μ + ν)) /
            (Ω_sr ^ μ * Ω_sd ^ ν * (μ.factorial : ℝ) * (ν.factorial : ℝ)) := by
  have hlaw_g_sr := hasLaw_mrcGainSr_gammaMeasure hNr hm_sr hΩ_sr
    (iIndepFun_left_of_sum_elim hindep) hlaw_sr
  have hlaw_g_sd := hasLaw_mrcGainSd_gammaMeasure hNd hm_sd hΩ_sd
    (iIndepFun_right_of_sum_elim hindep) hlaw_sd
  have h_sr_pos : (0 : ℝ) < ((m_sr * N_r : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have h_sd_pos : (0 : ℝ) < ((m_sd * N_d : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hr_sr : (0 : ℝ) < (m_sr : ℝ) / Ω_sr := div_pos (Nat.cast_pos.mpr (by omega)) hΩ_sr
  have hr_sd : (0 : ℝ) < (m_sd : ℝ) / Ω_sd := div_pos (Nat.cast_pos.mpr (by omega)) hΩ_sd
  let _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure h_sr_pos hr_sr
  let _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure h_sd_pos hr_sd
  have : IsProbabilityMeasure P := hlaw_g_sr.isProbabilityMeasure
  have hprob : ∀ idx : Fin 2, IsProbabilityMeasure
      ((![ProbabilityTheory.gammaMeasure ((m_sr * N_r : ℕ) : ℝ) ((m_sr : ℝ) / Ω_sr),
          ProbabilityTheory.gammaMeasure ((m_sd * N_d : ℕ) : ℝ) ((m_sd : ℝ) / Ω_sd)] :
          Fin 2 → Measure ℝ) idx) := by
    intro idx
    fin_cases idx
    · exact ProbabilityTheory.isProbabilityMeasure_gammaMeasure h_sr_pos hr_sr
    · exact ProbabilityTheory.isProbabilityMeasure_gammaMeasure h_sd_pos hr_sd
  have hind_pair : ProbabilityTheory.iIndepFun ![mrcGainSr h_sr, mrcGainSd h_sd] P := by
    refine iIndepFun_fin_two_of_indepFun ?_
    have hindep_g := iIndepFun_linkGain hindep
    have h12 := indepFun_sum_elim_blocks_ae
      (Z₁ := fun i ↦ linkGain (h_sr i)) (Z₂ := fun j ↦ linkGain (h_sd j))
      (hindep_g.congr fun idx ↦ Filter.Eventually.of_forall fun ω ↦ by
        rcases idx with i | j <;> rfl)
      (fun i ↦ by rw [linkGain_def]; exact (hlaw_sr i).aemeasurable.pow_const 2)
      (fun j ↦ by rw [linkGain_def]; exact (hlaw_sd j).aemeasurable.pow_const 2)
      measurable_sum_real measurable_sum_real
    refine h12.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    · simp only [mrcGainSr_apply]
    · simp only [mrcGainSd_apply]
  have hmin_eq :
      (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty
        (fun idx : Fin 2 ↦ (![mrcGainSr h_sr, mrcGainSd h_sd] : Fin 2 → Ω₀ → ℝ) idx ω)) =
        mrcMinGain1 h_sr h_sd := by
    ext ω
    simp [Fin.univ_succ, mrcMinGain1_apply]
  have hcdf_min := TauCeti.Probability.cdf_min_indep
    (X := ![mrcGainSr h_sr, mrcGainSd h_sd])
    (μs := ![ProbabilityTheory.gammaMeasure ((m_sr * N_r : ℕ) : ℝ) ((m_sr : ℝ) / Ω_sr),
      ProbabilityTheory.gammaMeasure ((m_sd * N_d : ℕ) : ℝ) ((m_sd : ℝ) / Ω_sd)])
    hind_pair (fun idx ↦ by fin_cases idx <;> assumption) x
  rw [hmin_eq, Fin.prod_univ_two] at hcdf_min
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hcdf_min
  rw [hcdf_min, sub_sub_cancel, ← hlaw_g_sr.map_eq, ← hlaw_g_sd.map_eq,
    mrcGainSr_def, mrcGainSd_def,
    cdf_mrcGain_eq_one_sub_sum hNr hm_sr hΩ_sr (iIndepFun_left_of_sum_elim hindep) hlaw_sr hx,
    cdf_mrcGain_eq_one_sub_sum hNd hm_sd hΩ_sd (iIndepFun_right_of_sum_elim hindep) hlaw_sd hx]
  simp only [sub_sub_cancel]
  have hexp_mul :
      Real.exp (-((m_sr : ℝ) * x / Ω_sr)) * Real.exp (-((m_sd : ℝ) * x / Ω_sd)) =
        Real.exp (-(((m_sr : ℝ) / Ω_sr + (m_sd : ℝ) / Ω_sd) * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (Real.exp (-((m_sr : ℝ) * x / Ω_sr)) *
        ∑ μ ∈ Finset.range (m_sr * N_r),
          ((m_sr : ℝ) ^ μ * x ^ μ) / (Ω_sr ^ μ * (μ.factorial : ℝ))) *
      (Real.exp (-((m_sd : ℝ) * x / Ω_sd)) *
        ∑ ν ∈ Finset.range (m_sd * N_d),
          ((m_sd : ℝ) ^ ν * x ^ ν) / (Ω_sd ^ ν * (ν.factorial : ℝ)))
      = (Real.exp (-((m_sr : ℝ) * x / Ω_sr)) * Real.exp (-((m_sd : ℝ) * x / Ω_sd))) *
          ((∑ μ ∈ Finset.range (m_sr * N_r),
              ((m_sr : ℝ) ^ μ * x ^ μ) / (Ω_sr ^ μ * (μ.factorial : ℝ))) *
            (∑ ν ∈ Finset.range (m_sd * N_d),
              ((m_sd : ℝ) ^ ν * x ^ ν) / (Ω_sd ^ ν * (ν.factorial : ℝ)))) := by ring
    _ = Real.exp (-(((m_sr : ℝ) / Ω_sr + (m_sd : ℝ) / Ω_sd) * x)) *
          ∑ μ ∈ Finset.range (m_sr * N_r), ∑ ν ∈ Finset.range (m_sd * N_d),
            ((m_sr : ℝ) ^ μ * (m_sd : ℝ) ^ ν * x ^ (μ + ν)) /
              (Ω_sr ^ μ * Ω_sd ^ ν * (μ.factorial : ℝ) * (ν.factorial : ℝ)) := by
        rw [hexp_mul, Finset.sum_mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [pow_add]
        field_simp [hΩ_sr.ne', hΩ_sd.ne']

/-- Complementary CDF of the bottleneck MRC gain
$\mathcal{Y} = \min\{\mathfrak{g}_{sr} a_2, \mathfrak{g}_{rd}\}$ for $x \ge 0$ (Eq. (21)):
$$1 - F_{\mathcal{Y}}(x) = \exp(-\Xi x)
  \sum_{\mu = 0}^{m_{sr} N_r - 1} \sum_{\nu = 0}^{m_{rd} N_d - 1}
  \frac{m_{sr}^\mu m_{rd}^\nu x^{\mu + \nu}}{a_2^\mu \Omega_{sr}^\mu \Omega_{rd}^\nu \mu! \nu!},$$
where $\Xi = m_{sr}/(\Omega_{sr} a_2) + m_{rd}/\Omega_{rd}$. -/
theorem one_sub_cdf_mrcMinGain2
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {N_r N_d m_sr m_rd : ℕ}
    (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (hm_sr : 1 ≤ m_sr) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_rd a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_rd : 0 < Ω_rd) (ha₂ : 0 < a₂)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_rd : Fin N_d → Ω₀ → ℂ}
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr h_rd) P)
    (hlaw_sr : ∀ i, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_sr i ω‖)
      (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_rd : ∀ k, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_rd k ω‖)
      (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P)
    {x : ℝ} (hx : 0 ≤ x) :
    1 - ProbabilityTheory.cdf (P.map (mrcMinGain2 a₂ h_sr h_rd)) x =
      Real.exp (-(((m_sr : ℝ) / (Ω_sr * a₂) + (m_rd : ℝ) / Ω_rd) * x)) *
        ∑ μ ∈ Finset.range (m_sr * N_r), ∑ ν ∈ Finset.range (m_rd * N_d),
          ((m_sr : ℝ) ^ μ * (m_rd : ℝ) ^ ν * x ^ (μ + ν)) /
            (a₂ ^ μ * Ω_sr ^ μ * Ω_rd ^ ν * (μ.factorial : ℝ) * (ν.factorial : ℝ)) := by
  have hlaw_g_sr := hasLaw_mrcGainSr_gammaMeasure hNr hm_sr hΩ_sr
    (iIndepFun_left_of_sum_elim hindep) hlaw_sr
  have hlaw_g_rd := hasLaw_mrcGainRd_gammaMeasure hNd hm_rd hΩ_rd
    (iIndepFun_right_of_sum_elim hindep) hlaw_rd
  have hlaw_scaled : ProbabilityTheory.HasLaw (fun ω ↦ mrcGainSr h_sr ω * a₂)
      (ProbabilityTheory.gammaMeasure ((m_sr * N_r : ℕ) : ℝ) (((m_sr : ℝ) / Ω_sr) / a₂)) P := by
    have hmap : ProbabilityTheory.HasLaw (fun ω ↦ a₂ * mrcGainSr h_sr ω)
        ((ProbabilityTheory.gammaMeasure ((m_sr * N_r : ℕ) : ℝ) ((m_sr : ℝ) / Ω_sr)).map
          (a₂ * ·)) P :=
      (ProbabilityTheory.hasLaw_map (X := fun y : ℝ ↦ a₂ * y) (by fun_prop)).fun_comp hlaw_g_sr
    rw [TauCeti.Probability.gammaMeasure_map_const_mul ha₂] at hmap
    refine hmap.congr (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)
  have h_sr_pos : (0 : ℝ) < ((m_sr * N_r : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have h_rd_pos : (0 : ℝ) < ((m_rd * N_d : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hr_sr : (0 : ℝ) < (m_sr : ℝ) / Ω_sr := div_pos (Nat.cast_pos.mpr (by omega)) hΩ_sr
  have hr_sr_scaled : (0 : ℝ) < ((m_sr : ℝ) / Ω_sr) / a₂ := div_pos hr_sr ha₂
  have hr_rd : (0 : ℝ) < (m_rd : ℝ) / Ω_rd := div_pos (Nat.cast_pos.mpr (by omega)) hΩ_rd
  let _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure h_sr_pos hr_sr
  let _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure h_sr_pos hr_sr_scaled
  let _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure h_rd_pos hr_rd
  have : IsProbabilityMeasure P := hlaw_g_sr.isProbabilityMeasure
  have hprob : ∀ idx : Fin 2, IsProbabilityMeasure
      ((![ProbabilityTheory.gammaMeasure ((m_sr * N_r : ℕ) : ℝ) (((m_sr : ℝ) / Ω_sr) / a₂),
          ProbabilityTheory.gammaMeasure ((m_rd * N_d : ℕ) : ℝ) ((m_rd : ℝ) / Ω_rd)] :
          Fin 2 → Measure ℝ) idx) := by
    intro idx
    fin_cases idx
    · exact ProbabilityTheory.isProbabilityMeasure_gammaMeasure h_sr_pos hr_sr_scaled
    · exact ProbabilityTheory.isProbabilityMeasure_gammaMeasure h_rd_pos hr_rd
  have hind_pair : ProbabilityTheory.iIndepFun
      ![fun ω ↦ mrcGainSr h_sr ω * a₂, mrcGainRd h_rd] P := by
    refine iIndepFun_fin_two_of_indepFun ?_
    have hindep_g := iIndepFun_linkGain hindep
    have h12 := indepFun_sum_elim_blocks_ae
      (Z₁ := fun i ↦ linkGain (h_sr i)) (Z₂ := fun k ↦ linkGain (h_rd k))
      (hindep_g.congr fun idx ↦ Filter.Eventually.of_forall fun ω ↦ by
        rcases idx with i | k <;> rfl)
      (fun i ↦ by rw [linkGain_def]; exact (hlaw_sr i).aemeasurable.pow_const 2)
      (fun k ↦ by rw [linkGain_def]; exact (hlaw_rd k).aemeasurable.pow_const 2)
      (measurable_sum_real.mul_const a₂) measurable_sum_real
    refine h12.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    · simp only [mrcGainSr_apply]
    · simp only [mrcGainRd_apply]
  have hmin_eq :
      (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty
        (fun idx : Fin 2 ↦
          (![fun ω ↦ mrcGainSr h_sr ω * a₂, mrcGainRd h_rd] : Fin 2 → Ω₀ → ℝ) idx ω)) =
        mrcMinGain2 a₂ h_sr h_rd := by
    ext ω
    simp [Fin.univ_succ, mrcMinGain2_apply]
  have hcdf_min := TauCeti.Probability.cdf_min_indep
    (X := ![fun ω ↦ mrcGainSr h_sr ω * a₂, mrcGainRd h_rd])
    (μs := ![ProbabilityTheory.gammaMeasure ((m_sr * N_r : ℕ) : ℝ) (((m_sr : ℝ) / Ω_sr) / a₂),
      ProbabilityTheory.gammaMeasure ((m_rd * N_d : ℕ) : ℝ) ((m_rd : ℝ) / Ω_rd)])
    hind_pair (fun idx ↦ by fin_cases idx <;> assumption) x
  rw [hmin_eq, Fin.prod_univ_two] at hcdf_min
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hcdf_min
  have hrate_eq : ((m_sr : ℝ) / Ω_sr) / a₂ = (m_sr : ℝ) / (Ω_sr * a₂) := div_div _ _ _
  have hmN_sr : m_sr * N_r ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))
  have harg_sr : 0 ≤ ((m_sr : ℝ) / (Ω_sr * a₂)) * x :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg m_sr) (mul_pos hΩ_sr ha₂).le) hx
  have hcdf_scaled :
      1 - ProbabilityTheory.cdf
          (ProbabilityTheory.gammaMeasure ((m_sr * N_r : ℕ) : ℝ) (((m_sr : ℝ) / Ω_sr) / a₂)) x =
        Real.exp (-((m_sr : ℝ) / (Ω_sr * a₂) * x)) *
          ∑ μ ∈ Finset.range (m_sr * N_r),
            ((m_sr : ℝ) ^ μ * x ^ μ) / (a₂ ^ μ * Ω_sr ^ μ * (μ.factorial : ℝ)) := by
    rw [hrate_eq,
      TauCeti.Probability.cdf_gammaMeasure_eq h_sr_pos (by rw [← hrate_eq]; exact hr_sr_scaled) x,
      TauCeti.regularizedGamma_natCast hmN_sr harg_sr, sub_sub_cancel]
    congr 1
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [mul_pow, div_pow, mul_pow]
    field_simp [hΩ_sr.ne', ha₂.ne']
  rw [hcdf_min, sub_sub_cancel, hcdf_scaled, ← hlaw_g_rd.map_eq, mrcGainRd_def,
    cdf_mrcGain_eq_one_sub_sum hNd hm_rd hΩ_rd (iIndepFun_right_of_sum_elim hindep) hlaw_rd hx]
  simp only [sub_sub_cancel]
  have hexp_mul :
      Real.exp (-((m_sr : ℝ) / (Ω_sr * a₂) * x)) * Real.exp (-((m_rd : ℝ) * x / Ω_rd)) =
        Real.exp (-(((m_sr : ℝ) / (Ω_sr * a₂) + (m_rd : ℝ) / Ω_rd) * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (Real.exp (-((m_sr : ℝ) / (Ω_sr * a₂) * x)) *
        ∑ μ ∈ Finset.range (m_sr * N_r),
          ((m_sr : ℝ) ^ μ * x ^ μ) / (a₂ ^ μ * Ω_sr ^ μ * (μ.factorial : ℝ))) *
      (Real.exp (-((m_rd : ℝ) * x / Ω_rd)) *
        ∑ ν ∈ Finset.range (m_rd * N_d),
          ((m_rd : ℝ) ^ ν * x ^ ν) / (Ω_rd ^ ν * (ν.factorial : ℝ)))
      = (Real.exp (-((m_sr : ℝ) / (Ω_sr * a₂) * x)) * Real.exp (-((m_rd : ℝ) * x / Ω_rd))) *
          ((∑ μ ∈ Finset.range (m_sr * N_r),
              ((m_sr : ℝ) ^ μ * x ^ μ) / (a₂ ^ μ * Ω_sr ^ μ * (μ.factorial : ℝ))) *
            (∑ ν ∈ Finset.range (m_rd * N_d),
              ((m_rd : ℝ) ^ ν * x ^ ν) / (Ω_rd ^ ν * (ν.factorial : ℝ)))) := by ring
    _ = Real.exp (-(((m_sr : ℝ) / (Ω_sr * a₂) + (m_rd : ℝ) / Ω_rd) * x)) *
          ∑ μ ∈ Finset.range (m_sr * N_r), ∑ ν ∈ Finset.range (m_rd * N_d),
            ((m_sr : ℝ) ^ μ * (m_rd : ℝ) ^ ν * x ^ (μ + ν)) /
              (a₂ ^ μ * Ω_sr ^ μ * Ω_rd ^ ν * (μ.factorial : ℝ) * (ν.factorial : ℝ)) := by
        rw [hexp_mul, Finset.sum_mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [pow_add]
        field_simp [hΩ_sr.ne', hΩ_rd.ne', ha₂.ne']

/-! ### Closed-Form MRC Ergodic Rates (Theorem 2, Proposition 2, eqs. 270, 286, 300, 303) -/

/-- Closed-form analytical expression for the ergodic rate $\bar{C}_{s_1,\mathrm{MRC}}$ of
symbol $s_1$ in CRS-NOMA with MRC over Nakagami-$m$ fading channels (Theorem 2, Eq. (18)):
$$\bar{C}_{s_1,\mathrm{MRC}} = \frac{1}{2 \ln 2} \sum_{\mu=0}^{m_{sr} N_r - 1}
  \sum_{\nu=0}^{m_{sd} N_d - 1}
  \frac{m_{sr}^\mu m_{sd}^\nu \Gamma(\mu + \nu + 1)}
    {\Omega_{sr}^\mu \Omega_{sd}^\nu \mu! \nu! \rho^{\mu + \nu}}
  \left\{ \exp\!\left(\frac{\Phi}{\rho}\right) \Gamma\!\left(-\mu - \nu, \frac{\Phi}{\rho}\right)
  - \frac{1}{a_2^{\mu + \nu}} \exp\!\left(\frac{\Phi}{\rho a_2}\right)
    \Gamma\!\left(-\mu - \nu, \frac{\Phi}{\rho a_2}\right) \right\},$$
where $\Phi = m_{sr}/\Omega_{sr} + m_{sd}/\Omega_{sd}$. -/
noncomputable def closedErgodicRateS1MRC (N_r N_d m_sr m_sd : ℕ)
    (Ω_sr Ω_sd ρ a₂ : ℝ) : ℝ :=
  (1 / (2 * Real.log 2)) *
    ∑ μ ∈ Finset.range (m_sr * N_r), ∑ ν ∈ Finset.range (m_sd * N_d),
      (((m_sr : ℝ) ^ μ * (m_sd : ℝ) ^ ν * Real.Gamma ((μ + ν : ℕ) + 1)) /
        (Ω_sr ^ μ * Ω_sd ^ ν * (μ.factorial : ℝ) * (ν.factorial : ℝ) * ρ ^ (μ + ν))) *
      (Real.exp (((m_sr : ℝ) / Ω_sr + (m_sd : ℝ) / Ω_sd) / ρ) *
          Real.upperIncompleteGamma (-((μ + ν : ℕ) : ℝ))
            (((m_sr : ℝ) / Ω_sr + (m_sd : ℝ) / Ω_sd) / ρ) -
        (1 / a₂ ^ (μ + ν)) * Real.exp (((m_sr : ℝ) / Ω_sr + (m_sd : ℝ) / Ω_sd) / (ρ * a₂)) *
          Real.upperIncompleteGamma (-((μ + ν : ℕ) : ℝ))
            (((m_sr : ℝ) / Ω_sr + (m_sd : ℝ) / Ω_sd) / (ρ * a₂)))

theorem closedErgodicRateS1MRC_def :
    closedErgodicRateS1MRC = fun N_r N_d m_sr m_sd Ω_sr Ω_sd ρ a₂ ↦
      (1 / (2 * Real.log 2)) *
        ∑ μ ∈ Finset.range (m_sr * N_r), ∑ ν ∈ Finset.range (m_sd * N_d),
          (((m_sr : ℝ) ^ μ * (m_sd : ℝ) ^ ν * Real.Gamma ((μ + ν : ℕ) + 1)) /
            (Ω_sr ^ μ * Ω_sd ^ ν * (μ.factorial : ℝ) * (ν.factorial : ℝ) * ρ ^ (μ + ν))) *
          (Real.exp (((m_sr : ℝ) / Ω_sr + (m_sd : ℝ) / Ω_sd) / ρ) *
              Real.upperIncompleteGamma (-((μ + ν : ℕ) : ℝ))
                (((m_sr : ℝ) / Ω_sr + (m_sd : ℝ) / Ω_sd) / ρ) -
            (1 / a₂ ^ (μ + ν)) * Real.exp (((m_sr : ℝ) / Ω_sr + (m_sd : ℝ) / Ω_sd) / (ρ * a₂)) *
              Real.upperIncompleteGamma (-((μ + ν : ℕ) : ℝ))
                (((m_sr : ℝ) / Ω_sr + (m_sd : ℝ) / Ω_sd) / (ρ * a₂))) := by
  unfold closedErgodicRateS1MRC; rfl

@[simp] theorem closedErgodicRateS1MRC_apply (N_r N_d m_sr m_sd : ℕ)
    (Ω_sr Ω_sd ρ a₂ : ℝ) :
    closedErgodicRateS1MRC N_r N_d m_sr m_sd Ω_sr Ω_sd ρ a₂ =
      (1 / (2 * Real.log 2)) *
        ∑ μ ∈ Finset.range (m_sr * N_r), ∑ ν ∈ Finset.range (m_sd * N_d),
          (((m_sr : ℝ) ^ μ * (m_sd : ℝ) ^ ν * Real.Gamma ((μ + ν : ℕ) + 1)) /
            (Ω_sr ^ μ * Ω_sd ^ ν * (μ.factorial : ℝ) * (ν.factorial : ℝ) * ρ ^ (μ + ν))) *
          (Real.exp (((m_sr : ℝ) / Ω_sr + (m_sd : ℝ) / Ω_sd) / ρ) *
              Real.upperIncompleteGamma (-((μ + ν : ℕ) : ℝ))
                (((m_sr : ℝ) / Ω_sr + (m_sd : ℝ) / Ω_sd) / ρ) -
            (1 / a₂ ^ (μ + ν)) * Real.exp (((m_sr : ℝ) / Ω_sr + (m_sd : ℝ) / Ω_sd) / (ρ * a₂)) *
              Real.upperIncompleteGamma (-((μ + ν : ℕ) : ℝ))
                (((m_sr : ℝ) / Ω_sr + (m_sd : ℝ) / Ω_sd) / (ρ * a₂))) := by
  unfold closedErgodicRateS1MRC; rfl

/-- Closed-form analytical expression for the ergodic rate $\bar{C}_{s_2,\mathrm{MRC}}$ of
symbol $s_2$ in CRS-NOMA with MRC over Nakagami-$m$ fading channels (Proposition 2, Eq. (20)):
$$\bar{C}_{s_2,\mathrm{MRC}} = \frac{1}{2 \ln 2} \sum_{\mu=0}^{m_{sr} N_r - 1}
  \sum_{\nu=0}^{m_{rd} N_d - 1}
  \frac{m_{sr}^\mu m_{rd}^\nu}{\Omega_{sr}^\mu \Omega_{rd}^\nu a_2^\mu \mu! \nu!}
  \frac{\Gamma(\mu + \nu + 1)}{\rho^{\mu + \nu}}
  \exp\!\left(\frac{\Xi}{\rho}\right) \Gamma\!\left(-\mu - \nu, \frac{\Xi}{\rho}\right),$$
where $\Xi = m_{sr}/(\Omega_{sr} a_2) + m_{rd}/\Omega_{rd}$. -/
noncomputable def closedErgodicRateS2MRC (N_r N_d m_sr m_rd : ℕ)
    (Ω_sr Ω_rd ρ a₂ : ℝ) : ℝ :=
  (1 / (2 * Real.log 2)) *
    ∑ μ ∈ Finset.range (m_sr * N_r), ∑ ν ∈ Finset.range (m_rd * N_d),
      (((m_sr : ℝ) ^ μ * (m_rd : ℝ) ^ ν) /
        (Ω_sr ^ μ * Ω_rd ^ ν * a₂ ^ μ * (μ.factorial : ℝ) * (ν.factorial : ℝ))) *
      (Real.Gamma ((μ + ν : ℕ) + 1) / ρ ^ (μ + ν)) *
      Real.exp (((m_sr : ℝ) / (Ω_sr * a₂) + (m_rd : ℝ) / Ω_rd) / ρ) *
      Real.upperIncompleteGamma (-((μ + ν : ℕ) : ℝ))
        (((m_sr : ℝ) / (Ω_sr * a₂) + (m_rd : ℝ) / Ω_rd) / ρ)

theorem closedErgodicRateS2MRC_def :
    closedErgodicRateS2MRC = fun N_r N_d m_sr m_rd Ω_sr Ω_rd ρ a₂ ↦
      (1 / (2 * Real.log 2)) *
        ∑ μ ∈ Finset.range (m_sr * N_r), ∑ ν ∈ Finset.range (m_rd * N_d),
          (((m_sr : ℝ) ^ μ * (m_rd : ℝ) ^ ν) /
            (Ω_sr ^ μ * Ω_rd ^ ν * a₂ ^ μ * (μ.factorial : ℝ) * (ν.factorial : ℝ))) *
          (Real.Gamma ((μ + ν : ℕ) + 1) / ρ ^ (μ + ν)) *
          Real.exp (((m_sr : ℝ) / (Ω_sr * a₂) + (m_rd : ℝ) / Ω_rd) / ρ) *
          Real.upperIncompleteGamma (-((μ + ν : ℕ) : ℝ))
            (((m_sr : ℝ) / (Ω_sr * a₂) + (m_rd : ℝ) / Ω_rd) / ρ) := by
  unfold closedErgodicRateS2MRC; rfl

@[simp] theorem closedErgodicRateS2MRC_apply (N_r N_d m_sr m_rd : ℕ)
    (Ω_sr Ω_rd ρ a₂ : ℝ) :
    closedErgodicRateS2MRC N_r N_d m_sr m_rd Ω_sr Ω_rd ρ a₂ =
      (1 / (2 * Real.log 2)) *
        ∑ μ ∈ Finset.range (m_sr * N_r), ∑ ν ∈ Finset.range (m_rd * N_d),
          (((m_sr : ℝ) ^ μ * (m_rd : ℝ) ^ ν) /
            (Ω_sr ^ μ * Ω_rd ^ ν * a₂ ^ μ * (μ.factorial : ℝ) * (ν.factorial : ℝ))) *
          (Real.Gamma ((μ + ν : ℕ) + 1) / ρ ^ (μ + ν)) *
          Real.exp (((m_sr : ℝ) / (Ω_sr * a₂) + (m_rd : ℝ) / Ω_rd) / ρ) *
          Real.upperIncompleteGamma (-((μ + ν : ℕ) : ℝ))
            (((m_sr : ℝ) / (Ω_sr * a₂) + (m_rd : ℝ) / Ω_rd) / ρ) := by
  unfold closedErgodicRateS2MRC; rfl

/-- Closed-form analytical expression for the total ergodic rate
$\bar{C}_{\mathrm{MRC}} = \bar{C}_{s_1,\mathrm{MRC}} + \bar{C}_{s_2,\mathrm{MRC}}$
(Eq. (22)). -/
noncomputable def closedErgodicRateMRC (N_r N_d m_sr m_sd m_rd : ℕ)
    (Ω_sr Ω_sd Ω_rd ρ a₂ : ℝ) : ℝ :=
  closedErgodicRateS1MRC N_r N_d m_sr m_sd Ω_sr Ω_sd ρ a₂ +
    closedErgodicRateS2MRC N_r N_d m_sr m_rd Ω_sr Ω_rd ρ a₂

theorem closedErgodicRateMRC_def :
    closedErgodicRateMRC = fun N_r N_d m_sr m_sd m_rd Ω_sr Ω_sd Ω_rd ρ a₂ ↦
      closedErgodicRateS1MRC N_r N_d m_sr m_sd Ω_sr Ω_sd ρ a₂ +
        closedErgodicRateS2MRC N_r N_d m_sr m_rd Ω_sr Ω_rd ρ a₂ := by
  unfold closedErgodicRateMRC; rfl

@[simp] theorem closedErgodicRateMRC_apply (N_r N_d m_sr m_sd m_rd : ℕ)
    (Ω_sr Ω_sd Ω_rd ρ a₂ : ℝ) :
    closedErgodicRateMRC N_r N_d m_sr m_sd m_rd Ω_sr Ω_sd Ω_rd ρ a₂ =
      closedErgodicRateS1MRC N_r N_d m_sr m_sd Ω_sr Ω_sd ρ a₂ +
        closedErgodicRateS2MRC N_r N_d m_sr m_rd Ω_sr Ω_rd ρ a₂ := by
  unfold closedErgodicRateMRC; rfl

private theorem integral_Ioi_one_sub_cdf_mrcMinGain1_div
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {N_r N_d m_sr m_sd : ℕ}
    (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (hm_sr : 1 ≤ m_sr) (hm_sd : 1 ≤ m_sd)
    {Ω_sr Ω_sd c : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_sd : 0 < Ω_sd) (hc : 0 < c)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd : Fin N_d → Ω₀ → ℂ}
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr h_sd) P)
    (hlaw_sr : ∀ i, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_sr i ω‖)
      (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_sd : ∀ j, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_sd j ω‖)
      (TauCeti.Probability.nakagamiMeasure m_sd Ω_sd) P) :
    c * ∫ x in Set.Ioi (0 : ℝ),
        (1 - ProbabilityTheory.cdf (P.map (mrcMinGain1 h_sr h_sd)) x) / (1 + c * x) =
      ∑ μ ∈ Finset.range (m_sr * N_r), ∑ ν ∈ Finset.range (m_sd * N_d),
        (((m_sr : ℝ) ^ μ * (m_sd : ℝ) ^ ν * Real.Gamma ((μ + ν : ℕ) + 1)) /
          (Ω_sr ^ μ * Ω_sd ^ ν * (μ.factorial : ℝ) * (ν.factorial : ℝ) * c ^ (μ + ν))) *
        Real.exp (((m_sr : ℝ) / Ω_sr + (m_sd : ℝ) / Ω_sd) / c) *
        Real.upperIncompleteGamma (-((μ + ν : ℕ) : ℝ))
          (((m_sr : ℝ) / Ω_sr + (m_sd : ℝ) / Ω_sd) / c) := by
  set Φ : ℝ := (m_sr : ℝ) / Ω_sr + (m_sd : ℝ) / Ω_sd
  have hΦ : 0 < Φ := add_pos
    (div_pos (Nat.cast_pos.mpr (by omega)) hΩ_sr)
    (div_pos (Nat.cast_pos.mpr (by omega)) hΩ_sd)
  let coeff : ℕ → ℕ → ℝ := fun μ ν ↦
    ((m_sr : ℝ) ^ μ * (m_sd : ℝ) ^ ν) /
      (Ω_sr ^ μ * Ω_sd ^ ν * (μ.factorial : ℝ) * (ν.factorial : ℝ))
  let term : ℕ → ℕ → ℝ → ℝ := fun μ ν x ↦
    coeff μ ν * (x ^ (μ + ν) * Real.exp (-(Φ * x)) / (1 + c * x))
  have hint_term : ∀ μ ν, IntegrableOn (term μ ν) (Set.Ioi (0 : ℝ)) := fun μ ν ↦
    (Real.integrableOn_pow_mul_exp_neg_div_one_add_mul (μ + ν) hΦ hc).const_mul (coeff μ ν)
  have hcongr :
      ∫ x in Set.Ioi (0 : ℝ),
        (1 - ProbabilityTheory.cdf (P.map (mrcMinGain1 h_sr h_sd)) x) / (1 + c * x) =
      ∫ x in Set.Ioi (0 : ℝ),
        ∑ μ ∈ Finset.range (m_sr * N_r), ∑ ν ∈ Finset.range (m_sd * N_d), term μ ν x := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [one_sub_cdf_mrcMinGain1 hNr hNd hm_sr hm_sd hΩ_sr hΩ_sd hindep hlaw_sr hlaw_sd hx.le]
    simp only [term, coeff, Φ, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    ring
  rw [hcongr,
    setIntegral_finset_sum _ (fun μ _ ↦
      integrableOn_finset_sum (Finset.range (m_sd * N_d)) fun ν _ ↦ hint_term μ ν),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [setIntegral_finset_sum _ (fun ν _ ↦ hint_term μ ν), Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp only [term, MeasureTheory.integral_const_mul,
    Real.integral_Ioi_pow_mul_exp_neg_div_one_add_mul (μ + ν) hΦ hc, coeff]
  rw [pow_succ]
  field_simp [hc.ne', hΩ_sr.ne', hΩ_sd.ne']

/-- **Theorem 2** (Eq. (18)): Under independent Nakagami-$m$ fading on the $S \to R$ and
$S \to D$ multi-antenna links with power allocation $a_1 + a_2 = 1$ ($a_1, a_2 > 0$) and
transmit SNR $\rho > 0$, the ergodic rate $\bar{C}_{s_1,\mathrm{MRC}}$ equals
`closedErgodicRateS1MRC`. -/
theorem ergodicRateS1MRC_eq_closed
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_sd : ℕ}
    (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (hm_sr : 1 ≤ m_sr) (hm_sd : 1 ≤ m_sd)
    {Ω_sr Ω_sd ρ a₁ a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_sd : 0 < Ω_sd)
    (hρ : 0 < ρ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha : a₁ + a₂ = 1)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd : Fin N_d → Ω₀ → ℂ}
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr h_sd) P)
    (hlaw_sr : ∀ i, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_sr i ω‖)
      (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_sd : ∀ j, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_sd j ω‖)
      (TauCeti.Probability.nakagamiMeasure m_sd Ω_sd) P) :
    ergodicRateS1MRC P ρ a₁ a₂ h_sr h_sd =
      closedErgodicRateS1MRC N_r N_d m_sr m_sd Ω_sr Ω_sd ρ a₂ := by
  have hlaw_g_sr := hasLaw_mrcGainSr_gammaMeasure hNr hm_sr hΩ_sr
    (iIndepFun_left_of_sum_elim hindep) hlaw_sr
  have hlaw_g_sd := hasLaw_mrcGainSd_gammaMeasure hNd hm_sd hΩ_sd
    (iIndepFun_right_of_sum_elim hindep) hlaw_sd
  have h_sr_pos : (0 : ℝ) < ((m_sr * N_r : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hr_sr : (0 : ℝ) < (m_sr : ℝ) / Ω_sr := div_pos (Nat.cast_pos.mpr (by omega)) hΩ_sr
  have hint_g_sr : Integrable (mrcGainSr h_sr) P :=
    hlaw_g_sr.integrable (integrable_id_gammaMeasure h_sr_pos hr_sr)
  have hXm : AEMeasurable (mrcMinGain1 h_sr h_sd) P := by
    rw [mrcMinGain1_def]
    exact hlaw_g_sr.aemeasurable.inf hlaw_g_sd.aemeasurable
  have hint_log : ∀ {c : ℝ}, 0 < c →
      Integrable (fun ω ↦ Real.log (1 + c * mrcMinGain1 h_sr h_sd ω)) P := by
    intro c hc
    have haes : AEStronglyMeasurable (fun ω ↦ Real.log (1 + c * mrcMinGain1 h_sr h_sd ω)) P :=
      ((hXm.const_mul c).const_add 1).log.aestronglyMeasurable
    refine (hint_g_sr.const_mul c).mono' haes (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hX0 := mrcMinGain1_nonneg h_sr h_sd ω
    have hX_le : mrcMinGain1 h_sr h_sd ω ≤ mrcGainSr h_sr ω := by
      rw [mrcMinGain1_apply]
      exact min_le_left _ _
    rw [Real.norm_of_nonneg (Real.log_nonneg (by nlinarith))]
    exact (Real.log_le_sub_one_of_pos (by nlinarith)).trans (by nlinarith)
  have hint1 : Integrable (fun ω ↦ Real.log (1 + ρ * mrcMinGain1 h_sr h_sd ω)) P :=
    hint_log hρ
  have hint2 : Integrable (fun ω ↦ Real.log (1 + a₂ * ρ * mrcMinGain1 h_sr h_sd ω)) P := by
    convert hint_log (mul_pos hρ ha₂) using 2 with ω
    ring
  rw [ergodicRateS1MRC_eq_integral_Ioi P hρ ha₁.le ha₂ ha hXm hint1 hint2]
  have h1 := integral_Ioi_one_sub_cdf_mrcMinGain1_div
    hNr hNd hm_sr hm_sd hΩ_sr hΩ_sd hρ hindep hlaw_sr hlaw_sd
  have h2 := integral_Ioi_one_sub_cdf_mrcMinGain1_div
    hNr hNd hm_sr hm_sd hΩ_sr hΩ_sd (mul_pos hρ ha₂) hindep hlaw_sr hlaw_sd
  rw [h1, h2, closedErgodicRateS1MRC_apply]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [mul_pow]
  field_simp [hρ.ne', ha₂.ne', hΩ_sr.ne', hΩ_sd.ne']

/-- **Proposition 2** (Eq. (20)): Under independent Nakagami-$m$ fading on the $S \to R$ and
$R \to D$ multi-antenna links with $a_2 > 0$ and $\rho > 0$, the ergodic rate
$\bar{C}_{s_2,\mathrm{MRC}}$ equals `closedErgodicRateS2MRC`. -/
theorem ergodicRateS2MRC_eq_closed
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_rd : ℕ}
    (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (hm_sr : 1 ≤ m_sr) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_rd ρ a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_rd : 0 < Ω_rd)
    (hρ : 0 < ρ) (ha₂ : 0 < a₂)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_rd : Fin N_d → Ω₀ → ℂ}
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr h_rd) P)
    (hlaw_sr : ∀ i, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_sr i ω‖)
      (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_rd : ∀ k, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_rd k ω‖)
      (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    ergodicRateS2MRC P ρ a₂ h_sr h_rd =
      closedErgodicRateS2MRC N_r N_d m_sr m_rd Ω_sr Ω_rd ρ a₂ := by
  have hlaw_g_sr := hasLaw_mrcGainSr_gammaMeasure hNr hm_sr hΩ_sr
    (iIndepFun_left_of_sum_elim hindep) hlaw_sr
  have hlaw_g_rd := hasLaw_mrcGainRd_gammaMeasure hNd hm_rd hΩ_rd
    (iIndepFun_right_of_sum_elim hindep) hlaw_rd
  have h_rd_pos : (0 : ℝ) < ((m_rd * N_d : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hr_rd : (0 : ℝ) < (m_rd : ℝ) / Ω_rd := div_pos (Nat.cast_pos.mpr (by omega)) hΩ_rd
  have hint_g_rd : Integrable (mrcGainRd h_rd) P :=
    hlaw_g_rd.integrable (integrable_id_gammaMeasure h_rd_pos hr_rd)
  have hYm : AEMeasurable (mrcMinGain2 a₂ h_sr h_rd) P := by
    rw [mrcMinGain2_def]
    exact (hlaw_g_sr.aemeasurable.mul_const a₂).inf hlaw_g_rd.aemeasurable
  have hint : Integrable (fun ω ↦ Real.log (1 + ρ * mrcMinGain2 a₂ h_sr h_rd ω)) P := by
    have haes : AEStronglyMeasurable (fun ω ↦ Real.log (1 + ρ * mrcMinGain2 a₂ h_sr h_rd ω)) P :=
      ((hYm.const_mul ρ).const_add 1).log.aestronglyMeasurable
    refine (hint_g_rd.const_mul ρ).mono' haes (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hY0 := mrcMinGain2_nonneg ha₂.le h_sr h_rd ω
    have hY_le : mrcMinGain2 a₂ h_sr h_rd ω ≤ mrcGainRd h_rd ω := by
      rw [mrcMinGain2_apply]
      exact min_le_right _ _
    rw [Real.norm_of_nonneg (Real.log_nonneg (by nlinarith))]
    exact (Real.log_le_sub_one_of_pos (by nlinarith)).trans (by nlinarith)
  rw [ergodicRateS2MRC_eq_integral_Ioi P hρ ha₂.le hYm hint]
  set Ξ : ℝ := (m_sr : ℝ) / (Ω_sr * a₂) + (m_rd : ℝ) / Ω_rd
  have hΞ : 0 < Ξ := add_pos
    (div_pos (Nat.cast_pos.mpr (by omega)) (mul_pos hΩ_sr ha₂))
    (div_pos (Nat.cast_pos.mpr (by omega)) hΩ_rd)
  let coeff : ℕ → ℕ → ℝ := fun μ ν ↦
    ((m_sr : ℝ) ^ μ * (m_rd : ℝ) ^ ν) /
      (a₂ ^ μ * Ω_sr ^ μ * Ω_rd ^ ν * (μ.factorial : ℝ) * (ν.factorial : ℝ))
  let term : ℕ → ℕ → ℝ → ℝ := fun μ ν x ↦
    coeff μ ν * (x ^ (μ + ν) * Real.exp (-(Ξ * x)) / (1 + ρ * x))
  have hint_term : ∀ μ ν, IntegrableOn (term μ ν) (Set.Ioi (0 : ℝ)) := fun μ ν ↦
    (Real.integrableOn_pow_mul_exp_neg_div_one_add_mul (μ + ν) hΞ hρ).const_mul (coeff μ ν)
  have hcongr :
      ∫ x in Set.Ioi (0 : ℝ),
        (1 - ProbabilityTheory.cdf (P.map (mrcMinGain2 a₂ h_sr h_rd)) x) / (1 + ρ * x) =
      ∫ x in Set.Ioi (0 : ℝ),
        ∑ μ ∈ Finset.range (m_sr * N_r), ∑ ν ∈ Finset.range (m_rd * N_d), term μ ν x := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [one_sub_cdf_mrcMinGain2 hNr hNd hm_sr hm_rd hΩ_sr hΩ_rd ha₂ hindep hlaw_sr hlaw_rd hx.le]
    simp only [term, coeff, Ξ, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    ring
  rw [hcongr,
    setIntegral_finset_sum _ (fun μ _ ↦
      integrableOn_finset_sum (Finset.range (m_rd * N_d)) fun ν _ ↦ hint_term μ ν),
    closedErgodicRateS2MRC_apply]
  have hprod :
      (ρ / (2 * Real.log 2)) *
        ∑ μ ∈ Finset.range (m_sr * N_r),
          ∫ x in Set.Ioi (0 : ℝ), ∑ ν ∈ Finset.range (m_rd * N_d), term μ ν x =
      (1 / (2 * Real.log 2)) *
        ∑ μ ∈ Finset.range (m_sr * N_r),
          ρ * ∫ x in Set.Ioi (0 : ℝ), ∑ ν ∈ Finset.range (m_rd * N_d), term μ ν x := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    ring
  rw [hprod]
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [setIntegral_finset_sum _ (fun ν _ ↦ hint_term μ ν), Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp only [term, MeasureTheory.integral_const_mul,
    Real.integral_Ioi_pow_mul_exp_neg_div_one_add_mul (μ + ν) hΞ hρ, coeff, Ξ]
  rw [pow_succ]
  field_simp [hρ.ne', hΩ_sr.ne', hΩ_rd.ne', ha₂.ne']

/-- Exact closed-form total ergodic rate $\bar{C}_{\mathrm{MRC}}$ of CRS-NOMA with MRC over
Nakagami-$m$ fading channels (Eq. (22)). -/
theorem ergodicRateMRC_eq_closed
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_sd m_rd : ℕ}
    (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (hm_sr : 1 ≤ m_sr) (hm_sd : 1 ≤ m_sd) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_sd Ω_rd ρ a₁ a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_sd : 0 < Ω_sd) (hΩ_rd : 0 < Ω_rd)
    (hρ : 0 < ρ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha : a₁ + a₂ = 1)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P)
    (hlaw_sr : ∀ i, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_sr i ω‖)
      (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_sd : ∀ j, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_sd j ω‖)
      (TauCeti.Probability.nakagamiMeasure m_sd Ω_sd) P)
    (hlaw_rd : ∀ k, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_rd k ω‖)
      (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    ergodicRateMRC P ρ a₁ a₂ h_sr h_sd h_rd =
      closedErgodicRateMRC N_r N_d m_sr m_sd m_rd Ω_sr Ω_sd Ω_rd ρ a₂ := by
  have hind_sr_sd : ProbabilityTheory.iIndepFun (Sum.elim h_sr h_sd) P := by
    let emb : Fin N_r ⊕ Fin N_d → Fin N_r ⊕ (Fin N_d ⊕ Fin N_d) :=
      Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
    have hemb : Function.Injective emb := by
      rintro (i₁ | j₁) (i₂ | j₂) h
      · injection h with h'; exact congrArg Sum.inl h'
      · cases h
      · cases h
      · injection h with h'; injection h' with h''; exact congrArg Sum.inr h''
    refine (hindep.precomp hemb).congr fun idx ↦ Filter.Eventually.of_forall fun ω ↦ ?_
    rcases idx with i | j <;> rfl
  have hind_sr_rd : ProbabilityTheory.iIndepFun (Sum.elim h_sr h_rd) P := by
    let emb : Fin N_r ⊕ Fin N_d → Fin N_r ⊕ (Fin N_d ⊕ Fin N_d) :=
      Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)
    have hemb : Function.Injective emb := by
      rintro (i₁ | k₁) (i₂ | k₂) h
      · injection h with h'; exact congrArg Sum.inl h'
      · cases h
      · cases h
      · injection h with h'; injection h' with h''; exact congrArg Sum.inr h''
    refine (hindep.precomp hemb).congr fun idx ↦ Filter.Eventually.of_forall fun ω ↦ ?_
    rcases idx with i | k <;> rfl
  rw [ergodicRateMRC_apply, closedErgodicRateMRC_apply,
    ergodicRateS1MRC_eq_closed P hNr hNd hm_sr hm_sd hΩ_sr hΩ_sd hρ ha₁ ha₂ ha
      hind_sr_sd hlaw_sr hlaw_sd,
    ergodicRateS2MRC_eq_closed P hNr hNd hm_sr hm_rd hΩ_sr hΩ_rd hρ ha₂
      hind_sr_rd hlaw_sr hlaw_rd]

/-- Rayleigh fading specialization ($m_{sr} = m_{sd} = m_{rd} = 1$) of `closedErgodicRateMRC`
(Section IV-A, reducing Eq. (22) to multi-antenna Rayleigh CRS-NOMA). -/
theorem closedErgodicRateMRC_rayleigh (N_r N_d : ℕ) (Ω_sr Ω_sd Ω_rd ρ a₂ : ℝ) :
    closedErgodicRateMRC N_r N_d 1 1 1 Ω_sr Ω_sd Ω_rd ρ a₂ =
      (1 / (2 * Real.log 2)) *
        (∑ μ ∈ Finset.range N_r, ∑ ν ∈ Finset.range N_d,
          (Real.Gamma ((μ + ν : ℕ) + 1) /
            (Ω_sr ^ μ * Ω_sd ^ ν * (μ.factorial : ℝ) * (ν.factorial : ℝ) * ρ ^ (μ + ν))) *
          (Real.exp ((1 / Ω_sr + 1 / Ω_sd) / ρ) *
              Real.upperIncompleteGamma (-((μ + ν : ℕ) : ℝ)) ((1 / Ω_sr + 1 / Ω_sd) / ρ) -
            (1 / a₂ ^ (μ + ν)) * Real.exp ((1 / Ω_sr + 1 / Ω_sd) / (ρ * a₂)) *
              Real.upperIncompleteGamma (-((μ + ν : ℕ) : ℝ))
                ((1 / Ω_sr + 1 / Ω_sd) / (ρ * a₂)))) +
      (1 / (2 * Real.log 2)) *
        (∑ μ ∈ Finset.range N_r, ∑ ν ∈ Finset.range N_d,
          (Real.Gamma ((μ + ν : ℕ) + 1) /
            (Ω_sr ^ μ * Ω_rd ^ ν * a₂ ^ μ * (μ.factorial : ℝ) * (ν.factorial : ℝ) *
              ρ ^ (μ + ν))) *
          Real.exp ((1 / (Ω_sr * a₂) + 1 / Ω_rd) / ρ) *
          Real.upperIncompleteGamma (-((μ + ν : ℕ) : ℝ))
            ((1 / (Ω_sr * a₂) + 1 / Ω_rd) / ρ)) := by
  simp only [closedErgodicRateMRC_apply, closedErgodicRateS1MRC_apply,
    closedErgodicRateS2MRC_apply, Nat.cast_one, one_pow, one_mul]
  congr 2
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  ring

/-- Single-antenna Rayleigh fading specialization ($m_{sr} = m_{sd} = m_{rd} = 1$ and
$N_r = N_d = 1$) of `closedErgodicRateMRC` (Section IV-A, reducing Eq. (22) to
single-antenna Rayleigh CRS-NOMA). -/
theorem closedErgodicRateMRC_single_antenna_rayleigh (Ω_sr Ω_sd Ω_rd ρ a₂ : ℝ) :
    closedErgodicRateMRC 1 1 1 1 1 Ω_sr Ω_sd Ω_rd ρ a₂ =
      (1 / (2 * Real.log 2)) *
        (Real.exp ((1 / Ω_sr + 1 / Ω_sd) / ρ) *
            Real.upperIncompleteGamma 0 ((1 / Ω_sr + 1 / Ω_sd) / ρ) -
          Real.exp ((1 / Ω_sr + 1 / Ω_sd) / (ρ * a₂)) *
            Real.upperIncompleteGamma 0 ((1 / Ω_sr + 1 / Ω_sd) / (ρ * a₂)) +
          Real.exp ((1 / (Ω_sr * a₂) + 1 / Ω_rd) / ρ) *
            Real.upperIncompleteGamma 0 ((1 / (Ω_sr * a₂) + 1 / Ω_rd) / ρ)) := by
  rw [closedErgodicRateMRC_rayleigh]
  simp only [Finset.range_one, Finset.sum_singleton, add_zero, Nat.cast_zero, zero_add,
    Real.Gamma_one, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, neg_zero]
  ring

/-- Rayleigh fading specialization ($m_{sr} = m_{sd} = m_{rd} = 1$) of `ergodicRateMRC`. -/
theorem ergodicRateMRC_rayleigh
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    {Ω_sr Ω_sd Ω_rd ρ a₁ a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_sd : 0 < Ω_sd) (hΩ_rd : 0 < Ω_rd)
    (hρ : 0 < ρ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha : a₁ + a₂ = 1)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P)
    (hlaw_sr : ∀ i, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_sr i ω‖)
      (TauCeti.Probability.nakagamiMeasure 1 Ω_sr) P)
    (hlaw_sd : ∀ j, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_sd j ω‖)
      (TauCeti.Probability.nakagamiMeasure 1 Ω_sd) P)
    (hlaw_rd : ∀ k, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_rd k ω‖)
      (TauCeti.Probability.nakagamiMeasure 1 Ω_rd) P) :
    ergodicRateMRC P ρ a₁ a₂ h_sr h_sd h_rd =
      (1 / (2 * Real.log 2)) *
        (∑ μ ∈ Finset.range N_r, ∑ ν ∈ Finset.range N_d,
          (Real.Gamma ((μ + ν : ℕ) + 1) /
            (Ω_sr ^ μ * Ω_sd ^ ν * (μ.factorial : ℝ) * (ν.factorial : ℝ) * ρ ^ (μ + ν))) *
          (Real.exp ((1 / Ω_sr + 1 / Ω_sd) / ρ) *
              Real.upperIncompleteGamma (-((μ + ν : ℕ) : ℝ)) ((1 / Ω_sr + 1 / Ω_sd) / ρ) -
            (1 / a₂ ^ (μ + ν)) * Real.exp ((1 / Ω_sr + 1 / Ω_sd) / (ρ * a₂)) *
              Real.upperIncompleteGamma (-((μ + ν : ℕ) : ℝ))
                ((1 / Ω_sr + 1 / Ω_sd) / (ρ * a₂)))) +
      (1 / (2 * Real.log 2)) *
        (∑ μ ∈ Finset.range N_r, ∑ ν ∈ Finset.range N_d,
          (Real.Gamma ((μ + ν : ℕ) + 1) /
            (Ω_sr ^ μ * Ω_rd ^ ν * a₂ ^ μ * (μ.factorial : ℝ) * (ν.factorial : ℝ) *
              ρ ^ (μ + ν))) *
          Real.exp ((1 / (Ω_sr * a₂) + 1 / Ω_rd) / ρ) *
          Real.upperIncompleteGamma (-((μ + ν : ℕ) : ℝ))
            ((1 / (Ω_sr * a₂) + 1 / Ω_rd) / ρ)) := by
  have hlaw_sr' : ∀ i, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_sr i ω‖)
      (TauCeti.Probability.nakagamiMeasure ((1 : ℕ) : ℝ) Ω_sr) P := by
    intro i; rw [Nat.cast_one]; exact hlaw_sr i
  have hlaw_sd' : ∀ j, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_sd j ω‖)
      (TauCeti.Probability.nakagamiMeasure ((1 : ℕ) : ℝ) Ω_sd) P := by
    intro j; rw [Nat.cast_one]; exact hlaw_sd j
  have hlaw_rd' : ∀ k, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_rd k ω‖)
      (TauCeti.Probability.nakagamiMeasure ((1 : ℕ) : ℝ) Ω_rd) P := by
    intro k; rw [Nat.cast_one]; exact hlaw_rd k
  rw [ergodicRateMRC_eq_closed P hNr hNd le_rfl le_rfl le_rfl hΩ_sr hΩ_sd hΩ_rd
    hρ ha₁ ha₂ ha hindep hlaw_sr' hlaw_sd' hlaw_rd', closedErgodicRateMRC_rayleigh]

/-- Single-antenna Rayleigh fading specialization ($m_{sr} = m_{sd} = m_{rd} = 1$,
$N_r = N_d = 1$) of `ergodicRateMRC`. -/
theorem ergodicRateMRC_single_antenna_rayleigh
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {Ω_sr Ω_sd Ω_rd ρ a₁ a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_sd : 0 < Ω_sd) (hΩ_rd : 0 < Ω_rd)
    (hρ : 0 < ρ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha : a₁ + a₂ = 1)
    {h_sr : Fin 1 → Ω₀ → ℂ} {h_sd h_rd : Fin 1 → Ω₀ → ℂ}
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P)
    (hlaw_sr : ∀ i, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_sr i ω‖)
      (TauCeti.Probability.nakagamiMeasure 1 Ω_sr) P)
    (hlaw_sd : ∀ j, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_sd j ω‖)
      (TauCeti.Probability.nakagamiMeasure 1 Ω_sd) P)
    (hlaw_rd : ∀ k, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_rd k ω‖)
      (TauCeti.Probability.nakagamiMeasure 1 Ω_rd) P) :
    ergodicRateMRC P ρ a₁ a₂ h_sr h_sd h_rd =
      (1 / (2 * Real.log 2)) *
        (Real.exp ((1 / Ω_sr + 1 / Ω_sd) / ρ) *
            Real.upperIncompleteGamma 0 ((1 / Ω_sr + 1 / Ω_sd) / ρ) -
          Real.exp ((1 / Ω_sr + 1 / Ω_sd) / (ρ * a₂)) *
            Real.upperIncompleteGamma 0 ((1 / Ω_sr + 1 / Ω_sd) / (ρ * a₂)) +
          Real.exp ((1 / (Ω_sr * a₂) + 1 / Ω_rd) / ρ) *
            Real.upperIncompleteGamma 0 ((1 / (Ω_sr * a₂) + 1 / Ω_rd) / ρ)) := by
  have hlaw_sr' : ∀ i, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_sr i ω‖)
      (TauCeti.Probability.nakagamiMeasure ((1 : ℕ) : ℝ) Ω_sr) P := by
    intro i; rw [Nat.cast_one]; exact hlaw_sr i
  have hlaw_sd' : ∀ j, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_sd j ω‖)
      (TauCeti.Probability.nakagamiMeasure ((1 : ℕ) : ℝ) Ω_sd) P := by
    intro j; rw [Nat.cast_one]; exact hlaw_sd j
  have hlaw_rd' : ∀ k, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_rd k ω‖)
      (TauCeti.Probability.nakagamiMeasure ((1 : ℕ) : ℝ) Ω_rd) P := by
    intro k; rw [Nat.cast_one]; exact hlaw_rd k
  rw [ergodicRateMRC_eq_closed P le_rfl le_rfl le_rfl le_rfl le_rfl hΩ_sr hΩ_sd hΩ_rd
    hρ ha₁ ha₂ ha hindep hlaw_sr' hlaw_sd' hlaw_rd',
    closedErgodicRateMRC_single_antenna_rayleigh]

/-! ### Closed-Form MRC Outage Probability (Section IV-C, Eq. (28)) -/

/-- Closed-form analytical expression for the outage probability $P_{\mathrm{MRC}}$ of CRS-NOMA
with MRC over Nakagami-$m$ fading channels (Section IV-C, Eq. (28)):
$$P_{\mathrm{MRC}} = 1 -
  \left\{ 1 - \frac{\gamma(m_{sd} N_d, \frac{m_{sd}}{\Omega_{sd}} \Delta_1)}
    {\Gamma(m_{sd} N_d)} \right\}
  \left\{ 1 - \frac{\gamma(m_{sr} N_r, \frac{m_{sr}}{\Omega_{sr}} \Delta_2)}
    {\Gamma(m_{sr} N_r)} \right\}
  \left\{ 1 - \frac{\gamma(m_{rd} N_d, \frac{m_{rd}}{\Omega_{rd}} \Delta_3)}
    {\Gamma(m_{rd} N_d)} \right\}.$$ -/
noncomputable def closedOutageProbMRC (N_r N_d m_sr m_sd m_rd : ℕ)
    (Ω_sr Ω_sd Ω_rd ρ R a₁ a₂ : ℝ) : ℝ :=
  1 -
    (1 - TauCeti.regularizedGamma ((m_sd * N_d : ℕ) : ℝ)
      (((m_sd : ℝ) / Ω_sd) * delta1 ρ R a₁ a₂)) *
    (1 - TauCeti.regularizedGamma ((m_sr * N_r : ℕ) : ℝ)
      (((m_sr : ℝ) / Ω_sr) * delta2 ρ R a₁ a₂)) *
    (1 - TauCeti.regularizedGamma ((m_rd * N_d : ℕ) : ℝ)
      (((m_rd : ℝ) / Ω_rd) * delta3 ρ R))

theorem closedOutageProbMRC_def :
    closedOutageProbMRC = fun N_r N_d m_sr m_sd m_rd Ω_sr Ω_sd Ω_rd ρ R a₁ a₂ ↦
      1 -
        (1 - TauCeti.regularizedGamma ((m_sd * N_d : ℕ) : ℝ)
          (((m_sd : ℝ) / Ω_sd) * delta1 ρ R a₁ a₂)) *
        (1 - TauCeti.regularizedGamma ((m_sr * N_r : ℕ) : ℝ)
          (((m_sr : ℝ) / Ω_sr) * delta2 ρ R a₁ a₂)) *
        (1 - TauCeti.regularizedGamma ((m_rd * N_d : ℕ) : ℝ)
          (((m_rd : ℝ) / Ω_rd) * delta3 ρ R)) := by
  unfold closedOutageProbMRC; rfl

@[simp] theorem closedOutageProbMRC_apply (N_r N_d m_sr m_sd m_rd : ℕ)
    (Ω_sr Ω_sd Ω_rd ρ R a₁ a₂ : ℝ) :
    closedOutageProbMRC N_r N_d m_sr m_sd m_rd Ω_sr Ω_sd Ω_rd ρ R a₁ a₂ =
      1 -
        (1 - TauCeti.regularizedGamma ((m_sd * N_d : ℕ) : ℝ)
          (((m_sd : ℝ) / Ω_sd) * delta1 ρ R a₁ a₂)) *
        (1 - TauCeti.regularizedGamma ((m_sr * N_r : ℕ) : ℝ)
          (((m_sr : ℝ) / Ω_sr) * delta2 ρ R a₁ a₂)) *
        (1 - TauCeti.regularizedGamma ((m_rd * N_d : ℕ) : ℝ)
          (((m_rd : ℝ) / Ω_rd) * delta3 ρ R)) := by
  unfold closedOutageProbMRC; rfl

/-- Explicit lower-incomplete-Gamma quotient form of `closedOutageProbMRC` (Eq. (28)). -/
theorem closedOutageProbMRC_eq_div (N_r N_d m_sr m_sd m_rd : ℕ)
    (Ω_sr Ω_sd Ω_rd ρ R a₁ a₂ : ℝ) :
    closedOutageProbMRC N_r N_d m_sr m_sd m_rd Ω_sr Ω_sd Ω_rd ρ R a₁ a₂ =
      1 -
        (1 - TauCeti.lowerIncompleteGamma ((m_sd * N_d : ℕ) : ℝ)
            (((m_sd : ℝ) / Ω_sd) * delta1 ρ R a₁ a₂) /
          Real.Gamma ((m_sd * N_d : ℕ) : ℝ)) *
        (1 - TauCeti.lowerIncompleteGamma ((m_sr * N_r : ℕ) : ℝ)
            (((m_sr : ℝ) / Ω_sr) * delta2 ρ R a₁ a₂) /
          Real.Gamma ((m_sr * N_r : ℕ) : ℝ)) *
        (1 - TauCeti.lowerIncompleteGamma ((m_rd * N_d : ℕ) : ℝ)
            (((m_rd : ℝ) / Ω_rd) * delta3 ρ R) /
          Real.Gamma ((m_rd * N_d : ℕ) : ℝ)) := by
  simp only [closedOutageProbMRC_apply, TauCeti.regularizedGamma_eq_div]

/-- Exact closed-form outage probability $P_{\mathrm{MRC}}$ of CRS-NOMA with MRC over
Nakagami-$m$ fading channels when $a_2 \theta < a_1$ (Section IV-C, Eq. (28)). -/
theorem outageProbMRC_eq_closed
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_sd m_rd : ℕ}
    (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (hm_sr : 1 ≤ m_sr) (hm_sd : 1 ≤ m_sd) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_sd Ω_rd ρ R a₁ a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_sd : 0 < Ω_sd) (hΩ_rd : 0 < Ω_rd)
    (hρ : 0 < ρ) (ha₂ : 0 < a₂) (ha : a₂ * outageThreshold R < a₁)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_sr_meas : ∀ i, Measurable (h_sr i))
    (hm_sd_meas : ∀ j, Measurable (h_sd j))
    (hm_rd_meas : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P)
    (hlaw_sr : ∀ i, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_sr i ω‖)
      (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_sd : ∀ j, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_sd j ω‖)
      (TauCeti.Probability.nakagamiMeasure m_sd Ω_sd) P)
    (hlaw_rd : ∀ k, ProbabilityTheory.HasLaw (fun ω ↦ ‖h_rd k ω‖)
      (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    outageProbMRC P ρ R a₁ a₂ h_sr h_sd h_rd =
      closedOutageProbMRC N_r N_d m_sr m_sd m_rd Ω_sr Ω_sd Ω_rd ρ R a₁ a₂ := by
  have hind_sr := iIndepFun_left_of_sum_elim hindep
  have hind_sd := iIndepFun_left_of_sum_elim (iIndepFun_right_of_sum_elim hindep)
  have hind_rd := iIndepFun_right_of_sum_elim (iIndepFun_right_of_sum_elim hindep)
  have hcont_sd : ContinuousAt
      (ProbabilityTheory.cdf (P.map (mrcGainSd h_sd))) (delta1 ρ R a₁ a₂) := by
    have hcont := continuous_cdf_mrcGain hNd hm_sd hΩ_sd hind_sd hlaw_sd
    simpa only [mrcGainSd_def] using hcont.continuousAt
  have hcont_sr : ContinuousAt
      (ProbabilityTheory.cdf (P.map (mrcGainSr h_sr))) (delta2 ρ R a₁ a₂) := by
    have hcont := continuous_cdf_mrcGain hNr hm_sr hΩ_sr hind_sr hlaw_sr
    simpa only [mrcGainSr_def] using hcont.continuousAt
  have hcont_rd : ContinuousAt
      (ProbabilityTheory.cdf (P.map (mrcGainRd h_rd))) (delta3 ρ R) := by
    have hcont := continuous_cdf_mrcGain hNd hm_rd hΩ_rd hind_rd hlaw_rd
    simpa only [mrcGainRd_def] using hcont.continuousAt
  rw [outageProbMRC_eq_prod_one_sub_cdf P hρ ha₂ ha
      hm_sr_meas hm_sd_meas hm_rd_meas hindep hcont_sd hcont_sr hcont_rd,
    mrcGainSd_def, mrcGainSr_def, mrcGainRd_def,
    cdf_mrcGain_eq_regularizedGamma hNd hm_sd hΩ_sd hind_sd hlaw_sd (delta1 ρ R a₁ a₂),
    cdf_mrcGain_eq_regularizedGamma hNr hm_sr hΩ_sr hind_sr hlaw_sr (delta2 ρ R a₁ a₂),
    cdf_mrcGain_eq_regularizedGamma hNd hm_rd hΩ_rd hind_rd hlaw_rd (delta3 ρ R),
    closedOutageProbMRC_apply]

end Papers.arxiv_2011_11692

end
