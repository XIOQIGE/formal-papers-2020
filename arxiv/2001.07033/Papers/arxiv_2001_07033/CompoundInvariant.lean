module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Linglong Yuan, "Kingman's model with random mutation probabilities: convergence and
condensation I", arXiv:2001.07033 (2020-01-20), https://arxiv.org/abs/2001.07033. Original
paper copyright (c) 2020 Linglong Yuan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2001_07033.RandomWeakConvergence

/-!
# Compoundness of Invariant Measures
(`Lemma 6`, `Theorem 4`)

This module formalizes Section 3.3 (`Definition` of invariant measure and `Theorem 4`)
and Section 4.8 (`Lemma 6` and the proof of `Theorem 4`) of Linglong Yuan,
*Kingman's model with random mutation probabilities: convergence and condensation I*
(`arXiv:2001.07033`):

- `Lemma 6` (`identDistrib_quenchedLimit_of_supSupport_ae_eq`): any invariant measure `\nu`
  whose essential supremum `S_\nu` equals a deterministic constant `h \ge S_Q` almost surely
  satisfies `\nu \stackrel{d}{=} \mathcal{I}_{0, h}`.
- `Theorem 4` (`compoundness_invariantMeasure`): for any invariant measure `\nu` under
  `\mathcal{L} \neq \delta_0`, `\mathcal{L}(\{1\}) = 0`, `Q \neq \delta_0`, the regular
  conditional distribution `\kappa = \mathrm{condDistrib}(\nu \mid S_\nu)` exists as a Markov
  kernel and for `\mathbb{P}_{S_\nu}`-almost every `h`:
  (a) `h \in [S_Q, 1]`;
  (b) `\kappa(h)` is an invariant measure for `(\mathcal{L}, Q)`;
  (c) `\kappa(h)` equals the law of `\mathcal{I}_{0, h}`;
  (d) `\kappa(h)(\{u : S_u = h\}) = 1`.

## Main declarations

- `Papers.arxiv_2001_07033.condDistribFitnessLaw`: regular conditional distribution kernel
  `\mathrm{condDistrib}(\nu \mid S)`.
- `Papers.arxiv_2001_07033.identDistrib_quenchedLimit_of_supSupport_ae_eq`: `Lemma 6`.
- `Papers.arxiv_2001_07033.compoundness_invariantMeasure`: `Theorem 4`.

## Source correspondence

- Section 3.3 & Section 4.8 (`Lemma 6`, `Theorem 4`):
  `condDistribFitnessLaw`, `identDistrib_quenchedLimit_of_supSupport_ae_eq`,
  `compoundness_invariantMeasure`.

## Implementation notes

`Lemma 5` claiming weak continuity of `supSupport` is refuted in `Errata`; Borel measurability
`measurable_supSupport` from `Basic` suffices for `Theorem 4`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology unitInterval
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2001_07033

/-! ### `Theorem 4`: Compoundness of Invariant Measures (`Section 3.3` & `Section 4.8`) -/

/-- Regular conditional distribution of a random probability measure `ν` given a `Fitness`-valued
random variable `S`, using `diracLaw 0` as the canonical default point of `FitnessLaw`. -/
abbrev condDistribFitnessLaw {Ω : Type*} [MeasurableSpace Ω]
    (ν : Ω → FitnessLaw) (S : Ω → Fitness) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Kernel Fitness FitnessLaw :=
  let _ : Nonempty FitnessLaw := ⟨diracLaw 0⟩
  ProbabilityTheory.condDistrib ν S μ

private lemma measure_prod_ext_rect {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {m₁ m₂ : Measure (α × β)} [IsFiniteMeasure m₁] [IsFiniteMeasure m₂]
    (hrect : ∀ {s : Set α} {t : Set β}, MeasurableSet s → MeasurableSet t →
      m₁ (s ×ˢ t) = m₂ (s ×ˢ t)) :
    m₁ = m₂ := by
  ext u hu
  refine MeasurableSpace.induction_on_inter (C := fun v _ ↦ m₁ v = m₂ v)
    generateFrom_prod.symm isPiSystem_prod (measure_empty.trans measure_empty.symm)
    ?_ ?_ ?_ u hu
  · rintro _ ⟨s, hs, t, ht, rfl⟩
    exact hrect hs ht
  · intro v hv ih
    rw [measure_compl hv (measure_ne_top m₁ _), measure_compl hv (measure_ne_top m₂ _), ih]
    have huniv : m₁ Set.univ = m₂ Set.univ := by
      simpa using hrect MeasurableSet.univ MeasurableSet.univ
    rw [huniv]
  · intro f hdisj hf ih
    rw [measure_iUnion hdisj hf, measure_iUnion hdisj hf]
    congr 1; funext i; exact ih i

private lemma compProd_apply_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure α) [IsFiniteMeasure ρ] (κ : Kernel α β) [IsFiniteKernel κ]
    {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (ρ ⊗ₘ κ) (s ×ˢ t) = ∫⁻ a in s, κ a t ∂ρ := by
  rw [Measure.compProd_apply (hs.prod ht), ← lintegral_indicator hs]
  congr 1; ext a; by_cases ha : a ∈ s
  · simp [Set.indicator_of_mem ha, Set.mk_preimage_prod_right ha]
  · simp [Set.indicator_of_notMem ha, Set.mk_preimage_prod_right_eq_empty ha]

private lemma indepFun_prod_fst_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ : Measure α) [IsProbabilityMeasure μ₁] (μ₂ : Measure β) [IsProbabilityMeasure μ₂] :
    IndepFun (Prod.fst : α × β → α) Prod.snd (μ₁.prod μ₂) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have h1 : (Prod.fst ⁻¹' s : Set (α × β)) = s ×ˢ Set.univ := by ext p; simp
  have h2 : (Prod.snd ⁻¹' t : Set (α × β)) = Set.univ ×ˢ t := by ext p; simp
  have hi : (Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t : Set (α × β)) = s ×ˢ t := rfl
  rw [hi, h1, h2, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, mul_one, one_mul]

private lemma condDistrib_invariantMeasure_ae_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ℒ Q : FitnessLaw} {ν : Ω → FitnessLaw}
    (hℒ0 : ℒ ≠ diracLaw 0) (hℒ1 : (ℒ : Measure Fitness) {1} = 0)
    (hinv : IsInvariantMeasure μ ℒ Q ν) :
    ∀ᵐ h ∂(μ.map (fun ω ↦ supSupport (ν ω))), h ∈ Set.Icc (supSupport Q) 1 := by
  have hS_meas : Measurable (fun ω ↦ supSupport (ν ω)) := measurable_supSupport.comp hinv.1
  rw [ae_map_iff (p := fun h ↦ h ∈ Set.Icc (supSupport Q) 1)
    hS_meas.aemeasurable measurableSet_Icc]
  filter_upwards [supSupport_invariantMeasure_ge hℒ0 hℒ1 hinv] with ω hω
  exact ⟨hω, unitInterval.le_one _⟩

private lemma condDistrib_invariantMeasure_ae_supSupport_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Ω → FitnessLaw}
    (hν_meas : Measurable ν) :
    let S : Ω → Fitness := fun ω ↦ supSupport (ν ω)
    let κ : Kernel Fitness FitnessLaw := condDistribFitnessLaw ν S μ
    ∀ᵐ h ∂(μ.map S), (κ h) {u : FitnessLaw | supSupport u = h} = 1 := by
  let _ : Nonempty FitnessLaw := ⟨diracLaw 0⟩
  intro S κ
  have hS_meas : Measurable S := by dsimp only [S]; exact measurable_supSupport.comp hν_meas
  let D : Set (Fitness × FitnessLaw) := {p | supSupport p.2 = p.1}
  have hD_meas : MeasurableSet D :=
    measurableSet_eq_fun (measurable_supSupport.comp measurable_snd) measurable_fst
  have hcomp : (μ.map S) ⊗ₘ κ = μ.map (fun ω ↦ (S ω, ν ω)) :=
    compProd_map_condDistrib (μ := μ) hS_meas.aemeasurable hν_meas.aemeasurable
  have hnull_D : ((μ.map S) ⊗ₘ κ) Dᶜ = 0 := by
    rw [hcomp, Measure.map_apply (hS_meas.prodMk hν_meas) hD_meas.compl]
    have hempty : (fun ω ↦ (S ω, ν ω)) ⁻¹' Dᶜ = ∅ := by
      ext ω; simp [D, S]
    rw [hempty, measure_empty]
  rw [Measure.compProd_apply hD_meas.compl] at hnull_D
  rw [lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hD_meas.compl)] at hnull_D
  filter_upwards [hnull_D] with h hh
  have hset_compl : {u : FitnessLaw | supSupport u = h}ᶜ = Prod.mk h ⁻¹' Dᶜ := by
    ext u; simp [D]
  have hsum := measure_add_measure_compl
    (s := {u : FitnessLaw | supSupport u = h})
    (measurableSet_eq_fun measurable_supSupport measurable_const) (μ := κ h)
  rw [hset_compl, hh, Pi.zero_apply, add_zero, measure_univ] at hsum
  exact hsum

private lemma condDistrib_invariantMeasure_ae_isInvariantMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℒ Q : FitnessLaw} {ν : Ω → FitnessLaw}
    (hℒ0 : ℒ ≠ diracLaw 0) (hℒ1 : (ℒ : Measure Fitness) {1} = 0)
    (hinv : IsInvariantMeasure μ ℒ Q ν) :
    let S : Ω → Fitness := fun ω ↦ supSupport (ν ω)
    let κ : Kernel Fitness FitnessLaw := condDistribFitnessLaw ν S μ
    ∀ᵐ h ∂(μ.map S), IsInvariantMeasure.{0, 0} (κ h) ℒ Q id := by
  let _ : Nonempty FitnessLaw := ⟨diracLaw 0⟩
  intro S κ
  rcases hinv with ⟨hν_meas, Ω', mΩ', μ', hμ'_prob, β', ν', hβ'_meas, hν'_meas,
    hβ'_law, hν'_law, hindep, hid⟩
  have hS_meas : Measurable S := by dsimp only [S]; exact measurable_supSupport.comp hν_meas
  let S' : Ω' → Fitness := fun ω' ↦ supSupport (ν' ω')
  have hS'_meas : Measurable S' := measurable_supSupport.comp hν'_meas
  have hcomp_κ : (μ.map S) ⊗ₘ κ = μ.map (fun ω ↦ (S ω, ν ω)) := by
    dsimp only [κ, condDistribFitnessLaw]
    exact compProd_map_condDistrib (μ := μ) hS_meas.aemeasurable hν_meas.aemeasurable
  have hjoint' : μ'.map (fun ω' ↦ (S' ω', ν' ω')) = (μ.map S) ⊗ₘ κ := by
    let g : FitnessLaw → Fitness × FitnessLaw := fun u ↦ (supSupport u, u)
    have hg_meas : Measurable g := measurable_supSupport.prodMk measurable_id
    have h1 : (fun ω' ↦ (S' ω', ν' ω')) = g ∘ ν' := rfl
    have h2 : (fun ω ↦ (S ω, ν ω)) = g ∘ ν := rfl
    rw [h1, ← Measure.map_map hg_meas hν'_meas, hν'_law,
      Measure.map_map hg_meas hν_meas, ← h2, ← hcomp_κ]
  let T : Fitness × FitnessLaw → FitnessLaw := fun p ↦ kingmanStep p.1 Q p.2
  have hT_meas : Measurable T :=
    measurable_kingmanStep.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hae_sup_T : ∀ᵐ ω' ∂μ', supSupport (T (β' ω', ν' ω')) = S' ω' := by
    have hge_Q : ∀ᵐ ω' ∂μ', supSupport Q ≤ S' ω' := by
      have hge := supSupport_invariantMeasure_ge hℒ0 hℒ1
        ⟨hν_meas, Ω', mΩ', μ', hμ'_prob, β', ν', hβ'_meas, hν'_meas,
          hβ'_law, hν'_law, hindep, hid⟩
      have hE_meas : MeasurableSet {u : FitnessLaw | supSupport Q ≤ supSupport u} :=
        measurableSet_le measurable_const measurable_supSupport
      rw [ae_iff] at hge ⊢
      have hset1 : {ω' | ¬ supSupport Q ≤ S' ω'} =
          ν' ⁻¹' {u : FitnessLaw | supSupport Q ≤ supSupport u}ᶜ := rfl
      have hset2 : {ω | ¬ supSupport Q ≤ supSupport (ν ω)} =
          ν ⁻¹' {u : FitnessLaw | supSupport Q ≤ supSupport u}ᶜ := rfl
      rw [hset1, ← Measure.map_apply hν'_meas hE_meas.compl, hν'_law,
        Measure.map_apply hν_meas hE_meas.compl, ← hset2]
      exact hge
    have hβ'_lt : ∀ᵐ ω' ∂μ', β' ω' < 1 := by
      rw [ae_iff]
      have heq : {ω' | ¬ β' ω' < 1} = β' ⁻¹' {1} := by
        ext ω'; simp only [Set.mem_ofPred_eq, not_lt, Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h ↦ le_antisymm (unitInterval.le_one _) h, fun h ↦ h ▸ le_rfl⟩
      rw [heq, ← Measure.map_apply hβ'_meas (measurableSet_singleton 1), hβ'_law, hℒ1]
    filter_upwards [hge_Q, hβ'_lt] with ω' hQ_le hlt1
    dsimp only [T, S']
    rw [supSupport_kingmanStep _ _ _ hlt1]
    split_ifs
    · rfl
    · exact max_eq_left hQ_le
  have hjoint_T : μ'.map (fun ω' ↦ (S' ω', T (β' ω', ν' ω'))) = (μ.map S) ⊗ₘ κ := by
    have hae_pair :
        (fun ω' ↦ (S' ω', T (β' ω', ν' ω'))) =ᵐ[μ']
          fun ω' ↦ (supSupport (T (β' ω', ν' ω')), T (β' ω', ν' ω')) := by
      filter_upwards [hae_sup_T] with ω' hω'
      exact Prod.ext hω'.symm rfl
    have hid_pair :
        IdentDistrib (fun ω' ↦ (supSupport (T (β' ω', ν' ω')), T (β' ω', ν' ω')))
          (fun ω' ↦ (S' ω', ν' ω')) μ' μ' :=
      hid.symm.comp (measurable_supSupport.prodMk measurable_id)
    rw [Measure.map_congr hae_pair, hid_pair.map_eq, hjoint']
  let η : Kernel Fitness (Fitness × FitnessLaw) :=
    Kernel.const Fitness (ℒ : Measure Fitness) ×ₖ κ
  have hcomp_η : (μ.map S) ⊗ₘ η = μ'.map (fun ω' ↦ (S' ω', (β' ω', ν' ω'))) := by
    refine measure_prod_ext_rect fun {s t} hs ht ↦ ?_
    let m₁ : Measure (Fitness × FitnessLaw) :=
      (((μ.map S) ⊗ₘ η).restrict (s ×ˢ Set.univ)).snd
    let m₂ : Measure (Fitness × FitnessLaw) :=
      ((μ'.map (fun ω' ↦ (S' ω', (β' ω', ν' ω')))).restrict (s ×ˢ Set.univ)).snd
    have hm₁_apply : ∀ u : Set (Fitness × FitnessLaw), MeasurableSet u →
        m₁ u = ((μ.map S) ⊗ₘ η) (s ×ˢ u) := fun u hu ↦ by
      dsimp only [m₁]
      rw [Measure.snd_apply hu, Measure.restrict_apply (measurable_snd hu)]
      congr 1; ext p; simp [and_comm]
    have hm₂_apply : ∀ u : Set (Fitness × FitnessLaw), MeasurableSet u →
        m₂ u = (μ'.map (fun ω' ↦ (S' ω', (β' ω', ν' ω')))) (s ×ˢ u) := fun u hu ↦ by
      dsimp only [m₂]
      rw [Measure.snd_apply hu, Measure.restrict_apply (measurable_snd hu)]
      congr 1; ext p; simp [and_comm]
    rw [← hm₁_apply t ht, ← hm₂_apply t ht]
    congr 1
    refine measure_prod_ext_rect fun {bSet cSet} hbSet hcSet ↦ ?_
    rw [hm₁_apply (bSet ×ˢ cSet) (hbSet.prod hcSet),
      hm₂_apply (bSet ×ˢ cSet) (hbSet.prod hcSet),
      compProd_apply_prod (μ.map S) η hs (hbSet.prod hcSet)]
    have hsec : (fun h : Fitness ↦ η h (bSet ×ˢ cSet)) =
        fun h : Fitness ↦ (ℒ : Measure Fitness) bSet * κ h cSet := by
      ext h; rw [Kernel.prod_apply, Kernel.const_apply, Measure.prod_prod]
    rw [hsec, lintegral_const_mul _ (Kernel.measurable_coe κ hcSet),
      ← compProd_apply_prod (μ.map S) κ hs hcSet, ← hjoint',
      Measure.map_apply (hS'_meas.prodMk hν'_meas) (hs.prod hcSet),
      ← hβ'_law, Measure.map_apply hβ'_meas hbSet,
      Measure.map_apply (hS'_meas.prodMk (hβ'_meas.prodMk hν'_meas)) (hs.prod (hbSet.prod hcSet))]
    have hind_pair : IndepFun β' (fun ω' ↦ (S' ω', ν' ω')) μ' :=
      hindep.comp measurable_id (measurable_supSupport.prodMk measurable_id)
    have hpre_eq :
        (fun ω' ↦ (S' ω', (β' ω', ν' ω'))) ⁻¹' (s ×ˢ (bSet ×ˢ cSet)) =
          β' ⁻¹' bSet ∩ (fun ω' ↦ (S' ω', ν' ω')) ⁻¹' (s ×ˢ cSet) := by
      ext ω'; simp [and_left_comm]
    rw [hpre_eq, hind_pair.measure_inter_preimage_eq_mul bSet (s ×ˢ cSet) hbSet (hs.prod hcSet)]
  have hcomp_T : μ.map (fun ω ↦ (S ω, ν ω)) = (μ.map S) ⊗ₘ (η.map T) := by
    rw [Measure.compProd_map hT_meas, hcomp_η,
      Measure.map_map (measurable_id.prodMap hT_meas)
        (hS'_meas.prodMk (hβ'_meas.prodMk hν'_meas))]
    exact (hjoint_T.trans hcomp_κ).symm
  have hae_kernel := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    hS_meas hν_meas hcomp_T
  filter_upwards [hae_kernel] with h hh
  refine isInvariantMeasure_of_step.{0, 0} (μ := κ h) (ℒ := ℒ) (Q := Q) (ν := id) measurable_id
    (Fitness × FitnessLaw) ((ℒ : Measure Fitness).prod (κ h)) inferInstance
    measurable_fst measurable_snd
    (by simp) (by simp) (indepFun_prod_fst_snd _ _)
    ⟨measurable_snd.aemeasurable, hT_meas.aemeasurable, ?_⟩
  simp only [Measure.map_snd_prod, measure_univ, one_smul]
  conv_lhs => rw [hh, Kernel.map_apply _ hT_meas, Kernel.prod_apply, Kernel.const_apply]

/-- `Lemma 6` (`Section 4.8`): any invariant measure `\nu` whose essential supremum
`S_\nu` equals a deterministic constant `h \ge S_Q` almost surely satisfies
`\nu \stackrel{d}{=} \mathcal{I}_{0, h}`. -/
theorem identDistrib_quenchedLimit_of_supSupport_ae_eq.{u_1, u_2, u_3}
    {Ω : Type u_1} {Ω₀ : Type u_2} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {β : ℕ → Ω → Fitness} {ℒ Q : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (hβ_lt : ∀ n ω, β n ω < 1)
    {h : Fitness} (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h)
    {ν : Ω₀ → FitnessLaw} (hinv : IsInvariantMeasure.{u_2, u_3} μ₀ ℒ Q ν)
    (hν_supp : ∀ᵐ ω₀ ∂μ₀, supSupport (ν ω₀) = h) :
    IdentDistrib ν (randomQuenchedLimit β Q h 0) μ₀ μ := by
  let Ωp := Ω₀ × Ω
  let μp : Measure Ωp := μ₀.prod μ
  let βp : ℕ → Ωp → Fitness := fun k p ↦ β k p.2
  let P₀p : Ωp → FitnessLaw := fun p ↦ ν p.1
  have hβp_meas : ∀ n, Measurable (βp n) := fun n ↦ (hβ_meas n).comp measurable_snd
  have hP₀p_meas : Measurable P₀p := hinv.1.comp measurable_fst
  have hβp_law : ∀ n, μp.map (βp n) = (ℒ : Measure Fitness) := fun n ↦ by
    change (μ₀.prod μ).map (β n ∘ Prod.snd) = _
    rw [← Measure.map_map (hβ_meas n) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, hβ_law n]
  have hβp_indep : iIndepFun βp μp := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S s hs
    have hinter : (⋂ i ∈ S, βp i ⁻¹' s i : Set Ωp) =
        Set.univ ×ˢ (⋂ i ∈ S, β i ⁻¹' s i) := by
      ext ⟨ω₀, ω⟩
      exact ⟨fun h ↦ ⟨Set.mem_univ _, Set.mem_iInter.mpr fun i ↦
          Set.mem_iInter.mpr fun hi ↦ Set.mem_iInter.mp (Set.mem_iInter.mp h i) hi⟩,
        fun h ↦ Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr fun hi ↦
          Set.mem_iInter.mp (Set.mem_iInter.mp h.2 i) hi⟩
    have hi_fun := hβ_indep.measure_inter_preimage_eq_mul S (sets := s) hs
    rw [hinter, Measure.prod_prod, measure_univ, one_mul, hi_fun]
    congr 1; funext i
    have hpre : βp i ⁻¹' s i = Set.univ ×ˢ (β i ⁻¹' s i) := by
      ext ⟨ω₀, ω⟩
      exact ⟨fun h ↦ ⟨Set.mem_univ _, h⟩, fun h ↦ h.2⟩
    rw [hpre, Measure.prod_prod, measure_univ, one_mul]
  have hP₀p_indep : IndepFun P₀p (fun p (k : ℕ) ↦ βp (k + 1) p) μp :=
    (indepFun_prod_fst_snd μ₀ μ).comp hinv.1
      (Measurable.of_eval fun k ↦ hβ_meas (k + 1))
  have hP₀p_law : μp.map P₀p = μ₀.map ν := by
    change (μ₀.prod μ).map (ν ∘ Prod.fst) = _
    rw [← Measure.map_map hinv.1 measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hP₀p_supp : ∀ᵐ p ∂μp, supSupport (P₀p p) = h := by
    rw [ae_iff]
    have hset : {p : Ωp | ¬ supSupport (P₀p p) = h} =
        {ω₀ : Ω₀ | ¬ supSupport (ν ω₀) = h} ×ˢ Set.univ := by
      ext ⟨ω₀, ω⟩
      exact ⟨fun h ↦ ⟨h, Set.mem_univ _⟩, fun h ↦ h.1⟩
    rw [hset, Measure.prod_prod, ae_iff.mp hν_supp, zero_mul]
  have htend :
      Tendsto (fun n ↦ MeasureTheory.ProbabilityMeasure.map
          ⟨μp, inferInstance⟩ (RandomForwardSeq βp Q P₀p n))
        atTop (𝓝 (MeasureTheory.ProbabilityMeasure.map
          ⟨μp, inferInstance⟩ (randomQuenchedLimit βp Q h 0))) :=
    (tendstoInDistribution_randomForwardSeq hβp_meas hβp_indep hβp_law
      (fun n p ↦ hβ_lt n p.2) hQ0 hP₀p_meas hQh hP₀p_supp).tendsto
  have hPn_ident := identDistrib_randomForwardSeq_of_isInvariantMeasure
    hβp_meas hβp_indep hβp_law hP₀p_meas hP₀p_indep hP₀p_law hinv
  let νProb : ProbabilityMeasure FitnessLaw :=
    MeasureTheory.ProbabilityMeasure.map ⟨μ₀, inferInstance⟩ ν
  have hconst_tend : Tendsto (fun _ : ℕ ↦ νProb) atTop (𝓝 νProb) := tendsto_const_nhds
  have hseq_eq :
      (fun n ↦ MeasureTheory.ProbabilityMeasure.map
          ⟨μp, inferInstance⟩ (RandomForwardSeq βp Q P₀p n)) = fun _ ↦ νProb := by
    funext n; exact ProbabilityMeasure.toMeasure_injective (hPn_ident n).map_eq
  rw [hseq_eq] at htend
  have hprob_eq : νProb =
      MeasureTheory.ProbabilityMeasure.map ⟨μp, inferInstance⟩ (randomQuenchedLimit βp Q h 0) :=
    tendsto_nhds_unique hconst_tend htend
  have hmap_p : μp.map (randomQuenchedLimit βp Q h 0) = μ.map (randomQuenchedLimit β Q h 0) := by
    have hcomp : randomQuenchedLimit βp Q h 0 = (randomQuenchedLimit β Q h 0) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (measurable_randomQuenchedLimit hβ_meas Q h 0) measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul]
  refine ⟨hinv.1.aemeasurable, (measurable_randomQuenchedLimit hβ_meas Q h 0).aemeasurable, ?_⟩
  have hmeas_eq : μ₀.map ν = μp.map (randomQuenchedLimit βp Q h 0) :=
    congrArg ProbabilityMeasure.toMeasure hprob_eq
  exact hmeas_eq.trans hmap_p

/-- `Theorem 4` (`Section 3.3` & `Section 4.8`): for any invariant measure `\nu` under
`\mathcal{L} \neq \delta_0`, `\mathcal{L}(\{1\}) = 0`, and `Q \neq \delta_0`, the regular
conditional distribution `\kappa = \mathrm{condDistrib}(\nu \mid S_\nu)` exists as a Markov
kernel and for `\mu.map (fun ω ↦ supSupport (ν ω))`-almost every `h`:
(a) `h \in [S_Q, 1]`;
(b) `\kappa(h)` is an invariant measure for `(\mathcal{L}, Q)`;
(c) `\kappa(h)` equals the distribution of `\mathcal{I}_{0, h}`;
(d) `\kappa(h)(\{u : S_u = h\}) = 1`. -/
theorem compoundness_invariantMeasure.{u_1, u_2, u_3}
    {Ω : Type u_1} {Ω₀ : Type u_2} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {β₀ : ℕ → Ω₀ → Fitness} {ℒ Q : FitnessLaw}
    (hβ₀_meas : ∀ n, Measurable (β₀ n)) (hβ₀_indep : iIndepFun β₀ μ₀)
    (hβ₀_law : ∀ n, μ₀.map (β₀ n) = (ℒ : Measure Fitness))
    (hβ₀_lt : ∀ n ω₀, β₀ n ω₀ < 1)
    (hℒ0 : ℒ ≠ diracLaw 0) (hℒ1 : (ℒ : Measure Fitness) {1} = 0) (hQ0 : Q ≠ diracLaw 0)
    {ν : Ω → FitnessLaw} (hinv : IsInvariantMeasure.{u_1, u_3} μ ℒ Q ν) :
    let S : Ω → Fitness := fun ω ↦ supSupport (ν ω)
    let κ : Kernel Fitness FitnessLaw := condDistribFitnessLaw ν S μ
    IsMarkovKernel κ ∧
      ∀ᵐ h ∂(μ.map S),
        h ∈ Set.Icc (supSupport Q) 1 ∧
        IsInvariantMeasure.{0, 0} (κ h) ℒ Q id ∧
        (κ h : Measure FitnessLaw) = μ₀.map (randomQuenchedLimit β₀ Q h 0) ∧
        (κ h) {u : FitnessLaw | supSupport u = h} = 1 := by
  let _ : Nonempty FitnessLaw := ⟨diracLaw 0⟩
  intro S κ
  refine ⟨inferInstance, ?_⟩
  filter_upwards
    [condDistrib_invariantMeasure_ae_mem_Icc hℒ0 hℒ1 hinv,
      condDistrib_invariantMeasure_ae_isInvariantMeasure hℒ0 hℒ1 hinv,
      condDistrib_invariantMeasure_ae_supSupport_eq hinv.1] with h hmem hinv_h hsup_h
  have hae_supp_h : ∀ᵐ (u : FitnessLaw) ∂(κ h), supSupport u = h := by
    rw [ae_iff]
    have hE : MeasurableSet {u : FitnessLaw | supSupport u = h} :=
      measurableSet_eq_fun measurable_supSupport measurable_const
    have hsum := measure_add_measure_compl hE (μ := κ h)
    rw [hsup_h, measure_univ] at hsum
    have h0 : 1 + (κ h) {u : FitnessLaw | supSupport u = h}ᶜ = 1 + 0 := hsum.trans (add_zero 1).symm
    exact WithTop.add_left_cancel ENNReal.one_ne_top h0
  have hid_h := identDistrib_quenchedLimit_of_supSupport_ae_eq hβ₀_meas hβ₀_indep hβ₀_law hβ₀_lt
    hQ0 hmem.1 hinv_h hae_supp_h
  refine ⟨hmem, hinv_h, ?_, hsup_h⟩
  simpa [Measure.map_id] using hid_h.map_eq

end Papers.arxiv_2001_07033
