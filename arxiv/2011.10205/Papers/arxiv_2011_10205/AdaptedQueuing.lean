module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Gaitonde, Eva Tardos, "Virtues of
   Patience in Strategic Queuing Systems", arXiv:2011.10205 (v1),
   https://arxiv.org/abs/2011.10205. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10205.WindowDecrease

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adapted Queuing Systems, Environment Space, and Overshoot Bounds

This module formalizes the canonical environment probability space `EnvSampleSpace n m` for
centralized and adaptive scheduling policies, the general `IsAdaptedQueuingSystem` interface
(instantiated for both `envMeasure` and `queueMeasure`), filtration measurability and conditional
independence properties, and uniform memoryless exponential tails and `L^r` moments for the
future-arrival overshoot process `evalOvershoot` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_10205.EnvStep`, `Papers.arxiv_2011_10205.EnvSampleSpace`,
  `Papers.arxiv_2011_10205.envStepMeasure`, `Papers.arxiv_2011_10205.envMeasure`,
  `Papers.arxiv_2011_10205.envHistory`, `Papers.arxiv_2011_10205.envFiltration`,
  `Papers.arxiv_2011_10205.envCoin`, `Papers.arxiv_2011_10205.envGap`,
  `Papers.arxiv_2011_10205.IsAdaptedEnvPolicy`: canonical infinite-horizon environment sample
  space and adapted centralized policy predicate.
* `Papers.arxiv_2011_10205.IsAdaptedQueuingSystem`,
  `Papers.arxiv_2011_10205.isAdaptedQueuingSystem_env`,
  `Papers.arxiv_2011_10205.isAdaptedQueuingSystem_queueSampleSpace`: general filtered queuing
  system interface and embeddings of both adapted environment policies and stationary strategies.
* `Papers.arxiv_2011_10205.evalOvershoot_tail_eq_mul_of_isAdapted`,
  `Papers.arxiv_2011_10205.measureReal_evalOvershoot_ge_le`,
  `Papers.arxiv_2011_10205.measureReal_evalOvershoot_gt_le_exp`,
  `Papers.arxiv_2011_10205.exists_uniform_rpow_moment_bound_evalOvershoot`: exact memoryless
  geometric tail and uniform `L^r` moment bounds for `evalOvershoot` on any adapted queuing system.

## Source correspondence

* Deferred-decisions queuing dynamics (`arXiv:2011.10205v1`, Section 2.1):
  generalized adapted-policy environment model `EnvSampleSpace`, `IsAdaptedQueuingSystem`, and
  uniform overshoot integrability.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2011_10205

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Canonical environment probability space and general adapted queuing systems -/

/-- Single-step environment outcome `(serverCoins, arrivalGaps)` without fixed routing. -/
abbrev EnvStep (n m : ℕ) : Type := (Fin m → Bool) × (Fin n → ℕ)

/-- Canonical infinite-horizon `(coin, gap)` environment sample space for centralized policies. -/
abbrev EnvSampleSpace (n m : ℕ) : Type := ℕ → EnvStep n m

/-- Single-step product measure `(coinMeasure μ).prod (gapMeasure lam)` on `EnvStep n m`. -/
noncomputable def envStepMeasure {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ) :
    Measure (EnvStep n m) :=
  (coinMeasure μ).prod (gapMeasure lam)

theorem envStepMeasure_def {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ) :
    envStepMeasure (n := n) μ lam = (coinMeasure μ).prod (gapMeasure lam) := by rfl

instance instIsProbabilityMeasureEnvStepMeasure {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ) :
    IsProbabilityMeasure (envStepMeasure (n := n) μ lam) := by
  rw [envStepMeasure_def]; infer_instance

/-- Canonical infinite-horizon product probability measure on `EnvSampleSpace n m`. -/
noncomputable def envMeasure {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ) :
    Measure (EnvSampleSpace n m) :=
  Measure.infinitePi fun _ : ℕ ↦ envStepMeasure μ lam

theorem envMeasure_def {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ) :
    envMeasure μ lam = Measure.infinitePi fun _ : ℕ ↦ envStepMeasure μ lam := by rfl

instance instIsProbabilityMeasureEnvMeasure {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ) :
    IsProbabilityMeasure (envMeasure μ lam) := by
  rw [envMeasure_def]; infer_instance

/-- Prefix environment history `(ω 0, ..., ω (t - 1))` up to step `t` on `EnvSampleSpace n m`. -/
def envHistory {n m : ℕ} (t : ℕ) (ω : EnvSampleSpace n m) : Fin t → EnvStep n m :=
  fun s ↦ ω s.1

theorem envHistory_def {n m : ℕ} (t : ℕ) (ω : EnvSampleSpace n m) :
    envHistory t ω = fun s : Fin t ↦ ω s.1 := by rfl

@[simp] theorem envHistory_apply {n m : ℕ} (t : ℕ) (ω : EnvSampleSpace n m) (s : Fin t) :
    envHistory t ω s = ω s.1 := by rfl

theorem measurable_envHistory {n m : ℕ} (t : ℕ) : Measurable (@envHistory n m t) := by
  rw [show @envHistory n m t = fun ω (s : Fin t) ↦ ω s.1 from rfl]; fun_prop

/-- Natural filtration on `EnvSampleSpace n m` generated at step `t` by `envHistory t`. -/
def envFiltration (n m : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (EnvSampleSpace n m)) where
  seq t := MeasurableSpace.comap (envHistory t) inferInstance
  mono' s t hst := by
    dsimp only
    have hcomp : (@envHistory n m s) =
        (fun (h : Fin t → EnvStep n m) (k : Fin s) ↦ h (Fin.castLE hst k)) ∘
          (@envHistory n m t) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.comap_le (by fun_prop))
  le' t := (measurable_envHistory t).comap_le

theorem envFiltration_apply (n m t : ℕ) :
    envFiltration n m t = MeasurableSpace.comap (envHistory t) inferInstance := by rfl

@[simp] theorem envFiltration_zero (n m : ℕ) : envFiltration n m 0 = ⊥ := by
  rw [envFiltration_apply]; ext s
  simp only [MeasurableSpace.measurableSet_bot_iff, MeasurableSpace.measurableSet_comap]
  refine ⟨?_, ?_⟩
  · rintro ⟨A, _, rfl⟩
    by_cases h : (fun x : Fin 0 ↦ x.elim0) ∈ A
    · exact Or.inr (eq_univ_of_forall fun ω ↦ by
        have heq : envHistory 0 ω = fun x : Fin 0 ↦ x.elim0 := funext fun x ↦ x.elim0
        exact Set.mem_preimage.mpr (heq ▸ h))
    · exact Or.inl (eq_empty_of_forall_notMem fun ω hω ↦ h (by
        have heq : envHistory 0 ω = fun x : Fin 0 ↦ x.elim0 := funext fun x ↦ x.elim0
        exact heq ▸ Set.mem_preimage.mp hω))
  · rintro (rfl | rfl)
    · exact ⟨∅, MeasurableSet.empty, rfl⟩
    · exact ⟨Set.univ, MeasurableSet.univ, rfl⟩

theorem measurableSet_envFiltration_of_eq_on_history {n m t : ℕ}
    {E : Set (EnvSampleSpace n m)}
    (hE : ∀ ⦃ω₁ ω₂ : EnvSampleSpace n m⦄,
      envHistory t ω₁ = envHistory t ω₂ → (ω₁ ∈ E ↔ ω₂ ∈ E)) :
    MeasurableSet[envFiltration n m t] E := by
  rw [envFiltration_apply, MeasurableSpace.measurableSet_comap]
  refine ⟨{h | ∃ ω ∈ E, envHistory t ω = h}, DiscreteMeasurableSpace.forall_measurableSet _, ?_⟩
  ext ω; simp only [Set.mem_preimage, mem_ofPred]
  exact ⟨fun ⟨ω', hω'E, h_eq⟩ ↦ (hE h_eq).mp hω'E, fun hωE ↦ ⟨ω, hωE, rfl⟩⟩

/-- Step-`t` server coin vector on `EnvSampleSpace n m`. -/
def envCoin {n m : ℕ} (t : ℕ) (ω : EnvSampleSpace n m) : Fin m → Bool := (ω t).1

@[simp] theorem envCoin_apply {n m : ℕ} (t : ℕ) (ω : EnvSampleSpace n m) :
    envCoin (n := n) t ω = (ω t).1 := by rfl

/-- Step-`t` arrival gap vector on `EnvSampleSpace n m`. -/
def envGap {n m : ℕ} (t : ℕ) (ω : EnvSampleSpace n m) : Fin n → ℕ := (ω t).2

@[simp] theorem envGap_apply {n m : ℕ} (t : ℕ) (ω : EnvSampleSpace n m) :
    envGap (m := m) t ω = (ω t).2 := by rfl

/-- A deterministic centralized policy on `EnvSampleSpace n m` is adapted when `route t` is
`envFiltration n m t`-measurable for every step `t`. -/
def IsAdaptedEnvPolicy {n m : ℕ} (route : ℕ → EnvSampleSpace n m → Fin n → Fin m) : Prop :=
  ∀ t : ℕ, Measurable[envFiltration n m t] (route t)

theorem isAdaptedEnvPolicy_def {n m : ℕ} :
    @IsAdaptedEnvPolicy n m = fun route ↦ ∀ t : ℕ, Measurable[envFiltration n m t] (route t) := by
  rfl

@[simp] theorem isAdaptedEnvPolicy_iff {n m : ℕ}
    {route : ℕ → EnvSampleSpace n m → Fin n → Fin m} :
    IsAdaptedEnvPolicy route ↔ ∀ t : ℕ, Measurable[envFiltration n m t] (route t) := by rfl

/-- General adapted queuing system on an arbitrary filtered probability space `(Ω, P, ℱ)`:
step-`t` routing, server coins, and arrival gaps are `ℱ (t + 1)`-measurable, and `(coin t, gap t)`
is independent of `(ℱ t, route t)` with product law `(coinMeasure μ).prod (gapMeasure lam)`. -/
def IsAdaptedQueuingSystem {n m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (μ : Fin m → ℝ) (lam : Fin n → ℝ)
    (route : ℕ → Ω → Fin n → Fin m) (coin : ℕ → Ω → Fin m → Bool)
    (gap : ℕ → Ω → Fin n → ℕ) : Prop :=
  (∀ t : ℕ, Measurable[ℱ (t + 1)] (route t)) ∧
  (∀ t : ℕ, Measurable[ℱ (t + 1)] (coin t)) ∧
  (∀ t : ℕ, Measurable[ℱ (t + 1)] (gap t)) ∧
  (∀ t : ℕ, HasLaw (fun ω ↦ (coin t ω, gap t ω)) ((coinMeasure μ).prod (gapMeasure lam)) P) ∧
  (∀ t : ℕ, Indep (ℱ t ⊔ MeasurableSpace.comap (route t) inferInstance)
    (MeasurableSpace.comap (fun ω ↦ (coin t ω, gap t ω)) inferInstance) P)

theorem isAdaptedQueuingSystem_def {n m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (μ : Fin m → ℝ) (lam : Fin n → ℝ)
    (route : ℕ → Ω → Fin n → Fin m) (coin : ℕ → Ω → Fin m → Bool)
    (gap : ℕ → Ω → Fin n → ℕ) :
    IsAdaptedQueuingSystem P ℱ μ lam route coin gap =
      ((∀ t : ℕ, Measurable[ℱ (t + 1)] (route t)) ∧
        (∀ t : ℕ, Measurable[ℱ (t + 1)] (coin t)) ∧
        (∀ t : ℕ, Measurable[ℱ (t + 1)] (gap t)) ∧
        (∀ t : ℕ,
          HasLaw (fun ω ↦ (coin t ω, gap t ω)) ((coinMeasure μ).prod (gapMeasure lam)) P) ∧
        (∀ t : ℕ, Indep (ℱ t ⊔ MeasurableSpace.comap (route t) inferInstance)
          (MeasurableSpace.comap (fun ω ↦ (coin t ω, gap t ω)) inferInstance) P)) := by rfl

@[simp] theorem isAdaptedQueuingSystem_iff {n m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    {route : ℕ → Ω → Fin n → Fin m} {coin : ℕ → Ω → Fin m → Bool}
    {gap : ℕ → Ω → Fin n → ℕ} :
    IsAdaptedQueuingSystem P ℱ μ lam route coin gap ↔
      (∀ t : ℕ, Measurable[ℱ (t + 1)] (route t)) ∧
      (∀ t : ℕ, Measurable[ℱ (t + 1)] (coin t)) ∧
      (∀ t : ℕ, Measurable[ℱ (t + 1)] (gap t)) ∧
      (∀ t : ℕ, HasLaw (fun ω ↦ (coin t ω, gap t ω)) ((coinMeasure μ).prod (gapMeasure lam)) P) ∧
      (∀ t : ℕ, Indep (ℱ t ⊔ MeasurableSpace.comap (route t) inferInstance)
        (MeasurableSpace.comap (fun ω ↦ (coin t ω, gap t ω)) inferInstance) P) := by rfl

theorem IsAdaptedQueuingSystem.route_meas {n m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    {route : ℕ → Ω → Fin n → Fin m} {coin : ℕ → Ω → Fin m → Bool}
    {gap : ℕ → Ω → Fin n → ℕ}
    (h : IsAdaptedQueuingSystem P ℱ μ lam route coin gap) (t : ℕ) :
    Measurable[ℱ (t + 1)] (route t) := (isAdaptedQueuingSystem_iff.mp h).1 t

theorem IsAdaptedQueuingSystem.coin_meas {n m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    {route : ℕ → Ω → Fin n → Fin m} {coin : ℕ → Ω → Fin m → Bool}
    {gap : ℕ → Ω → Fin n → ℕ}
    (h : IsAdaptedQueuingSystem P ℱ μ lam route coin gap) (t : ℕ) :
    Measurable[ℱ (t + 1)] (coin t) := (isAdaptedQueuingSystem_iff.mp h).2.1 t

theorem IsAdaptedQueuingSystem.gap_meas {n m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    {route : ℕ → Ω → Fin n → Fin m} {coin : ℕ → Ω → Fin m → Bool}
    {gap : ℕ → Ω → Fin n → ℕ}
    (h : IsAdaptedQueuingSystem P ℱ μ lam route coin gap) (t : ℕ) :
    Measurable[ℱ (t + 1)] (gap t) := (isAdaptedQueuingSystem_iff.mp h).2.2.1 t

theorem IsAdaptedQueuingSystem.step_law {n m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    {route : ℕ → Ω → Fin n → Fin m} {coin : ℕ → Ω → Fin m → Bool}
    {gap : ℕ → Ω → Fin n → ℕ}
    (h : IsAdaptedQueuingSystem P ℱ μ lam route coin gap) (t : ℕ) :
    HasLaw (fun ω ↦ (coin t ω, gap t ω)) ((coinMeasure μ).prod (gapMeasure lam)) P :=
  (isAdaptedQueuingSystem_iff.mp h).2.2.2.1 t

theorem IsAdaptedQueuingSystem.step_indep {n m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    {route : ℕ → Ω → Fin n → Fin m} {coin : ℕ → Ω → Fin m → Bool}
    {gap : ℕ → Ω → Fin n → ℕ}
    (h : IsAdaptedQueuingSystem P ℱ μ lam route coin gap) (t : ℕ) :
    Indep (ℱ t ⊔ MeasurableSpace.comap (route t) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (coin t ω, gap t ω)) inferInstance) P :=
  (isAdaptedQueuingSystem_iff.mp h).2.2.2.2 t

private lemma hasLaw_env_eval {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ) (t : ℕ) :
    HasLaw (fun ω : EnvSampleSpace n m ↦ ω t) (envStepMeasure μ lam) (envMeasure μ lam) where
  aemeasurable := (measurable_pi_apply t).aemeasurable
  map_eq := by
    let idx : ({t} : Finset ℕ) := ⟨t, Finset.mem_singleton_self t⟩
    have mp_rest : MeasurePreserving (Finset.restrict {t} (π := fun _ : ℕ ↦ EnvStep n m))
        (envMeasure μ lam) (Measure.pi fun _ : ({t} : Finset ℕ) ↦ envStepMeasure μ lam) :=
      ⟨Finset.measurable_restrict {t}, by rw [envMeasure_def, Measure.infinitePi_map_restrict]⟩
    exact ((measurePreserving_eval (fun _ : ({t} : Finset ℕ) ↦ envStepMeasure μ lam) idx).comp
      mp_rest).map_eq

private lemma indepFun_envHistory_eval {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ) (t : ℕ) :
    envHistory (n := n) (m := m) t ⟂ᵢ[envMeasure μ lam] fun ω ↦ ω t := by
  have hi : iIndepFun (fun (s : ℕ) (ω : EnvSampleSpace n m) ↦ ω s) (envMeasure μ lam) := by
    rw [envMeasure_def]
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ envStepMeasure μ lam)
      (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  have hdisj : Disjoint (Finset.range t) ({t} : Finset ℕ) := by
    rw [Finset.disjoint_singleton_right, Finset.mem_range]; exact lt_irrefl t
  exact (hi.indepFun_finset (Finset.range t) {t} hdisj (fun s ↦ measurable_pi_apply s)).comp
    (φ := fun (f : Finset.range t → EnvStep n m) (s : Fin t) ↦
      f ⟨s.1, Finset.mem_range.mpr s.2⟩) (by fun_prop)
    (ψ := fun g : ({t} : Finset ℕ) → EnvStep n m ↦ g ⟨t, Finset.mem_singleton_self t⟩)
    (by fun_prop)

/-- Any adapted policy on `EnvSampleSpace n m` induces an `IsAdaptedQueuingSystem`. -/
theorem isAdaptedQueuingSystem_env {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ)
    {route : ℕ → EnvSampleSpace n m → Fin n → Fin m} (hroute : IsAdaptedEnvPolicy route) :
    IsAdaptedQueuingSystem (envMeasure μ lam) (envFiltration n m) μ lam route
      (envCoin (n := n) (m := m)) (envGap (n := n) (m := m)) := by
  refine isAdaptedQueuingSystem_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun t ↦ (hroute t).mono ((envFiltration n m).mono (Nat.le_succ t)) le_rfl
  · intro t; rw [envFiltration_apply, show (envCoin (n := n) (m := m) t) =
      (fun h : Fin (t + 1) → EnvStep n m ↦ (h (Fin.last t)).1) ∘ envHistory (t + 1) from rfl]
    exact Measurable.of_discrete.comp (comap_measurable _)
  · intro t; rw [envFiltration_apply, show (envGap (n := n) (m := m) t) =
      (fun h : Fin (t + 1) → EnvStep n m ↦ (h (Fin.last t)).2) ∘ envHistory (t + 1) from rfl]
    exact Measurable.of_discrete.comp (comap_measurable _)
  · intro t; simpa only [envCoin_apply, envGap_apply, Prod.mk.eta, envStepMeasure_def] using
      hasLaw_env_eval (n := n) (m := m) μ lam t
  · intro t
    have hle : envFiltration n m t ⊔ MeasurableSpace.comap (route t) inferInstance ≤
        envFiltration n m t := sup_le le_rfl (hroute t).comap_le
    refine indep_of_indep_of_le_left ?_ hle
    exact (indepFun_envHistory_eval (n := n) (m := m) μ lam t)

/-- Any fixed strategy profile `p : StrategyProfile n m` on `QueueSampleSpace n m` induces an
`IsAdaptedQueuingSystem`. -/
theorem isAdaptedQueuingSystem_queueSampleSpace {n m : ℕ} (p : StrategyProfile n m)
    (μ : Fin m → ℝ) (lam : Fin n → ℝ) :
    IsAdaptedQueuingSystem (queueMeasure p μ lam) (queueFiltration n m) μ lam queueRoute
      queueCoin (fun t ω i ↦ queueStepGap t i ω) := by
  have hqh_eq : ∀ s, (@queueHistory n m s) = fun ω k ↦ ω k.1 := fun s ↦ by
    funext ω k; exact queueHistory_apply s ω k
  have hqh_meas : ∀ s, Measurable (@queueHistory n m s) := fun s ↦ by
    rw [hqh_eq s]; fun_prop
  refine isAdaptedQueuingSystem_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have hfn : (@queueRoute n m t) =
        (fun h : Fin (t + 1) → StepOutcome n m ↦ (h (Fin.last t)).1) ∘ queueHistory (t + 1) := by
      ext ω i; simp [queueRoute_apply, queueHistory_apply]
    rw [queueFiltration_apply, hfn]
    exact Measurable.of_discrete.comp (comap_measurable _)
  · intro t
    have hfn : (@queueCoin n m t) =
        (fun h : Fin (t + 1) → StepOutcome n m ↦ (h (Fin.last t)).2.1) ∘
          queueHistory (t + 1) := by
      ext ω j; simp [queueCoin_apply, queueHistory_apply]
    rw [queueFiltration_apply, hfn]
    exact Measurable.of_discrete.comp (comap_measurable _)
  · intro t
    have hfn : (fun ω (i : Fin n) ↦ queueStepGap t i ω) =
        (fun h : Fin (t + 1) → StepOutcome n m ↦ (h (Fin.last t)).2.2) ∘
          queueHistory (t + 1) := by
      ext ω i; simp [queueStepGap_apply, queueHistory_apply]
    rw [queueFiltration_apply, hfn]
    exact Measurable.of_discrete.comp (comap_measurable _)
  · intro t
    have hfn : (fun ω : QueueSampleSpace n m ↦
        (queueCoin t ω, fun i ↦ queueStepGap t i ω)) = (fun x : StepOutcome n m ↦ x.2) ∘
          fun ω ↦ ω t := by
      ext ω <;> simp [queueCoin_apply, queueStepGap_apply]
    have mp_snd : MeasurePreserving (fun x : StepOutcome n m ↦ x.2)
        (stepMeasure p μ lam) ((coinMeasure μ).prod (gapMeasure lam)) := by
      rw [stepMeasure_def]; exact measurePreserving_snd
    rw [hfn]
    exact mp_snd.hasLaw.comp (hasLaw_step_eval p μ lam t)
  · intro t
    have hind : queueHistory t ⟂ᵢ[queueMeasure p μ lam] fun ω ↦ ω t :=
      indepFun_queueHistory_step_eval p μ lam t
    have hlaw : HasLaw (fun ω : QueueSampleSpace n m ↦ ω t) (stepMeasure p μ lam)
        (queueMeasure p μ lam) := hasLaw_step_eval p μ lam t
    let μH : Measure (Fin t → StepOutcome n m) := (queueMeasure p μ lam).map (queueHistory t)
    have : IsProbabilityMeasure μH :=
      ⟨by rw [Measure.map_apply (hqh_meas t) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have h_pair_map : (queueMeasure p μ lam).map (fun ω ↦ (queueHistory t ω, ω t)) =
        μH.prod ((routeMeasure p).prod ((coinMeasure μ).prod (gapMeasure lam))) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map (hqh_meas t).aemeasurable
        (measurable_pi_apply t).aemeasurable).mp hind, hlaw.map_eq, stepMeasure_def]
    have mp_reassoc := (measurePreserving_prodAssoc μH
      (routeMeasure p) ((coinMeasure μ).prod (gapMeasure lam))).symm
    have hmp_joint : MeasurePreserving
        (fun ω : QueueSampleSpace n m ↦ ((queueHistory t ω, (ω t).1), (ω t).2))
        (queueMeasure p μ lam)
        ((μH.prod (routeMeasure p)).prod ((coinMeasure μ).prod (gapMeasure lam))) :=
      mp_reassoc.comp ⟨(hqh_meas t).prodMk (measurable_pi_apply t), h_pair_map⟩
    have h_marg₁ : Measure.map (fun ω ↦ (queueHistory t ω, (ω t).1)) (queueMeasure p μ lam) =
        μH.prod (routeMeasure p) := (measurePreserving_fst.comp hmp_joint).map_eq
    have h_marg₂ : Measure.map (fun ω ↦ (ω t).2) (queueMeasure p μ lam) =
        (coinMeasure μ).prod (gapMeasure lam) := (measurePreserving_snd.comp hmp_joint).map_eq
    have hind2 : (fun ω : QueueSampleSpace n m ↦ (queueHistory t ω, queueRoute t ω))
        ⟂ᵢ[queueMeasure p μ lam] fun ω ↦ (queueCoin t ω, fun i ↦ queueStepGap t i ω) := by
      have hfn1 : (fun ω : QueueSampleSpace n m ↦ (queueHistory t ω, queueRoute t ω)) =
          fun ω ↦ (queueHistory t ω, (ω t).1) := by ext ω <;> simp [queueRoute_apply]
      have hfn2 : (fun ω : QueueSampleSpace n m ↦ (queueCoin t ω, fun i ↦ queueStepGap t i ω)) =
          fun ω ↦ (ω t).2 := by ext ω <;> simp [queueCoin_apply, queueStepGap_apply]
      rw [hfn1, hfn2]
      refine (indepFun_iff_map_prod_eq_prod_map_map ?_ ?_).mpr ?_
      · exact ((hqh_meas t).prodMk (measurable_pi_apply t).fst).aemeasurable
      · exact (measurable_pi_apply t).snd.aemeasurable
      · rw [h_marg₁, h_marg₂]; exact hmp_joint.map_eq
    have hsup : queueFiltration n m t ⊔ MeasurableSpace.comap (queueRoute t) inferInstance ≤
        MeasurableSpace.comap (fun ω : QueueSampleSpace n m ↦ (queueHistory t ω, queueRoute t ω))
          inferInstance := by
      refine sup_le ?_ ?_
      · rw [queueFiltration_apply, show (@queueHistory n m t) =
            Prod.fst ∘ (fun ω ↦ (queueHistory t ω, queueRoute t ω)) from rfl,
          ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono measurable_fst.comap_le
      · rw [show (queueRoute t : QueueSampleSpace n m → Fin n → Fin m) =
            Prod.snd ∘ (fun ω ↦ (queueHistory t ω, queueRoute t ω)) by ext; rfl,
          ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono measurable_snd.comap_le
    exact indep_of_indep_of_le_left hind2 hsup

/-! ### Independence decomposition, measurability, and memoryless overshoot -/

private lemma indep_sup_of_indep_prod_hasLaw {Ω α β : Type*} [mΩ : MeasurableSpace Ω]
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable[mΩ] X) (hY : Measurable[mΩ] Y)
    {ν₁ : Measure α} {ν₂ : Measure β} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {m₁ : MeasurableSpace Ω} (hm₁ : m₁ ≤ mΩ)
    (hind : Indep m₁ (MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance) P)
    (hlaw : HasLaw (fun ω ↦ (X ω, Y ω)) (ν₁.prod ν₂) P) :
    Indep (m₁ ⊔ MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap Y inferInstance) P := by
  have hmX : MeasurableSpace.comap X inferInstance ≤ mΩ := hX.comap_le
  have hm1X : m₁ ⊔ MeasurableSpace.comap X inferInstance ≤ mΩ := sup_le hm₁ hmX
  have hX_law : HasLaw X ν₁ P := by
    change HasLaw (Prod.fst ∘ fun ω ↦ (X ω, Y ω)) ν₁ P
    exact measurePreserving_fst.hasLaw.comp hlaw
  have hY_law : HasLaw Y ν₂ P := by
    change HasLaw (Prod.snd ∘ fun ω ↦ (X ω, Y ω)) ν₂ P
    exact measurePreserving_snd.hasLaw.comp hlaw
  let C : Set (Set Ω) := {S | ∃ A B, MeasurableSet[m₁] A ∧ MeasurableSet B ∧ S = A ∩ X ⁻¹' B}
  have hC_pi : IsPiSystem C := by
    rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    refine ⟨A₁ ∩ A₂, B₁ ∩ B₂, @MeasurableSet.inter Ω m₁ _ _ hA₁ hA₂, hB₁.inter hB₂, ?_⟩
    ext ω; simp [Set.mem_inter_iff, and_left_comm, and_assoc]
  have hgen : m₁ ⊔ MeasurableSpace.comap X inferInstance = MeasurableSpace.generateFrom C := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · intro A hA
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨A, Set.univ, hA, MeasurableSet.univ, by simp⟩
    · rintro _ ⟨B, hB, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, B, @MeasurableSet.univ Ω m₁, hB, by simp⟩
    · rintro _ ⟨A, B, hA, hB, rfl⟩
      exact @MeasurableSet.inter Ω (m₁ ⊔ MeasurableSpace.comap X inferInstance) _ _
        ((le_sup_left : m₁ ≤ m₁ ⊔ MeasurableSpace.comap X inferInstance) A hA)
        ((le_sup_right : MeasurableSpace.comap X inferInstance ≤
          m₁ ⊔ MeasurableSpace.comap X inferInstance) (X ⁻¹' B) ⟨B, hB, rfl⟩)
  refine (ProbabilityTheory.Indep_iff (m₁ ⊔ MeasurableSpace.comap X inferInstance)
    (MeasurableSpace.comap Y inferInstance) P).mpr ?_
  rintro S T hS ⟨D, hD, rfl⟩
  have hT_mΩ : MeasurableSet[mΩ] (Y ⁻¹' D) := hY hD
  refine MeasurableSpace.induction_on_inter hgen hC_pi ?_ ?_ ?_ ?_ S hS
  · simp
  · rintro _ ⟨A, B, hA, hB, rfl⟩
    have hAB_m : MeasurableSet[MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance]
        (X ⁻¹' B ∩ Y ⁻¹' D) := ⟨B ×ˢ D, hB.prod hD, by ext ω; simp⟩
    have hB_m : MeasurableSet[MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance]
        (X ⁻¹' B) := ⟨B ×ˢ Set.univ, hB.prod MeasurableSet.univ, by ext ω; simp⟩
    have h1 := (ProbabilityTheory.Indep_iff _ _ P).mp hind A (X ⁻¹' B ∩ Y ⁻¹' D) hA hAB_m
    have h2 := (ProbabilityTheory.Indep_iff _ _ P).mp hind A (X ⁻¹' B) hA hB_m
    have hXY_eq : P (X ⁻¹' B ∩ Y ⁻¹' D) = ν₁ B * ν₂ D := by
      have hpre : X ⁻¹' B ∩ Y ⁻¹' D = (fun ω ↦ (X ω, Y ω)) ⁻¹' (B ×ˢ D) := by ext ω; simp
      rw [hpre, ← Measure.map_apply (μ := P) (hX.prodMk hY) (hB.prod hD), hlaw.map_eq,
        Measure.prod_prod]
    have hX_eq : P (X ⁻¹' B) = ν₁ B := by
      rw [← Measure.map_apply (μ := P) hX hB, hX_law.map_eq]
    have hY_eq : P (Y ⁻¹' D) = ν₂ D := by
      rw [← Measure.map_apply (μ := P) hY hD, hY_law.map_eq]
    rw [Set.inter_assoc, h1, h2, hXY_eq, hX_eq, hY_eq, mul_assoc]
  · intro S hS_gen hS_eq
    have hS_mΩ : MeasurableSet[mΩ] S := hm1X S (hgen ▸ hS_gen)
    have hcompl : P (Sᶜ ∩ Y ⁻¹' D) + P (S ∩ Y ⁻¹' D) = P (Y ⁻¹' D) := by
      rw [← measure_union (μ := P) (Disjoint.mono Set.inter_subset_left Set.inter_subset_left
        disjoint_compl_left) (hS_mΩ.inter hT_mΩ)]
      congr 1; ext ω; by_cases h : ω ∈ S <;> simp [h]
    have hS_c : P Sᶜ = 1 - P S := by
      rw [measure_compl (μ := P) hS_mΩ (measure_ne_top P S), measure_univ]
    have hT_le : P (Y ⁻¹' D) ≠ ⊤ := measure_ne_top P _
    have hST_le : P (S ∩ Y ⁻¹' D) ≠ ⊤ := measure_ne_top P _
    have h1 : P (Sᶜ ∩ Y ⁻¹' D) = P (Y ⁻¹' D) - P (S ∩ Y ⁻¹' D) :=
      ENNReal.eq_sub_of_add_eq hST_le hcompl
    rw [h1, hS_eq, hS_c, ENNReal.sub_mul (fun _ _ ↦ hT_le), one_mul, mul_comm (P S) (P (Y ⁻¹' D))]
  · intro f hf_disj hf_gen hf_eq
    have hf_mΩ : ∀ k, MeasurableSet[mΩ] (f k) := fun k ↦ hm1X (f k) (hgen ▸ hf_gen k)
    have hdisj_inter : Pairwise (Function.onFun Disjoint fun k ↦ f k ∩ Y ⁻¹' D) :=
      fun a b hab ↦ (hf_disj hab).mono Set.inter_subset_left Set.inter_subset_left
    rw [Set.iUnion_inter, measure_iUnion hdisj_inter (fun k ↦ (hf_mΩ k).inter hT_mΩ),
      measure_iUnion hf_disj hf_mΩ, tsum_congr hf_eq, ENNReal.tsum_mul_right]

section MeasurabilityHelpers

private lemma measurable_stepCleared_of_meas {n m : ℕ} {Ω : Type*} [m' : MeasurableSpace Ω]
    {t : ℕ} {ts : Ω → Fin n → ℤ} {r : Ω → Fin n → Fin m} {c : Ω → Fin m → Bool}
    (hts : Measurable ts) (hr : Measurable r) (hc : Measurable c) (i : Fin n) :
    Measurable (fun ω ↦ stepCleared t (ts ω) (r ω) (c ω) i) := by
  let Φ : (Fin n → ℤ) × (Fin n → Fin m) × (Fin m → Bool) → ℝ :=
    fun u ↦ stepCleared t u.1 u.2.1 u.2.2 i
  exact (Measurable.of_discrete (f := Φ)).comp (hts.prodMk (hr.prodMk hc))

private lemma measurable_evalTimestamp_succ_of_meas {n m : ℕ} {Ω : Type*}
    [m' : MeasurableSpace Ω] {t : ℕ} {route : ℕ → Ω → Fin n → Fin m}
    {coin : ℕ → Ω → Fin m → Bool} {gap : ℕ → Ω → Fin n → ℕ}
    (hts : Measurable (evalTimestamp 0 route coin gap t))
    (hr : Measurable (route t)) (hc : Measurable (coin t)) (hg : Measurable (gap t)) :
    Measurable (evalTimestamp 0 route coin gap (t + 1)) := by
  rw [measurable_pi_iff]; intro i
  have hclr := measurable_stepCleared_of_meas (t := t) hts hr hc i
  have heq : (fun ω ↦ evalTimestamp 0 route coin gap (t + 1) ω i) =
      fun ω ↦ if stepCleared t (evalTimestamp 0 route coin gap t ω)
          (route t ω) (coin t ω) i = 1 then
        evalTimestamp 0 route coin gap t ω i + (gap t ω i : ℤ)
      else evalTimestamp 0 route coin gap t ω i := by
    ext ω; exact evalTimestamp_succ 0 route coin gap t ω i
  rw [heq]
  refine Measurable.ite (measurableSet_eq_fun hclr measurable_const) ?_ ?_
  · exact ((measurable_pi_apply i).comp hts).add
      ((Measurable.of_discrete (f := Int.ofNat)).comp ((measurable_pi_apply i).comp hg))
  · exact (measurable_pi_apply i).comp hts

private lemma measurable_pi_eval_of_meas {ι α : Type*} {Ω : Type*} [m' : MeasurableSpace Ω]
    [MeasurableSpace α] {f : Ω → ι → α} (hf : Measurable f) (i : ι) :
    Measurable (fun ω ↦ f ω i) :=
  (measurable_pi_apply i).comp hf

private lemma measurable_evalAge_of_ts_meas {Ω : Type*} [m' : MeasurableSpace Ω] (t : ℕ)
    {ts : Ω → ℤ} (hts : Measurable ts) :
    Measurable (fun ω ↦ max (0 : ℝ) ((t : ℝ) - (ts ω : ℝ))) :=
  measurable_const.max (measurable_const.sub (Measurable.of_discrete.comp hts))

private lemma measurable_evalOvershoot_of_ts_meas {Ω : Type*} [m' : MeasurableSpace Ω] (t : ℕ)
    {ts : Ω → ℤ} (hts : Measurable ts) :
    Measurable (fun ω ↦ max (0 : ℝ) ((ts ω : ℝ) - (t : ℝ))) :=
  measurable_const.max ((Measurable.of_discrete.comp hts).sub measurable_const)

private lemma measurableSet_ts_ge_of_meas {Ω : Type*} [m' : MeasurableSpace Ω] (c : ℤ)
    {ts : Ω → ℤ} (hts : Measurable ts) : MeasurableSet {ω : Ω | c ≤ ts ω} :=
  measurableSet_le measurable_const hts

private lemma measurableSet_sub_ts_eq_of_meas {Ω : Type*} [m' : MeasurableSpace Ω] (t : ℤ)
    (d₀ : ℤ) {ts : Ω → ℤ} (hts : Measurable ts) :
    MeasurableSet {ω : Ω | t - ts ω = d₀} :=
  measurableSet_eq_fun (measurable_const.sub hts) measurable_const

private lemma measurableSet_stepCleared_eq_one_of_meas {n m : ℕ} {Ω : Type*}
    [m' : MeasurableSpace Ω] {t : ℕ} {ts : Ω → Fin n → ℤ} {r : Ω → Fin n → Fin m}
    {c : Ω → Fin m → Bool} (hts : Measurable ts) (hr : Measurable r) (hc : Measurable c)
    (i : Fin n) :
    MeasurableSet {ω : Ω | stepCleared t (ts ω) (r ω) (c ω) i = 1} :=
  measurableSet_eq_fun (measurable_stepCleared_of_meas hts hr hc i) measurable_const

end MeasurabilityHelpers

theorem measurable_evalTimestamp_adapted {n m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    {route : ℕ → Ω → Fin n → Fin m} {coin : ℕ → Ω → Fin m → Bool} {gap : ℕ → Ω → Fin n → ℕ}
    (hsys : IsAdaptedQueuingSystem P ℱ μ lam route coin gap) :
    ∀ t : ℕ, Measurable[ℱ t] (evalTimestamp 0 route coin gap t)
  | 0 => by
    rw [show evalTimestamp 0 route coin gap 0 = fun _ _ ↦ 0 by
      ext ω i; exact evalTimestamp_zero _ _ _ _ _ _]
    exact @measurable_const (Fin n → ℤ) Ω _ (ℱ 0) 0
  | t + 1 =>
    @measurable_evalTimestamp_succ_of_meas n m Ω (ℱ (t + 1)) t route coin gap
      ((measurable_evalTimestamp_adapted hsys t).mono (ℱ.mono (Nat.le_succ t)) le_rfl)
      (hsys.route_meas t) (hsys.coin_meas t) (hsys.gap_meas t)

theorem measurable_evalTimestamp_coord_adapted {n m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    {route : ℕ → Ω → Fin n → Fin m} {coin : ℕ → Ω → Fin m → Bool} {gap : ℕ → Ω → Fin n → ℕ}
    (hsys : IsAdaptedQueuingSystem P ℱ μ lam route coin gap) (t : ℕ) (i : Fin n) :
    Measurable[ℱ t] (fun ω ↦ evalTimestamp 0 route coin gap t ω i) :=
  @measurable_pi_eval_of_meas (Fin n) ℤ Ω (ℱ t) _ _
    (measurable_evalTimestamp_adapted hsys t) i

theorem measurable_evalAge_coord_adapted {n m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    {route : ℕ → Ω → Fin n → Fin m} {coin : ℕ → Ω → Fin m → Bool} {gap : ℕ → Ω → Fin n → ℕ}
    (hsys : IsAdaptedQueuingSystem P ℱ μ lam route coin gap) (t : ℕ) (i : Fin n) :
    Measurable[ℱ t] (fun ω ↦ evalAge 0 route coin gap t ω i) := by
  simp only [evalAge_def]
  exact @measurable_evalAge_of_ts_meas Ω (ℱ t) t _
    (measurable_evalTimestamp_coord_adapted hsys t i)

theorem measurable_evalOvershoot_coord_adapted {n m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    {route : ℕ → Ω → Fin n → Fin m} {coin : ℕ → Ω → Fin m → Bool} {gap : ℕ → Ω → Fin n → ℕ}
    (hsys : IsAdaptedQueuingSystem P ℱ μ lam route coin gap) (t : ℕ) (i : Fin n) :
    Measurable[ℱ t] (fun ω ↦ evalOvershoot 0 route coin gap t ω i) := by
  simp only [evalOvershoot_def]
  exact @measurable_evalOvershoot_of_ts_meas Ω (ℱ t) t _
    (measurable_evalTimestamp_coord_adapted hsys t i)

theorem measurable_stepCleared_coord_adapted {n m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    {route : ℕ → Ω → Fin n → Fin m} {coin : ℕ → Ω → Fin m → Bool} {gap : ℕ → Ω → Fin n → ℕ}
    (hsys : IsAdaptedQueuingSystem P ℱ μ lam route coin gap) (t : ℕ) (i : Fin n) :
    Measurable[ℱ (t + 1)] (fun ω ↦
      stepCleared t (evalTimestamp 0 route coin gap t ω) (route t ω) (coin t ω) i) :=
  @measurable_stepCleared_of_meas n m Ω (ℱ (t + 1)) t
    (evalTimestamp 0 route coin gap t) (route t) (coin t)
    ((measurable_evalTimestamp_adapted hsys t).mono (ℱ.mono (Nat.le_succ t)) le_rfl)
    (hsys.route_meas t) (hsys.coin_meas t) i

theorem evalTimestamp_nonneg {n m : ℕ} {Ω : Type*}
    (route : ℕ → Ω → Fin n → Fin m) (coin : ℕ → Ω → Fin m → Bool) (gap : ℕ → Ω → Fin n → ℕ)
    (t : ℕ) (ω : Ω) (i : Fin n) :
    0 ≤ evalTimestamp 0 route coin gap t ω i := by
  induction t with
  | zero => simp
  | succ t ih => rw [evalTimestamp_succ]; split_ifs <;> omega

section AdaptedProperties

variable {n m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
  {μ : Fin m → ℝ} {lam : Fin n → ℝ}
  {route : ℕ → Ω → Fin n → Fin m} {coin : ℕ → Ω → Fin m → Bool} {gap : ℕ → Ω → Fin n → ℕ}

theorem indep_gap_of_isAdapted
    (hsys : IsAdaptedQueuingSystem P ℱ μ lam route coin gap) (t : ℕ) :
    Indep ((ℱ t ⊔ MeasurableSpace.comap (route t) inferInstance) ⊔
        MeasurableSpace.comap (coin t) inferInstance)
      (MeasurableSpace.comap (gap t) inferInstance) P := by
  have hm₁ : ℱ t ⊔ MeasurableSpace.comap (route t) inferInstance ≤ mΩ :=
    sup_le (ℱ.le t) (((hsys.route_meas t).mono (ℱ.le (t + 1)) le_rfl).comap_le)
  have hcoin_m : Measurable[mΩ] (coin t) := (hsys.coin_meas t).mono (ℱ.le (t + 1)) le_rfl
  have hgap_m : Measurable[mΩ] (gap t) := (hsys.gap_meas t).mono (ℱ.le (t + 1)) le_rfl
  exact indep_sup_of_indep_prod_hasLaw hcoin_m hgap_m hm₁ (hsys.step_indep t) (hsys.step_law t)

omit [IsProbabilityMeasure P] in
theorem hasLaw_coin_of_isAdapted
    (hsys : IsAdaptedQueuingSystem P ℱ μ lam route coin gap) (t : ℕ) :
    HasLaw (coin t) (coinMeasure μ) P := by
  change HasLaw (Prod.fst ∘ fun ω ↦ (coin t ω, gap t ω)) (coinMeasure μ) P
  exact measurePreserving_fst.hasLaw.comp (hsys.step_law t)

omit [IsProbabilityMeasure P] in
theorem hasLaw_gap_of_isAdapted
    (hsys : IsAdaptedQueuingSystem P ℱ μ lam route coin gap) (t : ℕ) :
    HasLaw (gap t) (gapMeasure lam) P := by
  change HasLaw (Prod.snd ∘ fun ω ↦ (coin t ω, gap t ω)) (gapMeasure lam) P
  exact measurePreserving_snd.hasLaw.comp (hsys.step_law t)

omit [IsProbabilityMeasure P] in
theorem hasLaw_gap_coord_of_isAdapted
    (hsys : IsAdaptedQueuingSystem P ℱ μ lam route coin gap) (t : ℕ) (i : Fin n) :
    HasLaw (fun ω ↦ gap t ω i)
      (shiftedGeometricMeasure (Set.projIcc 0 1 zero_le_one (lam i))) P := by
  change HasLaw ((Function.eval i) ∘ gap t) _ P
  exact (measurePreserving_eval
    (fun k : Fin n ↦ shiftedGeometricMeasure (Set.projIcc 0 1 zero_le_one (lam k))) i).hasLaw.comp
    (by simpa only [gapMeasure_def] using hasLaw_gap_of_isAdapted hsys t)

theorem indep_gap_coord_of_isAdapted
    (hsys : IsAdaptedQueuingSystem P ℱ μ lam route coin gap) (t : ℕ) (i : Fin n) :
    Indep ((ℱ t ⊔ MeasurableSpace.comap (route t) inferInstance) ⊔
        MeasurableSpace.comap (coin t) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ gap t ω i) inferInstance) P := by
  have hle : MeasurableSpace.comap (fun ω ↦ gap t ω i) inferInstance ≤
      MeasurableSpace.comap (gap t) inferInstance := by
    rw [show (fun ω ↦ gap t ω i) = (fun f : Fin n → ℕ ↦ f i) ∘ gap t from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply i).comap_le
  exact indep_of_indep_of_le_right (indep_gap_of_isAdapted hsys t) hle

omit [IsProbabilityMeasure P] in
theorem indep_coin_of_isAdapted
    (hsys : IsAdaptedQueuingSystem P ℱ μ lam route coin gap) (t : ℕ) :
    Indep (ℱ t ⊔ MeasurableSpace.comap (route t) inferInstance)
      (MeasurableSpace.comap (coin t) inferInstance) P := by
  have hle : MeasurableSpace.comap (coin t) inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (coin t ω, gap t ω)) inferInstance := by
    rw [show coin t = Prod.fst ∘ (fun ω ↦ (coin t ω, gap t ω)) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  exact indep_of_indep_of_le_right (hsys.step_indep t) hle

private lemma projIcc_ne_zero_of_pos' {x : ℝ} (hx : 0 < x) :
    Set.projIcc 0 1 zero_le_one x ≠ 0 := by
  intro h; have hval : (Set.projIcc 0 1 zero_le_one x : ℝ) = 0 := congrArg Subtype.val h
  rw [Set.coe_projIcc] at hval
  linarith [lt_max_of_lt_right (b := (0 : ℝ)) (lt_min zero_lt_one hx)]

private lemma coe_projIcc_eq_self' {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    (Set.projIcc 0 1 zero_le_one x : ℝ) = x :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hx₀, hx₁⟩)

omit [IsProbabilityMeasure P] in
private lemma measurableSet_evalTimestamp_ge_add
    (hsys : IsAdaptedQueuingSystem P ℱ μ lam route coin gap) (i : Fin n) (t k : ℕ) :
    MeasurableSet[ℱ t] {ω : Ω | (t : ℤ) + (k : ℤ) ≤ evalTimestamp 0 route coin gap t ω i} :=
  @measurableSet_ts_ge_of_meas Ω (ℱ t) ((t : ℤ) + (k : ℤ)) _
    (measurable_evalTimestamp_coord_adapted hsys t i)

omit [IsProbabilityMeasure P] in
theorem measurableSet_stepCleared_eq_one_sup
    (hsys : IsAdaptedQueuingSystem P ℱ μ lam route coin gap) (t : ℕ) (i : Fin n) :
    MeasurableSet[(ℱ t ⊔ MeasurableSpace.comap (route t) inferInstance) ⊔
        MeasurableSpace.comap (coin t) inferInstance]
      {ω : Ω | stepCleared t (evalTimestamp 0 route coin gap t ω)
        (route t ω) (coin t ω) i = 1} := by
  have hts : Measurable[(ℱ t ⊔ MeasurableSpace.comap (route t) inferInstance) ⊔
      MeasurableSpace.comap (coin t) inferInstance] (evalTimestamp 0 route coin gap t) :=
    (measurable_evalTimestamp_adapted hsys t).mono (le_trans le_sup_left le_sup_left) le_rfl
  have hr : Measurable[(ℱ t ⊔ MeasurableSpace.comap (route t) inferInstance) ⊔
      MeasurableSpace.comap (coin t) inferInstance] (route t) :=
    @Measurable.of_comap_le Ω (Fin n → Fin m) _ _ (route t) (le_trans le_sup_right le_sup_left)
  have hc : Measurable[(ℱ t ⊔ MeasurableSpace.comap (route t) inferInstance) ⊔
      MeasurableSpace.comap (coin t) inferInstance] (coin t) :=
    @Measurable.of_comap_le Ω (Fin m → Bool) _ _ (coin t) le_sup_right
  exact @measurableSet_stepCleared_eq_one_of_meas n m Ω
    ((ℱ t ⊔ MeasurableSpace.comap (route t) inferInstance) ⊔
      MeasurableSpace.comap (coin t) inferInstance)
    t (evalTimestamp 0 route coin gap t) (route t) (coin t) hts hr hc i

omit [IsProbabilityMeasure P] in
private lemma measurableSet_evalTimestamp_eq_sub
    (hsys : IsAdaptedQueuingSystem P ℱ μ lam route coin gap) (t : ℕ) (i : Fin n) (d₀ : ℕ) :
    MeasurableSet[ℱ t] {ω : Ω | (t : ℤ) - evalTimestamp 0 route coin gap t ω i = (d₀ : ℤ)} :=
  @measurableSet_sub_ts_eq_of_meas Ω (ℱ t) (t : ℤ) (d₀ : ℤ) _
    (measurable_evalTimestamp_coord_adapted hsys t i)

private lemma stepSup_le {m₁ m₂ m₃ : MeasurableSpace Ω} (h1 : m₁ ≤ mΩ) (h2 : m₂ ≤ mΩ)
    (h3 : m₃ ≤ mΩ) : (m₁ ⊔ m₂) ⊔ m₃ ≤ mΩ := sup_le (sup_le h1 h2) h3

omit mΩ in
private lemma measurableSet_stepSup_of_base {m₁ m₂ m₃ : MeasurableSpace Ω} {S : Set Ω}
    (hS : MeasurableSet[m₁] S) : MeasurableSet[(m₁ ⊔ m₂) ⊔ m₃] S :=
  (le_trans (le_sup_left : m₁ ≤ m₁ ⊔ m₂) le_sup_left) S hS

omit mΩ in
private lemma measurableSet_stepSup_inter {m₁ m₂ m₃ : MeasurableSpace Ω} {S T : Set Ω}
    (hS : MeasurableSet[(m₁ ⊔ m₂) ⊔ m₃] S) (hT : MeasurableSet[(m₁ ⊔ m₂) ⊔ m₃] T) :
    MeasurableSet[(m₁ ⊔ m₂) ⊔ m₃] (S ∩ T) :=
  @MeasurableSet.inter Ω ((m₁ ⊔ m₂) ⊔ m₃) S T hS hT

omit mΩ in
private lemma measurableSet_stepSup_compl {m₁ m₂ m₃ : MeasurableSpace Ω} {S : Set Ω}
    (hS : MeasurableSet[(m₁ ⊔ m₂) ⊔ m₃] S) :
    MeasurableSet[(m₁ ⊔ m₂) ⊔ m₃] Sᶜ :=
  @MeasurableSet.compl Ω S ((m₁ ⊔ m₂) ⊔ m₃) hS

/-- Exact memorylessness of future-arrival overshoot for any adapted queuing system:
`P.real {k + 1 ≤ evalOvershoot t ω i} = (1 - lam i) * P.real {k ≤ evalOvershoot t ω i}` for
every `t : ℕ` and `k ≥ 1`. -/
theorem evalOvershoot_tail_eq_mul_of_isAdapted
    (hsys : IsAdaptedQueuingSystem P ℱ μ lam route coin gap)
    {i : Fin n} (hlam_pos : 0 < lam i) (hlam_le : lam i ≤ 1) :
    ∀ (t k : ℕ), 1 ≤ k →
      P.real {ω | ((k + 1 : ℕ) : ℝ) ≤ evalOvershoot 0 route coin gap t ω i} =
        (1 - lam i) * P.real {ω | ((k : ℕ) : ℝ) ≤ evalOvershoot 0 route coin gap t ω i} := by
  let A : ℕ → ℕ → Set Ω := fun t k ↦ {ω | (t : ℤ) + (k : ℤ) ≤ evalTimestamp 0 route coin gap t ω i}
  have hA_eq : ∀ t (k : ℕ), 1 ≤ k →
      {ω : Ω | ((k : ℕ) : ℝ) ≤ evalOvershoot 0 route coin gap t ω i} = A t k := fun t k hk ↦ by
    ext ω; simp only [A, mem_ofPred, evalOvershoot_def]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    constructor
    · intro h
      have h1 : (k : ℝ) ≤ (evalTimestamp 0 route coin gap t ω i : ℝ) - (t : ℝ) := by
        rcases le_max_iff.mp h with h0 | h1; · linarith
        · exact h1
      exact_mod_cast (by linarith : (t : ℝ) + (k : ℝ) ≤ (evalTimestamp 0 route coin gap t ω i : ℝ))
    · intro h
      have h1 : (t : ℝ) + (k : ℝ) ≤ (evalTimestamp 0 route coin gap t ω i : ℝ) := by
        exact_mod_cast h
      exact le_max_of_le_right (by linarith)
  have hmain : ∀ t (k : ℕ), 1 ≤ k → P.real (A t (k + 1)) = (1 - lam i) * P.real (A t k) := by
    intro t
    induction t with
    | zero =>
      intro k hk
      have h0 : ∀ m : ℕ, 1 ≤ m → A 0 m = ∅ := fun m hm ↦
        Set.eq_empty_of_forall_notMem fun ω hω ↦ by
          simp only [A, mem_ofPred, evalTimestamp_zero, Pi.zero_apply] at hω; omega
      rw [h0 (k + 1) (by omega), h0 k hk, measureReal_empty, mul_zero]
    | succ t ih =>
      intro k hk
      have hℋ_le : (ℱ t ⊔ MeasurableSpace.comap (route t) inferInstance) ⊔
          MeasurableSpace.comap (coin t) inferInstance ≤ mΩ :=
        stepSup_le (ℱ.le t) (((hsys.route_meas t).mono (ℱ.le (t + 1)) le_rfl).comap_le)
          (((hsys.coin_meas t).mono (ℱ.le (t + 1)) le_rfl).comap_le)
      have hA1_ℋ : MeasurableSet[(ℱ t ⊔ MeasurableSpace.comap (route t) inferInstance) ⊔
          MeasurableSpace.comap (coin t) inferInstance] (A t 1) :=
        measurableSet_stepSup_of_base (measurableSet_evalTimestamp_ge_add hsys i t 1)
      have hA1_mΩ : MeasurableSet[mΩ] (A t 1) := hℋ_le _ hA1_ℋ
      have hA_succ_mΩ : ∀ m : ℕ, MeasurableSet[mΩ] (A (t + 1) m) := fun m ↦
        (ℱ.le (t + 1)) _ (measurableSet_evalTimestamp_ge_add hsys i (t + 1) m)
      have hClr_ℋ : MeasurableSet[(ℱ t ⊔ MeasurableSpace.comap (route t) inferInstance) ⊔
          MeasurableSpace.comap (coin t) inferInstance]
          {ω | stepCleared t (evalTimestamp 0 route coin gap t ω)
            (route t ω) (coin t ω) i = 1} :=
        measurableSet_stepCleared_eq_one_sup hsys t i
      have hinter1 : ∀ m : ℕ, 1 ≤ m → A (t + 1) m ∩ A t 1 = A t (m + 1) := fun m hm ↦ by
        ext ω; simp only [A, mem_inter_iff, mem_ofPred]; constructor
        · rintro ⟨hm1, h1⟩
          have h0 : stepCleared t (evalTimestamp 0 route coin gap t ω)
              (route t ω) (coin t ω) i = 0 :=
            stepCleared_eq_zero_of_gt (by omega)
          rw [evalTimestamp_succ, h0, ite_eq_right_iff.mpr (by norm_num)] at hm1
          omega
        · intro hm2
          have h1 : (t : ℤ) + 1 ≤ evalTimestamp 0 route coin gap t ω i := by omega
          have h0 : stepCleared t (evalTimestamp 0 route coin gap t ω)
              (route t ω) (coin t ω) i = 0 :=
            stepCleared_eq_zero_of_gt (by omega)
          rw [evalTimestamp_succ, h0, ite_eq_right_iff.mpr (by norm_num)]
          exact ⟨by omega, h1⟩
      let C : ℕ → Set Ω := fun d₀ ↦
        (A t 1)ᶜ ∩
          {ω | stepCleared t (evalTimestamp 0 route coin gap t ω) (route t ω) (coin t ω) i = 1} ∩
          {ω | (t : ℤ) - evalTimestamp 0 route coin gap t ω i = (d₀ : ℤ)}
      have hC_ℋ : ∀ d₀ : ℕ, MeasurableSet[(ℱ t ⊔ MeasurableSpace.comap (route t) inferInstance) ⊔
          MeasurableSpace.comap (coin t) inferInstance] (C d₀) := fun d₀ ↦
        measurableSet_stepSup_inter
          (measurableSet_stepSup_inter (measurableSet_stepSup_compl hA1_ℋ) hClr_ℋ)
          (measurableSet_stepSup_of_base (measurableSet_evalTimestamp_eq_sub hsys t i d₀))
      have hC_mΩ : ∀ d₀ : ℕ, MeasurableSet[mΩ] (C d₀) := fun d₀ ↦ hℋ_le _ (hC_ℋ d₀)
      have hC_disj : Set.PairwiseDisjoint (Finset.range (t + 1)) C := by
        intro a _ b _ hab
        rw [Function.onFun, Set.disjoint_left]
        intro ω ha hb
        have h1 : (a : ℤ) = (b : ℤ) := ha.2.symm.trans hb.2
        exact hab (Int.ofNat.inj h1)
      have hCompl_eq : ∀ m : ℕ, 1 ≤ m →
          A (t + 1) m ∩ (A t 1)ᶜ =
            ⋃ d₀ ∈ Finset.range (t + 1), (C d₀ ∩ {ω | d₀ + m < gap t ω i}) := fun m hm ↦ by
        ext ω; simp only [A, C, mem_inter_iff, mem_compl_iff, mem_ofPred, mem_iUnion, exists_prop,
          Finset.mem_range]
        constructor
        · rintro ⟨hm1, hnot1⟩
          have hnot1_lt : evalTimestamp 0 route coin gap t ω i < (t : ℤ) + 1 := not_le.mp hnot1
          have hts_nn : 0 ≤ evalTimestamp 0 route coin gap t ω i :=
            evalTimestamp_nonneg route coin gap t ω i
          have hclr : stepCleared t (evalTimestamp 0 route coin gap t ω)
              (route t ω) (coin t ω) i = 1 := by
            by_contra hne
            have hts_eq : evalTimestamp 0 route coin gap (t + 1) ω i =
                evalTimestamp 0 route coin gap t ω i := by
              rw [evalTimestamp_succ, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hne)]
            omega
          have hts_eq : evalTimestamp 0 route coin gap (t + 1) ω i =
              evalTimestamp 0 route coin gap t ω i + (gap t ω i : ℤ) := by
            rw [evalTimestamp_succ, ite_eq_left_iff.mpr (fun hn ↦ absurd hclr hn)]
          let d₀ : ℕ := Int.toNat ((t : ℤ) - evalTimestamp 0 route coin gap t ω i)
          have hd₀_eq : (t : ℤ) - evalTimestamp 0 route coin gap t ω i = (d₀ : ℤ) := by
            dsimp only [d₀]; exact (Int.toNat_of_nonneg (by omega)).symm
          refine ⟨d₀, by omega, ⟨⟨hnot1, hclr⟩, hd₀_eq⟩, ?_⟩
          rw [hts_eq] at hm1
          omega
        · rintro ⟨d₀, _, ⟨⟨hnot1, hclr⟩, hd₀_eq⟩, hgap⟩
          have hnot1_lt : evalTimestamp 0 route coin gap t ω i < (t : ℤ) + 1 := not_le.mp hnot1
          have hts_eq : evalTimestamp 0 route coin gap (t + 1) ω i =
              evalTimestamp 0 route coin gap t ω i + (gap t ω i : ℤ) := by
            rw [evalTimestamp_succ, ite_eq_left_iff.mpr (fun hn ↦ absurd hclr hn)]
          rw [hts_eq]
          exact ⟨by omega, hnot1⟩
      have hgap_tail : ∀ d₀ (m : ℕ),
          P.real (C d₀ ∩ {ω | d₀ + m < gap t ω i}) =
            P.real (C d₀) * (1 - lam i) ^ (d₀ + m) := fun d₀ m ↦ by
        have hind_gap := indep_gap_coord_of_isAdapted hsys t i
        have hgap_m : MeasurableSet[MeasurableSpace.comap (fun ω ↦ gap t ω i) inferInstance]
            {ω | d₀ + m < gap t ω i} :=
          ⟨Set.Ioi (d₀ + m), measurableSet_Ioi, rfl⟩
        have hmul := (ProbabilityTheory.Indep_iff _ _ P).mp hind_gap (C d₀)
          {ω | d₀ + m < gap t ω i} (hC_ℋ d₀) hgap_m
        have hP_gap : P.real {ω | d₀ + m < gap t ω i} = (1 - lam i) ^ (d₀ + m) := by
          have hm_gap : Measurable[mΩ] (fun ω ↦ gap t ω i) :=
            (@measurable_pi_eval_of_meas (Fin n) ℕ Ω mΩ _ (gap t)
              ((hsys.gap_meas t).mono (ℱ.le (t + 1)) le_rfl) i)
          have hpre : {ω | d₀ + m < gap t ω i} = (fun ω ↦ gap t ω i) ⁻¹' Set.Ioi (d₀ + m) := rfl
          rw [measureReal_def, hpre, ← Measure.map_apply (μ := P) hm_gap measurableSet_Ioi,
            (hasLaw_gap_coord_of_isAdapted hsys t i).map_eq, ← measureReal_def,
            shiftedGeometricMeasure_real_Ioi (projIcc_ne_zero_of_pos' hlam_pos),
            coe_projIcc_eq_self' hlam_pos.le hlam_le]
        rw [measureReal_def, hmul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
          hP_gap]
      have hcompl_rel : P.real (A (t + 1) (k + 1) ∩ (A t 1)ᶜ) =
          (1 - lam i) * P.real (A (t + 1) k ∩ (A t 1)ᶜ) := by
        have hm_gap : ∀ d₀ m, MeasurableSet[mΩ] (C d₀ ∩ {ω | d₀ + m < gap t ω i}) := fun d₀ m ↦
          (hC_mΩ d₀).inter ((@measurable_pi_eval_of_meas (Fin n) ℕ Ω mΩ _ (gap t)
            ((hsys.gap_meas t).mono (ℱ.le (t + 1)) le_rfl) i) measurableSet_Ioi)
        have hdisj_m : ∀ m, PairwiseDisjoint (Finset.range (t + 1))
            (fun d₀ ↦ C d₀ ∩ {ω | d₀ + m < gap t ω i}) := fun m a ha b hb hab ↦
          (hC_disj ha hb hab).mono Set.inter_subset_left Set.inter_subset_left
        rw [hCompl_eq (k + 1) (by omega), hCompl_eq k hk,
          measureReal_biUnion_finset (hdisj_m (k + 1)) (fun d₀ _ ↦ hm_gap d₀ (k + 1)),
          measureReal_biUnion_finset (hdisj_m k) (fun d₀ _ ↦ hm_gap d₀ k),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun d₀ _ ↦ ?_
        rw [hgap_tail d₀ (k + 1), hgap_tail d₀ k, show d₀ + (k + 1) = (d₀ + k) + 1 by omega,
          pow_succ]
        ring
      have hsplit : ∀ m : ℕ, P.real (A (t + 1) m) =
          P.real (A (t + 1) m ∩ A t 1) + P.real (A (t + 1) m ∩ (A t 1)ᶜ) := fun m ↦ by
        rw [← measureReal_union (μ := P)
          (Disjoint.mono Set.inter_subset_right Set.inter_subset_right disjoint_compl_right)
          ((hA_succ_mΩ m).inter hA1_mΩ.compl)]
        congr 1; exact (Set.inter_union_compl (A (t + 1) m) (A t 1)).symm
      rw [hsplit (k + 1), hsplit k, hinter1 (k + 1) (by omega), hinter1 k hk, ih (k + 1) (by omega),
        hcompl_rel]
      ring
  intro t k hk
  rw [hA_eq t (k + 1) (by omega), hA_eq t k hk]
  exact hmain t k hk

/-- Uniform geometric tail bound on `evalOvershoot 0 route coin gap t ω i` for any adapted
queuing system (`0 < lam i ≤ 1`). -/
theorem measureReal_evalOvershoot_ge_le
    (hsys : IsAdaptedQueuingSystem P ℱ μ lam route coin gap)
    {i : Fin n} (hlam_pos : 0 < lam i) (hlam_le : lam i ≤ 1) (t : ℕ) :
    ∀ k : ℕ, 1 ≤ k →
      P.real {ω | (k : ℝ) ≤ evalOvershoot 0 route coin gap t ω i} ≤ (1 - lam i) ^ (k - 1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp only [Nat.sub_self, pow_zero]; exact measureReal_le_one
  | succ k hk ih =>
    rw [evalOvershoot_tail_eq_mul_of_isAdapted hsys hlam_pos hlam_le t k hk,
      show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ']
    exact mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hlam_le)

/-- Uniform exponential tail bound on `evalOvershoot 0 route coin gap t ω i` for any adapted
queuing system (`0 < lam i ≤ 1`, `0 ≤ x`). -/
theorem measureReal_evalOvershoot_gt_le_exp
    (hsys : IsAdaptedQueuingSystem P ℱ μ lam route coin gap)
    {i : Fin n} (hlam_pos : 0 < lam i) (hlam_le : lam i ≤ 1) (t : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | x < evalOvershoot 0 route coin gap t ω i} ≤
      Real.exp (-lam i * (Nat.floor x : ℝ)) := by
  let k : ℕ := Nat.floor x + 1
  have hsub : {ω : Ω | x < evalOvershoot 0 route coin gap t ω i} ⊆
      {ω : Ω | (k : ℝ) ≤ evalOvershoot 0 route coin gap t ω i} := by
    intro ω hω
    change x < evalOvershoot 0 route coin gap t ω i at hω
    change (k : ℝ) ≤ evalOvershoot 0 route coin gap t ω i
    rw [evalOvershoot_def] at hω ⊢
    have h1 : x < (evalTimestamp 0 route coin gap t ω i : ℝ) - (t : ℝ) := by
      rcases lt_max_iff.mp hω with h0 | h1; · linarith
      · exact h1
    have h2 : (Nat.floor x : ℤ) < evalTimestamp 0 route coin gap t ω i - (t : ℤ) := by
      exact_mod_cast ((Nat.floor_le hx).trans_lt h1)
    have h3 : (k : ℤ) ≤ evalTimestamp 0 route coin gap t ω i - (t : ℤ) := by
      dsimp only [k]; omega
    exact le_max_of_le_right (by exact_mod_cast h3)
  have hgeom := measureReal_evalOvershoot_ge_le hsys hlam_pos hlam_le t k (by omega)
  have hexp : (1 - lam i) ^ Nat.floor x ≤ Real.exp (-lam i * (Nat.floor x : ℝ)) := by
    have h1 : 1 - lam i ≤ Real.exp (-lam i) := by linarith [Real.add_one_le_exp (-lam i)]
    calc (1 - lam i) ^ Nat.floor x
        ≤ (Real.exp (-lam i)) ^ Nat.floor x := pow_le_pow_left₀ (sub_nonneg.mpr hlam_le) h1 _
      _ = Real.exp (-lam i * (Nat.floor x : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  refine (measureReal_mono hsub (measure_ne_top P _)).trans (hgeom.trans ?_)
  simpa only [k, Nat.add_sub_cancel] using hexp

private lemma summable_rpow_mul_exp_neg' {a : ℝ} (ha : 0 < a) (r : ℝ) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ r * Real.exp (-a * (k : ℝ))) := by
  let q : ℕ := Nat.ceil r
  let C : ℝ := (q.factorial : ℝ) / (a / 2) ^ q * Real.exp (a / 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (Real.exp_nonneg (-(a / 2)))
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left C)
  have hrpow_le : ((k + 1 : ℕ) : ℝ) ^ r ≤ ((k + 1 : ℕ) : ℝ) ^ q := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos k) (Nat.le_ceil r)
  have hfact := Real.pow_div_factorial_le_exp ((a / 2) * ((k + 1 : ℕ) : ℝ)) (by positivity) q
  rw [mul_pow, mul_div_assoc] at hfact
  have haq_pos : 0 < (a / 2) ^ q := pow_pos (by positivity) q
  have hfact_pos : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
  have hpow_le : ((k + 1 : ℕ) : ℝ) ^ q ≤
      ((q.factorial : ℝ) / (a / 2) ^ q) * Real.exp ((a / 2) * ((k + 1 : ℕ) : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hfact (div_nonneg hfact_pos.le haq_pos.le)
    have hlhs : ((q.factorial : ℝ) / (a / 2) ^ q) *
        ((a / 2) ^ q * (((k + 1 : ℕ) : ℝ) ^ q / (q.factorial : ℝ))) = ((k + 1 : ℕ) : ℝ) ^ q := by
      field_simp [haq_pos.ne', hfact_pos.ne']
    linarith
  have hexp_eq : Real.exp ((a / 2) * ((k + 1 : ℕ) : ℝ)) * Real.exp (-a * (k : ℝ)) =
      Real.exp (a / 2) * (Real.exp (-(a / 2))) ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  calc ((k + 1 : ℕ) : ℝ) ^ r * Real.exp (-a * (k : ℝ))
      ≤ ((k + 1 : ℕ) : ℝ) ^ q * Real.exp (-a * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hrpow_le (Real.exp_nonneg _)
    _ ≤ (((q.factorial : ℝ) / (a / 2) ^ q) * Real.exp ((a / 2) * ((k + 1 : ℕ) : ℝ))) *
          Real.exp (-a * (k : ℝ)) := mul_le_mul_of_nonneg_right hpow_le (Real.exp_nonneg _)
    _ = C * (Real.exp (-(a / 2))) ^ k := by dsimp only [C]; rw [mul_assoc, hexp_eq]; ring

/-- Uniform `L^r` integrability and moment bound for `evalOvershoot 0 route coin gap t ω i`
across all `t : ℕ` on any adapted queuing system (`0 < lam i ≤ 1`, `0 ≤ r`). -/
theorem exists_uniform_rpow_moment_bound_evalOvershoot
    (hsys : IsAdaptedQueuingSystem P ℱ μ lam route coin gap)
    {i : Fin n} (hlam_pos : 0 < lam i) (hlam_le : lam i ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C > 0, ∀ t : ℕ,
      Integrable (fun ω ↦ (evalOvershoot 0 route coin gap t ω i) ^ r) P ∧
        ∫ ω, (evalOvershoot 0 route coin gap t ω i) ^ r ∂P ≤ C := by
  let S_val : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ r * Real.exp (-lam i * (k : ℝ))
  have hsum := summable_rpow_mul_exp_neg' hlam_pos r
  have hS_nn : 0 ≤ S_val := tsum_nonneg fun _ ↦ by positivity
  refine ⟨S_val + 1, by linarith, fun t ↦ ?_⟩
  let X : Ω → ℝ := fun ω ↦ evalOvershoot 0 route coin gap t ω i
  have hX_meas : Measurable X :=
    (measurable_evalOvershoot_coord_adapted hsys t i).mono (ℱ.le t) le_rfl
  let A : ℕ → Set Ω := fun k ↦
    if k = 0 then {ω | X ω ≤ 1} else {ω | (k : ℝ) < X ω ∧ X ω ≤ ((k + 1 : ℕ) : ℝ)}
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦ by
    dsimp only [A]; split_ifs
    · exact measurableSet_le hX_meas measurable_const
    · exact (measurableSet_lt measurable_const hX_meas).inter
        (measurableSet_le hX_meas measurable_const)
  have hptw : ∀ ω, ENNReal.ofReal ((X ω) ^ r) ≤
      ∑' k : ℕ, (A k).indicator (fun _ ↦ ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ r)) ω := fun ω ↦ by
    let c : ℕ := Nat.ceil (X ω)
    by_cases hc : c ≤ 1
    · have hle1 : X ω ≤ 1 := (Nat.le_ceil (X ω)).trans (by exact_mod_cast hc)
      have hmem : ω ∈ A 0 := by simpa [A] using hle1
      have hpow : (X ω) ^ r ≤ ((0 + 1 : ℕ) : ℝ) ^ r := by
        simpa using Real.rpow_le_rpow (evalOvershoot_nonneg 0 route coin gap t ω i) hle1 hr
      calc ENNReal.ofReal ((X ω) ^ r) ≤ ENNReal.ofReal (((0 + 1 : ℕ) : ℝ) ^ r) :=
            ENNReal.ofReal_le_ofReal hpow
        _ = (A 0).indicator (fun _ ↦ ENNReal.ofReal (((0 + 1 : ℕ) : ℝ) ^ r)) ω :=
            (Set.indicator_of_mem hmem (fun _ ↦ ENNReal.ofReal (((0 + 1 : ℕ) : ℝ) ^ r))).symm
        _ ≤ ∑' k : ℕ, (A k).indicator (fun _ ↦ ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ r)) ω :=
            le_tsum (fun k ↦ (A k).indicator (fun _ ↦ ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ r)) ω) 0
    · let k : ℕ := c - 1
      have hk_ne : k ≠ 0 := by omega
      have hlt : (k : ℝ) < X ω := by
        by_contra hle; push Not at hle; have := Nat.ceil_le.mpr hle; omega
      have hle : X ω ≤ ((k + 1 : ℕ) : ℝ) := by rw [show k + 1 = c by omega]; exact Nat.le_ceil (X ω)
      have hmem : ω ∈ A k := by
        simp only [A, ite_eq_right_iff.mpr fun h ↦ absurd h hk_ne, mem_ofPred]; exact ⟨hlt, hle⟩
      calc ENNReal.ofReal ((X ω) ^ r) ≤ ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ r) :=
            ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow (evalOvershoot_nonneg 0 route coin gap t ω i) hle hr)
        _ = (A k).indicator (fun _ ↦ ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ r)) ω :=
            (Set.indicator_of_mem hmem (fun _ ↦ ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ r))).symm
        _ ≤ ∑' k : ℕ, (A k).indicator (fun _ ↦ ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ r)) ω :=
            le_tsum (fun k ↦ (A k).indicator (fun _ ↦ ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ r)) ω) k
  have hP_Ak : ∀ k : ℕ, P (A k) ≤ ENNReal.ofReal (Real.exp (-lam i * (k : ℝ))) := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; exact prob_le_one.trans (by simp)
    · have hsub : A k ⊆ {ω | (k : ℝ) < X ω} := fun ω hω ↦ by
        simp only [A, ite_eq_right_iff.mpr fun h ↦ absurd h hk, mem_ofPred] at hω; exact hω.1
      have hfl : Nat.floor (k : ℝ) = k := Nat.floor_natCast k
      calc P (A k) ≤ P {ω | (k : ℝ) < X ω} := measure_mono hsub
        _ = ENNReal.ofReal (P.real {ω | (k : ℝ) < X ω}) :=
            (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
        _ ≤ ENNReal.ofReal (Real.exp (-lam i * (k : ℝ))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            simpa only [hfl] using
              measureReal_evalOvershoot_gt_le_exp hsys hlam_pos hlam_le t (Nat.cast_nonneg k)
  have hle_lint : ∫⁻ ω, ENNReal.ofReal ((X ω) ^ r) ∂P ≤ ENNReal.ofReal S_val := by
    calc ∫⁻ ω, ENNReal.ofReal ((X ω) ^ r) ∂P
        ≤ ∫⁻ ω, ∑' k : ℕ, (A k).indicator
            (fun _ ↦ ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ r)) ω ∂P := lintegral_mono hptw
      _ = ∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ r) * P (A k) := by
          rw [lintegral_tsum fun k ↦ (measurable_const.indicator (hA_meas k)).aemeasurable]
          exact tsum_congr fun k ↦ by
            rw [lintegral_indicator (hA_meas k), setLIntegral_const]
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ r) *
            ENNReal.ofReal (Real.exp (-lam i * (k : ℝ))) :=
          tsum_le_tsum fun k ↦ mul_le_mul_of_nonneg_left (hP_Ak k) zero_le
      _ = ENNReal.ofReal S_val := by
          rw [tsum_congr fun k ↦ (ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) r)).symm]
          exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum).symm
  have hint : Integrable (fun ω ↦ (X ω) ^ r) P := by
    refine ⟨(hX_meas.pow_const r).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun ω ↦ ‖(X ω) ^ r‖ₑ) = fun ω ↦ ENNReal.ofReal ((X ω) ^ r) := by
      ext ω; rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (evalOvershoot_nonneg _ _ _ _ _ _ _) r)]
    rw [heq]; exact hle_lint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hnn : ∀ ω, 0 ≤ (X ω) ^ r := fun ω ↦
    Real.rpow_nonneg (evalOvershoot_nonneg 0 route coin gap t ω i) r
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)] at hle_lint
  linarith [(ENNReal.ofReal_le_ofReal_iff hS_nn).mp hle_lint]

end AdaptedProperties

end Papers.arxiv_2011_10205
