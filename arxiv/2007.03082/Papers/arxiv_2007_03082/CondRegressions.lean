module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Włodzimierz Bryc, Jacek Wesołowski,
   Agnieszka Zięba, "Flows in near algebras with applications to harnesses", arXiv:2007.03082,
   https://arxiv.org/abs/2007.03082, DOI: https://doi.org/10.4064/cm8549-1-2022. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.MeasureTheory.Function.AEEqFun
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Past-Future Conditioning, Harnesses, and Linear Regressions

Foundational probabilistic framework for Section 4 (`main.tex` lines 1092--1150) of
Bryc--Wesołowski--Zięba (*Flows in near algebras with applications to harnesses*,
`arXiv:2007.03082v3`):

1. **Past-future and past `σ`-algebras (Eq. (4.1))**:
   `pastFutureSigma X r u` (`σ{X_t : t ∈ [0, r] ∪ [u, ∞)}`),
   `pastSigma X t` (`σ{X_s : s ∈ [0, t]}`), ambient null completion `nullCompleteSigma`,
   invariance of conditional expectations under `nullCompleteSigma` via
   `TauCeti.MeasureTheory.condExp_ae_eq_of_forall_exists_ae_eq`, bridge to
   `MeasureTheory.Filtration.ambientNullAugmentation`, and monotonicity/measurability API.
2. **`L²` product integrability and pull-out / tower calculus**:
   `memLp_two_mul_of_memLp_two`, `integrable_mul_of_memLp_two`,
   `condExp_mul_pastFutureSigma_pullOut`, `condExp_mul_pastFutureSigma_right_pullOut`,
   `condExp_mul_pastSigma_pullOut`, `condExp_mul_pastSigma_pastFutureSigma_right_pullOut`,
   `condExp_pastSigma_tower`, `condExp_pastFutureSigma_tower_left`, and
   `condExp_pastFutureSigma_tower_right`.
3. **Canonical process predicates and almost-everywhere linear independence**:
   `IsHarness` (Eqs. (4.1)--(4.2)), `isHarness_iff_nullComplete`,
   `IsStandardQuadraticHarness` (Eq. (4.22)),
   `isStandardQuadraticHarness_iff_nullComplete`, and `AELinearIndep` with
   `aeLinearIndep_iff_linearIndependent_aeeqFun` and coefficient-extraction lemmas
   `AELinearIndep.eq_of_ae_eq`, `aeLinearIndep₂_eq`, `aeLinearIndep₃_eq`, and
   `aeLinearIndep₆_eq`.
4. **Harness martingale theorem (Eq. (4.6)) and non-vacuity witness**:
   `IsHarness.ae_eq_zero_at_zero` and `IsHarness.condExp_pastSigma_ae_eq_self` showing that a
   square-integrable harness with `E[X_t²] = t` is a martingale (`P[X_t | pastSigma X s] =ᵐ X_s`
   for `0 ≤ s ≤ t`), plus concrete corollaries for `IsStandardQuadraticHarness` and a nontrivial
   `Fin 2` Rademacher witness `exists_nontrivial_isHarness_and_aeLinearIndep`.

## Main declarations

- `pastFutureSigma`, `pastFutureSigma_def`, `pastSigma`, `pastSigma_def`, `pastFiltration`,
  `pastFutureSigma_le`, `pastSigma_le`, `pastSigma_mono`, `pastFutureSigma_mono`,
  `pastSigma_le_pastFutureSigma`, `measurable_eval_pastFutureSigma`, `measurable_eval_pastSigma`,
  `nullCompleteSigma`, `nullCompleteSigma_def`, `measurableSet_nullCompleteSigma_iff`,
  `nullCompleteSigma_le`, `le_nullCompleteSigma`, `measurableSet_nullCompleteSigma_of_null`,
  `nullCompleteSigma_mono`, `nullCompleteSigma_pastFiltration_eq`,
  `condExp_nullCompleteSigma_ae_eq`, `condExp_nullCompleteSigma_pastFutureSigma_ae_eq`,
  `condExp_nullCompleteSigma_pastSigma_ae_eq`
- `memLp_two_mul_of_memLp_two`, `integrable_mul_of_memLp_two`,
  `condExp_mul_pastFutureSigma_pullOut`, `condExp_mul_pastFutureSigma_right_pullOut`,
  `condExp_mul_pastSigma_pullOut`, `condExp_mul_pastSigma_pastFutureSigma_right_pullOut`,
  `condExp_pastSigma_tower`, `condExp_pastFutureSigma_tower_left`,
  `condExp_pastFutureSigma_tower_right`
- `IsHarness`, `isHarness_def`, `isHarness_iff`, `isHarness_iff_nullComplete`,
  `IsStandardQuadraticHarness`, `isStandardQuadraticHarness_def`,
  `isStandardQuadraticHarness_iff`, `isStandardQuadraticHarness_iff_nullComplete`,
  `AELinearIndep`, `aeLinearIndep_def`, `aeLinearIndep_iff`,
  `aeLinearIndep_iff_linearIndependent_aeeqFun`, `AELinearIndep.eq_of_ae_eq`,
  `aeLinearIndep₂_eq`, `aeLinearIndep₃_eq`, `aeLinearIndep₆_eq`
- `IsHarness.ae_eq_zero_at_zero`, `IsHarness.condExp_pastSigma_ae_eq_self`,
  `IsStandardQuadraticHarness.ae_eq_zero_at_zero`,
  `IsStandardQuadraticHarness.condExp_pastSigma_ae_eq_self`,
  `exists_nontrivial_isHarness_and_aeLinearIndep`

## Source correspondence

- `main.tex` (Section 4):
  - Eqs. (4.1)--(4.2): `IsHarness`, `isHarness_iff_nullComplete`
  - Eq. (4.6): `IsHarness.condExp_pastSigma_ae_eq_self`
  - Eq. (4.22): `IsStandardQuadraticHarness`,
    `isStandardQuadraticHarness_iff_nullComplete`
  - Proposition 4.1, Theorem 4.2, Theorem 4.4:
    `AELinearIndep`, `AELinearIndep.eq_of_ae_eq`, `aeLinearIndep₂_eq`, `aeLinearIndep₃_eq`,
    `aeLinearIndep₆_eq`, `IsHarness.ae_eq_zero_at_zero`, and `pastFutureSigma` / `pastSigma`
    pull-out and tower calculus.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2007_03082

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

/-! ### 1. Past-future and past σ-algebras and ambient null completion -/

section SigmaAlgebras

/-- The two-sided past-future `σ`-algebra `σ{X_t : t ∈ [0, r] ∪ [u, ∞)}` generated by a real
stochastic process `X : ℝ → Ω → ℝ`. -/
@[instance_reducible]
def pastFutureSigma {Ω : Type*} (X : ℝ → Ω → ℝ) (r u : ℝ) : MeasurableSpace Ω :=
  ⨆ t ∈ {t : ℝ | (0 ≤ t ∧ t ≤ r) ∨ u ≤ t}, MeasurableSpace.comap (X t) (borel ℝ)

/-- Definitional formula for `pastFutureSigma`. -/
theorem pastFutureSigma_def {Ω : Type*} (X : ℝ → Ω → ℝ) (r u : ℝ) :
    pastFutureSigma X r u =
      ⨆ t ∈ {t : ℝ | (0 ≤ t ∧ t ≤ r) ∨ u ≤ t}, MeasurableSpace.comap (X t) (borel ℝ) :=
  rfl

/-- The natural past `σ`-algebra `σ{X_s : s ∈ [0, t]}` generated by a real stochastic process
`X : ℝ → Ω → ℝ`. -/
@[instance_reducible]
def pastSigma {Ω : Type*} (X : ℝ → Ω → ℝ) (t : ℝ) : MeasurableSpace Ω :=
  ⨆ s ∈ Set.Icc (0 : ℝ) t, MeasurableSpace.comap (X s) (borel ℝ)

/-- Definitional formula for `pastSigma`. -/
theorem pastSigma_def {Ω : Type*} (X : ℝ → Ω → ℝ) (t : ℝ) :
    pastSigma X t = ⨆ s ∈ Set.Icc (0 : ℝ) t, MeasurableSpace.comap (X s) (borel ℝ) :=
  rfl

/-- `pastFutureSigma X r u` is a sub-`σ`-algebra of the ambient `σ`-algebra when `0 ≤ u` and `X t`
is measurable for all `0 ≤ t`. -/
theorem pastFutureSigma_le {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    (hX : ∀ t : ℝ, 0 ≤ t → Measurable (X t)) {r u : ℝ} (hu : 0 ≤ u) :
    pastFutureSigma X r u ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun t ht ↦
    (hX t (ht.elim And.left (le_trans hu))).comap_le

/-- `pastSigma X t` is a sub-`σ`-algebra of the ambient `σ`-algebra whenever `X s` is measurable
for all `0 ≤ s`. -/
theorem pastSigma_le {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    (hX : ∀ s : ℝ, 0 ≤ s → Measurable (X s)) (t : ℝ) :
    pastSigma X t ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun s hs ↦ (hX s hs.1).comap_le

/-- Monotonicity of `pastSigma`: increasing `t` enlarges the past `σ`-algebra. -/
theorem pastSigma_mono {Ω : Type*} (X : ℝ → Ω → ℝ) {s t : ℝ} (hst : s ≤ t) :
    pastSigma X s ≤ pastSigma X t :=
  iSup₂_le fun r hr ↦ le_iSup₂_of_le r ⟨hr.1, hr.2.trans hst⟩ le_rfl

/-- Monotonicity of `pastFutureSigma`: increasing `r` and decreasing `u` enlarges
`pastFutureSigma`. -/
theorem pastFutureSigma_mono {Ω : Type*} (X : ℝ → Ω → ℝ) {r₁ r₂ u₁ u₂ : ℝ}
    (hr : r₁ ≤ r₂) (hu : u₂ ≤ u₁) :
    pastFutureSigma X r₁ u₁ ≤ pastFutureSigma X r₂ u₂ :=
  iSup₂_le fun t ht ↦
    le_iSup₂_of_le t (ht.elim (fun h ↦ Or.inl ⟨h.1, h.2.trans hr⟩) (fun h ↦ Or.inr (hu.trans h)))
      le_rfl

/-- Every past `σ`-algebra up to `s ≤ r` is contained in `pastFutureSigma X r u`. -/
theorem pastSigma_le_pastFutureSigma {Ω : Type*} (X : ℝ → Ω → ℝ) {s r : ℝ} (hsr : s ≤ r)
    (u : ℝ) :
    pastSigma X s ≤ pastFutureSigma X r u :=
  iSup₂_le fun t ht ↦ le_iSup₂_of_le t (Or.inl ⟨ht.1, ht.2.trans hsr⟩) le_rfl

/-- Evaluation `X t` is measurable with respect to `pastFutureSigma X r u` whenever
`(0 ≤ t ∧ t ≤ r) ∨ u ≤ t`. -/
theorem measurable_eval_pastFutureSigma {Ω : Type*} (X : ℝ → Ω → ℝ) {r u t : ℝ}
    (ht : (0 ≤ t ∧ t ≤ r) ∨ u ≤ t) :
    Measurable[pastFutureSigma X r u] (X t) :=
  (comap_measurable (X t)).mono (le_iSup₂_of_le t ht le_rfl) le_rfl

/-- Evaluation `X s` is measurable with respect to `pastSigma X t` whenever `0 ≤ s ≤ t`. -/
theorem measurable_eval_pastSigma {Ω : Type*} (X : ℝ → Ω → ℝ) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) :
    Measurable[pastSigma X t] (X s) :=
  (comap_measurable (X s)).mono (le_iSup₂_of_le s ⟨hs, hst⟩ le_rfl) le_rfl

/-- The natural past filtration `t ↦ pastSigma X t` on `[0, ∞)` for a measurable process `X`. -/
def pastFiltration {Ω : Type*} [m₀ : MeasurableSpace Ω] (X : ℝ → Ω → ℝ)
    (hX : ∀ t : ℝ, 0 ≤ t → Measurable (X t)) : Filtration ℝ≥0 m₀ where
  seq t := pastSigma X t
  mono' _ _ hst := pastSigma_mono X (NNReal.coe_le_coe.mpr hst)
  le' t := pastSigma_le hX t

end SigmaAlgebras

section NullCompletion

/-- Ambient null augmentation of a sub-`σ`-algebra `m` on `(Ω, m₀)` with respect to `P`:
events that are ambient-measurable and agree `P`-almost everywhere with an `m`-measurable event. -/
@[instance_reducible]
def nullCompleteSigma {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (m : MeasurableSpace Ω) (P : Measure[m₀] Ω) : MeasurableSpace Ω :=
  m₀ ⊓ eventuallyMeasurableSpace m (ae P)

/-- Definitional formula for `nullCompleteSigma`. -/
theorem nullCompleteSigma_def {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (m : MeasurableSpace Ω) (P : Measure[m₀] Ω) :
    nullCompleteSigma m P = m₀ ⊓ eventuallyMeasurableSpace m (ae P) :=
  rfl

/-- Membership characterization for `nullCompleteSigma`. -/
@[simp]
theorem measurableSet_nullCompleteSigma_iff {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (m : MeasurableSpace Ω) (P : Measure[m₀] Ω) (s : Set Ω) :
    MeasurableSet[nullCompleteSigma m P] s ↔
      MeasurableSet[m₀] s ∧ ∃ t, MeasurableSet[m] t ∧ s =ᵐ[P] t :=
  MeasurableSpace.measurableSet_inf.trans (and_congr_right fun _ ↦ Iff.rfl)

/-- `nullCompleteSigma m P` stays contained in the ambient `σ`-algebra `m₀`. -/
theorem nullCompleteSigma_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (m : MeasurableSpace Ω) (P : Measure[m₀] Ω) :
    nullCompleteSigma m P ≤ m₀ :=
  inf_le_left

/-- Every `m`-measurable set belongs to `nullCompleteSigma m P` when `m ≤ m₀`. -/
theorem le_nullCompleteSigma {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) (P : Measure[m₀] Ω) :
    m ≤ nullCompleteSigma m P :=
  le_inf hm le_eventuallyMeasurableSpace

/-- Every ambient-measurable `P`-null set belongs to `nullCompleteSigma m P`. -/
theorem measurableSet_nullCompleteSigma_of_null {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (m : MeasurableSpace Ω) (P : Measure[m₀] Ω)
    {s : Set Ω} (hs : MeasurableSet[m₀] s) (hP : P s = 0) :
    MeasurableSet[nullCompleteSigma m P] s :=
  (measurableSet_nullCompleteSigma_iff m P s).mpr
    ⟨hs, ∅, @MeasurableSet.empty Ω m, ae_eq_empty.mpr hP⟩

/-- Monotonicity of `nullCompleteSigma` in the underlying `σ`-algebra. -/
theorem nullCompleteSigma_mono {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {m₁ m₂ : MeasurableSpace Ω} (hm : m₁ ≤ m₂) (P : Measure[m₀] Ω) :
    nullCompleteSigma m₁ P ≤ nullCompleteSigma m₂ P :=
  inf_le_inf_left m₀ fun _ ⟨t, ht, hst⟩ ↦ ⟨t, hm t ht, hst⟩

/-- On the natural past filtration `pastFiltration X hX`, `TauCeti`'s `ambientNullAugmentation`
agrees pointwise with `nullCompleteSigma`. -/
theorem nullCompleteSigma_pastFiltration_eq {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (X : ℝ → Ω → ℝ) (hX : ∀ t : ℝ, 0 ≤ t → Measurable (X t))
    (P : Measure[m₀] Ω) (t : ℝ≥0) :
    (pastFiltration X hX).ambientNullAugmentation P t = nullCompleteSigma (pastSigma X t) P := by
  ext s
  rw [Filtration.measurableSet_ambientNullAugmentation_iff, measurableSet_nullCompleteSigma_iff]
  rfl

/-- Conditional expectation is almost-everywhere invariant under ambient null augmentation of any
sub-`σ`-algebra `m ≤ m₀`. -/
theorem condExp_nullCompleteSigma_ae_eq {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {P : Measure[m₀] Ω} {m : MeasurableSpace Ω} (hm : m ≤ m₀) (f : Ω → ℝ) :
    P[f | nullCompleteSigma m P] =ᵐ[P] P[f | m] :=
  TauCeti.MeasureTheory.condExp_ae_eq_of_forall_exists_ae_eq (le_nullCompleteSigma hm P)
    (nullCompleteSigma_le m P) fun s hs ↦ ((measurableSet_nullCompleteSigma_iff m P s).mp hs).2

/-- Conditional expectation given `pastFutureSigma X r u` is invariant under null completion when
`0 ≤ u`. -/
theorem condExp_nullCompleteSigma_pastFutureSigma_ae_eq {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {P : Measure[m₀] Ω} {X : ℝ → Ω → ℝ}
    (hX : ∀ t : ℝ, 0 ≤ t → Measurable (X t)) {r u : ℝ} (hu : 0 ≤ u) (f : Ω → ℝ) :
    P[f | nullCompleteSigma (pastFutureSigma X r u) P] =ᵐ[P] P[f | pastFutureSigma X r u] :=
  condExp_nullCompleteSigma_ae_eq (pastFutureSigma_le hX hu) f

/-- Conditional expectation given `pastSigma X t` is invariant under null completion. -/
theorem condExp_nullCompleteSigma_pastSigma_ae_eq {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {P : Measure[m₀] Ω} {X : ℝ → Ω → ℝ}
    (hX : ∀ s : ℝ, 0 ≤ s → Measurable (X s)) (t : ℝ) (f : Ω → ℝ) :
    P[f | nullCompleteSigma (pastSigma X t) P] =ᵐ[P] P[f | pastSigma X t] :=
  condExp_nullCompleteSigma_ae_eq (pastSigma_le hX t) f

end NullCompletion

/-! ### 2. L² product integrability, pull-out, and tower calculus -/

section CondExpCalculus

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Product of two `L²(P)` functions belongs to `L¹(P)` by Hölder's inequality. -/
theorem memLp_two_mul_of_memLp_two {P : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    MemLp (fun ω ↦ f ω * g ω) 1 P :=
  hf.fun_mul hg

/-- Product of two `L²(P)` functions is Bochner integrable with respect to `P`. -/
theorem integrable_mul_of_memLp_two {P : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ f ω * g ω) P :=
  memLp_one_iff_integrable.mp (memLp_two_mul_of_memLp_two hf hg)

/-- Tower property for `pastFutureSigma` in the left (past) time endpoint when `r ≤ s` and
`0 ≤ u`. -/
theorem condExp_pastFutureSigma_tower_left {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ → Ω → ℝ} (hX : ∀ t : ℝ, 0 ≤ t → Measurable (X t))
    {r s u : ℝ} (hrs : r ≤ s) (hu : 0 ≤ u) (f : Ω → ℝ) :
    P[P[f | pastFutureSigma X s u] | pastFutureSigma X r u] =ᵐ[P]
      P[f | pastFutureSigma X r u] :=
  condExp_condExp_of_le (pastFutureSigma_mono X hrs le_rfl) (pastFutureSigma_le hX hu)

/-- Tower property for `pastFutureSigma` in the right (future) time endpoint when `0 ≤ t ≤ u`
(so `pastFutureSigma X r u ≤ pastFutureSigma X r t`). -/
theorem condExp_pastFutureSigma_tower_right {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ → Ω → ℝ} (hX : ∀ s : ℝ, 0 ≤ s → Measurable (X s))
    {r t u : ℝ} (htu : t ≤ u) (ht : 0 ≤ t) (f : Ω → ℝ) :
    P[P[f | pastFutureSigma X r t] | pastFutureSigma X r u] =ᵐ[P]
      P[f | pastFutureSigma X r u] :=
  condExp_condExp_of_le (pastFutureSigma_mono X le_rfl htu) (pastFutureSigma_le hX ht)

/-- Tower property for the past `σ`-algebras `pastSigma X s ≤ pastSigma X t` when `s ≤ t`. -/
theorem condExp_pastSigma_tower {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ → Ω → ℝ} (hX : ∀ r : ℝ, 0 ≤ r → Measurable (X r))
    {s t : ℝ} (hst : s ≤ t) (f : Ω → ℝ) :
    P[P[f | pastSigma X t] | pastSigma X s] =ᵐ[P] P[f | pastSigma X s] :=
  condExp_condExp_of_le (pastSigma_mono X hst) (pastSigma_le hX t)

/-- Left pull-out along nested past-future `σ`-algebras (`r ≤ s`, `0 ≤ u`):
`P[f * P[g | F_{s,u}] | F_{r,u}] =ᵐ P[f * g | F_{r,u}]` when `f` is `F_{s,u}`-measurable and
both `f, g ∈ L²(P)`. -/
theorem condExp_mul_pastFutureSigma_pullOut {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ → Ω → ℝ} (hX : ∀ t : ℝ, 0 ≤ t → Measurable (X t))
    {r s u : ℝ} (hrs : r ≤ s) (hu : 0 ≤ u) {f g : Ω → ℝ}
    (hfm : AEStronglyMeasurable[pastFutureSigma X s u] f P)
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    P[fun ω ↦ f ω * P[g | pastFutureSigma X s u] ω | pastFutureSigma X r u] =ᵐ[P]
      P[fun ω ↦ f ω * g ω | pastFutureSigma X r u] := by
  have hpull : P[fun ω ↦ f ω * g ω | pastFutureSigma X s u] =ᵐ[P]
      fun ω ↦ f ω * P[g | pastFutureSigma X s u] ω :=
    condExp_mul_of_aestronglyMeasurable_left hfm (integrable_mul_of_memLp_two hf hg)
      (hg.integrable one_le_two)
  exact (condExp_congr_ae hpull).symm.trans
    (condExp_pastFutureSigma_tower_left hX hrs hu (fun ω ↦ f ω * g ω))

/-- Right pull-out along nested past-future `σ`-algebras (`0 ≤ t ≤ u`, so
`F_{r,u} ≤ F_{r,t}`): `P[P[f | F_{r,t}] * g | F_{r,u}] =ᵐ P[f * g | F_{r,u}]` when `g` is
`F_{r,t}`-measurable and both `f, g ∈ L²(P)`. -/
theorem condExp_mul_pastFutureSigma_right_pullOut {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ → Ω → ℝ} (hX : ∀ s : ℝ, 0 ≤ s → Measurable (X s))
    {r t u : ℝ} (htu : t ≤ u) (ht : 0 ≤ t) {f g : Ω → ℝ}
    (hgm : AEStronglyMeasurable[pastFutureSigma X r t] g P)
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    P[fun ω ↦ P[f | pastFutureSigma X r t] ω * g ω | pastFutureSigma X r u] =ᵐ[P]
      P[fun ω ↦ f ω * g ω | pastFutureSigma X r u] := by
  have hpull : P[fun ω ↦ f ω * g ω | pastFutureSigma X r t] =ᵐ[P]
      fun ω ↦ P[f | pastFutureSigma X r t] ω * g ω :=
    condExp_mul_of_aestronglyMeasurable_right hgm (integrable_mul_of_memLp_two hf hg)
      (hf.integrable one_le_two)
  exact (condExp_congr_ae hpull).symm.trans
    (condExp_pastFutureSigma_tower_right hX htu ht (fun ω ↦ f ω * g ω))

/-- Pull-out property for `pastSigma X s`: `P[f * g | pastSigma X s] =ᵐ f * P[g | pastSigma X s]`
when `f` is `pastSigma X s`-measurable and `f, g ∈ L²(P)`. -/
theorem condExp_mul_pastSigma_pullOut {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ → Ω → ℝ} (s : ℝ) {f g : Ω → ℝ}
    (hfm : AEStronglyMeasurable[pastSigma X s] f P)
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    P[fun ω ↦ f ω * g ω | pastSigma X s] =ᵐ[P]
      fun ω ↦ f ω * P[g | pastSigma X s] ω :=
  condExp_mul_of_aestronglyMeasurable_left hfm (integrable_mul_of_memLp_two hf hg)
    (hg.integrable one_le_two)

/-- Mixed tower pull-out from `pastFutureSigma X r u` down to `pastSigma X s` when `s ≤ r` and
`0 ≤ u`: `P[P[f | F_{r,u}] * g | F_s] =ᵐ P[f * g | F_s]` when `g` is `F_{r,u}`-measurable and
both `f, g ∈ L²(P)`. -/
theorem condExp_mul_pastSigma_pastFutureSigma_right_pullOut {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ → Ω → ℝ} (hX : ∀ t : ℝ, 0 ≤ t → Measurable (X t))
    {s r u : ℝ} (hsr : s ≤ r) (hu : 0 ≤ u) {f g : Ω → ℝ}
    (hgm : AEStronglyMeasurable[pastFutureSigma X r u] g P)
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    P[fun ω ↦ P[f | pastFutureSigma X r u] ω * g ω | pastSigma X s] =ᵐ[P]
      P[fun ω ↦ f ω * g ω | pastSigma X s] := by
  have hm_le : pastFutureSigma X r u ≤ ‹MeasurableSpace Ω› := pastFutureSigma_le hX hu
  have hpull : P[fun ω ↦ f ω * g ω | pastFutureSigma X r u] =ᵐ[P]
      fun ω ↦ P[f | pastFutureSigma X r u] ω * g ω :=
    condExp_mul_of_aestronglyMeasurable_right hgm (integrable_mul_of_memLp_two hf hg)
      (hf.integrable one_le_two)
  exact (condExp_congr_ae hpull).symm.trans
    (condExp_condExp_of_le (pastSigma_le_pastFutureSigma X hsr u) hm_le)

end CondExpCalculus

/-! ### 3. Canonical harness predicates and almost-everywhere linear independence -/

section Predicates

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real stochastic process `(X_t)_{t ≥ 0}` is a **harness** under `P` if each `X_t` (`t ≥ 0`)
is measurable and integrable, and for all `0 ≤ r < s < u`,
`P[X_s | pastFutureSigma X r u] =ᵐ ((u - s) / (u - r)) * X_r + ((s - r) / (u - r)) * X_u`. -/
def IsHarness (X : ℝ → Ω → ℝ) (P : Measure Ω) : Prop :=
  (∀ t : ℝ, 0 ≤ t → Measurable (X t)) ∧
  (∀ t : ℝ, 0 ≤ t → Integrable (X t) P) ∧
  ∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
    P[X s | pastFutureSigma X r u] =ᵐ[P]
      fun ω ↦ ((u - s) / (u - r)) * X r ω + ((s - r) / (u - r)) * X u ω

/-- Definitional equality for `IsHarness`. -/
theorem isHarness_def (X : ℝ → Ω → ℝ) (P : Measure Ω) :
    IsHarness X P ↔
      (∀ t : ℝ, 0 ≤ t → Measurable (X t)) ∧
      (∀ t : ℝ, 0 ≤ t → Integrable (X t) P) ∧
      ∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
        P[X s | pastFutureSigma X r u] =ᵐ[P]
          fun ω ↦ ((u - s) / (u - r)) * X r ω + ((s - r) / (u - r)) * X u ω :=
  Iff.rfl

/-- Characterization of `IsHarness`. -/
@[simp, grind =]
theorem isHarness_iff (X : ℝ → Ω → ℝ) (P : Measure Ω) :
    IsHarness X P ↔
      (∀ t : ℝ, 0 ≤ t → Measurable (X t)) ∧
      (∀ t : ℝ, 0 ≤ t → Integrable (X t) P) ∧
      ∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
        P[X s | pastFutureSigma X r u] =ᵐ[P]
          fun ω ↦ ((u - s) / (u - r)) * X r ω + ((s - r) / (u - r)) * X u ω :=
  Iff.rfl

/-- Equivalence of `IsHarness X P` with the harness conditional-expectation regression formulated
against the ambient null-completed past-future `σ`-algebras
`nullCompleteSigma (pastFutureSigma X r u) P`. -/
theorem isHarness_iff_nullComplete (X : ℝ → Ω → ℝ) (P : Measure Ω) :
    IsHarness X P ↔
      (∀ t : ℝ, 0 ≤ t → Measurable (X t)) ∧
      (∀ t : ℝ, 0 ≤ t → Integrable (X t) P) ∧
      ∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
        P[X s | nullCompleteSigma (pastFutureSigma X r u) P] =ᵐ[P]
          fun ω ↦ ((u - s) / (u - r)) * X r ω + ((s - r) / (u - r)) * X u ω := by
  refine ⟨fun ⟨hm, hi, hreg⟩ ↦ ⟨hm, hi, fun r s u hr hrs hsu ↦ ?_⟩,
      fun ⟨hm, hi, hreg⟩ ↦ ⟨hm, hi, fun r s u hr hrs hsu ↦ ?_⟩⟩
  · exact (condExp_nullCompleteSigma_pastFutureSigma_ae_eq hm (by linarith) (X s)).trans
      (hreg r s u hr hrs hsu)
  · exact (condExp_nullCompleteSigma_pastFutureSigma_ae_eq hm (by linarith) (X s)).symm.trans
      (hreg r s u hr hrs hsu)

/-- A real stochastic process `(X_t)_{t ≥ 0}` is a **standard quadratic harness** under `P` if it
is a harness, `X_t ∈ L²(P)` with `E[X_t] = 0` and `E[X_s X_t] = min s t` for all `s, t ≥ 0`, and
for every `0 ≤ r < s < u` there exist deterministic constants `A, B, C, D, E, F` such that
`P[X_s² | pastFutureSigma X r u] =ᵐ A X_r² + B X_r X_u + C X_u² + D X_r + E X_u + F`. -/
def IsStandardQuadraticHarness (X : ℝ → Ω → ℝ) (P : Measure Ω) : Prop :=
  IsHarness X P ∧
  (∀ t : ℝ, 0 ≤ t → MemLp (X t) 2 P) ∧
  (∀ t : ℝ, 0 ≤ t → ∫ ω, X t ω ∂P = 0) ∧
  (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∫ ω, X s ω * X t ω ∂P = min s t) ∧
  ∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
    ∃ A B C D E F : ℝ,
      P[fun ω ↦ X s ω ^ 2 | pastFutureSigma X r u] =ᵐ[P]
        fun ω ↦ A * X r ω ^ 2 + B * (X r ω * X u ω) + C * X u ω ^ 2 +
          D * X r ω + E * X u ω + F

/-- Definitional equality for `IsStandardQuadraticHarness`. -/
theorem isStandardQuadraticHarness_def (X : ℝ → Ω → ℝ) (P : Measure Ω) :
    IsStandardQuadraticHarness X P ↔
      IsHarness X P ∧
      (∀ t : ℝ, 0 ≤ t → MemLp (X t) 2 P) ∧
      (∀ t : ℝ, 0 ≤ t → ∫ ω, X t ω ∂P = 0) ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∫ ω, X s ω * X t ω ∂P = min s t) ∧
      ∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
        ∃ A B C D E F : ℝ,
          P[fun ω ↦ X s ω ^ 2 | pastFutureSigma X r u] =ᵐ[P]
            fun ω ↦ A * X r ω ^ 2 + B * (X r ω * X u ω) + C * X u ω ^ 2 +
              D * X r ω + E * X u ω + F :=
  Iff.rfl

/-- Characterization of `IsStandardQuadraticHarness`. -/
@[simp, grind =]
theorem isStandardQuadraticHarness_iff (X : ℝ → Ω → ℝ) (P : Measure Ω) :
    IsStandardQuadraticHarness X P ↔
      IsHarness X P ∧
      (∀ t : ℝ, 0 ≤ t → MemLp (X t) 2 P) ∧
      (∀ t : ℝ, 0 ≤ t → ∫ ω, X t ω ∂P = 0) ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∫ ω, X s ω * X t ω ∂P = min s t) ∧
      ∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
        ∃ A B C D E F : ℝ,
          P[fun ω ↦ X s ω ^ 2 | pastFutureSigma X r u] =ᵐ[P]
            fun ω ↦ A * X r ω ^ 2 + B * (X r ω * X u ω) + C * X u ω ^ 2 +
              D * X r ω + E * X u ω + F :=
  Iff.rfl

/-- Equivalence of `IsStandardQuadraticHarness X P` with the corresponding quadratic regression
property conditioned on the ambient null-completed past-future `σ`-algebras
`nullCompleteSigma (pastFutureSigma X r u) P`. -/
theorem isStandardQuadraticHarness_iff_nullComplete (X : ℝ → Ω → ℝ) (P : Measure Ω) :
    IsStandardQuadraticHarness X P ↔
      IsHarness X P ∧
      (∀ t : ℝ, 0 ≤ t → MemLp (X t) 2 P) ∧
      (∀ t : ℝ, 0 ≤ t → ∫ ω, X t ω ∂P = 0) ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∫ ω, X s ω * X t ω ∂P = min s t) ∧
      ∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
        ∃ A B C D E F : ℝ,
          P[fun ω ↦ X s ω ^ 2 | nullCompleteSigma (pastFutureSigma X r u) P] =ᵐ[P]
            fun ω ↦ A * X r ω ^ 2 + B * (X r ω * X u ω) + C * X u ω ^ 2 +
              D * X r ω + E * X u ω + F := by
  refine ⟨fun ⟨hH, h2, h0, hcov, hq⟩ ↦ ⟨hH, h2, h0, hcov, fun r s u hr hrs hsu ↦ ?_⟩,
      fun ⟨hH, h2, h0, hcov, hq⟩ ↦ ⟨hH, h2, h0, hcov, fun r s u hr hrs hsu ↦ ?_⟩⟩
  · obtain ⟨A, B, C, D, E, F, hAE⟩ := hq r s u hr hrs hsu
    exact ⟨A, B, C, D, E, F,
      (condExp_nullCompleteSigma_pastFutureSigma_ae_eq hH.1 (by linarith) _).trans hAE⟩
  · obtain ⟨A, B, C, D, E, F, hAE⟩ := hq r s u hr hrs hsu
    exact ⟨A, B, C, D, E, F,
      (condExp_nullCompleteSigma_pastFutureSigma_ae_eq hH.1 (by linarith) _).symm.trans hAE⟩

/-- A finite tuple of real random variables `f : Fin k → Ω → ℝ` is `P`-almost-everywhere linearly
independent if `∑ i, c i * f i =ᵐ[P] 0` implies `c = 0`. -/
def AELinearIndep {k : ℕ} (P : Measure Ω) (f : Fin k → Ω → ℝ) : Prop :=
  ∀ c : Fin k → ℝ, (fun ω ↦ ∑ i, c i * f i ω) =ᵐ[P] 0 → c = 0

/-- Definitional equality for `AELinearIndep`. -/
theorem aeLinearIndep_def {k : ℕ} (P : Measure Ω) (f : Fin k → Ω → ℝ) :
    AELinearIndep P f ↔ ∀ c : Fin k → ℝ, (fun ω ↦ ∑ i, c i * f i ω) =ᵐ[P] 0 → c = 0 :=
  Iff.rfl

/-- Characterization of `AELinearIndep`. -/
@[simp, grind =]
theorem aeLinearIndep_iff {k : ℕ} (P : Measure Ω) (f : Fin k → Ω → ℝ) :
    AELinearIndep P f ↔ ∀ c : Fin k → ℝ, (fun ω ↦ ∑ i, c i * f i ω) =ᵐ[P] 0 → c = 0 :=
  Iff.rfl

/-- Equivalence between `P`-a.e. linear independence of a finite family of `P`-a.e. strongly
measurable real random variables and `ℝ`-linear independence of their classes in `Ω →ₘ[P] ℝ`. -/
theorem aeLinearIndep_iff_linearIndependent_aeeqFun {k : ℕ} {P : Measure Ω}
    {f : Fin k → Ω → ℝ} (hf : ∀ i, AEStronglyMeasurable (f i) P) :
    AELinearIndep P f ↔ LinearIndependent ℝ (fun i ↦ MeasureTheory.AEEqFun.mk (f i) (hf i)) := by
  rw [aeLinearIndep_iff, Fintype.linearIndependent_iff]
  have hsum (c : Fin k → ℝ) :
      (∑ i, c i • AEEqFun.mk (f i) (hf i) = 0) ↔ (fun ω ↦ ∑ i, c i * f i ω) =ᵐ[P] 0 := by
    have hmk (s : Finset (Fin k)) : ∑ i ∈ s, c i • AEEqFun.mk (f i) (hf i) =
        AEEqFun.mk (fun ω ↦ ∑ i ∈ s, c i * f i ω)
          (Finset.aestronglyMeasurable_fun_sum s fun i _ ↦ (hf i).const_mul (c i)) := by
      induction s using Finset.induction with
      | empty =>
        rw [Finset.sum_empty, AEEqFun.zero_def]
        exact AEEqFun.mk_eq_mk.mpr (Eventually.of_forall fun ω ↦ by simp)
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ih, AEEqFun.smul_mk, AEEqFun.mk_add_mk]
        exact AEEqFun.mk_eq_mk.mpr (Eventually.of_forall fun ω ↦ by simp [Finset.sum_insert ha])
    rw [hmk Finset.univ, AEEqFun.zero_def, AEEqFun.mk_eq_mk]
    rfl
  simp_rw [hsum, funext_iff]; rfl

/-- Coefficient uniqueness for `AELinearIndep`: two linear combinations of `f` that agree `P`-a.e.
have identical coefficient vectors. -/
theorem AELinearIndep.eq_of_ae_eq {k : ℕ} {P : Measure Ω} {f : Fin k → Ω → ℝ}
    (h : AELinearIndep P f) {a b : Fin k → ℝ}
    (heq : (fun ω ↦ ∑ i, a i * f i ω) =ᵐ[P] fun ω ↦ ∑ i, b i * f i ω) :
    a = b := by
  have hzero : (fun ω ↦ ∑ i, (a i - b i) * f i ω) =ᵐ[P] 0 := by
    filter_upwards [heq] with ω hω
    simpa [sub_mul, Finset.sum_sub_distrib, sub_eq_zero] using hω
  have hc := h (fun i ↦ a i - b i) hzero
  ext i; exact sub_eq_zero.mp (congr_fun hc i)

/-- Two-term coefficient extraction under `AELinearIndep`. -/
theorem aeLinearIndep₂_eq {P : Measure Ω} {f : Fin 2 → Ω → ℝ}
    (h : AELinearIndep P f) {a₀ a₁ b₀ b₁ : ℝ}
    (heq : (fun ω ↦ a₀ * f 0 ω + a₁ * f 1 ω) =ᵐ[P] fun ω ↦ b₀ * f 0 ω + b₁ * f 1 ω) :
    a₀ = b₀ ∧ a₁ = b₁ := by
  have heq' : (fun ω ↦ ∑ i : Fin 2, ![a₀, a₁] i * f i ω) =ᵐ[P]
      fun ω ↦ ∑ i : Fin 2, ![b₀, b₁] i * f i ω := by
    simpa [Fin.sum_univ_two] using heq
  have hvec := h.eq_of_ae_eq heq'; exact ⟨congr_fun hvec 0, congr_fun hvec 1⟩

/-- Three-term coefficient extraction under `AELinearIndep`. -/
theorem aeLinearIndep₃_eq {P : Measure Ω} {f : Fin 3 → Ω → ℝ}
    (h : AELinearIndep P f) {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (heq : (fun ω ↦ a₀ * f 0 ω + a₁ * f 1 ω + a₂ * f 2 ω) =ᵐ[P]
      fun ω ↦ b₀ * f 0 ω + b₁ * f 1 ω + b₂ * f 2 ω) :
    a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := by
  have heq' : (fun ω ↦ ∑ i : Fin 3, ![a₀, a₁, a₂] i * f i ω) =ᵐ[P]
      fun ω ↦ ∑ i : Fin 3, ![b₀, b₁, b₂] i * f i ω := by
    simpa [Fin.sum_univ_three, add_assoc] using heq
  have hvec := h.eq_of_ae_eq heq'; exact ⟨congr_fun hvec 0, congr_fun hvec 1, congr_fun hvec 2⟩

/-- Six-term coefficient extraction under `AELinearIndep`. -/
theorem aeLinearIndep₆_eq {P : Measure Ω} {f : Fin 6 → Ω → ℝ}
    (h : AELinearIndep P f) {a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ : ℝ}
    (heq : (fun ω ↦ a₀ * f 0 ω + a₁ * f 1 ω + a₂ * f 2 ω +
        a₃ * f 3 ω + a₄ * f 4 ω + a₅ * f 5 ω) =ᵐ[P]
      fun ω ↦ b₀ * f 0 ω + b₁ * f 1 ω + b₂ * f 2 ω +
        b₃ * f 3 ω + b₄ * f 4 ω + b₅ * f 5 ω) :
    a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ ∧ a₅ = b₅ := by
  have heq' : (fun ω ↦ ∑ i : Fin 6, ![a₀, a₁, a₂, a₃, a₄, a₅] i * f i ω) =ᵐ[P]
      fun ω ↦ ∑ i : Fin 6, ![b₀, b₁, b₂, b₃, b₄, b₅] i * f i ω := by
    simpa [Fin.sum_univ_six, add_assoc] using heq
  have hvec := h.eq_of_ae_eq heq'
  exact ⟨congr_fun hvec 0, congr_fun hvec 1, congr_fun hvec 2,
    congr_fun hvec 3, congr_fun hvec 4, congr_fun hvec 5⟩

end Predicates

/-! ### 4. The harness martingale theorem -/

section HarnessMartingale

variable {Ω : Type*} [MeasurableSpace Ω]

/-- If `X 0 ∈ L²(P)` and `∫ ω, X 0 ω ^ 2 ∂P = 0`, then `X 0 =ᵐ[P] 0`. -/
theorem IsHarness.ae_eq_zero_at_zero {X : ℝ → Ω → ℝ} {P : Measure Ω}
    (h0 : MemLp (X 0) 2 P) (h0sq : ∫ ω, X 0 ω ^ 2 ∂P = 0) :
    X 0 =ᵐ[P] 0 := by
  have hint : Integrable (fun ω ↦ X 0 ω ^ 2) P := h0.integrable_sq
  have hsq_ae : (fun ω ↦ X 0 ω ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hint).mp h0sq
  filter_upwards [hsq_ae] with ω hω; exact sq_eq_zero_iff.mp hω

/-- Any standard quadratic harness satisfies `X 0 =ᵐ[P] 0`. -/
theorem IsStandardQuadraticHarness.ae_eq_zero_at_zero {X : ℝ → Ω → ℝ} {P : Measure Ω}
    (hX : IsStandardQuadraticHarness X P) :
    X 0 =ᵐ[P] 0 :=
  IsHarness.ae_eq_zero_at_zero (hX.2.1 0 le_rfl)
    (by simpa [sq] using hX.2.2.2.1 0 0 le_rfl le_rfl)

/-- **Harness martingale theorem**: if `X` is a harness under a finite measure `P` with
`X_t ∈ L²(P)` and `E[X_t²] = t` for all `t ≥ 0`, then `P[X_t | pastSigma X s] =ᵐ[P] X_s` for all
`0 ≤ s ≤ t`. -/
theorem IsHarness.condExp_pastSigma_ae_eq_self {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ → Ω → ℝ} (hX : IsHarness X P)
    (hL2 : ∀ t : ℝ, 0 ≤ t → MemLp (X t) 2 P)
    (hsq : ∀ t : ℝ, 0 ≤ t → ∫ ω, X t ω ^ 2 ∂P = t)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    P[X t | pastSigma X s] =ᵐ[P] X s := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact Eventually.of_forall <| congrFun <|
      condExp_of_stronglyMeasurable (pastSigma_le hX.1 s)
        (measurable_eval_pastSigma X hs le_rfl).stronglyMeasurable (hX.2.1 s hs)
  have hm_s : pastSigma X s ≤ ‹MeasurableSpace Ω› := pastSigma_le hX.1 s
  have hXs_ce : P[X s | pastSigma X s] = X s :=
    condExp_of_stronglyMeasurable hm_s
      (measurable_eval_pastSigma X hs le_rfl).stronglyMeasurable (hX.2.1 s hs)
  have hdiff_L2 : MemLp (fun ω ↦ P[X t | pastSigma X s] ω - X s ω) 2 P :=
    ((hL2 t (hs.trans hst)).condExp one_le_two).sub (hL2 s hs)
  have hdiff_sq_int : Integrable (fun ω ↦ (P[X t | pastSigma X s] ω - X s ω) ^ 2) P :=
    hdiff_L2.integrable_sq
  have hbound : ∀ u : ℝ, t < u →
      ∫ ω, (P[X t | pastSigma X s] ω - X s ω) ^ 2 ∂P ≤
        2 * ((t - s) / (u - s)) ^ 2 * (u + s) := by
    intro u htu
    have hu : 0 ≤ u := by linarith
    have hus_ne : u - s ≠ 0 := sub_ne_zero.mpr (hlt.trans htu).ne'
    have hm_su : pastFutureSigma X s u ≤ ‹MeasurableSpace Ω› := pastFutureSigma_le hX.1 hu
    have htower : P[X t | pastSigma X s] =ᵐ[P] P[P[X t | pastFutureSigma X s u] | pastSigma X s] :=
      (condExp_condExp_of_le (pastSigma_le_pastFutureSigma X le_rfl u) hm_su).symm
    have hlin_ce : P[P[X t | pastFutureSigma X s u] | pastSigma X s] =ᵐ[P]
        P[fun ω ↦ ((u - t) / (u - s)) * X s ω + ((t - s) / (u - s)) * X u ω |
          pastSigma X s] :=
      condExp_congr_ae (hX.2.2 s t u hs hlt htu)
    have hadd_ce :
        P[fun ω ↦ ((u - t) / (u - s)) * X s ω + ((t - s) / (u - s)) * X u ω |
          pastSigma X s] =ᵐ[P]
          ((u - t) / (u - s)) • P[X s | pastSigma X s] +
            ((t - s) / (u - s)) • P[X u | pastSigma X s] := by
      refine (condExp_add ((hX.2.1 s hs).const_mul _) ((hX.2.1 u hu).const_mul _) _).trans ?_
      exact (condExp_smul ((u - t) / (u - s)) (X s) (pastSigma X s)).add
        (condExp_smul ((t - s) / (u - s)) (X u) (pastSigma X s))
    have hdiff_ae : (fun ω ↦ P[X t | pastSigma X s] ω - X s ω) =ᵐ[P]
        fun ω ↦ ((t - s) / (u - s)) * (P[X u | pastSigma X s] ω - X s ω) := by
      filter_upwards [htower.trans (hlin_ce.trans hadd_ce)] with ω hω
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hXs_ce] at hω
      rw [hω]; field_simp [hus_ne]; ring
    have hXu_ce_L2 : MemLp (P[X u | pastSigma X s]) 2 P := (hL2 u hu).condExp one_le_two
    have hXu_ce_sq_int : Integrable (fun ω ↦ P[X u | pastSigma X s] ω ^ 2) P :=
      hXu_ce_L2.integrable_sq
    have hXs_sq_int : Integrable (fun ω ↦ X s ω ^ 2) P := (hL2 s hs).integrable_sq
    have hnorm_ce : ∫ ω, P[X u | pastSigma X s] ω ^ 2 ∂P ≤ ∫ ω, X u ω ^ 2 ∂P := by
      have hle := integral_norm_condExp_rpow_le (μ := P) (m := pastSigma X s) (f := X u)
        one_le_two (by simpa [Real.norm_eq_abs, sq_abs] using (hL2 u hu).integrable_sq)
      simpa [Real.norm_eq_abs, sq_abs] using hle
    have hpt_le : ∀ ω, (P[X u | pastSigma X s] ω - X s ω) ^ 2 ≤
        2 * P[X u | pastSigma X s] ω ^ 2 + 2 * X s ω ^ 2 := fun ω ↦ by
      nlinarith [sq_nonneg (P[X u | pastSigma X s] ω + X s ω)]
    have hsub_int : Integrable (fun ω ↦ (P[X u | pastSigma X s] ω - X s ω) ^ 2) P :=
      (hXu_ce_L2.sub (hL2 s hs)).integrable_sq
    have hsum_int : Integrable
        (fun ω ↦ 2 * P[X u | pastSigma X s] ω ^ 2 + 2 * X s ω ^ 2) P :=
      (hXu_ce_sq_int.const_mul 2).add (hXs_sq_int.const_mul 2)
    calc
      ∫ ω, (P[X t | pastSigma X s] ω - X s ω) ^ 2 ∂P
          = ∫ ω, ((t - s) / (u - s)) ^ 2 * (P[X u | pastSigma X s] ω - X s ω) ^ 2 ∂P :=
            integral_congr_ae (hdiff_ae.mono fun _ h ↦ by simp [h, mul_pow])
      _ = ((t - s) / (u - s)) ^ 2 * ∫ ω, (P[X u | pastSigma X s] ω - X s ω) ^ 2 ∂P :=
            integral_const_mul _ _
      _ ≤ ((t - s) / (u - s)) ^ 2 *
            ∫ ω, (2 * P[X u | pastSigma X s] ω ^ 2 + 2 * X s ω ^ 2) ∂P :=
            mul_le_mul_of_nonneg_left (integral_mono hsub_int hsum_int hpt_le) (sq_nonneg _)
      _ = ((t - s) / (u - s)) ^ 2 *
            (2 * ∫ ω, P[X u | pastSigma X s] ω ^ 2 ∂P + 2 * ∫ ω, X s ω ^ 2 ∂P) := by
            rw [integral_add (hXu_ce_sq_int.const_mul 2) (hXs_sq_int.const_mul 2),
              integral_const_mul, integral_const_mul]
      _ ≤ ((t - s) / (u - s)) ^ 2 * (2 * u + 2 * s) :=
            mul_le_mul_of_nonneg_left (by linarith [hnorm_ce, hsq u hu, hsq s hs]) (sq_nonneg _)
      _ = 2 * ((t - s) / (u - s)) ^ 2 * (u + s) := by ring
  have hlim : Tendsto (fun u : ℝ ↦ 2 * ((t - s) / (u - s)) ^ 2 * (u + s)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun u : ℝ ↦ (u - s)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (-s) tendsto_id)
    have hrat : Tendsto (fun u : ℝ ↦ (u + s) / (u - s)) atTop (𝓝 1) := by
      have hrew : ∀ᶠ u : ℝ in atTop, (u + s) / (u - s) = 1 + (2 * s) * (u - s)⁻¹ := by
        filter_upwards [eventually_gt_atTop s] with u hu
        field_simp [sub_ne_zero.mpr hu.ne']; ring
      have h1 : Tendsto (fun u : ℝ ↦ 1 + (2 * s) * (u - s)⁻¹) atTop (𝓝 (1 + (2 * s) * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
      simpa using h1.congr' (hrew.mono fun _ h ↦ h.symm)
    have hprod : Tendsto
        (fun u : ℝ ↦ (2 * (t - s) ^ 2) * ((u + s) / (u - s)) * (u - s)⁻¹)
        atTop (𝓝 ((2 * (t - s) ^ 2) * 1 * 0)) :=
      ((tendsto_const_nhds.mul hrat).mul hinv)
    have hrew2 : ∀ᶠ u : ℝ in atTop,
        (2 * (t - s) ^ 2) * ((u + s) / (u - s)) * (u - s)⁻¹ =
          2 * ((t - s) / (u - s)) ^ 2 * (u + s) := by
      filter_upwards [eventually_gt_atTop s] with u hu
      field_simp [sub_ne_zero.mpr hu.ne']
    simpa using hprod.congr' hrew2
  have hle_zero : ∫ ω, (P[X t | pastSigma X s] ω - X s ω) ^ 2 ∂P ≤ 0 :=
    ge_of_tendsto hlim (eventually_gt_atTop t |>.mono fun u hu ↦ hbound u hu)
  have hzero : ∫ ω, (P[X t | pastSigma X s] ω - X s ω) ^ 2 ∂P = 0 :=
    le_antisymm hle_zero (integral_nonneg fun _ ↦ sq_nonneg _)
  have hsq_ae : (fun ω ↦ (P[X t | pastSigma X s] ω - X s ω) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hdiff_sq_int).mp hzero
  filter_upwards [hsq_ae] with ω hω; exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

/-- **Harness martingale property for standard quadratic harnesses**: every standard quadratic
harness under a finite measure satisfies `P[X_t | pastSigma X s] =ᵐ[P] X_s` for all
`0 ≤ s ≤ t`. -/
theorem IsStandardQuadraticHarness.condExp_pastSigma_ae_eq_self {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℝ → Ω → ℝ} (hX : IsStandardQuadraticHarness X P)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    P[X t | pastSigma X s] =ᵐ[P] X s :=
  hX.1.condExp_pastSigma_ae_eq_self hX.2.1
    (fun r hr ↦ by simpa [sq] using hX.2.2.2.1 r r hr hr) hs hst

end HarnessMartingale

/-! ### 5. Nontrivial witness for harnesses and a.e. linear independence -/

section Witness

private def uniformFinTwo : Measure (Fin 2) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1

private instance instIsProbabilityMeasureUniformFinTwo : IsProbabilityMeasure uniformFinTwo where
  measure_univ := by
    simp only [uniformFinTwo, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma uniformFinTwo_apply_singleton_ne_zero (i : Fin 2) :
    uniformFinTwo {i} ≠ 0 := by
  fin_cases i <;> simp [uniformFinTwo, Measure.dirac_apply' _ (measurableSet_singleton _)]

private lemma eq_zero_of_ae_eq_zero_uniformFinTwo {f : Fin 2 → ℝ}
    (hf : f =ᵐ[uniformFinTwo] 0) (i : Fin 2) : f i = 0 := by
  by_contra hne
  exact uniformFinTwo_apply_singleton_ne_zero i
    (measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp hf))

/-- Nontrivial witness: on `(Fin 2, uniformFinTwo)`, the process `X t ω = t * (-1)^ω` is a
non-degenerate harness (`X 1 ≠ᵐ 0`, `X 0 =ᵐ 0`) with a.e. linearly independent `(X 1, 1)`. -/
theorem exists_nontrivial_isHarness_and_aeLinearIndep :
    ∃ (P : Measure (Fin 2)) (X : ℝ → Fin 2 → ℝ),
      IsProbabilityMeasure P ∧ IsHarness X P ∧ (X 0 =ᵐ[P] 0) ∧
        AELinearIndep P ![X 1, fun _ ↦ 1] ∧ ¬ (X 1 =ᵐ[P] 0) := by
  let Z : Fin 2 → ℝ := fun ω ↦ if ω = 0 then 1 else -1
  let X : ℝ → Fin 2 → ℝ := fun t ω ↦ t * Z ω
  refine ⟨uniformFinTwo, X, instIsProbabilityMeasureUniformFinTwo,
    ⟨fun _ _ ↦ .of_discrete, fun _ _ ↦ .of_finite, fun r s u hr hrs hsu ↦ ?_⟩, ?_, ?_, ?_⟩
  · have hu0 : u ≠ 0 := by linarith
    have hur0 : u - r ≠ 0 := by linarith
    have hXs_meas : StronglyMeasurable[pastFutureSigma X r u] (X s) := by
      have heq : X s = fun ω ↦ (s / u) * X u ω := by
        ext ω; simp only [X]; field_simp [hu0]
      rw [heq]
      exact (measurable_const.mul
        (measurable_eval_pastFutureSigma X (Or.inr le_rfl))).stronglyMeasurable
    have hce := condExp_of_stronglyMeasurable (μ := uniformFinTwo)
      (pastFutureSigma_le (fun _ _ ↦ .of_discrete) (by linarith)) hXs_meas .of_finite
    refine Eventually.of_forall fun ω ↦ ?_
    rw [congrFun hce ω]; simp only [X]; field_simp [hur0]; ring
  · exact IsHarness.ae_eq_zero_at_zero MemLp.of_discrete (by simp [X])
  · intro c hc
    have h0 := eq_zero_of_ae_eq_zero_uniformFinTwo hc 0
    have h1 := eq_zero_of_ae_eq_zero_uniformFinTwo hc 1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      X, Z, one_mul, mul_one, ↓reduceIte, Fin.isValue, one_ne_zero, mul_neg] at h0 h1
    ext i; fin_cases i <;> simp <;> linarith
  · intro h
    have h0 := eq_zero_of_ae_eq_zero_uniformFinTwo h 0
    simp [X, Z] at h0

end Witness

end Papers.arxiv_2007_03082
