module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weina Wang, Qiaomin Xie, Mor
   Harchol-Balter, "Zero Queueing for Multi-Server Jobs", arXiv:2011.10521 (v2),
   https://arxiv.org/abs/2011.10521. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.Bennett
public import Papers.arxiv_2011_10521.Coupling

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Count
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Filtration, One-Step Independence, and Compensator API for the Coupled Process

This module develops the conditional-expectation, four-factor filtration independence, Poisson
exponential tail algebra, state-dependent mark counts, and compensator regularity lemmas used in
`CouplingConcentration.lean` to derive maximal Bennett inequalities for the coupled arrival and
auxiliary departure counting processes (`arXiv:2011.10521v2`).

## Main declarations

* `condExp_ae_le_of_setIntegral_le`: conditional expectation upper bound via set integrals.
* `indepFun_past_future_step`: independence of the revealed history `(M|_{(0, s]}, u₀, ξ_{< n})`
  from the future increment `(Δ, ξ_n)`.
* `integral_poissonMeasure_exp_tail_ge_two`, `one_step_exp_algebra_le`: Poisson tail moment
  evaluation and one-step quadratic exponential growth bound.
* `markCount`, `stateCompensator`: state-dependent counting processes, history-congruence,
  strong measurability, and Lipschitz regularity of the integral compensator.

## Source correspondence

* Section 6.2 (`process-level.tex`) and Appendix A (`proof_process_level.tex`, Step 1).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2011_10521

/-! ### 1. Conditional-Expectation and Four-Factor Independence Helpers -/

/-- Almost-everywhere upper bound `μ[f | m] ≤ᵐ[μ] g` for an `m`-strongly measurable majorant `g`
from set-integral inequalities on `m`-measurable sets. -/
theorem condExp_ae_le_of_setIntegral_le {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀) {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hg_m : StronglyMeasurable[m] g)
    (hset : ∀ s, MeasurableSet[m] s → ∫ ω in s, f ω ∂μ ≤ ∫ ω in s, g ω ∂μ) :
    μ[f | m] ≤ᵐ[μ] g := by
  refine ae_le_of_ae_le_trim (hm := hm) ?_
  refine ae_le_of_forall_setIntegral_le
    (integrable_condExp.trim hm stronglyMeasurable_condExp) (hg.trim hm hg_m)
    fun s hs _ ↦ ?_
  rw [← setIntegral_trim hm stronglyMeasurable_condExp hs,
    ← setIntegral_trim hm hg_m hs, setIntegral_condExp hm hf hs]
  exact hset s hs

private lemma indepFun_prodMk_of_indepFun_pair {Ω α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace β₁] [MeasurableSpace β₂] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y₁ : Ω → β₁} {Y₂ : Ω → β₂}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (hXY : IndepFun (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y₁ ω, Y₂ ω)) P)
    (hX : IndepFun X₁ X₂ P) (hY : IndepFun Y₁ Y₂ P) :
    IndepFun (fun ω ↦ (X₁ ω, Y₁ ω)) (fun ω ↦ (X₂ ω, Y₂ ω)) P := by
  let μ₁ := P.map X₁
  let μ₂ := P.map X₂
  let ν₁ := P.map Y₁
  let ν₂ := P.map Y₂
  have _ : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff hX₁.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure μ₂ :=
    (Measure.isProbabilityMeasure_map_iff hX₂.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure ν₁ :=
    (Measure.isProbabilityMeasure_map_iff hY₁.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure ν₂ :=
    (Measure.isProbabilityMeasure_map_iff hY₂.aemeasurable).mpr inferInstance
  let swapProd : (α₁ × α₂) × (β₁ × β₂) → (α₁ × β₁) × (α₂ × β₂) :=
    fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
  have hswap_m : Measurable swapProd := by fun_prop
  have hmap_pair :
      P.map (fun ω ↦ ((X₁ ω, X₂ ω), (Y₁ ω, Y₂ ω))) = (μ₁.prod μ₂).prod (ν₁.prod ν₂) := by
    rw [hXY.map_prod_eq_prod_map_map (hX₁.prodMk hX₂).aemeasurable
      (hY₁.prodMk hY₂).aemeasurable, hX.map_prod_eq_prod_map_map hX₁.aemeasurable hX₂.aemeasurable,
      hY.map_prod_eq_prod_map_map hY₁.aemeasurable hY₂.aemeasurable]
  have hmap_swap :
      ((μ₁.prod μ₂).prod (ν₁.prod ν₂)).map swapProd = (μ₁.prod ν₁).prod (μ₂.prod ν₂) := by
    refine (Measure.prod_eq fun S T hS hT ↦ ?_).symm
    rw [Measure.map_apply hswap_m (hS.prod hT), Measure.prod_apply (hswap_m (hS.prod hT))]
    have hpre : ∀ p : α₁ × α₂,
        Prod.mk p ⁻¹' (swapProd ⁻¹' (S ×ˢ T)) = (Prod.mk p.1 ⁻¹' S) ×ˢ (Prod.mk p.2 ⁻¹' T) := by
      intro p
      ext ⟨y₁, y₂⟩
      simp [swapProd]
    simp_rw [hpre, Measure.prod_prod]
    rw [MeasureTheory.lintegral_prod_mul
      (measurable_measure_prodMk_left hS).aemeasurable
      (measurable_measure_prodMk_left hT).aemeasurable,
      Measure.prod_apply hS, Measure.prod_apply hT]
  have hjoint :
      P.map (fun ω ↦ ((X₁ ω, Y₁ ω), (X₂ ω, Y₂ ω))) = (μ₁.prod ν₁).prod (μ₂.prod ν₂) := by
    have hcomp : (fun ω ↦ ((X₁ ω, Y₁ ω), (X₂ ω, Y₂ ω))) =
        swapProd ∘ (fun ω ↦ ((X₁ ω, X₂ ω), (Y₁ ω, Y₂ ω))) := rfl
    rw [hcomp, ← Measure.map_map hswap_m ((hX₁.prodMk hX₂).prodMk (hY₁.prodMk hY₂)),
      hmap_pair, hmap_swap]
  have hm_l : Measurable (fun ω ↦ (X₁ ω, Y₁ ω)) := hX₁.prodMk hY₁
  have hm_r : Measurable (fun ω ↦ (X₂ ω, Y₂ ω)) := hX₂.prodMk hY₂
  have hl : P.map (fun ω ↦ (X₁ ω, Y₁ ω)) = μ₁.prod ν₁ := by
    rw [show (fun ω ↦ (X₁ ω, Y₁ ω)) = Prod.fst ∘ (fun ω ↦ ((X₁ ω, Y₁ ω), (X₂ ω, Y₂ ω))) from rfl,
      ← Measure.map_map measurable_fst (hm_l.prodMk hm_r), hjoint, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hr : P.map (fun ω ↦ (X₂ ω, Y₂ ω)) = μ₂.prod ν₂ := by
    rw [show (fun ω ↦ (X₂ ω, Y₂ ω)) = Prod.snd ∘ (fun ω ↦ ((X₁ ω, Y₁ ω), (X₂ ω, Y₂ ω))) from rfl,
      ← Measure.map_map measurable_snd (hm_l.prodMk hm_r), hjoint, Measure.map_snd_prod,
      measure_univ, one_smul]
  rw [indepFun_iff_map_prod_eq_prod_map_map hm_l.aemeasurable hm_r.aemeasurable, hl, hr, hjoint]

private lemma measurable_measure_restrict {X : Type*} [MeasurableSpace X] {s : Set X}
    (hs : MeasurableSet s) : Measurable (fun ν : Measure X ↦ ν.restrict s) :=
  Measure.measurable_measure.mpr fun A hA ↦ by
    simpa only [Measure.restrict_apply hA] using Measure.measurable_coe (hA.inter hs)

private lemma indepFun_init_marks_past_future {K : ℕ} (Q : MultiServerFCFS K)
    (ν₀ : Measure (List (Fin K))) [IsProbabilityMeasure ν₀] (n : ℕ) :
    IndepFun (fun ω : CoupledSample K ↦ (ω.1, fun r : Fin n ↦ ω.2.2 r))
      (fun ω : CoupledSample K ↦ ω.2.2 n) (coupledMeasure Q ν₀) := by
  let P := coupledMeasure Q ν₀
  let Ξ_law : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ ↦ volume.restrict (Set.Ioc (0 : ℝ) 1))
  have _ : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    isProbabilityMeasure_unitIoc
  have hind_im : IndepFun (fun ω : CoupledSample K ↦ ω.1)
      (fun ω : CoupledSample K ↦ ω.2.2) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.snd.aemeasurable, map_fst_coupledMeasure, map_marks_coupledMeasure,
      map_init_marks_coupledMeasure]
  have hind_marks :
      IndepFun (fun ω : CoupledSample K ↦ fun r : Fin n ↦ ω.2.2 r)
        (fun ω : CoupledSample K ↦ ω.2.2 n) P := by
    have hall : iIndepFun (fun j (η : ℕ → ℝ) ↦ η j) Ξ_law :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ volume.restrict (Set.Ioc (0 : ℝ) 1))
        (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
    have hdisj : Disjoint (Set.range (Fin.val : Fin n → ℕ)) {n} := by
      rw [Set.disjoint_singleton_right]
      rintro ⟨r, hr⟩
      exact r.2.ne hr
    have hsub := indep_iSup_of_disjoint (fun j ↦ (measurable_pi_apply j).comap_le) hall hdisj
    have hm1 : @Measurable (ℕ → ℝ) (Fin n → ℝ)
        (⨆ i ∈ Set.range (Fin.val : Fin n → ℕ),
          MeasurableSpace.comap (fun η : ℕ → ℝ ↦ η i) inferInstance)
        MeasurableSpace.pi (fun η r ↦ η r.1) :=
      (@measurable_pi_iff (ℕ → ℝ) (Fin n) (fun _ ↦ ℝ)
        (⨆ i ∈ Set.range (Fin.val : Fin n → ℕ),
          MeasurableSpace.comap (fun η : ℕ → ℝ ↦ η i) inferInstance)
        (fun _ ↦ inferInstance) _).mpr fun r ↦
          measurable_iff_comap_le.mpr (le_biSup (fun i ↦
            MeasurableSpace.comap (fun η : ℕ → ℝ ↦ η i) inferInstance) ⟨r, rfl⟩)
    have hm2 : Measurable[⨆ i ∈ ({n} : Set ℕ),
        MeasurableSpace.comap (fun η : ℕ → ℝ ↦ η i) inferInstance] (fun η : ℕ → ℝ ↦ η n) :=
      measurable_iff_comap_le.mpr (le_biSup (fun i ↦
        MeasurableSpace.comap (fun η : ℕ → ℝ ↦ η i) inferInstance) rfl)
    have hind_xi : IndepFun (fun η : ℕ → ℝ ↦ fun r : Fin n ↦ η r.1) (fun η ↦ η n) Ξ_law :=
      indep_of_indep_of_le hsub
        (@measurable_iff_comap_le (ℕ → ℝ) (Fin n → ℝ) _ MeasurableSpace.pi _ |>.mp hm1)
        (measurable_iff_comap_le.mp hm2)
    have hm_sub : Measurable (fun ω : CoupledSample K ↦ fun r : Fin n ↦ ω.2.2 r.1) :=
      measurable_pi_iff.mpr fun r ↦ (measurable_pi_apply r.1).comp measurable_snd.snd
    have hm_n : Measurable (fun ω : CoupledSample K ↦ ω.2.2 n) :=
      (measurable_pi_apply n).comp measurable_snd.snd
    rw [indepFun_iff_map_prod_eq_prod_map_map hm_sub.aemeasurable hm_n.aemeasurable]
    have h1 : P.map (fun ω : CoupledSample K ↦ fun r : Fin n ↦ ω.2.2 r.1) =
        Ξ_law.map (fun η : ℕ → ℝ ↦ fun r : Fin n ↦ η r.1) := by
      have hf1 : (fun ω : CoupledSample K ↦ fun r : Fin n ↦ ω.2.2 r.1) =
          (fun η : ℕ → ℝ ↦ fun r : Fin n ↦ η r.1) ∘ (fun ω : CoupledSample K ↦ ω.2.2) := rfl
      rw [hf1, ← Measure.map_map (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1)
        measurable_snd.snd, map_marks_coupledMeasure Q ν₀]
    have h2 : P.map (fun ω : CoupledSample K ↦ ω.2.2 n) = Ξ_law.map (fun η : ℕ → ℝ ↦ η n) := by
      have hf2 : (fun ω : CoupledSample K ↦ ω.2.2 n) =
          (fun η : ℕ → ℝ ↦ η n) ∘ (fun ω : CoupledSample K ↦ ω.2.2) := rfl
      rw [hf2, ← Measure.map_map (measurable_pi_apply n) measurable_snd.snd,
        map_marks_coupledMeasure Q ν₀]
    have h3 : P.map (fun ω : CoupledSample K ↦ (fun r : Fin n ↦ ω.2.2 r.1, ω.2.2 n)) =
        Ξ_law.map (fun η : ℕ → ℝ ↦ (fun r : Fin n ↦ η r.1, η n)) := by
      have hf3 : (fun ω : CoupledSample K ↦ (fun r : Fin n ↦ ω.2.2 r.1, ω.2.2 n)) =
          (fun η : ℕ → ℝ ↦ (fun r : Fin n ↦ η r.1, η n)) ∘
            (fun ω : CoupledSample K ↦ ω.2.2) := rfl
      rw [hf3, ← Measure.map_map ((measurable_pi_iff.mpr fun r ↦
        measurable_pi_apply r.1).prodMk (measurable_pi_apply n)) measurable_snd.snd,
        map_marks_coupledMeasure Q ν₀]
    rw [h1, h2, h3]
    exact hind_xi.map_prod_eq_prod_map_map
      (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1).aemeasurable
      (measurable_pi_apply n).aemeasurable
  have hind_pair :
      IndepFun (fun ω : CoupledSample K ↦ (ω.1, ()))
        (fun ω : CoupledSample K ↦ (fun r : Fin n ↦ ω.2.2 r, ω.2.2 n)) P :=
    hind_im.comp (measurable_id.prodMk measurable_const)
      ((measurable_pi_iff.mpr fun r : Fin n ↦ measurable_pi_apply r.1).prodMk
        (measurable_pi_apply n))
  have hunit : IndepFun (fun ω : CoupledSample K ↦ ω.1) (fun _ : CoupledSample K ↦ ()) P :=
    indepFun_const_right _ _
  have h4 := indepFun_prodMk_of_indepFun_pair measurable_fst measurable_const
    (measurable_pi_iff.mpr fun r : Fin n ↦ (measurable_pi_apply r.1).comp measurable_snd.snd)
    ((measurable_pi_apply n).comp measurable_snd.snd) hind_pair hunit hind_marks
  exact h4.comp measurable_id measurable_snd

/-- Independence of the stopped past history `(M|_{(0, s]}, u₀, (ξ_r)_{r < n})` from the
future clock increment and next uniform mark `(⌊M((s, t])⌋₊, ξ_n)`. -/
theorem indepFun_past_future_step {K : ℕ} (Q : MultiServerFCFS K)
    (ν₀ : Measure (List (Fin K))) [IsProbabilityMeasure ν₀] {s t : ℝ≥0} (n : ℕ) :
    IndepFun
      (fun ω : CoupledSample K ↦
        ((ω.2.1).restrict (Set.Ioc 0 s), (ω.1, fun r : Fin n ↦ ω.2.2 r)))
      (fun ω : CoupledSample K ↦ (⌊(ω.2.1 (Set.Ioc s t)).toNNReal⌋₊, ω.2.2 n))
      (coupledMeasure Q ν₀) := by
  let P := coupledMeasure Q ν₀
  have hprm := isPoissonRandomMeasure_coupledMeasure Q ν₀
  have hm_M1 : Measurable (fun ω : CoupledSample K ↦ (ω.2.1).restrict (Set.Ioc 0 s)) :=
    (measurable_measure_restrict measurableSet_Ioc).comp measurable_snd.fst
  have hm_Δ : Measurable (fun ω : CoupledSample K ↦ ⌊(ω.2.1 (Set.Ioc s t)).toNNReal⌋₊) :=
    ((Measure.measurable_coe measurableSet_Ioc).comp
      measurable_snd.fst).ennreal_toNNReal.nat_floor
  have hm_Y1 : Measurable (fun ω : CoupledSample K ↦ (ω.1, fun r : Fin n ↦ ω.2.2 r)) :=
    measurable_fst.prodMk (measurable_pi_iff.mpr fun r : Fin n ↦ (measurable_pi_apply r.1).comp
      measurable_snd.snd)
  have hm_Y2 : Measurable (fun ω : CoupledSample K ↦ ω.2.2 n) :=
    (measurable_pi_apply n).comp measurable_snd.snd
  have hXY : IndepFun
      (fun ω : CoupledSample K ↦
        ((ω.2.1).restrict (Set.Ioc 0 s), ⌊(ω.2.1 (Set.Ioc s t)).toNNReal⌋₊))
      (fun ω : CoupledSample K ↦ ((ω.1, fun r : Fin n ↦ ω.2.2 r), ω.2.2 n)) P := by
    have hf1 :
        (fun ω : CoupledSample K ↦
          ((ω.2.1).restrict (Set.Ioc 0 s), ⌊(ω.2.1 (Set.Ioc s t)).toNNReal⌋₊)) =
        (fun M : Measure ℝ≥0 ↦
          (M.restrict (Set.Ioc 0 s), ⌊(M (Set.Ioc s t)).toNNReal⌋₊)) ∘
          (fun ω : CoupledSample K ↦ ω.2.1) := rfl
    have hf2 :
        (fun ω : CoupledSample K ↦ ((ω.1, fun r : Fin n ↦ ω.2.2 r), ω.2.2 n)) =
        (fun p : List (Fin K) × (ℕ → ℝ) ↦ ((p.1, fun r : Fin n ↦ p.2 r.1), p.2 n)) ∘
          (fun ω : CoupledSample K ↦ (ω.1, ω.2.2)) := rfl
    rw [hf1, hf2]
    exact (indepFun_clock_init_marks Q ν₀).comp
      ((measurable_measure_restrict measurableSet_Ioc).prodMk
        ((Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal.nat_floor))
      ((measurable_fst.prodMk
        (measurable_pi_iff.mpr fun r : Fin n ↦
          (measurable_pi_apply r.1).comp measurable_snd)).prodMk
            ((measurable_pi_apply n).comp measurable_snd))
  have hX : IndepFun (fun ω : CoupledSample K ↦ (ω.2.1).restrict (Set.Ioc 0 s))
      (fun ω : CoupledSample K ↦ ⌊(ω.2.1 (Set.Ioc s t)).toNNReal⌋₊) P := by
    have hdisj : Disjoint (Set.Ioc (0 : ℝ≥0) s) (Set.Ioc s t) := Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hres :
        (fun ω : CoupledSample K ↦ ⌊(ω.2.1 (Set.Ioc s t)).toNNReal⌋₊) =
        (fun ν : Measure ℝ≥0 ↦ ⌊(ν (Set.Ioc s t)).toNNReal⌋₊) ∘
          (fun ω : CoupledSample K ↦ (ω.2.1).restrict (Set.Ioc s t)) := by
      ext ω
      simp [Measure.restrict_apply measurableSet_Ioc]
    rw [hres]
    exact (hprm.indepFun_restrict measurableSet_Ioc measurableSet_Ioc hdisj).comp measurable_id
      ((Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal.nat_floor)
  exact indepFun_prodMk_of_indepFun_pair hm_M1 hm_Δ hm_Y1 hm_Y2 hXY hX
    (indepFun_init_marks_past_future Q ν₀ n)

/-! ### 2. Analytic Remainder Bounds and Poisson Exponential Tail -/

private lemma abs_exp_sub_one_le_abs_mul_exp_abs (u : ℝ) :
    |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  have hftc : ∫ s in (0 : ℝ)..1, u * Real.exp (s * u) = Real.exp u - 1 := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ Real.exp (r * u)) (u * Real.exp (s * u)) s := fun s _ ↦ by
      simpa [mul_comm] using ((hasDerivAt_id s).mul_const u).exp
    have hcont : Continuous (fun s : ℝ ↦ u * Real.exp (s * u)) := by fun_prop
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable 0 1) |>.trans (by simp)
  rw [← hftc]
  have hcont_abs : Continuous (fun s : ℝ ↦ |u * Real.exp (s * u)|) := by fun_prop
  calc
    |∫ s in (0 : ℝ)..1, u * Real.exp (s * u)|
        ≤ ∫ s in (0 : ℝ)..1, |u * Real.exp (s * u)| := by
          simpa [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (μ := volume)
              (f := fun s ↦ u * Real.exp (s * u)) zero_le_one
    _ ≤ ∫ _s in (0 : ℝ)..1, |u| * Real.exp |u| := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hcont_abs.intervalIntegrable 0 1) (intervalIntegrable_const (c := |u| * Real.exp |u|))
            fun s hs ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg u)
          calc
            s * u ≤ |s * u| := le_abs_self _
            _ = |s| * |u| := abs_mul s u
            _ ≤ 1 * |u| := mul_le_mul_of_nonneg_right
                (by rw [abs_of_nonneg hs.1]; exact hs.2) (abs_nonneg u)
            _ = |u| := one_mul _
    _ = |u| * Real.exp |u| := by simp

private lemma bennettPhi_le_sq_mul_exp_abs (u : ℝ) :
    bennettPhi u ≤ u ^ 2 * Real.exp |u| := by
  rw [bennettPhi_eq_sq_mul_intervalIntegral]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg u)
  have hcont : Continuous (fun s : ℝ ↦ (1 - s) * Real.exp (s * u)) := by fun_prop
  refine (intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1)
    (intervalIntegrable_const (c := Real.exp |u|)) fun s hs ↦ ?_).trans_eq (by simp)
  have h1 : 1 - s ≤ 1 := by linarith [hs.1]
  have h2 : Real.exp (s * u) ≤ Real.exp |u| := Real.exp_le_exp.mpr (by
    calc
      s * u ≤ |s * u| := le_abs_self _
      _ = |s| * |u| := abs_mul s u
      _ ≤ 1 * |u| := mul_le_mul_of_nonneg_right
          (by rw [abs_of_nonneg hs.1]; exact hs.2) (abs_nonneg u)
      _ = |u| := one_mul _)
  nlinarith [Real.exp_pos (s * u)]

/-- Exact evaluation of the Poisson tail exponential moment `∑_{d ≥ 2} P(Po(ρ) = d) exp(c d)`. -/
theorem integral_poissonMeasure_exp_tail_ge_two (ρ : ℝ≥0) (c : ℝ) :
    ∫ d : ℕ, (if 2 ≤ d then Real.exp (c * (d : ℝ)) else 0) ∂(poissonMeasure ρ) =
      Real.exp (-(ρ : ℝ)) * bennettPhi ((ρ : ℝ) * Real.exp c) := by
  have hint_all : Integrable (fun d : ℕ ↦ Real.exp (c * (d : ℝ))) (poissonMeasure ρ) := by
    have h := integrable_exp_mul_id_map_cast_poissonMeasure ρ c
    have hm : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
    simpa [Function.comp_def] using (integrable_map_measure (by fun_prop) hm.aemeasurable).mp h
  have hint_ge2 :
      Integrable (fun d : ℕ ↦ if 2 ≤ d then Real.exp (c * (d : ℝ)) else 0) (poissonMeasure ρ) := by
    refine hint_all.mono' (Measurable.of_discrete.aestronglyMeasurable) (ae_of_all _ fun d ↦ ?_)
    split_ifs <;> simp [Real.exp_nonneg]
  rw [integral_poissonMeasure' hint_ge2]
  have hhas := hasSum_pow_poissonMeasure ρ (Real.exp c)
  have heq :
      (fun d : ℕ ↦ Real.exp (-(ρ : ℝ)) * (ρ : ℝ) ^ d / (d.factorial : ℝ) * (Real.exp c) ^ d) =
      fun d : ℕ ↦
        (Real.exp (-(ρ : ℝ)) * (ρ : ℝ) ^ d / (d.factorial : ℝ)) * Real.exp (c * (d : ℝ)) := by
    funext d
    rw [← Real.exp_nat_mul, mul_comm (d : ℝ) c, mul_div_assoc]
  rw [heq] at hhas
  have hshift := (hasSum_nat_add_iff' 2).mpr hhas
  have hsum_tail :
      (∑' d : ℕ, (Real.exp (-(ρ : ℝ)) * (ρ : ℝ) ^ (d + 2) / ((d + 2).factorial : ℝ)) *
        Real.exp (c * ((d + 2 : ℕ) : ℝ))) =
      (∑' d : ℕ, (Real.exp (-(ρ : ℝ)) * (ρ : ℝ) ^ d / (d.factorial : ℝ)) *
        (if 2 ≤ d then Real.exp (c * (d : ℝ)) else 0)) := by
    have hs1 : Summable (fun d : ℕ ↦
        (Real.exp (-(ρ : ℝ)) * (ρ : ℝ) ^ d / (d.factorial : ℝ)) *
          (if 2 ≤ d then Real.exp (c * (d : ℝ)) else 0)) := by
      have h0 := (hasSum_integral_poissonMeasure hint_ge2).summable
      simpa [smul_eq_mul] using h0
    have hs2 := (hasSum_nat_add_iff' 2).mpr hs1.hasSum
    have hlow : ∑ d ∈ Finset.range 2,
        (Real.exp (-(ρ : ℝ)) * (ρ : ℝ) ^ d / (d.factorial : ℝ)) *
          (if 2 ≤ d then Real.exp (c * (d : ℝ)) else 0) = 0 := by
      simp [Finset.sum_range_succ]
    rw [hlow, sub_zero] at hs2
    rw [← hs2.tsum_eq]
    refine tsum_congr fun d ↦ ?_
    simp [show 2 ≤ d + 2 by omega]
  have heq_smul : (∑' d : ℕ, (Real.exp (-(ρ : ℝ)) * (ρ : ℝ) ^ d / (d.factorial : ℝ)) •
      (if 2 ≤ d then Real.exp (c * (d : ℝ)) else 0)) =
      ∑' d : ℕ, (Real.exp (-(ρ : ℝ)) * (ρ : ℝ) ^ d / (d.factorial : ℝ)) *
        (if 2 ≤ d then Real.exp (c * (d : ℝ)) else 0) := by
    simp [smul_eq_mul]
  rw [heq_smul, ← hsum_tail, hshift.tsum_eq]
  have hsum2 : ∑ d ∈ Finset.range 2,
      (Real.exp (-(ρ : ℝ)) * (ρ : ℝ) ^ d / (d.factorial : ℝ)) * Real.exp (c * (d : ℝ)) =
      Real.exp (-(ρ : ℝ)) + Real.exp (-(ρ : ℝ)) * (ρ : ℝ) * Real.exp c := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  rw [hsum2, bennettPhi_def, mul_sub, mul_sub, mul_one, ← Real.exp_add]
  have hexp : (Real.exp c - 1) * (ρ : ℝ) = -(ρ : ℝ) + (ρ : ℝ) * Real.exp c := by ring
  rw [hexp]
  ring

/-- Quadratic one-step remainder bound `1 + C * h^2` for the Poisson/mark conditional expectation
across `d = 0`, `d = 1`, and `d ≥ 2`. -/
theorem one_step_exp_algebra_le {Λ_unif R r θ T h : ℝ}
    (hΛ : 0 < Λ_unif) (hr0 : 0 ≤ r) (hrR : r ≤ R) (hrΛ : r ≤ Λ_unif)
    (hh0 : 0 ≤ h) (hhT : h ≤ T) :
    let α := Real.exp θ - 1
    let θp := max θ 0
    let C := (Λ_unif + |α| * R) ^ 2 * Real.exp ((Λ_unif + |α| * R) * T) +
      (Λ_unif + |α| * R) * (|α| * R) * Real.exp (|α| * R * T) +
      Real.exp (|α| * R * T) * (Λ_unif * Real.exp θp) ^ 2 * Real.exp (Λ_unif * T * Real.exp θp)
    Real.exp (-(Λ_unif * h)) * Real.exp (-(α * r * h)) +
      (Λ_unif * h * Real.exp (-(Λ_unif * h))) * Real.exp (|α| * R * h) * (1 + α * (r / Λ_unif)) +
      Real.exp (|α| * R * h) * Real.exp (-(Λ_unif * h)) * bennettPhi (Λ_unif * h * Real.exp θp) ≤
      1 + C * h ^ 2 := by
  intro α θp C
  have hR0 : 0 ≤ R := hr0.trans hrR
  have hT0 : 0 ≤ T := hh0.trans hhT
  have hcoeff_nn : 0 ≤ Λ_unif + α * r := by
    have h1 : -1 ≤ α := by dsimp only [α]; linarith [Real.exp_pos θ]
    nlinarith
  have hcoeff_le : Λ_unif + α * r ≤ Λ_unif + |α| * R := by
    have h1 : α * r ≤ |α| * R :=
      (le_abs_self (α * r)).trans
        (by rw [abs_mul, abs_of_nonneg hr0]; exact mul_le_mul_of_nonneg_left hrR (abs_nonneg α))
    linarith
  have h0_le : Real.exp (-(Λ_unif * h)) * Real.exp (-(α * r * h)) ≤
      1 - (Λ_unif + α * r) * h +
        (Λ_unif + |α| * R) ^ 2 * Real.exp ((Λ_unif + |α| * R) * T) * h ^ 2 := by
    rw [← Real.exp_add]
    have hexp_eq : -(Λ_unif * h) + -(α * r * h) = -((Λ_unif + α * r) * h) := by ring
    rw [hexp_eq]
    have hphi := bennettPhi_le_sq_mul_exp_abs (-((Λ_unif + α * r) * h))
    rw [bennettPhi_def] at hphi
    have hu_abs : |-((Λ_unif + α * r) * h)| ≤ (Λ_unif + |α| * R) * T := by
      rw [abs_neg, abs_mul, abs_of_nonneg hcoeff_nn, abs_of_nonneg hh0]
      exact mul_le_mul hcoeff_le hhT hh0 (by positivity)
    have hsq : (-((Λ_unif + α * r) * h)) ^ 2 ≤ (Λ_unif + |α| * R) ^ 2 * h ^ 2 := by
      rw [neg_sq, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hcoeff_nn hcoeff_le 2) (sq_nonneg h)
    have hrem : (-((Λ_unif + α * r) * h)) ^ 2 * Real.exp |-((Λ_unif + α * r) * h)| ≤
        (Λ_unif + |α| * R) ^ 2 * Real.exp ((Λ_unif + |α| * R) * T) * h ^ 2 := by
      calc
        (-((Λ_unif + α * r) * h)) ^ 2 * Real.exp |-((Λ_unif + α * r) * h)|
            ≤ ((Λ_unif + |α| * R) ^ 2 * h ^ 2) * Real.exp ((Λ_unif + |α| * R) * T) :=
              mul_le_mul hsq (Real.exp_le_exp.mpr hu_abs) (Real.exp_nonneg _) (by positivity)
        _ = (Λ_unif + |α| * R) ^ 2 * Real.exp ((Λ_unif + |α| * R) * T) * h ^ 2 := by ring
    linarith
  have h1_le : (Λ_unif * h * Real.exp (-(Λ_unif * h))) * Real.exp (|α| * R * h) *
        (1 + α * (r / Λ_unif)) ≤
      (Λ_unif + α * r) * h +
        (Λ_unif + |α| * R) * (|α| * R) * Real.exp (|α| * R * T) * h ^ 2 := by
    have hpre : Λ_unif * h * (1 + α * (r / Λ_unif)) = (Λ_unif + α * r) * h := by
      field_simp [hΛ.ne']
    have hexp1 : Real.exp (-(Λ_unif * h)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hexp2 : Real.exp (|α| * R * h) ≤ 1 + |α| * R * h * Real.exp (|α| * R * T) := by
      have hsub := (le_abs_self (Real.exp (|α| * R * h) - 1)).trans
        (abs_exp_sub_one_le_abs_mul_exp_abs (|α| * R * h))
      have ha : |(|α| * R * h)| = |α| * R * h := abs_of_nonneg (by positivity)
      rw [ha] at hsub
      have he : Real.exp (|α| * R * h) ≤ Real.exp (|α| * R * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hhT (by positivity))
      have hm : |α| * R * h * Real.exp (|α| * R * h) ≤ |α| * R * h * Real.exp (|α| * R * T) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      linarith
    have hprod_exp : Real.exp (-(Λ_unif * h)) * Real.exp (|α| * R * h) ≤
        1 + |α| * R * h * Real.exp (|α| * R * T) :=
      (mul_le_of_le_one_left (Real.exp_nonneg _) hexp1).trans hexp2
    calc
      (Λ_unif * h * Real.exp (-(Λ_unif * h))) * Real.exp (|α| * R * h) * (1 + α * (r / Λ_unif))
          = ((Λ_unif + α * r) * h) * (Real.exp (-(Λ_unif * h)) * Real.exp (|α| * R * h)) := by
            rw [← hpre]; ring
      _ ≤ ((Λ_unif + α * r) * h) * (1 + |α| * R * h * Real.exp (|α| * R * T)) :=
            mul_le_mul_of_nonneg_left hprod_exp (mul_nonneg hcoeff_nn hh0)
      _ = (Λ_unif + α * r) * h +
            (Λ_unif + α * r) * (|α| * R) * Real.exp (|α| * R * T) * h ^ 2 := by ring
      _ ≤ (Λ_unif + α * r) * h +
            (Λ_unif + |α| * R) * (|α| * R) * Real.exp (|α| * R * T) * h ^ 2 := by
            gcongr
  have h2_le : Real.exp (|α| * R * h) * Real.exp (-(Λ_unif * h)) *
        bennettPhi (Λ_unif * h * Real.exp θp) ≤
      Real.exp (|α| * R * T) * (Λ_unif * Real.exp θp) ^ 2 *
        Real.exp (Λ_unif * T * Real.exp θp) * h ^ 2 := by
    have hexp1 : Real.exp (-(Λ_unif * h)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hexp2 : Real.exp (|α| * R * h) ≤ Real.exp (|α| * R * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hhT (by positivity))
    have hphi := bennettPhi_le_sq_mul_exp_abs (Λ_unif * h * Real.exp θp)
    have ha : |Λ_unif * h * Real.exp θp| = Λ_unif * h * Real.exp θp :=
      abs_of_nonneg (by positivity)
    rw [ha] at hphi
    have hphi_le : bennettPhi (Λ_unif * h * Real.exp θp) ≤
        (Λ_unif * Real.exp θp) ^ 2 * Real.exp (Λ_unif * T * Real.exp θp) * h ^ 2 := by
      have hexp3 : Real.exp (Λ_unif * h * Real.exp θp) ≤ Real.exp (Λ_unif * T * Real.exp θp) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hhT hΛ.le) (Real.exp_nonneg _))
      calc
        bennettPhi (Λ_unif * h * Real.exp θp)
            ≤ (Λ_unif * h * Real.exp θp) ^ 2 * Real.exp (Λ_unif * h * Real.exp θp) := hphi
        _ ≤ (Λ_unif * h * Real.exp θp) ^ 2 * Real.exp (Λ_unif * T * Real.exp θp) :=
            mul_le_mul_of_nonneg_left hexp3 (sq_nonneg _)
        _ = (Λ_unif * Real.exp θp) ^ 2 * Real.exp (Λ_unif * T * Real.exp θp) * h ^ 2 := by ring
    calc
      Real.exp (|α| * R * h) * Real.exp (-(Λ_unif * h)) * bennettPhi (Λ_unif * h * Real.exp θp)
          ≤ Real.exp (|α| * R * T) * 1 *
              ((Λ_unif * Real.exp θp) ^ 2 * Real.exp (Λ_unif * T * Real.exp θp) * h ^ 2) :=
            mul_le_mul (mul_le_mul hexp2 hexp1 (Real.exp_nonneg _) (Real.exp_nonneg _))
              hphi_le (bennettPhi_nonneg _) (by positivity)
      _ = Real.exp (|α| * R * T) * (Λ_unif * Real.exp θp) ^ 2 *
            Real.exp (Λ_unif * T * Real.exp θp) * h ^ 2 := by ring
  dsimp only [C]
  linarith

/-! ### 3. State-Dependent Mark Counts and Compensator Regularity -/

/-- Number of marks among the first `k` uniformized clock events falling in the state-dependent
target subset `B (coupledWalk Q ω j).2`. -/
def markCount {K : ℕ} (Q : MultiServerFCFS K)
    (B : (Fin K → ℕ) → Set ℝ) (ω : CoupledSample K) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, by classical exact if ω.2.2 j ∈ B (coupledWalk Q ω j).2 then 1 else 0

/-- Unfolding lemma for `markCount`. -/
theorem markCount_def {K : ℕ} (Q : MultiServerFCFS K)
    (B : (Fin K → ℕ) → Set ℝ) (ω : CoupledSample K) (k : ℕ) :
    markCount Q B ω k =
      ∑ j ∈ Finset.range k, by
        classical exact if ω.2.2 j ∈ B (coupledWalk Q ω j).2 then 1 else 0 := by
  classical
  simp only [markCount]

/-- At `k = 0`, `markCount Q B ω 0 = 0`. -/
@[simp]
theorem markCount_zero {K : ℕ} (Q : MultiServerFCFS K)
    (B : (Fin K → ℕ) → Set ℝ) (ω : CoupledSample K) :
    markCount Q B ω 0 = 0 := by
  simp [markCount]

/-- `markCount Q B ω` is monotone in `k`. -/
theorem markCount_mono {K : ℕ} (Q : MultiServerFCFS K)
    (B : (Fin K → ℕ) → Set ℝ) (ω : CoupledSample K) :
    Monotone (markCount Q B ω) := fun _ _ hmn ↦
  Finset.sum_le_sum_of_subset (Finset.range_mono hmn)

/-- Increment bound `markCount Q B ω b - markCount Q B ω a ≤ b - a` for `a ≤ b`. -/
theorem markCount_sub_le {K : ℕ} (Q : MultiServerFCFS K)
    (B : (Fin K → ℕ) → Set ℝ) (ω : CoupledSample K) {a b : ℕ} (hab : a ≤ b) :
    markCount Q B ω b - markCount Q B ω a ≤ b - a := by
  classical
  have hsum : markCount Q B ω b - markCount Q B ω a =
      ∑ j ∈ Finset.Ico a b, if ω.2.2 j ∈ B (coupledWalk Q ω j).2 then 1 else 0 := by
    have hsplit : Finset.range b = Finset.range a ∪ Finset.Ico a b := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range a) (Finset.Ico a b) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range] at hj1
      simp only [Finset.mem_Ico] at hj2
      omega
    rw [markCount, markCount, hsplit, Finset.sum_union hdisj, add_tsub_cancel_left]
  rw [hsum]
  calc
    ∑ j ∈ Finset.Ico a b, (if ω.2.2 j ∈ B (coupledWalk Q ω j).2 then 1 else 0)
        ≤ ∑ _j ∈ Finset.Ico a b, (1 : ℕ) :=
          Finset.sum_le_sum fun j _ ↦ by split_ifs <;> omega
    _ = b - a := by simp

/-- Prefix congruence of `coupledWalk`: agreeing on initial state `u₀` and the first `n` marks
implies agreement of `coupledWalk` through step `n`. -/
theorem coupledWalk_congr_lt {K : ℕ} (Q : MultiServerFCFS K) {ω₁ ω₂ : CoupledSample K}
    (hu : ω₁.1 = ω₂.1) {n : ℕ} (hξ : ∀ j < n, ω₁.2.2 j = ω₂.2.2 j) :
    ∀ k ≤ n, coupledWalk Q ω₁ k = coupledWalk Q ω₂ k := by
  intro k hk
  induction k with
  | zero => rw [coupledWalk_zero, coupledWalk_zero, hu]
  | succ k ih =>
    rw [coupledWalk_succ, coupledWalk_succ, ih (Nat.le_of_succ_le hk), hξ k hk]

/-- Prefix congruence of `markCount`: agreeing on initial state `u₀` and the first `n` marks
implies agreement of `markCount Q B` at step `n`. -/
theorem markCount_congr_lt {K : ℕ} (Q : MultiServerFCFS K) (B : (Fin K → ℕ) → Set ℝ)
    {ω₁ ω₂ : CoupledSample K} (hu : ω₁.1 = ω₂.1) {n : ℕ}
    (hξ : ∀ j < n, ω₁.2.2 j = ω₂.2.2 j) :
    markCount Q B ω₁ n = markCount Q B ω₂ n := by
  classical
  rw [markCount_def, markCount_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < n := Finset.mem_range.mp hj
  rw [hξ j hj_lt, coupledWalk_congr_lt Q hu hξ j hj_lt.le]

/-- Measurability of `markCount Q B · k` on `CoupledSample K`. -/
theorem measurable_markCount {K : ℕ} (Q : MultiServerFCFS K) (B : (Fin K → ℕ) → Set ℝ)
    (hB : ∀ y, MeasurableSet (B y)) (k : ℕ) :
    Measurable (fun ω : CoupledSample K ↦ markCount Q B ω k) := by
  classical
  simp_rw [markCount_def]
  refine Finset.measurable_fun_sum _ fun j _ ↦ ?_
  let test : (Fin K → ℕ) × ℝ → ℕ := fun q ↦ if q.2 ∈ B q.1 then 1 else 0
  have htest : Measurable test := by
    change Measurable (Function.uncurry fun y x ↦ if x ∈ B y then 1 else 0)
    refine measurable_uncurry_of_countable_left (γ := ℕ) fun y ↦ ?_
    exact Measurable.ite (hB y) measurable_const measurable_const
  exact htest.comp ((measurable_snd.comp (measurable_coupledWalk Q j)).prodMk
    ((measurable_pi_apply j).comp measurable_snd.snd))

private lemma measurable_state_clockCount_dyadic_prod {K : ℕ} (t : ℝ≥0) :
    Measurable (fun p : {ω : CoupledSample K // ω.2.1 (Set.Ioc 0 t) < ∞} × ℝ ↦
      if p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ) then clockCount p.1.1 p.2.toNNReal else 0) := by
  let Ω₀ := {ω : CoupledSample K // ω.2.1 (Set.Ioc 0 t) < ∞}
  let u (n : ℕ) (s : ℝ) : ℝ≥0 := min t (((Nat.floor (s * 2 ^ n) + 1 : ℕ) : ℝ≥0) / 2 ^ n)
  have hu_ge : ∀ n (s : ℝ), s ∈ Set.Ioc (0 : ℝ) (t : ℝ) → s.toNNReal ≤ u n s := fun n s hs ↦ by
    refine le_min (Real.toNNReal_le_iff_le_coe.mpr hs.2) ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1.le, NNReal.coe_div, NNReal.coe_natCast,
      NNReal.coe_pow, NNReal.coe_ofNat, le_div_iff₀ (by positivity)]
    exact (Nat.lt_floor_add_one (s * 2 ^ n)).le.trans (by push_cast; rfl)
  have hu_anti : ∀ s : ℝ, Antitone (fun n ↦ u n s) := fun s m n hmn ↦ by
    induction n, hmn using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih =>
      refine (min_le_min_left t ?_).trans ih
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hfloor : Nat.floor (s * 2 ^ (n + 1)) ≤ 2 * Nat.floor (s * 2 ^ n) + 1 := by
        by_cases hs : 0 ≤ s
        · rw [← Nat.lt_succ_iff, Nat.floor_lt (by positivity)]
          have h1 : s * 2 ^ (n + 1) = 2 * (s * 2 ^ n) := by ring
          have h2 : (s * 2 ^ n) < (Nat.floor (s * 2 ^ n) : ℝ) + 1 := Nat.lt_floor_add_one _
          push_cast
          linarith
        · have hs' : s * 2 ^ (n + 1) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) (by positivity)
          rw [Nat.floor_of_nonpos hs']
          exact Nat.zero_le _
      have hnat : (Nat.floor (s * 2 ^ (n + 1)) + 1) * 2 ^ n ≤
          (Nat.floor (s * 2 ^ n) + 1) * 2 ^ (n + 1) := by
        calc
          (Nat.floor (s * 2 ^ (n + 1)) + 1) * 2 ^ n
              ≤ (2 * Nat.floor (s * 2 ^ n) + 2) * 2 ^ n :=
                Nat.mul_le_mul_right (2 ^ n) (by linarith [hfloor])
          _ = (Nat.floor (s * 2 ^ n) + 1) * 2 ^ (n + 1) := by rw [pow_succ']; ring
      exact_mod_cast hnat
  have hu_tendsto : ∀ s ∈ Set.Ioc (0 : ℝ) (t : ℝ),
      Tendsto (fun n ↦ u n s) atTop (𝓝 s.toNNReal) := fun s hs ↦ by
    have hlim :
        Tendsto (fun n : ℕ ↦ ((Nat.floor (s * 2 ^ n) + 1 : ℕ) : ℝ) / 2 ^ n) atTop (𝓝 s) := by
      have hsub : ∀ n : ℕ, s ≤ ((Nat.floor (s * 2 ^ n) + 1 : ℕ) : ℝ) / 2 ^ n ∧
          ((Nat.floor (s * 2 ^ n) + 1 : ℕ) : ℝ) / 2 ^ n ≤ s + (2⁻¹ : ℝ) ^ n := fun n ↦ by
        rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
        refine ⟨(Nat.lt_floor_add_one _).le.trans (by push_cast; rfl), ?_⟩
        have hfl := Nat.floor_le (mul_nonneg hs.1.le (by positivity : (0 : ℝ) ≤ 2 ^ n))
        have : (s + (2⁻¹ : ℝ) ^ n) * 2 ^ n = s * 2 ^ n + 1 := by
          rw [add_mul, inv_pow, inv_mul_cancel₀ (by positivity)]
        push_cast
        linarith
      have h0 : Tendsto (fun n : ℕ ↦ s + (2⁻¹ : ℝ) ^ n) atTop (𝓝 (s + 0)) :=
        tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      rw [add_zero] at h0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun n ↦ (hsub n).1) (fun n ↦ (hsub n).2)
    have hlim_nn : Tendsto (fun n : ℕ ↦ ((Nat.floor (s * 2 ^ n) + 1 : ℕ) : ℝ≥0) / 2 ^ n)
        atTop (𝓝 s.toNNReal) := by
      rw [← NNReal.tendsto_coe]
      simpa only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat,
        Real.coe_toNNReal s hs.1.le] using hlim
    have hmin : Tendsto (fun n ↦ min t (((Nat.floor (s * 2 ^ n) + 1 : ℕ) : ℝ≥0) / 2 ^ n))
        atTop (𝓝 (min t s.toNNReal)) := tendsto_const_nhds.min hlim_nn
    rwa [min_eq_right (Real.toNNReal_le_iff_le_coe.mpr hs.2)] at hmin
  have hmeas_approx :
      ∀ n : ℕ, Measurable (fun p : Ω₀ × ℝ ↦ p.1.1.2.1 (Set.Ioc 0 (u n p.2))) := by
    intro n
    let f : Ω₀ × ℕ → ℝ≥0∞ := fun p ↦ p.1.1.2.1 (Set.Ioc 0 (min t ((p.2 + 1 : ℕ) / 2 ^ n)))
    have hf : Measurable f := measurable_uncurry_of_countable_left (f := fun k (ω : Ω₀) ↦
        ω.1.2.1 (Set.Ioc 0 (min t ((k + 1 : ℕ) / 2 ^ n))))
      (fun k ↦ ((Measure.measurable_coe measurableSet_Ioc).comp measurable_snd.fst).comp
        measurable_subtype_coe)
      |>.comp (measurable_snd.prodMk measurable_fst)
    have hfl : Measurable (fun s : ℝ ↦ Nat.floor (s * 2 ^ n)) :=
      Measurable.nat_floor (measurable_id.mul_const _)
    exact hf.comp (measurable_fst.prodMk (hfl.comp measurable_snd))
  have heq : (fun p : Ω₀ × ℝ ↦
      if p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ) then p.1.1.2.1 (Set.Ioc 0 p.2.toNNReal) else 0) =
      fun p : Ω₀ × ℝ ↦ if p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ) then
        ⨅ n : ℕ, p.1.1.2.1 (Set.Ioc 0 (u n p.2)) else 0 := by
    ext ⟨ω, s⟩
    split_ifs with hs
    · have hinter : Set.Ioc 0 s.toNNReal = ⋂ n : ℕ, Set.Ioc 0 (u n s) := by
        ext x
        simp only [Set.mem_Ioc, Set.mem_iInter]
        refine ⟨fun ⟨hx0, hxs⟩ n ↦ ⟨hx0, hxs.trans (hu_ge n s hs)⟩, fun hx ↦ ?_⟩
        refine ⟨(hx 0).1, ?_⟩
        exact le_of_tendsto_of_tendsto' tendsto_const_nhds (hu_tendsto s hs) fun n ↦ (hx n).2
      have hanti_set : Antitone (fun n : ℕ ↦ Set.Ioc 0 (u n s)) :=
        fun _ _ hmn ↦ Set.Ioc_subset_Ioc_right (hu_anti s hmn)
      have hfin : ω.1.2.1 (Set.Ioc 0 (u 0 s)) ≠ ∞ :=
        (measure_mono (Set.Ioc_subset_Ioc_right (min_le_left _ _))).trans_lt ω.2 |>.ne
      have htend := tendsto_measure_iInter_atTop
        (fun _ ↦ measurableSet_Ioc.nullMeasurableSet) hanti_set ⟨0, hfin⟩
      rw [← hinter] at htend
      have htend_inf : Tendsto (fun n ↦ ω.1.2.1 (Set.Ioc 0 (u n s))) atTop
          (𝓝 (⨅ n : ℕ, ω.1.2.1 (Set.Ioc 0 (u n s)))) :=
        tendsto_atTop_iInf fun _ _ hmn ↦ measure_mono (Set.Ioc_subset_Ioc_right (hu_anti s hmn))
      exact tendsto_nhds_unique htend htend_inf
    · rfl
  have hm_enn : Measurable (fun p : Ω₀ × ℝ ↦
      if p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ) then p.1.1.2.1 (Set.Ioc 0 p.2.toNNReal) else 0) := by
    rw [heq]
    exact Measurable.ite (measurable_snd measurableSet_Ioc) (Measurable.iInf hmeas_approx)
      measurable_const
  have hfloor : (fun p : Ω₀ × ℝ ↦
      if p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ) then clockCount p.1.1 p.2.toNNReal else 0) =
      fun p : Ω₀ × ℝ ↦ if p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ) then
        ⌊(if p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ) then
          p.1.1.2.1 (Set.Ioc 0 p.2.toNNReal) else 0).toNNReal⌋₊ else 0 := by
    ext ⟨ω, s⟩
    split_ifs with hs
    · simp only [clockCount_apply]
    · rfl
  rw [hfloor]
  exact Measurable.ite (measurable_snd measurableSet_Ioc)
    (Measurable.nat_floor hm_enn.ennreal_toNNReal) measurable_const

/-- Compensator functional `∫_0^t rate (auxQueue Q s.toNNReal ω)` truncated to `0` on
infinite-clock samples so it is everywhere strongly measurable on `CoupledSample K`. -/
def stateCompensator {K : ℕ} (Q : MultiServerFCFS K)
    (rate : (Fin K → ℕ) → ℝ) (t : ℝ≥0) (ω : CoupledSample K) : ℝ := by
  classical
  exact if ω.2.1 (Set.Ioc 0 t) < ∞ then
    ∫ s in (0 : ℝ)..(t : ℝ), rate (auxQueue Q s.toNNReal ω)
  else 0

/-- Unfolding lemma for `stateCompensator`. -/
theorem stateCompensator_def {K : ℕ} (Q : MultiServerFCFS K)
    (rate : (Fin K → ℕ) → ℝ) (t : ℝ≥0) (ω : CoupledSample K) :
    stateCompensator Q rate t ω = by
      classical
      exact if ω.2.1 (Set.Ioc 0 t) < ∞ then
        ∫ s in (0 : ℝ)..(t : ℝ), rate (auxQueue Q s.toNNReal ω)
      else 0 := by
  classical
  simp only [stateCompensator]

/-- Strong measurability of `stateCompensator Q rate t` on `CoupledSample K`. -/
theorem stronglyMeasurable_stateCompensator {K : ℕ} (Q : MultiServerFCFS K)
    (rate : (Fin K → ℕ) → ℝ) (t : ℝ≥0) :
    StronglyMeasurable (stateCompensator Q rate t) := by
  classical
  let S₀ : Set (CoupledSample K) := {ω | ω.2.1 (Set.Ioc 0 t) < ∞}
  have hS₀ : MeasurableSet S₀ :=
    ((Measure.measurable_coe measurableSet_Ioc).comp measurable_snd.fst) measurableSet_Iio
  let Ω₀ := {ω : CoupledSample K // ω ∈ S₀}
  let g₀ : Ω₀ → ℝ → ℝ := fun ω s ↦
    if s ∈ Set.Ioc (0 : ℝ) (t : ℝ) then rate (auxQueue Q s.toNNReal ω.1) else 0
  have hm_g₀ : StronglyMeasurable (Function.uncurry g₀) := by
    have hm_clk := measurable_state_clockCount_dyadic_prod (K := K) t
    have hm_walk : Measurable (fun q : Ω₀ × ℕ ↦ rate (coupledWalk Q q.1.1 q.2).2) := by
      refine measurable_uncurry_of_countable_left (f := fun k (ω : Ω₀) ↦
          rate (coupledWalk Q ω.1 k).2) (fun k ↦ ?_) |>.comp (measurable_snd.prodMk measurable_fst)
      exact Measurable.of_discrete.comp
        ((measurable_snd.comp (measurable_coupledWalk Q k)).comp measurable_subtype_coe)
    have hm_val : Measurable (fun q : Ω₀ × ℝ ↦
        rate (coupledWalk Q q.1.1
          (if q.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ) then clockCount q.1.1 q.2.toNNReal else 0)).2) :=
      hm_walk.comp (measurable_fst.prodMk hm_clk)
    have heq : Function.uncurry g₀ = fun q : Ω₀ × ℝ ↦
        if q.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ) then
          rate (coupledWalk Q q.1.1
            (if q.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ) then clockCount q.1.1 q.2.toNNReal else 0)).2
        else 0 := by
      ext ⟨ω, s⟩
      dsimp [g₀]
      split_ifs with hs
      · rw [auxQueue_def]
      · rfl
    rw [heq]
    exact (Measurable.ite (measurable_snd measurableSet_Ioc)
      hm_val measurable_const).stronglyMeasurable
  have hsm_int : StronglyMeasurable (fun ω : Ω₀ ↦
      ∫ s : ℝ, g₀ ω s ∂(volume.restrict (Set.Ioc 0 (t : ℝ)))) :=
    hm_g₀.integral_prod_right
  let F : CoupledSample K → ℝ := S₀.indicator (fun ω ↦
    if h : ω ∈ S₀ then ∫ s : ℝ, g₀ ⟨ω, h⟩ s ∂(volume.restrict (Set.Ioc 0 (t : ℝ))) else 0)
  have hF_meas : StronglyMeasurable F := by
    refine StronglyMeasurable.indicator ?_ hS₀
    rw [stronglyMeasurable_iff_measurable]
    intro s hs
    have hpre : (fun ω : CoupledSample K ↦
        if h : ω ∈ S₀ then
          ∫ r : ℝ, g₀ ⟨ω, h⟩ r ∂(volume.restrict (Set.Ioc 0 (t : ℝ)))
        else 0) ⁻¹' s =
        Subtype.val '' ((fun ω : Ω₀ ↦
          ∫ r : ℝ, g₀ ω r ∂(volume.restrict (Set.Ioc 0 (t : ℝ)))) ⁻¹' s) ∪
        (if (0 : ℝ) ∈ s then S₀ᶜ else ∅) := by
      ext ω
      by_cases hω : ω ∈ S₀
      · simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists]
        rw [dite_eq_left_of_eq_true (eq_true hω)]
        constructor
        · intro h
          exact Or.inl ⟨ω, hω, h, rfl⟩
        · rintro (⟨x, hx, hxs, rfl⟩ | hmem)
          · exact hxs
          · split_ifs at hmem with h0 <;> [exact absurd hω hmem; exact False.elim hmem]
      · simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists]
        rw [dite_eq_right_of_eq_false (eq_false hω)]
        by_cases h0 : (0 : ℝ) ∈ s
        · simp [h0, hω]
        · simp [h0, hω]
    rw [hpre]
    have hsub : MeasurableSet (Subtype.val ''
        ((fun ω : Ω₀ ↦
          ∫ r : ℝ, g₀ ω r ∂(volume.restrict (Set.Ioc 0 (t : ℝ)))) ⁻¹' s)) :=
      MeasurableEmbedding.subtype_coe hS₀ |>.measurableSet_image.mpr (hsm_int.measurable hs)
    exact hsub.union (by split_ifs <;> [exact hS₀.compl; exact .empty])
  have hF_eq : stateCompensator Q rate t = F := by
    funext ω
    dsimp only [F]
    rw [stateCompensator_def]
    by_cases hω : ω ∈ S₀
    · have hω' : ω.2.1 (Set.Ioc 0 t) < ∞ := hω
      simp only [Set.indicator_of_mem hω, hω, ↓reduceDIte,
        intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hω' hnot]
      refine (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_).symm
      dsimp only [g₀]
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd hs hnot
    · have hω' : ¬ ω.2.1 (Set.Ioc 0 t) < ∞ := hω
      simp [Set.indicator_of_notMem hω, hω']
  rwa [hF_eq]

/-- Identification of `stateCompensator` evaluated on the revealed history projection with the
continuous-time compensator integral `∫_0^t rate (auxQueue Q s.toNNReal ω)`. -/
theorem stateCompensator_eq_integral {K : ℕ} (Q : MultiServerFCFS K)
    (rate : (Fin K → ℕ) → ℝ) {t : ℝ≥0} (ω : CoupledSample K)
    (hfin : ω.2.1 (Set.Ioc 0 t) < ∞) :
    let hproj : CoupledSample K :=
      (ω.1, (ω.2.1).restrict (Set.Ioc 0 t),
        fun r ↦ if r < clockCount ω t then ω.2.2 r else 0)
    stateCompensator Q rate t hproj =
      ∫ s in (0 : ℝ)..(t : ℝ), rate (auxQueue Q s.toNNReal ω) := by
  classical
  intro hproj
  have hfin_p : hproj.2.1 (Set.Ioc 0 t) < ∞ := by
    simpa only [hproj, Measure.restrict_apply measurableSet_Ioc, Set.inter_self] using hfin
  rw [stateCompensator_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hfin_p hnot]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
  rw [Set.uIoc_of_le (NNReal.coe_nonneg t)] at hs
  have hs_le : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
  have hm_eq : hproj.2.1 (Set.Ioc 0 s.toNNReal) = ω.2.1 (Set.Ioc 0 s.toNNReal) := by
    simp only [hproj, Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hs_le)]
  have hclk_eq : clockCount hproj s.toNNReal = clockCount ω s.toNNReal := by
    rw [clockCount_apply, clockCount_apply, hm_eq]
  have hclk_le : clockCount ω s.toNNReal ≤ clockCount ω t := by
    rw [clockCount_apply, clockCount_apply]
    exact Nat.floor_mono (ENNReal.toNNReal_mono hfin.ne
      (measure_mono (Set.Ioc_subset_Ioc_right hs_le)))
  have hwalk := coupledWalk_congr_lt Q (ω₁ := hproj) (ω₂ := ω) rfl
    (fun j hj ↦ by dsimp only [hproj]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hj hnot)
    (clockCount ω s.toNNReal) hclk_le
  rw [auxQueue_def, auxQueue_def, hclk_eq, hwalk]

/-- Pathwise interval integrability of `s ↦ rate (auxQueue Q s.toNNReal ω)` on `[0, t]`. -/
theorem intervalIntegrable_rate_auxQueue {K : ℕ} (Q : MultiServerFCFS K)
    (rate : (Fin K → ℕ) → ℝ) (hr0 : ∀ y, 0 ≤ rate y) {R : ℝ} (hR : ∀ y, rate y ≤ R)
    (ω : CoupledSample K) (t : ℝ≥0) :
    IntervalIntegrable (fun s : ℝ ↦ rate (auxQueue Q s.toNNReal ω)) volume 0 (t : ℝ) := by
  have hmono : Monotone (fun s : ℝ ↦ ω.2.1 (Set.Ioc 0 s.toNNReal)) := fun s₁ s₂ h ↦
    measure_mono (Set.Ioc_subset_Ioc_right (Real.toNNReal_mono h))
  have hm_clock : Measurable (fun s : ℝ ↦ clockCount ω s.toNNReal) := by
    simpa only [clockCount_def] using Measurable.nat_floor (hmono.measurable.ennreal_toNNReal)
  have heq : (fun s : ℝ ↦ rate (auxQueue Q s.toNNReal ω)) =
      (fun k : ℕ ↦ rate (coupledWalk Q ω k).2) ∘ fun s : ℝ ↦ clockCount ω s.toNNReal := by
    ext s
    rw [Function.comp_apply, auxQueue_def]
  have hm_rate : Measurable (fun s : ℝ ↦ rate (auxQueue Q s.toNNReal ω)) := by
    rw [heq]
    exact Measurable.of_discrete.comp hm_clock
  have hR0 : 0 ≤ R := (hr0 (fun _ ↦ 0)).trans (hR (fun _ ↦ 0))
  refine IntervalIntegrable.mono_fun (intervalIntegrable_const (c := R))
    hm_rate.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (hr0 _), Real.norm_of_nonneg hR0]
  exact hR _

/-- Monotonicity of the integral compensator `t ↦ ∫_0^t rate (auxQueue Q s.toNNReal ω)`. -/
theorem compensator_mono {K : ℕ} (Q : MultiServerFCFS K)
    (rate : (Fin K → ℕ) → ℝ) (hr0 : ∀ y, 0 ≤ rate y) {R : ℝ} (hR : ∀ y, rate y ≤ R)
    (ω : CoupledSample K) :
    Monotone (fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ), rate (auxQueue Q s.toNNReal ω)) := by
  intro s t hst
  dsimp only
  have hint_t := intervalIntegrable_rate_auxQueue Q rate hr0 hR ω t
  have hint_st := hint_t.mono_set (by
    rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr hst), Set.uIcc_of_le (NNReal.coe_nonneg t)]
    exact Set.Icc_subset_Icc_left (NNReal.coe_nonneg s))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_rate_auxQueue Q rate hr0 hR ω s) hint_st]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr hst)
    fun u _ ↦ hr0 _)

/-- Global `R`-Lipschitz continuity of the integral compensator
`t ↦ ∫_0^t rate (auxQueue Q s.toNNReal ω)`. -/
theorem lipschitzWith_compensator {K : ℕ} (Q : MultiServerFCFS K)
    (rate : (Fin K → ℕ) → ℝ) (hr0 : ∀ y, 0 ≤ rate y) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ y, rate y ≤ R) (ω : CoupledSample K) :
    LipschitzWith ⟨R, hR0⟩
      (fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ), rate (auxQueue Q s.toNNReal ω)) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s t]
    exact this t s (le_of_not_ge hst)
  rw [Real.dist_eq, NNReal.dist_eq,
    abs_sub_comm (∫ u in (0 : ℝ)..(s : ℝ), rate (auxQueue Q u.toNNReal ω)), abs_sub_comm (s : ℝ),
    abs_of_nonneg (sub_nonneg.mpr (compensator_mono Q rate hr0 hR ω hst)),
    abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
  change (∫ u in (0 : ℝ)..(t : ℝ), rate (auxQueue Q u.toNNReal ω)) -
      (∫ u in (0 : ℝ)..(s : ℝ), rate (auxQueue Q u.toNNReal ω)) ≤ R * ((t : ℝ) - (s : ℝ))
  have hint_t := intervalIntegrable_rate_auxQueue Q rate hr0 hR ω t
  have hint_s := intervalIntegrable_rate_auxQueue Q rate hr0 hR ω s
  have hint_st := hint_t.mono_set (by
    rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr hst), Set.uIcc_of_le (NNReal.coe_nonneg t)]
    exact Set.Icc_subset_Icc_left (NNReal.coe_nonneg s))
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint_s hint_st
  have hsub_eq :
      (∫ u in (0 : ℝ)..(t : ℝ), rate (auxQueue Q u.toNNReal ω)) -
        (∫ u in (0 : ℝ)..(s : ℝ), rate (auxQueue Q u.toNNReal ω)) =
        ∫ u in (s : ℝ)..(t : ℝ), rate (auxQueue Q u.toNNReal ω) := by
    linarith
  rw [hsub_eq]
  refine (intervalIntegral.integral_mono_on (NNReal.coe_le_coe.mpr hst) hint_st
    (intervalIntegrable_const (c := R)) fun u _ ↦ hR _).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

end Papers.arxiv_2011_10521
