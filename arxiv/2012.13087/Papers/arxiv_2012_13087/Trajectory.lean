module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sarowar Morshed, Sabbir Ahmad, Md
   Noor-E-Alam, "Stochastic Steepest Descent Methods for Linear Systems: Greedy Sampling &
   Momentum", arXiv:2012.13087 (v1), https://arxiv.org/abs/2012.13087. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.Kernel.IonescuTulcea.Traj
public import Papers.arxiv_2012_13087.Defs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Markov Trajectory Probability Space for SSD and SSDM

Constructs the canonical infinite-horizon Markov trajectory probability measures for Stochastic
Steepest Descent (`SSD`) and Stochastic Steepest Descent with Momentum (`SSDM`) via Mathlib's
Ionescu–Tulcea theorem (`ProbabilityTheory.Kernel.trajMeasure`):

1. **General finite-dictionary Markov kernels and trajectory laws** (`stepKernel`, `trajLaw`):
   maps a finite trajectory prefix `Π _i : Finset.Iic k, State` to a probability mass function on
   `Fin q` and pushes it forward along a measurable transition map.
2. **Initial-state and one-step tower expectation identities** (`integral_zero_trajLaw`,
   `integral_zero_trajLaw_dirac`, `integral_succ_trajLaw`, `integral_eval_succ_trajLaw`,
   `integral_le_pow_mul_of_one_step`): exact conditional expectation expansion and geometric
   Lyapunov contraction.
3. **Finite-support almost-everywhere invariance and automatic integrability** from deterministic
   initial states `Measure.dirac s₀` (`ae_mem_finset_frestrictLe_trajLaw_dirac`,
   `ae_invariant_trajLaw_dirac`, `integrable_frestrictLe_trajLaw_dirac`,
   `integrable_eval_trajLaw_dirac`, `integrable_pair_succ_trajLaw_dirac`): because each step
   branches over `Fin q`, every finite prefix `frestrictLe k x` takes values almost everywhere in a
   deterministic finite set `S_k`, discharging all integrability and measurable-invariance side
   conditions automatically.
4. **Concrete `SketchProblem` trajectory laws** (`SketchProblem.ssdTrajLawOfMeasure`,
   `SketchProblem.ssdTrajLaw`, `SketchProblem.ssdmTrajLaw`): Borel measurability of the single-step
   `ssdStep` and `ssdmStep` maps and specialized initial/tower/invariance APIs.

## Main declarations

- `Papers.«arxiv-2012.13087».stepKernel`, `Papers.«arxiv-2012.13087».trajLaw`,
  `Papers.«arxiv-2012.13087».integral_zero_trajLaw`,
  `Papers.«arxiv-2012.13087».integral_zero_trajLaw_dirac`,
  `Papers.«arxiv-2012.13087».integral_succ_trajLaw`,
  `Papers.«arxiv-2012.13087».integral_eval_succ_trajLaw`,
  `Papers.«arxiv-2012.13087».integral_le_pow_mul_of_one_step`
- `Papers.«arxiv-2012.13087».ae_mem_finset_frestrictLe_trajLaw_dirac`,
  `Papers.«arxiv-2012.13087».ae_invariant_trajLaw_dirac`,
  `Papers.«arxiv-2012.13087».integrable_frestrictLe_trajLaw_dirac`,
  `Papers.«arxiv-2012.13087».integrable_eval_trajLaw_dirac`,
  `Papers.«arxiv-2012.13087».integrable_pair_succ_trajLaw_dirac`
- `Papers.«arxiv-2012.13087».SketchProblem.ssdTrajLawOfMeasure`,
  `Papers.«arxiv-2012.13087».SketchProblem.ssdTrajLaw`,
  `Papers.«arxiv-2012.13087».SketchProblem.ssdmTrajLaw`

## Source correspondence

- `sample.tex`:
  - Section 3 & Section 4, Algorithms 1–2 (`alg:ssd`, `alg:SSDM`): state-dependent sketching rules
    $\mathcal{R}$ and stochastic update trajectories $\{x_k\}_{k \ge 0}$.
  - Section 5, Theorems 8–15: tower expectation
    $\mathbb{E}[\,\cdot\,] = \mathbb{E}[\mathbb{E}_i[\,\cdot\,]]$,
    range invariance along trajectories, and geometric expectation decay from deterministic (`x_0`)
    or random (`\mu_0` in Theorem 9) initial iterates.

## Formalization notes

None in the scope of this module.
-/

public section

namespace Papers.arxiv_2012_13087

open Matrix MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal

section GeneralTrajectorySpace

private abbrev lastIdx (k : ℕ) : Finset.Iic k := ⟨k, Finset.mem_Iic.mpr le_rfl⟩

private theorem measurable_prod_fin {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {q : ℕ} {f : α → Fin q → β} (hf : ∀ i : Fin q, Measurable fun a ↦ f a i) :
    Measurable fun p : α × Fin q ↦ f p.1 p.2 := by
  intro s hs
  have heq : (fun p : α × Fin q ↦ f p.1 p.2) ⁻¹' s =
      ⋃ i : Fin q, ((fun a ↦ f a i) ⁻¹' s) ×ˢ ({i} : Set (Fin q)) := by
    ext ⟨a, i⟩
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦ (hf i hs).prod (measurableSet_singleton i)

private theorem measurable_rule_toReal {State : Type*} [MeasurableSpace State] {q : ℕ}
    {rule : (k : ℕ) → (Π _i : Finset.Iic k, State) → PMF (Fin q)}
    (hrule : ∀ k, Measurable (fun pref ↦ (rule k pref).toMeasure)) (k : ℕ) (i : Fin q) :
    Measurable fun pref ↦ ((rule k pref) i).toReal := by
  have heq : (fun pref ↦ (rule k pref) i) = fun pref ↦ ((rule k pref).toMeasure) {i} := by
    ext pref
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]
  exact ENNReal.measurable_toReal.comp
    (heq ▸ (Measure.measurable_coe (measurableSet_singleton i)).comp (hrule k))

/-- One-step Markov kernel mapping a finite trajectory prefix `Π _i : Finset.Iic k, State` to the
pushforward of the sketching distribution `rule k pref` under `step k pref`. -/
noncomputable def stepKernel {State : Type*} [MeasurableSpace State] {q : ℕ}
    (rule : (k : ℕ) → (Π _i : Finset.Iic k, State) → PMF (Fin q))
    (hrule : ∀ k, Measurable (fun pref ↦ (rule k pref).toMeasure))
    (step : (k : ℕ) → (Π _i : Finset.Iic k, State) → Fin q → State)
    (hstep : ∀ k, Measurable (fun p : (Π _i : Finset.Iic k, State) × Fin q ↦ step k p.1 p.2))
    (k : ℕ) : Kernel (Π _i : Finset.Iic k, State) State where
  toFun pref := (rule k pref).toMeasure.map (step k pref)
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun pref ↦ ((rule k pref).toMeasure.map (step k pref)) s) =
        fun pref ↦ ∑ i : Fin q, ((rule k pref) i) * (if step k pref i ∈ s then 1 else 0) := by
      ext pref
      have hsp : Measurable (step k pref) :=
        (hstep k).comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hsp hs]
      have hfin : (step k pref ⁻¹' s).Finite := Set.toFinite _
      rw [← hfin.coe_toFinset, PMF.toMeasure_apply_finset]
      have hsum : ∑ i ∈ hfin.toFinset, (rule k pref) i =
          ∑ i : Fin q, (rule k pref) i * (if step k pref i ∈ s then 1 else 0) := by
        calc ∑ i ∈ hfin.toFinset, (rule k pref) i
            = ∑ i ∈ Finset.univ with i ∈ hfin.toFinset, (rule k pref) i := by
              congr 1; ext i; simp
          _ = ∑ i : Fin q, if i ∈ hfin.toFinset then (rule k pref) i else 0 := by
              rw [Finset.sum_filter]
          _ = ∑ i : Fin q, (rule k pref) i * (if step k pref i ∈ s then 1 else 0) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [hfin.mem_toFinset, Set.mem_preimage]
              split_ifs <;> simp
      simpa using hsum
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hmi : Measurable (fun pref ↦ (rule k pref) i) := by
      have h1 : (fun pref ↦ (rule k pref) i) = fun pref ↦ ((rule k pref).toMeasure) {i} := by
        ext pref; rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]
      rw [h1]
      exact (Measure.measurable_coe (measurableSet_singleton i)).comp (hrule k)
    have hms : MeasurableSet {pref | step k pref i ∈ s} :=
      ((hstep k).comp (measurable_id.prodMk measurable_const)) hs
    exact hmi.mul (Measurable.ite hms measurable_const measurable_const)

/-- Each `stepKernel` is a Markov kernel. -/
theorem isMarkovKernel_stepKernel {State : Type*} [MeasurableSpace State] {q : ℕ}
    (rule : (k : ℕ) → (Π _i : Finset.Iic k, State) → PMF (Fin q))
    (hrule : ∀ k, Measurable (fun pref ↦ (rule k pref).toMeasure))
    (step : (k : ℕ) → (Π _i : Finset.Iic k, State) → Fin q → State)
    (hstep : ∀ k, Measurable (fun p : (Π _i : Finset.Iic k, State) × Fin q ↦ step k p.1 p.2))
    (k : ℕ) : IsMarkovKernel (stepKernel rule hrule step hstep k) := by
  refine ⟨fun pref ↦ ⟨?_⟩⟩
  have hsp : Measurable (step k pref) := (hstep k).comp (measurable_const.prodMk measurable_id)
  have h1 : (stepKernel rule hrule step hstep k pref) Set.univ =
      ((rule k pref).toMeasure.map (step k pref)) Set.univ := rfl
  rw [h1, Measure.map_apply hsp MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- Infinite-horizon trajectory measure on `ℕ → State` induced by initial distribution `μ₀` and
Markov transition kernels `stepKernel`. -/
noncomputable def trajLaw {State : Type*} [MeasurableSpace State] {q : ℕ}
    (μ₀ : Measure State)
    (rule : (k : ℕ) → (Π _i : Finset.Iic k, State) → PMF (Fin q))
    (hrule : ∀ k, Measurable (fun pref ↦ (rule k pref).toMeasure))
    (step : (k : ℕ) → (Π _i : Finset.Iic k, State) → Fin q → State)
    (hstep : ∀ k, Measurable (fun p : (Π _i : Finset.Iic k, State) × Fin q ↦ step k p.1 p.2)) :
    Measure (ℕ → State) :=
  have : ∀ k, IsMarkovKernel (stepKernel rule hrule step hstep k) :=
    isMarkovKernel_stepKernel rule hrule step hstep
  Kernel.trajMeasure (X := fun _ ↦ State) μ₀ (stepKernel rule hrule step hstep)

/-- Definitional unfolding of `trajLaw`. -/
theorem trajLaw_def {State : Type*} [MeasurableSpace State] {q : ℕ}
    (μ₀ : Measure State)
    (rule : (k : ℕ) → (Π _i : Finset.Iic k, State) → PMF (Fin q))
    (hrule : ∀ k, Measurable (fun pref ↦ (rule k pref).toMeasure))
    (step : (k : ℕ) → (Π _i : Finset.Iic k, State) → Fin q → State)
    (hstep : ∀ k, Measurable (fun p : (Π _i : Finset.Iic k, State) × Fin q ↦ step k p.1 p.2)) :
    trajLaw μ₀ rule hrule step hstep =
      (have : ∀ k, IsMarkovKernel (stepKernel rule hrule step hstep k) :=
        isMarkovKernel_stepKernel rule hrule step hstep
      Kernel.trajMeasure (X := fun _ ↦ State) μ₀ (stepKernel rule hrule step hstep)) := by rfl

/-- `trajLaw` is a probability measure whenever `μ₀` is a probability measure. -/
instance isProbabilityMeasure_trajLaw {State : Type*} [MeasurableSpace State] {q : ℕ}
    (μ₀ : Measure State) [IsProbabilityMeasure μ₀]
    (rule : (k : ℕ) → (Π _i : Finset.Iic k, State) → PMF (Fin q))
    (hrule : ∀ k, Measurable (fun pref ↦ (rule k pref).toMeasure))
    (step : (k : ℕ) → (Π _i : Finset.Iic k, State) → Fin q → State)
    (hstep : ∀ k, Measurable (fun p : (Π _i : Finset.Iic k, State) × Fin q ↦ step k p.1 p.2)) :
    IsProbabilityMeasure (trajLaw μ₀ rule hrule step hstep) := by
  have : ∀ k, IsMarkovKernel (stepKernel rule hrule step hstep k) :=
    isMarkovKernel_stepKernel rule hrule step hstep
  rw [trajLaw_def]
  infer_instance

/-- `trajLaw` is `SFinite` whenever `μ₀` is `SFinite`. -/
instance sFinite_trajLaw {State : Type*} [MeasurableSpace State] {q : ℕ}
    (μ₀ : Measure State) [SFinite μ₀]
    (rule : (k : ℕ) → (Π _i : Finset.Iic k, State) → PMF (Fin q))
    (hrule : ∀ k, Measurable (fun pref ↦ (rule k pref).toMeasure))
    (step : (k : ℕ) → (Π _i : Finset.Iic k, State) → Fin q → State)
    (hstep : ∀ k, Measurable (fun p : (Π _i : Finset.Iic k, State) × Fin q ↦ step k p.1 p.2)) :
    SFinite (trajLaw μ₀ rule hrule step hstep) := by
  have : ∀ k, IsMarkovKernel (stepKernel rule hrule step hstep k) :=
    isMarkovKernel_stepKernel rule hrule step hstep
  rw [trajLaw_def]
  infer_instance

/-- The marginal of `trajLaw` at time `0` recovers the initial measure `μ₀`. -/
theorem trajLaw_map_eval_zero {State : Type*} [MeasurableSpace State] {q : ℕ}
    (μ₀ : Measure State)
    (rule : (k : ℕ) → (Π _i : Finset.Iic k, State) → PMF (Fin q))
    (hrule : ∀ k, Measurable (fun pref ↦ (rule k pref).toMeasure))
    (step : (k : ℕ) → (Π _i : Finset.Iic k, State) → Fin q → State)
    (hstep : ∀ k, Measurable (fun p : (Π _i : Finset.Iic k, State) × Fin q ↦ step k p.1 p.2)) :
    (trajLaw μ₀ rule hrule step hstep).map (fun x ↦ x 0) = μ₀ := by
  have : ∀ k, IsMarkovKernel (stepKernel rule hrule step hstep k) :=
    isMarkovKernel_stepKernel rule hrule step hstep
  let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ State)
  have heval : (fun x : ℕ → State ↦ x 0) = e ∘ frestrictLe (π := fun _ ↦ State) 0 := by
    ext x
    have hdef : (default : Finset.Iic 0).1 = 0 :=
      Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp (default : Finset.Iic 0).2)
    change x 0 = (frestrictLe (π := fun _ ↦ State) 0 x) default
    simp [frestrictLe_apply, hdef]
  have hf0 : (trajLaw μ₀ rule hrule step hstep).map (frestrictLe (π := fun _ ↦ State) 0) =
      μ₀.map e.symm := by
    rw [trajLaw_def, Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  rw [heval, ← Measure.map_map e.measurable (measurable_frestrictLe 0), hf0,
    Measure.map_map e.measurable e.symm.measurable]
  simp [e.self_comp_symm]

/-- Expectation of a time-`0` observable `ψ (x 0)` under `trajLaw` equals its integral under the
initial distribution `μ₀`. -/
theorem integral_zero_trajLaw {State : Type*} [MeasurableSpace State] {q : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ₀ : Measure State)
    (rule : (k : ℕ) → (Π _i : Finset.Iic k, State) → PMF (Fin q))
    (hrule : ∀ k, Measurable (fun pref ↦ (rule k pref).toMeasure))
    (step : (k : ℕ) → (Π _i : Finset.Iic k, State) → Fin q → State)
    (hstep : ∀ k, Measurable (fun p : (Π _i : Finset.Iic k, State) × Fin q ↦ step k p.1 p.2))
    {ψ : State → E} (hψ : AEStronglyMeasurable ψ μ₀) :
    ∫ x, ψ (x 0) ∂trajLaw μ₀ rule hrule step hstep = ∫ s, ψ s ∂μ₀ := by
  have hmap := trajLaw_map_eval_zero μ₀ rule hrule step hstep
  have hψ' : AEStronglyMeasurable ψ ((trajLaw μ₀ rule hrule step hstep).map (fun x ↦ x 0)) := by
    rwa [hmap]
  calc ∫ x, ψ (x 0) ∂trajLaw μ₀ rule hrule step hstep
      = ∫ s, ψ s ∂((trajLaw μ₀ rule hrule step hstep).map (fun x ↦ x 0)) :=
        (integral_map (measurable_pi_apply 0).aemeasurable hψ').symm
    _ = ∫ s, ψ s ∂μ₀ := by rw [hmap]

/-- Expectation of `ψ (x 0)` under `trajLaw (Measure.dirac s₀)` evaluates directly to `ψ s₀`. -/
@[simp]
theorem integral_zero_trajLaw_dirac {State : Type*} [MeasurableSpace State]
    [MeasurableSingletonClass State] {q : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s₀ : State)
    (rule : (k : ℕ) → (Π _i : Finset.Iic k, State) → PMF (Fin q))
    (hrule : ∀ k, Measurable (fun pref ↦ (rule k pref).toMeasure))
    (step : (k : ℕ) → (Π _i : Finset.Iic k, State) → Fin q → State)
    (hstep : ∀ k, Measurable (fun p : (Π _i : Finset.Iic k, State) × Fin q ↦ step k p.1 p.2))
    (ψ : State → E) :
    ∫ x, ψ (x 0) ∂trajLaw (Measure.dirac s₀) rule hrule step hstep = ψ s₀ := by
  have hψ : AEStronglyMeasurable ψ (Measure.dirac s₀) :=
    aestronglyMeasurable_const.congr (ae_eq_dirac ψ).symm
  rw [integral_zero_trajLaw (Measure.dirac s₀) rule hrule step hstep hψ, integral_dirac]

/-- Exact one-step tower expectation identity for any integrable functional of
`(frestrictLe k x, x (k + 1))` under `trajLaw`. -/
theorem integral_succ_trajLaw {State : Type*} [MeasurableSpace State] {q : ℕ}
    (μ₀ : Measure State) [IsProbabilityMeasure μ₀]
    (rule : (k : ℕ) → (Π _i : Finset.Iic k, State) → PMF (Fin q))
    (hrule : ∀ k, Measurable (fun pref ↦ (rule k pref).toMeasure))
    (step : (k : ℕ) → (Π _i : Finset.Iic k, State) → Fin q → State)
    (hstep : ∀ k, Measurable (fun p : (Π _i : Finset.Iic k, State) × Fin q ↦ step k p.1 p.2))
    (k : ℕ) {φ : (Π _i : Finset.Iic k, State) → State → ℝ}
    (hφ_meas : Measurable φ.uncurry)
    (hφ_int : Integrable (fun x : ℕ → State ↦ φ (frestrictLe k x) (x (k + 1)))
      (trajLaw μ₀ rule hrule step hstep)) :
    ∫ x, φ (frestrictLe k x) (x (k + 1)) ∂trajLaw μ₀ rule hrule step hstep =
      ∫ x, ∑ i : Fin q, (rule k (frestrictLe k x) i).toReal *
        φ (frestrictLe k x) (step k (frestrictLe k x) i)
      ∂trajLaw μ₀ rule hrule step hstep := by
  have : ∀ m, IsMarkovKernel (stepKernel rule hrule step hstep m) :=
    isMarkovKernel_stepKernel rule hrule step hstep
  set P := trajLaw μ₀ rule hrule step hstep
  set κ := stepKernel rule hrule step hstep
  have hcomp : P.map (frestrictLe k) ⊗ₘ κ k =
      P.map (fun x : ℕ → State ↦ (frestrictLe k x, x (k + 1))) :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  have hproj_meas : Measurable (fun x : ℕ → State ↦ (frestrictLe k x, x (k + 1))) := by
    fun_prop
  have hφ_int_map : Integrable φ.uncurry (P.map (frestrictLe k) ⊗ₘ κ k) := by
    rw [hcomp]
    exact (integrable_map_measure hφ_meas.aestronglyMeasurable hproj_meas.aemeasurable).mpr hφ_int
  have h1 : ∫ x, φ (frestrictLe k x) (x (k + 1)) ∂P =
      ∫ z, φ.uncurry z ∂(P.map (frestrictLe k) ⊗ₘ κ k) := by
    rw [hcomp, integral_map hproj_meas.aemeasurable hφ_meas.aestronglyMeasurable]
    rfl
  rw [h1, Measure.integral_compProd hφ_int_map]
  have h2 : ∀ pref : Π _i : Finset.Iic k, State,
      ∫ y, φ pref y ∂(κ k pref) =
        ∑ i : Fin q, (rule k pref i).toReal * φ pref (step k pref i) := by
    intro pref
    have hstep_pref : Measurable (step k pref) :=
      (hstep k).comp (measurable_const.prodMk measurable_id)
    have hφ_pref : AEStronglyMeasurable (φ pref) ((rule k pref).toMeasure.map (step k pref)) :=
      (hφ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    change ∫ y, φ pref y ∂((rule k pref).toMeasure.map (step k pref)) = _
    rw [integral_map hstep_pref.aemeasurable hφ_pref]
    have hfin : (rule k pref).support.Finite := Set.toFinite _
    have hint : Integrable (fun i ↦ φ pref (step k pref i)) (rule k pref).toMeasure := by
      rw [← (rule k pref).restrict_toMeasure_support]
      exact IntegrableOn.of_finite hfin
    rw [PMF.integral_eq_tsum _ _ hint, tsum_fintype]
    rfl
  have h3 : (fun a : Π _i : Finset.Iic k, State ↦ ∫ b, Function.uncurry φ (a, b) ∂(κ k a)) =
      fun pref ↦ ∑ i : Fin q, (rule k pref i).toReal * φ pref (step k pref i) :=
    funext h2
  rw [h3]
  have hsum_meas : Measurable (fun pref : Π _i : Finset.Iic k, State ↦
      ∑ i : Fin q, (rule k pref i).toReal * φ pref (step k pref i)) := by
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hφi : Measurable (fun pref ↦ φ pref (step k pref i)) :=
      hφ_meas.comp (measurable_id.prodMk ((hstep k).comp (measurable_id.prodMk measurable_const)))
    exact (measurable_rule_toReal hrule k i).mul hφi
  rw [integral_map (measurable_frestrictLe k).aemeasurable hsum_meas.aestronglyMeasurable]

/-- Specialized one-step tower expectation identity for an observable `ψ : State → ℝ` depending
only on `x (k + 1)`. -/
theorem integral_eval_succ_trajLaw {State : Type*} [MeasurableSpace State] {q : ℕ}
    (μ₀ : Measure State) [IsProbabilityMeasure μ₀]
    (rule : (k : ℕ) → (Π _i : Finset.Iic k, State) → PMF (Fin q))
    (hrule : ∀ k, Measurable (fun pref ↦ (rule k pref).toMeasure))
    (step : (k : ℕ) → (Π _i : Finset.Iic k, State) → Fin q → State)
    (hstep : ∀ k, Measurable (fun p : (Π _i : Finset.Iic k, State) × Fin q ↦ step k p.1 p.2))
    (k : ℕ) {ψ : State → ℝ} (hψ_meas : Measurable ψ)
    (hψ_int : Integrable (fun x : ℕ → State ↦ ψ (x (k + 1))) (trajLaw μ₀ rule hrule step hstep)) :
    ∫ x, ψ (x (k + 1)) ∂trajLaw μ₀ rule hrule step hstep =
      ∫ x, ∑ i : Fin q, (rule k (frestrictLe k x) i).toReal * ψ (step k (frestrictLe k x) i)
      ∂trajLaw μ₀ rule hrule step hstep :=
  integral_succ_trajLaw μ₀ rule hrule step hstep k (φ := fun _ y ↦ ψ y)
    (hψ_meas.comp measurable_snd) hψ_int

/-- Geometric expectation contraction under an almost-everywhere one-step Lyapunov bound. -/
theorem integral_le_pow_mul_of_one_step_ae {State : Type*} [MeasurableSpace State] {q : ℕ}
    (μ₀ : Measure State) [IsProbabilityMeasure μ₀]
    (rule : (k : ℕ) → (Π _i : Finset.Iic k, State) → PMF (Fin q))
    (hrule : ∀ k, Measurable (fun pref ↦ (rule k pref).toMeasure))
    (step : (k : ℕ) → (Π _i : Finset.Iic k, State) → Fin q → State)
    (hstep : ∀ k, Measurable (fun p : (Π _i : Finset.Iic k, State) × Fin q ↦ step k p.1 p.2))
    (V : State → ℝ) (hV_meas : Measurable V) (hV_nonneg : ∀ s, 0 ≤ V s)
    (hV_int : ∀ k, Integrable (fun x : ℕ → State ↦ V (x k)) (trajLaw μ₀ rule hrule step hstep))
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hdecay : ∀ k : ℕ, ∀ᵐ x ∂trajLaw μ₀ rule hrule step hstep,
      ∑ i : Fin q, (rule k (frestrictLe k x) i).toReal * V (step k (frestrictLe k x) i) ≤
        ρ * V (x k)) :
    ∀ k : ℕ, ∫ x, V (x k) ∂trajLaw μ₀ rule hrule step hstep ≤
      ρ ^ k * ∫ x, V (x 0) ∂trajLaw μ₀ rule hrule step hstep := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    set P := trajLaw μ₀ rule hrule step hstep
    rw [integral_eval_succ_trajLaw μ₀ rule hrule step hstep k hV_meas (hV_int (k + 1))]
    have hint_rhs : Integrable (fun x : ℕ → State ↦ ρ * V (x k)) P := (hV_int k).const_mul ρ
    have hint_lhs : Integrable (fun x : ℕ → State ↦ ∑ i : Fin q,
        (rule k (frestrictLe k x) i).toReal * V (step k (frestrictLe k x) i)) P := by
      have hmeas_lhs : AEStronglyMeasurable (fun x : ℕ → State ↦ ∑ i : Fin q,
          (rule k (frestrictLe k x) i).toReal * V (step k (frestrictLe k x) i)) P := by
        refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).aestronglyMeasurable
        exact ((measurable_rule_toReal hrule k i).comp (measurable_frestrictLe k)).mul
          (hV_meas.comp (((hstep k).comp (measurable_id.prodMk measurable_const)).comp
            (measurable_frestrictLe k)))
      refine hint_rhs.mono' hmeas_lhs ?_
      filter_upwards [hdecay k] with x hx
      have hnn : 0 ≤ ∑ i : Fin q, (rule k (frestrictLe k x) i).toReal *
          V (step k (frestrictLe k x) i) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg (hV_nonneg _)
      rw [Real.norm_of_nonneg hnn]
      exact hx
    calc ∫ x, ∑ i : Fin q, (rule k (frestrictLe k x) i).toReal * V (step k (frestrictLe k x) i) ∂P
        ≤ ∫ x, ρ * V (x k) ∂P := integral_mono_ae hint_lhs hint_rhs (hdecay k)
      _ = ρ * ∫ x, V (x k) ∂P := integral_const_mul ρ _
      _ ≤ ρ * (ρ ^ k * ∫ x, V (x 0) ∂P) := mul_le_mul_of_nonneg_left ih hρ
      _ = ρ ^ (k + 1) * ∫ x, V (x 0) ∂P := by rw [pow_succ', mul_assoc]

/-- Geometric expectation contraction under a pointwise one-step Lyapunov bound. -/
theorem integral_le_pow_mul_of_one_step {State : Type*} [MeasurableSpace State] {q : ℕ}
    (μ₀ : Measure State) [IsProbabilityMeasure μ₀]
    (rule : (k : ℕ) → (Π _i : Finset.Iic k, State) → PMF (Fin q))
    (hrule : ∀ k, Measurable (fun pref ↦ (rule k pref).toMeasure))
    (step : (k : ℕ) → (Π _i : Finset.Iic k, State) → Fin q → State)
    (hstep : ∀ k, Measurable (fun p : (Π _i : Finset.Iic k, State) × Fin q ↦ step k p.1 p.2))
    (V : State → ℝ) (hV_meas : Measurable V) (hV_nonneg : ∀ s, 0 ≤ V s)
    (hV_int : ∀ k, Integrable (fun x : ℕ → State ↦ V (x k)) (trajLaw μ₀ rule hrule step hstep))
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hdecay : ∀ (k : ℕ) (pref : Π _i : Finset.Iic k, State),
      ∑ i : Fin q, (rule k pref i).toReal * V (step k pref i) ≤
        ρ * V (pref ⟨k, Finset.mem_Iic.2 le_rfl⟩)) :
    ∀ k : ℕ, ∫ x, V (x k) ∂trajLaw μ₀ rule hrule step hstep ≤
      ρ ^ k * ∫ x, V (x 0) ∂trajLaw μ₀ rule hrule step hstep :=
  integral_le_pow_mul_of_one_step_ae μ₀ rule hrule step hstep V hV_meas hV_nonneg hV_int ρ hρ
    fun k ↦ Filter.Eventually.of_forall fun x ↦ hdecay k (frestrictLe k x)

/-! ### Finite-Support Almost-Everywhere Invariance and Automatic Integrability -/

private def extendPrefix {State : Type*} (k : ℕ)
    (pref : Π _i : Finset.Iic k, State) (s : State) : Π _i : Finset.Iic (k + 1), State :=
  fun j ↦ if hj : (j : ℕ) ≤ k then pref ⟨j, Finset.mem_Iic.mpr hj⟩ else s

private theorem extendPrefix_frestrictLe {State : Type*} (k : ℕ) (x : ℕ → State) :
    extendPrefix k (frestrictLe (π := fun _ ↦ State) k x) (x (k + 1)) =
      frestrictLe (π := fun _ ↦ State) (k + 1) x := by
  ext ⟨j, hj⟩
  simp only [extendPrefix, frestrictLe_apply]
  split_ifs with hle
  · rfl
  · have hj_eq : k + 1 = j := by
      have hj' : j ≤ k + 1 := Finset.mem_Iic.mp hj
      omega
    rw [hj_eq]

/-- Inductive finite-support and invariant-set lemma for trajectories from `Measure.dirac s₀`:
at every horizon `k`, `frestrictLe k x` belongs almost everywhere to a finite set `S` of prefixes
every coordinate of which satisfies `Inv`. -/
theorem exists_finset_invariant_frestrictLe_trajLaw_dirac
    {State : Type*} [MeasurableSpace State] [MeasurableSingletonClass State] {q : ℕ}
    (s₀ : State)
    (rule : (k : ℕ) → (Π _i : Finset.Iic k, State) → PMF (Fin q))
    (hrule : ∀ k, Measurable (fun pref ↦ (rule k pref).toMeasure))
    (step : (k : ℕ) → (Π _i : Finset.Iic k, State) → Fin q → State)
    (hstep : ∀ k, Measurable (fun p : (Π _i : Finset.Iic k, State) × Fin q ↦ step k p.1 p.2))
    {Inv : State → Prop} (hInv₀ : Inv s₀)
    (hInv_step : ∀ (k : ℕ) (pref : Π _i : Finset.Iic k, State) (i : Fin q),
      Inv (pref ⟨k, Finset.mem_Iic.mpr le_rfl⟩) → Inv (step k pref i))
    (k : ℕ) :
    ∃ S : Finset (Π _i : Finset.Iic k, State),
      (∀ pref ∈ S, ∀ j : Finset.Iic k, Inv (pref j)) ∧
      ∀ᵐ x ∂trajLaw (Measure.dirac s₀) rule hrule step hstep,
        frestrictLe (π := fun _ ↦ State) k x ∈ (S : Set (Π _i : Finset.Iic k, State)) := by
  classical
  have : ∀ m, IsMarkovKernel (stepKernel rule hrule step hstep m) :=
    isMarkovKernel_stepKernel rule hrule step hstep
  set P := trajLaw (Measure.dirac s₀) rule hrule step hstep
  set κ := stepKernel rule hrule step hstep
  induction k with
  | zero =>
    let pref₀ : Π _i : Finset.Iic 0, State := fun _ ↦ s₀
    refine ⟨{pref₀}, ?_, ?_⟩
    · intro pref hpref j
      rw [Finset.mem_singleton] at hpref
      subst hpref
      exact hInv₀
    · have h0_ae : ∀ᵐ x ∂P, x 0 = s₀ := by
        rw [ae_iff]
        have hcompl : {a : ℕ → State | ¬ a 0 = s₀} = (fun x : ℕ → State ↦ x 0) ⁻¹' {s₀}ᶜ := rfl
        rw [hcompl, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton s₀).compl,
          trajLaw_map_eval_zero, Measure.dirac_apply' _ (measurableSet_singleton s₀).compl]
        simp
      filter_upwards [h0_ae] with x hx0
      simp only [Finset.coe_singleton, Set.mem_singleton_iff]
      ext ⟨j, hj⟩
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hj)
      subst hj0
      exact hx0
  | succ k ih =>
    rcases ih with ⟨S, hS_inv, hS_ae⟩
    let T : Finset ((Π _i : Finset.Iic k, State) × State) :=
      S.biUnion fun pref ↦ Finset.univ.image fun i : Fin q ↦ (pref, step k pref i)
    let Tc : Set ((Π _i : Finset.Iic k, State) × State) :=
      (T : Set ((Π _i : Finset.Iic k, State) × State))ᶜ
    let S' : Finset (Π _i : Finset.Iic (k + 1), State) :=
      T.image fun p ↦ extendPrefix k p.1 p.2
    refine ⟨S', ?_, ?_⟩
    · intro pref' hpref' j
      rcases Finset.mem_image.mp hpref' with ⟨⟨pref, s⟩, hpT, rfl⟩
      rcases Finset.mem_biUnion.mp hpT with ⟨pref₁, hpref₁, hp_im⟩
      rcases Finset.mem_image.mp hp_im with ⟨i, _, hp_eq⟩
      cases hp_eq
      simp only [extendPrefix]
      split_ifs with hj
      · exact hS_inv pref hpref₁ ⟨j, Finset.mem_Iic.mpr hj⟩
      · exact hInv_step k pref i (hS_inv pref hpref₁ ⟨k, Finset.mem_Iic.mpr le_rfl⟩)
    · have hpair_ae : ∀ᵐ x ∂P,
          (frestrictLe (π := fun _ ↦ State) k x, x (k + 1)) ∈
            (T : Set ((Π _i : Finset.Iic k, State) × State)) := by
        rw [ae_iff]
        let proj : (ℕ → State) → (Π _i : Finset.Iic k, State) × State :=
          fun x ↦ (frestrictLe (π := fun _ ↦ State) k x, x (k + 1))
        have hproj : Measurable proj := (measurable_frestrictLe k).prodMk (measurable_pi_apply _)
        have hTc : MeasurableSet Tc := T.measurableSet.compl
        have hset : {x : ℕ → State |
            ¬ (frestrictLe (π := fun _ ↦ State) k x, x (k + 1)) ∈
              (T : Set ((Π _i : Finset.Iic k, State) × State))} = proj ⁻¹' Tc := rfl
        have hcomp : P.map (frestrictLe (π := fun _ ↦ State) k) ⊗ₘ κ k = P.map proj :=
          Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        rw [hset, ← Measure.map_apply hproj hTc, ← hcomp, Measure.compProd_apply hTc]
        have hmap_S : ∀ᵐ pref ∂P.map (frestrictLe (π := fun _ ↦ State) k),
            pref ∈ (S : Set (Π _i : Finset.Iic k, State)) := by
          rw [ae_iff]
          have hs_eq : {pref : Π _i : Finset.Iic k, State |
              ¬ pref ∈ (S : Set (Π _i : Finset.Iic k, State))} =
            (S : Set (Π _i : Finset.Iic k, State))ᶜ := rfl
          rw [hs_eq, Measure.map_apply (measurable_frestrictLe k) S.measurableSet.compl]
          exact hS_ae
        have hae_zero : (fun pref ↦ κ k pref (Prod.mk pref ⁻¹' Tc)) =ᵐ[
            P.map (frestrictLe (π := fun _ ↦ State) k)] 0 := by
          filter_upwards [hmap_S] with pref hpref
          have hpref' : pref ∈ S := hpref
          have hsp : Measurable (step k pref) :=
            (hstep k).comp (measurable_const.prodMk measurable_id)
          have hB : MeasurableSet (Prod.mk pref ⁻¹' Tc) := hTc.preimage measurable_prodMk_left
          change ((rule k pref).toMeasure.map (step k pref)) (Prod.mk pref ⁻¹' Tc) = 0
          rw [Measure.map_apply hsp hB]
          have hemp : step k pref ⁻¹' (Prod.mk pref ⁻¹' Tc) = ∅ := by
            ext i
            simp only [Tc, Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe,
              Set.mem_empty_iff_false, iff_false, not_not]
            exact Finset.mem_biUnion.mpr
              ⟨pref, hpref', Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
          rw [hemp, measure_empty]
        rw [lintegral_congr_ae hae_zero]
        simp
      filter_upwards [hpair_ae] with x hx
      rw [← extendPrefix_frestrictLe k x]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx)

/-- Every finite prefix `frestrictLe k x` under `trajLaw (Measure.dirac s₀)` lies almost everywhere
in a finite set of prefixes. -/
theorem ae_mem_finset_frestrictLe_trajLaw_dirac
    {State : Type*} [MeasurableSpace State] [MeasurableSingletonClass State] {q : ℕ}
    (s₀ : State)
    (rule : (k : ℕ) → (Π _i : Finset.Iic k, State) → PMF (Fin q))
    (hrule : ∀ k, Measurable (fun pref ↦ (rule k pref).toMeasure))
    (step : (k : ℕ) → (Π _i : Finset.Iic k, State) → Fin q → State)
    (hstep : ∀ k, Measurable (fun p : (Π _i : Finset.Iic k, State) × Fin q ↦ step k p.1 p.2))
    (k : ℕ) :
    ∃ S : Finset (Π _i : Finset.Iic k, State),
      ∀ᵐ x ∂trajLaw (Measure.dirac s₀) rule hrule step hstep,
        frestrictLe (π := fun _ ↦ State) k x ∈ (S : Set (Π _i : Finset.Iic k, State)) := by
  obtain ⟨S, _, hS_ae⟩ := exists_finset_invariant_frestrictLe_trajLaw_dirac
    s₀ rule hrule step hstep (Inv := fun _ ↦ True) trivial (fun _ _ _ _ ↦ trivial) k
  exact ⟨S, hS_ae⟩

/-- Almost-everywhere state invariance along `trajLaw (Measure.dirac s₀)` without requiring
measurability of `{s | Inv s}`: if `Inv s₀` holds and every branch of `step` preserves `Inv`, then
`Inv (x k)` holds almost everywhere for all `k`. -/
theorem ae_invariant_trajLaw_dirac
    {State : Type*} [MeasurableSpace State] [MeasurableSingletonClass State] {q : ℕ}
    (s₀ : State)
    (rule : (k : ℕ) → (Π _i : Finset.Iic k, State) → PMF (Fin q))
    (hrule : ∀ k, Measurable (fun pref ↦ (rule k pref).toMeasure))
    (step : (k : ℕ) → (Π _i : Finset.Iic k, State) → Fin q → State)
    (hstep : ∀ k, Measurable (fun p : (Π _i : Finset.Iic k, State) × Fin q ↦ step k p.1 p.2))
    {Inv : State → Prop} (hInv₀ : Inv s₀)
    (hInv_step : ∀ (k : ℕ) (pref : Π _i : Finset.Iic k, State) (i : Fin q),
      Inv (pref ⟨k, Finset.mem_Iic.mpr le_rfl⟩) → Inv (step k pref i))
    (k : ℕ) :
    ∀ᵐ x ∂trajLaw (Measure.dirac s₀) rule hrule step hstep, Inv (x k) := by
  obtain ⟨S, hS_inv, hS_ae⟩ := exists_finset_invariant_frestrictLe_trajLaw_dirac
    s₀ rule hrule step hstep hInv₀ hInv_step k
  filter_upwards [hS_ae] with x hx
  exact hS_inv (frestrictLe (π := fun _ ↦ State) k x) hx ⟨k, Finset.mem_Iic.mpr le_rfl⟩

/-- Automatic Bochner integrability of any functional `F (frestrictLe k x)` of a finite trajectory
prefix under `trajLaw (Measure.dirac s₀)`. -/
theorem integrable_frestrictLe_trajLaw_dirac
    {State : Type*} [MeasurableSpace State] [MeasurableSingletonClass State] {q : ℕ}
    {E : Type*} [NormedAddCommGroup E]
    (s₀ : State)
    (rule : (k : ℕ) → (Π _i : Finset.Iic k, State) → PMF (Fin q))
    (hrule : ∀ k, Measurable (fun pref ↦ (rule k pref).toMeasure))
    (step : (k : ℕ) → (Π _i : Finset.Iic k, State) → Fin q → State)
    (hstep : ∀ k, Measurable (fun p : (Π _i : Finset.Iic k, State) × Fin q ↦ step k p.1 p.2))
    (k : ℕ) (F : (Π _i : Finset.Iic k, State) → E) :
    Integrable (fun x ↦ F (frestrictLe (π := fun _ ↦ State) k x))
      (trajLaw (Measure.dirac s₀) rule hrule step hstep) := by
  classical
  set P := trajLaw (Measure.dirac s₀) rule hrule step hstep
  obtain ⟨S, hS_ae⟩ := ae_mem_finset_frestrictLe_trajLaw_dirac s₀ rule hrule step hstep k
  let fRestrict : (ℕ → State) → (Π _i : Finset.Iic k, State) :=
    frestrictLe (π := fun _ ↦ State) k
  have hint_sum : Integrable (fun x : ℕ → State ↦
      ∑ pref ∈ S, (fRestrict ⁻¹' ({pref} : Set (Π _i : Finset.Iic k, State))).indicator
        (fun _ ↦ F pref) x) P := by
    refine integrable_finsetSum S fun pref _ ↦ ?_
    exact (integrable_const (F pref)).indicator
      ((measurableSet_singleton pref).preimage (measurable_frestrictLe k))
  refine hint_sum.congr ?_
  filter_upwards [hS_ae] with x hx
  have hx' : fRestrict x ∈ S := hx
  have hsum : (∑ pref ∈ S, (fRestrict ⁻¹' ({pref} : Set (Π _i : Finset.Iic k, State))).indicator
      (fun _ ↦ F pref) x) = ∑ pref ∈ S, if fRestrict x = pref then F pref else 0 := by
    refine Finset.sum_congr rfl fun pref _ ↦ ?_
    by_cases h : fRestrict x = pref <;> simp [Set.indicator, h]
  rw [hsum, Finset.sum_ite_eq S (fRestrict x) F, ite_eq_left hx']

/-- Automatic Bochner integrability of any single-time observable `ψ (x k)` under
`trajLaw (Measure.dirac s₀)`. -/
theorem integrable_eval_trajLaw_dirac
    {State : Type*} [MeasurableSpace State] [MeasurableSingletonClass State] {q : ℕ}
    {E : Type*} [NormedAddCommGroup E]
    (s₀ : State)
    (rule : (k : ℕ) → (Π _i : Finset.Iic k, State) → PMF (Fin q))
    (hrule : ∀ k, Measurable (fun pref ↦ (rule k pref).toMeasure))
    (step : (k : ℕ) → (Π _i : Finset.Iic k, State) → Fin q → State)
    (hstep : ∀ k, Measurable (fun p : (Π _i : Finset.Iic k, State) × Fin q ↦ step k p.1 p.2))
    (k : ℕ) (ψ : State → E) :
    Integrable (fun x ↦ ψ (x k)) (trajLaw (Measure.dirac s₀) rule hrule step hstep) :=
  integrable_frestrictLe_trajLaw_dirac s₀ rule hrule step hstep k
    (fun pref ↦ ψ (pref ⟨k, Finset.mem_Iic.mpr le_rfl⟩))

/-- Automatic Bochner integrability of any prefix-and-next-state functional
`φ (frestrictLe k x) (x (k + 1))` under `trajLaw (Measure.dirac s₀)`. -/
theorem integrable_pair_succ_trajLaw_dirac
    {State : Type*} [MeasurableSpace State] [MeasurableSingletonClass State] {q : ℕ}
    {E : Type*} [NormedAddCommGroup E]
    (s₀ : State)
    (rule : (k : ℕ) → (Π _i : Finset.Iic k, State) → PMF (Fin q))
    (hrule : ∀ k, Measurable (fun pref ↦ (rule k pref).toMeasure))
    (step : (k : ℕ) → (Π _i : Finset.Iic k, State) → Fin q → State)
    (hstep : ∀ k, Measurable (fun p : (Π _i : Finset.Iic k, State) × Fin q ↦ step k p.1 p.2))
    (k : ℕ) (φ : (Π _i : Finset.Iic k, State) → State → E) :
    Integrable (fun x ↦ φ (frestrictLe (π := fun _ ↦ State) k x) (x (k + 1)))
      (trajLaw (Measure.dirac s₀) rule hrule step hstep) :=
  integrable_frestrictLe_trajLaw_dirac s₀ rule hrule step hstep (k + 1)
    (fun pref ↦ φ (frestrictLe₂ (π := fun _ ↦ State) (Nat.le_succ k) pref)
      (pref ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩))

end GeneralTrajectorySpace

/-! ### Concrete Trajectory Laws for `SketchProblem` -/

namespace SketchProblem

variable {m n p q : ℕ} (P : SketchProblem m n p q)

private theorem continuous_mulVec_const {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) :
    Continuous fun x : Fin c → ℝ ↦ M *ᵥ x := by
  change Continuous fun x : Fin c → ℝ ↦ fun i : Fin r ↦ ∑ j : Fin c, M i j * x j
  fun_prop

private theorem continuous_matNormSq_const {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) :
    Continuous fun x : Fin r → ℝ ↦ matNormSq M x := by
  have hm := continuous_mulVec_const M
  change Continuous fun x : Fin r → ℝ ↦ ∑ i : Fin r, x i * (M *ᵥ x) i
  fun_prop

/-- Continuity of `sketchObj i` on `Fin n → ℝ`. -/
theorem continuous_sketchObj (i : Fin q) : Continuous (P.sketchObj i) := by
  have hres : Continuous fun x : Fin n → ℝ ↦ P.A *ᵥ x - P.b :=
    (continuous_mulVec_const P.A).sub continuous_const
  exact continuous_const.mul ((continuous_matNormSq_const (P.sketchProjH i)).comp hres)

/-- Borel measurability of `sketchObj i` on `Fin n → ℝ`. -/
theorem measurable_sketchObj (i : Fin q) : Measurable (P.sketchObj i) :=
  (P.continuous_sketchObj i).measurable

/-- Continuity of `sketchGrad i` on `Fin n → ℝ`. -/
theorem continuous_sketchGrad (i : Fin q) : Continuous (P.sketchGrad i) := by
  have hres : Continuous fun x : Fin n → ℝ ↦ P.A *ᵥ x - P.b :=
    (continuous_mulVec_const P.A).sub continuous_const
  exact (continuous_mulVec_const P.Aᵀ).comp ((continuous_mulVec_const (P.sketchProjH i)).comp hres)

/-- Borel measurability of `sketchGrad i` on `Fin n → ℝ`. -/
theorem measurable_sketchGrad (i : Fin q) : Measurable (P.sketchGrad i) :=
  (P.continuous_sketchGrad i).measurable

/-- Continuity of `sketchGradG i` on `Fin n → ℝ`. -/
theorem continuous_sketchGradG (i : Fin q) : Continuous (P.sketchGradG i) :=
  (continuous_mulVec_const P.G⁻¹).comp (P.continuous_sketchGrad i)

/-- Borel measurability of `sketchGradG i` on `Fin n → ℝ`. -/
theorem measurable_sketchGradG (i : Fin q) : Measurable (P.sketchGradG i) :=
  (P.continuous_sketchGradG i).measurable

/-- Borel measurability of the steepest-descent stepsize `ssdStepsize i` on `Fin n → ℝ`. -/
theorem measurable_ssdStepsize (i : Fin q) : Measurable (P.ssdStepsize i) := by
  have hnum : Continuous fun x : Fin n → ℝ ↦ matNormSq P.G (P.sketchGradG i x) :=
    (continuous_matNormSq_const P.G).comp (P.continuous_sketchGradG i)
  have hden : Continuous fun x : Fin n → ℝ ↦ matNormSq (P.sketchZ i) (P.sketchGradG i x) :=
    (continuous_matNormSq_const (P.sketchZ i)).comp (P.continuous_sketchGradG i)
  have hz : MeasurableSet {x : Fin n → ℝ | matNormSq (P.sketchZ i) (P.sketchGradG i x) = 0} :=
    (isClosed_eq hden continuous_const).measurableSet
  exact Measurable.ite hz measurable_const (hnum.measurable.div hden.measurable)

/-- Joint Borel measurability of `(x, i) ↦ P.ssdStep ω i x` on `(Fin n → ℝ) × Fin q`. -/
theorem measurable_ssdStep_uncurry (ω : ℝ) :
    Measurable fun z : (Fin n → ℝ) × Fin q ↦ P.ssdStep ω z.2 z.1 := by
  refine measurable_prod_fin (f := fun x i ↦ P.ssdStep ω i x) fun i ↦ ?_
  exact measurable_id.sub
    ((measurable_const.mul (P.measurable_ssdStepsize i)).smul (P.measurable_sketchGradG i))

/-- Joint Borel measurability of `((xCurr, xPrev), i) ↦ (P.ssdmStep ω γ i xCurr xPrev, xCurr)` on
`((Fin n → ℝ) × (Fin n → ℝ)) × Fin q`. -/
theorem measurable_ssdmStep_uncurry (ω γ : ℝ) :
    Measurable fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × Fin q ↦
      (P.ssdmStep ω γ z.2 z.1.1 z.1.2, z.1.1) := by
  refine measurable_prod_fin
    (f := fun (s : (Fin n → ℝ) × (Fin n → ℝ)) i ↦ (P.ssdmStep ω γ i s.1 s.2, s.1)) fun i ↦ ?_
  have hssd : Measurable fun s : (Fin n → ℝ) × (Fin n → ℝ) ↦
      s.1 - (ω * P.ssdStepsize i s.1) • P.sketchGradG i s.1 :=
    measurable_fst.sub
      (((measurable_const.mul ((P.measurable_ssdStepsize i).comp measurable_fst))).smul
        ((P.measurable_sketchGradG i).comp measurable_fst))
  have hmom : Measurable fun s : (Fin n → ℝ) × (Fin n → ℝ) ↦ γ • (s.1 - s.2) :=
    (measurable_fst.sub measurable_snd).const_smul γ
  exact (hssd.add hmom).prodMk measurable_fst

/-- Prefix-step measurability for `ssdStep` at horizon `k`. -/
theorem measurable_ssdStep_prefix (ω : ℝ) (k : ℕ) :
    Measurable fun z : (Π _i : Finset.Iic k, Fin n → ℝ) × Fin q ↦
      P.ssdStep ω z.2 (z.1 ⟨k, Finset.mem_Iic.mpr le_rfl⟩) := by
  let g : ((Π _i : Finset.Iic k, Fin n → ℝ) × Fin q) → (Fin n → ℝ) × Fin q :=
    fun z ↦ (z.1 (lastIdx k), z.2)
  have hg : Measurable g :=
    ((measurable_pi_apply (lastIdx k)).comp measurable_fst).prodMk measurable_snd
  exact (P.measurable_ssdStep_uncurry ω).comp hg

/-- Prefix-step measurability for `ssdmStep` at horizon `k`. -/
theorem measurable_ssdmStep_prefix (ω γ : ℝ) (k : ℕ) :
    Measurable fun z : (Π _i : Finset.Iic k, (Fin n → ℝ) × (Fin n → ℝ)) × Fin q ↦
      (P.ssdmStep ω γ z.2 (z.1 ⟨k, Finset.mem_Iic.mpr le_rfl⟩).1
        (z.1 ⟨k, Finset.mem_Iic.mpr le_rfl⟩).2, (z.1 ⟨k, Finset.mem_Iic.mpr le_rfl⟩).1) := by
  let g : ((Π _i : Finset.Iic k, (Fin n → ℝ) × (Fin n → ℝ)) × Fin q) →
      ((Fin n → ℝ) × (Fin n → ℝ)) × Fin q :=
    fun z ↦ (z.1 (lastIdx k), z.2)
  have hg : Measurable g :=
    ((measurable_pi_apply (lastIdx k)).comp measurable_fst).prodMk measurable_snd
  exact (P.measurable_ssdmStep_uncurry ω γ).comp hg

/-- Trajectory measure on `ℕ → Fin n → ℝ` of Stochastic Steepest Descent starting from an initial
measure `μ₀` under a state-dependent Markov sketching rule `rule`. -/
noncomputable def ssdTrajLawOfMeasure (ω : ℝ) (μ₀ : Measure (Fin n → ℝ))
    (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable (fun x ↦ (rule x).toMeasure)) : Measure (ℕ → Fin n → ℝ) :=
  trajLaw μ₀
    (fun k pref ↦ rule (pref ⟨k, Finset.mem_Iic.mpr le_rfl⟩))
    (fun k ↦ hrule.comp (measurable_pi_apply (⟨k, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic k)))
    (fun k pref i ↦ P.ssdStep ω i (pref ⟨k, Finset.mem_Iic.mpr le_rfl⟩))
    (P.measurable_ssdStep_prefix ω)

/-- Definitional unfolding of `ssdTrajLawOfMeasure`. -/
theorem ssdTrajLawOfMeasure_def (ω : ℝ) (μ₀ : Measure (Fin n → ℝ))
    (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable (fun x ↦ (rule x).toMeasure)) :
    P.ssdTrajLawOfMeasure ω μ₀ rule hrule =
      trajLaw μ₀
        (fun k pref ↦ rule (pref ⟨k, Finset.mem_Iic.mpr le_rfl⟩))
        (fun k ↦ hrule.comp (measurable_pi_apply (⟨k, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic k)))
        (fun k pref i ↦ P.ssdStep ω i (pref ⟨k, Finset.mem_Iic.mpr le_rfl⟩))
        (P.measurable_ssdStep_prefix ω) := by rfl

/-- `ssdTrajLawOfMeasure` is a probability measure whenever `μ₀` is a probability measure. -/
instance isProbabilityMeasure_ssdTrajLawOfMeasure (ω : ℝ) (μ₀ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ₀] (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable (fun x ↦ (rule x).toMeasure)) :
    IsProbabilityMeasure (P.ssdTrajLawOfMeasure ω μ₀ rule hrule) := by
  rw [ssdTrajLawOfMeasure_def]
  infer_instance

/-- Trajectory probability measure on `ℕ → Fin n → ℝ` of Stochastic Steepest Descent starting
deterministically at `x₀` under a state-dependent Markov sketching rule `rule`. -/
noncomputable def ssdTrajLaw (ω : ℝ) (x₀ : Fin n → ℝ)
    (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable (fun x ↦ (rule x).toMeasure)) : Measure (ℕ → Fin n → ℝ) :=
  P.ssdTrajLawOfMeasure ω (Measure.dirac x₀) rule hrule

/-- Definitional unfolding of `ssdTrajLaw`. -/
theorem ssdTrajLaw_def (ω : ℝ) (x₀ : Fin n → ℝ)
    (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable (fun x ↦ (rule x).toMeasure)) :
    P.ssdTrajLaw ω x₀ rule hrule = P.ssdTrajLawOfMeasure ω (Measure.dirac x₀) rule hrule := by
  rfl

/-- `ssdTrajLaw` is a probability measure. -/
instance isProbabilityMeasure_ssdTrajLaw (ω : ℝ) (x₀ : Fin n → ℝ)
    (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable (fun x ↦ (rule x).toMeasure)) :
    IsProbabilityMeasure (P.ssdTrajLaw ω x₀ rule hrule) := by
  rw [ssdTrajLaw_def]
  infer_instance

/-- Time-`0` expectation identity for `ssdTrajLawOfMeasure`. -/
theorem integral_zero_ssdTrajLawOfMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : ℝ) (μ₀ : Measure (Fin n → ℝ))
    (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable (fun x ↦ (rule x).toMeasure))
    {ψ : (Fin n → ℝ) → E} (hψ : AEStronglyMeasurable ψ μ₀) :
    ∫ x, ψ (x 0) ∂(P.ssdTrajLawOfMeasure ω μ₀ rule hrule) = ∫ s, ψ s ∂μ₀ :=
  integral_zero_trajLaw μ₀ _ _ _ _ hψ

/-- Time-`0` expectation under `ssdTrajLaw` evaluates to `ψ x₀`. -/
@[simp]
theorem integral_zero_ssdTrajLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (ω : ℝ) (x₀ : Fin n → ℝ)
    (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable (fun x ↦ (rule x).toMeasure))
    (ψ : (Fin n → ℝ) → E) :
    ∫ x, ψ (x 0) ∂(P.ssdTrajLaw ω x₀ rule hrule) = ψ x₀ := by
  rw [ssdTrajLaw_def, ssdTrajLawOfMeasure_def, integral_zero_trajLaw_dirac]

/-- One-step tower expectation for `ssdTrajLawOfMeasure`. -/
theorem integral_eval_succ_ssdTrajLawOfMeasure (ω : ℝ) (μ₀ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ₀] (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable (fun x ↦ (rule x).toMeasure))
    (k : ℕ) {ψ : (Fin n → ℝ) → ℝ} (hψ_meas : Measurable ψ)
    (hψ_int : Integrable (fun x ↦ ψ (x (k + 1))) (P.ssdTrajLawOfMeasure ω μ₀ rule hrule)) :
    ∫ x, ψ (x (k + 1)) ∂(P.ssdTrajLawOfMeasure ω μ₀ rule hrule) =
      ∫ x, ∑ i : Fin q, (rule (x k) i).toReal * ψ (P.ssdStep ω i (x k))
      ∂(P.ssdTrajLawOfMeasure ω μ₀ rule hrule) :=
  integral_eval_succ_trajLaw μ₀ _ _ _ _ k hψ_meas hψ_int

/-- Geometric expectation contraction for `ssdTrajLawOfMeasure` from a random initial state `μ₀`. -/
theorem integral_le_pow_mul_ssdTrajLawOfMeasure (ω : ℝ) (μ₀ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ₀] (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable (fun x ↦ (rule x).toMeasure))
    (V : (Fin n → ℝ) → ℝ) (hV_meas : Measurable V) (hV_nonneg : ∀ x, 0 ≤ V x)
    (hV_int : ∀ k, Integrable (fun x ↦ V (x k)) (P.ssdTrajLawOfMeasure ω μ₀ rule hrule))
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hdecay : ∀ x : Fin n → ℝ,
      ∑ i : Fin q, (rule x i).toReal * V (P.ssdStep ω i x) ≤ ρ * V x)
    (k : ℕ) :
    ∫ x, V (x k) ∂(P.ssdTrajLawOfMeasure ω μ₀ rule hrule) ≤ ρ ^ k * ∫ s, V s ∂μ₀ := by
  rw [← P.integral_zero_ssdTrajLawOfMeasure ω μ₀ rule hrule hV_meas.aestronglyMeasurable]
  exact integral_le_pow_mul_of_one_step μ₀ _ _ _ _ V hV_meas hV_nonneg hV_int ρ hρ
    (fun m pref ↦ hdecay (pref ⟨m, Finset.mem_Iic.mpr le_rfl⟩)) k

/-- Automatic integrability of `ψ (x k)` under `ssdTrajLaw`. -/
theorem integrable_eval_ssdTrajLaw {E : Type*} [NormedAddCommGroup E]
    (ω : ℝ) (x₀ : Fin n → ℝ) (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable (fun x ↦ (rule x).toMeasure))
    (k : ℕ) (ψ : (Fin n → ℝ) → E) :
    Integrable (fun x ↦ ψ (x k)) (P.ssdTrajLaw ω x₀ rule hrule) :=
  integrable_eval_trajLaw_dirac x₀ _ _ _ _ k ψ

/-- One-step tower expectation for `ψ (x (k + 1))` under `ssdTrajLaw` (with automatic
integrability). -/
theorem integral_eval_succ_ssdTrajLaw (ω : ℝ) (x₀ : Fin n → ℝ)
    (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable (fun x ↦ (rule x).toMeasure))
    (k : ℕ) {ψ : (Fin n → ℝ) → ℝ} (hψ_meas : Measurable ψ) :
    ∫ x, ψ (x (k + 1)) ∂(P.ssdTrajLaw ω x₀ rule hrule) =
      ∫ x, ∑ i : Fin q, (rule (x k) i).toReal * ψ (P.ssdStep ω i (x k))
      ∂(P.ssdTrajLaw ω x₀ rule hrule) :=
  P.integral_eval_succ_ssdTrajLawOfMeasure ω (Measure.dirac x₀) rule hrule k hψ_meas
    (P.integrable_eval_ssdTrajLaw ω x₀ rule hrule (k + 1) ψ)

/-- Two-point one-step tower expectation for `φ (x k) (x (k + 1))` under `ssdTrajLaw` (with
automatic integrability). -/
theorem integral_pair_succ_ssdTrajLaw (ω : ℝ) (x₀ : Fin n → ℝ)
    (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable (fun x ↦ (rule x).toMeasure))
    (k : ℕ) {φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ} (hφ_meas : Measurable φ.uncurry) :
    ∫ x, φ (x k) (x (k + 1)) ∂(P.ssdTrajLaw ω x₀ rule hrule) =
      ∫ x, ∑ i : Fin q, (rule (x k) i).toReal * φ (x k) (P.ssdStep ω i (x k))
      ∂(P.ssdTrajLaw ω x₀ rule hrule) := by
  let g : ((Π _i : Finset.Iic k, Fin n → ℝ) × (Fin n → ℝ)) → (Fin n → ℝ) × (Fin n → ℝ) :=
    fun z ↦ (z.1 (lastIdx k), z.2)
  have hg : Measurable g :=
    ((measurable_pi_apply (lastIdx k)).comp measurable_fst).prodMk measurable_snd
  have hmeas' : Measurable
      (Function.uncurry fun (pref : Π _i : Finset.Iic k, Fin n → ℝ) (y : Fin n → ℝ) ↦
        φ (pref (lastIdx k)) y) := hφ_meas.comp hg
  exact integral_succ_trajLaw (Measure.dirac x₀) _ _ _ _ k hmeas'
    (integrable_pair_succ_trajLaw_dirac x₀ _ _ _ _ k fun pref y ↦ φ (pref (lastIdx k)) y)

/-- Almost-everywhere state invariance along `ssdTrajLaw`: if `Inv x₀` holds and every `ssdStep`
branch preserves `Inv`, then `Inv (x k)` holds almost everywhere for every `k`. -/
theorem ae_invariant_ssdTrajLaw (ω : ℝ) (x₀ : Fin n → ℝ)
    (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable (fun x ↦ (rule x).toMeasure))
    {Inv : (Fin n → ℝ) → Prop} (hInv₀ : Inv x₀)
    (hInv_step : ∀ (x : Fin n → ℝ) (i : Fin q), Inv x → Inv (P.ssdStep ω i x))
    (k : ℕ) :
    ∀ᵐ x ∂(P.ssdTrajLaw ω x₀ rule hrule), Inv (x k) :=
  ae_invariant_trajLaw_dirac x₀ _ _ _ _ hInv₀ (fun _ _ i h ↦ hInv_step _ i h) k

/-- Geometric expectation contraction along `ssdTrajLaw` on an invariant state set `Inv`. -/
theorem integral_le_pow_mul_ssdTrajLaw (ω : ℝ) (x₀ : Fin n → ℝ)
    (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable (fun x ↦ (rule x).toMeasure))
    {Inv : (Fin n → ℝ) → Prop} (hInv₀ : Inv x₀)
    (hInv_step : ∀ (x : Fin n → ℝ) (i : Fin q), Inv x → Inv (P.ssdStep ω i x))
    (V : (Fin n → ℝ) → ℝ) (hV_meas : Measurable V) (hV_nonneg : ∀ x, 0 ≤ V x)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hdecay : ∀ x : Fin n → ℝ, Inv x →
      ∑ i : Fin q, (rule x i).toReal * V (P.ssdStep ω i x) ≤ ρ * V x)
    (k : ℕ) :
    ∫ x, V (x k) ∂(P.ssdTrajLaw ω x₀ rule hrule) ≤ ρ ^ k * V x₀ := by
  have hbound := integral_le_pow_mul_of_one_step_ae (Measure.dirac x₀)
    (fun m pref ↦ rule (pref ⟨m, Finset.mem_Iic.mpr le_rfl⟩))
    (fun m ↦ hrule.comp (measurable_pi_apply (⟨m, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic m)))
    (fun m pref i ↦ P.ssdStep ω i (pref ⟨m, Finset.mem_Iic.mpr le_rfl⟩))
    (P.measurable_ssdStep_prefix ω)
    V hV_meas hV_nonneg (fun m ↦ P.integrable_eval_ssdTrajLaw ω x₀ rule hrule m V) ρ hρ
    (fun m ↦ (P.ae_invariant_ssdTrajLaw ω x₀ rule hrule hInv₀ hInv_step m).mono
      fun x hx ↦ hdecay (x m) hx) k
  simpa [ssdTrajLaw_def, ssdTrajLawOfMeasure_def] using hbound

/-- Trajectory probability measure on `ℕ → (Fin n → ℝ) × (Fin n → ℝ)` of Stochastic Steepest
Descent with Momentum starting at `(x₀, x₀)` (where state `(s.1, s.2)` at index `k` represents
`(x_{k+1}, x_k)`, initialized with `x_1 = x_0 = x₀`) under a state-dependent Markov sketching rule
`rule`. -/
noncomputable def ssdmTrajLaw (ω γ : ℝ) (x₀ : Fin n → ℝ)
    (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable (fun x ↦ (rule x).toMeasure)) :
    Measure (ℕ → (Fin n → ℝ) × (Fin n → ℝ)) :=
  trajLaw (Measure.dirac (x₀, x₀))
    (fun k pref ↦ rule (pref ⟨k, Finset.mem_Iic.mpr le_rfl⟩).1)
    (fun k ↦ hrule.comp (measurable_fst.comp
      (measurable_pi_apply (⟨k, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic k))))
    (fun k pref i ↦ (P.ssdmStep ω γ i (pref ⟨k, Finset.mem_Iic.mpr le_rfl⟩).1
      (pref ⟨k, Finset.mem_Iic.mpr le_rfl⟩).2, (pref ⟨k, Finset.mem_Iic.mpr le_rfl⟩).1))
    (P.measurable_ssdmStep_prefix ω γ)

/-- Definitional unfolding of `ssdmTrajLaw`. -/
theorem ssdmTrajLaw_def (ω γ : ℝ) (x₀ : Fin n → ℝ)
    (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable (fun x ↦ (rule x).toMeasure)) :
    P.ssdmTrajLaw ω γ x₀ rule hrule =
      trajLaw (Measure.dirac (x₀, x₀))
        (fun k pref ↦ rule (pref ⟨k, Finset.mem_Iic.mpr le_rfl⟩).1)
        (fun k ↦ hrule.comp (measurable_fst.comp
          (measurable_pi_apply (⟨k, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic k))))
        (fun k pref i ↦ (P.ssdmStep ω γ i (pref ⟨k, Finset.mem_Iic.mpr le_rfl⟩).1
          (pref ⟨k, Finset.mem_Iic.mpr le_rfl⟩).2, (pref ⟨k, Finset.mem_Iic.mpr le_rfl⟩).1))
        (P.measurable_ssdmStep_prefix ω γ) := by rfl

/-- `ssdmTrajLaw` is a probability measure. -/
instance isProbabilityMeasure_ssdmTrajLaw (ω γ : ℝ) (x₀ : Fin n → ℝ)
    (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable (fun x ↦ (rule x).toMeasure)) :
    IsProbabilityMeasure (P.ssdmTrajLaw ω γ x₀ rule hrule) := by
  rw [ssdmTrajLaw_def]
  infer_instance

/-- Time-`0` expectation under `ssdmTrajLaw` evaluates to `ψ (x₀, x₀)`. -/
@[simp]
theorem integral_zero_ssdmTrajLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (ω γ : ℝ) (x₀ : Fin n → ℝ)
    (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable (fun x ↦ (rule x).toMeasure))
    (ψ : (Fin n → ℝ) × (Fin n → ℝ) → E) :
    ∫ z, ψ (z 0) ∂(P.ssdmTrajLaw ω γ x₀ rule hrule) = ψ (x₀, x₀) := by
  rw [ssdmTrajLaw_def, integral_zero_trajLaw_dirac]

/-- Automatic integrability of `ψ (z k)` under `ssdmTrajLaw`. -/
theorem integrable_eval_ssdmTrajLaw {E : Type*} [NormedAddCommGroup E]
    (ω γ : ℝ) (x₀ : Fin n → ℝ)
    (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable (fun x ↦ (rule x).toMeasure))
    (k : ℕ) (ψ : (Fin n → ℝ) × (Fin n → ℝ) → E) :
    Integrable (fun z ↦ ψ (z k)) (P.ssdmTrajLaw ω γ x₀ rule hrule) :=
  integrable_eval_trajLaw_dirac (x₀, x₀) _ _ _ _ k ψ

/-- One-step tower expectation for `ψ (z (k + 1))` under `ssdmTrajLaw` (with automatic
integrability). -/
theorem integral_eval_succ_ssdmTrajLaw (ω γ : ℝ) (x₀ : Fin n → ℝ)
    (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable (fun x ↦ (rule x).toMeasure))
    (k : ℕ) {ψ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ} (hψ_meas : Measurable ψ) :
    ∫ z, ψ (z (k + 1)) ∂(P.ssdmTrajLaw ω γ x₀ rule hrule) =
      ∫ z, ∑ i : Fin q, (rule (z k).1 i).toReal *
        ψ (P.ssdmStep ω γ i (z k).1 (z k).2, (z k).1)
      ∂(P.ssdmTrajLaw ω γ x₀ rule hrule) :=
  integral_eval_succ_trajLaw (Measure.dirac (x₀, x₀)) _ _ _ _ k hψ_meas
    (P.integrable_eval_ssdmTrajLaw ω γ x₀ rule hrule (k + 1) ψ)

/-- Two-point one-step tower expectation for `φ (z k) (z (k + 1))` under `ssdmTrajLaw` (with
automatic integrability). -/
theorem integral_pair_succ_ssdmTrajLaw (ω γ : ℝ) (x₀ : Fin n → ℝ)
    (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable (fun x ↦ (rule x).toMeasure))
    (k : ℕ) {φ : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ.uncurry) :
    ∫ z, φ (z k) (z (k + 1)) ∂(P.ssdmTrajLaw ω γ x₀ rule hrule) =
      ∫ z, ∑ i : Fin q, (rule (z k).1 i).toReal *
        φ (z k) (P.ssdmStep ω γ i (z k).1 (z k).2, (z k).1)
      ∂(P.ssdmTrajLaw ω γ x₀ rule hrule) := by
  let g : ((Π _i : Finset.Iic k, (Fin n → ℝ) × (Fin n → ℝ)) × ((Fin n → ℝ) × (Fin n → ℝ))) →
      ((Fin n → ℝ) × (Fin n → ℝ)) × ((Fin n → ℝ) × (Fin n → ℝ)) :=
    fun z ↦ (z.1 (lastIdx k), z.2)
  have hg : Measurable g :=
    ((measurable_pi_apply (lastIdx k)).comp measurable_fst).prodMk measurable_snd
  have hmeas' : Measurable
      (Function.uncurry
        fun (pref : Π _i : Finset.Iic k, (Fin n → ℝ) × (Fin n → ℝ))
          (y : (Fin n → ℝ) × (Fin n → ℝ)) ↦
            φ (pref (lastIdx k)) y) := hφ_meas.comp hg
  exact integral_succ_trajLaw (Measure.dirac (x₀, x₀)) _ _ _ _ k hmeas'
    (integrable_pair_succ_trajLaw_dirac (x₀, x₀) _ _ _ _ k fun pref y ↦ φ (pref (lastIdx k)) y)

/-- Almost-everywhere pair-state invariance along `ssdmTrajLaw`: if `Inv (x₀, x₀)` holds and every
`ssdmStep` branch preserves `Inv`, then `Inv (z k)` holds almost everywhere for every `k`. -/
theorem ae_invariant_ssdmTrajLaw (ω γ : ℝ) (x₀ : Fin n → ℝ)
    (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable (fun x ↦ (rule x).toMeasure))
    {Inv : (Fin n → ℝ) × (Fin n → ℝ) → Prop} (hInv₀ : Inv (x₀, x₀))
    (hInv_step : ∀ (s : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin q),
      Inv s → Inv (P.ssdmStep ω γ i s.1 s.2, s.1))
    (k : ℕ) :
    ∀ᵐ z ∂(P.ssdmTrajLaw ω γ x₀ rule hrule), Inv (z k) :=
  ae_invariant_trajLaw_dirac (x₀, x₀) _ _ _ _ hInv₀ (fun _ _ i h ↦ hInv_step _ i h) k

end SketchProblem

end Papers.arxiv_2012_13087
