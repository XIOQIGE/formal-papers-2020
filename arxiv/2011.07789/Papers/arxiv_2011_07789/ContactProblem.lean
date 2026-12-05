module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-hua Weng, Tao Chen, Nan-jing Huang,
   Donal O'Regan, "A new class of fractional impulsive differential hemivariational inequalities
   with an application", arXiv:2011.07789v1, https://arxiv.org/abs/2011.07789. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import PaperLib.Analysis.EllipticBoundarySystems.KornClampedProof
public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
public import PaperLib.Analysis.PolyhedralSteklovRegularity.TraceCompactness
public import PaperLib.Analysis.Variational.ClarkeIntegral.Contact
public import Papers.arxiv_2011_07789.Defs

import PaperLib.Analysis.Sobolev.Duality.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Interpolation
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Frictional Contact Problem Formulations, Boundary Traces, and Green's Formula

This module formalizes the geometric setting, function spaces, boundary trace operators,
elasticity and contact energy functionals, classical problem (Problem 5.1, `\label{p2}`),
variational-hemivariational formulation (Problem 5.2, `\label{p3}`), and abstract operator
formulation (Problem 5.3, `\label{p4}`) of Section 5 (`\label{sec.5}`, lines 653–810) of
Weng–Chen–Huang–O'Regan (`arXiv:2011.07789v1`), under standard Lean axioms.

## Main declarations

* Function spaces & boundary partitions: `Papers.«arxiv-2011.07789».VolumeL2Vec`,
  `Papers.«arxiv-2011.07789».BoundaryL2Vec`, `Papers.«arxiv-2011.07789».ContactDisplacementSpace`,
  `Papers.«arxiv-2011.07789».IsContactBoundaryPartition`, `Papers.«arxiv-2011.07789».SymmMatrix`,
  `Papers.«arxiv-2011.07789».StrainL2Space`.
* Trace operators, `L²` vector identification, compactness, and non-surjectivity:
  `Papers.«arxiv-2011.07789».contactTraceL`,
  `Papers.«arxiv-2011.07789».tractionTraceL`,
  `Papers.«arxiv-2011.07789».boundaryL2VecEquivLp`,
  `Papers.«arxiv-2011.07789».contactTraceLpL`,
  `Papers.«arxiv-2011.07789».isCompactOperator_contactTrace`,
  `Papers.«arxiv-2011.07789».isCompactOperator_contactTraceLpL`,
  `Papers.«arxiv-2011.07789».not_surjective_contactTrace`,
  `Papers.«arxiv-2011.07789».not_surjective_contactTraceLpL`.
* Elasticity, load, and contact potential operators:
  `Papers.«arxiv-2011.07789».contactStrainL`,
  `Papers.«arxiv-2011.07789».pointwiseStrain`,
  `Papers.«arxiv-2011.07789».elasticForm`,
  `Papers.«arxiv-2011.07789».contactLoadOp`,
  `Papers.«arxiv-2011.07789».contactPotentialJ`.
* Contact problem formulations and equivalences (`\label{p2}`, `\label{p3}`, `\label{p4}`):
  `Papers.«arxiv-2011.07789».IsStrongContactSolution`,
  `Papers.«arxiv-2011.07789».IsVariationalContactSolution`,
  `Papers.«arxiv-2011.07789».strongContactSolution_to_variational`,
  `Papers.«arxiv-2011.07789».IsAbstractContactSolution`,
  `Papers.«arxiv-2011.07789».isVariationalContactSolution_iff_isAbstractContactSolution`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
  VariationalAnalysis
open scoped Distributions ENNReal InnerProductSpace NNReal TestFunction

namespace Papers.arxiv_2011_07789

/-! ### 1. Contact Spaces, Boundary Partitions, and Compact Trace Operators -/

section ContactSpaces

variable {d : ℕ}

/-- Vector-valued `L²(Ω; ℝ^d)` space on an open domain `Ω ⊆ ℝ^d`. -/
abbrev VolumeL2Vec (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))

/-- Vector-valued `L²(Γ; ℝ^d)` boundary space with respect to `(d - 1)`-dimensional Euclidean
surface measure restricted to `Γ ⊆ ∂Ω`. -/
abbrev BoundaryL2Vec (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) :=
  PiLp 2 (fun _ : Fin d ↦
    Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ))

/-- Admissible contact displacement space `𝒱 = {v ∈ H¹(Ω; ℝ^d) | v = 0 on Σ₁}`
(`\label{e.6.v11}`). -/
def ContactDisplacementSpace (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d))) : Type _ :=
  MixedDirichletH1Vec hd hΩ S₁

instance (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d))) :
    NormedAddCommGroup (ContactDisplacementSpace hd hΩ S₁) :=
  inferInstanceAs (NormedAddCommGroup (MixedDirichletH1Vec hd hΩ S₁))

instance (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d))) :
    InnerProductSpace ℝ (ContactDisplacementSpace hd hΩ S₁) :=
  inferInstanceAs (InnerProductSpace ℝ (MixedDirichletH1Vec hd hΩ S₁))

instance (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d))) :
    CompleteSpace (ContactDisplacementSpace hd hΩ S₁) :=
  inferInstanceAs (CompleteSpace (MixedDirichletH1Vec hd hΩ S₁))

instance (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d))) :
    TopologicalSpace.SeparableSpace (ContactDisplacementSpace hd hΩ S₁) := by
  have : SecondCountableTopology ↥(TauCeti.W1p volume Ω 2) :=
    TauCeti.W1p.secondCountableTopology (by norm_num)
  have : SecondCountableTopology (SobolevH1Vec Ω) :=
    (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin d ↦ ↥(TauCeti.W1p volume Ω 2))).toHomeomorph.secondCountableTopology
  have : SecondCountableTopology ↥(MixedDirichletH1Vec hd hΩ S₁) :=
    Subtype.secondCountableTopology (MixedDirichletH1Vec hd hΩ S₁ : Set (SobolevH1Vec Ω))
  exact inferInstanceAs (TopologicalSpace.SeparableSpace (MixedDirichletH1Vec hd hΩ S₁))

/-- Canonical embedding of `ContactDisplacementSpace` into `MixedDirichletH1Vec`. -/
def ContactDisplacementSpace.toMixedDirichletL (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d))) :
    ContactDisplacementSpace hd hΩ S₁ →L[ℝ] MixedDirichletH1Vec hd hΩ S₁ :=
  ContinuousLinearMap.id ℝ (MixedDirichletH1Vec hd hΩ S₁)

instance (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d))) :
    CoeOut (ContactDisplacementSpace hd hΩ S₁) (MixedDirichletH1Vec hd hΩ S₁) where
  coe u := ContactDisplacementSpace.toMixedDirichletL hd hΩ S₁ u

instance (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d))) :
    CoeOut (ContactDisplacementSpace hd hΩ S₁) (SobolevH1Vec Ω) where
  coe u := ((ContactDisplacementSpace.toMixedDirichletL hd hΩ S₁ u :
    MixedDirichletH1Vec hd hΩ S₁) : SobolevH1Vec Ω)

/-- Three-way measurable disjoint boundary partition `∂Ω = Σ₁ ∪ Σ₂ ∪ Σ₃` with `σ_∂(Σ₁) > 0`
(Section 5, line 657). -/
def IsContactBoundaryPartition (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  MeasurableSet S₁ ∧ MeasurableSet S₂ ∧ MeasurableSet S₃ ∧
  Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₂ S₃ ∧
  S₁ ∪ S₂ ∪ S₃ = frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
  0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁

/-- Definitional characterization of `IsContactBoundaryPartition`. -/
@[simp] theorem isContactBoundaryPartition_iff (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))) :
    IsContactBoundaryPartition Ω S₁ S₂ S₃ ↔
      MeasurableSet S₁ ∧ MeasurableSet S₂ ∧ MeasurableSet S₃ ∧
      Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₂ S₃ ∧
      S₁ ∪ S₂ ∪ S₃ = frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁ :=
  Iff.rfl

/-- Contact boundary trace operator `γ : 𝒱 →L[ℝ] L²(Σ₃; ℝ^d)` (`\label{e.6.v11}`). -/
def contactTraceL (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ S₃ : Set (EuclideanSpace ℝ (Fin d))) :
    ContactDisplacementSpace hd hΩ S₁ →L[ℝ]
      PiLp 2 (fun _ : Fin d ↦
        Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃)) :=
  ((vecPartialBoundaryTraceL hd hΩ S₃).comp (mixedDirichletSubmodule hd hΩ S₁).subtypeL).comp
    (ContactDisplacementSpace.toMixedDirichletL hd hΩ S₁)

/-- Componentwise evaluation of `contactTraceL`. -/
@[simp] theorem contactTraceL_apply (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ S₃ : Set (EuclideanSpace ℝ (Fin d)))
    (u : ContactDisplacementSpace hd hΩ S₁) (i : Fin d) :
    contactTraceL hd hΩ S₁ S₃ u i = partialBoundaryTraceL hd hΩ S₃ ((u : SobolevH1Vec Ω) i) :=
  vecPartialBoundaryTraceL_apply hd hΩ S₃ _ i

/-- Neumann traction boundary trace operator `γ_{Σ₂} : 𝒱 →L[ℝ] L²(Σ₂; ℝ^d)`. -/
def tractionTraceL (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))) :
    ContactDisplacementSpace hd hΩ S₁ →L[ℝ]
      PiLp 2 (fun _ : Fin d ↦
        Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₂)) :=
  ((vecPartialBoundaryTraceL hd hΩ S₂).comp (mixedDirichletSubmodule hd hΩ S₁).subtypeL).comp
    (ContactDisplacementSpace.toMixedDirichletL hd hΩ S₁)

/-- Componentwise evaluation of `tractionTraceL`. -/
@[simp] theorem tractionTraceL_apply (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ S₂ : Set (EuclideanSpace ℝ (Fin d)))
    (u : ContactDisplacementSpace hd hΩ S₁) (i : Fin d) :
    tractionTraceL hd hΩ S₁ S₂ u i = partialBoundaryTraceL hd hΩ S₂ ((u : SobolevH1Vec Ω) i) :=
  vecPartialBoundaryTraceL_apply hd hΩ S₂ _ i

/-- Volume evaluation map `𝒱 →L[ℝ] L²(Ω; ℝ^d)`. -/
def contactValueL (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d))) :
    ContactDisplacementSpace hd hΩ S₁ →L[ℝ] VolumeL2Vec Ω :=
  ((sobolevH1VecValueL (Ω := Ω)).comp (mixedDirichletSubmodule hd hΩ S₁).subtypeL).comp
    (ContactDisplacementSpace.toMixedDirichletL hd hΩ S₁)

/-- Componentwise evaluation of `contactValueL`. -/
@[simp] theorem contactValueL_apply (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (u : ContactDisplacementSpace hd hΩ S₁) (i : Fin d) :
    contactValueL hd hΩ S₁ u i = W1p.value ((u : SobolevH1Vec Ω) i) :=
  sobolevH1VecValueL_apply _ i

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_real s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add hfa hfs, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_piLp_of_components {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (w : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 μ)) :
    MemLp (fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ (w i : α → ℝ) x)) 2 μ := by
  have heq : (fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ (w i : α → ℝ) x)) =
      fun x ↦ ∑ i : Fin d,
        WithLp.toLp 2 (fun j : Fin d ↦ if j = i then (w i : α → ℝ) x else (0 : ℝ)) := by
    ext x j
    simp [Finset.sum_apply]
  have hmeas : AEStronglyMeasurable
      (fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ (w i : α → ℝ) x)) μ := by
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin d))
      (f := fun (i : Fin d) (x : α) ↦
        (WithLp.toLp 2 (fun j : Fin d ↦ if j = i then (w i : α → ℝ) x else (0 : ℝ)) :
          PiLp 2 (fun _ : Fin d ↦ ℝ))) fun i _ ↦ ?_
    refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d ↦ ℝ)).comp_aestronglyMeasurable ?_
    refine Continuous.comp_aestronglyMeasurable
      (g := fun (r : ℝ) (j : Fin d) ↦ if j = i then r else (0 : ℝ))
      (continuous_pi fun j : Fin d ↦ ?_) (Lp.aestronglyMeasurable (w i))
    by_cases hj : j = i
    · simpa [hj] using continuous_id'
    · simpa [hj] using continuous_const
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hpt : (fun x ↦ ‖WithLp.toLp 2 (fun i : Fin d ↦ (w i : α → ℝ) x)‖ ^ 2) =
      fun x ↦ ∑ i : Fin d, ((w i : α → ℝ) x) ^ 2 := by
    ext x
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hpt]
  exact integrable_finset_sum_real _ _ fun i _ ↦ (Lp.memLp (w i)).integrable_sq

private lemma memLp_component_of_piLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) (i : Fin d) :
    MemLp (fun x ↦ (f : α → EuclideanSpace ℝ (Fin d)) x i) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ (f : α → EuclideanSpace ℝ (Fin d)) x i) μ :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable f)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hf2 : Integrable (fun x ↦ ‖(f : α → EuclideanSpace ℝ (Fin d)) x‖ ^ 2) μ :=
    (Lp.memLp f).norm.integrable_sq
  refine hf2.mono' (hmeas.norm.pow 2) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  gcongr
  exact PiLp.norm_apply_le ((f : α → EuclideanSpace ℝ (Fin d)) x) i

/-- Canonical linear isometric equivalence identifying `BoundaryL2Vec Ω Γ`
(`PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (σ_∂ ⌞ Γ))`) with `Lp (EuclideanSpace ℝ (Fin d)) 2 (σ_∂ ⌞ Γ)`. -/
def boundaryL2VecEquivLp (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    BoundaryL2Vec Ω Γ ≃ₗᵢ[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ) where
  toFun w := MemLp.toLp _ (memLp_piLp_of_components w)
  invFun f := WithLp.toLp 2 (fun i ↦ MemLp.toLp _ (memLp_component_of_piLp f i))
  left_inv w := by
    refine PiLp.ext fun i ↦ Lp.ext_iff.mpr ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_component_of_piLp
      (MemLp.toLp _ (memLp_piLp_of_components w)) i),
      MemLp.coeFn_toLp (memLp_piLp_of_components w)] with x hx1 hx2
    rw [hx1, hx2]
  right_inv f := by
    refine Lp.ext_iff.mpr ?_
    have hall : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ),
        ∀ i : Fin d, (MemLp.toLp _ (memLp_component_of_piLp f i) :
          EuclideanSpace ℝ (Fin d) → ℝ) x = (f : _ → EuclideanSpace ℝ (Fin d)) x i :=
      ae_all_iff.mpr fun i ↦ MemLp.coeFn_toLp (memLp_component_of_piLp f i)
    filter_upwards [MemLp.coeFn_toLp (memLp_piLp_of_components
      (WithLp.toLp 2 (fun i ↦ MemLp.toLp _ (memLp_component_of_piLp f i)))), hall] with x hx1 hx2
    rw [hx1]
    exact PiLp.ext hx2
  map_add' w₁ w₂ := by
    refine Lp.ext_iff.mpr ?_
    have hall : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ),
        ∀ i : Fin d, ((w₁ + w₂) i : _ → ℝ) x = (w₁ i : _ → ℝ) x + (w₂ i : _ → ℝ) x :=
      ae_all_iff.mpr fun i ↦ Lp.coeFn_add (w₁ i) (w₂ i)
    filter_upwards [MemLp.coeFn_toLp (memLp_piLp_of_components (w₁ + w₂)),
      Lp.coeFn_add (MemLp.toLp _ (memLp_piLp_of_components w₁))
        (MemLp.toLp _ (memLp_piLp_of_components w₂)),
      MemLp.coeFn_toLp (memLp_piLp_of_components w₁),
      MemLp.coeFn_toLp (memLp_piLp_of_components w₂), hall] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4]
    exact PiLp.ext fun i ↦ h5 i
  map_smul' c w := by
    refine Lp.ext_iff.mpr ?_
    have hall : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ),
        ∀ i : Fin d, ((c • w) i : _ → ℝ) x = c * (w i : _ → ℝ) x :=
      ae_all_iff.mpr fun i ↦ by
        filter_upwards [Lp.coeFn_smul c (w i)] with x hx
        simpa [smul_eq_mul] using hx
    filter_upwards [MemLp.coeFn_toLp (memLp_piLp_of_components (c • w)),
      Lp.coeFn_smul c (MemLp.toLp _ (memLp_piLp_of_components w)),
      MemLp.coeFn_toLp (memLp_piLp_of_components w), hall] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
    exact PiLp.ext fun i ↦ by simpa [smul_eq_mul] using h4 i
  norm_map' w := by
    let μ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ
    have hsq : ‖MemLp.toLp _ (memLp_piLp_of_components w)‖ ^ 2 = ‖w‖ ^ 2 := by
      have h1 : ⟪MemLp.toLp _ (memLp_piLp_of_components w),
          MemLp.toLp _ (memLp_piLp_of_components w)⟫_ℝ =
          ‖MemLp.toLp _ (memLp_piLp_of_components w)‖ ^ 2 :=
        real_inner_self_eq_norm_sq _
      rw [← h1, L2.inner_def, PiLp.norm_sq_eq_of_L2]
      have hae : (fun x ↦ ⟪(MemLp.toLp _ (memLp_piLp_of_components w) :
            _ → EuclideanSpace ℝ (Fin d)) x,
          (MemLp.toLp _ (memLp_piLp_of_components w) :
            _ → EuclideanSpace ℝ (Fin d)) x⟫_ℝ) =ᵐ[μ]
          fun x ↦ ∑ i : Fin d, ((w i : _ → ℝ) x) ^ 2 := by
        filter_upwards [MemLp.coeFn_toLp (memLp_piLp_of_components w)] with x hx
        rw [hx, real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
      rw [integral_congr_ae hae,
        integral_finset_sum_real _ _ fun i _ ↦ (Lp.memLp (w i)).integrable_sq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : ⟪w i, w i⟫_ℝ = ‖w i‖ ^ 2 := real_inner_self_eq_norm_sq (w i)
      rw [← hi, L2.inner_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply, conj_trivial]; ring
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans
      ((congrArg Real.sqrt hsq).trans (Real.sqrt_sq (norm_nonneg w)))

/-- Almost-everywhere component formula for `boundaryL2VecEquivLp`. -/
theorem boundaryL2VecEquivLp_ae (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (w : BoundaryL2Vec Ω Γ) :
    (boundaryL2VecEquivLp Ω Γ w :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ]
      fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ (w i : EuclideanSpace ℝ (Fin d) → ℝ) x) :=
  MemLp.coeFn_toLp (memLp_piLp_of_components w)

/-- Contact trace operator valued directly in `Lp (EuclideanSpace ℝ (Fin d)) 2 (σ_∂ ⌞ Σ₃)`. -/
def contactTraceLpL (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ S₃ : Set (EuclideanSpace ℝ (Fin d))) :
    ContactDisplacementSpace hd hΩ S₁ →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃) :=
  (boundaryL2VecEquivLp Ω S₃).toLinearIsometry.toContinuousLinearMap.comp
    (contactTraceL hd hΩ S₁ S₃)

private lemma isCompactOperator_finset_sum {ι X Y : Type*}
    [NormedAddCommGroup X] [Module ℝ X] [NormedAddCommGroup Y] [Module ℝ Y]
    (s : Finset ι) (T : ι → X →L[ℝ] Y) (hT : ∀ i ∈ s, IsCompactOperator (T i)) :
    IsCompactOperator (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isCompactOperator_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hT a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))

private lemma isCompactOperator_piLpMap {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : X →L[ℝ] Y} (hT : IsCompactOperator T) :
    IsCompactOperator (LinearMap.mkContinuous
      { toFun := fun u : PiLp 2 (fun _ : Fin d ↦ X) ↦ WithLp.toLp 2 (fun i ↦ T (u.ofLp i))
        map_add' := fun u v ↦ PiLp.ext fun i ↦ map_add T (u.ofLp i) (v.ofLp i)
        map_smul' := fun (c : ℝ) (u : PiLp 2 (fun _ : Fin d ↦ X)) ↦ PiLp.ext fun i ↦ by
          change T ((c • u).ofLp i) =
            ((RingHom.id ℝ c) • WithLp.toLp 2 fun j ↦ T (u.ofLp j)).ofLp i
          simp [PiLp.smul_apply] }
      ‖T‖ fun u ↦ le_of_sq_le_sq (by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦
          (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (u.ofLp i)) 2).trans_eq (mul_pow _ _ 2))
        (mul_nonneg (norm_nonneg T) (norm_nonneg u))) := by
  let ι : Fin d → Y →L[ℝ] PiLp 2 (fun _ : Fin d ↦ Y) := fun i ↦
    LinearMap.mkContinuous
      { toFun := fun y ↦ WithLp.toLp 2 (fun j ↦ if j = i then y else 0)
        map_add' := fun y₁ y₂ ↦ PiLp.ext fun j ↦ by by_cases hj : j = i <;> simp [hj]
        map_smul' := fun (c : ℝ) (y : Y) ↦ PiLp.ext fun j ↦ by
          change (if j = i then c • y else (0 : Y)) =
            ((RingHom.id ℝ c) • WithLp.toLp 2 fun j ↦ if j = i then y else 0).ofLp j
          by_cases hj : j = i <;> simp [PiLp.smul_apply, hj] }
      1 fun y ↦ by
        rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg y)
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [PiLp.norm_sq_eq_of_L2]
        have hsum : (∑ j : Fin d, ‖if j = i then y else (0 : Y)‖ ^ 2) =
            ∑ j : Fin d, if j = i then ‖y‖ ^ 2 else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
        rw [hsum, Finset.sum_ite_eq' Finset.univ i]; simp
  let π : Fin d → PiLp 2 (fun _ : Fin d ↦ X) →L[ℝ] X := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ X) i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ X)).toContinuousLinearMap
  have hsum_comp : IsCompactOperator (∑ i : Fin d, (ι i).comp (T.comp (π i))) :=
    isCompactOperator_finset_sum Finset.univ
      (fun i ↦ (ι i).comp (T.comp (π i))) fun i _ ↦ (hT.comp_clm (π i)).clm_comp (ι i)
  have hP_eq :
      (LinearMap.mkContinuous
        { toFun := fun u : PiLp 2 (fun _ : Fin d ↦ X) ↦ WithLp.toLp 2 (fun i ↦ T (u.ofLp i))
          map_add' := fun u v ↦ PiLp.ext fun i ↦ map_add T (u.ofLp i) (v.ofLp i)
          map_smul' := fun (c : ℝ) (u : PiLp 2 (fun _ : Fin d ↦ X)) ↦ PiLp.ext fun i ↦ by
            change T ((c • u).ofLp i) =
              ((RingHom.id ℝ c) • WithLp.toLp 2 fun j ↦ T (u.ofLp j)).ofLp i
            simp [PiLp.smul_apply] }
        ‖T‖ fun u ↦ le_of_sq_le_sq (by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ ↦
            (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (u.ofLp i)) 2).trans_eq (mul_pow _ _ 2))
          (mul_nonneg (norm_nonneg T) (norm_nonneg u))) =
        ∑ i : Fin d, (ι i).comp (T.comp (π i)) := by
    refine ContinuousLinearMap.ext fun u ↦ PiLp.ext fun j ↦ ?_
    simp [ι, π]
  rw [hP_eq, FunLike.coe_sum]
  exact hsum_comp

private lemma measurePreserving_euclideanSplitEquiv_surface (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
    let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
      ⟨e '' (Ω : Set (EuclideanSpace ℝ (Fin d))), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
    MeasurePreserving (euclideanSplitEquiv hd)
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
      ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict
        (frontier (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))))) := by
  intro e Ω'
  have hmp_all : MeasurePreserving (euclideanSplitEquiv hd)
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
      (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) := by
    refine ⟨(euclideanSplitEquiv hd).continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (euclideanSplitEquiv hd).continuous.measurable hs,
      finrank_euclideanSpace_fin]
    have hpre : euclideanSplitEquiv hd ⁻¹' s = (euclideanSplitEquiv hd).symm '' s := by
      ext x
      exact ⟨fun hx ↦ ⟨euclideanSplitEquiv hd x, hx, (euclideanSplitEquiv hd).symm_apply_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ by
          rw [← hyx, Set.mem_preimage, (euclideanSplitEquiv hd).apply_symm_apply]; exact hy⟩
    rw [hpre]
    exact (euclideanSplitEquiv hd).symm.isometry.euclideanHausdorffMeasure_image s
  have hfr : (euclideanSplitEquiv hd) ⁻¹'
      frontier (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) =
      frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    change (euclideanSplitEquiv hd) ⁻¹'
        frontier ((euclideanSplitEquiv hd).toHomeomorph '' (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))
    rw [← (euclideanSplitEquiv hd).toHomeomorph.image_frontier]
    exact (euclideanSplitEquiv hd).injective.preimage_image _
  rw [euclideanSurfaceMeasure_def, ← hfr]
  exact hmp_all.restrict_preimage isClosed_frontier.measurableSet

private lemma norm_frontierTraceEuclidL_test_le (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {L : NNReal} {C : ℝ}
    (Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))
    (hΩ'_lip : (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).IsLipschitzDomainWith L)
    (hΩ'_bdd : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))))
    (hΩ'_eq : (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) =
      (euclideanSplitEquiv hd).toAffineIsometryEquiv.symm ⁻¹'
        (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_eq : (Ω : Set (EuclideanSpace ℝ (Fin d))) =
      (euclideanSplitEquiv hd).toAffineIsometryEquiv ⁻¹'
        (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))))
    (hmp_surf : MeasurePreserving (euclideanSplitEquiv hd)
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
      ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict
        (frontier (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))))))
    (hmp_vol : MeasurePreserving (euclideanSplitEquiv hd)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))))
    (hC_bound : ∀ u' : W1p volume Ω' 2,
      ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ'_lip hΩ'_bdd u'‖ ≤
        C * ‖W1p.value u'‖ ^ (1 / 2 : ℝ) * ‖u'‖ ^ (1 / 2 : ℝ))
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))), ℝ)) :
    let u := W1p.compAffineIsometryEquivL (p := 2)
      (euclideanSplitEquiv hd).toAffineIsometryEquiv hΩ_eq
      (W1p.restrictL (p := 2) (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ))
    ‖frontierTraceEuclidL hd hΩ u‖ ≤
      max C 1 * ‖W1p.value u‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ) := by
  intro u
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  let u' : W1p volume Ω' 2 :=
    W1p.restrictL (p := 2) (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have hu'_val : W1p.value u' =ᵐ[volume.restrict (Ω' : Set _)] (φ : _ → ℝ) :=
    W1p.value_restrictL_ofTestFunctionₗ_ae (le_top : Ω' ≤ ⊤) φ
  have hu_val : W1p.value u =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ (φ : _ → ℝ) (euclideanSplitEquiv hd x) :=
    (W1p.value_compAffineIsometryEquivL_ae e hΩ_eq u').trans
      (hmp_vol.quasiMeasurePreserving.ae hu'_val)
  have htr_u : frontierTraceEuclidL hd hΩ u =ᵐ[euclideanSurfaceMeasure (Ω : Set _)]
      fun x ↦ (φ : _ → ℝ) (euclideanSplitEquiv hd x) :=
    frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ
      (φ.continuous.comp (euclideanSplitEquiv hd).continuous).continuousOn hu_val
  have htr_u' : W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ'_lip hΩ'_bdd u' =ᵐ[
        (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
          Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict
          (frontier (Ω' : Set _))] (φ : _ → ℝ) :=
    W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ'_lip hΩ'_bdd
      φ.continuous.continuousOn hu'_val
  have hnorm_tr : ‖frontierTraceEuclidL hd hΩ u‖ =
      ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ'_lip hΩ'_bdd u'‖ := by
    simp only [Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_ae htr_u]
    change eLpNorm ((φ : _ → ℝ) ∘ euclideanSplitEquiv hd) 2
        (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      eLpNorm (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ'_lip hΩ'_bdd u' : _ → ℝ) 2
        ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
          Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict
          (frontier (Ω' : Set _)))
    rw [eLpNorm_comp_measurePreserving φ.continuous.aestronglyMeasurable hmp_surf,
      eLpNorm_congr_ae htr_u']
  have hnorm_val : ‖W1p.value u‖ = ‖W1p.value u'‖ := by
    simp only [Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_ae hu_val]
    change eLpNorm ((φ : _ → ℝ) ∘ euclideanSplitEquiv hd) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      eLpNorm (W1p.value u' : _ → ℝ) 2 (volume.restrict (Ω' : Set _))
    rw [eLpNorm_comp_measurePreserving φ.continuous.aestronglyMeasurable hmp_vol,
      eLpNorm_congr_ae hu'_val]
  have hnorm_u : ‖u'‖ ≤ ‖u‖ := by
    have hinv : W1p.compAffineIsometryEquivL (p := 2) e.symm hΩ'_eq u = u' :=
      W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL e hΩ_eq hΩ'_eq u'
    rw [← hinv]
    exact W1p.norm_compAffineIsometryEquivL_le e.symm hΩ'_eq u
  calc ‖frontierTraceEuclidL hd hΩ u‖
      = ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ'_lip hΩ'_bdd u'‖ := hnorm_tr
    _ ≤ C * ‖W1p.value u'‖ ^ (1 / 2 : ℝ) * ‖u'‖ ^ (1 / 2 : ℝ) := hC_bound u'
    _ ≤ max C 1 * ‖W1p.value u‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ) := by
        rw [hnorm_val]
        refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
          (Real.rpow_le_rpow (norm_nonneg _) hnorm_u (by norm_num)) (by positivity) (by positivity)

private lemma exists_norm_frontierTraceEuclidL_le_mul_rpow (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume Ω 2,
      ‖frontierTraceEuclidL hd hΩ u‖ ≤
        C * ‖W1p.value u‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨L, hLD_lip, hLD_bdd⟩ :=
    IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  set Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    ⟨e '' (Ω : Set (EuclideanSpace ℝ (Fin d))), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩ with hΩ'_def
  have hΩ'_lip :
      (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).IsLipschitzDomainWith L := by
    rw [hΩ'_def]; exact hLD_lip
  have hΩ'_bdd :
      Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) := by
    rw [hΩ'_def]; exact hLD_bdd
  have hΩ'_eq : (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) =
      e.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [hΩ'_def]; exact e.toEquiv.image_eq_preimage_symm _
  have hΩ_eq : (Ω : Set (EuclideanSpace ℝ (Fin d))) =
      e ⁻¹' (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) := by
    rw [hΩ'_eq, ← Set.preimage_comp]
    ext x; simp
  have hmp_surf : MeasurePreserving (euclideanSplitEquiv hd)
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
      ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict
        (frontier (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))))) := by
    rw [hΩ'_def]; exact measurePreserving_euclideanSplitEquiv_surface hd Ω
  have hmp_vol : MeasurePreserving (euclideanSplitEquiv hd)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))) := by
    have h1 := (euclideanSplitEquiv hd).measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
    have hΩ_eq' : (Ω : Set (EuclideanSpace ℝ (Fin d))) =
        (euclideanSplitEquiv hd) ⁻¹' (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) :=
      hΩ_eq
    rw [← hΩ_eq'] at h1
    exact h1
  clear_value Ω'
  obtain ⟨C, _, hC_bound⟩ :=
    W1p.exists_norm_frontierTrace_le_mul_rpow (Ω := Ω') hΩ'_lip hΩ'_bdd
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), ?_⟩
  let R' : 𝓓((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))), ℝ) →
      W1p volume Ω' 2 := fun φ ↦
    W1p.restrictL (p := 2) (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have hdense_R' : DenseRange R' :=
    W1p.denseRange_restrictL_ofTestFunctionₗ_top (p := 2) ENNReal.ofNat_ne_top hΩ'_lip hΩ'_bdd
  let pushL : W1p volume Ω' 2 →L[ℝ] W1p volume Ω 2 :=
    W1p.compAffineIsometryEquivL (p := 2) e hΩ_eq
  have hpush_surj : Function.Surjective pushL := fun u ↦
    ⟨W1p.compAffineIsometryEquivL (p := 2) e.symm hΩ'_eq u,
      W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL e.symm hΩ'_eq hΩ_eq u⟩
  have hdense : DenseRange (pushL ∘ R') :=
    hpush_surj.denseRange.comp hdense_R' pushL.continuous
  have hlhs_cont : Continuous fun u : W1p volume Ω 2 ↦ ‖frontierTraceEuclidL hd hΩ u‖ :=
    continuous_norm.comp (frontierTraceEuclidL hd hΩ).continuous
  have hrhs_cont : Continuous fun u : W1p volume Ω 2 ↦
      max C 1 * ‖W1p.value u‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ) := by
    have h1 : Continuous fun u : W1p volume Ω 2 ↦ ‖W1p.value u‖ ^ (1 / 2 : ℝ) := by
      have heq : (fun u : W1p volume Ω 2 ↦ ‖W1p.value u‖ ^ (1 / 2 : ℝ)) =
          fun u ↦ ‖W1p.valueL (mu := volume) (Omega := Ω) (p := 2) u‖ ^ (1 / 2 : ℝ) := by
        ext u; rw [W1p.valueL_apply]
      rw [heq]
      exact Continuous.rpow_const (continuous_norm.comp
        (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous)
        fun _ ↦ Or.inr (by norm_num)
    have h2 : Continuous fun u : W1p volume Ω 2 ↦ ‖u‖ ^ (1 / 2 : ℝ) :=
      continuous_norm.rpow_const fun _ ↦ Or.inr (by norm_num)
    exact (continuous_const.mul h1).mul h2
  intro u
  refine hdense.induction_on u (isClosed_le hlhs_cont hrhs_cont) fun φ ↦ ?_
  exact norm_frontierTraceEuclidL_test_le hd hΩ Ω' hΩ'_lip hΩ'_bdd
    hΩ'_eq hΩ_eq hmp_surf hmp_vol hC_bound φ

/-- **Compactness of the scalar Euclidean frontier trace** `frontierTraceEuclidL` on bounded
Lipschitz domains. -/
theorem isCompactOperator_frontierTraceEuclidL (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCompactOperator (frontierTraceEuclidL hd hΩ) := by
  obtain ⟨C, _, hC⟩ := exists_norm_frontierTraceEuclidL_le_mul_rpow hd hΩ
  have hK := isCompactOperator_w1pValueL_of_isBoundedLipschitzDomain hd hΩ
  refine hK.of_norm_le_mul_rpow_mul_rpow
    (T₀ := (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).toLinearMap)
    (ContinuousLinearMap.id ℝ (W1p volume Ω 2))
    (T := (frontierTraceEuclidL hd hΩ).toLinearMap)
    (C := C) (θ := 1 / 2) (by norm_num) (by norm_num) fun u ↦ ?_
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  simpa only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply, W1p.valueL_apply, hsub]
    using hC u

/-- **Compactness of the contact boundary trace** `contactTraceL : 𝒱 →L[ℝ] L²(Σ₃; ℝ^d)`
(Section 5, line 820). -/
theorem isCompactOperator_contactTrace (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ S₃ : Set (EuclideanSpace ℝ (Fin d))) :
    IsCompactOperator (contactTraceL hd hΩ S₁ S₃) := by
  obtain ⟨C, _, hC⟩ := exists_norm_frontierTraceEuclidL_le_mul_rpow hd hΩ
  have hK := isCompactOperator_w1pValueL_of_isBoundedLipschitzDomain hd hΩ
  have hpart : IsCompactOperator (partialBoundaryTraceL hd hΩ S₃) := by
    refine hK.of_norm_le_mul_rpow_mul_rpow
      (T₀ := (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).toLinearMap)
      (ContinuousLinearMap.id ℝ (W1p volume Ω 2))
      (T := (partialBoundaryTraceL hd hΩ S₃).toLinearMap)
      (C := C) (θ := 1 / 2) (by norm_num) (by norm_num) fun u ↦ ?_
    have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    simpa only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply, W1p.valueL_apply, hsub]
      using (norm_partialBoundaryTraceL_le hd hΩ S₃ u).trans (hC u)
  have hvec : IsCompactOperator (vecPartialBoundaryTraceL hd hΩ S₃) := by
    have heq : vecPartialBoundaryTraceL hd hΩ S₃ =
        LinearMap.mkContinuous
          { toFun := fun u : PiLp 2 (fun _ : Fin d ↦ W1p volume Ω 2) ↦
              WithLp.toLp 2 (fun i ↦ partialBoundaryTraceL hd hΩ S₃ (u i))
            map_add' := fun u v ↦ PiLp.ext fun i ↦
              map_add (partialBoundaryTraceL hd hΩ S₃) (u i) (v i)
            map_smul' := fun (c : ℝ) (u : PiLp 2 (fun _ : Fin d ↦ W1p volume Ω 2)) ↦
              PiLp.ext fun i ↦ by
                change partialBoundaryTraceL hd hΩ S₃ ((c • u).ofLp i) =
                  ((RingHom.id ℝ c) • WithLp.toLp 2 fun j ↦
                    partialBoundaryTraceL hd hΩ S₃ (u.ofLp j)).ofLp i
                simp [PiLp.smul_apply] }
          ‖partialBoundaryTraceL hd hΩ S₃‖ fun u ↦ le_of_sq_le_sq (by
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
            rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
            exact Finset.sum_le_sum fun i _ ↦
              (pow_le_pow_left₀ (norm_nonneg _)
                ((partialBoundaryTraceL hd hΩ S₃).le_opNorm (u i)) 2).trans_eq (mul_pow _ _ 2))
            (mul_nonneg (norm_nonneg _) (norm_nonneg u)) :=
      ContinuousLinearMap.ext fun u ↦ PiLp.ext fun i ↦ vecPartialBoundaryTraceL_apply hd hΩ S₃ u i
    rw [heq]
    exact isCompactOperator_piLpMap (d := d) hpart
  exact hvec.comp_clm (mixedDirichletSubmodule hd hΩ S₁).subtypeL

/-- Compactness of `contactTraceLpL : 𝒱 →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (σ_∂ ⌞ Σ₃)`. -/
theorem isCompactOperator_contactTraceLpL (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ S₃ : Set (EuclideanSpace ℝ (Fin d))) :
    IsCompactOperator (contactTraceLpL hd hΩ S₁ S₃) := by
  rw [contactTraceLpL]
  exact (isCompactOperator_contactTrace hd hΩ S₁ S₃).clm_comp
    (boundaryL2VecEquivLp Ω S₃).toLinearIsometry.toContinuousLinearMap

/-- **Non-surjectivity of the contact trace operator** whenever `L²(Σ₃; ℝ^d)` is
infinite-dimensional (supporting `README.md#formalization-notes` on Section 3 `(HN)` and Section 5
line 820). -/
theorem not_surjective_contactTrace (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ S₃ : Set (EuclideanSpace ℝ (Fin d)))
    (hinf : ¬ FiniteDimensional ℝ (BoundaryL2Vec Ω S₃)) :
    ¬ Function.Surjective (contactTraceL hd hΩ S₁ S₃) :=
  not_surjective_of_isCompactOperator_of_infiniteDimensional hinf
    (isCompactOperator_contactTrace hd hΩ S₁ S₃)

/-- Non-surjectivity of `contactTraceLpL` when `Lp (EuclideanSpace ℝ (Fin d)) 2 (σ_∂ ⌞ Σ₃)` is
infinite-dimensional. -/
theorem not_surjective_contactTraceLpL (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ S₃ : Set (EuclideanSpace ℝ (Fin d)))
    (hinf : ¬ FiniteDimensional ℝ
      (Lp (EuclideanSpace ℝ (Fin d)) 2
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))) :
    ¬ Function.Surjective (contactTraceLpL hd hΩ S₁ S₃) :=
  not_surjective_of_isCompactOperator_of_infiniteDimensional hinf
    (isCompactOperator_contactTraceLpL hd hΩ S₁ S₃)

end ContactSpaces

/-! ### 2. Symmetric Strain, Elasticity Pairing, and Contact Potential Functional -/

section ElasticAndContactForms

variable {d : ℕ}

/-- Space `𝕊^d` of `d × d` real symmetric matrices equipped with the Frobenius inner product
`⟪ξ, ζ⟫ = ∑_{i,j} ξ_{ij} ζ_{ij}` (Section 5, line 660). -/
def SymmMatrix (d : ℕ) :
    Submodule ℝ (PiLp 2 (fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦ ℝ))) where
  carrier := {ξ | ∀ i j : Fin d, ξ i j = ξ j i}
  add_mem' ha hb i j := by simp [ha i j, hb i j]
  zero_mem' i j := by simp
  smul_mem' c {x} hx i j := by simp [hx i j]

/-- Frobenius inner product formula on `SymmMatrix d`. -/
theorem inner_symmMatrix_eq (ξ ζ : SymmMatrix d) :
    ⟪ξ, ζ⟫_ℝ = ∑ i : Fin d, ∑ j : Fin d, (ξ.1 i) j * (ζ.1 i) j := by
  change ⟪(ξ : PiLp 2 (fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦ ℝ))),
    (ζ : PiLp 2 (fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦ ℝ)))⟫_ℝ = _
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Squared Frobenius norm on `SymmMatrix d`. -/
theorem norm_symmMatrix_sq (ξ : SymmMatrix d) :
    ‖ξ‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, ((ξ.1 i) j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_symmMatrix_eq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Space `ℋ` of `L²(Ω; ℝ^{d×d})` symmetric-strain tensor fields (`\label{ee.6.16}`). -/
abbrev StrainL2Space (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  PiLp 2 (fun _ : Fin d ↦
    PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))

/-- Linearized symmetric strain operator `ε : 𝒱 →L[ℝ] ℋ` restricted to `𝒱`. -/
def contactStrainL (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d))) :
    ContactDisplacementSpace hd hΩ S₁ →L[ℝ] StrainL2Space Ω :=
  ((sobolevSymmStrainL (Ω := Ω)).comp (mixedDirichletSubmodule hd hΩ S₁).subtypeL).comp
    (ContactDisplacementSpace.toMixedDirichletL hd hΩ S₁)

/-- Norm and strain compatibility between `ContactDisplacementSpace` and `MixedDirichletH1Vec`. -/
theorem norm_toMixedDirichlet_and_contactStrainL (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d))) (u : ContactDisplacementSpace hd hΩ S₁) :
    ‖(u : MixedDirichletH1Vec hd hΩ S₁)‖ = ‖u‖ ∧
      contactStrainL hd hΩ S₁ u = sobolevSymmStrainL (u : SobolevH1Vec Ω) := by
  exact ⟨rfl, rfl⟩

/-- Pointwise symmetrized strain matrix `ε(u)(x) ∈ 𝕊^d` for `u ∈ 𝒱`. -/
def pointwiseStrain (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (u : ContactDisplacementSpace hd hΩ S₁) (x : EuclideanSpace ℝ (Fin d)) : SymmMatrix d :=
  ⟨WithLp.toLp 2 (fun i : Fin d ↦ WithLp.toLp 2 (fun j : Fin d ↦
    (1 / 2 : ℝ) * ((contactStrainL hd hΩ S₁ u i j : EuclideanSpace ℝ (Fin d) → ℝ) x +
      (contactStrainL hd hΩ S₁ u j i : EuclideanSpace ℝ (Fin d) → ℝ) x))),
    fun i j ↦ by simp [add_comm]⟩

/-- Almost everywhere on `Ω`, `pointwiseStrain u x` agrees entrywise with `contactStrainL u`. -/
theorem pointwiseStrain_ae_eq (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (u : ContactDisplacementSpace hd hΩ S₁) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∀ i j : Fin d,
        ((pointwiseStrain hd hΩ S₁ u x).1 i) j =
          (contactStrainL hd hΩ S₁ u i j : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  rw [ae_all_iff]; intro i
  rw [ae_all_iff]; intro j
  have hsym : contactStrainL hd hΩ S₁ u j i = contactStrainL hd hΩ S₁ u i j :=
    sobolevSymmStrainL_symm (u : SobolevH1Vec Ω) j i
  have hae : (contactStrainL hd hΩ S₁ u j i : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      (contactStrainL hd hΩ S₁ u i j : EuclideanSpace ℝ (Fin d) → ℝ) :=
    Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : _ → ℝ)) hsym)
  filter_upwards [hae] with x hx
  simp only [pointwiseStrain, hx]
  ring

/-- `pointwiseStrain` is `ℝ`-linear in `u` a.e. on `Ω`. -/
theorem pointwiseStrain_add_ae (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (u v : ContactDisplacementSpace hd hΩ S₁) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      pointwiseStrain hd hΩ S₁ (u + v) x =
        pointwiseStrain hd hΩ S₁ u x + pointwiseStrain hd hΩ S₁ v x := by
  have hall : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∀ i j : Fin d, ((contactStrainL hd hΩ S₁ (u + v) i j : _ → ℝ) x) =
        ((contactStrainL hd hΩ S₁ u i j : _ → ℝ) x) +
          ((contactStrainL hd hΩ S₁ v i j : _ → ℝ) x) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ by
      rw [map_add, PiLp.add_apply, PiLp.add_apply]
      exact Lp.coeFn_add _ _
  filter_upwards [hall] with x hx
  ext i j
  simp only [pointwiseStrain, Submodule.coe_add, PiLp.add_apply, hx i j, hx j i]
  ring

/-- `pointwiseStrain` commutes with scalar multiplication a.e. on `Ω`. -/
theorem pointwiseStrain_smul_ae (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    (u : ContactDisplacementSpace hd hΩ S₁) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      pointwiseStrain hd hΩ S₁ (c • u) x = c • pointwiseStrain hd hΩ S₁ u x := by
  have hall : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∀ i j : Fin d, ((contactStrainL hd hΩ S₁ (c • u) i j : _ → ℝ) x) =
        c * ((contactStrainL hd hΩ S₁ u i j : _ → ℝ) x) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ by
      rw [map_smul, PiLp.smul_apply, PiLp.smul_apply]
      filter_upwards [Lp.coeFn_smul c (contactStrainL hd hΩ S₁ u i j)] with x hx
      simpa [smul_eq_mul] using hx
  filter_upwards [hall] with x hx
  ext i j
  simp only [pointwiseStrain, SetLike.val_smul, PiLp.smul_apply, smul_eq_mul, hx i j, hx j i]
  ring

/-- Volume `L²` norm identity `∫ x in Ω, ‖pointwiseStrain u x‖² = ‖contactStrainL u‖²`. -/
theorem integral_norm_sq_pointwiseStrain (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (u : ContactDisplacementSpace hd hΩ S₁) :
    ∫ x, ‖pointwiseStrain hd hΩ S₁ u x‖ ^ 2
        ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      ‖contactStrainL hd hΩ S₁ u‖ ^ 2 := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hae : (fun x ↦ ‖pointwiseStrain hd hΩ S₁ u x‖ ^ 2) =ᵐ[μ]
      fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
        ((contactStrainL hd hΩ S₁ u i j : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 := by
    filter_upwards [pointwiseStrain_ae_eq hd hΩ S₁ u] with x hx
    rw [norm_symmMatrix_sq]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hx i j]
  have hint_ij : ∀ i j : Fin d,
      Integrable (fun x ↦ ((contactStrainL hd hΩ S₁ u i j : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2)
        μ := fun i j ↦
    (Lp.memLp (contactStrainL hd hΩ S₁ u i j)).integrable_sq
  have hint_i : ∀ i : Fin d,
      Integrable (fun x ↦ ∑ j : Fin d,
        ((contactStrainL hd hΩ S₁ u i j : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2) μ := fun i ↦
    integrable_finset_sum_real Finset.univ _ fun j _ ↦ hint_ij i j
  have hnorm_sq : ‖contactStrainL hd hΩ S₁ u‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, ‖contactStrainL hd hΩ S₁ u i j‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦
      PiLp.norm_sq_eq_of_L2
        (fun _ : Fin d ↦
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
        (contactStrainL hd hΩ S₁ u i)
  rw [integral_congr_ae hae, integral_finset_sum_real Finset.univ _ fun i _ ↦ hint_i i, hnorm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finset_sum_real Finset.univ _ fun j _ ↦ hint_ij i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : ⟪contactStrainL hd hΩ S₁ u i j, contactStrainL hd hΩ S₁ u i j⟫_ℝ =
      ‖contactStrainL hd hΩ S₁ u i j‖ ^ 2 := real_inner_self_eq_norm_sq _
  rw [← hij, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial]; ring

/-- Nonlinear elastic strain-energy pairing `(𝔸 ε(u), ε(v))_ℋ` (`\label{ee.6.16}`). -/
def elasticForm (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d)
    (u v : ContactDisplacementSpace hd hΩ S₁) : ℝ :=
  ∫ x, ⟪𝔸 x (pointwiseStrain hd hΩ S₁ u x), pointwiseStrain hd hΩ S₁ v x⟫_ℝ
    ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- Definitional formula for `elasticForm`. -/
theorem elasticForm_def (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d)
    (u v : ContactDisplacementSpace hd hΩ S₁) :
    elasticForm hd hΩ S₁ 𝔸 u v =
      ∫ x, ⟪𝔸 x (pointwiseStrain hd hΩ S₁ u x), pointwiseStrain hd hΩ S₁ v x⟫_ℝ
        ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  rfl

/-- Contact boundary superpotential functional `J : ℝ → L²(Σ₃; ℝ^d) → ℝ` (`\label{ee.6.0.19}`):
`J(t, w) = ∫_{Σ₃} (j_ν(t, x, w_ν(x)) + j_τ(t, x, w_τ(x))) dσ`. -/
def contactPotentialJ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (S₃ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (j_ν : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (j_τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ)
    (w : Lp (EuclideanSpace ℝ (Fin d)) 2
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃)) : ℝ :=
  integralFunctional
    ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃)
    (fun x v ↦ j_ν t x (normalComp (ν x) v) + j_τ t x (tangentialComp (ν x) v)) w

/-- Definitional formula for `contactPotentialJ`. -/
theorem contactPotentialJ_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (S₃ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (j_ν : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (j_τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ)
    (w : Lp (EuclideanSpace ℝ (Fin d)) 2
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃)) :
    contactPotentialJ Ω S₃ ν j_ν j_τ t w =
      ∫ x, (j_ν t x (normalComp (ν x) (w x)) + j_τ t x (tangentialComp (ν x) (w x)))
        ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃) := by
  simp [contactPotentialJ, integralFunctional_def]

/-- Combined volume body-force and surface-traction load functional `g(t, f₂) ∈ 𝒱^*`
(`\label{ee.6.20}`): `⟨g(t, f₂), v⟩ = (f₀(t), v)_{L²(Ω; ℝ^d)} + (f₂, γ_{Σ₂} v)_{L²(Σ₂; ℝ^d)}`. -/
def contactLoadOp (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ S₂ : Set (EuclideanSpace ℝ (Fin d)))
    (f₀ : ℝ → VolumeL2Vec Ω) (t : ℝ) (f₂ : BoundaryL2Vec Ω S₂) :
    StrongDual ℝ (ContactDisplacementSpace hd hΩ S₁) :=
  ((innerSL ℝ (f₀ t)).comp (contactValueL hd hΩ S₁)) +
    ((innerSL ℝ f₂).comp (tractionTraceL hd hΩ S₁ S₂))

/-- Evaluation formula for `contactLoadOp`. -/
@[simp] theorem contactLoadOp_apply (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ S₂ : Set (EuclideanSpace ℝ (Fin d)))
    (f₀ : ℝ → VolumeL2Vec Ω) (t : ℝ) (f₂ : BoundaryL2Vec Ω S₂)
    (v : ContactDisplacementSpace hd hΩ S₁) :
    contactLoadOp hd hΩ S₁ S₂ f₀ t f₂ v =
      ⟪f₀ t, contactValueL hd hΩ S₁ v⟫_ℝ + ⟪f₂, tractionTraceL hd hΩ S₁ S₂ v⟫_ℝ := by
  simp [contactLoadOp]

end ElasticAndContactForms

/-! ### 3. Problem 5.1, Problem 5.2, Problem 5.3, and Green's Formula Equivalence -/

section ContactProblems

variable {d m : ℕ} {g : ImpulseGrid m}

/-- **Problem 5.1 (`\label{p2}`, lines 678–690)**: classical strong contact problem for a stress
field `σ`, surface traction density `f₂`, and displacement field `u`, governed by the elastic
constitutive law `\label{e6b.1}`, equilibrium `\label{e6n.2}`, clamping on `Σ₁` `\label{e6.3}`,
traction continuity on `Σ₂` `\label{e6.4}`, impulsive fractional Caputo traction law
`\label{e6.8}`–`\label{e6.09}`, and normal/tangential Clarke subdifferential contact-friction
conditions on `Σ₃` `\label{e6.7}`–`\label{e6.5}`, connected to weak test displacements via
Green's divergence-traction identity `\label{ee531}`. -/
def IsStrongContactSolution (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (κ : ℝ) (f₂₀ : BoundaryL2Vec Ω S₂)
    (Θ : Fin m → BoundaryL2Vec Ω S₂ → BoundaryL2Vec Ω S₂)
    (F_op : ℝ → BoundaryL2Vec Ω S₂ → ContactDisplacementSpace hd hΩ S₁ → BoundaryL2Vec Ω S₂)
    (𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d)
    (f₀ : ℝ → VolumeL2Vec Ω)
    (j_ν : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (j_τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → SymmMatrix d)
    (σ_bdry : ℝ → BoundaryL2Vec Ω (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f₂ : ImpulsiveCont g (BoundaryL2Vec Ω S₂))
    (u : ImpulsiveCont g (ContactDisplacementSpace hd hΩ S₁)) : Prop :=
  let μ₃ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃
  let f₂_cont : ℝ → BoundaryL2Vec Ω S₂ :=
    fun t ↦ f₂ t - ∑ i ∈ Finset.univ.filter (fun j : Fin m ↦ g.node j < t), f₂.jump i
  -- Fractional impulsive Caputo ODE for surface traction `f₂` (`\label{e6.8}`–`\label{e6.09}`)
  (∀ t ∈ Ioo 0 g.T, (∀ j : Fin m, t ≠ g.node j) →
    HasDerivAt (riemannLiouvilleIntegral (1 - κ) 0 (fun s ↦ f₂_cont s - f₂_cont 0))
      (F_op t (f₂ t) (u t)) t) ∧
  (∀ j : Fin m, f₂.jump j = Θ j (f₂ (g.node j))) ∧
  f₂ 0 = f₂₀ ∧
  ∀ t ∈ Icc 0 g.T,
    -- Elastic constitutive law `σ(t) = 𝔸 ε(u(t))` (`\label{e6b.1}`)
    (∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      σ t x = 𝔸 x (pointwiseStrain hd hΩ S₁ (u t) x)) ∧
    -- Green's formula + equilibrium `Div σ(t) + f₀(t) = 0` (`\label{e6n.2}`, `\label{ee531}`)
    (∀ v : ContactDisplacementSpace hd hΩ S₁,
      (∫ x, ⟪σ t x, pointwiseStrain hd hΩ S₁ v x⟫_ℝ
          ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) -
        ⟪f₀ t, contactValueL hd hΩ S₁ v⟫_ℝ =
      ⟪f₂ t, tractionTraceL hd hΩ S₁ S₂ v⟫_ℝ +
        ∫ x, ⟪(boundaryL2VecEquivLp Ω (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) (σ_bdry t) :
            EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x,
          (contactTraceLpL hd hΩ S₁ S₃ v :
            EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x⟫_ℝ ∂μ₃) ∧
    -- Contact and friction Clarke subdifferential inclusions (`\label{e6.7}`, `\label{e6.5}`)
    (∀ᵐ x ∂μ₃,
      let s_x := (boundaryL2VecEquivLp Ω (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (σ_bdry t) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x
      let u_x := (contactTraceLpL hd hΩ S₁ S₃ (u t) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x
      (-normalComp (ν x) s_x) • ContinuousLinearMap.id ℝ ℝ ∈
          clarkeSubdiff (j_ν t x) (normalComp (ν x) u_x) ∧
        innerSL ℝ (-tangentialComp (ν x) s_x) ∈
          clarkeSubdiff (j_τ t x) (tangentialComp (ν x) u_x))

/-- **Problem 5.2 (`\label{p3}`, lines 771–781)**: variational-hemivariational contact problem
obtained from Problem 5.1 via Green's formula. -/
def IsVariationalContactSolution (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (κ : ℝ) (f₂₀ : BoundaryL2Vec Ω S₂)
    (Θ : Fin m → BoundaryL2Vec Ω S₂ → BoundaryL2Vec Ω S₂)
    (F_op : ℝ → BoundaryL2Vec Ω S₂ → ContactDisplacementSpace hd hΩ S₁ → BoundaryL2Vec Ω S₂)
    (𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d)
    (f₀ : ℝ → VolumeL2Vec Ω)
    (j_ν : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (j_τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f₂ : ImpulsiveCont g (BoundaryL2Vec Ω S₂))
    (u : ImpulsiveCont g (ContactDisplacementSpace hd hΩ S₁)) : Prop :=
  let μ₃ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃
  let f₂_cont : ℝ → BoundaryL2Vec Ω S₂ :=
    fun t ↦ f₂ t - ∑ i ∈ Finset.univ.filter (fun j : Fin m ↦ g.node j < t), f₂.jump i
  (∀ t ∈ Ioo 0 g.T, (∀ j : Fin m, t ≠ g.node j) →
    HasDerivAt (riemannLiouvilleIntegral (1 - κ) 0 (fun s ↦ f₂_cont s - f₂_cont 0))
      (F_op t (f₂ t) (u t)) t) ∧
  (∀ j : Fin m, f₂.jump j = Θ j (f₂ (g.node j))) ∧
  f₂ 0 = f₂₀ ∧
  ∀ t ∈ Icc 0 g.T, ∀ v : ContactDisplacementSpace hd hΩ S₁,
    ⟪f₂ t, tractionTraceL hd hΩ S₁ S₂ v⟫_ℝ + ⟪f₀ t, contactValueL hd hΩ S₁ v⟫_ℝ ≤
      elasticForm hd hΩ S₁ 𝔸 (u t) v +
        ∫ x, (clarkeDirDeriv (j_ν t x)
            (normalComp (ν x) ((contactTraceLpL hd hΩ S₁ S₃ (u t) :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x))
            (normalComp (ν x) ((contactTraceLpL hd hΩ S₁ S₃ v :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)) +
          clarkeDirDeriv (j_τ t x)
            (tangentialComp (ν x) ((contactTraceLpL hd hΩ S₁ S₃ (u t) :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x))
            (tangentialComp (ν x) ((contactTraceLpL hd hΩ S₁ S₃ v :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x))) ∂μ₃

private lemma spatial_strong_to_variational (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))}
    (hS₃ : S₃ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_unit : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      ‖ν x‖ = 1)
    {𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d}
    {f₀_t : VolumeL2Vec Ω} {f₂_t : BoundaryL2Vec Ω S₂}
    {j_νt : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {j_τt : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {σ_t : EuclideanSpace ℝ (Fin d) → SymmMatrix d}
    {σ_bdry_t : BoundaryL2Vec Ω (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u_t : ContactDisplacementSpace hd hΩ S₁}
    (hconst : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      σ_t x = 𝔸 x (pointwiseStrain hd hΩ S₁ u_t x))
    (hgreen : ∀ v : ContactDisplacementSpace hd hΩ S₁,
      (∫ x, ⟪σ_t x, pointwiseStrain hd hΩ S₁ v x⟫_ℝ
          ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) -
        ⟪f₀_t, contactValueL hd hΩ S₁ v⟫_ℝ =
      ⟪f₂_t, tractionTraceL hd hΩ S₁ S₂ v⟫_ℝ +
        ∫ x, ⟪(boundaryL2VecEquivLp Ω (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) σ_bdry_t :
            EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x,
          (contactTraceLpL hd hΩ S₁ S₃ v :
            EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x⟫_ℝ
          ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hsub : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      let s_x := (boundaryL2VecEquivLp Ω (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
        σ_bdry_t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x
      let u_x := (contactTraceLpL hd hΩ S₁ S₃ u_t :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x
      (-normalComp (ν x) s_x) • ContinuousLinearMap.id ℝ ℝ ∈
          clarkeSubdiff (j_νt x) (normalComp (ν x) u_x) ∧
        innerSL ℝ (-tangentialComp (ν x) s_x) ∈
          clarkeSubdiff (j_τt x) (tangentialComp (ν x) u_x))
    (v : ContactDisplacementSpace hd hΩ S₁)
    (hint_dir : Integrable (fun x ↦
      clarkeDirDeriv (j_νt x)
        (normalComp (ν x) ((contactTraceLpL hd hΩ S₁ S₃ u_t :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x))
        (normalComp (ν x) ((contactTraceLpL hd hΩ S₁ S₃ v :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)) +
      clarkeDirDeriv (j_τt x)
        (tangentialComp (ν x) ((contactTraceLpL hd hΩ S₁ S₃ u_t :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x))
        (tangentialComp (ν x) ((contactTraceLpL hd hΩ S₁ S₃ v :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)))
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃)) :
    ⟪f₂_t, tractionTraceL hd hΩ S₁ S₂ v⟫_ℝ + ⟪f₀_t, contactValueL hd hΩ S₁ v⟫_ℝ ≤
      elasticForm hd hΩ S₁ 𝔸 u_t v +
        ∫ x, (clarkeDirDeriv (j_νt x)
            (normalComp (ν x) ((contactTraceLpL hd hΩ S₁ S₃ u_t :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x))
            (normalComp (ν x) ((contactTraceLpL hd hΩ S₁ S₃ v :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)) +
          clarkeDirDeriv (j_τt x)
            (tangentialComp (ν x) ((contactTraceLpL hd hΩ S₁ S₃ u_t :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x))
            (tangentialComp (ν x) ((contactTraceLpL hd hΩ S₁ S₃ v :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)))
          ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let μ₃ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃
  let bdryVal : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    (boundaryL2VecEquivLp Ω (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) σ_bdry_t :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  let traceVal : ContactDisplacementSpace hd hΩ S₁ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun w ↦
    (contactTraceLpL hd hΩ S₁ S₃ w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  have hel : (∫ x, ⟪σ_t x, pointwiseStrain hd hΩ S₁ v x⟫_ℝ ∂μ) =
      elasticForm hd hΩ S₁ 𝔸 u_t v := by
    refine integral_congr_ae ?_
    filter_upwards [hconst] with x hx
    rw [hx]
  have htrac_int : Integrable (fun x ↦ ⟪bdryVal x, traceVal v x⟫_ℝ) μ₃ := by
    have hb_mem : MemLp bdryVal 2
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict
          (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
      Lp.memLp (boundaryL2VecEquivLp Ω (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) σ_bdry_t)
    have hres : ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))).restrict S₃ = μ₃ :=
      Measure.restrict_restrict_of_subset hS₃
    have hb_mem₃ : MemLp bdryVal 2 μ₃ := hres ▸ hb_mem.restrict S₃
    exact hb_mem₃.integrable_inner (Lp.memLp (contactTraceLpL hd hΩ S₁ S₃ v))
  have hpt_bd : ∀ᵐ x ∂μ₃,
      -⟪bdryVal x, traceVal v x⟫_ℝ ≤
      clarkeDirDeriv (j_νt x)
        (normalComp (ν x) (traceVal u_t x))
        (normalComp (ν x) (traceVal v x)) +
      clarkeDirDeriv (j_τt x)
        (tangentialComp (ν x) (traceVal u_t x))
        (tangentialComp (ν x) (traceVal v x)) := by
    filter_upwards [hν_unit, hsub] with x hνx ⟨hsub_ν, hsub_τ⟩
    have hsplit_inner : ⟪bdryVal x, traceVal v x⟫_ℝ =
        normalComp (ν x) (bdryVal x) * normalComp (ν x) (traceVal v x) +
          ⟪tangentialComp (ν x) (bdryVal x), tangentialComp (ν x) (traceVal v x)⟫_ℝ := by
      have hν_sq : ⟪ν x, ν x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hνx, one_pow]
      simp only [normalComp_def, tangentialComp_def, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm (ν x), hν_sq]
      ring
    have h1 : (-normalComp (ν x) (bdryVal x)) * normalComp (ν x) (traceVal v x) ≤
        clarkeDirDeriv (j_νt x)
          (normalComp (ν x) (traceVal u_t x))
          (normalComp (ν x) (traceVal v x)) := by
      simpa using hsub_ν (normalComp (ν x) (traceVal v x))
    have h2 : ⟪-tangentialComp (ν x) (bdryVal x), tangentialComp (ν x) (traceVal v x)⟫_ℝ ≤
        clarkeDirDeriv (j_τt x)
          (tangentialComp (ν x) (traceVal u_t x))
          (tangentialComp (ν x) (traceVal v x)) := by
      simpa using hsub_τ (tangentialComp (ν x) (traceVal v x))
    rw [inner_neg_left] at h2
    have h3 : -⟪bdryVal x, traceVal v x⟫_ℝ =
        (-normalComp (ν x) (bdryVal x)) * normalComp (ν x) (traceVal v x) +
          -⟪tangentialComp (ν x) (bdryVal x), tangentialComp (ν x) (traceVal v x)⟫_ℝ := by
      rw [hsplit_inner]; ring
    rw [h3]
    exact add_le_add h1 h2
  have hint_le : -(∫ x, ⟪bdryVal x, traceVal v x⟫_ℝ ∂μ₃) ≤
      ∫ x, (clarkeDirDeriv (j_νt x)
          (normalComp (ν x) (traceVal u_t x))
          (normalComp (ν x) (traceVal v x)) +
        clarkeDirDeriv (j_τt x)
          (tangentialComp (ν x) (traceVal u_t x))
          (tangentialComp (ν x) (traceVal v x))) ∂μ₃ := by
    rw [← integral_neg]
    exact integral_mono_ae htrac_int.neg hint_dir hpt_bd
  have hg0 : elasticForm hd hΩ S₁ 𝔸 u_t v - ⟪f₀_t, contactValueL hd hΩ S₁ v⟫_ℝ =
      ⟪f₂_t, tractionTraceL hd hΩ S₁ S₂ v⟫_ℝ + ∫ x, ⟪bdryVal x, traceVal v x⟫_ℝ ∂μ₃ := by
    rw [← hel]
    exact hgreen v
  have h1 : ⟪f₂_t, tractionTraceL hd hΩ S₁ S₂ v⟫_ℝ + ⟪f₀_t, contactValueL hd hΩ S₁ v⟫_ℝ =
      elasticForm hd hΩ S₁ 𝔸 u_t v + -∫ x, ⟪bdryVal x, traceVal v x⟫_ℝ ∂μ₃ := by
    linarith [hg0]
  rw [h1]
  exact add_le_add le_rfl hint_le

/-- **Green's formula derivation (`Problem 5.1 → Problem 5.2`, lines 770–782)**: every classical
solution `(σ, σ_bdry, f₂, u)` of Problem 5.1 (`\label{p2}`) satisfies the variational
hemivariational inequality of Problem 5.2 (`\label{p3}`). -/
theorem strongContactSolution_to_variational (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))}
    (hS₃ : S₃ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_unit : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      ‖ν x‖ = 1)
    {κ : ℝ} {f₂₀ : BoundaryL2Vec Ω S₂}
    {Θ : Fin m → BoundaryL2Vec Ω S₂ → BoundaryL2Vec Ω S₂}
    {F_op : ℝ → BoundaryL2Vec Ω S₂ → ContactDisplacementSpace hd hΩ S₁ → BoundaryL2Vec Ω S₂}
    {𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d}
    {f₀ : ℝ → VolumeL2Vec Ω}
    {j_ν : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {j_τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → SymmMatrix d}
    {σ_bdry : ℝ → BoundaryL2Vec Ω (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {f₂ : ImpulsiveCont g (BoundaryL2Vec Ω S₂)}
    {u : ImpulsiveCont g (ContactDisplacementSpace hd hΩ S₁)}
    (hint_dir : ∀ t ∈ Icc 0 g.T, ∀ v : ContactDisplacementSpace hd hΩ S₁,
      Integrable (fun x ↦
        clarkeDirDeriv (j_ν t x)
          (normalComp (ν x) ((contactTraceLpL hd hΩ S₁ S₃ (u t) :
            EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x))
          (normalComp (ν x) ((contactTraceLpL hd hΩ S₁ S₃ v :
            EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)) +
        clarkeDirDeriv (j_τ t x)
          (tangentialComp (ν x) ((contactTraceLpL hd hΩ S₁ S₃ (u t) :
            EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x))
          (tangentialComp (ν x) ((contactTraceLpL hd hΩ S₁ S₃ v :
            EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)))
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hsol : IsStrongContactSolution hd hΩ S₁ S₂ S₃ ν κ f₂₀ Θ F_op 𝔸 f₀ j_ν j_τ
      σ σ_bdry f₂ u) :
    IsVariationalContactSolution hd hΩ S₁ S₂ S₃ ν κ f₂₀ Θ F_op 𝔸 f₀ j_ν j_τ f₂ u := by
  obtain ⟨hode, hjump, hinit, hspatial⟩ := hsol
  refine ⟨hode, hjump, hinit, fun t ht v ↦ ?_⟩
  obtain ⟨hconst, hgreen, hsub⟩ := hspatial t ht
  exact spatial_strong_to_variational hd hΩ hS₃ hν_unit hconst hgreen hsub v (hint_dir t ht v)

/-- **Problem 5.3 (`\label{p4}`, lines 798–809)**: abstract operator formulation of the contact
problem as an instance of Problem 2.1 (`\label{p1}`) with `Z₁ = L²(Σ₂; ℝ^d)`, `Z₂ = 𝒱`, and
`Y = L²(Σ₃; ℝ^d)`. -/
def IsAbstractContactSolution (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (κ : ℝ) (f₂₀ : BoundaryL2Vec Ω S₂)
    (Θ : Fin m → BoundaryL2Vec Ω S₂ → BoundaryL2Vec Ω S₂)
    (F_op : ℝ → BoundaryL2Vec Ω S₂ → ContactDisplacementSpace hd hΩ S₁ → BoundaryL2Vec Ω S₂)
    (A_op : ℝ → ContactDisplacementSpace hd hΩ S₁ →
      StrongDual ℝ (ContactDisplacementSpace hd hΩ S₁))
    (j_ν : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (j_τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f₀ : ℝ → VolumeL2Vec Ω)
    (f₂ : ImpulsiveCont g (BoundaryL2Vec Ω S₂))
    (u : ImpulsiveCont g (ContactDisplacementSpace hd hΩ S₁)) : Prop :=
  IsFIDHVIDiffSolution κ f₂₀ Θ F_op A_op (contactTraceLpL hd hΩ S₁ S₃)
    (contactPotentialJ Ω S₃ ν j_ν j_τ) (contactLoadOp hd hΩ S₁ S₂ f₀) f₂ u

/-- Unfolding lemma for `IsAbstractContactSolution`. -/
@[simp] theorem isAbstractContactSolution_iff (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {κ : ℝ} {f₂₀ : BoundaryL2Vec Ω S₂}
    {Θ : Fin m → BoundaryL2Vec Ω S₂ → BoundaryL2Vec Ω S₂}
    {F_op : ℝ → BoundaryL2Vec Ω S₂ → ContactDisplacementSpace hd hΩ S₁ → BoundaryL2Vec Ω S₂}
    {A_op : ℝ → ContactDisplacementSpace hd hΩ S₁ →
      StrongDual ℝ (ContactDisplacementSpace hd hΩ S₁)}
    {j_ν : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {j_τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f₀ : ℝ → VolumeL2Vec Ω}
    {f₂ : ImpulsiveCont g (BoundaryL2Vec Ω S₂)}
    {u : ImpulsiveCont g (ContactDisplacementSpace hd hΩ S₁)} :
    IsAbstractContactSolution hd hΩ S₁ S₂ S₃ ν κ f₂₀ Θ F_op A_op j_ν j_τ f₀ f₂ u ↔
      IsFIDHVIDiffSolution κ f₂₀ Θ F_op A_op (contactTraceLpL hd hΩ S₁ S₃)
        (contactPotentialJ Ω S₃ ν j_ν j_τ) (contactLoadOp hd hΩ S₁ S₂ f₀) f₂ u :=
  Iff.rfl

private lemma clarkeDirDeriv_contactPotentialJ_eq (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (S₃ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (j_ν : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (j_τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {c_bar0 c_bar1 α_ν1 α_ν2 : ℝ}
    (hμ₃_fin : IsFiniteMeasure
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hν_unit : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      ‖ν x‖ = 1)
    (hc0 : 0 ≤ c_bar0) (hc1 : 0 ≤ c_bar1) {t : ℝ}
    (hjν_meas : ∀ r : ℝ,
      AEStronglyMeasurable (fun x ↦ j_ν t x r)
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hjν_loc : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      LocallyLipschitzOn Set.univ (j_ν t x))
    (hjν_gr : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      ∀ r : ℝ, ∀ ξ ∈ clarkeSubdiff (j_ν t x) r, ‖ξ‖ ≤ c_bar0 * (1 + |r|))
    (hjν0 : Integrable (fun x ↦ j_ν t x 0)
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hjν_rm : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      ∀ r₁ r₂ : ℝ,
        clarkeDirDeriv (j_ν t x) r₁ (r₂ - r₁) + clarkeDirDeriv (j_ν t x) r₂ (r₁ - r₂) ≤
          α_ν1 * |r₁ - r₂| ^ 2)
    (hjτ_meas : ∀ z : EuclideanSpace ℝ (Fin d),
      AEStronglyMeasurable (fun x ↦ j_τ t x z)
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hjτ_loc : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      LocallyLipschitzOn Set.univ (j_τ t x))
    (hjτ_gr : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      ∀ z : EuclideanSpace ℝ (Fin d), ∀ ξ ∈ clarkeSubdiff (j_τ t x) z, ‖ξ‖ ≤ c_bar1 * (1 + ‖z‖))
    (hjτ0 : Integrable (fun x ↦ j_τ t x 0)
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hjτ_rm : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      ∀ z₁ z₂ : EuclideanSpace ℝ (Fin d),
        clarkeDirDeriv (j_τ t x) z₁ (z₂ - z₁) + clarkeDirDeriv (j_τ t x) z₂ (z₁ - z₂) ≤
          α_ν2 * ‖z₁ - z₂‖ ^ 2)
    (w z : Lp (EuclideanSpace ℝ (Fin d)) 2
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃)) :
    clarkeDirDeriv (contactPotentialJ Ω S₃ ν j_ν j_τ t) w z =
      ∫ x, (clarkeDirDeriv (j_ν t x) (normalComp (ν x) (w x)) (normalComp (ν x) (z x)) +
        clarkeDirDeriv (j_τ t x) (tangentialComp (ν x) (w x)) (tangentialComp (ν x) (z x)))
        ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃) := by
  let μ₃ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃
  have : IsFiniteMeasure μ₃ := hμ₃_fin
  let j_split : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x v ↦ j_ν t x (normalComp (ν x) v) + j_τ t x (tangentialComp (ν x) v)
  have hsplit_meas : ∀ v : EuclideanSpace ℝ (Fin d),
      AEStronglyMeasurable (fun x ↦ j_split x v) μ₃ := fun v ↦
    aestronglyMeasurable_splitContactIntegrand hν_meas hjν_meas
      (hjν_loc.mono fun _ hx ↦ continuousOn_univ.mp hx.continuousOn)
      hjτ_meas
      (hjτ_loc.mono fun _ hx ↦ continuousOn_univ.mp hx.continuousOn) v
  have hsplit_loc : ∀ᵐ x ∂μ₃, LocallyLipschitzOn Set.univ (j_split x) := by
    filter_upwards [hjν_loc, hjτ_loc] with x hxν hxτ
    exact locallyLipschitzOn_splitContactIntegrand hxν hxτ
  have hsplit_gr : ∀ᵐ x ∂μ₃, ∀ v : EuclideanSpace ℝ (Fin d),
      ∀ ζ ∈ clarkeSubdiff (j_split x) v, ‖ζ‖ ≤ (c_bar0 + c_bar1) * (1 + ‖v‖) := by
    filter_upwards [hν_unit, hjν_loc, hjν_gr, hjτ_loc, hjτ_gr]
      with x hνx hxν_l hxν_g hxτ_l hxτ_g v ζ hζ
    exact norm_le_of_mem_clarkeSubdiff_splitContactIntegrand hνx hxν_l hc0 hxν_g hxτ_l hc1
      hxτ_g hζ
  have hsplit0 : Integrable (fun x ↦ j_split x 0) μ₃ := by
    have h0 : (fun x ↦ j_split x 0) = fun x ↦ j_ν t x 0 + j_τ t x 0 := by
      ext x; simp [j_split, normalComp_def, tangentialComp_def]
    rw [h0]
    exact hjν0.add hjτ0
  have hsplit_rm : ∀ᵐ x ∂μ₃, ∀ s₁ s₂ : EuclideanSpace ℝ (Fin d),
      clarkeDirDeriv (j_split x) s₁ (s₂ - s₁) + clarkeDirDeriv (j_split x) s₂ (s₁ - s₂) ≤
        max α_ν1 α_ν2 * ‖s₁ - s₂‖ ^ 2 := by
    filter_upwards [hν_unit, hjν_loc, hjτ_loc, hjν_rm, hjτ_rm]
      with x hνx hxν_l hxτ_l hxν_r hxτ_r s₁ s₂
    exact relaxedMonotone_splitContactIntegrand hνx hxν_l hxτ_l hxν_r hxτ_r s₁ s₂
  have heq1 := clarkeDirDeriv_integralFunctional_eq_of_relaxedMonotone (μ := μ₃)
    hsplit_meas hsplit_loc (add_nonneg hc0 hc1) hsplit_gr hsplit0 hsplit_rm w z
  have hae_dir : (fun x ↦ clarkeDirDeriv (j_split x) (w x) (z x)) =ᵐ[μ₃]
      fun x ↦ clarkeDirDeriv (j_ν t x) (normalComp (ν x) (w x)) (normalComp (ν x) (z x)) +
        clarkeDirDeriv (j_τ t x) (tangentialComp (ν x) (w x)) (tangentialComp (ν x) (z x)) := by
    filter_upwards [hν_unit, hjν_loc, hjτ_loc, hjν_rm, hjτ_rm]
      with x hνx hxν_l hxτ_l hxν_r hxτ_r
    exact clarkeDirDeriv_splitContactIntegrand_eq_of_relaxedMonotone hνx hxν_l hxτ_l
      hxν_r hxτ_r (w x) (z x)
  exact heq1.trans (integral_congr_ae hae_dir)

/-- **Equivalence between Problem 5.2 (`\label{p3}`) and Problem 5.3 (`\label{p4}`)**
(`\label{j545.e}`, lines 797–827): under a.e. relaxed monotonicity of `j_ν` and `j_τ`, the
integral Clarke directional derivative splits additively into normal and tangential parts,
identifying variational solutions with abstract operator solutions. -/
theorem isVariationalContactSolution_iff_isAbstractContactSolution (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {κ : ℝ} {f₂₀ : BoundaryL2Vec Ω S₂}
    {Θ : Fin m → BoundaryL2Vec Ω S₂ → BoundaryL2Vec Ω S₂}
    {F_op : ℝ → BoundaryL2Vec Ω S₂ → ContactDisplacementSpace hd hΩ S₁ → BoundaryL2Vec Ω S₂}
    {𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d}
    {A_op : ℝ → ContactDisplacementSpace hd hΩ S₁ →
      StrongDual ℝ (ContactDisplacementSpace hd hΩ S₁)}
    {f₀ : ℝ → VolumeL2Vec Ω}
    {j_ν : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {j_τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {c_bar0 c_bar1 α_ν1 α_ν2 : ℝ}
    (hA_eq : ∀ t ∈ Icc 0 g.T, ∀ u v : ContactDisplacementSpace hd hΩ S₁,
      A_op t u v = elasticForm hd hΩ S₁ 𝔸 u v)
    (hμ₃_fin : IsFiniteMeasure
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hν_unit : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      ‖ν x‖ = 1)
    (hc0 : 0 ≤ c_bar0) (hc1 : 0 ≤ c_bar1)
    (hjν_meas : ∀ t ∈ Icc 0 g.T, ∀ r : ℝ,
      AEStronglyMeasurable (fun x ↦ j_ν t x r)
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hjν_loc : ∀ t ∈ Icc 0 g.T,
      ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
        LocallyLipschitzOn Set.univ (j_ν t x))
    (hjν_gr : ∀ t ∈ Icc 0 g.T,
      ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
        ∀ r : ℝ, ∀ ξ ∈ clarkeSubdiff (j_ν t x) r, ‖ξ‖ ≤ c_bar0 * (1 + |r|))
    (hjν0 : ∀ t ∈ Icc 0 g.T,
      Integrable (fun x ↦ j_ν t x 0)
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hjν_rm : ∀ t ∈ Icc 0 g.T,
      ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
        ∀ r₁ r₂ : ℝ,
          clarkeDirDeriv (j_ν t x) r₁ (r₂ - r₁) + clarkeDirDeriv (j_ν t x) r₂ (r₁ - r₂) ≤
            α_ν1 * |r₁ - r₂| ^ 2)
    (hjτ_meas : ∀ t ∈ Icc 0 g.T, ∀ z : EuclideanSpace ℝ (Fin d),
      AEStronglyMeasurable (fun x ↦ j_τ t x z)
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hjτ_loc : ∀ t ∈ Icc 0 g.T,
      ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
        LocallyLipschitzOn Set.univ (j_τ t x))
    (hjτ_gr : ∀ t ∈ Icc 0 g.T,
      ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
        ∀ z : EuclideanSpace ℝ (Fin d), ∀ ξ ∈ clarkeSubdiff (j_τ t x) z, ‖ξ‖ ≤ c_bar1 * (1 + ‖z‖))
    (hjτ0 : ∀ t ∈ Icc 0 g.T,
      Integrable (fun x ↦ j_τ t x 0)
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hjτ_rm : ∀ t ∈ Icc 0 g.T,
      ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
        ∀ z₁ z₂ : EuclideanSpace ℝ (Fin d),
          clarkeDirDeriv (j_τ t x) z₁ (z₂ - z₁) + clarkeDirDeriv (j_τ t x) z₂ (z₁ - z₂) ≤
            α_ν2 * ‖z₁ - z₂‖ ^ 2)
    (f₂ : ImpulsiveCont g (BoundaryL2Vec Ω S₂))
    (u : ImpulsiveCont g (ContactDisplacementSpace hd hΩ S₁)) :
    IsVariationalContactSolution hd hΩ S₁ S₂ S₃ ν κ f₂₀ Θ F_op 𝔸 f₀ j_ν j_τ f₂ u ↔
      IsAbstractContactSolution hd hΩ S₁ S₂ S₃ ν κ f₂₀ Θ F_op A_op j_ν j_τ f₀ f₂ u := by
  have hJ_dir : ∀ t ∈ Icc 0 g.T, ∀ v : ContactDisplacementSpace hd hΩ S₁,
      clarkeDirDeriv (contactPotentialJ Ω S₃ ν j_ν j_τ t)
          (contactTraceLpL hd hΩ S₁ S₃ (u t)) (contactTraceLpL hd hΩ S₁ S₃ v) =
        ∫ x, (clarkeDirDeriv (j_ν t x)
            (normalComp (ν x) ((contactTraceLpL hd hΩ S₁ S₃ (u t) :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x))
            (normalComp (ν x) ((contactTraceLpL hd hΩ S₁ S₃ v :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)) +
          clarkeDirDeriv (j_τ t x)
            (tangentialComp (ν x) ((contactTraceLpL hd hΩ S₁ S₃ (u t) :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x))
            (tangentialComp (ν x) ((contactTraceLpL hd hΩ S₁ S₃ v :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)))
          ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃) :=
    fun t ht v ↦ clarkeDirDeriv_contactPotentialJ_eq Ω S₃ ν j_ν j_τ hμ₃_fin hν_meas hν_unit
      hc0 hc1 (hjν_meas t ht) (hjν_loc t ht) (hjν_gr t ht) (hjν0 t ht) (hjν_rm t ht)
      (hjτ_meas t ht) (hjτ_loc t ht) (hjτ_gr t ht) (hjτ0 t ht) (hjτ_rm t ht)
      (contactTraceLpL hd hΩ S₁ S₃ (u t)) (contactTraceLpL hd hΩ S₁ S₃ v)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h
    refine (isFIDHVIDiffSolution_iff _ _ _ _ _ _ _ _ _ _).mpr ⟨h1, h2, h3, fun t ht v ↦ ?_⟩
    rw [contactLoadOp_apply, hA_eq t ht (u t) v, hJ_dir t ht v, add_comm]
    exact h4 t ht v
  · obtain ⟨h1, h2, h3, h4⟩ := (isFIDHVIDiffSolution_iff _ _ _ _ _ _ _ _ _ _).mp h
    refine ⟨h1, h2, h3, fun t ht v ↦ ?_⟩
    have h4v := h4 t ht v
    rw [contactLoadOp_apply, hA_eq t ht (u t) v, hJ_dir t ht v, add_comm] at h4v
    exact h4v

end ContactProblems

end Papers.arxiv_2011_07789
