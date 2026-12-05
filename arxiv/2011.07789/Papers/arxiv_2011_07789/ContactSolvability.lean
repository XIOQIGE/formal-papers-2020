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

public import Papers.arxiv_2011_07789.ContactProblem
public import Papers.arxiv_2011_07789.Convergence
public import Papers.arxiv_2011_07789.Existence

import PaperLib.Analysis.EllipticBoundarySystems.DomainTraceBound
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Existence, Uniqueness, and Perturbation Stability for the Frictional Contact Problem

Formalization of Subsections 5.1 and 5.2 (`\label{hvinqdl}`, `\label{p5}`,
`\label{hv+q5dl,e4v.cd070a}`, lines 710–891 of `main.tex`) of Weng–Chen–Huang–O'Regan
(`arXiv:2011.07789v1`) under standard Lean axioms:

* Standing & perturbation hypotheses (`\bm{H}(\mathbb{A})`, `\bm{H}(F)`, `\bm{H}(I)`,
  `\bm{H}(j_{\nu})`, `\bm{H}(j_{\tau})`, `\bm{H}(\bm{f})`, `\bm{H}(0)`, `\bm{H}(j^*)`,
  `\bm{H}(0^*)`):
  `Papers.«arxiv-2011.07789».HypElasticity`,
  `Papers.«arxiv-2011.07789».HypContactF`,
  `Papers.«arxiv-2011.07789».HypContactI`,
  `Papers.«arxiv-2011.07789».HypContactJNu`,
  `Papers.«arxiv-2011.07789».HypContactJTau`,
  `Papers.«arxiv-2011.07789».HypContactBodyForce`,
  `Papers.«arxiv-2011.07789».HypContactSmallness`,
  `Papers.«arxiv-2011.07789».HypContactJStar`,
  `Papers.«arxiv-2011.07789».HypContactSmallnessStar`.
* Nonlinear elasticity operator & hypothesis verification (`(HA)`, `(HN)`, `(Hg)`, `(HJ)`, `(HO)`,
  `(HO^*)`):
  `Papers.«arxiv-2011.07789».contactElasticOp`,
  `Papers.«arxiv-2011.07789».contactElasticOp_apply`,
  `Papers.«arxiv-2011.07789».exists_korn_bound_mixedDirichletH1Vec`,
  `Papers.«arxiv-2011.07789».hypA_contactElasticOp`,
  `Papers.«arxiv-2011.07789».hypN_contactTraceLpL`,
  `Papers.«arxiv-2011.07789».isImpulsiveCont_contactLoadOp`,
  `Papers.«arxiv-2011.07789».norm_sub_contactLoadOp_le`,
  `Papers.«arxiv-2011.07789».hypg_contactLoadOp`,
  `Papers.«arxiv-2011.07789».hypJ_contactPotentialJ`,
  `Papers.«arxiv-2011.07789».hypO_of_hypContactSmallness`,
  `Papers.«arxiv-2011.07789».hypOStar_of_hypContactSmallnessStar`.
* Theorem 5.1 (`\label{hvinqdl}`), Problem 5.4 (`\label{p5}`), and Theorem 5.2
  (`\label{hv+q5dl,e4v.cd070a}`):
  `Papers.«arxiv-2011.07789».existsUnique_contact_abstract`,
  `Papers.«arxiv-2011.07789».existsUnique_contact_variational`,
  `Papers.«arxiv-2011.07789».IsPerturbedAbstractContactSolution`,
  `Papers.«arxiv-2011.07789».existsUnique_perturbed_contact_abstract`,
  `Papers.«arxiv-2011.07789».converges_perturbed_contact_abstract`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
  VariationalAnalysis
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2011_07789

/-! ### 1. Standing and Perturbation Hypotheses for Section 5 -/

section ContactHypotheses

variable {d m : ℕ} (g : ImpulseGrid m)

/-- **Hypothesis `\bm{H}(\mathbb{A})` (Section 5, lines 712–720)**: `𝔸 : Ω × 𝕊^d → 𝕊^d` is
measurable in `x` for each symmetric strain `ξ`, satisfies `𝔸(·, 0) ∈ ℋ`, is globally Lipschitz
in strain with constant `L_𝔸 > 0`, and is strongly monotone in strain with modulus `m_𝔸 > 0`. -/
def HypElasticity (Ω : Opens (EuclideanSpace ℝ (Fin d))) (L_𝔸 m_𝔸 : ℝ)
    (𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d) : Prop :=
  0 < L_𝔸 ∧ 0 < m_𝔸 ∧
  (∀ ξ : SymmMatrix d,
    AEStronglyMeasurable (fun x ↦ 𝔸 x ξ) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) ∧
  Integrable (fun x ↦ ‖𝔸 x 0‖ ^ 2) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
  (∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
    ∀ ζ₁ ζ₂ : SymmMatrix d, ‖𝔸 x ζ₁ - 𝔸 x ζ₂‖ ≤ L_𝔸 * ‖ζ₁ - ζ₂‖) ∧
  ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
    ∀ ζ₁ ζ₂ : SymmMatrix d, m_𝔸 * ‖ζ₁ - ζ₂‖ ^ 2 ≤ ⟪𝔸 x ζ₁ - 𝔸 x ζ₂, ζ₁ - ζ₂⟫_ℝ

theorem hypElasticity_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))} {L_𝔸 m_𝔸 : ℝ}
    {𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d} :
    HypElasticity Ω L_𝔸 m_𝔸 𝔸 ↔
      0 < L_𝔸 ∧ 0 < m_𝔸 ∧
      (∀ ξ : SymmMatrix d,
        AEStronglyMeasurable (fun x ↦ 𝔸 x ξ)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) ∧
      Integrable (fun x ↦ ‖𝔸 x 0‖ ^ 2) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        ∀ ζ₁ ζ₂ : SymmMatrix d, ‖𝔸 x ζ₁ - 𝔸 x ζ₂‖ ≤ L_𝔸 * ‖ζ₁ - ζ₂‖) ∧
      ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        ∀ ζ₁ ζ₂ : SymmMatrix d, m_𝔸 * ‖ζ₁ - ζ₂‖ ^ 2 ≤ ⟪𝔸 x ζ₁ - 𝔸 x ζ₂, ζ₁ - ζ₂⟫_ℝ :=
  Iff.rfl

/-- **Hypothesis `\bm{H}(F)` (Section 5, lines 721–729)**: continuity in `t ∈ [0, T]`, global
Lipschitz bound `M₁ > 0`, and domination by `φ ∈ L^{1/p}([0, T])` (`0 < p < κ < 1`). -/
def HypContactF (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ S₂ : Set (EuclideanSpace ℝ (Fin d)))
    (κ p M₁ : ℝ) (φ : ℝ → ℝ)
    (F_op : ℝ → BoundaryL2Vec Ω S₂ → ContactDisplacementSpace hd hΩ S₁ → BoundaryL2Vec Ω S₂) :
    Prop :=
  Hypf g κ p M₁ φ F_op

@[simp] theorem hypContactF_iff (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))} {κ p M₁ : ℝ} {φ : ℝ → ℝ}
    {F_op : ℝ → BoundaryL2Vec Ω S₂ → ContactDisplacementSpace hd hΩ S₁ → BoundaryL2Vec Ω S₂} :
    HypContactF g hd hΩ S₁ S₂ κ p M₁ φ F_op ↔ Hypf g κ p M₁ φ F_op :=
  Iff.rfl

/-- **Hypothesis `\bm{H}(I)` (Section 5, lines 731–732)**: boundedness on bounded sets and global
Lipschitz continuity of the traction impulse operators `Θ_j : L²(Σ₂; ℝ^d) → L²(Σ₂; ℝ^d)`. -/
def HypContactI (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (S₂ : Set (EuclideanSpace ℝ (Fin d)))
    (l : Fin m → ℝ) (Θ : Fin m → BoundaryL2Vec Ω S₂ → BoundaryL2Vec Ω S₂) : Prop :=
  HypI l Θ

@[simp] theorem hypContactI_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {S₂ : Set (EuclideanSpace ℝ (Fin d))}
    {l : Fin m → ℝ} {Θ : Fin m → BoundaryL2Vec Ω S₂ → BoundaryL2Vec Ω S₂} :
    HypContactI Ω S₂ l Θ ↔ HypI l Θ :=
  Iff.rfl

/-- **Hypothesis `\bm{H}(j_{\nu})` (Section 5, lines 736–746)**: Carathéodory local Lipschitz
regularity, linear subgradient growth `c_bar0 (1 + |r|)`, integrability at `0`, and relaxed
monotonicity with constant `α_ν1 > 0` on `Σ₃`. -/
def HypContactJNu (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (S₃ : Set (EuclideanSpace ℝ (Fin d)))
    (c_bar0 α_ν1 : ℝ) (j_ν : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  let μ₃ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃
  0 ≤ c_bar0 ∧ 0 < α_ν1 ∧
  (∀ r : ℝ, AEStronglyMeasurable (fun x ↦ j_ν x r) μ₃) ∧
  (∀ᵐ x ∂μ₃, LocallyLipschitzOn Set.univ (j_ν x)) ∧
  (∀ᵐ x ∂μ₃, ∀ r : ℝ, ∀ ξ ∈ clarkeSubdiff (j_ν x) r, ‖ξ‖ ≤ c_bar0 * (1 + |r|)) ∧
  Integrable (fun x ↦ j_ν x 0) μ₃ ∧
  ∀ᵐ x ∂μ₃, ∀ r₁ r₂ : ℝ,
    clarkeDirDeriv (j_ν x) r₁ (r₂ - r₁) + clarkeDirDeriv (j_ν x) r₂ (r₁ - r₂) ≤
      α_ν1 * |r₁ - r₂| ^ 2

@[simp] theorem hypContactJNu_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {S₃ : Set (EuclideanSpace ℝ (Fin d))}
    {c_bar0 α_ν1 : ℝ} {j_ν : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    HypContactJNu Ω S₃ c_bar0 α_ν1 j_ν ↔
      let μ₃ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃
      0 ≤ c_bar0 ∧ 0 < α_ν1 ∧
      (∀ r : ℝ, AEStronglyMeasurable (fun x ↦ j_ν x r) μ₃) ∧
      (∀ᵐ x ∂μ₃, LocallyLipschitzOn Set.univ (j_ν x)) ∧
      (∀ᵐ x ∂μ₃, ∀ r : ℝ, ∀ ξ ∈ clarkeSubdiff (j_ν x) r, ‖ξ‖ ≤ c_bar0 * (1 + |r|)) ∧
      Integrable (fun x ↦ j_ν x 0) μ₃ ∧
      ∀ᵐ x ∂μ₃, ∀ r₁ r₂ : ℝ,
        clarkeDirDeriv (j_ν x) r₁ (r₂ - r₁) + clarkeDirDeriv (j_ν x) r₂ (r₁ - r₂) ≤
          α_ν1 * |r₁ - r₂| ^ 2 :=
  Iff.rfl

/-- **Hypothesis `\bm{H}(j_{\tau})` (Section 5, lines 748–760)**: Carathéodory local Lipschitz
regularity, linear subgradient growth `c_bar1 (1 + ‖r‖)`, integrability at `0`, and relaxed
monotonicity with constant `α_ν2 > 0` on `Σ₃`. -/
def HypContactJTau (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (S₃ : Set (EuclideanSpace ℝ (Fin d)))
    (c_bar1 α_ν2 : ℝ) (j_τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  let μ₃ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃
  0 ≤ c_bar1 ∧ 0 < α_ν2 ∧
  (∀ z : EuclideanSpace ℝ (Fin d), AEStronglyMeasurable (fun x ↦ j_τ x z) μ₃) ∧
  (∀ᵐ x ∂μ₃, LocallyLipschitzOn Set.univ (j_τ x)) ∧
  (∀ᵐ x ∂μ₃, ∀ z : EuclideanSpace ℝ (Fin d), ∀ ξ ∈ clarkeSubdiff (j_τ x) z,
    ‖ξ‖ ≤ c_bar1 * (1 + ‖z‖)) ∧
  Integrable (fun x ↦ j_τ x 0) μ₃ ∧
  ∀ᵐ x ∂μ₃, ∀ z₁ z₂ : EuclideanSpace ℝ (Fin d),
    clarkeDirDeriv (j_τ x) z₁ (z₂ - z₁) + clarkeDirDeriv (j_τ x) z₂ (z₁ - z₂) ≤
      α_ν2 * ‖z₁ - z₂‖ ^ 2

@[simp] theorem hypContactJTau_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {S₃ : Set (EuclideanSpace ℝ (Fin d))}
    {c_bar1 α_ν2 : ℝ} {j_τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} :
    HypContactJTau Ω S₃ c_bar1 α_ν2 j_τ ↔
      let μ₃ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃
      0 ≤ c_bar1 ∧ 0 < α_ν2 ∧
      (∀ z : EuclideanSpace ℝ (Fin d), AEStronglyMeasurable (fun x ↦ j_τ x z) μ₃) ∧
      (∀ᵐ x ∂μ₃, LocallyLipschitzOn Set.univ (j_τ x)) ∧
      (∀ᵐ x ∂μ₃, ∀ z : EuclideanSpace ℝ (Fin d), ∀ ξ ∈ clarkeSubdiff (j_τ x) z,
        ‖ξ‖ ≤ c_bar1 * (1 + ‖z‖)) ∧
      Integrable (fun x ↦ j_τ x 0) μ₃ ∧
      ∀ᵐ x ∂μ₃, ∀ z₁ z₂ : EuclideanSpace ℝ (Fin d),
        clarkeDirDeriv (j_τ x) z₁ (z₂ - z₁) + clarkeDirDeriv (j_τ x) z₂ (z₁ - z₂) ≤
          α_ν2 * ‖z₁ - z₂‖ ^ 2 :=
  Iff.rfl

/-- **Hypothesis `\bm{H}(\bm{f})` (Section 5, lines 762–763)**: impulsive continuity
(`f₀ ∈ ℐ𝒞(Q; L²(Ω; ℝ^d))`) of the volume body-force density `f₀ : ℝ → L²(Ω; ℝ^d)` along `g`. -/
def HypContactBodyForce {Ω : Opens (EuclideanSpace ℝ (Fin d))} (f₀ : ℝ → VolumeL2Vec Ω) : Prop :=
  IsImpulsiveCont g f₀

@[simp] theorem hypContactBodyForce_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f₀ : ℝ → VolumeL2Vec Ω} :
    HypContactBodyForce g f₀ ↔ IsImpulsiveCont g f₀ :=
  Iff.rfl

/-- Every bundled `f₀ : ImpulsiveCont g (VolumeL2Vec Ω)` satisfies `HypContactBodyForce g f₀`. -/
theorem hypContactBodyForce_of_impulsiveCont {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (f₀ : ImpulsiveCont g (VolumeL2Vec Ω)) : HypContactBodyForce g f₀ :=
  f₀.isImpulsiveCont

/-- **Hypothesis `\bm{H}(0)` (Section 5, lines 764–768)**: coercivity dominance
`m_A > (α_ν1 + α_ν2) c₀²` and smallness `T^κ M₁ c₀ / (κ [m_A - (α_ν1 + α_ν2) c₀²] Γ(κ)) < 1`. -/
def HypContactSmallness (κ M₁ m_A α_ν1 α_ν2 c₀ : ℝ) : Prop :=
  (α_ν1 + α_ν2) * c₀ ^ 2 < m_A ∧
  g.T ^ κ * M₁ * c₀ / (κ * (m_A - (α_ν1 + α_ν2) * c₀ ^ 2) * Real.Gamma κ) < 1

@[simp] theorem hypContactSmallness_iff {κ M₁ m_A α_ν1 α_ν2 c₀ : ℝ} :
    HypContactSmallness g κ M₁ m_A α_ν1 α_ν2 c₀ ↔
      (α_ν1 + α_ν2) * c₀ ^ 2 < m_A ∧
      g.T ^ κ * M₁ * c₀ / (κ * (m_A - (α_ν1 + α_ν2) * c₀ ^ 2) * Real.Gamma κ) < 1 :=
  Iff.rfl

/-- **Hypothesis `\bm{H}(j^*)` (Subsection 5.2, lines 856–861)**: subdifferential perturbation
bounds `|∂j_ν(x, r) - ∂j_{νδ}(x, r)| ≤ V_bar(δ) |r|` and
`‖∂j_τ(x, b) - ∂j_{τδ}(x, b)‖ ≤ V_bar(δ) ‖b‖` with `V_bar(δ) → 0` as `δ → 0⁺`. -/
def HypContactJStar (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (S₃ : Set (EuclideanSpace ℝ (Fin d)))
    (j_ν : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (j_τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (j_νδ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (j_τδ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  let μ₃ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃
  ∃ V_bar : ℝ → ℝ,
    (∀ δ > 0, 0 ≤ V_bar δ) ∧
    (∀ δ > 0, ∀ᵐ x ∂μ₃, ∀ r : ℝ,
      ∀ ξ ∈ clarkeSubdiff (j_ν x) r, ∀ ξ_δ ∈ clarkeSubdiff (j_νδ δ x) r,
        ‖ξ - ξ_δ‖ ≤ V_bar δ * |r|) ∧
    (∀ δ > 0, ∀ᵐ x ∂μ₃, ∀ b : EuclideanSpace ℝ (Fin d),
      ∀ ξ ∈ clarkeSubdiff (j_τ x) b, ∀ ξ_δ ∈ clarkeSubdiff (j_τδ δ x) b,
        ‖ξ - ξ_δ‖ ≤ V_bar δ * ‖b‖) ∧
    Tendsto V_bar (𝓝[>] 0) (𝓝 0)

@[simp] theorem hypContactJStar_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {S₃ : Set (EuclideanSpace ℝ (Fin d))}
    {j_ν : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {j_τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {j_νδ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {j_τδ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} :
    HypContactJStar Ω S₃ j_ν j_τ j_νδ j_τδ ↔
      let μ₃ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃
      ∃ V_bar : ℝ → ℝ,
        (∀ δ > 0, 0 ≤ V_bar δ) ∧
        (∀ δ > 0, ∀ᵐ x ∂μ₃, ∀ r : ℝ,
          ∀ ξ ∈ clarkeSubdiff (j_ν x) r, ∀ ξ_δ ∈ clarkeSubdiff (j_νδ δ x) r,
            ‖ξ - ξ_δ‖ ≤ V_bar δ * |r|) ∧
        (∀ δ > 0, ∀ᵐ x ∂μ₃, ∀ b : EuclideanSpace ℝ (Fin d),
          ∀ ξ ∈ clarkeSubdiff (j_τ x) b, ∀ ξ_δ ∈ clarkeSubdiff (j_τδ δ x) b,
            ‖ξ - ξ_δ‖ ≤ V_bar δ * ‖b‖) ∧
        Tendsto V_bar (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-- **Hypothesis `\bm{H}(0^*)` (Subsection 5.2, lines 864–868)**: uniform coercivity margin
`m_A > m_{A0} > (α_{ν1δ} + α_{ν2δ}) c₀²` and uniform smallness for all `δ > 0`. -/
def HypContactSmallnessStar (κ M₁ m_A : ℝ) (α_ν1δ α_ν2δ : ℝ → ℝ) (c₀ : ℝ) : Prop :=
  ∃ m_A0 : ℝ, 0 < m_A0 ∧ m_A0 < m_A ∧
    ∀ δ > 0,
      (α_ν1δ δ + α_ν2δ δ) * c₀ ^ 2 < m_A0 ∧
      g.T ^ κ * M₁ * c₀ / (κ * (m_A - (α_ν1δ δ + α_ν2δ δ) * c₀ ^ 2) * Real.Gamma κ) < 1

@[simp] theorem hypContactSmallnessStar_iff {κ M₁ m_A : ℝ} {α_ν1δ α_ν2δ : ℝ → ℝ} {c₀ : ℝ} :
    HypContactSmallnessStar g κ M₁ m_A α_ν1δ α_ν2δ c₀ ↔
      ∃ m_A0 : ℝ, 0 < m_A0 ∧ m_A0 < m_A ∧
        ∀ δ > 0,
          (α_ν1δ δ + α_ν2δ δ) * c₀ ^ 2 < m_A0 ∧
          g.T ^ κ * M₁ * c₀ / (κ * (m_A - (α_ν1δ δ + α_ν2δ δ) * c₀ ^ 2) * Real.Gamma κ) < 1 :=
  Iff.rfl

end ContactHypotheses

/-! ### 2. Nonlinear Elasticity Operator `contactElasticOp` and Verification of `(HA)` -/

section ElasticityOperator

variable {d : ℕ}

private lemma sq_add_le_two_mul_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma mul_le_half_sq_add_sq (a b : ℝ) : a * b ≤ (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

private lemma ae_continuous_of_hypElasticity {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {L_𝔸 m_𝔸 : ℝ} {𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d}
    (h𝔸 : HypElasticity Ω L_𝔸 m_𝔸 𝔸) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), Continuous (𝔸 x) := by
  filter_upwards [h𝔸.2.2.2.2.1] with x hx
  refine (LipschitzWith.of_dist_le_mul (K := ⟨L_𝔸, h𝔸.1.le⟩) fun ζ₁ ζ₂ ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  exact hx ζ₁ ζ₂

private lemma aestronglyMeasurable_fin_pi {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {n : ℕ} {f : Fin n → α → E}
    (hf : ∀ i : Fin n, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun x i ↦ f i x) μ := by
  classical
  have hsum : (fun x i ↦ f i x) =
      fun x ↦ ∑ i : Fin n, Function.update (0 : Fin n → E) i (f i x) := by
    ext x j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hsum]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (continuous_const.update i continuous_id).comp_aestronglyMeasurable (hf i)

private lemma aestronglyMeasurable_pointwiseStrain (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (u : ContactDisplacementSpace hd hΩ S₁) :
    AEStronglyMeasurable (pointwiseStrain hd hΩ S₁ u)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hrow : ∀ i : Fin d, AEStronglyMeasurable
      (fun x ↦ WithLp.toLp 2 (fun j : Fin d ↦
        (contactStrainL hd hΩ S₁ u i j : EuclideanSpace ℝ (Fin d) → ℝ) x)) μ := fun i ↦
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d ↦ ℝ)).comp_aestronglyMeasurable
      (aestronglyMeasurable_fin_pi fun j ↦
        Lp.aestronglyMeasurable (contactStrainL hd hΩ S₁ u i j))
  have hamb_raw : AEStronglyMeasurable
      (fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ WithLp.toLp 2 (fun j : Fin d ↦
        (contactStrainL hd hΩ S₁ u i j : EuclideanSpace ℝ (Fin d) → ℝ) x))) μ :=
    (PiLp.continuous_toLp (p := 2)
      (β := fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦ ℝ))).comp_aestronglyMeasurable
      (aestronglyMeasurable_fin_pi hrow)
  have hae : (fun x ↦ (pointwiseStrain hd hΩ S₁ u x :
      PiLp 2 (fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦ ℝ)))) =ᵐ[μ]
      fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ WithLp.toLp 2 (fun j : Fin d ↦
        (contactStrainL hd hΩ S₁ u i j : EuclideanSpace ℝ (Fin d) → ℝ) x)) := by
    filter_upwards [pointwiseStrain_ae_eq hd hΩ S₁ u] with x hx
    ext i j
    exact hx i j
  have hamb : AEStronglyMeasurable
      (fun x ↦ (pointwiseStrain hd hΩ S₁ u x :
        PiLp 2 (fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦ ℝ)))) μ :=
    hamb_raw.congr hae.symm
  have hemb : MeasurableEmbedding
      ((↑) : SymmMatrix d → PiLp 2 (fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦ ℝ))) :=
    (Submodule.subtypeₗᵢ (SymmMatrix d)).isometry.isClosedEmbedding.measurableEmbedding
  exact aestronglyMeasurable_iff_aemeasurable.mpr
    (hemb.aemeasurable_comp_iff.mp (aestronglyMeasurable_iff_aemeasurable.mp hamb))

private lemma aestronglyMeasurable_comp_elasticity {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {𝔸 : α → SymmMatrix d → SymmMatrix d}
    {ε : α → SymmMatrix d}
    (h𝔸_meas : ∀ ξ : SymmMatrix d, AEStronglyMeasurable (fun x ↦ 𝔸 x ξ) μ)
    (h𝔸_cont : ∀ᵐ x ∂μ, Continuous (𝔸 x))
    (hε : AEStronglyMeasurable ε μ) :
    AEStronglyMeasurable (fun x ↦ 𝔸 x (ε x)) μ := by
  let g : α → SymmMatrix d := hε.mk ε
  have hg_sm : StronglyMeasurable g := hε.stronglyMeasurable_mk
  let s : ℕ → SimpleFunc α (SymmMatrix d) := hg_sm.approx
  have hs_meas : ∀ n : ℕ, AEStronglyMeasurable (fun x ↦ 𝔸 x (s n x)) μ := fun n ↦ by
    classical
    have hsum : (fun x ↦ 𝔸 x (s n x)) =
        fun x ↦ ∑ v ∈ (s n).range, Set.indicator (s n ⁻¹' {v}) (fun y ↦ 𝔸 y v) x := by
      ext x
      rw [Finset.sum_eq_single (s n x)]
      · simp [Set.indicator_of_mem]
      · exact fun v _ hv ↦ Set.indicator_of_notMem (by simp [Ne.symm hv]) _
      · exact fun hnot ↦ absurd (SimpleFunc.mem_range_self (s n) x) hnot
    rw [hsum]
    exact Finset.aestronglyMeasurable_fun_sum (s n).range fun v _ ↦
      (h𝔸_meas v).indicator ((s n).measurableSet_fiber v)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ 𝔸 x (s n x)) atTop (𝓝 (𝔸 x (ε x))) := by
    filter_upwards [h𝔸_cont, hε.ae_eq_mk] with x hx_cont hx_eq
    rw [hx_eq]
    exact (hx_cont.tendsto (g x)).comp (hg_sm.tendsto_approx x)
  exact aestronglyMeasurable_of_tendsto_ae atTop hs_meas hlim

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

private lemma integrable_norm_sq_pointwiseStrain (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (u : ContactDisplacementSpace hd hΩ S₁) :
    Integrable (fun x ↦ ‖pointwiseStrain hd hΩ S₁ u x‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hae : (fun x ↦ ‖pointwiseStrain hd hΩ S₁ u x‖ ^ 2) =ᵐ[μ]
      fun x ↦ ∑ i : Fin d, ∑ j : Fin d, ((contactStrainL hd hΩ S₁ u i j : _ → ℝ) x) ^ 2 := by
    filter_upwards [pointwiseStrain_ae_eq hd hΩ S₁ u] with x hx
    rw [norm_symmMatrix_sq]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hx i j]
  refine (integrable_finset_sum_real Finset.univ _ fun i _ ↦
    integrable_finset_sum_real Finset.univ _ fun j _ ↦
      (Lp.memLp (contactStrainL hd hΩ S₁ u i j)).integrable_sq).congr hae.symm

private lemma integrable_norm_sq_elasticity_pointwiseStrain (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    {L_𝔸 m_𝔸 : ℝ} {𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d}
    (h𝔸 : HypElasticity Ω L_𝔸 m_𝔸 𝔸)
    (u : ContactDisplacementSpace hd hΩ S₁) :
    Integrable (fun x ↦ ‖𝔸 x (pointwiseStrain hd hΩ S₁ u x)‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  obtain ⟨_, _, h𝔸_meas, h𝔸0_int, h𝔸_lip, _⟩ := (hypElasticity_iff).mp h𝔸
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hmeas : AEStronglyMeasurable (fun x ↦ 𝔸 x (pointwiseStrain hd hΩ S₁ u x)) μ :=
    aestronglyMeasurable_comp_elasticity h𝔸_meas (ae_continuous_of_hypElasticity h𝔸)
      (aestronglyMeasurable_pointwiseStrain hd hΩ S₁ u)
  have hdom : Integrable (fun x ↦ 2 * L_𝔸 ^ 2 * ‖pointwiseStrain hd hΩ S₁ u x‖ ^ 2 +
      2 * ‖𝔸 x 0‖ ^ 2) μ :=
    ((integrable_norm_sq_pointwiseStrain hd hΩ S₁ u).const_mul (2 * L_𝔸 ^ 2)).add
      (h𝔸0_int.const_mul 2)
  refine hdom.mono' (hmeas.norm.pow 2) ?_
  filter_upwards [h𝔸_lip] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have htri : ‖𝔸 x (pointwiseStrain hd hΩ S₁ u x)‖ ≤
      L_𝔸 * ‖pointwiseStrain hd hΩ S₁ u x‖ + ‖𝔸 x 0‖ := by
    have h1 := norm_add_le (𝔸 x (pointwiseStrain hd hΩ S₁ u x) - 𝔸 x 0) (𝔸 x 0)
    rw [sub_add_cancel] at h1
    have h2 : ‖𝔸 x (pointwiseStrain hd hΩ S₁ u x) - 𝔸 x 0‖ ≤
        L_𝔸 * ‖pointwiseStrain hd hΩ S₁ u x‖ := by
      simpa only [sub_zero] using hx (pointwiseStrain hd hΩ S₁ u x) 0
    exact h1.trans (add_le_add h2 le_rfl)
  have hsq1 : ‖𝔸 x (pointwiseStrain hd hΩ S₁ u x)‖ ^ 2 ≤
      (L_𝔸 * ‖pointwiseStrain hd hΩ S₁ u x‖ + ‖𝔸 x 0‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq2 : (L_𝔸 * ‖pointwiseStrain hd hΩ S₁ u x‖ + ‖𝔸 x 0‖) ^ 2 ≤
      2 * L_𝔸 ^ 2 * ‖pointwiseStrain hd hΩ S₁ u x‖ ^ 2 + 2 * ‖𝔸 x 0‖ ^ 2 :=
    (sq_add_le_two_mul_sq _ _).trans_eq (by ring)
  exact hsq1.trans hsq2

private lemma integrable_inner_of_norm_sq_integrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → SymmMatrix d}
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf_sq : Integrable (fun x ↦ ‖f x‖ ^ 2) μ) (hg_sq : Integrable (fun x ↦ ‖g x‖ ^ 2) μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ := by
  refine ((hf_sq.add hg_sq).const_mul (1 / 2 : ℝ)).mono' (hf_meas.inner hg_meas)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm (f x) (g x)).trans (mul_le_half_sq_add_sq _ _)

private lemma abs_integral_inner_le_sqrt_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → SymmMatrix d}
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf_sq : Integrable (fun x ↦ ‖f x‖ ^ 2) μ) (hg_sq : Integrable (fun x ↦ ‖g x‖ ^ 2) μ) :
    |∫ x, ⟪f x, g x⟫_ℝ ∂μ| ≤ √(∫ x, ‖f x‖ ^ 2 ∂μ) * √(∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have hF_mem : MemLp f 2 μ := (memLp_two_iff_integrable_sq_norm hf_meas).mpr hf_sq
  have hG_mem : MemLp g 2 μ := (memLp_two_iff_integrable_sq_norm hg_meas).mpr hg_sq
  let F : Lp (SymmMatrix d) 2 μ := hF_mem.toLp f
  let G : Lp (SymmMatrix d) 2 μ := hG_mem.toLp g
  have hinner : ⟪G, F⟫_ℝ = ∫ x, ⟪f x, g x⟫_ℝ ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hF_mem.coeFn_toLp, hG_mem.coeFn_toLp] with x hxF hxG
    rw [hxF, hxG, real_inner_comm]
  have hnormF : ‖F‖ = √(∫ x, ‖f x‖ ^ 2 ∂μ) := by
    have h1 : ‖F‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hF_mem.coeFn_toLp] with x hxF
      rw [hxF, real_inner_self_eq_norm_sq]
    rw [← h1, Real.sqrt_sq (norm_nonneg F)]
  have hnormG : ‖G‖ = √(∫ x, ‖g x‖ ^ 2 ∂μ) := by
    have h1 : ‖G‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hG_mem.coeFn_toLp] with x hxG
      rw [hxG, real_inner_self_eq_norm_sq]
    rw [← h1, Real.sqrt_sq (norm_nonneg G)]
  rw [← hinner, ← hnormF, ← hnormG, mul_comm]
  exact abs_real_inner_le_norm G F

/-- Nonlinear elastic strain-energy pairing `(𝔸 ε(u), ε(v))_ℋ` (`\label{ee.6.16}`). -/
def contactElasticForm (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d)
    (u v : ContactDisplacementSpace hd hΩ S₁) : ℝ :=
  ∫ x, ⟪𝔸 x (pointwiseStrain hd hΩ S₁ u x), pointwiseStrain hd hΩ S₁ v x⟫_ℝ
    ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

private def contactElasticOpAux (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    {L_𝔸 m_𝔸 : ℝ} {𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d}
    (h𝔸 : HypElasticity Ω L_𝔸 m_𝔸 𝔸)
    (u : ContactDisplacementSpace hd hΩ S₁) :
    StrongDual ℝ (ContactDisplacementSpace hd hΩ S₁) :=
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hmeas_u : AEStronglyMeasurable (fun x ↦ 𝔸 x (pointwiseStrain hd hΩ S₁ u x)) μ :=
    aestronglyMeasurable_comp_elasticity h𝔸.2.2.1 (ae_continuous_of_hypElasticity h𝔸)
      (aestronglyMeasurable_pointwiseStrain hd hΩ S₁ u)
  have hsq_u : Integrable (fun x ↦ ‖𝔸 x (pointwiseStrain hd hΩ S₁ u x)‖ ^ 2) μ :=
    integrable_norm_sq_elasticity_pointwiseStrain hd hΩ S₁ h𝔸 u
  LinearMap.mkContinuous
    { toFun := fun v ↦ contactElasticForm hd hΩ S₁ 𝔸 u v
      map_add' := fun v₁ v₂ ↦ by
        have hi₁ := integrable_inner_of_norm_sq_integrable hmeas_u
          (aestronglyMeasurable_pointwiseStrain hd hΩ S₁ v₁) hsq_u
          (integrable_norm_sq_pointwiseStrain hd hΩ S₁ v₁)
        have hi₂ := integrable_inner_of_norm_sq_integrable hmeas_u
          (aestronglyMeasurable_pointwiseStrain hd hΩ S₁ v₂) hsq_u
          (integrable_norm_sq_pointwiseStrain hd hΩ S₁ v₂)
        have hae : (fun x ↦ ⟪𝔸 x (pointwiseStrain hd hΩ S₁ u x),
            pointwiseStrain hd hΩ S₁ (v₁ + v₂) x⟫_ℝ) =ᵐ[μ]
            fun x ↦ ⟪𝔸 x (pointwiseStrain hd hΩ S₁ u x), pointwiseStrain hd hΩ S₁ v₁ x⟫_ℝ +
              ⟪𝔸 x (pointwiseStrain hd hΩ S₁ u x), pointwiseStrain hd hΩ S₁ v₂ x⟫_ℝ := by
          filter_upwards [pointwiseStrain_add_ae hd hΩ S₁ v₁ v₂] with x hx
          rw [hx, inner_add_right]
        dsimp only [contactElasticForm]
        rw [integral_congr_ae hae, integral_add hi₁ hi₂]
      map_smul' := fun c v ↦ by
        have hae : (fun x ↦ ⟪𝔸 x (pointwiseStrain hd hΩ S₁ u x),
            pointwiseStrain hd hΩ S₁ (c • v) x⟫_ℝ) =ᵐ[μ]
            fun x ↦ c * ⟪𝔸 x (pointwiseStrain hd hΩ S₁ u x),
              pointwiseStrain hd hΩ S₁ v x⟫_ℝ := by
          filter_upwards [pointwiseStrain_smul_ae hd hΩ S₁ c v] with x hx
          rw [hx, inner_smul_right]
        dsimp only [contactElasticForm, RingHom.id_apply, smul_eq_mul]
        rw [integral_congr_ae hae, integral_const_mul] }
    (√(∫ x, ‖𝔸 x (pointwiseStrain hd hΩ S₁ u x)‖ ^ 2 ∂μ) * ‖contactStrainL hd hΩ S₁‖)
    (fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, contactElasticForm]
      have hcs := abs_integral_inner_le_sqrt_mul hmeas_u
        (aestronglyMeasurable_pointwiseStrain hd hΩ S₁ v) hsq_u
        (integrable_norm_sq_pointwiseStrain hd hΩ S₁ v)
      have hsq_v : √(∫ x, ‖pointwiseStrain hd hΩ S₁ v x‖ ^ 2 ∂μ) =
          ‖contactStrainL hd hΩ S₁ v‖ := by
        rw [integral_norm_sq_pointwiseStrain, Real.sqrt_sq (norm_nonneg _)]
      rw [hsq_v] at hcs
      exact hcs.trans ((mul_le_mul_of_nonneg_left ((contactStrainL hd hΩ S₁).le_opNorm v)
        (Real.sqrt_nonneg _)).trans_eq (by ring)))

/-- **Nonlinear elasticity operator `A : 𝒱 → 𝒱^*` (`\label{ee.6.16}`)**:
`⟨A u, v⟩ = (𝔸 ε(u), ε(v))_ℋ = ∫_Ω ⟪𝔸(x, ε(u)(x)), ε(v)(x)⟫ dx`. -/
def contactElasticOp (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d)
    (u : ContactDisplacementSpace hd hΩ S₁) :
    StrongDual ℝ (ContactDisplacementSpace hd hΩ S₁) := by
  classical
  exact if h : ∃ L_𝔸 m_𝔸, HypElasticity Ω L_𝔸 m_𝔸 𝔸 then
    contactElasticOpAux hd hΩ S₁ h.choose_spec.choose_spec u
  else 0

/-- Evaluation formula for `contactElasticOp` under `HypElasticity`. -/
theorem contactElasticOp_apply (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    {L_𝔸 m_𝔸 : ℝ} {𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d}
    (h𝔸 : HypElasticity Ω L_𝔸 m_𝔸 𝔸)
    (u v : ContactDisplacementSpace hd hΩ S₁) :
    contactElasticOp hd hΩ S₁ 𝔸 u v = contactElasticForm hd hΩ S₁ 𝔸 u v := by
  classical
  have hex : ∃ L_𝔸 m_𝔸, HypElasticity Ω L_𝔸 m_𝔸 𝔸 := ⟨L_𝔸, m_𝔸, h𝔸⟩
  have hd_eq : contactElasticOp hd hΩ S₁ 𝔸 u =
      contactElasticOpAux hd hΩ S₁ hex.choose_spec.choose_spec u :=
    dite_eq_left hex
  rw [hd_eq]
  rfl

/-- **Korn's first clamped inequality on `MixedDirichletH1Vec`** (`\label{e.6.v11}`):
on a connected bounded Lipschitz domain `Ω` with `∂Ω = Σ₁ ∪ Σ₂ ∪ Σ₃` and `σ_∂(Σ₁) > 0`,
there exists `C_korn > 0` such that `C_korn ‖u‖² ≤ ‖ε(u)‖_ℋ²` for all `u ∈ H¹_{Σ₁}(Ω; ℝ^d)`. -/
theorem exists_korn_bound_mixedDirichletH1Vec (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))}
    (hpart : IsContactBoundaryPartition Ω S₁ S₂ S₃) :
    ∃ C_korn : ℝ, 0 < C_korn ∧ ∀ u : MixedDirichletH1Vec hd hΩ S₁,
      C_korn * ‖u‖ ^ 2 ≤ ‖sobolevSymmStrainL (u : SobolevH1Vec Ω)‖ ^ 2 := by
  obtain ⟨hS₁_meas, _, _, _, _, _, hunion, hS₁_pos⟩ :=
    (isContactBoundaryPartition_iff Ω S₁ S₂ S₃).mp hpart
  have hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    Set.subset_union_left.trans (Set.subset_union_left.trans hunion.subset)
  exact korn_first_clamped_inequality_proof hd hΩ hconn hS₁_meas hS₁_sub hS₁_pos

/-- Global Lipschitz continuity of `contactElasticOp` under `HypElasticity`. -/
theorem norm_contactElasticOp_sub_le (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    {L_𝔸 m_𝔸 : ℝ} {𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d}
    (h𝔸 : HypElasticity Ω L_𝔸 m_𝔸 𝔸)
    (u₁ u₂ : ContactDisplacementSpace hd hΩ S₁) :
    ‖contactElasticOp hd hΩ S₁ 𝔸 u₁ - contactElasticOp hd hΩ S₁ 𝔸 u₂‖ ≤
      L_𝔸 * ‖contactStrainL hd hΩ S₁‖ ^ 2 * ‖u₁ - u₂‖ := by
  obtain ⟨hL_pos, _, h𝔸_meas, _, h𝔸_lip, _⟩ := (hypElasticity_iff).mp h𝔸
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hcont := ae_continuous_of_hypElasticity h𝔸
  have hmeas₁ : AEStronglyMeasurable (fun x ↦ 𝔸 x (pointwiseStrain hd hΩ S₁ u₁ x)) μ :=
    aestronglyMeasurable_comp_elasticity h𝔸_meas hcont
      (aestronglyMeasurable_pointwiseStrain hd hΩ S₁ u₁)
  have hmeas₂ : AEStronglyMeasurable (fun x ↦ 𝔸 x (pointwiseStrain hd hΩ S₁ u₂ x)) μ :=
    aestronglyMeasurable_comp_elasticity h𝔸_meas hcont
      (aestronglyMeasurable_pointwiseStrain hd hΩ S₁ u₂)
  have hsq₁ := integrable_norm_sq_elasticity_pointwiseStrain hd hΩ S₁ h𝔸 u₁
  have hsq₂ := integrable_norm_sq_elasticity_pointwiseStrain hd hΩ S₁ h𝔸 u₂
  have hdiff_sq : Integrable (fun x ↦
      ‖𝔸 x (pointwiseStrain hd hΩ S₁ u₁ x) - 𝔸 x (pointwiseStrain hd hΩ S₁ u₂ x)‖ ^ 2) μ := by
    refine ((hsq₁.add hsq₂).const_mul 2).mono' ((hmeas₁.sub hmeas₂).norm.pow 2)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri := norm_sub_le (𝔸 x (pointwiseStrain hd hΩ S₁ u₁ x))
      (𝔸 x (pointwiseStrain hd hΩ S₁ u₂ x))
    have hpow := pow_le_pow_left₀ (norm_nonneg _) htri 2
    exact hpow.trans ((sq_add_le_two_mul_sq _ _).trans_eq (by ring))
  have hstrain_sub : ∀ᵐ x ∂μ, pointwiseStrain hd hΩ S₁ (u₁ - u₂) x =
      pointwiseStrain hd hΩ S₁ u₁ x - pointwiseStrain hd hΩ S₁ u₂ x := by
    have hneg := pointwiseStrain_smul_ae hd hΩ S₁ (-1 : ℝ) u₂
    have hadd := pointwiseStrain_add_ae hd hΩ S₁ u₁ ((-1 : ℝ) • u₂)
    filter_upwards [hneg, hadd] with x hx_neg hx_add
    have hsub_u : u₁ - u₂ = u₁ + (-1 : ℝ) • u₂ := by rw [neg_one_smul, sub_eq_add_neg]
    rw [hsub_u, hx_add, hx_neg, neg_one_smul, ← sub_eq_add_neg]
  have hdiff_int_le : ∫ x,
      ‖𝔸 x (pointwiseStrain hd hΩ S₁ u₁ x) - 𝔸 x (pointwiseStrain hd hΩ S₁ u₂ x)‖ ^ 2 ∂μ ≤
      L_𝔸 ^ 2 * ‖contactStrainL hd hΩ S₁ (u₁ - u₂)‖ ^ 2 := by
    have hpt : (fun x ↦ ‖𝔸 x (pointwiseStrain hd hΩ S₁ u₁ x) -
        𝔸 x (pointwiseStrain hd hΩ S₁ u₂ x)‖ ^ 2) ≤ᵐ[μ]
        fun x ↦ L_𝔸 ^ 2 * ‖pointwiseStrain hd hΩ S₁ (u₁ - u₂) x‖ ^ 2 := by
      filter_upwards [h𝔸_lip, hstrain_sub] with x hx hsub
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (hx (pointwiseStrain hd hΩ S₁ u₁ x) (pointwiseStrain hd hΩ S₁ u₂ x)) 2
      rw [mul_pow] at h1
      simpa only [hsub] using h1
    refine (integral_mono_ae hdiff_sq
      ((integrable_norm_sq_pointwiseStrain hd hΩ S₁ (u₁ - u₂)).const_mul _) hpt).trans_eq ?_
    rw [integral_const_mul, integral_norm_sq_pointwiseStrain]
  have hbound_nn : 0 ≤ L_𝔸 * ‖contactStrainL hd hΩ S₁‖ ^ 2 * ‖u₁ - u₂‖ := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hbound_nn fun v ↦ ?_
  rw [sub_apply, contactElasticOp_apply hd hΩ S₁ h𝔸 u₁ v,
    contactElasticOp_apply hd hΩ S₁ h𝔸 u₂ v]
  have hi₁ := integrable_inner_of_norm_sq_integrable hmeas₁
    (aestronglyMeasurable_pointwiseStrain hd hΩ S₁ v) hsq₁
    (integrable_norm_sq_pointwiseStrain hd hΩ S₁ v)
  have hi₂ := integrable_inner_of_norm_sq_integrable hmeas₂
    (aestronglyMeasurable_pointwiseStrain hd hΩ S₁ v) hsq₂
    (integrable_norm_sq_pointwiseStrain hd hΩ S₁ v)
  have hsub_form : contactElasticForm hd hΩ S₁ 𝔸 u₁ v - contactElasticForm hd hΩ S₁ 𝔸 u₂ v =
      ∫ x, ⟪𝔸 x (pointwiseStrain hd hΩ S₁ u₁ x) - 𝔸 x (pointwiseStrain hd hΩ S₁ u₂ x),
        pointwiseStrain hd hΩ S₁ v x⟫_ℝ ∂μ := by
    dsimp only [contactElasticForm]
    rw [← integral_sub hi₁ hi₂]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (inner_sub_left _ _ _).symm)
  rw [hsub_form]
  have hcs := abs_integral_inner_le_sqrt_mul (hmeas₁.sub hmeas₂)
    (aestronglyMeasurable_pointwiseStrain hd hΩ S₁ v) hdiff_sq
    (integrable_norm_sq_pointwiseStrain hd hΩ S₁ v)
  have hsqrt_diff : √(∫ x, ‖𝔸 x (pointwiseStrain hd hΩ S₁ u₁ x) -
      𝔸 x (pointwiseStrain hd hΩ S₁ u₂ x)‖ ^ 2 ∂μ) ≤
      L_𝔸 * ‖contactStrainL hd hΩ S₁ (u₁ - u₂)‖ := by
    calc √(∫ x, ‖𝔸 x (pointwiseStrain hd hΩ S₁ u₁ x) -
            𝔸 x (pointwiseStrain hd hΩ S₁ u₂ x)‖ ^ 2 ∂μ)
        ≤ √(L_𝔸 ^ 2 * ‖contactStrainL hd hΩ S₁ (u₁ - u₂)‖ ^ 2) :=
          Real.sqrt_le_sqrt hdiff_int_le
      _ = L_𝔸 * ‖contactStrainL hd hΩ S₁ (u₁ - u₂)‖ := by
          rw [← mul_pow, Real.sqrt_sq (mul_nonneg hL_pos.le (norm_nonneg _))]
  have hsqrt_v : √(∫ x, ‖pointwiseStrain hd hΩ S₁ v x‖ ^ 2 ∂μ) =
      ‖contactStrainL hd hΩ S₁ v‖ := by
    rw [integral_norm_sq_pointwiseStrain, Real.sqrt_sq (norm_nonneg _)]
  rw [hsqrt_v] at hcs
  have hstep1 : L_𝔸 * ‖contactStrainL hd hΩ S₁ (u₁ - u₂)‖ ≤
      L_𝔸 * (‖contactStrainL hd hΩ S₁‖ * ‖u₁ - u₂‖) :=
    mul_le_mul_of_nonneg_left ((contactStrainL hd hΩ S₁).le_opNorm (u₁ - u₂)) hL_pos.le
  have hstep2 : ‖contactStrainL hd hΩ S₁ v‖ ≤ ‖contactStrainL hd hΩ S₁‖ * ‖v‖ :=
    (contactStrainL hd hΩ S₁).le_opNorm v
  calc |∫ x, ⟪𝔸 x (pointwiseStrain hd hΩ S₁ u₁ x) - 𝔸 x (pointwiseStrain hd hΩ S₁ u₂ x),
          pointwiseStrain hd hΩ S₁ v x⟫_ℝ ∂μ|
      ≤ (L_𝔸 * ‖contactStrainL hd hΩ S₁ (u₁ - u₂)‖) * ‖contactStrainL hd hΩ S₁ v‖ :=
        hcs.trans (mul_le_mul_of_nonneg_right hsqrt_diff (norm_nonneg _))
    _ ≤ (L_𝔸 * (‖contactStrainL hd hΩ S₁‖ * ‖u₁ - u₂‖)) *
          (‖contactStrainL hd hΩ S₁‖ * ‖v‖) :=
        mul_le_mul hstep1 hstep2 (norm_nonneg _) (by positivity)
    _ = L_𝔸 * ‖contactStrainL hd hΩ S₁‖ ^ 2 * ‖u₁ - u₂‖ * ‖v‖ := by ring

/-- **Verification of `(HA)` for `contactElasticOp` (Section 5, line 820)**:
under `HypElasticity Ω L_𝔸 m_𝔸 𝔸` and Korn's inequality with constant `C_korn > 0`, the static
elasticity operator `t ↦ contactElasticOp hd hΩ S₁ 𝔸` satisfies `HypA g (m_𝔸 * C_korn)`. -/
theorem hypA_contactElasticOp {m : ℕ} (g : ImpulseGrid m) (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    {L_𝔸 m_𝔸 C_korn : ℝ} {𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d}
    (h𝔸 : HypElasticity Ω L_𝔸 m_𝔸 𝔸)
    (hC_korn : 0 < C_korn)
    (hkorn : ∀ u : ContactDisplacementSpace hd hΩ S₁,
      C_korn * ‖u‖ ^ 2 ≤ ‖contactStrainL hd hΩ S₁ u‖ ^ 2) :
    HypA g (m_𝔸 * C_korn) (fun _ ↦ contactElasticOp hd hΩ S₁ 𝔸) := by
  obtain ⟨hL_pos, hm_pos, h𝔸_meas, _, _, h𝔸_mon⟩ := (hypElasticity_iff).mp h𝔸
  let L_op : ℝ := L_𝔸 * ‖contactStrainL hd hΩ S₁‖ ^ 2
  have hLop_nn : 0 ≤ L_op := by dsimp only [L_op]; positivity
  have hLip : LipschitzWith ⟨L_op, hLop_nn⟩ (contactElasticOp hd hΩ S₁ 𝔸) :=
    LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_contactElasticOp_sub_le hd hΩ S₁ h𝔸 u₁ u₂
  refine (hypA_iff g).mpr
    ⟨mul_pos hm_pos hC_korn, fun _ ↦ continuousOn_const, fun _ _ ↦ ⟨?_, ?_, ?_⟩⟩
  · intro s hs
    obtain ⟨R, hR⟩ := hs.subset_ball 0
    refine isBounded_iff_forall_norm_le.mpr
      ⟨‖contactElasticOp hd hΩ S₁ 𝔸 0‖ + L_op * max R 0, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hu_norm : ‖u‖ ≤ max R 0 := by
      have h1 : ‖u‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hR hu
      exact h1.le.trans (le_max_left R 0)
    have htri : ‖contactElasticOp hd hΩ S₁ 𝔸 u‖ ≤
        ‖contactElasticOp hd hΩ S₁ 𝔸 0‖ +
          ‖contactElasticOp hd hΩ S₁ 𝔸 u - contactElasticOp hd hΩ S₁ 𝔸 0‖ := by
      have h1 := norm_add_le (contactElasticOp hd hΩ S₁ 𝔸 0)
        (contactElasticOp hd hΩ S₁ 𝔸 u - contactElasticOp hd hΩ S₁ 𝔸 0)
      rwa [add_sub_cancel] at h1
    have hdiff : ‖contactElasticOp hd hΩ S₁ 𝔸 u - contactElasticOp hd hΩ S₁ 𝔸 0‖ ≤
        L_op * max R 0 := by
      have hu0 : ‖u - 0‖ ≤ max R 0 := by rwa [sub_zero]
      exact (norm_contactElasticOp_sub_le hd hΩ S₁ h𝔸 u 0).trans
        (mul_le_mul_of_nonneg_left hu0 hLop_nn)
    exact htri.trans (add_le_add le_rfl hdiff)
  · exact isDemicontinuous_of_continuous hLip.continuous
  · refine ⟨mul_pos hm_pos hC_korn, fun u₁ u₂ ↦ ?_⟩
    rw [sub_apply, contactElasticOp_apply hd hΩ S₁ h𝔸 u₁ (u₁ - u₂),
      contactElasticOp_apply hd hΩ S₁ h𝔸 u₂ (u₁ - u₂)]
    let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
    have hcont := ae_continuous_of_hypElasticity h𝔸
    have hmeas₁ : AEStronglyMeasurable (fun x ↦ 𝔸 x (pointwiseStrain hd hΩ S₁ u₁ x)) μ :=
      aestronglyMeasurable_comp_elasticity h𝔸_meas hcont
        (aestronglyMeasurable_pointwiseStrain hd hΩ S₁ u₁)
    have hmeas₂ : AEStronglyMeasurable (fun x ↦ 𝔸 x (pointwiseStrain hd hΩ S₁ u₂ x)) μ :=
      aestronglyMeasurable_comp_elasticity h𝔸_meas hcont
        (aestronglyMeasurable_pointwiseStrain hd hΩ S₁ u₂)
    have hi₁ := integrable_inner_of_norm_sq_integrable hmeas₁
      (aestronglyMeasurable_pointwiseStrain hd hΩ S₁ (u₁ - u₂))
      (integrable_norm_sq_elasticity_pointwiseStrain hd hΩ S₁ h𝔸 u₁)
      (integrable_norm_sq_pointwiseStrain hd hΩ S₁ (u₁ - u₂))
    have hi₂ := integrable_inner_of_norm_sq_integrable hmeas₂
      (aestronglyMeasurable_pointwiseStrain hd hΩ S₁ (u₁ - u₂))
      (integrable_norm_sq_elasticity_pointwiseStrain hd hΩ S₁ h𝔸 u₂)
      (integrable_norm_sq_pointwiseStrain hd hΩ S₁ (u₁ - u₂))
    have hsub_form : contactElasticForm hd hΩ S₁ 𝔸 u₁ (u₁ - u₂) -
        contactElasticForm hd hΩ S₁ 𝔸 u₂ (u₁ - u₂) =
        ∫ x, ⟪𝔸 x (pointwiseStrain hd hΩ S₁ u₁ x) - 𝔸 x (pointwiseStrain hd hΩ S₁ u₂ x),
          pointwiseStrain hd hΩ S₁ (u₁ - u₂) x⟫_ℝ ∂μ := by
      dsimp only [contactElasticForm]
      rw [← integral_sub hi₁ hi₂]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (inner_sub_left _ _ _).symm)
    rw [hsub_form]
    have hstrain_sub : ∀ᵐ x ∂μ, pointwiseStrain hd hΩ S₁ (u₁ - u₂) x =
        pointwiseStrain hd hΩ S₁ u₁ x - pointwiseStrain hd hΩ S₁ u₂ x := by
      have hneg := pointwiseStrain_smul_ae hd hΩ S₁ (-1 : ℝ) u₂
      have hadd := pointwiseStrain_add_ae hd hΩ S₁ u₁ ((-1 : ℝ) • u₂)
      filter_upwards [hneg, hadd] with x hx_neg hx_add
      have hsub_u : u₁ - u₂ = u₁ + (-1 : ℝ) • u₂ := by rw [neg_one_smul, sub_eq_add_neg]
      rw [hsub_u, hx_add, hx_neg, neg_one_smul, ← sub_eq_add_neg]
    have hpt : (fun x ↦ m_𝔸 * ‖pointwiseStrain hd hΩ S₁ (u₁ - u₂) x‖ ^ 2) ≤ᵐ[μ]
        fun x ↦ ⟪𝔸 x (pointwiseStrain hd hΩ S₁ u₁ x) - 𝔸 x (pointwiseStrain hd hΩ S₁ u₂ x),
          pointwiseStrain hd hΩ S₁ (u₁ - u₂) x⟫_ℝ := by
      filter_upwards [h𝔸_mon, hstrain_sub] with x hx hsub
      rw [hsub]
      exact hx (pointwiseStrain hd hΩ S₁ u₁ x) (pointwiseStrain hd hΩ S₁ u₂ x)
    have hint_mono := integral_mono_ae
      ((integrable_norm_sq_pointwiseStrain hd hΩ S₁ (u₁ - u₂)).const_mul m_𝔸)
      ((hi₁.sub hi₂).congr (Filter.Eventually.of_forall fun x ↦ (inner_sub_left _ _ _).symm))
      hpt
    rw [integral_const_mul, integral_norm_sq_pointwiseStrain] at hint_mono
    calc (m_𝔸 * C_korn) * ‖u₁ - u₂‖ ^ 2
        = m_𝔸 * (C_korn * ‖u₁ - u₂‖ ^ 2) := by ring
      _ ≤ m_𝔸 * ‖contactStrainL hd hΩ S₁ (u₁ - u₂)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (hkorn (u₁ - u₂)) hm_pos.le
      _ ≤ ∫ x, ⟪𝔸 x (pointwiseStrain hd hΩ S₁ u₁ x) - 𝔸 x (pointwiseStrain hd hΩ S₁ u₂ x),
            pointwiseStrain hd hΩ S₁ (u₁ - u₂) x⟫_ℝ ∂μ := hint_mono

end ElasticityOperator

/-! ### 3. Verification of `(HN)`, `(Hg)`, `(HJ)`, `(HO)`, `(HJ^*)`, and `(HO^*)` -/

section ContactHypothesisVerification

variable {d m : ℕ}

/-- **Verification of `(HN)` (Section 5, line 820)**: the contact boundary trace operator
`contactTraceLpL : 𝒱 →L[ℝ] L²(Σ₃; ℝ^d)` is compact. -/
theorem hypN_contactTraceLpL (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ S₃ : Set (EuclideanSpace ℝ (Fin d))) :
    HypN (contactTraceLpL hd hΩ S₁ S₃) :=
  hypN_iff.mpr (isCompactOperator_contactTraceLpL hd hΩ S₁ S₃)

/-- Under `\bm{H}(\bm{f})` (`f₀ ∈ ℐ𝒞(Q; L²(Ω; ℝ^d))`), `t ↦ contactLoadOp ... t f₂` satisfies
`IsImpulsiveCont g` for every `f₂ : BoundaryL2Vec Ω S₂`. -/
theorem isImpulsiveCont_contactLoadOp (g : ImpulseGrid m) (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ S₂ : Set (EuclideanSpace ℝ (Fin d)))
    {f₀ : ℝ → VolumeL2Vec Ω} (hf₀ : HypContactBodyForce g f₀)
    (f₂ : BoundaryL2Vec Ω S₂) :
    IsImpulsiveCont g (fun t ↦ contactLoadOp hd hΩ S₁ S₂ f₀ t f₂) := by
  let Φ : VolumeL2Vec Ω → StrongDual ℝ (ContactDisplacementSpace hd hΩ S₁) :=
    fun u ↦ ((innerSL ℝ u).comp (contactValueL hd hΩ S₁)) +
      ((innerSL ℝ f₂).comp (tractionTraceL hd hΩ S₁ S₂))
  have hΦ : Continuous Φ :=
    (((ContinuousLinearMap.compL ℝ (ContactDisplacementSpace hd hΩ S₁)
      (VolumeL2Vec Ω) ℝ).flip (contactValueL hd hΩ S₁)).continuous.comp
      (innerSL ℝ).continuous).add continuous_const
  have heq : (fun t ↦ contactLoadOp hd hΩ S₁ S₂ f₀ t f₂) = fun t ↦ Φ (f₀ t) :=
    funext fun t ↦ ContinuousLinearMap.ext fun v ↦ contactLoadOp_apply hd hΩ S₁ S₂ f₀ t f₂ v
  rw [heq, isImpulsiveCont_iff]
  obtain ⟨hf_sub, hf_lim⟩ := (isImpulsiveCont_iff).mp ((hypContactBodyForce_iff g).mp hf₀)
  exact ⟨fun j ↦ hΦ.comp_continuousOn (hf_sub j),
    fun j ↦ let ⟨y, hy⟩ := hf_lim j; ⟨Φ y, (hΦ.tendsto y).comp hy⟩⟩

/-- Lipschitz bound in `f₂` for `contactLoadOp`. -/
theorem norm_sub_contactLoadOp_le (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ S₂ : Set (EuclideanSpace ℝ (Fin d)))
    (f₀ : ℝ → VolumeL2Vec Ω) (t : ℝ)
    {m_g : ℝ} (hm_g : ‖tractionTraceL hd hΩ S₁ S₂‖ ≤ m_g)
    (f₂₁ f₂₂ : BoundaryL2Vec Ω S₂) :
    ‖contactLoadOp hd hΩ S₁ S₂ f₀ t f₂₁ - contactLoadOp hd hΩ S₁ S₂ f₀ t f₂₂‖ ≤
      m_g * ‖f₂₁ - f₂₂‖ := by
  have hdiff : contactLoadOp hd hΩ S₁ S₂ f₀ t f₂₁ - contactLoadOp hd hΩ S₁ S₂ f₀ t f₂₂ =
      (innerSL ℝ (f₂₁ - f₂₂)).comp (tractionTraceL hd hΩ S₁ S₂) := by
    ext v
    simp only [sub_apply, contactLoadOp_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_sub_left]
    ring
  rw [hdiff]
  calc ‖(innerSL ℝ (f₂₁ - f₂₂)).comp (tractionTraceL hd hΩ S₁ S₂)‖
      ≤ ‖innerSL ℝ (f₂₁ - f₂₂)‖ * ‖tractionTraceL hd hΩ S₁ S₂‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖f₂₁ - f₂₂‖ * ‖tractionTraceL hd hΩ S₁ S₂‖ := by rw [innerSL_apply_norm]
    _ ≤ m_g * ‖f₂₁ - f₂₂‖ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hm_g (norm_nonneg _)

/-- **Verification of `(Hg)` for continuous body forces (Section 5, line 822)**. -/
theorem hypg_contactLoadOp (g : ImpulseGrid m) (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ S₂ : Set (EuclideanSpace ℝ (Fin d)))
    {f₀ : ℝ → VolumeL2Vec Ω} (hf₀ : ContinuousOn f₀ (Icc 0 g.T)) :
    Hypg g (max ‖tractionTraceL hd hΩ S₁ S₂‖ 1) (contactLoadOp hd hΩ S₁ S₂ f₀) := by
  refine (hypg_iff g).mpr ⟨lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun f₂ ↦ ?_,
    fun t _ f₂₁ f₂₂ ↦ norm_sub_contactLoadOp_le hd hΩ S₁ S₂ f₀ t (le_max_left _ _) f₂₁ f₂₂⟩
  have hload_eq : (fun t ↦ contactLoadOp hd hΩ S₁ S₂ f₀ t f₂) =
      fun t ↦ ((innerSL ℝ (f₀ t)).comp (contactValueL hd hΩ S₁)) +
        ((innerSL ℝ f₂).comp (tractionTraceL hd hΩ S₁ S₂)) :=
    funext fun t ↦ ContinuousLinearMap.ext fun v ↦ contactLoadOp_apply hd hΩ S₁ S₂ f₀ t f₂ v
  rw [hload_eq]
  have h1 : Continuous fun u : VolumeL2Vec Ω ↦
      (innerSL ℝ u).comp (contactValueL hd hΩ S₁) :=
    ((ContinuousLinearMap.compL ℝ (ContactDisplacementSpace hd hΩ S₁)
      (VolumeL2Vec Ω) ℝ).flip (contactValueL hd hΩ S₁)).continuous.comp
      (innerSL ℝ).continuous
  exact (h1.comp_continuousOn hf₀).add continuousOn_const

private lemma splitContactIntegrand_props {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (S₃ : Set (EuclideanSpace ℝ (Fin d)))
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hν_unit : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      ‖ν x‖ = 1)
    {c_bar0 α_ν1 c_bar1 α_ν2 : ℝ}
    {j_ν : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {j_τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hjν : HypContactJNu Ω S₃ c_bar0 α_ν1 j_ν)
    (hjτ : HypContactJTau Ω S₃ c_bar1 α_ν2 j_τ) :
    let μ₃ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃
    let j_split : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x v ↦ j_ν x (normalComp (ν x) v) + j_τ x (tangentialComp (ν x) v)
    (∀ v : EuclideanSpace ℝ (Fin d), AEStronglyMeasurable (fun x ↦ j_split x v) μ₃) ∧
    (∀ᵐ x ∂μ₃, LocallyLipschitzOn Set.univ (j_split x)) ∧
    (∀ᵐ x ∂μ₃, ∀ v : EuclideanSpace ℝ (Fin d),
      ∀ ζ ∈ clarkeSubdiff (j_split x) v, ‖ζ‖ ≤ (c_bar0 + c_bar1) * (1 + ‖v‖)) ∧
    Integrable (fun x ↦ j_split x 0) μ₃ := by
  refine ⟨fun v ↦ aestronglyMeasurable_splitContactIntegrand hν_meas hjν.2.2.1
    (hjν.2.2.2.1.mono fun _ hx ↦ continuousOn_univ.mp hx.continuousOn)
    hjτ.2.2.1 (hjτ.2.2.2.1.mono fun _ hx ↦ continuousOn_univ.mp hx.continuousOn) v, ?_, ?_, ?_⟩
  · filter_upwards [hjν.2.2.2.1, hjτ.2.2.2.1] with x hxν hxτ
    exact locallyLipschitzOn_splitContactIntegrand hxν hxτ
  · filter_upwards [hν_unit, hjν.2.2.2.1, hjν.2.2.2.2.1, hjτ.2.2.2.1, hjτ.2.2.2.2.1]
      with x hνx hxν_l hxν_g hxτ_l hxτ_g v ζ hζ
    exact norm_le_of_mem_clarkeSubdiff_splitContactIntegrand hνx hxν_l hjν.1 hxν_g hxτ_l hjτ.1
      hxτ_g hζ
  · have h0 : (fun x ↦ j_ν x (normalComp (ν x) 0) + j_τ x (tangentialComp (ν x) 0)) =
        fun x ↦ j_ν x 0 + j_τ x 0 := by
      ext x; simp [normalComp_def, tangentialComp_def]
    rw [h0]
    exact hjν.2.2.2.2.2.1.add hjτ.2.2.2.2.2.1

private lemma contactPotentialJ_eq_integralFunctional (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (S₃ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (j_ν : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (j_τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) :
    contactPotentialJ Ω S₃ ν j_ν j_τ t =
      integralFunctional
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃)
        (fun x v ↦ j_ν t x (normalComp (ν x) v) + j_τ t x (tangentialComp (ν x) v)) :=
  funext fun w ↦ (contactPotentialJ_def Ω S₃ ν j_ν j_τ t w).trans
    (integralFunctional_def
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃)
      (fun x v ↦ j_ν t x (normalComp (ν x) v) + j_τ t x (tangentialComp (ν x) v)) w).symm

/-- **Verification of `(HJ)` (Section 5, lines 822–828)**: under `\bm{H}(j_{\nu})` and
`\bm{H}(j_{\tau})`, `contactPotentialJ` satisfies `HypJ g m_J c_J` with
`m_J = (c_bar0 + c_bar1 + 1) * max (√(μ₃.real univ)) 1` and `c_J = max α_ν1 α_ν2`. -/
theorem hypJ_contactPotentialJ (g : ImpulseGrid m)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₃ : Set (EuclideanSpace ℝ (Fin d)))
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hν_unit : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      ‖ν x‖ = 1)
    {c_bar0 α_ν1 c_bar1 α_ν2 : ℝ}
    {j_ν : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {j_τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hjν : HypContactJNu Ω S₃ c_bar0 α_ν1 j_ν)
    (hjτ : HypContactJTau Ω S₃ c_bar1 α_ν2 j_τ) :
    let μ₃ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃
    HypJ g ((c_bar0 + c_bar1 + 1) * max (√(μ₃.real Set.univ)) 1) (max α_ν1 α_ν2)
      (contactPotentialJ Ω S₃ ν (fun _ ↦ j_ν) (fun _ ↦ j_τ)) := by
  let μ₃ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃
  have _ : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  obtain ⟨hsplit_meas, hsplit_loc, hsplit_gr, hsplit0⟩ :=
    splitContactIntegrand_props S₃ hν_meas hν_unit hjν hjτ
  have hsplit_rm : ∀ᵐ x ∂μ₃, ∀ s₁ s₂ : EuclideanSpace ℝ (Fin d),
      clarkeDirDeriv (fun v ↦ j_ν x (normalComp (ν x) v) + j_τ x (tangentialComp (ν x) v))
        s₁ (s₂ - s₁) +
      clarkeDirDeriv (fun v ↦ j_ν x (normalComp (ν x) v) + j_τ x (tangentialComp (ν x) v))
        s₂ (s₁ - s₂) ≤
        max α_ν1 α_ν2 * ‖s₁ - s₂‖ ^ 2 := by
    filter_upwards [hν_unit, hjν.2.2.2.1, hjτ.2.2.2.1, hjν.2.2.2.2.2.2, hjτ.2.2.2.2.2.2]
      with x hνx hxν_l hxτ_l hxν_r hxτ_r s₁ s₂
    exact relaxedMonotone_splitContactIntegrand hνx hxν_l hxτ_l hxν_r hxτ_r s₁ s₂
  have hc0 := hjν.1
  have hc1 := hjτ.1
  refine (hypJ_iff g).mpr ⟨by positivity, lt_of_lt_of_le hjν.2.1 (le_max_left α_ν1 α_ν2),
    ?_, ?_, ?_, ?_⟩
  · intro w
    have hconst : (fun t ↦ contactPotentialJ Ω S₃ ν (fun _ ↦ j_ν) (fun _ ↦ j_τ) t w) =
        fun _ ↦ ∫ x, (j_ν x (normalComp (ν x) (w x)) + j_τ x (tangentialComp (ν x) (w x)))
          ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃) :=
      funext fun t ↦ contactPotentialJ_def Ω S₃ ν (fun _ ↦ j_ν) (fun _ ↦ j_τ) t w
    rw [hconst]
    exact continuousOn_const
  · intro _ _
    rw [contactPotentialJ_eq_integralFunctional]
    exact locallyLipschitzOn_integralFunctional hsplit_meas hsplit_loc
      (add_nonneg hc0 hc1) hsplit_gr hsplit0
  · intro _ _ w θ hθ
    rw [contactPotentialJ_eq_integralFunctional] at hθ
    have hb := norm_le_linear_of_mem_clarkeSubdiff_integralFunctional hsplit_meas hsplit_loc
      (add_nonneg hc0 hc1) hsplit_gr hsplit0 hθ
    rw [add_comm 1 ‖w‖] at hb
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · intro _ _ w₁ w₂ θ₁ hθ₁ θ₂ hθ₂
    rw [contactPotentialJ_eq_integralFunctional] at hθ₁ hθ₂
    exact relaxedMonotone_clarkeSubdiff_integralFunctional hsplit_meas hsplit_loc
      (add_nonneg hc0 hc1) hsplit_gr hsplit0 hsplit_rm hθ₁ hθ₂

/-- **Verification of `(HO)` from `\bm{H}(0)` (Section 5, lines 764–768, 829)**. -/
theorem hypO_of_hypContactSmallness (g : ImpulseGrid m) (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ S₃ : Set (EuclideanSpace ℝ (Fin d)))
    {κ M₁ m_A α_ν1 α_ν2 c₀ m_g : ℝ}
    (hκ0 : 0 < κ) (hM₁ : 0 < M₁) (hα₁ : 0 < α_ν1) (hα₂ : 0 < α_ν2) (hm_g : 0 < m_g)
    (hc₀_trace : ‖contactTraceLpL hd hΩ S₁ S₃‖ ≤ c₀)
    (hc₀_mg : m_g ≤ c₀)
    (h0 : HypContactSmallness g κ M₁ m_A α_ν1 α_ν2 c₀) :
    HypO g κ M₁ m_A (max α_ν1 α_ν2) m_g (contactTraceLpL hd hΩ S₁ S₃) := by
  have hc₀_nn : 0 ≤ c₀ := hm_g.le.trans hc₀_mg
  have hcJ_le : max α_ν1 α_ν2 ≤ α_ν1 + α_ν2 :=
    max_le (le_add_of_nonneg_right hα₂.le) (le_add_of_nonneg_left hα₁.le)
  have hN_sq : ‖contactTraceLpL hd hΩ S₁ S₃‖ ^ 2 ≤ c₀ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hc₀_trace 2
  have hprod_le : max α_ν1 α_ν2 * ‖contactTraceLpL hd hΩ S₁ S₃‖ ^ 2 ≤
      (α_ν1 + α_ν2) * c₀ ^ 2 :=
    mul_le_mul hcJ_le hN_sq (sq_nonneg _) (by linarith)
  refine (hypO_iff g).mpr ⟨hprod_le.trans_lt h0.1, ?_⟩
  have hden_pos : 0 < κ * (m_A - (α_ν1 + α_ν2) * c₀ ^ 2) * Real.Gamma κ :=
    mul_pos (mul_pos hκ0 (sub_pos.mpr h0.1)) (Real.Gamma_pos_of_pos hκ0)
  have hden_le : κ * (m_A - (α_ν1 + α_ν2) * c₀ ^ 2) * Real.Gamma κ ≤
      κ * (m_A - max α_ν1 α_ν2 * ‖contactTraceLpL hd hΩ S₁ S₃‖ ^ 2) * Real.Gamma κ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hprod_le m_A) hκ0.le)
      (Real.Gamma_pos_of_pos hκ0).le
  have hnum_le : g.T ^ κ * M₁ * m_g ≤ g.T ^ κ * M₁ * c₀ :=
    mul_le_mul_of_nonneg_left hc₀_mg (mul_nonneg (Real.rpow_nonneg g.pos_T.le κ) hM₁.le)
  exact (div_le_div₀ (mul_nonneg (mul_nonneg (Real.rpow_nonneg g.pos_T.le κ) hM₁.le) hc₀_nn)
    hnum_le hden_pos hden_le).trans_lt h0.2

/-- **Verification of `(HO^*)` from `\bm{H}(0^*)` (Subsection 5.2, lines 864–868, 884)**. -/
theorem hypOStar_of_hypContactSmallnessStar (g : ImpulseGrid m) (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ S₃ : Set (EuclideanSpace ℝ (Fin d)))
    {κ M₁ m_A c₀ m_g : ℝ} {α_ν1δ α_ν2δ : ℝ → ℝ}
    (hκ0 : 0 < κ) (hM₁ : 0 < M₁)
    (hα₁ : ∀ δ > 0, 0 < α_ν1δ δ) (hα₂ : ∀ δ > 0, 0 < α_ν2δ δ) (hm_g : 0 < m_g)
    (hc₀_trace : ‖contactTraceLpL hd hΩ S₁ S₃‖ ≤ c₀)
    (hc₀_mg : m_g ≤ c₀)
    (h0Star : HypContactSmallnessStar g κ M₁ m_A α_ν1δ α_ν2δ c₀) :
    HypOStar g κ M₁ m_A m_g (fun δ ↦ max (α_ν1δ δ) (α_ν2δ δ))
      (contactTraceLpL hd hΩ S₁ S₃) := by
  obtain ⟨m_A0, hm_A0_pos, hm_A0_lt, hδ_bound⟩ := h0Star
  refine (hypOStar_iff g).mpr ⟨m_A0, hm_A0_pos, hm_A0_lt, fun δ hδ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hδ_bound δ hδ
  have hcJ_le : max (α_ν1δ δ) (α_ν2δ δ) ≤ α_ν1δ δ + α_ν2δ δ :=
    max_le (le_add_of_nonneg_right (hα₂ δ hδ).le) (le_add_of_nonneg_left (hα₁ δ hδ).le)
  have hN_sq : ‖contactTraceLpL hd hΩ S₁ S₃‖ ^ 2 ≤ c₀ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hc₀_trace 2
  have hprod_le : max (α_ν1δ δ) (α_ν2δ δ) * ‖contactTraceLpL hd hΩ S₁ S₃‖ ^ 2 ≤
      (α_ν1δ δ + α_ν2δ δ) * c₀ ^ 2 :=
    mul_le_mul hcJ_le hN_sq (sq_nonneg _) (by have := hα₁ δ hδ; have := hα₂ δ hδ; linarith)
  exact ⟨hprod_le.trans_lt h1,
    ((hypO_iff g).mp
      (hypO_of_hypContactSmallness g hd hΩ S₁ S₃ hκ0 hM₁ (hα₁ δ hδ) (hα₂ δ hδ) hm_g
        hc₀_trace hc₀_mg ⟨h1.trans hm_A0_lt, h2⟩)).2⟩

end ContactHypothesisVerification

/-! ### 4. Theorem 5.1 (`\label{hvinqdl}`) — Existence and Uniqueness for the Contact Problem -/

section ContactTheorem51

variable {d m : ℕ}

private lemma hilbert_surjective_inclusionInDoubleDual {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let toDual := (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv
  refine ⟨toDual.symm (Φ.comp toDual.toContinuousLinearMap), ContinuousLinearMap.ext fun φ ↦ ?_⟩
  have hφ : toDual (toDual.symm φ) = φ := toDual.apply_symm_apply φ
  calc NormedSpace.inclusionInDoubleDual ℝ H
        (toDual.symm (Φ.comp toDual.toContinuousLinearMap)) φ
      = φ (toDual.symm (Φ.comp toDual.toContinuousLinearMap)) := rfl
    _ = toDual (toDual.symm φ) (toDual.symm (Φ.comp toDual.toContinuousLinearMap)) := by rw [hφ]
    _ = ⟪toDual.symm φ, toDual.symm (Φ.comp toDual.toContinuousLinearMap)⟫_ℝ := rfl
    _ = ⟪toDual.symm (Φ.comp toDual.toContinuousLinearMap), toDual.symm φ⟫_ℝ :=
        real_inner_comm _ _
    _ = toDual (toDual.symm (Φ.comp toDual.toContinuousLinearMap)) (toDual.symm φ) := rfl
    _ = (Φ.comp toDual.toContinuousLinearMap) (toDual.symm φ) := by rw [toDual.apply_symm_apply]
    _ = Φ (toDual (toDual.symm φ)) := rfl
    _ = Φ φ := by rw [hφ]

/-- **Theorem 5.1 (`\label{hvinqdl}`, lines 814–830, abstract formulation Problem 5.3)**:
under `\bm{H}(\mathbb{A})`, `\bm{H}(F)`, `\bm{H}(I)`, `\bm{H}(j_{\nu})`, `\bm{H}(j_{\tau})`,
`\bm{H}(\bm{f})`, and `\bm{H}(0)`, Problem 5.3 (`\label{p4}`) admits a unique solution
`(f₂, u) ∈ ℐ𝒞([0, T]; L²(Σ₂; ℝ^d)) × ℐ𝒞([0, T]; 𝒱)`. -/
theorem existsUnique_contact_abstract (g : ImpulseGrid m) (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hν_unit : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      ‖ν x‖ = 1)
    {κ p M₁ L_𝔸 m_𝔸 C_korn c_bar0 α_ν1 c_bar1 α_ν2 c₀ : ℝ}
    {φ : ℝ → ℝ}
    {Θ : Fin m → BoundaryL2Vec Ω S₂ → BoundaryL2Vec Ω S₂}
    {F_op : ℝ → BoundaryL2Vec Ω S₂ → ContactDisplacementSpace hd hΩ S₁ → BoundaryL2Vec Ω S₂}
    {𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d}
    {j_ν : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {j_τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f₀ : ℝ → VolumeL2Vec Ω}
    (h𝔸 : HypElasticity Ω L_𝔸 m_𝔸 𝔸)
    (hC_korn : 0 < C_korn)
    (hkorn : ∀ u : ContactDisplacementSpace hd hΩ S₁,
      C_korn * ‖u‖ ^ 2 ≤ ‖contactStrainL hd hΩ S₁ u‖ ^ 2)
    (hF : HypContactF g hd hΩ S₁ S₂ κ p M₁ φ F_op)
    (hjν : HypContactJNu Ω S₃ c_bar0 α_ν1 j_ν)
    (hjτ : HypContactJTau Ω S₃ c_bar1 α_ν2 j_τ)
    (hf₀ : HypContactBodyForce g f₀)
    (hc₀_pos : 0 < c₀)
    (hc₀_trace : ‖contactTraceLpL hd hΩ S₁ S₃‖ ≤ c₀)
    (hc₀_trac : ‖tractionTraceL hd hΩ S₁ S₂‖ ≤ c₀)
    (h0 : HypContactSmallness g κ M₁ (m_𝔸 * C_korn) α_ν1 α_ν2 c₀)
    (f₂₀ : BoundaryL2Vec Ω S₂) :
    ∃! sol : ImpulsiveCont g (BoundaryL2Vec Ω S₂) ×
        ImpulsiveCont g (ContactDisplacementSpace hd hΩ S₁),
      IsAbstractContactSolution hd hΩ S₁ S₂ S₃ ν κ f₂₀ Θ F_op
        (fun _ ↦ contactElasticOp hd hΩ S₁ 𝔸) (fun _ ↦ j_ν) (fun _ ↦ j_τ) f₀ sol.1 sol.2 := by
  obtain ⟨hκ_pos, hκ_lt, _, hM₁_pos, _, _, _, _, _⟩ := (hypf_iff g).mp hF
  simp only [isAbstractContactSolution_iff]
  exact existsUnique_fidhvi_diff_of_impulsiveLoad hilbert_surjective_inclusionInDoubleDual
    hilbert_surjective_inclusionInDoubleDual
    (hypA_contactElasticOp g hd hΩ S₁ h𝔸 hC_korn hkorn) hF
    (hypN_contactTraceLpL hd hΩ S₁ S₃)
    (hypJ_contactPotentialJ g hΩ S₃ hν_meas hν_unit hjν hjτ)
    hc₀_pos
    (isImpulsiveCont_contactLoadOp g hd hΩ S₁ S₂ hf₀)
    (fun t _ f₂₁ f₂₂ ↦ norm_sub_contactLoadOp_le hd hΩ S₁ S₂ f₀ t hc₀_trac f₂₁ f₂₂)
    (hypO_of_hypContactSmallness g hd hΩ S₁ S₃ (hκ_pos.trans hκ_lt) hM₁_pos
      hjν.2.1 hjτ.2.1 hc₀_pos hc₀_trace le_rfl h0)
    Θ f₂₀

/-- **Theorem 5.1 (`\label{hvinqdl}`, variational-hemivariational formulation Problem 5.2)**:
under `\bm{H}(\mathbb{A})`, `\bm{H}(F)`, `\bm{H}(I)`, `\bm{H}(j_{\nu})`, `\bm{H}(j_{\tau})`,
`\bm{H}(\bm{f})`, and `\bm{H}(0)`, Problem 5.2 (`\label{p3}`) admits a unique solution
`(f₂, u) ∈ ℐ𝒞([0, T]; L²(Σ₂; ℝ^d)) × ℐ𝒞([0, T]; 𝒱)`. -/
theorem existsUnique_contact_variational (g : ImpulseGrid m) (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hν_unit : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      ‖ν x‖ = 1)
    {κ p M₁ L_𝔸 m_𝔸 C_korn c_bar0 α_ν1 c_bar1 α_ν2 c₀ : ℝ}
    {φ : ℝ → ℝ}
    {Θ : Fin m → BoundaryL2Vec Ω S₂ → BoundaryL2Vec Ω S₂}
    {F_op : ℝ → BoundaryL2Vec Ω S₂ → ContactDisplacementSpace hd hΩ S₁ → BoundaryL2Vec Ω S₂}
    {𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d}
    {j_ν : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {j_τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f₀ : ℝ → VolumeL2Vec Ω}
    (h𝔸 : HypElasticity Ω L_𝔸 m_𝔸 𝔸)
    (hC_korn : 0 < C_korn)
    (hkorn : ∀ u : ContactDisplacementSpace hd hΩ S₁,
      C_korn * ‖u‖ ^ 2 ≤ ‖contactStrainL hd hΩ S₁ u‖ ^ 2)
    (hF : HypContactF g hd hΩ S₁ S₂ κ p M₁ φ F_op)
    (hjν : HypContactJNu Ω S₃ c_bar0 α_ν1 j_ν)
    (hjτ : HypContactJTau Ω S₃ c_bar1 α_ν2 j_τ)
    (hf₀ : HypContactBodyForce g f₀)
    (hc₀_pos : 0 < c₀)
    (hc₀_trace : ‖contactTraceLpL hd hΩ S₁ S₃‖ ≤ c₀)
    (hc₀_trac : ‖tractionTraceL hd hΩ S₁ S₂‖ ≤ c₀)
    (h0 : HypContactSmallness g κ M₁ (m_𝔸 * C_korn) α_ν1 α_ν2 c₀)
    (f₂₀ : BoundaryL2Vec Ω S₂) :
    ∃! sol : ImpulsiveCont g (BoundaryL2Vec Ω S₂) ×
        ImpulsiveCont g (ContactDisplacementSpace hd hΩ S₁),
      IsVariationalContactSolution hd hΩ S₁ S₂ S₃ ν κ f₂₀ Θ F_op 𝔸 f₀
        (fun _ ↦ j_ν) (fun _ ↦ j_τ) sol.1 sol.2 := by
  have hfin : IsFiniteMeasure
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃) := by
    have _ : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
    infer_instance
  have hequiv : ∀ sol : ImpulsiveCont g (BoundaryL2Vec Ω S₂) ×
      ImpulsiveCont g (ContactDisplacementSpace hd hΩ S₁),
      IsVariationalContactSolution hd hΩ S₁ S₂ S₃ ν κ f₂₀ Θ F_op 𝔸 f₀
        (fun _ ↦ j_ν) (fun _ ↦ j_τ) sol.1 sol.2 ↔
      IsAbstractContactSolution hd hΩ S₁ S₂ S₃ ν κ f₂₀ Θ F_op
        (fun _ ↦ contactElasticOp hd hΩ S₁ 𝔸) (fun _ ↦ j_ν) (fun _ ↦ j_τ) f₀ sol.1 sol.2 :=
    fun sol ↦ isVariationalContactSolution_iff_isAbstractContactSolution hd hΩ
      (fun _ _ u v ↦ (contactElasticOp_apply hd hΩ S₁ h𝔸 u v).trans
        (elasticForm_def hd hΩ S₁ 𝔸 u v).symm)
      hfin hν_meas hν_unit
      hjν.1 hjτ.1 (fun _ _ ↦ hjν.2.2.1) (fun _ _ ↦ hjν.2.2.2.1) (fun _ _ ↦ hjν.2.2.2.2.1)
      (fun _ _ ↦ hjν.2.2.2.2.2.1) (fun _ _ ↦ hjν.2.2.2.2.2.2)
      (fun _ _ ↦ hjτ.2.2.1) (fun _ _ ↦ hjτ.2.2.2.1) (fun _ _ ↦ hjτ.2.2.2.2.1)
      (fun _ _ ↦ hjτ.2.2.2.2.2.1) (fun _ _ ↦ hjτ.2.2.2.2.2.2) sol.1 sol.2
  obtain ⟨sol, hsol, huniq⟩ := existsUnique_contact_abstract g hd hΩ hν_meas hν_unit h𝔸
    hC_korn hkorn hF hjν hjτ hf₀ hc₀_pos hc₀_trace hc₀_trac h0 f₂₀
  exact ⟨sol, (hequiv sol).mpr hsol, fun sol' hsol' ↦ huniq sol' ((hequiv sol').mp hsol')⟩

end ContactTheorem51

/-! ### 5. Problem 5.4 (`\label{p5}`) and Theorem 5.2 (`\label{hv+q5dl,e4v.cd070a}`) -/

section ContactTheorem52

variable {d m : ℕ}

/-- **Problem 5.4 (`\label{p5}`, lines 842–852)**: perturbed abstract operator formulation of the
contact problem with perturbed contact/friction potentials `(j_{νδ}, j_{τδ})`. -/
def IsPerturbedAbstractContactSolution (g : ImpulseGrid m) (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (κ : ℝ) (f₂₀ : BoundaryL2Vec Ω S₂)
    (Θ : Fin m → BoundaryL2Vec Ω S₂ → BoundaryL2Vec Ω S₂)
    (F_op : ℝ → BoundaryL2Vec Ω S₂ → ContactDisplacementSpace hd hΩ S₁ → BoundaryL2Vec Ω S₂)
    (𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d)
    (j_νδ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (j_τδ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f₀ : ℝ → VolumeL2Vec Ω)
    (f₂δ : ImpulsiveCont g (BoundaryL2Vec Ω S₂))
    (uδ : ImpulsiveCont g (ContactDisplacementSpace hd hΩ S₁)) : Prop :=
  IsAbstractContactSolution hd hΩ S₁ S₂ S₃ ν κ f₂₀ Θ F_op
    (fun _ ↦ contactElasticOp hd hΩ S₁ 𝔸) (fun _ ↦ j_νδ) (fun _ ↦ j_τδ) f₀ f₂δ uδ

@[simp] theorem isPerturbedAbstractContactSolution_iff (g : ImpulseGrid m) (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {κ : ℝ} {f₂₀ : BoundaryL2Vec Ω S₂}
    {Θ : Fin m → BoundaryL2Vec Ω S₂ → BoundaryL2Vec Ω S₂}
    {F_op : ℝ → BoundaryL2Vec Ω S₂ → ContactDisplacementSpace hd hΩ S₁ → BoundaryL2Vec Ω S₂}
    {𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d}
    {j_νδ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {j_τδ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f₀ : ℝ → VolumeL2Vec Ω}
    {f₂δ : ImpulsiveCont g (BoundaryL2Vec Ω S₂)}
    {uδ : ImpulsiveCont g (ContactDisplacementSpace hd hΩ S₁)} :
    IsPerturbedAbstractContactSolution g hd hΩ S₁ S₂ S₃ ν κ f₂₀ Θ F_op 𝔸 j_νδ j_τδ f₀ f₂δ uδ ↔
      IsAbstractContactSolution hd hΩ S₁ S₂ S₃ ν κ f₂₀ Θ F_op
        (fun _ ↦ contactElasticOp hd hΩ S₁ 𝔸) (fun _ ↦ j_νδ) (fun _ ↦ j_τδ) f₀ f₂δ uδ :=
  Iff.rfl

/-- **Theorem 5.2(a) (`\label{hv+q5dl}`, lines 871–875)**: for each `δ > 0`, Problem 5.4
(`\label{p5}`) admits a unique solution `(f_{2δ}, u_δ)`. -/
theorem existsUnique_perturbed_contact_abstract (g : ImpulseGrid m) (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hν_unit : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      ‖ν x‖ = 1)
    {κ p M₁ L_𝔸 m_𝔸 C_korn c₀ : ℝ}
    {c_bar0δ α_ν1δ c_bar1δ α_ν2δ : ℝ → ℝ}
    {φ : ℝ → ℝ}
    {Θ : Fin m → BoundaryL2Vec Ω S₂ → BoundaryL2Vec Ω S₂}
    {F_op : ℝ → BoundaryL2Vec Ω S₂ → ContactDisplacementSpace hd hΩ S₁ → BoundaryL2Vec Ω S₂}
    {𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d}
    {j_νδ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {j_τδ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f₀ : ℝ → VolumeL2Vec Ω}
    (h𝔸 : HypElasticity Ω L_𝔸 m_𝔸 𝔸)
    (hC_korn : 0 < C_korn)
    (hkorn : ∀ u : ContactDisplacementSpace hd hΩ S₁,
      C_korn * ‖u‖ ^ 2 ≤ ‖contactStrainL hd hΩ S₁ u‖ ^ 2)
    (hF : HypContactF g hd hΩ S₁ S₂ κ p M₁ φ F_op)
    (hjνδ : ∀ δ > 0, HypContactJNu Ω S₃ (c_bar0δ δ) (α_ν1δ δ) (j_νδ δ))
    (hjτδ : ∀ δ > 0, HypContactJTau Ω S₃ (c_bar1δ δ) (α_ν2δ δ) (j_τδ δ))
    (hf₀ : HypContactBodyForce g f₀)
    (hc₀_pos : 0 < c₀)
    (hc₀_trace : ‖contactTraceLpL hd hΩ S₁ S₃‖ ≤ c₀)
    (hc₀_trac : ‖tractionTraceL hd hΩ S₁ S₂‖ ≤ c₀)
    (h0Star : HypContactSmallnessStar g κ M₁ (m_𝔸 * C_korn) α_ν1δ α_ν2δ c₀)
    (f₂₀ : BoundaryL2Vec Ω S₂) {δ : ℝ} (hδ : 0 < δ) :
    ∃! sol : ImpulsiveCont g (BoundaryL2Vec Ω S₂) ×
        ImpulsiveCont g (ContactDisplacementSpace hd hΩ S₁),
      IsPerturbedAbstractContactSolution g hd hΩ S₁ S₂ S₃ ν κ f₂₀ Θ F_op 𝔸
        (j_νδ δ) (j_τδ δ) f₀ sol.1 sol.2 := by
  obtain ⟨m_A0, _, hm_A0_lt, hδ_bound⟩ := h0Star
  obtain ⟨h1, h2⟩ := hδ_bound δ hδ
  exact existsUnique_contact_abstract g hd hΩ hν_meas hν_unit h𝔸 hC_korn hkorn hF
    (hjνδ δ hδ) (hjτδ δ hδ) hf₀ hc₀_pos hc₀_trace hc₀_trac ⟨h1.trans hm_A0_lt, h2⟩ f₂₀

/-- **Theorem 5.2(b) (`\label{hv+q5dl,e4v.cd070a}`, lines 875–890)**: as `δ → 0⁺`, the
solutions `(f_{2δ}, u_δ)` of Problem 5.4 (`\label{p5}`) converge to the solution `(f₂, u)` of
Problem 5.3 (`\label{p4}`) uniformly in `ImpulsiveCont` norm and pointwise on `[0, T]`. -/
theorem converges_perturbed_contact_abstract (g : ImpulseGrid m) (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hν_unit : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      ‖ν x‖ = 1)
    {κ p M₁ L_𝔸 m_𝔸 C_korn c_bar0 α_ν1 c_bar1 α_ν2 c₀ : ℝ}
    {c_bar0δ α_ν1δ c_bar1δ α_ν2δ : ℝ → ℝ}
    {φ : ℝ → ℝ} {l : Fin m → ℝ}
    {Θ : Fin m → BoundaryL2Vec Ω S₂ → BoundaryL2Vec Ω S₂}
    {F_op : ℝ → BoundaryL2Vec Ω S₂ → ContactDisplacementSpace hd hΩ S₁ → BoundaryL2Vec Ω S₂}
    {𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d}
    {j_ν : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {j_τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {j_νδ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {j_τδ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f₀ : ℝ → VolumeL2Vec Ω} {f₂₀ : BoundaryL2Vec Ω S₂}
    (h𝔸 : HypElasticity Ω L_𝔸 m_𝔸 𝔸)
    (hC_korn : 0 < C_korn)
    (hkorn : ∀ u : ContactDisplacementSpace hd hΩ S₁,
      C_korn * ‖u‖ ^ 2 ≤ ‖contactStrainL hd hΩ S₁ u‖ ^ 2)
    (hF : HypContactF g hd hΩ S₁ S₂ κ p M₁ φ F_op)
    (hI : HypContactI Ω S₂ l Θ)
    (hjν : HypContactJNu Ω S₃ c_bar0 α_ν1 j_ν)
    (hjτ : HypContactJTau Ω S₃ c_bar1 α_ν2 j_τ)
    (hjνδ : ∀ δ > 0, HypContactJNu Ω S₃ (c_bar0δ δ) (α_ν1δ δ) (j_νδ δ))
    (hjτδ : ∀ δ > 0, HypContactJTau Ω S₃ (c_bar1δ δ) (α_ν2δ δ) (j_τδ δ))
    (hf₀ : HypContactBodyForce g f₀)
    (hc₀_pos : 0 < c₀)
    (hc₀_trace : ‖contactTraceLpL hd hΩ S₁ S₃‖ ≤ c₀)
    (hc₀_trac : ‖tractionTraceL hd hΩ S₁ S₂‖ ≤ c₀)
    (h0 : HypContactSmallness g κ M₁ (m_𝔸 * C_korn) α_ν1 α_ν2 c₀)
    (hJStar : HypContactJStar Ω S₃ j_ν j_τ j_νδ j_τδ)
    (h0Star : HypContactSmallnessStar g κ M₁ (m_𝔸 * C_korn) α_ν1δ α_ν2δ c₀)
    {f₂ : ImpulsiveCont g (BoundaryL2Vec Ω S₂)}
    {u : ImpulsiveCont g (ContactDisplacementSpace hd hΩ S₁)}
    {f₂δ : ℝ → ImpulsiveCont g (BoundaryL2Vec Ω S₂)}
    {uδ : ℝ → ImpulsiveCont g (ContactDisplacementSpace hd hΩ S₁)}
    (hsol : IsAbstractContactSolution hd hΩ S₁ S₂ S₃ ν κ f₂₀ Θ F_op
      (fun _ ↦ contactElasticOp hd hΩ S₁ 𝔸) (fun _ ↦ j_ν) (fun _ ↦ j_τ) f₀ f₂ u)
    (hsol_δ : ∀ δ > 0, IsPerturbedAbstractContactSolution g hd hΩ S₁ S₂ S₃ ν κ f₂₀ Θ F_op 𝔸
      (j_νδ δ) (j_τδ δ) f₀ (f₂δ δ) (uδ δ)) :
    (Tendsto (fun δ ↦ ‖f₂δ δ - f₂‖) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun δ ↦ ‖uδ δ - u‖) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ t ∈ Icc 0 g.T,
      Tendsto (fun δ ↦ f₂δ δ t) (𝓝[>] 0) (𝓝 (f₂ t)) ∧
      Tendsto (fun δ ↦ uδ δ t) (𝓝[>] 0) (𝓝 (u t)) := by
  let μ₃ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃
  have _ : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  have hF_hypf : Hypf g κ p M₁ φ F_op := (hypContactF_iff g hd hΩ).mp hF
  obtain ⟨hp_pos, hp_lt_κ, hκ_lt_one, hM₁_pos, _, _, _, _, _⟩ := (hypf_iff g).mp hF_hypf
  let N := contactTraceLpL hd hΩ S₁ S₃
  let A_op := fun _ : ℝ ↦ contactElasticOp hd hΩ S₁ 𝔸
  let gOp := contactLoadOp hd hΩ S₁ S₂ f₀
  let J := contactPotentialJ Ω S₃ ν (fun _ ↦ j_ν) (fun _ ↦ j_τ)
  let Jδ : ℝ → ℝ → Lp (EuclideanSpace ℝ (Fin d)) 2 μ₃ → ℝ :=
    fun δ ↦ contactPotentialJ Ω S₃ ν (fun _ ↦ j_νδ δ) (fun _ ↦ j_τδ δ)
  have hA := hypA_contactElasticOp g hd hΩ S₁ h𝔸 hC_korn hkorn
  have hJ := hypJ_contactPotentialJ g hΩ S₃ hν_meas hν_unit hjν hjτ
  have hO := hypO_of_hypContactSmallness g hd hΩ S₁ S₃ (hp_pos.trans hp_lt_κ) hM₁_pos
    hjν.2.1 hjτ.2.1 hc₀_pos hc₀_trace le_rfl h0
  have hOStar := hypOStar_of_hypContactSmallnessStar g hd hΩ S₁ S₃ (hp_pos.trans hp_lt_κ)
    hM₁_pos (fun δ hδ ↦ (hjνδ δ hδ).2.1) (fun δ hδ ↦ (hjτδ δ hδ).2.1)
    hc₀_pos hc₀_trace le_rfl h0Star
  obtain ⟨V_bar, hV_nn, hpert_ν, hpert_τ, hV_tendsto⟩ := hJStar
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hV_tendsto 1 zero_lt_one
  have hV_le_one : ∀ {δ : ℝ}, 0 < δ → δ < δ₀ → V_bar δ ≤ 1 := fun {δ} hδ1 hδ2 ↦ by
    have hdist : dist (V_bar δ) 0 < 1 := hδ₀_lt hδ1 (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ1]; exact hδ2)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hV_nn δ hδ1)] at hdist
    exact hdist.le
  let δ' : ℝ → ℝ := fun δ ↦ min δ (δ₀ / 2)
  have hδ'_pos : ∀ {δ : ℝ}, 0 < δ → 0 < δ' δ := fun {δ} hδ ↦ lt_min hδ (half_pos hδ₀_pos)
  have hδ'_lt : ∀ {δ : ℝ}, δ' δ < δ₀ := fun {δ} ↦
    (min_le_right δ (δ₀ / 2)).trans_lt (half_lt_self hδ₀_pos)
  have hδ'_eq : ∀ {δ : ℝ}, δ < δ₀ / 2 → δ' δ = δ := fun {δ} hlt ↦ min_eq_left hlt.le
  let m_J_sup : ℝ := (c_bar0 + c_bar1 + 3) * max (√(μ₃.real Set.univ)) 1
  have hm_sup_nn : 0 ≤ m_J_sup := by have := hjν.1; have := hjτ.1; positivity
  have hJδ_trunc_hyp : ∀ δ > 0,
      HypJ g m_J_sup (max (α_ν1δ (δ' δ)) (α_ν2δ (δ' δ))) (Jδ (δ' δ)) := by
    intro δ hδ
    have hV1 := hV_le_one (hδ'_pos hδ) hδ'_lt
    have hjνδ' : HypContactJNu Ω S₃ (c_bar0 + 1) (α_ν1δ (δ' δ)) (j_νδ (δ' δ)) := by
      refine ⟨by linarith [hjν.1], (hjνδ (δ' δ) (hδ'_pos hδ)).2.1,
        (hjνδ (δ' δ) (hδ'_pos hδ)).2.2.1, (hjνδ (δ' δ) (hδ'_pos hδ)).2.2.2.1, ?_,
        (hjνδ (δ' δ) (hδ'_pos hδ)).2.2.2.2.2.1, (hjνδ (δ' δ) (hδ'_pos hδ)).2.2.2.2.2.2⟩
      filter_upwards [hjν.2.2.2.1, hjν.2.2.2.2.1, hpert_ν (δ' δ) (hδ'_pos hδ)]
        with x hx_loc hx_gr hx_p r ξδ hξδ
      obtain ⟨ξ, hξ⟩ := nonempty_clarkeSubdiff isOpen_univ hx_loc (mem_univ r)
      have htri : ‖ξδ‖ ≤ ‖ξ‖ + ‖ξ - ξδ‖ := by
        have h1 := norm_add_le ξ (ξδ - ξ); rw [add_sub_cancel, norm_sub_rev] at h1; exact h1
      have habs_le : |r| ≤ 1 + |r| := le_add_of_nonneg_left zero_le_one
      calc ‖ξδ‖ ≤ c_bar0 * (1 + |r|) + V_bar (δ' δ) * |r| :=
            htri.trans (add_le_add (hx_gr r ξ hξ) (hx_p r ξ hξ ξδ hξδ))
        _ ≤ c_bar0 * (1 + |r|) + 1 * (1 + |r|) :=
            add_le_add le_rfl (mul_le_mul hV1 habs_le (abs_nonneg r) zero_le_one)
        _ = (c_bar0 + 1) * (1 + |r|) := by ring
    have hjτδ' : HypContactJTau Ω S₃ (c_bar1 + 1) (α_ν2δ (δ' δ)) (j_τδ (δ' δ)) := by
      refine ⟨by linarith [hjτ.1], (hjτδ (δ' δ) (hδ'_pos hδ)).2.1,
        (hjτδ (δ' δ) (hδ'_pos hδ)).2.2.1, (hjτδ (δ' δ) (hδ'_pos hδ)).2.2.2.1, ?_,
        (hjτδ (δ' δ) (hδ'_pos hδ)).2.2.2.2.2.1, (hjτδ (δ' δ) (hδ'_pos hδ)).2.2.2.2.2.2⟩
      filter_upwards [hjτ.2.2.2.1, hjτ.2.2.2.2.1, hpert_τ (δ' δ) (hδ'_pos hδ)]
        with x hx_loc hx_gr hx_p b ξδ hξδ
      obtain ⟨ξ, hξ⟩ := nonempty_clarkeSubdiff isOpen_univ hx_loc (mem_univ b)
      have htri : ‖ξδ‖ ≤ ‖ξ‖ + ‖ξ - ξδ‖ := by
        have h1 := norm_add_le ξ (ξδ - ξ); rw [add_sub_cancel, norm_sub_rev] at h1; exact h1
      have hn_le : ‖b‖ ≤ 1 + ‖b‖ := le_add_of_nonneg_left zero_le_one
      calc ‖ξδ‖ ≤ c_bar1 * (1 + ‖b‖) + V_bar (δ' δ) * ‖b‖ :=
            htri.trans (add_le_add (hx_gr b ξ hξ) (hx_p b ξ hξ ξδ hξδ))
        _ ≤ c_bar1 * (1 + ‖b‖) + 1 * (1 + ‖b‖) :=
            add_le_add le_rfl (mul_le_mul hV1 hn_le (norm_nonneg b) zero_le_one)
        _ = (c_bar1 + 1) * (1 + ‖b‖) := by ring
    have hJδ_raw := hypJ_contactPotentialJ g hΩ S₃ hν_meas hν_unit hjνδ' hjτδ'
    have heq_m : (c_bar0 + 1 + (c_bar1 + 1) + 1) * max (√(μ₃.real Set.univ)) 1 = m_J_sup := by
      dsimp only [m_J_sup]; ring
    dsimp only at hJδ_raw
    rwa [heq_m] at hJδ_raw
  have hOStar_trunc : HypOStar g κ M₁ (m_𝔸 * C_korn)
      c₀ (fun δ ↦ max (α_ν1δ (δ' δ)) (α_ν2δ (δ' δ))) N := by
    obtain ⟨m_A0, hm_A0_pos, hm_A0_lt, hδ_star⟩ := (hypOStar_iff g).mp hOStar
    exact (hypOStar_iff g).mpr ⟨m_A0, hm_A0_pos, hm_A0_lt, fun δ hδ ↦ hδ_star (δ' δ) (hδ'_pos hδ)⟩
  obtain ⟨_, _, _, hJ_loc, _, _⟩ := (hypJ_iff g).mp hJ
  have hmild : IsFIDHVIMildSolution κ f₂₀ Θ F_op A_op N J gOp f₂ u :=
    (isFIDHVIDiffSolution_iff_isFIDHVIMildSolution (hp_pos.trans hp_lt_κ) hκ_lt_one
      (hF_hypf.isImpulsiveCont_comp f₂ u) hJ_loc).mp ((isAbstractContactSolution_iff hd hΩ).mp hsol)
  have hmild_δ : ∀ δ > 0,
      IsFIDHVIMildSolution κ f₂₀ Θ F_op A_op N (Jδ (δ' δ)) gOp
        (f₂δ (δ' δ)) (uδ (δ' δ)) := fun δ hδ ↦ by
    obtain ⟨_, _, _, hJδ_loc, _, _⟩ := (hypJ_iff g).mp (hJδ_trunc_hyp δ hδ)
    exact (isFIDHVIDiffSolution_iff_isFIDHVIMildSolution (hp_pos.trans hp_lt_κ) hκ_lt_one
      (hF_hypf.isImpulsiveCont_comp (f₂δ (δ' δ)) (uδ (δ' δ))) hJδ_loc).mp
      ((isAbstractContactSolution_iff hd hΩ).mp
        ((isPerturbedAbstractContactSolution_iff g hd hΩ).mp (hsol_δ (δ' δ) (hδ'_pos hδ))))
  have hV_trunc_tendsto : Tendsto (fun δ ↦ V_bar (δ' δ)) (𝓝[>] 0) (𝓝 0) := by
    refine hV_tendsto.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ₀_pos)] with δ hδ
    rw [hδ'_eq hδ.2]
  have hpert_trunc : ∀ δ > 0, ∀ t ∈ Icc 0 g.T,
      ∀ θ ∈ clarkeSubdiff (J t) (N (uδ (δ' δ) t)),
      ∀ θ_δ ∈ clarkeSubdiff (Jδ (δ' δ) t) (N (uδ (δ' δ) t)),
        ‖ContinuousLinearMap.precomp ℝ N θ - ContinuousLinearMap.precomp ℝ N θ_δ‖ ≤
          (√2 * ‖N‖ ^ 2) * ‖uδ (δ' δ) t‖ * V_bar (δ' δ) := by
    intro δ hδ t ht θ hθ θ_δ hθ_δ
    have hδp := hδ'_pos hδ
    obtain ⟨hsplit_meas, hsplit_loc, hsplit_gr, hsplit0⟩ :=
      splitContactIntegrand_props S₃ hν_meas hν_unit hjν hjτ
    obtain ⟨hsplitδ_meas, hsplitδ_loc, hsplitδ_gr, hsplitδ0⟩ :=
      splitContactIntegrand_props S₃ hν_meas hν_unit (hjνδ (δ' δ) hδp) (hjτδ (δ' δ) hδp)
    have hpt_pert : ∀ᵐ x ∂μ₃, ∀ v : EuclideanSpace ℝ (Fin d),
        ∀ ξ ∈ clarkeSubdiff
            (fun z ↦ j_ν x (normalComp (ν x) z) + j_τ x (tangentialComp (ν x) z)) v,
        ∀ ξ_δ ∈ clarkeSubdiff
            (fun z ↦ j_νδ (δ' δ) x (normalComp (ν x) z) +
              j_τδ (δ' δ) x (tangentialComp (ν x) z)) v,
          ‖ξ - ξ_δ‖ ≤ (√2 * V_bar (δ' δ)) * ‖v‖ := by
      filter_upwards [hν_unit, hjν.2.2.2.1, (hjνδ (δ' δ) hδp).2.2.2.1,
        hjτ.2.2.2.1, (hjτδ (δ' δ) hδp).2.2.2.1, hpert_ν (δ' δ) hδp, hpert_τ (δ' δ) hδp]
        with x hνx hxν hxνδ hxτ hxτδ hpν hpτ v ξ hξ ξ_δ hξ_δ
      exact norm_sub_le_of_mem_clarkeSubdiff_splitContactIntegrand hνx hxν hxνδ hxτ hxτδ
        (hV_nn (δ' δ) hδp) hpν hpτ hξ hξ_δ
    have hV_nonneg : 0 ≤ V_bar (δ' δ) := hV_nn (δ' δ) hδp
    dsimp only [J, Jδ] at hθ hθ_δ
    rw [contactPotentialJ_eq_integralFunctional] at hθ hθ_δ
    have hθ_bound : ‖θ - θ_δ‖ ≤ (√2 * V_bar (δ' δ)) * ‖N (uδ (δ' δ) t)‖ :=
      norm_sub_le_of_mem_clarkeSubdiff_integralFunctional_linear hsplit_meas hsplit_loc
        (add_nonneg hjν.1 hjτ.1) hsplit_gr hsplit0 hsplitδ_meas hsplitδ_loc
        (add_nonneg (hjνδ (δ' δ) hδp).1 (hjτδ (δ' δ) hδp).1) hsplitδ_gr hsplitδ0
        (by positivity) hpt_pert hθ hθ_δ
    calc ‖ContinuousLinearMap.precomp ℝ N θ - ContinuousLinearMap.precomp ℝ N θ_δ‖
        = ‖(θ - θ_δ).comp N‖ := rfl
      _ ≤ ‖θ - θ_δ‖ * ‖N‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ((√2 * V_bar (δ' δ)) * ‖N (uδ (δ' δ) t)‖) * ‖N‖ :=
          mul_le_mul_of_nonneg_right hθ_bound (norm_nonneg _)
      _ ≤ ((√2 * V_bar (δ' δ)) * (‖N‖ * ‖uδ (δ' δ) t‖)) * ‖N‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (N.le_opNorm (uδ (δ' δ) t)) (by positivity))
            (norm_nonneg _)
      _ = (√2 * ‖N‖ ^ 2) * ‖uδ (δ' δ) t‖ * V_bar (δ' δ) := by ring
  obtain ⟨⟨hf₂_unif, hu_unif⟩, hpt⟩ :=
    converges_perturbed_fidhvi_of_linear_trajectory_bound_impulsive
      hA hF_hypf ((hypContactI_iff).mp hI) hJ hJδ_trunc_hyp hm_sup_nn (fun _ _ ↦ le_rfl)
      hc₀_pos
      (isImpulsiveCont_contactLoadOp g hd hΩ S₁ S₂ hf₀ 0)
      (fun t _ f₂₁ f₂₂ ↦ norm_sub_contactLoadOp_le hd hΩ S₁ S₂ f₀ t hc₀_trac f₂₁ f₂₂)
      hO hOStar_trunc (by positivity) (fun δ hδ ↦ hV_nn (δ' δ) (hδ'_pos hδ))
      hV_trunc_tendsto hpert_trunc hmild hmild_δ
  refine ⟨⟨hf₂_unif.congr' ?_, hu_unif.congr' ?_⟩, fun t ht ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (half_pos hδ₀_pos)] with δ hδ
    rw [hδ'_eq hδ.2]
  · filter_upwards [Ioo_mem_nhdsGT (half_pos hδ₀_pos)] with δ hδ
    rw [hδ'_eq hδ.2]
  · obtain ⟨hf₂_t, hu_t⟩ := hpt t ht
    refine ⟨hf₂_t.congr' ?_, hu_t.congr' ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hδ₀_pos)] with δ hδ
      rw [hδ'_eq hδ.2]
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hδ₀_pos)] with δ hδ
      rw [hδ'_eq hδ.2]

end ContactTheorem52

end Papers.arxiv_2011_07789
