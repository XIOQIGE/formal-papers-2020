module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Dvorkin, Ferdinando Fioretto,
   Pascal Van Hentenryck, Pierre Pinson, Jalal Kazempour, "Differentially Private Optimal Power
   Flow for Distribution Grids", arXiv:2004.03921, https://arxiv.org/abs/2004.03921v2. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.WeightedGaussianMechanism
public import Papers.arxiv_2004_03921.FlowSensitivity
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Differential Privacy Guarantees and Output Perturbation Comparison

Customer-privacy formalization, domain-restricted weighted Gaussian mechanisms, a 3-bus joint-flow
rank-deficiency counterexample to arbitrary-recourse joint `ℝ^n` release privacy, sharp
chance-constrained OPF differential privacy guarantees (per-line marginal, 2-bus feasible-domain
privacy with explicit non-vacuity, and arbitrary-tree `localPolicy` joint release), and
output-perturbation boundary infeasibility from `arXiv:2004.03921v2`.

## Main declarations
- **Privacy & Gaussian mechanism**: `ProtectsCustomerPrivacy`, `IsWeightedDifferentiallyPrivateOn`,
  `ProtectsCustomerPrivacyOn`, `isWeightedDifferentiallyPrivate_iff_measureReal_le`,
  `isWeightedDifferentiallyPrivateOn_iff_measureReal_le`, `weightedL2Sensitivity`,
  `HasWeightedL2Sensitivity`, `HasWeightedL2SensitivityOn`, `weightedL2SensitivityOn`,
  `isWeightedDifferentiallyPrivate_gaussianMechanism_of_hasSensitivity`,
  `isWeightedDifferentiallyPrivate_gaussianMechanism_of_sSup`,
  `isWeightedDifferentiallyPrivateOn_gaussianMechanism_of_hasSensitivity`,
  `isWeightedDifferentiallyPrivateOn_gaussianMechanism_of_sSup`.
- **OPF privacy counterexample & repairs**: `theorem2_joint_flow_rank_counterexample`,
  `isApproxIndistinguishable_randLineFlowLaw`, `measureReal_randLineFlowLaw_le`,
  `eq_of_isBalancedPolicy_fin_one`, `isApproxIndistinguishable_twoBus_ccopf`,
  `isWeightedDifferentiallyPrivateOn_twoBus_ccopf`, `protectsCustomerPrivacyOn_twoBus_ccopf`,
  `twoBus_ccopf_privacy_nonvacuous`, `randActiveFlowLaw_localPolicy_eq_diagGaussianPiMeasure`,
  `isWeightedDifferentiallyPrivate_localPolicy_spherical`,
  `isWeightedDifferentiallyPrivateOn_localPolicy_spherical`,
  `isWeightedDifferentiallyPrivate_localPolicy_spherical_of_line_bound`,
  `isWeightedDifferentiallyPrivateOn_localPolicy_spherical_of_line_bound`,
  `isApproxIndistinguishable_localPolicy_single`.
- **Output perturbation**: `outputPerturbationFlowLaw`, `IsPerturbedFlowRecoverable`,
  `half_le_infeasible_outputPerturbation_of_tight_flow`.

## Source correspondence (`root.tex`, `arXiv:2004.03921v2`)
- , , :
  `ProtectsCustomerPrivacy`, `IsWeightedDifferentiallyPrivateOn`, `ProtectsCustomerPrivacyOn`,
  `isWeightedDifferentiallyPrivateOn_iff_measureReal_le`, `weightedL2Sensitivity`,
  `weightedL2SensitivityOn`, `isWeightedDifferentiallyPrivate_gaussianMechanism_of_sSup`,
  `isWeightedDifferentiallyPrivateOn_gaussianMechanism_of_sSup`.
- : `theorem2_joint_flow_rank_counterexample`,
  `isApproxIndistinguishable_randLineFlowLaw`, `isApproxIndistinguishable_twoBus_ccopf`,
  `isWeightedDifferentiallyPrivateOn_twoBus_ccopf`, `twoBus_ccopf_privacy_nonvacuous`,
  `isWeightedDifferentiallyPrivate_localPolicy_spherical`,
  `isWeightedDifferentiallyPrivateOn_localPolicy_spherical`.
- : `outputPerturbationFlowLaw`, `IsPerturbedFlowRecoverable`,
  `half_le_infeasible_outputPerturbation_of_tight_flow`.

## Formalization Notes
In , when an intermediate bus `1` has zero active DER flexibility at
optimality (for example, a higher marginal cost `c_1 > c_0 = c_2` forces `g_1^p = \underline{g}_1^p
= 0` despite strict capacity `0 = \underline{g}_1^p < \overline{g}_1^p`, or a passive bus with
`\underline{g}_1^p = \overline{g}_1^p = 0`), chance constraints force `\rho_1^p = 0`, so the joint
flow release on `ℝ^n` is rank-deficient and deterministically reveals `d_1^p`
(`theorem2_joint_flow_rank_counterexample`); `(ε, δ)`-privacy holds for every per-line marginal, on
feasible load domains `𝒟` for 2-bus feeders (`isWeightedDifferentiallyPrivateOn_twoBus_ccopf`,
witnessed non-vacuously by `twoBus_ccopf_privacy_nonvacuous`), and jointly on arbitrary trees under
`localPolicy`.
-/

public section
open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal RealInnerProductSpace
namespace Papers.arxiv_2004_03921

/-! ### 1. Customer Privacy, Weighted Differential Privacy, and Gaussian Mechanism -/
section DifferentialPrivacyPrelims
variable {n k : ℕ}

/-- Customer privacy protection: a randomized OPF release mechanism `M` mapping active load vectors
`D : Fin n → ℝ` to output laws on `Y` secures customer loads up to `(ε, δ)` under `β`-adjacency. -/
def ProtectsCustomerPrivacy {Y : Type*} [MeasurableSpace Y]
    (β : Fin n → ℝ) (M : (Fin n → ℝ) → Measure Y) (ε δ : ℝ) : Prop :=
  InformationTheory.IsWeightedDifferentiallyPrivate β M ε δ

theorem protectsCustomerPrivacy_def {Y : Type*} [MeasurableSpace Y]
    (β : Fin n → ℝ) (M : (Fin n → ℝ) → Measure Y) (ε δ : ℝ) :
    ProtectsCustomerPrivacy β M ε δ = InformationTheory.IsWeightedDifferentiallyPrivate β M ε δ :=
  by rfl

@[simp] theorem protectsCustomerPrivacy_iff {Y : Type*} [MeasurableSpace Y]
    (β : Fin n → ℝ) (M : (Fin n → ℝ) → Measure Y) (ε δ : ℝ) :
    ProtectsCustomerPrivacy β M ε δ ↔ InformationTheory.IsWeightedDifferentiallyPrivate β M ε δ :=
  by rfl

/-- Domain-restricted `(ε, δ)`-differential privacy under `β`-weighted adjacency over feasible
input domain `𝒟 : Set (ι → ℝ)`. -/
def IsWeightedDifferentiallyPrivateOn {ι Y : Type*} [MeasurableSpace Y]
    (𝒟 : Set (ι → ℝ)) (β : ι → ℝ) (M : (ι → ℝ) → Measure Y) (ε δ : ℝ) : Prop :=
  ∀ x ∈ 𝒟, ∀ x' ∈ 𝒟, InformationTheory.WeightedAdjacent β x x' →
    InformationTheory.IsApproxIndistinguishable ε δ (M x) (M x')

theorem isWeightedDifferentiallyPrivateOn_def {ι Y : Type*} [MeasurableSpace Y]
    (𝒟 : Set (ι → ℝ)) (β : ι → ℝ) (M : (ι → ℝ) → Measure Y) (ε δ : ℝ) :
    IsWeightedDifferentiallyPrivateOn 𝒟 β M ε δ =
      (∀ x ∈ 𝒟, ∀ x' ∈ 𝒟, InformationTheory.WeightedAdjacent β x x' →
        InformationTheory.IsApproxIndistinguishable ε δ (M x) (M x')) := by rfl

@[simp] theorem isWeightedDifferentiallyPrivateOn_iff {ι Y : Type*} [MeasurableSpace Y]
    (𝒟 : Set (ι → ℝ)) (β : ι → ℝ) (M : (ι → ℝ) → Measure Y) (ε δ : ℝ) :
    IsWeightedDifferentiallyPrivateOn 𝒟 β M ε δ ↔
      ∀ x ∈ 𝒟, ∀ x' ∈ 𝒟, InformationTheory.WeightedAdjacent β x x' →
        InformationTheory.IsApproxIndistinguishable ε δ (M x) (M x') := by rfl

theorem isWeightedDifferentiallyPrivateOn_univ {ι Y : Type*} [MeasurableSpace Y]
    (β : ι → ℝ) (M : (ι → ℝ) → Measure Y) (ε δ : ℝ) :
    IsWeightedDifferentiallyPrivateOn Set.univ β M ε δ ↔
      InformationTheory.IsWeightedDifferentiallyPrivate β M ε δ := by
  simp [InformationTheory.isWeightedDifferentiallyPrivate_iff]

theorem isWeightedDifferentiallyPrivateOn_of_isWeightedDifferentiallyPrivate {ι Y : Type*}
    [MeasurableSpace Y] {𝒟 : Set (ι → ℝ)} {β : ι → ℝ} {M : (ι → ℝ) → Measure Y} {ε δ : ℝ}
    (h : InformationTheory.IsWeightedDifferentiallyPrivate β M ε δ) :
    IsWeightedDifferentiallyPrivateOn 𝒟 β M ε δ :=
  fun x _ x' _ hAdj ↦ (InformationTheory.isWeightedDifferentiallyPrivate_iff ..).mp h x x' hAdj

theorem IsWeightedDifferentiallyPrivateOn.mono {ι Y : Type*} [MeasurableSpace Y]
    {𝒟 : Set (ι → ℝ)} {β : ι → ℝ} {M : (ι → ℝ) → Measure Y} {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (h : IsWeightedDifferentiallyPrivateOn 𝒟 β M ε₁ δ₁) (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) :
    IsWeightedDifferentiallyPrivateOn 𝒟 β M ε₂ δ₂ :=
  fun x hx x' hx' hAdj ↦ (h x hx x' hx' hAdj).mono hε hδ

theorem IsWeightedDifferentiallyPrivateOn.anti_beta {ι Y : Type*} [MeasurableSpace Y]
    {𝒟 : Set (ι → ℝ)} {β₁ β₂ : ι → ℝ} {M : (ι → ℝ) → Measure Y} {ε δ : ℝ}
    (h : IsWeightedDifferentiallyPrivateOn 𝒟 β₂ M ε δ) (hβ : ∀ i, β₁ i ≤ β₂ i) :
    IsWeightedDifferentiallyPrivateOn 𝒟 β₁ M ε δ :=
  fun x hx x' hx' hAdj ↦ h x hx x' hx' (hAdj.mono hβ)

theorem IsWeightedDifferentiallyPrivateOn.mono_domain {ι Y : Type*} [MeasurableSpace Y]
    {𝒟₁ 𝒟₂ : Set (ι → ℝ)} {β : ι → ℝ} {M : (ι → ℝ) → Measure Y} {ε δ : ℝ}
    (h : IsWeightedDifferentiallyPrivateOn 𝒟₂ β M ε δ) (hsub : 𝒟₁ ⊆ 𝒟₂) :
    IsWeightedDifferentiallyPrivateOn 𝒟₁ β M ε δ :=
  fun x hx x' hx' hAdj ↦ h x (hsub hx) x' (hsub hx') hAdj

theorem IsWeightedDifferentiallyPrivateOn.map {ι Y Y' : Type*} [MeasurableSpace Y]
    [MeasurableSpace Y'] {𝒟 : Set (ι → ℝ)} {β : ι → ℝ} {M : (ι → ℝ) → Measure Y} {ε δ : ℝ}
    (h : IsWeightedDifferentiallyPrivateOn 𝒟 β M ε δ) {f : Y → Y'} (hf : Measurable f) :
    IsWeightedDifferentiallyPrivateOn 𝒟 β (fun x ↦ (M x).map f) ε δ :=
  fun x hx x' hx' hAdj ↦ (h x hx x' hx' hAdj).map hf

/-- Domain-restricted customer privacy protection: a randomized OPF release mechanism `M` on
feasible load domain `𝒟 : Set (Fin n → ℝ)` secures customer loads up to `(ε, δ)` under
`β`-adjacency. -/
def ProtectsCustomerPrivacyOn {Y : Type*} [MeasurableSpace Y]
    (𝒟 : Set (Fin n → ℝ)) (β : Fin n → ℝ) (M : (Fin n → ℝ) → Measure Y) (ε δ : ℝ) : Prop :=
  IsWeightedDifferentiallyPrivateOn 𝒟 β M ε δ

theorem protectsCustomerPrivacyOn_def {Y : Type*} [MeasurableSpace Y]
    (𝒟 : Set (Fin n → ℝ)) (β : Fin n → ℝ) (M : (Fin n → ℝ) → Measure Y) (ε δ : ℝ) :
    ProtectsCustomerPrivacyOn 𝒟 β M ε δ = IsWeightedDifferentiallyPrivateOn 𝒟 β M ε δ := by rfl

@[simp] theorem protectsCustomerPrivacyOn_iff {Y : Type*} [MeasurableSpace Y]
    (𝒟 : Set (Fin n → ℝ)) (β : Fin n → ℝ) (M : (Fin n → ℝ) → Measure Y) (ε δ : ℝ) :
    ProtectsCustomerPrivacyOn 𝒟 β M ε δ ↔ IsWeightedDifferentiallyPrivateOn 𝒟 β M ε δ := by rfl

theorem protectsCustomerPrivacyOn_univ {Y : Type*} [MeasurableSpace Y]
    (β : Fin n → ℝ) (M : (Fin n → ℝ) → Measure Y) (ε δ : ℝ) :
    ProtectsCustomerPrivacyOn Set.univ β M ε δ ↔ ProtectsCustomerPrivacy β M ε δ :=
  isWeightedDifferentiallyPrivateOn_univ β M ε δ

/-- Real-valued probability characterization of `InformationTheory.IsWeightedDifferentiallyPrivate`:
for finite-measure mechanisms, symmetric `β`-adjacency reduces two-sided indistinguishability to
`(M D).real s ≤ exp ε * (M D').real s + δ` over all measurable events `s`. -/
theorem isWeightedDifferentiallyPrivate_iff_measureReal_le {Y : Type*} [MeasurableSpace Y]
    (β : Fin n → ℝ) (M : (Fin n → ℝ) → Measure Y) [∀ D, IsFiniteMeasure (M D)] (ε δ : ℝ) :
    InformationTheory.IsWeightedDifferentiallyPrivate β M ε δ ↔
      ∀ D D' : Fin n → ℝ, InformationTheory.WeightedAdjacent β D D' →
        ∀ s : Set Y, MeasurableSet s → (M D).real s ≤ Real.exp ε * (M D').real s + δ := by
  rw [InformationTheory.isWeightedDifferentiallyPrivate_iff]
  exact ⟨fun h D D' hA s hs ↦ ((h D D' hA).approxIndistinguishableReal hs).1, fun h D D' hA ↦
    (InformationTheory.isApproxIndistinguishable_iff_forall ε δ _ _).mpr
      fun s hs ↦ ⟨h D D' hA s hs, h D' D hA.symm s hs⟩⟩

/-- Real-valued probability characterization of `IsWeightedDifferentiallyPrivateOn`. -/
theorem isWeightedDifferentiallyPrivateOn_iff_measureReal_le {Y : Type*} [MeasurableSpace Y]
    (𝒟 : Set (Fin n → ℝ)) (β : Fin n → ℝ) (M : (Fin n → ℝ) → Measure Y)
    [∀ D, IsFiniteMeasure (M D)] (ε δ : ℝ) :
    IsWeightedDifferentiallyPrivateOn 𝒟 β M ε δ ↔
      ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, InformationTheory.WeightedAdjacent β D D' →
        ∀ s : Set Y, MeasurableSet s → (M D).real s ≤ Real.exp ε * (M D').real s + δ := by
  rw [isWeightedDifferentiallyPrivateOn_iff]
  exact ⟨fun h D hD D' hD' hA s hs ↦ ((h D hD D' hD' hA).approxIndistinguishableReal hs).1,
    fun h D hD D' hD' hA ↦ (InformationTheory.isApproxIndistinguishable_iff_forall ε δ _ _).mpr
      fun s hs ↦ ⟨h D hD D' hD' hA s hs, h D' hD' D hD hA.symm s hs⟩⟩

/-- Supremum `L_2`-sensitivity of `M` over `β`-adjacent active load datasets. -/
noncomputable def weightedL2Sensitivity (β : Fin n → ℝ)
    (M : (Fin n → ℝ) → EuclideanSpace ℝ (Fin k)) : ℝ :=
  sSup {r : ℝ | ∃ D D' : Fin n → ℝ, InformationTheory.WeightedAdjacent β D D' ∧ r = ‖M D - M D'‖}

theorem weightedL2Sensitivity_def (β : Fin n → ℝ) :
    weightedL2Sensitivity (k := k) β = fun M ↦ sSup {r : ℝ |
      ∃ D D' : Fin n → ℝ, InformationTheory.WeightedAdjacent β D D' ∧ r = ‖M D - M D'‖} := by rfl

@[simp] theorem weightedL2Sensitivity_apply (β : Fin n → ℝ)
    (M : (Fin n → ℝ) → EuclideanSpace ℝ (Fin k)) :
    weightedL2Sensitivity β M = sSup {r : ℝ |
      ∃ D D' : Fin n → ℝ, InformationTheory.WeightedAdjacent β D D' ∧ r = ‖M D - M D'‖} := by rfl

/-- Domain-restricted supremum `L_2`-sensitivity of `M` over `β`-adjacent datasets in `𝒟`. -/
noncomputable def weightedL2SensitivityOn (𝒟 : Set (Fin n → ℝ)) (β : Fin n → ℝ)
    (M : (Fin n → ℝ) → EuclideanSpace ℝ (Fin k)) : ℝ :=
  sSup {r : ℝ | ∃ D ∈ 𝒟, ∃ D' ∈ 𝒟, InformationTheory.WeightedAdjacent β D D' ∧ r = ‖M D - M D'‖}

theorem weightedL2SensitivityOn_def (𝒟 : Set (Fin n → ℝ)) (β : Fin n → ℝ) :
    weightedL2SensitivityOn (k := k) 𝒟 β = fun M ↦ sSup {r : ℝ |
      ∃ D ∈ 𝒟, ∃ D' ∈ 𝒟, InformationTheory.WeightedAdjacent β D D' ∧ r = ‖M D - M D'‖} := by rfl

@[simp] theorem weightedL2SensitivityOn_apply (𝒟 : Set (Fin n → ℝ)) (β : Fin n → ℝ)
    (M : (Fin n → ℝ) → EuclideanSpace ℝ (Fin k)) :
    weightedL2SensitivityOn 𝒟 β M = sSup {r : ℝ |
      ∃ D ∈ 𝒟, ∃ D' ∈ 𝒟, InformationTheory.WeightedAdjacent β D D' ∧ r = ‖M D - M D'‖} := by rfl

/-- Predicate asserting that `Δ` bounds the `L_2`-sensitivity of `M` on `β`-adjacent datasets. -/
def HasWeightedL2Sensitivity (β : Fin n → ℝ)
    (M : (Fin n → ℝ) → EuclideanSpace ℝ (Fin k)) (Δ : ℝ) : Prop :=
  ∀ D D' : Fin n → ℝ, InformationTheory.WeightedAdjacent β D D' → ‖M D - M D'‖ ≤ Δ

theorem hasWeightedL2Sensitivity_def (β : Fin n → ℝ)
    (M : (Fin n → ℝ) → EuclideanSpace ℝ (Fin k)) (Δ : ℝ) :
    HasWeightedL2Sensitivity β M Δ =
      (∀ D D' : Fin n → ℝ, InformationTheory.WeightedAdjacent β D D' → ‖M D - M D'‖ ≤ Δ) := by rfl

@[simp] theorem hasWeightedL2Sensitivity_iff (β : Fin n → ℝ)
    (M : (Fin n → ℝ) → EuclideanSpace ℝ (Fin k)) (Δ : ℝ) :
    HasWeightedL2Sensitivity β M Δ ↔
      ∀ D D' : Fin n → ℝ, InformationTheory.WeightedAdjacent β D D' → ‖M D - M D'‖ ≤ Δ := by rfl

/-- Domain-restricted predicate asserting `‖M D - M D'‖ ≤ Δ` for `β`-adjacent `D, D' ∈ 𝒟`. -/
def HasWeightedL2SensitivityOn (𝒟 : Set (Fin n → ℝ)) (β : Fin n → ℝ)
    (M : (Fin n → ℝ) → EuclideanSpace ℝ (Fin k)) (Δ : ℝ) : Prop :=
  ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, InformationTheory.WeightedAdjacent β D D' → ‖M D - M D'‖ ≤ Δ

theorem hasWeightedL2SensitivityOn_def (𝒟 : Set (Fin n → ℝ)) (β : Fin n → ℝ)
    (M : (Fin n → ℝ) → EuclideanSpace ℝ (Fin k)) (Δ : ℝ) :
    HasWeightedL2SensitivityOn 𝒟 β M Δ = (∀ D ∈ 𝒟, ∀ D' ∈ 𝒟,
      InformationTheory.WeightedAdjacent β D D' → ‖M D - M D'‖ ≤ Δ) := by rfl

@[simp] theorem hasWeightedL2SensitivityOn_iff (𝒟 : Set (Fin n → ℝ)) (β : Fin n → ℝ)
    (M : (Fin n → ℝ) → EuclideanSpace ℝ (Fin k)) (Δ : ℝ) :
    HasWeightedL2SensitivityOn 𝒟 β M Δ ↔ ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟,
      InformationTheory.WeightedAdjacent β D D' → ‖M D - M D'‖ ≤ Δ := by rfl

/-- When the pairwise `β`-adjacent distance set is bounded above, `weightedL2Sensitivity β M`
is a valid `L_2`-sensitivity bound for `M`. -/
theorem hasWeightedL2Sensitivity_weightedL2Sensitivity {β : Fin n → ℝ}
    {M : (Fin n → ℝ) → EuclideanSpace ℝ (Fin k)} (hbdd : BddAbove {r : ℝ |
      ∃ D D' : Fin n → ℝ, InformationTheory.WeightedAdjacent β D D' ∧ r = ‖M D - M D'‖}) :
    HasWeightedL2Sensitivity β M (weightedL2Sensitivity β M) := by
  rw [hasWeightedL2Sensitivity_iff, weightedL2Sensitivity_apply]
  exact fun D D' hAdj ↦ le_csSup hbdd ⟨D, D', hAdj, rfl⟩

/-- Domain-restricted `weightedL2SensitivityOn` is a valid `L_2`-sensitivity bound on `𝒟`. -/
theorem hasWeightedL2SensitivityOn_weightedL2SensitivityOn {𝒟 : Set (Fin n → ℝ)} {β : Fin n → ℝ}
    {M : (Fin n → ℝ) → EuclideanSpace ℝ (Fin k)} (hbdd : BddAbove {r : ℝ |
      ∃ D ∈ 𝒟, ∃ D' ∈ 𝒟, InformationTheory.WeightedAdjacent β D D' ∧ r = ‖M D - M D'‖}) :
    HasWeightedL2SensitivityOn 𝒟 β M (weightedL2SensitivityOn 𝒟 β M) := by
  rw [hasWeightedL2SensitivityOn_iff, weightedL2SensitivityOn_apply]
  exact fun D hD D' hD' hAdj ↦ le_csSup hbdd ⟨D, hD, D', hD', hAdj, rfl⟩

/-- Every nonnegative sensitivity bound `Δ` dominates `weightedL2Sensitivity β M`. -/
theorem weightedL2Sensitivity_le {β : Fin n → ℝ} {M : (Fin n → ℝ) → EuclideanSpace ℝ (Fin k)}
    {Δ : ℝ} (hM : HasWeightedL2Sensitivity β M Δ) (hΔ : 0 ≤ Δ) : weightedL2Sensitivity β M ≤ Δ := by
  rw [weightedL2Sensitivity_apply]
  exact Real.sSup_le (fun _ ⟨D, D', hA, hr⟩ ↦ hr ▸ (hasWeightedL2Sensitivity_iff ..).mp hM D D' hA)
    hΔ

/-- Every nonnegative sensitivity bound `Δ` on `𝒟` dominates `weightedL2SensitivityOn 𝒟 β M`. -/
theorem weightedL2SensitivityOn_le {𝒟 : Set (Fin n → ℝ)} {β : Fin n → ℝ}
    {M : (Fin n → ℝ) → EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hM : HasWeightedL2SensitivityOn 𝒟 β M Δ) (hΔ : 0 ≤ Δ) :
    weightedL2SensitivityOn 𝒟 β M ≤ Δ := by
  rw [weightedL2SensitivityOn_apply]
  exact Real.sSup_le
    (fun _ ⟨D, hD, D', hD', hA, hr⟩ ↦ hr ▸ (hasWeightedL2SensitivityOn_iff ..).mp hM D hD D' hD' hA)
    hΔ

/-- Spherical Gaussian mechanism under `HasWeightedL2Sensitivity`: for `ε ∈ (0, 1)`, `δ > 0`,
`γ > 0`, `2 * log(1.25 / δ) ≤ γ ^ 2`, and `γ * Δ ≤ ε * σ`, adding `N(0, σ^2 I_k)` achieves `(ε, δ)`
differential privacy on `β`-adjacent datasets. -/
theorem isWeightedDifferentiallyPrivate_gaussianMechanism_of_hasSensitivity
    {β : Fin n → ℝ} {M : (Fin n → ℝ) → EuclideanSpace ℝ (Fin k)} {Δ σ ε δ γ : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlog : 2 * Real.log (1.25 / δ) ≤ γ ^ 2) (hcal : γ * Δ ≤ ε * σ)
    (hM : HasWeightedL2Sensitivity β M Δ) :
    InformationTheory.IsWeightedDifferentiallyPrivate β
      (fun D ↦ multivariateGaussian (M D) ((σ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ))) ε δ :=
  InformationTheory.isWeightedDifferentiallyPrivate_multivariateGaussian_smul_one_of_gamma
    hε.1 hε.2.le hδ hγ hlog hcal ((hasWeightedL2Sensitivity_iff ..).mp hM)

/-- Spherical Gaussian mechanism calibrated directly to `weightedL2Sensitivity β M`. -/
theorem isWeightedDifferentiallyPrivate_gaussianMechanism_of_sSup
    {β : Fin n → ℝ} {M : (Fin n → ℝ) → EuclideanSpace ℝ (Fin k)} {σ ε δ γ : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlog : 2 * Real.log (1.25 / δ) ≤ γ ^ 2) (hbdd : BddAbove {r : ℝ |
      ∃ D D' : Fin n → ℝ, InformationTheory.WeightedAdjacent β D D' ∧ r = ‖M D - M D'‖})
    (hcal : γ * weightedL2Sensitivity β M ≤ ε * σ) :
    InformationTheory.IsWeightedDifferentiallyPrivate β
      (fun D ↦ multivariateGaussian (M D) ((σ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ))) ε δ :=
  isWeightedDifferentiallyPrivate_gaussianMechanism_of_hasSensitivity hε hδ hγ hlog hcal
    (hasWeightedL2Sensitivity_weightedL2Sensitivity hbdd)

/-- Domain-restricted spherical Gaussian mechanism under `HasWeightedL2SensitivityOn`. -/
theorem isWeightedDifferentiallyPrivateOn_gaussianMechanism_of_hasSensitivity
    {𝒟 : Set (Fin n → ℝ)} {β : Fin n → ℝ} {M : (Fin n → ℝ) → EuclideanSpace ℝ (Fin k)}
    {Δ σ ε δ γ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlog : 2 * Real.log (1.25 / δ) ≤ γ ^ 2) (hcal : γ * Δ ≤ ε * σ)
    (hM : HasWeightedL2SensitivityOn 𝒟 β M Δ) :
    IsWeightedDifferentiallyPrivateOn 𝒟 β
      (fun D ↦ multivariateGaussian (M D) ((σ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ))) ε δ :=
  fun D hD D' hD' hAdj ↦
    InformationTheory.isApproxIndistinguishable_multivariateGaussian_smul_one_of_gamma
      hε.1 hε.2.le hδ hγ hlog hcal (hM D hD D' hD' hAdj)

/-- Domain-restricted spherical Gaussian mechanism calibrated to `weightedL2SensitivityOn 𝒟 β M`. -/
theorem isWeightedDifferentiallyPrivateOn_gaussianMechanism_of_sSup
    {𝒟 : Set (Fin n → ℝ)} {β : Fin n → ℝ} {M : (Fin n → ℝ) → EuclideanSpace ℝ (Fin k)}
    {σ ε δ γ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlog : 2 * Real.log (1.25 / δ) ≤ γ ^ 2) (hbdd : BddAbove {r : ℝ |
      ∃ D ∈ 𝒟, ∃ D' ∈ 𝒟, InformationTheory.WeightedAdjacent β D D' ∧ r = ‖M D - M D'‖})
    (hcal : γ * weightedL2SensitivityOn 𝒟 β M ≤ ε * σ) :
    IsWeightedDifferentiallyPrivateOn 𝒟 β
      (fun D ↦ multivariateGaussian (M D) ((σ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ))) ε δ :=
  isWeightedDifferentiallyPrivateOn_gaussianMechanism_of_hasSensitivity hε hδ hγ hlog hcal
    (hasWeightedL2SensitivityOn_weightedL2SensitivityOn hbdd)

end DifferentialPrivacyPrelims

/-! ### 2. Joint-Flow Rank-Deficiency Counterexample and Repaired OPF Privacy Theorems -/
section PrivacyGuarantees

private lemma pathFeeder_fields' {n : ℕ} (r x fMax : Fin n → ℝ)
    (gMinP gMaxP gMinQ gMaxQ vMin vMax cost tanPhi : Fin (n + 1) → ℝ) :
    let F := pathFeeder r x fMax gMinP gMaxP gMinQ gMaxQ vMin vMax cost tanPhi
    F.r = r ∧ F.x = x ∧ F.fMax = fMax ∧ F.gMinP = gMinP ∧ F.gMaxP = gMaxP ∧
      F.gMinQ = gMinQ ∧ F.gMaxQ = gMaxQ ∧ F.vMin = vMin ∧ F.vMax = vMax ∧
      F.cost = cost ∧ F.tanPhi = tanPhi := by
  intro F; dsimp only [F]; rw [pathFeeder_def]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma path3_sets' {G : SimpleGraph (Fin 3)} (hG : G.IsTree)
    (hl : ∀ ℓ : Fin 2, lineParent hG ℓ = ℓ.castSucc) :
    rootPathLines hG 1 = {0} ∧ rootPathLines hG 2 = {1, 0} ∧
      downstreamLines hG 0 = {1} ∧ downstreamLines hG 1 = ∅ ∧
      lineDownstreamNodes hG 0 = {1, 2} ∧ lineDownstreamNodes hG 1 = {2} := by
  have hr1 : rootPathLines hG 1 = {0} := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, rootPathLines_succ, hl 0, Fin.castSucc_zero,
      rootPathLines_zero]; rfl
  have hr2 : rootPathLines hG 2 = {1, 0} := by
    rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, rootPathLines_succ, hl 1, Fin.castSucc_one,
      hr1]
  refine ⟨hr1, hr2, ?_, ?_, ?_, ?_⟩ <;> ext x <;>
    simp only [mem_downstreamLines_iff, mem_lineDownstreamNodes_iff, ← mem_rootPathLines_iff] <;>
    fin_cases x <;> simp [rootPathLines_zero, hr1, hr2]

private lemma fin2_cases' (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma fin3_cases' (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

/-- Three-bus joint-vector rank-deficiency counterexample: on a 3-bus path feeder `0 → 1 → 2`
satisfying all standing strict-capacity and positivity assumptions (`∀ i, gMinP i < gMaxP i`),
higher marginal cost at intermediate bus `1` (`cost = ![1, 10, 1]`) forces `gP 1 = 0` and
`rhoP F.isTree α 1 = 0` at every `CC-OPF` optimum; hence for all `ε, δ ∈ (0, 1)`,
`randFlowP 0 - randFlowP 1 = D 0` deterministically, separating `randActiveFlowLaw` with probability
`1` vs `0` on `{f | f 0 - f 1 = 1}` across every pair of `CC-OPF` optimal solutions. -/
theorem theorem2_joint_flow_rank_counterexample {ε δ : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    let β : Fin 2 → ℝ := ![1 / 10, 1 / 10]; let σ : Fin 2 → ℝ := privacyNoiseScale ε δ β
    let D : Fin 2 → ℝ := ![1, 1]; let D' : Fin 2 → ℝ := ![11 / 10, 1]
    let E : Set (Fin 2 → ℝ) := {f | f 0 - f 1 = 1}
    ∃ (F : DistributionFeeder 2) (sOpt sOpt' : OPFDispatch 2) (αOpt αOpt' : Fin 3 → Fin 2 → ℝ),
      (∀ ℓ, lineParent F.isTree ℓ = ℓ.castSucc) ∧
      (∀ ℓ, 0 < F.r ℓ ∧ 0 < F.x ℓ ∧ 0 < F.fMax ℓ) ∧
      (∀ i, F.gMinP i < F.gMaxP i ∧ F.gMinQ i < F.gMaxQ i ∧
        0 < F.vMin i ∧ F.vMin i < 1 ∧ 1 < F.vMax i ∧ 0 < F.cost i) ∧
      (∀ i, F.tanPhi i = F.tanPhi 0) ∧
      (∀ ℓ, 0 < β ℓ ∧ 0 ≤ D ℓ ∧ 0 ≤ D' ℓ) ∧
      InformationTheory.WeightedAdjacent β D D' ∧ MeasurableSet E ∧
      IsCCOPFOptimal F diamondFlowPolygon D 0 σ (1 / 20) (1 / 20) (1 / 20) sOpt αOpt ∧
      IsCCOPFOptimal F diamondFlowPolygon D' 0 σ (1 / 20) (1 / 20) (1 / 20) sOpt' αOpt' ∧
      (∀ ℓ, |sOpt.fP ℓ - sOpt'.fP ℓ| ≤ β 0) ∧
      ∀ s α s' α',
        IsCCOPFOptimal F diamondFlowPolygon D 0 σ (1 / 20) (1 / 20) (1 / 20) s α →
        IsCCOPFOptimal F diamondFlowPolygon D' 0 σ (1 / 20) (1 / 20) (1 / 20) s' α' →
        s.gP 1 = 0 ∧ rhoP F.isTree α 1 = 0 ∧
        (∀ ξ, randFlowP F.isTree s α ξ 0 - randFlowP F.isTree s α ξ 1 = 1) ∧
        (∀ ξ, randFlowP F.isTree s' α' ξ 0 - randFlowP F.isTree s' α' ξ 1 = 11 / 10) ∧
        (randActiveFlowLaw F σ s α).real E = 1 ∧ (randActiveFlowLaw F σ s' α').real E = 0 ∧
        ¬ InformationTheory.IsApproxIndistinguishable ε δ
            (randActiveFlowLaw F σ s α) (randActiveFlowLaw F σ s' α') := by
  intro β σ D D' E
  have hδ125 : δ ∈ Set.Ioo (0 : ℝ) 1.25 := ⟨hδ.1, by linarith [hδ.2]⟩
  have hσ0 : 0 < σ 0 := privacyNoiseScale_pos hε.1 hδ125 (by norm_num [β])
  have hσ1 : 0 < σ 1 := privacyNoiseScale_pos hε.1 hδ125 (by norm_num [β])
  have hz_pos : 0 < zQuantile (1 / 20) := zQuantile_pos_of_mem_Ioo ⟨by norm_num, by norm_num⟩
  let S := √((σ 0) ^ 2 + (σ 1) ^ 2); have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  let R := zQuantile (1 / 20) * S; have hR_pos : 0 < R := mul_pos hz_pos hS_pos
  let M := max (100 : ℝ) (10 * R + 10)
  have hM100 : 100 ≤ M := le_max_left _ _; have hMR : 10 * R + 10 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := by linarith
  let ρr := 1 / (20 * M); have hρr_pos : 0 < ρr := div_pos one_pos (by positivity)
  let F : DistributionFeeder 2 := pathFeeder ![ρr, ρr] ![ρr, ρr] ![M, M] ![-M, 0, -M] ![M, M, M]
    ![-1, -1, -1] ![1, 1, 1] ![9 / 10, 4 / 5, 4 / 5] ![11 / 10, 6 / 5, 6 / 5] ![1, 10, 1] 0
  obtain ⟨hr, hx, hfMax, hgMinP, hgMaxP, hgMinQ, hgMaxQ, hvMin, hvMax, hcostF, htan⟩ :=
    pathFeeder_fields' ![ρr, ρr] ![ρr, ρr] ![M, M] ![-M, 0, -M] ![M, M, M] ![-1, -1, -1]
      ![1, 1, 1] ![9 / 10, 4 / 5, 4 / 5] ![11 / 10, 6 / 5, 6 / 5] ![1, 10, 1] 0
  have hgMin1 : F.gMinP 1 = 0 := by rw [hgMinP]; rfl
  have hl : ∀ ℓ, lineParent F.isTree ℓ = ℓ.castSucc := lineParent_pathFeeder _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨hrp1, hrp2, hdl0, hdl1, hdn0, hdn1⟩ := path3_sets' F.isTree hl
  have h10 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  let αEnd : Fin 3 → Fin 2 → ℝ := fun i _ ↦ if i = 0 ∨ i = 2 then 1 else 0
  let mkState (d0 : ℝ) : OPFDispatch 2 :=
    ⟨![d0 + 1, 0, 0], 0, ![1, 1 - 2 * ((d0 + 1) * ρr), 1 - 2 * (1 * ρr + (d0 + 1) * ρr)],
      ![d0 + 1, 1], 0⟩
  have hnorm_le {a : Fin 2 → ℝ} {C : ℝ} (hC : 0 ≤ C) (ha : ∀ k, |a k| ≤ C) :
      ‖WithLp.toLp 2 (fun k ↦ a k * σ k)‖ ≤ C * S := by
    have hsq (k : Fin 2) (hσk : 0 < σ k) : ‖a k * σ k‖ ^ 2 ≤ C ^ 2 * (σ k) ^ 2 := by
      have h1 : |a k * σ k| ≤ C * σ k := by
        rw [abs_mul, abs_of_pos hσk]; exact mul_le_mul_of_nonneg_right (ha k) hσk.le
      rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (a k * σ k)]
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two, ← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg C)]
    exact Real.sqrt_le_sqrt (by linarith [hsq 0 hσ0, hsq 1 hσ1])
  have hrhoQ_zero (α : Fin 3 → Fin 2 → ℝ) (i : Fin 3) (k : Fin 2) : rhoQ F α i k = 0 := by
    rw [rhoQ_apply, htan, Pi.zero_apply, mul_zero]
  have hfq_zero (α : Fin 3 → Fin 2 → ℝ) (ℓ k : Fin 2) :
      flowResponseVec F.isTree (rhoQ F α) ℓ k = 0 := by
    rw [flowResponseVec_eq_sum_lineDownstreamNodes]
    exact Finset.sum_eq_zero fun j _ ↦ hrhoQ_zero α j k
  have hbal_end : IsBalancedPolicy F.isTree αEnd := by
    rw [isBalancedPolicy_iff]; intro ℓ
    have h2nu : (2 : Fin 3) ∉ lineUpstreamNodes F.isTree ℓ :=
      Finset.disjoint_right.mp (disjoint_lineUpstreamNodes_lineDownstreamNodes F.isTree ℓ)
        (by fin_cases ℓ <;> simp [hdn0, hdn1])
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_eq_single 0 (fun i hi hi0 ↦ ?_)
        fun h0 ↦ absurd (zero_mem_lineUpstreamNodes F.isTree ℓ) h0]
      · rfl
      · fin_cases i
        · exact absurd rfl hi0
        · rfl
        · exact absurd hi h2nu
    · rcases fin2_cases' ℓ with rfl | rfl
      · rw [hdn0, Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
          Finset.sum_singleton]; norm_num [αEnd]
      · rw [hdn1, Finset.sum_singleton]; norm_num [αEnd]
  have hsub_feas {d : Fin 2 → ℝ} (hd1 : d 1 = 1) (hd0 : 0 ≤ d 0 ∧ d 0 ≤ 2) :
      IsCCOPFFeasible F diamondFlowPolygon d 0 σ (1 / 20) (1 / 20) (1 / 20)
        (mkState (d 0)) αEnd := by
    rw [isCCOPFFeasible_iff]
    have hbal_d : IsDOPFBalanced F d 0 (mkState (d 0)) := by
      rw [isDOPFBalanced_iff]
      refine ⟨by simp [Fin.sum_univ_two, mkState, hd1], by simp [mkState], rfl,
        fun ℓ ↦ by fin_cases ℓ <;> simp [hdl0, hdl1, mkState, hd1],
        fun ℓ ↦ by fin_cases ℓ <;> simp [hdl0, hdl1, mkState], fun i ↦ ?_⟩
      rcases fin2_cases' i with rfl | rfl
      · change (mkState (d 0)).u 1 = _
        rw [show (0 : Fin 2).succ = 1 from rfl, hrp1, Finset.sum_singleton, hr]; simp [mkState]
      · change (mkState (d 0)).u 2 = _
        rw [show (1 : Fin 2).succ = 2 from rfl, hrp2, Finset.sum_insert h10, Finset.sum_singleton,
          hr]; simp [mkState]
    have hrho1 (k : Fin 2) : rhoP F.isTree αEnd 1 k = 0 := by rw [rhoP_apply]; simp [αEnd]
    have hrho_le (i : Fin 3) (k : Fin 2) : |rhoP F.isTree αEnd i k| ≤ 1 := by
      rw [rhoP_apply, topologyMatrix_apply]; dsimp only [αEnd]; split_ifs <;> norm_num
    have hfr_le (ℓ k : Fin 2) : |flowResponseVec F.isTree (rhoP F.isTree αEnd) ℓ k| ≤ 1 := by
      rw [flowResponseVec_eq_sum_lineDownstreamNodes]
      rcases fin2_cases' ℓ with rfl | rfl
      · rw [hdn0, Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
          Finset.sum_singleton, hrho1 k, zero_add]; exact hrho_le 2 k
      · rw [hdn1, Finset.sum_singleton]; exact hrho_le 2 k
    refine ⟨hbal_d, hbal_end, fun i ↦ ?_, fun i ↦ ?_, fun ℓ c ↦ ?_⟩
    · have h0Q : ‖WithLp.toLp 2 (fun k ↦ rhoQ F αEnd i k * σ k)‖ = 0 := by
        simp_rw [hrhoQ_zero]; simp; rfl
      rw [hgMinP, hgMaxP, hgMinQ, hgMaxQ, h0Q, mul_zero]
      rcases fin3_cases' i with rfl | rfl | rfl
      · have hb := mul_le_mul_of_nonneg_left (hnorm_le zero_le_one (hrho_le 0)) hz_pos.le
        simp only [mkState, cons_val_zero, Pi.zero_apply]
        exact ⟨by linarith, by linarith, by norm_num, by norm_num⟩
      · have h0P : ‖WithLp.toLp 2 (fun k ↦ rhoP F.isTree αEnd 1 k * σ k)‖ = 0 := by
          simp_rw [hrho1]; simp; rfl
        rw [h0P, mul_zero]
        have hgP1 : (![-M, 0, -M] : Fin 3 → ℝ) 1 = 0 ∧ (![M, M, M] : Fin 3 → ℝ) 1 = M :=
          ⟨rfl, rfl⟩
        have hs1 : (mkState (d 0)).gP 1 = 0 ∧ (mkState (d 0)).gQ 1 = 0 := ⟨rfl, rfl⟩
        rw [hgP1.1, hgP1.2, hs1.1, hs1.2]
        exact ⟨by linarith, by norm_num, by norm_num, by norm_num⟩
      · have hb := mul_le_mul_of_nonneg_left (hnorm_le zero_le_one (hrho_le 2)) hz_pos.le
        have hgP2 : (![-M, 0, -M] : Fin 3 → ℝ) 2 = -M ∧ (![M, M, M] : Fin 3 → ℝ) 2 = M :=
          ⟨rfl, rfl⟩
        have hs2 : (mkState (d 0)).gP 2 = 0 ∧ (mkState (d 0)).gQ 2 = 0 := ⟨rfl, rfl⟩
        rw [hgP2.1, hgP2.2, hs2.1, hs2.2]
        exact ⟨by linarith, by linarith, by norm_num, by norm_num⟩
    · have hv_le (k : Fin 2) : |voltResponseVec F αEnd i k| ≤ 2 * ρr := by
        rw [voltResponseVec_apply]
        rcases fin2_cases' i with rfl | rfl
        · rw [show (0 : Fin 2).succ = 1 from rfl, hrp1, Finset.sum_singleton, hr, hfq_zero,
            mul_zero, add_zero, cons_val_zero, abs_mul, abs_of_pos hρr_pos]
          nlinarith [hfr_le 0 k]
        · rw [show (1 : Fin 2).succ = 2 from rfl, hrp2, Finset.sum_insert h10,
            Finset.sum_singleton, hr, hfq_zero, hfq_zero, mul_zero, add_zero, mul_zero, add_zero,
            cons_val_one, cons_val_zero, cons_val_zero]
          have := abs_add_le (ρr * flowResponseVec F.isTree (rhoP F.isTree αEnd) 1 k)
            (ρr * flowResponseVec F.isTree (rhoP F.isTree αEnd) 0 k)
          rw [abs_mul, abs_mul, abs_of_pos hρr_pos] at this; nlinarith [hfr_le 0 k, hfr_le 1 k]
      have hb := mul_le_mul_of_nonneg_left (hnorm_le (by positivity) hv_le) hz_pos.le
      have hRS : zQuantile (1 / 20) * (2 * ρr * S) ≤ 1 / 50 := by
        have h1 : zQuantile (1 / 20) * (2 * ρr * S) = R / (10 * M) := by dsimp only [R, ρr]; ring
        rw [h1, div_le_iff₀ (by positivity)]; linarith
      have hρ_small : ρr ≤ 1 / 2000 := by
        dsimp only [ρr]; rw [div_le_iff₀ (by positivity)]; linarith
      have hrhs : 1 / 10 ≤ ((F.vMax i.succ) ^ 2 - (mkState (d 0)).u i.succ) / 2 ∧
          1 / 10 ≤ ((mkState (d 0)).u i.succ - (F.vMin i.succ) ^ 2) / 2 := by
        rw [hvMin, hvMax]; rcases fin2_cases' i with rfl | rfl <;>
          simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, mkState] <;> norm_num <;>
          exact ⟨by nlinarith, by nlinarith⟩
      exact ⟨by linarith [hrhs.1], by linarith [hrhs.2]⟩
    · have hγ : |diamondFlowPolygon.γP c| = 1 := by
        rw [diamondFlowPolygon_def]; fin_cases c <;> norm_num
      have hpf_le (k : Fin 2) :
          |polyFlowResponseVec F diamondFlowPolygon αEnd ℓ c k| ≤ 1 := by
        rw [polyFlowResponseVec_apply, hfq_zero, mul_zero, add_zero, abs_mul, hγ, one_mul]
        exact hfr_le ℓ k
      have hb := mul_le_mul_of_nonneg_left (hnorm_le zero_le_one hpf_le) hz_pos.le
      have hrhs : M - 3 ≤ -diamondFlowPolygon.γP c * (mkState (d 0)).fP ℓ -
          diamondFlowPolygon.γQ c * (mkState (d 0)).fQ ℓ - diamondFlowPolygon.γS c * F.fMax ℓ := by
        rw [diamondFlowPolygon_def, hfMax]
        fin_cases ℓ <;> fin_cases c <;> simp only [mkState, Pi.zero_apply] <;> norm_num <;> linarith
      linarith
  have hcost_feas {d : Fin 2 → ℝ} {s : OPFDispatch 2} {α : Fin 3 → Fin 2 → ℝ}
      (hf : IsCCOPFFeasible F diamondFlowPolygon d 0 σ (1 / 20) (1 / 20) (1 / 20) s α) :
      0 ≤ s.gP 1 ∧ dopfCost F s.gP = d 0 + d 1 + 9 * s.gP 1 := by
    obtain ⟨hbal, _, hgen, _, _⟩ := (isCCOPFFeasible_iff ..).mp hf
    have hg1 := hgen 1; rw [hgMin1] at hg1
    have hnorm_nn : 0 ≤ zQuantile (1 / 20) *
        ‖WithLp.toLp 2 (fun k ↦ rhoP F.isTree α 1 k * σ k)‖ :=
      mul_nonneg hz_pos.le (norm_nonneg _)
    have hsg1 : 0 ≤ s.gP 1 := by linarith [hg1.2.1]
    have hgP0 : s.gP 0 = d 0 + d 1 - s.gP 1 - s.gP 2 := by
      have h0 := ((isDOPFBalanced_iff F d 0 s).mp hbal).1; rw [Fin.sum_univ_two] at h0
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h0; linarith
    refine ⟨hsg1, ?_⟩
    rw [dopfCost_apply, Fin.sum_univ_three, hgP0, hcostF]; norm_num; ring
  have hmk_cost (d : Fin 2 → ℝ) (hd1 : d 1 = 1) : dopfCost F (mkState (d 0)).gP = d 0 + d 1 := by
    rw [dopfCost_apply, Fin.sum_univ_three, hcostF]; simp [mkState, hd1]
  have hforce_opt {d : Fin 2 → ℝ} (hd1 : d 1 = 1) (hd0 : 0 ≤ d 0 ∧ d 0 ≤ 2)
      {s : OPFDispatch 2} {α : Fin 3 → Fin 2 → ℝ}
      (hopt : IsCCOPFOptimal F diamondFlowPolygon d 0 σ (1 / 20) (1 / 20) (1 / 20) s α) :
      s.gP 1 = 0 ∧ rhoP F.isTree α 1 = 0 ∧
        ∀ ξ, randFlowP F.isTree s α ξ 0 - randFlowP F.isTree s α ξ 1 = d 0 := by
    obtain ⟨hf, hmin⟩ := (isCCOPFOptimal_iff ..).mp hopt
    obtain ⟨hsg1_nn, hcost⟩ := hcost_feas hf
    have hle := hmin (mkState (d 0)) αEnd (hsub_feas hd1 hd0)
    rw [hcost, hmk_cost d hd1] at hle
    have hsg1 : s.gP 1 = 0 := by linarith
    obtain ⟨hbal, _, hgen, _, _⟩ := (isCCOPFFeasible_iff ..).mp hf
    have hg1 := hgen 1; rw [hgMin1, hsg1, sub_zero] at hg1
    have hnorm0 : ‖WithLp.toLp 2 (fun k ↦ rhoP F.isTree α 1 k * σ k)‖ = 0 :=
      le_antisymm (by nlinarith [hg1.2.1]) (norm_nonneg _)
    have hrho1 : rhoP F.isTree α 1 = 0 := by
      ext k; have hk := PiLp.norm_apply_le (WithLp.toLp 2 (fun m ↦ rhoP F.isTree α 1 m * σ m)) k
      rw [hnorm0, Real.norm_eq_abs] at hk
      have hmul : rhoP F.isTree α 1 k * σ k = 0 := abs_nonpos_iff.mp hk
      fin_cases k
      · exact (mul_eq_zero.mp hmul).resolve_right hσ0.ne'
      · exact (mul_eq_zero.mp hmul).resolve_right hσ1.ne'
    rw [isDOPFBalanced_iff] at hbal
    have hfdiff : s.fP 0 - s.fP 1 = d 0 := by
      have hf0 := hbal.2.2.2.1 0; have hf1 := hbal.2.2.2.1 1
      rw [hdl0, Finset.sum_singleton] at hf0; rw [hdl1, Finset.sum_empty] at hf1
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hsg1] at hf0 hf1; linarith
    have hfr_eq (k : Fin 2) : flowResponseVec F.isTree (rhoP F.isTree α) 0 k =
        flowResponseVec F.isTree (rhoP F.isTree α) 1 k := by
      rw [flowResponseVec_eq_sum_lineDownstreamNodes, flowResponseVec_eq_sum_lineDownstreamNodes,
        hdn0, hdn1, Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
        Finset.sum_singleton]
      have h1k : rhoP F.isTree α 1 k = 0 := by simpa using congrFun hrho1 k
      linarith
    refine ⟨hsg1, hrho1, fun ξ ↦ ?_⟩
    rw [randFlowP_apply, randFlowP_apply, Finset.sum_congr rfl fun k _ ↦ by rw [hfr_eq k]]; linarith
  have hfeasD := hsub_feas (d := D) rfl ⟨by norm_num [D], by norm_num [D]⟩
  have hfeasD' := hsub_feas (d := D') rfl ⟨by norm_num [D'], by norm_num [D']⟩
  have hmeasE : MeasurableSet E :=
    measurableSet_singleton 1 |>.preimage ((measurable_pi_apply 0).sub (measurable_pi_apply 1))
  have hmeas_rf (s : OPFDispatch 2) (α : Fin 3 → Fin 2 → ℝ) :
      Measurable fun ξ : EuclideanSpace ℝ (Fin 2) ↦ randFlowP F.isTree s α ξ.ofLp :=
    measurable_pi_iff.mpr fun ℓ ↦ by simp only [randFlowP_apply]; fun_prop
  refine ⟨F, mkState (D 0), mkState (D' 0), αEnd, αEnd, hl,
    fun ℓ ↦ by rw [hr, hx, hfMax]; fin_cases ℓ <;> simp [hρr_pos, hM_pos],
    fun i ↦ ?_,
    fun i ↦ by rw [htan]; rfl,
    fun ℓ ↦ by fin_cases ℓ <;> norm_num [β, D, D'],
    (InformationTheory.weightedAdjacent_iff β D D').mpr
      ⟨0, by norm_num [D, D', β], fun j hj ↦ by fin_cases j <;> simp [D, D'] at hj ⊢⟩, hmeasE,
    (isCCOPFOptimal_iff ..).mpr ⟨hfeasD, fun s' α' hs' ↦ by
      obtain ⟨hnn, hc⟩ := hcost_feas hs'; rw [hmk_cost D rfl, hc]; linarith⟩,
    (isCCOPFOptimal_iff ..).mpr ⟨hfeasD', fun s' α' hs' ↦ by
      obtain ⟨hnn, hc⟩ := hcost_feas hs'; rw [hmk_cost D' rfl, hc]; linarith⟩,
    fun ℓ ↦ by fin_cases ℓ <;> norm_num [mkState, D, D', β], fun s α s' α' hs hs' ↦ ?_⟩
  · rw [hgMinP, hgMaxP, hgMinQ, hgMaxQ, hvMin, hvMax, hcostF]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rcases fin3_cases' i with rfl | rfl | rfl <;> norm_num <;>
      linarith
  · obtain ⟨hsg1, hrho1, hdiff⟩ := hforce_opt (d := D) rfl ⟨by norm_num [D], by norm_num [D]⟩ hs
    obtain ⟨_, _, hdiff'⟩ := hforce_opt (d := D') rfl ⟨by norm_num [D'], by norm_num [D']⟩ hs'
    have hD0 : ∀ ξ, randFlowP F.isTree s α ξ 0 - randFlowP F.isTree s α ξ 1 = 1 := hdiff
    have hD'0 : ∀ ξ, randFlowP F.isTree s' α' ξ 0 - randFlowP F.isTree s' α' ξ 1 = 11 / 10 := hdiff'
    have hP1 : (randActiveFlowLaw F σ s α).real E = 1 := by
      have hpre : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ randFlowP F.isTree s α ξ.ofLp) ⁻¹' E =
          Set.univ := Set.eq_univ_of_forall fun ξ ↦ hD0 ξ.ofLp
      rw [randActiveFlowLaw_def, MeasureTheory.map_measureReal_apply (hmeas_rf s α) hmeasE, hpre,
        probReal_univ]
    have hQ0 : (randActiveFlowLaw F σ s' α').real E = 0 := by
      have hpre : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ randFlowP F.isTree s' α' ξ.ofLp) ⁻¹' E = ∅ :=
        Set.eq_empty_of_forall_notMem fun ξ hξ ↦ by
          change randFlowP F.isTree s' α' ξ.ofLp 0 - randFlowP F.isTree s' α' ξ.ofLp 1 = 1 at hξ
          linarith [hD'0 ξ.ofLp]
      rw [randActiveFlowLaw_def, MeasureTheory.map_measureReal_apply (hmeas_rf s' α') hmeasE, hpre,
        measureReal_empty]
    refine ⟨hsg1, hrho1, hD0, hD'0, hP1, hQ0, fun hind ↦ ?_⟩
    have hle := (hind.approxIndistinguishableReal hmeasE).1
    rw [hP1, hQ0, mul_zero, zero_add] at hle; linarith [hδ.2]

/-- Repaired per-line marginal differential privacy: for any balanced affine recourse policy `α`,
`ε, δ ∈ (0, 1)`, `0 ≤ β ℓ`, `privacyNoiseScale ε δ β ℓ ≤ σ ℓ`, and `|s.fP ℓ - s'.fP ℓ| ≤ β ℓ`,
the marginal active branch-flow laws `randLineFlowLaw` on line `ℓ` are
`(ε, δ)`-indistinguishable. -/
theorem isApproxIndistinguishable_randLineFlowLaw {n : ℕ} (F : DistributionFeeder n)
    {α : Fin (n + 1) → Fin n → ℝ} (hbal : IsBalancedPolicy F.isTree α)
    {ε δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {β σ : Fin n → ℝ} {ℓ : Fin n} (hβ : 0 ≤ β ℓ) (hσ : privacyNoiseScale ε δ β ℓ ≤ σ ℓ)
    {s s' : OPFDispatch n} (hf : |s.fP ℓ - s'.fP ℓ| ≤ β ℓ) :
    InformationTheory.IsApproxIndistinguishable ε δ
      (randLineFlowLaw F σ s α ℓ) (randLineFlowLaw F σ s' α ℓ) := by
  rw [randLineFlowLaw_eq_gaussianReal, randLineFlowLaw_eq_gaussianReal]
  have hstd := sigma_le_norm_flowResponseVec hbal ((privacyNoiseScale_nonneg hε.1.le δ hβ).trans hσ)
  have hcal : β ℓ * √(2 * Real.log (1.25 / δ)) ≤
      ε * ‖WithLp.toLp 2 (fun k ↦ flowResponseVec F.isTree (rhoP F.isTree α) ℓ k * σ k)‖ := by
    have := (div_le_iff₀ hε.1).mp (by simpa only [privacyNoiseScale_apply] using hσ.trans hstd)
    linarith
  exact InformationTheory.isApproxIndistinguishable_gaussianReal_of_sqrt hε.1 hε.2.le hδ.1 hcal hf

/-- Explicit measurable-event probability inequality for per-line marginal active branch flows. -/
theorem measureReal_randLineFlowLaw_le {n : ℕ} (F : DistributionFeeder n)
    {α : Fin (n + 1) → Fin n → ℝ} (hbal : IsBalancedPolicy F.isTree α)
    {ε δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {β σ : Fin n → ℝ} {ℓ : Fin n} (hβ : 0 ≤ β ℓ) (hσ : privacyNoiseScale ε δ β ℓ ≤ σ ℓ)
    {s s' : OPFDispatch n} (hf : |s.fP ℓ - s'.fP ℓ| ≤ β ℓ) {S : Set ℝ} (hS : MeasurableSet S) :
    (randLineFlowLaw F σ s α ℓ).real S ≤ Real.exp ε * (randLineFlowLaw F σ s' α ℓ).real S + δ :=
  ((isApproxIndistinguishable_randLineFlowLaw F hbal hε hδ hβ hσ hf).approxIndistinguishableReal
    hS).1

/-- On any 2-bus radial feeder (`n = 1`), `IsBalancedPolicy` uniquely forces `α 0 0 = 1` and
`α 1 0 = 1` (`α = localPolicy hG`), eliminating dataset-dependent covariance mismatch. -/
theorem eq_of_isBalancedPolicy_fin_one {G : SimpleGraph (Fin 2)} {hG : G.IsTree}
    {α : Fin 2 → Fin 1 → ℝ} (hbal : IsBalancedPolicy hG α) :
    (α 0 0 = 1 ∧ α 1 0 = 1) ∧ α = localPolicy hG := by
  have hup : lineUpstreamNodes hG 0 = {0} := by
    ext j; fin_cases j
    · simp
    · simp [mem_lineUpstreamNodes_iff]
  have hdn : lineDownstreamNodes hG 0 = {1} := by
    ext j; fin_cases j
    · simp [mem_lineDownstreamNodes_iff]
    · exact iff_of_true (succ_mem_lineDownstreamNodes hG 0) (Finset.mem_singleton_self 1)
  have hb := (isBalancedPolicy_iff hG α).mp hbal 0
  rw [hup, hdn, Finset.sum_singleton, Finset.sum_singleton] at hb
  have hl0 : lineParent hG 0 = 0 := by
    have hm := lineParent_mem_lineUpstreamNodes hG 0; rwa [hup, Finset.mem_singleton] at hm
  refine ⟨hb, ?_⟩
  ext i ℓ; obtain rfl := Fin.eq_zero ℓ; rw [localPolicy_apply, hl0]
  fin_cases i <;> simp [hb.1, hb.2]

/-- Pairwise 2-bus (`n = 1`) joint active-flow indistinguishability for any two `IsCCOPFFeasible`
solutions `(D, s, α)` and `(D', s', α')` without fixing `α` or `α'`. -/
theorem isApproxIndistinguishable_twoBus_ccopf {m : ℕ} (F : DistributionFeeder 1)
    (P : FlowPolygon m) {D D' dQ dQ' : Fin 1 → ℝ} {ηG ηU ηF ε δ : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {β σ : Fin 1 → ℝ} (hσ : privacyNoiseScale ε δ β 0 ≤ σ 0)
    {s s' : OPFDispatch 1} {α α' : Fin 2 → Fin 1 → ℝ}
    (hfeas : IsCCOPFFeasible F P D dQ σ ηG ηU ηF s α)
    (hfeas' : IsCCOPFFeasible F P D' dQ' σ ηG ηU ηF s' α')
    (hf : |s.fP 0 - s'.fP 0| ≤ β 0) :
    InformationTheory.IsApproxIndistinguishable ε δ
      (randActiveFlowLaw F σ s α) (randActiveFlowLaw F σ s' α') := by
  have hcal : β 0 * √(2 * Real.log (1.25 / δ)) ≤ ε * σ 0 := by
    have := (div_le_iff₀ hε.1).mp (by simpa only [privacyNoiseScale_apply] using hσ); linarith
  rw [(eq_of_isBalancedPolicy_fin_one ((isCCOPFFeasible_iff ..).mp hfeas).2.1).2,
    (eq_of_isBalancedPolicy_fin_one ((isCCOPFFeasible_iff ..).mp hfeas').2.1).2,
    randActiveFlowLaw_localPolicy_eq_pi, randActiveFlowLaw_localPolicy_eq_pi,
    ← InformationTheory.diagGaussianPiMeasure_def, ← InformationTheory.diagGaussianPiMeasure_def]
  exact InformationTheory.isApproxIndistinguishable_diagGaussianPiMeasure_single
    hε.1 hε.2.le hδ.1 hcal hf fun j hj ↦ absurd (Fin.eq_zero j) hj

/-- Domain-restricted 2-bus (`n = 1`) joint active-flow differential privacy over feasible load
domain `𝒟` without fixing `α D`. -/
theorem isWeightedDifferentiallyPrivateOn_twoBus_ccopf {m : ℕ} (F : DistributionFeeder 1)
    (P : FlowPolygon m) (𝒟 : Set (Fin 1 → ℝ)) (dQ : (Fin 1 → ℝ) → Fin 1 → ℝ)
    {ηG ηU ηF ε δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {β σ : Fin 1 → ℝ} (hσ : privacyNoiseScale ε δ β 0 ≤ σ 0)
    (s : (Fin 1 → ℝ) → OPFDispatch 1) (α : (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ)
    (hfeas : ∀ D ∈ 𝒟, IsCCOPFFeasible F P D (dQ D) σ ηG ηU ηF (s D) (α D))
    (hsens : ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, InformationTheory.WeightedAdjacent β D D' →
      |(s D).fP 0 - (s D').fP 0| ≤ β 0) :
    IsWeightedDifferentiallyPrivateOn 𝒟 β
      (fun D ↦ randActiveFlowLaw F σ (s D) (α D)) ε δ :=
  fun D hD D' hD' hAdj ↦
    isApproxIndistinguishable_twoBus_ccopf F P hε hδ hσ (hfeas D hD) (hfeas D' hD')
      (hsens D hD D' hD' hAdj)

/-- Customer-privacy formulation of `isWeightedDifferentiallyPrivateOn_twoBus_ccopf`. -/
theorem protectsCustomerPrivacyOn_twoBus_ccopf {m : ℕ} (F : DistributionFeeder 1)
    (P : FlowPolygon m) (𝒟 : Set (Fin 1 → ℝ)) (dQ : (Fin 1 → ℝ) → Fin 1 → ℝ)
    {ηG ηU ηF ε δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {β σ : Fin 1 → ℝ} (hσ : privacyNoiseScale ε δ β 0 ≤ σ 0)
    (s : (Fin 1 → ℝ) → OPFDispatch 1) (α : (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ)
    (hfeas : ∀ D ∈ 𝒟, IsCCOPFFeasible F P D (dQ D) σ ηG ηU ηF (s D) (α D))
    (hsens : ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, InformationTheory.WeightedAdjacent β D D' →
      |(s D).fP 0 - (s D').fP 0| ≤ β 0) :
    ProtectsCustomerPrivacyOn 𝒟 β
      (fun D ↦ randActiveFlowLaw F σ (s D) (α D)) ε δ :=
  isWeightedDifferentiallyPrivateOn_twoBus_ccopf F P 𝒟 dQ hε hδ hσ s α hfeas hsens

/-- Explicit non-vacuity witness for 2-bus feasible-domain `CC-OPF` differential privacy: on a
non-degenerate 2-bus radial feeder with injective costs, `IsCCOPFOptimal` solutions exist across
all loads in `𝒟 = {D | D 0 ∈ Set.Icc 0 1}`, `𝒟` contains distinct `β`-adjacent datasets, and the
resulting mechanism satisfies `ProtectsCustomerPrivacyOn`. -/
theorem twoBus_ccopf_privacy_nonvacuous :
    ∃ (F : DistributionFeeder 1) (dQ : (Fin 1 → ℝ) → Fin 1 → ℝ) (β : Fin 1 → ℝ)
      (𝒟 : Set (Fin 1 → ℝ)) (s : (Fin 1 → ℝ) → OPFDispatch 1)
      (α : (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ) (D₀ D₁ : Fin 1 → ℝ),
      let σ := privacyNoiseScale (1 / 2) (1 / 10) β
      (∀ ℓ, 0 < F.r ℓ ∧ 0 < F.x ℓ ∧ 0 < F.fMax ℓ) ∧
      (∀ i, F.gMinP i < F.gMaxP i ∧ F.gMinQ i < F.gMaxQ i ∧
        0 < F.vMin i ∧ F.vMin i < 1 ∧ 1 < F.vMax i ∧ 0 < F.cost i) ∧
      (∀ i, F.tanPhi i = F.tanPhi 0) ∧ 0 < β 0 ∧ 0 < σ 0 ∧
      D₀ ∈ 𝒟 ∧ D₁ ∈ 𝒟 ∧ D₀ ≠ D₁ ∧ InformationTheory.WeightedAdjacent β D₀ D₁ ∧
      (∀ D ∈ 𝒟, IsCCOPFOptimal F diamondFlowPolygon D (dQ D) σ (1 / 20) (1 / 20) (1 / 10)
        (s D) (α D)) ∧
      (∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, InformationTheory.WeightedAdjacent β D D' →
        |(s D).fP 0 - (s D').fP 0| ≤ β 0) ∧
      ProtectsCustomerPrivacyOn 𝒟 β (fun D ↦ randActiveFlowLaw F σ (s D) (α D))
        (1 / 2) (1 / 10) := by
  let F : DistributionFeeder 1 := pathFeeder ![1 / 100] ![1 / 100] ![20] ![-20, 0] ![20, 20]
    ![-20, -20] ![20, 20] ![4 / 5, 4 / 5] ![6 / 5, 6 / 5] ![1, 2] (fun _ ↦ 1 / 2)
  let dQ : (Fin 1 → ℝ) → Fin 1 → ℝ := fun _ ↦ ![0]
  let β : Fin 1 → ℝ := ![1 / 1000]
  let σ : Fin 1 → ℝ := privacyNoiseScale (1 / 2) (1 / 10) β
  let 𝒟 : Set (Fin 1 → ℝ) := {D | D 0 ∈ Set.Icc (0 : ℝ) 1}
  let c₁ : ℝ := zQuantile (1 / 20) * σ 0
  let s : (Fin 1 → ℝ) → OPFDispatch 1 := fun D ↦
    ⟨![D 0 - c₁, c₁], ![0, 0], ![1, 1 - 2 * ((1 / 100) * (D 0 - c₁))], ![D 0 - c₁], ![0]⟩
  let α : (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ := fun _ ↦ localPolicy F.isTree
  let D₀ : Fin 1 → ℝ := ![0]; let D₁ : Fin 1 → ℝ := ![1 / 1000]
  obtain ⟨hr, hx, hfMax, hgMinP, hgMaxP, hgMinQ, hgMaxQ, hvMin, hvMax, hcostF, htanF⟩ :=
    pathFeeder_fields' ![1 / 100] ![1 / 100] ![20] ![-20, 0] ![20, 20] ![-20, -20] ![20, 20]
      ![4 / 5, 4 / 5] ![6 / 5, 6 / 5] ![1, 2] (fun _ ↦ 1 / 2)
  have hσ_pos : 0 < σ 0 :=
    privacyNoiseScale_pos (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num [β])
  have hσ_le : σ 0 ≤ 1 / 100 := by
    refine (privacyNoiseScale_le_of_pos (by norm_num) (by norm_num) (by norm_num [β])).trans ?_
    have := (Real.sqrt_le_sqrt (by norm_num : 2 * (1.25 / (1 / 10 : ℝ) - 1) ≤ 5 ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5))
    simp only [β, cons_val_zero]; linarith
  have hzQ_bd {η B : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) (hB : 0 < B) (hsq : (1 / B) ^ 2 ≤ η) :
      zQuantile η ≤ B := by
    refine (zQuantile_le_inv_sqrt hη).trans ((div_le_iff₀ (Real.sqrt_pos.mpr hη.1)).mpr ?_)
    have h1 := (Real.sqrt_sq (div_nonneg zero_le_one hB.le)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    simpa [mul_inv_cancel₀ hB.ne'] using mul_le_mul_of_nonneg_left h1 hB.le
  have hzG_pos : 0 < zQuantile (1 / 20) := zQuantile_pos_of_mem_Ioo ⟨by norm_num, by norm_num⟩
  have hzG_le : zQuantile (1 / 20) ≤ 5 :=
    hzQ_bd ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
  have hzF_pos : 0 ≤ zQuantile (1 / 10) :=
    zQuantile_nonneg_of_mem_Ioc ⟨by norm_num, by norm_num⟩
  have hzF_le : zQuantile (1 / 10) ≤ 4 :=
    hzQ_bd ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
  have hc₁_nn : 0 ≤ c₁ := mul_nonneg hzG_pos.le hσ_pos.le
  have hc₁_le : c₁ ≤ 1 / 20 := by dsimp only [c₁]; nlinarith
  have hl0 : lineParent F.isTree 0 = 0 := lineParent_pathFeeder _ _ _ _ _ _ _ _ _ _ _ 0
  have hup : lineUpstreamNodes F.isTree 0 = {0} := by ext j; fin_cases j <;> simp
  have hdn : lineDownstreamNodes F.isTree 0 = {1} := by ext j; fin_cases j <;> simp
  have hrp : rootPathLines F.isTree 1 = {0} := by ext ℓ; fin_cases ℓ; simp
  have hdl : downstreamLines F.isTree 0 = ∅ := by ext ℓ; fin_cases ℓ; simp
  have hdn1 : downstreamNodes F.isTree (0 : Fin 1).succ = ∅ := by ext j; fin_cases j <;> simp
  have hrhoP_norm (i : Fin 2) :
      ‖WithLp.toLp 2 (fun k ↦ rhoP F.isTree (localPolicy F.isTree) i k * σ k)‖ = σ 0 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _),
      abs_mul, abs_of_pos hσ_pos]
    fin_cases i
    · simp [rhoP_apply, topologyMatrix_apply, localPolicy_apply, hup]
    · simp [rhoP_apply, topologyMatrix_apply, localPolicy_apply, hdn]
  have hrhoQ_norm (i : Fin 2) :
      ‖WithLp.toLp 2 (fun k ↦ rhoQ F (localPolicy F.isTree) i k * σ k)‖ = σ 0 / 2 := by
    have hq : WithLp.toLp 2 (fun k ↦ rhoQ F (localPolicy F.isTree) i k * σ k) =
        (1 / 2 : ℝ) • WithLp.toLp 2 (fun k ↦ rhoP F.isTree (localPolicy F.isTree) i k * σ k) := by
      ext k; change rhoQ F (localPolicy F.isTree) i k * σ k =
        (1 / 2 : ℝ) * (rhoP F.isTree (localPolicy F.isTree) i k * σ k)
      rw [rhoQ_apply, htanF]; ring
    rw [hq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hrhoP_norm i]; ring
  have hfp0 : flowResponseVec F.isTree (rhoP F.isTree (localPolicy F.isTree)) 0 0 = -1 := by
    rw [flowResponseVec_rhoP_localPolicy]; simp
  have hfq0 : flowResponseVec F.isTree (rhoQ F (localPolicy F.isTree)) 0 0 = -1 / 2 := by
    rw [flowResponseVec_apply, hdn1, Finset.sum_empty, add_zero, show (0 : Fin 1).succ = 1 from rfl,
      rhoQ_apply, htanF, rhoP_apply, topologyMatrix_apply, localPolicy_apply, hl0, hup, hdn]
    norm_num
  have hfeasD (D : Fin 1 → ℝ) (hD : D ∈ 𝒟) :
      IsCCOPFFeasible F diamondFlowPolygon D (dQ D) σ (1 / 20) (1 / 20) (1 / 10)
        (s D) (α D) := by
    obtain ⟨hD0, hD1⟩ := hD
    have hbal : IsDOPFBalanced F D (dQ D) (s D) := by
      rw [isDOPFBalanced_iff]; refine ⟨by simp [s],
        by simp [s, dQ], rfl, fun ℓ ↦ by fin_cases ℓ; simp [hdl, s],
        fun ℓ ↦ by fin_cases ℓ; simp [hdl, s, dQ], fun i ↦ ?_⟩
      obtain rfl := Fin.eq_zero i; change (s D).u 1 = _
      rw [show (0 : Fin 1).succ = 1 from rfl, hrp, Finset.sum_singleton, hr, hx]; simp [s]; ring
    rw [isCCOPFFeasible_iff]
    refine ⟨hbal, isBalancedPolicy_localPolicy F.isTree, fun i ↦ ?_, fun i ↦ ?_, fun ℓ c ↦ ?_⟩
    · dsimp only [α]; rw [hrhoP_norm i, hrhoQ_norm i, hgMinP, hgMaxP, hgMinQ, hgMaxQ]
      have hc₁ : zQuantile (1 / 20) * σ 0 = c₁ := rfl
      refine ⟨?_, ?_, ?_, ?_⟩ <;> fin_cases i <;> dsimp only [s] <;> norm_num <;> linarith
    · obtain rfl := Fin.eq_zero i
      have hv_norm : ‖WithLp.toLp 2 (fun k ↦ voltResponseVec F (localPolicy F.isTree) 0 k * σ k)‖ =
          (3 / 200) * σ 0 := by
        rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, WithLp.ofLp_toLp, Real.norm_eq_abs,
          Real.sqrt_sq (abs_nonneg _), voltResponseVec_apply,
          show (0 : Fin 1).succ = 1 from rfl, hrp, Finset.sum_singleton, hfp0, hfq0, hr, hx,
          abs_mul, abs_of_pos hσ_pos]
        norm_num
      rw [hv_norm, hvMin, hvMax]; dsimp only [s]; norm_num
      have hzv : zQuantile (1 / 20) * (3 / 200 * σ 0) ≤ 1 / 100 := by nlinarith
      exact ⟨by linarith, by linarith⟩
    · obtain rfl := Fin.eq_zero ℓ
      have hpf :
          |polyFlowResponseVec F diamondFlowPolygon (localPolicy F.isTree) 0 c 0| ≤ 3 / 2 := by
        rw [polyFlowResponseVec_apply, hfp0, hfq0, diamondFlowPolygon_def]
        fin_cases c <;> norm_num
      have hpf_norm : ‖WithLp.toLp 2 (fun k ↦
          polyFlowResponseVec F diamondFlowPolygon (localPolicy F.isTree) 0 c k * σ k)‖ ≤
          (3 / 2) * σ 0 := by
        rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, WithLp.ofLp_toLp, Real.norm_eq_abs,
          Real.sqrt_sq (abs_nonneg _), abs_mul, abs_of_pos hσ_pos]
        exact mul_le_mul_of_nonneg_right hpf hσ_pos.le
      have hzf : zQuantile (1 / 10) *
          ‖WithLp.toLp 2 (fun k ↦ polyFlowResponseVec F diamondFlowPolygon
            (localPolicy F.isTree) 0 c k * σ k)‖ ≤ 1 := by nlinarith
      have hrhs : 1 ≤ -diamondFlowPolygon.γP c * (s D).fP 0 -
          diamondFlowPolygon.γQ c * (s D).fQ 0 - diamondFlowPolygon.γS c * F.fMax 0 := by
        rw [hfMax, diamondFlowPolygon_def]; fin_cases c <;> dsimp only [s] <;> norm_num <;> linarith
      linarith
  have hoptD (D : Fin 1 → ℝ) (hD : D ∈ 𝒟) :
      IsCCOPFOptimal F diamondFlowPolygon D (dQ D) σ (1 / 20) (1 / 20) (1 / 10) (s D) (α D) := by
    rw [isCCOPFOptimal_iff]; refine ⟨hfeasD D hD, fun s' α' hs' ↦ ?_⟩
    obtain ⟨hbal', hpol', hgen', _, _⟩ := (isCCOPFFeasible_iff ..).mp hs'
    have hα' : α' = localPolicy F.isTree := (eq_of_isBalancedPolicy_fin_one hpol').2
    have hg1 := (hgen' 1).2.1
    rw [hα', hrhoP_norm 1, hgMinP] at hg1
    have hg1_ge : c₁ ≤ s'.gP 1 := by dsimp only [c₁]; norm_num at hg1; exact hg1
    have hg0' : s'.gP 0 = D 0 - s'.gP 1 := by
      simpa [Fin.sum_univ_one] using ((isDOPFBalanced_iff F D (dQ D) s').mp hbal').1
    rw [dopfCost_apply, dopfCost_apply, Fin.sum_univ_two, Fin.sum_univ_two, hg0', hcostF]
    dsimp only [s, Fin.succ_zero_eq_one]; norm_num; linarith
  have hsens : ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, InformationTheory.WeightedAdjacent β D D' →
      |(s D).fP 0 - (s D').fP 0| ≤ β 0 := by
    intro D _ D' _ hAdj
    obtain ⟨j, hj, _⟩ := (InformationTheory.weightedAdjacent_iff ..).mp hAdj
    obtain rfl := Fin.eq_zero j; simpa [s] using hj
  refine ⟨F, dQ, β, 𝒟, s, α, D₀, D₁,
    fun ℓ ↦ by rw [hr, hx, hfMax]; fin_cases ℓ; norm_num,
    fun i ↦ by rw [hgMinP, hgMaxP, hgMinQ, hgMaxQ, hvMin, hvMax, hcostF]; fin_cases i <;> norm_num,
    fun i ↦ by rw [htanF],
    by norm_num [β], hσ_pos, by norm_num [𝒟, D₀], by norm_num [𝒟, D₁],
    fun h ↦ by have := congrFun h 0; norm_num [D₀, D₁] at this,
    (InformationTheory.weightedAdjacent_iff β D₀ D₁).mpr
      ⟨0, by norm_num [D₀, D₁, β], fun j hj ↦ absurd (Fin.eq_zero j) hj⟩,
    hoptD, hsens,
    protectsCustomerPrivacyOn_twoBus_ccopf F diamondFlowPolygon 𝒟 dQ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ le_rfl s α
      (fun D hD ↦ ((isCCOPFOptimal_iff ..).mp (hoptD D hD)).1) hsens⟩

/-- On every radial distribution feeder `F`, `localPolicy F.isTree` makes `randActiveFlowLaw`
equal to `InformationTheory.diagGaussianPiMeasure s.fP σ`. -/
theorem randActiveFlowLaw_localPolicy_eq_diagGaussianPiMeasure {n : ℕ} (F : DistributionFeeder n)
    (σ : Fin n → ℝ) (s : OPFDispatch n) :
    randActiveFlowLaw F σ s (localPolicy F.isTree) =
      InformationTheory.diagGaussianPiMeasure s.fP σ := by
  rw [randActiveFlowLaw_localPolicy_eq_pi, InformationTheory.diagGaussianPiMeasure_def]

/-- Arbitrary-tree joint `ℝ^n` active-flow differential privacy under `localPolicy F.isTree` and
spherical noise `σ = fun _ ↦ σ₀` calibrated to `L_2` flow sensitivity `Δ`. -/
theorem isWeightedDifferentiallyPrivate_localPolicy_spherical {n : ℕ} (F : DistributionFeeder n)
    (s : (Fin n → ℝ) → OPFDispatch n) {β : Fin n → ℝ} {Δ σ₀ ε δ : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hcal : Δ * √(2 * Real.log (1.25 / δ)) ≤ ε * σ₀)
    (hsens : HasWeightedL2Sensitivity β (fun D ↦ WithLp.toLp 2 (s D).fP) Δ) :
    InformationTheory.IsWeightedDifferentiallyPrivate β
      (fun D ↦ randActiveFlowLaw F (fun _ ↦ σ₀) (s D) (localPolicy F.isTree)) ε δ := by
  have heucl := InformationTheory.isWeightedDifferentiallyPrivate_multivariateGaussian_smul_one
    hε.1 hε.2.le hδ hcal ((hasWeightedL2Sensitivity_iff ..).mp hsens)
  have hpush := (InformationTheory.isWeightedDifferentiallyPrivate_iff ..).mp
    (heucl.map (WithLp.measurable_ofLp 2 (Fin n → ℝ)))
  rw [InformationTheory.isWeightedDifferentiallyPrivate_iff]; intro D D' hAdj
  have hlaw (X : Fin n → ℝ) :
      (multivariateGaussian (WithLp.toLp 2 (s X).fP)
        ((σ₀ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))).map WithLp.ofLp =
        randActiveFlowLaw F (fun _ ↦ σ₀) (s X) (localPolicy F.isTree) := by
    rw [← InformationTheory.diagGaussianEuclideanMeasure_const_eq_multivariateGaussian,
      InformationTheory.diagGaussianEuclideanMeasure_map_ofLp, WithLp.ofLp_toLp,
      randActiveFlowLaw_localPolicy_eq_diagGaussianPiMeasure]
  rw [← hlaw D, ← hlaw D']; exact hpush D D' hAdj

/-- Domain-restricted arbitrary-tree joint `ℝ^n` active-flow differential privacy under
`localPolicy F.isTree` and spherical noise `σ = fun _ ↦ σ₀` on feasible load domain `𝒟`. -/
theorem isWeightedDifferentiallyPrivateOn_localPolicy_spherical {n : ℕ} (F : DistributionFeeder n)
    (𝒟 : Set (Fin n → ℝ)) (s : (Fin n → ℝ) → OPFDispatch n) {β : Fin n → ℝ} {Δ σ₀ ε δ : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hcal : Δ * √(2 * Real.log (1.25 / δ)) ≤ ε * σ₀)
    (hsens : HasWeightedL2SensitivityOn 𝒟 β (fun D ↦ WithLp.toLp 2 (s D).fP) Δ) :
    IsWeightedDifferentiallyPrivateOn 𝒟 β
      (fun D ↦ randActiveFlowLaw F (fun _ ↦ σ₀) (s D) (localPolicy F.isTree)) ε δ := by
  intro D hD D' hD' hAdj
  have hind := (InformationTheory.isApproxIndistinguishable_multivariateGaussian_smul_one_of_sqrt
    hε.1 hε.2.le hδ hcal (hsens D hD D' hD' hAdj)).map (WithLp.measurable_ofLp 2 (Fin n → ℝ))
  have hlaw (X : Fin n → ℝ) :
      (multivariateGaussian (WithLp.toLp 2 (s X).fP)
        ((σ₀ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))).map WithLp.ofLp =
        randActiveFlowLaw F (fun _ ↦ σ₀) (s X) (localPolicy F.isTree) := by
    rw [← InformationTheory.diagGaussianEuclideanMeasure_const_eq_multivariateGaussian,
      InformationTheory.diagGaussianEuclideanMeasure_map_ofLp, WithLp.ofLp_toLp,
      randActiveFlowLaw_localPolicy_eq_diagGaussianPiMeasure]
  rwa [hlaw D, hlaw D'] at hind

/-- Arbitrary-tree joint `ℝ^n` active-flow differential privacy under `localPolicy F.isTree` and
spherical noise calibrated to `√n * βMax` when per-line flow sensitivity is bounded by `βMax`. -/
theorem isWeightedDifferentiallyPrivate_localPolicy_spherical_of_line_bound {n : ℕ}
    (F : DistributionFeeder n) (s : (Fin n → ℝ) → OPFDispatch n) {β : Fin n → ℝ}
    {βMax σ₀ ε δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hβMax : 0 ≤ βMax)
    (hcal : (√(n : ℝ) * βMax) * √(2 * Real.log (1.25 / δ)) ≤ ε * σ₀)
    (hline : ∀ D D', InformationTheory.WeightedAdjacent β D D' →
      ∀ ℓ : Fin n, |(s D).fP ℓ - (s D').fP ℓ| ≤ βMax) :
    InformationTheory.IsWeightedDifferentiallyPrivate β
      (fun D ↦ randActiveFlowLaw F (fun _ ↦ σ₀) (s D) (localPolicy F.isTree)) ε δ := by
  refine isWeightedDifferentiallyPrivate_localPolicy_spherical F s hε hδ hcal
    ((hasWeightedL2Sensitivity_iff ..).mpr fun D D' hAdj ↦ ?_)
  rw [PiLp.norm_eq_of_L2]
  have hsum : (∑ ℓ : Fin n, ‖(s D).fP ℓ - (s D').fP ℓ‖ ^ 2) ≤ (n : ℝ) * βMax ^ 2 := by
    calc (∑ ℓ : Fin n, ‖(s D).fP ℓ - (s D').fP ℓ‖ ^ 2)
        ≤ ∑ _ : Fin n, βMax ^ 2 := Finset.sum_le_sum fun ℓ _ ↦ by
          rw [Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_nonneg hβMax]; exact hline D D' hAdj ℓ
      _ = (n : ℝ) * βMax ^ 2 := by simp
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hβMax])

/-- Domain-restricted arbitrary-tree joint `ℝ^n` active-flow differential privacy under
`localPolicy F.isTree` and spherical noise calibrated to `√n * βMax` on feasible domain `𝒟`. -/
theorem isWeightedDifferentiallyPrivateOn_localPolicy_spherical_of_line_bound {n : ℕ}
    (F : DistributionFeeder n) (𝒟 : Set (Fin n → ℝ)) (s : (Fin n → ℝ) → OPFDispatch n)
    {β : Fin n → ℝ} {βMax σ₀ ε δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    (hβMax : 0 ≤ βMax) (hcal : (√(n : ℝ) * βMax) * √(2 * Real.log (1.25 / δ)) ≤ ε * σ₀)
    (hline : ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, InformationTheory.WeightedAdjacent β D D' →
      ∀ ℓ : Fin n, |(s D).fP ℓ - (s D').fP ℓ| ≤ βMax) :
    IsWeightedDifferentiallyPrivateOn 𝒟 β
      (fun D ↦ randActiveFlowLaw F (fun _ ↦ σ₀) (s D) (localPolicy F.isTree)) ε δ := by
  refine isWeightedDifferentiallyPrivateOn_localPolicy_spherical F 𝒟 s hε hδ hcal
    ((hasWeightedL2SensitivityOn_iff ..).mpr fun D hD D' hD' hAdj ↦ ?_)
  rw [PiLp.norm_eq_of_L2]
  have hsum : (∑ ℓ : Fin n, ‖(s D).fP ℓ - (s D').fP ℓ‖ ^ 2) ≤ (n : ℝ) * βMax ^ 2 := by
    calc (∑ ℓ : Fin n, ‖(s D).fP ℓ - (s D').fP ℓ‖ ^ 2)
        ≤ ∑ _ : Fin n, βMax ^ 2 := Finset.sum_le_sum fun ℓ _ ↦ by
          rw [Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_nonneg hβMax]
          exact hline D hD D' hD' hAdj ℓ
      _ = (n : ℝ) * βMax ^ 2 := by simp
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hβMax])

/-- Arbitrary-tree joint `ℝ^n` active-flow indistinguishability under `localPolicy F.isTree` and
heterogeneous `σ` whenever only branch `ℓ₀`'s nominal active flow changes. -/
theorem isApproxIndistinguishable_localPolicy_single {n : ℕ} (F : DistributionFeeder n)
    {ε δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {β σ : Fin n → ℝ} {ℓ₀ : Fin n} (hσ : privacyNoiseScale ε δ β ℓ₀ ≤ σ ℓ₀)
    {s s' : OPFDispatch n} (hf₀ : |s.fP ℓ₀ - s'.fP ℓ₀| ≤ β ℓ₀)
    (hfeq : ∀ ℓ : Fin n, ℓ ≠ ℓ₀ → s.fP ℓ = s'.fP ℓ) :
    InformationTheory.IsApproxIndistinguishable ε δ
      (randActiveFlowLaw F σ s (localPolicy F.isTree))
      (randActiveFlowLaw F σ s' (localPolicy F.isTree)) := by
  rw [randActiveFlowLaw_localPolicy_eq_diagGaussianPiMeasure,
    randActiveFlowLaw_localPolicy_eq_diagGaussianPiMeasure]
  have hcal : β ℓ₀ * √(2 * Real.log (1.25 / δ)) ≤ ε * σ ℓ₀ := by
    have := (div_le_iff₀ hε.1).mp (by simpa only [privacyNoiseScale_apply] using hσ); linarith
  exact InformationTheory.isApproxIndistinguishable_diagGaussianPiMeasure_single
    hε.1 hε.2.le hδ.1 hcal hf₀ hfeq

end PrivacyGuarantees

/-! ### 3. Output Perturbation Mechanism and Boundary Infeasibility -/
section OutputPerturbation
variable {n : ℕ}

/-- Output perturbation (OP) active branch-flow release law `fOpt + ξ` with `ξ_ℓ ~ N(0, σ_ℓ^2)`. -/
noncomputable def outputPerturbationFlowLaw (σ fOpt : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  InformationTheory.diagGaussianPiMeasure fOpt σ

theorem outputPerturbationFlowLaw_def (σ fOpt : Fin n → ℝ) :
    outputPerturbationFlowLaw σ fOpt = InformationTheory.diagGaussianPiMeasure fOpt σ := by rfl

/-- The output-perturbation active branch-flow release law is a probability measure. -/
instance instIsProbabilityMeasureOutputPerturbationFlowLaw (σ fOpt : Fin n → ℝ) :
    IsProbabilityMeasure (outputPerturbationFlowLaw σ fOpt) := by
  rw [outputPerturbationFlowLaw_def]; infer_instance

/-- Existence of a deterministic `D-OPF` feasible dispatch realizing perturbed flows `fHatP`. -/
def IsPerturbedFlowRecoverable (F : DistributionFeeder n) (dP dQ fHatP : Fin n → ℝ) : Prop :=
  ∃ s : OPFDispatch n, s.fP = fHatP ∧ IsDOPFFeasible F dP dQ s

theorem isPerturbedFlowRecoverable_def (F : DistributionFeeder n) (dP dQ fHatP : Fin n → ℝ) :
    IsPerturbedFlowRecoverable F dP dQ fHatP =
      (∃ s : OPFDispatch n, s.fP = fHatP ∧ IsDOPFFeasible F dP dQ s) := by rfl

@[simp] theorem isPerturbedFlowRecoverable_iff (F : DistributionFeeder n)
    (dP dQ fHatP : Fin n → ℝ) : IsPerturbedFlowRecoverable F dP dQ fHatP ↔
      ∃ s : OPFDispatch n, s.fP = fHatP ∧ IsDOPFFeasible F dP dQ s := by rfl

/-- When `fOpt ℓ₀` sits at a nonnegative thermal limit `F.fMax ℓ₀` with `0 < σ ℓ₀`, output
perturbation yields an unrecoverable (`D-OPF`-infeasible) flow with probability at least `1 / 2`. -/
theorem half_le_infeasible_outputPerturbation_of_tight_flow (F : DistributionFeeder n)
    (dP dQ σ fOpt : Fin n → ℝ) {ℓ₀ : Fin n} (hfMax : 0 ≤ F.fMax ℓ₀)
    (htight : fOpt ℓ₀ = F.fMax ℓ₀) (hσ : 0 < σ ℓ₀) :
    1 / 2 ≤ (outputPerturbationFlowLaw σ fOpt).real
      {fHatP | ¬ IsPerturbedFlowRecoverable F dP dQ fHatP} := by
  let S : Set (Fin n → ℝ) := (Function.eval ℓ₀) ⁻¹' Set.Ioi (F.fMax ℓ₀)
  have hsub : S ⊆ {fHatP | ¬ IsPerturbedFlowRecoverable F dP dQ fHatP} := fun fHatP hfHat hrec ↦ by
    obtain ⟨s, rfl, hs⟩ := (isPerturbedFlowRecoverable_iff F dP dQ fHatP).mp hrec
    have hth := ((isDOPFFeasible_iff F dP dQ s).mp hs).2.1 ℓ₀
    change F.fMax ℓ₀ < s.fP ℓ₀ at hfHat; nlinarith [sq_nonneg (s.fQ ℓ₀)]
  have hmono : (outputPerturbationFlowLaw σ fOpt).real S ≤
      (outputPerturbationFlowLaw σ fOpt).real
        {fHatP | ¬ IsPerturbedFlowRecoverable F dP dQ fHatP} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hv : (NNReal.mk ((σ ℓ₀) ^ 2) (sq_nonneg (σ ℓ₀))) ≠ 0 := fun h0 ↦
    (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal h0)
  have hS : (outputPerturbationFlowLaw σ fOpt).real S = 1 / 2 := by
    rw [outputPerturbationFlowLaw_def,
      ← MeasureTheory.map_measureReal_apply (measurable_pi_apply ℓ₀) measurableSet_Ioi,
      InformationTheory.diagGaussianPiMeasure_map_eval, htight, ← Set.compl_Iic,
      measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
      TauCeti.Probability.cdf_gaussianReal_self (F.fMax ℓ₀) hv]; ring
  linarith

end OutputPerturbation
end Papers.arxiv_2004_03921
end
