module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Carbone, Lamberto Rondoni,
   "Necessary and sufficient conditions for time reversal symmetry in presence of magnetic
   fields", arXiv:2008.05193 (v1), https://arxiv.org/abs/2008.05193, DOI:
   https://doi.org/10.3390/sym12081336. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2008_05193.TimeReversalOps
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Time-Reversal Symmetry of Phase-Space Correlators and Onsager Reciprocal Relations

This module formalizes Section 1 (Eqs. (1.1)–(1.2)), Section 2.1 (Eqs. (2.2)–(2.8)), and
Remarks 2.1–2.2 of Carbone and Rondoni (`arXiv:2008.05193v1`), showing how any measure-preserving
involutive time-reversal operation $\mathcal{M}$ satisfying $\mathcal{M} S^t = S^{-t} \mathcal{M}$
implies the Onsager reciprocal relations without inverting the external magnetic field
$\boldsymbol{B}$.

## Main declarations

* `Papers.arxiv_2008_05193.HasSignature`:
  parity signature $\phi(\mathcal{M} X) = \eta_\phi \phi(X)$ of a phase-space observable.
* `Papers.arxiv_2008_05193.correlator`,
  `Papers.arxiv_2008_05193.weightedCorrelator`:
  equilibrium phase-space time-correlation functions
  $\langle \phi(0)\psi(t)\rangle_{\boldsymbol{B}}$ (Eq. (2.2)).
* `Papers.arxiv_2008_05193.correlator_time_neg`,
  `Papers.arxiv_2008_05193.weightedCorrelator_time_neg`:
  derivation of $\langle \phi(0)\psi(t)\rangle_{\boldsymbol{B}} =
  \eta_\phi \eta_\psi \langle \phi(0)\psi(-t)\rangle_{\boldsymbol{B}}$ (Eqs. (2.3)–(2.4)).
* `Papers.arxiv_2008_05193.correlator_reciprocity`,
  `Papers.arxiv_2008_05193.weightedCorrelator_reciprocity`:
  stationary time-translation step yielding $\langle \phi(0)\psi(t)\rangle_{\boldsymbol{B}} =
  \eta_\phi \eta_\psi \langle \phi(t)\psi(0)\rangle_{\boldsymbol{B}}$ (Eq. (2.5)).
* `Papers.arxiv_2008_05193.casimir_correlator_reciprocity`:
  Kubo–Casimir field-inversion correlator relation
  $\langle \phi(0)\psi(t)\rangle_{\boldsymbol{B}} =
  \eta_\phi \eta_\psi \langle \phi(t)\psi(0)\rangle_{-\boldsymbol{B}}$ (Eqs. (1.1)–(1.2)).
* `Papers.arxiv_2008_05193.greenKuboCoeff`,
  `Papers.arxiv_2008_05193.onsager_reciprocal_relations`:
  Green–Kubo linear transport coefficients $L_{ij} = \eta_i \eta_j L_{ji}$ (Eqs. (2.6)–(2.8)).
* `Papers.arxiv_2008_05193.TimeReversalOp.measurePreserving_phaseMap`,
  `Papers.arxiv_2008_05193.measurePreserving_multiPhaseMap`:
  unit-Jacobian Lebesgue volume preservation of generalized time-reversal operations on phase
  space (`template.tex:102`).
* `Papers.arxiv_2008_05193.weightedCorrelator_domain_reciprocity`,
  `Papers.arxiv_2008_05193.reflection_not_mapsTo_posHalfSpace`:
  confined-domain invariance requirement $\mathcal{M}^{-1}(D) = D$ (Remarks 2.1–2.2).

## Source correspondence

Corresponds to `template.tex` (`arXiv:2008.05193v1`):
* Eqs. (1.1)–(1.2): `casimir_correlator_reciprocity`.
* Eqs. (2.2)–(2.5): `correlator`, `weightedCorrelator`, `correlator_time_neg`,
  `correlator_reciprocity`, `weightedCorrelator_time_neg`, `weightedCorrelator_reciprocity`.
* Eqs. (2.6)–(2.8): `greenKuboCoeff` and `onsager_reciprocal_relations`.
* Remarks 2.1–2.2: `weightedCorrelator_domain_reciprocity` and
  `reflection_not_mapsTo_posHalfSpace`.
-/

public section

namespace Papers.arxiv_2008_05193

open MeasureTheory

/-- An observable $\phi : \Omega \to \mathbb{R}$ has signature $\eta \in \mathbb{R}$ under
$\mathcal{M} : \Omega \to \Omega$ when $\phi(\mathcal{M} X) = \eta \phi(X)$ for all
$X \in \Omega$ (`template.tex:63, 108`). -/
def HasSignature {Ω : Type*} (M : Ω → Ω) (φ : Ω → ℝ) (η : ℝ) : Prop :=
  ∀ x, φ (M x) = η * φ x

@[simp] lemma hasSignature_iff {Ω : Type*} (M : Ω → Ω) (φ : Ω → ℝ) (η : ℝ) :
    HasSignature M φ η ↔ ∀ x, φ (M x) = η * φ x :=
  Iff.rfl

/-- Time-correlation function $\langle \phi(0)\psi(t)\rangle_{\boldsymbol{B}} =
\int_\Omega \phi(X)\psi(S^t X)\,d\mu(X)$ with respect to an equilibrium phase-space measure
$\mu$ (Eq. (2.2)). -/
noncomputable def correlator {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : ℝ → Ω → Ω) (φ ψ : Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ x, φ x * ψ (S t x) ∂μ

/-- Density-weighted phase-space correlator
$\langle \phi(0)\psi(t)\rangle_{\boldsymbol{B}} = \int_\Omega \rho(X)\phi(X)\psi(S^t X)\,d\mu(X)$
with respect to a reference volume measure $\mu$ and equilibrium density $\rho$
(Eq. (2.2)). -/
noncomputable def weightedCorrelator {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ρ φ ψ : Ω → ℝ) (S : ℝ → Ω → Ω) (t : ℝ) : ℝ :=
  ∫ x, ρ x * φ x * ψ (S t x) ∂μ

private def measurableEquivOfInvolution {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → Ω} (hM_meas : Measurable M) (hM_inv : ∀ x, M (M x) = x) : Ω ≃ᵐ Ω where
  toFun := M
  invFun := M
  left_inv := hM_inv
  right_inv := hM_inv
  measurable_toFun := hM_meas
  measurable_invFun := hM_meas

private def measurableEquivFlow {Ω : Type*} [MeasurableSpace Ω]
    {S : ℝ → Ω → Ω} (hS_meas : ∀ t, Measurable (S t))
    (hS_group : ∀ s t x, S s (S t x) = S (s + t) x)
    (hS_zero : ∀ x, S 0 x = x) (t : ℝ) : Ω ≃ᵐ Ω where
  toFun := S t
  invFun := S (-t)
  left_inv x := by rw [hS_group (-t) t x, neg_add_cancel, hS_zero x]
  right_inv x := by rw [hS_group t (-t) x, add_neg_cancel, hS_zero x]
  measurable_toFun := hS_meas t
  measurable_invFun := hS_meas (-t)

/-- Change of variables $X = \mathcal{M} Y$ followed by time-reversal symmetry
$\mathcal{M} S^t = S^{-t} \mathcal{M}$, $\mathcal{M}^2 = I$, and observable signatures
$\eta_\phi, \eta_\psi$ with $\eta_\psi^2 = 1$ yields
$\langle \phi(0)\psi(t)\rangle_{\boldsymbol{B}} =
\eta_\phi \eta_\psi \langle \phi(0)\psi(-t)\rangle_{\boldsymbol{B}}$
(Eqs. (2.3)–(2.4)). -/
theorem correlator_time_neg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : ℝ → Ω → Ω} {M : Ω → Ω}
    (hTRI : IsTimeReversalSymmetry S M)
    (hM_meas : MeasurePreserving M μ μ)
    {φ ψ : Ω → ℝ} {η_φ η_ψ : ℝ}
    (hφ : HasSignature M φ η_φ) (hψ : HasSignature M ψ η_ψ)
    (hη_ψ : η_ψ ^ 2 = 1) (t : ℝ) :
    correlator μ S φ ψ t = η_φ * η_ψ * correlator μ S φ ψ (-t) := by
  unfold correlator
  rcases (isTimeReversalSymmetry_iff S M).mp hTRI with ⟨hTRI_comm, hTRI_inv⟩
  let eM := measurableEquivOfInvolution hM_meas.measurable hTRI_inv
  rw [← hM_meas.integral_comp eM.measurableEmbedding (fun x ↦ φ x * ψ (S t x))]
  have hpoint : ∀ y, φ (M y) * ψ (S t (M y)) = η_φ * η_ψ * (φ y * ψ (S (-t) y)) := by
    intro y
    have hcomm : M (S t (M y)) = S (-t) y := by
      rw [hTRI_comm t (M y), hTRI_inv y]
    have hψ_arg : ψ (S t (M y)) = η_ψ * ψ (S (-t) y) := by
      have h1 := hψ (S t (M y))
      rw [hcomm] at h1
      calc
        ψ (S t (M y)) = 1 * ψ (S t (M y)) := (one_mul _).symm
        _ = (η_ψ ^ 2) * ψ (S t (M y)) := by rw [hη_ψ]
        _ = η_ψ * (η_ψ * ψ (S t (M y))) := by ring
        _ = η_ψ * ψ (S (-t) y) := by rw [h1]
    rw [hφ y, hψ_arg]
    ring
  simp_rw [hpoint]
  rw [MeasureTheory.integral_const_mul]

/-- Combining time-reversal symmetry $\mathcal{M}$ with time-translation invariance of the
equilibrium state ($S^t$ preserves $\mu$) yields the correlator reciprocity relation
$\langle \phi(0)\psi(t)\rangle_{\boldsymbol{B}} =
\eta_\phi \eta_\psi \langle \phi(t)\psi(0)\rangle_{\boldsymbol{B}}$ (Eq. (2.5)). -/
theorem correlator_reciprocity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : ℝ → Ω → Ω} {M : Ω → Ω}
    (hTRI : IsTimeReversalSymmetry S M)
    (hM_meas : MeasurePreserving M μ μ)
    (hS_meas : ∀ t, MeasurePreserving (S t) μ μ)
    (hS_group : ∀ s t x, S s (S t x) = S (s + t) x)
    (hS_zero : ∀ x, S 0 x = x)
    {φ ψ : Ω → ℝ} {η_φ η_ψ : ℝ}
    (hφ : HasSignature M φ η_φ) (hψ : HasSignature M ψ η_ψ)
    (hη_ψ : η_ψ ^ 2 = 1) (t : ℝ) :
    correlator μ S φ ψ t = η_φ * η_ψ * correlator μ S ψ φ t := by
  rw [correlator_time_neg hTRI hM_meas hφ hψ hη_ψ t]
  congr 1
  unfold correlator
  let eS := measurableEquivFlow (fun s ↦ (hS_meas s).measurable) hS_group hS_zero (-t)
  rw [← (hS_meas (-t)).integral_comp eS.measurableEmbedding (fun y ↦ ψ y * φ (S t y))]
  have hpoint : ∀ x, φ x * ψ (S (-t) x) = ψ (S (-t) x) * φ (S t (S (-t) x)) := by
    intro x
    rw [hS_group t (-t) x, add_neg_cancel, hS_zero x, mul_comm]
  simp_rw [hpoint]

/-- Kubo–Casimir field-inversion correlator identity (Eqs. (1.1)–(1.2)): when an involutive
transformation $\mathcal{T}_B$ maps $(S_{\boldsymbol{B}}^t, \mu_{\boldsymbol{B}})$ to
$(S_{-\boldsymbol{B}}^{-t}, \mu_{-\boldsymbol{B}})$, one obtains
$\langle \phi(0)\psi(t)\rangle_{\boldsymbol{B}} =
\eta_\phi \eta_\psi \langle \phi(t)\psi(0)\rangle_{-\boldsymbol{B}}$,
relating two distinct magnetic fields $\boldsymbol{B}$ and $-\boldsymbol{B}$. -/
theorem casimir_correlator_reciprocity {Ω : Type*} [MeasurableSpace Ω]
    {μB μNegB : Measure Ω} {SB SNegB : ℝ → Ω → Ω} {TB : Ω → Ω}
    (hTB_inv : ∀ x, TB (TB x) = x)
    (hTB_conj : ∀ t x, TB (SB t x) = SNegB (-t) (TB x))
    (hTB_meas : MeasurePreserving TB μNegB μB)
    (hSNegB_meas : ∀ t, MeasurePreserving (SNegB t) μNegB μNegB)
    (hSNegB_group : ∀ s t x, SNegB s (SNegB t x) = SNegB (s + t) x)
    (hSNegB_zero : ∀ x, SNegB 0 x = x)
    {φ ψ : Ω → ℝ} {η_φ η_ψ : ℝ}
    (hφ : HasSignature TB φ η_φ) (hψ : HasSignature TB ψ η_ψ)
    (hη_ψ : η_ψ ^ 2 = 1) (t : ℝ) :
    correlator μB SB φ ψ t = η_φ * η_ψ * correlator μNegB SNegB ψ φ t := by
  unfold correlator
  let eTB := measurableEquivOfInvolution hTB_meas.measurable hTB_inv
  rw [← hTB_meas.integral_comp eTB.measurableEmbedding (fun x ↦ φ x * ψ (SB t x))]
  have hpoint : ∀ y, φ (TB y) * ψ (SB t (TB y)) = η_φ * η_ψ * (φ y * ψ (SNegB (-t) y)) := by
    intro y
    have hcomm : TB (SB t (TB y)) = SNegB (-t) y := by
      rw [hTB_conj t (TB y), hTB_inv y]
    have hψ_arg : ψ (SB t (TB y)) = η_ψ * ψ (SNegB (-t) y) := by
      have h1 := hψ (SB t (TB y))
      rw [hcomm] at h1
      calc
        ψ (SB t (TB y)) = 1 * ψ (SB t (TB y)) := (one_mul _).symm
        _ = (η_ψ ^ 2) * ψ (SB t (TB y)) := by rw [hη_ψ]
        _ = η_ψ * (η_ψ * ψ (SB t (TB y))) := by ring
        _ = η_ψ * ψ (SNegB (-t) y) := by rw [h1]
    rw [hφ y, hψ_arg]
    ring
  simp_rw [hpoint]
  rw [MeasureTheory.integral_const_mul]
  congr 1
  let eS := measurableEquivFlow (fun s ↦ (hSNegB_meas s).measurable) hSNegB_group hSNegB_zero (-t)
  rw [← (hSNegB_meas (-t)).integral_comp eS.measurableEmbedding (fun y ↦ ψ y * φ (SNegB t y))]
  have hpoint2 : ∀ x, φ x * ψ (SNegB (-t) x) = ψ (SNegB (-t) x) * φ (SNegB t (SNegB (-t) x)) := by
    intro x
    rw [hSNegB_group t (-t) x, add_neg_cancel, hSNegB_zero x, mul_comm]
  simp_rw [hpoint2]

/-- Density-weighted time-negation step (Eqs. (2.3)–(2.4)): when $\rho$ is even under
$\mathcal{M}$ ($\rho(\mathcal{M} Y) = \rho(Y)$) and $\mathcal{M}$ preserves $\mu$,
$\int_\Omega \rho(X)\phi(X)\psi(S^t X)\,d\mu =
\eta_\phi \eta_\psi \int_\Omega \rho(Y)\phi(Y)\psi(S^{-t} Y)\,d\mu$. -/
theorem weightedCorrelator_time_neg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : ℝ → Ω → Ω} {M : Ω → Ω}
    (hTRI : IsTimeReversalSymmetry S M)
    (hM_meas : MeasurePreserving M μ μ)
    {ρ φ ψ : Ω → ℝ} {η_φ η_ψ : ℝ}
    (hρ_M : ∀ x, ρ (M x) = ρ x)
    (hφ : HasSignature M φ η_φ) (hψ : HasSignature M ψ η_ψ)
    (hη_ψ : η_ψ ^ 2 = 1) (t : ℝ) :
    weightedCorrelator μ ρ φ ψ S t = η_φ * η_ψ * weightedCorrelator μ ρ φ ψ S (-t) := by
  unfold weightedCorrelator
  rcases (isTimeReversalSymmetry_iff S M).mp hTRI with ⟨hTRI_comm, hTRI_inv⟩
  let eM := measurableEquivOfInvolution hM_meas.measurable hTRI_inv
  rw [← hM_meas.integral_comp eM.measurableEmbedding (fun x ↦ ρ x * φ x * ψ (S t x))]
  have hpoint : ∀ y, ρ (M y) * φ (M y) * ψ (S t (M y)) =
      η_φ * η_ψ * (ρ y * φ y * ψ (S (-t) y)) := by
    intro y
    have hcomm : M (S t (M y)) = S (-t) y := by
      rw [hTRI_comm t (M y), hTRI_inv y]
    have hψ_arg : ψ (S t (M y)) = η_ψ * ψ (S (-t) y) := by
      have h1 := hψ (S t (M y))
      rw [hcomm] at h1
      calc
        ψ (S t (M y)) = 1 * ψ (S t (M y)) := (one_mul _).symm
        _ = (η_ψ ^ 2) * ψ (S t (M y)) := by rw [hη_ψ]
        _ = η_ψ * (η_ψ * ψ (S t (M y))) := by ring
        _ = η_ψ * ψ (S (-t) y) := by rw [h1]
    rw [hρ_M y, hφ y, hψ_arg]
    ring
  simp_rw [hpoint]
  rw [MeasureTheory.integral_const_mul]

/-- Density-weighted correlator reciprocity (Eq. (2.5)): when $\rho$ is invariant under both
$\mathcal{M}$ and $S^t$, and both $\mathcal{M}$ and $S^t$ preserve $\mu$,
$\int_\Omega \rho(X)\phi(X)\psi(S^t X)\,d\mu =
\eta_\phi \eta_\psi \int_\Omega \rho(X)\psi(X)\phi(S^t X)\,d\mu$. -/
theorem weightedCorrelator_reciprocity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : ℝ → Ω → Ω} {M : Ω → Ω}
    (hTRI : IsTimeReversalSymmetry S M)
    (hM_meas : MeasurePreserving M μ μ)
    (hS_meas : ∀ t, MeasurePreserving (S t) μ μ)
    (hS_group : ∀ s t x, S s (S t x) = S (s + t) x)
    (hS_zero : ∀ x, S 0 x = x)
    {ρ φ ψ : Ω → ℝ} {η_φ η_ψ : ℝ}
    (hρ_M : ∀ x, ρ (M x) = ρ x)
    (hρ_S : ∀ t x, ρ (S t x) = ρ x)
    (hφ : HasSignature M φ η_φ) (hψ : HasSignature M ψ η_ψ)
    (hη_ψ : η_ψ ^ 2 = 1) (t : ℝ) :
    weightedCorrelator μ ρ φ ψ S t = η_φ * η_ψ * weightedCorrelator μ ρ ψ φ S t := by
  rw [weightedCorrelator_time_neg hTRI hM_meas hρ_M hφ hψ hη_ψ t]
  congr 1
  unfold weightedCorrelator
  let eS := measurableEquivFlow (fun s ↦ (hS_meas s).measurable) hS_group hS_zero (-t)
  rw [← (hS_meas (-t)).integral_comp eS.measurableEmbedding (fun y ↦ ρ y * ψ y * φ (S t y))]
  have hpoint : ∀ x, ρ x * φ x * ψ (S (-t) x) =
      ρ (S (-t) x) * ψ (S (-t) x) * φ (S t (S (-t) x)) := by
    intro x
    rw [hρ_S (-t) x, hS_group t (-t) x, add_neg_cancel, hS_zero x]
    ring
  simp_rw [hpoint]

/-- Green–Kubo linear transport coefficient $L_{ij} = \int_0^\infty
\langle \alpha_i(0)\alpha_j(t)\rangle_{\boldsymbol{B}}\,dt$ (Eqs. (2.6)–(2.7)). -/
noncomputable def greenKuboCoeff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : ℝ → Ω → Ω) {n : ℕ} (α : Fin n → Ω → ℝ) (i j : Fin n) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), correlator μ S (α i) (α j) t

/-- Onsager reciprocal relations $L_{ij} = \eta_i \eta_j L_{ji}$ (Eqs. (2.7)–(2.8)) derived by
integrating the time-reversal correlator identity `correlator_reciprocity` over $t > 0$. -/
theorem onsager_reciprocal_relations {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : ℝ → Ω → Ω} {M : Ω → Ω}
    (hTRI : IsTimeReversalSymmetry S M)
    (hM_meas : MeasurePreserving M μ μ)
    (hS_meas : ∀ t, MeasurePreserving (S t) μ μ)
    (hS_group : ∀ s t x, S s (S t x) = S (s + t) x)
    (hS_zero : ∀ x, S 0 x = x)
    {n : ℕ} {α : Fin n → Ω → ℝ} {η : Fin n → ℝ}
    (hα : ∀ i, HasSignature M (α i) (η i))
    (hη : ∀ i, η i ^ 2 = 1) (i j : Fin n) :
    greenKuboCoeff μ S α i j = η i * η j * greenKuboCoeff μ S α j i := by
  unfold greenKuboCoeff
  have hcorr : ∀ t, correlator μ S (α i) (α j) t =
      η i * η j * correlator μ S (α j) (α i) t :=
    correlator_reciprocity hTRI hM_meas hS_meas hS_group hS_zero (hα i) (hα j) (hη j)
  simp_rw [hcorr]
  rw [MeasureTheory.integral_const_mul]

/-- Linear isometry equivalence on `Euclid3` induced by an orthogonal involution $M \in O(3)$ with
$M^2 = I$. -/
def orthogonalInvolutionEquiv {M : Matrix (Fin 3) (Fin 3) ℝ}
    (h_orth : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (h_sq : M ^ 2 = 1) :
    Euclid3 ≃ₗᵢ[ℝ] Euclid3 where
  toLinearEquiv :=
    { toFun := matMulEuclid3 M
      map_add' := matMulEuclid3_add M
      map_smul' := matMulEuclid3_smul M
      invFun := matMulEuclid3 M
      left_inv := matMulEuclid3_involutive h_sq
      right_inv := matMulEuclid3_involutive h_sq }
  norm_map' := norm_matMulEuclid3_of_orthogonal h_orth

/-- Every generalized time-reversal operation $\mathcal{M}_M$ induces a Lebesgue
measure-preserving map on `Euclid3` (unit Jacobian determinant $\lvert\det \mathcal{M}_M\rvert = 1$,
`template.tex:102`). -/
theorem TimeReversalOp.measurePreserving_matMul (op : TimeReversalOp) :
    MeasurePreserving (matMulEuclid3 op.matrix) volume volume :=
  (orthogonalInvolutionEquiv op.matrix_mem_orthogonalGroup op.matrix_sq_eq_one).measurePreserving

/-- Every generalized time-reversal operation $\mathcal{M}$ preserves Lebesgue volume on the
six-dimensional single-particle phase space `SinglePhasePoint` (`template.tex:102`). -/
theorem TimeReversalOp.measurePreserving_phaseMap (op : TimeReversalOp) :
    MeasurePreserving op.phaseMap volume volume := by
  have h1 : MeasurePreserving (matMulEuclid3 op.matrix) volume volume :=
    op.measurePreserving_matMul
  have h2 : MeasurePreserving (fun p : Euclid3 ↦ -matMulEuclid3 op.matrix p) volume volume :=
    (Measure.measurePreserving_neg volume).comp h1
  have heq : op.phaseMap =
      Prod.map (matMulEuclid3 op.matrix) (fun p : Euclid3 ↦ -matMulEuclid3 op.matrix p) := by
    funext γ
    ext <;> simp
  rw [heq]
  exact h1.prod h2

/-- Every block-diagonal $N$-particle generalized time-reversal operation `multiPhaseMap ops`
preserves Lebesgue volume on the $6N$-dimensional phase space `PhaseSpace N`. -/
theorem measurePreserving_multiPhaseMap {N : ℕ} (ops : Fin N → TimeReversalOp) :
    MeasurePreserving (multiPhaseMap ops) volume volume := by
  have heq : multiPhaseMap ops = fun (Γ : PhaseSpace N) (i : Fin N) ↦ (ops i).phaseMap (Γ i) := by
    funext Γ i
    simp
  rw [heq]
  exact volume_preserving_pi fun i ↦ (ops i).measurePreserving_phaseMap

/-- Confined-domain reciprocity (Remarks 2.1–2.2): when a domain $D \subseteq \Omega$ is
invariant under $\mathcal{M}$ (so $\mathcal{M}$ preserves $\mu|_D$), the restricted correlator
integral over $D$ satisfies the same reciprocity relation. -/
theorem weightedCorrelator_domain_reciprocity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Set Ω} {S : ℝ → Ω → Ω} {M : Ω → Ω}
    (hTRI : IsTimeReversalSymmetry S M)
    (hM_D : MeasurePreserving M (μ.restrict D) (μ.restrict D))
    (hS_D : ∀ t, MeasurePreserving (S t) (μ.restrict D) (μ.restrict D))
    (hS_group : ∀ s t x, S s (S t x) = S (s + t) x)
    (hS_zero : ∀ x, S 0 x = x)
    {ρ φ ψ : Ω → ℝ} {η_φ η_ψ : ℝ}
    (hρ_M : ∀ x, ρ (M x) = ρ x)
    (hρ_S : ∀ t x, ρ (S t x) = ρ x)
    (hφ : HasSignature M φ η_φ) (hψ : HasSignature M ψ η_ψ)
    (hη_ψ : η_ψ ^ 2 = 1) (t : ℝ) :
    weightedCorrelator (μ.restrict D) ρ φ ψ S t =
      η_φ * η_ψ * weightedCorrelator (μ.restrict D) ρ ψ φ S t :=
  weightedCorrelator_reciprocity hTRI hM_D hS_D hS_group hS_zero hρ_M hρ_S hφ hψ hη_ψ t

/-- Geometric obstruction in Remark 2.2: the reflection
$\mathcal{M}_d = \mathrm{diag}(-1, 1, 1)$ does not map the half-space
$\{x \in \mathbb{R}^3 \mid x_0 > 0\}$ into itself. -/
theorem reflection_not_mapsTo_posHalfSpace :
    ¬ Set.MapsTo (matMulEuclid3 (TimeReversalOp.diag false true true).matrix)
      {x : Euclid3 | 0 < x 0} {x : Euclid3 | 0 < x 0} := by
  intro hmaps
  let x₀ : Euclid3 := WithLp.toLp 2 ![1, 0, 0]
  have hx₀ : x₀ ∈ {x : Euclid3 | 0 < x 0} := by
    simp [x₀]
  have hmem := hmaps hx₀
  simp [x₀] at hmem
  linarith

end Papers.arxiv_2008_05193
