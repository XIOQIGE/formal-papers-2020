module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Zelenko, "Criterion of holomorphy
   with respect to a coupling constant of continuous functions of a perturbed self-adjoint
   operator", arXiv:2012.01070v1, https://arxiv.org/abs/2012.01070v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.Spectral.HolomorphicProjection
public import Papers.arxiv_2012_01070.Defs
import PaperLib.Analysis.Spectral.AnalyticPerturbation.Resolvent
import PaperLib.Analysis.Spectral.HolomorphicCalculus
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.MeasureTheory.Integral.Circle.Integral

/-!
# Section 3 of `arXiv:2012.01070`: HUE, FH, and CLI Properties

Formalization of Section 3 (`sec:properties`) of Leonid Zelenko, *Criterion of holomorphy
with respect to a coupling constant of continuous functions of a perturbed self-adjoint operator*
(`arXiv:2012.01070v1`), establishing the general relations among Holomorphic Unitary Equivalence
(HUE), Functional Holomorphy (FH), and Complex Local Isospectrality (CLI) for bounded self-adjoint
operators on a complex Hilbert space.

## Main results

- `Papers.«arxiv-2012.01070».HasHUEProperty.hasCLIProperty`,
  `Papers.«arxiv-2012.01070».HasHUEProperty.hasFHProperty`,
  `Papers.«arxiv-2012.01070».HasHUEProperty.hasFHProperty_and_hasCLIProperty`:
  **`pHUEimpl`** — HUE implies FH and CLI.
- `Papers.«arxiv-2012.01070».finrank_range_circleRieszProjection_eq_of_spectrum_subset`,
  `Papers.«arxiv-2012.01070».spectrum_eq_of_spectrum_subset_of_isCompactOperator`,
  `Papers.«arxiv-2012.01070».hasCLIProperty_of_spectrum_subset_of_isCompactOperator`:
  **`linc`** — local spectral inclusion under compact perturbation implies local
  isospectrality via Weyl's theorem and constancy of the Riesz spectral projection rank.
- `Papers.«arxiv-2012.01070».HasFHProperty.hasCLIProperty_of_isCompactOperator`:
  **`tFHLSC`** — FH and compactness of `B` imply CLI via the Closed Graph Theorem,
  the Banach–Steinhaus Theorem, and entire test functions.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter Metric Set Topology
open scoped ContinuousFunctionalCalculus Real

namespace Papers.arxiv_2012_01070

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Analytic continuation and spectral helpers -/

private lemma eqOn_ball_of_differentiableOn_of_eq_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {δ : ℝ} (hδ : 0 < δ) {f g : ℂ → E}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) δ))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) δ))
    (heq : ∀ γ : ℝ, |γ| < δ → f (γ : ℂ) = g (γ : ℂ)) :
    Set.EqOn f g (Metric.ball (0 : ℂ) δ) := by
  refine (hf.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd Metric.isOpen_ball) (convex_ball (0 : ℂ) δ).isPreconnected
    (Metric.mem_ball_self hδ) (Filter.frequently_iff.mpr fun {U} hU ↦ ?_)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
  set t : ℝ := min (r / 2) (δ / 2); have ht : 0 < t := lt_min (half_pos hr) (half_pos hδ)
  refine ⟨(t : ℂ), hball ⟨?_, Complex.ofReal_ne_zero.mpr ht.ne'⟩,
    heq t (by rw [abs_of_pos ht]; exact (min_le_right _ _).trans_lt (half_lt_self hδ))⟩
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.le]
  exact (min_le_left _ _).trans_lt (half_lt_self hr)

private lemma differentiableOn_resolvent_of_subset {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {a : R} {s : Set ℂ} (hs : s ⊆ resolventSet ℂ a) :
    DifferentiableOn ℂ (fun z : ℂ ↦ _root_.resolvent a z) s := fun z hz ↦
  ((differentiableAt_inverse (𝕜 := ℂ) (hs hz)).comp z <|
    ((Algebra.linearMap ℂ R).mkContinuous ‖(1 : R)‖ fun w ↦ by
      rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
      exact (norm_smul_le w (1 : R)).trans_eq (mul_comm _ _)).differentiableAt.sub
      (differentiableAt_const a)).differentiableWithinAt

private lemma circleIntegral_resolvent_eq_zero_of_ball_subset {R : Type*} [NormedRing R]
    [NormedAlgebra ℂ R] [CompleteSpace R] {a : R} {μ₀ : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hres : Metric.ball μ₀ ε ⊆ resolventSet ℂ a) :
    (∮ z in C(μ₀, ε / 2), _root_.resolvent a z) = 0 :=
  have hdiff := differentiableOn_resolvent_of_subset hres
  Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable (half_pos hε).le
    Set.countable_empty (hdiff.continuousOn.mono (Metric.closedBall_subset_ball (half_lt_self hε)))
    fun _ hz ↦ hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds
      (Metric.closedBall_subset_ball (half_lt_self hε) (Metric.ball_subset_closedBall hz.1)))

private lemma norm_le_norm_of_mem_spectrum_clm {T : H →L[ℂ] H} {z : ℂ}
    (hz : z ∈ spectrum ℂ T) : ‖z‖ ≤ ‖T‖ :=
  (spectrum.norm_le_norm_mul_of_mem hz).trans (mul_le_of_le_one_right (norm_nonneg T) norm_id_le)

private lemma ofReal_re_eq_of_mem_spectrum_isSelfAdjoint {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) {z : ℂ} (hz : z ∈ spectrum ℂ T) : (z.re : ℂ) = z := by
  obtain ⟨r, -, rfl⟩ : z ∈ algebraMap ℝ ℂ '' spectrum ℝ T :=
    hT.spectrumRestricts.algebraMap_image ▸ hz
  exact Complex.ext rfl (by simp)

omit [CompleteSpace H] in
private lemma isCompactOperator_smul_clm {B : H →L[ℂ] H}
    (hB : IsCompactOperator B) (γ : ℂ) : IsCompactOperator (γ • B) := by
  simpa only [FunLike.coe_smul] using hB.smul γ

/-! ### HUE implies FH and CLI (`pHUEimpl`) -/

section Prop3_4

private lemma exists_unit_holomorphic_conj_of_hasHUEProperty {A B : H →L[ℂ] H}
    (hHUE : HasHUEProperty A B) :
    ∃ σ > 0, ∃ (U : ℝ → unitary (H →L[ℂ] H)) (V : ℂ → H →L[ℂ] H),
      DifferentiableOn ℂ V (Metric.ball (0 : ℂ) σ) ∧
      DifferentiableOn ℂ (fun γ ↦ Ring.inverse (V γ)) (Metric.ball (0 : ℂ) σ) ∧
      (∀ γ ∈ Metric.ball (0 : ℂ) σ, IsUnit (V γ)) ∧
      (∀ γ : ℝ, |γ| < σ → V (γ : ℂ) = (U γ : H →L[ℂ] H)) ∧
      (∀ γ : ℝ, |γ| < σ →
        A + (γ : ℂ) • B =
          (((U γ)⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * A * (U γ : H →L[ℂ] H)) ∧
      (∀ γ ∈ Metric.ball (0 : ℂ) σ, A + γ • B = Ring.inverse (V γ) * A * V γ) := by
  obtain ⟨δ, hδ, U, V, hV_diff, hVU, hconj⟩ := (hasHUEProperty_iff A B).mp hHUE
  have hV0_unit : IsUnit (V 0) := by
    have h0 : V 0 = (U 0 : H →L[ℂ] H) := by
      simpa only [Complex.ofReal_zero] using hVU 0 (by simpa only [abs_zero] using hδ)
    exact h0 ▸ ⟨⟨(U 0 : H →L[ℂ] H), star (U 0 : H →L[ℂ] H), (U 0).prop.2, (U 0).prop.1⟩, rfl⟩
  obtain ⟨σ₁, hσ₁, hball_unit⟩ := Metric.mem_nhds_iff.mp
    ((hV_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))).continuousAt
      |>.preimage_mem_nhds (Units.isOpen.mem_nhds hV0_unit))
  set σ : ℝ := min δ σ₁; have hσ : 0 < σ := lt_min hδ hσ₁
  have hV_diff_σ : DifferentiableOn ℂ V (Metric.ball (0 : ℂ) σ) :=
    hV_diff.mono (Metric.ball_subset_ball (min_le_left δ σ₁))
  have hV_unit : ∀ γ ∈ Metric.ball (0 : ℂ) σ, IsUnit (V γ) := fun _ hγ ↦
    hball_unit (Metric.ball_subset_ball (min_le_right δ σ₁) hγ)
  have hVinv_diff : DifferentiableOn ℂ (fun γ ↦ Ring.inverse (V γ)) (Metric.ball (0 : ℂ) σ) :=
    fun γ hγ ↦ ((differentiableAt_inverse (𝕜 := ℂ) (hV_unit γ hγ)).comp γ
      (hV_diff_σ.differentiableAt (Metric.isOpen_ball.mem_nhds hγ))).differentiableWithinAt
  have hintertwine : ∀ γ ∈ Metric.ball (0 : ℂ) σ, V γ * (A + γ • B) = A * V γ :=
    eqOn_ball_of_differentiableOn_of_eq_real hσ
      (hV_diff_σ.mul ((differentiableOn_const A).add (differentiableOn_id.smul_const B)))
      ((differentiableOn_const A).mul hV_diff_σ) fun γ hγ ↦ by
      have hγδ : |γ| < δ := hγ.trans_le (min_le_left δ σ₁)
      rw [hVU γ hγδ, hconj γ hγδ]
      change (U γ : H →L[ℂ] H) * (star (U γ : H →L[ℂ] H) * A * (U γ : H →L[ℂ] H)) =
        A * (U γ : H →L[ℂ] H)
      rw [← mul_assoc, ← mul_assoc, (U γ).prop.2, one_mul]
  refine ⟨σ, hσ, U, V, hV_diff_σ, hVinv_diff, hV_unit,
    fun γ hγ ↦ hVU γ (hγ.trans_le (min_le_left δ σ₁)),
    fun γ hγ ↦ hconj γ (hγ.trans_le (min_le_left δ σ₁)), fun γ hγ ↦ ?_⟩
  calc A + γ • B = (Ring.inverse (V γ) * V γ) * (A + γ • B) := by
        rw [Ring.inverse_mul_cancel _ (hV_unit γ hγ), one_mul]
    _ = Ring.inverse (V γ) * A * V γ := by rw [mul_assoc, hintertwine γ hγ, mul_assoc]

/-- **HUE implies CLI (`pHUEimpl`)**: Holomorphic Unitary Equivalence implies
Complex Local Isospectrality. -/
theorem HasHUEProperty.hasCLIProperty {A B : H →L[ℂ] H} (hHUE : HasHUEProperty A B) :
    HasCLIProperty A B := by
  rw [hasCLIProperty_iff]
  obtain ⟨σ, hσ, _, V, _, _, hV_unit, _, _, hsim⟩ :=
    exists_unit_holomorphic_conj_of_hasHUEProperty hHUE
  refine ⟨σ, hσ, fun γ hγ ↦ ?_⟩
  let u : (H →L[ℂ] H)ˣ := (hV_unit γ hγ).unit
  let e : (H →L[ℂ] H) ≃ₐ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun S ↦ (u⁻¹ : (H →L[ℂ] H)ˣ) * S * (u : (H →L[ℂ] H)ˣ)
      invFun := fun S ↦ (u : (H →L[ℂ] H)ˣ) * S * (u⁻¹ : (H →L[ℂ] H)ˣ)
      left_inv := fun S ↦ by
        simp only [mul_assoc, Units.mul_inv, mul_one]
        rw [← mul_assoc, Units.mul_inv, one_mul]
      right_inv := fun S ↦ by
        simp only [mul_assoc, Units.inv_mul, mul_one]
        rw [← mul_assoc, Units.inv_mul, one_mul]
      map_mul' := fun S₁ S₂ ↦ by
        simp only [mul_assoc, ← mul_assoc (u : H →L[ℂ] H), Units.mul_inv, one_mul]
      map_add' := fun _ _ ↦ by simp only [mul_add, add_mul]
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, Units.inv_mul] }
  have heA : e A = A + γ • B := by
    rw [hsim γ hγ]
    change ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) * A * (u : H →L[ℂ] H) =
      Ring.inverse (V γ) * A * V γ
    rw [← (hV_unit γ hγ).unit_spec, Ring.inverse_unit]
  rw [← heA, AlgEquiv.spectrum_eq e A]

/-- **HUE implies FH (`pHUEimpl`)**: For self-adjoint `A`, Holomorphic Unitary
Equivalence implies Functional Holomorphy. -/
theorem HasHUEProperty.hasFHProperty {A B : H →L[ℂ] H}
    (hHUE : HasHUEProperty A B) (hA : IsSelfAdjoint A) :
    HasFHProperty A B := by
  rw [hasFHProperty_iff]
  obtain ⟨σ, hσ, U, V, hV_diff, hVinv_diff, _, hVU, hconj, _⟩ :=
    exists_unit_holomorphic_conj_of_hasHUEProperty hHUE
  refine ⟨σ, hσ, fun φ hφ ↦ ⟨fun γ ↦ Ring.inverse (V γ) * cfcC φ A * V γ,
    (hVinv_diff.mul (differentiableOn_const (cfcC φ A))).mul hV_diff, fun γ hγ ↦ ?_⟩⟩
  dsimp only; rw [hVU γ hγ]
  have hinv : Ring.inverse (U γ : H →L[ℂ] H) = (((U γ)⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by
    let u : (H →L[ℂ] H)ˣ := ⟨(U γ : H →L[ℂ] H), star (U γ : H →L[ℂ] H), (U γ).prop.2, (U γ).prop.1⟩
    change Ring.inverse (u : H →L[ℂ] H) = star (U γ : H →L[ℂ] H)
    rw [Ring.inverse_unit]; rfl
  rw [hinv, unitary_conj_cfcC (U γ) φ A hA hφ, ← hconj γ hγ]

/-- **`pHUEimpl` (`arXiv:2012.01070v1`)**: The HUE property of a pair `(A, B)`
with self-adjoint `A` implies both the FH property and the CLI property. -/
theorem HasHUEProperty.hasFHProperty_and_hasCLIProperty {A B : H →L[ℂ] H}
    (hHUE : HasHUEProperty A B) (hA : IsSelfAdjoint A) :
    HasFHProperty A B ∧ HasCLIProperty A B :=
  ⟨hHUE.hasFHProperty hA, hHUE.hasCLIProperty⟩

end Prop3_4

/-! ### Local spectral inclusion implies local isospectrality (`linc`) -/

section Lemma3_5

private lemma resolvent_sub_resolvent {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (a : R) {z z₀ : ℂ} (hz : z ∈ resolventSet ℂ a) (hz₀ : z₀ ∈ resolventSet ℂ a) :
    _root_.resolvent a z - _root_.resolvent a z₀ =
      _root_.resolvent a z₀ * algebraMap ℂ R (z₀ - z) * _root_.resolvent a z := by
  have hu0 : (algebraMap ℂ R z₀ - a) * _root_.resolvent a z₀ = 1 :=
    Ring.mul_inverse_cancel _ hz₀
  have hl0 : _root_.resolvent a z₀ * (algebraMap ℂ R z₀ - a) = 1 :=
    Ring.inverse_mul_cancel _ hz₀
  have huz : _root_.resolvent a z * (algebraMap ℂ R z - a) = 1 :=
    Ring.inverse_mul_cancel _ hz
  have huz' : (algebraMap ℂ R z - a) * _root_.resolvent a z = 1 :=
    Ring.mul_inverse_cancel _ hz
  have hmid : (algebraMap ℂ R z₀ - a) * (_root_.resolvent a z - _root_.resolvent a z₀) *
      (algebraMap ℂ R z - a) = algebraMap ℂ R (z₀ - z) := by
    rw [mul_sub (algebraMap ℂ R z₀ - a), sub_mul, hu0, one_mul, mul_assoc, huz, mul_one, map_sub]
    abel
  calc _root_.resolvent a z - _root_.resolvent a z₀
      = _root_.resolvent a z₀ * ((algebraMap ℂ R z₀ - a) *
          (_root_.resolvent a z - _root_.resolvent a z₀) * (algebraMap ℂ R z - a)) *
          _root_.resolvent a z := by
        rw [← mul_assoc, ← mul_assoc, hl0, one_mul, mul_assoc, huz', mul_one]
    _ = _root_.resolvent a z₀ * algebraMap ℂ R (z₀ - z) * _root_.resolvent a z := by rw [hmid]

private lemma differentiableOn_map_resolvent {R Q : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] (a : R) (f : R →+ Q)
    (hf_norm : ∀ x : R, ‖f x‖ = ‖x‖)
    (hf_alg : ∀ (c : ℂ) (x : R), f (algebraMap ℂ R c * x) = c • f x)
    (hnorm_alg : ∀ c : ℂ, ‖algebraMap ℂ R c‖ ≤ ‖c‖)
    {μ₀ : ℂ} {ε : ℝ} (_hε : 0 < ε) (hres : Metric.ball μ₀ ε ⊆ resolventSet ℂ a) :
    DifferentiableOn ℂ (fun z : ℂ ↦ f (_root_.resolvent a z)) (Metric.ball μ₀ ε) := fun z₀ hz₀ ↦ by
  let Rz : ℂ → R := fun z ↦ _root_.resolvent a z
  set δ₀ : ℝ := min (ε - dist z₀ μ₀) (1 / (2 * (‖Rz z₀‖ + 1)))
  have hδ₀ : 0 < δ₀ := lt_min (sub_pos.mpr (Metric.mem_ball.mp hz₀)) (by positivity)
  have hderiv : HasDerivAt (fun z : ℂ ↦ f (Rz z)) (f (-(Rz z₀ * Rz z₀))) z₀ := by
    rw [hasDerivAt_iff_tendsto]
    have hbd : ∀ᶠ z in 𝓝 z₀,
        ‖z - z₀‖⁻¹ * ‖f (Rz z) - f (Rz z₀) - (z - z₀) • f (-(Rz z₀ * Rz z₀))‖ ≤
          2 * ‖Rz z₀‖ ^ 3 * ‖z - z₀‖ := by
      filter_upwards [Metric.ball_mem_nhds z₀ hδ₀] with z hz
      have hz_ball : z ∈ Metric.ball μ₀ ε := Metric.mem_ball.mpr <| by
        have h1 := (Metric.mem_ball.mp hz).trans_le (min_le_left _ _)
        linarith [dist_triangle z z₀ μ₀]
      have hz_half : ‖z - z₀‖ * ‖Rz z₀‖ ≤ 1 / 2 := by
        have h1 : ‖z - z₀‖ < 1 / (2 * (‖Rz z₀‖ + 1)) := by
          simpa only [dist_eq_norm] using (Metric.mem_ball.mp hz).trans_le (min_le_right _ _)
        have h2 : ‖z - z₀‖ * (2 * (‖Rz z₀‖ + 1)) < 1 := (lt_div_iff₀ (by positivity)).mp h1
        nlinarith [norm_nonneg (z - z₀), norm_nonneg (Rz z₀)]
      have hRz_norm : ‖Rz z‖ ≤ 2 * ‖Rz z₀‖ := by
        have h1 : Rz z = Rz z₀ + Rz z₀ * algebraMap ℂ R (z₀ - z) * Rz z := by
          rw [← resolvent_sub_resolvent a (hres hz_ball) (hres hz₀)]; abel
        have hA0 : ‖Rz z₀ * algebraMap ℂ R (z₀ - z)‖ ≤ ‖Rz z₀‖ * ‖z - z₀‖ := by
          have hn := hnorm_alg (z₀ - z); rw [norm_sub_rev] at hn
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
        have hnorm : ‖Rz z‖ ≤ ‖Rz z₀‖ + ‖z - z₀‖ * ‖Rz z₀‖ * ‖Rz z‖ := by
          have hstep := (congrArg Norm.norm h1).trans_le ((norm_add_le _ _).trans
            (add_le_add_right ((norm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right hA0 (norm_nonneg _))) _))
          linarith [show ‖Rz z₀‖ * ‖z - z₀‖ * ‖Rz z‖ = ‖z - z₀‖ * ‖Rz z₀‖ * ‖Rz z‖ by ring]
        have : (1 / 2 : ℝ) * ‖Rz z‖ ≤ (1 - ‖z - z₀‖ * ‖Rz z₀‖) * ‖Rz z‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        linarith
      have hrem_eq : f (Rz z) - f (Rz z₀) - (z - z₀) • f (-(Rz z₀ * Rz z₀)) =
          f (Rz z₀ * algebraMap ℂ R (z - z₀) *
            (Rz z₀ * algebraMap ℂ R (z - z₀) * Rz z)) := by
        rw [← hf_alg (z - z₀) (-(Rz z₀ * Rz z₀)), ← map_sub, ← map_sub]; congr 1
        have h1 := resolvent_sub_resolvent a (hres hz_ball) (hres hz₀)
        rw [← neg_sub z z₀, map_neg, mul_neg, neg_mul] at h1
        calc Rz z - Rz z₀ - algebraMap ℂ R (z - z₀) * -(Rz z₀ * Rz z₀)
            = -(Rz z₀ * algebraMap ℂ R (z - z₀) * Rz z) +
                Rz z₀ * algebraMap ℂ R (z - z₀) * Rz z₀ := by
              rw [mul_neg, sub_neg_eq_add, h1, ← mul_assoc, Algebra.commutes _ (Rz z₀)]
          _ = Rz z₀ * algebraMap ℂ R (z - z₀) * (Rz z₀ - Rz z) := by
              rw [mul_sub]; abel
          _ = Rz z₀ * algebraMap ℂ R (z - z₀) *
                (Rz z₀ * algebraMap ℂ R (z - z₀) * Rz z) := by
              rw [show Rz z₀ - Rz z = -(Rz z - Rz z₀) by abel, h1, neg_neg]
      have hrem_norm : ‖f (Rz z) - f (Rz z₀) - (z - z₀) • f (-(Rz z₀ * Rz z₀))‖ ≤
          2 * ‖Rz z₀‖ ^ 3 * ‖z - z₀‖ ^ 2 := by
        rw [hrem_eq, hf_norm]
        have hA : ‖Rz z₀ * algebraMap ℂ R (z - z₀)‖ ≤ ‖Rz z₀‖ * ‖z - z₀‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hnorm_alg _) (norm_nonneg _))
        exact ((norm_mul_le _ _).trans (mul_le_mul hA
          ((norm_mul_le _ _).trans (mul_le_mul hA hRz_norm (norm_nonneg _) (by positivity)))
          (norm_nonneg _) (by positivity))).trans_eq (by ring)
      by_cases hzz : z = z₀
      · subst hzz; simp only [sub_self, norm_zero, inv_zero, zero_mul, mul_zero, le_rfl]
      · have hz_pos : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzz)
        exact (mul_le_mul_of_nonneg_left hrem_norm (inv_nonneg.mpr hz_pos.le)).trans_eq
          (by have hne := hz_pos.ne'; field_simp [hne])
    have hcont : Continuous (fun z : ℂ ↦ 2 * ‖Rz z₀‖ ^ 3 * ‖z - z₀‖) :=
      continuous_const.mul ((continuous_id.sub continuous_const).norm)
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) hbd
      (by simpa only [sub_self, norm_zero, mul_zero] using hcont.tendsto z₀)
  exact hderiv.differentiableAt.differentiableWithinAt

private lemma isCompactOperator_circleRieszProjection_of_notMem_essentialSpectrum {A : H →L[ℂ] H}
    {μ₀ : ℂ} {ε : ℝ} (hε : 0 < ε) (hnot_ess : μ₀ ∉ essentialSpectrum ℂ A)
    (hgap : ∀ w ∈ spectrum ℂ A, w ∈ Metric.ball μ₀ ε → w = μ₀) :
    IsCompactOperator (circleRieszProjection A μ₀ (ε / 2)) := by
  have hρ : 0 < ε / 2 := half_pos hε
  let K : Submodule ℂ (H →L[ℂ] H) := compactOperator (RingHom.id ℂ) H H
  have : IsClosed (K : Set (H →L[ℂ] H)) := isClosed_setOfPred_isCompactOperator
  let Q := (H →L[ℂ] H) ⧸ K
  let q : (H →L[ℂ] H) →L[ℂ] Q := K.mkQ.mkContinuous 1 fun T ↦ by
    simpa only [one_mul, Submodule.mkQ_apply] using Submodule.Quotient.norm_mk_le K T
  have hq_zero : ∀ T : H →L[ℂ] H, q T = 0 ↔ IsCompactOperator T :=
    fun _ ↦ Submodule.Quotient.mk_eq_zero K
  let toQFun : CalkinAlgebra ℂ H → Q := fun x ↦ q (Classical.choose (calkinMk_surjective x))
  have htoQ_mk : ∀ T : H →L[ℂ] H, toQFun (calkinMk ℂ H T) = q T := fun T ↦ by
    let T' := Classical.choose (calkinMk_surjective (calkinMk ℂ H T))
    have hT' : calkinMk ℂ H T' = calkinMk ℂ H T :=
      Classical.choose_spec (calkinMk_surjective (calkinMk ℂ H T))
    have h0 : ‖q (T' - T)‖ = 0 := by
      have hn0 : ‖calkinMk ℂ H (T' - T)‖ = 0 := by
        rw [map_sub, hT', sub_self, norm_zero]
      rw [norm_calkinMk, essentialNorm_def] at hn0
      exact hn0
    exact sub_eq_zero.mp (by rw [← map_sub]; exact norm_eq_zero.mp h0)
  let toQ : CalkinAlgebra ℂ H →+ Q :=
    { toFun := toQFun
      map_zero' := by rw [← map_zero (calkinMk ℂ H), htoQ_mk, map_zero]
      map_add' := fun x y ↦ by
        obtain ⟨T₁, rfl⟩ := calkinMk_surjective x
        obtain ⟨T₂, rfl⟩ := calkinMk_surjective y
        rw [← map_add, htoQ_mk, htoQ_mk, htoQ_mk, map_add] }
  have htoQ_norm : ∀ x : CalkinAlgebra ℂ H, ‖toQ x‖ = ‖x‖ := fun x ↦ by
    obtain ⟨T, rfl⟩ := calkinMk_surjective x
    change ‖toQFun (calkinMk ℂ H T)‖ = _
    rw [htoQ_mk, norm_calkinMk, essentialNorm_def]; rfl
  have htoQ_alg_mul : ∀ (c : ℂ) (x : CalkinAlgebra ℂ H),
      toQ (algebraMap ℂ (CalkinAlgebra ℂ H) c * x) = c • toQ x := fun c x ↦ by
    obtain ⟨T, rfl⟩ := calkinMk_surjective x
    change toQFun (algebraMap ℂ (CalkinAlgebra ℂ H) c * calkinMk ℂ H T) =
      c • toQFun (calkinMk ℂ H T)
    rw [← AlgHom.commutes (calkinMk ℂ H) c, ← map_mul, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, htoQ_mk, htoQ_mk, map_smul]
  have hnorm_alg : ∀ c : ℂ, ‖algebraMap ℂ (CalkinAlgebra ℂ H) c‖ ≤ ‖c‖ := fun c ↦ by
    rw [← AlgHom.commutes (calkinMk ℂ H) c, Algebra.algebraMap_eq_smul_one, norm_calkinMk]
    exact (essentialNorm_le_opNorm _).trans
      ((norm_smul_le c (1 : H →L[ℂ] H)).trans (mul_le_of_le_one_right (norm_nonneg c) norm_id_le))
  have hres_calk : Metric.ball μ₀ ε ⊆ resolventSet ℂ (calkinMk ℂ H A) := fun z hz ↦
    spectrum.notMem_iff.mp fun hess ↦ by
      rw [← essentialSpectrum_eq_spectrum_calkinMk] at hess
      exact hnot_ess (hgap z (essentialSpectrum_subset_spectrum A hess) hz ▸ hess)
  have hres_sph : Metric.sphere μ₀ (ε / 2) ⊆ resolventSet ℂ A := fun z hz ↦
    spectrum.notMem_iff.mp fun hsp ↦ by
      have hs := Metric.mem_sphere.mp hz
      rw [hgap z hsp (Metric.mem_ball.mpr (hs.trans_lt (half_lt_self hε))), dist_self] at hs
      linarith
  let g : ℂ → Q := fun z ↦ toQ (_root_.resolvent (calkinMk ℂ H A) z)
  have hmap_res : ∀ z ∈ Metric.sphere μ₀ (ε / 2), q (_root_.resolvent A z) = g z := fun z hz ↦ by
    have huc := hres_calk
      (Metric.mem_ball.mpr ((Metric.mem_sphere.mp hz).trans_lt (half_lt_self hε)))
    have hmul : (algebraMap ℂ (CalkinAlgebra ℂ H) z - calkinMk ℂ H A) *
        calkinMk ℂ H (_root_.resolvent A z) = 1 := by
      rw [← AlgHom.commutes (calkinMk ℂ H) z, ← map_sub, ← map_mul, _root_.resolvent,
        Ring.mul_inverse_cancel _ (hres_sph hz), map_one]
    have hmk_eq : calkinMk ℂ H (_root_.resolvent A z) = _root_.resolvent (calkinMk ℂ H A) z := by
      calc calkinMk ℂ H (_root_.resolvent A z)
          = (Ring.inverse (algebraMap ℂ (CalkinAlgebra ℂ H) z - calkinMk ℂ H A) *
              (algebraMap ℂ (CalkinAlgebra ℂ H) z - calkinMk ℂ H A)) *
              calkinMk ℂ H (_root_.resolvent A z) := by rw [Ring.inverse_mul_cancel _ huc, one_mul]
        _ = _root_.resolvent (calkinMk ℂ H A) z := by rw [mul_assoc, hmul, mul_one]; rfl
    change q (_root_.resolvent A z) = toQFun (_root_.resolvent (calkinMk ℂ H A) z)
    rw [← htoQ_mk, hmk_eq]
  have hdiff_g : DifferentiableOn ℂ g (Metric.ball μ₀ ε) :=
    differentiableOn_map_resolvent (calkinMk ℂ H A) toQ htoQ_norm htoQ_alg_mul hnorm_alg hε
      hres_calk
  have hzero : (∮ z in C(μ₀, ε / 2), g z) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hρ.le Set.countable_empty
      (hdiff_g.continuousOn.mono (Metric.closedBall_subset_ball (half_lt_self hε)))
      fun _ hz ↦ hdiff_g.differentiableAt (Metric.isOpen_ball.mem_nhds
        (Metric.closedBall_subset_ball (half_lt_self hε) (Metric.ball_subset_closedBall hz.1)))
  rw [← hq_zero]
  have hint := (differentiableOn_resolvent_of_subset hres_sph).continuousOn.circleIntegrable hρ.le
  rw [circleRieszProjection_def, map_smul, ← q.circleIntegral_comp_comm hint,
    circleIntegral.integral_congr hρ.le hmap_res, hzero, smul_zero]

/-- **Riesz projection rank invariance (`linc`)**: For an isolated discrete spectral point
`μ₀ ∈ spectrum ℂ A \ essentialSpectrum ℂ A`, if `spectrum ℂ (A + γ • B) ⊆ spectrum ℂ A` on
`ball 0 δ`, then for a sufficiently small circle around `μ₀`, the circle Riesz projection
`P γ = circleRieszProjection (A + γ • B) μ₀ (ε / 2)` has constant strictly positive finite rank
`finrank ℂ (range (P γ)) = finrank ℂ (range (P 0)) > 0` throughout `ball 0 δ`. -/
theorem finrank_range_circleRieszProjection_eq_of_spectrum_subset {A B : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) {δ : ℝ} (hδ : 0 < δ)
    (hsub : ∀ γ ∈ Metric.ball (0 : ℂ) δ, spectrum ℂ (A + γ • B) ⊆ spectrum ℂ A)
    {μ₀ : ℂ} (hμ₀ : μ₀ ∈ spectrum ℂ A \ essentialSpectrum ℂ A) :
    ∃ ε > 0, (∀ w ∈ spectrum ℂ A, w ∈ Metric.ball μ₀ ε → w = μ₀) ∧
      ∀ γ ∈ Metric.ball (0 : ℂ) δ,
        Module.finrank ℂ (LinearMap.range
          (circleRieszProjection (A + γ • B) μ₀ (ε / 2)).toLinearMap) =
        Module.finrank ℂ (LinearMap.range
          (circleRieszProjection A μ₀ (ε / 2)).toLinearMap) ∧
        0 < Module.finrank ℂ (LinearMap.range
          (circleRieszProjection (A + γ • B) μ₀ (ε / 2)).toLinearMap) := by
  obtain ⟨hμ₀_spec, hiso, _⟩ :=
    (mem_spectrum_diff_essentialSpectrum_iff_of_isSelfAdjoint hA).mp hμ₀
  obtain ⟨ε, hε, hgap_raw⟩ := Metric.eventually_nhds_iff_ball.mp
    (by rwa [accPt_iff_frequently, not_frequently] at hiso)
  have hgap : ∀ w ∈ spectrum ℂ A, w ∈ Metric.ball μ₀ ε → w = μ₀ := fun w hw hb ↦
    by_contra fun hne ↦ hgap_raw w hb ⟨hne, hw⟩
  have hρ : 0 < ε / 2 := half_pos hε
  have hres : ∀ γ ∈ Metric.ball (0 : ℂ) δ,
      Metric.sphere μ₀ (ε / 2) ⊆ resolventSet ℂ (A + γ • B) := fun γ hγ z hz ↦
    spectrum.notMem_iff.mp fun hsp ↦ by
      have hs := Metric.mem_sphere.mp hz
      rw [hgap z (hsub γ hγ hsp) (Metric.mem_ball.mpr (hs.trans_lt (half_lt_self hε))),
        dist_self] at hs
      linarith
  let P : ℂ → H →L[ℂ] H := fun γ ↦ circleRieszProjection (A + γ • B) μ₀ (ε / 2)
  have hP0_eq : P 0 = circleRieszProjection A μ₀ (ε / 2) := by simp only [P, zero_smul, add_zero]
  have hP0_idem : P 0 * P 0 = P 0 :=
    circleRieszProjection_mul_self hρ (hres 0 (Metric.mem_ball_self hδ))
  have hP0_cpt : IsCompactOperator (P 0) :=
    hP0_eq ▸ isCompactOperator_circleRieszProjection_of_notMem_essentialSpectrum hε hμ₀.2 hgap
  have h1sub_fred : ((1 : H →L[ℂ] H) - P 0).IsFredholm := by
    have hrw : (1 : H →L[ℂ] H) - P 0 = ContinuousLinearMap.id ℂ H + (-P 0) := by
      change (1 : H →L[ℂ] H) - P 0 = 1 + (-P 0); abel
    exact hrw ▸ ContinuousLinearMap.IsFredholm.id.add_of_isCompactOperator
      (by simpa only [FunLike.coe_neg] using hP0_cpt.neg)
  have hfin_P0 : FiniteDimensional ℂ (LinearMap.range (P 0).toLinearMap) := by
    have := h1sub_fred.finite_ker
    refine Submodule.finiteDimensional_of_le (S₂ := ((1 : H →L[ℂ] H) - P 0).ker) ?_
    rintro _ ⟨x, rfl⟩; change ((1 : H →L[ℂ] H) - P 0) (P 0 x) = 0
    rw [sub_apply, one_apply_eq_self, ← mul_apply_eq_comp, hP0_idem, sub_self]
  have hne_P0 : P 0 ≠ 0 := by
    have hball_eq : Metric.ball μ₀ ε ∩ (A.toLinearMap.toPMap ⊤).spectrum = {μ₀} := by
      rw [ContinuousLinearMap.spectrum_toPMap_top]
      ext w; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hb, hs⟩ ↦ hgap w hs hb, by rintro rfl; exact ⟨Metric.mem_ball_self hε, hμ₀_spec⟩⟩
    have hres0 : Metric.sphere μ₀ (ε / 2) ⊆ resolventSet ℂ A := by
      simpa only [zero_smul, add_zero] using hres 0 (Metric.mem_ball_self hδ)
    rw [hP0_eq, circleRieszProjection_eq_rieszProjection hρ.le hres0,
      ← LinearPMap.pointRieszProjection_eq_circleCycle hball_eq hρ (half_lt_self hε)]
    exact LinearPMap.pointRieszProjection_ne_zero
      (LinearPMap.isIsolatedSpectralPoint_iff.mpr ⟨ε, hε, hball_eq⟩)
  have hrank0_pos : 0 < Module.finrank ℂ (LinearMap.range (P 0).toLinearMap) := by
    have : Nontrivial (LinearMap.range (P 0).toLinearMap) :=
      Submodule.nontrivial_iff_ne_bot.mpr fun hbot ↦ hne_P0 (ContinuousLinearMap.ext fun x ↦ by
        have hx : P 0 x ∈ (⊥ : Submodule ℂ H) := hbot ▸ ⟨x, rfl⟩; exact hx)
    exact Module.finrank_pos
  let T : ℂ → ℕ := fun γ ↦ Module.finrank ℂ (LinearMap.range (P γ).toLinearMap)
  have hloc : ∀ γ ∈ Metric.ball (0 : ℂ) δ, ∃ η > 0, Metric.ball γ η ⊆ Metric.ball (0 : ℂ) δ ∧
      ∀ γ' ∈ Metric.ball γ η, T γ' = T γ := fun γ hγ ↦ by
    have hP_cont := (continuousWithinAt_circleRieszProjection hρ.le
      ((continuous_const.add (continuous_id.smul continuous_const)).continuousWithinAt)
      (hres γ hγ)).continuousAt (Metric.isOpen_ball.mem_nhds hγ)
    have hev : ∀ᶠ γ' in 𝓝 γ, γ' ∈ Metric.ball (0 : ℂ) δ ∧
        ‖P γ' - P γ‖ * ‖(2 : ℂ) • P γ - 1‖ < 1 :=
      Filter.Eventually.and (Metric.isOpen_ball.mem_nhds hγ)
        ((((hP_cont.sub continuousAt_const).norm).mul continuousAt_const).eventually_lt
          (g := fun _ ↦ (1 : ℝ)) continuousAt_const
          (by change ‖P γ - P γ‖ * ‖(2 : ℂ) • P γ - 1‖ < 1
              rw [sub_self, norm_zero, zero_mul]; exact zero_lt_one))
    obtain ⟨η, hη, hη_ball⟩ := Metric.eventually_nhds_iff_ball.mp hev
    exact ⟨η, hη, fun γ' hγ' ↦ (hη_ball γ' hγ').1, fun γ' hγ' ↦
      finrank_range_eq_of_isIdempotent_norm_sub_lt
        (circleRieszProjection_mul_self hρ (hres γ' (hη_ball γ' hγ').1))
        (circleRieszProjection_mul_self hρ (hres γ hγ)) (hη_ball γ' hγ').2⟩
  have hU₁ : IsOpen {γ ∈ Metric.ball (0 : ℂ) δ | T γ = T 0} :=
    Metric.isOpen_iff.mpr fun γ ⟨hγ, hTγ⟩ ↦ let ⟨η, hη, hs, hc⟩ := hloc γ hγ
      ⟨η, hη, fun γ' hγ' ↦ ⟨hs hγ', (hc γ' hγ').trans hTγ⟩⟩
  have hU₂ : IsOpen {γ ∈ Metric.ball (0 : ℂ) δ | T γ ≠ T 0} :=
    Metric.isOpen_iff.mpr fun γ ⟨hγ, hTγ⟩ ↦ let ⟨η, hη, hs, hc⟩ := hloc γ hγ
      ⟨η, hη, fun γ' hγ' ↦ ⟨hs hγ', (hc γ' hγ').symm ▸ hTγ⟩⟩
  have hball_U₁ : Metric.ball (0 : ℂ) δ ⊆ {γ ∈ Metric.ball (0 : ℂ) δ | T γ = T 0} :=
    (convex_ball (0 : ℂ) δ).isPreconnected.subset_left_of_subset_union hU₁ hU₂
      (Set.disjoint_iff.mpr fun _ ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ h2 h1)
      (fun γ hγ ↦ by
        by_cases h : T γ = T 0
        · exact Or.inl ⟨hγ, h⟩
        · exact Or.inr ⟨hγ, h⟩)
      ⟨0, Metric.mem_ball_self hδ, ⟨Metric.mem_ball_self hδ, rfl⟩⟩
  refine ⟨ε, hε, hgap, fun γ hγ ↦ ?_⟩
  have hTeq : T γ = T 0 := (hball_U₁ hγ).2
  exact ⟨by change T γ = _; rw [← hP0_eq]; exact hTeq,
    by change 0 < T γ; rw [hTeq]; exact hrank0_pos⟩

/-- **`linc` (`arXiv:2012.01070v1`)**: Let `A, B : H →L[ℂ] H` with `A` self-adjoint
and `B` compact. If `spectrum ℂ (A + γ • B) ⊆ spectrum ℂ A` for all `γ ∈ ball 0 δ`, then
`spectrum ℂ (A + γ • B) = spectrum ℂ A` for all `γ ∈ ball 0 δ`. -/
theorem spectrum_eq_of_spectrum_subset_of_isCompactOperator {A B : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsCompactOperator B) {δ : ℝ} (hδ : 0 < δ)
    (hsub : ∀ γ ∈ Metric.ball (0 : ℂ) δ, spectrum ℂ (A + γ • B) ⊆ spectrum ℂ A) :
    ∀ γ ∈ Metric.ball (0 : ℂ) δ, spectrum ℂ (A + γ • B) = spectrum ℂ A := fun γ hγ ↦
  Set.Subset.antisymm (hsub γ hγ) fun μ₀ hμ₀ ↦ by
    by_cases hess : μ₀ ∈ essentialSpectrum ℂ A
    · have hweyl := essentialSpectrum_add_of_isCompactOperator A (isCompactOperator_smul_clm hB γ)
      exact essentialSpectrum_subset_spectrum (A + γ • B) (hweyl.symm ▸ hess)
    · obtain ⟨ε, hε, hgap, hrank⟩ :=
        finrank_range_circleRieszProjection_eq_of_spectrum_subset hA hδ hsub ⟨hμ₀, hess⟩
      by_contra hnot
      have hP_zero : circleRieszProjection (A + γ • B) μ₀ (ε / 2) = 0 := by
        rw [circleRieszProjection_def,
          circleIntegral_resolvent_eq_zero_of_ball_subset hε fun z hz ↦
            spectrum.notMem_iff.mp fun hsp ↦ hnot (hgap z (hsub γ hγ hsp) hz ▸ hsp), smul_zero]
      have hpos := (hrank γ hγ).2
      rw [hP_zero, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot] at hpos
      exact Nat.lt_irrefl 0 hpos

/-- Corollary of `linc`: local spectral inclusion `spectrum ℂ (A + γ • B) ⊆
spectrum ℂ A` on a disk around `0` implies `HasCLIProperty A B`. -/
theorem hasCLIProperty_of_spectrum_subset_of_isCompactOperator {A B : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsCompactOperator B) {δ : ℝ} (hδ : 0 < δ)
    (hsub : ∀ γ ∈ Metric.ball (0 : ℂ) δ, spectrum ℂ (A + γ • B) ⊆ spectrum ℂ A) :
    HasCLIProperty A B :=
  (hasCLIProperty_iff A B).mpr
    ⟨δ, hδ, spectrum_eq_of_spectrum_subset_of_isCompactOperator hA hB hδ hsub⟩

end Lemma3_5

/-! ### FH and compactness of `B` imply CLI (`tFHLSC`) -/

section Theorem3_6

/-- Clamping map from `ℝ` onto the compact interval `[-M, M]`. -/
def clampMap {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : Set.Icc (-M) M :=
  ⟨max (-M) (min M t), le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clampMap_eq_self {M : ℝ} (hM : 0 ≤ M) {t : ℝ} (ht : t ∈ Set.Icc (-M) M) :
    (clampMap hM t : ℝ) = t := by
  change max (-M) (min M t) = t; rw [min_eq_right ht.2, max_eq_right ht.1]

/-- Continuous extension of `f ∈ C([-M, M], ℂ)` to `ℝ` by clamping outside `[-M, M]`. -/
def clampExt {M : ℝ} (hM : 0 ≤ M) (f : C(Set.Icc (-M) M, ℂ)) : ℝ → ℂ :=
  fun t ↦ f (clampMap hM t)

lemma clampExt_eq_of_mem {M : ℝ} (hM : 0 ≤ M) (f : C(Set.Icc (-M) M, ℂ))
    {t : ℝ} (ht : t ∈ Set.Icc (-M) M) : clampExt hM f t = f ⟨t, ht⟩ := by
  change f (clampMap hM t) = f ⟨t, ht⟩
  congr 1; exact Subtype.ext (clampMap_eq_self hM ht)

lemma continuous_clampExt {M : ℝ} (hM : 0 ≤ M) (f : C(Set.Icc (-M) M, ℂ)) :
    Continuous (clampExt hM f) :=
  f.continuous.comp
    (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _)

private def restrictIcc (M : ℝ) (φ : ℂ → ℂ) (hφ : Continuous φ) : C(Set.Icc (-M) M, ℂ) :=
  ⟨fun t ↦ φ (t.1 : ℂ), hφ.comp (Complex.continuous_ofReal.comp continuous_subtype_val)⟩

private def monomialIcc (M : ℝ) (k : ℕ) : C(Set.Icc (-M) M, ℂ) :=
  ⟨fun t ↦ (t.1 : ℂ) ^ k,
    (continuous_pow k).comp (Complex.continuous_ofReal.comp continuous_subtype_val)⟩

private lemma exists_entire_test_fn {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_ne : (spectrum ℂ A).Nonempty) {lam : ℂ} (hlam : lam ∉ spectrum ℂ A) :
    ∃ φ : ℂ → ℂ, Differentiable ℂ φ ∧ φ lam = 1 ∧ (∀ t : ℝ, ‖φ (t : ℂ)‖ ≤ 1) ∧
      (∀ z ∈ spectrum ℂ A, ‖φ (z.re : ℂ)‖ ≤ Real.exp (-1)) := by
  by_cases him : lam.im ≠ 0
  · have hre : ∀ t : ℝ, (-Complex.I * ((lam.im⁻¹ : ℝ) : ℂ) * ((t : ℂ) - lam)).re = -1 := fun t ↦ by
      simp [Complex.mul_re, Complex.mul_im, inv_mul_cancel₀ him]
    exact ⟨fun z ↦ Complex.exp (-Complex.I * ((lam.im⁻¹ : ℝ) : ℂ) * (z - lam)),
      ((differentiable_id.sub_const lam).const_mul _).cexp,
      by simp only [sub_self, mul_zero, Complex.exp_zero],
      fun t ↦ by rw [Complex.norm_exp, hre]; exact Real.exp_le_one_iff.mpr (by norm_num),
      fun z _ ↦ by rw [Complex.norm_exp, hre]⟩
  · have hlam_eq : (lam.re : ℂ) = lam := Complex.ext rfl (by simp [not_not.mp him])
    set d : ℝ := Metric.infDist lam (spectrum ℂ A)
    have hd_pos : 0 < d := ((spectrum.isClosed A).notMem_iff_infDist_pos hA_ne).mp hlam
    set τ : ℝ := (d ^ 2)⁻¹; have hτ_pos : 0 < τ := inv_pos.mpr (sq_pos_of_pos hd_pos)
    refine ⟨fun z ↦ Complex.exp (-(τ : ℂ) * (z - lam) ^ 2),
      (((differentiable_id.sub_const lam).pow 2).const_mul _).cexp,
      by simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        Complex.exp_zero], fun t ↦ ?_, fun z hz ↦ ?_⟩
    · rw [Complex.norm_exp, ← hlam_eq, ← Complex.ofReal_sub, ← Complex.ofReal_pow,
        ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ_pos.le) (sq_nonneg _))
    · rw [Complex.norm_exp, ← hlam_eq, ← Complex.ofReal_sub, ← Complex.ofReal_pow,
        ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hdist : d ≤ |z.re - lam.re| :=
        (Metric.infDist_le_dist_of_mem (x := lam) hz).trans_eq <| by
          rw [← hlam_eq, ← ofReal_re_eq_of_mem_spectrum_isSelfAdjoint hA hz, dist_eq_norm,
            ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
            Complex.ofReal_re, Complex.ofReal_re]
      have hsq : d ^ 2 ≤ (z.re - lam.re) ^ 2 := by
        simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (z.re - lam.re)]) hdist
      have hmul := mul_le_mul_of_nonneg_left hsq hτ_pos.le
      have h1 : τ * d ^ 2 = 1 := inv_mul_cancel₀ (sq_pos_of_pos hd_pos).ne'
      exact Real.exp_le_exp.mpr (by linarith)

private lemma exists_unit_eigenvector_of_mem_spectrum_diff {A B : H →L[ℂ] H}
    (hB : IsCompactOperator B) {γ lam : ℂ}
    (hlam_pert : lam ∈ spectrum ℂ (A + γ • B)) (hlam_A : lam ∉ spectrum ℂ A) :
    ∃ e : H, ‖e‖ = 1 ∧ (A + γ • B) e = lam • e := by
  have hunit_A : IsUnit (A - lam • (1 : H →L[ℂ] H)) := by
    have h1 : IsUnit (algebraMap ℂ (H →L[ℂ] H) lam - A) := spectrum.notMem_iff.mp hlam_A
    rw [Algebra.algebraMap_eq_smul_one] at h1; simpa only [neg_sub] using h1.neg
  have hweyl : (A + γ • B - lam • (1 : H →L[ℂ] H)).IsWeyl := by
    have hrw : A + γ • B - lam • (1 : H →L[ℂ] H) = (A - lam • (1 : H →L[ℂ] H)) + γ • B := by abel
    exact hrw ▸ hunit_A.isWeyl.add_of_isCompactOperator (isCompactOperator_smul_clm hB γ)
  have hnot_inj : ¬ Function.Injective (A + γ • B - lam • (1 : H →L[ℂ] H)) := fun hinj ↦ by
    obtain ⟨e, he⟩ := hweyl.isFredholm.isInvertible_of_injective_of_index_eq_zero hinj
      hweyl.index_eq_zero
    exact (spectrum.mem_iff.mp hlam_pert) (by
      rw [Algebra.algebraMap_eq_smul_one, ← neg_sub]
      exact (isUnit_iff_bijective.mpr (he ▸ e.bijective)).neg)
  obtain ⟨v, hv_ne, hv_ker⟩ : ∃ v : H, v ≠ 0 ∧ (A + γ • B - lam • (1 : H →L[ℂ] H)) v = 0 := by
    by_contra hall; push Not at hall
    refine hnot_inj fun x y hxy ↦ by_contra fun hne ↦ hall (x - y) (sub_ne_zero.mpr hne) ?_
    rw [map_sub, hxy, sub_self]
  have hAv : (A + γ • B) v = lam • v := by
    rwa [sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero] at hv_ker
  refine ⟨(‖v‖ : ℂ)⁻¹ • v, ?_, by rw [map_smul, hAv, smul_comm]⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]

private lemma exists_holomorphic_continuation_clm {A B : H →L[ℂ] H}
    (hFH : HasFHProperty A B) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    ∃ (δ₁ M r : ℝ), 0 < δ₁ ∧ ∃ (hM : 0 < M), 0 < r ∧ r < δ₁ ∧
      (∀ γ : ℝ, |γ| ≤ δ₁ → ∀ z ∈ spectrum ℂ (A + (γ : ℂ) • B), z.re ∈ Set.Icc (-M) M) ∧
      ∃ L : C(Set.Icc (-M) M, ℂ) →L[ℂ] C(Metric.closedBall (0 : ℂ) r, H →L[ℂ] H),
        (∀ (f : C(Set.Icc (-M) M, ℂ)) (γ : ℝ) (hγ : |γ| ≤ r),
          L f ⟨(γ : ℂ), by simpa [mem_closedBall_zero_iff, Complex.norm_real] using hγ⟩ =
            cfcC (clampExt hM.le f) (A + (γ : ℂ) • B)) ∧
        (∀ f : C(Set.Icc (-M) M, ℂ),
          ∃ Φ : ℂ → H →L[ℂ] H, DifferentiableOn ℂ Φ (Metric.ball (0 : ℂ) δ₁) ∧
            ∀ z : Metric.closedBall (0 : ℂ) r, L f z = Φ z.1) ∧
        (∀ (φ : ℂ → ℂ) (hφ : Differentiable ℂ φ) (γ : Metric.closedBall (0 : ℂ) r),
          L (restrictIcc M φ hφ.continuous) γ = holoCalc Set.univ φ (A + γ.1 • B)) := by
  obtain ⟨δ, hδ, hcont⟩ := (hasFHProperty_iff A B).mp hFH
  set δ₁ := δ / 2; have hδ₁ : 0 < δ₁ := half_pos hδ; have hδ₁_lt : δ₁ < δ := half_lt_self hδ
  set M := ‖A‖ + δ₁ * ‖B‖ + 1; have hM : 0 < M := by positivity
  set r := δ₁ / 2; have hr : 0 < r := half_pos hδ₁; have hr_lt : r < δ₁ := half_lt_self hδ₁
  have hspec_Icc : ∀ γ : ℝ, |γ| ≤ δ₁ →
      ∀ z ∈ spectrum ℂ (A + (γ : ℂ) • B), z.re ∈ Set.Icc (-M) M := fun γ hγ z hz ↦ by
    have hnorm := norm_le_norm_of_mem_spectrum_clm hz
    have hop : ‖A + (γ : ℂ) • B‖ ≤ ‖A‖ + |γ| * ‖B‖ :=
      (norm_add_le A _).trans (by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs])
    have habs := Complex.abs_re_le_norm z
    have hmul := mul_le_mul_of_nonneg_right hγ (norm_nonneg B)
    exact abs_le.mp (by linarith)
  let Φ_of : C(Set.Icc (-M) M, ℂ) → ℂ → H →L[ℂ] H :=
    fun f ↦ Classical.choose (hcont (clampExt hM.le f) (continuous_clampExt hM.le f))
  have hΦ_diff : ∀ f, DifferentiableOn ℂ (Φ_of f) (Metric.ball (0 : ℂ) δ) :=
    fun f ↦ (Classical.choose_spec (hcont (clampExt hM.le f) (continuous_clampExt hM.le f))).1
  have hΦ_real : ∀ f (γ : ℝ), |γ| < δ →
      Φ_of f (γ : ℂ) = cfcC (clampExt hM.le f) (A + (γ : ℂ) • B) :=
    fun f ↦ (Classical.choose_spec (hcont (clampExt hM.le f) (continuous_clampExt hM.le f))).2
  have hcb_sub_δ : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) δ :=
    Metric.closedBall_subset_ball (hr_lt.trans hδ₁_lt)
  let L_lin : C(Set.Icc (-M) M, ℂ) →ₗ[ℂ] C(Metric.closedBall (0 : ℂ) r, H →L[ℂ] H) :=
    { toFun := fun f ↦ ⟨fun z ↦ Φ_of f z.1,
        ((hΦ_diff f).continuousOn.mono hcb_sub_δ).comp_continuous
          continuous_subtype_val fun z ↦ z.2⟩
      map_add' := fun f g ↦ ContinuousMap.ext fun z ↦
        eqOn_ball_of_differentiableOn_of_eq_real hδ (hΦ_diff (f + g))
          ((hΦ_diff f).add (hΦ_diff g)) (fun γ hγ ↦ by
            rw [hΦ_real (f + g) γ hγ, Pi.add_apply, hΦ_real f γ hγ, hΦ_real g γ hγ]
            exact cfcC_add (continuous_clampExt hM.le f) (continuous_clampExt hM.le g))
          (hcb_sub_δ z.2)
      map_smul' := fun c f ↦ ContinuousMap.ext fun z ↦
        eqOn_ball_of_differentiableOn_of_eq_real hδ (hΦ_diff (c • f))
          ((hΦ_diff f).const_smul c) (fun γ hγ ↦ by
            rw [hΦ_real (c • f) γ hγ, Pi.smul_apply, hΦ_real f γ hγ]
            exact cfcC_smul c (continuous_clampExt hM.le f))
          (hcb_sub_δ z.2) }
  have hclosed_graph : ∀ (u : ℕ → C(Set.Icc (-M) M, ℂ)) (f : C(Set.Icc (-M) M, ℂ))
      (Ψ : C(Metric.closedBall (0 : ℂ) r, H →L[ℂ] H)),
      Tendsto u atTop (𝓝 f) → Tendsto (L_lin ∘ u) atTop (𝓝 Ψ) → Ψ = L_lin f := by
    intro u f Ψ hu hLu; classical
    let Ψ_ext : ℂ → H →L[ℂ] H := fun z ↦
      if hz : z ∈ Metric.closedBall (0 : ℂ) r then Ψ ⟨z, hz⟩ else 0
    have hunif :
        TendstoUniformlyOn (fun k z ↦ Φ_of (u k) z) Ψ_ext atTop (Metric.ball (0 : ℂ) r) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp hLu) ε hε] with k hk z hz
      have hz_cb := Metric.ball_subset_closedBall hz
      change dist (if hz' : z ∈ Metric.closedBall (0 : ℂ) r then Ψ ⟨z, hz'⟩ else 0)
        (L_lin (u k) ⟨z, hz_cb⟩) < ε
      rw [dite_eq_left hz_cb, dist_comm]
      exact (ContinuousMap.dist_apply_le_dist (f := L_lin (u k)) (g := Ψ) ⟨z, hz_cb⟩).trans_lt hk
    have hΨ_ball : Set.EqOn Ψ_ext (Φ_of f) (Metric.ball (0 : ℂ) r) :=
      eqOn_ball_of_differentiableOn_of_eq_real hr
        (hunif.tendstoLocallyUniformlyOn.differentiableOn
          (Eventually.of_forall fun k ↦
            (hΦ_diff (u k)).mono (Metric.ball_subset_ball (hr_lt.trans hδ₁_lt).le))
          Metric.isOpen_ball)
        ((hΦ_diff f).mono (Metric.ball_subset_ball (hr_lt.trans hδ₁_lt).le)) fun γ hγ ↦ by
        have hγ_cb : (γ : ℂ) ∈ Metric.closedBall (0 : ℂ) r := by
          simpa [mem_closedBall_zero_iff, Complex.norm_real] using hγ.le
        have hγ_δ : |γ| < δ := hγ.trans (hr_lt.trans hδ₁_lt)
        have ht1 : Tendsto (fun k ↦ Φ_of (u k) (γ : ℂ)) atTop (𝓝 (Ψ_ext (γ : ℂ))) := by
          have ht1' :=
            (ContinuousMap.evalCLM ℂ (⟨(γ : ℂ), hγ_cb⟩ :
              Metric.closedBall (0 : ℂ) r)).continuous.continuousAt.tendsto.comp hLu
          simpa only [Ψ_ext, dite_eq_left hγ_cb, Function.comp_def,
            ContinuousMap.evalCLM_apply, L_lin, LinearMap.coe_mk, AddHom.coe_mk,
            ContinuousMap.coe_mk] using ht1'
        have ht2 : Tendsto (fun k ↦ Φ_of (u k) (γ : ℂ)) atTop (𝓝 (Φ_of f (γ : ℂ))) := by
          rw [Metric.tendsto_nhds]; intro ε hε
          filter_upwards [(Metric.tendsto_nhds.mp hu) ε hε] with k hk
          rw [hΦ_real (u k) γ hγ_δ, hΦ_real f γ hγ_δ, dist_eq_norm,
            ← cfcC_sub (continuous_clampExt hM.le (u k)) (continuous_clampExt hM.le f)]
          exact (norm_cfcC_le (norm_nonneg (u k - f)) fun z _ ↦
            (u k - f).norm_coe_le_norm (clampMap hM.le z.re)).trans_lt (by rwa [← dist_eq_norm])
        exact tendsto_nhds_unique ht1 ht2
    refine ContinuousMap.ext fun z ↦
      (Set.EqOn.closure (s := {w : Metric.closedBall (0 : ℂ) r | w.1 ∈ Metric.ball (0 : ℂ) r})
        (fun w hw ↦ by
          change Ψ ⟨w.1, w.2⟩ = Φ_of f w.1
          simpa only [Ψ_ext, dite_eq_left w.2] using hΨ_ball hw)
        Ψ.continuous (L_lin f).continuous) ?_
    rw [Metric.mem_closure_iff]; intro ε hε
    set t : ℝ := max 0 (1 - ε / (2 * r))
    have ht0 : 0 ≤ t := le_max_left _ _
    have ht1 : t < 1 := max_lt zero_lt_one (sub_lt_self 1 (by positivity))
    have hz_le : ‖z.1‖ ≤ r := mem_closedBall_zero_iff.mp z.2
    have hw_ball : (t : ℂ) * z.1 ∈ Metric.ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
      nlinarith [norm_nonneg z.1]
    refine ⟨⟨(t : ℂ) * z.1, Metric.ball_subset_closedBall hw_ball⟩, hw_ball, ?_⟩
    change dist z.1 ((t : ℂ) * z.1) < ε
    rw [dist_eq_norm, show z.1 - (t : ℂ) * z.1 = ((1 - t : ℝ) : ℂ) * z.1 by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht1.le)]
    have h1t : 1 - t ≤ ε / (2 * r) := by linarith [le_max_right (0 : ℝ) (1 - ε / (2 * r))]
    calc (1 - t) * ‖z.1‖ ≤ (ε / (2 * r)) * r := mul_le_mul h1t hz_le (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp [hr.ne']
      _ < ε := half_lt_self hε
  let L := ContinuousLinearMap.ofSeqClosedGraph hclosed_graph
  have hL_monomial : ∀ (k : ℕ) (γ : Metric.closedBall (0 : ℂ) r),
      L (monomialIcc M k) γ = (A + γ.1 • B) ^ k := fun k γ ↦ by
    have hpow_diff : DifferentiableOn ℂ (fun w : ℂ ↦ (A + w • B) ^ k) (Metric.ball (0 : ℂ) δ₁) :=
      (((differentiable_const A).fun_add
        (differentiable_id.smul_const B)).fun_pow k).differentiableOn
    exact eqOn_ball_of_differentiableOn_of_eq_real hδ₁
      ((hΦ_diff (monomialIcc M k)).mono (Metric.ball_subset_ball hδ₁_lt.le)) hpow_diff
      (fun t ht ↦ by
        rw [hΦ_real (monomialIcc M k) t (ht.trans hδ₁_lt), cfcC_def]
        have hT_sa : IsSelfAdjoint (A + (t : ℂ) • B) := by
          rw [isSelfAdjoint_iff, star_add, star_smul, hA.star_eq, hB.star_eq, Complex.star_def,
            Complex.conj_ofReal]
        have : IsStarNormal (A + (t : ℂ) • B) := hT_sa.isStarNormal
        rw [cfc_congr (g := fun z : ℂ ↦ z ^ k) fun z hz ↦ by
            change ((clampMap hM.le z.re : ℝ) : ℂ) ^ k = z ^ k
            rw [clampMap_eq_self hM.le (hspec_Icc t ht.le z hz),
              ofReal_re_eq_of_mem_spectrum_isSelfAdjoint hT_sa hz],
          cfc_pow_id (A + (t : ℂ) • B) k])
      (Metric.closedBall_subset_ball hr_lt γ.2)
  have hL_entire : ∀ (φ : ℂ → ℂ) (hφ : Differentiable ℂ φ) (γ : Metric.closedBall (0 : ℂ) r),
      L (restrictIcc M φ hφ.continuous) γ = holoCalc Set.univ φ (A + γ.1 • B) := fun φ hφ γ ↦ by
    let c : ℕ → ℂ := fun k ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k φ 0
    have hsum_pt : ∀ z : ℂ, HasSum (fun k ↦ c k * z ^ k) (φ z) := fun z ↦
      (Complex.hasSum_taylorSeries_of_entire hφ 0 z).congr_fun fun k ↦ by
        simp only [c, sub_zero, smul_eq_mul]; ring
    have hsummable_norm : Summable (fun k : ℕ ↦ ‖c k‖ * M ^ k) := by
      have hM1 : (0 : ℝ) < M + 1 := by positivity
      obtain ⟨C₀, hC₀⟩ :=
        (hsum_pt ((M + 1 : ℝ) : ℂ)).summable.tendsto_cofinite_zero.norm.bddAbove_range_of_cofinite
      have hC₀_bound : ∀ k : ℕ, ‖c k‖ * (M + 1) ^ k ≤ C₀ := fun k ↦ by
        have hk : ‖c k * ((M + 1 : ℝ) : ℂ) ^ k‖ ≤ C₀ := hC₀ ⟨k, rfl⟩
        rwa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hM1.le] at hk
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        ((summable_geometric_of_lt_one (div_nonneg hM.le hM1.le)
          ((div_lt_one hM1).mpr (by linarith))).mul_left C₀)
      calc ‖c k‖ * M ^ k = (‖c k‖ * (M + 1) ^ k) * (M / (M + 1)) ^ k := by
              rw [div_pow]; field_simp [pow_ne_zero k hM1.ne']
        _ ≤ C₀ * (M / (M + 1)) ^ k := mul_le_mul_of_nonneg_right (hC₀_bound k) (by positivity)
    have hsummable_C : Summable (fun k : ℕ ↦ c k • monomialIcc M k) :=
      Summable.of_norm_bounded hsummable_norm fun k ↦
        (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ by
          change ‖c k * (t.1 : ℂ) ^ k‖ ≤ ‖c k‖ * M ^ k
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr t.2) k) (norm_nonneg _)
    have hhasSum_C : HasSum (fun k : ℕ ↦ c k • monomialIcc M k)
        (restrictIcc M φ hφ.continuous) := by
      have heq_sum : (∑' k : ℕ, c k • monomialIcc M k) = restrictIcc M φ hφ.continuous :=
        ContinuousMap.ext fun t ↦
          (hsummable_C.hasSum.map (ContinuousMap.evalCLM ℂ t).toAddMonoidHom
            (ContinuousMap.evalCLM ℂ t).continuous).unique (hsum_pt (t.1 : ℂ))
      exact heq_sum ▸ hsummable_C.hasSum
    have hhasSum_L : HasSum (fun k : ℕ ↦ c k • (A + γ.1 • B) ^ k)
        (L (restrictIcc M φ hφ.continuous) γ) :=
      (((hhasSum_C.map L.toAddMonoidHom L.continuous).map
        (ContinuousMap.evalCLM ℂ γ).toAddMonoidHom
        (ContinuousMap.evalCLM ℂ γ).continuous).congr_fun fun k ↦ by
          change c k • (A + γ.1 • B) ^ k = L (c k • monomialIcc M k) γ
          rw [map_smul, ContinuousMap.smul_apply, hL_monomial k γ])
    have hTR : spectrum ℂ (A + γ.1 • B) ⊆ Metric.ball (0 : ℂ) (‖A + γ.1 • B‖ + 1) :=
      fun _ hz ↦ mem_ball_zero_iff.mpr
        ((norm_le_norm_of_mem_spectrum_clm hz).trans_lt (by linarith))
    exact hhasSum_L.unique (holoCalc_hasSum_pow isOpen_univ (Set.subset_univ _) hTR
      hφ.differentiableOn fun z _ ↦ hsum_pt z)
  exact ⟨δ₁, M, r, hδ₁, hM, hr, hr_lt, hspec_Icc, L,
    fun f γ hγ ↦ hΦ_real f γ (hγ.trans_lt (hr_lt.trans hδ₁_lt)),
    fun f ↦ ⟨Φ_of f, (hΦ_diff f).mono (Metric.ball_subset_ball hδ₁_lt.le), fun _ ↦ rfl⟩,
    hL_entire⟩

/-- **`tFHLSC` (`arXiv:2012.01070v1`)**: Let `A, B : H →L[ℂ] H` be bounded
self-adjoint operators on a complex Hilbert space `H`. If the pair `(A, B)` has the Functional
Holomorphy (FH) property and `B` is compact, then `(A, B)` has the Complex Local Isospectrality
(CLI) property. -/
theorem HasFHProperty.hasCLIProperty_of_isCompactOperator {A B : H →L[ℂ] H}
    (hFH : HasFHProperty A B) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hB_comp : IsCompactOperator B) :
    HasCLIProperty A B := by
  by_contra hnot_CLI
  obtain ⟨δ₁, M, r, hδ₁, hM, hr, _, hspec_Icc, L, hL_real, hL_diff, hL_entire⟩ :=
    exists_holomorphic_continuation_clm hFH hA hB
  have hchoose : ∀ n : ℕ, ∃ γ lam : ℂ,
      γ ∈ Metric.ball (0 : ℂ) (r / ((n : ℝ) + 2)) ∧ γ ≠ 0 ∧
        lam ∈ spectrum ℂ (A + γ • B) ∧ lam ∉ spectrum ℂ A := fun n ↦ by
    have hnot_sub : ¬ ∀ γ ∈ Metric.ball (0 : ℂ) (r / ((n : ℝ) + 2)),
        spectrum ℂ (A + γ • B) ⊆ spectrum ℂ A := fun hsub ↦
      hnot_CLI (hasCLIProperty_of_spectrum_subset_of_isCompactOperator hA hB_comp
        (by positivity) hsub)
    push Not at hnot_sub
    obtain ⟨γ, hγ_ball, hsub_not⟩ := hnot_sub
    rw [Set.not_subset] at hsub_not
    obtain ⟨lam, hlam_pert, hlam_A⟩ := hsub_not
    exact ⟨γ, lam, hγ_ball,
      by rintro rfl; rw [zero_smul, add_zero] at hlam_pert; exact hlam_A hlam_pert,
      hlam_pert, hlam_A⟩
  choose γ lam hγ_ball hγ_ne hlam_pert hlam_A using hchoose
  have hγ_cb : ∀ n : ℕ, γ n ∈ Metric.closedBall (0 : ℂ) r := fun n ↦
    mem_closedBall_zero_iff.mpr
      ((mem_ball_zero_iff.mp (hγ_ball n)).le.trans (div_le_self hr.le (by linarith)))
  have hγ_tend : Tendsto γ atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n ↦ norm_nonneg (γ n))
      (fun n ↦ (mem_ball_zero_iff.mp (hγ_ball n)).le) ?_
    have h1 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).const_mul r
    rw [mul_zero] at h1
    exact h1.congr fun n ↦ by simp only [Function.comp_apply]; push_cast; ring
  have h0_cb : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) r := Metric.mem_closedBall_self hr.le
  let evalAt : Metric.closedBall (0 : ℂ) r → (C(Set.Icc (-M) M, ℂ) →L[ℂ] (H →L[ℂ] H)) :=
    fun z ↦ (ContinuousMap.evalCLM ℂ z).comp L
  let diffQuot : ℕ → (C(Set.Icc (-M) M, ℂ) →L[ℂ] (H →L[ℂ] H)) := fun n ↦
    (γ n)⁻¹ • (evalAt ⟨γ n, hγ_cb n⟩ - evalAt ⟨0, h0_cb⟩)
  have hpt_bdd : ∀ f : C(Set.Icc (-M) M, ℂ), ∃ C : ℝ, ∀ n : ℕ, ‖diffQuot n f‖ ≤ C := fun f ↦ by
    obtain ⟨Φ, hΦ_diff, hLΦ⟩ := hL_diff f
    have hslope : Tendsto (fun z : ℂ ↦ z⁻¹ • (Φ z - Φ 0)) (𝓝[≠] 0) (𝓝 (deriv Φ 0)) := by
      have hΦ0 : DifferentiableAt ℂ Φ 0 :=
        hΦ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁))
      simpa only [slope_def_module, zero_add] using
        hasDerivAt_iff_tendsto_slope_zero.mp hΦ0.hasDerivAt
    have htend : Tendsto (fun n ↦ diffQuot n f) atTop (𝓝 (deriv Φ 0)) :=
      (hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ hγ_tend
        (Eventually.of_forall hγ_ne))).congr fun n ↦ by
        change (γ n)⁻¹ • (Φ (γ n) - Φ 0) = (γ n)⁻¹ • (L f ⟨γ n, hγ_cb n⟩ - L f ⟨0, h0_cb⟩)
        rw [hLΦ ⟨γ n, hγ_cb n⟩, hLΦ ⟨0, h0_cb⟩]
    obtain ⟨C, hC⟩ := (Nat.cofinite_eq_atTop ▸ htend.norm).bddAbove_range_of_cofinite
    exact ⟨C, fun n ↦ hC ⟨n, rfl⟩⟩
  obtain ⟨C', hC'⟩ := banach_steinhaus hpt_bdd
  have hA_ne : (spectrum ℂ A).Nonempty := by
    have : Nontrivial (H →L[ℂ] H) := by
      rw [nontrivial_iff]; by_contra hsub; push Not at hsub
      exact (spectrum.mem_iff.mp (hlam_pert 0))
        ⟨⟨_, 0, by rw [mul_zero, hsub 1 0], by rw [zero_mul, hsub 1 0]⟩, rfl⟩
    exact spectrum.nonempty A
  have hlower : ∀ n : ℕ, 1 - Real.exp (-1) ≤ max C' 0 * ‖γ n‖ := fun n ↦ by
    obtain ⟨e, he_norm, he_eig⟩ :=
      exists_unit_eigenvector_of_mem_spectrum_diff hB_comp (hlam_pert n) (hlam_A n)
    obtain ⟨φ, hφ_diff, hφ_lam, hφ_real, hφ_spec⟩ :=
      exists_entire_test_fn hA hA_ne (hlam_A n)
    let φ_r : C(Set.Icc (-M) M, ℂ) := restrictIcc M φ hφ_diff.continuous
    have hφ_r_norm : ‖φ_r‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ hφ_real t.1
    have hcfc_norm : ‖cfcC (clampExt hM.le φ_r) A‖ ≤ Real.exp (-1) :=
      norm_cfcC_le (Real.exp_pos _).le fun z hz ↦ by
        have hz_Icc := hspec_Icc 0 (by simpa only [abs_zero] using hδ₁.le) z
          (by simpa only [Complex.ofReal_zero, zero_smul, add_zero] using hz)
        change ‖φ ((clampMap hM.le z.re : ℝ) : ℂ)‖ ≤ Real.exp (-1)
        rw [clampMap_eq_self hM.le hz_Icc]; exact hφ_spec z hz
    have hL_at_γ : L φ_r ⟨γ n, hγ_cb n⟩ e = e := by
      rw [hL_entire φ hφ_diff ⟨γ n, hγ_cb n⟩,
        holoCalc_apply_eigenvector isOpen_univ (Set.subset_univ _) hφ_diff.differentiableOn he_eig,
        hφ_lam, one_smul]
    have hL_at_0 : L φ_r ⟨0, h0_cb⟩ = cfcC (clampExt hM.le φ_r) A := by
      simpa only [Complex.ofReal_zero, zero_smul, add_zero] using
        hL_real φ_r 0 (by simpa only [abs_zero] using hr.le)
    have hstep1 : 1 - Real.exp (-1) ≤ ‖e - cfcC (clampExt hM.le φ_r) A e‖ := by
      have h1 : ‖cfcC (clampExt hM.le φ_r) A e‖ ≤ Real.exp (-1) :=
        (ContinuousLinearMap.le_opNorm _ _).trans (by rw [he_norm, mul_one]; exact hcfc_norm)
      linarith [norm_sub_norm_le e (cfcC (clampExt hM.le φ_r) A e)]
    have hstep2 : ‖(γ n)⁻¹ • (e - cfcC (clampExt hM.le φ_r) A e)‖ ≤ max C' 0 := by
      have hact : diffQuot n φ_r e = (γ n)⁻¹ • (e - cfcC (clampExt hM.le φ_r) A e) := by
        change ((γ n)⁻¹ • (L φ_r ⟨γ n, hγ_cb n⟩ - L φ_r ⟨0, h0_cb⟩)) e = _
        rw [smul_apply, sub_apply, hL_at_γ, hL_at_0]
      rw [← hact]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [he_norm, mul_one]
      exact (ContinuousLinearMap.le_opNorm _ _).trans <|
        (mul_le_mul ((hC' n).trans (le_max_left _ _)) hφ_r_norm
          (norm_nonneg _) (le_max_right _ _)).trans_eq (mul_one _)
    have hγ_pos : 0 < ‖γ n‖ := norm_pos_iff.mpr (hγ_ne n)
    rw [norm_smul, norm_inv] at hstep2
    have := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hstep1 (inv_nonneg.mpr hγ_pos.le)).trans hstep2) hγ_pos.le
    rwa [mul_assoc, mul_comm (1 - Real.exp (-1)), ← mul_assoc,
      inv_mul_cancel₀ hγ_pos.ne', one_mul] at this
  have hle0 : 1 - Real.exp (-1) ≤ 0 := ge_of_tendsto
    (by simpa only [mul_zero] using
      (tendsto_zero_iff_norm_tendsto_zero.mp hγ_tend).const_mul (max C' 0))
    (Eventually.of_forall hlower)
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

end Theorem3_6

end Papers.arxiv_2012_01070
