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

public import PaperLib.Analysis.HarmonicAnalysis.CalderonZygmund
public import PaperLib.Analysis.Spectral.RieszPerturbation
public import Papers.arxiv_2012_01070.Defs
public import TauCeti.Analysis.Fourier.L2Multiplier
public import TauCeti.Analysis.InnerProductSpace.Sylvester
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.RieszTransform.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Regularized Transformer `Γ_ε`, Limit Transformer `Γ`, and Hardy Riesz Projection

Formalization of the regularized/limit Sylvester transformers (`dfGmep1`, `commeq`),
`prpGmep`, and the Hilbert transform identity of `crholom` (`frmdf`) from Leonid Zelenko,
*Criterion of holomorphy with respect to a coupling constant of continuous functions of a perturbed
self-adjoint operator* (`arXiv:2012.01070v1`).

## Contents

- **Part A (Sylvester transformer `Γ_ε` and SOT limit `Γ`)**:
  - `disjoint_spectrum_add_I_smul`, `isUnit_sylvester_reg`: invertibility of the regularized
    Sylvester operator `Z ↦ (A + iε I) Z - Z A` for self-adjoint `A` and `ε ≠ 0`.
  - `gammaReg`, `eq_gammaReg_iff`, `gammaReg_eq_rosenblumInv`, `gammaReg_eq_contourIntegral`:
    regularized transformer `Γ_ε` and its Rosenblum contour representation (`dfGmep1`).
  - `MemDomGamma`, `gammaLim`, `tendsto_gammaReg_apply`, `commutator_gammaLim`: SOT domain
    `Dom(Γ)`, linear limit transformer `Γ`, and commutator identity `[A, Γ R] = R` (`commeq`).
  - `friedrichs_commutator_plus`, `friedrichs_intertwine_plus`, `friedrichs_commutator_minus`,
    `friedrichs_intertwine_minus`: Friedrichs intertwining equations (`eqpl`–`eqmn1`).
  - `gammaReg_mul_gammaReg`: `prpGmep` (`mainprp`),
    `Γ_ε R₁ · Γ_ε R₂ = Γ_{2ε}(Γ_ε R₁ · R₂ + R₁ · Γ_ε R₂)`.
- **Part B (Hardy Riesz projection `P_+`, regularized `P_{+,ε}`, and Hilbert transform)**:
  - `hardyRieszSymbolLp`, `hardyRieszProj`: Fourier multiplier `P_+` with symbol `1_{[0, ∞)}`.
  - `hardyRieszRegSymbolLp`, `hardyRieszReg`, `coeFn_hardyRieszReg_eq_integral`: regularized
    operator `P_{+,ε}` and its a.e. singular-integral representation (`pepl`).
  - `tendsto_hardyRieszReg_apply`: SOT convergence `P_{+,ε} h → P_+ h` as `ε ↓ 0`.
  - `zelenkoHilbertTransform`, `hardyRieszProj_eq_half_id_add_zelenkoHilbertTransform`,
    `zelenkoHilbertTransform_eq_I_smul_hilbertTransform`: Zelenko's `H = P_+ - P_-` and its
    canonical bridge `H = i • MeasureTheory.hilbertTransform`.
-/

public section

noncomputable section

open scoped ComplexInnerProductSpace ENNReal FourierTransform Topology
open Complex ContinuousLinearMap Filter FourierTransform InnerProductSpace MeasureTheory Set

namespace Papers.arxiv_2012_01070

/-! ### Part A: Regularized Sylvester Transformer `Γ_ε` and Limit Transformer `Γ` -/

section GammaTransformerBase

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma algebraMap_sub_add_smul_one (A : H →L[ℂ] H) (c z : ℂ) :
    algebraMap ℂ (H →L[ℂ] H) z - (A + c • (1 : H →L[ℂ] H)) =
      algebraMap ℂ (H →L[ℂ] H) (z - c) - A := by
  rw [map_sub, Algebra.algebraMap_eq_smul_one]; abel

private lemma mem_spectrum_add_smul_one_iff (A : H →L[ℂ] H) (c z : ℂ) :
    z ∈ spectrum ℂ (A + c • (1 : H →L[ℂ] H)) ↔ z - c ∈ spectrum ℂ A := by
  rw [spectrum.mem_iff, spectrum.mem_iff, algebraMap_sub_add_smul_one]

private lemma resolvent_add_smul_one (A : H →L[ℂ] H) (c μ : ℂ) :
    resolvent (A + c • (1 : H →L[ℂ] H)) μ = resolvent A (μ - c) := by
  rw [resolvent, resolvent, algebraMap_sub_add_smul_one]

/-- **Regularized Sylvester transformer `Γ_ε`** (equations `regeq`–`dfGmep1` in
`arXiv:2012.01070v1`): the inverse of `Z ↦ (A + iε I) Z - Z A` in `ℬ(ℬ(H))`. -/
def gammaReg (A : H →L[ℂ] H) (ε : ℝ) : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  Ring.inverse ((A + (Complex.I * (ε : ℂ)) • (1 : H →L[ℂ] H)).sylvester A)

theorem gammaReg_def (A : H →L[ℂ] H) (ε : ℝ) :
    gammaReg A ε =
      Ring.inverse ((A + (Complex.I * (ε : ℂ)) • (1 : H →L[ℂ] H)).sylvester A) := by
  rw [gammaReg]

/-- **Domain `Dom(Γ)` of the limit transformer `Γ`** (lines 718–730 of `arXiv:2012.01070v1`):
operators `R ∈ ℬ(H)` for which `Γ_ε R` converges in the strong operator topology as `ε ↓ 0`. -/
def MemDomGamma (A R : H →L[ℂ] H) : Prop :=
  ∃ Z : H →L[ℂ] H, ∀ f : H,
    Tendsto (fun ε : ℝ ↦ gammaReg A ε R f) (𝓝[>] (0 : ℝ)) (𝓝 (Z f))

theorem memDomGamma_iff (A R : H →L[ℂ] H) :
    MemDomGamma A R ↔
      ∃ Z : H →L[ℂ] H, ∀ f : H,
        Tendsto (fun ε : ℝ ↦ gammaReg A ε R f) (𝓝[>] (0 : ℝ)) (𝓝 (Z f)) := by
  rw [MemDomGamma]

/-- **Limit transformer `Γ`** (equation `lim`, lines 719–730 of `arXiv:2012.01070v1`):
the strong-operator-topology limit `lim_{ε ↓ 0} Γ_ε R` when `R ∈ Dom(Γ)` (and `0` otherwise). -/
def gammaLim (A R : H →L[ℂ] H) : H →L[ℂ] H := by
  classical
  exact if h : MemDomGamma A R then Classical.choose h else 0

/-- For `R ∈ Dom(Γ)`, `Γ_ε R f → Γ R f` as `ε ↓ 0` for every `f : H`. -/
theorem tendsto_gammaReg_apply {A R : H →L[ℂ] H} (hR : MemDomGamma A R) (f : H) :
    Tendsto (fun ε : ℝ ↦ gammaReg A ε R f) (𝓝[>] (0 : ℝ)) (𝓝 (gammaLim A R f)) := by
  classical
  rw [gammaLim, dite_eq_left hR]
  exact Classical.choose_spec hR f

/-- Uniqueness of the SOT limit `Γ R`. -/
theorem gammaLim_eq_of_tendsto {A R Z : H →L[ℂ] H}
    (hZ : ∀ f : H, Tendsto (fun ε : ℝ ↦ gammaReg A ε R f) (𝓝[>] (0 : ℝ)) (𝓝 (Z f))) :
    gammaLim A R = Z :=
  ContinuousLinearMap.ext fun f ↦ tendsto_nhds_unique (tendsto_gammaReg_apply ⟨Z, hZ⟩ f) (hZ f)

theorem memDomGamma_zero (A : H →L[ℂ] H) : MemDomGamma A 0 :=
  ⟨0, fun _ ↦ by simpa only [map_zero, zero_apply] using tendsto_const_nhds⟩

theorem gammaLim_zero (A : H →L[ℂ] H) : gammaLim A 0 = 0 :=
  gammaLim_eq_of_tendsto fun _ ↦ by simpa only [map_zero, zero_apply] using tendsto_const_nhds

theorem MemDomGamma.add {A R₁ R₂ : H →L[ℂ] H}
    (h₁ : MemDomGamma A R₁) (h₂ : MemDomGamma A R₂) : MemDomGamma A (R₁ + R₂) :=
  ⟨gammaLim A R₁ + gammaLim A R₂, fun f ↦ by
    simpa only [map_add, add_apply] using
      (tendsto_gammaReg_apply h₁ f).add (tendsto_gammaReg_apply h₂ f)⟩

theorem gammaLim_add {A R₁ R₂ : H →L[ℂ] H}
    (h₁ : MemDomGamma A R₁) (h₂ : MemDomGamma A R₂) :
    gammaLim A (R₁ + R₂) = gammaLim A R₁ + gammaLim A R₂ :=
  gammaLim_eq_of_tendsto fun f ↦ by
    simpa only [map_add, add_apply] using
      (tendsto_gammaReg_apply h₁ f).add (tendsto_gammaReg_apply h₂ f)

theorem MemDomGamma.neg {A R : H →L[ℂ] H} (hR : MemDomGamma A R) : MemDomGamma A (-R) :=
  ⟨-gammaLim A R, fun f ↦ by
    simpa only [map_neg, neg_apply] using (tendsto_gammaReg_apply hR f).neg⟩

theorem gammaLim_neg {A R : H →L[ℂ] H} (hR : MemDomGamma A R) :
    gammaLim A (-R) = -gammaLim A R :=
  gammaLim_eq_of_tendsto fun f ↦ by
    simpa only [map_neg, neg_apply] using (tendsto_gammaReg_apply hR f).neg

theorem MemDomGamma.sub {A R₁ R₂ : H →L[ℂ] H}
    (h₁ : MemDomGamma A R₁) (h₂ : MemDomGamma A R₂) : MemDomGamma A (R₁ - R₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

theorem gammaLim_sub {A R₁ R₂ : H →L[ℂ] H}
    (h₁ : MemDomGamma A R₁) (h₂ : MemDomGamma A R₂) :
    gammaLim A (R₁ - R₂) = gammaLim A R₁ - gammaLim A R₂ := by
  rw [sub_eq_add_neg, gammaLim_add h₁ h₂.neg, gammaLim_neg h₂, sub_eq_add_neg]

theorem MemDomGamma.smul {A R : H →L[ℂ] H} (c : ℂ) (hR : MemDomGamma A R) :
    MemDomGamma A (c • R) :=
  ⟨c • gammaLim A R, fun f ↦ by
    simpa only [map_smul, smul_apply] using (tendsto_gammaReg_apply hR f).const_smul c⟩

theorem gammaLim_smul {A R : H →L[ℂ] H} (c : ℂ) (hR : MemDomGamma A R) :
    gammaLim A (c • R) = c • gammaLim A R :=
  gammaLim_eq_of_tendsto fun f ↦ by
    simpa only [map_smul, smul_apply] using (tendsto_gammaReg_apply hR f).const_smul c

end GammaTransformerBase

section GammaTransformerSelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every point in the complex spectrum of a bounded self-adjoint operator is real. -/
theorem im_eq_zero_of_mem_spectrum_selfAdjoint {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {z : ℂ} (hz : z ∈ spectrum ℂ A) : z.im = 0 := by
  have hz_mem : z ∈ algebraMap ℝ ℂ '' spectrum ℝ A :=
    hA.spectrumRestricts.algebraMap_image ▸ hz
  obtain ⟨r, -, rfl⟩ := hz_mem
  exact Complex.ofReal_im r

/-- For a bounded self-adjoint operator `A` and any nonzero real `ε`, the spectra of
`A + (iε) • 1` and `A` are disjoint (`spcond` in `arXiv:2012.01070v1`). -/
theorem disjoint_spectrum_add_I_smul {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : ε ≠ 0) :
    Disjoint (spectrum ℂ (A + (Complex.I * (ε : ℂ)) • (1 : H →L[ℂ] H))) (spectrum ℂ A) := by
  rw [Set.disjoint_left]
  intro z hzD hzA
  have hz_im : z.im = 0 := im_eq_zero_of_mem_spectrum_selfAdjoint hA hzA
  have hshift_im : (z - Complex.I * (ε : ℂ)).im = 0 :=
    im_eq_zero_of_mem_spectrum_selfAdjoint hA ((mem_spectrum_add_smul_one_iff A _ z).mp hzD)
  simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
    Complex.I_im, Complex.ofReal_re, one_mul, zero_add, hz_im, zero_sub, neg_eq_zero] at hshift_im
  exact hε hshift_im

/-- The regularized Sylvester operator `Z ↦ (A + iε I) Z - Z A` is invertible for self-adjoint
`A` and `ε ≠ 0`. -/
theorem isUnit_sylvester_reg {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {ε : ℝ} (hε : ε ≠ 0) :
    IsUnit ((A + (Complex.I * (ε : ℂ)) • (1 : H →L[ℂ] H)).sylvester A) :=
  ContinuousLinearMap.isUnit_sylvester_of_disjoint_spectrum (disjoint_spectrum_add_I_smul hA hε)

/-- For self-adjoint `A` and `ε ≠ 0`, `Z = Γ_ε R` satisfies `(A + iε I) Z - Z A = R` (`regeq`). -/
theorem sylvester_reg_gammaReg {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {ε : ℝ} (hε : ε ≠ 0)
    (R : H →L[ℂ] H) :
    (A + (Complex.I * (ε : ℂ)) • (1 : H →L[ℂ] H)) * gammaReg A ε R - gammaReg A ε R * A = R := by
  have hmul : ((A + (Complex.I * (ε : ℂ)) • (1 : H →L[ℂ] H)).sylvester A * gammaReg A ε) R = R := by
    rw [gammaReg_def, Ring.mul_inverse_cancel _ (isUnit_sylvester_reg hA hε), one_apply_eq_self]
  rw [mul_apply_eq_comp, ContinuousLinearMap.sylvester_apply] at hmul
  simpa only [ContinuousLinearMap.mul_def] using hmul

/-- Left-inverse identity for `Γ_ε`: `Γ_ε ((A + iε I) Z - Z A) = Z`. -/
theorem gammaReg_sylvester_reg {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {ε : ℝ} (hε : ε ≠ 0)
    (Z : H →L[ℂ] H) :
    gammaReg A ε ((A + (Complex.I * (ε : ℂ)) • (1 : H →L[ℂ] H)) * Z - Z * A) = Z := by
  have hmul : (gammaReg A ε * (A + (Complex.I * (ε : ℂ)) • (1 : H →L[ℂ] H)).sylvester A) Z = Z := by
    rw [gammaReg_def, Ring.inverse_mul_cancel _ (isUnit_sylvester_reg hA hε), one_apply_eq_self]
  rw [mul_apply_eq_comp, ContinuousLinearMap.sylvester_apply] at hmul
  simpa only [ContinuousLinearMap.mul_def] using hmul

/-- Fundamental characterization of `Γ_ε` (lines 1020–1021 of `arXiv:2012.01070v1`):
`Z = Γ_ε R ↔ (A + iε I) Z - Z A = R`. -/
theorem eq_gammaReg_iff {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {ε : ℝ} (hε : ε ≠ 0)
    {Z R : H →L[ℂ] H} :
    Z = gammaReg A ε R ↔
      (A + (Complex.I * (ε : ℂ)) • (1 : H →L[ℂ] H)) * Z - Z * A = R :=
  ⟨fun h ↦ h ▸ sylvester_reg_gammaReg hA hε R, fun h ↦ by rw [← h, gammaReg_sylvester_reg hA hε Z]⟩

/-- **Rosenblum contour link (`dfGmep1`)**: for any spectral cycle `C` isolating `spectrum ℂ A`
with winding number `0` around `spectrum ℂ (A + iε I)`, `Γ_ε` coincides with the Rosenblum
contour inverse `rosenblumInv (A + iε I) A C`. -/
theorem gammaReg_eq_rosenblumInv {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {ε : ℝ} (hε : ε ≠ 0)
    {C : TauCeti.Contour.Cycle}
    (hCD : C.IsIn (resolventSet ℂ (A + (Complex.I * (ε : ℂ)) • (1 : H →L[ℂ] H))))
    (hwindD : ∀ z ∈ spectrum ℂ (A + (Complex.I * (ε : ℂ)) • (1 : H →L[ℂ] H)),
      TauCeti.Contour.Cycle.windingNumber z C = 0)
    (hCA : (A.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ A) C)
    (R : H →L[ℂ] H) :
    gammaReg A ε R =
      ContinuousLinearMap.rosenblumInv
        (A + (Complex.I * (ε : ℂ)) • (1 : H →L[ℂ] H)) A C R := by
  symm
  rw [eq_gammaReg_iff hA hε]
  have h1 := DFunLike.congr_fun (ContinuousLinearMap.sylvester_comp_rosenblumInv hCD hwindD hCA) R
  rw [comp_apply, one_apply_eq_self, ContinuousLinearMap.sylvester_apply] at h1
  simpa only [ContinuousLinearMap.mul_def] using h1

/-- **Contour integral representation (`dfGmep1`)**:
`Γ_ε R = -(2πi)⁻¹ • ∮_C R_{μ - iε}(A) R R_μ(A) dμ`. -/
theorem gammaReg_eq_contourIntegral {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {ε : ℝ} (hε : ε ≠ 0)
    {C : TauCeti.Contour.Cycle}
    (hCD : C.IsIn (resolventSet ℂ (A + (Complex.I * (ε : ℂ)) • (1 : H →L[ℂ] H))))
    (hwindD : ∀ z ∈ spectrum ℂ (A + (Complex.I * (ε : ℂ)) • (1 : H →L[ℂ] H)),
      TauCeti.Contour.Cycle.windingNumber z C = 0)
    (hCA : (A.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ A) C)
    (R : H →L[ℂ] H) :
    gammaReg A ε R =
      -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        TauCeti.Contour.Cycle.integral
          (fun μ ↦ resolvent A (μ - Complex.I * (ε : ℂ)) * R * resolvent A μ) C := by
  have hCA_res : C.IsIn (resolventSet ℂ A) :=
    TauCeti.Contour.Cycle.isIn_iff.mpr fun z hz ↦
      (mem_resolventSet_toPMap_top_iff A z).mp
        (TauCeti.Contour.Cycle.isIn_iff.mp hCA.isIn_resolventSet hz)
  rw [gammaReg_eq_rosenblumInv hA hε hCD hwindD hCA R,
    ContinuousLinearMap.rosenblumInv_apply hCD hCA_res R]
  congr 1
  exact TauCeti.Contour.Cycle.integral_congr fun μ _ ↦ by rw [resolvent_add_smul_one]; rfl

/-- **Commutator equation (`commeq`, lines 723–726 of `arXiv:2012.01070v1`)**:
for self-adjoint `A` and any `R ∈ Dom(Γ)`, `[A, Γ R] = A · Γ R - Γ R · A = R`. -/
theorem commutator_gammaLim {A R : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hR : MemDomGamma A R) :
    A * gammaLim A R - gammaLim A R * A = R := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hlim_Z := tendsto_gammaReg_apply hR f
  have hlim_AZ : Tendsto (fun ε : ℝ ↦ A (gammaReg A ε R f)) (𝓝[>] (0 : ℝ))
      (𝓝 (A (gammaLim A R f))) :=
    (A.continuous.tendsto (gammaLim A R f)).comp hlim_Z
  have hlim_sc : Tendsto (fun ε : ℝ ↦ Complex.I * (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have h0 : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [Complex.ofReal_zero, mul_zero] using h0.const_mul Complex.I
  have hlim_lhs : Tendsto
      (fun ε : ℝ ↦ A (gammaReg A ε R f) + (Complex.I * (ε : ℂ)) • gammaReg A ε R f -
        gammaReg A ε R (A f))
      (𝓝[>] (0 : ℝ)) (𝓝 (A (gammaLim A R f) - gammaLim A R (A f))) := by
    simpa only [zero_smul, add_zero] using
      (hlim_AZ.add (hlim_sc.smul hlim_Z)).sub (tendsto_gammaReg_apply hR (A f))
  have hlim_rhs : Tendsto
      (fun ε : ℝ ↦ A (gammaReg A ε R f) + (Complex.I * (ε : ℂ)) • gammaReg A ε R f -
        gammaReg A ε R (A f))
      (𝓝[>] (0 : ℝ)) (𝓝 (R f)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have heq := DFunLike.congr_fun (sylvester_reg_gammaReg hA hε.ne' R) f
    simpa only [sub_apply, mul_apply_eq_comp, add_apply, smul_apply,
      one_apply_eq_self] using heq.symm
  simpa only [sub_apply, mul_apply_eq_comp] using tendsto_nhds_unique hlim_lhs hlim_rhs

/-- **Friedrichs commutator equation for `U⁺ = 1 + Γ R⁺`** (`eqpl1`, lines 633–665):
if `R⁺ = γ (1 + Γ R⁺) B`, then `[A, U⁺] = γ U⁺ B`. -/
theorem friedrichs_commutator_plus {A B Rplus : H →L[ℂ] H} {γ : ℂ}
    (hA : IsSelfAdjoint A) (hRplus : MemDomGamma A Rplus)
    (hEq : Rplus = γ • ((1 + gammaLim A Rplus) * B)) :
    A * (1 + gammaLim A Rplus) - (1 + gammaLim A Rplus) * A =
      γ • ((1 + gammaLim A Rplus) * B) := by
  calc A * (1 + gammaLim A Rplus) - (1 + gammaLim A Rplus) * A
      = A * gammaLim A Rplus - gammaLim A Rplus * A := by
          rw [mul_add, add_mul, mul_one, one_mul]; abel
    _ = Rplus := commutator_gammaLim hA hRplus
    _ = γ • ((1 + gammaLim A Rplus) * B) := hEq

/-- **Friedrichs intertwining equation for `U⁺ = 1 + Γ R⁺`** (`eqpl`, lines 623–665):
if `R⁺ = γ (1 + Γ R⁺) B`, then `A U⁺ = U⁺ (A + γ B)`. -/
theorem friedrichs_intertwine_plus {A B Rplus : H →L[ℂ] H} {γ : ℂ}
    (hA : IsSelfAdjoint A) (hRplus : MemDomGamma A Rplus)
    (hEq : Rplus = γ • ((1 + gammaLim A Rplus) * B)) :
    A * (1 + gammaLim A Rplus) = (1 + gammaLim A Rplus) * (A + γ • B) := by
  rw [sub_eq_iff_eq_add'.mp (friedrichs_commutator_plus hA hRplus hEq), ← mul_smul_comm, ← mul_add]

/-- **Friedrichs commutator equation for `U⁻ = 1 - Γ R⁻`** (`eqmn1`, lines 636–665):
if `R⁻ = γ B (1 - Γ R⁻)`, then `[A, U⁻] = -γ B U⁻`. -/
theorem friedrichs_commutator_minus {A B Rminus : H →L[ℂ] H} {γ : ℂ}
    (hA : IsSelfAdjoint A) (hRminus : MemDomGamma A Rminus)
    (hEq : Rminus = γ • (B * (1 - gammaLim A Rminus))) :
    A * (1 - gammaLim A Rminus) - (1 - gammaLim A Rminus) * A =
      -(γ • (B * (1 - gammaLim A Rminus))) := by
  calc A * (1 - gammaLim A Rminus) - (1 - gammaLim A Rminus) * A
      = -(A * gammaLim A Rminus - gammaLim A Rminus * A) := by
          rw [mul_sub, sub_mul, mul_one, one_mul]; abel
    _ = -Rminus := by rw [commutator_gammaLim hA hRminus]
    _ = -(γ • (B * (1 - gammaLim A Rminus))) := congrArg Neg.neg hEq

/-- **Friedrichs intertwining equation for `U⁻ = 1 - Γ R⁻`** (`eqmn`, lines 627–665):
if `R⁻ = γ B (1 - Γ R⁻)`, then `(A + γ B) U⁻ = U⁻ A`. -/
theorem friedrichs_intertwine_minus {A B Rminus : H →L[ℂ] H} {γ : ℂ}
    (hA : IsSelfAdjoint A) (hRminus : MemDomGamma A Rminus)
    (hEq : Rminus = γ • (B * (1 - gammaLim A Rminus))) :
    (A + γ • B) * (1 - gammaLim A Rminus) = (1 - gammaLim A Rminus) * A := by
  have hcomm := friedrichs_commutator_minus hA hRminus hEq
  rw [add_mul, smul_mul_assoc]
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_assoc, add_comm (γ • _), ← add_assoc,
    ← sub_eq_add_neg, hcomm, neg_add_cancel])

/-- **`prpGmep` (lines 1006–1040 of `arXiv:2012.01070v1`)**:
for self-adjoint `A`, `ε > 0`, and any bounded operators `R₁, R₂`,
`Γ_ε R₁ · Γ_ε R₂ = Γ_{2ε}(Γ_ε R₁ · R₂ + R₁ · Γ_ε R₂)`. -/
theorem gammaReg_mul_gammaReg {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (R₁ R₂ : H →L[ℂ] H) :
    gammaReg A ε R₁ * gammaReg A ε R₂ =
      gammaReg A (2 * ε) (gammaReg A ε R₁ * R₂ + R₁ * gammaReg A ε R₂) := by
  have h2ε : (2 * ε : ℝ) ≠ 0 := by positivity
  rw [eq_gammaReg_iff hA h2ε]
  set Z₁ := gammaReg A ε R₁
  set Z₂ := gammaReg A ε R₂
  have hc2 : Complex.I * ((2 * ε : ℝ) : ℂ) = Complex.I * (ε : ℂ) + Complex.I * (ε : ℂ) := by
    push_cast; ring
  calc (A + (Complex.I * ((2 * ε : ℝ) : ℂ)) • (1 : H →L[ℂ] H)) * (Z₁ * Z₂) - (Z₁ * Z₂) * A
      = ((A + (Complex.I * (ε : ℂ)) • (1 : H →L[ℂ] H)) * Z₁ - Z₁ * A) * Z₂ +
          Z₁ * ((A + (Complex.I * (ε : ℂ)) • (1 : H →L[ℂ] H)) * Z₂ - Z₂ * A) := by
          simp only [hc2, add_smul, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc,
            mul_smul_comm, one_mul, mul_assoc]
          abel
    _ = R₁ * Z₂ + Z₁ * R₂ := by
          rw [sylvester_reg_gammaReg hA hε.ne' R₁, sylvester_reg_gammaReg hA hε.ne' R₂]
    _ = Z₁ * R₂ + R₁ * Z₂ := add_comm _ _

end GammaTransformerSelfAdjoint

/-! ### Part B: Hardy Riesz Projection `P_+`, Regularized `P_{+,ε}`, and Hilbert Transform -/

section HardyRiesz

private lemma norm_lp_top_le_one_of_ae_bound {g : Lp ℂ ∞ (volume : Measure ℝ)}
    {f : ℝ → ℂ} (hfg : ⇑g =ᵐ[volume] f) (hf : ∀ ξ, ‖f ξ‖ ≤ 1) : ‖g‖ ≤ 1 := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable g)]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one (eLpNormEssSup_le_of_ae_bound ?_)
  filter_upwards [hfg] with ξ hξ
  rw [hξ]; exact hf ξ

private lemma memLp_hardyRieszSymbol :
    MemLp ((Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℂ))) ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound (measurable_const.indicator measurableSet_Ici).aestronglyMeasurable 1
    (.of_forall fun ξ ↦ by
      by_cases hξ : ξ ∈ Set.Ici (0 : ℝ)
      · rw [Set.indicator_of_mem hξ, norm_one]
      · rw [Set.indicator_of_notMem hξ, norm_zero]; exact zero_le_one)

/-- Essentially bounded symbol `1_{[0, ∞)} ∈ L^∞(ℝ; ℂ)` for the Hardy Riesz projection `P_+`. -/
def hardyRieszSymbolLp : Lp ℂ ∞ (volume : Measure ℝ) :=
  memLp_hardyRieszSymbol.toLp _

theorem coeFn_hardyRieszSymbolLp :
    ⇑hardyRieszSymbolLp =ᵐ[volume] (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℂ)) := by
  rw [hardyRieszSymbolLp]
  exact memLp_hardyRieszSymbol.coeFn_toLp

theorem norm_hardyRieszSymbolLp_le_one : ‖hardyRieszSymbolLp‖ ≤ 1 :=
  norm_lp_top_le_one_of_ae_bound coeFn_hardyRieszSymbolLp fun ξ ↦ by
    by_cases h : ξ ∈ Set.Ici (0 : ℝ)
    · rw [Set.indicator_of_mem h, norm_one]
    · rw [Set.indicator_of_notMem h, norm_zero]; exact zero_le_one

/-- **Hardy Riesz projection `P_+`** on `L²(ℝ; ℂ)` onto the Hardy space
`{f ∈ L²(ℝ) | 𝓕 f = 0 a.e. on (-∞, 0)}` (Proposition `prGmR`, line 834 of `arXiv:2012.01070v1`). -/
def hardyRieszProj : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.fourierMultiplierCLM ℂ hardyRieszSymbolLp

theorem hardyRieszProj_def :
    hardyRieszProj = Lp.fourierMultiplierCLM ℂ hardyRieszSymbolLp := by
  rw [hardyRieszProj]

theorem fourier_hardyRieszProj (f : Lp ℂ 2 (volume : Measure ℝ)) :
    𝓕 (hardyRieszProj f) = (hardyRieszSymbolLp • 𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) := by
  rw [hardyRieszProj_def, Lp.fourier_fourierMultiplierCLM]

/-- Every element in the range of `hardyRieszProj` lies in the Hardy space
`{g ∈ L²(ℝ) | 𝓕 g = 0 a.e. on (-∞, 0)}` (line 834 of `arXiv:2012.01070v1`). -/
theorem ae_fourier_hardyRieszProj_eq_zero_of_neg (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∀ᵐ ξ : ℝ ∂volume, ξ < 0 →
      (𝓕 (hardyRieszProj f) : Lp ℂ 2 (volume : Measure ℝ)) ξ = 0 := by
  rw [fourier_hardyRieszProj]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) hardyRieszSymbolLp (𝓕 f),
    coeFn_hardyRieszSymbolLp] with ξ hsmul hsym hneg
  rw [hsmul, Pi.smul_apply', hsym, Set.indicator_of_notMem (not_le.mpr hneg), zero_smul]

theorem isSelfAdjoint_hardyRieszProj : IsSelfAdjoint hardyRieszProj := by
  rw [isSelfAdjoint_iff]
  change ContinuousLinearMap.adjoint hardyRieszProj = hardyRieszProj
  rw [hardyRieszProj_def, Lp.adjoint_fourierMultiplierCLM]
  congr 1
  apply Lp.ext
  filter_upwards [Lp.coeFn_star hardyRieszSymbolLp, coeFn_hardyRieszSymbolLp] with ξ hstar hξ
  rw [hstar, Pi.star_apply, hξ]
  by_cases h : ξ ∈ Set.Ici (0 : ℝ)
  · rw [Set.indicator_of_mem h, star_one]
  · rw [Set.indicator_of_notMem h, star_zero]

theorem hardyRieszProj_comp_self : hardyRieszProj ∘L hardyRieszProj = hardyRieszProj := by
  rw [hardyRieszProj_def, Lp.fourierMultiplierCLM_compL_fourierMultiplierCLM]
  congr 1
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := ∞) hardyRieszSymbolLp hardyRieszSymbolLp,
    coeFn_hardyRieszSymbolLp] with ξ hsmul hξ
  rw [hsmul, Pi.smul_apply', hξ, smul_eq_mul]
  by_cases h : ξ ∈ Set.Ici (0 : ℝ)
  · rw [Set.indicator_of_mem h, mul_one]
  · rw [Set.indicator_of_notMem h, mul_zero]

theorem norm_hardyRieszProj_le_one : ‖hardyRieszProj‖ ≤ 1 :=
  (Lp.norm_fourierMultiplierCLM_le _).trans norm_hardyRieszSymbolLp_le_one

/-- Regularized Hardy symbol `ξ ↦ 1_{[0, ∞)}(ξ) · exp(-2π ε ξ)` for `ε ≥ 0`
(and `0` for `ε < 0`). -/
def hardyRieszRegSymbolFun (ε : ℝ) : ℝ → ℂ :=
  if 0 ≤ ε then
    (Set.Ici (0 : ℝ)).indicator (fun ξ : ℝ ↦ (Real.exp (-(2 * Real.pi * ε * ξ)) : ℂ))
  else 0

theorem hardyRieszRegSymbolFun_def (ε : ℝ) :
    hardyRieszRegSymbolFun ε =
      if 0 ≤ ε then
        (Set.Ici (0 : ℝ)).indicator (fun ξ : ℝ ↦ (Real.exp (-(2 * Real.pi * ε * ξ)) : ℂ))
      else 0 := by
  rw [hardyRieszRegSymbolFun]

private lemma norm_hardyRieszRegSymbolFun_le_one (ε ξ : ℝ) :
    ‖hardyRieszRegSymbolFun ε ξ‖ ≤ 1 := by
  rw [hardyRieszRegSymbolFun]
  by_cases hε : 0 ≤ ε
  · rw [ite_eq_left hε]
    by_cases hξ : ξ ∈ Set.Ici (0 : ℝ)
    · rw [Set.indicator_of_mem hξ, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.exp_le_one_iff]
      have hpi : 0 ≤ Real.pi := Real.pi_pos.le
      have hξ' : 0 ≤ ξ := hξ
      nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hpi) (mul_nonneg hε hξ')]
    · rw [Set.indicator_of_notMem hξ, norm_zero]; exact zero_le_one
  · rw [ite_eq_right hε, Pi.zero_apply, norm_zero]; exact zero_le_one

private lemma memLp_hardyRieszRegSymbolFun (ε : ℝ) :
    MemLp (hardyRieszRegSymbolFun ε) ∞ (volume : Measure ℝ) := by
  have hmeas : Measurable (hardyRieszRegSymbolFun ε) := by
    rw [hardyRieszRegSymbolFun]
    by_cases hε : 0 ≤ ε
    · rw [ite_eq_left hε]; exact Measurable.indicator (by fun_prop) measurableSet_Ici
    · rw [ite_eq_right hε]; exact measurable_const
  exact memLp_top_of_bound hmeas.aestronglyMeasurable 1
    (.of_forall (norm_hardyRieszRegSymbolFun_le_one ε))

/-- Regularized symbol `m_{+,ε} ∈ L^∞(ℝ; ℂ)`. -/
def hardyRieszRegSymbolLp (ε : ℝ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_hardyRieszRegSymbolFun ε).toLp (hardyRieszRegSymbolFun ε)

theorem coeFn_hardyRieszRegSymbolLp (ε : ℝ) :
    ⇑(hardyRieszRegSymbolLp ε) =ᵐ[volume] hardyRieszRegSymbolFun ε := by
  rw [hardyRieszRegSymbolLp]
  exact (memLp_hardyRieszRegSymbolFun ε).coeFn_toLp

theorem norm_hardyRieszRegSymbolLp_le_one (ε : ℝ) : ‖hardyRieszRegSymbolLp ε‖ ≤ 1 :=
  norm_lp_top_le_one_of_ae_bound (coeFn_hardyRieszRegSymbolLp ε)
    (norm_hardyRieszRegSymbolFun_le_one ε)

/-- **Regularized Hardy Riesz operator `P_{+,ε}`** on `L²(ℝ; ℂ)` (equation `pepl`, line 784 of
`arXiv:2012.01070v1`), defined as the Fourier multiplier with symbol `m_{+,ε}`. -/
def hardyRieszReg (ε : ℝ) : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.fourierMultiplierCLM ℂ (hardyRieszRegSymbolLp ε)

theorem hardyRieszReg_def (ε : ℝ) :
    hardyRieszReg ε = Lp.fourierMultiplierCLM ℂ (hardyRieszRegSymbolLp ε) := by
  rw [hardyRieszReg]

theorem norm_hardyRieszReg_le_one (ε : ℝ) : ‖hardyRieszReg ε‖ ≤ 1 :=
  (Lp.norm_fourierMultiplierCLM_le _).trans (norm_hardyRieszRegSymbolLp_le_one ε)

private lemma integrable_hardyRieszRegSymbolFun {ε : ℝ} (hε : 0 < ε) :
    Integrable (hardyRieszRegSymbolFun ε) volume := by
  rw [hardyRieszRegSymbolFun, ite_eq_left hε.le, integrable_indicator_iff measurableSet_Ici]
  have hreal : IntegrableOn (fun ξ : ℝ ↦ Real.exp ((-(2 * Real.pi * ε)) * ξ)) (Set.Ioi 0) :=
    TauCeti.integrableOn_exp_mul_Ioi_iff.mpr (by have := Real.pi_pos; nlinarith)
  have hreal' : IntegrableOn (fun ξ : ℝ ↦ Real.exp (-(2 * Real.pi * ε * ξ))) (Set.Ici 0) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (hreal.congr_fun (fun ξ _ ↦ congrArg Real.exp (by ring)) measurableSet_Ioi)
  exact Complex.ofRealCLM.integrable_comp hreal'

private lemma memLp_two_hardyRieszRegSymbolFun {ε : ℝ} (hε : 0 < ε) :
    MemLp (hardyRieszRegSymbolFun ε) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (memLp_hardyRieszRegSymbolFun ε).aestronglyMeasurable]
  have hsq : (fun ξ : ℝ ↦ ‖hardyRieszRegSymbolFun ε ξ‖ ^ 2) =
      (Set.Ici (0 : ℝ)).indicator (fun ξ : ℝ ↦ Real.exp ((-(4 * Real.pi * ε)) * ξ)) := by
    ext ξ; rw [hardyRieszRegSymbolFun, ite_eq_left hε.le]
    by_cases hξ : ξ ∈ Set.Ici (0 : ℝ)
    · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]; congr 1; ring
    · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, norm_zero, zero_pow two_ne_zero]
  rw [hsq, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  exact TauCeti.integrableOn_exp_mul_Ioi_iff.mpr (by have := Real.pi_pos; nlinarith)

private lemma coeFn_fourierInv_eq_of_integrable {v : Lp ℂ 2 (volume : Measure ℝ)}
    {f : ℝ → ℂ} (hf : Integrable f volume) (hvf : ⇑v =ᵐ[volume] f) :
    ⇑(𝓕⁻ v : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕⁻ f := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _
    hf.continuous_fourierInv.locallyIntegrable fun φ ↦ ?_
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply _ hf hvf φ

private def hardyTestFreq (ε u : ℝ) : ℝ → ℂ :=
  (Set.Ici (0 : ℝ)).indicator
    (fun ξ : ℝ ↦ Complex.exp ((-(2 * Real.pi * u * ξ) : ℝ) * Complex.I) *
      (Real.exp (-(2 * Real.pi * ε * ξ)) : ℂ))

private lemma norm_hardyTestFreq {ε : ℝ} (hε : 0 < ε) (u ξ : ℝ) :
    ‖hardyTestFreq ε u ξ‖ = ‖hardyRieszRegSymbolFun ε ξ‖ := by
  rw [hardyTestFreq, hardyRieszRegSymbolFun, ite_eq_left hε.le]
  by_cases hξ : ξ ∈ Set.Ici (0 : ℝ)
  · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ]

private lemma integrable_hardyTestFreq {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    Integrable (hardyTestFreq ε u) volume :=
  (integrable_hardyRieszRegSymbolFun hε).mono
    (Measurable.indicator (by fun_prop) measurableSet_Ici).aestronglyMeasurable
    (.of_forall fun ξ ↦ (norm_hardyTestFreq hε u ξ).le)

private lemma memLp_two_hardyTestFreq {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    MemLp (hardyTestFreq ε u) 2 volume :=
  (memLp_two_hardyRieszRegSymbolFun hε).mono
    (Measurable.indicator (by fun_prop) measurableSet_Ici).aestronglyMeasurable
    (.of_forall fun ξ ↦ (norm_hardyTestFreq hε u ξ).le)

private lemma conj_fourierInv_hardyTestFreq {ε : ℝ} (hε : 0 < ε) (u s : ℝ) :
    starRingEnd ℂ (𝓕⁻ (hardyTestFreq ε u) s) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((s : ℂ) - (u : ℂ) - Complex.I * (ε : ℂ))⁻¹ := by
  have hF : 𝓕⁻ (hardyTestFreq ε u) s =
      -((2 * (Real.pi : ℂ) * Complex.I * ((s : ℂ) - (u : ℂ) + Complex.I * (ε : ℂ)))⁻¹) := by
    rw [Real.fourierInv_eq']
    set a : ℂ := 2 * (Real.pi : ℂ) * (Complex.I * ((s : ℂ) - (u : ℂ)) - (ε : ℂ))
    have ha_re : a.re < 0 := by
      have hre : a.re = -(2 * Real.pi * ε) := by
        simp only [a, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      rw [hre]; have := Real.pi_pos; nlinarith
    have hfun : (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪ξ, s⟫_ℝ) * Complex.I) •
        hardyTestFreq ε u ξ) =
        (Set.Ici (0 : ℝ)).indicator (fun ξ : ℝ ↦ Complex.exp (a * (ξ : ℂ))) := by
      ext ξ; rw [hardyTestFreq]
      by_cases hξ : ξ ∈ Set.Ici (0 : ℝ)
      · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, smul_eq_mul,
          Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; simp only [a, RCLike.inner_apply, conj_trivial]; push_cast; ring
      · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, smul_zero]
    rw [hfun, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_exp_mul_complex_Ioi ha_re 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have ha_eq : a = 2 * (Real.pi : ℂ) * Complex.I * ((s : ℂ) - (u : ℂ) + Complex.I * (ε : ℂ)) := by
      simp only [a]
      calc 2 * (Real.pi : ℂ) * (Complex.I * ((s : ℂ) - (u : ℂ)) - (ε : ℂ))
          = 2 * (Real.pi : ℂ) * (Complex.I * ((s : ℂ) - (u : ℂ)) + Complex.I ^ 2 * (ε : ℂ)) := by
              rw [Complex.I_sq]; ring
        _ = 2 * (Real.pi : ℂ) * Complex.I * ((s : ℂ) - (u : ℂ) + Complex.I * (ε : ℂ)) := by ring
    rw [ha_eq, div_eq_mul_inv, neg_one_mul]
  rw [hF, map_neg, map_inv₀, map_mul, map_mul, map_mul, map_add, map_sub, map_mul, map_ofNat,
    Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I]
  have h1 : 2 * (Real.pi : ℂ) * -Complex.I * ((s : ℂ) - (u : ℂ) + -Complex.I * (ε : ℂ)) =
      -((2 * (Real.pi : ℂ) * Complex.I) * ((s : ℂ) - (u : ℂ) - Complex.I * (ε : ℂ))) := by ring
  rw [h1, inv_neg, neg_neg, mul_inv_rev, mul_comm]

/-- For every `h ∈ L²(ℝ; ℂ)`, `ε > 0`, and `u ∈ ℝ`, the Cauchy kernel integrand
`s ↦ h s / (s - u - iε)` is integrable on `ℝ`. -/
theorem integrable_div_sub_I_mul {ε : ℝ} (hε : 0 < ε) (h : Lp ℂ 2 (volume : Measure ℝ))
    (u : ℝ) :
    Integrable (fun s : ℝ ↦ h s / ((s : ℂ) - (u : ℂ) - Complex.I * (ε : ℂ))) volume := by
  let G : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ ((memLp_two_hardyTestFreq hε u).toLp _)
  have hG_ae : ⇑G =ᵐ[volume] 𝓕⁻ (hardyTestFreq ε u) :=
    coeFn_fourierInv_eq_of_integrable (integrable_hardyTestFreq hε u)
      (memLp_two_hardyTestFreq hε u).coeFn_toLp
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ((L2.integrable_inner G h).const_mul (2 * (Real.pi : ℂ) * Complex.I)).congr ?_
  filter_upwards [hG_ae] with s hs
  rw [RCLike.inner_apply, hs, conj_fourierInv_hardyTestFreq hε u s]
  calc (2 * (Real.pi : ℂ) * Complex.I) *
        (h s * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((s : ℂ) - (u : ℂ) - Complex.I * (ε : ℂ))⁻¹))
      = ((2 * (Real.pi : ℂ) * Complex.I) * (2 * (Real.pi : ℂ) * Complex.I)⁻¹) *
          (h s * ((s : ℂ) - (u : ℂ) - Complex.I * (ε : ℂ))⁻¹) := by ring
    _ = h s / ((s : ℂ) - (u : ℂ) - Complex.I * (ε : ℂ)) := by
        rw [mul_inv_cancel₀ h2piI, one_mul, div_eq_mul_inv]

/-- **Singular-integral kernel representation of `P_{+,ε}`** (equation `pepl`, line 784 of
`arXiv:2012.01070v1`): for every `ε > 0` and `h ∈ L²(ℝ; ℂ)`,
`(P_{+,ε} h)(u) = (2π i)⁻¹ ∫_ℝ h(s) / (s - u - iε) ds` for a.e. `u ∈ ℝ`. -/
theorem coeFn_hardyRieszReg_eq_integral {ε : ℝ} (hε : 0 < ε)
    (h : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(hardyRieszReg ε h) =ᵐ[volume]
      fun u : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ s : ℝ, h s / ((s : ℂ) - (u : ℂ) - Complex.I * (ε : ℂ)) := by
  set Fh : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 h
  let fε : ℝ → ℂ := fun ξ ↦ hardyRieszRegSymbolFun ε ξ * Fh ξ
  have hfε_int : Integrable fε volume :=
    (memLp_two_hardyRieszRegSymbolFun hε).integrable_mul (Lp.memLp Fh)
  have hm_ae : ⇑((hardyRieszRegSymbolLp ε • Fh : Lp ℂ 2 (volume : Measure ℝ))) =ᵐ[volume] fε := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (hardyRieszRegSymbolLp ε) Fh,
      coeFn_hardyRieszRegSymbolLp ε] with ξ h₁ h₂
    rw [h₁, Pi.smul_apply', h₂, smul_eq_mul]
  have hstep1 : ⇑(hardyRieszReg ε h) =ᵐ[volume] 𝓕⁻ fε := by
    rw [hardyRieszReg_def, Lp.fourierMultiplierCLM_apply]
    exact coeFn_fourierInv_eq_of_integrable hfε_int hm_ae
  refine hstep1.trans (.of_forall fun u ↦ ?_)
  let W : Lp ℂ 2 (volume : Measure ℝ) := (memLp_two_hardyTestFreq hε u).toLp _
  let G : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ W
  have hG_ae : ⇑G =ᵐ[volume] 𝓕⁻ (hardyTestFreq ε u) :=
    coeFn_fourierInv_eq_of_integrable (integrable_hardyTestFreq hε u)
      (memLp_two_hardyTestFreq hε u).coeFn_toLp
  have hparseval : ⟪G, h⟫_ℂ = ⟪W, Fh⟫_ℂ := by
    rw [← Lp.inner_fourier_eq G h]; simp only [G, Fh, FourierTransform.fourier_fourierInv_eq]
  have hW_inner : ⟪W, Fh⟫_ℂ = 𝓕⁻ fε u := by
    rw [L2.inner_def, Real.fourierInv_eq']
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_hardyTestFreq hε u).coeFn_toLp] with ξ hξ
    rw [RCLike.inner_apply, hξ, smul_eq_mul]
    simp only [fε, hardyTestFreq, hardyRieszRegSymbolFun, ite_eq_left hε.le,
      RCLike.inner_apply, conj_trivial]
    by_cases h0 : ξ ∈ Set.Ici (0 : ℝ)
    · rw [Set.indicator_of_mem h0, Set.indicator_of_mem h0, map_mul, ← Complex.exp_conj,
        map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal]
      have hexp :
          Complex.exp (↑(-(2 * Real.pi * u * ξ)) * -Complex.I) =
            Complex.exp (↑(2 * Real.pi * (u * ξ)) * Complex.I) := by
        congr 1; push_cast; ring
      rw [hexp]; ring
    · rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h0, map_zero, mul_zero,
        zero_mul, mul_zero]
  have hG_inner : ⟪G, h⟫_ℂ =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ s : ℝ, h s / ((s : ℂ) - (u : ℂ) - Complex.I * (ε : ℂ)) := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hG_ae] with s hs
    rw [RCLike.inner_apply, hs, conj_fourierInv_hardyTestFreq hε u s, div_eq_mul_inv]; ring
  rw [← hW_inner, ← hparseval, hG_inner]

/-- **Strong operator topology convergence `P_{+,ε} → P_+` as `ε ↓ 0`** (Arazy–Zelenko, used in
`prGmR` and `prpGm` of `arXiv:2012.01070v1`). -/
theorem tendsto_hardyRieszReg_apply (h : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto (fun ε : ℝ ↦ hardyRieszReg ε h) (𝓝[>] (0 : ℝ)) (𝓝 (hardyRieszProj h)) := by
  refine tendsto_iff_seq_tendsto.mpr fun s hs ↦ ?_
  have hs0 : Tendsto s atTop (𝓝 0) := hs.mono_right nhdsWithin_le_nhds
  have hs_pos : ∀ᶠ n in atTop, 0 < s n := hs.eventually self_mem_nhdsWithin
  simp only [Function.comp_def, hardyRieszReg_def, hardyRieszProj_def]
  refine Lp.tendsto_fourierMultiplierCLM_apply (C := 1)
    (.of_forall fun n ↦ norm_hardyRieszRegSymbolLp_le_one (s n)) ?_ h
  filter_upwards [ae_all_iff.mpr fun n ↦ coeFn_hardyRieszRegSymbolLp (s n),
    coeFn_hardyRieszSymbolLp] with ξ hsn h0
  simp only [hsn, h0]
  by_cases hξ : ξ ∈ Set.Ici (0 : ℝ)
  · rw [Set.indicator_of_mem hξ]
    have hcont : Tendsto (fun t : ℝ ↦ (Real.exp (-(2 * Real.pi * t * ξ)) : ℂ)) (𝓝 0) (𝓝 1) := by
      have h1 : Tendsto (fun t : ℝ ↦ (Real.exp (-(2 * Real.pi * t * ξ)) : ℂ)) (𝓝 0)
          (𝓝 ((Real.exp (-(2 * Real.pi * 0 * ξ)) : ℝ) : ℂ)) :=
        (show Continuous fun t : ℝ ↦ (Real.exp (-(2 * Real.pi * t * ξ)) : ℂ) by
          fun_prop).continuousAt
      simpa only [mul_zero, zero_mul, neg_zero, Real.exp_zero, Complex.ofReal_one] using h1
    refine (hcont.comp hs0).congr' ?_
    filter_upwards [hs_pos] with n hn
    simp only [Function.comp_apply, hardyRieszRegSymbolFun, ite_eq_left hn.le,
      Set.indicator_of_mem hξ]
  · rw [Set.indicator_of_notMem hξ]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs_pos] with n hn
    simp only [hardyRieszRegSymbolFun, ite_eq_left hn.le, Set.indicator_of_notMem hξ]

/-- **Zelenko's Hilbert transform** `H = P_+ - P_-` on `L²(ℝ; ℂ)`, where `P_- = 1 - P_+`
(`crholom` / `frmdf`, lines 1274–1275 of `arXiv:2012.01070v1`). -/
def zelenkoHilbertTransform :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  hardyRieszProj - (1 - hardyRieszProj)

theorem zelenkoHilbertTransform_def :
    zelenkoHilbertTransform = hardyRieszProj - (1 - hardyRieszProj) := by
  rw [zelenkoHilbertTransform]

/-- Relation `P_+ = (1 + H) / 2` (line 1285 of `arXiv:2012.01070v1`). -/
theorem hardyRieszProj_eq_half_id_add_zelenkoHilbertTransform :
    hardyRieszProj = (2 : ℂ)⁻¹ • (1 + zelenkoHilbertTransform) := by
  rw [zelenkoHilbertTransform_def]
  ext f
  have h1 : (1 + (hardyRieszProj - (1 - hardyRieszProj))) f = (2 : ℂ) • hardyRieszProj f := by
    simp only [add_apply, sub_apply, one_apply_eq_self, two_smul]; abel
  simp only [smul_apply, h1, smul_smul]; norm_num

/-- **Canonical bridge to `MeasureTheory.hilbertTransform`**:
Zelenko's `H = P_+ - (1 - P_+)` equals `i • MeasureTheory.hilbertTransform`. -/
theorem zelenkoHilbertTransform_eq_I_smul_hilbertTransform :
    zelenkoHilbertTransform = Complex.I • MeasureTheory.hilbertTransform := by
  rw [MeasureTheory.hilbertTransform_def, TauCeti.rieszTransform_def,
    ← Lp.fourierMultiplierCLM_smul, Lp.eq_fourierMultiplierCLM_iff]
  intro f
  set Ff : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 f
  have hne0 : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := by
    rw [ae_iff]
    simpa only [Classical.not_not, Set.ofPred_eq_eq_singleton] using
      (Real.volume_singleton (a := (0 : ℝ)))
  have hFsub : ∀ u v : Lp ℂ 2 (volume : Measure ℝ), 𝓕 (u - v) = 𝓕 u - 𝓕 v :=
    fun u v ↦ (Lp.fourierTransformₗᵢ ℝ ℂ).map_sub u v
  have hzf : zelenkoHilbertTransform f = hardyRieszProj f - (f - hardyRieszProj f) := by
    rw [zelenkoHilbertTransform_def]; simp only [sub_apply, one_apply_eq_self]
  rw [hzf, hFsub, hFsub, fourier_hardyRieszProj]
  apply Lp.ext
  set Pf : Lp ℂ 2 (volume : Measure ℝ) := hardyRieszSymbolLp • Ff
  filter_upwards [Lp.coeFn_sub Pf (Ff - Pf), Lp.coeFn_sub Ff Pf,
    Lp.coeFn_lpSMul (r := 2) hardyRieszSymbolLp Ff,
    Lp.coeFn_lpSMul (r := 2) (Complex.I • TauCeti.rieszSymbolLp (1 : ℝ)) Ff,
    Lp.coeFn_smul Complex.I (TauCeti.rieszSymbolLp (1 : ℝ)),
    coeFn_hardyRieszSymbolLp, TauCeti.coeFn_rieszSymbolLp (1 : ℝ), hne0] with
      ξ hsub1 hsub2 hsm1 hsm2 hsmI hm hriesz hξ0
  rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hsm1, Pi.smul_apply', hsm2, Pi.smul_apply',
    hsmI, Pi.smul_apply, hm, hriesz, TauCeti.rieszSymbol_apply]
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, one_mul, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hξ0 with hneg | hpos
  · rw [Set.indicator_of_notMem (not_le.mpr hneg), abs_of_neg hneg, div_neg, div_self hξ0]
    push_cast
    calc (0 : ℂ) * Ff ξ - (Ff ξ - (0 : ℂ) * Ff ξ) = -Ff ξ := by ring
      _ = Complex.I ^ 2 * Ff ξ := by rw [Complex.I_sq]; ring
      _ = Complex.I * (-Complex.I * -1) * Ff ξ := by ring
  · rw [Set.indicator_of_mem hpos.le, abs_of_pos hpos, div_self hξ0]
    push_cast
    calc (1 : ℂ) * Ff ξ - (Ff ξ - (1 : ℂ) * Ff ξ) = Ff ξ := by ring
      _ = -(Complex.I ^ 2) * Ff ξ := by rw [Complex.I_sq]; ring
      _ = Complex.I * (-Complex.I * 1) * Ff ξ := by ring

/-- Zelenko's Hilbert transform `H` is self-adjoint (`H† = H`). -/
theorem isSelfAdjoint_zelenkoHilbertTransform : IsSelfAdjoint zelenkoHilbertTransform := by
  rw [isSelfAdjoint_iff, zelenkoHilbertTransform_def]
  change ContinuousLinearMap.adjoint (hardyRieszProj - (1 - hardyRieszProj)) =
    hardyRieszProj - (1 - hardyRieszProj)
  have hP : ContinuousLinearMap.adjoint hardyRieszProj = hardyRieszProj :=
    isSelfAdjoint_hardyRieszProj
  have h1 : ContinuousLinearMap.adjoint
      (1 : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) = 1 :=
    ContinuousLinearMap.adjoint_id
  rw [map_sub, map_sub, h1, hP]

/-- Zelenko's Hilbert transform `H` is an involution (`H ∘ H = 1`). -/
theorem zelenkoHilbertTransform_comp_self :
    zelenkoHilbertTransform ∘L zelenkoHilbertTransform =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ)) := by
  rw [zelenkoHilbertTransform_eq_I_smul_hilbertTransform, smul_comp, comp_smul, smul_smul,
    Complex.I_mul_I, MeasureTheory.hilbertTransform_comp_hilbertTransform, neg_smul, one_smul,
    neg_neg]

end HardyRiesz

end Papers.arxiv_2012_01070
