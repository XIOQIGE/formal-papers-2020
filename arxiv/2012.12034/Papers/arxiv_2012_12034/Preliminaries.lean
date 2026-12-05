module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pintu Bhunia, Kais Feki, Kallol Paul,
   "Numerical radius inequalities for products and sums of semi-Hilbertian space operators",
   arXiv:2012.12034v1, https://arxiv.org/abs/2012.12034. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SemiHilbert
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius

import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Semi-Hilbertian Preliminaries, Yamazaki's Formula, and Lemma 2.1

This module connects the canonical semi-Hilbertian operator API in
`PaperLib.Analysis.InnerProductSpace.SemiHilbert` and
`PaperLib.Analysis.InnerProductSpace.NumericalRange` to the additional notations and
identities used throughout `arXiv:2012.12034` (*Numerical radius inequalities for products and
sums of semi-Hilbertian space operators*, by Pintu Bhunia, Kais Feki, and Kallol Paul):

- the $A$-real part $\Re_A(T) = \frac{1}{2}(T + T^{\sharp_A})$ (`aRealPart`),
- the $A$-spectral radius $r_A(T) = \lim_{n \to \infty} \|T^n\|_A^{1/n}$ (`aSpectralRadius`),
  together with its infimum characterization `\eqref{newrad}`, commutativity
  $r_A(TS) = r_A(ST)$ (`\eqref{commut}`), and bound $r_A(T) \le \omega_A(T)$ (`\eqref{rawa}`),
- Yamazaki's identity $\omega_A(T) = \sup_{\theta \in \mathbb{R}} \|\Re_A(e^{i\theta} T)\|_A$
  (`\eqref{zm}`),
- **Lemma 2.1** (`\label{lem03}`): $\|T\|_A = \omega_A(T) = r_A(T)$ for $A$-selfadjoint $T$.

## Main declarations

- `Papers.«arxiv-2012.12034».aRealPart`: $A$-real part $\Re_A(T) = \frac{1}{2}(T + T^{\sharp_A})$.
- `Papers.«arxiv-2012.12034».aSpectralRadius`: $A$-spectral radius $r_A(T)$.
- `Papers.«arxiv-2012.12034».aSpectralRadius_eq_iInf`,
  `Papers.«arxiv-2012.12034».aSpectralRadius_comp_comm`,
  `Papers.«arxiv-2012.12034».aSpectralRadius_le_semiNumericalRadius`: `\eqref{newrad}`,
  `\eqref{commut}`, `\eqref{rawa}`.
- `Papers.«arxiv-2012.12034».semiNumericalRadius_eq_iSup_deformedOpSeminorm_aRealPart`:
  Yamazaki's identity `\eqref{zm}`.
- `Papers.«arxiv-2012.12034».lemma_2_1`: Lemma 2.1 (`\label{lem03}`).
-/

@[expose] public section

namespace Papers.arxiv_2012_12034

open scoped ComplexConjugate InnerProduct InnerProductSpace
open Complex ContinuousLinearMap

section ClassicalHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Cartesian real part $\Re(T) = \frac{1}{2}(T + T^\dagger)$ of a bounded operator on a complex
Hilbert space. -/
noncomputable def opRealPart (T : E →L[ℂ] E) : E →L[ℂ] E :=
  ((1 / 2 : ℂ)) • (T + T†)

/-- Unfolding lemma for `opRealPart`. -/
theorem opRealPart_def (T : E →L[ℂ] E) : opRealPart T = ((1 / 2 : ℂ)) • (T + T†) := rfl

theorem isSelfAdjoint_opRealPart (T : E →L[ℂ] E) : IsSelfAdjoint (opRealPart T) := by
  simp [IsSelfAdjoint, opRealPart_def, star_smul, star_add, ContinuousLinearMap.star_eq_adjoint,
    add_comm]

theorem numericalRadius_adjoint (T : E →L[ℂ] E) : (T†).numericalRadius = T.numericalRadius := by
  have hle (S : E →L[ℂ] E) : (S†).numericalRadius ≤ S.numericalRadius := by
    rw [numericalRadius_le_iff (numericalRadius_nonneg S)]
    intro x hx
    rw [adjoint_inner_right, ← inner_conj_symm, RCLike.norm_conj]
    simpa [hx] using S.norm_inner_apply_self_le_numericalRadius x
  have h1 : ((T†)†).numericalRadius ≤ (T†).numericalRadius := hle (T†)
  rw [adjoint_adjoint] at h1
  exact le_antisymm (hle T) h1

/-- Yamazaki's classical identity:
$\omega(T) = \sup_{\theta \in \mathbb{R}} \|\Re(e^{i\theta} T)\|$. -/
theorem numericalRadius_eq_iSup_opNorm_opRealPart (T : E →L[ℂ] E) :
    T.numericalRadius = ⨆ θ : ℝ, ‖opRealPart (exp ((θ : ℂ) * I) • T)‖ := by
  have hle (θ : ℝ) : ‖opRealPart (exp ((θ : ℂ) * I) • T)‖ ≤ T.numericalRadius := by
    let R := exp ((θ : ℂ) * I) • T
    rw [← (isSelfAdjoint_opRealPart R).numericalRadius_eq_opNorm, opRealPart_def,
      numericalRadius_smul]
    have hnorm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hnorm_half]
    calc (1 / 2 : ℝ) * (R + R†).numericalRadius
        ≤ (1 / 2 : ℝ) * (R.numericalRadius + (R†).numericalRadius) := by
            gcongr; exact numericalRadius_add_le _ _
      _ = R.numericalRadius := by rw [numericalRadius_adjoint]; ring
      _ = ‖exp ((θ : ℂ) * I)‖ * T.numericalRadius := numericalRadius_smul _ _
      _ = T.numericalRadius := by simp [norm_exp_ofReal_mul_I]
  refine le_antisymm ?_ (ciSup_le hle)
  rw [numericalRadius_le_iff (Real.iSup_nonneg fun θ ↦ norm_nonneg _)]
  intro x hx
  let z : ℂ := ⟪x, T x⟫_ℂ
  let θ : ℝ := -z.arg
  have hrot : exp ((θ : ℂ) * I) * z = (‖z‖ : ℂ) := by
    calc exp ((θ : ℂ) * I) * z
        = exp (((-z.arg : ℝ) : ℂ) * I) * ((‖z‖ : ℂ) * exp ((z.arg : ℂ) * I)) := by
            rw [norm_mul_exp_arg_mul_I z]
      _ = (‖z‖ : ℂ) * (exp (((-z.arg : ℝ) : ℂ) * I) * exp ((z.arg : ℂ) * I)) := by ring
      _ = (‖z‖ : ℂ) * exp (((-z.arg + z.arg : ℝ) : ℂ) * I) := by
            rw [← Complex.exp_add]; simp
      _ = (‖z‖ : ℂ) := by simp
  have hre_inner : (⟪x, opRealPart (exp ((θ : ℂ) * I) • T) x⟫_ℂ).re = ‖z‖ := by
    have h1 : ⟪x, (exp ((θ : ℂ) * I) • T) x⟫_ℂ = (‖z‖ : ℂ) := by
      simp only [smul_apply, inner_smul_right]
      exact hrot
    have h2 : ⟪x, ((exp ((θ : ℂ) * I) • T)†) x⟫_ℂ = (‖z‖ : ℂ) := by
      rw [adjoint_inner_right, ← inner_conj_symm, h1, Complex.conj_ofReal]
    have hfull : ⟪x, opRealPart (exp ((θ : ℂ) * I) • T) x⟫_ℂ = (‖z‖ : ℂ) := by
      rw [opRealPart_def, smul_apply, add_apply, inner_smul_right, inner_add_right, h1, h2]
      norm_num
      ring
    rw [hfull, Complex.ofReal_re]
  have hz_le : ‖z‖ ≤ ‖opRealPart (exp ((θ : ℂ) * I) • T)‖ := by
    calc ‖z‖ = (⟪x, opRealPart (exp ((θ : ℂ) * I) • T) x⟫_ℂ).re := hre_inner.symm
      _ ≤ ‖⟪x, opRealPart (exp ((θ : ℂ) * I) • T) x⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖x‖ * ‖opRealPart (exp ((θ : ℂ) * I) • T) x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖opRealPart (exp ((θ : ℂ) * I) • T)‖ * ‖x‖) := by
          gcongr; exact le_opNorm _ _
      _ = ‖opRealPart (exp ((θ : ℂ) * I) • T)‖ := by rw [hx]; ring
  exact hz_le.trans (le_ciSup ⟨T.numericalRadius, Set.forall_mem_range.mpr hle⟩ θ)

theorem gelfandRadius_mul_comm (T S : E →L[ℂ] E) :
    gelfandRadius (T * S) = gelfandRadius (S * T) := by
  have hle (A B : E →L[ℂ] E) : gelfandRadius (A * B) ≤ gelfandRadius (B * A) := by
    refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    have hr0 : 0 < r := (gelfandRadius_nonneg (B * A)).trans_lt hr
    obtain ⟨D, _, hD⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (B * A) hr
    refine gelfandRadius_le_of_bound (C := max 1 (‖A‖ * ‖B‖ * D / r)) hr0.le fun n ↦ ?_
    cases n with
    | zero =>
      simp only [pow_zero, mul_one]
      exact (norm_id_le (𝕜 := ℂ) (E := E)).trans (le_max_left 1 _)
    | succ m =>
      have hpow : (A * B) ^ (m + 1) = A * (B * A) ^ m * B := by
        induction m with
        | zero => simp
        | succ k ih =>
          calc (A * B) ^ (k + 1 + 1)
              = (A * B) ^ (k + 1) * (A * B) := pow_succ _ _
            _ = A * (B * A) ^ k * B * (A * B) := by rw [ih]
            _ = A * ((B * A) ^ k * (B * A)) * B := by simp only [mul_assoc]
            _ = A * (B * A) ^ (k + 1) * B := by rw [← pow_succ]
      calc ‖(A * B) ^ (m + 1)‖
          ≤ ‖A * (B * A) ^ m‖ * ‖B‖ := by rw [hpow]; exact norm_mul_le _ _
        _ ≤ (‖A‖ * ‖(B * A) ^ m‖) * ‖B‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg B)
        _ ≤ (‖A‖ * (D * r ^ m)) * ‖B‖ := by
            gcongr; exact hD m
        _ = (‖A‖ * ‖B‖ * D / r) * r ^ (m + 1) := by
            rw [pow_succ]; field_simp [hr0.ne']
        _ ≤ max 1 (‖A‖ * ‖B‖ * D / r) * r ^ (m + 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  exact le_antisymm (hle T S) (hle S T)

theorem isSelfAdjoint_gelfandRadius_eq_opNorm {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) :
    gelfandRadius T = ‖T‖ := by
  have h := hT.toReal_spectralRadius_complex_eq_norm
  rw [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.toReal_ofReal (gelfandRadius_nonneg T)] at h
  exact h

end ClassicalHelpers

section SemiHilbertPreliminaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The $A$-real part $\Re_A(T) := \frac{1}{2}(T + T^{\sharp_A})$ (`main.tex:125`). -/
noncomputable def aRealPart (A T : H →L[ℂ] H) : H →L[ℂ] H :=
  ((1 / 2 : ℂ)) • (T + A.semiAdjoint T)

/-- Unfolding lemma for `aRealPart`. -/
theorem aRealPart_def (A T : H →L[ℂ] H) :
    aRealPart A T = ((1 / 2 : ℂ)) • (T + A.semiAdjoint T) := rfl

/-- The $A$-spectral radius $r_A(T) := \lim_{n \to \infty} \|T^n\|_A^{1/n}$ (`\eqref{newrad}`). -/
noncomputable def aSpectralRadius (A T : H →L[ℂ] H) : ℝ :=
  Filter.atTop.limUnder fun n : ℕ ↦ A.deformedOpSeminorm (T ^ n) ^ (n : ℝ)⁻¹

theorem isSemiSelfAdjoint_hasSemiAdjoint {A T : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.IsSemiSelfAdjoint T) : A.HasSemiAdjoint T := by
  rw [hasSemiAdjoint_iff_exists_isDeformedAdjoint hA]
  simp only [isDeformedAdjoint_iff hA]
  refine ⟨T, ?_⟩
  have h := hT.adjoint_eq
  rw [adjoint_comp, (nonneg_iff_isPositive.mp hA).isSelfAdjoint.adjoint_eq] at h
  exact h.symm

theorem isSemiPositive_hasSemiAdjoint {A T : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.IsSemiPositive T) : A.HasSemiAdjoint T :=
  isSemiSelfAdjoint_hasSemiAdjoint hA hT.isSemiSelfAdjoint

theorem isSemiSelfAdjoint_aRealPart {A T : H →L[ℂ] H} (hA : 0 ≤ A) (hT : A.HasSemiAdjoint T) :
    A.IsSemiSelfAdjoint (aRealPart A T) := by
  rw [isSemiSelfAdjoint_def, isSelfAdjoint_iff']
  have h1 : A ∘L aRealPart A T = ((1 / 2 : ℂ)) • (A ∘L T + T† ∘L A) := by
    simp only [aRealPart_def, comp_smul, comp_add, comp_semiAdjoint hT]
  have hadj : (A ∘L aRealPart A T)† = ((1 / 2 : ℂ)) • (T† ∘L A + A ∘L T) := by
    have hA_sa : A† = A := (nonneg_iff_isPositive.mp hA).isSelfAdjoint.adjoint_eq
    have h2 : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    simp only [h1, ← ContinuousLinearMap.star_eq_adjoint, star_smul, star_add, h2]
    simp only [ContinuousLinearMap.star_eq_adjoint, adjoint_comp, adjoint_adjoint, hA_sa]
  rw [hadj, h1, add_comm]

theorem aSpectralRadius_eq_gelfandRadius_semiInduced {A : H →L[ℂ] H} (hA : 0 ≤ A)
    {T : H →L[ℂ] H} (hT : A.IsSemiBounded T) :
    aSpectralRadius A T = gelfandRadius (A.semiInduced hA T hT) := by
  refine Filter.Tendsto.limUnder_eq ?_
  refine (tendsto_gelfandRadius (A.semiInduced hA T hT)).congr fun n ↦ ?_
  rw [← semiInduced_pow hA hT n (hT.pow n), norm_semiInduced hA (T ^ n) (hT.pow n)]

/-- Infimum characterization `\eqref{newrad}`: $r_A(T) = \inf_{n \ge 1} \|T^n\|_A^{1/n}$. -/
theorem aSpectralRadius_eq_iInf {A : H →L[ℂ] H} (hA : 0 ≤ A)
    {T : H →L[ℂ] H} (hT : A.IsSemiBounded T) :
    aSpectralRadius A T = ⨅ n : ℕ+, A.deformedOpSeminorm (T ^ (n : ℕ)) ^ (n : ℝ)⁻¹ := by
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun n ↦ ?_
    rw [aSpectralRadius_eq_gelfandRadius_semiInduced hA hT,
      ← norm_semiInduced hA (T ^ (n : ℕ)) (hT.pow (n : ℕ)),
      semiInduced_pow hA hT (n : ℕ) (hT.pow (n : ℕ))]
    exact gelfandRadius_le_norm_pow (A.semiInduced hA T hT) n.ne_zero
  · have ht : Filter.atTop.Tendsto
        (fun n : ℕ+ ↦ A.deformedOpSeminorm (T ^ (n : ℕ)) ^ (n : ℝ)⁻¹)
        (nhds (aSpectralRadius A T)) := by
      rw [aSpectralRadius_eq_gelfandRadius_semiInduced hA hT]
      refine (tendsto_gelfandRadius' (A.semiInduced hA T hT)).congr fun n ↦ ?_
      rw [← semiInduced_pow hA hT (n : ℕ) (hT.pow (n : ℕ)),
        norm_semiInduced hA (T ^ (n : ℕ)) (hT.pow (n : ℕ))]
    refine ge_of_tendsto' ht fun n ↦ ciInf_le ⟨0, ?_⟩ n
    rintro _ ⟨k, rfl⟩
    exact Real.rpow_nonneg (deformedOpSeminorm_nonneg A _) _

theorem aSpectralRadius_nonneg {A : H →L[ℂ] H} (hA : 0 ≤ A)
    {T : H →L[ℂ] H} (hT : A.IsSemiBounded T) : 0 ≤ aSpectralRadius A T := by
  rw [aSpectralRadius_eq_gelfandRadius_semiInduced hA hT]
  exact gelfandRadius_nonneg _

theorem aSpectralRadius_le_deformedOpSeminorm {A : H →L[ℂ] H} (hA : 0 ≤ A)
    {T : H →L[ℂ] H} (hT : A.IsSemiBounded T) :
    aSpectralRadius A T ≤ A.deformedOpSeminorm T := by
  rw [aSpectralRadius_eq_gelfandRadius_semiInduced hA hT, ← norm_semiInduced hA T hT]
  exact gelfandRadius_le_norm _

/-- Commutativity property `\eqref{commut}`: $r_A(TS) = r_A(ST)$ for $T, S \in
\mathcal{B}_{A^{1/2}}(H)$. -/
theorem aSpectralRadius_comp_comm {A : H →L[ℂ] H} (hA : 0 ≤ A)
    {T S : H →L[ℂ] H} (hT : A.IsSemiBounded T) (hS : A.IsSemiBounded S) :
    aSpectralRadius A (T ∘L S) = aSpectralRadius A (S ∘L T) := by
  rw [aSpectralRadius_eq_gelfandRadius_semiInduced hA (hT.comp hS),
    aSpectralRadius_eq_gelfandRadius_semiInduced hA (hS.comp hT),
    semiInduced_comp hA hT hS, semiInduced_comp hA hS hT, ← mul_def, ← mul_def]
  exact gelfandRadius_mul_comm _ _

/-- Spectral-numerical radius inequality `\eqref{rawa}`: $r_A(T) \le \omega_A(T)$ for $T \in
\mathcal{B}_{A^{1/2}}(H)$. -/
theorem aSpectralRadius_le_semiNumericalRadius {A : H →L[ℂ] H} (hA : 0 ≤ A)
    {T : H →L[ℂ] H} (hT : A.IsSemiBounded T) :
    aSpectralRadius A T ≤ A.semiNumericalRadius T := by
  rw [aSpectralRadius_eq_gelfandRadius_semiInduced hA hT,
    semiNumericalRadius_eq_numericalRadius_semiInduced hA T hT,
    ← ENNReal.ofReal_le_ofReal_iff (numericalRadius_nonneg _),
    ← spectrum.spectralRadius_eq_gelfandRadius]
  exact (A.semiInduced hA T hT).spectralRadius_le_numericalRadius

/-- **Yamazaki's identity** `\eqref{zm}`:
$\omega_A(T) = \sup_{\theta \in \mathbb{R}} \|\Re_A(e^{i\theta} T)\|_A$
for $T \in \mathcal{B}_A(H)$. -/
theorem semiNumericalRadius_eq_iSup_deformedOpSeminorm_aRealPart
    {A : H →L[ℂ] H} (hA : 0 ≤ A) {T : H →L[ℂ] H} (hT : A.HasSemiAdjoint T) :
    A.semiNumericalRadius T =
      ⨆ θ : ℝ, A.deformedOpSeminorm (aRealPart A (exp ((θ : ℂ) * I) • T)) := by
  have hTb := hT.isSemiBounded hA
  rw [semiNumericalRadius_eq_numericalRadius_semiInduced hA T hTb,
    numericalRadius_eq_iSup_opNorm_opRealPart]
  refine iSup_congr fun θ ↦ ?_
  have hθT : A.HasSemiAdjoint (exp ((θ : ℂ) * I) • T) := hT.smul _
  have hre_bdd : A.IsSemiBounded (aRealPart A (exp ((θ : ℂ) * I) • T)) :=
    ((isSemiSelfAdjoint_hasSemiAdjoint hA (isSemiSelfAdjoint_aRealPart hA hθT))).isSemiBounded hA
  rw [← norm_semiInduced hA _ hre_bdd]
  congr 1
  have hθTb : A.IsSemiBounded (exp ((θ : ℂ) * I) • T) := hθT.isSemiBounded hA
  refine eq_semiInduced_of_comp hA hre_bdd (L := opRealPart (exp ((θ : ℂ) * I) •
    A.semiInduced hA T hTb)) ?_
  ext x
  have hadj_eq : (adjoint (exp ((θ : ℂ) * I) • A.semiInduced hA T hTb)) (energyEmbedding A x) =
      energyEmbedding A ((A.semiAdjoint (exp ((θ : ℂ) * I) • T)) x) :=
    (congr_arg (fun f ↦ adjoint f (energyEmbedding A x))
      (semiInduced_smul hA (exp ((θ : ℂ) * I)) hTb (hθT.isSemiBounded hA)).symm).trans
      ((congr_arg (fun f ↦ f (energyEmbedding A x)) (adjoint_semiInduced hA hθT)).trans
        (semiInduced_energyEmbedding hA _ _ x))
  simp only [comp_apply, aRealPart_def, opRealPart_def, smul_apply,
    add_apply, map_smul, map_add, hadj_eq, semiInduced_energyEmbedding]

/-- **Lemma 2.1** (`\label{lem03}`): If $T \in \mathcal{B}(H)$ is $A$-selfadjoint, then
$\|T\|_A = \omega_A(T) = r_A(T)$. -/
theorem lemma_2_1 {A T : H →L[ℂ] H} (hA : 0 ≤ A) (hT : A.IsSemiSelfAdjoint T) :
    A.deformedOpSeminorm T = A.semiNumericalRadius T ∧
      A.semiNumericalRadius T = aSpectralRadius A T := by
  have hTb : A.IsSemiBounded T := (isSemiSelfAdjoint_hasSemiAdjoint hA hT).isSemiBounded hA
  have h_sa : IsSelfAdjoint (A.semiInduced hA T hTb) :=
    (isSelfAdjoint_semiInduced_iff hA hTb).mpr hT
  rw [← norm_semiInduced hA T hTb,
    semiNumericalRadius_eq_numericalRadius_semiInduced hA T hTb,
    aSpectralRadius_eq_gelfandRadius_semiInduced hA hTb]
  exact ⟨h_sa.numericalRadius_eq_opNorm.symm,
    h_sa.numericalRadius_eq_opNorm.trans (isSelfAdjoint_gelfandRadius_eq_opNorm h_sa).symm⟩

end SemiHilbertPreliminaries

end Papers.arxiv_2012_12034
