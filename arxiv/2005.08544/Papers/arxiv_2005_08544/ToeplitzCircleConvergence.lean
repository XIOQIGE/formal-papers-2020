module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter D. van Suijlekom, "Gromov-Hausdorff
   convergence of state spaces for spectral truncations", arXiv:2005.08544v1,
   https://arxiv.org/abs/2005.08544v1, DOI: https://doi.org/10.1016/j.geomphys.2020.104075.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_08544.ToeplitzCircle

import PaperLib.Analysis.Matrix.TriangularSchurMultiplier
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Spectral Truncations of the Circle: Toeplitz Convergence and Erratum Witness

This module completes Section 3.1 of Walter D. van Suijlekom,
*Gromov--Hausdorff convergence of state spaces for spectral truncations* (`arXiv:2005.08544v1`),
and records the counterexample to the intersection typo in the proof of Theorem 5 (`L311`):

- **Lemma 9**: `C¹`-contractivity of the compression map
  `R_n : C(S¹) → Toep_n` (`norm_toeplitzCompress_le`, `lipSeminorm_toeplitzCompress_le`,
  `isC1Contractive_toeplitzCompress`).
- **Lemma 10**: Fejér approximation `‖x - S_n(R_n(x))‖ ≤ γ_n ‖[D, x]‖`
  (`norm_sub_toeplitzSymbol_compress_le`).
- **Lemma 11**: `C¹`-contractivity of the Berezin–Fejér symbol map
  `S_n : Toep_n → C(S¹)` (`norm_toeplitzSymbol_le`, `lipSeminorm_toeplitzSymbol_le`,
  `isC1Contractive_toeplitzSymbol`).
- **Lemma 12**: triangular Schur multiplier estimate
  `‖T - R_n(S_n(T))‖ ≤ γ'_n ‖[D_n, T]‖` with
  `γ'_n = (2 / n) (1 + (1 / π) (1 + log n)) → 0` (`toeplitzGammaPrime`,
  `tendsto_toeplitzGammaPrime`, `norm_sub_toeplitzCompress_symbol_le`).
- **Proposition 13**: explicit `C¹`-approximate order isomorphism
  `isC1ApproximateOrderIsoWith_toeplitz` and Gromov–Hausdorff convergence
  `tendsto_ghDist_toeplitz_circle`.
- **Source erratum witness** (`OpSystGHconvV6.tex:311`): `circleEvalState` and
  `inter_correspondence_not_metricCorrespondence_toeplitz`, proving that the intersection of
  the pullback graphs in `S(Toep_n) × S(C(S¹))` is not a metric correspondence for any `n ≥ 1`.

## Source correspondence

- `OpSystGHconvV6.tex`, Section 3.1 (`L401-481`) and Section 2.1
  (`L311`, `arXiv:2005.08544`):
  - Lemma 9 (, `L403-413`): `norm_toeplitzCompress_le`,
    `lipSeminorm_toeplitzCompress_le`, `isC1Contractive_toeplitzCompress`.
  - Lemma 10 (, `L415-431`): `norm_sub_toeplitzSymbol_compress_le`.
  - Lemma 11 (, `L433-444`): `norm_toeplitzSymbol_le`,
    `lipSeminorm_toeplitzSymbol_le`, `isC1Contractive_toeplitzSymbol`.
  - Lemma 12 (, `L447-474`): `toeplitzGammaPrime`,
    `tendsto_toeplitzGammaPrime`, `norm_sub_toeplitzCompress_symbol_le`.
  - Proposition 13 (, `L477-481`): `isC1ApproximateOrderIsoWith_toeplitz`,
    `tendsto_ghDist_toeplitz_circle`.
  - Erratum counterexample (`L311`): `inter_correspondence_not_metricCorrespondence_toeplitz`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ComplexOrder ContDiff ENNReal InnerProductSpace Matrix
open scoped Matrix.Norms.L2Operator NNReal Papers.arxiv_2005_08544

namespace Papers.arxiv_2005_08544

noncomputable section

/-! ### 1. Lemmas 9–12 and Proposition 13 (`prop:gh-toep`) -/

section EstimatesAndConvergence

/-- **Lemma 9 (1)** (, `L403`): `‖R_n(x)‖ ≤ ‖x‖`. -/
theorem norm_toeplitzCompress_le (n : ℕ) (x : circleOpSys) :
    ‖toeplitzCompress n x‖ ≤ ‖x‖ := by
  rw [← OperatorSubsystem.norm_coe, ← OperatorSubsystem.norm_coe, coe_toeplitzCompress]
  exact norm_toeplitzRawCompress_le n (x : CircleH →L[ℂ] CircleH)

/-- **Lemma 9 (2)** (, `L403`): `‖[D_n, R_n(x)]‖ ≤ ‖[D, x]‖` for
`x ∈ C^∞(S¹)`. -/
theorem lipSeminorm_toeplitzCompress_le (n : ℕ) (x : circleSpectralTriple.denseSubspace) :
    (toeplitzSpectralTriple n).lipSeminorm (toeplitzCompress n x.1) ≤
      circleSpectralTriple.lipSeminorm x.1 := by
  let y : circleOpSys := x.1
  have hy : y ∈ circleSpectralTriple.denseSubspace := x.2
  change (toeplitzSpectralTriple n).lipSeminorm (toeplitzCompress n y) ≤
    circleSpectralTriple.lipSeminorm y
  rw [lipSeminorm_toeplitzSpectralTriple, circleSpectralTriple.lipSeminorm_of_mem hy]
  have hcomm :
      (toeplitzSpectralTriple n).commutatorCLM ⟨toeplitzCompress n y, trivial⟩ =
        toeplitzRawCompress n (circleSpectralTriple.commutatorCLM ⟨y, hy⟩) := by
    ext v k
    rw [toeplitzSpectralTriple_commutatorCLM_eq]
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      coe_toeplitzCompress, toeplitzRawCompress_apply]
    let vdom : circleDirac.domain := ⟨toeplitzEmbed n v, toeplitzEmbed_mem_circleDirac_domain n v⟩
    have hcomp := circleSpectralTriple.commutatorCLM_apply_coe ⟨y, hy⟩ vdom
    have hact :
        (toeplitzEmbed n).toContinuousLinearMap.adjoint
            (circleSpectralTriple.commutatorCLM ⟨y, hy⟩ (toeplitzEmbed n v)) =
          toeplitzDiracCLM n
              ((toeplitzEmbed n).toContinuousLinearMap.adjoint
                ((y : CircleH →L[ℂ] CircleH) (toeplitzEmbed n v))) -
            (toeplitzEmbed n).toContinuousLinearMap.adjoint
              ((y : CircleH →L[ℂ] CircleH) (toeplitzEmbed n (toeplitzDiracCLM n v))) := by
      change (toeplitzEmbed n).toContinuousLinearMap.adjoint
          (circleSpectralTriple.commutatorCLM ⟨y, hy⟩ (vdom : CircleH)) = _
      rw [hcomp, map_sub]
      congr 1
      · exact toeplitzEmbed_adjoint_circleDirac n _
      · congr 2
        exact circleDirac_toeplitzEmbed n v
    exact congrArg (fun w : ToeplitzH n ↦ w.ofLp k) hact.symm
  rw [hcomm]
  exact norm_toeplitzRawCompress_le n (circleSpectralTriple.commutatorCLM ⟨y, hy⟩)

/-- `C¹`-contractivity of `R_n : C(S¹) → Toep_n` (Lemma 9). -/
theorem isC1Contractive_toeplitzCompress (n : ℕ) :
    IsC1Contractive circleSpectralTriple (toeplitzSpectralTriple n) (toeplitzCompress n) where
  norm_le x := norm_toeplitzCompress_le n x
  mem_denseSubspace _ := trivial
  lipSeminorm_le := lipSeminorm_toeplitzCompress_le n

/-- **Lemma 10** (, `L415`): `‖x - S_n(R_n(x))‖ ≤ γ_n ‖[D, x]‖` for
`x ∈ C^∞(S¹)`, where `γ_n = circleFejerFirstMoment n → 0`. -/
theorem norm_sub_toeplitzSymbol_compress_le {n : ℕ} (hn : 0 < n)
    (x : circleSmoothSubspace) :
    ‖x.1 - toeplitzSymbol n (toeplitzCompress n x.1)‖ ≤
      circleFejerFirstMoment n * circleSpectralTriple.lipSeminorm x.1 := by
  let f : C(CircleSpace, ℂ) := continuousOfCircleOp x.1
  have hf : f ∈ circleSmoothSubmodule := (mem_circleSmoothSubspace_iff x.1).mp x.2
  have hx : x.1 = circleOpOfContinuous f := (circleOpOfContinuous_continuousOfCircleOp x.1).symm
  rw [hx, ← norm_continuousOfCircleOp, map_sub, continuousOfCircleOp_circleOpOfContinuous,
    toeplitzSymbol_compress_eq_fejer hn f]
  exact norm_sub_circleFejerConv_le hn f hf

theorem toeplitzSymbol_mem_circleSmoothSubspace (n : ℕ) (T : toeplitzOpSys n) :
    toeplitzSymbol n T ∈ circleSmoothSubspace := by
  rw [mem_circleSmoothSubspace_iff, continuousOfCircleOp_toeplitzSymbol]
  have hsum : toeplitzSymbolFun n (T : ToeplitzH n →L[ℂ] ToeplitzH n) =
      ((n : ℂ)⁻¹) • ∑ j : Fin n, ∑ k : Fin n,
        toeplitzEntry (T : ToeplitzH n →L[ℂ] ToeplitzH n) j k •
          fourier (T := 2 * Real.pi) ((j : ℤ) - (k : ℤ)) := by
    ext x
    rw [toeplitzSymbolFun_eq_double_sum]
    simp [smul_eq_mul]
  rw [hsum]
  exact circleSmoothSubmodule.smul_mem _ <|
    circleSmoothSubmodule.sum_mem fun j _ ↦ circleSmoothSubmodule.sum_mem fun k _ ↦
      circleSmoothSubmodule.smul_mem _ (fourier_mem_circleSmoothSubmodule _)

/-- **Lemma 11 (1)** (, `L433`): `‖S_n(T)‖ ≤ ‖T‖`. -/
theorem norm_toeplitzSymbol_le (n : ℕ) (T : toeplitzOpSys n) :
    ‖toeplitzSymbol n T‖ ≤ ‖T‖ := by
  rw [← norm_continuousOfCircleOp, continuousOfCircleOp_toeplitzSymbol]
  refine (ContinuousMap.norm_le _ (norm_nonneg T)).mpr fun x ↦ ?_
  rw [toeplitzSymbolFun_apply]
  have hpsi : ‖toeplitzPsi n‖ ≤ 1 := norm_toeplitzPsi_le_one n
  have hact : ‖toeplitzCircleAction n x (T : ToeplitzH n →L[ℂ] ToeplitzH n)‖ ≤ ‖T‖ := by
    rw [← OperatorSubsystem.norm_coe]
    exact norm_toeplitzCircleAction_le n x _
  calc ‖⟪toeplitzPsi n,
          toeplitzCircleAction n x (T : ToeplitzH n →L[ℂ] ToeplitzH n) (toeplitzPsi n)⟫_ℂ‖
      ≤ ‖toeplitzPsi n‖ *
          ‖toeplitzCircleAction n x (T : ToeplitzH n →L[ℂ] ToeplitzH n) (toeplitzPsi n)‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖toeplitzPsi n‖ *
          (‖toeplitzCircleAction n x (T : ToeplitzH n →L[ℂ] ToeplitzH n)‖ * ‖toeplitzPsi n‖) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * (‖T‖ * 1) := by gcongr
    _ = ‖T‖ := by ring

private lemma circleDeriv_finset_sum {ι : Type*} (s : Finset ι) (g : ι → C(CircleSpace, ℂ))
    (hg : ∀ i ∈ s, g i ∈ circleSmoothSubmodule) :
    circleDeriv (∑ i ∈ s, g i) = ∑ i ∈ s, circleDeriv (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext y; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
    rw [Finset.sum_empty, circleDeriv_coe_of_mem circleSmoothSubmodule.zero_mem]
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      circleDeriv_add (hg a (Finset.mem_insert_self a s))
        (circleSmoothSubmodule.sum_mem fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]

private lemma circleDeriv_toeplitzSymbolFun (n : ℕ) (T : toeplitzOpSys n)
    (x : CircleSpace) :
    (-Complex.I) * circleDeriv (toeplitzSymbolFun n (T : ToeplitzH n →L[ℂ] ToeplitzH n)) x =
      ⟪toeplitzPsi n,
        toeplitzCircleAction n x
          ((toeplitzSpectralTriple n).commutatorCLM ⟨T, trivial⟩)
          (toeplitzPsi n)⟫_ℂ := by
  have hsum : toeplitzSymbolFun n (T : ToeplitzH n →L[ℂ] ToeplitzH n) =
      ((n : ℂ)⁻¹) • ∑ j : Fin n, ∑ k : Fin n,
        toeplitzEntry (T : ToeplitzH n →L[ℂ] ToeplitzH n) j k •
          fourier (T := 2 * Real.pi) ((j : ℤ) - (k : ℤ)) := by
    ext y
    rw [toeplitzSymbolFun_eq_double_sum]
    simp [smul_eq_mul]
  have hterm_sm (j k : Fin n) :
      toeplitzEntry (T : ToeplitzH n →L[ℂ] ToeplitzH n) j k •
        fourier (T := 2 * Real.pi) ((j : ℤ) - (k : ℤ)) ∈ circleSmoothSubmodule :=
    circleSmoothSubmodule.smul_mem _ (fourier_mem_circleSmoothSubmodule _)
  have hrow_sm (j : Fin n) :
      (∑ k : Fin n, toeplitzEntry (T : ToeplitzH n →L[ℂ] ToeplitzH n) j k •
        fourier (T := 2 * Real.pi) ((j : ℤ) - (k : ℤ))) ∈ circleSmoothSubmodule :=
    circleSmoothSubmodule.sum_mem fun k _ ↦ hterm_sm j k
  have hderiv :
      circleDeriv (toeplitzSymbolFun n (T : ToeplitzH n →L[ℂ] ToeplitzH n)) =
        ((n : ℂ)⁻¹) • ∑ j : Fin n, ∑ k : Fin n,
          (toeplitzEntry (T : ToeplitzH n →L[ℂ] ToeplitzH n) j k *
            ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I)) •
            fourier (T := 2 * Real.pi) ((j : ℤ) - (k : ℤ)) := by
    rw [hsum, circleDeriv_smul _ (circleSmoothSubmodule.sum_mem fun j _ ↦ hrow_sm j)]
    congr 1
    rw [circleDeriv_finset_sum Finset.univ _ (fun j _ ↦ hrow_sm j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [circleDeriv_finset_sum Finset.univ _ (fun k _ ↦ hterm_sm j k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [circleDeriv_smul _ (fourier_mem_circleSmoothSubmodule _), circleDeriv_fourier, smul_smul]
  rw [hderiv, inner_toeplitzPsi_apply]
  simp only [ContinuousMap.smul_apply, ContinuousMap.sum_apply, smul_eq_mul,
    toeplitzEntry_circleAction, toeplitzEntry_commutatorCLM]
  rw [← mul_assoc, mul_comm (-Complex.I) ((n : ℂ)⁻¹), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hI : (-Complex.I) * Complex.I = 1 := by simp [Complex.I_mul_I]
  calc (-Complex.I) *
        (toeplitzEntry (T : ToeplitzH n →L[ℂ] ToeplitzH n) j k *
          ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I) *
          fourier (T := 2 * Real.pi) ((j : ℤ) - (k : ℤ)) x)
      = ((-Complex.I) * Complex.I) *
          ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) *
            toeplitzEntry (T : ToeplitzH n →L[ℂ] ToeplitzH n) j k *
            fourier (T := 2 * Real.pi) ((j : ℤ) - (k : ℤ)) x) := by ring
    _ = (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) *
          toeplitzEntry (T : ToeplitzH n →L[ℂ] ToeplitzH n) j k *
          fourier (T := 2 * Real.pi) ((j : ℤ) - (k : ℤ)) x := by rw [hI, one_mul]

/-- **Lemma 11 (2)** (, `L433`): `‖[D, S_n(T)]‖ ≤ ‖[D_n, T]‖` for
`T ∈ Toep_n`. -/
theorem lipSeminorm_toeplitzSymbol_le (n : ℕ) (T : toeplitzOpSys n) :
    circleSpectralTriple.lipSeminorm (toeplitzSymbol n T) ≤
      (toeplitzSpectralTriple n).lipSeminorm T := by
  have hsm : toeplitzSymbolFun n (T : ToeplitzH n →L[ℂ] ToeplitzH n) ∈ circleSmoothSubmodule := by
    have hmem := (mem_circleSmoothSubspace_iff (toeplitzSymbol n T)).mp
      (toeplitzSymbol_mem_circleSmoothSubspace n T)
    rwa [continuousOfCircleOp_toeplitzSymbol] at hmem
  rw [toeplitzSymbol_apply, lipSeminorm_circleSpectralTriple _ hsm,
    lipSeminorm_toeplitzSpectralTriple]
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ ?_
  have hnorm :
      ‖circleDeriv (toeplitzSymbolFun n (T : ToeplitzH n →L[ℂ] ToeplitzH n)) x‖ =
        ‖(-Complex.I) *
          circleDeriv (toeplitzSymbolFun n (T : ToeplitzH n →L[ℂ] ToeplitzH n)) x‖ := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
  rw [hnorm, circleDeriv_toeplitzSymbolFun n T x]
  have hpsi : ‖toeplitzPsi n‖ ≤ 1 := norm_toeplitzPsi_le_one n
  have hact := norm_toeplitzCircleAction_le n x
    ((toeplitzSpectralTriple n).commutatorCLM ⟨T, trivial⟩)
  calc ‖⟪toeplitzPsi n,
          toeplitzCircleAction n x
            ((toeplitzSpectralTriple n).commutatorCLM ⟨T, trivial⟩)
            (toeplitzPsi n)⟫_ℂ‖
      ≤ ‖toeplitzPsi n‖ *
          ‖toeplitzCircleAction n x
            ((toeplitzSpectralTriple n).commutatorCLM ⟨T, trivial⟩)
            (toeplitzPsi n)‖ := norm_inner_le_norm _ _
    _ ≤ ‖toeplitzPsi n‖ *
          (‖toeplitzCircleAction n x
            ((toeplitzSpectralTriple n).commutatorCLM ⟨T, trivial⟩)‖ *
            ‖toeplitzPsi n‖) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * (‖(toeplitzSpectralTriple n).commutatorCLM ⟨T, trivial⟩‖ * 1) := by gcongr
    _ = ‖(toeplitzSpectralTriple n).commutatorCLM ⟨T, trivial⟩‖ := by ring

/-- `C¹`-contractivity of `S_n : Toep_n → C(S¹)` (Lemma 11). -/
theorem isC1Contractive_toeplitzSymbol (n : ℕ) :
    IsC1Contractive (toeplitzSpectralTriple n) circleSpectralTriple (toeplitzSymbol n) where
  norm_le T := norm_toeplitzSymbol_le n T
  mem_denseSubspace T := toeplitzSymbol_mem_circleSmoothSubspace n T.1
  lipSeminorm_le T := lipSeminorm_toeplitzSymbol_le n T.1

/-- The explicit error sequence `γ'_n = (2 / n) (1 + (1 / π) (1 + log n))` from Lemma 12
(`L474`). -/
def toeplitzGammaPrime (n : ℕ) : ℝ :=
  (2 / (n : ℝ)) * (1 + (1 / Real.pi) * (1 + Real.log (n : ℝ)))

theorem toeplitzGammaPrime_def (n : ℕ) :
    toeplitzGammaPrime n =
      (2 / (n : ℝ)) * (1 + (1 / Real.pi) * (1 + Real.log (n : ℝ))) := by rfl

theorem toeplitzGammaPrime_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ toeplitzGammaPrime n := by
  rw [toeplitzGammaPrime_def]
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Convergence `γ'_n → 0` as `n → ∞` (`L474`). -/
theorem tendsto_toeplitzGammaPrime : Tendsto toeplitzGammaPrime atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    simpa [Function.comp_def, Real.rpow_one] using h.comp tendsto_natCast_atTop_atTop
  have heq : toeplitzGammaPrime =
      fun n : ℕ ↦
        (2 * (1 + 1 / Real.pi)) * (n : ℝ)⁻¹ + (2 / Real.pi) * (Real.log (n : ℝ) / n) := by
    ext n
    rw [toeplitzGammaPrime_def]
    ring
  rw [heq]
  simpa using (hinv.const_mul (2 * (1 + 1 / Real.pi))).add (hlog.const_mul (2 / Real.pi))

/-- **Lemma 12** (, `L447`): for `n ≥ 1` and `T ∈ Toep_n`,
`‖T - R_n(S_n(T))‖ ≤ γ'_n ‖[D_n, T]‖` via the triangular Schur multiplier decomposition
`T - R_n(S_n(T)) = (1 / n) (T_n - T_n^*) ⊙ [D_n, T]` and Angelos–Cowen–Narayan (1992). -/
theorem norm_sub_toeplitzCompress_symbol_le {n : ℕ} (hn : 0 < n)
    (T : toeplitzOpSys n) :
    ‖T - toeplitzCompress n (toeplitzSymbol n T)‖ ≤
      toeplitzGammaPrime n * (toeplitzSpectralTriple n).lipSeminorm T := by
  obtain ⟨a, ha⟩ := (mem_toeplitzOpSys_iff n (T : ToeplitzH n →L[ℂ] ToeplitzH n)).mp T.2
  have hmat :
      toeplitzMatrix ((T - toeplitzCompress n (toeplitzSymbol n T) : toeplitzOpSys n) :
          ToeplitzH n →L[ℂ] ToeplitzH n) =
        ((n : ℂ)⁻¹) •
          (Matrix.strictSignMatrix ℂ n ⊙
            toeplitzMatrix ((toeplitzSpectralTriple n).commutatorCLM ⟨T, trivial⟩)) := by
    ext j k
    have hsym_eq : continuousOfCircleOp (toeplitzSymbol n T) =
        ∑ m ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1),
          (((1 - (m.natAbs : ℝ) / n : ℝ) : ℂ) * a m) • fourier (T := 2 * Real.pi) m := by
      ext x
      rw [continuousOfCircleOp_toeplitzSymbol, toeplitzSymbolFun_eq_fejer_sum hn ha x]
      simp [smul_eq_mul, mul_assoc]
    have hmem : (j : ℤ) - (k : ℤ) ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1) := by
      rw [Finset.mem_Icc]; omega
    have hcomp_entry :
        toeplitzEntry (toeplitzCompress n (toeplitzSymbol n T) : ToeplitzH n →L[ℂ] ToeplitzH n)
            j k =
          ((1 - (((j : ℤ) - (k : ℤ)).natAbs : ℝ) / n : ℝ) : ℂ) * a ((j : ℤ) - (k : ℤ)) := by
      have hts : toeplitzSymbol n T =
          circleOpOfContinuous (continuousOfCircleOp (toeplitzSymbol n T)) :=
        (circleOpOfContinuous_continuousOfCircleOp _).symm
      rw [hts, toeplitzEntry_compress_circleOpOfContinuous, hsym_eq]
      exact fourierCoeff_trigPoly (fun m ↦ ((1 - (m.natAbs : ℝ) / n : ℝ) : ℂ) * a m) hmem
    simp only [toeplitzMatrix_apply, Matrix.smul_apply, Matrix.hadamard_apply, smul_eq_mul,
      toeplitzEntry_commutatorCLM, Matrix.strictSignMatrix_apply]
    change toeplitzEntry ((T : ToeplitzH n →L[ℂ] ToeplitzH n) -
        (toeplitzCompress n (toeplitzSymbol n T) : ToeplitzH n →L[ℂ] ToeplitzH n)) j k = _
    rw [toeplitzEntry_sub, hcomp_entry, ha j k]
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rcases lt_trichotomy k j with hkj | rfl | hjk
    · have hpos : (0 : ℤ) ≤ (j : ℤ) - (k : ℤ) := by omega
      have habs : ((((j : ℤ) - (k : ℤ)).natAbs : ℕ) : ℂ) = ((j.1 : ℂ) - (k.1 : ℂ)) := by
        have h1 : (((j : ℤ) - (k : ℤ)).natAbs : ℤ) = (j : ℤ) - (k : ℤ) :=
          Int.natAbs_of_nonneg hpos
        have h2 := congrArg (Int.cast : ℤ → ℂ) h1
        simpa using h2
      simp only [hkj, ↓reduceIte, one_mul]
      push_cast
      rw [habs]
      field_simp [hnc]
      ring
    · simp
    · have hneg : (j : ℤ) - (k : ℤ) ≤ 0 := by omega
      have habs : ((((j : ℤ) - (k : ℤ)).natAbs : ℕ) : ℂ) = -((j.1 : ℂ) - (k.1 : ℂ)) := by
        have h1 : (((j : ℤ) - (k : ℤ)).natAbs : ℤ) = -((j : ℤ) - (k : ℤ)) :=
          Int.ofNat_natAbs_of_nonpos hneg
        have h2 := congrArg (Int.cast : ℤ → ℂ) h1
        simpa using h2
      have hnot : ¬ k < j := not_lt.mpr hjk.le
      simp only [hnot, ↓reduceIte, hjk]
      push_cast
      rw [habs]
      field_simp [hnc]
      ring
  have hschur : (Matrix.strictSignMatrix ℂ n).schurMultiplierNorm ≤
      2 * (1 + (1 / Real.pi) * (1 + Real.log (n : ℝ))) := by
    rw [Matrix.strictSignMatrix_eq_sub_conjTranspose, sub_eq_add_neg]
    calc (Matrix.lowerTriangularOnes ℂ n + -(Matrix.lowerTriangularOnes ℂ n)ᴴ).schurMultiplierNorm
        ≤ (Matrix.lowerTriangularOnes ℂ n).schurMultiplierNorm +
            (-(Matrix.lowerTriangularOnes ℂ n)ᴴ).schurMultiplierNorm :=
          Matrix.schurMultiplierNorm_add_le _ _
      _ = 2 * (Matrix.lowerTriangularOnes ℂ n).schurMultiplierNorm := by
          rw [Matrix.schurMultiplierNorm_neg, Matrix.schurMultiplierNorm_conjTranspose]; ring
      _ ≤ 2 * (1 + (1 / Real.pi) * (1 + Real.log (n : ℝ))) := by
          gcongr; exact Matrix.schurMultiplierNorm_lowerTriangularOnes_le hn
  rw [← OperatorSubsystem.norm_coe, ← norm_toeplitzMatrix, hmat, norm_smul, norm_inv,
    Complex.norm_natCast, lipSeminorm_toeplitzSpectralTriple, ← norm_toeplitzMatrix]
  have hhad := Matrix.l2_opNorm_hadamard_le_schurMultiplierNorm_mul (Matrix.strictSignMatrix ℂ n)
    (toeplitzMatrix ((toeplitzSpectralTriple n).commutatorCLM ⟨T, trivial⟩))
  calc (n : ℝ)⁻¹ * ‖Matrix.strictSignMatrix ℂ n ⊙
          toeplitzMatrix ((toeplitzSpectralTriple n).commutatorCLM ⟨T, trivial⟩)‖
      ≤ (n : ℝ)⁻¹ * ((Matrix.strictSignMatrix ℂ n).schurMultiplierNorm *
          ‖toeplitzMatrix ((toeplitzSpectralTriple n).commutatorCLM ⟨T, trivial⟩)‖) := by
        gcongr
    _ ≤ (n : ℝ)⁻¹ * ((2 * (1 + (1 / Real.pi) * (1 + Real.log (n : ℝ)))) *
          ‖toeplitzMatrix ((toeplitzSpectralTriple n).commutatorCLM ⟨T, trivial⟩)‖) := by
        gcongr
    _ = toeplitzGammaPrime n *
          ‖toeplitzMatrix ((toeplitzSpectralTriple n).commutatorCLM ⟨T, trivial⟩)‖ := by
        rw [toeplitzGammaPrime_def]; ring

private lemma nontrivial_circleH_toeplitz : Nontrivial CircleH := by
  refine ⟨⟨fourierBasis (T := 2 * Real.pi) 0, 0, fun h ↦ ?_⟩⟩
  have h1 : ‖fourierBasis (T := 2 * Real.pi) 0‖ = 1 :=
    (fourierBasis (T := 2 * Real.pi)).orthonormal.1 0
  rw [h, norm_zero] at h1
  norm_num at h1

scoped instance instNontrivialCircleHToeplitz : Nontrivial CircleH := nontrivial_circleH_toeplitz

/-- Explicit-rate `C¹`-approximate order isomorphism between `{(Toep_{n+1}, P_{n+1} L²(S¹),
P_{n+1} D P_{n+1})}` and `(C^∞(S¹), L²(S¹), -i d/dx)` (`L477`). -/
theorem isC1ApproximateOrderIsoWith_toeplitz :
    IsC1ApproximateOrderIsoWith
      (fun n ↦ toeplitzSpectralTriple (n + 1)) circleSpectralTriple
      (fun n ↦ toeplitzCompress (n + 1)) (fun n ↦ toeplitzSymbol (n + 1))
      (fun n ↦ circleFejerFirstMoment (n + 1)) (fun n ↦ toeplitzGammaPrime (n + 1)) where
  isPositive_R n := isPositive_toeplitzCompress (n + 1)
  isUnital_R n := isUnital_toeplitzCompress (n + 1)
  isPositive_S n := isPositive_toeplitzSymbol (n + 1)
  isUnital_S n := isUnital_toeplitzSymbol (Nat.succ_pos n)
  nonneg_gamma n := circleFejerFirstMoment_nonneg (n + 1)
  nonneg_gamma' n := toeplitzGammaPrime_nonneg (Nat.succ_pos n)
  tendsto_gamma := tendsto_circleFejerFirstMoment.comp (tendsto_add_atTop_nat 1)
  tendsto_gamma' := tendsto_toeplitzGammaPrime.comp (tendsto_add_atTop_nat 1)
  approx_target n a := by
    rw [norm_sub_rev]
    exact norm_sub_toeplitzSymbol_compress_le (Nat.succ_pos n) a
  approx_source n h := by
    rw [norm_sub_rev]
    exact norm_sub_toeplitzCompress_symbol_le (Nat.succ_pos n) h.1
  c1Contractive_R n := isC1Contractive_toeplitzCompress (n + 1)
  c1Contractive_S n := isC1Contractive_toeplitzSymbol (n + 1)

/-- **Proposition 13** (, `L478-481`): the state spaces
`(S(Toep_{n+1}), d_{n+1})` converge to `(S(C(S¹)), d)` in Gromov–Hausdorff distance as `n → ∞`. -/
theorem tendsto_ghDist_toeplitz_circle :
    Tendsto
      (fun n ↦ ghDistStateSpaces (toeplitzSpectralTriple (n + 1)) circleSpectralTriple
        (toeplitzSpectralTriple_agreesWithWeakStar (Nat.succ_pos n))
        circleSpectralTriple_agreesWithWeakStar)
      atTop (𝓝 0) := by
  refine squeeze_zero
    (fun n ↦ ghDistStateSpaces_nonneg (toeplitzSpectralTriple (n + 1)) circleSpectralTriple
      (toeplitzSpectralTriple_agreesWithWeakStar (Nat.succ_pos n))
      circleSpectralTriple_agreesWithWeakStar)
    (ghDist_stateSpace_le
      (fun n ↦ toeplitzSpectralTriple_agreesWithWeakStar (Nat.succ_pos n))
      circleSpectralTriple_agreesWithWeakStar
      isC1ApproximateOrderIsoWith_toeplitz)
    ?_
  simpa using isC1ApproximateOrderIsoWith_toeplitz.tendsto_gamma.add
    isC1ApproximateOrderIsoWith_toeplitz.tendsto_gamma'

end EstimatesAndConvergence

/-! ### 2. Source Erratum Witness (`OpSystGHconvV6.tex:311`, `\cap` vs. `\cup`) -/

section ErratumCounterexample

/-- Evaluation pure state `ev_x : f ↦ f(x)` on `circleOpSys`. -/
def circleEvalState (x : CircleSpace) : circleOpSys.stateSpace :=
  let f : circleOpSys →ₗ[ℂ] ℂ :=
    { toFun := fun a ↦ continuousOfCircleOp a x
      map_add' := fun a b ↦ by simp
      map_smul' := fun c a ↦ by simp }
  have hf_bound : ∀ a : circleOpSys, ‖f a‖ ≤ 1 * ‖a‖ := fun a ↦ by
    rw [one_mul, ← norm_continuousOfCircleOp]
    exact ContinuousMap.norm_coe_le_norm (continuousOfCircleOp a) x
  ⟨StrongDual.toWeakDual (f.mkContinuous 1 hf_bound),
    by
      change continuousOfCircleOp 1 x = 1
      simp,
    fun a ha ↦ by
      have ha' : 0 ≤ a := (OperatorSubsystem.nonneg_iff_coe_nonneg).mpr ha
      exact (nonneg_iff_continuousOfCircleOp_nonneg a).mp ha' x⟩

@[simp] theorem circleEvalState_apply (x : CircleSpace) (a : circleOpSys) :
    (circleEvalState x).1 a = continuousOfCircleOp a x := by rfl

/-- Counterexample to the intersection typo in the proof of Theorem 5 (`OpSystGHconvV6.tex:311`):
for every `n ≥ 1` (in particular `n = 2`), the intersection
`{(φ_n, R_n^* φ_n)} ∩ {(S_n^* φ, φ)}` in `S(Toep_n) × S(C(S¹))` fails to project surjectively
onto `S(C(S¹))` (the evaluation state `ev_0` is omitted because `R_n(e_n) = 0` whereas
`ev_0(e_n) = 1`), and hence is NOT a metric correspondence. -/
theorem inter_correspondence_not_metricCorrespondence_toeplitz {n : ℕ} (hn : 0 < n) :
    ¬ GromovHausdorff.IsMetricCorrespondence
      ({ p : (toeplitzOpSys n).stateSpace × circleOpSys.stateSpace |
          p.2 = pullbackState (toeplitzCompress n) (isPositive_toeplitzCompress n)
            (isUnital_toeplitzCompress n) p.1 } ∩
       { p : (toeplitzOpSys n).stateSpace × circleOpSys.stateSpace |
          p.1 = pullbackState (toeplitzSymbol n) (isPositive_toeplitzSymbol n)
            (isUnital_toeplitzSymbol hn) p.2 }) := by
  intro hcorr
  obtain ⟨φₙ, hmem⟩ := (GromovHausdorff.isMetricCorrespondence_iff.mp hcorr).2
    (circleEvalState 0)
  have hpb : circleEvalState 0 =
      pullbackState (toeplitzCompress n) (isPositive_toeplitzCompress n)
        (isUnital_toeplitzCompress n) φₙ := hmem.1
  let eₙ : circleOpSys := circleOpOfContinuous (fourier (T := 2 * Real.pi) (n : ℤ))
  have hcomp_zero : toeplitzCompress n eₙ = 0 := by
    apply Subtype.ext
    refine ext_of_toeplitzEntry fun j k ↦ ?_
    rw [toeplitzEntry_compress_circleOpOfContinuous, ZeroMemClass.coe_zero, toeplitzEntry_zero]
    have hfc := congrFun (fourierCoeff_fourier (T := 2 * Real.pi) (n : ℤ)) ((j : ℤ) - (k : ℤ))
    have hne : ((j : ℤ) - (k : ℤ)) ≠ (n : ℤ) := by omega
    rw [hfc, Pi.single_eq_of_ne hne]
  have heval := congrArg (fun ψ : circleOpSys.stateSpace ↦ ψ.1 eₙ) hpb
  simp only [circleEvalState_apply, pullbackState_apply, hcomp_zero,
    continuousOfCircleOp_circleOpOfContinuous, eₙ] at heval
  rw [show φₙ.1 0 = 0 from φₙ.1.toLinearMap.map_zero] at heval
  have hf0 : fourier (T := 2 * Real.pi) (n : ℤ) (0 : CircleSpace) = 1 := by
    change fourier (T := 2 * Real.pi) (n : ℤ) ((0 : ℝ) : CircleSpace) = 1
    simp
  rw [hf0] at heval
  exact one_ne_zero heval

end ErratumCounterexample

end

end Papers.arxiv_2005_08544
