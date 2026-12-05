module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhanth Mohanty, Ryan O'Donnell, and
   Pedro Paredes, "The SDP Value for Random Two-Eigenvalue CSPs", lipics-stacs-2020-50, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.50. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Hilbert Space Operator Theory Preliminaries

Operator-theoretic preliminaries from Section B.2 of Sidhanth Mohanty, Ryan O'Donnell, and
Pedro Paredes, *The SDP Value for Random Two-Eigenvalue CSPs* (LIPIcs STACS 2020, 50:1–50:17,
DOI: `10.4230/LIPIcs.STACS.2020.50`).

## Main definitions

- `Papers.lipics_stacs_2020_50.IsApproxEigenvalue`: approximate eigenvalue of a bounded linear
  operator on a complex Hilbert space (Definition 30).
- `Papers.lipics_stacs_2020_50.opLambdaMin` and `Papers.lipics_stacs_2020_50.opLambdaMax`:
  minimum and maximum spectral values of a bounded self-adjoint operator (Corollary 33).

## Main results

- `Papers.lipics_stacs_2020_50.isApproxEigenvalue_of_mem_spectrum`: Theorem 31 (every point
  in the spectrum of a bounded self-adjoint operator is an approximate eigenvalue).
- `Papers.lipics_stacs_2020_50.exists_eigenvector_of_isolated_mem_spectrum`: Theorem 32 (every
  isolated point in the spectrum of a bounded self-adjoint operator is an eigenvalue).
- `Papers.lipics_stacs_2020_50.spectrum_real_nonempty` and
  `Papers.lipics_stacs_2020_50.spectrum_real_isCompact`: nonemptiness and compactness of the real
  spectrum of a bounded self-adjoint operator.
- `Papers.lipics_stacs_2020_50.isApproxEigenvalue_opLambdaMin` and
  `Papers.lipics_stacs_2020_50.isApproxEigenvalue_opLambdaMax`: Corollary 33.
- `Papers.lipics_stacs_2020_50.opLambdaMin_eq_sInf_rayleigh` and
  `Papers.lipics_stacs_2020_50.opLambdaMax_eq_sSup_rayleigh`: Fact 34.
- `Papers.lipics_stacs_2020_50.tendsto_norm_pow_rpow_spectralRadius`: Fact 37 (Gelfand's
  spectral radius formula).
-/

public section

namespace Papers.lipics_stacs_2020_50

open Filter Topology
open scoped ComplexInnerProductSpace

section OperatorTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `lam` is an approximate eigenvalue of `T` if for every `ε > 0` there is a unit vector `x`
with `‖T x - lam • x‖ ≤ ε`. (Definition 30) -/
def IsApproxEigenvalue (T : E →L[ℂ] E) (lam : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x : E, ‖x‖ = 1 ∧ ‖T x - lam • x‖ ≤ ε

/-- Unfolding characterization of `IsApproxEigenvalue`. -/
theorem isApproxEigenvalue_iff {T : E →L[ℂ] E} {lam : ℂ} :
    IsApproxEigenvalue T lam ↔ ∀ ε : ℝ, 0 < ε → ∃ x : E, ‖x‖ = 1 ∧ ‖T x - lam • x‖ ≤ ε :=
  Iff.rfl

/-- Any approximate eigenvalue of a bounded operator belongs to its complex spectrum. -/
theorem mem_spectrum_of_isApproxEigenvalue {T : E →L[ℂ] E} {lam : ℂ}
    (h : IsApproxEigenvalue T lam) : lam ∈ spectrum ℂ T := by
  by_contra hnot
  rw [spectrum.notMem_iff] at hnot
  obtain ⟨u, hu⟩ := hnot
  let invT : E →L[ℂ] E := (u⁻¹ : (E →L[ℂ] E)ˣ)
  have hmul : invT * (algebraMap ℂ (E →L[ℂ] E) lam - T) = 1 := by
    rw [← hu]
    exact Units.inv_mul u
  have hnorm_pos : 0 < ‖invT‖ + 1 := by positivity
  obtain ⟨x, hx1, hxε⟩ := h ((‖invT‖ + 1)⁻¹ / 2) (by positivity)
  have h1 : x = invT ((lam • x) - T x) := by
    have hcomp := congr_arg (fun L : E →L[ℂ] E ↦ L x) hmul
    simpa [Algebra.algebraMap_eq_smul_one] using hcomp.symm
  have hbound : ‖x‖ ≤ ‖invT‖ * ‖T x - lam • x‖ := by
    calc
      ‖x‖ = ‖invT (lam • x - T x)‖ := by rw [← h1]
      _ ≤ ‖invT‖ * ‖lam • x - T x‖ := invT.le_opNorm _
      _ = ‖invT‖ * ‖T x - lam • x‖ := by rw [norm_sub_rev]
  have hcontra : (1 : ℝ) ≤ ‖invT‖ * ((‖invT‖ + 1)⁻¹ / 2) := by
    calc
      (1 : ℝ) = ‖x‖ := hx1.symm
      _ ≤ ‖invT‖ * ‖T x - lam • x‖ := hbound
      _ ≤ ‖invT‖ * ((‖invT‖ + 1)⁻¹ / 2) :=
        mul_le_mul_of_nonneg_left hxε (norm_nonneg _)
  have hlt : ‖invT‖ * ((‖invT‖ + 1)⁻¹ / 2) < 1 := by
    have hle : ‖invT‖ * (‖invT‖ + 1)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hnorm_pos]
      linarith
    linarith [norm_nonneg invT]
  linarith

/-- **Theorem 31**: Every element `lam ∈ spectrum ℂ T` of a bounded self-adjoint operator `T`
on a complex Hilbert space is an approximate eigenvalue of `T`. -/
theorem isApproxEigenvalue_of_mem_spectrum [CompleteSpace E] {T : E →L[ℂ] E}
    (hT : IsSelfAdjoint T) {lam : ℂ} (hlam : lam ∈ spectrum ℂ T) :
    IsApproxEigenvalue T lam := by
  have hre : (lam.re : ℂ) = lam := (hT.mem_spectrum_eq_re hlam).symm
  intro ε hε
  by_contra hnone
  push Not at hnone
  have hbound : ∀ x : E, ε * ‖x‖ ≤ ‖T x - (lam.re : ℂ) • x‖ := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y : E := ((‖x‖ : ℂ)⁻¹) • x
      have hy1 : ‖y‖ = 1 := by
        simp [y, norm_smul, inv_mul_cancel₀ hnx.ne']
      have hgt : ε < ‖T y - lam • y‖ := hnone y hy1
      have hscale : ‖T y - lam • y‖ = ‖x‖⁻¹ * ‖T x - (lam.re : ℂ) • x‖ := by
        have hTy : T y - lam • y = ((‖x‖ : ℂ)⁻¹) • (T x - (lam.re : ℂ) • x) := by
          rw [← hre]
          simp only [y, map_smul, smul_sub, Complex.ofReal_re]
          rw [smul_comm ((lam.re : ℂ))]
        rw [hTy, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnx.le]
      rw [hscale] at hgt
      have hmul := mul_le_mul_of_nonneg_right hgt.le hnx.le
      calc
        ε * ‖x‖ ≤ ‖x‖⁻¹ * ‖T x - (lam.re : ℂ) • x‖ * ‖x‖ := hmul
        _ = ‖T x - (lam.re : ℂ) • x‖ := by
          rw [mul_comm (‖x‖⁻¹), mul_assoc, inv_mul_cancel₀ hnx.ne', mul_one]
  have hnot := hT.notMem_spectrum_of_forall_mul_norm_le hε hbound
  exact hnot (hre.symm ▸ hlam)

/-- **Theorem 32**: Every isolated point `r` in the real spectrum of a bounded self-adjoint
operator `T` on a complex Hilbert space is a genuine eigenvalue of `T`. -/
theorem exists_eigenvector_of_isolated_mem_spectrum [CompleteSpace E] [Nontrivial E]
    {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) {r : ℝ} (hr : r ∈ spectrum ℝ T)
    (hiso : ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ spectrum ℝ T, |s - r| < δ → s = r) :
    ∃ x : E, x ≠ 0 ∧ T x = (r : ℂ) • x := by
  obtain ⟨δ, hδ, hspec⟩ := hiso
  let f : ℝ → ℝ := fun s ↦ max 0 (1 - |s - r| / δ)
  have hf_cont : Continuous f := by fun_prop
  have hfr : f r = 1 := by simp [f]
  have hfoff : ∀ s ∈ spectrum ℝ T, s ≠ r → f s = 0 := by
    intro s hs hne
    have hge : δ ≤ |s - r| := by
      by_contra hlt
      push Not at hlt
      exact hne (hspec s hs hlt)
    have hdiv : 1 ≤ |s - r| / δ := (one_le_div hδ).mpr hge
    simp only [f, max_eq_left_iff]
    linarith
  let P : E →L[ℂ] E := cfc f T
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hmem : (1 : ℝ) ∈ spectrum ℝ P := by
      have hmap := cfc_map_spectrum (R := ℝ) (a := T) (f := f) hT hf_cont.continuousOn
      rw [← hfr]
      change f r ∈ spectrum ℝ (cfc f T)
      rw [hmap]
      exact ⟨r, hr, rfl⟩
    rw [hP0] at hmem
    have hzero : spectrum ℝ (0 : E →L[ℂ] E) = {0} := spectrum.zero_eq
    rw [hzero, Set.mem_singleton_iff] at hmem
    norm_num at hmem
  have hex_v : ∃ v : E, P v ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hP_ne
    ext v
    exact hall v
  obtain ⟨v, hv⟩ := hex_v
  have hprod : (T - algebraMap ℝ (E →L[ℂ] E) r) * P = 0 := by
    have hid : cfc (fun s : ℝ ↦ s) T = T := cfc_id' ℝ T hT
    have hconst : cfc (fun _ : ℝ ↦ r) T = algebraMap ℝ (E →L[ℂ] E) r := cfc_const r T hT
    have hsub : cfc (fun s : ℝ ↦ s - r) T = T - algebraMap ℝ (E →L[ℂ] E) r := by
      rw [cfc_sub (f := fun s : ℝ ↦ s) (g := fun _ : ℝ ↦ r) (a := T)
        (hf := continuousOn_id) (hg := continuousOn_const), hid, hconst]
    have hmul : cfc (fun s : ℝ ↦ (s - r) * f s) T = (T - algebraMap ℝ (E →L[ℂ] E) r) * P := by
      rw [cfc_mul (f := fun s : ℝ ↦ s - r) (g := f) (a := T)
        (hf := (continuous_id.sub continuous_const).continuousOn) (hg := hf_cont.continuousOn),
        hsub]
    rw [← hmul]
    have hzero_on : Set.EqOn (fun s : ℝ ↦ (s - r) * f s) (0 : ℝ → ℝ) (spectrum ℝ T) := by
      intro s hs
      by_cases hsr : s = r
      · simp [hsr]
      · simp [hfoff s hs hsr]
    rw [cfc_congr hzero_on, cfc_zero]
  refine ⟨P v, hv, ?_⟩
  have hzero_app : ((T - algebraMap ℝ (E →L[ℂ] E) r) * P) v = 0 := by simp [hprod]
  have hsub0 : T (P v) - (r : ℂ) • (P v) = 0 := by
    simpa [Algebra.algebraMap_eq_smul_one, Complex.coe_smul] using hzero_app
  exact sub_eq_zero.mp hsub0

/-- Minimum spectral value `λ_min(T) = inf Spec_ℝ(T)` of a bounded self-adjoint operator. -/
noncomputable def opLambdaMin (T : E →L[ℂ] E) : ℝ :=
  sInf (spectrum ℝ T)

/-- Maximum spectral value `λ_max(T) = sup Spec_ℝ(T)` of a bounded self-adjoint operator. -/
noncomputable def opLambdaMax (T : E →L[ℂ] E) : ℝ :=
  sSup (spectrum ℝ T)

theorem spectrum_real_nonempty [CompleteSpace E] [Nontrivial E] {T : E →L[ℂ] E}
    (hT : IsSelfAdjoint T) : (spectrum ℝ T).Nonempty :=
  ContinuousFunctionalCalculus.spectrum_nonempty T hT

theorem spectrum_real_isCompact [CompleteSpace E] {T : E →L[ℂ] E} :
    IsCompact (spectrum ℝ T) :=
  ContinuousFunctionalCalculus.isCompact_spectrum T

theorem opLambdaMin_mem_spectrum [CompleteSpace E] [Nontrivial E] {T : E →L[ℂ] E}
    (hT : IsSelfAdjoint T) : opLambdaMin T ∈ spectrum ℝ T :=
  spectrum_real_isCompact.sInf_mem (spectrum_real_nonempty hT)

theorem opLambdaMax_mem_spectrum [CompleteSpace E] [Nontrivial E] {T : E →L[ℂ] E}
    (hT : IsSelfAdjoint T) : opLambdaMax T ∈ spectrum ℝ T :=
  spectrum_real_isCompact.sSup_mem (spectrum_real_nonempty hT)

/-- **Corollary 33 (min)**: `λ_min(T)` is an approximate eigenvalue of `T`. -/
theorem isApproxEigenvalue_opLambdaMin [CompleteSpace E] [Nontrivial E] {T : E →L[ℂ] E}
    (hT : IsSelfAdjoint T) : IsApproxEigenvalue T (opLambdaMin T : ℂ) :=
  isApproxEigenvalue_of_mem_spectrum hT
    (hT.coe_mem_spectrum_complex.mpr (opLambdaMin_mem_spectrum hT))

/-- **Corollary 33 (max)**: `λ_max(T)` is an approximate eigenvalue of `T`. -/
theorem isApproxEigenvalue_opLambdaMax [CompleteSpace E] [Nontrivial E] {T : E →L[ℂ] E}
    (hT : IsSelfAdjoint T) : IsApproxEigenvalue T (opLambdaMax T : ℂ) :=
  isApproxEigenvalue_of_mem_spectrum hT
    (hT.coe_mem_spectrum_complex.mpr (opLambdaMax_mem_spectrum hT))

private theorem inner_self_real_smul_re (r : ℝ) (x : E) :
    (⟪x, r • x⟫).re = r * ‖x‖ ^ 2 := by
  rw [← Complex.coe_smul, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  exact congrArg (r * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) x)

/-- For a self-adjoint operator `T` and any `x`, `(⟪x, T x⟫).re ≤ λ_max(T) · ‖x‖²`. -/
theorem re_inner_le_opLambdaMax_mul_norm_sq [CompleteSpace E] {T : E →L[ℂ] E}
    (hT : IsSelfAdjoint T) (x : E) :
    (⟪x, T x⟫).re ≤ opLambdaMax T * ‖x‖ ^ 2 := by
  let g : ℝ → ℝ := fun s ↦ Real.sqrt (max 0 (opLambdaMax T - s))
  have hg_cont : Continuous g := by fun_prop
  let S : E →L[ℂ] E := cfc g T
  have hS_sa : IsSelfAdjoint S := cfc_predicate g T
  have hS_sq : S * S = algebraMap ℝ (E →L[ℂ] E) (opLambdaMax T) - T := by
    have hmul : S * S = cfc (fun s : ℝ ↦ g s * g s) T :=
      (cfc_mul (f := g) (g := g) (a := T) (hf := hg_cont.continuousOn)
        (hg := hg_cont.continuousOn)).symm
    rw [hmul]
    have heq : Set.EqOn (fun s : ℝ ↦ g s * g s) (fun s : ℝ ↦ opLambdaMax T - s) (spectrum ℝ T) := by
      intro s hs
      have hle : s ≤ opLambdaMax T :=
        le_csSup spectrum_real_isCompact.bddAbove hs
      have hnn : 0 ≤ opLambdaMax T - s := sub_nonneg.mpr hle
      simp only [g, max_eq_right hnn, Real.mul_self_sqrt hnn]
    rw [cfc_congr heq, cfc_sub (f := fun _ : ℝ ↦ opLambdaMax T) (g := fun s : ℝ ↦ s)
      (hf := continuousOn_const) (hg := continuousOn_id), cfc_const _ T hT, cfc_id' ℝ T hT]
  have hnn : 0 ≤ (⟪x, (algebraMap ℝ (E →L[ℂ] E) (opLambdaMax T) - T) x⟫).re := by
    rw [← hS_sq]
    have hadj : ⟪x, (S * S) x⟫ = ⟪S x, S x⟫ := by
      calc
        ⟪x, (S * S) x⟫ = ⟪x, S (S x)⟫ := rfl
        _ = ⟪x, S.adjoint (S x)⟫ := by rw [hS_sa.adjoint_eq]
        _ = ⟪S x, S x⟫ := ContinuousLinearMap.adjoint_inner_right S x (S x)
    rw [hadj]
    have hsq : (⟪S x, S x⟫).re = ‖S x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (S x)
    rw [hsq]
    exact sq_nonneg _
  have hexp : (⟪x, (algebraMap ℝ (E →L[ℂ] E) (opLambdaMax T) - T) x⟫).re =
      opLambdaMax T * ‖x‖ ^ 2 - (⟪x, T x⟫).re := by
    simp only [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
      inner_sub_right, Complex.sub_re, inner_self_real_smul_re]
  linarith

/-- For a self-adjoint operator `T` and any `x`, `λ_min(T) · ‖x‖² ≤ (⟪x, T x⟫).re`. -/
theorem opLambdaMin_mul_norm_sq_le_re_inner [CompleteSpace E] {T : E →L[ℂ] E}
    (hT : IsSelfAdjoint T) (x : E) :
    opLambdaMin T * ‖x‖ ^ 2 ≤ (⟪x, T x⟫).re := by
  let g : ℝ → ℝ := fun s ↦ Real.sqrt (max 0 (s - opLambdaMin T))
  have hg_cont : Continuous g := by fun_prop
  let S : E →L[ℂ] E := cfc g T
  have hS_sa : IsSelfAdjoint S := cfc_predicate g T
  have hS_sq : S * S = T - algebraMap ℝ (E →L[ℂ] E) (opLambdaMin T) := by
    have hmul : S * S = cfc (fun s : ℝ ↦ g s * g s) T :=
      (cfc_mul (f := g) (g := g) (a := T) (hf := hg_cont.continuousOn)
        (hg := hg_cont.continuousOn)).symm
    rw [hmul]
    have heq : Set.EqOn (fun s : ℝ ↦ g s * g s) (fun s : ℝ ↦ s - opLambdaMin T) (spectrum ℝ T) := by
      intro s hs
      have hle : opLambdaMin T ≤ s :=
        csInf_le spectrum_real_isCompact.bddBelow hs
      have hnn : 0 ≤ s - opLambdaMin T := sub_nonneg.mpr hle
      simp only [g, max_eq_right hnn, Real.mul_self_sqrt hnn]
    rw [cfc_congr heq, cfc_sub (f := fun s : ℝ ↦ s) (g := fun _ : ℝ ↦ opLambdaMin T)
      (hf := continuousOn_id) (hg := continuousOn_const), cfc_id' ℝ T hT, cfc_const _ T hT]
  have hnn : 0 ≤ (⟪x, (T - algebraMap ℝ (E →L[ℂ] E) (opLambdaMin T)) x⟫).re := by
    rw [← hS_sq]
    have hadj : ⟪x, (S * S) x⟫ = ⟪S x, S x⟫ := by
      calc
        ⟪x, (S * S) x⟫ = ⟪x, S (S x)⟫ := rfl
        _ = ⟪x, S.adjoint (S x)⟫ := by rw [hS_sa.adjoint_eq]
        _ = ⟪S x, S x⟫ := ContinuousLinearMap.adjoint_inner_right S x (S x)
    rw [hadj]
    have hsq : (⟪S x, S x⟫).re = ‖S x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (S x)
    rw [hsq]
    exact sq_nonneg _
  have hexp : (⟪x, (T - algebraMap ℝ (E →L[ℂ] E) (opLambdaMin T)) x⟫).re =
      (⟪x, T x⟫).re - opLambdaMin T * ‖x‖ ^ 2 := by
    simp only [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
      inner_sub_right, Complex.sub_re, inner_self_real_smul_re]
  linarith

/-- **Fact 34 (max)**: `λ_max(T) = sup_{‖x‖ = 1} Re ⟪x, T x⟫`. -/
theorem opLambdaMax_eq_sSup_rayleigh [CompleteSpace E] [Nontrivial E] {T : E →L[ℂ] E}
    (hT : IsSelfAdjoint T) :
    opLambdaMax T = sSup {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ r = (⟪x, T x⟫).re} := by
  let S : Set ℝ := {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ r = (⟪x, T x⟫).re}
  have hne : S.Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : E := ((‖v‖ : ℂ)⁻¹) • v
    refine ⟨(⟪u, T u⟫).re, u, ?_, rfl⟩
    simp [u, norm_smul, inv_mul_cancel₀ hnv.ne']
  have hbdd : BddAbove S := by
    refine ⟨opLambdaMax T, ?_⟩
    rintro _ ⟨x, hx1, rfl⟩
    simpa [hx1] using re_inner_le_opLambdaMax_mul_norm_sq hT x
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨x, hx1, hxε⟩ := isApproxEigenvalue_opLambdaMax hT ε hε
    have hdiff : |(⟪x, T x⟫).re - opLambdaMax T| ≤ ε := by
      have hinner : ⟪x, T x - (opLambdaMax T : ℂ) • x⟫ = ⟪x, T x⟫ - (opLambdaMax T : ℂ) := by
        rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hx1]
        simp
      have hre_le : |(⟪x, T x⟫).re - opLambdaMax T| ≤ ‖⟪x, T x - (opLambdaMax T : ℂ) • x⟫‖ := by
        rw [hinner]
        have := Complex.abs_re_le_norm (⟪x, T x⟫ - (opLambdaMax T : ℂ))
        simpa using this
      calc
        |(⟪x, T x⟫).re - opLambdaMax T| ≤ ‖⟪x, T x - (opLambdaMax T : ℂ) • x⟫‖ := hre_le
        _ ≤ ‖x‖ * ‖T x - (opLambdaMax T : ℂ) • x‖ := norm_inner_le_norm _ _
        _ = ‖T x - (opLambdaMax T : ℂ) • x‖ := by rw [hx1, one_mul]
        _ ≤ ε := hxε
    have hle : (⟪x, T x⟫).re ≤ sSup S := le_csSup hbdd ⟨x, hx1, rfl⟩
    linarith [(abs_le.mp hdiff).1]
  · refine csSup_le hne ?_
    rintro _ ⟨x, hx1, rfl⟩
    simpa [hx1] using re_inner_le_opLambdaMax_mul_norm_sq hT x

/-- **Fact 34 (min)**: `λ_min(T) = inf_{‖x‖ = 1} Re ⟪x, T x⟫`. -/
theorem opLambdaMin_eq_sInf_rayleigh [CompleteSpace E] [Nontrivial E] {T : E →L[ℂ] E}
    (hT : IsSelfAdjoint T) :
    opLambdaMin T = sInf {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ r = (⟪x, T x⟫).re} := by
  let S : Set ℝ := {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ r = (⟪x, T x⟫).re}
  have hne : S.Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : E := ((‖v‖ : ℂ)⁻¹) • v
    refine ⟨(⟪u, T u⟫).re, u, ?_, rfl⟩
    simp [u, norm_smul, inv_mul_cancel₀ hnv.ne']
  have hbdd : BddBelow S := by
    refine ⟨opLambdaMin T, ?_⟩
    rintro _ ⟨x, hx1, rfl⟩
    simpa [hx1] using opLambdaMin_mul_norm_sq_le_re_inner hT x
  apply le_antisymm
  · refine le_csInf hne ?_
    rintro _ ⟨x, hx1, rfl⟩
    simpa [hx1] using opLambdaMin_mul_norm_sq_le_re_inner hT x
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨x, hx1, hxε⟩ := isApproxEigenvalue_opLambdaMin hT ε hε
    have hdiff : |(⟪x, T x⟫).re - opLambdaMin T| ≤ ε := by
      have hinner : ⟪x, T x - (opLambdaMin T : ℂ) • x⟫ = ⟪x, T x⟫ - (opLambdaMin T : ℂ) := by
        rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hx1]
        simp
      have hre_le : |(⟪x, T x⟫).re - opLambdaMin T| ≤ ‖⟪x, T x - (opLambdaMin T : ℂ) • x⟫‖ := by
        rw [hinner]
        have := Complex.abs_re_le_norm (⟪x, T x⟫ - (opLambdaMin T : ℂ))
        simpa using this
      calc
        |(⟪x, T x⟫).re - opLambdaMin T| ≤ ‖⟪x, T x - (opLambdaMin T : ℂ) • x⟫‖ := hre_le
        _ ≤ ‖x‖ * ‖T x - (opLambdaMin T : ℂ) • x‖ := norm_inner_le_norm _ _
        _ = ‖T x - (opLambdaMin T : ℂ) • x‖ := by rw [hx1, one_mul]
        _ ≤ ε := hxε
    have hge : sInf S ≤ (⟪x, T x⟫).re := csInf_le hbdd ⟨x, hx1, rfl⟩
    linarith [(abs_le.mp hdiff).2]

/-- **Fact 37 (Gelfand's spectral radius formula)**: `lim_{k → ∞} ‖T^k‖^{1/k} = ρ(T)`. -/
theorem tendsto_norm_pow_rpow_spectralRadius [CompleteSpace E] (T : E →L[ℂ] E) :
    Tendsto (fun k : ℕ ↦ ENNReal.ofReal (‖T ^ k‖ ^ (1 / (k : ℝ)))) atTop
      (𝓝 (spectralRadius ℂ T)) :=
  spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T

end OperatorTheory

end Papers.lipics_stacs_2020_50
