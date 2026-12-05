module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahil Gehlawat, Kaushal Verma, "On
   Grauert’s examples of complete Kähler metrics", arXiv:2007.09491,
   https://arxiv.org/abs/2007.09491, DOI: https://doi.org/10.1090/proc/15795. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.BoundedSymmetricDomain.KahlerSubmanifold
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2007_09491.Curvature
public import Papers.arxiv_2007_09491.CurvatureProfiles
public import Papers.arxiv_2007_09491.GrauertFunctions
public import Papers.arxiv_2007_09491.Metrics
public import TauCeti.Analysis.Complex.LeviForm

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Wirtinger.Basic

/-!
# Proof of Theorem 1.1: Holomorphic Sectional Curvature of the Grauert Metric on `(ℂⁿ)*`

This module formalizes Section 2 of Gehlawat–Verma (arXiv:2007.09491v2), establishing:
1. The general radial-pullback Gaussian curvature formula at points where the tangent vector is
   orthogonal to the radial direction, unifying the leaf curvature formulas of Sections 2 and 3.
2. Equations (2.1)–(2.6): the Gaussian curvature `κ(z) = -2 (A(z) + B(z)) / D(z)` of the Grauert
   metric restricted to the leaf of an arbitrary holomorphic vector field `X` along its radial
   orthogonality locus `S = {z ∈ (ℂⁿ)* : ⟨z, X(z)⟩ = 0}`.
3. Behaviour near infinity (Section 2.1): existence of a critical radius `R > 0` (independent of
   `n` and `X`) beyond which `K^-_g(z) < 0` for all `|z| ≥ R` when `n ≥ 2`.
4. Behaviour near the origin (Section 2.2): analysis of the linear saddle-node vector field
   `X_α(z) = (z₁, …, z_{n-1}, α zₙ)` (`α < 0`), equation (2.7) reducing `κ(z)` on `S` to the
   `α`-independent profile `grauertCurvProfile (‖z‖²)`, positivity of `K^+_g` near `0`, and
   `K^+_g(z) → +∞` as `z → 0`.
5. **Theorem 1.1** (`theorem1_1_grauertMetric`).

All results are proved under standard Lean axioms.
-/

open Filter Function Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2007_09491

@[expose] public section

/-! ### General Radial-Pullback Curvature Calculus on the Orthogonality Locus -/

section RadialPullbackCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Squared norm `|V ∧ W|² = ‖V‖² ‖W‖² - |⟨V, W⟩|²` of the exterior product of `V, W ∈ E`. -/
noncomputable def wedgeNormSq (V W : E) : ℝ :=
  ‖V‖ ^ 2 * ‖W‖ ^ 2 - ‖inner ℂ V W‖ ^ 2

/-- Definitional expansion of `wedgeNormSq`. -/
theorem wedgeNormSq_def (V W : E) :
    wedgeNormSq V W = ‖V‖ ^ 2 * ‖W‖ ^ 2 - ‖inner ℂ V W‖ ^ 2 :=
  rfl

/-- Nonnegativity `0 ≤ |V ∧ W|²` by Cauchy–Schwarz. -/
theorem wedgeNormSq_nonneg (V W : E) : 0 ≤ wedgeNormSq V W := by
  rw [wedgeNormSq_def, sub_nonneg]
  have h := norm_inner_le_norm (𝕜 := ℂ) V W
  have hsq := mul_self_le_mul_self (norm_nonneg _) h
  nlinarith

/-- Symmetry `|V ∧ W|² = |W ∧ V|²`. -/
theorem wedgeNormSq_comm (V W : E) : wedgeNormSq V W = wedgeNormSq W V := by
  rw [wedgeNormSq_def, wedgeNormSq_def, mul_comm (‖V‖ ^ 2), norm_inner_symm]

private lemma fderiv_norm_sq_apply_hilbert (z u : E) :
    fderiv ℝ (fun w : E ↦ ‖w‖ ^ 2) z u = 2 * (inner ℂ z u).re := by
  have h1 : fderiv ℝ (fun w : E ↦ inner ℂ w w) z u = inner ℂ z u + inner ℂ u z := by
    simpa using fderiv_inner_apply ℂ (differentiableAt_id (x := z)) differentiableAt_id u
  have hfn : (fun w : E ↦ ‖w‖ ^ 2) = fun w ↦ (inner ℂ w w).re := funext fun w ↦ by
    rw [inner_self_eq_norm_sq_to_K, sq, sq, Complex.mul_re]
    simp
  have hdiff : DifferentiableAt ℝ (fun w : E ↦ inner ℂ w w) z :=
    differentiableAt_id.inner ℂ differentiableAt_id
  have hcomp := Complex.reCLM.hasFDerivAt.comp z hdiff.hasFDerivAt
  have hfd : fderiv ℝ (fun w : E ↦ ‖w‖ ^ 2) z u =
      (fderiv ℝ (fun w : E ↦ inner ℂ w w) z u).re := by
    rw [hfn]
    exact congr($(hcomp.fderiv) u)
  rw [hfd, h1, Complex.add_re, ← inner_conj_symm z u, Complex.conj_re]
  ring

private lemma fderiv_ofReal_comp_apply_local {h : ℂ → ℝ} {T : ℂ} (hh : DifferentiableAt ℝ h T)
    (v : ℂ) : fderiv ℝ (fun w ↦ (h w : ℂ)) T v = (fderiv ℝ h T v : ℂ) := by
  have hc := Complex.ofRealCLM.hasFDerivAt.comp T hh.hasFDerivAt
  exact congr($(hc.fderiv) v)

private lemma norm_sq_wirtingerDeriv_ofReal_one {h : ℂ → ℝ} {T : ℂ}
    (hh : DifferentiableAt ℝ h T) :
    ‖TauCeti.wirtingerDeriv (fun w ↦ (h w : ℂ)) T 1‖ ^ 2 =
      ((fderiv ℝ h T 1) ^ 2 + (fderiv ℝ h T Complex.I) ^ 2) / 4 := by
  have hw : TauCeti.wirtingerDeriv (fun w ↦ (h w : ℂ)) T 1 =
      (2 : ℂ)⁻¹ * ((fderiv ℝ h T 1 : ℂ) - Complex.I * (fderiv ℝ h T Complex.I : ℂ)) := by
    rw [TauCeti.wirtingerDeriv_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one,
      fderiv_ofReal_comp_apply_local hh 1, fderiv_ofReal_comp_apply_local hh Complex.I]
  rw [hw, norm_mul, mul_pow, norm_inv, Complex.norm_ofNat, ← Complex.normSq_eq_norm_sq]
  have hns : Complex.normSq ((fderiv ℝ h T 1 : ℂ) - Complex.I * (fderiv ℝ h T Complex.I : ℂ)) =
      (fderiv ℝ h T 1) ^ 2 + (fderiv ℝ h T Complex.I) ^ 2 := by
    rw [Complex.normSq_apply]
    simp [sq]
  rw [hns]
  ring

private lemma re_extendRCLike_conj_mul_one (L : StrongDual ℝ ℂ) :
    ((4 : ℂ)⁻¹ * (conj (StrongDual.extendRCLike (𝕜 := ℂ) L 1) *
      StrongDual.extendRCLike (𝕜 := ℂ) L 1)).re =
      ((L 1) ^ 2 + (L Complex.I) ^ 2) / 4 := by
  simp [StrongDual.extendRCLike_apply]
  ring

private lemma sq_fun_fderiv_and_leviForm_of_eq_zero {g : ℂ → ℝ} (hg : ContDiffAt ℝ 2 g 0)
    (hg0 : g 0 = 0) :
    fderiv ℝ (fun T : ℂ ↦ (g T) ^ 2) 0 = 0 ∧
      (TauCeti.leviForm (fun T : ℂ ↦ (g T) ^ 2) 0 1 1).re =
        ((fderiv ℝ g 0 1) ^ 2 + (fderiv ℝ g 0 Complex.I) ^ 2) / 2 := by
  let φ : ℝ → ℝ := fun x ↦ x ^ 2
  have hφ : ContDiff ℝ ⊤ φ := contDiff_id.pow 2
  have hdφ : HasDerivAt φ 0 (g 0) := by
    rw [hg0]
    simpa [φ] using hasDerivAt_pow 2 (0 : ℝ)
  have hd2φ : iteratedDeriv 2 φ (g 0) = 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv φ = fun x : ℝ ↦ 2 * x := funext fun x ↦ by
      simp [φ]
    rw [hev]
    have hd : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 (g 0) := by
      simpa using (hasDerivAt_id (g 0)).const_mul (2 : ℝ)
    exact hd.deriv
  constructor
  · have hc := hdφ.hasFDerivAt.comp (0 : ℂ) (hg.differentiableAt (by norm_num)).hasFDerivAt
    change fderiv ℝ (φ ∘ g) 0 = 0
    rw [hc.fderiv]
    ext v
    simp
  · have hlev := TauCeti.leviForm_scalar_comp_apply (φ := φ) (f := g)
      (hφ.contDiffAt.of_le le_top) hg 1 1
    change (TauCeti.leviForm (φ ∘ g) 0 1 1).re = _
    rw [hlev, hdφ.deriv, hd2φ, Complex.ofReal_zero, zero_mul, zero_add, Complex.re_ofReal_mul,
      re_extendRCLike_conj_mul_one]
    ring

private lemma norm_sq_complex_fderiv_and_leviForm_of_eq_zero {ψ : ℂ → ℂ}
    (hψ : ContDiffAt ℝ 2 ψ 0) (hψ0 : ψ 0 = 0) :
    fderiv ℝ (fun T : ℂ ↦ ‖ψ T‖ ^ 2) 0 = 0 ∧
      (TauCeti.leviForm (fun T : ℂ ↦ ‖ψ T‖ ^ 2) 0 1 1).re =
        (‖fderiv ℝ ψ 0 1‖ ^ 2 + ‖fderiv ℝ ψ 0 Complex.I‖ ^ 2) / 2 := by
  let g₁ : ℂ → ℝ := fun T ↦ (ψ T).re
  let g₂ : ℂ → ℝ := fun T ↦ (ψ T).im
  have hg₁ : ContDiffAt ℝ 2 g₁ 0 := Complex.reCLM.contDiff.contDiffAt.comp 0 hψ
  have hg₂ : ContDiffAt ℝ 2 g₂ 0 := Complex.imCLM.contDiff.contDiffAt.comp 0 hψ
  have hg₁0 : g₁ 0 = 0 := by simp [g₁, hψ0]
  have hg₂0 : g₂ 0 = 0 := by simp [g₂, hψ0]
  obtain ⟨hfd₁, hlev₁⟩ := sq_fun_fderiv_and_leviForm_of_eq_zero hg₁ hg₁0
  obtain ⟨hfd₂, hlev₂⟩ := sq_fun_fderiv_and_leviForm_of_eq_zero hg₂ hg₂0
  have hfn : (fun T : ℂ ↦ ‖ψ T‖ ^ 2) =
      (fun T : ℂ ↦ (g₁ T) ^ 2) + fun T : ℂ ↦ (g₂ T) ^ 2 := funext fun T ↦ by
    rw [Pi.add_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [g₁, g₂, sq]
  have hsq₁_c2 : ContDiffAt ℝ 2 (fun T : ℂ ↦ (g₁ T) ^ 2) 0 := hg₁.pow 2
  have hsq₂_c2 : ContDiffAt ℝ 2 (fun T : ℂ ↦ (g₂ T) ^ 2) 0 := hg₂.pow 2
  have hfd_re (v : ℂ) : fderiv ℝ g₁ 0 v = (fderiv ℝ ψ 0 v).re := by
    have hc := Complex.reCLM.hasFDerivAt.comp (0 : ℂ)
      (hψ.differentiableAt (by norm_num)).hasFDerivAt
    exact congr($(hc.fderiv) v)
  have hfd_im (v : ℂ) : fderiv ℝ g₂ 0 v = (fderiv ℝ ψ 0 v).im := by
    have hc := Complex.imCLM.hasFDerivAt.comp (0 : ℂ)
      (hψ.differentiableAt (by norm_num)).hasFDerivAt
    exact congr($(hc.fderiv) v)
  have hnorm_fd (v : ℂ) : (fderiv ℝ g₁ 0 v) ^ 2 + (fderiv ℝ g₂ 0 v) ^ 2 =
      ‖fderiv ℝ ψ 0 v‖ ^ 2 := by
    rw [hfd_re v, hfd_im v, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  constructor
  · rw [hfn, fderiv_add (hsq₁_c2.differentiableAt (by norm_num))
      (hsq₂_c2.differentiableAt (by norm_num)), hfd₁, hfd₂, add_zero]
  · rw [hfn, TauCeti.leviForm_add hsq₁_c2 hsq₂_c2, LinearMap.add_apply, LinearMap.add_apply,
      Complex.add_re, hlev₁, hlev₂, ← add_div, add_add_add_comm, hnorm_fd 1, hnorm_fd Complex.I]

section FiniteDimensional

variable [FiniteDimensional ℂ E]

/-- Second-order Wirtinger invariants of a radial-type pullback density
`h(T) = c₁(‖Z(T)‖²) ‖Z'(T)‖² + c₂(‖Z(T)‖²) ‖⟨Z(T), Z'(T)⟩‖²` at `T = 0` when `⟨Z(0), Z'(0)⟩ = 0`
and `c₁'(‖Z(0)‖²) = c₂(‖Z(0)‖²)`. -/
theorem radialPullback_wirtinger_invariants {c₁ c₂ : ℝ → ℝ} {z W Y : E} {Z : ℂ → E}
    {U₁ : Set ℂ} {h : ℂ → ℝ} (hU₁_open : IsOpen U₁) (h0U₁ : (0 : ℂ) ∈ U₁)
    (hZ_diff : DifferentiableOn ℂ Z U₁) (hZ0 : Z 0 = z) (hdZ0 : deriv Z 0 = W)
    (hddZ0 : deriv (deriv Z) 0 = Y) (horth : inner ℂ z W = 0)
    (hc₁ : ContDiffAt ℝ 2 c₁ (‖z‖ ^ 2)) (hc₂ : ContDiffAt ℝ 2 c₂ (‖z‖ ^ 2))
    (hc₁_deriv : deriv c₁ (‖z‖ ^ 2) = c₂ (‖z‖ ^ 2))
    (hh : h =ᶠ[𝓝 (0 : ℂ)] fun T ↦
      c₁ (‖Z T‖ ^ 2) * ‖deriv Z T‖ ^ 2 + c₂ (‖Z T‖ ^ 2) * ‖inner ℂ (Z T) (deriv Z T)‖ ^ 2) :
    h 0 = c₁ (‖z‖ ^ 2) * ‖W‖ ^ 2 ∧
      ‖TauCeti.wirtingerDeriv (fun w ↦ (h w : ℂ)) 0 1‖ ^ 2 =
        (c₁ (‖z‖ ^ 2)) ^ 2 * ‖inner ℂ W Y‖ ^ 2 ∧
      (TauCeti.leviForm h 0 1 1).re =
        c₂ (‖z‖ ^ 2) * (2 * ‖W‖ ^ 4 + ‖inner ℂ z Y‖ ^ 2) + c₁ (‖z‖ ^ 2) * ‖Y‖ ^ 2 := by
  have hZ_cinf : ContDiffOn ℂ ⊤ Z U₁ := hZ_diff.contDiffOn_of_finiteDimensional hU₁_open
  have hdZ_eq : deriv Z = fun T ↦ fderiv ℂ Z T 1 := rfl
  have hdZ_cinf : ContDiffOn ℂ ⊤ (deriv Z) U₁ := by
    rw [hdZ_eq]
    exact (hZ_cinf.fderiv_of_isOpen hU₁_open le_top).clm_apply contDiffOn_const
  have hZ_c2 : ContDiffAt ℂ 2 Z 0 :=
    (hZ_cinf.contDiffAt (hU₁_open.mem_nhds h0U₁)).of_le le_top
  have hdZ_c2 : ContDiffAt ℂ 2 (deriv Z) 0 :=
    (hdZ_cinf.contDiffAt (hU₁_open.mem_nhds h0U₁)).of_le le_top
  have hZ_dℂ : DifferentiableAt ℂ Z 0 := hZ_c2.differentiableAt (by norm_num)
  have hdZ_dℂ : DifferentiableAt ℂ (deriv Z) 0 := hdZ_c2.differentiableAt (by norm_num)
  have hfZ_apply (v : ℂ) : fderiv ℂ Z 0 v = v • W := by
    rw [← hdZ0, show deriv Z 0 = fderiv ℂ Z 0 1 from rfl, ← map_smul, smul_eq_mul, mul_one]
  have hfdZ_apply (v : ℂ) : fderiv ℂ (deriv Z) 0 v = v • Y := by
    rw [← hddZ0, show deriv (deriv Z) 0 = fderiv ℂ (deriv Z) 0 1 from rfl, ← map_smul,
      smul_eq_mul, mul_one]
  have hfZ_real (v : ℂ) : fderiv ℝ Z 0 v = v • W := by
    rw [hZ_dℂ.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars', hfZ_apply]
  have hfdZ_real (v : ℂ) : fderiv ℝ (deriv Z) 0 v = v • Y := by
    rw [hdZ_dℂ.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars', hfdZ_apply]
  let ρ : ℂ → ℝ := fun T ↦ ‖Z T‖ ^ 2
  have hρ0 : ρ 0 = ‖z‖ ^ 2 := by simp [ρ, hZ0]
  have hnsq_c2 (x : E) : ContDiffAt ℝ 2 (fun w : E ↦ ‖w‖ ^ 2) x :=
    (contDiff_norm_sq ℂ (n := 2)).contDiffAt
  have hρ_c2 : ContDiffAt ℝ 2 ρ 0 := (hnsq_c2 (Z 0)).comp 0 (hZ_c2.restrict_scalars ℝ)
  have hρ_fd : fderiv ℝ ρ 0 = 0 := by
    ext v
    have hc := (((hnsq_c2 (Z 0)).differentiableAt (by norm_num)).hasFDerivAt.comp (0 : ℂ)
      (hZ_dℂ.restrictScalars ℝ).hasFDerivAt).fderiv
    have hv := congr($hc v)
    change fderiv ℝ ρ 0 v = _ at hv
    rw [hv, ContinuousLinearMap.comp_apply, hZ0, hfZ_real v, fderiv_norm_sq_apply_hilbert,
      inner_smul_right, horth, mul_zero, Complex.zero_re, mul_zero, zero_apply]
  have hρ_lev : TauCeti.leviForm ρ 0 1 1 = ((‖W‖ ^ 2 : ℝ) : ℂ) := by
    change TauCeti.leviForm ((fun w : E ↦ ‖w‖ ^ 2) ∘ Z) 0 1 1 = _
    rw [TauCeti.leviForm_comp_apply (hnsq_c2 (Z 0)) hZ_c2 1 1,
      Complex.leviForm_norm_sq, innerₛₗ_apply_apply, hfZ_apply 1, one_smul,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  have hc₁_ρ : ContDiffAt ℝ 2 c₁ (ρ 0) := by rwa [hρ0]
  have hc₂_ρ : ContDiffAt ℝ 2 c₂ (ρ 0) := by rwa [hρ0]
  let a₁ : ℂ → ℝ := c₁ ∘ ρ
  let a₂ : ℂ → ℝ := c₂ ∘ ρ
  have ha₁_c2 : ContDiffAt ℝ 2 a₁ 0 := hc₁_ρ.comp 0 hρ_c2
  have ha₂_c2 : ContDiffAt ℝ 2 a₂ 0 := hc₂_ρ.comp 0 hρ_c2
  have ha₁_fd : fderiv ℝ a₁ 0 = 0 := by
    have hc := ((hc₁_ρ.differentiableAt (by norm_num)).hasFDerivAt.comp (0 : ℂ)
      (hρ_c2.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    change fderiv ℝ a₁ 0 = _ at hc
    rw [hc, hρ_fd, ContinuousLinearMap.comp_zero]
  have ha₁_lev : (TauCeti.leviForm a₁ 0 1 1).re = c₂ (‖z‖ ^ 2) * ‖W‖ ^ 2 := by
    have hlev := TauCeti.leviForm_scalar_comp_apply (φ := c₁) (f := ρ) hc₁_ρ hρ_c2 1 1
    change (TauCeti.leviForm (c₁ ∘ ρ) 0 1 1).re = _
    rw [hlev, hρ0, hc₁_deriv, hρ_lev, hρ_fd]
    simp [StrongDual.extendRCLike_apply, sq]
  let q₁ : ℂ → ℝ := fun T ↦ ‖deriv Z T‖ ^ 2
  have hq₁_c2 : ContDiffAt ℝ 2 q₁ 0 :=
    (hnsq_c2 (deriv Z 0)).comp 0 (hdZ_c2.restrict_scalars ℝ)
  have hq₁_fd (v : ℂ) : fderiv ℝ q₁ 0 v = 2 * (v * inner ℂ W Y).re := by
    have hc := (((hnsq_c2 (deriv Z 0)).differentiableAt (by norm_num)).hasFDerivAt.comp (0 : ℂ)
      (hdZ_dℂ.restrictScalars ℝ).hasFDerivAt).fderiv
    have hv := congr($hc v)
    change fderiv ℝ q₁ 0 v = _ at hv
    rw [hv, ContinuousLinearMap.comp_apply, hdZ0, hfdZ_real v, fderiv_norm_sq_apply_hilbert,
      inner_smul_right]
  have hq₁_lev : (TauCeti.leviForm q₁ 0 1 1).re = ‖Y‖ ^ 2 := by
    change (TauCeti.leviForm ((fun w : E ↦ ‖w‖ ^ 2) ∘ deriv Z) 0 1 1).re = _
    rw [TauCeti.leviForm_comp_apply (hnsq_c2 (deriv Z 0)) hdZ_c2 1 1,
      Complex.leviForm_norm_sq, innerₛₗ_apply_apply, hfdZ_apply 1, one_smul,
      inner_self_eq_norm_sq_to_K]
    simp [sq]
  let ψ : ℂ → ℂ := fun T ↦ inner ℂ (Z T) (deriv Z T)
  have hψ_c2 : ContDiffAt ℝ 2 ψ 0 :=
    (hZ_c2.restrict_scalars ℝ).inner ℂ (hdZ_c2.restrict_scalars ℝ)
  have hψ0 : ψ 0 = 0 := by simp [ψ, hZ0, hdZ0, horth]
  have hψ_fd (v : ℂ) : fderiv ℝ ψ 0 v = conj v * ((‖W‖ ^ 2 : ℝ) : ℂ) + v * inner ℂ z Y := by
    have hfd := fderiv_inner_apply ℂ (hZ_dℂ.restrictScalars ℝ) (hdZ_dℂ.restrictScalars ℝ) v
    change fderiv ℝ ψ 0 v = _ at hfd
    rw [hfd, hZ0, hdZ0, hfZ_real v, hfdZ_real v, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal]
    push_cast
    ring
  let q₂ : ℂ → ℝ := fun T ↦ ‖ψ T‖ ^ 2
  have hq₂_c2 : ContDiffAt ℝ 2 q₂ 0 :=
    (contDiff_norm_sq ℝ (n := 2)).contDiffAt.comp 0 hψ_c2
  have hq₂0 : q₂ 0 = 0 := by simp [q₂, hψ0]
  obtain ⟨hq₂_fd, hq₂_lev_raw⟩ := norm_sq_complex_fderiv_and_leviForm_of_eq_zero hψ_c2 hψ0
  have hq₂_lev : (TauCeti.leviForm q₂ 0 1 1).re = ‖W‖ ^ 4 + ‖inner ℂ z Y‖ ^ 2 := by
    change (TauCeti.leviForm (fun T : ℂ ↦ ‖ψ T‖ ^ 2) 0 1 1).re = _
    rw [hq₂_lev_raw, hψ_fd 1, hψ_fd Complex.I]
    simp only [map_one, one_mul, Complex.conj_I, neg_mul]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq (inner ℂ z Y), Complex.normSq_apply, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add,
      Complex.neg_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, sub_zero,
      neg_zero, Complex.neg_im, Complex.mul_im]
    ring
  let model : ℂ → ℝ := a₁ * q₁ + a₂ * q₂
  have hh_model : h =ᶠ[𝓝 (0 : ℂ)] model := hh
  have hm1_c2 : ContDiffAt ℝ 2 (a₁ * q₁) 0 := ha₁_c2.mul hq₁_c2
  have hm2_c2 : ContDiffAt ℝ 2 (a₂ * q₂) 0 := ha₂_c2.mul hq₂_c2
  have hmodel_c2 : ContDiffAt ℝ 2 model 0 := hm1_c2.add hm2_c2
  have hh0 : h 0 = c₁ (‖z‖ ^ 2) * ‖W‖ ^ 2 := by
    rw [hh_model.eq_of_nhds]
    simp [model, a₁, a₂, ρ, q₁, hZ0, hdZ0, hq₂0]
  have hm1_fd : fderiv ℝ (a₁ * q₁) 0 = c₁ (‖z‖ ^ 2) • fderiv ℝ q₁ 0 := by
    have hmul := ((ha₁_c2.differentiableAt (by norm_num)).hasFDerivAt.mul
      (hq₁_c2.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    change fderiv ℝ (a₁ * q₁) 0 = _ at hmul
    rw [hmul, ha₁_fd, smul_zero, add_zero]
    simp [a₁, ρ, hZ0]
  have hm2_fd : fderiv ℝ (a₂ * q₂) 0 = 0 := by
    have hmul := ((ha₂_c2.differentiableAt (by norm_num)).hasFDerivAt.mul
      (hq₂_c2.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    change fderiv ℝ (a₂ * q₂) 0 = _ at hmul
    rw [hmul, hq₂0, hq₂_fd, smul_zero, zero_smul, add_zero]
  have hmodel_fd : fderiv ℝ model 0 = c₁ (‖z‖ ^ 2) • fderiv ℝ q₁ 0 := by
    rw [show model = a₁ * q₁ + a₂ * q₂ from rfl,
      fderiv_add (hm1_c2.differentiableAt (by norm_num)) (hm2_c2.differentiableAt (by norm_num)),
      hm1_fd, hm2_fd, add_zero]
  have hwirt : ‖TauCeti.wirtingerDeriv (fun w ↦ (h w : ℂ)) 0 1‖ ^ 2 =
      (c₁ (‖z‖ ^ 2)) ^ 2 * ‖inner ℂ W Y‖ ^ 2 := by
    have hcoe : (fun w ↦ (h w : ℂ)) =ᶠ[𝓝 0] fun w ↦ (model w : ℂ) :=
      hh_model.mono fun _ hw ↦ congrArg Complex.ofReal hw
    rw [hcoe.wirtingerDeriv_eq,
      norm_sq_wirtingerDeriv_ofReal_one (hmodel_c2.differentiableAt (by norm_num)),
      hmodel_fd, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hq₁_fd 1,
      hq₁_fd Complex.I, one_mul, ← Complex.normSq_eq_norm_sq (inner ℂ W Y), Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub]
    ring
  have ha₁0 : a₁ 0 = c₁ (‖z‖ ^ 2) := by simp [a₁, hρ0]
  have ha₂0 : a₂ 0 = c₂ (‖z‖ ^ 2) := by simp [a₂, hρ0]
  have hq₁0 : q₁ 0 = ‖W‖ ^ 2 := by simp [q₁, hdZ0]
  have hm1_lev : (TauCeti.leviForm (a₁ * q₁) 0 1 1).re =
      c₁ (‖z‖ ^ 2) * ‖Y‖ ^ 2 + c₂ (‖z‖ ^ 2) * ‖W‖ ^ 4 := by
    rw [TauCeti.leviForm_mul_apply ha₁_c2 hq₁_c2 1 1, ha₁0, hq₁0, ha₁_fd]
    simp [StrongDual.extendRCLike_apply, hq₁_lev, ha₁_lev, sq]
    ring
  have hm2_lev : (TauCeti.leviForm (a₂ * q₂) 0 1 1).re =
      c₂ (‖z‖ ^ 2) * (‖W‖ ^ 4 + ‖inner ℂ z Y‖ ^ 2) := by
    rw [TauCeti.leviForm_mul_apply ha₂_c2 hq₂_c2 1 1, ha₂0, hq₂0, hq₂_fd]
    simp [StrongDual.extendRCLike_apply, hq₂_lev]
  have hlev_total : (TauCeti.leviForm h 0 1 1).re =
      c₂ (‖z‖ ^ 2) * (2 * ‖W‖ ^ 4 + ‖inner ℂ z Y‖ ^ 2) + c₁ (‖z‖ ^ 2) * ‖Y‖ ^ 2 := by
    rw [TauCeti.leviForm_congr_of_eventuallyEq hh_model, TauCeti.leviForm_add hm1_c2 hm2_c2,
      LinearMap.add_apply, LinearMap.add_apply, Complex.add_re, hm1_lev, hm2_lev]
    ring
  exact ⟨hh0, hwirt, hlev_total⟩

/-- Master Gaussian curvature formula at `T = 0` for radial-type pullback densities on the
orthogonality locus `⟨z, W⟩ = 0`. -/
theorem radialPullback_conformalGaussianCurvature {c₁ c₂ : ℝ → ℝ} {z W Y : E} {Z : ℂ → E}
    {U₁ : Set ℂ} {h : ℂ → ℝ} (hU₁_open : IsOpen U₁) (h0U₁ : (0 : ℂ) ∈ U₁)
    (hZ_diff : DifferentiableOn ℂ Z U₁) (hZ0 : Z 0 = z) (hdZ0 : deriv Z 0 = W)
    (hddZ0 : deriv (deriv Z) 0 = Y) (horth : inner ℂ z W = 0)
    (hc₁ : ContDiffAt ℝ 2 c₁ (‖z‖ ^ 2)) (hc₂ : ContDiffAt ℝ 2 c₂ (‖z‖ ^ 2))
    (hc₁_deriv : deriv c₁ (‖z‖ ^ 2) = c₂ (‖z‖ ^ 2)) (hc₁_ne : c₁ (‖z‖ ^ 2) ≠ 0) (hW : W ≠ 0)
    (hh : h =ᶠ[𝓝 (0 : ℂ)] fun T ↦
      c₁ (‖Z T‖ ^ 2) * ‖deriv Z T‖ ^ 2 + c₂ (‖Z T‖ ^ 2) * ‖inner ℂ (Z T) (deriv Z T)‖ ^ 2) :
    conformalGaussianCurvature h 0 =
      -2 * (c₂ (‖z‖ ^ 2) * (2 * ‖W‖ ^ 6 + ‖inner ℂ z Y‖ ^ 2 * ‖W‖ ^ 2) +
        c₁ (‖z‖ ^ 2) * wedgeNormSq W Y) /
        ((c₁ (‖z‖ ^ 2)) ^ 2 * ‖W‖ ^ 6) := by
  obtain ⟨hh0, hwirt, hlev⟩ := radialPullback_wirtinger_invariants hU₁_open h0U₁ hZ_diff hZ0 hdZ0
    hddZ0 horth hc₁ hc₂ hc₁_deriv hh
  have hW_ne : ‖W‖ ≠ 0 := norm_ne_zero_iff.mpr hW
  rw [conformalGaussianCurvature_def, hh0, hwirt, hlev, wedgeNormSq_def]
  field_simp [hc₁_ne, hW_ne]
  ring

end FiniteDimensional

end RadialPullbackCalculus

/-! ### General Holomorphic Vector Field Foliation Leaf Curvature on `(ℂⁿ)*` (Section 2) -/

/-- Radial orthogonality locus `S = {z ∈ (ℂⁿ)* : ⟨z, X(z)⟩ = 0}` of a vector field `X` on `ℂⁿ`. -/
def orthogLocus (n : ℕ) (X : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    Set (EuclideanSpace ℂ (Fin n)) :=
  {z ∈ puncturedSpace n | inner ℂ z (X z) = 0}

/-- Definitional expansion of `orthogLocus`. -/
theorem orthogLocus_def (n : ℕ) (X : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    orthogLocus n X = {z ∈ puncturedSpace n | inner ℂ z (X z) = 0} :=
  rfl

/-- Membership characterization for `orthogLocus`. -/
@[simp] theorem mem_orthogLocus {n : ℕ}
    {X : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ orthogLocus n X ↔ z ≠ 0 ∧ inner ℂ z (X z) = 0 :=
  Iff.rfl

/-- For the radial Euler vector field `X(z) = z`, the orthogonality locus `S` is empty
(`main.tex:226`). -/
theorem orthogLocus_id_eq_empty (n : ℕ) : orthogLocus n id = ∅ := by
  ext z
  simp

/-- Numerator term `A(z)` in Equation (2.4) (`main.tex:244`). -/
noncomputable def grauertLeafA (n : ℕ)
    (X : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (‖z‖ ^ 4 * (grauertU (‖z‖ ^ 2)) ^ 2 - grauertV (‖z‖ ^ 2)) *
    (2 * ‖X z‖ ^ 6 + ‖inner ℂ (fderiv ℂ X z (X z)) z‖ ^ 2 * ‖X z‖ ^ 2)

/-- Definitional expansion of `grauertLeafA`. -/
theorem grauertLeafA_def (n : ℕ) (X : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) :
    grauertLeafA n X z =
      (‖z‖ ^ 4 * (grauertU (‖z‖ ^ 2)) ^ 2 - grauertV (‖z‖ ^ 2)) *
        (2 * ‖X z‖ ^ 6 + ‖inner ℂ (fderiv ℂ X z (X z)) z‖ ^ 2 * ‖X z‖ ^ 2) :=
  rfl

/-- Numerator term `B(z)` in Equation (2.5) (`main.tex:245`). -/
noncomputable def grauertLeafB (n : ℕ)
    (X : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (‖z‖ ^ 2 + grauertV (‖z‖ ^ 2)) * ‖z‖ ^ 2 * wedgeNormSq (X z) (fderiv ℂ X z (X z))

/-- Definitional expansion of `grauertLeafB`. -/
theorem grauertLeafB_def (n : ℕ) (X : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) :
    grauertLeafB n X z =
      (‖z‖ ^ 2 + grauertV (‖z‖ ^ 2)) * ‖z‖ ^ 2 * wedgeNormSq (X z) (fderiv ℂ X z (X z)) :=
  rfl

/-- Denominator `D(z)` in Equation (2.6) (`main.tex:249`). -/
noncomputable def grauertLeafD (n : ℕ)
    (X : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (‖z‖ ^ 2 + grauertV (‖z‖ ^ 2)) ^ 2 * ‖X z‖ ^ 6

/-- Definitional expansion of `grauertLeafD`. -/
theorem grauertLeafD_def (n : ℕ) (X : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) :
    grauertLeafD n X z = (‖z‖ ^ 2 + grauertV (‖z‖ ^ 2)) ^ 2 * ‖X z‖ ^ 6 :=
  rfl

/-- Nonnegativity `0 ≤ B(z)` (`main.tex:255`). -/
theorem grauertLeafB_nonneg {n : ℕ} (X : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0) :
    0 ≤ grauertLeafB n X z := by
  rw [grauertLeafB_def]
  have ht : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hv : 0 < grauertV (‖z‖ ^ 2) := grauertV_pos ht
  exact mul_nonneg (by positivity) (wedgeNormSq_nonneg _ _)

/-- Strict positivity `0 < D(z)` when `z ≠ 0` and `X(z) ≠ 0`. -/
theorem grauertLeafD_pos {n : ℕ} (X : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0) (hX : X z ≠ 0) :
    0 < grauertLeafD n X z := by
  rw [grauertLeafD_def]
  have ht : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hv : 0 < grauertV (‖z‖ ^ 2) := grauertV_pos ht
  have hXn : 0 < ‖X z‖ := norm_pos_iff.mpr hX
  positivity

/-- Smoothness, derivative identity `c₁' = c₂`, and positivity of the radial Grauert metric
coefficients on `(0, ∞)`. -/
theorem grauertRadialCoeffs_regular {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ 2 (fun s : ℝ ↦ 1 + grauertV s / s) t ∧
      ContDiffAt ℝ 2 (fun s : ℝ ↦ (grauertU s) ^ 2 - grauertV s / s ^ 2) t ∧
      deriv (fun s : ℝ ↦ 1 + grauertV s / s) t = (grauertU t) ^ 2 - grauertV t / t ^ 2 ∧
      0 < 1 + grauertV t / t := by
  have hv : ContDiffAt ℝ 2 grauertV t :=
    (contDiffOn_grauertV.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le le_top
  have hu : ContDiffAt ℝ 2 grauertU t :=
    (contDiffOn_grauertU.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le le_top
  refine ⟨contDiffAt_const.add (hv.div contDiffAt_id ht.ne'),
    (hu.pow 2).sub (hv.div (contDiffAt_id.pow 2) (pow_ne_zero 2 ht.ne')), ?_, ?_⟩
  · exact ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_deriv_grauertUInt ht) |>.congr_deriv
      (zero_add _)).deriv
  · have hv_pos : 0 < grauertV t := grauertV_pos ht
    positivity

/-- Curvature formula on any holomorphic disk `Z` in `(ℂⁿ)*` centered at `z ≠ 0` with velocity
`W ≠ 0` orthogonal to `z` and second derivative `Y = Z''(0)`. -/
theorem conformalGaussianCurvature_grauertMetric_disk_orthog {n : ℕ}
    {z W Y : EuclideanSpace ℂ (Fin n)} {Z : ℂ → EuclideanSpace ℂ (Fin n)}
    (hz : z ≠ 0) (hW : W ≠ 0) (horth : inner ℂ z W = 0)
    (hZ : IsHolomorphicDiskAt (puncturedSpace n) z W Z) (hddZ0 : deriv (deriv Z) 0 = Y) :
    conformalGaussianCurvature (pullbackDensity (grauertMetric n) Z) 0 =
      -2 * ((‖z‖ ^ 4 * (grauertU (‖z‖ ^ 2)) ^ 2 - grauertV (‖z‖ ^ 2)) *
          (2 * ‖W‖ ^ 6 + ‖inner ℂ Y z‖ ^ 2 * ‖W‖ ^ 2) +
        (‖z‖ ^ 2 + grauertV (‖z‖ ^ 2)) * ‖z‖ ^ 2 * wedgeNormSq W Y) /
        ((‖z‖ ^ 2 + grauertV (‖z‖ ^ 2)) ^ 2 * ‖W‖ ^ 6) := by
  obtain ⟨U₁, hU₁_open, h0U₁, hmaps, hZ_diff, hZ0, hdZ0⟩ := hZ
  have ht : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  obtain ⟨hc₁, hc₂, hc₁_deriv, hc₁_pos⟩ := grauertRadialCoeffs_regular ht
  have hh : pullbackDensity (grauertMetric n) Z =ᶠ[𝓝 (0 : ℂ)] fun T ↦
      (1 + grauertV (‖Z T‖ ^ 2) / ‖Z T‖ ^ 2) * ‖deriv Z T‖ ^ 2 +
        ((grauertU (‖Z T‖ ^ 2)) ^ 2 - grauertV (‖Z T‖ ^ 2) / (‖Z T‖ ^ 2) ^ 2) *
          ‖inner ℂ (Z T) (deriv Z T)‖ ^ 2 := by
    filter_upwards [hU₁_open.mem_nhds h0U₁] with T hT
    have hpow : (‖Z T‖ ^ 2) ^ 2 = ‖Z T‖ ^ 4 := by ring
    rw [pullbackDensity_def, grauertMetric_re_self (hmaps hT) (deriv Z T), hpow]
  rw [radialPullback_conformalGaussianCurvature hU₁_open h0U₁ hZ_diff hZ0 hdZ0 hddZ0 horth
    hc₁ hc₂ hc₁_deriv hc₁_pos.ne' hW hh, norm_inner_symm z Y]
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hv_pos : 0 < grauertV (‖z‖ ^ 2) := grauertV_pos ht
  have hsum_ne : ‖z‖ ^ 2 + grauertV (‖z‖ ^ 2) ≠ 0 := by positivity
  have hW_ne : ‖W‖ ≠ 0 := norm_ne_zero_iff.mpr hW
  field_simp [hnz, hsum_ne, hW_ne]

/-- **Equations (2.2)–(2.6) (`main.tex:198–251`)**: for any holomorphic vector field `X` near
`z ∈ orthogLocus n X` with `X(z) ≠ 0` and any local holomorphic integral curve `Z'(T) = X(Z(T))`
with `Z(0) = z`, the leaf Gaussian curvature at `z` equals `-2 (A(z) + B(z)) / D(z)`. -/
theorem conformalGaussianCurvature_grauertMetric_integralCurve {n : ℕ}
    {X : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {z : EuclideanSpace ℂ (Fin n)} {Z : ℂ → EuclideanSpace ℂ (Fin n)} {U₁ : Set ℂ}
    (hz : z ∈ orthogLocus n X) (hXz : X z ≠ 0) (hX_diff : DifferentiableAt ℂ X z)
    (hU₁_open : IsOpen U₁) (h0U₁ : (0 : ℂ) ∈ U₁) (hZ_diff : DifferentiableOn ℂ Z U₁)
    (hZ0 : Z 0 = z) (hODE : ∀ T ∈ U₁, deriv Z T = X (Z T)) :
    conformalGaussianCurvature (pullbackDensity (grauertMetric n) Z) 0 =
      -2 * (grauertLeafA n X z + grauertLeafB n X z) / grauertLeafD n X z := by
  let U₀ : Set ℂ := U₁ ∩ Z ⁻¹' puncturedSpace n
  have hU₀_open : IsOpen U₀ :=
    hZ_diff.continuousOn.isOpen_inter_preimage hU₁_open (isOpen_puncturedSpace n)
  have h0U₀ : (0 : ℂ) ∈ U₀ := ⟨h0U₁, by simp [hZ0, hz.1]⟩
  have hdZ0 : deriv Z 0 = X z := by rw [hODE 0 h0U₁, hZ0]
  have hdisk : IsHolomorphicDiskAt (puncturedSpace n) z (X z) Z :=
    ⟨U₀, hU₀_open, h0U₀, fun _ hT ↦ hT.2, hZ_diff.mono inter_subset_left, hZ0, hdZ0⟩
  have hddZ0 : deriv (deriv Z) 0 = fderiv ℂ X z (X z) := by
    have hev : deriv Z =ᶠ[𝓝 (0 : ℂ)] X ∘ Z :=
      eventually_of_mem (hU₁_open.mem_nhds h0U₁) fun T hT ↦ hODE T hT
    have hZ_d0 : DifferentiableAt ℂ Z 0 := hZ_diff.differentiableAt (hU₁_open.mem_nhds h0U₁)
    have hX_Z0 : DifferentiableAt ℂ X (Z 0) := by rwa [hZ0]
    have h2 := hZ_d0.hasDerivAt
    rw [hdZ0] at h2
    have hcomp := hX_Z0.hasFDerivAt.comp_hasDerivAt 0 h2
    rw [hZ0] at hcomp
    rw [hev.deriv_eq, hcomp.deriv]
  rw [conformalGaussianCurvature_grauertMetric_disk_orthog hz.1 hXz hz.2 hdisk hddZ0,
    grauertLeafA_def, grauertLeafB_def, grauertLeafD_def]

/-! ### Section 2.1: Behaviour Near Infinity -/

/-- Existence of a nonzero vector orthogonal to `z` in `ℂⁿ` whenever `n ≥ 2`. -/
theorem exists_ne_zero_inner_eq_zero {n : ℕ} (hn : 2 ≤ n) (z : EuclideanSpace ℂ (Fin n)) :
    ∃ V : EuclideanSpace ℂ (Fin n), V ≠ 0 ∧ inner ℂ z V = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp only [i₀, i₁] at hv
    omega
  by_cases hz01 : z i₀ = 0 ∧ z i₁ = 0
  · refine ⟨EuclideanSpace.single i₀ (1 : ℂ), ?_, ?_⟩
    · intro h0
      have h1 : (EuclideanSpace.single i₀ (1 : ℂ)) i₀ = 0 := by rw [h0]; rfl
      simp at h1
    · rw [EuclideanSpace.inner_single_right, hz01.1, map_zero, mul_zero]
  · let V : EuclideanSpace ℂ (Fin n) :=
      conj (z i₁) • EuclideanSpace.single i₀ (1 : ℂ) -
        conj (z i₀) • EuclideanSpace.single i₁ (1 : ℂ)
    refine ⟨V, ?_, ?_⟩
    · intro hV
      apply hz01
      have h0 : V i₀ = 0 := by rw [hV]; rfl
      have h1 : V i₁ = 0 := by rw [hV]; rfl
      simp only [V, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, hi₀₁, hi₀₁.symm,
        ↓reduceIte, smul_eq_mul, mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero,
        map_eq_zero] at h0 h1
      exact ⟨h1, h0⟩
    · simp only [V, inner_sub_right, inner_smul_right, EuclideanSpace.inner_single_right]
      ring

/-- Whenever `grauertEta (‖z‖²) > 0` and `⟨z, V⟩ = 0` (`V ≠ 0`), the holomorphic sectional
curvature `K_g(z, V)` of the Grauert metric is strictly negative (`main.tex:255–274`). -/
theorem holomorphicSectionalCurvature_grauertMetric_neg_of_eta_pos {n : ℕ}
    {z V : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0) (hV : V ≠ 0) (horth : inner ℂ z V = 0)
    (heta : 0 < grauertEta (‖z‖ ^ 2)) :
    holomorphicSectionalCurvature (grauertMetric n) z V < 0 := by
  have hg := isKahlerPotentialMetricOn_grauertMetric n
  obtain ⟨hdisk, hcurv_eq⟩ := exists_holomorphicDiskAt_attaining_curvature hg hz hV
  let Γ : EuclideanSpace ℂ (Fin n) := Complex.kahlerChristoffel (grauertMetric n) z V V
  let φ : ℂ → EuclideanSpace ℂ (Fin n) := fun T ↦ z + T • V - ((2 : ℂ)⁻¹ * T ^ 2) • Γ
  have hddφ0 : deriv (deriv φ) 0 = -Γ := by
    have hdφ : deriv φ = fun T ↦ V - T • Γ := funext fun T ↦ by
      have h1 : HasDerivAt (fun w : ℂ ↦ z + w • V) V T := by
        simpa using (hasDerivAt_const T z).fun_add ((hasDerivAt_id T).smul_const V)
      have h2 : HasDerivAt (fun w : ℂ ↦ ((2 : ℂ)⁻¹ * w ^ 2) • Γ) (T • Γ) T := by
        have hpow : HasDerivAt (fun w : ℂ ↦ (2 : ℂ)⁻¹ * w ^ 2) T T := by
          convert (hasDerivAt_pow 2 T).const_mul (2 : ℂ)⁻¹ using 1
          ring
        exact hpow.smul_const Γ
      exact (h1.fun_sub h2).deriv
    rw [hdφ]
    have hlin : HasDerivAt (fun T : ℂ ↦ V - T • Γ) (-Γ) 0 := by
      simpa using (hasDerivAt_const (0 : ℂ) V).fun_sub ((hasDerivAt_id (0 : ℂ)).smul_const Γ)
    exact hlin.deriv
  rw [← hcurv_eq, conformalGaussianCurvature_grauertMetric_disk_orthog hz hV horth hdisk hddφ0]
  have heta_eq : ‖z‖ ^ 4 * (grauertU (‖z‖ ^ 2)) ^ 2 - grauertV (‖z‖ ^ 2) =
      grauertEta (‖z‖ ^ 2) := by
    rw [grauertEta_def]
    ring
  rw [heta_eq]
  have ht : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hv : 0 < grauertV (‖z‖ ^ 2) := grauertV_pos ht
  have hVn : 0 < ‖V‖ := norm_pos_iff.mpr hV
  have hfac : 0 < 2 * ‖V‖ ^ 6 + ‖inner ℂ (-Γ) z‖ ^ 2 * ‖V‖ ^ 2 := by positivity
  have hA_pos : 0 < grauertEta (‖z‖ ^ 2) *
      (2 * ‖V‖ ^ 6 + ‖inner ℂ (-Γ) z‖ ^ 2 * ‖V‖ ^ 2) := mul_pos heta hfac
  have hB_nonneg : 0 ≤ (‖z‖ ^ 2 + grauertV (‖z‖ ^ 2)) * ‖z‖ ^ 2 * wedgeNormSq V (-Γ) :=
    mul_nonneg (by positivity) (wedgeNormSq_nonneg V (-Γ))
  have hD_pos : 0 < (‖z‖ ^ 2 + grauertV (‖z‖ ^ 2)) ^ 2 * ‖V‖ ^ 6 := by positivity
  exact div_neg_of_neg_of_pos (by linarith) hD_pos

/-- Critical radius near infinity: there exists `R > 0` (independent of `n ≥ 2`) such that
`minHolomorphicSectionalCurvature (grauertMetric n) z < 0` for all `z` with `‖z‖ ≥ R`. -/
theorem exists_radius_minHolomorphicSectionalCurvature_neg :
    ∃ R : ℝ, 0 < R ∧ ∀ (n : ℕ), 2 ≤ n → ∀ z : EuclideanSpace ℂ (Fin n),
      R ≤ ‖z‖ → minHolomorphicSectionalCurvature (grauertMetric n) z < 0 := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (tendsto_grauertEta_atTop.eventually_gt_atTop 0)
  let R : ℝ := Real.sqrt (max M 1)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right M 1))
  refine ⟨R, hR_pos, fun n hn z hzR ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hR_pos hzR
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  have ht_ge : max M 1 ≤ ‖z‖ ^ 2 := by
    have hsq : R ^ 2 ≤ ‖z‖ ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_pos hR_pos, abs_of_pos hz_pos]
      exact hzR)
    rwa [Real.sq_sqrt (le_trans zero_le_one (le_max_right M 1))] at hsq
  have heta : 0 < grauertEta (‖z‖ ^ 2) := hM (‖z‖ ^ 2) (le_trans (le_max_left M 1) ht_ge)
  obtain ⟨V, hV, horth⟩ := exists_ne_zero_inner_eq_zero hn z
  exact lt_of_le_of_lt
    (min_le_holomorphicSectionalCurvature (isKahlerPotentialMetricOn_grauertMetric n) hz_ne hV)
    (holomorphicSectionalCurvature_grauertMetric_neg_of_eta_pos hz_ne hV horth heta)

/-! ### Section 2.2: Saddle-Node Vector Field `X_α` and Behaviour Near the Origin -/

/-- The linear saddle-node holomorphic vector field
`X_α(z) = (z₁, …, z_{n-1}, α zₙ)` on `ℂⁿ` (`main.tex:149`). -/
noncomputable def saddleVectorField (n : ℕ) (α : ℝ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun i : Fin n ↦
        if i.val + 1 < n then z i else (α : ℂ) * z i
      map_add' := fun x y ↦ by
        ext i
        by_cases hi : i.val + 1 < n <;> simp [hi, mul_add]
      map_smul' := fun c x ↦ by
        ext i
        by_cases hi : i.val + 1 < n <;> simp [hi, mul_left_comm] }

/-- Coordinate evaluation of `saddleVectorField`. -/
theorem saddleVectorField_apply (n : ℕ) (α : ℝ) (z : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    saddleVectorField n α z i = if i.val + 1 < n then z i else (α : ℂ) * z i :=
  rfl

/-- Evaluation of `saddleVectorField` on the first `n - 1` coordinates. -/
@[simp] theorem saddleVectorField_apply_lt {n : ℕ} (α : ℝ) (z : EuclideanSpace ℂ (Fin n))
    {i : Fin n} (hi : i.val + 1 < n) :
    saddleVectorField n α z i = z i := by
  simp [saddleVectorField_apply, hi]

/-- Evaluation of `saddleVectorField` on the last coordinate. -/
@[simp] theorem saddleVectorField_apply_last {n : ℕ} (α : ℝ) (z : EuclideanSpace ℂ (Fin n))
    {i : Fin n} (hi : ¬ i.val + 1 < n) :
    saddleVectorField n α z i = (α : ℂ) * z i := by
  simp [saddleVectorField_apply, hi]

/-- Isolated singularity at the origin: for `α ≠ 0`, `X_α(z) = 0 ↔ z = 0` (`main.tex:151`). -/
theorem saddleVectorField_eq_zero_iff {n : ℕ} {α : ℝ} (hα : α ≠ 0)
    (z : EuclideanSpace ℂ (Fin n)) :
    saddleVectorField n α z = 0 ↔ z = 0 := by
  constructor
  · intro h
    ext i
    have hi := congrFun (congrArg WithLp.ofLp h) i
    change saddleVectorField n α z i = 0 at hi
    by_cases hlt : i.val + 1 < n
    · simpa [hlt] using hi
    · rw [saddleVectorField_apply_last α z hlt, mul_eq_zero] at hi
      exact hi.resolve_left (Complex.ofReal_ne_zero.mpr hα)
  · intro h
    subst h
    exact map_zero _

/-- Explicit entire holomorphic flow `Z(T) = (e^T z₁, …, e^T z_{n-1}, e^{α T} zₙ)` of
`saddleVectorField n α`. -/
noncomputable def saddleFlow (n : ℕ) (α : ℝ) (z : EuclideanSpace ℂ (Fin n)) (T : ℂ) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    if i.val + 1 < n then Complex.exp T * z i else Complex.exp ((α : ℂ) * T) * z i

/-- Coordinate evaluation of `saddleFlow`. -/
@[simp] theorem saddleFlow_apply (n : ℕ) (α : ℝ) (z : EuclideanSpace ℂ (Fin n)) (T : ℂ)
    (i : Fin n) :
    saddleFlow n α z T i =
      if i.val + 1 < n then Complex.exp T * z i else Complex.exp ((α : ℂ) * T) * z i :=
  rfl

/-- Initial condition `Z(0) = z` for `saddleFlow`. -/
@[simp] theorem saddleFlow_zero (n : ℕ) (α : ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    saddleFlow n α z 0 = z := by
  ext i
  simp

/-- `saddleFlow` never vanishes when `z ≠ 0`. -/
theorem saddleFlow_ne_zero {n : ℕ} (α : ℝ) {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0) (T : ℂ) :
    saddleFlow n α z T ≠ 0 := by
  intro h0
  apply hz
  ext i
  have hi : saddleFlow n α z T i = 0 := by rw [h0]; rfl
  rw [saddleFlow_apply] at hi
  by_cases hlt : i.val + 1 < n
  · simp only [hlt, ↓reduceIte, mul_eq_zero] at hi
    exact hi.resolve_left (Complex.exp_ne_zero T)
  · simp only [hlt, ↓reduceIte, mul_eq_zero] at hi
    exact hi.resolve_left (Complex.exp_ne_zero _)

/-- Coordinate axes are separatrices (flow-invariant) for `saddleFlow` (Section 4, Remark (ii),
`main.tex:499`). -/
theorem saddleFlow_eq_zero_coord_iff (n : ℕ) (α : ℝ) (z : EuclideanSpace ℂ (Fin n)) (T : ℂ)
    (i : Fin n) :
    saddleFlow n α z T i = 0 ↔ z i = 0 := by
  rw [saddleFlow_apply]
  by_cases hlt : i.val + 1 < n <;> simp [hlt, Complex.exp_ne_zero]

/-- ODE identity `dZ/dT = X_α(Z(T))` for `saddleFlow` on all of `ℂ`. -/
theorem hasDerivAt_saddleFlow (n : ℕ) (α : ℝ) (z : EuclideanSpace ℂ (Fin n)) (T : ℂ) :
    HasDerivAt (saddleFlow n α z) (saddleVectorField n α (saddleFlow n α z T)) T := by
  let e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).symm
  have hpi : HasDerivAt (fun w : ℂ ↦ (saddleFlow n α z w).ofLp)
      (saddleVectorField n α (saddleFlow n α z T)).ofLp T := by
    rw [hasDerivAt_pi]
    intro i
    change HasDerivAt (fun w : ℂ ↦ saddleFlow n α z w i)
      (saddleVectorField n α (saddleFlow n α z T) i) T
    by_cases hlt : i.val + 1 < n
    · simp only [saddleFlow_apply, saddleVectorField_apply, hlt, ↓reduceIte]
      exact (Complex.hasDerivAt_exp T).mul_const (z i)
    · simp only [saddleFlow_apply, saddleVectorField_apply, hlt, ↓reduceIte]
      have hlin : HasDerivAt (fun w : ℂ ↦ (α : ℂ) * w) (α : ℂ) T := by
        simpa using (hasDerivAt_id T).const_mul (α : ℂ)
      convert (hlin.cexp).mul_const (z i) using 1
      ring
  simpa [Function.comp_def, e, PiLp.coe_symm_continuousLinearEquiv] using
    e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt T hpi

/-- `saddleFlow n α z` is entire holomorphic on `ℂ`. -/
theorem differentiable_saddleFlow (n : ℕ) (α : ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    Differentiable ℂ (saddleFlow n α z) :=
  fun T ↦ (hasDerivAt_saddleFlow n α z T).differentiableAt

/-- Derivative formula `deriv (saddleFlow n α z) T = saddleVectorField n α (saddleFlow n α z T)`. -/
@[simp] theorem deriv_saddleFlow (n : ℕ) (α : ℝ) (z : EuclideanSpace ℂ (Fin n)) (T : ℂ) :
    deriv (saddleFlow n α z) T = saddleVectorField n α (saddleFlow n α z T) :=
  (hasDerivAt_saddleFlow n α z T).deriv

/-- `saddleFlow n α z` is a global holomorphic disk in `(ℂⁿ)*` at `(z, X_α(z))` for `z ≠ 0`. -/
theorem isHolomorphicDiskAt_saddleFlow {n : ℕ} (α : ℝ) {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ≠ 0) :
    IsHolomorphicDiskAt (puncturedSpace n) z (saddleVectorField n α z) (saddleFlow n α z) :=
  ⟨univ, isOpen_univ, mem_univ 0, fun T _ ↦ saddleFlow_ne_zero α hz T,
    (differentiable_saddleFlow n α z).differentiableOn, saddleFlow_zero n α z,
    by simp⟩

/-- Gaussian curvature `κ(z)` of the restriction of `grauertMetric n` to the leaf of `X_α`
passing through `z` (`main.tex:151, 198`). -/
noncomputable def saddleLeafCurvature (n : ℕ) (α : ℝ) (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  conformalGaussianCurvature (pullbackDensity (grauertMetric n) (saddleFlow n α z)) 0

/-- Definitional expansion of `saddleLeafCurvature`. -/
theorem saddleLeafCurvature_def (n : ℕ) (α : ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    saddleLeafCurvature n α z =
      conformalGaussianCurvature (pullbackDensity (grauertMetric n) (saddleFlow n α z)) 0 :=
  rfl

/-- Upper bound `κ(z) ≤ K^+_g(z)` on `(ℂⁿ)*` for `α ≠ 0` (`main.tex:151`). -/
theorem saddleLeafCurvature_le_max {n : ℕ} {α : ℝ} (hα : α ≠ 0) {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ≠ 0) :
    saddleLeafCurvature n α z ≤ maxHolomorphicSectionalCurvature (grauertMetric n) z := by
  have hX : saddleVectorField n α z ≠ 0 :=
    mt (saddleVectorField_eq_zero_iff hα z).mp hz
  exact conformalGaussianCurvature_pullback_le_max (isKahlerPotentialMetricOn_grauertMetric n)
    hz hX (isHolomorphicDiskAt_saddleFlow α hz)

/-- Algebraic identities on the saddle orthogonality locus (`main.tex:288–298`):
for `2 ≤ n`, `α < 0`, and `z ∈ orthogLocus n (saddleVectorField n α)`, writing `iₙ = n - 1`:
`‖z‖² = (1 - α) ‖zₙ‖²`, `‖X_α(z)‖² = (α² - α) ‖zₙ‖²`, `‖DX_α(X_α(z))‖² = (α⁴ - α) ‖zₙ‖²`,
`‖⟨DX_α(X_α(z)), z⟩‖² ‖X_α(z)‖² = ‖X_α(z)‖⁶`, and
`‖z‖² |X_α(z) ∧ DX_α(X_α(z))|² = ‖X_α(z)‖⁶`. -/
theorem saddleVectorField_orthog_identities {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : α < 0)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ orthogLocus n (saddleVectorField n α)) :
    let iLast : Fin n := ⟨n - 1, by omega⟩
    let W := saddleVectorField n α z
    let Y := saddleVectorField n α W
    ‖z‖ ^ 2 = (1 - α) * ‖z iLast‖ ^ 2 ∧
      ‖W‖ ^ 2 = (α ^ 2 - α) * ‖z iLast‖ ^ 2 ∧
      ‖Y‖ ^ 2 = (α ^ 4 - α) * ‖z iLast‖ ^ 2 ∧
      ‖inner ℂ z Y‖ ^ 2 * ‖W‖ ^ 2 = ‖W‖ ^ 6 ∧
      ‖z‖ ^ 2 * wedgeNormSq W Y = ‖W‖ ^ 6 := by
  intro iLast W Y
  have hlt_of_mem {x : Fin n} (hx : x ∈ ({iLast}ᶜ : Finset (Fin n))) : x.val + 1 < n := by
    have hne : x ≠ iLast := Finset.mem_compl.mp hx ∘ Finset.mem_singleton.mpr
    have hval : x.val ≠ n - 1 := fun hv ↦ hne (Fin.ext hv)
    omega
  have hnot_last : ¬ iLast.val + 1 < n := by
    dsimp only [iLast]
    omega
  let S : ℝ := ∑ i ∈ ({iLast}ᶜ : Finset (Fin n)), ‖z i‖ ^ 2
  let L : ℝ := ‖z iLast‖ ^ 2
  have hnorm_z : ‖z‖ ^ 2 = L + S := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_eq_add_sum_compl iLast]
  have hmul_conj_self (c : ℂ) : c * conj c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hinner_orth : α * L + S = 0 := by
    have h0 : (inner ℂ z W).re = 0 := by rw [hz.2, Complex.zero_re]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fintype.sum_eq_add_sum_compl iLast, Complex.add_re, Complex.re_sum] at h0
    simp only [Pi.star_apply] at h0
    have hlast_re : (W.ofLp iLast * star (z.ofLp iLast)).re = α * L := by
      change (saddleVectorField n α z iLast * conj (z iLast)).re = α * ‖z iLast‖ ^ 2
      rw [saddleVectorField_apply_last α z hnot_last, mul_assoc, hmul_conj_self,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hrest_re : (∑ i ∈ ({iLast}ᶜ : Finset (Fin n)),
        (W.ofLp i * star (z.ofLp i)).re) = S := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      change (saddleVectorField n α z i * conj (z i)).re = ‖z i‖ ^ 2
      rw [saddleVectorField_apply_lt α z (hlt_of_mem hi), hmul_conj_self, Complex.ofReal_re]
    linarith [h0, hlast_re, hrest_re]
  have hS_eq : S = -α * L := by linarith
  have hnorm_W : ‖W‖ ^ 2 = (α ^ 2 - α) * L := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_eq_add_sum_compl iLast]
    have h1 : ‖W iLast‖ ^ 2 = α ^ 2 * L := by
      change ‖saddleVectorField n α z iLast‖ ^ 2 = α ^ 2 * L
      rw [saddleVectorField_apply_last α z hnot_last, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
    have h2 : (∑ i ∈ ({iLast}ᶜ : Finset (Fin n)), ‖W i‖ ^ 2) = S := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      change ‖saddleVectorField n α z i‖ ^ 2 = ‖z i‖ ^ 2
      rw [saddleVectorField_apply_lt α z (hlt_of_mem hi)]
    rw [h1, h2, hS_eq]
    ring
  have hnorm_Y : ‖Y‖ ^ 2 = (α ^ 4 - α) * L := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_eq_add_sum_compl iLast]
    have h1 : ‖Y iLast‖ ^ 2 = α ^ 4 * L := by
      change ‖saddleVectorField n α W iLast‖ ^ 2 = α ^ 4 * L
      rw [saddleVectorField_apply_last α W hnot_last, saddleVectorField_apply_last α z hnot_last,
        norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hα]
      ring
    have h2 : (∑ i ∈ ({iLast}ᶜ : Finset (Fin n)), ‖Y i‖ ^ 2) = S := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hx := hlt_of_mem hi
      change ‖saddleVectorField n α W i‖ ^ 2 = ‖z i‖ ^ 2
      rw [saddleVectorField_apply_lt α W hx, saddleVectorField_apply_lt α z hx]
    rw [h1, h2, hS_eq]
    ring
  have hinner_zY : inner ℂ z Y = (((α ^ 2 - α) * L : ℝ) : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_eq_add_sum_compl iLast]
    simp only [Pi.star_apply]
    have h1 : Y.ofLp iLast * star (z.ofLp iLast) = ((α ^ 2 * L : ℝ) : ℂ) := by
      change saddleVectorField n α W iLast * conj (z iLast) = _
      rw [saddleVectorField_apply_last α W hnot_last, saddleVectorField_apply_last α z hnot_last,
        mul_assoc, mul_assoc, hmul_conj_self]
      push_cast [L]
      ring
    have h2 : (∑ i ∈ ({iLast}ᶜ : Finset (Fin n)), Y.ofLp i * star (z.ofLp i)) = (S : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hx := hlt_of_mem hi
      change saddleVectorField n α W i * conj (z i) = ((‖z i‖ ^ 2 : ℝ) : ℂ)
      rw [saddleVectorField_apply_lt α W hx, saddleVectorField_apply_lt α z hx, hmul_conj_self]
    rw [h1, h2, hS_eq]
    push_cast
    ring
  have hinner_WY : inner ℂ W Y = (((α ^ 3 - α) * L : ℝ) : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_eq_add_sum_compl iLast]
    simp only [Pi.star_apply]
    have h1 : Y.ofLp iLast * star (W.ofLp iLast) = ((α ^ 3 * L : ℝ) : ℂ) := by
      change saddleVectorField n α W iLast * conj (saddleVectorField n α z iLast) = _
      rw [saddleVectorField_apply_last α W hnot_last, saddleVectorField_apply_last α z hnot_last,
        map_mul, Complex.conj_ofReal]
      calc ((α : ℂ) * ((α : ℂ) * z iLast)) * ((α : ℂ) * conj (z iLast))
          = (α : ℂ) ^ 3 * (z iLast * conj (z iLast)) := by ring
        _ = ((α ^ 3 * L : ℝ) : ℂ) := by rw [hmul_conj_self]; push_cast [L]; ring
    have h2 : (∑ i ∈ ({iLast}ᶜ : Finset (Fin n)), Y.ofLp i * star (W.ofLp i)) = (S : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hx := hlt_of_mem hi
      change saddleVectorField n α W i * conj (saddleVectorField n α z i) =
        ((‖z i‖ ^ 2 : ℝ) : ℂ)
      rw [saddleVectorField_apply_lt α W hx, saddleVectorField_apply_lt α z hx, hmul_conj_self]
    rw [h1, h2, hS_eq]
    push_cast
    ring
  have hW6 : ‖W‖ ^ 6 = ((α ^ 2 - α) * L) ^ 3 := by
    calc ‖W‖ ^ 6 = (‖W‖ ^ 2) ^ 3 := by ring
      _ = ((α ^ 2 - α) * L) ^ 3 := by rw [hnorm_W]
  refine ⟨by rw [hnorm_z, hS_eq]; ring, hnorm_W, hnorm_Y, ?_, ?_⟩
  · rw [hinner_zY, Complex.norm_real, Real.norm_eq_abs, sq_abs, hnorm_W, hW6]
    ring
  · rw [wedgeNormSq_def, hnorm_z, hS_eq, hnorm_W, hnorm_Y, hinner_WY, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, hW6]
    ring

/-- **Equation (2.7) (`main.tex:301`)**: on `orthogLocus n (saddleVectorField n α)` (`n ≥ 2`,
`α < 0`), the leaf Gaussian curvature `κ(z)` equals `grauertCurvProfile (‖z‖²)`, independent of
the saddle parameter `α`. -/
theorem saddleLeafCurvature_eq_grauertCurvProfile {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : α < 0)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ orthogLocus n (saddleVectorField n α)) :
    saddleLeafCurvature n α z = grauertCurvProfile (‖z‖ ^ 2) := by
  obtain ⟨_, _, _, hinner_W, hwedge_W⟩ := saddleVectorField_orthog_identities hn hα hz
  have hX_ne : saddleVectorField n α z ≠ 0 :=
    mt (saddleVectorField_eq_zero_iff hα.ne z).mp hz.1
  have hfd : fderiv ℂ (saddleVectorField n α) z = saddleVectorField n α :=
    (saddleVectorField n α).fderiv
  have hcurv := conformalGaussianCurvature_grauertMetric_integralCurve hz hX_ne
    (saddleVectorField n α).differentiableAt isOpen_univ (mem_univ 0)
    (differentiable_saddleFlow n α z).differentiableOn (saddleFlow_zero n α z)
    (fun T _ ↦ deriv_saddleFlow n α z T)
  rw [saddleLeafCurvature_def, hcurv, grauertLeafA_def, grauertLeafB_def, grauertLeafD_def, hfd,
    norm_inner_symm, hinner_W, mul_assoc (‖z‖ ^ 2 + grauertV (‖z‖ ^ 2)), hwedge_W,
    grauertCurvProfile_def]
  dsimp only
  have hWn : ‖saddleVectorField n α z‖ ≠ 0 := norm_ne_zero_iff.mpr hX_ne
  have ht : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz.1)
  have hv : 0 < grauertV (‖z‖ ^ 2) := grauertV_pos ht
  have hden : ‖z‖ ^ 2 + grauertV (‖z‖ ^ 2) ≠ 0 := by positivity
  have hpow4 : (‖z‖ ^ 2) ^ 2 = ‖z‖ ^ 4 := by ring
  rw [hpow4]
  field_simp [hWn, hden]
  ring

/-- Every sphere of radius `ρ > 0` in `ℂⁿ` (`n ≥ 2`) intersects the saddle orthogonality locus
`orthogLocus n (saddleVectorField n α)` (`α < 0`). -/
theorem exists_mem_orthogLocus_saddleVectorField_of_norm {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α < 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z₀ ∈ orthogLocus n (saddleVectorField n α), ‖z₀‖ = ρ := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let iLast : Fin n := ⟨n - 1, by omega⟩
  have hi₀_lt : i₀.val + 1 < n := by dsimp only [i₀]; omega
  have hLast_not : ¬ iLast.val + 1 < n := by dsimp only [iLast]; omega
  have hne_idx : i₀ ≠ iLast := fun h ↦ hLast_not (h ▸ hi₀_lt)
  have h1α : 0 < 1 - α := by linarith
  have hc1_nonneg : 0 ≤ -α / (1 - α) := div_nonneg (by linarith) h1α.le
  have hc2_nonneg : 0 ≤ 1 / (1 - α) := div_nonneg zero_le_one h1α.le
  let a : ℝ := ρ * Real.sqrt (-α / (1 - α))
  let b : ℝ := ρ * Real.sqrt (1 / (1 - α))
  let z₀ : EuclideanSpace ℂ (Fin n) :=
    WithLp.toLp 2 fun j : Fin n ↦ if j = i₀ then (a : ℂ) else if j = iLast then (b : ℂ) else 0
  have hz0_i0 : z₀ i₀ = (a : ℂ) := by simp [z₀]
  have hz0_iL : z₀ iLast = (b : ℂ) := by simp [z₀, hne_idx.symm]
  have hz₀_norm_sq : ‖z₀‖ ^ 2 = ρ ^ 2 := by
    have hsum_norm : ∑ j : Fin n, ‖z₀ j‖ ^ 2 = ‖z₀ i₀‖ ^ 2 + ‖z₀ iLast‖ ^ 2 := by
      calc ∑ j : Fin n, ‖z₀ j‖ ^ 2
          = ∑ j ∈ ({i₀, iLast} : Finset (Fin n)), ‖z₀ j‖ ^ 2 := by
              refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
              have hz0j : z₀ j = 0 := by simp [z₀, hj.1, hj.2]
              simp [hz0j]
        _ = ‖z₀ i₀‖ ^ 2 + ‖z₀ iLast‖ ^ 2 := Finset.sum_pair hne_idx
    rw [EuclideanSpace.norm_sq_eq, hsum_norm, hz0_i0, hz0_iL, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    dsimp only [a, b]
    rw [mul_pow, mul_pow, Real.sq_sqrt hc1_nonneg, Real.sq_sqrt hc2_nonneg]
    field_simp [h1α.ne']
    ring
  have hz₀_norm : ‖z₀‖ = ρ :=
    (sq_eq_sq₀ (norm_nonneg z₀) hρ.le).mp hz₀_norm_sq
  have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp (hz₀_norm.symm ▸ hρ)
  refine ⟨z₀, ⟨hz₀_ne, ?_⟩, hz₀_norm⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Pi.star_apply]
  have hsum_in : (∑ j : Fin n, (saddleVectorField n α z₀).ofLp j * star (z₀.ofLp j)) =
      saddleVectorField n α z₀ i₀ * conj (z₀ i₀) +
        saddleVectorField n α z₀ iLast * conj (z₀ iLast) := by
    calc ∑ j : Fin n, (saddleVectorField n α z₀).ofLp j * star (z₀.ofLp j)
        = ∑ j ∈ ({i₀, iLast} : Finset (Fin n)),
            (saddleVectorField n α z₀).ofLp j * star (z₀.ofLp j) := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            have hz0j : z₀ j = 0 := by simp [z₀, hj.1, hj.2]
            change saddleVectorField n α z₀ j * conj (z₀ j) = 0
            rw [hz0j, map_zero, mul_zero]
      _ = saddleVectorField n α z₀ i₀ * conj (z₀ i₀) +
            saddleVectorField n α z₀ iLast * conj (z₀ iLast) := Finset.sum_pair hne_idx
  rw [hsum_in, saddleVectorField_apply_lt α z₀ hi₀_lt,
    saddleVectorField_apply_last α z₀ hLast_not, hz0_i0, hz0_iL, Complex.conj_ofReal,
    Complex.conj_ofReal]
  have hab : a ^ 2 + α * b ^ 2 = 0 := by
    dsimp only [a, b]
    rw [mul_pow, mul_pow, Real.sq_sqrt hc1_nonneg, Real.sq_sqrt hc2_nonneg]
    field_simp [h1α.ne']
    ring
  have hcoe : ((a ^ 2 + α * b ^ 2 : ℝ) : ℂ) = 0 := by exact_mod_cast hab
  push_cast at hcoe
  linear_combination hcoe

/-- Lower bound `grauertCurvProfile (‖z‖²) ≤ K^+_g(z)` on all of `(ℂⁿ)*` when `n ≥ 2`
(`main.tex:301–329`). -/
theorem grauertCurvProfile_le_maxHolomorphicSectionalCurvature {n : ℕ} (hn : 2 ≤ n)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0) :
    grauertCurvProfile (‖z‖ ^ 2) ≤ maxHolomorphicSectionalCurvature (grauertMetric n) z := by
  have hρ : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨z₀, hz₀_mem, hz₀_norm⟩ :=
    exists_mem_orthogLocus_saddleVectorField_of_norm hn neg_one_lt_zero hρ
  rw [← hz₀_norm, ← saddleLeafCurvature_eq_grauertCurvProfile hn neg_one_lt_zero hz₀_mem,
    maxHolomorphicSectionalCurvature_grauertMetric_eq_of_norm_eq hz hz₀_mem.1 hz₀_norm.symm]
  exact saddleLeafCurvature_le_max (by norm_num) hz₀_mem.1

/-- Positivity of `K^+_g` in a punctured ball `{0 < ‖z‖² < a}` around the origin, where `a ∈ (0, 1)`
is the smallest positive zero of `grauertCurvProfile` (`main.tex:328–329`). -/
theorem exists_puncturedBall_maxHolomorphicSectionalCurvature_pos {n : ℕ} (hn : 2 ≤ n) :
    ∃ a ∈ Ioo (0 : ℝ) 1, ∀ z ∈ puncturedSpace n, ‖z‖ ^ 2 < a →
      0 < maxHolomorphicSectionalCurvature (grauertMetric n) z := by
  obtain ⟨a, ha_mem, _, _, ha_pos⟩ := exists_min_zero_grauertCurvProfile
  refine ⟨a, ha_mem, fun z hz hlt ↦ ?_⟩
  have ht_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  exact lt_of_lt_of_le (ha_pos (‖z‖ ^ 2) ⟨ht_pos, hlt⟩)
    (grauertCurvProfile_le_maxHolomorphicSectionalCurvature hn hz)

/-- Divergence `K^+_g(z) → +∞` as `z → 0` in `(ℂⁿ)*` (`n ≥ 2`). -/
theorem tendsto_maxHolomorphicSectionalCurvature_grauertMetric_zero {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (maxHolomorphicSectionalCurvature (grauertMetric n))
      (𝓝[puncturedSpace n] 0) atTop := by
  have hsq : Tendsto (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2)
      (𝓝[puncturedSpace n] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2) (𝓝 0)
          (𝓝 (‖(0 : EuclideanSpace ℂ (Fin n))‖ ^ 2)) :=
        (continuous_norm.pow 2).tendsto 0
      simpa using h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hprof : Tendsto (fun z : EuclideanSpace ℂ (Fin n) ↦ grauertCurvProfile (‖z‖ ^ 2))
      (𝓝[puncturedSpace n] 0) atTop :=
    tendsto_grauertCurvProfile_zero.comp hsq
  refine tendsto_atTop_mono' (𝓝[puncturedSpace n] 0) ?_ hprof
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact grauertCurvProfile_le_maxHolomorphicSectionalCurvature hn hz

/-- **Theorem 1.1 (`main.tex:153–156`)**: for the Grauert metric `g` on `(ℂⁿ)*` (`n ≥ 2`),
`K^+_g(z) → +∞` as `|z| → 0`, and there exists `R > 0` such that `K^-_g(z) < 0` for all
`|z| ≥ R`. -/
theorem theorem1_1_grauertMetric {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (maxHolomorphicSectionalCurvature (grauertMetric n))
      (𝓝[puncturedSpace n] 0) atTop ∧
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ puncturedSpace n, R ≤ ‖z‖ →
      minHolomorphicSectionalCurvature (grauertMetric n) z < 0 := by
  refine ⟨tendsto_maxHolomorphicSectionalCurvature_grauertMetric_zero hn, ?_⟩
  obtain ⟨R, hR_pos, hR⟩ := exists_radius_minHolomorphicSectionalCurvature_neg
  exact ⟨R, hR_pos, fun z _ hzR ↦ hR n hn z hzR⟩

end

end Papers.arxiv_2007_09491
