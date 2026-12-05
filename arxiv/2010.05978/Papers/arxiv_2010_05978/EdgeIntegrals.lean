module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex H. Barnett, "Efficient high-order
   accurate Fresnel diffraction via areal quadrature and the nonuniform FFT", arXiv:2010.05978
   (v2), https://arxiv.org/abs/2010.05978. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Green.FluxDivergence
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Papers.arxiv_2010_05978.FresnelKernel
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan
public import TauCeti.Topology.FilledHull

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle

/-!
# Classical Fresnel Edge Integral Formulations (Dauger and Cash)

This module formalizes the Dauger and Cash edge-integral formulations from Appendix A.1 of
`arXiv:2010.05978v2` (`paper_resub.tex`, lines 1348–1426), establishing their exact equivalence
(see `BoundaryDiffractionWave.lean` for the Miyamoto–Wolf BDW reduction):

1. **Dauger's polar ray-exit / entry-exit angular formulas** (Eq. `(16)`):
   `daugerStarPotential`, `daugerEntryExitPotential`, `fresnelPotential_starDomain_eq_dauger`, and
   `fresnelPotential_annularStarDomain_eq_daugerEntryExit`.
2. **Fresnel flux vector field, exact divergence identity, and punctured-circle delta limit**
   (Eqs. `(17)`–`(18)`): `fresnelFluxCoeff`, `fresnelVecReX`, `fresnelVecReY`, `fresnelVecImX`,
   `fresnelVecImY`, `cashBoundaryIntegrand`, `contDiffOn_fresnelVec`, `planarDiv_fresnelVec_eq`,
   `cashBoundaryIntegrand_circleMap_integral`, and `tendsto_cashBoundaryIntegrand_circleMap`.
3. **Cash's boundary line-integral formula and Cash–Dauger equivalence** (Eq. `(19)`):
   `cashLineIntegral`, `fresnelPotential_eq_cashLineIntegral`, `cashLineIntegral_polar_add_one`, and
   `fresnelPotential_ball_eq_cashLineIntegral`.

## Main declarations

- `Papers.arxiv_2010_05978.daugerStarPotential`,
  `Papers.arxiv_2010_05978.daugerEntryExitPotential`,
  `Papers.arxiv_2010_05978.starDomain`, `Papers.arxiv_2010_05978.annularStarDomain`,
  `Papers.arxiv_2010_05978.fresnelPotential_annularStarDomain_eq_daugerEntryExit`,
  `Papers.arxiv_2010_05978.fresnelPotential_starDomain_eq_dauger`,
  `Papers.arxiv_2010_05978.fresnelPotential_insert_starDomain_eq_dauger`
- `Papers.arxiv_2010_05978.fresnelFluxCoeff`, `Papers.arxiv_2010_05978.fresnelVecReX`,
  `Papers.arxiv_2010_05978.fresnelVecReY`, `Papers.arxiv_2010_05978.fresnelVecImX`,
  `Papers.arxiv_2010_05978.fresnelVecImY`, `Papers.arxiv_2010_05978.cashBoundaryIntegrand`,
  `Papers.arxiv_2010_05978.contDiffOn_fresnelVec`,
  `Papers.arxiv_2010_05978.planarDiv_fresnelVec_eq`,
  `Papers.arxiv_2010_05978.cashBoundaryIntegrand_circleMap_integral`,
  `Papers.arxiv_2010_05978.tendsto_cashBoundaryIntegrand_circleMap`
- `Papers.arxiv_2010_05978.cashLineIntegral`,
  `Papers.arxiv_2010_05978.fresnelPotential_eq_cashLineIntegral`,
  `Papers.arxiv_2010_05978.cashLineIntegral_polar_add_one`,
  `Papers.arxiv_2010_05978.fresnelPotential_ball_eq_cashLineIntegral`

## Source correspondence

In `paper_resub.tex` (`arXiv:2010.05978v2`):
- Appendix A.1, Eq. `(16)` (lines 1359–1375): `daugerStarPotential`,
  `daugerEntryExitPotential`, `starDomain`, `annularStarDomain`,
  `fresnelPotential_annularStarDomain_eq_daugerEntryExit`, `fresnelPotential_starDomain_eq_dauger`,
  `fresnelPotential_insert_starDomain_eq_dauger`.
- Appendix A.1, Eqs. `(17)`–`(18)` (lines 1380–1397):
  `fresnelFluxCoeff`, `fresnelVecReX`, `fresnelVecReY`, `fresnelVecImX`, `fresnelVecImY`,
  `cashBoundaryIntegrand`, `contDiffOn_fresnelVec`, `planarDiv_fresnelVec_eq`,
  `cashBoundaryIntegrand_circleMap_integral`, `tendsto_cashBoundaryIntegrand_circleMap`.
- Appendix A.1, Eq. `(19)` (lines 1409–1425): `cashLineIntegral`,
  `fresnelPotential_eq_cashLineIntegral`, `cashLineIntegral_polar_add_one`,
  `fresnelPotential_ball_eq_cashLineIntegral`.

See `BoundaryDiffractionWave.lean` and `README.md` (`## Formalization Notes`) for the
Appendix A.1 (`paper_resub.tex:1452`) BDW small-angle sign discrepancy.
-/

public section

noncomputable section

open Complex MeasureTheory Set Filter Metric
open scoped Topology Real

namespace Papers.arxiv_2010_05978

/-! ### 1. Dauger's polar angular integration formulas (Eq. `(16)`) -/

/-- Dauger's polar ray-exit angular potential for a domain strictly star-shaped about the target
(Appendix A.1, Eq. `(16)`):
$\frac{-1}{2\pi}\int_0^{2\pi}\bigl[e^{\frac{i\pi}{\lambda z}R(\theta)^2}-1\bigr]\,d\theta$. -/
def daugerStarPotential (lam z : ℝ) (R : ℝ → ℝ) : ℂ :=
  (-1 / (2 * Real.pi : ℂ)) *
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (R θ : ℂ) ^ 2) - 1)

theorem daugerStarPotential_def (lam z : ℝ) (R : ℝ → ℝ) :
    daugerStarPotential lam z R =
      (-1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (R θ : ℂ) ^ 2) - 1) := by rfl

@[simp, grind =] theorem daugerStarPotential_apply (lam z : ℝ) (R : ℝ → ℝ) :
    daugerStarPotential lam z R =
      (-1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (R θ : ℂ) ^ 2) - 1) := by rfl

/-- Dauger's entry–exit angular potential for a target outside an aperture whose rays enter at
radius $R_{\mathrm{in}}(\theta)$ and exit at radius $R_{\mathrm{out}}(\theta)$ (Appendix A.1,
lines 1370–1372). -/
def daugerEntryExitPotential (lam z : ℝ) (R_in R_out : ℝ → ℝ) : ℂ :=
  (-1 / (2 * Real.pi : ℂ)) *
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (R_out θ : ℂ) ^ 2) -
        Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (R_in θ : ℂ) ^ 2))

theorem daugerEntryExitPotential_def (lam z : ℝ) (R_in R_out : ℝ → ℝ) :
    daugerEntryExitPotential lam z R_in R_out =
      (-1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (R_out θ : ℂ) ^ 2) -
            Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (R_in θ : ℂ) ^ 2)) := by rfl

@[simp, grind =] theorem daugerEntryExitPotential_apply (lam z : ℝ) (R_in R_out : ℝ → ℝ) :
    daugerEntryExitPotential lam z R_in R_out =
      (-1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (R_out θ : ℂ) ^ 2) -
            Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (R_in θ : ℂ) ^ 2)) := by rfl

/-- Punctured star-shaped aperture about $w$ with ray-exit radius function $R(\theta)$:
$\{\zeta \in \mathbb{C} \setminus \{w\} : \|\zeta - w\| < R(\arg(\zeta - w))\}$. -/
def starDomain (w : ℂ) (R : ℝ → ℝ) : Set ℂ :=
  {ζ : ℂ | ζ ≠ w ∧ ‖ζ - w‖ < R (Complex.arg (ζ - w))}

theorem starDomain_def (w : ℂ) (R : ℝ → ℝ) :
    starDomain w R = {ζ : ℂ | ζ ≠ w ∧ ‖ζ - w‖ < R (Complex.arg (ζ - w))} := by rfl

@[simp, grind =] theorem mem_starDomain_iff {w ζ : ℂ} {R : ℝ → ℝ} :
    ζ ∈ starDomain w R ↔ ζ ≠ w ∧ ‖ζ - w‖ < R (Complex.arg (ζ - w)) := by rfl

/-- Annular star-shaped aperture about $w$ bounded radially by entry radius
$R_{\mathrm{in}}(\theta)$ and exit radius $R_{\mathrm{out}}(\theta)$. -/
def annularStarDomain (w : ℂ) (R_in R_out : ℝ → ℝ) : Set ℂ :=
  {ζ : ℂ | ζ ≠ w ∧ R_in (Complex.arg (ζ - w)) < ‖ζ - w‖ ∧
    ‖ζ - w‖ < R_out (Complex.arg (ζ - w))}

theorem annularStarDomain_def (w : ℂ) (R_in R_out : ℝ → ℝ) :
    annularStarDomain w R_in R_out =
      {ζ : ℂ | ζ ≠ w ∧ R_in (Complex.arg (ζ - w)) < ‖ζ - w‖ ∧
        ‖ζ - w‖ < R_out (Complex.arg (ζ - w))} := by rfl

@[simp, grind =] theorem mem_annularStarDomain_iff {w ζ : ℂ} {R_in R_out : ℝ → ℝ} :
    ζ ∈ annularStarDomain w R_in R_out ↔
      ζ ≠ w ∧ R_in (Complex.arg (ζ - w)) < ‖ζ - w‖ ∧
        ‖ζ - w‖ < R_out (Complex.arg (ζ - w)) := by rfl

private lemma radial_fresnel_integral {c : ℂ} (hc : c ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    (∫ r in Set.Ioo a b, (r : ℂ) * Complex.exp (c * (r : ℂ) ^ 2)) =
      (2 * c)⁻¹ * (Complex.exp (c * (b : ℂ) ^ 2) - Complex.exp (c * (a : ℂ) ^ 2)) := by
  have hderiv : ∀ r ∈ Set.uIcc a b, HasDerivAt
      (fun t : ℝ ↦ (2 * c)⁻¹ * Complex.exp (c * (t : ℂ) ^ 2))
      ((r : ℂ) * Complex.exp (c * (r : ℂ) ^ 2)) r := by
    intro r _
    have hof : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) r := by
      simpa using (hasDerivAt_id r).ofReal_comp
    have hsq : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (r : ℂ)) r := by
      convert hof.pow 2 using 1
      ring
    have h2 := (HasDerivAt.cexp (hsq.const_mul c)).const_mul (2 * c)⁻¹
    convert h2 using 1
    field_simp [hc]
  have hcont : Continuous (fun r : ℝ ↦ (r : ℂ) * Complex.exp (c * (r : ℂ) ^ 2)) := by fun_prop
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  ring

/-- **Dauger's entry–exit angular integration theorem** (Appendix A.1, lines 1370–1372): for an
annular star-shaped domain about target $w$ with continuous $2\pi$-periodic entry and exit radii
$0 \le R_{\mathrm{in}}(\theta) \le R_{\mathrm{out}}(\theta)$, the 2D Fresnel aperture integral
reduces to Dauger's 1D angular integral `daugerEntryExitPotential`. -/
theorem fresnelPotential_annularStarDomain_eq_daugerEntryExit {lam z : ℝ} (hlam : lam ≠ 0)
    (hz : z ≠ 0) {R_in R_out : ℝ → ℝ} (hRin_cont : Continuous R_in)
    (hRout_cont : Continuous R_out) (hRin_per : Function.Periodic R_in (2 * Real.pi))
    (hRout_per : Function.Periodic R_out (2 * Real.pi))
    (hRin_nonneg : ∀ θ, 0 ≤ R_in θ) (hle : ∀ θ, R_in θ ≤ R_out θ) (w : ℂ) :
    fresnelPotential lam z (annularStarDomain w R_in R_out) w =
      daugerEntryExitPotential lam z R_in R_out := by
  have hκ : lam * z ≠ 0 := mul_ne_zero hlam hz
  have hκC : (lam : ℂ) * z ≠ 0 := by exact_mod_cast hκ
  set c : ℂ := Complex.I * Real.pi / ((lam : ℂ) * z)
  have hc_ne : c ≠ 0 := by
    dsimp [c]
    exact div_ne_zero
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hκC
  have hmeas0 : MeasurableSet (annularStarDomain 0 R_in R_out) := by
    have h1 : MeasurableSet ({0}ᶜ : Set ℂ) := isOpen_compl_singleton.measurableSet
    have h2 : MeasurableSet {u : ℂ | R_in (Complex.arg u) < ‖u‖} :=
      measurableSet_lt (hRin_cont.measurable.comp Complex.measurable_arg) measurable_norm
    have h3 : MeasurableSet {u : ℂ | ‖u‖ < R_out (Complex.arg u)} :=
      measurableSet_lt measurable_norm (hRout_cont.measurable.comp Complex.measurable_arg)
    have heq0 : annularStarDomain 0 R_in R_out =
        ({0}ᶜ : Set ℂ) ∩ ({u : ℂ | R_in (Complex.arg u) < ‖u‖} ∩
          {u : ℂ | ‖u‖ < R_out (Complex.arg u)}) := by
      ext u; simp [mem_annularStarDomain_iff]
    rw [heq0]
    exact h1.inter (h2.inter h3)
  have hmeasW : MeasurableSet (annularStarDomain w R_in R_out) := by
    have hpre : annularStarDomain w R_in R_out =
        (fun ζ : ℂ ↦ ζ - w) ⁻¹' annularStarDomain 0 R_in R_out := by
      ext ζ; simp [mem_annularStarDomain_iff, sub_ne_zero]
    rw [hpre]
    exact hmeas0.preimage (measurable_id.sub measurable_const)
  have htrans : (∫ ζ in annularStarDomain w R_in R_out, fresnelKernel lam z w ζ) =
      ∫ v : ℂ, (annularStarDomain 0 R_in R_out).indicator
        (fun u ↦ Complex.exp (c * Complex.normSq u)) v := by
    have heq : (fun ζ : ℂ ↦ fresnelKernel lam z w ζ) =
        fun ζ ↦ Complex.exp (c * Complex.normSq (ζ - w)) := by
      ext ζ
      rw [fresnelKernel_def, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
        norm_sub_rev w ζ]
    rw [heq, ← integral_indicator hmeasW]
    have hpt : ∀ ζ : ℂ,
        (annularStarDomain w R_in R_out).indicator
          (fun ζ ↦ Complex.exp (c * Complex.normSq (ζ - w))) ζ =
          (annularStarDomain 0 R_in R_out).indicator
            (fun u ↦ Complex.exp (c * Complex.normSq u)) (ζ - w) := by
      intro ζ
      by_cases h : ζ ∈ annularStarDomain w R_in R_out
      · have h0 : ζ - w ∈ annularStarDomain 0 R_in R_out := by
          simpa [mem_annularStarDomain_iff, sub_ne_zero] using h
        rw [Set.indicator_of_mem h, Set.indicator_of_mem h0]
      · have h0 : ζ - w ∉ annularStarDomain 0 R_in R_out := by
          simpa [mem_annularStarDomain_iff, sub_ne_zero] using h
        rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h0]
    exact (congrArg (fun g : ℂ → ℂ ↦ ∫ v : ℂ, g v) (funext hpt)).trans
      (MeasureTheory.integral_sub_right_eq_self
        (fun v : ℂ ↦ (annularStarDomain 0 R_in R_out).indicator
          (fun u ↦ Complex.exp (c * Complex.normSq u)) v) w)
  rw [fresnelPotential_apply, htrans, ← Complex.integral_comp_polarCoord_symm]
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Ioi 0 ∧ p.2 ∈ Set.Ioo (-Real.pi) Real.pi ∧
    R_in p.2 < p.1 ∧ p.1 < R_out p.2}
  have hS_meas : MeasurableSet S := by
    have hm1 : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Set.Ioi 0} :=
      measurableSet_Ioi.preimage measurable_fst
    have hm2 : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioo (-Real.pi) Real.pi} :=
      measurableSet_Ioo.preimage measurable_snd
    have hm3 : MeasurableSet {p : ℝ × ℝ | R_in p.2 < p.1} :=
      isOpen_lt (hRin_cont.comp continuous_snd) continuous_fst |>.measurableSet
    have hm4 : MeasurableSet {p : ℝ × ℝ | p.1 < R_out p.2} :=
      isOpen_lt continuous_fst (hRout_cont.comp continuous_snd) |>.measurableSet
    exact hm1.inter (hm2.inter (hm3.inter hm4))
  have hpol_meas : MeasurableSet Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]
    exact measurableSet_Ioi.prod measurableSet_Ioo
  let g : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp (c * (p.1 : ℂ) ^ 2)
  have hpol_ind : (∫ p in Complex.polarCoord.target,
      p.1 • (annularStarDomain 0 R_in R_out).indicator
        (fun u ↦ Complex.exp (c * Complex.normSq u)) (Complex.polarCoord.symm p)) =
      ∫ p : ℝ × ℝ, S.indicator g p := by
    rw [← integral_indicator hpol_meas]
    congr 1
    ext p
    by_cases hp : p ∈ Complex.polarCoord.target
    · have hp' := hp
      rw [Complex.polarCoord_target, Set.mem_prod] at hp'
      have hrinv := Complex.polarCoord.right_inv hp
      have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
        simpa [Complex.polarCoord_apply] using congrArg Prod.fst hrinv
      have harg : Complex.arg (Complex.polarCoord.symm p) = p.2 := by
        simpa [Complex.polarCoord_apply] using congrArg Prod.snd hrinv
      have hne : Complex.polarCoord.symm p ≠ 0 := by
        intro hzero
        rw [hzero, norm_zero] at hnorm
        linarith [Set.mem_Ioi.mp hp'.1]
      have hnsq : (Complex.normSq (Complex.polarCoord.symm p) : ℂ) = (p.1 : ℂ) ^ 2 := by
        rw [Complex.normSq_eq_norm_sq, hnorm]; push_cast; rfl
      by_cases hpS : p ∈ S
      · have hmem : Complex.polarCoord.symm p ∈ annularStarDomain 0 R_in R_out := by
          simp only [mem_annularStarDomain_iff, sub_zero, hnorm, harg]
          exact ⟨hne, hpS.2.2.1, hpS.2.2.2⟩
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem hmem, Set.indicator_of_mem hpS,
          Complex.real_smul, hnsq]
      · have hnotmem : Complex.polarCoord.symm p ∉ annularStarDomain 0 R_in R_out := by
          simp only [mem_annularStarDomain_iff, sub_zero, hnorm, harg]
          rintro ⟨_, h1, h2⟩
          exact hpS ⟨hp'.1, hp'.2, h1, h2⟩
        rw [Set.indicator_of_mem hp, Set.indicator_of_notMem hnotmem, Set.indicator_of_notMem hpS,
          smul_zero]
    · have hpS : p ∉ S := fun h ↦ hp (by rw [Complex.polarCoord_target]; exact ⟨h.1, h.2.1⟩)
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hpS]
  have hbound : ∃ M : ℝ, 0 < M ∧ ∀ θ : ℝ, R_out θ ≤ M := by
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hRout_cont.continuousOn
    refine ⟨max M₀ 1, by positivity, fun θ ↦ ?_⟩
    obtain ⟨θ', hmem, hper_eq⟩ := hRout_per.exists_mem_Ico Real.two_pi_pos θ 0
    rw [zero_add] at hmem
    rw [hper_eq]
    exact le_trans (le_trans (le_abs_self _) (hM₀ _ (Set.Ico_subset_Icc_self hmem)))
      (le_max_left _ _)
  obtain ⟨M, hMpos, hM⟩ := hbound
  have hS_sub : S ⊆ Set.Ioo 0 M ×ˢ Set.Ioo (-Real.pi) Real.pi := by
    rintro ⟨r, θ⟩ ⟨hr0, hθ, _, hrM⟩
    exact ⟨⟨hr0, lt_of_lt_of_le hrM (hM θ)⟩, hθ⟩
  have hg_int : Integrable (S.indicator g) := by
    rw [integrable_indicator_iff hS_meas]
    have hbox_fin : volume (Set.Ioo 0 M ×ˢ Set.Ioo (-Real.pi) Real.pi) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hbox : IntegrableOn (fun _ : ℝ × ℝ ↦ M) (Set.Ioo 0 M ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
      integrableOn_const hbox_fin.ne
    refine (hbox.mono_set hS_sub).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem hS_meas] with p hp
    have hcnorm : ‖Complex.exp (c * (p.1 : ℂ) ^ 2)‖ = 1 := by
      have hexp : c * (p.1 : ℂ) ^ 2 =
          (((Real.pi / (lam * z) * p.1 ^ 2 : ℝ) : ℂ) * Complex.I) := by
        dsimp [c]; push_cast; ring
      rw [hexp, Complex.norm_exp_ofReal_mul_I]
    simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, hcnorm, mul_one,
      abs_of_pos hp.1]
    exact le_of_lt (lt_of_lt_of_le hp.2.2.2 (hM p.2))
  have hfub : (∫ p : ℝ × ℝ, S.indicator g p) =
      ∫ θ : ℝ, ∫ r : ℝ, S.indicator g (r, θ) := by
    rw [Measure.volume_eq_prod]
    exact MeasureTheory.integral_prod_symm (S.indicator g)
      (by rwa [← Measure.volume_eq_prod])
  have hinner : ∀ θ : ℝ, (∫ r : ℝ, S.indicator g (r, θ)) =
      (Set.Ioo (-Real.pi) Real.pi).indicator
        (fun θ ↦ (2 * c)⁻¹ * (Complex.exp (c * (R_out θ : ℂ) ^ 2) -
          Complex.exp (c * (R_in θ : ℂ) ^ 2))) θ := by
    intro θ
    by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
    · have hslice : (fun r : ℝ ↦ S.indicator g (r, θ)) =
          (Set.Ioo (R_in θ) (R_out θ)).indicator
            (fun r : ℝ ↦ (r : ℂ) * Complex.exp (c * (r : ℂ) ^ 2)) := by
        ext r
        by_cases hr : r ∈ Set.Ioo (R_in θ) (R_out θ)
        · have hpS : (r, θ) ∈ S := ⟨lt_of_le_of_lt (hRin_nonneg θ) hr.1, hθ, hr.1, hr.2⟩
          rw [Set.indicator_of_mem hpS, Set.indicator_of_mem hr]
        · have hpS : (r, θ) ∉ S := fun h ↦ hr ⟨h.2.2.1, h.2.2.2⟩
          rw [Set.indicator_of_notMem hpS, Set.indicator_of_notMem hr]
      rw [hslice, integral_indicator measurableSet_Ioo, Set.indicator_of_mem hθ]
      exact radial_fresnel_integral hc_ne (hle θ)
    · have hslice : (fun r : ℝ ↦ S.indicator g (r, θ)) = 0 := by
        ext r
        have hpS : (r, θ) ∉ S := fun h ↦ hθ h.2.1
        rw [Set.indicator_of_notMem hpS, Pi.zero_apply]
      simp [hslice, Set.indicator_of_notMem hθ]
  have houter : (∫ θ : ℝ, (Set.Ioo (-Real.pi) Real.pi).indicator
      (fun θ ↦ (2 * c)⁻¹ * (Complex.exp (c * (R_out θ : ℂ) ^ 2) -
        Complex.exp (c * (R_in θ : ℂ) ^ 2))) θ) =
      (2 * c)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Complex.exp (c * (R_out θ : ℂ) ^ 2) - Complex.exp (c * (R_in θ : ℂ) ^ 2)) := by
    rw [integral_indicator measurableSet_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_const_mul]
    congr 1
    let Φ : ℝ → ℂ := fun θ ↦
      Complex.exp (c * (R_out θ : ℂ) ^ 2) - Complex.exp (c * (R_in θ : ℂ) ^ 2)
    have hΦ_per : Function.Periodic Φ (2 * Real.pi) := fun θ ↦ by
      simp [Φ, hRout_per θ, hRin_per θ]
    have hΦ_cont : Continuous Φ := by
      dsimp [Φ]; fun_prop
    have hper_eq := hΦ_per.intervalIntegral_add_eq (-Real.pi) 0
    rw [show (-Real.pi + 2 * Real.pi : ℝ) = Real.pi by ring, zero_add] at hper_eq
    exact hper_eq
  change (1 / (Complex.I * lam * z)) * ∫ p in Complex.polarCoord.target,
      p.1 • (annularStarDomain 0 R_in R_out).indicator
        (fun u ↦ Complex.exp (c * Complex.normSq u)) (Complex.polarCoord.symm p) = _
  rw [hpol_ind, hfub]
  simp_rw [hinner]
  rw [houter, daugerEntryExitPotential_apply]
  dsimp [c]
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  field_simp [hpiC, Complex.I_ne_zero, hlamC, hzC]
  rw [Complex.I_sq]; ring

/-- **Dauger's star-shaped aperture formula** (Appendix A.1, Eq. `(16)`): for a domain strictly
star-shaped about target $w$ with continuous $2\pi$-periodic ray-exit radius $R(\theta) \ge 0$,
`fresnelPotential lam z (starDomain w R) w = daugerStarPotential lam z R`. -/
theorem fresnelPotential_starDomain_eq_dauger {lam z : ℝ} (hlam : lam ≠ 0) (hz : z ≠ 0)
    {R : ℝ → ℝ} (hR_cont : Continuous R) (hR_per : Function.Periodic R (2 * Real.pi))
    (hR_nonneg : ∀ θ, 0 ≤ R θ) (w : ℂ) :
    fresnelPotential lam z (starDomain w R) w = daugerStarPotential lam z R := by
  have hdom : starDomain w R = annularStarDomain w (fun _ ↦ 0) R := by
    ext ζ
    simp only [mem_starDomain_iff, mem_annularStarDomain_iff, and_congr_right_iff]
    intro hne
    have hpos : 0 < ‖ζ - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    exact ⟨fun h ↦ ⟨hpos, h⟩, fun h ↦ h.2⟩
  rw [hdom, fresnelPotential_annularStarDomain_eq_daugerEntryExit hlam hz continuous_const
    hR_cont (fun _ ↦ rfl) hR_per (fun _ ↦ le_rfl) hR_nonneg w]
  simp [daugerEntryExitPotential_apply, daugerStarPotential_apply]

/-- Including the target point $w$ in a strictly star-shaped aperture $\Omega = \{w\} \cup
\mathrm{starDomain}(w, R)$ leaves the 2D Fresnel integral unchanged since $\{w\}$ has zero area. -/
theorem fresnelPotential_insert_starDomain_eq_dauger {lam z : ℝ} (hlam : lam ≠ 0) (hz : z ≠ 0)
    {R : ℝ → ℝ} (hR_cont : Continuous R) (hR_per : Function.Periodic R (2 * Real.pi))
    (hR_nonneg : ∀ θ, 0 ≤ R θ) (w : ℂ) :
    fresnelPotential lam z (insert w (starDomain w R)) w = daugerStarPotential lam z R := by
  have hae : insert w (starDomain w R) =ᵐ[volume] starDomain w R := by
    rw [ae_eq_set]
    have h1 : insert w (starDomain w R) \ starDomain w R ⊆ ({w} : Set ℂ) := by
      rintro x ⟨hx, hnot⟩
      exact (Set.mem_insert_iff.mp hx).resolve_right hnot
    exact ⟨measure_mono_null h1 (measure_singleton w),
      by simp [Set.sdiff_eq_empty.mpr (Set.subset_insert _ _)]⟩
  rw [fresnelPotential_apply, MeasureTheory.setIntegral_congr_set hae,
    ← fresnelPotential_apply, fresnelPotential_starDomain_eq_dauger hlam hz hR_cont hR_per
      hR_nonneg w]

/-! ### 2. Fresnel flux vector field Eq. `(17)`, divergence Eq. `(18)`, & circle limit -/

/-- Scalar radial prefactor $\frac{-1}{2\pi r^2} e^{\frac{i\pi}{\lambda z} r^2}$ of Cash's 2D
vector field $\mathbf{F}(x, y)$ (Appendix A.1, Eq. `(17)`). -/
def fresnelFluxCoeff (lam z : ℝ) (w ζ : ℂ) : ℂ :=
  (-1 / (2 * Real.pi : ℂ)) / (Complex.normSq (ζ - w) : ℂ) * fresnelKernel lam z w ζ

theorem fresnelFluxCoeff_def (lam z : ℝ) (w ζ : ℂ) :
    fresnelFluxCoeff lam z w ζ =
      (-1 / (2 * Real.pi : ℂ)) / (Complex.normSq (ζ - w) : ℂ) * fresnelKernel lam z w ζ := by rfl

@[simp, grind =]
theorem fresnelFluxCoeff_apply (lam z : ℝ) (w ζ : ℂ) :
    fresnelFluxCoeff lam z w ζ =
      (-1 / (2 * Real.pi : ℂ)) / (Complex.normSq (ζ - w) : ℂ) * fresnelKernel lam z w ζ := by rfl

/-- Real part of the $x$-component of $\mathbf{F}(x, y)$. -/
def fresnelVecReX (lam z : ℝ) (w ζ : ℂ) : ℝ :=
  (fresnelFluxCoeff lam z w ζ * ((ζ - w).re : ℂ)).re
theorem fresnelVecReX_def (lam z : ℝ) (w ζ : ℂ) :
    fresnelVecReX lam z w ζ = (fresnelFluxCoeff lam z w ζ * ((ζ - w).re : ℂ)).re := by rfl
@[simp, grind =] theorem fresnelVecReX_apply (lam z : ℝ) (w ζ : ℂ) :
    fresnelVecReX lam z w ζ = (fresnelFluxCoeff lam z w ζ * ((ζ - w).re : ℂ)).re := by rfl

/-- Real part of the $y$-component of $\mathbf{F}(x, y)$. -/
def fresnelVecReY (lam z : ℝ) (w ζ : ℂ) : ℝ :=
  (fresnelFluxCoeff lam z w ζ * ((ζ - w).im : ℂ)).re
theorem fresnelVecReY_def (lam z : ℝ) (w ζ : ℂ) :
    fresnelVecReY lam z w ζ = (fresnelFluxCoeff lam z w ζ * ((ζ - w).im : ℂ)).re := by rfl
@[simp, grind =] theorem fresnelVecReY_apply (lam z : ℝ) (w ζ : ℂ) :
    fresnelVecReY lam z w ζ = (fresnelFluxCoeff lam z w ζ * ((ζ - w).im : ℂ)).re := by rfl

/-- Imaginary part of the $x$-component of $\mathbf{F}(x, y)$. -/
def fresnelVecImX (lam z : ℝ) (w ζ : ℂ) : ℝ :=
  (fresnelFluxCoeff lam z w ζ * ((ζ - w).re : ℂ)).im
theorem fresnelVecImX_def (lam z : ℝ) (w ζ : ℂ) :
    fresnelVecImX lam z w ζ = (fresnelFluxCoeff lam z w ζ * ((ζ - w).re : ℂ)).im := by rfl
@[simp, grind =] theorem fresnelVecImX_apply (lam z : ℝ) (w ζ : ℂ) :
    fresnelVecImX lam z w ζ = (fresnelFluxCoeff lam z w ζ * ((ζ - w).re : ℂ)).im := by rfl

/-- Imaginary part of the $y$-component of $\mathbf{F}(x, y)$. -/
def fresnelVecImY (lam z : ℝ) (w ζ : ℂ) : ℝ :=
  (fresnelFluxCoeff lam z w ζ * ((ζ - w).im : ℂ)).im
theorem fresnelVecImY_def (lam z : ℝ) (w ζ : ℂ) :
    fresnelVecImY lam z w ζ = (fresnelFluxCoeff lam z w ζ * ((ζ - w).im : ℂ)).im := by rfl
@[simp, grind =] theorem fresnelVecImY_apply (lam z : ℝ) (w ζ : ℂ) :
    fresnelVecImY lam z w ζ = (fresnelFluxCoeff lam z w ζ * ((ζ - w).im : ℂ)).im := by rfl

/-- Cash's boundary flux integrand along a curve $\gamma : \mathbb{R} \to \mathbb{C}$
(Appendix A.1, Eq. `(19)`):
$\frac{-1}{2\pi} e^{\frac{i\pi}{\lambda z} r^2} \frac{\mathbf{r} \times \gamma'(t)}{r^2}$. -/
def cashBoundaryIntegrand (lam z : ℝ) (w : ℂ) (γ : ℝ → ℂ) (t : ℝ) : ℂ :=
  (-1 / (2 * Real.pi : ℂ)) * fresnelKernel lam z w (γ t) *
    ((((γ t - w).re * (deriv γ t).im - (γ t - w).im * (deriv γ t).re : ℝ) : ℂ) /
      (Complex.normSq (γ t - w) : ℂ))

theorem cashBoundaryIntegrand_def (lam z : ℝ) (w : ℂ) (γ : ℝ → ℂ) (t : ℝ) :
    cashBoundaryIntegrand lam z w γ t =
      (-1 / (2 * Real.pi : ℂ)) * fresnelKernel lam z w (γ t) *
        ((((γ t - w).re * (deriv γ t).im - (γ t - w).im * (deriv γ t).re : ℝ) : ℂ) /
          (Complex.normSq (γ t - w) : ℂ)) := by rfl

@[simp, grind =]
theorem cashBoundaryIntegrand_apply (lam z : ℝ) (w : ℂ) (γ : ℝ → ℂ) (t : ℝ) :
    cashBoundaryIntegrand lam z w γ t =
      (-1 / (2 * Real.pi : ℂ)) * fresnelKernel lam z w (γ t) *
        ((((γ t - w).re * (deriv γ t).im - (γ t - w).im * (deriv γ t).re : ℝ) : ℂ) /
          (Complex.normSq (γ t - w) : ℂ)) := by rfl

/-- Decomposition of `cashBoundaryIntegrand` into real and imaginary planar flux densities
`PaperLib.Green.fluxFun`. -/
theorem cashBoundaryIntegrand_eq_fluxFun (lam z : ℝ) (w : ℂ) (γ : ℝ → ℂ) (t : ℝ) :
    cashBoundaryIntegrand lam z w γ t =
      (PaperLib.Green.fluxFun (fresnelVecReX lam z w) (fresnelVecReY lam z w) γ t : ℂ) +
        Complex.I *
          (PaperLib.Green.fluxFun (fresnelVecImX lam z w) (fresnelVecImY lam z w) γ t : ℂ) := by
  simp only [cashBoundaryIntegrand_apply, PaperLib.Green.fluxFun_apply, fresnelVecReX_apply,
    fresnelVecReY_apply, fresnelVecImX_apply, fresnelVecImY_apply, fresnelFluxCoeff_apply]
  set A : ℂ := (-1 / (2 * Real.pi : ℂ)) * fresnelKernel lam z w (γ t)
  set nsq : ℝ := Complex.normSq (γ t - w)
  set rx : ℝ := (γ t - w).re
  set ry : ℝ := (γ t - w).im
  set dx : ℝ := (deriv γ t).re
  set dy : ℝ := (deriv γ t).im
  have hre : ∀ (z₀ : ℂ) (r : ℝ), (z₀ * (r : ℂ)).re = z₀.re * r := fun z₀ r ↦ by simp
  have him : ∀ (z₀ : ℂ) (r : ℝ), (z₀ * (r : ℂ)).im = z₀.im * r := fun z₀ r ↦ by simp
  rw [hre, hre, him, him]
  dsimp [A]
  by_cases hnsq : nsq = 0
  · apply Complex.ext <;> simp [hnsq]
  · apply Complex.ext <;> simp [div_eq_mul_inv] <;> field_simp [hnsq] <;> ring

private lemma contDiff_normSq_sub (w : ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun ζ : ℂ ↦ Complex.normSq (ζ - w)) := by
  have h1 : ContDiff ℝ n (fun ζ : ℂ ↦ (ζ - w).re * (ζ - w).re + (ζ - w).im * (ζ - w).im) := by
    have hsub : ContDiff ℝ n (fun ζ : ℂ ↦ ζ - w) := contDiff_id.sub contDiff_const
    exact (Complex.reCLM.contDiff.comp hsub |>.mul (Complex.reCLM.contDiff.comp hsub)).add
      (Complex.imCLM.contDiff.comp hsub |>.mul (Complex.imCLM.contDiff.comp hsub))
  convert h1 using 1
  ext ζ; simp [Complex.normSq_apply]

private lemma contDiff_fresnelKernel_right (lam z : ℝ) (w : ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fresnelKernel lam z w) := by
  have heq : fresnelKernel lam z w = fun ζ : ℂ ↦
      Complex.exp ((Complex.I * Real.pi / ((lam : ℂ) * z)) * (Complex.normSq (ζ - w) : ℂ)) := by
    ext ζ
    rw [fresnelKernel_def, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_sub_rev w ζ]
  rw [heq]
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_normSq_sub w))).cexp

private lemma contDiffOn_fresnelFluxCoeff (lam z : ℝ) (w : ℂ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fresnelFluxCoeff lam z w) ({w}ᶜ) := by
  have hinv : ContDiffOn ℝ n (fun ζ : ℂ ↦ (Complex.normSq (ζ - w) : ℂ)⁻¹) ({w}ᶜ) := by
    refine (Complex.ofRealCLM.contDiff.comp (contDiff_normSq_sub w)).contDiffOn.inv fun ζ hζ ↦ ?_
    exact Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr (sub_ne_zero.mpr hζ)).ne'
  have hmul : ContDiffOn ℝ n (fun ζ : ℂ ↦
      (-1 / (2 * Real.pi : ℂ)) * (Complex.normSq (ζ - w) : ℂ)⁻¹ * fresnelKernel lam z w ζ) ({w}ᶜ) :=
    (contDiffOn_const.mul hinv).mul (contDiff_fresnelKernel_right lam z w).contDiffOn
  convert hmul using 1
  ext ζ; simp [fresnelFluxCoeff_apply, div_eq_mul_inv]

/-- Smoothness of all four real/imaginary spatial components of Cash's vector field $\mathbf{F}$
away from the target singularity $w$ (on `{w}ᶜ`). -/
theorem contDiffOn_fresnelVec (lam z : ℝ) (w : ℂ) :
    ContDiffOn ℝ 1 (fresnelVecReX lam z w) ({w}ᶜ) ∧
      ContDiffOn ℝ 1 (fresnelVecReY lam z w) ({w}ᶜ) ∧
      ContDiffOn ℝ 1 (fresnelVecImX lam z w) ({w}ᶜ) ∧
      ContDiffOn ℝ 1 (fresnelVecImY lam z w) ({w}ᶜ) := by
  have hA := contDiffOn_fresnelFluxCoeff (n := 1) lam z w
  have hsub : ContDiff ℝ 1 (fun ζ : ℂ ↦ ζ - w) := contDiff_id.sub contDiff_const
  have hrx : ContDiff ℝ 1 (fun ζ : ℂ ↦ ((ζ - w).re : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp hsub)
  have hry : ContDiff ℝ 1 (fun ζ : ℂ ↦ ((ζ - w).im : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp hsub)
  exact ⟨Complex.reCLM.contDiff.comp_contDiffOn (hA.mul hrx.contDiffOn),
    Complex.reCLM.contDiff.comp_contDiffOn (hA.mul hry.contDiffOn),
    Complex.imCLM.contDiff.comp_contDiffOn (hA.mul hrx.contDiffOn),
    Complex.imCLM.contDiff.comp_contDiffOn (hA.mul hry.contDiffOn)⟩

private lemma hasFDerivAt_normSq_sub (w ζ : ℂ) :
    HasFDerivAt (fun u : ℂ ↦ Complex.normSq (u - w))
      ((2 * (ζ - w).re) • Complex.reCLM + (2 * (ζ - w).im) • Complex.imCLM) ζ := by
  have hsub : HasFDerivAt (fun u : ℂ ↦ u - w) (ContinuousLinearMap.id ℝ ℂ) ζ :=
    (hasFDerivAt_id ζ).sub_const w
  have hre : HasFDerivAt (fun u : ℂ ↦ (u - w).re) Complex.reCLM ζ :=
    Complex.reCLM.hasFDerivAt.comp ζ hsub
  have him : HasFDerivAt (fun u : ℂ ↦ (u - w).im) Complex.imCLM ζ :=
    Complex.imCLM.hasFDerivAt.comp ζ hsub
  have hsq : HasFDerivAt (fun u : ℂ ↦ (u - w).re * (u - w).re + (u - w).im * (u - w).im)
      (((ζ - w).re • Complex.reCLM + (ζ - w).re • Complex.reCLM) +
        ((ζ - w).im • Complex.imCLM + (ζ - w).im • Complex.imCLM)) ζ :=
    (hre.mul hre).add (him.mul him)
  have heq : (fun u : ℂ ↦ Complex.normSq (u - w)) =
      fun u : ℂ ↦ (u - w).re * (u - w).re + (u - w).im * (u - w).im := by
    ext u; simp [Complex.normSq_apply]
  rw [heq]
  exact (congrArg (HasFDerivAt _ · ζ) (by ext v; simp; ring)).mpr hsq

/-- **Exact divergence identity** (Appendix A.1, Eq. `(18)`): away from the target
$\zeta \neq w$ ($\lambda \ne 0, z \ne 0$),
$\nabla \cdot \mathbf{F}(\zeta) =
\frac{1}{i\lambda z} e^{\frac{i\pi}{\lambda z}\|\zeta - w\|^2}$. -/
theorem planarDiv_fresnelVec_eq {lam z : ℝ} (hlam : lam ≠ 0) (hz : z ≠ 0) {w ζ : ℂ} (hζ : ζ ≠ w) :
    (PaperLib.Green.planarDiv (fresnelVecReX lam z w) (fresnelVecReY lam z w) ζ : ℂ) +
      Complex.I *
        (PaperLib.Green.planarDiv (fresnelVecImX lam z w) (fresnelVecImY lam z w) ζ : ℂ) =
      (1 / (Complex.I * lam * z)) * fresnelKernel lam z w ζ := by
  set r : ℂ := ζ - w
  set φ : ℝ := Complex.normSq r
  have hφ_ne : φ ≠ 0 := (Complex.normSq_pos.mpr (sub_ne_zero.mpr hζ)).ne'
  have hφC_ne : (φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφ_ne
  set c : ℂ := Complex.I * Real.pi / ((lam : ℂ) * z)
  let Lφ : ℂ →L[ℝ] ℝ := (2 * r.re) • Complex.reCLM + (2 * r.im) • Complex.imCLM
  have hφ_fd : HasFDerivAt (fun u : ℂ ↦ Complex.normSq (u - w)) Lφ ζ :=
    hasFDerivAt_normSq_sub w ζ
  have hφC_fd : HasFDerivAt (fun u : ℂ ↦ (Complex.normSq (u - w) : ℂ))
      (Complex.ofRealCLM.comp Lφ) ζ :=
    Complex.ofRealCLM.hasFDerivAt.comp ζ hφ_fd
  have hK_eq : fresnelKernel lam z w =
      fun u : ℂ ↦ Complex.exp (c * (Complex.normSq (u - w) : ℂ)) := by
    ext u
    rw [fresnelKernel_def, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_sub_rev w u]
  have hK_fd : HasFDerivAt (fresnelKernel lam z w)
      (fresnelKernel lam z w ζ • (c • (Complex.ofRealCLM.comp Lφ))) ζ := by
    rw [hK_eq]
    exact (hφC_fd.const_mul c).cexp
  have hinv_fd : HasFDerivAt (fun u : ℂ ↦ (Complex.normSq (u - w) : ℂ)⁻¹)
      (-(((φ : ℂ) ^ 2)⁻¹ • (Complex.ofRealCLM.comp Lφ))) ζ := by
    have hinvR : HasFDerivAt (fun x : ℂ ↦ x⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℂ (-((φ : ℂ) ^ 2)⁻¹)).restrictScalars ℝ)
        (Complex.normSq (ζ - w) : ℂ) := by
      simpa [φ, r] using (hasFDerivAt_inv hφC_ne).restrictScalars ℝ
    have hclm : -(((φ : ℂ) ^ 2)⁻¹ • (Complex.ofRealCLM.comp Lφ)) =
        ((ContinuousLinearMap.toSpanSingleton ℂ (-((φ : ℂ) ^ 2)⁻¹)).restrictScalars ℝ).comp
          (Complex.ofRealCLM.comp Lφ) := by
      ext v; simp; ring
    rw [hclm]
    exact hinvR.comp ζ hφC_fd
  have hA_eq : fresnelFluxCoeff lam z w = fun u : ℂ ↦
      (-1 / (2 * Real.pi : ℂ)) * (Complex.normSq (u - w) : ℂ)⁻¹ * fresnelKernel lam z w u := by
    ext u; simp [fresnelFluxCoeff_apply, div_eq_mul_inv]
  let LA : ℂ →L[ℝ] ℂ := (-1 / (2 * Real.pi : ℂ)) •
    ((fresnelKernel lam z w ζ) • (-(((φ : ℂ) ^ 2)⁻¹ • (Complex.ofRealCLM.comp Lφ))) +
      ((φ : ℂ)⁻¹) • (fresnelKernel lam z w ζ • (c • (Complex.ofRealCLM.comp Lφ))))
  have hA_fd : HasFDerivAt (fresnelFluxCoeff lam z w) LA ζ := by
    rw [hA_eq]
    convert (hinv_fd.const_mul (-1 / (2 * Real.pi : ℂ))).mul hK_fd using 1
    ext v; simp [LA, smul_add, div_eq_mul_inv]; ring
  have hsub : HasFDerivAt (fun u : ℂ ↦ u - w) (ContinuousLinearMap.id ℝ ℂ) ζ :=
    (hasFDerivAt_id ζ).sub_const w
  have hrx_fd : HasFDerivAt (fun u : ℂ ↦ ((u - w).re : ℂ))
      (Complex.ofRealCLM.comp (Complex.reCLM.comp (ContinuousLinearMap.id ℝ ℂ))) ζ :=
    Complex.ofRealCLM.hasFDerivAt.comp ζ (Complex.reCLM.hasFDerivAt.comp ζ hsub)
  have hry_fd : HasFDerivAt (fun u : ℂ ↦ ((u - w).im : ℂ))
      (Complex.ofRealCLM.comp (Complex.imCLM.comp (ContinuousLinearMap.id ℝ ℂ))) ζ :=
    Complex.ofRealCLM.hasFDerivAt.comp ζ (Complex.imCLM.hasFDerivAt.comp ζ hsub)
  have hF1_fd := hA_fd.mul hrx_fd
  have hF2_fd := hA_fd.mul hry_fd
  have hReX_fd : fderiv ℝ (fresnelVecReX lam z w) ζ =
      Complex.reCLM.comp (fresnelFluxCoeff lam z w ζ •
        (Complex.ofRealCLM.comp (Complex.reCLM.comp (ContinuousLinearMap.id ℝ ℂ))) +
        ((ζ - w).re : ℂ) • LA) := (Complex.reCLM.hasFDerivAt.comp ζ hF1_fd).fderiv
  have hReY_fd : fderiv ℝ (fresnelVecReY lam z w) ζ =
      Complex.reCLM.comp (fresnelFluxCoeff lam z w ζ •
        (Complex.ofRealCLM.comp (Complex.imCLM.comp (ContinuousLinearMap.id ℝ ℂ))) +
        ((ζ - w).im : ℂ) • LA) := (Complex.reCLM.hasFDerivAt.comp ζ hF2_fd).fderiv
  have hImX_fd : fderiv ℝ (fresnelVecImX lam z w) ζ =
      Complex.imCLM.comp (fresnelFluxCoeff lam z w ζ •
        (Complex.ofRealCLM.comp (Complex.reCLM.comp (ContinuousLinearMap.id ℝ ℂ))) +
        ((ζ - w).re : ℂ) • LA) := (Complex.imCLM.hasFDerivAt.comp ζ hF1_fd).fderiv
  have hImY_fd : fderiv ℝ (fresnelVecImY lam z w) ζ =
      Complex.imCLM.comp (fresnelFluxCoeff lam z w ζ •
        (Complex.ofRealCLM.comp (Complex.imCLM.comp (ContinuousLinearMap.id ℝ ℂ))) +
        ((ζ - w).im : ℂ) • LA) := (Complex.imCLM.hasFDerivAt.comp ζ hF2_fd).fderiv
  rw [PaperLib.Green.planarDiv_apply, PaperLib.Green.planarDiv_apply, hReX_fd, hReY_fd, hImX_fd,
    hImY_fd]
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    add_apply, smul_apply, ContinuousLinearMap.id_apply, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_one, mul_one, mul_zero, add_zero, zero_add,
    smul_eq_mul, LA, Lφ, Complex.ofRealCLM_apply, neg_apply]
  set D1 : ℂ := fresnelFluxCoeff lam z w ζ +
      (r.re : ℂ) * (-1 / (2 * Real.pi : ℂ) *
        (fresnelKernel lam z w ζ * -(((φ : ℂ) ^ 2)⁻¹ * ((2 * r.re : ℝ) : ℂ)) +
          (φ : ℂ)⁻¹ * (fresnelKernel lam z w ζ * (c * ((2 * r.re : ℝ) : ℂ)))))
  set D2 : ℂ := fresnelFluxCoeff lam z w ζ +
      (r.im : ℂ) * (-1 / (2 * Real.pi : ℂ) *
        (fresnelKernel lam z w ζ * -(((φ : ℂ) ^ 2)⁻¹ * ((2 * r.im : ℝ) : ℂ)) +
          (φ : ℂ)⁻¹ * (fresnelKernel lam z w ζ * (c * ((2 * r.im : ℝ) : ℂ)))))
  have hre_im : ((D1.re + D2.re : ℝ) : ℂ) + Complex.I * ((D1.im + D2.im : ℝ) : ℂ) = D1 + D2 := by
    apply Complex.ext <;> simp
  change ((D1.re + D2.re : ℝ) : ℂ) + Complex.I * ((D1.im + D2.im : ℝ) : ℂ) = _
  rw [hre_im]
  have hφ_id : (r.re : ℂ) ^ 2 + (r.im : ℂ) ^ 2 = (φ : ℂ) := by
    have : r.re * r.re + r.im * r.im = φ := by simp [φ, Complex.normSq_apply]
    exact_mod_cast (by linear_combination this : (r.re : ℝ) ^ 2 + (r.im : ℝ) ^ 2 = φ)
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  dsimp [D1, D2, fresnelFluxCoeff, c]
  have hstep : (-1 / (2 * Real.pi : ℂ)) / (φ : ℂ) * fresnelKernel lam z w ζ +
      (r.re : ℂ) * (-1 / (2 * Real.pi : ℂ) *
        (fresnelKernel lam z w ζ * -(((φ : ℂ) ^ 2)⁻¹ * ((2 * r.re : ℝ) : ℂ)) +
          (φ : ℂ)⁻¹ * (fresnelKernel lam z w ζ *
            (Complex.I * Real.pi / ((lam : ℂ) * z) * ((2 * r.re : ℝ) : ℂ))))) +
      ((-1 / (2 * Real.pi : ℂ)) / (φ : ℂ) * fresnelKernel lam z w ζ +
        (r.im : ℂ) * (-1 / (2 * Real.pi : ℂ) *
          (fresnelKernel lam z w ζ * -(((φ : ℂ) ^ 2)⁻¹ * ((2 * r.im : ℝ) : ℂ)) +
            (φ : ℂ)⁻¹ * (fresnelKernel lam z w ζ *
              (Complex.I * Real.pi / ((lam : ℂ) * z) * ((2 * r.im : ℝ) : ℂ)))))) =
      (-1 / (2 * Real.pi : ℂ)) * fresnelKernel lam z w ζ / (φ : ℂ) ^ 2 *
        (2 * ((φ : ℂ) - ((r.re : ℂ) ^ 2 + (r.im : ℂ) ^ 2)) +
          2 * (Complex.I * Real.pi / ((lam : ℂ) * z)) * (φ : ℂ) *
            ((r.re : ℂ) ^ 2 + (r.im : ℂ) ^ 2)) := by
    push_cast; field_simp [hφC_ne, hpiC, hlamC, hzC]; ring
  rw [hstep, hφ_id]
  field_simp [hφC_ne, hpiC, Complex.I_ne_zero, hlamC, hzC]
  linear_combination -(fresnelKernel lam z w ζ * Real.pi * φ) * Complex.I_sq

/-- Exact flux of Cash's vector field $\mathbf{F}$ across a small circle of radius $\varepsilon > 0$
centered at the target $w$:
$\int_0^{2\pi} \mathbf{F}(w + \varepsilon e^{it}) \times \gamma'(t)\,dt =
-\exp\bigl(\frac{i\pi}{\lambda z}\varepsilon^2\bigr)$. -/
theorem cashBoundaryIntegrand_circleMap_integral (lam z : ℝ) (w : ℂ) {ε : ℝ} (hε : 0 < ε) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), cashBoundaryIntegrand lam z w (circleMap w ε) t) =
      -Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (ε : ℂ) ^ 2) := by
  have hpt : ∀ t : ℝ, cashBoundaryIntegrand lam z w (circleMap w ε) t =
      (-1 / (2 * Real.pi : ℂ)) *
        Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (ε : ℂ) ^ 2) := by
    intro t
    have hderiv : deriv (circleMap w ε) t = circleMap 0 ε t * Complex.I :=
      (hasDerivAt_circleMap w ε t).deriv
    have hsub : circleMap w ε t - w = circleMap 0 ε t := circleMap_sub_center w ε t
    have hnsq : Complex.normSq (circleMap 0 ε t) = ε ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, norm_circleMap_zero, sq_abs]
    have hnsq_rev : (Complex.normSq (w - circleMap w ε t) : ℂ) = (ε : ℂ) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, norm_sub_rev, hsub, norm_circleMap_zero, sq_abs]
      push_cast; rfl
    have hcross : (circleMap 0 ε t).re * (circleMap 0 ε t * Complex.I).im -
        (circleMap 0 ε t).im * (circleMap 0 ε t * Complex.I).re = ε ^ 2 := by
      have : (circleMap 0 ε t).re * (circleMap 0 ε t).re +
          (circleMap 0 ε t).im * (circleMap 0 ε t).im = ε ^ 2 := by
        simpa [Complex.normSq_apply] using hnsq
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero,
        Complex.mul_re]
      linarith
    have hεC : (ε : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hε.ne')
    rw [cashBoundaryIntegrand_apply, fresnelKernel_def, hsub, hderiv, hcross, hnsq, hnsq_rev]
    push_cast
    rw [div_self hεC, mul_one]
  simp_rw [hpt]
  rw [intervalIntegral.integral_const, Complex.real_smul]
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [sub_zero, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [hpiC]

/-- **2D Dirac delta limit** (Appendix A.1, Eq. `(18)`, lines 1391–1392): as $\varepsilon \to 0^+$,
the outward flux of $\mathbf{F}$ across $\partial B_\varepsilon(w)$ converges to $-1$. -/
theorem tendsto_cashBoundaryIntegrand_circleMap (lam z : ℝ) (w : ℂ) :
    Tendsto (fun ε : ℝ ↦
      ∫ t in (0 : ℝ)..(2 * Real.pi), cashBoundaryIntegrand lam z w (circleMap w ε) t)
      (𝓝[>] 0) (𝓝 (-1)) := by
  have hev : (fun ε : ℝ ↦
      ∫ t in (0 : ℝ)..(2 * Real.pi), cashBoundaryIntegrand lam z w (circleMap w ε) t) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ -Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (ε : ℂ) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact cashBoundaryIntegrand_circleMap_integral lam z w hε
  rw [tendsto_congr' hev]
  have hcont : ContinuousAt
      (fun ε : ℝ ↦ -Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (ε : ℂ) ^ 2)) 0 := by
    fun_prop
  simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-! ### 3. Cash's boundary line-integral formula Eq. `(19)` & Cash–Dauger equivalence -/

/-- Cash's boundary line integral over $\partial\Omega$ (Appendix A.1, Eq. `(19)`):
$\frac{-1}{2\pi}\int_{\partial\Omega} e^{\frac{i\pi}{\lambda z}r^2}
\frac{\mathbf{r}\times d\mathbf{s}}{r^2}$. -/
def cashLineIntegral (lam z : ℝ) (γ : ℝ → ℂ) (a b : ℝ) (w : ℂ) : ℂ :=
  ∫ t in a..b, cashBoundaryIntegrand lam z w γ t

theorem cashLineIntegral_def (lam z : ℝ) (γ : ℝ → ℂ) (a b : ℝ) (w : ℂ) :
    cashLineIntegral lam z γ a b w = ∫ t in a..b, cashBoundaryIntegrand lam z w γ t := by rfl

@[simp, grind =]
theorem cashLineIntegral_apply (lam z : ℝ) (γ : ℝ → ℂ) (a b : ℝ) (w : ℂ) :
    cashLineIntegral lam z γ a b w = ∫ t in a..b, cashBoundaryIntegrand lam z w γ t := by rfl

private lemma cashLineIntegral_eq_fluxFun (lam z : ℝ) (w : ℂ) {γ : ℝ → ℂ} {a b : ℝ}
    (h1 : IntervalIntegrable (PaperLib.Green.fluxFun (fresnelVecReX lam z w)
      (fresnelVecReY lam z w) γ) volume a b)
    (h2 : IntervalIntegrable (PaperLib.Green.fluxFun (fresnelVecImX lam z w)
      (fresnelVecImY lam z w) γ) volume a b) :
    cashLineIntegral lam z γ a b w =
      ((∫ t in a..b, PaperLib.Green.fluxFun (fresnelVecReX lam z w)
        (fresnelVecReY lam z w) γ t : ℝ) : ℂ) +
        Complex.I * ((∫ t in a..b, PaperLib.Green.fluxFun (fresnelVecImX lam z w)
          (fresnelVecImY lam z w) γ t : ℝ) : ℂ) := by
  rw [cashLineIntegral_apply]
  simp_rw [cashBoundaryIntegrand_eq_fluxFun]
  have hc1 : IntervalIntegrable (fun t ↦ (PaperLib.Green.fluxFun (fresnelVecReX lam z w)
      (fresnelVecReY lam z w) γ t : ℂ)) volume a b :=
    ⟨Complex.ofRealCLM.integrable_comp h1.1, Complex.ofRealCLM.integrable_comp h1.2⟩
  have hc2 : IntervalIntegrable (fun t ↦ (PaperLib.Green.fluxFun (fresnelVecImX lam z w)
      (fresnelVecImY lam z w) γ t : ℂ)) volume a b :=
    ⟨Complex.ofRealCLM.integrable_comp h2.1, Complex.ofRealCLM.integrable_comp h2.2⟩
  rw [intervalIntegral.integral_add hc1 (hc2.const_mul _),
    intervalIntegral.integral_const_mul,
    ← Complex.ofRealCLM_apply, ← Complex.ofRealCLM_apply]
  simp_rw [← Complex.ofRealCLM_apply]
  rw [Complex.ofRealCLM.intervalIntegral_comp_comm h1,
    Complex.ofRealCLM.intervalIntegral_comp_comm h2]

/-- **Cash's boundary line-integral theorem** (Appendix A.1, Eq. `(19)`): for any positively
oriented simple closed absolutely continuous Jordan curve $\gamma$ on $[a, b]$ bounding the
interior domain $\Omega = \mathrm{filledHull}(\Gamma) \setminus \Gamma$ and any off-boundary
target $w \notin \Gamma$,
$\uap_\Omega(w) = \mathrm{cashLineIntegral}(\lambda, z, \gamma, a, b, w) +
\uap_{\mathrm{geom}}(w)$. -/
theorem fresnelPotential_eq_cashLineIntegral {lam z : ℝ} (hlam : lam ≠ 0) (hz : z ≠ 0)
    {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Set.Ico a b))
    (hsign : TauCeti.Contour.jordanSign γ a b = 1)
    {w : ℂ} (hw : w ∉ γ '' Set.uIcc a b) :
    let Ω := TauCeti.filledHull (γ '' Set.uIcc a b) \ (γ '' Set.uIcc a b)
    fresnelPotential lam z Ω w = cashLineIntegral lam z γ a b w + geometricShadow Ω w := by
  intro Ω
  let Γ : Set ℂ := γ '' Set.uIcc a b
  have hΓ_compact : IsCompact Γ := isCompact_uIcc.image_of_continuousOn hγ.continuousOn
  have hΓ_closed : IsClosed Γ := hΓ_compact.isClosed
  have hΩ_open : IsOpen Ω := hΓ_closed.isOpen_filledHull_sdiff
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  have hFH_compact : IsCompact (TauCeti.filledHull Γ) :=
    Metric.isCompact_of_isClosed_isBounded hΓ_closed.isClosed_filledHull
      (TauCeti.isBounded_filledHull.mpr hΓ_compact.isBounded)
  have hΩ_fin : volume Ω ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hFH_compact.measure_lt_top)
  let X₁ := fresnelVecReX lam z w
  let Y₁ := fresnelVecReY lam z w
  let X₂ := fresnelVecImX lam z w
  let Y₂ := fresnelVecImY lam z w
  have hsmooth := contDiffOn_fresnelVec lam z w
  have hw_ww := hγ.windingWeight_eq_indicator_jordanSign hab hclosed hinj
  by_cases hwΩ : w ∈ Ω
  · obtain ⟨ε, hε, hball_sub⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp (hΩ_open.mem_nhds hwΩ)
    let U : Set ℂ := {ζ : ℂ | ε / 2 < ‖ζ - w‖}
    have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    have hU_sub : U ⊆ ({w}ᶜ : Set ℂ) := by
      intro ζ hζ hζw
      subst hζw
      simp only [U, Set.mem_ofPred_eq, sub_self, norm_zero] at hζ
      linarith
    have htrace_γ : Γ ⊆ U := by
      intro ζ hζ
      have hnotΩ : ζ ∉ Ω := fun h ↦ h.2 hζ
      have hnotcb : ζ ∉ Metric.closedBall w ε := fun h ↦ hnotΩ (hball_sub h)
      simp only [Metric.mem_closedBall, dist_eq_norm, not_le] at hnotcb
      simp only [U, Set.mem_ofPred_eq]
      linarith
    have htrace_c : circleMap w ε '' Set.uIcc 0 (2 * Real.pi) ⊆ U := by
      rintro _ ⟨t, _, rfl⟩
      simp only [U, Set.mem_ofPred_eq, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hε]
      linarith
    let γfam : Bool → ℝ → ℂ := fun i ↦ bif i then γ else circleMap w ε
    let afam : Bool → ℝ := fun i ↦ bif i then a else 0
    let bfam : Bool → ℝ := fun i ↦ bif i then b else 2 * Real.pi
    let wfam : Bool → ℤ := fun i ↦ bif i then 1 else -1
    have hcirc_ac : AbsolutelyContinuousOnInterval (circleMap w ε) 0 (2 * Real.pi) :=
      TauCeti.absolutelyContinuousOnInterval_circleMap w ε 0 (2 * Real.pi)
    have hcirc_closed : circleMap w ε 0 = circleMap w ε (2 * Real.pi) := by
      simpa using ((periodic_circleMap w ε) 0).symm
    have hcirc_inj : InjOn (circleMap w ε) (Set.Ico 0 (2 * Real.pi)) :=
      injOn_circleMap_of_abs_sub_le' hε.ne' (by linarith)
    have hcirc_sign : TauCeti.Contour.jordanSign (circleMap w ε) 0 (2 * Real.pi) = 1 :=
      TauCeti.Contour.jordanSign_circleMap w hε.ne'
    have hcirc_img : circleMap w ε '' Set.uIcc 0 (2 * Real.pi) = Metric.sphere w ε := by
      rw [Set.uIcc_of_le Real.two_pi_pos.le]
      apply Set.Subset.antisymm
      · rintro _ ⟨t, _, rfl⟩
        exact circleMap_mem_sphere w hε.le t
      · have himg := image_circleMap_Ioc w ε
        rw [abs_of_pos hε] at himg
        rw [← himg]
        exact Set.image_mono Set.Ioc_subset_Icc_self
    have hcirc_fh : TauCeti.filledHull (circleMap w ε '' Set.uIcc 0 (2 * Real.pi)) \
        (circleMap w ε '' Set.uIcc 0 (2 * Real.pi)) = Metric.ball w ε := by
      rw [hcirc_img, TauCeti.filledHull_sphere w hε.le, Metric.closedBall_sdiff_sphere]
    have hcirc_ww : TauCeti.Green.windingWeight (circleMap w ε) 0 (2 * Real.pi) =
        (Metric.ball w ε).indicator (fun _ ↦ (1 : ℝ)) := by
      rw [hcirc_ac.windingWeight_eq_indicator_jordanSign Real.two_pi_pos hcirc_closed hcirc_inj,
        hcirc_fh, hcirc_sign]
      simp
    have hindex : ∀ ζ ∉ U,
        ∑ i ∈ (Finset.univ : Finset Bool),
          (wfam i : ℂ) * TauCeti.Contour.windingNumber (γfam i) (afam i) (bfam i) ζ = 0 := by
      intro ζ hζU
      simp only [U, Set.mem_ofPred_eq, not_lt] at hζU
      have hζ_ball : ζ ∈ Metric.ball w ε := by
        rw [Metric.mem_ball, dist_eq_norm]; linarith
      have hζ_Ω : ζ ∈ Ω := hball_sub (Metric.ball_subset_closedBall hζ_ball)
      have hw1 : TauCeti.Contour.windingNumber γ a b ζ = 1 := by
        rw [hγ.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff hab hclosed hinj hζ_Ω, hsign]
        simp
      have hw2 : TauCeti.Contour.windingNumber (circleMap w ε) 0 (2 * Real.pi) ζ = 1 := by
        have hmem2 : ζ ∈ TauCeti.filledHull (circleMap w ε '' Set.uIcc 0 (2 * Real.pi)) \
            (circleMap w ε '' Set.uIcc 0 (2 * Real.pi)) := by rwa [hcirc_fh]
        rw [hcirc_ac.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff Real.two_pi_pos
          hcirc_closed hcirc_inj hmem2, hcirc_sign]
        simp
      simp [γfam, afam, bfam, wfam, hw1, hw2]
    have hab_fam : ∀ i ∈ (Finset.univ : Finset Bool), afam i < bfam i := by
      intro i _
      cases i <;> simp only [afam, bfam, Bool.cond_true, Bool.cond_false]
      · exact Real.two_pi_pos
      · exact hab
    have hg1 := PaperLib.Green.green_ac_flux_winding_sum
      (s := Finset.univ) (γ := γfam) (a := afam) (b := bfam) (w := wfam) (U := U)
      (X := X₁) (Y := Y₁) hab_fam
      (fun i _ ↦ by cases i <;> simp [γfam, afam, bfam, hγ, hcirc_ac])
      (fun i _ ↦ by cases i <;> simp [γfam, afam, bfam, hclosed, hcirc_closed])
      hU_open
      (fun i _ ↦ by cases i <;> simp [γfam, afam, bfam, htrace_γ, htrace_c, Γ])
      (hsmooth.1.mono hU_sub) (hsmooth.2.1.mono hU_sub) hindex
    have hg2 := PaperLib.Green.green_ac_flux_winding_sum
      (s := Finset.univ) (γ := γfam) (a := afam) (b := bfam) (w := wfam) (U := U)
      (X := X₂) (Y := Y₂) hab_fam
      (fun i _ ↦ by cases i <;> simp [γfam, afam, bfam, hγ, hcirc_ac])
      (fun i _ ↦ by cases i <;> simp [γfam, afam, bfam, hclosed, hcirc_closed])
      hU_open
      (fun i _ ↦ by cases i <;> simp [γfam, afam, bfam, htrace_γ, htrace_c, Γ])
      (hsmooth.2.2.1.mono hU_sub) (hsmooth.2.2.2.mono hU_sub) hindex
    have hweight_sum : ∀ ζ : ℂ,
        (∑ i ∈ (Finset.univ : Finset Bool),
          (wfam i : ℝ) * TauCeti.Green.windingWeight (γfam i) (afam i) (bfam i) ζ) =
        (Ω \ Metric.ball w ε).indicator (fun _ ↦ (1 : ℝ)) ζ := by
      intro ζ
      simp only [Fintype.sum_bool, γfam, afam, bfam, wfam, Bool.cond_true, Bool.cond_false,
        Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, hw_ww, hcirc_ww, hsign]
      change Ω.indicator (fun _ ↦ (1 : ℝ)) ζ +
          -((Metric.ball w ε).indicator (fun _ ↦ (1 : ℝ)) ζ) =
        (Ω \ Metric.ball w ε).indicator (fun _ ↦ (1 : ℝ)) ζ
      by_cases h1 : ζ ∈ Ω
      · by_cases h2 : ζ ∈ Metric.ball w ε
        · have hd : ζ ∉ Ω \ Metric.ball w ε := fun h ↦ h.2 h2
          simp [h1, h2, hd]
        · have hd : ζ ∈ Ω \ Metric.ball w ε := ⟨h1, h2⟩
          simp [h1, h2, hd]
      · have h2 : ζ ∉ Metric.ball w ε := fun h ↦ h1 (hball_sub (Metric.ball_subset_closedBall h))
        have hd : ζ ∉ Ω \ Metric.ball w ε := fun h ↦ h1 h.1
        simp [h1, h2, hd]
    have hdiff_sub : Ω \ Metric.ball w ε ⊆ U := by
      rintro ζ ⟨_, hnotb⟩
      simp only [Metric.mem_ball, dist_eq_norm, not_lt] at hnotb
      simp only [U, Set.mem_ofPred_eq]
      linarith
    have hint_diff : ∀ X Y : ℂ → ℝ,
        (∫ ζ in U, (∑ i ∈ (Finset.univ : Finset Bool),
          (wfam i : ℝ) * TauCeti.Green.windingWeight (γfam i) (afam i) (bfam i) ζ) *
          PaperLib.Green.planarDiv X Y ζ) =
        ∫ ζ in Ω \ Metric.ball w ε, PaperLib.Green.planarDiv X Y ζ := by
      intro X Y
      simp_rw [hweight_sum]
      have hpt : (fun ζ : ℂ ↦ (Ω \ Metric.ball w ε).indicator (fun _ ↦ (1 : ℝ)) ζ *
          PaperLib.Green.planarDiv X Y ζ) =
          (Ω \ Metric.ball w ε).indicator (PaperLib.Green.planarDiv X Y) := by
        ext ζ
        by_cases h : ζ ∈ Ω \ Metric.ball w ε <;> simp [h]
      rw [hpt, MeasureTheory.setIntegral_indicator (hΩ_meas.diff measurableSet_ball),
        Set.inter_eq_right.mpr hdiff_sub]
    have heq1 : (∫ t in a..b, PaperLib.Green.fluxFun X₁ Y₁ γ t) -
        (∫ t in (0 : ℝ)..(2 * Real.pi), PaperLib.Green.fluxFun X₁ Y₁ (circleMap w ε) t) =
        ∫ ζ in Ω \ Metric.ball w ε, PaperLib.Green.planarDiv X₁ Y₁ ζ := by
      have h := hg1.2.2
      rw [← hint_diff X₁ Y₁]
      simp only [Fintype.sum_bool, γfam, afam, bfam, wfam, Bool.cond_true, Bool.cond_false,
        Int.cast_one, Int.cast_neg, one_mul, neg_one_mul] at h ⊢
      linarith
    have heq2 : (∫ t in a..b, PaperLib.Green.fluxFun X₂ Y₂ γ t) -
        (∫ t in (0 : ℝ)..(2 * Real.pi), PaperLib.Green.fluxFun X₂ Y₂ (circleMap w ε) t) =
        ∫ ζ in Ω \ Metric.ball w ε, PaperLib.Green.planarDiv X₂ Y₂ ζ := by
      have h := hg2.2.2
      rw [← hint_diff X₂ Y₂]
      simp only [Fintype.sum_bool, γfam, afam, bfam, wfam, Bool.cond_true, Bool.cond_false,
        Int.cast_one, Int.cast_neg, one_mul, neg_one_mul] at h ⊢
      linarith
    have hcash_γ := cashLineIntegral_eq_fluxFun lam z w
      (hg1.1 true (Finset.mem_univ _)) (hg2.1 true (Finset.mem_univ _))
    have hcash_c := cashLineIntegral_eq_fluxFun lam z w
      (hg1.1 false (Finset.mem_univ _)) (hg2.1 false (Finset.mem_univ _))
    simp only [γfam, afam, bfam, Bool.cond_true, Bool.cond_false] at hcash_γ hcash_c
    have hdiv_int1 : IntegrableOn (PaperLib.Green.planarDiv X₁ Y₁) (Ω \ Metric.ball w ε) :=
      (hg1.2.1.mono_set hdiff_sub).congr_fun
        (fun ζ hζ ↦ by dsimp only; rw [hweight_sum ζ, Set.indicator_of_mem hζ, one_mul])
        (hΩ_meas.diff measurableSet_ball)
    have hdiv_int2 : IntegrableOn (PaperLib.Green.planarDiv X₂ Y₂) (Ω \ Metric.ball w ε) :=
      (hg2.2.1.mono_set hdiff_sub).congr_fun
        (fun ζ hζ ↦ by dsimp only; rw [hweight_sum ζ, Set.indicator_of_mem hζ, one_mul])
        (hΩ_meas.diff measurableSet_ball)
    have hpot_diff : cashLineIntegral lam z γ a b w -
        cashLineIntegral lam z (circleMap w ε) 0 (2 * Real.pi) w =
        fresnelPotential lam z (Ω \ Metric.ball w ε) w := by
      rw [hcash_γ, hcash_c]
      have hsubC : (((∫ t in a..b, PaperLib.Green.fluxFun X₁ Y₁ γ t : ℝ) : ℂ) +
          Complex.I * ((∫ t in a..b, PaperLib.Green.fluxFun X₂ Y₂ γ t : ℝ) : ℂ)) -
          (((∫ t in (0 : ℝ)..(2 * Real.pi),
              PaperLib.Green.fluxFun X₁ Y₁ (circleMap w ε) t : ℝ) : ℂ) +
            Complex.I * ((∫ t in (0 : ℝ)..(2 * Real.pi),
              PaperLib.Green.fluxFun X₂ Y₂ (circleMap w ε) t : ℝ) : ℂ)) =
          ((∫ ζ in Ω \ Metric.ball w ε, PaperLib.Green.planarDiv X₁ Y₁ ζ : ℝ) : ℂ) +
            Complex.I *
              ((∫ ζ in Ω \ Metric.ball w ε, PaperLib.Green.planarDiv X₂ Y₂ ζ : ℝ) : ℂ) := by
        rw [← heq1, ← heq2]; push_cast; ring
      rw [hsubC, ← Complex.ofRealCLM_apply, ← Complex.ofRealCLM_apply,
        ← Complex.ofRealCLM.integral_comp_comm hdiv_int1,
        ← Complex.ofRealCLM.integral_comp_comm hdiv_int2,
        ← integral_const_mul, ← integral_add (Complex.ofRealCLM.integrable_comp hdiv_int1)
          ((Complex.ofRealCLM.integrable_comp hdiv_int2).const_mul _),
        fresnelPotential_apply, ← integral_const_mul]
      refine setIntegral_congr_fun (hΩ_meas.diff measurableSet_ball) fun ζ hζ ↦ ?_
      have hζw : ζ ≠ w := fun h ↦ hζ.2 (by simp [h, hε])
      simpa using planarDiv_fresnelVec_eq hlam hz hζw
    have hunion : (Ω \ Metric.ball w ε) ∪ Metric.ball w ε = Ω :=
      Set.sdiff_union_of_subset (Metric.ball_subset_closedBall.trans hball_sub)
    have hpot_split : fresnelPotential lam z Ω w =
        fresnelPotential lam z (Ω \ Metric.ball w ε) w +
          fresnelPotential lam z (Metric.ball w ε) w := by
      have hint_all := integrableOn_fresnelKernel lam z hΩ_fin w
      have hs1 : Ω \ Metric.ball w ε ⊆ Ω := Set.sdiff_subset
      have hs2 : Metric.ball w ε ⊆ Ω := Metric.ball_subset_closedBall.trans hball_sub
      rw [fresnelPotential_apply, fresnelPotential_apply, fresnelPotential_apply, ← mul_add]
      congr 1
      conv_lhs => rw [← hunion]
      exact MeasureTheory.setIntegral_union disjoint_sdiff_self_left measurableSet_ball
        (hint_all.mono_set hs1) (hint_all.mono_set hs2)
    rw [hpot_split, ← hpot_diff, cashLineIntegral_apply lam z (circleMap w ε),
      cashBoundaryIntegrand_circleMap_integral lam z w hε,
      fresnelPotential_ball hlam hz hε.le w, geometricShadow_of_mem hwΩ]
    ring
  · have hwFH : w ∉ TauCeti.filledHull Γ := fun h ↦ hwΩ ⟨h, hw⟩
    have hFH_sub : TauCeti.filledHull Γ ⊆ ({w}ᶜ : Set ℂ) := fun ζ hζ hζw ↦ hwFH (hζw ▸ hζ)
    have hg1 := TauCeti.Green.green_ac_flux_jordan hab hγ hclosed hinj isOpen_compl_singleton
      hFH_sub hsmooth.1 hsmooth.2.1
    have hg2 := TauCeti.Green.green_ac_flux_jordan hab hγ hclosed hinj isOpen_compl_singleton
      hFH_sub hsmooth.2.2.1 hsmooth.2.2.2
    have h1_int : IntervalIntegrable (PaperLib.Green.fluxFun X₁ Y₁ γ) volume a b := by
      rw [show PaperLib.Green.fluxFun X₁ Y₁ γ =
          fun t ↦ X₁ (γ t) * (deriv γ t).im - Y₁ (γ t) * (deriv γ t).re from
        funext (PaperLib.Green.fluxFun_apply X₁ Y₁ γ)]
      exact hg1.1
    have h2_int : IntervalIntegrable (PaperLib.Green.fluxFun X₂ Y₂ γ) volume a b := by
      rw [show PaperLib.Green.fluxFun X₂ Y₂ γ =
          fun t ↦ X₂ (γ t) * (deriv γ t).im - Y₂ (γ t) * (deriv γ t).re from
        funext (PaperLib.Green.fluxFun_apply X₂ Y₂ γ)]
      exact hg2.1
    have hcash := cashLineIntegral_eq_fluxFun lam z w h1_int h2_int
    simp only [PaperLib.Green.fluxFun_apply] at hcash
    rw [hcash, hg1.2.2, hg2.2.2]
    simp only [hsign, Int.cast_one, one_mul]
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM_apply,
      ← Complex.ofRealCLM.integral_comp_comm hg1.2.1,
      ← Complex.ofRealCLM.integral_comp_comm hg2.2.1,
      ← integral_const_mul,
      ← integral_add (Complex.ofRealCLM.integrable_comp hg1.2.1)
        ((Complex.ofRealCLM.integrable_comp hg2.2.1).const_mul _),
      fresnelPotential_apply, ← integral_const_mul, geometricShadow_of_notMem hwΩ, add_zero]
    refine setIntegral_congr_fun hΩ_meas fun ζ hζ ↦ ?_
    have hζw : ζ ≠ w := fun h ↦ hwΩ (h ▸ hζ)
    simpa using (planarDiv_fresnelVec_eq hlam hz hζw).symm

/-- **Cash–Dauger angular differential identity and equivalence** (Appendix A.1, lines 1421–1425):
along a polar curve $\gamma(\theta) = w + R(\theta) e^{i\theta}$ with $R(\theta) \ne 0$, the angular
differential $(\mathbf{r} \times \gamma'(\theta)) / r^2$ equals $1$ identically, so
`cashLineIntegral lam z γ 0 (2 * π) w + 1 = daugerStarPotential lam z R`. -/
theorem cashLineIntegral_polar_add_one (lam z : ℝ) (w : ℂ) {R : ℝ → ℝ} (hR : Differentiable ℝ R)
    (hR_ne : ∀ θ, R θ ≠ 0) :
    cashLineIntegral lam z (fun θ : ℝ ↦ w + (R θ : ℂ) * Complex.exp (Complex.I * θ)) 0
      (2 * Real.pi) w + 1 = daugerStarPotential lam z R := by
  let γ : ℝ → ℂ := fun θ ↦ w + (R θ : ℂ) * Complex.exp (Complex.I * θ)
  have hpt : ∀ θ : ℝ, cashBoundaryIntegrand lam z w γ θ =
      (-1 / (2 * Real.pi : ℂ)) *
        Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (R θ : ℂ) ^ 2) := by
    intro θ
    have hRθ : HasDerivAt R (deriv R θ) θ := (hR θ).hasDerivAt
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
        (Complex.exp (Complex.I * (θ : ℂ)) * Complex.I) θ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) (Complex.I * 1) θ :=
        ((hasDerivAt_id θ).ofReal_comp).const_mul Complex.I
      simpa using h1.cexp
    have hγθ : HasDerivAt γ
        ((((deriv R θ : ℝ) : ℂ) + (R θ : ℂ) * Complex.I) *
          Complex.exp (Complex.I * (θ : ℂ))) θ := by
      have hmul := (hRθ.ofReal_comp).mul hexp
      convert hmul.const_add w using 1
      ring
    have hderiv : deriv γ θ =
        (((deriv R θ : ℝ) : ℂ) + (R θ : ℂ) * Complex.I) * Complex.exp (Complex.I * (θ : ℂ)) :=
      hγθ.deriv
    have hsub : γ θ - w = (R θ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by simp [γ]
    set u : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have hu_nsq : Complex.normSq u = 1 := by
      rw [Complex.normSq_eq_norm_sq]; simp [u]
    have hnsq : Complex.normSq (γ θ - w) = (R θ) ^ 2 := by
      rw [hsub, Complex.normSq_mul, Complex.normSq_ofReal, hu_nsq, mul_one, sq]
    have hnsq_rev : (Complex.normSq (w - γ θ) : ℂ) = (R θ : ℂ) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, norm_sub_rev, ← Complex.normSq_eq_norm_sq, hnsq]
      push_cast; rfl
    have hcross : (γ θ - w).re * (deriv γ θ).im - (γ θ - w).im * (deriv γ θ).re =
        (R θ) ^ 2 := by
      rw [hsub, hderiv]
      have hid : ∀ (a b : ℝ) (v : ℂ),
          ((a : ℂ) * v).re * (((b : ℂ) + (a : ℂ) * Complex.I) * v).im -
            ((a : ℂ) * v).im * (((b : ℂ) + (a : ℂ) * Complex.I) * v).re =
            a ^ 2 * (v.re ^ 2 + v.im ^ 2) := fun a b v ↦ by simp; ring
      rw [hid, show u.re ^ 2 + u.im ^ 2 = 1 by simpa [Complex.normSq_apply, sq] using hu_nsq,
        mul_one]
    have hRθC : (R θ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hR_ne θ))
    rw [cashBoundaryIntegrand_apply, fresnelKernel_def, hnsq_rev, hcross, hnsq]
    push_cast
    rw [div_self hRθC, mul_one]
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), cashBoundaryIntegrand lam z w γ θ) + 1 =
    daugerStarPotential lam z R
  simp_rw [hpt]
  have hone : (1 : ℂ) = (-1 / (2 * Real.pi : ℂ)) * ∫ _ in (0 : ℝ)..(2 * Real.pi), (-1 : ℂ) := by
    rw [intervalIntegral.integral_const, Complex.real_smul]
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [sub_zero, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [hpiC]
  have hint1 : IntervalIntegrable
      (fun θ : ℝ ↦ Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (R θ : ℂ) ^ 2))
      volume 0 (2 * Real.pi) :=
    (by have := hR.continuous; fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_const_mul]; nth_rw 2 [hone]
  rw [← mul_add, ← intervalIntegral.integral_add hint1 intervalIntegrable_const,
    daugerStarPotential_apply]
  simp [sub_eq_add_neg]

/-- **Concrete non-vacuity instantiation of Cash's line integral (Eq. `(19)`)** on the open
disc `Metric.ball 0 R` (`R > 0`) bounded by `circleMap 0 R`: `fresnelPotential_eq_cashLineIntegral`
applies directly to `circleMap 0 R` at `w = 0`, agreeing with `fresnelPotential_ball`. -/
theorem fresnelPotential_ball_eq_cashLineIntegral {lam z R : ℝ}
    (hlam : lam ≠ 0) (hz : z ≠ 0) (hR : 0 < R) :
    fresnelPotential lam z (Metric.ball 0 R) 0 =
      cashLineIntegral lam z (circleMap 0 R) 0 (2 * Real.pi) 0 +
        geometricShadow (Metric.ball 0 R) 0 ∧
    cashLineIntegral lam z (circleMap 0 R) 0 (2 * Real.pi) 0 +
        geometricShadow (Metric.ball 0 R) 0 =
      1 - Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (R : ℂ) ^ 2) := by
  have hcirc_ac : AbsolutelyContinuousOnInterval (circleMap 0 R) 0 (2 * Real.pi) :=
    TauCeti.absolutelyContinuousOnInterval_circleMap 0 R 0 (2 * Real.pi)
  have hcirc_closed : circleMap 0 R 0 = circleMap 0 R (2 * Real.pi) := by
    simpa using ((periodic_circleMap 0 R) 0).symm
  have hcirc_inj : InjOn (circleMap 0 R) (Set.Ico 0 (2 * Real.pi)) :=
    injOn_circleMap_of_abs_sub_le' hR.ne' (by linarith)
  have hcirc_sign : TauCeti.Contour.jordanSign (circleMap 0 R) 0 (2 * Real.pi) = 1 :=
    TauCeti.Contour.jordanSign_circleMap 0 hR.ne'
  have hcirc_img : circleMap 0 R '' Set.uIcc 0 (2 * Real.pi) = Metric.sphere (0 : ℂ) R := by
    rw [Set.uIcc_of_le Real.two_pi_pos.le]
    apply Set.Subset.antisymm
    · rintro _ ⟨t, _, rfl⟩
      exact circleMap_mem_sphere 0 hR.le t
    · have himg := image_circleMap_Ioc (0 : ℂ) R
      rw [abs_of_pos hR] at himg
      rw [← himg]
      exact Set.image_mono Set.Ioc_subset_Icc_self
  have hcirc_fh : TauCeti.filledHull (circleMap 0 R '' Set.uIcc 0 (2 * Real.pi)) \
      (circleMap 0 R '' Set.uIcc 0 (2 * Real.pi)) = Metric.ball (0 : ℂ) R := by
    rw [hcirc_img, TauCeti.filledHull_sphere 0 hR.le, Metric.closedBall_sdiff_sphere]
  have h0_off : (0 : ℂ) ∉ circleMap 0 R '' Set.uIcc 0 (2 * Real.pi) := by
    rw [hcirc_img, Metric.mem_sphere, dist_self]
    exact hR.ne
  have hcash := fresnelPotential_eq_cashLineIntegral hlam hz Real.two_pi_pos hcirc_ac
    hcirc_closed hcirc_inj hcirc_sign h0_off
  dsimp only at hcash
  rw [hcirc_fh] at hcash
  refine ⟨hcash, ?_⟩
  rw [← hcash]
  exact fresnelPotential_ball hlam hz hR.le 0

end Papers.arxiv_2010_05978
