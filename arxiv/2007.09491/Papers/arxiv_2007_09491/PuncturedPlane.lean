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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2007_09491.Curvature
public import Papers.arxiv_2007_09491.GrauertFunctions
public import Papers.arxiv_2007_09491.Metrics
public import TauCeti.Analysis.Complex.LeviForm

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import PaperLib.Geometry.BoundedSymmetricDomain.KahlerSubmanifold
import TauCeti.Analysis.Complex.Wirtinger.Basic

/-!
# The Grauert Metric on the Punctured Plane `ℂ*` (Section 4, Remark (i))

This module formalizes Section 4, Remark (i) (`main.tex:427–495`) of Gehlawat–Verma
(arXiv:2007.09491v2), showing that in complex dimension `n = 1` the Grauert metric behaves
qualitatively differently from `n ≥ 2`:
- Conformal density `h(z) = 1 + |z|² u(|z|²)²` on `ℂ*` (`tendsto_puncturedPlaneDensity_zero`:
  `h(z) → +∞` as `z → 0`).
- Isometric identification with `grauertMetric 1` on `EuclideanSpace ℂ (Fin 1)` showing
  `K_g(z, X) = K^+_g(z) = K^-_g(z) = puncturedPlaneCurvProfile (‖z‖²)`.
- Explicit curvature profile `f(t) = -P(t) / Q(t)` and rational decompositions `M₁(t)`, `M₂(t)`,
  `M̃₁(t)`, `M̃₂(t)`.
- Exact logarithmic Levi form formula for `∂∂̄ log u(|z|²)` (repairing the omitted `u(t)⁻²` factor
  in `main.tex:480`), strict subharmonicity of `log h` on `ℂ*` via `sinh²(x/2) > (x/2)²`, and
  strict negativity `f(t) < 0` on `(0, ∞)`.
- **Section 4 Claim** (`puncturedPlane_curvature_claim`): `f ≤ 0` on `(0, ∞)`,
  `lim_{t → 0+} f(t) = -4`, and `lim_{t → +∞} f(t) = 0`.

All results are proved under standard Lean axioms.
-/

open Filter Function Set Topology

namespace Papers.arxiv_2007_09491

public section

/-! ### Conformal Density and Curvature Profile on `ℂ*` -/

/-- The punctured complex plane `ℂ* = {z ∈ ℂ | z ≠ 0}`. -/
def puncturedPlane : Set ℂ :=
  {z | z ≠ 0}

/-- Definitional expansion of `puncturedPlane`. -/
theorem puncturedPlane_def : puncturedPlane = {z : ℂ | z ≠ 0} := by
  rfl

/-- Membership characterization for `puncturedPlane`. -/
@[simp] theorem mem_puncturedPlane {z : ℂ} : z ∈ puncturedPlane ↔ z ≠ 0 :=
  Iff.rfl

/-- `puncturedPlane` is open in `ℂ`. -/
theorem isOpen_puncturedPlane : IsOpen puncturedPlane :=
  isOpen_ne

/-- Radial profile `h₀(t) = 1 + t u(t)²` of the 1D Grauert conformal density. -/
noncomputable def puncturedPlaneRadial (t : ℝ) : ℝ :=
  1 + t * (grauertU t) ^ 2

/-- Definitional expansion of `puncturedPlaneRadial`. -/
theorem puncturedPlaneRadial_def (t : ℝ) :
    puncturedPlaneRadial t = 1 + t * (grauertU t) ^ 2 := by
  rfl

/-- Conformal density `h(z) = 1 + ‖z‖² u(‖z‖²)²` of the Grauert metric on `ℂ*`
(`main.tex:429, 435`). -/
noncomputable def puncturedPlaneDensity (z : ℂ) : ℝ :=
  puncturedPlaneRadial (‖z‖ ^ 2)

/-- Definitional expansion of `puncturedPlaneDensity`. -/
theorem puncturedPlaneDensity_def (z : ℂ) :
    puncturedPlaneDensity z = 1 + ‖z‖ ^ 2 * (grauertU (‖z‖ ^ 2)) ^ 2 := by
  rfl

/-- Strict positivity of `puncturedPlaneRadial` on `(0, ∞)`. -/
theorem puncturedPlaneRadial_pos {t : ℝ} (ht : 0 < t) : 0 < puncturedPlaneRadial t := by
  rw [puncturedPlaneRadial_def]
  positivity

/-- Strict positivity of `puncturedPlaneDensity` on `ℂ*`. -/
theorem puncturedPlaneDensity_pos {z : ℂ} (hz : z ≠ 0) : 0 < puncturedPlaneDensity z :=
  puncturedPlaneRadial_pos (sq_pos_of_pos (norm_pos_iff.mpr hz))

/-- Divergence `h(z) → +∞` as `z → 0` in `ℂ*` (`main.tex:435`). -/
theorem tendsto_puncturedPlaneDensity_zero :
    Tendsto puncturedPlaneDensity (𝓝[puncturedPlane] 0) atTop := by
  have hsq : Tendsto (fun z : ℂ ↦ ‖z‖ ^ 2) (𝓝[puncturedPlane] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun z : ℂ ↦ ‖z‖ ^ 2) (𝓝 0) (𝓝 (‖(0 : ℂ)‖ ^ 2)) :=
        (continuous_norm.pow 2).tendsto 0
      simpa using h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hrad : Tendsto puncturedPlaneRadial (𝓝[>] 0) atTop :=
    tendsto_const_nhds (x := (1 : ℝ)).add_atTop tendsto_mul_grauertU_sq_zero
  exact hrad.comp hsq

/-- Numerator `P(t)` of the 1D Grauert curvature profile (`main.tex:438`). -/
noncomputable def puncturedPlaneP (t : ℝ) : ℝ :=
  2 * ((grauertU t) ^ 2 + 2 * t ^ 2 * (deriv grauertU t) ^ 2 +
    2 * t ^ 2 * grauertU t * deriv (deriv grauertU) t +
    2 * t ^ 3 * (grauertU t) ^ 3 * deriv (deriv grauertU) t +
    6 * t * grauertU t * deriv grauertU t +
    2 * t ^ 2 * (grauertU t) ^ 3 * deriv grauertU t -
    2 * t ^ 3 * (grauertU t * deriv grauertU t) ^ 2)

/-- Definitional expansion of `puncturedPlaneP`. -/
theorem puncturedPlaneP_def (t : ℝ) :
    puncturedPlaneP t =
      2 * ((grauertU t) ^ 2 + 2 * t ^ 2 * (deriv grauertU t) ^ 2 +
        2 * t ^ 2 * grauertU t * deriv (deriv grauertU) t +
        2 * t ^ 3 * (grauertU t) ^ 3 * deriv (deriv grauertU) t +
        6 * t * grauertU t * deriv grauertU t +
        2 * t ^ 2 * (grauertU t) ^ 3 * deriv grauertU t -
        2 * t ^ 3 * (grauertU t * deriv grauertU t) ^ 2) := by
  rfl

/-- Denominator `Q(t) = (1 + t u(t)²)³` of the 1D Grauert curvature profile (`main.tex:440`). -/
noncomputable def puncturedPlaneQ (t : ℝ) : ℝ :=
  (1 + t * (grauertU t) ^ 2) ^ 3

/-- Definitional expansion of `puncturedPlaneQ`. -/
theorem puncturedPlaneQ_def (t : ℝ) :
    puncturedPlaneQ t = (1 + t * (grauertU t) ^ 2) ^ 3 := by
  rfl

/-- 1D Grauert curvature profile `f(t) = -P(t) / Q(t)` (`main.tex:436`). -/
noncomputable def puncturedPlaneCurvProfile (t : ℝ) : ℝ :=
  -puncturedPlaneP t / puncturedPlaneQ t

/-- Definitional expansion of `puncturedPlaneCurvProfile`. -/
theorem puncturedPlaneCurvProfile_def (t : ℝ) :
    puncturedPlaneCurvProfile t = -puncturedPlaneP t / puncturedPlaneQ t := by
  rfl

private lemma hasDerivAt_puncturedPlaneRadial {t : ℝ} (ht : 0 < t) :
    HasDerivAt puncturedPlaneRadial
      ((grauertU t) ^ 2 + 2 * t * grauertU t * deriv grauertU t) t := by
  have hu : HasDerivAt grauertU (deriv grauertU t) t :=
    (hasDerivAt_grauertU_integral ht).deriv ▸ hasDerivAt_grauertU_integral ht
  have hu2 : HasDerivAt (fun s : ℝ ↦ (grauertU s) ^ 2) (2 * grauertU t * deriv grauertU t) t :=
    (hu.pow 2).congr_deriv (by ring)
  have hmul := (hasDerivAt_id t).mul hu2
  have hadd := (hasDerivAt_const t (1 : ℝ)).fun_add hmul
  exact hadd.congr_deriv (by dsimp only [id_eq]; ring)

private lemma deriv_deriv_puncturedPlaneRadial {t : ℝ} (ht : 0 < t) :
    deriv (deriv puncturedPlaneRadial) t =
      4 * grauertU t * deriv grauertU t + 2 * t * (deriv grauertU t) ^ 2 +
        2 * t * grauertU t * deriv (deriv grauertU) t := by
  have hu : HasDerivAt grauertU (deriv grauertU t) t :=
    (hasDerivAt_grauertU_integral ht).deriv ▸ hasDerivAt_grauertU_integral ht
  have hdu : HasDerivAt (deriv grauertU) (deriv (deriv grauertU) t) t :=
    (hasDerivAt_deriv_grauertU_integral ht).deriv ▸ hasDerivAt_deriv_grauertU_integral ht
  have hu2 : HasDerivAt (fun s : ℝ ↦ (grauertU s) ^ 2) (2 * grauertU t * deriv grauertU t) t :=
    (hu.pow 2).congr_deriv (by ring)
  have hprod1 : HasDerivAt (fun s : ℝ ↦ 2 * s * grauertU s)
      (2 * grauertU t + 2 * t * deriv grauertU t) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    exact (hlin.mul hu).congr_deriv (by ring)
  have hprod2 := hprod1.mul hdu
  have hsum : HasDerivAt (fun s : ℝ ↦ (grauertU s) ^ 2 + 2 * s * grauertU s * deriv grauertU s)
      (2 * grauertU t * deriv grauertU t +
        ((2 * grauertU t + 2 * t * deriv grauertU t) * deriv grauertU t +
          2 * t * grauertU t * deriv (deriv grauertU) t)) t := hu2.fun_add hprod2
  have hev : deriv puncturedPlaneRadial =ᶠ[𝓝 t]
      fun s : ℝ ↦ (grauertU s) ^ 2 + 2 * s * grauertU s * deriv grauertU s := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact (hasDerivAt_puncturedPlaneRadial hs).deriv
  rw [hev.deriv_eq, hsum.deriv]
  ring

/-- `puncturedPlaneRadial` is smooth on `(0, ∞)`. -/
theorem contDiffOn_puncturedPlaneRadial : ContDiffOn ℝ ⊤ puncturedPlaneRadial (Ioi 0) :=
  contDiffOn_const.add (contDiffOn_id.mul (contDiffOn_grauertU.pow 2))

/-- For `z ∈ ℂ*`, the conformal Gaussian curvature of `puncturedPlaneDensity` at `z` equals
`puncturedPlaneCurvProfile (‖z‖²)` (`main.tex:436–440`). -/
theorem conformalGaussianCurvature_puncturedPlaneDensity {z : ℂ} (hz : z ≠ 0) :
    conformalGaussianCurvature puncturedPlaneDensity z =
      puncturedPlaneCurvProfile (‖z‖ ^ 2) := by
  have ht : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hF : ContDiffAt ℝ 2 puncturedPlaneRadial (‖z‖ ^ 2) :=
    (contDiffOn_puncturedPlaneRadial.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le le_top
  change conformalGaussianCurvature (fun w : ℂ ↦ puncturedPlaneRadial (‖w‖ ^ 2)) z = _
  rw [conformalGaussianCurvature_radial hF, (hasDerivAt_puncturedPlaneRadial ht).deriv,
    deriv_deriv_puncturedPlaneRadial ht, puncturedPlaneRadial_def, puncturedPlaneCurvProfile_def,
    puncturedPlaneP_def, puncturedPlaneQ_def]
  ring

/-! ### Isometric Bridge Between `ℂ*` and `grauertMetric 1` on `EuclideanSpace ℂ (Fin 1)` -/

/-- Canonical complex linear isometry `ℂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 1)`. -/
noncomputable def complexToEuclideanOne : ℂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 1) where
  toFun c := WithLp.toLp 2 (fun _ : Fin 1 ↦ c)
  invFun z := z 0
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv _ := rfl
  right_inv z := by
    ext i
    fin_cases i
    rfl
  norm_map' c := by
    have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ c)‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Evaluation of `complexToEuclideanOne` at coordinate `0`. -/
@[simp] theorem complexToEuclideanOne_apply_zero (c : ℂ) :
    complexToEuclideanOne c 0 = c := by
  rfl

/-- Inverse of `complexToEuclideanOne` evaluates coordinate `0`. -/
@[simp] theorem complexToEuclideanOne_symm_apply (z : EuclideanSpace ℂ (Fin 1)) :
    complexToEuclideanOne.symm z = z 0 := by
  rfl

/-- On `(ℂ¹)*`, the holomorphic sectional curvature of `grauertMetric 1` in any nonzero direction
`X` equals `puncturedPlaneCurvProfile (‖z‖²)`. -/
theorem holomorphicSectionalCurvature_grauertMetric_one {z X : EuclideanSpace ℂ (Fin 1)}
    (hz : z ≠ 0) (hX : X ≠ 0) :
    holomorphicSectionalCurvature (grauertMetric 1) z X =
      puncturedPlaneCurvProfile (‖z‖ ^ 2) := by
  let e := complexToEuclideanOne
  let z₀ : ℂ := e.symm z
  have hz₀ : z₀ ≠ 0 := fun h0 ↦ hz (by
    ext i
    fin_cases i
    exact h0)
  have he_z₀ : e z₀ = z := e.apply_symm_apply z
  have hX_eq : X = (X 0) • e 1 := by
    ext i
    fin_cases i
    simp [e]
  have hX0 : X 0 ≠ 0 := fun h0 ↦ hX (by rw [hX_eq, h0, zero_smul])
  rw [hX_eq, holomorphicSectionalCurvature_smul (grauertMetric 1) z (e 1) hX0]
  let g₁ : ℂ → ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ := fun w ↦ TauCeti.leviForm (grauertPotential 1 ∘ e) w
  have hg₂ := isKahlerPotentialMetricOn_grauertMetric 1
  have he_maps : MapsTo (e : ℂ → EuclideanSpace ℂ (Fin 1)) puncturedPlane (puncturedSpace 1) :=
    fun w hw h0 ↦ hw (e.injective (by simpa using h0))
  have he_symm_maps : MapsTo (e.symm : EuclideanSpace ℂ (Fin 1) → ℂ)
      (puncturedSpace 1) puncturedPlane :=
    fun w hw h0 ↦ hw (e.symm.injective (by simpa using h0))
  have he_bihol : Complex.IsBiholomorphicOn (e : ℂ → EuclideanSpace ℂ (Fin 1))
      puncturedPlane (puncturedSpace 1) :=
    Complex.IsBiholomorphicOn.of_inv
      e.toContinuousLinearEquiv.toContinuousLinearMap.differentiable.differentiableOn
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiable.differentiableOn
      he_maps he_symm_maps (fun w _ ↦ e.symm_apply_apply w) (fun w _ ↦ e.apply_symm_apply w)
  have he_fd (w : ℂ) : fderiv ℂ (e : ℂ → EuclideanSpace ℂ (Fin 1)) w =
      e.toContinuousLinearEquiv.toContinuousLinearMap :=
    e.toContinuousLinearEquiv.toContinuousLinearMap.fderiv
  have hg₁_apply (w : ℂ) (hw : w ∈ puncturedPlane) (u v : ℂ) :
      g₁ w u v = grauertMetric 1 (e w) (e u) (e v) := by
    have hΦ_c2 : ContDiffAt ℝ 2 (grauertPotential 1) (e w) :=
      ((Complex.isKahlerPotentialMetricOn_iff.mp hg₂).2.1.contDiffAt
        ((isOpen_puncturedSpace 1).mem_nhds (he_maps hw))).of_le (by norm_num)
    have he_c2 : ContDiffAt ℂ 2 (e : ℂ → EuclideanSpace ℂ (Fin 1)) w :=
      e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt
    change TauCeti.leviForm (grauertPotential 1 ∘ e) w u v = _
    rw [TauCeti.leviForm_comp_apply hΦ_c2 he_c2 u v, he_fd w, ← grauertMetric_def]
    rfl
  have hg₁ : Complex.IsKahlerPotentialMetricOn (grauertPotential 1 ∘ e) g₁ puncturedPlane := by
    refine Complex.isKahlerPotentialMetricOn_iff.mpr
      ⟨isOpen_puncturedPlane,
        (Complex.isKahlerPotentialMetricOn_iff.mp hg₂).2.1.comp
          (e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.restrict_scalars ℝ).contDiffOn
          he_maps,
        fun _ _ ↦ rfl, fun w hw v hv ↦ ?_⟩
    rw [hg₁_apply w hw v v]
    exact grauertMetric_re_pos (he_maps hw) (fun h0 ↦ hv (e.injective (by simpa using h0)))
  have hiso : Complex.IsHolomorphicIsometryOn g₁ (grauertMetric 1) puncturedPlane
      (puncturedSpace 1) e :=
    Complex.isHolomorphicIsometryOn_iff.mpr
      ⟨he_maps,
        e.toContinuousLinearEquiv.toContinuousLinearMap.differentiable.differentiableOn,
        fun w hw u v ↦ by rw [he_fd w, hg₁_apply w hw u v]; rfl⟩
  have hbis := he_bihol.kahlerBisectionalCurvature_eq hg₁ hg₂ hiso hz₀ 1 1
  rw [he_fd z₀] at hbis
  change Complex.kahlerBisectionalCurvature (grauertMetric 1) (e z₀) (e 1) (e 1) =
    Complex.kahlerBisectionalCurvature g₁ z₀ 1 1 at hbis
  have hh_eq : ∀ ζ ∈ puncturedPlane, puncturedPlaneDensity ζ = (g₁ ζ 1 1).re := by
    intro ζ hζ
    rw [hg₁_apply ζ hζ 1 1, grauertMetric_one_re_self (he_maps hζ) (e 1), e.norm_map, e.norm_map,
      norm_one, one_pow, mul_one, puncturedPlaneDensity_def]
  rw [← he_z₀, holomorphicSectionalCurvature_def, hbis, ← hg₁_apply z₀ hz₀ 1 1,
    ← hh_eq z₀ hz₀,
    ← conformalGaussianCurvature_eq_kahlerBisectionalCurvature hg₁ hz₀ hh_eq,
    conformalGaussianCurvature_puncturedPlaneDensity hz₀, e.norm_map z₀]

/-- On `(ℂ¹)*`, `K^+_g(z) = puncturedPlaneCurvProfile (‖z‖²)`. -/
theorem maxHolomorphicSectionalCurvature_grauertMetric_one {z : EuclideanSpace ℂ (Fin 1)}
    (hz : z ≠ 0) :
    maxHolomorphicSectionalCurvature (grauertMetric 1) z =
      puncturedPlaneCurvProfile (‖z‖ ^ 2) := by
  rw [maxHolomorphicSectionalCurvature_def]
  have himg : (fun X ↦ holomorphicSectionalCurvature (grauertMetric 1) z X) ''
      {X : EuclideanSpace ℂ (Fin 1) | X ≠ 0} = {puncturedPlaneCurvProfile (‖z‖ ^ 2)} := by
    ext y
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact mem_singleton_iff.mpr (holomorphicSectionalCurvature_grauertMetric_one hz hX)
    · intro hy
      rw [mem_singleton_iff] at hy
      subst hy
      have he1 : complexToEuclideanOne 1 ≠ 0 := fun h0 ↦ by
        have h1 : complexToEuclideanOne 1 0 = 0 := by rw [h0]; rfl
        exact one_ne_zero h1
      exact ⟨complexToEuclideanOne 1, he1, holomorphicSectionalCurvature_grauertMetric_one hz he1⟩
  rw [himg, csSup_singleton]

/-- On `(ℂ¹)*`, `K^-_g(z) = puncturedPlaneCurvProfile (‖z‖²)`. -/
theorem minHolomorphicSectionalCurvature_grauertMetric_one {z : EuclideanSpace ℂ (Fin 1)}
    (hz : z ≠ 0) :
    minHolomorphicSectionalCurvature (grauertMetric 1) z =
      puncturedPlaneCurvProfile (‖z‖ ^ 2) := by
  rw [minHolomorphicSectionalCurvature_def]
  have himg : (fun X ↦ holomorphicSectionalCurvature (grauertMetric 1) z X) ''
      {X : EuclideanSpace ℂ (Fin 1) | X ≠ 0} = {puncturedPlaneCurvProfile (‖z‖ ^ 2)} := by
    ext y
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact mem_singleton_iff.mpr (holomorphicSectionalCurvature_grauertMetric_one hz hX)
    · intro hy
      rw [mem_singleton_iff] at hy
      subst hy
      have he1 : complexToEuclideanOne 1 ≠ 0 := fun h0 ↦ by
        have h1 : complexToEuclideanOne 1 0 = 0 := by rw [h0]; rfl
        exact one_ne_zero h1
      exact ⟨complexToEuclideanOne 1, he1, holomorphicSectionalCurvature_grauertMetric_one hz he1⟩
  rw [himg, csInf_singleton]

/-! ### Rational Decompositions `M₁`, `M₂`, `M̃₁`, `M̃₂` (`main.tex:448–460`) -/

/-- First numerator component `M₁(t) = 2 t³ u³ u'' + 2 t² u³ u' - 2 t³ u² (u')²`
(`main.tex:450`). -/
noncomputable def puncturedPlaneM1 (t : ℝ) : ℝ :=
  2 * t ^ 3 * (grauertU t) ^ 3 * deriv (deriv grauertU) t +
    2 * t ^ 2 * (grauertU t) ^ 3 * deriv grauertU t -
    2 * t ^ 3 * (grauertU t) ^ 2 * (deriv grauertU t) ^ 2

/-- Definitional expansion of `puncturedPlaneM1`. -/
theorem puncturedPlaneM1_def (t : ℝ) :
    puncturedPlaneM1 t =
      2 * t ^ 3 * (grauertU t) ^ 3 * deriv (deriv grauertU) t +
        2 * t ^ 2 * (grauertU t) ^ 3 * deriv grauertU t -
        2 * t ^ 3 * (grauertU t) ^ 2 * (deriv grauertU t) ^ 2 := by
  rfl

/-- Second numerator component `M₂(t) = u² + 2 t² (u')² + 2 t² u u'' + 6 t u u'`
(`main.tex:450`). -/
noncomputable def puncturedPlaneM2 (t : ℝ) : ℝ :=
  (grauertU t) ^ 2 + 2 * t ^ 2 * (deriv grauertU t) ^ 2 +
    2 * t ^ 2 * grauertU t * deriv (deriv grauertU) t +
    6 * t * grauertU t * deriv grauertU t

/-- Definitional expansion of `puncturedPlaneM2`. -/
theorem puncturedPlaneM2_def (t : ℝ) :
    puncturedPlaneM2 t =
      (grauertU t) ^ 2 + 2 * t ^ 2 * (deriv grauertU t) ^ 2 +
        2 * t ^ 2 * grauertU t * deriv (deriv grauertU) t +
        6 * t * grauertU t * deriv grauertU t := by
  rfl

/-- Decomposition `P(t) = 2 (M₁(t) + M₂(t))` (`main.tex:448`). -/
theorem puncturedPlaneP_eq_two_mul_add (t : ℝ) :
    puncturedPlaneP t = 2 * (puncturedPlaneM1 t + puncturedPlaneM2 t) := by
  rw [puncturedPlaneP_def, puncturedPlaneM1_def, puncturedPlaneM2_def]
  ring

/-- Auxiliary numerator `M̃₁(t) = (t - 1)² - t (log t)²` (`main.tex:458`). -/
noncomputable def puncturedPlaneTildeM1 (t : ℝ) : ℝ :=
  (t - 1) ^ 2 - t * (Real.log t) ^ 2

/-- Definitional expansion of `puncturedPlaneTildeM1`. -/
theorem puncturedPlaneTildeM1_def (t : ℝ) :
    puncturedPlaneTildeM1 t = (t - 1) ^ 2 - t * (Real.log t) ^ 2 := by
  rfl

/-- Auxiliary numerator `M̃₂(t)` (`main.tex:459`). -/
noncomputable def puncturedPlaneTildeM2 (t : ℝ) : ℝ :=
  (t - 1) ^ 2 * (Real.log t) ^ 2 + 2 * (Real.log t) ^ 2 + 6 * (t - 1) ^ 2 -
    8 * (t - 1) * Real.log t + 2 * (t - 1) * (Real.log t) ^ 2 -
    4 * (t - 1) ^ 2 * Real.log t

/-- Definitional expansion of `puncturedPlaneTildeM2`. -/
theorem puncturedPlaneTildeM2_def (t : ℝ) :
    puncturedPlaneTildeM2 t =
      (t - 1) ^ 2 * (Real.log t) ^ 2 + 2 * (Real.log t) ^ 2 + 6 * (t - 1) ^ 2 -
        8 * (t - 1) * Real.log t + 2 * (t - 1) * (Real.log t) ^ 2 -
        4 * (t - 1) ^ 2 * Real.log t := by
  rfl

/-- Rational formula `M₁(t) = 2 t³ (t - 1)² M̃₁(t) / (t log t)⁶` for `t > 0`, `t ≠ 1`
(`main.tex:454`). -/
theorem puncturedPlaneM1_of_ne_one {t : ℝ} (ht : 0 < t) (h1 : t ≠ 1) :
    puncturedPlaneM1 t =
      2 * t ^ 3 * (t - 1) ^ 2 * puncturedPlaneTildeM1 t / (t * Real.log t) ^ 6 := by
  have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ht h1
  rw [puncturedPlaneM1_def, puncturedPlaneTildeM1_def, grauertU_of_ne_one h1,
    deriv_grauertU_of_ne_one ht h1, deriv_deriv_grauertU_of_ne_one ht h1]
  field_simp [ht.ne', hlog]
  ring

/-- Rational formula `M₂(t) = M̃₂(t) / (t² (log t)⁴)` for `t > 0`, `t ≠ 1`
(`main.tex:454`). -/
theorem puncturedPlaneM2_of_ne_one {t : ℝ} (ht : 0 < t) (h1 : t ≠ 1) :
    puncturedPlaneM2 t = puncturedPlaneTildeM2 t / (t ^ 2 * (Real.log t) ^ 4) := by
  have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ht h1
  rw [puncturedPlaneM2_def, puncturedPlaneTildeM2_def, grauertU_of_ne_one h1,
    deriv_grauertU_of_ne_one ht h1, deriv_deriv_grauertU_of_ne_one ht h1]
  field_simp [ht.ne', hlog]
  ring

/-! ### Logarithmic Levi Form of `grauertU` and Subharmonicity of `log h` (`main.tex:477–491`) -/

/-- Exact Levi form formula `∂∂̄ log u(|z|²) = u⁻² (u u' + |z|² (u u'' - (u')²))` on `ℂ*`
(`main.tex:479`). -/
theorem re_leviForm_log_grauertU {z : ℂ} (hz : z ≠ 0) :
    let t := ‖z‖ ^ 2
    (TauCeti.leviForm (fun w : ℂ ↦ Real.log (grauertU (‖w‖ ^ 2))) z 1 1).re =
      (grauertU t)⁻¹ ^ 2 *
        (grauertU t * deriv grauertU t +
          t * (grauertU t * deriv (deriv grauertU) t - (deriv grauertU t) ^ 2)) := by
  intro t
  have ht : 0 < t := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hu_pos : 0 < grauertU t := grauertU_pos ht
  let F : ℝ → ℝ := fun s ↦ Real.log (grauertU s)
  have hF_c2 : ContDiffAt ℝ 2 F t :=
    (Real.contDiffAt_log.mpr hu_pos.ne').comp t
      ((contDiffOn_grauertU.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le le_top)
  have hdF : deriv F =ᶠ[𝓝 t] deriv grauertU / grauertU := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    have hus : HasDerivAt grauertU (deriv grauertU s) s :=
      (hasDerivAt_grauertU_integral hs).deriv ▸ hasDerivAt_grauertU_integral hs
    exact (hus.log (grauertU_pos hs).ne').deriv
  have hdF_t : deriv F t = deriv grauertU t / grauertU t := hdF.eq_of_nhds
  have hd2F : deriv (deriv F) t =
      (grauertU t * deriv (deriv grauertU) t - (deriv grauertU t) ^ 2) / (grauertU t) ^ 2 := by
    have hu : HasDerivAt grauertU (deriv grauertU t) t :=
      (hasDerivAt_grauertU_integral ht).deriv ▸ hasDerivAt_grauertU_integral ht
    have hdu : HasDerivAt (deriv grauertU) (deriv (deriv grauertU) t) t :=
      (hasDerivAt_deriv_grauertU_integral ht).deriv ▸ hasDerivAt_deriv_grauertU_integral ht
    have hq := hdu.div hu hu_pos.ne'
    rw [hdF.deriv_eq, hq.deriv]
    field_simp [hu_pos.ne']
  change (TauCeti.leviForm (fun w : ℂ ↦ F (‖w‖ ^ 2)) z 1 1).re = _
  rw [re_leviForm_radial hF_c2, show ‖z‖ ^ 2 = t from rfl, hdF_t, hd2F]
  field_simp [hu_pos.ne']

/-- Repaired explicit rational formula for `∂∂̄ log u(|z|²)` when `|z| ≠ 1` (`main.tex:480`,
including the factor `u(t)⁻² = t² (log t)² / (t - 1)²`). -/
theorem re_leviForm_log_grauertU_of_norm_ne_one {z : ℂ} (hz : z ≠ 0) (h1 : ‖z‖ ≠ 1) :
    let t := ‖z‖ ^ 2
    (TauCeti.leviForm (fun w : ℂ ↦ Real.log (grauertU (‖w‖ ^ 2))) z 1 1).re =
      ((t - 1) ^ 2 - t * (Real.log t) ^ 2) / (t * (Real.log t) ^ 2 * (t - 1) ^ 2) := by
  intro t
  have ht : 0 < t := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have ht1 : t ≠ 1 := fun h ↦ h1 ((sq_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg z]))
  have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ht ht1
  have hsub : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
  have hlev := re_leviForm_log_grauertU hz
  dsimp only at hlev
  rw [hlev, show ‖z‖ ^ 2 = t from rfl, grauertU_of_ne_one ht1, deriv_grauertU_of_ne_one ht ht1,
    deriv_deriv_grauertU_of_ne_one ht ht1]
  field_simp [ht.ne', hlog, hsub]
  ring

/-- Value of `∂∂̄ log u(|z|²)` on the unit circle `‖z‖ = 1`: equals `1 / 12` (`main.tex:490`). -/
theorem re_leviForm_log_grauertU_of_norm_eq_one {z : ℂ} (h1 : ‖z‖ = 1) :
    (TauCeti.leviForm (fun w : ℂ ↦ Real.log (grauertU (‖w‖ ^ 2))) z 1 1).re = 1 / 12 := by
  have hz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [h1]; exact one_ne_zero)
  have ht : ‖z‖ ^ 2 = 1 := by rw [h1, one_pow]
  have hlev := re_leviForm_log_grauertU hz
  dsimp only at hlev
  rw [hlev, ht, grauertU_one, deriv_grauertU_one, deriv_deriv_grauertU_one]
  norm_num

/-- Strict hyperbolic-sine bound `y < sinh y` for `0 < y`, giving `sinh²(x/2) > (x/2)²` for `x ≠ 0`
(`main.tex:490`). -/
theorem sq_half_lt_sq_sinh_half {x : ℝ} (hx : x ≠ 0) :
    (x / 2) ^ 2 < (Real.sinh (x / 2)) ^ 2 := by
  have hpos_case : ∀ y : ℝ, 0 < y → y < Real.sinh y := by
    intro y hy
    have hcont : ContinuousOn (fun s : ℝ ↦ Real.sinh s - s) (Icc 0 y) :=
      (Real.continuous_sinh.sub continuous_id).continuousOn
    have hdiff : ∀ s ∈ Ioo 0 y, HasDerivAt (fun r : ℝ ↦ Real.sinh r - r) (Real.cosh s - 1) s :=
      fun s _ ↦ (Real.hasDerivAt_sinh s).fun_sub (hasDerivAt_id s)
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ Real.sinh s - s)
      (fun s : ℝ ↦ Real.cosh s - 1) hy hcont hdiff
    have hcosh_gt : 1 < Real.cosh c := by
      rw [Real.cosh_eq]
      have hexp_gt : 1 < Real.exp c := Real.one_lt_exp_iff.mpr hc.1
      have hsq : 0 < (Real.exp c - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hexp_gt)
      have hexp_pos : 0 < Real.exp c := Real.exp_pos c
      rw [Real.exp_neg c]
      have hdiv : 2 * Real.exp c < (Real.exp c) ^ 2 + 1 := by nlinarith
      have h1 : 1 < ((Real.exp c) ^ 2 + 1) / (2 * Real.exp c) :=
        (lt_div_iff₀ (by positivity)).mpr (by linarith)
      convert h1 using 1
      field_simp [hexp_pos.ne']
    have hsl : 0 < (Real.sinh y - y - (Real.sinh 0 - 0)) / (y - 0) := by
      rw [← hmv]
      linarith
    rw [Real.sinh_zero, sub_self, sub_zero, sub_zero, div_pos_iff_of_pos_right hy] at hsl
    linarith
  have hy_pos : 0 < |x / 2| := abs_pos.mpr (div_ne_zero hx two_ne_zero)
  have hlt := hpos_case |x / 2| hy_pos
  have hsinh_pos : 0 < Real.sinh |x / 2| := lt_trans hy_pos hlt
  have hsinh_sq : (Real.sinh (x / 2)) ^ 2 = (Real.sinh |x / 2|) ^ 2 := by
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · have hh : x / 2 < 0 := by linarith
      rw [abs_of_neg hh, Real.sinh_neg]
      ring
    · have hh : 0 < x / 2 := by linarith
      rw [abs_of_pos hh]
  rw [← sq_abs (x / 2), hsinh_sq]
  nlinarith

/-- Strict positivity `0 < (t - 1)² - t (log t)²` (`M̃₁(t) > 0`) for all `t > 0`, `t ≠ 1`
(`main.tex:484–490`). -/
theorem puncturedPlaneTildeM1_pos {t : ℝ} (ht : 0 < t) (h1 : t ≠ 1) :
    0 < puncturedPlaneTildeM1 t := by
  rw [puncturedPlaneTildeM1_def]
  let x : ℝ := Real.log t
  have hx : x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ht h1
  have hexp : Real.exp x = t := Real.exp_log ht
  have hid : (t - 1) ^ 2 - t * x ^ 2 =
      4 * t * ((Real.sinh (x / 2)) ^ 2 - (x / 2) ^ 2) := by
    rw [Real.sinh_eq, ← hexp]
    have hmul : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsq : Real.exp (x / 2) ^ 2 = Real.exp x := by
      rw [sq, ← Real.exp_add, add_halves]
    have hnsq : Real.exp (-(x / 2)) ^ 2 = (Real.exp x)⁻¹ := by
      rw [sq, ← Real.exp_add, ← Real.exp_neg]
      ring_nf
    have hexp_ne : Real.exp x ≠ 0 := Real.exp_ne_zero x
    have expand1 : (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 =
        Real.exp x - 2 + (Real.exp x)⁻¹ := by
      calc (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2
          = Real.exp (x / 2) ^ 2 - 2 * (Real.exp (x / 2) * Real.exp (-(x / 2))) +
              Real.exp (-(x / 2)) ^ 2 := by ring
        _ = Real.exp x - 2 + (Real.exp x)⁻¹ := by rw [hsq, hmul, hnsq]; ring
    rw [div_pow, expand1]
    field_simp [hexp_ne]
    ring
  rw [hid]
  have hsinh := sq_half_lt_sq_sinh_half hx
  nlinarith

/-- Strict subharmonicity of `log (grauertU (‖z‖²))` on `ℂ*` (`main.tex:477–490`). -/
theorem re_leviForm_log_grauertU_pos {z : ℂ} (hz : z ≠ 0) :
    0 < (TauCeti.leviForm (fun w : ℂ ↦ Real.log (grauertU (‖w‖ ^ 2))) z 1 1).re := by
  by_cases h1 : ‖z‖ = 1
  · rw [re_leviForm_log_grauertU_of_norm_eq_one h1]
    norm_num
  · rw [re_leviForm_log_grauertU_of_norm_ne_one hz h1]
    have ht : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    have ht1 : ‖z‖ ^ 2 ≠ 1 := fun h ↦ h1
      ((sq_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg z]))
    have hlog : Real.log (‖z‖ ^ 2) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ht ht1
    have hsub : ‖z‖ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr ht1
    have hnum : 0 < (‖z‖ ^ 2 - 1) ^ 2 - ‖z‖ ^ 2 * (Real.log (‖z‖ ^ 2)) ^ 2 :=
      puncturedPlaneTildeM1_pos ht ht1
    have hden : 0 < ‖z‖ ^ 2 * (Real.log (‖z‖ ^ 2)) ^ 2 * (‖z‖ ^ 2 - 1) ^ 2 := by positivity
    exact div_pos hnum hden

/-- Strict subharmonicity of `log (puncturedPlaneDensity z)` on `ℂ*` (`main.tex:477`). -/
theorem re_leviForm_log_puncturedPlaneDensity_pos {z : ℂ} (hz : z ≠ 0) :
    0 < (TauCeti.leviForm (fun w : ℂ ↦ Real.log (puncturedPlaneDensity w)) z 1 1).re := by
  let ψ : ℂ → ℝ := fun w ↦ Real.log (‖w‖ ^ 2) + 2 * Real.log (grauertU (‖w‖ ^ 2))
  let α : ℝ → ℝ := fun s ↦ Real.log (1 + Real.exp s)
  have hα_c2 : ContDiff ℝ ⊤ α := by
    refine (contDiff_const.add Real.contDiff_exp).log fun s ↦ ?_
    have : 0 < Real.exp s := Real.exp_pos s
    linarith
  have hdα (s : ℝ) : HasDerivAt α (Real.exp s / (1 + Real.exp s)) s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 + Real.exp r) (Real.exp s) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_add (Real.hasDerivAt_exp s)
    exact h1.log (by linarith [Real.exp_pos s])
  have hd2α_nonneg (s : ℝ) : 0 ≤ iteratedDeriv 2 α s := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv α = fun r : ℝ ↦ Real.exp r / (1 + Real.exp r) :=
      funext fun r ↦ (hdα r).deriv
    rw [hev]
    have hden : 1 + Real.exp s ≠ 0 := by linarith [Real.exp_pos s]
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 + Real.exp r) (Real.exp s) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_add (Real.hasDerivAt_exp s)
    have hq : HasDerivAt (fun r : ℝ ↦ Real.exp r / (1 + Real.exp r))
        ((Real.exp s * (1 + Real.exp s) - Real.exp s * Real.exp s) / (1 + Real.exp s) ^ 2) s :=
      (Real.hasDerivAt_exp s).div h1 hden
    rw [hq.deriv]
    have hnum : Real.exp s * (1 + Real.exp s) - Real.exp s * Real.exp s = Real.exp s := by ring
    rw [hnum]
    positivity
  have hnsq_c2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) z :=
    (contDiff_norm_sq ℝ (n := 2)).contDiffAt
  have hlog_norm_c2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log (‖w‖ ^ 2)) z := by
    have ht : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
    have hlog2 : ContDiffAt ℝ 2 Real.log (‖z‖ ^ 2) := Real.contDiffAt_log.mpr ht
    exact hlog2.comp z hnsq_c2
  have hlog_norm_lev : (TauCeti.leviForm (fun w : ℂ ↦ Real.log (‖w‖ ^ 2)) z 1 1).re = 0 := by
    have ht : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    rw [re_leviForm_radial (Real.contDiffAt_log.mpr ht.ne'), Real.deriv_log]
    have hd2 : deriv (deriv Real.log) (‖z‖ ^ 2) = -((‖z‖ ^ 2) ^ 2)⁻¹ := by
      have hev : deriv Real.log =ᶠ[𝓝 (‖z‖ ^ 2)] fun s : ℝ ↦ s⁻¹ :=
        Eventually.of_forall Real.deriv_log
      rw [hev.deriv_eq, (hasDerivAt_inv ht.ne').deriv]
    rw [hd2]
    field_simp [ht.ne']
    ring
  have hlog_u_c2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log (grauertU (‖w‖ ^ 2))) z := by
    have ht : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    have hu2 : ContDiffAt ℝ 2 grauertU (‖z‖ ^ 2) :=
      (contDiffOn_grauertU.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le le_top
    have hlog2 : ContDiffAt ℝ 2 Real.log (grauertU (‖z‖ ^ 2)) :=
      Real.contDiffAt_log.mpr (grauertU_pos ht).ne'
    exact hlog2.comp z (hu2.comp z hnsq_c2)
  have hψ_c2 : ContDiffAt ℝ 2 ψ z := hlog_norm_c2.add (contDiffAt_const.mul hlog_u_c2)
  have hψ_lev_pos : 0 < (TauCeti.leviForm ψ z 1 1).re := by
    have hsmul : ContDiffAt ℝ 2 ((2 : ℝ) • fun w : ℂ ↦ Real.log (grauertU (‖w‖ ^ 2))) z :=
      contDiffAt_const.mul hlog_u_c2
    change 0 < (TauCeti.leviForm
      ((fun w : ℂ ↦ Real.log (‖w‖ ^ 2)) +
        (2 : ℝ) • fun w : ℂ ↦ Real.log (grauertU (‖w‖ ^ 2))) z 1 1).re
    rw [TauCeti.leviForm_add hlog_norm_c2 hsmul, TauCeti.leviForm_smul, LinearMap.add_apply,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
      Complex.add_re, hlog_norm_lev, zero_add, Complex.re_ofReal_mul]
    linarith [re_leviForm_log_grauertU_pos hz]
  have hev_eq : (fun w : ℂ ↦ Real.log (puncturedPlaneDensity w)) =ᶠ[𝓝 z] α ∘ ψ := by
    filter_upwards [isOpen_puncturedPlane.mem_nhds hz] with w hw
    have htw : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
    have huw : 0 < grauertU (‖w‖ ^ 2) := grauertU_pos htw
    dsimp only [Function.comp_apply, α, ψ]
    have h2log : 2 * Real.log (grauertU (‖w‖ ^ 2)) =
        Real.log (grauertU (‖w‖ ^ 2)) + Real.log (grauertU (‖w‖ ^ 2)) := two_mul _
    rw [Real.exp_add, Real.exp_log htw, h2log, Real.exp_add, Real.exp_log huw, ← sq,
      puncturedPlaneDensity_def]
  rw [TauCeti.leviForm_congr_of_eventuallyEq hev_eq]
  have hle := TauCeti.le_re_leviForm_scalar_comp_apply_self
    (hα_c2.contDiffAt.of_le le_top) hψ_c2 (hd2α_nonneg (ψ z)) 1
  have hdα_pos : 0 < deriv α (ψ z) := by
    rw [(hdα (ψ z)).deriv]
    have : 0 < Real.exp (ψ z) := Real.exp_pos (ψ z)
    positivity
  exact lt_of_lt_of_le (mul_pos hdα_pos hψ_lev_pos) hle

/-- Strict negativity `puncturedPlaneCurvProfile t < 0` on all of `(0, ∞)`. -/
theorem puncturedPlaneCurvProfile_neg {t : ℝ} (ht : 0 < t) :
    puncturedPlaneCurvProfile t < 0 := by
  let z : ℂ := ((Real.sqrt t : ℝ) : ℂ)
  have hz_norm_sq : ‖z‖ ^ 2 = t := by
    simp [z, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg t), Real.sq_sqrt ht.le]
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at hz_norm_sq
    linarith
  have hd_c2 : ContDiffAt ℝ 2 puncturedPlaneDensity z := by
    have hrad : ContDiffAt ℝ 2 puncturedPlaneRadial (‖z‖ ^ 2) :=
      (contDiffOn_puncturedPlaneRadial.contDiffAt
        (isOpen_Ioi.mem_nhds (hz_norm_sq ▸ ht))).of_le le_top
    exact hrad.comp z (contDiff_norm_sq ℝ (n := 2)).contDiffAt
  rw [← hz_norm_sq, ← conformalGaussianCurvature_puncturedPlaneDensity hz_ne,
    conformalGaussianCurvature_eq_neg_two_mul_leviForm_log hd_c2
      (puncturedPlaneDensity_pos hz_ne)]
  have hpos := puncturedPlaneDensity_pos hz_ne
  have hlev := re_leviForm_log_puncturedPlaneDensity_pos hz_ne
  have hinv : 0 < (puncturedPlaneDensity z)⁻¹ := inv_pos.mpr hpos
  nlinarith

/-- Nonpositivity `puncturedPlaneCurvProfile t ≤ 0` on `(0, ∞)` (`main.tex:444`). -/
theorem puncturedPlaneCurvProfile_nonpos {t : ℝ} (ht : 0 < t) :
    puncturedPlaneCurvProfile t ≤ 0 :=
  (puncturedPlaneCurvProfile_neg ht).le

/-! ### Asymptotics as `t → 0+` and `t → +∞` (`main.tex:461–474`) -/

private lemma tendsto_mul_log_pow_nhdsGT_zero (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun t : ℝ ↦ t * (Real.log t) ^ k) (𝓝[>] 0) (𝓝 0) := by
  have hk_pos : (0 : ℝ) < (1 : ℝ) / (k : ℝ) := by positivity
  have h0 : Tendsto (fun t : ℝ ↦ (Real.log t * t ^ ((1 : ℝ) / (k : ℝ))) ^ k)
      (𝓝[>] 0) (𝓝 (0 ^ k)) :=
    (tendsto_log_mul_rpow_nhdsGT_zero hk_pos).pow k
  rw [zero_pow (by omega)] at h0
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [mul_pow, ← Real.rpow_natCast (t ^ ((1 : ℝ) / (k : ℝ))), ← Real.rpow_mul ht.le]
  have hexp : (1 : ℝ) / (k : ℝ) * (k : ℝ) = 1 := div_mul_cancel₀ 1 (by positivity)
  rw [hexp, Real.rpow_one, mul_comm]

/-- Limit `M₁(t) / (t u(t)²)³ → 2` as `t → 0+` (`main.tex:461`). -/
theorem tendsto_puncturedPlaneM1_div_cube_zero :
    Tendsto (fun t : ℝ ↦ puncturedPlaneM1 t / (t * (grauertU t) ^ 2) ^ 3)
      (𝓝[>] 0) (𝓝 2) := by
  have hid0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id
  have hsub : Tendsto (fun t : ℝ ↦ t - 1) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa using hid0.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hnum : Tendsto (fun t : ℝ ↦ 2 * ((t - 1) ^ 2 - t * (Real.log t) ^ 2))
      (𝓝[>] 0) (𝓝 2) := by
    have h1 := (hsub.pow 2).sub (tendsto_mul_log_pow_nhdsGT_zero 2 (by norm_num))
    have h2 := (tendsto_const_nhds (x := (2 : ℝ))).mul h1
    norm_num at h2
    exact h2
  have hden : Tendsto (fun t : ℝ ↦ (t - 1) ^ 4) (𝓝[>] 0) (𝓝 1) := by
    have hp := hsub.pow 4
    norm_num at hp
    exact hp
  have hquot := hnum.div hden one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  dsimp only [Pi.div_apply]
  have ht1 : t ≠ 1 := ht.2.ne
  have hlog : Real.log t ≠ 0 := (Real.log_neg ht.1 ht.2).ne
  have hsub_ne : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
  rw [puncturedPlaneM1_of_ne_one ht.1 ht1, puncturedPlaneTildeM1_def, grauertU_of_ne_one ht1]
  field_simp [ht.1.ne', hlog, hsub_ne]

/-- Limit `M₂(t) / (t u(t)²)³ → 0` as `t → 0+` (`main.tex:461`). -/
theorem tendsto_puncturedPlaneM2_div_cube_zero :
    Tendsto (fun t : ℝ ↦ puncturedPlaneM2 t / (t * (grauertU t) ^ 2) ^ 3)
      (𝓝[>] 0) (𝓝 0) := by
  have hid0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id
  have hsub : Tendsto (fun t : ℝ ↦ t - 1) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa using hid0.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hl2 := tendsto_mul_log_pow_nhdsGT_zero 2 (by norm_num)
  have hl3 := tendsto_mul_log_pow_nhdsGT_zero 3 (by norm_num)
  have hl4 := tendsto_mul_log_pow_nhdsGT_zero 4 (by norm_num)
  have hnum : Tendsto (fun t : ℝ ↦
      ((t - 1) ^ 2 + 2 + 2 * (t - 1)) * (t * (Real.log t) ^ 4) -
        (8 * (t - 1) + 4 * (t - 1) ^ 2) * (t * (Real.log t) ^ 3) +
        6 * (t - 1) ^ 2 * (t * (Real.log t) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have p1 := (((hsub.pow 2).add (tendsto_const_nhds (x := (2 : ℝ)))).add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hsub)).mul hl4
    have p2 := (((tendsto_const_nhds (x := (8 : ℝ))).mul hsub).add
      ((tendsto_const_nhds (x := (4 : ℝ))).mul (hsub.pow 2))).mul hl3
    have p3 := ((tendsto_const_nhds (x := (6 : ℝ))).mul (hsub.pow 2)).mul hl2
    have hcomb := (p1.sub p2).add p3
    have hlim : ((((-1 : ℝ) ^ 2 + 2 + 2 * (-1)) * 0 -
        (8 * (-1) + 4 * (-1) ^ 2) * 0) + 6 * (-1) ^ 2 * 0) = 0 := by norm_num
    rwa [hlim] at hcomb
  have hden : Tendsto (fun t : ℝ ↦ (t - 1) ^ 6) (𝓝[>] 0) (𝓝 1) := by
    have hp := hsub.pow 6
    rwa [show (-1 : ℝ) ^ 6 = 1 by norm_num] at hp
  have hquot := hnum.div hden one_ne_zero
  rw [zero_div] at hquot
  refine hquot.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  dsimp only [Pi.div_apply]
  have ht1 : t ≠ 1 := ht.2.ne
  have hlog : Real.log t ≠ 0 := (Real.log_neg ht.1 ht.2).ne
  have hsub_ne : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
  rw [puncturedPlaneM2_of_ne_one ht.1 ht1, puncturedPlaneTildeM2_def, grauertU_of_ne_one ht1]
  field_simp [ht.1.ne', hlog, hsub_ne]
  ring

/-- Limit `lim_{t → 0+} f(t) = -4` (`main.tex:444, 461`). -/
theorem tendsto_puncturedPlaneCurvProfile_zero :
    Tendsto puncturedPlaneCurvProfile (𝓝[>] 0) (𝓝 (-4)) := by
  have hnum : Tendsto (fun t : ℝ ↦
      -(2 * (puncturedPlaneM1 t / (t * (grauertU t) ^ 2) ^ 3 +
        puncturedPlaneM2 t / (t * (grauertU t) ^ 2) ^ 3))) (𝓝[>] 0) (𝓝 (-4)) := by
    have hsum := tendsto_puncturedPlaneM1_div_cube_zero.add tendsto_puncturedPlaneM2_div_cube_zero
    have hm := ((tendsto_const_nhds (x := (2 : ℝ))).mul hsum).neg
    rwa [show -((2 : ℝ) * (2 + 0)) = -4 by norm_num] at hm
  have hden : Tendsto (fun t : ℝ ↦ ((t * (grauertU t) ^ 2)⁻¹ + 1) ^ 3)
      (𝓝[>] 0) (𝓝 1) := by
    have hinv : Tendsto (fun t : ℝ ↦ (t * (grauertU t) ^ 2)⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_mul_grauertU_sq_zero
    have hp := (hinv.add (tendsto_const_nhds (x := (1 : ℝ)))).pow 3
    rwa [show ((0 : ℝ) + 1) ^ 3 = 1 by norm_num] at hp
  have hquot := hnum.div hden one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  dsimp only [Pi.div_apply]
  have ht0 : 0 < t := ht
  have hu_pos : 0 < grauertU t := grauertU_pos ht0
  have htu_ne : t * (grauertU t) ^ 2 ≠ 0 := by positivity
  rw [puncturedPlaneCurvProfile_def, puncturedPlaneP_eq_two_mul_add, puncturedPlaneQ_def]
  field_simp [htu_ne]

private lemma tendsto_log_pow_div_rpow_atTop (k : ℕ) (hk : 1 ≤ k) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ ↦ (Real.log t) ^ k / t ^ p) atTop (𝓝 0) := by
  have hq : 0 < p / (k : ℝ) := div_pos hp (by positivity)
  have h1 : Tendsto (fun t : ℝ ↦ Real.log t / t ^ (p / (k : ℝ))) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hq).tendsto_div_nhds_zero
  have hpow : Tendsto (fun t : ℝ ↦ (Real.log t / t ^ (p / (k : ℝ))) ^ k) atTop (𝓝 (0 ^ k)) :=
    h1.pow k
  rw [zero_pow (by omega)] at hpow
  refine hpow.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [div_pow, ← Real.rpow_natCast (t ^ (p / (k : ℝ))), ← Real.rpow_mul ht.le]
  have hexp : p / (k : ℝ) * (k : ℝ) = p := div_mul_cancel₀ p (by positivity)
  rw [hexp]

private lemma tendsto_mul_grauertU_sq_atTop :
    Tendsto (fun t : ℝ ↦ t * (grauertU t) ^ 2) atTop atTop := by
  have hmain : Tendsto (fun t : ℝ ↦ t / (Real.log t) ^ 2) atTop atTop := by
    have h0 := tendsto_log_pow_div_rpow_atTop 2 (by norm_num) one_pos
    have hpos : Tendsto (fun t : ℝ ↦ (Real.log t) ^ 2 / t) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · refine h0.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [Real.rpow_one]
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
        exact div_pos (sq_pos_of_pos (Real.log_pos ht)) (by linarith)
    simpa [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp hpos
  have hfac : Tendsto (fun t : ℝ ↦ ((t - 1) / t) ^ 2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 - t⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
    have h2 : Tendsto (fun t : ℝ ↦ (t - 1) / t) atTop (𝓝 1) := by
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      field_simp [ht.ne']
    simpa using h2.pow 2
  refine (hfac.pos_mul_atTop zero_lt_one hmain).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hlog : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  rw [grauertU_of_ne_one ht.ne']
  field_simp [ht0.ne', hlog]

/-- Limit `lim_{t → +∞} f(t) = 0` (`main.tex:444, 473`). -/
theorem tendsto_puncturedPlaneCurvProfile_atTop :
    Tendsto puncturedPlaneCurvProfile atTop (𝓝 0) := by
  have hratio_t : Tendsto (fun t : ℝ ↦ t / (t - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ (1 - t⁻¹)⁻¹) atTop (𝓝 1) := by
      have hs : Tendsto (fun t : ℝ ↦ 1 - t⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
      simpa using hs.inv₀ one_ne_zero
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have ht0 : t ≠ 0 := (lt_trans zero_lt_one ht).ne'
    have hsub : t - 1 ≠ 0 := sub_ne_zero.mpr ht.ne'
    field_simp [ht0, hsub]
  have hinv_sub : Tendsto (fun t : ℝ ↦ (t - 1)⁻¹) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp
      (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    exact h.congr fun t ↦ by simp [sub_eq_add_neg]
  have hm1 : Tendsto (fun t : ℝ ↦ puncturedPlaneM1 t / (t * (grauertU t) ^ 2) ^ 3)
      atTop (𝓝 0) := by
    have ha : Tendsto (fun t : ℝ ↦ 2 * ((t - 1)⁻¹) ^ 2) atTop (𝓝 0) := by
      have hp := (tendsto_const_nhds (x := (2 : ℝ))).mul (hinv_sub.pow 2)
      rwa [show (2 : ℝ) * 0 ^ 2 = 0 by norm_num] at hp
    have hb : Tendsto (fun t : ℝ ↦ 2 * (t / (t - 1)) ^ 4 * ((Real.log t) ^ 2 / t ^ (3 : ℝ)))
        atTop (𝓝 0) := by
      have hp := ((tendsto_const_nhds (x := (2 : ℝ))).mul (hratio_t.pow 4)).mul
        (tendsto_log_pow_div_rpow_atTop 2 (by norm_num) (by norm_num : (0 : ℝ) < 3))
      rwa [show (2 : ℝ) * 1 ^ 4 * 0 = 0 by norm_num] at hp
    have hdiff := ha.sub hb
    rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have hlog : Real.log t ≠ 0 := (Real.log_pos ht).ne'
    have hsub : t - 1 ≠ 0 := sub_ne_zero.mpr ht.ne'
    have hrpow3 : t ^ (3 : ℝ) = t ^ 3 := by norm_cast
    rw [hrpow3, puncturedPlaneM1_of_ne_one ht0 ht.ne', puncturedPlaneTildeM1_def,
      grauertU_of_ne_one ht.ne']
    field_simp [ht0.ne', hlog, hsub]
  have hm2 : Tendsto (fun t : ℝ ↦ puncturedPlaneM2 t / (t * (grauertU t) ^ 2) ^ 3)
      atTop (𝓝 0) := by
    have hl4 : Tendsto (fun t : ℝ ↦ (Real.log t) ^ 4 / t ^ 3) atTop (𝓝 0) := by
      refine (tendsto_log_pow_div_rpow_atTop 4 (by norm_num) (by norm_num : (0 : ℝ) < 3)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
      norm_cast
    have hl3 : Tendsto (fun t : ℝ ↦ (Real.log t) ^ 3 / t ^ 3) atTop (𝓝 0) := by
      refine (tendsto_log_pow_div_rpow_atTop 3 (by norm_num) (by norm_num : (0 : ℝ) < 3)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
      norm_cast
    have hl2 : Tendsto (fun t : ℝ ↦ (Real.log t) ^ 2 / t ^ 3) atTop (𝓝 0) := by
      refine (tendsto_log_pow_div_rpow_atTop 2 (by norm_num) (by norm_num : (0 : ℝ) < 3)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
      norm_cast
    have hc1 : Tendsto (fun t : ℝ ↦ (1 + 2 * ((t - 1)⁻¹) ^ 2 + 2 * (t - 1)⁻¹) *
        (t / (t - 1)) ^ 4) atTop (𝓝 1) := by
      have hp := (((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (2 : ℝ))).mul (hinv_sub.pow 2))).add
        ((tendsto_const_nhds (x := (2 : ℝ))).mul hinv_sub)).mul (hratio_t.pow 4)
      rwa [show ((1 : ℝ) + 2 * 0 ^ 2 + 2 * 0) * 1 ^ 4 = 1 by norm_num] at hp
    have hc2 : Tendsto (fun t : ℝ ↦ (8 * (t - 1)⁻¹ + 4) * (t / (t - 1)) ^ 4) atTop (𝓝 4) := by
      have hp := (((tendsto_const_nhds (x := (8 : ℝ))).mul hinv_sub).add
        (tendsto_const_nhds (x := (4 : ℝ)))).mul (hratio_t.pow 4)
      rwa [show ((8 : ℝ) * 0 + 4) * 1 ^ 4 = 4 by norm_num] at hp
    have hc3 : Tendsto (fun t : ℝ ↦ 6 * (t / (t - 1)) ^ 4) atTop (𝓝 6) := by
      have hp := (tendsto_const_nhds (x := (6 : ℝ))).mul (hratio_t.pow 4)
      rwa [show (6 : ℝ) * 1 ^ 4 = 6 by norm_num] at hp
    have hcomb := ((hc1.mul hl4).sub (hc2.mul hl3)).add (hc3.mul hl2)
    have hlim : (1 : ℝ) * 0 - 4 * 0 + 6 * 0 = 0 := by norm_num
    rw [hlim] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have hlog : Real.log t ≠ 0 := (Real.log_pos ht).ne'
    have hsub : t - 1 ≠ 0 := sub_ne_zero.mpr ht.ne'
    rw [puncturedPlaneM2_of_ne_one ht0 ht.ne', puncturedPlaneTildeM2_def,
      grauertU_of_ne_one ht.ne']
    field_simp [ht0.ne', hlog, hsub]
    ring
  have hnum : Tendsto (fun t : ℝ ↦
      -(2 * (puncturedPlaneM1 t / (t * (grauertU t) ^ 2) ^ 3 +
        puncturedPlaneM2 t / (t * (grauertU t) ^ 2) ^ 3))) atTop (𝓝 0) := by
    have hp := ((tendsto_const_nhds (x := (2 : ℝ))).mul (hm1.add hm2)).neg
    rwa [show -((2 : ℝ) * (0 + 0)) = 0 by norm_num] at hp
  have hden : Tendsto (fun t : ℝ ↦ ((t * (grauertU t) ^ 2)⁻¹ + 1) ^ 3) atTop (𝓝 1) := by
    have hinv : Tendsto (fun t : ℝ ↦ (t * (grauertU t) ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_mul_grauertU_sq_atTop
    have hp := (hinv.add (tendsto_const_nhds (x := (1 : ℝ)))).pow 3
    rwa [show ((0 : ℝ) + 1) ^ 3 = 1 by norm_num] at hp
  have hquot := hnum.div hden one_ne_zero
  rw [zero_div] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [Pi.div_apply]
  have hu_pos : 0 < grauertU t := grauertU_pos ht
  have htu_ne : t * (grauertU t) ^ 2 ≠ 0 := by positivity
  rw [puncturedPlaneCurvProfile_def, puncturedPlaneP_eq_two_mul_add, puncturedPlaneQ_def]
  field_simp [htu_ne]

/-- **Section 4 Claim (`main.tex:444`)**: on the punctured plane `ℂ*`, the Grauert curvature
profile satisfies `f(t) ≤ 0` for all `t > 0`, `lim_{t → 0+} f(t) = -4`, and
`lim_{t → +∞} f(t) = 0`. -/
theorem puncturedPlane_curvature_claim :
    (∀ t > 0, puncturedPlaneCurvProfile t ≤ 0) ∧
      Tendsto puncturedPlaneCurvProfile (𝓝[>] 0) (𝓝 (-4)) ∧
      Tendsto puncturedPlaneCurvProfile atTop (𝓝 0) :=
  ⟨fun _ ht ↦ puncturedPlaneCurvProfile_nonpos ht,
    tendsto_puncturedPlaneCurvProfile_zero,
    tendsto_puncturedPlaneCurvProfile_atTop⟩

end

end Papers.arxiv_2007_09491
