module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Matveev, V. V. Magerkin, "Robotic
   Following of Flexible Extended Objects: Relevant Technical Facts on the Kinematics of a
   Moving Continuum", arXiv:2012.13240 (v1), https://arxiv.org/abs/2012.13240. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.CrossProduct

import PaperLib.Geometry.Euclidean.SignedDistance.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Three-Dimensional Isosurface Definitions, Field Invariants, and Basic Relations

Formalization of Section 2 (`\label{sec.3d}`, lines 864–1074) from `arXiv:2012.13240v1`:
3D cross/triple product calculus, working zone `\eqref{m}`, smoothness assumption
`\label{ass.smoothn}`, robot model `\eqref{1b}`, moving-frame geometry, nearest-intersection maps
via `ContDiffAt.implicitFunction`, and `\label{lem.relation}` (`\eqref{speed1}`, `\eqref{alpha}`,
`\eqref{tau}`, `\eqref{n=omega1}`).

## Main declarations

- `E3`, `cross3`, `tripleProd`, `cross3CLM`: Euclidean 3-space cross/triple product & calculus.
- `WorkingZone`, `isosurface`, `horizSection`, `AssSmoothn`, `IsRobotMotion`: setup & assumptions.
- `spatialGrad`, `spatialHess`, `timeDerivF`, `gradTimeDerivF`, `secondTimeDerivF`: derivatives.
- `isoNormal`, `tangentProj3`, `altitude`, `sinHorizAngle`, `cosHorizAngle`, `horizAngle`,
  `horizTangent`, `tanProjVert`, `orthonormal_isosurfaceFrame`: moving isosurface frame.
- `zetaTimeDisp`, `rPlus`, `xiFieldDisp`, `exists_local_zeta_ift`, `exists_local_xi_ift`:
  nearest-intersection maps via the implicit function theorem.
- `frontVel`, `spatialDensity`, `densityTimeGrowth`, `orbitalAngVel`, `frontAccel`, `shapeOp`,
  `secondFundForm`, `densityTangentialGrad`, `densityNormalGrowth`, `thm_relation`:
  field invariants, `$C^1$` regularity on `U`, and `\label{lem.relation}`.

## Source correspondence

- `\label{sec.3d}`, `\eqref{1b}`, `\eqref{m}`, `\label{ass.smoothn}`:
  `tech.tex` lines 864–902.
- `\eqref{alpha_def}`–`\eqref{n=omega1}`, `\label{lem.relation}`:
  `tech.tex` lines 903–1074.
-/

public section

namespace Papers.arxiv_2012_13240

open Filter Set ContinuousLinearMap
open scoped ContDiff Matrix RealInnerProductSpace Topology

/-! ### Euclidean 3-space, cross product, and calculus rules -/

section CrossAndInner

/-- Standard three-dimensional Euclidean space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Standard cross product on `E3`. -/
def cross3 (a b : E3) : E3 := WithLp.toLp 2 (WithLp.ofLp a ⨯₃ WithLp.ofLp b)

lemma cross3_def (a b : E3) :
    cross3 a b = WithLp.toLp 2 (WithLp.ofLp a ⨯₃ WithLp.ofLp b) := by rfl

/-- Scalar triple product `[a, b, c] := ⟪a, b × c⟫` on `E3`. -/
noncomputable def tripleProd (a b c : E3) : ℝ := ⟪a, cross3 b c⟫

lemma tripleProd_def (a b c : E3) : tripleProd a b c = ⟪a, cross3 b c⟫ := by rfl

lemma cross3_add_left (a₁ a₂ b : E3) : cross3 (a₁ + a₂) b = cross3 a₁ b + cross3 a₂ b := by
  simp only [cross3_def, WithLp.ofLp_add, map_add, LinearMap.add_apply, WithLp.toLp_add]
lemma cross3_add_right (a b₁ b₂ : E3) : cross3 a (b₁ + b₂) = cross3 a b₁ + cross3 a b₂ := by
  simp only [cross3_def, WithLp.ofLp_add, map_add, WithLp.toLp_add]
lemma cross3_smul_left (c : ℝ) (a b : E3) : cross3 (c • a) b = c • cross3 a b := by
  simp only [cross3_def, WithLp.ofLp_smul, map_smul, LinearMap.smul_apply, WithLp.toLp_smul]
lemma cross3_smul_right (c : ℝ) (a b : E3) : cross3 a (c • b) = c • cross3 a b := by
  simp only [cross3_def, WithLp.ofLp_smul, map_smul, WithLp.toLp_smul]
lemma cross3_neg_left (a b : E3) : cross3 (-a) b = -cross3 a b := by
  simp only [cross3_def, WithLp.ofLp_neg, map_neg, LinearMap.neg_apply, WithLp.toLp_neg]
lemma cross3_neg_right (a b : E3) : cross3 a (-b) = -cross3 a b := by
  simp only [cross3_def, WithLp.ofLp_neg, map_neg, WithLp.toLp_neg]
lemma cross3_sub_left (a₁ a₂ b : E3) : cross3 (a₁ - a₂) b = cross3 a₁ b - cross3 a₂ b := by
  simp only [cross3_def, WithLp.ofLp_sub, map_sub, LinearMap.sub_apply, WithLp.toLp_sub]
lemma cross3_sub_right (a b₁ b₂ : E3) : cross3 a (b₁ - b₂) = cross3 a b₁ - cross3 a b₂ := by
  simp only [cross3_def, WithLp.ofLp_sub, map_sub, WithLp.toLp_sub]
@[simp] lemma cross3_zero_left (b : E3) : cross3 0 b = 0 := by simp [cross3_def]
@[simp] lemma cross3_zero_right (a : E3) : cross3 a 0 = 0 := by simp [cross3_def]
@[simp] lemma cross3_self (a : E3) : cross3 a a = 0 := by simp [cross3_def]

lemma cross3_anticomm (a b : E3) : cross3 a b = -cross3 b a := by
  simp only [cross3_def, ← WithLp.toLp_neg]
  exact congrArg (WithLp.toLp 2) (cross_anticomm (WithLp.ofLp b) (WithLp.ofLp a)).symm

@[simp] lemma inner_self_cross3 (a b : E3) : ⟪a, cross3 a b⟫ = 0 := by
  simp [cross3_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
@[simp] lemma inner_cross3_self (a b : E3) : ⟪b, cross3 a b⟫ = 0 := by
  simp [cross3_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- Vector triple product identity (BAC-CAB) `\eqref{classicf}`. -/
theorem cross3_cross3_eq (a b c : E3) :
    cross3 a (cross3 b c) = ⟪a, c⟫ • b - ⟪a, b⟫ • c := by
  ext i
  have h := congr_fun (cross_cross_eq_smul_sub_smul' (WithLp.ofLp a) (WithLp.ofLp b)
    (WithLp.ofLp c)) i
  simpa [cross3_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h

/-- Lagrange norm identity `‖a × b‖² + ⟪a, b⟫² = ‖a‖² ‖b‖²`. -/
theorem norm_sq_cross3_add_inner_sq (a b : E3) :
    ‖cross3 a b‖ ^ 2 + ⟪a, b⟫ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [cross3_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    cross_dot_cross, dotProduct_comm (WithLp.ofLp b) (WithLp.ofLp a)]
  ring

theorem norm_cross3_le (a b : E3) : ‖cross3 a b‖ ≤ ‖a‖ * ‖b‖ :=
  (abs_le_of_sq_le_sq' (by nlinarith [norm_sq_cross3_add_inner_sq a b, sq_nonneg ⟪a, b⟫])
    (by positivity)).2

theorem tripleProd_cyclic_left (a b c : E3) : tripleProd a b c = tripleProd b c a := by
  simpa [tripleProd_def, cross3_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
    triple_product_permutation (WithLp.ofLp a) (WithLp.ofLp b) (WithLp.ofLp c)

theorem tripleProd_cyclic_right (a b c : E3) : tripleProd a b c = tripleProd c a b := by
  rw [tripleProd_cyclic_left, tripleProd_cyclic_left]

theorem tripleProd_swap_right (a b c : E3) : tripleProd a c b = -tripleProd a b c := by
  simp [tripleProd_def, cross3_anticomm c b, inner_neg_right]

private lemma isBoundedBilinearMap_cross3 :
    IsBoundedBilinearMap ℝ (fun p : E3 × E3 ↦ cross3 p.1 p.2) where
  add_left := cross3_add_left; smul_left := cross3_smul_left
  add_right := cross3_add_right; smul_right := cross3_smul_right
  bound := ⟨1, one_pos, fun x y ↦ by simpa only [one_mul] using norm_cross3_le x y⟩

/-- Cross product on `E3` as a continuous bilinear map. -/
noncomputable def cross3CLM : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  isBoundedBilinearMap_cross3.toContinuousLinearMap

@[simp] lemma cross3CLM_apply (a b : E3) : cross3CLM a b = cross3 a b := by rfl

@[fun_prop] theorem contDiff_cross3 {n : ℕ∞ω} :
    ContDiff ℝ n (fun p : E3 × E3 ↦ cross3 p.1 p.2) := isBoundedBilinearMap_cross3.contDiff

theorem hasFDerivAt_cross3 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f g : G → E3} {f' g' : G →L[ℝ] E3} {x : G}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ cross3 (f y) (g y))
      (cross3CLM.precompR G (f x) g' + cross3CLM.precompL G f' (g x)) x :=
  cross3CLM.hasFDerivAt_of_bilinear hf hg

theorem hasDerivAt_cross3 {f g : ℝ → E3} {f' g' : E3} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ cross3 (f t) (g t)) (cross3 (f x) g' + cross3 f' (g x)) x := by
  simpa using (hasFDerivAt_cross3 hf.hasFDerivAt hg.hasFDerivAt).hasDerivAt

theorem hasFDerivAt_inner_real {G E : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : G → E} {f' g' : G →L[ℝ] E} {x : G}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ ⟪f y, g y⟫)
      ((innerSL ℝ (f x)).comp g' + (innerSL ℝ (g x)).comp f') x := by
  convert hf.inner ℝ hg using 1; exact ContinuousLinearMap.ext fun v ↦ by simp [real_inner_comm]

private lemma hasDerivAt_inner_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : ℝ → E} {f' g' : E} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ ⟪f t, g t⟫) (⟪f x, g'⟫ + ⟪f', g x⟫) x := by
  simpa [real_inner_comm] using (hasFDerivAt_inner_real hf.hasFDerivAt hg.hasFDerivAt).hasDerivAt

theorem hasDerivAt_tripleProd {a b c : ℝ → E3} {a' b' c' : E3} {x : ℝ}
    (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x) (hc : HasDerivAt c c' x) :
    HasDerivAt (fun t ↦ tripleProd (a t) (b t) (c t))
      (tripleProd a' (b x) (c x) + tripleProd (a x) b' (c x) + tripleProd (a x) (b x) c') x := by
  exact ((hasDerivAt_inner_real ha (hasDerivAt_cross3 hb hc)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ tripleProd_def (a t) (b t) (c t))).congr_deriv (by
      rw [tripleProd_def, tripleProd_def, tripleProd_def, inner_add_right]; ring)

end CrossAndInner

/-! ### Setup, working zone, smoothness assumption, and robot kinematics -/

section SetupAndAssumptions

/-- Working zone `\mathcal{WZ}` defined by field-value and altitude bounds `\eqref{m}`. -/
def WorkingZone (F : E3 → ℝ → ℝ) (hVec : E3) (fMin fMax hMin hMax : ℝ) : Set (E3 × ℝ) :=
  {p | fMin ≤ F p.1 p.2 ∧ F p.1 p.2 ≤ fMax ∧ hMin ≤ ⟪p.1, hVec⟫ ∧ ⟪p.1, hVec⟫ ≤ hMax}

lemma workingZone_def (F : E3 → ℝ → ℝ) (hVec : E3) (fMin fMax hMin hMax : ℝ) :
    WorkingZone F hVec fMin fMax hMin hMax =
      {p | fMin ≤ F p.1 p.2 ∧ F p.1 p.2 ≤ fMax ∧ hMin ≤ ⟪p.1, hVec⟫ ∧ ⟪p.1, hVec⟫ ≤ hMax} := by
  rfl

@[simp] lemma mem_workingZone_iff {F : E3 → ℝ → ℝ} {hVec : E3} {fMin fMax hMin hMax : ℝ}
    {p : E3 × ℝ} : p ∈ WorkingZone F hVec fMin fMax hMin hMax ↔
      fMin ≤ F p.1 p.2 ∧ F p.1 p.2 ≤ fMax ∧ hMin ≤ ⟪p.1, hVec⟫ ∧ ⟪p.1, hVec⟫ ≤ hMax := by rfl

/-- Isosurface `S_t(f_*) = \{r \mid F(r, t) = f_*\}`. -/
def isosurface (F : E3 → ℝ → ℝ) (t fStar : ℝ) : Set E3 := {r | F r t = fStar}
@[simp] lemma mem_isosurface_iff {F : E3 → ℝ → ℝ} {t fStar : ℝ} {r : E3} :
    r ∈ isosurface F t fStar ↔ F r t = fStar := by rfl

/-- Horizontal section `S_t^{\mathrm{hor}}(f_* \mid h)` at altitude `hVal`. -/
def horizSection (F : E3 → ℝ → ℝ) (hVec : E3) (t fStar hVal : ℝ) : Set E3 :=
  {r ∈ isosurface F t fStar | ⟪r, hVec⟫ = hVal}
@[simp] lemma mem_horizSection_iff {F : E3 → ℝ → ℝ} {hVec : E3} {t fStar hVal : ℝ} {r : E3} :
    r ∈ horizSection F hVec t fStar hVal ↔ F r t = fStar ∧ ⟪r, hVec⟫ = hVal := by rfl

/-- Spatial gradient `\nabla F(r, t)`. -/
noncomputable def spatialGrad (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) : E3 := gradient (fun q ↦ F q t) r
lemma spatialGrad_def (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) :
    spatialGrad F r t = gradient (fun q ↦ F q t) r := by rfl

/-- Spatial Hessian `F''(r, t)` as a bounded linear operator `E3 →L[ℝ] E3`. -/
noncomputable def spatialHess (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) : E3 →L[ℝ] E3 :=
  fderiv ℝ (fun q ↦ spatialGrad F q t) r
lemma spatialHess_def (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) :
    spatialHess F r t = fderiv ℝ (fun q ↦ spatialGrad F q t) r := by rfl

/-- Partial time derivative `F'_t(r, t)`. -/
noncomputable def timeDerivF (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) : ℝ := deriv (fun θ ↦ F r θ) t
lemma timeDerivF_def (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) :
    timeDerivF F r t = deriv (fun θ ↦ F r θ) t := by rfl

/-- Spatial gradient of the time derivative `\nabla F'_t(r, t)`. -/
noncomputable def gradTimeDerivF (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) : E3 :=
  gradient (fun q ↦ timeDerivF F q t) r
lemma gradTimeDerivF_def (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) :
    gradTimeDerivF F r t = gradient (fun q ↦ timeDerivF F q t) r := by rfl

/-- Second partial time derivative `F''_{tt}(r, t)`. -/
noncomputable def secondTimeDerivF (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) : ℝ :=
  deriv (fun θ ↦ timeDerivF F r θ) t
lemma secondTimeDerivF_def (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) :
    secondTimeDerivF F r t = deriv (fun θ ↦ timeDerivF F r θ) t := by rfl

/-- Smoothness and non-singularity assumption `\label{ass.smoothn}`. -/
def AssSmoothn (F : E3 → ℝ → ℝ) (U WZ : Set (E3 × ℝ)) : Prop :=
  IsOpen U ∧ WZ ⊆ U ∧ ContDiffOn ℝ 2 (Function.uncurry F) U ∧
    ∀ p ∈ U, spatialGrad F p.1 p.2 ≠ 0
lemma assSmoothn_def (F : E3 → ℝ → ℝ) (U WZ : Set (E3 × ℝ)) :
    AssSmoothn F U WZ = (IsOpen U ∧ WZ ⊆ U ∧ ContDiffOn ℝ 2 (Function.uncurry F) U ∧
      ∀ p ∈ U, spatialGrad F p.1 p.2 ≠ 0) := by rfl

/-- Robot kinematic model `\eqref{1b}` on a time domain `T`. -/
def IsRobotMotion (r e u : ℝ → E3) (v : ℝ) (T : Set ℝ) : Prop :=
  0 < v ∧ ∀ t ∈ T, ‖e t‖ = 1 ∧ HasDerivAt r (v • e t) t ∧ HasDerivAt e (u t) t ∧ ⟪u t, e t⟫ = 0
lemma isRobotMotion_def (r e u : ℝ → E3) (v : ℝ) (T : Set ℝ) :
    IsRobotMotion r e u v T = (0 < v ∧ ∀ t ∈ T, ‖e t‖ = 1 ∧ HasDerivAt r (v • e t) t ∧
      HasDerivAt e (u t) t ∧ ⟪u t, e t⟫ = 0) := by rfl

private lemma hasFDerivAt_space_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E3 × ℝ → E} {φ' : E3 × ℝ →L[ℝ] E} {r : E3} {t : ℝ} (hφ : HasFDerivAt φ φ' (r, t)) :
    HasFDerivAt (fun q ↦ φ (q, t)) (φ'.comp (inl ℝ E3 ℝ)) r :=
  hφ.comp r ((hasFDerivAt_id r).prodMk (hasFDerivAt_const t r))

private lemma hasDerivAt_time_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E3 × ℝ → E} {φ' : E3 × ℝ →L[ℝ] E} {r : E3} {t : ℝ} (hφ : HasFDerivAt φ φ' (r, t)) :
    HasDerivAt (fun θ ↦ φ (r, θ)) (φ' (0, (1 : ℝ))) t :=
  hφ.comp_hasDerivAt t ((hasDerivAt_const t r).prodMk (hasDerivAt_id t))

private noncomputable def fderivToGradCLM : (E3 × ℝ →L[ℝ] ℝ) →L[ℝ] E3 :=
  ((InnerProductSpace.toDual ℝ E3).symm.toLinearIsometry.toContinuousLinearMap).comp
    ((compL ℝ E3 (E3 × ℝ) ℝ).flip (inl ℝ E3 ℝ))

private noncomputable def fderivToTimeCLM : (E3 × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ :=
  apply ℝ ℝ ((0 : E3), (1 : ℝ))

private lemma spatialGrad_eq_fderivToGradCLM {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hdiff : DifferentiableAt ℝ (Function.uncurry F) (r, t)) :
    spatialGrad F r t = fderivToGradCLM (fderiv ℝ (Function.uncurry F) (r, t)) := by
  have hfd : fderiv ℝ (fun q ↦ F q t) r = (fderiv ℝ (Function.uncurry F) (r, t)).comp
      (inl ℝ E3 ℝ) := (hasFDerivAt_space_slice hdiff.hasFDerivAt).fderiv
  rw [spatialGrad_def, gradient, hfd]; rfl

private lemma timeDerivF_eq_fderivToTimeCLM {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hdiff : DifferentiableAt ℝ (Function.uncurry F) (r, t)) :
    timeDerivF F r t = fderivToTimeCLM (fderiv ℝ (Function.uncurry F) (r, t)) :=
  (hasDerivAt_time_slice hdiff.hasFDerivAt).deriv

/-- Total Fréchet derivative of `Function.uncurry F` via `spatialGrad` and `timeDerivF`. -/
theorem hasFDerivAt_field {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hdiff : DifferentiableAt ℝ (Function.uncurry F) (r, t)) :
    HasFDerivAt (Function.uncurry F)
      ((innerSL ℝ (spatialGrad F r t)).comp (fst ℝ E3 ℝ) +
        timeDerivF F r t • snd ℝ E3 ℝ) (r, t) := by
  refine hdiff.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun ⟨dr, dt⟩ ↦ ?_)
  have hgrad : ⟪spatialGrad F r t, dr⟫ = fderiv ℝ (Function.uncurry F) (r, t) (dr, 0) := by
    have hfd := (hasFDerivAt_space_slice hdiff.hasFDerivAt).fderiv
    change fderiv ℝ (fun q ↦ F q t) r = _ at hfd
    rw [spatialGrad_def, inner_gradient_left, hfd]; rfl
  have htime : timeDerivF F r t = fderiv ℝ (Function.uncurry F) (r, t) (0, 1) :=
    (hasDerivAt_time_slice hdiff.hasFDerivAt).deriv
  have hsplit : (dr, dt) = (dr, 0) + dt • ((0 : E3), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hsplit, map_add, map_smul, smul_eq_mul]
  simp [hgrad, htime, mul_comm]

/-- Symmetry of the spatial Hessian `⟪F'' v, w⟫ = ⟪F'' w, v⟫`. -/
theorem inner_spatialHess_symm {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (v w : E3) :
    ⟪spatialHess F r t v, w⟫ = ⟪spatialHess F r t w, v⟫ := by
  have hFt : ContDiffAt ℝ 2 (fun q ↦ F q t) r :=
    hF.comp r (contDiffAt_id.prodMk contDiffAt_const)
  rw [spatialHess_def]; simp_rw [spatialGrad_def]
  exact EuclideanGeometry.inner_fderiv_gradient_symm hFt v w

/-- `C^1` regularity of `(r, t) ↦ spatialGrad F r t` when `F` is `C^2`. -/
theorem contDiffAt_spatialGrad {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) :
    ContDiffAt ℝ 1 (fun p : E3 × ℝ ↦ spatialGrad F p.1 p.2) (r, t) := by
  refine (fderivToGradCLM.contDiff.contDiffAt.comp (r, t)
    (hF.fderiv_right (m := 1) (by norm_num))).congr_of_eventuallyEq ?_
  filter_upwards [(hF.eventually (by simp) :
    ∀ᶠ p in 𝓝 (r, t), ContDiffAt ℝ 2 (Function.uncurry F) p)] with p hp
  exact spatialGrad_eq_fderivToGradCLM (hp.differentiableAt two_ne_zero)

/-- `C^1` regularity of `(r, t) ↦ timeDerivF F r t` when `F` is `C^2`. -/
theorem contDiffAt_timeDerivF {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) :
    ContDiffAt ℝ 1 (fun p : E3 × ℝ ↦ timeDerivF F p.1 p.2) (r, t) := by
  refine (fderivToTimeCLM.contDiff.contDiffAt.comp (r, t)
    (hF.fderiv_right (m := 1) (by norm_num))).congr_of_eventuallyEq ?_
  filter_upwards [(hF.eventually (by simp) :
    ∀ᶠ p in 𝓝 (r, t), ContDiffAt ℝ 2 (Function.uncurry F) p)] with p hp
  exact timeDerivF_eq_fderivToTimeCLM (hp.differentiableAt two_ne_zero)

/-- Schwarz symmetry `\nabla F'_t(r, t) = \partial_t (\nabla F)(r, t)` for `C^2` fields. -/
theorem gradTimeDerivF_eq_deriv_spatialGrad {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) :
    gradTimeDerivF F r t = deriv (fun θ ↦ spatialGrad F r θ) t := by
  have hsymm := hF.isSymmSndFDerivAt (by simp)
  have hfd_diff := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsg_diff : DifferentiableAt ℝ (fun θ ↦ spatialGrad F r θ) t :=
    ((contDiffAt_spatialGrad hF).comp t
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero
  refine ext_inner_right ℝ fun e ↦ ?_
  have hev_F : ∀ᶠ p in 𝓝 (r, t), ContDiffAt ℝ 2 (Function.uncurry F) p := hF.eventually (by simp)
  have hev_t : (fun θ ↦ ⟪spatialGrad F r θ, e⟫) =ᶠ[𝓝 t]
      fun θ ↦ fderiv ℝ (Function.uncurry F) (r, θ) (e, 0) := by
    filter_upwards [(by fun_prop : ContinuousAt (fun θ : ℝ ↦ (r, θ)) t).eventually hev_F]
      with θ hθ
    rw [spatialGrad_eq_fderivToGradCLM (hθ.differentiableAt two_ne_zero)]; simp [fderivToGradCLM]
  have hev_q : (fun q ↦ timeDerivF F q t) =ᶠ[𝓝 r]
      fun q ↦ fderiv ℝ (Function.uncurry F) (q, t) (0, 1) := by
    filter_upwards [(by fun_prop : ContinuousAt (fun q : E3 ↦ (q, t)) r).eventually hev_F]
      with q hq
    exact timeDerivF_eq_fderivToTimeCLM (hq.differentiableAt two_ne_zero)
  have hd1 := (apply ℝ ℝ (e, (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_time_slice hfd_diff.hasFDerivAt)
  have hd2 := (apply ℝ ℝ ((0 : E3), (1 : ℝ))).hasFDerivAt.comp r
    (hasFDerivAt_space_slice hfd_diff.hasFDerivAt)
  have hfd2 := hd2.fderiv; simp only [Function.comp_def, apply_apply] at hfd2
  have hfd1 := (hd1.congr_of_eventuallyEq hev_t).deriv
  simp only [apply_apply] at hfd1
  have h1 : HasDerivAt (fun θ ↦ ⟪spatialGrad F r θ, e⟫)
      ⟪deriv (fun θ ↦ spatialGrad F r θ) t, e⟫ t := by
    simpa using hasDerivAt_inner_real hsg_diff.hasDerivAt (hasDerivAt_const t e)
  rw [gradTimeDerivF_def, inner_gradient_left, hev_q.fderiv_eq, hfd2, comp_apply, comp_apply,
    apply_apply, inl_apply, ← h1.deriv, hfd1, hsymm.eq]

/-- Total Fréchet derivative of `(r, t) ↦ spatialGrad F r t`. -/
theorem hasFDerivAt_spatialGrad {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) :
    HasFDerivAt (fun p : E3 × ℝ ↦ spatialGrad F p.1 p.2)
      ((spatialHess F r t).comp (fst ℝ E3 ℝ) +
        (snd ℝ E3 ℝ).smulRight (gradTimeDerivF F r t)) (r, t) := by
  have hdiff := (contDiffAt_spatialGrad hF).differentiableAt one_ne_zero
  refine hdiff.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun ⟨dr, dt⟩ ↦ ?_)
  have hr : spatialHess F r t dr =
      fderiv ℝ (fun p : E3 × ℝ ↦ spatialGrad F p.1 p.2) (r, t) (dr, 0) := by
    rw [spatialHess_def, (hasFDerivAt_space_slice hdiff.hasFDerivAt).fderiv]; rfl
  have ht : gradTimeDerivF F r t =
      fderiv ℝ (fun p : E3 × ℝ ↦ spatialGrad F p.1 p.2) (r, t) (0, 1) := by
    rw [gradTimeDerivF_eq_deriv_spatialGrad hF, (hasDerivAt_time_slice hdiff.hasFDerivAt).deriv]
  have hsplit : (dr, dt) = (dr, 0) + dt • ((0 : E3), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hsplit, map_add, map_smul]
  simp [hr, ht]

/-- Total Fréchet derivative of `(r, t) ↦ timeDerivF F r t`. -/
theorem hasFDerivAt_timeDerivF {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) :
    HasFDerivAt (fun p : E3 × ℝ ↦ timeDerivF F p.1 p.2)
      ((innerSL ℝ (gradTimeDerivF F r t)).comp (fst ℝ E3 ℝ) +
        secondTimeDerivF F r t • snd ℝ E3 ℝ) (r, t) := by
  have hdiff := (contDiffAt_timeDerivF hF).differentiableAt one_ne_zero
  refine hdiff.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun ⟨dr, dt⟩ ↦ ?_)
  have hr : ⟪gradTimeDerivF F r t, dr⟫ =
      fderiv ℝ (fun p : E3 × ℝ ↦ timeDerivF F p.1 p.2) (r, t) (dr, 0) := by
    have hfd := (hasFDerivAt_space_slice hdiff.hasFDerivAt).fderiv
    change fderiv ℝ (fun q ↦ timeDerivF F q t) r = _ at hfd
    rw [gradTimeDerivF_def, inner_gradient_left, hfd]; rfl
  have ht : secondTimeDerivF F r t =
      fderiv ℝ (fun p : E3 × ℝ ↦ timeDerivF F p.1 p.2) (r, t) (0, 1) :=
    (hasDerivAt_time_slice hdiff.hasFDerivAt).deriv
  have hsplit : (dr, dt) = (dr, 0) + dt • ((0 : E3), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hsplit, map_add, map_smul, smul_eq_mul]
  simp [hr, ht, mul_comm]

end SetupAndAssumptions

/-! ### Geometric frame and nearest-intersection maps -/

section GeometryAndFrame

/-- Unit normal `N(r, t) = \nabla F(r, t) / \|\nabla F(r, t)\|` to the associated isosurface. -/
noncomputable def isoNormal (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) : E3 :=
  ‖spatialGrad F r t‖⁻¹ • spatialGrad F r t
lemma isoNormal_def (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) :
    isoNormal F r t = ‖spatialGrad F r t‖⁻¹ • spatialGrad F r t := by rfl

/-- Orthogonal projection `\mathbf{Pr}_{r,t}(w) = w - \langle w, N \rangle N`. -/
noncomputable def tangentProj3 (N w : E3) : E3 := w - ⟪w, N⟫ • N
lemma tangentProj3_def (N w : E3) : tangentProj3 N w = w - ⟪w, N⟫ • N := by rfl

/-- Altitude `h(r) = \langle r, h \rangle` along the vertical direction `hVec`. -/
noncomputable def altitude (hVec r : E3) : ℝ := ⟪r, hVec⟫
lemma altitude_def (hVec r : E3) : altitude hVec r = ⟪r, hVec⟫ := by rfl

/-- Sine of the horizontal angle: `\sin \alpha_h = \langle N, h \rangle`. -/
noncomputable def sinHorizAngle (F : E3 → ℝ → ℝ) (hVec r : E3) (t : ℝ) : ℝ :=
  ⟪isoNormal F r t, hVec⟫
lemma sinHorizAngle_def (F : E3 → ℝ → ℝ) (hVec r : E3) (t : ℝ) :
    sinHorizAngle F hVec r t = ⟪isoNormal F r t, hVec⟫ := by rfl

/-- Cosine of the horizontal angle: `\cos \alpha_h = \sqrt{1 - \sin^2 \alpha_h}`. -/
noncomputable def cosHorizAngle (F : E3 → ℝ → ℝ) (hVec r : E3) (t : ℝ) : ℝ :=
  Real.sqrt (1 - sinHorizAngle F hVec r t ^ 2)
lemma cosHorizAngle_def (F : E3 → ℝ → ℝ) (hVec r : E3) (t : ℝ) :
    cosHorizAngle F hVec r t = Real.sqrt (1 - sinHorizAngle F hVec r t ^ 2) := by rfl

/-- Angle `\alpha_h = \arcsin \langle N, h \rangle` from `N` to horizontal planes. -/
noncomputable def horizAngle (F : E3 → ℝ → ℝ) (hVec r : E3) (t : ℝ) : ℝ :=
  Real.arcsin (sinHorizAngle F hVec r t)
lemma horizAngle_def (F : E3 → ℝ → ℝ) (hVec r : E3) (t : ℝ) :
    horizAngle F hVec r t = Real.arcsin (sinHorizAngle F hVec r t) := by rfl

/-- Unit horizontal-section tangent `\vec{\tau} = (h \times N) / \cos \alpha_h`. -/
noncomputable def horizTangent (F : E3 → ℝ → ℝ) (hVec r : E3) (t : ℝ) : E3 :=
  (cosHorizAngle F hVec r t)⁻¹ • cross3 hVec (isoNormal F r t)
lemma horizTangent_def (F : E3 → ℝ → ℝ) (hVec r : E3) (t : ℝ) :
    horizTangent F hVec r t = (cosHorizAngle F hVec r t)⁻¹ • cross3 hVec (isoNormal F r t) := by
  rfl

/-- Normalized tangential projection `h_{\mathrm{tan}} = (h - N \sin \alpha_h) / \cos \alpha_h`. -/
noncomputable def tanProjVert (F : E3 → ℝ → ℝ) (hVec r : E3) (t : ℝ) : E3 :=
  (cosHorizAngle F hVec r t)⁻¹ • (hVec - sinHorizAngle F hVec r t • isoNormal F r t)
lemma tanProjVert_def (F : E3 → ℝ → ℝ) (hVec r : E3) (t : ℝ) :
    tanProjVert F hVec r t =
      (cosHorizAngle F hVec r t)⁻¹ • (hVec - sinHorizAngle F hVec r t • isoNormal F r t) := by
  rfl

lemma norm_isoNormal {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ} (hgrad : spatialGrad F r t ≠ 0) :
    ‖isoNormal F r t‖ = 1 := by
  rw [isoNormal_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgrad)]

lemma inner_spatialGrad_isoNormal (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) :
    ⟪spatialGrad F r t, isoNormal F r t⟫ = ‖spatialGrad F r t‖ := by
  by_cases h : spatialGrad F r t = 0
  · simp [h, isoNormal_def]
  · rw [isoNormal_def, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
      ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h), one_mul]

lemma inner_tangentProj3_right {N : E3} (hN : ‖N‖ = 1) (w : E3) : ⟪N, tangentProj3 N w⟫ = 0 := by
  rw [tangentProj3_def, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hN,
    one_pow, mul_one, real_inner_comm, sub_self]

lemma inner_tangentProj3_left {N : E3} (hN : ‖N‖ = 1) (w : E3) : ⟪tangentProj3 N w, N⟫ = 0 := by
  rw [real_inner_comm, inner_tangentProj3_right hN]

lemma cross3_tangentProj3_left (N w : E3) : cross3 N (tangentProj3 N w) = cross3 N w := by
  simp [tangentProj3_def, cross3_sub_right, cross3_smul_right]

lemma tangentProj3_eq_neg_cross3_cross3 {N : E3} (hN : ‖N‖ = 1) (w : E3) :
    tangentProj3 N w = -cross3 N (cross3 N w) := by
  rw [cross3_cross3_eq, real_inner_self_eq_norm_sq, hN, one_pow, one_smul, real_inner_comm,
    neg_sub, tangentProj3_def]

lemma abs_sinHorizAngle_le_one {F : E3 → ℝ → ℝ} {hVec r : E3} {t : ℝ}
    (hh : ‖hVec‖ = 1) (hgrad : spatialGrad F r t ≠ 0) : |sinHorizAngle F hVec r t| ≤ 1 := by
  simpa [sinHorizAngle, norm_isoNormal hgrad, hh] using
    abs_real_inner_le_norm (isoNormal F r t) hVec

lemma sin_horizAngle {F : E3 → ℝ → ℝ} {hVec r : E3} {t : ℝ}
    (hh : ‖hVec‖ = 1) (hgrad : spatialGrad F r t ≠ 0) :
    Real.sin (horizAngle F hVec r t) = sinHorizAngle F hVec r t :=
  Real.sin_arcsin (abs_le.mp (abs_sinHorizAngle_le_one hh hgrad)).1
    (abs_le.mp (abs_sinHorizAngle_le_one hh hgrad)).2

lemma cos_horizAngle (F : E3 → ℝ → ℝ) (hVec r : E3) (t : ℝ) :
    Real.cos (horizAngle F hVec r t) = cosHorizAngle F hVec r t := Real.cos_arcsin _

lemma sinHorizAngle_sq_add_cosHorizAngle_sq {F : E3 → ℝ → ℝ} {hVec r : E3} {t : ℝ}
    (hh : ‖hVec‖ = 1) (hgrad : spatialGrad F r t ≠ 0) :
    sinHorizAngle F hVec r t ^ 2 + cosHorizAngle F hVec r t ^ 2 = 1 := by
  have ⟨h1, h2⟩ := abs_le.mp (abs_sinHorizAngle_le_one hh hgrad)
  have hle : sinHorizAngle F hVec r t ^ 2 ≤ 1 := by nlinarith
  rw [cosHorizAngle_def, Real.sq_sqrt (sub_nonneg.mpr hle)]; ring

lemma cosHorizAngle_pos_of_abs_lt {F : E3 → ℝ → ℝ} {hVec r : E3} {t : ℝ}
    (hlt : |sinHorizAngle F hVec r t| < 1) : 0 < cosHorizAngle F hVec r t :=
  Real.sqrt_pos.mpr <| by
    nlinarith [sq_abs (sinHorizAngle F hVec r t), abs_nonneg (sinHorizAngle F hVec r t)]

lemma abs_sinHorizAngle_lt_one_iff_ne {F : E3 → ℝ → ℝ} {hVec r : E3} {t : ℝ}
    (hh : ‖hVec‖ = 1) (hgrad : spatialGrad F r t ≠ 0) :
    |sinHorizAngle F hVec r t| < 1 ↔ isoNormal F r t ≠ hVec ∧ isoNormal F r t ≠ -hVec := by
  set N := isoNormal F r t
  have hN : ‖N‖ = 1 := norm_isoNormal hgrad
  have hle : |⟪N, hVec⟫| ≤ 1 := abs_sinHorizAngle_le_one hh hgrad
  refine ⟨fun hlt ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun ⟨hne1, hne2⟩ ↦ lt_of_le_of_ne hle fun heq ↦ ?_⟩
  · simp [sinHorizAngle_def, N, h, hh] at hlt
  · simp [sinHorizAngle_def, N, h, hh] at hlt
  · rcases abs_eq zero_le_one |>.mp heq with h1 | h1
    · have h1' : ⟪N, hVec⟫ = 1 := h1
      exact hne1 <| sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
        rw [norm_sub_sq_real, hN, hh, h1']; ring
    · have h1' : ⟪N, hVec⟫ = -1 := h1
      exact hne2 <| eq_neg_of_add_eq_zero_left <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
        rw [norm_add_sq_real, hN, hh, h1']; ring

/-- Orthonormality of the local isosurface frame `{N, h_{\mathrm{tan}}, \vec{\tau}}`. -/
theorem orthonormal_isosurfaceFrame {F : E3 → ℝ → ℝ} {hVec r : E3} {t : ℝ}
    (hh : ‖hVec‖ = 1) (hgrad : spatialGrad F r t ≠ 0) (hlt : |sinHorizAngle F hVec r t| < 1) :
    Orthonormal ℝ ![isoNormal F r t, tanProjVert F hVec r t, horizTangent F hVec r t] := by
  set N := isoNormal F r t; set s := sinHorizAngle F hVec r t; set c := cosHorizAngle F hVec r t
  set htan := tanProjVert F hVec r t with hhtan
  set τ := horizTangent F hVec r t with hτ
  have hN := norm_isoNormal hgrad
  have hcpos := cosHorizAngle_pos_of_abs_lt hlt
  have hsc := sinHorizAngle_sq_add_cosHorizAngle_sq hh hgrad
  have hinner : ⟪N, hVec⟫ = s := rfl
  have hN_htan : ⟪N, htan⟫ = 0 := by
    rw [hhtan, tanProjVert_def, real_inner_smul_right, inner_sub_right, hinner,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hN, one_pow, mul_one, sub_self, mul_zero]
  have hN_τ : ⟪N, τ⟫ = 0 := by
    rw [hτ, horizTangent_def, real_inner_smul_right, inner_cross3_self, mul_zero]
  have hhtan_τ : ⟪htan, τ⟫ = 0 := by
    rw [hhtan, tanProjVert_def, hτ, horizTangent_def, real_inner_smul_left, real_inner_smul_right,
      inner_sub_left, real_inner_smul_left, inner_self_cross3, inner_cross3_self,
      mul_zero, sub_zero, mul_zero, mul_zero]
  have hhtan_norm : ‖htan‖ = 1 := by
    have hsq : ‖htan‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq (x := htan), hhtan, tanProjVert_def,
        real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
        inner_sub_right, real_inner_self_eq_norm_sq (x := hVec), hh,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq (x := isoNormal F r t), hN,
        real_inner_comm (isoNormal F r t) hVec, ← sinHorizAngle_def]
      field_simp [hcpos.ne']; linear_combination -hsc
    have hnn : 0 ≤ ‖htan‖ := norm_nonneg htan
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith)
  have hτ_norm : ‖τ‖ = 1 := by
    have hsq : ‖τ‖ ^ 2 = 1 := by
      rw [hτ, horizTangent_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hcpos, mul_pow,
        inv_pow]
      have hcr : ‖cross3 hVec N‖ ^ 2 = c ^ 2 := by
        have hlag := norm_sq_cross3_add_inner_sq hVec N
        rw [hh, hN, real_inner_comm, hinner] at hlag; linarith
      rw [hcr, inv_mul_cancel₀ (pow_ne_zero 2 hcpos.ne')]
    have hnn : 0 ≤ ‖τ‖ := norm_nonneg τ
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith)
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · simp [N, hN]
  · simp [N, htan, hN_htan]
  · simp [N, τ, hN_τ]
  · simpa [N, htan, real_inner_comm] using hN_htan
  · simp [htan, hhtan_norm]
  · simp [htan, τ, hhtan_τ]
  · simpa [N, τ, real_inner_comm] using hN_τ
  · simpa [htan, τ, real_inner_comm] using hhtan_τ
  · simp [τ, hτ_norm]

theorem isosurfaceFrame_repr {F : E3 → ℝ → ℝ} {hVec r : E3} {t : ℝ}
    (hh : ‖hVec‖ = 1) (hgrad : spatialGrad F r t ≠ 0) (hlt : |sinHorizAngle F hVec r t| < 1)
    (v : E3) : v = ⟪v, isoNormal F r t⟫ • isoNormal F r t +
      ⟪v, tanProjVert F hVec r t⟫ • tanProjVert F hVec r t +
      ⟪v, horizTangent F hVec r t⟫ • horizTangent F hVec r t := by
  have horth := orthonormal_isosurfaceFrame hh hgrad hlt
  let b := (basisOfOrthonormalOfCardEqFinrank horth (by simp)).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact horth)
  simpa [b, Fin.sum_univ_three, coe_basisOfOrthonormalOfCardEqFinrank, add_assoc,
    real_inner_comm v] using (b.sum_repr' v).symm

lemma hVec_eq_sin_smul_isoNormal_add_cos_smul_tanProjVert {F : E3 → ℝ → ℝ} {hVec r : E3} {t : ℝ}
    (hlt : |sinHorizAngle F hVec r t| < 1) :
    hVec = sinHorizAngle F hVec r t • isoNormal F r t +
      cosHorizAngle F hVec r t • tanProjVert F hVec r t := by
  rw [tanProjVert_def, smul_smul, mul_inv_cancel₀ (cosHorizAngle_pos_of_abs_lt hlt).ne', one_smul]
  abel

end GeometryAndFrame

/-! ### Nearest intersection maps via the implicit function theorem -/

section NearestIntersections

private def zetaMinPred (F : E3 → ℝ → ℝ) (r : E3) (t δt ζ : ℝ) : Prop :=
  F (r + ζ • isoNormal F r t) (t + δt) = F r t ∧
    ∀ ζ', F (r + ζ' • isoNormal F r t) (t + δt) = F r t → |ζ| ≤ |ζ'|

/-- Nearest intersection coordinate `\zeta(\delta t \mid t, r)` along the normal axis. -/
noncomputable def zetaTimeDisp (F : E3 → ℝ → ℝ) (r : E3) (t δt : ℝ) : ℝ := by
  classical
  exact if ∃ ζ, zetaMinPred F r t δt ζ then Classical.epsilon (zetaMinPred F r t δt) else 0

/-- Nearest intersection point `r_+(\delta t \mid t, r) = r + \zeta(\delta t \mid t, r) N`. -/
noncomputable def rPlus (F : E3 → ℝ → ℝ) (r : E3) (t δt : ℝ) : E3 :=
  r + zetaTimeDisp F r t δt • isoNormal F r t

lemma rPlus_def (F : E3 → ℝ → ℝ) (r : E3) (t δt : ℝ) :
    rPlus F r t δt = r + zetaTimeDisp F r t δt • isoNormal F r t := by rfl

private def xiMinPred (F : E3 → ℝ → ℝ) (r : E3) (t δf ξ : ℝ) : Prop :=
  F (r + ξ • isoNormal F r t) t = F r t + δf ∧
    ∀ ξ', F (r + ξ' • isoNormal F r t) t = F r t + δf → |ξ| ≤ |ξ'|

/-- Nearest intersection coordinate `\xi(\delta f \mid t, r)` along the normal axis. -/
noncomputable def xiFieldDisp (F : E3 → ℝ → ℝ) (r : E3) (t δf : ℝ) : ℝ := by
  classical
  exact if ∃ ξ, xiMinPred F r t δf ξ then Classical.epsilon (xiMinPred F r t δf) else 0

@[simp] lemma zetaTimeDisp_zero (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) : zetaTimeDisp F r t 0 = 0 := by
  classical
  have hex : ∃ ζ, zetaMinPred F r t 0 ζ := ⟨0, ⟨by simp, fun _ _ ↦ by simp⟩⟩
  simp only [zetaTimeDisp, hex, ↓reduceIte]
  simpa using (Classical.epsilon_spec hex).2 0 (by simp)

@[simp] lemma rPlus_zero (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) : rPlus F r t 0 = r := by
  simp [rPlus_def]

@[simp] lemma xiFieldDisp_zero (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) : xiFieldDisp F r t 0 = 0 := by
  classical
  have hex : ∃ ξ, xiMinPred F r t 0 ξ := ⟨0, ⟨by simp, fun _ _ ↦ by simp⟩⟩
  simp only [xiFieldDisp, hex, ↓reduceIte]
  simpa using (Classical.epsilon_spec hex).2 0 (by simp)

private lemma local_min_root_ift {G : ℝ × ℝ → ℝ} {c d : ℝ}
    (hG : ContDiffAt ℝ 2 G (0, 0)) (hG0 : G (0, 0) = 0) (hc : c ≠ 0)
    (hG_fd : HasFDerivAt G (d • fst ℝ ℝ ℝ + c • snd ℝ ℝ ℝ) (0, 0)) :
    let minRoot : ℝ → ℝ := fun x ↦ by
      classical
      exact if ∃ y, G (x, y) = 0 ∧ ∀ y', G (x, y') = 0 → |y| ≤ |y'|
        then Classical.epsilon (fun y ↦ G (x, y) = 0 ∧ ∀ y', G (x, y') = 0 → |y| ≤ |y'|) else 0
    ∃ ψ : ℝ → ℝ, ContDiffAt ℝ 2 ψ 0 ∧ ψ 0 = 0 ∧ HasDerivAt ψ (-d / c) 0 ∧
      minRoot =ᶠ[𝓝 0] ψ ∧ (∀ᶠ x in 𝓝 0, G (x, minRoot x) = 0) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), G p = 0 ↔ minRoot p.1 = p.2) := by
  classical
  intro minRoot
  have h_inr : fderiv ℝ G (0, 0) ∘L inr ℝ ℝ ℝ = toSpanSingleton ℝ c :=
    ContinuousLinearMap.ext fun x ↦ by rw [comp_apply, hG_fd.fderiv]; simp [mul_comm]
  have h_inl : fderiv ℝ G (0, 0) ∘L inl ℝ ℝ ℝ = toSpanSingleton ℝ d :=
    ContinuousLinearMap.ext fun x ↦ by rw [comp_apply, hG_fd.fderiv]; simp [mul_comm]
  have hinv : (fderiv ℝ G (0, 0) ∘L inr ℝ ℝ ℝ).IsInvertible := by
    rw [h_inr]
    exact ⟨ContinuousLinearEquiv.equivOfInverse (toSpanSingleton ℝ c) (toSpanSingleton ℝ c⁻¹)
      (fun x ↦ by simp [hc]) (fun x ↦ by simp [hc]), rfl⟩
  let ψ := hG.implicitFunction (by norm_num) hinv
  have hψ0 : ψ 0 = 0 := hG.implicitFunction_apply_self (by norm_num) hinv
  have hψ_cont : ContDiffAt ℝ 2 ψ 0 := hG.contDiffAt_implicitFunction (by norm_num) hinv
  have hinv1 : (fderiv ℝ G (0, 0) ∘L inr ℝ ℝ ℝ).inverse 1 = c⁻¹ := by
    rw [hinv.inverse_apply_eq, h_inr]; simp [inv_mul_cancel₀ hc]
  have hψ_deriv : HasDerivAt ψ (-d / c) 0 := by
    have hs := (hG.hasStrictFDerivAt_implicitFunction (by norm_num) hinv).hasFDerivAt.hasDerivAt
    convert hs using 1
    simp only [neg_apply, comp_apply, h_inl, toSpanSingleton_apply, smul_eq_mul, one_mul]
    rw [show d = d • (1 : ℝ) from (mul_one d).symm, map_smul, hinv1, smul_eq_mul]; ring
  have hev_iff := hG.eventually_apply_eq_iff_implicitFunction (by norm_num) hinv
  rcases Metric.mem_nhds_iff.mp hev_iff with ⟨ε, hεpos, hε⟩
  have hψ_ball : ∀ᶠ x in 𝓝 0, ψ x ∈ Metric.ball (0 : ℝ) ε :=
    hψ_cont.continuousAt.tendsto (by simpa [hψ0] using Metric.ball_mem_nhds (0 : ℝ) hεpos)
  have hψ_lt : ∀ᶠ x in 𝓝 0, |ψ x| < ε :=
    hψ_ball.mono fun x hx ↦ by simpa [Real.dist_eq] using hx
  have hx_ball : ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ Metric.ball (0 : ℝ) ε :=
    Metric.ball_mem_nhds (0 : ℝ) hεpos
  have hx_lt : ∀ᶠ x in 𝓝 (0 : ℝ), |x| < ε :=
    hx_ball.mono fun x hx ↦ by simpa [Real.dist_eq] using hx
  have hψ_root := hG.eventually_apply_implicitFunction (by norm_num) hinv
  have hev_eq : minRoot =ᶠ[𝓝 0] ψ := by
    filter_upwards [hx_lt, hψ_lt, hψ_root] with x hx hψb hroot
    have hball : ∀ z, |z| ≤ |ψ x| → (x, z) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) ε := fun z hz ↦ by
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_eq_abs,
        Real.norm_eq_abs]
      exact max_lt hx (hz.trans_lt hψb)
    have hmin : G (x, ψ x) = 0 ∧ ∀ y', G (x, y') = 0 → |ψ x| ≤ |y'| := by
      refine ⟨by simpa [hG0] using hroot, fun y' hy' ↦ ?_⟩
      by_cases hle : |y'| ≤ |ψ x|
      · have heq : ψ x = y' := (hε (hball y' hle)).mp (by simpa [hG0] using hy')
        simp [heq]
      · exact (not_le.mp hle).le
    have hex : ∃ y, G (x, y) = 0 ∧ ∀ y', G (x, y') = 0 → |y| ≤ |y'| := ⟨ψ x, hmin⟩
    simp only [minRoot, hex, ↓reduceIte]
    have hspec := Classical.epsilon_spec hex
    exact ((hε (hball _ (hspec.2 (ψ x) hmin.1))).mp (by simpa [hG0] using hspec.1)).symm
  refine ⟨ψ, hψ_cont, hψ0, hψ_deriv, hev_eq, ?_, ?_⟩
  · filter_upwards [hev_eq, hψ_root] with x h1 h2; simpa [h1, hG0] using h2
  · have hfst : ContinuousAt (Prod.fst : ℝ × ℝ → ℝ) ((0 : ℝ), (0 : ℝ)) := continuousAt_fst
    have hev_fst : ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)), minRoot p.1 = ψ p.1 :=
      hfst.tendsto.eventually hev_eq
    filter_upwards [hev_iff, hev_fst] with p hp1 hp2
    simpa [hG0, hp2] using hp1

/-- Local implicit-function theorem characterization of `zetaTimeDisp`. -/
theorem exists_local_zeta_ift {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    ∃ ψ : ℝ → ℝ, ContDiffAt ℝ 2 ψ 0 ∧ ψ 0 = 0 ∧
      HasDerivAt ψ (-timeDerivF F r t / ‖spatialGrad F r t‖) 0 ∧
      zetaTimeDisp F r t =ᶠ[𝓝 0] ψ ∧
      (∀ᶠ δt in 𝓝 0, F (r + zetaTimeDisp F r t δt • isoNormal F r t) (t + δt) = F r t) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
        F (r + p.2 • isoNormal F r t) (t + p.1) = F r t ↔ zetaTimeDisp F r t p.1 = p.2) := by
  let N := isoNormal F r t
  let g : ℝ × ℝ → E3 × ℝ := fun p ↦ (r + p.2 • N, t + p.1)
  let Ξ : ℝ × ℝ → ℝ := fun p ↦ Function.uncurry F (g p) - F r t
  have hg : ContDiff ℝ 2 g :=
    (contDiff_const.add (contDiff_snd.smul contDiff_const)).prodMk (contDiff_const.add contDiff_fst)
  have hg0 : g ((0 : ℝ), (0 : ℝ)) = (r, t) := by simp [g]
  have hFg : ContDiffAt ℝ 2 (fun p ↦ Function.uncurry F (g p)) ((0 : ℝ), (0 : ℝ)) := by
    rw [← hg0] at hF; exact hF.comp ((0 : ℝ), (0 : ℝ)) hg.contDiffAt
  have hΞ : ContDiffAt ℝ 2 Ξ ((0 : ℝ), (0 : ℝ)) := hFg.sub contDiffAt_const
  have hg_fd : HasFDerivAt g ((snd ℝ ℝ ℝ).smulRight N |>.prod (fst ℝ ℝ ℝ)) ((0 : ℝ), (0 : ℝ)) := by
    refine (((hasFDerivAt_const r ((0 : ℝ), (0 : ℝ))).add ((hasFDerivAt_snd).smul_const N)).prodMk
      ((hasFDerivAt_const t ((0 : ℝ), (0 : ℝ))).add hasFDerivAt_fst)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp)
  have hΞ_fd : HasFDerivAt Ξ
      (timeDerivF F r t • fst ℝ ℝ ℝ + ‖spatialGrad F r t‖ • snd ℝ ℝ ℝ) ((0 : ℝ), (0 : ℝ)) := by
    have hFf : HasFDerivAt (Function.uncurry F)
        ((innerSL ℝ (spatialGrad F r t)).comp (fst ℝ E3 ℝ) + timeDerivF F r t • snd ℝ E3 ℝ)
        (g ((0 : ℝ), (0 : ℝ))) := by
      rw [hg0]; exact hasFDerivAt_field (hF.differentiableAt two_ne_zero)
    refine ((hFf.comp ((0 : ℝ), (0 : ℝ)) hg_fd).sub
      (hasFDerivAt_const (F r t) ((0 : ℝ), (0 : ℝ)))).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ ?_)
    simp only [add_comp, smul_comp, snd_comp_prod, sub_zero, add_apply, comp_apply,
      ContinuousLinearMap.prod_apply, smulRight_apply, coe_snd', coe_fst', map_smul,
      coe_innerSL_apply, smul_eq_mul, smul_apply, N, inner_spatialGrad_isoNormal]
    rw [add_comm, mul_comm b]
  rcases local_min_root_ift hΞ (by simp [Ξ, g]) (norm_ne_zero_iff.mpr hgrad) hΞ_fd with
    ⟨ψ, hψ_cont, hψ0, hψ_deriv, hev_eq, hroot, hiff⟩
  have hmin_eq : (fun x ↦ by
      classical
      exact if ∃ y, Ξ (x, y) = 0 ∧ ∀ y', Ξ (x, y') = 0 → |y| ≤ |y'|
        then Classical.epsilon (fun y ↦ Ξ (x, y) = 0 ∧ ∀ y', Ξ (x, y') = 0 → |y| ≤ |y'|)
        else 0) = zetaTimeDisp F r t := by
    funext x; classical
    have hpred : (fun y ↦ Ξ (x, y) = 0 ∧ ∀ y', Ξ (x, y') = 0 → |y| ≤ |y'|) =
        zetaMinPred F r t x :=
      funext fun y ↦ propext (by simp [Ξ, g, N, zetaMinPred, sub_eq_zero])
    have hex : (∃ y, Ξ (x, y) = 0 ∧ ∀ y', Ξ (x, y') = 0 → |y| ≤ |y'|) ↔
        ∃ ζ, zetaMinPred F r t x ζ :=
      exists_congr fun y ↦ iff_of_eq (congrFun hpred y)
    rw [zetaTimeDisp]
    exact if_congr hex (congrArg Classical.epsilon hpred) rfl
  rw [hmin_eq] at hev_eq hroot hiff
  refine ⟨ψ, hψ_cont, hψ0, hψ_deriv, hev_eq, ?_, ?_⟩
  · filter_upwards [hroot] with δt hδ; simpa [Ξ, g, N, sub_eq_zero] using hδ
  · filter_upwards [hiff] with p hp; simpa [Ξ, g, N, sub_eq_zero] using hp

/-- Local implicit-function theorem characterization of `xiFieldDisp`. -/
theorem exists_local_xi_ift {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    ∃ ψ : ℝ → ℝ, ContDiffAt ℝ 2 ψ 0 ∧ ψ 0 = 0 ∧ HasDerivAt ψ ‖spatialGrad F r t‖⁻¹ 0 ∧
      xiFieldDisp F r t =ᶠ[𝓝 0] ψ ∧
      (∀ᶠ δf in 𝓝 0, F (r + xiFieldDisp F r t δf • isoNormal F r t) t = F r t + δf) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
        F (r + p.2 • isoNormal F r t) t = F r t + p.1 ↔ xiFieldDisp F r t p.1 = p.2) := by
  let N := isoNormal F r t
  let g : ℝ × ℝ → E3 × ℝ := fun p ↦ (r + p.2 • N, t)
  let Υ : ℝ × ℝ → ℝ := fun p ↦ Function.uncurry F (g p) - F r t - p.1
  have hg : ContDiff ℝ 2 g :=
    (contDiff_const.add (contDiff_snd.smul contDiff_const)).prodMk contDiff_const
  have hg0 : g ((0 : ℝ), (0 : ℝ)) = (r, t) := by simp [g]
  have hFg : ContDiffAt ℝ 2 (fun p ↦ Function.uncurry F (g p)) ((0 : ℝ), (0 : ℝ)) := by
    rw [← hg0] at hF; exact hF.comp ((0 : ℝ), (0 : ℝ)) hg.contDiffAt
  have hΥ : ContDiffAt ℝ 2 Υ ((0 : ℝ), (0 : ℝ)) :=
    (hFg.sub contDiffAt_const).sub contDiffAt_fst
  have hg_fd : HasFDerivAt g ((snd ℝ ℝ ℝ).smulRight N |>.prod 0) ((0 : ℝ), (0 : ℝ)) := by
    refine (((hasFDerivAt_const r ((0 : ℝ), (0 : ℝ))).add ((hasFDerivAt_snd).smul_const N)).prodMk
      (hasFDerivAt_const t ((0 : ℝ), (0 : ℝ)))).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp)
  have hΥ_fd : HasFDerivAt Υ
      ((-1 : ℝ) • fst ℝ ℝ ℝ + ‖spatialGrad F r t‖ • snd ℝ ℝ ℝ) ((0 : ℝ), (0 : ℝ)) := by
    have hFf : HasFDerivAt (Function.uncurry F)
        ((innerSL ℝ (spatialGrad F r t)).comp (fst ℝ E3 ℝ) + timeDerivF F r t • snd ℝ E3 ℝ)
        (g ((0 : ℝ), (0 : ℝ))) := by
      rw [hg0]; exact hasFDerivAt_field (hF.differentiableAt two_ne_zero)
    refine (((hFf.comp ((0 : ℝ), (0 : ℝ)) hg_fd).sub
      (hasFDerivAt_const (F r t) ((0 : ℝ), (0 : ℝ)))).sub hasFDerivAt_fst).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ ?_)
    simp [N, inner_spatialGrad_isoNormal]; ring
  rcases local_min_root_ift hΥ (by simp [Υ, g]) (norm_ne_zero_iff.mpr hgrad) hΥ_fd with
    ⟨ψ, hψ_cont, hψ0, hψ_deriv, hev_eq, hroot, hiff⟩
  have hsub : ∀ a b c : ℝ, a - b = c ↔ a = b + c :=
    fun a b c ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hmin_eq : (fun x ↦ by
      classical
      exact if ∃ y, Υ (x, y) = 0 ∧ ∀ y', Υ (x, y') = 0 → |y| ≤ |y'|
        then Classical.epsilon (fun y ↦ Υ (x, y) = 0 ∧ ∀ y', Υ (x, y') = 0 → |y| ≤ |y'|)
        else 0) = xiFieldDisp F r t := by
    funext x; classical
    have hpred : (fun y ↦ Υ (x, y) = 0 ∧ ∀ y', Υ (x, y') = 0 → |y| ≤ |y'|) =
        xiMinPred F r t x :=
      funext fun y ↦ propext (by simp [Υ, g, N, xiMinPred, hsub])
    have hex : (∃ y, Υ (x, y) = 0 ∧ ∀ y', Υ (x, y') = 0 → |y| ≤ |y'|) ↔
        ∃ ξ, xiMinPred F r t x ξ :=
      exists_congr fun y ↦ iff_of_eq (congrFun hpred y)
    rw [xiFieldDisp]
    exact if_congr hex (congrArg Classical.epsilon hpred) rfl
  rw [hmin_eq] at hev_eq hroot hiff
  refine ⟨ψ, hψ_cont, hψ0, ?_, hev_eq, ?_, ?_⟩
  · simpa [neg_div, one_div] using hψ_deriv
  · filter_upwards [hroot] with δf hδ
    simpa [Υ, g, N, sub_eq_zero, hsub] using hδ
  · filter_upwards [hiff] with p hp
    simpa [Υ, g, N, sub_eq_zero, hsub] using hp

theorem contDiffAt_zetaTimeDisp {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    ContDiffAt ℝ 2 (zetaTimeDisp F r t) 0 :=
  let ⟨_, hcont, _, _, hev, _, _⟩ := exists_local_zeta_ift hF hgrad
  hcont.congr_of_eventuallyEq hev

theorem hasDerivAt_zetaTimeDisp {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    HasDerivAt (zetaTimeDisp F r t) (-timeDerivF F r t / ‖spatialGrad F r t‖) 0 :=
  let ⟨_, _, h0, hd, hev, _, _⟩ := exists_local_zeta_ift hF hgrad
  hd.congr_of_eventuallyEq (by simpa [h0] using hev)

theorem contDiffAt_xiFieldDisp {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    ContDiffAt ℝ 2 (xiFieldDisp F r t) 0 :=
  let ⟨_, hcont, _, _, hev, _, _⟩ := exists_local_xi_ift hF hgrad
  hcont.congr_of_eventuallyEq hev

theorem hasDerivAt_xiFieldDisp {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    HasDerivAt (xiFieldDisp F r t) ‖spatialGrad F r t‖⁻¹ 0 :=
  let ⟨_, _, h0, hd, hev, _, _⟩ := exists_local_xi_ift hF hgrad
  hd.congr_of_eventuallyEq (by simpa [h0] using hev)

end NearestIntersections

/-! ### Field invariants, regularity on `U`, and Theorem `\ref{lem.relation}` -/

section FieldInvariants

/-- Front velocity `\lambda(r, t) = \lim_{\delta t \to 0} \zeta(\delta t \mid t, r)/\delta t`. -/
noncomputable def frontVel (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) : ℝ :=
  deriv (zetaTimeDisp F r t) 0
lemma frontVel_def (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) :
    frontVel F r t = deriv (zetaTimeDisp F r t) 0 := by rfl

/-- Spatial density `\rho(r, t) = \|\nabla F(r, t)\|` of the isosurfaces `\eqref{spat.den}`. -/
noncomputable def spatialDensity (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) : ℝ := ‖spatialGrad F r t‖
lemma spatialDensity_def (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) :
    spatialDensity F r t = ‖spatialGrad F r t‖ := by rfl

lemma spatialDensity_ne_zero {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ} (hgrad : spatialGrad F r t ≠ 0) :
    spatialDensity F r t ≠ 0 := norm_ne_zero_iff.mpr hgrad

/-- Proportional time growth rate `g_\rho(r, t)` of the spatial density `\eqref{vrho.def}`. -/
noncomputable def densityTimeGrowth (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) : ℝ :=
  (spatialDensity F r t)⁻¹ * deriv (fun δt ↦ spatialDensity F (rPlus F r t δt) (t + δt)) 0
lemma densityTimeGrowth_def (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) :
    densityTimeGrowth F r t =
      (spatialDensity F r t)⁻¹ * deriv (fun δt ↦ spatialDensity F (rPlus F r t δt) (t + δt)) 0 :=
  by rfl

/-- Orbital angular velocity `\vec{\omega}(r, t)` of the unit normal `\eqref{n=omega}`. -/
noncomputable def orbitalAngVel (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) : E3 :=
  cross3 (isoNormal F r t) (deriv (fun δt ↦ isoNormal F (rPlus F r t δt) (t + δt)) 0)
lemma orbitalAngVel_def (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) :
    orbitalAngVel F r t =
      cross3 (isoNormal F r t) (deriv (fun δt ↦ isoNormal F (rPlus F r t δt) (t + δt)) 0) :=
  by rfl

/-- Front acceleration `\alpha(r, t)` of the isosurface `\eqref{alpha_def}`. -/
noncomputable def frontAccel (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) : ℝ :=
  deriv (fun δt ↦ frontVel F (rPlus F r t δt) (t + δt)) 0
lemma frontAccel_def (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) :
    frontAccel F r t = deriv (fun δt ↦ frontVel F (rPlus F r t δt) (t + δt)) 0 := by rfl

/-- Shape operator `\mathscr{S}_{r,t}(T) = -D_T N(r, t)`. -/
noncomputable def shapeOp (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) (T : E3) : E3 :=
  -deriv (fun s : ℝ ↦ isoNormal F (r + s • T) t) 0
lemma shapeOp_def (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) (T : E3) :
    shapeOp F r t T = -deriv (fun s : ℝ ↦ isoNormal F (r + s • T) t) 0 := by rfl

/-- Second fundamental form `\bm{II}[T; T] = \langle \mathscr{S}_{r,t}(T), T \rangle`. -/
noncomputable def secondFundForm (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) (T : E3) : ℝ :=
  ⟪shapeOp F r t T, T⟫
lemma secondFundForm_def (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) (T : E3) :
    secondFundForm F r t T = ⟪shapeOp F r t T, T⟫ := by rfl

/-- Tangential proportional gradient `\nabla\!\!\!\!\nabla \rho(r, t)` `\eqref{beta_def}`. -/
noncomputable def densityTangentialGrad (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) : E3 :=
  (spatialDensity F r t)⁻¹ •
    tangentProj3 (isoNormal F r t) (gradient (fun q ↦ spatialDensity F q t) r)
lemma densityTangentialGrad_def (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) :
    densityTangentialGrad F r t = (spatialDensity F r t)⁻¹ •
      tangentProj3 (isoNormal F r t) (gradient (fun q ↦ spatialDensity F q t) r) := by rfl

/-- Normal proportional growth rate `n_\rho(r, t)` of the density `\eqref{njrm_def}`. -/
noncomputable def densityNormalGrowth (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) : ℝ :=
  (spatialDensity F r t)⁻¹ * deriv (fun s : ℝ ↦ spatialDensity F (r + s • isoNormal F r t) t) 0
lemma densityNormalGrowth_def (F : E3 → ℝ → ℝ) (r : E3) (t : ℝ) :
    densityNormalGrowth F r t =
      (spatialDensity F r t)⁻¹ *
        deriv (fun s : ℝ ↦ spatialDensity F (r + s • isoNormal F r t) t) 0 := by rfl

theorem frontVel_eq {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    frontVel F r t = -timeDerivF F r t / ‖spatialGrad F r t‖ :=
  (hasDerivAt_zetaTimeDisp hF hgrad).deriv

theorem hasDerivAt_rPlus {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    HasDerivAt (rPlus F r t) (frontVel F r t • isoNormal F r t) 0 := by
  rw [frontVel_eq hF hgrad]
  change HasDerivAt (fun δt ↦ r + zetaTimeDisp F r t δt • isoNormal F r t) _ (0 : ℝ)
  simpa using ((hasDerivAt_zetaTimeDisp hF hgrad).smul_const (isoNormal F r t)).const_add r

theorem frontVel_tendsto {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    Tendsto (fun δt ↦ zetaTimeDisp F r t δt / δt) (𝓝[≠] 0) (𝓝 (frontVel F r t)) := by
  have hd := hasDerivAt_zetaTimeDisp hF hgrad
  rw [← frontVel_eq hF hgrad, hasDerivAt_iff_tendsto_slope_zero] at hd
  simpa [div_eq_inv_mul] using hd

theorem spatialDensity_tendsto {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    Tendsto (fun δf ↦ δf / xiFieldDisp F r t δf) (𝓝[≠] 0) (𝓝 (spatialDensity F r t)) := by
  have hd := (hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_xiFieldDisp hF hgrad)).inv₀
    (inv_ne_zero (norm_ne_zero_iff.mpr hgrad))
  rw [spatialDensity_def]
  convert hd.congr' (Eventually.of_forall fun x ↦ ?_) using 2
  · simp
  · rw [xiFieldDisp_zero, sub_zero, zero_add, smul_eq_mul, mul_inv, inv_inv, div_eq_mul_inv,
      mul_comm]

theorem rPlus_hasDerivAt {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    HasDerivAt (fun θ ↦ rPlus F r t (θ - t)) (frontVel F r t • isoNormal F r t) t := by
  let g : ℝ → ℝ := fun θ ↦ θ - t
  have hg : HasDerivAt g 1 t := (hasDerivAt_id' t).sub_const t
  have hd0 : HasDerivAt (rPlus F r t) (frontVel F r t • isoNormal F r t) (g t) := by
    simp only [g, sub_self]; exact hasDerivAt_rPlus hF hgrad
  have hθ := hd0.scomp t hg
  rw [one_smul] at hθ
  exact hθ

theorem contDiffAt_spatialDensity {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    ContDiffAt ℝ 1 (fun p : E3 × ℝ ↦ spatialDensity F p.1 p.2) (r, t) :=
  (contDiffAt_spatialGrad hF).norm ℝ hgrad

theorem hasFDerivAt_spatialDensity {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    HasFDerivAt (fun p : E3 × ℝ ↦ spatialDensity F p.1 p.2)
      ((innerSL ℝ (isoNormal F r t)).comp ((spatialHess F r t).comp (fst ℝ E3 ℝ) +
        (snd ℝ E3 ℝ).smulRight (gradTimeDerivF F r t))) (r, t) := by
  have hsqrt := (Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hgrad))).comp_hasFDerivAt
    (r, t) (hasFDerivAt_spatialGrad hF).norm_sq
  have heq : ((fun x ↦ √x) ∘ fun p : E3 × ℝ ↦ ‖spatialGrad F p.1 p.2‖ ^ 2) =
      fun p : E3 × ℝ ↦ spatialDensity F p.1 p.2 := funext fun p ↦ Real.sqrt_sq (norm_nonneg _)
  rw [heq] at hsqrt
  refine hsqrt.congr_fderiv (ContinuousLinearMap.ext fun ⟨dr, dt⟩ ↦ ?_)
  simp only [comp_apply, add_apply, smul_apply, smulRight_apply, coe_fst', coe_snd',
    innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Real.sqrt_sq (norm_nonneg _),
    isoNormal_def, real_inner_smul_left]
  field_simp [norm_ne_zero_iff.mpr hgrad]

theorem contDiffAt_isoNormal {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    ContDiffAt ℝ 1 (fun p : E3 × ℝ ↦ isoNormal F p.1 p.2) (r, t) :=
  ((contDiffAt_spatialDensity hF hgrad).inv (spatialDensity_ne_zero hgrad)).smul
    (contDiffAt_spatialGrad hF)

theorem hasFDerivAt_isoNormal {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    HasFDerivAt (fun p : E3 × ℝ ↦ isoNormal F p.1 p.2)
      ((spatialDensity F r t)⁻¹ •
        ((ContinuousLinearMap.id ℝ E3 -
          (innerSL ℝ (isoNormal F r t)).smulRight (isoNormal F r t)).comp
          ((spatialHess F r t).comp (fst ℝ E3 ℝ) +
            (snd ℝ E3 ℝ).smulRight (gradTimeDerivF F r t)))) (r, t) := by
  have hsm := ((hasFDerivAt_inv (spatialDensity_ne_zero hgrad)).comp (r, t)
    (hasFDerivAt_spatialDensity hF hgrad)).smul (hasFDerivAt_spatialGrad hF)
  refine hsm.congr_fderiv (ContinuousLinearMap.ext fun ⟨dr, dt⟩ ↦ ?_)
  set w := spatialHess F r t dr + dt • gradTimeDerivF F r t
  set ρ := spatialDensity F r t; set N := isoNormal F r t
  have hρ0 : ρ ≠ 0 := spatialDensity_ne_zero hgrad
  have hgrad_eq : spatialGrad F r t = ρ • N := by
    dsimp only [ρ, N]
    rw [isoNormal_def, spatialDensity_def, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hgrad), one_smul]
  have hρinv : ((fun x : ℝ ↦ x⁻¹) ∘ fun p : E3 × ℝ ↦ spatialDensity F p.1 p.2) (r, t) = ρ⁻¹ := rfl
  simp only [smul_apply, comp_apply, sub_apply, id_apply, smulRight_apply, innerSL_apply_apply,
    add_apply, coe_fst', coe_snd', toSpanSingleton_apply, smul_eq_mul, hgrad_eq, neg_inv, smul_sub,
    smul_smul, hρinv]
  have hc : ⟪N, w⟫ * (-ρ ^ 2)⁻¹ * ρ = -(ρ⁻¹ * ⟪N, w⟫) := by rw [inv_neg]; field_simp [hρ0]
  rw [hc, neg_smul]; dsimp only [w]
  exact (sub_eq_add_neg _ _).symm

theorem contDiffAt_frontVel {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    ContDiffAt ℝ 1 (fun p : E3 × ℝ ↦ frontVel F p.1 p.2) (r, t) := by
  have hev : (fun p : E3 × ℝ ↦ frontVel F p.1 p.2) =ᶠ[𝓝 (r, t)]
      fun p ↦ -timeDerivF F p.1 p.2 * (spatialDensity F p.1 p.2)⁻¹ := by
    filter_upwards [(hF.eventually (by simp) :
      ∀ᶠ p in 𝓝 (r, t), ContDiffAt ℝ 2 (Function.uncurry F) p),
      (contDiffAt_spatialGrad hF).continuousAt.eventually_ne hgrad] with p hp hpg
    rw [frontVel_eq hp hpg, spatialDensity_def, div_eq_mul_inv]
  exact ((contDiffAt_timeDerivF hF).neg.mul
    ((contDiffAt_spatialDensity hF hgrad).inv (spatialDensity_ne_zero hgrad))).congr_of_eventuallyEq
    hev

theorem hasFDerivAt_frontVel {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    HasFDerivAt (fun p : E3 × ℝ ↦ frontVel F p.1 p.2)
      (-(spatialDensity F r t)⁻¹ •
        ((innerSL ℝ (gradTimeDerivF F r t +
          frontVel F r t • spatialHess F r t (isoNormal F r t))).comp (fst ℝ E3 ℝ) +
          (secondTimeDerivF F r t +
            frontVel F r t * ⟪gradTimeDerivF F r t, isoNormal F r t⟫) • snd ℝ E3 ℝ)) (r, t) := by
  have hev : (fun p : E3 × ℝ ↦ frontVel F p.1 p.2) =ᶠ[𝓝 (r, t)]
      fun p ↦ -timeDerivF F p.1 p.2 * (spatialDensity F p.1 p.2)⁻¹ := by
    filter_upwards [(hF.eventually (by simp) :
      ∀ᶠ p in 𝓝 (r, t), ContDiffAt ℝ 2 (Function.uncurry F) p),
      (contDiffAt_spatialGrad hF).continuousAt.eventually_ne hgrad] with p hp hpg
    rw [frontVel_eq hp hpg, spatialDensity_def, div_eq_mul_inv]
  have hmul := (hasFDerivAt_timeDerivF hF).neg.mul
    ((hasFDerivAt_inv (spatialDensity_ne_zero hgrad)).comp (r, t)
      (hasFDerivAt_spatialDensity hF hgrad))
  refine (hmul.congr_of_eventuallyEq hev).congr_fderiv (ContinuousLinearMap.ext fun ⟨dr, dt⟩ ↦ ?_)
  set ρ := spatialDensity F r t; set N := isoNormal F r t; set lam0 := frontVel F r t
  have hρ0 : ρ ≠ 0 := spatialDensity_ne_zero hgrad
  have hft : (-fun p : E3 × ℝ ↦ timeDerivF F p.1 p.2) (r, t) = lam0 * ρ := by
    change -timeDerivF F r t = lam0 * ρ
    dsimp only [lam0, ρ]; rw [frontVel_eq hF hgrad, spatialDensity_def]; field_simp [hρ0]
  have hρinv : ((fun x : ℝ ↦ x⁻¹) ∘ fun p : E3 × ℝ ↦ spatialDensity F p.1 p.2) (r, t) = ρ⁻¹ := rfl
  have hsymm : ⟪N, spatialHess F r t dr⟫ = ⟪spatialHess F r t N, dr⟫ := by
    rw [real_inner_comm, inner_spatialHess_symm hF N dr]
  simp only [add_apply, comp_apply, coe_fst', coe_snd', innerSL_apply_apply, smul_apply,
    smulRight_apply, toSpanSingleton_apply, smul_eq_mul, neg_inv, neg_apply, hft, hρinv,
    inner_add_left, real_inner_smul_left, inner_add_right, real_inner_smul_right, hsymm,
    real_inner_comm N (gradTimeDerivF F r t)]
  rw [inv_neg]; field_simp [hρ0]; ring

theorem contDiffOn_invariants {F : E3 → ℝ → ℝ} {U WZ : Set (E3 × ℝ)}
    (hAss : AssSmoothn F U WZ) :
    ContDiffOn ℝ 1 (fun p : E3 × ℝ ↦ spatialDensity F p.1 p.2) U ∧
      ContDiffOn ℝ 1 (fun p : E3 × ℝ ↦ isoNormal F p.1 p.2) U ∧
      ContDiffOn ℝ 1 (fun p : E3 × ℝ ↦ frontVel F p.1 p.2) U := by
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩ <;>
    have hpF := (hAss.2.2.1 p hp).contDiffAt (hAss.1.mem_nhds hp)
  · exact (contDiffAt_spatialDensity hpF (hAss.2.2.2 p hp)).contDiffWithinAt
  · exact (contDiffAt_isoNormal hpF (hAss.2.2.2 p hp)).contDiffWithinAt
  · exact (contDiffAt_frontVel hpF (hAss.2.2.2 p hp)).contDiffWithinAt

private lemma hasDerivAt_along_rPlus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ} {φ : E3 × ℝ → E} {φ' : E3 × ℝ →L[ℝ] E}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0)
    (hφ : HasFDerivAt φ φ' (r, t)) :
    HasDerivAt (fun δt ↦ φ (rPlus F r t δt, t + δt))
      (φ' (frontVel F r t • isoNormal F r t, 1)) 0 := by
  have hpath : HasDerivAt (fun δt ↦ (rPlus F r t δt, t + δt))
      (frontVel F r t • isoNormal F r t, (1 : ℝ)) (0 : ℝ) := by
    simpa using ((hasDerivAt_rPlus hF hgrad).hasFDerivAt.prodMk
      ((hasDerivAt_id' (0 : ℝ)).const_add t).hasFDerivAt).hasDerivAt
  have hφ0 : HasFDerivAt φ φ' (rPlus F r t 0, t + 0) := by simpa using hφ
  exact hφ0.comp_hasDerivAt (0 : ℝ) hpath

theorem densityTimeGrowth_eq {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    densityTimeGrowth F r t =
      ⟪gradTimeDerivF F r t + frontVel F r t • spatialHess F r t (isoNormal F r t),
        isoNormal F r t⟫ / ‖spatialGrad F r t‖ := by
  have hd := hasDerivAt_along_rPlus hF hgrad (hasFDerivAt_spatialDensity hF hgrad)
  rw [densityTimeGrowth_def, hd.deriv, spatialDensity_def]
  simp only [comp_apply, add_apply, coe_fst', coe_snd', smulRight_apply, innerSL_apply_apply,
    one_smul, map_smul]
  rw [real_inner_comm, add_comm, div_eq_inv_mul]

theorem densityTimeGrowth_tendsto {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    Tendsto (fun δt ↦ (spatialDensity F (rPlus F r t δt) (t + δt) - spatialDensity F r t) /
      (spatialDensity F r t * δt)) (𝓝[≠] 0) (𝓝 (densityTimeGrowth F r t)) := by
  have hd := hasDerivAt_along_rPlus hF hgrad (hasFDerivAt_spatialDensity hF hgrad)
  have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp hd).const_mul (spatialDensity F r t)⁻¹
  rw [← hd.deriv] at hlim
  simpa [densityTimeGrowth_def, smul_eq_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    using hlim

theorem orbitalAngVel_eq {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    orbitalAngVel F r t = cross3 (isoNormal F r t) (‖spatialGrad F r t‖⁻¹ •
      (gradTimeDerivF F r t + frontVel F r t • spatialHess F r t (isoNormal F r t))) := by
  have hd := hasDerivAt_along_rPlus hF hgrad (hasFDerivAt_isoNormal hF hgrad)
  rw [orbitalAngVel_def, hd.deriv]
  simp only [smul_apply, comp_apply, sub_apply, id_apply, smulRight_apply, innerSL_apply_apply,
    add_apply, coe_fst', coe_snd', one_smul, map_smul]
  rw [show (spatialDensity F r t)⁻¹ •
      (frontVel F r t • (spatialHess F r t) (isoNormal F r t) + gradTimeDerivF F r t -
        ⟪isoNormal F r t, frontVel F r t • (spatialHess F r t) (isoNormal F r t) +
          gradTimeDerivF F r t⟫ • isoNormal F r t) =
      ‖spatialGrad F r t‖⁻¹ • tangentProj3 (isoNormal F r t)
        (frontVel F r t • spatialHess F r t (isoNormal F r t) + gradTimeDerivF F r t) by
    rw [spatialDensity_def, tangentProj3_def, real_inner_comm],
    cross3_smul_right, cross3_tangentProj3_left, ← cross3_smul_right, add_comm]

theorem orbitalAngVel_tendsto {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    Tendsto (fun δt ↦ cross3 (isoNormal F r t)
      (δt⁻¹ • (isoNormal F (rPlus F r t δt) (t + δt) - isoNormal F r t)))
      (𝓝[≠] 0) (𝓝 (orbitalAngVel F r t)) := by
  have hd := hasDerivAt_along_rPlus hF hgrad (hasFDerivAt_isoNormal hF hgrad)
  have hlim := hasDerivAt_iff_tendsto_slope_zero.mp hd
  have hcont : ContinuousAt (cross3 (isoNormal F r t))
      (deriv (fun δt ↦ isoNormal F (rPlus F r t δt) (t + δt)) 0) :=
    isBoundedBilinearMap_cross3.continuous_right.continuousAt
  rw [← hd.deriv] at hlim
  rw [orbitalAngVel_def]
  exact (hcont.tendsto.comp hlim).congr (fun _ ↦ by simp)

/-- `\eqref{n=omega1}` derivative of the normal along `r_+`: `N'_+ = \vec{\omega} \times N`. -/
theorem deriv_isoNormal_rPlus {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    HasDerivAt (fun θ ↦ isoNormal F (rPlus F r t (θ - t)) θ)
      (cross3 (orbitalAngVel F r t) (isoNormal F r t)) t := by
  have hd0 := hasDerivAt_along_rPlus hF hgrad (hasFDerivAt_isoNormal hF hgrad)
  dsimp only at hd0
  let g : ℝ → ℝ := fun θ ↦ θ - t
  have hg : HasDerivAt g 1 t := (hasDerivAt_id' t).sub_const t
  have hd0' : HasDerivAt (fun δt ↦ isoNormal F (rPlus F r t δt) (t + δt))
      (((spatialDensity F r t)⁻¹ •
        ((ContinuousLinearMap.id ℝ E3 -
          (innerSL ℝ (isoNormal F r t)).smulRight (isoNormal F r t)).comp
          ((spatialHess F r t).comp (fst ℝ E3 ℝ) +
            (snd ℝ E3 ℝ).smulRight (gradTimeDerivF F r t))))
        (frontVel F r t • isoNormal F r t, 1)) (g t) := by
    simp only [g, sub_self]; exact hd0
  have hθ := hd0'.scomp t hg
  have heq : ((fun δt ↦ isoNormal F (rPlus F r t δt) (t + δt)) ∘ g) =
      fun θ ↦ isoNormal F (rPlus F r t (θ - t)) θ := funext fun θ ↦ by simp [g, add_sub_cancel]
  rw [heq, one_smul] at hθ
  convert hθ using 1
  set N := isoNormal F r t
  set dN := deriv (fun δt ↦ isoNormal F (rPlus F r t δt) (t + δt)) 0
  have hdN_orth : ⟪N, dN⟫ = 0 := by
    have hev : ∀ᶠ δt in 𝓝 (0 : ℝ), ‖isoNormal F (rPlus F r t δt) (t + δt)‖ ^ 2 = 1 := by
      have hp : ContinuousAt (fun δt ↦ (rPlus F r t δt, t + δt)) 0 :=
        ((hasDerivAt_rPlus hF hgrad).continuousAt).prodMk (continuousAt_const.add continuousAt_id)
      have hp0 : (rPlus F r t 0, t + 0) = (r, t) := by simp
      have hc1 : ContinuousAt (fun δt ↦ spatialGrad F (rPlus F r t δt) (t + δt)) 0 :=
        ContinuousAt.comp (g := fun p : E3 × ℝ ↦ spatialGrad F p.1 p.2)
          (by simpa [hp0] using (contDiffAt_spatialGrad hF).continuousAt) hp
      filter_upwards [hc1.eventually_ne (by simpa using hgrad)] with δt hne
      rw [norm_isoNormal hne, one_pow]
    have hns := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev
    have h0 : 2 * ⟪N, dN⟫ = 0 := by
      have hu := hd0.norm_sq.unique hns
      rw [rPlus_zero, add_zero, ← hd0.deriv] at hu
      exact hu
    linarith
  rw [orbitalAngVel_def, cross3_anticomm (cross3 N dN) N, cross3_cross3_eq,
    real_inner_self_eq_norm_sq, norm_isoNormal hgrad, one_pow, one_smul, hdN_orth, zero_smul,
    zero_sub, neg_neg, ← hd0.deriv]

theorem frontAccel_eq {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    frontAccel F r t =
      -(secondTimeDerivF F r t + frontVel F r t * ⟪gradTimeDerivF F r t, isoNormal F r t⟫) /
        ‖spatialGrad F r t‖ - frontVel F r t * densityTimeGrowth F r t := by
  have hd := hasDerivAt_along_rPlus hF hgrad (hasFDerivAt_frontVel hF hgrad)
  rw [frontAccel_def, hd.deriv, densityTimeGrowth_eq hF hgrad]
  simp only [smul_apply, add_apply, comp_apply, coe_fst', coe_snd', innerSL_apply_apply,
    smul_eq_mul, spatialDensity_def, real_inner_smul_right, mul_one]
  ring

theorem frontAccel_tendsto {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    Tendsto (fun δt ↦ (frontVel F (rPlus F r t δt) (t + δt) - frontVel F r t) / δt)
      (𝓝[≠] 0) (𝓝 (frontAccel F r t)) := by
  have hd := hasDerivAt_along_rPlus hF hgrad (hasFDerivAt_frontVel hF hgrad)
  dsimp only at hd
  have hlim := hasDerivAt_iff_tendsto_slope_zero.mp hd
  rw [frontAccel_def, hd.deriv]
  simpa [div_eq_inv_mul] using hlim

theorem shapeOp_eq {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) (T : E3) :
    shapeOp F r t T =
      -(‖spatialGrad F r t‖⁻¹ • tangentProj3 (isoNormal F r t) (spatialHess F r t T)) := by
  have hpath : HasDerivAt (fun s : ℝ ↦ (r + s • T, t)) (T, (0 : ℝ)) (0 : ℝ) := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).smul_const T).const_add r).hasFDerivAt.prodMk
      (hasDerivAt_const (0 : ℝ) t).hasFDerivAt).hasDerivAt
  have hdn : HasFDerivAt (fun p : E3 × ℝ ↦ isoNormal F p.1 p.2)
      ((spatialDensity F r t)⁻¹ •
        ((ContinuousLinearMap.id ℝ E3 -
          (innerSL ℝ (isoNormal F r t)).smulRight (isoNormal F r t)).comp
          ((spatialHess F r t).comp (fst ℝ E3 ℝ) +
            (snd ℝ E3 ℝ).smulRight (gradTimeDerivF F r t)))) (r + (0 : ℝ) • T, t) := by
    simpa using hasFDerivAt_isoNormal hF hgrad
  have hd : HasDerivAt (fun s : ℝ ↦ isoNormal F (r + s • T) t)
      (((spatialDensity F r t)⁻¹ •
        ((ContinuousLinearMap.id ℝ E3 -
          (innerSL ℝ (isoNormal F r t)).smulRight (isoNormal F r t)).comp
          ((spatialHess F r t).comp (fst ℝ E3 ℝ) +
            (snd ℝ E3 ℝ).smulRight (gradTimeDerivF F r t)))) (T, (0 : ℝ))) (0 : ℝ) := by
    simpa [Function.comp_def] using hdn.comp_hasDerivAt (0 : ℝ) hpath
  rw [shapeOp_def, hd.deriv]
  simp [spatialDensity_def, tangentProj3_def, real_inner_comm]

theorem secondFundForm_eq {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0)
    {T : E3} (hT : ⟪T, isoNormal F r t⟫ = 0) :
    secondFundForm F r t T = -⟪spatialHess F r t T, T⟫ / ‖spatialGrad F r t‖ := by
  have hT' : ⟪isoNormal F r t, T⟫ = 0 := by rwa [real_inner_comm]
  rw [secondFundForm_def, shapeOp_eq hF hgrad T, inner_neg_left, real_inner_smul_left,
    tangentProj3_def, inner_sub_left, real_inner_smul_left, hT', mul_zero, sub_zero,
    div_eq_inv_mul]
  ring

/-- Geometric interpretation `\label{L930}`: for any `C^2` curve `c` in `S_t(F r t)` through
`r` with `deriv c 0 = T`, `II[T; T] = ⟪N, c''(0)⟫`. -/
theorem secondFundForm_eq_inner_isoNormal_second_deriv {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0)
    {c : ℝ → E3} {T : E3} (hc : ContDiffAt ℝ 2 c 0) (hc0 : c 0 = r) (hc'0 : deriv c 0 = T)
    (hsurf : ∀ᶠ s in 𝓝 0, F (c s) t = F r t) :
    secondFundForm F r t T = ⟪isoNormal F r t, deriv (deriv c) 0⟫ := by
  have hFt : ContDiffAt ℝ 2 (fun q ↦ F q t) r := hF.comp r (contDiffAt_id.prodMk contDiffAt_const)
  have hFt_diff : ∀ᶠ q in 𝓝 r, DifferentiableAt ℝ (fun q' ↦ F q' t) q :=
    (hFt.eventually (by simp) : ∀ᶠ q in 𝓝 r, ContDiffAt ℝ 2 (fun q' ↦ F q' t) q).mono
      fun _ hq ↦ hq.differentiableAt two_ne_zero
  have hc_c1 : ContDiffAt ℝ 1 (deriv c) 0 := by
    have hev : deriv c =ᶠ[𝓝 (0 : ℝ)] fun s ↦ fderiv ℝ c s 1 := Eventually.of_forall fun _ ↦ rfl
    exact ((apply ℝ E3 (1 : ℝ)).contDiff.contDiffAt.comp (0 : ℝ)
      (hc.fderiv_right (m := 1) (by norm_num))).congr_of_eventuallyEq hev
  have hc_diff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ c s :=
    (hc.eventually (by simp) : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 c s).mono fun _ hs ↦
      hs.differentiableAt two_ne_zero
  have hev_inner : ∀ᶠ s in 𝓝 (0 : ℝ), ⟪spatialGrad F (c s) t, deriv c s⟫ = 0 := by
    filter_upwards [hc.continuousAt.eventually (by simpa [hc0] using hFt_diff),
      hc_diff, hsurf.eventually_nhds] with s hFs hsc hsF
    exact (hFs.hasGradientAt.hasFDerivAt.comp_hasDerivAt s hsc.hasDerivAt).unique
      ((hasDerivAt_const s (F r t)).congr_of_eventuallyEq hsF)
  have hT_orth : ⟪T, isoNormal F r t⟫ = 0 := by
    have h0 : ⟪spatialGrad F r t, T⟫ = 0 := by simpa [hc0, hc'0] using hev_inner.self_of_nhds
    rw [real_inner_comm] at h0
    rw [isoNormal_def, real_inner_smul_right, h0, mul_zero]
  have hsg_space : HasFDerivAt (fun q ↦ spatialGrad F q t) (spatialHess F r t) r := by
    convert hasFDerivAt_space_slice (hasFDerivAt_spatialGrad hF) using 1
    exact ContinuousLinearMap.ext fun v ↦ by simp
  have hsg0 : HasFDerivAt (fun q ↦ spatialGrad F q t) (spatialHess F r t) (c 0) := by
    rw [hc0]; exact hsg_space
  have hsg_c : HasDerivAt (fun s ↦ spatialGrad F (c s) t) (spatialHess F r t T) 0 := by
    rw [← hc'0]
    exact hsg0.comp_hasDerivAt (0 : ℝ) (hc.differentiableAt two_ne_zero).hasDerivAt
  have hprod := hasDerivAt_inner_real hsg_c (hc_c1.differentiableAt one_ne_zero).hasDerivAt
  have hzero : HasDerivAt (fun s ↦ ⟪spatialGrad F (c s) t, deriv c s⟫) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev_inner
  have hsum : ⟪spatialGrad F r t, deriv (deriv c) 0⟫ + ⟪spatialHess F r t T, T⟫ = 0 := by
    simpa [hc0, hc'0] using hprod.unique hzero
  rw [secondFundForm_eq hF hgrad hT_orth, isoNormal_def, real_inner_smul_left,
    eq_neg_iff_add_eq_zero.mpr hsum, mul_neg, div_eq_inv_mul]; ring

private lemma gradient_spatialDensity_eq {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    gradient (fun q ↦ spatialDensity F q t) r = spatialHess F r t (isoNormal F r t) := by
  have hd := hasFDerivAt_space_slice (hasFDerivAt_spatialDensity hF hgrad)
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, hd.fderiv, comp_apply, comp_apply, inl_apply, add_apply, comp_apply,
    coe_fst', smulRight_apply, coe_snd', zero_smul, add_zero, innerSL_apply_apply,
    real_inner_comm, inner_spatialHess_symm hF]

private lemma hasDerivAt_spatialDensity_line {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) (v : E3) :
    HasDerivAt (fun s : ℝ ↦ spatialDensity F (r + s • v) t)
      ⟪gradient (fun q ↦ spatialDensity F q t) r, v⟫ 0 := by
  have h1 : HasFDerivAt (fun q ↦ spatialDensity F q t)
      (((innerSL ℝ (isoNormal F r t)).comp ((spatialHess F r t).comp (fst ℝ E3 ℝ) +
        (snd ℝ E3 ℝ).smulRight (gradTimeDerivF F r t))).comp (inl ℝ E3 ℝ)) (r + (0 : ℝ) • v) := by
    simpa using hasFDerivAt_space_slice (hasFDerivAt_spatialDensity hF hgrad)
  have hpath : HasDerivAt (fun s : ℝ ↦ r + s • v) v (0 : ℝ) := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add r
  convert h1.comp_hasDerivAt (0 : ℝ) hpath using 1
  · rfl
  · simp only [comp_apply, inl_apply, add_apply, coe_fst', coe_snd', smulRight_apply, zero_smul,
      add_zero, innerSL_apply_apply]
    rw [gradient_spatialDensity_eq hF hgrad, inner_spatialHess_symm hF, real_inner_comm]

theorem densityTangentialGrad_eq {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    densityTangentialGrad F r t =
      ‖spatialGrad F r t‖⁻¹ •
        tangentProj3 (isoNormal F r t) (spatialHess F r t (isoNormal F r t)) := by
  rw [densityTangentialGrad_def, gradient_spatialDensity_eq hF hgrad, spatialDensity_def]

theorem inner_densityTangentialGrad_eq {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0)
    {T : E3} (hT : ⟪T, isoNormal F r t⟫ = 0) :
    ⟪densityTangentialGrad F r t, T⟫ =
      (spatialDensity F r t)⁻¹ * deriv (fun s : ℝ ↦ spatialDensity F (r + s • T) t) 0 := by
  have hT' : ⟪isoNormal F r t, T⟫ = 0 := by rwa [real_inner_comm]
  have hd := hasDerivAt_spatialDensity_line hF hgrad T
  rw [hd.deriv, densityTangentialGrad_def, real_inner_smul_left, tangentProj3_def, inner_sub_left,
    real_inner_smul_left, hT', mul_zero, sub_zero]

theorem densityTangentialGrad_tendsto {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0)
    {T : E3} (hT : ⟪T, isoNormal F r t⟫ = 0) :
    Tendsto (fun s : ℝ ↦
      (spatialDensity F (r + s • T) t - spatialDensity F r t) / (spatialDensity F r t * s))
      (𝓝[≠] 0) (𝓝 ⟪densityTangentialGrad F r t, T⟫) := by
  have hd := hasDerivAt_spatialDensity_line hF hgrad T
  rw [inner_densityTangentialGrad_eq hF hgrad hT, hd.deriv]
  simpa [smul_eq_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    (hasDerivAt_iff_tendsto_slope_zero.mp hd).const_mul (spatialDensity F r t)⁻¹

theorem densityNormalGrowth_eq {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    densityNormalGrowth F r t =
      ⟪spatialHess F r t (isoNormal F r t), isoNormal F r t⟫ / ‖spatialGrad F r t‖ := by
  have hd := hasDerivAt_spatialDensity_line hF hgrad (isoNormal F r t)
  rw [densityNormalGrowth_def, hd.deriv, gradient_spatialDensity_eq hF hgrad, spatialDensity_def,
    div_eq_inv_mul]

theorem densityNormalGrowth_tendsto {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    Tendsto (fun s : ℝ ↦
      (spatialDensity F (r + s • isoNormal F r t) t - spatialDensity F r t) /
        (spatialDensity F r t * s)) (𝓝[≠] 0) (𝓝 (densityNormalGrowth F r t)) := by
  have hd := hasDerivAt_spatialDensity_line hF hgrad (isoNormal F r t)
  have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp hd).const_mul (spatialDensity F r t)⁻¹
  rw [← hd.deriv] at hlim
  simpa [densityNormalGrowth_def, smul_eq_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    using hlim

/-- Theorem `\label{lem.relation}` (`\eqref{speed1}`, `\eqref{alpha}`, `\eqref{tau}`,
`\eqref{n=omega1}`): well-definedness and explicit derivative formulas in the working zone. -/
theorem thm_relation {F : E3 → ℝ → ℝ} {U WZ : Set (E3 × ℝ)}
    (hAss : AssSmoothn F U WZ) {r : E3} {t : ℝ} (hp : (r, t) ∈ WZ) :
    frontVel F r t = -timeDerivF F r t / ‖spatialGrad F r t‖ ∧
      (Tendsto (fun δf ↦ δf / xiFieldDisp F r t δf) (𝓝[≠] 0) (𝓝 (spatialDensity F r t)) ∧
        spatialDensity F r t = ‖spatialGrad F r t‖) ∧
      HasDerivAt (fun θ ↦ rPlus F r t (θ - t)) (frontVel F r t • isoNormal F r t) t ∧
      densityTimeGrowth F r t =
        ⟪gradTimeDerivF F r t + frontVel F r t • spatialHess F r t (isoNormal F r t),
          isoNormal F r t⟫ / ‖spatialGrad F r t‖ ∧
      orbitalAngVel F r t =
        cross3 (isoNormal F r t) (‖spatialGrad F r t‖⁻¹ •
          (gradTimeDerivF F r t + frontVel F r t • spatialHess F r t (isoNormal F r t))) ∧
      frontAccel F r t =
        -(secondTimeDerivF F r t + frontVel F r t * ⟪gradTimeDerivF F r t, isoNormal F r t⟫) /
          ‖spatialGrad F r t‖ - frontVel F r t * densityTimeGrowth F r t ∧
      (∀ T : E3, shapeOp F r t T =
        -(‖spatialGrad F r t‖⁻¹ • tangentProj3 (isoNormal F r t) (spatialHess F r t T))) ∧
      densityTangentialGrad F r t =
        ‖spatialGrad F r t‖⁻¹ •
          tangentProj3 (isoNormal F r t) (spatialHess F r t (isoNormal F r t)) ∧
      densityNormalGrowth F r t =
        ⟪spatialHess F r t (isoNormal F r t), isoNormal F r t⟫ / ‖spatialGrad F r t‖ ∧
      HasDerivAt (fun θ ↦ isoNormal F (rPlus F r t (θ - t)) θ)
        (cross3 (orbitalAngVel F r t) (isoNormal F r t)) t := by
  have hpU := hAss.2.1 hp
  have hF := (hAss.2.2.1 (r, t) hpU).contDiffAt (hAss.1.mem_nhds hpU)
  have hgrad := hAss.2.2.2 (r, t) hpU
  exact ⟨frontVel_eq hF hgrad, ⟨spatialDensity_tendsto hF hgrad, rfl⟩,
    rPlus_hasDerivAt hF hgrad, densityTimeGrowth_eq hF hgrad,
    orbitalAngVel_eq hF hgrad, frontAccel_eq hF hgrad, fun T ↦ shapeOp_eq hF hgrad T,
    densityTangentialGrad_eq hF hgrad, densityNormalGrowth_eq hF hgrad,
    deriv_isoNormal_rPlus hF hgrad⟩

/-- Non-vacuity witness: a moving planar field and horizontal robot motion jointly satisfy
`AssSmoothn`, `IsRobotMotion`, working-zone membership, and non-vertical normal condition. -/
theorem exists_assSmoothn_isRobotMotion_witness :
    ∃ (F : E3 → ℝ → ℝ) (U WZ : Set (E3 × ℝ)) (hVec : E3) (r e u : ℝ → E3) (v : ℝ),
      ‖hVec‖ = 1 ∧ AssSmoothn F U WZ ∧ IsRobotMotion r e u v Set.univ ∧
        (∀ t, (r t, t) ∈ WZ ∧ |sinHorizAngle F hVec (r t) t| < 1) := by
  let e₀ : E3 := EuclideanSpace.single 0 1
  let e₂ : E3 := EuclideanSpace.single 2 1
  let F : E3 → ℝ → ℝ := fun q θ ↦ ⟪q, e₀⟫ + θ
  let WZ := WorkingZone F e₂ (-1) 1 (-1) 1
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he2_norm : ‖e₂‖ = 1 := by simp [e₂]
  have hgrad : ∀ q θ, spatialGrad F q θ = e₀ := fun q θ ↦ by
    have hfd : HasFDerivAt (fun q' ↦ ⟪q', e₀⟫ + θ) (innerSL ℝ e₀) q := by
      have h1 : HasFDerivAt (fun w ↦ ⟪e₀, w⟫ + θ) (innerSL ℝ e₀) q :=
        ((innerSL ℝ e₀).hasFDerivAt).add_const θ
      convert h1 using 1; ext w; simp [real_inner_comm]
    exact (hasGradientAt_iff_hasFDerivAt.mpr (by
      convert hfd using 1
      exact ContinuousLinearMap.ext fun v ↦ by
        simp [InnerProductSpace.toDual_apply_apply])).gradient
  refine ⟨F, Set.univ, WZ, e₂, (fun t ↦ t • (-e₀)), (fun _ ↦ -e₀), (fun _ ↦ 0), 1,
    he2_norm, ?_, ?_, ?_⟩
  · refine ⟨isOpen_univ, Set.subset_univ _, ?_, fun p _ ↦ ?_⟩
    · have hFun : Function.uncurry F = fun p : E3 × ℝ ↦ ((innerSL ℝ e₀).comp (fst ℝ E3 ℝ)) p +
          p.2 := funext fun ⟨q, θ⟩ ↦ by simp [F, real_inner_comm]
      rw [hFun]
      exact ((((innerSL ℝ e₀).comp (fst ℝ E3 ℝ)).contDiff (n := 2)).add contDiff_snd).contDiffOn
    · rw [hgrad p.1 p.2]; intro h0; have := congr_arg norm h0; simp [he0_norm] at this
  · refine ⟨one_pos, fun t _ ↦ ⟨by simp [he0_norm], ?_, hasDerivAt_const t (-e₀), by simp⟩⟩
    simpa using (hasDerivAt_id t).smul_const (-e₀)
  · intro t
    have he02 : ⟪e₀, e₂⟫ = 0 := by simp [e₀, e₂, EuclideanSpace.inner_single_left]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      simp [F, real_inner_smul_left, inner_neg_left, he0_norm, he02,
        sinHorizAngle, isoNormal_def, hgrad]

end FieldInvariants

end Papers.arxiv_2012_13240
