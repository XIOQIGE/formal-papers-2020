module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mancho Manev, Veselina Tavkova,
   "Hyperspheres in Euclidean and Minkowski 4-spaces as almost paracontact almost paracomplex
   Riemannian manifolds", arXiv:2012.00523, https://arxiv.org/abs/2012.00523v1, DOI:
   https://doi.org/10.30755/NSJOM.12136. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.ParacontactRiemannianClass
public import Mathlib.Geometry.Manifold.Instances.Real

import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Diagonal Orthonormal Frame Geometry on Open Domains in `ℝ³`

Constructs `TauCeti.Manifold.ContMDiffNondegenerateMetric` and
`Manifold.AlmostParacontactRiemannianStructure` from three smooth nonvanishing scale functions
`f₀, f₁, f₂` on an open subset `U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))`, together
with coordinate Lie brackets, the Koszul Levi-Civita connection formula along an orthonormal frame,
fundamental-tensor evaluation on the frame, and curvature tensor expansion in an orthonormal frame.

## Main declarations

- `Papers.arxiv_2012_00523.E3`, `Papers.arxiv_2012_00523.E4`, `Papers.arxiv_2012_00523.I3`,
  `Papers.arxiv_2012_00523.stdBasis3`.
- `Papers.arxiv_2012_00523.diagMetric`: smooth Riemannian metric
  `g_u(v, w) = ∑ i, (f i u)^2 (v i * w i)` on `U`.
- `Papers.arxiv_2012_00523.frameVec`, `Papers.arxiv_2012_00523.frameBasis`: orthonormal
  `φ`-frame `e_i = (f_i)⁻¹ ∂_i`.
- `Papers.arxiv_2012_00523.diagParacontactStructure`: canonical
  `AlmostParacontactRiemannianStructure I3 U` induced by `frameBasis`.
- `Papers.arxiv_2012_00523.mlieBracket_scaled_stdBasis3`: coordinate Lie bracket formula for
  scaled coordinate vector fields.
- `Papers.arxiv_2012_00523.cov_orthonormalFrame_eq_koszul`: Koszul Levi-Civita connection formula
  in an orthonormal frame.
- `Papers.arxiv_2012_00523.curvatureTensor_frame_eq`,
  `Papers.arxiv_2012_00523.curvatureTensor_eq_const_of_basis3`: curvature tensor expansion and
  constant-curvature criterion in a frame.

## Source correspondence

- `main.tex`: equations `\eqref{strL}`, `\eqref{gL}`, `\eqref{Koz}`.

## Formalization Notes

None.
-/

public section

open Bundle FiberBundle Manifold TauCeti.Manifold TauCeti.ParacontactStructure VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2012_00523

/-- Three-dimensional Euclidean coordinate space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Four-dimensional ambient coordinate space `ℝ⁴`. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Standard model with corners `𝓘(ℝ, E3)` on `E3`. -/
abbrev I3 : ModelWithCorners ℝ E3 E3 := 𝓘(ℝ, E3)

/-- Standard orthonormal coordinate basis `{∂₀, ∂₁, ∂₂}` of `E3`. -/
def stdBasis3 : Module.Basis (Fin 3) ℝ E3 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

@[simp, grind =] theorem stdBasis3_apply (i j : Fin 3) :
    stdBasis3 i j = if i = j then 1 else 0 := by
  simp [stdBasis3, EuclideanSpace.basisFun_apply, eq_comm]

/-- Orthonormality of the standard coordinate basis `stdBasis3`. -/
theorem stdBasis3_inner (i j : Fin 3) :
    inner ℝ (stdBasis3 i) (stdBasis3 j) = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal i j

/-! ### 1. Smooth Diagonal Metrics on Open Domains of `E3` -/

section DiagMetric

variable {U : TopologicalSpace.Opens E3} (f : Fin 3 → E3 → ℝ)

private theorem eventually_symmL_open_eq (x : U) :
    ∀ᶠ y in 𝓝 x, ∀ z : E3,
      ((trivializationAt E3 (TangentSpace I3 : U → Type _) x).symmL ℝ y z : E3) = z := by
  filter_upwards [eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I3) x] with y hy
  intro z
  have h := hy z
  rw [tangentSpaceOpenEquiv_apply, TangentBundle.symmL_model_space] at h
  exact h

private theorem eventually_trivializationAt_snd_open_eq (x : U) :
    ∀ᶠ y in 𝓝 x, ∀ w : TangentSpace I3 y,
      (trivializationAt E3 (TangentSpace I3 : U → Type _) x ⟨y, w⟩).2 = (w : E3) := by
  filter_upwards [
    (trivializationAt E3 (TangentSpace I3 : U → Type _) x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E3 (TangentSpace I3 : U → Type _) x),
    eventually_symmL_open_eq x] with y hy hsymm
  intro w
  let e := trivializationAt E3 (TangentSpace I3 : U → Type _) x
  have h1 : e.symmL ℝ y (e ⟨y, w⟩).2 = w := by
    rw [Trivialization.symmL_apply _ hy]
    exact e.symm_apply_apply_mk hy w
  have h2 := hsymm (e ⟨y, w⟩).2
  change (e.symmL ℝ y (e ⟨y, w⟩).2 : E3) = (e ⟨y, w⟩).2 at h2
  rw [h1] at h2
  exact h2.symm

private theorem eventually_continuousLinearMapAt_open_eq (x : U) :
    ∀ᶠ y in 𝓝 x, ∀ w : TangentSpace I3 y,
      (trivializationAt E3 (TangentSpace I3 : U → Type _) x).continuousLinearMapAt ℝ y w =
        (w : E3) := by
  filter_upwards [
    (trivializationAt E3 (TangentSpace I3 : U → Type _) x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E3 (TangentSpace I3 : U → Type _) x),
    eventually_trivializationAt_snd_open_eq x] with y hy hsnd
  intro w
  rw [(trivializationAt E3 (TangentSpace I3 : U → Type _) x).continuousLinearMapAt_apply_of_mem
    (R := ℝ) hy]
  exact hsnd w

/-- Pointwise diagonal symmetric continuous bilinear form `∑ i, (f i u)^2 (v i * w i)`. -/
def diagBilin (u : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  ∑ i : Fin 3, ((f i u) ^ 2) •
    ((EuclideanSpace.proj i).smulRight (EuclideanSpace.proj i))

theorem diagBilin_apply (u v w : E3) :
    diagBilin f u v w = ∑ i : Fin 3, (f i u) ^ 2 * (v i * w i) := by
  simp [diagBilin, sum_apply, smul_eq_mul]

private theorem diagBilin_isSymm (u : E3) : (diagBilin f u).toBilinForm.IsSymm := by
  refine ⟨fun v w ↦ ?_⟩
  change diagBilin f u v w = diagBilin f u w v
  simp only [diagBilin_apply]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private theorem diagBilin_posDef (hne : ∀ i (u : U), f i u.1 ≠ 0) (x : U) {v : E3} (hv : v ≠ 0) :
    0 < diagBilin f x.1 v v := by
  rw [diagBilin_apply, Fin.sum_univ_three]
  have h0 : 0 ≤ (f 0 x.1) ^ 2 * (v 0 * v 0) := mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
  have h1 : 0 ≤ (f 1 x.1) ^ 2 * (v 1 * v 1) := mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
  have h2 : 0 ≤ (f 2 x.1) ^ 2 * (v 2 * v 2) := mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
  have hne_coord : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv
    ext i
    fin_cases i
    · exact hall.1
    · exact hall.2.1
    · exact hall.2.2
  rcases hne_coord with hv0 | hv1 | hv2
  · have hp : 0 < (f 0 x.1) ^ 2 * (v 0 * v 0) :=
      mul_pos (sq_pos_of_ne_zero (hne 0 x)) (mul_self_pos.mpr hv0)
    linarith
  · have hp : 0 < (f 1 x.1) ^ 2 * (v 1 * v 1) :=
      mul_pos (sq_pos_of_ne_zero (hne 1 x)) (mul_self_pos.mpr hv1)
    linarith
  · have hp : 0 < (f 2 x.1) ^ 2 * (v 2 * v 2) :=
      mul_pos (sq_pos_of_ne_zero (hne 2 x)) (mul_self_pos.mpr hv2)
    linarith

private theorem diagBilin_nondegenerate (hne : ∀ i (u : U), f i u.1 ≠ 0) (x : U) :
    (diagBilin f x.1).toBilinForm.Nondegenerate := by
  have hL : ∀ v : E3, (∀ w, (diagBilin f x.1).toBilinForm v w = 0) → v = 0 := by
    intro v hv
    by_contra hv0
    exact (ne_of_gt (diagBilin_posDef f hne x hv0)) (hv v)
  exact ⟨hL, fun w hw ↦ hL w fun v ↦ by rw [(diagBilin_isSymm f x.1).eq]; exact hw v⟩

private theorem contMDiff_diagBilin (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) :
    ContMDiff I3 (I3.prod 𝓘(ℝ, E3 →L[ℝ] E3 →L[ℝ] ℝ)) ∞
      (fun x : U ↦ TotalSpace.mk' (E3 →L[ℝ] E3 →L[ℝ] ℝ)
        (E := fun y : U ↦ TangentSpace I3 y →L[ℝ] TangentSpace I3 y →L[ℝ] ℝ)
        x (diagBilin f x.1)) := by
  intro x
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have hcoord :
      (fun y : U ↦ ContinuousLinearMap.inCoordinates E3 (TangentSpace I3)
        (E3 →L[ℝ] ℝ) (fun z : U ↦ TangentSpace I3 z →L[ℝ] ℝ) x y x y
        (diagBilin f y.1 : TangentSpace I3 y →L[ℝ] TangentSpace I3 y →L[ℝ] ℝ)) =ᶠ[𝓝 x]
      (fun y : U ↦ diagBilin f y.1) := by
    filter_upwards [
      (trivializationAt (E3 →L[ℝ] ℝ)
        (fun z : U ↦ TangentSpace I3 z →L[ℝ] ℝ) x).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt (E3 →L[ℝ] ℝ)
          (fun z : U ↦ TangentSpace I3 z →L[ℝ] ℝ) x),
      eventually_symmL_open_eq x] with y hyH hsymm
    ext v w
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
    let L : TangentSpace I3 y →L[ℝ] ℝ :=
      (diagBilin f y.1 : TangentSpace I3 y →L[ℝ] TangentSpace I3 y →L[ℝ] ℝ)
        ((trivializationAt E3 (TangentSpace I3 : U → Type _) x).symmL ℝ y v)
    change ((trivializationAt (E3 →L[ℝ] ℝ)
      (fun z : U ↦ TangentSpace I3 z →L[ℝ] ℝ) x).continuousLinearMapAt ℝ y L) w =
      diagBilin f y.1 v w
    rw [(trivializationAt (E3 →L[ℝ] ℝ)
        (fun z : U ↦ TangentSpace I3 z →L[ℝ] ℝ) x).continuousLinearMapAt_apply_of_mem
        (R := ℝ) hyH,
      hom_trivializationAt_apply]
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
      ContinuousLinearMap.id_apply]
    change diagBilin f y.1
      ((trivializationAt E3 (TangentSpace I3 : U → Type _) x).symmL ℝ y v : E3)
      ((trivializationAt E3 (TangentSpace I3 : U → Type _) x).symmL ℝ y w : E3) =
      diagBilin f y.1 v w
    rw [hsymm v, hsymm w]
  refine (ContMDiffAt.sum fun i _ ↦ ?_).congr_of_eventuallyEq hcoord
  have hfi : ContMDiffAt I3 𝓘(ℝ) ∞ (fun y : U ↦ f i y.1) x :=
    (((hf i).contDiffAt (U.isOpen.mem_nhds x.2)).contMDiffAt).comp x (contMDiff_subtype_val x)
  exact (hfi.pow 2).smul contMDiffAt_const

/-- Smooth Riemannian metric on `U` with diagonal coefficients `(f i u)^2`. -/
def diagMetric (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) (hne : ∀ i (u : U), f i u.1 ≠ 0) :
    ContMDiffNondegenerateMetric (I := I3) (M := U) where
  toContMDiffSection := ⟨fun x ↦ diagBilin f x.1, contMDiff_diagBilin f hf⟩
  symm x := diagBilin_isSymm f x.1
  nondegenerate x := diagBilin_nondegenerate f hne x

@[simp, grind =] theorem diagMetric_apply (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hne : ∀ i (u : U), f i u.1 ≠ 0) (x : U) (v w : TangentSpace I3 x) :
    diagMetric f hf hne x v w =
      ∑ i : Fin 3, (f i x.1) ^ 2 *
        ((EuclideanSpace.proj i (v : E3)) * (EuclideanSpace.proj i (w : E3))) :=
  diagBilin_apply f x.1 v w

/-! ### 2. Orthonormal `φ`-Frame and Induced Almost Paracontact Structure -/

/-- Normalized coordinate frame `e_i(x) = (f_i(x))⁻¹ ∂_i` on `U`. -/
def frameVec (i : Fin 3) (x : U) : TangentSpace I3 x :=
  (f i x.1)⁻¹ • stdBasis3 i

theorem frameVec_def (i : Fin 3) (x : U) :
    frameVec f i x = (f i x.1)⁻¹ • stdBasis3 i := by rfl

/-- Smoothness of the normalized coordinate vector field `frameVec f i` on `U`. -/
theorem contMDiff_frameVec (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hne : ∀ i (u : U), f i u.1 ≠ 0) (i : Fin 3) :
    ContMDiff I3 (I3.prod 𝓘(ℝ, E3)) ∞
      (fun x : U ↦ TotalSpace.mk' E3 (E := TangentSpace I3) x (frameVec f i x)) := by
  have hfi : ContMDiff I3 𝓘(ℝ) ∞ (fun x : U ↦ f i x.1) := fun x ↦
    (((hf i).contDiffAt (U.isOpen.mem_nhds x.2)).contMDiffAt).comp x (contMDiff_subtype_val x)
  intro x
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  have heq : (fun y : U ↦ (trivializationAt E3 (TangentSpace I3) x ⟨y, frameVec f i y⟩).2) =ᶠ[𝓝 x]
      fun y : U ↦ (f i y.1)⁻¹ • stdBasis3 i := by
    filter_upwards [eventually_trivializationAt_snd_open_eq x] with y hy
    exact hy (frameVec f i y)
  exact (((hfi.inv₀ fun y ↦ hne i y).smul contMDiff_const) x).congr_of_eventuallyEq heq

/-- Pointwise basis `{e₀(x), e₁(x), e₂(x)}` of `TangentSpace I3 x`. -/
def frameBasis (hne : ∀ i (u : U), f i u.1 ≠ 0) (x : U) :
    Module.Basis (Fin 3) ℝ (TangentSpace I3 x) :=
  (stdBasis3.unitsSMul fun i ↦ Units.mk0 (f i x.1)⁻¹ (inv_ne_zero (hne i x)) :
    Module.Basis (Fin 3) ℝ E3)

@[simp, grind =] theorem frameBasis_apply (hne : ∀ i (u : U), f i u.1 ≠ 0) (x : U) (i : Fin 3) :
    frameBasis f hne x i = frameVec f i x := by
  change (stdBasis3.unitsSMul fun j ↦ Units.mk0 (f j x.1)⁻¹ (inv_ne_zero (hne j x))) i =
    frameVec f i x
  rw [Module.Basis.unitsSMul_apply, Units.smul_def]
  rfl

/-- Orthonormality of the coordinate frame `frameVec f` with respect to `diagMetric f hf hne`. -/
theorem diagMetric_frameVec (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hne : ∀ i (u : U), f i u.1 ≠ 0) (x : U) (i j : Fin 3) :
    diagMetric f hf hne x (frameVec f i x) (frameVec f j x) = if i = j then 1 else 0 := by
  rw [diagMetric_apply]
  simp only [frameVec_def, map_smul, smul_eq_mul]
  have hproj (a b : Fin 3) : EuclideanSpace.proj b (stdBasis3 a) = if a = b then 1 else 0 :=
    stdBasis3_apply a b
  simp only [hproj]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, mul_one]
      have hfi : f i x.1 ≠ 0 := hne i x
      field_simp [hfi]
    · intro b _ hbi
      have hbi' : i ≠ b := hbi.symm
      simp [hbi']
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : i = k
    · subst hki
      have hkj : j ≠ i := fun h ↦ hij h.symm
      simp [hkj]
    · simp [hki]

private def diagPhiCLM (u : E3) : E3 →L[ℝ] E3 :=
  (f 1 u * (f 2 u)⁻¹) • ((EuclideanSpace.proj 1).smulRight (stdBasis3 2)) +
    (f 2 u * (f 1 u)⁻¹) • ((EuclideanSpace.proj 2).smulRight (stdBasis3 1))

private theorem ofOrthonormalBasis3_φ_eq_diagPhiCLM (hne : ∀ i (u : U), f i u.1 ≠ 0) (x : U) :
    ((ofOrthonormalBasis3 (frameBasis f hne x)).φ.toContinuousLinearMap : E3 →L[ℝ] E3) =
      diagPhiCLM f x.1 := by
  refine ContinuousLinearMap.coe_injective (stdBasis3.ext fun i ↦ ?_)
  have hsi (k : Fin 3) : (stdBasis3 k : TangentSpace I3 x) = f k x.1 • frameBasis f hne x k := by
    rw [frameBasis_apply, frameVec_def]
    change stdBasis3 k = f k x.1 • ((f k x.1)⁻¹ • stdBasis3 k)
    rw [smul_smul, mul_inv_cancel₀ (hne k x), one_smul]
  fin_cases i
  · change (ofOrthonormalBasis3 (frameBasis f hne x)).φ (stdBasis3 0) =
      diagPhiCLM f x.1 (stdBasis3 0)
    conv_lhs => rw [hsi 0, map_smul, ofOrthonormalBasis3_φ_zero, smul_zero]
    simp [diagPhiCLM, stdBasis3_apply]
    rfl
  · change (ofOrthonormalBasis3 (frameBasis f hne x)).φ (stdBasis3 1) =
      diagPhiCLM f x.1 (stdBasis3 1)
    conv_lhs => rw [hsi 1, map_smul, ofOrthonormalBasis3_φ_one, frameBasis_apply, frameVec_def]
    change f 1 x.1 • ((f 2 x.1)⁻¹ • stdBasis3 2) = diagPhiCLM f x.1 (stdBasis3 1)
    rw [smul_smul]
    simp [diagPhiCLM, stdBasis3_apply]
  · change (ofOrthonormalBasis3 (frameBasis f hne x)).φ (stdBasis3 2) =
      diagPhiCLM f x.1 (stdBasis3 2)
    conv_lhs => rw [hsi 2, map_smul, ofOrthonormalBasis3_φ_two, frameBasis_apply, frameVec_def]
    change f 2 x.1 • ((f 1 x.1)⁻¹ • stdBasis3 1) = diagPhiCLM f x.1 (stdBasis3 2)
    rw [smul_smul]
    simp [diagPhiCLM, stdBasis3_apply]

/-- Canonical 3-dimensional almost paracontact almost paracomplex Riemannian structure on `U`
induced by the orthonormal `φ`-frame `frameBasis f hne` and diagonal metric
`diagMetric f hf hne`. -/
def diagParacontactStructure (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hne : ∀ i (u : U), f i u.1 ≠ 0) :
    AlmostParacontactRiemannianStructure I3 U where
  toParacontact x := ofOrthonormalBasis3 (frameBasis f hne x)
  trace_φ_eq_zero x :=
    (isParacomplex_def _).mp (isParacomplex_ofOrthonormalBasis3 (frameBasis f hne x))
  metric := diagMetric f hf hne
  metric_pos x _ hv := diagBilin_posDef f hne x hv
  contMDiff_ξ := by
    have hξ : (fun x : U ↦ TotalSpace.mk' E3 (E := TangentSpace I3) x
        (ofOrthonormalBasis3 (frameBasis f hne x)).ξ) =
        fun x : U ↦ TotalSpace.mk' E3 (E := TangentSpace I3) x (frameVec f 0 x) :=
      funext fun x ↦ by simp [ofOrthonormalBasis3_ξ]
    change ContMDiff I3 (I3.prod 𝓘(ℝ, E3)) ∞
      (fun x : U ↦ TotalSpace.mk' E3 (E := TangentSpace I3) x
        (ofOrthonormalBasis3 (frameBasis f hne x)).ξ)
    rw [hξ]
    exact contMDiff_frameVec f hf hne 0
  contMDiff_φ := by
    intro x
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    have hcoord :
        (fun y : U ↦ ContinuousLinearMap.inCoordinates E3 (TangentSpace I3)
          E3 (TangentSpace I3) x y x y
          (ofOrthonormalBasis3 (frameBasis f hne y)).φ.toContinuousLinearMap) =ᶠ[𝓝 x]
        (fun y : U ↦ diagPhiCLM f y.1) := by
      filter_upwards [eventually_continuousLinearMapAt_open_eq x,
        eventually_symmL_open_eq x] with y hclm hsymm
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
      rw [hclm]
      change ((ofOrthonormalBasis3 (frameBasis f hne y)).φ.toContinuousLinearMap : E3 →L[ℝ] E3)
        ((trivializationAt E3 (TangentSpace I3 : U → Type _) x).symmL ℝ y v : E3) =
        diagPhiCLM f y.1 v
      rw [hsymm v, ofOrthonormalBasis3_φ_eq_diagPhiCLM f hne y]
      rfl
    have hf1 : ContMDiffAt I3 𝓘(ℝ) ∞ (fun y : U ↦ f 1 y.1) x :=
      (((hf 1).contDiffAt (U.isOpen.mem_nhds x.2)).contMDiffAt).comp x (contMDiff_subtype_val x)
    have hf2 : ContMDiffAt I3 𝓘(ℝ) ∞ (fun y : U ↦ f 2 y.1) x :=
      (((hf 2).contDiffAt (U.isOpen.mem_nhds x.2)).contMDiffAt).comp x (contMDiff_subtype_val x)
    have hdiag : ContMDiffAt I3 𝓘(ℝ, E3 →L[ℝ] E3) ∞ (fun y : U ↦ diagPhiCLM f y.1) x :=
      ((hf1.mul (hf2.inv₀ (hne 2 x))).smul contMDiffAt_const).add
        ((hf2.mul (hf1.inv₀ (hne 1 x))).smul contMDiffAt_const)
    exact hdiag.congr_of_eventuallyEq hcoord
  metric_φ_φ x u v := by
    have horth : ∀ i j : Fin 3,
        (diagMetric f hf hne x).toBilinForm (frameBasis f hne x i) (frameBasis f hne x j) =
          if i = j then 1 else 0 := fun i j ↦ by
      simp only [ContinuousLinearMap.toBilinForm_apply, frameBasis_apply]
      exact diagMetric_frameVec f hf hne x i j
    exact (isRiemannianCompatible_ofOrthonormalBasis3 (diagBilin_isSymm f x.1)
      (frameBasis f hne x) horth).apply_φ_φ u v

/-- `frameBasis f hne x` is a 3-dimensional orthonormal `φ`-basis at every `x : U`. -/
theorem diagParacontactStructure_isPhiBasis3 (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hne : ∀ i (u : U), f i u.1 ≠ 0) (x : U) :
    ((diagParacontactStructure f hf hne).toParacontact x).IsPhiBasis3
      ((diagParacontactStructure f hf hne).metric x).toBilinForm (frameBasis f hne x) :=
  isPhiBasis3_ofOrthonormalBasis3 (frameBasis f hne x) fun i j ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply, frameBasis_apply]
    exact diagMetric_frameVec f hf hne x i j

/-- Half-dimension `n = 1` for the 3-dimensional structure `diagParacontactStructure`. -/
theorem diagParacontactStructure_halfDim (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hne : ∀ i (u : U), f i u.1 ≠ 0) :
    (diagParacontactStructure f hf hne).halfDim = 1 := by
  have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
  rw [AlmostParacontactRiemannianStructure.halfDim_def, hdim]

@[simp] theorem diagParacontactStructure_ξ (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hne : ∀ i (u : U), f i u.1 ≠ 0) (x : U) :
    (diagParacontactStructure f hf hne).ξ x = frameVec f 0 x := by
  simp [AlmostParacontactRiemannianStructure.ξ_def, diagParacontactStructure,
    ofOrthonormalBasis3_ξ]

@[simp] theorem diagParacontactStructure_φ_zero (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hne : ∀ i (u : U), f i u.1 ≠ 0) (x : U) :
    (diagParacontactStructure f hf hne).φ x (frameVec f 0 x) = 0 := by
  simpa [AlmostParacontactRiemannianStructure.φ_def, diagParacontactStructure] using
    ofOrthonormalBasis3_φ_zero (frameBasis f hne x)

@[simp] theorem diagParacontactStructure_φ_one (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hne : ∀ i (u : U), f i u.1 ≠ 0) (x : U) :
    (diagParacontactStructure f hf hne).φ x (frameVec f 1 x) = frameVec f 2 x := by
  simpa [AlmostParacontactRiemannianStructure.φ_def, diagParacontactStructure] using
    ofOrthonormalBasis3_φ_one (frameBasis f hne x)

@[simp] theorem diagParacontactStructure_φ_two (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hne : ∀ i (u : U), f i u.1 ≠ 0) (x : U) :
    (diagParacontactStructure f hf hne).φ x (frameVec f 2 x) = frameVec f 1 x := by
  simpa [AlmostParacontactRiemannianStructure.φ_def, diagParacontactStructure] using
    ofOrthonormalBasis3_φ_two (frameBasis f hne x)

@[simp] theorem diagParacontactStructure_η_frameVec (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hne : ∀ i (u : U), f i u.1 ≠ 0) (x : U) (i : Fin 3) :
    (diagParacontactStructure f hf hne).η x (frameVec f i x) = if i = 0 then 1 else 0 := by
  rw [← (diagParacontactStructure f hf hne).metric_ξ_apply, diagParacontactStructure_ξ]
  change diagMetric f hf hne x (frameVec f 0 x) (frameVec f i x) = _
  rw [diagMetric_frameVec]
  by_cases hi : i = 0 <;> simp [hi, eq_comm]

/-- Evaluation of `tensorF` in the middle slot at `e₀ = ξ` on `diagParacontactStructure`. -/
theorem diagParacontactStructure_tensorF_zero (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hne : ∀ i (u : U), f i u.1 ≠ 0) (x : U) (u w : TangentSpace I3 x) :
    (diagParacontactStructure f hf hne).tensorF x u (frameVec f 0 x) w =
      -(diagParacontactStructure f hf hne).metric x
        ((diagParacontactStructure f hf hne).cov (frameVec f 0) x u)
        ((diagParacontactStructure f hf hne).φ x w) := by
  have hξ : (diagParacontactStructure f hf hne).ξ = frameVec f 0 :=
    funext (diagParacontactStructure_ξ f hf hne)
  rw [← diagParacontactStructure_ξ f hf hne x,
    (diagParacontactStructure f hf hne).tensorF_ξ_apply_eq, hξ]

/-- Evaluation of `tensorF` in the middle slot at `e₁` on `diagParacontactStructure`. -/
theorem diagParacontactStructure_tensorF_one (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hne : ∀ i (u : U), f i u.1 ≠ 0) (x : U) (u w : TangentSpace I3 x) :
    (diagParacontactStructure f hf hne).tensorF x u (frameVec f 1 x) w =
      (diagParacontactStructure f hf hne).metric x
        ((diagParacontactStructure f hf hne).cov (frameVec f 2) x u -
          (diagParacontactStructure f hf hne).φ x
            ((diagParacontactStructure f hf hne).cov (frameVec f 1) x u)) w := by
  have hY : MDifferentiableAt I3 (I3.prod 𝓘(ℝ, E3))
      (fun y : U ↦ TotalSpace.mk' E3 (E := TangentSpace I3) y (frameVec f 1 y)) x :=
    (contMDiff_frameVec f hf hne 1 x).mdifferentiableAt (by norm_num)
  have hφY : (fun y : U ↦ (diagParacontactStructure f hf hne).φ y (frameVec f 1 y)) =
      frameVec f 2 := funext (diagParacontactStructure_φ_one f hf hne)
  rw [(diagParacontactStructure f hf hne).tensorF_apply hY u w, hφY]

/-- Evaluation of `tensorF` in the middle slot at `e₂` on `diagParacontactStructure`. -/
theorem diagParacontactStructure_tensorF_two (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hne : ∀ i (u : U), f i u.1 ≠ 0) (x : U) (u w : TangentSpace I3 x) :
    (diagParacontactStructure f hf hne).tensorF x u (frameVec f 2 x) w =
      (diagParacontactStructure f hf hne).metric x
        ((diagParacontactStructure f hf hne).cov (frameVec f 1) x u -
          (diagParacontactStructure f hf hne).φ x
            ((diagParacontactStructure f hf hne).cov (frameVec f 2) x u)) w := by
  have hY : MDifferentiableAt I3 (I3.prod 𝓘(ℝ, E3))
      (fun y : U ↦ TotalSpace.mk' E3 (E := TangentSpace I3) y (frameVec f 2 y)) x :=
    (contMDiff_frameVec f hf hne 2 x).mdifferentiableAt (by norm_num)
  have hφY : (fun y : U ↦ (diagParacontactStructure f hf hne).φ y (frameVec f 2 y)) =
      frameVec f 1 := funext (diagParacontactStructure_φ_two f hf hne)
  rw [(diagParacontactStructure f hf hne).tensorF_apply hY u w, hφY]

/-! ### 3. Coordinate Lie Brackets and Koszul Levi-Civita Formula -/

/-- Directional derivative on an open subset `U : TopologicalSpace.Opens E3` reduces to the
ambient Fréchet derivative `fderiv ℝ`. -/
theorem mvfderiv_open_eq_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E3 → F} {x : U} (hg : DifferentiableAt ℝ g x.1) (v : TangentSpace I3 x) :
    mvfderiv I3 (fun y : U ↦ g y.1) x v = fderiv ℝ g x.1 (v : E3) := by
  have hsub : MDifferentiableAt I3 I3 (Subtype.val : U → E3) x :=
    (contMDiff_subtype_val (I := I3) (U := U) (n := ∞) x).mdifferentiableAt (by norm_num)
  have hg' : MDifferentiableAt I3 𝓘(ℝ, F) g x.1 := hg.mdifferentiableAt
  have hcomp := mvfderiv_comp_apply x hg' hsub v
  rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, tangentSpaceOpenEquiv_apply,
    mvfderiv_eq_fderiv] at hcomp
  exact hcomp

/-- Lie bracket of two scaled coordinate vector fields `a • ∂_i` and `b • ∂_j` on `U`. -/
theorem mlieBracket_scaled_stdBasis3 {a b : E3 → ℝ} {x : U}
    (ha : DifferentiableAt ℝ a x.1) (hb : DifferentiableAt ℝ b x.1) (i j : Fin 3) :
    mlieBracket I3 (fun y : U ↦ a y.1 • stdBasis3 i) (fun y : U ↦ b y.1 • stdBasis3 j) x =
      (a x.1 * fderiv ℝ b x.1 (stdBasis3 i)) • stdBasis3 j -
        (b x.1 * fderiv ℝ a x.1 (stdBasis3 j)) • stdBasis3 i := by
  let V : Π y : U, TangentSpace I3 y := fun y ↦ a y.1 • stdBasis3 i
  let W : Π y : U, TangentSpace I3 y := fun y ↦ b y.1 • stdBasis3 j
  have hsub : MDifferentiableAt I3 I3 (Subtype.val : U → E3) x :=
    (contMDiff_subtype_val (I := I3) (U := U) (n := ∞) x).mdifferentiableAt (by norm_num)
  have hconst_md {c : E3} : MDifferentiableAt I3 𝓘(ℝ, E3) (fun _ : U ↦ c) x :=
    (contMDiff_const (I := I3) (I' := 𝓘(ℝ, E3)) (n := ∞) x).mdifferentiableAt (by norm_num)
  have hV : MDifferentiableAt I3 (I3.prod 𝓘(ℝ, E3))
      (fun y : U ↦ TotalSpace.mk' E3 (E := TangentSpace I3) y (V y)) x := by
    rw [mdifferentiableAt_totalSpace]
    refine ⟨mdifferentiableAt_id, ?_⟩
    have heq : (fun y : U ↦ (trivializationAt E3 (TangentSpace I3) x ⟨y, V y⟩).2) =ᶠ[𝓝 x]
        fun y : U ↦ a y.1 • stdBasis3 i := by
      filter_upwards [eventually_trivializationAt_snd_open_eq x] with y hy
      exact hy (V y)
    exact ((ha.mdifferentiableAt.comp x hsub).smul
      (hconst_md (c := stdBasis3 i))).congr_of_eventuallyEq heq
  have hW : MDifferentiableAt I3 (I3.prod 𝓘(ℝ, E3))
      (fun y : U ↦ TotalSpace.mk' E3 (E := TangentSpace I3) y (W y)) x := by
    rw [mdifferentiableAt_totalSpace]
    refine ⟨mdifferentiableAt_id, ?_⟩
    have heq : (fun y : U ↦ (trivializationAt E3 (TangentSpace I3) x ⟨y, W y⟩).2) =ᶠ[𝓝 x]
        fun y : U ↦ b y.1 • stdBasis3 j := by
      filter_upwards [eventually_trivializationAt_snd_open_eq x] with y hy
      exact hy (W y)
    exact ((hb.mdifferentiableAt.comp x hsub).smul
      (hconst_md (c := stdBasis3 j))).congr_of_eventuallyEq heq
  have hcomm := mvfderiv_mlieBracket (I := I3) (f := (Subtype.val : U → E3))
    (contMDiff_subtype_val x) le_rfl hV hW
  have hcomm' : ((mlieBracket I3 V W x : TangentSpace I3 x) : E3) =
      mvfderiv I3 (fun y : U ↦ (W y : E3)) x (V x) -
        mvfderiv I3 (fun y : U ↦ (V y : E3)) x (W x) := by
    rw [← mvfderiv_subtype_val_apply x (mlieBracket I3 V W x), hcomm]
    have hsnd : (fun y : U ↦ mvfderiv I3 Subtype.val y (W y)) = fun y : U ↦ (W y : E3) :=
      funext fun y ↦ mvfderiv_subtype_val_apply y (W y)
    have hfst : (fun y : U ↦ mvfderiv I3 Subtype.val y (V y)) = fun y : U ↦ (V y : E3) :=
      funext fun y ↦ mvfderiv_subtype_val_apply y (V y)
    rw [hsnd, hfst]
  have hY : DifferentiableAt ℝ (fun z : E3 ↦ b z • stdBasis3 j) x.1 := hb.smul_const _
  have hX : DifferentiableAt ℝ (fun z : E3 ↦ a z • stdBasis3 i) x.1 := ha.smul_const _
  change (mlieBracket I3 V W x : E3) = _
  rw [hcomm', mvfderiv_open_eq_fderiv hY (V x), mvfderiv_open_eq_fderiv hX (W x),
    fderiv_smul_const hb, fderiv_smul_const ha]
  simp only [V, W, ContinuousLinearMap.smulRight_apply, map_smul, smul_smul]
  rfl

/-- **Koszul Levi-Civita connection formula** along any smooth orthonormal `3`-frame `e` on a
3-dimensional almost paracontact Riemannian manifold:
`∇_{e_i} e_j = ∑ k, (1/2) (g([e_i, e_j], e_k) + g([e_k, e_i], e_j) + g([e_k, e_j], e_i)) e_k`. -/
theorem cov_orthonormalFrame_eq_koszul (S : AlmostParacontactRiemannianStructure I3 U)
    (e : Fin 3 → Π x : U, TangentSpace I3 x)
    (he_diff : ∀ i, ContMDiff I3 (I3.prod 𝓘(ℝ, E3)) ∞
      (fun x : U ↦ TotalSpace.mk' E3 (E := TangentSpace I3) x (e i x)))
    (he_orth : ∀ (x : U) (i j : Fin 3), S.metric x (e i x) (e j x) = if i = j then 1 else 0)
    (x : U) (i j : Fin 3) :
    S.cov (e j) x (e i x) =
      ∑ k : Fin 3,
        ((1 / 2 : ℝ) *
          (S.metric x (mlieBracket I3 (e i) (e j) x) (e k x) +
            S.metric x (mlieBracket I3 (e k) (e i) x) (e j x) +
            S.metric x (mlieBracket I3 (e k) (e j) x) (e i x))) • e k x := by
  have hd (m : Fin 3) : MDifferentiableAt I3 (I3.prod 𝓘(ℝ, E3))
      (fun y : U ↦ TotalSpace.mk' E3 (E := TangentSpace I3) y (e m y)) x :=
    (he_diff m).mdifferentiableAt (by norm_num)
  have hcoeff (k : Fin 3) :
      S.metric x (S.cov (e j) x (e i x)) (e k x) =
        (1 / 2 : ℝ) *
          (S.metric x (mlieBracket I3 (e i) (e j) x) (e k x) +
            S.metric x (mlieBracket I3 (e k) (e i) x) (e j x) +
            S.metric x (mlieBracket I3 (e k) (e j) x) (e i x)) := by
    have h2 := S.metric.two_apply_leviCivitaConnection_eq_koszul (hd i) (hd j) (hd k)
    rw [← S.cov_def] at h2
    change 2 * S.metric x (S.cov (e j) x (e i x)) (e k x) =
      S.metric.koszul (e i) (e j) (e k) x at h2
    rw [ContMDiffNondegenerateMetric.koszul_apply] at h2
    have hconst (a b c : Fin 3) :
        mvfderiv I3 (fun y : U ↦ S.metric y (e b y) (e c y)) x (e a x) = 0 := by
      have hfun : (fun y : U ↦ S.metric y (e b y) (e c y)) =
          fun _ ↦ if b = c then (1 : ℝ) else 0 := funext fun y ↦ he_orth y b c
      rw [hfun, mvfderiv_const, zero_apply]
    rw [hconst i j k, hconst j k i, hconst k i j,
      mlieBracket_swap_apply (I := I3) (V := e i) (W := e k) (x := x),
      mlieBracket_swap_apply (I := I3) (V := e j) (W := e k) (x := x),
      map_neg, map_neg, neg_apply, neg_apply] at h2
    linarith
  have horth_sub : ∀ w : TangentSpace I3 x,
      (∀ k : Fin 3, S.metric x w (e k x) = 0) → w = 0 := by
    intro w hw
    refine (S.metric.nondegenerate x).2 w fun u ↦ ?_
    have hli : LinearIndependent ℝ (fun k : Fin 3 ↦ e k x) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      have hk := congrArg (fun z ↦ S.metric x z (e k x)) hc
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, he_orth, map_zero, zero_apply] at hk
      rw [Finset.sum_eq_single k] at hk
      · simpa using hk
      · intro m _ hmk
        simp [hmk]
      · intro hk'
        exact (hk' (Finset.mem_univ k)).elim
    have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (TangentSpace I3 x) := by
      change 3 = Module.finrank ℝ E3
      simp [E3]
    let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
    conv_lhs => rw [← b.sum_repr u]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      b, coe_basisOfLinearIndependentOfCardEqFinrank]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    change (b.repr u k) * S.metric x (e k x) w = 0
    rw [S.metric.apply_comm x (e k x) w, hw k, mul_zero]
  refine sub_eq_zero.mp (horth_sub _ fun k ↦ ?_)
  rw [map_sub, sub_apply, hcoeff k]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, he_orth]
  rw [Finset.sum_eq_single k]
  · simp
  · intro m _ hmk
    simp [hmk]
  · intro hk'
    exact (hk' (Finset.mem_univ k)).elim

/-- **Curvature tensor expansion along a smooth frame**: if `∇_{e_j} e_k = ∑ m, Γ_{jk}^m • e_m`
for smooth functions `Γ_{jk}^m : U → ℝ`, then
`R(e_i, e_j) e_k = ∑ m, ((e_i Γ_{jk}^m) • e_m + Γ_{jk}^m • ∇_{e_i} e_m - (e_j Γ_{ik}^m) • e_m -
Γ_{ik}^m • ∇_{e_j} e_m) - ∇_{[e_i, e_j]} e_k`. -/
theorem curvatureTensor_frame_eq (S : AlmostParacontactRiemannianStructure I3 U)
    (e : Fin 3 → Π x : U, TangentSpace I3 x)
    (he_diff : ∀ i, ContMDiff I3 (I3.prod 𝓘(ℝ, E3)) ∞
      (fun x : U ↦ TotalSpace.mk' E3 (E := TangentSpace I3) x (e i x)))
    (Γ : Fin 3 → Fin 3 → Fin 3 → U → ℝ) (hΓ_diff : ∀ j k m, ContMDiff I3 𝓘(ℝ) ∞ (Γ j k m))
    (hcov : ∀ (j k : Fin 3) (y : U), S.cov (e k) y (e j y) = ∑ m : Fin 3, Γ j k m y • e m y)
    (x : U) (i j k : Fin 3) :
    S.cov.curvatureTensor x (e i x) (e j x) (e k x) =
      ∑ m : Fin 3,
        (mvfderiv I3 (Γ j k m) x (e i x) • e m x + Γ j k m x • S.cov (e m) x (e i x)) -
      ∑ m : Fin 3,
        (mvfderiv I3 (Γ i k m) x (e j x) • e m x + Γ i k m x • S.cov (e m) x (e j x)) -
      S.cov (e k) x (mlieBracket I3 (e i) (e j) x) := by
  rw [S.cov.curvatureTensor_apply x (he_diff i) (he_diff j) (he_diff k),
    CovariantDerivative.curvatureOperator_apply]
  have hcovd := S.cov.isCovariantDerivativeOnUniv
  have hcov_sum (p : Fin 3) (v : TangentSpace I3 x) :
      S.cov (fun y ↦ S.cov (e k) y (e p y)) x v =
        ∑ m : Fin 3, (mvfderiv I3 (Γ p k m) x v • e m x + Γ p k m x • S.cov (e m) x v) := by
    have hfun : (fun y : U ↦ S.cov (e k) y (e p y)) =
        (Γ p k 0 • e 0) + ((Γ p k 1 • e 1) + (Γ p k 2 • e 2)) := by
      funext y
      rw [hcov p k y, Fin.sum_univ_three]
      simp [add_assoc]
    have hterm (m : Fin 3) :
        MDifferentiableAt I3 (I3.prod 𝓘(ℝ, E3))
          (fun y : U ↦ TotalSpace.mk' E3 (E := TangentSpace I3) y ((Γ p k m • e m) y)) x :=
      ((hΓ_diff p k m).mdifferentiableAt (by norm_num)).smul_section
        ((he_diff m).mdifferentiableAt (by norm_num))
    rw [hfun, hcovd.add (hterm 0) (mdifferentiableAt_add_section (hterm 1) (hterm 2))
        (Set.mem_univ x),
      add_apply, hcovd.add (hterm 1) (hterm 2) (Set.mem_univ x), add_apply,
      hcovd.leibniz ((he_diff 0).mdifferentiableAt (by norm_num))
        ((hΓ_diff p k 0).mdifferentiableAt (by norm_num)) (Set.mem_univ x),
      hcovd.leibniz ((he_diff 1).mdifferentiableAt (by norm_num))
        ((hΓ_diff p k 1).mdifferentiableAt (by norm_num)) (Set.mem_univ x),
      hcovd.leibniz ((he_diff 2).mdifferentiableAt (by norm_num))
        ((hΓ_diff p k 2).mdifferentiableAt (by norm_num)) (Set.mem_univ x),
      Fin.sum_univ_three]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    module
  rw [hcov_sum j (e i x), hcov_sum i (e j x)]

/-- Constant-curvature extension from a 3-frame basis: if `R(b i, b j) b k = κ (g(b j, b k) b i -
g(b i, b k) b j)` on all basis triples, then the same formula holds for all tangent vectors. -/
theorem curvatureTensor_eq_const_of_basis3 (S : AlmostParacontactRiemannianStructure I3 U) (x : U)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I3 x)) (κ : ℝ)
    (hR : ∀ i j k : Fin 3,
      S.cov.curvatureTensor x (b i) (b j) (b k) =
        κ • (S.metric x (b j) (b k) • b i - S.metric x (b i) (b k) • b j))
    (u v w : TangentSpace I3 x) :
    S.cov.curvatureTensor x u v w = κ • (S.metric x v w • u - S.metric x u w • v) := by
  conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v, ← b.sum_repr w]
  conv_rhs => rw [← b.sum_repr u, ← b.sum_repr v, ← b.sum_repr w]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, hR]
  simp only [smul_eq_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_smul, Finset.smul_sum,
    smul_sub, smul_smul, Finset.sum_sub_distrib]
  congr 1
  · trans ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        (b.repr w k * (b.repr v j * (b.repr u i * (κ * S.metric x (b j) (b k))))) • b i
    · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      exact congrArg (· • b i) (by ring)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    exact congrArg (· • b j) (by ring)

end DiagMetric

end Papers.arxiv_2012_00523
