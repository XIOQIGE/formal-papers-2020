module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calin Iulian Martin, Ronald Quirchmayr, "A
   steady stratified purely azimuthal flow representing the Antarctic Circumpolar Current",
   arXiv:2010.09389 (v1), https://arxiv.org/abs/2010.09389, DOI:
   https://doi.org/10.1007/s00605-019-01332. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Defs.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Stratified Purely Azimuthal Antarctic Circumpolar Current Model

Formulates the governing equations and boundary conditions for the steady, stratified, purely
azimuthal Antarctic Circumpolar Current (ACC) model in the $f$-plane at latitude $\phi = -\pi/4$
(the 45th parallel south), together with the explicit solution formulas for velocity, pressure,
and recovered forcing.

## Main declarations

- `Papers.arxiv_2010_09389.fluidDomain`: the fluid domain
  $\mathcal{D} = \mathbb{R}^2 \times [-d, 0] \subset \mathbb{R}^3$.
- `Papers.arxiv_2010_09389.partialX`, `Papers.arxiv_2010_09389.partialY`,
  `Papers.arxiv_2010_09389.partialZ`: coordinate partial derivatives on $\mathcal{D}$.
- `Papers.arxiv_2010_09389.windStress`: the wind stress $\tau(y, z) = \rho(y, z)\nu(z)u_z$.
- `Papers.arxiv_2010_09389.IsAzimuthalACCSolution`: predicate characterizing $C^2$ solutions
  $(u, P)$ of the governing system with no-slip bottom and prescribed surface pressure and wind
  stress.
- `Papers.arxiv_2010_09389.explicitVelocity`: the explicit azimuthal velocity profile.
- `Papers.arxiv_2010_09389.explicitPressure`: the explicit hydrostatic/Coriolis pressure field.
- `Papers.arxiv_2010_09389.recoveredForcing`: the meridional forcing term recovered from the
  second momentum equation.

## Source correspondence

- `arXiv:2010.09389v1`, Section 2 (equations (2.1)--(2.9)) and Section 3 (equations (3.1)--(3.2)).
-/

namespace Papers.arxiv_2010_09389

public section

/-- The ocean fluid domain $\mathcal{D} := \mathbb{R}^2 \times [-d, 0] \subset \mathbb{R}^3$
bounded below by the flat bed at $z = -d$ and above by the flat surface at $z = 0$. -/
def fluidDomain (d : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Set.univ ×ˢ Set.univ ×ˢ Set.Icc (-d) 0

theorem fluidDomain_def (d : ℝ) :
    fluidDomain d = Set.univ ×ˢ Set.univ ×ˢ Set.Icc (-d) 0 := by
  unfold fluidDomain; rfl

@[simp]
theorem mem_fluidDomain_iff {d : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ fluidDomain d ↔ p.2.2 ∈ Set.Icc (-d) 0 := by
  simp [fluidDomain]

theorem uniqueDiffOn_fluidDomain {d : ℝ} (hd : 0 < d) :
    UniqueDiffOn ℝ (fluidDomain d) := by
  rw [fluidDomain_def]
  exact UniqueDiffOn.prod (uniqueDiffOn_univ (𝕜 := ℝ))
    (UniqueDiffOn.prod (uniqueDiffOn_univ (𝕜 := ℝ)) (uniqueDiffOn_Icc (by linarith : -d < 0)))

theorem mem_closure_interior_fluidDomain {d : ℝ} (hd : 0 < d) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ fluidDomain d) :
    p ∈ closure (interior (fluidDomain d)) := by
  rw [fluidDomain_def]
  simp [interior_prod_eq, closure_prod_eq, closure_Ioo (by linarith : -d ≠ 0),
    mem_fluidDomain_iff.mp hp]

/-- Partial derivative with respect to the azimuthal (zonal) coordinate $x$. -/
noncomputable def partialX (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ f (x, p.2.1, p.2.2)) p.1

/-- Partial derivative with respect to the meridional (latitudinal) coordinate $y$. -/
noncomputable def partialY (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun y ↦ f (p.1, y, p.2.2)) p.2.1

/-- Partial derivative with respect to the vertical coordinate $z$ within $[-d, 0]$. -/
noncomputable def partialZ (d : ℝ) (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  derivWithin (fun z ↦ f (p.1, p.2.1, z)) (Set.Icc (-d) 0) p.2.2

theorem partialX_def (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    partialX f p = deriv (fun x ↦ f (x, p.2.1, p.2.2)) p.1 := by
  unfold partialX; rfl

theorem partialY_def (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    partialY f p = deriv (fun y ↦ f (p.1, y, p.2.2)) p.2.1 := by
  unfold partialY; rfl

theorem partialZ_def (d : ℝ) (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    partialZ d f p = derivWithin (fun z ↦ f (p.1, p.2.1, z)) (Set.Icc (-d) 0) p.2.2 := by
  unfold partialZ; rfl

theorem partialX_eq_of_hasDerivAt {f : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ} {f' : ℝ}
    (h : HasDerivAt (fun x ↦ f (x, p.2.1, p.2.2)) f' p.1) :
    partialX f p = f' := by
  rw [partialX_def]; exact h.deriv

theorem partialY_eq_of_hasDerivAt {f : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ} {f' : ℝ}
    (h : HasDerivAt (fun y ↦ f (p.1, y, p.2.2)) f' p.2.1) :
    partialY f p = f' := by
  rw [partialY_def]; exact h.deriv

theorem partialZ_eq_of_hasDerivWithinAt {d : ℝ} (hd : 0 < d) {f : ℝ × ℝ × ℝ → ℝ}
    {p : ℝ × ℝ × ℝ} (hp : p.2.2 ∈ Set.Icc (-d) 0) {f' : ℝ}
    (h : HasDerivWithinAt (fun z ↦ f (p.1, p.2.1, z)) f' (Set.Icc (-d) 0) p.2.2) :
    partialZ d f p = f' := by
  rw [partialZ_def]; exact h.derivWithin (uniqueDiffOn_Icc (by linarith : -d < 0) _ hp)

theorem partialZ_eq_of_hasDerivAt {d : ℝ} (hd : 0 < d) {f : ℝ × ℝ × ℝ → ℝ}
    {p : ℝ × ℝ × ℝ} (hp : p.2.2 ∈ Set.Icc (-d) 0) {f' : ℝ}
    (h : HasDerivAt (fun z ↦ f (p.1, p.2.1, z)) f' p.2.2) :
    partialZ d f p = f' :=
  partialZ_eq_of_hasDerivWithinAt hd hp h.hasDerivWithinAt

section SliceCalculus

private def sliceX (p : ℝ × ℝ × ℝ) (x : ℝ) : ℝ × ℝ × ℝ := (x, p.2.1, p.2.2)
private def sliceY (p : ℝ × ℝ × ℝ) (y : ℝ) : ℝ × ℝ × ℝ := (p.1, y, p.2.2)
private def sliceZ (p : ℝ × ℝ × ℝ) (z : ℝ) : ℝ × ℝ × ℝ := (p.1, p.2.1, z)

private lemma hasDerivAt_sliceX (p : ℝ × ℝ × ℝ) (x : ℝ) :
    HasDerivAt (sliceX p) (1, 0, 0) x :=
  (hasDerivAt_id x).prodMk ((hasDerivAt_const x p.2.1).prodMk (hasDerivAt_const x p.2.2))

private lemma hasDerivAt_sliceY (p : ℝ × ℝ × ℝ) (y : ℝ) :
    HasDerivAt (sliceY p) (0, 1, 0) y :=
  (hasDerivAt_const y p.1).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y p.2.2))

private lemma hasDerivAt_sliceZ (p : ℝ × ℝ × ℝ) (z : ℝ) :
    HasDerivAt (sliceZ p) (0, 0, 1) z :=
  (hasDerivAt_const z p.1).prodMk ((hasDerivAt_const z p.2.1).prodMk (hasDerivAt_id z))

theorem partialX_eq_fderivWithin {d : ℝ} {f : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ fluidDomain d) (hf : DifferentiableWithinAt ℝ f (fluidDomain d) p) :
    partialX f p = fderivWithin ℝ f (fluidDomain d) p (1, 0, 0) := by
  have hmaps : Set.MapsTo (sliceX p) Set.univ (fluidDomain d) := by
    intro x _
    simpa [sliceX] using hp
  have hcomp : HasDerivAt (f ∘ sliceX p) (fderivWithin ℝ f (fluidDomain d) p (1, 0, 0)) p.1 := by
    have h1 := hf.hasFDerivWithinAt.comp_hasDerivWithinAt p.1
      (hasDerivAt_sliceX p p.1).hasDerivWithinAt hmaps
    rw [hasDerivWithinAt_univ] at h1
    simpa [Function.comp_def, sliceX] using h1
  exact partialX_eq_of_hasDerivAt hcomp

theorem partialY_eq_fderivWithin {d : ℝ} {f : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ fluidDomain d) (hf : DifferentiableWithinAt ℝ f (fluidDomain d) p) :
    partialY f p = fderivWithin ℝ f (fluidDomain d) p (0, 1, 0) := by
  have hmaps : Set.MapsTo (sliceY p) Set.univ (fluidDomain d) := by
    intro y _
    simpa [sliceY] using hp
  have hcomp : HasDerivAt (f ∘ sliceY p) (fderivWithin ℝ f (fluidDomain d) p (0, 1, 0)) p.2.1 := by
    have h1 := hf.hasFDerivWithinAt.comp_hasDerivWithinAt p.2.1
      (hasDerivAt_sliceY p p.2.1).hasDerivWithinAt hmaps
    rw [hasDerivWithinAt_univ] at h1
    simpa [Function.comp_def, sliceY] using h1
  exact partialY_eq_of_hasDerivAt hcomp

theorem partialZ_eq_fderivWithin {d : ℝ} (hd : 0 < d) {f : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ fluidDomain d) (hf : DifferentiableWithinAt ℝ f (fluidDomain d) p) :
    partialZ d f p = fderivWithin ℝ f (fluidDomain d) p (0, 0, 1) := by
  have hmaps : Set.MapsTo (sliceZ p) (Set.Icc (-d) 0) (fluidDomain d) := by
    intro z hz
    simpa [sliceZ] using hz
  have hcomp : HasDerivWithinAt (f ∘ sliceZ p)
      (fderivWithin ℝ f (fluidDomain d) p (0, 0, 1)) (Set.Icc (-d) 0) p.2.2 := by
    have h1 := hf.hasFDerivWithinAt.comp_hasDerivWithinAt p.2.2
      (hasDerivAt_sliceZ p p.2.2).hasDerivWithinAt hmaps
    simpa [Function.comp_def, sliceZ] using h1
  exact partialZ_eq_of_hasDerivWithinAt hd (mem_fluidDomain_iff.mp hp) hcomp

private lemma fderivWithin_apply_eq {d : ℝ} (hd : 0 < d) {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (fluidDomain d)) (v : ℝ × ℝ × ℝ) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ fluidDomain d) :
    HasFDerivWithinAt (fun q ↦ fderivWithin ℝ f (fluidDomain d) q v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp
        (fderivWithin ℝ (fderivWithin ℝ f (fluidDomain d)) (fluidDomain d) p))
      (fluidDomain d) p := by
  have h1 : ContDiffOn ℝ 1 (fderivWithin ℝ f (fluidDomain d)) (fluidDomain d) :=
    hf.fderivWithin (uniqueDiffOn_fluidDomain hd) (by norm_num)
  have hdiff : DifferentiableWithinAt ℝ (fderivWithin ℝ f (fluidDomain d)) (fluidDomain d) p :=
    (h1 p hp).differentiableWithinAt (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasFDerivWithinAt p
    hdiff.hasFDerivWithinAt

/-- Symmetry of mixed $x$- and $y$-partial derivatives on $\mathcal{D}$ for $C^2$ functions. -/
theorem partialY_partialX_eq {d : ℝ} (hd : 0 < d) {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (fluidDomain d)) {p : ℝ × ℝ × ℝ} (hp : p ∈ fluidDomain d) :
    partialY (partialX f) p = partialX (partialY f) p := by
  have hud := uniqueDiffOn_fluidDomain hd
  have hsymm : IsSymmSndFDerivWithinAt ℝ f (fluidDomain d) p :=
    (hf p hp).isSymmSndFDerivWithinAt (by simp) hud (mem_closure_interior_fluidDomain hd hp) hp
  have hcongrX : Set.EqOn (partialX f) (fun q ↦ fderivWithin ℝ f (fluidDomain d) q (1, 0, 0))
      (fluidDomain d) := fun q hq ↦
    partialX_eq_fderivWithin hq ((hf q hq).differentiableWithinAt (by norm_num))
  have hcongrY : Set.EqOn (partialY f) (fun q ↦ fderivWithin ℝ f (fluidDomain d) q (0, 1, 0))
      (fluidDomain d) := fun q hq ↦
    partialY_eq_fderivWithin hq ((hf q hq).differentiableWithinAt (by norm_num))
  have hdX := (fderivWithin_apply_eq hd hf (1, 0, 0) hp).congr hcongrX (hcongrX hp)
  have hdY := (fderivWithin_apply_eq hd hf (0, 1, 0) hp).congr hcongrY (hcongrY hp)
  rw [partialY_eq_fderivWithin hp hdX.differentiableWithinAt,
    partialX_eq_fderivWithin hp hdY.differentiableWithinAt,
    hdX.fderivWithin (hud _ hp), hdY.fderivWithin (hud _ hp)]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hsymm.eq (1, 0, 0) (0, 1, 0)).symm

/-- Symmetry of mixed $x$- and $z$-partial derivatives on $\mathcal{D}$ for $C^2$ functions. -/
theorem partialZ_partialX_eq {d : ℝ} (hd : 0 < d) {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (fluidDomain d)) {p : ℝ × ℝ × ℝ} (hp : p ∈ fluidDomain d) :
    partialZ d (partialX f) p = partialX (partialZ d f) p := by
  have hud := uniqueDiffOn_fluidDomain hd
  have hsymm : IsSymmSndFDerivWithinAt ℝ f (fluidDomain d) p :=
    (hf p hp).isSymmSndFDerivWithinAt (by simp) hud (mem_closure_interior_fluidDomain hd hp) hp
  have hcongrX : Set.EqOn (partialX f) (fun q ↦ fderivWithin ℝ f (fluidDomain d) q (1, 0, 0))
      (fluidDomain d) := fun q hq ↦
    partialX_eq_fderivWithin hq ((hf q hq).differentiableWithinAt (by norm_num))
  have hcongrZ : Set.EqOn (partialZ d f) (fun q ↦ fderivWithin ℝ f (fluidDomain d) q (0, 0, 1))
      (fluidDomain d) := fun q hq ↦
    partialZ_eq_fderivWithin hd hq ((hf q hq).differentiableWithinAt (by norm_num))
  have hdX := (fderivWithin_apply_eq hd hf (1, 0, 0) hp).congr hcongrX (hcongrX hp)
  have hdZ := (fderivWithin_apply_eq hd hf (0, 0, 1) hp).congr hcongrZ (hcongrZ hp)
  rw [partialZ_eq_fderivWithin hd hp hdX.differentiableWithinAt,
    partialX_eq_fderivWithin hp hdZ.differentiableWithinAt,
    hdX.fderivWithin (hud _ hp), hdZ.fderivWithin (hud _ hp)]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hsymm.eq (1, 0, 0) (0, 0, 1)).symm

theorem eq_of_partialX_eq_zero {f : ℝ × ℝ × ℝ → ℝ} {y z : ℝ}
    (hdiff : ∀ x, DifferentiableAt ℝ (fun x' ↦ f (x', y, z)) x)
    (hzero : ∀ x, partialX f (x, y, z) = 0) (x : ℝ) :
    f (x, y, z) = f (0, y, z) :=
  Convex.is_const_of_fderivWithin_eq_zero (f := fun x' ↦ f (x', y, z)) (convex_univ (𝕜 := ℝ))
    (fun x' _ ↦ (hdiff x').differentiableWithinAt)
    (fun x' _ ↦ by
      rw [fderivWithin_univ, ← toSpanSingleton_deriv]
      change ContinuousLinearMap.toSpanSingleton ℝ (partialX f (x', y, z)) = 0
      simp [hzero x'])
    (Set.mem_univ x) (Set.mem_univ 0)

theorem eq_of_partialY_eq_zero {f : ℝ × ℝ × ℝ → ℝ} {x z : ℝ}
    (hdiff : ∀ y, DifferentiableAt ℝ (fun y' ↦ f (x, y', z)) y)
    (hzero : ∀ y, partialY f (x, y, z) = 0) (y : ℝ) :
    f (x, y, z) = f (x, 0, z) :=
  Convex.is_const_of_fderivWithin_eq_zero (f := fun y' ↦ f (x, y', z)) (convex_univ (𝕜 := ℝ))
    (fun y' _ ↦ (hdiff y').differentiableWithinAt)
    (fun y' _ ↦ by
      rw [fderivWithin_univ, ← toSpanSingleton_deriv]
      change ContinuousLinearMap.toSpanSingleton ℝ (partialY f (x, y', z)) = 0
      simp [hzero y'])
    (Set.mem_univ y) (Set.mem_univ 0)

theorem eq_of_partialZ_eq_zero {d : ℝ} {f : ℝ × ℝ × ℝ → ℝ} {x y : ℝ}
    (hdiff : DifferentiableOn ℝ (fun z' ↦ f (x, y, z')) (Set.Icc (-d) 0))
    (hzero : ∀ z ∈ Set.Icc (-d) 0, partialZ d f (x, y, z) = 0)
    {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Set.Icc (-d) 0) (hz₂ : z₂ ∈ Set.Icc (-d) 0) :
    f (x, y, z₁) = f (x, y, z₂) :=
  Convex.is_const_of_fderivWithin_eq_zero (f := fun z' ↦ f (x, y, z')) (convex_Icc (-d) 0) hdiff
    (fun z hz ↦ by
      rw [← toSpanSingleton_derivWithin]
      change ContinuousLinearMap.toSpanSingleton ℝ (partialZ d f (x, y, z)) = 0
      simp [hzero z hz])
    hz₁ hz₂

end SliceCalculus

/-- The wind stress $\tau(y, z) := \rho(y, z) \nu(z) u_z(x, y, z)$ associated with density
$\rho$, eddy viscosity $\nu$, and azimuthal velocity $u$. -/
noncomputable def windStress (d : ℝ) (ρ : ℝ × ℝ → ℝ) (ν : ℝ → ℝ)
    (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  ρ (p.2.1, p.2.2) * ν p.2.2 * partialZ d u p

theorem windStress_def (d : ℝ) (ρ : ℝ × ℝ → ℝ) (ν : ℝ → ℝ)
    (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    windStress d ρ ν u p = ρ (p.2.1, p.2.2) * ν p.2.2 * partialZ d u p := by
  unfold windStress; rfl

/-- Mass conservation $\mathrm{div}(\rho \mathbf{u}) = (\rho u)_x = 0$ for a purely azimuthal
velocity field $\mathbf{u} = (u, 0, 0)$ with density $\rho = \rho(y, z)$ reduces to $u_x = 0$
whenever $\rho(y, z) \neq 0$. -/
theorem massConservation_iff_partialX_eq_zero {ρ : ℝ × ℝ → ℝ} {u : ℝ × ℝ × ℝ → ℝ}
    {p : ℝ × ℝ × ℝ} (hρ : ρ (p.2.1, p.2.2) ≠ 0)
    (hu : DifferentiableAt ℝ (fun x ↦ u (x, p.2.1, p.2.2)) p.1) :
    partialX (fun q ↦ ρ (q.2.1, q.2.2) * u q) p = 0 ↔ partialX u p = 0 := by
  have h : HasDerivAt (fun x ↦ ρ (p.2.1, p.2.2) * u (x, p.2.1, p.2.2))
      (ρ (p.2.1, p.2.2) * partialX u p) p.1 :=
    hu.hasDerivAt.const_mul (ρ (p.2.1, p.2.2))
  rw [partialX_eq_of_hasDerivAt h, mul_eq_zero, or_iff_right_iff_imp]
  exact fun h0 ↦ absurd h0 hρ

/-- Predicate asserting that $(u, P)$ is a $C^2$ solution on
$\mathcal{D} = \mathbb{R}^2 \times [-d, 0]$ of the steady stratified purely azimuthal Antarctic
Circumpolar Current governing equations (equations (2.3)--(2.6)) subject to the no-slip bottom
condition at $z = -d$ and prescribed atmospheric pressure $P_{\mathrm{atm}}$ and wind stress
$\tau_0$ at $z = 0$ (equations (2.7)--(2.9)). -/
def IsAzimuthalACCSolution (d Ω g P_atm τ₀ : ℝ) (ρ : ℝ × ℝ → ℝ) (ν : ℝ → ℝ)
    (F : ℝ × ℝ → ℝ) (u P : ℝ × ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (fluidDomain d) ∧
  ContDiffOn ℝ 2 P (fluidDomain d) ∧
  (∀ x y z, z ∈ Set.Icc (-d) 0 →
    0 = -(1 / ρ (y, z)) * partialX P (x, y, z) +
      partialZ d (fun q ↦ ν q.2.2 * partialZ d u q) (x, y, z)) ∧
  (∀ x y z, z ∈ Set.Icc (-d) 0 →
    -(Real.sqrt 2 * Ω * u (x, y, z)) = -(1 / ρ (y, z)) * partialY P (x, y, z) + F (y, z)) ∧
  (∀ x y z, z ∈ Set.Icc (-d) 0 →
    -(Real.sqrt 2 * Ω * u (x, y, z)) = -(1 / ρ (y, z)) * partialZ d P (x, y, z) - g) ∧
  (∀ x y z, z ∈ Set.Icc (-d) 0 →
    partialX u (x, y, z) = 0) ∧
  (∀ x y, u (x, y, -d) = 0) ∧
  (∀ x y, P (x, y, 0) = P_atm) ∧
  (∀ x y, windStress d ρ ν u (x, y, 0) = τ₀)

theorem isAzimuthalACCSolution_def (d Ω g P_atm τ₀ : ℝ) (ρ : ℝ × ℝ → ℝ) (ν : ℝ → ℝ)
    (F : ℝ × ℝ → ℝ) (u P : ℝ × ℝ × ℝ → ℝ) :
    IsAzimuthalACCSolution d Ω g P_atm τ₀ ρ ν F u P ↔
      ContDiffOn ℝ 2 u (fluidDomain d) ∧
      ContDiffOn ℝ 2 P (fluidDomain d) ∧
      (∀ x y z, z ∈ Set.Icc (-d) 0 →
        0 = -(1 / ρ (y, z)) * partialX P (x, y, z) +
          partialZ d (fun q ↦ ν q.2.2 * partialZ d u q) (x, y, z)) ∧
      (∀ x y z, z ∈ Set.Icc (-d) 0 →
        -(Real.sqrt 2 * Ω * u (x, y, z)) = -(1 / ρ (y, z)) * partialY P (x, y, z) + F (y, z)) ∧
      (∀ x y z, z ∈ Set.Icc (-d) 0 →
        -(Real.sqrt 2 * Ω * u (x, y, z)) = -(1 / ρ (y, z)) * partialZ d P (x, y, z) - g) ∧
      (∀ x y z, z ∈ Set.Icc (-d) 0 →
        partialX u (x, y, z) = 0) ∧
      (∀ x y, u (x, y, -d) = 0) ∧
      (∀ x y, P (x, y, 0) = P_atm) ∧
      (∀ x y, windStress d ρ ν u (x, y, 0) = τ₀) := by
  unfold IsAzimuthalACCSolution; rfl

theorem IsAzimuthalACCSolution.contDiffOn_u {d Ω g P_atm τ₀ : ℝ} {ρ : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    {F : ℝ × ℝ → ℝ} {u P : ℝ × ℝ × ℝ → ℝ}
    (h : IsAzimuthalACCSolution d Ω g P_atm τ₀ ρ ν F u P) :
    ContDiffOn ℝ 2 u (fluidDomain d) := h.1

theorem IsAzimuthalACCSolution.contDiffOn_P {d Ω g P_atm τ₀ : ℝ} {ρ : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    {F : ℝ × ℝ → ℝ} {u P : ℝ × ℝ × ℝ → ℝ}
    (h : IsAzimuthalACCSolution d Ω g P_atm τ₀ ρ ν F u P) :
    ContDiffOn ℝ 2 P (fluidDomain d) := h.2.1

theorem IsAzimuthalACCSolution.momentumX {d Ω g P_atm τ₀ : ℝ} {ρ : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    {F : ℝ × ℝ → ℝ} {u P : ℝ × ℝ × ℝ → ℝ}
    (h : IsAzimuthalACCSolution d Ω g P_atm τ₀ ρ ν F u P) {x y z : ℝ}
    (hz : z ∈ Set.Icc (-d) 0) :
    0 = -(1 / ρ (y, z)) * partialX P (x, y, z) +
      partialZ d (fun q ↦ ν q.2.2 * partialZ d u q) (x, y, z) := h.2.2.1 x y z hz

theorem IsAzimuthalACCSolution.momentumY {d Ω g P_atm τ₀ : ℝ} {ρ : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    {F : ℝ × ℝ → ℝ} {u P : ℝ × ℝ × ℝ → ℝ}
    (h : IsAzimuthalACCSolution d Ω g P_atm τ₀ ρ ν F u P) {x y z : ℝ}
    (hz : z ∈ Set.Icc (-d) 0) :
    -(Real.sqrt 2 * Ω * u (x, y, z)) = -(1 / ρ (y, z)) * partialY P (x, y, z) + F (y, z) :=
  h.2.2.2.1 x y z hz

theorem IsAzimuthalACCSolution.momentumZ {d Ω g P_atm τ₀ : ℝ} {ρ : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    {F : ℝ × ℝ → ℝ} {u P : ℝ × ℝ × ℝ → ℝ}
    (h : IsAzimuthalACCSolution d Ω g P_atm τ₀ ρ ν F u P) {x y z : ℝ}
    (hz : z ∈ Set.Icc (-d) 0) :
    -(Real.sqrt 2 * Ω * u (x, y, z)) = -(1 / ρ (y, z)) * partialZ d P (x, y, z) - g :=
  h.2.2.2.2.1 x y z hz

theorem IsAzimuthalACCSolution.continuity {d Ω g P_atm τ₀ : ℝ} {ρ : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    {F : ℝ × ℝ → ℝ} {u P : ℝ × ℝ × ℝ → ℝ}
    (h : IsAzimuthalACCSolution d Ω g P_atm τ₀ ρ ν F u P) {x y z : ℝ}
    (hz : z ∈ Set.Icc (-d) 0) :
    partialX u (x, y, z) = 0 := h.2.2.2.2.2.1 x y z hz

theorem IsAzimuthalACCSolution.bottom_vel {d Ω g P_atm τ₀ : ℝ} {ρ : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    {F : ℝ × ℝ → ℝ} {u P : ℝ × ℝ × ℝ → ℝ}
    (h : IsAzimuthalACCSolution d Ω g P_atm τ₀ ρ ν F u P) (x y : ℝ) :
    u (x, y, -d) = 0 := h.2.2.2.2.2.2.1 x y

theorem IsAzimuthalACCSolution.surf_pressure {d Ω g P_atm τ₀ : ℝ} {ρ : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    {F : ℝ × ℝ → ℝ} {u P : ℝ × ℝ × ℝ → ℝ}
    (h : IsAzimuthalACCSolution d Ω g P_atm τ₀ ρ ν F u P) (x y : ℝ) :
    P (x, y, 0) = P_atm := h.2.2.2.2.2.2.2.1 x y

theorem IsAzimuthalACCSolution.surf_windStress {d Ω g P_atm τ₀ : ℝ} {ρ : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    {F : ℝ × ℝ → ℝ} {u P : ℝ × ℝ × ℝ → ℝ}
    (h : IsAzimuthalACCSolution d Ω g P_atm τ₀ ρ ν F u P) (x y : ℝ) :
    windStress d ρ ν u (x, y, 0) = τ₀ := h.2.2.2.2.2.2.2.2 x y

theorem isAzimuthalACCSolution_of_equations {d Ω g P_atm τ₀ : ℝ} {ρ : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    {F : ℝ × ℝ → ℝ} {u P : ℝ × ℝ × ℝ → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (fluidDomain d))
    (hP_c2 : ContDiffOn ℝ 2 P (fluidDomain d))
    (heq1 : ∀ x y z, z ∈ Set.Icc (-d) 0 →
      0 = -(1 / ρ (y, z)) * partialX P (x, y, z) +
        partialZ d (fun q ↦ ν q.2.2 * partialZ d u q) (x, y, z))
    (heq2 : ∀ x y z, z ∈ Set.Icc (-d) 0 →
      -(Real.sqrt 2 * Ω * u (x, y, z)) = -(1 / ρ (y, z)) * partialY P (x, y, z) + F (y, z))
    (heq3 : ∀ x y z, z ∈ Set.Icc (-d) 0 →
      -(Real.sqrt 2 * Ω * u (x, y, z)) = -(1 / ρ (y, z)) * partialZ d P (x, y, z) - g)
    (heq4 : ∀ x y z, z ∈ Set.Icc (-d) 0 → partialX u (x, y, z) = 0)
    (hbot : ∀ x y, u (x, y, -d) = 0)
    (hsurfP : ∀ x y, P (x, y, 0) = P_atm)
    (hsurfτ : ∀ x y, windStress d ρ ν u (x, y, 0) = τ₀) :
    IsAzimuthalACCSolution d Ω g P_atm τ₀ ρ ν F u P :=
  ⟨hu_c2, hP_c2, heq1, heq2, heq3, heq4, hbot, hsurfP, hsurfτ⟩

/-- The explicit azimuthal velocity profile
$$u(y, z) = \frac{\tau_0}{\rho(y, 0)} \int_{-d}^z \frac{\mathrm{d}\zeta}{\nu(\zeta)}.$$ -/
noncomputable def explicitVelocity (d τ₀ : ℝ) (ρ : ℝ × ℝ → ℝ) (ν : ℝ → ℝ)
    (y z : ℝ) : ℝ :=
  (τ₀ / ρ (y, 0)) * ∫ ζ in (-d)..z, (ν ζ)⁻¹

theorem explicitVelocity_def (d τ₀ : ℝ) (ρ : ℝ × ℝ → ℝ) (ν : ℝ → ℝ) (y z : ℝ) :
    explicitVelocity d τ₀ ρ ν y z = (τ₀ / ρ (y, 0)) * ∫ ζ in (-d)..z, (ν ζ)⁻¹ := by
  unfold explicitVelocity; rfl

/-- The explicit pressure field
$$P(y, z) = \sqrt{2}\Omega \int_0^z \rho(y, \zeta) u(y, \zeta)\,\mathrm{d}\zeta
  - g \int_0^z \rho(y, \zeta)\,\mathrm{d}\zeta + P_{\mathrm{atm}}.$$ -/
noncomputable def explicitPressure (d Ω g P_atm τ₀ : ℝ) (ρ : ℝ × ℝ → ℝ) (ν : ℝ → ℝ)
    (y z : ℝ) : ℝ :=
  Real.sqrt 2 * Ω * (∫ ζ in (0 : ℝ)..z, ρ (y, ζ) * explicitVelocity d τ₀ ρ ν y ζ) -
    g * (∫ ζ in (0 : ℝ)..z, ρ (y, ζ)) + P_atm

theorem explicitPressure_def (d Ω g P_atm τ₀ : ℝ) (ρ : ℝ × ℝ → ℝ) (ν : ℝ → ℝ)
    (y z : ℝ) :
    explicitPressure d Ω g P_atm τ₀ ρ ν y z =
      Real.sqrt 2 * Ω * (∫ ζ in (0 : ℝ)..z, ρ (y, ζ) * explicitVelocity d τ₀ ρ ν y ζ) -
        g * (∫ ζ in (0 : ℝ)..z, ρ (y, ζ)) + P_atm := by
  unfold explicitPressure; rfl

/-- The forcing term $F(y, z)$ recovered from the second momentum equation (2.4):
$$F(y, z) = \frac{1}{\rho(y, z)} P_y(y, z) - \sqrt{2}\Omega u(y, z).$$ -/
noncomputable def recoveredForcing (d Ω g P_atm τ₀ : ℝ) (ρ : ℝ × ℝ → ℝ) (ν : ℝ → ℝ)
    (y z : ℝ) : ℝ :=
  (1 / ρ (y, z)) * partialY (fun q ↦ explicitPressure d Ω g P_atm τ₀ ρ ν q.2.1 q.2.2)
    (0, y, z) - Real.sqrt 2 * Ω * explicitVelocity d τ₀ ρ ν y z

theorem recoveredForcing_def (d Ω g P_atm τ₀ : ℝ) (ρ : ℝ × ℝ → ℝ) (ν : ℝ → ℝ)
    (y z : ℝ) :
    recoveredForcing d Ω g P_atm τ₀ ρ ν y z =
      (1 / ρ (y, z)) * partialY (fun q ↦ explicitPressure d Ω g P_atm τ₀ ρ ν q.2.1 q.2.2)
        (0, y, z) - Real.sqrt 2 * Ω * explicitVelocity d τ₀ ρ ν y z := by
  unfold recoveredForcing; rfl

end

end Papers.arxiv_2010_09389
