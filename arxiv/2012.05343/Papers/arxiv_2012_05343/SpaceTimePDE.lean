module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi G. Patel, Indu Manickam, Nathaniel A.
   Trask, Mitchell A. Wood, Myoungkyu Lee, Ignacio Tomas, Eric C. Cyr, "Thermodynamically
   consistent physics-informed neural networks for hyperbolic systems", arXiv:2012.05343,
   https://arxiv.org/abs/2012.05343. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.WeakConservation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# Space-Time Conservation Laws and Entropy Viscosity

Formalization of Section 2, Part 1 (Equations (1)–(4)) of Patel, Manickam, Trask, Wood, Lee,
Tomas, and Cyr, *Thermodynamically consistent physics-informed neural networks for hyperbolic
systems* (`arXiv:2012.05343`), under standard Lean axioms:

1. **Space-time coordinates and generalized divergence**:
   `spaceTimeCoord`, `timeOfCoord`, `spaceOfCoord`, `spatialDiv`, `spatialFluxDiv`,
   `spaceTimeDiv`, `spaceTimeFluxDiv`, and exact space-time splitting identities.
2. **Extended space-time flux and conservation IBVP**:
   `extendedFlux`, `extendedEntropyFlux`, `IsClassicalConservationIBVP`, and equivalence between
   $\partial_t \bm{u} + \nabla_x \cdot (\bm{F} \circ \bm{u}) = 0$ and
   `spaceTimeFluxDiv (extendedFlux F u) = 0`.
3. **Entropy-flux compatibility, smooth conservation, and viscous dissipation**:
   `IsEntropyFluxPairOn`, chain-rule identity for `spaceTimeDiv (extendedEntropyFlux η q u)`,
   smooth entropy conservation, parabolic viscous conservation law `IsViscousConservationLaw`,
   convex-entropy viscous dissipation (`hessian_nonneg_of_convexOn`), and zero-viscosity weak
   entropy inequality as $\varepsilon \to 0^+$.

Integral space-time balance laws (`\label{spacetimeClawint}`), the Gauss divergence theorem on
affine parallelepiped control volumes, and the non-vacuity Burgers rarefaction witness live in
`Papers.«arxiv-2012.05343».SpaceTimeBalance`.

## Source correspondence

Corresponds to Section 2 of `main.tex` (lines 117–156):
- `\label{eq:pde}`: `IsClassicalConservationIBVP`
- `\label{eq:limpde}`: `IsViscousConservationLaw`
- `\label{eq:pdie}`: `viscous_entropy_dissipation_le`, `weak_entropy_inequality_of_viscous_limit`
- `\label{spacetimeClaw}`: `extendedFlux`, `extendedEntropyFlux`,
  `spaceTimeFluxDiv_extendedFlux_eq_zero_iff`,
  `spaceTimeDiv_extendedEntropyFlux_eq_zero_of_fluxDiv_eq_zero`
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Papers.arxiv_2012_05343

/-! ### 1. Space-time coordinate packing and generalized divergence -/

section CoordinatesAndDivergence

/-- Pack time `t` (index `0`) and spatial vector `x : Fin d → ℝ` (indices `i.succ`) into
`Fin (d + 1) → ℝ`. -/
def spaceTimeCoord {d : ℕ} (t : ℝ) (x : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.cons t x

/-- Extract the time coordinate (index `0`) from `z : Fin (d + 1) → ℝ`. -/
def timeOfCoord {d : ℕ} (z : Fin (d + 1) → ℝ) : ℝ := z 0

/-- Extract the spatial coordinate vector (indices `i.succ`) from `z : Fin (d + 1) → ℝ`. -/
def spaceOfCoord {d : ℕ} (z : Fin (d + 1) → ℝ) : Fin d → ℝ := Fin.tail z

theorem spaceTimeCoord_def {d : ℕ} (t : ℝ) (x : Fin d → ℝ) :
    spaceTimeCoord t x = Fin.cons t x := rfl

theorem timeOfCoord_def {d : ℕ} (z : Fin (d + 1) → ℝ) : timeOfCoord z = z 0 := rfl

theorem spaceOfCoord_def {d : ℕ} (z : Fin (d + 1) → ℝ) : spaceOfCoord z = Fin.tail z := rfl

@[simp, grind =]
theorem spaceTimeCoord_zero {d : ℕ} (t : ℝ) (x : Fin d → ℝ) : spaceTimeCoord t x 0 = t := rfl

@[simp, grind =]
theorem spaceTimeCoord_succ {d : ℕ} (t : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    spaceTimeCoord t x j.succ = x j := rfl

@[simp, grind =]
theorem timeOfCoord_spaceTimeCoord {d : ℕ} (t : ℝ) (x : Fin d → ℝ) :
    timeOfCoord (spaceTimeCoord t x) = t := rfl

@[simp, grind =]
theorem spaceOfCoord_spaceTimeCoord {d : ℕ} (t : ℝ) (x : Fin d → ℝ) :
    spaceOfCoord (spaceTimeCoord t x) = x := rfl

@[simp, grind =]
theorem spaceTimeCoord_timeOfCoord_spaceOfCoord {d : ℕ} (z : Fin (d + 1) → ℝ) :
    spaceTimeCoord (timeOfCoord z) (spaceOfCoord z) = z := Fin.cons_self_tail z

/-- Derivative of `s ↦ spaceTimeCoord s x` with respect to time `s` is `Pi.single 0 1`. -/
theorem hasDerivAt_spaceTimeCoord_time {d : ℕ} (t : ℝ) (x : Fin d → ℝ) :
    HasDerivAt (fun s ↦ spaceTimeCoord s x) (Pi.single 0 1) t := by
  have hlin : (fun s ↦ spaceTimeCoord s x) =
      fun s ↦ spaceTimeCoord 0 x + s • (Pi.single 0 (1 : ℝ) : Fin (d + 1) → ℝ) := by
    ext s k; refine Fin.cases (by simp) (fun j ↦ by simp) k
  rw [hlin]
  simpa using ((hasDerivAt_id t).smul_const (Pi.single (M := fun _ : Fin (d + 1) ↦ ℝ) 0
    (1 : ℝ))).const_add (spaceTimeCoord 0 x)

/-- Linear embedding `v ↦ spaceTimeCoord 0 v` representing the spatial derivative of
`y ↦ spaceTimeCoord t y`. -/
noncomputable def spaceTimeSpaceEmbedding (d : ℕ) : (Fin d → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) :=
  { toFun := fun v ↦ spaceTimeCoord 0 v
    map_add' := fun u v ↦ by ext k; refine Fin.cases ?_ ?_ k <;> simp
    map_smul' := fun c v ↦ by ext k; refine Fin.cases ?_ ?_ k <;> simp
    cont := continuous_pi fun k ↦ Fin.cases (by simpa using continuous_const)
      (fun j ↦ by simpa using continuous_apply j) k }

@[simp, grind =]
theorem spaceTimeSpaceEmbedding_apply {d : ℕ} (v : Fin d → ℝ) :
    spaceTimeSpaceEmbedding d v = spaceTimeCoord 0 v := rfl

/-- Image of the `j`-th spatial basis vector under `spaceTimeSpaceEmbedding d`. -/
theorem spaceTimeSpaceEmbedding_single {d : ℕ} (j : Fin d) :
    spaceTimeSpaceEmbedding d (Pi.single j 1) = Pi.single j.succ 1 := by
  ext k; refine Fin.cases (by simp) (fun i ↦ ?_) k
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Fin.succ_inj]

theorem hasFDerivAt_spaceTimeCoord_space {d : ℕ} (t : ℝ) (x : Fin d → ℝ) :
    HasFDerivAt (fun y ↦ spaceTimeCoord t y) (spaceTimeSpaceEmbedding d) x := by
  have hfun : (fun y ↦ spaceTimeCoord t y) =
      fun y ↦ spaceTimeCoord t 0 + spaceTimeSpaceEmbedding d y := by
    ext y k; refine Fin.cases ?_ ?_ k <;> simp
  rw [hfun]; exact (spaceTimeSpaceEmbedding d).hasFDerivAt.const_add _

/-- Spatial scalar divergence $\nabla_x \cdot \bm{q}(x) = \sum_{j=1}^d \partial_{x_j} q_j(x)$. -/
noncomputable def spatialDiv {d : ℕ} (q : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, fderiv ℝ (fun y ↦ q y j) x (Pi.single j 1)

theorem spatialDiv_def {d : ℕ} (q : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) :
    spatialDiv q x = ∑ j : Fin d, fderiv ℝ (fun y ↦ q y j) x (Pi.single j 1) := rfl

/-- Componentwise spatial flux divergence
$(\nabla_x \cdot \bm{F}(x))^p = \sum_{j=1}^d \partial_{x_j} F_j^p(x)$. -/
noncomputable def spatialFluxDiv {d P : ℕ} (Flux : (Fin d → ℝ) → Fin d → Fin P → ℝ)
    (x : Fin d → ℝ) : Fin P → ℝ :=
  fun p ↦ ∑ j : Fin d, fderiv ℝ (fun y ↦ Flux y j p) x (Pi.single j 1)

theorem spatialFluxDiv_def {d P : ℕ} (Flux : (Fin d → ℝ) → Fin d → Fin P → ℝ) (x : Fin d → ℝ) :
    spatialFluxDiv Flux x =
      fun p ↦ ∑ j : Fin d, fderiv ℝ (fun y ↦ Flux y j p) x (Pi.single j 1) := rfl

@[simp, grind =]
theorem spatialFluxDiv_apply {d P : ℕ} (Flux : (Fin d → ℝ) → Fin d → Fin P → ℝ)
    (x : Fin d → ℝ) (p : Fin P) :
    spatialFluxDiv Flux x p = ∑ j : Fin d, fderiv ℝ (fun y ↦ Flux y j p) x (Pi.single j 1) := rfl

/-- Space-time generalized scalar divergence
$\mathrm{div}(\bm{Q})(z) = \sum_{k=0}^d \partial_{z_k} Q_k(z)$. -/
noncomputable def spaceTimeDiv {d : ℕ} (Q : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ)
    (z : Fin (d + 1) → ℝ) : ℝ :=
  ∑ k : Fin (d + 1), fderiv ℝ (fun w ↦ Q w k) z (Pi.single k 1)

theorem spaceTimeDiv_def {d : ℕ} (Q : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ)
    (z : Fin (d + 1) → ℝ) :
    spaceTimeDiv Q z = ∑ k : Fin (d + 1), fderiv ℝ (fun w ↦ Q w k) z (Pi.single k 1) := rfl

/-- Space-time generalized vector-valued flux divergence
$\mathrm{div}(\hat{\bm{F}})^p(z) = \sum_{k=0}^d \partial_{z_k} \hat{F}_k^p(z)$. -/
noncomputable def spaceTimeFluxDiv {d P : ℕ} (Fhat : (Fin (d + 1) → ℝ) → Fin (d + 1) → Fin P → ℝ)
    (z : Fin (d + 1) → ℝ) : Fin P → ℝ :=
  fun p ↦ ∑ k : Fin (d + 1), fderiv ℝ (fun w ↦ Fhat w k p) z (Pi.single k 1)

theorem spaceTimeFluxDiv_def {d P : ℕ} (Fhat : (Fin (d + 1) → ℝ) → Fin (d + 1) → Fin P → ℝ)
    (z : Fin (d + 1) → ℝ) :
    spaceTimeFluxDiv Fhat z =
      fun p ↦ ∑ k : Fin (d + 1), fderiv ℝ (fun w ↦ Fhat w k p) z (Pi.single k 1) := rfl

@[simp, grind =]
theorem spaceTimeFluxDiv_apply {d P : ℕ} (Fhat : (Fin (d + 1) → ℝ) → Fin (d + 1) → Fin P → ℝ)
    (z : Fin (d + 1) → ℝ) (p : Fin P) :
    spaceTimeFluxDiv Fhat z p =
      ∑ k : Fin (d + 1), fderiv ℝ (fun w ↦ Fhat w k p) z (Pi.single k 1) := rfl

/-- Decomposition of `spaceTimeDiv Q (spaceTimeCoord t x)` into temporal `deriv` plus
`spatialDiv`. -/
theorem spaceTimeDiv_spaceTimeCoord {d : ℕ} {Q : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ}
    {t : ℝ} {x : Fin d → ℝ}
    (hQ : ∀ k : Fin (d + 1), DifferentiableAt ℝ (fun w ↦ Q w k) (spaceTimeCoord t x)) :
    spaceTimeDiv Q (spaceTimeCoord t x) =
      deriv (fun s ↦ Q (spaceTimeCoord s x) 0) t +
        spatialDiv (fun y j ↦ Q (spaceTimeCoord t y) j.succ) x := by
  rw [spaceTimeDiv_def, Fin.sum_univ_succ, spatialDiv_def]
  congr 1
  · exact ((hQ 0).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_spaceTimeCoord_time t x)).deriv.symm
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc := (hQ j.succ).hasFDerivAt.comp x (hasFDerivAt_spaceTimeCoord_space t x)
    change fderiv ℝ (fun w ↦ Q w j.succ) (spaceTimeCoord t x) (Pi.single j.succ 1) =
      fderiv ℝ ((fun w ↦ Q w j.succ) ∘ spaceTimeCoord t) x (Pi.single j 1)
    rw [hc.fderiv, ContinuousLinearMap.comp_apply, spaceTimeSpaceEmbedding_single]

/-- Componentwise decomposition of `spaceTimeFluxDiv Fhat (spaceTimeCoord t x)` into temporal
`deriv` plus `spatialFluxDiv`. -/
theorem spaceTimeFluxDiv_spaceTimeCoord {d P : ℕ}
    {Fhat : (Fin (d + 1) → ℝ) → Fin (d + 1) → Fin P → ℝ} {t : ℝ} {x : Fin d → ℝ}
    (hFhat : ∀ k : Fin (d + 1), ∀ p : Fin P,
      DifferentiableAt ℝ (fun w ↦ Fhat w k p) (spaceTimeCoord t x)) :
    spaceTimeFluxDiv Fhat (spaceTimeCoord t x) =
      fun p ↦ deriv (fun s ↦ Fhat (spaceTimeCoord s x) 0 p) t +
        spatialFluxDiv (fun y j q ↦ Fhat (spaceTimeCoord t y) j.succ q) x p := by
  ext p; exact spaceTimeDiv_spaceTimeCoord (Q := fun w k ↦ Fhat w k p) fun k ↦ hFhat k p

end CoordinatesAndDivergence

/-! ### 2. Extended space-time flux, extended entropy flux, and conservation IBVP -/

section ExtendedFluxAndIBVP

/-- Extended space-time flux $\hat{\bm{F}} = \langle \bm{u}^\top, \bm{F}(\bm{u}) \rangle$. -/
def extendedFlux {d P : ℕ} (F : (Fin P → ℝ) → Fin d → Fin P → ℝ)
    (u : (Fin (d + 1) → ℝ) → Fin P → ℝ) (z : Fin (d + 1) → ℝ) : Fin (d + 1) → Fin P → ℝ :=
  Fin.cons (u z) (fun j ↦ F (u z) j)

theorem extendedFlux_def {d P : ℕ} (F : (Fin P → ℝ) → Fin d → Fin P → ℝ)
    (u : (Fin (d + 1) → ℝ) → Fin P → ℝ) (z : Fin (d + 1) → ℝ) :
    extendedFlux F u z = Fin.cons (u z) (fun j ↦ F (u z) j) := rfl

@[simp, grind =]
theorem extendedFlux_zero {d P : ℕ} (F : (Fin P → ℝ) → Fin d → Fin P → ℝ)
    (u : (Fin (d + 1) → ℝ) → Fin P → ℝ) (z : Fin (d + 1) → ℝ) : extendedFlux F u z 0 = u z := rfl

@[simp, grind =]
theorem extendedFlux_succ {d P : ℕ} (F : (Fin P → ℝ) → Fin d → Fin P → ℝ)
    (u : (Fin (d + 1) → ℝ) → Fin P → ℝ) (z : Fin (d + 1) → ℝ) (j : Fin d) :
    extendedFlux F u z j.succ = F (u z) j := rfl

/-- Extended space-time entropy flux
$\hat{\bm{q}} = \langle \eta(\bm{u}), \bm{q}(\bm{u}) \rangle$. -/
def extendedEntropyFlux {d P : ℕ} (η : (Fin P → ℝ) → ℝ) (q : (Fin P → ℝ) → Fin d → ℝ)
    (u : (Fin (d + 1) → ℝ) → Fin P → ℝ) (z : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  Fin.cons (η (u z)) (q (u z))

theorem extendedEntropyFlux_def {d P : ℕ} (η : (Fin P → ℝ) → ℝ) (q : (Fin P → ℝ) → Fin d → ℝ)
    (u : (Fin (d + 1) → ℝ) → Fin P → ℝ) (z : Fin (d + 1) → ℝ) :
    extendedEntropyFlux η q u z = Fin.cons (η (u z)) (q (u z)) := rfl

@[simp, grind =]
theorem extendedEntropyFlux_zero {d P : ℕ} (η : (Fin P → ℝ) → ℝ) (q : (Fin P → ℝ) → Fin d → ℝ)
    (u : (Fin (d + 1) → ℝ) → Fin P → ℝ) (z : Fin (d + 1) → ℝ) :
    extendedEntropyFlux η q u z 0 = η (u z) := rfl

@[simp, grind =]
theorem extendedEntropyFlux_succ {d P : ℕ} (η : (Fin P → ℝ) → ℝ) (q : (Fin P → ℝ) → Fin d → ℝ)
    (u : (Fin (d + 1) → ℝ) → Fin P → ℝ) (z : Fin (d + 1) → ℝ) (j : Fin d) :
    extendedEntropyFlux η q u z j.succ = q (u z) j := rfl

/-- Classical IBVP for $\partial_t \bm{u} + \nabla_x \cdot \bm{F}(\bm{u}) = 0$ on $\Omega$ with
initial state $\bm{u}_0$ at $t = 0$ and normal boundary flux $\sum_j F_j(\bm{u})\,\hat{n}_j = g$ on
$\Gamma_-$. -/
def IsClassicalConservationIBVP {d P : ℕ} (Ω Γminus : Set (Fin (d + 1) → ℝ))
    (nHat : (Fin (d + 1) → ℝ) → Fin d → ℝ) (F : (Fin P → ℝ) → Fin d → Fin P → ℝ)
    (u₀ : (Fin d → ℝ) → Fin P → ℝ) (g : (Fin (d + 1) → ℝ) → Fin P → ℝ)
    (u : (Fin (d + 1) → ℝ) → Fin P → ℝ) : Prop :=
  (∀ z ∈ Ω, DifferentiableAt ℝ u z ∧
    ∀ p : Fin P,
      deriv (fun s ↦ u (spaceTimeCoord s (spaceOfCoord z)) p) (timeOfCoord z) +
        spatialFluxDiv (fun y j r ↦ F (u (spaceTimeCoord (timeOfCoord z) y)) j r)
          (spaceOfCoord z) p = 0) ∧
  (∀ x : Fin d → ℝ, spaceTimeCoord 0 x ∈ Ω → u (spaceTimeCoord 0 x) = u₀ x) ∧
  (∀ z ∈ Γminus, ∀ p : Fin P, ∑ j : Fin d, F (u z) j p * nHat z j = g z p)

theorem isClassicalConservationIBVP_def {d P : ℕ} (Ω Γminus : Set (Fin (d + 1) → ℝ))
    (nHat : (Fin (d + 1) → ℝ) → Fin d → ℝ) (F : (Fin P → ℝ) → Fin d → Fin P → ℝ)
    (u₀ : (Fin d → ℝ) → Fin P → ℝ) (g : (Fin (d + 1) → ℝ) → Fin P → ℝ)
    (u : (Fin (d + 1) → ℝ) → Fin P → ℝ) :
    IsClassicalConservationIBVP Ω Γminus nHat F u₀ g u ↔
      (∀ z ∈ Ω, DifferentiableAt ℝ u z ∧
        ∀ p : Fin P,
          deriv (fun s ↦ u (spaceTimeCoord s (spaceOfCoord z)) p) (timeOfCoord z) +
            spatialFluxDiv (fun y j r ↦ F (u (spaceTimeCoord (timeOfCoord z) y)) j r)
              (spaceOfCoord z) p = 0) ∧
      (∀ x : Fin d → ℝ, spaceTimeCoord 0 x ∈ Ω → u (spaceTimeCoord 0 x) = u₀ x) ∧
      (∀ z ∈ Γminus, ∀ p : Fin P, ∑ j : Fin d, F (u z) j p * nHat z j = g z p) := Iff.rfl

/-- Componentwise differentiability of `extendedFlux F u` at `z`. -/
theorem differentiableAt_extendedFlux {d P : ℕ} {F : (Fin P → ℝ) → Fin d → Fin P → ℝ}
    {u : (Fin (d + 1) → ℝ) → Fin P → ℝ} {z : Fin (d + 1) → ℝ}
    (hu : DifferentiableAt ℝ u z) (hF : DifferentiableAt ℝ F (u z))
    (k : Fin (d + 1)) (p : Fin P) :
    DifferentiableAt ℝ (fun w ↦ extendedFlux F u w k p) z := by
  refine Fin.cases (by simpa [extendedFlux] using (differentiableAt_pi.mp hu) p) (fun j ↦ ?_) k
  have hFj : DifferentiableAt ℝ (fun v ↦ F v j p) (u z) :=
    (differentiableAt_pi.mp ((differentiableAt_pi.mp hF) j)) p
  exact (hFj.hasFDerivAt.comp z hu.hasFDerivAt).differentiableAt

/-- Exact identity equating `spaceTimeFluxDiv (extendedFlux F u)` at `(t, x)` to
$\partial_t \bm{u}(t, x) + \nabla_x \cdot (\bm{F} \circ \bm{u})(t, x)$. -/
theorem spaceTimeFluxDiv_extendedFlux_eq {d P : ℕ} {F : (Fin P → ℝ) → Fin d → Fin P → ℝ}
    {u : (Fin (d + 1) → ℝ) → Fin P → ℝ} {t : ℝ} {x : Fin d → ℝ}
    (hu : DifferentiableAt ℝ u (spaceTimeCoord t x))
    (hF : DifferentiableAt ℝ F (u (spaceTimeCoord t x))) :
    spaceTimeFluxDiv (extendedFlux F u) (spaceTimeCoord t x) =
      fun p ↦ deriv (fun s ↦ u (spaceTimeCoord s x) p) t +
        spatialFluxDiv (fun y j r ↦ F (u (spaceTimeCoord t y)) j r) x p := by
  rw [spaceTimeFluxDiv_spaceTimeCoord (fun k p ↦ differentiableAt_extendedFlux hu hF k p)]; rfl

/-- Equivalence between $\mathrm{div}(\hat{\bm{F}}) = 0$ and
$\partial_t \bm{u} + \nabla_x \cdot \bm{F}(\bm{u}) = 0$. -/
theorem spaceTimeFluxDiv_extendedFlux_eq_zero_iff {d P : ℕ} {F : (Fin P → ℝ) → Fin d → Fin P → ℝ}
    {u : (Fin (d + 1) → ℝ) → Fin P → ℝ} {t : ℝ} {x : Fin d → ℝ}
    (hu : DifferentiableAt ℝ u (spaceTimeCoord t x))
    (hF : DifferentiableAt ℝ F (u (spaceTimeCoord t x))) :
    spaceTimeFluxDiv (extendedFlux F u) (spaceTimeCoord t x) = 0 ↔
      ∀ p : Fin P, deriv (fun s ↦ u (spaceTimeCoord s x) p) t +
        spatialFluxDiv (fun y j r ↦ F (u (spaceTimeCoord t y)) j r) x p = 0 := by
  rw [spaceTimeFluxDiv_extendedFlux_eq hu hF, funext_iff]; rfl

/-- Equivalence between `IsClassicalConservationIBVP` and $\mathrm{div}(\hat{\bm{F}}) = 0$ on
$\Omega$ together with initial and inflow boundary conditions. -/
theorem isClassicalConservationIBVP_iff_spaceTimeFluxDiv {d P : ℕ}
    {Ω Γminus : Set (Fin (d + 1) → ℝ)} {nHat : (Fin (d + 1) → ℝ) → Fin d → ℝ}
    {F : (Fin P → ℝ) → Fin d → Fin P → ℝ} {u₀ : (Fin d → ℝ) → Fin P → ℝ}
    {g : (Fin (d + 1) → ℝ) → Fin P → ℝ} {u : (Fin (d + 1) → ℝ) → Fin P → ℝ}
    (hF : ∀ z ∈ Ω, DifferentiableAt ℝ F (u z)) :
    IsClassicalConservationIBVP Ω Γminus nHat F u₀ g u ↔
      (∀ z ∈ Ω, DifferentiableAt ℝ u z ∧ spaceTimeFluxDiv (extendedFlux F u) z = 0) ∧
      (∀ x : Fin d → ℝ, spaceTimeCoord 0 x ∈ Ω → u (spaceTimeCoord 0 x) = u₀ x) ∧
      (∀ z ∈ Γminus, ∀ p : Fin P, ∑ j : Fin d, F (u z) j p * nHat z j = g z p) := by
  refine and_congr (forall₂_congr fun z hz ↦ and_congr_right fun hu ↦ ?_) Iff.rfl
  have hc : spaceTimeCoord (timeOfCoord z) (spaceOfCoord z) = z :=
    spaceTimeCoord_timeOfCoord_spaceOfCoord z
  have hu' : DifferentiableAt ℝ u (spaceTimeCoord (timeOfCoord z) (spaceOfCoord z)) := by
    rw [hc]; exact hu
  have hF' : DifferentiableAt ℝ F (u (spaceTimeCoord (timeOfCoord z) (spaceOfCoord z))) := by
    rw [hc]; exact hF z hz
  have heq := (spaceTimeFluxDiv_extendedFlux_eq_zero_iff hu' hF').symm
  rwa [hc] at heq

end ExtendedFluxAndIBVP

/-! ### 3. Entropy-flux pairs, smooth conservation, and viscous dissipation -/

section EntropyPairsAndViscosity

/-- An **entropy-flux pair** $(\eta, \bm{q})$ for flux $\bm{F}$ on a convex state set
$U \subseteq \mathbb{R}^P$. -/
def IsEntropyFluxPairOn {d P : ℕ} (U : Set (Fin P → ℝ))
    (F : (Fin P → ℝ) → Fin d → Fin P → ℝ) (η : (Fin P → ℝ) → ℝ)
    (q : (Fin P → ℝ) → Fin d → ℝ) : Prop :=
  Convex ℝ U ∧ ConvexOn ℝ U η ∧
  (∀ v ∈ U, DifferentiableAt ℝ η v ∧ DifferentiableAt ℝ F v ∧ DifferentiableAt ℝ q v) ∧
  (∀ v ∈ U, ∀ j : Fin d, ∀ w : Fin P → ℝ,
    fderiv ℝ η v (fderiv ℝ (fun u ↦ F u j) v w) = fderiv ℝ (fun u ↦ q u j) v w)

theorem isEntropyFluxPairOn_def {d P : ℕ} (U : Set (Fin P → ℝ))
    (F : (Fin P → ℝ) → Fin d → Fin P → ℝ) (η : (Fin P → ℝ) → ℝ)
    (q : (Fin P → ℝ) → Fin d → ℝ) :
    IsEntropyFluxPairOn U F η q ↔
      Convex ℝ U ∧ ConvexOn ℝ U η ∧
      (∀ v ∈ U, DifferentiableAt ℝ η v ∧ DifferentiableAt ℝ F v ∧ DifferentiableAt ℝ q v) ∧
      (∀ v ∈ U, ∀ j : Fin d, ∀ w : Fin P → ℝ,
        fderiv ℝ η v (fderiv ℝ (fun u ↦ F u j) v w) = fderiv ℝ (fun u ↦ q u j) v w) := Iff.rfl

/-- Coordinate Jacobian matrix form of entropy-flux compatibility on `U`. -/
theorem IsEntropyFluxPairOn.coord_jacobian_eq {d P : ℕ} {U : Set (Fin P → ℝ)}
    {F : (Fin P → ℝ) → Fin d → Fin P → ℝ} {η : (Fin P → ℝ) → ℝ}
    {q : (Fin P → ℝ) → Fin d → ℝ} (hpair : IsEntropyFluxPairOn U F η q)
    {v : Fin P → ℝ} (hv : v ∈ U) (j : Fin d) (p : Fin P) :
    ∑ r : Fin P, fderiv ℝ η v (Pi.single r 1) *
        fderiv ℝ (fun u ↦ F u j r) v (Pi.single p 1) =
      fderiv ℝ (fun u ↦ q u j) v (Pi.single p 1) := by
  have hF_diff := (differentiableAt_pi.mp (hpair.2.2.1 v hv).2.1) j
  have hdecomp : fderiv ℝ (fun u ↦ F u j) v (Pi.single p 1) =
      ∑ r : Fin P, fderiv ℝ (fun u ↦ F u j r) v (Pi.single p 1) • Pi.single r (1 : ℝ) := by
    ext r
    have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin P ↦ ℝ) r).hasFDerivAt.comp
      v hF_diff.hasFDerivAt
    have hproj_eq : (fderiv ℝ (fun u ↦ F u j) v) (Pi.single p 1) r =
        fderiv ℝ (fun u ↦ F u j r) v (Pi.single p 1) := by
      change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin P ↦ ℝ) r ∘SL
        fderiv ℝ (fun u ↦ F u j) v) (Pi.single p 1) = _
      rw [← hcomp.fderiv]; rfl
    rw [hproj_eq]; simp [Finset.sum_apply, Pi.single_apply]
  rw [← hpair.2.2.2 v hv j (Pi.single p 1), hdecomp, map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- Fundamental chain-rule identity for an entropy-flux pair:
$\mathrm{div}(\hat{\bm{q}}) = \nabla_{\bm{u}}\eta(\bm{u}) \cdot \mathrm{div}(\hat{\bm{F}})$. -/
theorem spaceTimeDiv_extendedEntropyFlux_eq {d P : ℕ} {U : Set (Fin P → ℝ)}
    {F : (Fin P → ℝ) → Fin d → Fin P → ℝ} {η : (Fin P → ℝ) → ℝ}
    {q : (Fin P → ℝ) → Fin d → ℝ} (hpair : IsEntropyFluxPairOn U F η q)
    {u : (Fin (d + 1) → ℝ) → Fin P → ℝ} {z : Fin (d + 1) → ℝ}
    (hz : u z ∈ U) (hu : DifferentiableAt ℝ u z) :
    spaceTimeDiv (extendedEntropyFlux η q u) z =
      fderiv ℝ η (u z) (spaceTimeFluxDiv (extendedFlux F u) z) := by
  obtain ⟨hη_diff, hF_diff, hq_diff⟩ := hpair.2.2.1 (u z) hz
  have hFdiv_decomp : spaceTimeFluxDiv (extendedFlux F u) z =
      fderiv ℝ u z (Pi.single 0 1) +
        ∑ j : Fin d, fderiv ℝ (fun v ↦ F v j) (u z) (fderiv ℝ u z (Pi.single j.succ 1)) := by
    ext p; rw [spaceTimeFluxDiv_apply, Fin.sum_univ_succ, Pi.add_apply, Finset.sum_apply]
    congr 1
    · have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin P ↦ ℝ) p).hasFDerivAt.comp
        z hu.hasFDerivAt
      change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin P ↦ ℝ) p ∘ u) z
        (Pi.single 0 1) = _
      rw [h0.fderiv]; rfl
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcomp := ((differentiableAt_pi.mp hF_diff) j).hasFDerivAt.comp z hu.hasFDerivAt
      have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin P ↦ ℝ) p).hasFDerivAt.comp
        z hcomp
      change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin P ↦ ℝ) p ∘
        ((fun x ↦ F x j) ∘ u)) z (Pi.single j.succ 1) = _
      rw [hp.fderiv]; rfl
  rw [spaceTimeDiv_def, Fin.sum_univ_succ, hFdiv_decomp, map_add, map_sum]
  congr 1
  · have h0 := hη_diff.hasFDerivAt.comp z hu.hasFDerivAt
    change fderiv ℝ (η ∘ u) z (Pi.single 0 1) = _
    rw [h0.fderiv]; rfl
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcomp := ((differentiableAt_pi.mp hq_diff) j).hasFDerivAt.comp z hu.hasFDerivAt
    change fderiv ℝ ((fun x ↦ q x j) ∘ u) z (Pi.single j.succ 1) = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hpair.2.2.2 (u z) hz j]

/-- Smooth entropy conservation: if `u z ∈ U` and $\mathrm{div}(\hat{\bm{F}}) = 0$ at `z`, then
$\mathrm{div}(\hat{\bm{q}}) = 0$ at `z`. -/
theorem spaceTimeDiv_extendedEntropyFlux_eq_zero_of_fluxDiv_eq_zero {d P : ℕ}
    {U : Set (Fin P → ℝ)} {F : (Fin P → ℝ) → Fin d → Fin P → ℝ} {η : (Fin P → ℝ) → ℝ}
    {q : (Fin P → ℝ) → Fin d → ℝ} (hpair : IsEntropyFluxPairOn U F η q)
    {u : (Fin (d + 1) → ℝ) → Fin P → ℝ} {z : Fin (d + 1) → ℝ}
    (hz : u z ∈ U) (hu : DifferentiableAt ℝ u z)
    (hclaw : spaceTimeFluxDiv (extendedFlux F u) z = 0) :
    spaceTimeDiv (extendedEntropyFlux η q u) z = 0 := by
  rw [spaceTimeDiv_extendedEntropyFlux_eq hpair hz hu, hclaw, map_zero]

/-- Positive-semidefiniteness of the Hessian of a $C^2$ convex function on an open set `U`. -/
theorem hessian_nonneg_of_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {η : E → ℝ} (hη_conv : ConvexOn ℝ U η)
    (hη_c2 : ContDiffOn ℝ 2 η U) {v : E} (hv : v ∈ U) (w : E) :
    0 ≤ fderiv ℝ (fderiv ℝ η) v w w := by
  let D : Set ℝ := (fun s : ℝ ↦ v + s • w) ⁻¹' U
  have hcont : Continuous fun s : ℝ ↦ v + s • w :=
    continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.isOpen_iff.mp (hU.preimage hcont) 0 (by simpa [D])
  have hIoo_sub : Set.Ioo (-δ) δ ⊆ D := fun s hs ↦
    hδ (Metric.mem_ball.mpr (by rw [Real.dist_eq, sub_zero]; exact abs_lt.mpr hs))
  let g : ℝ → ℝ := fun s ↦ η (v + s • w)
  have hg_conv : ConvexOn ℝ (Set.Ioo (-δ) δ) g :=
    ⟨convex_Ioo (-δ) δ, fun s hs t ht a b ha hb hab ↦ by
      have hlin : v + (a * s + b * t) • w = a • (v + s • w) + b • (v + t • w) := by
        rw [show a = 1 - b by linarith]; module
      simpa [g, smul_eq_mul, hlin] using hη_conv.2 (hIoo_sub hs) (hIoo_sub ht) ha hb hab⟩
  have hg_deriv : ∀ s ∈ Set.Ioo (-δ) δ, HasDerivAt g (fderiv ℝ η (v + s • w) w) s := fun s hs ↦
    ((hη_c2.contDiffAt (hU.mem_nhds (hIoo_sub hs))).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt s
      (by simpa using ((hasDerivAt_id s).smul_const w).const_add v)
  have hmono := hg_conv.monotoneOn_deriv fun s hs ↦ (hg_deriv s hs).differentiableAt
  have hev : deriv g =ᶠ[𝓝 (0 : ℝ)] fun s ↦ fderiv ℝ η (v + s • w) w := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδpos, hδpos⟩] with s hs
    exact (hg_deriv s hs).deriv
  have hf' := (hη_c2.contDiffAt (hU.mem_nhds hv)).fderiv_right (m := (1 : ℕ∞)) (by norm_num)
  have hfd_at : HasDerivAt (fun s : ℝ ↦ fderiv ℝ η (v + s • w) w)
      (fderiv ℝ (fderiv ℝ η) v w w) (0 : ℝ) := by
    have h1 : HasDerivAt (fun s : ℝ ↦ v + s • w) w (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    have hcomp_fderiv : HasFDerivAt (fun x : E ↦ fderiv ℝ η x w)
        ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ η) v)) v :=
      (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp v
        (hf'.differentiableAt one_ne_zero).hasFDerivAt
    have hcomp_at : HasFDerivAt (fun x : E ↦ fderiv ℝ η x w)
        ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ η) v))
        (v + (0 : ℝ) • w) := by simpa using hcomp_fderiv
    simpa [Function.comp_def] using hcomp_at.comp_hasDerivAt (0 : ℝ) h1
  have htend : Tendsto (fun s : ℝ ↦ s⁻¹ * (deriv g s - deriv g 0)) (𝓝[>] (0 : ℝ))
      (𝓝 (fderiv ℝ (fderiv ℝ η) v w w)) := by
    have ht := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi (0 : ℝ)) self_notMem_Ioi).mp
      (hfd_at.congr_of_eventuallyEq hev).hasDerivWithinAt
    convert ht using 2 with s
    rw [slope_def_field, div_eq_inv_mul, sub_zero]
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT hδpos] with s hs
  exact mul_nonneg (inv_nonneg.mpr hs.1.le) (sub_nonneg.mpr (hmono
    ⟨neg_lt_zero.mpr hδpos, hδpos⟩ ⟨(neg_lt_zero.mpr hδpos).trans hs.1, hs.2⟩ hs.1.le))

/-- Spatial scalar Laplacian $\Delta_x g(x) = \sum_{j=1}^d \partial_{x_j}^2 g(x)$. -/
noncomputable def spatialLaplacian {d : ℕ} (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ g y (Pi.single j 1)) x (Pi.single j 1)

theorem spatialLaplacian_def {d : ℕ} (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    spatialLaplacian g x =
      ∑ j : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ g y (Pi.single j 1)) x (Pi.single j 1) := rfl

/-- Componentwise spatial Laplacian $\Delta_x \bm{u}(x)$. -/
noncomputable def spatialStateLaplacian {d P : ℕ} (u : (Fin d → ℝ) → Fin P → ℝ)
    (x : Fin d → ℝ) : Fin P → ℝ := fun p ↦ spatialLaplacian (fun y ↦ u y p) x

@[simp, grind =]
theorem spatialStateLaplacian_apply {d P : ℕ} (u : (Fin d → ℝ) → Fin P → ℝ)
    (x : Fin d → ℝ) (p : Fin P) :
    spatialStateLaplacian u x p = spatialLaplacian (fun y ↦ u y p) x := rfl

/-- Spatial Laplacian on the fixed-time slice of a space-time scalar function. -/
noncomputable def spaceTimeSpatialLaplacian {d : ℕ} (g : (Fin (d + 1) → ℝ) → ℝ)
    (z : Fin (d + 1) → ℝ) : ℝ :=
  spatialLaplacian (fun y ↦ g (spaceTimeCoord (timeOfCoord z) y)) (spaceOfCoord z)

theorem spaceTimeSpatialLaplacian_def {d : ℕ} (g : (Fin (d + 1) → ℝ) → ℝ)
    (z : Fin (d + 1) → ℝ) :
    spaceTimeSpatialLaplacian g z =
      spatialLaplacian (fun y ↦ g (spaceTimeCoord (timeOfCoord z) y)) (spaceOfCoord z) := rfl

/-- Componentwise spatial Laplacian on the fixed-time slice of a space-time state field `u`. -/
noncomputable def spaceTimeStateLaplacian {d P : ℕ} (u : (Fin (d + 1) → ℝ) → Fin P → ℝ)
    (z : Fin (d + 1) → ℝ) : Fin P → ℝ := fun p ↦ spaceTimeSpatialLaplacian (fun w ↦ u w p) z

@[simp, grind =]
theorem spaceTimeStateLaplacian_apply {d P : ℕ} (u : (Fin (d + 1) → ℝ) → Fin P → ℝ)
    (z : Fin (d + 1) → ℝ) (p : Fin P) :
    spaceTimeStateLaplacian u z p = spaceTimeSpatialLaplacian (fun w ↦ u w p) z := rfl

/-- Parabolic viscous conservation law $\partial_t \bm{u}_\varepsilon + \nabla_x \cdot
\bm{F}(\bm{u}_\varepsilon) = \varepsilon \Delta_x \bm{u}_\varepsilon$ on `Ω`. -/
def IsViscousConservationLaw {d P : ℕ} (Ω : Set (Fin (d + 1) → ℝ))
    (F : (Fin P → ℝ) → Fin d → Fin P → ℝ) (ε : ℝ)
    (u : (Fin (d + 1) → ℝ) → Fin P → ℝ) : Prop :=
  ∀ z ∈ Ω, ContDiffAt ℝ 2 u z ∧
    spaceTimeFluxDiv (extendedFlux F u) z = ε • spaceTimeStateLaplacian u z

theorem isViscousConservationLaw_def {d P : ℕ} (Ω : Set (Fin (d + 1) → ℝ))
    (F : (Fin P → ℝ) → Fin d → Fin P → ℝ) (ε : ℝ) (u : (Fin (d + 1) → ℝ) → Fin P → ℝ) :
    IsViscousConservationLaw Ω F ε u ↔
      ∀ z ∈ Ω, ContDiffAt ℝ 2 u z ∧
        spaceTimeFluxDiv (extendedFlux F u) z = ε • spaceTimeStateLaplacian u z := Iff.rfl

/-- Second-order chain rule for the spatial Laplacian of `y ↦ η (v y)`. -/
theorem spatialLaplacian_comp {d P : ℕ} {U : Set (Fin P → ℝ)} (hU : IsOpen U)
    {η : (Fin P → ℝ) → ℝ} (hη : ContDiffOn ℝ 2 η U) {v : (Fin d → ℝ) → Fin P → ℝ}
    {x : Fin d → ℝ} (hvx : v x ∈ U) (hv : ContDiffAt ℝ 2 v x) :
    spatialLaplacian (fun y ↦ η (v y)) x =
      fderiv ℝ η (v x) (spatialStateLaplacian v x) +
        ∑ j : Fin d, fderiv ℝ (fderiv ℝ η) (v x)
          (fderiv ℝ v x (Pi.single j 1)) (fderiv ℝ v x (Pi.single j 1)) := by
  have hη_at := hη.contDiffAt (hU.mem_nhds hvx)
  have hv_nhds : ∀ᶠ y in 𝓝 x, v y ∈ U ∧ ContDiffAt ℝ 2 v y :=
    (hv.continuousAt.eventually_mem (hU.mem_nhds hvx)).and (hv.eventually (by norm_num))
  have hterm : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ η (v y')) y (Pi.single j 1)) x (Pi.single j 1) =
      fderiv ℝ η (v x) (fun p ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ v y' p) y (Pi.single j 1))
        x (Pi.single j 1)) +
      fderiv ℝ (fderiv ℝ η) (v x) (fderiv ℝ v x (Pi.single j 1))
        (fderiv ℝ v x (Pi.single j 1)) := by
    intro j; let e_j : Fin d → ℝ := Pi.single j 1
    have hev : (fun y ↦ fderiv ℝ (fun y' ↦ η (v y')) y e_j) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ η (v y) (fderiv ℝ v y e_j) := by
      filter_upwards [hv_nhds] with y ⟨hyU, hyv⟩
      have hcomp := ((hη.contDiffAt (hU.mem_nhds hyU)).differentiableAt
        (by norm_num)).hasFDerivAt.comp y (hyv.differentiableAt (by norm_num)).hasFDerivAt
      change fderiv ℝ (η ∘ v) y e_j = _; rw [hcomp.fderiv]; rfl
    have hDη := ((hη_at.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt.comp x (hv.differentiableAt (by norm_num)).hasFDerivAt
    have hDv := (ContinuousLinearMap.apply ℝ (Fin P → ℝ) e_j).hasFDerivAt.comp x
      ((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hprod := (hDη.clm_apply hDv).congr_of_eventuallyEq hev
    change fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ η (v y')) y e_j) x e_j = _
    rw [hprod.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.flip_apply, Function.comp_apply]
    have hcomp_eq : fderiv ℝ (fderiv ℝ v) x e_j e_j =
        fun p ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ v y' p) y e_j) x e_j := by
      ext p
      have hev_p : (fun y ↦ fderiv ℝ (fun y' ↦ v y' p) y e_j) =ᶠ[𝓝 x]
          fun y ↦ fderiv ℝ v y e_j p := by
        filter_upwards [hv_nhds] with y ⟨_, hyv⟩
        have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin P ↦ ℝ) p).hasFDerivAt.comp
          y (hyv.differentiableAt (by norm_num)).hasFDerivAt
        change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin P ↦ ℝ) p ∘ v) y e_j =
          _
        rw [hp.fderiv]; rfl
      have hp_at := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin P ↦ ℝ) p).hasFDerivAt.comp
        x hDv
      rw [(hp_at.congr_of_eventuallyEq hev_p).fderiv]; rfl
    rw [hcomp_eq, add_comm]
  rw [spatialLaplacian_def]; simp_rw [hterm]; rw [Finset.sum_add_distrib]
  congr 1; rw [← map_sum]; congr 1; ext p
  simp [spatialStateLaplacian_apply, spatialLaplacian_def, Finset.sum_apply]

/-- Exact viscous entropy identity for a $C^2$ solution $\bm{u}_\varepsilon$ of the parabolic
viscous conservation law with entropy-flux pair $(\eta, \bm{q})$. -/
theorem viscous_entropy_dissipation_eq {d P : ℕ} {Ω : Set (Fin (d + 1) → ℝ)}
    {U : Set (Fin P → ℝ)} (hU : IsOpen U) {F : (Fin P → ℝ) → Fin d → Fin P → ℝ}
    {η : (Fin P → ℝ) → ℝ} {q : (Fin P → ℝ) → Fin d → ℝ}
    (hpair : IsEntropyFluxPairOn U F η q) (hη : ContDiffOn ℝ 2 η U)
    {ε : ℝ} {u : (Fin (d + 1) → ℝ) → Fin P → ℝ}
    (hvisc : IsViscousConservationLaw Ω F ε u) {z : Fin (d + 1) → ℝ} (hz : z ∈ Ω) (hzU : u z ∈ U) :
    spaceTimeDiv (extendedEntropyFlux η q u) z =
      ε * spaceTimeSpatialLaplacian (fun w ↦ η (u w)) z -
        ε * ∑ j : Fin d, fderiv ℝ (fderiv ℝ η) (u z)
          (fderiv ℝ (fun y ↦ u (spaceTimeCoord (timeOfCoord z) y)) (spaceOfCoord z) (Pi.single j 1))
          (fderiv ℝ (fun y ↦ u (spaceTimeCoord (timeOfCoord z) y)) (spaceOfCoord z)
            (Pi.single j 1)) := by
  obtain ⟨hu_c2, hpde⟩ := hvisc z hz
  have hdiv := spaceTimeDiv_extendedEntropyFlux_eq hpair hzU (hu_c2.differentiableAt (by norm_num))
  rw [hpde, map_smul, smul_eq_mul] at hdiv
  have haff : ContDiff ℝ 2 (fun y : Fin d → ℝ ↦ spaceTimeCoord (timeOfCoord z) y) := by
    rw [show (fun y : Fin d → ℝ ↦ spaceTimeCoord (timeOfCoord z) y) =
      fun y ↦ spaceTimeCoord (timeOfCoord z) 0 + spaceTimeSpaceEmbedding d y from
      funext fun y ↦ by ext k; refine Fin.cases ?_ ?_ k <;> simp]
    exact contDiff_const.add (spaceTimeSpaceEmbedding d).contDiff
  have hu_at : ContDiffAt ℝ 2 u (spaceTimeCoord (timeOfCoord z) (spaceOfCoord z)) := by
    rw [spaceTimeCoord_timeOfCoord_spaceOfCoord]; exact hu_c2
  have hv_c2 : ContDiffAt ℝ 2 (fun y ↦ u (spaceTimeCoord (timeOfCoord z) y)) (spaceOfCoord z) :=
    hu_at.comp (spaceOfCoord z) haff.contDiffAt
  have hv_mem : (fun y ↦ u (spaceTimeCoord (timeOfCoord z) y)) (spaceOfCoord z) ∈ U := by
    dsimp only; rw [spaceTimeCoord_timeOfCoord_spaceOfCoord]; exact hzU
  have hlap := spatialLaplacian_comp hU hη
    (v := fun y ↦ u (spaceTimeCoord (timeOfCoord z) y)) hv_mem hv_c2
  rw [spaceTimeCoord_timeOfCoord_spaceOfCoord] at hlap
  change spaceTimeDiv (extendedEntropyFlux η q u) z =
    ε * fderiv ℝ η (u z) (spatialStateLaplacian (fun y ↦ u (spaceTimeCoord (timeOfCoord z) y))
      (spaceOfCoord z)) at hdiv
  change _ = ε * spatialLaplacian (fun y ↦ η (u (spaceTimeCoord (timeOfCoord z) y)))
    (spaceOfCoord z) - _
  rw [hdiv, hlap]; ring

/-- Convex-entropy viscous dissipation inequality for $\varepsilon \ge 0$:
$\mathrm{div}(\hat{\bm{q}}) \le \varepsilon \Delta_x(\eta \circ \bm{u}_\varepsilon)$. -/
theorem viscous_entropy_dissipation_le {d P : ℕ} {Ω : Set (Fin (d + 1) → ℝ)}
    {U : Set (Fin P → ℝ)} (hU : IsOpen U) {F : (Fin P → ℝ) → Fin d → Fin P → ℝ}
    {η : (Fin P → ℝ) → ℝ} {q : (Fin P → ℝ) → Fin d → ℝ}
    (hpair : IsEntropyFluxPairOn U F η q) (hη : ContDiffOn ℝ 2 η U)
    {ε : ℝ} (hε : 0 ≤ ε) {u : (Fin (d + 1) → ℝ) → Fin P → ℝ}
    (hvisc : IsViscousConservationLaw Ω F ε u) {z : Fin (d + 1) → ℝ} (hz : z ∈ Ω) (hzU : u z ∈ U) :
    spaceTimeDiv (extendedEntropyFlux η q u) z ≤
      ε * spaceTimeSpatialLaplacian (fun w ↦ η (u w)) z := by
  rw [viscous_entropy_dissipation_eq hU hpair hη hvisc hz hzU]
  have hhess : 0 ≤ ∑ j : Fin d, fderiv ℝ (fderiv ℝ η) (u z)
      (fderiv ℝ (fun y ↦ u (spaceTimeCoord (timeOfCoord z) y)) (spaceOfCoord z) (Pi.single j 1))
      (fderiv ℝ (fun y ↦ u (spaceTimeCoord (timeOfCoord z) y)) (spaceOfCoord z)
        (Pi.single j 1)) :=
    Finset.sum_nonneg fun j _ ↦ hessian_nonneg_of_convexOn hU hpair.2.1 hη hzU _
  nlinarith

private lemma contDiff_fderiv_one {d : ℕ} {g : (Fin (d + 1) → ℝ) → ℝ} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 (fderiv ℝ g) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ hg.contDiffAt.fderiv_right (m := 1) (by norm_num)

private lemma continuous_second_fderiv_dir {d : ℕ} {g : (Fin (d + 1) → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 g) (e : Fin (d + 1) → ℝ) :
    Continuous (fun w ↦ fderiv ℝ (fun v ↦ fderiv ℝ g v e) w e) :=
  (((ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
    (contDiff_fderiv_one hg)).continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma hasCompactSupport_second_fderiv_dir {d : ℕ} {g : (Fin (d + 1) → ℝ) → ℝ}
    (hg_supp : HasCompactSupport g) (e : Fin (d + 1) → ℝ) :
    HasCompactSupport (fun w ↦ fderiv ℝ (fun v ↦ fderiv ℝ g v e) w e) :=
  HasCompactSupport.of_support_subset_isCompact hg_supp fun z hz ↦ by
    by_contra hnot
    have hnhds : ∀ᶠ w in 𝓝 z, fderiv ℝ g w e = 0 := by
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with w hw
      simp [fderiv_of_notMem_tsupport ℝ hw]
    exact hz (by simp [((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hnhds).fderiv])

private lemma spaceTimeSpatialLaplacian_eq_sum_fderiv {d : ℕ}
    {g : (Fin (d + 1) → ℝ) → ℝ} {z : Fin (d + 1) → ℝ} (hg : ContDiffAt ℝ 2 g z) :
    spaceTimeSpatialLaplacian g z =
      ∑ j : Fin d, fderiv ℝ (fun w ↦ fderiv ℝ g w (Pi.single j.succ 1)) z (Pi.single j.succ 1) := by
  rw [spaceTimeSpatialLaplacian_def, spatialLaplacian_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have haff : ContDiff ℝ 2 (fun y : Fin d → ℝ ↦ spaceTimeCoord (timeOfCoord z) y) := by
    rw [show (fun y : Fin d → ℝ ↦ spaceTimeCoord (timeOfCoord z) y) =
      fun y ↦ spaceTimeCoord (timeOfCoord z) 0 + spaceTimeSpaceEmbedding d y from
      funext fun y ↦ by ext k; refine Fin.cases ?_ ?_ k <;> simp]
    exact contDiff_const.add (spaceTimeSpaceEmbedding d).contDiff
  have hg' : ContDiffAt ℝ 2 g (spaceTimeCoord (timeOfCoord z) (spaceOfCoord z)) := by
    rw [spaceTimeCoord_timeOfCoord_spaceOfCoord]; exact hg
  have hev : (fun y ↦ fderiv ℝ (fun y' ↦ g (spaceTimeCoord (timeOfCoord z) y')) y (Pi.single j 1))
      =ᶠ[𝓝 (spaceOfCoord z)]
      fun y ↦ fderiv ℝ g (spaceTimeCoord (timeOfCoord z) y) (Pi.single j.succ 1) := by
    filter_upwards [(haff.continuous.continuousAt (x := spaceOfCoord z)).eventually_mem
      (hg'.eventually (by norm_num))] with y hy
    have hcomp := (hy.differentiableAt (by norm_num)).hasFDerivAt.comp y
      (hasFDerivAt_spaceTimeCoord_space (timeOfCoord z) y)
    change fderiv ℝ (g ∘ spaceTimeCoord (timeOfCoord z)) y (Pi.single j 1) = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, spaceTimeSpaceEmbedding_single]
  have h1 : ContDiffAt ℝ 1 (fun w ↦ fderiv ℝ g w (Pi.single j.succ 1))
      (spaceTimeCoord (timeOfCoord z) (spaceOfCoord z)) := by
    change ContDiffAt ℝ 1 ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j.succ 1)) ∘ fderiv ℝ g) _
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j.succ 1)).contDiff.contDiffAt.comp _
      (hg'.fderiv_right (m := 1) (by norm_num))
  have hL := (h1.differentiableAt one_ne_zero).hasFDerivAt.comp (spaceOfCoord z)
    (hasFDerivAt_spaceTimeCoord_space (timeOfCoord z) (spaceOfCoord z))
  change fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ g (spaceTimeCoord (timeOfCoord z) y')) y
    (Pi.single j 1)) (spaceOfCoord z) (Pi.single j 1) = _
  rw [(hL.congr_of_eventuallyEq hev).fderiv, ContinuousLinearMap.comp_apply,
    spaceTimeSpaceEmbedding_single, spaceTimeCoord_timeOfCoord_spaceOfCoord]

private lemma integral_mul_spaceTimeDiv_eq_neg {d : ℕ}
    {Q : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ} {φ : (Fin (d + 1) → ℝ) → ℝ}
    (hQ : ContDiff ℝ 1 Q) (hφ : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    ∫ z : Fin (d + 1) → ℝ, φ z * spaceTimeDiv Q z =
      - ∫ z : Fin (d + 1) → ℝ, ∑ k : Fin (d + 1), Q z k * fderiv ℝ φ z (Pi.single k 1) := by
  let W : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ := fun z k ↦ φ z * Q z k
  have hW : ContDiff ℝ 1 W := contDiff_pi.mpr fun k ↦ hφ.mul ((contDiff_pi.mp hQ) k)
  have hdiv0 := (MeasureTheory.integral_divergence_eq_zero (f := W) hW
    (HasCompactSupport.of_support_subset_isCompact hφ_supp fun z hz ↦ by
      by_contra hnot; exact hz (funext fun k ↦ by
        simp [W, image_eq_zero_of_notMem_tsupport hnot]))).2
  have hpt : ∀ z : Fin (d + 1) → ℝ,
      (∑ k : Fin (d + 1), fderiv ℝ W z (Pi.single k 1) k) =
        (∑ k : Fin (d + 1), Q z k * fderiv ℝ φ z (Pi.single k 1)) +
          φ z * spaceTimeDiv Q z := fun z ↦ by
    rw [spaceTimeDiv_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hWk := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ)
      k).hasFDerivAt.comp z (hW.differentiable one_ne_zero z).hasFDerivAt
    have hprod := (hφ.differentiable one_ne_zero z).hasFDerivAt.mul
      (((contDiff_pi.mp hQ) k).differentiable one_ne_zero z).hasFDerivAt
    have hWeq : ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) k ∘ W =
        φ * fun w ↦ Q w k := rfl
    rw [hWeq] at hWk
    have hval := congrArg (fun L : (Fin (d + 1) → ℝ) →L[ℝ] ℝ ↦ L (Pi.single k 1))
      (hWk.unique hprod)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      add_apply, smul_apply, smul_eq_mul] at hval
    rw [hval]; ring
  have h1 : Integrable (fun z : Fin (d + 1) → ℝ ↦
      ∑ k : Fin (d + 1), Q z k * fderiv ℝ φ z (Pi.single k 1)) :=
    integrable_finsetSum _ fun k _ ↦ (((contDiff_pi.mp hQ) k).continuous.mul
      ((hφ.continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hφ_supp fun z hz ↦ by
        by_contra hnot; exact hz (by simp [fderiv_of_notMem_tsupport ℝ hnot]))
  have h2 : Integrable (fun z : Fin (d + 1) → ℝ ↦ φ z * spaceTimeDiv Q z) :=
    (hφ.continuous.mul (continuous_finsetSum _ fun k _ ↦
      (((contDiff_pi.mp hQ) k).continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport hφ_supp.mul_right
  simp_rw [hpt] at hdiv0; rw [integral_add h1 h2] at hdiv0; linarith

private lemma integral_mul_spaceTimeSpatialLaplacian_eq {d : ℕ}
    {g φ : (Fin (d + 1) → ℝ) → ℝ} (hg : ContDiff ℝ 2 g) (hφ : ContDiff ℝ 2 φ)
    (hφ_supp : HasCompactSupport φ) :
    ∫ z : Fin (d + 1) → ℝ, φ z * spaceTimeSpatialLaplacian g z =
      ∫ z : Fin (d + 1) → ℝ, g z * spaceTimeSpatialLaplacian φ z := by
  let tg : Fin d → (Fin (d + 1) → ℝ) → ℝ := fun j z ↦
    φ z * fderiv ℝ (fun w ↦ fderiv ℝ g w (Pi.single j.succ 1)) z (Pi.single j.succ 1)
  let tφ : Fin d → (Fin (d + 1) → ℝ) → ℝ := fun j z ↦
    g z * fderiv ℝ (fun w ↦ fderiv ℝ φ w (Pi.single j.succ 1)) z (Pi.single j.succ 1)
  have hdiff_one : ∀ j : Fin d, ∫ z : Fin (d + 1) → ℝ, (tg j z - tφ j z) = 0 := fun j ↦ by
    let e_j : Fin (d + 1) → ℝ := Pi.single j.succ 1
    let dg : (Fin (d + 1) → ℝ) → ℝ := fun w ↦ fderiv ℝ g w e_j
    let dφ : (Fin (d + 1) → ℝ) → ℝ := fun w ↦ fderiv ℝ φ w e_j
    have hdg_c1 := (ContinuousLinearMap.apply ℝ ℝ e_j).contDiff.comp (contDiff_fderiv_one hg)
    have hdφ_c1 := (ContinuousLinearMap.apply ℝ ℝ e_j).contDiff.comp (contDiff_fderiv_one hφ)
    let W : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ :=
      fun z k ↦ if k = j.succ then φ z * dg z - g z * dφ z else 0
    have hW : ContDiff ℝ 1 W := contDiff_pi.mpr fun k ↦ by
      by_cases hk : k = j.succ
      · subst hk; simpa [W] using ((hφ.of_le (by norm_num)).mul hdg_c1).sub
          ((hg.of_le (by norm_num)).mul hdφ_c1)
      · simpa [W, hk] using (contDiff_const : ContDiff ℝ 1 fun _ : Fin (d + 1) → ℝ ↦ (0 : ℝ))
    have hW_supp : HasCompactSupport W :=
      HasCompactSupport.of_support_subset_isCompact hφ_supp fun z hz ↦ by
        by_contra hnot; exact hz (funext fun k ↦ by by_cases hk : k = j.succ <;> simp [W, hk,
          image_eq_zero_of_notMem_tsupport hnot, dφ, fderiv_of_notMem_tsupport ℝ hnot])
    have hpt : ∀ z : Fin (d + 1) → ℝ, (∑ k : Fin (d + 1), fderiv ℝ W z (Pi.single k 1) k) =
        φ z * fderiv ℝ dg z e_j - g z * fderiv ℝ dφ z e_j := fun z ↦ by
      rw [Finset.sum_eq_single j.succ]
      · have hWk := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ)
          j.succ).hasFDerivAt.comp z (hW.differentiable one_ne_zero z).hasFDerivAt
        have hWeq : ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) j.succ ∘
            W = φ * dg - g * dφ := funext fun w ↦ by simp [W]
        rw [hWeq] at hWk
        have h1 := (((hφ.of_le (by norm_num)).differentiable one_ne_zero z).hasFDerivAt.mul
          (hdg_c1.differentiable one_ne_zero z).hasFDerivAt).sub
          (((hg.of_le (by norm_num)).differentiable one_ne_zero z).hasFDerivAt.mul
          (hdφ_c1.differentiable one_ne_zero z).hasFDerivAt)
        have hval := congrArg (fun L : (Fin (d + 1) → ℝ) →L[ℝ] ℝ ↦ L e_j) (hWk.unique h1)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          sub_apply, add_apply, smul_apply, smul_eq_mul, Function.comp_apply,
          ContinuousLinearMap.apply_apply] at hval
        rw [hval]; change (φ z * fderiv ℝ dg z e_j + dg z * dφ z) -
          (g z * fderiv ℝ dφ z e_j + dφ z * dg z) = _; ring
      · intro k _ hk
        have hWk := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ)
          k).hasFDerivAt.comp z (hW.differentiable one_ne_zero z).hasFDerivAt
        have hWeq : ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) k ∘ W =
            fun _ ↦ (0 : ℝ) := funext fun w ↦ by simp [W, hk]
        rw [hWeq] at hWk
        simpa using congrArg (fun L : (Fin (d + 1) → ℝ) →L[ℝ] ℝ ↦ L (Pi.single k 1))
          (hWk.unique (hasFDerivAt_const (0 : ℝ) z))
      · intro h; exact absurd (Finset.mem_univ j.succ) h
    simpa [hpt, tg, tφ, dg, dφ, e_j] using
      (MeasureTheory.integral_divergence_eq_zero (f := W) hW hW_supp).2
  have hint1 : ∀ j : Fin d, Integrable (tg j) := fun j ↦
    (hφ.continuous.mul (continuous_second_fderiv_dir hg _)).integrable_of_hasCompactSupport
      hφ_supp.mul_right
  have hint2 : ∀ j : Fin d, Integrable (tφ j) := fun j ↦
    (hg.continuous.mul (continuous_second_fderiv_dir hφ _)).integrable_of_hasCompactSupport
      (hasCompactSupport_second_fderiv_dir hφ_supp _).mul_left
  have hgl : (fun z ↦ φ z * spaceTimeSpatialLaplacian g z) = fun z ↦ ∑ j : Fin d, tg j z :=
    funext fun z ↦ by rw [spaceTimeSpatialLaplacian_eq_sum_fderiv hg.contDiffAt, Finset.mul_sum]
  have hgr : (fun z ↦ g z * spaceTimeSpatialLaplacian φ z) = fun z ↦ ∑ j : Fin d, tφ j z :=
    funext fun z ↦ by rw [spaceTimeSpatialLaplacian_eq_sum_fderiv hφ.contDiffAt, Finset.mul_sum]
  have hint_l : Integrable (fun z ↦ φ z * spaceTimeSpatialLaplacian g z) := by
    rw [hgl]; exact integrable_finsetSum Finset.univ fun j _ ↦ hint1 j
  have hint_r : Integrable (fun z ↦ g z * spaceTimeSpatialLaplacian φ z) := by
    rw [hgr]; exact integrable_finsetSum Finset.univ fun j _ ↦ hint2 j
  have hsub_eq :
      (fun z ↦ φ z * spaceTimeSpatialLaplacian g z - g z * spaceTimeSpatialLaplacian φ z) =
        fun z ↦ ∑ j : Fin d, (tg j z - tφ j z) := funext fun z ↦ by
    rw [congrFun hgl z, congrFun hgr z, ← Finset.sum_sub_distrib]
  have hsub0 :
      ∫ z, (φ z * spaceTimeSpatialLaplacian g z - g z * spaceTimeSpatialLaplacian φ z) = 0 := by
    rw [hsub_eq, integral_finsetSum Finset.univ (f := fun j z ↦ tg j z - tφ j z)
      fun j _ ↦ (hint1 j).sub (hint2 j)]
    exact Finset.sum_eq_zero fun j _ ↦ hdiff_one j
  rw [integral_sub hint_l hint_r] at hsub0; linarith

/-- Fixed-viscosity weak entropy inequality for a globally $C^2$ viscous solution `u` valued in `U`
tested against any nonnegative $C^2_c$ function `φ`. -/
theorem viscous_weak_entropy_inequality {d P : ℕ} {U : Set (Fin P → ℝ)} (hU : IsOpen U)
    {F : (Fin P → ℝ) → Fin d → Fin P → ℝ} {η : (Fin P → ℝ) → ℝ}
    {q : (Fin P → ℝ) → Fin d → ℝ} (hpair : IsEntropyFluxPairOn U F η q)
    (hη : ContDiffOn ℝ 2 η U) (hq : ContDiffOn ℝ 1 q U)
    {ε : ℝ} (hε : 0 ≤ ε) {u : (Fin (d + 1) → ℝ) → Fin P → ℝ}
    (hu_c2 : ContDiff ℝ 2 u) (huU : ∀ z, u z ∈ U)
    (hvisc : IsViscousConservationLaw Set.univ F ε u)
    {φ : (Fin (d + 1) → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ)
    (hφ_nn : ∀ z, 0 ≤ φ z) :
    0 ≤ (∫ z : Fin (d + 1) → ℝ,
        (η (u z) * fderiv ℝ φ z (Pi.single 0 1) +
          ∑ j : Fin d, q (u z) j * fderiv ℝ φ z (Pi.single j.succ 1))) +
      ε * ∫ z : Fin (d + 1) → ℝ, η (u z) * spaceTimeSpatialLaplacian φ z := by
  have hη_c2 : ContDiff ℝ 2 (fun z ↦ η (u z)) := contDiff_iff_contDiffAt.mpr fun z ↦
    (hη.contDiffAt (hU.mem_nhds (huU z))).comp z hu_c2.contDiffAt
  have hq_c1 : ContDiff ℝ 1 (fun z ↦ q (u z)) := contDiff_iff_contDiffAt.mpr fun z ↦
    (hq.contDiffAt (hU.mem_nhds (huU z))).comp z (hu_c2.of_le (by norm_num)).contDiffAt
  have hQ_c1 : ContDiff ℝ 1 (extendedEntropyFlux η q u) := contDiff_pi.mpr fun k ↦
    Fin.cases (by simpa [extendedEntropyFlux] using hη_c2.of_le (by norm_num))
      (fun j ↦ by simpa [extendedEntropyFlux] using (contDiff_pi.mp hq_c1) j) k
  have hint1 : Integrable (fun z ↦ φ z * spaceTimeDiv (extendedEntropyFlux η q u) z) :=
    (hφ.continuous.mul (continuous_finsetSum _ fun k _ ↦
      (((contDiff_pi.mp hQ_c1) k).continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport hφ_supp.mul_right
  have hint2 : Integrable (fun z ↦ ε * (φ z * spaceTimeSpatialLaplacian (fun w ↦ η (u w)) z)) :=
    ((hφ.continuous.mul (by
      rw [show spaceTimeSpatialLaplacian (fun w ↦ η (u w)) = fun z ↦ ∑ j : Fin d,
        fderiv ℝ (fun w ↦ fderiv ℝ (fun v ↦ η (u v)) w (Pi.single j.succ 1)) z
          (Pi.single j.succ 1) from funext fun z ↦ spaceTimeSpatialLaplacian_eq_sum_fderiv
            hη_c2.contDiffAt]
      exact continuous_finsetSum _ fun j _ ↦
        continuous_second_fderiv_dir hη_c2 _)).integrable_of_hasCompactSupport
      hφ_supp.mul_right).const_mul ε
  have hint_le := integral_mono hint1 hint2 fun z ↦ by
    have h1 := mul_le_mul_of_nonneg_left
      (viscous_entropy_dissipation_le hU hpair hη hε hvisc (Set.mem_univ z) (huU z)) (hφ_nn z)
    linarith
  rw [integral_mul_spaceTimeDiv_eq_neg hQ_c1 (hφ.of_le (by norm_num)) hφ_supp,
    integral_const_mul, integral_mul_spaceTimeSpatialLaplacian_eq hη_c2 hφ hφ_supp,
    show (fun z : Fin (d + 1) → ℝ ↦ ∑ k : Fin (d + 1), extendedEntropyFlux η q u z k *
      fderiv ℝ φ z (Pi.single k 1)) = fun z ↦ η (u z) * fderiv ℝ φ z (Pi.single 0 1) +
        ∑ j : Fin d, q (u z) j * fderiv ℝ φ z (Pi.single j.succ 1) from
      funext fun z ↦ by rw [Fin.sum_univ_succ]; rfl] at hint_le
  linarith

/-- Zero-viscosity limit ($\varepsilon \to 0^+$) yields the weak entropy inequality
$\int (\eta(\bm{u})\,\partial_t \varphi + \bm{q}(\bm{u})\cdot\nabla_x \varphi)\,dz \ge 0$
for any nonnegative test function $\varphi \in C^2_c$. -/
theorem weak_entropy_inequality_of_viscous_limit {d P : ℕ} {U : Set (Fin P → ℝ)} (hU : IsOpen U)
    {F : (Fin P → ℝ) → Fin d → Fin P → ℝ} {η : (Fin P → ℝ) → ℝ}
    {q : (Fin P → ℝ) → Fin d → ℝ} (hpair : IsEntropyFluxPairOn U F η q)
    (hη : ContDiffOn ℝ 2 η U) (hq : ContDiffOn ℝ 1 q U)
    {uε : ℝ → (Fin (d + 1) → ℝ) → Fin P → ℝ} {u : (Fin (d + 1) → ℝ) → Fin P → ℝ}
    {K : Set (Fin P → ℝ)} (hK : IsCompact K) (hKU : K ⊆ U)
    {φ : (Fin (d + 1) → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ)
    (hφ_nn : ∀ z, 0 ≤ φ z)
    (hvisc : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ContDiff ℝ 2 (uε ε) ∧ (∀ z, uε ε z ∈ U) ∧ IsViscousConservationLaw Set.univ F ε (uε ε) ∧
        (∀ z ∈ tsupport φ, uε ε z ∈ K))
    (htend : ∀ᵐ z : Fin (d + 1) → ℝ, Tendsto (fun ε ↦ uε ε z) (𝓝[>] (0 : ℝ)) (𝓝 (u z))) :
    0 ≤ ∫ z : Fin (d + 1) → ℝ,
      (η (u z) * fderiv ℝ φ z (Pi.single 0 1) +
        ∑ j : Fin d, q (u z) j * fderiv ℝ φ z (Pi.single j.succ 1)) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · obtain ⟨_, ⟨_, _, _, hmem⟩, _⟩ := (hvisc.and eventually_mem_nhdsWithin).exists
    have hφ0 : φ = 0 := funext fun z ↦ by by_contra hnz; exact hmem z (subset_tsupport φ hnz)
    simp [hφ0]
  have hη_cont : ContinuousOn η U := hη.continuousOn
  have hq_cont : ContinuousOn q U := hq.continuousOn
  obtain ⟨vη, _, hvη⟩ :=
    hK.exists_isMaxOn hKne (continuous_abs.comp_continuousOn (hη_cont.mono hKU))
  let Mη : ℝ := |η vη|
  have hMη : ∀ v ∈ K, |η v| ≤ Mη := fun v hv ↦ hvη hv
  have hMq_ex : ∀ j : Fin d, ∃ Mj : ℝ, ∀ v ∈ K, |q v j| ≤ Mj := fun j ↦ by
    obtain ⟨vj, _, hvj⟩ := hK.exists_isMaxOn hKne
      (continuous_abs.comp_continuousOn ((continuous_apply j).comp_continuousOn (hq_cont.mono hKU)))
    exact ⟨|q vj j|, fun v hv ↦ hvj hv⟩
  choose Mq hMq using hMq_ex
  let M : ℝ := max Mη (∑ j : Fin d, Mq j)
  let dφ_bound : (Fin (d + 1) → ℝ) → ℝ := fun z ↦
    M * (|fderiv ℝ φ z (Pi.single 0 1)| + ∑ j : Fin d, |fderiv ℝ φ z (Pi.single j.succ 1)|)
  have hdφ_int : Integrable dφ_bound :=
    (continuous_const.mul ((continuous_abs.comp
      (((hφ.of_le (by norm_num)).continuous_fderiv one_ne_zero).clm_apply continuous_const)).add
      (continuous_finsetSum _ fun j _ ↦ continuous_abs.comp
        (((hφ.of_le (by norm_num)).continuous_fderiv one_ne_zero).clm_apply
          continuous_const)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hφ_supp fun z hz ↦ by
        by_contra hnot; exact hz (by simp [fderiv_of_notMem_tsupport ℝ hnot]))
  let lap_bound : (Fin (d + 1) → ℝ) → ℝ := fun z ↦ Mη * |spaceTimeSpatialLaplacian φ z|
  have hlap_cont : Continuous (fun z ↦ spaceTimeSpatialLaplacian φ z) := by
    rw [show (fun z ↦ spaceTimeSpatialLaplacian φ z) = fun z ↦ ∑ j : Fin d,
      fderiv ℝ (fun w ↦ fderiv ℝ φ w (Pi.single j.succ 1)) z (Pi.single j.succ 1) from
      funext fun z ↦ spaceTimeSpatialLaplacian_eq_sum_fderiv hφ.contDiffAt]
    exact continuous_finsetSum _ fun j _ ↦ continuous_second_fderiv_dir hφ _
  have hlap_zero : ∀ z, z ∉ tsupport φ → spaceTimeSpatialLaplacian φ z = 0 := fun z hz ↦ by
    rw [spaceTimeSpatialLaplacian_eq_sum_fderiv hφ.contDiffAt]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnhds : ∀ᶠ w in 𝓝 z, fderiv ℝ φ w (Pi.single j.succ 1) = 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with w hw
      simp [fderiv_of_notMem_tsupport ℝ hw]
    simp [((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hnhds).fderiv]
  have hlap_int : Integrable lap_bound :=
    (continuous_const.mul (continuous_abs.comp hlap_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hφ_supp fun z hz ↦ by
        by_contra hnot; exact hz (by simp [hlap_zero z hnot]))
  let F_main : ℝ → (Fin (d + 1) → ℝ) → ℝ := fun ε z ↦
    η (uε ε z) * fderiv ℝ φ z (Pi.single 0 1) +
      ∑ j : Fin d, q (uε ε z) j * fderiv ℝ φ z (Pi.single j.succ 1)
  let F_lim : (Fin (d + 1) → ℝ) → ℝ := fun z ↦
    η (u z) * fderiv ℝ φ z (Pi.single 0 1) +
      ∑ j : Fin d, q (u z) j * fderiv ℝ φ z (Pi.single j.succ 1)
  have htend_main : Tendsto (fun ε ↦ ∫ z, F_main ε z) (𝓝[>] 0) (𝓝 (∫ z, F_lim z)) := by
    refine tendsto_integral_filter_of_dominated_convergence dφ_bound ?_ ?_ hdφ_int ?_
    · filter_upwards [hvisc] with ε ⟨huc2, huU, _, _⟩
      exact ((hη_cont.comp_continuous huc2.continuous huU).mul
        (((hφ.of_le (by norm_num)).continuous_fderiv one_ne_zero).clm_apply continuous_const)).add
        (continuous_finsetSum _ fun j _ ↦
          ((continuous_apply j).comp (hq_cont.comp_continuous huc2.continuous huU)).mul
            (((hφ.of_le (by norm_num)).continuous_fderiv one_ne_zero).clm_apply
              continuous_const)) |>.aestronglyMeasurable
    · filter_upwards [hvisc] with ε ⟨_, _, _, hmem⟩
      refine Eventually.of_forall fun z ↦ ?_
      by_cases hz : z ∈ tsupport φ
      · have hzK := hmem z hz
        rw [Real.norm_eq_abs]
        calc |F_main ε z|
            ≤ |η (uε ε z) * fderiv ℝ φ z (Pi.single 0 1)| +
                ∑ j : Fin d, |q (uε ε z) j * fderiv ℝ φ z (Pi.single j.succ 1)| :=
              (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
          _ = |η (uε ε z)| * |fderiv ℝ φ z (Pi.single 0 1)| +
                ∑ j : Fin d, |q (uε ε z) j| * |fderiv ℝ φ z (Pi.single j.succ 1)| := by
              simp_rw [abs_mul]
          _ ≤ M * |fderiv ℝ φ z (Pi.single 0 1)| +
                ∑ j : Fin d, M * |fderiv ℝ φ z (Pi.single j.succ 1)| :=
              add_le_add (mul_le_mul_of_nonneg_right ((hMη _ hzK).trans (le_max_left _ _))
                (abs_nonneg _)) (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
                ((hMq j _ hzK).trans ((Finset.single_le_sum (fun i _ ↦ (abs_nonneg _).trans
                  (hMq i _ hzK)) (Finset.mem_univ j)).trans (le_max_right _ _))) (abs_nonneg _))
          _ = dφ_bound z := by rw [← Finset.mul_sum, ← mul_add]
      · simp [F_main, dφ_bound, fderiv_of_notMem_tsupport ℝ hz]
    · filter_upwards [htend] with z htz
      by_cases hz : z ∈ tsupport φ
      · have hzK : u z ∈ K := hK.isClosed.mem_of_tendsto htz <|
          hvisc.mono fun ε ⟨_, _, _, hmem⟩ ↦ hmem z hz
        exact (((hη_cont.continuousAt (hU.mem_nhds (hKU hzK))).tendsto.comp htz).mul_const _).add
          (tendsto_finsetSum _ fun j _ ↦ ((continuous_apply j).continuousAt.tendsto.comp
            ((hq_cont.continuousAt (hU.mem_nhds (hKU hzK))).tendsto.comp htz)).mul_const _)
      · simp [F_main, F_lim, fderiv_of_notMem_tsupport ℝ hz]
  have htend_visc : Tendsto (fun ε ↦ ε * ∫ z, η (uε ε z) * spaceTimeSpatialLaplacian φ z)
      (𝓝[>] 0) (𝓝 0) := by
    have hbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ‖∫ z, η (uε ε z) * spaceTimeSpatialLaplacian φ z‖ ≤ ∫ z, lap_bound z := by
      filter_upwards [hvisc] with ε ⟨_, _, _, hmem⟩
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hlap_int (Eventually.of_forall fun z ↦ ?_))
      dsimp only
      by_cases hz : z ∈ tsupport φ
      · rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hMη _ (hmem z hz)) (abs_nonneg _)
      · simp [lap_bound, hlap_zero z hz]
    have h0mul : Tendsto (fun ε : ℝ ↦ ε * ∫ z, lap_bound z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (continuousWithinAt_id.tendsto (x := (0 : ℝ))).mul_const (∫ z, lap_bound z)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0mul)
    filter_upwards [hbd, eventually_mem_nhdsWithin] with ε hεb (hε : 0 < ε)
    rw [norm_mul, Real.norm_of_nonneg hε.le]; exact mul_le_mul_of_nonneg_left hεb hε.le
  refine ge_of_tendsto (by simpa using htend_main.add htend_visc) ?_
  filter_upwards [hvisc, eventually_mem_nhdsWithin] with ε ⟨huc2, huU, hvs, _⟩ (hε : 0 < ε)
  exact viscous_weak_entropy_inequality hU hpair hη hq hε.le huc2 huU hvs hφ hφ_supp hφ_nn

end EntropyPairsAndViscosity

end Papers.arxiv_2012_05343
