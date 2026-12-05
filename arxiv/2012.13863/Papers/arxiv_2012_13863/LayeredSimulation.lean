module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Longfei Gao, Omar Ghattas, and David Keyes, "Nonuniform 3D finite difference elastic wave
simulation on staggered grids", arXiv:2012.13863 (v1), https://arxiv.org/abs/2012.13863v1.
Original paper copyright (c) 2020 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2012_13863.DiscretizationCost
public import Papers.arxiv_2012_13863.InterfaceCoupling

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Papers.arxiv_2012_13863.ContinuousWave

/-!
# Multi-Layer 3D Nonconforming Elastic Wave Conservation, Global ODE Flow, and Benchmarks

Formalizes arbitrary `(nL + 1)`-layer coupled 3D nonconforming staggered-grid elastic wave
semi-discretizations, telescoping discrete energy conservation, global smooth linear ODE flow
existence and uniqueness, and the four-layer homogeneous (Table 1) and three-layer heterogeneous
overthrust (Table 3) benchmarks of Longfei Gao, Omar Ghattas, and David Keyes, *"Nonuniform 3D
finite difference elastic wave simulation on staggered grids"*, `arXiv:2012.13863v1`. All results
are proved under standard Lean axioms.

## Main declarations

* **Multi-layer stack and conservation**: `LayeredWaveField`, `LayeredGrid3DOps`,
  `LayeredMedium3D`, `LayeredInterfaceTransfers`, `HasLayeredWaveDerivAt`,
  `layeredBottomFaceZPenalty`, `layeredTopFaceZPenalty`, `layeredZDerivApprox`,
  `totalLayeredEnergy3D`, `totalLayeredEnergy3D_nonneg`, `totalLayeredEnergy3D_eq_zero_iff`,
  `sum_zVolumePower3D_layeredZDerivApprox`, `hasDerivAt_totalLayeredEnergy3D`,
  `totalLayeredEnergy3D_eq` (in `Papers.arxiv_2012_13863`).
* **Global ODE flow**: `stiffnessStepField`, `isElasticStiffnessODEStep_iff_eq`,
  `isElasticODEStep_iff_eq_stiffnessStepField`, `layeredEvolutionLinearMap`, `LayerSubgridIndex`,
  `staggeredWaveFieldEquivPi`, `layeredWaveFieldEquivPi`, `exists_unique_layeredElasticTrajectory`.
* **Table 1 & Overthrust benchmarks**: `table1FourLayerNx`, `table1FourLayerNz`,
  `table1FourLayerDx`, `table1FourLayerGrid`, `table1FourLayerMedium`, `table1FourLayerTransfers`,
  `table1_fourLayer_wellPosed_and_conservative`, `overthrustThreeLayerNx`,
  `overthrustThreeLayerNz`, `overthrustThreeLayerDx`, `overthrustThreeLayerGrid`,
  `overthrustThreeLayerTransfers`, `overthrustDensity`, `overthrustCpCsRatio`,
  `overthrustThreeLayerMedium`, `overthrustSampleCp`,
  `overthrust_threeLayer_wellPosed_and_conservative`,
  `overthrust_sampleHeterogeneous_wellPosed_and_conservative`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2012.13863v1`): Section 2.5
(, `\eqref{3D_modified_spatial_derivative_approximations_plus}`
--`\eqref{3D_modified_spatial_derivative_approximations_minus}`), Section 3.1
(, Table 1 ), and Section 3.2
(, Table 3 ).

## Formalization Notes

None. Vertical indexing convention: layers `k : Fin (nL + 1)` are ordered along increasing `z`
from `k = 0` (`z_L` free surface) to `k = Fin.last nL` (`z_R` free surface), with layer
`i.castSucc` on the minus (`z^-_R`) side and `i.succ` on the plus (`z^+_L`) side of interface
`i : Fin nL`; the top-to-bottom Table 1 and overthrust parameter tables correspond to `Fin.rev k`.
-/

public section

namespace Papers.arxiv_2012_13863

open scoped Matrix
open NumericalAnalysis.SummationByParts

/-! ### 1. Multi-Layer 3D Nonconforming Staggered Stack and Energy Conservation -/

section LayeredStack

variable {nL : ℕ} {nx mx ny my nz mz : Fin (nL + 1) → ℕ}

/-- Multi-layer 3D staggered velocity-stress wavefield over an `(nL + 1)`-layer vertical stack. -/
abbrev LayeredWaveField (nx mx ny my nz mz : Fin (nL + 1) → ℕ) : Type :=
  ∀ k : Fin (nL + 1), StaggeredWaveField (nx k) (mx k) (ny k) (my k) (nz k) (mz k)

/-- Per-layer collection of 3D staggered SBP operators across `nL + 1` layers. -/
abbrev LayeredGrid3DOps (nx mx ny my nz mz : Fin (nL + 1) → ℕ) : Type :=
  ∀ k : Fin (nL + 1), Grid3DOps (nx k) (mx k) (ny k) (my k) (nz k) (mz k)

/-- Per-layer collection of isotropic elastic media across `nL + 1` layers. -/
abbrev LayeredMedium3D (nx mx ny my nz mz : Fin (nL + 1) → ℕ) : Type :=
  ∀ k : Fin (nL + 1), IsotropicMedium3D (nx k) (mx k) (ny k) (my k) (nz k) (mz k)

/-- Per-interface collection of 2D nonconforming transfer pairs coupling layer `i.castSucc`
(minus side) to layer `i.succ` (plus side) across all `nL` interfaces. -/
abbrev LayeredInterfaceTransfers (nx mx ny my : Fin (nL + 1) → ℕ) : Type :=
  ∀ i : Fin nL, InterfaceTransfer1DPair
    (nx i.succ) (mx i.succ) (ny i.succ) (my i.succ)
    (nx i.castSucc) (mx i.castSucc) (ny i.castSucc) (my i.castSucc)

/-- Componentwise time differentiability of a multi-layer wavefield trajectory `U` at time `t`. -/
def HasLayeredWaveDerivAt (U : ℝ → LayeredWaveField nx mx ny my nz mz)
    (U' : LayeredWaveField nx mx ny my nz mz) (t : ℝ) : Prop :=
  ∀ k : Fin (nL + 1),
    (∀ p, HasDerivAt (fun s ↦ (U s k).vx p) ((U' k).vx p) t) ∧
    (∀ p, HasDerivAt (fun s ↦ (U s k).vy p) ((U' k).vy p) t) ∧
    (∀ p, HasDerivAt (fun s ↦ (U s k).vz p) ((U' k).vz p) t) ∧
    (∀ p, HasDerivAt (fun s ↦ (U s k).sxx p) ((U' k).sxx p) t) ∧
    (∀ p, HasDerivAt (fun s ↦ (U s k).syy p) ((U' k).syy p) t) ∧
    (∀ p, HasDerivAt (fun s ↦ (U s k).szz p) ((U' k).szz p) t) ∧
    (∀ p, HasDerivAt (fun s ↦ (U s k).sxy p) ((U' k).sxy p) t) ∧
    (∀ p, HasDerivAt (fun s ↦ (U s k).syz p) ((U' k).syz p) t) ∧
    (∀ p, HasDerivAt (fun s ↦ (U s k).sxz p) ((U' k).sxz p) t)

@[simp] theorem hasLayeredWaveDerivAt_iff (U : ℝ → LayeredWaveField nx mx ny my nz mz)
    (U' : LayeredWaveField nx mx ny my nz mz) (t : ℝ) :
    HasLayeredWaveDerivAt U U' t ↔
      ∀ k : Fin (nL + 1),
        (∀ p, HasDerivAt (fun s ↦ (U s k).vx p) ((U' k).vx p) t) ∧
        (∀ p, HasDerivAt (fun s ↦ (U s k).vy p) ((U' k).vy p) t) ∧
        (∀ p, HasDerivAt (fun s ↦ (U s k).vz p) ((U' k).vz p) t) ∧
        (∀ p, HasDerivAt (fun s ↦ (U s k).sxx p) ((U' k).sxx p) t) ∧
        (∀ p, HasDerivAt (fun s ↦ (U s k).syy p) ((U' k).syy p) t) ∧
        (∀ p, HasDerivAt (fun s ↦ (U s k).szz p) ((U' k).szz p) t) ∧
        (∀ p, HasDerivAt (fun s ↦ (U s k).sxy p) ((U' k).sxy p) t) ∧
        (∀ p, HasDerivAt (fun s ↦ (U s k).syz p) ((U' k).syz p) t) ∧
        (∀ p, HasDerivAt (fun s ↦ (U s k).sxz p) ((U' k).sxz p) t) := by rfl

/-- Lower-face (`z = z_L`) SAT penalty on layer `k`: free-surface SAT at `k = 0`, and plus-side
interface SAT `interfacePlusZPenalty` against layer `i.castSucc` at `k = i.succ`. -/
noncomputable def layeredBottomFaceZPenalty (G : LayeredGrid3DOps nx mx ny my nz mz)
    (T : LayeredInterfaceTransfers nx mx ny my) (U : LayeredWaveField nx mx ny my nz mz) :
    ∀ k : Fin (nL + 1), ZDerivApprox (nx k) (mx k) (ny k) (my k) (nz k) (mz k)
  | ⟨0, _⟩ => freeSurfaceTopZPenalty (G 0) (U 0)
  | ⟨m + 1, hk⟩ =>
      let i : Fin nL := ⟨m, Nat.lt_of_succ_lt_succ hk⟩
      interfacePlusZPenalty (G i.succ) (G i.castSucc) (T i) (U i.succ) (U i.castSucc)

@[simp] theorem layeredBottomFaceZPenalty_zero (G : LayeredGrid3DOps nx mx ny my nz mz)
    (T : LayeredInterfaceTransfers nx mx ny my) (U : LayeredWaveField nx mx ny my nz mz) :
    layeredBottomFaceZPenalty G T U 0 = freeSurfaceTopZPenalty (G 0) (U 0) := by rfl

@[simp] theorem layeredBottomFaceZPenalty_succ (G : LayeredGrid3DOps nx mx ny my nz mz)
    (T : LayeredInterfaceTransfers nx mx ny my) (U : LayeredWaveField nx mx ny my nz mz)
    (i : Fin nL) :
    layeredBottomFaceZPenalty G T U i.succ =
      interfacePlusZPenalty (G i.succ) (G i.castSucc) (T i) (U i.succ) (U i.castSucc) := by rfl

/-- Upper-face (`z = z_R`) SAT penalty on layer `k`: minus-side interface SAT
`interfaceMinusZPenalty` against layer `i.succ` at `k = i.castSucc`, and free-surface SAT at
`k = Fin.last nL`. -/
noncomputable def layeredTopFaceZPenalty (G : LayeredGrid3DOps nx mx ny my nz mz)
    (T : LayeredInterfaceTransfers nx mx ny my) (U : LayeredWaveField nx mx ny my nz mz)
    (k : Fin (nL + 1)) : ZDerivApprox (nx k) (mx k) (ny k) (my k) (nz k) (mz k) :=
  if h : k.1 < nL then
    let i : Fin nL := ⟨k.1, h⟩
    interfaceMinusZPenalty (G i.succ) (G i.castSucc) (T i) (U i.succ) (U i.castSucc)
  else freeSurfaceBottomZPenalty (G k) (U k)

@[simp] theorem layeredTopFaceZPenalty_castSucc (G : LayeredGrid3DOps nx mx ny my nz mz)
    (T : LayeredInterfaceTransfers nx mx ny my) (U : LayeredWaveField nx mx ny my nz mz)
    (i : Fin nL) :
    layeredTopFaceZPenalty G T U i.castSucc =
      interfaceMinusZPenalty (G i.succ) (G i.castSucc) (T i) (U i.succ) (U i.castSucc) := by
  simp [layeredTopFaceZPenalty, i.2]

@[simp] theorem layeredTopFaceZPenalty_last (G : LayeredGrid3DOps nx mx ny my nz mz)
    (T : LayeredInterfaceTransfers nx mx ny my) (U : LayeredWaveField nx mx ny my nz mz) :
    layeredTopFaceZPenalty G T U (Fin.last nL) =
      freeSurfaceBottomZPenalty (G (Fin.last nL)) (U (Fin.last nL)) := by
  simp [layeredTopFaceZPenalty]

/-- Complete SAT-modified vertical derivative approximation on layer `k`. -/
noncomputable def layeredZDerivApprox (G : LayeredGrid3DOps nx mx ny my nz mz)
    (T : LayeredInterfaceTransfers nx mx ny my) (U : LayeredWaveField nx mx ny my nz mz)
    (k : Fin (nL + 1)) : ZDerivApprox (nx k) (mx k) (ny k) (my k) (nz k) (mz k) :=
  standardZDerivApprox (G k) (U k) + layeredBottomFaceZPenalty G T U k +
    layeredTopFaceZPenalty G T U k

/-- Unfolding identity for `layeredZDerivApprox`. -/
theorem layeredZDerivApprox_def (G : LayeredGrid3DOps nx mx ny my nz mz)
    (T : LayeredInterfaceTransfers nx mx ny my) (U : LayeredWaveField nx mx ny my nz mz)
    (k : Fin (nL + 1)) :
    layeredZDerivApprox G T U k =
      standardZDerivApprox (G k) (U k) + layeredBottomFaceZPenalty G T U k +
        layeredTopFaceZPenalty G T U k := by rfl

/-- Total discrete elastic mechanical energy summed over all `nL + 1` layers. -/
noncomputable def totalLayeredEnergy3D (G : LayeredGrid3DOps nx mx ny my nz mz)
    (P : LayeredMedium3D nx mx ny my nz mz) (U : LayeredWaveField nx mx ny my nz mz) : ℝ :=
  ∑ k : Fin (nL + 1), discreteElasticEnergy3D (G k) (P k) (U k)

/-- Unfolding identity for `totalLayeredEnergy3D`. -/
theorem totalLayeredEnergy3D_def (G : LayeredGrid3DOps nx mx ny my nz mz)
    (P : LayeredMedium3D nx mx ny my nz mz) (U : LayeredWaveField nx mx ny my nz mz) :
    totalLayeredEnergy3D G P U =
      ∑ k : Fin (nL + 1), discreteElasticEnergy3D (G k) (P k) (U k) := by rfl

/-- Non-negativity of `totalLayeredEnergy3D` under layer-wise SBP operators and physical media. -/
theorem totalLayeredEnergy3D_nonneg {G : LayeredGrid3DOps nx mx ny my nz mz} (hG : ∀ k, (G k).IsSBP)
    {P : LayeredMedium3D nx mx ny my nz mz} (hP : ∀ k, (P k).IsPhysical)
    (U : LayeredWaveField nx mx ny my nz mz) :
    0 ≤ totalLayeredEnergy3D G P U :=
  Finset.sum_nonneg fun k _ ↦ discreteElasticEnergy3D_nonneg (hG k) (hP k) (U k)

/-- Strict positive definiteness of `totalLayeredEnergy3D`: `E = 0 ↔ U = 0`. -/
theorem totalLayeredEnergy3D_eq_zero_iff {G : LayeredGrid3DOps nx mx ny my nz mz}
    (hG : ∀ k, (G k).IsSBP) {P : LayeredMedium3D nx mx ny my nz mz} (hP : ∀ k, (P k).IsPhysical)
    (U : LayeredWaveField nx mx ny my nz mz) :
    totalLayeredEnergy3D G P U = 0 ↔ U = 0 := by
  rw [totalLayeredEnergy3D_def, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    discreteElasticEnergy3D_nonneg (hG k) (hP k) (U k)]
  simp only [Finset.mem_univ, forall_const, discreteElasticEnergy3D_eq_zero_iff (hG _) (hP _),
    funext_iff, Pi.zero_apply]

/-- Telescoping vertical energy balance: summed over all `nL + 1` layers, the SAT-modified
vertical volume power vanishes identically under SBP operators and compatible transfers. -/
theorem sum_zVolumePower3D_layeredZDerivApprox {G : LayeredGrid3DOps nx mx ny my nz mz}
    (hG : ∀ k, (G k).IsSBP) {T : LayeredInterfaceTransfers nx mx ny my}
    (hCompat : ∀ i : Fin nL, (T i).IsCompatible1D
      (G i.succ).ox.aN (G i.succ).ox.aM (G i.succ).oy.aN (G i.succ).oy.aM
      (G i.castSucc).ox.aN (G i.castSucc).ox.aM (G i.castSucc).oy.aN (G i.castSucc).oy.aM)
    (U : LayeredWaveField nx mx ny my nz mz) :
    ∑ k : Fin (nL + 1), zVolumePower3D (G k) (U k) (layeredZDerivApprox G T U k) = 0 := by
  have hsplit : ∀ k : Fin (nL + 1),
      zVolumePower3D (G k) (U k) (layeredZDerivApprox G T U k) =
        (xyFaceFlux3DTop (G k) (U k) +
          zVolumePower3D (G k) (U k) (layeredBottomFaceZPenalty G T U k)) +
        (xyFaceFlux3DBottom (G k) (U k) +
          zVolumePower3D (G k) (U k) (layeredTopFaceZPenalty G T U k)) := fun k ↦ by
    rw [layeredZDerivApprox_def, zVolumePower3D_add, zVolumePower3D_add,
      zVolumePower3D_standard (hG k), xyFaceFlux3D_eq_top_add_bottom]; ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [layeredBottomFaceZPenalty_zero, layeredBottomFaceZPenalty_succ,
    layeredTopFaceZPenalty_castSucc, layeredTopFaceZPenalty_last]
  have hbot0 : xyFaceFlux3DTop (G 0) (U 0) +
      zVolumePower3D (G 0) (U 0) (freeSurfaceTopZPenalty (G 0) (U 0)) = 0 := by
    rw [zVolumePower3D_freeSurfaceTop (hG 0)]; ring
  have htopN : xyFaceFlux3DBottom (G (Fin.last nL)) (U (Fin.last nL)) +
      zVolumePower3D (G (Fin.last nL)) (U (Fin.last nL))
        (freeSurfaceBottomZPenalty (G (Fin.last nL)) (U (Fin.last nL))) = 0 := by
    rw [zVolumePower3D_freeSurfaceBottom (hG (Fin.last nL))]; ring
  rw [hbot0, zero_add, htopN, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  linarith [zVolumePower3D_interface_sat_cancel (hG i.succ) (hG i.castSucc) (hCompat i)
    (U i.succ) (U i.castSucc)]

/-- Instantaneous energy conservation (`dE/dt = 0`) for an arbitrary `(nL + 1)`-layer coupled 3D
nonconforming staggered-grid elastic wave semi-discretization. -/
theorem hasDerivAt_totalLayeredEnergy3D {G : LayeredGrid3DOps nx mx ny my nz mz}
    (hx : ∀ k, (G k).ox.IsPeriodic) (hy : ∀ k, (G k).oy.IsPeriodic) (hz : ∀ k, (G k).oz.IsSBP)
    (P : LayeredMedium3D nx mx ny my nz mz) {T : LayeredInterfaceTransfers nx mx ny my}
    (hCompat : ∀ i : Fin nL, (T i).IsCompatible1D
      (G i.succ).ox.aN (G i.succ).ox.aM (G i.succ).oy.aN (G i.succ).oy.aM
      (G i.castSucc).ox.aN (G i.castSucc).ox.aM (G i.castSucc).oy.aN (G i.castSucc).oy.aM)
    {U : ℝ → LayeredWaveField nx mx ny my nz mz} {U' : LayeredWaveField nx mx ny my nz mz} {t : ℝ}
    (hDeriv : HasLayeredWaveDerivAt U U' t)
    (hODE : ∀ k, IsElasticODEStep (G k) (P k) (U t k) (layeredZDerivApprox G T (U t) k) (U' k)) :
    HasDerivAt (fun s ↦ totalLayeredEnergy3D G P (U s)) 0 t := by
  have hG : ∀ k, (G k).IsSBP := fun k ↦ ⟨(hx k).isSBP, (hy k).isSBP, hz k⟩
  have hk : ∀ k ∈ (Finset.univ : Finset (Fin (nL + 1))),
      HasDerivAt (fun s ↦ discreteElasticEnergy3D (G k) (P k) (U s k))
        (zVolumePower3D (G k) (U t k) (layeredZDerivApprox G T (U t) k)) t := fun k _ ↦ by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hDeriv k
    have hd := hasDerivAt_discreteElasticEnergy3D_with_zDeriv (hG k) (P k)
      h1 h2 h3 h4 h5 h6 h7 h8 h9 (hODE k)
    rwa [yzFaceFlux3D_eq_zero_of_periodic (hx k), xzFaceFlux3D_eq_zero_of_periodic (hy k),
      zero_add, zero_add] at hd
  have hsum := HasDerivAt.fun_sum hk
  rw [sum_zVolumePower3D_layeredZDerivApprox hG hCompat (U t)] at hsum; exact hsum

/-- Global-in-time discrete energy conservation `E(t) = E(s)` for any differentiable trajectory
solving the coupled `(nL + 1)`-layer 3D nonconforming staggered-grid elastic wave system. -/
theorem totalLayeredEnergy3D_eq {G : LayeredGrid3DOps nx mx ny my nz mz}
    (hx : ∀ k, (G k).ox.IsPeriodic) (hy : ∀ k, (G k).oy.IsPeriodic) (hz : ∀ k, (G k).oz.IsSBP)
    (P : LayeredMedium3D nx mx ny my nz mz) {T : LayeredInterfaceTransfers nx mx ny my}
    (hCompat : ∀ i : Fin nL, (T i).IsCompatible1D
      (G i.succ).ox.aN (G i.succ).ox.aM (G i.succ).oy.aN (G i.succ).oy.aM
      (G i.castSucc).ox.aN (G i.castSucc).ox.aM (G i.castSucc).oy.aN (G i.castSucc).oy.aM)
    {U U' : ℝ → LayeredWaveField nx mx ny my nz mz}
    (hDeriv : ∀ t, HasLayeredWaveDerivAt U (U' t) t)
    (hODE : ∀ t k, IsElasticODEStep (G k) (P k) (U t k)
      (layeredZDerivApprox G T (U t) k) (U' t k)) (t s : ℝ) :
    totalLayeredEnergy3D G P (U t) = totalLayeredEnergy3D G P (U s) := by
  have hd := fun r ↦ hasDerivAt_totalLayeredEnergy3D hx hy hz P hCompat (hDeriv r) (hODE r)
  exact is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt) (fun r ↦ (hd r).deriv) t s

end LayeredStack

/-! ### 2. Explicit Stiffness Operator, Coordinate Equivalence, and Global ODE Flow -/

section GlobalODEFlow

variable {nL : ℕ} {nx mx ny my nz mz : Fin (nL + 1) → ℕ}

/-- Explicit right-hand side of the stiffness-form 3D staggered elastic wave ODE on one layer. -/
noncomputable def stiffnessStepField {nx' mx' ny' my' nz' mz' : ℕ}
    (G : Grid3DOps nx' mx' ny' my' nz' mz') (P : IsotropicMedium3D nx' mx' ny' my' nz' mz')
    (U : StaggeredWaveField nx' mx' ny' my' nz' mz')
    (dz : ZDerivApprox nx' mx' ny' my' nz' mz') :
    StaggeredWaveField nx' mx' ny' my' nz' mz' where
  vx := fun p ↦ (P.rhoVx p)⁻¹ * (diff3DSxxX G *ᵥ U.sxx + diff3DSxyY G *ᵥ U.sxy + dz.dzSxz) p
  vy := fun p ↦ (P.rhoVy p)⁻¹ * (diff3DSxyX G *ᵥ U.sxy + diff3DSyyY G *ᵥ U.syy + dz.dzSyz) p
  vz := fun p ↦ (P.rhoVz p)⁻¹ * (diff3DSxzX G *ᵥ U.sxz + diff3DSyzY G *ᵥ U.syz + dz.dzSzz) p
  sxx := fun p ↦ (P.lamN p + 2 * P.muN p) * (diff3DVxX G *ᵥ U.vx) p +
    P.lamN p * (diff3DVyY G *ᵥ U.vy) p + P.lamN p * dz.dzVz p
  syy := fun p ↦ P.lamN p * (diff3DVxX G *ᵥ U.vx) p +
    (P.lamN p + 2 * P.muN p) * (diff3DVyY G *ᵥ U.vy) p + P.lamN p * dz.dzVz p
  szz := fun p ↦ P.lamN p * (diff3DVxX G *ᵥ U.vx) p +
    P.lamN p * (diff3DVyY G *ᵥ U.vy) p + (P.lamN p + 2 * P.muN p) * dz.dzVz p
  sxy := fun p ↦ P.muXY p * (diff3DVyX G *ᵥ U.vy + diff3DVxY G *ᵥ U.vx) p
  syz := fun p ↦ P.muYZ p * (diff3DVzY G *ᵥ U.vz + dz.dzVy) p
  sxz := fun p ↦ P.muXZ p * (dz.dzVx + diff3DVzX G *ᵥ U.vz) p

/-- Equivalence between `IsElasticStiffnessODEStep` and equality with `stiffnessStepField`. -/
theorem isElasticStiffnessODEStep_iff_eq {nx' mx' ny' my' nz' mz' : ℕ}
    (G : Grid3DOps nx' mx' ny' my' nz' mz') (P : IsotropicMedium3D nx' mx' ny' my' nz' mz')
    (U : StaggeredWaveField nx' mx' ny' my' nz' mz')
    (dz : ZDerivApprox nx' mx' ny' my' nz' mz')
    (U' : StaggeredWaveField nx' mx' ny' my' nz' mz') :
    IsElasticStiffnessODEStep G P U dz U' ↔ U' = stiffnessStepField G P U dz := by
  refine ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦
    StaggeredWaveField.ext (funext h1) (funext h2) (funext h3) (funext h4) (funext h5)
      (funext h6) (funext h7) (funext h8) (funext h9), fun h ↦ ?_⟩
  subst h
  exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Under `G.IsSBP` and `P.IsPhysical`, `IsElasticODEStep` is equivalent to
`U' = stiffnessStepField G P U dz`. -/
theorem isElasticODEStep_iff_eq_stiffnessStepField {nx' mx' ny' my' nz' mz' : ℕ}
    {G : Grid3DOps nx' mx' ny' my' nz' mz'} (hG : G.IsSBP)
    {P : IsotropicMedium3D nx' mx' ny' my' nz' mz'} (hP : P.IsPhysical)
    (U : StaggeredWaveField nx' mx' ny' my' nz' mz')
    (dz : ZDerivApprox nx' mx' ny' my' nz' mz')
    (U' : StaggeredWaveField nx' mx' ny' my' nz' mz') :
    IsElasticODEStep G P U dz U' ↔ U' = stiffnessStepField G P U dz :=
  (isElasticODEStep_iff_stiffness hG hP U dz U').trans
    (isElasticStiffnessODEStep_iff_eq G P U dz U')

private lemma stiffnessStepField_add {nx' mx' ny' my' nz' mz' : ℕ}
    (G : Grid3DOps nx' mx' ny' my' nz' mz') (P : IsotropicMedium3D nx' mx' ny' my' nz' mz')
    (U V : StaggeredWaveField nx' mx' ny' my' nz' mz')
    (dz₁ dz₂ : ZDerivApprox nx' mx' ny' my' nz' mz') :
    stiffnessStepField G P (U + V) (dz₁ + dz₂) =
      stiffnessStepField G P U dz₁ + stiffnessStepField G P V dz₂ := by
  have hU : U + V = ⟨U.vx + V.vx, U.vy + V.vy, U.vz + V.vz, U.sxx + V.sxx, U.syy + V.syy,
    U.szz + V.szz, U.sxy + V.sxy, U.syz + V.syz, U.sxz + V.sxz⟩ := rfl
  have hdz : dz₁ + dz₂ = ⟨dz₁.dzSxz + dz₂.dzSxz, dz₁.dzSyz + dz₂.dzSyz, dz₁.dzSzz + dz₂.dzSzz,
    dz₁.dzVx + dz₂.dzVx, dz₁.dzVy + dz₂.dzVy, dz₁.dzVz + dz₂.dzVz⟩ := rfl
  have hR (X Y : StaggeredWaveField nx' mx' ny' my' nz' mz') :
      X + Y = ⟨X.vx + Y.vx, X.vy + Y.vy, X.vz + Y.vz, X.sxx + Y.sxx, X.syy + Y.syy,
        X.szz + Y.szz, X.sxy + Y.sxy, X.syz + Y.syz, X.sxz + Y.sxz⟩ := rfl
  rw [hU, hdz, hR]
  refine StaggeredWaveField.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    { ext p; dsimp only [stiffnessStepField]
      simp only [Matrix.mulVec_add, Pi.add_apply]; ring }

private lemma stiffnessStepField_smul {nx' mx' ny' my' nz' mz' : ℕ}
    (G : Grid3DOps nx' mx' ny' my' nz' mz') (P : IsotropicMedium3D nx' mx' ny' my' nz' mz')
    (c : ℝ) (U : StaggeredWaveField nx' mx' ny' my' nz' mz')
    (dz : ZDerivApprox nx' mx' ny' my' nz' mz') :
    stiffnessStepField G P (c • U) (c • dz) = c • stiffnessStepField G P U dz := by
  have hU : c • U = ⟨c • U.vx, c • U.vy, c • U.vz, c • U.sxx, c • U.syy, c • U.szz,
    c • U.sxy, c • U.syz, c • U.sxz⟩ := rfl
  have hdz : c • dz = ⟨c • dz.dzSxz, c • dz.dzSyz, c • dz.dzSzz,
    c • dz.dzVx, c • dz.dzVy, c • dz.dzVz⟩ := rfl
  have hR (X : StaggeredWaveField nx' mx' ny' my' nz' mz') :
      c • X = ⟨c • X.vx, c • X.vy, c • X.vz, c • X.sxx, c • X.syy, c • X.szz,
        c • X.sxy, c • X.syz, c • X.sxz⟩ := rfl
  rw [hU, hdz, hR]
  refine StaggeredWaveField.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    { ext p; dsimp only [stiffnessStepField]
      simp only [Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring }

private lemma lift3D3_trace_add {Ix Iy Jz Iz : Type*} [Fintype Ix] [Fintype Iy] [Fintype Iz]
    [DecidableEq Ix] [DecidableEq Iy] (v : Jz → ℝ) (b : Iz → ℝ) (u₁ u₂ : Ix × Iy × Iz → ℝ) :
    kronecker3 (1 : Matrix Ix Ix ℝ) (1 : Matrix Iy Iy ℝ) (Matrix.replicateCol Unit v) *ᵥ
        (fun q : Ix × Iy × Unit ↦ trace3D3 b (u₁ + u₂) (q.1, q.2.1)) =
      kronecker3 (1 : Matrix Ix Ix ℝ) (1 : Matrix Iy Iy ℝ) (Matrix.replicateCol Unit v) *ᵥ
          (fun q : Ix × Iy × Unit ↦ trace3D3 b u₁ (q.1, q.2.1)) +
        kronecker3 (1 : Matrix Ix Ix ℝ) (1 : Matrix Iy Iy ℝ) (Matrix.replicateCol Unit v) *ᵥ
          (fun q : Ix × Iy × Unit ↦ trace3D3 b u₂ (q.1, q.2.1)) := by
  rw [← Matrix.mulVec_add]; congr 1; ext q
  simp only [Pi.add_apply, trace3D3_apply]; exact dotProduct_add b _ _

private lemma lift3D3_trace_smul {Ix Iy Jz Iz : Type*} [Fintype Ix] [Fintype Iy] [Fintype Iz]
    [DecidableEq Ix] [DecidableEq Iy] (v : Jz → ℝ) (b : Iz → ℝ) (c : ℝ) (u : Ix × Iy × Iz → ℝ) :
    kronecker3 (1 : Matrix Ix Ix ℝ) (1 : Matrix Iy Iy ℝ) (Matrix.replicateCol Unit v) *ᵥ
        (fun q : Ix × Iy × Unit ↦ trace3D3 b (c • u) (q.1, q.2.1)) =
      c • (kronecker3 (1 : Matrix Ix Ix ℝ) (1 : Matrix Iy Iy ℝ) (Matrix.replicateCol Unit v) *ᵥ
        (fun q : Ix × Iy × Unit ↦ trace3D3 b u (q.1, q.2.1))) := by
  rw [← Matrix.mulVec_smul]; congr 1; ext q
  simp only [Pi.smul_apply, trace3D3_apply]; exact dotProduct_smul c b _

private lemma lift3D3_jump_add {Ix Iy Jz Iz Ix' Iy' Iz' : Type*}
    [Fintype Ix] [Fintype Iy] [Fintype Iz] [Fintype Ix'] [Fintype Iy'] [Fintype Iz']
    [DecidableEq Ix] [DecidableEq Iy] (a : ℝ) (v : Jz → ℝ) (b : Iz → ℝ) (b' : Iz' → ℝ)
    (M : Matrix (Ix × Iy) (Ix' × Iy') ℝ)
    (u₁ u₂ : Ix × Iy × Iz → ℝ) (w₁ w₂ : Ix' × Iy' × Iz' → ℝ) :
    a • (kronecker3 (1 : Matrix Ix Ix ℝ) (1 : Matrix Iy Iy ℝ) (Matrix.replicateCol Unit v) *ᵥ
        (fun q : Ix × Iy × Unit ↦
          (trace3D3 b (u₁ + u₂) - M *ᵥ trace3D3 b' (w₁ + w₂)) (q.1, q.2.1))) =
      a • (kronecker3 (1 : Matrix Ix Ix ℝ) (1 : Matrix Iy Iy ℝ) (Matrix.replicateCol Unit v) *ᵥ
          (fun q : Ix × Iy × Unit ↦ (trace3D3 b u₁ - M *ᵥ trace3D3 b' w₁) (q.1, q.2.1))) +
        a • (kronecker3 (1 : Matrix Ix Ix ℝ) (1 : Matrix Iy Iy ℝ) (Matrix.replicateCol Unit v) *ᵥ
          (fun q : Ix × Iy × Unit ↦ (trace3D3 b u₂ - M *ᵥ trace3D3 b' w₂) (q.1, q.2.1))) := by
  rw [← smul_add, ← Matrix.mulVec_add]; congr 2; ext q
  have hu : trace3D3 b (u₁ + u₂) = trace3D3 b u₁ + trace3D3 b u₂ :=
    funext fun r ↦ by simp only [Pi.add_apply, trace3D3_apply]; exact dotProduct_add b _ _
  have hw : trace3D3 b' (w₁ + w₂) = trace3D3 b' w₁ + trace3D3 b' w₂ :=
    funext fun r ↦ by simp only [Pi.add_apply, trace3D3_apply]; exact dotProduct_add b' _ _
  simp only [hu, hw, Matrix.mulVec_add, Pi.sub_apply, Pi.add_apply]; ring

private lemma lift3D3_jump_smul {Ix Iy Jz Iz Ix' Iy' Iz' : Type*}
    [Fintype Ix] [Fintype Iy] [Fintype Iz] [Fintype Ix'] [Fintype Iy'] [Fintype Iz']
    [DecidableEq Ix] [DecidableEq Iy] (a : ℝ) (v : Jz → ℝ) (b : Iz → ℝ) (b' : Iz' → ℝ)
    (M : Matrix (Ix × Iy) (Ix' × Iy') ℝ) (c : ℝ)
    (u : Ix × Iy × Iz → ℝ) (w : Ix' × Iy' × Iz' → ℝ) :
    a • (kronecker3 (1 : Matrix Ix Ix ℝ) (1 : Matrix Iy Iy ℝ) (Matrix.replicateCol Unit v) *ᵥ
        (fun q : Ix × Iy × Unit ↦
          (trace3D3 b (c • u) - M *ᵥ trace3D3 b' (c • w)) (q.1, q.2.1))) =
      c • (a • (kronecker3 (1 : Matrix Ix Ix ℝ) (1 : Matrix Iy Iy ℝ) (Matrix.replicateCol Unit v) *ᵥ
        (fun q : Ix × Iy × Unit ↦ (trace3D3 b u - M *ᵥ trace3D3 b' w) (q.1, q.2.1)))) := by
  have hsub : trace3D3 b (c • u) - M *ᵥ trace3D3 b' (c • w) =
      c • (trace3D3 b u - M *ᵥ trace3D3 b' w) := by
    have hu : trace3D3 b (c • u) = c • trace3D3 b u := funext fun _ ↦ dotProduct_smul c b _
    have hw : trace3D3 b' (c • w) = c • trace3D3 b' w := funext fun _ ↦ dotProduct_smul c b' _
    rw [hu, hw, Matrix.mulVec_smul, smul_sub]
  rw [hsub, show (fun q : Ix × Iy × Unit ↦ (c • (trace3D3 b u - M *ᵥ trace3D3 b' w)) (q.1, q.2.1)) =
    c • (fun q : Ix × Iy × Unit ↦ (trace3D3 b u - M *ᵥ trace3D3 b' w) (q.1, q.2.1)) from rfl,
    Matrix.mulVec_smul, smul_comm]

private lemma layeredZDerivApprox_add (G : LayeredGrid3DOps nx mx ny my nz mz)
    (T : LayeredInterfaceTransfers nx mx ny my) (U V : LayeredWaveField nx mx ny my nz mz)
    (k : Fin (nL + 1)) :
    layeredZDerivApprox G T (U + V) k =
      layeredZDerivApprox G T U k + layeredZDerivApprox G T V k := by
  have hstd : standardZDerivApprox (G k) ((U + V) k) =
      standardZDerivApprox (G k) (U k) + standardZDerivApprox (G k) (V k) :=
    ZDerivApprox.ext (Matrix.mulVec_add _ _ _) (Matrix.mulVec_add _ _ _) (Matrix.mulVec_add _ _ _)
      (Matrix.mulVec_add _ _ _) (Matrix.mulVec_add _ _ _) (Matrix.mulVec_add _ _ _)
  have hbot : layeredBottomFaceZPenalty G T (U + V) k =
      layeredBottomFaceZPenalty G T U k + layeredBottomFaceZPenalty G T V k := by
    cases k using Fin.cases with
    | zero =>
        simp only [layeredBottomFaceZPenalty_zero]
        exact ZDerivApprox.ext (lift3D3_trace_add _ _ (U 0).sxz (V 0).sxz)
          (lift3D3_trace_add _ _ (U 0).syz (V 0).syz) (lift3D3_trace_add _ _ (U 0).szz (V 0).szz)
          (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm
    | succ i =>
        simp only [layeredBottomFaceZPenalty_succ]
        exact ZDerivApprox.ext
          (lift3D3_jump_add _ _ _ _ _ (U i.succ).sxz (V i.succ).sxz
            (U i.castSucc).sxz (V i.castSucc).sxz)
          (lift3D3_jump_add _ _ _ _ _ (U i.succ).syz (V i.succ).syz
            (U i.castSucc).syz (V i.castSucc).syz)
          (lift3D3_jump_add _ _ _ _ _ (U i.succ).szz (V i.succ).szz
            (U i.castSucc).szz (V i.castSucc).szz)
          (lift3D3_jump_add _ _ _ _ _ (U i.succ).vx (V i.succ).vx
            (U i.castSucc).vx (V i.castSucc).vx)
          (lift3D3_jump_add _ _ _ _ _ (U i.succ).vy (V i.succ).vy
            (U i.castSucc).vy (V i.castSucc).vy)
          (lift3D3_jump_add _ _ _ _ _ (U i.succ).vz (V i.succ).vz
            (U i.castSucc).vz (V i.castSucc).vz)
  have htop : layeredTopFaceZPenalty G T (U + V) k =
      layeredTopFaceZPenalty G T U k + layeredTopFaceZPenalty G T V k := by
    cases k using Fin.lastCases with
    | last =>
        simp only [layeredTopFaceZPenalty_last]
        exact ZDerivApprox.ext
          ((congrArg Neg.neg (lift3D3_trace_add _ _ (U _).sxz (V _).sxz)).trans (neg_add _ _))
          ((congrArg Neg.neg (lift3D3_trace_add _ _ (U _).syz (V _).syz)).trans (neg_add _ _))
          ((congrArg Neg.neg (lift3D3_trace_add _ _ (U _).szz (V _).szz)).trans (neg_add _ _))
          (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm
    | cast i =>
        simp only [layeredTopFaceZPenalty_castSucc]
        exact ZDerivApprox.ext
          (lift3D3_jump_add _ _ _ _ _ (U i.castSucc).sxz (V i.castSucc).sxz
            (U i.succ).sxz (V i.succ).sxz)
          (lift3D3_jump_add _ _ _ _ _ (U i.castSucc).syz (V i.castSucc).syz
            (U i.succ).syz (V i.succ).syz)
          (lift3D3_jump_add _ _ _ _ _ (U i.castSucc).szz (V i.castSucc).szz
            (U i.succ).szz (V i.succ).szz)
          (lift3D3_jump_add _ _ _ _ _ (U i.castSucc).vx (V i.castSucc).vx
            (U i.succ).vx (V i.succ).vx)
          (lift3D3_jump_add _ _ _ _ _ (U i.castSucc).vy (V i.castSucc).vy
            (U i.succ).vy (V i.succ).vy)
          (lift3D3_jump_add _ _ _ _ _ (U i.castSucc).vz (V i.castSucc).vz
            (U i.succ).vz (V i.succ).vz)
  rw [layeredZDerivApprox_def, layeredZDerivApprox_def, layeredZDerivApprox_def, hstd, hbot, htop]
  abel

private lemma layeredZDerivApprox_smul (G : LayeredGrid3DOps nx mx ny my nz mz)
    (T : LayeredInterfaceTransfers nx mx ny my) (c : ℝ) (U : LayeredWaveField nx mx ny my nz mz)
    (k : Fin (nL + 1)) :
    layeredZDerivApprox G T (c • U) k = c • layeredZDerivApprox G T U k := by
  have hstd : standardZDerivApprox (G k) ((c • U) k) = c • standardZDerivApprox (G k) (U k) :=
    ZDerivApprox.ext (Matrix.mulVec_smul _ _ _) (Matrix.mulVec_smul _ _ _)
      (Matrix.mulVec_smul _ _ _) (Matrix.mulVec_smul _ _ _)
      (Matrix.mulVec_smul _ _ _) (Matrix.mulVec_smul _ _ _)
  have hbot : layeredBottomFaceZPenalty G T (c • U) k =
      c • layeredBottomFaceZPenalty G T U k := by
    cases k using Fin.cases with
    | zero =>
        simp only [layeredBottomFaceZPenalty_zero]
        exact ZDerivApprox.ext (lift3D3_trace_smul _ _ c (U 0).sxz)
          (lift3D3_trace_smul _ _ c (U 0).syz) (lift3D3_trace_smul _ _ c (U 0).szz)
          (smul_zero c).symm (smul_zero c).symm (smul_zero c).symm
    | succ i =>
        simp only [layeredBottomFaceZPenalty_succ]
        exact ZDerivApprox.ext (lift3D3_jump_smul _ _ _ _ _ c (U i.succ).sxz (U i.castSucc).sxz)
          (lift3D3_jump_smul _ _ _ _ _ c (U i.succ).syz (U i.castSucc).syz)
          (lift3D3_jump_smul _ _ _ _ _ c (U i.succ).szz (U i.castSucc).szz)
          (lift3D3_jump_smul _ _ _ _ _ c (U i.succ).vx (U i.castSucc).vx)
          (lift3D3_jump_smul _ _ _ _ _ c (U i.succ).vy (U i.castSucc).vy)
          (lift3D3_jump_smul _ _ _ _ _ c (U i.succ).vz (U i.castSucc).vz)
  have htop : layeredTopFaceZPenalty G T (c • U) k = c • layeredTopFaceZPenalty G T U k := by
    cases k using Fin.lastCases with
    | last =>
        simp only [layeredTopFaceZPenalty_last]
        exact ZDerivApprox.ext
          ((congrArg Neg.neg (lift3D3_trace_smul _ _ c (U _).sxz)).trans (smul_neg c _).symm)
          ((congrArg Neg.neg (lift3D3_trace_smul _ _ c (U _).syz)).trans (smul_neg c _).symm)
          ((congrArg Neg.neg (lift3D3_trace_smul _ _ c (U _).szz)).trans (smul_neg c _).symm)
          (smul_zero c).symm (smul_zero c).symm (smul_zero c).symm
    | cast i =>
        simp only [layeredTopFaceZPenalty_castSucc]
        exact ZDerivApprox.ext
          (lift3D3_jump_smul _ _ _ _ _ c (U i.castSucc).sxz (U i.succ).sxz)
          (lift3D3_jump_smul _ _ _ _ _ c (U i.castSucc).syz (U i.succ).syz)
          (lift3D3_jump_smul _ _ _ _ _ c (U i.castSucc).szz (U i.succ).szz)
          (lift3D3_jump_smul _ _ _ _ _ c (U i.castSucc).vx (U i.succ).vx)
          (lift3D3_jump_smul _ _ _ _ _ c (U i.castSucc).vy (U i.succ).vy)
          (lift3D3_jump_smul _ _ _ _ _ c (U i.castSucc).vz (U i.succ).vz)
  have hsmul : ∀ A B : ZDerivApprox (nx k) (mx k) (ny k) (my k) (nz k) (mz k),
      c • (A + B) = c • A + c • B := fun _ _ ↦
    ZDerivApprox.ext (smul_add c _ _) (smul_add c _ _) (smul_add c _ _)
      (smul_add c _ _) (smul_add c _ _) (smul_add c _ _)
  rw [layeredZDerivApprox_def, layeredZDerivApprox_def, hstd, hbot, htop, hsmul, hsmul]

/-- Global `ℝ`-linear semi-discrete evolution operator mapping `U` to its stiffness-form time
derivative across all `nL + 1` coupled layers. -/
noncomputable def layeredEvolutionLinearMap (G : LayeredGrid3DOps nx mx ny my nz mz)
    (P : LayeredMedium3D nx mx ny my nz mz) (T : LayeredInterfaceTransfers nx mx ny my) :
    LayeredWaveField nx mx ny my nz mz →ₗ[ℝ] LayeredWaveField nx mx ny my nz mz where
  toFun U k := stiffnessStepField (G k) (P k) (U k) (layeredZDerivApprox G T U k)
  map_add' U V := funext fun k ↦ by
    rw [Pi.add_apply, Pi.add_apply, layeredZDerivApprox_add, stiffnessStepField_add]
  map_smul' c U := funext fun k ↦ by
    rw [Pi.smul_apply, Pi.smul_apply, RingHom.id_apply, layeredZDerivApprox_smul,
      stiffnessStepField_smul]

@[simp] theorem layeredEvolutionLinearMap_apply (G : LayeredGrid3DOps nx mx ny my nz mz)
    (P : LayeredMedium3D nx mx ny my nz mz) (T : LayeredInterfaceTransfers nx mx ny my)
    (U : LayeredWaveField nx mx ny my nz mz) (k : Fin (nL + 1)) :
    layeredEvolutionLinearMap G P T U k =
      stiffnessStepField (G k) (P k) (U k) (layeredZDerivApprox G T U k) := by rfl

/-- Tagged coordinate index over all nine staggered sub-grids of a single 3D cuboid layer. -/
inductive LayerSubgridIndex (nx' mx' ny' my' nz' mz' : ℕ) : Type
  | vx (p : Fin mx' × Fin ny' × Fin nz') | vy (p : Fin nx' × Fin my' × Fin nz')
  | vz (p : Fin nx' × Fin ny' × Fin mz') | sxx (p : Fin nx' × Fin ny' × Fin nz')
  | syy (p : Fin nx' × Fin ny' × Fin nz') | szz (p : Fin nx' × Fin ny' × Fin nz')
  | sxy (p : Fin mx' × Fin my' × Fin nz') | syz (p : Fin nx' × Fin my' × Fin mz')
  | sxz (p : Fin mx' × Fin ny' × Fin mz')
  deriving DecidableEq

private def layerSubgridSumEquiv (nx' mx' ny' my' nz' mz' : ℕ) :
    LayerSubgridIndex nx' mx' ny' my' nz' mz' ≃
      ((Fin mx' × Fin ny' × Fin nz') ⊕ (Fin nx' × Fin my' × Fin nz') ⊕
        (Fin nx' × Fin ny' × Fin mz')) ⊕
      ((Fin nx' × Fin ny' × Fin nz') ⊕ (Fin nx' × Fin ny' × Fin nz') ⊕
        (Fin nx' × Fin ny' × Fin nz')) ⊕
      ((Fin mx' × Fin my' × Fin nz') ⊕ (Fin nx' × Fin my' × Fin mz') ⊕
        (Fin mx' × Fin ny' × Fin mz')) where
  toFun | .vx p => .inl (.inl p) | .vy p => .inl (.inr (.inl p)) | .vz p => .inl (.inr (.inr p))
        | .sxx p => .inr (.inl (.inl p)) | .syy p => .inr (.inl (.inr (.inl p)))
        | .szz p => .inr (.inl (.inr (.inr p))) | .sxy p => .inr (.inr (.inl p))
        | .syz p => .inr (.inr (.inr (.inl p))) | .sxz p => .inr (.inr (.inr (.inr p)))
  invFun | .inl (.inl p) => .vx p | .inl (.inr (.inl p)) => .vy p | .inl (.inr (.inr p)) => .vz p
         | .inr (.inl (.inl p)) => .sxx p | .inr (.inl (.inr (.inl p))) => .syy p
         | .inr (.inl (.inr (.inr p))) => .szz p | .inr (.inr (.inl p)) => .sxy p
         | .inr (.inr (.inr (.inl p))) => .syz p | .inr (.inr (.inr (.inr p))) => .sxz p
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (p | p | p) | (p | p | p) | (p | p | p) <;> rfl

private instance instFintypeLayerSubgridIndex (nx' mx' ny' my' nz' mz' : ℕ) :
    Fintype (LayerSubgridIndex nx' mx' ny' my' nz' mz') :=
  Fintype.ofEquiv _ (layerSubgridSumEquiv nx' mx' ny' my' nz' mz').symm

/-- Explicit `ℝ`-linear equivalence flattening a single-layer `StaggeredWaveField` to a finite
real coordinate vector indexed by `LayerSubgridIndex`. -/
def staggeredWaveFieldEquivPi (nx' mx' ny' my' nz' mz' : ℕ) :
    StaggeredWaveField nx' mx' ny' my' nz' mz' ≃ₗ[ℝ]
      (LayerSubgridIndex nx' mx' ny' my' nz' mz' → ℝ) where
  toFun U | .vx p => U.vx p | .vy p => U.vy p | .vz p => U.vz p | .sxx p => U.sxx p
          | .syy p => U.syy p | .szz p => U.szz p | .sxy p => U.sxy p | .syz p => U.syz p
          | .sxz p => U.sxz p
  invFun v :=
    { vx := fun p ↦ v (.vx p), vy := fun p ↦ v (.vy p), vz := fun p ↦ v (.vz p)
      sxx := fun p ↦ v (.sxx p), syy := fun p ↦ v (.syy p), szz := fun p ↦ v (.szz p)
      sxy := fun p ↦ v (.sxy p), syz := fun p ↦ v (.syz p), sxz := fun p ↦ v (.sxz p) }
  map_add' _ _ := funext fun idx ↦ by cases idx <;> rfl
  map_smul' _ _ := funext fun idx ↦ by cases idx <;> rfl
  left_inv _ := by ext p <;> rfl
  right_inv _ := funext fun idx ↦ by cases idx <;> rfl

/-- Explicit `ℝ`-linear equivalence flattening a multi-layer `LayeredWaveField` to a finite real
coordinate vector over the disjoint union of all layer sub-grids. -/
def layeredWaveFieldEquivPi (nx mx ny my nz mz : Fin (nL + 1) → ℕ) :
    LayeredWaveField nx mx ny my nz mz ≃ₗ[ℝ]
      ((Σ k : Fin (nL + 1), LayerSubgridIndex (nx k) (mx k) (ny k) (my k) (nz k) (mz k)) → ℝ) where
  toFun U idx := staggeredWaveFieldEquivPi _ _ _ _ _ _ (U idx.1) idx.2
  invFun v k := (staggeredWaveFieldEquivPi _ _ _ _ _ _).symm fun idx ↦ v ⟨k, idx⟩
  map_add' _ _ := funext fun ⟨_, idx⟩ ↦ by cases idx <;> rfl
  map_smul' _ _ := funext fun ⟨_, idx⟩ ↦ by cases idx <;> rfl
  left_inv _ := funext fun _ ↦ by ext p <;> rfl
  right_inv _ := funext fun ⟨_, idx⟩ ↦ by cases idx <;> rfl

private lemma hasDerivAt_exp_smul_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (u₀ : ι → ℝ) (t : ℝ) (idx : ι) :
    open scoped Matrix.Norms.Operator in
    HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A) *ᵥ u₀) idx)
      ((A *ᵥ (NormedSpace.exp (t • A) *ᵥ u₀)) idx) t := by
  open scoped Matrix.Norms.Operator in
  have hExp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
      (A * NormedSpace.exp (t • A)) t := hasDerivAt_exp_smul_const' A t
  have hij : ∀ j : ι, HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) idx j * u₀ j)
      ((A * NormedSpace.exp (t • A)) idx j * u₀ j) t := fun j ↦
    ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hExp idx)) j).mul_const (u₀ j)
  rw [Matrix.mulVec_mulVec]
  simpa only [Matrix.mulVec, dotProduct] using
    HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hij j

/-- Global smooth well-posedness and energy conservation for an arbitrary `(nL + 1)`-layer 3D
nonconforming staggered-grid elastic wave semi-discretization. -/
theorem exists_unique_layeredElasticTrajectory {G : LayeredGrid3DOps nx mx ny my nz mz}
    (hx : ∀ k, (G k).ox.IsPeriodic) (hy : ∀ k, (G k).oy.IsPeriodic) (hz : ∀ k, (G k).oz.IsSBP)
    {P : LayeredMedium3D nx mx ny my nz mz} (hP : ∀ k, (P k).IsPhysical)
    {T : LayeredInterfaceTransfers nx mx ny my}
    (hCompat : ∀ i : Fin nL, (T i).IsCompatible1D
      (G i.succ).ox.aN (G i.succ).ox.aM (G i.succ).oy.aN (G i.succ).oy.aM
      (G i.castSucc).ox.aN (G i.castSucc).ox.aM (G i.castSucc).oy.aN (G i.castSucc).oy.aM)
    (U₀ : LayeredWaveField nx mx ny my nz mz) :
    ∃ U U' : ℝ → LayeredWaveField nx mx ny my nz mz,
      U 0 = U₀ ∧ (∀ t, HasLayeredWaveDerivAt U (U' t) t) ∧
      (∀ t k, IsElasticODEStep (G k) (P k) (U t k)
        (layeredZDerivApprox G T (U t) k) (U' t k)) ∧
      (∀ t, totalLayeredEnergy3D G P (U t) = totalLayeredEnergy3D G P U₀) ∧
      (U₀ ≠ 0 → ∀ t, 0 < totalLayeredEnergy3D G P (U t)) ∧
      (∀ V V' : ℝ → LayeredWaveField nx mx ny my nz mz,
        V 0 = U₀ → (∀ t, HasLayeredWaveDerivAt V (V' t) t) →
        (∀ t k, IsElasticODEStep (G k) (P k) (V t k)
          (layeredZDerivApprox G T (V t) k) (V' t k)) →
        ∀ t, V t = U t) := by
  open scoped Matrix.Norms.Operator in
  have hG : ∀ k, (G k).IsSBP := fun k ↦ ⟨(hx k).isSBP, (hy k).isSBP, hz k⟩
  let e := layeredWaveFieldEquivPi nx mx ny my nz mz
  let Llin := e.toLinearMap.comp ((layeredEvolutionLinearMap G P T).comp e.symm.toLinearMap)
  let A := Matrix.toLin'.symm Llin
  let v : ℝ → _ := fun t ↦ NormedSpace.exp (t • A) *ᵥ e U₀
  let U : ℝ → LayeredWaveField nx mx ny my nz mz := fun t ↦ e.symm (v t)
  let U' : ℝ → LayeredWaveField nx mx ny my nz mz := fun t ↦ layeredEvolutionLinearMap G P T (U t)
  have hA_mul : ∀ w, A *ᵥ w = Llin w := fun w ↦ by
    rw [← Matrix.toLin'_apply]
    exact congrFun (congrArg DFunLike.coe (Matrix.toLin'.apply_symm_apply Llin)) w
  have hU0 : U 0 = U₀ := by
    change e.symm (NormedSpace.exp ((0 : ℝ) • A) *ᵥ e U₀) = U₀
    rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, e.symm_apply_apply]
  have hDeriv : ∀ t, HasLayeredWaveDerivAt U (U' t) t := fun t k ↦ by
    have hd : ∀ idx, HasDerivAt (fun s ↦ v s idx) (e (U' t) idx) t := fun idx ↦ by
      rw [show e (U' t) idx = (A *ᵥ v t) idx from by rw [hA_mul]; rfl]
      exact hasDerivAt_exp_smul_mulVec_apply A (e U₀) t idx
    exact ⟨fun p ↦ hd ⟨k, .vx p⟩, fun p ↦ hd ⟨k, .vy p⟩, fun p ↦ hd ⟨k, .vz p⟩,
      fun p ↦ hd ⟨k, .sxx p⟩, fun p ↦ hd ⟨k, .syy p⟩, fun p ↦ hd ⟨k, .szz p⟩,
      fun p ↦ hd ⟨k, .sxy p⟩, fun p ↦ hd ⟨k, .syz p⟩, fun p ↦ hd ⟨k, .sxz p⟩⟩
  have hODE : ∀ t k, IsElasticODEStep (G k) (P k) (U t k)
      (layeredZDerivApprox G T (U t) k) (U' t k) := fun t k ↦
    (isElasticODEStep_iff_eq_stiffnessStepField (hG k) (hP k) _ _ _).mpr rfl
  have hCons : ∀ t, totalLayeredEnergy3D G P (U t) = totalLayeredEnergy3D G P U₀ := fun t ↦ by
    rw [totalLayeredEnergy3D_eq hx hy hz P hCompat hDeriv hODE t 0, hU0]
  have hPos : U₀ ≠ 0 → ∀ t, 0 < totalLayeredEnergy3D G P (U t) := fun hne t ↦ by
    rw [hCons t]
    exact lt_of_le_of_ne (totalLayeredEnergy3D_nonneg hG hP U₀)
      (Ne.symm (mt (totalLayeredEnergy3D_eq_zero_iff hG hP U₀).mp hne))
  refine ⟨U, U', hU0, hDeriv, hODE, hCons, hPos, fun V V' hV0 hVDeriv hVODE t ↦ ?_⟩
  let W : ℝ → LayeredWaveField nx mx ny my nz mz := fun s ↦ V s - U s
  let W' : ℝ → LayeredWaveField nx mx ny my nz mz := fun s ↦ V' s - U' s
  have hWDeriv : ∀ s, HasLayeredWaveDerivAt W (W' s) s := fun s k ↦ by
    obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := hVDeriv s k
    obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9⟩ := hDeriv s k
    exact ⟨fun p ↦ (v1 p).sub (u1 p), fun p ↦ (v2 p).sub (u2 p), fun p ↦ (v3 p).sub (u3 p),
      fun p ↦ (v4 p).sub (u4 p), fun p ↦ (v5 p).sub (u5 p), fun p ↦ (v6 p).sub (u6 p),
      fun p ↦ (v7 p).sub (u7 p), fun p ↦ (v8 p).sub (u8 p), fun p ↦ (v9 p).sub (u9 p)⟩
  have hWODE : ∀ s k, IsElasticODEStep (G k) (P k) (W s k)
      (layeredZDerivApprox G T (W s) k) (W' s k) := fun s k ↦ by
    have hVeq : V' s = layeredEvolutionLinearMap G P T (V s) := funext fun j ↦
      (isElasticODEStep_iff_eq_stiffnessStepField (hG j) (hP j) _ _ _).mp (hVODE s j)
    refine (isElasticODEStep_iff_eq_stiffnessStepField (hG k) (hP k) _ _ _).mpr ?_
    change V' s k - U' s k = layeredEvolutionLinearMap G P T (V s - U s) k
    rw [map_sub, ← hVeq]; rfl
  have hE0 : totalLayeredEnergy3D G P (W t) = 0 := by
    rw [totalLayeredEnergy3D_eq hx hy hz P hCompat hWDeriv hWODE t 0,
      show W 0 = 0 from sub_eq_zero.mpr (hV0.trans hU0.symm),
      (totalLayeredEnergy3D_eq_zero_iff hG hP 0).mpr rfl]
  exact sub_eq_zero.mp ((totalLayeredEnergy3D_eq_zero_iff hG hP (W t)).mp hE0)

end GlobalODEFlow

/-! ### 3. Section 3.1 Four-Layer Homogeneous Benchmark (Table 1) -/

section Table1Benchmark

private lemma periodicGaoGrid3D_isCompatible1D {nP nM nzP nzM : ℕ} {dP dM : ℝ}
    {B : InterfaceTransfer1DPair nP nP nP nP nM nM nM nM}
    (h : B.IsCompatible1D (fun _ ↦ dP) (fun _ ↦ dP) (fun _ ↦ dP) (fun _ ↦ dP)
      (fun _ ↦ dM) (fun _ ↦ dM) (fun _ ↦ dM) (fun _ ↦ dM)) :
    B.IsCompatible1D
      (periodicGaoGrid3D nP nP nzP dP dP dP).ox.aN (periodicGaoGrid3D nP nP nzP dP dP dP).ox.aM
      (periodicGaoGrid3D nP nP nzP dP dP dP).oy.aN (periodicGaoGrid3D nP nP nzP dP dP dP).oy.aM
      (periodicGaoGrid3D nM nM nzM dM dM dM).ox.aN (periodicGaoGrid3D nM nM nzM dM dM dM).ox.aM
      (periodicGaoGrid3D nM nM nzM dM dM dM).oy.aN
      (periodicGaoGrid3D nM nM nzM dM dM dM).oy.aM := by
  have hPN : (periodicGaoGrid3D nP nP nzP dP dP dP).ox.aN = fun _ ↦ dP :=
    funext (periodicLevanderAN_apply nP dP)
  have hPM : (periodicGaoGrid3D nP nP nzP dP dP dP).ox.aM = fun _ ↦ dP :=
    funext (periodicLevanderAM_apply nP dP)
  have hMN : (periodicGaoGrid3D nM nM nzM dM dM dM).ox.aN = fun _ ↦ dM :=
    funext (periodicLevanderAN_apply nM dM)
  have hMM : (periodicGaoGrid3D nM nM nzM dM dM dM).ox.aM = fun _ ↦ dM :=
    funext (periodicLevanderAM_apply nM dM)
  rw [hPN, hPM, hMN, hMM]; exact h

/-- Lateral periodic grid counts `[120, 360, 540, 1080]` (bottom-to-top) on the Table 1 domain. -/
def table1FourLayerNx : Fin 4 → ℕ
  | ⟨0, _⟩ => 120 | ⟨1, _⟩ => 360 | ⟨2, _⟩ => 540 | ⟨3, _⟩ => 1080

/-- Vertical primal grid counts `[31, 91, 136, 271]` (`270 m` per layer) for Table 1. -/
def table1FourLayerNz : Fin 4 → ℕ
  | ⟨0, _⟩ => 31 | ⟨1, _⟩ => 91 | ⟨2, _⟩ => 136 | ⟨3, _⟩ => 271

/-- Isotropic grid spacings `[9, 3, 2, 1]` m (bottom-to-top) of the Table 1 four-layer stack. -/
def table1FourLayerDx : Fin 4 → ℝ
  | ⟨0, _⟩ => 9 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 1

/-- Wavefield type of the Table 1 four-layer `1080 m × 1080 m × 1080 m` benchmark stack. -/
abbrev Table1WaveField : Type :=
  LayeredWaveField table1FourLayerNx table1FourLayerNx table1FourLayerNx table1FourLayerNx
    table1FourLayerNz (fun k ↦ table1FourLayerNz k - 1)

/-- Agreement between `table1FourLayerDx` and `layerGridSpacing` on Table 1 under reversal. -/
theorem table1FourLayerDx_eq_layerGridSpacing (k : Fin 4) :
    table1FourLayerDx k = layerGridSpacing table1Cs table1MaxFreq table1NPpw (Fin.rev k) := by
  rw [table1_layerGridSpacing.1]; fin_cases k <;> norm_num [table1FourLayerDx, Fin.rev]

/-- Exact `1080 m × 1080 m × 270 m` layer extents and `8 ≤ nz k` admissibility for Table 1. -/
theorem table1FourLayer_domainExtent (k : Fin 4) :
    (table1FourLayerNx k : ℝ) * table1FourLayerDx k = 1080 ∧
      ((table1FourLayerNz k - 1 : ℕ) : ℝ) * table1FourLayerDx k = 270 ∧
      8 ≤ table1FourLayerNz k := by
  fin_cases k <;> norm_num [table1FourLayerNx, table1FourLayerNz, table1FourLayerDx]

/-- 3D staggered operator stack for the Table 1 four-layer benchmark. -/
noncomputable def table1FourLayerGrid :
    LayeredGrid3DOps table1FourLayerNx table1FourLayerNx table1FourLayerNx table1FourLayerNx
      table1FourLayerNz (fun k ↦ table1FourLayerNz k - 1) :=
  fun k ↦ periodicGaoGrid3D (table1FourLayerNx k) (table1FourLayerNx k) (table1FourLayerNz k)
    (table1FourLayerDx k) (table1FourLayerDx k) (table1FourLayerDx k)

/-- Homogeneous isotropic elastic media of Table 1 (`μ = ρ c_s²`, `λ = ρ (c_p² - 2 c_s²)`). -/
noncomputable def table1FourLayerMedium :
    LayeredMedium3D table1FourLayerNx table1FourLayerNx table1FourLayerNx table1FourLayerNx
      table1FourLayerNz (fun k ↦ table1FourLayerNz k - 1) := fun k ↦
  let r := table1Rho (Fin.rev k); let cs := table1Cs (Fin.rev k); let cp := table1Cp (Fin.rev k)
  homogeneousMedium3D r (r * (cp ^ 2 - 2 * cs ^ 2)) (r * cs ^ 2)

/-- Nonconforming 2D interface transfers (`1:3`, `2:3`, `1:2`) across the three Table 1 interfaces.
-/
noncomputable def table1FourLayerTransfers :
    LayeredInterfaceTransfers table1FourLayerNx table1FourLayerNx
      table1FourLayerNx table1FourLayerNx
  | ⟨0, _⟩ => periodicInterfaceTransfer13 120 120
  | ⟨1, _⟩ => periodicInterfaceTransfer23 180 180
  | ⟨2, _⟩ => periodicInterfaceTransfer12 540 540

/-- Physical admissibility (`IsPhysical`) of all four homogeneous Table 1 layers. -/
theorem table1FourLayerMedium_isPhysical (k : Fin 4) : (table1FourLayerMedium k).IsPhysical := by
  have hadm := table1_physical_admissibility (Fin.rev k)
  have hlame := lame_pos_of_waveSpeeds hadm.2.2 hadm.1 (table1_two_mul_cs_sq_lt_cp_sq (Fin.rev k))
  exact ⟨fun _ ↦ hadm.2.2, fun _ ↦ hadm.2.2, fun _ ↦ hadm.2.2, fun _ ↦ hlame,
    fun _ ↦ hlame.1, fun _ ↦ hlame.1, fun _ ↦ hlame.1⟩

/-- Joint 1D/2D norm-compatibility across all three Table 1 nonconforming interfaces. -/
theorem table1FourLayerTransfers_isCompatible (i : Fin 3) :
    (table1FourLayerTransfers i).IsCompatible1D
      (table1FourLayerGrid i.succ).ox.aN (table1FourLayerGrid i.succ).ox.aM
      (table1FourLayerGrid i.succ).oy.aN (table1FourLayerGrid i.succ).oy.aM
      (table1FourLayerGrid i.castSucc).ox.aN (table1FourLayerGrid i.castSucc).ox.aM
      (table1FourLayerGrid i.castSucc).oy.aN (table1FourLayerGrid i.castSucc).oy.aM := by
  match i with
  | ⟨0, _⟩ =>
      have h := isCompatible1D_periodicInterfaceTransfer13 (Kx := 120) (Ky := 120)
        (hx := 3) (hy := 3) (by norm_num) (by norm_num)
      rw [show (fun _ : Fin (3 * 120) ↦ (1 : ℝ) * 3) = fun _ ↦ 3 from funext fun _ ↦ by norm_num,
        show (fun _ : Fin (1 * 120) ↦ (3 : ℝ) * 3) = fun _ ↦ 9 from funext fun _ ↦ by norm_num] at h
      exact periodicGaoGrid3D_isCompatible1D (nzP := 91) (nzM := 31) h
  | ⟨1, _⟩ =>
      have h := isCompatible1D_periodicInterfaceTransfer23 (Kx := 180) (Ky := 180)
        (hx := 1) (hy := 1) (by norm_num) (by norm_num)
      rw [show (fun _ : Fin (3 * 180) ↦ (2 : ℝ) * 1) = fun _ ↦ 2 from funext fun _ ↦ by norm_num,
        show (fun _ : Fin (2 * 180) ↦ (3 : ℝ) * 1) = fun _ ↦ 3 from funext fun _ ↦ by norm_num] at h
      exact periodicGaoGrid3D_isCompatible1D (nzP := 136) (nzM := 91) h
  | ⟨2, _⟩ =>
      have h := isCompatible1D_periodicInterfaceTransfer12 (Kx := 540) (Ky := 540)
        (hx := 1) (hy := 1) (by norm_num) (by norm_num)
      rw [show (fun _ : Fin (2 * 540) ↦ (1 : ℝ) * 1) = fun _ ↦ 1 from funext fun _ ↦ by norm_num,
        show (fun _ : Fin (1 * 540) ↦ (2 : ℝ) * 1) = fun _ ↦ 2 from funext fun _ ↦ by norm_num] at h
      exact periodicGaoGrid3D_isCompatible1D (nzP := 271) (nzM := 136) h

/-- Section 3.1 four-layer homogeneous benchmark well-posedness and exact energy conservation on
the `1080 m × 1080 m × 1080 m` Table 1 four-layer grid. -/
theorem table1_fourLayer_wellPosed_and_conservative (U₀ : Table1WaveField) :
    ∃ U U' : ℝ → Table1WaveField,
      U 0 = U₀ ∧ (∀ t, HasLayeredWaveDerivAt U (U' t) t) ∧
      (∀ t k, IsElasticODEStep (table1FourLayerGrid k) (table1FourLayerMedium k) (U t k)
        (layeredZDerivApprox table1FourLayerGrid table1FourLayerTransfers (U t) k) (U' t k)) ∧
      (∀ t, totalLayeredEnergy3D table1FourLayerGrid table1FourLayerMedium (U t) =
        totalLayeredEnergy3D table1FourLayerGrid table1FourLayerMedium U₀) ∧
      (U₀ ≠ 0 → ∀ t, 0 < totalLayeredEnergy3D table1FourLayerGrid table1FourLayerMedium (U t)) ∧
      (∀ V V' : ℝ → Table1WaveField, V 0 = U₀ → (∀ t, HasLayeredWaveDerivAt V (V' t) t) →
        (∀ t k, IsElasticODEStep (table1FourLayerGrid k) (table1FourLayerMedium k) (V t k)
          (layeredZDerivApprox table1FourLayerGrid table1FourLayerTransfers (V t) k) (V' t k)) →
        ∀ t, V t = U t) := by
  have hdx : ∀ k : Fin 4, 0 < table1FourLayerDx k := fun k ↦ by
    fin_cases k <;> norm_num [table1FourLayerDx]
  exact exists_unique_layeredElasticTrajectory
    (fun k ↦ isPeriodic_periodicLevanderDir1D (hdx k))
    (fun k ↦ isPeriodic_periodicLevanderDir1D (hdx k))
    (fun k ↦ isSBP_gaoStaggeredDir1D (table1FourLayer_domainExtent k).2.2 (hdx k))
    table1FourLayerMedium_isPhysical table1FourLayerTransfers_isCompatible U₀

end Table1Benchmark

/-! ### 4. Section 3.2 Three-Layer Heterogeneous Overthrust Benchmark (Table 3) -/

section OverthrustBenchmark

/-- Lateral periodic grid counts `[800, 1600, 3200]` (bottom-to-top) on the overthrust domain. -/
def overthrustThreeLayerNx : Fin 3 → ℕ
  | ⟨0, _⟩ => 800 | ⟨1, _⟩ => 1600 | ⟨2, _⟩ => 3200

/-- Vertical primal grid counts `[61, 121, 241]` (`600 m` per layer) for the overthrust stack. -/
def overthrustThreeLayerNz : Fin 3 → ℕ
  | ⟨0, _⟩ => 61 | ⟨1, _⟩ => 121 | ⟨2, _⟩ => 241

/-- Prescribed layer grid spacings `[10, 5, 2.5]` m (bottom-to-top) of the overthrust stack. -/
noncomputable def overthrustThreeLayerDx : Fin 3 → ℝ
  | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 5 / 2

/-- Wavefield type of the three-layer `8000 m × 8000 m × 1800 m` overthrust benchmark stack. -/
abbrev OverthrustWaveField : Type :=
  LayeredWaveField overthrustThreeLayerNx overthrustThreeLayerNx overthrustThreeLayerNx
    overthrustThreeLayerNx overthrustThreeLayerNz (fun k ↦ overthrustThreeLayerNz k - 1)

/-- Agreement between `overthrustThreeLayerDx` and `overthrustDx` under vertical reversal. -/
theorem overthrustThreeLayerDx_eq_overthrustDx (k : Fin 3) :
    overthrustThreeLayerDx k = overthrustDx (Fin.rev k) := by
  rw [overthrustDx_def]; fin_cases k <;> norm_num [overthrustThreeLayerDx, Fin.rev]

/-- Exact `8000 m × 8000 m × 600 m` layer extents and `8 ≤ nz k` admissibility for overthrust. -/
theorem overthrustThreeLayer_domainExtent (k : Fin 3) :
    (overthrustThreeLayerNx k : ℝ) * overthrustThreeLayerDx k = 8000 ∧
      ((overthrustThreeLayerNz k - 1 : ℕ) : ℝ) * overthrustThreeLayerDx k = 600 ∧
      8 ≤ overthrustThreeLayerNz k := by
  fin_cases k <;> norm_num [overthrustThreeLayerNx, overthrustThreeLayerNz, overthrustThreeLayerDx]

/-- 3D staggered operator stack for the three-layer overthrust benchmark. -/
noncomputable def overthrustThreeLayerGrid :
    LayeredGrid3DOps overthrustThreeLayerNx overthrustThreeLayerNx overthrustThreeLayerNx
      overthrustThreeLayerNx overthrustThreeLayerNz (fun k ↦ overthrustThreeLayerNz k - 1) :=
  fun k ↦ periodicGaoGrid3D (overthrustThreeLayerNx k) (overthrustThreeLayerNx k)
    (overthrustThreeLayerNz k)
    (overthrustThreeLayerDx k) (overthrustThreeLayerDx k) (overthrustThreeLayerDx k)

/-- Nonconforming 2D `1:2` interface transfers across both overthrust interfaces. -/
noncomputable def overthrustThreeLayerTransfers :
    LayeredInterfaceTransfers overthrustThreeLayerNx overthrustThreeLayerNx
      overthrustThreeLayerNx overthrustThreeLayerNx
  | ⟨0, _⟩ => periodicInterfaceTransfer12 800 800
  | ⟨1, _⟩ => periodicInterfaceTransfer12 1600 1600

/-- Joint 1D/2D norm-compatibility across both `1:2` overthrust interfaces. -/
theorem overthrustThreeLayerTransfers_isCompatible (i : Fin 2) :
    (overthrustThreeLayerTransfers i).IsCompatible1D
      (overthrustThreeLayerGrid i.succ).ox.aN (overthrustThreeLayerGrid i.succ).ox.aM
      (overthrustThreeLayerGrid i.succ).oy.aN (overthrustThreeLayerGrid i.succ).oy.aM
      (overthrustThreeLayerGrid i.castSucc).ox.aN (overthrustThreeLayerGrid i.castSucc).ox.aM
      (overthrustThreeLayerGrid i.castSucc).oy.aN (overthrustThreeLayerGrid i.castSucc).oy.aM := by
  match i with
  | ⟨0, _⟩ =>
      have h := isCompatible1D_periodicInterfaceTransfer12 (Kx := 800) (Ky := 800)
        (hx := 5) (hy := 5) (by norm_num) (by norm_num)
      rw [show (fun _ : Fin (2 * 800) ↦ (1 : ℝ) * 5) = fun _ ↦ 5 from funext fun _ ↦ by norm_num,
        show (fun _ : Fin (1 * 800) ↦ (2 : ℝ) * 5) = fun _ ↦ 10 from funext fun _ ↦ by norm_num]
        at h
      exact periodicGaoGrid3D_isCompatible1D (nzP := 121) (nzM := 61) h
  | ⟨1, _⟩ =>
      have h := isCompatible1D_periodicInterfaceTransfer12 (Kx := 1600) (Ky := 1600)
        (hx := 5 / 2) (hy := 5 / 2) (by norm_num) (by norm_num)
      rw [show (fun _ : Fin (2 * 1600) ↦ (1 : ℝ) * (5 / 2)) = fun _ ↦ 5 / 2 from
          funext fun _ ↦ by norm_num,
        show (fun _ : Fin (1 * 1600) ↦ (2 : ℝ) * (5 / 2)) = fun _ ↦ 5 from
          funext fun _ ↦ by norm_num] at h
      exact periodicGaoGrid3D_isCompatible1D (nzP := 241) (nzM := 121) h

/-- Synthesized linear overthrust density `ρ(z) = 2700 - (7 / 18) * z` (`2700` at bottom
`z = 0` to `2000` at top `z = 1800`). -/
noncomputable def overthrustDensity (z : ℝ) : ℝ := 2700 - (7 / 18 : ℝ) * z

/-- Unfolding identity for `overthrustDensity`. -/
theorem overthrustDensity_def (z : ℝ) : overthrustDensity z = 2700 - (7 / 18 : ℝ) * z := by rfl

/-- Synthesized linear overthrust ratio `c_p / c_s = 3 / 2 + z / 600` (`1.5` at bottom `z = 0`
to `4.5` at top `z = 1800`). -/
noncomputable def overthrustCpCsRatio (z : ℝ) : ℝ := 3 / 2 + z / 600

/-- Unfolding identity for `overthrustCpCsRatio`. -/
theorem overthrustCpCsRatio_def (z : ℝ) : overthrustCpCsRatio z = 3 / 2 + z / 600 := by rfl

/-- Endpoint values and bounds `[2000, 2700]` for `overthrustDensity` on `[0, 1800]`. -/
theorem overthrustDensity_bounds {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1800) :
    overthrustDensity 0 = 2700 ∧ overthrustDensity 1800 = 2000 ∧
      2000 ≤ overthrustDensity z ∧ overthrustDensity z ≤ 2700 := by
  simp only [overthrustDensity_def]; exact ⟨by norm_num, by norm_num, by linarith, by linarith⟩

/-- Endpoint values and `c_p / c_s ∈ [3/2, 9/2]` bounds for `overthrustCpCsRatio` on `[0, 1800]`.
-/
theorem overthrustCpCsRatio_bounds {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1800) :
    overthrustCpCsRatio 0 = 3 / 2 ∧ overthrustCpCsRatio 1800 = 9 / 2 ∧
      3 / 2 ≤ overthrustCpCsRatio z ∧ overthrustCpCsRatio z ≤ 9 / 2 := by
  simp only [overthrustCpCsRatio_def]; exact ⟨by norm_num, by norm_num, by linarith, by linarith⟩

private noncomputable def overthrustCoordN (k : Fin 3) (i : ℕ) : ℝ :=
  (i : ℝ) * overthrustThreeLayerDx k

private noncomputable def overthrustCoordM (k : Fin 3) (j : ℕ) : ℝ :=
  ((j : ℝ) + 1 / 2) * overthrustThreeLayerDx k

private noncomputable def overthrustElevN (k : Fin 3) (i : ℕ) : ℝ :=
  (k.1 : ℝ) * 600 + (i : ℝ) * overthrustThreeLayerDx k

private noncomputable def overthrustElevM (k : Fin 3) (j : ℕ) : ℝ :=
  (k.1 : ℝ) * 600 + ((j : ℝ) + 1 / 2) * overthrustThreeLayerDx k

private lemma overthrustCoordN_bounds (k : Fin 3) (i : Fin (overthrustThreeLayerNx k)) :
    0 ≤ overthrustCoordN k i.1 ∧ overthrustCoordN k i.1 ≤ 8000 := by
  have h0 : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
  have hi : (i.1 : ℝ) ≤ overthrustThreeLayerNx k := Nat.cast_le.mpr i.2.le
  fin_cases k <;>
    { dsimp only [overthrustCoordN, overthrustThreeLayerNx, overthrustThreeLayerDx] at hi ⊢
      push_cast at hi; constructor <;> linarith }

private lemma overthrustCoordM_bounds (k : Fin 3) (j : Fin (overthrustThreeLayerNx k)) :
    0 ≤ overthrustCoordM k j.1 ∧ overthrustCoordM k j.1 ≤ 8000 := by
  have h0 : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
  have hj : (j.1 : ℝ) + 1 ≤ overthrustThreeLayerNx k := by exact_mod_cast j.2
  fin_cases k <;>
    { simp only [overthrustCoordM, overthrustThreeLayerNx, overthrustThreeLayerDx] at hj ⊢
      norm_num at hj ⊢; constructor <;> linarith }

private lemma overthrustElevN_bounds (k : Fin 3) (i : Fin (overthrustThreeLayerNz k)) :
    0 ≤ overthrustElevN k i.1 ∧ overthrustElevN k i.1 ≤ 1800 := by
  have h0 : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
  have hi : (i.1 : ℝ) ≤ (overthrustThreeLayerNz k - 1 : ℕ) :=
    Nat.cast_le.mpr (Nat.le_sub_one_of_lt i.2)
  fin_cases k <;>
    { dsimp only [overthrustElevN, overthrustThreeLayerNz, overthrustThreeLayerDx] at hi ⊢
      push_cast at hi ⊢; constructor <;> linarith }

private lemma overthrustElevM_bounds (k : Fin 3) (j : Fin (overthrustThreeLayerNz k - 1)) :
    0 ≤ overthrustElevM k j.1 ∧ overthrustElevM k j.1 ≤ 1800 := by
  have h0 : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
  have hj : (j.1 : ℝ) + 1 ≤ (overthrustThreeLayerNz k - 1 : ℕ) := by exact_mod_cast j.2
  fin_cases k <;>
    { simp only [overthrustElevM, overthrustThreeLayerNz, overthrustThreeLayerDx] at hj ⊢
      norm_num at hj ⊢; constructor <;> linarith }

/-- Heterogeneous three-layer overthrust elastic medium synthesized from any 3D compressional
wave-speed field `cp : ℝ × ℝ × ℝ → ℝ` via `overthrustDensity` and `overthrustCpCsRatio`. -/
noncomputable def overthrustThreeLayerMedium (cp : ℝ × ℝ × ℝ → ℝ) :
    LayeredMedium3D overthrustThreeLayerNx overthrustThreeLayerNx overthrustThreeLayerNx
      overthrustThreeLayerNx overthrustThreeLayerNz (fun k ↦ overthrustThreeLayerNz k - 1) :=
  fun k ↦
    { rhoVx := fun p ↦ overthrustDensity (overthrustElevN k p.2.2.1)
      rhoVy := fun p ↦ overthrustDensity (overthrustElevN k p.2.2.1)
      rhoVz := fun p ↦ overthrustDensity (overthrustElevM k p.2.2.1)
      lamN := fun p ↦
        let z := overthrustElevN k p.2.2.1
        let c := cp (overthrustCoordN k p.1.1, overthrustCoordN k p.2.1.1, z)
        overthrustDensity z * (c ^ 2 - 2 * (c / overthrustCpCsRatio z) ^ 2)
      muN := fun p ↦
        let z := overthrustElevN k p.2.2.1
        overthrustDensity z *
          (cp (overthrustCoordN k p.1.1, overthrustCoordN k p.2.1.1, z) /
            overthrustCpCsRatio z) ^ 2
      muXY := fun p ↦
        let z := overthrustElevN k p.2.2.1
        overthrustDensity z *
          (cp (overthrustCoordM k p.1.1, overthrustCoordM k p.2.1.1, z) /
            overthrustCpCsRatio z) ^ 2
      muYZ := fun p ↦
        let z := overthrustElevM k p.2.2.1
        overthrustDensity z *
          (cp (overthrustCoordN k p.1.1, overthrustCoordM k p.2.1.1, z) /
            overthrustCpCsRatio z) ^ 2
      muXZ := fun p ↦
        let z := overthrustElevM k p.2.2.1
        overthrustDensity z *
          (cp (overthrustCoordM k p.1.1, overthrustCoordN k p.2.1.1, z) /
            overthrustCpCsRatio z) ^ 2 }

private lemma overthrust_pointwise_lame_pos {c z : ℝ} (hc : 0 < c) (hz0 : 0 ≤ z) (hz1 : z ≤ 1800) :
    0 < overthrustDensity z * (c / overthrustCpCsRatio z) ^ 2 ∧
      0 < 3 * (overthrustDensity z * (c ^ 2 - 2 * (c / overthrustCpCsRatio z) ^ 2)) +
        2 * (overthrustDensity z * (c / overthrustCpCsRatio z) ^ 2) := by
  have hρ : 0 < overthrustDensity z := by linarith [(overthrustDensity_bounds hz0 hz1).2.2.1]
  have hr : 3 / 2 ≤ overthrustCpCsRatio z := (overthrustCpCsRatio_bounds hz0 hz1).2.2.1
  have hrpos : 0 < overthrustCpCsRatio z := by linarith
  have hsq : 2 < overthrustCpCsRatio z ^ 2 := by nlinarith
  have hcp : 2 * (c / overthrustCpCsRatio z) ^ 2 < c ^ 2 := by
    rw [div_pow, mul_div_assoc', div_lt_iff₀ (sq_pos_of_pos hrpos)]
    nlinarith [sq_pos_of_pos hc, hsq]
  exact lame_pos_of_waveSpeeds hρ (div_pos hc hrpos) hcp

/-- Pointwise physical admissibility (`IsPhysical`) of `overthrustThreeLayerMedium cp` for every
compressional speed field `cp` strictly positive on `[0, 8000]² × [0, 1800]`. -/
theorem overthrustThreeLayerMedium_isPhysical {cp : ℝ × ℝ × ℝ → ℝ}
    (hcp : ∀ x y z, 0 ≤ x → x ≤ 8000 → 0 ≤ y → y ≤ 8000 → 0 ≤ z → z ≤ 1800 → 0 < cp (x, y, z))
    (k : Fin 3) : (overthrustThreeLayerMedium cp k).IsPhysical := by
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · have hz := overthrustElevN_bounds k p.2.2
    change 0 < overthrustDensity _; linarith [(overthrustDensity_bounds hz.1 hz.2).2.2.1]
  · have hz := overthrustElevN_bounds k p.2.2
    change 0 < overthrustDensity _; linarith [(overthrustDensity_bounds hz.1 hz.2).2.2.1]
  · have hz := overthrustElevM_bounds k p.2.2
    change 0 < overthrustDensity _; linarith [(overthrustDensity_bounds hz.1 hz.2).2.2.1]
  · have hx := overthrustCoordN_bounds k p.1; have hy := overthrustCoordN_bounds k p.2.1
    have hz := overthrustElevN_bounds k p.2.2
    exact overthrust_pointwise_lame_pos (hcp _ _ _ hx.1 hx.2 hy.1 hy.2 hz.1 hz.2) hz.1 hz.2
  · have hx := overthrustCoordM_bounds k p.1; have hy := overthrustCoordM_bounds k p.2.1
    have hz := overthrustElevN_bounds k p.2.2
    exact (overthrust_pointwise_lame_pos (hcp _ _ _ hx.1 hx.2 hy.1 hy.2 hz.1 hz.2) hz.1 hz.2).1
  · have hx := overthrustCoordN_bounds k p.1; have hy := overthrustCoordM_bounds k p.2.1
    have hz := overthrustElevM_bounds k p.2.2
    exact (overthrust_pointwise_lame_pos (hcp _ _ _ hx.1 hx.2 hy.1 hy.2 hz.1 hz.2) hz.1 hz.2).1
  · have hx := overthrustCoordM_bounds k p.1; have hy := overthrustCoordN_bounds k p.2.1
    have hz := overthrustElevM_bounds k p.2.2
    exact (overthrust_pointwise_lame_pos (hcp _ _ _ hx.1 hx.2 hy.1 hy.2 hz.1 hz.2) hz.1 hz.2).1

/-- Section 3.2 three-layer heterogeneous overthrust benchmark well-posedness and exact energy
conservation for every 3D compressional speed field `cp` strictly positive on `[0, 8000]² ×
[0, 1800]`. -/
theorem overthrust_threeLayer_wellPosed_and_conservative {cp : ℝ × ℝ × ℝ → ℝ}
    (hcp : ∀ x y z, 0 ≤ x → x ≤ 8000 → 0 ≤ y → y ≤ 8000 → 0 ≤ z → z ≤ 1800 → 0 < cp (x, y, z))
    (U₀ : OverthrustWaveField) :
    ∃ U U' : ℝ → OverthrustWaveField,
      U 0 = U₀ ∧ (∀ t, HasLayeredWaveDerivAt U (U' t) t) ∧
      (∀ t k, IsElasticODEStep (overthrustThreeLayerGrid k) (overthrustThreeLayerMedium cp k)
        (U t k)
        (layeredZDerivApprox overthrustThreeLayerGrid overthrustThreeLayerTransfers (U t) k)
        (U' t k)) ∧
      (∀ t, totalLayeredEnergy3D overthrustThreeLayerGrid (overthrustThreeLayerMedium cp) (U t) =
        totalLayeredEnergy3D overthrustThreeLayerGrid (overthrustThreeLayerMedium cp) U₀) ∧
      (U₀ ≠ 0 → ∀ t,
        0 < totalLayeredEnergy3D overthrustThreeLayerGrid
          (overthrustThreeLayerMedium cp) (U t)) ∧
      (∀ V V' : ℝ → OverthrustWaveField, V 0 = U₀ → (∀ t, HasLayeredWaveDerivAt V (V' t) t) →
        (∀ t k, IsElasticODEStep (overthrustThreeLayerGrid k) (overthrustThreeLayerMedium cp k)
          (V t k)
          (layeredZDerivApprox overthrustThreeLayerGrid overthrustThreeLayerTransfers (V t) k)
          (V' t k)) →
        ∀ t, V t = U t) := by
  have hdx : ∀ k : Fin 3, 0 < overthrustThreeLayerDx k := fun k ↦ by
    fin_cases k <;> norm_num [overthrustThreeLayerDx]
  exact exists_unique_layeredElasticTrajectory
    (fun k ↦ isPeriodic_periodicLevanderDir1D (hdx k))
    (fun k ↦ isPeriodic_periodicLevanderDir1D (hdx k))
    (fun k ↦ isSBP_gaoStaggeredDir1D (overthrustThreeLayer_domainExtent k).2.2 (hdx k))
    (overthrustThreeLayerMedium_isPhysical hcp) overthrustThreeLayerTransfers_isCompatible U₀

/-- Concrete genuinely 3D spatially varying compressional wave-speed field on `[0, 8000]² ×
[0, 1800]`, ranging between `2200` and `6000` m/s across depth and lateral coordinates. -/
noncomputable def overthrustSampleCp (p : ℝ × ℝ × ℝ) : ℝ :=
  5600 - (17 / 9 : ℝ) * p.2.2 + p.1 / 40 + p.2.1 / 40

/-- Unfolding identity for `overthrustSampleCp`. -/
theorem overthrustSampleCp_def (p : ℝ × ℝ × ℝ) :
    overthrustSampleCp p = 5600 - (17 / 9 : ℝ) * p.2.2 + p.1 / 40 + p.2.1 / 40 := by rfl

/-- Non-vacuous heterogeneous instantiation of `overthrust_threeLayer_wellPosed_and_conservative`
at the genuinely 3D spatially varying velocity field `overthrustSampleCp`. -/
theorem overthrust_sampleHeterogeneous_wellPosed_and_conservative (U₀ : OverthrustWaveField) :
    ∃ U U' : ℝ → OverthrustWaveField,
      U 0 = U₀ ∧ (∀ t, HasLayeredWaveDerivAt U (U' t) t) ∧
      (∀ t k, IsElasticODEStep (overthrustThreeLayerGrid k)
        (overthrustThreeLayerMedium overthrustSampleCp k) (U t k)
        (layeredZDerivApprox overthrustThreeLayerGrid overthrustThreeLayerTransfers (U t) k)
        (U' t k)) ∧
      (∀ t, totalLayeredEnergy3D overthrustThreeLayerGrid
          (overthrustThreeLayerMedium overthrustSampleCp) (U t) =
        totalLayeredEnergy3D overthrustThreeLayerGrid
          (overthrustThreeLayerMedium overthrustSampleCp) U₀) ∧
      (U₀ ≠ 0 → ∀ t,
        0 < totalLayeredEnergy3D overthrustThreeLayerGrid
          (overthrustThreeLayerMedium overthrustSampleCp) (U t)) ∧
      (∀ V V' : ℝ → OverthrustWaveField, V 0 = U₀ → (∀ t, HasLayeredWaveDerivAt V (V' t) t) →
        (∀ t k, IsElasticODEStep (overthrustThreeLayerGrid k)
          (overthrustThreeLayerMedium overthrustSampleCp k) (V t k)
          (layeredZDerivApprox overthrustThreeLayerGrid overthrustThreeLayerTransfers (V t) k)
          (V' t k)) →
        ∀ t, V t = U t) :=
  overthrust_threeLayer_wellPosed_and_conservative
    (fun x y z hx0 _ hy0 _ _ hz1 ↦ by rw [overthrustSampleCp_def]; linarith) U₀

end OverthrustBenchmark

end Papers.arxiv_2012_13863
