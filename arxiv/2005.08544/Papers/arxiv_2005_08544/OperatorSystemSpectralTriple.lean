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

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.SpectralTriple.Commutator
public import PaperLib.Analysis.OperatorSpace.OperatorSystem
public import PaperLib.Geometry.Metric.GromovHausdorff.Correspondence
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.CompactResolvent

import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Operator System Spectral Triples and Gromov–Hausdorff Convergence of State Spaces

This module formalizes Section 1 and Section 2 of Walter D. van Suijlekom,
*Gromov--Hausdorff convergence of state spaces for spectral truncations* (`arXiv:2005.08544v1`):

- **Definition 1**: `OperatorSystemSpectralTriple`, packaging a Hilbert space `H`, an operator
  subsystem `opSys : OperatorSubsystem (H →L[ℂ] H)`, a dense subspace `denseSubspace` of `opSys`
  whose operators preserve `dirac.domain` with bounded commutators (`IsOperatorLipschitz`), and a
  self-adjoint operator `dirac : H →ₗ.[ℂ] H` with compact resolvent (`HasCompactResolvent`).
- **Equation (1)**: `OperatorSystemSpectralTriple.lipSeminorm` ($\|x\|_1 = \|[D, x]\|$) and
  Connes's extended/real distance function `connesEDist` and `connesDist` on `stateSpace`.
- **Remark 6**: finite-dimensional weak-$*$ agreement criterion
  (`agreesWithWeakStar_of_finiteDimensional`), proved via a direct-sum complement of $\mathbb{C} 1$
  inside `opSys`, continuity of the inverse commutator on finite-dimensional spaces, and the
  compact-to-Hausdorff homeomorphism theorem.
- **Definition 2**: `IsApproximateOrderIso`, `IsC1Contractive`, and `IsC1ApproximateOrderIso`,
  together with state-space pullbacks `pullbackState`.
- **Proposition 4**: `dist_pullback_le_and_le_add` and
  `dist_target_pullback_le_and_le_add`.
- **Theorem 5**: `tendsto_ghDist_stateSpace` (and its explicit
  distortion bound `ghDist_stateSpace_le`), proving Gromov–Hausdorff convergence of state spaces
  from a $C^1$-approximate order isomorphism via Burago–Burago–Ivanov Theorem 7.3.25
  (`GromovHausdorff.ghDist_le_of_isMetricCorrespondence`) and the union correspondence
  (fixing the source typo `\cap` $\mapsto$ `\cup` in the proof of Theorem 5, documented with a
  counterexample in `README.md#formalization-notes`).
- **Remark 7**: `IsEpsCApproximation` (Kaad's $(\varepsilon, C)$-approximation) and extraction
  from a $C^1$-approximate order isomorphism (`isEpsCApproximation_of_isC1ApproxOrderIso`).
- **Witness**: non-degenerate `2`-dimensional Toeplitz spectral triple on `EuclideanSpace ℂ (Fin 2)`
  verifying all hypotheses of Definition 1, Remark 6, and positivity of `connesDist`.

## Source correspondence

- `OpSystGHconvV6.tex`, Sections 1–2 (`arXiv:2005.08544`):
  - Definition 1 (`L183-184`): `OperatorSystemSpectralTriple`.
  - Equation (1) (`L186-193`): `OperatorSystemSpectralTriple.lipSeminorm`,
    `OperatorSystemSpectralTriple.connesEDist`, `OperatorSystemSpectralTriple.connesDist`.
  - Definition 2 (, `L230-245`): `IsApproximateOrderIsoWith`,
    `IsApproximateOrderIso`, `IsC1Contractive`, `IsC1ApproximateOrderIsoWith`,
    `IsC1ApproximateOrderIso`, `pullbackState`.
  - Proposition 4 (, `L264-277`): `dist_pullback_le_and_le_add`,
    `dist_target_pullback_le_and_le_add`.
  - Theorem 5 (, `L296-302`): `ghDist_stateSpace_le`,
    `tendsto_ghDist_stateSpace`.
  - Remark 6 (`L320-324`): `agreesWithWeakStar_of_finiteDimensional`.
  - Remark 7 (`L326-330`): `IsEpsCApproximation`,
    `isEpsCApproximation_of_isC1ApproxOrderIso`.

## Formalization Notes

- Proof of Theorem 5 (`OpSystGHconvV6.tex:311`): writes intersection `\cap` instead of union
  `\cup` and `S_n(\phi)` for `S_n^*(\phi)` in defining the correspondence `R_n`. See
  `README.md#formalization-notes` for the `n = 2` counterexample and `ghDist_stateSpace_le`
  for the repaired union correspondence proof.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace ComplexOrder

namespace Papers.arxiv_2005_08544

noncomputable section

/-! ### Operator System Spectral Triples and Connes Distance -/

section SpectralTriple

/-- An **operator system spectral triple** `(\mathcal{E}, \mathcal{H}, D)` (Definition 1):
a Hilbert space `H`, an operator subsystem `opSys` inside `H →L[ℂ] H`, a dense `ℂ`-linear subspace
`denseSubspace` of `opSys`, and a self-adjoint operator `dirac : H →ₗ.[ℂ] H` with compact resolvent
such that every `x ∈ denseSubspace` maps `dirac.domain` into `dirac.domain` with bounded commutator
`[D, x]` (`dirac.IsOperatorLipschitz (x : H →L[ℂ] H)`). -/
structure OperatorSystemSpectralTriple (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- The ambient operator system `E ⊆ B(H)`. -/
  opSys : OperatorSubsystem (H →L[ℂ] H)
  /-- The dense `ℂ`-linear subspace `ℰ ⊆ E` on which `[D, ·]` is bounded. -/
  denseSubspace : Submodule ℂ opSys
  /-- Density of `ℰ` inside `E` with respect to the operator norm. -/
  dense_denseSubspace : Dense (denseSubspace : Set opSys)
  /-- The unbounded Dirac operator `D` in `H`. -/
  dirac : H →ₗ.[ℂ] H
  /-- Self-adjointness of `D`. -/
  isSelfAdjoint_dirac : IsSelfAdjoint dirac
  /-- Compact resolvent of `D`. -/
  hasCompactResolvent_dirac : dirac.HasCompactResolvent
  /-- Boundedness of `[D, x]` for all `x ∈ ℰ` (preserving `D.domain`). -/
  isOperatorLipschitz_mem : ∀ x : denseSubspace, dirac.IsOperatorLipschitz ((x : opSys) : H →L[ℂ] H)

namespace OperatorSystemSpectralTriple

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every element of `T.denseSubspace` is `T.dirac`-Lipschitz when viewed in `H →L[ℂ] H`. -/
theorem isOperatorLipschitz (T : OperatorSystemSpectralTriple H) (x : T.opSys)
    (hx : x ∈ T.denseSubspace) : T.dirac.IsOperatorLipschitz (x : H →L[ℂ] H) :=
  T.isOperatorLipschitz_mem ⟨x, hx⟩

/-- Extended commutator `[D, x]_ext : H →L[ℂ] H` for `x ∈ T.denseSubspace`. -/
def commutatorCLM (T : OperatorSystemSpectralTriple H) (x : T.denseSubspace) : H →L[ℂ] H :=
  T.dirac.commutatorCLM T.isSelfAdjoint_dirac.dense_domain (T.isOperatorLipschitz_mem x)

/-- Formula for `T.commutatorCLM x` on `y : T.dirac.domain`. -/
@[simp] theorem commutatorCLM_apply_coe (T : OperatorSystemSpectralTriple H)
    (x : T.denseSubspace) (y : T.dirac.domain) :
    T.commutatorCLM x (y : H) =
      T.dirac ⟨((x : T.opSys) : H →L[ℂ] H) y,
        (T.isOperatorLipschitz_mem x).map_mem_domain y⟩ -
        ((x : T.opSys) : H →L[ℂ] H) (T.dirac y) :=
  T.dirac.commutatorCLM_apply_coe T.isSelfAdjoint_dirac.dense_domain
    (T.isOperatorLipschitz_mem x) y

private lemma commutatorCLM_add (T : OperatorSystemSpectralTriple H) {x y : T.opSys}
    (hx : x ∈ T.denseSubspace) (hy : y ∈ T.denseSubspace) :
    T.commutatorCLM ⟨x + y, T.denseSubspace.add_mem hx hy⟩ =
      T.commutatorCLM ⟨x, hx⟩ + T.commutatorCLM ⟨y, hy⟩ := by
  refine T.dirac.commutatorCLM_unique T.isSelfAdjoint_dirac.dense_domain
    (T.isOperatorLipschitz_mem ⟨x + y, T.denseSubspace.add_mem hx hy⟩) fun z ↦ ?_
  simp only [add_apply, commutatorCLM_apply_coe]
  have hdom :
      (⟨((x + y : T.opSys) : H →L[ℂ] H) z,
        (T.isOperatorLipschitz_mem ⟨x + y, T.denseSubspace.add_mem hx hy⟩).map_mem_domain z⟩ :
        T.dirac.domain) =
      ⟨(x : H →L[ℂ] H) z, (T.isOperatorLipschitz_mem ⟨x, hx⟩).map_mem_domain z⟩ +
      ⟨(y : H →L[ℂ] H) z, (T.isOperatorLipschitz_mem ⟨y, hy⟩).map_mem_domain z⟩ :=
    Subtype.ext rfl
  have hact : ((x + y : T.opSys) : H →L[ℂ] H) (T.dirac z) =
      (x : H →L[ℂ] H) (T.dirac z) + (y : H →L[ℂ] H) (T.dirac z) := rfl
  rw [hdom, T.dirac.map_add, hact]
  abel

private lemma commutatorCLM_smul (T : OperatorSystemSpectralTriple H) (c : ℂ) {x : T.opSys}
    (hx : x ∈ T.denseSubspace) :
    T.commutatorCLM ⟨c • x, T.denseSubspace.smul_mem c hx⟩ = c • T.commutatorCLM ⟨x, hx⟩ := by
  refine T.dirac.commutatorCLM_unique T.isSelfAdjoint_dirac.dense_domain
    (T.isOperatorLipschitz_mem ⟨c • x, T.denseSubspace.smul_mem c hx⟩) fun z ↦ ?_
  simp only [smul_apply, commutatorCLM_apply_coe]
  have hdom :
      (⟨((c • x : T.opSys) : H →L[ℂ] H) z,
        (T.isOperatorLipschitz_mem ⟨c • x, T.denseSubspace.smul_mem c hx⟩).map_mem_domain z⟩ :
        T.dirac.domain) =
      c • ⟨(x : H →L[ℂ] H) z, (T.isOperatorLipschitz_mem ⟨x, hx⟩).map_mem_domain z⟩ :=
    Subtype.ext rfl
  have hact : ((c • x : T.opSys) : H →L[ℂ] H) (T.dirac z) =
      c • (x : H →L[ℂ] H) (T.dirac z) := rfl
  rw [hdom, T.dirac.map_smul, hact, smul_sub]

private lemma commutatorCLM_one (T : OperatorSystemSpectralTriple H)
    (h1 : (1 : T.opSys) ∈ T.denseSubspace) : T.commutatorCLM ⟨1, h1⟩ = 0 := by
  refine T.dirac.commutatorCLM_unique T.isSelfAdjoint_dirac.dense_domain
    (T.isOperatorLipschitz_mem ⟨1, h1⟩) fun z ↦ ?_
  have hdom :
      (⟨((1 : T.opSys) : H →L[ℂ] H) z,
        (T.isOperatorLipschitz_mem ⟨1, h1⟩).map_mem_domain z⟩ : T.dirac.domain) = z :=
    Subtype.ext rfl
  rw [zero_apply, hdom]
  change (0 : H) = T.dirac z - (1 : H →L[ℂ] H) (T.dirac z)
  simp

/-- The **Lipschitz seminorm** `‖x‖₁ = ‖[D, x]‖` on `T.denseSubspace ⊆ T.opSys` (totalized to `0`
outside `T.denseSubspace`; membership in `T.denseSubspace` is always required by `connesEDist` and
`IsC1Contractive`). -/
def lipSeminorm (T : OperatorSystemSpectralTriple H) (x : T.opSys) : ℝ := by
  classical
  exact if hx : x ∈ T.denseSubspace then ‖T.commutatorCLM ⟨x, hx⟩‖ else 0

/-- Definitional formula for `T.lipSeminorm` on `x ∈ T.denseSubspace`. -/
@[simp] theorem lipSeminorm_of_mem (T : OperatorSystemSpectralTriple H) {x : T.opSys}
    (hx : x ∈ T.denseSubspace) : T.lipSeminorm x = ‖T.commutatorCLM ⟨x, hx⟩‖ := by
  classical
  dsimp [lipSeminorm]
  simp [hx]

/-- `T.lipSeminorm x` is nonnegative everywhere. -/
theorem lipSeminorm_nonneg (T : OperatorSystemSpectralTriple H) (x : T.opSys) :
    0 ≤ T.lipSeminorm x := by
  classical
  by_cases hx : x ∈ T.denseSubspace
  · rw [lipSeminorm_of_mem T hx]; exact norm_nonneg _
  · dsimp [lipSeminorm]; simp [hx]

/-- Additivity inequality for `T.lipSeminorm` on `T.denseSubspace`. -/
theorem lipSeminorm_add_le (T : OperatorSystemSpectralTriple H) {x y : T.opSys}
    (hx : x ∈ T.denseSubspace) (hy : y ∈ T.denseSubspace) :
    T.lipSeminorm (x + y) ≤ T.lipSeminorm x + T.lipSeminorm y := by
  rw [lipSeminorm_of_mem T (T.denseSubspace.add_mem hx hy), lipSeminorm_of_mem T hx,
    lipSeminorm_of_mem T hy, commutatorCLM_add]
  exact norm_add_le _ _

/-- Homogeneous scaling of `T.lipSeminorm` on `T.denseSubspace`. -/
theorem lipSeminorm_smul (T : OperatorSystemSpectralTriple H) (c : ℂ) {x : T.opSys}
    (hx : x ∈ T.denseSubspace) :
    T.lipSeminorm (c • x) = ‖c‖ * T.lipSeminorm x := by
  rw [lipSeminorm_of_mem T (T.denseSubspace.smul_mem c hx), lipSeminorm_of_mem T hx,
    commutatorCLM_smul, norm_smul]

/-- `T.lipSeminorm 1 = 0` whenever `1 ∈ T.denseSubspace`. -/
theorem lipSeminorm_one (T : OperatorSystemSpectralTriple H)
    (h1 : (1 : T.opSys) ∈ T.denseSubspace) :
    T.lipSeminorm 1 = 0 := by
  rw [lipSeminorm_of_mem T h1, commutatorCLM_one T h1, norm_zero]

/-- Adjoint invariance `T.lipSeminorm (star x) = T.lipSeminorm x` whenever `x, star x ∈ ℰ`. -/
theorem lipSeminorm_star (T : OperatorSystemSpectralTriple H) {x : T.opSys}
    (hx : x ∈ T.denseSubspace) (hxs : star x ∈ T.denseSubspace) :
    T.lipSeminorm (star x) = T.lipSeminorm x := by
  rw [lipSeminorm_of_mem T hxs, lipSeminorm_of_mem T hx]
  exact T.dirac.norm_commutatorCLM_star T.isSelfAdjoint_dirac (T.isOperatorLipschitz_mem ⟨x, hx⟩)
    (T.isOperatorLipschitz_mem ⟨star x, hxs⟩)

/-- **Connes's extended distance** `d(φ, ψ) ∈ [0, ∞]` on `WeakDual ℂ T.opSys` (Equation (1)):
`sup { |φ(x) - ψ(x)| : x ∈ T.denseSubspace, ‖x‖₁ ≤ 1 }`. -/
def connesEDist (T : OperatorSystemSpectralTriple H) (φ ψ : WeakDual ℂ T.opSys) : ℝ≥0∞ :=
  sSup { r : ℝ≥0∞ | ∃ x : T.denseSubspace, T.lipSeminorm x ≤ 1 ∧
    r = (‖φ (x : T.opSys) - ψ (x : T.opSys)‖₊ : ℝ≥0∞) }

/-- Real-valued **Connes distance** `d(φ, ψ) = (T.connesEDist φ ψ).toReal` on `T.opSys.stateSpace`.
-/
def connesDist (T : OperatorSystemSpectralTriple H) (φ ψ : WeakDual ℂ T.opSys) : ℝ :=
  (T.connesEDist φ ψ).toReal

/-- Characterization of `T.connesEDist`. -/
theorem connesEDist_def (T : OperatorSystemSpectralTriple H) (φ ψ : WeakDual ℂ T.opSys) :
    T.connesEDist φ ψ =
      sSup { r : ℝ≥0∞ | ∃ x : T.denseSubspace, T.lipSeminorm x ≤ 1 ∧
        r = (‖φ (x : T.opSys) - ψ (x : T.opSys)‖₊ : ℝ≥0∞) } := by
  rfl

/-- Characterization of `T.connesDist`. -/
theorem connesDist_def (T : OperatorSystemSpectralTriple H) (φ ψ : WeakDual ℂ T.opSys) :
    T.connesDist φ ψ = (T.connesEDist φ ψ).toReal := by
  rfl

/-- Evaluation difference bound against `T.connesEDist`. -/
theorem nnnorm_sub_le_connesEDist (T : OperatorSystemSpectralTriple H)
    {φ ψ : WeakDual ℂ T.opSys} {x : T.denseSubspace} (hx : T.lipSeminorm x ≤ 1) :
    (‖φ (x : T.opSys) - ψ (x : T.opSys)‖₊ : ℝ≥0∞) ≤ T.connesEDist φ ψ := by
  rw [connesEDist_def]
  exact le_sSup ⟨x, hx, rfl⟩

/-- Real-valued evaluation difference bound against `T.connesDist` when `connesEDist < ⊤`. -/
theorem norm_sub_le_connesDist (T : OperatorSystemSpectralTriple H)
    {φ ψ : WeakDual ℂ T.opSys} (hfin : T.connesEDist φ ψ < ⊤) {x : T.denseSubspace}
    (hx : T.lipSeminorm x ≤ 1) :
    ‖φ (x : T.opSys) - ψ (x : T.opSys)‖ ≤ T.connesDist φ ψ := by
  have hle := ENNReal.toReal_mono hfin.ne (T.nnnorm_sub_le_connesEDist (φ := φ) (ψ := ψ) hx)
  simpa [connesDist_def] using hle

/-- Real-valued scaling bound `‖φ x - ψ x‖ ≤ T.lipSeminorm x * T.connesDist φ ψ` when
`T.connesEDist φ ψ < ⊤`. -/
theorem norm_sub_le_mul_connesDist (T : OperatorSystemSpectralTriple H)
    {φ ψ : WeakDual ℂ T.opSys} (hfin : T.connesEDist φ ψ < ⊤) (x : T.denseSubspace) :
    ‖φ (x : T.opSys) - ψ (x : T.opSys)‖ ≤ T.lipSeminorm x * T.connesDist φ ψ := by
  set L : ℝ := T.lipSeminorm x
  have hL_nonneg : 0 ≤ L := T.lipSeminorm_nonneg x
  rcases eq_or_lt_of_le hL_nonneg with hL0 | hLpos
  · have hmul : ∀ n : ℕ, (n : ℝ) * ‖φ (x : T.opSys) - ψ (x : T.opSys)‖ ≤ T.connesDist φ ψ := by
      intro n
      let y : T.denseSubspace := (n : ℂ) • x
      have hy_lip : T.lipSeminorm y ≤ 1 := by
        have h : T.lipSeminorm ((n : ℂ) • (x : T.opSys)) = 0 := by
          rw [T.lipSeminorm_smul (n : ℂ) x.2]
          change ‖(n : ℂ)‖ * L = 0
          rw [← hL0, mul_zero]
        exact h.le.trans zero_le_one
      have hle := T.norm_sub_le_connesDist hfin hy_lip
      have hsub : ‖φ (y : T.opSys) - ψ (y : T.opSys)‖ =
          (n : ℝ) * ‖φ (x : T.opSys) - ψ (x : T.opSys)‖ := by
        change ‖φ ((n : ℂ) • (x : T.opSys)) - ψ ((n : ℂ) • (x : T.opSys))‖ = _
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub, norm_mul, Complex.norm_natCast]
      rwa [hsub] at hle
    have hzero : ‖φ (x : T.opSys) - ψ (x : T.opSys)‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖φ (x : T.opSys) - ψ (x : T.opSys)‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      obtain ⟨n, hn⟩ := exists_nat_gt (T.connesDist φ ψ / ‖φ (x : T.opSys) - ψ (x : T.opSys)‖)
      have hlt : T.connesDist φ ψ < (n : ℝ) * ‖φ (x : T.opSys) - ψ (x : T.opSys)‖ :=
        (div_lt_iff₀ hpos).mp hn
      linarith [hmul n]
    rw [hzero, ← hL0, zero_mul]
  · let y : T.denseSubspace := ((L⁻¹ : ℝ) : ℂ) • x
    have hy_lip : T.lipSeminorm y ≤ 1 := by
      have h : T.lipSeminorm (((L⁻¹ : ℝ) : ℂ) • (x : T.opSys)) = 1 := by
        rw [T.lipSeminorm_smul ((L⁻¹ : ℝ) : ℂ) x.2, Complex.norm_real, Real.norm_of_nonneg
          (inv_nonneg.mpr hL_nonneg)]
        exact inv_mul_cancel₀ hLpos.ne'
      exact h.le
    have hle := T.norm_sub_le_connesDist hfin hy_lip
    have hsub : ‖φ (y : T.opSys) - ψ (y : T.opSys)‖ =
        L⁻¹ * ‖φ (x : T.opSys) - ψ (x : T.opSys)‖ := by
      change ‖φ (((L⁻¹ : ℝ) : ℂ) • (x : T.opSys)) - ψ (((L⁻¹ : ℝ) : ℂ) • (x : T.opSys))‖ = _
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hL_nonneg)]
    rw [hsub, inv_mul_le_iff₀ hLpos] at hle
    exact hle

/-- `T.connesEDist φ φ = 0`. -/
@[simp] theorem connesEDist_self (T : OperatorSystemSpectralTriple H) (φ : WeakDual ℂ T.opSys) :
    T.connesEDist φ φ = 0 := by
  rw [connesEDist_def]
  refine le_antisymm (sSup_le ?_) bot_le
  rintro _ ⟨x, _, rfl⟩
  simp

/-- Symmetry of `T.connesEDist`. -/
theorem connesEDist_comm (T : OperatorSystemSpectralTriple H) (φ ψ : WeakDual ℂ T.opSys) :
    T.connesEDist φ ψ = T.connesEDist ψ φ := by
  have hset :
      { r : ℝ≥0∞ | ∃ x : T.denseSubspace, T.lipSeminorm x ≤ 1 ∧
        r = (‖φ (x : T.opSys) - ψ (x : T.opSys)‖₊ : ℝ≥0∞) } =
      { r : ℝ≥0∞ | ∃ x : T.denseSubspace, T.lipSeminorm x ≤ 1 ∧
        r = (‖ψ (x : T.opSys) - φ (x : T.opSys)‖₊ : ℝ≥0∞) } := by
    ext r
    simp only [Set.mem_ofPred_eq, ← nnNorm_neg (φ _ - ψ _), neg_sub]
  rw [connesEDist_def, connesEDist_def, hset]

/-- Triangle inequality for `T.connesEDist`. -/
theorem connesEDist_triangle (T : OperatorSystemSpectralTriple H)
    (φ ψ χ : WeakDual ℂ T.opSys) :
    T.connesEDist φ χ ≤ T.connesEDist φ ψ + T.connesEDist ψ χ := by
  rw [connesEDist_def]
  refine sSup_le ?_
  rintro _ ⟨x, hx, rfl⟩
  have htri : ‖φ (x : T.opSys) - χ (x : T.opSys)‖₊ ≤
      ‖φ (x : T.opSys) - ψ (x : T.opSys)‖₊ + ‖ψ (x : T.opSys) - χ (x : T.opSys)‖₊ := by
    simpa [sub_add_sub_cancel] using
      nnNorm_add_le (φ (x : T.opSys) - ψ (x : T.opSys)) (ψ (x : T.opSys) - χ (x : T.opSys))
  exact (mod_cast htri : (‖φ (x : T.opSys) - χ (x : T.opSys)‖₊ : ℝ≥0∞) ≤ _).trans
    (add_le_add (T.nnnorm_sub_le_connesEDist hx) (T.nnnorm_sub_le_connesEDist hx))

/-- The extended pseudometric space on `T.opSys.stateSpace` induced by `T.connesEDist`. -/
@[instance_reducible]
def stateSpacePseudoEMetric (T : OperatorSystemSpectralTriple H) :
    PseudoEMetricSpace T.opSys.stateSpace :=
  PseudoEMetricSpace.ofEDist (fun φ ψ ↦ T.connesEDist φ.1 ψ.1)
    (fun φ ↦ T.connesEDist_self φ.1)
    (fun φ ψ ↦ T.connesEDist_comm φ.1 ψ.1)
    (fun φ ψ χ ↦ T.connesEDist_triangle φ.1 ψ.1 χ.1)

/-- The topology on `T.opSys.stateSpace` induced by Connes's distance `T.connesEDist`. -/
@[instance_reducible]
def stateSpaceMetricTopology (T : OperatorSystemSpectralTriple H) :
    TopologicalSpace T.opSys.stateSpace :=
  T.stateSpacePseudoEMetric.toUniformSpace.toTopologicalSpace

/-- **Metric-topology compatibility with weak-$*$**: `T.connesEDist` is finite on
`T.opSys.stateSpace × T.opSys.stateSpace`, separates states, and induces the subspace weak-$*$
topology on `T.opSys.stateSpace`. -/
def AgreesWithWeakStar (T : OperatorSystemSpectralTriple H) : Prop :=
  (∀ φ ∈ T.opSys.stateSpace, ∀ ψ ∈ T.opSys.stateSpace, T.connesEDist φ ψ < ⊤) ∧
    (∀ φ ∈ T.opSys.stateSpace, ∀ ψ ∈ T.opSys.stateSpace, T.connesEDist φ ψ = 0 → φ = ψ) ∧
    T.stateSpaceMetricTopology = (inferInstance : TopologicalSpace T.opSys.stateSpace)

theorem agreesWithWeakStar_iff (T : OperatorSystemSpectralTriple H) :
    T.AgreesWithWeakStar ↔
      (∀ φ ∈ T.opSys.stateSpace, ∀ ψ ∈ T.opSys.stateSpace, T.connesEDist φ ψ < ⊤) ∧
      (∀ φ ∈ T.opSys.stateSpace, ∀ ψ ∈ T.opSys.stateSpace, T.connesEDist φ ψ = 0 → φ = ψ) ∧
      T.stateSpaceMetricTopology = (inferInstance : TopologicalSpace T.opSys.stateSpace) := by
  rfl

/-- When `AgreesWithWeakStar` holds, `T.connesDist` defines a genuine `MetricSpace` on
`T.opSys.stateSpace`. -/
@[instance_reducible]
def stateSpaceMetricSpace (T : OperatorSystemSpectralTriple H)
    (hagree : T.AgreesWithWeakStar) : MetricSpace T.opSys.stateSpace :=
  @EMetricSpace.toMetricSpaceOfDist _
    { T.stateSpacePseudoEMetric with
      eq_of_edist_eq_zero := fun {φ ψ} h ↦ Subtype.ext (hagree.2.1 φ.1 φ.2 ψ.1 ψ.2 h) }
    (fun φ ψ ↦ T.connesDist φ.1 ψ.1)
    (fun _ _ ↦ ENNReal.toReal_nonneg)
    (fun φ ψ ↦ (ENNReal.ofReal_toReal (hagree.1 φ.1 φ.2 ψ.1 ψ.2).ne).symm)

/-- Under `T.AgreesWithWeakStar`, `T.stateSpaceMetricSpace` is compact. -/
theorem compactSpace_stateSpace_of_agreesWithWeakStar (T : OperatorSystemSpectralTriple H)
    (hagree : T.AgreesWithWeakStar) :
    @CompactSpace T.opSys.stateSpace
      (T.stateSpaceMetricSpace hagree).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  have hcomp_weak : CompactSpace T.opSys.stateSpace :=
    isCompact_iff_compactSpace.mp T.opSys.isCompact_stateSpace
  have htop_eq :
      (T.stateSpaceMetricSpace hagree).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace T.opSys.stateSpace) :=
    hagree.2.2
  rw [htop_eq]
  exact hcomp_weak

/-- **Rieffel's criterion** (`[Rie98, Theorem 1.8]`, Remark 6): if every Lipschitz-`1` element of
`T.denseSubspace` agrees modulo `ℂ · 1` with an element of a totally bounded set `B ⊆ T.opSys`,
then Connes's distance agrees with the weak-$*$ topology on `T.opSys.stateSpace`. -/
theorem agreesWithWeakStar_of_totallyBounded (T : OperatorSystemSpectralTriple H)
    {B : Set T.opSys} (hB_tb : TotallyBounded B)
    (hB_rep : ∀ x : T.denseSubspace, T.lipSeminorm x.1 ≤ 1 →
      ∃ y ∈ B, ∃ c : ℂ, (x.1 : T.opSys) = y + c • (1 : T.opSys)) :
    T.AgreesWithWeakStar := by
  obtain ⟨R, hBR⟩ := hB_tb.isBounded.subset_closedBall (0 : T.opSys)
  have hR_nonneg : 0 ≤ max R 0 := le_max_right R 0
  have hB_norm : ∀ y ∈ B, ‖y‖ ≤ max R 0 := fun y hy ↦ by
    have hmem : y ∈ Metric.closedBall (0 : T.opSys) R := hBR hy
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R 0)
  have hstate_norm (χ : WeakDual ℂ T.opSys) (hχ : χ ∈ T.opSys.stateSpace) (y : T.opSys) :
      ‖χ y‖ ≤ ‖y‖ := by
    have hb : ‖χ y‖ ≤ (χ 1).re * ‖y‖ :=
      T.opSys.norm_apply_le_re_map_one_mul_norm (φ := (χ : T.opSys →ₗ[ℂ] ℂ)) hχ.2 y
    rwa [hχ.1, Complex.one_re, one_mul] at hb
  have hstate_shift (φ ψ : WeakDual ℂ T.opSys) (hφ : φ ∈ T.opSys.stateSpace)
      (hψ : ψ ∈ T.opSys.stateSpace) (y : T.opSys) (c : ℂ) :
      φ (y + c • (1 : T.opSys)) - ψ (y + c • (1 : T.opSys)) = φ y - ψ y := by
    rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hφ.1, hψ.1]
    ring
  have hfin : ∀ φ ∈ T.opSys.stateSpace, ∀ ψ ∈ T.opSys.stateSpace, T.connesEDist φ ψ < ⊤ := by
    intro φ hφ ψ hψ
    have hle : T.connesEDist φ ψ ≤ ENNReal.ofReal (2 * max R 0) := by
      rw [connesEDist_def]
      refine sSup_le ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hyB, c, hxy⟩ := hB_rep x hx
      rw [ENNReal.coe_nnreal_eq, coe_nnNorm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hxy, hstate_shift φ ψ hφ hψ y c]
      exact (norm_sub_le _ _).trans (by
        linarith [hstate_norm φ hφ y, hstate_norm ψ hψ y, hB_norm y hyB])
    exact hle.trans_lt ENNReal.ofReal_lt_top
  have hsep : ∀ φ ∈ T.opSys.stateSpace, ∀ ψ ∈ T.opSys.stateSpace,
      T.connesEDist φ ψ = 0 → φ = ψ := by
    intro φ hφ ψ hψ h0
    have hdense_eq : ∀ x ∈ (T.denseSubspace : Set T.opSys), φ x = ψ x := fun x hx ↦ by
      have hmul := T.norm_sub_le_mul_connesDist (hfin φ hφ ψ hψ) ⟨x, hx⟩
      have hcd0 : T.connesDist φ ψ = 0 := by rw [connesDist_def, h0, ENNReal.toReal_zero]
      rw [hcd0, mul_zero] at hmul
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hmul (norm_nonneg _)))
    exact DFunLike.coe_injective (φ.continuous.ext_on T.dense_denseSubspace ψ.continuous hdense_eq)
  refine ⟨hfin, hsep, ?_⟩
  have hcont_id :
      @Continuous T.opSys.stateSpace T.opSys.stateSpace inferInstance
        T.stateSpaceMetricTopology id := by
    change @Continuous T.opSys.stateSpace T.opSys.stateSpace inferInstance
      T.stateSpacePseudoEMetric.toUniformSpace.toTopologicalSpace id
    rw [@continuous_iff_continuousAt T.opSys.stateSpace T.opSys.stateSpace inferInstance
      T.stateSpacePseudoEMetric.toUniformSpace.toTopologicalSpace]
    intro φ
    change Tendsto (id : T.opSys.stateSpace → T.opSys.stateSpace) (𝓝 φ)
      (@nhds T.opSys.stateSpace T.stateSpacePseudoEMetric.toUniformSpace.toTopologicalSpace φ)
    rw [(@Metric.nhds_basis_eball T.opSys.stateSpace φ T.stateSpacePseudoEMetric).tendsto_right_iff]
    intro r hr
    obtain ⟨ε, hε_pos, hε_lt⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε < r := by
      rcases eq_or_ne r ⊤ with rfl | hr_top
      · exact ⟨1, zero_lt_one, ENNReal.ofReal_lt_top⟩
      · have hp := ENNReal.toReal_pos hr.ne' hr_top
        exact ⟨r.toReal / 2, half_pos hp, by
          conv_rhs => rw [← ENNReal.ofReal_toReal hr_top]
          exact (ENNReal.ofReal_lt_ofReal_iff hp).mpr (by linarith)⟩
    obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hB_tb (ε / 4) (by positivity)
    let U : Set T.opSys.stateSpace :=
      ⋂ y ∈ t, {ψ : T.opSys.stateSpace | ‖φ.1 y - ψ.1 y‖ < ε / 4}
    have hU_open : IsOpen U := ht_fin.isOpen_biInter fun y _ ↦ isOpen_lt
      (continuous_const.sub ((WeakDual.eval_continuous y).comp continuous_subtype_val)).norm
      continuous_const
    have hφU : φ ∈ U := by
      simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, sub_self, norm_zero]
      intro _ _; positivity
    filter_upwards [hU_open.mem_nhds hφU] with ψ hψU
    change T.connesEDist ψ.1 φ.1 < r
    rw [T.connesEDist_comm]
    have hed_le : T.connesEDist φ.1 ψ.1 ≤ ENNReal.ofReal (3 * (ε / 4)) := by
      rw [connesEDist_def]
      refine sSup_le ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hyB, c, hxy⟩ := hB_rep x hx
      obtain ⟨z, hzt, hyz⟩ := Set.mem_iUnion₂.mp (ht_cov hyB)
      rw [Metric.mem_ball, dist_eq_norm] at hyz
      have hψz : ‖φ.1 z - ψ.1 z‖ < ε / 4 := (Set.mem_iInter₂.mp hψU) z hzt
      rw [ENNReal.coe_nnreal_eq, coe_nnNorm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hxy, hstate_shift φ.1 ψ.1 φ.2 ψ.2 y c,
        show φ.1 y - ψ.1 y = φ.1 (y - z) + (φ.1 z - ψ.1 z) - ψ.1 (y - z) by
          rw [map_sub, map_sub]; ring]
      have h1 : ‖φ.1 (y - z) + (φ.1 z - ψ.1 z) - ψ.1 (y - z)‖ ≤
          ‖φ.1 (y - z)‖ + ‖φ.1 z - ψ.1 z‖ + ‖ψ.1 (y - z)‖ := by
        linarith [norm_sub_le (φ.1 (y - z) + (φ.1 z - ψ.1 z)) (ψ.1 (y - z)),
          norm_add_le (φ.1 (y - z)) (φ.1 z - ψ.1 z)]
      linarith [hstate_norm φ.1 φ.2 (y - z), hstate_norm ψ.1 ψ.2 (y - z)]
    exact hed_le.trans_lt (((ENNReal.ofReal_lt_ofReal_iff hε_pos).mpr (by linarith)).trans hε_lt)
  have hc_weak : CompactSpace T.opSys.stateSpace :=
    isCompact_iff_compactSpace.mp T.opSys.isCompact_stateSpace
  have ht2_met : @T2Space T.opSys.stateSpace T.stateSpaceMetricTopology := by
    refine @T2Space.mk T.opSys.stateSpace T.stateSpaceMetricTopology fun {x y} hxy ↦ ?_
    have hpos : 0 < T.connesEDist x.1 y.1 :=
      pos_iff_ne_zero.mpr fun h ↦ hxy (Subtype.ext (hsep x.1 x.2 y.1 y.2 h))
    let r : ℝ≥0∞ := min (T.connesEDist x.1 y.1 / 2) 1
    have hr0 : 0 < r := lt_min (ENNReal.half_pos hpos.ne') zero_lt_one
    have hrr : r + r ≤ T.connesEDist x.1 y.1 := by
      rcases eq_or_ne (T.connesEDist x.1 y.1) ⊤ with htop | _
      · rw [htop]; exact le_top
      · calc r + r ≤ T.connesEDist x.1 y.1 / 2 + T.connesEDist x.1 y.1 / 2 :=
            add_le_add (min_le_left _ _) (min_le_left _ _)
          _ = T.connesEDist x.1 y.1 := ENNReal.add_halves _
    let u : Set T.opSys.stateSpace :=
      @Metric.eball T.opSys.stateSpace T.stateSpacePseudoEMetric.toEDist x r
    let v : Set T.opSys.stateSpace :=
      @Metric.eball T.opSys.stateSpace T.stateSpacePseudoEMetric.toEDist y r
    refine ⟨u, v,
      @Metric.isOpen_eball T.opSys.stateSpace x T.stateSpacePseudoEMetric r,
      @Metric.isOpen_eball T.opSys.stateSpace y T.stateSpacePseudoEMetric r,
      ?_, ?_, Set.disjoint_left.mpr fun z hzx hzy ↦ ?_⟩
    · change T.connesEDist x.1 x.1 < r; simpa using hr0
    · change T.connesEDist y.1 y.1 < r; simpa using hr0
    · have hxz : T.connesEDist x.1 z.1 < r := by rw [T.connesEDist_comm]; exact hzx
      have htri : T.connesEDist x.1 y.1 < r + r :=
        (T.connesEDist_triangle x.1 z.1 y.1).trans_lt (ENNReal.add_lt_add hxz hzy)
      exact (htri.trans_le hrr).false
  have hcont_symm :
      @Continuous T.opSys.stateSpace T.opSys.stateSpace T.stateSpaceMetricTopology
        inferInstance id :=
    @Continuous.continuous_symm_of_equiv_compact_to_t2 T.opSys.stateSpace T.opSys.stateSpace
      inferInstance T.stateSpaceMetricTopology hc_weak ht2_met (Equiv.refl _) hcont_id
  exact le_antisymm (continuous_id_iff_le.mp hcont_symm) (continuous_id_iff_le.mp hcont_id)

/-! ### Finite-Dimensional Weak-* Agreement (Remark 6) -/

private lemma finiteDim_exists_decomp (T : OperatorSystemSpectralTriple H)
    [FiniteDimensional ℂ T.opSys]
    (hmem_all : ∀ x : T.opSys, x ∈ T.denseSubspace)
    (hker : ∀ x : T.denseSubspace, T.commutatorCLM x = 0 →
      (x : T.opSys) ∈ Submodule.span ℂ {(1 : T.opSys)}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : T.opSys, ∃ c : ℂ, ‖x - c • (1 : T.opSys)‖ ≤ C * T.lipSeminorm x := by
  let S : Submodule ℂ T.opSys := Submodule.span ℂ {(1 : T.opSys)}
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl S
  let D_op : K →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun k ↦ T.commutatorCLM ⟨k.1, hmem_all k.1⟩
      map_add' := fun k₁ k₂ ↦ T.commutatorCLM_add (hmem_all k₁.1) (hmem_all k₂.1)
      map_smul' := fun c k ↦ T.commutatorCLM_smul c (hmem_all k.1) }
  have hD_inj : Function.Injective D_op := by
    rw [injective_iff_map_eq_zero]
    intro k hk
    have hkS : (k : T.opSys) ∈ S := hker ⟨k.1, hmem_all k.1⟩ hk
    exact Subtype.ext (Submodule.disjoint_def.mp hK.disjoint _ hkS k.2)
  let e : K ≃ₗ[ℂ] LinearMap.range D_op := LinearEquiv.ofInjective D_op hD_inj
  have : FiniteDimensional ℂ (LinearMap.range D_op) := e.finiteDimensional
  let eInv : LinearMap.range D_op →L[ℂ] K := e.symm.toLinearMap.toContinuousLinearMap
  refine ⟨‖eInv‖, norm_nonneg eInv, fun x ↦ ?_⟩
  have hK_bound : ∀ k : K, ‖(k : T.opSys)‖ ≤ ‖eInv‖ * T.lipSeminorm (k : T.opSys) := fun k ↦ by
    have hk_eq : k = eInv ⟨D_op k, ⟨k, rfl⟩⟩ := by
      change k = e.symm (e k)
      exact (e.symm_apply_apply k).symm
    have hnorm := eInv.le_opNorm ⟨D_op k, ⟨k, rfl⟩⟩
    rw [← hk_eq] at hnorm
    have hDk : ‖(⟨D_op k, ⟨k, rfl⟩⟩ : LinearMap.range D_op)‖ = T.lipSeminorm (k : T.opSys) := by
      rw [lipSeminorm_of_mem T (hmem_all k.1)]
      rfl
    simpa [Submodule.norm_coe, hDk] using hnorm
  have hx_mem : x ∈ S ⊔ K := by rw [hK.sup_eq_top]; trivial
  obtain ⟨s, hs, k, hk, hsk⟩ := Submodule.mem_sup.mp hx_mem
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hs
  have hsub : x - c • (1 : T.opSys) = k := by rw [← hsk, add_sub_cancel_left]
  have hlip_eq : T.lipSeminorm k = T.lipSeminorm x := by
    rw [← hsub, lipSeminorm_of_mem T (hmem_all (x - c • (1 : T.opSys))),
      lipSeminorm_of_mem T (hmem_all x)]
    have hcomm : T.commutatorCLM ⟨x - c • (1 : T.opSys), hmem_all _⟩ =
        T.commutatorCLM ⟨x, hmem_all x⟩ := by
      rw [sub_eq_add_neg, show -(c • (1 : T.opSys)) = (-c) • (1 : T.opSys) by rw [neg_smul],
        T.commutatorCLM_add (hmem_all x) (hmem_all _),
        T.commutatorCLM_smul (-c) (hmem_all (1 : T.opSys)),
        T.commutatorCLM_one (hmem_all (1 : T.opSys)), smul_zero, add_zero]
    rw [hcomm]
  refine ⟨c, ?_⟩
  rw [hsub, ← hlip_eq]
  exact hK_bound ⟨k, hk⟩

/-- **Remark 6**: if `T.opSys` is finite-dimensional and `ker [D, ·] = ℂ · 1`, then Connes's
distance `T.connesDist` on `T.opSys.stateSpace` is finite, separates states, and induces the
weak-$*$ topology (`T.AgreesWithWeakStar`). -/
theorem agreesWithWeakStar_of_finiteDimensional (T : OperatorSystemSpectralTriple H)
    [FiniteDimensional ℂ T.opSys]
    (hker : ∀ x : T.denseSubspace, T.commutatorCLM x = 0 →
      (x : T.opSys) ∈ Submodule.span ℂ {(1 : T.opSys)}) :
    T.AgreesWithWeakStar := by
  have hclosed : IsClosed (T.denseSubspace : Set T.opSys) :=
    T.denseSubspace.isClosed_of_finiteDimensional
  have huniv : (T.denseSubspace : Set T.opSys) = Set.univ := by
    rw [← hclosed.closure_eq, T.dense_denseSubspace.closure_eq]
  have hmem_all : ∀ x : T.opSys, x ∈ T.denseSubspace := fun x ↦ by
    rw [← SetLike.mem_coe, huniv]; trivial
  obtain ⟨C, hC_nonneg, hdecomp⟩ := finiteDim_exists_decomp T hmem_all hker
  have : ProperSpace T.opSys := FiniteDimensional.proper ℂ T.opSys
  refine T.agreesWithWeakStar_of_totallyBounded (B := Metric.closedBall (0 : T.opSys) C)
    (isCompact_closedBall (0 : T.opSys) C).totallyBounded fun x hx ↦ ?_
  obtain ⟨c, hc⟩ := hdecomp x.1
  refine ⟨x.1 - c • (1 : T.opSys), ?_, c, by abel⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hc.trans (mul_le_of_le_one_right hC_nonneg hx)

end OperatorSystemSpectralTriple

end SpectralTriple

/-! ### Approximate Order Isomorphisms and Gromov–Hausdorff Convergence -/

section GHConvergence

open OperatorSystemSpectralTriple

/-- State-space pullback map `Φ^* : \mathcal{S}(F) \to \mathcal{S}(E)` along a positive, unital
linear map `Φ : E →ₗ[ℂ] F` between operator subsystems. Note that automatic continuity of
`φ ∘ Φ` holds for every state `φ` via `OperatorSubsystem.norm_apply_le_re_map_one_mul_norm`. -/
def pullbackState {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B]
    {E : OperatorSubsystem A} {F : OperatorSubsystem B} (Φ : E →ₗ[ℂ] F)
    (hpos : OperatorSubsystem.IsPositive Φ) (h1 : OperatorSubsystem.IsUnital Φ)
    (φ : F.stateSpace) : E.stateSpace :=
  let f : E →ₗ[ℂ] ℂ := (WeakDual.toStrongDual φ.1 : F →ₗ[ℂ] ℂ).comp Φ
  have hf_pos : ∀ x : E, 0 ≤ (x : A) → 0 ≤ f x := fun x hx ↦ φ.2.2 (Φ x) (hpos x hx)
  have hf_one : f 1 = 1 := by change φ.1 (Φ 1) = 1; rw [h1, φ.2.1]
  have hf_bound : ∀ x : E, ‖f x‖ ≤ 1 * ‖x‖ := fun x ↦ by
    have hb := E.norm_apply_le_re_map_one_mul_norm hf_pos x
    simpa [hf_one] using hb
  ⟨StrongDual.toWeakDual (f.mkContinuous 1 hf_bound), ⟨hf_one, hf_pos⟩⟩

@[simp] theorem pullbackState_apply {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B]
    {E : OperatorSubsystem A} {F : OperatorSubsystem B} (Φ : E →ₗ[ℂ] F)
    (hpos : OperatorSubsystem.IsPositive Φ) (h1 : OperatorSubsystem.IsUnital Φ)
    (φ : F.stateSpace) (x : E) :
    (pullbackState Φ hpos h1 φ).1 x = φ.1 (Φ x) := (rfl)

section Pairs

variable {Hₙ : ℕ → Type*} [∀ n, NormedAddCommGroup (Hₙ n)]
  [∀ n, InnerProductSpace ℂ (Hₙ n)] [∀ n, CompleteSpace (Hₙ n)]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Explicit-rate version of **Definition 2**: `(R, S)` is an
**approximate order isomorphism** with error sequences `γ, γ' ≥ 0` converging to `0` if each `R n`
and `S n` is positive and unital and satisfies `‖S n (R n a) - a‖ ≤ γ n * ‖a‖₁` and
`‖R n (S n h) - h‖ ≤ γ' n * ‖h‖₁` on `denseSubspace`. -/
structure IsApproximateOrderIsoWith (Tₙ : ∀ n, OperatorSystemSpectralTriple (Hₙ n))
    (T : OperatorSystemSpectralTriple H)
    (R : ∀ n, T.opSys →ₗ[ℂ] (Tₙ n).opSys)
    (S : ∀ n, (Tₙ n).opSys →ₗ[ℂ] T.opSys)
    (γ γ' : ℕ → ℝ) : Prop where
  /-- Each `R n` is positive. -/
  isPositive_R : ∀ n, OperatorSubsystem.IsPositive (R n)
  /-- Each `R n` is unital. -/
  isUnital_R : ∀ n, OperatorSubsystem.IsUnital (R n)
  /-- Each `S n` is positive. -/
  isPositive_S : ∀ n, OperatorSubsystem.IsPositive (S n)
  /-- Each `S n` is unital. -/
  isUnital_S : ∀ n, OperatorSubsystem.IsUnital (S n)
  /-- Nonnegativity of `γ`. -/
  nonneg_gamma : ∀ n, 0 ≤ γ n
  /-- Nonnegativity of `γ'`. -/
  nonneg_gamma' : ∀ n, 0 ≤ γ' n
  /-- `γ n → 0` as `n → ∞`. -/
  tendsto_gamma : Tendsto γ atTop (𝓝 0)
  /-- `γ' n → 0` as `n → ∞`. -/
  tendsto_gamma' : Tendsto γ' atTop (𝓝 0)
  /-- Target approximation estimate `‖S_n(R_n(a)) - a‖ ≤ γ_n ‖a‖_1`. -/
  approx_target : ∀ n (a : T.denseSubspace), ‖S n (R n a) - a‖ ≤ γ n * T.lipSeminorm a
  /-- Source approximation estimate `‖R_n(S_n(h)) - h‖ ≤ γ'_n ‖h‖_1`. -/
  approx_source : ∀ n (h : (Tₙ n).denseSubspace), ‖R n (S n h) - h‖ ≤ γ' n * (Tₙ n).lipSeminorm h

/-- Existential form of **Definition 2**: `(R, S)` is an **approximate order isomorphism**. -/
def IsApproximateOrderIso (Tₙ : ∀ n, OperatorSystemSpectralTriple (Hₙ n))
    (T : OperatorSystemSpectralTriple H)
    (R : ∀ n, T.opSys →ₗ[ℂ] (Tₙ n).opSys)
    (S : ∀ n, (Tₙ n).opSys →ₗ[ℂ] T.opSys) : Prop :=
  ∃ γ γ' : ℕ → ℝ, IsApproximateOrderIsoWith Tₙ T R S γ γ'

/-- **$C^1$-contractivity** (Definition 2): a linear map `Φ : T₁.opSys →ₗ[ℂ] T₂.opSys` is
contractive with respect to both the operator norm and the Lipschitz seminorm (and maps
`T₁.denseSubspace` into `T₂.denseSubspace`). -/
structure IsC1Contractive {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (T₁ : OperatorSystemSpectralTriple H₁) (T₂ : OperatorSystemSpectralTriple H₂)
    (Φ : T₁.opSys →ₗ[ℂ] T₂.opSys) : Prop where
  /-- Operator-norm contractivity `‖Φ x‖ ≤ ‖x‖`. -/
  norm_le : ∀ x : T₁.opSys, ‖Φ x‖ ≤ ‖x‖
  /-- Domain preservation `Φ x ∈ T₂.denseSubspace` for `x ∈ T₁.denseSubspace`. -/
  mem_denseSubspace : ∀ x : T₁.denseSubspace, Φ x ∈ T₂.denseSubspace
  /-- Lipschitz-seminorm contractivity `‖Φ x‖₁ ≤ ‖x‖₁` on `T₁.denseSubspace`. -/
  lipSeminorm_le : ∀ x : T₁.denseSubspace, T₂.lipSeminorm (Φ x) ≤ T₁.lipSeminorm x

/-- Explicit-rate **$C^1$-approximate order isomorphism** (Definition 2). -/
structure IsC1ApproximateOrderIsoWith (Tₙ : ∀ n, OperatorSystemSpectralTriple (Hₙ n))
    (T : OperatorSystemSpectralTriple H)
    (R : ∀ n, T.opSys →ₗ[ℂ] (Tₙ n).opSys)
    (S : ∀ n, (Tₙ n).opSys →ₗ[ℂ] T.opSys)
    (γ γ' : ℕ → ℝ) : Prop extends IsApproximateOrderIsoWith Tₙ T R S γ γ' where
  /-- Each `R n` is `C¹`-contractive. -/
  c1Contractive_R : ∀ n, IsC1Contractive T (Tₙ n) (R n)
  /-- Each `S n` is `C¹`-contractive. -/
  c1Contractive_S : ∀ n, IsC1Contractive (Tₙ n) T (S n)

/-- **$C^1$-approximate order isomorphism** (Definition 2). -/
def IsC1ApproximateOrderIso (Tₙ : ∀ n, OperatorSystemSpectralTriple (Hₙ n))
    (T : OperatorSystemSpectralTriple H)
    (R : ∀ n, T.opSys →ₗ[ℂ] (Tₙ n).opSys)
    (S : ∀ n, (Tₙ n).opSys →ₗ[ℂ] T.opSys) : Prop :=
  ∃ γ γ' : ℕ → ℝ, IsC1ApproximateOrderIsoWith Tₙ T R S γ γ'

private lemma nnnorm_pullback_sub_le_connesEDist {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (T₁ : OperatorSystemSpectralTriple H₁) (T₂ : OperatorSystemSpectralTriple H₂)
    (Φ : T₁.opSys →ₗ[ℂ] T₂.opSys) (hpos : OperatorSubsystem.IsPositive Φ)
    (h1 : OperatorSubsystem.IsUnital Φ) (hc1 : IsC1Contractive T₁ T₂ Φ)
    (φ ψ : T₂.opSys.stateSpace) :
    T₁.connesEDist (pullbackState Φ hpos h1 φ).1 (pullbackState Φ hpos h1 ψ).1 ≤
      T₂.connesEDist φ.1 ψ.1 := by
  rw [connesEDist_def]
  refine sSup_le ?_
  rintro _ ⟨a, ha, rfl⟩
  let y : T₂.denseSubspace := ⟨Φ a, hc1.mem_denseSubspace a⟩
  have hy : T₂.lipSeminorm y ≤ 1 := (hc1.lipSeminorm_le a).trans ha
  simpa only [pullbackState_apply] using T₂.nnnorm_sub_le_connesEDist (φ := φ.1) (ψ := ψ.1) hy

private lemma connesEDist_le_pullback_add {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (T₁ : OperatorSystemSpectralTriple H₁) (T₂ : OperatorSystemSpectralTriple H₂)
    (Φ : T₁.opSys →ₗ[ℂ] T₂.opSys) (hposΦ : OperatorSubsystem.IsPositive Φ)
    (h1Φ : OperatorSubsystem.IsUnital Φ)
    (Ψ : T₂.opSys →ₗ[ℂ] T₁.opSys) (hc1Ψ : IsC1Contractive T₂ T₁ Ψ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (happrox : ∀ h : T₂.denseSubspace, ‖Φ (Ψ h) - h‖ ≤ ε * T₂.lipSeminorm h)
    (φ ψ : T₂.opSys.stateSpace) :
    T₂.connesEDist φ.1 ψ.1 ≤
      T₁.connesEDist (pullbackState Φ hposΦ h1Φ φ).1 (pullbackState Φ hposΦ h1Φ ψ).1 +
        ENNReal.ofReal (2 * ε) := by
  rw [connesEDist_def]
  refine sSup_le ?_
  rintro _ ⟨h, hh, rfl⟩
  let a : T₁.denseSubspace := ⟨Ψ h, hc1Ψ.mem_denseSubspace h⟩
  have ha : T₁.lipSeminorm a ≤ 1 := (hc1Ψ.lipSeminorm_le h).trans hh
  have h1 : ‖φ.1 (h : T₂.opSys) - φ.1 (Φ (Ψ h))‖ ≤ ε := by
    rw [← map_sub]
    have hst : ‖φ.1 ((h : T₂.opSys) - Φ (Ψ h))‖ ≤
        (φ.1 1).re * ‖(h : T₂.opSys) - Φ (Ψ h)‖ :=
      T₂.opSys.norm_apply_le_re_map_one_mul_norm
        (φ := (φ.1 : T₂.opSys →ₗ[ℂ] ℂ)) φ.2.2 ((h : T₂.opSys) - Φ (Ψ h))
    rw [φ.2.1, Complex.one_re, one_mul] at hst
    calc ‖φ.1 ((h : T₂.opSys) - Φ (Ψ h))‖
        ≤ ‖(h : T₂.opSys) - Φ (Ψ h)‖ := hst
      _ = ‖Φ (Ψ h) - h‖ := norm_sub_rev _ _
      _ ≤ ε * T₂.lipSeminorm h := happrox h
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hh hε
      _ = ε := mul_one ε
  have h2 : ‖ψ.1 (h : T₂.opSys) - ψ.1 (Φ (Ψ h))‖ ≤ ε := by
    rw [← map_sub]
    have hst : ‖ψ.1 ((h : T₂.opSys) - Φ (Ψ h))‖ ≤
        (ψ.1 1).re * ‖(h : T₂.opSys) - Φ (Ψ h)‖ :=
      T₂.opSys.norm_apply_le_re_map_one_mul_norm
        (φ := (ψ.1 : T₂.opSys →ₗ[ℂ] ℂ)) ψ.2.2 ((h : T₂.opSys) - Φ (Ψ h))
    rw [ψ.2.1, Complex.one_re, one_mul] at hst
    calc ‖ψ.1 ((h : T₂.opSys) - Φ (Ψ h))‖
        ≤ ‖(h : T₂.opSys) - Φ (Ψ h)‖ := hst
      _ = ‖Φ (Ψ h) - h‖ := norm_sub_rev _ _
      _ ≤ ε * T₂.lipSeminorm h := happrox h
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hh hε
      _ = ε := mul_one ε
  have htri :
      (‖φ.1 (h : T₂.opSys) - ψ.1 (h : T₂.opSys)‖₊ : ℝ≥0∞) ≤
        (‖(pullbackState Φ hposΦ h1Φ φ).1 a - (pullbackState Φ hposΦ h1Φ ψ).1 a‖₊ : ℝ≥0∞) +
          ENNReal.ofReal (2 * ε) := by
    rw [ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq, coe_nnNorm, coe_nnNorm,
      ← ENNReal.ofReal_add (norm_nonneg _) (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq : φ.1 (h : T₂.opSys) - ψ.1 (h : T₂.opSys) =
        (φ.1 (Φ (Ψ h)) - ψ.1 (Φ (Ψ h))) +
          (φ.1 (h : T₂.opSys) - φ.1 (Φ (Ψ h))) -
          (ψ.1 (h : T₂.opSys) - ψ.1 (Φ (Ψ h))) := by ring
    calc ‖φ.1 (h : T₂.opSys) - ψ.1 (h : T₂.opSys)‖
        ≤ ‖φ.1 (Φ (Ψ h)) - ψ.1 (Φ (Ψ h))‖ +
            ‖φ.1 (h : T₂.opSys) - φ.1 (Φ (Ψ h))‖ +
            ‖ψ.1 (h : T₂.opSys) - ψ.1 (Φ (Ψ h))‖ := by
          rw [heq]
          exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖(pullbackState Φ hposΦ h1Φ φ).1 a - (pullbackState Φ hposΦ h1Φ ψ).1 a‖ + 2 * ε := by
          simp only [pullbackState_apply, a]; linarith
  exact htri.trans (add_le_add (T₁.nnnorm_sub_le_connesEDist
    (φ := (pullbackState Φ hposΦ h1Φ φ).1) (ψ := (pullbackState Φ hposΦ h1Φ ψ).1) ha) le_rfl)

/-- **Proposition 4 (1)**: for a $C^1$-approximate order
isomorphism `(R, S)`, pulling back states along `R n` satisfies
`d_E(φ_n ∘ R_n, ψ_n ∘ R_n) ≤ d_{E_n}(φ_n, ψ_n) ≤ d_E(φ_n ∘ R_n, ψ_n ∘ R_n) + 2 γ'_n`. -/
theorem dist_pullback_le_and_le_add
    {Tₙ : ∀ n, OperatorSystemSpectralTriple (Hₙ n)}
    {T : OperatorSystemSpectralTriple H}
    {R : ∀ n, T.opSys →ₗ[ℂ] (Tₙ n).opSys}
    {S : ∀ n, (Tₙ n).opSys →ₗ[ℂ] T.opSys}
    {γ γ' : ℕ → ℝ} (hiso : IsC1ApproximateOrderIsoWith Tₙ T R S γ γ')
    (n : ℕ) (φₙ ψₙ : (Tₙ n).opSys.stateSpace) :
    let Rstar := pullbackState (R n) (hiso.isPositive_R n) (hiso.isUnital_R n)
    T.connesDist (Rstar φₙ).1 (Rstar ψₙ).1 ≤ (Tₙ n).connesDist φₙ.1 ψₙ.1 ∧
      (Tₙ n).connesDist φₙ.1 ψₙ.1 ≤ T.connesDist (Rstar φₙ).1 (Rstar ψₙ).1 + 2 * γ' n := by
  dsimp only
  set Rstar := pullbackState (R n) (hiso.isPositive_R n) (hiso.isUnital_R n)
  have h1 : T.connesEDist (Rstar φₙ).1 (Rstar ψₙ).1 ≤ (Tₙ n).connesEDist φₙ.1 ψₙ.1 :=
    nnnorm_pullback_sub_le_connesEDist T (Tₙ n) (R n)
      (hiso.isPositive_R n) (hiso.isUnital_R n) (hiso.c1Contractive_R n) φₙ ψₙ
  have h2 : (Tₙ n).connesEDist φₙ.1 ψₙ.1 ≤
      T.connesEDist (Rstar φₙ).1 (Rstar ψₙ).1 + ENNReal.ofReal (2 * γ' n) :=
    connesEDist_le_pullback_add T (Tₙ n) (R n) (hiso.isPositive_R n) (hiso.isUnital_R n)
      (S n) (hiso.c1Contractive_S n) (hiso.nonneg_gamma' n) (hiso.approx_source n) φₙ ψₙ
  rcases eq_or_ne (T.connesEDist (Rstar φₙ).1 (Rstar ψₙ).1) ⊤ with htop | hfin
  · have htop_n : (Tₙ n).connesEDist φₙ.1 ψₙ.1 = ⊤ := eq_top_iff.mpr (htop ▸ h1)
    simp only [connesDist_def, htop, htop_n, ENNReal.toReal_top]
    exact ⟨le_rfl, by linarith [hiso.nonneg_gamma' n]⟩
  · have hfin_n : (Tₙ n).connesEDist φₙ.1 ψₙ.1 ≠ ⊤ :=
      (h2.trans_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hfin, ENNReal.ofReal_lt_top⟩)).ne
    refine ⟨ENNReal.toReal_mono hfin_n h1, ?_⟩
    have h2r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) h2
    rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by linarith [hiso.nonneg_gamma' n])] at h2r
    exact h2r

/-- **Proposition 4 (2)**: for a $C^1$-approximate order
isomorphism `(R, S)`, pulling back states along `S n` satisfies
`d_{E_n}(φ ∘ S_n, ψ ∘ S_n) ≤ d_E(φ, ψ) ≤ d_{E_n}(φ ∘ S_n, ψ ∘ S_n) + 2 γ_n`. -/
theorem dist_target_pullback_le_and_le_add
    {Tₙ : ∀ n, OperatorSystemSpectralTriple (Hₙ n)}
    {T : OperatorSystemSpectralTriple H}
    {R : ∀ n, T.opSys →ₗ[ℂ] (Tₙ n).opSys}
    {S : ∀ n, (Tₙ n).opSys →ₗ[ℂ] T.opSys}
    {γ γ' : ℕ → ℝ} (hiso : IsC1ApproximateOrderIsoWith Tₙ T R S γ γ')
    (n : ℕ) (φ ψ : T.opSys.stateSpace) :
    let Sstar := pullbackState (S n) (hiso.isPositive_S n) (hiso.isUnital_S n)
    (Tₙ n).connesDist (Sstar φ).1 (Sstar ψ).1 ≤ T.connesDist φ.1 ψ.1 ∧
      T.connesDist φ.1 ψ.1 ≤ (Tₙ n).connesDist (Sstar φ).1 (Sstar ψ).1 + 2 * γ n := by
  dsimp only
  set Sstar := pullbackState (S n) (hiso.isPositive_S n) (hiso.isUnital_S n)
  have h1 : (Tₙ n).connesEDist (Sstar φ).1 (Sstar ψ).1 ≤ T.connesEDist φ.1 ψ.1 :=
    nnnorm_pullback_sub_le_connesEDist (Tₙ n) T (S n)
      (hiso.isPositive_S n) (hiso.isUnital_S n) (hiso.c1Contractive_S n) φ ψ
  have h2 : T.connesEDist φ.1 ψ.1 ≤
      (Tₙ n).connesEDist (Sstar φ).1 (Sstar ψ).1 + ENNReal.ofReal (2 * γ n) :=
    connesEDist_le_pullback_add (Tₙ n) T (S n) (hiso.isPositive_S n) (hiso.isUnital_S n)
      (R n) (hiso.c1Contractive_R n) (hiso.nonneg_gamma n) (hiso.approx_target n) φ ψ
  rcases eq_or_ne ((Tₙ n).connesEDist (Sstar φ).1 (Sstar ψ).1) ⊤ with htop | hfin
  · have htop_t : T.connesEDist φ.1 ψ.1 = ⊤ := eq_top_iff.mpr (htop ▸ h1)
    simp only [connesDist_def, htop, htop_t, ENNReal.toReal_top]
    exact ⟨le_rfl, by linarith [hiso.nonneg_gamma n]⟩
  · have hfin_t : T.connesEDist φ.1 ψ.1 ≠ ⊤ :=
      (h2.trans_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hfin, ENNReal.ofReal_lt_top⟩)).ne
    refine ⟨ENNReal.toReal_mono hfin_t h1, ?_⟩
    have h2r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) h2
    rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by linarith [hiso.nonneg_gamma n])] at h2r
    exact h2r

/-- The union correspondence `ℜ_n = {(φ_n, R_n^* φ_n)} ∪ {(S_n^* φ, φ)}` in
`S(E_n) × S(E)` (correcting `\cap` $\mapsto$ `\cup` and `S_n(φ)` $\mapsto$ `S_n^*(φ)` in the
proof of Theorem 5). -/
def unionCorrespondence
    {Tₙ : ∀ n, OperatorSystemSpectralTriple (Hₙ n)}
    {T : OperatorSystemSpectralTriple H}
    {R : ∀ n, T.opSys →ₗ[ℂ] (Tₙ n).opSys}
    {S : ∀ n, (Tₙ n).opSys →ₗ[ℂ] T.opSys}
    {γ γ' : ℕ → ℝ} (hiso : IsApproximateOrderIsoWith Tₙ T R S γ γ') (n : ℕ) :
    Set ((Tₙ n).opSys.stateSpace × T.opSys.stateSpace) :=
  { p | p.2 = pullbackState (R n) (hiso.isPositive_R n) (hiso.isUnital_R n) p.1 } ∪
    { p | p.1 = pullbackState (S n) (hiso.isPositive_S n) (hiso.isUnital_S n) p.2 }

theorem isMetricCorrespondence_unionCorrespondence
    {Tₙ : ∀ n, OperatorSystemSpectralTriple (Hₙ n)}
    {T : OperatorSystemSpectralTriple H}
    {R : ∀ n, T.opSys →ₗ[ℂ] (Tₙ n).opSys}
    {S : ∀ n, (Tₙ n).opSys →ₗ[ℂ] T.opSys}
    {γ γ' : ℕ → ℝ} (hiso : IsApproximateOrderIsoWith Tₙ T R S γ γ') (n : ℕ) :
    GromovHausdorff.IsMetricCorrespondence (unionCorrespondence hiso n) := by
  rw [GromovHausdorff.isMetricCorrespondence_iff]
  let Rstar := pullbackState (R n) (hiso.isPositive_R n) (hiso.isUnital_R n)
  let Sstar := pullbackState (S n) (hiso.isPositive_S n) (hiso.isUnital_S n)
  exact ⟨fun φₙ ↦ ⟨Rstar φₙ, Or.inl rfl⟩, fun φ ↦ ⟨Sstar φ, Or.inr rfl⟩⟩

private lemma dist_pullback_roundtrip_le
    {Tₙ : ∀ n, OperatorSystemSpectralTriple (Hₙ n)}
    {T : OperatorSystemSpectralTriple H}
    {R : ∀ n, T.opSys →ₗ[ℂ] (Tₙ n).opSys}
    {S : ∀ n, (Tₙ n).opSys →ₗ[ℂ] T.opSys}
    {γ γ' : ℕ → ℝ} (hiso : IsApproximateOrderIsoWith Tₙ T R S γ γ')
    (n : ℕ) (φ : T.opSys.stateSpace) :
    let Rstar := pullbackState (R n) (hiso.isPositive_R n) (hiso.isUnital_R n)
    let Sstar := pullbackState (S n) (hiso.isPositive_S n) (hiso.isUnital_S n)
    T.connesDist (Rstar (Sstar φ)).1 φ.1 ≤ γ n := by
  dsimp only
  set Rstar := pullbackState (R n) (hiso.isPositive_R n) (hiso.isUnital_R n)
  set Sstar := pullbackState (S n) (hiso.isPositive_S n) (hiso.isUnital_S n)
  have hed : T.connesEDist (Rstar (Sstar φ)).1 φ.1 ≤ ENNReal.ofReal (γ n) := by
    rw [connesEDist_def]
    refine sSup_le ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [ENNReal.coe_nnreal_eq, coe_nnNorm]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [pullbackState_apply, Rstar, Sstar]
    rw [← map_sub]
    have hst : ‖φ.1 (S n (R n a) - a)‖ ≤ (φ.1 1).re * ‖S n (R n a) - a‖ :=
      T.opSys.norm_apply_le_re_map_one_mul_norm
        (φ := (φ.1 : T.opSys →ₗ[ℂ] ℂ)) φ.2.2 (S n (R n a) - a)
    rw [φ.2.1, Complex.one_re, one_mul] at hst
    exact hst.trans <| (hiso.approx_target n a).trans <|
      (mul_le_mul_of_nonneg_left ha (hiso.nonneg_gamma n)).trans_eq (mul_one _)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq
    (ENNReal.toReal_ofReal (hiso.nonneg_gamma n))

private lemma nontrivial_clm_of_nontrivial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Nontrivial E] : Nontrivial (E →L[ℂ] E) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨⟨1, 0, fun h ↦ hv (by simpa using congrArg (fun f : E →L[ℂ] E ↦ f v) h)⟩⟩

/-- Every operator system spectral triple on a nontrivial Hilbert space has a nonempty state
space. -/
theorem OperatorSystemSpectralTriple.nonempty_stateSpace
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [Nontrivial H₀] (T : OperatorSystemSpectralTriple H₀) : Nonempty T.opSys.stateSpace := by
  have : Nontrivial (H₀ →L[ℂ] H₀) := nontrivial_clm_of_nontrivial
  exact T.opSys.stateSpace_nonempty.to_subtype

/-- Gromov–Hausdorff distance `d_{GH}(S(E₁), S(E₂))` between the state spaces of two operator
system spectral triples whose Connes metrics agree with the weak-$*$ topology. -/
def ghDistStateSpaces {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [Nontrivial H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [CompleteSpace H₂] [Nontrivial H₂]
    (T₁ : OperatorSystemSpectralTriple H₁) (T₂ : OperatorSystemSpectralTriple H₂)
    (h₁ : T₁.AgreesWithWeakStar) (h₂ : T₂.AgreesWithWeakStar) : ℝ :=
  @GromovHausdorff.ghDist T₁.opSys.stateSpace T₂.opSys.stateSpace
    (T₁.stateSpaceMetricSpace h₁) T₁.nonempty_stateSpace
    (T₁.compactSpace_stateSpace_of_agreesWithWeakStar h₁)
    (T₂.stateSpaceMetricSpace h₂) T₂.nonempty_stateSpace
    (T₂.compactSpace_stateSpace_of_agreesWithWeakStar h₂)

/-- Characterization of `ghDistStateSpaces`. -/
theorem ghDistStateSpaces_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [Nontrivial H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [CompleteSpace H₂] [Nontrivial H₂]
    (T₁ : OperatorSystemSpectralTriple H₁) (T₂ : OperatorSystemSpectralTriple H₂)
    (h₁ : T₁.AgreesWithWeakStar) (h₂ : T₂.AgreesWithWeakStar) :
    ghDistStateSpaces T₁ T₂ h₁ h₂ =
      @GromovHausdorff.ghDist T₁.opSys.stateSpace T₂.opSys.stateSpace
        (T₁.stateSpaceMetricSpace h₁) T₁.nonempty_stateSpace
        (T₁.compactSpace_stateSpace_of_agreesWithWeakStar h₁)
        (T₂.stateSpaceMetricSpace h₂) T₂.nonempty_stateSpace
        (T₂.compactSpace_stateSpace_of_agreesWithWeakStar h₂) := by
  unfold ghDistStateSpaces
  rfl

/-- Nonnegativity of `ghDistStateSpaces`. -/
theorem ghDistStateSpaces_nonneg {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
    (T₁ : OperatorSystemSpectralTriple H₁) (T₂ : OperatorSystemSpectralTriple H₂)
    (h₁ : T₁.AgreesWithWeakStar) (h₂ : T₂.AgreesWithWeakStar) :
    0 ≤ ghDistStateSpaces T₁ T₂ h₁ h₂ := by
  rw [ghDistStateSpaces_def, GromovHausdorff.ghDist]
  exact dist_nonneg

/-- Explicit distortion bound for **Theorem 5**: under a
$C^1$-approximate order isomorphism `(R, S)` with rates `γ, γ'` and weak-$*$ agreement,
`d_{GH}(S(E_n), S(E)) ≤ γ_n + γ'_n`. -/
theorem ghDist_stateSpace_le
    {Tₙ : ∀ n, OperatorSystemSpectralTriple (Hₙ n)}
    {T : OperatorSystemSpectralTriple H}
    (hagree_n : ∀ n, (Tₙ n).AgreesWithWeakStar) (hagree : T.AgreesWithWeakStar)
    [∀ n, Nontrivial (Hₙ n)] [Nontrivial H]
    {R : ∀ n, T.opSys →ₗ[ℂ] (Tₙ n).opSys}
    {S : ∀ n, (Tₙ n).opSys →ₗ[ℂ] T.opSys}
    {γ γ' : ℕ → ℝ} (hiso : IsC1ApproximateOrderIsoWith Tₙ T R S γ γ') (n : ℕ) :
    ghDistStateSpaces (Tₙ n) T (hagree_n n) hagree ≤ γ n + γ' n := by
  rw [ghDistStateSpaces_def]
  let mₙ := (Tₙ n).stateSpaceMetricSpace (hagree_n n)
  let m := T.stateSpaceMetricSpace hagree
  have hcₙ : @CompactSpace _ mₙ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
    compactSpace_stateSpace_of_agreesWithWeakStar (Tₙ n) (hagree_n n)
  have hc : @CompactSpace _ m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
    compactSpace_stateSpace_of_agreesWithWeakStar T hagree
  have hneₙ : Nonempty (Tₙ n).opSys.stateSpace := (Tₙ n).nonempty_stateSpace
  have hne : Nonempty T.opSys.stateSpace := T.nonempty_stateSpace
  refine @GromovHausdorff.ghDist_le_of_isMetricCorrespondence
    ((Tₙ n).opSys.stateSpace) mₙ hcₙ hneₙ (T.opSys.stateSpace) m hc hne _
    (isMetricCorrespondence_unionCorrespondence hiso.toIsApproximateOrderIsoWith n)
    (γ n + γ' n) ?_
  intro p hp q hq
  set Rstar := pullbackState (R n) (hiso.isPositive_R n) (hiso.isUnital_R n)
  set Sstar := pullbackState (S n) (hiso.isPositive_S n) (hiso.isUnital_S n)
  have hγ : 0 ≤ γ n := hiso.nonneg_gamma n
  have hγ' : 0 ≤ γ' n := hiso.nonneg_gamma' n
  have hdist_n (a b : (Tₙ n).opSys.stateSpace) :
      @dist _ mₙ.toPseudoMetricSpace.toDist a b = (Tₙ n).connesDist a.1 b.1 := rfl
  have hdist_t (a b : T.opSys.stateSpace) :
      @dist _ m.toPseudoMetricSpace.toDist a b = T.connesDist a.1 b.1 := rfl
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · change p.2 = Rstar p.1 at hp
    change q.2 = Rstar q.1 at hq
    rw [hdist_n, hdist_t, hp, hq]
    have ⟨hlo, hhi⟩ := dist_pullback_le_and_le_add hiso n p.1 q.1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · change p.2 = Rstar p.1 at hp
    change q.1 = Sstar q.2 at hq
    rw [hdist_n, hdist_t, hp, hq]
    have ⟨hlo, hhi⟩ := dist_pullback_le_and_le_add hiso n p.1 (Sstar q.2)
    have hrt := dist_pullback_roundtrip_le hiso.toIsApproximateOrderIsoWith n q.2
    have htri1 : T.connesDist (Rstar p.1).1 (Rstar (Sstar q.2)).1 ≤
        T.connesDist (Rstar p.1).1 q.2.1 + T.connesDist q.2.1 (Rstar (Sstar q.2)).1 :=
      @dist_triangle _ m.toPseudoMetricSpace (Rstar p.1) q.2 (Rstar (Sstar q.2))
    have htri2 : T.connesDist (Rstar p.1).1 q.2.1 ≤
        T.connesDist (Rstar p.1).1 (Rstar (Sstar q.2)).1 +
          T.connesDist (Rstar (Sstar q.2)).1 q.2.1 :=
      @dist_triangle _ m.toPseudoMetricSpace (Rstar p.1) (Rstar (Sstar q.2)) q.2
    have hsymm : T.connesDist q.2.1 (Rstar (Sstar q.2)).1 =
        T.connesDist (Rstar (Sstar q.2)).1 q.2.1 :=
      @dist_comm _ m.toPseudoMetricSpace q.2 (Rstar (Sstar q.2))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · change p.1 = Sstar p.2 at hp
    change q.2 = Rstar q.1 at hq
    rw [hdist_n, hdist_t, hp, hq]
    have ⟨hlo, hhi⟩ := dist_pullback_le_and_le_add hiso n (Sstar p.2) q.1
    have hrt := dist_pullback_roundtrip_le hiso.toIsApproximateOrderIsoWith n p.2
    have htri1 : T.connesDist (Rstar (Sstar p.2)).1 (Rstar q.1).1 ≤
        T.connesDist (Rstar (Sstar p.2)).1 p.2.1 + T.connesDist p.2.1 (Rstar q.1).1 :=
      @dist_triangle _ m.toPseudoMetricSpace (Rstar (Sstar p.2)) p.2 (Rstar q.1)
    have htri2 : T.connesDist p.2.1 (Rstar q.1).1 ≤
        T.connesDist p.2.1 (Rstar (Sstar p.2)).1 +
          T.connesDist (Rstar (Sstar p.2)).1 (Rstar q.1).1 :=
      @dist_triangle _ m.toPseudoMetricSpace p.2 (Rstar (Sstar p.2)) (Rstar q.1)
    have hsymm : T.connesDist p.2.1 (Rstar (Sstar p.2)).1 =
        T.connesDist (Rstar (Sstar p.2)).1 p.2.1 :=
      @dist_comm _ m.toPseudoMetricSpace p.2 (Rstar (Sstar p.2))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · change p.1 = Sstar p.2 at hp
    change q.1 = Sstar q.2 at hq
    rw [hdist_n, hdist_t, hp, hq]
    have ⟨hlo, hhi⟩ := dist_target_pullback_le_and_le_add hiso n p.2 q.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Theorem 5**: if `(R, S)` is a $C^1$-approximate order isomorphism
between spectral triples `(ℰ_n, H_n, D_n)` and `(ℰ, H, D)` whose state-space Connes metrics
agree with the weak-$*$ topology, then `(S(E_n), d_{E_n})` converges to `(S(E), d_E)` in
Gromov–Hausdorff distance as `n → ∞`. -/
theorem tendsto_ghDist_stateSpace
    {Tₙ : ∀ n, OperatorSystemSpectralTriple (Hₙ n)}
    {T : OperatorSystemSpectralTriple H}
    (hagree_n : ∀ n, (Tₙ n).AgreesWithWeakStar) (hagree : T.AgreesWithWeakStar)
    [∀ n, Nontrivial (Hₙ n)] [Nontrivial H]
    {R : ∀ n, T.opSys →ₗ[ℂ] (Tₙ n).opSys}
    {S : ∀ n, (Tₙ n).opSys →ₗ[ℂ] T.opSys}
    (hiso : IsC1ApproximateOrderIso Tₙ T R S) :
    Tendsto (fun n ↦ ghDistStateSpaces (Tₙ n) T (hagree_n n) hagree) atTop (𝓝 0) := by
  obtain ⟨γ, γ', hisoW⟩ := hiso
  refine squeeze_zero (fun n ↦ ghDistStateSpaces_nonneg (Tₙ n) T (hagree_n n) hagree)
    (ghDist_stateSpace_le hagree_n hagree hisoW) ?_
  simpa using hisoW.tendsto_gamma.add hisoW.tendsto_gamma'

end Pairs

/-! ### Kaad's (ε, C)-Approximations (Remark 7) -/

section RemarkFive

/-- Kaad's **`(ε, C)`-approximation** (Remark 7) of `(T.opSys, T.lipSeminorm)` via two linear maps
`ι, φ : T.opSys →ₗ[ℂ] F` into an operator subsystem `F`:
(1) `C⁻¹ ‖a‖ ≤ ‖ι a‖ ≤ C ‖a‖` and `‖φ a‖ ≤ C ‖a‖` for all `a ∈ T.opSys`,
(2) `LinearMap.range φ` is finite-dimensional, and
(3) `‖ι a - φ a‖ ≤ ε * T.lipSeminorm a` on `T.denseSubspace`. -/
structure IsEpsCApproximation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : OperatorSystemSpectralTriple H)
    {HF : Type*} [NormedAddCommGroup HF] [InnerProductSpace ℂ HF] [CompleteSpace HF]
    (F : OperatorSubsystem (HF →L[ℂ] HF))
    (ε C : ℝ) (ι φ : T.opSys →ₗ[ℂ] F) : Prop where
  /-- Lower and upper norm comparison for `ι`. -/
  iota_bound : ∀ a : T.opSys, C⁻¹ * ‖a‖ ≤ ‖ι a‖ ∧ ‖ι a‖ ≤ C * ‖a‖
  /-- Upper norm bound for `φ`. -/
  phi_bound : ∀ a : T.opSys, ‖φ a‖ ≤ C * ‖a‖
  /-- Finite-dimensionality of `ran(φ)`. -/
  finiteDimensional_range : FiniteDimensional ℂ (LinearMap.range φ)
  /-- Lipschitz approximation estimate `‖ι(a) - φ(a)‖ ≤ ε ‖a‖_1`. -/
  approx : ∀ a : T.denseSubspace, ‖ι a - φ a‖ ≤ ε * T.lipSeminorm a

/-- **Remark 7**: for a $C^1$-approximate order isomorphism `(R_n, S_n)` with
`ran(R_n)` or `ran(S_n)` finite-dimensional, the pair `(id, S_n ∘ R_n)` is a
`(γ_n, 1)`-approximation of `(T.opSys, T.lipSeminorm)`. -/
theorem isEpsCApproximation_of_isC1ApproxOrderIso
    {Hₙ : ℕ → Type*} [∀ n, NormedAddCommGroup (Hₙ n)]
    [∀ n, InnerProductSpace ℂ (Hₙ n)] [∀ n, CompleteSpace (Hₙ n)]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Tₙ : ∀ n, OperatorSystemSpectralTriple (Hₙ n)}
    {T : OperatorSystemSpectralTriple H}
    {R : ∀ n, T.opSys →ₗ[ℂ] (Tₙ n).opSys}
    {S : ∀ n, (Tₙ n).opSys →ₗ[ℂ] T.opSys}
    {γ γ' : ℕ → ℝ} (hiso : IsC1ApproximateOrderIsoWith Tₙ T R S γ γ')
    (n : ℕ)
    (hfd : FiniteDimensional ℂ (LinearMap.range (R n)) ∨
      FiniteDimensional ℂ (LinearMap.range (S n))) :
    IsEpsCApproximation T T.opSys (γ n) 1 LinearMap.id ((S n).comp (R n)) where
  iota_bound a := by simp
  phi_bound a := by
    calc ‖(S n) (R n a)‖ ≤ ‖R n a‖ := (hiso.c1Contractive_S n).norm_le _
      _ ≤ ‖a‖ := (hiso.c1Contractive_R n).norm_le _
      _ = 1 * ‖a‖ := (one_mul _).symm
  finiteDimensional_range := by
    rcases hfd with hfdR | hfdS
    · have : FiniteDimensional ℂ (LinearMap.range (R n)) := hfdR
      let g : LinearMap.range (R n) →ₗ[ℂ] LinearMap.range ((S n).comp (R n)) :=
        { toFun := fun x ↦ ⟨S n x.1, by obtain ⟨a, ha⟩ := x.2; exact ⟨a, by simp [ha]⟩⟩
          map_add' := fun x y ↦ Subtype.ext (map_add (S n) x.1 y.1)
          map_smul' := fun c x ↦ Subtype.ext (map_smul (S n) c x.1) }
      exact Module.Finite.of_surjective g fun ⟨y, a, ha⟩ ↦
        ⟨⟨R n a, ⟨a, rfl⟩⟩, Subtype.ext ha⟩
    · have : FiniteDimensional ℂ (LinearMap.range (S n)) := hfdS
      exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range (R n) (S n))
  approx a := by
    simpa only [LinearMap.id_apply, LinearMap.comp_apply, norm_sub_rev] using
      hiso.approx_target n a

end RemarkFive

end GHConvergence

/-! ### Non-Degenerate Domain Witness (2 × 2 Toeplitz Operator System) -/

section Witness

private abbrev FinTwoH := EuclideanSpace ℂ (Fin 2)

private def toeplitzTwoOpSys : OperatorSubsystem (FinTwoH →L[ℂ] FinTwoH) where
  carrier :=
    { carrier := { T | ⟪EuclideanSpace.single 0 (1 : ℂ), T (EuclideanSpace.single 0 1)⟫_ℂ =
        ⟪EuclideanSpace.single 1 (1 : ℂ), T (EuclideanSpace.single 1 1)⟫_ℂ }
      add_mem' {T U} hT hU := by
        simp only [Set.mem_ofPred_eq, add_apply, inner_add_right] at hT hU ⊢
        rw [hT, hU]
      zero_mem' := by simp
      smul_mem' c T hT := by
        simp only [Set.mem_ofPred_eq, smul_apply, inner_smul_right] at hT ⊢
        rw [hT] }
  one_mem' := by simp
  star_mem' {T} hT := by
    change ⟪EuclideanSpace.single 0 (1 : ℂ), ContinuousLinearMap.adjoint T _⟫_ℂ =
      ⟪EuclideanSpace.single 1 (1 : ℂ), ContinuousLinearMap.adjoint T _⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm (T (EuclideanSpace.single 0 1)),
      ← inner_conj_symm (T (EuclideanSpace.single 1 1))]
    exact congrArg (starRingEnd ℂ) hT

private def diagTwoCLM : FinTwoH →L[ℂ] FinTwoH :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![0, v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }

private lemma diagTwoCLM_apply_zero (v : FinTwoH) : (diagTwoCLM v).ofLp 0 = 0 := rfl
private lemma diagTwoCLM_apply_one (v : FinTwoH) : (diagTwoCLM v).ofLp 1 = v.ofLp 1 := rfl

private lemma isSelfAdjoint_diagTwoCLM : IsSelfAdjoint diagTwoCLM := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  dsimp [diagTwoCLM]
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- Non-degenerate `2 × 2` Toeplitz operator system spectral triple on `ℂ²` with `D = diag(0, 1)`,
satisfying all axioms of Definition 1 (including `HasCompactResolvent`) and `ker [D, ·] = ℂ · 1`,
hence `AgreesWithWeakStar` by Remark 6 and non-trivial `connesDist > 0`. -/
def toeplitzTwoSpectralTriple : OperatorSystemSpectralTriple (EuclideanSpace ℂ (Fin 2)) where
  opSys := toeplitzTwoOpSys
  denseSubspace := ⊤
  dense_denseSubspace := by simp [Dense]
  dirac := (diagTwoCLM : FinTwoH →ₗ[ℂ] FinTwoH).toPMap ⊤
  isSelfAdjoint_dirac := LinearPMap.isSelfAdjoint_toPMap_top isSelfAdjoint_diagTwoCLM
  hasCompactResolvent_dirac := by
    have hD := LinearPMap.isSelfAdjoint_toPMap_top isSelfAdjoint_diagTwoCLM
    rw [hD.hasCompactResolvent_iff_isCompactOperator_resolvent (z := Complex.I)
      (by simp : RCLike.im Complex.I ≠ 0)]
    exact LinearMap.HasFiniteRange.of_finite_dom.isCompactOperator
  isOperatorLipschitz_mem x :=
    LinearPMap.IsOperatorLipschitz.toPMap_top diagTwoCLM
      ((x : toeplitzTwoOpSys) : FinTwoH →L[ℂ] FinTwoH)

private instance : FiniteDimensional ℂ toeplitzTwoSpectralTriple.opSys :=
  Module.Finite.of_injective toeplitzTwoSpectralTriple.opSys.subtypeCLM.toLinearMap
    Subtype.coe_injective

theorem toeplitzTwoSpectralTriple_agreesWithWeakStar :
    toeplitzTwoSpectralTriple.AgreesWithWeakStar := by
  refine toeplitzTwoSpectralTriple.agreesWithWeakStar_of_finiteDimensional fun x hx ↦ ?_
  let e0 : FinTwoH := EuclideanSpace.single 0 1
  let e1 : FinTwoH := EuclideanSpace.single 1 1
  have hde0 : diagTwoCLM e0 = 0 := by
    ext i; fin_cases i
    · exact diagTwoCLM_apply_zero e0
    · simp [diagTwoCLM_apply_one, e0]
  have hde1 : diagTwoCLM e1 = e1 := by
    ext i; fin_cases i
    · simp [diagTwoCLM_apply_zero, e1]
    · exact diagTwoCLM_apply_one e1
  let T : FinTwoH →L[ℂ] FinTwoH :=
    ((x : toeplitzTwoSpectralTriple.opSys) : FinTwoH →L[ℂ] FinTwoH)
  have hcomm_e0 := congrArg (fun f : FinTwoH →L[ℂ] FinTwoH ↦ f e0) hx
  have hcomm_apply (v : FinTwoH) :
      toeplitzTwoSpectralTriple.commutatorCLM x v = diagTwoCLM (T v) - T (diagTwoCLM v) := by
    let vdom : toeplitzTwoSpectralTriple.dirac.domain := ⟨v, Submodule.mem_top⟩
    have h := toeplitzTwoSpectralTriple.commutatorCLM_apply_coe x vdom
    simpa [vdom, toeplitzTwoSpectralTriple, T] using h
  rw [hcomm_apply e0, hde0, map_zero, sub_zero, zero_apply] at hcomm_e0
  have hcomm_e1 := congrArg (fun f : FinTwoH →L[ℂ] FinTwoH ↦ f e1) hx
  rw [hcomm_apply e1, hde1, zero_apply] at hcomm_e1
  have hT01 : ⟪e0, T e1⟫_ℂ = 0 := by
    have h := congrArg (fun v : FinTwoH ↦ ⟪e0, v⟫_ℂ) hcomm_e1
    have h0_eq : ⟪e0, diagTwoCLM (T e1)⟫_ℂ = 0 := by
      simp [PiLp.inner_apply, diagTwoCLM_apply_zero, e0]
    simpa [h0_eq] using h
  have hT10 : ⟪e1, T e0⟫_ℂ = 0 := by
    have h := congrArg (fun v : FinTwoH ↦ ⟪e1, v⟫_ℂ) hcomm_e0
    have h1_eq : ⟪e1, diagTwoCLM (T e0)⟫_ℂ = ⟪e1, T e0⟫_ℂ := by
      simp [PiLp.inner_apply, diagTwoCLM_apply_one, e1]
    simpa [h1_eq] using h
  let c : ℂ := ⟪e0, T e0⟫_ℂ
  have hdiag : ⟪e1, T e1⟫_ℂ = c := by
    have hprop := x.1.2
    change ⟪e0, T e0⟫_ℂ = ⟪e1, T e1⟫_ℂ at hprop
    exact hprop.symm
  refine Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext ?_⟩
  ext v i
  have hv : v = v 0 • e0 + v 1 • e1 := by ext j; fin_cases j <;> simp [e0, e1]
  have he0_eq : T e0 = c • e0 := by
    ext j; fin_cases j
    · simp [PiLp.inner_apply, e0, c]
    · simpa [PiLp.inner_apply, e0, e1] using hT10
  have he1_eq : T e1 = c • e1 := by
    ext j; fin_cases j
    · simpa [PiLp.inner_apply, e0, e1] using hT01
    · simpa [PiLp.inner_apply, e0, e1] using hdiag
  have hlhs :
      ((c • (1 : toeplitzTwoSpectralTriple.opSys) : toeplitzTwoSpectralTriple.opSys) :
        FinTwoH →L[ℂ] FinTwoH) v i = c * v i := by
    simp
  have hrhs : ((x : toeplitzTwoSpectralTriple.opSys) : FinTwoH →L[ℂ] FinTwoH) v i = T v i := rfl
  rw [hlhs, hrhs]
  conv_rhs => rw [hv, map_add, map_smul, map_smul, he0_eq, he1_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0, e1]
  fin_cases i <;> simp <;> ring

private def toeplitzVectorState (v : FinTwoH) (hv : ‖v‖ = 1) :
    toeplitzTwoSpectralTriple.opSys.stateSpace :=
  let f : toeplitzTwoSpectralTriple.opSys →ₗ[ℂ] ℂ :=
    { toFun := fun T ↦ ⟪v, ((T : toeplitzTwoOpSys) : FinTwoH →L[ℂ] FinTwoH) v⟫_ℂ
      map_add' := fun T U ↦ by simp
      map_smul' := fun c T ↦ by simp }
  have hf_bound : ∀ T : toeplitzTwoSpectralTriple.opSys, ‖f T‖ ≤ 1 * ‖T‖ := fun T ↦ by
    have h1 : ‖f T‖ ≤ ‖v‖ * ‖((T : toeplitzTwoOpSys) : FinTwoH →L[ℂ] FinTwoH) v‖ :=
      norm_inner_le_norm v _
    have h2 : ‖((T : toeplitzTwoOpSys) : FinTwoH →L[ℂ] FinTwoH) v‖ ≤ ‖T‖ * ‖v‖ :=
      ((T : toeplitzTwoOpSys) : FinTwoH →L[ℂ] FinTwoH).le_opNorm v
    rw [hv, one_mul] at h1
    rw [hv, mul_one] at h2
    exact (h1.trans h2).trans_eq (one_mul _).symm
  ⟨StrongDual.toWeakDual (f.mkContinuous 1 hf_bound),
    by
      change ⟪v, v⟫_ℂ = 1
      rw [inner_self_eq_norm_sq_to_K, hv]
      simp,
    fun T hT ↦ (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).inner_nonneg_right v⟩

theorem exists_pos_connesDist_toeplitzTwo :
    ∃ φ ψ : toeplitzTwoSpectralTriple.opSys.stateSpace,
      0 < toeplitzTwoSpectralTriple.connesDist φ.1 ψ.1 := by
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs_sq : s * s = 2⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hs_re : RCLike.re ⟪(s : ℂ), (s : ℂ)⟫_ℂ = 2⁻¹ := by
    rw [inner_self_eq_norm_sq (𝕜 := ℂ) (s : ℂ), Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
    exact hs_sq
  have hs_cc : ⟪(s : ℂ), (s : ℂ)⟫_ℂ = (2⁻¹ : ℂ) := by
    simp only [RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, hs_sq]
    norm_num
  let vPos : FinTwoH := WithLp.toLp 2 ![(s : ℂ), (s : ℂ)]
  let vNeg : FinTwoH := WithLp.toLp 2 ![(s : ℂ), -(s : ℂ)]
  have hvPos : ‖vPos‖ = 1 := by
    have hsq : ‖vPos‖ ^ 2 = 1 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) vPos]
      simp only [PiLp.inner_apply, Fin.sum_univ_two, vPos, map_add, Matrix.cons_val_zero,
        Matrix.cons_val_one, hs_re]
      norm_num
    nlinarith [norm_nonneg vPos]
  have hvNeg : ‖vNeg‖ = 1 := by
    have hsq : ‖vNeg‖ ^ 2 = 1 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) vNeg]
      simp only [PiLp.inner_apply, Fin.sum_univ_two, vNeg, map_add, Matrix.cons_val_zero,
        Matrix.cons_val_one, inner_neg_left, inner_neg_right, neg_neg, hs_re]
      norm_num
    nlinarith [norm_nonneg vNeg]
  let φ := toeplitzVectorState vPos hvPos
  let ψ := toeplitzVectorState vNeg hvNeg
  refine ⟨φ, ψ, ?_⟩
  let swapOp : FinTwoH →L[ℂ] FinTwoH :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 ![v 1, v 0]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
  have hswap0 (v : FinTwoH) : (swapOp v).ofLp 0 = v.ofLp 1 := rfl
  have hswap1 (v : FinTwoH) : (swapOp v).ofLp 1 = v.ofLp 0 := rfl
  have hswap_mem : swapOp ∈ toeplitzTwoSpectralTriple.opSys := by
    change ⟪EuclideanSpace.single 0 (1 : ℂ), swapOp (EuclideanSpace.single 0 1)⟫_ℂ =
      ⟪EuclideanSpace.single 1 (1 : ℂ), swapOp (EuclideanSpace.single 1 1)⟫_ℂ
    simp [PiLp.inner_apply, hswap0, hswap1]
  let x : toeplitzTwoSpectralTriple.denseSubspace :=
    ⟨⟨swapOp, hswap_mem⟩, by dsimp only [toeplitzTwoSpectralTriple]; exact Submodule.mem_top⟩
  have hx_lip : toeplitzTwoSpectralTriple.lipSeminorm x ≤ 1 := by
    rw [toeplitzTwoSpectralTriple.lipSeminorm_of_mem x.2]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have hcomm : toeplitzTwoSpectralTriple.commutatorCLM x v =
        diagTwoCLM (swapOp v) - swapOp (diagTwoCLM v) := by
      let vdom : toeplitzTwoSpectralTriple.dirac.domain := ⟨v, Submodule.mem_top⟩
      have h := toeplitzTwoSpectralTriple.commutatorCLM_apply_coe x vdom
      simpa [vdom, toeplitzTwoSpectralTriple, x] using h
    rw [hcomm, one_mul]
    have hsq : ‖diagTwoCLM (swapOp v) - swapOp (diagTwoCLM v)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
      simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, diagTwoCLM_apply_zero,
        diagTwoCLM_apply_one, hswap0, hswap1, zero_sub, sub_zero, inner_neg_left, inner_neg_right,
        neg_neg, map_add, add_comm]
    nlinarith [norm_nonneg (diagTwoCLM (swapOp v) - swapOp (diagTwoCLM v)), norm_nonneg v]
  have hfin := toeplitzTwoSpectralTriple_agreesWithWeakStar.1 φ.1 φ.2 ψ.1 ψ.2
  have hge := toeplitzTwoSpectralTriple.norm_sub_le_connesDist hfin hx_lip
  have hval : ‖φ.1 (x : toeplitzTwoSpectralTriple.opSys) -
      ψ.1 (x : toeplitzTwoSpectralTriple.opSys)‖ = 2 := by
    have hφ : φ.1 (x : toeplitzTwoSpectralTriple.opSys) = 1 := by
      change ⟪vPos, swapOp vPos⟫_ℂ = 1
      simp only [PiLp.inner_apply, Fin.sum_univ_two, hswap0, hswap1, vPos, Matrix.cons_val_zero,
        Matrix.cons_val_one, hs_cc]
      norm_num
    have hψ : ψ.1 (x : toeplitzTwoSpectralTriple.opSys) = -1 := by
      change ⟪vNeg, swapOp vNeg⟫_ℂ = -1
      simp only [PiLp.inner_apply, Fin.sum_univ_two, hswap0, hswap1, vNeg, Matrix.cons_val_zero,
        Matrix.cons_val_one, inner_neg_left, inner_neg_right, hs_cc]
      norm_num
    rw [hφ, hψ]
    norm_num
  linarith

end Witness

end

end Papers.arxiv_2005_08544
