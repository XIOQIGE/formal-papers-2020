module

/- Source paper attribution (adapted work):
   Adapted from: Changjie Fang, Ruirui Zhang, and Shenglan Chen, "An inertial Tseng's
   extragradient method for solving multi-valued variational inequalities with one
   projection", arXiv:2011.12825 (v1), https://arxiv.org/abs/2011.12825.
   Copyright (c) 2020 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied. See
   README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import TauCeti.Analysis.Convex.SubgradientImage

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Preliminaries for Multi-Valued Variational Inequalities

Foundational definitions and auxiliary results for multi-valued variational inequalities
$\mathrm{MVI}(A, C)$ on real inner product and Hilbert spaces (including
`EuclideanSpace ℝ (Fin n)`), adapting Sections 1 and 2 of Fang, Zhang, and Chen,
*An inertial Tseng's extragradient method for solving multi-valued variational inequalities with
one projection* (`arXiv:2011.12825v1`):

1. **Multi-valued variational inequalities**: solution pairs (`IsMVISolutionPair`), solutions
   (`IsMVISolution`), the solution set (`mviSolutionSet`), and reduction of single-valued lifts
   `MonotoneOperator.ofFun F` to `GameTheory.IsVariationalInequalitySol`.
2. **Set-valued continuity and Aubin–Ekeland properties**: continuity of correspondences
   (`IsSetValuedContinuousWithinAt`, `IsSetValuedContinuousOn`, `IsSetValuedContinuousAt`,
   `IsSetValuedContinuous`), sequential characterizations of lower hemicontinuity, closed-graph
   convergence under upper hemicontinuity, and compactness/boundedness of images of compact sets
   and bounded sequences.
3. **Convex sublevel sets and subdifferentials**: sublevel constraint sets `sublevelSet g`,
   convex subdifferentials `convexSubdiff g`, equivalence with `TauCeti.subdifferential`,
   continuity, closedness, local boundedness, and nonemptiness on finite-dimensional spaces.
4. **Monotonicity, pseudomonotonicity, and the Minty solution property**: set-valued monotonicity
   (`IsSetMonotoneOn`), pseudomonotonicity (`IsSetPseudomonotoneOn`), the Minty dual inequality
   over the solution set (`HasMintySolutionProperty`), and the implication chain
   `IsSetMonotoneOn → IsSetPseudomonotoneOn → HasMintySolutionProperty`.
5. **Metric projections and projected residuals**: agreement of `Metric.nearestPointProj` with
   `GameTheory.hilbertProjection`, obtuse-angle and three-point squared-norm projection
   inequalities, the projected residual `projResidual`, fixed-point characterization of
   $\mathrm{MVI}(A, C)$ solutions for positive step sizes, and residual step-size scaling bounds.
6. **Hilbert-space norm identities, inertial scalar recurrences, and Opial's principle**: affine
   combination squared-norm identities, the Alvarez–Attouch inertial scalar convergence theorem,
   and Opial's weak and finite-dimensional strong convergence theorems.

## Main declarations

- `IsMVISolutionPair`, `IsMVISolution`, `mviSolutionSet`, `mviSolutionSet_subset`,
  `isMVISolutionPair_ofFun_iff`, `isMVISolution_ofFun_iff`, `mviSolutionSet_ofFun`.
- `IsSetValuedContinuousWithinAt`, `IsSetValuedContinuousOn`, `IsSetValuedContinuousAt`,
  `IsSetValuedContinuous`, `lowerHemicontinuousAt_iff_eventually_seq`,
  `lowerHemicontinuousAt_iff_seq`, `lowerHemicontinuousWithinAt_iff_eventually_seq`,
  `lowerHemicontinuousWithinAt_iff_seq`, `mem_of_upperHemicontinuousAt_of_tendsto`,
  `mem_of_upperHemicontinuousAt_of_isCompact_of_tendsto`,
  `mem_of_upperHemicontinuousWithinAt_of_tendsto`, `IsCompact.biUnion_of_upperHemicontinuousOn`,
  `IsCompact.biUnion_of_upperHemicontinuousAt`,
  `IsCompact.isBounded_biUnion_of_upperHemicontinuousOn`,
  `IsCompact.isBounded_biUnion_of_upperHemicontinuousAt`,
  `isBounded_iUnion_of_upperHemicontinuous`, `isBounded_range_of_upperHemicontinuous`,
  `isBounded_iUnion_of_upperHemicontinuousOn`, `isBounded_range_of_upperHemicontinuousOn`.
- `sublevelSet`, `convex_sublevelSet`, `isClosed_sublevelSet`, `continuous_of_convexOn_univ`,
  `isClosed_sublevelSet_of_convexOn_univ`, `isComplete_sublevelSet_of_convexOn_univ`,
  `convexSubdiff`, `convexSubdiff_eq_subdifferential`, `isClosed_convexSubdiff`,
  `convex_convexSubdiff`, `isSetMonotone_convexSubdiff`, `isClosed_graph_convexSubdiff`,
  `mul_norm_le_of_mem_convexSubdiff`, `exists_norm_le_of_mem_convexSubdiff`,
  `isCompact_biUnion_convexSubdiff`, `convexSubdiff_nonempty`.
- `IsSetMonotoneOn`, `IsSetPseudomonotoneOn`, `HasMintySolutionProperty`,
  `IsSetMonotoneOn.isSetPseudomonotoneOn`, `IsSetPseudomonotoneOn.hasMintySolutionProperty`.
- `nearestPointProj_eq_hilbertProjection_of_isComplete`, `nearestPointProj_eq_hilbertProjection`,
  `nearestPointProj_mem_of_isClosed_convex`, `eq_nearestPointProj_iff`,
  `lipschitzWith_one_nearestPointProj`, `continuous_nearestPointProj`,
  `inner_sub_nearestPointProj_le_zero`, `norm_nearestPointProj_sub_sq_le`, `projResidual`,
  `continuous_projResidual`, `isMVISolutionPair_iff_projResidual_eq_zero`,
  `isMVISolutionPair_of_projResidual_eq_zero`, `isMVISolution_of_projResidual_eq_zero`,
  `projResidual_nonpos_counterexample`, `projResidual_norm_mono_and_scale`,
  `min_mul_norm_projResidual_one_le`, `norm_projResidual_le_max_mul_one`,
  `projResidual_norm_bounds`.
- `norm_smul_add_one_sub_smul_sq`, `norm_one_add_smul_sub_smul_sq`, `norm_add_smul_sub_sub_sq`,
  `summable_posPart_sub_and_exists_tendsto_of_inertial_rec`, `summable_posPart_sub_of_inertial_rec`,
  `exists_tendsto_of_inertial_rec`, `eq_of_tendsto_subseq_toWeakSpace_of_forall_norm_tendsto`,
  `existsUnique_mem_and_tendsto_toWeakSpace_of_forall_norm_tendsto`,
  `exists_mem_and_tendsto_toWeakSpace_of_forall_norm_tendsto`, `tendsto_toWeakSpace_iff_tendsto`,
  `exists_mem_and_tendsto_of_forall_norm_tendsto`,
  `tendsto_of_subseq_tendsto_of_exists_tendsto_norm_sub`.

## Source correspondence

Anchored to `An_inertial_Tseng_method.tex` (`arXiv:2011.12825v1`):

- Section 1 (Eq. (1.1), lines 83–88, and line 144): `IsMVISolutionPair`,
  `isMVISolutionPair_def`, `isMVISolutionPair_iff`, `IsMVISolution`, `isMVISolution_def`,
  `isMVISolution_iff`, `isMVISolution_iff_exists`, `mviSolutionSet`, `mviSolutionSet_def`,
  `mem_mviSolutionSet_iff`, `mviSolutionSet_subset`, `isMVISolutionPair_ofFun_iff`,
  `isMVISolution_ofFun_iff`, `mviSolutionSet_ofFun`.
- Section 2 (line 120) and Section 3 (Theorem 3.1, line 538, citing
  Aubin–Ekeland Propositions 3.7 and 3.11): `IsSetValuedContinuousWithinAt`,
  `IsSetValuedContinuousOn`, `IsSetValuedContinuousAt`, `IsSetValuedContinuous`,
  `lowerHemicontinuousAt_iff_eventually_seq`, `lowerHemicontinuousAt_iff_seq`,
  `lowerHemicontinuousWithinAt_iff_eventually_seq`, `lowerHemicontinuousWithinAt_iff_seq`,
  `mem_of_upperHemicontinuousAt_of_tendsto`, `mem_of_upperHemicontinuousAt_of_isCompact_of_tendsto`,
  `mem_of_upperHemicontinuousWithinAt_of_tendsto`, `IsCompact.biUnion_of_upperHemicontinuousOn`,
  `IsCompact.biUnion_of_upperHemicontinuousAt`,
  `IsCompact.isBounded_biUnion_of_upperHemicontinuousOn`,
  `IsCompact.isBounded_biUnion_of_upperHemicontinuousAt`,
  `isBounded_iUnion_of_upperHemicontinuous`, `isBounded_range_of_upperHemicontinuous`,
  `isBounded_iUnion_of_upperHemicontinuousOn`, `isBounded_range_of_upperHemicontinuousOn`.
- Section 2 (lines 122–129): `sublevelSet`, `convex_sublevelSet`, `isClosed_sublevelSet`,
  `continuous_of_convexOn_univ`, `isClosed_sublevelSet_of_convexOn_univ`,
  `isComplete_sublevelSet_of_convexOn_univ`, `convexSubdiff`, `convexSubdiff_eq_subdifferential`,
  `isClosed_convexSubdiff`, `convex_convexSubdiff`, `isSetMonotone_convexSubdiff`,
  `isClosed_graph_convexSubdiff`, `mul_norm_le_of_mem_convexSubdiff`,
  `exists_norm_le_of_mem_convexSubdiff`, `isCompact_biUnion_convexSubdiff`,
  `convexSubdiff_nonempty`.
- Section 2 (Eqs. (2.1)–(2.2), lines 131–151): `IsSetMonotoneOn`,
  `IsSetPseudomonotoneOn`, `HasMintySolutionProperty`, `IsSetMonotoneOn.isSetPseudomonotoneOn`,
  `IsSetPseudomonotoneOn.hasMintySolutionProperty`, `isSetMonotoneOn_convexSubdiff`.
- Lemma 2.1 (lines 159–164): `nearestPointProj_eq_hilbertProjection`,
  `inner_sub_nearestPointProj_le_zero`, `norm_nearestPointProj_sub_sq_le`.
- Proposition 2.1 (lines 171–175): `projResidual`, `continuous_projResidual`,
  `isMVISolutionPair_iff_projResidual_eq_zero`, `isMVISolutionPair_of_projResidual_eq_zero`,
  `isMVISolution_of_projResidual_eq_zero`, `projResidual_nonpos_counterexample`.
- Proposition 2.2 (lines 176–180): `projResidual_norm_mono_and_scale`,
  `min_mul_norm_projResidual_one_le`, `norm_projResidual_le_max_mul_one`,
  `projResidual_norm_bounds`.
- Lemma 2.2 (lines 181–185) and Section 3 (Eq. (3.16), lines 398–404):
  `norm_smul_add_one_sub_smul_sq`, `norm_one_add_smul_sub_smul_sq`, `norm_add_smul_sub_sub_sq`.
- Lemma 2.3 (lines 187–196):
  `summable_posPart_sub_and_exists_tendsto_of_inertial_rec`,
  `summable_posPart_sub_of_inertial_rec`, `exists_tendsto_of_inertial_rec`.
- Lemma 2.4 (lines 197–202):
  `eq_of_tendsto_subseq_toWeakSpace_of_forall_norm_tendsto`,
  `existsUnique_mem_and_tendsto_toWeakSpace_of_forall_norm_tendsto`,
  `exists_mem_and_tendsto_toWeakSpace_of_forall_norm_tendsto`,
  `tendsto_toWeakSpace_iff_tendsto`, `exists_mem_and_tendsto_of_forall_norm_tendsto`,
  `tendsto_of_subseq_tendsto_of_exists_tendsto_norm_sub`.
-/

@[expose] public section

open Bornology Filter MonotoneOperator Set Topology
open scoped InnerProductSpace

namespace Papers.«arxiv_2011_12825»

/-! ### 1. Multi-Valued Variational Inequality $\mathrm{MVI}(A, C)$ -/

section MVIDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A pair `(xStar, wStar)` solves the multi-valued variational inequality $\mathrm{MVI}(A, C)$ if
`xStar ∈ C`, `wStar ∈ A xStar`, and `0 ≤ inner ℝ wStar (y - xStar)` for all `y ∈ C`. -/
def IsMVISolutionPair (C : Set E) (A : E → Set E) (xStar wStar : E) : Prop :=
  xStar ∈ C ∧ wStar ∈ A xStar ∧ ∀ y ∈ C, 0 ≤ inner ℝ wStar (y - xStar)
theorem isMVISolutionPair_def (C : Set E) (A : E → Set E) (xStar wStar : E) :
    IsMVISolutionPair C A xStar wStar =
      (xStar ∈ C ∧ wStar ∈ A xStar ∧ ∀ y ∈ C, 0 ≤ inner ℝ wStar (y - xStar)) := rfl
@[simp, grind =] theorem isMVISolutionPair_iff {C : Set E} {A : E → Set E} {xStar wStar : E} :
    IsMVISolutionPair C A xStar wStar ↔
      xStar ∈ C ∧ wStar ∈ A xStar ∧ ∀ y ∈ C, 0 ≤ inner ℝ wStar (y - xStar) := Iff.rfl

/-- First projection of `IsMVISolutionPair`: the base point belongs to `C`. -/
theorem IsMVISolutionPair.mem_set {C : Set E} {A : E → Set E} {xStar wStar : E}
    (h : IsMVISolutionPair C A xStar wStar) : xStar ∈ C := h.1
/-- Second projection of `IsMVISolutionPair`: the certificate belongs to `A xStar`. -/
theorem IsMVISolutionPair.mem_op {C : Set E} {A : E → Set E} {xStar wStar : E}
    (h : IsMVISolutionPair C A xStar wStar) : wStar ∈ A xStar := h.2.1
/-- Variational inequality condition for an `IsMVISolutionPair`. -/
theorem IsMVISolutionPair.inner_nonneg {C : Set E} {A : E → Set E} {xStar wStar y : E}
    (h : IsMVISolutionPair C A xStar wStar) (hy : y ∈ C) : 0 ≤ inner ℝ wStar (y - xStar) :=
  h.2.2 y hy

/-- A point `xStar : E` solves the multi-valued variational inequality $\mathrm{MVI}(A, C)$ if
there exists `wStar : E` such that `IsMVISolutionPair C A xStar wStar`. -/
def IsMVISolution (C : Set E) (A : E → Set E) (xStar : E) : Prop :=
  ∃ wStar, IsMVISolutionPair C A xStar wStar
theorem isMVISolution_def (C : Set E) (A : E → Set E) (xStar : E) :
    IsMVISolution C A xStar = (∃ wStar, IsMVISolutionPair C A xStar wStar) := rfl
@[simp, grind =] theorem isMVISolution_iff {C : Set E} {A : E → Set E} {xStar : E} :
    IsMVISolution C A xStar ↔ ∃ wStar, IsMVISolutionPair C A xStar wStar := Iff.rfl

/-- Expanded existential characterization of `MonotoneOperator.IsMVISolution`. -/
theorem isMVISolution_iff_exists {C : Set E} {A : E → Set E} {xStar : E} :
    IsMVISolution C A xStar ↔
      xStar ∈ C ∧ ∃ wStar ∈ A xStar, ∀ y ∈ C, 0 ≤ inner ℝ wStar (y - xStar) := by
  simp only [isMVISolution_iff, isMVISolutionPair_iff]
  exact ⟨fun ⟨w, hx, hw, h⟩ ↦ ⟨hx, w, hw, h⟩, fun ⟨hx, w, hw, h⟩ ↦ ⟨w, hx, hw, h⟩⟩

/-- Any `IsMVISolutionPair` witnesses `IsMVISolution` at its first component. -/
theorem IsMVISolutionPair.isMVISolution {C : Set E} {A : E → Set E} {xStar wStar : E}
    (h : IsMVISolutionPair C A xStar wStar) : IsMVISolution C A xStar := ⟨wStar, h⟩
/-- Every solution of $\mathrm{MVI}(A, C)$ belongs to `C`. -/
theorem IsMVISolution.mem_set {C : Set E} {A : E → Set E} {xStar : E}
    (h : IsMVISolution C A xStar) : xStar ∈ C := by obtain ⟨_, hx⟩ := h; exact hx.mem_set

/-- The solution set $S = \{x^\ast \mid \mathrm{IsMVISolution}(C, A, x^\ast)\}$ of
$\mathrm{MVI}(A, C)$. -/
def mviSolutionSet (C : Set E) (A : E → Set E) : Set E := {xStar | IsMVISolution C A xStar}
theorem mviSolutionSet_def (C : Set E) (A : E → Set E) :
    mviSolutionSet C A = {xStar | IsMVISolution C A xStar} := rfl
@[simp, grind =] theorem mem_mviSolutionSet_iff {C : Set E} {A : E → Set E} {xStar : E} :
    xStar ∈ mviSolutionSet C A ↔ IsMVISolution C A xStar := Iff.rfl

/-- Every point of `mviSolutionSet C A` lies in the constraint set `C`. -/
theorem mviSolutionSet_subset (C : Set E) (A : E → Set E) : mviSolutionSet C A ⊆ C :=
  fun _ hx ↦ hx.mem_set

/-- For a single-valued operator lifted via `MonotoneOperator.ofFun F`, `(xStar, wStar)` solves
$\mathrm{MVI}(\mathrm{ofFun}(F), C)$ if and only if `wStar = F xStar` and `xStar` solves the
classical Stampacchia variational inequality `GameTheory.IsVariationalInequalitySol C F xStar`. -/
theorem isMVISolutionPair_ofFun_iff {C : Set E} {F : E → E} {xStar wStar : E} :
    IsMVISolutionPair C (ofFun F) xStar wStar ↔
      wStar = F xStar ∧ GameTheory.IsVariationalInequalitySol C F xStar := by
  simp only [isMVISolutionPair_iff, mem_ofFun_iff, GameTheory.isVariationalInequalitySol_iff]
  exact ⟨fun ⟨hx, hw, h⟩ ↦ ⟨hw, hx, hw ▸ h⟩, fun ⟨hw, hx, h⟩ ↦ ⟨hx, hw, hw.symm ▸ h⟩⟩

/-- For a single-valued operator lifted via `MonotoneOperator.ofFun F`, `IsMVISolution` reduces to
the classical Stampacchia variational inequality `GameTheory.IsVariationalInequalitySol`. -/
theorem isMVISolution_ofFun_iff {C : Set E} {F : E → E} {xStar : E} :
    IsMVISolution C (ofFun F) xStar ↔ GameTheory.IsVariationalInequalitySol C F xStar := by simp

/-- The solution set of `ofFun F` on `C` coincides with the set of Stampacchia variational
inequality solutions of `F` on `C`. -/
@[simp] theorem mviSolutionSet_ofFun (C : Set E) (F : E → E) :
    mviSolutionSet C (ofFun F) = {xStar | GameTheory.IsVariationalInequalitySol C F xStar} := by
  ext xStar; simp

end MVIDefs

/-! ### 2. Set-Valued Continuity and Aubin–Ekeland Properties -/

section SetValuedContinuityDefs

variable {E : Type*} [TopologicalSpace E]

/-- A set-valued mapping `A : E → Set E` is continuous within `C` at `x` if it is both upper
hemicontinuous within `C` at `x` and lower hemicontinuous within `C` at `x`. -/
def IsSetValuedContinuousWithinAt (A : E → Set E) (C : Set E) (x : E) : Prop :=
  UpperHemicontinuousWithinAt A C x ∧ LowerHemicontinuousWithinAt A C x
theorem isSetValuedContinuousWithinAt_def (A : E → Set E) (C : Set E) (x : E) :
    IsSetValuedContinuousWithinAt A C x =
      (UpperHemicontinuousWithinAt A C x ∧ LowerHemicontinuousWithinAt A C x) := rfl
@[simp, grind =] theorem isSetValuedContinuousWithinAt_iff {A : E → Set E} {C : Set E} {x : E} :
    IsSetValuedContinuousWithinAt A C x ↔
      UpperHemicontinuousWithinAt A C x ∧ LowerHemicontinuousWithinAt A C x := Iff.rfl

/-- A set-valued mapping `A : E → Set E` is continuous on `C` if it is both upper hemicontinuous
on `C` and lower hemicontinuous on `C`. -/
def IsSetValuedContinuousOn (A : E → Set E) (C : Set E) : Prop :=
  UpperHemicontinuousOn A C ∧ LowerHemicontinuousOn A C
theorem isSetValuedContinuousOn_def (A : E → Set E) (C : Set E) :
    IsSetValuedContinuousOn A C = (UpperHemicontinuousOn A C ∧ LowerHemicontinuousOn A C) := rfl
@[simp, grind =] theorem isSetValuedContinuousOn_iff {A : E → Set E} {C : Set E} :
    IsSetValuedContinuousOn A C ↔ UpperHemicontinuousOn A C ∧ LowerHemicontinuousOn A C := Iff.rfl

/-- A set-valued mapping `A : E → Set E` is continuous at `x` if it is both upper hemicontinuous
at `x` and lower hemicontinuous at `x`. -/
def IsSetValuedContinuousAt (A : E → Set E) (x : E) : Prop :=
  UpperHemicontinuousAt A x ∧ LowerHemicontinuousAt A x
theorem isSetValuedContinuousAt_def (A : E → Set E) (x : E) :
    IsSetValuedContinuousAt A x = (UpperHemicontinuousAt A x ∧ LowerHemicontinuousAt A x) := rfl
@[simp, grind =] theorem isSetValuedContinuousAt_iff {A : E → Set E} {x : E} :
    IsSetValuedContinuousAt A x ↔ UpperHemicontinuousAt A x ∧ LowerHemicontinuousAt A x := Iff.rfl

/-- A set-valued mapping `A : E → Set E` is globally continuous if it is both upper hemicontinuous
and lower hemicontinuous on `E`. -/
def IsSetValuedContinuous (A : E → Set E) : Prop :=
  UpperHemicontinuous A ∧ LowerHemicontinuous A
theorem isSetValuedContinuous_def (A : E → Set E) :
    IsSetValuedContinuous A = (UpperHemicontinuous A ∧ LowerHemicontinuous A) := rfl
@[simp, grind =] theorem isSetValuedContinuous_iff {A : E → Set E} :
    IsSetValuedContinuous A ↔ UpperHemicontinuous A ∧ LowerHemicontinuous A := Iff.rfl

/-- Ambient set-valued continuity at `x` implies set-valued continuity within any subset `C`. -/
theorem IsSetValuedContinuousAt.isSetValuedContinuousWithinAt {A : E → Set E} {x : E}
    (h : IsSetValuedContinuousAt A x) (C : Set E) : IsSetValuedContinuousWithinAt A C x :=
  ⟨h.1.upperHemicontinuousWithinAt C, h.2.lowerHemicontinuousWithinAt C⟩

/-- Global set-valued continuity implies set-valued continuity at every point `x`. -/
theorem IsSetValuedContinuous.isSetValuedContinuousAt {A : E → Set E}
    (h : IsSetValuedContinuous A) (x : E) : IsSetValuedContinuousAt A x :=
  ⟨h.1.upperHemicontinuousAt x, h.2.lowerHemicontinuousAt x⟩

/-- Global set-valued continuity implies set-valued continuity on every subset `C`. -/
theorem IsSetValuedContinuous.isSetValuedContinuousOn {A : E → Set E}
    (h : IsSetValuedContinuous A) (C : Set E) : IsSetValuedContinuousOn A C :=
  ⟨h.1.upperHemicontinuousOn C, h.2.lowerHemicontinuousOn C⟩

/-- Set-valued continuity on `C` restricts to any subset `D ⊆ C`. -/
theorem IsSetValuedContinuousOn.mono {A : E → Set E} {C D : Set E}
    (h : IsSetValuedContinuousOn A C) (hDC : D ⊆ C) : IsSetValuedContinuousOn A D :=
  ⟨h.1.mono hDC, h.2.mono hDC⟩

/-- Pointwise characterization of `IsSetValuedContinuousOn` in terms of
`IsSetValuedContinuousWithinAt`. -/
theorem isSetValuedContinuousOn_iff_forall {A : E → Set E} {C : Set E} :
    IsSetValuedContinuousOn A C ↔ ∀ x ∈ C, IsSetValuedContinuousWithinAt A C x :=
  ⟨fun h x hx ↦ ⟨h.1 x hx, h.2 x hx⟩, fun h ↦ ⟨fun x hx ↦ (h x hx).1, fun x hx ↦ (h x hx).2⟩⟩

/-- For a single-valued lift `ofFun F`, set-valued continuity on `C` is equivalent to
`ContinuousOn F C`. -/
theorem isSetValuedContinuousOn_ofFun_iff {F : E → E} {C : Set E} :
    IsSetValuedContinuousOn (ofFun F) C ↔ ContinuousOn F C := by
  have heq : ofFun F = fun x ↦ {F x} := funext (ofFun_def F)
  rw [heq, isSetValuedContinuousOn_iff, upperHemicontinuousOn_singleton_iff,
    lowerHemicontinuousOn_singleton_iff, and_self]

/-- For a single-valued lift `ofFun F`, global set-valued continuity is equivalent to
`Continuous F`. -/
theorem isSetValuedContinuous_ofFun_iff {F : E → E} :
    IsSetValuedContinuous (ofFun F) ↔ Continuous F := by
  have heq : ofFun F = fun x ↦ {F x} := funext (ofFun_def F)
  rw [heq, isSetValuedContinuous_iff, upperHemicontinuous_singleton_iff,
    lowerHemicontinuous_singleton_iff, and_self]

/-- Compactness of the image of a compact set `K` under a correspondence `A` that is upper
hemicontinuous on `K` with compact values on `K`. -/
theorem IsCompact.biUnion_of_upperHemicontinuousOn {A : E → Set E} {K : Set E}
    (hK : IsCompact K) (hA : UpperHemicontinuousOn A K) (hcomp : ∀ x ∈ K, IsCompact (A x)) :
    IsCompact (⋃ x ∈ K, A x) := by
  classical
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hU hcov ↦ ?_
  have hex_sub (x : K) : ∃ F : Finset ι, A x.1 ⊆ ⋃ i ∈ F, U i :=
    (hcomp x.1 x.2).elim_finite_subcover U hU fun z hz ↦ hcov (mem_biUnion x.2 hz)
  choose F hF using hex_sub
  have hex_open (x : K) : ∃ W : Set E, IsOpen W ∧ x.1 ∈ W ∧
      ∀ y ∈ W ∩ K, A y ⊆ ⋃ i ∈ F x, U i := by
    have hopen_F : IsOpen (⋃ i ∈ F x, U i) := isOpen_biUnion fun i _ ↦ hU i
    have hev : ∀ᶠ y in 𝓝[K] x.1, A y ⊆ ⋃ i ∈ F x, U i :=
      upperHemicontinuousWithinAt_iff_forall_isOpen.mp (hA x.1 x.2) _ hopen_F (hF x)
    obtain ⟨W, hW_open, hxW, hW_sub⟩ := mem_nhdsWithin.mp hev
    exact ⟨W, hW_open, hxW, fun y hy ↦ hW_sub hy⟩
  choose W hW_open hxW hW_sub using hex_open
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover W hW_open fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩
  refine ⟨S.biUnion F, fun z hz ↦ ?_⟩
  obtain ⟨y, hyK, hzy⟩ := mem_iUnion₂.mp hz
  obtain ⟨x, hxS, hyW⟩ := mem_iUnion₂.mp (hS hyK)
  obtain ⟨i, hiF, hzi⟩ := mem_iUnion₂.mp (hW_sub x y ⟨hyW, hyK⟩ hzy)
  exact mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨x, hxS, hiF⟩, hzi⟩

/-- Compactness of the image of a compact set `K` under a correspondence `A` that is upper
hemicontinuous at each point of `K` with compact values on `K`. -/
theorem IsCompact.biUnion_of_upperHemicontinuousAt {A : E → Set E} {K : Set E}
    (hK : IsCompact K) (hA : ∀ x ∈ K, UpperHemicontinuousAt A x)
    (hcomp : ∀ x ∈ K, IsCompact (A x)) : IsCompact (⋃ x ∈ K, A x) :=
  IsCompact.biUnion_of_upperHemicontinuousOn hK
    (fun x hx ↦ (hA x hx).upperHemicontinuousWithinAt K) hcomp

end SetValuedContinuityDefs

section SetValuedContinuityMetric

variable {E : Type*} [MetricSpace E]

/-- Sequential characterization of `LowerHemicontinuousAt` with eventual membership: `A` is lower
hemicontinuous at `x` if and only if for every sequence `u` converging to `x` and every `y ∈ A x`,
there exists a sequence `v` converging to `y` with `v n ∈ A (u n)` eventually. -/
theorem lowerHemicontinuousAt_iff_eventually_seq {A : E → Set E} {x : E} :
    LowerHemicontinuousAt A x ↔
      ∀ u : ℕ → E, Tendsto u atTop (𝓝 x) → ∀ y ∈ A x,
        ∃ v : ℕ → E, (∀ᶠ n in atTop, v n ∈ A (u n)) ∧ Tendsto v atTop (𝓝 y) := by
  refine ⟨fun hA u hu y hy ↦ hA.exists_seq_tendsto hu hy, fun h ↦ ?_⟩
  rw [lowerHemicontinuousAt_iff]
  intro U hU ⟨y, hyA, hyU⟩
  by_contra hc
  rw [Filter.not_eventually] at hc
  obtain ⟨u, hu, huU⟩ := exists_seq_forall_of_frequently hc
  obtain ⟨v, hv_mem, hv_lim⟩ := h u hu y hyA
  obtain ⟨n, hnA, hnU⟩ := (hv_mem.and (hv_lim.eventually (hU.mem_nhds hyU))).exists
  exact huU n ⟨v n, hnA, hnU⟩

/-- Sequential characterization of `LowerHemicontinuousAt` for a correspondence `A` with nonempty
values: `A` is lower hemicontinuous at `x` if and only if for every sequence `u` converging to `x`
and every `y ∈ A x`, there exists a sequence `v` with `v n ∈ A (u n)` for all `n` converging to
`y`. -/
theorem lowerHemicontinuousAt_iff_seq {A : E → Set E} (hA_ne : ∀ z, (A z).Nonempty) {x : E} :
    LowerHemicontinuousAt A x ↔
      ∀ u : ℕ → E, Tendsto u atTop (𝓝 x) → ∀ y ∈ A x,
        ∃ v : ℕ → E, (∀ n, v n ∈ A (u n)) ∧ Tendsto v atTop (𝓝 y) := by
  rw [lowerHemicontinuousAt_iff_eventually_seq]
  refine ⟨fun h u hu y hy ↦ ?_, fun h u hu y hy ↦ ?_⟩
  · classical
    obtain ⟨w, hw_ev, hw_lim⟩ := h u hu y hy
    refine ⟨fun n ↦ if w n ∈ A (u n) then w n else (hA_ne (u n)).some, fun n ↦ ?_, ?_⟩
    · dsimp only
      by_cases hmem : w n ∈ A (u n)
      · simp [hmem]
      · simp [hmem, (hA_ne (u n)).some_mem]
    · exact hw_lim.congr' (hw_ev.mono fun n hn ↦ by simp [hn])
  · obtain ⟨v, hv_mem, hv_lim⟩ := h u hu y hy
    exact ⟨v, Eventually.of_forall hv_mem, hv_lim⟩

/-- Sequential characterization of `LowerHemicontinuousWithinAt` with eventual membership: `A` is
lower hemicontinuous within `C` at `x` if and only if for every sequence `u` in `C` converging to
`x` and every `y ∈ A x`, there exists a sequence `v` converging to `y` with `v n ∈ A (u n)`
eventually. -/
theorem lowerHemicontinuousWithinAt_iff_eventually_seq {A : E → Set E} {C : Set E} {x : E} :
    LowerHemicontinuousWithinAt A C x ↔
      ∀ u : ℕ → E, (∀ n, u n ∈ C) → Tendsto u atTop (𝓝 x) → ∀ y ∈ A x,
        ∃ v : ℕ → E, (∀ᶠ n in atTop, v n ∈ A (u n)) ∧ Tendsto v atTop (𝓝 y) := by
  refine ⟨fun hA u huC hu y hy ↦ ?_, fun h ↦ ?_⟩
  · classical
    have hu_nhds : Tendsto u atTop (𝓝[C] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall huC⟩
    obtain ⟨U, hU, hUbasis⟩ := (nhds_basis_opens y).exists_antitone_subbasis
    have hev (k : ℕ) : ∀ᶠ n in atTop, (A (u n) ∩ U k).Nonempty :=
      hu_nhds.eventually <|
        (lowerHemicontinuousWithinAt_iff.mp hA) (U k) (hU k).2 ⟨y, hy, (hU k).1⟩
    let g : ℕ → ℕ := fun n ↦ Nat.findGreatest (fun k ↦ (A (u n) ∩ U k).Nonempty) n
    have key (n k : ℕ) (hkn : k ≤ n) (hk : (A (u n) ∩ U k).Nonempty) :
        (A (u n) ∩ U (g n)).Nonempty :=
      Nat.findGreatest_spec (P := fun k ↦ (A (u n) ∩ U k).Nonempty) hkn hk
    let v : ℕ → E := fun n ↦ if hn : (A (u n) ∩ U (g n)).Nonempty then hn.some else y
    have hv (n : ℕ) (hn : (A (u n) ∩ U (g n)).Nonempty) : v n ∈ A (u n) ∩ U (g n) := by
      simpa only [v, dite_eq_left hn] using hn.some_mem
    refine ⟨v, (hev 0).mono fun n hn ↦ (hv n (key n 0 (Nat.zero_le n) hn)).1, ?_⟩
    rw [hUbasis.tendsto_right_iff]
    intro k _
    filter_upwards [hev k, eventually_ge_atTop k] with n hk hkn
    exact hUbasis.antitone (Nat.le_findGreatest hkn hk) (hv n (key n k hkn hk)).2
  · rw [lowerHemicontinuousWithinAt_iff]
    intro U hU ⟨y, hyA, hyU⟩
    by_contra hc
    rw [Filter.not_eventually] at hc
    have hc' : ∃ᶠ x' in 𝓝[C] x, x' ∈ C ∧ ¬(A x' ∩ U).Nonempty :=
      hc.and_eventually self_mem_nhdsWithin |>.mono fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
    obtain ⟨u, hu, hu_all⟩ := exists_seq_forall_of_frequently hc'
    have hu_lim : Tendsto u atTop (𝓝 x) := tendsto_nhds_of_tendsto_nhdsWithin hu
    obtain ⟨v, hv_mem, hv_lim⟩ := h u (fun n ↦ (hu_all n).1) hu_lim y hyA
    obtain ⟨n, hnA, hnU⟩ := (hv_mem.and (hv_lim.eventually (hU.mem_nhds hyU))).exists
    exact (hu_all n).2 ⟨v n, hnA, hnU⟩

/-- Sequential characterization of `LowerHemicontinuousWithinAt` relative to `C` for a
correspondence `A` with nonempty values on `C`: `A` is lower hemicontinuous within `C` at `x` if
and only if for every sequence `u` in `C` converging to `x` and every `y ∈ A x`, there exists a
sequence `v` with `v n ∈ A (u n)` for all `n` converging to `y`. -/
theorem lowerHemicontinuousWithinAt_iff_seq {A : E → Set E} {C : Set E}
    (hA_ne : ∀ z ∈ C, (A z).Nonempty) {x : E} :
    LowerHemicontinuousWithinAt A C x ↔
      ∀ u : ℕ → E, (∀ n, u n ∈ C) → Tendsto u atTop (𝓝 x) → ∀ y ∈ A x,
        ∃ v : ℕ → E, (∀ n, v n ∈ A (u n)) ∧ Tendsto v atTop (𝓝 y) := by
  rw [lowerHemicontinuousWithinAt_iff_eventually_seq]
  refine ⟨fun h u huC hu y hy ↦ ?_, fun h u huC hu y hy ↦ ?_⟩
  · classical
    obtain ⟨w, hw_ev, hw_lim⟩ := h u huC hu y hy
    refine ⟨fun n ↦ if w n ∈ A (u n) then w n else (hA_ne (u n) (huC n)).some, fun n ↦ ?_, ?_⟩
    · dsimp only
      by_cases hmem : w n ∈ A (u n)
      · simp [hmem]
      · simp [hmem, (hA_ne (u n) (huC n)).some_mem]
    · exact hw_lim.congr' (hw_ev.mono fun n hn ↦ by simp [hn])
  · obtain ⟨v, hv_mem, hv_lim⟩ := h u huC hu y hy
    exact ⟨v, Eventually.of_forall hv_mem, hv_lim⟩

/-- Closed-graph sequential limit property for upper hemicontinuous correspondences: if `A` is
upper hemicontinuous at `x` with closed value `A x`, `w` converges to `x`, `u` converges to `uBar`,
and `u n ∈ A (w n)` for all `n`, then `uBar ∈ A x`. -/
theorem mem_of_upperHemicontinuousAt_of_tendsto {A : E → Set E} {x uBar : E}
    (hA : UpperHemicontinuousAt A x) (hcl : IsClosed (A x))
    {w u : ℕ → E} (hw : Tendsto w atTop (𝓝 x)) (hu : Tendsto u atTop (𝓝 uBar))
    (hmem : ∀ n, u n ∈ A (w n)) : uBar ∈ A x :=
  hA.mem_of_tendsto hcl hw (Eventually.of_forall hmem).frequently hu

/-- Compact-valued specialization of `mem_of_upperHemicontinuousAt_of_tendsto`: if `A` is upper
hemicontinuous at `x` with compact value `A x`, `w` converges to `x`, `u` converges to `uBar`, and
`u n ∈ A (w n)` for all `n`, then `uBar ∈ A x`. -/
theorem mem_of_upperHemicontinuousAt_of_isCompact_of_tendsto {A : E → Set E} {x uBar : E}
    (hA : UpperHemicontinuousAt A x) (hcomp : IsCompact (A x))
    {w u : ℕ → E} (hw : Tendsto w atTop (𝓝 x)) (hu : Tendsto u atTop (𝓝 uBar))
    (hmem : ∀ n, u n ∈ A (w n)) : uBar ∈ A x :=
  mem_of_upperHemicontinuousAt_of_tendsto hA hcomp.isClosed hw hu hmem

/-- Relative closed-graph sequential limit property within `C`: if `A` is upper hemicontinuous
within `C` at `x` with closed value `A x`, `w` is a sequence in `C` converging to `x`, `u`
converges to `uBar`, and `u n ∈ A (w n)` for all `n`, then `uBar ∈ A x`. -/
theorem mem_of_upperHemicontinuousWithinAt_of_tendsto {A : E → Set E} {C : Set E} {x uBar : E}
    (hA : UpperHemicontinuousWithinAt A C x) (hcl : IsClosed (A x))
    {w u : ℕ → E} (hwC : ∀ n, w n ∈ C) (hw : Tendsto w atTop (𝓝 x))
    (hu : Tendsto u atTop (𝓝 uBar)) (hmem : ∀ n, u n ∈ A (w n)) : uBar ∈ A x := by
  by_contra huBar
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.disjoint_iff.mp (RegularSpace.regular hcl huBar)
  have hw_nhds : Tendsto w atTop (𝓝[C] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hw, Eventually.of_forall hwC⟩
  have hev_s : ∀ᶠ n in atTop, A (w n) ⊆ s :=
    hw_nhds.eventually (upperHemicontinuousWithinAt_iff_preimage_Iic.mp hA s hs)
  have hev_t : ∀ᶠ n in atTop, u n ∈ t := hu.eventually ht
  obtain ⟨n, hns, hnt⟩ := (hev_s.and hev_t).exists
  exact hst.notMem_of_mem_left (hns (hmem n)) hnt

/-- Metric boundedness of the image of a compact set `K` under a correspondence `A` that is upper
hemicontinuous on `K` with compact values on `K`. -/
theorem IsCompact.isBounded_biUnion_of_upperHemicontinuousOn {A : E → Set E} {K : Set E}
    (hK : IsCompact K) (hA : UpperHemicontinuousOn A K) (hcomp : ∀ x ∈ K, IsCompact (A x)) :
    IsBounded (⋃ x ∈ K, A x) :=
  (IsCompact.biUnion_of_upperHemicontinuousOn hK hA hcomp).isBounded

/-- Metric boundedness of the image of a compact set `K` under a correspondence `A` that is upper
hemicontinuous at each point of `K` with compact values on `K`. -/
theorem IsCompact.isBounded_biUnion_of_upperHemicontinuousAt {A : E → Set E} {K : Set E}
    (hK : IsCompact K) (hA : ∀ x ∈ K, UpperHemicontinuousAt A x)
    (hcomp : ∀ x ∈ K, IsCompact (A x)) : IsBounded (⋃ x ∈ K, A x) :=
  (IsCompact.biUnion_of_upperHemicontinuousAt hK hA hcomp).isBounded

/-- In a proper metric space (including `EuclideanSpace ℝ (Fin n)`), if `w : ℕ → E` is a bounded
sequence and `A : E → Set E` is upper hemicontinuous with compact values, then `⋃ n, A (w n)` is
bounded. -/
theorem isBounded_iUnion_of_upperHemicontinuous [ProperSpace E] {A : E → Set E}
    (hA : UpperHemicontinuous A) (hcomp : ∀ x, IsCompact (A x))
    {w : ℕ → E} (hw : IsBounded (range w)) : IsBounded (⋃ n, A (w n)) := by
  have hbdd : IsBounded (⋃ x ∈ closure (range w), A x) :=
    IsCompact.isBounded_biUnion_of_upperHemicontinuousOn hw.isCompact_closure
      (hA.upperHemicontinuousOn _) (fun x _ ↦ hcomp x)
  exact hbdd.subset fun z hz ↦
    let ⟨n, hzn⟩ := mem_iUnion.mp hz; mem_biUnion (subset_closure (mem_range_self n)) hzn

/-- In a proper metric space, any selection `u n ∈ A (w n)` along a bounded sequence `w` for an
upper hemicontinuous compact-valued correspondence `A` has bounded range. -/
theorem isBounded_range_of_upperHemicontinuous [ProperSpace E] {A : E → Set E}
    (hA : UpperHemicontinuous A) (hcomp : ∀ x, IsCompact (A x))
    {w u : ℕ → E} (hw : IsBounded (range w)) (hu : ∀ n, u n ∈ A (w n)) :
    IsBounded (range u) := by
  refine (isBounded_iUnion_of_upperHemicontinuous hA hcomp hw).subset ?_
  rintro _ ⟨n, rfl⟩; exact mem_iUnion.mpr ⟨n, hu n⟩

/-- Relative version on a closed set `C` in a proper metric space: if `w : ℕ → E` is a bounded
sequence in `C` and `A` is upper hemicontinuous on `C` with compact values on `C`, then
`⋃ n, A (w n)` is bounded. -/
theorem isBounded_iUnion_of_upperHemicontinuousOn [ProperSpace E] {A : E → Set E} {C : Set E}
    (hC : IsClosed C) (hA : UpperHemicontinuousOn A C) (hcomp : ∀ x ∈ C, IsCompact (A x))
    {w : ℕ → E} (hwC : ∀ n, w n ∈ C) (hw : IsBounded (range w)) : IsBounded (⋃ n, A (w n)) := by
  have hsub : closure (range w) ⊆ C := hC.closure_subset_iff.mpr (range_subset_iff.mpr hwC)
  have hbdd : IsBounded (⋃ x ∈ closure (range w), A x) :=
    IsCompact.isBounded_biUnion_of_upperHemicontinuousOn hw.isCompact_closure (hA.mono hsub)
      (fun x hx ↦ hcomp x (hsub hx))
  exact hbdd.subset fun z hz ↦
    let ⟨n, hzn⟩ := mem_iUnion.mp hz; mem_biUnion (subset_closure (mem_range_self n)) hzn

/-- Relative selection boundedness on a closed set `C` in a proper metric space: any selection
`u n ∈ A (w n)` along a bounded sequence `w` in `C` has bounded range. -/
theorem isBounded_range_of_upperHemicontinuousOn [ProperSpace E] {A : E → Set E} {C : Set E}
    (hC : IsClosed C) (hA : UpperHemicontinuousOn A C) (hcomp : ∀ x ∈ C, IsCompact (A x))
    {w u : ℕ → E} (hwC : ∀ n, w n ∈ C) (hw : IsBounded (range w)) (hu : ∀ n, u n ∈ A (w n)) :
    IsBounded (range u) := by
  refine (isBounded_iUnion_of_upperHemicontinuousOn hC hA hcomp hwC hw).subset ?_
  rintro _ ⟨n, rfl⟩; exact mem_iUnion.mpr ⟨n, hu n⟩

end SetValuedContinuityMetric

/-! ### 3. Convex Sublevel Constraint Sets and Subdifferentials -/

section SublevelDefs

/-- Zero sublevel set `C = {x : E | g x ≤ 0}` of a scalar constraint function `g : E → ℝ`. -/
def sublevelSet {E : Type*} (g : E → ℝ) : Set E := {x | g x ≤ 0}
theorem sublevelSet_def {E : Type*} (g : E → ℝ) : sublevelSet g = {x | g x ≤ 0} := rfl
@[simp, grind =] theorem mem_sublevelSet_iff {E : Type*} {g : E → ℝ} {x : E} :
    x ∈ sublevelSet g ↔ g x ≤ 0 := Iff.rfl

/-- If `g : E → ℝ` is convex on `Set.univ`, then `sublevelSet g` is convex. -/
theorem convex_sublevelSet {E : Type*} [AddCommMonoid E] [Module ℝ E] {g : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) : Convex ℝ (sublevelSet g) := by
  simpa [sublevelSet_def] using hg.convex_le 0

/-- If `g : E → ℝ` is continuous, then `sublevelSet g` is closed. -/
theorem isClosed_sublevelSet {E : Type*} [TopologicalSpace E] {g : E → ℝ} (hg : Continuous g) :
    IsClosed (sublevelSet g) :=
  isClosed_le hg continuous_const

end SublevelDefs

section SublevelFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every globally convex function `g : E → ℝ` on a finite-dimensional real normed space is
continuous. -/
theorem continuous_of_convexOn_univ {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) : Continuous g :=
  hg.locallyLipschitz.continuous

/-- On a finite-dimensional real normed space, `sublevelSet g` is closed whenever `g` is convex on
`Set.univ`. -/
theorem isClosed_sublevelSet_of_convexOn_univ {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    IsClosed (sublevelSet g) :=
  isClosed_sublevelSet (continuous_of_convexOn_univ hg)

/-- On a finite-dimensional real normed space, `sublevelSet g` is complete whenever `g` is convex
on `Set.univ`. -/
theorem isComplete_sublevelSet_of_convexOn_univ {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    IsComplete (sublevelSet g) :=
  (isClosed_sublevelSet_of_convexOn_univ hg).isComplete

end SublevelFiniteDim

section Subdiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convex subdifferential $\partial g(x) = \{w \in E \mid \forall y,\; g(x) + \langle w, y - x
\rangle \le g(y)\}$ of a real-valued function `g : E → ℝ` at `x : E`. -/
def convexSubdiff (g : E → ℝ) (x : E) : Set E := {w | ∀ y, g x + inner ℝ w (y - x) ≤ g y}
theorem convexSubdiff_def (g : E → ℝ) (x : E) :
    convexSubdiff g x = {w | ∀ y, g x + inner ℝ w (y - x) ≤ g y} := rfl
@[simp, grind =] theorem mem_convexSubdiff_iff {g : E → ℝ} {x w : E} :
    w ∈ convexSubdiff g x ↔ ∀ y, g x + inner ℝ w (y - x) ≤ g y := Iff.rfl

/-- Exact agreement between `MonotoneOperator.convexSubdiff g x` and
`TauCeti.subdifferential (innerₗ E) (fun y ↦ (g y : EReal)) x`. -/
theorem convexSubdiff_eq_subdifferential (g : E → ℝ) (x : E) :
    convexSubdiff g x = TauCeti.subdifferential (innerₗ E) (fun y ↦ (g y : EReal)) x := by
  ext w
  rw [mem_convexSubdiff_iff, TauCeti.mem_subdifferential_coe_iff (innerₗ E) g]
  exact forall_congr' fun y ↦ by rw [innerₗ_apply_apply, real_inner_comm]

/-- At every point `x : E`, `convexSubdiff g x` is closed. -/
theorem isClosed_convexSubdiff (g : E → ℝ) (x : E) : IsClosed (convexSubdiff g x) := by
  have heq : convexSubdiff g x = ⋂ y : E, {w : E | g x + inner ℝ w (y - x) ≤ g y} := by
    ext w; simp [mem_convexSubdiff_iff]
  rw [heq]
  exact isClosed_iInter fun _ ↦
    isClosed_le (continuous_const.add (continuous_id.inner continuous_const)) continuous_const

/-- At every point `x : E`, `convexSubdiff g x` is convex. -/
theorem convex_convexSubdiff (g : E → ℝ) (x : E) : Convex ℝ (convexSubdiff g x) := by
  rw [convexSubdiff_eq_subdifferential]
  exact TauCeti.convex_subdifferential (innerₗ E) _ x

/-- Global monotonicity of `convexSubdiff g` as a set-valued operator on `E`. -/
theorem isSetMonotone_convexSubdiff (g : E → ℝ) : IsSetMonotone (convexSubdiff g) := by
  intro x y u v hu hv
  have h1 := mem_convexSubdiff_iff.mp hu y
  have h2 := mem_convexSubdiff_iff.mp hv x
  have hux : ⟪x - y, u⟫_ℝ = -⟪u, y - x⟫_ℝ := by rw [real_inner_comm, ← inner_neg_right, neg_sub]
  have hvx : ⟪x - y, v⟫_ℝ = ⟪v, x - y⟫_ℝ := real_inner_comm _ _
  rw [inner_sub_right, hux, hvx]
  linarith

/-- If `g : E → ℝ` is continuous, then `graph (convexSubdiff g)` is closed in `E × E`. -/
theorem isClosed_graph_convexSubdiff {g : E → ℝ} (hg : Continuous g) :
    IsClosed (graph (convexSubdiff g)) := by
  have hbot : ∀ x : E, ((g x : EReal)) ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have htop : (Set.univ : Set E) ⊆ {x : E | ((g x : EReal)) ≠ ⊤} :=
    fun _ _ ↦ EReal.coe_ne_top _
  have hfn : (fun x : E ↦ ((g x : EReal)).toReal) = g := funext fun x ↦ EReal.toReal_coe (g x)
  have hcont : ContinuousOn (fun x : E ↦ ((g x : EReal)).toReal) Set.univ :=
    hfn ▸ hg.continuousOn
  have hcl := TauCeti.isClosed_setOf_mem_subdifferential hbot isClosed_univ htop hcont
  convert hcl using 1
  ext ⟨x, w⟩
  simp [convexSubdiff_eq_subdifferential]

/-- Norm bound for subgradients on closed balls: if `0 ≤ δ`, `|g z| ≤ M` on `closedBall x δ`, and
`w ∈ convexSubdiff g x`, then `δ * ‖w‖ ≤ 2 * M`. -/
theorem mul_norm_le_of_mem_convexSubdiff {g : E → ℝ} {x w : E} {δ M : ℝ}
    (hδ : 0 ≤ δ) (hM : ∀ z ∈ Metric.closedBall x δ, |g z| ≤ M) (hw : w ∈ convexSubdiff g x) :
    δ * ‖w‖ ≤ 2 * M :=
  TauCeti.mul_norm_le_of_forall_add_inner_le (Ω := Set.univ) hδ (subset_univ _) hM fun y _ ↦ by
    rw [real_inner_comm]; exact mem_convexSubdiff_iff.mp hw y

/-- On a finite-dimensional real inner product space, subgradients of a globally convex function
`g : E → ℝ` are uniformly bounded over every compact set `K ⊆ E`. -/
theorem exists_norm_le_of_mem_convexSubdiff [FiniteDimensional ℝ E] {g : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) {K : Set E} (hK : IsCompact K) :
    ∃ R, ∀ x ∈ K, ∀ w ∈ convexSubdiff g x, ‖w‖ ≤ R := by
  have hep : Convex ℝ {p : E × ℝ | ((g p.1 : EReal)) ≤ p.2} := by
    simpa using TauCeti.convexOn_iff_convex_epigraph_ite.mp hg
  have hbot : ∀ x : E, ((g x : EReal)) ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hKD : K ⊆ interior {x : E | ((g x : EReal)) ≠ ⊤} := by
    rw [show {x : E | ((g x : EReal)) ≠ ⊤} = Set.univ from
      eq_univ_of_forall fun _ ↦ EReal.coe_ne_top _, interior_univ]
    exact subset_univ K
  obtain ⟨R, hR⟩ := TauCeti.exists_norm_le_of_mem_subdifferential hep hbot hK hKD
  exact ⟨R, fun x hx w hw ↦ hR x hx w (convexSubdiff_eq_subdifferential g x ▸ hw)⟩

/-- On a finite-dimensional real inner product space, the subgradient image `⋃ x ∈ K,
convexSubdiff g x` of any compact set `K` under a globally convex `g : E → ℝ` is compact. -/
theorem isCompact_biUnion_convexSubdiff [FiniteDimensional ℝ E] {g : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) {K : Set E} (hK : IsCompact K) :
    IsCompact (⋃ x ∈ K, convexSubdiff g x) := by
  have hep : Convex ℝ {p : E × ℝ | ((g p.1 : EReal)) ≤ p.2} := by
    simpa using TauCeti.convexOn_iff_convex_epigraph_ite.mp hg
  have hbot : ∀ x : E, ((g x : EReal)) ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hKD : K ⊆ interior {x : E | ((g x : EReal)) ≠ ⊤} := by
    rw [show {x : E | ((g x : EReal)) ≠ ⊤} = Set.univ from
      eq_univ_of_forall fun _ ↦ EReal.coe_ne_top _, interior_univ]
    exact subset_univ K
  have hcomp := TauCeti.isCompact_subgradientImage hep hbot hK hKD
  convert hcomp using 1
  ext w
  simp [convexSubdiff_eq_subdifferential]

/-- Nonemptiness of the convex subdifferential on a finite-dimensional real inner product space:
if `g : E → ℝ` is convex on `Set.univ`, then `(convexSubdiff g x).Nonempty` for every `x : E`. -/
theorem convexSubdiff_nonempty [FiniteDimensional ℝ E] {g : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (x : E) : (convexSubdiff g x).Nonempty := by
  obtain ⟨w, hw⟩ := hg.exists_forall_add_inner_le isOpen_univ (mem_univ x)
  exact ⟨w, mem_convexSubdiff_iff.mpr fun y ↦ by rw [real_inner_comm]; exact hw y (mem_univ y)⟩

end Subdiff

/-! ### 4. Set-Valued Monotonicity, Pseudomonotonicity, and the Minty Solution Property -/

section MonotonicityAndPseudomonotonicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A set-valued mapping `A : E → Set E` is monotone on `C : Set E` if
`0 ≤ inner ℝ (u - v) (x - y)` for all `x, y ∈ C`, `u ∈ A x`, and `v ∈ A y`. -/
def IsSetMonotoneOn (C : Set E) (A : E → Set E) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ u ∈ A x, ∀ v ∈ A y, 0 ≤ inner ℝ (u - v) (x - y)
theorem isSetMonotoneOn_def (C : Set E) (A : E → Set E) :
    IsSetMonotoneOn C A =
      (∀ x ∈ C, ∀ y ∈ C, ∀ u ∈ A x, ∀ v ∈ A y, 0 ≤ inner ℝ (u - v) (x - y)) := rfl
@[simp, grind =] theorem isSetMonotoneOn_iff {C : Set E} {A : E → Set E} :
    IsSetMonotoneOn C A ↔
      ∀ x ∈ C, ∀ y ∈ C, ∀ u ∈ A x, ∀ v ∈ A y, 0 ≤ inner ℝ (u - v) (x - y) := Iff.rfl

/-- Any globally set-monotone operator `A` is monotone on every subset `C`. -/
theorem IsSetMonotone.isSetMonotoneOn {A : E → Set E} (hA : IsSetMonotone A) (C : Set E) :
    IsSetMonotoneOn C A := by
  intro x _ y _ u hu v hv
  rw [real_inner_comm]
  exact hA hu hv

/-- Monotonicity on `Set.univ` coincides with `MonotoneOperator.IsSetMonotone`. -/
theorem isSetMonotoneOn_univ_iff {A : E → Set E} :
    IsSetMonotoneOn Set.univ A ↔ IsSetMonotone A := by
  simp only [isSetMonotoneOn_iff, mem_univ, forall_const, isSetMonotone_iff]
  refine ⟨fun h x y u v hu hv ↦ ?_, fun h x y u hu v hv ↦ ?_⟩
  · rw [real_inner_comm]; exact h x y u hu v hv
  · rw [real_inner_comm]; exact h hu hv

/-- For a single-valued lift `ofFun F`, `IsSetMonotoneOn` coincides with
`GameTheory.IsMonotoneOperatorOn`. -/
theorem isSetMonotoneOn_ofFun_iff {C : Set E} {F : E → E} :
    IsSetMonotoneOn C (ofFun F) ↔ GameTheory.IsMonotoneOperatorOn C F := by
  simp [isSetMonotoneOn_iff, GameTheory.isMonotoneOperatorOn_iff]

/-- The convex subdifferential `convexSubdiff g` is monotone on every subset `C`. -/
theorem isSetMonotoneOn_convexSubdiff (g : E → ℝ) (C : Set E) :
    IsSetMonotoneOn C (convexSubdiff g) :=
  IsSetMonotone.isSetMonotoneOn (isSetMonotone_convexSubdiff g) C

/-- A set-valued mapping `A : E → Set E` is pseudomonotone on `C : Set E` if for all `x, y ∈ C`,
the existence of `v ∈ A y` with `0 ≤ inner ℝ v (x - y)` implies `0 ≤ inner ℝ u (x - y)` for all
`u ∈ A x`. -/
def IsSetPseudomonotoneOn (C : Set E) (A : E → Set E) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, (∃ v ∈ A y, 0 ≤ inner ℝ v (x - y)) → ∀ u ∈ A x, 0 ≤ inner ℝ u (x - y)
theorem isSetPseudomonotoneOn_def (C : Set E) (A : E → Set E) :
    IsSetPseudomonotoneOn C A =
      (∀ x ∈ C, ∀ y ∈ C, (∃ v ∈ A y, 0 ≤ inner ℝ v (x - y)) → ∀ u ∈ A x, 0 ≤ inner ℝ u (x - y)) :=
  rfl
@[simp, grind =] theorem isSetPseudomonotoneOn_iff {C : Set E} {A : E → Set E} :
    IsSetPseudomonotoneOn C A ↔
      ∀ x ∈ C, ∀ y ∈ C, (∃ v ∈ A y, 0 ≤ inner ℝ v (x - y)) → ∀ u ∈ A x, 0 ≤ inner ℝ u (x - y) :=
  Iff.rfl

/-- Minty dual inequality property over `mviSolutionSet C A`: for every `y ∈ C`, every `w ∈ A y`,
and every `x ∈ mviSolutionSet C A`, one has `0 ≤ inner ℝ w (y - x)`. -/
def HasMintySolutionProperty (C : Set E) (A : E → Set E) : Prop :=
  ∀ y ∈ C, ∀ w ∈ A y, ∀ x ∈ mviSolutionSet C A, 0 ≤ inner ℝ w (y - x)
theorem hasMintySolutionProperty_def (C : Set E) (A : E → Set E) :
    HasMintySolutionProperty C A =
      (∀ y ∈ C, ∀ w ∈ A y, ∀ x ∈ mviSolutionSet C A, 0 ≤ inner ℝ w (y - x)) := rfl
@[simp, grind =] theorem hasMintySolutionProperty_iff {C : Set E} {A : E → Set E} :
    HasMintySolutionProperty C A ↔
      ∀ y ∈ C, ∀ w ∈ A y, ∀ x ∈ mviSolutionSet C A, 0 ≤ inner ℝ w (y - x) := Iff.rfl

/-- Every set-valued operator monotone on `C` is pseudomonotone on `C`. -/
theorem IsSetMonotoneOn.isSetPseudomonotoneOn {C : Set E} {A : E → Set E}
    (h : IsSetMonotoneOn C A) : IsSetPseudomonotoneOn C A := by
  intro x hx y hy ⟨v, hv, hv_in⟩ u hu
  have hmono : 0 ≤ inner ℝ (u - v) (x - y) := h x hx y hy u hu v hv
  rw [inner_sub_left] at hmono
  linarith

/-- Every set-valued operator pseudomonotone on `C` satisfies `HasMintySolutionProperty C A`. -/
theorem IsSetPseudomonotoneOn.hasMintySolutionProperty {C : Set E} {A : E → Set E}
    (h : IsSetPseudomonotoneOn C A) : HasMintySolutionProperty C A := by
  intro y hy w hw x ⟨wStar, hxC, hwStar, hsol⟩
  exact h y hy x hxC ⟨wStar, hwStar, hsol y hy⟩ w hw

end MonotonicityAndPseudomonotonicity

/-! ### 5. Metric Projection, Residual $r_\mu(x, w)$, and Scaling Bounds -/

section ProjectionBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On any nonempty complete convex subset `C` of a real inner product space,
`Metric.nearestPointProj C` agrees pointwise with `GameTheory.hilbertProjection`. -/
theorem nearestPointProj_eq_hilbertProjection_of_isComplete {C : Set E} (hC_ne : C.Nonempty)
    (hC_comp : IsComplete C) (hC_conv : Convex ℝ C) (x : E) :
    Metric.nearestPointProj C x = GameTheory.hilbertProjection C hC_ne hC_comp hC_conv x := by
  have hunp : x ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isComplete_convex hC_ne hC_comp hC_conv]; exact mem_univ x
  have hp : GameTheory.hilbertProjection C hC_ne hC_comp hC_conv x ∈ Metric.metricProjSet C x :=
    (Metric.mem_metricProjSet_iff_inner_le_zero hC_conv).mpr
      ⟨GameTheory.hilbertProjection_mem C hC_ne hC_comp hC_conv x,
        fun z hz ↦ GameTheory.inner_hilbertProjection_le_zero hC_ne hC_comp hC_conv x hz⟩
  exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp hp).symm

/-- Projected residual $r_\mu(x, w) = x - P_C(x - \mu w)$ associated with a constraint set
`C : Set E` and step size `μ : ℝ`. -/
noncomputable def projResidual (C : Set E) (μ : ℝ) (x w : E) : E :=
  x - Metric.nearestPointProj C (x - μ • w)
theorem projResidual_def (C : Set E) (μ : ℝ) (x w : E) :
    projResidual C μ x w = x - Metric.nearestPointProj C (x - μ • w) := rfl
@[simp, grind =] theorem projResidual_apply (C : Set E) (μ : ℝ) (x w : E) :
    projResidual C μ x w = x - Metric.nearestPointProj C (x - μ • w) := rfl

end ProjectionBridge

section ProjectionHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- In a complete real inner product space, `Metric.nearestPointProj C` agrees pointwise with
`GameTheory.hilbertProjection` on any nonempty closed convex set `C`. -/
theorem nearestPointProj_eq_hilbertProjection {C : Set E} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : E) :
    Metric.nearestPointProj C x =
      GameTheory.hilbertProjection C hC_ne hC_closed.isComplete hC_conv x :=
  nearestPointProj_eq_hilbertProjection_of_isComplete hC_ne hC_closed.isComplete hC_conv x

/-- For a nonempty closed convex set `C` in a complete real inner product space,
`Metric.nearestPointProj C x ∈ C` for every `x : E`. -/
theorem nearestPointProj_mem_of_isClosed_convex {C : Set E} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : E) :
    Metric.nearestPointProj C x ∈ C := by
  rw [nearestPointProj_eq_hilbertProjection hC_ne hC_closed hC_conv]
  exact GameTheory.hilbertProjection_mem C hC_ne hC_closed.isComplete hC_conv x

/-- Variational characterization of `Metric.nearestPointProj C x` on a nonempty closed convex set
`C` in a complete real inner product space. -/
theorem eq_nearestPointProj_iff {C : Set E} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {x p : E} :
    p = Metric.nearestPointProj C x ↔ p ∈ C ∧ ∀ z ∈ C, inner ℝ (x - p) (z - p) ≤ 0 := by
  rw [nearestPointProj_eq_hilbertProjection hC_ne hC_closed hC_conv]
  exact GameTheory.eq_hilbertProjection_iff hC_ne hC_closed.isComplete hC_conv

/-- Non-expansiveness (`1`-Lipschitz continuity) of `Metric.nearestPointProj C` on a nonempty
closed convex subset `C` of a complete real inner product space. -/
theorem lipschitzWith_one_nearestPointProj {C : Set E} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    LipschitzWith 1 (Metric.nearestPointProj C) := by
  rw [funext (nearestPointProj_eq_hilbertProjection hC_ne hC_closed hC_conv)]
  exact GameTheory.lipschitzWith_one_hilbertProjection C hC_ne hC_closed.isComplete hC_conv

/-- Continuity of `Metric.nearestPointProj C` on a nonempty closed convex subset `C` of a complete
real inner product space. -/
theorem continuous_nearestPointProj {C : Set E} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    Continuous (Metric.nearestPointProj C) :=
  (lipschitzWith_one_nearestPointProj hC_ne hC_closed hC_conv).continuous

/-- Obtuse-angle variational inequality for the metric projection onto a nonempty closed convex set
`C`: for all `x : E` and `z ∈ C`,
`inner ℝ (x - Metric.nearestPointProj C x) (z - Metric.nearestPointProj C x) ≤ 0`. -/
theorem inner_sub_nearestPointProj_le_zero {C : Set E} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : E) {z : E} (hz : z ∈ C) :
    inner ℝ (x - Metric.nearestPointProj C x) (z - Metric.nearestPointProj C x) ≤ 0 := by
  rw [nearestPointProj_eq_hilbertProjection hC_ne hC_closed hC_conv]
  exact GameTheory.inner_hilbertProjection_le_zero hC_ne hC_closed.isComplete hC_conv x hz

/-- Firm non-expansiveness in squared-norm difference form for `Metric.nearestPointProj C`:
`‖P_C x - P_C y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - ‖P_C x - x + y - P_C y‖ ^ 2`. -/
theorem norm_nearestPointProj_sub_sq_le {C : Set E} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x y : E) :
    ‖Metric.nearestPointProj C x - Metric.nearestPointProj C y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 -
        ‖Metric.nearestPointProj C x - x + y - Metric.nearestPointProj C y‖ ^ 2 := by
  set px := Metric.nearestPointProj C x
  set py := Metric.nearestPointProj C y
  have hfirm : ‖px - py‖ ^ 2 ≤ inner ℝ (x - y) (px - py) := by
    dsimp only [px, py]
    rw [nearestPointProj_eq_hilbertProjection hC_ne hC_closed hC_conv x,
      nearestPointProj_eq_hilbertProjection hC_ne hC_closed hC_conv y]
    exact GameTheory.norm_hilbertProjection_sub_sq_le_inner hC_ne hC_closed.isComplete hC_conv x y
  have hsub : px - x + y - py = (px - py) - (x - y) := by abel
  have hexp : ‖px - x + y - py‖ ^ 2 =
      ‖px - py‖ ^ 2 - 2 * inner ℝ (px - py) (x - y) + ‖x - y‖ ^ 2 := by
    rw [hsub, norm_sub_sq_real]
  rw [real_inner_comm (x - y) (px - py)] at hexp
  linarith

/-- Joint continuity of `(x, w) ↦ projResidual C μ x w` for a nonempty closed convex set `C`. -/
theorem continuous_projResidual {C : Set E} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (μ : ℝ) :
    Continuous (fun p : E × E ↦ projResidual C μ p.1 p.2) := by
  have hproj := continuous_nearestPointProj hC_ne hC_closed hC_conv
  exact continuous_fst.sub (hproj.comp (continuous_fst.sub (continuous_const.smul continuous_snd)))

/-- Zero-residual criterion for $\mathrm{MVI}(A, C)$ without assuming `x ∈ C` beforehand: if `C` is
nonempty, closed, and convex, `w ∈ A x`, `0 < μ`, and `projResidual C μ x w = 0`, then
`IsMVISolutionPair C A x w` (in particular `x ∈ C`). -/
theorem isMVISolutionPair_of_projResidual_eq_zero {C : Set E} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : E → Set E} {x w : E} {μ : ℝ}
    (hw : w ∈ A x) (hμ : 0 < μ) (hres : projResidual C μ x w = 0) :
    IsMVISolutionPair C A x w := by
  have hxeq : x = Metric.nearestPointProj C (x - μ • w) :=
    sub_eq_zero.mp (projResidual_apply C μ x w ▸ hres)
  obtain ⟨hxC, hinner⟩ := (eq_nearestPointProj_iff hC_ne hC_closed hC_conv).mp hxeq
  refine ⟨hxC, hw, fun y hy ↦ ?_⟩
  have hy_le : inner ℝ ((x - μ • w) - x) (y - x) ≤ 0 := hinner y hy
  rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, neg_nonpos] at hy_le
  exact nonneg_of_mul_nonneg_right hy_le hμ

/-- Any zero of `projResidual C μ x w` with `w ∈ A x` and `0 < μ` yields a solution
`IsMVISolution C A x` of $\mathrm{MVI}(A, C)$. -/
theorem isMVISolution_of_projResidual_eq_zero {C : Set E} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : E → Set E} {x w : E} {μ : ℝ}
    (hw : w ∈ A x) (hμ : 0 < μ) (hres : projResidual C μ x w = 0) :
    IsMVISolution C A x :=
  (isMVISolutionPair_of_projResidual_eq_zero hC_ne hC_closed hC_conv hw hμ hres).isMVISolution

/-- Fixed-point residual characterization of $\mathrm{MVI}(A, C)$: for a nonempty closed convex set
`C`, `w ∈ A x`, and `0 < μ`, `(x, w)` solves $\mathrm{MVI}(A, C)$ if and only if
`projResidual C μ x w = 0`. -/
theorem isMVISolutionPair_iff_projResidual_eq_zero {C : Set E} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : E → Set E} {x w : E} {μ : ℝ}
    (hw : w ∈ A x) (hμ : 0 < μ) :
    IsMVISolutionPair C A x w ↔ projResidual C μ x w = 0 := by
  refine ⟨fun ⟨hxC, _, hsol⟩ ↦ ?_,
    isMVISolutionPair_of_projResidual_eq_zero hC_ne hC_closed hC_conv hw hμ⟩
  have hxeq : x = Metric.nearestPointProj C (x - μ • w) := by
    rw [eq_nearestPointProj_iff hC_ne hC_closed hC_conv]
    refine ⟨hxC, fun y hy ↦ ?_⟩
    rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, neg_nonpos]
    exact mul_nonneg hμ.le (hsol y hy)
  rw [projResidual_apply, ← hxeq, sub_self]

/-- Monotonicity and linear ratio bound for `‖projResidual C s x w‖` in the step size: for
`0 < s ≤ t` and any `x, w : E`,
`‖projResidual C s x w‖ ≤ ‖projResidual C t x w‖` and
`s * ‖projResidual C t x w‖ ≤ t * ‖projResidual C s x w‖`. -/
theorem projResidual_norm_mono_and_scale {C : Set E} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x w : E) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) :
    ‖projResidual C s x w‖ ≤ ‖projResidual C t x w‖ ∧
      s * ‖projResidual C t x w‖ ≤ t * ‖projResidual C s x w‖ := by
  set ps := Metric.nearestPointProj C (x - s • w)
  set pt := Metric.nearestPointProj C (x - t • w)
  set rs := projResidual C s x w
  set rt := projResidual C t x w
  have ht : 0 < t := hs.trans_le hst
  have hps : ps ∈ C := nearestPointProj_mem_of_isClosed_convex hC_ne hC_closed hC_conv (x - s • w)
  have hpt : pt ∈ C := nearestPointProj_mem_of_isClosed_convex hC_ne hC_closed hC_conv (x - t • w)
  have hrs_eq : (x - s • w) - ps = rs - s • w := by change (x - s • w) - ps = (x - ps) - s • w; abel
  have hrt_eq : (x - t • w) - pt = rt - t • w := by change (x - t • w) - pt = (x - pt) - t • w; abel
  have hpts : pt - ps = rs - rt := by change pt - ps = (x - ps) - (x - pt); abel
  have hpst : ps - pt = -(rs - rt) := by rw [← hpts]; abel
  have h1 : inner ℝ (rs - s • w) (rs - rt) ≤ 0 := by
    rw [← hrs_eq, ← hpts]
    exact inner_sub_nearestPointProj_le_zero hC_ne hC_closed hC_conv (x - s • w) hpt
  have h2 : inner ℝ (rt - t • w) (-(rs - rt)) ≤ 0 := by
    rw [← hrt_eq, ← hpst]
    exact inner_sub_nearestPointProj_le_zero hC_ne hC_closed hC_conv (x - t • w) hps
  have h1_exp : ‖rs‖ ^ 2 - inner ℝ rs rt - s * inner ℝ w (rs - rt) ≤ 0 := by
    rw [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_left] at h1
    linarith
  have h2_exp : ‖rt‖ ^ 2 - inner ℝ rs rt + t * inner ℝ w (rs - rt) ≤ 0 := by
    rw [inner_neg_right, inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_smul_left, real_inner_comm rs rt] at h2
    linarith
  have hcomb : t * ‖rs‖ ^ 2 - (t + s) * inner ℝ rs rt + s * ‖rt‖ ^ 2 ≤ 0 := by
    have ht1 := mul_nonpos_of_nonneg_of_nonpos ht.le h1_exp
    have hs2 := mul_nonpos_of_nonneg_of_nonpos hs.le h2_exp
    nlinarith
  have hcs : inner ℝ rs rt ≤ ‖rs‖ * ‖rt‖ := real_inner_le_norm rs rt
  have hprod : (t * ‖rs‖ - s * ‖rt‖) * (‖rs‖ - ‖rt‖) ≤ 0 := by
    have hts : 0 ≤ t + s := by positivity
    nlinarith
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    have hpos1 : 0 < ‖rs‖ - ‖rt‖ := sub_pos.mpr hlt
    have hpos2 : 0 < t * ‖rs‖ - s * ‖rt‖ := by nlinarith [norm_nonneg rt]
    nlinarith
  · by_contra! hlt
    have hneg1 : t * ‖rs‖ - s * ‖rt‖ < 0 := sub_neg.mpr hlt
    have hlt_norm : ‖rs‖ < ‖rt‖ := by nlinarith [norm_nonneg rs]
    have hneg2 : ‖rs‖ - ‖rt‖ < 0 := sub_neg.mpr hlt_norm
    nlinarith

/-- Lower scaling bound for `projResidual`: for `0 < μ` and any `x, w : E`,
`min 1 μ * ‖projResidual C 1 x w‖ ≤ ‖projResidual C μ x w‖`. -/
theorem min_mul_norm_projResidual_one_le {C : Set E} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x w : E) {μ : ℝ} (hμ : 0 < μ) :
    min 1 μ * ‖projResidual C 1 x w‖ ≤ ‖projResidual C μ x w‖ := by
  rcases le_total μ 1 with hμ1 | h1μ
  · rw [min_eq_right hμ1]
    have h := (projResidual_norm_mono_and_scale hC_ne hC_closed hC_conv x w hμ hμ1).2
    linarith
  · rw [min_eq_left h1μ, one_mul]
    exact (projResidual_norm_mono_and_scale hC_ne hC_closed hC_conv x w zero_lt_one h1μ).1

/-- Upper scaling bound for `projResidual`: for `0 < μ` and any `x, w : E`,
`‖projResidual C μ x w‖ ≤ max 1 μ * ‖projResidual C 1 x w‖`. -/
theorem norm_projResidual_le_max_mul_one {C : Set E} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x w : E) {μ : ℝ} (hμ : 0 < μ) :
    ‖projResidual C μ x w‖ ≤ max 1 μ * ‖projResidual C 1 x w‖ := by
  rcases le_total μ 1 with hμ1 | h1μ
  · rw [max_eq_left hμ1, one_mul]
    exact (projResidual_norm_mono_and_scale hC_ne hC_closed hC_conv x w hμ hμ1).1
  · rw [max_eq_right h1μ]
    have h := (projResidual_norm_mono_and_scale hC_ne hC_closed hC_conv x w zero_lt_one h1μ).2
    linarith

/-- Combined two-sided step-size scaling bounds for `projResidual`: for `0 < μ` and any `x, w : E`,
`min 1 μ * ‖projResidual C 1 x w‖ ≤ ‖projResidual C μ x w‖` and
`‖projResidual C μ x w‖ ≤ max 1 μ * ‖projResidual C 1 x w‖`. -/
theorem projResidual_norm_bounds {C : Set E} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x w : E) {μ : ℝ} (hμ : 0 < μ) :
    min 1 μ * ‖projResidual C 1 x w‖ ≤ ‖projResidual C μ x w‖ ∧
      ‖projResidual C μ x w‖ ≤ max 1 μ * ‖projResidual C 1 x w‖ :=
  ⟨min_mul_norm_projResidual_one_le hC_ne hC_closed hC_conv x w hμ,
    norm_projResidual_le_max_mul_one hC_ne hC_closed hC_conv x w hμ⟩

end ProjectionHilbert

section ResidualCounterexample

/-- Sharpness of `0 < μ` in `isMVISolutionPair_iff_projResidual_eq_zero`: on
`E = EuclideanSpace ℝ (Fin 1)` with convex constraint `g x = max (-x 0) (x 0 - 1)`, nonempty
closed convex sublevel set `C = sublevelSet g = [0, 1]`, and continuous monotone compact-convex
valued operator `A x = {e₀}` with nonempty solution set `mviSolutionSet C A`, the point `x = e₀ ∈ C`
and `w = e₀ ∈ A x` satisfy `projResidual C μ x w = 0` for every `μ ≤ 0` while
`¬ IsMVISolutionPair C A x w`. -/
theorem projResidual_nonpos_counterexample :
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ max (-z 0) (z 0 - 1)
    let C : Set (EuclideanSpace ℝ (Fin 1)) := sublevelSet g
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let A : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) := ofFun (fun _ ↦ e₀)
    ConvexOn ℝ Set.univ g ∧ C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      IsSetValuedContinuous A ∧ IsSetMonotoneOn C A ∧
      (∀ z, (A z).Nonempty ∧ IsCompact (A z) ∧ Convex ℝ (A z)) ∧
      (mviSolutionSet C A).Nonempty ∧ e₀ ∈ C ∧ e₀ ∈ A e₀ ∧
      (∀ μ ≤ 0, projResidual C μ e₀ e₀ = 0) ∧ ¬IsMVISolutionPair C A e₀ e₀ := by
  dsimp only
  set g : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ max (-z 0) (z 0 - 1)
  set C : Set (EuclideanSpace ℝ (Fin 1)) := sublevelSet g
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  set A : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) := ofFun (fun _ ↦ e₀)
  have hg_conv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ max_le ?_ ?_⟩
    · have hx : -x 0 ≤ g x := le_max_left _ _
      have hy : -y 0 ≤ g y := le_max_left _ _
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith
    · have hx : x 0 - 1 ≤ g x := le_max_right _ _
      have hy : y 0 - 1 ≤ g y := le_max_right _ _
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith
  have hC_closed : IsClosed C := isClosed_sublevelSet_of_convexOn_univ hg_conv
  have hC_conv : Convex ℝ C := convex_sublevelSet hg_conv
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ C := by simp [C, g]
  have he₀_coord : e₀ 0 = 1 := by simp [e₀]
  have he₀_mem : e₀ ∈ C := by simp [C, g, he₀_coord]
  have hC_iff (z : EuclideanSpace ℝ (Fin 1)) : z ∈ C ↔ 0 ≤ z 0 ∧ z 0 ≤ 1 := by
    simp only [C, g, mem_sublevelSet_iff, max_le_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hsol0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ mviSolutionSet C A := by
    rw [mem_mviSolutionSet_iff, isMVISolution_ofFun_iff, GameTheory.isVariationalInequalitySol_iff]
    exact ⟨h0_mem, fun y hy ↦ by simp [e₀, PiLp.inner_apply, ((hC_iff y).mp hy).1]⟩
  have hres (μ : ℝ) (hμ : μ ≤ 0) : projResidual C μ e₀ e₀ = 0 := by
    have hproj : e₀ = Metric.nearestPointProj C (e₀ - μ • e₀) := by
      rw [eq_nearestPointProj_iff ⟨0, h0_mem⟩ hC_closed hC_conv]
      refine ⟨he₀_mem, fun z hz ↦ ?_⟩
      have hz1 : z 0 ≤ 1 := ((hC_iff z).mp hz).2
      simp only [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he₀_coord, mul_one, RCLike.inner_apply,
        conj_trivial]
      nlinarith
    rw [projResidual_apply, ← hproj, sub_self]
  have hnot_sol : ¬IsMVISolutionPair C A e₀ e₀ := by
    rw [isMVISolutionPair_ofFun_iff, GameTheory.isVariationalInequalitySol_iff]
    rintro ⟨_, _, h⟩
    have h0 := h 0 h0_mem
    simp [e₀] at h0
    linarith
  refine ⟨hg_conv, ⟨0, h0_mem⟩, hC_closed, hC_conv, ?_, ?_, ?_, ⟨0, hsol0⟩, he₀_mem, rfl, hres,
    hnot_sol⟩
  · rw [isSetValuedContinuous_ofFun_iff]; exact continuous_const
  · rw [isSetMonotoneOn_ofFun_iff, GameTheory.isMonotoneOperatorOn_iff]; intro _ _ _ _; simp
  · intro _; exact ⟨⟨e₀, rfl⟩, isCompact_singleton, convex_singleton e₀⟩

end ResidualCounterexample

/-! ### 6. Affine Norm Identities, Alvarez–Attouch Recurrence, and Opial's Principle -/

section NormIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Squared-norm identity for affine combinations in a real inner product space: for all
`t : ℝ` and `x, y : E`,
`‖t • x + (1 - t) • y‖ ^ 2 = t * ‖x‖ ^ 2 + (1 - t) * ‖y‖ ^ 2 - t * (1 - t) * ‖x - y‖ ^ 2`. -/
theorem norm_smul_add_one_sub_smul_sq (t : ℝ) (x y : E) :
    ‖t • x + (1 - t) • y‖ ^ 2 =
      t * ‖x‖ ^ 2 + (1 - t) * ‖y‖ ^ 2 - t * (1 - t) * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, norm_sub_sq_real]
  ring

/-- Inertial extrapolation squared-norm identity: for all `α : ℝ` and `a, b : E`,
`‖(1 + α) • a - α • b‖ ^ 2 = (1 + α) * ‖a‖ ^ 2 - α * ‖b‖ ^ 2 + α * (1 + α) * ‖a - b‖ ^ 2`. -/
theorem norm_one_add_smul_sub_smul_sq (α : ℝ) (a b : E) :
    ‖(1 + α) • a - α • b‖ ^ 2 =
      (1 + α) * ‖a‖ ^ 2 - α * ‖b‖ ^ 2 + α * (1 + α) * ‖a - b‖ ^ 2 := by
  have heq : (1 + α) • a - α • b = (1 + α) • a + (1 - (1 + α)) • b := by
    have hsub : 1 - (1 + α) = -α := by ring
    rw [hsub, neg_smul, sub_eq_add_neg]
  rw [heq, norm_smul_add_one_sub_smul_sq]
  ring

/-- Anchored inertial extrapolation identity: for all `α : ℝ` and `x, y, z : E`,
`‖x + α • (x - y) - z‖ ^ 2 =
  (1 + α) * ‖x - z‖ ^ 2 - α * ‖y - z‖ ^ 2 + α * (1 + α) * ‖x - y‖ ^ 2`. -/
theorem norm_add_smul_sub_sub_sq (α : ℝ) (x y z : E) :
    ‖x + α • (x - y) - z‖ ^ 2 =
      (1 + α) * ‖x - z‖ ^ 2 - α * ‖y - z‖ ^ 2 + α * (1 + α) * ‖x - y‖ ^ 2 := by
  have h1 : x + α • (x - y) - z = (1 + α) • (x - z) - α • (y - z) := by
    rw [add_smul, one_smul, smul_sub, smul_sub, smul_sub]; abel
  have h2 : (x - z) - (y - z) = x - y := by abel
  rw [h1, norm_one_add_smul_sub_smul_sq, h2]

end NormIdentities

section AlvarezAttouch

/-- Alvarez–Attouch inertial scalar convergence theorem: if `φ, θ, αSeq : ℕ → ℝ` satisfy
`0 ≤ φ n`, `0 ≤ θ n`, `0 ≤ αSeq n ≤ α < 1`,
`φ (n + 1) ≤ φ n + αSeq n * (φ n - φ (n - 1)) + θ n` for all `n ≥ 1`, and
`Summable (fun n ↦ θ (n + 1))`, then `fun n ↦ max (φ (n + 1) - φ n) 0` is summable and `φ`
converges to a nonnegative real limit `φStar`. -/
theorem summable_posPart_sub_and_exists_tendsto_of_inertial_rec
    {φ θ αSeq : ℕ → ℝ} {α : ℝ}
    (hφ : ∀ n, 0 ≤ φ n) (hθ : ∀ n, 0 ≤ θ n)
    (hα0 : ∀ n, 0 ≤ αSeq n) (hα_le : ∀ n, αSeq n ≤ α) (hα_lt : α < 1)
    (hrec : ∀ n ≥ 1, φ (n + 1) ≤ φ n + αSeq n * (φ n - φ (n - 1)) + θ n)
    (hsum : Summable (fun n ↦ θ (n + 1))) :
    Summable (fun n ↦ max (φ (n + 1) - φ n) 0) ∧
      ∃ φStar ≥ 0, Tendsto φ atTop (𝓝 φStar) := by
  set d : ℕ → ℝ := fun n ↦ max (φ (n + 1) - φ n) 0
  have hd_nonneg (n : ℕ) : 0 ≤ d n := le_max_right _ _
  have hd_ge (n : ℕ) : φ (n + 1) - φ n ≤ d n := le_max_left _ _
  have hα_nonneg : 0 ≤ α := (hα0 0).trans (hα_le 0)
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
  have hd_step (n : ℕ) : d (n + 1) ≤ α * d n + θ (n + 1) := by
    have hrec_n := hrec (n + 1) (Nat.le_add_left 1 n)
    simp only [Nat.add_sub_cancel] at hrec_n
    have hmul1 : αSeq (n + 1) * (φ (n + 1) - φ n) ≤ αSeq (n + 1) * d n :=
      mul_le_mul_of_nonneg_left (hd_ge n) (hα0 (n + 1))
    have hmul2 : αSeq (n + 1) * d n ≤ α * d n :=
      mul_le_mul_of_nonneg_right (hα_le (n + 1)) (hd_nonneg n)
    refine max_le (by linarith) (add_nonneg (mul_nonneg hα_nonneg (hd_nonneg n)) (hθ (n + 1)))
  have hd_succ_sum : Summable (fun n ↦ d (n + 1)) := by
    refine summable_of_sum_range_le (fun n ↦ hd_nonneg (n + 1))
      (c := (α * d 0 + ∑' n, θ (n + 1)) / (1 - α)) fun N ↦ ?_
    have hsum_step : ∑ k ∈ Finset.range N, d (k + 1) ≤
        α * (∑ k ∈ Finset.range N, d k) + ∑ k ∈ Finset.range N, θ (k + 1) := by
      calc ∑ k ∈ Finset.range N, d (k + 1)
          ≤ ∑ k ∈ Finset.range N, (α * d k + θ (k + 1)) :=
            Finset.sum_le_sum fun k _ ↦ hd_step k
        _ = α * (∑ k ∈ Finset.range N, d k) + ∑ k ∈ Finset.range N, θ (k + 1) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hshift : ∑ k ∈ Finset.range N, d k ≤ d 0 + ∑ k ∈ Finset.range N, d (k + 1) := by
      have h1 := Finset.sum_range_succ d N
      have h2 := Finset.sum_range_succ' d N
      linarith [hd_nonneg N]
    have hθ_bound : ∑ k ∈ Finset.range N, θ (k + 1) ≤ ∑' k, θ (k + 1) :=
      hsum.sum_le_tsum (Finset.range N) (fun k _ ↦ hθ (k + 1))
    have hα_shift : α * (∑ k ∈ Finset.range N, d k) ≤
        α * d 0 + α * (∑ k ∈ Finset.range N, d (k + 1)) :=
      (mul_le_mul_of_nonneg_left hshift hα_nonneg).trans_eq (mul_add _ _ _)
    rw [le_div_iff₀ h1α_pos]
    linarith
  have hd_sum : Summable d := (summable_nat_add_iff 1).mp hd_succ_sum
  refine ⟨hd_sum, ?_⟩
  let s : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, d k
  let ψ : ℕ → ℝ := fun n ↦ φ n - s n
  have hψ_anti : Antitone ψ := antitone_nat_of_succ_le fun n ↦ by
    simp only [ψ, s, Finset.sum_range_succ]; linarith [hd_ge n]
  have hψ_bdd : BddBelow (range ψ) := by
    refine ⟨-(∑' k, d k), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hs_le : s n ≤ ∑' k, d k := hd_sum.sum_le_tsum (Finset.range n) (fun k _ ↦ hd_nonneg k)
    linarith [hφ n]
  have hψ_lim : Tendsto ψ atTop (𝓝 (⨅ n, ψ n)) := tendsto_atTop_ciInf hψ_anti hψ_bdd
  have hs_lim : Tendsto s atTop (𝓝 (∑' k, d k)) := hd_sum.hasSum.tendsto_sum_nat
  have hφ_lim : Tendsto φ atTop (𝓝 ((⨅ n, ψ n) + ∑' k, d k)) := by
    have heq : φ = fun n ↦ ψ n + s n := funext fun n ↦ (sub_add_cancel (φ n) (s n)).symm
    rw [heq]; exact hψ_lim.add hs_lim
  exact ⟨(⨅ n, ψ n) + ∑' k, d k, ge_of_tendsto' hφ_lim hφ, hφ_lim⟩

/-- First projection of `summable_posPart_sub_and_exists_tendsto_of_inertial_rec`: summability of
positive parts `max (φ (n + 1) - φ n) 0`. -/
theorem summable_posPart_sub_of_inertial_rec
    {φ θ αSeq : ℕ → ℝ} {α : ℝ}
    (hφ : ∀ n, 0 ≤ φ n) (hθ : ∀ n, 0 ≤ θ n)
    (hα0 : ∀ n, 0 ≤ αSeq n) (hα_le : ∀ n, αSeq n ≤ α) (hα_lt : α < 1)
    (hrec : ∀ n ≥ 1, φ (n + 1) ≤ φ n + αSeq n * (φ n - φ (n - 1)) + θ n)
    (hsum : Summable (fun n ↦ θ (n + 1))) :
    Summable (fun n ↦ max (φ (n + 1) - φ n) 0) :=
  (summable_posPart_sub_and_exists_tendsto_of_inertial_rec hφ hθ hα0 hα_le hα_lt hrec hsum).1

/-- Second projection of `summable_posPart_sub_and_exists_tendsto_of_inertial_rec`: existence of a
nonnegative limit of `φ`. -/
theorem exists_tendsto_of_inertial_rec
    {φ θ αSeq : ℕ → ℝ} {α : ℝ}
    (hφ : ∀ n, 0 ≤ φ n) (hθ : ∀ n, 0 ≤ θ n)
    (hα0 : ∀ n, 0 ≤ αSeq n) (hα_le : ∀ n, αSeq n ≤ α) (hα_lt : α < 1)
    (hrec : ∀ n ≥ 1, φ (n + 1) ≤ φ n + αSeq n * (φ n - φ (n - 1)) + θ n)
    (hsum : Summable (fun n ↦ θ (n + 1))) :
    ∃ φStar ≥ 0, Tendsto φ atTop (𝓝 φStar) :=
  (summable_posPart_sub_and_exists_tendsto_of_inertial_rec hφ hθ hα0 hα_le hα_lt hrec hsum).2

end AlvarezAttouch

section OpialPrinciple

section NormedOpial

variable {E : Type*} [NormedAddCommGroup E]

private lemma isBounded_range_of_exists_tendsto_norm_sub {x : ℕ → E} {z₀ : E} {l₀ : ℝ}
    (hl₀ : Tendsto (fun n ↦ ‖x n - z₀‖) atTop (𝓝 l₀)) : IsBounded (range x) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hl₀)
  refine isBounded_iff_forall_norm_le.mpr ⟨R + ‖z₀‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hn : ‖x n - z₀‖ ≤ R := by
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using hR ‖x n - z₀‖ (mem_range_self n)
  calc ‖x n‖ = ‖(x n - z₀) + z₀‖ := by rw [sub_add_cancel]
    _ ≤ ‖x n - z₀‖ + ‖z₀‖ := norm_add_le _ _
    _ ≤ R + ‖z₀‖ := by linarith

/-- If a subsequence `x ∘ φ` converges in norm to `z` and `lim_{n → ∞} ‖x n - z‖` exists, then
the full sequence `x` converges in norm to `z`. -/
theorem tendsto_of_subseq_tendsto_of_exists_tendsto_norm_sub {x : ℕ → E} {z : E}
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hsub : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 z))
    (hlim : ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 l)) :
    Tendsto x atTop (𝓝 z) := by
  obtain ⟨l, hl⟩ := hlim
  have hsub_norm : Tendsto (fun k ↦ ‖x (φ k) - z‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hsub
  have hl_eq : l = 0 := tendsto_nhds_unique (hl.comp hφ.tendsto_atTop) hsub_norm
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (hl_eq ▸ hl)

/-- Strong Opial convergence theorem in proper normed spaces (including
`EuclideanSpace ℝ (Fin n)`): if `C` is nonempty, `lim_{n → ∞} ‖x n - z‖` exists for every `z ∈ C`,
and every norm-convergent subsequence limit of `x` belongs to `C`, then `x` converges strongly to
a point in `C`. -/
theorem exists_mem_and_tendsto_of_forall_norm_tendsto [ProperSpace E]
    {C : Set E} {x : ℕ → E} (hC : C.Nonempty)
    (hlim : ∀ z ∈ C, ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 l))
    (hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : E,
      Tendsto (fun k ↦ x (φ k)) atTop (𝓝 z) → z ∈ C) :
    ∃ z ∈ C, Tendsto x atTop (𝓝 z) := by
  obtain ⟨z₀, hz₀⟩ := hC
  obtain ⟨l₀, hl₀⟩ := hlim z₀ hz₀
  have hcomp : IsCompact (closure (range x)) :=
    (isBounded_range_of_exists_tendsto_norm_sub hl₀).isCompact_closure
  obtain ⟨z, -, φ, hφ, hsub⟩ :=
    hcomp.tendsto_subseq fun n ↦ subset_closure (mem_range_self n)
  have hz : z ∈ C := hcluster φ hφ z hsub
  exact ⟨z, hz, tendsto_of_subseq_tendsto_of_exists_tendsto_norm_sub hφ hsub (hlim z hz)⟩

end NormedOpial

section InnerProductOpial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Uniqueness of weak sequential cluster points in `C` when `lim_{n → ∞} ‖x n - z‖` exists for
every `z ∈ C`. -/
theorem eq_of_tendsto_subseq_toWeakSpace_of_forall_norm_tendsto
    {C : Set E} {x : ℕ → E}
    (hlim : ∀ z ∈ C, ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 l))
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    {z₁ z₂ : E} (hz₁ : z₁ ∈ C) (hz₂ : z₂ ∈ C)
    (hlim₁ : Tendsto (fun k ↦ toWeakSpace ℝ E (x (φ k))) atTop (𝓝 (toWeakSpace ℝ E z₁)))
    (hlim₂ : Tendsto (fun k ↦ toWeakSpace ℝ E (x (ψ k))) atTop (𝓝 (toWeakSpace ℝ E z₂))) :
    z₁ = z₂ := by
  obtain ⟨l₁, hl₁⟩ := hlim z₁ hz₁
  obtain ⟨l₂, hl₂⟩ := hlim z₂ hz₂
  have hdiff : Tendsto (fun n ↦ ‖x n - z₁‖ ^ 2 - ‖x n - z₂‖ ^ 2) atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    (hl₁.pow 2).sub (hl₂.pow 2)
  have hid (w : E) : ‖w - z₁‖ ^ 2 - ‖w - z₂‖ ^ 2 =
      ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, w⟫_ℝ := by
    rw [norm_sub_sq_real w z₁, norm_sub_sq_real w z₂]
    have hinner : ⟪w, z₁⟫_ℝ - ⟪w, z₂⟫_ℝ = ⟪z₁ - z₂, w⟫_ℝ := by
      rw [← inner_sub_right, real_inner_comm]
    linarith
  have hφ_diff := hdiff.comp hφ.tendsto_atTop
  have hψ_diff := hdiff.comp hψ.tendsto_atTop
  have hφ_inner : Tendsto (fun k ↦ ⟪z₁ - z₂, x (φ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₁⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₁) (innerSL ℝ (z₁ - z₂))
  have hψ_inner : Tendsto (fun k ↦ ⟪z₁ - z₂, x (ψ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₂⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₂) (innerSL ℝ (z₁ - z₂))
  have hφ_rhs : Tendsto (fun k ↦ ‖x (φ k) - z₁‖ ^ 2 - ‖x (φ k) - z₂‖ ^ 2)
      atTop (𝓝 (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ)) :=
    (tendsto_const_nhds.sub (hφ_inner.const_mul 2)).congr fun k ↦ (hid (x (φ k))).symm
  have hψ_rhs : Tendsto (fun k ↦ ‖x (ψ k) - z₁‖ ^ 2 - ‖x (ψ k) - z₂‖ ^ 2)
      atTop (𝓝 (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ)) :=
    (tendsto_const_nhds.sub (hψ_inner.const_mul 2)).congr fun k ↦ (hid (x (ψ k))).symm
  have heq₁ := tendsto_nhds_unique hφ_diff hφ_rhs
  have heq₂ := tendsto_nhds_unique hψ_diff hψ_rhs
  have hzero : ⟪z₁ - z₂, z₁ - z₂⟫_ℝ = 0 := by rw [inner_sub_right]; linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- Opial's weak convergence theorem with unique limit: in a complete real inner product space `E`,
if `C : Set E` is nonempty, `lim_{n → ∞} ‖x n - z‖` exists for every `z ∈ C`, and every sequential
weak cluster point of `x` belongs to `C`, then `x` converges weakly to a unique point in `C`. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_of_forall_norm_tendsto [CompleteSpace E]
    {C : Set E} {x : ℕ → E} (hC : C.Nonempty)
    (hlim : ∀ z ∈ C, ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 l))
    (hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : E,
      Tendsto (fun k ↦ toWeakSpace ℝ E (x (φ k))) atTop (𝓝 (toWeakSpace ℝ E z)) → z ∈ C) :
    ∃! z : E, z ∈ C ∧ Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E z)) := by
  obtain ⟨z₀, hz₀⟩ := hC
  obtain ⟨l₀, hl₀⟩ := hlim z₀ hz₀
  have hbdd : IsBounded (range x) := isBounded_range_of_exists_tendsto_norm_sub hl₀
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ E '' range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  obtain ⟨xStar, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  have hxStar_mem : xStar ∈ C := hcluster φ₀ hφ₀ xStar hlim₀
  have hfull : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E xStar)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨z, τ, hτ, hlim_z⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun k ↦ x (ν (σ k))) fun _ ↦ mem_range_self _
    have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
    have hz_mem : z ∈ C := hcluster (fun k ↦ ν (σ (τ k))) hψ z hlim_z
    have hz_eq : z = xStar :=
      eq_of_tendsto_subseq_toWeakSpace_of_forall_norm_tendsto hlim hψ hφ₀ hz_mem hxStar_mem
        hlim_z hlim₀
    exact ⟨fun k ↦ σ (τ k), hz_eq ▸ hlim_z⟩
  refine ⟨xStar, ⟨hxStar_mem, hfull⟩, ?_⟩
  rintro y ⟨-, hy_lim⟩
  exact (toWeakSpace ℝ E).injective (tendsto_nhds_unique hy_lim hfull)

/-- Opial's weak convergence theorem: in a complete real inner product space `E`, if `C : Set E`
is nonempty, `lim_{n → ∞} ‖x n - z‖` exists for every `z ∈ C`, and every sequential weak cluster
point of `x` belongs to `C`, then `x` converges weakly to a point in `C`. -/
theorem exists_mem_and_tendsto_toWeakSpace_of_forall_norm_tendsto [CompleteSpace E]
    {C : Set E} {x : ℕ → E} (hC : C.Nonempty)
    (hlim : ∀ z ∈ C, ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 l))
    (hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : E,
      Tendsto (fun k ↦ toWeakSpace ℝ E (x (φ k))) atTop (𝓝 (toWeakSpace ℝ E z)) → z ∈ C) :
    ∃ z ∈ C, Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E z)) := by
  obtain ⟨z, ⟨hzC, hz_lim⟩, -⟩ :=
    existsUnique_mem_and_tendsto_toWeakSpace_of_forall_norm_tendsto hC hlim hcluster
  exact ⟨z, hzC, hz_lim⟩

/-- On a finite-dimensional real inner product space, weak convergence in `WeakSpace ℝ E` is
equivalent to norm convergence in `E`. -/
theorem tendsto_toWeakSpace_iff_tendsto [FiniteDimensional ℝ E] {ι : Type*} {l : Filter ι}
    {u : ι → E} {z : E} :
    Tendsto (fun i ↦ toWeakSpace ℝ E (u i)) l (𝓝 (toWeakSpace ℝ E z)) ↔
      Tendsto u l (𝓝 z) := by
  refine ⟨fun hw ↦ ?_, fun hs ↦ ((toWeakSpaceCLM ℝ E).continuous.tendsto z).comp hs⟩
  let b := stdOrthonormalBasis ℝ E
  have hcoord (j : Fin (Module.finrank ℝ E)) :
      Tendsto (fun i ↦ ⟪b j, u i⟫_ℝ) l (𝓝 ⟪b j, z⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) (innerSL ℝ (b j))
  have hsum : ∀ s : Finset (Fin (Module.finrank ℝ E)),
      Tendsto (fun i ↦ ∑ j ∈ s, ⟪b j, u i⟫_ℝ • b j) l (𝓝 (∑ j ∈ s, ⟪b j, z⟫_ℝ • b j)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      exact ((hcoord a).smul_const (b a)).add ih
  simpa only [b.sum_repr'] using hsum Finset.univ

end InnerProductOpial

end OpialPrinciple

end Papers.«arxiv_2011_12825»
