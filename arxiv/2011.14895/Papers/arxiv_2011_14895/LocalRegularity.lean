module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Hinz, Sara van de Geer, "Deep ReLU
   Programming", arXiv:2011.14895, https://arxiv.org/abs/2011.14895. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2011_14895.NetworkAndPatterns

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Critical Indices, Critical Kernels, and Regularity

This module formalizes the local analysis and regularity theory of feed-forward ReLU neural
networks from Peter Hinz and Sara van de Geer, *Deep ReLU Programming* (`arXiv:2011.14895`),
proved under standard Lean axioms.

## Main declarations

- `ReLUNetwork.criticalIndices`, `ReLUNetwork.subjCriticalIndices`: objective critical indices
  `C(x)` and subjective critical indices `C̃_s(x)`, neighborhood constancy away from critical
  indices, vanishing of hyperplane signs and ReLU arguments on critical indices, exact
  characterization `c ∈ C̃_s(x) ↔ Ã_s(x)_c = 0 ∧ ṽ_{s,c} ≠ 0`, and local compatibility stability
  `S^C(y) ⊆ S^C(x)` near `x`.
- `exampleCSubNet`, `exampleCSubPattern`, `exampleCSupNet`, `exampleCSupPattern`: concrete
  two-hidden-layer examples demonstrating both `C(0) ⊂ C̃_s(0)` and `C̃_s(0) ⊂ C(0)` without
  regularity.
- `ReLUNetwork.subjCriticalKernel`, `ReLUNetwork.criticalKernel`, `ReLUNetwork.criticalDf`:
  subjective and objective critical kernels as linear subspaces of `ℝ^{n₀}`, stability
  `Ker^C(x) = Ker̃_s^C(x)`, local equality of `{v | H(x + v) = H(x)}` with `Ker^C(x)` on a ball
  around `0`, exact orthogonal-complement rank-nullity, and the lower bound
  `df^C(x) ≥ n₀ - |C̃_s(x)|`.
- `ReLUNetwork.IsVertex`, `ReLUNetwork.IsRegularPoint`, `ReLUNetwork.IsRegularVertex`,
  `ReLUNetwork.IsRegular`: vertices, regular points, regular vertices, and regular networks.
- `ReLUNetwork.normalVec_sub_of_flip`, `ReLUNetwork.normalVec_eq_smul_of_single_diff`:
  single-coordinate activation flip formula and collinearity of newly nonzero normal vectors.
- `ReLUNetwork.IsRegularPoint.criticalIndices_eq_subj`: stability of critical indices at regular
  points (`C(x) = C̃_s(x)` for all `s ∈ S^C(x)`).
- `ReLUNetwork.IsRegularPoint.card_criticalIndices_eq`,
  `ReLUNetwork.IsRegularVertex.card_criticalIndices`,
  `ReLUNetwork.IsRegularVertex.orientedNormalVec_linearIndependent`,
  `ReLUNetwork.finite_regularVertices`, `ReLUNetwork.ker_firstWeight_subset_criticalKernel`,
  `ReLUNetwork.exists_isVertex_implies_firstWeight_injective`,
  `ReLUNetwork.inputDim_eq_zero_of_isVertex_of_depth_zero`: downstream structural properties of
  regular points and vertices.

## Source correspondence

Formalizes `DRLProgramming.tex`:
- §2.4.1 (`eq:C`, `eq:subjectiveC`, `lem:zero`, `ex:CSub`, `ex:CSup`) and §A.2 (`lem:localCompat`):
  `ReLUNetwork.criticalIndices`, `ReLUNetwork.subjCriticalIndices`,
  `ReLUNetwork.hyperplanePattern_eq_zero_of_mem_criticalIndices`,
  `ReLUNetwork.subjHyperplanePattern_eq_zero_of_mem_subjCriticalIndices`,
  `exampleCSubNet_criticalIndices_ssubset_subjCriticalIndices`,
  `exampleCSupNet_subjCriticalIndices_ssubset_criticalIndices`,
  `ReLUNetwork.exists_ball_compatiblePatterns_subset`.
- §2.4.2 (`eq:hyperKernel`, `lem:sameKernel`, `lem:tildeKernel`, `lem:hyperKernelEquality`,
  `eq:df`, `lem:dfge`) and §A.2: `ReLUNetwork.subjCriticalKernel`, `ReLUNetwork.criticalKernel`,
  `ReLUNetwork.criticalKernel_eq_subjCriticalKernel`,
  `ReLUNetwork.mem_subjCriticalKernel_iff_forall_subjReluArgs_eq_zero`,
  `ReLUNetwork.exists_ball_hyperplanePattern_eq_inter_criticalKernel`, `ReLUNetwork.criticalDf`,
  `ReLUNetwork.le_criticalDf_add_card_subjCriticalIndices`.
- §2.5 (`lem:tildeV`, `lem:nonzeroChanging`):
  `ReLUNetwork.subjReluArgs_add_eq_inner_of_mem_subjCriticalIndices`,
  `ReLUNetwork.normalVec_ne_zero_of_mem_subjCriticalIndices`.
- §2.6 (`thm:regularity`) and §A.3.1 (`lem:collinear`): `ReLUNetwork.IsVertex`,
  `ReLUNetwork.IsRegularPoint`, `ReLUNetwork.IsRegularVertex`, `ReLUNetwork.IsRegular`,
  `ReLUNetwork.normalVec_sub_of_flip`, `ReLUNetwork.normalVec_eq_smul_of_single_diff`,
  `ReLUNetwork.IsRegularPoint.criticalIndices_eq_subj`, `ReLUNetwork.finite_regularVertices`.
-/

public section

open Matrix

namespace Papers.arxiv_2011_14895

/-! ### Private Metric, Continuity, and Linear-Algebra Helpers -/

/-- A map into a finite type takes more than one value on `Metric.ball x ε` (`ε > 0`) iff it takes
a value distinct from its value at `x` somewhere in that ball. -/
private theorem one_lt_ncard_image_ball_iff {α : Type*} [Finite α]
    {E : Type*} [PseudoMetricSpace E] (g : E → α) {x : E} {ε : ℝ} (hε : 0 < ε) :
    1 < (Set.image g (Metric.ball x ε)).ncard ↔ ∃ y ∈ Metric.ball x ε, g y ≠ g x := by
  rw [Set.one_lt_ncard (Set.toFinite _)]
  constructor
  · rintro ⟨a, ⟨y₁, hy₁, rfl⟩, b, ⟨y₂, hy₂, rfl⟩, hne⟩
    by_cases h1 : g y₁ = g x
    · exact ⟨y₂, hy₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
    · exact ⟨y₁, hy₁, h1⟩
  · rintro ⟨y, hy, hne⟩
    exact ⟨g y, ⟨y, hy, rfl⟩, g x, ⟨x, Metric.mem_ball_self hε, rfl⟩, hne⟩

/-- Uniform radius extraction for finitely many predicates that each hold on a ball around `x`. -/
private theorem exists_uniform_ball_const {ι : Type*} [Finite ι] {α : Type*}
    {E : Type*} [PseudoMetricSpace E] {x : E} {g : E → ι → α} {P : ι → Prop}
    (h : ∀ i, P i → ∃ ε > 0, ∀ y ∈ Metric.ball x ε, g y i = g x i) :
    ∃ ε > 0, ∀ i, P i → ∀ y ∈ Metric.ball x ε, g y i = g x i := by
  classical
  let _ := Fintype.ofFinite ι
  choose δ hδ_pos hδ_eq using fun i : {i // P i} ↦ h i.1 i.2
  by_cases hne : (Finset.univ : Finset {i // P i}).Nonempty
  · refine ⟨Finset.univ.inf' hne δ, (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hδ_pos i, ?_⟩
    intro i hi y hy
    exact hδ_eq ⟨i, hi⟩ y
      (Metric.ball_subset_ball (Finset.inf'_le δ (Finset.mem_univ ⟨i, hi⟩)) hy)
  · exact ⟨1, zero_lt_one, fun i hi ↦ False.elim (hne ⟨⟨i, hi⟩, Finset.mem_univ _⟩)⟩

/-- A continuous real-valued function that is nonzero at `x` has constant sign on a ball around
`x`. -/
private theorem exists_ball_sign_eq_of_ne_zero {E : Type*} [PseudoMetricSpace E]
    {a : E → ℝ} (ha : Continuous a) {x : E} (hne : a x ≠ 0) :
    ∃ ε > 0, ∀ y ∈ Metric.ball x ε, SignType.sign (a y) = SignType.sign (a x) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt ha continuous_const) x hlt
    exact ⟨ε, hε, fun y hy ↦ by rw [sign_neg (hball hy), sign_neg hlt]⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const ha) x hgt
    exact ⟨ε, hε, fun y hy ↦ by rw [sign_pos (hball hy), sign_pos hgt]⟩

/-- Every vector in `EuclideanSpace ℝ (Fin m)` expands in the standard coordinate basis. -/
private theorem euclideanSpace_eq_sum_single {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) :
    w = ∑ i : Fin m, w.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- Scaling each vector of a linearly independent family by `±1` preserves linear independence. -/
private theorem linearIndependent_sign_smul {ι : Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v : ι → E} (hv : LinearIndependent ℝ v) (b : ι → Bool) :
    LinearIndependent ℝ (fun i ↦ if b i then v i else -v i) := by
  rw [linearIndependent_iff'] at hv ⊢
  intro s g hg i hi
  let g' : ι → ℝ := fun j ↦ if b j then g j else -g j
  have hg' : ∑ j ∈ s, g' j • v j = 0 := by
    convert hg using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [g']
    cases b j <;> simp
  have hzero : g' i = 0 := hv s g' hg' i hi
  dsimp only [g'] at hzero
  cases hb : b i <;> rw [hb] at hzero
  · simpa using hzero
  · simpa using hzero

/-- For any linearly independent family in `ℝ^{n₀}`, there exists a vector having prescribed inner
products with every member of the family. -/
private theorem exists_inner_eq_of_linearIndependent {m : ℕ} {ι : Type*}
    {u : ι → EuclideanSpace ℝ (Fin m)} (hu : LinearIndependent ℝ u) (c : ι → ℝ) :
    ∃ d : EuclideanSpace ℝ (Fin m), ∀ i, inner ℝ d (u i) = c i := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℝ (Set.range u)
  let b := Module.Basis.span hu
  let φ : K →ₗ[ℝ] ℝ := b.constr ℝ c
  let ψ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ := φ.comp K.orthogonalProjectionOnto.toLinearMap
  let d : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun r ↦ ψ (EuclideanSpace.single r 1))
  refine ⟨d, fun i ↦ ?_⟩
  have hinner : ∀ w : EuclideanSpace ℝ (Fin m), inner ℝ d w = ψ w := by
    intro w
    calc
      inner ℝ d w = ∑ r : Fin m, w.ofLp r * d.ofLp r := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun r _ ↦ by simp
      _ = ∑ r : Fin m, w.ofLp r * ψ (EuclideanSpace.single r 1) := by rfl
      _ = ψ (∑ r : Fin m, w.ofLp r • EuclideanSpace.single r 1) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, smul_eq_mul]
      _ = ψ w := by rw [← euclideanSpace_eq_sum_single w]
  rw [hinner (u i)]
  change φ (K.orthogonalProjectionOnto (u i)) = c i
  have hb : (b i : EuclideanSpace ℝ (Fin m)) = u i := by
    dsimp only [b]
    rw [Module.Basis.span_apply]
  rw [← hb, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (b i)]
  exact b.constr_basis ℝ c i

/-! ### Critical Indices and Local Compatibility -/

namespace ReLUNetwork

variable {L : ℕ} {n : Fin (L + 1) → ℕ}

/-- Linear independence of normal vectors on `S` implies linear independence of oriented normal
vectors on `S`. -/
private theorem linearIndependent_orientedNormalVec (f : ReLUNetwork n) (s : ActivationPattern n)
    {S : Finset (NeuronIdx n)}
    (hv : LinearIndependent ℝ (fun c : S ↦ f.normalVec s c.1.1 c.1.2)) :
    LinearIndependent ℝ (fun c : S ↦ f.orientedNormalVec s c.1.1 c.1.2) := by
  have heq : (fun c : S ↦ f.orientedNormalVec s c.1.1 c.1.2) =
      (fun c : S ↦ if s c.1.1 c.1.2 then f.normalVec s c.1.1 c.1.2
        else -f.normalVec s c.1.1 c.1.2) := by
    funext c
    exact f.orientedNormalVec_def s c.1.1 c.1.2
  rw [heq]
  exact linearIndependent_sign_smul hv (fun c ↦ s c.1.1 c.1.2)

/-- The set `C(x)` of objective critical neuron indices at `x`: neurons whose objective hyperplane
sign is not constant on any open ball around `x`. -/
noncomputable def criticalIndices (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    Finset (NeuronIdx n) := by
  classical
  exact Finset.univ.filter fun c ↦
    ∀ ε > 0, (Set.image (fun y ↦ f.hyperplanePattern y c.1 c.2) (Metric.ball x ε)).ncard > 1

/-- Definitional unfolding lemma for `ReLUNetwork.criticalIndices`. -/
theorem criticalIndices_def (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    ∀ c, c ∈ f.criticalIndices x ↔
      ∀ ε > 0, (Set.image (fun y ↦ f.hyperplanePattern y c.1 c.2) (Metric.ball x ε)).ncard > 1 := by
  intro c
  classical
  simp [criticalIndices]

/-- Membership characterization for `ReLUNetwork.criticalIndices`. -/
@[simp, grind =]
theorem mem_criticalIndices_iff (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0)))
    (c : NeuronIdx n) :
    c ∈ f.criticalIndices x ↔
      ∀ ε > 0, 1 < (Set.image (fun y ↦ f.hyperplanePattern y c.1 c.2) (Metric.ball x ε)).ncard :=
  f.criticalIndices_def x c

/-- Equivalent witness characterization for `ReLUNetwork.criticalIndices`: `c ∈ C(x)` iff every
open ball around `x` contains a point where the hyperplane sign of neuron `c` differs from its
value at `x`. -/
theorem mem_criticalIndices_iff_exists_ne (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0)))
    (c : NeuronIdx n) :
    c ∈ f.criticalIndices x ↔
      ∀ ε > 0, ∃ y ∈ Metric.ball x ε,
        f.hyperplanePattern y c.1 c.2 ≠ f.hyperplanePattern x c.1 c.2 := by
  rw [f.mem_criticalIndices_iff]
  exact forall₂_congr fun ε hε ↦
    one_lt_ncard_image_ball_iff (fun y ↦ f.hyperplanePattern y c.1 c.2) hε

/-- The set `C̃_s(x)` of subjective critical neuron indices at `x` under activation pattern `s`:
neurons whose subjective hyperplane sign is not constant on any open ball around `x`. -/
noncomputable def subjCriticalIndices (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) : Finset (NeuronIdx n) := by
  classical
  exact Finset.univ.filter fun c ↦
    ∀ ε > 0, (Set.image (fun y ↦ f.subjHyperplanePattern s y c.1 c.2) (Metric.ball x ε)).ncard > 1

/-- Definitional unfolding lemma for `ReLUNetwork.subjCriticalIndices`. -/
theorem subjCriticalIndices_def (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) :
    ∀ c, c ∈ f.subjCriticalIndices s x ↔
      ∀ ε > 0,
        (Set.image (fun y ↦ f.subjHyperplanePattern s y c.1 c.2) (Metric.ball x ε)).ncard > 1 := by
  intro c
  classical
  simp [subjCriticalIndices]

/-- Membership characterization for `ReLUNetwork.subjCriticalIndices`. -/
@[simp, grind =]
theorem mem_subjCriticalIndices_iff (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) (c : NeuronIdx n) :
    c ∈ f.subjCriticalIndices s x ↔
      ∀ ε > 0,
        1 < (Set.image (fun y ↦ f.subjHyperplanePattern s y c.1 c.2) (Metric.ball x ε)).ncard :=
  f.subjCriticalIndices_def s x c

/-- Equivalent witness characterization for `ReLUNetwork.subjCriticalIndices`: `c ∈ C̃_s(x)` iff
every open ball around `x` contains a point where the subjective hyperplane sign of neuron `c`
differs from its value at `x`. -/
theorem mem_subjCriticalIndices_iff_exists_ne (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) (c : NeuronIdx n) :
    c ∈ f.subjCriticalIndices s x ↔
      ∀ ε > 0, ∃ y ∈ Metric.ball x ε,
        f.subjHyperplanePattern s y c.1 c.2 ≠ f.subjHyperplanePattern s x c.1 c.2 := by
  rw [f.mem_subjCriticalIndices_iff]
  exact forall₂_congr fun ε hε ↦
    one_lt_ncard_image_ball_iff (fun y ↦ f.subjHyperplanePattern s y c.1 c.2) hε

/-- Every non-critical neuron has constant objective hyperplane sign on some open ball around `x`.
-/
theorem exists_ball_hyperplanePattern_eq_of_not_mem (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} {c : NeuronIdx n} (hc : c ∉ f.criticalIndices x) :
    ∃ ε > 0, ∀ y ∈ Metric.ball x ε,
      f.hyperplanePattern y c.1 c.2 = f.hyperplanePattern x c.1 c.2 := by
  rw [f.mem_criticalIndices_iff_exists_ne] at hc
  push Not at hc
  exact hc

/-- Every subjectively non-critical neuron has constant subjective hyperplane sign on some open
ball around `x`. -/
theorem exists_ball_subjHyperplanePattern_eq_of_not_mem (f : ReLUNetwork n)
    {s : ActivationPattern n} {x : EuclideanSpace ℝ (Fin (n 0))} {c : NeuronIdx n}
    (hc : c ∉ f.subjCriticalIndices s x) :
    ∃ ε > 0, ∀ y ∈ Metric.ball x ε,
      f.subjHyperplanePattern s y c.1 c.2 = f.subjHyperplanePattern s x c.1 c.2 := by
  rw [f.mem_subjCriticalIndices_iff_exists_ne] at hc
  push Not at hc
  exact hc

/-- Uniform neighborhood constancy of objective hyperplane signs on all non-critical indices. -/
theorem exists_ball_noncritical_const (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    ∃ ε > 0, ∀ c : NeuronIdx n, c ∉ f.criticalIndices x →
      ∀ y ∈ Metric.ball x ε, f.hyperplanePattern y c.1 c.2 = f.hyperplanePattern x c.1 c.2 :=
  exists_uniform_ball_const (g := fun y (c : NeuronIdx n) ↦ f.hyperplanePattern y c.1 c.2)
    fun _ hc ↦ f.exists_ball_hyperplanePattern_eq_of_not_mem hc

/-- Uniform neighborhood constancy of subjective hyperplane signs on all subjectively non-critical
indices. -/
theorem exists_ball_subjNoncritical_const (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) :
    ∃ ε > 0, ∀ c : NeuronIdx n, c ∉ f.subjCriticalIndices s x →
      ∀ y ∈ Metric.ball x ε,
        f.subjHyperplanePattern s y c.1 c.2 = f.subjHyperplanePattern s x c.1 c.2 :=
  exists_uniform_ball_const (g := fun y (c : NeuronIdx n) ↦ f.subjHyperplanePattern s y c.1 c.2)
    fun _ hc ↦ f.exists_ball_subjHyperplanePattern_eq_of_not_mem hc

/-- Every objective critical neuron has vanishing objective ReLU argument at `x`. -/
theorem reluArgs_eq_zero_of_mem_criticalIndices (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} {c : NeuronIdx n} (hc : c ∈ f.criticalIndices x) :
    f.reluArgs x c.1 c.2 = 0 := by
  by_contra hne
  obtain ⟨ε, hε, hconst⟩ :=
    exists_ball_sign_eq_of_ne_zero (f.continuous_reluArgs_coord c.1 c.2) hne
  obtain ⟨y, hy, hyne⟩ := (f.mem_criticalIndices_iff_exists_ne x c).mp hc ε hε
  rw [f.hyperplanePattern_apply, f.hyperplanePattern_apply] at hyne
  exact hyne (hconst y hy)

/-- Every objective critical neuron has objective hyperplane sign `0` at `x`. -/
theorem hyperplanePattern_eq_zero_of_mem_criticalIndices (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} {c : NeuronIdx n} (hc : c ∈ f.criticalIndices x) :
    f.hyperplanePattern x c.1 c.2 = 0 := by
  rw [hyperplanePattern_apply, f.reluArgs_eq_zero_of_mem_criticalIndices hc, sign_zero]

/-- Every subjective critical neuron has vanishing subjective ReLU argument at `x`. -/
theorem subjReluArgs_eq_zero_of_mem_subjCriticalIndices (f : ReLUNetwork n)
    {s : ActivationPattern n} {x : EuclideanSpace ℝ (Fin (n 0))} {c : NeuronIdx n}
    (hc : c ∈ f.subjCriticalIndices s x) :
    f.subjReluArgs s x c.1 c.2 = 0 := by
  by_contra hne
  obtain ⟨ε, hε, hconst⟩ :=
    exists_ball_sign_eq_of_ne_zero (f.continuous_subjReluArgs_coord s c.1 c.2) hne
  obtain ⟨y, hy, hyne⟩ := (f.mem_subjCriticalIndices_iff_exists_ne s x c).mp hc ε hε
  rw [f.subjHyperplanePattern_apply, f.subjHyperplanePattern_apply] at hyne
  exact hyne (hconst y hy)

/-- Every subjective critical neuron has subjective hyperplane sign `0` at `x`. -/
theorem subjHyperplanePattern_eq_zero_of_mem_subjCriticalIndices (f : ReLUNetwork n)
    {s : ActivationPattern n} {x : EuclideanSpace ℝ (Fin (n 0))} {c : NeuronIdx n}
    (hc : c ∈ f.subjCriticalIndices s x) :
    f.subjHyperplanePattern s x c.1 c.2 = 0 := by
  rw [subjHyperplanePattern_apply, f.subjReluArgs_eq_zero_of_mem_subjCriticalIndices hc, sign_zero]

/-- For every subjective critical neuron `c ∈ C̃_s(x)`, shifting `x` by `v` evaluates its subjective
ReLU argument directly as the inner product `⟨v, ṽ_{s,c}⟩`. -/
theorem subjReluArgs_add_eq_inner_of_mem_subjCriticalIndices (f : ReLUNetwork n)
    {s : ActivationPattern n} {x : EuclideanSpace ℝ (Fin (n 0))} {c : NeuronIdx n}
    (hc : c ∈ f.subjCriticalIndices s x) (v : EuclideanSpace ℝ (Fin (n 0))) :
    f.subjReluArgs s (x + v) c.1 c.2 = inner ℝ v (f.normalVec s c.1 c.2) := by
  rw [f.subjReluArgs_add, f.subjReluArgs_eq_zero_of_mem_subjCriticalIndices hc, zero_add]

/-- Every subjective critical neuron has a nonzero normal vector `ṽ_{s,c} ≠ 0`. -/
theorem normalVec_ne_zero_of_mem_subjCriticalIndices (f : ReLUNetwork n)
    {s : ActivationPattern n} {x : EuclideanSpace ℝ (Fin (n 0))} {c : NeuronIdx n}
    (hc : c ∈ f.subjCriticalIndices s x) :
    f.normalVec s c.1 c.2 ≠ 0 := by
  intro hv0
  obtain ⟨y, _, hyne⟩ := (f.mem_subjCriticalIndices_iff_exists_ne s x c).mp hc 1 zero_lt_one
  apply hyne
  simp only [subjHyperplanePattern_apply, f.subjReluArgs_eq_inner_add, hv0, inner_zero_right,
    zero_add]

/-- Exact algebraic characterization of subjective critical indices: a neuron belongs to `C̃_s(x)`
if and only if its subjective ReLU argument vanishes at `x` and its normal vector is nonzero. -/
theorem mem_subjCriticalIndices_iff_eq_zero_and_ne_zero (f : ReLUNetwork n)
    (s : ActivationPattern n) (x : EuclideanSpace ℝ (Fin (n 0))) (c : NeuronIdx n) :
    c ∈ f.subjCriticalIndices s x ↔
      f.subjReluArgs s x c.1 c.2 = 0 ∧ f.normalVec s c.1 c.2 ≠ 0 := by
  constructor
  · intro hc
    exact ⟨f.subjReluArgs_eq_zero_of_mem_subjCriticalIndices hc,
      f.normalVec_ne_zero_of_mem_subjCriticalIndices hc⟩
  · rintro ⟨h0, hv⟩
    rw [f.mem_subjCriticalIndices_iff_exists_ne]
    intro ε hε
    let v := f.normalVec s c.1 c.2
    have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let t : ℝ := ε / (2 * ‖v‖)
    have ht_pos : 0 < t := div_pos hε (by positivity)
    refine ⟨x + t • v, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      have hmul : t * ‖v‖ = ε / 2 := by
        dsimp only [t]
        field_simp [hnorm.ne']
      linarith
    · have harg : f.subjReluArgs s (x + t • v) c.1 c.2 = t * (‖v‖ ^ 2) := by
        rw [f.subjReluArgs_add_smul, h0, zero_add]
        dsimp only [v]
        rw [real_inner_self_eq_norm_sq]
      have hpos : 0 < f.subjReluArgs s (x + t • v) c.1 c.2 := by
        rw [harg]
        positivity
      rw [subjHyperplanePattern_apply, subjHyperplanePattern_apply, h0, sign_zero, sign_pos hpos]
      decide

/-- Local inclusion of compatible activation patterns: every point `x` has an open ball on which
every compatible pattern is also compatible at `x`. -/
theorem exists_ball_compatiblePatterns_subset (f : ReLUNetwork n)
    (x : EuclideanSpace ℝ (Fin (n 0))) :
    ∃ ε > 0, ∀ y ∈ Metric.ball x ε, f.compatiblePatterns y ⊆ f.compatiblePatterns x := by
  obtain ⟨ε, hε, hconst⟩ := f.exists_ball_noncritical_const x
  refine ⟨ε, hε, fun y hy s hs ↦ ?_⟩
  rw [mem_compatiblePatterns_iff, isCompatible_iff] at hs ⊢
  intro l j
  by_cases hc : (⟨l, j⟩ : NeuronIdx n) ∈ f.criticalIndices x
  · rw [f.hyperplanePattern_eq_zero_of_mem_criticalIndices hc]
    simp
  · rw [← hconst ⟨l, j⟩ hc y hy]
    exact hs l j

end ReLUNetwork

/-! ### Instability Counterexamples for Critical Indices -/

/-- Two-hidden-layer network of architecture `(1, 2, 1, 1)` with `W₁ = [1; 1]`, `W₂ = [1, -1]`,
`b₁ = 0`, `b₂ = 0`, `W₃ = [1]`, `b₃ = 0`, showing `C(0) ⊂ C̃_s(0)`. -/
def exampleCSubNet : ReLUNetwork ![1, 2, 1] where
  weight
    | ⟨0, _⟩ => !![1; 1]
    | ⟨1, _⟩ => !![1, -1]
  bias
    | ⟨0, _⟩ => ![0, 0]
    | ⟨1, _⟩ => ![0]
  outWeight := ![1]
  outBias := 0

/-- Compatible activation pattern `((false, true), true)` for `exampleCSubNet` at `0`. -/
def exampleCSubPattern : ActivationPattern ![1, 2, 1]
  | ⟨0, _⟩ => ![false, true]
  | ⟨1, _⟩ => ![true]

/-- Explicit objective ReLU arguments of `exampleCSubNet`. -/
theorem exampleCSubNet_reluArgs (x : EuclideanSpace ℝ (Fin 1)) :
    exampleCSubNet.reluArgs x 0 (0 : Fin 2) = x.ofLp 0 ∧
    exampleCSubNet.reluArgs x 0 (1 : Fin 2) = x.ofLp 0 ∧
    exampleCSubNet.reluArgs x 1 (0 : Fin 1) = 0 := by
  have hr0 : exampleCSubNet.reluArgs x 0 = !![(1 : ℝ); 1] *ᵥ x.ofLp + ![(0 : ℝ), 0] :=
    (exampleCSubNet.reluArgs_def x 0).trans
      (congrArg (fun v ↦ exampleCSubNet.weight 0 *ᵥ v + exampleCSubNet.bias 0)
        (exampleCSubNet.layerOut_zero x))
  have h00 : exampleCSubNet.reluArgs x 0 (0 : Fin 2) = x.ofLp 0 :=
    (congrFun hr0 (0 : Fin 2)).trans (by simp [dotProduct])
  have h01 : exampleCSubNet.reluArgs x 0 (1 : Fin 2) = x.ofLp 0 :=
    (congrFun hr0 (1 : Fin 2)).trans (by simp [dotProduct])
  have h10 : exampleCSubNet.reluArgs x 1 (0 : Fin 1) = 0 := by
    have hl0 : exampleCSubNet.layerOut x (1 : Fin 3) (0 : Fin 2) = max (x.ofLp 0) 0 := by
      simpa [h00] using exampleCSubNet.layerOut_succ_eq_max_reluArgs x 0 (0 : Fin 2)
    have hl1 : exampleCSubNet.layerOut x (1 : Fin 3) (1 : Fin 2) = max (x.ofLp 0) 0 := by
      simpa [h01] using exampleCSubNet.layerOut_succ_eq_max_reluArgs x 0 (1 : Fin 2)
    have hlayer : (exampleCSubNet.layerOut x (1 : Fin 3) : Fin 2 → ℝ) =
        ![max (x.ofLp 0) 0, max (x.ofLp 0) 0] := by
      funext j; fin_cases j <;> [exact hl0; exact hl1]
    have hr1 : exampleCSubNet.reluArgs x 1 =
        !![(1 : ℝ), -1] *ᵥ ![max (x.ofLp 0) 0, max (x.ofLp 0) 0] + ![(0 : ℝ)] :=
      (exampleCSubNet.reluArgs_def x 1).trans
        (congrArg (fun v ↦ exampleCSubNet.weight 1 *ᵥ v + exampleCSubNet.bias 1) hlayer)
    exact (congrFun hr1 (0 : Fin 1)).trans (by simp)
  exact ⟨h00, h01, h10⟩

/-- Explicit subjective ReLU arguments of `exampleCSubNet` under `exampleCSubPattern`. -/
theorem exampleCSubNet_subjReluArgs (x : EuclideanSpace ℝ (Fin 1)) :
    exampleCSubNet.subjReluArgs exampleCSubPattern x 0 (0 : Fin 2) = x.ofLp 0 ∧
    exampleCSubNet.subjReluArgs exampleCSubPattern x 0 (1 : Fin 2) = x.ofLp 0 ∧
    exampleCSubNet.subjReluArgs exampleCSubPattern x 1 (0 : Fin 1) = -x.ofLp 0 := by
  have hr0 : exampleCSubNet.subjReluArgs exampleCSubPattern x 0 =
      !![(1 : ℝ); 1] *ᵥ x.ofLp + ![(0 : ℝ), 0] :=
    (exampleCSubNet.subjReluArgs_def exampleCSubPattern x 0).trans
      (congrArg (fun v ↦ exampleCSubNet.weight 0 *ᵥ v + exampleCSubNet.bias 0)
        (exampleCSubNet.subjLayerOut_zero exampleCSubPattern x))
  have h00 : exampleCSubNet.subjReluArgs exampleCSubPattern x 0 (0 : Fin 2) = x.ofLp 0 :=
    (congrFun hr0 (0 : Fin 2)).trans (by simp [dotProduct])
  have h01 : exampleCSubNet.subjReluArgs exampleCSubPattern x 0 (1 : Fin 2) = x.ofLp 0 :=
    (congrFun hr0 (1 : Fin 2)).trans (by simp [dotProduct])
  have h10 : exampleCSubNet.subjReluArgs exampleCSubPattern x 1 (0 : Fin 1) = -x.ofLp 0 := by
    have hsucc := exampleCSubNet.subjLayerOut_succ_eq_actDiag_subjReluArgs exampleCSubPattern x 0
    have hl0 : exampleCSubNet.subjLayerOut exampleCSubPattern x (1 : Fin 3) (0 : Fin 2) = 0 :=
      (congrFun hsucc (0 : Fin 2)).trans <|
        (actDiag_mulVec (exampleCSubPattern 0) _ (0 : Fin 2)).trans <|
          (congrArg (· * _) actVal_false).trans (zero_mul _)
    have hl1 : exampleCSubNet.subjLayerOut exampleCSubPattern x (1 : Fin 3) (1 : Fin 2) =
        x.ofLp 0 :=
      (congrFun hsucc (1 : Fin 2)).trans <|
        (actDiag_mulVec (exampleCSubPattern 0) _ (1 : Fin 2)).trans <|
          (congrArg (· * _) actVal_true).trans <| (one_mul _).trans h01
    have hlayer : (exampleCSubNet.subjLayerOut exampleCSubPattern x (1 : Fin 3) : Fin 2 → ℝ) =
        ![0, x.ofLp 0] := by
      funext j; fin_cases j <;> [exact hl0; exact hl1]
    have hr1 : exampleCSubNet.subjReluArgs exampleCSubPattern x 1 =
        !![(1 : ℝ), -1] *ᵥ ![0, x.ofLp 0] + ![(0 : ℝ)] :=
      (exampleCSubNet.subjReluArgs_def exampleCSubPattern x 1).trans
        (congrArg (fun v ↦ exampleCSubNet.weight 1 *ᵥ v + exampleCSubNet.bias 1) hlayer)
    exact (congrFun hr1 (0 : Fin 1)).trans (by simp)
  exact ⟨h00, h01, h10⟩

/-- `exampleCSubPattern` is compatible with `exampleCSubNet` at `0`. -/
theorem exampleCSubPattern_mem_compatiblePatterns :
    exampleCSubPattern ∈ exampleCSubNet.compatiblePatterns 0 := by
  rw [ReLUNetwork.mem_compatiblePatterns_iff, isCompatible_iff]
  obtain ⟨h00, h01, h10⟩ := exampleCSubNet_reluArgs 0
  have hzero : ∀ (l : Fin 2) (j : Fin (![1, 2, 1] l.succ)), exampleCSubNet.reluArgs 0 l j = 0 := by
    intro l j
    fin_cases l <;> fin_cases j
    · exact h00.trans (by simp)
    · exact h01.trans (by simp)
    · exact h10
  intro l j
  rw [ReLUNetwork.hyperplanePattern_apply, hzero l j, sign_zero]
  simp

/-- Helper constructing a point in `Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) ε` with coordinate
`ε / 2`. -/
private theorem exists_pos_coord_mem_ball_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (![1, 2, 1] 0))) ε,
      y.ofLp (0 : Fin 1) = ε / 2 := by
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![ε / 2]
  have hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) ε := by
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [y, Fin.sum_univ_one, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq (by linarith : 0 ≤ ε / 2)]
    linarith
  exact ⟨y, hy, rfl⟩

/-- In `exampleCSubNet`, the objective critical indices at `0` form a strict subset of the
subjective critical indices for `exampleCSubPattern`. -/
theorem exampleCSubNet_criticalIndices_ssubset_subjCriticalIndices :
    exampleCSubNet.criticalIndices 0 ⊂
      exampleCSubNet.subjCriticalIndices exampleCSubPattern 0 := by
  have hsub : exampleCSubNet.subjCriticalIndices exampleCSubPattern 0 = Finset.univ := by
    ext ⟨l, j⟩
    simp only [Finset.mem_univ, iff_true, ReLUNetwork.mem_subjCriticalIndices_iff_exists_ne]
    intro ε hε
    obtain ⟨y, hy, hy0⟩ := exists_pos_coord_mem_ball_zero hε
    refine ⟨y, hy, ?_⟩
    rw [ReLUNetwork.subjHyperplanePattern_apply, ReLUNetwork.subjHyperplanePattern_apply]
    obtain ⟨r00, r01, r10⟩ := exampleCSubNet_subjReluArgs y
    obtain ⟨z00, z01, z10⟩ := exampleCSubNet_subjReluArgs 0
    have hpos : SignType.sign (ε / 2) ≠ SignType.sign (0 : ℝ) := by
      rw [sign_pos (half_pos hε), sign_zero]; decide
    have hneg : SignType.sign (-(ε / 2)) ≠ SignType.sign (0 : ℝ) := by
      rw [sign_neg (neg_lt_zero.mpr (half_pos hε)), sign_zero]; decide
    fin_cases l <;> fin_cases j
    · exact fun h ↦ hpos ((congrArg SignType.sign (r00.trans hy0)).symm.trans
        (h.trans (congrArg SignType.sign (z00.trans (by simp : _ = (0 : ℝ))))))
    · exact fun h ↦ hpos ((congrArg SignType.sign (r01.trans hy0)).symm.trans
        (h.trans (congrArg SignType.sign (z01.trans (by simp : _ = (0 : ℝ))))))
    · exact fun h ↦ hneg ((congrArg SignType.sign (r10.trans (congrArg Neg.neg hy0))).symm.trans
        (h.trans (congrArg SignType.sign (z10.trans (by simp : _ = (0 : ℝ))))))
  have hnotmem : (⟨(1 : Fin 2), (0 : Fin 1)⟩ : NeuronIdx ![1, 2, 1]) ∉
      exampleCSubNet.criticalIndices 0 := by
    rw [ReLUNetwork.mem_criticalIndices_iff_exists_ne]
    push Not
    refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
    rw [ReLUNetwork.hyperplanePattern_apply, ReLUNetwork.hyperplanePattern_apply]
    exact congrArg SignType.sign ((exampleCSubNet_reluArgs y).2.2.trans
      (exampleCSubNet_reluArgs 0).2.2.symm)
  rw [hsub, Finset.ssubset_iff_subset_ne]
  exact ⟨Finset.subset_univ _, fun hEq ↦ hnotmem (hEq ▸ Finset.mem_univ _)⟩

/-- Two-hidden-layer network of architecture `(1, 2, 1, 1)` with `W₁ = [1; -1]`, `W₂ = [1, -1]`,
`b₁ = 0`, `b₂ = 0`, `W₃ = [1]`, `b₃ = 0`, showing `C̃_s(0) ⊂ C(0)`. -/
def exampleCSupNet : ReLUNetwork ![1, 2, 1] where
  weight
    | ⟨0, _⟩ => !![1; -1]
    | ⟨1, _⟩ => !![1, -1]
  bias
    | ⟨0, _⟩ => ![0, 0]
    | ⟨1, _⟩ => ![0]
  outWeight := ![1]
  outBias := 0

/-- Compatible activation pattern `((false, false), true)` for `exampleCSupNet` at `0`. -/
def exampleCSupPattern : ActivationPattern ![1, 2, 1]
  | ⟨0, _⟩ => ![false, false]
  | ⟨1, _⟩ => ![true]

/-- Explicit objective ReLU arguments of `exampleCSupNet`. -/
theorem exampleCSupNet_reluArgs (x : EuclideanSpace ℝ (Fin 1)) :
    exampleCSupNet.reluArgs x 0 (0 : Fin 2) = x.ofLp 0 ∧
    exampleCSupNet.reluArgs x 0 (1 : Fin 2) = -x.ofLp 0 ∧
    exampleCSupNet.reluArgs x 1 (0 : Fin 1) = x.ofLp 0 := by
  have hr0 : exampleCSupNet.reluArgs x 0 = !![(1 : ℝ); -1] *ᵥ x.ofLp + ![(0 : ℝ), 0] :=
    (exampleCSupNet.reluArgs_def x 0).trans
      (congrArg (fun v ↦ exampleCSupNet.weight 0 *ᵥ v + exampleCSupNet.bias 0)
        (exampleCSupNet.layerOut_zero x))
  have h00 : exampleCSupNet.reluArgs x 0 (0 : Fin 2) = x.ofLp 0 :=
    (congrFun hr0 (0 : Fin 2)).trans (by simp [dotProduct])
  have h01 : exampleCSupNet.reluArgs x 0 (1 : Fin 2) = -x.ofLp 0 :=
    (congrFun hr0 (1 : Fin 2)).trans (by simp [dotProduct])
  have h10 : exampleCSupNet.reluArgs x 1 (0 : Fin 1) = x.ofLp 0 := by
    have hl0 : exampleCSupNet.layerOut x (1 : Fin 3) (0 : Fin 2) = max (x.ofLp 0) 0 := by
      simpa [h00] using exampleCSupNet.layerOut_succ_eq_max_reluArgs x 0 (0 : Fin 2)
    have hl1 : exampleCSupNet.layerOut x (1 : Fin 3) (1 : Fin 2) = max (-x.ofLp 0) 0 := by
      simpa [h01] using exampleCSupNet.layerOut_succ_eq_max_reluArgs x 0 (1 : Fin 2)
    have hlayer : (exampleCSupNet.layerOut x (1 : Fin 3) : Fin 2 → ℝ) =
        ![max (x.ofLp 0) 0, max (-x.ofLp 0) 0] := by
      funext j; fin_cases j <;> [exact hl0; exact hl1]
    have hr1 : exampleCSupNet.reluArgs x 1 =
        !![(1 : ℝ), -1] *ᵥ ![max (x.ofLp 0) 0, max (-x.ofLp 0) 0] + ![(0 : ℝ)] :=
      (exampleCSupNet.reluArgs_def x 1).trans
        (congrArg (fun v ↦ exampleCSupNet.weight 1 *ᵥ v + exampleCSupNet.bias 1) hlayer)
    refine (congrFun hr1 (0 : Fin 1)).trans ?_
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, neg_mul,
      add_zero]
    rcases le_total 0 (x.ofLp 0) with hx | hx
    · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
  exact ⟨h00, h01, h10⟩

/-- Explicit subjective ReLU arguments of `exampleCSupNet` under `exampleCSupPattern`. -/
theorem exampleCSupNet_subjReluArgs (x : EuclideanSpace ℝ (Fin 1)) :
    exampleCSupNet.subjReluArgs exampleCSupPattern x 0 (0 : Fin 2) = x.ofLp 0 ∧
    exampleCSupNet.subjReluArgs exampleCSupPattern x 0 (1 : Fin 2) = -x.ofLp 0 ∧
    exampleCSupNet.subjReluArgs exampleCSupPattern x 1 (0 : Fin 1) = 0 := by
  have hr0 : exampleCSupNet.subjReluArgs exampleCSupPattern x 0 =
      !![(1 : ℝ); -1] *ᵥ x.ofLp + ![(0 : ℝ), 0] :=
    (exampleCSupNet.subjReluArgs_def exampleCSupPattern x 0).trans
      (congrArg (fun v ↦ exampleCSupNet.weight 0 *ᵥ v + exampleCSupNet.bias 0)
        (exampleCSupNet.subjLayerOut_zero exampleCSupPattern x))
  have h00 : exampleCSupNet.subjReluArgs exampleCSupPattern x 0 (0 : Fin 2) = x.ofLp 0 :=
    (congrFun hr0 (0 : Fin 2)).trans (by simp [dotProduct])
  have h01 : exampleCSupNet.subjReluArgs exampleCSupPattern x 0 (1 : Fin 2) = -x.ofLp 0 :=
    (congrFun hr0 (1 : Fin 2)).trans (by simp [dotProduct])
  have h10 : exampleCSupNet.subjReluArgs exampleCSupPattern x 1 (0 : Fin 1) = 0 := by
    have hsucc := exampleCSupNet.subjLayerOut_succ_eq_actDiag_subjReluArgs exampleCSupPattern x 0
    have hl0 : exampleCSupNet.subjLayerOut exampleCSupPattern x (1 : Fin 3) (0 : Fin 2) = 0 :=
      (congrFun hsucc (0 : Fin 2)).trans <|
        (actDiag_mulVec (exampleCSupPattern 0) _ (0 : Fin 2)).trans <|
          (congrArg (· * _) actVal_false).trans (zero_mul _)
    have hl1 : exampleCSupNet.subjLayerOut exampleCSupPattern x (1 : Fin 3) (1 : Fin 2) = 0 :=
      (congrFun hsucc (1 : Fin 2)).trans <|
        (actDiag_mulVec (exampleCSupPattern 0) _ (1 : Fin 2)).trans <|
          (congrArg (· * _) actVal_false).trans (zero_mul _)
    have hlayer : (exampleCSupNet.subjLayerOut exampleCSupPattern x (1 : Fin 3) : Fin 2 → ℝ) =
        ![0, 0] := by
      funext j; fin_cases j <;> [exact hl0; exact hl1]
    have hr1 : exampleCSupNet.subjReluArgs exampleCSupPattern x 1 =
        !![(1 : ℝ), -1] *ᵥ ![0, 0] + ![(0 : ℝ)] :=
      (exampleCSupNet.subjReluArgs_def exampleCSupPattern x 1).trans
        (congrArg (fun v ↦ exampleCSupNet.weight 1 *ᵥ v + exampleCSupNet.bias 1) hlayer)
    exact (congrFun hr1 (0 : Fin 1)).trans (by simp)
  exact ⟨h00, h01, h10⟩

/-- `exampleCSupPattern` is compatible with `exampleCSupNet` at `0`. -/
theorem exampleCSupPattern_mem_compatiblePatterns :
    exampleCSupPattern ∈ exampleCSupNet.compatiblePatterns 0 := by
  rw [ReLUNetwork.mem_compatiblePatterns_iff, isCompatible_iff]
  obtain ⟨h00, h01, h10⟩ := exampleCSupNet_reluArgs 0
  have hzero : ∀ (l : Fin 2) (j : Fin (![1, 2, 1] l.succ)), exampleCSupNet.reluArgs 0 l j = 0 := by
    intro l j
    fin_cases l <;> fin_cases j
    · exact h00.trans (by simp)
    · exact h01.trans (by simp)
    · exact h10.trans (by simp)
  intro l j
  rw [ReLUNetwork.hyperplanePattern_apply, hzero l j, sign_zero]
  simp

/-- In `exampleCSupNet`, the subjective critical indices for `exampleCSupPattern` at `0` form a
strict subset of the objective critical indices. -/
theorem exampleCSupNet_subjCriticalIndices_ssubset_criticalIndices :
    exampleCSupNet.subjCriticalIndices exampleCSupPattern 0 ⊂
      exampleCSupNet.criticalIndices 0 := by
  have hobj : exampleCSupNet.criticalIndices 0 = Finset.univ := by
    ext ⟨l, j⟩
    simp only [Finset.mem_univ, iff_true, ReLUNetwork.mem_criticalIndices_iff_exists_ne]
    intro ε hε
    obtain ⟨y, hy, hy0⟩ := exists_pos_coord_mem_ball_zero hε
    refine ⟨y, hy, ?_⟩
    rw [ReLUNetwork.hyperplanePattern_apply, ReLUNetwork.hyperplanePattern_apply]
    obtain ⟨r00, r01, r10⟩ := exampleCSupNet_reluArgs y
    obtain ⟨z00, z01, z10⟩ := exampleCSupNet_reluArgs 0
    have hpos : SignType.sign (ε / 2) ≠ SignType.sign (0 : ℝ) := by
      rw [sign_pos (half_pos hε), sign_zero]; decide
    have hneg : SignType.sign (-(ε / 2)) ≠ SignType.sign (0 : ℝ) := by
      rw [sign_neg (neg_lt_zero.mpr (half_pos hε)), sign_zero]; decide
    fin_cases l <;> fin_cases j
    · exact fun h ↦ hpos ((congrArg SignType.sign (r00.trans hy0)).symm.trans
        (h.trans (congrArg SignType.sign (z00.trans (by simp : _ = (0 : ℝ))))))
    · exact fun h ↦ hneg ((congrArg SignType.sign (r01.trans (congrArg Neg.neg hy0))).symm.trans
        (h.trans (congrArg SignType.sign (z01.trans (by simp : _ = (0 : ℝ))))))
    · exact fun h ↦ hpos ((congrArg SignType.sign (r10.trans hy0)).symm.trans
        (h.trans (congrArg SignType.sign (z10.trans (by simp : _ = (0 : ℝ))))))
  have hnotmem : (⟨(1 : Fin 2), (0 : Fin 1)⟩ : NeuronIdx ![1, 2, 1]) ∉
      exampleCSupNet.subjCriticalIndices exampleCSupPattern 0 := by
    rw [ReLUNetwork.mem_subjCriticalIndices_iff_exists_ne]
    push Not
    refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
    rw [ReLUNetwork.subjHyperplanePattern_apply, ReLUNetwork.subjHyperplanePattern_apply]
    exact congrArg SignType.sign ((exampleCSupNet_subjReluArgs y).2.2.trans
      (exampleCSupNet_subjReluArgs 0).2.2.symm)
  rw [hobj, Finset.ssubset_iff_subset_ne]
  exact ⟨Finset.subset_univ _, fun hEq ↦ hnotmem (hEq ▸ Finset.mem_univ _)⟩

/-! ### Critical Kernel and Critical Degrees of Freedom -/

namespace ReLUNetwork

variable {L : ℕ} {n : Fin (L + 1) → ℕ}

/-- Set-level characterization of the subjective critical kernel via orthogonality to all
subjective critical normal vectors. -/
private theorem mem_subjCriticalKernelSet_iff_inner (f : ReLUNetwork n) (s : ActivationPattern n)
    (x v : EuclideanSpace ℝ (Fin (n 0))) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo (-ε) ε,
        f.subjHyperplanePattern s (x + t • v) = f.subjHyperplanePattern s x) ↔
      ∀ c ∈ f.subjCriticalIndices s x, inner ℝ v (f.normalVec s c.1 c.2) = 0 := by
  constructor
  · rintro ⟨ε, hε, hconst⟩ c hc
    have ht_mem : ε / 2 ∈ Set.Ioo (-ε) ε := ⟨by linarith, by linarith⟩
    have hH : f.subjHyperplanePattern s (x + (ε / 2) • v) c.1 c.2 = 0 := by
      rw [congrFun (congrFun (hconst (ε / 2) ht_mem) c.1) c.2,
        f.subjHyperplanePattern_eq_zero_of_mem_subjCriticalIndices hc]
    rw [f.subjHyperplanePattern_apply] at hH
    have hA : f.subjReluArgs s (x + (ε / 2) • v) c.1 c.2 = 0 := sign_eq_zero_iff.mp hH
    rw [f.subjReluArgs_add_smul, f.subjReluArgs_eq_zero_of_mem_subjCriticalIndices hc, zero_add]
      at hA
    exact (mul_eq_zero.mp hA).resolve_left (by linarith)
  · intro horth
    obtain ⟨δ, hδ, hconst⟩ := f.exists_ball_subjNoncritical_const s x
    refine ⟨δ / (‖v‖ + 1), div_pos hδ (by positivity), fun t ht ↦ ?_⟩
    have htabs : |t| < δ / (‖v‖ + 1) := abs_lt.mpr ht
    have hball : x + t • v ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have h1 : |t| * ‖v‖ ≤ (δ / (‖v‖ + 1)) * ‖v‖ :=
        mul_le_mul_of_nonneg_right htabs.le (norm_nonneg v)
      have h2 : (δ / (‖v‖ + 1)) * ‖v‖ < (δ / (‖v‖ + 1)) * (‖v‖ + 1) :=
        mul_lt_mul_of_pos_left (lt_add_one ‖v‖) (div_pos hδ (by positivity))
      have h3 : (δ / (‖v‖ + 1)) * (‖v‖ + 1) = δ := div_mul_cancel₀ δ (by positivity)
      linarith
    funext l j
    by_cases hc : (⟨l, j⟩ : NeuronIdx n) ∈ f.subjCriticalIndices s x
    · rw [subjHyperplanePattern_apply, subjHyperplanePattern_apply, f.subjReluArgs_add_smul,
        horth ⟨l, j⟩ hc, mul_zero, add_zero]
    · exact hconst ⟨l, j⟩ hc (x + t • v) hball

/-- The subjective critical kernel `Ker̃_s^C(x)` as a linear subspace of `ℝ^{n₀}`, with carrier
`{v | ∃ ε > 0, ∀ t ∈ (-ε, ε), H̃_s(x + t • v) = H̃_s(x)}`. -/
noncomputable def subjCriticalKernel (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) : Submodule ℝ (EuclideanSpace ℝ (Fin (n 0))) where
  carrier := {v | ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo (-ε) ε,
    f.subjHyperplanePattern s (x + t • v) = f.subjHyperplanePattern s x}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, f.mem_subjCriticalKernelSet_iff_inner]
    exact fun _ _ ↦ inner_zero_left _
  add_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq, f.mem_subjCriticalKernelSet_iff_inner] at hu hv ⊢
    intro c hc
    rw [inner_add_left, hu c hc, hv c hc, add_zero]
  smul_mem' a {v} hv := by
    rw [Set.mem_ofPred_eq, f.mem_subjCriticalKernelSet_iff_inner] at hv ⊢
    intro c hc
    rw [inner_smul_left, hv c hc, mul_zero]

/-- Membership characterization for `ReLUNetwork.subjCriticalKernel`. -/
@[simp, grind =]
theorem mem_subjCriticalKernel_iff (f : ReLUNetwork n) (s : ActivationPattern n)
    (x v : EuclideanSpace ℝ (Fin (n 0))) :
    v ∈ f.subjCriticalKernel s x ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo (-ε) ε,
        f.subjHyperplanePattern s (x + t • v) = f.subjHyperplanePattern s x :=
  Iff.rfl

/-- Orthogonality characterization of the subjective critical kernel: `v ∈ Ker̃_s^C(x)` iff
`⟨v, ṽ_{s,c}⟩ = 0` for all `c ∈ C̃_s(x)`. -/
theorem mem_subjCriticalKernel_iff_forall_inner_eq_zero (f : ReLUNetwork n)
    (s : ActivationPattern n) (x v : EuclideanSpace ℝ (Fin (n 0))) :
    v ∈ f.subjCriticalKernel s x ↔
      ∀ c ∈ f.subjCriticalIndices s x, inner ℝ v (f.normalVec s c.1 c.2) = 0 :=
  f.mem_subjCriticalKernelSet_iff_inner s x v

/-- Linear-system characterization of the subjective critical kernel: `v ∈ Ker̃_s^C(x)` iff
`Ã_s(x + v)_c = 0` for all `c ∈ C̃_s(x)`. -/
theorem mem_subjCriticalKernel_iff_forall_subjReluArgs_eq_zero (f : ReLUNetwork n)
    (s : ActivationPattern n) (x v : EuclideanSpace ℝ (Fin (n 0))) :
    v ∈ f.subjCriticalKernel s x ↔
      ∀ c ∈ f.subjCriticalIndices s x, f.subjReluArgs s (x + v) c.1 c.2 = 0 := by
  rw [f.mem_subjCriticalKernel_iff_forall_inner_eq_zero]
  exact forall₂_congr fun c hc ↦ by rw [f.subjReluArgs_add_eq_inner_of_mem_subjCriticalIndices hc]

/-- The subjective critical kernel is the orthogonal complement of the span of the subjective
critical normal vectors. -/
theorem subjCriticalKernel_eq_orthogonal_span (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) :
    f.subjCriticalKernel s x =
      (Submodule.span ℝ
        (Set.image (fun c : NeuronIdx n ↦ f.normalVec s c.1 c.2)
          (f.subjCriticalIndices s x : Set (NeuronIdx n))))ᗮ := by
  ext v
  rw [f.mem_subjCriticalKernel_iff_forall_inner_eq_zero, Submodule.mem_orthogonal]
  constructor
  · intro hv w hw
    refine Submodule.span_induction ?_ (inner_zero_left v) ?_ ?_ hw
    · rintro _ ⟨c, hc, rfl⟩
      rw [real_inner_comm]
      exact hv c hc
    · intro u₁ u₂ _ _ h1 h2
      rw [inner_add_left, h1, h2, add_zero]
    · intro a u _ hu
      rw [inner_smul_left, hu, mul_zero]
  · intro hv c hc
    rw [real_inner_comm]
    exact hv _ (Submodule.subset_span ⟨c, hc, rfl⟩)

/-- Set-level stability of the critical kernel carrier for any compatible activation pattern. -/
private theorem criticalKernelSet_eq_subj (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} {s : ActivationPattern n}
    (hs : s ∈ f.compatiblePatterns x) :
    {v | ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo (-ε) ε,
        f.hyperplanePattern (x + t • v) = f.hyperplanePattern x} =
      (f.subjCriticalKernel s x : Set (EuclideanSpace ℝ (Fin (n 0)))) := by
  ext v
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_subjCriticalKernel_iff]
  have hset := f.hyperplanePattern_eq_set_eq_subj hs
  refine exists_congr fun ε ↦ and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  simpa only [Set.mem_ofPred_eq] using Set.ext_iff.mp hset (x + t • v)

/-- The objective critical kernel `Ker^C(x)` as a linear subspace of `ℝ^{n₀}`, with carrier
`{v | ∃ ε > 0, ∀ t ∈ (-ε, ε), H(x + t • v) = H(x)}`. -/
noncomputable def criticalKernel (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (n 0))) where
  carrier := {v | ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo (-ε) ε,
    f.hyperplanePattern (x + t • v) = f.hyperplanePattern x}
  zero_mem' := by
    rw [f.criticalKernelSet_eq_subj (f.activationPattern_mem_compatiblePatterns x)]
    exact (f.subjCriticalKernel (f.activationPattern x) x).zero_mem
  add_mem' {u v} hu hv := by
    rw [f.criticalKernelSet_eq_subj (f.activationPattern_mem_compatiblePatterns x)] at hu hv ⊢
    exact (f.subjCriticalKernel (f.activationPattern x) x).add_mem hu hv
  smul_mem' a {v} hv := by
    rw [f.criticalKernelSet_eq_subj (f.activationPattern_mem_compatiblePatterns x)] at hv ⊢
    exact (f.subjCriticalKernel (f.activationPattern x) x).smul_mem a hv

/-- Membership characterization for `ReLUNetwork.criticalKernel`. -/
@[simp, grind =]
theorem mem_criticalKernel_iff (f : ReLUNetwork n) (x v : EuclideanSpace ℝ (Fin (n 0))) :
    v ∈ f.criticalKernel x ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo (-ε) ε,
        f.hyperplanePattern (x + t • v) = f.hyperplanePattern x :=
  Iff.rfl

/-- Stability of the critical kernel: for every compatible activation pattern `s ∈ S^C(x)`,
`Ker^C(x) = Ker̃_s^C(x)`. -/
theorem criticalKernel_eq_subjCriticalKernel (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} {s : ActivationPattern n}
    (hs : s ∈ f.compatiblePatterns x) :
    f.criticalKernel x = f.subjCriticalKernel s x :=
  SetLike.coe_injective (f.criticalKernelSet_eq_subj hs)

/-- Locally around `0`, the displacements preserving the objective hyperplane pattern at `x`
coincide with the critical kernel `Ker^C(x)`. -/
theorem exists_ball_hyperplanePattern_eq_inter_criticalKernel (f : ReLUNetwork n)
    (x : EuclideanSpace ℝ (Fin (n 0))) :
    ∃ ε > 0,
      Metric.ball (0 : EuclideanSpace ℝ (Fin (n 0))) ε ∩
        {v | f.hyperplanePattern (x + v) = f.hyperplanePattern x} =
      Metric.ball 0 ε ∩ (f.criticalKernel x : Set (EuclideanSpace ℝ (Fin (n 0)))) := by
  let s := f.activationPattern x
  have hs : s ∈ f.compatiblePatterns x := f.activationPattern_mem_compatiblePatterns x
  obtain ⟨ε, hε, hconst⟩ := f.exists_ball_subjNoncritical_const s x
  refine ⟨ε, hε, ?_⟩
  ext v
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, SetLike.mem_coe]
  refine and_congr_right fun hvball ↦ ?_
  have hxv_ball : x + v ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    simpa only [Metric.mem_ball, dist_zero_right] using hvball
  have hset := Set.ext_iff.mp (f.hyperplanePattern_eq_set_eq_subj hs) (x + v)
  simp only [Set.mem_ofPred_eq] at hset
  rw [hset, f.criticalKernel_eq_subjCriticalKernel hs,
    f.mem_subjCriticalKernel_iff_forall_subjReluArgs_eq_zero]
  constructor
  · intro hH c hc
    have hHc : f.subjHyperplanePattern s (x + v) c.1 c.2 = 0 := by
      rw [congrFun (congrFun hH c.1) c.2,
        f.subjHyperplanePattern_eq_zero_of_mem_subjCriticalIndices hc]
    rw [f.subjHyperplanePattern_apply] at hHc
    exact sign_eq_zero_iff.mp hHc
  · intro hA
    funext l j
    by_cases hc : (⟨l, j⟩ : NeuronIdx n) ∈ f.subjCriticalIndices s x
    · rw [subjHyperplanePattern_apply, hA ⟨l, j⟩ hc, sign_zero,
        f.subjHyperplanePattern_eq_zero_of_mem_subjCriticalIndices hc]
    · exact hconst ⟨l, j⟩ hc (x + v) hxv_ball

/-- The critical degrees of freedom `df^C(x) = dim(Ker^C(x))`. -/
noncomputable def criticalDf (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) : ℕ :=
  Module.finrank ℝ (f.criticalKernel x)

/-- Definitional unfolding lemma for `ReLUNetwork.criticalDf`. -/
theorem criticalDf_def (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    f.criticalDf x = Module.finrank ℝ (f.criticalKernel x) := by rfl

/-- Exact rank-nullity relation between `criticalDf x` and the span of the subjective critical
normal vectors for any compatible pattern `s ∈ S^C(x)`. -/
theorem criticalDf_add_finrank_span (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} {s : ActivationPattern n}
    (hs : s ∈ f.compatiblePatterns x) :
    f.criticalDf x +
      Module.finrank ℝ
        (Submodule.span ℝ
          (Set.image (fun c : NeuronIdx n ↦ f.normalVec s c.1 c.2)
            (f.subjCriticalIndices s x : Set (NeuronIdx n)))) = n 0 := by
  rw [criticalDf, f.criticalKernel_eq_subjCriticalKernel hs,
    f.subjCriticalKernel_eq_orthogonal_span]
  have h := (Submodule.span ℝ
    (Set.image (fun c : NeuronIdx n ↦ f.normalVec s c.1 c.2)
      (f.subjCriticalIndices s x : Set (NeuronIdx n)))).finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at h
  omega

/-- Lower bound on the critical degrees of freedom in `ℕ`:
`n₀ ≤ df^C(x) + |C̃_s(x)|` for every compatible `s ∈ S^C(x)`. -/
theorem le_criticalDf_add_card_subjCriticalIndices (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} {s : ActivationPattern n}
    (hs : s ∈ f.compatiblePatterns x) :
    n 0 ≤ f.criticalDf x + (f.subjCriticalIndices s x).card := by
  classical
  have hrank := f.criticalDf_add_finrank_span hs
  let imgFin : Finset (EuclideanSpace ℝ (Fin (n 0))) :=
    (f.subjCriticalIndices s x).image (fun c : NeuronIdx n ↦ f.normalVec s c.1 c.2)
  have himg : Set.image (fun c : NeuronIdx n ↦ f.normalVec s c.1 c.2)
      (f.subjCriticalIndices s x : Set (NeuronIdx n)) = (imgFin : Set _) := by
    simp [imgFin]
  have hle : Module.finrank ℝ (Submodule.span ℝ (imgFin : Set (EuclideanSpace ℝ (Fin (n 0))))) ≤
      (f.subjCriticalIndices s x).card := by
    have h1 := finrank_span_le_card (R := ℝ) (imgFin : Set (EuclideanSpace ℝ (Fin (n 0))))
    rw [Finset.toFinset_coe] at h1
    exact h1.trans Finset.card_image_le
  rw [himg] at hrank
  omega

/-- Lower bound on the critical degrees of freedom in `ℤ`:
`(n₀ : ℤ) - |C̃_s(x)| ≤ df^C(x)` for every compatible `s ∈ S^C(x)`. -/
theorem sub_card_subjCriticalIndices_le_criticalDf (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} {s : ActivationPattern n}
    (hs : s ∈ f.compatiblePatterns x) :
    (n 0 : ℤ) - (f.subjCriticalIndices s x).card ≤ f.criticalDf x := by
  have h := f.le_criticalDf_add_card_subjCriticalIndices hs
  omega

/-! ### Regularity, Single-Flip Collinearity, and Stability of Critical Indices -/

/-- A point `x ∈ ℝ^{n₀}` is a vertex of `f` if its critical degrees of freedom vanish:
`df^C(x) = 0`. -/
def IsVertex (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) : Prop :=
  f.criticalDf x = 0

/-- Definitional unfolding lemma for `ReLUNetwork.IsVertex`. -/
theorem isVertex_def (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    f.IsVertex x ↔ f.criticalDf x = 0 := by rfl

/-- A point `x` is a vertex if and only if its critical kernel is trivial. -/
theorem isVertex_iff_criticalKernel_eq_bot (f : ReLUNetwork n)
    (x : EuclideanSpace ℝ (Fin (n 0))) :
    f.IsVertex x ↔ f.criticalKernel x = ⊥ := by
  rw [isVertex_def, criticalDf_def, Submodule.finrank_eq_zero]

/-- A point `x ∈ ℝ^{n₀}` is a regular point of `f` if for every compatible activation pattern
`s ∈ S^C(x)`, the subjective critical normal vectors `(ṽ_{s,c})_{c ∈ C̃_s(x)}` are linearly
independent. -/
def IsRegularPoint (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) : Prop :=
  ∀ s ∈ f.compatiblePatterns x,
    LinearIndependent ℝ (fun c : f.subjCriticalIndices s x ↦ f.normalVec s c.1.1 c.1.2)

/-- Definitional unfolding lemma for `ReLUNetwork.IsRegularPoint`. -/
theorem isRegularPoint_def (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    f.IsRegularPoint x ↔
      ∀ s ∈ f.compatiblePatterns x,
        LinearIndependent ℝ (fun c : f.subjCriticalIndices s x ↦ f.normalVec s c.1.1 c.1.2) := by
  rfl

/-- A point `x ∈ ℝ^{n₀}` is a regular vertex if it is both a vertex and a regular point. -/
def IsRegularVertex (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) : Prop :=
  f.IsVertex x ∧ f.IsRegularPoint x

/-- Definitional unfolding lemma for `ReLUNetwork.IsRegularVertex`. -/
theorem isRegularVertex_def (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    f.IsRegularVertex x ↔ f.IsVertex x ∧ f.IsRegularPoint x := by rfl

/-- A ReLU network `f` is regular if every input `x ∈ ℝ^{n₀}` is a regular point. -/
def IsRegular (f : ReLUNetwork n) : Prop :=
  ∀ x, f.IsRegularPoint x

/-- Definitional unfolding lemma for `ReLUNetwork.IsRegular`. -/
theorem isRegular_def (f : ReLUNetwork n) :
    f.IsRegular ↔ ∀ x, f.IsRegularPoint x := by rfl

/-- Rank-one row difference of cumulative subjective layer matrices under a single-neuron
activation flip at `(lStar, jStar)`. -/
private theorem subjLayerMatrix_sub_of_flip (f : ReLUNetwork n) {s s' : ActivationPattern n}
    {lStar : Fin L} {jStar : Fin (n lStar.succ)}
    (hagree : ∀ c : NeuronIdx n, c ≠ ⟨lStar, jStar⟩ → s c.1 c.2 = s' c.1 c.2)
    (k : Fin (L + 1)) :
    ∃ c : Fin (n k) → ℝ, ∀ (i : Fin (n k)) (r : Fin (n 0)),
      (f.subjLayerMatrix s' k - f.subjLayerMatrix s k) i r =
        c i * (f.normalVec s lStar jStar).ofLp r := by
  induction k using Fin.induction with
  | zero => exact ⟨0, fun i r ↦ by simp⟩
  | succ m ih =>
    by_cases hm : m = lStar
    · subst hm
      have hprev : f.subjLayerMatrix s' m.castSucc = f.subjLayerMatrix s m.castSucc := by
        refine f.subjLayerMatrix_congr_lt fun p hp ↦ ?_
        have hne : p ≠ m := ne_of_lt (Fin.castSucc_lt_castSucc_iff.mp hp)
        funext j
        exact (hagree ⟨p, j⟩ fun hEq ↦ hne (congrArg Sigma.fst hEq)).symm
      refine ⟨fun i ↦ if i = jStar then actVal (s' m jStar) - actVal (s m jStar) else 0,
        fun i r ↦ ?_⟩
      rw [Matrix.sub_apply, subjLayerMatrix_succ, subjLayerMatrix_succ, hprev,
        Matrix.mul_assoc, Matrix.mul_assoc, actDiag_mul_apply, actDiag_mul_apply]
      by_cases hi : i = jStar
      · subst hi
        simp only [ite_true, normalVec_apply]
        ring
      · have hs_eq : s m i = s' m i := hagree ⟨m, i⟩ fun hEq ↦ hi (eq_of_heq (Sigma.mk.inj hEq).2)
        simp [hi, hs_eq]
    · obtain ⟨c, hc⟩ := ih
      have hsm : s' m = s m := by
        funext j
        exact (hagree ⟨m, j⟩ fun hEq ↦ hm (congrArg Sigma.fst hEq)).symm
      let A := actDiag (s m) * f.weight m
      refine ⟨A *ᵥ c, fun i r ↦ ?_⟩
      have hdiff : f.subjLayerMatrix s' m.succ - f.subjLayerMatrix s m.succ =
          A * (f.subjLayerMatrix s' m.castSucc - f.subjLayerMatrix s m.castSucc) := by
        rw [subjLayerMatrix_succ, subjLayerMatrix_succ, hsm, Matrix.mul_sub]
      rw [hdiff, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [hc p r, mul_assoc]

/-- Exact single-flip difference formula for normal vectors: if `s` and `s'` agree at every neuron
other than `(lStar, jStar)`, then for every neuron `(lTilde, jTilde)` the difference
`ṽ_{s', lTilde, jTilde} - ṽ_{s, lTilde, jTilde}` is a scalar multiple of `ṽ_{s, lStar, jStar}`
(with scalar `0` whenever `lTilde ≤ lStar`). -/
theorem normalVec_sub_of_flip (f : ReLUNetwork n) {s s' : ActivationPattern n}
    {lStar : Fin L} {jStar : Fin (n lStar.succ)}
    (hagree : ∀ c : NeuronIdx n, c ≠ ⟨lStar, jStar⟩ → s c.1 c.2 = s' c.1 c.2)
    (lTilde : Fin L) (jTilde : Fin (n lTilde.succ)) :
    ∃ α : ℝ,
      f.normalVec s' lTilde jTilde - f.normalVec s lTilde jTilde =
        α • f.normalVec s lStar jStar ∧
      (lTilde ≤ lStar → α = 0) := by
  by_cases hle : lTilde ≤ lStar
  · refine ⟨0, ?_, fun _ ↦ rfl⟩
    have heq : f.normalVec s' lTilde jTilde = f.normalVec s lTilde jTilde := by
      refine f.normalVec_congr_lt jTilde fun m hm ↦ ?_
      have hne : m ≠ lStar := ne_of_lt (lt_of_lt_of_le hm hle)
      funext j
      exact (hagree ⟨m, j⟩ fun hEq ↦ hne (congrArg Sigma.fst hEq)).symm
    rw [heq, sub_self, zero_smul]
  · obtain ⟨c, hc⟩ := f.subjLayerMatrix_sub_of_flip hagree lTilde.castSucc
    refine ⟨(f.weight lTilde *ᵥ c) jTilde, ?_, fun h ↦ absurd h hle⟩
    ext r
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [normalVec_apply, normalVec_apply]
    have hsub : (f.weight lTilde * f.subjLayerMatrix s' lTilde.castSucc) jTilde r -
        (f.weight lTilde * f.subjLayerMatrix s lTilde.castSucc) jTilde r =
        (f.weight lTilde *
          (f.subjLayerMatrix s' lTilde.castSucc - f.subjLayerMatrix s lTilde.castSucc))
          jTilde r := by
      rw [Matrix.mul_sub, Matrix.sub_apply]
    rw [hsub, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hc p r, mul_assoc]

/-- Collinearity under a single-neuron activation flip: if `s` and `s'` differ only at
`(lStar, jStar)` and `ṽ_{s, lTilde, jTilde} = 0`, then `ṽ_{s', lTilde, jTilde}` is a scalar
multiple of `ṽ_{s, lStar, jStar}`. -/
theorem normalVec_eq_smul_of_single_diff (f : ReLUNetwork n) {s s' : ActivationPattern n}
    {lStar : Fin L} {jStar : Fin (n lStar.succ)}
    (hagree : ∀ c : NeuronIdx n, c ≠ ⟨lStar, jStar⟩ → s c.1 c.2 = s' c.1 c.2)
    {lTilde : Fin L} {jTilde : Fin (n lTilde.succ)}
    (hv0 : f.normalVec s lTilde jTilde = 0) :
    ∃ α : ℝ, f.normalVec s' lTilde jTilde = α • f.normalVec s lStar jStar := by
  obtain ⟨α, hdiff, _⟩ := f.normalVec_sub_of_flip hagree lTilde jTilde
  rw [hv0, sub_zero] at hdiff
  exact ⟨α, hdiff⟩

/-- Single-flip invariance of subjective critical indices at a regular point. -/
private theorem subjCriticalIndices_subset_of_single_flip (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hreg : f.IsRegularPoint x)
    {s s' : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    (hs' : s' ∈ f.compatiblePatterns x) {cStar : NeuronIdx n}
    (hagree : ∀ c : NeuronIdx n, c ≠ cStar → s c.1 c.2 = s' c.1 c.2) :
    f.subjCriticalIndices s' x ⊆ f.subjCriticalIndices s x := by
  have hArgs : f.subjReluArgs s x = f.subjReluArgs s' x :=
    (f.reluArgs_eq_subjReluArgs_of_mem hs).symm.trans (f.reluArgs_eq_subjReluArgs_of_mem hs')
  by_cases hsame : s cStar.1 cStar.2 = s' cStar.1 cStar.2
  · have hEq : s = s' := by
      funext l j
      by_cases h : (⟨l, j⟩ : NeuronIdx n) = cStar
      · cases h; exact hsame
      · exact hagree ⟨l, j⟩ h
    subst hEq
    exact Finset.Subset.rfl
  · by_cases hv0 : f.normalVec s cStar.1 cStar.2 = 0
    · intro c hc'
      rw [f.mem_subjCriticalIndices_iff_eq_zero_and_ne_zero] at hc' ⊢
      obtain ⟨α, hdiff, _⟩ := f.normalVec_sub_of_flip hagree c.1 c.2
      rw [hv0, smul_zero, sub_eq_zero] at hdiff
      exact ⟨(congrFun (congrFun hArgs c.1) c.2).trans hc'.1, hdiff ▸ hc'.2⟩
    · have hStarArg : f.subjReluArgs s' x cStar.1 cStar.2 = 0 := by
        have h1 := (f.mem_compatiblePatterns_iff_cases x s).mp hs cStar.1 cStar.2
        have h2 := (f.mem_compatiblePatterns_iff_cases x s').mp hs' cStar.1 cStar.2
        have hEqA : f.subjReluArgs s x cStar.1 cStar.2 = f.subjReluArgs s' x cStar.1 cStar.2 :=
          congrFun (congrFun hArgs cStar.1) cStar.2
        cases hs1 : s cStar.1 cStar.2 <;> cases hs2 : s' cStar.1 cStar.2
        · exact absurd (hs1.trans hs2.symm) hsame
        · linarith [h1.2 hs1, h2.1 hs2]
        · linarith [h1.1 hs1, h2.2 hs2]
        · exact absurd (hs1.trans hs2.symm) hsame
      have hStarVecEq : f.normalVec s' cStar.1 cStar.2 = f.normalVec s cStar.1 cStar.2 := by
        obtain ⟨α, hdiff, hle⟩ := f.normalVec_sub_of_flip hagree cStar.1 cStar.2
        rw [hle le_rfl, zero_smul, sub_eq_zero] at hdiff
        exact hdiff
      have hcStar_s : cStar ∈ f.subjCriticalIndices s x :=
        (f.mem_subjCriticalIndices_iff_eq_zero_and_ne_zero s x cStar).mpr
          ⟨(congrFun (congrFun hArgs cStar.1) cStar.2).trans hStarArg, hv0⟩
      have hcStar_s' : cStar ∈ f.subjCriticalIndices s' x :=
        (f.mem_subjCriticalIndices_iff_eq_zero_and_ne_zero s' x cStar).mpr
          ⟨hStarArg, hStarVecEq.symm ▸ hv0⟩
      intro c hc'
      by_contra hc
      have hne : c ≠ cStar := fun hEq ↦ hc (hEq ▸ hcStar_s)
      have hc'_char := (f.mem_subjCriticalIndices_iff_eq_zero_and_ne_zero s' x c).mp hc'
      have hAc : f.subjReluArgs s x c.1 c.2 = 0 :=
        (congrFun (congrFun hArgs c.1) c.2).trans hc'_char.1
      have hvc0 : f.normalVec s c.1 c.2 = 0 := by
        by_contra hvc_ne
        exact hc ((f.mem_subjCriticalIndices_iff_eq_zero_and_ne_zero s x c).mpr ⟨hAc, hvc_ne⟩)
      obtain ⟨α, hcol⟩ := f.normalVec_eq_smul_of_single_diff hagree hvc0
      rw [← hStarVecEq] at hcol
      have hli := linearIndependent_iff'.mp (hreg s' hs')
      let i₁ : f.subjCriticalIndices s' x := ⟨c, hc'⟩
      let i₂ : f.subjCriticalIndices s' x := ⟨cStar, hcStar_s'⟩
      have hi_ne : i₁ ≠ i₂ := fun hEq ↦ hne (congrArg Subtype.val hEq)
      classical
      let g : f.subjCriticalIndices s' x → ℝ := fun i ↦ if i = i₁ then 1 else -α
      have hsum : ∑ i ∈ ({i₁, i₂} : Finset _), g i • f.normalVec s' i.1.1 i.1.2 = 0 := by
        rw [Finset.sum_pair hi_ne]
        simp only [g, ite_true, hi_ne.symm, ite_false, one_smul, neg_smul, i₁, i₂, hcol,
          add_neg_cancel]
      have h1 : g i₁ = 0 := hli {i₁, i₂} g hsum i₁ (Finset.mem_insert_self i₁ {i₂})
      simp [g] at h1

/-- At a regular point `x`, all compatible activation patterns yield the exact same set of
subjective critical indices. -/
theorem IsRegularPoint.subjCriticalIndices_eq_of_mem {f : ReLUNetwork n}
    {x : EuclideanSpace ℝ (Fin (n 0))} (hreg : f.IsRegularPoint x)
    {s s' : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    (hs' : s' ∈ f.compatiblePatterns x) :
    f.subjCriticalIndices s x = f.subjCriticalIndices s' x := by
  classical
  let diffSet : ActivationPattern n → ActivationPattern n → Finset (NeuronIdx n) :=
    fun t t' ↦ Finset.univ.filter fun c ↦ t c.1 c.2 ≠ t' c.1 c.2
  suffices h : ∀ k : ℕ, ∀ t t' : ActivationPattern n,
      t ∈ f.compatiblePatterns x → t' ∈ f.compatiblePatterns x →
      (diffSet t t').card = k → f.subjCriticalIndices t x = f.subjCriticalIndices t' x from
    h (diffSet s s').card s s' hs hs' rfl
  intro k
  induction k with
  | zero =>
    intro t t' _ _ hcard
    have hempty : diffSet t t' = ∅ := Finset.card_eq_zero.mp hcard
    have hEq : t = t' := by
      funext l j
      by_contra hne
      have hmem : (⟨l, j⟩ : NeuronIdx n) ∈ diffSet t t' := by simp [diffSet, hne]
      rw [hempty] at hmem
      exact Finset.notMem_empty _ hmem
    rw [hEq]
  | succ k ih =>
    intro t t' ht ht' hcard
    obtain ⟨cStar, hcStar⟩ := Finset.card_pos.mp (by omega : 0 < (diffSet t t').card)
    let t₁ : ActivationPattern n :=
      fun l j ↦ if (⟨l, j⟩ : NeuronIdx n) = cStar then t' l j else t l j
    have ht₁ : t₁ ∈ f.compatiblePatterns x := by
      rw [mem_compatiblePatterns_iff, isCompatible_iff] at ht ht' ⊢
      intro l j
      dsimp only [t₁]
      split_ifs
      · exact ht' l j
      · exact ht l j
    have hagree : ∀ c : NeuronIdx n, c ≠ cStar → t c.1 c.2 = t₁ c.1 c.2 :=
      fun c hc ↦ by simp [t₁, hc]
    have hstep : f.subjCriticalIndices t x = f.subjCriticalIndices t₁ x :=
      Finset.Subset.antisymm
        (f.subjCriticalIndices_subset_of_single_flip hreg ht₁ ht fun c hc ↦ (hagree c hc).symm)
        (f.subjCriticalIndices_subset_of_single_flip hreg ht ht₁ hagree)
    have hdiff_eq : diffSet t₁ t' = (diffSet t t').erase cStar := by
      ext c
      simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, t₁]
      by_cases hc : c = cStar <;> simp [hc]
    have hcard₁ : (diffSet t₁ t').card = k := by
      rw [hdiff_eq, Finset.card_erase_of_mem hcStar, hcard]
      omega
    exact hstep.trans (ih t₁ t' ht₁ ht' hcard₁)

/-- Stability of critical indices at regular points: if `x` is a regular point of `f`, then
`C(x) = C̃_s(x)` for every compatible activation pattern `s ∈ S^C(x)`. -/
theorem IsRegularPoint.criticalIndices_eq_subj {f : ReLUNetwork n}
    {x : EuclideanSpace ℝ (Fin (n 0))} (hreg : f.IsRegularPoint x)
    {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x) :
    f.criticalIndices x = f.subjCriticalIndices s x := by
  ext c
  constructor
  · intro hc
    by_contra hnot
    obtain ⟨ε₀, hε₀, hcompat⟩ := f.exists_ball_compatiblePatterns_subset x
    obtain ⟨ε₁, hε₁, hconst⟩ := exists_uniform_ball_const
      (E := EuclideanSpace ℝ (Fin (n 0))) (x := x)
      (g := fun y (s' : ActivationPattern n) ↦ f.subjHyperplanePattern s' y c.1 c.2)
      (P := fun s' ↦ s' ∈ f.compatiblePatterns x)
      fun s' hs' ↦ f.exists_ball_subjHyperplanePattern_eq_of_not_mem
        ((hreg.subjCriticalIndices_eq_of_mem hs hs').symm ▸ hnot)
    obtain ⟨y, hy, hyne⟩ :=
      (f.mem_criticalIndices_iff_exists_ne x c).mp hc (min ε₀ ε₁) (lt_min hε₀ hε₁)
    have hy₀ : y ∈ Metric.ball x ε₀ := Metric.ball_subset_ball (min_le_left _ _) hy
    have hy₁ : y ∈ Metric.ball x ε₁ := Metric.ball_subset_ball (min_le_right _ _) hy
    let s' := f.activationPattern y
    have hs'y : s' ∈ f.compatiblePatterns y := f.activationPattern_mem_compatiblePatterns y
    have hs'x : s' ∈ f.compatiblePatterns x := hcompat y hy₀ hs'y
    have hHy := f.hyperplanePattern_eq_subjHyperplanePattern_of_mem hs'y
    have hHx := f.hyperplanePattern_eq_subjHyperplanePattern_of_mem hs'x
    apply hyne
    calc
      f.hyperplanePattern y c.1 c.2 = f.subjHyperplanePattern s' y c.1 c.2 :=
        congrFun (congrFun hHy c.1) c.2
      _ = f.subjHyperplanePattern s' x c.1 c.2 := hconst s' hs'x y hy₁
      _ = f.hyperplanePattern x c.1 c.2 := (congrFun (congrFun hHx c.1) c.2).symm
  · intro hc
    have hu_li := f.linearIndependent_orientedNormalVec s (hreg s hs)
    obtain ⟨d, hd⟩ := exists_inner_eq_of_linearIndependent hu_li (fun _ ↦ (1 : ℝ))
    obtain ⟨δ, hδ, hconst⟩ := f.exists_ball_subjNoncritical_const s x
    rw [f.mem_criticalIndices_iff_exists_ne]
    intro ε hε
    let r : ℝ := min ε δ
    have hr : 0 < r := lt_min hε hδ
    let t : ℝ := r / (2 * (‖d‖ + 1))
    have ht_pos : 0 < t := div_pos hr (by positivity)
    let y : EuclideanSpace ℝ (Fin (n 0)) := x + t • d
    have hy_r : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      have h1 : t * ‖d‖ < t * (‖d‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one ‖d‖) ht_pos
      have h2 : t * (‖d‖ + 1) = r / 2 := by
        dsimp only [t]
        field_simp [show (‖d‖ + 1 : ℝ) ≠ 0 by positivity]
      linarith
    have hyε : y ∈ Metric.ball x ε := Metric.ball_subset_ball (min_le_left _ _) hy_r
    have hyδ : y ∈ Metric.ball x δ := Metric.ball_subset_ball (min_le_right _ _) hy_r
    have hsy : s ∈ f.compatiblePatterns y := by
      rw [f.mem_compatiblePatterns_iff_subjReluArgs]
      intro l j
      by_cases hlj : (⟨l, j⟩ : NeuronIdx n) ∈ f.subjCriticalIndices s x
      · have hinner : inner ℝ d (f.orientedNormalVec s l j) = 1 := hd ⟨⟨l, j⟩, hlj⟩
        rw [f.inner_orientedNormalVec_eq] at hinner
        rw [f.subjReluArgs_add_smul, f.subjReluArgs_eq_zero_of_mem_subjCriticalIndices hlj,
          zero_add]
        have hprod : inner ℝ d (f.normalVec s l j) * (actVal (s l j) - 1 / 2) = 1 / 2 := by
          linarith
        have : t * inner ℝ d (f.normalVec s l j) * (actVal (s l j) - 1 / 2) = t * (1 / 2) := by
          rw [mul_assoc, hprod]
        linarith
      · have hH : f.subjHyperplanePattern s y l j = f.subjHyperplanePattern s x l j :=
          hconst ⟨l, j⟩ hlj y hyδ
        have hcomp : IsCompatible (f.subjHyperplanePattern s x) s :=
          (f.mem_subjCompatiblePatterns_iff x s).mp
            (f.compatiblePatterns_eq_subjCompatiblePatterns x ▸ hs)
        rw [← sign_mul_actVal_sub_half_nonneg_iff, ← subjHyperplanePattern_apply, hH]
        exact (isCompatible_iff _ _).mp hcomp l j
    refine ⟨y, hyε, ?_⟩
    have hHy := f.hyperplanePattern_eq_subjHyperplanePattern_of_mem hsy
    have hHx := f.hyperplanePattern_eq_subjHyperplanePattern_of_mem hs
    rw [congrFun (congrFun hHy c.1) c.2, congrFun (congrFun hHx c.1) c.2,
      f.subjHyperplanePattern_eq_zero_of_mem_subjCriticalIndices hc]
    have hinner : inner ℝ d (f.orientedNormalVec s c.1 c.2) = 1 := hd ⟨c, hc⟩
    rw [f.inner_orientedNormalVec_eq] at hinner
    have hv_ne : inner ℝ d (f.normalVec s c.1 c.2) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hinner
      norm_num at hinner
    have hAy_ne : f.subjReluArgs s y c.1 c.2 ≠ 0 := by
      rw [f.subjReluArgs_add_smul, f.subjReluArgs_eq_zero_of_mem_subjCriticalIndices hc, zero_add]
      exact mul_ne_zero ht_pos.ne' hv_ne
    rw [subjHyperplanePattern_apply]
    exact fun hzero ↦ hAy_ne (sign_eq_zero_iff.mp hzero)

/-- At a regular point `x`, the normal vectors indexed by the objective critical indices `C(x)`
are linearly independent for every compatible pattern `s ∈ S^C(x)`. -/
theorem IsRegularPoint.normalVec_linearIndependent {f : ReLUNetwork n}
    {x : EuclideanSpace ℝ (Fin (n 0))} (hreg : f.IsRegularPoint x)
    {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x) :
    LinearIndependent ℝ (fun c : f.criticalIndices x ↦ f.normalVec s c.1.1 c.1.2) := by
  rw [hreg.criticalIndices_eq_subj hs]
  exact hreg s hs

/-- At a regular point `x`, the oriented normal vectors indexed by `C(x)` are linearly independent
for every compatible pattern `s ∈ S^C(x)`. -/
theorem IsRegularPoint.orientedNormalVec_linearIndependent {f : ReLUNetwork n}
    {x : EuclideanSpace ℝ (Fin (n 0))} (hreg : f.IsRegularPoint x)
    {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x) :
    LinearIndependent ℝ (fun c : f.criticalIndices x ↦ f.orientedNormalVec s c.1.1 c.1.2) :=
  f.linearIndependent_orientedNormalVec s (hreg.normalVec_linearIndependent hs)

/-- At a regular point `x`, the number of critical indices plus the critical degrees of freedom
equals the input dimension: `|C(x)| + df^C(x) = n₀`. -/
theorem IsRegularPoint.card_criticalIndices_eq {f : ReLUNetwork n}
    {x : EuclideanSpace ℝ (Fin (n 0))} (hreg : f.IsRegularPoint x) :
    (f.criticalIndices x).card + f.criticalDf x = n 0 := by
  let s := f.activationPattern x
  have hs : s ∈ f.compatiblePatterns x := f.activationPattern_mem_compatiblePatterns x
  have hrank := f.criticalDf_add_finrank_span hs
  have hspan_eq : Set.image (fun c : NeuronIdx n ↦ f.normalVec s c.1 c.2)
      (f.subjCriticalIndices s x : Set (NeuronIdx n)) =
      Set.range (fun c : f.subjCriticalIndices s x ↦ f.normalVec s c.1.1 c.1.2) := by
    ext v; simp
  have hfinrank : Module.finrank ℝ
      (Submodule.span ℝ
        (Set.image (fun c : NeuronIdx n ↦ f.normalVec s c.1 c.2)
          (f.subjCriticalIndices s x : Set (NeuronIdx n)))) =
      (f.subjCriticalIndices s x).card := by
    rw [hspan_eq, finrank_span_eq_card (hreg s hs), Fintype.card_coe]
  rw [hreg.criticalIndices_eq_subj hs]
  omega

/-- At a regular point `x`, the number of critical indices is at most the input dimension `n₀`. -/
theorem IsRegularPoint.card_criticalIndices_le {f : ReLUNetwork n}
    {x : EuclideanSpace ℝ (Fin (n 0))} (hreg : f.IsRegularPoint x) :
    (f.criticalIndices x).card ≤ n 0 := by
  have := hreg.card_criticalIndices_eq
  omega

/-- Every regular vertex has exactly `n₀` critical indices. -/
theorem IsRegularVertex.card_criticalIndices {f : ReLUNetwork n}
    {x : EuclideanSpace ℝ (Fin (n 0))} (hx : f.IsRegularVertex x) :
    (f.criticalIndices x).card = n 0 := by
  have hsum := hx.2.card_criticalIndices_eq
  have hdf : f.criticalDf x = 0 := hx.1
  omega

/-- At a regular vertex `x`, the oriented normal vectors indexed by `C(x)` are linearly independent
for every compatible pattern `s ∈ S^C(x)`. -/
theorem IsRegularVertex.orientedNormalVec_linearIndependent {f : ReLUNetwork n}
    {x : EuclideanSpace ℝ (Fin (n 0))} (hx : f.IsRegularVertex x)
    {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x) :
    LinearIndependent ℝ (fun c : f.criticalIndices x ↦ f.orientedNormalVec s c.1.1 c.1.2) :=
  hx.2.orientedNormalVec_linearIndependent hs

/-- Every ReLU network has only finitely many regular vertices. -/
theorem finite_regularVertices (f : ReLUNetwork n) :
    {x | f.IsRegularVertex x}.Finite := by
  let φ : EuclideanSpace ℝ (Fin (n 0)) → ActivationPattern n × Finset (NeuronIdx n) :=
    fun x ↦ (f.activationPattern x, f.criticalIndices x)
  refine Set.Finite.of_finite_image (f := φ) (Set.toFinite _) ?_
  intro x hx y hy hφ
  rw [Set.mem_ofPred_eq] at hx hy
  have hs_eq : f.activationPattern x = f.activationPattern y := congrArg Prod.fst hφ
  have hC_eq : f.criticalIndices x = f.criticalIndices y := congrArg Prod.snd hφ
  let s := f.activationPattern x
  have hsx : s ∈ f.compatiblePatterns x := f.activationPattern_mem_compatiblePatterns x
  have hsy : s ∈ f.compatiblePatterns y := by
    change f.activationPattern x ∈ f.compatiblePatterns y
    rw [hs_eq]
    exact f.activationPattern_mem_compatiblePatterns y
  have hCs : f.subjCriticalIndices s x = f.subjCriticalIndices s y := by
    rw [← hx.2.criticalIndices_eq_subj hsx, hC_eq, hy.2.criticalIndices_eq_subj hsy]
  have hsub_mem : x - y ∈ f.criticalKernel x := by
    rw [f.criticalKernel_eq_subjCriticalKernel hsx,
      f.mem_subjCriticalKernel_iff_forall_inner_eq_zero]
    intro c hc
    have hAx : f.subjReluArgs s x c.1 c.2 = 0 :=
      f.subjReluArgs_eq_zero_of_mem_subjCriticalIndices hc
    have hAy : f.subjReluArgs s y c.1 c.2 = 0 :=
      f.subjReluArgs_eq_zero_of_mem_subjCriticalIndices (hCs ▸ hc)
    rw [f.subjReluArgs_eq_inner_add] at hAx hAy
    rw [inner_sub_left]
    linarith
  have hbot : f.criticalKernel x = ⊥ := (f.isVertex_iff_criticalKernel_eq_bot x).mp hx.1
  rw [hbot, Submodule.mem_bot] at hsub_mem
  exact sub_eq_zero.mp hsub_mem

/-- Any input vector annihilated by the first hidden weight matrix `W₁` is annihilated by every
subjective layer matrix at positive depth. -/
private theorem subjLayerMatrix_mulVec_eq_zero_of_firstWeight (f : ReLUNetwork n)
    (hL : 0 < L) (s : ActivationPattern n) {w : Fin (n 0) → ℝ}
    (hw : f.weight ⟨0, hL⟩ *ᵥ w = 0) (k : Fin (L + 1)) (hk : 0 < k.val) :
    f.subjLayerMatrix s k *ᵥ w = 0 := by
  induction k using Fin.induction with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ m ih =>
    rw [subjLayerMatrix_succ, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    by_cases hm : m.val = 0
    · have hm0 : m = ⟨0, hL⟩ := Fin.ext hm
      subst hm0
      have h1 : f.subjLayerMatrix s (⟨0, hL⟩ : Fin L).castSucc *ᵥ w = w :=
        (congrFun (congrArg Matrix.mulVec (f.subjLayerMatrix_zero s)) w).trans (Matrix.one_mulVec w)
      rw [h1, hw, Matrix.mulVec_zero]
    · have hm_pos : 0 < m.castSucc.val := Nat.pos_of_ne_zero hm
      rw [ih hm_pos, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- For a network with at least one hidden layer, the kernel of the first hidden weight matrix
`W₁` is contained in the critical kernel at every point `x`. -/
theorem ker_firstWeight_subset_criticalKernel (f : ReLUNetwork n) (hL : 0 < L)
    (x v : EuclideanSpace ℝ (Fin (n 0)))
    (hv : v.ofLp ∈ LinearMap.ker (f.weight ⟨0, hL⟩).mulVecLin) :
    v ∈ f.criticalKernel x := by
  have hw : f.weight ⟨0, hL⟩ *ᵥ v.ofLp = 0 :=
    (LinearMap.mem_ker (f := (f.weight ⟨0, hL⟩).mulVecLin)).mp hv
  let s := f.activationPattern x
  rw [f.criticalKernel_eq_subjCriticalKernel (f.activationPattern_mem_compatiblePatterns x),
    f.mem_subjCriticalKernel_iff_forall_inner_eq_zero]
  rintro ⟨l, j⟩ _
  have hinner : inner ℝ v (f.normalVec s l j) =
      ((f.weight l * f.subjLayerMatrix s l.castSucc) *ᵥ v.ofLp) j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, normalVec_apply, Matrix.mulVec]
  rw [hinner, ← Matrix.mulVec_mulVec]
  by_cases hl : l.val = 0
  · have hl0 : l = ⟨0, hL⟩ := Fin.ext hl
    subst hl0
    have h1 : f.subjLayerMatrix s (⟨0, hL⟩ : Fin L).castSucc *ᵥ v.ofLp = v.ofLp :=
      (congrFun (congrArg Matrix.mulVec (f.subjLayerMatrix_zero s)) v.ofLp).trans
        (Matrix.one_mulVec v.ofLp)
    rw [h1, hw]
    rfl
  · have hl_pos : 0 < l.castSucc.val := Nat.pos_of_ne_zero hl
    rw [f.subjLayerMatrix_mulVec_eq_zero_of_firstWeight hL s hw l.castSucc hl_pos,
      Matrix.mulVec_zero]
    rfl

/-- If a network with at least one hidden layer has a vertex, then its first hidden weight matrix
`W₁` is injective (`ker W₁ = ⊥`). -/
theorem exists_isVertex_implies_firstWeight_injective (f : ReLUNetwork n) (hL : 0 < L)
    {x₀ : EuclideanSpace ℝ (Fin (n 0))} (hx₀ : f.IsVertex x₀) :
    LinearMap.ker (f.weight ⟨0, hL⟩).mulVecLin = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  let v : EuclideanSpace ℝ (Fin (n 0)) := WithLp.toLp 2 w
  have hv : v ∈ f.criticalKernel x₀ := f.ker_firstWeight_subset_criticalKernel hL x₀ v hw
  rw [(f.isVertex_iff_criticalKernel_eq_bot x₀).mp hx₀, Submodule.mem_bot] at hv
  exact congrArg WithLp.ofLp hv

/-- A zero-hidden-layer network has a vertex only when the input dimension is `0`. -/
theorem inputDim_eq_zero_of_isVertex_of_depth_zero (f : ReLUNetwork n) (hL : L = 0)
    {x₀ : EuclideanSpace ℝ (Fin (n 0))} (hx₀ : f.IsVertex x₀) :
    n 0 = 0 := by
  subst hL
  have htop : f.criticalKernel x₀ = ⊤ := by
    rw [f.criticalKernel_eq_subjCriticalKernel (f.activationPattern_mem_compatiblePatterns x₀),
      Submodule.eq_top_iff']
    intro v
    rw [f.mem_subjCriticalKernel_iff_forall_inner_eq_zero]
    intro c
    exact Fin.elim0 c.1
  have hbot : f.criticalKernel x₀ = ⊥ := (f.isVertex_iff_criticalKernel_eq_bot x₀).mp hx₀
  have hfin : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin (n 0)))) = 0 := by
    rw [← htop, hbot, finrank_bot]
  rw [finrank_top, finrank_euclideanSpace_fin] at hfin
  exact hfin

end ReLUNetwork

end Papers.arxiv_2011_14895
