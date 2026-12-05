module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Cosentino, Randall Balestriero,
   Yanis Bahroun, Anirvan Sengupta, Richard Baraniuk, Behnaam Aazhang, "Interpretable Image
   Clustering via Diffeomorphism-Aware K-Means", arXiv:2012.09743 (v1),
   https://arxiv.org/abs/2012.09743. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_09743.ThinPlateSpline
public import PaperLib.Topology.UniformSpace.UniformCharacter
public import PaperLib.Topology.UniformSpace.Premetric
public import TauCeti.Geometry.Diffeomorphism.Action
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Deformation-Invariant Similarity Measure, Quasipseudosemimetric Properties, and Invariance

Formalizes the deformation-invariant (DI) similarity measure, its quasipseudosemimetric
classification, Jacobian volume-preserving symmetrization, and $\mathrm{Diff}(\mathbb{R}^2)$ /
$\mathrm{Aff}(\mathbb{R}^2)$ invariance from `arXiv:2012.09743v1` (`cvpr.tex` Sec. 3.1 Eq. (3),
`appendix.tex` App. 1.1 and App. 1.3), proved under standard Lean axioms.

## Main declarations

- `deformationOrbit`, `deformationDist`, `deformationSqDist`, `deformationDist_eq_infDist`,
  `deformationSqDist_eq_sq_deformationDist`, `exists_isMinOn_deformationSqDist`: deformation
  orbits, unsquared/squared similarities, `Metric.infDist` bridge, and compact attainment.
- `isPremetric_deformationDist`, `isPremetric_deformationSqDist`,
  `deformationDist_eq_zero_iff_mem_closure`, `deformationDist_eq_zero_iff_mem_orbit_of_isClosed`,
  `exists_ne_deformationDist_eq_zero`, `exists_deformationDist_zero_notMem_orbit`,
  `exists_nonGroup_orbit_not_symm`, `exists_deformationDist_self_pos`: premetric/zero-distance
  characterizations and non-group/closure counterexamples.
- `IsActionInvariantSimilarity`, `orbitDist`, `orbitSqDist`, `isActionInvariant_orbitDist`,
  `isActionInvariant_orbitSqDist`, `isMinOn_orbitDist_shift`,
  `orbitDist_triangle_of_mem_orbit_all`, `orbitDist_triangle_of_mem_orbit_first_third`,
  `orbitDist_triangle_of_mem_orbit_left`, `isPseudometric_orbitDist_of_isometry`,
  `exists_orbitDist_asymmetric`, `exists_orbitDist_triangle_failure`,
  `exists_deformationSqDist_triangle_failure`: group-action invariance, minimizer shift,
  intra-orbit triangle cases, isometric pseudometric theorem, and scaling counterexamples.
- `PlanarDiffeo`, `PlanarAffine`, `planarDiffeoAction`, `planarAffineAction`,
  `samplePlanarImage`, `planarDiffeoSampleDist`, `planarAffineSampleDist`,
  `isActionInvariant_planarDiffeoSampleDist`, `isActionInvariant_planarAffineSampleDist`,
  `isActionInvariant_planarDiffeoOrbitDist`, `isActionInvariant_planarAffineOrbitDist`:
  canonical $\mathrm{Diff}(\mathbb{R}^2)$ and $\mathrm{Aff}(\mathbb{R}^2)$ invariance on `PlanarPt`.
- `jacobianNormalizedPullback`, `jacobianNormalizedL2`, `jacobianNormalizedL2Action`,
  `isometry_jacobianNormalizedL2`, `isPseudometric_jacobianNormalizedOrbitDist`:
  Jacobian-normalized $\mathrm{Diff}(\mathbb{R}^2)$ action on $L^2(\mathbb{R}^2)$ restoring
  symmetry and the triangle inequality.

## Source correspondence

- `cvpr.tex`: Sec. 3.1 Eq. (3) (`deformationSqDist`,
  `deformationSqDist_eq_sq_deformationDist`).
- `appendix.tex`: Sec. 7.1 Definition 1 (`deformationOrbit`),
  Sec. 7.1 Proposition 2 (`isPremetric_deformationDist`,
  `deformationDist_eq_zero_iff_mem_closure`, `exists_orbitDist_asymmetric`,
  `isometry_jacobianNormalizedL2`, `isPseudometric_jacobianNormalizedOrbitDist`,
  `orbitDist_triangle_of_mem_orbit_all`, `orbitDist_triangle_of_mem_orbit_first_third`,
  `orbitDist_triangle_of_mem_orbit_left`, `exists_orbitDist_triangle_failure`),
  Sec. 7.3 Definition 2, Eq. (8) (`IsActionInvariantSimilarity`), Proposition 3 (`orbitDist`,
  `isActionInvariant_orbitDist`, `isMinOn_orbitDist_shift`,
  `isActionInvariant_planarDiffeoSampleDist`, `isActionInvariant_planarAffineSampleDist`).

## Formalization Notes

- `arXiv:2012.09743v1` (`appendix.tex`, Sec. 7.1 item 2): prints $x = \mathrm{TPS}_{\ell}(x,\nu)$
  for $\mu = \mathrm{TPS}_{\ell}(x,\nu)$ and omits orbit closure on $\mathbb{R}^{2\ell}$;
  $d(x,x)=0$ needs $x \in \overline{\mathcal{O}(x)}$ and non-group orbits need not be symmetric.
- `arXiv:2012.09743v1` (`appendix.tex`, Sec. 7.3 Definition 2): prints $\mu \in \mathbb{R}^2$
  instead of $\mu \in \mathbb{R}^n$; formalized here over general carriers `X` and `M`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Manifold ContDiff ENNReal

namespace Papers.arxiv_2012_09743

/-! ### Deformation Orbits and Similarity Measures -/

section DeformationOrbit
variable {E P : Type*}

/-- The deformation orbit $\mathcal{O}(x) = \{\Phi(x, \nu) \mid \nu \in P\}$ of $x \in E$. -/
def deformationOrbit (Φ : E → P → E) (x : E) : Set E := Set.range (Φ x)
lemma deformationOrbit_def (Φ : E → P → E) (x : E) : deformationOrbit Φ x = Set.range (Φ x) := rfl
@[simp] lemma mem_deformationOrbit_iff {Φ : E → P → E} {x y : E} :
    y ∈ deformationOrbit Φ x ↔ ∃ ν : P, Φ x ν = y := Iff.rfl

variable [NormedAddCommGroup E]

/-- The unsquared deformation similarity $d(x, \mu) = \inf_{\nu \in P} \|\Phi(x, \nu) - \mu\|$. -/
noncomputable def deformationDist (Φ : E → P → E) (x μ : E) : ℝ :=
  sInf (Set.range fun ν : P ↦ ‖Φ x ν - μ‖)
lemma deformationDist_def (Φ : E → P → E) (x μ : E) :
    deformationDist Φ x μ = sInf (Set.range fun ν : P ↦ ‖Φ x ν - μ‖) := rfl

/-- The squared deformation similarity $\inf_{\nu \in P} \|\Phi(x, \nu) - \mu\|^2$. -/
noncomputable def deformationSqDist (Φ : E → P → E) (x μ : E) : ℝ :=
  sInf (Set.range fun ν : P ↦ ‖Φ x ν - μ‖ ^ 2)
lemma deformationSqDist_def (Φ : E → P → E) (x μ : E) :
    deformationSqDist Φ x μ = sInf (Set.range fun ν : P ↦ ‖Φ x ν - μ‖ ^ 2) := rfl

private lemma bddBelow_range_norm_sub (Φ : E → P → E) (x μ : E) :
    BddBelow (Set.range fun ν : P ↦ ‖Φ x ν - μ‖) := ⟨0, by rintro _ ⟨ν, rfl⟩; exact norm_nonneg _⟩
private lemma bddBelow_range_sq_norm_sub (Φ : E → P → E) (x μ : E) :
    BddBelow (Set.range fun ν : P ↦ ‖Φ x ν - μ‖ ^ 2) :=
  ⟨0, by rintro _ ⟨ν, rfl⟩; exact sq_nonneg _⟩

/-- The unsquared deformation similarity equals `Metric.infDist μ (deformationOrbit Φ x)`. -/
theorem deformationDist_eq_infDist (Φ : E → P → E) (x μ : E) :
    deformationDist Φ x μ = Metric.infDist μ (deformationOrbit Φ x) := by
  by_cases hP : Nonempty P
  · have hglb := Metric.isGLB_infDist (x := μ) (s := deformationOrbit Φ x) (Set.range_nonempty _)
    have himg : (dist μ ·) '' deformationOrbit Φ x = Set.range fun ν : P ↦ ‖Φ x ν - μ‖ := by
      ext r; simp only [Set.mem_image, mem_deformationOrbit_iff, Set.mem_range]
      exact ⟨fun ⟨_, ⟨ν, rfl⟩, h⟩ ↦ ⟨ν, by rwa [dist_comm, dist_eq_norm] at h⟩,
        fun ⟨ν, h⟩ ↦ ⟨Φ x ν, ⟨ν, rfl⟩, by rwa [dist_comm, dist_eq_norm]⟩⟩
    rw [himg] at hglb; exact hglb.csInf_eq (Set.range_nonempty _)
  · have : IsEmpty P := not_nonempty_iff.mp hP
    rw [deformationDist_def, deformationOrbit_def, Set.range_eq_empty, Set.range_eq_empty,
      Real.sInf_empty, Metric.infDist_empty]

/-- Nonnegativity of `deformationDist`. -/
theorem deformationDist_nonneg (Φ : E → P → E) (x μ : E) : 0 ≤ deformationDist Φ x μ :=
  deformationDist_eq_infDist Φ x μ ▸ Metric.infDist_nonneg
/-- Nonnegativity of `deformationSqDist`. -/
theorem deformationSqDist_nonneg (Φ : E → P → E) (x μ : E) : 0 ≤ deformationSqDist Φ x μ := by
  by_cases hP : Nonempty P
  · exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨ν, rfl⟩; exact sq_nonneg _)
  · have : IsEmpty P := not_nonempty_iff.mp hP
    rw [deformationSqDist_def, Set.range_eq_empty, Real.sInf_empty]
/-- Upper bound `deformationDist Φ x μ ≤ ‖Φ x ν - μ‖` for any parameter `ν`. -/
theorem deformationDist_le (Φ : E → P → E) (x μ : E) (ν : P) :
    deformationDist Φ x μ ≤ ‖Φ x ν - μ‖ := csInf_le (bddBelow_range_norm_sub Φ x μ) ⟨ν, rfl⟩
/-- Upper bound `deformationSqDist Φ x μ ≤ ‖Φ x ν - μ‖ ^ 2` for any parameter `ν`. -/
theorem deformationSqDist_le (Φ : E → P → E) (x μ : E) (ν : P) :
    deformationSqDist Φ x μ ≤ ‖Φ x ν - μ‖ ^ 2 :=
  csInf_le (bddBelow_range_sq_norm_sub Φ x μ) ⟨ν, rfl⟩
/-- Lower-bound characterization of `deformationDist` when `P` is nonempty. -/
theorem le_deformationDist_iff [Nonempty P] {Φ : E → P → E} {x μ : E} {r : ℝ} :
    r ≤ deformationDist Φ x μ ↔ ∀ ν : P, r ≤ ‖Φ x ν - μ‖ := by
  rw [deformationDist_def, le_csInf_iff (bddBelow_range_norm_sub Φ x μ) (Set.range_nonempty _)]
  simp
/-- Lower-bound characterization of `deformationSqDist` when `P` is nonempty. -/
theorem le_deformationSqDist_iff [Nonempty P] {Φ : E → P → E} {x μ : E} {r : ℝ} :
    r ≤ deformationSqDist Φ x μ ↔ ∀ ν : P, r ≤ ‖Φ x ν - μ‖ ^ 2 := by
  rw [deformationSqDist_def,
    le_csInf_iff (bddBelow_range_sq_norm_sub Φ x μ) (Set.range_nonempty _)]
  simp

/-- Squared similarity equals the square of unsquared similarity:
$\inf_{\nu} \|\Phi(x, \nu) - \mu\|^2 = (\inf_{\nu} \|\Phi(x, \nu) - \mu\|)^2$. -/
theorem deformationSqDist_eq_sq_deformationDist [Nonempty P] (Φ : E → P → E) (x μ : E) :
    deformationSqDist Φ x μ = (deformationDist Φ x μ) ^ 2 := by
  apply le_antisymm
  · by_contra hlt; push Not at hlt
    have hsqrt_lt : deformationDist Φ x μ < Real.sqrt (deformationSqDist Φ x μ) := by
      rw [← Real.sqrt_sq (deformationDist_nonneg Φ x μ)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    have hle : Real.sqrt (deformationSqDist Φ x μ) ≤ deformationDist Φ x μ :=
      le_deformationDist_iff.mpr fun ν ↦
        Real.sqrt_le_iff.mpr ⟨norm_nonneg _, deformationSqDist_le Φ x μ ν⟩
    linarith
  · exact le_deformationSqDist_iff.mpr fun ν ↦
      pow_le_pow_left₀ (deformationDist_nonneg Φ x μ) (deformationDist_le Φ x μ ν) 2

/-- Compact attainment of $\min_{\nu \in K} \|\Phi(x, \nu) - \mu\|^2$ for continuous $\Phi(x)$. -/
theorem exists_isMinOn_deformationSqDist [TopologicalSpace P] {Φ : E → P → E} {x μ : E}
    {K : Set P} (hK : IsCompact K) (hne : K.Nonempty) (hcont : Continuous (Φ x)) :
    ∃ νStar ∈ K, IsMinOn (fun ν : P ↦ ‖Φ x ν - μ‖ ^ 2) K νStar :=
  hK.exists_isMinOn hne (((hcont.sub continuous_const).norm).pow 2).continuousOn
/-- Zero-distance characterization for nonempty `P`: $d(x, \mu) = 0 \iff \mu \in
\overline{\mathcal{O}(x)}$. -/
theorem deformationDist_eq_zero_iff_mem_closure [Nonempty P] (Φ : E → P → E) (x μ : E) :
    deformationDist Φ x μ = 0 ↔ μ ∈ closure (deformationOrbit Φ x) := by
  rw [deformationDist_eq_infDist]
  exact (Metric.mem_closure_iff_infDist_zero (Set.range_nonempty (Φ x))).symm
/-- Zero-distance characterization for `deformationSqDist` when `P` is nonempty. -/
theorem deformationSqDist_eq_zero_iff_mem_closure [Nonempty P] (Φ : E → P → E) (x μ : E) :
    deformationSqDist Φ x μ = 0 ↔ μ ∈ closure (deformationOrbit Φ x) := by
  rw [deformationSqDist_eq_sq_deformationDist, sq_eq_zero_iff,
    deformationDist_eq_zero_iff_mem_closure]
/-- When $\mathcal{O}(x)$ is closed, $d(x, \mu) = 0 \iff \mu \in \mathcal{O}(x)$. -/
theorem deformationDist_eq_zero_iff_mem_orbit_of_isClosed [Nonempty P] {Φ : E → P → E}
    {x μ : E} (hclosed : IsClosed (deformationOrbit Φ x)) :
    deformationDist Φ x μ = 0 ↔ μ ∈ deformationOrbit Φ x := by
  rw [deformationDist_eq_zero_iff_mem_closure, hclosed.closure_eq]
/-- Vanishing on the diagonal `deformationDist Φ x x = 0` when `x ∈ deformationOrbit Φ x`. -/
theorem deformationDist_self_of_mem_orbit {Φ : E → P → E} {x : E}
    (hx : x ∈ deformationOrbit Φ x) : deformationDist Φ x x = 0 :=
  deformationDist_eq_infDist Φ x x ▸ Metric.infDist_zero_of_mem hx
/-- If every $x \in \overline{\mathcal{O}(x)}$, `deformationDist Φ` is a premetric. -/
theorem isPremetric_deformationDist [Nonempty P] {Φ : E → P → E}
    (hid : ∀ x : E, x ∈ closure (deformationOrbit Φ x)) :
    QuasiUniformity.IsPremetric (deformationDist Φ) :=
  ⟨fun x μ ↦ deformationDist_nonneg Φ x μ,
    fun x ↦ (deformationDist_eq_zero_iff_mem_closure Φ x x).mpr (hid x)⟩
/-- Under the same identity/closure hypothesis, `deformationSqDist Φ` is a premetric. -/
theorem isPremetric_deformationSqDist [Nonempty P] {Φ : E → P → E}
    (hid : ∀ x : E, x ∈ closure (deformationOrbit Φ x)) :
    QuasiUniformity.IsPremetric (deformationSqDist Φ) :=
  ⟨fun x μ ↦ deformationSqDist_nonneg Φ x μ, fun x ↦ by
    rw [deformationSqDist_eq_sq_deformationDist,
      (deformationDist_eq_zero_iff_mem_closure Φ x x).mpr (hid x), zero_pow (by decide)]⟩
/-- Failure of point separation ("pseudo"): distinct points on one orbit have distance $0$. -/
theorem exists_ne_deformationDist_eq_zero {Φ : E → P → E} {x μ : E}
    (hne : x ≠ μ) (hmem : μ ∈ deformationOrbit Φ x) :
    x ≠ μ ∧ deformationDist Φ x μ = 0 :=
  ⟨hne, deformationDist_eq_infDist Φ x μ ▸ Metric.infDist_zero_of_mem hmem⟩
end DeformationOrbit

/-! ### Errata Counterexamples for Non-Group Families and Unclosed Orbits -/

section NonGroupCounterexamples
/-- Without orbit closure, $d(x, \mu) = 0$ does not imply $\mu \in \mathcal{O}(x)$: for
$\Phi(x, \nu) = e^{\nu} x$ on $\mathbb{R}$, $d(1, 0) = 0$ yet $0 \notin \mathcal{O}(1)$. -/
theorem exists_deformationDist_zero_notMem_orbit :
    ∃ (Φ : ℝ → ℝ → ℝ) (x μ : ℝ),
      deformationDist Φ x μ = 0 ∧ μ ∉ deformationOrbit Φ x := by
  refine ⟨fun x ν ↦ Real.exp ν * x, 1, 0, ?_, by rintro ⟨ν, hν⟩; simp at hν⟩
  apply le_antisymm _ (deformationDist_nonneg _ _ _)
  by_contra hpos; push Not at hpos
  set d := deformationDist (fun x ν : ℝ ↦ Real.exp ν * x) 1 0
  have hd2 : 0 < d / 2 := half_pos hpos
  have hle := deformationDist_le (fun x ν : ℝ ↦ Real.exp ν * x) 1 0 (Real.log (d / 2))
  have hnorm : ‖Real.exp (Real.log (d / 2)) * 1 - 0‖ = d / 2 := by
    rw [Real.exp_log hd2, mul_one, sub_zero, Real.norm_of_nonneg hd2.le]
  linarith

/-- Non-group family $\Phi(x, \nu) = x + \nu^2$ (containing $\nu = 0$) whose orbit relation fails
symmetry, showing non-group orbits need not form an equivalence relation. -/
theorem exists_nonGroup_orbit_not_symm :
    ∃ (Φ : ℝ → ℝ → ℝ) (x μ : ℝ), (∀ z : ℝ, z ∈ deformationOrbit Φ z) ∧
      μ ∈ deformationOrbit Φ x ∧ x ∉ deformationOrbit Φ μ :=
  ⟨fun x ν ↦ x + ν ^ 2, 0, 1, fun z ↦ ⟨0, by simp⟩, ⟨1, by norm_num⟩,
    by rintro ⟨ν, hν⟩; nlinarith [sq_nonneg ν]⟩

/-- Non-group family where $x \notin \overline{\mathcal{O}(x)}$, so $d(x, x) > 0$. -/
theorem exists_deformationDist_self_pos :
    ∃ (Φ : ℝ → ℝ → ℝ) (x : ℝ), 0 < deformationDist Φ x x :=
  ⟨fun x _ ↦ x + 1, 0,
    lt_of_lt_of_le zero_lt_one (le_deformationDist_iff.mpr fun _ ↦ by norm_num)⟩
end NonGroupCounterexamples

/-! ### Group-Action Similarity, Left-Action Invariance, and Metric Axioms -/

section GroupActionSimilarity
variable {G X M E : Type*}

/-- A $G$-invariant similarity measure $d : X \to M \to \mathbb{R}$ satisfies
$d(x, \mu) = d(g \cdot x, \mu)$ for all $x \in X$, $\mu \in M$, and $g \in G$. -/
def IsActionInvariantSimilarity [SMul G X] (d : X → M → ℝ) : Prop :=
  ∀ (x : X) (μ : M) (g : G), d x μ = d (g • x) μ
lemma isActionInvariantSimilarity_def [SMul G X] (d : X → M → ℝ) :
    IsActionInvariantSimilarity (G := G) d =
      (∀ (x : X) (μ : M) (g : G), d x μ = d (g • x) μ) := rfl
@[simp] lemma isActionInvariantSimilarity_iff [SMul G X] {d : X → M → ℝ} :
    IsActionInvariantSimilarity (G := G) d ↔
      ∀ (x : X) (μ : M) (g : G), d x μ = d (g • x) μ := Iff.rfl

private lemma sInf_range_inv_right [Group G] [MulAction G X]
    (F : X → M → ℝ) (x : X) (μ : M) (g' : G) :
    sInf (Set.range fun g : G ↦ F (g • x) μ) =
      sInf (Set.range fun g : G ↦ F (g • (g' • x)) μ) := by
  congr 1; ext r; refine ⟨fun ⟨g, h⟩ ↦ ⟨g * g'⁻¹, ?_⟩, fun ⟨g, h⟩ ↦ ⟨g * g', ?_⟩⟩
  · dsimp only; rw [mul_smul, inv_smul_smul]; exact h
  · dsimp only; rw [mul_smul]; exact h

variable (G) in
/-- Group-orbit unsquared similarity $\inf_{g \in G} \|g \cdot x - \mu\|$. -/
noncomputable def orbitDist [SMul G E] [NormedAddCommGroup E] (x μ : E) : ℝ :=
  deformationDist (fun y (g : G) ↦ g • y) x μ
lemma orbitDist_def [SMul G E] [NormedAddCommGroup E] (x μ : E) :
    orbitDist G x μ = sInf (Set.range fun g : G ↦ ‖g • x - μ‖) := rfl

variable (G) in
/-- Group-orbit squared similarity $\inf_{g \in G} \|g \cdot x - \mu\|^2$. -/
noncomputable def orbitSqDist [SMul G E] [NormedAddCommGroup E] (x μ : E) : ℝ :=
  deformationSqDist (fun y (g : G) ↦ g • y) x μ
lemma orbitSqDist_def [SMul G E] [NormedAddCommGroup E] (x μ : E) :
    orbitSqDist G x μ = sInf (Set.range fun g : G ↦ ‖g • x - μ‖ ^ 2) := rfl

variable [Group G] [MulAction G E]

/-- The deformation orbit of a group action equals `MulAction.orbit G x`. -/
theorem deformationOrbit_smul_eq_mulAction_orbit (x : E) :
    deformationOrbit (fun y (g : G) ↦ g • y) x = MulAction.orbit G x := rfl

variable [NormedAddCommGroup E]

/-- `orbitDist G x μ` equals `Metric.infDist μ (MulAction.orbit G x)`. -/
theorem orbitDist_eq_infDist (x μ : E) :
    orbitDist G x μ = Metric.infDist μ (MulAction.orbit G x) :=
  deformationDist_eq_infDist (fun y (g : G) ↦ g • y) x μ
/-- Squared orbit distance equals the square of unsquared orbit distance. -/
theorem orbitSqDist_eq_sq_orbitDist (x μ : E) : orbitSqDist G x μ = (orbitDist G x μ) ^ 2 :=
  deformationSqDist_eq_sq_deformationDist (fun y (g : G) ↦ g • y) x μ
/-- For any group action on a normed space, `orbitDist G` is a premetric. -/
theorem isPremetric_orbitDist : QuasiUniformity.IsPremetric (orbitDist G (E := E)) :=
  isPremetric_deformationDist fun x ↦ subset_closure ⟨(1 : G), one_smul G x⟩
/-- For any group action on a normed space, `orbitSqDist G` is a premetric. -/
theorem isPremetric_orbitSqDist : QuasiUniformity.IsPremetric (orbitSqDist G (E := E)) :=
  isPremetric_deformationSqDist fun x ↦ subset_closure ⟨(1 : G), one_smul G x⟩

/-- Left-action invariance of unsquared group-orbit similarity `orbitDist G`. -/
theorem isActionInvariant_orbitDist :
    IsActionInvariantSimilarity (G := G) (orbitDist G (E := E)) := fun x μ g' ↦
  sInf_range_inv_right (fun y ν ↦ ‖y - ν‖) x μ g'
/-- Squared orbit similarity `orbitSqDist G` is likewise $G$-invariant. -/
theorem isActionInvariant_orbitSqDist :
    IsActionInvariantSimilarity (G := G) (orbitSqDist G (E := E)) := fun x μ g' ↦ by
  rw [orbitSqDist_eq_sq_orbitDist, orbitSqDist_eq_sq_orbitDist,
    isActionInvariant_orbitDist x μ g']

/-- Minimizer-shift identity: if $g^\star$ minimizes $g \mapsto \|g \cdot x - \mu\|$, then
$g^\star g'^{-1}$ minimizes $g \mapsto \|g \cdot (g' \cdot x) - \mu\|$ with equal minimum value. -/
theorem isMinOn_orbitDist_shift {x μ : E} {gStar : G}
    (hmin : IsMinOn (fun g : G ↦ ‖g • x - μ‖) Set.univ gStar) (g' : G) :
    IsMinOn (fun g : G ↦ ‖g • (g' • x) - μ‖) Set.univ (gStar * g'⁻¹) ∧
      ‖(gStar * g'⁻¹) • (g' • x) - μ‖ = ‖gStar • x - μ‖ := by
  have heq : (gStar * g'⁻¹) • (g' • x) = gStar • x := by rw [mul_smul, inv_smul_smul]
  refine ⟨fun g _ ↦ ?_, by rw [heq]⟩
  change ‖(gStar * g'⁻¹) • (g' • x) - μ‖ ≤ ‖g • (g' • x) - μ‖
  rw [heq, ← mul_smul]; exact hmin (Set.mem_univ (g * g'))

/-- Vanishing of `orbitDist G x μ` whenever `x` and `μ` lie in the same `G`-orbit. -/
theorem orbitDist_eq_zero_of_same_orbit {x₀ x μ : E}
    (hx : x ∈ MulAction.orbit G x₀) (hμ : μ ∈ MulAction.orbit G x₀) : orbitDist G x μ = 0 := by
  rcases hx with ⟨g₁, rfl⟩; rcases hμ with ⟨g₂, rfl⟩; rw [orbitDist_eq_infDist]
  exact Metric.infDist_zero_of_mem ⟨g₂ * g₁⁻¹, by dsimp only; rw [mul_smul, inv_smul_smul]⟩

/-- Intra-orbit triangle inequality when $x, x', x''$ all lie in one $G$-orbit: all pairwise
orbit distances vanish. -/
theorem orbitDist_triangle_of_mem_orbit_all {x₀ x x' x'' : E}
    (hx : x ∈ MulAction.orbit G x₀) (hx' : x' ∈ MulAction.orbit G x₀)
    (hx'' : x'' ∈ MulAction.orbit G x₀) :
    orbitDist G x x'' = 0 ∧ orbitDist G x x' = 0 ∧ orbitDist G x' x'' = 0 ∧
      orbitDist G x x'' ≤ orbitDist G x x' + orbitDist G x' x'' := by
  have h1 := orbitDist_eq_zero_of_same_orbit (G := G) hx hx''
  have h2 := orbitDist_eq_zero_of_same_orbit (G := G) hx hx'
  have h3 := orbitDist_eq_zero_of_same_orbit (G := G) hx' hx''
  exact ⟨h1, h2, h3, by linarith⟩
/-- Intra-orbit triangle inequality when $x$ and $x''$ lie in one $G$-orbit:
$d(x, x'') = 0 \le d(x, x') + d(x', x'')$. -/
theorem orbitDist_triangle_of_mem_orbit_first_third {x₀ x x' x'' : E}
    (hx : x ∈ MulAction.orbit G x₀) (hx'' : x'' ∈ MulAction.orbit G x₀) :
    orbitDist G x x'' = 0 ∧ orbitDist G x x'' ≤ orbitDist G x x' + orbitDist G x' x'' :=
  ⟨orbitDist_eq_zero_of_same_orbit (G := G) hx hx'', by
    rw [orbitDist_eq_zero_of_same_orbit (G := G) hx hx'']
    exact add_nonneg (deformationDist_nonneg _ _ _) (deformationDist_nonneg _ _ _)⟩
/-- Intra-orbit triangle inequality when $x$ and $x'$ lie in one $G$-orbit:
$d(x', x'') = d(x, x'')$ and $d(x, x'') \le d(x, x') + d(x', x'')$. -/
theorem orbitDist_triangle_of_mem_orbit_left {x₀ x x' x'' : E}
    (hx : x ∈ MulAction.orbit G x₀) (hx' : x' ∈ MulAction.orbit G x₀) :
    orbitDist G x' x'' = orbitDist G x x'' ∧
      orbitDist G x x'' ≤ orbitDist G x x' + orbitDist G x' x'' := by
  rcases hx with ⟨g₁, rfl⟩; rcases hx' with ⟨g₂, rfl⟩
  have heq : orbitDist G (g₂ • x₀) x'' = orbitDist G (g₁ • x₀) x'' := by
    rw [← isActionInvariant_orbitDist (G := G) x₀ x'' g₂,
      ← isActionInvariant_orbitDist (G := G) x₀ x'' g₁]
  have h0 : 0 ≤ orbitDist G (g₁ • x₀) (g₂ • x₀) := deformationDist_nonneg _ _ _
  exact ⟨heq, by dsimp only; linarith⟩
/-- When $G$ acts on $E$ by isometries, `orbitDist G` is a `QuasiUniformity.IsPseudometric`. -/
theorem isPseudometric_orbitDist_of_isometry (hiso : ∀ g : G, Isometry fun x : E ↦ g • x) :
    QuasiUniformity.IsPseudometric (orbitDist G (E := E)) := by
  have hsymm : ∀ x y : E, orbitDist G x y = orbitDist G y x := fun x y ↦ by
    have hrange :
        (Set.range fun g : G ↦ ‖g • x - y‖) = Set.range fun g : G ↦ ‖g • y - x‖ := by
      ext r; refine ⟨fun ⟨g, h⟩ ↦ ⟨g⁻¹, ?_⟩, fun ⟨g, h⟩ ↦ ⟨g⁻¹, ?_⟩⟩
      · simpa [dist_eq_norm, inv_smul_smul, norm_sub_rev, h] using (hiso g⁻¹).dist_eq (g • x) y
      · simpa [dist_eq_norm, inv_smul_smul, norm_sub_rev, h] using (hiso g⁻¹).dist_eq (g • y) x
    rw [orbitDist_def, orbitDist_def, hrange]
  have htri : ∀ x y z : E, orbitDist G x z ≤ orbitDist G x y + orbitDist G y z := by
    intro x y z; by_contra hlt; push Not at hlt
    have hxy_lt : Metric.infDist y (MulAction.orbit G x) <
        orbitDist G x y + (orbitDist G x z - (orbitDist G x y + orbitDist G y z)) / 2 := by
      rw [← orbitDist_eq_infDist]; linarith
    have hyz_lt : Metric.infDist z (MulAction.orbit G y) <
        orbitDist G y z + (orbitDist G x z - (orbitDist G x y + orbitDist G y z)) / 2 := by
      rw [← orbitDist_eq_infDist]; linarith
    rw [Metric.infDist_lt_iff ⟨x, MulAction.mem_orbit_self x⟩] at hxy_lt
    rw [Metric.infDist_lt_iff ⟨y, MulAction.mem_orbit_self y⟩] at hyz_lt
    rcases hxy_lt with ⟨_, ⟨g₁, rfl⟩, hg₁⟩; rcases hyz_lt with ⟨_, ⟨g₂, rfl⟩, hg₂⟩
    dsimp only at hg₁ hg₂; rw [dist_comm] at hg₁ hg₂
    have hbound : orbitDist G x z ≤ dist (g₂ • (g₁ • x)) z := by
      rw [← mul_smul, dist_eq_norm]
      exact deformationDist_le (fun w (g : G) ↦ g • w) x z (g₂ * g₁)
    have hcomb : dist (g₂ • (g₁ • x)) z ≤ dist (g₁ • x) y + dist (g₂ • y) z :=
      (dist_triangle _ (g₂ • y) _).trans_eq (by rw [(hiso g₂).dist_eq])
    linarith
  exact ⟨⟨isPremetric_orbitDist (G := G), htri⟩, hsymm⟩
end GroupActionSimilarity

/-! ### Non-Isometric Scaling Action: Asymmetry and Three-Orbit Triangle Failure -/

section ScalingCounterexamples
private abbrev PosScaleGroup : Type := {s : ℝ // 0 < s}
private noncomputable instance instPosScaleGroup : Group PosScaleGroup where
  one := ⟨1, zero_lt_one⟩
  mul a b := ⟨a.1 * b.1, mul_pos a.2 b.2⟩
  inv a := ⟨a.1⁻¹, inv_pos.mpr a.2⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv_mul_cancel a := Subtype.ext (inv_mul_cancel₀ a.2.ne')
private instance instPosScaleMulAction : MulAction PosScaleGroup PlanarPt where
  smul a v := a.1 • v; one_smul v := one_smul ℝ v; mul_smul a b v := mul_smul a.1 b.1 v
private lemma posScale_apply (g : PosScaleGroup) (v : PlanarPt) (i : Fin 2) :
    (g • v) i = g.1 * v i := rfl
private lemma posScale_sub_apply (g : PosScaleGroup) (u w : PlanarPt)
    (i : Fin 2) : (g • u - w) i = g.1 * u i - w i := rfl
private lemma norm_sq_euc2 (v : PlanarPt) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]; simp [Fin.sum_univ_two]
private lemma norm_euc2_ge_abs_snd (v : PlanarPt) : |v 1| ≤ ‖v‖ := by
  have h : (v 1) ^ 2 ≤ ‖v‖ ^ 2 := by rw [norm_sq_euc2]; nlinarith [sq_nonneg (v 0)]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg v)]; exact Real.sqrt_le_sqrt h
private lemma posScale_orbit_ne_of_zero_snd {u w : PlanarPt}
    (hu : u 1 = 0) (hw : w 1 ≠ 0) :
    MulAction.orbit PosScaleGroup u ≠ MulAction.orbit PosScaleGroup w := by
  intro h
  rcases (h ▸ MulAction.mem_orbit_self w : w ∈ MulAction.orbit PosScaleGroup u) with ⟨g, hg⟩
  have hc := congr_arg (fun v : PlanarPt ↦ v 1) hg
  dsimp only at hc; rw [posScale_apply, hu, mul_zero] at hc; exact hw hc.symm

private lemma posScale_norm_sq (g : PosScaleGroup) (u w : PlanarPt) :
    ‖g • u - w‖ ^ 2 = (g.1 * u 0 - w 0) ^ 2 + (g.1 * u 1 - w 1) ^ 2 := by
  rw [norm_sq_euc2, posScale_sub_apply, posScale_sub_apply]

/-- Non-isometric positive dilations on `PlanarPt` break symmetry of unsquared `orbitDist`:
$d((1, 0), (1, 1)) = 1 > 1/\sqrt{2} \ge d((1, 1), (1, 0))$. -/
theorem exists_orbitDist_asymmetric :
    ∃ (G : Type) (_ : Group G) (_ : MulAction G PlanarPt)
      (x μ : PlanarPt), orbitDist G x μ ≠ orbitDist G μ x := by
  let x : PlanarPt := !₂[(1 : ℝ), 0]
  let μ : PlanarPt := !₂[(1 : ℝ), 1]
  refine ⟨PosScaleGroup, inferInstance, inferInstance, x, μ, ?_⟩
  have h1 : (1 : ℝ) ≤ orbitDist PosScaleGroup x μ := by
    rw [orbitDist, le_deformationDist_iff]; intro g
    have h := norm_euc2_ge_abs_snd (g • x - μ); rw [posScale_sub_apply] at h
    simp only [x, μ, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, zero_sub, abs_neg,
      abs_one] at h; exact h
  have h2 : orbitDist PosScaleGroup μ x < 1 := by
    let g₀ : PosScaleGroup := ⟨1 / 2, by norm_num⟩
    have hle := deformationDist_le (fun y (g : PosScaleGroup) ↦ g • y) μ x g₀
    have hsq : ‖g₀ • μ - x‖ ^ 2 = 1 / 2 := by
      rw [posScale_norm_sq]; simp only [g₀, x, μ, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    exact lt_of_le_of_lt hle (by nlinarith [norm_nonneg (g₀ • μ - x)])
  linarith

/-- For three points on distinct orbits of positive dilations on `PlanarPt`, the triangle
inequality fails for unsquared `orbitDist`: with $x = (2, 0)$, $x' = (1, 1)$, $x'' = (0, 4)$,
$d(x, x') + d(x', x'') \le 1 + 2\sqrt{2} < 4 \le d(x, x'')$. -/
theorem exists_orbitDist_triangle_failure :
    ∃ (G : Type) (_ : Group G) (_ : MulAction G PlanarPt)
      (x x' x'' : PlanarPt),
      MulAction.orbit G x ≠ MulAction.orbit G x' ∧
      MulAction.orbit G x ≠ MulAction.orbit G x'' ∧
      MulAction.orbit G x' ≠ MulAction.orbit G x'' ∧
      orbitDist G x x' + orbitDist G x' x'' < orbitDist G x x'' := by
  let x : PlanarPt := !₂[(2 : ℝ), 0]
  let x' : PlanarPt := !₂[(1 : ℝ), 1]
  let x'' : PlanarPt := !₂[(0 : ℝ), 4]
  refine ⟨PosScaleGroup, inferInstance, inferInstance, x, x', x'',
    posScale_orbit_ne_of_zero_snd (by simp [x]) (by simp [x']),
    posScale_orbit_ne_of_zero_snd (by simp [x]) (by simp [x'']), ?_, ?_⟩
  · intro h
    rcases (h ▸ MulAction.mem_orbit_self x'' : x'' ∈ MulAction.orbit PosScaleGroup x') with
      ⟨g, hg⟩
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
    dsimp only at hc; rw [posScale_apply] at hc; exact g.2.ne' (by simpa [x', x''] using hc)
  · have hxz : (4 : ℝ) ≤ orbitDist PosScaleGroup x x'' := by
      rw [orbitDist, le_deformationDist_iff]; intro g
      have h := norm_euc2_ge_abs_snd (g • x - x''); rw [posScale_sub_apply] at h
      simp only [x, x'', Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, zero_sub,
        abs_neg] at h
      rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at h
    have hxy : orbitDist PosScaleGroup x x' ≤ 1 := by
      let g₁ : PosScaleGroup := ⟨1 / 2, by norm_num⟩
      have hle := deformationDist_le (fun y (g : PosScaleGroup) ↦ g • y) x x' g₁
      have hsq : ‖g₁ • x - x'‖ ^ 2 = 1 := by
        rw [posScale_norm_sq]; simp only [g₁, x, x', Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
      exact hle.trans_eq (by nlinarith [norm_nonneg (g₁ • x - x')])
    have hyz : orbitDist PosScaleGroup x' x'' < 3 := by
      let g₂ : PosScaleGroup := ⟨2, by norm_num⟩
      have hle := deformationDist_le (fun y (g : PosScaleGroup) ↦ g • y) x' x'' g₂
      have hsq : ‖g₂ • x' - x''‖ ^ 2 = 8 := by
        rw [posScale_norm_sq]; simp only [g₂, x', x'', Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
      exact lt_of_le_of_lt hle (by nlinarith [norm_nonneg (g₂ • x' - x'')])
    linarith

/-- Squared Euclidean distance violates the triangle inequality even for the trivial action. -/
theorem exists_deformationSqDist_triangle_failure :
    ∃ (Φ : ℝ → Unit → ℝ) (x x' x'' : ℝ),
      deformationSqDist Φ x x' + deformationSqDist Φ x' x'' < deformationSqDist Φ x x'' := by
  refine ⟨fun x _ ↦ x, 0, 1, 2, ?_⟩
  simp only [deformationSqDist_def, Set.range_const, csInf_singleton]; norm_num
end ScalingCounterexamples

/-! ### Canonical `Diff(ℝ²)` and `Aff(ℝ²)` Actions and Invariance -/

section PlanarGroups
/-- The canonical smooth diffeomorphism group $\mathrm{Diff}(\mathbb{R}^2)$ on `PlanarPt`. -/
abbrev PlanarDiffeo : Type := PlanarPt ≃ₘ[ℝ] PlanarPt
/-- The canonical affine automorphism group $\mathrm{Aff}(\mathbb{R}^2)$ on `PlanarPt`. -/
abbrev PlanarAffine : Type := PlanarPt ≃ᵃ[ℝ] PlanarPt

/-- Left pullback action of $\mathrm{Diff}(\mathbb{R}^2)$: $(g \star f)(p) = f(g^{-1}(p))$. -/
noncomputable def planarDiffeoPullback (g : PlanarDiffeo) (f : PlanarPt → ℝ)
    (p : PlanarPt) : ℝ := f (g.symm p)
lemma planarDiffeoPullback_def (g : PlanarDiffeo) (f : PlanarPt → ℝ) :
    planarDiffeoPullback g f = fun p ↦ f (g.symm p) := rfl
@[simp] lemma planarDiffeoPullback_apply (g : PlanarDiffeo) (f : PlanarPt → ℝ)
    (p : PlanarPt) : planarDiffeoPullback g f p = f (g.symm p) := rfl
/-- Left `MulAction` of $\mathrm{Diff}(\mathbb{R}^2)$ on planar functions. -/
@[instance_reducible]
noncomputable def planarDiffeoAction : MulAction PlanarDiffeo (PlanarPt → ℝ) where
  smul := planarDiffeoPullback; one_smul _ := rfl; mul_smul _ _ _ := rfl

/-- Left pullback action of $\mathrm{Aff}(\mathbb{R}^2)$: $(g \star f)(p) = f(g^{-1}(p))$. -/
noncomputable def planarAffinePullback (g : PlanarAffine) (f : PlanarPt → ℝ)
    (p : PlanarPt) : ℝ := f (g.symm p)
lemma planarAffinePullback_def (g : PlanarAffine) (f : PlanarPt → ℝ) :
    planarAffinePullback g f = fun p ↦ f (g.symm p) := rfl
@[simp] lemma planarAffinePullback_apply (g : PlanarAffine) (f : PlanarPt → ℝ)
    (p : PlanarPt) : planarAffinePullback g f p = f (g.symm p) := rfl
/-- Left `MulAction` of $\mathrm{Aff}(\mathbb{R}^2)$ on planar functions. -/
@[instance_reducible]
noncomputable def planarAffineAction : MulAction PlanarAffine (PlanarPt → ℝ) where
  smul := planarAffinePullback; one_smul _ := rfl; mul_smul _ _ _ := rfl

/-- Sampling a planar image $f : \mathbb{R}^2 \to \mathbb{R}$ on a pixel grid $S$. -/
def samplePlanarImage {n : ℕ} (S : Fin n → PlanarPt) (f : PlanarPt → ℝ) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ f (S i))
lemma samplePlanarImage_def {n : ℕ} (S : Fin n → PlanarPt) (f : PlanarPt → ℝ) :
    samplePlanarImage S f = WithLp.toLp 2 (fun i ↦ f (S i)) := rfl
@[simp] lemma samplePlanarImage_apply {n : ℕ} (S : Fin n → PlanarPt) (f : PlanarPt → ℝ)
    (i : Fin n) : samplePlanarImage S f i = f (S i) := rfl

/-- Sampled $\mathrm{Diff}(\mathbb{R}^2)$-orbit similarity on pixel grid $S$. -/
noncomputable def planarDiffeoSampleDist {n : ℕ} (S : Fin n → PlanarPt)
    (f : PlanarPt → ℝ) (μ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf (Set.range fun g : PlanarDiffeo ↦ ‖samplePlanarImage S (planarDiffeoPullback g f) - μ‖)
lemma planarDiffeoSampleDist_def {n : ℕ} (S : Fin n → PlanarPt)
    (f : PlanarPt → ℝ) (μ : EuclideanSpace ℝ (Fin n)) :
    planarDiffeoSampleDist S f μ = sInf (Set.range fun g : PlanarDiffeo ↦
      ‖samplePlanarImage S (planarDiffeoPullback g f) - μ‖) := rfl

/-- Sampled $\mathrm{Aff}(\mathbb{R}^2)$-orbit similarity on pixel grid $S$. -/
noncomputable def planarAffineSampleDist {n : ℕ} (S : Fin n → PlanarPt)
    (f : PlanarPt → ℝ) (μ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf (Set.range fun g : PlanarAffine ↦ ‖samplePlanarImage S (planarAffinePullback g f) - μ‖)
lemma planarAffineSampleDist_def {n : ℕ} (S : Fin n → PlanarPt)
    (f : PlanarPt → ℝ) (μ : EuclideanSpace ℝ (Fin n)) :
    planarAffineSampleDist S f μ = sInf (Set.range fun g : PlanarAffine ↦
      ‖samplePlanarImage S (planarAffinePullback g f) - μ‖) := rfl

/-- Left-action invariance of `planarDiffeoSampleDist S` under $\mathrm{Diff}(\mathbb{R}^2)$. -/
theorem isActionInvariant_planarDiffeoSampleDist {n : ℕ} (S : Fin n → PlanarPt) :
    @IsActionInvariantSimilarity PlanarDiffeo (PlanarPt → ℝ) (EuclideanSpace ℝ (Fin n))
      planarDiffeoAction.toSMul (planarDiffeoSampleDist S) := fun f μ g' ↦
  let _ := planarDiffeoAction; sInf_range_inv_right (fun h ν ↦ ‖samplePlanarImage S h - ν‖) f μ g'

/-- Left-action invariance of `planarAffineSampleDist S` under $\mathrm{Aff}(\mathbb{R}^2)$. -/
theorem isActionInvariant_planarAffineSampleDist {n : ℕ} (S : Fin n → PlanarPt) :
    @IsActionInvariantSimilarity PlanarAffine (PlanarPt → ℝ) (EuclideanSpace ℝ (Fin n))
      planarAffineAction.toSMul (planarAffineSampleDist S) := fun f μ g' ↦
  let _ := planarAffineAction; sInf_range_inv_right (fun h ν ↦ ‖samplePlanarImage S h - ν‖) f μ g'

/-- Left-action invariance of `orbitDist PlanarDiffeo` for any action of
$\mathrm{Diff}(\mathbb{R}^2)$ on a normed group `E`. -/
theorem isActionInvariant_planarDiffeoOrbitDist {E : Type*} [NormedAddCommGroup E]
    [MulAction PlanarDiffeo E] :
    IsActionInvariantSimilarity (G := PlanarDiffeo) (orbitDist PlanarDiffeo (E := E)) :=
  isActionInvariant_orbitDist
/-- Left-action invariance of `orbitDist PlanarAffine` for any action of
$\mathrm{Aff}(\mathbb{R}^2)$ on a normed group `E`. -/
theorem isActionInvariant_planarAffineOrbitDist {E : Type*} [NormedAddCommGroup E]
    [MulAction PlanarAffine E] :
    IsActionInvariantSimilarity (G := PlanarAffine) (orbitDist PlanarAffine (E := E)) :=
  isActionInvariant_orbitDist
end PlanarGroups

/-! ### Jacobian-Normalized Volume-Preserving `Diff(ℝ²)` Action on `L²(ℝ²)` -/

section JacobianNormalization
/-- Jacobian-normalized pullback of $f : \mathbb{R}^2 \to \mathbb{R}$ by
$g \in \mathrm{Diff}(\mathbb{R}^2)$:
$(g \star_{\mathrm{vol}} f)(p) = |\det D(g^{-1})(p)|^{1/2}\, f(g^{-1}(p))$. -/
noncomputable def jacobianNormalizedPullback (g : PlanarDiffeo) (f : PlanarPt → ℝ)
    (p : PlanarPt) : ℝ :=
  Real.sqrt |(fderiv ℝ (g.symm : PlanarPt → PlanarPt) p).det| * f (g.symm p)
lemma jacobianNormalizedPullback_def (g : PlanarDiffeo) (f : PlanarPt → ℝ) :
    jacobianNormalizedPullback g f = fun p ↦
      Real.sqrt |(fderiv ℝ (g.symm : PlanarPt → PlanarPt) p).det| * f (g.symm p) := rfl
@[simp] lemma jacobianNormalizedPullback_apply (g : PlanarDiffeo) (f : PlanarPt → ℝ)
    (p : PlanarPt) : jacobianNormalizedPullback g f p =
      Real.sqrt |(fderiv ℝ (g.symm : PlanarPt → PlanarPt) p).det| * f (g.symm p) := rfl

private lemma planarDiffeo_contDiff (g : PlanarDiffeo) :
    ContDiff ℝ (∞ : ℕ∞ω) (g : PlanarPt → PlanarPt) := contMDiff_iff_contDiff.mp g.contMDiff
private lemma planarDiffeo_differentiable (g : PlanarDiffeo) :
    Differentiable ℝ (g : PlanarPt → PlanarPt) :=
  (planarDiffeo_contDiff g).differentiable (by simp)
private lemma det_fderiv_comp_planarDiffeo (g₁ g₂ : PlanarDiffeo) (p : PlanarPt) :
    (fderiv ℝ ((g₁ : PlanarPt → PlanarPt) ∘ (g₂ : PlanarPt → PlanarPt)) p).det =
      (fderiv ℝ (g₁ : PlanarPt → PlanarPt) (g₂ p)).det *
        (fderiv ℝ (g₂ : PlanarPt → PlanarPt) p).det := by
  rw [fderiv_comp p (planarDiffeo_differentiable g₁ (g₂ p)) (planarDiffeo_differentiable g₂ p)]
  exact LinearMap.det_comp _ _
private lemma abs_det_fderiv_symm_mul_self (g : PlanarDiffeo) (p : PlanarPt) :
    |(fderiv ℝ (g.symm : PlanarPt → PlanarPt) (g p)).det| *
      |(fderiv ℝ (g : PlanarPt → PlanarPt) p).det| = 1 := by
  have hdet := det_fderiv_comp_planarDiffeo g.symm g p
  have hcomp : ((g.symm : PlanarPt → PlanarPt) ∘ (g : PlanarPt → PlanarPt)) =
      fun x : PlanarPt ↦ x := funext g.symm_apply_apply
  rw [hcomp, fderiv_fun_id] at hdet
  have hone : (ContinuousLinearMap.id ℝ PlanarPt).det = 1 := LinearMap.det_id
  rw [← abs_mul, ← hdet, hone, abs_one]

/-- Pointwise identity law for `jacobianNormalizedPullback`. -/
theorem jacobianNormalizedPullback_one (f : PlanarPt → ℝ) :
    jacobianNormalizedPullback 1 f = f := by
  ext p; have hsymm : ((1 : PlanarDiffeo).symm : PlanarPt → PlanarPt) = fun x ↦ x := rfl
  simp only [jacobianNormalizedPullback_apply, hsymm, fderiv_fun_id]
  have hone : (ContinuousLinearMap.id ℝ PlanarPt).det = 1 := LinearMap.det_id
  rw [hone, abs_one, Real.sqrt_one, one_mul]
/-- Pointwise composition law:
$(g_1 g_2) \star_{\mathrm{vol}} f = g_1 \star_{\mathrm{vol}} (g_2 \star_{\mathrm{vol}} f)$. -/
theorem jacobianNormalizedPullback_mul (g₁ g₂ : PlanarDiffeo) (f : PlanarPt → ℝ) :
    jacobianNormalizedPullback (g₁ * g₂) f =
      jacobianNormalizedPullback g₁ (jacobianNormalizedPullback g₂ f) := by
  ext p; have hsymm : (g₁ * g₂).symm = g₁.symm.trans g₂.symm := rfl
  simp only [jacobianNormalizedPullback_apply, hsymm, Diffeomorph.coe_trans, Function.comp_apply]
  rw [det_fderiv_comp_planarDiffeo g₂.symm g₁.symm p, abs_mul, Real.sqrt_mul (abs_nonneg _)]; ring

private lemma planarDiffeo_ae_comp {g : PlanarDiffeo} {f₁ f₂ : PlanarPt → ℝ}
    (h : f₁ =ᵐ[volume] f₂) : (fun p ↦ f₁ (g p)) =ᵐ[volume] (fun p ↦ f₂ (g p)) := by
  have hpre : {p : PlanarPt | f₁ (g p) ≠ f₂ (g p)} =
      g.symm '' {q : PlanarPt | f₁ q ≠ f₂ q} := by
    ext p; refine ⟨fun hp ↦ ⟨g p, hp, g.symm_apply_apply p⟩, ?_⟩
    rintro ⟨q, hq, rfl⟩; simpa [g.apply_symm_apply] using hq
  change volume {p : PlanarPt | f₁ (g p) ≠ f₂ (g p)} = 0; rw [hpre]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (planarDiffeo_differentiable g.symm).differentiableOn h

private lemma aestronglyMeasurable_jacobianNormalizedPullback (g : PlanarDiffeo)
    {f : PlanarPt → ℝ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (jacobianNormalizedPullback g f) volume := by
  rcases hf with ⟨f₀, hf₀m, hf₀eq⟩
  have hcont : Continuous (fun p : PlanarPt ↦
      Real.sqrt |(fderiv ℝ (g.symm : PlanarPt → PlanarPt) p).det|) :=
    ((ContinuousLinearMap.continuous_det.comp
      ((planarDiffeo_contDiff g.symm).continuous_fderiv (by simp))).abs).sqrt
  exact hcont.aestronglyMeasurable.mul
    ⟨fun p ↦ f₀ (g.symm p), hf₀m.comp_measurable g.symm.continuous.measurable,
      planarDiffeo_ae_comp (g := g.symm) hf₀eq⟩

/-- The Jacobian-normalized pullback preserves `eLpNorm · 2 volume` for every
`AEStronglyMeasurable` planar function `f` and every `g : PlanarDiffeo`. -/
theorem eLpNorm_jacobianNormalizedPullback (g : PlanarDiffeo) {f : PlanarPt → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (jacobianNormalizedPullback g f) 2 volume = eLpNorm f 2 volume := by
  have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2netop : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞) := ENNReal.ofNat_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne0 h2netop
      (aestronglyMeasurable_jacobianNormalizedPullback g hf),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne0 h2netop hf]
  congr 1
  have himg : (g : PlanarPt → PlanarPt) '' Set.univ = Set.univ := by
    ext p; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨g.symm p, trivial, g.apply_symm_apply p⟩⟩
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure PlanarPt)) MeasurableSet.univ
    (fun p _ ↦ (planarDiffeo_differentiable g p).hasFDerivAt.hasFDerivWithinAt)
    g.injective.injOn (fun p ↦ ‖jacobianNormalizedPullback g f p‖ₑ ^ (2 : ℝ))
  rw [himg, Measure.restrict_univ] at hcov; rw [ENNReal.toReal_ofNat, hcov]
  refine lintegral_congr fun p ↦ ?_
  simp only [jacobianNormalizedPullback_apply, g.symm_apply_apply]
  have ha : 0 ≤ |(fderiv ℝ (g.symm : PlanarPt → PlanarPt) (g p)).det| := abs_nonneg _
  have hb : 0 ≤ |(fderiv ℝ (g : PlanarPt → PlanarPt) p).det| := abs_nonneg _
  have hsq : ENNReal.ofReal (Real.sqrt
      |(fderiv ℝ (g.symm : PlanarPt → PlanarPt) (g p)).det|) ^ (2 : ℝ) =
      ENNReal.ofReal |(fderiv ℝ (g.symm : PlanarPt → PlanarPt) (g p)).det| := by
    rw [ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ha]
  rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    Real.eNorm_eq_ofReal (Real.sqrt_nonneg _), hsq, ← mul_assoc, ← ENNReal.ofReal_mul hb,
    mul_comm |(fderiv ℝ (g : PlanarPt → PlanarPt) p).det|,
    abs_det_fderiv_symm_mul_self g p, ENNReal.ofReal_one, one_mul]

/-- The Jacobian-normalized pullback preserves `MemLp · 2 volume`. -/
theorem memLp_jacobianNormalizedPullback (g : PlanarDiffeo) {f : PlanarPt → ℝ}
    (hf : MemLp f 2 volume) : MemLp (jacobianNormalizedPullback g f) 2 volume := by
  rw [memLp_iff, eLpNorm_jacobianNormalizedPullback g hf.aestronglyMeasurable]
  exact hf.eLpNorm_lt_top
/-- The Jacobian-normalized action of $\mathrm{Diff}(\mathbb{R}^2)$ on $L^2(\mathbb{R}^2)$. -/
noncomputable def jacobianNormalizedL2 (g : PlanarDiffeo)
    (f : Lp ℝ 2 (volume : Measure PlanarPt)) : Lp ℝ 2 (volume : Measure PlanarPt) :=
  (memLp_jacobianNormalizedPullback g (Lp.memLp f)).toLp (jacobianNormalizedPullback g f)
/-- Almost-everywhere evaluation of `jacobianNormalizedL2`. -/
theorem coeFn_jacobianNormalizedL2 (g : PlanarDiffeo)
    (f : Lp ℝ 2 (volume : Measure PlanarPt)) :
    (jacobianNormalizedL2 g f : PlanarPt → ℝ) =ᵐ[volume] jacobianNormalizedPullback g f :=
  MemLp.coeFn_toLp _
/-- Left `MulAction` of $\mathrm{Diff}(\mathbb{R}^2)$ on $L^2(\mathbb{R}^2)$ via
$g \star_{\mathrm{vol}} f$. -/
@[instance_reducible]
noncomputable def jacobianNormalizedL2Action :
    MulAction PlanarDiffeo (Lp ℝ 2 (volume : Measure PlanarPt)) where
  smul := jacobianNormalizedL2
  one_smul f := by
    apply Lp.ext; filter_upwards [coeFn_jacobianNormalizedL2 1 f] with p hp
    change (jacobianNormalizedL2 1 f : PlanarPt → ℝ) p = f p
    rw [hp, jacobianNormalizedPullback_one]
  mul_smul g₁ g₂ f := by
    apply Lp.ext
    have h3 : jacobianNormalizedPullback g₁ (jacobianNormalizedL2 g₂ f : PlanarPt → ℝ)
        =ᵐ[volume] jacobianNormalizedPullback g₁ (jacobianNormalizedPullback g₂ f) := by
      filter_upwards [planarDiffeo_ae_comp (g := g₁.symm) (coeFn_jacobianNormalizedL2 g₂ f)]
        with p hp; simp [jacobianNormalizedPullback_apply, hp]
    filter_upwards [coeFn_jacobianNormalizedL2 (g₁ * g₂) f,
      coeFn_jacobianNormalizedL2 g₁ (jacobianNormalizedL2 g₂ f), h3] with p hp1 hp2 hp3
    change (jacobianNormalizedL2 (g₁ * g₂) f : PlanarPt → ℝ) p =
      (jacobianNormalizedL2 g₁ (jacobianNormalizedL2 g₂ f) : PlanarPt → ℝ) p
    rw [hp1, hp2, hp3, jacobianNormalizedPullback_mul]
/-- Every $g \in \mathrm{Diff}(\mathbb{R}^2)$ acts as an exact isometry of $L^2(\mathbb{R}^2)$
under `jacobianNormalizedL2`. -/
theorem isometry_jacobianNormalizedL2 (g : PlanarDiffeo) : Isometry (jacobianNormalizedL2 g) := by
  refine Isometry.of_dist_eq fun f₁ f₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]; congr 1
  have hsub : ((jacobianNormalizedL2 g f₁ - jacobianNormalizedL2 g f₂ :
      Lp ℝ 2 (volume : Measure PlanarPt)) : PlanarPt → ℝ) =ᵐ[volume]
      jacobianNormalizedPullback g (f₁ - f₂ : PlanarPt → ℝ) := by
    filter_upwards [Lp.coeFn_sub (jacobianNormalizedL2 g f₁) (jacobianNormalizedL2 g f₂),
      coeFn_jacobianNormalizedL2 g f₁, coeFn_jacobianNormalizedL2 g f₂] with p hps hp1 hp2
    rw [hps]; change (jacobianNormalizedL2 g f₁ : PlanarPt → ℝ) p -
      (jacobianNormalizedL2 g f₂ : PlanarPt → ℝ) p =
      jacobianNormalizedPullback g (f₁ - f₂ : PlanarPt → ℝ) p
    rw [hp1, hp2]; simp [jacobianNormalizedPullback_apply, mul_sub]
  rw [eLpNorm_congr_ae hsub, eLpNorm_jacobianNormalizedPullback g
    ((Lp.aestronglyMeasurable f₁).sub (Lp.aestronglyMeasurable f₂)),
    ← eLpNorm_congr_ae (Lp.coeFn_sub f₁ f₂)]
/-- Jacobian normalization makes the $\mathrm{Diff}(\mathbb{R}^2)$-orbit similarity on
$L^2(\mathbb{R}^2)$ a symmetric, subadditive `QuasiUniformity.IsPseudometric` while preserving
$\mathrm{Diff}(\mathbb{R}^2)$-invariance. -/
theorem isPseudometric_jacobianNormalizedOrbitDist :
    let _ : MulAction PlanarDiffeo (Lp ℝ 2 (volume : Measure PlanarPt)) :=
      jacobianNormalizedL2Action
    QuasiUniformity.IsPseudometric
        (orbitDist PlanarDiffeo (E := Lp ℝ 2 (volume : Measure PlanarPt))) ∧
      IsActionInvariantSimilarity (G := PlanarDiffeo)
        (orbitDist PlanarDiffeo (E := Lp ℝ 2 (volume : Measure PlanarPt))) := by
  let _ : MulAction PlanarDiffeo (Lp ℝ 2 (volume : Measure PlanarPt)) :=
    jacobianNormalizedL2Action
  exact ⟨isPseudometric_orbitDist_of_isometry isometry_jacobianNormalizedL2,
    isActionInvariant_orbitDist⟩
end JacobianNormalization

end Papers.arxiv_2012_09743
