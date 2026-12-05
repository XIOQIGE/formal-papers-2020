module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Soltanifar, "A Generalization of the
   Hausdorff Dimension Theorem for Fractals", arXiv:2007.07991v1 (submitted 2020-07-15, updated
   2021-06-05), https://arxiv.org/abs/2007.07991, DOI: https://doi.org/10.3390/math9131546.
   Original paper copyright (c) 2020-2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IntervalMap.AffineCantorSet
public import PaperLib.MeasureTheory.Geometric.CantorGap
public import PaperLib.Topology.Dimension.SeparableCoincidence
public import PaperLib.Topology.Dimension.ZeroDimensional
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2007_07991.UniformCantor

import PaperLib.Topology.Dimension.ClosedMapDimension
import PaperLib.Topology.Dimension.SeparableCoincidenceExt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Topological Dimension, Hausdorff Dimension, and Product Formulas

Formalization of Sections 2.2, 2.3 (`Definition 2.4`–`Notation 2.6`, `Definition 2.8`), and 2.4
of Mohsen Soltanifar, *A Generalization of the Hausdorff Dimension Theorem for Fractals*
(`arXiv:2007.07991v1`).

## Main declarations

- `HasZeroInductiveDim`, `hasZeroInductiveDim_iff_zeroDimensionalSpace`: Definition 2.2
  characterization of zero small inductive dimension via finite clopen partition refinements.
- `smallInductiveDimension_mem_Icc_euclidean`, `smallInductiveDimension_mono_subset`,
  `smallInductiveDimension_affine_image_euclidean`,
  `smallInductiveDimension_iUnion_le_zero_of_isClosed`,
  `smallInductiveDimension_iUnion_le_zero_of_countable_isClosed`,
  `smallInductiveDimension_iUnion_eq_iSup_of_isClosed`,
  `smallInductiveDimension_iUnion_le_of_isClosed`,
  `smallInductiveDimension_iUnion_le_of_countable_isClosed`,
  `smallInductiveDimension_prod_le`, `smallInductiveDimension_pi_le`,
  `smallInductiveDimension_pi_set_le`, `smallInductiveDimension_euclideanBox_le`,
  `zeroDimensionalSpace_euclideanBox`, `smallInductiveDimension_uniformCantorSet`: Theorem 2.3
  properties of small inductive dimension (including general $k \in \mathbb{N}_0$ countable
  closed/$F_\sigma$ sum bounds and general finite product bounds), together with the compiling
  counterexample `not_theorem_2_3_iv_unrestricted` showing why closedness/$F_\sigma$ is required
  in Theorem 2.3(iv).
- `HasUniformCantorGapRatio`, `uniformCantorExponent`, `dimH_uniformCantorSet_of_pos`,
  `dimH_uniformCantorSet_of_zero`, `dimH_geometricUniformCantorSet_zero`,
  `dimH_geometricUniformCantorSet_pos`: Theorem 2.5 and Corollary eq. (7) for the Hausdorff
  dimension of Uniform Cantor sets.
- `linearTransformCantorSet`: Notation 2.6 linear transform $F_{r,l,s} = c \cdot C + d$.
- `IsFractal`: Definition 2.8 Mandelbrot fractal predicate $\dim_{\mathrm{ind}}(C) < \dim_H(C)$.
- `pi_iUnion_eq_iUnion_pi`: Theorem 2.9 Cartesian product distribution over unions.

## Source correspondence

- `Definition 2.2` (`main.tex:89-92`): `HasZeroInductiveDim`,
  `hasZeroInductiveDim_iff_zeroDimensionalSpace`.
- `Theorem 2.3` (`main.tex:96-104`): `smallInductiveDimension_mem_Icc_euclidean`,
  `smallInductiveDimension_mono_subset`, `smallInductiveDimension_affine_image_real`,
  `smallInductiveDimension_affine_image_euclidean`,
  `smallInductiveDimension_iUnion_le_zero_of_isClosed`,
  `smallInductiveDimension_iUnion_le_zero_of_countable_isClosed`,
  `smallInductiveDimension_iUnion_eq_iSup_of_isClosed`,
  `smallInductiveDimension_iUnion_le_of_isClosed`,
  `smallInductiveDimension_iUnion_le_of_countable_isClosed`,
  `not_theorem_2_3_iv_unrestricted`, `smallInductiveDimension_prod_le`,
  `smallInductiveDimension_pi_le`, `smallInductiveDimension_pi_set_le`,
  `smallInductiveDimension_euclideanBox_le`, `zeroDimensionalSpace_euclideanBox`,
  `smallInductiveDimension_uniformCantorSet`.
- `Definition 2.4`, eqs. `(4)`–`(5)` (`main.tex:110-122`):
  Mathlib `MeasureTheory.μH` and `dimH`.
- `Theorem 2.5`, eqs. `(6)`–`(7)` (`main.tex:125-152`):
  `dimH_uniformCantorSet_of_pos`, `dimH_uniformCantorSet_of_zero`,
  `dimH_geometricUniformCantorSet_zero`, `dimH_geometricUniformCantorSet_pos`.
- `Notation 2.6`, eq. `(8)` (`main.tex:155-162`): `linearTransformCantorSet`.
- `Definition 2.8`, eq. `(9)` (`main.tex:178-185`): `IsFractal`.
- `Theorem 2.9`, eq. `(10)` (`main.tex:190-198`): `pi_iUnion_eq_iUnion_pi`.

## Formalization Notes

- `Theorem 2.3(iv)` (`main.tex:102`) omits the hypothesis that the sets $C_i$ are closed (or
  $F_\sigma$); `not_theorem_2_3_iv_unrestricted` disproves the unrestricted statement using
  $\mathbb{Q}$ and $\mathbb{R} \setminus \mathbb{Q}$ in $\mathbb{R}^1$, while
  `smallInductiveDimension_iUnion_le_of_isClosed` and
  `smallInductiveDimension_iUnion_le_of_countable_isClosed` (and their $k = 0$ counterparts
  `smallInductiveDimension_iUnion_le_zero_of_isClosed` and
  `smallInductiveDimension_iUnion_le_zero_of_countable_isClosed`) formalize the sharp repair for
  all $k \in \mathbb{N}_0$.
-/

public section

open Filter Function MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2007_07991

/-! ### Section 2.2: Small Inductive Dimension (`Definition 2.2` and `Theorem 2.3`) -/

private theorem zeroDimensionalSpace_of_isInducing {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [ZeroDimensionalSpace Y] {f : X → Y} (hf : Topology.IsInducing f) :
    ZeroDimensionalSpace X := by
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ hV ↦ hV.isOpen) ?_
  intro x U hxU hUo
  rcases hf.isOpen_iff.mp hUo with ⟨V, hVo, rfl⟩
  obtain ⟨W, hWc, hfxW, hWV⟩ := exists_isClopen_mem_of_isOpen hVo hxU
  exact ⟨f ⁻¹' W, ⟨hWc.isClosed.preimage hf.continuous, hWc.isOpen.preimage hf.continuous⟩,
    hfxW, preimage_mono hWV⟩

/-- Definition 2.2 (`main.tex:89-92`): a subset $C \subseteq \mathbb{R}^n$ satisfies the clopen
partition refinement property when every finite open cover $\{U_i\}_{i \in I}$ of $C$ admits a
pairwise-disjoint clopen partition $\{V_j\}_{j \in J}$ of $C$ with $|J| \le |I|$ refining
$\{U_i\}_{i \in I}$. -/
def HasZeroInductiveDim {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ {ι : Type} [Fintype ι] (U : ι → Set (EuclideanSpace ℝ (Fin n))),
    (∀ i, IsOpen (U i)) → C ⊆ ⋃ i, U i →
      ∃ (κ : Type) (_ : Fintype κ) (V : κ → Set C),
        Fintype.card κ ≤ Fintype.card ι ∧
        (∀ j, IsClopen (V j)) ∧
        Pairwise (Disjoint on V) ∧
        (⋃ j, V j) = univ ∧
        ∀ j, ∃ i, (Subtype.val '' V j) ⊆ U i

/-- Definitional unfolding of `HasZeroInductiveDim`. -/
theorem hasZeroInductiveDim_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) :
    HasZeroInductiveDim C =
      ∀ {ι : Type} [Fintype ι] (U : ι → Set (EuclideanSpace ℝ (Fin n))),
        (∀ i, IsOpen (U i)) → C ⊆ ⋃ i, U i →
          ∃ (κ : Type) (_ : Fintype κ) (V : κ → Set C),
            Fintype.card κ ≤ Fintype.card ι ∧
            (∀ j, IsClopen (V j)) ∧
            Pairwise (Disjoint on V) ∧
            (⋃ j, V j) = univ ∧
            ∀ j, ∃ i, (Subtype.val '' V j) ⊆ U i := by rfl

/-- Compact zero-dimensional subsets of $\mathbb{R}^n$ satisfy `HasZeroInductiveDim`. -/
theorem hasZeroInductiveDim_of_isCompact {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsCompact C) (hz : ZeroDimensionalSpace C) : HasZeroInductiveDim C := by
  intro ι _ U hUo hUcov
  have hpt : ∀ x : C, ∃ (i : ι) (W : Set C), IsClopen W ∧ x ∈ W ∧ (Subtype.val '' W) ⊆ U i := by
    intro x
    rcases mem_iUnion.mp (hUcov x.2) with ⟨i, hxi⟩
    have hopen : IsOpen ((Subtype.val : C → EuclideanSpace ℝ (Fin n)) ⁻¹' U i) :=
      (hUo i).preimage continuous_subtype_val
    obtain ⟨W, hWc, hxW, hWU⟩ := exists_isClopen_mem_of_isOpen hopen hxi
    refine ⟨i, W, hWc, hxW, ?_⟩
    rintro _ ⟨y, hyW, rfl⟩
    exact hWU hyW
  choose idx W hWc hxW hWU using hpt
  have hcomp : IsCompact (univ : Set C) := isCompact_iff_isCompact_univ.mp hC
  obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover W (fun x ↦ (hWc x).isOpen)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hxW x⟩)
  classical
  let l : List C := s.toList
  have hl_cov : ∀ y : C, ∃ k : Fin l.length, y ∈ W (l[k]) := by
    intro y
    rcases mem_iUnion₂.mp (hs (mem_univ y)) with ⟨x, hxs, hyx⟩
    rcases List.mem_iff_get.mp (Finset.mem_toList.mpr hxs) with ⟨k, rfl⟩
    exact ⟨k, hyx⟩
  let D : Fin l.length → Set C := fun k ↦
    W (l[k]) \ ⋃ (j : Fin l.length) (_ : j.1 < k.1), W (l[j])
  have hD_clopen : ∀ k, IsClopen (D k) := by
    intro k
    refine (hWc (l[k])).diff ?_
    exact isClopen_iUnion_of_finite fun j ↦ isClopen_iUnion_of_finite fun _ ↦ hWc (l[j])
  have hD_disj : Pairwise (Disjoint on D) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hy₂.2 (mem_iUnion₂.mpr ⟨k₁, hlt, hy₁.1⟩)
    · exact hy₁.2 (mem_iUnion₂.mpr ⟨k₂, hgt, hy₂.1⟩)
  have hD_cov : ∀ y : C, ∃ k, y ∈ D k := by
    intro y
    have hex : ∃ m : ℕ, ∃ hm : m < l.length, y ∈ W (l[m]'hm) := by
      rcases hl_cov y with ⟨k, hk⟩
      exact ⟨k.1, k.2, hk⟩
    let m₀ := Nat.find hex
    obtain ⟨hm₀, hy₀⟩ := Nat.find_spec hex
    refine ⟨⟨m₀, hm₀⟩, hy₀, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro j hj hjy
    exact Nat.find_min hex hj ⟨j.2, hjy⟩
  let V : ι → Set C := fun i ↦ ⋃ (k : Fin l.length) (_ : idx (l[k]) = i), D k
  refine ⟨ι, inferInstance, V, le_rfl, ?_, ?_, ?_, ?_⟩
  · intro i
    exact isClopen_iUnion_of_finite fun k ↦ isClopen_iUnion_of_finite fun _ ↦ hD_clopen k
  · intro i₁ i₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    rcases mem_iUnion₂.mp hy₁ with ⟨k₁, hk₁, hyk₁⟩
    rcases mem_iUnion₂.mp hy₂ with ⟨k₂, hk₂, hyk₂⟩
    have keq : k₁ = k₂ := by
      by_contra hkne
      exact Set.disjoint_left.mp (hD_disj hkne) hyk₁ hyk₂
    exact hne (hk₁.symm.trans (keq ▸ hk₂))
  · ext y
    simp only [mem_iUnion, mem_univ, iff_true]
    rcases hD_cov y with ⟨k, hyk⟩
    exact ⟨idx (l[k]), mem_iUnion₂.mpr ⟨k, rfl, hyk⟩⟩
  · intro i
    refine ⟨i, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rcases mem_iUnion₂.mp hy with ⟨k, hk, hyk⟩
    exact hk ▸ hWU (l[k]) ⟨y, hyk.1, rfl⟩

/-- Any subset $C \subseteq \mathbb{R}^n$ satisfying `HasZeroInductiveDim` is zero-dimensional. -/
theorem zeroDimensionalSpace_of_hasZeroInductiveDim {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : HasZeroInductiveDim C) :
    ZeroDimensionalSpace C := by
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ hV ↦ hV.isOpen) ?_
  intro x U hxU hUo
  rcases isOpen_induced_iff.mp hUo with ⟨U₀, hU₀o, hU₀eq⟩
  have hcov : C ⊆ ⋃ b : Bool, bif b then U₀ else ({x.1}ᶜ) := by
    intro y hy
    by_cases hyx : y = x.1
    · refine mem_iUnion.mpr ⟨true, ?_⟩
      have : (⟨y, hy⟩ : C) ∈ U := hyx ▸ hxU
      rwa [← hU₀eq] at this
    · exact mem_iUnion.mpr ⟨false, mem_compl_singleton_iff.mpr hyx⟩
  obtain ⟨κ, _, V, _, hVc, _, hVcov, hVref⟩ := hC (fun b : Bool ↦ bif b then U₀ else ({x.1}ᶜ))
    (fun b ↦ by cases b <;> simp [hU₀o, isClosed_singleton.isOpen_compl]) hcov
  have hxV : x ∈ ⋃ j, V j := hVcov ▸ mem_univ x
  rcases mem_iUnion.mp hxV with ⟨j, hxj⟩
  rcases hVref j with ⟨b, hb⟩
  cases b with
  | false =>
      exfalso
      exact hb ⟨x, hxj, rfl⟩ rfl
  | true =>
      refine ⟨V j, hVc j, hxj, ?_⟩
      intro y hyj
      rw [← hU₀eq]
      exact hb ⟨y, hyj, rfl⟩

/-- Equivalence between Definition 2.2 (`HasZeroInductiveDim`) and `ZeroDimensionalSpace` on
compact subsets of $\mathbb{R}^n$. -/
theorem hasZeroInductiveDim_iff_zeroDimensionalSpace {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C) :
    HasZeroInductiveDim C ↔ ZeroDimensionalSpace C :=
  ⟨zeroDimensionalSpace_of_hasZeroInductiveDim, hasZeroInductiveDim_of_isCompact hC⟩

/-- Theorem 2.3(i) (`main.tex:99`): for any $C \subseteq \mathbb{R}^n$,
$-1 \le \dim_{\mathrm{ind}}(C) \le n$ in `WithBot ℕ∞`. -/
theorem smallInductiveDimension_mem_Icc_euclidean (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) :
    (⊥ : WithBot ℕ∞) ≤ smallInductiveDimension C ∧
      smallInductiveDimension C ≤ (n : WithBot ℕ∞) := by
  refine ⟨bot_le, ?_⟩
  calc smallInductiveDimension C
      ≤ smallInductiveDimension (EuclideanSpace ℝ (Fin n)) :=
        (Topology.IsInducing.subtypeVal).smallInductiveDimension_le
    _ = (n : WithBot ℕ∞) := smallInductiveDimension_euclideanSpace n

/-- Theorem 2.3(ii) (`main.tex:100`): monotonicity of small inductive dimension under inclusion. -/
theorem smallInductiveDimension_mono_subset {X : Type*} [TopologicalSpace X] {C₁ C₂ : Set X}
    (hsub : C₁ ⊆ C₂) : smallInductiveDimension C₁ ≤ smallInductiveDimension C₂ := by
  let f : C₁ → C₂ := fun x ↦ ⟨x.1, hsub x.2⟩
  have hf : Topology.IsInducing f :=
    { eq_induced := by
        change TopologicalSpace.induced Subtype.val _ =
          TopologicalSpace.induced f (TopologicalSpace.induced Subtype.val _)
        rw [induced_compose]
        rfl }
  exact hf.smallInductiveDimension_le

/-- Theorem 2.3(iii) (`main.tex:101`, $\mathbb{R}$): affine invariance of small inductive dimension
under $x \mapsto c x + d$ for $c \ne 0$. -/
theorem smallInductiveDimension_affine_image_real {c : ℝ} (hc : c ≠ 0) (d : ℝ) (C : Set ℝ) :
    smallInductiveDimension ((fun x ↦ c * x + d) '' C) = smallInductiveDimension C := by
  let e : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ c hc).trans (Homeomorph.addRight d)
  have himg : (fun x ↦ c * x + d) '' C = e '' C := rfl
  rw [himg]
  exact ((e.image C).smallInductiveDimension_congr).symm

/-- Theorem 2.3(iii) (`main.tex:101`, $\mathbb{R}^n$): affine invariance of small inductive
dimension under $x \mapsto c \cdot x + d$ for $c \ne 0$. -/
theorem smallInductiveDimension_affine_image_euclidean {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (d : EuclideanSpace ℝ (Fin n)) (C : Set (EuclideanSpace ℝ (Fin n))) :
    smallInductiveDimension ((fun x ↦ c • x + d) '' C) = smallInductiveDimension C := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (Homeomorph.smulOfNeZero c hc).trans (Homeomorph.addRight d)
  have himg : (fun x ↦ c • x + d) '' C = e '' C := rfl
  rw [himg]
  exact ((e.image C).smallInductiveDimension_congr).symm

/-- Repaired Theorem 2.3(iv) (`main.tex:102`, closed countable union, $k = 0$): a countable union
of closed $0$-dimensional subsets of a second-countable regular $T_1$ space has
$\dim_{\mathrm{ind}} \le 0$. -/
theorem smallInductiveDimension_iUnion_le_zero_of_isClosed {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [RegularSpace X] [T1Space X] {ι : Type*} [Countable ι]
    {C : ι → Set X} (hclosed : ∀ i, IsClosed (C i))
    (hdim : ∀ i, smallInductiveDimension (C i) ≤ 0) :
    smallInductiveDimension (⋃ i, C i) ≤ 0 := by
  rw [smallInductiveDimension_le_zero_iff_zeroDimensionalSpace]
  have hsub_closed : ∀ i, IsClosed ((Subtype.val : (⋃ j, C j) → X) ⁻¹' C i) := fun i ↦
    (hclosed i).preimage continuous_subtype_val
  have hsub_cov : (⋃ i, (Subtype.val : (⋃ j, C j) → X) ⁻¹' C i) = univ := by
    ext ⟨x, hx⟩
    simpa using hx
  have hsub_zdim : ∀ i, ZeroDimensionalSpace ((Subtype.val : (⋃ j, C j) → X) ⁻¹' C i) := by
    intro i
    have hzi : ZeroDimensionalSpace (C i) :=
      smallInductiveDimension_le_zero_iff_zeroDimensionalSpace.mp (hdim i)
    let f : ((Subtype.val : (⋃ j, C j) → X) ⁻¹' C i) → C i := fun x ↦ ⟨x.1.1, x.2⟩
    have hf : Topology.IsInducing f :=
      { eq_induced := by
          change TopologicalSpace.induced Subtype.val
            (TopologicalSpace.induced Subtype.val _) =
            TopologicalSpace.induced f (TopologicalSpace.induced Subtype.val _)
          rw [induced_compose, induced_compose]
          rfl }
    exact zeroDimensionalSpace_of_isInducing hf
  exact zeroDimensionalSpace_of_countable_isClosed_cover hsub_closed hsub_cov hsub_zdim

/-- Repaired Theorem 2.3(iv) for $F_\sigma$ families ($k = 0$): if each $C_i$ is a countable
union of closed subsets of small inductive dimension $\le 0$, then
$\dim_{\mathrm{ind}}(\bigcup_i C_i) \le 0$. -/
theorem smallInductiveDimension_iUnion_le_zero_of_countable_isClosed {X : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [RegularSpace X] [T1Space X]
    {ι : Type*} [Countable ι] {C : ι → Set X}
    (hfsigma : ∀ i, ∃ (κ : Type) (_ : Countable κ) (F : κ → Set X),
      (∀ k, IsClosed (F k)) ∧ (∀ k, smallInductiveDimension (F k) ≤ 0) ∧ C i = ⋃ k, F k) :
    smallInductiveDimension (⋃ i, C i) ≤ 0 := by
  choose κ _ F hF_closed hF_dim hC_eq using hfsigma
  have hunion : (⋃ i, C i) = ⋃ p : Σ i, κ i, F p.1 p.2 := by
    ext x
    simp [hC_eq]
  rw [hunion]
  exact smallInductiveDimension_iUnion_le_zero_of_isClosed
    (fun p ↦ hF_closed p.1 p.2) (fun p ↦ hF_dim p.1 p.2)

private lemma secondCountable_of_separable_metrizable (X : Type*) [TopologicalSpace X]
    [MetrizableSpace X] [SeparableSpace X] : SecondCountableTopology X := by
  let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  exact UniformSpace.secondCountable_of_separable X

/-- Repaired Theorem 2.3(iv) (`main.tex:102`, countable closed sum theorem): for any countable
family $\{C_i\}_{i \in I}$ of closed subsets of a separable metrizable space $X$ (in particular
$X = \mathbb{R}^n$), $\dim_{\mathrm{ind}}(\bigcup_{i \in I} C_i) = \sup_{i \in I}
\dim_{\mathrm{ind}}(C_i)$. -/
theorem smallInductiveDimension_iUnion_eq_iSup_of_isClosed {X : Type*} [TopologicalSpace X]
    [MetrizableSpace X] [SeparableSpace X] {ι : Type*} [Countable ι] {C : ι → Set X}
    (hclosed : ∀ i, IsClosed (C i)) :
    smallInductiveDimension (⋃ i, C i) = ⨆ i, smallInductiveDimension (C i) := by
  have : SecondCountableTopology X := secondCountable_of_separable_metrizable X
  let F : ι → Set (⋃ j, C j) := fun i ↦ (Subtype.val : (⋃ j, C j) → X) ⁻¹' C i
  have hF_closed : ∀ i, IsClosed (F i) := fun i ↦ (hclosed i).preimage continuous_subtype_val
  have hF_cov : ⋃ i, F i = univ := by
    ext ⟨x, hx⟩
    simpa [F] using hx
  rw [Topology.smallInductiveDimension_eq_iSup_of_countable_isClosed_cover hF_closed hF_cov]
  refine iSup_congr fun i ↦ ?_
  exact (Set.subtypePreimageHomeomorph (subset_iUnion C i)).smallInductiveDimension_congr

/-- Repaired Theorem 2.3(iv) (`main.tex:102`, closed countable union, $k \in \mathbb{N}_0$):
a countable union of closed subsets of a separable metrizable space $X$ (such as $\mathbb{R}^n$)
with $\dim_{\mathrm{ind}}(C_i) \le k$ satisfies $\dim_{\mathrm{ind}}(\bigcup_i C_i) \le k$. -/
theorem smallInductiveDimension_iUnion_le_of_isClosed {X : Type*} [TopologicalSpace X]
    [MetrizableSpace X] [SeparableSpace X] {ι : Type*} [Countable ι] {C : ι → Set X} {k : ℕ}
    (hclosed : ∀ i, IsClosed (C i))
    (hdim : ∀ i, smallInductiveDimension (C i) ≤ (k : WithBot ℕ∞)) :
    smallInductiveDimension (⋃ i, C i) ≤ (k : WithBot ℕ∞) := by
  rw [smallInductiveDimension_iUnion_eq_iSup_of_isClosed hclosed]
  exact iSup_le hdim

/-- Repaired Theorem 2.3(iv) (`main.tex:102`, $F_\sigma$ countable union for general $k \in
\mathbb{N}_0$): if each $C_i$ is a countable union of closed subsets of small inductive dimension
$\le k$ in a separable metrizable space $X$, then $\dim_{\mathrm{ind}}(\bigcup_i C_i) \le k$. -/
theorem smallInductiveDimension_iUnion_le_of_countable_isClosed {X : Type*} [TopologicalSpace X]
    [MetrizableSpace X] [SeparableSpace X] {ι : Type*} [Countable ι] {C : ι → Set X} {k : ℕ}
    (hfsigma : ∀ i, ∃ (κ : Type) (_ : Countable κ) (F : κ → Set X),
      (∀ m, IsClosed (F m)) ∧
      (∀ m, smallInductiveDimension (F m) ≤ (k : WithBot ℕ∞)) ∧
      C i = ⋃ m, F m) :
    smallInductiveDimension (⋃ i, C i) ≤ (k : WithBot ℕ∞) := by
  choose κ _ F hF_closed hF_dim hC_eq using hfsigma
  have hunion : (⋃ i, C i) = ⋃ p : Σ i, κ i, F p.1 p.2 := by
    ext x
    simp [hC_eq]
  rw [hunion]
  exact smallInductiveDimension_iUnion_le_of_isClosed
    (fun p ↦ hF_closed p.1 p.2) (fun p ↦ hF_dim p.1 p.2)

/-- Counterexample showing why unrestricted Theorem 2.3(iv) (`main.tex:102`) fails: without
assuming the sets $C_i$ are closed (or $F_\sigma$), $\mathbb{Q}$ and $\mathbb{R} \setminus
\mathbb{Q}$ in $\mathbb{R}$ both satisfy $\dim_{\mathrm{ind}} = 0$, yet their union $\mathbb{R}$
has $\dim_{\mathrm{ind}}(\mathbb{R}) = 1 > 0$. -/
theorem not_theorem_2_3_iv_unrestricted :
    ∃ C : Fin 2 → Set ℝ,
      (∀ i, smallInductiveDimension (C i) = 0) ∧
      (0 : WithBot ℕ∞) < smallInductiveDimension (⋃ i, C i) := by
  let Qset : Set ℝ := range ((↑) : ℚ → ℝ)
  have huncount_Ioo : ∀ {u v : ℝ}, u < v → ¬ (Ioo u v).Countable := by
    intro u v huv hc
    have h0 : volume (Ioo u v) = 0 := hc.measure_zero volume
    rw [Real.volume_Ioo] at h0
    simp at h0
    linarith
  refine ⟨![Qset, Qsetᶜ], ?_, ?_⟩
  · intro i
    fin_cases i
    · have hzq : ZeroDimensionalSpace Qset := by
        rw [Metric.zeroDimensionalSpace_iff_forall_pos_exists_isClopen_dist_le]
        intro x ε hε
        have huncount_r := huncount_Ioo (show x.1 < x.1 + ε / 2 by linarith)
        have huncount_l := huncount_Ioo (show x.1 - ε / 2 < x.1 by linarith)
        have hne_r : (Ioo x.1 (x.1 + ε / 2) \ Qset).Nonempty := by
          by_contra hemp
          rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
          exact huncount_r ((countable_range _).mono hemp)
        have hne_l : (Ioo (x.1 - ε / 2) x.1 \ Qset).Nonempty := by
          by_contra hemp
          rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
          exact huncount_l ((countable_range _).mono hemp)
        rcases hne_r with ⟨b, hbI, hbQ⟩
        rcases hne_l with ⟨a, haI, haQ⟩
        have heq : (Subtype.val : Qset → ℝ) ⁻¹' Ioo a b = (Subtype.val : Qset → ℝ) ⁻¹' Icc a b := by
          ext ⟨y, hy⟩
          simp only [mem_preimage, mem_Ioo, mem_Icc]
          refine ⟨fun h ↦ ⟨le_of_lt h.1, le_of_lt h.2⟩, fun h ↦ ⟨?_, ?_⟩⟩
          · exact lt_of_le_of_ne h.1 fun heq ↦ haQ (heq ▸ hy)
          · exact lt_of_le_of_ne h.2 fun heq ↦ hbQ (heq.symm ▸ hy)
        refine ⟨(Subtype.val : Qset → ℝ) ⁻¹' Ioo a b,
          ⟨heq ▸ isClosed_Icc.preimage continuous_subtype_val,
            isOpen_Ioo.preimage continuous_subtype_val⟩,
          ⟨haI.2, hbI.1⟩, fun y hy z hz ↦ ?_⟩
        change |y.1 - z.1| ≤ ε
        rw [abs_le]
        constructor <;> linarith [hy.1, hy.2, hz.1, hz.2, haI.1, hbI.2]
      exact smallInductiveDimension_eq_zero_of_zeroDimensionalSpace (X := Qset)
    · have hzqc : ZeroDimensionalSpace (Qsetᶜ : Set ℝ) := by
        have hz1 := zeroDimensionalSpace_rationalCoordStratum 1 0
        let f : (Qsetᶜ : Set ℝ) → rationalCoordStratum 1 0 := fun x ↦
          ⟨EuclideanSpace.single 0 x.1, by
            rw [mem_rationalCoordStratum_iff]
            have hemp : {j : Fin 1 | (EuclideanSpace.single 0 x.1 : EuclideanSpace ℝ (Fin 1)) j ∈
                range ((↑) : ℚ → ℝ)} = ∅ := by
              ext j; fin_cases j
              simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
              exact x.2
            rw [hemp, Set.ncard_empty]⟩
        have hf : Topology.IsInducing f := by
          refine Topology.isInducing_iff_nhds.mpr fun x ↦ ?_
          rw [nhds_induced, nhds_subtype_eq_comap, Filter.comap_comap,
            show (Subtype.val ∘ f : (Qsetᶜ : Set ℝ) → EuclideanSpace ℝ (Fin 1)) =
              (fun y : ℝ ↦ (EuclideanSpace.single 0 y : EuclideanSpace ℝ (Fin 1))) ∘
                Subtype.val from rfl,
            ← Filter.comap_comap]
          congr 1
          have hlin : (fun y : ℝ ↦ (EuclideanSpace.single 0 y : EuclideanSpace ℝ (Fin 1))) =
              ⇑((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.toHomeomorph.trans
                (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.symm) := by
            ext y j; fin_cases j; simp
          have hind : Topology.IsInducing
              (fun y : ℝ ↦ (EuclideanSpace.single 0 y : EuclideanSpace ℝ (Fin 1))) := by
            rw [hlin]
            exact Homeomorph.isInducing _
          exact Topology.isInducing_iff_nhds.mp hind x.1
        exact zeroDimensionalSpace_of_isInducing hf
      have hne_qc : Nonempty (Qsetᶜ : Set ℝ) := by
        have hne0 : (Ioo (0 : ℝ) 1 \ Qset).Nonempty := by
          by_contra hemp
          rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
          exact huncount_Ioo zero_lt_one ((countable_range _).mono hemp)
        rcases hne0 with ⟨w, _, hwQ⟩
        exact ⟨⟨w, hwQ⟩⟩
      exact smallInductiveDimension_eq_zero_of_zeroDimensionalSpace (X := (Qsetᶜ : Set ℝ))
  · have huniv : (⋃ i : Fin 2, (![Qset, Qsetᶜ] : Fin 2 → Set ℝ) i) = univ := by
      ext x
      simp [Fin.exists_fin_two, em]
    rw [huniv]
    have htop : smallInductiveDimension (univ : Set ℝ) = smallInductiveDimension ℝ :=
      (Homeomorph.Set.univ ℝ).smallInductiveDimension_congr
    rw [htop]
    have h1 : smallInductiveDimension ℝ = 1 := by
      have h1' := smallInductiveDimension_euclideanSpace 1
      have he : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
        (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.toHomeomorph.trans
          (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.symm
      rw [he.smallInductiveDimension_congr, h1']
      rfl
    rw [h1]
    exact WithBot.coe_lt_coe.mpr (by norm_num)

/-- Theorem 2.3(v) (`main.tex:103`, $0$-dimensional finite products): any finite product of
zero-dimensional subsets of $\mathbb{R}$ is zero-dimensional in $\mathbb{R}^n$. -/
theorem zeroDimensionalSpace_euclideanBox {n : ℕ} (C : Fin n → Set ℝ)
    (hz : ∀ j, ZeroDimensionalSpace (C j)) :
    ZeroDimensionalSpace {x : EuclideanSpace ℝ (Fin n) | ∀ j, x j ∈ C j} := by
  let e : {x : EuclideanSpace ℝ (Fin n) | ∀ j, x j ∈ C j} ≃ₜ (∀ j : Fin n, C j) :=
    { toFun := fun x j ↦ ⟨x.1 j, x.2 j⟩
      invFun := fun f ↦ ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm (fun j ↦ (f j).1),
        fun j ↦ (f j).2⟩
      left_inv := fun x ↦ by
        ext j; rfl
      right_inv := fun f ↦ by
        ext j; rfl
      continuous_toFun := continuous_pi fun j ↦
        ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := Continuous.subtype_mk
        ((EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.symm.continuous.comp
          (continuous_pi fun j ↦ continuous_subtype_val.comp (continuous_apply j))) _ }
  have : ∀ j, ZeroDimensionalSpace (C j) := hz
  exact zeroDimensionalSpace_of_isInducing e.isInducing

/-- Theorem 2.3(v) (`main.tex:103`, binary product bound): for any separable metrizable spaces
$X$ and $Y$, $\dim_{\mathrm{ind}}(X \times Y) \le \dim_{\mathrm{ind}}(X) +
\dim_{\mathrm{ind}}(Y)$. -/
theorem smallInductiveDimension_prod_le
    (X Y : Type*) [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X]
    [TopologicalSpace Y] [MetrizableSpace Y] [SeparableSpace Y] :
    smallInductiveDimension (X × Y) ≤ smallInductiveDimension X + smallInductiveDimension Y := by
  by_cases hX : IsEmpty X
  · have : IsEmpty (X × Y) := ⟨fun p ↦ hX.false p.1⟩
    rw [smallInductiveDimension_of_isEmpty]
    exact bot_le
  by_cases hY : IsEmpty Y
  · have : IsEmpty (X × Y) := ⟨fun p ↦ hY.false p.2⟩
    rw [smallInductiveDimension_of_isEmpty]
    exact bot_le
  rw [not_isEmpty_iff] at hX hY
  cases hdx : smallInductiveDimension X using WithBot.recBotCoe with
  | bot => exact False.elim ((smallInductiveDimension_eq_bot.mp hdx).false hX.some)
  | coe a =>
    cases hdy : smallInductiveDimension Y using WithBot.recBotCoe with
    | bot => exact False.elim ((smallInductiveDimension_eq_bot.mp hdy).false hY.some)
    | coe b =>
      cases a using WithTop.recTopCoe with
      | top =>
        change (smallInductiveDimension (X × Y)) ≤ ((⊤ : ℕ∞) : WithBot ℕ∞) + (b : WithBot ℕ∞)
        rw [← WithBot.coe_add, top_add]
        exact le_top
      | coe m =>
        cases b using WithTop.recTopCoe with
        | top =>
          change smallInductiveDimension (X × Y) ≤
            (((m : ℕ) : ℕ∞) : WithBot ℕ∞) + ((⊤ : ℕ∞) : WithBot ℕ∞)
          rw [← WithBot.coe_add, add_top]
          exact le_top
        | coe k =>
          have hm : HasCoveringDimLE X m :=
            hasCoveringDimLE_iff_hasSmallInductiveDimensionLE.mpr
              (smallInductiveDimension_le_iff.mp hdx.le)
          have hk : HasCoveringDimLE Y k :=
            hasCoveringDimLE_iff_hasSmallInductiveDimensionLE.mpr
              (smallInductiveDimension_le_iff.mp hdy.le)
          have hprod : HasSmallInductiveDimensionLE (X × Y) (m + k) :=
            hasCoveringDimLE_iff_hasSmallInductiveDimensionLE.mp (hm.prod_of_metrizable hk)
          refine (smallInductiveDimension_le_iff.mpr hprod).trans_eq ?_
          change (((m + k : ℕ) : ℕ∞) : WithBot ℕ∞) =
            (((m : ℕ) : ℕ∞) : WithBot ℕ∞) + (((k : ℕ) : ℕ∞) : WithBot ℕ∞)
          rw [Nat.cast_add, WithBot.coe_add]

private def piFinSuccHomeomorph {k : ℕ} (Z : Fin (k + 1) → Type*)
    [∀ i, TopologicalSpace (Z i)] :
    (∀ i, Z i) ≃ₜ Z 0 × (∀ i : Fin k, Z i.succ) where
  toFun f := (f 0, fun i ↦ f i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv f := by
    ext i
    refine Fin.cases rfl (fun _ ↦ rfl) i
  right_inv p := by
    ext <;> rfl
  continuous_toFun :=
    (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ)
  continuous_invFun := continuous_pi fun i ↦ by
    induction i using Fin.cases with
    | zero => exact continuous_fst
    | succ j => exact (continuous_apply j).comp continuous_snd

private theorem smallInductiveDimension_pi_fin_le :
    ∀ (k : ℕ) (Z : Fin k → Type*) [∀ i, TopologicalSpace (Z i)]
      [∀ i, MetrizableSpace (Z i)] [∀ i, SeparableSpace (Z i)],
      smallInductiveDimension (∀ i, Z i) ≤ ∑ i, smallInductiveDimension (Z i)
  | 0, Z, _, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact smallInductiveDimension_le_zero_iff_zeroDimensionalSpace.mpr inferInstance
  | k + 1, Z, _, _, _ => by
      have : ∀ i : Fin (k + 1), SecondCountableTopology (Z i) :=
        fun i ↦ secondCountable_of_separable_metrizable (Z i)
      have : SecondCountableTopology (∀ i : Fin k, Z i.succ) := inferInstance
      have e := piFinSuccHomeomorph Z
      calc smallInductiveDimension (∀ i, Z i)
          = smallInductiveDimension (Z 0 × (∀ i : Fin k, Z i.succ)) :=
            e.smallInductiveDimension_congr
        _ ≤ smallInductiveDimension (Z 0) + smallInductiveDimension (∀ i : Fin k, Z i.succ) :=
            smallInductiveDimension_prod_le (Z 0) (∀ i : Fin k, Z i.succ)
        _ ≤ smallInductiveDimension (Z 0) + ∑ i : Fin k, smallInductiveDimension (Z i.succ) :=
            add_le_add_right (smallInductiveDimension_pi_fin_le k (fun i ↦ Z i.succ)) _
        _ = ∑ i : Fin (k + 1), smallInductiveDimension (Z i) :=
            (Fin.sum_univ_succ (fun i ↦ smallInductiveDimension (Z i))).symm

/-- Theorem 2.3(v) (`main.tex:103`, general finite product bound): for any finite family
$\{Z_i\}_{i \in \iota}$ of separable metrizable spaces,
$\dim_{\mathrm{ind}}(\prod_{i \in \iota} Z_i) \le \sum_{i \in \iota} \dim_{\mathrm{ind}}(Z_i)$. -/
theorem smallInductiveDimension_pi_le {ι : Type*} [Fintype ι] (Z : ι → Type*)
    [∀ i, TopologicalSpace (Z i)] [∀ i, MetrizableSpace (Z i)] [∀ i, SeparableSpace (Z i)] :
    smallInductiveDimension (∀ i, Z i) ≤ ∑ i : ι, smallInductiveDimension (Z i) := by
  let σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let e : (∀ i : ι, Z i) ≃ₜ (∀ j : Fin (Fintype.card ι), Z (σ j)) :=
    (Homeomorph.piCongrLeft σ).symm
  calc smallInductiveDimension (∀ i, Z i)
      = smallInductiveDimension (∀ j : Fin (Fintype.card ι), Z (σ j)) :=
        e.smallInductiveDimension_congr
    _ ≤ ∑ j : Fin (Fintype.card ι), smallInductiveDimension (Z (σ j)) :=
        smallInductiveDimension_pi_fin_le (Fintype.card ι) (fun j ↦ Z (σ j))
    _ = ∑ i : ι, smallInductiveDimension (Z i) :=
        Fintype.sum_equiv σ _ _ fun _ ↦ rfl

/-- Theorem 2.3(v) (`main.tex:103`, finite product of subsets of a separable metrizable space,
e.g. $\mathbb{R}^n$): for any finite index type $\iota$ and subsets $C_i \subseteq X$,
$\dim_{\mathrm{ind}}(\prod_{i \in \iota} C_i) \le \sum_{i \in \iota} \dim_{\mathrm{ind}}(C_i)$. -/
theorem smallInductiveDimension_pi_set_le {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
    [SeparableSpace X] {ι : Type*} [Fintype ι] (C : ι → Set X) :
    smallInductiveDimension (Set.univ.pi C) ≤ ∑ i : ι, smallInductiveDimension (C i) := by
  have : SecondCountableTopology X := secondCountable_of_separable_metrizable X
  let e : ↥(Set.univ.pi C) ≃ₜ (∀ i : ι, C i) :=
    { toFun := fun x i ↦ ⟨x.1 i, x.2 i (mem_univ i)⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).1, fun i _ ↦ (f i).2⟩
      left_inv := fun x ↦ by ext i; rfl
      right_inv := fun f ↦ by ext i; rfl
      continuous_toFun := continuous_pi fun i ↦
        ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := Continuous.subtype_mk
        (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)) _ }
  rw [e.smallInductiveDimension_congr]
  exact smallInductiveDimension_pi_le fun i ↦ C i

/-- Theorem 2.3(v) (`main.tex:103`, finite products in $\mathbb{R}^n$): for any family
$C_0, \dots, C_{n-1} \subseteq \mathbb{R}$,
$\dim_{\mathrm{ind}}(\{x \in \mathbb{R}^n \mid \forall j, x_j \in C_j\}) \le
\sum_{j=0}^{n-1} \dim_{\mathrm{ind}}(C_j)$. -/
theorem smallInductiveDimension_euclideanBox_le {n : ℕ} (C : Fin n → Set ℝ) :
    smallInductiveDimension {x : EuclideanSpace ℝ (Fin n) | ∀ j, x j ∈ C j} ≤
      ∑ j : Fin n, smallInductiveDimension (C j) := by
  let e : {x : EuclideanSpace ℝ (Fin n) | ∀ j, x j ∈ C j} ≃ₜ (∀ j : Fin n, C j) :=
    { toFun := fun x j ↦ ⟨x.1 j, x.2 j⟩
      invFun := fun f ↦ ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm (fun j ↦ (f j).1),
        fun j ↦ (f j).2⟩
      left_inv := fun x ↦ by ext j; rfl
      right_inv := fun f ↦ by ext j; rfl
      continuous_toFun := continuous_pi fun j ↦
        ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := Continuous.subtype_mk
        ((EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.symm.continuous.comp
          (continuous_pi fun j ↦ continuous_subtype_val.comp (continuous_apply j))) _ }
  rw [e.smallInductiveDimension_congr]
  exact smallInductiveDimension_pi_le fun j ↦ C j

/-- Corollary of Theorem 2.3: every Uniform Cantor set $C_{\{\beta_n\}_n}(s, l)$ has small
inductive dimension $0$. -/
theorem smallInductiveDimension_uniformCantorSet {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l)
    {s : ℕ} (hs : 1 ≤ s) :
    smallInductiveDimension (uniformCantorSet β s) = 0 := by
  have : Nonempty (uniformCantorSet β s) := (nonempty_uniformCantorSet hβ hs).to_subtype
  have : ZeroDimensionalSpace (uniformCantorSet β s) :=
    zeroDimensionalSpace_uniformCantorSet hβ hs
  exact smallInductiveDimension_eq_zero_of_zeroDimensionalSpace (X := uniformCantorSet β s)

/-! ### Section 2.3: Hausdorff Dimension (`Theorem 2.5`, `Notation 2.6`, `Definition 2.8`) -/

/-- Non-degeneracy gap-ratio condition
$\inf_{n \ge 1} \frac{\beta_n}{1 - \sum_{k=1}^{n-1} \beta_k} > 0$
in Theorem 2.5 (`main.tex:133`). -/
def HasUniformCantorGapRatio (β : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c ≤ β (n + 1) / removingRem β n

/-- Extended-real Hausdorff dimension formula
$\frac{\log(s + 1)}{\log(s + 1) + \limsup_{n \to \infty} (-\frac{\log \beta_{n+1}}{n})}$
in Theorem 2.5 (`main.tex:132`). -/
noncomputable def uniformCantorExponent (β : ℕ → ℝ) (s : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.log (s + 1 : ℝ)) /
    (ENNReal.ofReal (Real.log (s + 1 : ℝ)) +
      Filter.limsup (fun n : ℕ ↦
        ENNReal.ofReal (-Real.log (β (n + 2)) / ((n + 1 : ℕ) : ℝ))) atTop)

/-- Theorem 2.5 (`main.tex:125-138`, eq. `(6)`, positive measure case $0 < l < 1$):
$\dim_H(C_{\{\beta_n\}_n}(s, l)) = 1$. -/
theorem dimH_uniformCantorSet_of_pos {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) (hl : 0 < l)
    {s : ℕ} (hs : 1 ≤ s) :
    dimH (uniformCantorSet β s) = 1 := by
  apply Dynamics.dimH_eq_one_of_volume_ne_zero
  rw [volume_uniformCantorSet hβ hs]
  exact (ENNReal.ofReal_pos.mpr hl).ne'

/-- Theorem 2.5 (`main.tex:125-138`, eq. `(6)`, zero measure case $l = 0$):
$\dim_H(C_{\{\beta_n\}_n}(s, 0)) =
\frac{\log(s + 1)}{\log(s + 1) + \limsup_{n \to \infty} (-\frac{\log \beta_{n+1}}{n})}$
whenever $\inf_{n \ge 1} \frac{\beta_n}{1 - \sum_{k=1}^{n-1} \beta_k} > 0$. -/
theorem dimH_uniformCantorSet_of_zero {β : ℕ → ℝ} (hβ : IsRemovingSeq β 0)
    (hgap : HasUniformCantorGapRatio β) {s : ℕ} (hs : 1 ≤ s) :
    dimH (uniformCantorSet β s) = uniformCantorExponent β s := by
  have hβ_pos : ∀ n : ℕ, 0 < β (n + 1) := (isRemovingSeq_iff.mp hβ).1
  have hβ0 : IsRemovingSeq β 0 := hβ
  have hs1 : (1 : ℝ) < s + 1 := by
    have : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
    linarith
  have hs1_pos : (0 : ℝ) < s + 1 := by positivity
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  set L : ℝ := Real.log (s + 1 : ℝ)
  have hL_pos : 0 < L := Real.log_pos hs1
  have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  rcases hgap with ⟨c, hc_pos, hc_le⟩
  have hc_mul : ∀ k : ℕ, c * removingRem β k ≤ β (k + 1) := fun k ↦
    (le_div_iff₀ (removingRem_pos hβ0 k)).mp (hc_le k)
  have hβ_lt_rem : ∀ k : ℕ, β (k + 1) < removingRem β k := by
    intro k
    have hpos1 : 0 < removingRem β (k + 1) := removingRem_pos hβ0 (k + 1)
    rw [removingRem_succ] at hpos1
    linarith
  have hc_lt_one : c < 1 := by
    have h0 := lt_of_le_of_lt (hc_mul 0) (hβ_lt_rem 0)
    simpa using h0
  have hneglog_c_pos : 0 < -Real.log c := neg_pos.mpr (Real.log_neg hc_pos hc_lt_one)
  let a : ℕ → ℝ := fun n ↦ -Real.log (β (n + 2)) / ((n + 1 : ℕ) : ℝ)
  let a' : ℕ → ℝ := fun n ↦ -Real.log (removingRem β (n + 1)) / ((n + 1 : ℕ) : ℝ)
  have ha'_nonneg : ∀ n : ℕ, 0 ≤ a' n := by
    intro n
    have hlog_le : Real.log (removingRem β (n + 1)) ≤ 0 :=
      Real.log_nonpos (le_of_lt (removingRem_pos hβ0 (n + 1))) (removingRem_le_one hβ0 (n + 1))
    exact div_nonneg (neg_nonneg.mpr hlog_le) (Nat.cast_nonneg _)
  have ha'_lt_a : ∀ n : ℕ, a' n < a n := by
    intro n
    have hlog_lt := Real.log_lt_log (hβ_pos (n + 1)) (hβ_lt_rem (n + 1))
    exact div_lt_div_of_pos_right (neg_lt_neg hlog_lt) (Nat.cast_pos.mpr (Nat.succ_pos n))
  have ha_le_a' : ∀ n : ℕ, a n ≤ a' n + (-Real.log c) / ((n + 1 : ℕ) : ℝ) := by
    intro n
    have hrem1 := removingRem_pos hβ0 (n + 1)
    have hlog_le := Real.log_le_log (mul_pos hc_pos hrem1) (hc_mul (n + 1))
    rw [Real.log_mul (ne_of_gt hc_pos) (ne_of_gt hrem1)] at hlog_le
    have hneg : -Real.log (β (n + 2)) ≤ -Real.log (removingRem β (n + 1)) + (-Real.log c) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hneg (Nat.cast_nonneg (n + 1))
    rwa [add_div] at hdiv
  have hstep_rpow : ∀ (n : ℕ) (d₀ : ℝ), 0 < d₀ → L / d₀ - L ≤ a' n →
      ((s + 1 : ℝ) ^ (n + 1)) * (cantorStepLen β s (n + 1)) ^ d₀ ≤ 1 := by
    intro n d₀ hd₀ ha'_ge
    have hrem1 := removingRem_pos hβ0 (n + 1)
    have hstep1 := cantorStepLen_pos hβ0 s (n + 1)
    have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hlog_step : Real.log (cantorStepLen β s (n + 1)) =
        -((n + 1 : ℕ) : ℝ) * (a' n + L) := by
      rw [cantorStepLen_def, Real.log_div (ne_of_gt hrem1) (by positivity), Real.log_pow]
      dsimp [a', L]
      field_simp [ne_of_gt hN]
      ring
    have hprod_eq : ((s + 1 : ℝ) ^ (n + 1)) * (cantorStepLen β s (n + 1)) ^ d₀ =
        Real.exp (((n + 1 : ℕ) : ℝ) * (L - d₀ * (a' n + L))) := by
      rw [Real.rpow_def_of_pos hstep1, hlog_step, ← Real.exp_log (pow_pos hs1_pos (n + 1)),
        ← Real.exp_add, Real.log_pow]
      congr 1
      dsimp [L]
      ring
    rw [hprod_eq, Real.exp_le_one_iff]
    have hmul : L ≤ d₀ * (a' n + L) := by
      have := (mul_le_mul_iff_of_pos_left hd₀).mpr ha'_ge
      rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hd₀)] at this
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hN) (sub_nonpos.mpr hmul)
  set A : ℝ≥0∞ := Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (a n)) atTop
  set E : ℝ≥0∞ := uniformCantorExponent β s
  apply le_antisymm
  · -- Upper bound: `dimH (uniformCantorSet β s) ≤ E`
    refine le_of_forall_gt_imp_ge_of_dense fun d hEd ↦ ?_
    have hdim_le_one : dimH (uniformCantorSet β s) ≤ 1 := by
      calc dimH (uniformCantorSet β s)
          ≤ dimH (univ : Set ℝ) := dimH_mono (subset_univ _)
        _ = 1 := by rw [Real.dimH_univ_eq_finrank]; simp
    rcases le_or_gt (1 : ℝ≥0∞) d with hd1 | hd1
    · exact hdim_le_one.trans hd1
    · obtain ⟨d', hEd', hd'd⟩ := exists_between hEd
      have hd'_lt_one : d' < 1 := lt_trans hd'd hd1
      have hd'_pos : 0 < d' := lt_of_le_of_lt zero_le hEd'
      have hd'_ne_top : d' ≠ ⊤ := (lt_trans hd'_lt_one ENNReal.one_lt_top).ne
      have hd_ne_top : d ≠ ⊤ := (lt_trans hd1 ENNReal.one_lt_top).ne
      set d₀ : ℝ := d'.toReal
      set d₁ : ℝ := d.toReal
      have hd₀_pos : 0 < d₀ := ENNReal.toReal_pos hd'_pos.ne' hd'_ne_top
      have hd'_eq : ENNReal.ofReal d₀ = d' := ENNReal.ofReal_toReal hd'_ne_top
      have hd_eq : ENNReal.ofReal d₁ = d := ENNReal.ofReal_toReal hd_ne_top
      have hd₁_gt : d₀ < d₁ := (ENNReal.toReal_lt_toReal hd'_ne_top hd_ne_top).mpr hd'd
      have hd₁_pos : 0 < d₁ := lt_trans hd₀_pos hd₁_gt
      have hdiff0 : 0 < L / d₀ - L := by
        rw [sub_pos, lt_div_iff₀ hd₀_pos]
        have hd₀_lt_one : d₀ < 1 := by
          rw [← hd'_eq, ← ENNReal.ofReal_one] at hd'_lt_one
          exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hd'_lt_one
        nlinarith
      have hA_gt : ENNReal.ofReal (L / d₀ - L) < A := by
        by_contra hA_le
        push Not at hA_le
        have hden_le : ENNReal.ofReal L + A ≤ ENNReal.ofReal (L / d₀) := by
          calc ENNReal.ofReal L + A
              ≤ ENNReal.ofReal L + ENNReal.ofReal (L / d₀ - L) :=
                add_le_add_right hA_le (ENNReal.ofReal L)
            _ = ENNReal.ofReal (L + (L / d₀ - L)) :=
                (ENNReal.ofReal_add (le_of_lt hL_pos) (le_of_lt hdiff0)).symm
            _ = ENNReal.ofReal (L / d₀) := by ring_nf
        have hE_ge : d' ≤ E := by
          have hdiv_eq : d' = ENNReal.ofReal L / ENNReal.ofReal (L / d₀) := by
            rw [← hd'_eq, ← ENNReal.ofReal_div_of_pos (div_pos hL_pos hd₀_pos)]
            congr 1
            field_simp [hL_ne, ne_of_gt hd₀_pos]
          rw [hdiv_eq]
          exact ENNReal.div_le_div_left hden_le (ENNReal.ofReal L)
        exact not_le_of_gt hEd' hE_ge
      have hgap_d : L / d₁ - L < L / d₀ - L :=
        sub_lt_sub_right (div_lt_div_of_pos_left hL_pos hd₀_pos hd₁_gt) L
      have hfreq_a : ∃ᶠ n : ℕ in atTop, L / d₀ - L < a n := by
        have hfreq_enn := Filter.frequently_lt_of_lt_limsup
          (isCoboundedUnder_le_of_le atTop fun _ ↦ zero_le) hA_gt
        refine hfreq_enn.mono fun n hn ↦ ?_
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_lt hdiff0)).mp hn
      have hev_err : ∀ᶠ n : ℕ in atTop,
          (-Real.log c) / ((n + 1 : ℕ) : ℝ) < (L / d₀ - L) - (L / d₁ - L) := by
        have htend0 : Tendsto (fun n : ℕ ↦ (-Real.log c) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        exact htend0.eventually (gt_mem_nhds (sub_pos.mpr hgap_d))
      have hfreq_a' : ∃ᶠ n : ℕ in atTop, L / d₁ - L < a' n := by
        refine (hfreq_a.and_eventually hev_err).mono fun n ⟨ha_n, herr_n⟩ ↦ ?_
        have hle := ha_le_a' n
        linarith
      have hex_sub : ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ L / d₁ - L < a' n :=
        Filter.frequently_atTop.mp hfreq_a'
      let φ : ℕ → ℕ := fun m ↦ Classical.choose (hex_sub m)
      have hφ_ge : ∀ m : ℕ, m ≤ φ m := fun m ↦ (Classical.choose_spec (hex_sub m)).1
      have hφ_a' : ∀ m : ℕ, L / d₁ - L < a' (φ m) := fun m ↦ (Classical.choose_spec (hex_sub m)).2
      have hdim_d₁ : dimH (uniformCantorSet β s) ≤ d := by
        rw [← hd_eq]
        refine Dynamics.dimH_le_of_forall_ediam_le_tsum (le_of_lt hd₁_pos)
          (r := fun m : ℕ ↦ ENNReal.ofReal (cantorStepLen β s (φ m + 1)))
          (hr := ?_)
          (t := fun m (w : Fin (φ m + 1) → Fin (s + 1)) ↦ cantorInterval β s (φ m + 1) w)
          (M := 1) ENNReal.one_ne_top
          (ht := fun m w ↦ by
            rw [cantorInterval_def, Real.ediam_Icc, add_sub_cancel_left])
          (hcov := fun m x hx ↦
            mem_iUnion.mpr (mem_uniformCantorStage_iff.mp
              (mem_uniformCantorSet_iff.mp hx (φ m + 1))))
          (hsum := fun m ↦ by
            simp only [cantorInterval_def, Real.ediam_Icc, add_sub_cancel_left, tsum_fintype,
              Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
            rw [← ENNReal.ofReal_natCast,
              ENNReal.ofReal_rpow_of_pos (cantorStepLen_pos hβ0 s (φ m + 1)),
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow, Nat.cast_add, Nat.cast_one,
              ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal
              (hstep_rpow (φ m) d₁ hd₁_pos (le_of_lt (hφ_a' m))))
        have hstep_tend : Tendsto (fun m : ℕ ↦ cantorStepLen β s (φ m + 1)) atTop (𝓝 0) := by
          have hg : Tendsto (fun m : ℕ ↦ ((s + 1 : ℝ) ^ (m + 1))⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              ((tendsto_pow_atTop_atTop_of_one_lt hs1).comp (tendsto_add_atTop_nat 1))
          refine squeeze_zero (fun m ↦ le_of_lt (cantorStepLen_pos hβ0 s (φ m + 1)))
            (fun m ↦ ?_) hg
          calc cantorStepLen β s (φ m + 1)
              ≤ ((s + 1 : ℝ) ^ (φ m + 1))⁻¹ := cantorStepLen_le_inv_pow hβ0 s (φ m + 1)
            _ ≤ ((s + 1 : ℝ) ^ (m + 1))⁻¹ :=
                inv_anti₀ (pow_pos hs1_pos (m + 1))
                  (pow_le_pow_right₀ (by linarith) (Nat.succ_le_succ (hφ_ge m)))
        exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hstep_tend).trans (by simp)
      exact hdim_d₁
  · -- Lower bound: `E ≤ dimH (uniformCantorSet β s)`
    rcases eq_or_ne E 0 with hE0 | hE_ne
    · rw [hE0]
      exact zero_le
    · have hE_le_one : E ≤ 1 := by
        have h1 : ENNReal.ofReal L / ENNReal.ofReal L ≤ 1 := ENNReal.div_self_le_one
        exact (ENNReal.div_le_div_left (le_self_add (a := ENNReal.ofReal L) (b := A))
          (ENNReal.ofReal L)).trans h1
      refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
      rcases eq_or_ne x 0 with rfl | hx_ne
      · exact zero_le
      · obtain ⟨y, hxy, hyE⟩ := exists_between hx
        have hy_lt_one : y < 1 := lt_of_lt_of_le hyE hE_le_one
        have hx_lt_one : x < 1 := lt_trans hxy hy_lt_one
        have hx_ne_top : x ≠ ⊤ := (lt_trans hx_lt_one ENNReal.one_lt_top).ne
        have hy_ne_top : y ≠ ⊤ := (lt_trans hy_lt_one ENNReal.one_lt_top).ne
        set x₀ : ℝ := x.toReal
        set x₁ : ℝ := y.toReal
        have hx₀_pos : 0 < x₀ := ENNReal.toReal_pos hx_ne hx_ne_top
        have hx_eq : ENNReal.ofReal x₀ = x := ENNReal.ofReal_toReal hx_ne_top
        have hy_eq : ENNReal.ofReal x₁ = y := ENNReal.ofReal_toReal hy_ne_top
        have hx₁_gt : x₀ < x₁ := (ENNReal.toReal_lt_toReal hx_ne_top hy_ne_top).mpr hxy
        have hx₁_pos : 0 < x₁ := lt_trans hx₀_pos hx₁_gt
        have hdiff_x₁ : 0 < L / x₁ - L := by
          rw [sub_pos, lt_div_iff₀ hx₁_pos]
          have hy_lt_one' : x₁ < 1 := by
            rw [← hy_eq, ← ENNReal.ofReal_one] at hy_lt_one
            exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hy_lt_one
          nlinarith
        have hgap_x : L / x₁ - L < L / x₀ - L :=
          sub_lt_sub_right (div_lt_div_of_pos_left hL_pos hx₀_pos hx₁_gt) L
        have hA_lt₁ : A < ENNReal.ofReal (L / x₁ - L) := by
          by_contra hA_ge
          push Not at hA_ge
          have hden_ge : ENNReal.ofReal (L / x₁) ≤ ENNReal.ofReal L + A := by
            calc ENNReal.ofReal (L / x₁)
                = ENNReal.ofReal (L + (L / x₁ - L)) := by ring_nf
              _ = ENNReal.ofReal L + ENNReal.ofReal (L / x₁ - L) :=
                  ENNReal.ofReal_add (le_of_lt hL_pos) (le_of_lt hdiff_x₁)
              _ ≤ ENNReal.ofReal L + A := add_le_add_right hA_ge (ENNReal.ofReal L)
          have hE_le : E ≤ y := by
            have hdiv_eq : y = ENNReal.ofReal L / ENNReal.ofReal (L / x₁) := by
              rw [← hy_eq, ← ENNReal.ofReal_div_of_pos (div_pos hL_pos hx₁_pos)]
              congr 1
              field_simp [hL_ne, ne_of_gt hx₁_pos]
            rw [hdiv_eq]
            exact ENNReal.div_le_div_left hden_ge (ENNReal.ofReal L)
          exact not_le_of_gt hyE hE_le
        have hev_a'₁ : ∀ᶠ n : ℕ in atTop, a' n < L / x₁ - L := by
          have hbdd_a : IsBoundedUnder (· ≤ ·) atTop
              (fun n : ℕ ↦ ENNReal.ofReal (a n)) :=
            ⟨⊤, eventually_map.mpr (Eventually.of_forall fun _ ↦ le_top)⟩
          have hev_enn := Filter.eventually_lt_of_limsup_lt hA_lt₁ hbdd_a
          refine hev_enn.mono fun n hn ↦ ?_
          exact lt_trans (ha'_lt_a n) ((ENNReal.ofReal_lt_ofReal_iff hdiff_x₁).mp hn)
        let m : ℕ → ℕ := fun _ ↦ s + 1
        let a_tree : ℕ → (∀ _ : ℕ, Fin (s + 1)) → ℝ := fun k ω ↦
          cantorBranchLeft β s k (fun j : Fin k ↦ ω j.1)
        let b_tree : ℕ → (∀ _ : ℕ, Fin (s + 1)) → ℝ := fun k ω ↦
          a_tree k ω + cantorStepLen β s k
        let ε : ℕ → ℝ := fun k ↦ (c * removingRem β k) / ((s : ℝ) * (s + 1 : ℝ) ^ k)
        have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦
          div_pos (mul_pos hc_pos (removingRem_pos hβ0 k))
            (mul_pos hs_pos (pow_pos hs1_pos k))
        have hε_anti : ∀ k : ℕ, ε (k + 1) ≤ ε k := by
          intro k
          have hrem_anti : removingRem β (k + 1) ≤ removingRem β k := by
            rw [removingRem_succ]
            linarith [hβ_pos k]
          have hnum : c * removingRem β (k + 1) ≤ c * removingRem β k :=
            mul_le_mul_of_nonneg_left hrem_anti (le_of_lt hc_pos)
          have hden : (s : ℝ) * (s + 1 : ℝ) ^ k ≤ (s : ℝ) * (s + 1 : ℝ) ^ (k + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.le_succ k))
              (by positivity)
          exact div_le_div₀
            (mul_nonneg (le_of_lt hc_pos) (le_of_lt (removingRem_pos hβ0 k))) hnum
            (mul_pos hs_pos (pow_pos hs1_pos k)) hden
        have hε_le_gap : ∀ k : ℕ, ε k ≤ cantorGapLen β s k := by
          intro k
          rw [cantorGapLen_def]
          exact div_le_div_of_nonneg_right (hc_mul k) (by positivity)
        have hsep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → ω k ≠ ω' k →
            ∀ u ∈ Icc (a_tree (k + 1) ω) (b_tree (k + 1) ω),
            ∀ v ∈ Icc (a_tree (k + 1) ω') (b_tree (k + 1) ω'), ε k ≤ |u - v| := by
          intro k ω ω' hpre hne u hu v hv
          dsimp only [a_tree, b_tree] at hu hv
          have hinit : Fin.init (fun j : Fin (k + 1) ↦ ω j.1) =
              Fin.init (fun j : Fin (k + 1) ↦ ω' j.1) := by
            ext j
            exact congr_arg Fin.val (hpre j.1 j.2)
          have hlt_or : (ω k).1 < (ω' k).1 ∨ (ω' k).1 < (ω k).1 :=
            Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
          rcases hlt_or with hlt | hgt
          · have hsib := cantorBranch_sibling_sep hβ0 hs k hinit hlt
            have hu' : u ≤ (cantorBranchLeft β s (k + 1) fun j : Fin (k + 1) ↦ ω j.1) +
                cantorStepLen β s (k + 1) := hu.2
            have hv' : (cantorBranchLeft β s (k + 1) fun j : Fin (k + 1) ↦ ω' j.1) ≤ v := hv.1
            rw [abs_sub_comm, abs_of_nonneg (by linarith [hε_pos k, hε_le_gap k])]
            linarith [hε_le_gap k]
          · have hsib := cantorBranch_sibling_sep hβ0 hs k hinit.symm hgt
            have hu' : (cantorBranchLeft β s (k + 1) fun j : Fin (k + 1) ↦ ω j.1) ≤ u := hu.1
            have hv' : v ≤ (cantorBranchLeft β s (k + 1) fun j : Fin (k + 1) ↦ ω' j.1) +
                cantorStepLen β s (k + 1) := hv.2
            rw [abs_of_nonneg (by linarith [hε_pos k, hε_le_gap k])]
            linarith [hε_le_gap k]
        have hlow := MeasureTheory.liminf_le_dimH_iInter_of_cantor_tree_gaps
          (m := m) (a := a_tree) (b := b_tree) (ε := ε)
          (hm := fun _ ↦ by dsimp [m]; omega)
          (hle := fun k ω ↦ le_add_of_nonneg_right (le_of_lt (cantorStepLen_pos hβ0 s k)))
          (ha_mono := fun k ω ↦ by
            have hinit : Fin.init (fun j : Fin (k + 1) ↦ ω j.1) = fun j : Fin k ↦ ω j.1 := by
              ext j; rfl
            simpa [a_tree, hinit] using
              cantorBranchLeft_init_le hβ0 hs k (fun j : Fin (k + 1) ↦ ω j.1))
          (hb_anti := fun k ω ↦ by
            have hinit : Fin.init (fun j : Fin (k + 1) ↦ ω j.1) = fun j : Fin k ↦ ω j.1 := by
              ext j; rfl
            simpa [a_tree, b_tree, hinit] using
              cantorBranchRight_le_init hβ0 hs k (fun j : Fin (k + 1) ↦ ω j.1))
          (ha_dep := fun k ω ω' h ↦ by
            simp only [a_tree]
            congr 1
            ext j
            exact congr_arg Fin.val (h j.1 j.2))
          (hb_dep := fun k ω ω' h ↦ by
            simp only [a_tree, b_tree]
            congr 1
            congr 1
            ext j
            exact congr_arg Fin.val (h j.1 j.2))
          (hε_pos := hε_pos)
          (hε_anti := hε_anti)
          (hsep := hsep)
          (E := uniformCantorStage β s)
          (hsub := fun k ω u hu ↦
            mem_uniformCantorStage_iff.mpr ⟨fun j : Fin k ↦ ω j.1, by rwa [cantorInterval_def]⟩)
        rw [← uniformCantorSet_def] at hlow
        set c_gap : ℝ := (c * (s + 1 : ℝ)) / (s : ℝ)
        have hc_gap_pos : 0 < c_gap := div_pos (mul_pos hc_pos hs1_pos) hs_pos
        have htend_c : Tendsto (fun n : ℕ ↦ |Real.log c_gap| / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        have hev_ratio : ∀ᶠ n : ℕ in atTop,
            x₀ ≤ Real.log (∏ j ∈ Finset.range (n + 1), (m j : ℝ)) /
              (-Real.log ((m (n + 1) : ℝ) * ε (n + 1))) := by
          refine (hev_a'₁.and ((htend_c.eventually (gt_mem_nhds (sub_pos.mpr hgap_x))).and
            (htend_c.eventually (gt_mem_nhds (half_pos hL_pos))))).mono
            fun n ⟨ha'n, hδn, hhalf⟩ ↦ ?_
          have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
          have hnum : Real.log (∏ j ∈ Finset.range (n + 1), (m j : ℝ)) =
              ((n + 1 : ℕ) : ℝ) * L := by
            simp only [m, Finset.prod_const, Finset.card_range, Nat.cast_add, Nat.cast_one,
              Real.log_pow, L]
          have hprod_mul : (m (n + 1) : ℝ) * ε (n + 1) =
              c_gap * (removingRem β (n + 1) / ((s + 1 : ℝ) ^ (n + 1))) := by
            dsimp [m, ε, c_gap]
            have hs1_ne : (s + 1 : ℝ) ≠ 0 := by positivity
            have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
            rw [pow_succ']
            field_simp [hs1_ne, hs_ne]
            push_cast
            ring
          have hden : -Real.log ((m (n + 1) : ℝ) * ε (n + 1)) =
              ((n + 1 : ℕ) : ℝ) * (L + a' n + (-Real.log c_gap) / ((n + 1 : ℕ) : ℝ)) := by
            rw [hprod_mul, Real.log_mul (ne_of_gt hc_gap_pos)
              (div_ne_zero (ne_of_gt (removingRem_pos hβ0 (n + 1))) (by positivity)),
              Real.log_div (ne_of_gt (removingRem_pos hβ0 (n + 1))) (by positivity),
              Real.log_pow]
            dsimp [a', L]
            field_simp [ne_of_gt hN]
            ring
          have habs_bound : |(-Real.log c_gap) / ((n + 1 : ℕ) : ℝ)| =
              |Real.log c_gap| / ((n + 1 : ℕ) : ℝ) := by
            rw [abs_div, abs_neg, abs_of_pos hN]
          have hδn' : |(-Real.log c_gap) / ((n + 1 : ℕ) : ℝ)| <
              (L / x₀ - L) - (L / x₁ - L) := habs_bound.trans_lt hδn
          have hhalf' : |(-Real.log c_gap) / ((n + 1 : ℕ) : ℝ)| < L / 2 :=
            habs_bound.trans_lt hhalf
          have hden_pos : 0 < L + a' n + (-Real.log c_gap) / ((n + 1 : ℕ) : ℝ) := by
            linarith [ha'_nonneg n, (abs_lt.mp hhalf').1]
          have hden_lt : L + a' n + (-Real.log c_gap) / ((n + 1 : ℕ) : ℝ) < L / x₀ := by
            linarith [(abs_lt.mp hδn').2]
          rw [hnum, hden, mul_div_mul_left _ _ (ne_of_gt hN)]
          calc x₀ = L / (L / x₀) := by field_simp [hL_ne, ne_of_gt hx₀_pos]
            _ ≤ L / (L + a' n + (-Real.log c_gap) / ((n + 1 : ℕ) : ℝ)) :=
                div_le_div_of_nonneg_left (le_of_lt hL_pos) hden_pos (le_of_lt hden_lt)
        rw [Filter.eventually_atTop] at hev_ratio
        rcases hev_ratio with ⟨N₀, hN₀⟩
        have hev_k : ∀ᶠ k : ℕ in atTop,
            x₀ ≤ Real.log (∏ j ∈ Finset.range k, (m j : ℝ)) /
              (-Real.log ((m k : ℝ) * ε k)) := by
          rw [Filter.eventually_atTop]
          refine ⟨N₀ + 1, fun k hk ↦ ?_⟩
          obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
          exact hN₀ n (by omega)
        have hcobdd_k : IsCoboundedUnder (· ≥ ·) atTop (fun k : ℕ ↦
            Real.log (∏ j ∈ Finset.range k, (m j : ℝ)) / (-Real.log ((m k : ℝ) * ε k))) := by
          refine ⟨2, fun r hr ↦ ?_⟩
          have htend_c' : Tendsto (fun k : ℕ ↦ |Real.log c_gap| / (k : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          have hne_ex : (atTop : Filter ℕ).NeBot := atTop_neBot
          obtain ⟨k, hk_r, hk_k, hk_c⟩ :=
            ((eventually_map.mp hr).and ((eventually_ge_atTop 1).and
              (htend_c'.eventually (gt_mem_nhds (half_pos hL_pos))))).exists
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
          have hnum_k : Real.log (∏ j ∈ Finset.range k, (m j : ℝ)) = (k : ℝ) * L := by
            simp only [m, Finset.prod_const, Finset.card_range, Nat.cast_add, Nat.cast_one,
              Real.log_pow, L]
          have hprod_k : (m k : ℝ) * ε k =
              c_gap * (removingRem β k / ((s + 1 : ℝ) ^ k)) := by
            dsimp [m, ε, c_gap]
            have hs1_ne : (s + 1 : ℝ) ≠ 0 := by positivity
            have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
            field_simp [hs1_ne, hs_ne]
            push_cast
            ring
          have hle_prod : (m k : ℝ) * ε k ≤ c_gap / ((s + 1 : ℝ) ^ k) := by
            rw [hprod_k, mul_div_assoc']
            exact div_le_div_of_nonneg_right
              (mul_le_of_le_one_right (le_of_lt hc_gap_pos) (removingRem_le_one hβ0 k))
              (pow_nonneg (le_of_lt hs1_pos) k)
          have hlog_le : Real.log ((m k : ℝ) * ε k) ≤ Real.log (c_gap / ((s + 1 : ℝ) ^ k)) :=
            Real.log_le_log (mul_pos (by dsimp [m]; positivity) (hε_pos k)) hle_prod
          have hden_ge : (k : ℝ) * (L - |Real.log c_gap| / (k : ℝ)) ≤
              -Real.log ((m k : ℝ) * ε k) := by
            rw [Real.log_div (ne_of_gt hc_gap_pos) (by positivity), Real.log_pow] at hlog_le
            have hneg_le : Real.log c_gap ≤ |Real.log c_gap| := le_abs_self _
            have hmul_c : Real.log c_gap ≤ (k : ℝ) * (|Real.log c_gap| / (k : ℝ)) := by
              rw [mul_div_cancel₀ _ (ne_of_gt hk_pos)]
              exact hneg_le
            calc (k : ℝ) * (L - |Real.log c_gap| / (k : ℝ))
                = (k : ℝ) * Real.log (s + 1 : ℝ) - (k : ℝ) * (|Real.log c_gap| / (k : ℝ)) :=
                  mul_sub _ _ _
              _ ≤ (k : ℝ) * Real.log (s + 1 : ℝ) - Real.log c_gap :=
                  sub_le_sub_left hmul_c _
              _ ≤ -Real.log ((m k : ℝ) * ε k) := by
                  have hneg_log := neg_le_neg hlog_le
                  linarith [show -(Real.log c_gap - (k : ℝ) * Real.log (s + 1 : ℝ)) =
                    (k : ℝ) * Real.log (s + 1 : ℝ) - Real.log c_gap by ring]
          have hden_pos : 0 < (k : ℝ) * (L - |Real.log c_gap| / (k : ℝ)) :=
            mul_pos hk_pos (by linarith)
          have hfk_le : Real.log (∏ j ∈ Finset.range k, (m j : ℝ)) /
              (-Real.log ((m k : ℝ) * ε k)) ≤ 2 := by
            rw [hnum_k]
            calc (k : ℝ) * L / (-Real.log ((m k : ℝ) * ε k))
                ≤ (k : ℝ) * L / ((k : ℝ) * (L - |Real.log c_gap| / (k : ℝ))) :=
                  div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hk_pos) (le_of_lt hL_pos))
                    hden_pos hden_ge
              _ = L / (L - |Real.log c_gap| / (k : ℝ)) :=
                  mul_div_mul_left _ _ (ne_of_gt hk_pos)
              _ ≤ 2 := by
                  rw [div_le_iff₀ (by linarith)]
                  linarith
          exact hk_r.trans hfk_le
        have hlim_ge : x₀ ≤ Filter.liminf (fun k : ℕ ↦
            Real.log (∏ j ∈ Finset.range k, (m j : ℝ)) / (-Real.log ((m k : ℝ) * ε k))) atTop :=
          Filter.le_liminf_of_le hcobdd_k hev_k
        exact (hx_eq ▸ ENNReal.ofReal_le_ofReal hlim_ge).trans hlow

/-- Corollary of Theorem 2.5 (`main.tex:140-152`, eq. `(7)`, positive measure case $0 < l < 1$):
$\dim_H(C_{\{\beta_n(s,\beta,l)\}_n}(s, l)) = 1$. -/
theorem dimH_geometricUniformCantorSet_pos {s : ℕ} (hs : 1 ≤ s) {β l : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1 / (s + 1 : ℝ)) (hl0 : 0 < l) (hl1 : l < 1) :
    dimH (uniformCantorSet (geometricRemovingSeq s β l) s) = 1 :=
  dimH_uniformCantorSet_of_pos (isRemovingSeq_geometricRemovingSeq hβ0 hβ1 (le_of_lt hl0) hl1)
    hl0 hs

/-- Corollary of Theorem 2.5 (`main.tex:140-152`, eq. `(7)`, zero measure case $l = 0$):
$\dim_H(C_{\{\beta_n(s,\beta,0)\}_n}(s, 0)) = \frac{\log(s + 1)}{-\log \beta}$. -/
theorem dimH_geometricUniformCantorSet_zero {s : ℕ} (hs : 1 ≤ s) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1 / (s + 1 : ℝ)) :
    dimH (uniformCantorSet (geometricRemovingSeq s β 0) s) =
      ENNReal.ofReal (Real.log (s + 1 : ℝ) / (-Real.log β)) := by
  have hrem := isRemovingSeq_geometricRemovingSeq hβ0 hβ1 le_rfl zero_lt_one
  have hs1 : (1 : ℝ) < s + 1 := by
    have : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
    linarith
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hβ_lt_one : β < 1 := lt_trans hβ1 (by
    rw [div_lt_one (by positivity)]
    exact hs1)
  have hneglog_pos : 0 < -Real.log β := neg_pos.mpr (Real.log_neg hβ0 hβ_lt_one)
  have hlog_ne : Real.log β ≠ 0 := neg_ne_zero.mp (ne_of_gt hneglog_pos)
  set d₀ : ℝ := Real.log (s + 1 : ℝ) / (-Real.log β)
  have hd₀_pos : 0 < d₀ := div_pos (Real.log_pos hs1) hneglog_pos
  have hd₀_lt_one : d₀ < 1 := by
    rw [div_lt_one hneglog_pos, lt_neg]
    have hlog_lt := Real.log_lt_log hβ0 hβ1
    rwa [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub] at hlog_lt
  have hpow_d₀ : (s + 1 : ℝ) * β ^ d₀ = 1 := by
    rw [Real.rpow_def_of_pos hβ0]
    have hmul : Real.log β * d₀ = -Real.log (s + 1 : ℝ) := by
      dsimp [d₀]
      field_simp [hlog_ne]
    rw [hmul, Real.exp_neg, Real.exp_log (by positivity), mul_inv_cancel₀ (by positivity)]
  apply le_antisymm
  · -- Upper bound via stage-n covers of `(s + 1)^n` intervals of length `β^n`
    refine Dynamics.dimH_le_of_forall_ediam_le_tsum (le_of_lt hd₀_pos)
      (r := fun n : ℕ ↦ ENNReal.ofReal (β ^ n))
      (hr := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hβ0) hβ_lt_one)).trans (by simp))
      (t := fun n (w : Fin n → Fin (s + 1)) ↦ cantorInterval (geometricRemovingSeq s β 0) s n w)
      (M := 1) ENNReal.one_ne_top
      (ht := fun n w ↦ by
        rw [cantorInterval_def, Real.ediam_Icc, add_sub_cancel_left,
          cantorStepLen_geometricRemovingSeq_zero s hβ1 n])
      (hcov := fun n ↦ by
        intro x hx
        exact mem_iUnion.mpr (mem_uniformCantorStage_iff.mp (mem_uniformCantorSet_iff.mp hx n)))
      (hsum := fun n ↦ by
        simp only [cantorInterval_def, Real.ediam_Icc, add_sub_cancel_left,
          cantorStepLen_geometricRemovingSeq_zero s hβ1 n, tsum_fintype, Finset.sum_const,
          Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast,
          ENNReal.ofReal_rpow_of_pos (pow_pos hβ0 n),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow, Nat.cast_add, Nat.cast_one,
          ← Real.rpow_natCast β n, ← Real.rpow_mul (le_of_lt hβ0), mul_comm (n : ℝ) d₀,
          Real.rpow_mul (le_of_lt hβ0), Real.rpow_natCast, ← mul_pow, hpow_d₀, one_pow,
          ENNReal.ofReal_one])
  · -- Lower bound via `MeasureTheory.liminf_le_dimH_iInter_of_cantor_tree_gaps`
    let m : ℕ → ℕ := fun _ ↦ s + 1
    let a : ℕ → (∀ _ : ℕ, Fin (s + 1)) → ℝ := fun k ω ↦
      cantorBranchLeft (geometricRemovingSeq s β 0) s k (fun j : Fin k ↦ ω j.1)
    let b : ℕ → (∀ _ : ℕ, Fin (s + 1)) → ℝ := fun k ω ↦
      a k ω + cantorStepLen (geometricRemovingSeq s β 0) s k
    let ε : ℕ → ℝ := fun k ↦ cantorGapLen (geometricRemovingSeq s β 0) s k
    have hε_pos : ∀ k, 0 < ε k := fun k ↦ cantorGapLen_pos hrem hs k
    have hε_anti : ∀ k, ε (k + 1) ≤ ε k := by
      intro k
      simp only [ε, cantorGapLen_def, geometricRemovingSeq_succ]
      have hr_le : (s + 1 : ℝ) * β ≤ 1 := by
        have := (mul_lt_mul_iff_of_pos_left (by positivity : (0 : ℝ) < s + 1)).mpr hβ1
        rw [mul_one_div_cancel (by positivity)] at this
        exact le_of_lt this
      have hnum : ((s + 1 : ℝ) * β) ^ (k + 1) * (1 - (s + 1 : ℝ) * β) * (1 - 0) ≤
          ((s + 1 : ℝ) * β) ^ k * (1 - (s + 1 : ℝ) * β) * (1 - 0) := by
        have hpow_le : ((s + 1 : ℝ) * β) ^ (k + 1) ≤ ((s + 1 : ℝ) * β) ^ k :=
          pow_le_pow_of_le_one (by positivity) hr_le (Nat.le_succ k)
        have hfac : 0 ≤ (1 - (s + 1 : ℝ) * β) * (1 - 0) := by linarith
        nlinarith
      have hden : (s : ℝ) * (s + 1 : ℝ) ^ k ≤ (s : ℝ) * (s + 1 : ℝ) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.le_succ k)) (by positivity)
      exact div_le_div₀ (by positivity) hnum
        (mul_pos hs_pos (pow_pos (by positivity) k)) hden
    have hsep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → ω k ≠ ω' k →
        ∀ x ∈ Icc (a (k + 1) ω) (b (k + 1) ω),
        ∀ y ∈ Icc (a (k + 1) ω') (b (k + 1) ω'), ε k ≤ |x - y| := by
      intro k ω ω' hpre hne x hx y hy
      have hinit : Fin.init (fun j : Fin (k + 1) ↦ ω j.1) =
          Fin.init (fun j : Fin (k + 1) ↦ ω' j.1) := by
        ext j
        exact congr_arg Fin.val (hpre j.1 j.2)
      have hlt_or : (ω k).1 < (ω' k).1 ∨ (ω' k).1 < (ω k).1 :=
        Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
      rcases hlt_or with hlt | hgt
      · have hsib := cantorBranch_sibling_sep hrem hs k hinit hlt
        have hx' : x ≤ a (k + 1) ω + cantorStepLen (geometricRemovingSeq s β 0) s (k + 1) := hx.2
        have hy' : a (k + 1) ω' ≤ y := hy.1
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hε_pos k])]
        linarith
      · have hsib := cantorBranch_sibling_sep hrem hs k hinit.symm hgt
        have hx' : a (k + 1) ω ≤ x := hx.1
        have hy' : y ≤ a (k + 1) ω' + cantorStepLen (geometricRemovingSeq s β 0) s (k + 1) := hy.2
        rw [abs_of_nonneg (by linarith [hε_pos k])]
        linarith
    have hlow := MeasureTheory.liminf_le_dimH_iInter_of_cantor_tree_gaps
      (m := m) (a := a) (b := b) (ε := ε)
      (hm := fun _ ↦ by dsimp [m]; omega)
      (hle := fun k ω ↦ le_add_of_nonneg_right (le_of_lt (cantorStepLen_pos hrem s k)))
      (ha_mono := fun k ω ↦ by
        have hinit : Fin.init (fun j : Fin (k + 1) ↦ ω j.1) = fun j : Fin k ↦ ω j.1 := by ext j; rfl
        simpa [a, hinit] using cantorBranchLeft_init_le hrem hs k (fun j : Fin (k + 1) ↦ ω j.1))
      (hb_anti := fun k ω ↦ by
        have hinit : Fin.init (fun j : Fin (k + 1) ↦ ω j.1) = fun j : Fin k ↦ ω j.1 := by ext j; rfl
        simpa [a, b, hinit] using cantorBranchRight_le_init hrem hs k (fun j : Fin (k + 1) ↦ ω j.1))
      (ha_dep := fun k ω ω' h ↦ by
        simp only [a]
        congr 1
        ext j
        exact congr_arg Fin.val (h j.1 j.2))
      (hb_dep := fun k ω ω' h ↦ by
        simp only [a, b]
        congr 1
        congr 1
        ext j
        exact congr_arg Fin.val (h j.1 j.2))
      (hε_pos := hε_pos)
      (hε_anti := hε_anti)
      (hsep := hsep)
      (E := uniformCantorStage (geometricRemovingSeq s β 0) s)
      (hsub := fun k ω x hx ↦
        mem_uniformCantorStage_iff.mpr ⟨fun j : Fin k ↦ ω j.1, by rwa [cantorInterval_def]⟩)
    rw [← uniformCantorSet_def] at hlow
    set c_gap : ℝ := ((s : ℝ) + 1) * (1 - ((s : ℝ) + 1) * β) / (s : ℝ)
    have hlim_eq : Filter.liminf (fun k : ℕ ↦
        Real.log (∏ j ∈ Finset.range k, (m j : ℝ)) / (-Real.log ((m k : ℝ) * ε k))) atTop = d₀ := by
      have hterm : (fun k : ℕ ↦
          Real.log (∏ j ∈ Finset.range k, (m j : ℝ)) / (-Real.log ((m k : ℝ) * ε k))) =
          fun k : ℕ ↦ ((k : ℝ) * Real.log (s + 1 : ℝ)) /
            ((k : ℝ) * (-Real.log β) - Real.log c_gap) := by
        ext k
        simp only [m, ε, Finset.prod_const, Finset.card_range, Nat.cast_add, Nat.cast_one,
          Real.log_pow, cantorGapLen_def, geometricRemovingSeq_succ, sub_zero, mul_one]
        have h1 : ((s : ℝ) + 1) * ((((s : ℝ) + 1) * β) ^ k * (1 - ((s : ℝ) + 1) * β) /
            ((s : ℝ) * ((s : ℝ) + 1) ^ k)) =
            β ^ k * c_gap := by
          have hs1_ne : ((s : ℝ) + 1) ≠ 0 := by positivity
          have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
          dsimp [c_gap]
          rw [mul_pow]
          field_simp [hs1_ne, hs_ne]
        rw [h1]
        have h2 : 0 < c_gap := by
          have hr1 : ((s : ℝ) + 1) * β < 1 := by
            have := (mul_lt_mul_iff_of_pos_left (by positivity : (0 : ℝ) < s + 1)).mpr hβ1
            rwa [mul_one_div_cancel (by positivity)] at this
          dsimp [c_gap]
          exact div_pos (mul_pos (by positivity) (sub_pos.mpr hr1)) hs_pos
        rw [Real.log_mul (pow_ne_zero k (ne_of_gt hβ0)) (ne_of_gt h2), Real.log_pow]
        ring
      rw [hterm]
      have htend : Tendsto (fun k : ℕ ↦ ((k : ℝ) * Real.log (s + 1 : ℝ)) /
          ((k : ℝ) * (-Real.log β) - Real.log c_gap)) atTop (𝓝 d₀) := by
        have hdiv : ∀ᶠ k : ℕ in atTop,
            ((k : ℝ) * Real.log (s + 1 : ℝ)) /
              ((k : ℝ) * (-Real.log β) - Real.log c_gap) =
            Real.log (s + 1 : ℝ) / (-Real.log β - Real.log c_gap / (k : ℝ)) := by
          filter_upwards [eventually_gt_atTop 0] with k hk
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)
          field_simp [hk_ne]
        rw [tendsto_congr' hdiv]
        have hden : Tendsto (fun k : ℕ ↦ -Real.log β - Real.log c_gap / (k : ℝ))
            atTop (𝓝 (-Real.log β)) := by
          have hsub0 : Tendsto (fun k : ℕ ↦ -Real.log β - Real.log c_gap / (k : ℝ))
              atTop (𝓝 (-Real.log β - 0)) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
          rwa [sub_zero] at hsub0
        exact tendsto_const_nhds.div hden (ne_of_gt hneglog_pos)
      exact htend.liminf_eq
    rwa [hlim_eq] at hlow

/-! ### Section 2.3–2.4: Linear Transforms (`Notation 2.6`), Fractals (`Definition 2.8`),
and Product Unions (`Theorem 2.9`) -/

/-- Notation 2.6 (`main.tex:155-162`, eq. `(8)`): the linear transform
$F_{r, l, s} = c \cdot C_{\{\beta_n\}_n}(s, l) + d$ ($c > 0$, $d \ge 0$) of a Uniform Cantor set. -/
noncomputable def linearTransformCantorSet (β : ℕ → ℝ) (s : ℕ) (c d : ℝ) : Set ℝ :=
  (fun x : ℝ ↦ c * x + d) '' uniformCantorSet β s

/-- Definitional formula for `linearTransformCantorSet`. -/
theorem linearTransformCantorSet_def (β : ℕ → ℝ) (s : ℕ) (c d : ℝ) :
    linearTransformCantorSet β s c d = (fun x : ℝ ↦ c * x + d) '' uniformCantorSet β s := by rfl

/-- Membership equivalence for `linearTransformCantorSet`. -/
@[simp, grind =] theorem mem_linearTransformCantorSet_iff {β : ℕ → ℝ} {s : ℕ} {c d y : ℝ} :
    y ∈ linearTransformCantorSet β s c d ↔ ∃ x ∈ uniformCantorSet β s, c * x + d = y := by
  rfl

/-- Lebesgue measure of `linearTransformCantorSet β s c d` for $c > 0$ is $c \cdot l$. -/
theorem volume_linearTransformCantorSet {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) {s : ℕ}
    (hs : 1 ≤ s) {c : ℝ} (hc : 0 < c) (d : ℝ) :
    volume (linearTransformCantorSet β s c d) = ENNReal.ofReal (c * l) := by
  have hpre : linearTransformCantorSet β s c d =
      (fun y : ℝ ↦ y + (-d)) ⁻¹' (c • uniformCantorSet β s) := by
    ext y
    simp only [mem_linearTransformCantorSet_iff, mem_preimage, mem_smul_set_iff_inv_smul_mem₀
      (ne_of_gt hc), smul_eq_mul]
    constructor
    · rintro ⟨x, hx, rfl⟩
      convert hx using 1
      field_simp [ne_of_gt hc]
      ring
    · intro hx
      refine ⟨c⁻¹ * (y + -d), hx, ?_⟩
      field_simp [ne_of_gt hc]
      ring
  have hscale :
      volume (c • uniformCantorSet β s) = ENNReal.ofReal c * volume (uniformCantorSet β s) := by
    have : IsLocallyFiniteMeasure (Measure.map (fun x : ℝ ↦ c⁻¹ * x) volume) :=
      ⟨fun x ↦ ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), by
        rw [Measure.map_apply (measurable_const_mul c⁻¹) measurableSet_Ioo]
        refine lt_of_le_of_lt (measure_mono fun y hy ↦ ?_)
          (measure_Icc_lt_top (a := c * (x - 1)) (b := c * (x + 1)))
        simp only [mem_preimage, mem_Ioo, mem_Icc] at hy ⊢
        have h1 := (mul_lt_mul_iff_of_pos_left hc).mpr hy.1
        have h2 := (mul_lt_mul_iff_of_pos_left hc).mpr hy.2
        rw [mul_inv_cancel_left₀ (ne_of_gt hc)] at h1 h2
        exact ⟨le_of_lt h1, le_of_lt h2⟩⟩⟩
    have hmap : Measure.map (fun x : ℝ ↦ c⁻¹ * x) volume = ENNReal.ofReal c • volume := by
      refine Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
      have hpre_ioc : (fun x : ℝ ↦ c⁻¹ * x) ⁻¹' Ioc a b = Ioc (c * a) (c * b) := by
        ext x
        simp only [mem_preimage, mem_Ioc]
        constructor
        · rintro ⟨h1, h2⟩
          have h1' := (mul_lt_mul_iff_of_pos_left hc).mpr h1
          have h2' := (mul_le_mul_iff_of_pos_left hc).mpr h2
          rw [mul_inv_cancel_left₀ (ne_of_gt hc)] at h1' h2'
          exact ⟨h1', h2'⟩
        · rintro ⟨h1, h2⟩
          have h1' := (mul_lt_mul_iff_of_pos_left (inv_pos.mpr hc)).mpr h1
          have h2' := (mul_le_mul_iff_of_pos_left (inv_pos.mpr hc)).mpr h2
          rw [inv_mul_cancel_left₀ (ne_of_gt hc)] at h1' h2'
          exact ⟨h1', h2'⟩
      rw [Measure.map_apply (measurable_const_mul c⁻¹) measurableSet_Ioc, hpre_ioc,
        Real.volume_Ioc, smul_apply, smul_eq_mul, Real.volume_Ioc,
        ← ENNReal.ofReal_mul (le_of_lt hc), mul_sub]
    have hset : c • uniformCantorSet β s =
        (fun x : ℝ ↦ c⁻¹ * x) ⁻¹' uniformCantorSet β s := by
      ext x
      simp only [mem_smul_set_iff_inv_smul_mem₀ (ne_of_gt hc), smul_eq_mul, mem_preimage]
    rw [hset, ← Measure.map_apply (measurable_const_mul c⁻¹) (measurableSet_uniformCantorSet β s),
      hmap, smul_apply, smul_eq_mul]
  rw [hpre, (measurePreserving_add_right volume (-d)).measure_preimage
    (s := c • uniformCantorSet β s)
    ((measurableSet_uniformCantorSet β s).const_smul₀ c).nullMeasurableSet,
    hscale, volume_uniformCantorSet hβ hs, ← ENNReal.ofReal_mul (le_of_lt hc)]

/-- Small inductive dimension of `linearTransformCantorSet β s c d` for $c \ne 0$ is $0$. -/
theorem smallInductiveDimension_linearTransformCantorSet {β : ℕ → ℝ} {l : ℝ}
    (hβ : IsRemovingSeq β l) {s : ℕ} (hs : 1 ≤ s) {c : ℝ} (hc : c ≠ 0) (d : ℝ) :
    smallInductiveDimension (linearTransformCantorSet β s c d) = 0 := by
  rw [linearTransformCantorSet_def, smallInductiveDimension_affine_image_real hc d]
  exact smallInductiveDimension_uniformCantorSet hβ hs

/-- Definition 2.8 (`main.tex:178-185`, eq. `(9)`): a subset $C \subseteq X$ is a *fractal* in the
sense of Mandelbrot whenever $C$ is nonempty and its Hausdorff dimension strictly exceeds its
small inductive dimension ($\dim_H(C) > \dim_{\mathrm{ind}}(C)$). -/
def IsFractal {X : Type*} [MetricSpace X] (C : Set X) : Prop :=
  C.Nonempty ∧
    ∀ k : ℕ, (k : WithBot ℕ∞) ≤ smallInductiveDimension C → (k : ℝ≥0∞) < dimH C

/-- Definitional unfolding of `IsFractal`. -/
theorem isFractal_def {X : Type*} [MetricSpace X] (C : Set X) :
    IsFractal C =
      (C.Nonempty ∧
        ∀ k : ℕ, (k : WithBot ℕ∞) ≤ smallInductiveDimension C → (k : ℝ≥0∞) < dimH C) := by rfl

/-- Any nonempty set with $\dim_{\mathrm{ind}}(C) = 0$ and $0 < \dim_H(C)$ is a fractal. -/
theorem isFractal_of_smallInductiveDimension_eq_zero {X : Type*} [MetricSpace X] {C : Set X}
    (hne : C.Nonempty) (hind : smallInductiveDimension C = 0) (hdimH : 0 < dimH C) :
    IsFractal C := by
  refine ⟨hne, fun k hk ↦ ?_⟩
  rw [hind] at hk
  have hk0 : k = 0 := Nat.cast_eq_zero.mp (le_antisymm (WithBot.coe_le_coe.mp hk) bot_le)
  subst hk0
  simpa using hdimH

/-- Theorem 2.9 (`main.tex:190-198`, eq. `(10)`): general Cartesian product distribution over
unions:
$\prod_{j=1}^n \left(\bigcup_{i_j \in I_j} C_{i_j}\right) =
\bigcup_{(i_1,\dots,i_n) \in \prod_j I_j} \prod_{j=1}^n C_{i_j}$. -/
theorem pi_iUnion_eq_iUnion_pi {n : ℕ} {ι : Fin n → Type*} (I : ∀ j : Fin n, Set (ι j))
    (C : ∀ j : Fin n, ι j → Set ℝ) :
    {x : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, x j ∈ ⋃ i ∈ I j, C j i} =
      ⋃ f : (j : Fin n) → {i : ι j // i ∈ I j},
        {x : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, x j ∈ C j (f j).1} := by
  ext x
  simp only [mem_ofPred_eq, mem_iUnion]
  constructor
  · intro hx
    choose g hgI hxC using hx
    exact ⟨fun j ↦ ⟨g j, hgI j⟩, hxC⟩
  · rintro ⟨f, hxf⟩ j
    exact ⟨(f j).1, (f j).2, hxf j⟩

end Papers.arxiv_2007_07991
