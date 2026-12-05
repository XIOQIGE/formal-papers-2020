module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Recursive methods
   for some problems in coding and random permutations", arXiv:2012.10896 (v1),
   https://arxiv.org/abs/2012.10896v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.UniformSpace.Real

import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Weighted Lattice Representative Codes and Asymptotic Density Convergence

This module formalizes the theory of weighted lattice representative codes (hitting sets for
subsets of a given minimum weight) on finite $d$-dimensional integer boxes
$\mathcal{S}(m) = \{1, 2, \dots, m\}^d$ for arbitrary dimension $d \ge 1$, together with finite-$m$
cardinality bounds, block-tiling subadditivity under coordinatewise antitone weights, asymptotic
density convergence, and the explicit concentric shell-weight construction, all proved in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2012_10896.IsPositiveGridPoint`: predicate identifying points of the positive
  integer orthant $\{1, 2, \dots\}^d$.
* `Papers.arxiv_2012_10896.latticeBox`: the finite $d$-dimensional grid box
  $\mathcal{S}(m) = \{1, 2, \dots, m\}^d$.
* `Papers.arxiv_2012_10896.setWeight`: additive weight $w(\mathcal{U}) = \sum_{v \in \mathcal{U}}
  w(v)$ of a finite point set.
* `Papers.arxiv_2012_10896.boxWeightRange`, `Papers.arxiv_2012_10896.boxMinWeight`,
  `Papers.arxiv_2012_10896.boxMaxWeight`, `Papers.arxiv_2012_10896.HasWeightBounds`: uniform
  greatest-lower-bound ($1$) and least-upper-bound ($\beta$) weight conditions across all boxes.
* `Papers.arxiv_2012_10896.IsEpsRepresentativeCode`: predicate for $\varepsilon$-representative
  codes hitting every subset $\mathcal{U} \subseteq \mathcal{S}(m)$ of weight at least
  $\varepsilon m^d$.
* `Papers.arxiv_2012_10896.minRepCodeSize`: minimum cardinality $b_m$ of an
  $\varepsilon$-representative code in $\mathcal{S}(m)$.
* `Papers.arxiv_2012_10896.IsCoordAntitoneWeight`: coordinatewise antitone weight condition on
  the positive integer orthant, with `IsCoordAntitoneWeight.le_of_pointwise_le`.
* `Papers.arxiv_2012_10896.minRepCodeSize_bounds`: finite-$m$ lower and upper bounds
  $m^d (1 - \varepsilon) \le b_m \le m^d (1 - \varepsilon / \beta) + 1$.
* `Papers.arxiv_2012_10896.repCodeDensity`: asymptotic representative code density
  $\lambda = \inf_{m \ge 1} b_m / m^d$.
* `Papers.arxiv_2012_10896.minRepCodeSize_le_div_pow_mul_add_sub`: $d$-dimensional block-tiling
  subadditive inequality for $b_m$.
* `Papers.arxiv_2012_10896.tendsto_minRepCodeSize_div_pow_repCodeDensity` and
  `Papers.arxiv_2012_10896.exists_tendsto_minRepCodeSize_div_pow`: convergence
  $b_m / m^d \to \lambda \in [1 - \varepsilon, 1 - \varepsilon / \beta]$ as $m \to \infty$.
* `Papers.arxiv_2012_10896.maxCoord` and `Papers.arxiv_2012_10896.shellWeight`: concentric
  shell weight assigning $2$ on $\{1\}^d$ and $1 + 1 / i$ on
  $\{1, \dots, i + 1\}^d \setminus \{1, \dots, i\}^d$, proved to satisfy `HasWeightBounds` with
  $\beta = 2$ and `IsCoordAntitoneWeight` for all $d \ge 1$.

## Source correspondence

* Section 3, lines 372–430 of `arXiv:2012.10896v1`:
  * Lattice box $\mathcal{S}(m)$, set weight $w(\mathcal{U})$, weight extrema ,
    $\varepsilon$-representative codes, and minimum size $b_m$ (lines 377–385) ↔
    `latticeBox`, `setWeight`, `HasWeightBounds`, `hasWeightBounds_iff_boxMinMax`,
    `IsEpsRepresentativeCode`, `minRepCodeSize`.
  * Finite-$m$ minimum representative code size bounds  in
    (lines 386–390, 403–408) ↔ `minRepCodeSize_bounds`, `minRepCodeSize_bounds_of_one_le`.
  * Coordinatewise weight monotonicity and asymptotic convergence  in
     (lines 392–398, 409–429) ↔ `IsCoordAntitoneWeight`,
    `minRepCodeSize_le_div_pow_mul_add_sub`, `tendsto_minRepCodeSize_div_pow_repCodeDensity`,
    `exists_tendsto_minRepCodeSize_div_pow`, `repCodeDensity_pos_and_lt_one`.
  * Concentric shell-weight example with $\beta = 2$ (lines 400–401) ↔ `shellWeight`,
    `shellWeight_const_one`, `shellWeight_of_mem_sdiff_latticeBox`, `hasWeightBounds_shellWeight`,
    `isCoordAntitoneWeight_shellWeight`, `tendsto_shellWeight_minRepCodeSize_div_pow`,
    `tendsto_shellWeight_dim2_half`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_10896

/-! ### Positive grid points and finite lattice boxes -/

/-- A tuple $v \in \mathbb{N}^d$ lies in the positive integer orthant $\{1, 2, \dots\}^d$ if every
coordinate satisfies $1 \le v_i$. -/
def IsPositiveGridPoint {d : ℕ} (v : Fin d → ℕ) : Prop :=
  ∀ i : Fin d, 1 ≤ v i

/-- Unfolding equation for `IsPositiveGridPoint`. -/
theorem isPositiveGridPoint_def {d : ℕ} (v : Fin d → ℕ) :
    IsPositiveGridPoint v = ∀ i : Fin d, 1 ≤ v i := by rfl

@[simp, grind =]
theorem isPositiveGridPoint_iff {d : ℕ} {v : Fin d → ℕ} :
    IsPositiveGridPoint v ↔ ∀ i : Fin d, 1 ≤ v i := by rfl

/-- The finite $d$-dimensional integer lattice box $\mathcal{S}(m) = \{1, 2, \dots, m\}^d$. -/
def latticeBox (d m : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc 1 m)

/-- Unfolding equation for `latticeBox`. -/
theorem latticeBox_def (d m : ℕ) :
    latticeBox d m = Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc 1 m) := by rfl

@[simp, grind =]
theorem mem_latticeBox_iff {d m : ℕ} {v : Fin d → ℕ} :
    v ∈ latticeBox d m ↔ ∀ i : Fin d, 1 ≤ v i ∧ v i ≤ m := by simp [latticeBox]

/-- Every point of `latticeBox d m` belongs to the positive integer orthant. -/
theorem isPositiveGridPoint_of_mem_latticeBox {d m : ℕ} {v : Fin d → ℕ}
    (hv : v ∈ latticeBox d m) : IsPositiveGridPoint v := fun i ↦ (mem_latticeBox_iff.mp hv i).1

/-- The cardinality of $\mathcal{S}(m) = \{1, \dots, m\}^d$ is $m^d$. -/
@[simp]
theorem card_latticeBox (d m : ℕ) : (latticeBox d m).card = m ^ d := by simp [latticeBox]

/-- The all-ones point $(1, \dots, 1)$ belongs to $\mathcal{S}(m)$ whenever $1 \le m$. -/
theorem const_one_mem_latticeBox (d : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (fun _ : Fin d ↦ 1) ∈ latticeBox d m := mem_latticeBox_iff.mpr fun _ ↦ ⟨le_rfl, hm⟩

/-- For $1 \le m$, the lattice box $\mathcal{S}(m)$ is nonempty. -/
theorem latticeBox_nonempty (d : ℕ) {m : ℕ} (hm : 1 ≤ m) : (latticeBox d m).Nonempty :=
  ⟨fun _ ↦ 1, const_one_mem_latticeBox d hm⟩

/-- Lattice boxes grow monotonically with side length: if $m_1 \le m_2$, then
$\mathcal{S}(m_1) \subseteq \mathcal{S}(m_2)$. -/
theorem latticeBox_mono (d : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    latticeBox d m₁ ⊆ latticeBox d m₂ := fun _ hv ↦
  mem_latticeBox_iff.mpr fun i ↦ ⟨(mem_latticeBox_iff.mp hv i).1,
    (mem_latticeBox_iff.mp hv i).2.trans hm⟩

/-! ### Additive set weights and uniform weight bounds -/

/-- The additive weight $w(\mathcal{U}) = \sum_{v \in \mathcal{U}} w(v)$ of a finite subset
$\mathcal{U} \subseteq \mathbb{N}^d$. -/
def setWeight {d : ℕ} (w : (Fin d → ℕ) → ℝ) (U : Finset (Fin d → ℕ)) : ℝ := ∑ v ∈ U, w v

/-- Unfolding equation for `setWeight`. -/
theorem setWeight_def {d : ℕ} (w : (Fin d → ℕ) → ℝ) (U : Finset (Fin d → ℕ)) :
    setWeight w U = ∑ v ∈ U, w v := by rfl

@[simp]
theorem setWeight_empty {d : ℕ} (w : (Fin d → ℕ) → ℝ) : setWeight w ∅ = 0 := Finset.sum_empty

@[simp]
theorem setWeight_singleton {d : ℕ} (w : (Fin d → ℕ) → ℝ) (v : Fin d → ℕ) :
    setWeight w {v} = w v := Finset.sum_singleton w v

/-- Adding a new point $v \notin \mathcal{U}$ increases `setWeight` by $w(v)$. -/
theorem setWeight_insert {d : ℕ} (w : (Fin d → ℕ) → ℝ) {v : Fin d → ℕ}
    {U : Finset (Fin d → ℕ)} (hv : v ∉ U) :
    setWeight w (insert v U) = w v + setWeight w U := Finset.sum_insert hv

/-- `setWeight` is additive across disjoint finite sets. -/
theorem setWeight_union_disjoint {d : ℕ} (w : (Fin d → ℕ) → ℝ)
    {U₁ U₂ : Finset (Fin d → ℕ)} (h : Disjoint U₁ U₂) :
    setWeight w (U₁ ∪ U₂) = setWeight w U₁ + setWeight w U₂ := Finset.sum_union h

/-- `setWeight` is additive across pairwise disjoint indexed unions. -/
theorem setWeight_biUnion_disjoint {d : ℕ} {ι : Type*} (w : (Fin d → ℕ) → ℝ)
    {I : Finset ι} {F : ι → Finset (Fin d → ℕ)} (h : (I : Set ι).PairwiseDisjoint F) :
    setWeight w (I.biUnion F) = ∑ i ∈ I, setWeight w (F i) := Finset.sum_biUnion h

/-- If weights are nonnegative on $\mathcal{U}_2$, then `setWeight` is monotone with respect to
inclusion $\mathcal{U}_1 \subseteq \mathcal{U}_2$. -/
theorem setWeight_mono_of_nonneg {d : ℕ} {w : (Fin d → ℕ) → ℝ}
    {U₁ U₂ : Finset (Fin d → ℕ)} (hsub : U₁ ⊆ U₂) (hw : ∀ v ∈ U₂, 0 ≤ w v) :
    setWeight w U₁ ≤ setWeight w U₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun v hv _ ↦ hw v hv

/-- The range of vertex weights realized across all nonempty boxes $\mathcal{S}(m)$ ($m \ge 1$). -/
def boxWeightRange (d : ℕ) (w : (Fin d → ℕ) → ℝ) : Set ℝ :=
  {x : ℝ | ∃ m : ℕ, 1 ≤ m ∧ ∃ v ∈ latticeBox d m, w v = x}

/-- Unfolding equation for `boxWeightRange`. -/
theorem boxWeightRange_def (d : ℕ) (w : (Fin d → ℕ) → ℝ) :
    boxWeightRange d w = {x : ℝ | ∃ m : ℕ, 1 ≤ m ∧ ∃ v ∈ latticeBox d m, w v = x} := by rfl

@[simp, grind =]
theorem mem_boxWeightRange_iff {d : ℕ} {w : (Fin d → ℕ) → ℝ} {x : ℝ} :
    x ∈ boxWeightRange d w ↔ ∃ m : ℕ, 1 ≤ m ∧ ∃ v ∈ latticeBox d m, w v = x := by rfl

/-- `boxWeightRange d w` is always nonempty since $(1, \dots, 1) \in \mathcal{S}(1)$. -/
theorem boxWeightRange_nonempty (d : ℕ) (w : (Fin d → ℕ) → ℝ) : (boxWeightRange d w).Nonempty :=
  ⟨w (fun _ ↦ 1), 1, le_rfl, fun _ ↦ 1, const_one_mem_latticeBox d le_rfl, rfl⟩

/-- `boxWeightRange d w` coincides with the image of $w$ on the positive integer orthant. -/
theorem mem_boxWeightRange_iff_exists_positiveGridPoint {d : ℕ} {w : (Fin d → ℕ) → ℝ} {x : ℝ} :
    x ∈ boxWeightRange d w ↔ ∃ v : Fin d → ℕ, IsPositiveGridPoint v ∧ w v = x :=
  ⟨fun ⟨_, _, v, hv, h⟩ ↦ ⟨v, isPositiveGridPoint_of_mem_latticeBox hv, h⟩,
    fun ⟨v, hv, h⟩ ↦ ⟨max 1 (Finset.univ.sup v), le_max_left _ _, v,
      mem_latticeBox_iff.mpr fun i ↦
        ⟨hv i, (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)⟩, h⟩⟩

/-- The minimum vertex weight $\min_{v \in \mathcal{S}(m)} w(v)$ on the nonempty box
$\mathcal{S}(m)$ for $m \ge 1$. -/
def boxMinWeight (d m : ℕ) (hm : 1 ≤ m) (w : (Fin d → ℕ) → ℝ) : ℝ :=
  (latticeBox d m).inf' (latticeBox_nonempty d hm) w

/-- Unfolding equation for `boxMinWeight`. -/
theorem boxMinWeight_def (d m : ℕ) (hm : 1 ≤ m) (w : (Fin d → ℕ) → ℝ) :
    boxMinWeight d m hm w = (latticeBox d m).inf' (latticeBox_nonempty d hm) w := by rfl

/-- The maximum vertex weight $\max_{v \in \mathcal{S}(m)} w(v)$ on the nonempty box
$\mathcal{S}(m)$ for $m \ge 1$. -/
def boxMaxWeight (d m : ℕ) (hm : 1 ≤ m) (w : (Fin d → ℕ) → ℝ) : ℝ :=
  (latticeBox d m).sup' (latticeBox_nonempty d hm) w

/-- Unfolding equation for `boxMaxWeight`. -/
theorem boxMaxWeight_def (d m : ℕ) (hm : 1 ≤ m) (w : (Fin d → ℕ) → ℝ) :
    boxMaxWeight d m hm w = (latticeBox d m).sup' (latticeBox_nonempty d hm) w := by rfl

/-- Uniform weight-bound hypothesis stating that $1$ is the greatest lower bound and $\beta$ is the
least upper bound of all vertex weights across $\mathcal{S}(m)$ for $m \ge 1$. -/
def HasWeightBounds (d : ℕ) (w : (Fin d → ℕ) → ℝ) (β : ℝ) : Prop :=
  IsGLB (boxWeightRange d w) 1 ∧ IsLUB (boxWeightRange d w) β

/-- Unfolding equation for `HasWeightBounds`. -/
theorem hasWeightBounds_def (d : ℕ) (w : (Fin d → ℕ) → ℝ) (β : ℝ) :
    HasWeightBounds d w β = (IsGLB (boxWeightRange d w) 1 ∧ IsLUB (boxWeightRange d w) β) := by rfl

@[simp, grind =]
theorem hasWeightBounds_iff {d : ℕ} {w : (Fin d → ℕ) → ℝ} {β : ℝ} :
    HasWeightBounds d w β ↔ IsGLB (boxWeightRange d w) 1 ∧ IsLUB (boxWeightRange d w) β := by rfl

/-- `HasWeightBounds d w β` is equivalent to the nested extrema formulation
$\inf_{m \ge 1} \min_{v \in \mathcal{S}(m)} w(v) = 1$ and
$\sup_{m \ge 1} \max_{v \in \mathcal{S}(m)} w(v) = \beta$. -/
theorem hasWeightBounds_iff_boxMinMax (d : ℕ) (w : (Fin d → ℕ) → ℝ) (β : ℝ) :
    HasWeightBounds d w β ↔
      IsGLB (Set.range (fun m : {m : ℕ // 1 ≤ m} ↦ boxMinWeight d m.1 m.2 w)) 1 ∧
        IsLUB (Set.range (fun m : {m : ℕ // 1 ≤ m} ↦ boxMaxWeight d m.1 m.2 w)) β := by
  have hlow : lowerBounds (boxWeightRange d w) =
      lowerBounds (Set.range (fun m : {m : ℕ // 1 ≤ m} ↦ boxMinWeight d m.1 m.2 w)) := by
    ext a; refine ⟨?_, ?_⟩
    · rintro h _ ⟨⟨m, hm⟩, rfl⟩; dsimp only
      exact (Finset.le_inf'_iff _ _).mpr fun v hv ↦ h ⟨m, hm, v, hv, rfl⟩
    · rintro h _ ⟨m, hm, v, hv, rfl⟩
      have hmin : a ≤ boxMinWeight d m hm w := h ⟨⟨m, hm⟩, rfl⟩
      rw [boxMinWeight_def, Finset.le_inf'_iff] at hmin; exact hmin v hv
  have hupp : upperBounds (boxWeightRange d w) =
      upperBounds (Set.range (fun m : {m : ℕ // 1 ≤ m} ↦ boxMaxWeight d m.1 m.2 w)) := by
    ext b; refine ⟨?_, ?_⟩
    · rintro h _ ⟨⟨m, hm⟩, rfl⟩; dsimp only
      exact (Finset.sup'_le_iff _ _).mpr fun v hv ↦ h ⟨m, hm, v, hv, rfl⟩
    · rintro h _ ⟨m, hm, v, hv, rfl⟩
      have hmax : boxMaxWeight d m hm w ≤ b := h ⟨⟨m, hm⟩, rfl⟩
      rw [boxMaxWeight_def, Finset.sup'_le_iff] at hmax; exact hmax v hv
  simp only [HasWeightBounds, IsGLB, IsLUB, hlow, hupp]

/-- Under `HasWeightBounds d w β`, `boxWeightRange d w` is bounded below. -/
theorem HasWeightBounds.bddBelow {d : ℕ} {w : (Fin d → ℕ) → ℝ} {β : ℝ}
    (hw : HasWeightBounds d w β) : BddBelow (boxWeightRange d w) := hw.1.bddBelow

/-- Under `HasWeightBounds d w β`, `boxWeightRange d w` is bounded above. -/
theorem HasWeightBounds.bddAbove {d : ℕ} {w : (Fin d → ℕ) → ℝ} {β : ℝ}
    (hw : HasWeightBounds d w β) : BddAbove (boxWeightRange d w) := hw.2.bddAbove

/-- Under `HasWeightBounds d w β`, the infimum `sInf (boxWeightRange d w)` equals $1$. -/
theorem HasWeightBounds.csInf_eq {d : ℕ} {w : (Fin d → ℕ) → ℝ} {β : ℝ}
    (hw : HasWeightBounds d w β) : sInf (boxWeightRange d w) = 1 :=
  hw.1.csInf_eq (boxWeightRange_nonempty d w)

/-- Under `HasWeightBounds d w β`, the supremum `sSup (boxWeightRange d w)` equals $\beta$. -/
theorem HasWeightBounds.csSup_eq {d : ℕ} {w : (Fin d → ℕ) → ℝ} {β : ℝ}
    (hw : HasWeightBounds d w β) : sSup (boxWeightRange d w) = β :=
  hw.2.csSup_eq (boxWeightRange_nonempty d w)

/-- Under `HasWeightBounds d w β`, every vertex $v \in \mathcal{S}(m)$ ($m \ge 1$) satisfies
$1 \le w(v) \le \beta$. -/
theorem HasWeightBounds.bounds_of_mem_latticeBox {d m : ℕ} {w : (Fin d → ℕ) → ℝ} {β : ℝ}
    (hw : HasWeightBounds d w β) (hm : 1 ≤ m) {v : Fin d → ℕ} (hv : v ∈ latticeBox d m) :
    1 ≤ w v ∧ w v ≤ β := ⟨hw.1.1 ⟨m, hm, v, hv, rfl⟩, hw.2.1 ⟨m, hm, v, hv, rfl⟩⟩

/-- Under `HasWeightBounds d w β`, every positive grid point $v \in \{1, 2, \dots\}^d$ satisfies
$1 \le w(v) \le \beta$. -/
theorem HasWeightBounds.bounds_of_isPositiveGridPoint {d : ℕ} {w : (Fin d → ℕ) → ℝ} {β : ℝ}
    (hw : HasWeightBounds d w β) {v : Fin d → ℕ} (hv : IsPositiveGridPoint v) :
    1 ≤ w v ∧ w v ≤ β :=
  have hmem := mem_boxWeightRange_iff_exists_positiveGridPoint.mpr ⟨v, hv, rfl⟩
  ⟨hw.1.1 hmem, hw.2.1 hmem⟩

/-- Under `HasWeightBounds d w β`, every vertex $v \in \mathcal{S}(m)$ ($m \ge 1$) has strictly
positive weight $0 < w(v)$. -/
theorem HasWeightBounds.weight_pos {d m : ℕ} {w : (Fin d → ℕ) → ℝ} {β : ℝ}
    (hw : HasWeightBounds d w β) (hm : 1 ≤ m) {v : Fin d → ℕ} (hv : v ∈ latticeBox d m) :
    0 < w v := lt_of_lt_of_le zero_lt_one (hw.bounds_of_mem_latticeBox hm hv).1

/-- Under `HasWeightBounds d w β`, the upper weight bound satisfies $1 \le \beta$. -/
theorem HasWeightBounds.one_le {d : ℕ} {w : (Fin d → ℕ) → ℝ} {β : ℝ}
    (hw : HasWeightBounds d w β) : 1 ≤ β :=
  have h := hw.bounds_of_mem_latticeBox (m := 1) le_rfl (const_one_mem_latticeBox d le_rfl)
  h.1.trans h.2

/-- Under `HasWeightBounds d w β`, the upper weight bound is strictly positive ($0 < \beta$). -/
theorem HasWeightBounds.pos {d : ℕ} {w : (Fin d → ℕ) → ℝ} {β : ℝ}
    (hw : HasWeightBounds d w β) : 0 < β := lt_of_lt_of_le zero_lt_one hw.one_le

/-! ### Representative codes and minimum representative code size -/

/-- A subset $\mathcal{B} \subseteq \mathcal{S}(m)$ is an $\varepsilon$-representative code if
$\mathcal{B} \cap \mathcal{U} \ne \emptyset$ for every $\mathcal{U} \subseteq \mathcal{S}(m)$ of
weight $w(\mathcal{U}) \ge \varepsilon m^d$. -/
def IsEpsRepresentativeCode (d m : ℕ) (w : (Fin d → ℕ) → ℝ) (ε : ℝ)
    (B : Finset (Fin d → ℕ)) : Prop :=
  B ⊆ latticeBox d m ∧
    ∀ U ⊆ latticeBox d m, ε * (m : ℝ) ^ d ≤ setWeight w U → (B ∩ U).Nonempty

/-- Unfolding equation for `IsEpsRepresentativeCode`. -/
theorem isEpsRepresentativeCode_def (d m : ℕ) (w : (Fin d → ℕ) → ℝ) (ε : ℝ)
    (B : Finset (Fin d → ℕ)) :
    IsEpsRepresentativeCode d m w ε B =
      (B ⊆ latticeBox d m ∧
        ∀ U ⊆ latticeBox d m, ε * (m : ℝ) ^ d ≤ setWeight w U → (B ∩ U).Nonempty) := by rfl

@[simp, grind =]
theorem isEpsRepresentativeCode_iff {d m : ℕ} {w : (Fin d → ℕ) → ℝ} {ε : ℝ}
    {B : Finset (Fin d → ℕ)} :
    IsEpsRepresentativeCode d m w ε B ↔
      B ⊆ latticeBox d m ∧
        ∀ U ⊆ latticeBox d m, ε * (m : ℝ) ^ d ≤ setWeight w U → (B ∩ U).Nonempty := by rfl

/-- For $1 \le m$ and $0 < \varepsilon$, the full lattice box $\mathcal{S}(m)$ is itself an
$\varepsilon$-representative code. -/
theorem isEpsRepresentativeCode_latticeBox (d : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (w : (Fin d → ℕ) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsEpsRepresentativeCode d m w ε (latticeBox d m) := by
  refine ⟨Finset.Subset.rfl, fun U hU hwU ↦ ?_⟩
  rw [Finset.inter_eq_right.mpr hU, Finset.nonempty_iff_ne_empty]
  rintro rfl
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpos : 0 < ε * (m : ℝ) ^ d := by positivity
  simp only [setWeight_empty] at hwU; linarith

/-- The minimum cardinality $b_m$ of an $\varepsilon$-representative code in $\mathcal{S}(m)$. -/
noncomputable def minRepCodeSize (d m : ℕ) (w : (Fin d → ℕ) → ℝ) (ε : ℝ) : ℕ :=
  sInf {k : ℕ | ∃ B : Finset (Fin d → ℕ), IsEpsRepresentativeCode d m w ε B ∧ B.card = k}

/-- Unfolding equation for `minRepCodeSize`. -/
theorem minRepCodeSize_def (d m : ℕ) (w : (Fin d → ℕ) → ℝ) (ε : ℝ) :
    minRepCodeSize d m w ε =
      sInf {k : ℕ | ∃ B : Finset (Fin d → ℕ), IsEpsRepresentativeCode d m w ε B ∧ B.card = k} := by
  rfl

/-- Every $\varepsilon$-representative code in $\mathcal{S}(m)$ has cardinality at least
`minRepCodeSize d m w ε`. -/
theorem minRepCodeSize_le_card {d m : ℕ} {w : (Fin d → ℕ) → ℝ} {ε : ℝ}
    {B : Finset (Fin d → ℕ)} (hB : IsEpsRepresentativeCode d m w ε B) :
    minRepCodeSize d m w ε ≤ B.card := Nat.sInf_le ⟨B, hB, rfl⟩

/-- For $1 \le m$ and $0 < \varepsilon$, the minimum size `minRepCodeSize d m w ε` is attained by
some $\varepsilon$-representative code $\mathcal{B} \subseteq \mathcal{S}(m)$. -/
theorem exists_isEpsRepresentativeCode_card_eq {d m : ℕ} (hm : 1 ≤ m)
    (w : (Fin d → ℕ) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Finset (Fin d → ℕ),
      IsEpsRepresentativeCode d m w ε B ∧ B.card = minRepCodeSize d m w ε :=
  Nat.sInf_mem (s := {k : ℕ | ∃ B, IsEpsRepresentativeCode d m w ε B ∧ B.card = k})
    ⟨(latticeBox d m).card, latticeBox d m, isEpsRepresentativeCode_latticeBox d hm w hε, rfl⟩

/-- For $1 \le m$ and $0 < \varepsilon$, the minimum representative code size is at most $m^d$. -/
theorem minRepCodeSize_le_pow {d m : ℕ} (hm : 1 ≤ m) (w : (Fin d → ℕ) → ℝ)
    {ε : ℝ} (hε : 0 < ε) : minRepCodeSize d m w ε ≤ m ^ d := by
  simpa only [card_latticeBox] using
    minRepCodeSize_le_card (isEpsRepresentativeCode_latticeBox d hm w hε)

/-! ### Coordinatewise antitone weights -/

/-- A weight function $w$ on the positive integer orthant is coordinatewise antitone if whenever
$u, v \in \{1, 2, \dots\}^d$ agree in every coordinate $j \ne i$ and $u_i > v_i$, one has
$w(u) \le w(v)$. -/
def IsCoordAntitoneWeight (d : ℕ) (w : (Fin d → ℕ) → ℝ) : Prop :=
  ∀ ⦃u v : Fin d → ℕ⦄, IsPositiveGridPoint u → IsPositiveGridPoint v →
    ∀ i : Fin d, (∀ j : Fin d, j ≠ i → u j = v j) → v i < u i → w u ≤ w v

/-- Unfolding equation for `IsCoordAntitoneWeight`. -/
theorem isCoordAntitoneWeight_def (d : ℕ) (w : (Fin d → ℕ) → ℝ) :
    IsCoordAntitoneWeight d w =
      (∀ ⦃u v : Fin d → ℕ⦄, IsPositiveGridPoint u → IsPositiveGridPoint v →
        ∀ i : Fin d, (∀ j : Fin d, j ≠ i → u j = v j) → v i < u i → w u ≤ w v) := by rfl

@[simp, grind =]
theorem isCoordAntitoneWeight_iff {d : ℕ} {w : (Fin d → ℕ) → ℝ} :
    IsCoordAntitoneWeight d w ↔
      ∀ ⦃u v : Fin d → ℕ⦄, IsPositiveGridPoint u → IsPositiveGridPoint v →
        ∀ i : Fin d, (∀ j : Fin d, j ≠ i → u j = v j) → v i < u i → w u ≤ w v := by rfl

/-- If $w$ is coordinatewise antitone on the positive integer orthant, $v \in \{1, 2, \dots\}^d$,
and $v_i \le u_i$ for every coordinate $i$, then $w(u) \le w(v)$. -/
theorem IsCoordAntitoneWeight.le_of_pointwise_le {d : ℕ} {w : (Fin d → ℕ) → ℝ}
    (hmono : IsCoordAntitoneWeight d w) {u v : Fin d → ℕ}
    (hv : IsPositiveGridPoint v) (hvu : ∀ i : Fin d, v i ≤ u i) : w u ≤ w v := by
  let interp : Finset (Fin d) → Fin d → ℕ := fun S j ↦ if j ∈ S then u j else v j
  have hinterp_pos : ∀ S : Finset (Fin d), IsPositiveGridPoint (interp S) := fun S j ↦ by
    dsimp [interp]
    split_ifs
    · exact (hv j).trans (hvu j)
    · exact hv j
  have hstep : ∀ S : Finset (Fin d), w (interp S) ≤ w v := fun S ↦ by
    induction S using Finset.induction_on with
    | empty =>
      have hemp : interp ∅ = v := by ext j; simp [interp]
      rw [hemp]
    | @insert i S hiS ih =>
      have hdiff : ∀ j : Fin d, j ≠ i → interp (insert i S) j = interp S j :=
        fun j hji ↦ by simp [interp, hji]
      have hval_old : interp S i = v i := by simp [interp, hiS]
      have hval_new : interp (insert i S) i = u i := by simp [interp]
      rcases eq_or_lt_of_le (hvu i) with h_eq | h_lt
      · have heq_fun : interp (insert i S) = interp S := by
          ext j
          by_cases hji : j = i
          · subst hji; rw [hval_new, hval_old, h_eq]
          · exact hdiff j hji
        rw [heq_fun]; exact ih
      · have h_lt' : interp S i < interp (insert i S) i := by rw [hval_old, hval_new]; exact h_lt
        exact (hmono (hinterp_pos (insert i S)) (hinterp_pos S) i hdiff h_lt').trans ih
  have huniv : interp Finset.univ = u := by ext j; simp [interp]
  simpa only [huniv] using hstep Finset.univ

/-! ### Finite-$m$ minimum representative code size bounds -/

/-- Pointwise finite-box cardinality bounds on `minRepCodeSize d m w ε`: if $1 \le m$,
$0 < \varepsilon < 1$, $1 \le \beta$, and $1 \le w(v) \le \beta$ for all $v \in \mathcal{S}(m)$,
then $m^d (1 - \varepsilon) \le b_m \le m^d (1 - \varepsilon / \beta) + 1$. -/
theorem minRepCodeSize_bounds_of_one_le {d m : ℕ} {w : (Fin d → ℕ) → ℝ} {ε β : ℝ}
    (hm : 1 ≤ m) (hε0 : 0 < ε) (hε1 : ε < 1) (hβ : 1 ≤ β)
    (hw : ∀ v ∈ latticeBox d m, 1 ≤ w v ∧ w v ≤ β) :
    (m : ℝ) ^ d * (1 - ε) ≤ (minRepCodeSize d m w ε : ℝ) ∧
      (minRepCodeSize d m w ε : ℝ) ≤ (m : ℝ) ^ d * (1 - ε / β) + 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmd_pos : (0 : ℝ) < (m : ℝ) ^ d := by positivity
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  constructor
  · obtain ⟨B, hB, hBcard⟩ := exists_isEpsRepresentativeCode_card_eq hm w hε0
    let U := latticeBox d m \ B
    have hwU_lt : setWeight w U < ε * (m : ℝ) ^ d := by
      by_contra hge; push Not at hge
      have hne := hB.2 U Finset.sdiff_subset hge
      rw [Finset.inter_sdiff_self B (latticeBox d m)] at hne
      exact Finset.not_nonempty_empty hne
    have hUcard_le : (U.card : ℝ) ≤ setWeight w U := by
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, setWeight_def] using
        Finset.sum_le_sum fun v hv ↦ (hw v (Finset.sdiff_subset hv)).1
    have hsum_real : (U.card : ℝ) + (minRepCodeSize d m w ε : ℝ) = (m : ℝ) ^ d := by
      rw [← hBcard]
      exact_mod_cast (Finset.card_sdiff_add_card_eq_card hB.1).trans (card_latticeBox d m)
    linarith
  · let C := (latticeBox d m).powerset.filter fun T ↦ setWeight w T < ε * (m : ℝ) ^ d
    have hC_ne : C.Nonempty := ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.empty_mem_powerset _, by simp only [setWeight_empty]; positivity⟩⟩
    obtain ⟨T, hT_mem, hT_max⟩ := Finset.exists_max_image C Finset.card hC_ne
    rcases Finset.mem_filter.mp hT_mem with ⟨hT_pow, hT_wt⟩
    have hT_sub : T ⊆ latticeBox d m := Finset.mem_powerset.mp hT_pow
    let B := latticeBox d m \ T
    have hB_rep : IsEpsRepresentativeCode d m w ε B := by
      refine ⟨Finset.sdiff_subset, fun U hU hwU ↦ ?_⟩
      by_contra hnot; rw [Finset.not_nonempty_iff_eq_empty] at hnot
      have hUT : U ⊆ T := fun v hvU ↦ by
        by_contra hvT
        have hvB : v ∈ B ∩ U := Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hU hvU, hvT⟩, hvU⟩
        rw [hnot] at hvB; exact Finset.notMem_empty v hvB
      have hwU_le : setWeight w U ≤ setWeight w T :=
        setWeight_mono_of_nonneg hUT fun v hv ↦ zero_le_one.trans (hw v (hT_sub hv)).1
      linarith
    have hB_le : minRepCodeSize d m w ε ≤ B.card := minRepCodeSize_le_card hB_rep
    have hsum_card : B.card + T.card = m ^ d :=
      (Finset.card_sdiff_add_card_eq_card hT_sub).trans (card_latticeBox d m)
    have hBox_wt : (m : ℝ) ^ d ≤ setWeight w (latticeBox d m) := by
      simpa only [card_latticeBox, Nat.cast_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
        setWeight_def] using Finset.sum_le_sum fun v hv ↦ (hw v hv).1
    have hB_ne : B.Nonempty := Finset.sdiff_nonempty.mpr fun hBox_sub ↦ by
      rw [Finset.Subset.antisymm hT_sub hBox_sub] at hT_wt
      have : ε * (m : ℝ) ^ d < 1 * (m : ℝ) ^ d := mul_lt_mul_of_pos_right hε1 hmd_pos
      linarith
    obtain ⟨v₀, hv₀B⟩ := hB_ne
    rcases Finset.mem_sdiff.mp hv₀B with ⟨hv₀_box, hv₀_not_T⟩
    let T' := insert v₀ T
    have hT'_sub : T' ⊆ latticeBox d m := Finset.insert_subset hv₀_box hT_sub
    have hT'_not_C : T' ∉ C := fun hmem ↦ by
      have hle := hT_max T' hmem
      have hcard : T'.card = T.card + 1 := Finset.card_insert_of_notMem hv₀_not_T
      omega
    have hT'_ge : ε * (m : ℝ) ^ d ≤ setWeight w T' := by
      by_contra hlt; push Not at hlt
      exact hT'_not_C (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT'_sub, hlt⟩)
    have hT'_ub : setWeight w T' ≤ ((T.card : ℝ) + 1) * β := by
      have hcard : (T'.card : ℝ) = (T.card : ℝ) + 1 := by
        exact_mod_cast Finset.card_insert_of_notMem hv₀_not_T
      have hsum : setWeight w T' ≤ (T'.card : ℝ) * β := by
        simpa only [Finset.sum_const, nsmul_eq_mul, setWeight_def] using
          Finset.sum_le_sum fun v hv ↦ (hw v (hT'_sub hv)).2
      rwa [hcard] at hsum
    have hT_lb : (m : ℝ) ^ d * (ε / β) - 1 ≤ (T.card : ℝ) := by
      have hdiv : ε * (m : ℝ) ^ d / β ≤ (T.card : ℝ) + 1 :=
        (div_le_iff₀ hβ_pos).mpr (hT'_ge.trans hT'_ub)
      have heq : ε * (m : ℝ) ^ d / β = (m : ℝ) ^ d * (ε / β) := by ring
      linarith
    have h1 : (minRepCodeSize d m w ε : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB_le
    have h2 : (B.card : ℝ) + (T.card : ℝ) = (m : ℝ) ^ d := by exact_mod_cast hsum_card
    have hgoal : (m : ℝ) ^ d - ((m : ℝ) ^ d * (ε / β) - 1) =
        (m : ℝ) ^ d * (1 - ε / β) + 1 := by ring
    linarith

/-- Under `HasWeightBounds d w β` with explicit $1 \le \beta$, for every $m \ge 1$ and
$0 < \varepsilon < 1$, the minimum $\varepsilon$-representative code size $b_m$ satisfies
$m^d (1 - \varepsilon) \le b_m \le m^d (1 - \varepsilon / \beta) + 1$. -/
theorem minRepCodeSize_bounds_of_hasWeightBounds {d m : ℕ} {w : (Fin d → ℕ) → ℝ} {ε β : ℝ}
    (hm : 1 ≤ m) (hε0 : 0 < ε) (hε1 : ε < 1) (hβ : 1 ≤ β) (hw : HasWeightBounds d w β) :
    (m : ℝ) ^ d * (1 - ε) ≤ (minRepCodeSize d m w ε : ℝ) ∧
      (minRepCodeSize d m w ε : ℝ) ≤ (m : ℝ) ^ d * (1 - ε / β) + 1 :=
  minRepCodeSize_bounds_of_one_le hm hε0 hε1 hβ fun _ hv ↦ hw.bounds_of_mem_latticeBox hm hv

/-- Under `HasWeightBounds d w β`, for every $m \ge 1$ and $0 < \varepsilon < 1$, the minimum
$\varepsilon$-representative code size $b_m$ satisfies
$m^d (1 - \varepsilon) \le b_m \le m^d (1 - \varepsilon / \beta) + 1$. -/
theorem minRepCodeSize_bounds {d m : ℕ} {w : (Fin d → ℕ) → ℝ} {ε β : ℝ}
    (hm : 1 ≤ m) (hε0 : 0 < ε) (hε1 : ε < 1) (hw : HasWeightBounds d w β) :
    (m : ℝ) ^ d * (1 - ε) ≤ (minRepCodeSize d m w ε : ℝ) ∧
      (minRepCodeSize d m w ε : ℝ) ≤ (m : ℝ) ^ d * (1 - ε / β) + 1 :=
  minRepCodeSize_bounds_of_hasWeightBounds hm hε0 hε1 hw.one_le hw

/-! ### Block-tiling subadditivity and asymptotic representative code density -/

/-- The asymptotic representative code density
$\lambda = \inf_{m \ge 1} b_m / m^d \in \mathbb{R}$. -/
noncomputable def repCodeDensity (d : ℕ) (w : (Fin d → ℕ) → ℝ) (ε : ℝ) : ℝ :=
  ⨅ m : {m : ℕ // 1 ≤ m}, (minRepCodeSize d m.1 w ε : ℝ) / (m.1 : ℝ) ^ d

/-- Unfolding equation for `repCodeDensity`. -/
theorem repCodeDensity_def (d : ℕ) (w : (Fin d → ℕ) → ℝ) (ε : ℝ) :
    repCodeDensity d w ε =
      ⨅ m : {m : ℕ // 1 ≤ m}, (minRepCodeSize d m.1 w ε : ℝ) / (m.1 : ℝ) ^ d := by rfl

/-- The family of normalized minimum code sizes $\{b_m / m^d : m \ge 1\}$ is bounded below. -/
theorem bddBelow_repCodeDensity (d : ℕ) (w : (Fin d → ℕ) → ℝ) (ε : ℝ) :
    BddBelow (Set.range (fun m : {m : ℕ // 1 ≤ m} ↦
      (minRepCodeSize d m.1 w ε : ℝ) / (m.1 : ℝ) ^ d)) := by
  refine ⟨0, ?_⟩; rintro _ ⟨m, rfl⟩; positivity

/-- Under `HasWeightBounds d w β` and $0 < \varepsilon < 1$, $1 - \varepsilon$ is a lower bound on
$\{b_m / m^d : m \ge 1\}$. -/
theorem one_sub_mem_lowerBounds_repCodeDensity {d : ℕ} {w : (Fin d → ℕ) → ℝ} {ε β : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hw : HasWeightBounds d w β) :
    1 - ε ∈ lowerBounds (Set.range (fun m : {m : ℕ // 1 ≤ m} ↦
      (minRepCodeSize d m.1 w ε : ℝ) / (m.1 : ℝ) ^ d)) := by
  rintro _ ⟨⟨m, hm⟩, rfl⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmd_pos : (0 : ℝ) < (m : ℝ) ^ d := by positivity
  have hlb := (minRepCodeSize_bounds hm hε0 hε1 hw).1
  exact (le_div_iff₀ hmd_pos).mpr (by linarith)

/-- For every $m \ge 1$, `repCodeDensity d w ε` is at most $b_m / m^d$. -/
theorem repCodeDensity_le (d : ℕ) {m : ℕ} (hm : 1 ≤ m) (w : (Fin d → ℕ) → ℝ) (ε : ℝ) :
    repCodeDensity d w ε ≤ (minRepCodeSize d m w ε : ℝ) / (m : ℝ) ^ d :=
  ciInf_le (bddBelow_repCodeDensity d w ε) ⟨m, hm⟩

/-- Under $1 \le d$, $0 < \varepsilon < 1$, and `HasWeightBounds d w β`, the asymptotic density
satisfies $1 - \varepsilon \le \lambda \le 1 - \varepsilon / \beta$. -/
theorem repCodeDensity_bounds {d : ℕ} {w : (Fin d → ℕ) → ℝ} {ε β : ℝ}
    (hd : 1 ≤ d) (hε0 : 0 < ε) (hε1 : ε < 1) (hw : HasWeightBounds d w β) :
    1 - ε ≤ repCodeDensity d w ε ∧ repCodeDensity d w ε ≤ 1 - ε / β := by
  have : Nonempty {m : ℕ // 1 ≤ m} := ⟨⟨1, le_rfl⟩⟩
  refine ⟨le_ciInf fun m ↦ one_sub_mem_lowerBounds_repCodeDensity hε0 hε1 hw ⟨m, rfl⟩, ?_⟩
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  obtain ⟨m, hmδ⟩ := exists_nat_gt (max 1 (1 / δ))
  have hm1_real : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hmδ
  have hm : 1 ≤ m := by
    have : 0 < m := by exact_mod_cast (zero_lt_one.trans hm1_real)
    omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans hm1_real
  have hmd_pos : (0 : ℝ) < (m : ℝ) ^ d := by positivity
  have hm_le_md : (m : ℝ) ≤ (m : ℝ) ^ d := by
    simpa only [pow_one] using pow_le_pow_right₀ hm1_real.le hd
  have h1 : 1 / δ < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hmδ
  have h2 : 1 / (m : ℝ) < δ :=
    (div_lt_iff₀ hm_pos).mpr ((div_lt_iff₀ hδ).mp h1 |>.trans_eq (mul_comm _ _))
  have hinv_lt : 1 / (m : ℝ) ^ d < δ := (one_div_le_one_div_of_le hm_pos hm_le_md).trans_lt h2
  have hub := (minRepCodeSize_bounds hm hε0 hε1 hw).2
  have hdiv : (minRepCodeSize d m w ε : ℝ) / (m : ℝ) ^ d ≤ (1 - ε / β) + 1 / (m : ℝ) ^ d := by
    rw [div_le_iff₀ hmd_pos]
    have : ((1 - ε / β) + 1 / (m : ℝ) ^ d) * (m : ℝ) ^ d = (m : ℝ) ^ d * (1 - ε / β) + 1 := by
      field_simp [hmd_pos.ne']
    linarith
  exact (repCodeDensity_le d hm w ε).trans_lt (by linarith)

/-- Under $1 \le d$, $0 < \varepsilon < 1$, and `HasWeightBounds d w β`, the asymptotic density
$\lambda$ lies strictly between $0$ and $1$. -/
theorem repCodeDensity_pos_and_lt_one {d : ℕ} {w : (Fin d → ℕ) → ℝ} {ε β : ℝ}
    (hd : 1 ≤ d) (hε0 : 0 < ε) (hε1 : ε < 1) (hw : HasWeightBounds d w β) :
    0 < repCodeDensity d w ε ∧ repCodeDensity d w ε < 1 := by
  obtain ⟨hlb, hub⟩ := repCodeDensity_bounds hd hε0 hε1 hw
  have hdiv_pos : 0 < ε / β := div_pos hε0 hw.pos
  exact ⟨by linarith, by linarith⟩

private def blockIndices (d k : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun _ : Fin d ↦ Finset.range k)

private theorem mem_blockIndices_iff {d k : ℕ} {a : Fin d → ℕ} :
    a ∈ blockIndices d k ↔ ∀ i : Fin d, a i < k := by simp [blockIndices]

private theorem card_blockIndices (d k : ℕ) : (blockIndices d k).card = k ^ d := by
  simp [blockIndices]

private def shiftPoint {d : ℕ} (r : ℕ) (a v : Fin d → ℕ) : Fin d → ℕ := fun i ↦ a i * r + v i

private theorem shiftPoint_injective {d : ℕ} (r : ℕ) (a : Fin d → ℕ) :
    Function.Injective (shiftPoint r a) := fun _ _ h ↦ by
  ext i; have hi := congr_fun h i; dsimp [shiftPoint] at hi; omega

private def shiftSet {d : ℕ} (r : ℕ) (a : Fin d → ℕ) (S : Finset (Fin d → ℕ)) :
    Finset (Fin d → ℕ) := S.image (shiftPoint r a)

private theorem card_shiftSet {d : ℕ} (r : ℕ) (a : Fin d → ℕ) (S : Finset (Fin d → ℕ)) :
    (shiftSet r a S).card = S.card := Finset.card_image_of_injective S (shiftPoint_injective r a)

private def blockCoord {d : ℕ} (r : ℕ) (u : Fin d → ℕ) : Fin d → ℕ := fun i ↦ (u i - 1) / r
private def localCoord {d : ℕ} (r : ℕ) (u : Fin d → ℕ) : Fin d → ℕ := fun i ↦ (u i - 1) % r + 1

private theorem shiftPoint_blockCoord_localCoord {d r : ℕ} {u : Fin d → ℕ}
    (hu : IsPositiveGridPoint u) : shiftPoint r (blockCoord r u) (localCoord r u) = u := by
  ext i; have hui := hu i; have hdiv := Nat.div_add_mod' (u i - 1) r
  dsimp [shiftPoint, blockCoord, localCoord]; omega

private theorem blockCoord_of_shiftPoint {d r : ℕ} {a v : Fin d → ℕ} (hv : v ∈ latticeBox d r) :
    blockCoord r (shiftPoint r a v) = a := by
  ext i; obtain ⟨hv1, hvr⟩ := mem_latticeBox_iff.mp hv i
  have hr_pos : 0 < r := lt_of_lt_of_le Nat.zero_lt_one (hv1.trans hvr)
  have hlt : v i - 1 < r := by omega
  have hsub : a i * r + v i - 1 = (v i - 1) + a i * r := by omega
  dsimp [blockCoord, shiftPoint]
  rw [hsub, Nat.mul_comm (a i) r, Nat.add_mul_div_left _ _ hr_pos, Nat.div_eq_of_lt hlt, zero_add]

private theorem biUnion_shiftSet_latticeBox {d k r : ℕ} (hr : 1 ≤ r) :
    (blockIndices d k).biUnion (fun a ↦ shiftSet r a (latticeBox d r)) = latticeBox d (k * r) := by
  ext u; simp only [Finset.mem_biUnion, shiftSet, Finset.mem_image]; constructor
  · rintro ⟨a, ha, v, hv, rfl⟩; refine mem_latticeBox_iff.mpr fun i ↦ ?_
    have hai : a i < k := mem_blockIndices_iff.mp ha i
    obtain ⟨hv1, hvr⟩ := mem_latticeBox_iff.mp hv i
    dsimp [shiftPoint]; refine ⟨by omega, ?_⟩
    calc
      a i * r + v i ≤ a i * r + r := by omega
      _ = (a i + 1) * r := by ring
      _ ≤ k * r := Nat.mul_le_mul_right r hai
  · intro hu
    refine ⟨blockCoord r u, mem_blockIndices_iff.mpr fun i ↦ ?_,
      localCoord r u, mem_latticeBox_iff.mpr fun i ↦ ?_,
      shiftPoint_blockCoord_localCoord (isPositiveGridPoint_of_mem_latticeBox hu)⟩
    · obtain ⟨hu1, hukr⟩ := mem_latticeBox_iff.mp hu i
      exact (Nat.div_lt_iff_lt_mul hr).mpr (by omega)
    · have hmod : (u i - 1) % r < r := Nat.mod_lt _ hr
      dsimp [localCoord]; omega

private theorem pairwiseDisjoint_shiftSet_latticeBox (d k r : ℕ) :
    (blockIndices d k : Set (Fin d → ℕ)).PairwiseDisjoint
      (fun a ↦ shiftSet r a (latticeBox d r)) := by
  intro a₁ _ a₂ _ hne
  change Disjoint (shiftSet r a₁ (latticeBox d r)) (shiftSet r a₂ (latticeBox d r))
  rw [Finset.disjoint_left]; intro u hu₁ hu₂
  rcases Finset.mem_image.mp hu₁ with ⟨v₁, hv₁, rfl⟩
  rcases Finset.mem_image.mp hu₂ with ⟨v₂, hv₂, heq⟩
  have h1 := blockCoord_of_shiftPoint (a := a₁) hv₁
  have h2 := blockCoord_of_shiftPoint (a := a₂) hv₂
  rw [heq, h1] at h2; exact hne h2

/-- $d$-dimensional block-tiling subadditive bound: for $1 \le r \le m$, $0 < \varepsilon$, and a
coordinatewise antitone weight $w$, tiling $\mathcal{S}(\lfloor m / r \rfloor r)$ by
$\lfloor m / r \rfloor^d$ translates of an optimal $\varepsilon$-representative code of
$\mathcal{S}(r)$ together with the boundary $\mathcal{S}(m) \setminus
\mathcal{S}(\lfloor m / r \rfloor r)$ yields
$b_m \le \lfloor m / r \rfloor^d b_r + (m^d - (\lfloor m / r \rfloor r)^d)$. -/
theorem minRepCodeSize_le_div_pow_mul_add_sub {d r m : ℕ} {w : (Fin d → ℕ) → ℝ} {ε : ℝ}
    (hr : 1 ≤ r) (hm : r ≤ m) (hε0 : 0 < ε) (hmono : IsCoordAntitoneWeight d w) :
    minRepCodeSize d m w ε ≤
      (m / r) ^ d * minRepCodeSize d r w ε + (m ^ d - (m / r * r) ^ d) := by
  obtain ⟨W₁, hW₁, hW₁_card⟩ := exists_isEpsRepresentativeCode_card_eq hr w hε0
  let k := m / r
  have hk_pos : 1 ≤ k := Nat.div_pos hm hr
  have hkr_le : k * r ≤ m := Nat.div_mul_le_self m r
  let tiled := (blockIndices d k).biUnion fun a ↦ shiftSet r a W₁
  let boundary := latticeBox d m \ latticeBox d (k * r)
  let B := tiled ∪ boundary
  have hB_sub : B ⊆ latticeBox d m := Finset.union_subset (fun u hu ↦ by
    rcases Finset.mem_biUnion.mp hu with ⟨a, ha, hu_im⟩
    exact latticeBox_mono d hkr_le (biUnion_shiftSet_latticeBox hr ▸
      Finset.mem_biUnion.mpr ⟨a, ha, Finset.image_subset_image hW₁.1 hu_im⟩))
    Finset.sdiff_subset
  have hB_rep : IsEpsRepresentativeCode d m w ε B := by
    refine ⟨hB_sub, fun U hU hwU ↦ ?_⟩
    by_contra hnot; rw [Finset.not_nonempty_iff_eq_empty] at hnot
    have hU_kr : U ⊆ latticeBox d (k * r) := fun u huU ↦ by
      by_contra hu_kr
      have huB : u ∈ B ∩ U := Finset.mem_inter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hU huU, hu_kr⟩), huU⟩
      rw [hnot] at huB; exact Finset.notMem_empty u huB
    have hU_decomp :
        U = (blockIndices d k).biUnion (fun a ↦ U ∩ shiftSet r a (latticeBox d r)) := by
      ext u; simp only [Finset.mem_biUnion, Finset.mem_inter]
      refine ⟨fun huU ↦ ?_, fun ⟨_, _, huU, _⟩ ↦ huU⟩
      have hu_bi := hU_kr huU
      rw [← biUnion_shiftSet_latticeBox hr, Finset.mem_biUnion] at hu_bi
      rcases hu_bi with ⟨a, ha, hua⟩; exact ⟨a, ha, huU, hua⟩
    have hdisj : (blockIndices d k : Set (Fin d → ℕ)).PairwiseDisjoint
        (fun a ↦ U ∩ shiftSet r a (latticeBox d r)) := fun a₁ ha₁ a₂ ha₂ hne ↦
      (pairwiseDisjoint_shiftSet_latticeBox d k r ha₁ ha₂ hne).mono
        Finset.inter_subset_right Finset.inter_subset_right
    have hwU_sum :
        setWeight w U = ∑ a ∈ blockIndices d k, setWeight w (U ∩ shiftSet r a (latticeBox d r)) :=
      by conv_lhs => rw [hU_decomp]; exact setWeight_biUnion_disjoint w hdisj
    have hblock_lt : ∀ a ∈ blockIndices d k,
        setWeight w (U ∩ shiftSet r a (latticeBox d r)) < ε * (r : ℝ) ^ d := fun a ha ↦ by
      let Ua := (latticeBox d r).filter fun v ↦ shiftPoint r a v ∈ U
      have hUa_sub : Ua ⊆ latticeBox d r := Finset.filter_subset _ _
      have hW₁_Ua : W₁ ∩ Ua = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
        rcases Finset.mem_inter.mp hv with ⟨hvW₁, hvUa⟩
        have hvBU : shiftPoint r a v ∈ B ∩ U := Finset.mem_inter.mpr
          ⟨Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image_of_mem _ hvW₁⟩),
            (Finset.mem_filter.mp hvUa).2⟩
        rw [hnot] at hvBU; exact Finset.notMem_empty _ hvBU
      have hUa_wt_lt : setWeight w Ua < ε * (r : ℝ) ^ d := by
        by_contra hge; push Not at hge
        have hne_inter := hW₁.2 Ua hUa_sub hge
        rw [hW₁_Ua] at hne_inter; exact Finset.not_nonempty_empty hne_inter
      have himg_eq : shiftSet r a Ua = U ∩ shiftSet r a (latticeBox d r) := by
        ext u; simp only [shiftSet, Finset.mem_image, Ua, Finset.mem_filter, Finset.mem_inter]
        exact ⟨fun ⟨v, ⟨hvr, hvU⟩, h⟩ ↦ ⟨h ▸ hvU, v, hvr, h⟩,
          fun ⟨huU, v, hvr, h⟩ ↦ ⟨v, ⟨hvr, h.symm ▸ huU⟩, h⟩⟩
      have hwt_le : setWeight w (U ∩ shiftSet r a (latticeBox d r)) ≤ setWeight w Ua := by
        rw [← himg_eq, setWeight_def, shiftSet,
          Finset.sum_image (fun x _ y _ hxy ↦ shiftPoint_injective r a hxy)]
        exact Finset.sum_le_sum fun v hv ↦
          hmono.le_of_pointwise_le (isPositiveGridPoint_of_mem_latticeBox (hUa_sub hv))
            fun i ↦ Nat.le_add_left (v i) (a i * r)
      exact hwt_le.trans_lt hUa_wt_lt
    have hIdx_ne : (blockIndices d k).Nonempty :=
      ⟨fun _ ↦ 0, mem_blockIndices_iff.mpr fun _ ↦ hk_pos⟩
    have hsum_lt : setWeight w U < ε * ((k * r : ℕ) : ℝ) ^ d := by
      rw [hwU_sum]
      calc
        ∑ a ∈ blockIndices d k, setWeight w (U ∩ shiftSet r a (latticeBox d r))
          < ∑ _ ∈ blockIndices d k, ε * (r : ℝ) ^ d :=
            Finset.sum_lt_sum_of_nonempty hIdx_ne hblock_lt
        _ = (k : ℝ) ^ d * (ε * (r : ℝ) ^ d) := by simp [card_blockIndices]
        _ = ε * ((k : ℝ) * (r : ℝ)) ^ d := by rw [mul_pow]; ring
        _ = ε * ((k * r : ℕ) : ℝ) ^ d := by norm_cast
    have hkr_real : ((k * r : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkr_le
    have hε_kr_le : ε * ((k * r : ℕ) : ℝ) ^ d ≤ ε * (m : ℝ) ^ d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hkr_real d) hε0.le
    linarith
  have htiled_card : tiled.card ≤ k ^ d * minRepCodeSize d r w ε := by
    calc
      tiled.card ≤ ∑ a ∈ blockIndices d k, (shiftSet r a W₁).card := Finset.card_biUnion_le
      _ = ∑ _ ∈ blockIndices d k, minRepCodeSize d r w ε :=
          Finset.sum_congr rfl fun a _ ↦ (card_shiftSet r a W₁).trans hW₁_card
      _ = k ^ d * minRepCodeSize d r w ε := by simp [card_blockIndices]
  have hbound_card : boundary.card = m ^ d - (k * r) ^ d := by
    rw [Finset.card_sdiff_of_subset (latticeBox_mono d hkr_le), card_latticeBox, card_latticeBox]
  calc
    minRepCodeSize d m w ε ≤ B.card := minRepCodeSize_le_card hB_rep
    _ ≤ tiled.card + boundary.card := Finset.card_union_le _ _
    _ ≤ k ^ d * minRepCodeSize d r w ε + (m ^ d - (k * r) ^ d) := by
        rw [hbound_card]; exact Nat.add_le_add_right htiled_card _

private theorem tendsto_div_mul_div_self (r : ℕ) (hr : 1 ≤ r) :
    Filter.Tendsto (fun m : ℕ ↦ ((m / r * r : ℕ) : ℝ) / (m : ℝ)) Filter.atTop (nhds 1) := by
  have hinv : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) - (r : ℝ) * ((m : ℝ)⁻¹))
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (r : ℝ))).mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hmod_lt : m % r < r := Nat.mod_lt m hr
    have hdiv_eq : m / r * r + m % r = m := Nat.div_add_mod' m r
    have hnat : m ≤ m / r * r + r := by omega
    have hreal : (m : ℝ) ≤ ((m / r * r : ℕ) : ℝ) + (r : ℝ) := by exact_mod_cast hnat
    rw [le_div_iff₀ hm_pos]
    have : (1 - (r : ℝ) * (m : ℝ)⁻¹) * (m : ℝ) = (m : ℝ) - (r : ℝ) := by field_simp [hm_pos.ne']
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hle : ((m / r * r : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.div_mul_le_self m r
    exact (div_le_one hm_pos).mpr hle

/-- Under $0 < \varepsilon$ and coordinatewise antitone weights, the normalized minimum code size
$b_m / m^d$ converges to `repCodeDensity d w ε` as $m \to \infty$. -/
theorem tendsto_minRepCodeSize_div_pow_of_antitone {d : ℕ} {w : (Fin d → ℕ) → ℝ} {ε : ℝ}
    (hε0 : 0 < ε) (hmono : IsCoordAntitoneWeight d w) :
    Filter.Tendsto (fun m : ℕ ↦ (minRepCodeSize d m w ε : ℝ) / (m : ℝ) ^ d)
      Filter.atTop (nhds (repCodeDensity d w ε)) := by
  have : Nonempty {r : ℕ // 1 ≤ r} := ⟨⟨1, le_rfl⟩⟩
  rw [tendsto_order]; constructor
  · intro a ha; filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact ha.trans_le (repCodeDensity_le d hm w ε)
  · intro b hb
    obtain ⟨⟨r, hr⟩, hfr_lt⟩ := exists_lt_of_ciInf_lt hb; dsimp at hfr_lt
    let fr : ℝ := (minRepCodeSize d r w ε : ℝ) / (r : ℝ) ^ d
    have hfr_nonneg : 0 ≤ fr := by positivity
    have htend_pow : Filter.Tendsto
        (fun m : ℕ ↦ fr + (1 - (((m / r * r : ℕ) : ℝ) / (m : ℝ)) ^ d)) Filter.atTop (nhds fr) := by
      have h1 := (tendsto_div_mul_div_self r hr).pow d; rw [one_pow] at h1
      simpa using (tendsto_const_nhds (x := fr)).add ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
    filter_upwards [Filter.eventually_ge_atTop r, (tendsto_order.mp htend_pow).2 b hfr_lt]
      with m hmr hmb
    have hm1 : 1 ≤ m := hr.trans hmr
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hmd_pos : (0 : ℝ) < (m : ℝ) ^ d := by positivity
    have hrd_pos : (0 : ℝ) < (r : ℝ) ^ d := by positivity
    have hsub := minRepCodeSize_le_div_pow_mul_add_sub hr hmr hε0 hmono
    have hkr_le : m / r * r ≤ m := Nat.div_mul_le_self m r
    have hsub_real : (minRepCodeSize d m w ε : ℝ) ≤
        ((m / r : ℕ) : ℝ) ^ d * (minRepCodeSize d r w ε : ℝ) +
          ((m : ℝ) ^ d - ((m / r * r : ℕ) : ℝ) ^ d) := by
      have hcast : (((m / r) ^ d * minRepCodeSize d r w ε +
          (m ^ d - (m / r * r) ^ d) : ℕ) : ℝ) =
        ((m / r : ℕ) : ℝ) ^ d * (minRepCodeSize d r w ε : ℝ) +
          ((m : ℝ) ^ d - ((m / r * r : ℕ) : ℝ) ^ d) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (Nat.pow_le_pow_left hkr_le d),
          Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]
      exact (Nat.cast_le.mpr hsub).trans_eq hcast
    have hk_mul_le : ((m / r : ℕ) : ℝ) * (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkr_le
    have hpow_le : ((m / r : ℕ) : ℝ) ^ d * (r : ℝ) ^ d ≤ (m : ℝ) ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hk_mul_le d
    have hterm1 : ((m / r : ℕ) : ℝ) ^ d * (minRepCodeSize d r w ε : ℝ) ≤ (m : ℝ) ^ d * fr := by
      calc
        ((m / r : ℕ) : ℝ) ^ d * (minRepCodeSize d r w ε : ℝ)
          = (((m / r : ℕ) : ℝ) ^ d * (r : ℝ) ^ d) * fr := by dsimp [fr]; field_simp [hrd_pos.ne']
        _ ≤ (m : ℝ) ^ d * fr := mul_le_mul_of_nonneg_right hpow_le hfr_nonneg
    have hdiv_le : (minRepCodeSize d m w ε : ℝ) / (m : ℝ) ^ d ≤
        fr + (1 - (((m / r * r : ℕ) : ℝ) / (m : ℝ)) ^ d) := by
      rw [div_le_iff₀ hmd_pos]
      have hident : (fr + (1 - (((m / r * r : ℕ) : ℝ) / (m : ℝ)) ^ d)) * (m : ℝ) ^ d =
          (m : ℝ) ^ d * fr + ((m : ℝ) ^ d - ((m / r * r : ℕ) : ℝ) ^ d) := by
        rw [div_pow]; field_simp [hmd_pos.ne']
      linarith
    exact hdiv_le.trans_lt hmb

/-- Asymptotic convergence of the scaled minimum representative code size: for $1 \le d$,
$0 < \varepsilon < 1$, `HasWeightBounds d w β`, and `IsCoordAntitoneWeight d w`, one has
$b_m / m^d \to \lambda$ as $m \to \infty$, where $\lambda = \mathrm{repCodeDensity}(d, w,
\varepsilon)$ satisfies $1 - \varepsilon \le \lambda \le 1 - \varepsilon / \beta$. -/
theorem tendsto_minRepCodeSize_div_pow_repCodeDensity {d : ℕ} {w : (Fin d → ℕ) → ℝ}
    {ε β : ℝ} (hd : 1 ≤ d) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hw : HasWeightBounds d w β) (hmono : IsCoordAntitoneWeight d w) :
    Filter.Tendsto (fun m : ℕ ↦ (minRepCodeSize d m w ε : ℝ) / (m : ℝ) ^ d)
        Filter.atTop (nhds (repCodeDensity d w ε)) ∧
      (1 - ε ≤ repCodeDensity d w ε ∧ repCodeDensity d w ε ≤ 1 - ε / β) :=
  ⟨tendsto_minRepCodeSize_div_pow_of_antitone hε0 hmono, repCodeDensity_bounds hd hε0 hε1 hw⟩

/-- Existential asymptotic convergence statement: for $1 \le d$, $0 < \varepsilon < 1$,
`HasWeightBounds d w β`, and `IsCoordAntitoneWeight d w`, there exists $\lambda \in
[1 - \varepsilon, 1 - \varepsilon / \beta]$ such that $b_m / m^d \to \lambda$ as
$m \to \infty$. -/
theorem exists_tendsto_minRepCodeSize_div_pow {d : ℕ} {w : (Fin d → ℕ) → ℝ}
    {ε β : ℝ} (hd : 1 ≤ d) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hw : HasWeightBounds d w β) (hmono : IsCoordAntitoneWeight d w) :
    ∃ l : ℝ, (1 - ε ≤ l ∧ l ≤ 1 - ε / β) ∧
      Filter.Tendsto (fun m : ℕ ↦ (minRepCodeSize d m w ε : ℝ) / (m : ℝ) ^ d)
        Filter.atTop (nhds l) :=
  ⟨repCodeDensity d w ε, repCodeDensity_bounds hd hε0 hε1 hw,
    tendsto_minRepCodeSize_div_pow_of_antitone hε0 hmono⟩

/-! ### Explicit concentric shell-weight construction and non-vacuity benchmarks -/

/-- Maximum coordinate $\max_{1 \le j \le d} v_j$ of a lattice point $v \in \mathbb{N}^d$ (equal to
$0$ when $d = 0$). -/
def maxCoord {d : ℕ} (v : Fin d → ℕ) : ℕ := Finset.univ.sup v

/-- Unfolding equation for `maxCoord`. -/
theorem maxCoord_def {d : ℕ} (v : Fin d → ℕ) : maxCoord v = Finset.univ.sup v := by rfl

@[simp]
theorem le_maxCoord {d : ℕ} (v : Fin d → ℕ) (i : Fin d) : v i ≤ maxCoord v :=
  Finset.le_sup (Finset.mem_univ i)

@[simp]
theorem maxCoord_le_iff {d : ℕ} {v : Fin d → ℕ} {m : ℕ} :
    maxCoord v ≤ m ↔ ∀ i : Fin d, v i ≤ m := by simp [maxCoord]

/-- `maxCoord` is monotone with respect to coordinatewise inequality. -/
theorem maxCoord_mono {d : ℕ} {u v : Fin d → ℕ} (h : ∀ i : Fin d, v i ≤ u i) :
    maxCoord v ≤ maxCoord u := maxCoord_le_iff.mpr fun i ↦ (h i).trans (le_maxCoord u i)

/-- For $1 \le d$, the maximum coordinate of the constant tuple $(c, \dots, c)$ equals $c$. -/
@[simp]
theorem maxCoord_const {d : ℕ} (hd : 1 ≤ d) (c : ℕ) : maxCoord (fun _ : Fin d ↦ c) = c :=
  le_antisymm (maxCoord_le_iff.mpr fun _ ↦ le_rfl) (le_maxCoord (fun _ : Fin d ↦ c) ⟨0, hd⟩)

/-- Every point $v$ in the concentric shell $\mathcal{S}(i + 1) \setminus \mathcal{S}(i)$ has
maximum coordinate `maxCoord v = i + 1`. -/
theorem maxCoord_eq_of_mem_sdiff_latticeBox {d i : ℕ} {v : Fin d → ℕ}
    (hv : v ∈ latticeBox d (i + 1) \ latticeBox d i) : maxCoord v = i + 1 := by
  rcases Finset.mem_sdiff.mp hv with ⟨hvi1, hv_not_i⟩
  have hle : maxCoord v ≤ i + 1 := maxCoord_le_iff.mpr fun j ↦ (mem_latticeBox_iff.mp hvi1 j).2
  rw [mem_latticeBox_iff] at hv_not_i; push Not at hv_not_i
  obtain ⟨j, hj⟩ := hv_not_i
  exact le_antisymm hle
    ((Nat.succ_le_of_lt (hj (mem_latticeBox_iff.mp hvi1 j).1)).trans (le_maxCoord v j))

/-- Concentric shell weight on $\mathbb{N}^d$ assigning $2$ when $\max_j v_j \le 1$ (in particular
at $(1, \dots, 1)$) and $1 + 1 / (\max_j v_j - 1)$ on each shell
$\mathcal{S}(i + 1) \setminus \mathcal{S}(i)$ for $i \ge 1$. -/
noncomputable def shellWeight (d : ℕ) (v : Fin d → ℕ) : ℝ :=
  if maxCoord v ≤ 1 then 2 else 1 + 1 / ((maxCoord v - 1 : ℕ) : ℝ)

/-- Unfolding equation for `shellWeight`. -/
theorem shellWeight_def (d : ℕ) (v : Fin d → ℕ) :
    shellWeight d v = if maxCoord v ≤ 1 then 2 else 1 + 1 / ((maxCoord v - 1 : ℕ) : ℝ) := by rfl

/-- At the all-ones vertex $(1, \dots, 1)$, `shellWeight` equals $2$. -/
@[simp]
theorem shellWeight_const_one (d : ℕ) : shellWeight d (fun _ : Fin d ↦ 1) = 2 := by
  rw [shellWeight_def, ite_eq_left (maxCoord_le_iff.mpr fun _ ↦ le_rfl)]

/-- On each concentric shell $\mathcal{S}(i + 1) \setminus \mathcal{S}(i)$ with $i \ge 1$,
`shellWeight` takes the value $1 + 1 / i$. -/
theorem shellWeight_of_mem_sdiff_latticeBox {d i : ℕ} {v : Fin d → ℕ}
    (hi : 1 ≤ i) (hv : v ∈ latticeBox d (i + 1) \ latticeBox d i) :
    shellWeight d v = 1 + 1 / (i : ℝ) := by
  rw [shellWeight_def, maxCoord_eq_of_mem_sdiff_latticeBox hv]
  split_ifs with hle
  · omega
  · simp

/-- For every dimension $d \ge 1$, `shellWeight d` satisfies `HasWeightBounds d (shellWeight d) 2`
($\inf = 1$ and $\sup = \beta = 2$). -/
theorem hasWeightBounds_shellWeight {d : ℕ} (hd : 1 ≤ d) :
    HasWeightBounds d (shellWeight d) 2 := by
  have hbounds : ∀ x ∈ boxWeightRange d (shellWeight d), 1 ≤ x ∧ x ≤ 2 := by
    rintro _ ⟨m, _, v, _, rfl⟩; rw [shellWeight_def]; split_ifs with hle
    · constructor <;> norm_num
    · have hk1_real : (1 : ℝ) ≤ ((maxCoord v - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ _)
      have hk_pos : (0 : ℝ) < ((maxCoord v - 1 : ℕ) : ℝ) := by positivity
      have hdiv_pos : 0 ≤ 1 / ((maxCoord v - 1 : ℕ) : ℝ) := by positivity
      have hdiv_le : 1 / ((maxCoord v - 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hk1_real
      exact ⟨by linarith, by linarith⟩
  refine ⟨⟨fun x hx ↦ (hbounds x hx).1, fun a ha ↦ ?_⟩,
    ⟨fun x hx ↦ (hbounds x hx).2, fun b hb ↦
      hb ⟨1, le_rfl, fun _ ↦ 1, const_one_mem_latticeBox d le_rfl, shellWeight_const_one d⟩⟩⟩
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  obtain ⟨i, hiδ⟩ := exists_nat_gt (max 1 (1 / δ))
  have hi1_real : (1 : ℝ) < (i : ℝ) := lt_of_le_of_lt (le_max_left _ _) hiδ
  have hi : 1 ≤ i := by
    have : 0 < i := by exact_mod_cast (zero_lt_one.trans hi1_real)
    omega
  have hi_pos : (0 : ℝ) < (i : ℝ) := zero_lt_one.trans hi1_real
  let v : Fin d → ℕ := fun _ ↦ i + 1
  have hw_mem : shellWeight d v ∈ boxWeightRange d (shellWeight d) :=
    ⟨i + 1, Nat.le_add_left 1 i, v,
      mem_latticeBox_iff.mpr fun _ ↦ ⟨Nat.le_add_left 1 i, le_rfl⟩, rfl⟩
  have hw_val : shellWeight d v = 1 + 1 / (i : ℝ) := by
    rw [shellWeight_def, maxCoord_const hd (i + 1)]
    split_ifs with hle
    · omega
    · simp
  have h_le_a : a ≤ 1 + 1 / (i : ℝ) := by simpa only [hw_val] using ha hw_mem
  have h1 : 1 / δ < (i : ℝ) := lt_of_le_of_lt (le_max_right _ _) hiδ
  have hinv_lt : 1 / (i : ℝ) < δ :=
    (div_lt_iff₀ hi_pos).mpr ((div_lt_iff₀ hδ).mp h1 |>.trans_eq (mul_comm _ _))
  linarith

/-- For every dimension $d$, `shellWeight d` is coordinatewise antitone on the positive integer
orthant. -/
theorem isCoordAntitoneWeight_shellWeight (d : ℕ) :
    IsCoordAntitoneWeight d (shellWeight d) := fun u v _ _ i hdiff hlt ↦ by
  have hmax : maxCoord v ≤ maxCoord u := maxCoord_mono fun j ↦ by
    by_cases hji : j = i
    · subst hji; exact hlt.le
    · rw [hdiff j hji]
  simp only [shellWeight_def]; split_ifs with hu1 hv1 hv1'
  · exact le_rfl
  · omega
  · have hu_real : (1 : ℝ) ≤ ((maxCoord u - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ _)
    have hu_pos : (0 : ℝ) < ((maxCoord u - 1 : ℕ) : ℝ) := by positivity
    have hdiv_le : 1 / ((maxCoord u - 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hu_pos).mpr hu_real
    linarith
  · have hv_pos : (0 : ℝ) < ((maxCoord v - 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((maxCoord v - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ _)
      linarith
    have hsub_real : ((maxCoord v - 1 : ℕ) : ℝ) ≤ ((maxCoord u - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_right hmax 1
    have hdiv := one_div_le_one_div_of_le hv_pos hsub_real
    linarith

/-- Finite-$m$ representative code bounds instantiated on `shellWeight d` ($\beta = 2$) for all
$d \ge 1$, $m \ge 1$, and $0 < \varepsilon < 1$. -/
theorem shellWeight_minRepCodeSize_bounds {d m : ℕ} {ε : ℝ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (m : ℝ) ^ d * (1 - ε) ≤ (minRepCodeSize d m (shellWeight d) ε : ℝ) ∧
      (minRepCodeSize d m (shellWeight d) ε : ℝ) ≤ (m : ℝ) ^ d * (1 - ε / 2) + 1 :=
  minRepCodeSize_bounds hm hε0 hε1 (hasWeightBounds_shellWeight hd)

/-- Asymptotic convergence instantiated on `shellWeight d` for all $d \ge 1$ and
$0 < \varepsilon < 1$: $b_m / m^d$ converges to $\lambda \in [1 - \varepsilon, 1 - \varepsilon /
2]$. -/
theorem tendsto_shellWeight_minRepCodeSize_div_pow {d : ℕ} {ε : ℝ}
    (hd : 1 ≤ d) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Filter.Tendsto (fun m : ℕ ↦ (minRepCodeSize d m (shellWeight d) ε : ℝ) / (m : ℝ) ^ d)
        Filter.atTop (nhds (repCodeDensity d (shellWeight d) ε)) ∧
      (1 - ε ≤ repCodeDensity d (shellWeight d) ε ∧
        repCodeDensity d (shellWeight d) ε ≤ 1 - ε / 2) :=
  tendsto_minRepCodeSize_div_pow_repCodeDensity hd hε0 hε1
    (hasWeightBounds_shellWeight hd) (isCoordAntitoneWeight_shellWeight d)

/-- Concrete benchmark for $d = 2$ and $\varepsilon = 1 / 2$ under `shellWeight 2`:
$b_m / m^2$ converges as $m \to \infty$ to a limit $\lambda \in [1 / 2, 3 / 4]$. -/
theorem tendsto_shellWeight_dim2_half :
    Filter.Tendsto
        (fun m : ℕ ↦ (minRepCodeSize 2 m (shellWeight 2) (1 / 2) : ℝ) / (m : ℝ) ^ 2)
        Filter.atTop (nhds (repCodeDensity 2 (shellWeight 2) (1 / 2))) ∧
      ((1 : ℝ) / 2 ≤ repCodeDensity 2 (shellWeight 2) (1 / 2) ∧
        repCodeDensity 2 (shellWeight 2) (1 / 2) ≤ 3 / 4) := by
  have h := tendsto_shellWeight_minRepCodeSize_div_pow (d := 2) (ε := 1 / 2)
    (by decide) (by norm_num) (by norm_num)
  exact ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩

end Papers.arxiv_2012_10896
