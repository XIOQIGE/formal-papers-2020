module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Bès, Christian Choffrut, "Theories
   of real addition with and without a predicate for integers", arXiv:2002.04282 (v1),
   https://arxiv.org/abs/2002.04282, DOI: https://doi.org/10.23638/LMCS-17(2:18)2021. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Neighborhood Equivalence, Strata Subspaces, and Singular Points

Local translation equivalence $x \sim_X y$, neighborhood equivalence classes, directional lines
$L_v(y)$ and line saturations $L_v(X)$, strata vector subspaces $\mathrm{Str}_X(x)$, pointwise
dimensions $\dim_X(x)$, singular points, and the closed unit square and vertical-lines examples in
$\mathbb{R}^n$ equipped with the $L_\infty$ supremum metric (`Fin n → ℝ`), from Section 3 of Alexis
Bès and Christian Choffrut, *"Theories of real addition with and without a predicate for integers"*
(`arXiv:2002.04282v1`), under standard Lean axioms.

## Main declarations

- `SameNeighborhood`, `sameNeighborhoodSetoid`, `neighborhoodClass`, `unitSquare`, `unitSquareRep`,
  `bijective_quotientMk_unitSquareRep`, `card_sameNeighborhood_unitSquare`: local translation
  equivalence $x \sim_X y$, its equivalence classes, and the 10 equivalence classes of the closed
  unit square $[0, 1]^2$.
- `lineDir`, `lineHull`, `IsStratumAt`, `strataSet`, `strataSubspace`,
  `ball_inter_lineHull_add_subset`: lines $L_v(y)$, line saturations $L_v(X)$, $X$-strata at $x$,
  and the vector subspace $\mathrm{Str}_X(x) \le \mathbb{R}^n$.
- `pointDim`, `IsSingularPoint`, `IsNonsingularPoint`, `singularPoints`, `invNatLines`: dimension
  $\dim_X(x)$, singular points, and the vertical-lines set with no singular points.

## Source correspondence

- Section 3 (`\label{sec:strata}`):
  - `\label{de:same-neighborhood}` $\leftrightarrow$ `SameNeighborhood`, `neighborhoodClass`
  - `\label{ex:square}` $\leftrightarrow$ `unitSquare`, `unitSquareRep`,
    `bijective_quotientMk_unitSquareRep`, `card_sameNeighborhood_unitSquare`
  - `\label{de:strata}`, `\label{eq:saturation}` $\leftrightarrow$ `lineDir`, `lineHull`,
    `IsStratumAt`, `strataSet`
  - `\label{pr:strata-subspace}`, `\label{le:v1-and-v2-saturation}` $\leftrightarrow$
    `strataSubspace`, `ball_inter_lineHull_add_subset`
  - `\label{de:dimension}`, `\label{de:singular-point}` $\leftrightarrow$ `pointDim`,
    `IsSingularPoint`, `IsNonsingularPoint`, `singularPoints`
  - `\label{ex:square2}` and remark on $x_1 = 1/n$ $\leftrightarrow$
    `strataSubspace_unitSquare_of_interior`, `strataSubspace_unitSquare_of_not_mem`,
    `isSingularPoint_unitSquare_origin`, `strataSubspace_unitSquare_of_bottomEdge`, `invNatLines`,
    `singularPoints_invNatLines`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2002_04282

variable {n : ℕ}

/-! ### Section 3.1: Local translation equivalence and neighborhood classes -/

/-- Two points $x, y \in \mathbb{R}^n$ have the same local $X$-neighborhood ($x \sim_X y$) if there
exists $r > 0$ such that $w \mapsto w + y - x$ maps $B(x, r) \cap X$ bijectively onto
$B(y, r) \cap X$. -/
def SameNeighborhood (X : Set (Fin n → ℝ)) (x y : Fin n → ℝ) : Prop :=
  ∃ r > 0, Set.BijOn (fun w ↦ w + y - x) (Metric.ball x r ∩ X) (Metric.ball y r ∩ X)

theorem sameNeighborhood_def (X : Set (Fin n → ℝ)) (x y : Fin n → ℝ) :
    SameNeighborhood X x y ↔
      ∃ r > 0, Set.BijOn (fun w ↦ w + y - x) (Metric.ball x r ∩ X) (Metric.ball y r ∩ X) := by
  rfl

@[grind =] theorem sameNeighborhood_iff {X : Set (Fin n → ℝ)} {x y : Fin n → ℝ} :
    SameNeighborhood X x y ↔
      ∃ r > 0, ∀ t : Fin n → ℝ, ‖t‖ < r → (x + t ∈ X ↔ y + t ∈ X) := by
  constructor
  · rintro ⟨r, hr, hbij⟩; refine ⟨r, hr, fun t ht ↦ ⟨fun hxt ↦ ?_, fun hyt ↦ ?_⟩⟩
    · have hball : x + t ∈ Metric.ball x r := by simpa [Metric.mem_ball, dist_eq_norm] using ht
      have hmap := hbij.mapsTo ⟨hball, hxt⟩
      have heq : x + t + y - x = y + t := by abel
      rw [heq] at hmap; exact hmap.2
    · have hball : y + t ∈ Metric.ball y r := by simpa [Metric.mem_ball, dist_eq_norm] using ht
      obtain ⟨w, hw, hweq⟩ := hbij.surjOn ⟨hball, hyt⟩; dsimp only at hweq
      have hw' : x + t = w := by
        calc
          x + t = (y + t) - y + x := by abel
          _ = (w + y - x) - y + x := by rw [hweq]
          _ = w := by abel
      rw [hw']; exact hw.2
  · rintro ⟨r, hr, h⟩; refine ⟨r, hr, ?_, ?_, ?_⟩
    · rintro w ⟨hwball, hwX⟩; dsimp only
      have ht : ‖w - x‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hwball
      have hwy : w + y - x = y + (w - x) := by abel
      have hwx : x + (w - x) = w := by abel
      rw [hwy]
      refine ⟨by simpa [Metric.mem_ball, dist_eq_norm] using ht, (h (w - x) ht).mp (by rwa [hwx])⟩
    · intro w₁ _ w₂ _ h12; dsimp only at h12
      calc
        w₁ = (w₁ + y - x) - y + x := by abel
        _ = (w₂ + y - x) - y + x := by rw [h12]
        _ = w₂ := by abel
    · rintro u ⟨huball, huX⟩
      have ht : ‖u - y‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using huball
      refine ⟨x + (u - y), ⟨by simpa [Metric.mem_ball, dist_eq_norm] using ht, ?_⟩,
        by dsimp only; abel⟩
      have huy : y + (u - y) = u := by abel
      exact (h (u - y) ht).mpr (by rwa [huy])

/-- The relation `SameNeighborhood X` is reflexive. -/
@[simp] theorem sameNeighborhood_refl (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    SameNeighborhood X x x := sameNeighborhood_iff.mpr ⟨1, zero_lt_one, fun _ _ ↦ Iff.rfl⟩

/-- The relation `SameNeighborhood X` is symmetric. -/
theorem SameNeighborhood.symm {X : Set (Fin n → ℝ)} {x y : Fin n → ℝ}
    (h : SameNeighborhood X x y) : SameNeighborhood X y x := by
  obtain ⟨r, hr, ht⟩ := sameNeighborhood_iff.mp h
  exact sameNeighborhood_iff.mpr ⟨r, hr, fun t htr ↦ (ht t htr).symm⟩

theorem sameNeighborhood_comm {X : Set (Fin n → ℝ)} {x y : Fin n → ℝ} :
    SameNeighborhood X x y ↔ SameNeighborhood X y x :=
  ⟨SameNeighborhood.symm, SameNeighborhood.symm⟩

/-- The relation `SameNeighborhood X` is transitive. -/
theorem SameNeighborhood.trans {X : Set (Fin n → ℝ)} {x y z : Fin n → ℝ}
    (hxy : SameNeighborhood X x y) (hyz : SameNeighborhood X y z) : SameNeighborhood X x z := by
  obtain ⟨r₁, hr₁, h₁⟩ := sameNeighborhood_iff.mp hxy
  obtain ⟨r₂, hr₂, h₂⟩ := sameNeighborhood_iff.mp hyz
  refine sameNeighborhood_iff.mpr ⟨min r₁ r₂, lt_min hr₁ hr₂, fun t ht ↦ ?_⟩
  exact (h₁ t (lt_of_lt_of_le ht (min_le_left _ _))).trans
    (h₂ t (lt_of_lt_of_le ht (min_le_right _ _)))

/-- For any subset $X \subseteq \mathbb{R}^n$, `SameNeighborhood X` is an equivalence relation. -/
theorem isEquivalence_sameNeighborhood (X : Set (Fin n → ℝ)) : Equivalence (SameNeighborhood X) :=
  ⟨sameNeighborhood_refl X, SameNeighborhood.symm, SameNeighborhood.trans⟩

/-- The setoid on $\mathbb{R}^n$ defined by `SameNeighborhood X`. -/
def sameNeighborhoodSetoid (X : Set (Fin n → ℝ)) : Setoid (Fin n → ℝ) :=
  ⟨SameNeighborhood X, isEquivalence_sameNeighborhood X⟩

theorem sameNeighborhoodSetoid_r {X : Set (Fin n → ℝ)} {x y : Fin n → ℝ} :
    (sameNeighborhoodSetoid X).r x y ↔ SameNeighborhood X x y := by rfl

/-- The $\sim_X$-equivalence class $\{y \in \mathbb{R}^n \mid x \sim_X y\}$ of a point $x$. -/
def neighborhoodClass (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {y | SameNeighborhood X x y}

theorem neighborhoodClass_def (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    neighborhoodClass X x = {y | SameNeighborhood X x y} := by rfl

@[simp, grind =] theorem mem_neighborhoodClass_iff {X : Set (Fin n → ℝ)} {x y : Fin n → ℝ} :
    y ∈ neighborhoodClass X x ↔ SameNeighborhood X x y := by rfl

theorem self_mem_neighborhoodClass (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    x ∈ neighborhoodClass X x := sameNeighborhood_refl X x

@[simp, grind =] theorem neighborhoodClass_eq_iff {X : Set (Fin n → ℝ)} {x y : Fin n → ℝ} :
    neighborhoodClass X x = neighborhoodClass X y ↔ SameNeighborhood X x y := by
  refine ⟨fun h ↦ ?_, fun hxy ↦ Set.ext fun z ↦ ⟨hxy.symm.trans, hxy.trans⟩⟩
  change y ∈ neighborhoodClass X x; rw [h]; exact self_mem_neighborhoodClass X y

/-- Points with the same $X$-neighborhood agree on membership in $X$. -/
theorem SameNeighborhood.mem_iff {X : Set (Fin n → ℝ)} {x y : Fin n → ℝ}
    (h : SameNeighborhood X x y) : x ∈ X ↔ y ∈ X := by
  obtain ⟨r, hr, ht⟩ := sameNeighborhood_iff.mp h; simpa using ht 0 (by simpa using hr)

/-- Any two points possessing open balls contained in $X$ have the same $X$-neighborhood. -/
theorem sameNeighborhood_of_ball_subset {X : Set (Fin n → ℝ)} {x y : Fin n → ℝ}
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hx : Metric.ball x r₁ ⊆ X) (hy : Metric.ball y r₂ ⊆ X) : SameNeighborhood X x y := by
  refine sameNeighborhood_iff.mpr ⟨min r₁ r₂, lt_min hr₁ hr₂, fun t ht ↦ ?_⟩
  have htx : x + t ∈ X := hx (by
    simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le ht (min_le_left _ _))
  have hty : y + t ∈ X := hy (by
    simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le ht (min_le_right _ _))
  exact ⟨fun _ ↦ hty, fun _ ↦ htx⟩

/-- Any two points possessing open balls disjoint from $X$ have the same $X$-neighborhood. -/
theorem sameNeighborhood_of_ball_subset_compl {X : Set (Fin n → ℝ)} {x y : Fin n → ℝ}
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hx : Metric.ball x r₁ ⊆ Xᶜ) (hy : Metric.ball y r₂ ⊆ Xᶜ) : SameNeighborhood X x y := by
  refine sameNeighborhood_iff.mpr ⟨min r₁ r₂, lt_min hr₁ hr₂, fun t ht ↦ ?_⟩
  have htx : x + t ∉ X := hx (by
    simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le ht (min_le_left _ _))
  have hty : y + t ∉ X := hy (by
    simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le ht (min_le_right _ _))
  exact ⟨fun h ↦ (htx h).elim, fun h ↦ (hty h).elim⟩

/-! ### 2D coordinate and norm helpers -/

@[simp] lemma vec2_zero (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 0 = a := rfl
@[simp] lemma vec2_one (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 1 = b := rfl

lemma fin2_ext {u v : Fin 2 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1

lemma mem_ball_fin2_iff {w x : Fin 2 → ℝ} {r : ℝ} (hr : 0 < r) :
    w ∈ Metric.ball x r ↔ |w 0 - x 0| < r ∧ |w 1 - x 1| < r := by
  rw [Metric.mem_ball, dist_pi_lt_iff hr]
  refine ⟨fun h ↦ ⟨by simpa [Real.dist_eq] using h 0, by simpa [Real.dist_eq] using h 1⟩, ?_⟩
  rintro ⟨h0, h1⟩ i; match i with
  | ⟨0, _⟩ => simpa [Real.dist_eq] using h0
  | ⟨1, _⟩ => simpa [Real.dist_eq] using h1

private lemma norm_fin2_lt_iff {t : Fin 2 → ℝ} {r : ℝ} (hr : 0 < r) :
    ‖t‖ < r ↔ |t 0| < r ∧ |t 1| < r := by
  simpa [Metric.mem_ball, dist_zero_right] using mem_ball_fin2_iff (w := t) (x := 0) hr

lemma mem_span_e0_iff {v : Fin 2 → ℝ} :
    v ∈ Submodule.span ℝ ({![1, 0]} : Set (Fin 2 → ℝ)) ↔ v 1 = 0 := by
  rw [Submodule.mem_span_singleton]
  refine ⟨by rintro ⟨c, rfl⟩; simp, fun hv1 ↦ ⟨v 0, fin2_ext (by simp) (by simp [hv1])⟩⟩

lemma mem_span_e1_iff {v : Fin 2 → ℝ} :
    v ∈ Submodule.span ℝ ({![0, 1]} : Set (Fin 2 → ℝ)) ↔ v 0 = 0 := by
  rw [Submodule.mem_span_singleton]
  refine ⟨by rintro ⟨c, rfl⟩; simp, fun hv0 ↦ ⟨v 1, fin2_ext (by simp [hv0]) (by simp)⟩⟩

lemma norm_smul_lt_half_of_le {v : Fin n → ℝ} {r α : ℝ} (hr : 0 < r) (hα0 : 0 ≤ α)
    (hα : α ≤ r / (2 * (‖v‖ + 1))) : ‖α • v‖ < r / 2 := by
  have hε : 0 < r / (2 * (‖v‖ + 1)) := by positivity
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα0]
  calc
    α * ‖v‖ ≤ r / (2 * (‖v‖ + 1)) * ‖v‖ := mul_le_mul_of_nonneg_right hα (norm_nonneg v)
    _ < r / (2 * (‖v‖ + 1)) * (‖v‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one ‖v‖) hε
    _ = r / 2 := by
      have hne : ‖v‖ + 1 ≠ 0 := by positivity
      field_simp [hne]

/-! ### Section 3.2: Directional lines, strata, and the strata subspace -/

/-- The line (or singleton if $v = 0$) $L_v(y) = \{y + \alpha v \mid \alpha \in \mathbb{R}\}$
passing through $y$ in direction $v$. -/
def lineDir (v y : Fin n → ℝ) : Set (Fin n → ℝ) := {z | ∃ α : ℝ, z = y + α • v}

theorem lineDir_def (v y : Fin n → ℝ) : lineDir v y = {z | ∃ α : ℝ, z = y + α • v} := by rfl

@[simp, grind =] theorem mem_lineDir_iff {v y z : Fin n → ℝ} :
    z ∈ lineDir v y ↔ ∃ α : ℝ, z = y + α • v := by rfl

theorem self_mem_lineDir (v y : Fin n → ℝ) : y ∈ lineDir v y := ⟨0, by simp⟩

theorem add_smul_mem_lineDir (v y : Fin n → ℝ) (α : ℝ) : y + α • v ∈ lineDir v y := ⟨α, rfl⟩

theorem lineDir_eq_of_mem {v y z : Fin n → ℝ} (hz : z ∈ lineDir v y) :
    lineDir v z = lineDir v y := by
  obtain ⟨α, rfl⟩ := hz; ext w; simp only [mem_lineDir_iff]
  refine ⟨by rintro ⟨β, rfl⟩; exact ⟨α + β, by rw [add_smul, add_assoc]⟩, ?_⟩
  rintro ⟨β, rfl⟩; exact ⟨β - α, by rw [sub_smul]; abel⟩

@[simp] theorem lineDir_neg (v y : Fin n → ℝ) : lineDir (-v) y = lineDir v y := by
  ext z; simp only [mem_lineDir_iff, smul_neg]
  exact ⟨fun ⟨α, h⟩ ↦ ⟨-α, by simpa using h⟩, fun ⟨α, h⟩ ↦ ⟨-α, by simpa using h⟩⟩

/-- The directional line saturation $L_v(X) = \bigcup_{x \in X} L_v(x)$ of a set
$X \subseteq \mathbb{R}^n$. -/
def lineHull (v : Fin n → ℝ) (X : Set (Fin n → ℝ)) : Set (Fin n → ℝ) := ⋃ x ∈ X, lineDir v x

theorem lineHull_def (v : Fin n → ℝ) (X : Set (Fin n → ℝ)) :
    lineHull v X = ⋃ x ∈ X, lineDir v x := by rfl

@[simp, grind =] theorem mem_lineHull_iff {v : Fin n → ℝ} {X : Set (Fin n → ℝ)} {z : Fin n → ℝ} :
    z ∈ lineHull v X ↔ ∃ x ∈ X, ∃ α : ℝ, z = x + α • v := by simp [lineHull_def, mem_lineDir_iff]

theorem subset_lineHull (v : Fin n → ℝ) (X : Set (Fin n → ℝ)) : X ⊆ lineHull v X :=
  fun x hx ↦ mem_lineHull_iff.mpr ⟨x, hx, 0, by simp⟩

theorem lineHull_mono {v : Fin n → ℝ} {X Y : Set (Fin n → ℝ)} (h : X ⊆ Y) :
    lineHull v X ⊆ lineHull v Y := fun _ hz ↦ by
  obtain ⟨x, hx, α, rfl⟩ := mem_lineHull_iff.mp hz; exact mem_lineHull_iff.mpr ⟨x, h hx, α, rfl⟩

@[simp] theorem lineHull_zero (X : Set (Fin n → ℝ)) : lineHull 0 X = X := by ext z; simp

theorem lineHull_smul_subset (c : ℝ) (v : Fin n → ℝ) (X : Set (Fin n → ℝ)) :
    lineHull (c • v) X ⊆ lineHull v X := fun _ hz ↦ by
  obtain ⟨x, hx, α, rfl⟩ := mem_lineHull_iff.mp hz
  exact mem_lineHull_iff.mpr ⟨x, hx, α * c, by rw [mul_smul]⟩

/-- A vector $v \in \mathbb{R}^n$ is an $X$-stratum at $x \in \mathbb{R}^n$ if there exists $r > 0$
such that $B(x, r) \cap L_v(X \cap B(x, r)) \subseteq X$. -/
def IsStratumAt (X : Set (Fin n → ℝ)) (x v : Fin n → ℝ) : Prop :=
  ∃ r > 0, Metric.ball x r ∩ lineHull v (X ∩ Metric.ball x r) ⊆ X

theorem isStratumAt_def (X : Set (Fin n → ℝ)) (x v : Fin n → ℝ) :
    IsStratumAt X x v ↔
      ∃ r > 0, Metric.ball x r ∩ lineHull v (X ∩ Metric.ball x r) ⊆ X := by rfl

@[grind =] theorem isStratumAt_iff {X : Set (Fin n → ℝ)} {x v : Fin n → ℝ} :
    IsStratumAt X x v ↔
      ∃ r > 0, Metric.ball x r ∩ lineHull v (X ∩ Metric.ball x r) ⊆ X := by rfl

/-- The set $\mathrm{Str}_X(x)$ of all $X$-strata at $x \in \mathbb{R}^n$. -/
def strataSet (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) : Set (Fin n → ℝ) := {v | IsStratumAt X x v}

theorem strataSet_def (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    strataSet X x = {v | IsStratumAt X x v} := by rfl

@[simp, grind =] theorem mem_strataSet_iff {X : Set (Fin n → ℝ)} {x v : Fin n → ℝ} :
    v ∈ strataSet X x ↔ IsStratumAt X x v := by rfl

/-- Saturation inclusion $B(x, r) \cap L_v(X \cap B(x, r)) \subseteq X$ is equivalent to invariance
of membership in $X$ along lines in direction $v$ inside $B(x, r)$. -/
theorem ball_inter_lineHull_subset_iff {X : Set (Fin n → ℝ)} {x v : Fin n → ℝ} {r : ℝ} :
    Metric.ball x r ∩ lineHull v (X ∩ Metric.ball x r) ⊆ X ↔
      ∀ y ∈ Metric.ball x r, ∀ α : ℝ,
        y + α • v ∈ Metric.ball x r → (y ∈ X ↔ y + α • v ∈ X) := by
  refine ⟨fun h y hy α hyα ↦ ⟨fun hyX ↦ h ⟨hyα, mem_lineHull_iff.mpr ⟨y, ⟨hyX, hy⟩, α, rfl⟩⟩,
    fun hyαX ↦ h ⟨hy, mem_lineHull_iff.mpr ⟨y + α • v, ⟨hyαX, hyα⟩, -α, by simp⟩⟩⟩, ?_⟩
  rintro h z ⟨hzball, hzhull⟩
  obtain ⟨y, ⟨hyX, hyball⟩, α, rfl⟩ := mem_lineHull_iff.mp hzhull
  exact (h y hyball α hzball).mp hyX

/-- Monotonicity of directional line saturation with respect to smaller balls $B(y, s) \subseteq
B(x, r)$. -/
theorem ball_inter_lineHull_subset_of_ball_subset {X : Set (Fin n → ℝ)}
    {x y v : Fin n → ℝ} {r s : ℝ} (hsub : Metric.ball y s ⊆ Metric.ball x r)
    (h : Metric.ball x r ∩ lineHull v (X ∩ Metric.ball x r) ⊆ X) :
    Metric.ball y s ∩ lineHull v (X ∩ Metric.ball y s) ⊆ X := fun _ ⟨hzs, hzhull⟩ ↦
  h ⟨hsub hzs, lineHull_mono (Set.inter_subset_inter_right X hsub) hzhull⟩

/-- Monotonicity of directional line saturation at $x$ when shrinking the radius $s \le r$. -/
theorem ball_inter_lineHull_subset_mono {X : Set (Fin n → ℝ)} {x v : Fin n → ℝ}
    {r s : ℝ} (hsr : s ≤ r)
    (h : Metric.ball x r ∩ lineHull v (X ∩ Metric.ball x r) ⊆ X) :
    Metric.ball x s ∩ lineHull v (X ∩ Metric.ball x s) ⊆ X :=
  ball_inter_lineHull_subset_of_ball_subset (Metric.ball_subset_ball hsr) h

/-- If $B(x, r)$ is saturated in directions $v_1$ and $v_2$, then $B(x, r)$ is saturated in
direction $v_1 + v_2$. -/
theorem ball_inter_lineHull_add_subset {X : Set (Fin n → ℝ)} {x v₁ v₂ : Fin n → ℝ}
    {r : ℝ} (hr : 0 < r)
    (hv₁ : Metric.ball x r ∩ lineHull v₁ (X ∩ Metric.ball x r) ⊆ X)
    (hv₂ : Metric.ball x r ∩ lineHull v₂ (X ∩ Metric.ball x r) ⊆ X) :
    Metric.ball x r ∩ lineHull (v₁ + v₂) (X ∩ Metric.ball x r) ⊆ X := by
  rintro z ⟨hzball, hzhull⟩
  obtain ⟨y, ⟨hyX, hyball⟩, α, rfl⟩ := mem_lineHull_iff.mp hzhull
  rw [Metric.mem_ball, dist_eq_norm] at hyball hzball
  let M := max ‖y - x‖ ‖y + α • (v₁ + v₂) - x‖
  have hMr : M < r := max_lt hyball hzball
  have hε : 0 < min (r - M) r := lt_min (sub_pos.mpr hMr) hr
  obtain ⟨N, hN⟩ := exists_nat_gt (‖α • v₁‖ / min (r - M) r)
  have hNpos : 0 < N := Nat.pos_of_ne_zero fun hN0 ↦ by
    subst hN0; linarith [div_nonneg (norm_nonneg (α • v₁)) (le_of_lt hε)]
  have hN_real : 0 < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hstep_norm : ‖(α / (N : ℝ)) • v₁‖ < r - M := by
    have h1 : (α / (N : ℝ)) • v₁ = ((N : ℝ)⁻¹) • (α • v₁) := by rw [div_eq_inv_mul, mul_smul]
    have hlt : ‖(α / (N : ℝ)) • v₁‖ < min (r - M) r := by
      rw [h1, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hN_real, ← div_eq_inv_mul,
        div_lt_iff₀ hN_real]
      linarith [(div_lt_iff₀ hε).mp hN]
    exact lt_of_lt_of_le hlt (min_le_left _ _)
  have hnorm_le : ∀ i ≤ N, ‖y + ((i : ℝ) / (N : ℝ) * α) • (v₁ + v₂) - x‖ ≤ M := by
    intro i hi; let t : ℝ := (i : ℝ) / (N : ℝ)
    have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg i) (le_of_lt hN_real)
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hN_real).mpr (by exact_mod_cast hi))
    have hcomb : y + (t * α) • (v₁ + v₂) - x =
        (1 - t) • (y - x) + t • (y + α • (v₁ + v₂) - x) := by
      ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have htri := norm_add_le ((1 - t) • (y - x)) (t • (y + α • (v₁ + v₂) - x))
    rw [← hcomb, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg h1t, abs_of_nonneg ht0] at htri
    nlinarith [le_max_left ‖y - x‖ ‖y + α • (v₁ + v₂) - x‖,
      le_max_right ‖y - x‖ ‖y + α • (v₁ + v₂) - x‖]
  have hconv : ∀ i ≤ N, y + ((i : ℝ) / (N : ℝ) * α) • (v₁ + v₂) ∈ Metric.ball x r := fun i hi ↦ by
    rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_le_of_lt (hnorm_le i hi) hMr
  have hind : ∀ i ≤ N, y + ((i : ℝ) / (N : ℝ) * α) • (v₁ + v₂) ∈ X := by
    intro i; induction i with
    | zero => intro _; simpa using hyX
    | succ i ih =>
      intro hi; have hi_le : i ≤ N := Nat.le_of_succ_le hi
      let yi := y + ((i : ℝ) / (N : ℝ) * α) • (v₁ + v₂)
      let wi := yi + (α / (N : ℝ)) • v₁
      have hwiball : wi ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsplit : wi - x = (yi - x) + (α / (N : ℝ)) • v₁ := by dsimp [wi]; abel
        rw [hsplit]
        linarith [norm_add_le (yi - x) ((α / (N : ℝ)) • v₁), hnorm_le i hi_le, hstep_norm]
      have hwiX : wi ∈ X :=
        hv₁ ⟨hwiball, mem_lineHull_iff.mpr ⟨yi, ⟨ih hi_le, hconv i hi_le⟩, α / (N : ℝ), rfl⟩⟩
      have hnext_eq :
          y + (((i + 1 : ℕ) : ℝ) / (N : ℝ) * α) • (v₁ + v₂) = wi + (α / (N : ℝ)) • v₂ := by
        dsimp [wi, yi]; push_cast
        ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hnext_ball : wi + (α / (N : ℝ)) • v₂ ∈ Metric.ball x r := by
        rw [← hnext_eq]; exact hconv (i + 1) hi
      rw [hnext_eq]
      exact hv₂ ⟨hnext_ball, mem_lineHull_iff.mpr ⟨wi, ⟨hwiX, hwiball⟩, α / (N : ℝ), rfl⟩⟩
  have hfinal := hind N le_rfl
  rwa [div_self (ne_of_gt hN_real), one_mul] at hfinal

/-- For a fixed radius $r > 0$, the vectors $v \in \mathbb{R}^n$ satisfying
$B(x, r) \cap L_v(X \cap B(x, r)) \subseteq X$ form a vector subspace of $\mathbb{R}^n$. -/
def strataSubspaceAtRadius (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) (r : ℝ) (hr : 0 < r) :
    Submodule ℝ (Fin n → ℝ) where
  carrier := {v | Metric.ball x r ∩ lineHull v (X ∩ Metric.ball x r) ⊆ X}
  zero_mem' := by
    change Metric.ball x r ∩ lineHull 0 (X ∩ Metric.ball x r) ⊆ X
    rw [lineHull_zero]; exact fun _ hz ↦ hz.2.1
  add_mem' {v₁ v₂} hv₁ hv₂ := ball_inter_lineHull_add_subset hr hv₁ hv₂
  smul_mem' c {v} hv :=
    Set.Subset.trans (Set.inter_subset_inter_right _ (lineHull_smul_subset c v _)) hv

@[simp, grind =] theorem mem_strataSubspaceAtRadius_iff {X : Set (Fin n → ℝ)} {x v : Fin n → ℝ}
    {r : ℝ} (hr : 0 < r) :
    v ∈ strataSubspaceAtRadius X x r hr ↔
      Metric.ball x r ∩ lineHull v (X ∩ Metric.ball x r) ⊆ X := by rfl

theorem strataSubspaceAtRadius_antitone {X : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r) :
    strataSubspaceAtRadius X x r hr ≤ strataSubspaceAtRadius X x s hs :=
  fun _ hv ↦ ball_inter_lineHull_subset_mono hsr hv

/-- The zero vector is always an $X$-stratum at every point $x \in \mathbb{R}^n$. -/
@[simp] theorem isStratumAt_zero (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) : IsStratumAt X x 0 :=
  ⟨1, zero_lt_one, (strataSubspaceAtRadius X x 1 zero_lt_one).zero_mem⟩

/-- The sum of two $X$-strata at $x$ is an $X$-stratum at $x$. -/
theorem IsStratumAt.add {X : Set (Fin n → ℝ)} {x v₁ v₂ : Fin n → ℝ}
    (hv₁ : IsStratumAt X x v₁) (hv₂ : IsStratumAt X x v₂) : IsStratumAt X x (v₁ + v₂) := by
  obtain ⟨r₁, hr₁, h₁⟩ := isStratumAt_iff.mp hv₁
  obtain ⟨r₂, hr₂, h₂⟩ := isStratumAt_iff.mp hv₂
  exact isStratumAt_iff.mpr ⟨min r₁ r₂, lt_min hr₁ hr₂,
    ball_inter_lineHull_add_subset (lt_min hr₁ hr₂)
      (ball_inter_lineHull_subset_mono (min_le_left _ _) h₁)
      (ball_inter_lineHull_subset_mono (min_le_right _ _) h₂)⟩

/-- Any scalar multiple of an $X$-stratum at $x$ is an $X$-stratum at $x$. -/
theorem IsStratumAt.smul {X : Set (Fin n → ℝ)} {x v : Fin n → ℝ}
    (c : ℝ) (hv : IsStratumAt X x v) : IsStratumAt X x (c • v) := by
  obtain ⟨r, hr, h⟩ := isStratumAt_iff.mp hv
  exact isStratumAt_iff.mpr ⟨r, hr, (strataSubspaceAtRadius X x r hr).smul_mem c h⟩

/-- The set $\mathrm{Str}_X(x)$ of $X$-strata at $x$ as a vector subspace of $\mathbb{R}^n$. -/
def strataSubspace (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) where
  carrier := strataSet X x
  zero_mem' := isStratumAt_zero X x
  add_mem' hv₁ hv₂ := hv₁.add hv₂
  smul_mem' c _ hv := hv.smul c

@[simp, grind =] theorem mem_strataSubspace_iff {X : Set (Fin n → ℝ)} {x v : Fin n → ℝ} :
    v ∈ strataSubspace X x ↔ IsStratumAt X x v := by rfl

@[simp] theorem coe_strataSubspace (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    (strataSubspace X x : Set (Fin n → ℝ)) = strataSet X x := by rfl

/-- If $v$ is an $X$-stratum at $x$, then for sufficiently small displacements $\alpha v$ from $x$,
membership in $X$ agrees with $x \in X$. -/
theorem IsStratumAt.mem_iff_add_smul_mem {X : Set (Fin n → ℝ)} {x v : Fin n → ℝ}
    (hv : IsStratumAt X x v) :
    ∃ r > 0, ∀ α : ℝ, ‖α • v‖ < r → (x ∈ X ↔ x + α • v ∈ X) := by
  obtain ⟨r, hr, h⟩ := isStratumAt_iff.mp hv
  refine ⟨r, hr, fun α hα ↦ ball_inter_lineHull_subset_iff.mp h x (Metric.mem_ball_self hr) α
    (by simpa [Metric.mem_ball, dist_eq_norm] using hα)⟩

lemma exists_pos_add_sub_smul_mem_of_isStratumAt {X : Set (Fin 2 → ℝ)}
    {x v : Fin 2 → ℝ} (hx : x ∈ X) (hv : IsStratumAt X x v) :
    ∃ α : ℝ, 0 < α ∧ ‖α • v‖ < 1 / 2 ∧ x + α • v ∈ X ∧ x + (-α) • v ∈ X := by
  obtain ⟨r, hr, hα⟩ := hv.mem_iff_add_smul_mem
  let s := min r (1 / 2); have hs : 0 < s := lt_min hr (by norm_num)
  let α := s / (2 * (‖v‖ + 1)); have hα_pos : 0 < α := by positivity
  have hnorm_s : ‖α • v‖ < s :=
    lt_trans (norm_smul_lt_half_of_le hs (le_of_lt hα_pos) le_rfl) (half_lt_self hs)
  have hnorm_r : ‖α • v‖ < r := lt_of_lt_of_le hnorm_s (min_le_left _ _)
  have hnorm_neg : ‖(-α) • v‖ < r := by simpa [neg_smul, norm_neg] using hnorm_r
  exact ⟨α, hα_pos, lt_of_lt_of_le hnorm_s (min_le_right _ _),
    (hα α hnorm_r).mp hx, (hα (-α) hnorm_neg).mp hx⟩

/-! ### Section 3.3: Point dimension, singular points, and the unit square / vertical lines -/

/-- The dimension $\dim_X(x)$ of a point $x \in \mathbb{R}^n$ relative to $X \subseteq \mathbb{R}^n$
is the vector-space dimension of $\mathrm{Str}_X(x)$. -/
noncomputable def pointDim (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) : ℕ :=
  Module.finrank ℝ (strataSubspace X x)

theorem pointDim_def (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    pointDim X x = Module.finrank ℝ (strataSubspace X x) := by rfl

theorem pointDim_le (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) : pointDim X x ≤ n := by
  simpa [pointDim_def, Module.finrank_fin_fun] using (strataSubspace X x).finrank_le

/-- A point $x \in \mathbb{R}^n$ is $X$-singular if its strata subspace $\mathrm{Str}_X(x)$ is
trivial ($\{0\}$). -/
def IsSingularPoint (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) : Prop := strataSubspace X x = ⊥

theorem isSingularPoint_def (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    IsSingularPoint X x ↔ strataSubspace X x = ⊥ := by rfl

@[grind =] theorem isSingularPoint_iff {X : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    IsSingularPoint X x ↔ strataSubspace X x = ⊥ := by rfl

/-- A point $x \in \mathbb{R}^n$ is $X$-nonsingular if $\mathrm{Str}_X(x) \ne \{0\}$. -/
def IsNonsingularPoint (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) : Prop := strataSubspace X x ≠ ⊥

theorem isNonsingularPoint_def (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    IsNonsingularPoint X x ↔ strataSubspace X x ≠ ⊥ := by rfl

@[grind =] theorem isNonsingularPoint_iff {X : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    IsNonsingularPoint X x ↔ strataSubspace X x ≠ ⊥ := by rfl

@[simp] theorem not_isSingularPoint_iff {X : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    ¬ IsSingularPoint X x ↔ IsNonsingularPoint X x := by
  rw [isSingularPoint_iff, isNonsingularPoint_iff]

theorem isNonsingularPoint_iff_exists_ne_zero {X : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    IsNonsingularPoint X x ↔ ∃ v ∈ strataSubspace X x, v ≠ 0 := by
  rw [isNonsingularPoint_iff, ne_eq, Submodule.eq_bot_iff]; push Not; rfl

/-- The set of all $X$-singular points in $\mathbb{R}^n$. -/
def singularPoints (X : Set (Fin n → ℝ)) : Set (Fin n → ℝ) := {x | IsSingularPoint X x}

theorem singularPoints_def (X : Set (Fin n → ℝ)) :
    singularPoints X = {x | IsSingularPoint X x} := by rfl

@[simp, grind =] theorem mem_singularPoints_iff {X : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ singularPoints X ↔ IsSingularPoint X x := by rfl

/-- Any point with an open ball contained in $X$ has $\mathrm{Str}_X(x) = \top$. -/
theorem strataSubspace_eq_top_of_ball_subset {X : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    {r : ℝ} (hr : 0 < r) (hx : Metric.ball x r ⊆ X) : strataSubspace X x = ⊤ := by
  rw [eq_top_iff]; exact fun _ _ ↦ isStratumAt_iff.mpr ⟨r, hr,
    Set.Subset.trans Set.inter_subset_left hx⟩

/-- Any point with an open ball disjoint from $X$ has $\mathrm{Str}_X(x) = \top$. -/
theorem strataSubspace_eq_top_of_ball_subset_compl {X : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    {r : ℝ} (hr : 0 < r) (hx : Metric.ball x r ⊆ Xᶜ) : strataSubspace X x = ⊤ := by
  rw [eq_top_iff]; refine fun v _ ↦ isStratumAt_iff.mpr ⟨r, hr, fun z ⟨_, hzhull⟩ ↦ ?_⟩
  obtain ⟨y, ⟨hyX, hyball⟩, _, _⟩ := mem_lineHull_iff.mp hzhull; exact (hx hyball hyX).elim

/-- The closed unit square $[0, 1]^2 \subseteq \mathbb{R}^2$. -/
def unitSquare : Set (Fin 2 → ℝ) := {x | (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1)}

theorem unitSquare_def :
    unitSquare = {x : Fin 2 → ℝ | (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1)} := by rfl

@[simp, grind =] theorem mem_unitSquare_iff {x : Fin 2 → ℝ} :
    x ∈ unitSquare ↔ (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1) := by rfl

/-- Every point in the open interior $(0, 1)^2$ of `unitSquare` has an open $L_\infty$-ball
contained in `unitSquare`. -/
theorem ball_subset_unitSquare_of_interior {x : Fin 2 → ℝ}
    (hx0 : 0 < x 0 ∧ x 0 < 1) (hx1 : 0 < x 1 ∧ x 1 < 1) :
    ∃ r > 0, Metric.ball x r ⊆ unitSquare := by
  let r := min (min (x 0) (1 - x 0)) (min (x 1) (1 - x 1))
  have hr : 0 < r := lt_min (lt_min hx0.1 (sub_pos.mpr hx0.2)) (lt_min hx1.1 (sub_pos.mpr hx1.2))
  refine ⟨r, hr, fun w hw ↦ ?_⟩
  obtain ⟨hw0, hw1⟩ := (mem_ball_fin2_iff hr).mp hw; rw [abs_lt] at hw0 hw1
  have hr0a : r ≤ x 0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr0b : r ≤ 1 - x 0 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hr1a : r ≤ x 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr1b : r ≤ 1 - x 1 := le_trans (min_le_right _ _) (min_le_right _ _)
  exact mem_unitSquare_iff.mpr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Any two points in the open interior $(0, 1)^2$ of `unitSquare` have the same
`unitSquare`-neighborhood. -/
theorem sameNeighborhood_unitSquare_of_interior {x y : Fin 2 → ℝ}
    (hx0 : 0 < x 0 ∧ x 0 < 1) (hx1 : 0 < x 1 ∧ x 1 < 1)
    (hy0 : 0 < y 0 ∧ y 0 < 1) (hy1 : 0 < y 1 ∧ y 1 < 1) : SameNeighborhood unitSquare x y := by
  obtain ⟨r₁, hr₁, h₁⟩ := ball_subset_unitSquare_of_interior hx0 hx1
  obtain ⟨r₂, hr₂, h₂⟩ := ball_subset_unitSquare_of_interior hy0 hy1
  exact sameNeighborhood_of_ball_subset hr₁ hr₂ h₁ h₂

/-- Every point outside `unitSquare` has an open $L_\infty$-ball disjoint from `unitSquare`. -/
theorem ball_subset_compl_unitSquare_of_not_mem {x : Fin 2 → ℝ} (hx : x ∉ unitSquare) :
    ∃ r > 0, Metric.ball x r ⊆ unitSquareᶜ := by
  rw [mem_unitSquare_iff] at hx; rcases not_and_or.mp hx with h0 | h1
  · rcases not_and_or.mp h0 with h0a | h0b
    · push Not at h0a; refine ⟨-x 0, neg_pos.mpr h0a, fun w hw hwsq ↦ ?_⟩
      linarith [(abs_lt.mp ((mem_ball_fin2_iff (neg_pos.mpr h0a)).mp hw).1).2,
        (mem_unitSquare_iff.mp hwsq).1.1]
    · push Not at h0b; refine ⟨x 0 - 1, sub_pos.mpr h0b, fun w hw hwsq ↦ ?_⟩
      linarith [(abs_lt.mp ((mem_ball_fin2_iff (sub_pos.mpr h0b)).mp hw).1).1,
        (mem_unitSquare_iff.mp hwsq).1.2]
  · rcases not_and_or.mp h1 with h1a | h1b
    · push Not at h1a; refine ⟨-x 1, neg_pos.mpr h1a, fun w hw hwsq ↦ ?_⟩
      linarith [(abs_lt.mp ((mem_ball_fin2_iff (neg_pos.mpr h1a)).mp hw).2).2,
        (mem_unitSquare_iff.mp hwsq).2.1]
    · push Not at h1b; refine ⟨x 1 - 1, sub_pos.mpr h1b, fun w hw hwsq ↦ ?_⟩
      linarith [(abs_lt.mp ((mem_ball_fin2_iff (sub_pos.mpr h1b)).mp hw).2).1,
        (mem_unitSquare_iff.mp hwsq).2.2]

/-- Any two points in the complement of `unitSquare` have the same `unitSquare`-neighborhood. -/
theorem sameNeighborhood_unitSquare_of_not_mem {x y : Fin 2 → ℝ}
    (hx : x ∉ unitSquare) (hy : y ∉ unitSquare) : SameNeighborhood unitSquare x y := by
  obtain ⟨r₁, hr₁, h₁⟩ := ball_subset_compl_unitSquare_of_not_mem hx
  obtain ⟨r₂, hr₂, h₂⟩ := ball_subset_compl_unitSquare_of_not_mem hy
  exact sameNeighborhood_of_ball_subset_compl hr₁ hr₂ h₁ h₂

/-- Any two points on a horizontal open edge $(0, 1) \times \{c\}$ ($c \in \{0, 1\}$) of
`unitSquare` have the same `unitSquare`-neighborhood. -/
theorem sameNeighborhood_unitSquare_horizEdge {x y : Fin 2 → ℝ} {c : ℝ}
    (hx0 : 0 < x 0 ∧ x 0 < 1) (hx1 : x 1 = c)
    (hy0 : 0 < y 0 ∧ y 0 < 1) (hy1 : y 1 = c) : SameNeighborhood unitSquare x y := by
  let r := min (min (x 0) (1 - x 0)) (min (min (y 0) (1 - y 0)) 1)
  have hr : 0 < r := lt_min (lt_min hx0.1 (sub_pos.mpr hx0.2))
    (lt_min (lt_min hy0.1 (sub_pos.mpr hy0.2)) zero_lt_one)
  refine sameNeighborhood_iff.mpr ⟨r, hr, fun t ht ↦ ?_⟩
  obtain ⟨ht0, _⟩ := (norm_fin2_lt_iff hr).mp ht; rw [abs_lt] at ht0
  have hrx0 : r ≤ x 0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hrx1 : r ≤ 1 - x 0 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hry0 : r ≤ y 0 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hry1 : r ≤ 1 - y 0 :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  simp only [mem_unitSquare_iff, Pi.add_apply, hx1, hy1]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨⟨by linarith, by linarith⟩, h⟩,
    fun ⟨_, h⟩ ↦ ⟨⟨by linarith, by linarith⟩, h⟩⟩

/-- Any two points on the bottom open edge $(0, 1) \times \{0\}$ of `unitSquare` have the same
`unitSquare`-neighborhood. -/
theorem sameNeighborhood_unitSquare_bottomEdge {x y : Fin 2 → ℝ}
    (hx0 : 0 < x 0 ∧ x 0 < 1) (hx1 : x 1 = 0)
    (hy0 : 0 < y 0 ∧ y 0 < 1) (hy1 : y 1 = 0) : SameNeighborhood unitSquare x y :=
  sameNeighborhood_unitSquare_horizEdge hx0 hx1 hy0 hy1

/-- Any two points on a vertical open edge $\{c\} \times (0, 1)$ ($c \in \{0, 1\}$) of
`unitSquare` have the same `unitSquare`-neighborhood. -/
theorem sameNeighborhood_unitSquare_vertEdge {x y : Fin 2 → ℝ} {c : ℝ}
    (hx0 : x 0 = c) (hx1 : 0 < x 1 ∧ x 1 < 1)
    (hy0 : y 0 = c) (hy1 : 0 < y 1 ∧ y 1 < 1) : SameNeighborhood unitSquare x y := by
  let r := min (min (x 1) (1 - x 1)) (min (min (y 1) (1 - y 1)) 1)
  have hr : 0 < r := lt_min (lt_min hx1.1 (sub_pos.mpr hx1.2))
    (lt_min (lt_min hy1.1 (sub_pos.mpr hy1.2)) zero_lt_one)
  refine sameNeighborhood_iff.mpr ⟨r, hr, fun t ht ↦ ?_⟩
  obtain ⟨_, ht1⟩ := (norm_fin2_lt_iff hr).mp ht; rw [abs_lt] at ht1
  have hrx0 : r ≤ x 1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hrx1 : r ≤ 1 - x 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hry0 : r ≤ y 1 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hry1 : r ≤ 1 - y 1 :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  simp only [mem_unitSquare_iff, Pi.add_apply, hx0, hy0]
  exact ⟨fun ⟨h, _⟩ ↦ ⟨h, ⟨by linarith, by linarith⟩⟩,
    fun ⟨h, _⟩ ↦ ⟨h, ⟨by linarith, by linarith⟩⟩⟩

private lemma eq_zero_of_sameNeighborhood_unitSquare_zero_coord {x y : Fin 2 → ℝ} {i : Fin 2}
    (hx : x ∈ unitSquare) (hxi : x i = 0) (h : SameNeighborhood unitSquare x y) : y i = 0 := by
  have hy : y ∈ unitSquare := h.mem_iff.mp hx
  obtain ⟨r, hr, ht⟩ := sameNeighborhood_iff.mp h
  rw [mem_unitSquare_iff] at hx hy
  fin_cases i
  · change x 0 = 0 at hxi
    by_contra hne
    let δ := min (r / 2) (y 0)
    have hδ : 0 < δ := lt_min (half_pos hr) (lt_of_le_of_ne hy.1.1 (Ne.symm hne))
    have hδr : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    have hδy : δ ≤ y 0 := min_le_right _ _
    have hnorm : ‖(![-δ, 0] : Fin 2 → ℝ)‖ < r := by
      rw [norm_fin2_lt_iff hr]; simp [abs_of_pos hδ, hδr, hr]
    have hyt : y + ![-δ, 0] ∈ unitSquare := by
      rw [mem_unitSquare_iff]; simp only [Pi.add_apply, vec2_zero, vec2_one, add_zero]
      exact ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩, hy.2⟩
    have hxt := mem_unitSquare_iff.mp ((ht ![-δ, 0] hnorm).mpr hyt)
    simp only [Pi.add_apply, vec2_zero, hxi, zero_add] at hxt; linarith [hxt.1.1]
  · change x 1 = 0 at hxi
    by_contra hne
    let δ := min (r / 2) (y 1)
    have hδ : 0 < δ := lt_min (half_pos hr) (lt_of_le_of_ne hy.2.1 (Ne.symm hne))
    have hδr : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    have hδy : δ ≤ y 1 := min_le_right _ _
    have hnorm : ‖(![0, -δ] : Fin 2 → ℝ)‖ < r := by
      rw [norm_fin2_lt_iff hr]; simp [abs_of_pos hδ, hδr, hr]
    have hyt : y + ![0, -δ] ∈ unitSquare := by
      rw [mem_unitSquare_iff]; simp only [Pi.add_apply, vec2_zero, vec2_one, add_zero]
      exact ⟨hy.1, ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩⟩
    have hxt := mem_unitSquare_iff.mp ((ht ![0, -δ] hnorm).mpr hyt)
    simp only [Pi.add_apply, vec2_one, hxi, zero_add] at hxt; linarith [hxt.2.1]

private lemma eq_one_of_sameNeighborhood_unitSquare_one_coord {x y : Fin 2 → ℝ} {i : Fin 2}
    (hx : x ∈ unitSquare) (hxi : x i = 1) (h : SameNeighborhood unitSquare x y) : y i = 1 := by
  have hy : y ∈ unitSquare := h.mem_iff.mp hx
  obtain ⟨r, hr, ht⟩ := sameNeighborhood_iff.mp h
  rw [mem_unitSquare_iff] at hx hy
  fin_cases i
  · change x 0 = 1 at hxi
    by_contra hne
    let δ := min (r / 2) (1 - y 0)
    have hδ : 0 < δ := lt_min (half_pos hr) (sub_pos.mpr (lt_of_le_of_ne hy.1.2 hne))
    have hδr : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    have hδy : δ ≤ 1 - y 0 := min_le_right _ _
    have hnorm : ‖(![δ, 0] : Fin 2 → ℝ)‖ < r := by
      rw [norm_fin2_lt_iff hr]; simp [abs_of_pos hδ, hδr, hr]
    have hyt : y + ![δ, 0] ∈ unitSquare := by
      rw [mem_unitSquare_iff]; simp only [Pi.add_apply, vec2_zero, vec2_one, add_zero]
      exact ⟨⟨by linarith [hy.1.1], by linarith⟩, hy.2⟩
    have hxt := mem_unitSquare_iff.mp ((ht ![δ, 0] hnorm).mpr hyt)
    simp only [Pi.add_apply, vec2_zero, hxi] at hxt; linarith [hxt.1.2]
  · change x 1 = 1 at hxi
    by_contra hne
    let δ := min (r / 2) (1 - y 1)
    have hδ : 0 < δ := lt_min (half_pos hr) (sub_pos.mpr (lt_of_le_of_ne hy.2.2 hne))
    have hδr : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    have hδy : δ ≤ 1 - y 1 := min_le_right _ _
    have hnorm : ‖(![0, δ] : Fin 2 → ℝ)‖ < r := by
      rw [norm_fin2_lt_iff hr]; simp [abs_of_pos hδ, hδr, hr]
    have hyt : y + ![0, δ] ∈ unitSquare := by
      rw [mem_unitSquare_iff]; simp only [Pi.add_apply, vec2_zero, vec2_one, add_zero]
      exact ⟨hy.1, ⟨by linarith [hy.2.1], by linarith⟩⟩
    have hxt := mem_unitSquare_iff.mp ((ht ![0, δ] hnorm).mpr hyt)
    simp only [Pi.add_apply, vec2_one, hxi] at hxt; linarith [hxt.2.2]

/-- The vertex `![0, 0]` is alone in its `unitSquare`-neighborhood equivalence class. -/
theorem neighborhoodClass_unitSquare_origin :
    neighborhoodClass unitSquare ![0, 0] = {![0, 0]} := by
  ext y; rw [mem_neighborhoodClass_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ fin2_ext
    (eq_zero_of_sameNeighborhood_unitSquare_zero_coord (i := 0) (by simp) rfl h)
    (eq_zero_of_sameNeighborhood_unitSquare_zero_coord (i := 1) (by simp) rfl h), ?_⟩
  rintro rfl; exact sameNeighborhood_refl unitSquare ![0, 0]

/-- Canonical representatives of the 10 `SameNeighborhood unitSquare` equivalence classes:
interior, exterior, four vertices, and four open edges (`\label{ex:square}`). -/
noncomputable def unitSquareRep : Fin 10 → Fin 2 → ℝ
  | 0 => ![1 / 2, 1 / 2]
  | 1 => ![-1, -1]
  | 2 => ![0, 0]
  | 3 => ![1, 0]
  | 4 => ![0, 1]
  | 5 => ![1, 1]
  | 6 => ![1 / 2, 0]
  | 7 => ![1 / 2, 1]
  | 8 => ![0, 1 / 2]
  | 9 => ![1, 1 / 2]

/-- `unitSquareRep` induces a bijection onto the quotient of $\mathbb{R}^2$ by
`sameNeighborhoodSetoid unitSquare`. -/
theorem bijective_quotientMk_unitSquareRep :
    Function.Bijective
      (fun i : Fin 10 ↦ Quotient.mk (sameNeighborhoodSetoid unitSquare) (unitSquareRep i)) := by
  constructor
  · intro i j hij
    have h : SameNeighborhood unitSquare (unitSquareRep i) (unitSquareRep j) :=
      Quotient.exact hij
    have hin : ∀ k : Fin 10, k ≠ 1 → unitSquareRep k ∈ unitSquare := by
      intro k hk; fin_cases k <;>
        first | exact (hk rfl).elim | (rw [mem_unitSquare_iff]; norm_num [unitSquareRep])
    have hout : unitSquareRep 1 ∉ unitSquare := by
      rw [mem_unitSquare_iff]; norm_num [unitSquareRep]
    have hz0 : ∀ k : Fin 10, (unitSquareRep k) 0 = 0 ↔ k = 2 ∨ k = 4 ∨ k = 8 := by
      intro k; fin_cases k <;> norm_num [unitSquareRep]
    have ho0 : ∀ k : Fin 10, (unitSquareRep k) 0 = 1 ↔ k = 3 ∨ k = 5 ∨ k = 9 := by
      intro k; fin_cases k <;> norm_num [unitSquareRep]
    have hz1 : ∀ k : Fin 10, (unitSquareRep k) 1 = 0 ↔ k = 2 ∨ k = 3 ∨ k = 6 := by
      intro k; fin_cases k <;> norm_num [unitSquareRep]
    have ho1 : ∀ k : Fin 10, (unitSquareRep k) 1 = 1 ↔ k = 4 ∨ k = 5 ∨ k = 7 := by
      intro k; fin_cases k <;> norm_num [unitSquareRep]
    by_cases hi1 : i = 1
    · subst hi1; by_contra hj1
      exact hout (h.mem_iff.mpr (hin j (Ne.symm hj1)))
    · by_cases hj1 : j = 1
      · subst hj1; exact (hout (h.mem_iff.mp (hin i hi1))).elim
      · have hi_mem := hin i hi1
        have hj_mem := hin j hj1
        have hc0z : (unitSquareRep i) 0 = 0 ↔ (unitSquareRep j) 0 = 0 :=
          ⟨fun hx ↦ eq_zero_of_sameNeighborhood_unitSquare_zero_coord (i := 0) hi_mem hx h,
           fun hy ↦ eq_zero_of_sameNeighborhood_unitSquare_zero_coord (i := 0) hj_mem hy h.symm⟩
        have hc0o : (unitSquareRep i) 0 = 1 ↔ (unitSquareRep j) 0 = 1 :=
          ⟨fun hx ↦ eq_one_of_sameNeighborhood_unitSquare_one_coord (i := 0) hi_mem hx h,
           fun hy ↦ eq_one_of_sameNeighborhood_unitSquare_one_coord (i := 0) hj_mem hy h.symm⟩
        have hc1z : (unitSquareRep i) 1 = 0 ↔ (unitSquareRep j) 1 = 0 :=
          ⟨fun hx ↦ eq_zero_of_sameNeighborhood_unitSquare_zero_coord (i := 1) hi_mem hx h,
           fun hy ↦ eq_zero_of_sameNeighborhood_unitSquare_zero_coord (i := 1) hj_mem hy h.symm⟩
        have hc1o : (unitSquareRep i) 1 = 1 ↔ (unitSquareRep j) 1 = 1 :=
          ⟨fun hx ↦ eq_one_of_sameNeighborhood_unitSquare_one_coord (i := 1) hi_mem hx h,
           fun hy ↦ eq_one_of_sameNeighborhood_unitSquare_one_coord (i := 1) hj_mem hy h.symm⟩
        rw [hz0, hz0] at hc0z; rw [ho0, ho0] at hc0o
        rw [hz1, hz1] at hc1z; rw [ho1, ho1] at hc1o
        fin_cases i <;> fin_cases j <;> simp_all
  · intro q
    refine Quotient.inductionOn q fun x ↦ ?_
    by_cases hx : x ∈ unitSquare
    · obtain ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩ := mem_unitSquare_iff.mp hx
      rcases eq_or_lt_of_le hx0a with hx0_0 | hx0_pos
      · rcases eq_or_lt_of_le hx1a with hx1_0 | hx1_pos
        · exact ⟨2, Quotient.sound (by
            have hxeq : x = ![0, 0] := fin2_ext hx0_0.symm hx1_0.symm
            rw [hxeq]; exact sameNeighborhood_refl _ _)⟩
        · rcases eq_or_lt_of_le hx1b with hx1_1 | hx1_lt1
          · exact ⟨4, Quotient.sound (by
            have hxeq : x = ![0, 1] := fin2_ext hx0_0.symm hx1_1
            rw [hxeq]; exact sameNeighborhood_refl _ _)⟩
          · exact ⟨8, Quotient.sound (sameNeighborhood_unitSquare_vertEdge
              (by simp [unitSquareRep]) (by norm_num [unitSquareRep])
              hx0_0.symm ⟨hx1_pos, hx1_lt1⟩)⟩
      · rcases eq_or_lt_of_le hx0b with hx0_1 | hx0_lt1
        · rcases eq_or_lt_of_le hx1a with hx1_0 | hx1_pos
          · exact ⟨3, Quotient.sound (by
              have hxeq : x = ![1, 0] := fin2_ext hx0_1 hx1_0.symm
              rw [hxeq]; exact sameNeighborhood_refl _ _)⟩
          · rcases eq_or_lt_of_le hx1b with hx1_1 | hx1_lt1
            · exact ⟨5, Quotient.sound (by
                have hxeq : x = ![1, 1] := fin2_ext hx0_1 hx1_1
                rw [hxeq]; exact sameNeighborhood_refl _ _)⟩
            · exact ⟨9, Quotient.sound (sameNeighborhood_unitSquare_vertEdge
                (by simp [unitSquareRep]) (by norm_num [unitSquareRep])
                hx0_1 ⟨hx1_pos, hx1_lt1⟩)⟩
        · rcases eq_or_lt_of_le hx1a with hx1_0 | hx1_pos
          · exact ⟨6, Quotient.sound (sameNeighborhood_unitSquare_horizEdge
              (by norm_num [unitSquareRep]) (by simp [unitSquareRep])
              ⟨hx0_pos, hx0_lt1⟩ hx1_0.symm)⟩
          · rcases eq_or_lt_of_le hx1b with hx1_1 | hx1_lt1
            · exact ⟨7, Quotient.sound (sameNeighborhood_unitSquare_horizEdge
                (by norm_num [unitSquareRep]) (by simp [unitSquareRep])
                ⟨hx0_pos, hx0_lt1⟩ hx1_1)⟩
            · exact ⟨0, Quotient.sound (sameNeighborhood_unitSquare_of_interior
                (by norm_num [unitSquareRep]) (by norm_num [unitSquareRep])
                ⟨hx0_pos, hx0_lt1⟩ ⟨hx1_pos, hx1_lt1⟩)⟩
    · exact ⟨1, Quotient.sound (sameNeighborhood_unitSquare_of_not_mem
        (by rw [mem_unitSquare_iff]; norm_num [unitSquareRep]) hx)⟩

/-- Example 3.2 (`\label{ex:square}`): `unitSquare` induces exactly $10$ $\sim$-equivalence
classes in $\mathbb{R}^2$. -/
theorem card_sameNeighborhood_unitSquare :
    Nat.card (Quotient (sameNeighborhoodSetoid unitSquare)) = 10 := by
  simpa using (Nat.card_congr (Equiv.ofBijective _ bijective_quotientMk_unitSquareRep)).symm

/-- Every point in the open interior $(0, 1)^2$ of `unitSquare` has full strata subspace
$\mathrm{Str}_{\mathrm{unitSquare}}(x) = \mathbb{R}^2$. -/
theorem strataSubspace_unitSquare_of_interior {x : Fin 2 → ℝ}
    (hx0 : 0 < x 0 ∧ x 0 < 1) (hx1 : 0 < x 1 ∧ x 1 < 1) : strataSubspace unitSquare x = ⊤ := by
  obtain ⟨r, hr, hsub⟩ := ball_subset_unitSquare_of_interior hx0 hx1
  exact strataSubspace_eq_top_of_ball_subset hr hsub

/-- Every point in the exterior of `unitSquare` has full strata subspace
$\mathrm{Str}_{\mathrm{unitSquare}}(x) = \mathbb{R}^2$. -/
theorem strataSubspace_unitSquare_of_not_mem {x : Fin 2 → ℝ} (hx : x ∉ unitSquare) :
    strataSubspace unitSquare x = ⊤ := by
  obtain ⟨r, hr, hsub⟩ := ball_subset_compl_unitSquare_of_not_mem hx
  exact strataSubspace_eq_top_of_ball_subset_compl hr hsub

/-- The vertex `![0, 0]` of `unitSquare` is a singular point
($\mathrm{Str}_{\mathrm{unitSquare}}(![0, 0]) = \{0\}$). -/
theorem isSingularPoint_unitSquare_origin : IsSingularPoint unitSquare ![0, 0] := by
  rw [isSingularPoint_iff, Submodule.eq_bot_iff]; intro v hv
  obtain ⟨α, hα, _, hpos, hneg⟩ :=
    exists_pos_add_sub_smul_mem_of_isStratumAt (by simp [mem_unitSquare_iff]) hv
  have hp := mem_unitSquare_iff.mp hpos
  have hn := mem_unitSquare_iff.mp hneg
  have hp0 : 0 ≤ ((![0, 0] : Fin 2 → ℝ) + α • v) 0 := hp.1.1
  have hn0 : 0 ≤ ((![0, 0] : Fin 2 → ℝ) + (-α) • v) 0 := hn.1.1
  have hp1 : 0 ≤ ((![0, 0] : Fin 2 → ℝ) + α • v) 1 := hp.2.1
  have hn1 : 0 ≤ ((![0, 0] : Fin 2 → ℝ) + (-α) • v) 1 := hn.2.1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec2_zero, vec2_one, zero_add,
    neg_mul] at hp0 hn0 hp1 hn1
  exact fin2_ext (by simp; nlinarith) (by simp; nlinarith)

/-- Any point $x$ on the bottom open edge $(0, 1) \times \{0\}$ of `unitSquare` has 1-dimensional
strata subspace spanned by `![1, 0]`. -/
theorem strataSubspace_unitSquare_of_bottomEdge {x : Fin 2 → ℝ}
    (hx0 : 0 < x 0 ∧ x 0 < 1) (hx1 : x 1 = 0) :
    strataSubspace unitSquare x = Submodule.span ℝ {![1, 0]} := by
  ext v; rw [mem_strataSubspace_iff, mem_span_e0_iff]; constructor
  · intro hv
    have hxmem : x ∈ unitSquare :=
      mem_unitSquare_iff.mpr ⟨⟨le_of_lt hx0.1, le_of_lt hx0.2⟩, by simp [hx1]⟩
    obtain ⟨α, hα, _, hpos, hneg⟩ := exists_pos_add_sub_smul_mem_of_isStratumAt hxmem hv
    have hp1 : 0 ≤ (x + α • v) 1 := (mem_unitSquare_iff.mp hpos).2.1
    have hn1 : 0 ≤ (x + (-α) • v) 1 := (mem_unitSquare_iff.mp hneg).2.1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx1, zero_add, neg_mul] at hp1 hn1
    nlinarith
  · intro hv1
    let r := min (x 0) (1 - x 0); have hr : 0 < r := lt_min hx0.1 (sub_pos.mpr hx0.2)
    refine isStratumAt_iff.mpr ⟨r, hr, fun z ⟨hzball, hzhull⟩ ↦ ?_⟩
    obtain ⟨y, ⟨hyX, _⟩, α, rfl⟩ := mem_lineHull_iff.mp hzhull
    obtain ⟨hz0, _⟩ := (mem_ball_fin2_iff hr).mp hzball; rw [abs_lt] at hz0
    have hrx0 : r ≤ x 0 := min_le_left _ _; have hrx1 : r ≤ 1 - x 0 := min_le_right _ _
    rw [mem_unitSquare_iff] at hyX ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv1, mul_zero, add_zero] at hz0 ⊢
    exact ⟨⟨by linarith, by linarith⟩, hyX.2⟩

/-- The bottom-edge midpoint `![1/2, 0]` of `unitSquare` has strata subspace spanned by
`![1, 0]`. -/
theorem strataSubspace_unitSquare_bottomMidpoint :
    strataSubspace unitSquare ![1 / 2, 0] = Submodule.span ℝ {![1, 0]} :=
  strataSubspace_unitSquare_of_bottomEdge (by norm_num) rfl

/-- The bottom-edge midpoint `![1/2, 0]` of `unitSquare` has point dimension $1$. -/
theorem pointDim_unitSquare_bottomMidpoint : pointDim unitSquare ![1 / 2, 0] = 1 := by
  rw [pointDim_def, strataSubspace_unitSquare_bottomMidpoint]
  refine finrank_span_singleton fun h ↦ ?_
  have h0 : (![1, 0] : Fin 2 → ℝ) 0 = (0 : Fin 2 → ℝ) 0 := by rw [h]
  norm_num at h0

/-- The union of vertical lines $\{x \in \mathbb{R}^2 \mid \exists m \ge 1, x_0 = 1/m\}$. -/
def invNatLines : Set (Fin 2 → ℝ) := {x | ∃ m : ℕ, 0 < m ∧ x 0 = 1 / (m : ℝ)}

theorem invNatLines_def :
    invNatLines = {x : Fin 2 → ℝ | ∃ m : ℕ, 0 < m ∧ x 0 = 1 / (m : ℝ)} := by rfl

@[simp, grind =] theorem mem_invNatLines_iff {x : Fin 2 → ℝ} :
    x ∈ invNatLines ↔ ∃ m : ℕ, 0 < m ∧ x 0 = 1 / (m : ℝ) := by rfl

/-- The vertical vector `![0, 1]` is an `invNatLines`-stratum at every point
$x \in \mathbb{R}^2$. -/
theorem isStratumAt_invNatLines_vertical (x : Fin 2 → ℝ) :
    IsStratumAt invNatLines x ![0, 1] := by
  refine isStratumAt_iff.mpr ⟨1, zero_lt_one, fun z ⟨_, hzhull⟩ ↦ ?_⟩
  obtain ⟨y, ⟨hyX, _⟩, α, rfl⟩ := mem_lineHull_iff.mp hzhull
  obtain ⟨m, hm, hym⟩ := mem_invNatLines_iff.mp hyX
  exact mem_invNatLines_iff.mpr ⟨m, hm, by simpa using hym⟩

/-- Every point $x \in \mathbb{R}^2$ is nonsingular with respect to `invNatLines`. -/
theorem isNonsingularPoint_invNatLines (x : Fin 2 → ℝ) : IsNonsingularPoint invNatLines x := by
  rw [isNonsingularPoint_iff_exists_ne_zero]
  refine ⟨![0, 1], isStratumAt_invNatLines_vertical x, fun h ↦ ?_⟩
  have h1 : (![0, 1] : Fin 2 → ℝ) 1 = (0 : Fin 2 → ℝ) 1 := by rw [h]
  norm_num at h1

/-- The set `invNatLines` has no singular points (`singularPoints invNatLines = ∅`). -/
@[simp] theorem singularPoints_invNatLines : singularPoints invNatLines = ∅ := by
  ext x; rw [mem_singularPoints_iff, Set.mem_empty_iff_false, iff_false, not_isSingularPoint_iff]
  exact isNonsingularPoint_invNatLines x

end Papers.arxiv_2002_04282
