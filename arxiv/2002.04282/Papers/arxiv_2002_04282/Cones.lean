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

public import Papers.arxiv_2002_04282.Adjacency
public import Papers.arxiv_2002_04282.QuantifierElimination

/-!
# Rational Cones, Local Neighborhoods, and Singular Points in $\langle \mathbb{R}, +, <, 1 \rangle$

Rational cones with apex $\xi$, homogeneous rational cones at the origin, finite unions of
homogeneous origin cones (`IsOriginConeUnion`), finiteness of local neighborhoods and
$\sim_X$-equivalence classes, finiteness of distinct strata subspaces, and finiteness and
rationality of singular points for $\langle \mathbb{R}, +, <, 1 \rangle$-definable sets in
$\mathbb{R}^n$, from Section 4.1 of Alexis Bès and Christian Choffrut, *"Theories of real addition
with and without a predicate for integers"* (`arXiv:2002.04282v1`), under standard Lean axioms.

## Main declarations

- `IsRatConeWithApex`, `IsRatConeAtOrigin`, `IsHomogRatConeAtOrigin`: rational cones with apex
  $\xi$, cones with apex $0$, and homogeneous rational cones at $0$, together with definability,
  origin/empty/universe instances, convexity, and positive-scaling invariance.
- `IsOriginConeUnion`, `IsSmallDefinable.exists_finite_localNeighborhoods`: local neighborhoods as
  finite unions of homogeneous rational cones at the origin and existence of a finite family of
  local neighborhoods covering all points of $\mathbb{R}^n$ (`\label{pr:neighborhood-1}`).
- `IsSmallDefinable.finite_neighborhoodClasses`,
  `IsSmallDefinable.finite_range_strataSubspace`,
  `IsSmallDefinable.exists_finite_cones_for_classes`: finite index of $\sim_X$, finitely many
  distinct strata subspaces $\mathrm{Str}_X(x)$, and uniform finite cone families for
  $\sim_X$-classes (`\label{cor:finite-tilda-Ss}`).
- `IsSmallDefinable.finite_singularPoints`, `IsSmallDefinable.rat_of_mem_singularPoints`:
  every $\langle \mathbb{R}, +, <, 1 \rangle$-definable set has finitely many singular points and
  all of their coordinates are rational (`\label{pr:finitely-many-singular-points}`, first half).

## Source correspondence

- Section 4.1 (`\label{sec:local-properties}`):
  - `\label{de:cone}` $\leftrightarrow$ `IsRatConeWithApex`, `IsRatConeAtOrigin`,
    `IsHomogRatConeAtOrigin`, `IsRatConeWithApex.singleton_origin`, `IsRatConeAtOrigin.empty`
  - `\label{de:local-neighborhoods}`, `\label{pr:neighborhood-1}` $\leftrightarrow$
    `IsOriginConeUnion`, `IsSmallDefinable.exists_finite_localNeighborhoods`
  - `\label{cor:finite-tilda-Ss}` $\leftrightarrow$
    `IsSmallDefinable.finite_neighborhoodClasses`,
    `IsSmallDefinable.finite_range_strataSubspace`,
    `IsSmallDefinable.exists_finite_cones_for_classes`
  - `\label{pr:finitely-many-singular-points}` (for $\langle \mathbb{R}, +, <, 1 \rangle$)
    $\leftrightarrow$ `IsSmallDefinable.finite_singularPoints`,
    `IsSmallDefinable.rat_of_mem_singularPoints`
-/

public section

namespace Papers.arxiv_2002_04282

open Set

/-! ### Section 4.1.1: Rational Cones with Apex $\xi$ and Homogeneous Cones at the Origin -/

/-- A subset $C \subseteq \mathbb{R}^n$ is a rational cone with apex $\xi \in \mathbb{R}^n$ if it
is a finite intersection of strict and weak half-spaces of the form $u(x - \xi) < b$ and
$u(x - \xi) \le b$ with rational linear forms $u$ and rational bounds $b \in \mathbb{Q}$
(`\label{de:cone}`). -/
def IsRatConeWithApex {n : ℕ} (ξ : Fin n → ℝ) (C : Set (Fin n → ℝ)) : Prop :=
  ∃ (S W : Finset ((Fin n → ℚ) × ℚ)),
    C = (⋂ p ∈ S, {x | evalRatLinear p.1 (x - ξ) < (p.2 : ℝ)}) ∩
      (⋂ p ∈ W, {x | evalRatLinear p.1 (x - ξ) ≤ (p.2 : ℝ)})

lemma isRatConeWithApex_def {n : ℕ} (ξ : Fin n → ℝ) (C : Set (Fin n → ℝ)) :
    IsRatConeWithApex ξ C ↔
      ∃ (S W : Finset ((Fin n → ℚ) × ℚ)),
        C = (⋂ p ∈ S, {x | evalRatLinear p.1 (x - ξ) < (p.2 : ℝ)}) ∩
          (⋂ p ∈ W, {x | evalRatLinear p.1 (x - ξ) ≤ (p.2 : ℝ)}) := by rfl

@[grind =]
lemma isRatConeWithApex_iff {n : ℕ} {ξ : Fin n → ℝ} {C : Set (Fin n → ℝ)} :
    IsRatConeWithApex ξ C ↔
      ∃ (S W : Finset ((Fin n → ℚ) × ℚ)),
        C = (⋂ p ∈ S, {x | evalRatLinear p.1 (x - ξ) < (p.2 : ℝ)}) ∩
          (⋂ p ∈ W, {x | evalRatLinear p.1 (x - ξ) ≤ (p.2 : ℝ)}) := by rfl

/-- A subset $C \subseteq \mathbb{R}^n$ is a rational cone with apex at the origin $0$ if it
satisfies `IsRatConeWithApex 0 C` (`\label{de:cone}`). -/
def IsRatConeAtOrigin {n : ℕ} (C : Set (Fin n → ℝ)) : Prop :=
  IsRatConeWithApex 0 C

lemma isRatConeAtOrigin_def {n : ℕ} (C : Set (Fin n → ℝ)) :
    IsRatConeAtOrigin C ↔ IsRatConeWithApex 0 C := by rfl

@[grind =]
lemma isRatConeAtOrigin_iff {n : ℕ} {C : Set (Fin n → ℝ)} :
    IsRatConeAtOrigin C ↔ IsRatConeWithApex 0 C := by rfl

/-- A subset $C \subseteq \mathbb{R}^n$ is a homogeneous rational cone at the origin if it is a
finite intersection of open and closed rational half-spaces with right-hand side $0$. -/
def IsHomogRatConeAtOrigin {n : ℕ} (C : Set (Fin n → ℝ)) : Prop :=
  ∃ (S W : Finset (Fin n → ℚ)),
    C = (⋂ a ∈ S, ratStrictHalfSpace a 0) ∩ (⋂ a ∈ W, ratWeakHalfSpace a 0)

lemma isHomogRatConeAtOrigin_def {n : ℕ} (C : Set (Fin n → ℝ)) :
    IsHomogRatConeAtOrigin C ↔
      ∃ (S W : Finset (Fin n → ℚ)),
        C = (⋂ a ∈ S, ratStrictHalfSpace a 0) ∩ (⋂ a ∈ W, ratWeakHalfSpace a 0) := by rfl

@[grind =]
lemma isHomogRatConeAtOrigin_iff {n : ℕ} {C : Set (Fin n → ℝ)} :
    IsHomogRatConeAtOrigin C ↔
      ∃ (S W : Finset (Fin n → ℚ)),
        C = (⋂ a ∈ S, ratStrictHalfSpace a 0) ∩ (⋂ a ∈ W, ratWeakHalfSpace a 0) := by rfl

/-- A set $C \subseteq \mathbb{R}^n$ is a rational cone with apex $\xi$ if and only if $C$ is the
translate by $\xi$ of a rational polyhedron. -/
lemma isRatConeWithApex_iff_exists_isRatPolyhedron {n : ℕ} {ξ : Fin n → ℝ}
    {C : Set (Fin n → ℝ)} :
    IsRatConeWithApex ξ C ↔ ∃ P : Set (Fin n → ℝ), IsRatPolyhedron P ∧ C = {x | x - ξ ∈ P} := by
  rw [isRatConeWithApex_iff]
  constructor
  · rintro ⟨S, W, rfl⟩
    refine ⟨(⋂ p ∈ S, ratStrictHalfSpace p.1 p.2) ∩ (⋂ p ∈ W, ratWeakHalfSpace p.1 p.2),
      isRatPolyhedron_iff.mpr ⟨S, W, rfl⟩, ?_⟩
    ext x
    simp [mem_ratStrictHalfSpace_iff, mem_ratWeakHalfSpace_iff]
  · rintro ⟨P, hP, rfl⟩
    rcases isRatPolyhedron_iff.mp hP with ⟨S, W, rfl⟩
    refine ⟨S, W, ?_⟩
    ext x
    simp [mem_ratStrictHalfSpace_iff, mem_ratWeakHalfSpace_iff]

/-- A rational cone at the origin is equivalently a rational polyhedron in $\mathbb{R}^n$. -/
lemma isRatConeAtOrigin_iff_isRatPolyhedron {n : ℕ} {C : Set (Fin n → ℝ)} :
    IsRatConeAtOrigin C ↔ IsRatPolyhedron C := by
  have hS : ∀ p : (Fin n → ℚ) × ℚ,
      {x : Fin n → ℝ | evalRatLinear p.1 x < (p.2 : ℝ)} = ratStrictHalfSpace p.1 p.2 :=
    fun p ↦ by ext x; simp
  have hW : ∀ p : (Fin n → ℚ) × ℚ,
      {x : Fin n → ℝ | evalRatLinear p.1 x ≤ (p.2 : ℝ)} = ratWeakHalfSpace p.1 p.2 :=
    fun p ↦ by ext x; simp
  rw [isRatConeAtOrigin_iff, isRatConeWithApex_iff, isRatPolyhedron_iff]
  refine exists_congr fun S ↦ exists_congr fun W ↦ ?_
  simp only [sub_zero, hS, hW]

/-- Every rational cone at the origin is a rational polyhedron. -/
lemma IsRatConeAtOrigin.isRatPolyhedron {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : IsRatConeAtOrigin C) : IsRatPolyhedron C :=
  isRatConeAtOrigin_iff_isRatPolyhedron.mp hC

/-- Every rational polyhedron is a rational cone at the origin. -/
lemma IsRatPolyhedron.isRatConeAtOrigin {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : IsRatPolyhedron C) : IsRatConeAtOrigin C :=
  isRatConeAtOrigin_iff_isRatPolyhedron.mpr hC

/-- Every homogeneous rational cone at the origin is a rational cone at the origin. -/
lemma IsHomogRatConeAtOrigin.isRatConeAtOrigin {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : IsHomogRatConeAtOrigin C) : IsRatConeAtOrigin C := by
  classical
  rcases isHomogRatConeAtOrigin_iff.mp hC with ⟨S, W, rfl⟩
  refine isRatConeAtOrigin_iff_isRatPolyhedron.mpr (isRatPolyhedron_iff.mpr
    ⟨S.image (fun a ↦ (a, (0 : ℚ))), W.image (fun a ↦ (a, (0 : ℚ))), ?_⟩)
  ext x
  simp

/-- Every homogeneous rational cone at the origin is a rational polyhedron. -/
lemma IsHomogRatConeAtOrigin.isRatPolyhedron {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : IsHomogRatConeAtOrigin C) : IsRatPolyhedron C :=
  hC.isRatConeAtOrigin.isRatPolyhedron

/-- Every rational cone at the origin is definable in $\langle \mathbb{R}, +, <, 1 \rangle$. -/
lemma IsRatConeAtOrigin.isSmallDefinable {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : IsRatConeAtOrigin C) : IsSmallDefinable C :=
  hC.isRatPolyhedron.isSmallDefinable

/-- Every homogeneous rational cone at the origin is definable in
$\langle \mathbb{R}, +, <, 1 \rangle$. -/
lemma IsHomogRatConeAtOrigin.isSmallDefinable {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : IsHomogRatConeAtOrigin C) : IsSmallDefinable C :=
  hC.isRatConeAtOrigin.isSmallDefinable

/-- The whole space $\mathbb{R}^n$ is a homogeneous rational cone at the origin. -/
@[simp]
lemma IsHomogRatConeAtOrigin.univ {n : ℕ} :
    IsHomogRatConeAtOrigin (Set.univ : Set (Fin n → ℝ)) :=
  ⟨∅, ∅, by simp⟩

/-- The empty set $\emptyset \subseteq \mathbb{R}^n$ is a homogeneous rational cone at the
origin. -/
@[simp]
lemma IsHomogRatConeAtOrigin.empty {n : ℕ} :
    IsHomogRatConeAtOrigin (∅ : Set (Fin n → ℝ)) :=
  ⟨{0}, ∅, by ext x; simp⟩

/-- The empty set $\emptyset \subseteq \mathbb{R}^n$ is a rational cone at the origin
(`\label{de:cone}`, remark). -/
@[simp]
lemma IsRatConeAtOrigin.empty {n : ℕ} :
    IsRatConeAtOrigin (∅ : Set (Fin n → ℝ)) :=
  IsHomogRatConeAtOrigin.empty.isRatConeAtOrigin

/-- The singleton $\{0\} \subseteq \mathbb{R}^n$ is a homogeneous rational cone at the origin. -/
lemma IsHomogRatConeAtOrigin.singleton_origin {n : ℕ} :
    IsHomogRatConeAtOrigin ({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) := by
  classical
  let W : Finset (Fin n → ℚ) :=
    Finset.univ.image (fun i : Fin n ↦ Pi.single i (1 : ℚ)) ∪
      Finset.univ.image (fun i : Fin n ↦ Pi.single i (-1 : ℚ))
  refine ⟨∅, W, ?_⟩
  ext x
  simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter, Finset.notMem_empty,
    IsEmpty.forall_iff, implies_true, true_and, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, mem_ratWeakHalfSpace_iff, Rat.cast_zero, W]
  constructor
  · rintro rfl a (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> simp
  · intro h
    ext i
    have hle : x i ≤ 0 := by
      have h1 := h (Pi.single i 1) (Or.inl ⟨i, rfl⟩)
      simpa using h1
    have hge : 0 ≤ x i := by
      have h2 := h (Pi.single i (-1)) (Or.inr ⟨i, rfl⟩)
      simp only [evalRatLinear_single, Rat.cast_neg, Rat.cast_one, neg_mul, one_mul] at h2
      linarith
    exact le_antisymm hle hge

/-- For every $\xi \in \mathbb{R}^n$, the singleton $\{\xi\}$ is a rational cone with apex $\xi$. -/
lemma IsRatConeWithApex.singleton_self {n : ℕ} (ξ : Fin n → ℝ) :
    IsRatConeWithApex ξ ({ξ} : Set (Fin n → ℝ)) := by
  rw [isRatConeWithApex_iff_exists_isRatPolyhedron]
  refine ⟨{(0 : Fin n → ℝ)}, IsHomogRatConeAtOrigin.singleton_origin.isRatPolyhedron, ?_⟩
  ext x
  simp [sub_eq_zero]

/-- The singleton $\{0\} \subseteq \mathbb{R}^n$ is a rational cone at the origin
(`\label{de:cone}`, remark). -/
lemma IsRatConeWithApex.singleton_origin {n : ℕ} :
    IsRatConeAtOrigin ({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) :=
  IsHomogRatConeAtOrigin.singleton_origin.isRatConeAtOrigin

/-- Finite intersection of two homogeneous rational cones at the origin. -/
lemma IsHomogRatConeAtOrigin.inter {n : ℕ} {C₁ C₂ : Set (Fin n → ℝ)}
    (h₁ : IsHomogRatConeAtOrigin C₁) (h₂ : IsHomogRatConeAtOrigin C₂) :
    IsHomogRatConeAtOrigin (C₁ ∩ C₂) := by
  classical
  rcases isHomogRatConeAtOrigin_iff.mp h₁ with ⟨S₁, W₁, rfl⟩
  rcases isHomogRatConeAtOrigin_iff.mp h₂ with ⟨S₂, W₂, rfl⟩
  refine ⟨S₁ ∪ S₂, W₁ ∪ W₂, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union]
  aesop

/-- Every homogeneous rational cone at the origin is invariant under positive scalar
multiplication: for $\alpha > 0$, $\alpha x \in C \iff x \in C$. -/
theorem IsHomogRatConeAtOrigin.smul_mem_iff {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : IsHomogRatConeAtOrigin C) {α : ℝ} (hα : 0 < α) (x : Fin n → ℝ) :
    α • x ∈ C ↔ x ∈ C := by
  rcases isHomogRatConeAtOrigin_iff.mp hC with ⟨S, W, rfl⟩
  have hlt : ∀ a : Fin n → ℚ, evalRatLinear a (α • x) < 0 ↔ evalRatLinear a x < 0 := fun a ↦ by
    rw [evalRatLinear_smul_right]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hα h⟩
  have hle : ∀ a : Fin n → ℚ, evalRatLinear a (α • x) ≤ 0 ↔ evalRatLinear a x ≤ 0 := fun a ↦ by
    rw [evalRatLinear_smul_right]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonpos_of_nonneg_of_nonpos (le_of_lt hα) h⟩
  simp only [Set.mem_inter_iff, Set.mem_iInter, mem_ratStrictHalfSpace_iff,
    mem_ratWeakHalfSpace_iff, Rat.cast_zero, hlt, hle]

/-- Every homogeneous rational cone at the origin is convex in $\mathbb{R}^n$. -/
theorem IsHomogRatConeAtOrigin.convex {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : IsHomogRatConeAtOrigin C) : Convex ℝ C := by
  rcases isHomogRatConeAtOrigin_iff.mp hC with ⟨S, W, rfl⟩
  rintro x hx y hy u v hu hv huv
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hv1 : v = 1 := by linarith
    subst hv1
    simpa using hy
  · rcases hx with ⟨hxS, hxW⟩
    rcases hy with ⟨hyS, hyW⟩
    refine ⟨Set.mem_iInter₂.mpr fun a ha ↦ ?_, Set.mem_iInter₂.mpr fun a ha ↦ ?_⟩
    · have hxa : evalRatLinear a x < 0 := by simpa using Set.mem_iInter₂.mp hxS a ha
      have hya : evalRatLinear a y < 0 := by simpa using Set.mem_iInter₂.mp hyS a ha
      simp only [mem_ratStrictHalfSpace_iff, Rat.cast_zero, evalRatLinear_add_right,
        evalRatLinear_smul_right]
      nlinarith
    · have hxa : evalRatLinear a x ≤ 0 := by simpa using Set.mem_iInter₂.mp hxW a ha
      have hya : evalRatLinear a y ≤ 0 := by simpa using Set.mem_iInter₂.mp hyW a ha
      simp only [mem_ratWeakHalfSpace_iff, Rat.cast_zero, evalRatLinear_add_right,
        evalRatLinear_smul_right]
      nlinarith

/-! ### Section 4.1.2: Local Neighborhoods (`IsOriginConeUnion`) and Proposition 4.3 -/

/-- A subset $U \subseteq \mathbb{R}^n$ is a finite union of homogeneous rational cones at the
origin (`\label{de:local-neighborhoods}`). -/
def IsOriginConeUnion {n : ℕ} (U : Set (Fin n → ℝ)) : Prop :=
  ∃ (k : ℕ) (C : Fin k → Set (Fin n → ℝ)),
    (∀ i, IsHomogRatConeAtOrigin (C i)) ∧ U = ⋃ i, C i

lemma isOriginConeUnion_def {n : ℕ} (U : Set (Fin n → ℝ)) :
    IsOriginConeUnion U ↔
      ∃ (k : ℕ) (C : Fin k → Set (Fin n → ℝ)),
        (∀ i, IsHomogRatConeAtOrigin (C i)) ∧ U = ⋃ i, C i := by rfl

@[grind =]
lemma isOriginConeUnion_iff {n : ℕ} {U : Set (Fin n → ℝ)} :
    IsOriginConeUnion U ↔
      ∃ (k : ℕ) (C : Fin k → Set (Fin n → ℝ)),
        (∀ i, IsHomogRatConeAtOrigin (C i)) ∧ U = ⋃ i, C i := by rfl

/-- Every homogeneous rational cone at the origin is an `IsOriginConeUnion`. -/
lemma IsHomogRatConeAtOrigin.isOriginConeUnion {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : IsHomogRatConeAtOrigin C) : IsOriginConeUnion C :=
  ⟨1, fun _ ↦ C, fun _ ↦ hC, by ext x; simp⟩

@[simp]
lemma isOriginConeUnion_empty {n : ℕ} : IsOriginConeUnion (∅ : Set (Fin n → ℝ)) :=
  ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp⟩

@[simp]
lemma isOriginConeUnion_univ {n : ℕ} : IsOriginConeUnion (Set.univ : Set (Fin n → ℝ)) :=
  IsHomogRatConeAtOrigin.univ.isOriginConeUnion

/-- Every `IsOriginConeUnion` is a finite union of rational polyhedra. -/
lemma IsOriginConeUnion.isFiniteUnionRatPolyhedra {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOriginConeUnion U) : IsFiniteUnionRatPolyhedra U := by
  rcases isOriginConeUnion_iff.mp hU with ⟨k, C, hC, rfl⟩
  exact isFiniteUnionRatPolyhedra_iff.mpr ⟨k, C, fun i ↦ (hC i).isRatPolyhedron, rfl⟩

/-- Every `IsOriginConeUnion` is definable in $\langle \mathbb{R}, +, <, 1 \rangle$. -/
theorem IsOriginConeUnion.isSmallDefinable {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOriginConeUnion U) : IsSmallDefinable U :=
  hU.isFiniteUnionRatPolyhedra.isSmallDefinable

/-- Every `IsOriginConeUnion` is invariant under positive scalar multiplication: for $\alpha > 0$,
$\alpha x \in U \iff x \in U$. -/
theorem IsOriginConeUnion.smul_mem_iff {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOriginConeUnion U) {α : ℝ} (hα : 0 < α) (x : Fin n → ℝ) :
    α • x ∈ U ↔ x ∈ U := by
  rcases isOriginConeUnion_iff.mp hU with ⟨k, C, hC, rfl⟩
  simp only [Set.mem_iUnion]
  exact exists_congr fun i ↦ (hC i).smul_mem_iff hα x

/-- For a positive-scaling-invariant set $U$ (`IsOriginConeUnion U`), a vector $v$ belongs to
$\mathrm{Str}_U(0)$ if and only if $U$ is globally translation-invariant along $v$. -/
theorem IsOriginConeUnion.mem_strataSubspace_zero_iff {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOriginConeUnion U) {v : Fin n → ℝ} :
    v ∈ strataSubspace U 0 ↔ ∀ y : Fin n → ℝ, ∀ α : ℝ, y + α • v ∈ U ↔ y ∈ U := by
  rw [mem_strataSubspace_iff, isStratumAt_iff]
  constructor
  · rintro ⟨r, hr, hsat⟩ y α
    have hball := ball_inter_lineHull_subset_iff.mp hsat
    let M : ℝ := max ‖y‖ ‖y + α • v‖ + 1
    have hM : 0 < M := by positivity
    let γ : ℝ := r / (2 * M)
    have hγ : 0 < γ := div_pos hr (by positivity)
    have hy_lt : ‖γ • y‖ < r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
      have h1 : ‖y‖ < M := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
      calc
        r / (2 * M) * ‖y‖ < r / (2 * M) * M := mul_lt_mul_of_pos_left h1 hγ
        _ = r / 2 := by field_simp [ne_of_gt hM]
        _ < r := half_lt_self hr
    have hyα_lt : ‖γ • y + (γ * α) • v‖ < r := by
      have heq : γ • y + (γ * α) • v = γ • (y + α • v) := by
        rw [smul_add, mul_smul]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
      have h1 : ‖y + α • v‖ < M := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
      calc
        r / (2 * M) * ‖y + α • v‖ < r / (2 * M) * M := mul_lt_mul_of_pos_left h1 hγ
        _ = r / 2 := by field_simp [ne_of_gt hM]
        _ < r := half_lt_self hr
    have hlocal := hball (γ • y) (by simpa [Metric.mem_ball, dist_zero_right] using hy_lt)
      (γ * α) (by simpa [Metric.mem_ball, dist_zero_right] using hyα_lt)
    have heq : γ • y + (γ * α) • v = γ • (y + α • v) := by rw [smul_add, mul_smul]
    rw [heq, hU.smul_mem_iff hγ y, hU.smul_mem_iff hγ (y + α • v)] at hlocal
    exact hlocal.symm
  · intro hglob
    refine ⟨1, zero_lt_one, ball_inter_lineHull_subset_iff.mpr fun y _ α _ ↦ ?_⟩
    exact (hglob y α).symm

/-- If $X \subseteq \mathbb{R}^n$ coincides near $x$ with $U \subseteq \mathbb{R}^n$ near $0$, then
$\mathrm{Str}_X(x) = \mathrm{Str}_U(0)$. -/
theorem strataSubspace_eq_strataSubspace_zero_of_local_eq {n : ℕ}
    {X U : Set (Fin n → ℝ)} {x : Fin n → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hloc : ∀ t : Fin n → ℝ, ‖t‖ < r₀ → (x + t ∈ X ↔ t ∈ U)) :
    strataSubspace X x = strataSubspace U 0 := by
  ext v
  simp only [mem_strataSubspace_iff, isStratumAt_iff]
  constructor
  · rintro ⟨r₁, hr₁, hsat⟩
    have hball := ball_inter_lineHull_subset_iff.mp hsat
    refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ball_inter_lineHull_subset_iff.mpr fun y hy α hyα ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hy hyα
    have hy0 : ‖y‖ < r₀ := lt_of_lt_of_le hy (min_le_left _ _)
    have hy1 : x + y ∈ Metric.ball x r₁ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact lt_of_lt_of_le hy (min_le_right _ _)
    have hyα0 : ‖y + α • v‖ < r₀ := lt_of_lt_of_le hyα (min_le_left _ _)
    have hyα1 : (x + y) + α • v ∈ Metric.ball x r₁ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have heq : x + y + α • v - x = y + α • v := by abel
      rw [heq]
      exact lt_of_lt_of_le hyα (min_le_right _ _)
    have hstep := hball (x + y) hy1 α hyα1
    have hadd : x + y + α • v = x + (y + α • v) := by abel
    rw [hadd, hloc y hy0, hloc (y + α • v) hyα0] at hstep
    exact hstep
  · rintro ⟨r₁, hr₁, hsat⟩
    have hball := ball_inter_lineHull_subset_iff.mp hsat
    refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ball_inter_lineHull_subset_iff.mpr fun y hy α hyα ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy hyα
    have hy0 : ‖y - x‖ < r₀ := lt_of_lt_of_le hy (min_le_left _ _)
    have hy1 : y - x ∈ Metric.ball 0 r₁ := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le hy (min_le_right _ _)
    have hyα0 : ‖(y - x) + α • v‖ < r₀ := by
      have heq : y - x + α • v = y + α • v - x := by abel
      rw [heq]
      exact lt_of_lt_of_le hyα (min_le_left _ _)
    have hyα1 : (y - x) + α • v ∈ Metric.ball 0 r₁ := by
      rw [Metric.mem_ball, dist_zero_right]
      have heq : y - x + α • v = y + α • v - x := by abel
      rw [heq]
      exact lt_of_lt_of_le hyα (min_le_right _ _)
    have hstep := hball (y - x) hy1 α hyα1
    have hx1 : x + (y - x) = y := by abel
    have hx2 : x + ((y - x) + α • v) = y + α • v := by abel
    rw [← hloc (y - x) hy0, ← hloc ((y - x) + α • v) hyα0, hx1, hx2] at hstep
    exact hstep

/-- If $X \subseteq \mathbb{R}^n$ coincides near $x$ with $U \subseteq \mathbb{R}^n$ near $0$, then
$x$ is $X$-singular if and only if $0$ is $U$-singular. -/
theorem isSingularPoint_iff_isSingularPoint_zero_of_local_eq {n : ℕ}
    {X U : Set (Fin n → ℝ)} {x : Fin n → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hloc : ∀ t : Fin n → ℝ, ‖t‖ < r₀ → (x + t ∈ X ↔ t ∈ U)) :
    IsSingularPoint X x ↔ IsSingularPoint U 0 := by
  rw [isSingularPoint_iff, isSingularPoint_iff,
    strataSubspace_eq_strataSubspace_zero_of_local_eq hr₀ hloc]

private lemma abs_evalRatLinear_le {n : ℕ} (a : Fin n → ℚ) (t : Fin n → ℝ) :
    |evalRatLinear a t| ≤ (∑ i, |(a i : ℝ)|) * ‖t‖ := by
  rw [evalRatLinear_def, Finset.sum_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs (t i) ▸ norm_le_pi_norm t i) (abs_nonneg _)

private lemma exists_radius_preserving_off_hyperplanes {n : ℕ}
    (H : Finset ((Fin n → ℚ) × ℚ)) (ξ : Fin n → ℝ) :
    ∃ s > 0, ∀ p ∈ H, evalRatLinear p.1 ξ ≠ (p.2 : ℝ) →
      ∀ t : Fin n → ℝ, ‖t‖ < s →
        (evalRatLinear p.1 (ξ + t) < (p.2 : ℝ) ↔ evalRatLinear p.1 ξ < (p.2 : ℝ)) ∧
        (evalRatLinear p.1 (ξ + t) ≤ (p.2 : ℝ) ↔ evalRatLinear p.1 ξ ≤ (p.2 : ℝ)) := by
  classical
  induction H using Finset.induction with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | insert p₀ H _ ih =>
    rcases ih with ⟨s₁, hs₁, h₁⟩
    by_cases heq : evalRatLinear p₀.1 ξ = (p₀.2 : ℝ)
    · refine ⟨s₁, hs₁, fun p hp hpne t ht ↦ ?_⟩
      rcases Finset.mem_insert.mp hp with hp_eq | hpH
      · rw [hp_eq] at hpne; exact (hpne heq).elim
      · exact h₁ p hpH hpne t ht
    · let δ : ℝ := |evalRatLinear p₀.1 ξ - (p₀.2 : ℝ)|
      have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr heq)
      let L : ℝ := (∑ i, |(p₀.1 i : ℝ)|) + 1
      have hL : 0 < L :=
        add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one
      let s₀ : ℝ := δ / L
      have hs₀ : 0 < s₀ := div_pos hδ hL
      refine ⟨min s₀ s₁, lt_min hs₀ hs₁, fun p hp hpne t ht ↦ ?_⟩
      rcases Finset.mem_insert.mp hp with hp_eq | hpH
      · rw [hp_eq]
        have hts₀ : ‖t‖ < s₀ := lt_of_lt_of_le ht (min_le_left _ _)
        have habs : |evalRatLinear p₀.1 t| < δ := by
          calc
            |evalRatLinear p₀.1 t| ≤ (∑ i, |(p₀.1 i : ℝ)|) * ‖t‖ :=
              abs_evalRatLinear_le p₀.1 t
            _ ≤ L * ‖t‖ :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg t)
            _ < L * s₀ := mul_lt_mul_of_pos_left hts₀ hL
            _ = δ := mul_div_cancel₀ δ (ne_of_gt hL)
        rw [abs_lt] at habs
        rw [evalRatLinear_add_right]
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · have hδ_eq : δ = (p₀.2 : ℝ) - evalRatLinear p₀.1 ξ := by
            dsimp only [δ]; rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
          exact ⟨⟨fun _ ↦ hlt, fun _ ↦ by linarith⟩,
            ⟨fun _ ↦ le_of_lt hlt, fun _ ↦ by linarith⟩⟩
        · have hδ_eq : δ = evalRatLinear p₀.1 ξ - (p₀.2 : ℝ) := by
            dsimp only [δ]; rw [abs_of_pos (sub_pos.mpr hgt)]
          exact ⟨⟨fun h ↦ by linarith, fun h ↦ (not_lt_of_gt hgt h).elim⟩,
            ⟨fun h ↦ by linarith, fun h ↦ (not_le_of_gt hgt h).elim⟩⟩
      · exact h₁ p hpH hpne t (lt_of_lt_of_le ht (min_le_right _ _))

/-- Proposition 4.3 (`\label{pr:neighborhood-1}`): for every
$\langle \mathbb{R}, +, <, 1 \rangle$-definable relation $X \subseteq \mathbb{R}^n$, there exists a
finite family $\Theta$ of finite unions of homogeneous rational cones at the origin such that every
point $\xi \in \mathbb{R}^n$ has a radius $s > 0$ on which $X$ around $\xi$ coincides with some
$\Theta_j$ around $0$. -/
theorem IsSmallDefinable.exists_finite_localNeighborhoods {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsSmallDefinable X) :
    ∃ (m : ℕ) (Θ : Fin m → Set (Fin n → ℝ)),
      (∀ j, IsOriginConeUnion (Θ j)) ∧
      ∀ ξ : Fin n → ℝ, ∃ j : Fin m, ∃ s > 0,
        ∀ t : Fin n → ℝ, ‖t‖ < s → (t ∈ Θ j ↔ ξ + t ∈ X) := by
  classical
  rcases isFiniteUnionRatPolyhedra_iff.mp
    (isSmallDefinable_iff_isFiniteUnionRatPolyhedra.mp hX) with ⟨k, P, hP, rfl⟩
  choose S W hP_eq using fun i ↦ isRatPolyhedron_iff.mp (hP i)
  let H : Finset ((Fin n → ℚ) × ℚ) := Finset.univ.biUnion fun i ↦ S i ∪ W i
  let memH_S : ∀ {i : Fin k} {p : (Fin n → ℚ) × ℚ}, p ∈ S i → p ∈ H := fun {i p} hp ↦
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_left _ hp⟩
  let memH_W : ∀ {i : Fin k} {p : (Fin n → ℚ) × ℚ}, p ∈ W i → p ∈ H := fun {i p} hp ↦
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_right _ hp⟩
  let coneOfSign (σ : ↥H → Fin 3) (i : Fin k) : Set (Fin n → ℝ) :=
    if (∀ q : ↥H, q.1 ∈ S i → σ q ≠ 2) ∧ (∀ q : ↥H, q.1 ∈ W i → σ q ≠ 2) then
      (⋂ a ∈ (H.attach.filter (fun q ↦ q.1 ∈ S i ∧ σ q = 1)).image (fun q ↦ q.1.1),
        ratStrictHalfSpace a 0) ∩
      (⋂ a ∈ (H.attach.filter (fun q ↦ q.1 ∈ W i ∧ σ q = 1)).image (fun q ↦ q.1.1),
        ratWeakHalfSpace a 0)
    else ∅
  have hcone_homog : ∀ (σ : ↥H → Fin 3) (i : Fin k),
      IsHomogRatConeAtOrigin (coneOfSign σ i) := by
    intro σ i
    dsimp only [coneOfSign]
    split_ifs
    · exact ⟨_, _, rfl⟩
    · exact IsHomogRatConeAtOrigin.empty
  let e := Fintype.equivFin (↥H → Fin 3)
  refine ⟨Fintype.card (↥H → Fin 3), fun j ↦ ⋃ i : Fin k, coneOfSign (e.symm j) i,
    fun j ↦ ⟨k, fun i ↦ coneOfSign (e.symm j) i, fun i ↦ hcone_homog (e.symm j) i, rfl⟩,
    fun ξ ↦ ?_⟩
  let σξ : ↥H → Fin 3 := fun q ↦
    if evalRatLinear q.1.1 ξ < (q.1.2 : ℝ) then 0
    else if evalRatLinear q.1.1 ξ = (q.1.2 : ℝ) then 1
    else 2
  rcases exists_radius_preserving_off_hyperplanes H ξ with ⟨s, hs, hpres⟩
  refine ⟨e σξ, s, hs, fun t ht ↦ ?_⟩
  dsimp only
  rw [Equiv.symm_apply_apply]
  simp only [Set.mem_iUnion]
  refine exists_congr fun i ↦ ?_
  rw [hP_eq i]
  dsimp only [coneOfSign]
  split_ifs with hok
  · simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_image, Finset.mem_filter,
      Finset.mem_attach, true_and, forall_exists_index, and_imp,
      mem_ratStrictHalfSpace_iff, mem_ratWeakHalfSpace_iff, Rat.cast_zero]
    constructor
    · rintro ⟨hSt, hWt⟩
      refine ⟨fun p hpS ↦ ?_, fun p hpW ↦ ?_⟩
      · let q : ↥H := ⟨p, memH_S hpS⟩
        have hne2 : σξ q ≠ 2 := hok.1 q hpS
        by_cases hlt : evalRatLinear p.1 ξ < (p.2 : ℝ)
        · exact ((hpres p q.2 (ne_of_lt hlt) t ht).1).mpr hlt
        · by_cases heq : evalRatLinear p.1 ξ = (p.2 : ℝ)
          · have hσ1 : σξ q = 1 := by simp [σξ, q, heq]
            have ht0 : evalRatLinear p.1 t < 0 := hSt p.1 q hpS hσ1 rfl
            rw [evalRatLinear_add_right, heq]; linarith
          · exfalso; apply hne2; simp [σξ, q, hlt, heq]
      · let q : ↥H := ⟨p, memH_W hpW⟩
        have hne2 : σξ q ≠ 2 := hok.2 q hpW
        by_cases hlt : evalRatLinear p.1 ξ < (p.2 : ℝ)
        · exact ((hpres p q.2 (ne_of_lt hlt) t ht).2).mpr (le_of_lt hlt)
        · by_cases heq : evalRatLinear p.1 ξ = (p.2 : ℝ)
          · have hσ1 : σξ q = 1 := by simp [σξ, q, heq]
            have ht0 : evalRatLinear p.1 t ≤ 0 := hWt p.1 q hpW hσ1 rfl
            rw [evalRatLinear_add_right, heq]; linarith
          · exfalso; apply hne2; simp [σξ, q, hlt, heq]
    · rintro ⟨hSξt, hWξt⟩
      refine ⟨fun a q hqS hσ1 ha ↦ ?_, fun a q hqW hσ1 ha ↦ ?_⟩
      · subst ha
        have heq : evalRatLinear q.1.1 ξ = (q.1.2 : ℝ) := by
          by_contra hne
          by_cases hlt : evalRatLinear q.1.1 ξ < (q.1.2 : ℝ) <;> simp [σξ, hlt, hne] at hσ1
        have h := hSξt q.1 hqS
        rw [evalRatLinear_add_right, heq] at h; linarith
      · subst ha
        have heq : evalRatLinear q.1.1 ξ = (q.1.2 : ℝ) := by
          by_contra hne
          by_cases hlt : evalRatLinear q.1.1 ξ < (q.1.2 : ℝ) <;> simp [σξ, hlt, hne] at hσ1
        have h := hWξt q.1 hqW
        rw [evalRatLinear_add_right, heq] at h; linarith
  · simp only [Set.mem_empty_iff_false, false_iff, Set.mem_inter_iff,
      Set.mem_iInter, mem_ratStrictHalfSpace_iff, mem_ratWeakHalfSpace_iff]
    rintro ⟨hSξt, hWξt⟩
    apply hok
    refine ⟨fun q hqS hσ2 ↦ ?_, fun q hqW hσ2 ↦ ?_⟩
    · have hgt : (q.1.2 : ℝ) < evalRatLinear q.1.1 ξ := by
        by_contra hle
        rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
        · simp [σξ, hlt] at hσ2
        · simp [σξ, heq.symm] at hσ2
      have hlt_ξ := ((hpres q.1 q.2 (ne_of_gt hgt) t ht).1).mp (hSξt q.1 hqS)
      exact not_lt_of_gt hgt hlt_ξ
    · have hgt : (q.1.2 : ℝ) < evalRatLinear q.1.1 ξ := by
        by_contra hle
        rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
        · simp [σξ, hlt] at hσ2
        · simp [σξ, heq.symm] at hσ2
      have hle_ξ := ((hpres q.1 q.2 (ne_of_gt hgt) t ht).2).mp (hWξt q.1 hqW)
      exact not_le_of_gt hgt hle_ξ

/-! ### Section 4.1.3: Corollary 4.4 — Finiteness of $\sim_X$-Classes, Strata, and Class Cones -/

/-- Corollary 4.4(1) (`\label{cor:finite-tilda-Ss}`): for every
$\langle \mathbb{R}, +, <, 1 \rangle$-definable relation $X \subseteq \mathbb{R}^n$, the collection
of $\sim_X$-equivalence classes `{E | IsNeighborhoodClass X E}` is finite. -/
theorem IsSmallDefinable.finite_neighborhoodClasses {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsSmallDefinable X) :
    {E : Set (Fin n → ℝ) | IsNeighborhoodClass X E}.Finite := by
  classical
  rcases hX.exists_finite_localNeighborhoods with ⟨m, Θ, _, hloc⟩
  choose idx s hs hidx using hloc
  let classOfIdx (j : Fin m) : Set (Fin n → ℝ) :=
    if h : ∃ x : Fin n → ℝ, idx x = j then neighborhoodClass X (Classical.choose h) else ∅
  refine (Set.finite_range classOfIdx).subset fun E hE ↦ ?_
  rcases isNeighborhoodClass_iff.mp hE with ⟨x, rfl⟩
  refine ⟨idx x, ?_⟩
  have hex : ∃ y : Fin n → ℝ, idx y = idx x := ⟨x, rfl⟩
  simp only [classOfIdx, hex, ↓reduceDIte, neighborhoodClass_eq_iff]
  let y := Classical.choose hex
  have hy : idx y = idx x := Classical.choose_spec hex
  refine sameNeighborhood_iff.mpr ⟨min (s y) (s x), lt_min (hs y) (hs x), fun t ht ↦ ?_⟩
  have h1 := (hidx y t (lt_of_lt_of_le ht (min_le_left _ _))).symm
  have h2 := hidx x t (lt_of_lt_of_le ht (min_le_right _ _))
  rw [hy] at h1
  exact h1.trans h2

/-- Corollary 4.4(2) (`\label{cor:finite-tilda-Ss}`): for every
$\langle \mathbb{R}, +, <, 1 \rangle$-definable relation $X \subseteq \mathbb{R}^n$, the collection
of distinct subspaces $\mathrm{Str}_X(x)$ as $x$ ranges over $\mathbb{R}^n$ is finite. -/
theorem IsSmallDefinable.finite_range_strataSubspace {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsSmallDefinable X) :
    (Set.range (strataSubspace X)).Finite := by
  refine (hX.finite_neighborhoodClasses.image (classStrataSubspace X)).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨neighborhoodClass X x, isNeighborhoodClass_neighborhoodClass X x,
    classStrataSubspace_neighborhoodClass X x⟩

/-- Corollary 4.4(3) (`\label{cor:finite-tilda-Ss}`): for every
$\langle \mathbb{R}, +, <, 1 \rangle$-definable relation $X \subseteq \mathbb{R}^n$, there exists a
finite collection $\mathcal{C}$ of homogeneous rational cones at the origin such that each
$\sim_X$-equivalence class $E$ is locally described around every $x \in E$ by the union of a fixed
subcollection $\mathcal{C}' \subseteq \mathcal{C}$. -/
theorem IsSmallDefinable.exists_finite_cones_for_classes {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsSmallDefinable X) :
    ∃ 𝒞 : Finset (Set (Fin n → ℝ)),
      (∀ C ∈ 𝒞, IsRatConeAtOrigin C ∧ IsHomogRatConeAtOrigin C) ∧
      ∀ E : Set (Fin n → ℝ), IsNeighborhoodClass X E →
        ∃ 𝒞' ⊆ 𝒞, ∀ x ∈ E, ∃ r > 0,
          ∀ t : Fin n → ℝ, ‖t‖ < r → (x + t ∈ X ↔ t ∈ ⋃ C ∈ 𝒞', C) := by
  classical
  rcases hX.exists_finite_localNeighborhoods with ⟨m, Θ, hΘ, hloc⟩
  choose k C hC_homog hΘ_eq using fun j ↦ isOriginConeUnion_iff.mp (hΘ j)
  let conesOf : Fin m → Finset (Set (Fin n → ℝ)) := fun j ↦ Finset.univ.image (C j)
  let 𝒞 : Finset (Set (Fin n → ℝ)) := Finset.univ.biUnion conesOf
  refine ⟨𝒞, fun C₀ hC₀ ↦ ?_, fun E hE ↦ ?_⟩
  · rcases Finset.mem_biUnion.mp hC₀ with ⟨j, _, hj⟩
    rcases Finset.mem_image.mp hj with ⟨l, _, rfl⟩
    exact ⟨(hC_homog j l).isRatConeAtOrigin, hC_homog j l⟩
  · rcases isNeighborhoodClass_iff.mp hE with ⟨x₀, rfl⟩
    rcases hloc x₀ with ⟨j₀, s₀, hs₀, hj₀⟩
    have hsub : conesOf j₀ ⊆ 𝒞 :=
      Finset.subset_biUnion_of_mem conesOf (Finset.mem_univ j₀)
    have hunion : (⋃ C₀ ∈ conesOf j₀, C₀) = Θ j₀ := by
      rw [hΘ_eq j₀]
      ext t
      simp [conesOf]
    refine ⟨conesOf j₀, hsub, fun x hx ↦ ?_⟩
    rcases sameNeighborhood_iff.mp (mem_neighborhoodClass_iff.mp hx) with ⟨r₁, hr₁, hx₀x⟩
    refine ⟨min r₁ s₀, lt_min hr₁ hs₀, fun t ht ↦ ?_⟩
    rw [hunion]
    have h1 := (hx₀x t (lt_of_lt_of_le ht (min_le_left _ _))).symm
    have h2 := (hj₀ t (lt_of_lt_of_le ht (min_le_right _ _))).symm
    exact h1.trans h2

/-! ### Section 4.1.4: Proposition 4.6 (First Half) — Finiteness & Rationality of Singular Points -/

private lemma mem_strataSubspace_of_ortho_active_hyperplanes {n k : ℕ}
    {S W : Fin k → Finset ((Fin n → ℚ) × ℚ)} {x v : Fin n → ℝ}
    (hv : ∀ p ∈ (Finset.univ.biUnion fun i ↦ S i ∪ W i).filter
      (fun p ↦ evalRatLinear p.1 x = (p.2 : ℝ)), evalRatLinear p.1 v = 0) :
    v ∈ strataSubspace
      (⋃ i : Fin k, (⋂ p ∈ S i, ratStrictHalfSpace p.1 p.2) ∩
        (⋂ p ∈ W i, ratWeakHalfSpace p.1 p.2)) x := by
  classical
  let H : Finset ((Fin n → ℚ) × ℚ) := Finset.univ.biUnion fun i ↦ S i ∪ W i
  rcases exists_radius_preserving_off_hyperplanes H x with ⟨s, hs, hpres⟩
  rw [mem_strataSubspace_iff, isStratumAt_iff]
  refine ⟨s, hs, ball_inter_lineHull_subset_iff.mpr fun y hy α hyα ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy hyα
  have hy_eq : x + (y - x) = y := by abel
  have hyα_eq : x + (y + α • v - x) = y + α • v := by abel
  simp only [Set.mem_iUnion]
  refine exists_congr fun i ↦ ?_
  simp only [Set.mem_inter_iff, Set.mem_iInter, mem_ratStrictHalfSpace_iff,
    mem_ratWeakHalfSpace_iff]
  refine and_congr (forall_congr' fun p ↦ forall_congr' fun hpS ↦ ?_)
    (forall_congr' fun p ↦ forall_congr' fun hpW ↦ ?_)
  · have hpH : p ∈ H :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_left _ hpS⟩
    by_cases heq : evalRatLinear p.1 x = (p.2 : ℝ)
    · have hv0 : evalRatLinear p.1 v = 0 := hv p (Finset.mem_filter.mpr ⟨hpH, heq⟩)
      rw [evalRatLinear_add_right, evalRatLinear_smul_right, hv0, mul_zero, add_zero]
    · have h1 := (hpres p hpH heq (y - x) hy).1
      have h2 := (hpres p hpH heq (y + α • v - x) hyα).1
      rw [hy_eq] at h1
      rw [hyα_eq] at h2
      exact h1.trans h2.symm
  · have hpH : p ∈ H :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_right _ hpW⟩
    by_cases heq : evalRatLinear p.1 x = (p.2 : ℝ)
    · have hv0 : evalRatLinear p.1 v = 0 := hv p (Finset.mem_filter.mpr ⟨hpH, heq⟩)
      rw [evalRatLinear_add_right, evalRatLinear_smul_right, hv0, mul_zero, add_zero]
    · have h1 := (hpres p hpH heq (y - x) hy).2
      have h2 := (hpres p hpH heq (y + α • v - x) hyα).2
      rw [hy_eq] at h1
      rw [hyα_eq] at h2
      exact h1.trans h2.symm

private lemma active_hyperplane_inter_eq_singleton_of_isSingularPoint {n k : ℕ}
    {S W : Fin k → Finset ((Fin n → ℚ) × ℚ)} {x : Fin n → ℝ}
    (hx : IsSingularPoint
      (⋃ i : Fin k, (⋂ p ∈ S i, ratStrictHalfSpace p.1 p.2) ∩
        (⋂ p ∈ W i, ratWeakHalfSpace p.1 p.2)) x) :
    {w : Fin n → ℝ | ∀ p ∈ (Finset.univ.biUnion fun i ↦ S i ∪ W i).filter
      (fun p ↦ evalRatLinear p.1 x = (p.2 : ℝ)), evalRatLinear p.1 w = (p.2 : ℝ)} = {x} := by
  classical
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hw
    have hmem := mem_strataSubspace_of_ortho_active_hyperplanes (S := S) (W := W) (x := x)
      (v := w - x) fun p hp ↦ by
        rw [evalRatLinear_sub_right, hw p hp, (Finset.mem_filter.mp hp).2, sub_self]
    rw [isSingularPoint_iff.mp hx, Submodule.mem_bot, sub_eq_zero] at hmem
    exact hmem
  · rintro rfl p hp
    exact (Finset.mem_filter.mp hp).2

/-- Proposition 4.6 (`\label{pr:finitely-many-singular-points}`, finiteness in
$\langle \mathbb{R}, +, <, 1 \rangle$): every $\langle \mathbb{R}, +, <, 1 \rangle$-definable
relation $X \subseteq \mathbb{R}^n$ has finitely many singular points. -/
theorem IsSmallDefinable.finite_singularPoints {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsSmallDefinable X) :
    (singularPoints X).Finite := by
  classical
  rcases isFiniteUnionRatPolyhedra_iff.mp
    (isSmallDefinable_iff_isFiniteUnionRatPolyhedra.mp hX) with ⟨k, P, hP, rfl⟩
  choose S W hP_eq using fun i ↦ isRatPolyhedron_iff.mp (hP i)
  have hX_eq : (⋃ i : Fin k, P i) =
      ⋃ i : Fin k, (⋂ p ∈ S i, ratStrictHalfSpace p.1 p.2) ∩
        (⋂ p ∈ W i, ratWeakHalfSpace p.1 p.2) := by
    ext x; simp [hP_eq]
  rw [hX_eq]
  let H : Finset ((Fin n → ℚ) × ℚ) := Finset.univ.biUnion fun i ↦ S i ∪ W i
  let active (x : Fin n → ℝ) : Finset ((Fin n → ℚ) × ℚ) :=
    H.filter fun p ↦ evalRatLinear p.1 x = (p.2 : ℝ)
  refine Set.Finite.of_finite_image (f := active)
    ((H.powerset.finite_toSet).subset fun A hA ↦ ?_) (fun x₁ hx₁ x₂ hx₂ hact ↦ ?_)
  · rcases hA with ⟨x, _, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ H))
  · have hsing₁ := active_hyperplane_inter_eq_singleton_of_isSingularPoint (S := S) (W := W)
      (mem_singularPoints_iff.mp hx₁)
    have hx₂_mem : x₂ ∈ {w : Fin n → ℝ | ∀ p ∈ active x₁, evalRatLinear p.1 w = (p.2 : ℝ)} := by
      change ∀ p ∈ active x₁, evalRatLinear p.1 x₂ = (p.2 : ℝ)
      rw [hact]
      exact fun p hp ↦ (Finset.mem_filter.mp hp).2
    rw [hsing₁, Set.mem_singleton_iff] at hx₂_mem
    exact hx₂_mem.symm

/-- Proposition 4.6 (`\label{pr:finitely-many-singular-points}`, rationality in
$\langle \mathbb{R}, +, <, 1 \rangle$): every singular point of an
$\langle \mathbb{R}, +, <, 1 \rangle$-definable relation $X \subseteq \mathbb{R}^n$ has rational
coordinates. -/
theorem IsSmallDefinable.rat_of_mem_singularPoints {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsSmallDefinable X) {x : Fin n → ℝ} (hx : x ∈ singularPoints X) :
    ∃ q : Fin n → ℚ, x = fun i ↦ (q i : ℝ) := by
  classical
  rcases isFiniteUnionRatPolyhedra_iff.mp
    (isSmallDefinable_iff_isFiniteUnionRatPolyhedra.mp hX) with ⟨k, P, hP, rfl⟩
  choose S W hP_eq using fun i ↦ isRatPolyhedron_iff.mp (hP i)
  have hX_eq : (⋃ i : Fin k, P i) =
      ⋃ i : Fin k, (⋂ p ∈ S i, ratStrictHalfSpace p.1 p.2) ∩
        (⋂ p ∈ W i, ratWeakHalfSpace p.1 p.2) := by
    ext y; simp [hP_eq]
  rw [hX_eq] at hx
  let Hx : Finset ((Fin n → ℚ) × ℚ) :=
    (Finset.univ.biUnion fun i ↦ S i ∪ W i).filter fun p ↦ evalRatLinear p.1 x = (p.2 : ℝ)
  have hsing := active_hyperplane_inter_eq_singleton_of_isSingularPoint (S := S) (W := W)
    (mem_singularPoints_iff.mp hx)
  have hpoly : IsRatPolyhedron
      {w : Fin n → ℝ | ∀ p ∈ Hx, evalRatLinear p.1 w = (p.2 : ℝ)} := by
    refine isRatPolyhedron_iff.mpr ⟨∅, Hx ∪ Hx.image (fun p ↦ (-p.1, -p.2)), ?_⟩
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.notMem_empty,
      IsEmpty.forall_iff, implies_true, true_and, Finset.mem_union, Finset.mem_image,
      mem_ratWeakHalfSpace_iff]
    constructor
    · intro hw q hq
      rcases hq with hqHx | ⟨p, hpHx, rfl⟩
      · exact le_of_eq (hw q hqHx)
      · simp [evalRatLinear_neg, hw p hpHx]
    · intro hw p hpHx
      have h1 : evalRatLinear p.1 w ≤ (p.2 : ℝ) := hw p (Or.inl hpHx)
      have h2 : evalRatLinear (-p.1) w ≤ ((-p.2 : ℚ) : ℝ) :=
        hw (-p.1, -p.2) (Or.inr ⟨p, hpHx, rfl⟩)
      simp only [evalRatLinear_neg, Rat.cast_neg] at h2
      linarith
  have hdef : IsSmallDefinable ({x} : Set (Fin n → ℝ)) := by
    rw [← hsing]
    exact hpoly.isSmallDefinable
  rcases hdef.exists_rat_mem ⟨x, rfl⟩ with ⟨q, hq⟩
  exact ⟨q, (Set.mem_singleton_iff.mp hq).symm⟩

end Papers.arxiv_2002_04282
