module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soichiro Fujii, "Completeness and
   injectivity", arXiv:2005.05311, https://arxiv.org/abs/2005.05311v1, DOI:
   https://doi.org/10.1016/j.topol.2020.107503. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.AdmissibleHull
public import PaperLib.Topology.MetricSpace.IsbellHull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Hyperconvexity and Metric Injectivity (Aronszajn–Panitchpakdi Theorem)

This module formalizes the classical metric-space benchmark ( and surrounding
definitions and planar examples in Section 1) of Soichiro Fujii, *Completeness and injectivity*
(`arXiv:2005.05311v1`), using the canonical `Metric.IsHyperconvex` carrier from
`PaperLib.Topology.MetricSpace.AdmissibleHull` and the extension lemma
`Metric.IsHyperconvex.exists_lipschitzWith_extend` from
`PaperLib.Topology.MetricSpace.IsbellHull`, under standard Lean axioms:

- Nonexpansive maps (`IsMetricNonexpansive`), isometric embeddings (`IsMetricIsometricEmbedding`),
  bridge characterizations linking `Metric.IsHyperconvex` to Fujii's indexed-family formulation and
  closed-ball disjointness (`closedBall_inter_eq_empty_of_lt_dist`), and injective metric spaces
  (`IsMetricInjective`).
- The Aronszajn–Panitchpakdi theorem (`thm_AP`), proved forward via
  `Metric.IsHyperconvex.exists_lipschitzWith_extend` and backward via the Katětov one-point metric
  extension.
- Concrete planar benchmarks contrasting `ℝ²` under the maximum metric (`PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)`
  and `Fin 2 → ℝ`, hyperconvex and injective) with `ℝ²` under the Euclidean metric
  (`EuclideanSpace ℝ (Fin 2)`, neither hyperconvex nor injective, witnessed by three
  pairwise-intersecting closed disks with empty common intersection).

## Main declarations

- `IsMetricNonexpansive`, `IsMetricIsometricEmbedding`, `IsMetricInjective`.
- `closedBall_inter_eq_empty_of_lt_dist`, `isHyperconvex_exists_of_family`,
  `isHyperconvex_iff_forall_dist_le`, `isHyperconvex_iff_inter_closedBall_nonempty`.
- `isHyperconvex_exists_extension`, `thm_AP`, `IsMetricInjective.exists_extension`.
- `isHyperconvex_real`, `isMetricInjective_real`, `isHyperconvex_pi`, `isHyperconvex_pi_fin_real`,
  `maxPlane_dist_eq_max`, `isHyperconvex_maxPlane`, `isMetricInjective_maxPlane`.
- `euclideanPlane_dist_eq`, `exists_three_closedBalls_euclideanPlane`,
  `not_isHyperconvex_euclideanPlane`, `not_isMetricInjective_euclideanPlane`.

## Source correspondence

- : `thm_AP`, `isHyperconvex_exists_extension`,
  `IsMetricInjective.exists_extension`.
- Hyperconvexity and closed-ball intersection (`ms.tex:219-221`): `Metric.IsHyperconvex`,
  `closedBall_inter_eq_empty_of_lt_dist`, `isHyperconvex_exists_of_family`,
  `isHyperconvex_iff_forall_dist_le`, `isHyperconvex_iff_inter_closedBall_nonempty`.
- Nonexpansive maps, isometric embeddings, and metric injectivity (`ms.tex:237`):
  `IsMetricNonexpansive`, `IsMetricIsometricEmbedding`, `IsMetricInjective`.
- Euclidean vs. maximum-metric plane examples and ball diagrams (`ms.tex:222-235`):
  `isHyperconvex_maxPlane`, `isMetricInjective_maxPlane`,
  `exists_three_closedBalls_euclideanPlane`, `not_isHyperconvex_euclideanPlane`,
  `not_isMetricInjective_euclideanPlane`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2005_05311

universe u u₁ u₂ v w

section Definitions

variable {C : Type u₁} {D : Type u₂} {E : Type u} [MetricSpace C] [MetricSpace D] [MetricSpace E]

/-- A map `f : C → E` between metric spaces is nonexpansive if
`dist (f c) (f c') ≤ dist c c'` for all `c, c' : C`. -/
def IsMetricNonexpansive (f : C → E) : Prop := ∀ c c' : C, dist (f c) (f c') ≤ dist c c'

/-- Unapplied unfolding equation for `IsMetricNonexpansive`. -/
theorem isMetricNonexpansive_def :
    IsMetricNonexpansive (C := C) (E := E) = fun f ↦ ∀ c c' : C, dist (f c) (f c') ≤ dist c c' :=
  rfl

/-- Pointwise distance inequality characterizing `IsMetricNonexpansive`. -/
@[simp, grind =] theorem isMetricNonexpansive_iff {f : C → E} :
    IsMetricNonexpansive f ↔ ∀ c c' : C, dist (f c) (f c') ≤ dist c c' := Iff.rfl

/-- A map between metric spaces is nonexpansive if and only if it is `1`-Lipschitz. -/
theorem isMetricNonexpansive_iff_lipschitzWith_one {f : C → E} :
    IsMetricNonexpansive f ↔ LipschitzWith 1 f := by
  simp [lipschitzWith_iff_dist_le_mul, isMetricNonexpansive_iff]

/-- The identity map on any metric space is nonexpansive. -/
theorem IsMetricNonexpansive.id : IsMetricNonexpansive (id : E → E) := fun _ _ ↦ le_rfl

/-- Composition of nonexpansive maps is nonexpansive. -/
theorem IsMetricNonexpansive.comp {g : D → E} {f : C → D}
    (hg : IsMetricNonexpansive g) (hf : IsMetricNonexpansive f) :
    IsMetricNonexpansive (g ∘ f) := fun c c' ↦ (hg (f c) (f c')).trans (hf c c')

/-- A map `i : C → D` between metric spaces is an isometric embedding if
`dist (i c) (i c') = dist c c'` for all `c, c' : C`. -/
def IsMetricIsometricEmbedding (i : C → D) : Prop := ∀ c c' : C, dist (i c) (i c') = dist c c'

/-- Unapplied unfolding equation for `IsMetricIsometricEmbedding`. -/
theorem isMetricIsometricEmbedding_def :
    IsMetricIsometricEmbedding (C := C) (D := D) =
      fun i ↦ ∀ c c' : C, dist (i c) (i c') = dist c c' := rfl

/-- Pointwise distance preservation characterizing `IsMetricIsometricEmbedding`. -/
@[simp, grind =] theorem isMetricIsometricEmbedding_iff {i : C → D} :
    IsMetricIsometricEmbedding i ↔ ∀ c c' : C, dist (i c) (i c') = dist c c' := Iff.rfl

/-- A map between metric spaces is an isometric embedding if and only if it satisfies `Isometry`. -/
theorem isMetricIsometricEmbedding_iff_isometry {i : C → D} :
    IsMetricIsometricEmbedding i ↔ Isometry i := isometry_iff_dist_eq.symm

/-- Every isometric embedding is nonexpansive. -/
theorem IsMetricIsometricEmbedding.isMetricNonexpansive {i : C → D}
    (hi : IsMetricIsometricEmbedding i) : IsMetricNonexpansive i := fun c c' ↦ (hi c c').le

/-- Every isometric embedding between metric spaces is injective. -/
theorem IsMetricIsometricEmbedding.injective {i : C → D} (hi : IsMetricIsometricEmbedding i) :
    Function.Injective i := fun c c' h ↦ eq_of_dist_eq_zero (by rw [← hi c c', h, dist_self])

/-- By the triangle inequality, two closed balls `closedBall x r` and `closedBall y s` are
disjoint whenever `r + s < dist x y`. -/
theorem closedBall_inter_eq_empty_of_lt_dist {x y : E} {r s : ℝ} (h : r + s < dist x y) :
    Metric.closedBall x r ∩ Metric.closedBall y s = ∅ := by
  ext z
  simp only [Set.mem_inter_iff, Metric.mem_closedBall, Set.mem_empty_iff_false, iff_false, not_and]
  intro hxz hyz; linarith [dist_triangle x z y, dist_comm x z]

/-- Universe-polymorphic elimination for `Metric.IsHyperconvex`: any family `(e, r)` indexed in
`Type w` with `0 ≤ r i` and `dist (e i) (e j) ≤ r i + r j` admits a point `x : E` satisfying
`dist (e i) x ≤ r i` for all `i`. -/
theorem isHyperconvex_exists_of_family (hE : Metric.IsHyperconvex E) {I : Type w} (e : I → E)
    (r : I → ℝ) (hr : ∀ i, 0 ≤ r i) (hd : ∀ i j, dist (e i) (e j) ≤ r i + r j) :
    ∃ x : E, ∀ i, dist (e i) x ≤ r i := by
  obtain ⟨x, hx⟩ := Metric.IsHyperconvex.nonempty_iInter_closedBall hE e r hr hd
  exact ⟨x, fun i ↦ by
    have hxi := Set.mem_iInter.mp hx i
    rwa [Metric.mem_closedBall, dist_comm] at hxi⟩

/-- Fujii's indexed-family characterization of `Metric.IsHyperconvex E`: every family `(e i, r i)`
with `0 ≤ r i` and `dist (e i) (e j) ≤ r i + r j` admits `x : E` with `dist (e i) x ≤ r i`. -/
theorem isHyperconvex_iff_forall_dist_le :
    Metric.IsHyperconvex E ↔ ∀ {I : Type u} (e : I → E) (r : I → ℝ),
      (∀ i, 0 ≤ r i) → (∀ i j, dist (e i) (e j) ≤ r i + r j) →
      ∃ x : E, ∀ i, dist (e i) x ≤ r i := by
  refine ⟨fun hE _ e r hr hd ↦ isHyperconvex_exists_of_family hE e r hr hd, fun h ↦ ?_⟩
  rw [Metric.isHyperconvex_iff_forall_type]
  intro ι c r hr hd
  obtain ⟨x, hx⟩ := h c r hr hd
  exact ⟨x, Set.mem_iInter.mpr fun i ↦ by rw [Metric.mem_closedBall, dist_comm]; exact hx i⟩

/-- Hyperconvexity is equivalent to nonemptiness of `⋂ i, closedBall (e i) (r i)` for every
family of potentially intersecting closed balls with nonnegative radii. -/
theorem isHyperconvex_iff_inter_closedBall_nonempty :
    Metric.IsHyperconvex E ↔ ∀ {I : Type u} (e : I → E) (r : I → ℝ),
      (∀ i, 0 ≤ r i) → (∀ i j, dist (e i) (e j) ≤ r i + r j) →
      (⋂ i, Metric.closedBall (e i) (r i)).Nonempty :=
  Metric.isHyperconvex_iff_forall_type

end Definitions

section InjectivityDef

/-- A metric space `E` is injective if every nonexpansive map `f : C → E` extends along every
isometric embedding `i : C → D` to a nonexpansive map `g : D → E` satisfying `g ∘ i = f`. -/
def IsMetricInjective (E : Type u) [MetricSpace E] : Prop :=
  ∀ {C D : Type u} [MetricSpace C] [MetricSpace D] (f : C → E) (i : C → D),
    IsMetricNonexpansive f → IsMetricIsometricEmbedding i →
    ∃ g : D → E, IsMetricNonexpansive g ∧ g ∘ i = f

/-- Unapplied unfolding equation for `IsMetricInjective`. -/
theorem isMetricInjective_def (E : Type u) [MetricSpace E] :
    IsMetricInjective E = ∀ {C D : Type u} [MetricSpace C] [MetricSpace D] (f : C → E) (i : C → D),
      IsMetricNonexpansive f → IsMetricIsometricEmbedding i →
      ∃ g : D → E, IsMetricNonexpansive g ∧ g ∘ i = f := rfl

/-- Quantified extension property characterizing `IsMetricInjective`. -/
@[simp, grind =] theorem isMetricInjective_iff {E : Type u} [MetricSpace E] :
    IsMetricInjective E ↔ ∀ {C D : Type u} [MetricSpace C] [MetricSpace D] (f : C → E) (i : C → D),
      IsMetricNonexpansive f → IsMetricIsometricEmbedding i →
      ∃ g : D → E, IsMetricNonexpansive g ∧ g ∘ i = f := Iff.rfl

end InjectivityDef

section AronszajnPanitchpakdi

/-- Every nonexpansive map into a hyperconvex metric space extends nonexpansively along any
isometric embedding between metric spaces in arbitrary universes, via
`Metric.IsHyperconvex.exists_lipschitzWith_extend`. -/
theorem isHyperconvex_exists_extension {E : Type u} [MetricSpace E] (hE : Metric.IsHyperconvex E)
    {C : Type u₁} {D : Type u₂} [MetricSpace C] [MetricSpace D] (f : C → E) (i : C → D)
    (hf : IsMetricNonexpansive f) (hi : IsMetricIsometricEmbedding i) :
    ∃ g : D → E, IsMetricNonexpansive g ∧ g ∘ i = f := by
  classical
  rcases isEmpty_or_nonempty C with hC | ⟨⟨c₀⟩⟩
  · obtain ⟨e₀⟩ := Metric.IsHyperconvex.nonempty hE
    refine ⟨fun _ ↦ e₀, fun _ _ ↦ by simp, funext fun c ↦ isEmptyElim c⟩
  · have : Nonempty C := ⟨c₀⟩
    have hleft := Function.leftInverse_invFun hi.injective
    let f₀ : D → E := f ∘ Function.invFun i
    have hlip : LipschitzOnWith 1 f₀ (Set.range i) := by
      refine LipschitzOnWith.of_dist_le_mul ?_
      rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩
      simp only [f₀, Function.comp_apply, hleft c₁, hleft c₂, NNReal.coe_one, one_mul, hi c₁ c₂]
      exact hf c₁ c₂
    obtain ⟨g, hg_lip, hg_eq⟩ := Metric.IsHyperconvex.exists_lipschitzWith_extend hE hlip
    refine ⟨g, isMetricNonexpansive_iff_lipschitzWith_one.mpr hg_lip, funext fun c ↦ ?_⟩
    simpa only [f₀, Function.comp_apply, hleft c] using (hg_eq (Set.mem_range_self c)).symm

private inductive EmptyMetricSpace : Type u

private instance EmptyMetricSpace.instMetricSpace : MetricSpace EmptyMetricSpace.{u} where
  dist a := nomatch a
  dist_self a := nomatch a
  dist_comm a := nomatch a
  dist_triangle a := nomatch a
  eq_of_dist_eq_zero {a} := nomatch a

private inductive UnitMetricSpace : Type u
  | star : UnitMetricSpace

private instance UnitMetricSpace.instMetricSpace : MetricSpace UnitMetricSpace.{u} where
  dist _ _ := 0
  dist_self _ := rfl
  dist_comm _ _ := rfl
  dist_triangle _ _ _ := by norm_num
  eq_of_dist_eq_zero {a b} _ := by cases a; cases b; rfl

private structure KatetovExt {E : Type u} (R : E → ℝ) : Type u where val : Option E

private def katetovDist {E : Type u} [MetricSpace E] (R : E → ℝ) : Option E → Option E → ℝ
  | some x, some y => dist x y
  | some x, none => R x
  | none, some y => R y
  | none, none => 0

@[instance_reducible]
private def katetovMetricSpace {E : Type u} [MetricSpace E] (R : E → ℝ)
    (hnonneg : ∀ x, 0 ≤ R x) (hlip : ∀ x y, R x ≤ dist x y + R y)
    (hsum : ∀ x y, dist x y ≤ R x + R y) (hne : ∀ x, R x ≠ 0) : MetricSpace (KatetovExt R) where
  dist a b := katetovDist R a.val b.val
  dist_self := by rintro ⟨_ | x⟩ <;> simp [katetovDist]
  dist_comm := by rintro ⟨_ | x⟩ ⟨_ | y⟩ <;> simp [katetovDist, dist_comm]
  dist_triangle := by
    rintro ⟨_ | x⟩ ⟨_ | y⟩ ⟨_ | z⟩ <;> simp only [katetovDist]
    · linarith
    · linarith
    · linarith [hnonneg y]
    · linarith [hlip z y, dist_comm z y]
    · linarith
    · exact hsum x z
    · exact hlip x y
    · exact dist_triangle x y z
  eq_of_dist_eq_zero {a b} h := by
    rcases a with ⟨_ | x⟩ <;> rcases b with ⟨_ | y⟩ <;> simp only [katetovDist] at h
    · rfl
    · exact (hne y h).elim
    · exact (hne x h).elim
    · exact congrArg (KatetovExt.mk ∘ some) (eq_of_dist_eq_zero h)

/-- The Aronszajn–Panitchpakdi theorem: a metric space is hyperconvex if and only if it is
injective. -/
theorem thm_AP {E : Type u} [MetricSpace E] : Metric.IsHyperconvex E ↔ IsMetricInjective E := by
  refine ⟨fun hE _ _ _ _ f i hf hi ↦ isHyperconvex_exists_extension hE f i hf hi, ?_⟩
  intro hInj
  rw [isHyperconvex_iff_forall_dist_le]
  intro I e r hr hd
  by_cases hI : Nonempty I
  · let R : E → ℝ := fun x ↦ ⨅ i : I, (r i + dist x (e i))
    have hbdd : ∀ x : E, BddBelow (Set.range fun i : I ↦ r i + dist x (e i)) :=
      fun x ↦ ⟨0, by rintro _ ⟨i, rfl⟩; exact add_nonneg (hr i) dist_nonneg⟩
    have hR_nonneg : ∀ x : E, 0 ≤ R x := fun x ↦ le_ciInf fun i ↦ add_nonneg (hr i) dist_nonneg
    have hR_le : ∀ k : I, R (e k) ≤ r k :=
      fun k ↦ (ciInf_le (hbdd (e k)) k).trans_eq (by simp)
    have hR_lip : ∀ x y : E, R x ≤ dist x y + R y := fun x y ↦ by
      suffices R x - dist x y ≤ R y by linarith
      exact le_ciInf fun i ↦ by linarith [ciInf_le (hbdd x) i, dist_triangle x y (e i)]
    have hR_sum : ∀ x y : E, dist x y ≤ R x + R y := fun x y ↦ by
      suffices dist x y - R y ≤ R x by linarith
      refine le_ciInf fun i ↦ ?_
      suffices dist x y - (r i + dist x (e i)) ≤ R y by linarith
      exact le_ciInf fun j ↦ by
        linarith [dist_triangle4 x (e i) (e j) y, hd i j, dist_comm (e j) y]
    have hR_bound : ∀ (k : I) (x₀ : E), dist (e k) x₀ ≤ r k + R x₀ := fun k x₀ ↦ by
      suffices dist (e k) x₀ - r k ≤ R x₀ by linarith
      exact le_ciInf fun i ↦ by linarith [dist_triangle (e k) (e i) x₀, hd k i, dist_comm (e i) x₀]
    by_cases hR0 : ∃ x₀ : E, R x₀ = 0
    · obtain ⟨x₀, hx₀⟩ := hR0
      exact ⟨x₀, fun k ↦ (hR_bound k x₀).trans_eq (by rw [hx₀, add_zero])⟩
    · push Not at hR0
      let _ : MetricSpace (KatetovExt R) := katetovMetricSpace R hR_nonneg hR_lip hR_sum hR0
      obtain ⟨g, hg, hgi⟩ := hInj (C := E) (D := KatetovExt R) id
        (fun x ↦ ⟨some x⟩) IsMetricNonexpansive.id (fun _ _ ↦ rfl)
      exact ⟨g ⟨none⟩, fun k ↦ (congrArg (dist · (g ⟨none⟩)) (congrFun hgi (e k))).symm.le.trans <|
        (hg ⟨some (e k)⟩ ⟨none⟩).trans (hR_le k)⟩
  · obtain ⟨g, _, _⟩ := hInj (C := EmptyMetricSpace.{u}) (D := UnitMetricSpace.{u})
      (fun a ↦ nomatch a) (fun a ↦ nomatch a) (fun a ↦ nomatch a) (fun a ↦ nomatch a)
    exact ⟨g UnitMetricSpace.star, fun i ↦ (hI ⟨i⟩).elim⟩

/-- Universe-polymorphic metric injectivity: every injective metric space `E : Type u` admits
nonexpansive extensions along isometric embeddings between metric spaces in arbitrary universes. -/
theorem IsMetricInjective.exists_extension {E : Type u} [MetricSpace E]
    (hE : IsMetricInjective E) {C : Type u₁} {D : Type u₂} [MetricSpace C] [MetricSpace D]
    (f : C → E) (i : C → D) (hf : IsMetricNonexpansive f) (hi : IsMetricIsometricEmbedding i) :
    ∃ g : D → E, IsMetricNonexpansive g ∧ g ∘ i = f :=
  isHyperconvex_exists_extension (thm_AP.mpr hE) f i hf hi

end AronszajnPanitchpakdi

section PlaneBenchmarks

/-- The real line `ℝ` with its standard metric is hyperconvex (Helly property for closed
intervals), imported directly from `PaperLib.Topology.MetricSpace.AdmissibleHull`. -/
theorem isHyperconvex_real : Metric.IsHyperconvex ℝ := Metric.isHyperconvex_real

/-- The real line `ℝ` is an injective metric space. -/
theorem isMetricInjective_real : IsMetricInjective ℝ := thm_AP.mp isHyperconvex_real

/-- Any finite `ℓ∞` product `∀ k : κ, E k` (equipped with Mathlib's `sup` metric) of hyperconvex
metric spaces is hyperconvex. -/
theorem isHyperconvex_pi {κ : Type v} [Fintype κ] {E : κ → Type u} [∀ k, MetricSpace (E k)]
    (hE : ∀ k, Metric.IsHyperconvex (E k)) : Metric.IsHyperconvex (∀ k, E k) := by
  rw [isHyperconvex_iff_forall_dist_le]
  intro I e r hr hd
  choose x hx using fun k : κ ↦ isHyperconvex_exists_of_family (hE k) (fun i ↦ e i k) r hr
    fun i j ↦ (dist_le_pi_dist (e i) (e j) k).trans (hd i j)
  exact ⟨x, fun i ↦ (dist_pi_le_iff (hr i)).mpr fun k ↦ hx k i⟩

/-- For every `n : ℕ`, `ℝⁿ` (`Fin n → ℝ`) equipped with the maximum metric is hyperconvex, obtained
by transferring `Metric.isHyperconvex_piLp_top` along the canonical isometry with
`PiLp ⊤ (fun _ : Fin n ↦ ℝ)`. -/
theorem isHyperconvex_pi_fin_real (n : ℕ) : Metric.IsHyperconvex (Fin n → ℝ) := by
  let e : PiLp ⊤ (fun _ : Fin n ↦ ℝ) ≃ᵢ (Fin n → ℝ) :=
    { toEquiv := WithLp.equiv ⊤ (Fin n → ℝ)
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [Subsingleton.elim x y]
        · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
          refine le_antisymm ((dist_pi_le_iff dist_nonneg).mpr fun i ↦ ?_) ?_
          · simpa [WithLp.equiv_apply] using PiLp.dist_apply_le x y i
          · rw [PiLp.dist_eq_iSup]
            exact ciSup_le fun i ↦ by
              simpa [WithLp.equiv_apply] using
                dist_le_pi_dist (WithLp.equiv ⊤ _ x) (WithLp.equiv ⊤ _ y) i }
  exact (e.isHyperconvex_iff).mp (Metric.isHyperconvex_piLp_top n)

/-- On `Fin 2 → ℝ`, Mathlib's `Pi` metric coincides with the planar maximum metric
`max |x 0 - y 0| |x 1 - y 1|`. -/
theorem maxPlane_dist_eq_max (x y : Fin 2 → ℝ) :
    dist x y = max |x 0 - y 0| |x 1 - y 1| := by
  refine le_antisymm ((dist_pi_le_iff (le_trans (abs_nonneg _) (le_max_left _ _))).mpr fun k ↦ ?_)
    (max_le (by simpa [Real.dist_eq] using dist_le_pi_dist x y 0)
      (by simpa [Real.dist_eq] using dist_le_pi_dist x y 1))
  fin_cases k <;> simp [Real.dist_eq]

/-- The plane `ℝ²` (`Fin 2 → ℝ`) equipped with the maximum metric is hyperconvex. -/
theorem isHyperconvex_maxPlane : Metric.IsHyperconvex (Fin 2 → ℝ) := isHyperconvex_pi_fin_real 2

/-- The plane `ℝ²` (`Fin 2 → ℝ`) equipped with the maximum metric is injective. -/
theorem isMetricInjective_maxPlane : IsMetricInjective (Fin 2 → ℝ) :=
  thm_AP.mp isHyperconvex_maxPlane

/-- On `EuclideanSpace ℝ (Fin 2)`, the metric is the planar Euclidean distance
`√((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)`. -/
theorem euclideanPlane_dist_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- Three closed Euclidean disks in `EuclideanSpace ℝ (Fin 2)` whose pairwise intersections are
nonempty while their common intersection is empty. -/
theorem exists_three_closedBalls_euclideanPlane :
    ∃ (e : Fin 3 → EuclideanSpace ℝ (Fin 2)) (r : Fin 3 → ℝ),
      (∀ i, 0 ≤ r i) ∧ (∀ i j, dist (e i) (e j) ≤ r i + r j) ∧
      (∀ i j, (Metric.closedBall (e i) (r i) ∩ Metric.closedBall (e j) (r j)).Nonempty) ∧
      (⋂ i, Metric.closedBall (e i) (r i)) = ∅ := by
  let e : Fin 3 → EuclideanSpace ℝ (Fin 2)
    | 0 => WithLp.toLp 2 ![-4, 0]
    | 1 => WithLp.toLp 2 ![4, 0]
    | 2 => WithLp.toLp 2 ![0, 6]
  let r : Fin 3 → ℝ := fun _ ↦ 4
  have hdist_le : ∀ x y : EuclideanSpace ℝ (Fin 2),
      (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≤ 16 → dist x y ≤ 4 := fun x y h ↦ by
    rw [euclideanPlane_dist_eq]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [h]⟩
  have hpair : ∀ i j : Fin 3, dist (e i) (e j) ≤ r i + r j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> rw [euclideanPlane_dist_eq] <;>
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩ <;> norm_num [e, r]
  have hinter : ∀ i j : Fin 3,
      (Metric.closedBall (e i) (r i) ∩ Metric.closedBall (e j) (r j)).Nonempty := fun i j ↦ by
    refine ⟨WithLp.toLp 2 ![(e i 0 + e j 0) / 2, (e i 1 + e j 1) / 2], ?_, ?_⟩ <;>
      rw [Metric.mem_closedBall] <;> apply hdist_le <;>
      fin_cases i <;> fin_cases j <;> norm_num [e]
  have hempty : (⋂ i, Metric.closedBall (e i) (r i)) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Metric.mem_closedBall, Set.mem_empty_iff_false, iff_false]
    intro hx
    have hsq : ∀ i : Fin 3, (x 0 - e i 0) ^ 2 + (x 1 - e i 1) ^ 2 ≤ 16 := fun i ↦ by
      have hi := hx i; rw [euclideanPlane_dist_eq] at hi
      have hnn : 0 ≤ (x 0 - e i 0) ^ 2 + (x 1 - e i 1) ^ 2 := by positivity
      nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg ((x 0 - e i 0) ^ 2 + (x 1 - e i 1) ^ 2)]
    have h0 : (x 0 - -4) ^ 2 + (x 1 - 0) ^ 2 ≤ 16 := by simpa [e] using hsq 0
    have h1 : (x 0 - 4) ^ 2 + (x 1 - 0) ^ 2 ≤ 16 := by simpa [e] using hsq 1
    have h2 : (x 0 - 0) ^ 2 + (x 1 - 6) ^ 2 ≤ 16 := by simpa [e] using hsq 2
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp
      (le_antisymm (by nlinarith [sq_nonneg (x 0)]) (sq_nonneg (x 1)))
    rw [hx1] at h2; nlinarith [sq_nonneg (x 0)]
  exact ⟨e, r, fun _ ↦ by norm_num [r], hpair, hinter, hempty⟩

/-- The plane `ℝ²` (`EuclideanSpace ℝ (Fin 2)`) equipped with the Euclidean metric is not
hyperconvex. -/
theorem not_isHyperconvex_euclideanPlane : ¬ Metric.IsHyperconvex (EuclideanSpace ℝ (Fin 2)) := by
  intro hE
  obtain ⟨e, r, hr, hpair, _, hempty⟩ := exists_three_closedBalls_euclideanPlane
  obtain ⟨x, hx⟩ := Metric.IsHyperconvex.nonempty_iInter_closedBall hE e r hr hpair
  exact Set.notMem_empty x (hempty ▸ hx)

/-- The plane `ℝ²` (`EuclideanSpace ℝ (Fin 2)`) equipped with the Euclidean metric is not
injective. -/
theorem not_isMetricInjective_euclideanPlane : ¬ IsMetricInjective (EuclideanSpace ℝ (Fin 2)) :=
  mt thm_AP.mpr not_isHyperconvex_euclideanPlane

end PlaneBenchmarks

end Papers.arxiv_2005_05311
