module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Edelsbrunner, Georg Osang, "A
   Simple Algorithm for Higher-order Delaunay Mosaics and Alpha Shapes", arXiv:2011.03617,
   https://arxiv.org/abs/2011.03617. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_03617.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rhomboid Tiling Duality and Horizontal Slicing

This module proves **Proposition 1** (`prop:RhomboidTiling`, `main.tex:379-387`), the face-count
formula (`main.tex:373-374, 1072-1074`), and the hyperplane-arrangement projection identity
(`main.tex:604-608`) from `arXiv:2011.03617`.

## Main results

* `isRealizedBySphere_iff_arrOpenCell_nonempty`, `Rhomboid.isFace_iff_arrCell_subset`,
  `Rhomboid.finrank_geom_add_finrank_arrCell`, `Rhomboid.card_faces_eq_three_pow`:
  bijection, order-reversing face duality, dimension duality ($\dim \rho + \dim \rho^* = d + 1$),
  and $3^{\dim \rho}$ face enumeration between $\mathrm{Rho}(A)$ and $\mathrm{Arr}(A)$
  (Proposition 1, Part 1).
* `Rhomboid.geom_inter_depthHyperplane_eq`, `Rhomboid.card_sliceVertices`,
  `Rhomboid.mem_sliceVertices_iff_mem_orderVoronoiDomain`,
  `fst_image_arrCell_chamber_eq_orderVoronoiDomain`:
  hypersimplex depth-$k$ slicing scaled by $k$, slice vertex count $\binom{\dim \rho}{g}$, and
  exact duality with $\mathrm{Vor}_k(A)$ (Proposition 1, Part 2).
-/

open scoped RealInnerProductSpace

public section

namespace Papers.arxiv_2011_03617

/-! ### 1. Sphere–Arrangement Correspondence and Perturbation Lemmas -/

section Duality

variable {d : ℕ}

/-- A sphere strictly realizing `(aIn, aOn)` lifts to a strict point of `arrOpenCell A aIn aOn`. -/
theorem arrOpenCell_of_isRealizingSphere {A : Set (EuclideanSpace ℝ (Fin d))}
    {aIn aOn : Finset (EuclideanSpace ℝ (Fin d))}
    {S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d))}
    (haIn : (aIn : Set _) ⊆ A) (haOn : (aOn : Set _) ⊆ A)
    (hS : IsRealizingSphere A aIn aOn S) :
    (S.center, ‖S.center‖ ^ 2 - S.radius ^ 2) ∈ arrOpenCell A aIn aOn := by
  have hS' := isRealizingSphere_iff.mp hS
  rw [mem_arrOpenCell_iff]
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_, fun a ha haIn' haOn' ↦ ?_⟩
  · rw [tangentAffine_eq_norm_sq_sub_dist_sq]
    have hlt : dist a S.center < S.radius := (hS'.2 a (haIn ha)).1.mpr ha
    have hsq : dist S.center a ^ 2 < S.radius ^ 2 := by
      rw [dist_comm]
      exact sq_lt_sq' (by linarith [dist_nonneg (x := a) (y := S.center), hS'.1]) hlt
    linarith
  · rw [tangentAffine_eq_norm_sq_sub_dist_sq]
    have heq : dist a S.center = S.radius := (hS'.2 a (haOn ha)).2.mpr ha
    rw [dist_comm, heq]
  · rw [tangentAffine_eq_norm_sq_sub_dist_sq]
    have hgt : S.radius < dist a S.center := hS.dist_gt_of_not_mem ha haIn' haOn'
    have hsq : S.radius ^ 2 < dist S.center a ^ 2 := by
      rw [dist_comm]
      exact sq_lt_sq' (by linarith [dist_nonneg (x := a) (y := S.center), hS'.1]) hgt
    linarith

/-- Any strict arrangement point `(x, z) ∈ arrOpenCell A aIn aOn` lying on or below the
paraboloid (`z ≤ ‖x‖²`) projects to a strictly realizing sphere `⟨x, √(‖x‖² - z)⟩`. -/
theorem isRealizingSphere_of_arrOpenCell {A : Set (EuclideanSpace ℝ (Fin d))}
    {aIn aOn : Finset (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} {z : ℝ}
    (hp : (x, z) ∈ arrOpenCell A aIn aOn) (hbelow : z ≤ ‖x‖ ^ 2) :
    IsRealizingSphere A aIn aOn ⟨x, Real.sqrt (‖x‖ ^ 2 - z)⟩ := by
  rw [mem_arrOpenCell_iff] at hp
  rw [isRealizingSphere_iff]
  have hnonneg : 0 ≤ ‖x‖ ^ 2 - z := sub_nonneg.mpr hbelow
  have hsq : Real.sqrt (‖x‖ ^ 2 - z) ^ 2 = ‖x‖ ^ 2 - z := Real.sq_sqrt hnonneg
  refine ⟨Real.sqrt_nonneg _, fun a haA ↦ ?_⟩
  have hlt_iff : dist a x < Real.sqrt (‖x‖ ^ 2 - z) ↔ z < tangentAffine a x := by
    rw [tangentAffine_eq_norm_sq_sub_dist_sq, dist_comm a x]
    constructor
    · intro h
      have h1 : dist x a ^ 2 < Real.sqrt (‖x‖ ^ 2 - z) ^ 2 :=
        sq_lt_sq' (by linarith [dist_nonneg (x := x) (y := a), Real.sqrt_nonneg (‖x‖ ^ 2 - z)]) h
      linarith
    · intro h
      have h1 : dist x a ^ 2 < Real.sqrt (‖x‖ ^ 2 - z) ^ 2 := by linarith
      nlinarith [dist_nonneg (x := x) (y := a), Real.sqrt_nonneg (‖x‖ ^ 2 - z)]
  have heq_iff : dist a x = Real.sqrt (‖x‖ ^ 2 - z) ↔ z = tangentAffine a x := by
    rw [tangentAffine_eq_norm_sq_sub_dist_sq, dist_comm a x]
    constructor
    · intro h
      have h1 : dist x a ^ 2 = Real.sqrt (‖x‖ ^ 2 - z) ^ 2 := by rw [h]
      linarith
    · intro h
      have h1 : dist x a ^ 2 = Real.sqrt (‖x‖ ^ 2 - z) ^ 2 := by linarith
      nlinarith [dist_nonneg (x := x) (y := a), Real.sqrt_nonneg (‖x‖ ^ 2 - z)]
  refine ⟨⟨fun h ↦ ?_, fun ha ↦ hlt_iff.mpr (hp.1 a ha)⟩,
          ⟨fun h ↦ ?_, fun ha ↦ heq_iff.mpr (hp.2.1 a ha)⟩⟩
  · by_contra haIn
    by_cases haOn : a ∈ aOn
    · linarith [hlt_iff.mp h, hp.2.1 a haOn]
    · linarith [hlt_iff.mp h, hp.2.2 a haA haIn haOn]
  · by_contra haOn
    by_cases haIn : a ∈ aIn
    · linarith [heq_iff.mp h, hp.1 a haIn]
    · linarith [heq_iff.mp h, hp.2.2 a haA haIn haOn]

/-- Any point of `arrCell A aIn aOn` lies on or below the paraboloid `z = ‖x‖²` whenever
`aIn` or `aOn` is nonempty. -/
theorem snd_le_norm_sq_of_mem_arrCell {A : Set (EuclideanSpace ℝ (Fin d))}
    {aIn aOn : Finset (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) × ℝ}
    (hp : p ∈ arrCell A aIn aOn) (hne : aIn.Nonempty ∨ aOn.Nonempty) :
    p.2 ≤ ‖p.1‖ ^ 2 := by
  rw [mem_arrCell_iff] at hp
  rcases hne with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact le_trans (hp.1 a ha) (tangentAffine_le_norm_sq a p.1)
  · exact le_trans (le_of_eq (hp.2.1 a ha)) (tangentAffine_le_norm_sq a p.1)

/-- In dimension `d ≥ 1`, any locally finite set `A ⊆ ℝ^d` misses some point of `ℝ^d`, so the
empty partition `(∅, ∅, A)` is strictly realized by a radius-`0` sphere. -/
theorem isRealizedBySphere_empty_empty {A : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 1 ≤ d) (hA : IsLocallyFinite A) :
    IsRealizedBySphere A ∅ ∅ := by
  have hfin : (A ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).Finite :=
    hA.finite_of_subset_closedBall 0 1
  have hinf : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).Infinite := by
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have he0 : ‖e0‖ = 1 := by simp [e0]
    let f : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ t • e0
    have hfinj : Function.Injective f := by
      intro s t hst
      have hsub : (s - t) • e0 = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact hst
      rcases smul_eq_zero.mp hsub with h | h
      · linarith
      · exfalso
        have : ‖e0‖ = 0 := by rw [h, norm_zero]
        linarith
    have hsub : f '' Set.Icc (0 : ℝ) 1 ⊆ Metric.closedBall 0 1 := by
      rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht0, he0, mul_one]
      exact ht1
    exact ((Set.Icc_infinite (show (0 : ℝ) < 1 by norm_num)).image hfinj.injOn).mono hsub
  have hdiff : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 \
      (A ∩ Metric.closedBall 0 1)).Nonempty :=
    (hinf.sdiff hfin).nonempty
  obtain ⟨c, hcB, hcnot⟩ := hdiff
  have hcA : c ∉ A := fun hcA ↦ hcnot ⟨hcA, hcB⟩
  rw [isRealizedBySphere_iff]
  refine ⟨⟨c, 0⟩, isRealizingSphere_iff.mpr ⟨le_refl 0, fun a haA ↦ ?_⟩⟩
  have hne : a ≠ c := fun h ↦ hcA (h ▸ haA)
  have hpos : 0 < dist a c := dist_pos.mpr hne
  exact ⟨⟨fun h ↦ absurd h (not_lt_of_ge dist_nonneg), fun h ↦ absurd h (Finset.notMem_empty _)⟩,
    ⟨fun h ↦ absurd h hpos.ne', fun h ↦ absurd h (Finset.notMem_empty _)⟩⟩

/-- **Proposition 1 (Part 1a, `prop:RhomboidTiling`)**: Bijection between sphere-realizable
partitions `(aIn, aOn)` (i.e. rhomboids in `Rho(A)`) and strictly realized cells of `Arr(A)`. -/
theorem isRealizedBySphere_iff_arrOpenCell_nonempty {A : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 1 ≤ d) (hA : IsLocallyFinite A)
    {aIn aOn : Finset (EuclideanSpace ℝ (Fin d))}
    (haIn : (aIn : Set _) ⊆ A) (haOn : (aOn : Set _) ⊆ A) :
    IsRealizedBySphere A aIn aOn ↔ (arrOpenCell A aIn aOn).Nonempty := by
  constructor
  · intro hreal
    obtain ⟨S, hS⟩ := isRealizedBySphere_iff.mp hreal
    exact ⟨(S.center, ‖S.center‖ ^ 2 - S.radius ^ 2),
      arrOpenCell_of_isRealizingSphere haIn haOn hS⟩
  · rintro ⟨⟨x, z⟩, hp⟩
    by_cases hne : aIn.Nonempty ∨ aOn.Nonempty
    · have hbelow : z ≤ ‖x‖ ^ 2 :=
        snd_le_norm_sq_of_mem_arrCell (arrOpenCell_subset_arrCell A aIn aOn hp) hne
      exact isRealizedBySphere_iff.mpr
        ⟨⟨x, Real.sqrt (‖x‖ ^ 2 - z)⟩, isRealizingSphere_of_arrOpenCell hp hbelow⟩
    · push Not at hne
      rw [hne.1, hne.2]
      exact isRealizedBySphere_empty_empty hd hA

/-- Version of `isRealizedBySphere_iff_arrOpenCell_nonempty` requiring no `1 ≤ d` when
`aIn` or `aOn` is nonempty. -/
theorem isRealizedBySphere_iff_arrOpenCell_nonempty_of_nonempty
    {A : Set (EuclideanSpace ℝ (Fin d))} {aIn aOn : Finset (EuclideanSpace ℝ (Fin d))}
    (haIn : (aIn : Set _) ⊆ A) (haOn : (aOn : Set _) ⊆ A)
    (hne : aIn.Nonempty ∨ aOn.Nonempty) :
    IsRealizedBySphere A aIn aOn ↔ (arrOpenCell A aIn aOn).Nonempty := by
  constructor
  · intro hreal
    obtain ⟨S, hS⟩ := isRealizedBySphere_iff.mp hreal
    exact ⟨(S.center, ‖S.center‖ ^ 2 - S.radius ^ 2),
      arrOpenCell_of_isRealizingSphere haIn haOn hS⟩
  · rintro ⟨⟨x, z⟩, hp⟩
    have hbelow : z ≤ ‖x‖ ^ 2 :=
      snd_le_norm_sq_of_mem_arrCell (arrOpenCell_subset_arrCell A aIn aOn hp) hne
    exact isRealizedBySphere_iff.mpr
      ⟨⟨x, Real.sqrt (‖x‖ ^ 2 - z)⟩, isRealizingSphere_of_arrOpenCell hp hbelow⟩

/-- Every rhomboid `ρ ∈ Rho(A)` has a nonempty strict dual cell `arrOpenCell A ρ.aIn ρ.aOn`. -/
theorem Rhomboid.arrOpenCell_nonempty {A : Set (EuclideanSpace ℝ (Fin d))} (ρ : Rhomboid A) :
    (arrOpenCell A ρ.aIn ρ.aOn).Nonempty := by
  obtain ⟨S, hS⟩ := isRealizedBySphere_iff.mp ρ.realized
  exact ⟨(S.center, ‖S.center‖ ^ 2 - S.radius ^ 2),
    arrOpenCell_of_isRealizingSphere ρ.aIn_subset ρ.aOn_subset hS⟩

/-- Every rhomboid `ρ ∈ Rho(A)` has a nonempty closed dual cell `arrCell A ρ.aIn ρ.aOn`. -/
theorem Rhomboid.arrCell_nonempty {A : Set (EuclideanSpace ℝ (Fin d))} (ρ : Rhomboid A) :
    (arrCell A ρ.aIn ρ.aOn).Nonempty :=
  ρ.arrOpenCell_nonempty.mono (arrOpenCell_subset_arrCell A ρ.aIn ρ.aOn)

/-- Under general position, every rhomboid `ρ ∈ Rho(A)` satisfies `#A_on(ρ) ≤ d + 1`
(`main.tex:353`). -/
theorem Rhomboid.dim_le_add_one {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : InGeneralPosition A) (ρ : Rhomboid A) :
    ρ.dim ≤ d + 1 := by
  obtain ⟨S, hS⟩ := isRealizedBySphere_iff.mp ρ.realized
  have hS' := isRealizingSphere_iff.mp hS
  have hcosph : EuclideanGeometry.Cospherical (ρ.aOn : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [EuclideanGeometry.cospherical_def]
    exact ⟨S.center, S.radius, fun a ha ↦ (hS'.2 a (ρ.aOn_subset ha)).2.mpr ha⟩
  rw [Rhomboid.dim_eq]
  exact EuclideanSpace.inSphericalGeneralPosition_iff.mp hA.spherical ρ.aOn ρ.aOn_subset hcosph

/-- **Proposition 1 (Part 1b, `prop:RhomboidTiling`)**: Order-reversing face duality between
`Rho(A)` and `Arr(A)`: `ρ'` is a face of `ρ` iff the dual cell `ρ*` is contained in `(ρ')*`. -/
theorem Rhomboid.isFace_iff_arrCell_subset {A : Set (EuclideanSpace ℝ (Fin d))}
    {ρ' ρ : Rhomboid A} :
    ρ'.IsFace ρ ↔ arrCell A ρ.aIn ρ.aOn ⊆ arrCell A ρ'.aIn ρ'.aOn := by
  constructor
  · intro hface p hp
    rw [Rhomboid.isFace_iff] at hface
    rw [mem_arrCell_iff] at hp ⊢
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_, fun a haA haIn' haOn' ↦ ?_⟩
    · have hmem : a ∈ ρ.aIn ∪ ρ.aOn := hface.2 (Finset.mem_union_left _ ha)
      rcases Finset.mem_union.mp hmem with hIn | hOn
      · exact hp.1 a hIn
      · exact le_of_eq (hp.2.1 a hOn)
    · have hmem : a ∈ ρ.aIn ∪ ρ.aOn := hface.2 (Finset.mem_union_right _ ha)
      rcases Finset.mem_union.mp hmem with hIn | hOn
      · exact absurd (hface.1 hIn) (Finset.disjoint_right.mp ρ'.disjoint_in_on ha)
      · exact hp.2.1 a hOn
    · have haIn : a ∉ ρ.aIn := fun h ↦ haIn' (hface.1 h)
      by_cases haOn : a ∈ ρ.aOn
      · exact le_of_eq (hp.2.1 a haOn).symm
      · exact hp.2.2 a haA haIn haOn
  · intro hsub
    obtain ⟨p, hpOpen⟩ := ρ.arrOpenCell_nonempty
    have hp' : p ∈ arrCell A ρ'.aIn ρ'.aOn :=
      hsub (arrOpenCell_subset_arrCell A ρ.aIn ρ.aOn hpOpen)
    rw [mem_arrOpenCell_iff] at hpOpen
    rw [mem_arrCell_iff] at hp'
    rw [Rhomboid.isFace_iff_aIn_aOut]
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · by_contra haIn'
      by_cases haOn' : a ∈ ρ'.aOn
      · linarith [hpOpen.1 a ha, hp'.2.1 a haOn']
      · linarith [hpOpen.1 a ha, hp'.2.2 a (ρ.aIn_subset ha) haIn' haOn']
    · rw [Rhomboid.mem_aOut_iff] at ha ⊢
      refine ⟨ha.1, fun haIn' ↦ ?_, fun haOn' ↦ ?_⟩
      · linarith [hpOpen.2.2 a ha.1 ha.2.1 ha.2.2, hp'.1 a haIn']
      · linarith [hpOpen.2.2 a ha.1 ha.2.1 ha.2.2, hp'.2.1 a haOn']

/-- Local finiteness perturbation lemma: moving from a strict point `p ∈ arrOpenCell A aIn aOn`
along any direction `v` preserves all strict inequalities on `aIn` and `A \ (aIn ∪ aOn)` for all
sufficiently small `t ∈ (0, ε₀]`. -/
theorem exists_pos_preserve_arrOpenCell_strict {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsLocallyFinite A) {aIn aOn : Finset (EuclideanSpace ℝ (Fin d))}
    {p v : EuclideanSpace ℝ (Fin d) × ℝ} (hp : p ∈ arrOpenCell A aIn aOn) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ t : ℝ, 0 < t → t ≤ ε₀ →
      (∀ a ∈ aIn, (p + t • v).2 < tangentAffine a (p + t • v).1) ∧
      (∀ a ∈ A, a ∉ aIn → a ∉ aOn → tangentAffine a (p + t • v).1 < (p + t • v).2) := by
  classical
  rw [mem_arrOpenCell_iff] at hp
  let M : ℝ := (‖p.1‖ + ‖v.1‖) ^ 2 + |p.2| + |v.2| + 1
  have hM : 0 ≤ M := by positivity
  let R : ℝ := ‖v.1‖ + Real.sqrt M + 1
  have hfin : (A ∩ Metric.closedBall p.1 R).Finite := hA.finite_of_subset_closedBall p.1 R
  let near : Finset (EuclideanSpace ℝ (Fin d)) :=
    aIn ∪ (hfin.toFinset.filter fun a ↦ a ∉ aIn ∧ a ∉ aOn)
  let gap : EuclideanSpace ℝ (Fin d) → ℝ := fun a ↦
    |tangentAffine a p.1 - p.2| / (2 * (|2 * ⟪v.1, a⟫ - v.2| + 1))
  have hgap_pos : ∀ a ∈ near, 0 < gap a := by
    intro a ha
    have hne : tangentAffine a p.1 - p.2 ≠ 0 := by
      rcases Finset.mem_union.mp ha with haIn | haOut
      · linarith [hp.1 a haIn]
      · have hf := Finset.mem_filter.mp haOut
        have haA : a ∈ A := ((hfin.mem_toFinset).mp hf.1).1
        linarith [hp.2.2 a haA hf.2.1 hf.2.2]
    have hnum : 0 < |tangentAffine a p.1 - p.2| := abs_pos.mpr hne
    have hden : 0 < 2 * (|2 * ⟪v.1, a⟫ - v.2| + 1) := by positivity
    exact div_pos hnum hden
  let ε₀ : ℝ := if h : near.Nonempty then min 1 (near.inf' h gap) else 1
  have hε₀_pos : 0 < ε₀ := by
    dsimp only [ε₀]
    split_ifs with h
    · exact lt_min one_pos ((Finset.lt_inf'_iff h).mpr hgap_pos)
    · exact one_pos
  have hε₀_le_one : ε₀ ≤ 1 := by
    dsimp only [ε₀]
    split_ifs with h
    · exact min_le_left _ _
    · exact le_refl 1
  have hε₀_le_gap : ∀ a ∈ near, ε₀ ≤ gap a := by
    intro a ha
    dsimp only [ε₀]
    rw [dite_eq_left ⟨a, ha⟩]
    exact le_trans (min_le_right _ _) (Finset.inf'_le gap ha)
  refine ⟨ε₀, hε₀_pos, fun t ht0 htε ↦ ?_⟩
  have ht1 : t ≤ 1 := le_trans htε hε₀_le_one
  have hshift : ∀ a : EuclideanSpace ℝ (Fin d),
      tangentAffine a (p + t • v).1 - (p + t • v).2 =
        (tangentAffine a p.1 - p.2) + t * (2 * ⟪v.1, a⟫ - v.2) := fun a ↦ by
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
      tangentAffine_add_smul]
    ring
  have hsmall : ∀ a ∈ near, |t * (2 * ⟪v.1, a⟫ - v.2)| < |tangentAffine a p.1 - p.2| := by
    intro a ha
    have hle : t ≤ gap a := le_trans htε (hε₀_le_gap a ha)
    have hden : 0 < |2 * ⟪v.1, a⟫ - v.2| + 1 := by positivity
    have hpos : 0 < |tangentAffine a p.1 - p.2| := by
      have hg := hgap_pos a ha
      dsimp only [gap] at hg
      have hden2 : 0 < 2 * (|2 * ⟪v.1, a⟫ - v.2| + 1) := by positivity
      exact (div_pos_iff_of_pos_right hden2).mp hg
    rw [abs_mul, abs_of_pos ht0]
    have h1 : t * |2 * ⟪v.1, a⟫ - v.2| ≤ gap a * |2 * ⟪v.1, a⟫ - v.2| :=
      mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    have h2 : gap a * |2 * ⟪v.1, a⟫ - v.2| < |tangentAffine a p.1 - p.2| / 2 := by
      dsimp only [gap]
      have hlt : |2 * ⟪v.1, a⟫ - v.2| < |2 * ⟪v.1, a⟫ - v.2| + 1 := lt_add_one _
      have hdiv : |tangentAffine a p.1 - p.2| / (2 * (|2 * ⟪v.1, a⟫ - v.2| + 1)) *
          |2 * ⟪v.1, a⟫ - v.2| <
          |tangentAffine a p.1 - p.2| / (2 * (|2 * ⟪v.1, a⟫ - v.2| + 1)) *
          (|2 * ⟪v.1, a⟫ - v.2| + 1) :=
        mul_lt_mul_of_pos_left hlt (div_pos hpos (by positivity))
      have hcancel : |tangentAffine a p.1 - p.2| / (2 * (|2 * ⟪v.1, a⟫ - v.2| + 1)) *
          (|2 * ⟪v.1, a⟫ - v.2| + 1) = |tangentAffine a p.1 - p.2| / 2 := by
        field_simp [hden.ne']
      linarith
    linarith
  refine ⟨fun a ha ↦ ?_, fun a haA haIn haOn ↦ ?_⟩
  · have hmem : a ∈ near := Finset.mem_union_left _ ha
    have h0 : 0 < tangentAffine a p.1 - p.2 := sub_pos.mpr (hp.1 a ha)
    have hs := hsmall a hmem
    rw [abs_of_pos h0] at hs
    have hab := (abs_lt.mp hs).1
    have heq := hshift a
    linarith
  · by_cases hball : a ∈ Metric.closedBall p.1 R
    · have hmem : a ∈ near :=
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨haA, hball⟩,
          haIn, haOn⟩)
      have h0 : tangentAffine a p.1 - p.2 < 0 := sub_neg.mpr (hp.2.2 a haA haIn haOn)
      have hs := hsmall a hmem
      rw [abs_of_neg h0] at hs
      have hab := (abs_lt.mp hs).2
      have heq := hshift a
      linarith
    · rw [Metric.mem_closedBall, not_le] at hball
      have hdist_tri : dist a p.1 ≤ dist a (p + t • v).1 + dist (p + t • v).1 p.1 :=
        dist_triangle a (p + t • v).1 p.1
      have hstep : dist (p + t • v).1 p.1 ≤ ‖v.1‖ := by
        simp only [Prod.fst_add, Prod.smul_fst, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht0.le]
        exact mul_le_of_le_one_left (norm_nonneg _) ht1
      have hgt_sqrt : Real.sqrt M < dist (p + t • v).1 a := by
        rw [dist_comm]
        dsimp only [R] at hball
        linarith
      have hsq : M < dist (p + t • v).1 a ^ 2 := by
        have h1 : Real.sqrt M ^ 2 < dist (p + t • v).1 a ^ 2 :=
          sq_lt_sq' (by linarith [Real.sqrt_nonneg M, dist_nonneg (x := (p + t • v).1) (y := a)])
            hgt_sqrt
        rwa [Real.sq_sqrt hM] at h1
      have hnorm_le : ‖(p + t • v).1‖ ≤ ‖p.1‖ + ‖v.1‖ := by
        simp only [Prod.fst_add, Prod.smul_fst]
        calc ‖p.1 + t • v.1‖ ≤ ‖p.1‖ + ‖t • v.1‖ := norm_add_le _ _
          _ = ‖p.1‖ + t * ‖v.1‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
          _ ≤ ‖p.1‖ + ‖v.1‖ := by nlinarith [norm_nonneg v.1]
      have hnorm_sq : ‖(p + t • v).1‖ ^ 2 ≤ (‖p.1‖ + ‖v.1‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (p + t • v).1, norm_nonneg p.1, norm_nonneg v.1])
          hnorm_le
      have hz_bound : -(p + t • v).2 ≤ |p.2| + |v.2| := by
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        have h1 : -p.2 ≤ |p.2| := neg_le_abs p.2
        have h2 : -(t * v.2) ≤ |v.2| := by
          have : -(t * v.2) ≤ t * |v.2| := by nlinarith [neg_le_abs v.2]
          nlinarith [abs_nonneg v.2]
        linarith
      rw [tangentAffine_eq_norm_sq_sub_dist_sq]
      dsimp only [M] at hsq
      linarith

/-- For any affinely independent `B : Finset (EuclideanSpace ℝ (Fin d))`, the linear map
`(δx, δz) ↦ (a ↦ 2 ⟨δx, a⟩ - δz)` from `ℝ^d × ℝ` to `B → ℝ` is surjective. -/
theorem exists_perturbation_of_affineIndependent
    {B : Finset (EuclideanSpace ℝ (Fin d))}
    (hBind : AffineIndependent ℝ ((↑) : B → EuclideanSpace ℝ (Fin d)))
    (target : B → ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin d) × ℝ, ∀ a : B, 2 * ⟪v.1, a.1⟫ - v.2 = target a := by
  let L : (EuclideanSpace ℝ (Fin d) × ℝ) →ₗ[ℝ] EuclideanSpace ℝ B :=
    { toFun := fun v ↦ WithLp.toLp 2 fun a : B ↦ 2 * ⟪v.1, a.1⟫ - v.2
      map_add' := fun u w ↦ by
        ext a
        simp only [PiLp.add_apply, Prod.fst_add, Prod.snd_add, inner_add_left]
        ring
      map_smul' := fun r v ↦ by
        ext a
        simp only [PiLp.smul_apply, Prod.smul_fst, Prod.smul_snd,
          real_inner_smul_left, smul_eq_mul, RingHom.id_apply]
        ring }
  have hrange : LinearMap.range L = ⊤ := by
    by_contra hne
    have horth_ne : (LinearMap.range L)ᗮ ≠ ⊥ := by
      intro hbot
      have hsum := Submodule.finrank_add_finrank_orthogonal (LinearMap.range L)
      rw [hbot, finrank_bot, add_zero] at hsum
      have hlt : Module.finrank ℝ (LinearMap.range L) < Module.finrank ℝ (EuclideanSpace ℝ B) :=
        Submodule.finrank_lt hne
      omega
    obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    have hvan : ∀ v : EuclideanSpace ℝ (Fin d) × ℝ,
        ∑ a : B, (2 * ⟪v.1, a.1⟫ - v.2) * c a = 0 := fun v ↦ by
      have h0 : ⟪L v, c⟫ = 0 :=
        (Submodule.mem_orthogonal (LinearMap.range L) c).mp hc_mem _ ⟨v, rfl⟩
      rw [PiLp.inner_apply] at h0
      simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, conj_trivial,
        PiLp.toLp_apply, mul_comm] using h0
    have hsum_c : ∑ a : B, c a = 0 := by
      have h0 := hvan (0, 1)
      simp only [inner_zero_left, mul_zero, zero_sub, neg_mul, one_mul, Finset.sum_neg_distrib,
        neg_eq_zero] at h0
      exact h0
    have hsum_vec : ∑ a : B, c a • a.1 = 0 := by
      have h0 := hvan (∑ a : B, c a • a.1, 0)
      have hinner : ⟪∑ a : B, c a • a.1, ∑ a : B, c a • a.1⟫ = 0 := by
        have h1 : ∑ a : B, (2 * ⟪∑ b : B, c b • b.1, a.1⟫ - 0) * c a =
            2 * ⟪∑ b : B, c b • b.1, ∑ a : B, c a • a.1⟫ := by
          rw [inner_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [real_inner_smul_right]
          ring
        linarith
      exact inner_self_eq_zero.mp hinner
    have hc_zero : ∀ a : B, c a = 0 := by
      have hw : Finset.univ.weightedVSub (fun a : B ↦ a.1) (fun a : B ↦ c a) = 0 := by
        rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hsum_c 0]
        simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero]
        exact hsum_vec
      exact fun a ↦ hBind Finset.univ (fun a : B ↦ c a) hsum_c hw a (Finset.mem_univ a)
    apply hc_ne
    ext a
    exact hc_zero a
  obtain ⟨v, hv⟩ : WithLp.toLp 2 target ∈ LinearMap.range L := by
    rw [hrange]
    exact Submodule.mem_top
  refine ⟨v, fun a ↦ ?_⟩
  have ha := congrArg (fun u : EuclideanSpace ℝ B ↦ u a) hv
  simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply] using ha

/-- Under local finiteness and general position, every 3-partition `aOn = xI ⊔ xO ⊔ xU` of a
rhomboid `ρ` produces a face `ρ' ∈ Rho(A)` (`main.tex:373-374, 1061-1065`). -/
theorem Rhomboid.exists_face_of_partition {A : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 1 ≤ d) (hA : IsLocallyFinite A) (hgp : InGeneralPosition A)
    (ρ : Rhomboid A) {xI xO : Finset (EuclideanSpace ℝ (Fin d))}
    (hxI : xI ⊆ ρ.aOn) (hxO : xO ⊆ ρ.aOn) (hdisjIO : Disjoint xI xO) :
    ∃ ρ' : Rhomboid A, ρ'.aIn = ρ.aIn ∪ xI ∧ ρ'.aOn = xO ∧ ρ'.IsFace ρ := by
  classical
  have hBind : AffineIndependent ℝ ((↑) : ρ.aOn → EuclideanSpace ℝ (Fin d)) :=
    hgp.affineIndependent ρ.aOn_subset (by rw [← Rhomboid.dim_eq]; exact ρ.dim_le_add_one hgp)
  let target : ρ.aOn → ℝ := fun a ↦ if a.1 ∈ xI then 1 else if a.1 ∈ xO then 0 else -1
  obtain ⟨v, hv⟩ := exists_perturbation_of_affineIndependent hBind target
  obtain ⟨p, hp⟩ := ρ.arrOpenCell_nonempty
  obtain ⟨ε₀, hε₀, hpres⟩ := exists_pos_preserve_arrOpenCell_strict hA hp
  have hpOpen := mem_arrOpenCell_iff.mp hp
  have hp' : p + ε₀ • v ∈ arrOpenCell A (ρ.aIn ∪ xI) xO := by
    have hpr := hpres ε₀ hε₀ (le_refl ε₀)
    rw [mem_arrOpenCell_iff]
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_, fun a haA haIn' haOn' ↦ ?_⟩
    · rcases Finset.mem_union.mp ha with haIn | haI
      · exact hpr.1 a haIn
      · have haOn : a ∈ ρ.aOn := hxI haI
        have h0 : p.2 = tangentAffine a p.1 := hpOpen.2.1 a haOn
        have h1 : 2 * ⟪v.1, a⟫ - v.2 = 1 := by
          have := hv ⟨a, haOn⟩
          dsimp only [target] at this
          rw [ite_eq_left haI] at this
          exact this
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.smul_fst,
          tangentAffine_add_smul]
        nlinarith
    · have haOn : a ∈ ρ.aOn := hxO ha
      have haNotI : a ∉ xI := Finset.disjoint_right.mp hdisjIO ha
      have h0 : p.2 = tangentAffine a p.1 := hpOpen.2.1 a haOn
      have h1 : 2 * ⟪v.1, a⟫ - v.2 = 0 := by
        have := hv ⟨a, haOn⟩
        dsimp only [target] at this
        rw [ite_eq_right haNotI, ite_eq_left ha] at this
        exact this
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.smul_fst,
        tangentAffine_add_smul]
      nlinarith
    · by_cases haOn : a ∈ ρ.aOn
      · have haNotI : a ∉ xI := fun h ↦ haIn' (Finset.mem_union_right _ h)
        have h0 : p.2 = tangentAffine a p.1 := hpOpen.2.1 a haOn
        have h1 : 2 * ⟪v.1, a⟫ - v.2 = -1 := by
          have := hv ⟨a, haOn⟩
          dsimp only [target] at this
          rw [ite_eq_right haNotI, ite_eq_right haOn'] at this
          exact this
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.smul_fst,
          tangentAffine_add_smul]
        nlinarith
      · have haNotIn : a ∉ ρ.aIn := fun h ↦ haIn' (Finset.mem_union_left _ h)
        exact hpr.2 a haA haNotIn haOn
  have haInSub : ((ρ.aIn ∪ xI : Finset _) : Set _) ⊆ A := by
    intro a ha
    rw [Finset.mem_coe, Finset.mem_union] at ha
    exact ha.elim (fun h ↦ ρ.aIn_subset h) (fun h ↦ ρ.aOn_subset (hxI h))
  have haOnSub : (xO : Set _) ⊆ A := fun a ha ↦ ρ.aOn_subset (hxO ha)
  have hdisj' : Disjoint (ρ.aIn ∪ xI) xO :=
    Finset.disjoint_union_left.mpr ⟨ρ.disjoint_in_on.mono_right hxO, hdisjIO⟩
  have hreal : IsRealizedBySphere A (ρ.aIn ∪ xI) xO :=
    (isRealizedBySphere_iff_arrOpenCell_nonempty hd hA haInSub haOnSub).mpr
      ⟨p + ε₀ • v, hp'⟩
  refine ⟨⟨ρ.aIn ∪ xI, xO, haInSub, haOnSub, hdisj', hreal⟩, rfl, rfl, ?_⟩
  rw [Rhomboid.isFace_iff]
  exact ⟨Finset.subset_union_left, Finset.union_subset
    (Finset.union_subset Finset.subset_union_left (hxI.trans Finset.subset_union_right))
    (hxO.trans Finset.subset_union_right)⟩

/-- Every rhomboid `ρ ∈ Rho(A)` of a locally finite set in general position (`d ≥ 1`) has
exactly `3 ^ ρ.dim` faces (`main.tex:373-374, 1072-1074`). -/
theorem Rhomboid.card_faces_eq_three_pow {A : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 1 ≤ d) (hA : IsLocallyFinite A) (hgp : InGeneralPosition A) (ρ : Rhomboid A) :
    Nat.card {ρ' : Rhomboid A // ρ'.IsFace ρ} = 3 ^ ρ.dim := by
  classical
  let toCode : {ρ' : Rhomboid A // ρ'.IsFace ρ} → (ρ.aOn → Fin 3) :=
    fun ⟨ρ', _⟩ a ↦ if a.1 ∈ ρ'.aIn then 0 else if a.1 ∈ ρ'.aOn then 1 else 2
  have hbij : Function.Bijective toCode := by
    constructor
    · rintro ⟨ρ₁, h1⟩ ⟨ρ₂, h2⟩ heq
      have h1' := Rhomboid.isFace_iff.mp h1
      have h2' := Rhomboid.isFace_iff.mp h2
      apply Subtype.ext
      apply Rhomboid.ext
      · ext a
        by_cases haIn : a ∈ ρ.aIn
        · exact ⟨fun _ ↦ h2'.1 haIn, fun _ ↦ h1'.1 haIn⟩
        · constructor
          · intro ha1
            have haOn : a ∈ ρ.aOn :=
              (Finset.mem_union.mp (h1'.2 (Finset.mem_union_left _ ha1))).resolve_left haIn
            have hcode := congrFun heq ⟨a, haOn⟩
            dsimp only [toCode] at hcode
            rw [ite_eq_left ha1] at hcode
            by_contra ha2
            rw [ite_eq_right ha2] at hcode
            split_ifs at hcode <;> exact absurd hcode (by decide)
          · intro ha2
            have haOn : a ∈ ρ.aOn :=
              (Finset.mem_union.mp (h2'.2 (Finset.mem_union_left _ ha2))).resolve_left haIn
            have hcode := congrFun heq ⟨a, haOn⟩
            dsimp only [toCode] at hcode
            rw [ite_eq_left ha2] at hcode
            by_contra ha1
            rw [ite_eq_right ha1] at hcode
            split_ifs at hcode <;> exact absurd hcode (by decide)
      · ext a
        constructor
        · intro ha1
          have haNotIn1 : a ∉ ρ₁.aIn := Finset.disjoint_right.mp ρ₁.disjoint_in_on ha1
          have haOn : a ∈ ρ.aOn := by
            rcases Finset.mem_union.mp (h1'.2 (Finset.mem_union_right _ ha1)) with hIn | hOn
            · exact absurd (h1'.1 hIn) haNotIn1
            · exact hOn
          have hcode := congrFun heq ⟨a, haOn⟩
          dsimp only [toCode] at hcode
          rw [ite_eq_right haNotIn1, ite_eq_left ha1] at hcode
          by_contra ha2
          by_cases haIn2 : a ∈ ρ₂.aIn
          · rw [ite_eq_left haIn2] at hcode
            exact absurd hcode (by decide)
          · rw [ite_eq_right haIn2, ite_eq_right ha2] at hcode
            exact absurd hcode (by decide)
        · intro ha2
          have haNotIn2 : a ∉ ρ₂.aIn := Finset.disjoint_right.mp ρ₂.disjoint_in_on ha2
          have haOn : a ∈ ρ.aOn := by
            rcases Finset.mem_union.mp (h2'.2 (Finset.mem_union_right _ ha2)) with hIn | hOn
            · exact absurd (h2'.1 hIn) haNotIn2
            · exact hOn
          have hcode := congrFun heq ⟨a, haOn⟩
          dsimp only [toCode] at hcode
          rw [ite_eq_right haNotIn2, ite_eq_left ha2] at hcode
          by_contra ha1
          by_cases haIn1 : a ∈ ρ₁.aIn
          · rw [ite_eq_left haIn1] at hcode
            exact absurd hcode (by decide)
          · rw [ite_eq_right haIn1, ite_eq_right ha1] at hcode
            exact absurd hcode (by decide)
    · intro f
      let xI := ρ.aOn.filter fun a ↦ ∃ h : a ∈ ρ.aOn, f ⟨a, h⟩ = 0
      let xO := ρ.aOn.filter fun a ↦ ∃ h : a ∈ ρ.aOn, f ⟨a, h⟩ = 1
      have hxI : xI ⊆ ρ.aOn := Finset.filter_subset _ _
      have hxO : xO ⊆ ρ.aOn := Finset.filter_subset _ _
      have hdisj : Disjoint xI xO := by
        rw [Finset.disjoint_left]
        intro a haI haO
        obtain ⟨_, _, h0⟩ := Finset.mem_filter.mp haI
        obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp haO
        rw [h0] at h1
        exact absurd h1 (by decide)
      obtain ⟨ρ', hIn, hOn, hface⟩ := ρ.exists_face_of_partition hd hA hgp hxI hxO hdisj
      refine ⟨⟨ρ', hface⟩, ?_⟩
      ext a
      dsimp only [toCode]
      rw [hIn, hOn]
      have haNotIn : a.1 ∉ ρ.aIn := Finset.disjoint_right.mp ρ.disjoint_in_on a.2
      have hfin3 : f a = 0 ∨ f a = 1 ∨ f a = 2 := by
        have hlt : (f a).val < 3 := (f a).isLt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h01 | h2
        · rcases Nat.lt_succ_iff_lt_or_eq.mp h01 with h0 | h1
          · left; exact Fin.ext (by omega)
          · right; left; exact Fin.ext h1
        · right; right; exact Fin.ext h2
      rcases hfin3 with h0 | h1 | h2
      · have hmem : a.1 ∈ ρ.aIn ∪ xI :=
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨a.2, a.2, h0⟩)
        rw [ite_eq_left hmem, h0]
      · have hnot : a.1 ∉ ρ.aIn ∪ xI := by
          simp only [Finset.mem_union, Finset.mem_filter, xI, not_or]
          refine ⟨haNotIn, fun ⟨_, _, h0⟩ ↦ ?_⟩
          rw [h1] at h0
          exact absurd h0 (by decide)
        have hmem : a.1 ∈ xO := Finset.mem_filter.mpr ⟨a.2, a.2, h1⟩
        rw [ite_eq_right hnot, ite_eq_left hmem, h1]
      · have hnot1 : a.1 ∉ ρ.aIn ∪ xI := by
          simp only [Finset.mem_union, Finset.mem_filter, xI, not_or]
          refine ⟨haNotIn, fun ⟨_, _, h0⟩ ↦ ?_⟩
          rw [h2] at h0
          exact absurd h0 (by decide)
        have hnot2 : a.1 ∉ xO := by
          simp only [Finset.mem_filter, xO]
          intro ⟨_, _, h1⟩
          rw [h2] at h1
          exact absurd h1 (by decide)
        rw [ite_eq_right hnot1, ite_eq_right hnot2, h2]
  rw [Nat.card_congr (Equiv.ofBijective toCode hbij), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Rhomboid.dim_eq]

/-- **Proposition 1 (Part 1c)**: The affine dimension of the geometric rhomboid `ρ.geom` in
`ℝ^d × ℝ` equals `ρ.dim = #A_on(ρ)` under general position. -/
theorem Rhomboid.finrank_vectorSpan_geom {A : Set (EuclideanSpace ℝ (Fin d))}
    (hgp : InGeneralPosition A) (ρ : Rhomboid A) :
    Module.finrank ℝ (vectorSpan ℝ ρ.geom) = ρ.dim := by
  classical
  rw [Rhomboid.geom_eq_convexHull, ← direction_affineSpan, affineSpan_convexHull,
    direction_affineSpan]
  have hBind : AffineIndependent ℝ ((↑) : ρ.aOn → EuclideanSpace ℝ (Fin d)) :=
    hgp.affineIndependent ρ.aOn_subset (by rw [← Rhomboid.dim_eq]; exact ρ.dim_le_add_one hgp)
  have hlin : LinearIndependent ℝ (fun a : ρ.aOn ↦ rhomboidEmbedPt a.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum_c : ∑ a : ρ.aOn, c a = 0 := by
      have h2 := congrArg Prod.snd hc
      simp only [Prod.snd_sum, Prod.smul_snd, rhomboidEmbedPt_snd, smul_eq_mul, mul_neg, mul_one,
        Finset.sum_neg_distrib, Prod.snd_zero, neg_eq_zero] at h2
      exact h2
    have hsum_vec : ∑ a : ρ.aOn, c a • a.1 = 0 := by
      have h1 := congrArg Prod.fst hc
      simp only [Prod.fst_sum, Prod.smul_fst, rhomboidEmbedPt_fst, Prod.fst_zero] at h1
      exact h1
    have hw : Finset.univ.weightedVSub (fun a : ρ.aOn ↦ a.1) c = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hsum_c 0]
      simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero]
      exact hsum_vec
    exact fun a ↦ hBind Finset.univ c hsum_c hw a (Finset.mem_univ a)
  have hspan_eq :
      vectorSpan ℝ (rhomboidEmbedVertex '' (ρ.vertices : Set _)) =
        Submodule.span ℝ (Set.range fun a : ρ.aOn ↦ rhomboidEmbedPt a.1) := by
    apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨Q₁, hQ₁, rfl⟩, _, ⟨Q₂, hQ₂, rfl⟩, rfl⟩
      dsimp only
      rw [vsub_eq_sub]
      have hsub : ∀ Q ∈ ρ.vertices,
          rhomboidEmbedVertex Q - rhomboidEmbedVertex ρ.aIn ∈
            Submodule.span ℝ (Set.range fun a : ρ.aOn ↦ rhomboidEmbedPt a.1) := by
        intro Q hQ
        obtain ⟨hIn, hU⟩ := Rhomboid.mem_vertices_iff.mp hQ
        rw [rhomboidEmbedVertex_sub_of_subset hIn]
        refine Submodule.sum_mem _ fun a ha ↦ Submodule.subset_span ?_
        have haOn : a ∈ ρ.aOn := by
          have ha' := Finset.mem_sdiff.mp ha
          exact (Finset.mem_union.mp (hU ha'.1)).resolve_left ha'.2
        exact ⟨⟨a, haOn⟩, rfl⟩
      have h1 := hsub Q₁ hQ₁
      have h2 := hsub Q₂ hQ₂
      have hdiff : rhomboidEmbedVertex Q₁ - rhomboidEmbedVertex Q₂ =
          (rhomboidEmbedVertex Q₁ - rhomboidEmbedVertex ρ.aIn) -
            (rhomboidEmbedVertex Q₂ - rhomboidEmbedVertex ρ.aIn) := by abel
      rw [hdiff]
      exact Submodule.sub_mem _ h1 h2
    · rw [Submodule.span_le]
      rintro _ ⟨⟨a, haOn⟩, rfl⟩
      dsimp only
      have haNotIn : a ∉ ρ.aIn := Finset.disjoint_right.mp ρ.disjoint_in_on haOn
      have h1 : ρ.aIn ∈ ρ.vertices :=
        Rhomboid.mem_vertices_iff.mpr ⟨Finset.Subset.rfl, Finset.subset_union_left⟩
      have h2 : insert a ρ.aIn ∈ ρ.vertices :=
        Rhomboid.mem_vertices_iff.mpr ⟨Finset.subset_insert a ρ.aIn,
          Finset.insert_subset (Finset.mem_union_right _ haOn) Finset.subset_union_left⟩
      have hdiff : rhomboidEmbedPt a =
          rhomboidEmbedVertex (insert a ρ.aIn) -ᵥ rhomboidEmbedVertex ρ.aIn := by
        rw [vsub_eq_sub, rhomboidEmbedVertex_insert haNotIn, add_sub_cancel_right]
      rw [hdiff]
      exact vsub_mem_vectorSpan ℝ ⟨insert a ρ.aIn, h2, rfl⟩ ⟨ρ.aIn, h1, rfl⟩
  rw [hspan_eq, finrank_span_eq_card hlin, Fintype.card_coe, Rhomboid.dim_eq]

/-- **Proposition 1 (Part 1d)**: The affine dimension of the dual arrangement cell
`arrCell A ρ.aIn ρ.aOn` in `ℝ^d × ℝ` equals `d + 1 - ρ.dim` under local finiteness and general
position. -/
theorem Rhomboid.finrank_vectorSpan_arrCell {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsLocallyFinite A) (hgp : InGeneralPosition A) (ρ : Rhomboid A) :
    Module.finrank ℝ (vectorSpan ℝ (arrCell A ρ.aIn ρ.aOn)) = d + 1 - ρ.dim := by
  let L : (EuclideanSpace ℝ (Fin d) × ℝ) →ₗ[ℝ] (ρ.aOn → ℝ) :=
    { toFun := fun v a ↦ 2 * ⟪v.1, a.1⟫ - v.2
      map_add' := fun u w ↦ by
        ext a
        simp only [Prod.fst_add, Prod.snd_add, inner_add_left, Pi.add_apply]
        ring
      map_smul' := fun r v ↦ by
        ext a
        simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul,
          RingHom.id_apply, Pi.smul_apply]
        ring }
  have hBind : AffineIndependent ℝ ((↑) : ρ.aOn → EuclideanSpace ℝ (Fin d)) :=
    hgp.affineIndependent ρ.aOn_subset (by rw [← Rhomboid.dim_eq]; exact ρ.dim_le_add_one hgp)
  have hLsurj : Function.Surjective L := fun target ↦ by
    obtain ⟨v, hv⟩ := exists_perturbation_of_affineIndependent hBind target
    exact ⟨v, funext hv⟩
  have hker_eq : vectorSpan ℝ (arrCell A ρ.aIn ρ.aOn) = LinearMap.ker L := by
    apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨p₁, hp₁, p₂, hp₂, rfl⟩
      change L (p₁ -ᵥ p₂) = 0
      ext a
      have h1 := (mem_arrCell_iff.mp hp₁).2.1 a.1 a.2
      have h2 := (mem_arrCell_iff.mp hp₂).2.1 a.1 a.2
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, vsub_eq_sub, Prod.fst_sub, Prod.snd_sub,
        inner_sub_left, Pi.zero_apply]
      rw [tangentAffine_apply] at h1 h2
      linarith
    · intro v hv
      obtain ⟨p, hp⟩ := ρ.arrOpenCell_nonempty
      obtain ⟨ε₀, hε₀, hpres⟩ := exists_pos_preserve_arrOpenCell_strict hA hp
      have hpOpen := mem_arrOpenCell_iff.mp hp
      have hp_cell : p ∈ arrCell A ρ.aIn ρ.aOn := arrOpenCell_subset_arrCell A _ _ hp
      have hpv_cell : p + ε₀ • v ∈ arrCell A ρ.aIn ρ.aOn := by
        have hpr := hpres ε₀ hε₀ (le_refl ε₀)
        rw [mem_arrCell_iff]
        refine ⟨fun a ha ↦ le_of_lt (hpr.1 a ha), fun a ha ↦ ?_,
          fun a haA haIn haOn ↦ le_of_lt (hpr.2 a haA haIn haOn)⟩
        have h0 := hpOpen.2.1 a ha
        have hker : 2 * ⟪v.1, a⟫ - v.2 = 0 := congrFun (LinearMap.mem_ker.mp hv) ⟨a, ha⟩
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.smul_fst,
          tangentAffine_add_smul]
        nlinarith
      have hdiff : ε₀ • v ∈ vectorSpan ℝ (arrCell A ρ.aIn ρ.aOn) := by
        have : ε₀ • v = (p + ε₀ • v) -ᵥ p := by simp [vsub_eq_sub]
        rw [this]
        exact vsub_mem_vectorSpan ℝ hpv_cell hp_cell
      have hv_eq : v = ε₀⁻¹ • (ε₀ • v) := by
        rw [smul_smul, inv_mul_cancel₀ hε₀.ne', one_smul]
      rw [hv_eq]
      exact Submodule.smul_mem _ _ hdiff
  rw [hker_eq]
  have hnull := LinearMap.finrank_range_add_finrank_ker L
  have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hLsurj
  rw [hrange, finrank_top, Module.finrank_pi, Module.finrank_prod, finrank_euclideanSpace_fin,
    Module.finrank_self, Fintype.card_coe] at hnull
  rw [Rhomboid.dim_eq]
  omega

/-- **Proposition 1 (Part 1e, `prop:RhomboidTiling`)**: Dimension duality
`dim(ρ) + dim(ρ*) = d + 1` in `ℝ^{d+1}` under local finiteness and general position. -/
theorem Rhomboid.finrank_geom_add_finrank_arrCell {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsLocallyFinite A) (hgp : InGeneralPosition A) (ρ : Rhomboid A) :
    Module.finrank ℝ (vectorSpan ℝ ρ.geom) +
      Module.finrank ℝ (vectorSpan ℝ (arrCell A ρ.aIn ρ.aOn)) = d + 1 := by
  rw [ρ.finrank_vectorSpan_geom hgp, ρ.finrank_vectorSpan_arrCell hA hgp]
  have hle := ρ.dim_le_add_one hgp
  omega

end Duality

/-! ### 2. Horizontal Depth-$k$ Slices and Voronoi Duality (Proposition 1, Part 2) -/

section Slicing

variable {d : ℕ}

/-- Cardinality of the depth-`k` slice vertex set: `#V_k(ρ) = C(#A_on(ρ), g)` (`main.tex:397`). -/
theorem Rhomboid.card_sliceVertices {A : Set (EuclideanSpace ℝ (Fin d))} (ρ : Rhomboid A)
    {k : ℕ} (hk : ρ.HasSlice k) :
    (ρ.sliceVertices k).card = Nat.choose ρ.dim (ρ.generation k) := by
  classical
  have hk' := Rhomboid.hasSlice_iff.mp hk
  have hslice_eq : ρ.sliceVertices k =
      (ρ.aOn.powersetCard (ρ.generation k)).image (ρ.aIn ∪ ·) := by
    ext Q
    simp only [Rhomboid.mem_sliceVertices_iff, Finset.mem_image, Finset.mem_powersetCard,
      Rhomboid.generation_eq]
    constructor
    · rintro ⟨hIn, hU, hcard⟩
      refine ⟨Q \ ρ.aIn, ⟨?_, ?_⟩, Finset.union_sdiff_of_subset hIn⟩
      · intro a ha
        have ha' := Finset.mem_sdiff.mp ha
        exact (Finset.mem_union.mp (hU ha'.1)).resolve_left ha'.2
      · rw [Finset.card_sdiff_of_subset hIn, hcard]
    · rintro ⟨R, ⟨hRsub, hRcard⟩, rfl⟩
      have hdisj : Disjoint ρ.aIn R := ρ.disjoint_in_on.mono_right hRsub
      refine ⟨Finset.subset_union_left, Finset.union_subset_union_right hRsub, ?_⟩
      rw [Finset.card_union_of_disjoint hdisj, hRcard]
      exact Nat.add_sub_of_le hk'.1
  rw [hslice_eq, Finset.card_image_of_injOn, Finset.card_powersetCard, Rhomboid.dim_eq]
  intro R₁ hR₁ R₂ hR₂ heq
  dsimp only at heq
  have hsub₁ : R₁ ⊆ ρ.aOn := (Finset.mem_powersetCard.mp hR₁).1
  have hsub₂ : R₂ ⊆ ρ.aOn := (Finset.mem_powersetCard.mp hR₂).1
  ext a
  constructor
  · intro ha
    have haNotIn : a ∉ ρ.aIn := Finset.disjoint_right.mp ρ.disjoint_in_on (hsub₁ ha)
    have hmem : a ∈ ρ.aIn ∪ R₂ := heq ▸ Finset.mem_union_right _ ha
    exact (Finset.mem_union.mp hmem).resolve_left haNotIn
  · intro ha
    have haNotIn : a ∉ ρ.aIn := Finset.disjoint_right.mp ρ.disjoint_in_on (hsub₂ ha)
    have hmem : a ∈ ρ.aIn ∪ R₁ := heq.symm ▸ Finset.mem_union_right _ ha
    exact (Finset.mem_union.mp hmem).resolve_left haNotIn

/-- Hypersimplex decomposition lemma: every point `w : ι → ℝ` in `[0, 1]^ι` with integer sum
`∑ i, w i = g` belongs to the convex hull of indicator vectors of `g`-element subsets `R ⊆ univ`. -/
private lemma mem_convexHull_indicator_of_sum_eq_nat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ℕ) (w : ι → ℝ) (h0 : ∀ i, 0 ≤ w i) (h1 : ∀ i, w i ≤ 1) (hsum : ∑ i, w i = (g : ℝ)) :
    w ∈ convexHull ℝ
      ((fun R : Finset ι ↦ fun i : ι ↦ if i ∈ R then (1 : ℝ) else 0) ''
        {R : Finset ι | R.card = g}) := by
  let S : Set (ι → ℝ) :=
    (fun R : Finset ι ↦ fun i : ι ↦ if i ∈ R then (1 : ℝ) else 0) '' {R : Finset ι | R.card = g}
  suffices h : ∀ n : ℕ, ∀ u : ι → ℝ, (∀ i, 0 ≤ u i) → (∀ i, u i ≤ 1) →
      (∑ i, u i = (g : ℝ)) → (Finset.univ.filter fun i ↦ 0 < u i ∧ u i < 1).card ≤ n →
      u ∈ convexHull ℝ S from
    h (Fintype.card ι) w h0 h1 hsum (Finset.card_filter_le _ _)
  intro n
  induction n with
  | zero =>
    intro u hu0 hu1 husum hfrac
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hfrac
    let R : Finset ι := Finset.univ.filter fun i ↦ u i = 1
    have hu_eq : u = fun i ↦ if i ∈ R then (1 : ℝ) else 0 := by
      ext i
      have hni := hfrac (Finset.mem_univ i)
      by_cases hi : u i = 1
      · simp [R, hi]
      · have hzero : u i = 0 := by
          have hlt : u i < 1 := lt_of_le_of_ne (hu1 i) hi
          have : ¬ 0 < u i := fun hpos ↦ hni ⟨hpos, hlt⟩
          linarith [hu0 i]
        simp [R, hzero]
    have hRcard : R.card = g := by
      have hcast : (R.card : ℝ) = (g : ℝ) := by
        calc (R.card : ℝ) = ∑ i : ι, if i ∈ R then (1 : ℝ) else 0 := by simp
          _ = ∑ i : ι, u i := by rw [← hu_eq]
          _ = (g : ℝ) := husum
      exact Nat.cast_injective hcast
    exact subset_convexHull ℝ S ⟨R, hRcard, hu_eq.symm⟩
  | succ m ih =>
    intro u hu0 hu1 husum hfrac
    let F : Finset ι := Finset.univ.filter fun i ↦ 0 < u i ∧ u i < 1
    have hF_le : F.card ≤ m + 1 := hfrac
    by_cases hFm : F.card ≤ m
    · exact ih u hu0 hu1 husum hFm
    · have hFpos : 1 ≤ F.card := by omega
      obtain ⟨i, hiF⟩ := Finset.card_pos.mp hFpos
      have hi : 0 < u i ∧ u i < 1 := (Finset.mem_filter.mp hiF).2
      have hexj : ∃ j ∈ F, j ≠ i := by
        by_contra hno
        push Not at hno
        have hFsub : F = {i} := by
          ext j
          simp only [Finset.mem_singleton]
          exact ⟨hno j, fun h ↦ h ▸ hiF⟩
        let K : Finset ι := (Finset.univ.erase i).filter fun j ↦ u j = 1
        have hsum_rest : ∑ j ∈ Finset.univ.erase i, u j = (K.card : ℝ) := by
          calc ∑ j ∈ Finset.univ.erase i, u j
              = ∑ j ∈ Finset.univ.erase i, if u j = 1 then (1 : ℝ) else 0 := by
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
                  have hjnotF : j ∉ F := by rw [hFsub]; simpa using hjne
                  simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hjnotF
                  by_cases hj1 : u j = 1
                  · simp [hj1]
                  · have hlt : u j < 1 := lt_of_le_of_ne (hu1 j) hj1
                    have hzero : u j = 0 := by
                      have : ¬ 0 < u j := fun hp ↦ hjnotF hp hlt
                      linarith [hu0 j]
                    simp [hzero]
            _ = (K.card : ℝ) := by simp [K]
        have htot : (K.card : ℝ) + u i = (g : ℝ) := by
          rw [← hsum_rest, add_comm, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          exact husum
        have hKlt : (K.card : ℝ) < (g : ℝ) := by linarith
        have hg_lt : (g : ℝ) < (K.card + 1 : ℕ) := by push_cast; linarith
        have h1' : K.card < g := Nat.cast_lt.mp hKlt
        have h2' : g < K.card + 1 := Nat.cast_lt.mp hg_lt
        omega
      obtain ⟨j, hjF, hji⟩ := hexj
      have hj : 0 < u j ∧ u j < 1 := (Finset.mem_filter.mp hjF).2
      let a : ℝ := min (1 - u i) (u j)
      let b : ℝ := min (u i) (1 - u j)
      have ha_pos : 0 < a := lt_min (by linarith) hj.1
      have hb_pos : 0 < b := lt_min hi.1 (by linarith)
      let u₁ : ι → ℝ := fun k ↦ if k = i then u i + a else if k = j then u j - a else u k
      let u₂ : ι → ℝ := fun k ↦ if k = i then u i - b else if k = j then u j + b else u k
      have hu₁_mem : u₁ ∈ convexHull ℝ S := by
        refine ih u₁ (fun k ↦ ?_) (fun k ↦ ?_) ?_ ?_
        · dsimp only [u₁]
          split_ifs
          · linarith
          · linarith [min_le_right (1 - u i) (u j)]
          · exact hu0 k
        · dsimp only [u₁]
          split_ifs
          · linarith [min_le_left (1 - u i) (u j)]
          · linarith
          · exact hu1 k
        · have hdiff : ∑ k : ι, (u₁ k - u k) = 0 := by
            have hterm : ∀ k : ι, u₁ k - u k =
                (if k = i then a else 0) + (if k = j then -a else 0) := fun k ↦ by
              dsimp only [u₁]
              by_cases hki : k = i
              · subst hki; simp [hji.symm]
              · by_cases hkj : k = j
                · subst hkj; simp [hji]
                · simp [hki, hkj]
            simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            ring
          rw [Finset.sum_sub_distrib] at hdiff
          linarith
        · let F₁ := Finset.univ.filter fun k ↦ 0 < u₁ k ∧ u₁ k < 1
          change F₁.card ≤ m
          have hsub : F₁ ⊂ F := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun k hk ↦ ?_, fun heq ↦ ?_⟩
            · have hk' := (Finset.mem_filter.mp hk).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
              by_cases hki : k = i
              · exact hki ▸ hi
              · by_cases hkj : k = j
                · exact hkj ▸ hj
                · simpa only [u₁, ite_eq_right hki, ite_eq_right hkj] using hk'
            · rcases min_cases (1 - u i) (u j) with ⟨ha1, _⟩ | ⟨ha2, _⟩
              · have hi1 : i ∈ F₁ := heq ▸ hiF
                have := (Finset.mem_filter.mp hi1).2.2
                simp only [u₁, ite_true, a] at this
                linarith
              · have hj1 : j ∈ F₁ := heq ▸ hjF
                have := (Finset.mem_filter.mp hj1).2.1
                simp only [u₁, ite_eq_right hji, ite_true, a] at this
                linarith
          have hlt := Finset.card_lt_card hsub
          omega
      have hu₂_mem : u₂ ∈ convexHull ℝ S := by
        refine ih u₂ (fun k ↦ ?_) (fun k ↦ ?_) ?_ ?_
        · dsimp only [u₂]
          split_ifs
          · linarith [min_le_left (u i) (1 - u j)]
          · linarith
          · exact hu0 k
        · dsimp only [u₂]
          split_ifs
          · linarith
          · linarith [min_le_right (u i) (1 - u j)]
          · exact hu1 k
        · have hdiff : ∑ k : ι, (u₂ k - u k) = 0 := by
            have hterm : ∀ k : ι, u₂ k - u k =
                (if k = i then -b else 0) + (if k = j then b else 0) := fun k ↦ by
              dsimp only [u₂]
              by_cases hki : k = i
              · subst hki; simp [hji.symm]
              · by_cases hkj : k = j
                · subst hkj; simp [hji]
                · simp [hki, hkj]
            simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            ring
          rw [Finset.sum_sub_distrib] at hdiff
          linarith
        · let F₂ := Finset.univ.filter fun k ↦ 0 < u₂ k ∧ u₂ k < 1
          change F₂.card ≤ m
          have hsub : F₂ ⊂ F := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun k hk ↦ ?_, fun heq ↦ ?_⟩
            · have hk' := (Finset.mem_filter.mp hk).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
              by_cases hki : k = i
              · exact hki ▸ hi
              · by_cases hkj : k = j
                · exact hkj ▸ hj
                · simpa only [u₂, ite_eq_right hki, ite_eq_right hkj] using hk'
            · rcases min_cases (u i) (1 - u j) with ⟨hb1, _⟩ | ⟨hb2, _⟩
              · have hi2 : i ∈ F₂ := heq ▸ hiF
                have := (Finset.mem_filter.mp hi2).2.1
                simp only [u₂, ite_true, b] at this
                linarith
              · have hj2 : j ∈ F₂ := heq ▸ hjF
                have := (Finset.mem_filter.mp hj2).2.2
                simp only [u₂, ite_eq_right hji, ite_true, b] at this
                linarith
          have hlt := Finset.card_lt_card hsub
          omega
      have hab_pos : 0 < a + b := add_pos ha_pos hb_pos
      have hu_comb : (b / (a + b)) • u₁ + (a / (a + b)) • u₂ = u := by
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u₁, u₂]
        by_cases hki : k = i
        · subst hki
          simp only [ite_true]
          field_simp [hab_pos.ne']
          ring
        · by_cases hkj : k = j
          · subst hkj
            simp only [ite_eq_right hji, ite_true]
            field_simp [hab_pos.ne']
            ring
          · simp only [ite_eq_right hki, ite_eq_right hkj]
            field_simp [hab_pos.ne']
            ring
      rw [← hu_comb]
      exact (convex_convexHull ℝ S) hu₁_mem hu₂_mem (div_nonneg hb_pos.le hab_pos.le)
        (div_nonneg ha_pos.le hab_pos.le) (by field_simp [hab_pos.ne']; ring)

/-- **Proposition 1 (Part 2a, `prop:RhomboidTiling`)**: The horizontal depth-`k` slice of the
geometric rhomboid `ρ.geom` equals the convex hull of the embedded depth-`k` slice vertices
`ρ.sliceVertices k`. -/
theorem Rhomboid.geom_inter_depthHyperplane_eq {A : Set (EuclideanSpace ℝ (Fin d))}
    (ρ : Rhomboid A) (k : ℕ) :
    ρ.geom ∩ depthHyperplane d k =
      convexHull ℝ
        (rhomboidEmbedVertex ''
          (ρ.sliceVertices k : Set (Finset (EuclideanSpace ℝ (Fin d))))) := by
  classical
  apply Set.Subset.antisymm
  · intro p ⟨hpGeom, hpDepth⟩
    rw [Rhomboid.geom_eq_convexHull, convexHull_eq] at hpGeom
    rcases hpGeom with ⟨ι, t, w, z, hw0, hw1, hzmem, rfl⟩
    choose Q₀ hQ₀mem hQ₀eq using hzmem
    let Q : ι → Finset (EuclideanSpace ℝ (Fin d)) := fun i ↦ if hi : i ∈ t then Q₀ i hi else ∅
    have hQmem : ∀ i ∈ t, Q i ∈ ρ.vertices := fun i hi ↦ by
      simpa only [Q, dite_eq_left hi] using Finset.mem_coe.mp (hQ₀mem i hi)
    have hQeq : ∀ i ∈ t, rhomboidEmbedVertex (Q i) = z i := fun i hi ↦ by
      simpa only [Q, dite_eq_left hi] using hQ₀eq i hi
    let u : ρ.aOn → ℝ := fun a ↦ ∑ i ∈ t, if a.1 ∈ Q i then w i else 0
    have hu0 : ∀ a : ρ.aOn, 0 ≤ u a := fun a ↦
      Finset.sum_nonneg fun i hi ↦ by split_ifs; exacts [hw0 i hi, le_refl 0]
    have hu1 : ∀ a : ρ.aOn, u a ≤ 1 := fun a ↦ by
      calc u a ≤ ∑ i ∈ t, w i := Finset.sum_le_sum fun i hi ↦ by
            split_ifs; exacts [le_refl _, hw0 i hi]
        _ = 1 := hw1
    have hpt_eq : ∀ i ∈ t, z i = rhomboidEmbedVertex ρ.aIn +
        ∑ a : ρ.aOn, (if a.1 ∈ Q i then (1 : ℝ) else 0) • rhomboidEmbedPt a.1 := by
      intro i hi
      rw [← hQeq i hi]
      obtain ⟨hIn, hU⟩ := Rhomboid.mem_vertices_iff.mp (hQmem i hi)
      have hdiff := rhomboidEmbedVertex_sub_of_subset hIn
      have hadd : rhomboidEmbedVertex (Q i) =
          rhomboidEmbedVertex ρ.aIn + ∑ a ∈ Q i \ ρ.aIn, rhomboidEmbedPt a := by
        rw [← hdiff, add_sub_cancel]
      rw [hadd]
      congr 1
      have hfilt : ∑ a : ρ.aOn, (if a.1 ∈ Q i then (1 : ℝ) else 0) • rhomboidEmbedPt a.1 =
          ∑ a ∈ ρ.aOn.filter (· ∈ Q i), rhomboidEmbedPt a := by
        have hstep1 : ∑ a : ρ.aOn, (if a.1 ∈ Q i then (1 : ℝ) else 0) • rhomboidEmbedPt a.1 =
            ∑ a : ρ.aOn, if a.1 ∈ Q i then rhomboidEmbedPt a.1 else 0 :=
          Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
        rw [hstep1, Finset.sum_coe_sort ρ.aOn (fun a ↦ if a ∈ Q i then rhomboidEmbedPt a else 0),
          ← Finset.sum_filter]
      rw [hfilt]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · intro ⟨haQ, haNotIn⟩
        exact ⟨(Finset.mem_union.mp (hU haQ)).resolve_left haNotIn, haQ⟩
      · intro ⟨haOn, haQ⟩
        exact ⟨haQ, Finset.disjoint_right.mp ρ.disjoint_in_on haOn⟩
    have hcenter : t.centerMass w z =
        rhomboidEmbedVertex ρ.aIn + ∑ a : ρ.aOn, u a • rhomboidEmbedPt a.1 := by
      rw [Finset.centerMass_eq_of_sum_1 t z hw1]
      calc ∑ i ∈ t, w i • z i
          = ∑ i ∈ t, w i • (rhomboidEmbedVertex ρ.aIn +
              ∑ a : ρ.aOn, (if a.1 ∈ Q i then (1 : ℝ) else 0) • rhomboidEmbedPt a.1) :=
            Finset.sum_congr rfl fun i hi ↦ by rw [hpt_eq i hi]
        _ = (∑ i ∈ t, w i • rhomboidEmbedVertex ρ.aIn) +
              ∑ i ∈ t, ∑ a : ρ.aOn,
                (w i * (if a.1 ∈ Q i then (1 : ℝ) else 0)) • rhomboidEmbedPt a.1 := by
            simp_rw [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
        _ = rhomboidEmbedVertex ρ.aIn +
              ∑ a : ρ.aOn, (∑ i ∈ t, w i * (if a.1 ∈ Q i then (1 : ℝ) else 0)) •
                rhomboidEmbedPt a.1 := by
            rw [← Finset.sum_smul, hw1, one_smul, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_smul]
        _ = rhomboidEmbedVertex ρ.aIn + ∑ a : ρ.aOn, u a • rhomboidEmbedPt a.1 := by
            congr 1
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> ring
    have hsum_u : ∑ a : ρ.aOn, u a = (k : ℝ) - (ρ.aIn.card : ℝ) := by
      have hsnd := congrArg Prod.snd hcenter
      rw [mem_depthHyperplane_iff.mp hpDepth] at hsnd
      simp only [Prod.snd_add, rhomboidEmbedVertex_snd, Prod.snd_sum, Prod.smul_snd,
        rhomboidEmbedPt_snd, smul_eq_mul, mul_neg, mul_one, Finset.sum_neg_distrib] at hsnd
      linarith
    have hnonneg_sub : 0 ≤ (k : ℝ) - (ρ.aIn.card : ℝ) := by
      rw [← hsum_u]
      exact Finset.sum_nonneg fun a _ ↦ hu0 a
    have hkle : ρ.aIn.card ≤ k :=
      Nat.cast_le.mp (show (ρ.aIn.card : ℝ) ≤ (k : ℝ) by linarith)
    let g : ℕ := k - ρ.aIn.card
    have hsum_g : ∑ a : ρ.aOn, u a = (g : ℝ) := by
      rw [hsum_u, Nat.cast_sub hkle]
    have hu_hull := mem_convexHull_indicator_of_sum_eq_nat g u hu0 hu1 hsum_g
    let Φ : (ρ.aOn → ℝ) →ᵃ[ℝ] (EuclideanSpace ℝ (Fin d) × ℝ) :=
      { toFun := fun v ↦ rhomboidEmbedVertex ρ.aIn + ∑ a : ρ.aOn, v a • rhomboidEmbedPt a.1
        linear :=
          { toFun := fun v ↦ ∑ a : ρ.aOn, v a • rhomboidEmbedPt a.1
            map_add' := fun v₁ v₂ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
            map_smul' := fun r v ↦ by
              simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
                RingHom.id_apply] }
        map_vadd' := fun v₁ v₂ ↦ by
          simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, add_smul,
            Finset.sum_add_distrib]
          abel }
    have himg : Φ u ∈ convexHull ℝ
        (Φ '' ((fun R : Finset ρ.aOn ↦ fun i : ρ.aOn ↦ if i ∈ R then (1 : ℝ) else 0) ''
          {R : Finset ρ.aOn | R.card = g})) := by
      rw [← AffineMap.image_convexHull]
      exact Set.mem_image_of_mem Φ hu_hull
    rw [hcenter]
    refine convexHull_mono ?_ himg
    rintro _ ⟨_, ⟨R, hRcard, rfl⟩, rfl⟩
    let Q' : Finset (EuclideanSpace ℝ (Fin d)) := ρ.aIn ∪ R.map ⟨Subtype.val, Subtype.val_injective⟩
    have hRsub : R.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ ρ.aOn := by
      intro a ha
      obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp ha
      exact b.2
    have hdisj : Disjoint ρ.aIn (R.map ⟨Subtype.val, Subtype.val_injective⟩) :=
      ρ.disjoint_in_on.mono_right hRsub
    refine ⟨Q', ?_, ?_⟩
    · rw [Finset.mem_coe, Rhomboid.mem_sliceVertices_iff]
      refine ⟨Finset.subset_union_left, Finset.union_subset_union_right hRsub, ?_⟩
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hRcard]
      exact Nat.add_sub_of_le hkle
    · change rhomboidEmbedVertex Q' =
        rhomboidEmbedVertex ρ.aIn +
          ∑ a : ρ.aOn, (if a ∈ R then (1 : ℝ) else 0) • rhomboidEmbedPt a.1
      dsimp only [Q']
      rw [rhomboidEmbedVertex_union hdisj]
      congr 1
      rw [rhomboidEmbedVertex_eq_sum, Finset.sum_map]
      have hite : ∀ a : ρ.aOn,
          (if a ∈ R then (1 : ℝ) else 0) • rhomboidEmbedPt a.1 =
            if a ∈ R then rhomboidEmbedPt a.1 else 0 := fun a ↦ by
        split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_filter]
      congr 1
      ext a
      simp
  · refine convexHull_min ?_ (ρ.convex_geom.inter ?_)
    · rintro _ ⟨Q, hQ, rfl⟩
      have hQ' := Rhomboid.mem_sliceVertices_iff.mp hQ
      refine ⟨?_, ?_⟩
      · rw [Rhomboid.geom_eq_convexHull]
        exact subset_convexHull ℝ _ ⟨Q, Rhomboid.mem_vertices_iff.mpr ⟨hQ'.1, hQ'.2.1⟩, rfl⟩
      · rw [mem_depthHyperplane_iff, rhomboidEmbedVertex_snd, hQ'.2.2]
    · intro p hp q hq a b _ _ hab
      rw [mem_depthHyperplane_iff] at hp hq ⊢
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hp, hq]
      nlinarith

/-- **Proposition 1 (Part 2b, `prop:RhomboidTiling`)**: Scaling by `k`: for every depth-`k`
slice vertex `Q ∈ ρ.sliceVertices k` (`1 ≤ k`), the horizontal projection of `y_Q` equals
`k • barycenter Q` (`main.tex:384-385`). -/
theorem rhomboidEmbedVertex_fst_eq_smul_barycenter {A : Set (EuclideanSpace ℝ (Fin d))}
    {ρ : Rhomboid A} {k : ℕ} (hk : 1 ≤ k) {Q : Finset (EuclideanSpace ℝ (Fin d))}
    (hQ : Q ∈ ρ.sliceVertices k) :
    (rhomboidEmbedVertex Q).1 = (k : ℝ) • barycenter Q := by
  have hcard : Q.card = k := (Rhomboid.mem_sliceVertices_iff.mp hQ).2.2
  have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
  rw [rhomboidEmbedVertex_fst, ← hcard, card_smul_barycenter hQne]

/-- **Proposition 1 (Part 2c, `prop:RhomboidTiling`)**: Exact duality between depth-`k` slices of
rhomboids and order-`k` Voronoi domains: for any sphere `S` strictly realizing `ρ` and any `k`
with `ρ.HasSlice k`, the `k`-subsets `Q ⊆ A` whose Voronoi domain contains `S.center` are
precisely `ρ.sliceVertices k`. -/
theorem Rhomboid.mem_sliceVertices_iff_mem_orderVoronoiDomain
    {A : Set (EuclideanSpace ℝ (Fin d))} {ρ : Rhomboid A}
    {S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d))}
    (hS : IsRealizingSphere A ρ.aIn ρ.aOn S) {k : ℕ} (hk : ρ.HasSlice k)
    {Q : Finset (EuclideanSpace ℝ (Fin d))} (hQA : (Q : Set _) ⊆ A) (hQcard : Q.card = k) :
    Q ∈ ρ.sliceVertices k ↔ S.center ∈ orderVoronoiDomain A Q := by
  classical
  have hS' := isRealizingSphere_iff.mp hS
  have hk' := Rhomboid.hasSlice_iff.mp hk
  rw [Rhomboid.mem_sliceVertices_iff, mem_orderVoronoiDomain_iff]
  constructor
  · rintro ⟨hIn, hU, _⟩ q hq a haA haQ
    have hq_le : dist S.center q ≤ S.radius := by
      rw [dist_comm]
      rcases Finset.mem_union.mp (hU hq) with hqIn | hqOn
      · exact le_of_lt ((hS'.2 q (hQA hq)).1.mpr hqIn)
      · exact le_of_eq ((hS'.2 q (hQA hq)).2.mpr hqOn)
    have ha_ge : S.radius ≤ dist S.center a := by
      rw [dist_comm]
      have haNotIn : a ∉ ρ.aIn := fun h ↦ haQ (hIn h)
      by_cases haOn : a ∈ ρ.aOn
      · exact le_of_eq ((hS'.2 a haA).2.mpr haOn).symm
      · exact le_of_lt (hS.dist_gt_of_not_mem haA haNotIn haOn)
    exact le_trans hq_le ha_ge
  · intro hdom
    refine ⟨fun a haIn ↦ ?_, fun q hqQ ↦ ?_, hQcard⟩
    · by_contra haNotQ
      have ha_lt : dist S.center a < S.radius := by
        rw [dist_comm]
        exact (hS'.2 a (ρ.aIn_subset haIn)).1.mpr haIn
      have hQsub : Q ⊆ ρ.aIn.erase a := by
        intro q hq
        have hle : dist S.center q ≤ dist S.center a := hdom q hq a (ρ.aIn_subset haIn) haNotQ
        have hqIn : q ∈ ρ.aIn :=
          (hS'.2 q (hQA hq)).1.mp (by rw [dist_comm]; exact lt_of_le_of_lt hle ha_lt)
        exact Finset.mem_erase.mpr ⟨fun h ↦ haNotQ (h ▸ hq), hqIn⟩
      have hcard_le : Q.card ≤ (ρ.aIn.erase a).card := Finset.card_le_card hQsub
      rw [Finset.card_erase_of_mem haIn, hQcard] at hcard_le
      have hpos : 1 ≤ ρ.aIn.card := Finset.card_pos.mpr ⟨a, haIn⟩
      omega
    · by_contra hqNotU
      rw [Finset.mem_union, not_or] at hqNotU
      have hq_gt : S.radius < dist S.center q := by
        rw [dist_comm]
        exact hS.dist_gt_of_not_mem (hQA hqQ) hqNotU.1 hqNotU.2
      have hUsub : ρ.aIn ∪ ρ.aOn ⊆ Q.erase q := by
        intro a haU
        have haA : a ∈ A :=
          (Finset.mem_union.mp haU).elim (fun h ↦ ρ.aIn_subset h) (fun h ↦ ρ.aOn_subset h)
        have ha_le : dist S.center a ≤ S.radius := by
          rw [dist_comm]
          rcases Finset.mem_union.mp haU with haIn | haOn
          · exact le_of_lt ((hS'.2 a haA).1.mpr haIn)
          · exact le_of_eq ((hS'.2 a haA).2.mpr haOn)
        have haQ : a ∈ Q := by
          by_contra haNotQ
          linarith [hdom q hqQ a haA haNotQ]
        exact Finset.mem_erase.mpr ⟨fun h ↦ hqNotU.1 ((h ▸ Finset.mem_union.mp haU).resolve_right
          (fun h2 ↦ hqNotU.2 (h ▸ h2))), haQ⟩
      have hcard_le : (ρ.aIn ∪ ρ.aOn).card ≤ (Q.erase q).card := Finset.card_le_card hUsub
      rw [Finset.card_union_of_disjoint ρ.disjoint_in_on, Finset.card_erase_of_mem hqQ,
        hQcard] at hcard_le
      have hpos : 1 ≤ k := hQcard ▸ Finset.card_pos.mpr ⟨q, hqQ⟩
      omega

/-- The vertical projection of the closed chamber `arrCell A Q ∅` onto `ℝ^d` equals the closed
order-`k` Voronoi domain `orderVoronoiDomain A Q` (`main.tex:604-608`). -/
theorem fst_image_arrCell_chamber_eq_orderVoronoiDomain (A : Set (EuclideanSpace ℝ (Fin d)))
    (Q : Finset (EuclideanSpace ℝ (Fin d))) :
    Prod.fst '' arrCell A Q ∅ = orderVoronoiDomain A Q := by
  ext x
  simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_arrCell_iff,
    Finset.notMem_empty, not_false_eq_true, forall_const, IsEmpty.forall_iff, true_and,
    mem_orderVoronoiDomain_iff]
  constructor
  · rintro ⟨z, hIn, hOut⟩ q hq a haA haQ
    have hle : tangentAffine a x ≤ tangentAffine q x := le_trans (hOut a haA haQ) (hIn q hq)
    rw [tangentAffine_eq_norm_sq_sub_dist_sq, tangentAffine_eq_norm_sq_sub_dist_sq] at hle
    have hsq : dist x q ^ 2 ≤ dist x a ^ 2 := by linarith
    nlinarith [dist_nonneg (x := x) (y := q), dist_nonneg (x := x) (y := a)]
  · intro hdom
    by_cases hQne : Q.Nonempty
    · let z : ℝ := Q.inf' hQne fun q ↦ tangentAffine q x
      refine ⟨z, fun q hq ↦ Finset.inf'_le (fun q ↦ tangentAffine q x) hq, fun a haA haQ ↦ ?_⟩
      rw [Finset.le_inf'_iff hQne]
      intro q hq
      rw [tangentAffine_eq_norm_sq_sub_dist_sq, tangentAffine_eq_norm_sq_sub_dist_sq]
      have hle := hdom q hq a haA haQ
      have hsq : dist x q ^ 2 ≤ dist x a ^ 2 :=
        sq_le_sq' (by linarith [dist_nonneg (x := x) (y := q), dist_nonneg (x := x) (y := a)]) hle
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hQne
      subst hQne
      exact ⟨‖x‖ ^ 2, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
        fun a _ _ ↦ tangentAffine_le_norm_sq a x⟩

/-- For `k ≥ 1`, `Q` is an order-`k` Delaunay vertex iff `#Q = k` and `Q` defines a chamber of
`Arr(A)`. -/
theorem isOrderKVertex_iff_isChamber {A : Set (EuclideanSpace ℝ (Fin d))} {k : ℕ} (hk : 1 ≤ k)
    {Q : Finset (EuclideanSpace ℝ (Fin d))} :
    IsOrderKVertex A k Q ↔ Q.card = k ∧ IsChamber A Q := by
  rw [isOrderKVertex_iff, isChamber_iff]
  constructor
  · rintro ⟨hQA, hcard, hreal⟩
    have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨hcard, hQA, (isRealizedBySphere_iff_arrOpenCell_nonempty_of_nonempty hQA
      (fun _ h ↦ False.elim (Finset.notMem_empty _ (Finset.mem_coe.mp h))) (Or.inl hQne)).mp hreal⟩
  · rintro ⟨hcard, hQA, hopen⟩
    have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨hQA, hcard, (isRealizedBySphere_iff_arrOpenCell_nonempty_of_nonempty hQA
      (fun _ h ↦ False.elim (Finset.notMem_empty _ (Finset.mem_coe.mp h))) (Or.inl hQne)).mpr hopen⟩

/-- For locally finite `A ⊆ ℝ^d`, the order-`1` Delaunay vertices are precisely the singletons
`{a}` for `a ∈ A` (`main.tex:678, 719`). -/
theorem isOrderKVertex_one_iff {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsLocallyFinite A)
    {Q : Finset (EuclideanSpace ℝ (Fin d))} :
    IsOrderKVertex A 1 Q ↔ ∃ a ∈ A, Q = {a} := by
  constructor
  · intro hv
    obtain ⟨hQA, hcard, _⟩ := isOrderKVertex_iff.mp hv
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    exact ⟨a, hQA (Finset.mem_singleton_self a), rfl⟩
  · rintro ⟨a, haA, rfl⟩
    rw [isOrderKVertex_iff]
    refine ⟨by simpa only [Finset.coe_singleton] using Set.singleton_subset_iff.mpr haA,
      Finset.card_singleton a, ?_⟩
    classical
    have hfin : (A ∩ Metric.closedBall a 1).Finite := hA.finite_of_subset_closedBall a 1
    let others : Finset (EuclideanSpace ℝ (Fin d)) := hfin.toFinset.erase a
    let r : ℝ := if h : others.Nonempty then min (1 / 2) ((others.inf' h (dist · a)) / 2) else 1 / 2
    have hr_pos : 0 < r := by
      dsimp only [r]
      split_ifs with h
      · refine lt_min (by norm_num) (div_pos ((Finset.lt_inf'_iff h).mpr fun b hb ↦ ?_) two_pos)
        exact dist_pos.mpr (Finset.mem_erase.mp hb).1
      · norm_num
    have hr_le : r ≤ 1 / 2 := by
      dsimp only [r]
      split_ifs with h
      · exact min_le_left _ _
      · exact le_refl _
    rw [isRealizedBySphere_iff]
    refine ⟨⟨a, r⟩, isRealizingSphere_iff.mpr ⟨hr_pos.le, fun b hbA ↦ ?_⟩⟩
    by_cases hba : b = a
    · subst hba
      simp [hr_pos, hr_pos.ne]
    · have hgt : r < dist b a := by
        by_cases hball : b ∈ Metric.closedBall a 1
        · have hbmem : b ∈ others :=
            Finset.mem_erase.mpr ⟨hba, hfin.mem_toFinset.mpr ⟨hbA, hball⟩⟩
          have hle : r ≤ dist b a / 2 := by
            dsimp only [r]
            rw [dite_eq_left ⟨b, hbmem⟩]
            exact le_trans (min_le_right _ _)
              (div_le_div_of_nonneg_right (Finset.inf'_le (dist · a) hbmem) (by norm_num))
          have hpos : 0 < dist b a := dist_pos.mpr hba
          linarith
        · rw [Metric.mem_closedBall, not_le] at hball
          linarith
      simp [Finset.mem_singleton, hba, not_lt_of_gt hgt, hgt.ne']

end Slicing

end Papers.arxiv_2011_03617
