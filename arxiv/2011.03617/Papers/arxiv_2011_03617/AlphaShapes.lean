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

public import Papers.arxiv_2011_03617.RhomboidTiling

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Order-$k$ Alpha Shapes, Radius Function, and Interval-Vertex Lemma

This module formalizes the first part of Section 6 (labeled `sec:alphashapes`,
`main.tex:1042-1172`) of Herbert Edelsbrunner and Georg Osang, *"A Simple Algorithm for
Higher-order Delaunay Mosaics and Alpha Shapes"* (`arXiv:2011.03617`); the Section 6 interval
algorithm (`main.tex:1174-1193`) is formalized in `Papers.arxiv_2011_03617.IntervalAlgorithm`.

## Main results

* `arrCell_of_isConstrainedSphere`, `isConstrainedSphere_of_arrCell`: exact closed-cell
  correspondence between spheres constrained by `(aIn, aOn)` and points `(x, z) ∈ arrCell A aIn aOn`
  below the paraboloid `z = ‖x‖²`.
* `exists_isSmallestConstrainedSphere`, `unique_isSmallestConstrainedSphere`: existence and
  uniqueness of the smallest constrained sphere `S_min(ρ)` for every rhomboid with
  `ρ.aIn.Nonempty ∨ ρ.aOn.Nonempty`.
* `lem_rhomboid_radius` (**Lemma 6**, `lem:rhomboid_radius`, `main.tex:1096-1119`):
  `sqRadiusFun A ρ = S.radius ^ 2` and `halfSqRadiusFun A ρ = S.radius ^ 2` under both consistent
  paraboloid normalizations, paired with `counterexample_lem_rhomboid_radius_mixed_scaling`
  witnessing the factor-of-2 mismatch if Section 3's arrangement is mixed with Section 6's
  half-scaled paraboloid.
* `isRealizingSphere_of_isRadiusUpperBound`, `minSphere_eq_circumsphere_of_isRadiusUpperBound`,
  `lem_interval_vertex` (**Unlabeled Interval-Vertex Lemma**, `main.tex:1145-1172`): if `ρ` is an
  upper bound of a radius interval, then `S_min(ρ)` strictly realizes `ρ` and equals the
  circumsphere of `A_on(ρ)`, and any `A_I ⊆ A_on(ρ)` whose smallest constrained sphere on `A_on(ρ)`
  equals that circumsphere forms a constant-radius interval `[v, ρ]` with `v = (A_in(ρ) ∪ A_I, ∅)`.
-/

open scoped RealInnerProductSpace

public section

namespace Papers.arxiv_2011_03617

/-! ### 1. Constrained Spheres, `S_min(ρ)`, and Lemma 6 (`lem:rhomboid_radius`) -/

section RadiusFunction

variable {d : ℕ}

/-- A constrained sphere `S` for `(aIn, aOn)` maps to `(S.center, ‖S.center‖² - S.radius²)` in
the closed arrangement cell `arrCell A aIn aOn`. -/
theorem arrCell_of_isConstrainedSphere {A : Set (EuclideanSpace ℝ (Fin d))}
    {aIn aOn : Finset (EuclideanSpace ℝ (Fin d))}
    {S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d))}
    (hS : IsConstrainedSphere A aIn aOn S) :
    (S.center, ‖S.center‖ ^ 2 - S.radius ^ 2) ∈ arrCell A aIn aOn := by
  obtain ⟨hr, hIn, hOn, hOut⟩ := isConstrainedSphere_iff.mp hS
  rw [mem_arrCell_iff]
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_, fun a haA ha1 ha2 ↦ ?_⟩
  · rw [tangentAffine_eq_norm_sq_sub_dist_sq]
    have hsq : dist S.center a ^ 2 ≤ S.radius ^ 2 := by
      rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg (hIn a ha) 2
    linarith
  · rw [tangentAffine_eq_norm_sq_sub_dist_sq, dist_comm, hOn a ha]
  · rw [tangentAffine_eq_norm_sq_sub_dist_sq]
    have hsq : S.radius ^ 2 ≤ dist S.center a ^ 2 := by
      rw [dist_comm]; exact pow_le_pow_left₀ hr (hOut a haA ha1 ha2) 2
    linarith

/-- Conversely, any `(x, z) ∈ arrCell A aIn aOn` on or below the paraboloid (`0 ≤ ‖x‖² - z`) maps
to a sphere constrained by `(aIn, aOn)` with center `x` and radius `√(‖x‖² - z)`. -/
theorem isConstrainedSphere_of_arrCell {A : Set (EuclideanSpace ℝ (Fin d))}
    {aIn aOn : Finset (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) × ℝ}
    (hp : p ∈ arrCell A aIn aOn) (hnonneg : 0 ≤ ‖p.1‖ ^ 2 - p.2) :
    IsConstrainedSphere A aIn aOn ⟨p.1, Real.sqrt (‖p.1‖ ^ 2 - p.2)⟩ := by
  obtain ⟨hIn, hOn, hOut⟩ := mem_arrCell_iff.mp hp
  rw [isConstrainedSphere_iff]
  refine ⟨Real.sqrt_nonneg _, fun a ha ↦ ?_, fun a ha ↦ ?_, fun a haA ha1 ha2 ↦ ?_⟩
  · have h1 := hIn a ha
    rw [tangentAffine_eq_norm_sq_sub_dist_sq] at h1
    have hsq : dist a p.1 ^ 2 ≤ Real.sqrt (‖p.1‖ ^ 2 - p.2) ^ 2 := by
      rw [Real.sq_sqrt hnonneg, dist_comm]; linarith
    nlinarith [dist_nonneg (x := a) (y := p.1), Real.sqrt_nonneg (‖p.1‖ ^ 2 - p.2)]
  · have h1 := hOn a ha
    rw [tangentAffine_eq_norm_sq_sub_dist_sq] at h1
    have hsq : dist a p.1 ^ 2 = Real.sqrt (‖p.1‖ ^ 2 - p.2) ^ 2 := by
      rw [Real.sq_sqrt hnonneg, dist_comm]; linarith
    nlinarith [dist_nonneg (x := a) (y := p.1), Real.sqrt_nonneg (‖p.1‖ ^ 2 - p.2)]
  · have h1 := hOut a haA ha1 ha2
    rw [tangentAffine_eq_norm_sq_sub_dist_sq] at h1
    have hsq : Real.sqrt (‖p.1‖ ^ 2 - p.2) ^ 2 ≤ dist a p.1 ^ 2 := by
      rw [Real.sq_sqrt hnonneg, dist_comm]; linarith
    nlinarith [dist_nonneg (x := a) (y := p.1), Real.sqrt_nonneg (‖p.1‖ ^ 2 - p.2)]

/-- Every rhomboid `ρ ∈ Rho(A)` admits a smallest constrained sphere `S_min(ρ)`. -/
theorem exists_isSmallestConstrainedSphere {A : Set (EuclideanSpace ℝ (Fin d))}
    (ρ : Rhomboid A) :
    ∃ S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d)),
      IsSmallestConstrainedSphere A ρ.aIn ρ.aOn S := by
  by_cases hne : ρ.aIn.Nonempty ∨ ρ.aOn.Nonempty
  · obtain ⟨S₀, hS₀real⟩ := isRealizedBySphere_iff.mp ρ.realized
    have hS₀ : IsConstrainedSphere A ρ.aIn ρ.aOn S₀ := by
      obtain ⟨hr, hspec⟩ := isRealizingSphere_iff.mp hS₀real
      rw [isConstrainedSphere_iff]
      refine ⟨hr, fun a ha ↦ ((hspec a (ρ.aIn_subset ha)).1.mpr ha).le,
        fun a ha ↦ (hspec a (ρ.aOn_subset ha)).2.mpr ha, fun a haA ha1 ha2 ↦ ?_⟩
      by_contra hlt
      rw [not_le] at hlt
      exact ha1 ((hspec a haA).1.mp hlt)
    let t₀ : ℝ := S₀.radius ^ 2
    let p₀ : EuclideanSpace ℝ (Fin d) × ℝ := (S₀.center, ‖S₀.center‖ ^ 2 - t₀)
    let K : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
      arrCell A ρ.aIn ρ.aOn ∩ {p | ‖p.1‖ ^ 2 - p.2 ≤ t₀}
    have hp₀K : p₀ ∈ K := ⟨arrCell_of_isConstrainedSphere hS₀, by
      change ‖p₀.1‖ ^ 2 - p₀.2 ≤ t₀; dsimp only [p₀, t₀]; linarith⟩
    have hKclosed : IsClosed K :=
      (isClosed_arrCell A ρ.aIn ρ.aOn).inter
        (isClosed_le ((continuous_norm.comp continuous_fst).pow 2 |>.sub continuous_snd)
          continuous_const)
    -- Bound `K` using any point `a₀ ∈ ρ.aIn ∪ ρ.aOn`
    obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ ∈ ρ.aIn ∨ a₀ ∈ ρ.aOn := by
      rcases hne with ⟨a, ha⟩ | ⟨a, ha⟩
      · exact ⟨a, Or.inl ha⟩
      · exact ⟨a, Or.inr ha⟩
    have hle_aff : ∀ p ∈ arrCell A ρ.aIn ρ.aOn, p.2 ≤ tangentAffine a₀ p.1 := fun p hp ↦ by
      have hp' := mem_arrCell_iff.mp hp
      rcases ha₀ with h | h
      · exact hp'.1 a₀ h
      · exact (hp'.2.1 a₀ h).le
    have hK_nonneg : ∀ p ∈ arrCell A ρ.aIn ρ.aOn, 0 ≤ ‖p.1‖ ^ 2 - p.2 := fun p hp ↦ by
      have h1 := hle_aff p hp
      rw [tangentAffine_eq_norm_sq_sub_dist_sq] at h1
      nlinarith [dist_nonneg (x := p.1) (y := a₀)]
    have hKbdd : Bornology.IsBounded K := by
      have ht₀0 : 0 ≤ t₀ := sq_nonneg _
      let B : ℝ := max (‖a₀‖ + Real.sqrt t₀) ((‖a₀‖ + Real.sqrt t₀) ^ 2 + t₀) + 1
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨B, fun p ⟨hpCell, hpLe⟩ ↦ ?_⟩
      have hpLe' : ‖p.1‖ ^ 2 - p.2 ≤ t₀ := hpLe
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      have h1 := hle_aff p hpCell
      rw [tangentAffine_eq_norm_sq_sub_dist_sq] at h1
      have hdist_sq : dist p.1 a₀ ^ 2 ≤ t₀ := by linarith
      have hdist_le : dist p.1 a₀ ≤ Real.sqrt t₀ := by
        have : dist p.1 a₀ ^ 2 ≤ Real.sqrt t₀ ^ 2 := by rwa [Real.sq_sqrt ht₀0]
        nlinarith [dist_nonneg (x := p.1) (y := a₀), Real.sqrt_nonneg t₀]
      have hnorm1 : ‖p.1‖ ≤ ‖a₀‖ + Real.sqrt t₀ := by
        have htri : ‖p.1‖ ≤ dist p.1 a₀ + ‖a₀‖ := by
          have := norm_add_le (p.1 - a₀) a₀
          simpa [dist_eq_norm] using this
        linarith
      have hnorm1_sq : ‖p.1‖ ^ 2 ≤ (‖a₀‖ + Real.sqrt t₀) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm1 2
      have hnonneg : 0 ≤ ‖p.1‖ ^ 2 - p.2 := hK_nonneg p hpCell
      have hnorm2 : ‖p.2‖ ≤ (‖a₀‖ + Real.sqrt t₀) ^ 2 + t₀ := by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [sq_nonneg ‖p.1‖]
      have hB1 : ‖a₀‖ + Real.sqrt t₀ ≤ B := by
        have := le_max_left (‖a₀‖ + Real.sqrt t₀) ((‖a₀‖ + Real.sqrt t₀) ^ 2 + t₀)
        dsimp only [B]; linarith
      have hB2 : (‖a₀‖ + Real.sqrt t₀) ^ 2 + t₀ ≤ B := by
        have := le_max_right (‖a₀‖ + Real.sqrt t₀) ((‖a₀‖ + Real.sqrt t₀) ^ 2 + t₀)
        dsimp only [B]; linarith
      exact max_le (le_trans hnorm1 hB1) (le_trans hnorm2 hB2)
    have hKcompact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKclosed hKbdd
    let f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ ‖p.1‖ ^ 2 - p.2
    have hf_cont : ContinuousOn f K := by
      change ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖p.1‖ ^ 2 - p.2) K
      fun_prop
    obtain ⟨pStar, hpStarK, hpStarMin⟩ := hKcompact.exists_isMinOn ⟨p₀, hp₀K⟩ hf_cont
    have hnonnegStar : 0 ≤ ‖pStar.1‖ ^ 2 - pStar.2 := hK_nonneg pStar hpStarK.1
    refine ⟨⟨pStar.1, Real.sqrt (‖pStar.1‖ ^ 2 - pStar.2)⟩,
      isSmallestConstrainedSphere_iff.mpr ⟨isConstrainedSphere_of_arrCell hpStarK.1 hnonnegStar,
        fun S' hS' ↦ ?_⟩⟩
    have hr' : 0 ≤ S'.radius := (isConstrainedSphere_iff.mp hS').1
    by_cases hle : S'.radius ^ 2 ≤ t₀
    · have hp'K : (S'.center, ‖S'.center‖ ^ 2 - S'.radius ^ 2) ∈ K :=
        ⟨arrCell_of_isConstrainedSphere hS', by
          change ‖S'.center‖ ^ 2 - (‖S'.center‖ ^ 2 - S'.radius ^ 2) ≤ t₀; linarith⟩
      have hmin : f pStar ≤ f (S'.center, ‖S'.center‖ ^ 2 - S'.radius ^ 2) := hpStarMin hp'K
      dsimp only [f] at hmin
      have hsq : Real.sqrt (‖pStar.1‖ ^ 2 - pStar.2) ^ 2 ≤ S'.radius ^ 2 := by
        rw [Real.sq_sqrt hnonnegStar]; linarith
      nlinarith [Real.sqrt_nonneg (‖pStar.1‖ ^ 2 - pStar.2)]
    · rw [not_le] at hle
      have hStarLe : ‖pStar.1‖ ^ 2 - pStar.2 ≤ t₀ := hpStarK.2
      have hsq : Real.sqrt (‖pStar.1‖ ^ 2 - pStar.2) ^ 2 ≤ S'.radius ^ 2 := by
        rw [Real.sq_sqrt hnonnegStar]; linarith
      nlinarith [Real.sqrt_nonneg (‖pStar.1‖ ^ 2 - pStar.2)]
  · push Not at hne
    have hIn : ρ.aIn = ∅ := hne.1
    have hOn : ρ.aOn = ∅ := hne.2
    refine ⟨⟨0, 0⟩, isSmallestConstrainedSphere_iff.mpr ⟨?_, fun S' hS' ↦
      (isConstrainedSphere_iff.mp hS').1⟩⟩
    rw [isConstrainedSphere_iff, hIn, hOn]
    exact ⟨le_refl 0, by simp, by simp, fun a _ _ _ ↦ dist_nonneg⟩

/-- Uniqueness of the smallest constrained sphere `S_min(ρ)` whenever `aIn.Nonempty ∨ aOn.Nonempty`
(proved via convexity of `arrCell` and the parallelogram identity). -/
theorem unique_isSmallestConstrainedSphere {A : Set (EuclideanSpace ℝ (Fin d))}
    {aIn aOn : Finset (EuclideanSpace ℝ (Fin d))} (hne : aIn.Nonempty ∨ aOn.Nonempty)
    {S₁ S₂ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d))}
    (hS₁ : IsSmallestConstrainedSphere A aIn aOn S₁)
    (hS₂ : IsSmallestConstrainedSphere A aIn aOn S₂) :
    S₁ = S₂ := by
  have h1 := isSmallestConstrainedSphere_iff.mp hS₁
  have h2 := isSmallestConstrainedSphere_iff.mp hS₂
  have hr_eq : S₁.radius = S₂.radius := le_antisymm (h1.2 S₂ h2.1) (h2.2 S₁ h1.1)
  have hr_nonneg : 0 ≤ S₁.radius := (isConstrainedSphere_iff.mp h1.1).1
  let p₁ : EuclideanSpace ℝ (Fin d) × ℝ := (S₁.center, ‖S₁.center‖ ^ 2 - S₁.radius ^ 2)
  let p₂ : EuclideanSpace ℝ (Fin d) × ℝ := (S₂.center, ‖S₂.center‖ ^ 2 - S₂.radius ^ 2)
  let pm : EuclideanSpace ℝ (Fin d) × ℝ := (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂
  have hpm : pm ∈ arrCell A aIn aOn :=
    convex_arrCell A aIn aOn (arrCell_of_isConstrainedSphere h1.1)
      (arrCell_of_isConstrainedSphere h2.1) (by norm_num) (by norm_num) (by norm_num)
  have hnonneg : 0 ≤ ‖pm.1‖ ^ 2 - pm.2 := by
    have hpm' := mem_arrCell_iff.mp hpm
    rcases hne with ⟨a₀, ha₀⟩ | ⟨a₀, ha₀⟩
    · have hle := hpm'.1 a₀ ha₀
      rw [tangentAffine_eq_norm_sq_sub_dist_sq] at hle
      nlinarith [dist_nonneg (x := pm.1) (y := a₀)]
    · have heq := hpm'.2.1 a₀ ha₀
      rw [tangentAffine_eq_norm_sq_sub_dist_sq] at heq
      nlinarith [dist_nonneg (x := pm.1) (y := a₀)]
  have hSm : IsConstrainedSphere A aIn aOn ⟨pm.1, Real.sqrt (‖pm.1‖ ^ 2 - pm.2)⟩ :=
    isConstrainedSphere_of_arrCell hpm hnonneg
  have hmin : S₁.radius ≤ Real.sqrt (‖pm.1‖ ^ 2 - pm.2) := h1.2 _ hSm
  have hsq_le : S₁.radius ^ 2 ≤ ‖pm.1‖ ^ 2 - pm.2 := by
    have := pow_le_pow_left₀ hr_nonneg hmin 2
    rwa [Real.sq_sqrt hnonneg] at this
  have hpara : ‖pm.1‖ ^ 2 - pm.2 = S₁.radius ^ 2 - ‖S₁.center - S₂.center‖ ^ 2 / 4 := by
    dsimp only [pm, p₁, p₂]
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hr_eq]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
    ring
  have hnorm_zero : ‖S₁.center - S₂.center‖ ^ 2 ≤ 0 := by linarith
  have hc_eq : S₁.center = S₂.center :=
    sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (S₁.center - S₂.center)]))
  cases S₁; cases S₂
  simp only [EuclideanGeometry.Sphere.mk.injEq] at hc_eq hr_eq ⊢
  exact ⟨hc_eq, hr_eq⟩

/-- **Lemma 6 (`lem:rhomboid_radius`, `main.tex:1096-1119`)**:
For every rhomboid `ρ ∈ Rho(A)` and smallest constrained sphere `S` of `ρ`, the squared radius
function `R²(ρ)` equals `S.radius ^ 2` under both Section 3's (`sqRadiusFun`) and Section 6's
(`halfSqRadiusFun`) consistent paraboloid normalizations. -/
theorem lem_rhomboid_radius {A : Set (EuclideanSpace ℝ (Fin d))} {ρ : Rhomboid A}
    {S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d))}
    (hS : IsSmallestConstrainedSphere A ρ.aIn ρ.aOn S) :
    sqRadiusFun A ρ = S.radius ^ 2 ∧ halfSqRadiusFun A ρ = S.radius ^ 2 := by
  have h1 := isSmallestConstrainedSphere_iff.mp hS
  have hr : 0 ≤ S.radius := (isConstrainedSphere_iff.mp h1.1).1
  let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∃ x : EuclideanSpace ℝ (Fin d),
    (x, paraboloidDrop t x) ∈ arrCell A ρ.aIn ρ.aOn}
  have hmem : S.radius ^ 2 ∈ T :=
    ⟨sq_nonneg _, S.center, by
      rw [paraboloidDrop_eq]
      exact arrCell_of_isConstrainedSphere h1.1⟩
  have hlb : ∀ t ∈ T, S.radius ^ 2 ≤ t := by
    rintro t ⟨ht0, x, hx⟩
    rw [paraboloidDrop_eq] at hx
    have hnonneg : 0 ≤ ‖x‖ ^ 2 - (‖x‖ ^ 2 - t) := by linarith
    have hSt : IsConstrainedSphere A ρ.aIn ρ.aOn ⟨x, Real.sqrt (‖x‖ ^ 2 - (‖x‖ ^ 2 - t))⟩ :=
      isConstrainedSphere_of_arrCell hx hnonneg
    have hle := h1.2 _ hSt
    have hsq := pow_le_pow_left₀ hr hle 2
    rw [Real.sq_sqrt hnonneg] at hsq
    linarith
  have hsqEq : sqRadiusFun A ρ = S.radius ^ 2 := by
    rw [sqRadiusFun_eq_sInf]
    exact le_antisymm (csInf_le ⟨S.radius ^ 2, hlb⟩ hmem) (le_csInf ⟨S.radius ^ 2, hmem⟩ hlb)
  exact ⟨hsqEq, (halfSqRadiusFun_eq_sqRadiusFun A ρ).trans hsqEq⟩

/-- Face monotonicity of the squared radius function: `ρ₁.IsFace ρ₂ → R²(ρ₁) ≤ R²(ρ₂)`. -/
theorem Rhomboid.sqRadiusFun_le_of_isFace {A : Set (EuclideanSpace ℝ (Fin d))}
    {ρ₁ ρ₂ : Rhomboid A} (hface : ρ₁.IsFace ρ₂) :
    sqRadiusFun A ρ₁ ≤ sqRadiusFun A ρ₂ := by
  obtain ⟨S₁, hS₁⟩ := exists_isSmallestConstrainedSphere ρ₁
  obtain ⟨S₂, hS₂⟩ := exists_isSmallestConstrainedSphere ρ₂
  rw [(lem_rhomboid_radius hS₁).1, (lem_rhomboid_radius hS₂).1]
  have hsub : arrCell A ρ₂.aIn ρ₂.aOn ⊆ arrCell A ρ₁.aIn ρ₁.aOn :=
    (Rhomboid.isFace_iff_arrCell_subset.mp hface)
  have hS₂_con : IsConstrainedSphere A ρ₂.aIn ρ₂.aOn S₂ :=
    (isSmallestConstrainedSphere_iff.mp hS₂).1
  have hr₂ : 0 ≤ S₂.radius := (isConstrainedSphere_iff.mp hS₂_con).1
  have hS₂_in₁ : IsConstrainedSphere A ρ₁.aIn ρ₁.aOn S₂ := by
    have hp := hsub (arrCell_of_isConstrainedSphere hS₂_con)
    have hnonneg : 0 ≤ ‖S₂.center‖ ^ 2 - (‖S₂.center‖ ^ 2 - S₂.radius ^ 2) := by
      linarith [sq_nonneg S₂.radius]
    have hcon := isConstrainedSphere_of_arrCell hp hnonneg
    have hrad : Real.sqrt (‖S₂.center‖ ^ 2 - (‖S₂.center‖ ^ 2 - S₂.radius ^ 2)) = S₂.radius := by
      rw [sub_sub_cancel, Real.sqrt_sq hr₂]
    rwa [hrad] at hcon
  have hle : S₁.radius ≤ S₂.radius := (isSmallestConstrainedSphere_iff.mp hS₁).2 S₂ hS₂_in₁
  exact pow_le_pow_left₀ (isConstrainedSphere_iff.mp (isSmallestConstrainedSphere_iff.mp hS₁).1).1
    hle 2

/-- Counterexample showing that mixing Section 3's arrangement `arrCell` (`z = 2⟪x, a⟫ - ‖a‖²`,
`main.tex:582-585`) with Section 6's half-scaled paraboloid `halfParaboloidDrop`
(`z = (‖x‖² - t) / 2`, `main.tex:1083`) breaks Lemma 6: on `A = {1, 3} ⊂ ℝ¹` and
`ρ = (∅, {1, 3})`, `S_min(ρ) = ⟨2, 1⟩` has `r² = 1`, yet `(2, halfParaboloidDrop (-2) 2) = (2, 3)`
lies in `arrCell A ∅ A`, giving mixed drop value `t = -2 ≠ 1`. -/
theorem counterexample_lem_rhomboid_radius_mixed_scaling :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 1))) (ρ : Rhomboid A)
      (S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 1))) (x : EuclideanSpace ℝ (Fin 1)),
      IsLocallyFinite A ∧ IsSmallestConstrainedSphere A ρ.aIn ρ.aOn S ∧
      (x, halfParaboloidDrop (-2) x) ∈ arrCell A ρ.aIn ρ.aOn ∧
      (-2 : ℝ) ≠ S.radius ^ 2 := by
  classical
  let a1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let a3 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 3
  let Af : Finset (EuclideanSpace ℝ (Fin 1)) := {a1, a3}
  let A : Set (EuclideanSpace ℝ (Fin 1)) := Af
  let c : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
  have hd1 : dist a1 c = 1 := by
    rw [EuclideanSpace.dist_eq]; simp [a1, c, Real.dist_eq]; norm_num
  have hd3 : dist a3 c = 1 := by
    rw [EuclideanSpace.dist_eq]; simp [a3, c, Real.dist_eq]; norm_num
  have hreal : IsRealizedBySphere A ∅ Af := by
    rw [isRealizedBySphere_iff]
    refine ⟨⟨c, 1⟩, isRealizingSphere_iff.mpr ⟨by norm_num, fun x hx ↦ ?_⟩⟩
    have hx' : x = a1 ∨ x = a3 := by simpa [A, Af] using hx
    rcases hx' with rfl | rfl
    · simp only [Finset.notMem_empty, Af, Finset.mem_insert, Finset.mem_singleton, true_or]
      rw [hd1]; norm_num
    · simp only [Finset.notMem_empty, Af, Finset.mem_insert, Finset.mem_singleton, or_true]
      rw [hd3]; norm_num
  let ρ : Rhomboid A := ⟨∅, Af, by simp, Set.Subset.rfl, Finset.disjoint_empty_left Af, hreal⟩
  have hSmin : IsSmallestConstrainedSphere A ρ.aIn ρ.aOn ⟨c, 1⟩ := by
    rw [isSmallestConstrainedSphere_iff]
    refine ⟨isConstrainedSphere_iff.mpr ⟨by norm_num, by simp [ρ], fun a ha ↦ ?_,
      fun a haA _ haOn ↦ absurd (Finset.mem_coe.mp haA) haOn⟩, fun S' hS' ↦ ?_⟩
    · have ha' : a = a1 ∨ a = a3 := by simpa [ρ, Af] using ha
      rcases ha' with rfl | rfl; exacts [hd1, hd3]
    · have hS'c := isConstrainedSphere_iff.mp hS'
      have h1 := hS'c.2.2.1 a1 (by simp [ρ, Af])
      have h3 := hS'c.2.2.1 a3 (by simp [ρ, Af])
      have htri : dist a1 a3 ≤ dist a1 S'.center + dist S'.center a3 := dist_triangle _ _ _
      have hd13 : dist a1 a3 = 2 := by
        rw [EuclideanSpace.dist_eq]; simp [a1, a3, Real.dist_eq, Real.sqrt_sq_eq_abs]; norm_num
      rw [dist_comm S'.center a3] at htri
      linarith
  have hcell : (c, halfParaboloidDrop (-2) c) ∈ arrCell A ρ.aIn ρ.aOn := by
    have hnorm_c : ‖c‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [c]; norm_num
    have hdrop : halfParaboloidDrop (-2) c = 3 := by
      rw [halfParaboloidDrop_eq, hnorm_c]; norm_num
    rw [hdrop, mem_arrCell_iff]
    refine ⟨by simp [ρ], fun a ha ↦ ?_, fun a haA _ haOn ↦ absurd (Finset.mem_coe.mp haA) haOn⟩
    have ha' : a = a1 ∨ a = a3 := by simpa [ρ, Af] using ha
    rcases ha' with rfl | rfl
    · rw [tangentAffine_eq_norm_sq_sub_dist_sq, hnorm_c, dist_comm, hd1]; norm_num
    · rw [tangentAffine_eq_norm_sq_sub_dist_sq, hnorm_c, dist_comm, hd3]; norm_num
  exact ⟨A, ρ, ⟨c, 1⟩, c, isLocallyFinite_finset Af, hSmin, hcell, by norm_num⟩

end RadiusFunction

/-! ### 2. Unlabeled Interval-Vertex Lemma (`main.tex:1145-1172`) -/

section IntervalVertexLemma

variable {d : ℕ}

/-- If `ρ ∈ Rho(A)` is an upper bound of a radius interval (`IsRadiusUpperBound A ρ`) in a locally
finite set `A`, then its smallest constrained sphere `S_min(ρ)` strictly realizes `ρ` (no point of
`A \ A_on(ρ)` lies on `S_min(ρ)`). -/
theorem isRealizingSphere_of_isRadiusUpperBound {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsLocallyFinite A) {ρ : Rhomboid A} (hub : IsRadiusUpperBound A ρ)
    {S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d))}
    (hS : IsSmallestConstrainedSphere A ρ.aIn ρ.aOn S) :
    IsRealizingSphere A ρ.aIn ρ.aOn S := by
  classical
  have hScon := (isSmallestConstrainedSphere_iff.mp hS).1
  obtain ⟨hr, hIn, hOn, hOut⟩ := isConstrainedSphere_iff.mp hScon
  have hfin : (A ∩ Metric.closedBall S.center S.radius).Finite :=
    hA.finite_of_subset_closedBall S.center S.radius
  let aIn' : Finset (EuclideanSpace ℝ (Fin d)) :=
    hfin.toFinset.filter fun a ↦ dist a S.center < S.radius
  let aOn' : Finset (EuclideanSpace ℝ (Fin d)) :=
    hfin.toFinset.filter fun a ↦ dist a S.center = S.radius
  have haIn'_A : (aIn' : Set _) ⊆ A := fun a ha ↦
    (hfin.mem_toFinset.mp (Finset.mem_filter.mp ha).1).1
  have haOn'_A : (aOn' : Set _) ⊆ A := fun a ha ↦
    (hfin.mem_toFinset.mp (Finset.mem_filter.mp ha).1).1
  have hdisj' : Disjoint aIn' aOn' := by
    rw [Finset.disjoint_left]; intro a h1 h2
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hreal' : IsRealizingSphere A aIn' aOn' S := by
    rw [isRealizingSphere_iff]
    refine ⟨hr, fun a haA ↦ ?_⟩
    constructor
    · constructor
      · intro hlt
        exact Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨haA, by
          rw [Metric.mem_closedBall]; exact hlt.le⟩, hlt⟩
      · intro ha; exact (Finset.mem_filter.mp ha).2
    · constructor
      · intro hEq
        exact Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨haA, by
          rw [Metric.mem_closedBall]; exact hEq.le⟩, hEq⟩
      · intro ha; exact (Finset.mem_filter.mp ha).2
  let ρ' : Rhomboid A := ⟨aIn', aOn', haIn'_A, haOn'_A, hdisj',
    isRealizedBySphere_iff.mpr ⟨S, hreal'⟩⟩
  have hface : ρ.IsFace ρ' := by
    rw [Rhomboid.isFace_iff]
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · have haA : a ∈ A := haIn'_A ha
      have hlt : dist a S.center < S.radius := (Finset.mem_filter.mp ha).2
      by_contra haNotIn
      by_cases haOn : a ∈ ρ.aOn
      · linarith [hOn a haOn]
      · linarith [hOut a haA haNotIn haOn]
    · have hle : dist a S.center ≤ S.radius :=
        (Finset.mem_union.mp ha).elim (hIn a) (fun h ↦ (hOn a h).le)
      have haA : a ∈ A := (Finset.mem_union.mp ha).elim (fun h ↦ ρ.aIn_subset h)
        (fun h ↦ ρ.aOn_subset h)
      have hmemBall : a ∈ hfin.toFinset :=
        hfin.mem_toFinset.mpr ⟨haA, by rw [Metric.mem_closedBall]; exact hle⟩
      rcases lt_or_eq_of_le hle with hlt | hEq
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmemBall, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmemBall, hEq⟩)
  have hrad_eq : sqRadiusFun A ρ' = sqRadiusFun A ρ := by
    apply le_antisymm _ (Rhomboid.sqRadiusFun_le_of_isFace hface)
    obtain ⟨S', hS'⟩ := exists_isSmallestConstrainedSphere ρ'
    rw [(lem_rhomboid_radius hS').1, (lem_rhomboid_radius hS).1]
    have hS_con' : IsConstrainedSphere A ρ'.aIn ρ'.aOn S := by
      obtain ⟨hr0, hspec⟩ := isRealizingSphere_iff.mp hreal'
      rw [isConstrainedSphere_iff]
      refine ⟨hr0, fun a ha ↦ ((hspec a (haIn'_A ha)).1.mpr ha).le,
        fun a ha ↦ (hspec a (haOn'_A ha)).2.mpr ha, fun a haA ha1 ha2 ↦ ?_⟩
      by_contra hlt; rw [not_le] at hlt
      exact ha1 ((hspec a haA).1.mp hlt)
    have hle : S'.radius ≤ S.radius := (isSmallestConstrainedSphere_iff.mp hS').2 S hS_con'
    exact pow_le_pow_left₀ (isConstrainedSphere_iff.mp (isSmallestConstrainedSphere_iff.mp hS').1).1
      hle 2
  have hEq : ρ' = ρ := (isRadiusUpperBound_iff.mp hub) ρ' hface hrad_eq
  have hInEq : aIn' = ρ.aIn := congrArg Rhomboid.aIn hEq
  have hOnEq : aOn' = ρ.aOn := congrArg Rhomboid.aOn hEq
  rwa [← hInEq, ← hOnEq]

/-- Pythagoras identity for circumspheres: if `B` is nonempty and affinely independent with
circumsphere `S_B = circumsphereOfFinset B` and `x ∈ ℝ^d` is equidistant from all points of `B`
at distance `r ≥ 0`, then `r² = ‖x - S_B.center‖² + S_B.radius²`. -/
theorem dist_sq_eq_norm_sq_add_circumradius_sq {B : Finset (EuclideanSpace ℝ (Fin d))}
    (hBne : B.Nonempty) (hBind : AffineIndependent ℝ ((↑) : B → EuclideanSpace ℝ (Fin d)))
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : ∀ b ∈ B, dist b x = r) :
    r ^ 2 = ‖x - (circumsphereOfFinset B hBne hBind).center‖ ^ 2 +
      (circumsphereOfFinset B hBne hBind).radius ^ 2 := by
  let S_B := circumsphereOfFinset B hBne hBind
  obtain ⟨c_mem, hsub⟩ := circumsphereOfFinset_spec hBne hBind
  have ⟨b₀, hb₀⟩ := hBne
  have horth_diff : ∀ b ∈ B, ⟪x - S_B.center, b - b₀⟫ = 0 := by
    intro b hb
    have hx1 : ‖x - b‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm, dist_comm, hr b hb]
    have hx0 : ‖x - b₀‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm, dist_comm, hr b₀ hb₀]
    have hc1 : ‖S_B.center - b‖ ^ 2 = S_B.radius ^ 2 := by
      rw [← dist_eq_norm, dist_comm, dist_circumsphereOfFinset hBne hBind hb]
    have hc0 : ‖S_B.center - b₀‖ ^ 2 = S_B.radius ^ 2 := by
      rw [← dist_eq_norm, dist_comm, dist_circumsphereOfFinset hBne hBind hb₀]
    have h1 : ‖x - b‖ ^ 2 - ‖x - b₀‖ ^ 2 = -2 * ⟪x, b - b₀⟫ + (‖b‖ ^ 2 - ‖b₀‖ ^ 2) := by
      rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]; ring
    have h2 : ‖S_B.center - b‖ ^ 2 - ‖S_B.center - b₀‖ ^ 2 =
        -2 * ⟪S_B.center, b - b₀⟫ + (‖b‖ ^ 2 - ‖b₀‖ ^ 2) := by
      rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]; ring
    rw [inner_sub_left]; linarith
  have horth_span : ∀ v : EuclideanSpace ℝ (Fin d),
      v ∈ vectorSpan ℝ (B : Set (EuclideanSpace ℝ (Fin d))) → ⟪x - S_B.center, v⟫ = 0 := by
    intro v hv
    rw [vectorSpan_eq_span_vsub_set_right ℝ (Finset.mem_coe.mpr hb₀)] at hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨b, hb, rfl⟩
      exact horth_diff b (Finset.mem_coe.mp hb)
    · exact inner_zero_right _
    · intro u w _ _ hu hw; rw [inner_add_right, hu, hw, add_zero]
    · intro α u _ hu; rw [real_inner_smul_right, hu, mul_zero]
  have hv_mem : S_B.center - b₀ ∈ vectorSpan ℝ (B : Set (EuclideanSpace ℝ (Fin d))) := by
    have hmem : b₀ ∈ affineSpan ℝ (B : Set (EuclideanSpace ℝ (Fin d))) :=
      subset_affineSpan ℝ (B : Set (EuclideanSpace ℝ (Fin d))) (Finset.mem_coe.mpr hb₀)
    rw [← direction_affineSpan ℝ (B : Set (EuclideanSpace ℝ (Fin d)))]
    exact AffineSubspace.vsub_mem_direction c_mem hmem
  have horth : ⟪x - S_B.center, S_B.center - b₀⟫ = 0 := horth_span _ hv_mem
  have hsum : x - b₀ = (x - S_B.center) + (S_B.center - b₀) := by abel
  have hrb₀ : r ^ 2 = ‖x - b₀‖ ^ 2 := by rw [← dist_eq_norm, dist_comm, hr b₀ hb₀]
  have hRB : S_B.radius ^ 2 = ‖S_B.center - b₀‖ ^ 2 := by
    rw [← dist_eq_norm, dist_comm, dist_circumsphereOfFinset hBne hBind hb₀]
  rw [hrb₀, hsum, norm_add_sq_real, horth, hRB]
  ring

/-- If `ρ ∈ Rho(A)` is an upper bound of a radius interval with `ρ.aIn.Nonempty ∨ ρ.aOn.Nonempty`
in a locally finite set `A` in general position, then `ρ.aOn` is nonempty and `S_min(ρ)` equals
the circumsphere `circumsphereOfFinset ρ.aOn` (`main.tex:1163-1165`). -/
theorem minSphere_eq_circumsphere_of_isRadiusUpperBound {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsLocallyFinite A) (hgp : InGeneralPosition A)
    {ρ : Rhomboid A} (hne : ρ.aIn.Nonempty ∨ ρ.aOn.Nonempty)
    (hub : IsRadiusUpperBound A ρ)
    {S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d))}
    (hS : IsSmallestConstrainedSphere A ρ.aIn ρ.aOn S) :
    ∃ (hOnNe : ρ.aOn.Nonempty)
      (hOnInd : AffineIndependent ℝ ((↑) : ρ.aOn → EuclideanSpace ℝ (Fin d))),
      S = circumsphereOfFinset ρ.aOn hOnNe hOnInd := by
  have hreal : IsRealizingSphere A ρ.aIn ρ.aOn S :=
    isRealizingSphere_of_isRadiusUpperBound hA hub hS
  have hp : (S.center, ‖S.center‖ ^ 2 - S.radius ^ 2) ∈ arrOpenCell A ρ.aIn ρ.aOn :=
    arrOpenCell_of_isRealizingSphere ρ.aIn_subset ρ.aOn_subset hreal
  have hSmin := isSmallestConstrainedSphere_iff.mp hS
  have hr_nonneg : 0 ≤ S.radius := (isConstrainedSphere_iff.mp hSmin.1).1
  -- First prove `ρ.aOn.Nonempty`: a nonempty vertex `(aIn, ∅)` cannot be an upper bound!
  have hOnNe : ρ.aOn.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hInNe : ρ.aIn.Nonempty := hne.resolve_right fun h ↦ by
      rw [hemp] at h; exact Finset.not_nonempty_empty h
    obtain ⟨a₀, ha₀⟩ := hInNe
    have hr_pos : 0 < S.radius := by
      have hlt := (isRealizingSphere_iff.mp hreal).2 a₀ (ρ.aIn_subset ha₀) |>.1.mpr ha₀
      linarith [dist_nonneg (x := a₀) (y := S.center)]
    obtain ⟨ε₀, hε₀, hpres⟩ := exists_pos_preserve_arrOpenCell_strict hA hp (v := (0, 1))
    let ε : ℝ := min ε₀ (S.radius ^ 2 / 2)
    have hε_pos : 0 < ε := lt_min hε₀ (by positivity)
    have hpr := hpres ε hε_pos (min_le_left _ _)
    have hp' : (S.center, ‖S.center‖ ^ 2 - S.radius ^ 2 + ε) ∈ arrCell A ρ.aIn ρ.aOn := by
      rw [mem_arrCell_iff]
      refine ⟨fun a ha ↦ ?_, fun a ha ↦ absurd (hemp ▸ ha) (Finset.notMem_empty a),
        fun a haA ha1 ha2 ↦ ?_⟩
      · have h1 := hpr.1 a ha
        simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero,
          smul_eq_mul, mul_one] at h1
        exact h1.le
      · have h1 := hpr.2 a haA ha1 ha2
        simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero,
          smul_eq_mul, mul_one] at h1
        exact h1.le
    have hnonneg' : 0 ≤ ‖S.center‖ ^ 2 - (‖S.center‖ ^ 2 - S.radius ^ 2 + ε) := by
      have hle : ε ≤ S.radius ^ 2 / 2 := min_le_right _ _
      linarith
    have hS' := isConstrainedSphere_of_arrCell hp' hnonneg'
    have hmin := hSmin.2 _ hS'
    have hsq := pow_le_pow_left₀ hr_nonneg hmin 2
    rw [Real.sq_sqrt hnonneg'] at hsq
    linarith
  have hOnInd : AffineIndependent ℝ ((↑) : ρ.aOn → EuclideanSpace ℝ (Fin d)) :=
    hgp.affineIndependent ρ.aOn_subset (by rw [← Rhomboid.dim_eq]; exact ρ.dim_le_add_one hgp)
  refine ⟨hOnNe, hOnInd, ?_⟩
  -- Move slightly from `p` toward `p_B = (c_B, ‖c_B‖² - R_B²)` inside `arrOpenCell A ρ.aIn ρ.aOn`
  let S_B := circumsphereOfFinset ρ.aOn hOnNe hOnInd
  let p : EuclideanSpace ℝ (Fin d) × ℝ := (S.center, ‖S.center‖ ^ 2 - S.radius ^ 2)
  let p_B : EuclideanSpace ℝ (Fin d) × ℝ := (S_B.center, ‖S_B.center‖ ^ 2 - S_B.radius ^ 2)
  have hp_open := mem_arrOpenCell_iff.mp hp
  have hpB_on : ∀ a ∈ ρ.aOn, p_B.2 = tangentAffine a p_B.1 := fun a ha ↦ by
    dsimp only [p_B]
    rw [tangentAffine_eq_norm_sq_sub_dist_sq, dist_comm, dist_circumsphereOfFinset hOnNe hOnInd ha]
  obtain ⟨ε₀, hε₀, hpres⟩ := exists_pos_preserve_arrOpenCell_strict hA hp (v := p_B - p)
  let ε : ℝ := min ε₀ 1
  have hε_pos : 0 < ε := lt_min hε₀ one_pos
  have hε_le1 : ε ≤ 1 := min_le_right _ _
  have hpr := hpres ε hε_pos (min_le_left _ _)
  let p' : EuclideanSpace ℝ (Fin d) × ℝ := p + ε • (p_B - p)
  have hp'_cell : p' ∈ arrCell A ρ.aIn ρ.aOn := by
    rw [mem_arrCell_iff]
    refine ⟨fun a ha ↦ (hpr.1 a ha).le, fun a ha ↦ ?_, fun a haA ha1 ha2 ↦ (hpr.2 a haA ha1 ha2).le⟩
    have h1 := hp_open.2.1 a ha
    have h2 := hpB_on a ha
    dsimp only [p', p]
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, Prod.fst_add, Prod.smul_fst,
      Prod.fst_sub, smul_eq_mul, tangentAffine_apply, inner_add_left, real_inner_smul_left,
      inner_sub_left]
    simp only [tangentAffine_apply] at h1 h2
    nlinarith
  have hnonneg' : 0 ≤ ‖p'.1‖ ^ 2 - p'.2 := by
    obtain ⟨a₀, ha₀⟩ := hOnNe
    have hEq := (mem_arrCell_iff.mp hp'_cell).2.1 a₀ ha₀
    rw [tangentAffine_eq_norm_sq_sub_dist_sq] at hEq
    nlinarith [dist_nonneg (x := p'.1) (y := a₀)]
  have hS' : IsConstrainedSphere A ρ.aIn ρ.aOn ⟨p'.1, Real.sqrt (‖p'.1‖ ^ 2 - p'.2)⟩ :=
    isConstrainedSphere_of_arrCell hp'_cell hnonneg'
  have hmin : S.radius ≤ Real.sqrt (‖p'.1‖ ^ 2 - p'.2) := hSmin.2 _ hS'
  have hsq_le : S.radius ^ 2 ≤ ‖p'.1‖ ^ 2 - p'.2 := by
    have := pow_le_pow_left₀ hr_nonneg hmin 2
    rwa [Real.sq_sqrt hnonneg'] at this
  have hpyth : S.radius ^ 2 = ‖S.center - S_B.center‖ ^ 2 + S_B.radius ^ 2 :=
    dist_sq_eq_norm_sq_add_circumradius_sq hOnNe hOnInd
      (fun a ha ↦ (isConstrainedSphere_iff.mp hSmin.1).2.2.1 a ha)
  have hid : ‖p'.1‖ ^ 2 - p'.2 =
      (1 - ε) * S.radius ^ 2 + ε * S_B.radius ^ 2 - ε * (1 - ε) * ‖S.center - S_B.center‖ ^ 2 := by
    have hp1_eq : p'.1 = (1 - ε) • S.center + ε • S_B.center := by
      dsimp only [p', p, p_B]; simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub]; module
    have hp2_eq : p'.2 = (1 - ε) * (‖S.center‖ ^ 2 - S.radius ^ 2) +
        ε * (‖S_B.center‖ ^ 2 - S_B.radius ^ 2) := by
      dsimp only [p', p, p_B]; simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      ring
    rw [hp1_eq, hp2_eq, norm_add_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr hε_le1), Real.norm_of_nonneg hε_pos.le,
      real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
    ring
  have hdiff_le : ε * (2 - ε) * ‖S.center - S_B.center‖ ^ 2 ≤ 0 := by nlinarith
  have hpos_coeff : 0 < ε * (2 - ε) := mul_pos hε_pos (by linarith)
  have hnorm0 : ‖S.center - S_B.center‖ = 0 := by
    have : ‖S.center - S_B.center‖ ^ 2 ≤ 0 := by nlinarith
    nlinarith [norm_nonneg (S.center - S_B.center)]
  have hc_eq : S.center = S_B.center := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hr_eq : S.radius = S_B.radius := by
    rw [hc_eq, sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at hpyth
    nlinarith [hr_nonneg, circumsphereOfFinset_radius_nonneg hOnNe hOnInd]
  cases S; cases S_B
  simp only at hc_eq hr_eq
  subst hc_eq; subst hr_eq; rfl

/-- **Unlabeled Interval-Vertex Lemma (`main.tex:1145-1172`)**:
Let `ρ ∈ Rho(A)` be an upper bound of a radius interval (`ρ.aIn.Nonempty ∨ ρ.aOn.Nonempty`) in a
locally finite set `A ⊆ ℝ^d` (`d ≥ 1`) in general position, with `S = circumsphere(A_on(ρ))`.
If `A_I ⊆ A_on(ρ)` is such that the smallest sphere enclosing `A_I` and excluding `A_on(ρ) \ A_I`
equals `S`, then the vertex `v = (A_in(ρ) ∪ A_I, ∅)` belongs to `Rho(A)` as a face of `ρ`, and
every rhomboid `τ` in the interval `[v, ρ]` (`v.IsFace τ ∧ τ.IsFace ρ`) has the same smallest
constrained sphere `S` and squared radius `sqRadiusFun A τ = sqRadiusFun A ρ`. -/
theorem lem_interval_vertex {A : Set (EuclideanSpace ℝ (Fin d))} (hd : 1 ≤ d)
    (hA : IsLocallyFinite A) (hgp : InGeneralPosition A)
    {ρ : Rhomboid A} (hne : ρ.aIn.Nonempty ∨ ρ.aOn.Nonempty)
    (hub : IsRadiusUpperBound A ρ)
    {hOnNe : ρ.aOn.Nonempty}
    {hOnInd : AffineIndependent ℝ ((↑) : ρ.aOn → EuclideanSpace ℝ (Fin d))}
    {A_I : Finset (EuclideanSpace ℝ (Fin d))} (hAI : A_I ⊆ ρ.aOn)
    (hSmallOn : IsSmallestConstrainedSphere (ρ.aOn : Set _) A_I ∅
      (circumsphereOfFinset ρ.aOn hOnNe hOnInd)) :
    ∃ v : Rhomboid A,
      v.aIn = ρ.aIn ∪ A_I ∧ v.aOn = ∅ ∧ v.IsFace ρ ∧
      (∀ τ : Rhomboid A, v.IsFace τ → τ.IsFace ρ →
        IsSmallestConstrainedSphere A τ.aIn τ.aOn (circumsphereOfFinset ρ.aOn hOnNe hOnInd) ∧
        sqRadiusFun A τ = sqRadiusFun A ρ) := by
  obtain ⟨S, hSmin⟩ := exists_isSmallestConstrainedSphere ρ
  obtain ⟨hOnNe', hOnInd', hSeq⟩ :=
    minSphere_eq_circumsphere_of_isRadiusUpperBound hA hgp hne hub hSmin
  let S_B := circumsphereOfFinset ρ.aOn hOnNe hOnInd
  have hS_eq_SB : S = S_B := hSeq
  rw [hS_eq_SB] at hSmin
  obtain ⟨v, hvIn, hvOn, hvFace⟩ :=
    ρ.exists_face_of_partition hd hA hgp hAI (Finset.empty_subset _) (Finset.disjoint_empty_right _)
  have hSB_con_v : IsConstrainedSphere A v.aIn v.aOn S_B := by
    have hsub := Rhomboid.isFace_iff_arrCell_subset.mp hvFace
    have hSB_con_ρ := (isSmallestConstrainedSphere_iff.mp hSmin).1
    have hp := hsub (arrCell_of_isConstrainedSphere hSB_con_ρ)
    have hr := circumsphereOfFinset_radius_nonneg hOnNe hOnInd
    have hnonneg : 0 ≤ ‖S_B.center‖ ^ 2 - (‖S_B.center‖ ^ 2 - S_B.radius ^ 2) := by
      linarith [sq_nonneg S_B.radius]
    have hcon := isConstrainedSphere_of_arrCell hp hnonneg
    have hrad : Real.sqrt (‖S_B.center‖ ^ 2 - (‖S_B.center‖ ^ 2 - S_B.radius ^ 2)) =
      S_B.radius := by
      rw [sub_sub_cancel, Real.sqrt_sq hr]
    rwa [hrad] at hcon
  have hSB_min_v : IsSmallestConstrainedSphere A v.aIn v.aOn S_B := by
    rw [isSmallestConstrainedSphere_iff]
    refine ⟨hSB_con_v, fun S' hS' ↦ ?_⟩
    have hS'c := isConstrainedSphere_iff.mp hS'
    have hS'_on : IsConstrainedSphere (ρ.aOn : Set _) A_I ∅ S' := by
      rw [isConstrainedSphere_iff]
      refine ⟨hS'c.1, fun a ha ↦ hS'c.2.1 a (hvIn ▸ Finset.mem_union_right _ ha),
        fun _ h ↦ absurd h (Finset.notMem_empty _), fun a haOn haNotAI _ ↦ ?_⟩
      have haOn' : a ∈ ρ.aOn := Finset.mem_coe.mp haOn
      have haNotVIn : a ∉ v.aIn := by
        rw [hvIn, Finset.mem_union]
        rintro (hIn | hAI')
        · exact Finset.disjoint_right.mp ρ.disjoint_in_on haOn' hIn
        · exact haNotAI hAI'
      exact hS'c.2.2.2 a (ρ.aOn_subset haOn') haNotVIn (hvOn ▸ Finset.notMem_empty a)
    exact (isSmallestConstrainedSphere_iff.mp hSmallOn).2 S' hS'_on
  refine ⟨v, hvIn, hvOn, hvFace, fun τ hvτ hτρ ↦ ?_⟩
  have hSB_con_τ : IsConstrainedSphere A τ.aIn τ.aOn S_B := by
    have hsub := Rhomboid.isFace_iff_arrCell_subset.mp hτρ
    have hSB_con_ρ := (isSmallestConstrainedSphere_iff.mp hSmin).1
    have hp := hsub (arrCell_of_isConstrainedSphere hSB_con_ρ)
    have hr := circumsphereOfFinset_radius_nonneg hOnNe hOnInd
    have hnonneg : 0 ≤ ‖S_B.center‖ ^ 2 - (‖S_B.center‖ ^ 2 - S_B.radius ^ 2) := by
      linarith [sq_nonneg S_B.radius]
    have hcon := isConstrainedSphere_of_arrCell hp hnonneg
    have hrad : Real.sqrt (‖S_B.center‖ ^ 2 - (‖S_B.center‖ ^ 2 - S_B.radius ^ 2)) =
      S_B.radius := by
      rw [sub_sub_cancel, Real.sqrt_sq hr]
    rwa [hrad] at hcon
  have hSB_min_τ : IsSmallestConstrainedSphere A τ.aIn τ.aOn S_B := by
    rw [isSmallestConstrainedSphere_iff]
    refine ⟨hSB_con_τ, fun S' hS' ↦ ?_⟩
    have hsub := Rhomboid.isFace_iff_arrCell_subset.mp hvτ
    have hp := hsub (arrCell_of_isConstrainedSphere hS')
    have hr' := (isConstrainedSphere_iff.mp hS').1
    have hnonneg : 0 ≤ ‖S'.center‖ ^ 2 - (‖S'.center‖ ^ 2 - S'.radius ^ 2) := by
      linarith [sq_nonneg S'.radius]
    have hcon := isConstrainedSphere_of_arrCell hp hnonneg
    have hrad : Real.sqrt (‖S'.center‖ ^ 2 - (‖S'.center‖ ^ 2 - S'.radius ^ 2)) = S'.radius := by
      rw [sub_sub_cancel, Real.sqrt_sq hr']
    rw [hrad] at hcon
    exact (isSmallestConstrainedSphere_iff.mp hSB_min_v).2 S' hcon
  exact ⟨hSB_min_τ, by rw [(lem_rhomboid_radius hSB_min_τ).1, (lem_rhomboid_radius hSmin).1]⟩

end IntervalVertexLemma

end Papers.arxiv_2011_03617
