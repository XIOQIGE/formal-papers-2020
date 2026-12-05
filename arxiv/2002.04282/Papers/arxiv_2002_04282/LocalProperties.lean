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

public import Papers.arxiv_2002_04282.MixedDecomposition
public import Papers.arxiv_2002_04282.RationalStrata

/-!
# Local Properties of $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-Definable Relations

Extension of the local cone decomposition, finiteness of $\sim_X$-index and strata subspaces,
countability and rationality of singular points, rational bases of strata subspaces, and the
uniform small-shift characterization of singular points to arbitrary
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relations $X \subseteq \mathbb{R}^n$ for
Alexis Bès and Christian Choffrut, *"Theories of real addition with and without a predicate for
integers"* (`arXiv:2002.04282v1`), under standard Lean axioms.

## Main declarations

- `IsSmallDefinable.finite_sameNeighborhoodQuotient`,
  `IsLargeDefinable.exists_finite_localNeighborhoods`,
  `IsLargeDefinable.finite_neighborhoodClasses`,
  `IsLargeDefinable.finite_sameNeighborhoodQuotient`,
  `IsLargeDefinable.finite_range_strataSubspace`,
  `IsLargeDefinable.exists_finite_cones_for_classes`: Corollary 4.4 (`\label{cor:finite-tilda-Ss}`)
  quotient finiteness and Corollary 4.5 (`\label{cor:Ls-cones}`).
- `IsLargeDefinable.countable_singularPoints`, `IsLargeDefinable.rat_of_mem_singularPoints`:
  Proposition 4.6 (`\label{pr:finitely-many-singular-points}`) for
  $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable sets.
- `IsLargeDefinable.exists_rat_basis_strataSubspace`: Proposition 4.7 (`\label{pr:rational-basis}`)
  for $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable sets.
- `IsLargeDefinable.isSingularPoint_iff_isUniformSmallShiftSingular`: Lemma 4.9
  (`\label{le:equivalence-to-singularity}`) for
  $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable sets.
- `IsLargeDefinable.exists_finset_neighborhoodClasses_eq_biUnion`: every
  $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable set $X \subseteq \mathbb{R}^n$ is the
  union of a finite collection of $\sim_X$-equivalence classes.

## Source correspondence

- Section 4 (`\label{sec:local-properties}`): Corollary `\label{cor:finite-tilda-Ss}(1)`,
  Corollary `\label{cor:Ls-cones}`, Proposition `\label{pr:finitely-many-singular-points}`,
  Proposition `\label{pr:rational-basis}`, and Lemma `\label{le:equivalence-to-singularity}`.
-/

public section

namespace Papers.arxiv_2002_04282

open Set

/-! ### Quotient Finiteness and Corollary 4.5 (`\label{cor:Ls-cones}`) -/

private lemma finite_quotient_of_finite_neighborhoodClasses {n : ℕ} {X : Set (Fin n → ℝ)}
    (hfin : {E : Set (Fin n → ℝ) | IsNeighborhoodClass X E}.Finite) :
    Finite (Quotient (sameNeighborhoodSetoid X)) := by
  have : Finite {E : Set (Fin n → ℝ) | IsNeighborhoodClass X E} := hfin.to_subtype
  let toClass : Quotient (sameNeighborhoodSetoid X) →
      {E : Set (Fin n → ℝ) | IsNeighborhoodClass X E} :=
    Quotient.lift
      (fun x ↦ ⟨neighborhoodClass X x, isNeighborhoodClass_neighborhoodClass X x⟩)
      (fun x y hxy ↦ Subtype.ext (neighborhoodClass_eq_iff.mpr (sameNeighborhoodSetoid_r.mp hxy)))
  have hinj : Function.Injective toClass := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun x y hxy ↦ ?_) hq
    exact Quotient.sound
      (sameNeighborhoodSetoid_r.mpr (neighborhoodClass_eq_iff.mp (Subtype.ext_iff.mp hxy)))
  exact Finite.of_injective toClass hinj

/-- Corollary 4.4(1) (`\label{cor:finite-tilda-Ss}`): for every
$\langle \mathbb{R}, +, <, 1 \rangle$-definable relation $X \subseteq \mathbb{R}^n$, the quotient
of $\mathbb{R}^n$ by $\sim_X$ is finite. -/
theorem IsSmallDefinable.finite_sameNeighborhoodQuotient {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsSmallDefinable X) :
    Finite (Quotient (sameNeighborhoodSetoid X)) :=
  finite_quotient_of_finite_neighborhoodClasses hX.finite_neighborhoodClasses

/-- Extension of Proposition 4.3 (`\label{pr:neighborhood-1}`) to
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relations via Lemma 2.5
(`\label{le:Ss-Ls-neighborhoods}`): there exists a finite family $\Theta$ of unions of homogeneous
rational origin cones describing all local neighborhoods of $X$. -/
theorem IsLargeDefinable.exists_finite_localNeighborhoods {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsLargeDefinable X) :
    ∃ (m : ℕ) (Θ : Fin m → Set (Fin n → ℝ)),
      (∀ j, IsOriginConeUnion (Θ j)) ∧
      ∀ ξ : Fin n → ℝ, ∃ j : Fin m, ∃ s > 0,
        ∀ t : Fin n → ℝ, ‖t‖ < s → (t ∈ Θ j ↔ ξ + t ∈ X) := by
  rcases hX.exists_smallDefinable_local_translation with ⟨Y, hY, htrans⟩
  rcases hY.exists_finite_localNeighborhoods with ⟨m, Θ, hΘ, hY_loc⟩
  refine ⟨m, Θ, hΘ, fun ξ ↦ ?_⟩
  rcases htrans ξ with ⟨y, r, hr, _, hmem⟩
  rcases hY_loc y with ⟨j, s, hs, hj⟩
  refine ⟨j, min r s, lt_min hr hs, fun t ht ↦ ?_⟩
  have ht_r : ‖t‖ < r := lt_of_lt_of_le ht (min_le_left _ _)
  have ht_s : ‖t‖ < s := lt_of_lt_of_le ht (min_le_right _ _)
  exact (hj t ht_s).trans (hmem t ht_r).symm

/-- Corollary 4.5(1) (`\label{cor:Ls-cones}`): for every
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation $X \subseteq \mathbb{R}^n$, the
collection of $\sim_X$-equivalence classes `{E | IsNeighborhoodClass X E}` is finite. -/
theorem IsLargeDefinable.finite_neighborhoodClasses {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsLargeDefinable X) :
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

/-- Corollary 4.5(1) (`\label{cor:Ls-cones}`): for every
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation $X \subseteq \mathbb{R}^n$, the
quotient of $\mathbb{R}^n$ by $\sim_X$ has finite index. -/
theorem IsLargeDefinable.finite_sameNeighborhoodQuotient {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsLargeDefinable X) :
    Finite (Quotient (sameNeighborhoodSetoid X)) :=
  finite_quotient_of_finite_neighborhoodClasses hX.finite_neighborhoodClasses

/-- Corollary 4.5(2) (`\label{cor:Ls-cones}`): for every
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation $X \subseteq \mathbb{R}^n$, the
set of distinct subspaces $\mathrm{Str}_X(x)$ as $x$ ranges over $\mathbb{R}^n$ is finite. -/
theorem IsLargeDefinable.finite_range_strataSubspace {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsLargeDefinable X) :
    (Set.range (strataSubspace X)).Finite := by
  refine (hX.finite_neighborhoodClasses.image (classStrataSubspace X)).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨neighborhoodClass X x, isNeighborhoodClass_neighborhoodClass X x,
    classStrataSubspace_neighborhoodClass X x⟩

/-- Corollary 4.5(3) (`\label{cor:Ls-cones}`): for every
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation $X \subseteq \mathbb{R}^n$, there
exists a fixed finite collection $\mathcal{C}$ of homogeneous rational origin cones such that each
$\sim_X$-class $E$ is locally described around every $x \in E$ by the union of a subcollection
$\mathcal{C}' \subseteq \mathcal{C}$. -/
theorem IsLargeDefinable.exists_finite_cones_for_classes {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsLargeDefinable X) :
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
      rw [hΘ_eq j₀]; ext t; simp [conesOf]
    refine ⟨conesOf j₀, hsub, fun x hx ↦ ?_⟩
    rcases sameNeighborhood_iff.mp (mem_neighborhoodClass_iff.mp hx) with ⟨r₁, hr₁, hx₀x⟩
    refine ⟨min r₁ s₀, lt_min hr₁ hs₀, fun t ht ↦ ?_⟩
    rw [hunion]
    have h1 := (hx₀x t (lt_of_lt_of_le ht (min_le_left _ _))).symm
    have h2 := (hj₀ t (lt_of_lt_of_le ht (min_le_right _ _))).symm
    exact h1.trans h2

/-- Every $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation
$X \subseteq \mathbb{R}^n$ is the union of a finite collection of $\sim_X$-equivalence classes. -/
theorem IsLargeDefinable.exists_finset_neighborhoodClasses_eq_biUnion {n : ℕ}
    {X : Set (Fin n → ℝ)} (hX : IsLargeDefinable X) :
    ∃ ℰ : Finset (Set (Fin n → ℝ)),
      (∀ E ∈ ℰ, IsNeighborhoodClass X E ∧ E ⊆ X) ∧ X = ⋃ E ∈ ℰ, E := by
  classical
  have hfin : {E : Set (Fin n → ℝ) | IsNeighborhoodClass X E ∧ E ⊆ X}.Finite :=
    hX.finite_neighborhoodClasses.subset fun _ h ↦ h.1
  refine ⟨hfin.toFinset, fun E hE ↦ hfin.mem_toFinset.mp hE, ?_⟩
  ext x
  simp only [Set.mem_iUnion, hfin.mem_toFinset]
  constructor
  · intro hx
    refine ⟨neighborhoodClass X x, ⟨isNeighborhoodClass_neighborhoodClass X x, ?_⟩,
      self_mem_neighborhoodClass X x⟩
    intro y hy
    exact (mem_neighborhoodClass_iff.mp hy).mem_iff.mp hx
  · rintro ⟨E, ⟨_, hEX⟩, hxE⟩
    exact hEX hxE

/-! ### Proposition 4.6, Proposition 4.7, and Lemma 4.9 for `IsLargeDefinable` -/

private lemma strataSubspace_eq_of_local_eq {n : ℕ} {X Y : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hloc : ∀ t : Fin n → ℝ, ‖t‖ < r₀ → (x + t ∈ X ↔ x + t ∈ Y)) :
    strataSubspace X x = strataSubspace Y x := by
  have h0 : strataSubspace X x = strataSubspace {t | x + t ∈ X} 0 :=
    strataSubspace_eq_strataSubspace_zero_of_local_eq hr₀ fun _ _ ↦ Iff.rfl
  have h1 : strataSubspace Y x = strataSubspace {t | x + t ∈ X} 0 :=
    strataSubspace_eq_strataSubspace_zero_of_local_eq hr₀ fun t ht ↦ (hloc t ht).symm
  exact h0.trans h1.symm

/-- Proposition 4.6 (`\label{pr:finitely-many-singular-points}`, rationality in
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$): every singular point of an
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation $X \subseteq \mathbb{R}^n$ has
rational coordinates. -/
theorem IsLargeDefinable.rat_of_mem_singularPoints {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsLargeDefinable X) {x : Fin n → ℝ} (hx : x ∈ singularPoints X) :
    ∃ q : Fin n → ℚ, x = fun i ↦ (q i : ℝ) := by
  let a : Fin n → ℤ := fun i ↦ ⌊x i⌋
  let box := ratClosedBox (fun i ↦ (a i - 1 : ℚ)) (fun i ↦ (a i + 2 : ℚ))
  have hY : IsSmallDefinable (X ∩ box) := hX.inter_ratClosedBox_isSmallDefinable _ _
  have hloc : ∀ t : Fin n → ℝ, ‖t‖ < (1 / 2 : ℝ) → (x + t ∈ X ↔ x + t ∈ X ∩ box) := by
    intro t ht
    have hx_in : x + t ∈ box := by
      rw [mem_ratClosedBox_iff]
      intro i
      have hti : |t i| < (1 / 2 : ℝ) := lt_of_le_of_lt (norm_le_pi_norm t i) ht
      rw [abs_lt] at hti
      have hfl₁ : (a i : ℝ) ≤ x i := Int.floor_le (x i)
      have hfl₂ : x i < (a i : ℝ) + 1 := Int.lt_floor_add_one (x i)
      simp only [Pi.add_apply]; push_cast
      exact ⟨by linarith, by linarith⟩
    exact ⟨fun h ↦ ⟨h, hx_in⟩, fun h ↦ h.1⟩
  have hsing : x ∈ singularPoints (X ∩ box) := by
    rw [mem_singularPoints_iff, isSingularPoint_iff,
      ← strataSubspace_eq_of_local_eq (by norm_num : (0 : ℝ) < 1 / 2) hloc]
    exact isSingularPoint_iff.mp (mem_singularPoints_iff.mp hx)
  exact hY.rat_of_mem_singularPoints hsing

/-- Proposition 4.6 (`\label{pr:finitely-many-singular-points}`, countability in
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$): every
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation $X \subseteq \mathbb{R}^n$ has at
most countably many singular points. -/
theorem IsLargeDefinable.countable_singularPoints {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsLargeDefinable X) :
    (singularPoints X).Countable := by
  let Y (a : Fin n → ℤ) : Set (Fin n → ℝ) :=
    X ∩ ratClosedBox (fun i ↦ (a i - 1 : ℚ)) (fun i ↦ (a i + 2 : ℚ))
  have hfin : ∀ a : Fin n → ℤ, (singularPoints (Y a)).Finite :=
    fun a ↦ (hX.inter_ratClosedBox_isSmallDefinable _ _).finite_singularPoints
  have hsub : singularPoints X ⊆ ⋃ a : Fin n → ℤ, singularPoints (Y a) := by
    intro x hx
    let a : Fin n → ℤ := fun i ↦ ⌊x i⌋
    refine Set.mem_iUnion.mpr ⟨a, ?_⟩
    have hloc : ∀ t : Fin n → ℝ, ‖t‖ < (1 / 2 : ℝ) → (x + t ∈ X ↔ x + t ∈ Y a) := by
      intro t ht
      have hx_in : x + t ∈ ratClosedBox (fun i ↦ (a i - 1 : ℚ)) (fun i ↦ (a i + 2 : ℚ)) := by
        rw [mem_ratClosedBox_iff]
        intro i
        have hti : |t i| < (1 / 2 : ℝ) := lt_of_le_of_lt (norm_le_pi_norm t i) ht
        rw [abs_lt] at hti
        have hfl₁ : (a i : ℝ) ≤ x i := Int.floor_le (x i)
        have hfl₂ : x i < (a i : ℝ) + 1 := Int.lt_floor_add_one (x i)
        simp only [Pi.add_apply]; push_cast
        exact ⟨by linarith, by linarith⟩
      exact ⟨fun h ↦ ⟨h, hx_in⟩, fun h ↦ h.1⟩
    rw [mem_singularPoints_iff, isSingularPoint_iff,
      ← strataSubspace_eq_of_local_eq (by norm_num : (0 : ℝ) < 1 / 2) hloc]
    exact isSingularPoint_iff.mp (mem_singularPoints_iff.mp hx)
  exact (Set.countable_iUnion fun a ↦ (hfin a).countable).mono hsub

/-- Proposition 4.7 (`\label{pr:rational-basis}`): for every
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation $X \subseteq \mathbb{R}^n$ and
every $\xi \in \mathbb{R}^n$, there exists a linearly independent family of vectors in
$\mathbb{Q}^n$ generating $\mathrm{Str}_X(\xi)$. -/
theorem IsLargeDefinable.exists_rat_basis_strataSubspace {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsLargeDefinable X) (ξ : Fin n → ℝ) :
    ∃ (k : ℕ) (b : Fin k → Fin n → ℚ),
      LinearIndependent ℝ (fun j i ↦ (b j i : ℝ)) ∧
      Submodule.span ℝ (Set.range fun j i ↦ (b j i : ℝ)) = strataSubspace X ξ := by
  rcases hX.exists_finite_localNeighborhoods with ⟨m, Θ, hΘ, hloc⟩
  rcases hloc ξ with ⟨j, s, hs, hj⟩
  have heq : strataSubspace X ξ = strataSubspace (Θ j) 0 :=
    strataSubspace_eq_strataSubspace_zero_of_local_eq hs fun t ht ↦ (hj t ht).symm
  rw [heq]
  exact (hΘ j).exists_rat_basis_strataSubspace_zero

/-- Lemma 4.9 (`\label{le:equivalence-to-singularity}`): for every
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation $X \subseteq \mathbb{R}^n$ and
$x \in \mathbb{R}^n$, $x$ is $X$-singular if and only if `IsUniformSmallShiftSingular X x` holds. -/
theorem IsLargeDefinable.isSingularPoint_iff_isUniformSmallShiftSingular {n : ℕ}
    {X : Set (Fin n → ℝ)} (hX : IsLargeDefinable X) (x : Fin n → ℝ) :
    IsSingularPoint X x ↔ IsUniformSmallShiftSingular X x := by
  rcases hX.exists_finite_localNeighborhoods with ⟨m, Θ, hΘ, hloc⟩
  rcases hloc x with ⟨j, s, hs, hj⟩
  exact isSingularPoint_iff_isUniformSmallShiftSingular_of_localOriginConeUnion
    ⟨Θ j, s, hΘ j, hs, fun t ht ↦ (hj t ht).symm⟩

end Papers.arxiv_2002_04282
