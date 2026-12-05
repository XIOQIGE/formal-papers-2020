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

import Mathlib.Analysis.Real.Cardinality
public import Papers.arxiv_2002_04282.Decidability
public import Papers.arxiv_2002_04282.RationalLines

/-!
# Non-Existence of an Intermediate Structure and Rational-Line Characterization

General-$n$ proof that every $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation
that is not $\langle \mathbb{R}, +, <, 1 \rangle$-definable defines $\mathbb{Z}$, the
inter-definability dichotomy between $\langle \mathbb{R}, +, <, 1 \rangle$ and
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$, the rational-line intersection characterization
of $\langle \mathbb{R}, +, <, 1 \rangle$-definability, and joint non-vacuity checks in
dimension $2$ for Alexis Bès and Christian Choffrut, *"Theories of real addition with and without a
predicate for integers"* (`arXiv:2002.04282v1`), under standard Lean axioms.

## Main declarations

- `isRelExpansionDefinable_intRealSet_of_not_isSmallDefinable`: Theorem 7.1
  (`\label{th:dim1}`).
- `IsSmallDefinable.isRelExpansionDefinable_iff`,
  `isRelExpansionDefinable_iff_isLargeDefinable_of_not_isSmallDefinable`,
  `isRelExpansionDefinable_dichotomy`: inter-definability dichotomy between
  $\langle \mathbb{R}, +, <, 1 \rangle$ and $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$
  (Section 7, line 1646).
- `isSmallDefinable_iff_inter_rationalLine`: Theorem 8.1
  (`\label{th:intersections-with-lines}`).
- `realTimesIntSet_noIntermediate_witness`, `unitSquare_noIntermediate_witness`: concrete
  two-dimensional joint sanity checks across Theorems 7.1 and 8.1 and the dichotomy.

## Source correspondence

- Section 7.2 (`\label{sec:no-intermediate-structure}`): Theorem `\label{th:dim1}` (lines
  1641–1644 and 1852–1877) and inter-definability dichotomy (line 1646).
- Section 8 (`\label{sec:combinatorial-characterization}`): Theorem
  `\label{th:intersections-with-lines}` (lines 1891–1991).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2002_04282

open FirstOrder FirstOrder.Language Set

/-! ### Section 7.2: General-$n$ Non-Existence of an Intermediate Structure -/

private lemma isSmallDefinable_of_fin0 (X : Set (Fin 0 → ℝ)) : IsSmallDefinable X := by
  by_cases hne : X.Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    have hUniv : X = Set.univ := by ext x; simp [Subsingleton.elim x x₀, hx₀]
    rw [hUniv]
    exact isSmallDefinable_univ
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isSmallDefinable_empty

private lemma finite_of_countable_isRatInterval {I : Set ℝ} (hI : IsRatInterval I)
    (hcnt : I.Countable) : I.Finite := by
  have no_Ioo : ∀ {p q : ℝ}, p < q → ¬ Set.Ioo p q ⊆ I := fun hpq hsub ↦
    (Cardinal.Real.Ioo_countable_iff.mp (hcnt.mono hsub)).not_gt hpq
  rw [isRatInterval_def] at hI
  rcases hI with rfl | ⟨b, rfl | rfl⟩ | ⟨a, rfl | rfl⟩ | ⟨a, b, rfl | rfl | rfl | rfl⟩
  · exact absurd (Set.subset_univ _) (no_Ioo zero_lt_one)
  · exact absurd (fun _ h ↦ h.2) (no_Ioo (by linarith : (b : ℝ) - 1 < b))
  · exact absurd (fun _ h ↦ le_of_lt h.2) (no_Ioo (by linarith : (b : ℝ) - 1 < b))
  · exact absurd (fun _ h ↦ h.1) (no_Ioo (by linarith : (a : ℝ) < a + 1))
  · exact absurd (fun _ h ↦ le_of_lt h.1) (no_Ioo (by linarith : (a : ℝ) < a + 1))
  · rcases lt_or_ge (a : ℝ) (b : ℝ) with hab | hba
    · exact absurd Subset.rfl (no_Ioo hab)
    · rw [Set.Ioo_eq_empty (not_lt.mpr hba)]; exact Set.finite_empty
  · rcases lt_or_ge (a : ℝ) (b : ℝ) with hab | hba
    · exact absurd Set.Ioo_subset_Ico_self (no_Ioo hab)
    · rw [Set.Ico_eq_empty (not_lt.mpr hba)]; exact Set.finite_empty
  · rcases lt_or_ge (a : ℝ) (b : ℝ) with hab | hba
    · exact absurd Set.Ioo_subset_Ioc_self (no_Ioo hab)
    · rw [Set.Ioc_eq_empty (not_lt.mpr hba)]; exact Set.finite_empty
  · rcases lt_or_ge (a : ℝ) (b : ℝ) with hab | hba
    · exact absurd Set.Ioo_subset_Icc_self (no_Ioo hab)
    · exact Set.Subsingleton.finite fun u hu v hv ↦ by linarith [hu.1, hu.2, hv.1, hv.2]

private lemma not_isSmallDefinable_of_countable_infinite {P : Set (Fin 1 → ℝ)}
    (hcnt : P.Countable) (hinf : P.Infinite) : ¬ IsSmallDefinable P := by
  intro hSmall
  have hFinInt := isSmallDefinable_fin1_iff_isFiniteUnionRatIntervals.mp hSmall
  rw [isFiniteUnionRatIntervals_def] at hFinInt
  rcases hFinInt with ⟨k, I, hI, hEq⟩
  let P₀ : Set ℝ := {t : ℝ | (fun _ : Fin 1 ↦ t) ∈ P}
  have hP₀_eq : P₀ = (fun x : Fin 1 → ℝ ↦ x 0) '' P := by
    ext t
    simp only [P₀, Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨fun ht ↦ ⟨fun _ ↦ t, ht, rfl⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    convert hx using 1
    ext i
    rw [Subsingleton.elim i 0]
  have hP₀_cnt : P₀.Countable := hP₀_eq ▸ hcnt.image _
  have hP₀_fin : P₀.Finite := by
    rw [show P₀ = ⋃ j, I j from hEq]
    exact Set.finite_iUnion fun j ↦
      finite_of_countable_isRatInterval (hI j)
        (hP₀_cnt.mono (fun _ ht ↦ (hEq ▸ Set.subset_iUnion I j) ht))
  have hP_eq : P = (fun t : ℝ ↦ fun _ : Fin 1 ↦ t) '' P₀ := by
    ext x
    simp only [P₀, Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ ⟨x 0, ?_, ?_⟩, ?_⟩
    · convert hx using 1; ext i; rw [Subsingleton.elim i 0]
    · ext i; rw [Subsingleton.elim i 0]
    · rintro ⟨t, ht, rfl⟩; exact ht
  exact hinf (hP_eq ▸ hP₀_fin.image _)

/-- Theorem 7.1 (`\label{th:dim1}`): for every $n \in \mathbb{N}$ and every
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation $X \subseteq \mathbb{R}^n$ that
is not $\langle \mathbb{R}, +, <, 1 \rangle$-definable, the set $\mathbb{Z}$ (`intRealSet`) is
definable in $\langle \mathbb{R}, +, <, 1, X \rangle$. -/
theorem isRelExpansionDefinable_intRealSet_of_not_isSmallDefinable {n : ℕ}
    {X : Set (Fin n → ℝ)} (hX : IsLargeDefinable X) (hnot : ¬ IsSmallDefinable X) :
    IsRelExpansionDefinable X intRealSet := by
  induction n with
  | zero => exact (hnot (isSmallDefinable_of_fin0 X)).elim
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      exact isRelExpansionDefinable_intRealSet_of_dim1 hX hnot
    · have hcond : ¬ ((singularPoints X).Finite ∧
          ∀ (i : Fin (m + 1)) (c : ℚ), IsSmallDefinable (ratSection X i c)) :=
        mt (isSmallDefinable_iff_finite_singularPoints_and_ratSections hX).mpr
          hnot
      by_cases hSing : (singularPoints X).Finite
      · have hnotSec : ¬ ∀ (i : Fin (m + 1)) (c : ℚ), IsSmallDefinable (ratSection X i c) :=
          fun hAll ↦ hcond ⟨hSing, hAll⟩
        push Not at hnotSec
        rcases hnotSec with ⟨i, c, hnot_sec⟩
        have hnot_slice : ¬ IsSmallDefinable (ratSlice X i c) :=
          mt (isSmallDefinable_ratSection_iff_ratSlice i c).mpr hnot_sec
        exact (isRelExpansionDefinable_ratSlice X i c).trans
          (ih (isLargeDefinable_ratSlice hX i c) hnot_slice)
      · let projSet (i : Fin (m + 1)) : Set (Fin 1 → ℝ) :=
          (fun x : Fin (m + 1) → ℝ ↦ x ∘ (fun _ : Fin 1 ↦ i)) '' singularPoints X
        have hproj_rel (i : Fin (m + 1)) : IsRelExpansionDefinable X (projSet i) :=
          (hX.isRelExpansionDefinable_singularPoints).image_comp (fun _ : Fin 1 ↦ i)
        have hproj_cnt (i : Fin (m + 1)) : (projSet i).Countable :=
          hX.countable_singularPoints.image _
        have hex_inf : ∃ i : Fin (m + 1), (projSet i).Infinite := by
          by_contra hfin
          push Not at hfin
          let coordImg (i : Fin (m + 1)) : Set ℝ := (fun y : Fin 1 → ℝ ↦ y 0) '' projSet i
          have hsub : singularPoints X ⊆ Set.pi Set.univ coordImg := by
            intro x hx i _
            exact ⟨fun _ ↦ x i, ⟨x, hx, rfl⟩, rfl⟩
          exact hSing ((Set.Finite.pi fun i ↦ (hfin i).image _).subset hsub)
        rcases hex_inf with ⟨i, hi_inf⟩
        have hi_large : IsLargeDefinable (projSet i) := (hproj_rel i).isLargeDefinable hX
        have hi_not_small : ¬ IsSmallDefinable (projSet i) :=
          not_isSmallDefinable_of_countable_infinite (hproj_cnt i) hi_inf
        exact (hproj_rel i).trans (isRelExpansionDefinable_intRealSet_of_dim1 hi_large hi_not_small)

/-- If $X \subseteq \mathbb{R}^n$ is $\langle \mathbb{R}, +, <, 1 \rangle$-definable, then
$\langle \mathbb{R}, +, <, 1, X \rangle$ defines exactly the
$\langle \mathbb{R}, +, <, 1 \rangle$-definable relations. -/
theorem IsSmallDefinable.isRelExpansionDefinable_iff {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsSmallDefinable X) {m : ℕ} (Y : Set (Fin m → ℝ)) :
    IsRelExpansionDefinable X Y ↔ IsSmallDefinable Y :=
  ⟨fun hY ↦ hY.isSmallDefinable hX, fun hY ↦ hY.isRelExpansionDefinable X⟩

/-- If $X \subseteq \mathbb{R}^n$ is $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable and
not $\langle \mathbb{R}, +, <, 1 \rangle$-definable, then $\langle \mathbb{R}, +, <, 1, X \rangle$
defines exactly the $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relations. -/
theorem isRelExpansionDefinable_iff_isLargeDefinable_of_not_isSmallDefinable {n : ℕ}
    {X : Set (Fin n → ℝ)} (hX : IsLargeDefinable X) (hnot : ¬ IsSmallDefinable X)
    {m : ℕ} (Y : Set (Fin m → ℝ)) :
    IsRelExpansionDefinable X Y ↔ IsLargeDefinable Y :=
  ⟨fun hY ↦ hY.isLargeDefinable hX,
    fun hY ↦ isRelExpansionDefinable_of_isLargeDefinable_of_intRealSet
      (isRelExpansionDefinable_intRealSet_of_not_isSmallDefinable hX hnot) hY⟩

/-- Inter-definability dichotomy (Section 7, line 1646): for every
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation $X \subseteq \mathbb{R}^n$,
the expansion $\langle \mathbb{R}, +, <, 1, X \rangle$ is inter-definable with either
$\langle \mathbb{R}, +, <, 1 \rangle$ or $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$. -/
theorem isRelExpansionDefinable_dichotomy {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsLargeDefinable X) :
    (∀ {m : ℕ} (Y : Set (Fin m → ℝ)), IsRelExpansionDefinable X Y ↔ IsSmallDefinable Y) ∨
      (∀ {m : ℕ} (Y : Set (Fin m → ℝ)), IsRelExpansionDefinable X Y ↔ IsLargeDefinable Y) := by
  by_cases hSmall : IsSmallDefinable X
  · exact Or.inl (hSmall.isRelExpansionDefinable_iff)
  · exact Or.inr (isRelExpansionDefinable_iff_isLargeDefinable_of_not_isSmallDefinable hX hSmall)

/-! ### Section 8: Rational-Line Intersection Characterization (Theorem 8.1) -/

/-- Theorem 8.1 (`\label{th:intersections-with-lines}`): an
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation $X \subseteq \mathbb{R}^n$ is
$\langle \mathbb{R}, +, <, 1 \rangle$-definable if and only if for every rational line
$\ell \subseteq \mathbb{R}^n$, the intersection $X \cap \ell$ is
$\langle \mathbb{R}, +, <, 1 \rangle$-definable. -/
theorem isSmallDefinable_iff_inter_rationalLine {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsLargeDefinable X) :
    IsSmallDefinable X ↔
      ∀ ℓ : Set (Fin n → ℝ), IsRationalLine ℓ → IsSmallDefinable (X ∩ ℓ) := by
  constructor
  · intro hSmall ℓ hℓ
    exact hSmall.inter hℓ.isSmallDefinable
  · intro hlines
    refine (isSmallDefinable_iff_ratGenSections_finite_singularPoints hX).mpr fun Y hY ↦ ?_
    rcases isRatGenSection_iff_exists_finset.mp hY with ⟨S, q, rfl⟩
    let P : Set (Fin n → ℝ) := {x | ∀ j ∈ S, x j = (q j : ℝ)}
    have hP_small : IsSmallDefinable P := by
      have hEq : P = ⋂ j ∈ S, {x : Fin n → ℝ | x j = (q j : ℝ)} := by ext x; simp [P]
      rw [hEq]
      exact isSmallDefinable_biInter_finset (fun j ↦ isSmallDefinable_coordEq_rat j (q j)) S
    have hY_large : IsLargeDefinable (X ∩ P) := hX.inter hP_small.isLargeDefinable
    refine hY_large.finite_singularPoints_of_inter_rationalLines_isSmallDefinable fun ℓ hℓ ↦ ?_
    rw [show (X ∩ P) ∩ ℓ = (X ∩ ℓ) ∩ P by ext x; simp only [Set.mem_inter_iff]; tauto]
    exact (hlines ℓ hℓ).inter hP_small

/-! ### Joint Sanity Checks in Dimension $2$ -/

/-- Joint non-vacuity check on `realTimesIntSet` ($\mathbb{R} \times \mathbb{Z} \subseteq
\mathbb{R}^2$): satisfies the hypotheses of Theorems 7.1 and 8.1 (negative branch), defines
$\mathbb{Z}$, is inter-definable with $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$, and has a
rational line `{x | x 0 = 0}` whose intersection with `realTimesIntSet` is not
$\langle \mathbb{R}, +, <, 1 \rangle$-definable. -/
theorem realTimesIntSet_noIntermediate_witness :
    IsLargeDefinable realTimesIntSet ∧
      ¬ IsSmallDefinable realTimesIntSet ∧
      IsRelExpansionDefinable realTimesIntSet intRealSet ∧
      (∀ {m : ℕ} (Y : Set (Fin m → ℝ)),
        IsRelExpansionDefinable realTimesIntSet Y ↔ IsLargeDefinable Y) ∧
      ∃ ℓ : Set (Fin 2 → ℝ), IsRationalLine ℓ ∧ ¬ IsSmallDefinable (realTimesIntSet ∩ ℓ) := by
  obtain ⟨hLarge, _, hNotSec, hNotSmall⟩ := realTimesIntSet_properties
  have hRelZ : IsRelExpansionDefinable realTimesIntSet intRealSet :=
    isRelExpansionDefinable_intRealSet_of_not_isSmallDefinable hLarge hNotSmall
  have hEquiv : ∀ {m : ℕ} (Y : Set (Fin m → ℝ)),
      IsRelExpansionDefinable realTimesIntSet Y ↔ IsLargeDefinable Y :=
    fun Y ↦ isRelExpansionDefinable_iff_isLargeDefinable_of_not_isSmallDefinable hLarge hNotSmall Y
  let ℓ : Set (Fin 2 → ℝ) := lineDir (fun i ↦ ((![0, 1] : Fin 2 → ℚ) i : ℝ))
    (fun i ↦ ((![0, 0] : Fin 2 → ℚ) i : ℝ))
  have hℓ_rat : IsRationalLine ℓ :=
    isRationalLine_iff_exists_rat_point_dir.mpr
      ⟨![0, 0], ![0, 1], fun h0 ↦ by have := congr_fun h0 1; norm_num at this, rfl⟩
  have hInterEq : realTimesIntSet ∩ ℓ = ratSection realTimesIntSet 0 0 := by
    ext x
    simp only [Set.mem_inter_iff, mem_ratSection_iff, Rat.cast_zero, ℓ, mem_lineDir_iff]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨t, rfl⟩; simp
    · intro hx0
      refine ⟨x 1, ?_⟩
      ext i; fin_cases i
      · simp [hx0]
      · simp
  refine ⟨hLarge, hNotSmall, hRelZ, hEquiv, ℓ, hℓ_rat, ?_⟩
  rw [hInterEq]
  exact hNotSec

/-- Joint non-vacuity check on `unitSquare` ($[0, 1]^2 \subseteq \mathbb{R}^2$):
`unitSquare` is $\langle \mathbb{R}, +, <, 1 \rangle$-definable, hence
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable, inter-definable with
$\langle \mathbb{R}, +, <, 1 \rangle$, and intersects every rational line in a
$\langle \mathbb{R}, +, <, 1 \rangle$-definable set. -/
theorem unitSquare_noIntermediate_witness :
    IsSmallDefinable unitSquare ∧
      IsLargeDefinable unitSquare ∧
      (∀ {m : ℕ} (Y : Set (Fin m → ℝ)),
        IsRelExpansionDefinable unitSquare Y ↔ IsSmallDefinable Y) ∧
      (∀ ℓ : Set (Fin 2 → ℝ), IsRationalLine ℓ → IsSmallDefinable (unitSquare ∩ ℓ)) := by
  have hBox : unitSquare = ratClosedBox ![0, 0] ![1, 1] := by
    ext x
    simp only [mem_unitSquare_iff, mem_ratClosedBox_iff]
    constructor
    · rintro ⟨h0, h1⟩ i
      fin_cases i
      · simpa using h0
      · simpa using h1
    · intro h
      exact ⟨by simpa using h 0, by simpa using h 1⟩
  have hSmall : IsSmallDefinable unitSquare := by
    rw [hBox]
    exact isSmallDefinable_ratClosedBox ![0, 0] ![1, 1]
  exact ⟨hSmall, hSmall.isLargeDefinable, fun Y ↦ hSmall.isRelExpansionDefinable_iff Y,
    (isSmallDefinable_iff_inter_rationalLine hSmall.isLargeDefinable).mp hSmall⟩

end Papers.arxiv_2002_04282
