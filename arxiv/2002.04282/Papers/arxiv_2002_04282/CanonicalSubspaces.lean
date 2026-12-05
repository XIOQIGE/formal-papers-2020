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

public import Papers.arxiv_2002_04282.LocalProperties

/-!
# Rational Sections, Canonical Subspaces, and Principal Directions

Rational sections $X_c^{(i)}$ and punctured coordinate slices, canonical coordinate subspaces $Q_I$
and open cells $Q'_I$, their partition and relative-openness properties, and finite rational
principal-direction sets generating $\mathrm{Str}_X(x) \cap Q_I$, from the first part of Section 6.1
of Alexis Bès and Christian Choffrut, *"Theories of real addition with and without a predicate for
integers"* (`arXiv:2002.04282v1`), under standard Lean axioms.

## Main declarations

- `ratSection`, `ratSlice`, `isSmallDefinable_ratSection_iff_ratSlice`,
  `isLargeDefinable_ratSection`, `isLargeDefinable_ratSlice`, `isRelExpansionDefinable_ratSlice`:
  rational sections $X_c^{(i)}$ and punctured $(n - 1)$-dimensional coordinate slices.
- `coordHyperplane`, `canonicalSubspace`, `canonicalOpenCell`, `finrank_canonicalSubspace`,
  `pairwise_disjoint_canonicalOpenCell`, `iUnion_canonicalOpenCell`,
  `exists_open_ball_canonicalOpenCell`, `exists_canonicalOpenCell_of_mem_lineDir`: canonical
  subspaces $Q_I$, open cells $Q'_I$, partition of $\mathbb{R}^n$, relative openness
  (`\label{eq:Q-QprIme}`), and Remark 6.2 (`\label{re:along-L-v}`).
- `isSmallDefinable_inter_canonicalSubspace_of_ratSections`,
  `isSmallDefinable_inter_canonicalOpenCell_of_ratSections`: definability of $X \cap Q_I$ and
  $X \cap Q'_I$ for nonempty $I$ when all rational sections of $X$ are
  $\langle \mathbb{R}, +, <, 1 \rangle$-definable.
- `IsPrincipalDirections`, `IsLargeDefinable.exists_isPrincipalDirections`: finite rational
  principal-direction sets generating $\mathrm{Str}_X(x) \cap Q_I$
  (`\label{eq:principal-directions}`).

## Source correspondence

- Section 6.1 (`\label{sec:caract-effectif}`):
  - Rational sections (line 1256) $\leftrightarrow$ `ratSection`, `ratSlice`,
    `isSmallDefinable_ratSection_iff_ratSlice`, `isLargeDefinable_ratSection`,
    `isLargeDefinable_ratSlice`, `isRelExpansionDefinable_ratSlice`
  - Canonical subspaces (`\label{eq:quadrants}`, `\label{eq:Q-QprIme}`, `\label{re:along-L-v}`,
    lines 1300–1335) $\leftrightarrow$ `coordHyperplane`, `canonicalSubspace`, `canonicalOpenCell`,
    `finrank_canonicalSubspace`, `pairwise_disjoint_canonicalOpenCell`, `iUnion_canonicalOpenCell`,
    `exists_open_ball_canonicalOpenCell`, `exists_canonicalOpenCell_of_mem_lineDir`
  - Definition 6.3 (`\label{eq:principal-directions}`, lines 1346–1358) $\leftrightarrow$
    `IsPrincipalDirections`, `IsLargeDefinable.exists_isPrincipalDirections`
-/

public section

namespace Papers.arxiv_2002_04282

open Set

/-! ### Section 6.1.1: Rational Hyperplanes, Rational Singletons, and Rational Sections -/

/-- Every coordinate hyperplane $\{x \in \mathbb{R}^n \mid x_i = c\}$ with $c \in \mathbb{Q}$ is
$\langle \mathbb{R}, +, <, 1 \rangle$-definable. -/
lemma isSmallDefinable_coordEq_rat {n : ℕ} (i : Fin n) (c : ℚ) :
    IsSmallDefinable {x : Fin n → ℝ | x i = (c : ℝ)} := by
  have hEq : {x : Fin n → ℝ | x i = (c : ℝ)} =
      ratWeakHalfSpace (Pi.single i 1) c ∩ ratWeakHalfSpace (-Pi.single i 1) (-c) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_ratWeakHalfSpace_iff, evalRatLinear_single,
      evalRatLinear_neg, Rat.cast_one, one_mul, Rat.cast_neg]
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩
  rw [hEq]
  exact (isSmallDefinable_ratWeakHalfSpace _ _).inter (isSmallDefinable_ratWeakHalfSpace _ _)

/-- Every singleton $\{q\} \subseteq \mathbb{R}^n$ with $q \in \mathbb{Q}^n$ is
$\langle \mathbb{R}, +, <, 1 \rangle$-definable. -/
lemma isSmallDefinable_singleton_rat {n : ℕ} (q : Fin n → ℚ) :
    IsSmallDefinable ({(fun i ↦ (q i : ℝ))} : Set (Fin n → ℝ)) := by
  have hEq : ({(fun i ↦ (q i : ℝ))} : Set (Fin n → ℝ)) =
      ⋂ i : Fin n, {x : Fin n → ℝ | x i = (q i : ℝ)} := by
    ext x; simp [funext_iff]
  rw [hEq]
  exact isSmallDefinable_iInter_of_finite fun i ↦ isSmallDefinable_coordEq_rat i (q i)

/-- Every finite subset $S \subseteq \mathbb{R}^n$ consisting of points in $\mathbb{Q}^n$ is
$\langle \mathbb{R}, +, <, 1 \rangle$-definable. -/
lemma isSmallDefinable_of_finite_rat {n : ℕ} {S : Set (Fin n → ℝ)}
    (hfin : S.Finite) (hrat : ∀ x ∈ S, ∃ q : Fin n → ℚ, x = fun i ↦ (q i : ℝ)) :
    IsSmallDefinable S := by
  have : Finite ↥S := hfin.to_subtype
  have hEq : S = ⋃ x : ↥S, ({x.1} : Set (Fin n → ℝ)) := by
    ext y; simp
  rw [hEq]
  refine isSmallDefinable_iUnion_of_finite fun x ↦ ?_
  rcases hrat x.1 x.2 with ⟨q, hq⟩
  rw [hq]
  exact isSmallDefinable_singleton_rat q

/-- Rational section $X_c^{(i)} = X \cap \{x \in \mathbb{R}^n \mid x_i = c\}$ of $X \subseteq
\mathbb{R}^n$ at coordinate $i$ and rational value $c \in \mathbb{Q}$. -/
def ratSection {n : ℕ} (X : Set (Fin n → ℝ)) (i : Fin n) (c : ℚ) : Set (Fin n → ℝ) :=
  X ∩ {x | x i = (c : ℝ)}

lemma ratSection_def {n : ℕ} (X : Set (Fin n → ℝ)) (i : Fin n) (c : ℚ) :
    ratSection X i c = X ∩ {x | x i = (c : ℝ)} := by rfl

@[simp, grind =]
lemma mem_ratSection_iff {n : ℕ} {X : Set (Fin n → ℝ)} {i : Fin n} {c : ℚ} {x : Fin n → ℝ} :
    x ∈ ratSection X i c ↔ x ∈ X ∧ x i = (c : ℝ) := by rfl

/-- Punctured $(n - 1)$-dimensional rational coordinate slice $\{y \in \mathbb{R}^n \mid
\mathrm{insertNth}\ i\ c\ y \in X\}$ of $X \subseteq \mathbb{R}^{n+1}$. -/
def ratSlice {n : ℕ} (X : Set (Fin (n + 1) → ℝ)) (i : Fin (n + 1)) (c : ℚ) : Set (Fin n → ℝ) :=
  {y | Fin.insertNth i (c : ℝ) y ∈ X}

lemma ratSlice_def {n : ℕ} (X : Set (Fin (n + 1) → ℝ)) (i : Fin (n + 1)) (c : ℚ) :
    ratSlice X i c = {y | Fin.insertNth i (c : ℝ) y ∈ X} := by rfl

@[simp, grind =]
lemma mem_ratSlice_iff {n : ℕ} {X : Set (Fin (n + 1) → ℝ)} {i : Fin (n + 1)} {c : ℚ}
    {y : Fin n → ℝ} : y ∈ ratSlice X i c ↔ Fin.insertNth i (c : ℝ) y ∈ X := by rfl

private lemma ratSlice_eq_image_ratSection {n : ℕ} (X : Set (Fin (n + 1) → ℝ)) (i : Fin (n + 1))
    (c : ℚ) : ratSlice X i c = (fun x : Fin (n + 1) → ℝ ↦ x ∘ i.succAbove) '' ratSection X i c := by
  ext y
  simp only [mem_ratSlice_iff, Set.mem_image, mem_ratSection_iff]
  constructor
  · intro hy
    refine ⟨Fin.insertNth i (c : ℝ) y, ⟨hy, by simp⟩, ?_⟩
    ext k; simp
  · rintro ⟨x, ⟨hxX, hxi⟩, rfl⟩
    have hEq : Fin.insertNth i (c : ℝ) (x ∘ i.succAbove) = x := by
      rw [← hxi]; exact Fin.insertNth_self_removeNth i x
    rwa [hEq]

private lemma ratSection_eq_preimage_ratSlice {n : ℕ} (X : Set (Fin (n + 1) → ℝ)) (i : Fin (n + 1))
    (c : ℚ) :
    ratSection X i c =
      ((fun x : Fin (n + 1) → ℝ ↦ x ∘ i.succAbove) ⁻¹' ratSlice X i c) ∩
        {x | x i = (c : ℝ)} := by
  ext x
  simp only [mem_ratSection_iff, Set.mem_inter_iff, Set.mem_preimage, mem_ratSlice_iff,
    Set.mem_ofPred_eq]
  refine and_congr_left fun hxi ↦ ?_
  have hEq : Fin.insertNth i (c : ℝ) (x ∘ i.succAbove) = x := by
    rw [← hxi]; exact Fin.insertNth_self_removeNth i x
  rw [hEq]

/-- Every rational section of an $\langle \mathbb{R}, +, <, 1 \rangle$-definable set is
$\langle \mathbb{R}, +, <, 1 \rangle$-definable. -/
theorem IsSmallDefinable.ratSection {n : ℕ} {X : Set (Fin n → ℝ)} (hX : IsSmallDefinable X)
    (i : Fin n) (c : ℚ) : IsSmallDefinable (ratSection X i c) :=
  hX.inter (isSmallDefinable_coordEq_rat i c)

/-- A rational section `ratSection X i c` is $\langle \mathbb{R}, +, <, 1 \rangle$-definable if and
only if its punctured slice `ratSlice X i c` is $\langle \mathbb{R}, +, <, 1 \rangle$-definable. -/
theorem isSmallDefinable_ratSection_iff_ratSlice {n : ℕ} {X : Set (Fin (n + 1) → ℝ)}
    (i : Fin (n + 1)) (c : ℚ) :
    IsSmallDefinable (ratSection X i c) ↔ IsSmallDefinable (ratSlice X i c) := by
  constructor
  · intro hSec
    rw [ratSlice_eq_image_ratSection]
    exact hSec.image_comp i.succAbove
  · intro hSlice
    rw [ratSection_eq_preimage_ratSlice]
    exact (hSlice.preimage_comp i.succAbove).inter (isSmallDefinable_coordEq_rat i c)

/-- Every rational section of an $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable set is
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable. -/
theorem isLargeDefinable_ratSection {n : ℕ} {X : Set (Fin n → ℝ)} (hX : IsLargeDefinable X)
    (i : Fin n) (c : ℚ) : IsLargeDefinable (ratSection X i c) :=
  hX.inter (isSmallDefinable_coordEq_rat i c).isLargeDefinable

/-- Every punctured rational slice of an $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable
set is $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable. -/
theorem isLargeDefinable_ratSlice {n : ℕ} {X : Set (Fin (n + 1) → ℝ)} (hX : IsLargeDefinable X)
    (i : Fin (n + 1)) (c : ℚ) : IsLargeDefinable (ratSlice X i c) := by
  rw [ratSlice_eq_image_ratSection]
  exact (isLargeDefinable_ratSection hX i c).image_comp i.succAbove

/-- For every $X \subseteq \mathbb{R}^{n+1}$, $i$, and $c \in \mathbb{Q}$, the punctured rational
slice `ratSlice X i c` is parameter-free definable in $\langle \mathbb{R}, +, <, 1, X \rangle$. -/
theorem isRelExpansionDefinable_ratSlice {n : ℕ} (X : Set (Fin (n + 1) → ℝ)) (i : Fin (n + 1))
    (c : ℚ) : IsRelExpansionDefinable X (ratSlice X i c) := by
  rw [ratSlice_eq_image_ratSection]
  have hSec : IsRelExpansionDefinable X (ratSection X i c) :=
    (isRelExpansionDefinable_self X).inter
      ((isSmallDefinable_coordEq_rat i c).isRelExpansionDefinable X)
  exact hSec.image_comp i.succAbove

/-! ### Section 6.1.2: Canonical Subspaces $Q_I$ and Open Cells $Q'_I$ -/

/-- The $i$-th coordinate hyperplane $H_i = \{x \in \mathbb{R}^n \mid x_i = 0\}$ as a submodule of
$\mathbb{R}^n$ (`\label{eq:quadrants}`). -/
def coordHyperplane {n : ℕ} (i : Fin n) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.ker (LinearMap.proj i)

lemma coordHyperplane_def {n : ℕ} (i : Fin n) :
    coordHyperplane i = LinearMap.ker (LinearMap.proj i) := by rfl

@[simp, grind =]
lemma mem_coordHyperplane_iff {n : ℕ} {i : Fin n} {x : Fin n → ℝ} :
    x ∈ coordHyperplane i ↔ x i = 0 := by rfl

/-- The canonical coordinate subspace $Q_I = \bigcap_{i \in I} H_i = \{x \in \mathbb{R}^n \mid
\forall i \in I,\, x_i = 0\}$ (`\label{eq:quadrants}`). -/
def canonicalSubspace {n : ℕ} (I : Finset (Fin n)) : Submodule ℝ (Fin n → ℝ) :=
  ⨅ i ∈ I, coordHyperplane i

lemma canonicalSubspace_def {n : ℕ} (I : Finset (Fin n)) :
    canonicalSubspace I = ⨅ i ∈ I, coordHyperplane i := by rfl

@[simp, grind =]
lemma mem_canonicalSubspace_iff {n : ℕ} {I : Finset (Fin n)} {x : Fin n → ℝ} :
    x ∈ canonicalSubspace I ↔ ∀ i ∈ I, x i = 0 := by
  simp [canonicalSubspace]

/-- Inclusion reversal of canonical coordinate subspaces: $I \subseteq J \implies Q_J \le Q_I$. -/
lemma canonicalSubspace_antitone {n : ℕ} {I J : Finset (Fin n)} (hIJ : I ⊆ J) :
    canonicalSubspace J ≤ canonicalSubspace I := by
  intro x hx
  rw [mem_canonicalSubspace_iff] at hx ⊢
  exact fun i hi ↦ hx i (hIJ hi)

/-- The canonical open cell $Q'_I = Q_I \setminus \bigcup_{i \notin I} H_i =
\{x \in \mathbb{R}^n \mid (\forall i \in I,\, x_i = 0) \land (\forall i \notin I,\, x_i \ne 0)\}$
(`\label{eq:quadrants}`). -/
def canonicalOpenCell {n : ℕ} (I : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {x | (∀ i ∈ I, x i = 0) ∧ ∀ i ∉ I, x i ≠ 0}

lemma canonicalOpenCell_def {n : ℕ} (I : Finset (Fin n)) :
    canonicalOpenCell I = {x | (∀ i ∈ I, x i = 0) ∧ ∀ i ∉ I, x i ≠ 0} := by rfl

@[simp, grind =]
lemma mem_canonicalOpenCell_iff {n : ℕ} {I : Finset (Fin n)} {x : Fin n → ℝ} :
    x ∈ canonicalOpenCell I ↔ (∀ i ∈ I, x i = 0) ∧ ∀ i ∉ I, x i ≠ 0 := by rfl

/-- Every canonical open cell $Q'_I$ is contained in $Q_I$. -/
lemma canonicalOpenCell_subset_canonicalSubspace {n : ℕ} (I : Finset (Fin n)) :
    canonicalOpenCell I ⊆ (canonicalSubspace I : Set (Fin n → ℝ)) :=
  fun _ hx ↦ mem_canonicalSubspace_iff.mpr hx.1

@[simp]
theorem canonicalSubspace_empty {n : ℕ} :
    canonicalSubspace (∅ : Finset (Fin n)) = ⊤ := by
  ext x; simp

@[simp]
theorem canonicalSubspace_univ {n : ℕ} :
    canonicalSubspace (Finset.univ : Finset (Fin n)) = ⊥ := by
  ext x; simp [funext_iff]

@[simp]
theorem canonicalOpenCell_univ {n : ℕ} :
    canonicalOpenCell (Finset.univ : Finset (Fin n)) = {(0 : Fin n → ℝ)} := by
  ext x; simp [funext_iff]

private def canonicalSubspaceEquiv {n : ℕ} (I : Finset (Fin n)) :
    canonicalSubspace I ≃ₗ[ℝ] ({j : Fin n // j ∉ I} → ℝ) where
  toFun x j := x.1 j.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨fun i ↦ if hi : i ∈ I then 0 else y ⟨i, hi⟩,
    by rw [mem_canonicalSubspace_iff]; intro i hi; simp [hi]⟩
  left_inv x := by
    ext i
    by_cases hi : i ∈ I
    · simp [hi, (mem_canonicalSubspace_iff.mp x.2) i hi]
    · simp [hi]
  right_inv y := by
    ext ⟨j, hj⟩; simp [hj]

/-- The vector-space dimension of $Q_I$ is $n - |I|$ (`\label{eq:quadrants}`). -/
theorem finrank_canonicalSubspace {n : ℕ} (I : Finset (Fin n)) :
    Module.finrank ℝ (canonicalSubspace I) = n - I.card := by
  rw [(canonicalSubspaceEquiv I).finrank_eq, Module.finrank_pi]
  have hcard : Fintype.card {j : Fin n // j ∉ I} = (Finset.univ \ I).card := by
    rw [Fintype.card_of_subtype (Finset.univ \ I) (by simp)]
  rw [hcard]; simp [Finset.card_sdiff]

/-- Every point $x \in \mathbb{R}^n$ belongs to $Q'_I$ if and only if $I = \{i \mid x_i = 0\}$. -/
theorem mem_canonicalOpenCell_iff_eq_zeroFinset {n : ℕ} {I : Finset (Fin n)} {x : Fin n → ℝ} :
    x ∈ canonicalOpenCell I ↔ I = Finset.univ.filter (fun i ↦ x i = 0) := by
  rw [mem_canonicalOpenCell_iff, Finset.ext_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, fun hx0 ↦ by_contra fun hni ↦ h2 i hni hx0⟩,
    fun h ↦ ⟨fun i hi ↦ (h i).mp hi, fun i hni hx0 ↦ hni ((h i).mpr hx0)⟩⟩

/-- Distinct index sets $I \ne J$ have disjoint canonical open cells $Q'_I \cap Q'_J =
\emptyset$. -/
theorem pairwise_disjoint_canonicalOpenCell {n : ℕ} :
    Pairwise (fun I J : Finset (Fin n) ↦ Disjoint (canonicalOpenCell I) (canonicalOpenCell J)) := by
  intro I J hIJ
  rw [Set.disjoint_left]
  intro x hxI hxJ
  exact hIJ ((mem_canonicalOpenCell_iff_eq_zeroFinset.mp hxI).trans
    (mem_canonicalOpenCell_iff_eq_zeroFinset.mp hxJ).symm)

/-- The canonical open cells $Q'_I$ cover $\mathbb{R}^n$. -/
theorem iUnion_canonicalOpenCell {n : ℕ} :
    (⋃ I : Finset (Fin n), canonicalOpenCell I) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨Finset.univ.filter (fun i ↦ x i = 0), mem_canonicalOpenCell_iff_eq_zeroFinset.mpr rfl⟩

/-- Relative openness of $Q'_I$ inside $Q_I$ (`\label{eq:Q-QprIme}`): for every $x \in Q'_I$ there
exists $\varepsilon > 0$ such that $x + v \in Q'_I$ for all $v \in Q_I$ with
$\|v\| < \varepsilon$. -/
theorem exists_open_ball_canonicalOpenCell {n : ℕ} {I : Finset (Fin n)} {x : Fin n → ℝ}
    (hx : x ∈ canonicalOpenCell I) :
    ∃ ε > 0, ∀ v ∈ canonicalSubspace I, ‖v‖ < ε → x + v ∈ canonicalOpenCell I := by
  classical
  rcases mem_canonicalOpenCell_iff.mp hx with ⟨hx0, hxne⟩
  by_cases hU : (Finset.univ \ I).Nonempty
  · let ε : ℝ := (Finset.univ \ I).inf' hU (fun j ↦ |x j|)
    have hε : 0 < ε := (Finset.lt_inf'_iff hU).mpr fun j hj ↦
      abs_pos.mpr (hxne j (Finset.mem_sdiff.mp hj).2)
    refine ⟨ε, hε, fun v hv hnorm ↦ mem_canonicalOpenCell_iff.mpr ⟨?_, ?_⟩⟩
    · intro i hi
      simp [hx0 i hi, (mem_canonicalSubspace_iff.mp hv) i hi]
    · intro j hj
      have hj_mem : j ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
      have hε_le : ε ≤ |x j| := Finset.inf'_le (fun k ↦ |x k|) hj_mem
      have hvj : |v j| < |x j| :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j)
          (lt_of_lt_of_le hnorm hε_le)
      intro hsum
      have heq : v j = -x j := by simp only [Pi.add_apply] at hsum; linarith
      rw [heq, abs_neg] at hvj
      exact lt_irrefl _ hvj
  · refine ⟨1, zero_lt_one, fun v hv _ ↦ mem_canonicalOpenCell_iff.mpr ⟨?_, ?_⟩⟩
    · intro i hi
      simp [hx0 i hi, (mem_canonicalSubspace_iff.mp hv) i hi]
    · intro j hj
      exact (hU ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).elim

/-- Remark 6.2 (`\label{re:along-L-v}`): if $x \in Q'_I$ and $v \in Q_I$, then every point
$y \in L_v(x)$ belongs to $Q'_J$ for some $J \supseteq I$. -/
theorem exists_canonicalOpenCell_of_mem_lineDir {n : ℕ} {I : Finset (Fin n)}
    {x v y : Fin n → ℝ} (hx : x ∈ canonicalOpenCell I) (hv : v ∈ canonicalSubspace I)
    (hy : y ∈ lineDir v x) :
    ∃ J : Finset (Fin n), I ⊆ J ∧ y ∈ canonicalOpenCell J := by
  rcases mem_lineDir_iff.mp hy with ⟨α, rfl⟩
  let J : Finset (Fin n) := Finset.univ.filter (fun i ↦ (x + α • v) i = 0)
  refine ⟨J, fun i hi ↦ ?_, mem_canonicalOpenCell_iff_eq_zeroFinset.mpr rfl⟩
  simp [J, (mem_canonicalOpenCell_iff.mp hx).1 i hi, (mem_canonicalSubspace_iff.mp hv) i hi]

/-- Every canonical subspace $Q_I$ is $\langle \mathbb{R}, +, <, 1 \rangle$-definable. -/
lemma isSmallDefinable_canonicalSubspace {n : ℕ} (I : Finset (Fin n)) :
    IsSmallDefinable (canonicalSubspace I : Set (Fin n → ℝ)) := by
  have hEq : (canonicalSubspace I : Set (Fin n → ℝ)) =
      ⋂ i ∈ I, {x : Fin n → ℝ | x i = ((0 : ℚ) : ℝ)} := by
    ext x; simp
  rw [hEq]
  exact isSmallDefinable_biInter_finset (fun i ↦ isSmallDefinable_coordEq_rat i 0) I

/-- Every canonical open cell $Q'_I$ is $\langle \mathbb{R}, +, <, 1 \rangle$-definable. -/
lemma isSmallDefinable_canonicalOpenCell {n : ℕ} (I : Finset (Fin n)) :
    IsSmallDefinable (canonicalOpenCell I) := by
  classical
  have hEq : canonicalOpenCell I =
      (canonicalSubspace I : Set (Fin n → ℝ)) ∩
        ⋂ i ∈ Finset.univ \ I, ({x : Fin n → ℝ | x i = ((0 : ℚ) : ℝ)})ᶜ := by
    ext x
    simp [mem_canonicalOpenCell_iff]
  rw [hEq]
  exact (isSmallDefinable_canonicalSubspace I).inter
    (isSmallDefinable_biInter_finset (fun i ↦ (isSmallDefinable_coordEq_rat i 0).compl) _)

/-- If every rational section of $X$ is $\langle \mathbb{R}, +, <, 1 \rangle$-definable, then for
every nonempty $I$, $X \cap Q_I$ is $\langle \mathbb{R}, +, <, 1 \rangle$-definable. -/
theorem isSmallDefinable_inter_canonicalSubspace_of_ratSections {n : ℕ} {X : Set (Fin n → ℝ)}
    (hSec : ∀ (i : Fin n) (c : ℚ), IsSmallDefinable (ratSection X i c))
    {I : Finset (Fin n)} (hI : I.Nonempty) :
    IsSmallDefinable (X ∩ (canonicalSubspace I : Set (Fin n → ℝ))) := by
  rcases hI with ⟨i₀, hi₀⟩
  have hEq : X ∩ (canonicalSubspace I : Set (Fin n → ℝ)) =
      ratSection X i₀ 0 ∩ (canonicalSubspace I : Set (Fin n → ℝ)) := by
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_canonicalSubspace_iff, mem_ratSection_iff,
      Rat.cast_zero]
    exact ⟨fun ⟨hxX, hxI⟩ ↦ ⟨⟨hxX, hxI i₀ hi₀⟩, hxI⟩, fun ⟨⟨hxX, _⟩, hxI⟩ ↦ ⟨hxX, hxI⟩⟩
  rw [hEq]
  exact (hSec i₀ 0).inter (isSmallDefinable_canonicalSubspace I)

/-- If every rational section of $X$ is $\langle \mathbb{R}, +, <, 1 \rangle$-definable, then for
every nonempty $I$, $X \cap Q'_I$ is $\langle \mathbb{R}, +, <, 1 \rangle$-definable. -/
theorem isSmallDefinable_inter_canonicalOpenCell_of_ratSections {n : ℕ} {X : Set (Fin n → ℝ)}
    (hSec : ∀ (i : Fin n) (c : ℚ), IsSmallDefinable (ratSection X i c))
    {I : Finset (Fin n)} (hI : I.Nonempty) :
    IsSmallDefinable (X ∩ canonicalOpenCell I) := by
  have hEq : X ∩ canonicalOpenCell I =
      (X ∩ (canonicalSubspace I : Set (Fin n → ℝ))) ∩ canonicalOpenCell I := by
    ext x
    simp only [Set.mem_inter_iff]
    exact ⟨fun ⟨hxX, hxC⟩ ↦ ⟨⟨hxX, canonicalOpenCell_subset_canonicalSubspace I hxC⟩, hxC⟩,
      fun ⟨⟨hxX, _⟩, hxC⟩ ↦ ⟨hxX, hxC⟩⟩
  rw [hEq]
  exact (isSmallDefinable_inter_canonicalSubspace_of_ratSections hSec hI).inter
    (isSmallDefinable_canonicalOpenCell I)

/-! ### Section 6.1.3: Principal Directions (`\label{eq:principal-directions}`) -/

private def ratCastVec {n : ℕ} (q : Fin n → ℚ) : Fin n → ℝ := fun i ↦ (q i : ℝ)

private def ratOrthoKernel {n : ℕ} (A : Finset (Fin n → ℚ)) : Submodule ℝ (Fin n → ℝ) where
  carrier := {v | ∀ a ∈ A, evalRatLinear a v = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy a ha := by simp [hx a ha, hy a ha]
  smul_mem' c {x} hx a ha := by simp [hx a ha]

private lemma exists_finset_ratSpan_eq_ratOrthoKernel {n : ℕ} (A : Finset (Fin n → ℚ)) :
    ∃ V : Finset (Fin n → ℚ),
      Submodule.span ℝ (ratCastVec '' (V : Set (Fin n → ℚ))) = ratOrthoKernel A := by
  classical
  induction A using Finset.induction with
  | empty =>
    let V : Finset (Fin n → ℚ) := Finset.univ.image fun i : Fin n ↦ Pi.single i (1 : ℚ)
    refine ⟨V, le_antisymm (fun _ _ a ha ↦ (Finset.notMem_empty a ha).elim) fun v _ ↦ ?_⟩
    have hv : v = ∑ i : Fin n, (v i) • ratCastVec (Pi.single i 1) := by
      ext j
      simp [ratCastVec, Pi.single_apply, apply_ite]
    rw [hv]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Pi.single i 1,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)), rfl⟩)
  | insert a B _ ih =>
    rcases ih with ⟨V, hV⟩
    let dot (q : Fin n → ℚ) : ℚ := ∑ i, a i * q i
    have hdot_cast (q : Fin n → ℚ) : evalRatLinear a (ratCastVec q) = (dot q : ℝ) := by
      simp [evalRatLinear_def, ratCastVec, dot, Rat.cast_sum, Rat.cast_mul]
    by_cases hall : ∀ q ∈ V, dot q = 0
    · refine ⟨V, le_antisymm ?_ ?_⟩
      · rw [Submodule.span_le]
        rintro _ ⟨q, hqV, rfl⟩ b hb
        rcases Finset.mem_insert.mp hb with rfl | hbB
        · rw [hdot_cast, hall q (Finset.mem_coe.mp hqV), Rat.cast_zero]
        · have hmem : ratCastVec q ∈ ratOrthoKernel B := by
            rw [← hV]; exact Submodule.subset_span ⟨q, hqV, rfl⟩
          exact hmem b hbB
      · intro v hv
        rw [hV]
        exact fun b hb ↦ hv b (Finset.mem_insert_of_mem hb)
    · push Not at hall
      rcases hall with ⟨q₀, hq₀V, hq₀_ne⟩
      let V' : Finset (Fin n → ℚ) := V.image fun q ↦ q - (dot q / dot q₀) • q₀
      have hcast_proj (q : Fin n → ℚ) :
          ratCastVec (q - (dot q / dot q₀) • q₀) =
            ratCastVec q - ((dot q : ℝ) / (dot q₀ : ℝ)) • ratCastVec q₀ := by
        ext i; simp [ratCastVec]
      refine ⟨V', le_antisymm ?_ ?_⟩
      · rw [Submodule.span_le]
        rintro _ ⟨q', hq'V', rfl⟩ b hb
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hq'V') with ⟨q, hqV, rfl⟩
        rw [hcast_proj]
        rcases Finset.mem_insert.mp hb with rfl | hbB
        · have hne_r : (dot q₀ : ℝ) ≠ 0 := by exact_mod_cast hq₀_ne
          rw [evalRatLinear_sub_right, evalRatLinear_smul_right, hdot_cast, hdot_cast,
            div_mul_cancel₀ _ hne_r, sub_self]
        · have hqB : ratCastVec q ∈ ratOrthoKernel B := by
            rw [← hV]; exact Submodule.subset_span ⟨q, Finset.mem_coe.mpr hqV, rfl⟩
          have hq₀B : ratCastVec q₀ ∈ ratOrthoKernel B := by
            rw [← hV]; exact Submodule.subset_span ⟨q₀, Finset.mem_coe.mpr hq₀V, rfl⟩
          exact (ratOrthoKernel B).sub_mem hqB ((ratOrthoKernel B).smul_mem _ hq₀B) b hbB
      · intro v hv
        have hvB : v ∈ Submodule.span ℝ (ratCastVec '' (V : Set (Fin n → ℚ))) := by
          rw [hV]; exact fun b hb ↦ hv b (Finset.mem_insert_of_mem hb)
        have hva : evalRatLinear a v = 0 := hv a (Finset.mem_insert_self a B)
        let linA : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
          { toFun := evalRatLinear a
            map_add' := evalRatLinear_add_right a
            map_smul' := fun c x ↦ evalRatLinear_smul_right a c x }
        let proj : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
          LinearMap.id - ((dot q₀ : ℝ)⁻¹ • linA).smulRight (ratCastVec q₀)
        have hproj_v : proj v = v := by simp [proj, linA, hva]
        rw [← hproj_v]
        refine Submodule.span_induction (p := fun w _ ↦ proj w ∈
          Submodule.span ℝ (ratCastVec '' (V' : Set (Fin n → ℚ)))) ?_ (by simp)
          (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
          (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hvB
        rintro _ ⟨q, hqV, rfl⟩
        rw [show proj (ratCastVec q) = ratCastVec (q - (dot q / dot q₀) • q₀) by
          rw [hcast_proj]; simp [proj, linA, hdot_cast, div_eq_mul_inv, mul_comm]]
        exact Submodule.subset_span
          ⟨_, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hqV)), rfl⟩

/-- Definition 6.3 (`\label{eq:principal-directions}`): a finite set $V \subseteq \mathbb{Q}^n$ is a
set of principal directions for $X \subseteq \mathbb{R}^n$ if for every $X$-nonsingular point
$x \in \mathbb{R}^n$ and every $I \subseteq \{1, \dots, n\}$, some subset $V' \subseteq V$ spans
$\mathrm{Str}_X(x) \cap Q_I$. -/
def IsPrincipalDirections {n : ℕ} (X : Set (Fin n → ℝ)) (V : Finset (Fin n → ℚ)) : Prop :=
  ∀ x : Fin n → ℝ, IsNonsingularPoint X x → ∀ I : Finset (Fin n),
    ∃ V' ⊆ V,
      Submodule.span ℝ ((fun q i ↦ (q i : ℝ)) '' (V' : Set (Fin n → ℚ))) =
        strataSubspace X x ⊓ canonicalSubspace I

lemma isPrincipalDirections_def {n : ℕ} (X : Set (Fin n → ℝ)) (V : Finset (Fin n → ℚ)) :
    IsPrincipalDirections X V =
      (∀ x : Fin n → ℝ, IsNonsingularPoint X x → ∀ I : Finset (Fin n),
        ∃ V' ⊆ V,
          Submodule.span ℝ ((fun q i ↦ (q i : ℝ)) '' (V' : Set (Fin n → ℚ))) =
            strataSubspace X x ⊓ canonicalSubspace I) := by rfl

@[grind =]
lemma isPrincipalDirections_iff {n : ℕ} {X : Set (Fin n → ℝ)} {V : Finset (Fin n → ℚ)} :
    IsPrincipalDirections X V ↔
      ∀ x : Fin n → ℝ, IsNonsingularPoint X x → ∀ I : Finset (Fin n),
        ∃ V' ⊆ V,
          Submodule.span ℝ ((fun q i ↦ (q i : ℝ)) '' (V' : Set (Fin n → ℚ))) =
            strataSubspace X x ⊓ canonicalSubspace I := by rfl

/-- Every $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation $X \subseteq
\mathbb{R}^n$ admits a finite set of rational principal directions $V \subseteq \mathbb{Q}^n$
(`\label{eq:principal-directions}`, via Corollary `\label{cor:Ls-cones}` and Proposition
`\label{pr:rational-basis}`). -/
theorem IsLargeDefinable.exists_isPrincipalDirections {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsLargeDefinable X) :
    ∃ V : Finset (Fin n → ℚ), IsPrincipalDirections X V := by
  classical
  rcases hX.exists_finite_localNeighborhoods with ⟨m, Θ, hΘ, hloc⟩
  choose A hA using fun j ↦ (hΘ j).exists_finset_strataSubspace_zero_eq_ker
  let normals (j : Fin m) (I : Finset (Fin n)) : Finset (Fin n → ℚ) :=
    A j ∪ I.image (fun i ↦ Pi.single i (1 : ℚ))
  choose spanSet hspanSet using fun (p : Fin m × Finset (Fin n)) ↦
    exists_finset_ratSpan_eq_ratOrthoKernel (normals p.1 p.2)
  let V : Finset (Fin n → ℚ) := Finset.univ.biUnion spanSet
  refine ⟨V, fun x _ I ↦ ?_⟩
  rcases hloc x with ⟨j, s, hs, hj⟩
  have hstr : strataSubspace X x = strataSubspace (Θ j) 0 :=
    strataSubspace_eq_strataSubspace_zero_of_local_eq hs fun t ht ↦ (hj t ht).symm
  have hker : strataSubspace (Θ j) 0 ⊓ canonicalSubspace I = ratOrthoKernel (normals j I) := by
    ext v
    change (v ∈ (strataSubspace (Θ j) 0 : Set (Fin n → ℝ)) ∧ v ∈ canonicalSubspace I) ↔
      ∀ a ∈ normals j I, evalRatLinear a v = 0
    rw [hA j, Set.mem_ofPred_eq, mem_canonicalSubspace_iff]
    simp only [normals, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hvA, hvI⟩ a (haA | ⟨i, hiI, rfl⟩)
      · exact hvA a haA
      · simp [hvI i hiI]
    · intro hv
      exact ⟨fun a haA ↦ hv a (Or.inl haA), fun i hiI ↦ by
        simpa using hv (Pi.single i 1) (Or.inr ⟨i, hiI, rfl⟩)⟩
  refine ⟨spanSet (j, I), Finset.subset_biUnion_of_mem spanSet (Finset.mem_univ (j, I)), ?_⟩
  rw [hstr, hker]
  exact hspanSet (j, I)

/-! ### Section 6.1.4: Finiteness and Rationality of Points with $\mathrm{Str}_X(x) \cap Q_I = 0$ -/

/-- Under the hypotheses of Theorem 6.1 (`\label{th:CNS}`), for every $I \subseteq \{1, \dots, n\}$
the set $\{x \in Q_I \mid \mathrm{Str}_X(x) \cap Q_I = \{0\}\}$ is finite and consists of points
with rational coordinates (base case $a = 0$, lines 1385–1389). -/
theorem finite_and_rat_of_strataSubspace_inf_eq_bot {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsLargeDefinable X) (hSing : (singularPoints X).Finite)
    (hSec : ∀ (i : Fin n) (c : ℚ), IsSmallDefinable (ratSection X i c))
    (I : Finset (Fin n)) :
    {x : Fin n → ℝ | x ∈ canonicalSubspace I ∧
      strataSubspace X x ⊓ canonicalSubspace I = ⊥}.Finite ∧
    ∀ x, x ∈ canonicalSubspace I ∧ strataSubspace X x ⊓ canonicalSubspace I = ⊥ →
      ∃ q : Fin n → ℚ, x = fun i ↦ (q i : ℝ) := by
  classical
  have hmain : ∀ k : ℕ, ∀ I : Finset (Fin n), I.card = k →
      {x : Fin n → ℝ | x ∈ canonicalSubspace I ∧
        strataSubspace X x ⊓ canonicalSubspace I = ⊥}.Finite ∧
      ∀ x, x ∈ canonicalSubspace I ∧ strataSubspace X x ⊓ canonicalSubspace I = ⊥ →
        ∃ q : Fin n → ℚ, x = fun i ↦ (q i : ℝ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro I hk
      rcases I.eq_empty_or_nonempty with rfl | hIne
      · have hEq : {x : Fin n → ℝ | x ∈ canonicalSubspace ∅ ∧
            strataSubspace X x ⊓ canonicalSubspace ∅ = ⊥} = singularPoints X := by
          ext x; simp [mem_singularPoints_iff, isSingularPoint_iff]
        exact ⟨hEq ▸ hSing, fun _ hx ↦ hX.rat_of_mem_singularPoints (hEq ▸ hx)⟩
      · set P := {x : Fin n → ℝ | x ∈ canonicalSubspace I ∧
          strataSubspace X x ⊓ canonicalSubspace I = ⊥}
        let P₁ := {x ∈ P | ∃ i ∈ I, strataSubspace X x ⊓ canonicalSubspace (I.erase i) = ⊥}
        let P₂ := {x ∈ P | ∀ i ∈ I, strataSubspace X x ⊓ canonicalSubspace (I.erase i) ≠ ⊥}
        have hP_union : P = P₁ ∪ P₂ := by
          ext x; simp only [Set.mem_union, P₁, P₂, Set.mem_sep_iff]
          by_cases h : ∃ i ∈ I, strataSubspace X x ⊓ canonicalSubspace (I.erase i) = ⊥
          · exact ⟨fun hx ↦ Or.inl ⟨hx, h⟩, fun hx ↦ hx.elim And.left And.left⟩
          · push Not at h; exact ⟨fun hx ↦ Or.inr ⟨hx, h⟩, fun hx ↦ hx.elim And.left And.left⟩
        have hP₁ : P₁.Finite ∧ ∀ x ∈ P₁, ∃ q : Fin n → ℚ, x = fun i ↦ (q i : ℝ) := by
          have hsub : P₁ ⊆ ⋃ i ∈ I, {x : Fin n → ℝ | x ∈ canonicalSubspace (I.erase i) ∧
              strataSubspace X x ⊓ canonicalSubspace (I.erase i) = ⊥} := by
            rintro x ⟨⟨hxI, _⟩, i, hiI, hbot⟩
            exact Set.mem_biUnion hiI
              ⟨canonicalSubspace_antitone (Finset.erase_subset i I) hxI, hbot⟩
          have hStep := fun i (hi : i ∈ I) ↦
            ih (I.erase i).card (hk ▸ Finset.card_erase_lt_of_mem hi) (I.erase i) rfl
          refine ⟨(I.finite_toSet.biUnion fun i hi ↦ (hStep i hi).1).subset hsub, fun x hx ↦ ?_⟩
          rcases Set.mem_iUnion₂.mp (hsub hx) with ⟨i, hiI, hxi⟩
          exact (hStep i hiI).2 x hxi
        have hP₂ : P₂.Finite ∧ ∀ x ∈ P₂, ∃ q : Fin n → ℚ, x = fun i ↦ (q i : ℝ) := by
          let J : Finset (Fin n) := Finset.univ \ I
          let e : Fin J.card ≃ ↥J := J.equivFin.symm
          let emb (y : Fin J.card → ℝ) : Fin n → ℝ :=
            fun i ↦ if hi : i ∈ J then y (e.symm ⟨i, hi⟩) else 0
          let res (x : Fin n → ℝ) : Fin J.card → ℝ := fun l ↦ x (e l).1
          have hemb_I (y : Fin J.card → ℝ) : emb y ∈ canonicalSubspace I := by
            rw [mem_canonicalSubspace_iff]; intro i hi
            simp [emb, show i ∉ J from fun hJ ↦ (Finset.mem_sdiff.mp hJ).2 hi]
          have hres_emb (y : Fin J.card → ℝ) : res (emb y) = y := by ext l; simp [res, emb, (e l).2]
          have hemb_res {x : Fin n → ℝ} (hx : x ∈ canonicalSubspace I) : emb (res x) = x := by
            ext i; by_cases hi : i ∈ J
            · simp [emb, res, hi]
            · have hiI : i ∈ I := by_contra fun hni ↦
                hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hni⟩)
              simp [emb, hi, (mem_canonicalSubspace_iff.mp hx) i hiI]
          have hres_norm (x : Fin n → ℝ) : ‖res x‖ ≤ ‖x‖ :=
            (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun l ↦ norm_le_pi_norm x (e l).1
          let Y : Set (Fin J.card → ℝ) := {y | emb y ∈ X}
          have hY_small : IsSmallDefinable Y := by
            rcases hIne with ⟨i₀, hi₀⟩
            let A : Fin n → Fin J.card → ℚ :=
              fun i ↦ if hi : i ∈ J then Pi.single (e.symm ⟨i, hi⟩) 1 else 0
            have hEq : Y = {y | (fun i ↦ evalRatLinear (A i) y + ((0 : ℚ) : ℝ)) ∈
                ratSection X i₀ 0} := by
              ext y; simp only [Y, Set.mem_ofPred_eq, mem_ratSection_iff, Rat.cast_zero, add_zero]
              have hfun (i : Fin n) : evalRatLinear (A i) y = emb y i := by
                by_cases hi : i ∈ J <;> simp [A, emb, hi]
              simp only [hfun]
              exact ⟨fun h ↦ ⟨h, (mem_canonicalSubspace_iff.mp (hemb_I y)) i₀ hi₀⟩, And.left⟩
            rw [hEq]; exact (hSec i₀ 0).preimage_ratAffine A 0
          have htoSing : ∀ x ∈ P₂, res x ∈ singularPoints Y := by
            rintro x ⟨⟨hxI, hbot⟩, hall_ne⟩
            rw [mem_singularPoints_iff, isSingularPoint_iff, Submodule.eq_bot_iff]; intro u hu
            have hex_v : ∀ i : ↥I, ∃ v : Fin n → ℝ, v ∈ strataSubspace X x ∧ v i.1 = 1 ∧
                ∀ j ∈ I, j ≠ i.1 → v j = 0 := by
              rintro ⟨i, hiI⟩
              have hne := hall_ne i hiI; rw [ne_eq, Submodule.eq_bot_iff] at hne; push Not at hne
              rcases hne with ⟨v₀, ⟨hv₀S, hv₀E⟩, hv₀_ne⟩
              have hv₀i : v₀ i ≠ 0 := fun h0 ↦ hv₀_ne <| (Submodule.mem_bot ℝ).mp <| hbot ▸
                ⟨hv₀S, mem_canonicalSubspace_iff.mpr fun j hj ↦ by
                  by_cases hji : j = i
                  · exact hji ▸ h0
                  · exact (mem_canonicalSubspace_iff.mp hv₀E) j (Finset.mem_erase.mpr ⟨hji, hj⟩)⟩
              exact ⟨(v₀ i)⁻¹ • v₀, (strataSubspace X x).smul_mem _ hv₀S, inv_mul_cancel₀ hv₀i,
                fun j hj hji ↦ by
                  simp [(mem_canonicalSubspace_iff.mp hv₀E) j (Finset.mem_erase.mpr ⟨hji, hj⟩)]⟩
            choose w hw using hex_v
            let proj (z : Fin n → ℝ) : Fin n → ℝ := z - ∑ i : ↥I, (z i.1) • w i
            have hproj_I (z : Fin n → ℝ) : proj z ∈ canonicalSubspace I := by
              rw [mem_canonicalSubspace_iff]; intro j hj
              have hsum : (∑ i : ↥I, (z i.1) • w i) j = z j := by
                rw [Finset.sum_apply, Finset.sum_eq_single ⟨j, hj⟩]
                · simp [(hw ⟨j, hj⟩).2.1]
                · rintro ⟨i, hi⟩ _ hij
                  simp [(hw ⟨i, hi⟩).2.2 j hj (fun h ↦ hij (Subtype.ext h.symm))]
                · intro h; exact (h (Finset.mem_univ _)).elim
              change z j - (∑ i : ↥I, (z i.1) • w i) j = 0; rw [hsum, sub_self]
            have hproj_id {z : Fin n → ℝ} (hz : z ∈ canonicalSubspace I) : proj z = z := by
              have h0 : ∑ i : ↥I, (z i.1) • w i = 0 :=
                Finset.sum_eq_zero fun i _ ↦ by simp [(mem_canonicalSubspace_iff.mp hz) i.1 i.2]
              change z - ∑ i : ↥I, (z i.1) • w i = z; rw [h0, sub_zero]
            have hproj_sub (z₁ z₂ : Fin n → ℝ) : proj (z₁ - z₂) = proj z₁ - proj z₂ := by
              dsimp [proj]; simp only [sub_smul, Finset.sum_sub_distrib]; abel
            have hproj_add (z₁ z₂ : Fin n → ℝ) : proj (z₁ + z₂) = proj z₁ + proj z₂ := by
              dsimp [proj]; simp only [add_smul, Finset.sum_add_distrib]; abel
            have hproj_smul (c : ℝ) (z : Fin n → ℝ) : proj (c • z) = c • proj z := by
              dsimp [proj]; simp only [mul_smul, ← Finset.smul_sum, smul_sub]
            let C : ℝ := 1 + ∑ i : ↥I, ‖w i‖
            have hC1 : 1 ≤ C :=
              le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ norm_nonneg (w i))
            have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
            have hproj_norm (d : Fin n → ℝ) : ‖proj d‖ ≤ C * ‖d‖ := by
              have hsum_le : ‖∑ i : ↥I, (d i.1) • w i‖ ≤ (∑ i : ↥I, ‖w i‖) * ‖d‖ := by
                rw [Finset.sum_mul]
                refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
                rw [norm_smul, Real.norm_eq_abs, mul_comm]
                exact mul_le_mul_of_nonneg_left
                  (by simpa [Real.norm_eq_abs] using norm_le_pi_norm d i.1) (norm_nonneg _)
              calc
                ‖proj d‖ ≤ ‖d‖ + ‖∑ i : ↥I, (d i.1) • w i‖ := norm_sub_le _ _
                _ ≤ ‖d‖ + (∑ i : ↥I, ‖w i‖) * ‖d‖ := add_le_add_right hsum_le _
                _ = C * ‖d‖ := by dsimp [C]; ring
            rcases exists_isSafeRadius X x with ⟨r₁, hr₁, hsafe⟩
            rcases isStratumAt_iff.mp (mem_strataSubspace_iff.mp hu) with ⟨r₂, hr₂, hsatY⟩
            let r : ℝ := min r₁ r₂ / (2 * C)
            have hr : 0 < r := div_pos (lt_min hr₁ hr₂) (by positivity)
            have hCr : ∀ q ∈ Metric.ball x r, C * ‖q - x‖ < min r₁ r₂ / 2 := fun q hq ↦ by
              calc
                C * ‖q - x‖ < C * r := mul_lt_mul_of_pos_left
                  (by simpa [Metric.mem_ball, dist_eq_norm] using hq) hC_pos
                _ = min r₁ r₂ / 2 := by dsimp [r]; field_simp [ne_of_gt hC_pos]
            have hemb_str : emb u ∈ strataSubspace X x := by
              rw [mem_strataSubspace_iff, isStratumAt_iff]
              refine ⟨r, hr, ball_inter_lineHull_subset_iff.mpr fun z hz α hzα ↦ ?_⟩
              have hstep_proj : ∀ q ∈ Metric.ball x r, (q ∈ X ↔ proj q ∈ X) := fun q hq ↦ by
                have hq_lt := hCr q hq
                have hqx_le : ‖q - x‖ ≤ C * ‖q - x‖ := le_mul_of_one_le_left (norm_nonneg _) hC1
                have hq_r₁ : q ∈ Metric.ball x r₁ := by
                  rw [Metric.mem_ball, dist_eq_norm]; linarith [min_le_left r₁ r₂]
                have hpq_r₁ : proj q ∈ Metric.ball x r₁ := by
                  rw [Metric.mem_ball, dist_eq_norm, ← hproj_id hxI, ← hproj_sub]
                  linarith [hproj_norm (q - x), min_le_left r₁ r₂]
                have hdiff_str : q - proj q ∈ strataSubspace X x := by
                  rw [show q - proj q = ∑ i : ↥I, (q i.1) • w i by dsimp [proj]; abel]
                  exact Submodule.sum_mem _ fun i _ ↦ (strataSubspace X x).smul_mem _ (hw i).1
                simpa using (ball_inter_lineHull_subset_iff.mp
                  ((isSafeRadius_iff.mp hsafe).2 (q - proj q) hdiff_str)
                  (proj q) hpq_r₁ 1 (by simpa using hq_r₁)).symm
              have hp_add : proj (z + α • emb u) = proj z + α • emb u := by
                rw [hproj_add, hproj_smul, hproj_id (hemb_I u)]
              have hres_add : res (proj z + α • emb u) = res (proj z) + α • u := by
                ext l; simp [res, emb, (e l).2]
              have hpz_Y : res (proj z) ∈ Metric.ball (res x) r₂ := by
                rw [Metric.mem_ball, dist_eq_norm, show res (proj z) - res x =
                  res (proj (z - x)) by rw [hproj_sub, hproj_id hxI]; rfl]
                linarith [hres_norm (proj (z - x)), hproj_norm (z - x), hCr z hz,
                  min_le_right r₁ r₂]
              have hpzα_Y : res (proj z) + α • u ∈ Metric.ball (res x) r₂ := by
                rw [← hres_add, ← hp_add, Metric.mem_ball, dist_eq_norm,
                  show res (proj (z + α • emb u)) - res x = res (proj (z + α • emb u - x)) by
                    rw [hproj_sub, hproj_id hxI]; rfl]
                linarith [hres_norm (proj (z + α • emb u - x)),
                  hproj_norm (z + α • emb u - x), hCr _ hzα, min_le_right r₁ r₂]
              have hY_iff := ball_inter_lineHull_subset_iff.mp hsatY (res (proj z)) hpz_Y α hpzα_Y
              have hp1 : proj z ∈ X ↔ res (proj z) ∈ Y := by
                change proj z ∈ X ↔ emb (res (proj z)) ∈ X; rw [hemb_res (hproj_I z)]
              have hp2 : proj (z + α • emb u) ∈ X ↔ res (proj z) + α • u ∈ Y := by
                rw [hp_add, ← hres_add]
                change proj z + α • emb u ∈ X ↔ emb (res (proj z + α • emb u)) ∈ X
                rw [hemb_res ((canonicalSubspace I).add_mem (hproj_I z)
                  ((canonicalSubspace I).smul_mem α (hemb_I u)))]
              exact (hstep_proj z hz).trans
                (hp1.trans (hY_iff.trans (hp2.symm.trans (hstep_proj _ hzα).symm)))
            have hemb0 : emb u = 0 := (Submodule.mem_bot ℝ).mp (hbot ▸ ⟨hemb_str, hemb_I u⟩)
            rw [← hres_emb u, hemb0]; rfl
          refine ⟨Set.Finite.of_finite_image (f := res)
            (hY_small.finite_singularPoints.subset (t := res '' P₂) ?_) ?_, fun x hx ↦ ?_⟩
          · rintro _ ⟨x, hx, rfl⟩; exact htoSing x hx
          · intro x₁ hx₁ x₂ hx₂ hEq; rw [← hemb_res hx₁.1.1, ← hemb_res hx₂.1.1, hEq]
          · rcases hY_small.rat_of_mem_singularPoints (htoSing x hx) with ⟨qJ, hqJ⟩
            refine ⟨fun i ↦ if hi : i ∈ J then qJ (e.symm ⟨i, hi⟩) else 0, ?_⟩
            rw [← hemb_res hx.1.1, hqJ]; ext i; by_cases hi : i ∈ J <;> simp [emb, hi]
        refine ⟨hP_union ▸ hP₁.1.union hP₂.1, fun x hx ↦ ?_⟩
        have hxU : x ∈ P₁ ∪ P₂ := hP_union ▸ (hx : x ∈ P)
        exact hxU.elim (hP₁.2 x) (hP₂.2 x)
  exact hmain I.card I rfl

/-- If a point $y$ is $w$-adjacent to a $\sim_X$-class $E$ of an
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation $X$, then
$w \in \mathrm{Str}_X(E)$. -/
lemma mem_classStrataSubspace_of_isPointDirAdjacent {n : ℕ} {X E : Set (Fin n → ℝ)}
    {w y : Fin n → ℝ} (hX : IsLargeDefinable X) (hE : IsNeighborhoodClass X E)
    (hAdj : IsPointDirAdjacent E w y) :
    w ∈ classStrataSubspace X E := by
  by_cases hw0 : w = 0
  · subst hw0; exact (classStrataSubspace X E).zero_mem
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  rcases isPointDirAdjacent_iff.mp hAdj with ⟨ε, hε, hray⟩
  let p : Fin n → ℝ := y + (ε / 2) • w
  have hpE : p ∈ E := hray (ε / 2) (half_pos hε) (half_le_self (le_of_lt hε))
  rcases hX.exists_finite_localNeighborhoods with ⟨_, Θ, hΘ, hloc⟩
  rcases hloc p with ⟨j, s, hs, hj⟩
  let t₀ : ℝ := min (ε / 4) (s / (4 * ‖w‖))
  have ht₀ : 0 < t₀ := lt_min (by positivity) (by positivity)
  have hpt₀_E : p + t₀ • w ∈ E := by
    rw [show p + t₀ • w = y + (ε / 2 + t₀) • w by dsimp [p]; rw [add_smul, add_assoc]]
    exact hray (ε / 2 + t₀) (by positivity) (by linarith [min_le_left (ε / 4) (s / (4 * ‖w‖))])
  rcases sameNeighborhood_iff.mp (hE.sameNeighborhood_of_mem hpE hpt₀_E) with ⟨r₁, hr₁, hsim⟩
  let r : ℝ := min r₁ (s / 2)
  have hr : 0 < r := lt_min hr₁ (half_pos hs)
  have ht₀w_lt : ‖t₀ • w‖ < s / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht₀]
    calc
      t₀ * ‖w‖ ≤ s / (4 * ‖w‖) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hw_pos)
      _ = s / 4 := by field_simp [ne_of_gt hw_pos]
      _ < s / 2 := by linarith
  have hshift_small (z : Fin n → ℝ) (hz : ‖z‖ < r) : z ∈ Θ j ↔ z + t₀ • w ∈ Θ j := by
    have hz_s : ‖z‖ < s :=
      lt_of_lt_of_le hz (le_trans (min_le_right _ _) (half_le_self (le_of_lt hs)))
    have hzw_s : ‖t₀ • w + z‖ < s := by
      linarith [norm_add_le (t₀ • w) z, lt_of_lt_of_le hz (min_le_right _ _)]
    rw [hj z hz_s, hsim z (lt_of_lt_of_le hz (min_le_left _ _)),
      show p + t₀ • w + z = p + (t₀ • w + z) by abel, ← hj _ hzw_s, add_comm (t₀ • w) z]
  let M (u : Fin n → ℝ) : ℝ := t₀ * (‖u‖ + 1) / r
  have hlarge (u : Fin n → ℝ) (β : ℝ) (hβ : M u ≤ β) : u ∈ Θ j ↔ u + β • w ∈ Θ j := by
    have hβ_pos : 0 < β := lt_of_lt_of_le (by dsimp [M]; positivity) hβ
    let δ : ℝ := t₀ / β
    have hδ_pos : 0 < δ := div_pos ht₀ hβ_pos
    have h1 : δ ≤ r / (‖u‖ + 1) := by
      rw [div_le_div_iff₀ hβ_pos (by positivity)]; linarith [(div_le_iff₀ hr).mp hβ]
    have hδu_lt : ‖δ • u‖ < r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
      calc
        δ * ‖u‖ ≤ r / (‖u‖ + 1) * ‖u‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ < r / (‖u‖ + 1) * (‖u‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
        _ = r := div_mul_cancel₀ _ (by positivity)
    have hscale : δ⁻¹ • (δ • u + t₀ • w) = u + β • w := by
      rw [smul_add, inv_smul_smul₀ (ne_of_gt hδ_pos), smul_smul]
      congr 2; dsimp [δ]; field_simp [ne_of_gt ht₀, ne_of_gt hβ_pos]
    rw [← (hΘ j).smul_mem_iff hδ_pos u, hshift_small (δ • u) hδu_lt,
      ← (hΘ j).smul_mem_iff (inv_pos.mpr hδ_pos), hscale]
  rw [hE.classStrataSubspace_eq hpE,
    strataSubspace_eq_strataSubspace_zero_of_local_eq hs fun t ht ↦ (hj t ht).symm,
    (hΘ j).mem_strataSubspace_zero_iff]
  intro u α
  let β : ℝ := max (M u - α) (M (u + α • w))
  have h1 := hlarge u (α + β) (by dsimp [β]; linarith [le_max_left (M u - α) (M (u + α • w))])
  have h2 := hlarge (u + α • w) β (le_max_right _ _)
  rw [add_assoc, ← add_smul] at h2; exact h2.trans h1.symm

/-- Closure of $\langle \mathbb{R}, +, <, 1 \rangle$-definability under rational-ray open-interval
avoidance and endpoint hitting (`\chi_v` schema in the proof of Theorem 6.1, line 1484). -/
lemma isSmallDefinable_chiDir {n : ℕ} (v : Fin n → ℚ)
    {ιZ ιA ιB : Type*} [Finite ιZ] [Finite ιA] [Finite ιB]
    (Z : ιZ → Set (Fin n → ℝ)) (A : ιA → Set (Fin n → ℝ)) (B : ιB → Set (Fin n → ℝ))
    (hZ : ∀ j, IsSmallDefinable (Z j))
    (hA : ∀ j, IsSmallDefinable (A j)) (hB : ∀ j, IsSmallDefinable (B j)) :
    IsSmallDefinable {x : Fin n → ℝ | ∃ α : ℝ, ∃ β : ℝ, α < 0 ∧ 0 < β ∧
      (∀ γ : ℝ, α < γ ∧ γ < β → ∀ j, x + γ • (fun i ↦ (v i : ℝ)) ∉ Z j) ∧
      ((∃ j, x + α • (fun i ↦ (v i : ℝ)) ∈ A j) ∨
       (∃ j, x + β • (fun i ↦ (v i : ℝ)) ∈ B j))} := by
  have hshift {m : ℕ} (hm : n ≤ m) (idx : Fin m) (S : Set (Fin n → ℝ)) (hS : IsSmallDefinable S) :
      IsSmallDefinable {w : Fin m → ℝ |
        (fun i : Fin n ↦ w (Fin.castLE hm i)) + w idx • (fun i ↦ (v i : ℝ)) ∈ S} := by
    let M : Fin n → Fin m → ℚ := fun i ↦ Pi.single (Fin.castLE hm i) 1 + (v i) • Pi.single idx 1
    convert hS.preimage_ratAffine M 0 using 1; ext w; simp only [Set.mem_ofPred_eq]
    exact iff_of_eq (congr rfl (funext fun i ↦ by simp [M, mul_comm]))
  let idxα2 : Fin (n + 2) := ⟨n, by omega⟩
  let idxβ2 : Fin (n + 2) := Fin.last (n + 1)
  let idxα3 : Fin (n + 3) := idxα2.castSucc
  let idxβ3 : Fin (n + 3) := idxβ2.castSucc
  let idxγ3 : Fin (n + 3) := Fin.last (n + 2)
  have hlt1 : IsSmallDefinable {w : Fin (n + 3) → ℝ | w idxα3 < w idxγ3} := by
    convert isSmallDefinable_ratStrictHalfSpace
      (Pi.single idxα3 (1 : ℚ) - Pi.single idxγ3 1) 0 using 1; ext w; simp
  have hlt2 : IsSmallDefinable {w : Fin (n + 3) → ℝ | w idxγ3 < w idxβ3} := by
    convert isSmallDefinable_ratStrictHalfSpace
      (Pi.single idxγ3 (1 : ℚ) - Pi.single idxβ3 1) 0 using 1; ext w; simp
  have hnotZ := isSmallDefinable_iInter_of_finite fun j ↦
    (hshift (show n ≤ n + 3 by omega) idxγ3 (Z j) (hZ j)).compl
  have hγ_body : IsSmallDefinable {w : Fin (n + 3) → ℝ |
      w idxα3 < w idxγ3 ∧ w idxγ3 < w idxβ3 →
        ∀ j, (fun i : Fin n ↦ w (Fin.castLE (by omega) i)) +
          w idxγ3 • (fun i ↦ (v i : ℝ)) ∉ Z j} := by
    convert (hlt1.inter hlt2).compl.union hnotZ using 1; ext w; simp [imp_iff_not_or]
  have hAllγ : IsSmallDefinable {u : Fin (n + 2) → ℝ |
      ∀ γ : ℝ, u idxα2 < γ ∧ γ < u idxβ2 →
        ∀ j, (fun i : Fin n ↦ u (Fin.castLE (by omega) i)) +
          γ • (fun i ↦ (v i : ℝ)) ∉ Z j} := by
    convert hγ_body.compl.projLast.compl using 1
    ext u
    have hcast_u (γ : ℝ) (i : Fin n) :
        (Fin.snoc u γ : Fin (n + 3) → ℝ) (Fin.castLE (by omega) i) = u (Fin.castLE (by omega) i) :=
      @Fin.snoc_castSucc (n + 2) (fun _ ↦ ℝ) γ u (Fin.castLE (by omega) i)
    simp [idxα3, idxβ3, idxγ3, hcast_u]
  have hα_neg : IsSmallDefinable {u : Fin (n + 2) → ℝ | u idxα2 < 0} := by
    convert isSmallDefinable_ratStrictHalfSpace (Pi.single idxα2 (1 : ℚ)) 0 using 1; ext u; simp
  have hβ_pos : IsSmallDefinable {u : Fin (n + 2) → ℝ | 0 < u idxβ2} := by
    convert isSmallDefinable_ratStrictHalfSpace (-Pi.single idxβ2 (1 : ℚ)) 0 using 1; ext u; simp
  have hAB := (isSmallDefinable_iUnion_of_finite fun j ↦ hshift (by omega) idxα2 (A j) (hA j)).union
    (isSmallDefinable_iUnion_of_finite fun j ↦ hshift (by omega) idxβ2 (B j) (hB j))
  convert (hα_neg.inter (hβ_pos.inter (hAllγ.inter hAB))).projLast.projLast using 1
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion]
  refine exists_congr fun α ↦ exists_congr fun β ↦ ?_
  have hcast2_x (i : Fin n) :
      (Fin.snoc (Fin.snoc x α) β : Fin (n + 2) → ℝ) (Fin.castLE (by omega) i) = x i := by
    change (Fin.snoc (Fin.snoc x α) β : Fin (n + 2) → ℝ)
      (Fin.castLE (by omega) i : Fin (n + 1)).castSucc = x i
    rw [Fin.snoc_castSucc]; exact @Fin.snoc_castSucc n (fun _ ↦ ℝ) α x i
  have hcast2_α : (Fin.snoc (Fin.snoc x α) β : Fin (n + 2) → ℝ) idxα2 = α := by
    rw [show idxα2 = (Fin.last n).castSucc by ext; simp [idxα2], Fin.snoc_castSucc, Fin.snoc_last]
  have hcast2_β : (Fin.snoc (Fin.snoc x α) β : Fin (n + 2) → ℝ) idxβ2 = β := by simp [idxβ2]
  simp only [hcast2_x, hcast2_α, hcast2_β]

end Papers.arxiv_2002_04282
