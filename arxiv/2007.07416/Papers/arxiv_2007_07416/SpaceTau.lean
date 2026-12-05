module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Wu, Jingming Zhu, Taras Radul, "On
   metric spaces with given transfinite asymptotic dimensions", arXiv:2007.07416v4,
   https://arxiv.org/abs/2007.07416. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Dimension.CubePartition
public import Papers.arxiv_2007_07416.FamilyRank

/-!
# Witness Subspaces `X_τ` and Non-Coverability (Lemma 3.7 & Proposition 3.2)

This module formalizes:
1. Non-strict `r`-disjointness `IsNonStrictScaleDisjointFamily` (`d(U, V) ≥ r`, matching
   `main.tex:126`), the non-strict Radul families `trasdimFamilyNonStrict` and
   `trasdimTwoFamilyNonStrict`, the non-strict complementary-finite asymptotic dimension predicate
   `HasCoasdimLESetNonStrict`, and proofs that `Metric.trasdim` and `Metric.coasdim` are
   invariant under switching between non-strict and strict `r`-disjointness.
2. **Lemma 3.7** (`partition2`), the iterated `ε`-partition lemma on `[0, B]^n` under non-strict
   `ε`-disjointness.
3. The finite-dimensional bounded-defect lattice spaces `X_τ` (`SpaceTau τ`) for
   `τ ∈ shiftedFamilyS ξ` (`S_ξ[L]`), and **Proposition 3.2**
   (`mem_trasdimTwoFamilyNonStrict_spaceTau`, with strict-disjointness corollary
   `mem_trasdimTwoFamily_spaceTau`) of Wu--Zhu--Radul (`arXiv:2007.07416v4`, §3.2).

## Main declarations

- `Papers.arxiv_2007_07416.IsNonStrictScaleDisjointFamily`,
  `Papers.arxiv_2007_07416.trasdimFamilyNonStrict`,
  `Papers.arxiv_2007_07416.trasdimTwoFamilyNonStrict`,
  `Papers.arxiv_2007_07416.ord_trasdimFamilyNonStrict_eq_trasdim`,
  `Papers.arxiv_2007_07416.ord_trasdimTwoFamilyNonStrict_eq_trasdim`,
  `Papers.arxiv_2007_07416.HasCoasdimLESetNonStrict`,
  `Papers.arxiv_2007_07416.hasCoasdimLESetNonStrict_iff_hasCoasdimLESet`,
  `Papers.arxiv_2007_07416.hasCoasdimLENonStrict_iff_hasCoasdimLE`: non-strict `r`-disjointness
  (`d(U, V) ≥ r`) and invariance of `Metric.trasdim` and `Metric.coasdim`.
- `Papers.arxiv_2007_07416.partition2`: **Lemma 3.7**, iterated `ε`-partition lemma on `[0, B]^n`
  for non-strict `ε`-disjoint `(B / 3)`-bounded families.
- `Papers.arxiv_2007_07416.tauElem`, `Papers.arxiv_2007_07416.tauExp`,
  `Papers.arxiv_2007_07416.spaceTauSet`, `Papers.arxiv_2007_07416.SpaceTau`: sorted element
  extraction, dyadic exponent `k_p = t_p - 2`, and the witness subspace
  `X_τ ⊆ (Fin τ.card → ℤ)` equipped with the induced `ℓ^∞` sup-metric.
- `Papers.arxiv_2007_07416.mem_trasdimTwoFamilyNonStrict_spaceTau` and
  `Papers.arxiv_2007_07416.mem_trasdimTwoFamily_spaceTau`: **Proposition 3.2**, proving
  `τ ∈ trasdimTwoFamilyNonStrict (SpaceTau τ)` (and hence
  `τ ∈ Metric.trasdimTwoFamily (SpaceTau τ)`) for every `τ ∈ shiftedFamilyS ξ` via iterated
  cubical grid `ε`-partition replacement and Engelking's cube partition theorem.

## Source correspondence

- `main.tex` (`arXiv:2007.07416v4`), Section 2 (`126, 221–228, 253`) and Section 3.2 (`482–600`).
- Non-strict `r`-disjointness (`126`): `Papers.arxiv_2007_07416.IsNonStrictScaleDisjointFamily`.
- Lemma 3.7 (`498–503`): `Papers.arxiv_2007_07416.partition2`.
- Definition of `X_τ` (`548–552`): `Papers.arxiv_2007_07416.spaceTauSet`,
  `Papers.arxiv_2007_07416.SpaceTau`.
- Proposition 3.2 (`554–557`): `Papers.arxiv_2007_07416.mem_trasdimTwoFamilyNonStrict_spaceTau`,
  `Papers.arxiv_2007_07416.mem_trasdimTwoFamily_spaceTau`.

## Formalization notes

- `PaperLib`'s `Metric.IsScaleDisjointFamily` uses strict inequality `r < dist x y`, whereas
  `main.tex:126` defines `r`-disjointness via non-strict `d(U, V) ≥ r`. This module formalizes
  Lemma 3.7 and Proposition 3.2 directly under non-strict `r`-disjointness
  (`IsNonStrictScaleDisjointFamily`) and proves that `Metric.trasdim` and `Metric.coasdim` are
  identical under both conventions; see `README.md`.
-/

@[expose] public section

open Set Finset

namespace Papers.arxiv_2007_07416

/-! ### 1. Non-Strict `r`-Disjointness and Invariance of `trasdim` / `coasdim` -/

/-- Non-strict `r`-disjointness (`main.tex:126`): distinct members `U ≠ V` of `𝒰` satisfy
`r ≤ dist x y` for all `x ∈ U` and `y ∈ V` (equivalently `d(U, V) ≥ r`). -/
def IsNonStrictScaleDisjointFamily {X : Type*} [PseudoMetricSpace X] (r : ℝ)
    (𝒰 : Set (Set X)) : Prop :=
  𝒰.Pairwise fun U V ↦ ∀ x ∈ U, ∀ y ∈ V, r ≤ dist x y

/-- Definitional unfolding of `IsNonStrictScaleDisjointFamily`. -/
theorem isNonStrictScaleDisjointFamily_def {X : Type*} [PseudoMetricSpace X] (r : ℝ)
    (𝒰 : Set (Set X)) :
    IsNonStrictScaleDisjointFamily r 𝒰 ↔
      𝒰.Pairwise fun U V ↦ ∀ x ∈ U, ∀ y ∈ V, r ≤ dist x y := Iff.rfl

/-- Every strict `r`-disjoint family (`Metric.IsScaleDisjointFamily r 𝒰`) is non-strict
`r`-disjoint. -/
theorem IsNonStrictScaleDisjointFamily.of_isScaleDisjointFamily {X : Type*} [PseudoMetricSpace X]
    {r : ℝ} {𝒰 : Set (Set X)} (h : Metric.IsScaleDisjointFamily r 𝒰) :
    IsNonStrictScaleDisjointFamily r 𝒰 :=
  fun _ hU _ hV hne x hx y hy ↦ (h hU hV hne x hx y hy).le

/-- Non-strict `r`-disjointness implies strict `r'`-disjointness for every `r' < r`. -/
theorem IsNonStrictScaleDisjointFamily.isScaleDisjointFamily_of_lt {X : Type*}
    [PseudoMetricSpace X] {r' r : ℝ} {𝒰 : Set (Set X)} (hrr : r' < r)
    (h : IsNonStrictScaleDisjointFamily r 𝒰) :
    Metric.IsScaleDisjointFamily r' 𝒰 :=
  fun _ hU _ hV hne x hx y hy ↦ lt_of_lt_of_le hrr (h hU hV hne x hx y hy)

/-- Non-strict `r`-disjointness is antimonotone in `r`. -/
theorem IsNonStrictScaleDisjointFamily.anti_radius {X : Type*} [PseudoMetricSpace X]
    {r' r : ℝ} {𝒰 : Set (Set X)} (hrr : r' ≤ r) (h : IsNonStrictScaleDisjointFamily r 𝒰) :
    IsNonStrictScaleDisjointFamily r' 𝒰 :=
  fun _ hU _ hV hne x hx y hy ↦ hrr.trans (h hU hV hne x hx y hy)

/-- Radul's finset family `A(X, d)` using `main.tex:126`'s non-strict `i`-disjointness
(`d(U, V) ≥ i`). -/
def trasdimFamilyNonStrict (X : Type*) [PseudoMetricSpace X] : Set (Finset ℕ) :=
  {σ : Finset ℕ | σ.Nonempty ∧ ¬ ∃ (D : ℝ) (_ : 0 ≤ D) (𝒰 : σ → Set (Set X)),
    (∀ i, Metric.IsBoundedCover D (𝒰 i)) ∧
    (∀ i, IsNonStrictScaleDisjointFamily (i.1 : ℝ) (𝒰 i)) ∧
    (Set.univ : Set X) ⊆ ⋃ i : σ, ⋃₀ (𝒰 i)}

/-- Definitional unfolding of `trasdimFamilyNonStrict`. -/
theorem trasdimFamilyNonStrict_def (X : Type*) [PseudoMetricSpace X] :
    trasdimFamilyNonStrict X =
      {σ : Finset ℕ | σ.Nonempty ∧ ¬ ∃ (D : ℝ) (_ : 0 ≤ D) (𝒰 : σ → Set (Set X)),
        (∀ i, Metric.IsBoundedCover D (𝒰 i)) ∧
        (∀ i, IsNonStrictScaleDisjointFamily (i.1 : ℝ) (𝒰 i)) ∧
        (Set.univ : Set X) ⊆ ⋃ i : σ, ⋃₀ (𝒰 i)} := rfl

/-- Radul's dyadic-scale finset family `A₂(X, d)` using `main.tex:126`'s non-strict
`2^i`-disjointness (`d(U, V) ≥ 2^i`). -/
def trasdimTwoFamilyNonStrict (X : Type*) [PseudoMetricSpace X] : Set (Finset ℕ) :=
  {σ : Finset ℕ | σ.Nonempty ∧ ¬ ∃ (D : ℝ) (_ : 0 ≤ D) (𝒰 : σ → Set (Set X)),
    (∀ i, Metric.IsBoundedCover D (𝒰 i)) ∧
    (∀ i, IsNonStrictScaleDisjointFamily ((2 : ℝ) ^ i.1) (𝒰 i)) ∧
    (Set.univ : Set X) ⊆ ⋃ i : σ, ⋃₀ (𝒰 i)}

/-- Definitional unfolding of `trasdimTwoFamilyNonStrict`. -/
theorem trasdimTwoFamilyNonStrict_def (X : Type*) [PseudoMetricSpace X] :
    trasdimTwoFamilyNonStrict X =
      {σ : Finset ℕ | σ.Nonempty ∧ ¬ ∃ (D : ℝ) (_ : 0 ≤ D) (𝒰 : σ → Set (Set X)),
        (∀ i, Metric.IsBoundedCover D (𝒰 i)) ∧
        (∀ i, IsNonStrictScaleDisjointFamily ((2 : ℝ) ^ i.1) (𝒰 i)) ∧
        (Set.univ : Set X) ⊆ ⋃ i : σ, ⋃₀ (𝒰 i)} := rfl

/-- Non-strict membership in `trasdimFamilyNonStrict X` implies strict membership in
`Metric.trasdimFamily X`. -/
theorem trasdimFamilyNonStrict_subset_trasdimFamily (X : Type*) [PseudoMetricSpace X] :
    trasdimFamilyNonStrict X ⊆ Metric.trasdimFamily X := by
  intro σ hσ
  rw [Metric.trasdimFamily_def, Metric.mem_trasdimFamilySet_iff_no_ambient]
  exact ⟨hσ.1, fun ⟨D, hD, 𝒰, hBdd, hDisj, hCov⟩ ↦
    hσ.2 ⟨D, hD, 𝒰, hBdd, fun i ↦ .of_isScaleDisjointFamily (hDisj i), hCov⟩⟩

/-- Non-strict membership in `trasdimTwoFamilyNonStrict X` implies strict membership in
`Metric.trasdimTwoFamily X`. -/
theorem trasdimTwoFamilyNonStrict_subset_trasdimTwoFamily (X : Type*) [PseudoMetricSpace X] :
    trasdimTwoFamilyNonStrict X ⊆ Metric.trasdimTwoFamily X := by
  intro σ hσ
  rw [Metric.trasdimTwoFamily_def, Metric.mem_trasdimTwoFamilySet_iff_no_ambient]
  exact ⟨hσ.1, fun ⟨D, hD, 𝒰, hBdd, hDisj, hCov⟩ ↦
    hσ.2 ⟨D, hD, 𝒰, hBdd, fun i ↦ .of_isScaleDisjointFamily (hDisj i), hCov⟩⟩

/-- Invariance of `trasdim` under non-strict vs. strict `r`-disjointness:
`Borst.ord (trasdimFamilyNonStrict X) = Metric.trasdim X`. -/
theorem ord_trasdimFamilyNonStrict_eq_trasdim (X : Type*) [PseudoMetricSpace X] :
    Borst.ord (trasdimFamilyNonStrict X) = Metric.trasdim X := by
  rw [Metric.trasdim_def, Metric.trasdimSet_def, ← Metric.trasdimFamily_def]
  refine le_antisymm (Borst.ord_mono (trasdimFamilyNonStrict_subset_trasdimFamily X)) ?_
  refine Borst.ord_le_of_embedding ⟨(· + 1), Nat.succ_injective⟩ fun σ hσ hσne ↦ ?_
  rw [Metric.trasdimFamily_def, Metric.mem_trasdimFamilySet_iff_no_ambient] at hσ
  refine ⟨hσne.map, fun ⟨D, hD, 𝒰, hBdd, hDisj, hCov⟩ ↦ hσ.2 ?_⟩
  refine ⟨D, hD, fun i ↦ 𝒰 ⟨i.1 + 1, Finset.mem_map_of_mem _ i.2⟩,
    fun i ↦ hBdd ⟨i.1 + 1, Finset.mem_map_of_mem _ i.2⟩,
    fun i ↦ (hDisj ⟨i.1 + 1, Finset.mem_map_of_mem _ i.2⟩).isScaleDisjointFamily_of_lt
      (by exact_mod_cast Nat.lt_succ_self i.1), fun x hx ↦ ?_⟩
  obtain ⟨j, U, hU, hxU⟩ := Set.mem_iUnion.mp (hCov hx)
  obtain ⟨k, hkσ, hkj⟩ := Finset.mem_map.mp j.2
  refine Set.mem_iUnion.mpr ⟨⟨k, hkσ⟩, U, ?_, hxU⟩
  dsimp only; convert hU using 2; exact Subtype.ext hkj

/-- Invariance of dyadic-scale `trasdim` under non-strict vs. strict `r`-disjointness:
`Borst.ord (trasdimTwoFamilyNonStrict X) = Metric.trasdim X`. -/
theorem ord_trasdimTwoFamilyNonStrict_eq_trasdim (X : Type*) [PseudoMetricSpace X] :
    Borst.ord (trasdimTwoFamilyNonStrict X) = Metric.trasdim X := by
  rw [Metric.trasdim_eq_ord_trasdimTwoFamily X]
  refine le_antisymm (Borst.ord_mono (trasdimTwoFamilyNonStrict_subset_trasdimTwoFamily X)) ?_
  refine Borst.ord_le_of_embedding ⟨(· + 1), Nat.succ_injective⟩ fun σ hσ hσne ↦ ?_
  rw [Metric.trasdimTwoFamily_def, Metric.mem_trasdimTwoFamilySet_iff_no_ambient] at hσ
  refine ⟨hσne.map, fun ⟨D, hD, 𝒰, hBdd, hDisj, hCov⟩ ↦ hσ.2 ?_⟩
  refine ⟨D, hD, fun i ↦ 𝒰 ⟨i.1 + 1, Finset.mem_map_of_mem _ i.2⟩,
    fun i ↦ hBdd ⟨i.1 + 1, Finset.mem_map_of_mem _ i.2⟩,
    fun i ↦ (hDisj ⟨i.1 + 1, Finset.mem_map_of_mem _ i.2⟩).isScaleDisjointFamily_of_lt
      (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self i.1)), fun x hx ↦ ?_⟩
  obtain ⟨j, U, hU, hxU⟩ := Set.mem_iUnion.mp (hCov hx)
  obtain ⟨k, hkσ, hkj⟩ := Finset.mem_map.mp j.2
  refine Set.mem_iUnion.mpr ⟨⟨k, hkσ⟩, U, ?_, hxU⟩
  dsimp only; convert hU using 2; exact Subtype.ext hkj

/-- Wu--Zhu's inductive predicate `coasdim(S) ≤ γ` formulated with `main.tex:126`'s non-strict
`r`-disjointness (`d(U, V) ≥ r`). -/
def HasCoasdimLESetNonStrict {X : Type*} [PseudoMetricSpace X] (S : Set X) (γ : Ordinal.{0}) :
    Prop :=
  ∀ r : ℝ, 0 < r → ∃ D : ℝ, 0 ≤ D ∧ ∃ 𝒰 : Fin (Ordinal.natPart γ + 1) → Set (Set X),
    (∀ i, ∀ U ∈ 𝒰 i, U ⊆ S) ∧ (∀ i, Metric.IsBoundedCover D (𝒰 i)) ∧
    (∀ i, IsNonStrictScaleDisjointFamily r (𝒰 i)) ∧
    let R := S \ ⋃ i, ⋃₀ (𝒰 i)
    if Ordinal.limitPart γ = 0 then R = ∅
    else ∃ β : Set.Iio (Ordinal.limitPart γ), HasCoasdimLESetNonStrict R β.1
termination_by γ
decreasing_by exact lt_of_lt_of_le β.2 (Ordinal.limitPart_le γ)

/-- Unfolding characterization of `HasCoasdimLESetNonStrict`. -/
theorem hasCoasdimLESetNonStrict_def {X : Type*} [PseudoMetricSpace X] (S : Set X)
    (γ : Ordinal.{0}) :
    HasCoasdimLESetNonStrict S γ ↔
      ∀ r : ℝ, 0 < r → ∃ D : ℝ, 0 ≤ D ∧ ∃ 𝒰 : Fin (Ordinal.natPart γ + 1) → Set (Set X),
        (∀ i, ∀ U ∈ 𝒰 i, U ⊆ S) ∧ (∀ i, Metric.IsBoundedCover D (𝒰 i)) ∧
        (∀ i, IsNonStrictScaleDisjointFamily r (𝒰 i)) ∧
        let R := S \ ⋃ i, ⋃₀ (𝒰 i)
        if Ordinal.limitPart γ = 0 then R = ∅
        else ∃ β < Ordinal.limitPart γ, HasCoasdimLESetNonStrict R β := by
  conv_lhs => unfold HasCoasdimLESetNonStrict
  simp [Set.mem_Iio]

/-- Invariance of `HasCoasdimLESet` under non-strict vs. strict `r`-disjointness:
`HasCoasdimLESetNonStrict S γ ↔ Metric.HasCoasdimLESet S γ`. -/
theorem hasCoasdimLESetNonStrict_iff_hasCoasdimLESet {X : Type*} [PseudoMetricSpace X]
    (S : Set X) (γ : Ordinal.{0}) :
    HasCoasdimLESetNonStrict S γ ↔ Metric.HasCoasdimLESet S γ := by
  induction γ using WellFoundedLT.induction generalizing S with
  | ind γ ih =>
    rw [hasCoasdimLESetNonStrict_def, Metric.hasCoasdimLESet_def]
    constructor
    · intro h r hr
      obtain ⟨D, hD, 𝒰, hsub, hBdd, hDisj, hR⟩ := h (r + 1) (by linarith)
      refine ⟨D, hD, 𝒰, hsub, hBdd,
        fun i ↦ (hDisj i).isScaleDisjointFamily_of_lt (lt_add_one r), ?_⟩
      dsimp only at hR ⊢
      split_ifs at hR ⊢ with hlim
      · exact hR
      · obtain ⟨β, hβ, hRβ⟩ := hR
        exact ⟨β, hβ, (ih β (lt_of_lt_of_le hβ (Ordinal.limitPart_le γ)) _).mp hRβ⟩
    · intro h r hr
      obtain ⟨D, hD, 𝒰, hsub, hBdd, hDisj, hR⟩ := h r hr
      refine ⟨D, hD, 𝒰, hsub, hBdd,
        fun i ↦ .of_isScaleDisjointFamily (hDisj i), ?_⟩
      dsimp only at hR ⊢
      split_ifs at hR ⊢ with hlim
      · exact hR
      · obtain ⟨β, hβ, hRβ⟩ := hR
        exact ⟨β, hβ, (ih β (lt_of_lt_of_le hβ (Ordinal.limitPart_le γ)) _).mpr hRβ⟩

/-- Global non-strict complementary-finite asymptotic dimension bound. -/
def HasCoasdimLENonStrict (γ : Ordinal.{0}) (X : Type*) [PseudoMetricSpace X] : Prop :=
  HasCoasdimLESetNonStrict (Set.univ : Set X) γ

/-- Global invariance of `HasCoasdimLE` under non-strict vs. strict `r`-disjointness. -/
theorem hasCoasdimLENonStrict_iff_hasCoasdimLE (γ : Ordinal.{0}) (X : Type*)
    [PseudoMetricSpace X] :
    HasCoasdimLENonStrict γ X ↔ Metric.HasCoasdimLE γ X :=
  hasCoasdimLESetNonStrict_iff_hasCoasdimLESet Set.univ γ

/-! ### 2. Iterated Cube `ε`-Partition Lemma (Lemma 3.7) -/

private noncomputable def faceEmbed {n : ℕ} (k : Fin n) (val : ℝ) (y : Fin k.1 → ℝ) :
    Fin n → ℝ :=
  fun j ↦ if h : j.1 < k.1 then y ⟨j.1, h⟩ else if j = k then val else 0

private lemma continuous_faceEmbed {n : ℕ} (k : Fin n) (val : ℝ) : Continuous (faceEmbed k val) :=
  continuous_pi fun j ↦ by
    dsimp only [faceEmbed]; split_ifs with h1 _
    · exact continuous_apply (⟨j.1, h1⟩ : Fin k.1)
    · exact continuous_const
    · exact continuous_const

private lemma faceEmbed_mem_cubeSet {B : ℝ} (hB : 0 ≤ B) {n : ℕ} (k : Fin n) {val : ℝ}
    (hval : 0 ≤ val ∧ val ≤ B) {y : Fin k.1 → ℝ} (hy : y ∈ cubeSet B k.1) :
    faceEmbed k val y ∈ cubeSet B n := fun j ↦ by
  dsimp only [faceEmbed]; split_ifs <;> [exact hy _; exact hval; exact ⟨le_rfl, hB⟩]

private lemma exists_mem_iterated_face {B : ℝ} (hB : 0 < B) {n : ℕ} (k : Fin n)
    (U W : Fin n → Set (Fin n → ℝ)) (hUo : ∀ i, IsOpen (U i)) (hWo : ∀ i, IsOpen (W i))
    (hFU : ∀ i, cubeFacePos B n i ⊆ U i) (hFW : ∀ i, cubeFaceNeg B n i ⊆ W i)
    (hUW : ∀ i, Disjoint (U i) (W i)) (val : ℝ) (hval : 0 ≤ val ∧ val ≤ B)
    (L : Fin (n + 1) → Set (Fin n → ℝ)) (hL₀ : L 0 = cubeSet B n)
    (hLsucc : ∀ i : Fin n, L i.succ = L i.castSucc \ (U i ∪ W i)) :
    ∃ y ∈ cubeSet B k.1, faceEmbed k val y ∈ L k.castSucc := by
  let U' : Fin k.1 → Set (Fin k.1 → ℝ) := fun r ↦ faceEmbed k val ⁻¹' U ⟨r.1, lt_trans r.2 k.2⟩
  let W' : Fin k.1 → Set (Fin k.1 → ℝ) := fun r ↦ faceEmbed k val ⁻¹' W ⟨r.1, lt_trans r.2 k.2⟩
  let M : ℕ → Set (Fin k.1 → ℝ) := fun m ↦ Nat.rec (cubeSet B k.1)
    (fun j prev ↦ if hj : j < k.1 then prev \ (U' ⟨j, hj⟩ ∪ W' ⟨j, hj⟩) else prev) m
  let Mf : Fin (k.1 + 1) → Set (Fin k.1 → ℝ) := fun j ↦ M j.1
  have hMf_succ : ∀ r : Fin k.1, Mf r.succ = Mf r.castSucc \ (U' r ∪ W' r) := fun r ↦ by
    change M (r.1 + 1) = M r.1 \ (U' r ∪ W' r); simp only [M, r.2, ↓reduceDIte]
  have hMf_part : ∀ r : Fin k.1,
      IsPartitionOn (Mf r.castSucc) (Mf r.succ) (cubeFacePos B k.1 r) (cubeFaceNeg B k.1 r) :=
    fun r ↦ ⟨U' r, W' r, (hUo _).preimage (continuous_faceEmbed k val),
      (hWo _).preimage (continuous_faceEmbed k val),
      fun y ⟨_, hy⟩ ↦ hFU _ ⟨faceEmbed_mem_cubeSet hB.le k hval hy.1,
        by simp [faceEmbed, r.2, hy.2]⟩,
      fun y ⟨_, hy⟩ ↦ hFW _ ⟨faceEmbed_mem_cubeSet hB.le k hval hy.1,
        by simp [faceEmbed, r.2, hy.2]⟩,
      ((hUW _).preimage (faceEmbed k val)).mono inter_subset_right inter_subset_right, hMf_succ r⟩
  obtain ⟨y, hy⟩ := exists_mem_cubeSet_of_forall_isPartitionOn hB k.1 Mf rfl hMf_part
  have hy_sub : ∀ m : ℕ, ∀ hm : m ≤ k.1, y ∈ M m →
      faceEmbed k val y ∈ L ⟨m, (lt_of_le_of_lt hm k.2).trans_le (Nat.le_succ n)⟩ := fun m ↦ by
    induction m with
    | zero =>
      intro _ hy0; change faceEmbed k val y ∈ L 0; rw [hL₀]
      exact faceEmbed_mem_cubeSet hB.le k hval hy0
    | succ m ih =>
      intro hm hym
      have hm_lt : m < k.1 := hm
      have hym' : y ∈ M m \ (U' ⟨m, hm_lt⟩ ∪ W' ⟨m, hm_lt⟩) := by
        simpa only [M, hm_lt, ↓reduceDIte] using hym
      have hLprev : faceEmbed k val y ∈ L (⟨m, lt_trans hm_lt k.2⟩ : Fin n).castSucc :=
        ih (Nat.le_of_lt hm_lt) hym'.1
      change faceEmbed k val y ∈ L (⟨m, lt_trans hm_lt k.2⟩ : Fin n).succ
      rw [hLsucc ⟨m, lt_trans hm_lt k.2⟩]
      exact ⟨hLprev, hym'.2⟩
  have hy_cube : y ∈ cubeSet B k.1 := by
    have hrec : ∀ m : ℕ, M m ⊆ cubeSet B k.1 := fun m ↦ by
      induction m with
      | zero => exact Subset.rfl
      | succ m ih => dsimp only [M]; split_ifs <;> [exact sdiff_subset.trans ih; exact ih]
    exact hrec k.1 hy
  exact ⟨y, hy_cube, hy_sub k.1 le_rfl hy⟩

/-- **Lemma 3.7** (`arXiv:2007.07416v4`, §3.2): given `0 < B`, `0 < ε < B / 6`, and non-strict
`ε`-disjoint (`d(U, V) ≥ ε`) `(B / 3)`-bounded families `𝒰_k` in `[0, B]^n`, there exists a
decreasing sequence `L_0 = [0, B]^n ⊇ L_1 ⊇ … ⊇ L_n` where each `L_{k+1}` is an `ε`-partition on
`L_k` between `cubeFacePos B n k` and `cubeFaceNeg B n k` avoiding `⋃₀ 𝒰_k`, and `L_n` is nonempty.
-/
theorem partition2 {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) (hεB : ε < B / 6) (n : ℕ)
    (𝒰 : Fin n → Set (Set (Fin n → ℝ)))
    (hDisj : ∀ k : Fin n, IsNonStrictScaleDisjointFamily ε (𝒰 k))
    (hBdd : ∀ k : Fin n, Metric.IsBoundedCover (B / 3) (𝒰 k)) :
    ∃ L : Fin (n + 1) → Set (Fin n → ℝ),
      L 0 = cubeSet B n ∧
      (∀ k : Fin n,
        L k.succ ⊆ L k.castSucc \ ⋃₀ 𝒰 k ∧
        Metric.IsEpsPartitionOn ε (L k.castSucc) (L k.succ)
          (cubeFacePos B n k) (cubeFaceNeg B n k) ∧
        (L k.castSucc ∩ cubeFacePos B n k).Nonempty ∧
        (L k.castSucc ∩ cubeFaceNeg B n k).Nonempty) ∧
      (L (Fin.last n)).Nonempty := by
  let ε' : ℝ := (5 / 6 : ℝ) * ε
  have hε' : 0 < ε' := by positivity
  have hε'lt : ε' < ε := by dsimp only [ε']; linarith
  have hsep : ∀ k : Fin n, ∀ a ∈ cubeFacePos B n k, ∀ b ∈ cubeFaceNeg B n k,
      B / 3 + 4 * ε' < dist a b := fun k a ha b hb ↦ by
    have hdist : B ≤ dist a b := le_dist_of_mem_cubeFacePos_of_mem_cubeFaceNeg ha hb
    dsimp only [ε']; linarith
  choose U W hUo hWo hFU hFW hUW hstep_prop using fun k : Fin n ↦
    Metric.exists_epsPartitionOn_of_isScaleDisjointFamily (cubeSet B n)
      (cubeFacePos B n k) (cubeFaceNeg B n k) hε' (by positivity) (hBdd k)
      ((hDisj k).isScaleDisjointFamily_of_lt hε'lt) (hsep k)
  let Lnat : ℕ → Set (Fin n → ℝ) := fun m ↦ Nat.rec (cubeSet B n)
    (fun j prev ↦ if hj : j < n then prev \ (U ⟨j, hj⟩ ∪ W ⟨j, hj⟩) else prev) m
  let L : Fin (n + 1) → Set (Fin n → ℝ) := fun j ↦ Lnat j.1
  have hL₀ : L 0 = cubeSet B n := rfl
  have hLsucc : ∀ k : Fin n, L k.succ = L k.castSucc \ (U k ∪ W k) := fun k ↦ by
    change Lnat (k.1 + 1) = Lnat k.1 \ (U k ∪ W k); simp only [Lnat, k.2, ↓reduceDIte]
  have hLsub : ∀ j : Fin (n + 1), L j ⊆ cubeSet B n := fun ⟨m, hm⟩ ↦ by
    induction m with
    | zero => exact Subset.rfl
    | succ m ih =>
      have hk := ih (Nat.lt_of_succ_lt hm)
      let km : Fin n := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      have heq : L km.succ = L km.castSucc \ (U km ∪ W km) := hLsucc km
      exact heq ▸ sdiff_subset.trans hk
  have hL_part : ∀ k : Fin n,
      IsPartitionOn (L k.castSucc) (L k.succ) (cubeFacePos B n k) (cubeFaceNeg B n k) := fun k ↦
    ⟨U k, W k, hUo k, hWo k, inter_subset_right.trans (hFU k),
      inter_subset_right.trans (hFW k), (hUW k).mono inter_subset_right inter_subset_right,
      hLsucc k⟩
  refine ⟨L, hL₀, fun k ↦ ?_, exists_mem_cubeSet_of_forall_isPartitionOn hB n L hL₀ hL_part⟩
  refine ⟨fun x hx ↦ ?_, ⟨hL_part k, fun x hx a ha ↦ ?_, fun x hx b hb ↦ ?_⟩, ?_, ?_⟩
  · have hx' : x ∈ L k.castSucc \ (U k ∪ W k) := hLsucc k ▸ hx
    exact ⟨hx'.1, (hstep_prop k x ⟨hLsub k.castSucc hx'.1, hx'.2⟩).2.2⟩
  · have hx' : x ∈ L k.castSucc \ (U k ∪ W k) := hLsucc k ▸ hx
    have hge := (hstep_prop k x ⟨hLsub k.castSucc hx'.1, hx'.2⟩).1 a ha.2
    dsimp only [ε'] at hge; linarith
  · have hx' : x ∈ L k.castSucc \ (U k ∪ W k) := hLsucc k ▸ hx
    have hge := (hstep_prop k x ⟨hLsub k.castSucc hx'.1, hx'.2⟩).2.1 b hb.2
    dsimp only [ε'] at hge; linarith
  · obtain ⟨y, hy_cube, hyL⟩ := exists_mem_iterated_face hB k U W hUo hWo hFU hFW hUW B
      ⟨hB.le, le_rfl⟩ L hL₀ hLsucc
    exact ⟨faceEmbed k B y, hyL, faceEmbed_mem_cubeSet hB.le k ⟨hB.le, le_rfl⟩ hy_cube,
      by simp [faceEmbed]⟩
  · obtain ⟨y, hy_cube, hyL⟩ := exists_mem_iterated_face hB k U W hUo hWo hFU hFW hUW 0
      ⟨le_rfl, hB.le⟩ L hL₀ hLsucc
    exact ⟨faceEmbed k 0 y, hyL, faceEmbed_mem_cubeSet hB.le k ⟨le_rfl, hB.le⟩ hy_cube,
      by simp [faceEmbed]⟩

/-! ### 3. Witness Subspaces `X_τ` -/

/-- The `p`-th sorted element `t_p` of a finite set `τ : Finset ℕ`. -/
def tauElem (τ : Finset ℕ) (p : Fin τ.card) : ℕ :=
  τ.orderEmbOfFin rfl p

/-- Definitional unfolding of `tauElem`. -/
theorem tauElem_def (τ : Finset ℕ) (p : Fin τ.card) :
    tauElem τ p = τ.orderEmbOfFin rfl p := rfl

/-- The dyadic exponent `k_p = t_p - 2` associated with the `p`-th sorted element of `τ`. -/
def tauExp (τ : Finset ℕ) (p : Fin τ.card) : ℕ :=
  tauElem τ p - 2

/-- Definitional unfolding of `tauExp`. -/
theorem tauExp_def (τ : Finset ℕ) (p : Fin τ.card) :
    tauExp τ p = tauElem τ p - 2 := rfl

/-- `tauElem τ` is strictly monotone in `p : Fin τ.card`. -/
theorem tauElem_strictMono (τ : Finset ℕ) : StrictMono (tauElem τ) :=
  (τ.orderEmbOfFin rfl).strictMono

/-- `tauExp τ` is monotone in `p : Fin τ.card`. -/
theorem tauExp_mono (τ : Finset ℕ) : Monotone (tauExp τ) :=
  fun _ _ h ↦ Nat.sub_le_sub_right ((tauElem_strictMono τ).monotone h) 2

/-- The subset `X_τ ⊆ (Fin τ.card → ℤ)` consisting of integer tuples having at most `p`
coordinates not divisible by `2 ^ (tauExp τ p)` for every `p : Fin τ.card`. -/
def spaceTauSet (τ : Finset ℕ) : Set (Fin τ.card → ℤ) :=
  {x : Fin τ.card → ℤ |
    ∀ p : Fin τ.card,
      (Finset.univ.filter fun j : Fin τ.card ↦ ¬ ((2 ^ (tauExp τ p) : ℤ) ∣ x j)).card ≤ p.1}

/-- Definitional unfolding of `spaceTauSet`. -/
theorem spaceTauSet_def (τ : Finset ℕ) :
    spaceTauSet τ =
      {x : Fin τ.card → ℤ |
        ∀ p : Fin τ.card,
          (Finset.univ.filter fun j : Fin τ.card ↦ ¬ ((2 ^ (tauExp τ p) : ℤ) ∣ x j)).card ≤ p.1} :=
  rfl

/-- Membership characterization of `spaceTauSet`. -/
@[simp]
theorem mem_spaceTauSet_iff {τ : Finset ℕ} {x : Fin τ.card → ℤ} :
    x ∈ spaceTauSet τ ↔
      ∀ p : Fin τ.card,
        (Finset.univ.filter fun j : Fin τ.card ↦ ¬ ((2 ^ (tauExp τ p) : ℤ) ∣ x j)).card ≤ p.1 :=
  Iff.rfl

/-- The zero vector belongs to `spaceTauSet τ` for every `τ : Finset ℕ`. -/
theorem zero_mem_spaceTauSet (τ : Finset ℕ) : (0 : Fin τ.card → ℤ) ∈ spaceTauSet τ := by
  intro p; simp

/-- `spaceTauSet τ` is always nonempty. -/
theorem spaceTauSet_nonempty (τ : Finset ℕ) : (spaceTauSet τ).Nonempty :=
  ⟨0, zero_mem_spaceTauSet τ⟩

/-- The witness metric space `X_τ := ↥(spaceTauSet τ)` equipped with the induced `ℓ^∞`
sup-metric from `Fin τ.card → ℤ`. -/
abbrev SpaceTau (τ : Finset ℕ) : Type := ↥(spaceTauSet τ)

/-- Basepoint `0 ∈ SpaceTau τ`. -/
def zeroSpaceTau (τ : Finset ℕ) : SpaceTau τ :=
  ⟨0, zero_mem_spaceTauSet τ⟩

/-- Every `τ ∈ shiftedFamilyS ξ` is nonempty (`0 < τ.card`). -/
theorem shiftedFamilyS_card_pos {ξ : Ordinal.{0}} {τ : Finset ℕ} (hτ : τ ∈ shiftedFamilyS ξ) :
    0 < τ.card :=
  (shiftedFamilyS_nonempty hτ).card_pos

/-- Every sorted element of `τ ∈ shiftedFamilyS ξ` is at least `3`. -/
theorem three_le_tauElem_of_mem_shiftedFamilyS {ξ : Ordinal.{0}} {τ : Finset ℕ}
    (hτ : τ ∈ shiftedFamilyS ξ) (p : Fin τ.card) : 3 ≤ tauElem τ p := by
  obtain ⟨σ, _, rfl⟩ := hτ
  have hmem : tauElem (σ.image (fun n : ℕ+ ↦ (n : ℕ) + 2)) p ∈
      σ.image (fun n : ℕ+ ↦ (n : ℕ) + 2) :=
    Finset.orderEmbOfFin_mem _ rfl p
  obtain ⟨n, _, hEq⟩ := Finset.mem_image.1 hmem
  have hn : 1 ≤ (n : ℕ) := n.pos
  omega

/-- Every dyadic exponent `tauExp τ p` for `τ ∈ shiftedFamilyS ξ` satisfies `1 ≤ tauExp τ p`. -/
theorem one_le_tauExp_of_mem_shiftedFamilyS {ξ : Ordinal.{0}} {τ : Finset ℕ}
    (hτ : τ ∈ shiftedFamilyS ξ) (p : Fin τ.card) : 1 ≤ tauExp τ p := by
  have h3 := three_le_tauElem_of_mem_shiftedFamilyS hτ p
  rw [tauExp_def]; omega

/-- For `τ ∈ shiftedFamilyS ξ`, `tauExp τ p + 2 = tauElem τ p`. -/
theorem tauExp_add_two_of_mem_shiftedFamilyS {ξ : Ordinal.{0}} {τ : Finset ℕ}
    (hτ : τ ∈ shiftedFamilyS ξ) (p : Fin τ.card) : tauExp τ p + 2 = tauElem τ p := by
  have h3 := three_le_tauElem_of_mem_shiftedFamilyS hτ p
  rw [tauExp_def]; omega

/-- Every coordinate of `x ∈ spaceTauSet τ` (`0 < τ.card`) is divisible by `2 ^ (tauExp τ ⟨0, _⟩)`.
-/
theorem two_pow_tauExp_zero_dvd_of_mem_spaceTauSet {τ : Finset ℕ} (hcard : 0 < τ.card)
    {x : Fin τ.card → ℤ} (hx : x ∈ spaceTauSet τ) (j : Fin τ.card) :
    ((2 ^ (tauExp τ ⟨0, hcard⟩) : ℤ) ∣ x j) := by
  have h0 := hx ⟨0, hcard⟩
  rw [Nat.le_zero, Finset.card_eq_zero] at h0
  by_contra hndvd
  have hj : j ∈ Finset.univ.filter fun i : Fin τ.card ↦ ¬ ((2 ^ (tauExp τ ⟨0, hcard⟩) : ℤ) ∣ x i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hndvd⟩
  rw [h0] at hj; exact Finset.notMem_empty j hj

/-! ### 4. Isometric Embedding into `Fin τ.card → ℝ` and Proposition 3.2 -/

/-- Canonical isometric embedding `SpaceTau τ → (Fin τ.card → ℝ)` sending `x ↦ (j ↦ (x.1 j : ℝ))`.
-/
def spaceTauToReal {τ : Finset ℕ} (x : SpaceTau τ) : Fin τ.card → ℝ :=
  fun j ↦ (x.1 j : ℝ)

/-- `spaceTauToReal` is an isometry for the `ℓ^∞` sup-metrics. -/
theorem isometry_spaceTauToReal (τ : Finset ℕ) : Isometry (@spaceTauToReal τ) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [Subtype.dist_eq]
  refine le_antisymm ?_ ?_
  · refine (dist_pi_le_iff dist_nonneg).mpr fun j ↦ ?_
    have hle := dist_le_pi_dist x.1 y.1 j
    rwa [Int.dist_eq, ← Real.dist_eq] at hle
  · refine (dist_pi_le_iff dist_nonneg).mpr fun j ↦ ?_
    have hle := dist_le_pi_dist (spaceTauToReal x) (spaceTauToReal y) j
    dsimp only [spaceTauToReal] at hle
    rwa [Real.dist_eq, ← Int.dist_eq] at hle

private lemma isBoundedCover_image_thicken {X : Type*} [PseudoMetricSpace X] {D s : ℝ}
    {𝒱 : Set (Set X)} (hBdd : Metric.IsBoundedCover D 𝒱) :
    Metric.IsBoundedCover (D + 2 * s) (Metric.thicken s '' 𝒱) := by
  rintro _ ⟨V, hV, rfl⟩ x ⟨u, huV, hxu⟩ y ⟨v, hvV, hyv⟩
  calc dist x y ≤ dist x u + dist u v + dist v y := dist_triangle4 x u v y
    _ = dist x u + dist u v + dist y v := by rw [dist_comm v y]
    _ ≤ s + D + s := add_le_add (add_le_add hxu (hBdd V hV u huV v hvV)) hyv
    _ = D + 2 * s := by ring

private lemma isScaleDisjointFamily_image_thicken_nonStrict {X : Type*} [PseudoMetricSpace X]
    {h : ℝ} (hh : 0 < h) {𝒱 : Set (Set X)}
    (hDisj : IsNonStrictScaleDisjointFamily (4 * h) 𝒱) :
    Metric.IsScaleDisjointFamily ((3 / 2 : ℝ) * h) (Metric.thicken h '' 𝒱) :=
  Metric.isScaleDisjointFamily_image_thicken
    (hDisj.isScaleDisjointFamily_of_lt (by linarith))

private lemma disjoint_of_forall_dist_le_disjoint_thicken {X : Type*} [PseudoMetricSpace X]
    {h : ℝ} {L M : Set X} {𝒱 : Set (Set X)}
    (hM : M ⊆ (⋃₀ (Metric.thicken h '' 𝒱))ᶜ)
    (hclose : ∀ x ∈ L, ∃ y ∈ M, dist x y ≤ h) :
    Disjoint L (⋃₀ 𝒱) := by
  rw [Set.disjoint_left]
  rintro x hxL ⟨U, hU, hxU⟩
  obtain ⟨y, hyM, hxy⟩ := hclose x hxL
  have hy_th : y ∈ Metric.thicken h U := ⟨x, hxU, (dist_comm y x).trans_le hxy⟩
  exact hM hyM ⟨Metric.thicken h U, ⟨U, hU, rfl⟩, hy_th⟩

private def stageIdx (d r : ℕ) : ℕ :=
  if r < d then d - 1 - r else 0

private lemma stageIdx_lt {d r : ℕ} (hd : 0 < d) : stageIdx d r < d := by
  dsimp only [stageIdx]; split_ifs <;> omega

private structure GridStage (d : ℕ) (hd : 0 < d) (k : Fin d → ℕ) (B : ℝ)
    (𝒱 : Fin d → Set (Set (Fin d → ℝ))) (r : ℕ) (hr : r ≤ d) where
  L : Fin (r + 1) → Set (Fin d → ℝ)
  hL₀ : L 0 = cubeSet (8 * B) d
  hPart : ∀ j : Fin r, IsPartitionOn (L j.castSucc) (L j.succ)
    (cubeFacePos (8 * B) d ⟨j.1, lt_of_lt_of_le j.2 hr⟩)
    (cubeFaceNeg (8 * B) d ⟨j.1, lt_of_lt_of_le j.2 hr⟩)
  hDisj : ∀ s : Fin r, Disjoint (L (Fin.last r)) (⋃₀ (𝒱 ⟨d - 1 - s.1, by omega⟩))
  hStep : ∀ m : Fin r, ∃ 𝒬_m : Finset (Finset (Fin d) × (Fin d → ℤ)),
    (∀ q ∈ 𝒬_m, q.1.card = m.1 + 1) ∧
    L m.succ = ⋃ q ∈ 𝒬_m, cubeGridCell ((2 : ℝ) ^ (k ⟨d - 1 - m.1, by omega⟩)) q.1 q.2
  𝒬 : Finset (Finset (Fin d) × (Fin d → ℤ))
  hCard : ∀ q ∈ 𝒬, q.1.card = r
  hCover : L (Fin.last r) =
    ⋃ q ∈ 𝒬, cubeGridCell ((2 : ℝ) ^ (k ⟨stageIdx d r, stageIdx_lt hd⟩)) q.1 q.2

private lemma exists_gridStage {d : ℕ} (hd : 0 < d) {k : Fin d → ℕ}
    (hk_mono : Monotone k) {B D : ℝ} (hD : 0 ≤ D)
    (hB_grid : ∀ p : Fin d, ∃ q : ℕ, 0 < q ∧ 8 * B = (q : ℝ) * (2 : ℝ) ^ (k p))
    (hB_sep : D + 10 * (2 : ℝ) ^ (k ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩) < 8 * B)
    (𝒱 : Fin d → Set (Set (Fin d → ℝ)))
    (hBdd : ∀ p : Fin d, Metric.IsBoundedCover D (𝒱 p))
    (hDisj : ∀ p : Fin d, IsNonStrictScaleDisjointFamily ((2 : ℝ) ^ (k p + 2)) (𝒱 p))
    (r : ℕ) (hr : r ≤ d) :
    Nonempty (GridStage d hd k B 𝒱 r hr) := by
  induction r with
  | zero =>
    let p₀ : Fin d := ⟨stageIdx d 0, stageIdx_lt hd⟩
    obtain ⟨q₀, hq₀_pos, hq₀_eq⟩ := hB_grid p₀
    have hh₀ : (0 : ℝ) < (2 : ℝ) ^ (k p₀) := by positivity
    obtain ⟨𝒬₀, hCard₀, hCov₀⟩ := exists_finset_cubeGridCell_cubeSet hq₀_pos hh₀ d
    rw [← hq₀_eq] at hCov₀
    exact ⟨{
      L := fun _ ↦ cubeSet (8 * B) d
      hL₀ := rfl
      hPart := fun j ↦ Fin.elim0 j
      hDisj := fun s ↦ Fin.elim0 s
      hStep := fun m ↦ Fin.elim0 m
      𝒬 := 𝒬₀
      hCard := hCard₀
      hCover := hCov₀
    }⟩
  | succ r ih =>
    obtain ⟨st⟩ := ih (Nat.le_of_succ_le hr)
    have hr_lt : r < d := Nat.lt_of_succ_le hr
    let p : Fin d := ⟨d - 1 - r, by omega⟩
    have hp_eq : (⟨stageIdx d r, stageIdx_lt hd⟩ : Fin d) = p := by
      ext; simp [stageIdx, hr_lt, p]
    let h_p : ℝ := (2 : ℝ) ^ (k p)
    have hh_p : 0 < h_p := by positivity
    have hCover_r : st.L (Fin.last r) = ⋃ q ∈ st.𝒬, cubeGridCell h_p q.1 q.2 := by
      simpa [hp_eq, h_p] using st.hCover
    have hDisj4 : IsNonStrictScaleDisjointFamily (4 * h_p) (𝒱 p) := by
      have hpow : (2 : ℝ) ^ (k p + 2) = 4 * h_p := by dsimp only [h_p]; rw [pow_add]; ring
      rw [← hpow]; exact hDisj p
    have hSep_p : (D + 2 * h_p) + 4 * ((3 / 2 : ℝ) * h_p) < 8 * B := by
      have hkp_le : k p ≤ k ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ :=
        hk_mono (Fin.mk_le_mk.mpr (by omega))
      have hpow_le : h_p ≤ (2 : ℝ) ^ (k ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩) := by
        dsimp only [h_p]
        exact pow_le_pow_right₀ (by norm_num) hkp_le
      linarith
    let facePos : Set (Fin d → ℝ) := cubeFacePos (8 * B) d ⟨r, hr_lt⟩
    let faceNeg : Set (Fin d → ℝ) := cubeFaceNeg (8 * B) d ⟨r, hr_lt⟩
    have hFaceSep : ∀ a ∈ facePos, ∀ b ∈ faceNeg,
        (D + 2 * h_p) + 4 * ((3 / 2 : ℝ) * h_p) < dist a b := by
      intro a ha b hb
      have hdist : 8 * B ≤ dist a b := le_dist_of_mem_cubeFacePos_of_mem_cubeFaceNeg ha hb
      linarith
    obtain ⟨M_mid, hM_sub, hM_part⟩ :=
      Metric.exists_isEpsPartitionOn_of_isScaleDisjointFamily
        (st.L (Fin.last r)) facePos faceNeg
        (by positivity : 0 < (3 / 2 : ℝ) * h_p)
        (by positivity : 0 ≤ D + 2 * h_p)
        (isBoundedCover_image_thicken (hBdd p))
        (isScaleDisjointFamily_image_thicken_nonStrict hh_p hDisj4)
        hFaceSep
    rw [hCover_r] at hM_part
    obtain ⟨ℳ, hℳ_sub, hL_next_part_grid, hclose⟩ :=
      Metric.exists_isPartitionOn_cubeGridBoundary hh_p (by linarith) st.𝒬 st.hCard hM_part
    let L_next : Set (Fin d → ℝ) := ⋃ q ∈ ℳ, cubeGridCellBoundary h_p q.1 q.2
    have hL_next_part : IsPartitionOn (st.L (Fin.last r)) L_next facePos faceNeg := by
      simpa only [← hCover_r, L_next] using hL_next_part_grid
    have hL_next_sub : L_next ⊆ st.L (Fin.last r) := hL_next_part.subset
    have hL_next_disj_p : Disjoint L_next (⋃₀ (𝒱 p)) :=
      disjoint_of_forall_dist_le_disjoint_thicken (fun y hy ↦ (hM_sub hy).2) hclose
    obtain ⟨𝒬_raw, hCard_raw, hCov_raw⟩ :=
      exists_finset_cubeGridCell_of_biUnion_boundary hh_p.le ℳ
        (fun q hq ↦ st.hCard q (hℳ_sub hq))
    let p_next : Fin d := ⟨stageIdx d (r + 1), stageIdx_lt hd⟩
    have hSubdiv : ∃ 𝒬' : Finset (Finset (Fin d) × (Fin d → ℤ)),
        (∀ q ∈ 𝒬', q.1.card = r + 1) ∧
        L_next = ⋃ q ∈ 𝒬', cubeGridCell ((2 : ℝ) ^ (k p_next)) q.1 q.2 := by
      by_cases hlt_next : r + 1 < d
      · have hp_next_eq : p_next.1 = d - 1 - (r + 1) := by simp [p_next, stageIdx, hlt_next]
        have hle_p : p_next ≤ p := Fin.mk_le_mk.mpr (by
          change p_next.1 ≤ p.1; rw [hp_next_eq]; dsimp only [p]; omega)
        have hk_le : k p_next ≤ k p := hk_mono hle_p
        let qNat : ℕ := 2 ^ (k p - k p_next)
        have hqNat_pos : 0 < qNat := Nat.two_pow_pos _
        have hstep_eq : h_p = (qNat : ℝ) * (2 : ℝ) ^ (k p_next) := by
          dsimp only [h_p, qNat]
          rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.sub_add_cancel hk_le]
        have hh_next : (0 : ℝ) < (2 : ℝ) ^ (k p_next) := by positivity
        obtain ⟨𝒬', hCard', hCov'⟩ :=
          exists_finset_cubeGridCell_subdivide hqNat_pos hh_next 𝒬_raw hCard_raw
        refine ⟨𝒬', hCard', ?_⟩
        rw [← hCov', ← hstep_eq]
        exact hCov_raw
      · have heq_d : r + 1 = d := by omega
        have hp_eq0 : p = p_next := by
          ext; simp [p, p_next, stageIdx, hlt_next]; omega
        refine ⟨𝒬_raw, hCard_raw, ?_⟩
        simpa only [← hp_eq0, h_p] using hCov_raw
    obtain ⟨𝒬_next, hCard_next, hCov_next⟩ := hSubdiv
    let L' : Fin (r + 2) → Set (Fin d → ℝ) :=
      fun j ↦ if h : j.1 < r + 1 then st.L ⟨j.1, h⟩ else L_next
    have hL'_last : L' (Fin.last (r + 1)) = L_next := by simp [L']
    have hL'_castSucc : ∀ i : Fin (r + 1), L' i.castSucc = st.L i := fun i ↦ by
      simp only [L', Fin.val_castSucc, i.2, ↓reduceDIte]
    have hL'_succ_lt : ∀ i : Fin r, L' i.castSucc.succ = st.L i.succ := fun i ↦ by
      have hi : i.1 + 1 < r + 1 := Nat.add_lt_add_right i.2 1
      simp only [L', Fin.val_succ, Fin.val_castSucc, hi, ↓reduceDIte]
      rfl
    refine ⟨{
      L := L'
      hL₀ := by simp [L', st.hL₀]
      hPart := fun j ↦ by
        refine Fin.lastCases ?_ ?_ j
        · rw [Fin.succ_last, hL'_last, hL'_castSucc]
          exact hL_next_part
        · intro i
          rw [hL'_succ_lt, hL'_castSucc]
          exact st.hPart i
      hDisj := fun s ↦ by
        rw [hL'_last]
        refine Fin.lastCases ?_ ?_ s
        · simpa [p] using hL_next_disj_p
        · intro i
          exact (st.hDisj i).mono_left hL_next_sub
      hStep := fun m ↦ by
        refine Fin.lastCases ?_ ?_ m
        · refine ⟨𝒬_raw, hCard_raw, ?_⟩
          rw [Fin.succ_last, hL'_last]
          exact hCov_raw
        · intro i
          obtain ⟨𝒬_i, hCard_i, hCov_i⟩ := st.hStep i
          refine ⟨𝒬_i, hCard_i, ?_⟩
          rw [hL'_succ_lt]
          exact hCov_i
      𝒬 := 𝒬_next
      hCard := hCard_next
      hCover := by rw [hL'_last]; exact hCov_next
    }⟩

/-- **Proposition 3.2** (`arXiv:2007.07416v4`, §3.2): for every countable ordinal `ξ`
and every `τ ∈ shiftedFamilyS ξ`, we have `τ ∈ trasdimTwoFamilyNonStrict (SpaceTau τ)`
(i.e. `τ ∈ A₂(X_τ, d)` with `main.tex:126`'s non-strict `2^i`-disjointness `d(U, V) ≥ 2^i`). -/
theorem mem_trasdimTwoFamilyNonStrict_spaceTau {ξ : Ordinal.{0}} {τ : Finset ℕ}
    (hτ : τ ∈ shiftedFamilyS ξ) : τ ∈ trasdimTwoFamilyNonStrict (SpaceTau τ) := by
  have hd : 0 < τ.card := shiftedFamilyS_card_pos hτ
  rw [trasdimTwoFamilyNonStrict_def]
  refine ⟨shiftedFamilyS_nonempty hτ, ?_⟩
  rintro ⟨D, hD, 𝒰, hBdd, hDisj, hCov⟩
  let d : ℕ := τ.card
  let k : Fin d → ℕ := tauExp τ
  have hk_mono : Monotone k := tauExp_mono τ
  have hk_pos : ∀ p : Fin d, 1 ≤ k p := one_le_tauExp_of_mem_shiftedFamilyS hτ
  let pLast : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
  let N₀ : ℕ := ⌈max D ((2 : ℝ) ^ (k pLast + 1))⌉₊ + 4
  let B : ℝ := (2 : ℝ) ^ (k pLast) * (N₀ : ℝ)
  have hB_grid : ∀ p : Fin d, ∃ q : ℕ, 0 < q ∧ 8 * B = (q : ℝ) * (2 : ℝ) ^ (k p) := by
    intro p
    have hkp : k p ≤ k pLast := hk_mono (Fin.mk_le_mk.mpr (by omega))
    refine ⟨2 ^ (k pLast - k p) * (8 * N₀), by positivity, ?_⟩
    dsimp only [B]
    push_cast
    calc 8 * ((2 : ℝ) ^ (k pLast) * (N₀ : ℝ))
        = (2 : ℝ) ^ (k pLast) * (8 * (N₀ : ℝ)) := by ring
      _ = ((2 : ℝ) ^ (k pLast - k p) * (2 : ℝ) ^ (k p)) * (8 * (N₀ : ℝ)) := by
          rw [← pow_add, Nat.sub_add_cancel hkp]
      _ = (2 : ℝ) ^ (k pLast - k p) * (8 * (N₀ : ℝ)) * (2 : ℝ) ^ (k p) := by ring
  have hB_sep : D + 10 * (2 : ℝ) ^ (k pLast) < 8 * B := by
    have hceil1 : D ≤ (⌈max D ((2 : ℝ) ^ (k pLast + 1))⌉₊ : ℝ) :=
      (le_max_left D _).trans (Nat.le_ceil _)
    have hceil2 : (2 : ℝ) ^ (k pLast + 1) ≤ (⌈max D ((2 : ℝ) ^ (k pLast + 1))⌉₊ : ℝ) :=
      (le_max_right D _).trans (Nat.le_ceil _)
    have hN₀_eq : (N₀ : ℝ) = (⌈max D ((2 : ℝ) ^ (k pLast + 1))⌉₊ : ℝ) + 4 := by
      dsimp only [N₀]; push_cast; rfl
    have hN₀_ge1 : D ≤ (N₀ : ℝ) := by linarith
    have hN₀_ge2 : (2 : ℝ) ^ (k pLast + 1) ≤ (N₀ : ℝ) := by linarith
    have hN₀_pos : (4 : ℝ) ≤ (N₀ : ℝ) := by
      have h0 : (0 : ℝ) ≤ (⌈max D ((2 : ℝ) ^ (k pLast + 1))⌉₊ : ℝ) := Nat.cast_nonneg _
      linarith
    have hpow_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k pLast) := by
      have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k pLast) :=
        pow_le_pow_right₀ (by norm_num) (hk_pos pLast)
      simpa using h1
    have hpow_succ : (2 : ℝ) ^ (k pLast + 1) = 2 * (2 : ℝ) ^ (k pLast) := by rw [pow_succ]; ring
    dsimp only [B]
    nlinarith
  let embIdx : Fin d → τ := fun p ↦ ⟨tauElem τ p, Finset.orderEmbOfFin_mem τ rfl p⟩
  let 𝒱 : Fin d → Set (Set (Fin d → ℝ)) := fun p ↦ (spaceTauToReal '' ·) '' 𝒰 (embIdx p)
  have hBdd𝒱 : ∀ p : Fin d, Metric.IsBoundedCover D (𝒱 p) := by
    rintro p _ ⟨U, hU, rfl⟩ _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [(isometry_spaceTauToReal τ).dist_eq]
    exact hBdd (embIdx p) U hU a ha b hb
  have hDisj𝒱 : ∀ p : Fin d, IsNonStrictScaleDisjointFamily ((2 : ℝ) ^ (k p + 2)) (𝒱 p) := by
    rintro p _ ⟨U₁, hU₁, rfl⟩ _ ⟨U₂, hU₂, rfl⟩ hne _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [(isometry_spaceTauToReal τ).dist_eq]
    have hneU : U₁ ≠ U₂ := fun h ↦ hne (congrArg (spaceTauToReal '' ·) h)
    have hscale : (embIdx p).1 = k p + 2 := (tauExp_add_two_of_mem_shiftedFamilyS hτ p).symm
    have hd_ge := hDisj (embIdx p) hU₁ hU₂ hneU a ha b hb
    rwa [hscale] at hd_ge
  obtain ⟨st⟩ := exists_gridStage hd hk_mono hD hB_grid hB_sep 𝒱 hBdd𝒱 hDisj𝒱 d le_rfl
  obtain ⟨x₀, hx₀⟩ :=
    exists_mem_cubeSet_of_forall_isPartitionOn (by positivity : 0 < 8 * B) d st.L st.hL₀ st.hPart
  have hx₀_cov := st.hCover ▸ hx₀
  obtain ⟨q_last, hq_last, hx₀_cell⟩ := Set.mem_iUnion₂.mp hx₀_cov
  have hq_univ : q_last.1 = Finset.univ :=
    Finset.eq_univ_of_card q_last.1 (by simpa [Fintype.card_fin] using st.hCard q_last hq_last)
  have hIdx0 : (⟨stageIdx d d, stageIdx_lt hd⟩ : Fin d) = ⟨0, hd⟩ := by
    ext; simp [stageIdx]
  rw [hIdx0] at hx₀_cell
  let z : Fin d → ℤ := fun j ↦ q_last.2 j * (2 ^ (k ⟨0, hd⟩) : ℤ)
  have hz_mem : z ∈ spaceTauSet τ := by
    intro p
    let m : Fin d := ⟨d - 1 - p.1, by omega⟩
    have hm_eq : (⟨d - 1 - m.1, by omega⟩ : Fin d) = p := by
      ext; dsimp only [m]; omega
    have hx₀_m : x₀ ∈ st.L m.succ := by
      have hchain : ∀ n : ℕ, ∀ hn : n ≤ d, m.1 + 1 ≤ n →
          st.L ⟨n, Nat.lt_succ_of_le hn⟩ ⊆ st.L m.succ := by
        intro n
        induction n with
        | zero => intro _ hle; omega
        | succ n ih =>
          intro hn hle
          rcases eq_or_lt_of_le hle with hEq | hlt
          · have hfin : (⟨n + 1, Nat.lt_succ_of_le hn⟩ : Fin (d + 1)) = m.succ := Fin.ext hEq.symm
            rw [hfin]
          · have hn_lt : n < d := Nat.lt_of_succ_le hn
            have hsub1 : st.L (⟨n, hn_lt⟩ : Fin d).succ ⊆
                st.L (⟨n, hn_lt⟩ : Fin d).castSucc :=
              (st.hPart ⟨n, hn_lt⟩).subset
            exact hsub1.trans (ih (Nat.le_of_succ_le hn) (Nat.le_of_lt_succ hlt))
      exact hchain d le_rfl (by omega) hx₀
    obtain ⟨𝒬_m, hCard_m, hCov_m⟩ := st.hStep m
    rw [hCov_m, hm_eq] at hx₀_m
    obtain ⟨q_m, hq_m, hx₀_qm⟩ := Set.mem_iUnion₂.mp hx₀_m
    have hsub_compl :
        (Finset.univ.filter fun j : Fin d ↦ ¬ ((2 ^ (tauExp τ p) : ℤ) ∣ z j)) ⊆
          (Finset.univ : Finset (Fin d)) \ q_m.1 := by
      intro j hj
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ j, fun hj_qm ↦ ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      apply hj
      have hxj1 : x₀ j = (q_last.2 j : ℝ) * (2 : ℝ) ^ (k ⟨0, hd⟩) :=
        hx₀_cell.1 j (by rw [hq_univ]; exact Finset.mem_univ j)
      have hxj2 : x₀ j = (q_m.2 j : ℝ) * (2 : ℝ) ^ (k p) := hx₀_qm.1 j hj_qm
      have hz_cast : (z j : ℝ) = ((q_m.2 j * (2 ^ (k p) : ℤ) : ℤ) : ℝ) := by
        dsimp only [z]; push_cast; linarith
      have hz_eq : z j = q_m.2 j * (2 ^ (k p) : ℤ) := Int.cast_injective hz_cast
      exact ⟨q_m.2 j, by rw [mul_comm]; exact hz_eq⟩
    calc (Finset.univ.filter fun j : Fin d ↦ ¬ ((2 ^ (tauExp τ p) : ℤ) ∣ z j)).card
        ≤ ((Finset.univ : Finset (Fin d)) \ q_m.1).card := Finset.card_le_card hsub_compl
      _ = d - q_m.1.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin]
      _ = p.1 := by rw [hCard_m q_m hq_m]; dsimp only [m]; omega
  have hz_real : spaceTauToReal ⟨z, hz_mem⟩ = x₀ := by
    ext j
    have hj_mem : j ∈ q_last.1 := by rw [hq_univ]; exact Finset.mem_univ j
    have hxj := hx₀_cell.1 j hj_mem
    dsimp only [spaceTauToReal, z]
    push_cast
    exact hxj.symm
  have hx₀_in_cov : x₀ ∈ ⋃ p : Fin d, ⋃₀ (𝒱 p) := by
    rw [← hz_real]
    have hx_cov := hCov (Set.mem_univ (⟨z, hz_mem⟩ : SpaceTau τ))
    obtain ⟨i, U, hU, hzU⟩ := Set.mem_iUnion.mp hx_cov
    let p : Fin d :=
      ⟨((τ.orderIsoOfFin rfl).symm i).1, ((τ.orderIsoOfFin rfl).symm i).2⟩
    have hp_eq : embIdx p = i := by
      ext
      simp only [embIdx, tauElem, ← Finset.coe_orderIsoOfFin_apply]
      exact congrArg Subtype.val ((τ.orderIsoOfFin rfl).apply_symm_apply i)
    refine Set.mem_iUnion.mpr ⟨p, spaceTauToReal '' U, ⟨U, hp_eq ▸ hU, rfl⟩,
      ⟨⟨z, hz_mem⟩, hzU, rfl⟩⟩
  obtain ⟨p, U, hU, hx₀U⟩ := Set.mem_iUnion.mp hx₀_in_cov
  have hp_back :
      (⟨d - 1 - (d - 1 - p.1), by omega⟩ : Fin d) = p := Fin.ext (by dsimp; omega)
  exact Set.disjoint_left.mp (st.hDisj ⟨d - 1 - p.1, by omega⟩) hx₀
    ⟨U, hp_back.symm ▸ hU, hx₀U⟩

/-- Strict-disjointness corollary of **Proposition 3.2**: for every countable ordinal `ξ` and every
`τ ∈ shiftedFamilyS ξ`, `τ ∈ Metric.trasdimTwoFamily (SpaceTau τ)`. -/
theorem mem_trasdimTwoFamily_spaceTau {ξ : Ordinal.{0}} {τ : Finset ℕ}
    (hτ : τ ∈ shiftedFamilyS ξ) : τ ∈ Metric.trasdimTwoFamily (SpaceTau τ) :=
  trasdimTwoFamilyNonStrict_subset_trasdimTwoFamily (SpaceTau τ)
    (mem_trasdimTwoFamilyNonStrict_spaceTau hτ)

end Papers.arxiv_2007_07416
