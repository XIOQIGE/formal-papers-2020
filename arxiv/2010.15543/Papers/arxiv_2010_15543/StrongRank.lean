module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Sala, Daniele Taufer, "The
   group structure of elliptic curves over Z/NZ", arXiv:2010.15543,
   https://arxiv.org/abs/2010.15543, DOI: https://doi.org/10.1515/jmc-2023-0025. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ElementaryOps
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.LinearAlgebra.Unimodular

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.RingTheory.FittingIdeal.Matrix

/-!
# Primitivity, Minor Ideals, Strong Rank, and Projective Space over Rings

This module formalizes Section 2 (Preliminaries, up to Condition 6) and Lemma 8 of Section 3 of
*The group structure of elliptic curves over $\mathbb{Z}/N\mathbb{Z}$* (`arXiv:2010.15543`,
Massimiliano Sala and Daniele Taufer).

Given a commutative ring `R`, a finite tuple `v : ι → R` is primitive when its coordinates span the
unit ideal (`isUnimodular_pi_iff_span_eq_top`), and a matrix `A : Matrix (Fin n) (Fin m) R` has
primitive entries (`IsPrimitiveEntries A`) when all its entries generate `⊤`. We record the
real-valued Hasse bound on the Frobenius trace of an elliptic curve over a finite field, bridge
`Matrix.minorIdeal` from `PaperLib.LinearAlgebra.Matrix.ElementaryOps` to the paper's convention
for $I_t(A)$, define the strong rank `strongRank A`, analyze the rank-one equivalence
characterization (together with explicit counterexamples over subsingleton rings and multivariate
polynomial domains when no primitive column combination exists), define projective `n`-space
`ProjectiveSpace n R` as `Rˣ`-orbits of unimodular tuples alongside the rank-one column combination
property `HasRankOneColumnCombination R`, and prove that both local rings and `ZMod N` (`N ≥ 2`)
satisfy this condition.

## Main declarations

* `isUnimodular_pi_iff_span_eq_top`: unimodularity of a finite tuple `v : ι → R` is equivalent to
  its entries spanning the unit ideal `⊤`.
* `IsPrimitiveEntries`, `isPrimitiveEntries_def`, `isPrimitiveEntries_iff_isUnimodular`: matrices
  whose entries generate the unit ideal.
* `neg_two_mul_sqrt_card_le_frobeniusTrace_and_le`: real-valued Hasse bound
  `-2 * √q ≤ t ≤ 2 * √q` for the Frobenius trace of an elliptic curve over a finite field.
* `minorIdeal_of_min_lt`, `minorIdeal_one`, `minorIdeal_two_eq_bot_iff`, `minorIdeal_anti`:
  additional API for `Matrix.minorIdeal` matching the paper's definition of $I_t(A)$.
* `strongRank`, `strongRank_def`, `bddAbove_minorIdeal_ne_bot`, `strongRank_le_min`,
  `isGreatest_strongRank`, `minorIdeal_eq_bot_iff_strongRank_lt`,
  `strongRank_eq_zero_of_subsingleton`, `strongRank_eq_rank`: strong rank
  $\mathrm{rk}(A) = \sup \{t \mid I_t(A) \neq \bot\}$, maximum attainment over nontrivial rings,
  and agreement with `Matrix.rank` over fields.
* `one_le_strongRank_of_isPrimitiveEntries`, `strongRank_eq_one_iff_minorIdeal_two_eq_bot`,
  `strongRank_eq_one_iff_forall_det_fin_two_eq_zero`,
  `exists_units_smul_eq_of_forall_det_fin_two_eq_zero`, `strongRank_eq_one_tfae`: sharp
  unconditional and repaired equivalences for strong rank `1`.
* `not_strongRank_eq_one_of_subsingleton_counterexample`,
  `not_strongRank_eq_one_of_vacuous_colComb_counterexample`: counterexamples showing both
  nontriviality of `R` and existence of a primitive column combination are needed for `(iii) → (i)`
  in Lemma .
* `ProjectiveSpace`, `ProjectiveSpace.mk`, `ProjectiveSpace.mk_eq_mk_iff`,
  `ProjectiveSpace.lift`, `HasRankOneColumnCombination`: projective `n`-space $\mathbb{P}^n(R)$
  and Condition .
* `exists_isUnimodular_mulVec_of_isLocalRing`, `instHasRankOneColumnCombinationOfIsLocalRing`,
  `zmod_exists_isUnimodular_mulVec_of_isPrimitiveEntries`, `instHasRankOneColumnCombinationZMod`,
  `zmod_strongRank_eq_one_tfae`: Condition  for local rings and `ZMod N`,
  yielding the full unconditional strong-rank-one equivalence over `ZMod N` (`N ≥ 2`).

## Source correspondence

* Definition 1 (Primitivity, `main.tex` lines 236–238):
  `Module.IsUnimodular`, `isUnimodular_pi_iff_span_eq_top`, `IsPrimitiveEntries`.
* Subsection 2.1 (Hasse bound, `main.tex` lines 242–251):
  `neg_two_mul_sqrt_card_le_frobeniusTrace_and_le`.
* Definition 2 (Minor ideal, `main.tex` lines 298–302): `Matrix.minorIdeal`,
  `minorIdeal_of_min_lt`, `minorIdeal_one`, `minorIdeal_two_eq_bot_iff`.
* Definition 3 (Strong rank, `main.tex` lines 304–311 and line 313 remark): `strongRank`,
  `isGreatest_strongRank`, `strongRank_eq_rank`.
* Lemma 4 (, `main.tex` lines 316–323):
  `strongRank_eq_one_iff_forall_det_fin_two_eq_zero`,
  `exists_units_smul_eq_of_forall_det_fin_two_eq_zero`, `strongRank_eq_one_tfae`, and
  `zmod_strongRank_eq_one_tfae`.
* Definition 5 (Projective `n`-space, `main.tex` lines 356–363): `ProjectiveSpace`.
* Condition 6 (, `main.tex` lines 367–374): `HasRankOneColumnCombination`.
* Lemma 8 (, `main.tex` lines 432–435):
  `zmod_exists_isUnimodular_mulVec_of_isPrimitiveEntries`, `instHasRankOneColumnCombinationZMod`.

## Formalization Notes

* Lemma 4 (, `main.tex` lines 316–323) states `(i) ↔ (ii) ↔ (iii)` over an
  arbitrary commutative ring `R` assuming only `n, m ≥ 1` and primitive entries. Two hypotheses
  are missing for `(iii) → (i)` (and `[Nontrivial R]` for `(ii) → (i)`):
  1. Over the trivial ring `R = ZMod 1`, `A = 0` (`1 × 1`) has primitive entries, vanishing
     `2 × 2` minors, and satisfies `(iii)`, yet `strongRank A = 0 ≠ 1`
     (`not_strongRank_eq_one_of_subsingleton_counterexample`).
  2. Over the nontrivial integral domain `R = ℝ[X₀, X₁, X₂]`, the `2 × 2` matrix
     `[[X₀, X₁], [X₂, 1 - X₀]]` has primitive entries (`X₀ + (1 - X₀) = 1`) and admits no
     unimodular column combination (by a real projective Intermediate Value Theorem obstruction),
     so `(iii)` holds vacuously while `det A = X₀(1 - X₀) - X₁ X₂ ≠ 0` and `strongRank A ≠ 1`
     (`not_strongRank_eq_one_of_vacuous_colComb_counterexample`).
  `strongRank_eq_one_tfae` proves the sharp repaired equivalence under `[Nontrivial R]` and
  `∃ c, Module.IsUnimodular R (A *ᵥ c)` (also fixing the proof in `main.tex` lines 340–346 when
  individual columns of `A` are not themselves primitive), and `zmod_strongRank_eq_one_tfae`
  recovers the unconditional equivalence over `ZMod N` for `N ≥ 2` via Lemma 8.
-/

public section

namespace Papers.arxiv_2010_15543

open scoped Matrix

/-! ### 1. Primitivity of tuples and matrix entries -/

/-- A finite tuple `v : ι → R` over a commutative ring is unimodular if and only if its entries
generate the unit ideal `⊤`. -/
theorem isUnimodular_pi_iff_span_eq_top {R ι : Type*} [CommRing R] [Finite ι] {v : ι → R} :
    Module.IsUnimodular R v ↔ Ideal.span (Set.range v) = ⊤ := by
  classical
  have := Fintype.ofFinite ι
  rw [(Pi.basisFun R ι).isUnimodular_iff_span_repr_eq_top]
  have hrepr : ((Pi.basisFun R ι).repr v : ι → R) = v := by
    ext i
    exact Pi.basisFun_repr R ι v i
  rw [hrepr]

section PrimitiveEntries

variable {R : Type*} [CommRing R] {n m : ℕ}

/-- A matrix `A : Matrix (Fin n) (Fin m) R` has primitive entries when the ideal generated by all
its entries `A i j` is the unit ideal `⊤`. -/
def IsPrimitiveEntries (A : Matrix (Fin n) (Fin m) R) : Prop :=
  Ideal.span (Set.range (Function.uncurry A)) = ⊤

theorem isPrimitiveEntries_def (A : Matrix (Fin n) (Fin m) R) :
    IsPrimitiveEntries A ↔ Ideal.span (Set.range (Function.uncurry A)) = ⊤ :=
  Iff.rfl

@[simp, grind =]
theorem isPrimitiveEntries_iff_isUnimodular {A : Matrix (Fin n) (Fin m) R} :
    IsPrimitiveEntries A ↔ Module.IsUnimodular R (Function.uncurry A) := by
  rw [isPrimitiveEntries_def, isUnimodular_pi_iff_span_eq_top]

end PrimitiveEntries

/-! ### 2. Real-valued Hasse bound for elliptic curves over finite fields -/

/-- Over a finite field `F`, the Frobenius trace `W.frobeniusTrace = #F + 1 - #W(F)` of an elliptic
curve `W` lies in the real Hasse interval `[-2√(#F), 2√(#F)]`. -/
theorem neg_two_mul_sqrt_card_le_frobeniusTrace_and_le {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    -2 * Real.sqrt (Nat.card F) ≤ (W.frobeniusTrace : ℝ) ∧
      (W.frobeniusTrace : ℝ) ≤ 2 * Real.sqrt (Nat.card F) := by
  have hsq : (W.frobeniusTrace : ℝ) ^ 2 ≤ (2 * Real.sqrt (Nat.card F)) ^ 2 := by
    calc (W.frobeniusTrace : ℝ) ^ 2
      _ = (((Nat.card F : ℤ) + 1 - Nat.card W.toAffine.Point : ℤ) : ℝ) ^ 2 := by
          rw [W.frobeniusTrace_eq_card_point]
      _ = (((Nat.card W.toAffine.Point : ℤ) - ((Nat.card F : ℤ) + 1) : ℤ) : ℝ) ^ 2 := by
          push_cast
          ring
      _ ≤ (4 * (Nat.card F : ℤ) : ℝ) := by exact_mod_cast W.hasse_bound
      _ = 4 * (Nat.card F : ℝ) := by
          push_cast
          ring
      _ = (2 * Real.sqrt (Nat.card F)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          ring
  have hnonneg : 0 ≤ 2 * Real.sqrt (Nat.card F) := by positivity
  have habs : |(W.frobeniusTrace : ℝ)| ≤ 2 * Real.sqrt (Nat.card F) := by
    simpa [abs_of_nonneg hnonneg] using sq_le_sq.mp hsq
  obtain ⟨hlow, hhigh⟩ := abs_le.mp habs
  exact ⟨by linarith, hhigh⟩

/-! ### 3. Minor ideals and strong rank of matrices over commutative rings -/

section MinorIdeal

variable {R : Type*} [CommRing R] {n m : ℕ}

/-- When `min n m < t`, the `t`-minor ideal `A.minorIdeal t` of an `n × m` matrix is `⊥`. -/
theorem minorIdeal_of_min_lt (A : Matrix (Fin n) (Fin m) R) {t : ℕ} (h : min n m < t) :
    A.minorIdeal t = ⊥ := by
  rw [Matrix.minorIdeal_def, Ideal.span_eq_bot]
  rintro _ ⟨⟨r, c⟩, rfl⟩
  dsimp only
  rcases min_lt_iff.mp h with hn_lt | hm_lt
  · have hr : ¬ Function.Injective r := fun hinj ↦
      not_le_of_gt hn_lt (by simpa using Fintype.card_le_of_injective r hinj)
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hr
    exact Matrix.det_zero_of_row_eq hne (by ext k; simp [hij])
  · have hc : ¬ Function.Injective c := fun hinj ↦
      not_le_of_gt hm_lt (by simpa using Fintype.card_le_of_injective c hinj)
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hc
    exact Matrix.det_zero_of_column_eq hne fun k ↦ by simp [hij]

/-- The first minor ideal `A.minorIdeal 1` is generated by all entries of `A`. -/
theorem minorIdeal_one (A : Matrix (Fin n) (Fin m) R) :
    A.minorIdeal 1 = Ideal.span (Set.range (Function.uncurry A)) := by
  rw [Matrix.minorIdeal_def]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨r, c⟩, rfl⟩
    exact ⟨(r 0, c 0), (Matrix.det_fin_one (A.submatrix r c)).symm⟩
  · rintro ⟨⟨i, j⟩, rfl⟩
    exact ⟨(fun _ ↦ i, fun _ ↦ j), Matrix.det_fin_one _⟩

/-- A matrix with primitive entries has first minor ideal equal to `⊤`. -/
theorem minorIdeal_one_eq_top_of_isPrimitiveEntries {A : Matrix (Fin n) (Fin m) R}
    (hA : IsPrimitiveEntries A) :
    A.minorIdeal 1 = ⊤ := by
  rw [minorIdeal_one, (isPrimitiveEntries_def A).mp hA]

/-- The second minor ideal `A.minorIdeal 2` vanishes if and only if all `2 × 2` minors of `A`
vanish. -/
theorem minorIdeal_two_eq_bot_iff {A : Matrix (Fin n) (Fin m) R} :
    A.minorIdeal 2 = ⊥ ↔
      ∀ (i₁ i₂ : Fin n) (j₁ j₂ : Fin m), A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁ = 0 := by
  rw [Matrix.minorIdeal_def, Ideal.span_eq_bot, Set.forall_mem_range]
  constructor
  · intro h i₁ i₂ j₁ j₂
    have hdet := h (![i₁, i₂], ![j₁, j₂])
    dsimp only at hdet
    rwa [Matrix.det_fin_two] at hdet
  · rintro h ⟨r, c⟩
    simpa [Matrix.det_fin_two] using h (r 0) (r 1) (c 0) (c 1)

/-- Minor ideals decrease as the minor size increases: `s ≤ t → A.minorIdeal t ≤ A.minorIdeal s`. -/
theorem minorIdeal_anti (A : Matrix (Fin n) (Fin m) R) {s t : ℕ} (h : s ≤ t) :
    A.minorIdeal t ≤ A.minorIdeal s := by
  rw [Matrix.minorIdeal_eq_minorsIdeal_range, Matrix.minorIdeal_eq_minorsIdeal_range]
  exact (LinearMap.range A.mulVecLin).minorsIdeal_antitone h

end MinorIdeal

section StrongRank

variable {R : Type*} [CommRing R] {n m : ℕ}

/-- The strong rank $\mathrm{rk}(A)$ of `A : Matrix (Fin n) (Fin m) R` is the supremum of
`{t : ℕ | A.minorIdeal t ≠ ⊥}`. Over a nontrivial ring this supremum is a maximum attained in
`[0, min n m]` (`isGreatest_strongRank`). -/
noncomputable def strongRank (A : Matrix (Fin n) (Fin m) R) : ℕ :=
  sSup {t : ℕ | A.minorIdeal t ≠ ⊥}

theorem strongRank_def (A : Matrix (Fin n) (Fin m) R) :
    strongRank A = sSup {t : ℕ | A.minorIdeal t ≠ ⊥} := by
  rfl

/-- The set of minor sizes at which `A.minorIdeal t ≠ ⊥` is bounded above by `min n m`. -/
theorem bddAbove_minorIdeal_ne_bot (A : Matrix (Fin n) (Fin m) R) :
    BddAbove {t : ℕ | A.minorIdeal t ≠ ⊥} :=
  ⟨min n m, fun _ ht ↦ not_lt.mp fun hlt ↦ ht (minorIdeal_of_min_lt A hlt)⟩

/-- The strong rank of an `n × m` matrix never exceeds `min n m`. -/
theorem strongRank_le_min (A : Matrix (Fin n) (Fin m) R) :
    strongRank A ≤ min n m := by
  rw [strongRank_def]
  rcases Set.eq_empty_or_nonempty {t : ℕ | A.minorIdeal t ≠ ⊥} with hemp | hne
  · simp [hemp]
  · exact csSup_le hne fun _ ht ↦ not_lt.mp fun hlt ↦ ht (minorIdeal_of_min_lt A hlt)

/-- Over a subsingleton ring, every ideal equals `⊥`, so `{t | A.minorIdeal t ≠ ⊥}` is empty and
`strongRank A = 0`. -/
@[simp]
theorem strongRank_eq_zero_of_subsingleton [Subsingleton R] (A : Matrix (Fin n) (Fin m) R) :
    strongRank A = 0 := by
  have hemp : {t : ℕ | A.minorIdeal t ≠ ⊥} = ∅ := by
    ext t
    simp [Subsingleton.elim (A.minorIdeal t) ⊥]
  simp [strongRank_def, hemp]

/-- Over a nontrivial commutative ring, `strongRank A` is the greatest element of
`{t : ℕ | A.minorIdeal t ≠ ⊥}`. -/
theorem isGreatest_strongRank [Nontrivial R] (A : Matrix (Fin n) (Fin m) R) :
    IsGreatest {t : ℕ | A.minorIdeal t ≠ ⊥} (strongRank A) := by
  have h0 : (0 : ℕ) ∈ {t : ℕ | A.minorIdeal t ≠ ⊥} := by
    simp [bot_ne_top.symm]
  exact ⟨Nat.sSup_mem ⟨0, h0⟩ (bddAbove_minorIdeal_ne_bot A),
    fun _ ht ↦ le_csSup (bddAbove_minorIdeal_ne_bot A) ht⟩

/-- Over a nontrivial commutative ring, `A.minorIdeal t = ⊥` if and only if `strongRank A < t`. -/
theorem minorIdeal_eq_bot_iff_strongRank_lt [Nontrivial R] {A : Matrix (Fin n) (Fin m) R} {t : ℕ} :
    A.minorIdeal t = ⊥ ↔ strongRank A < t := by
  obtain ⟨hmem, hmax⟩ := isGreatest_strongRank A
  constructor
  · intro ht
    by_contra! hle
    exact hmem (le_bot_iff.mp (ht ▸ minorIdeal_anti A hle))
  · intro hlt
    by_contra hne
    exact not_le_of_gt hlt (hmax hne)

/-- Over a field, the strong rank of a matrix coincides with its usual linear-algebraic rank. -/
@[simp]
theorem strongRank_eq_rank {K : Type*} [Field K] (A : Matrix (Fin n) (Fin m) K) :
    strongRank A = A.rank := by
  have hlt (t : ℕ) : strongRank A < t ↔ A.rank < t := by
    rw [← minorIdeal_eq_bot_iff_strongRank_lt, Matrix.minorIdeal_eq_minorsIdeal_range,
      Submodule.minorsIdeal_eq_bot_iff_finrank_lt, ← Matrix.rank]
  exact le_antisymm
    (not_lt.mp ((hlt (strongRank A)).not.mp (lt_irrefl _)))
    (not_lt.mp ((hlt A.rank).not.mpr (lt_irrefl _)))

end StrongRank

/-! ### 4. Strong rank one equivalences and hypothesis-sharpness counterexamples -/

section RankOne

variable {R : Type*} [CommRing R] {n m : ℕ}

/-- Over a nontrivial commutative ring, a matrix with primitive entries has strong rank at least
`1`. -/
theorem one_le_strongRank_of_isPrimitiveEntries [Nontrivial R] {A : Matrix (Fin n) (Fin m) R}
    (hA : IsPrimitiveEntries A) :
    1 ≤ strongRank A := by
  have h1 : A.minorIdeal 1 ≠ ⊥ := by
    rw [minorIdeal_one_eq_top_of_isPrimitiveEntries hA]
    exact top_ne_bot
  exact (isGreatest_strongRank A).2 h1

/-- Over a nontrivial commutative ring, a matrix with primitive entries has strong rank `1` if and
only if its second minor ideal vanishes. -/
theorem strongRank_eq_one_iff_minorIdeal_two_eq_bot [Nontrivial R] {A : Matrix (Fin n) (Fin m) R}
    (hA : IsPrimitiveEntries A) :
    strongRank A = 1 ↔ A.minorIdeal 2 = ⊥ := by
  have h1 : 1 ≤ strongRank A := one_le_strongRank_of_isPrimitiveEntries hA
  rw [minorIdeal_eq_bot_iff_strongRank_lt]
  exact ⟨fun h ↦ h ▸ Nat.lt_succ_self 1, fun h ↦ le_antisymm (Nat.lt_succ_iff.mp h) h1⟩

/-- Over a nontrivial commutative ring, a matrix with primitive entries has strong rank `1` if and
only if all its `2 × 2` minors vanish. -/
theorem strongRank_eq_one_iff_forall_det_fin_two_eq_zero [Nontrivial R]
    {A : Matrix (Fin n) (Fin m) R} (hA : IsPrimitiveEntries A) :
    strongRank A = 1 ↔
      ∀ (i₁ i₂ : Fin n) (j₁ j₂ : Fin m), A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁ = 0 :=
  (strongRank_eq_one_iff_minorIdeal_two_eq_bot hA).trans minorIdeal_two_eq_bot_iff

/-- Over an arbitrary commutative ring (not necessarily nontrivial), if all `2 × 2` minors of `A`
vanish, then any two unimodular column combinations of `A` differ by a unit of `R`. -/
theorem exists_units_smul_eq_of_forall_det_fin_two_eq_zero {A : Matrix (Fin n) (Fin m) R}
    (hminors : ∀ (i₁ i₂ : Fin n) (j₁ j₂ : Fin m), A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁ = 0)
    {v₁ v₂ : Fin n → R} (hv₁_col : ∃ c, A *ᵥ c = v₁) (hv₁ : Module.IsUnimodular R v₁)
    (hv₂_col : ∃ c, A *ᵥ c = v₂) (hv₂ : Module.IsUnimodular R v₂) :
    ∃ u : Rˣ, v₂ = u • v₁ := by
  obtain ⟨c₁, rfl⟩ := hv₁_col
  obtain ⟨c₂, rfl⟩ := hv₂_col
  have ha : Ideal.span (Set.range (A *ᵥ c₁)) = ⊤ := isUnimodular_pi_iff_span_eq_top.mp hv₁
  have hb : Ideal.span (Set.range (A *ᵥ c₂)) = ⊤ := isUnimodular_pi_iff_span_eq_top.mp hv₂
  have hab : ∀ i j : Fin n, (A *ᵥ c₂) i * (A *ᵥ c₁) j = (A *ᵥ c₂) j * (A *ᵥ c₁) i := by
    intro i j
    rw [← sub_eq_zero]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun k₂ _ ↦ Finset.sum_eq_zero fun k₁ _ ↦ ?_
    have hdet := hminors i j k₂ k₁
    calc
      A i k₂ * c₂ k₂ * (A j k₁ * c₁ k₁) - A j k₂ * c₂ k₂ * (A i k₁ * c₁ k₁) =
          (A i k₂ * A j k₁ - A i k₁ * A j k₂) * (c₂ k₂ * c₁ k₁) := by ring
      _ = 0 := by rw [hdet, zero_mul]
  obtain ⟨u, hu⟩ := (TauCeti.forall_mul_eq_mul_iff_exists_units ha hb).mp hab
  exact ⟨u, funext fun i ↦ by simpa [Units.smul_def] using hu i⟩

/-- If `A` admits at least one unimodular column combination and any two unimodular column
combinations of `A` differ by a unit of `R`, then all `2 × 2` minors of `A` vanish. -/
private lemma forall_det_fin_two_eq_zero_of_unimodular_colComb_unique
    {A : Matrix (Fin n) (Fin m) R}
    (hcol : ∃ c : Fin m → R, Module.IsUnimodular R (A *ᵥ c))
    (huniq : ∀ v₁ v₂ : Fin n → R,
      (∃ c, A *ᵥ c = v₁) → Module.IsUnimodular R v₁ →
      (∃ c, A *ᵥ c = v₂) → Module.IsUnimodular R v₂ →
      ∃ u : Rˣ, v₂ = u • v₁) :
    ∀ (i₁ i₂ : Fin n) (j₁ j₂ : Fin m), A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁ = 0 := by
  obtain ⟨c₀, hc₀⟩ := hcol
  set v₀ : Fin n → R := A *ᵥ c₀
  obtain ⟨φ, hφ⟩ := Module.isUnimodular_iff.mp hc₀
  have hcol_eq (k : Fin m) : A.col k = φ (A.col k) • v₀ := by
    let ck : Fin m → R := (1 - φ (A.col k)) • c₀ + Pi.single k 1
    let wk : Fin n → R := A *ᵥ ck
    have hwk_eq : wk = (1 - φ (A.col k)) • v₀ + A.col k := by
      simp [wk, ck, v₀, Matrix.mulVec_add, Matrix.mulVec_smul]
    have hφ_wk : φ wk = 1 := by
      rw [hwk_eq, map_add, map_smul, smul_eq_mul, hφ, mul_one, sub_add_cancel]
    have hwk_uni : Module.IsUnimodular R wk := Module.isUnimodular_of_apply_eq_one hφ_wk
    obtain ⟨u, hu⟩ := huniq v₀ wk ⟨c₀, rfl⟩ hc₀ ⟨ck, rfl⟩ hwk_uni
    have hu_one : (u : R) = 1 := by
      have happ := congrArg φ hu
      rw [hφ_wk, Units.smul_def, map_smul, smul_eq_mul, hφ, mul_one] at happ
      exact happ.symm
    have hwk_v₀ : wk = v₀ := by
      rw [hu, Units.smul_def, hu_one, one_smul]
    rw [hwk_eq, sub_smul, one_smul] at hwk_v₀
    ext i
    have hi := congrFun hwk_v₀ i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
    calc
      A.col k i = (v₀ i - φ (A.col k) * v₀ i + A.col k i) - v₀ i + φ (A.col k) * v₀ i := by ring
      _ = v₀ i - v₀ i + φ (A.col k) * v₀ i := by rw [hi]
      _ = (φ (A.col k) • v₀) i := by simp [Pi.smul_apply, smul_eq_mul]
  intro i₁ i₂ j₁ j₂
  have h₁₁ : A i₁ j₁ = φ (A.col j₁) * v₀ i₁ := congrFun (hcol_eq j₁) i₁
  have h₂₂ : A i₂ j₂ = φ (A.col j₂) * v₀ i₂ := congrFun (hcol_eq j₂) i₂
  have h₁₂ : A i₁ j₂ = φ (A.col j₂) * v₀ i₁ := congrFun (hcol_eq j₂) i₁
  have h₂₁ : A i₂ j₁ = φ (A.col j₁) * v₀ i₂ := congrFun (hcol_eq j₁) i₂
  rw [h₁₁, h₂₂, h₁₂, h₂₁]
  ring

/-- **Sharp rank-one equivalence over commutative rings.** Over a nontrivial commutative ring `R`,
for an `n × m` matrix `A` with primitive entries that admits at least one unimodular column
combination, the following are equivalent:
1. `strongRank A = 1`;
2. all `2 × 2` minors of `A` vanish;
3. all unimodular column combinations of `A` agree up to `Rˣ`-multiples. -/
theorem strongRank_eq_one_tfae [Nontrivial R] {A : Matrix (Fin n) (Fin m) R}
    (hA : IsPrimitiveEntries A)
    (hcol : ∃ c : Fin m → R, Module.IsUnimodular R (A *ᵥ c)) :
    List.TFAE [
      strongRank A = 1,
      ∀ (i₁ i₂ : Fin n) (j₁ j₂ : Fin m), A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁ = 0,
      ∀ v₁ v₂ : Fin n → R,
        (∃ c, A *ᵥ c = v₁) → Module.IsUnimodular R v₁ →
        (∃ c, A *ᵥ c = v₂) → Module.IsUnimodular R v₂ →
        ∃ u : Rˣ, v₂ = u • v₁] := by
  tfae_have 1 ↔ 2 := strongRank_eq_one_iff_forall_det_fin_two_eq_zero hA
  tfae_have 2 → 3 := fun h2 _ _ hv₁_col hv₁ hv₂_col hv₂ ↦
    exists_units_smul_eq_of_forall_det_fin_two_eq_zero h2 hv₁_col hv₁ hv₂_col hv₂
  tfae_have 3 → 2 := forall_det_fin_two_eq_zero_of_unimodular_colComb_unique hcol
  tfae_finish

/-- **Subsingleton counterexample to the unguarded strong-rank-one equivalence.** Over `R = ZMod 1`
with `n = m = 1`, the zero matrix has primitive entries, vanishing `2 × 2` minors, and unique
unimodular column combinations up to units, yet `strongRank A = 0 ≠ 1`. -/
theorem not_strongRank_eq_one_of_subsingleton_counterexample :
    ∃ A : Matrix (Fin 1) (Fin 1) (ZMod 1),
      IsPrimitiveEntries A ∧
      (∀ (i₁ i₂ : Fin 1) (j₁ j₂ : Fin 1), A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁ = 0) ∧
      (∀ v₁ v₂ : Fin 1 → ZMod 1,
        (∃ c, A *ᵥ c = v₁) → Module.IsUnimodular (ZMod 1) v₁ →
        (∃ c, A *ᵥ c = v₂) → Module.IsUnimodular (ZMod 1) v₂ →
        ∃ u : (ZMod 1)ˣ, v₂ = u • v₁) ∧
      strongRank A = 0 ∧
      strongRank A ≠ 1 := by
  refine ⟨0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isPrimitiveEntries_def]
    exact Subsingleton.elim _ _
  · intro _ _ _ _
    exact Subsingleton.elim _ _
  · intro _ _ _ _ _ _
    exact ⟨1, Subsingleton.elim _ _⟩
  · exact strongRank_eq_zero_of_subsingleton 0
  · rw [strongRank_eq_zero_of_subsingleton]
    exact Nat.zero_ne_one

/-- Evaluating any polynomial in `MvPolynomial (Fin 3) ℝ` along a continuous path `ℝ → Fin 3 → ℝ`
defines a continuous real-valued function. -/
private lemma continuous_mvPolynomial_eval {φ : ℝ → Fin 3 → ℝ} (hφ : Continuous φ)
    (P : MvPolynomial (Fin 3) ℝ) :
    Continuous fun t ↦ MvPolynomial.eval (φ t) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C] using continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul ((continuous_apply i).comp hφ)

/-- **Integral-domain counterexample to `(iii) → (i)` without a unimodular column combination.**
Over `R = MvPolynomial (Fin 3) ℝ` (`n = m = 2`), the matrix `[[X₀, X₁], [X₂, 1 - X₀]]` has
primitive entries (`X₀ + (1 - X₀) = 1`) and admits no unimodular column combination (so uniqueness
of unimodular column combinations up to units holds vacuously), yet its `2 × 2` determinant
`X₀(1 - X₀) - X₁ X₂` is nonzero and `strongRank A ≠ 1`. -/
theorem not_strongRank_eq_one_of_vacuous_colComb_counterexample :
    ∃ A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3) ℝ),
      IsPrimitiveEntries A ∧
      (¬ ∃ c : Fin 2 → MvPolynomial (Fin 3) ℝ,
        Module.IsUnimodular (MvPolynomial (Fin 3) ℝ) (A *ᵥ c)) ∧
      (∀ v₁ v₂ : Fin 2 → MvPolynomial (Fin 3) ℝ,
        (∃ c, A *ᵥ c = v₁) → Module.IsUnimodular (MvPolynomial (Fin 3) ℝ) v₁ →
        (∃ c, A *ᵥ c = v₂) → Module.IsUnimodular (MvPolynomial (Fin 3) ℝ) v₂ →
        ∃ u : (MvPolynomial (Fin 3) ℝ)ˣ, v₂ = u • v₁) ∧
      strongRank A ≠ 1 ∧
      ¬ ∀ (i₁ i₂ : Fin 2) (j₁ j₂ : Fin 2), A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁ = 0 := by
  let A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3) ℝ) :=
    Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then MvPolynomial.X 0 else MvPolynomial.X 1
      else
        if j = 0 then MvPolynomial.X 2 else 1 - MvPolynomial.X 0
  have hA : IsPrimitiveEntries A := by
    rw [isPrimitiveEntries_def, Ideal.eq_top_iff_one]
    have h00 : MvPolynomial.X (0 : Fin 3) ∈ Ideal.span (Set.range (Function.uncurry A)) :=
      Ideal.subset_span ⟨(0, 0), rfl⟩
    have h11 : (1 - MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) ∈
        Ideal.span (Set.range (Function.uncurry A)) :=
      Ideal.subset_span ⟨(1, 1), rfl⟩
    simpa using add_mem h00 h11
  have hno_col : ¬ ∃ c : Fin 2 → MvPolynomial (Fin 3) ℝ,
      Module.IsUnimodular (MvPolynomial (Fin 3) ℝ) (A *ᵥ c) := by
    rintro ⟨c, hc⟩
    obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp hc
    have hw_decomp : A *ᵥ c =
        (A *ᵥ c) 0 • Pi.single 0 1 + (A *ᵥ c) 1 • Pi.single 1 1 := by
      ext i
      fin_cases i <;> simp
    rw [hw_decomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hf
    let φ : ℝ → Fin 3 → ℝ := fun t ↦
      ![Real.cos t ^ 2, Real.cos t * Real.sin t, Real.cos t * Real.sin t]
    have hφ_cont : Continuous φ := by
      refine continuous_pi fun k ↦ ?_
      fin_cases k
      · exact Real.continuous_cos.pow 2
      · exact Real.continuous_cos.mul Real.continuous_sin
      · exact Real.continuous_cos.mul Real.continuous_sin
    have hφ_pi : φ Real.pi = φ 0 := by
      ext k
      fin_cases k <;> simp [φ]
    let U : ℝ → ℝ := fun t ↦ MvPolynomial.eval (φ t) (c 0)
    let V : ℝ → ℝ := fun t ↦ MvPolynomial.eval (φ t) (c 1)
    let g : ℝ → ℝ := fun t ↦ U t * Real.cos t + V t * Real.sin t
    have hg_cont : Continuous g :=
      ((continuous_mvPolynomial_eval hφ_cont (c 0)).mul Real.continuous_cos).add
        ((continuous_mvPolynomial_eval hφ_cont (c 1)).mul Real.continuous_sin)
    have hg_pi : g Real.pi = -g 0 := by
      simp [g, U, V, hφ_pi]
    have hzero : ∃ t₀ ∈ Set.Icc 0 Real.pi, g t₀ = 0 := by
      rcases le_total (g 0) 0 with hg0 | hg0
      · exact intermediate_value_Icc Real.pi_pos.le hg_cont.continuousOn
          ⟨hg0, by linarith⟩
      · exact intermediate_value_Icc' Real.pi_pos.le hg_cont.continuousOn
          ⟨by linarith, hg0⟩
    obtain ⟨t₀, -, hgt₀⟩ := hzero
    have heval0 : MvPolynomial.eval (φ t₀) ((A *ᵥ c) 0) = 0 := by
      have h0 : (A *ᵥ c) 0 = MvPolynomial.X 0 * c 0 + MvPolynomial.X 1 * c 1 := by
        simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [h0]
      simp only [map_add, map_mul, MvPolynomial.eval_X, φ, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      change Real.cos t₀ ^ 2 * U t₀ + Real.cos t₀ * Real.sin t₀ * V t₀ = 0
      calc
        Real.cos t₀ ^ 2 * U t₀ + Real.cos t₀ * Real.sin t₀ * V t₀ =
            Real.cos t₀ * g t₀ := by
          dsimp [g]
          ring
        _ = 0 := by rw [hgt₀, mul_zero]
    have heval1 : MvPolynomial.eval (φ t₀) ((A *ᵥ c) 1) = 0 := by
      have h1 : (A *ᵥ c) 1 = MvPolynomial.X 2 * c 0 + (1 - MvPolynomial.X 0) * c 1 := by
        simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [h1]
      simp only [map_add, map_mul, map_sub, map_one, MvPolynomial.eval_X, φ,
        Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      change Real.cos t₀ * Real.sin t₀ * U t₀ + (1 - Real.cos t₀ ^ 2) * V t₀ = 0
      have hsin_sq : 1 - Real.cos t₀ ^ 2 = Real.sin t₀ ^ 2 := by
        linarith [Real.cos_sq_add_sin_sq t₀]
      rw [hsin_sq]
      calc
        Real.cos t₀ * Real.sin t₀ * U t₀ + Real.sin t₀ ^ 2 * V t₀ =
            Real.sin t₀ * g t₀ := by
          dsimp [g]
          ring
        _ = 0 := by rw [hgt₀, mul_zero]
    have hev := congrArg (MvPolynomial.eval (φ t₀)) hf
    simp [heval0, heval1] at hev
  have hnot_minors :
      ¬ ∀ (i₁ i₂ : Fin 2) (j₁ j₂ : Fin 2), A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁ = 0 := by
    intro hmin
    have hdet0 := hmin 0 1 0 1
    have hev := congrArg (MvPolynomial.eval ![0, 1, 1]) hdet0
    norm_num [A] at hev
  have hnot_rk1 : strongRank A ≠ 1 := fun hrk ↦
    hnot_minors ((strongRank_eq_one_iff_forall_det_fin_two_eq_zero hA).mp hrk)
  refine ⟨A, hA, hno_col, ?_, hnot_rk1, hnot_minors⟩
  rintro v₁ v₂ ⟨c, rfl⟩ hv₁ _ _
  exact (hno_col ⟨c, hv₁⟩).elim

end RankOne

/-! ### 5. Projective `n`-space over commutative rings and the rank-one column condition -/

/-- Equivalence relation on unimodular `(n + 1)`-tuples identifying `Rˣ`-multiples. -/
private def unimodularSetoid (n : ℕ) (R : Type*) [CommRing R] :
    Setoid {v : Fin (n + 1) → R // Module.IsUnimodular R v} where
  r v w := ∃ u : Rˣ, u • w.1 = v.1
  iseqv :=
    { refl := fun v ↦ ⟨1, one_smul _ _⟩
      symm := fun ⟨u, hu⟩ ↦ ⟨u⁻¹, by rw [← hu, inv_smul_smul]⟩
      trans := fun ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ ↦ ⟨u₁ * u₂, by rw [mul_smul, h₂, h₁]⟩ }

/-- The projective `n`-space $\mathbb{P}^n(R)$ over a commutative ring `R`, defined as the quotient
of the subtype `{v : Fin (n + 1) → R // Module.IsUnimodular R v}` of primitive `(n + 1)`-tuples by
the scalar multiplication action of `Rˣ`. -/
def ProjectiveSpace (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  Quotient (unimodularSetoid n R)

namespace ProjectiveSpace

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Homogeneous coordinate constructor `(X₀ : ⋯ : Xₙ) ∈ ProjectiveSpace n R` from a unimodular
tuple `v : Fin (n + 1) → R`. -/
def mk (v : Fin (n + 1) → R) (hv : Module.IsUnimodular R v) : ProjectiveSpace n R :=
  Quotient.mk (unimodularSetoid n R) ⟨v, hv⟩

/-- Two unimodular `(n + 1)`-tuples represent the same point of `ProjectiveSpace n R` if and only
if they differ by a unit `u : Rˣ`. -/
@[simp, grind =]
theorem mk_eq_mk_iff {v w : Fin (n + 1) → R} (hv : Module.IsUnimodular R v)
    (hw : Module.IsUnimodular R w) :
    mk v hv = mk w hw ↔ ∃ u : Rˣ, u • w = v :=
  Quotient.eq (r := unimodularSetoid n R)

/-- Induction principle for `ProjectiveSpace n R` along homogeneous coordinate representatives. -/
@[elab_as_elim]
theorem ind {motive : ProjectiveSpace n R → Prop}
    (hmk : ∀ (v : Fin (n + 1) → R) (hv : Module.IsUnimodular R v), motive (mk v hv))
    (p : ProjectiveSpace n R) : motive p :=
  Quotient.ind (fun ⟨v, hv⟩ ↦ hmk v hv) p

/-- Descend an `Rˣ`-invariant map on unimodular `(n + 1)`-tuples to `ProjectiveSpace n R`. -/
protected def lift {α : Type*}
    (f : ∀ v : Fin (n + 1) → R, Module.IsUnimodular R v → α)
    (hf : ∀ (u : Rˣ) (v : Fin (n + 1) → R) (hv : Module.IsUnimodular R v),
      f (u • v) ((Units.isUnimodular_smul_iff u).mpr hv) = f v hv)
    (p : ProjectiveSpace n R) : α :=
  Quotient.lift (fun v ↦ f v.1 v.2)
    (fun ⟨v, hv⟩ ⟨w, hw⟩ ⟨u, hu⟩ ↦ by
      subst hu
      exact hf u w hw) p

@[simp, grind =]
protected theorem lift_mk {α : Type*}
    (f : ∀ v : Fin (n + 1) → R, Module.IsUnimodular R v → α)
    (hf : ∀ (u : Rˣ) (v : Fin (n + 1) → R) (hv : Module.IsUnimodular R v),
      f (u • v) ((Units.isUnimodular_smul_iff u).mpr hv) = f v hv)
    (v : Fin (n + 1) → R) (hv : Module.IsUnimodular R v) :
    ProjectiveSpace.lift f hf (mk v hv) = f v hv := by
  rfl

/-- Projective `n`-space over any commutative ring `R` is nonempty, witnessed by `(1 : 0 : ⋯ : 0)`.
-/
instance instNonempty : Nonempty (ProjectiveSpace n R) :=
  ⟨mk (Pi.single 0 1) (IsUnit.isUnimodular_pi (i := 0) (by simp))⟩

end ProjectiveSpace

/-- Condition on a commutative ring `R` ensuring that every matrix of strong rank `1` with
primitive entries admits a unimodular column combination. Under this condition, elliptic curves over
`R` enjoy well-defined projective addition laws extending reductions modulo maximal ideals. -/
class HasRankOneColumnCombination (R : Type*) [CommRing R] : Prop where
  /-- Every `n × m` matrix (`1 ≤ n`, `1 ≤ m`) of strong rank `1` with primitive entries admits an
  `R`-linear combination of its columns that is unimodular. -/
  exists_isUnimodular_mulVec ⦃n m : ℕ⦄ :
    1 ≤ n → 1 ≤ m → ∀ A : Matrix (Fin n) (Fin m) R,
      strongRank A = 1 → IsPrimitiveEntries A →
      ∃ c : Fin m → R, Module.IsUnimodular R (A *ᵥ c)

/-! ### 6. Primitive column combinations over local rings and `ZMod N` -/

/-- Over any local ring `R`, every matrix with primitive entries has a unit entry, hence admits a
standard basis vector as a unimodular column combination. -/
theorem exists_isUnimodular_mulVec_of_isLocalRing {R : Type*} [CommRing R] [IsLocalRing R]
    {n m : ℕ} {A : Matrix (Fin n) (Fin m) R} (hA : IsPrimitiveEntries A) :
    ∃ c : Fin m → R, Module.IsUnimodular R (A *ᵥ c) := by
  have huni : Module.IsUnimodular R (Function.uncurry A) :=
    isPrimitiveEntries_iff_isUnimodular.mp hA
  obtain ⟨⟨i, j⟩, hij⟩ := TauCeti.Module.isUnimodular_iff_exists_isUnit.mp huni
  refine ⟨Pi.single j 1, ?_⟩
  have hcol : (A *ᵥ Pi.single j 1) i = A i j := by
    simp
  exact IsUnit.isUnimodular_pi (i := i) (hcol ▸ hij)

/-- Every local ring satisfies `HasRankOneColumnCombination`. -/
instance instHasRankOneColumnCombinationOfIsLocalRing (R : Type*) [CommRing R] [IsLocalRing R] :
    HasRankOneColumnCombination R where
  exists_isUnimodular_mulVec _ _ _ _ _ _ hA :=
    exists_isUnimodular_mulVec_of_isLocalRing hA

/-- An element `y : ZMod (p ^ e)` (`p` prime, `e ≠ 0`) whose reduction modulo `p` is nonzero is a
unit in `ZMod (p ^ e)`. -/
private lemma isUnit_of_castHom_prime_ne_zero {p e : ℕ} (hp : p.Prime) (he : e ≠ 0)
    {y : ZMod (p ^ e)} (hy : ZMod.castHom (dvd_pow_self p he) (ZMod p) y ≠ 0) :
    IsUnit y := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hy_cast : (y.val : ZMod (p ^ e)) = y := ZMod.natCast_zmod_val y
  have hy_mod : (y.val : ZMod p) ≠ 0 := by
    rwa [← map_natCast (ZMod.castHom (dvd_pow_self p he) (ZMod p)) y.val, hy_cast]
  have hndvd : ¬ p ∣ y.val := by
    rwa [← ZMod.natCast_eq_zero_iff]
  have hcop : y.val.Coprime (p ^ e) := (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right e
  rw [← hy_cast]
  exact (ZMod.isUnit_iff_coprime y.val (p ^ e)).mpr hcop

/-- Over `ZMod N` with `2 ≤ N`, every `n × m` matrix (`1 ≤ n`, `1 ≤ m`) whose entries are primitive
admits a linear combination of its columns that is primitive (`Module.IsUnimodular`). -/
theorem zmod_exists_isUnimodular_mulVec_of_isPrimitiveEntries {N n m : ℕ}
    (hN : 2 ≤ N) {A : Matrix (Fin n) (Fin m) (ZMod N)}
    (hA : IsPrimitiveEntries A) :
    ∃ c : Fin m → ZMod N, Module.IsUnimodular (ZMod N) (A *ᵥ c) := by
  classical
  have hN0 : N ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two hN)
  let e := ZMod.equivPi N hN0
  have h1_mem : (1 : ZMod N) ∈ Ideal.span (Set.range (Function.uncurry A)) := by
    rw [(isPrimitiveEntries_def A).mp hA]
    exact Submodule.mem_top
  obtain ⟨β, hβ⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h1_mem
  have hp_exists (p : N.primeFactors) :
      ∃ (i : Fin n) (j : Fin m) (inv : ZMod ((p : ℕ) ^ N.factorization p)),
        inv * e (A i j) p = 1 := by
    have hp_prime : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
    have he_ne : N.factorization (p : ℕ) ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact p.2
    let π : ZMod N →+* ZMod ((p : ℕ) ^ N.factorization p) :=
      (Pi.evalRingHom (fun q : N.primeFactors ↦ ZMod ((q : ℕ) ^ N.factorization q)) p).comp
        e.toRingHom
    let qMap : ZMod ((p : ℕ) ^ N.factorization p) →+* ZMod p :=
      ZMod.castHom (dvd_pow_self (p : ℕ) he_ne) (ZMod p)
    have : Fact (p : ℕ).Prime := ⟨hp_prime⟩
    have hsum_ne : (qMap.comp π) (β.sum fun rc r ↦ r • Function.uncurry A rc) ≠ 0 := by
      rw [hβ, map_one]
      exact one_ne_zero
    rw [Finsupp.sum, map_sum] at hsum_ne
    obtain ⟨rc, -, hrc_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    simp only [RingHom.comp_apply, smul_eq_mul, map_mul] at hrc_ne
    have hentry_ne : qMap (e (A rc.1 rc.2) p) ≠ 0 := right_ne_zero_of_mul hrc_ne
    obtain ⟨u, hu⟩ := isUnit_of_castHom_prime_ne_zero hp_prime he_ne hentry_ne
    exact ⟨rc.1, rc.2, ↑u⁻¹, by rw [← hu, Units.inv_mul]⟩
  choose idxI idxJ invVal hinv using hp_exists
  let c : Fin m → ZMod N := fun j ↦
    e.symm fun p ↦ if j = idxJ p then 1 else 0
  let α : Fin n → ZMod N := fun i ↦
    e.symm fun p ↦ if i = idxI p then invVal p else 0
  have hdot : ∑ i : Fin n, α i * (A *ᵥ c) i = 1 := by
    apply e.injective
    ext p
    let evalP : ZMod N →+* ZMod ((p : ℕ) ^ N.factorization p) :=
      (Pi.evalRingHom (fun q : N.primeFactors ↦ ZMod ((q : ℕ) ^ N.factorization q)) p).comp
        e.toRingHom
    have hmulVec (i : Fin n) : (A *ᵥ c) i = ∑ j : Fin m, A i j * c j := rfl
    change evalP (∑ i : Fin n, α i * (A *ᵥ c) i) = evalP 1
    simp_rw [hmulVec]
    simp only [map_sum, map_mul, map_one]
    have hα (i : Fin n) : evalP (α i) = if i = idxI p then invVal p else 0 := by
      simp [evalP, α]
    have hc (j : Fin m) : evalP (c j) = if j = idxJ p then 1 else 0 := by
      simp [evalP, c]
    simp_rw [hα, hc]
    simp only [mul_boole, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hinv p
  refine ⟨c, Module.isUnimodular_of_apply_eq_one
    (f := { toFun := fun w ↦ ∑ i, α i * w i
            map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun r x ↦ by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring }) hdot⟩

/-- For every nonzero `N : ℕ`, `ZMod N` satisfies `HasRankOneColumnCombination` (vacuously for
`N = 1` since `strongRank = 0 ≠ 1`, and for `2 ≤ N` since every matrix with primitive entries over
`ZMod N` admits a primitive column combination). -/
instance instHasRankOneColumnCombinationZMod (N : ℕ) [NeZero N] :
    HasRankOneColumnCombination (ZMod N) where
  exists_isUnimodular_mulVec _ _ _ _ A hrk hA := by
    have hN0 : N ≠ 0 := NeZero.ne N
    rcases eq_or_ne N 1 with rfl | hN1
    · exfalso
      rw [strongRank_eq_zero_of_subsingleton] at hrk
      exact Nat.zero_ne_one hrk
    · have hN2 : 2 ≤ N := by omega
      exact zmod_exists_isUnimodular_mulVec_of_isPrimitiveEntries hN2 hA

/-- **Unconditional strong-rank-one equivalence over `ZMod N` (`2 ≤ N`).** Over `ZMod N` with
`2 ≤ N`, for any `n × m` matrix `A` with primitive entries, strong rank `1`, vanishing of all
`2 × 2` minors, and uniqueness of primitive column combinations up to `(ZMod N)ˣ` are
unconditionally equivalent. -/
theorem zmod_strongRank_eq_one_tfae {N n m : ℕ} (hN : 2 ≤ N)
    {A : Matrix (Fin n) (Fin m) (ZMod N)} (hA : IsPrimitiveEntries A) :
    List.TFAE [
      strongRank A = 1,
      ∀ (i₁ i₂ : Fin n) (j₁ j₂ : Fin m), A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁ = 0,
      ∀ v₁ v₂ : Fin n → ZMod N,
        (∃ c, A *ᵥ c = v₁) → Module.IsUnimodular (ZMod N) v₁ →
        (∃ c, A *ᵥ c = v₂) → Module.IsUnimodular (ZMod N) v₂ →
        ∃ u : (ZMod N)ˣ, v₂ = u • v₁] := by
  have : Fact (1 < N) := ⟨Nat.lt_of_lt_of_le Nat.one_lt_two hN⟩
  exact strongRank_eq_one_tfae hA
    (zmod_exists_isUnimodular_mulVec_of_isPrimitiveEntries hN hA)

end Papers.arxiv_2010_15543
