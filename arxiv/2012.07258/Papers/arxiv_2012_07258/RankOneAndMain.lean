module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayoung Choi, Seonguk Yoo, "Any multi-index
   sequence has an interpolating measure", arXiv:2012.07258, https://arxiv.org/abs/2012.07258.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_07258.Consistency
public import Papers.arxiv_2012_07258.FullMoments

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

/-!
# Rank-One Perturbations, Main Finite-Sequence Theorems, and Full-Moment Bridge

Formalizes Section 3 (main results on truncated finite moment sequences) of Hayoung Choi and
Seonguk Yoo, *Any multi-index sequence has an interpolating measure* (`arXiv:2012.07258`),
together with the bridge connecting `FullMoments` to `IsFullInterpolatingMeasure`.

## Main declarations

- `Papers.«arxiv-2012.07258».rank_add_eq_iff_disjoint_ranges`:
  Horn–Johnson rank-additivity criterion over an arbitrary field:
  $\mathrm{rank}(A + B) = \mathrm{rank}\, A + \mathrm{rank}\, B$ iff the column and
  row ranges of $A$ and $B$ intersect trivially.
- `Papers.«arxiv-2012.07258».rank_add_eq_one_add_rank_iff`,
  `Papers.«arxiv-2012.07258».rank_add_eq_one_add_rank_iff_of_isSymm`:
  Hermitian and symmetric rank-one rank-increase criteria.
- `Papers.«arxiv-2012.07258».mem_momentVariety_iff_mem_range_of_isSymm`,
  `Papers.«arxiv-2012.07258».mem_momentVariety_iff_mem_range`:
  variety-range equivalence $\mathbf{w} \in \mathcal{V}_{M_d(n)} \iff \mathbf{v}(\mathbf{w}) \in
  \mathrm{range}\, M_d(n)$.
- `Papers.«arxiv-2012.07258».exists_perturbation_isUnit_of_isSymm`,
  `Papers.«arxiv-2012.07258».exists_interpolating_even_perturbation`,
  `Papers.«arxiv-2012.07258».exists_interpolating_even`,
  `Papers.«arxiv-2012.07258».exists_interpolating_even_atomic`,
  `Papers.«arxiv-2012.07258».exists_interpolating_even_jordan`:
  existence of signed interpolating measures for every even-degree truncated multisequence
  $\beta^{(2n)}$.
- `Papers.«arxiv-2012.07258».extendToEvenSeq`,
  `Papers.«arxiv-2012.07258».exists_interpolating_finite`,
  `Papers.«arxiv-2012.07258».exists_interpolating_finite_atomic`,
  `Papers.«arxiv-2012.07258».exists_interpolating_finite_jordan`,
  `Papers.«arxiv-2012.07258».exists_interpolating_finite_via_dirac_zero`,
  `Papers.«arxiv-2012.07258».exists_interpolating_finset`:
  existence of signed interpolating measures for arbitrary finite truncated sequences (even or odd
  degree, with zero or nonzero zeroth moment) and arbitrary finite multi-index sets.
- `Papers.«arxiv-2012.07258».exists_isFullInterpolatingMeasure`,
  `Papers.«arxiv-2012.07258».exists_isFullInterpolatingMeasure_jordan`,
  `Papers.«arxiv-2012.07258».bivariate_isFullInterpolatingMeasure`:
  full multi-index and bivariate interpolating measure theorems expressed via
  `IsFullInterpolatingMeasure`, proved unconditionally under standard Lean axioms.

## Source correspondence

Corresponds to `main.tex` (Section 3, lines 442–513, and Section 3
full-moment theorems):
- `\label{r-HJ1}`: `rank_add_eq_iff_disjoint_ranges`.
- `\label{r-ran}`: `rank_add_eq_one_add_rank_iff`, `rank_add_eq_one_add_rank_iff_of_isSymm`.
- `\label{r-rann}`: `mem_momentVariety_iff_mem_range_of_isSymm`, `mem_momentVariety_iff_mem_range`.
- `\label{r-main0}`: `exists_interpolating_even_perturbation`, `exists_interpolating_even`,
  `exists_interpolating_even_atomic`, `exists_interpolating_even_jordan`.
- `\label{r-main1}`: `extendToEvenSeq`, `exists_interpolating_finite`,
  `exists_interpolating_finite_atomic`, `exists_interpolating_finite_jordan`,
  `exists_interpolating_finite_via_dirac_zero`, `exists_interpolating_finset`.
- Full-moment bridge: `exists_isFullInterpolatingMeasure`,
  `exists_isFullInterpolatingMeasure_jordan`, `bivariate_isFullInterpolatingMeasure`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2012_07258

/-! ### Rank additivity and rank-one updates -/

section RankAdditivity

private lemma map_dotProductEquiv_range_transpose {K m n : Type*} [Field K]
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n K) :
    Submodule.map (dotProductEquiv K n).toLinearMap (LinearMap.range Aᵀ.mulVecLin) =
      (LinearMap.ker A.mulVecLin).dualAnnihilator := by
  classical
  have hcomp :
      (dotProductEquiv K n).toLinearMap.comp Aᵀ.mulVecLin =
        A.mulVecLin.dualMap.comp (dotProductEquiv K m).toLinearMap := by
    refine LinearMap.ext fun y ↦ LinearMap.ext fun x ↦ ?_
    change dotProduct (Aᵀ.mulVec y) x = dotProduct y (A.mulVec x)
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  rw [← LinearMap.range_comp, hcomp, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    LinearMap.range_dualMap_eq_dualAnnihilator_ker]

private lemma mem_range_transpose_mulVecLin_iff_dotProduct {K m n : Type*} [Field K]
    [Fintype m] [Fintype n] (A : Matrix m n K) (v : n → K) :
    v ∈ LinearMap.range Aᵀ.mulVecLin ↔
      ∀ x ∈ LinearMap.ker A.mulVecLin, dotProduct v x = 0 := by
  classical
  have heqv : v ∈ LinearMap.range Aᵀ.mulVecLin ↔
      dotProductEquiv K n v ∈
        Submodule.map (dotProductEquiv K n).toLinearMap (LinearMap.range Aᵀ.mulVecLin) := by
    constructor
    · intro hv
      exact Submodule.mem_map_of_mem hv
    · intro hv
      obtain ⟨w, hw, hweq⟩ := Submodule.mem_map.mp hv
      exact (dotProductEquiv K n).injective hweq ▸ hw
  rw [heqv, map_dotProductEquiv_range_transpose A, Submodule.mem_dualAnnihilator]
  exact ⟨fun h x hx ↦ h x hx, fun h x hx ↦ h x hx⟩

private lemma range_transpose_inf_eq_bot_iff_ker_sup_eq_top {K m n : Type*} [Field K]
    [Fintype m] [Fintype n] (A B : Matrix m n K) :
    LinearMap.range Aᵀ.mulVecLin ⊓ LinearMap.range Bᵀ.mulVecLin = ⊥ ↔
      LinearMap.ker A.mulVecLin ⊔ LinearMap.ker B.mulVecLin = ⊤ := by
  classical
  let e : (n → K) ≃ₗ[K] Module.Dual K (n → K) := dotProductEquiv K n
  have hmap :
      Submodule.map e.toLinearMap
          (LinearMap.range Aᵀ.mulVecLin ⊓ LinearMap.range Bᵀ.mulVecLin) =
        (LinearMap.ker A.mulVecLin ⊔ LinearMap.ker B.mulVecLin).dualAnnihilator := by
    rw [Submodule.map_inf _ e.injective, map_dotProductEquiv_range_transpose A,
      map_dotProductEquiv_range_transpose B, Submodule.dualAnnihilator_sup_eq]
  constructor
  · intro hbot
    have hann : (LinearMap.ker A.mulVecLin ⊔ LinearMap.ker B.mulVecLin).dualAnnihilator =
        (⊤ : Submodule K (n → K)).dualAnnihilator := by
      rw [← hmap, hbot, Submodule.map_bot, Submodule.dualAnnihilator_top]
    exact Subspace.dualAnnihilator_inj.mp hann
  · intro htop
    have hmap_bot :
        Submodule.map e.toLinearMap
            (LinearMap.range Aᵀ.mulVecLin ⊓ LinearMap.range Bᵀ.mulVecLin) = ⊥ := by
      rw [hmap, htop, Submodule.dualAnnihilator_top]
    rw [Submodule.eq_bot_iff] at hmap_bot ⊢
    intro v hv
    have hv0 : e v = 0 := hmap_bot (e v) (Submodule.mem_map_of_mem hv)
    exact e.injective (hv0.trans (map_zero e).symm)

private lemma range_inf_eq_bot_of_rank_add_eq {K p q : Type*} [Field K]
    [Fintype q] (X Y : Matrix p q K) (hXY : (X + Y).rank = X.rank + Y.rank) :
    LinearMap.range X.mulVecLin ⊓ LinearMap.range Y.mulVecLin = ⊥ := by
  have hle : LinearMap.range (X + Y).mulVecLin ≤
      LinearMap.range X.mulVecLin ⊔ LinearMap.range Y.mulVecLin := by
    rw [Matrix.mulVecLin_add]
    exact LinearMap.range_add_le X.mulVecLin Y.mulVecLin
  have hfin_le : (X + Y).rank ≤
      Module.finrank K ↥(LinearMap.range X.mulVecLin ⊔ LinearMap.range Y.mulVecLin) :=
    Submodule.finrank_mono hle
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range X.mulVecLin) (LinearMap.range Y.mulVecLin)
  have hX : Module.finrank K ↥(LinearMap.range X.mulVecLin) = X.rank := rfl
  have hY : Module.finrank K ↥(LinearMap.range Y.mulVecLin) = Y.rank := rfl
  have hinf0 : Module.finrank K
      ↥(LinearMap.range X.mulVecLin ⊓ LinearMap.range Y.mulVecLin) = 0 := by
    rw [hX, hY] at hsup
    omega
  exact Submodule.finrank_eq_zero.mp hinf0

/-- **Horn–Johnson Rank-Additivity Criterion**: for matrices `A B : Matrix m n K` over a field `K`,
`(A + B).rank = A.rank + B.rank` if and only if both `range A.mulVecLin ⊓ range B.mulVecLin = ⊥`
and `range Aᵀ.mulVecLin ⊓ range Bᵀ.mulVecLin = ⊥`. -/
theorem rank_add_eq_iff_disjoint_ranges {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    (A B : Matrix m n K) :
    (A + B).rank = A.rank + B.rank ↔
      LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin = ⊥ ∧
        LinearMap.range Aᵀ.mulVecLin ⊓ LinearMap.range Bᵀ.mulVecLin = ⊥ := by
  constructor
  · intro hrank
    refine ⟨range_inf_eq_bot_of_rank_add_eq A B hrank,
      range_inf_eq_bot_of_rank_add_eq Aᵀ Bᵀ ?_⟩
    rw [← Matrix.transpose_add, Matrix.rank_transpose, Matrix.rank_transpose,
      Matrix.rank_transpose, hrank]
  · rintro ⟨hR, hRT⟩
    have hker : LinearMap.ker A.mulVecLin ⊔ LinearMap.ker B.mulVecLin = ⊤ :=
      (range_transpose_inf_eq_bot_iff_ker_sup_eq_top A B).mp hRT
    have hrange_eq : LinearMap.range (A + B).mulVecLin =
        LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
      refine le_antisymm ?_ (sup_le ?_ ?_)
      · rw [Matrix.mulVecLin_add]
        exact LinearMap.range_add_le A.mulVecLin B.mulVecLin
      · rintro _ ⟨x, rfl⟩
        have hx : x ∈ LinearMap.ker A.mulVecLin ⊔ LinearMap.ker B.mulVecLin := by
          rw [hker]
          exact Submodule.mem_top
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
        refine ⟨b, ?_⟩
        rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.add_mulVec]
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at ha hb
        have hAb : A.mulVec b = A.mulVec x := by
          have hxsub : x = a + b := hab.symm
          rw [hxsub, Matrix.mulVec_add, ha, zero_add]
        rw [hAb, hb, add_zero]
      · rintro _ ⟨x, rfl⟩
        have hx : x ∈ LinearMap.ker A.mulVecLin ⊔ LinearMap.ker B.mulVecLin := by
          rw [hker]
          exact Submodule.mem_top
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
        refine ⟨a, ?_⟩
        rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.add_mulVec]
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at ha hb
        have hBa : B.mulVec a = B.mulVec x := by
          have hxsub : x = a + b := hab.symm
          rw [hxsub, Matrix.mulVec_add, hb, add_zero]
        rw [ha, hBa, zero_add]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
    rw [← hrange_eq, hR, finrank_bot, add_zero] at hsup
    exact hsup

private lemma range_transpose_inf_eq_bot_iff_of_isHermitian {K ι : Type*} [Field K] [StarRing K]
    [Fintype ι] {A B : Matrix ι ι K} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    LinearMap.range Aᵀ.mulVecLin ⊓ LinearMap.range Bᵀ.mulVecLin = ⊥ ↔
      LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin = ⊥ := by
  have hAt : Aᵀ = A.map (starRingEnd K) := by
    have hconj : Aᴴ = A := hA.eq
    ext i j
    have hij := congrFun (congrFun hconj j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply, starRingEnd_apply] using hij.symm
  have hBt : Bᵀ = B.map (starRingEnd K) := by
    have hconj : Bᴴ = B := hB.eq
    ext i j
    have hij := congrFun (congrFun hconj j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply, starRingEnd_apply] using hij.symm
  have hconj_vec : ∀ (M : Matrix ι ι K) (x : ι → K) (i : ι),
      starRingEnd K (((M.map (starRingEnd K)).mulVec x) i) =
        (M.mulVec (fun j ↦ starRingEnd K (x j))) i := fun M x i ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
      starRingEnd_apply, star_star]
  have hconj_back : ∀ (M : Matrix ι ι K) (x : ι → K) (i : ι),
      starRingEnd K ((M.mulVec x) i) =
        ((M.map (starRingEnd K)).mulVec (fun j ↦ starRingEnd K (x j))) i := fun M x i ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
  constructor
  · intro hT
    rw [Submodule.eq_bot_iff] at hT ⊢
    intro w hw
    rw [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_range] at hw
    rcases hw with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    let w' : ι → K := fun i ↦ starRingEnd K (w i)
    have hw'_A : w' ∈ LinearMap.range Aᵀ.mulVecLin := by
      refine ⟨fun j ↦ starRingEnd K (x j), ?_⟩
      ext i
      rw [Matrix.mulVecLin_apply, hAt, ← hconj_back A x i]
      simp only [Matrix.mulVecLin_apply] at hx
      rw [hx]
    have hw'_B : w' ∈ LinearMap.range Bᵀ.mulVecLin := by
      refine ⟨fun j ↦ starRingEnd K (y j), ?_⟩
      ext i
      rw [Matrix.mulVecLin_apply, hBt, ← hconj_back B y i]
      simp only [Matrix.mulVecLin_apply] at hy
      rw [hy]
    have hw'0 : w' = 0 := hT w' ⟨hw'_A, hw'_B⟩
    ext i
    have hi := congrFun hw'0 i
    simpa [w'] using congrArg (starRingEnd K) hi
  · intro hR
    rw [Submodule.eq_bot_iff] at hR ⊢
    intro v hv
    rw [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_range] at hv
    rcases hv with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    let v' : ι → K := fun i ↦ starRingEnd K (v i)
    have hv'_A : v' ∈ LinearMap.range A.mulVecLin := by
      refine ⟨fun j ↦ starRingEnd K (x j), ?_⟩
      ext i
      rw [Matrix.mulVecLin_apply, ← hconj_vec A x i]
      simp only [Matrix.mulVecLin_apply] at hx
      rw [← hAt, hx]
    have hv'_B : v' ∈ LinearMap.range B.mulVecLin := by
      refine ⟨fun j ↦ starRingEnd K (y j), ?_⟩
      ext i
      rw [Matrix.mulVecLin_apply, ← hconj_vec B y i]
      simp only [Matrix.mulVecLin_apply] at hy
      rw [← hBt, hy]
    have hv'0 : v' = 0 := hR v' ⟨hv'_A, hv'_B⟩
    ext i
    have hi := congrFun hv'0 i
    simpa [v'] using congrArg (starRingEnd K) hi

/-- **Hermitian Rank-One Additivity Lemma**: if `A` and `B` are Hermitian matrices of the same size
over a star-field `K` and `B.rank = 1`, then `(A + B).rank = 1 + A.rank` if and only if
`LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin = ⊥`. -/
theorem rank_add_eq_one_add_rank_iff {K ι : Type*} [Field K] [StarRing K] [Fintype ι]
    {A B : Matrix ι ι K} (hA : A.IsHermitian) (hB : B.IsHermitian) (hBrank : B.rank = 1) :
    (A + B).rank = 1 + A.rank ↔
      LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin = ⊥ := by
  rw [add_comm 1 A.rank, ← hBrank, rank_add_eq_iff_disjoint_ranges,
    range_transpose_inf_eq_bot_iff_of_isHermitian hA hB, and_self]

/-- **Symmetric Rank-One Additivity Lemma**: if `A` and `B` are symmetric matrices of the same size
over a field `K` and `B.rank = 1`, then `(A + B).rank = 1 + A.rank` if and only if
`LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin = ⊥`. -/
theorem rank_add_eq_one_add_rank_iff_of_isSymm {K ι : Type*} [Field K] [Fintype ι]
    {A B : Matrix ι ι K} (hA : A.IsSymm) (hB : B.IsSymm) (hBrank : B.rank = 1) :
    (A + B).rank = 1 + A.rank ↔
      LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin = ⊥ := by
  rw [add_comm 1 A.rank, ← hBrank, rank_add_eq_iff_disjoint_ranges, hA.eq, hB.eq, and_self]

end RankAdditivity

/-! ### Variety–range equivalence and rank-one perturbations -/

section VarietyRangeAndPerturbation

/-- For a symmetric matrix `M` over a field `K`, a vector `y` lies in `LinearMap.range M.mulVecLin`
if and only if `y` is dot-orthogonal to `LinearMap.ker M.mulVecLin`. -/
theorem mem_range_mulVecLin_iff_dotProduct_ker {K ι : Type*} [Field K] [Fintype ι]
    {M : Matrix ι ι K} (hM : M.IsSymm) (y : ι → K) :
    y ∈ LinearMap.range M.mulVecLin ↔ ∀ v ∈ LinearMap.ker M.mulVecLin, dotProduct v y = 0 := by
  have h1 := mem_range_transpose_mulVecLin_iff_dotProduct M y
  rw [hM.eq] at h1
  rw [h1]
  refine forall₂_congr fun v _ ↦ ?_
  rw [dotProduct_comm]

/-- For any real symmetric matrix `M` indexed by `TruncatedIndex d n`, `w ∈ momentVariety M` if
and only if `pointVec n w ∈ LinearMap.range M.mulVecLin`. -/
theorem mem_momentVariety_iff_mem_range_of_isSymm {d n : ℕ}
    {M : Matrix (TruncatedIndex d n) (TruncatedIndex d n) ℝ} (hM : M.IsSymm) (w : Fin d → ℝ) :
    w ∈ momentVariety M ↔ pointVec n w ∈ LinearMap.range M.mulVecLin := by
  rw [mem_momentVariety_iff_dotProduct_pointVec, mem_range_mulVecLin_iff_dotProduct_ker hM]

/-- Hermitian-hypothesis form of `mem_momentVariety_iff_mem_range_of_isSymm`. -/
theorem mem_momentVariety_iff_mem_range_of_isHermitian {d n : ℕ}
    {M : Matrix (TruncatedIndex d n) (TruncatedIndex d n) ℝ} (hM : M.IsHermitian)
    (w : Fin d → ℝ) :
    w ∈ momentVariety M ↔ pointVec n w ∈ LinearMap.range M.mulVecLin :=
  mem_momentVariety_iff_mem_range_of_isSymm (Matrix.isHermitian_iff_isSymm.mp hM) w

/-- **Variety–Range Equivalence**: for any truncated sequence `β : TruncatedSeq d (2 * n)` and
point `w : Fin d → ℝ`, `w ∈ seqVariety β` if and only if
`pointVec n w ∈ LinearMap.range (momentMatrix β).mulVecLin`. -/
theorem mem_momentVariety_iff_mem_range {d n : ℕ} (β : TruncatedSeq d (2 * n))
    (w : Fin d → ℝ) :
    w ∈ seqVariety β ↔ pointVec n w ∈ LinearMap.range (momentMatrix β).mulVecLin :=
  mem_momentVariety_iff_mem_range_of_isSymm (momentMatrix_isSymm β) w

/-- `momentVariety M = Set.univ` if and only if `LinearMap.ker M.mulVecLin = ⊥`. -/
theorem momentVariety_eq_univ_iff_ker_eq_bot {d n : ℕ}
    (M : Matrix (TruncatedIndex d n) (TruncatedIndex d n) ℝ) :
    momentVariety M = Set.univ ↔ LinearMap.ker M.mulVecLin = ⊥ := by
  refine ⟨fun huniv ↦ ?_, momentVariety_eq_univ_of_ker_eq_bot⟩
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hvanish : ∀ w : Fin d → ℝ, MvPolynomial.eval w (vecToPoly v) = 0 := fun w ↦ by
    have hw : w ∈ momentVariety M := by
      rw [huniv]
      exact Set.mem_univ w
    exact (mem_momentVariety_iff_ker.mp hw) v hv
  have hp0 : vecToPoly v = 0 := MvPolynomial.funext fun w ↦ by
    simpa only [map_zero] using hvanish w
  have hv0 : polyToVec n (vecToPoly v) = polyToVec n (0 : MvPolynomial (Fin d) ℝ) :=
    congrArg (polyToVec n) hp0
  rwa [polyToVec_vecToPoly, polyToVec_zero] at hv0

/-- `momentVariety M = Set.univ` if and only if `M` is invertible (`IsUnit M`). -/
theorem momentVariety_eq_univ_iff_isUnit {d n : ℕ}
    (M : Matrix (TruncatedIndex d n) (TruncatedIndex d n) ℝ) :
    momentVariety M = Set.univ ↔ IsUnit M := by
  classical
  rw [momentVariety_eq_univ_iff_ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
  have hker_inj : (∀ v : TruncatedIndex d n → ℝ, M *ᵥ v = 0 → v = 0) ↔
      Function.Injective M.mulVec := by
    constructor
    · intro h v w hvw
      have hsub : M *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
      exact sub_eq_zero.mp (h (v - w) hsub)
    · intro hinj v hv
      exact hinj (hv.trans (Matrix.mulVec_zero M).symm)
  exact hker_inj.trans Matrix.mulVec_injective_iff_isUnit

/-- `seqVariety β = Set.univ` if and only if `IsUnit (momentMatrix β)`. -/
theorem seqVariety_eq_univ_iff_isUnit {d n : ℕ} (β : TruncatedSeq d (2 * n)) :
    seqVariety β = Set.univ ↔ IsUnit (momentMatrix β) :=
  momentVariety_eq_univ_iff_isUnit (momentMatrix β)

/-- Every non-invertible matrix `M` admits a point `w ∉ momentVariety M`. -/
theorem exists_not_mem_momentVariety_of_not_isUnit {d n : ℕ}
    {M : Matrix (TruncatedIndex d n) (TruncatedIndex d n) ℝ} (hM : ¬ IsUnit M) :
    ∃ w : Fin d → ℝ, w ∉ momentVariety M := by
  have hne : momentVariety M ≠ Set.univ := (momentVariety_eq_univ_iff_isUnit M).not.mpr hM
  by_contra hall
  push Not at hall
  exact hne (Set.eq_univ_iff_forall.mpr hall)

private lemma vecMulVec_mulVec_eq_dotProduct_smul {ι : Type*} [Fintype ι] (v u : ι → ℝ) :
    (Matrix.vecMulVec v v).mulVec u = (dotProduct v u) • v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- When `M` is symmetric and `w ∉ momentVariety M`, the ranges of `M` and `pointEvalMatrixMat n w`
intersect trivially. -/
theorem range_inf_pointEvalMatrixMat_eq_bot_of_not_mem {d n : ℕ}
    {M : Matrix (TruncatedIndex d n) (TruncatedIndex d n) ℝ} (hM : M.IsSymm)
    {w : Fin d → ℝ} (hw : w ∉ momentVariety M) :
    LinearMap.range M.mulVecLin ⊓ LinearMap.range (pointEvalMatrixMat n w).mulVecLin = ⊥ := by
  have hw_not_mem : pointVec n w ∉ LinearMap.range M.mulVecLin :=
    (mem_momentVariety_iff_mem_range_of_isSymm hM w).not.mp hw
  rw [Submodule.eq_bot_iff]
  rintro y ⟨hyM, hyP⟩
  obtain ⟨u, rfl⟩ := hyP
  rw [Matrix.mulVecLin_apply, pointEvalMatrixMat_eq_vecMulVec,
    vecMulVec_mulVec_eq_dotProduct_smul] at hyM ⊢
  by_cases hc : dotProduct (pointVec n w) u = 0
  · rw [hc, zero_smul]
  · exfalso
    apply hw_not_mem
    have hsm := (LinearMap.range M.mulVecLin).smul_mem (dotProduct (pointVec n w) u)⁻¹ hyM
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hsm

/-- Adding `pointEvalMatrixMat n w` for `w ∉ momentVariety M` increases the rank of a real
symmetric matrix `M` by `1`. -/
theorem rank_add_pointEvalMatrixMat_eq {d n : ℕ}
    {M : Matrix (TruncatedIndex d n) (TruncatedIndex d n) ℝ} (hM : M.IsSymm)
    {w : Fin d → ℝ} (hw : w ∉ momentVariety M) :
    (M + pointEvalMatrixMat n w).rank = 1 + M.rank :=
  (rank_add_eq_one_add_rank_iff_of_isSymm hM (pointEvalMatrixMat_isSymm n w)
    (rank_pointEvalMatrixMat n w)).mpr (range_inf_pointEvalMatrixMat_eq_bot_of_not_mem hM hw)

private lemma exists_perturbation_isUnit_of_sub_rank_eq (d n : ℕ) :
    ∀ k : ℕ, ∀ M : Matrix (TruncatedIndex d n) (TruncatedIndex d n) ℝ,
      M.IsSymm → Fintype.card (TruncatedIndex d n) - M.rank = k →
      ∃ w : Fin k → Fin d → ℝ, IsUnit (M + ∑ r : Fin k, pointEvalMatrixMat n (w r))
  | 0, M, hM, hk => by
    classical
    refine ⟨Fin.elim0, ?_⟩
    have hcard_le : Fintype.card (TruncatedIndex d n) ≤ M.rank := Nat.sub_eq_zero_iff_le.mp hk
    have hrank_eq : M.rank = Fintype.card (TruncatedIndex d n) :=
      le_antisymm M.rank_le_card_width hcard_le
    rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero, ← Matrix.mulVec_injective_iff_isUnit]
    exact (Matrix.rank_eq_card_iff_mulVec_injective M).mp hrank_eq
  | k + 1, M, hM, hk => by
    have hrank_lt : M.rank < Fintype.card (TruncatedIndex d n) := by omega
    have hnotUnit : ¬ IsUnit M := by
      classical
      intro hunit
      rw [Matrix.rank_of_isUnit M hunit] at hrank_lt
      exact lt_irrefl _ hrank_lt
    obtain ⟨w₀, hw₀⟩ := exists_not_mem_momentVariety_of_not_isUnit hnotUnit
    let M' : Matrix (TruncatedIndex d n) (TruncatedIndex d n) ℝ := M + pointEvalMatrixMat n w₀
    have hM' : M'.IsSymm := hM.add (pointEvalMatrixMat_isSymm n w₀)
    have hrank' : M'.rank = 1 + M.rank := rank_add_pointEvalMatrixMat_eq hM hw₀
    have hsub' : Fintype.card (TruncatedIndex d n) - M'.rank = k := by omega
    obtain ⟨w', hw'⟩ := exists_perturbation_isUnit_of_sub_rank_eq d n k M' hM' hsub'
    refine ⟨Fin.cons w₀ w', ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rwa [← add_assoc]

/-- **Invertible Rank-One Completion**: any real symmetric matrix `M` of truncated moment-matrix
dimensions becomes invertible after adding `ℓ = Fintype.card (TruncatedIndex d n) - M.rank`
rank-one point-evaluation matrices `pointEvalMatrixMat n (w r)`. -/
theorem exists_perturbation_isUnit_of_isSymm {d n : ℕ}
    {M : Matrix (TruncatedIndex d n) (TruncatedIndex d n) ℝ} (hM : M.IsSymm) :
    ∃ w : Fin (Fintype.card (TruncatedIndex d n) - M.rank) → Fin d → ℝ,
      IsUnit (M + ∑ r : Fin (Fintype.card (TruncatedIndex d n) - M.rank),
        pointEvalMatrixMat n (w r)) :=
  exists_perturbation_isUnit_of_sub_rank_eq d n
    (Fintype.card (TruncatedIndex d n) - M.rank) M hM rfl

end VarietyRangeAndPerturbation

/-! ### Main truncated moment theorems (`\label{r-main0}` and `\label{r-main1}`) -/

section EvenAndFiniteTruncatedTheorems

/-- **Perturbation Proof Witness for Even-Degree Sequences**: any `β : TruncatedSeq d (2 * n)` can
be augmented by `ℓ = Fintype.card (TruncatedIndex d n) - (momentMatrix β).rank` unit Dirac masses
at points `w : Fin ℓ → Fin d → ℝ` to yield an invertible moment matrix, a finitely atomic
interpolating measure `signedAtomicMeasure α u` for the augmented sequence, and the interpolating
measure `signedAtomicMeasure α u - signedAtomicMeasure (fun _ ↦ 1) w` for `β`. -/
theorem exists_interpolating_even_perturbation (d n : ℕ) (β : TruncatedSeq d (2 * n)) :
    ∃ (ℓ : ℕ) (w : Fin ℓ → Fin d → ℝ) (m : ℕ) (α : Fin m → ℝ) (u : Fin m → Fin d → ℝ),
      ℓ = Fintype.card (TruncatedIndex d n) - (momentMatrix β).rank ∧
      IsUnit (momentMatrix β + ∑ r : Fin ℓ, pointEvalMatrixMat n (w r)) ∧
      IsInterpolatingMeasure (β + fun i ↦ ∑ r : Fin ℓ, monomialEval d (w r) i.1)
        (signedAtomicMeasure α u) ∧
      IsInterpolatingMeasure β
        (signedAtomicMeasure α u - signedAtomicMeasure (fun _ : Fin ℓ ↦ (1 : ℝ)) w) := by
  let ℓ := Fintype.card (TruncatedIndex d n) - (momentMatrix β).rank
  obtain ⟨w, hw⟩ := exists_perturbation_isUnit_of_isSymm (momentMatrix_isSymm β)
  let δseq : TruncatedSeq d (2 * n) := fun i ↦ ∑ r : Fin ℓ, monomialEval d (w r) i.1
  let β_tilde : TruncatedSeq d (2 * n) := β + δseq
  have hmat_tilde :
      momentMatrix β_tilde = momentMatrix β + ∑ r : Fin ℓ, pointEvalMatrixMat n (w r) := by
    rw [momentMatrix_add]
    congr 1
    simpa [δseq] using momentMatrix_signedAtomicMeasure (d := d) (n := n)
      (fun _ : Fin ℓ ↦ (1 : ℝ)) w
  have hunit_tilde : IsUnit (momentMatrix β_tilde) := hmat_tilde ▸ hw
  obtain ⟨m, α, u, hμ_tilde⟩ := exists_atomic_interpolating_of_isUnit_momentMatrix hunit_tilde
  have hμ_δ : IsInterpolatingMeasure δseq (signedAtomicMeasure (fun _ : Fin ℓ ↦ (1 : ℝ)) w) :=
    isInterpolatingMeasure_signedAtomicMeasure_iff_eval.mpr fun i ↦ by simp [δseq]
  have hμ_sub : IsInterpolatingMeasure (β_tilde - δseq)
      (signedAtomicMeasure α u - signedAtomicMeasure (fun _ : Fin ℓ ↦ (1 : ℝ)) w) :=
    hμ_tilde.sub hμ_δ
  have hseq_sub : β_tilde - δseq = β := add_sub_cancel_right β δseq
  rw [hseq_sub] at hμ_sub
  exact ⟨ℓ, w, m, α, u, rfl, hw, hμ_tilde, hμ_sub⟩

/-- **Main Theorem (Even-Degree Truncated Sequences)**: every truncated moment sequence
`β : TruncatedSeq d (2 * n)` of degree `2 * n` admits a finitely atomic signed interpolating
measure with at most `Nat.choose (2 * n + d) d` distinct atoms and nonzero weights. -/
theorem exists_interpolating_even_atomic (d n : ℕ) (β : TruncatedSeq d (2 * n)) :
    ∃ (ℓ : ℕ) (α : Fin ℓ → ℝ) (w : Fin ℓ → Fin d → ℝ),
      ℓ ≤ Nat.choose (2 * n + d) d ∧ Function.Injective w ∧
        (∀ k, α k ≠ 0) ∧ IsInterpolatingMeasure β (signedAtomicMeasure α w) := by
  obtain ⟨k, w₀, m, α₀, u₀, -, -, -, hμ_β⟩ :=
    exists_interpolating_even_perturbation d n β
  let μ_combined : SignedMeasure (Fin d → ℝ) :=
    signedAtomicMeasure (Fin.addCases α₀ (fun _ : Fin k ↦ (-1 : ℝ))) (Fin.addCases u₀ w₀)
  have hμ_eq : μ_combined =
      signedAtomicMeasure α₀ u₀ - signedAtomicMeasure (fun _ : Fin k ↦ (1 : ℝ)) w₀ := by
    dsimp only [μ_combined]
    rw [signedAtomicMeasure_addCases, sub_eq_add_neg,
      ← signedAtomicMeasure_neg (fun _ : Fin k ↦ (1 : ℝ)) w₀]
    rfl
  have hμ_comb : IsInterpolatingMeasure β μ_combined := hμ_eq ▸ hμ_β
  obtain ⟨ℓ, α, w, hle, hinj, hne, -, hμ_red⟩ :=
    exists_signedAtomicMeasure_card_le_choose_of_isInterpolating hμ_comb
  exact ⟨ℓ, α, w, hle, hinj, hne, hμ_red⟩

/-- **Main Theorem (Even-Degree Truncated Sequences)**: every truncated moment sequence
`β : TruncatedSeq d (2 * n)` of degree `2 * n` has an interpolating signed Borel measure
`μ : SignedMeasure (Fin d → ℝ)`. (This holds for all `d : ℕ`, in particular `0 < d`.) -/
theorem exists_interpolating_even (d n : ℕ) (β : TruncatedSeq d (2 * n)) :
    ∃ μ : SignedMeasure (Fin d → ℝ), IsInterpolatingMeasure β μ := by
  obtain ⟨ℓ, α, w, -, -, -, hμ⟩ := exists_interpolating_even_atomic d n β
  exact ⟨signedAtomicMeasure α w, hμ⟩

private lemma isInterpolatingMeasure_jordan_diff {d m : ℕ} {β : TruncatedSeq d m}
    {μPlus μMinus : Measure (Fin d → ℝ)} [IsFiniteMeasure μPlus] [IsFiniteMeasure μMinus]
    (hint : ∀ i : TruncatedIndex d m,
      Integrable (fun x ↦ monomialEval d x i.1) μPlus ∧
      Integrable (fun x ↦ monomialEval d x i.1) μMinus)
    (heq : ∀ i : TruncatedIndex d m,
      (∫ x, monomialEval d x i.1 ∂μPlus) - (∫ x, monomialEval d x i.1 ∂μMinus) = β i) :
    IsInterpolatingMeasure β (μPlus.toSignedMeasure - μMinus.toSignedMeasure) := by
  have hp : IsInterpolatingMeasure (fun i : TruncatedIndex d m ↦
      ∫ x, monomialEval d x i.1 ∂μPlus) μPlus.toSignedMeasure :=
    ⟨fun i ↦ by
      rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure]
      exact (hint i).1,
     fun _ ↦ VectorMeasure.integral_toSignedMeasure⟩
  have hm : IsInterpolatingMeasure (fun i : TruncatedIndex d m ↦
      ∫ x, monomialEval d x i.1 ∂μMinus) μMinus.toSignedMeasure :=
    ⟨fun i ↦ by
      rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure]
      exact (hint i).2,
     fun _ ↦ VectorMeasure.integral_toSignedMeasure⟩
  have hdiff : (fun i : TruncatedIndex d m ↦
      ∫ x, monomialEval d x i.1 ∂μPlus) -
      (fun i : TruncatedIndex d m ↦ ∫ x, monomialEval d x i.1 ∂μMinus) = β :=
    funext heq
  simpa only [hdiff] using hp.sub hm

private lemma isFullInterpolatingMeasure_jordan_diff {d : ℕ} {β : FullSeq d}
    {μPlus μMinus : Measure (Fin d → ℝ)} [IsFiniteMeasure μPlus] [IsFiniteMeasure μMinus]
    (hint : ∀ i : MultiIndex d,
      Integrable (fun x ↦ monomialEval d x i) μPlus ∧
      Integrable (fun x ↦ monomialEval d x i) μMinus)
    (heq : ∀ i : MultiIndex d,
      (∫ x, monomialEval d x i ∂μPlus) - (∫ x, monomialEval d x i ∂μMinus) = β i) :
    IsFullInterpolatingMeasure β (μPlus.toSignedMeasure - μMinus.toSignedMeasure) := by
  rw [isFullInterpolatingMeasure_iff_mul]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hp : μPlus.toSignedMeasure.Integrable (fun x ↦ monomialEval d x i) := by
      rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
      exact (hint i).1
    have hm : μMinus.toSignedMeasure.Integrable (fun x ↦ monomialEval d x i) := by
      rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
      exact (hint i).2
    rw [sub_eq_add_neg]
    exact hp.add_vectorMeasure hm.neg_vectorMeasure
  · rw [VectorMeasure.integral_mul_toSignedMeasure_sub (hint i).1 (hint i).2]
    exact heq i

/-- **Main Theorem (Even-Degree Jordan Decomposition Form)**: every truncated moment sequence
`β : TruncatedSeq d (2 * n)` admits finite positive Borel measures `μPlus` and `μMinus` realizing
`β` as `∫ x, x^i ∂μPlus - ∫ x, x^i ∂μMinus` (equivalently
`IsInterpolatingMeasure β (μPlus.toSignedMeasure - μMinus.toSignedMeasure)`). -/
theorem exists_interpolating_even_jordan (d n : ℕ) (β : TruncatedSeq d (2 * n)) :
    ∃ (μPlus μMinus : Measure (Fin d → ℝ)),
      IsFiniteMeasure μPlus ∧ IsFiniteMeasure μMinus ∧
      (∀ i : TruncatedIndex d (2 * n),
        Integrable (fun x ↦ monomialEval d x i.1) μPlus ∧
        Integrable (fun x ↦ monomialEval d x i.1) μMinus) ∧
      (∀ i : TruncatedIndex d (2 * n),
        (∫ x, monomialEval d x i.1 ∂μPlus) - (∫ x, monomialEval d x i.1 ∂μMinus) = β i) ∧
      ∀ [IsFiniteMeasure μPlus] [IsFiniteMeasure μMinus],
        IsInterpolatingMeasure β (μPlus.toSignedMeasure - μMinus.toSignedMeasure) := by
  obtain ⟨μ, hμ⟩ := exists_interpolating_even d n β
  let μPlus := μ.toJordanDecomposition.posPart
  let μMinus := μ.toJordanDecomposition.negPart
  have hjd := isInterpolatingMeasure_iff_jordan.mp hμ
  exact ⟨μPlus, μMinus, inferInstance, inferInstance, hjd.1, hjd.2,
    fun [IsFiniteMeasure μPlus] [IsFiniteMeasure μMinus] ↦
      isInterpolatingMeasure_jordan_diff hjd.1 hjd.2⟩

/-- Extends a finite truncated sequence `β : TruncatedSeq d m` of arbitrary degree `m` (even or
odd) to degree `2 * ((m + 1) / 2)` by padding higher-degree entries with `0`. -/
def extendToEvenSeq {d m : ℕ} (β : TruncatedSeq d m) : TruncatedSeq d (2 * ((m + 1) / 2)) :=
  fun i ↦ if h : i.1.degree ≤ m then β ⟨i.1, h⟩ else 0

/-- Definitional formula for `extendToEvenSeq`. -/
theorem extendToEvenSeq_def {d m : ℕ} (β : TruncatedSeq d m)
    (i : TruncatedIndex d (2 * ((m + 1) / 2))) :
    extendToEvenSeq β i = if h : i.1.degree ≤ m then β ⟨i.1, h⟩ else 0 := rfl

/-- Evaluation of `extendToEvenSeq β` on multi-indices of degree at most `m` recovers `β`. -/
@[simp, grind =]
theorem extendToEvenSeq_of_le {d m : ℕ} (β : TruncatedSeq d m) (i : TruncatedIndex d m) :
    extendToEvenSeq β ⟨i.1, le_trans i.2 (by omega)⟩ = β i := by
  simp [extendToEvenSeq_def, i.2]

/-- Any interpolating measure for `extendToEvenSeq β` interpolates `β`. -/
theorem isInterpolatingMeasure_of_extendToEvenSeq {d m : ℕ} {β : TruncatedSeq d m}
    {μ : SignedMeasure (Fin d → ℝ)} (h : IsInterpolatingMeasure (extendToEvenSeq β) μ) :
    IsInterpolatingMeasure β μ := by
  rw [isInterpolatingMeasure_iff] at h ⊢
  refine ⟨fun i ↦ h.1 ⟨i.1, le_trans i.2 (by omega)⟩, fun i ↦ ?_⟩
  have heq := h.2 ⟨i.1, le_trans i.2 (by omega)⟩
  simpa only [extendToEvenSeq_of_le] using heq

/-- **Main Theorem (Arbitrary Finite Sequences, Atomic Bound)**: every finite truncated moment
sequence `β : TruncatedSeq d m` (of even or odd degree, with zero or nonzero zeroth moment)
admits a finitely atomic signed interpolating measure with at most
`Nat.choose (2 * ((m + 1) / 2) + d) d` distinct atoms and nonzero weights. -/
theorem exists_interpolating_finite_atomic (d m : ℕ) (β : TruncatedSeq d m) :
    ∃ (ℓ : ℕ) (α : Fin ℓ → ℝ) (w : Fin ℓ → Fin d → ℝ),
      ℓ ≤ Nat.choose (2 * ((m + 1) / 2) + d) d ∧ Function.Injective w ∧
        (∀ k, α k ≠ 0) ∧ IsInterpolatingMeasure β (signedAtomicMeasure α w) := by
  obtain ⟨ℓ, α, w, hle, hinj, hne, hμ⟩ :=
    exists_interpolating_even_atomic d ((m + 1) / 2) (extendToEvenSeq β)
  exact ⟨ℓ, α, w, hle, hinj, hne, isInterpolatingMeasure_of_extendToEvenSeq hμ⟩

/-- **Main Theorem (Arbitrary Finite Sequences)**: every finite truncated moment sequence
`β : TruncatedSeq d m` (of even or odd degree, with zero or nonzero zeroth moment) has an
interpolating signed Borel measure `μ : SignedMeasure (Fin d → ℝ)`. -/
theorem exists_interpolating_finite (d m : ℕ) (β : TruncatedSeq d m) :
    ∃ μ : SignedMeasure (Fin d → ℝ), IsInterpolatingMeasure β μ := by
  obtain ⟨ℓ, α, w, -, -, -, hμ⟩ := exists_interpolating_finite_atomic d m β
  exact ⟨signedAtomicMeasure α w, hμ⟩

/-- **Main Theorem (Arbitrary Finite Sequences, Jordan Decomposition Form)**: every finite
truncated moment sequence `β : TruncatedSeq d m` admits finite positive Borel measures `μPlus` and
`μMinus` realizing `β` as `∫ x, x^i ∂μPlus - ∫ x, x^i ∂μMinus` (equivalently
`IsInterpolatingMeasure β (μPlus.toSignedMeasure - μMinus.toSignedMeasure)`). -/
theorem exists_interpolating_finite_jordan (d m : ℕ) (β : TruncatedSeq d m) :
    ∃ (μPlus μMinus : Measure (Fin d → ℝ)),
      IsFiniteMeasure μPlus ∧ IsFiniteMeasure μMinus ∧
      (∀ i : TruncatedIndex d m,
        Integrable (fun x ↦ monomialEval d x i.1) μPlus ∧
        Integrable (fun x ↦ monomialEval d x i.1) μMinus) ∧
      (∀ i : TruncatedIndex d m,
        (∫ x, monomialEval d x i.1 ∂μPlus) - (∫ x, monomialEval d x i.1 ∂μMinus) = β i) ∧
      ∀ [IsFiniteMeasure μPlus] [IsFiniteMeasure μMinus],
        IsInterpolatingMeasure β (μPlus.toSignedMeasure - μMinus.toSignedMeasure) := by
  obtain ⟨μ, hμ⟩ := exists_interpolating_finite d m β
  let μPlus := μ.toJordanDecomposition.posPart
  let μMinus := μ.toJordanDecomposition.negPart
  have hjd := isInterpolatingMeasure_iff_jordan.mp hμ
  exact ⟨μPlus, μMinus, inferInstance, inferInstance, hjd.1, hjd.2,
    fun [IsFiniteMeasure μPlus] [IsFiniteMeasure μMinus] ↦
      isInterpolatingMeasure_jordan_diff hjd.1 hjd.2⟩

/-- **Zero-Initial-Moment Reduction**: shifting a finite sequence `β : TruncatedSeq d m` with
`β_0 = 0` by adding `1` to its zeroth moment yields a sequence `β'` with `β'_0 ≠ 0`, and
subtracting `(Measure.dirac 0).toSignedMeasure` from any interpolating measure for `β'` recovers
an interpolating measure for `β`. -/
theorem exists_interpolating_finite_via_dirac_zero (d m : ℕ) (β : TruncatedSeq d m) :
    ∃ (β' : TruncatedSeq d m) (c : ℝ) (μ' : SignedMeasure (Fin d → ℝ)),
      β' ⟨0, Nat.zero_le _⟩ ≠ 0 ∧
      IsInterpolatingMeasure β' μ' ∧
      IsInterpolatingMeasure β (μ' - c • (Measure.dirac (0 : Fin d → ℝ)).toSignedMeasure) := by
  classical
  let c : ℝ := if β ⟨0, Nat.zero_le _⟩ = 0 then 1 else 0
  let δ0 : TruncatedSeq d m := fun i ↦ monomialEval d (0 : Fin d → ℝ) i.1
  let β' : TruncatedSeq d m := β + c • δ0
  have hβ'0 : β' ⟨0, Nat.zero_le _⟩ ≠ 0 := by
    simp only [β', δ0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, monomialEval_zero]
    dsimp [c]
    split_ifs with h0
    · simp [h0]
    · simpa using h0
  obtain ⟨μ', hμ'⟩ := exists_interpolating_finite d m β'
  have hdirac_one : IsInterpolatingMeasure δ0 (Measure.dirac (0 : Fin d → ℝ)).toSignedMeasure :=
    (isRepresentingMeasure_dirac (Set.mem_univ (0 : Fin d → ℝ))).to_isInterpolatingMeasure
  have hdirac_c :
      IsInterpolatingMeasure (c • δ0) (c • (Measure.dirac (0 : Fin d → ℝ)).toSignedMeasure) :=
    hdirac_one.smul c
  have hsub := hμ'.sub hdirac_c
  have hβ_eq : β' - c • δ0 = β := add_sub_cancel_right β (c • δ0)
  rw [hβ_eq] at hsub
  exact ⟨β', c, μ', hβ'0, hμ', hsub⟩

/-- **Arbitrary Finite Multi-Index Set Form**: every real sequence `β : s → ℝ` indexed by an
arbitrary finite subset `s : Finset (MultiIndex d)` admits a finitely atomic signed interpolating
measure matching `β` on `s`. -/
theorem exists_interpolating_finset (d : ℕ) (s : Finset (MultiIndex d)) (β : s → ℝ) :
    ∃ (ℓ : ℕ) (α : Fin ℓ → ℝ) (w : Fin ℓ → Fin d → ℝ),
      IsInterpolatingMeasure
        (fun i : TruncatedIndex d (s.sup Finsupp.degree) ↦
          if h : i.1 ∈ s then β ⟨i.1, h⟩ else 0)
        (signedAtomicMeasure α w) ∧
      ∀ i : s, ∫ᵛ x, monomialEval d x i.1 ∂<•signedAtomicMeasure α w = β i := by
  classical
  let m : ℕ := s.sup Finsupp.degree
  let βtrunc : TruncatedSeq d m := fun i ↦ if h : i.1 ∈ s then β ⟨i.1, h⟩ else 0
  obtain ⟨ℓ, α, w, -, -, -, hμ⟩ := exists_interpolating_finite_atomic d m βtrunc
  refine ⟨ℓ, α, w, hμ, fun i ↦ ?_⟩
  have hdeg : i.1.degree ≤ m := Finset.le_sup i.2
  have heq := (isInterpolatingMeasure_iff.mp hμ).2 ⟨i.1, hdeg⟩
  simpa [βtrunc, i.2] using heq

end EvenAndFiniteTruncatedTheorems

/-! ### Full multi-index and bivariate moment bridge -/

section FullMomentsBridge

/-- **Full Multi-Index Moment Theorem**: for every `d : ℕ` and every infinite multi-index sequence
`β : FullSeq d`, there exists a signed Borel measure `μ : SignedMeasure (Fin d → ℝ)` satisfying
`IsFullInterpolatingMeasure β μ`. -/
theorem exists_isFullInterpolatingMeasure (d : ℕ) (β : FullSeq d) :
    ∃ μ : SignedMeasure (Fin d → ℝ), IsFullInterpolatingMeasure β μ := by
  obtain ⟨μ, hμ_int, hμ_eq⟩ := exists_full_interpolating_measure d β
  refine ⟨μ, isFullInterpolatingMeasure_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · simpa only [monomialEval_apply] using hμ_int i
  · simpa only [monomialEval_apply] using hμ_eq i

/-- **Full Multi-Index Moment Theorem (Jordan Decomposition Form)**: for every `d : ℕ` and
`β : FullSeq d`, there exist finite positive Borel measures `μPlus` and `μMinus` on `Fin d → ℝ`
integrating every monomial `monomialEval d x i` and realizing `β` via
`∫ x, x^i ∂μPlus - ∫ x, x^i ∂μMinus = β i` (equivalently
`IsFullInterpolatingMeasure β (μPlus.toSignedMeasure - μMinus.toSignedMeasure)`). -/
theorem exists_isFullInterpolatingMeasure_jordan (d : ℕ) (β : FullSeq d) :
    ∃ (μPlus μMinus : Measure (Fin d → ℝ)),
      IsFiniteMeasure μPlus ∧ IsFiniteMeasure μMinus ∧
      (∀ i : MultiIndex d,
        Integrable (fun x ↦ monomialEval d x i) μPlus ∧
        Integrable (fun x ↦ monomialEval d x i) μMinus) ∧
      (∀ i : MultiIndex d,
        (∫ x, monomialEval d x i ∂μPlus) - (∫ x, monomialEval d x i ∂μMinus) = β i) ∧
      ∀ [IsFiniteMeasure μPlus] [IsFiniteMeasure μMinus],
        IsFullInterpolatingMeasure β (μPlus.toSignedMeasure - μMinus.toSignedMeasure) := by
  obtain ⟨μ, hμ⟩ := exists_isFullInterpolatingMeasure d β
  let μPlus := μ.toJordanDecomposition.posPart
  let μMinus := μ.toJordanDecomposition.negPart
  have hjd := isFullInterpolatingMeasure_iff_jordan.mp hμ
  exact ⟨μPlus, μMinus, inferInstance, inferInstance, hjd.1, hjd.2,
    fun [IsFiniteMeasure μPlus] [IsFiniteMeasure μMinus] ↦
      isFullInterpolatingMeasure_jordan_diff hjd.1 hjd.2⟩

/-- **Bivariate Full Moment Theorem (with `IsFullInterpolatingMeasure`)**: every bivariate real
sequence `β : ℕ → ℕ → ℝ` has a signed Borel interpolating measure `μ : SignedMeasure (Fin 2 → ℝ)`
satisfying `IsFullInterpolatingMeasure (fun i ↦ β (i 0) (i 1)) μ`. -/
theorem bivariate_isFullInterpolatingMeasure (β : ℕ → ℕ → ℝ) :
    ∃ μ : SignedMeasure (Fin 2 → ℝ),
      IsFullInterpolatingMeasure (fun i : MultiIndex 2 ↦ β (i 0) (i 1)) μ ∧
      (∀ i j : ℕ, Integrable (fun x : Fin 2 → ℝ ↦ x 0 ^ i * x 1 ^ j) μ.totalVariation) ∧
      (∀ i j : ℕ, ∫ᵛ x : Fin 2 → ℝ, x 0 ^ i * x 1 ^ j ∂<•μ = β i j) := by
  let β' : FullSeq 2 := fun i ↦ β (i 0) (i 1)
  obtain ⟨μ, hμ⟩ := exists_isFullInterpolatingMeasure 2 β'
  have hmon : ∀ (i j : ℕ) (x : Fin 2 → ℝ),
      x 0 ^ i * x 1 ^ j = monomialEval 2 x (Finsupp.single 0 i + Finsupp.single 1 j) := by
    intro i j x
    rw [monomialEval_add, monomialEval_single, monomialEval_single]
  refine ⟨μ, hμ, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp_rw [hmon i j]
    exact (isFullInterpolatingMeasure_iff.mp hμ).1 (Finsupp.single 0 i + Finsupp.single 1 j)
  · simp_rw [hmon i j]
    have heq := (isFullInterpolatingMeasure_iff.mp hμ).2 (Finsupp.single 0 i + Finsupp.single 1 j)
    simpa [β'] using heq

end FullMomentsBridge

end Papers.arxiv_2012_07258
