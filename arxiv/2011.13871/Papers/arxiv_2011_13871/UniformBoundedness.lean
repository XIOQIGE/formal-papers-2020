module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehssan Khanmohammadi, Omid Khanmohamadi,
   "From Uniform Boundedness to the Boundary Between Convergence and Divergence",
   arXiv:2011.13871v1, https://arxiv.org/abs/2011.13871. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Dual

import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis

/-!
# Uniform Boundedness and Its Dual in Real Normed Spaces

This module formalizes Sections 2–4 of Ehssan Khanmohammadi and Omid Khanmohamadi,
*From Uniform Boundedness to the Boundary Between Convergence and Divergence*
(`arXiv:2011.13871v1`):

* Proposition 1 (`unbounded_linear_functional_of_not_isBounded`): every unbounded subset `S` of a
  real normed space `X` admits a (not necessarily continuous) linear functional `φ : X →ₗ[ℝ] ℝ`
  whose image `φ '' S` is unbounded.
* Section 2 operator-norm formula and continuity-boundedness equivalence
  (`opNorm_eq_sSup_closedUnitBall`, `continuous_linearMap_iff_isBounded_image_closedUnitBall`):
  `‖T‖ = sSup {‖T x‖ | ‖x‖ ≤ 1}` on any real normed space, and a linear map is continuous if
  and only if it sends the closed unit ball to a bounded set.
* Theorem 1 (`uniform_boundedness_principle`, `exists_point_seq_tendsto_atTop_of_not_bddAbove`):
  both the qualitative Uniform Boundedness Principle on a Banach space `X` and the quantitative
  gliding-hump construction yielding `x : X` and `(Tₙ)` in `F` with `‖T_{n+1}‖ > ‖Tₙ‖`,
  `‖T_{n+1} x‖ > ‖Tₙ x‖`, and `‖Tₙ x‖ → ∞` when `F` is not uniformly bounded.
* Subsection 3.1 dual norm and Hahn–Banach bidual supremum attainment
  (`dual_norm_eq_sSup_closedUnitBall`, `norm_eq_sSup_dual_closedUnitBall_and_attained`), plus the
  Section 3 Remark reducing operator-valued UBP to scalar-functional UBP
  (`uniform_boundedness_of_scalar_functional_ubp`).
* Theorem 2 (`dual_uniform_boundedness_principle`,
  `exists_dual_seq_tendsto_atTop_of_not_isBounded`): on any (not necessarily complete) real normed
  space `X`, weak boundedness of `S` implies norm boundedness, and if `S` is unbounded there exist
  `φ : StrongDual ℝ X` and `(sₙ)` in `S` with `‖s_{n+1}‖ > ‖sₙ‖`, `|φ (s_{n+1})| > |φ (sₙ)|`,
  and `|φ (sₙ)| → ∞`.

## Main declarations

* `Papers.arxiv_2011_13871.unbounded_linear_functional_of_not_isBounded`
* `Papers.arxiv_2011_13871.opNorm_eq_sSup_closedUnitBall`
* `Papers.arxiv_2011_13871.continuous_linearMap_iff_isBounded_image_closedUnitBall`
* `Papers.arxiv_2011_13871.uniform_boundedness_principle`
* `Papers.arxiv_2011_13871.exists_point_seq_tendsto_atTop_of_not_bddAbove`
* `Papers.arxiv_2011_13871.dual_norm_eq_sSup_closedUnitBall`
* `Papers.arxiv_2011_13871.norm_eq_sSup_dual_closedUnitBall_and_attained`
* `Papers.arxiv_2011_13871.uniform_boundedness_of_scalar_functional_ubp`
* `Papers.arxiv_2011_13871.dual_uniform_boundedness_principle`
* `Papers.arxiv_2011_13871.exists_dual_seq_tendsto_atTop_of_not_isBounded`

## Source correspondence

* `main.tex` (`arXiv:2011.13871v1`):
  - `\label{P:Unbounded-Arbitrary Functionals}` (lines 51–55):
    `unbounded_linear_functional_of_not_isBounded`
  - Section 2 operator norm and continuity-boundedness equivalence (lines 96–100):
    `opNorm_eq_sSup_closedUnitBall`, `continuous_linearMap_iff_isBounded_image_closedUnitBall`
  - `\label{thm:uniform-boundedness-principle}` (lines 104–111):
    `uniform_boundedness_principle`, `exists_point_seq_tendsto_atTop_of_not_bddAbove`
  - Subsection 3.1 and Remark (lines 155–177):
    `dual_norm_eq_sSup_closedUnitBall`, `norm_eq_sSup_dual_closedUnitBall_and_attained`,
    `uniform_boundedness_of_scalar_functional_ubp`
  - `\label{thm:uniform-boundedness-dual}` (lines 187–192):
    `dual_uniform_boundedness_principle`, `exists_dual_seq_tendsto_atTop_of_not_isBounded`

## Implementation notes

The source text writes `\|T_n x\|_{\text{op}} \to \infty` in Theorem 1 and `\|4^{-k} T_n x_n\|_Y`
in its proof; these are formalized with the intended norm `‖Tₙ x‖` on `Y` and factor
`4 ^ (-(n + 1))` under `0`-based `ℕ` indexing.
-/

public section

open Bornology Filter Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2011_13871

/-! ### Section 2: Unbounded Sets and Arbitrary Linear Functionals -/

section ArbitraryFunctionals

/-- Finite-dimensional span case: if `S` lies in a finite-dimensional subspace of a real normed
space `X` and `S` is unbounded, some linear functional `φ : X →ₗ[ℝ] ℝ` takes unbounded values on
`S`. -/
private lemma exists_linearMap_unbounded_of_finiteDimensional_span
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} (hS : ¬ IsBounded S) (hfin : FiniteDimensional ℝ (Submodule.span ℝ S)) :
    ∃ φ : X →ₗ[ℝ] ℝ, ¬ IsBounded (φ '' S) := by
  classical
  let W : Submodule ℝ X := Submodule.span ℝ S
  let b : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W := Module.finBasis ℝ W
  by_contra h_all
  push Not at h_all
  have hcoord_bdd : ∀ i : Fin (Module.finrank ℝ W),
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (s : X) (hs : s ∈ S),
        |b.coord i ⟨s, Submodule.subset_span hs⟩| ≤ M := by
    intro i
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (b.coord i)
    have hbdd : IsBounded (φ '' S) := h_all φ
    rw [isBounded_iff_forall_norm_le] at hbdd
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨max M 0, le_max_right _ _, fun s hs ↦ ?_⟩
    have hmem : φ s ∈ φ '' S := ⟨s, hs, rfl⟩
    have hle := hM (φ s) hmem
    rw [Real.norm_eq_abs] at hle
    have heq : b.coord i ⟨s, Submodule.subset_span hs⟩ = φ s := by
      have hsub := LinearMap.ext_iff.mp hφ ⟨s, Submodule.subset_span hs⟩
      exact hsub.symm
    rw [heq]
    exact hle.trans (le_max_left _ _)
  choose M hM0 hM using hcoord_bdd
  have hS_bdd : IsBounded S := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨∑ i, M i * ‖(b i : X)‖, fun s hs ↦ ?_⟩
    let w : W := ⟨s, Submodule.subset_span hs⟩
    have hrepr : ∑ i, b.coord i w • b i = w := b.sum_repr w
    have hs_eq : s = ∑ i, b.coord i w • (b i : X) := by
      have hval := congr_arg Subtype.val hrepr
      rw [Submodule.coe_sum] at hval
      simp_rw [Submodule.coe_smul] at hval
      exact hval.symm
    calc
      ‖s‖ = ‖∑ i, b.coord i w • (b i : X)‖ := by rw [hs_eq]
      _ ≤ ∑ i, ‖b.coord i w • (b i : X)‖ := norm_sum_le _ _
      _ = ∑ i, |b.coord i w| * ‖(b i : X)‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i, M i * ‖(b i : X)‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (hM i s hs) (norm_nonneg _)
  exact hS hS_bdd

/-- Every unbounded subset `S` of a real normed vector space `X` admits a linear functional
`φ : X →ₗ[ℝ] ℝ` whose image `φ '' S` is unbounded in `ℝ`. -/
theorem unbounded_linear_functional_of_not_isBounded
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} (hS : ¬ IsBounded S) :
    ∃ φ : X →ₗ[ℝ] ℝ, ¬ IsBounded (φ '' S) := by
  by_cases hfin : FiniteDimensional ℝ (Submodule.span ℝ S)
  · exact exists_linearMap_unbounded_of_finiteDimensional_span hS hfin
  · obtain ⟨B, hBS, hBspan, hBli⟩ := exists_linearIndependent ℝ S
    have hB_inf : B.Infinite := by
      intro hBfin
      have hB_fd : FiniteDimensional ℝ (Submodule.span ℝ B) :=
        FiniteDimensional.span_of_finite ℝ hBfin
      have hspan_eq : Submodule.span ℝ S = Submodule.span ℝ B := hBspan.symm
      have hW_fd : FiniteDimensional ℝ (Submodule.span ℝ S) := by
        rw [hspan_eq]
        exact hB_fd
      exact hfin hW_fd
    let ι : ℕ ↪ B := hB_inf.natEmbedding
    let bSeq : ℕ → X := fun n ↦ (ι n : X)
    have hbSeq_mem : ∀ n : ℕ, bSeq n ∈ S := fun n ↦ hBS (ι n).2
    have hbSeq_li : LinearIndependent ℝ bSeq :=
      hBli.comp ι ι.injective
    let bSpan : Module.Basis ℕ ℝ (Submodule.span ℝ (Set.range bSeq)) :=
      Module.Basis.span hbSeq_li
    let f0 : Submodule.span ℝ (Set.range bSeq) →ₗ[ℝ] ℝ :=
      bSpan.constr ℝ (fun n : ℕ ↦ (n : ℝ))
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend f0
    refine ⟨φ, fun hbdd ↦ ?_⟩
    rw [isBounded_iff_forall_norm_le] at hbdd
    obtain ⟨M, hM⟩ := hbdd
    obtain ⟨N, hN⟩ := exists_nat_gt M
    have hval : φ (bSeq N) = (N : ℝ) := by
      have hseq_mem : bSeq N ∈ Submodule.span ℝ (Set.range bSeq) :=
        Submodule.subset_span (Set.mem_range_self N)
      have hsub := LinearMap.ext_iff.mp hφ ⟨bSeq N, hseq_mem⟩
      change φ (bSeq N) = f0 ⟨bSeq N, hseq_mem⟩ at hsub
      rw [hsub]
      have hbasis_eq : (⟨bSeq N, hseq_mem⟩ : Submodule.span ℝ (Set.range bSeq)) = bSpan N :=
        (Module.Basis.span_apply hbSeq_li N).symm
      rw [hbasis_eq]
      exact Module.Basis.constr_basis bSpan ℝ (fun n : ℕ ↦ (n : ℝ)) N
    have hle := hM (φ (bSeq N)) ⟨bSeq N, hbSeq_mem N, rfl⟩
    rw [hval, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg N)] at hle
    linarith

/-- For any bounded linear map `T : X →L[ℝ] Y` between real normed spaces, the operator norm
equals the supremum of `‖T x‖` over the closed unit ball `closedBall 0 1`. -/
theorem opNorm_eq_sSup_closedUnitBall
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) :
    ‖T‖ = sSup ((fun x : X ↦ ‖T x‖) '' closedBall (0 : X) 1) := by
  have hne : ((fun x : X ↦ ‖T x‖) '' closedBall (0 : X) 1).Nonempty :=
    ⟨‖T 0‖, 0, mem_closedBall_self zero_le_one, rfl⟩
  have hbdd : BddAbove ((fun x : X ↦ ‖T x‖) '' closedBall (0 : X) 1) := by
    refine ⟨‖T‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff] at hx
    calc
      ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg T)
      _ = ‖T‖ := mul_one ‖T‖
  refine le_antisymm ?_ (csSup_le hne ?_)
  · have hnonneg : 0 ≤ sSup ((fun x : X ↦ ‖T x‖) '' closedBall (0 : X) 1) := by
      have h0 : (0 : ℝ) ∈ (fun x : X ↦ ‖T x‖) '' closedBall (0 : X) 1 := by
        refine ⟨0, mem_closedBall_self zero_le_one, ?_⟩
        simp
      exact le_csSup hbdd h0
    refine ContinuousLinearMap.opNorm_le_bound T hnonneg fun x ↦ ?_
    by_cases hx0 : x = 0
    · subst hx0
      simp
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hu_mem : (‖x‖⁻¹ • x) ∈ closedBall (0 : X) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos.ne']
      have hu_le : ‖T (‖x‖⁻¹ • x)‖ ≤ sSup ((fun z : X ↦ ‖T z‖) '' closedBall (0 : X) 1) :=
        le_csSup hbdd ⟨‖x‖⁻¹ • x, hu_mem, rfl⟩
      rw [map_smul, norm_smul, norm_inv, norm_norm] at hu_le
      have hmul := mul_le_mul_of_nonneg_right hu_le (norm_nonneg x)
      rw [mul_comm (‖x‖⁻¹) ‖T x‖, mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', mul_one] at hmul
      exact hmul
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff] at hx
    calc
      ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg T)
      _ = ‖T‖ := mul_one ‖T‖

/-- A real-linear map `T : X →ₗ[ℝ] Y` between real normed spaces is continuous if and only if the
image of the closed unit ball under `T` is bounded. -/
theorem continuous_linearMap_iff_isBounded_image_closedUnitBall
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →ₗ[ℝ] Y) :
    Continuous T ↔ IsBounded (T '' closedBall (0 : X) 1) := by
  constructor
  · intro hcont
    let Tcont : X →L[ℝ] Y := ⟨T, hcont⟩
    rw [isBounded_iff_forall_norm_le]
    refine ⟨‖Tcont‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff] at hx
    calc
      ‖T x‖ = ‖Tcont x‖ := rfl
      _ ≤ ‖Tcont‖ * ‖x‖ := Tcont.le_opNorm x
      _ ≤ ‖Tcont‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg Tcont)
      _ = ‖Tcont‖ := mul_one ‖Tcont‖
  · intro hbdd
    rw [isBounded_iff_forall_norm_le] at hbdd
    obtain ⟨M, hM⟩ := hbdd
    have hM0 : 0 ≤ M := by
      have h0 : ‖T 0‖ ≤ M := hM (T 0) ⟨0, mem_closedBall_self zero_le_one, rfl⟩
      simpa using h0
    refine (T.mkContinuous M fun x ↦ ?_).continuous
    by_cases hx0 : x = 0
    · subst hx0
      simp
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hu_mem : (‖x‖⁻¹ • x) ∈ closedBall (0 : X) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos.ne']
      have hu_le : ‖T (‖x‖⁻¹ • x)‖ ≤ M := hM _ ⟨‖x‖⁻¹ • x, hu_mem, rfl⟩
      rw [map_smul, norm_smul, norm_inv, norm_norm] at hu_le
      have hmul := mul_le_mul_of_nonneg_right hu_le (norm_nonneg x)
      rw [mul_comm (‖x‖⁻¹) ‖T x‖, mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', mul_one] at hmul
      exact hmul

end ArbitraryFunctionals

/-! ### Quantitative Uniform Boundedness Principle -/

section UniformBoundedness

/-- Sign selection by the triangle inequality in a real normed space `Y`: for all `a b : Y`, there
exists `s ∈ {1, -1}` such that `‖b‖ ≤ ‖a + s • b‖`. -/
private lemma exists_sign_norm_le_norm_add_smul {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (a b : Y) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ‖b‖ ≤ ‖a + s • b‖ := by
  by_cases h : ‖b‖ ≤ ‖a + (1 : ℝ) • b‖
  · exact ⟨1, Or.inl rfl, h⟩
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have hlt : ‖a + b‖ < ‖b‖ := by simpa using lt_of_not_ge h
    have h2 : 2 * ‖b‖ ≤ ‖a + b‖ + ‖a - b‖ := by
      calc
        2 * ‖b‖ = ‖(2 : ℝ) • b‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        _ = ‖(a + b) - (a - b)‖ := by
          congr 1
          rw [two_smul]
          abel
        _ ≤ ‖a + b‖ + ‖a - b‖ := norm_sub_le _ _
    have hsub : ‖b‖ ≤ ‖a - b‖ := by linarith
    simpa [neg_smul, sub_eq_add_neg] using hsub

/-- Extracts a rapidly growing operator sequence `T` in `F` and nearly-attaining unit vectors `u`
from an operator family that is not uniformly bounded. -/
private lemma exists_fastGrowing_operators_and_unit_vectors
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : Set (X →L[ℝ] Y)} (hF : ¬ BddAbove (norm '' F)) :
    ∃ (T : ℕ → X →L[ℝ] Y) (u : ℕ → X),
      (∀ n, T n ∈ F) ∧
      (∀ n, 0 < ‖T n‖) ∧
      (∀ n, (4 : ℝ) ^ (2 * n + 3) * ‖T n‖ ≤ ‖T (n + 1)‖) ∧
      (∀ n, ‖T n‖ < ‖T (n + 1)‖) ∧
      (∀ n, ‖u n‖ = 1) ∧
      (∀ n, (1 / 2 : ℝ) * ‖T n‖ ≤ ‖T n (u n)‖) := by
  classical
  have hchoice : ∀ R : ℝ, ∃ T ∈ F, R < ‖T‖ := by
    intro R
    by_contra h
    push Not at h
    apply hF
    refine ⟨R, ?_⟩
    rintro _ ⟨T, hT, rfl⟩
    exact h T hT
  have hT0_ex : ∃ T ∈ F, (0 : ℝ) < ‖T‖ := hchoice 0
  let step : (X →L[ℝ] Y) → ℕ → (X →L[ℝ] Y) := fun T n ↦
    Classical.choose (hchoice ((4 : ℝ) ^ (2 * n + 3) * ‖T‖))
  let T : ℕ → X →L[ℝ] Y := Nat.rec (Classical.choose hT0_ex) (fun n prev ↦ step prev n)
  have hT_mem : ∀ n, T n ∈ F := by
    intro n
    cases n with
    | zero => exact (Classical.choose_spec hT0_ex).1
    | succ n => exact (Classical.choose_spec (hchoice ((4 : ℝ) ^ (2 * n + 3) * ‖T n‖))).1
  have hT_pos : ∀ n, 0 < ‖T n‖ := by
    intro n
    induction n with
    | zero => exact (Classical.choose_spec hT0_ex).2
    | succ n ih =>
      have hspec := (Classical.choose_spec (hchoice ((4 : ℝ) ^ (2 * n + 3) * ‖T n‖))).2
      have hpow : (0 : ℝ) < (4 : ℝ) ^ (2 * n + 3) := by positivity
      exact lt_trans (mul_pos hpow ih) hspec
  have hT_growth : ∀ n, (4 : ℝ) ^ (2 * n + 3) * ‖T n‖ ≤ ‖T (n + 1)‖ := fun n ↦
    (Classical.choose_spec (hchoice ((4 : ℝ) ^ (2 * n + 3) * ‖T n‖))).2.le
  have hT_lt : ∀ n, ‖T n‖ < ‖T (n + 1)‖ := by
    intro n
    have hpow : (1 : ℝ) < (4 : ℝ) ^ (2 * n + 3) :=
      one_lt_pow₀ (by norm_num : (1 : ℝ) < 4) (by omega)
    calc
      ‖T n‖ = 1 * ‖T n‖ := (one_mul _).symm
      _ < (4 : ℝ) ^ (2 * n + 3) * ‖T n‖ := mul_lt_mul_of_pos_right hpow (hT_pos n)
      _ ≤ ‖T (n + 1)‖ := hT_growth n
  have hu_ex : ∀ n, ∃ u : X, ‖u‖ = 1 ∧ (1 / 2 : ℝ) * ‖T n‖ ≤ ‖T n u‖ := by
    intro n
    have hlt : (1 / 2 : ℝ) * ‖T n‖ < ‖T n‖ := by linarith [hT_pos n]
    obtain ⟨v, hv_ne, hv⟩ : ∃ v : X, v ≠ 0 ∧ (1 / 2 : ℝ) * ‖T n‖ * ‖v‖ < ‖T n v‖ := by
      by_contra h
      push Not at h
      have hle : ‖T n‖ ≤ (1 / 2 : ℝ) * ‖T n‖ := by
        refine ContinuousLinearMap.opNorm_le_bound (T n) (by positivity) fun v ↦ ?_
        by_cases hv0 : v = 0
        · subst hv0
          simp
        · exact h v hv0
      linarith [hT_pos n]
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
    · rw [map_smul, norm_smul, norm_inv, norm_norm]
      have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      rw [le_inv_mul_iff₀ hpos]
      linarith
  choose u hu_norm hu_val using hu_ex
  exact ⟨T, u, hT_mem, hT_pos, hT_growth, hT_lt, hu_norm, hu_val⟩

/-- Gliding-hump vector construction: given operators `(Tₙ)` and unit vectors `(uₙ)` with
`(1/2) ‖Tₙ‖ ≤ ‖Tₙ uₙ‖` in a Banach space `X`, recursive sign choices yield `x : X` with
`‖x‖ ≤ 1/3` and `(1/6) 4^{-(n+1)} ‖Tₙ‖ ≤ ‖Tₙ x‖`. -/
private lemma exists_gliding_hump_point
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : ℕ → X →L[ℝ] Y) (u : ℕ → X)
    (hu_norm : ∀ n, ‖u n‖ = 1)
    (hu_val : ∀ n, (1 / 2 : ℝ) * ‖T n‖ ≤ ‖T n (u n)‖) :
    ∃ x : X, ‖x‖ ≤ 1 / 3 ∧
      ∀ n, (1 / 6 : ℝ) * (1 / 4 : ℝ) ^ (n + 1) * ‖T n‖ ≤ ‖T n x‖ := by
  classical
  let term : ℕ → ℝ → X := fun n s ↦ (s * (1 / 4 : ℝ) ^ (n + 1)) • u n
  let recState : ℕ → ℝ × X :=
    Nat.rec ((1 : ℝ), term 0 1) fun n prev ↦
      let s := Classical.choose (exists_sign_norm_le_norm_add_smul
        ((T (n + 1)) prev.2) (((1 / 4 : ℝ) ^ (n + 2)) • (T (n + 1)) (u (n + 1))))
      (s, prev.2 + term (n + 1) s)
  let σ : ℕ → ℝ := fun n ↦ (recState n).1
  let S : ℕ → X := fun n ↦ (recState n).2
  have hσ_sign : ∀ n, σ n = 1 ∨ σ n = -1 := fun n ↦ by
    cases n with
    | zero => exact Or.inl rfl
    | succ n =>
      exact (Classical.choose_spec (exists_sign_norm_le_norm_add_smul
        ((T (n + 1)) (S n)) (((1 / 4 : ℝ) ^ (n + 2)) • (T (n + 1)) (u (n + 1))))).1
  have hσ_abs : ∀ n, |σ n| = 1 := fun n ↦ by
    rcases hσ_sign n with h1 | h1 <;> simp [h1]
  have hS_zero : S 0 = term 0 (σ 0) := rfl
  have hS_succ : ∀ n, S (n + 1) = S n + term (n + 1) (σ (n + 1)) := fun _ ↦ rfl
  have hS_sum : ∀ n, S n = ∑ k ∈ Finset.range (n + 1), term k (σ k) := fun n ↦ by
    induction n with
    | zero => simp [hS_zero]
    | succ n ih => rw [hS_succ, Finset.sum_range_succ, ih]
  have hterm_norm : ∀ k, ‖term k (σ k)‖ = (1 / 4 : ℝ) ^ (k + 1) := fun k ↦ by
    dsimp only [term]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, hσ_abs k, one_mul,
      abs_of_pos (by positivity), hu_norm k, mul_one]
  have hsum_norm : Summable (fun k ↦ ‖term k (σ k)‖) := by
    simp_rw [hterm_norm]
    exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hsum : Summable (fun k ↦ term k (σ k)) := hsum_norm.of_norm
  let x : X := ∑' k, term k (σ k)
  have hx_norm : ‖x‖ ≤ 1 / 3 := by
    have h1 := norm_tsum_le_tsum_norm hsum_norm
    have h2 : ∑' k, ‖term k (σ k)‖ = ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) := by
      congr 1
      ext k
      exact hterm_norm k
    have h3 : ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) = 1 / 3 := by
      have hgeom : ∑' k : ℕ, (1 / 4 : ℝ) ^ k = (1 - (1 / 4 : ℝ))⁻¹ :=
        tsum_geometric_of_lt_one (by norm_num) (by norm_num)
      have hsplit : ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) =
          (1 / 4 : ℝ) * ∑' k : ℕ, (1 / 4 : ℝ) ^ k := by
        rw [← tsum_mul_left]
        congr 1
        ext k
        ring
      rw [hsplit, hgeom]
      norm_num
    linarith
  have hprefix_lower : ∀ n, (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (n + 1) * ‖T n‖ ≤ ‖T n (S n)‖ := by
    intro n
    cases n with
    | zero =>
      have hσ0 : σ 0 = 1 := rfl
      rw [hS_zero, hσ0]
      dsimp only [term]
      rw [one_mul, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      have hmul := mul_le_mul_of_nonneg_left (hu_val 0)
        (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ 1)
      linarith
    | succ n =>
      have hspec := (Classical.choose_spec (exists_sign_norm_le_norm_add_smul
        ((T (n + 1)) (S n)) (((1 / 4 : ℝ) ^ (n + 2)) • (T (n + 1)) (u (n + 1))))).2
      have hSne : (T (n + 1)) (S (n + 1)) =
          (T (n + 1)) (S n) + σ (n + 1) • (((1 / 4 : ℝ) ^ (n + 2)) • (T (n + 1)) (u (n + 1))) := by
        rw [hS_succ, map_add]
        congr 1
        dsimp only [term]
        rw [map_smul, smul_smul]
      rw [hSne]
      have hnorm_rhs : ‖((1 / 4 : ℝ) ^ (n + 2)) • (T (n + 1)) (u (n + 1))‖ =
          (1 / 4 : ℝ) ^ (n + 2) * ‖(T (n + 1)) (u (n + 1))‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left (hu_val (n + 1))
        (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (n + 2))
      have hlower : (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (n + 2) * ‖T (n + 1)‖ ≤
          (1 / 4 : ℝ) ^ (n + 2) * ‖(T (n + 1)) (u (n + 1))‖ := by linarith
      exact hlower.trans (hnorm_rhs.symm ▸ hspec)
  have htail_upper : ∀ n,
      ‖T n (x - S n)‖ ≤ (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (n + 1) * ‖T n‖ := by
    intro n
    have hsplit_sum := hsum.sum_add_tsum_nat_add (n + 1)
    have hx_sub : x - S n = ∑' k, term (k + (n + 1)) (σ (k + (n + 1))) := by
      dsimp only [x]
      rw [hS_sum]
      exact sub_eq_of_eq_add' hsplit_sum.symm
    have hsum_shift : Summable (fun k ↦ ‖term (k + (n + 1)) (σ (k + (n + 1)))‖) :=
      (summable_nat_add_iff (n + 1)).mpr hsum_norm
    have hsum_geom : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) ^ (n + 2) * (1 / 4 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have htail_norm : ‖x - S n‖ ≤ (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (n + 1) := by
      rw [hx_sub]
      have h1 := norm_tsum_le_tsum_norm hsum_shift
      have h2 : ∑' k, ‖term (k + (n + 1)) (σ (k + (n + 1)))‖ ≤
          ∑' k : ℕ, (1 / 4 : ℝ) ^ (n + 2) * (1 / 4 : ℝ) ^ k := by
        refine hsum_shift.tsum_le_tsum (fun k ↦ ?_) hsum_geom
        rw [hterm_norm]
        have hpow_eq : (1 / 4 : ℝ) ^ (k + (n + 1) + 1) =
            (1 / 4 : ℝ) ^ (n + 2) * (1 / 4 : ℝ) ^ k := by
          rw [show k + (n + 1) + 1 = (n + 2) + k by omega, pow_add]
        exact hpow_eq.le
      have h3 : ∑' k : ℕ, (1 / 4 : ℝ) ^ (n + 2) * (1 / 4 : ℝ) ^ k =
          (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (n + 1) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ]
        ring
      linarith
    calc
      ‖T n (x - S n)‖ ≤ ‖T n‖ * ‖x - S n‖ := (T n).le_opNorm (x - S n)
      _ ≤ ‖T n‖ * ((1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left htail_norm (norm_nonneg (T n))
      _ = (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (n + 1) * ‖T n‖ := by ring
  refine ⟨x, hx_norm, fun n ↦ ?_⟩
  have htri : ‖T n (S n)‖ ≤ ‖T n x‖ + ‖T n (x - S n)‖ := by
    have hdecomp : T n (S n) = T n x - T n (x - S n) := by
      rw [map_sub]
      abel
    calc
      ‖T n (S n)‖ = ‖T n x - T n (x - S n)‖ := by rw [hdecomp]
      _ ≤ ‖T n x‖ + ‖T n (x - S n)‖ := norm_sub_le _ _
  linarith [hprefix_lower n, htail_upper n]

/-- Let `X` be a real Banach space, `Y` a real normed space, and `F` a family of bounded linear
operators `X →L[ℝ] Y`. If `F` is not uniformly bounded (`¬ BddAbove (norm '' F)`), then there exist
`x : X` and a sequence `(Tₙ)` in `F` satisfying `‖T_{n+1}‖ > ‖Tₙ‖`, `‖T_{n+1} x‖ > ‖Tₙ x‖` for
all `n`, and `‖Tₙ x‖ → ∞`. -/
theorem exists_point_seq_tendsto_atTop_of_not_bddAbove
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : Set (X →L[ℝ] Y)} (hF : ¬ BddAbove (norm '' F)) :
    ∃ (x : X) (T : ℕ → X →L[ℝ] Y),
      (∀ n, T n ∈ F) ∧
      (∀ n, ‖T n‖ < ‖T (n + 1)‖) ∧
      (∀ n, ‖T n x‖ < ‖T (n + 1) x‖) ∧
      Tendsto (fun n ↦ ‖T n x‖) atTop atTop := by
  obtain ⟨T, u, hT_mem, hT_pos, hT_growth, hT_lt, hu_norm, hu_val⟩ :=
    exists_fastGrowing_operators_and_unit_vectors hF
  obtain ⟨x, hx_norm, hTx_lower⟩ := exists_gliding_hump_point T u hu_norm hu_val
  have hpow_id : ∀ n : ℕ, (1 / 4 : ℝ) ^ (n + 2) * (4 : ℝ) ^ (2 * n + 3) = (4 : ℝ) ^ (n + 1) := by
    intro n
    rw [one_div, inv_pow]
    have hpow_split : (4 : ℝ) ^ (2 * n + 3) = (4 : ℝ) ^ (n + 2) * (4 : ℝ) ^ (n + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow_split, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hTx_lt : ∀ n, ‖T n x‖ < ‖T (n + 1) x‖ := fun n ↦ by
    have hTx_upper : ‖T n x‖ ≤ (1 / 3 : ℝ) * ‖T n‖ := by
      calc
        ‖T n x‖ ≤ ‖T n‖ * ‖x‖ := (T n).le_opNorm x
        _ ≤ ‖T n‖ * (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg (T n))
        _ = (1 / 3 : ℝ) * ‖T n‖ := mul_comm _ _
    have h4_gt : (2 : ℝ) < (4 : ℝ) ^ (n + 1) := by
      have hpow_ge : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (4 : ℝ) ^ 1 = 4 by norm_num]
    have hstep1 : (1 / 6 : ℝ) * (4 : ℝ) ^ (n + 1) * ‖T n‖ ≤ ‖T (n + 1) x‖ := by
      have hlow := hTx_lower (n + 1)
      have hmul := mul_le_mul_of_nonneg_left (hT_growth n)
        (by positivity : 0 ≤ (1 / 6 : ℝ) * (1 / 4 : ℝ) ^ (n + 2))
      have hprod : (1 / 6 : ℝ) * (1 / 4 : ℝ) ^ (n + 2) * ((4 : ℝ) ^ (2 * n + 3) * ‖T n‖) =
          (1 / 6 : ℝ) * (4 : ℝ) ^ (n + 1) * ‖T n‖ := by
        calc
          (1 / 6 : ℝ) * (1 / 4 : ℝ) ^ (n + 2) * ((4 : ℝ) ^ (2 * n + 3) * ‖T n‖)
              = (1 / 6 : ℝ) * ((1 / 4 : ℝ) ^ (n + 2) * (4 : ℝ) ^ (2 * n + 3)) * ‖T n‖ := by ring
          _ = (1 / 6 : ℝ) * (4 : ℝ) ^ (n + 1) * ‖T n‖ := by rw [hpow_id n]
      linarith [hlow, hmul, hprod]
    have hstep2 : (1 / 3 : ℝ) * ‖T n‖ < (1 / 6 : ℝ) * (4 : ℝ) ^ (n + 1) * ‖T n‖ := by
      have hpos_Tn : 0 < ‖T n‖ := hT_pos n
      nlinarith
    linarith [hTx_upper, hstep1, hstep2]
  have hTx_tendsto : Tendsto (fun n ↦ ‖T n x‖) atTop atTop := by
    have hlow_seq : ∀ n : ℕ, (1 / 6 : ℝ) * (4 : ℝ) ^ n * ‖T 0‖ ≤ ‖T (n + 1) x‖ := fun n ↦ by
      have h1 := hTx_lower (n + 1)
      have hmono : Monotone (fun k ↦ ‖T k‖) := monotone_nat_of_le_succ fun k ↦ (hT_lt k).le
      have h4_lower : (4 : ℝ) ^ (2 * n + 3) * ‖T 0‖ ≤ ‖T (n + 1)‖ :=
        (mul_le_mul_of_nonneg_left (hmono (Nat.zero_le n)) (by positivity)).trans (hT_growth n)
      have h2 := mul_le_mul_of_nonneg_left h4_lower
        (by positivity : 0 ≤ (1 / 6 : ℝ) * (1 / 4 : ℝ) ^ (n + 2))
      have hpow_cancel : (1 / 6 : ℝ) * (1 / 4 : ℝ) ^ (n + 2) * ((4 : ℝ) ^ (2 * n + 3) * ‖T 0‖) =
          (1 / 6 : ℝ) * (4 : ℝ) ^ (n + 1) * ‖T 0‖ := by
        calc
          (1 / 6 : ℝ) * (1 / 4 : ℝ) ^ (n + 2) * ((4 : ℝ) ^ (2 * n + 3) * ‖T 0‖)
              = (1 / 6 : ℝ) * ((1 / 4 : ℝ) ^ (n + 2) * (4 : ℝ) ^ (2 * n + 3)) * ‖T 0‖ := by ring
          _ = (1 / 6 : ℝ) * (4 : ℝ) ^ (n + 1) * ‖T 0‖ := by rw [hpow_id n]
      have h4_mono : (4 : ℝ) ^ n ≤ (4 : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
      have h3 : (1 / 6 : ℝ) * (4 : ℝ) ^ n * ‖T 0‖ ≤ (1 / 6 : ℝ) * (4 : ℝ) ^ (n + 1) * ‖T 0‖ := by
        gcongr
      linarith [h1, h2, hpow_cancel, h3]
    have hpow_tendsto : Tendsto (fun n : ℕ ↦ (1 / 6 : ℝ) * (4 : ℝ) ^ n * ‖T 0‖) atTop atTop :=
      ((tendsto_const_nhds (x := (1 / 6 : ℝ))).pos_mul_atTop (by norm_num)
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))).atTop_mul_const (hT_pos 0)
    exact (tendsto_add_atTop_iff_nat 1).mp (tendsto_atTop_mono hlow_seq hpow_tendsto)
  exact ⟨x, T, hT_mem, hT_lt, hTx_lt, hTx_tendsto⟩

/-- **Uniform Boundedness Principle (Banach–Steinhaus)**: Let `X` be a real Banach space, `Y` a real
normed space, and `F` a family of bounded linear operators `X →L[ℝ] Y`. If `F` is pointwise
bounded, then `F` is uniformly bounded. -/
theorem uniform_boundedness_principle
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : Set (X →L[ℝ] Y))
    (hpt : ∀ x : X, IsBounded ((fun T : X →L[ℝ] Y ↦ T x) '' F)) :
    IsBounded F := by
  by_contra hF
  have hnot_bdd : ¬ BddAbove (norm '' F) := by
    intro hbdd
    obtain ⟨M, hM⟩ := hbdd
    apply hF
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max M 0, fun T hT ↦ ?_⟩
    exact (hM ⟨T, hT, rfl⟩).trans (le_max_left _ _)
  obtain ⟨x, T, hT_mem, _, _, hTx_tendsto⟩ :=
    exists_point_seq_tendsto_atTop_of_not_bddAbove hnot_bdd
  have hptx := hpt x
  rw [isBounded_iff_forall_norm_le] at hptx
  obtain ⟨M, hM⟩ := hptx
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hTx_tendsto (M + 1))
  have hle := hM (T N x) ⟨T N, hT_mem N, rfl⟩
  have hge := hN N le_rfl
  linarith

end UniformBoundedness

/-! ### Dual Norms, Hahn–Banach Supremum Attainment, and Scalar Reduction -/

section DualNormsAndRemark

/-- Dual norm formula: for every bounded linear functional `φ : StrongDual ℝ Y`, `‖φ‖` equals the
supremum of `|φ y|` over the closed unit ball of `Y`. -/
theorem dual_norm_eq_sSup_closedUnitBall
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (φ : StrongDual ℝ Y) :
    ‖φ‖ = sSup ((fun y : Y ↦ |φ y|) '' closedBall (0 : Y) 1) := by
  simpa only [Real.norm_eq_abs] using opNorm_eq_sSup_closedUnitBall φ

/-- Bidual supremum and attainment: for every vector `y : Y` in a real normed space, `‖y‖` equals
the supremum of `|φ y|` over `φ ∈ closedBall (0 : StrongDual ℝ Y) 1`, and the supremum is
attained. -/
theorem norm_eq_sSup_dual_closedUnitBall_and_attained
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (y : Y) :
    ‖y‖ = sSup ((fun φ : StrongDual ℝ Y ↦ |φ y|) '' closedBall (0 : StrongDual ℝ Y) 1) ∧
      ∃ φ ∈ closedBall (0 : StrongDual ℝ Y) 1, |φ y| = ‖y‖ := by
  obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector'' ℝ y
  have hφ_mem : φ ∈ closedBall (0 : StrongDual ℝ Y) 1 := by
    rw [mem_closedBall_zero_iff]
    exact hφ_norm
  have hφ_abs : |φ y| = ‖y‖ := by
    rw [hφ_val]
    exact abs_of_nonneg (norm_nonneg y)
  have hbdd : BddAbove ((fun ψ : StrongDual ℝ Y ↦ |ψ y|) '' closedBall (0 : StrongDual ℝ Y) 1) := by
    refine ⟨‖y‖, ?_⟩
    rintro _ ⟨ψ, hψ, rfl⟩
    rw [mem_closedBall_zero_iff] at hψ
    calc
      |ψ y| = ‖ψ y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ψ‖ * ‖y‖ := ψ.le_opNorm y
      _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hψ (norm_nonneg y)
      _ = ‖y‖ := one_mul ‖y‖
  refine ⟨?_, φ, hφ_mem, hφ_abs⟩
  refine le_antisymm ?_ (csSup_le ⟨|φ y|, φ, hφ_mem, rfl⟩ ?_)
  · exact hφ_abs ▸ le_csSup hbdd ⟨φ, hφ_mem, rfl⟩
  · rintro _ ⟨ψ, hψ, rfl⟩
    rw [mem_closedBall_zero_iff] at hψ
    calc
      |ψ y| = ‖ψ y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ψ‖ * ‖y‖ := ψ.le_opNorm y
      _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hψ (norm_nonneg y)
      _ = ‖y‖ := one_mul ‖y‖

/-- Operator uniform boundedness deduced from scalar-valued functionals: if a family `F` of
operators `X →L[ℝ] Y` from a real Banach space `X` to a real normed space `Y` is pointwise bounded
on the closed unit ball of `X`, applying `uniform_boundedness_principle` with codomain `ℝ` yields a
uniform bound on `{‖T x‖ | T ∈ F, ‖x‖ ≤ 1}`. -/
theorem uniform_boundedness_of_scalar_functional_ubp
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : Set (X →L[ℝ] Y))
    (hpt : ∀ x ∈ closedBall (0 : X) 1, ∃ M_x : ℝ, 0 ≤ M_x ∧ ∀ T ∈ F, ‖T x‖ ≤ M_x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T ∈ F, ∀ x ∈ closedBall (0 : X) 1, ‖T x‖ ≤ M := by
  let G : Set (StrongDual ℝ X) :=
    {φ : StrongDual ℝ X | ∃ T ∈ F, ∃ yStar ∈ closedBall (0 : StrongDual ℝ Y) 1, φ = yStar.comp T}
  have hG_pt : ∀ x : X, IsBounded ((fun φ : StrongDual ℝ X ↦ φ x) '' G) := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      rw [isBounded_iff_forall_norm_le]
      refine ⟨0, ?_⟩
      rintro _ ⟨φ, _, rfl⟩
      simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : X := ‖x‖⁻¹ • x
      have hu_mem : u ∈ closedBall (0 : X) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx_pos.ne']
      obtain ⟨M_u, hM_u0, hM_u⟩ := hpt u hu_mem
      rw [isBounded_iff_forall_norm_le]
      refine ⟨M_u * ‖x‖, ?_⟩
      rintro _ ⟨φ, ⟨T, hT, yStar, hyStar, rfl⟩, rfl⟩
      rw [mem_closedBall_zero_iff] at hyStar
      have hx_eq : x = ‖x‖ • u := by
        dsimp only [u]
        rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
      calc
        ‖(yStar.comp T) x‖ = |yStar (T x)| := Real.norm_eq_abs _
        _ = ‖x‖ * |yStar (T u)| := by
          conv_lhs => rw [hx_eq, map_smul, map_smul, smul_eq_mul, abs_mul,
            abs_of_pos hx_pos]
        _ ≤ ‖x‖ * (‖yStar‖ * ‖T u‖) := by
          gcongr
          exact yStar.le_opNorm (T u)
        _ ≤ ‖x‖ * (1 * M_u) := by
          gcongr
          exact hM_u T hT
        _ = M_u * ‖x‖ := by ring
  have hG_bdd : IsBounded G := uniform_boundedness_principle G hG_pt
  rw [isBounded_iff_forall_norm_le] at hG_bdd
  obtain ⟨M, hM⟩ := hG_bdd
  refine ⟨max M 0, le_max_right _ _, fun T hT x hx ↦ ?_⟩
  obtain ⟨yStar, hyStar, hyStar_eq⟩ := (norm_eq_sSup_dual_closedUnitBall_and_attained (T x)).2
  have hmem : yStar.comp T ∈ G := ⟨T, hT, yStar, hyStar, rfl⟩
  have hle : ‖yStar.comp T‖ ≤ M := hM (yStar.comp T) hmem
  rw [mem_closedBall_zero_iff] at hx
  calc
    ‖T x‖ = |yStar (T x)| := hyStar_eq.symm
    _ = ‖(yStar.comp T) x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖yStar.comp T‖ * ‖x‖ := (yStar.comp T).le_opNorm x
    _ ≤ M * 1 := mul_le_mul hle hx (norm_nonneg x) ((norm_nonneg (yStar.comp T)).trans hle)
    _ ≤ max M 0 := by
      rw [mul_one]
      exact le_max_left _ _

end DualNormsAndRemark

/-! ### Dual of the Uniform Boundedness Principle -/

section DualUniformBoundedness

/-- **Dual Uniform Boundedness Principle (quantitative)**: If `S` is an unbounded subset of a (not
necessarily complete) real normed space `X`, then there exist `φ : StrongDual ℝ X` and a sequence
`(sₙ)` in `S` satisfying `‖s_{n+1}‖ > ‖sₙ‖`, `|φ (s_{n+1})| > |φ (sₙ)|` for all `n`, and
`|φ (sₙ)| → ∞`. -/
theorem exists_dual_seq_tendsto_atTop_of_not_isBounded
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} (hS : ¬ IsBounded S) :
    ∃ (φ : StrongDual ℝ X) (s : ℕ → X),
      (∀ n, s n ∈ S) ∧
      (∀ n, ‖s n‖ < ‖s (n + 1)‖) ∧
      (∀ n, |φ (s n)| < |φ (s (n + 1))|) ∧
      Tendsto (fun n ↦ |φ (s n)|) atTop atTop := by
  classical
  let ι : X →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X) := NormedSpace.inclusionInDoubleDualLi ℝ
  let F : Set (StrongDual ℝ X →L[ℝ] ℝ) := (fun x : X ↦ ι.toContinuousLinearMap x) '' S
  have hF : ¬ BddAbove (norm '' F) := by
    intro hbdd
    obtain ⟨M, hM⟩ := hbdd
    apply hS
    rw [isBounded_iff_forall_norm_le]
    refine ⟨M, fun s hs ↦ ?_⟩
    have hnorm_eq : ‖ι.toContinuousLinearMap s‖ = ‖s‖ := ι.norm_map s
    have hmem : ‖ι.toContinuousLinearMap s‖ ∈ norm '' F :=
      ⟨ι.toContinuousLinearMap s, ⟨s, hs, rfl⟩, rfl⟩
    rw [← hnorm_eq]
    exact hM hmem
  obtain ⟨φ, T, hT_mem, hT_lt, hTφ_lt, hTφ_tendsto⟩ :=
    exists_point_seq_tendsto_atTop_of_not_bddAbove hF
  have hs_ex : ∀ n, ∃ s ∈ S, ι.toContinuousLinearMap s = T n := fun n ↦ hT_mem n
  choose s hs_mem hs_eq using hs_ex
  refine ⟨φ, s, hs_mem, ?_, ?_, ?_⟩
  · intro n
    have h1 := hT_lt n
    have hnorm_eq : ∀ k, ‖ι.toContinuousLinearMap (s k)‖ = ‖s k‖ := fun k ↦ ι.norm_map (s k)
    rw [← hs_eq n, ← hs_eq (n + 1), hnorm_eq n, hnorm_eq (n + 1)] at h1
    exact h1
  · intro n
    have h1 := hTφ_lt n
    have heval : ∀ k, ‖T k φ‖ = |φ (s k)| := fun k ↦ by
      rw [← hs_eq k]
      change ‖NormedSpace.inclusionInDoubleDual ℝ X (s k) φ‖ = |φ (s k)|
      rw [NormedSpace.dual_def, Real.norm_eq_abs]
    rw [heval n, heval (n + 1)] at h1
    exact h1
  · have heval : (fun n ↦ |φ (s n)|) = (fun n ↦ ‖T n φ‖) := by
      ext n
      rw [← hs_eq n]
      change |φ (s n)| = ‖NormedSpace.inclusionInDoubleDual ℝ X (s n) φ‖
      rw [NormedSpace.dual_def, Real.norm_eq_abs]
    rw [heval]
    exact hTφ_tendsto

/-- **Dual Uniform Boundedness Principle (qualitative)**: Let `S` be a subset of a (not
necessarily complete) real normed space `X`. If `φ '' S` is bounded for each continuous linear
functional `φ : StrongDual ℝ X`, then `S` is norm-bounded. -/
theorem dual_uniform_boundedness_principle
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Set X) (hweak : ∀ φ : StrongDual ℝ X, IsBounded (φ '' S)) :
    IsBounded S := by
  by_contra hS
  obtain ⟨φ, s, hs_mem, _, _, hφ_tendsto⟩ :=
    exists_dual_seq_tendsto_atTop_of_not_isBounded hS
  have hbdd := hweak φ
  rw [isBounded_iff_forall_norm_le] at hbdd
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hφ_tendsto (M + 1))
  have hle := hM (φ (s N)) ⟨s N, hs_mem N, rfl⟩
  rw [Real.norm_eq_abs] at hle
  have hge := hN N le_rfl
  linarith

end DualUniformBoundedness

end Papers.arxiv_2011_13871
