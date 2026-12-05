module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bolin Gao, Lacra Pavel, "Continuous-Time
   Convergence Rates in Potential and Monotone Games", arXiv:2011.10682v3,
   https://arxiv.org/abs/2011.10682, DOI: https://doi.org/10.1137/20m1381873. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2011_10682.DiscountedMirrorDescentRates

import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Mixed-Extension Finite Games, Network Matching Pennies, and Generalized Rock-Paper-Scissors

Mixed-extension finite games and the two finite-game case studies from `arXiv:2011.10682`:
1. Multilinear expected payoffs `mixedExtensionPayoff`, payoff vectors `mixedPayoffVec`,
   `gamePseudogradient (mixedExtensionPayoff uPure) = mixedPayoffVec uPure`, concave-game Nash
   existence, and `μ`-relative hypomonotonicity wrt negative entropy and Euclidean regularizers.
2. Three-player network zero-sum Matching Pennies (`mpEdgeMatrix`, `networkMPPayoff`,
   `networkMPOperator`), skew-symmetric null monotonicity, potential-freeness, uniform NE
   `networkMPUniformNE` coinciding with DMD fixed points for all `ε > 0`, global `e^{-γ t}` DMD
   convergence (`γ = 1, ε = 1, z^p(0) = (1, 2)`), and Mirror Descent KL conservation.
3. Two-player generalized Rock-Paper-Scissors (`rpsMatrix`, `rpsPayoff`, `rpsOperator`), true
   `(A x^2, A x^1)` vs. unswapped `(A x^1, A x^2)`, sharp `(1 / 2) * |l - w|` hypomonotonicity,
   potential-freeness, uniform NE `rpsUniformNE`, and DMD rates (`w = 1, l = 5, ε = 21 / 10`).

## Main declarations

- `mixedStrategySet`, `mixedExtensionPayoff`, `mixedPayoffVec`,
  `gamePseudogradient_mixedExtensionPayoff`, `isContinuousConcaveGameOn_mixedExtensionPayoff`,
  `isRelHypoMonotoneGameOn_negEntropy_of_mixed`, `isRelHypoMonotoneGameOn_euclidean_of_mixed`.
- `mpEdgeMatrix`, `networkMPPayoff`, `networkMPOperator`, `networkMPUniformNE`,
  `networkMP_dmd_softmax_convergence`, `networkMP_dmd_euclidean_convergence`,
  `networkMP_dmd_simulation_rates`, `networkMP_md_softmax_not_tendsto`.
- `rpsMatrix`, `rpsPayoff`, `gamePseudogradient_rpsPayoff`,
  `rpsPseudogradient_ne_unswapped_display`, `isHypoMonotoneGameOn_rpsPayoff_iff`, `rpsUniformNE`,
  `rps_dmd_softmax_convergence`, `rps_dmd_euclidean_convergence`, `rps_dmd_simulation_rates`.

## Source correspondence

Anchored to `Continuous_Time_Rates_In_Potential_Monotone_Game.tex`:
Proposition 4.3, Equation (6.6), Figure 4, Equation (6.8), and Figure 5.

## Formalization notes

- **Display subscript swap in Equation (6.8)**: `[0, A; Bᵀ, 0] [x^1; x^2]` with `B = Aᵀ`
  equals `[A x^2; A x^1]` (`gamePseudogradient_rpsPayoff`), whereas the right-hand display writes
  `[A x^1; A x^2]`, differing on the simplex product when `l + w ≠ 0`
  (`rpsPseudogradient_ne_unswapped_display`).
-/

public section

namespace Papers.arxiv_2011_10682

open Filter GameTheory Matrix Set
open scoped Topology NNReal

/-! ### Section 1: Mixed Extensions of Finite Games and Relative Hypomonotonicity -/

section MixedExtensionGames

/-- Product simplex strategy family `p ↦ euclideanSimplex (A p)` for a finite game. -/
@[expose] def mixedStrategySet {ι : Type*} (A : ι → Type*) [∀ p, Fintype (A p)] (p : ι) :
    Set (EuclideanSpace ℝ (A p)) := euclideanSimplex (A p)

/-- Definitional equality for `Papers.arxiv_2011_10682.mixedStrategySet`. -/
theorem mixedStrategySet_def {ι : Type*} (A : ι → Type*) [∀ p, Fintype (A p)] :
    mixedStrategySet A = fun p ↦ euclideanSimplex (A p) := by rfl

/-- Playerwise evaluation of `Papers.arxiv_2011_10682.mixedStrategySet`. -/
@[simp, grind =]
theorem mixedStrategySet_apply {ι : Type*} (A : ι → Type*) [∀ p, Fintype (A p)] (p : ι) :
    mixedStrategySet A p = euclideanSimplex (A p) := by rfl

private noncomputable def uniformSimplexVec (B : Type*) [Fintype B] : EuclideanSpace ℝ B :=
  WithLp.toLp 2 (fun _ ↦ (Fintype.card B : ℝ)⁻¹)

private lemma uniformSimplexVec_mem_intrinsicInterior (B : Type*) [Fintype B] [Nonempty B] :
    uniformSimplexVec B ∈ intrinsicInterior ℝ (euclideanSimplex B) := by
  rw [mem_intrinsicInterior_euclideanSimplex_iff]
  exact ⟨fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos), by simp [uniformSimplexVec]⟩

private lemma uniformSimplexVec_mem (B : Type*) [Fintype B] [Nonempty B] :
    uniformSimplexVec B ∈ euclideanSimplex B :=
  intrinsicInterior_subset (uniformSimplexVec_mem_intrinsicInterior B)

/-- `euclideanRegularizer` is a `1`-strongly convex mirror regularizer on `euclideanSimplex B`. -/
theorem isMirrorRegularizerOn_simplex_euclidean (B : Type*) [Fintype B] [Nonempty B] :
    IsMirrorRegularizerOn (euclideanSimplex B) 1 euclideanRegularizer := by
  have h := isMirrorRegularizerOn_negEntropyRegularizer (A := B)
  exact isMirrorRegularizerOn_euclideanRegularizer h.nonempty h.isCompact h.convex

private lemma single_mem_euclideanSimplex {B : Type*} [Fintype B] [DecidableEq B] (b : B) :
    EuclideanSpace.single b (1 : ℝ) ∈ euclideanSimplex B :=
  ⟨fun j ↦ by by_cases h : j = b <;> simp [EuclideanSpace.single, h],
    by simp [EuclideanSpace.single]⟩

private lemma inner_const_sub_eq_zero {B : Type*} [Fintype B] (c : ℝ)
    {x y : EuclideanSpace ℝ B} (hx : x ∈ euclideanSimplex B) (hy : y ∈ euclideanSimplex B) :
    inner ℝ (WithLp.toLp 2 (fun _ : B ↦ c)) (y - x) = 0 := by
  rw [PiLp.inner_apply]
  have h : ∀ b : B, inner ℝ (WithLp.toLp 2 (fun _ : B ↦ c) b) ((y - x) b) = c * (y b - x b) :=
    fun _ ↦ by simp [mul_comm]
  simp_rw [h, ← Finset.mul_sum, Finset.sum_sub_distrib,
    (mem_euclideanSimplex_iff.mp hy).2, (mem_euclideanSimplex_iff.mp hx).2, sub_self, mul_zero]

private lemma mirrorMap_negEntropy_const_eq_uniform {B : Type*} [Fintype B] [Nonempty B]
    {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    mirrorMap (euclideanSimplex B) ε negEntropyRegularizer (WithLp.toLp 2 (fun _ ↦ c)) =
      uniformSimplexVec B := by
  have hpos : (0 : ℝ) < (Fintype.card B : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hga := hasGradientAt_negEntropyRegularizer (x := uniformSimplexVec B) fun _ ↦ hpos.ne'
  refine (mirrorMap_eq_iff_kkt isMirrorRegularizerOn_negEntropyRegularizer hε
    (uniformSimplexVec_mem B) hga.differentiableAt).mpr fun y hy ↦ ?_
  rw [hga.gradient, show WithLp.toLp 2 (fun _ : B ↦ c) -
      ε • WithLp.toLp 2 (fun b : B ↦ Real.log (uniformSimplexVec B b) + 1) =
      WithLp.toLp 2 (fun _ : B ↦ c - ε * (Real.log (Fintype.card B : ℝ)⁻¹ + 1)) by
        ext; simp [uniformSimplexVec],
    inner_const_sub_eq_zero _ (uniformSimplexVec_mem B) hy]

private lemma mirrorMap_euclidean_const_eq_uniform {B : Type*} [Fintype B] [Nonempty B]
    {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    mirrorMap (euclideanSimplex B) ε euclideanRegularizer (WithLp.toLp 2 (fun _ ↦ c)) =
      uniformSimplexVec B := by
  refine (mirrorMap_eq_iff_kkt (isMirrorRegularizerOn_simplex_euclidean B) hε
    (uniformSimplexVec_mem B) (differentiableAt_euclideanRegularizer _)).mpr fun y hy ↦ ?_
  rw [gradient_euclideanRegularizer, show WithLp.toLp 2 (fun _ : B ↦ c) - ε • uniformSimplexVec B =
      WithLp.toLp 2 (fun _ : B ↦ c - ε * (Fintype.card B : ℝ)⁻¹) by ext; simp [uniformSimplexVec],
    inner_const_sub_eq_zero _ (uniformSimplexVec_mem B) hy]

/-- Multilinear expected payoff `∑ a, uPure p a * ∏ q, x q (a q)` of player `p` in a mixed game. -/
def mixedExtensionPayoff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ q, Fintype (A q)] (uPure : ι → (∀ q, A q) → ℝ) (p : ι)
    (x : ∀ q, EuclideanSpace ℝ (A q)) : ℝ :=
  ∑ a : ∀ q, A q, uPure p a * ∏ q, x q (a q)

/-- Definitional equality for `Papers.arxiv_2011_10682.mixedExtensionPayoff`. -/
theorem mixedExtensionPayoff_def {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ q, Fintype (A q)] (uPure : ι → (∀ q, A q) → ℝ) :
    mixedExtensionPayoff uPure = fun p x ↦ ∑ a : ∀ q, A q, uPure p a * ∏ q, x q (a q) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2011_10682.mixedExtensionPayoff`. -/
@[simp, grind =]
theorem mixedExtensionPayoff_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ q, Fintype (A q)] (uPure : ι → (∀ q, A q) → ℝ) (p : ι)
    (x : ∀ q, EuclideanSpace ℝ (A q)) :
    mixedExtensionPayoff uPure p x = ∑ a : ∀ q, A q, uPure p a * ∏ q, x q (a q) := by rfl

/-- Stacked payoff vector `U(x)` of a mixed-extension finite game, with coordinate `(p, i)` equal
to `mixedExtensionPayoff uPure p (Function.update (WithLp.ofLp x) p (EuclideanSpace.single i 1))`.
-/
noncomputable def mixedPayoffVec {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ q, Fintype (A q)] [∀ q, DecidableEq (A q)] (uPure : ι → (∀ q, A q) → ℝ)
    (x : PiLp 2 (fun q ↦ EuclideanSpace ℝ (A q))) : PiLp 2 (fun q ↦ EuclideanSpace ℝ (A q)) :=
  WithLp.toLp 2 (fun p ↦ WithLp.toLp 2 (fun i ↦
    mixedExtensionPayoff uPure p (Function.update (WithLp.ofLp x) p (EuclideanSpace.single i 1))))

/-- Definitional equality for `Papers.arxiv_2011_10682.mixedPayoffVec`. -/
theorem mixedPayoffVec_def {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ q, Fintype (A q)] [∀ q, DecidableEq (A q)] (uPure : ι → (∀ q, A q) → ℝ) :
    mixedPayoffVec uPure = fun x ↦ WithLp.toLp 2 (fun p ↦ WithLp.toLp 2 (fun i ↦
      mixedExtensionPayoff uPure p
        (Function.update (WithLp.ofLp x) p (EuclideanSpace.single i 1)))) := by rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2011_10682.mixedPayoffVec`. -/
@[simp, grind =]
theorem mixedPayoffVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ q, Fintype (A q)] [∀ q, DecidableEq (A q)] (uPure : ι → (∀ q, A q) → ℝ)
    (x : PiLp 2 (fun q ↦ EuclideanSpace ℝ (A q))) (p : ι) (i : A p) :
    mixedPayoffVec uPure x p i = mixedExtensionPayoff uPure p
      (Function.update (WithLp.ofLp x) p (EuclideanSpace.single i 1)) := by rfl

/-- Evaluating `mixedExtensionPayoff` at pure basis strategies recovers `uPure`. -/
theorem mixedExtensionPayoff_pure {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ q, Fintype (A q)] [∀ q, DecidableEq (A q)]
    (uPure : ι → (∀ q, A q) → ℝ) (p : ι) (a : ∀ q, A q) :
    mixedExtensionPayoff uPure p (fun q ↦ EuclideanSpace.single (a q) (1 : ℝ)) = uPure p a := by
  rw [mixedExtensionPayoff_apply, Finset.sum_eq_single a]
  · simp [EuclideanSpace.single]
  · intro b _ hba
    have hex : ∃ q, b q ≠ a q := by by_contra hall; push Not at hall; exact hba (funext hall)
    obtain ⟨q₀, hq₀⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp [EuclideanSpace.single, hq₀]), mul_zero]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma mixedPayoffVec_apply_eq_sum_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ q, Fintype (A q)] [∀ q, DecidableEq (A q)] (uPure : ι → (∀ q, A q) → ℝ)
    (x : PiLp 2 (fun q ↦ EuclideanSpace ℝ (A q))) (p : ι) (i : A p) :
    mixedPayoffVec uPure x p i = ∑ a : ∀ q, A q,
      if a p = i then uPure p a * ∏ q ∈ Finset.univ.erase p, x q (a q) else 0 := by
  rw [mixedPayoffVec_apply, mixedExtensionPayoff_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p), Function.update_self,
    Finset.prod_congr rfl fun q hq ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]]
  by_cases hap : a p = i <;> simp [EuclideanSpace.single, hap]

/-- Unilateral multilinear factorization `U^p(y; x^{-p}) = ⟨y, mixedPayoffVec uPure x p⟩`. -/
theorem mixedExtensionPayoff_update_eq_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ q, Fintype (A q)] [∀ q, DecidableEq (A q)] (uPure : ι → (∀ q, A q) → ℝ)
    (x : PiLp 2 (fun q ↦ EuclideanSpace ℝ (A q))) (p : ι) (y : EuclideanSpace ℝ (A p)) :
    mixedExtensionPayoff uPure p (Function.update (WithLp.ofLp x) p y) =
      inner ℝ y (mixedPayoffVec uPure x p) := by
  rw [PiLp.inner_apply, show (∑ i, inner ℝ (y i) (mixedPayoffVec uPure x p i)) =
      ∑ i, y i * ∑ a : ∀ q, A q,
        if a p = i then uPure p a * ∏ q ∈ Finset.univ.erase p, x q (a q) else 0 from
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Real.inner_apply, mixedPayoffVec_apply_eq_sum_erase, mul_comm]]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, mixedExtensionPayoff_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p), Function.update_self,
    Finset.prod_congr rfl fun q hq ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]]
  have hite : ∀ i : A p,
      y i * (if a p = i then uPure p a * ∏ q ∈ Finset.univ.erase p, x q (a q) else 0) =
      if a p = i then uPure p a * (y (a p) * ∏ q ∈ Finset.univ.erase p, x q (a q)) else 0 := by
    intro i; split_ifs with h <;> [subst h; skip] <;> ring
  simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Expected payoff inner-product formula `mixedExtensionPayoff uPure p x = ⟨x p, U^p(x)⟩`. -/
theorem mixedExtensionPayoff_eq_inner {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ q, Fintype (A q)] [∀ q, DecidableEq (A q)] (uPure : ι → (∀ q, A q) → ℝ)
    (x : PiLp 2 (fun q ↦ EuclideanSpace ℝ (A q))) (p : ι) :
    mixedExtensionPayoff uPure p (WithLp.ofLp x) = inner ℝ (x p) (mixedPayoffVec uPure x p) := by
  simpa only [Function.update_eq_self] using mixedExtensionPayoff_update_eq_inner uPure x p (x p)

/-- Own-action Riesz gradient of `mixedExtensionPayoff uPure p` equals `mixedPayoffVec uPure x p`.
-/
theorem hasGradientAt_mixedExtensionPayoff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ q, Fintype (A q)] [∀ q, DecidableEq (A q)] (uPure : ι → (∀ q, A q) → ℝ)
    (x : PiLp 2 (fun q ↦ EuclideanSpace ℝ (A q))) (p : ι) (y₀ : EuclideanSpace ℝ (A p)) :
    HasGradientAt (fun y ↦ mixedExtensionPayoff uPure p (Function.update (WithLp.ofLp x) p y))
      (mixedPayoffVec uPure x p) y₀ := by
  rw [hasGradientAt_iff_hasFDerivAt, show
    (fun y ↦ mixedExtensionPayoff uPure p (Function.update (WithLp.ofLp x) p y)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (A p)) (mixedPayoffVec uPure x p) by
    ext y; rw [mixedExtensionPayoff_update_eq_inner, InnerProductSpace.toDual_apply_apply,
      real_inner_comm]]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (A p)) (mixedPayoffVec uPure x p)).hasFDerivAt

/-- Equivalence of the payoff vector and the game pseudo-gradient:
`gamePseudogradient (mixedExtensionPayoff uPure) x = mixedPayoffVec uPure x`. -/
theorem gamePseudogradient_mixedExtensionPayoff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ q, Fintype (A q)] [∀ q, DecidableEq (A q)] (uPure : ι → (∀ q, A q) → ℝ)
    (x : PiLp 2 (fun q ↦ EuclideanSpace ℝ (A q))) :
    gamePseudogradient (mixedExtensionPayoff uPure) x = mixedPayoffVec uPure x := by
  ext p i
  rw [gamePseudogradient_apply, (hasGradientAt_mixedExtensionPayoff uPure x p (x p)).gradient]

/-- Every mixed extension of a finite game with nonempty action sets is a continuous concave game.
-/
theorem isContinuousConcaveGameOn_mixedExtensionPayoff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ q, Fintype (A q)] [∀ q, Nonempty (A q)] (uPure : ι → (∀ q, A q) → ℝ) :
    IsContinuousConcaveGameOn (mixedStrategySet A) (mixedExtensionPayoff uPure) := by
  classical
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun p x _ ↦ ?_,
    fun p x _ ↦ (hasGradientAt_mixedExtensionPayoff uPure x p (x p)).differentiableAt, ?_⟩
  · have h := isMirrorRegularizerOn_negEntropyRegularizer (A := A p)
    exact ⟨h.nonempty, h.isCompact, h.convex⟩
  · refine Continuous.continuousOn ?_
    simp_rw [mixedExtensionPayoff_apply]
    exact continuous_finsetSum _ fun a _ ↦ continuous_const.mul (continuous_finsetProd _ fun q _ ↦
      (PiLp.continuous_apply 2 (fun _ : A q ↦ ℝ) (a q)).comp (PiLp.continuous_apply 2 _ q))
  · refine ⟨(isMirrorRegularizerOn_negEntropyRegularizer (A := A p)).convex,
      fun _ _ _ _ _ _ _ _ _ ↦ ?_⟩
    simp only [mixedExtensionPayoff_update_eq_inner, inner_add_left, real_inner_smul_left,
      smul_eq_mul]; exact le_rfl
  · rw [funext (gamePseudogradient_mixedExtensionPayoff uPure)]
    let eOut := (PiLp.continuousLinearEquiv 2 ℝ (fun q ↦ EuclideanSpace ℝ (A q))).symm
    refine Continuous.continuousOn (eOut.continuous.comp (continuous_pi fun p ↦ ?_))
    let eIn := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : A p ↦ ℝ)).symm
    refine eIn.continuous.comp (continuous_pi fun i ↦ ?_)
    change Continuous fun x ↦ mixedPayoffVec uPure x p i
    rw [funext fun x ↦ mixedPayoffVec_apply_eq_sum_erase uPure x p i]
    refine continuous_finsetSum _ fun a _ ↦ ?_
    by_cases hap : a p = i
    · simp only [hap, ↓reduceIte]
      exact continuous_const.mul (continuous_finsetProd _ fun q _ ↦
        (PiLp.continuous_apply 2 (fun _ : A q ↦ ℝ) (a q)).comp (PiLp.continuous_apply 2 _ q))
    · simp only [hap, ↓reduceIte]; exact continuous_const

/-- Nash equilibrium existence for mixed extensions of finite games in `PiLp 2`. -/
theorem exists_isNashEquilibriumOn_mixedExtensionPayoff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ q, Fintype (A q)] [∀ q, Nonempty (A q)] (uPure : ι → (∀ q, A q) → ℝ) :
    ∃ xStar : PiLp 2 (fun q ↦ EuclideanSpace ℝ (A q)),
      IsNashEquilibriumOn (mixedStrategySet A) (mixedExtensionPayoff uPure) (WithLp.ofLp xStar) :=
  exists_isNashEquilibriumOn_of_isContinuousConcaveGameOn
    (isContinuousConcaveGameOn_mixedExtensionPayoff uPure)

/-- Every `μ`-hypomonotone (`0 ≤ μ`) operator on `piLpStrategySet (mixedStrategySet A)` is
`μ`-relatively hypomonotone on `intrinsicInterior` with respect to negative Shannon entropy. -/
theorem isRelHypoMonotoneGameOn_negEntropy_of_mixed {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ p, Fintype (A p)] [∀ p, Nonempty (A p)] {μ : ℝ}
    {U : PiLp 2 (fun p ↦ EuclideanSpace ℝ (A p)) → PiLp 2 (fun p ↦ EuclideanSpace ℝ (A p))}
    (hU : IsHypoMonotoneGameOn (piLpStrategySet (mixedStrategySet A)) μ U) (hμ : 0 ≤ μ) :
    IsRelHypoMonotoneGameOn (intrinsicInterior ℝ (piLpStrategySet (mixedStrategySet A))) μ
      (productRegularizer fun _ ↦ negEntropyRegularizer) U := by
  have hϑ : ∀ p, IsMirrorRegularizerOn (mixedStrategySet A p) 1 negEntropyRegularizer :=
    fun _ ↦ isMirrorRegularizerOn_negEntropyRegularizer
  simpa only [div_one] using hU.isRelHypoMonotoneGameOn hμ intrinsicInterior_subset one_pos
    (isMirrorRegularizerOn_productRegularizer hϑ one_pos).strongConvexOn fun x hx ↦ by
      rw [intrinsicInterior_piLpStrategySet, mem_piLpStrategySet_iff] at hx
      exact differentiableAt_productRegularizer fun p ↦
        (isSteepRegularizerOn_negEntropyRegularizer (A := A p)).1 (x p) (hx p)

/-- Equivalence of Euclidean-regularizer relative hypomonotonicity and `μ`-hypomonotonicity on
`piLpStrategySet (mixedStrategySet A)`. -/
theorem isRelHypoMonotoneGameOn_euclidean_of_mixed_iff {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ p, Fintype (A p)] {μ : ℝ}
    {U : PiLp 2 (fun p ↦ EuclideanSpace ℝ (A p)) → PiLp 2 (fun p ↦ EuclideanSpace ℝ (A p))} :
    IsRelHypoMonotoneGameOn (piLpStrategySet (mixedStrategySet A)) μ
      (productRegularizer fun _ ↦ euclideanRegularizer) U ↔
      IsHypoMonotoneGameOn (piLpStrategySet (mixedStrategySet A)) μ U := by
  rw [isRelHypoMonotoneGameOn_iff, isHypoMonotoneGameOn_iff]
  refine forall₄_congr fun x _ y _ ↦ ?_
  rw [bregmanDivergence_productRegularizer_euclideanRegularizer,
    bregmanDivergence_productRegularizer_euclideanRegularizer, norm_sub_rev y x]; ring_nf

/-- Every `μ`-hypomonotone operator on `piLpStrategySet (mixedStrategySet A)` is `μ`-relatively
hypomonotone with respect to the product Euclidean regularizer. -/
theorem isRelHypoMonotoneGameOn_euclidean_of_mixed {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ p, Fintype (A p)] {μ : ℝ}
    {U : PiLp 2 (fun p ↦ EuclideanSpace ℝ (A p)) → PiLp 2 (fun p ↦ EuclideanSpace ℝ (A p))}
    (hU : IsHypoMonotoneGameOn (piLpStrategySet (mixedStrategySet A)) μ U) :
    IsRelHypoMonotoneGameOn (piLpStrategySet (mixedStrategySet A)) μ
      (productRegularizer fun _ ↦ euclideanRegularizer) U :=
  isRelHypoMonotoneGameOn_euclidean_of_mixed_iff.mpr hU

end MixedExtensionGames

/-! ### Section 2: Three-Player Network Zero-Sum Matching Pennies Game -/

section NetworkMatchingPennies

private def fin2PiEquiv (B : Type*) : (B × B) ≃ (Fin 2 → B) where
  toFun q := ![q.1, q.2]
  invFun a := (a 0, a 1)
  left_inv _ := rfl
  right_inv a := by ext i; fin_cases i <;> rfl

@[simp]
private lemma fin2PiEquiv_apply {B : Type*} (q : B × B) : fin2PiEquiv B q = ![q.1, q.2] := rfl

private def fin3PiEquiv (B : Type*) : (B × B × B) ≃ (Fin 3 → B) where
  toFun q := ![q.1, q.2.1, q.2.2]
  invFun a := (a 0, a 1, a 2)
  left_inv _ := rfl
  right_inv a := by ext i; fin_cases i <;> rfl

@[simp]
private lemma fin3PiEquiv_apply {B : Type*} (q : B × B × B) :
    fin3PiEquiv B q = ![q.1, q.2.1, q.2.2] := rfl

/-- Strategy family `p ↦ euclideanSimplex (Fin 2)` for three-player network Matching Pennies. -/
@[expose] def networkMPStrategySet : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) :=
  mixedStrategySet (fun _ : Fin 3 ↦ Fin 2)

/-- Definitional equality for `Papers.arxiv_2011_10682.networkMPStrategySet`. -/
theorem networkMPStrategySet_def :
    networkMPStrategySet = mixedStrategySet (fun _ : Fin 3 ↦ Fin 2) := by rfl

/-- Playerwise evaluation of `Papers.arxiv_2011_10682.networkMPStrategySet`. -/
@[simp, grind =]
theorem networkMPStrategySet_apply (p : Fin 3) :
    networkMPStrategySet p = euclideanSimplex (Fin 2) := by rfl

/-- Weighted Matching Pennies payoff matrix `Matrix.of ![![k, -k], ![-k, k]]`. -/
def mpEdgeMatrix (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![k, -k], ![-k, k]]

/-- Definitional equality for `Papers.arxiv_2011_10682.mpEdgeMatrix`. -/
theorem mpEdgeMatrix_def (k : ℝ) : mpEdgeMatrix k = Matrix.of ![![k, -k], ![-k, k]] := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2011_10682.mpEdgeMatrix`. -/
@[simp, grind =]
theorem mpEdgeMatrix_apply (k : ℝ) (i j : Fin 2) :
    mpEdgeMatrix k i j = (![![k, -k], ![-k, k]] : Fin 2 → Fin 2 → ℝ) i j := by rfl

/-- Symmetry `(mpEdgeMatrix k)ᵀ = mpEdgeMatrix k`. -/
theorem transpose_mpEdgeMatrix (k : ℝ) : (mpEdgeMatrix k).transpose = mpEdgeMatrix k := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Pure-strategy payoff of the three-player network zero-sum Matching Pennies game. -/
def networkMPPurePayoff (p : Fin 3) (a : Fin 3 → Fin 2) : ℝ :=
  match p with
  | 0 => mpEdgeMatrix 1 (a 0) (a 1) + mpEdgeMatrix 2 (a 0) (a 2)
  | 1 => -mpEdgeMatrix 1 (a 1) (a 0) + mpEdgeMatrix 3 (a 1) (a 2)
  | 2 => -mpEdgeMatrix 2 (a 2) (a 0) - mpEdgeMatrix 3 (a 2) (a 1)

/-- Definitional equality for `Papers.arxiv_2011_10682.networkMPPurePayoff`. -/
theorem networkMPPurePayoff_def :
    networkMPPurePayoff = fun p a ↦ match p with
      | 0 => mpEdgeMatrix 1 (a 0) (a 1) + mpEdgeMatrix 2 (a 0) (a 2)
      | 1 => -mpEdgeMatrix 1 (a 1) (a 0) + mpEdgeMatrix 3 (a 1) (a 2)
      | 2 => -mpEdgeMatrix 2 (a 2) (a 0) - mpEdgeMatrix 3 (a 2) (a 1) := by rfl

/-- Mixed pairwise bilinear payoff of the three-player network zero-sum Matching Pennies game. -/
noncomputable def networkMPPayoff (p : Fin 3) (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  match p with
  | 0 => inner ℝ (x 0) (WithLp.toLp 2 (mpEdgeMatrix 1 *ᵥ WithLp.ofLp (x 1))) +
      inner ℝ (x 0) (WithLp.toLp 2 (mpEdgeMatrix 2 *ᵥ WithLp.ofLp (x 2)))
  | 1 => inner ℝ (x 1) (WithLp.toLp 2 ((-mpEdgeMatrix 1) *ᵥ WithLp.ofLp (x 0))) +
      inner ℝ (x 1) (WithLp.toLp 2 (mpEdgeMatrix 3 *ᵥ WithLp.ofLp (x 2)))
  | 2 => inner ℝ (x 2) (WithLp.toLp 2 ((-mpEdgeMatrix 2) *ᵥ WithLp.ofLp (x 0))) +
      inner ℝ (x 2) (WithLp.toLp 2 ((-mpEdgeMatrix 3) *ᵥ WithLp.ofLp (x 1)))

/-- Definitional equality for `Papers.arxiv_2011_10682.networkMPPayoff`. -/
theorem networkMPPayoff_def :
    networkMPPayoff = fun p x ↦ match p with
      | 0 => inner ℝ (x 0) (WithLp.toLp 2 (mpEdgeMatrix 1 *ᵥ WithLp.ofLp (x 1))) +
          inner ℝ (x 0) (WithLp.toLp 2 (mpEdgeMatrix 2 *ᵥ WithLp.ofLp (x 2)))
      | 1 => inner ℝ (x 1) (WithLp.toLp 2 ((-mpEdgeMatrix 1) *ᵥ WithLp.ofLp (x 0))) +
          inner ℝ (x 1) (WithLp.toLp 2 (mpEdgeMatrix 3 *ᵥ WithLp.ofLp (x 2)))
      | 2 => inner ℝ (x 2) (WithLp.toLp 2 ((-mpEdgeMatrix 2) *ᵥ WithLp.ofLp (x 0))) +
          inner ℝ (x 2) (WithLp.toLp 2 ((-mpEdgeMatrix 3) *ᵥ WithLp.ofLp (x 1))) := by rfl

/-- Player `0` evaluation of `Papers.arxiv_2011_10682.networkMPPayoff`. -/
@[simp, grind =]
theorem networkMPPayoff_zero (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    networkMPPayoff 0 x = inner ℝ (x 0) (WithLp.toLp 2 (mpEdgeMatrix 1 *ᵥ WithLp.ofLp (x 1))) +
      inner ℝ (x 0) (WithLp.toLp 2 (mpEdgeMatrix 2 *ᵥ WithLp.ofLp (x 2))) := by rfl

/-- Player `1` evaluation of `Papers.arxiv_2011_10682.networkMPPayoff`. -/
@[simp, grind =]
theorem networkMPPayoff_one (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    networkMPPayoff 1 x = inner ℝ (x 1) (WithLp.toLp 2 ((-mpEdgeMatrix 1) *ᵥ WithLp.ofLp (x 0))) +
      inner ℝ (x 1) (WithLp.toLp 2 (mpEdgeMatrix 3 *ᵥ WithLp.ofLp (x 2))) := by rfl

/-- Player `2` evaluation of `Papers.arxiv_2011_10682.networkMPPayoff`. -/
@[simp, grind =]
theorem networkMPPayoff_two (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    networkMPPayoff 2 x = inner ℝ (x 2) (WithLp.toLp 2 ((-mpEdgeMatrix 2) *ᵥ WithLp.ofLp (x 0))) +
      inner ℝ (x 2) (WithLp.toLp 2 ((-mpEdgeMatrix 3) *ᵥ WithLp.ofLp (x 1))) := by rfl

/-- Zero-sum property `∑ p, networkMPPayoff p x = 0` across all three players. -/
theorem sum_networkMPPayoff (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    ∑ p : Fin 3, networkMPPayoff p x = 0 := by
  rw [Fin.sum_univ_three]; simp [PiLp.inner_apply, Fin.sum_univ_two, mulVec, dotProduct]; ring

/-- On `Set.pi Set.univ networkMPStrategySet`, `networkMPPayoff` agrees with
`mixedExtensionPayoff networkMPPurePayoff`. -/
theorem networkMPPayoff_eq_mixedExtensionPayoff {x : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Set.pi Set.univ networkMPStrategySet) (p : Fin 3) :
    networkMPPayoff p x = mixedExtensionPayoff networkMPPurePayoff p x := by
  have hs : ∀ q : Fin 3, x q 1 = 1 - x q 0 := fun q ↦ by
    have hq : x q 0 + x q 1 = 1 := by
      simpa [Fin.sum_univ_two] using (mem_euclideanSimplex_iff.mp (hx q trivial)).2
    linarith
  rw [mixedExtensionPayoff_apply, ← (fin3PiEquiv (Fin 2)).sum_comp]
  fin_cases p <;>
    simp [Fintype.sum_prod_type, networkMPPurePayoff_def, PiLp.inner_apply,
      Fin.sum_univ_two, Fin.prod_univ_three, mulVec, dotProduct, hs 0, hs 1, hs 2] <;> ring

private noncomputable def networkMPLinearMap :
    PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
      PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) where
  toFun x := WithLp.toLp 2 ![
    WithLp.toLp 2 (mpEdgeMatrix 1 *ᵥ WithLp.ofLp (x 1) + mpEdgeMatrix 2 *ᵥ WithLp.ofLp (x 2)),
    WithLp.toLp 2 ((-mpEdgeMatrix 1) *ᵥ WithLp.ofLp (x 0) + mpEdgeMatrix 3 *ᵥ WithLp.ofLp (x 2)),
    WithLp.toLp 2 ((-mpEdgeMatrix 2) *ᵥ WithLp.ofLp (x 0) + (-mpEdgeMatrix 3) *ᵥ WithLp.ofLp (x 1))]
  map_add' x y := by
    ext p i; fin_cases p <;> fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  map_smul' c x := by
    ext p i; fin_cases p <;> fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Skew-symmetric block-matrix linear operator `Φ` for three-player network Matching Pennies. -/
noncomputable def networkMPOperator :
    PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) :=
  networkMPLinearMap.toContinuousLinearMap

/-- Definitional equality for `Papers.arxiv_2011_10682.networkMPOperator`. -/
theorem networkMPOperator_def (x : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2))) :
    networkMPOperator x = WithLp.toLp 2 ![
      WithLp.toLp 2 (mpEdgeMatrix 1 *ᵥ WithLp.ofLp (x 1) + mpEdgeMatrix 2 *ᵥ WithLp.ofLp (x 2)),
      WithLp.toLp 2 ((-mpEdgeMatrix 1) *ᵥ WithLp.ofLp (x 0) + mpEdgeMatrix 3 *ᵥ WithLp.ofLp (x 2)),
      WithLp.toLp 2 ((-mpEdgeMatrix 2) *ᵥ WithLp.ofLp (x 0) +
        (-mpEdgeMatrix 3) *ᵥ WithLp.ofLp (x 1))] := by rfl

/-- Player `0` block of `Papers.arxiv_2011_10682.networkMPOperator`. -/
@[simp, grind =]
theorem networkMPOperator_zero (x : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2))) :
    networkMPOperator x 0 = WithLp.toLp 2
      (mpEdgeMatrix 1 *ᵥ WithLp.ofLp (x 1) + mpEdgeMatrix 2 *ᵥ WithLp.ofLp (x 2)) := by rfl

/-- Player `1` block of `Papers.arxiv_2011_10682.networkMPOperator`. -/
@[simp, grind =]
theorem networkMPOperator_one (x : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2))) :
    networkMPOperator x 1 = WithLp.toLp 2
      ((-mpEdgeMatrix 1) *ᵥ WithLp.ofLp (x 0) + mpEdgeMatrix 3 *ᵥ WithLp.ofLp (x 2)) := by rfl

/-- Player `2` block of `Papers.arxiv_2011_10682.networkMPOperator`. -/
@[simp, grind =]
theorem networkMPOperator_two (x : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2))) :
    networkMPOperator x 2 = WithLp.toLp 2
      ((-mpEdgeMatrix 2) *ᵥ WithLp.ofLp (x 0) + (-mpEdgeMatrix 3) *ᵥ WithLp.ofLp (x 1)) := by rfl

private lemma hasGradientAt_networkMPPayoff
    (x : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)))
    (p : Fin 3) (y₀ : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y ↦ networkMPPayoff p (Function.update (WithLp.ofLp x) p y))
      (networkMPOperator x p) y₀ := by
  rw [hasGradientAt_iff_hasFDerivAt, show
    (fun y ↦ networkMPPayoff p (Function.update (WithLp.ofLp x) p y)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (networkMPOperator x p) by
    ext y; rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    fin_cases p <;> simp [inner_add_right]]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (networkMPOperator x p)).hasFDerivAt

/-- Closed-form pseudo-gradient `gamePseudogradient networkMPPayoff x = networkMPOperator x`. -/
theorem gamePseudogradient_networkMPPayoff
    (x : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2))) :
    gamePseudogradient networkMPPayoff x = networkMPOperator x := by
  ext p i; rw [gamePseudogradient_apply, (hasGradientAt_networkMPPayoff x p (x p)).gradient]

/-- Skew-symmetry `⟨networkMPOperator x, y⟩ = -⟨x, networkMPOperator y⟩` (`Φ + Φᵀ = 0`). -/
theorem inner_networkMPOperator_skew (x y : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2))) :
    inner ℝ (networkMPOperator x) y = -inner ℝ x (networkMPOperator y) := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two, mulVec, dotProduct]; ring

/-- Quadratic form vanishing `⟨networkMPOperator x, x⟩ = 0`. -/
theorem inner_networkMPOperator_self (x : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2))) :
    inner ℝ (networkMPOperator x) x = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two, mulVec, dotProduct]; ring

/-- Global null monotonicity of `gamePseudogradient networkMPPayoff` on `Set.univ`. -/
theorem isNullMonotoneGameOn_networkMP :
    IsNullMonotoneGameOn Set.univ (gamePseudogradient networkMPPayoff) := fun x _ y _ ↦ by
  rw [gamePseudogradient_networkMPPayoff, gamePseudogradient_networkMPPayoff, ← map_sub]
  exact inner_networkMPOperator_self (x - y)

/-- Null monotonicity of `gamePseudogradient networkMPPayoff` on `piLpStrategySet`. -/
theorem isNullMonotoneGameOn_piLp_networkMP :
    IsNullMonotoneGameOn (piLpStrategySet networkMPStrategySet)
      (gamePseudogradient networkMPPayoff) :=
  fun x _ y _ ↦ isNullMonotoneGameOn_networkMP x (mem_univ x) y (mem_univ y)

/-- Global Lipschitz continuity of `gamePseudogradient networkMPPayoff`. -/
theorem lipschitzWith_gamePseudogradient_networkMPPayoff :
    LipschitzWith ‖networkMPOperator‖₊ (gamePseudogradient networkMPPayoff) := by
  rw [funext gamePseudogradient_networkMPPayoff]; exact networkMPOperator.lipschitzWith

/-- Continuous concave game structure of `networkMPPayoff` on `networkMPStrategySet`. -/
theorem isContinuousConcaveGameOn_networkMPPayoff :
    IsContinuousConcaveGameOn networkMPStrategySet networkMPPayoff := by
  have hG := isContinuousConcaveGameOn_mixedExtensionPayoff networkMPPurePayoff
  refine ⟨hG.1, fun p ↦ (hG.2.1 p).congr fun x hx ↦
      networkMPPayoff_eq_mixedExtensionPayoff (fun q _ ↦ mem_piLpStrategySet_iff.mp hx q) p,
    fun p x _ ↦ ⟨(hG.1 p).2.2, fun _ _ _ _ _ _ _ _ _ ↦ ?_⟩,
    fun p x _ ↦ (hasGradientAt_networkMPPayoff x p (x p)).differentiableAt,
    lipschitzWith_gamePseudogradient_networkMPPayoff.continuous.continuousOn⟩
  have hlin : ∀ y, networkMPPayoff p (Function.update (WithLp.ofLp x) p y) =
      inner ℝ y (networkMPOperator x p) := fun y ↦ by fin_cases p <;> simp [inner_add_right]
  simp only [hlin, inner_add_left, real_inner_smul_left, smul_eq_mul]; exact le_rfl

/-- Potential-freeness of the three-player network Matching Pennies game. -/
theorem not_exists_isExactPotentialOn_networkMPPayoff :
    ¬ ∃ Φ : (Fin 3 → EuclideanSpace ℝ (Fin 2)) → ℝ,
      IsExactPotentialOn networkMPStrategySet networkMPPayoff Φ := by
  rintro ⟨Φ, hΦ⟩
  have hcyc := hΦ.fourCycle (x := fun _ ↦ EuclideanSpace.single 0 1)
    (fun _ _ ↦ single_mem_euclideanSimplex 0) (i := 0) (j := 1) (by decide)
    (single_mem_euclideanSimplex 1) (single_mem_euclideanSimplex 1)
  simp [EuclideanSpace.single, PiLp.inner_apply] at hcyc; norm_num at hcyc

/-- Uniform strategy profile `x^\star_p = (1 / 2, 1 / 2)` for network Matching Pennies. -/
noncomputable def networkMPUniformNE : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 (fun _ ↦ uniformSimplexVec (Fin 2))

/-- Definitional equality for `Papers.arxiv_2011_10682.networkMPUniformNE`. -/
theorem networkMPUniformNE_def :
    networkMPUniformNE = WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 fun _ ↦ (2 : ℝ)⁻¹) := by rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2011_10682.networkMPUniformNE`. -/
@[simp, grind =]
theorem networkMPUniformNE_apply (p : Fin 3) (i : Fin 2) :
    networkMPUniformNE p i = (1 / 2 : ℝ) := by simp [networkMPUniformNE_def]

/-- Initial dual state `z^p(0) = (1, 2)` for the network Matching Pennies simulation. -/
noncomputable def networkMPInitDual : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 2])

/-- Definitional equality for `Papers.arxiv_2011_10682.networkMPInitDual`. -/
theorem networkMPInitDual_def :
    networkMPInitDual = WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 2]) := by rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2011_10682.networkMPInitDual`. -/
@[simp, grind =]
theorem networkMPInitDual_apply (p : Fin 3) (i : Fin 2) :
    networkMPInitDual p i = (![(1 : ℝ), 2] : Fin 2 → ℝ) i := by rfl

/-- `networkMPOperator` vanishes at `networkMPUniformNE`. -/
@[simp]
theorem networkMPOperator_networkMPUniformNE : networkMPOperator networkMPUniformNE = 0 := by
  ext p i; fin_cases p <;> fin_cases i <;>
    simp [networkMPOperator_def, mulVec, dotProduct, Fin.sum_univ_two]

/-- `networkMPUniformNE` is an interior Nash equilibrium of `networkMPPayoff`. -/
theorem isInteriorNashEquilibriumOn_networkMPUniformNE :
    IsInteriorNashEquilibriumOn networkMPStrategySet networkMPPayoff networkMPUniformNE := by
  rw [isInteriorNashEquilibriumOn_iff, intrinsicInterior_piLpStrategySet, mem_piLpStrategySet_iff,
    isNashEquilibriumOn_iff_inner_gamePseudogradient_nonpos
      isContinuousConcaveGameOn_networkMPPayoff]
  refine ⟨fun _ ↦ uniformSimplexVec_mem_intrinsicInterior (Fin 2),
    mem_piLpStrategySet_iff.mpr fun _ ↦ uniformSimplexVec_mem (Fin 2), fun x _ ↦ ?_⟩
  rw [gamePseudogradient_networkMPPayoff, networkMPOperator_networkMPUniformNE, inner_zero_right]

/-- `networkMPUniformNE` is a Nash equilibrium of `networkMPPayoff` on `networkMPStrategySet`. -/
theorem isNashEquilibriumOn_networkMPUniformNE :
    IsNashEquilibriumOn networkMPStrategySet networkMPPayoff (WithLp.ofLp networkMPUniformNE) :=
  isInteriorNashEquilibriumOn_networkMPUniformNE.2

/-- Perturbed NE coincidence under softmax: `networkMPUniformNE` is a DMD fixed point for `ε > 0`.
-/
theorem isDMDFixedPt_networkMP_negEntropy {ε : ℝ} (hε : 0 < ε) :
    IsDMDFixedPt networkMPStrategySet ε (fun _ ↦ negEntropyRegularizer)
      (gamePseudogradient networkMPPayoff) networkMPUniformNE := by
  rw [isDMDFixedPt_iff, gamePseudogradient_networkMPPayoff, networkMPOperator_networkMPUniformNE]
  ext p i
  rw [productMirrorMap_apply, networkMPStrategySet_apply,
    show (0 : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2))) p =
      WithLp.toLp 2 (fun _ : Fin 2 ↦ (0 : ℝ)) by ext; rfl,
    mirrorMap_negEntropy_const_eq_uniform hε 0]; rfl

/-- Perturbed NE coincidence under Euclidean projection for all `ε > 0`. -/
theorem isDMDFixedPt_networkMP_euclidean {ε : ℝ} (hε : 0 < ε) :
    IsDMDFixedPt networkMPStrategySet ε (fun _ ↦ euclideanRegularizer)
      (gamePseudogradient networkMPPayoff) networkMPUniformNE := by
  rw [isDMDFixedPt_iff, gamePseudogradient_networkMPPayoff, networkMPOperator_networkMPUniformNE]
  ext p i
  rw [productMirrorMap_apply, networkMPStrategySet_apply,
    show (0 : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2))) p =
      WithLp.toLp 2 (fun _ : Fin 2 ↦ (0 : ℝ)) by ext; rfl,
    mirrorMap_euclidean_const_eq_uniform hε 0]; rfl

/-- Global `O(e^{-γ t})` convergence of softmax DMD to `networkMPUniformNE` for `ε, γ > 0`. -/
theorem networkMP_dmd_softmax_convergence {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    {z : ℝ → PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2))}
    (hz : IsDMDSolution networkMPStrategySet ε γ (fun _ ↦ negEntropyRegularizer)
      (gamePseudogradient networkMPPayoff) z) :
    (∃! xBar, IsDMDFixedPt networkMPStrategySet ε (fun _ ↦ negEntropyRegularizer)
      (gamePseudogradient networkMPPayoff) xBar) ∧
    (∀ t ≥ 0, ‖networkMPUniformNE -
        productMirrorMap networkMPStrategySet ε (fun _ ↦ negEntropyRegularizer) (z t)‖ ^ 2 ≤
      2 * Real.exp (-(γ * t)) * bregmanDivergence (productRegularizer fun _ ↦ negEntropyRegularizer)
        networkMPUniformNE
        (productMirrorMap networkMPStrategySet ε (fun _ ↦ negEntropyRegularizer) (z 0))) ∧
    Tendsto (fun t ↦ productMirrorMap networkMPStrategySet ε (fun _ ↦ negEntropyRegularizer) (z t))
      atTop (𝓝 networkMPUniformNE) := by
  have hϑ : ∀ p, IsMirrorRegularizerOn (networkMPStrategySet p) 1 negEntropyRegularizer :=
    fun _ ↦ isMirrorRegularizerOn_negEntropyRegularizer
  have hsteep : ∀ p, IsSteepRegularizerOn (networkMPStrategySet p) negEntropyRegularizer :=
    fun _ ↦ isSteepRegularizerOn_negEntropyRegularizer
  have hrel := isRelHypoMonotoneGameOn_negEntropy_of_mixed
    isNullMonotoneGameOn_piLp_networkMP.isHypoMonotoneGameOn_zero le_rfl
  have hfix := isDMDFixedPt_networkMP_negEntropy hε
  refine ⟨existsUnique_isDMDFixedPt_of_isRelHypoMonotoneGameOn_of_isSteepRegularizerOn hϑ one_pos
      hε hsteep Subset.rfl lipschitzWith_gamePseudogradient_networkMPPayoff.continuous.continuousOn
      hε hrel, fun t ht ↦ ?_,
    dmd_tendsto_of_isSteepRegularizerOn hϑ one_pos hε hγ hsteep Subset.rfl hε hrel hz hfix⟩
  simpa only [inv_one, mul_one] using dmd_rate_norm_sq_null_monotone_of_isSteepRegularizerOn hϑ
    one_pos hε hγ hsteep Subset.rfl hrel hz hfix ht

/-- Global `O(e^{-γ t})` convergence of Euclidean-projection DMD to `networkMPUniformNE`. -/
theorem networkMP_dmd_euclidean_convergence {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    {z : ℝ → PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2))}
    (hz : IsDMDSolution networkMPStrategySet ε γ (fun _ ↦ euclideanRegularizer)
      (gamePseudogradient networkMPPayoff) z) :
    (∃! xBar, IsDMDFixedPt networkMPStrategySet ε (fun _ ↦ euclideanRegularizer)
      (gamePseudogradient networkMPPayoff) xBar) ∧
    (∀ t ≥ 0, ‖networkMPUniformNE -
        productMirrorMap networkMPStrategySet ε (fun _ ↦ euclideanRegularizer) (z t)‖ ^ 2 ≤
      2 * ε⁻¹ * Real.exp (-(γ * t)) * ∑ p : Fin 3, bregmanDivergence
        (mirrorConj (networkMPStrategySet p) ε euclideanRegularizer) (z 0 p) 0) ∧
    (∀ t ≥ 0, (∀ s ∈ Icc 0 t,
        productMirrorMap networkMPStrategySet ε (fun _ ↦ euclideanRegularizer) (z s) ∈
          intrinsicInterior ℝ (piLpStrategySet networkMPStrategySet)) →
      ‖networkMPUniformNE -
        productMirrorMap networkMPStrategySet ε (fun _ ↦ euclideanRegularizer) (z t)‖ ^ 2 ≤
      Real.exp (-(γ * t)) * ‖networkMPUniformNE -
        productMirrorMap networkMPStrategySet ε (fun _ ↦ euclideanRegularizer) (z 0)‖ ^ 2) ∧
    Tendsto (fun t ↦ productMirrorMap networkMPStrategySet ε (fun _ ↦ euclideanRegularizer) (z t))
      atTop (𝓝 networkMPUniformNE) := by
  have hϑ : ∀ p, IsMirrorRegularizerOn (networkMPStrategySet p) 1 euclideanRegularizer :=
    fun _ ↦ isMirrorRegularizerOn_simplex_euclidean (Fin 2)
  have hrel := isRelHypoMonotoneGameOn_euclidean_of_mixed
    isNullMonotoneGameOn_piLp_networkMP.isHypoMonotoneGameOn_zero
  have hfix := isDMDFixedPt_networkMP_euclidean hε
  have hxBar : networkMPUniformNE ∈ piLpStrategySet networkMPStrategySet :=
    mem_piLpStrategySet_iff.mpr fun _ ↦ uniformSimplexVec_mem (Fin 2)
  refine ⟨⟨networkMPUniformNE, hfix, fun y hy ↦
      eq_of_isDMDFixedPt_of_isRelHypoMonotoneGameOn hϑ one_pos hε hε hrel
        ((isDMDFixedPt_iff.mp hy) ▸ productMirrorMap_mem hϑ hε _) hxBar hy hfix
        (fun _ ↦ differentiableAt_euclideanRegularizer _)
        (fun _ ↦ differentiableAt_euclideanRegularizer _)⟩,
    fun t ht ↦ ?_, fun t ht hint ↦ ?_,
    dmd_tendsto_of_nonneg_hypo hϑ one_pos hε hγ le_rfl hε hrel hz hfix hxBar
      (fun _ ↦ differentiableAt_euclideanRegularizer) (fun _ _ ↦ productMirrorMap_mem hϑ hε _)⟩
  · have hbd := dmd_rate_norm_sq_of_nonneg_hypo hϑ one_pos hε hγ le_rfl hε hrel hz hfix hxBar
      (fun _ ↦ differentiableAt_euclideanRegularizer) ht (fun _ _ ↦ productMirrorMap_mem hϑ hε _)
    rwa [one_mul, show γ * (ε - 0) * ε⁻¹ * t = γ * t by field_simp [hε.ne']; ring,
      gamePseudogradient_networkMPPayoff, networkMPOperator_networkMPUniformNE] at hbd
  · have hbd := dmd_rate_norm_sq_null_monotone_of_mem_intrinsicInterior hϑ one_pos hε hγ hrel hz
      hfix hxBar (fun _ ↦ differentiableAt_euclideanRegularizer _) ht
      (fun s hs ↦ ⟨productMirrorMap_mem hϑ hε _, hint s hs⟩)
      (fun _ _ _ ↦ differentiableAt_euclideanRegularizer _)
    rw [bregmanDivergence_productRegularizer_euclideanRegularizer] at hbd; linarith

/-- Simulation specialization (`γ = 1, ε = 1, z(0) = networkMPInitDual`) for softmax and Euclidean
DMD in network Matching Pennies. -/
theorem networkMP_dmd_simulation_rates :
    Tendsto (fun t ↦ productMirrorMap networkMPStrategySet 1 (fun _ ↦ negEntropyRegularizer)
        (dmdSolution networkMPStrategySet 1 1 (fun _ ↦ negEntropyRegularizer)
          (gamePseudogradient networkMPPayoff) (fun _ ↦ isMirrorRegularizerOn_negEntropyRegularizer)
          one_pos one_pos lipschitzWith_gamePseudogradient_networkMPPayoff networkMPInitDual t))
      atTop (𝓝 networkMPUniformNE) ∧
    Tendsto (fun t ↦ productMirrorMap networkMPStrategySet 1 (fun _ ↦ euclideanRegularizer)
        (dmdSolution networkMPStrategySet 1 1 (fun _ ↦ euclideanRegularizer)
          (gamePseudogradient networkMPPayoff)
          (fun _ ↦ isMirrorRegularizerOn_simplex_euclidean (Fin 2))
          one_pos one_pos lipschitzWith_gamePseudogradient_networkMPPayoff networkMPInitDual t))
      atTop (𝓝 networkMPUniformNE) :=
  ⟨(networkMP_dmd_softmax_convergence one_pos one_pos
      (isDMDSolution_dmdSolution _ one_pos one_pos
        lipschitzWith_gamePseudogradient_networkMPPayoff networkMPInitDual)).2.2,
    (networkMP_dmd_euclidean_convergence one_pos one_pos
      (isDMDSolution_dmdSolution _ one_pos one_pos
        lipschitzWith_gamePseudogradient_networkMPPayoff networkMPInitDual)).2.2.2⟩

/-- Undiscounted softmax Mirror Descent from `networkMPInitDual` conserves a strictly positive KL
divergence to `networkMPUniformNE` and therefore fails to converge. -/
theorem networkMP_md_softmax_not_tendsto :
    let z := mdSolution networkMPStrategySet 1 1 (fun _ ↦ negEntropyRegularizer)
      (gamePseudogradient networkMPPayoff) (fun _ ↦ isMirrorRegularizerOn_negEntropyRegularizer)
      one_pos one_pos lipschitzWith_gamePseudogradient_networkMPPayoff networkMPInitDual
    (∀ t ≥ 0, bregmanDivergence (productRegularizer fun _ ↦ negEntropyRegularizer)
        networkMPUniformNE
        (productMirrorMap networkMPStrategySet 1 (fun _ ↦ negEntropyRegularizer) (z t)) =
      bregmanDivergence (productRegularizer fun _ ↦ negEntropyRegularizer) networkMPUniformNE
        (productMirrorMap networkMPStrategySet 1 (fun _ ↦ negEntropyRegularizer)
          networkMPInitDual)) ∧
    ¬ Tendsto (fun t ↦ productMirrorMap networkMPStrategySet 1 (fun _ ↦ negEntropyRegularizer)
        (z t)) atTop (𝓝 networkMPUniformNE) := by
  intro z
  have hϑ : ∀ p, IsMirrorRegularizerOn (networkMPStrategySet p) 1 negEntropyRegularizer :=
    fun _ ↦ isMirrorRegularizerOn_negEntropyRegularizer
  have hsteep : ∀ p, IsSteepRegularizerOn (networkMPStrategySet p) negEntropyRegularizer :=
    fun _ ↦ isSteepRegularizerOn_negEntropyRegularizer
  have hrest : IsMDRestPoint networkMPStrategySet 1 (fun _ ↦ negEntropyRegularizer)
      (gamePseudogradient networkMPPayoff) networkMPUniformNE 0 := by
    refine ⟨fun _ _ ↦ ?_, ?_⟩
    · rw [gamePseudogradient_networkMPPayoff, networkMPOperator_networkMPUniformNE, inner_zero_left]
    · have hf := isDMDFixedPt_iff.mp (isDMDFixedPt_networkMP_negEntropy one_pos)
      rwa [gamePseudogradient_networkMPPayoff, networkMPOperator_networkMPUniformNE] at hf
  have hxStar_int := isInteriorNashEquilibriumOn_networkMPUniformNE.1
  set xt := fun t ↦ productMirrorMap networkMPStrategySet 1 (fun _ ↦ negEntropyRegularizer) (z t)
  set x₀ := productMirrorMap networkMPStrategySet 1 (fun _ ↦ negEntropyRegularizer)
    networkMPInitDual
  have hconst : ∀ t ≥ 0, bregmanDivergence (productRegularizer fun _ ↦ negEntropyRegularizer)
      networkMPUniformNE (xt t) =
      bregmanDivergence (productRegularizer fun _ ↦ negEntropyRegularizer)
        networkMPUniformNE x₀ := fun t ht ↦ by
    simpa only [z, xt, x₀, mdSolution_zero] using
      md_bregman_eq_const_of_isNullMonotoneGameOn hϑ one_pos one_pos one_pos
        isNullMonotoneGameOn_piLp_networkMP
        (isMDSolution_mdSolution hϑ one_pos one_pos
          lipschitzWith_gamePseudogradient_networkMPPayoff networkMPInitDual)
        hrest (intrinsicInterior_subset hxStar_int) hxStar_int ht
        (fun s _ ↦ productMirrorMap_mem hϑ one_pos (z s))
        (productMirrorMap_mem_intrinsicInterior_of_isSteepRegularizerOn hϑ one_pos hsteep (z 0))
        (differentiableAt_productRegularizer_mirrorMap_of_isSteepRegularizerOn hϑ one_pos hsteep _)
        (productMirrorMap_mem_intrinsicInterior_of_isSteepRegularizerOn hϑ one_pos hsteep (z t))
        (differentiableAt_productRegularizer_mirrorMap_of_isSteepRegularizerOn hϑ one_pos hsteep _)
  refine ⟨hconst, fun hlim ↦ ?_⟩
  have hx₀_ne : networkMPUniformNE ≠ x₀ := fun heq ↦ by
    have h0 := congrArg (fun w : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) ↦ w 0 0) heq
    have h1 := congrArg (fun w : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) ↦ w 0 1) heq
    simp only [networkMPUniformNE_apply, x₀, productMirrorMap_apply, networkMPStrategySet_apply,
      mirrorMap_negEntropyRegularizer_eq_softmaxMap one_pos, softmaxMap_apply, inv_one, one_mul,
      networkMPInitDual_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hZ : (0 : ℝ) < ∑ b : Fin 2, Real.exp ((![(1 : ℝ), 2] : Fin 2 → ℝ) b) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩
    linarith [mul_right_cancel₀ (inv_pos.mpr hZ).ne' (h0.symm.trans h1),
      Real.exp_strictMono (by norm_num : (1 : ℝ) < 2)]
  have hpos_bd : 0 < bregmanDivergence (productRegularizer fun _ ↦ negEntropyRegularizer)
      networkMPUniformNE x₀ :=
    lt_of_lt_of_le (by positivity [norm_sub_pos_iff.mpr hx₀_ne])
      (half_mul_norm_sub_sq_le_bregmanDivergence_of_strongConvexOn
        (isMirrorRegularizerOn_productRegularizer hϑ one_pos).strongConvexOn
        (intrinsicInterior_subset hxStar_int) (productMirrorMap_mem hϑ one_pos networkMPInitDual)
        (differentiableAt_productRegularizer
          (differentiableAt_productRegularizer_mirrorMap_of_isSteepRegularizerOn hϑ one_pos hsteep
            networkMPInitDual)))
  have hkl_zero : Tendsto (fun t ↦ bregmanDivergence
      (productRegularizer fun _ ↦ negEntropyRegularizer) networkMPUniformNE (xt t))
      atTop (𝓝 0) := by
    refine Tendsto.congr' (f₁ := fun t ↦
      ∑ p : Fin 3, ∑ i : Fin 2, (1 / 2 : ℝ) * Real.log ((1 / 2 : ℝ) / xt t p i))
      (Eventually.of_forall fun t ↦ ?_) ?_
    · symm; dsimp only [xt]
      rw [bregmanDivergence_productRegularizer_eq_sum
        (differentiableAt_productRegularizer_mirrorMap_of_isSteepRegularizerOn hϑ one_pos hsteep _)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hm := productMirrorMap_mem_intrinsicInterior_of_isSteepRegularizerOn hϑ one_pos hsteep
        (z t)
      rw [intrinsicInterior_piLpStrategySet, mem_piLpStrategySet_iff] at hm
      have hne_p : networkMPUniformNE p ∈ euclideanSimplex (Fin 2) :=
        mem_piLpStrategySet_iff.mp (intrinsicInterior_subset hxStar_int) p
      rw [bregmanDivergence_negEntropyRegularizer_eq_kl hne_p (hm p)]
      simp [networkMPUniformNE_apply]
    · rw [← show (∑ _p : Fin 3, ∑ _i : Fin 2, (1 / 2 : ℝ) * Real.log ((1 / 2 : ℝ) / (1 / 2))) = 0
        by norm_num]
      refine tendsto_finsetSum _ fun p _ ↦ tendsto_finsetSum _ fun i _ ↦ ?_
      have hc : Tendsto (fun t ↦ xt t p i) atTop (𝓝 (1 / 2 : ℝ)) := by
        simpa only [Function.comp_def, networkMPUniformNE_apply] using
          (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp
            (PiLp.continuous_apply 2 _ p)).tendsto networkMPUniformNE).comp hlim
      exact ((Real.continuousAt_log (by norm_num)).tendsto.comp
        (tendsto_const_nhds.div hc (by norm_num))).const_mul (1 / 2 : ℝ)
  have hconst_lim := hkl_zero.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hconst t ht)
  linarith [tendsto_nhds_unique hconst_lim tendsto_const_nhds]

end NetworkMatchingPennies

/-! ### Section 3: Two-Player Generalized Rock-Paper-Scissors (RPS) Game -/

section RockPaperScissors

/-- Strategy family `p ↦ euclideanSimplex (Fin 3)` for two-player Rock-Paper-Scissors. -/
@[expose] def rpsStrategySet : Fin 2 → Set (EuclideanSpace ℝ (Fin 3)) :=
  mixedStrategySet (fun _ : Fin 2 ↦ Fin 3)

/-- Definitional equality for `Papers.arxiv_2011_10682.rpsStrategySet`. -/
theorem rpsStrategySet_def : rpsStrategySet = mixedStrategySet (fun _ : Fin 2 ↦ Fin 3) := by rfl

/-- Playerwise evaluation of `Papers.arxiv_2011_10682.rpsStrategySet`. -/
@[simp, grind =]
theorem rpsStrategySet_apply (p : Fin 2) : rpsStrategySet p = euclideanSimplex (Fin 3) := by rfl

/-- Generalized Rock-Paper-Scissors matrix `Matrix.of ![![0, -l, w], ![w, 0, -l], ![-l, w, 0]]`. -/
def rpsMatrix (l w : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -l, w], ![w, 0, -l], ![-l, w, 0]]

/-- Definitional equality for `Papers.arxiv_2011_10682.rpsMatrix`. -/
theorem rpsMatrix_def (l w : ℝ) :
    rpsMatrix l w = Matrix.of ![![0, -l, w], ![w, 0, -l], ![-l, w, 0]] := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2011_10682.rpsMatrix`. -/
@[simp, grind =]
theorem rpsMatrix_apply (l w : ℝ) (i j : Fin 3) :
    rpsMatrix l w i j = (![![0, -l, w], ![w, 0, -l], ![-l, w, 0]] : Fin 3 → Fin 3 → ℝ) i j := by rfl

/-- Pure-strategy payoff of the two-player generalized RPS game `(A, Aᵀ)`. -/
def rpsPurePayoff (l w : ℝ) (p : Fin 2) (a : Fin 2 → Fin 3) : ℝ :=
  match p with
  | 0 => rpsMatrix l w (a 0) (a 1)
  | 1 => (rpsMatrix l w).transpose (a 0) (a 1)

/-- Definitional equality for `Papers.arxiv_2011_10682.rpsPurePayoff`. -/
theorem rpsPurePayoff_def (l w : ℝ) :
    rpsPurePayoff l w = fun p a ↦ match p with
      | 0 => rpsMatrix l w (a 0) (a 1)
      | 1 => (rpsMatrix l w).transpose (a 0) (a 1) := by rfl

/-- Mixed bimatrix payoff of two-player generalized RPS with `(A, B) = (rpsMatrix l w, Aᵀ)`. -/
noncomputable def rpsPayoff (l w : ℝ) (p : Fin 2) (x : Fin 2 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  match p with
  | 0 => inner ℝ (x 0) (WithLp.toLp 2 (rpsMatrix l w *ᵥ WithLp.ofLp (x 1)))
  | 1 => inner ℝ (x 0) (WithLp.toLp 2 ((rpsMatrix l w).transpose *ᵥ WithLp.ofLp (x 1)))

/-- Definitional equality for `Papers.arxiv_2011_10682.rpsPayoff`. -/
theorem rpsPayoff_def (l w : ℝ) :
    rpsPayoff l w = fun p x ↦ match p with
      | 0 => inner ℝ (x 0) (WithLp.toLp 2 (rpsMatrix l w *ᵥ WithLp.ofLp (x 1)))
      | 1 => inner ℝ (x 0) (WithLp.toLp 2 ((rpsMatrix l w).transpose *ᵥ WithLp.ofLp (x 1))) := by
  rfl

/-- Player `0` evaluation of `Papers.arxiv_2011_10682.rpsPayoff`. -/
@[simp, grind =]
theorem rpsPayoff_zero (l w : ℝ) (x : Fin 2 → EuclideanSpace ℝ (Fin 3)) :
    rpsPayoff l w 0 x = inner ℝ (x 0) (WithLp.toLp 2 (rpsMatrix l w *ᵥ WithLp.ofLp (x 1))) := by rfl

/-- Player `1` evaluation of `Papers.arxiv_2011_10682.rpsPayoff`. -/
@[simp, grind =]
theorem rpsPayoff_one (l w : ℝ) (x : Fin 2 → EuclideanSpace ℝ (Fin 3)) :
    rpsPayoff l w 1 x =
      inner ℝ (x 0) (WithLp.toLp 2 ((rpsMatrix l w).transpose *ᵥ WithLp.ofLp (x 1))) := by rfl

/-- Transposed bimatrix identity `(x^0)ᵀ B x^1 = (x^1)ᵀ A x^0` since `Bᵀ = (Aᵀ)ᵀ = A`. -/
theorem rpsPayoff_one_eq_inner_right (l w : ℝ) (x : Fin 2 → EuclideanSpace ℝ (Fin 3)) :
    rpsPayoff l w 1 x = inner ℝ (x 1) (WithLp.toLp 2 (rpsMatrix l w *ᵥ WithLp.ofLp (x 0))) := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mulVec, dotProduct]; ring

/-- `rpsPayoff l w` is identically equal to `mixedExtensionPayoff (rpsPurePayoff l w)`. -/
theorem rpsPayoff_eq_mixedExtensionPayoff (l w : ℝ) (p : Fin 2)
    (x : Fin 2 → EuclideanSpace ℝ (Fin 3)) :
    rpsPayoff l w p x = mixedExtensionPayoff (rpsPurePayoff l w) p x := by
  rw [mixedExtensionPayoff_apply, ← (fin2PiEquiv (Fin 3)).sum_comp]
  fin_cases p <;>
    simp [Fintype.sum_prod_type, rpsPurePayoff_def, PiLp.inner_apply,
      Fin.sum_univ_three, Fin.prod_univ_two, mulVec, dotProduct] <;> ring

private noncomputable def rpsLinearMap (l w : ℝ) :
    PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ]
      PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) where
  toFun x := WithLp.toLp 2 ![
    WithLp.toLp 2 (rpsMatrix l w *ᵥ WithLp.ofLp (x 1)),
    WithLp.toLp 2 (rpsMatrix l w *ᵥ WithLp.ofLp (x 0))]
  map_add' x y := by
    ext p i; fin_cases p <;> fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  map_smul' c x := by
    ext p i; fin_cases p <;> fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Block-matrix linear operator `[0, A; Bᵀ, 0] [x^0; x^1] = [A x^1; A x^0]` for two-player RPS. -/
noncomputable def rpsOperator (l w : ℝ) :
    PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) →L[ℝ]
      PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) :=
  (rpsLinearMap l w).toContinuousLinearMap

/-- Definitional equality for `Papers.arxiv_2011_10682.rpsOperator`. -/
theorem rpsOperator_def (l w : ℝ) (x : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3))) :
    rpsOperator l w x = WithLp.toLp 2 ![
      WithLp.toLp 2 (rpsMatrix l w *ᵥ WithLp.ofLp (x 1)),
      WithLp.toLp 2 (rpsMatrix l w *ᵥ WithLp.ofLp (x 0))] := by rfl

/-- Player `0` coordinate `(rpsOperator l w x) 0 = A x^1`. -/
@[simp, grind =]
theorem rpsOperator_zero (l w : ℝ) (x : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3))) :
    rpsOperator l w x 0 = WithLp.toLp 2 (rpsMatrix l w *ᵥ WithLp.ofLp (x 1)) := by rfl

/-- Player `1` coordinate `(rpsOperator l w x) 1 = A x^0`. -/
@[simp, grind =]
theorem rpsOperator_one (l w : ℝ) (x : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3))) :
    rpsOperator l w x 1 = WithLp.toLp 2 (rpsMatrix l w *ᵥ WithLp.ofLp (x 0)) := by rfl

private lemma hasGradientAt_rpsPayoff (l w : ℝ)
    (x : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)))
    (p : Fin 2) (y₀ : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun y ↦ rpsPayoff l w p (Function.update (WithLp.ofLp x) p y))
      (rpsOperator l w x p) y₀ := by
  rw [hasGradientAt_iff_hasFDerivAt, show
    (fun y ↦ rpsPayoff l w p (Function.update (WithLp.ofLp x) p y)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (rpsOperator l w x p) by
    ext y; rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    fin_cases p
    · simp
    · change rpsPayoff l w 1 (Function.update (WithLp.ofLp x) 1 y) = inner ℝ y (rpsOperator l w x 1)
      rw [rpsPayoff_one_eq_inner_right]; simp]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (rpsOperator l w x p)).hasFDerivAt

/-- True pseudo-gradient `gamePseudogradient (rpsPayoff l w) x = rpsOperator l w x` with player
coordinates `(A x^1, A x^0)`. -/
theorem gamePseudogradient_rpsPayoff (l w : ℝ)
    (x : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3))) :
    gamePseudogradient (rpsPayoff l w) x = rpsOperator l w x := by
  ext p i; rw [gamePseudogradient_apply, (hasGradientAt_rpsPayoff l w x p (x p)).gradient]

/-- Global Lipschitz continuity of `gamePseudogradient (rpsPayoff l w)`. -/
theorem lipschitzWith_gamePseudogradient_rpsPayoff (l w : ℝ) :
    LipschitzWith ‖rpsOperator l w‖₊ (gamePseudogradient (rpsPayoff l w)) := by
  rw [funext (gamePseudogradient_rpsPayoff l w)]; exact (rpsOperator l w).lipschitzWith

/-- Whenever `l + w ≠ 0`, `gamePseudogradient (rpsPayoff l w)` differs on `piLpStrategySet
rpsStrategySet` from the unswapped vector `(A x^0, A x^1)`. -/
theorem rpsPseudogradient_ne_unswapped_display {l w : ℝ} (hlw : l + w ≠ 0) :
    ∃ x ∈ piLpStrategySet rpsStrategySet,
      gamePseudogradient (rpsPayoff l w) x ≠ WithLp.toLp 2 ![
        WithLp.toLp 2 (rpsMatrix l w *ᵥ WithLp.ofLp (x 0)),
        WithLp.toLp 2 (rpsMatrix l w *ᵥ WithLp.ofLp (x 1))] := by
  refine ⟨WithLp.toLp 2 ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1],
    mem_piLpStrategySet_iff.mpr (Fin.forall_fin_two.mpr
      ⟨single_mem_euclideanSimplex 0, single_mem_euclideanSimplex 1⟩), fun heq ↦ ?_⟩
  rw [gamePseudogradient_rpsPayoff] at heq
  have hc0 := congrArg (fun z : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) ↦ z 0 0) heq
  have hc1 := congrArg (fun z : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) ↦ z 0 1) heq
  simp [EuclideanSpace.single] at hc0 hc1; exact hlw (by linarith)

/-- Exact simplex pairing formula `⟨U(x) - U(y), x - y⟩ = (l - w) * ⟨x 0 - y 0, x 1 - y 1⟩`. -/
theorem inner_rpsPseudogradient_sub_eq (l w : ℝ)
    {x y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3))}
    (hx : x ∈ piLpStrategySet rpsStrategySet) (hy : y ∈ piLpStrategySet rpsStrategySet) :
    inner ℝ (gamePseudogradient (rpsPayoff l w) x - gamePseudogradient (rpsPayoff l w) y)
      (x - y) = (l - w) * inner ℝ (x 0 - y 0) (x 1 - y 1) := by
  set u := x 0 - y 0; set v := x 1 - y 1
  have hu : u 2 = -u 0 - u 1 := by
    have h : ∑ i : Fin 3, u i = 0 := by
      simp_rw [u, PiLp.sub_apply, Finset.sum_sub_distrib,
        (mem_euclideanSimplex_iff.mp (mem_piLpStrategySet_iff.mp hx 0)).2,
        (mem_euclideanSimplex_iff.mp (mem_piLpStrategySet_iff.mp hy 0)).2, sub_self]
    rw [Fin.sum_univ_three] at h; linarith
  have hv : v 2 = -v 0 - v 1 := by
    have h : ∑ i : Fin 3, v i = 0 := by
      simp_rw [v, PiLp.sub_apply, Finset.sum_sub_distrib,
        (mem_euclideanSimplex_iff.mp (mem_piLpStrategySet_iff.mp hx 1)).2,
        (mem_euclideanSimplex_iff.mp (mem_piLpStrategySet_iff.mp hy 1)).2, sub_self]
    rw [Fin.sum_univ_three] at h; linarith
  rw [gamePseudogradient_rpsPayoff, gamePseudogradient_rpsPayoff, ← map_sub,
    PiLp.inner_apply, Fin.sum_univ_two, rpsOperator_zero, rpsOperator_one]
  change inner ℝ (WithLp.toLp 2 (rpsMatrix l w *ᵥ WithLp.ofLp v)) u +
    inner ℝ (WithLp.toLp 2 (rpsMatrix l w *ᵥ WithLp.ofLp u)) v = (l - w) * inner ℝ u v
  simp [PiLp.inner_apply, Fin.sum_univ_three, mulVec, dotProduct, hu, hv]; ring

/-- Null monotonicity of two-player RPS on `piLpStrategySet rpsStrategySet` when `l = w`. -/
theorem isNullMonotoneGameOn_rpsPayoff_eq (w : ℝ) :
    IsNullMonotoneGameOn (piLpStrategySet rpsStrategySet) (gamePseudogradient (rpsPayoff w w)) :=
  fun _ hx _ hy ↦ by rw [inner_rpsPseudogradient_sub_eq w w hx hy, sub_self, zero_mul]

/-- Sharp hypomonotonicity characterization: `gamePseudogradient (rpsPayoff l w)` is
`μ`-hypomonotone on `piLpStrategySet rpsStrategySet` if and only if `(1 / 2) * |l - w| ≤ μ`. -/
theorem isHypoMonotoneGameOn_rpsPayoff_iff (l w μ : ℝ) :
    IsHypoMonotoneGameOn (piLpStrategySet rpsStrategySet) μ
      (gamePseudogradient (rpsPayoff l w)) ↔ (1 / 2 : ℝ) * |l - w| ≤ μ := by
  refine ⟨fun hhypo ↦ ?_, fun hμ x hx y hy ↦ ?_⟩
  · let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    have he₀ : e₀ ∈ euclideanSimplex (Fin 3) := single_mem_euclideanSimplex 0
    have he₁ : e₁ ∈ euclideanSimplex (Fin 3) := single_mem_euclideanSimplex 1
    rcases le_or_gt w l with hwl | hlw
    · have hx : WithLp.toLp 2 ![e₀, e₀] ∈ piLpStrategySet rpsStrategySet :=
        mem_piLpStrategySet_iff.mpr (Fin.forall_fin_two.mpr ⟨he₀, he₀⟩)
      have hy : WithLp.toLp 2 ![e₁, e₁] ∈ piLpStrategySet rpsStrategySet :=
        mem_piLpStrategySet_iff.mpr (Fin.forall_fin_two.mpr ⟨he₁, he₁⟩)
      have h := hhypo _ hx _ hy; rw [inner_rpsPseudogradient_sub_eq l w hx hy] at h
      simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_three, e₀, e₁,
        EuclideanSpace.single] at h
      rw [abs_of_nonneg (sub_nonneg.mpr hwl)]; linarith
    · have hx : WithLp.toLp 2 ![e₀, e₁] ∈ piLpStrategySet rpsStrategySet :=
        mem_piLpStrategySet_iff.mpr (Fin.forall_fin_two.mpr ⟨he₀, he₁⟩)
      have hy : WithLp.toLp 2 ![e₁, e₀] ∈ piLpStrategySet rpsStrategySet :=
        mem_piLpStrategySet_iff.mpr (Fin.forall_fin_two.mpr ⟨he₁, he₀⟩)
      have h := hhypo _ hx _ hy; rw [inner_rpsPseudogradient_sub_eq l w hx hy] at h
      simp [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_three, e₀, e₁,
        EuclideanSpace.single] at h
      rw [abs_of_neg (sub_neg.mpr hlw)]; linarith
  · rw [inner_rpsPseudogradient_sub_eq l w hx hy]
    set u := x 0 - y 0; set v := x 1 - y 1
    have hnorm : ‖x - y‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, u, v]
    have hcs : |inner ℝ u v| ≤ (1 / 2 : ℝ) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      linarith [abs_real_inner_le_norm u v, two_mul_le_add_sq ‖u‖ ‖v‖]
    calc (l - w) * inner ℝ u v ≤ |(l - w) * inner ℝ u v| := le_abs_self _
      _ = |l - w| * |inner ℝ u v| := abs_mul (l - w) (inner ℝ u v)
      _ ≤ |l - w| * ((1 / 2 : ℝ) * (‖u‖ ^ 2 + ‖v‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
      _ = ((1 / 2 : ℝ) * |l - w|) * ‖x - y‖ ^ 2 := by rw [hnorm]; ring
      _ ≤ μ * ‖x - y‖ ^ 2 := mul_le_mul_of_nonneg_right hμ (sq_nonneg _)

/-- `gamePseudogradient (rpsPayoff l w)` is `((1 / 2) * |l - w|)`-hypomonotone on
`piLpStrategySet rpsStrategySet`. -/
theorem isHypoMonotoneGameOn_rpsPayoff (l w : ℝ) :
    IsHypoMonotoneGameOn (piLpStrategySet rpsStrategySet) ((1 / 2 : ℝ) * |l - w|)
      (gamePseudogradient (rpsPayoff l w)) :=
  (isHypoMonotoneGameOn_rpsPayoff_iff l w _).mpr le_rfl

/-- Relative `((1 / 2) * |l - w|)`-hypomonotonicity of two-player RPS wrt negative entropy and the
Euclidean regularizer. -/
theorem isRelHypoMonotoneGameOn_rpsPayoff (l w : ℝ) :
    IsRelHypoMonotoneGameOn (intrinsicInterior ℝ (piLpStrategySet rpsStrategySet))
      ((1 / 2 : ℝ) * |l - w|) (productRegularizer fun _ ↦ negEntropyRegularizer)
      (gamePseudogradient (rpsPayoff l w)) ∧
    IsRelHypoMonotoneGameOn (piLpStrategySet rpsStrategySet) ((1 / 2 : ℝ) * |l - w|)
      (productRegularizer fun _ ↦ euclideanRegularizer) (gamePseudogradient (rpsPayoff l w)) :=
  ⟨isRelHypoMonotoneGameOn_negEntropy_of_mixed (isHypoMonotoneGameOn_rpsPayoff l w) (by positivity),
    isRelHypoMonotoneGameOn_euclidean_of_mixed (isHypoMonotoneGameOn_rpsPayoff l w)⟩

/-- Potential-freeness of two-player generalized RPS whenever `l + w ≠ 0`. -/
theorem not_exists_isExactPotentialOn_rpsPayoff {l w : ℝ} (hlw : l + w ≠ 0) :
    ¬ ∃ Φ : (Fin 2 → EuclideanSpace ℝ (Fin 3)) → ℝ,
      IsExactPotentialOn rpsStrategySet (rpsPayoff l w) Φ := by
  rintro ⟨Φ, hΦ⟩
  have hcyc := hΦ.fourCycle (x := fun _ ↦ EuclideanSpace.single 0 1)
    (fun _ _ ↦ single_mem_euclideanSimplex 0) (i := 0) (j := 1) (by decide)
    (single_mem_euclideanSimplex 1) (single_mem_euclideanSimplex 2)
  simp [EuclideanSpace.single, PiLp.inner_apply] at hcyc; exact hlw (by linarith)

/-- Uniform strategy profile `x^\star_p = (1 / 3, 1 / 3, 1 / 3)` for two-player RPS. -/
noncomputable def rpsUniformNE : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) :=
  WithLp.toLp 2 (fun _ ↦ uniformSimplexVec (Fin 3))

/-- Definitional equality for `Papers.arxiv_2011_10682.rpsUniformNE`. -/
theorem rpsUniformNE_def :
    rpsUniformNE = WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 fun _ ↦ (3 : ℝ)⁻¹) := by rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2011_10682.rpsUniformNE`. -/
@[simp, grind =]
theorem rpsUniformNE_apply (p : Fin 2) (i : Fin 3) :
    rpsUniformNE p i = (1 / 3 : ℝ) := by simp [rpsUniformNE_def]

/-- Initial dual state `z^p(0) = (1, 2, 3)` for the two-player RPS simulation. -/
noncomputable def rpsSimInitDual : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) :=
  WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 2, 3])

/-- Definitional equality for `Papers.arxiv_2011_10682.rpsSimInitDual`. -/
theorem rpsSimInitDual_def :
    rpsSimInitDual = WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 2, 3]) := by rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2011_10682.rpsSimInitDual`. -/
@[simp, grind =]
theorem rpsSimInitDual_apply (p : Fin 2) (i : Fin 3) :
    rpsSimInitDual p i = (![(1 : ℝ), 2, 3] : Fin 3 → ℝ) i := by rfl

/-- At `rpsUniformNE`, each player's payoff vector is constant with entries `(w - l) / 3`. -/
theorem rpsOperator_rpsUniformNE_apply (l w : ℝ) (p : Fin 2) :
    rpsOperator l w rpsUniformNE p = WithLp.toLp 2 (fun _ : Fin 3 ↦ (w - l) / 3) := by
  ext i; fin_cases p <;> fin_cases i <;>
    simp [rpsOperator_def, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- `rpsUniformNE` is an interior Nash equilibrium of `rpsPayoff l w` for all `l, w : ℝ`. -/
theorem isInteriorNashEquilibriumOn_rpsUniformNE (l w : ℝ) :
    IsInteriorNashEquilibriumOn rpsStrategySet (rpsPayoff l w) rpsUniformNE := by
  have hG : IsContinuousConcaveGameOn rpsStrategySet (rpsPayoff l w) := by
    rw [show rpsPayoff l w = mixedExtensionPayoff (rpsPurePayoff l w) from
      funext₂ (rpsPayoff_eq_mixedExtensionPayoff l w)]
    exact isContinuousConcaveGameOn_mixedExtensionPayoff (rpsPurePayoff l w)
  rw [isInteriorNashEquilibriumOn_iff, intrinsicInterior_piLpStrategySet, mem_piLpStrategySet_iff,
    isNashEquilibriumOn_iff_inner_gamePseudogradient_nonpos hG]
  refine ⟨fun _ ↦ uniformSimplexVec_mem_intrinsicInterior (Fin 3),
    mem_piLpStrategySet_iff.mpr fun _ ↦ uniformSimplexVec_mem (Fin 3), fun x hx ↦ ?_⟩
  rw [gamePseudogradient_rpsPayoff, PiLp.inner_apply, Fin.sum_univ_two]
  have hp : ∀ p : Fin 2, inner ℝ ((x - rpsUniformNE) p) (rpsOperator l w rpsUniformNE p) = 0 :=
    fun p ↦ by
      rw [rpsOperator_rpsUniformNE_apply, real_inner_comm]
      exact inner_const_sub_eq_zero ((w - l) / 3) (uniformSimplexVec_mem (Fin 3))
        (mem_piLpStrategySet_iff.mp hx p)
  rw [hp 0, hp 1, add_zero]

/-- `rpsUniformNE` is a Nash equilibrium of `rpsPayoff l w` on `rpsStrategySet`. -/
theorem isNashEquilibriumOn_rpsUniformNE (l w : ℝ) :
    IsNashEquilibriumOn rpsStrategySet (rpsPayoff l w) (WithLp.ofLp rpsUniformNE) :=
  (isInteriorNashEquilibriumOn_rpsUniformNE l w).2

/-- Regardless of `ε > 0`, `rpsUniformNE` is a softmax DMD fixed point of `rpsPayoff l w`. -/
theorem isDMDFixedPt_rps_negEntropy (l w : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsDMDFixedPt rpsStrategySet ε (fun _ ↦ negEntropyRegularizer)
      (gamePseudogradient (rpsPayoff l w)) rpsUniformNE := by
  rw [isDMDFixedPt_iff, gamePseudogradient_rpsPayoff]; ext p i
  rw [productMirrorMap_apply, rpsStrategySet_apply, rpsOperator_rpsUniformNE_apply,
    mirrorMap_negEntropy_const_eq_uniform hε ((w - l) / 3)]; rfl

/-- Regardless of `ε > 0`, `rpsUniformNE` is a Euclidean DMD fixed point of `rpsPayoff l w`. -/
theorem isDMDFixedPt_rps_euclidean (l w : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsDMDFixedPt rpsStrategySet ε (fun _ ↦ euclideanRegularizer)
      (gamePseudogradient (rpsPayoff l w)) rpsUniformNE := by
  rw [isDMDFixedPt_iff, gamePseudogradient_rpsPayoff]; ext p i
  rw [productMirrorMap_apply, rpsStrategySet_apply, rpsOperator_rpsUniformNE_apply,
    mirrorMap_euclidean_const_eq_uniform hε ((w - l) / 3)]; rfl

/-- Global exponential convergence of softmax DMD in two-player RPS for `(1 / 2) * |l - w| < ε`. -/
theorem rps_dmd_softmax_convergence {l w ε γ : ℝ} (hμε : (1 / 2 : ℝ) * |l - w| < ε) (hγ : 0 < γ)
    {z : ℝ → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3))}
    (hz : IsDMDSolution rpsStrategySet ε γ (fun _ ↦ negEntropyRegularizer)
      (gamePseudogradient (rpsPayoff l w)) z) :
    (∃! xBar, IsDMDFixedPt rpsStrategySet ε (fun _ ↦ negEntropyRegularizer)
      (gamePseudogradient (rpsPayoff l w)) xBar) ∧
    (∀ t ≥ 0, bregmanDivergence (productRegularizer fun _ ↦ negEntropyRegularizer) rpsUniformNE
        (productMirrorMap rpsStrategySet ε (fun _ ↦ negEntropyRegularizer) (z t)) ≤
      Real.exp (-(γ * (ε - (1 / 2 : ℝ) * |l - w|) * ε⁻¹ * t)) *
        bregmanDivergence (productRegularizer fun _ ↦ negEntropyRegularizer) rpsUniformNE
          (productMirrorMap rpsStrategySet ε (fun _ ↦ negEntropyRegularizer) (z 0))) ∧
    (∀ t ≥ 0, ‖rpsUniformNE -
        productMirrorMap rpsStrategySet ε (fun _ ↦ negEntropyRegularizer) (z t)‖ ^ 2 ≤
      2 * Real.exp (-(γ * (ε - (1 / 2 : ℝ) * |l - w|) * ε⁻¹ * t)) *
        bregmanDivergence (productRegularizer fun _ ↦ negEntropyRegularizer) rpsUniformNE
          (productMirrorMap rpsStrategySet ε (fun _ ↦ negEntropyRegularizer) (z 0))) ∧
    Tendsto (fun t ↦ productMirrorMap rpsStrategySet ε (fun _ ↦ negEntropyRegularizer) (z t))
      atTop (𝓝 rpsUniformNE) := by
  have hε : 0 < ε := lt_of_le_of_lt (by positivity) hμε
  have hϑ : ∀ p, IsMirrorRegularizerOn (rpsStrategySet p) 1 negEntropyRegularizer :=
    fun _ ↦ isMirrorRegularizerOn_negEntropyRegularizer
  have hsteep : ∀ p, IsSteepRegularizerOn (rpsStrategySet p) negEntropyRegularizer :=
    fun _ ↦ isSteepRegularizerOn_negEntropyRegularizer
  have hrel := (isRelHypoMonotoneGameOn_rpsPayoff l w).1
  have hfix := isDMDFixedPt_rps_negEntropy l w hε
  refine ⟨existsUnique_isDMDFixedPt_of_isRelHypoMonotoneGameOn_of_isSteepRegularizerOn hϑ one_pos
      hε hsteep Subset.rfl
      (lipschitzWith_gamePseudogradient_rpsPayoff l w).continuous.continuousOn hμε hrel,
    fun t ht ↦ dmd_rate_bregman_of_isSteepRegularizerOn hϑ one_pos hε hγ hsteep Subset.rfl hμε
      hrel hz hfix ht, fun t ht ↦ ?_,
    dmd_tendsto_of_isSteepRegularizerOn hϑ one_pos hε hγ hsteep Subset.rfl hμε hrel hz hfix⟩
  simpa only [inv_one, mul_one] using dmd_rate_norm_sq_of_isSteepRegularizerOn hϑ one_pos hε hγ
    hsteep Subset.rfl hμε hrel hz hfix ht

/-- Global exponential convergence of Euclidean-projection DMD in two-player RPS for
`(1 / 2) * |l - w| < ε`, unconditionally and with the tighter interior primal bound. -/
theorem rps_dmd_euclidean_convergence {l w ε γ : ℝ} (hμε : (1 / 2 : ℝ) * |l - w| < ε) (hγ : 0 < γ)
    {z : ℝ → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3))}
    (hz : IsDMDSolution rpsStrategySet ε γ (fun _ ↦ euclideanRegularizer)
      (gamePseudogradient (rpsPayoff l w)) z) :
    (∃! xBar, IsDMDFixedPt rpsStrategySet ε (fun _ ↦ euclideanRegularizer)
      (gamePseudogradient (rpsPayoff l w)) xBar) ∧
    (∀ t ≥ 0, ‖rpsUniformNE -
        productMirrorMap rpsStrategySet ε (fun _ ↦ euclideanRegularizer) (z t)‖ ^ 2 ≤
      2 * ε⁻¹ * Real.exp (-(γ * (ε - (1 / 2 : ℝ) * |l - w|) * ε⁻¹ * t)) *
        ∑ p : Fin 2, bregmanDivergence
          (mirrorConj (rpsStrategySet p) ε euclideanRegularizer) (z 0 p)
          (gamePseudogradient (rpsPayoff l w) rpsUniformNE p)) ∧
    (∀ t ≥ 0, (∀ s ∈ Icc 0 t,
        productMirrorMap rpsStrategySet ε (fun _ ↦ euclideanRegularizer) (z s) ∈
          intrinsicInterior ℝ (piLpStrategySet rpsStrategySet)) →
      ‖rpsUniformNE -
        productMirrorMap rpsStrategySet ε (fun _ ↦ euclideanRegularizer) (z t)‖ ^ 2 ≤
      Real.exp (-(γ * (ε - (1 / 2 : ℝ) * |l - w|) * ε⁻¹ * t)) *
        ‖rpsUniformNE -
          productMirrorMap rpsStrategySet ε (fun _ ↦ euclideanRegularizer) (z 0)‖ ^ 2) ∧
    Tendsto (fun t ↦ productMirrorMap rpsStrategySet ε (fun _ ↦ euclideanRegularizer) (z t))
      atTop (𝓝 rpsUniformNE) := by
  have hε : 0 < ε := lt_of_le_of_lt (by positivity) hμε
  have hϑ : ∀ p, IsMirrorRegularizerOn (rpsStrategySet p) 1 euclideanRegularizer :=
    fun _ ↦ isMirrorRegularizerOn_simplex_euclidean (Fin 3)
  have hrel := (isRelHypoMonotoneGameOn_rpsPayoff l w).2
  have hfix := isDMDFixedPt_rps_euclidean l w hε
  have hxBar : rpsUniformNE ∈ piLpStrategySet rpsStrategySet :=
    mem_piLpStrategySet_iff.mpr fun _ ↦ uniformSimplexVec_mem (Fin 3)
  refine ⟨⟨rpsUniformNE, hfix, fun y hy ↦
      eq_of_isDMDFixedPt_of_isRelHypoMonotoneGameOn hϑ one_pos hε hμε hrel
        ((isDMDFixedPt_iff.mp hy) ▸ productMirrorMap_mem hϑ hε _) hxBar hy hfix
        (fun _ ↦ differentiableAt_euclideanRegularizer _)
        (fun _ ↦ differentiableAt_euclideanRegularizer _)⟩,
    fun t ht ↦ ?_, fun t ht hint ↦ ?_,
    dmd_tendsto_of_nonneg_hypo hϑ one_pos hε hγ (by positivity) hμε hrel hz hfix hxBar
      (fun _ ↦ differentiableAt_euclideanRegularizer) (fun _ _ ↦ productMirrorMap_mem hϑ hε _)⟩
  · simpa only [one_mul] using dmd_rate_norm_sq_of_nonneg_hypo hϑ one_pos hε hγ (by positivity)
      hμε hrel hz hfix hxBar (fun _ ↦ differentiableAt_euclideanRegularizer) ht
      (fun _ _ ↦ productMirrorMap_mem hϑ hε _)
  · have hbd := dmd_rate_norm_sq_of_mem_intrinsicInterior hϑ one_pos hε hγ hμε hrel hz hfix
      hxBar (fun _ ↦ differentiableAt_euclideanRegularizer _) ht
      (fun s hs ↦ ⟨productMirrorMap_mem hϑ hε _, hint s hs⟩)
      (fun _ _ _ ↦ differentiableAt_euclideanRegularizer _)
    rw [bregmanDivergence_productRegularizer_euclideanRegularizer, sub_zero] at hbd; linarith

/-- Simulation specialization (`l = 5, w = 1, μ = 2, γ = 1, ε = 21 / 10, z(0) = rpsSimInitDual`):
global DMD trajectories for softmax and Euclidean projection converge to `rpsUniformNE` with
squared-norm decay exponent `1 / 21`. -/
theorem rps_dmd_simulation_rates :
    let zSoft := dmdSolution rpsStrategySet (21 / 10) 1 (fun _ ↦ negEntropyRegularizer)
      (gamePseudogradient (rpsPayoff 5 1)) (fun _ ↦ isMirrorRegularizerOn_negEntropyRegularizer)
      one_pos (by norm_num) (lipschitzWith_gamePseudogradient_rpsPayoff 5 1) rpsSimInitDual
    let zEuc := dmdSolution rpsStrategySet (21 / 10) 1 (fun _ ↦ euclideanRegularizer)
      (gamePseudogradient (rpsPayoff 5 1)) (fun _ ↦ isMirrorRegularizerOn_simplex_euclidean (Fin 3))
      one_pos (by norm_num) (lipschitzWith_gamePseudogradient_rpsPayoff 5 1) rpsSimInitDual
    (∀ t ≥ 0, ‖rpsUniformNE -
        productMirrorMap rpsStrategySet (21 / 10) (fun _ ↦ negEntropyRegularizer) (zSoft t)‖ ^ 2 ≤
      2 * Real.exp (-(t / 21)) *
        bregmanDivergence (productRegularizer fun _ ↦ negEntropyRegularizer) rpsUniformNE
          (productMirrorMap rpsStrategySet (21 / 10) (fun _ ↦ negEntropyRegularizer)
            rpsSimInitDual)) ∧
    Tendsto (fun t ↦ productMirrorMap rpsStrategySet (21 / 10) (fun _ ↦ negEntropyRegularizer)
        (zSoft t)) atTop (𝓝 rpsUniformNE) ∧
    (∀ t ≥ 0, ‖rpsUniformNE -
        productMirrorMap rpsStrategySet (21 / 10) (fun _ ↦ euclideanRegularizer) (zEuc t)‖ ^ 2 ≤
      (20 / 21 : ℝ) * Real.exp (-(t / 21)) * ∑ p : Fin 2, bregmanDivergence
        (mirrorConj (rpsStrategySet p) (21 / 10) euclideanRegularizer) (rpsSimInitDual p)
        (gamePseudogradient (rpsPayoff 5 1) rpsUniformNE p)) ∧
    Tendsto (fun t ↦ productMirrorMap rpsStrategySet (21 / 10) (fun _ ↦ euclideanRegularizer)
        (zEuc t)) atTop (𝓝 rpsUniformNE) := by
  intro zSoft zEuc
  have hε : (0 : ℝ) < 21 / 10 := by norm_num
  have hμε : (1 / 2 : ℝ) * |(5 : ℝ) - 1| < 21 / 10 := by norm_num
  have hsoft := rps_dmd_softmax_convergence hμε one_pos
    (isDMDSolution_dmdSolution (fun _ ↦ isMirrorRegularizerOn_negEntropyRegularizer)
      one_pos hε (lipschitzWith_gamePseudogradient_rpsPayoff 5 1) rpsSimInitDual)
  have heuc := rps_dmd_euclidean_convergence hμε one_pos
    (isDMDSolution_dmdSolution (fun _ ↦ isMirrorRegularizerOn_simplex_euclidean (Fin 3))
      one_pos hε (lipschitzWith_gamePseudogradient_rpsPayoff 5 1) rpsSimInitDual)
  have hexp : ∀ t : ℝ, -(1 * (21 / 10 - (1 / 2 : ℝ) * |(5 : ℝ) - 1|) * (21 / 10 : ℝ)⁻¹ * t) =
      -(t / 21) := fun t ↦ by norm_num; ring
  refine ⟨fun t ht ↦ ?_, hsoft.2.2.2, fun t ht ↦ ?_, heuc.2.2.2⟩
  · have h := hsoft.2.2.1 t ht; rwa [hexp t, dmdSolution_zero] at h
  · have h := heuc.2.1 t ht
    rw [hexp t, dmdSolution_zero, show (2 : ℝ) * (21 / 10 : ℝ)⁻¹ = 20 / 21 by norm_num] at h
    exact h

end RockPaperScissors

end Papers.arxiv_2011_10682

end
