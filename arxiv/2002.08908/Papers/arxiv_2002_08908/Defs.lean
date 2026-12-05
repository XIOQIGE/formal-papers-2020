module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingyu Zhou, Ness Shroff, Adam Wierman,
   "Asymptotically Optimal Load Balancing in Large-scale Heterogeneous Systems with Multiple
   Dispatchers", arXiv:2002.08908 (v1), https://arxiv.org/abs/2002.08908v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Queue Geometry, Work-Conserving Dynamics, and Tilted Dispatching Preferences

Foundational geometric and combinatorial definitions and algebraic identities for discrete-time
multi-dispatcher heterogeneous load-balancing systems (`arXiv:2002.08908v1`, Section 2), proved
under standard Lean axioms:

* Euclidean embeddings `queueVec`, diagonal direction `unitDiag`, parallel/perpendicular
  components `vecPar`, `vecPerp`, `queuePar`, `queuePerp`, and norm/spread bounds.
* Work-conserving queue evolution `nextQueue` and unused service `unusedService`,
  complementarity `nextQueue_mul_unusedService_eq_zero`, the
  perpendicular cross-term identity, and quadratic/square-root drift bounds for `queueVec` and
  `queuePerp`.
* Local-estimation dispatching strategies `DispatchStrategy`, routing probabilities `routeProb`,
  relative routing bias `dispatchBeta`, sorted dispatching preference `dispatchPref`, and tilted /
  `δ`-tilted dispatching strategies together with their inner-product drift inequalities.

## Main declarations

* `Papers.arxiv_2002_08908.queueVec`, `unitDiag`, `vecPar`, `vecPerp`, `queuePar`, `queuePerp`,
  `queueL1`, `queueAvg`, `queueMin`, `queueMax`, `norm_sq_eq_sum`, `inner_eq_sum`.
* `Papers.arxiv_2002_08908.nextQueue`, `unusedService`, `nextQueue_cast_eq`,
  `queueL1_nextQueue_mul_unusedService`, `norm_queueVec_nextQueue_sq_sub_le`,
  `norm_queuePerp_nextQueue_sq_sub_le`, `sqrt_sub_sqrt_le_div_two_sqrt`.
* `Papers.arxiv_2002_08908.DispatchStrategy`, `dispatchBeta`, `dispatchPref`, `IsTiltedAt`,
  `IsTilted`, `IsDeltaTiltedAt`, `IsDeltaTilted`, `sum_est_mul_dispatchBeta_nonpos`,
  `sum_est_sub_avg_mul_dispatchBeta_le`.

## Source correspondence

In `model.tex` and `proof.tex` (`arXiv:2002.08908v1`):
* `model.tex:24-28`: `nextQueue`, `unusedService`, `nextQueue_cast_eq`,
  `unusedService_cast_eq_max`.
* `model.tex:96-102` (Definition of dispatching preference): `IsEstSortingPerm`, `dispatchBeta`,
  `dispatchPref`.
* `model.tex:105-111` (Definitions of tilted and `δ`-tilted dispatching strategies): `IsTiltedAt`,
  `IsTilted`, `IsDeltaTiltedAt`, `IsDeltaTilted` (plus `IsLiteralOverlapTiltedAt` and
  `IsUnconditionalDeltaTiltedAt` for comparison with the literal overlap/equal-estimate wording).
* `proof.tex:125-130`, `proof.tex:193`, `appendix.tex:29-34,119,140`:
  `queuePar`, `queuePerp`, `sum_est_mul_dispatchBeta_nonpos`,
  `sum_est_sub_avg_mul_dispatchBeta_le`, `norm_queuePerp_le_sqrt_mul_max_sub_min`.

## Formalization Notes

In Definition 5 (`model.tex:105-107`), writing `n ≤ k` and `n ≥ k` simultaneously with a single
time-independent `k ∈ {2, …, N}` forces `Δ_k^m(t) = 0` (excluding L-JSQ in Example 1) and
excludes state-dependent below-average counts (L-JBA in Example 2); in Definition 6
(`model.tex:109-111`), requiring `Δ_1^m(t) ≥ δ > 0` when all local estimates coincide excludes
L-JBA at equal estimates (`Δ_1^m = 0`). `IsTiltedAt` uses the strict split `n < k` vs `k ≤ n`
with state-dependent `k ∈ {2, …, N}`, and `IsDeltaTiltedAt` imposes `Δ_1^m ≥ δ, Δ_N^m ≤ -δ`
whenever `queueMin est < queueMax est`, strictly generalizing the paper's theorems while
recovering all three flagship examples; see `README.md#formalization-notes`.
-/

public section

open Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2002_08908

/-! ### 1. Euclidean queue embeddings and parallel/perpendicular projections -/

section QueueGeometry

/-- Canonical embedding of a real coordinate vector `Fin N → ℝ` into `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def realVec {N : ℕ} (v : Fin N → ℝ) : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 v
lemma realVec_def {N : ℕ} (v : Fin N → ℝ) : realVec v = WithLp.toLp 2 v := by rfl
@[simp, grind =] lemma realVec_apply {N : ℕ} (v : Fin N → ℝ) (n : Fin N) : realVec v n = v n := by
  rfl
/-- Canonical embedding of a discrete queue-length vector `q : Fin N → ℕ` into
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def queueVec {N : ℕ} (q : Fin N → ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun n ↦ (q n : ℝ))
lemma queueVec_def {N : ℕ} (q : Fin N → ℕ) :
    queueVec q = WithLp.toLp 2 (fun n ↦ (q n : ℝ)) := by rfl
@[simp, grind =] lemma queueVec_apply {N : ℕ} (q : Fin N → ℕ) (n : Fin N) :
    queueVec q n = (q n : ℝ) := by rfl
@[simp, grind =] lemma queueVec_zero {N : ℕ} : queueVec (0 : Fin N → ℕ) = 0 := by ext n; simp
/-- Unit diagonal vector `c = (1 / √N) (1, …, 1)` in `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def unitDiag (N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun _ ↦ 1 / Real.sqrt (N : ℝ))
lemma unitDiag_def (N : ℕ) : unitDiag N = WithLp.toLp 2 (fun _ ↦ 1 / Real.sqrt (N : ℝ)) := by rfl
@[simp, grind =] lemma unitDiag_apply (N : ℕ) (n : Fin N) :
    unitDiag N n = 1 / Real.sqrt (N : ℝ) := by rfl
/-- Norm squared identity `‖v‖ ^ 2 = ∑ n, (v n) ^ 2` on `EuclideanSpace ℝ (Fin N)`. -/
theorem norm_sq_eq_sum {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    ‖v‖ ^ 2 = ∑ n : Fin N, (v n) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun _ _ ↦ Real.norm_eq_abs _ ▸ sq_abs _
/-- Inner product expansion `⟪u, v⟫ = ∑ n, u n * v n` on `EuclideanSpace ℝ (Fin N)`. -/
theorem inner_eq_sum {N : ℕ} (u v : EuclideanSpace ℝ (Fin N)) :
    inner ℝ u v = ∑ n : Fin N, u n * v n := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- For `N > 0`, `unitDiag N` has unit Euclidean norm. -/
@[simp] theorem norm_unitDiag (N : ℕ) [NeZero N] : ‖unitDiag N‖ = 1 := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hsq : ‖unitDiag N‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum]
    have hc : (∑ _n : Fin N, (unitDiag N _n) ^ 2) = (N : ℝ) * (N : ℝ)⁻¹ := by
      simp [unitDiag_apply, one_div, Real.sq_sqrt hN.le]
    rw [hc, mul_inv_cancel₀ hN.ne']
  nlinarith [norm_nonneg (unitDiag N)]
/-- Parallel component `v_∥ = ⟪v, c⟫ c` along `unitDiag N`. -/
noncomputable def vecPar {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  inner ℝ v (unitDiag N) • unitDiag N
lemma vecPar_def {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    vecPar v = inner ℝ v (unitDiag N) • unitDiag N := by rfl
/-- Perpendicular component `v_⊥ = v - v_∥` orthogonal to `unitDiag N`. -/
noncomputable def vecPerp {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  v - vecPar v
lemma vecPerp_def {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) : vecPerp v = v - vecPar v := by rfl
/-- Parallel component `Q_∥` of a discrete queue vector `q : Fin N → ℕ`. -/
noncomputable def queuePar {N : ℕ} (q : Fin N → ℕ) : EuclideanSpace ℝ (Fin N) :=
  vecPar (queueVec q)
lemma queuePar_def {N : ℕ} (q : Fin N → ℕ) : queuePar q = vecPar (queueVec q) := by rfl
/-- Perpendicular component `Q_⊥` of a discrete queue vector `q : Fin N → ℕ`. -/
noncomputable def queuePerp {N : ℕ} (q : Fin N → ℕ) : EuclideanSpace ℝ (Fin N) :=
  vecPerp (queueVec q)
lemma queuePerp_def {N : ℕ} (q : Fin N → ℕ) : queuePerp q = vecPerp (queueVec q) := by rfl
/-- Total `ℓ¹` queue backlog `∑ n, (q n : ℝ)`. -/
def queueL1 {N : ℕ} (q : Fin N → ℕ) : ℝ := ∑ n : Fin N, (q n : ℝ)
lemma queueL1_def {N : ℕ} (q : Fin N → ℕ) : queueL1 q = ∑ n : Fin N, (q n : ℝ) := by rfl
@[simp, grind =] lemma queueL1_zero {N : ℕ} : queueL1 (0 : Fin N → ℕ) = 0 := by simp [queueL1_def]
theorem queueL1_nonneg {N : ℕ} (q : Fin N → ℕ) : 0 ≤ queueL1 q :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
/-- Average queue length `(∑ n, q n) / N`. -/
noncomputable def queueAvg {N : ℕ} (q : Fin N → ℕ) : ℝ := queueL1 q / (N : ℝ)
lemma queueAvg_def {N : ℕ} (q : Fin N → ℕ) : queueAvg q = queueL1 q / (N : ℝ) := by rfl
/-- Minimum queue length across `N > 0` servers. -/
def queueMin {N : ℕ} [NeZero N] (q : Fin N → ℕ) : ℕ := Finset.univ.inf' Finset.univ_nonempty q
lemma queueMin_def {N : ℕ} [NeZero N] (q : Fin N → ℕ) :
    queueMin q = Finset.univ.inf' Finset.univ_nonempty q := by rfl
/-- Maximum queue length across `N > 0` servers. -/
def queueMax {N : ℕ} [NeZero N] (q : Fin N → ℕ) : ℕ := Finset.univ.sup' Finset.univ_nonempty q
lemma queueMax_def {N : ℕ} [NeZero N] (q : Fin N → ℕ) :
    queueMax q = Finset.univ.sup' Finset.univ_nonempty q := by rfl
theorem queueMin_le {N : ℕ} [NeZero N] (q : Fin N → ℕ) (n : Fin N) : queueMin q ≤ q n :=
  Finset.inf'_le _ (Finset.mem_univ n)
theorem le_queueMax {N : ℕ} [NeZero N] (q : Fin N → ℕ) (n : Fin N) : q n ≤ queueMax q :=
  Finset.le_sup' _ (Finset.mem_univ n)
theorem queueMin_le_queueMax {N : ℕ} [NeZero N] (q : Fin N → ℕ) : queueMin q ≤ queueMax q :=
  (queueMin_le q ⟨0, NeZero.pos N⟩).trans (le_queueMax q ⟨0, NeZero.pos N⟩)
theorem exists_eq_queueMin {N : ℕ} [NeZero N] (q : Fin N → ℕ) : ∃ n : Fin N, q n = queueMin q :=
  let ⟨n, _, hn⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty q; ⟨n, hn.symm⟩
theorem exists_eq_queueMax {N : ℕ} [NeZero N] (q : Fin N → ℕ) : ∃ n : Fin N, q n = queueMax q :=
  let ⟨n, _, hn⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty q; ⟨n, hn.symm⟩

/-- Coordinate formula `(vecPar v) n = (∑ j, v j) / N`. -/
@[simp, grind =] theorem vecPar_apply {N : ℕ} [NeZero N] (v : EuclideanSpace ℝ (Fin N))
    (n : Fin N) : vecPar v n = (∑ j : Fin N, v j) / (N : ℝ) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [vecPar_def, PiLp.smul_apply, smul_eq_mul, inner_eq_sum, unitDiag_apply]
  simp_rw [unitDiag_apply, one_div]
  rw [← Finset.sum_mul, mul_assoc, ← mul_inv, Real.mul_self_sqrt hN.le, div_eq_mul_inv]

/-- Coordinate formula `(vecPerp v) n = v n - (∑ j, v j) / N`. -/
@[simp, grind =] theorem vecPerp_apply {N : ℕ} [NeZero N] (v : EuclideanSpace ℝ (Fin N))
    (n : Fin N) : vecPerp v n = v n - (∑ j : Fin N, v j) / (N : ℝ) := by
  rw [vecPerp_def, PiLp.sub_apply, vecPar_apply]

@[simp, grind =] theorem queuePar_apply {N : ℕ} [NeZero N] (q : Fin N → ℕ) (n : Fin N) :
    queuePar q n = queueAvg q := by rw [queuePar_def, vecPar_apply, queueAvg_def, queueL1_def]; simp

@[simp, grind =] theorem queuePerp_apply {N : ℕ} [NeZero N] (q : Fin N → ℕ) (n : Fin N) :
    queuePerp q n = (q n : ℝ) - queueAvg q := by
  rw [queuePerp_def, vecPerp_apply, queueAvg_def, queueL1_def]; simp

@[simp] theorem queuePerp_zero {N : ℕ} : queuePerp (0 : Fin N → ℕ) = 0 := by
  rw [queuePerp_def, queueVec_zero, vecPerp_def, vecPar_def, inner_zero_left, zero_smul, sub_zero]

/-- Linearity of `vecPar` and `vecPerp`. -/
theorem vecPar_sub {N : ℕ} (u v : EuclideanSpace ℝ (Fin N)) :
    vecPar (u - v) = vecPar u - vecPar v := by
  rw [vecPar_def, vecPar_def, vecPar_def, inner_sub_left, sub_smul]

theorem vecPerp_sub {N : ℕ} (u v : EuclideanSpace ℝ (Fin N)) :
    vecPerp (u - v) = vecPerp u - vecPerp v := by
  rw [vecPerp_def, vecPerp_def, vecPerp_def, vecPar_sub]; abel

/-- Coordinates of `vecPerp v` sum to `0`. -/
theorem sum_vecPerp {N : ℕ} [NeZero N] (v : EuclideanSpace ℝ (Fin N)) :
    (∑ n : Fin N, vecPerp v n) = 0 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp_rw [vecPerp_apply]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ hN, sub_self]

/-- Orthogonality `⟪vecPar u, vecPerp v⟫ = 0`. -/
theorem inner_vecPar_vecPerp {N : ℕ} [NeZero N] (u v : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (vecPar u) (vecPerp v) = 0 := by
  rw [inner_eq_sum]
  simp_rw [vecPar_apply]
  rw [← Finset.mul_sum, sum_vecPerp, mul_zero]

/-- Pythagorean decomposition `‖v‖ ^ 2 = ‖vecPar v‖ ^ 2 + ‖vecPerp v‖ ^ 2`. -/
theorem norm_sq_eq_vecPar_add_vecPerp {N : ℕ} [NeZero N] (v : EuclideanSpace ℝ (Fin N)) :
    ‖v‖ ^ 2 = ‖vecPar v‖ ^ 2 + ‖vecPerp v‖ ^ 2 := by
  have hv : v = vecPar v + vecPerp v := by rw [vecPerp_def]; abel
  conv_lhs => rw [hv]
  rw [norm_add_sq_real, inner_vecPar_vecPerp, mul_zero, add_zero]

/-- Orthogonal projection contractions `‖vecPar v‖ ≤ ‖v‖` and `‖vecPerp v‖ ≤ ‖v‖`. -/
theorem norm_vecPar_le {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) : ‖vecPar v‖ ≤ ‖v‖ := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [Subsingleton.elim (vecPar v) 0, Subsingleton.elim v 0]
  · have : NeZero N := ⟨hN⟩
    nlinarith [norm_sq_eq_vecPar_add_vecPerp v, sq_nonneg ‖vecPerp v‖, norm_nonneg v,
      norm_nonneg (vecPar v)]

theorem norm_vecPerp_le {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) : ‖vecPerp v‖ ≤ ‖v‖ := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [Subsingleton.elim (vecPerp v) 0, Subsingleton.elim v 0]
  · have : NeZero N := ⟨hN⟩
    nlinarith [norm_sq_eq_vecPar_add_vecPerp v, sq_nonneg ‖vecPar v‖, norm_nonneg v,
      norm_nonneg (vecPerp v)]

theorem norm_queuePerp_le_norm_queueVec {N : ℕ} (q : Fin N → ℕ) :
    ‖queuePerp q‖ ≤ ‖queueVec q‖ :=
  norm_vecPerp_le (queueVec q)

/-- Norm of `queuePar q` equals `queueL1 q / √N`. -/
theorem norm_queuePar_sq {N : ℕ} [NeZero N] (q : Fin N → ℕ) :
    ‖queuePar q‖ ^ 2 = queueL1 q ^ 2 / (N : ℝ) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [norm_sq_eq_sum]
  simp_rw [queuePar_apply, queueAvg_def, div_pow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN.ne']

/-- Cauchy–Schwarz `ℓ¹–ℓ²` bound `∑ n, |v n| ≤ √N * ‖v‖`. -/
theorem sum_abs_le_sqrt_mul_norm {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    (∑ n : Fin N, |v n|) ≤ Real.sqrt (N : ℝ) * ‖v‖ := by
  have hsq : (∑ n : Fin N, |v n|) ^ 2 ≤ (N : ℝ) * ‖v‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun _ ↦ (1 : ℝ)) (fun n ↦ |v n|)
    simpa [norm_sq_eq_sum, sq_abs] using hcs
  have hrhs : (Real.sqrt (N : ℝ) * ‖v‖) ^ 2 = (N : ℝ) * ‖v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have h0 : 0 ≤ Real.sqrt (N : ℝ) * ‖v‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hlhs : 0 ≤ ∑ n : Fin N, |v n| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  nlinarith

/-- `‖queueVec q‖ ≤ queueL1 q` for nonnegative integer queues. -/
theorem norm_queueVec_le_queueL1 {N : ℕ} (q : Fin N → ℕ) : ‖queueVec q‖ ≤ queueL1 q := by
  have hle : ‖queueVec q‖ ^ 2 ≤ queueL1 q ^ 2 := by
    rw [norm_sq_eq_sum, queueL1_def]
    simpa using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun n : Fin N ↦ (q n : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
  nlinarith [norm_nonneg (queueVec q), queueL1_nonneg q]

/-- Spread upper bound `‖queuePerp q‖ ≤ √N * (queueMax q - queueMin q)` (`appendix.tex:119`). -/
theorem norm_queuePerp_le_sqrt_mul_max_sub_min {N : ℕ} [NeZero N] (q : Fin N → ℕ) :
    ‖queuePerp q‖ ≤ Real.sqrt (N : ℝ) * ((queueMax q : ℝ) - (queueMin q : ℝ)) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hmin_avg : (queueMin q : ℝ) ≤ queueAvg q := by
    rw [queueAvg_def, le_div_iff₀ hN, queueL1_def]
    calc (queueMin q : ℝ) * (N : ℝ)
        = ∑ _n : Fin N, (queueMin q : ℝ) := by simp [mul_comm]
      _ ≤ ∑ n : Fin N, (q n : ℝ) :=
        Finset.sum_le_sum fun n _ ↦ Nat.cast_le.mpr (queueMin_le q n)
  have havg_max : queueAvg q ≤ (queueMax q : ℝ) := by
    rw [queueAvg_def, div_le_iff₀ hN, queueL1_def]
    calc (∑ n : Fin N, (q n : ℝ))
        ≤ ∑ _n : Fin N, (queueMax q : ℝ) :=
          Finset.sum_le_sum fun n _ ↦ Nat.cast_le.mpr (le_queueMax q n)
      _ = (queueMax q : ℝ) * (N : ℝ) := by simp [mul_comm]
  have hcoord (n : Fin N) : |queuePerp q n| ≤ (queueMax q : ℝ) - (queueMin q : ℝ) := by
    rw [queuePerp_apply, abs_le]
    have h1 : (queueMin q : ℝ) ≤ (q n : ℝ) := Nat.cast_le.mpr (queueMin_le q n)
    have h2 : (q n : ℝ) ≤ (queueMax q : ℝ) := Nat.cast_le.mpr (le_queueMax q n)
    constructor <;> linarith
  have hsq :
      ‖queuePerp q‖ ^ 2 ≤ (Real.sqrt (N : ℝ) * ((queueMax q : ℝ) - (queueMin q : ℝ))) ^ 2 := by
    rw [norm_sq_eq_sum, mul_pow, Real.sq_sqrt hN.le]
    calc (∑ n : Fin N, (queuePerp q n) ^ 2)
        ≤ ∑ _n : Fin N, ((queueMax q : ℝ) - (queueMin q : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun n _ ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcoord n) 2
      _ = (N : ℝ) * ((queueMax q : ℝ) - (queueMin q : ℝ)) ^ 2 := by simp
  have hrhs : 0 ≤ Real.sqrt (N : ℝ) * ((queueMax q : ℝ) - (queueMin q : ℝ)) :=
    mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr (queueMin_le_queueMax q)))
  nlinarith [norm_nonneg (queuePerp q)]

end QueueGeometry

/-! ### 2. Work-conserving queue dynamics and drift inequalities -/

section QueueDynamics

/-- Work-conserving queue evolution `Q_n(t+1) = Q_n(t) + A_n(t) - S_n(t)` (truncated in `ℕ`). -/
def nextQueue {N : ℕ} (q a s : Fin N → ℕ) : Fin N → ℕ := fun n ↦ q n + a n - s n
lemma nextQueue_def {N : ℕ} (q a s : Fin N → ℕ) :
    nextQueue q a s = fun n ↦ q n + a n - s n := by rfl
@[simp, grind =] lemma nextQueue_apply {N : ℕ} (q a s : Fin N → ℕ) (n : Fin N) :
    nextQueue q a s n = q n + a n - s n := by rfl
/-- Unused service `U_n(t) = max(S_n(t) - Q_n(t) - A_n(t), 0)` due to an empty queue. -/
def unusedService {N : ℕ} (q a s : Fin N → ℕ) : Fin N → ℕ := fun n ↦ s n - (q n + a n)
lemma unusedService_def {N : ℕ} (q a s : Fin N → ℕ) :
    unusedService q a s = fun n ↦ s n - (q n + a n) := by rfl
@[simp, grind =] lemma unusedService_apply {N : ℕ} (q a s : Fin N → ℕ) (n : Fin N) :
    unusedService q a s n = s n - (q n + a n) := by rfl
/-- Unused service never exceeds offered service: `U_n(t) ≤ S_n(t)`. -/
theorem unusedService_le_service {N : ℕ} (q a s : Fin N → ℕ) (n : Fin N) :
    unusedService q a s n ≤ s n := Nat.sub_le _ _
/-- Exact real-valued queue evolution `Q_n(t+1) = Q_n(t) + A_n(t) - S_n(t) + U_n(t)`. -/
theorem nextQueue_cast_eq {N : ℕ} (q a s : Fin N → ℕ) (n : Fin N) :
    (nextQueue q a s n : ℝ) =
      (q n : ℝ) + (a n : ℝ) - (s n : ℝ) + (unusedService q a s n : ℝ) := by
  simp only [nextQueue_apply, unusedService_apply]
  by_cases h : s n ≤ q n + a n
  · rw [Nat.cast_sub h, Nat.sub_eq_zero_of_le h, Nat.cast_zero, Nat.cast_add]; ring
  · push Not at h
    rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero, Nat.cast_sub h.le, Nat.cast_add]; ring
/-- Real `max` characterization `U_n(t) = max(S_n(t) - Q_n(t) - A_n(t), 0)`. -/
theorem unusedService_cast_eq_max {N : ℕ} (q a s : Fin N → ℕ) (n : Fin N) :
    (unusedService q a s n : ℝ) = max ((s n : ℝ) - (q n : ℝ) - (a n : ℝ)) 0 := by
  simp only [unusedService_apply]
  by_cases h : q n + a n ≤ s n
  · rw [Nat.cast_sub h, Nat.cast_add]
    have hge : 0 ≤ (s n : ℝ) - (q n : ℝ) - (a n : ℝ) := by
      have : ((q n + a n : ℕ) : ℝ) ≤ (s n : ℝ) := Nat.cast_le.mpr h; push_cast at this; linarith
    rw [max_eq_left hge]; ring
  · push Not at h
    rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero]
    have hle : (s n : ℝ) - (q n : ℝ) - (a n : ℝ) ≤ 0 := by
      have : (s n : ℝ) ≤ ((q n + a n : ℕ) : ℝ) := Nat.cast_le.mpr h.le; push_cast at this; linarith
    rw [max_eq_right hle]
/-- Aggregate `ℓ¹` queue balance:
`queueL1 (nextQueue q a s) = queueL1 q + queueL1 a - queueL1 s + queueL1 u`. -/
theorem queueL1_nextQueue_eq {N : ℕ} (q a s : Fin N → ℕ) :
    queueL1 (nextQueue q a s) =
      queueL1 q + queueL1 a - queueL1 s + queueL1 (unusedService q a s) := by
  simp_rw [queueL1_def, nextQueue_cast_eq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
/-- Work-conserving complementarity: `Q_n(t+1) * U_n(t) = 0`. -/
theorem nextQueue_mul_unusedService_eq_zero {N : ℕ} (q a s : Fin N → ℕ) (n : Fin N) :
    nextQueue q a s n * unusedService q a s n = 0 := by
  simp only [nextQueue_apply, unusedService_apply]
  by_cases h : s n ≤ q n + a n
  · rw [Nat.sub_eq_zero_of_le h, mul_zero]
  · push Not at h; rw [Nat.sub_eq_zero_of_le h.le, zero_mul]

/-- Perpendicular cross-term identity `‖Q(t+1)‖₁ ‖U(t)‖₁ = N ⟪U(t), -Q_⊥(t+1)⟫`
(`proof.tex:345`). -/
theorem queueL1_nextQueue_mul_unusedService {N : ℕ} [NeZero N] (q a s : Fin N → ℕ) :
    queueL1 (nextQueue q a s) * queueL1 (unusedService q a s) =
      (N : ℝ) * inner ℝ (queueVec (unusedService q a s)) (-queuePerp (nextQueue q a s)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [inner_eq_sum]
  have horth : ∑ n : Fin N, (unusedService q a s n : ℝ) * (nextQueue q a s n : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have h0 := congrArg (Nat.cast (R := ℝ)) (nextQueue_mul_unusedService_eq_zero q a s n)
    push_cast at h0; linarith
  calc queueL1 (nextQueue q a s) * queueL1 (unusedService q a s)
      = queueL1 (nextQueue q a s) * ∑ n : Fin N, (unusedService q a s n : ℝ) -
          (N : ℝ) * ∑ n : Fin N, (unusedService q a s n : ℝ) * (nextQueue q a s n : ℝ) := by
          rw [horth, mul_zero, sub_zero, queueL1_def (unusedService q a s)]
    _ = ∑ n : Fin N, (N : ℝ) * ((unusedService q a s n : ℝ) *
          (queueAvg (nextQueue q a s) - (nextQueue q a s n : ℝ))) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [queueAvg_def]; field_simp [hN]
    _ = (N : ℝ) * ∑ n : Fin N,
          queueVec (unusedService q a s) n * (-queuePerp (nextQueue q a s)) n := by
          rw [← Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun n _ ↦ by simp [queuePerp_apply]

/-- Quadratic `ℓ²` step upper bound (`proof.tex:65-66`). -/
theorem norm_queueVec_nextQueue_sq_sub_le {N : ℕ} (q a s : Fin N → ℕ) :
    ‖queueVec (nextQueue q a s)‖ ^ 2 - ‖queueVec q‖ ^ 2 ≤
      2 * inner ℝ (queueVec q) (queueVec a - queueVec s) + ‖queueVec a - queueVec s‖ ^ 2 := by
  have hpt (n : Fin N) : (nextQueue q a s n : ℝ) ^ 2 ≤ ((q n : ℝ) + (a n : ℝ) - (s n : ℝ)) ^ 2 := by
    simp only [nextQueue_apply]
    by_cases h : s n ≤ q n + a n
    · rw [Nat.cast_sub h, Nat.cast_add]
    · push Not at h
      rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
  rw [norm_sq_eq_sum, norm_sq_eq_sum, norm_sq_eq_sum, inner_eq_sum]
  have hsum_le : (∑ n : Fin N, (queueVec (nextQueue q a s) n) ^ 2) ≤
      ∑ n : Fin N, ((q n : ℝ) + (a n : ℝ) - (s n : ℝ)) ^ 2 :=
    Finset.sum_le_sum (f := fun n : Fin N ↦ (queueVec (nextQueue q a s) n) ^ 2)
      (g := fun n : Fin N ↦ ((q n : ℝ) + (a n : ℝ) - (s n : ℝ)) ^ 2)
      fun n _ ↦ by simpa only [queueVec_apply] using hpt n
  have halg : (∑ n : Fin N, ((q n : ℝ) + (a n : ℝ) - (s n : ℝ)) ^ 2) -
      (∑ n : Fin N, (queueVec q n) ^ 2) =
      2 * (∑ n : Fin N, queueVec q n * (queueVec a - queueVec s) n) +
        ∑ n : Fin N, ((queueVec a - queueVec s) n) ^ 2 := by
    simp only [queueVec_apply, PiLp.sub_apply]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  linarith

/-- Perpendicular quadratic step upper bound (`proof.tex:209`). -/
theorem norm_queuePerp_nextQueue_sq_sub_le {N : ℕ} [NeZero N] (q a s : Fin N → ℕ) :
    ‖queuePerp (nextQueue q a s)‖ ^ 2 - ‖queuePerp q‖ ^ 2 ≤
      2 * inner ℝ (queuePerp q) (queueVec a - queueVec s) + ‖queueVec a - queueVec s‖ ^ 2 := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hpyth1 : ‖queueVec (nextQueue q a s)‖ ^ 2 =
      ‖queuePar (nextQueue q a s)‖ ^ 2 + ‖queuePerp (nextQueue q a s)‖ ^ 2 := by
    simpa only [queuePar_def, queuePerp_def] using
      norm_sq_eq_vecPar_add_vecPerp (queueVec (nextQueue q a s))
  have hpyth0 : ‖queueVec q‖ ^ 2 = ‖queuePar q‖ ^ 2 + ‖queuePerp q‖ ^ 2 := by
    simpa only [queuePar_def, queuePerp_def] using norm_sq_eq_vecPar_add_vecPerp (queueVec q)
  have hpar : 2 * inner ℝ (queuePar q) (queueVec a - queueVec s) ≤
      ‖queuePar (nextQueue q a s)‖ ^ 2 - ‖queuePar q‖ ^ 2 := by
    rw [norm_queuePar_sq, norm_queuePar_sq, queueL1_nextQueue_eq, inner_eq_sum]
    have hinner : (∑ n : Fin N, queuePar q n * (queueVec a - queueVec s) n) =
        queueL1 q * (queueL1 a - queueL1 s) / (N : ℝ) := by
      simp_rw [queuePar_apply, PiLp.sub_apply, queueVec_apply]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← queueL1_def, ← queueL1_def, queueAvg_def,
        div_mul_eq_mul_div]
    rw [hinner, ← sub_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hN.le
    have hq0 : 0 ≤ queueL1 q := queueL1_nonneg q
    have hu0 : 0 ≤ queueL1 (unusedService q a s) := queueL1_nonneg _
    nlinarith [sq_nonneg (queueL1 a - queueL1 s + queueL1 (unusedService q a s)),
      mul_nonneg hq0 hu0]
  have hsplit : inner ℝ (queueVec q) (queueVec a - queueVec s) =
      inner ℝ (queuePar q) (queueVec a - queueVec s) +
        inner ℝ (queuePerp q) (queueVec a - queueVec s) := by
    have hq : queueVec q = queuePar q + queuePerp q := by
      rw [queuePar_def, queuePerp_def, vecPerp_def]; abel
    conv_lhs => rw [hq]
    exact inner_add_left _ _ _
  have htot := norm_queueVec_nextQueue_sq_sub_le q a s
  linarith

/-- Concave square-root inequality `√y - √x ≤ (y - x) / (2 √x)` for `x > 0`, `y ≥ 0`
(`proof.tex:177`). -/
theorem sqrt_sub_sqrt_le_div_two_sqrt {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    Real.sqrt y - Real.sqrt x ≤ (y - x) / (2 * Real.sqrt x) := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  rw [le_div_iff₀ (by positivity)]
  have hsq : 0 ≤ (Real.sqrt y - Real.sqrt x) ^ 2 := sq_nonneg _
  nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt hy]

/-- One-step `ℓ²` increment bound `‖Q(t+1) - Q(t)‖ ≤ ‖A(t)‖ + 2 ‖S(t)‖` (`proof.tex:168`). -/
theorem norm_queueVec_nextQueue_sub_le {N : ℕ} (q a s : Fin N → ℕ) :
    ‖queueVec (nextQueue q a s) - queueVec q‖ ≤ ‖queueVec a‖ + 2 * ‖queueVec s‖ := by
  have heq : queueVec (nextQueue q a s) - queueVec q =
      queueVec a - queueVec s + queueVec (unusedService q a s) := by
    ext n
    simp only [PiLp.sub_apply, PiLp.add_apply, queueVec_apply, nextQueue_cast_eq]
    ring
  have hu : ‖queueVec (unusedService q a s)‖ ≤ ‖queueVec s‖ := by
    have hsq : ‖queueVec (unusedService q a s)‖ ^ 2 ≤ ‖queueVec s‖ ^ 2 := by
      rw [norm_sq_eq_sum, norm_sq_eq_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      simp only [queueVec_apply]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (unusedService_le_service q a s n)) 2
    nlinarith [norm_nonneg (queueVec (unusedService q a s)), norm_nonneg (queueVec s)]
  rw [heq]
  calc ‖queueVec a - queueVec s + queueVec (unusedService q a s)‖
      ≤ ‖queueVec a - queueVec s‖ + ‖queueVec (unusedService q a s)‖ := norm_add_le _ _
    _ ≤ ‖queueVec a‖ + ‖queueVec s‖ + ‖queueVec s‖ :=
      add_le_add (norm_sub_le _ _) hu
    _ = ‖queueVec a‖ + 2 * ‖queueVec s‖ := by ring

/-- One-step perpendicular norm increment bound (`proof.tex:205`). -/
theorem abs_norm_queuePerp_nextQueue_sub_le {N : ℕ} (q a s : Fin N → ℕ) :
    |‖queuePerp (nextQueue q a s)‖ - ‖queuePerp q‖| ≤
      2 * (‖queueVec a‖ + 2 * ‖queueVec s‖) := by
  calc |‖queuePerp (nextQueue q a s)‖ - ‖queuePerp q‖|
      ≤ ‖queuePerp (nextQueue q a s) - queuePerp q‖ := abs_norm_sub_norm_le _ _
    _ = ‖vecPerp (queueVec (nextQueue q a s) - queueVec q)‖ := by
      rw [queuePerp_def, queuePerp_def, ← vecPerp_sub]
    _ ≤ ‖queueVec (nextQueue q a s) - queueVec q‖ := norm_vecPerp_le _
    _ ≤ ‖queueVec a‖ + 2 * ‖queueVec s‖ := norm_queueVec_nextQueue_sub_le q a s
    _ ≤ 2 * (‖queueVec a‖ + 2 * ‖queueVec s‖) := by
      linarith [norm_nonneg (queueVec a), norm_nonneg (queueVec s)]

end QueueDynamics

/-! ### 3. Dispatching strategies, sorting permutations, and tilted preferences -/

section DispatchingPreference

/-- A local-estimation dispatching strategy for `M` dispatchers and `N` servers: each dispatcher
`m` selects a server purely as a function of its local queue-length estimate `Fin N → ℕ`. -/
@[ext]
structure DispatchStrategy (M N : ℕ) where
  /-- Probability distribution over servers chosen by dispatcher `m` given local estimates `est`. -/
  routePMF : Fin M → (Fin N → ℕ) → PMF (Fin N)

/-- Probability `P_n^m` that dispatcher `m` routes new arrivals to server `n` given local
estimates `est` (`model.tex:94`). -/
noncomputable def DispatchStrategy.routeProb {M N : ℕ} (d : DispatchStrategy M N)
    (m : Fin M) (est : Fin N → ℕ) (n : Fin N) : ℝ := ((d.routePMF m est) n).toReal
lemma DispatchStrategy.routeProb_def {M N : ℕ} (d : DispatchStrategy M N)
    (m : Fin M) (est : Fin N → ℕ) (n : Fin N) :
    d.routeProb m est n = ((d.routePMF m est) n).toReal := by rfl

theorem DispatchStrategy.routeProb_nonneg {M N : ℕ} (d : DispatchStrategy M N)
    (m : Fin M) (est : Fin N → ℕ) (n : Fin N) : 0 ≤ d.routeProb m est n := ENNReal.toReal_nonneg
theorem DispatchStrategy.routeProb_le_one {M N : ℕ} (d : DispatchStrategy M N)
    (m : Fin M) (est : Fin N → ℕ) (n : Fin N) : d.routeProb m est n ≤ 1 := by
  rw [routeProb_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (d.routePMF m est).coe_le_one n)
@[simp] theorem DispatchStrategy.sum_routeProb {M N : ℕ} (d : DispatchStrategy M N)
    (m : Fin M) (est : Fin N → ℕ) : (∑ n : Fin N, d.routeProb m est n) = 1 := by
  simp only [routeProb_def]
  rw [← ENNReal.toReal_sum (fun n _ ↦ (d.routePMF m est).apply_ne_top n)]
  have hts := (d.routePMF m est).tsum_coe; rw [tsum_fintype] at hts
  rw [hts, ENNReal.toReal_one]

/-- Routing probability bias `β_n^m = P_n^m - μ_n / μ_Σ` relative to service-weighted random
routing (`model.tex:94`). -/
noncomputable def dispatchBeta {M N : ℕ} (μ : Fin N → ℝ) (d : DispatchStrategy M N)
    (m : Fin M) (est : Fin N → ℕ) (n : Fin N) : ℝ := d.routeProb m est n - μ n / ∑ j : Fin N, μ j
lemma dispatchBeta_def {M N : ℕ} (μ : Fin N → ℝ) (d : DispatchStrategy M N)
    (m : Fin M) (est : Fin N → ℕ) (n : Fin N) :
    dispatchBeta μ d m est n = d.routeProb m est n - μ n / ∑ j : Fin N, μ j := by rfl
theorem sum_dispatchBeta {M N : ℕ} {μ : Fin N → ℝ} (hμ : ∑ j : Fin N, μ j ≠ 0)
    (d : DispatchStrategy M N) (m : Fin M) (est : Fin N → ℕ) :
    (∑ n : Fin N, dispatchBeta μ d m est n) = 0 := by
  simp_rw [dispatchBeta_def]
  rw [Finset.sum_sub_distrib, d.sum_routeProb m est, ← Finset.sum_div, div_self hμ, sub_self]
theorem abs_dispatchBeta_le_one {M N : ℕ} {μ : Fin N → ℝ} (hμ : ∀ j, 0 < μ j)
    (d : DispatchStrategy M N) (m : Fin M) (est : Fin N → ℕ) (n : Fin N) :
    |dispatchBeta μ d m est n| ≤ 1 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · exact Fin.elim0 n
  have hsum : 0 < ∑ j : Fin N, μ j :=
    Finset.sum_pos (fun j _ ↦ hμ j) ⟨⟨0, Nat.pos_of_ne_zero hN0⟩, Finset.mem_univ _⟩
  have hn_le : μ n ≤ ∑ j : Fin N, μ j :=
    Finset.single_le_sum (fun j _ ↦ (hμ j).le) (Finset.mem_univ n)
  have hdiv0 : 0 ≤ μ n / ∑ j : Fin N, μ j := div_nonneg (hμ n).le hsum.le
  have hdiv1 : μ n / ∑ j : Fin N, μ j ≤ 1 := (div_le_one hsum).mpr hn_le
  rw [dispatchBeta_def, abs_le]
  constructor <;> linarith [d.routeProb_nonneg m est n, d.routeProb_le_one m est n]

/-- Predicate that `σ : Equiv.Perm (Fin N)` sorts `est : Fin N → ℕ` in nondecreasing order:
`est (σ 0) ≤ est (σ 1) ≤ … ≤ est (σ (N - 1))` (`model.tex:99`). -/
def IsEstSortingPerm {N : ℕ} (est : Fin N → ℕ) (σ : Equiv.Perm (Fin N)) : Prop :=
  Monotone (fun n : Fin N ↦ est (σ n))
@[simp, grind =] theorem isEstSortingPerm_iff {N : ℕ} {est : Fin N → ℕ} {σ : Equiv.Perm (Fin N)} :
    IsEstSortingPerm est σ ↔ Monotone (fun n : Fin N ↦ est (σ n)) := by rfl
theorem exists_isEstSortingPerm {N : ℕ} (est : Fin N → ℕ) :
    ∃ σ : Equiv.Perm (Fin N), IsEstSortingPerm est σ := ⟨Tuple.sort est, Tuple.monotone_sort est⟩
theorem IsEstSortingPerm.apply_zero_eq_queueMin {N : ℕ} [NeZero N] {est : Fin N → ℕ}
    {σ : Equiv.Perm (Fin N)} (hσ : IsEstSortingPerm est σ) :
    est (σ ⟨0, NeZero.pos N⟩) = queueMin est := by
  refine le_antisymm (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_) (queueMin_le est _)
  rw [isEstSortingPerm_iff] at hσ; simpa using hσ (Fin.zero_le (σ.symm j))
theorem IsEstSortingPerm.apply_last_eq_queueMax {N : ℕ} [NeZero N] {est : Fin N → ℕ}
    {σ : Equiv.Perm (Fin N)} (hσ : IsEstSortingPerm est σ) :
    est (σ ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩) = queueMax est := by
  refine le_antisymm (le_queueMax est _) (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_)
  rw [isEstSortingPerm_iff] at hσ
  have hle : σ.symm j ≤ ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ :=
    Fin.le_def.mpr (Nat.le_sub_one_of_lt (σ.symm j).2)
  simpa using hσ hle

/-- Dispatching preference vector `Δ_n^m = β_{σ(n)}^m` (`model.tex:96-102`). -/
noncomputable def dispatchPref {M N : ℕ} (μ : Fin N → ℝ) (d : DispatchStrategy M N)
    (m : Fin M) (est : Fin N → ℕ) (σ : Equiv.Perm (Fin N)) (n : Fin N) : ℝ :=
  dispatchBeta μ d m est (σ n)
lemma dispatchPref_def {M N : ℕ} (μ : Fin N → ℝ) (d : DispatchStrategy M N)
    (m : Fin M) (est : Fin N → ℕ) (σ : Equiv.Perm (Fin N)) (n : Fin N) :
    dispatchPref μ d m est σ n = dispatchBeta μ d m est (σ n) := by rfl
theorem sum_dispatchPref {M N : ℕ} {μ : Fin N → ℝ} (hμ : ∑ j : Fin N, μ j ≠ 0)
    (d : DispatchStrategy M N) (m : Fin M) (est : Fin N → ℕ) (σ : Equiv.Perm (Fin N)) :
    (∑ n : Fin N, dispatchPref μ d m est σ n) = 0 := by
  rw [show (∑ n : Fin N, dispatchPref μ d m est σ n) = ∑ n : Fin N, dispatchBeta μ d m est n by
    simpa only [dispatchPref_def] using Equiv.sum_comp σ (fun n ↦ dispatchBeta μ d m est n)]
  exact sum_dispatchBeta hμ d m est

/-- **Tilted dispatching strategy** at dispatcher `m` (`model.tex:105-107`, strict threshold split
`n < k` vs `k ≤ n` for `k ∈ {2, …, N}`, i.e. `1 ≤ k.1` in `0`-indexed `Fin N`). -/
def DispatchStrategy.IsTiltedAt {M N : ℕ} (d : DispatchStrategy M N) (μ : Fin N → ℝ)
    (m : Fin M) : Prop :=
  ∀ est : Fin N → ℕ, ∃ σ : Equiv.Perm (Fin N), IsEstSortingPerm est σ ∧
    ∃ k : Fin N, 1 ≤ k.1 ∧ (∀ n : Fin N, n < k → 0 ≤ dispatchPref μ d m est σ n) ∧
      (∀ n : Fin N, k ≤ n → dispatchPref μ d m est σ n ≤ 0)
theorem DispatchStrategy.isTiltedAt_iff {M N : ℕ} {d : DispatchStrategy M N} {μ : Fin N → ℝ}
    {m : Fin M} :
    d.IsTiltedAt μ m ↔
      ∀ est : Fin N → ℕ, ∃ σ : Equiv.Perm (Fin N), IsEstSortingPerm est σ ∧
        ∃ k : Fin N, 1 ≤ k.1 ∧ (∀ n : Fin N, n < k → 0 ≤ dispatchPref μ d m est σ n) ∧
          (∀ n : Fin N, k ≤ n → dispatchPref μ d m est σ n ≤ 0) := by rfl

/-- A dispatching strategy is **tilted** if it is tilted at every dispatcher `m`. -/
def DispatchStrategy.IsTilted {M N : ℕ} (d : DispatchStrategy M N) (μ : Fin N → ℝ) : Prop :=
  ∀ m : Fin M, d.IsTiltedAt μ m
theorem DispatchStrategy.isTilted_iff {M N : ℕ} {d : DispatchStrategy M N} {μ : Fin N → ℝ} :
    d.IsTilted μ ↔ ∀ m : Fin M, d.IsTiltedAt μ m := by rfl

/-- Literal overlap/fixed-`k` phrasing of Definition 5 (`model.tex:106`: single `k` for all `est`
with `n ≤ k` and `k ≤ n`), recorded for `README.md#formalization-notes` comparison. -/
def DispatchStrategy.IsLiteralOverlapTiltedAt {M N : ℕ} (d : DispatchStrategy M N)
    (μ : Fin N → ℝ) (m : Fin M) : Prop :=
  ∃ k : Fin N, 1 ≤ k.1 ∧ ∀ est : Fin N → ℕ, ∃ σ : Equiv.Perm (Fin N), IsEstSortingPerm est σ ∧
    (∀ n : Fin N, n ≤ k → 0 ≤ dispatchPref μ d m est σ n) ∧
    (∀ n : Fin N, k ≤ n → dispatchPref μ d m est σ n ≤ 0)
theorem DispatchStrategy.isLiteralOverlapTiltedAt_iff {M N : ℕ} {d : DispatchStrategy M N}
    {μ : Fin N → ℝ} {m : Fin M} :
    d.IsLiteralOverlapTiltedAt μ m ↔
      ∃ k : Fin N, 1 ≤ k.1 ∧ ∀ est : Fin N → ℕ, ∃ σ : Equiv.Perm (Fin N),
        IsEstSortingPerm est σ ∧ (∀ n : Fin N, n ≤ k → 0 ≤ dispatchPref μ d m est σ n) ∧
        (∀ n : Fin N, k ≤ n → dispatchPref μ d m est σ n ≤ 0) := by rfl
theorem DispatchStrategy.IsLiteralOverlapTiltedAt.isTiltedAt {M N : ℕ} {d : DispatchStrategy M N}
    {μ : Fin N → ℝ} {m : Fin M} (h : d.IsLiteralOverlapTiltedAt μ m) : d.IsTiltedAt μ m := by
  obtain ⟨k, hk, hall⟩ := h; intro est; obtain ⟨σ, hσ, hle, hge⟩ := hall est
  exact ⟨σ, hσ, k, hk, fun n hn ↦ hle n hn.le, hge⟩

private lemma sum_mono_mul_sign_split_nonpos {N : ℕ} {q Δ : Fin N → ℝ} (hq : Monotone q)
    (hsum : (∑ n : Fin N, Δ n) = 0) (k : Fin N)
    (hpos : ∀ n : Fin N, n < k → 0 ≤ Δ n) (hneg : ∀ n : Fin N, k ≤ n → Δ n ≤ 0) :
    (∑ n : Fin N, q n * Δ n) ≤ 0 := by
  have hshift : (∑ n : Fin N, q n * Δ n) = ∑ n : Fin N, (q n - q k) * Δ n := by
    simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero, sub_zero]
  rw [hshift]; refine Finset.sum_nonpos fun n _ ↦ ?_
  by_cases hnk : n < k
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hq hnk.le)) (hpos n hnk)
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hq (not_lt.mp hnk)))
      (hneg n (not_lt.mp hnk))

/-- **Tilted drift inequality (, `proof.tex:125-130`):** under a tilted dispatching
strategy, `∑ n, est_n * β_n^m ≤ 0`. -/
theorem sum_est_mul_dispatchBeta_nonpos {M N : ℕ} {μ : Fin N → ℝ} (hμ : ∑ j : Fin N, μ j ≠ 0)
    {d : DispatchStrategy M N} {m : Fin M} (htilt : d.IsTiltedAt μ m) (est : Fin N → ℕ) :
    (∑ n : Fin N, (est n : ℝ) * dispatchBeta μ d m est n) ≤ 0 := by
  obtain ⟨σ, hσ, k, -, hpos, hneg⟩ := htilt est
  rw [← Equiv.sum_comp σ (fun n ↦ (est n : ℝ) * dispatchBeta μ d m est n)]
  simp_rw [← dispatchPref_def]
  exact sum_mono_mul_sign_split_nonpos
    (fun i j hij ↦ Nat.cast_le.mpr ((isEstSortingPerm_iff.mp hσ) hij))
    (sum_dispatchPref hμ d m est σ) k hpos hneg

/-- **`δ`-tilted dispatching strategy** at dispatcher `m` (`model.tex:109-111`, requiring
`Δ_1^m ≥ δ` and `Δ_N^m ≤ -δ` whenever not all local estimates coincide). -/
def DispatchStrategy.IsDeltaTiltedAt {M N : ℕ} [NeZero N] (d : DispatchStrategy M N)
    (μ : Fin N → ℝ) (m : Fin M) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ est : Fin N → ℕ, ∃ σ : Equiv.Perm (Fin N), IsEstSortingPerm est σ ∧
    (∃ k : Fin N, 1 ≤ k.1 ∧ (∀ n : Fin N, n < k → 0 ≤ dispatchPref μ d m est σ n) ∧
      (∀ n : Fin N, k ≤ n → dispatchPref μ d m est σ n ≤ 0)) ∧
    (queueMin est < queueMax est →
      δ ≤ dispatchPref μ d m est σ ⟨0, NeZero.pos N⟩ ∧
      dispatchPref μ d m est σ ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ ≤ -δ)
theorem DispatchStrategy.isDeltaTiltedAt_iff {M N : ℕ} [NeZero N] {d : DispatchStrategy M N}
    {μ : Fin N → ℝ} {m : Fin M} {δ : ℝ} :
    d.IsDeltaTiltedAt μ m δ ↔
      0 < δ ∧ ∀ est : Fin N → ℕ, ∃ σ : Equiv.Perm (Fin N), IsEstSortingPerm est σ ∧
        (∃ k : Fin N, 1 ≤ k.1 ∧ (∀ n : Fin N, n < k → 0 ≤ dispatchPref μ d m est σ n) ∧
          (∀ n : Fin N, k ≤ n → dispatchPref μ d m est σ n ≤ 0)) ∧
        (queueMin est < queueMax est →
          δ ≤ dispatchPref μ d m est σ ⟨0, NeZero.pos N⟩ ∧
          dispatchPref μ d m est σ ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ ≤ -δ) := by
  rfl

/-- A dispatching strategy is **`δ`-tilted** if it is `δ`-tilted at every dispatcher `m`. -/
def DispatchStrategy.IsDeltaTilted {M N : ℕ} [NeZero N] (d : DispatchStrategy M N)
    (μ : Fin N → ℝ) (δ : ℝ) : Prop := ∀ m : Fin M, d.IsDeltaTiltedAt μ m δ
theorem DispatchStrategy.isDeltaTilted_iff {M N : ℕ} [NeZero N] {d : DispatchStrategy M N}
    {μ : Fin N → ℝ} {δ : ℝ} : d.IsDeltaTilted μ δ ↔ ∀ m : Fin M, d.IsDeltaTiltedAt μ m δ := by rfl

/-- Unconditional variant requiring `Δ_1^m ≥ δ` and `Δ_N^m ≤ -δ` even when `est` is constant
(satisfied by L-JSQ and L-Pod, failed by L-JBA at constant `est`). -/
def DispatchStrategy.IsUnconditionalDeltaTiltedAt {M N : ℕ} [NeZero N]
    (d : DispatchStrategy M N) (μ : Fin N → ℝ) (m : Fin M) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ est : Fin N → ℕ, ∃ σ : Equiv.Perm (Fin N), IsEstSortingPerm est σ ∧
    (∃ k : Fin N, 1 ≤ k.1 ∧ (∀ n : Fin N, n < k → 0 ≤ dispatchPref μ d m est σ n) ∧
      (∀ n : Fin N, k ≤ n → dispatchPref μ d m est σ n ≤ 0)) ∧
    δ ≤ dispatchPref μ d m est σ ⟨0, NeZero.pos N⟩ ∧
    dispatchPref μ d m est σ ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ ≤ -δ
theorem DispatchStrategy.isUnconditionalDeltaTiltedAt_iff {M N : ℕ} [NeZero N]
    {d : DispatchStrategy M N} {μ : Fin N → ℝ} {m : Fin M} {δ : ℝ} :
    d.IsUnconditionalDeltaTiltedAt μ m δ ↔
      0 < δ ∧ ∀ est : Fin N → ℕ, ∃ σ : Equiv.Perm (Fin N), IsEstSortingPerm est σ ∧
        (∃ k : Fin N, 1 ≤ k.1 ∧ (∀ n : Fin N, n < k → 0 ≤ dispatchPref μ d m est σ n) ∧
          (∀ n : Fin N, k ≤ n → dispatchPref μ d m est σ n ≤ 0)) ∧
        δ ≤ dispatchPref μ d m est σ ⟨0, NeZero.pos N⟩ ∧
        dispatchPref μ d m est σ ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ ≤ -δ := by rfl
theorem DispatchStrategy.IsUnconditionalDeltaTiltedAt.isDeltaTiltedAt {M N : ℕ} [NeZero N]
    {d : DispatchStrategy M N} {μ : Fin N → ℝ} {m : Fin M} {δ : ℝ}
    (h : d.IsUnconditionalDeltaTiltedAt μ m δ) : d.IsDeltaTiltedAt μ m δ :=
  ⟨h.1, fun est ↦ let ⟨σ, hσ, hk, h1, hN⟩ := h.2 est; ⟨σ, hσ, hk, fun _ ↦ ⟨h1, hN⟩⟩⟩
theorem DispatchStrategy.IsDeltaTiltedAt.isTiltedAt {M N : ℕ} [NeZero N]
    {d : DispatchStrategy M N} {μ : Fin N → ℝ} {m : Fin M} {δ : ℝ}
    (h : d.IsDeltaTiltedAt μ m δ) : d.IsTiltedAt μ m :=
  fun est ↦ let ⟨σ, hσ, hk, _⟩ := h.2 est; ⟨σ, hσ, hk⟩
theorem DispatchStrategy.IsDeltaTilted.isTilted {M N : ℕ} [NeZero N]
    {d : DispatchStrategy M N} {μ : Fin N → ℝ} {δ : ℝ}
    (h : d.IsDeltaTilted μ δ) : d.IsTilted μ := fun m ↦ (h m).isTiltedAt

/-- Any `δ`-tilted strategy on `N ≥ 2` servers with positive service rates satisfies `δ ≤ 1`. -/
theorem DispatchStrategy.IsDeltaTiltedAt.delta_le_one {M N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {μ : Fin N → ℝ} (hμ : ∀ j, 0 < μ j) {d : DispatchStrategy M N} {m : Fin M} {δ : ℝ}
    (h : d.IsDeltaTiltedAt μ m δ) : δ ≤ 1 := by
  let est : Fin N → ℕ := fun n ↦ if n.1 = 0 then 0 else 1
  have hmin : queueMin est = 0 := le_antisymm
    ((queueMin_le est ⟨0, by omega⟩).trans_eq (by simp [est])) (Nat.zero_le _)
  have hmax : queueMax est = 1 := le_antisymm
    (Finset.sup'_le Finset.univ_nonempty _ fun n _ ↦ by simp only [est]; split_ifs <;> omega)
    ((by simp [est] : 1 ≤ est ⟨1, by omega⟩).trans (le_queueMax est ⟨1, by omega⟩))
  obtain ⟨σ, -, -, hbd⟩ := h.2 est
  have h1 := (hbd (by omega)).1; rw [dispatchPref_def] at h1
  exact h1.trans ((le_abs_self _).trans (abs_dispatchBeta_le_one hμ d m est _))

/-- **`δ`-tilted spread drift inequality (`appendix.tex:29-34`):**
`∑ n, (est_n - avg) * β_n^m ≤ δ * (queueMin est - queueMax est)`. -/
theorem sum_est_sub_avg_mul_dispatchBeta_le {M N : ℕ} [NeZero N] {μ : Fin N → ℝ}
    (hμ : ∑ j : Fin N, μ j ≠ 0) {d : DispatchStrategy M N} {m : Fin M} {δ : ℝ}
    (hδ : d.IsDeltaTiltedAt μ m δ) (est : Fin N → ℕ) :
    (∑ n : Fin N, ((est n : ℝ) - queueAvg est) * dispatchBeta μ d m est n) ≤
      δ * ((queueMin est : ℝ) - (queueMax est : ℝ)) := by
  have havg_cancel : (∑ n : Fin N, ((est n : ℝ) - queueAvg est) * dispatchBeta μ d m est n) =
      ∑ n : Fin N, (est n : ℝ) * dispatchBeta μ d m est n := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_dispatchBeta hμ d m est, mul_zero, sub_zero]
  rw [havg_cancel]
  rcases eq_or_lt_of_le (queueMin_le_queueMax est) with heq | hlt
  · have hconst (n : Fin N) : est n = queueMin est :=
      le_antisymm ((le_queueMax est n).trans heq.symm.le) (queueMin_le est n)
    simp_rw [hconst]
    rw [← Finset.mul_sum, sum_dispatchBeta hμ d m est, mul_zero, heq, sub_self, mul_zero]
  · obtain ⟨σ, hσ, ⟨k, hk1, hpos, hneg⟩, hbd⟩ := hδ.2 est
    obtain ⟨hfirst, hlast⟩ := hbd hlt
    let i0 : Fin N := ⟨0, NeZero.pos N⟩
    let iN : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
    have hi0_ne_iN : i0 ≠ iN := fun h ↦ by have h' := congrArg Fin.val h; simp [i0, iN] at h'; omega
    let Δ' : Fin N → ℝ := fun n ↦
      if n = i0 then dispatchPref μ d m est σ n - δ
      else if n = iN then dispatchPref μ d m est σ n + δ else dispatchPref μ d m est σ n
    have hsum' : (∑ n : Fin N, Δ' n) = 0 := by
      have hdiff (n : Fin N) : Δ' n = dispatchPref μ d m est σ n +
          ((if n = i0 then -δ else 0) + (if n = iN then δ else 0)) := by
        dsimp [Δ']
        by_cases h0 : n = i0
        · subst h0; simp [hi0_ne_iN]; ring
        · by_cases h1 : n = iN
          · subst h1; simp [hi0_ne_iN.symm]
          · simp [h0, h1]
      simp_rw [hdiff]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_dispatchPref hμ d m est σ]; simp
    have hpos' (n : Fin N) (hnk : n < k) : 0 ≤ Δ' n := by
      have hn_ne_iN : n ≠ iN := fun h ↦ by
        have := h ▸ hnk; rw [Fin.lt_def] at this; dsimp [iN] at this; omega
      dsimp [Δ']; by_cases h0 : n = i0
      · subst h0; simp; linarith [hfirst]
      · simp [h0, hn_ne_iN, hpos n hnk]
    have hneg' (n : Fin N) (hkn : k ≤ n) : Δ' n ≤ 0 := by
      have hn_ne_i0 : n ≠ i0 := fun h ↦ by
        have := h ▸ hkn; rw [Fin.le_def] at this; dsimp [i0] at this; omega
      dsimp [Δ']; by_cases h1 : n = iN
      · subst h1; simp [hi0_ne_iN.symm]; linarith [hlast]
      · simp [hn_ne_i0, h1, hneg n hkn]
    have hle0 := sum_mono_mul_sign_split_nonpos (q := fun n ↦ (est (σ n) : ℝ)) (Δ := Δ')
      (fun i j hij ↦ Nat.cast_le.mpr ((isEstSortingPerm_iff.mp hσ) hij)) hsum' k hpos' hneg'
    have hdecomp : (∑ n : Fin N, (est (σ n) : ℝ) * dispatchPref μ d m est σ n) =
        (∑ n : Fin N, (est (σ n) : ℝ) * Δ' n) + δ * ((est (σ i0) : ℝ) - (est (σ iN) : ℝ)) := by
      have hterm (n : Fin N) : (est (σ n) : ℝ) * dispatchPref μ d m est σ n =
          (est (σ n) : ℝ) * Δ' n + ((if n = i0 then (est (σ i0) : ℝ) * δ else 0) -
            (if n = iN then (est (σ iN) : ℝ) * δ else 0)) := by
        dsimp [Δ']; by_cases h0 : n = i0
        · subst h0; simp [hi0_ne_iN]; ring
        · by_cases h1 : n = iN
          · subst h1; simp [hi0_ne_iN.symm]; ring
          · simp [h0, h1]
      simp_rw [hterm]; rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]; simp; ring
    rw [← Equiv.sum_comp σ (fun n ↦ (est n : ℝ) * dispatchBeta μ d m est n)]
    simp_rw [← dispatchPref_def]
    rw [hdecomp, hσ.apply_zero_eq_queueMin, hσ.apply_last_eq_queueMax]; linarith

end DispatchingPreference

end Papers.arxiv_2002_08908
