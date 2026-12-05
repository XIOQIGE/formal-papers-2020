module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gunlycke, Mark C. Palenik, Alex R.
   Emmert, Sean A. Fischer, "Efficient algorithm for generating Pauli coordinates for an
   arbitrary linear operator", arXiv:2011.08942, https://arxiv.org/abs/2011.08942. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2011_08942.PauliTransform
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity and Sparsity Analysis of the Pauli Coordinate Algorithm

This module formalizes Section 3.1 (dense scaling and transformation-matrix sparsity) and
Section 3.2 (sparse coordinate tracking, worst-case density bounds, and extreme regimes) of
Gunlycke, Palenik, Emmert, and Fischer (`arXiv:2011.08942`):

* Dense coordinate count `denseCoordCount Q = Q * (2^Q)^2 = N^2 log₂ N` (Eq. 21) and strict
  dominance over `N^3` and `N^4` for all `Q ≥ 1`.
* Exact sparsity of `bigM Q = ⨂_q m` (Fig. 1, L250–255): each row and each column has exactly
  `2^Q = N` nonzero entries, and `bigM Q` has exactly `8^Q = N^3` nonzero entries altogether.
* Sparse coordinate-tracking algorithm `trackedSet` / `sparseIterCoord` (Sec. 3.2, L288),
  exact equivalence with `iterCoord`, and per-step bound `|T_k| ≤ min(2^k |S|, N^2)`.
* Worst-case density `worstDensity` (Eq. 22) with `qStar = min(⌊-log₂ ℓ⌋, Q)`, total worst-case
  count `totalWorstCoords` (Eq. 23), exact sparse closed form `L_sparse = 2(N - 1)l` (Eq. 24),
  and intermediate/saturated formula `L_intermediate = N^2 [log₂(Nℓ) + 2(1 - ℓ)]` (Eq. 25),
  including the convexity upper bound `L ≤ L_intermediate`, power-of-two exactness, and agreement
  at both `ℓ = 1/N` (`L_sparse`) and `ℓ = 1` (`L_dense`).
* Extreme regimes (L333–335): exact `2(N - 1)` nonzero coordinates with zero cancellations for
  any single-entry operator (`l = 1`), exact `N^2 log₂ N` for full support (`l = N^2`), and exact
  `N log₂ N` bound for diagonal operators (supported solely on `{I, σ_z}^{⊗ Q}`).

## Main results

* `Papers.arxiv_2011_08942.denseCoordCount_eq_logb`,
  `Papers.arxiv_2011_08942.denseCoordCount_lt_cube`
* `Papers.arxiv_2011_08942.bigM_row_support_card`,
  `Papers.arxiv_2011_08942.bigM_col_support_card`,
  `Papers.arxiv_2011_08942.bigM_nonzero_card`
* `Papers.arxiv_2011_08942.sparseIterCoord_eq_iterCoord`,
  `Papers.arxiv_2011_08942.sum_card_trackedSet_le_totalWorstCoords`
* `Papers.arxiv_2011_08942.totalWorstCoords_eq_sparse`
* `Papers.arxiv_2011_08942.totalWorstCoords_le_intermediate`,
  `Papers.arxiv_2011_08942.intermediateCoordBound_at_critical`,
  `Papers.arxiv_2011_08942.intermediateCoordBound_at_dense`
* `Papers.arxiv_2011_08942.sum_card_support_singleton`,
  `Papers.arxiv_2011_08942.sum_card_trackedSet_diagCrumbs`,
  `Papers.arxiv_2011_08942.pauliCoord_eq_zero_of_isDiag`
-/

public section

namespace Papers.arxiv_2011_08942

open Matrix Complex

/-! ### Section 3.1: Dense Count (Eq. 21) and Sparsity of `M` (Fig. 1, L250–255) -/

/-- Total number of coordinates computed in Step 5 of the dense algorithm: `Q * (2^Q)^2`
(Sec. 3.1, Eq. 21). -/
def denseCoordCount (Q : ℕ) : ℕ :=
  Q * (2 ^ Q) ^ 2

theorem denseCoordCount_eq (Q : ℕ) : denseCoordCount Q = Q * (2 ^ Q) ^ 2 := by
  rfl

/-- Eq. (21): `L_dense = N^2 log₂ N` where `N = 2^Q`. -/
theorem denseCoordCount_eq_logb (Q : ℕ) :
    (denseCoordCount Q : ℝ) =
      ((2 ^ Q : ℕ) : ℝ) ^ 2 * Real.logb 2 ((2 ^ Q : ℕ) : ℝ) := by
  rw [denseCoordCount_eq]
  push_cast
  have hlog : Real.logb 2 ((2 : ℝ) ^ Q) = (Q : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  rw [hlog, mul_comm]

/-- For every `Q : ℕ`, `L_dense = Q * N^2 < N^3` (strictly below `O(N^3)` direct evaluation). -/
theorem denseCoordCount_lt_cube (Q : ℕ) :
    denseCoordCount Q < (2 ^ Q) ^ 3 := by
  rw [denseCoordCount_eq]
  have hlt : Q < 2 ^ Q := Nat.lt_two_pow_self
  have hpos : 0 < (2 ^ Q) ^ 2 := by positivity
  calc Q * (2 ^ Q) ^ 2 < 2 ^ Q * (2 ^ Q) ^ 2 := Nat.mul_lt_mul_of_pos_right hlt hpos
    _ = (2 ^ Q) ^ 3 := by ring

private lemma mMat_ne_zero_iff (x y : Fin 4) :
    mMat x y ≠ 0 ↔ y = x ∨ y = Fin.rev x := by
  rw [mMat_apply_eq]
  have hne : Fin.rev x ≠ x := by
    intro h
    have hv : (Fin.rev x : ℕ) = (x : ℕ) := congrArg Fin.val h
    rw [Fin.val_rev] at hv
    omega
  have hth : thetaSign x ≠ 0 := by
    fin_cases x <;> simp [thetaSign_zero, thetaSign_one, thetaSign_two, thetaSign_three]
  by_cases hyx : y = x
  · subst hyx; simp [hth]
  · by_cases hyr : y = Fin.rev x
    · subst hyr; simp [hyx]
    · simp [hyx, hyr]

/-- Exact row support of `bigM Q`: entry `(r, r')` is nonzero iff `r'_q ∈ {r_q, 3 - r_q}` for
every qubit `q`. -/
theorem bigM_ne_zero_iff (Q : ℕ) (r r' : Fin Q → Fin 4) :
    bigM Q r r' ≠ 0 ↔ ∀ q : Fin Q, r' q = r q ∨ r' q = Fin.rev (r q) := by
  rw [bigM_apply, Finset.prod_ne_zero_iff]
  constructor
  · intro h q
    exact (mMat_ne_zero_iff (r q) (r' q)).mp (h q (Finset.mem_univ q))
  · intro h q _
    exact (mMat_ne_zero_iff (r q) (r' q)).mpr (h q)

/-- Sec. 3.1 (L253–255): each row of `M` has exactly `2^Q = N` nonzero entries (each final
coordinate is a linear combination of exactly `2^Q` distinct initial coordinates). -/
theorem bigM_row_support_card (Q : ℕ) (r : Fin Q → Fin 4) :
    (Finset.univ.filter fun r' : Fin Q → Fin 4 ↦ bigM Q r r' ≠ 0).card = 2 ^ Q := by
  have hbij :
      (Finset.univ.filter fun r' : Fin Q → Fin 4 ↦ bigM Q r r' ≠ 0).card =
      (Finset.univ : Finset (Fin Q → Bool)).card := by
    refine Finset.card_bij
      (fun r' _ q ↦ decide (r' q = Fin.rev (r q))) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := (bigM_ne_zero_iff Q r r₁).mp (Finset.mem_filter.mp hr₁).2
      have h2 := (bigM_ne_zero_iff Q r r₂).mp (Finset.mem_filter.mp hr₂).2
      funext q
      have hne : Fin.rev (r q) ≠ r q := by
        intro h
        have hv : (Fin.rev (r q) : ℕ) = (r q : ℕ) := congrArg Fin.val h
        rw [Fin.val_rev] at hv; omega
      have hq := congr_fun heq q
      rcases h1 q with h1q | h1q <;> rcases h2 q with h2q | h2q
      · rw [h1q, h2q]
      · simp [h1q, h2q, hne.symm] at hq
      · simp [h1q, h2q, hne.symm] at hq
      · rw [h1q, h2q]
    · intro b _
      refine ⟨fun q ↦ if b q then Fin.rev (r q) else r q, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, bigM_ne_zero_iff]
        intro q; cases b q <;> simp
      · funext q
        have hne : Fin.rev (r q) ≠ r q := by
          intro h
          have hv : (Fin.rev (r q) : ℕ) = (r q : ℕ) := congrArg Fin.val h
          rw [Fin.val_rev] at hv; omega
        cases hb : b q <;> simp [hb, hne.symm]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Sec. 3.1 (L253, Fig. 1): each column of `M` has exactly `2^Q = N` nonzero entries (each
initial coordinate contributes to exactly `2^Q` final coordinates). -/
theorem bigM_col_support_card (Q : ℕ) (r' : Fin Q → Fin 4) :
    (Finset.univ.filter fun r : Fin Q → Fin 4 ↦ bigM Q r r' ≠ 0).card = 2 ^ Q := by
  have hsym : ∀ r : Fin Q → Fin 4, bigM Q r r' = bigM Q r' r := fun r ↦
    congr_fun (congr_fun (bigM_transpose Q) r') r
  simp_rw [hsym]
  exact bigM_row_support_card Q r'

/-- Sec. 3.1 (Fig. 1, L250 & L255): the full `N^2 × N^2` transformation matrix `M` has exactly
`N^3 = 8^Q` nonzero entries. -/
theorem bigM_nonzero_card (Q : ℕ) :
    (Finset.univ.filter fun p : (Fin Q → Fin 4) × (Fin Q → Fin 4) ↦
      bigM Q p.1 p.2 ≠ 0).card = (2 ^ Q) ^ 3 := by
  have hsplit :
      (Finset.univ.filter fun p : (Fin Q → Fin 4) × (Fin Q → Fin 4) ↦ bigM Q p.1 p.2 ≠ 0) =
      (Finset.univ.sigma fun r : Fin Q → Fin 4 ↦
        Finset.univ.filter fun r' : Fin Q → Fin 4 ↦ bigM Q r r' ≠ 0).map
        ⟨fun s ↦ (s.1, s.2), fun a b h ↦ by
          cases a; cases b; cases h; rfl⟩ := by
    ext ⟨r, r'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma,
      Sigma.exists]
    exact ⟨fun h ↦ ⟨r, r', h, rfl⟩, fun ⟨_, _, h, heq⟩ ↦ by cases heq; exact h⟩
  rw [hsplit, Finset.card_map, Finset.card_sigma]
  simp_rw [bigM_row_support_card]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    smul_eq_mul]
  have h4 : 4 ^ Q = (2 ^ Q) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4]
  ring

/-! ### Section 3.2: Sparse Tracking Algorithm and Correctness -/

/-- Active coordinate set `T_k` tracked by the sparse algorithm after `k` iterations
(`T_0 = S`, `T_{k+1} = T_k ∪ flipCrumb k '' T_k`; Sec. 3.2, L288–290). -/
def trackedSet (Q : ℕ) (S : Finset (Fin Q → Fin 4)) :
    (k : ℕ) → k ≤ Q → Finset (Fin Q → Fin 4)
  | 0, _ => S
  | k + 1, hk =>
    let T := trackedSet Q S k (Nat.le_of_succ_le hk)
    T ∪ T.image (flipCrumb ⟨k, hk⟩)

theorem trackedSet_zero (Q : ℕ) (S : Finset (Fin Q → Fin 4)) :
    trackedSet Q S 0 (Nat.zero_le Q) = S := by
  rfl

theorem trackedSet_succ (Q : ℕ) (S : Finset (Fin Q → Fin 4)) (k : ℕ) (hk : k + 1 ≤ Q) :
    trackedSet Q S (k + 1) hk =
      trackedSet Q S k (Nat.le_of_succ_le hk) ∪
        (trackedSet Q S k (Nat.le_of_succ_le hk)).image (flipCrumb ⟨k, hk⟩) := by
  rfl

/-- Sparse single-qubit update operating strictly on the tracked set `T ∪ flipCrumb q '' T`
and returning `0` outside it (Sec. 3.2, L288). -/
def sparseIterStep {Q : ℕ} (q : Fin Q) (T : Finset (Fin Q → Fin 4))
    (c : (Fin Q → Fin 4) → ℂ) : (Fin Q → Fin 4) → ℂ :=
  fun r ↦ if r ∈ T ∪ T.image (flipCrumb q) then iterStep q c r else 0

/-- Iterated sparse coordinate array after `k` steps. -/
def sparseIterCoord (Q : ℕ) (S : Finset (Fin Q → Fin 4)) :
    (k : ℕ) → k ≤ Q → ((Fin Q → Fin 4) → ℂ) → (Fin Q → Fin 4) → ℂ
  | 0, _, c0 => c0
  | k + 1, hk, c0 =>
    sparseIterStep ⟨k, hk⟩ (trackedSet Q S k (Nat.le_of_succ_le hk))
      (sparseIterCoord Q S k (Nat.le_of_succ_le hk) c0)

/-- Support containment invariant: if `c0` vanishes outside `S`, then `iterCoord Q k hk c0`
vanishes outside `trackedSet Q S k hk`. -/
theorem iterCoord_eq_zero_of_not_mem_trackedSet (Q : ℕ) (S : Finset (Fin Q → Fin 4))
    (k : ℕ) (hk : k ≤ Q) {c0 : (Fin Q → Fin 4) → ℂ} (hc0 : ∀ r ∉ S, c0 r = 0) :
    ∀ r ∉ trackedSet Q S k hk, iterCoord Q k hk c0 r = 0 := by
  induction k with
  | zero =>
    rw [trackedSet_zero, iterCoord_zero]
    exact hc0
  | succ k ih =>
    intro r hr
    rw [trackedSet_succ, Finset.mem_union, not_or] at hr
    rw [iterCoord_succ, iterStep_apply]
    have h1 : iterCoord Q k (Nat.le_of_succ_le hk) c0 r = 0 :=
      ih (Nat.le_of_succ_le hk) r hr.1
    have hflip_not : flipCrumb ⟨k, hk⟩ r ∉ trackedSet Q S k (Nat.le_of_succ_le hk) := by
      intro hmem
      apply hr.2
      exact Finset.mem_image.mpr ⟨flipCrumb ⟨k, hk⟩ r, hmem, flipCrumb_involutive ⟨k, hk⟩ r⟩
    have h2 : iterCoord Q k (Nat.le_of_succ_le hk) c0 (flipCrumb ⟨k, hk⟩ r) = 0 :=
      ih (Nat.le_of_succ_le hk) _ hflip_not
    rw [h1, h2, mul_zero, add_zero]

/-- **Sparse Algorithm Equivalence Theorem**: tracking and updating only the active coordinate set
`trackedSet` produces the exact same coordinate vector as the dense algorithm at every step. -/
theorem sparseIterCoord_eq_iterCoord (Q : ℕ) (S : Finset (Fin Q → Fin 4))
    (k : ℕ) (hk : k ≤ Q) {c0 : (Fin Q → Fin 4) → ℂ} (hc0 : ∀ r ∉ S, c0 r = 0) :
    sparseIterCoord Q S k hk c0 = iterCoord Q k hk c0 := by
  induction k with
  | zero =>
    rw [iterCoord_zero]
    rfl
  | succ k ih =>
    ext r
    change sparseIterStep ⟨k, hk⟩ (trackedSet Q S k (Nat.le_of_succ_le hk))
      (sparseIterCoord Q S k (Nat.le_of_succ_le hk) c0) r =
      iterCoord Q (k + 1) hk c0 r
    rw [ih (Nat.le_of_succ_le hk)]
    simp only [sparseIterStep]
    by_cases hmem : r ∈ trackedSet Q S (k + 1) hk
    · rw [← trackedSet_succ] at *
      simp [hmem, iterCoord_succ]
    · rw [← trackedSet_succ] at *
      simp only [hmem, ↓reduceIte]
      exact (iterCoord_eq_zero_of_not_mem_trackedSet Q S (k + 1) hk hc0 r hmem).symm

/-- Per-iteration active-set bound: `|T_k| ≤ min(2^k |S|, N^2)` (Sec. 3.2, L290). -/
theorem card_trackedSet_le (Q : ℕ) (S : Finset (Fin Q → Fin 4)) (k : ℕ) (hk : k ≤ Q) :
    (trackedSet Q S k hk).card ≤ min (2 ^ k * S.card) ((2 ^ Q) ^ 2) := by
  refine le_min ?_ ?_
  · induction k with
    | zero => simp [trackedSet_zero]
    | succ k ih =>
      rw [trackedSet_succ]
      calc (trackedSet Q S k _ ∪ (trackedSet Q S k _).image (flipCrumb ⟨k, hk⟩)).card
          ≤ (trackedSet Q S k _).card + ((trackedSet Q S k _).image (flipCrumb ⟨k, hk⟩)).card :=
            Finset.card_union_le _ _
        _ ≤ (trackedSet Q S k _).card + (trackedSet Q S k _).card :=
            Nat.add_le_add_left Finset.card_image_le _
        _ = 2 * (trackedSet Q S k _).card := by ring
        _ ≤ 2 * (2 ^ k * S.card) := Nat.mul_le_mul_left 2 (ih (Nat.le_of_succ_le hk))
        _ = 2 ^ (k + 1) * S.card := by ring
  · calc (trackedSet Q S k hk).card
        ≤ (Finset.univ : Finset (Fin Q → Fin 4)).card := Finset.card_le_univ _
      _ = 4 ^ Q := by simp
      _ = (2 ^ Q) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-! ### Section 3.2: Worst-Case Density and Total Counts (Eqs. 22–25) -/

/-- Saturation iteration threshold `Q* = min(⌊-log₂ ℓ⌋, Q)` where `ℓ = l / N^2`
(Sec. 3.2, L290). -/
noncomputable def qStar (Q l : ℕ) : ℕ :=
  min (Nat.floor (-Real.logb 2 ((l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2))) Q

/-- Worst-case coordinate density `ℓ_q` during iteration `q` (Sec. 3.2, Eq. 22):
`2^{q+1} ℓ` when `q ≤ Q* - 1` (equivalently `q + 1 ≤ Q*`), and `1` otherwise. -/
noncomputable def worstDensity (Q l q : ℕ) : ℝ :=
  if q + 1 ≤ qStar Q l then (2 : ℝ) ^ (q + 1) * ((l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2) else 1

/-- Worst-case total number of nonzero coordinates produced across all `Q` iterations
(Sec. 3.2, Eq. 23): `L = N^2 ∑_{q ∈ Q} ℓ_q`. -/
noncomputable def totalWorstCoords (Q l : ℕ) : ℝ :=
  ((2 ^ Q : ℕ) : ℝ) ^ 2 * ∑ q ∈ Finset.range Q, worstDensity Q l q

/-- Sparse-regime upper bound (Sec. 3.2, Eq. 24): `L_sparse = 2 (N - 1) l`. -/
def sparseCoordBound (Q l : ℕ) : ℝ :=
  2 * (((2 ^ Q : ℕ) : ℝ) - 1) * (l : ℝ)

/-- Intermediate-regime formula (Sec. 3.2, Eq. 25):
`L_intermediate = N^2 [log₂(N ℓ) + 2 (1 - ℓ)]` where `N = 2^Q` and `ℓ = l / N^2`. -/
noncomputable def intermediateCoordBound (Q l : ℕ) : ℝ :=
  let N : ℝ := ((2 ^ Q : ℕ) : ℝ)
  let ell : ℝ := (l : ℝ) / N ^ 2
  N ^ 2 * (Real.logb 2 (N * ell) + 2 * (1 - ell))

private lemma neg_logb_ell_nonneg {Q l : ℕ} (hl_pos : 1 ≤ l) (hl_le : l ≤ (2 ^ Q) ^ 2) :
    0 ≤ -Real.logb 2 ((l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2) := by
  have hN2 : (0 : ℝ) < ((2 ^ Q : ℕ) : ℝ) ^ 2 := by positivity
  have hl_posR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl_pos
  have hell_pos : 0 < (l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2 := div_pos hl_posR hN2
  have hell_le : (l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one hN2]
    exact_mod_cast hl_le
  have hlog_le : Real.logb 2 ((l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2) ≤ 0 :=
    Real.logb_nonpos (by norm_num) (le_of_lt hell_pos) hell_le
  linarith

private lemma two_pow_mul_ell_le_one_iff {Q l m : ℕ} (hl_pos : 1 ≤ l)
    (hl_le : l ≤ (2 ^ Q) ^ 2) :
    (2 : ℝ) ^ m * ((l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2) ≤ 1 ↔
      m ≤ Nat.floor (-Real.logb 2 ((l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2)) := by
  have hN2 : (0 : ℝ) < ((2 ^ Q : ℕ) : ℝ) ^ 2 := by positivity
  have hl_posR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl_pos
  have hell_pos : 0 < (l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2 := div_pos hl_posR hN2
  have hnn : 0 ≤ -Real.logb 2 ((l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2) :=
    neg_logb_ell_nonneg hl_pos hl_le
  rw [Nat.le_floor_iff hnn]
  have hlog : Real.logb 2 ((2 : ℝ) ^ m * ((l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2)) =
      (m : ℝ) + Real.logb 2 ((l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2) := by
    rw [Real.logb_mul (by positivity) (ne_of_gt hell_pos), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  constructor
  · intro h
    have hle : Real.logb 2 ((2 : ℝ) ^ m * ((l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2)) ≤ 0 :=
      Real.logb_nonpos (by norm_num) (by positivity) h
    rw [hlog] at hle
    linarith
  · intro h
    have hle : Real.logb 2 ((2 : ℝ) ^ m * ((l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2)) ≤
        Real.logb 2 1 := by
      rw [hlog, Real.logb_one]
      linarith
    exact (Real.logb_le_logb (by norm_num) (by positivity) zero_lt_one).mp hle

/-- Exact equivalence of Eq. (22): for every `1 ≤ l ≤ N^2` and `q < Q`,
`worstDensity Q l q = min (2^{q+1} ℓ) 1`. -/
theorem worstDensity_eq_min {Q l q : ℕ} (hl_pos : 1 ≤ l) (hl_le : l ≤ (2 ^ Q) ^ 2) (hq : q < Q) :
    worstDensity Q l q = min ((2 : ℝ) ^ (q + 1) * ((l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2)) 1 := by
  rw [worstDensity, qStar]
  have hiff : q + 1 ≤ min (Nat.floor (-Real.logb 2 ((l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2))) Q ↔
      (2 : ℝ) ^ (q + 1) * ((l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2) ≤ 1 := by
    rw [le_min_iff, two_pow_mul_ell_le_one_iff hl_pos hl_le]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hq⟩⟩
  by_cases h : q + 1 ≤ min (Nat.floor (-Real.logb 2 ((l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2))) Q
  · simp only [h, ↓reduceIte, min_eq_left (hiff.mp h)]
  · simp only [h, ↓reduceIte, min_eq_right (le_of_lt (not_le.mp (fun hc ↦ h (hiff.mpr hc))))]

/-- The actual tracked coordinate work of the sparse algorithm is bounded above by the
worst-case total `L` of Eq. (23) for every nonempty initial support `S`. -/
theorem sum_card_trackedSet_le_totalWorstCoords {Q : ℕ} {S : Finset (Fin Q → Fin 4)}
    (hS : 1 ≤ S.card) :
    (∑ q : Fin Q, ((trackedSet Q S (q.val + 1) q.isLt).card : ℝ)) ≤
      totalWorstCoords Q S.card := by
  have hSle : S.card ≤ (2 ^ Q) ^ 2 := by
    calc S.card ≤ (Finset.univ : Finset (Fin Q → Fin 4)).card := Finset.card_le_univ _
      _ = 4 ^ Q := by simp
      _ = (2 ^ Q) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [totalWorstCoords, Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range (fun q ↦ ((2 ^ Q : ℕ) : ℝ) ^ 2 * worstDensity Q S.card q) Q]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  rw [worstDensity_eq_min hS hSle q.isLt]
  have hcard : ((trackedSet Q S (q.val + 1) q.isLt).card : ℝ) ≤
      min ((2 : ℝ) ^ (q.val + 1) * (S.card : ℝ)) (((2 ^ Q : ℕ) : ℝ) ^ 2) := by
    have hc := card_trackedSet_le Q S (q.val + 1) q.isLt
    exact le_min (by exact_mod_cast le_trans hc (min_le_left _ _))
      (by exact_mod_cast le_trans hc (min_le_right _ _))
  have hN2 : (0 : ℝ) < ((2 ^ Q : ℕ) : ℝ) ^ 2 := by positivity
  rw [mul_min_of_nonneg _ _ (le_of_lt hN2), mul_one]
  have hmul : ((2 ^ Q : ℕ) : ℝ) ^ 2 *
      ((2 : ℝ) ^ (q.val + 1) * ((S.card : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2)) =
      (2 : ℝ) ^ (q.val + 1) * (S.card : ℝ) := by
    field_simp
  rw [hmul]
  exact hcard

/-- In the sparse regime `1 ≤ l ≤ N = 2^Q`, the saturation threshold is `Q* = Q` (Sec. 3.2,
L315). -/
theorem qStar_eq_Q_of_le {Q l : ℕ} (hl_pos : 1 ≤ l) (hl_le : l ≤ 2 ^ Q) :
    qStar Q l = Q := by
  have hl_le2 : l ≤ (2 ^ Q) ^ 2 := by
    calc l ≤ 2 ^ Q := hl_le
      _ ≤ 2 ^ Q * 2 ^ Q := Nat.le_mul_of_pos_right _ (by positivity)
      _ = (2 ^ Q) ^ 2 := by ring
  have hle : Q ≤ Nat.floor (-Real.logb 2 ((l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2)) := by
    rw [← two_pow_mul_ell_le_one_iff hl_pos hl_le2]
    have hN : (0 : ℝ) < ((2 ^ Q : ℕ) : ℝ) := by positivity
    have hlR : (l : ℝ) ≤ ((2 ^ Q : ℕ) : ℝ) := by exact_mod_cast hl_le
    have hpow : ((2 ^ Q : ℕ) : ℝ) = (2 : ℝ) ^ Q := by push_cast; rfl
    rw [← hpow]
    calc ((2 ^ Q : ℕ) : ℝ) * ((l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2)
        = (l : ℝ) / ((2 ^ Q : ℕ) : ℝ) := by field_simp
      _ ≤ 1 := (div_le_one hN).mpr hlR
  exact min_eq_right hle

private lemma sum_two_pow_succ (m : ℕ) :
    ∑ q ∈ Finset.range m, (2 : ℝ) ^ (q + 1) = 2 * ((2 : ℝ) ^ m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- **Eq. (24) — Sparse Regime**: for `1 ≤ l ≤ N = 2^Q`, `L = L_sparse = 2 (N - 1) l`. -/
theorem totalWorstCoords_eq_sparse {Q l : ℕ} (hl_pos : 1 ≤ l) (hl_le : l ≤ 2 ^ Q) :
    totalWorstCoords Q l = sparseCoordBound Q l := by
  rw [totalWorstCoords, sparseCoordBound]
  have hqs : qStar Q l = Q := qStar_eq_Q_of_le hl_pos hl_le
  have hsum : ∑ q ∈ Finset.range Q, worstDensity Q l q =
      (∑ q ∈ Finset.range Q, (2 : ℝ) ^ (q + 1)) * ((l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hlt : q + 1 ≤ qStar Q l := by rw [hqs]; exact Finset.mem_range.mp hq
    simp [worstDensity, hlt]
  rw [hsum, sum_two_pow_succ]
  have hN2 : ((2 ^ Q : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
  have hpow : ((2 ^ Q : ℕ) : ℝ) = (2 : ℝ) ^ Q := by push_cast; rfl
  rw [hpow]
  field_simp

/-- In the saturated regime `N ≤ l ≤ N^2`, `Q* ≤ Q` and `Q* = ⌊-log₂ ℓ⌋`. -/
theorem qStar_eq_floor_of_ge {Q l : ℕ} (hl_ge : 2 ^ Q ≤ l) (hl_le : l ≤ (2 ^ Q) ^ 2) :
    qStar Q l = Nat.floor (-Real.logb 2 ((l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2)) ∧
      qStar Q l ≤ Q := by
  have hl_pos : 1 ≤ l := le_trans (Nat.one_le_pow Q 2 (by norm_num)) hl_ge
  have hnn : 0 ≤ -Real.logb 2 ((l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2) :=
    neg_logb_ell_nonneg hl_pos hl_le
  have hleQ : Nat.floor (-Real.logb 2 ((l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2)) ≤ Q := by
    have hN : (0 : ℝ) < ((2 ^ Q : ℕ) : ℝ) := by positivity
    have hge : ((2 ^ Q : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_ge
    have hell_ge : ((2 : ℝ) ^ Q)⁻¹ ≤ (l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2 := by
      have hpow : ((2 ^ Q : ℕ) : ℝ) = (2 : ℝ) ^ Q := by push_cast; rfl
      rw [← hpow, inv_eq_one_div, div_le_div_iff₀ hN (by positivity)]
      nlinarith
    have hlog_ge : -(Q : ℝ) ≤ Real.logb 2 ((l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2) := by
      have h1 : Real.logb 2 (((2 : ℝ) ^ Q)⁻¹) = -(Q : ℝ) := by
        rw [Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
          mul_one]
      rw [← h1]
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hell_ge
    have hlt : Nat.floor (-Real.logb 2 ((l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2)) < Q + 1 :=
      (Nat.floor_lt hnn).mpr (by rw [Nat.cast_add, Nat.cast_one]; linarith)
    exact Nat.lt_succ_iff.mp hlt
  exact ⟨min_eq_left hleQ, min_le_right _ _⟩

/-- Exact closed form for Eq. (23) in the saturated regime `N ≤ l ≤ N^2`:
`L = N^2 (Q - Q* + 2 * 2^{Q*} ℓ - 2 ℓ)`. -/
theorem totalWorstCoords_eq_exact_saturated {Q l : ℕ} (hl_ge : 2 ^ Q ≤ l)
    (hl_le : l ≤ (2 ^ Q) ^ 2) :
    totalWorstCoords Q l =
      ((2 ^ Q : ℕ) : ℝ) ^ 2 *
        (((Q : ℝ) - (qStar Q l : ℝ)) +
          2 * ((2 : ℝ) ^ qStar Q l - 1) * ((l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2)) := by
  have hleQ : qStar Q l ≤ Q := (qStar_eq_floor_of_ge hl_ge hl_le).2
  rw [totalWorstCoords]
  congr 1
  set qs := qStar Q l
  have hsplit : ∑ q ∈ Finset.range Q, worstDensity Q l q =
      (∑ q ∈ Finset.range qs, worstDensity Q l q) +
      ∑ q ∈ Finset.Ico qs Q, worstDensity Q l q := by
    rw [← Finset.sum_union]
    · congr 1
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    · exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
  rw [hsplit]
  have h1 : ∑ q ∈ Finset.range qs, worstDensity Q l q =
      2 * ((2 : ℝ) ^ qs - 1) * ((l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2) := by
    rw [← sum_two_pow_succ qs, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hlt : q + 1 ≤ qs := Finset.mem_range.mp hq
    simp [worstDensity, qs, hlt]
  have h2 : ∑ q ∈ Finset.Ico qs Q, worstDensity Q l q = (Q : ℝ) - (qs : ℝ) := by
    have hconst : ∑ q ∈ Finset.Ico qs Q, worstDensity Q l q =
        ∑ _q ∈ Finset.Ico qs Q, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hge : qs ≤ q := (Finset.mem_Ico.mp hq).1
      have hnot : ¬ q + 1 ≤ qs := by omega
      simp [worstDensity, qs, hnot]
    rw [hconst, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hleQ]
  rw [h1, h2]
  ring

private lemma two_pow_neg_le_linear {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    (2 : ℝ) ^ (-f) ≤ 1 - f / 2 := by
  have hspec := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-Real.log 2))
    (by linarith : 0 ≤ 1 - f) hf0 (by ring : (1 - f) + f = 1)
  have hlhs : (1 - f) • (0 : ℝ) + f • (-Real.log 2) = Real.log 2 * (-f) := by
    simp only [smul_eq_mul]; ring
  rw [hlhs, Real.exp_zero, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at hspec
  simp only [smul_eq_mul] at hspec
  linarith

/-- **Eq. (25) — Upper-Bound Theorem**: in the saturated regime `N ≤ l ≤ N^2`, the exact worst-case
count `L` (Eq. 23) is always bounded above by `L_intermediate = N^2 [log₂(N ℓ) + 2(1 - ℓ)]`
(Eq. 25), by convexity of `f ↦ 2^{-f}` on `[0, 1]`. -/
theorem totalWorstCoords_le_intermediate {Q l : ℕ} (hl_ge : 2 ^ Q ≤ l)
    (hl_le : l ≤ (2 ^ Q) ^ 2) :
    totalWorstCoords Q l ≤ intermediateCoordBound Q l := by
  have hl_pos : 1 ≤ l := le_trans (Nat.one_le_pow Q 2 (by norm_num)) hl_ge
  have hN : (0 : ℝ) < ((2 ^ Q : ℕ) : ℝ) := by positivity
  have hN2 : (0 : ℝ) < ((2 ^ Q : ℕ) : ℝ) ^ 2 := by positivity
  have hl_posR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl_pos
  set ell : ℝ := (l : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2
  have hell_pos : 0 < ell := div_pos hl_posR hN2
  have hqs := (qStar_eq_floor_of_ge hl_ge hl_le).1
  have hnn : 0 ≤ -Real.logb 2 ell := neg_logb_ell_nonneg hl_pos hl_le
  set f : ℝ := -Real.logb 2 ell - (qStar Q l : ℝ)
  have hf0 : 0 ≤ f := by
    dsimp only [f]
    rw [hqs]
    linarith [Nat.floor_le hnn]
  have hf1 : f ≤ 1 := by
    dsimp only [f]
    rw [hqs]
    linarith [Nat.lt_floor_add_one (-Real.logb 2 ell)]
  have hpow_ell : (2 : ℝ) ^ qStar Q l * ell = (2 : ℝ) ^ (-f) := by
    have hell_eq : ell = (2 : ℝ) ^ (Real.logb 2 ell) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hell_pos).symm
    conv_lhs => rw [hell_eq]
    rw [← Real.rpow_natCast (2 : ℝ) (qStar Q l),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    dsimp only [f]
    ring
  have hlogN : Real.logb 2 (((2 ^ Q : ℕ) : ℝ) * ell) = (Q : ℝ) + Real.logb 2 ell := by
    rw [Real.logb_mul (ne_of_gt hN) (ne_of_gt hell_pos)]
    have hpow : ((2 ^ Q : ℕ) : ℝ) = (2 : ℝ) ^ Q := by push_cast; rfl
    rw [hpow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  rw [totalWorstCoords_eq_exact_saturated hl_ge hl_le, intermediateCoordBound]
  change ((2 ^ Q : ℕ) : ℝ) ^ 2 *
      ((Q : ℝ) - (qStar Q l : ℝ) + 2 * ((2 : ℝ) ^ qStar Q l - 1) * ell) ≤
    ((2 ^ Q : ℕ) : ℝ) ^ 2 * (Real.logb 2 (((2 ^ Q : ℕ) : ℝ) * ell) + 2 * (1 - ell))
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hN2)
  rw [hlogN]
  have hconv := two_pow_neg_le_linear hf0 hf1
  have hdiff : ((Q : ℝ) - (qStar Q l : ℝ) + 2 * ((2 : ℝ) ^ qStar Q l - 1) * ell) -
      ((Q : ℝ) + Real.logb 2 ell + 2 * (1 - ell)) = f + 2 * (2 : ℝ) ^ (-f) - 2 := by
    rw [← hpow_ell]
    dsimp only [f]
    ring
  linarith

/-- Exact agreement of `L` and `L_intermediate` whenever `l = 2^m` (`Q ≤ m ≤ 2Q`). -/
theorem totalWorstCoords_eq_intermediate_of_pow_two {Q m : ℕ} (hm1 : Q ≤ m) (hm2 : m ≤ 2 * Q) :
    totalWorstCoords Q (2 ^ m) = intermediateCoordBound Q (2 ^ m) := by
  have hl_ge : 2 ^ Q ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
  have hl_le : 2 ^ m ≤ (2 ^ Q) ^ 2 := by
    rw [← pow_mul, mul_comm]
    exact Nat.pow_le_pow_right (by norm_num) hm2
  have hlog : -Real.logb 2 (((2 ^ m : ℕ) : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2) = ((2 * Q - m : ℕ) : ℝ) := by
    have hpowm : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
    have hpowQ : ((2 ^ Q : ℕ) : ℝ) ^ 2 = (2 : ℝ) ^ (2 * Q) := by
      push_cast; rw [← pow_mul, mul_comm]
    rw [hpowm, hpowQ, Real.logb_div (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      mul_one, mul_one, Nat.cast_sub hm2, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hqs : qStar Q (2 ^ m) = 2 * Q - m := by
    rw [(qStar_eq_floor_of_ge hl_ge hl_le).1, hlog, Nat.floor_natCast]
  rw [totalWorstCoords_eq_exact_saturated hl_ge hl_le, intermediateCoordBound]
  congr 1
  have hpowm : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
  have hpowQ : ((2 ^ Q : ℕ) : ℝ) = (2 : ℝ) ^ Q := by push_cast; rfl
  have hlog2 : Real.logb 2 (((2 ^ Q : ℕ) : ℝ) * (((2 ^ m : ℕ) : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2)) =
      (m : ℝ) - (Q : ℝ) := by
    rw [hpowQ, hpowm,
      show (2 : ℝ) ^ Q * ((2 : ℝ) ^ m / ((2 : ℝ) ^ Q) ^ 2) = (2 : ℝ) ^ m / (2 : ℝ) ^ Q by
        field_simp,
      Real.logb_div (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one, mul_one]
  have hprod : (2 : ℝ) ^ qStar Q (2 ^ m) * (((2 ^ m : ℕ) : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2) = 1 := by
    rw [hqs, hpowm, hpowQ, ← mul_div_assoc, ← pow_add, Nat.sub_add_cancel hm2, ← pow_mul, mul_comm]
    exact div_self (by positivity)
  rw [hlog2]
  have hqsR : (qStar Q (2 ^ m) : ℝ) = 2 * (Q : ℝ) - (m : ℝ) := by
    rw [hqs, Nat.cast_sub hm2, Nat.cast_mul, Nat.cast_ofNat]
  calc (Q : ℝ) - (qStar Q (2 ^ m) : ℝ) +
        2 * ((2 : ℝ) ^ qStar Q (2 ^ m) - 1) * (((2 ^ m : ℕ) : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2)
      = (Q : ℝ) - (qStar Q (2 ^ m) : ℝ) +
        2 * ((2 : ℝ) ^ qStar Q (2 ^ m) * (((2 ^ m : ℕ) : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2)) -
        2 * (((2 ^ m : ℕ) : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2) := by ring
    _ = (m : ℝ) - (Q : ℝ) + 2 * (1 - ((2 ^ m : ℕ) : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2) := by
        rw [hprod, hqsR]; ring

/-- Critical-point agreement (Sec. 3.2, L329): at `l = N = 2^Q` (`ℓ = 1/N`),
`L_intermediate = L_sparse = 2 N (N - 1)`. -/
theorem intermediateCoordBound_at_critical (Q : ℕ) :
    intermediateCoordBound Q (2 ^ Q) = sparseCoordBound Q (2 ^ Q) ∧
      sparseCoordBound Q (2 ^ Q) = 2 * ((2 ^ Q : ℕ) : ℝ) * (((2 ^ Q : ℕ) : ℝ) - 1) := by
  refine ⟨?_, by rw [sparseCoordBound]; ring⟩
  rw [← totalWorstCoords_eq_intermediate_of_pow_two le_rfl (by omega : Q ≤ 2 * Q)]
  exact totalWorstCoords_eq_sparse (Nat.one_le_pow Q 2 (by norm_num)) le_rfl

/-- Dense-limit agreement (Sec. 3.2, L331): at `l = N^2 = (2^Q)^2` (`ℓ = 1`),
`L_intermediate = L_dense = N^2 log₂ N`. -/
theorem intermediateCoordBound_at_dense (Q : ℕ) :
    intermediateCoordBound Q ((2 ^ Q) ^ 2) = (denseCoordCount Q : ℝ) := by
  rw [denseCoordCount_eq_logb, intermediateCoordBound]
  have hN2 : ((2 ^ Q : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
  have hdiv : (((2 ^ Q) ^ 2 : ℕ) : ℝ) / ((2 ^ Q : ℕ) : ℝ) ^ 2 = 1 := by
    rw [Nat.cast_pow]; exact div_self hN2
  rw [hdiv, mul_one, sub_self, mul_zero, add_zero]

/-! ### Section 3.2: Extreme Cases (`l = 1`, `l = N^2`, and Diagonal Operators; L333–335) -/

private lemma trackedSet_singleton_mem_iff (Q : ℕ) (r₀ : Fin Q → Fin 4) (k : ℕ) (hk : k ≤ Q)
    (r : Fin Q → Fin 4) :
    r ∈ trackedSet Q {r₀} k hk ↔
      (∀ q : Fin Q, q.val < k → r q = r₀ q ∨ r q = Fin.rev (r₀ q)) ∧
      (∀ q : Fin Q, k ≤ q.val → r q = r₀ q) := by
  induction k generalizing r with
  | zero =>
    rw [trackedSet_zero, Finset.mem_singleton]
    constructor
    · intro h; subst h; exact ⟨fun q hq ↦ (Nat.not_lt_zero _ hq).elim, fun _ _ ↦ rfl⟩
    · intro ⟨_, hge⟩; funext q; exact hge q (Nat.zero_le _)
  | succ k ih =>
    rw [trackedSet_succ, Finset.mem_union, Finset.mem_image]
    let qk : Fin Q := ⟨k, hk⟩
    constructor
    · intro h
      rcases h with hmem | ⟨r', hr', rfl⟩
      · obtain ⟨hlt, hge⟩ := (ih (Nat.le_of_succ_le hk) r).mp hmem
        refine ⟨fun q hq ↦ ?_, fun q hq ↦ hge q (Nat.le_of_succ_le hq)⟩
        by_cases hqk : q.val < k
        · exact hlt q hqk
        · have heq : q.val = k := by omega
          exact Or.inl (hge q (by omega))
      · obtain ⟨hlt, hge⟩ := (ih (Nat.le_of_succ_le hk) r').mp hr'
        refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
        · by_cases hqqk : q = qk
          · subst hqqk
            rw [flipCrumb_apply_self, hge qk le_rfl]
            exact Or.inr rfl
          · rw [flipCrumb_apply_ne hqqk]
            have hqk : q.val < k := by
              have : q.val ≠ k := fun h ↦ hqqk (Fin.ext h)
              omega
            exact hlt q hqk
        · have hqqk : q ≠ qk := fun h ↦ by
            have : q.val = k := congrArg Fin.val h
            omega
          rw [flipCrumb_apply_ne hqqk]
          exact hge q (Nat.le_of_succ_le hq)
    · intro ⟨hlt, hge⟩
      rcases hlt qk (Nat.lt_succ_self k) with hsame | hrev
      · left
        rw [ih (Nat.le_of_succ_le hk)]
        refine ⟨fun q hq ↦ hlt q (Nat.lt_succ_of_lt hq), fun q hq ↦ ?_⟩
        by_cases heq : q.val = k
        · have hqqk : q = qk := Fin.ext heq
          subst hqqk; exact hsame
        · exact hge q (by omega)
      · right
        refine ⟨flipCrumb qk r, ?_, flipCrumb_involutive qk r⟩
        rw [ih (Nat.le_of_succ_le hk)]
        refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
        · have hqqk : q ≠ qk := fun h ↦ by
            have : q.val = k := congrArg Fin.val h
            omega
          rw [flipCrumb_apply_ne hqqk]
          exact hlt q (Nat.lt_succ_of_lt hq)
        · by_cases hqqk : q = qk
          · subst hqqk; rw [flipCrumb_apply_self, hrev, Fin.rev_rev]
          · rw [flipCrumb_apply_ne hqqk]
            have hqv : q.val ≠ k := fun h ↦ hqqk (Fin.ext h)
            exact hge q (by omega)

/-- Exact tracked-set cardinality for a single initial nonzero coordinate (`l = 1`):
no couplings ever occur, so `|T_k| = 2^k` for every `k ≤ Q` (Sec. 3.2, L333). -/
theorem card_trackedSet_singleton (Q : ℕ) (r₀ : Fin Q → Fin 4) (k : ℕ) (hk : k ≤ Q) :
    (trackedSet Q {r₀} k hk).card = 2 ^ k := by
  induction k with
  | zero => simp [trackedSet_zero]
  | succ k ih =>
    rw [trackedSet_succ]
    let qk : Fin Q := ⟨k, hk⟩
    have hdisj : Disjoint (trackedSet Q {r₀} k (Nat.le_of_succ_le hk))
        ((trackedSet Q {r₀} k (Nat.le_of_succ_le hk)).image (flipCrumb qk)) := by
      refine Finset.disjoint_left.mpr fun r hr1 hr2 ↦ ?_
      rcases Finset.mem_image.mp hr2 with ⟨r', hr', rfl⟩
      have h1 := ((trackedSet_singleton_mem_iff Q r₀ k (Nat.le_of_succ_le hk) _).mp hr1).2
        qk le_rfl
      have h2 := ((trackedSet_singleton_mem_iff Q r₀ k (Nat.le_of_succ_le hk) r').mp hr').2
        qk le_rfl
      rw [flipCrumb_apply_self, h2] at h1
      have hv : (Fin.rev (r₀ qk) : ℕ) = (r₀ qk : ℕ) := congrArg Fin.val h1
      rw [Fin.val_rev] at hv
      omega
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (flipCrumb_involutive qk).injective,
      ih (Nat.le_of_succ_le hk)]
    ring

/-- No cancellations ever occur for a single nonzero initial coordinate `c0 = Pi.single r₀ v`
(`v ≠ 0`): the exact support of `c^{(k)}` equals `trackedSet Q {r₀} k hk` of size `2^k`
(Sec. 3.2, L333). -/
theorem support_iterCoord_singleton (Q : ℕ) (r₀ : Fin Q → Fin 4) {v : ℂ} (hv : v ≠ 0)
    (k : ℕ) (hk : k ≤ Q) :
    Finset.univ.filter (fun r : Fin Q → Fin 4 ↦ iterCoord Q k hk (Pi.single r₀ v) r ≠ 0) =
      trackedSet Q {r₀} k hk := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [iterCoord_eq_partial_bigM, Finset.sum_eq_single r₀]
  · simp only [Pi.single_eq_same, mul_ne_zero_iff, and_iff_left hv,
      Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff,
      trackedSet_singleton_mem_iff]
    constructor
    · intro h
      refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
      · have hne := h q
        simp only [hq, ↓reduceIte] at hne
        exact ((mMat_ne_zero_iff (r q) (r₀ q)).mp hne).imp Eq.symm (fun hr ↦ by
          rw [hr, Fin.rev_rev])
      · have hne := h q
        have hnot : ¬ q.val < k := not_lt.mpr hq
        simp only [hnot, ↓reduceIte] at hne
        by_contra hneq
        exact hne (by simp [hneq])
    · intro ⟨hlt, hge⟩ q
      by_cases hq : q.val < k
      · simp only [hq, ↓reduceIte]
        rw [mMat_ne_zero_iff]
        exact (hlt q hq).imp Eq.symm (fun hr ↦ by rw [hr, Fin.rev_rev])
      · simp only [hq, ↓reduceIte]
        have heq := hge q (not_lt.mp hq)
        simp [heq]
  · intro r' _ hne
    simp [Pi.single_eq_of_ne hne]
  · intro h; exact (h (Finset.mem_univ r₀)).elim

/-- Sec. 3.2 (L333): for any single nonzero entry (`l = 1`), the exact total number of nonzero
coordinates calculated across all `Q` iterations is `2 (N - 1) = L_sparse(Q, 1)`. -/
theorem sum_card_support_singleton (Q : ℕ) (r₀ : Fin Q → Fin 4) {v : ℂ} (hv : v ≠ 0) :
    (∑ q : Fin Q,
      ((Finset.univ.filter fun r : Fin Q → Fin 4 ↦
        iterCoord Q (q.val + 1) q.isLt (Pi.single r₀ v) r ≠ 0).card : ℝ)) =
      sparseCoordBound Q 1 := by
  have hterm : ∀ q : Fin Q,
      ((Finset.univ.filter fun r : Fin Q → Fin 4 ↦
        iterCoord Q (q.val + 1) q.isLt (Pi.single r₀ v) r ≠ 0).card : ℝ) =
      (2 : ℝ) ^ (q.val + 1) := by
    intro q
    rw [support_iterCoord_singleton Q r₀ hv, card_trackedSet_singleton]
    push_cast; rfl
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun q ↦ (2 : ℝ) ^ (q + 1)) Q, sum_two_pow_succ,
    sparseCoordBound]
  push_cast
  ring

/-- Sec. 3.2 (L333): for a dense initial coordinate set (`S = univ`, `l = N^2`), the tracked
coordinate count matches `L_dense = Q * N^2 = N^2 log₂ N` identically. -/
theorem sum_card_trackedSet_univ (Q : ℕ) :
    ∑ q : Fin Q, (trackedSet Q Finset.univ (q.val + 1) q.isLt).card = denseCoordCount Q := by
  have huniv : ∀ (k : ℕ) (hk : k ≤ Q), trackedSet Q Finset.univ k hk = Finset.univ := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [trackedSet_succ, ih (Nat.le_of_succ_le hk),
        Finset.union_eq_left.mpr (Finset.subset_univ _)]
  simp_rw [huniv]
  rw [Finset.sum_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, smul_eq_mul, denseCoordCount_eq]
  congr 1
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- The set of diagonal crumb indices `{r ∈ {0,1,2,3}^Q | ∀ q, r_q ∈ {0, 3}}`, corresponding to
diagonal matrix entries `(i, i)` (and Pauli strings built solely from `{I, σ_z}`). -/
def diagCrumbs (Q : ℕ) : Finset (Fin Q → Fin 4) :=
  Finset.univ.filter fun r ↦ ∀ q : Fin Q, r q = 0 ∨ r q = 3

/-- There are exactly `2^Q = N` diagonal crumb indices. -/
theorem card_diagCrumbs (Q : ℕ) : (diagCrumbs Q).card = 2 ^ Q := by
  have hbij : (diagCrumbs Q).card = (Finset.univ : Finset (Fin Q → Bool)).card := by
    refine Finset.card_bij (fun r _ q ↦ decide (r q = 3)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := (Finset.mem_filter.mp hr₁).2
      have h2 := (Finset.mem_filter.mp hr₂).2
      funext q
      have hq := congr_fun heq q
      rcases h1 q with h1q | h1q <;> rcases h2 q with h2q | h2q
      · rw [h1q, h2q]
      · simp [h1q, h2q] at hq
      · simp [h1q, h2q] at hq
      · rw [h1q, h2q]
    · intro b _
      refine ⟨fun q ↦ if b q then 3 else 0, ?_, ?_⟩
      · simp only [diagCrumbs, Finset.mem_filter, Finset.mem_univ, true_and]
        intro q; cases b q <;> simp
      · funext q; cases hb : b q <;> simp [hb]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Any diagonal matrix has initial coordinate support contained in `diagCrumbs Q`. -/
theorem initCoord_eq_zero_of_isDiag {Q : ℕ} {A : Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ}
    (hA : ∀ i j : Fin (2 ^ Q), i ≠ j → A i j = 0) {r : Fin Q → Fin 4}
    (hr : r ∉ diagCrumbs Q) : initCoord Q A r = 0 := by
  rw [initCoord_apply]
  apply hA
  intro heq
  apply hr
  simp only [diagCrumbs, Finset.mem_filter, Finset.mem_univ, true_and]
  intro q
  have h1 : indexToCrumbEquiv Q ((indexToCrumbEquiv Q).symm r) = r :=
    Equiv.apply_symm_apply _ r
  have hq : r q = pairToCrumb (qubitBit Q ((indexToCrumbEquiv Q).symm r).1 q,
      qubitBit Q ((indexToCrumbEquiv Q).symm r).2 q) := by
    conv_lhs => rw [← h1]
    rw [indexToCrumbEquiv_apply]
  rw [hq, heq]
  have hb := (qubitBit Q ((indexToCrumbEquiv Q).symm r).2 q).isLt
  have hval : (pairToCrumb (qubitBit Q ((indexToCrumbEquiv Q).symm r).2 q,
      qubitBit Q ((indexToCrumbEquiv Q).symm r).2 q) : ℕ) =
      2 * (qubitBit Q ((indexToCrumbEquiv Q).symm r).2 q : ℕ) +
        (qubitBit Q ((indexToCrumbEquiv Q).symm r).2 q : ℕ) :=
    pairToCrumb_val _ _
  rcases hv : (qubitBit Q ((indexToCrumbEquiv Q).symm r).2 q : ℕ) with _ | _ | n
  · left; apply Fin.ext; omega
  · right; apply Fin.ext; omega
  · omega

/-- `diagCrumbs Q` is invariant under every crumb flip `flipCrumb q`, so tracking `diagCrumbs Q`
never expands beyond cardinality `N = 2^Q` (Sec. 3.2, L335). -/
theorem trackedSet_diagCrumbs (Q : ℕ) (k : ℕ) (hk : k ≤ Q) :
    trackedSet Q (diagCrumbs Q) k hk = diagCrumbs Q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [trackedSet_succ, ih (Nat.le_of_succ_le hk)]
    ext r
    simp only [Finset.mem_union, Finset.mem_image, or_iff_left_iff_imp]
    rintro ⟨r', hr', rfl⟩
    simp only [diagCrumbs, Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
    intro q
    by_cases hq : q = ⟨k, hk⟩
    · subst hq
      rw [flipCrumb_apply_self]
      rcases hr' ⟨k, hk⟩ with h0 | h3
      · right; rw [h0]; rfl
      · left; rw [h3]; rfl
    · rw [flipCrumb_apply_ne hq]
      exact hr' q

/-- Sec. 3.2 (L335): for a diagonal operator, each iteration tracks density `ℓ_q = N⁻¹`
(`N = 2^Q` coordinates), so the total number of coordinates calculated is `N log₂ N`. -/
theorem sum_card_trackedSet_diagCrumbs (Q : ℕ) :
    (∑ q : Fin Q, ((trackedSet Q (diagCrumbs Q) (q.val + 1) q.isLt).card : ℝ)) =
      ((2 ^ Q : ℕ) : ℝ) * Real.logb 2 ((2 ^ Q : ℕ) : ℝ) := by
  simp_rw [trackedSet_diagCrumbs, card_diagCrumbs]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlog : Real.logb 2 ((2 ^ Q : ℕ) : ℝ) = (Q : ℝ) := by
    push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  rw [hlog, mul_comm]

/-- Any diagonal matrix has Pauli coordinates supported purely on `{I, σ_z}^{⊗ Q}`
(`diagCrumbs Q`). -/
theorem pauliCoord_eq_zero_of_isDiag {Q : ℕ} {A : Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ}
    (hA : ∀ i j : Fin (2 ^ Q), i ≠ j → A i j = 0) {r : Fin Q → Fin 4}
    (hr : r ∉ diagCrumbs Q) : pauliCoord Q A r = 0 := by
  rw [pauliCoord_apply]
  have hzero : iterCoord Q Q le_rfl (initCoord Q A) r = 0 := by
    have hnot : r ∉ trackedSet Q (diagCrumbs Q) Q le_rfl := by
      rw [trackedSet_diagCrumbs]; exact hr
    exact iterCoord_eq_zero_of_not_mem_trackedSet Q (diagCrumbs Q) Q le_rfl
      (fun r' hr' ↦ initCoord_eq_zero_of_isDiag hA hr') r hnot
  rw [hzero, mul_zero]

end Papers.arxiv_2011_08942
