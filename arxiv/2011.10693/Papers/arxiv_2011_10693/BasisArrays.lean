module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jordan Broussard, "Templates, Arrays, and Overlays", arXiv:2011.10693 (v1),
https://arxiv.org/abs/2011.10693v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2011_10693.StandardLayout

import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Zero-Region Bounds for Rectangular Basis Arrays

This module establishes the zero-region bounds for basis arrays `E(i, j)` associated to an
`(m + 1) × (n + 1)` rectangular overlay `B` with four nonzero corners (`IsRectOverlay B m n`) on the
origin-anchored standard initial conditions layout `standardLayout m n n 0 0` (`m` initial rows
`0 ≤ r < m` together with `n` initial columns `0 ≤ c < n`), specializes these bounds to `2 × 2`
rectangular overlays (`m = 1`, `n = 1`) and to the worked-example template `T = XY + 3Y + 2X - I`,
and provides concrete counterexample witnesses demonstrating the sharpness of each hypothesis in
Broussard's *Templates, Arrays, and Overlays* (`arXiv:2011.10693v1`).

For any field `F`, any `m, n : ℕ`, any `hB : IsRectOverlay B m n`, and any initial position
`(i, j) ∈ standardLayout m n n 0 0`, the basis array
`E(i, j) = basisArray B (hB.isInitialLayout_standardLayout 0 0) (i, j)` satisfies:
1. if `n ≤ j`, then `E(i, j) (k, l) = 0` for all `k : ℤ` and `l < j`;
2. if `j < 0`, then `E(i, j) (k, l) = 0` for all `k : ℤ` and `j < l`;
3. if `m ≤ i`, then `E(i, j) (k, l) = 0` for all `k < i` and `l : ℤ`;
4. if `i < 0`, then `E(i, j) (k, l) = 0` for all `i < k` and `l : ℤ`.

## Main declarations

* `Papers.arxiv_2011_10693.basisArray_eq_zero_of_ge_col`: column right-half-plane vanishing
  (`n ≤ j` implies `E(i, j) (k, l) = 0` for `l < j`).
* `Papers.arxiv_2011_10693.basisArray_eq_zero_of_lt_zero_col`: column left-half-plane vanishing
  (`j < 0` implies `E(i, j) (k, l) = 0` for `j < l`).
* `Papers.arxiv_2011_10693.basisArray_eq_zero_of_ge_row`: row upper-half-plane vanishing (`m ≤ i`
  implies `E(i, j) (k, l) = 0` for `k < i`).
* `Papers.arxiv_2011_10693.basisArray_eq_zero_of_lt_zero_row`: row lower-half-plane vanishing
  (`i < 0` implies `E(i, j) (k, l) = 0` for `i < k`).
* `Papers.arxiv_2011_10693.basisArray_eq_zero_of_isRectOverlay`: combined four-case zero-region
  theorem for rectangular overlays `IsRectOverlay B m n` on `standardLayout m n n 0 0`.
* `Papers.arxiv_2011_10693.basisArray_eq_zero_of_two_by_two`: specialization to `2 × 2`
  rectangular overlays (`m = 1`, `n = 1`) with hypotheses `0 < j`, `j < 0`, `0 < i`, and `i < 0`.
* `Papers.arxiv_2011_10693.workedOverlay_basisArray_eq_zero`: specialization to the
  worked-example overlay `Overlay.ofTemplate workedTemplate`.
* `Papers.arxiv_2011_10693.pascalOverlay_lemma4_counterexample`,
  `Papers.arxiv_2011_10693.not_forall_basisArray_eq_zero_two_by_two_missing_corner`:
  counterexample and disproof showing that omitting one of the four `2 × 2` corner nonvanishing
  hypotheses (`b_{0,1} = 0` in Pascal's overlay) allows a nonzero basis-array entry inside the
  stated zero region.
* `Papers.arxiv_2011_10693.workedOverlay_shifted_lemma4_counterexample`,
  `Papers.arxiv_2011_10693.not_forall_basisArray_eq_zero_two_by_two_unanchored`: counterexample
  and disproof showing that shifting the standard layout away from `(0, 0)`
  (`standardLayout 1 1 1 2 2`) allows a nonzero basis-array entry inside the stated zero region
  even when `IsRectOverlay B 1 1` holds.
* `Papers.arxiv_2011_10693.rectTwoByThreeOverlay`,
  `Papers.arxiv_2011_10693.rectTwoByThreeOverlay_case1_counterexample`,
  `Papers.arxiv_2011_10693.not_forall_basisArray_eq_zero_case1_swapped`: a `2 × 3` rectangular
  overlay (`m = 1`, `n = 2`) with all six entries nonzero showing that `j ≥ m` does not suffice in
  Case 1 when `m < n`.
* `Papers.arxiv_2011_10693.rectThreeByTwoOverlay`,
  `Papers.arxiv_2011_10693.rectThreeByTwoOverlay_case3_counterexample`,
  `Papers.arxiv_2011_10693.not_forall_basisArray_eq_zero_case3_swapped`: a `3 × 2` rectangular
  overlay (`m = 2`, `n = 1`) with all six entries nonzero showing that `i ≥ n` does not suffice in
  Case 3 when `n < m`.

## Source correspondence

* Lemma 4 (`Templates_Arrays_and_Overlays.tex:1225-1239`): `basisArray_eq_zero_of_two_by_two`,
  `workedOverlay_basisArray_eq_zero`, `pascalOverlay_lemma4_counterexample`,
  `not_forall_basisArray_eq_zero_two_by_two_missing_corner`,
  `workedOverlay_shifted_lemma4_counterexample`,
  `not_forall_basisArray_eq_zero_two_by_two_unanchored`.
* Theorem 6 (`Templates_Arrays_and_Overlays.tex:1282-1295`): `basisArray_eq_zero_of_ge_col`,
  `basisArray_eq_zero_of_lt_zero_col`, `basisArray_eq_zero_of_ge_row`,
  `basisArray_eq_zero_of_lt_zero_row`, `basisArray_eq_zero_of_isRectOverlay`,
  `rectTwoByThreeOverlay`, `rectTwoByThreeOverlay_all_entries_ne_zero`,
  `rectTwoByThreeOverlay_isRectOverlay`, `rectTwoByThreeOverlay_case1_counterexample`,
  `not_forall_basisArray_eq_zero_case1_swapped`, `rectThreeByTwoOverlay`,
  `rectThreeByTwoOverlay_all_entries_ne_zero`, `rectThreeByTwoOverlay_isRectOverlay`,
  `rectThreeByTwoOverlay_case3_counterexample`, `not_forall_basisArray_eq_zero_case3_swapped`.

## Formalization Notes

1. Lemma 4 (`Templates_Arrays_and_Overlays.tex:1225-1239`) states the zero-region bounds for an
   unspecified `2 × 2` overlay `B` and an arbitrary initial conditions layout `γ`, whereas the
   proof (`lines 1245-1258`) uses the standard initial conditions layout anchored at `(0, 0)` (row
   `0` and column `0`) and divides by corner entries `b_{0,0}` and `b_{1,0}` (with symmetric cases
   requiring `b_{0,1} ≠ 0` and `b_{1,1} ≠ 0`). Both hypotheses are necessary: for Pascal's overlay
   (`b_{0,1} = 0`) on `standardLayout 1 1 0 0 0`, `E(0, -1)_{1, 0} = 1 ≠ 0` despite `j = -1 < 0`
   and `l = 0 > j` (`pascalOverlay_lemma4_counterexample`,
   `not_forall_basisArray_eq_zero_two_by_two_missing_corner`); and for `workedTemplate`
   (`IsRectOverlay` with `m = n = 1`) on the shifted standard layout `standardLayout 1 1 1 2 2`,
   `E(0, 1)_{1, 0} = -7/4 ≠ 0` despite `j = 1 > 0` and `l = 0 < j`
   (`workedOverlay_shifted_lemma4_counterexample`,
   `not_forall_basisArray_eq_zero_two_by_two_unanchored`).
2. Theorem 6 (`Templates_Arrays_and_Overlays.tex:1282-1295`) writes `j ≥ m` in Case 1 (`line 1291`)
   and `i ≥ n` in Case 3 (`line 1293`) for an `(m + 1) × (n + 1)` overlay; because
   `standardLayout m n n 0 0` contains the `m` rows `0 ≤ r < m` and the `n` columns `0 ≤ c < n`,
   the sharp thresholds are `j ≥ n` in Case 1 (`basisArray_eq_zero_of_ge_col`) and `i ≥ m` in
   Case 3 (`basisArray_eq_zero_of_ge_row`). The `2 × 3` overlay `rectTwoByThreeOverlay` (`m = 1`,
   `n = 2`, all six entries nonzero) satisfies `E(1, 1)_{1, -1} = -1/2 ≠ 0` at `j = 1 ≥ m` with
   `l = -1 < j` (`rectTwoByThreeOverlay_case1_counterexample`,
   `not_forall_basisArray_eq_zero_case1_swapped`), and its transpose `rectThreeByTwoOverlay`
   (`m = 2`, `n = 1`, all six entries nonzero) satisfies `E(1, 1)_{-1, 1} = -1/2 ≠ 0` at
   `i = 1 ≥ n` with `k = -1 < i` (`rectThreeByTwoOverlay_case3_counterexample`,
   `not_forall_basisArray_eq_zero_case3_swapped`).
-/

public section

namespace Papers.arxiv_2011_10693

section RectangularZeroBounds

variable {F : Type*} [Field F]

private lemma row_eq_zero_of_init_zero (b : ℤ → F) {n : ℕ}
    (hb0 : b 0 ≠ 0) (hbn : b (n : ℤ) ≠ 0) {f : ℤ → F}
    (hinit : ∀ c : ℤ, 0 ≤ c → c < (n : ℤ) → f c = 0)
    (hrec : ∀ c : ℤ, ∑ q ∈ Finset.Icc (0 : ℤ) (n : ℤ), b q * f (c - q) = 0) :
    ∀ c : ℤ, f c = 0 := by
  have hf : f = fun _ ↦ 0 :=
    (existsUnique_row_solution b 0 n (by simpa using hb0) (by simpa using hbn)
      (fun _ ↦ 0) 0 (fun _ ↦ 0)).unique
      ⟨fun c hc0 hcn ↦ hinit c hc0 (by omega), fun c ↦ by simpa using hrec c⟩
      ⟨fun _ _ _ ↦ rfl, fun _ ↦ by simp⟩
  exact fun c ↦ congrFun hf c

private lemma basisArray_eq_zero_of_row_ne_on_col {B : Overlay F} {m n : ℕ}
    (hB : IsRectOverlay B m n) {i j r c : ℤ} (hr : r ≠ i) (hc0 : 0 ≤ c) (hcn : c < (n : ℤ)) :
    basisArray B (hB.isInitialLayout_standardLayout 0 0) (i, j) (r, c) = 0 := by
  have hmem : (r, c) ∈ standardLayout m n n 0 0 := by
    rw [mem_standardLayout_iff]
    omega
  exact basisArray_of_ne B (hB.isInitialLayout_standardLayout 0 0) (i, j) hmem
    (fun heq ↦ hr (congrArg Prod.fst heq))

private lemma basisArray_eq_zero_of_mid_row_ne {B : Overlay F} {m n : ℕ}
    (hB : IsRectOverlay B m n) {i j r : ℤ} (hr0 : 0 ≤ r) (hrm : r < (m : ℤ)) (hr : r ≠ i)
    (c : ℤ) :
    basisArray B (hB.isInitialLayout_standardLayout 0 0) (i, j) (r, c) = 0 := by
  have hmem : (r, c) ∈ standardLayout m n n 0 0 :=
    (mem_standardLayout_iff m n n 0 0 r c).mpr (Or.inl ⟨hr0, hrm⟩)
  exact basisArray_of_ne B (hB.isInitialLayout_standardLayout 0 0) (i, j) hmem
    (fun heq ↦ hr (congrArg Prod.fst heq))

private lemma basisArray_eq_zero_of_height_one {B : Overlay F} {n : ℕ}
    (hB : IsRectOverlay B 0 n) {i j k : ℤ} (hk : k ≠ i) (l : ℤ) :
    basisArray B (hB.isInitialLayout_standardLayout 0 0) (i, j) (k, l) = 0 := by
  let E := basisArray B (hB.isInitialLayout_standardLayout 0 0) (i, j)
  refine row_eq_zero_of_init_zero (fun q ↦ B (0, q)) hB.bot_right_ne_zero hB.bot_left_ne_zero
    (fun c hc0 hcn ↦ basisArray_eq_zero_of_row_ne_on_col hB hk hc0 hcn) (fun c ↦ ?_) l
  have happly : B.apply E (k, c) = 0 :=
    congrFun (apply_basisArray B (hB.isInitialLayout_standardLayout 0 0) (i, j)) (k, c)
  rw [B.apply_eq_double_sum E hB.support_subset k c] at happly
  simpa only [Nat.cast_zero, Finset.Icc_self, Finset.sum_singleton, sub_zero] using happly

private lemma basisArray_eq_zero_upward {B : Overlay F} {m n : ℕ}
    (hB : IsRectOverlay B m n) (hm : 1 ≤ m) {i j : ℤ}
    (hmid : ∀ r : ℤ, 0 ≤ r → r < (m : ℤ) → ∀ l : ℤ,
      basisArray B (hB.isInitialLayout_standardLayout 0 0) (i, j) (r, l) = 0)
    (d : ℕ) (hd_ne : ∀ d' : ℕ, d' ≤ d → (-1 - (d' : ℤ)) ≠ i) (l : ℤ) :
    basisArray B (hB.isInitialLayout_standardLayout 0 0) (i, j) (-1 - (d : ℤ), l) = 0 := by
  induction d using Nat.strong_induction_on generalizing l with
  | ind d ih =>
    let E := basisArray B (hB.isInitialLayout_standardLayout 0 0) (i, j)
    refine row_eq_zero_of_init_zero (fun q ↦ B ((m : ℤ), q))
      hB.top_right_ne_zero hB.top_left_ne_zero
      (fun c hc0 hcn ↦ basisArray_eq_zero_of_row_ne_on_col hB (hd_ne d le_rfl) hc0 hcn)
      (fun c ↦ ?_) l
    have happly : B.apply E ((m : ℤ) - 1 - (d : ℤ), c) = 0 :=
      congrFun (apply_basisArray B (hB.isInitialLayout_standardLayout 0 0) (i, j))
        ((m : ℤ) - 1 - (d : ℤ), c)
    rw [B.apply_eq_double_sum E hB.support_subset ((m : ℤ) - 1 - (d : ℤ)) c] at happly
    have hIcc : Finset.Icc (0 : ℤ) (m : ℤ) =
        insert (m : ℤ) (Finset.Icc (0 : ℤ) ((m - 1 : ℕ) : ℤ)) := by
      ext p; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : (m : ℤ) ∉ Finset.Icc (0 : ℤ) ((m - 1 : ℕ) : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnotmem] at happly
    have hsub : (m : ℤ) - 1 - (d : ℤ) - (m : ℤ) = -1 - (d : ℤ) := by ring
    rw [hsub] at happly
    have hrest :
        ∑ p ∈ Finset.Icc (0 : ℤ) ((m - 1 : ℕ) : ℤ),
          ∑ q ∈ Finset.Icc (0 : ℤ) (n : ℤ),
            B (p, q) * E ((m : ℤ) - 1 - (d : ℤ) - p, c - q) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      rw [Finset.mem_Icc] at hp
      have hval : E ((m : ℤ) - 1 - (d : ℤ) - p, c - q) = 0 := by
        by_cases hneg : (m : ℤ) - 1 - (d : ℤ) - p < 0
        · set d' : ℕ := (-1 - ((m : ℤ) - 1 - (d : ℤ) - p)).toNat
          have hreq : (m : ℤ) - 1 - (d : ℤ) - p = -1 - (d' : ℤ) := by omega
          rw [hreq]
          exact ih d' (by omega) (fun d'' hd'' ↦ hd_ne d'' (by omega)) (c - q)
        · exact hmid ((m : ℤ) - 1 - (d : ℤ) - p) (by omega) (by omega) (c - q)
      rw [hval, mul_zero]
    rw [hrest, add_zero] at happly
    exact happly

private lemma basisArray_eq_zero_downward {B : Overlay F} {m n : ℕ}
    (hB : IsRectOverlay B m n) (hm : 1 ≤ m) {i j : ℤ}
    (hmid : ∀ r : ℤ, 0 ≤ r → r < (m : ℤ) → ∀ l : ℤ,
      basisArray B (hB.isInitialLayout_standardLayout 0 0) (i, j) (r, l) = 0)
    (d : ℕ) (hd_ne : ∀ d' : ℕ, d' ≤ d → ((m : ℤ) + (d' : ℤ)) ≠ i) (l : ℤ) :
    basisArray B (hB.isInitialLayout_standardLayout 0 0) (i, j) ((m : ℤ) + (d : ℤ), l) = 0 := by
  induction d using Nat.strong_induction_on generalizing l with
  | ind d ih =>
    let E := basisArray B (hB.isInitialLayout_standardLayout 0 0) (i, j)
    refine row_eq_zero_of_init_zero (fun q ↦ B (0, q)) hB.bot_right_ne_zero hB.bot_left_ne_zero
      (fun c hc0 hcn ↦ basisArray_eq_zero_of_row_ne_on_col hB (hd_ne d le_rfl) hc0 hcn)
      (fun c ↦ ?_) l
    have happly : B.apply E ((m : ℤ) + (d : ℤ), c) = 0 :=
      congrFun (apply_basisArray B (hB.isInitialLayout_standardLayout 0 0) (i, j))
        ((m : ℤ) + (d : ℤ), c)
    rw [B.apply_eq_double_sum E hB.support_subset ((m : ℤ) + (d : ℤ)) c] at happly
    have hIcc : Finset.Icc (0 : ℤ) (m : ℤ) = insert (0 : ℤ) (Finset.Icc (1 : ℤ) (m : ℤ)) := by
      ext p; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : (0 : ℤ) ∉ Finset.Icc (1 : ℤ) (m : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnotmem] at happly
    simp only [sub_zero] at happly
    have hrest :
        ∑ p ∈ Finset.Icc (1 : ℤ) (m : ℤ),
          ∑ q ∈ Finset.Icc (0 : ℤ) (n : ℤ),
            B (p, q) * E ((m : ℤ) + (d : ℤ) - p, c - q) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      rw [Finset.mem_Icc] at hp
      have hval : E ((m : ℤ) + (d : ℤ) - p, c - q) = 0 := by
        by_cases hge : (m : ℤ) ≤ (m : ℤ) + (d : ℤ) - p
        · set d' : ℕ := ((m : ℤ) + (d : ℤ) - p - (m : ℤ)).toNat
          have hreq : (m : ℤ) + (d : ℤ) - p = (m : ℤ) + (d' : ℤ) := by omega
          rw [hreq]
          exact ih d' (by omega) (fun d'' hd'' ↦ hd_ne d'' (by omega)) (c - q)
        · exact hmid ((m : ℤ) + (d : ℤ) - p) (by omega) (by omega) (c - q)
      rw [hval, mul_zero]
    rw [hrest, add_zero] at happly
    exact happly

/-- For an `(m + 1) × (n + 1)` rectangular overlay `B` with four nonzero corners and an initial
position `(i, j) ∈ standardLayout m n n 0 0` satisfying `m ≤ i`, the basis array `E(i, j)` vanishes
on every row `k < i`. -/
theorem basisArray_eq_zero_of_ge_row {B : Overlay F} {m n : ℕ}
    (hB : IsRectOverlay B m n) {i j : ℤ} (hij : (i, j) ∈ standardLayout m n n 0 0)
    (hi : (m : ℤ) ≤ i) {k : ℤ} (hk : k < i) (l : ℤ) :
    basisArray B (hB.isInitialLayout_standardLayout 0 0) (i, j) (k, l) = 0 := by
  rcases (mem_standardLayout_iff m n n 0 0 i j).mp hij with ⟨_, him⟩ | ⟨hi0, _, _⟩ | ⟨_, _, _⟩
  · omega
  · omega
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact basisArray_eq_zero_of_height_one hB (by omega) l
    · have hmid : ∀ r : ℤ, 0 ≤ r → r < (m : ℤ) → ∀ c : ℤ,
          basisArray B (hB.isInitialLayout_standardLayout 0 0) (i, j) (r, c) = 0 :=
        fun r hr0 hrm c ↦ basisArray_eq_zero_of_mid_row_ne hB hr0 hrm (by omega) c
      by_cases hk0 : k < 0
      · set d : ℕ := (-1 - k).toNat
        have hkeq : k = -1 - (d : ℤ) := by omega
        rw [hkeq]
        exact basisArray_eq_zero_upward hB hm hmid d (fun d' _ ↦ by omega) l
      · by_cases hkm : k < (m : ℤ)
        · exact hmid k (by omega) hkm l
        · set d : ℕ := (k - (m : ℤ)).toNat
          have hkeq : k = (m : ℤ) + (d : ℤ) := by omega
          rw [hkeq]
          exact basisArray_eq_zero_downward hB hm hmid d (fun d' hd' ↦ by omega) l

/-- For an `(m + 1) × (n + 1)` rectangular overlay `B` with four nonzero corners and an initial
position `(i, j) ∈ standardLayout m n n 0 0` satisfying `i < 0`, the basis array `E(i, j)` vanishes
on every row `k > i`. -/
theorem basisArray_eq_zero_of_lt_zero_row {B : Overlay F} {m n : ℕ}
    (hB : IsRectOverlay B m n) {i j : ℤ} (hij : (i, j) ∈ standardLayout m n n 0 0)
    (hi : i < 0) {k : ℤ} (hk : i < k) (l : ℤ) :
    basisArray B (hB.isInitialLayout_standardLayout 0 0) (i, j) (k, l) = 0 := by
  rcases (mem_standardLayout_iff m n n 0 0 i j).mp hij with ⟨hi0, _⟩ | ⟨_, _, _⟩ | ⟨him, _, _⟩
  · omega
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact basisArray_eq_zero_of_height_one hB (by omega) l
    · have hmid : ∀ r : ℤ, 0 ≤ r → r < (m : ℤ) → ∀ c : ℤ,
          basisArray B (hB.isInitialLayout_standardLayout 0 0) (i, j) (r, c) = 0 :=
        fun r hr0 hrm c ↦ basisArray_eq_zero_of_mid_row_ne hB hr0 hrm (by omega) c
      by_cases hk0 : k < 0
      · set d : ℕ := (-1 - k).toNat
        have hkeq : k = -1 - (d : ℤ) := by omega
        rw [hkeq]
        exact basisArray_eq_zero_upward hB hm hmid d (fun d' hd' ↦ by omega) l
      · by_cases hkm : k < (m : ℤ)
        · exact hmid k (by omega) hkm l
        · set d : ℕ := (k - (m : ℤ)).toNat
          have hkeq : k = (m : ℤ) + (d : ℤ) := by omega
          rw [hkeq]
          exact basisArray_eq_zero_downward hB hm hmid d (fun d' _ ↦ by omega) l
  · omega

private def swapArray {α : Type*} (A : BiArray α) : BiArray α := fun p ↦ A p.swap

private noncomputable def swapOverlay {α : Type*} [Zero α] (B : Overlay α) : Overlay α :=
  B.equivMapDomain (Equiv.prodComm ℤ ℤ)

private lemma swapOverlay_apply {α : Type*} [Zero α] (B : Overlay α) (r c : ℤ) :
    swapOverlay B (r, c) = B (c, r) := by
  simp [swapOverlay]

private lemma IsRectOverlay.swap {B : Overlay F} {m n : ℕ} (hB : IsRectOverlay B m n) :
    IsRectOverlay (swapOverlay B) n m where
  support_subset p hp := by
    rcases p with ⟨r, c⟩
    have hne : B (c, r) ≠ 0 := by
      rw [← swapOverlay_apply]
      exact Finsupp.mem_support_iff.mp hp
    rcases hB.support_subset (c, r) (Finsupp.mem_support_iff.mpr hne) with ⟨hc0, hcm, hr0, hrn⟩
    exact ⟨hr0, hrn, hc0, hcm⟩
  bot_right_ne_zero := by rw [swapOverlay_apply]; exact hB.bot_right_ne_zero
  bot_left_ne_zero := by rw [swapOverlay_apply]; exact hB.top_right_ne_zero
  top_right_ne_zero := by rw [swapOverlay_apply]; exact hB.bot_left_ne_zero
  top_left_ne_zero := by rw [swapOverlay_apply]; exact hB.top_left_ne_zero

private lemma mem_standardLayout_swap_iff (m n : ℕ) (r c : ℤ) :
    (r, c) ∈ standardLayout m n n 0 0 ↔ (c, r) ∈ standardLayout n m m 0 0 := by
  simp only [mem_standardLayout_iff]
  omega

private lemma swapOverlay_apply_swapArray {B : Overlay F} {m n : ℕ}
    (hB : IsRectOverlay B m n) (A : BiArray F) (r c : ℤ) :
    (swapOverlay B).apply (swapArray A) (r, c) = B.apply A (c, r) := by
  rw [(swapOverlay B).apply_eq_double_sum (swapArray A) hB.swap.support_subset r c,
    B.apply_eq_double_sum A hB.support_subset c r, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [swapOverlay_apply]
  rfl

private lemma basisArray_swapOverlay {B : Overlay F} {m n : ℕ}
    (hB : IsRectOverlay B m n) (p : ℤ × ℤ) (q : ℤ × ℤ) :
    basisArray B (hB.isInitialLayout_standardLayout 0 0) p q =
      basisArray (swapOverlay B) (hB.swap.isInitialLayout_standardLayout 0 0) p.swap q.swap := by
  have heq : swapArray (basisArray B (hB.isInitialLayout_standardLayout 0 0) p) =
      basisArray (swapOverlay B) (hB.swap.isInitialLayout_standardLayout 0 0) p.swap := by
    refine eq_basisArray (swapOverlay B) (hB.swap.isInitialLayout_standardLayout 0 0) p.swap ?_ ?_
    · ext ⟨r, c⟩
      rw [swapOverlay_apply_swapArray hB, Pi.zero_apply]
      exact congrFun (apply_basisArray B (hB.isInitialLayout_standardLayout 0 0) p) (c, r)
    · rintro ⟨r, c⟩ hrc
      have hcr : (c, r) ∈ standardLayout m n n 0 0 :=
        (mem_standardLayout_swap_iff m n c r).mpr hrc
      change basisArray B (hB.isInitialLayout_standardLayout 0 0) p (c, r) =
        if (r, c) = p.swap then 1 else 0
      rw [basisArray_apply_mem B (hB.isInitialLayout_standardLayout 0 0) p hcr]
      rcases p with ⟨i, j⟩
      exact if_congr ⟨fun h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h),
        fun h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)⟩ rfl rfl
  exact congrFun heq q.swap

/-- For an `(m + 1) × (n + 1)` rectangular overlay `B` with four nonzero corners and an initial
position `(i, j) ∈ standardLayout m n n 0 0` satisfying `n ≤ j`, the basis array `E(i, j)` vanishes
on every column `l < j`. -/
theorem basisArray_eq_zero_of_ge_col {B : Overlay F} {m n : ℕ}
    (hB : IsRectOverlay B m n) {i j : ℤ} (hij : (i, j) ∈ standardLayout m n n 0 0)
    (hj : (n : ℤ) ≤ j) (k : ℤ) {l : ℤ} (hl : l < j) :
    basisArray B (hB.isInitialLayout_standardLayout 0 0) (i, j) (k, l) = 0 := by
  rw [basisArray_swapOverlay hB (i, j) (k, l)]
  exact basisArray_eq_zero_of_ge_row hB.swap ((mem_standardLayout_swap_iff m n i j).mp hij) hj hl k

/-- For an `(m + 1) × (n + 1)` rectangular overlay `B` with four nonzero corners and an initial
position `(i, j) ∈ standardLayout m n n 0 0` satisfying `j < 0`, the basis array `E(i, j)` vanishes
on every column `l > j`. -/
theorem basisArray_eq_zero_of_lt_zero_col {B : Overlay F} {m n : ℕ}
    (hB : IsRectOverlay B m n) {i j : ℤ} (hij : (i, j) ∈ standardLayout m n n 0 0)
    (hj : j < 0) (k : ℤ) {l : ℤ} (hl : j < l) :
    basisArray B (hB.isInitialLayout_standardLayout 0 0) (i, j) (k, l) = 0 := by
  rw [basisArray_swapOverlay hB (i, j) (k, l)]
  exact basisArray_eq_zero_of_lt_zero_row hB.swap ((mem_standardLayout_swap_iff m n i j).mp hij)
    hj hl k

/-- Combined four-region vanishing theorem for basis arrays `E(i, j)` of an `(m + 1) × (n + 1)`
rectangular overlay `B` with four nonzero corners on `standardLayout m n n 0 0`:
- `n ≤ j` implies `E(i, j) (k, l) = 0` for `l < j`;
- `j < 0` implies `E(i, j) (k, l) = 0` for `j < l`;
- `m ≤ i` implies `E(i, j) (k, l) = 0` for `k < i`;
- `i < 0` implies `E(i, j) (k, l) = 0` for `i < k`. -/
theorem basisArray_eq_zero_of_isRectOverlay {B : Overlay F} {m n : ℕ}
    (hB : IsRectOverlay B m n) {i j : ℤ} (hij : (i, j) ∈ standardLayout m n n 0 0) :
    ((n : ℤ) ≤ j → ∀ (k : ℤ) {l : ℤ}, l < j →
      basisArray B (hB.isInitialLayout_standardLayout 0 0) (i, j) (k, l) = 0) ∧
    (j < 0 → ∀ (k : ℤ) {l : ℤ}, j < l →
      basisArray B (hB.isInitialLayout_standardLayout 0 0) (i, j) (k, l) = 0) ∧
    ((m : ℤ) ≤ i → ∀ {k : ℤ} (l : ℤ), k < i →
      basisArray B (hB.isInitialLayout_standardLayout 0 0) (i, j) (k, l) = 0) ∧
    (i < 0 → ∀ {k : ℤ} (l : ℤ), i < k →
      basisArray B (hB.isInitialLayout_standardLayout 0 0) (i, j) (k, l) = 0) :=
  ⟨fun hj k {l} hl ↦ basisArray_eq_zero_of_ge_col hB hij hj k (l := l) hl,
    fun hj k {l} hl ↦ basisArray_eq_zero_of_lt_zero_col hB hij hj k (l := l) hl,
    fun hi {k} l hk ↦ basisArray_eq_zero_of_ge_row hB hij hi (k := k) hk l,
    fun hi {k} l hk ↦ basisArray_eq_zero_of_lt_zero_row hB hij hi (k := k) hk l⟩

/-- Zero-region bounds for basis arrays `E(i, j)` of a `2 × 2` rectangular overlay `B` with four
nonzero corners (`IsRectOverlay B 1 1`) on `standardLayout 1 1 1 0 0`:
- `0 < j` implies `E(i, j) (k, l) = 0` for `l < j`;
- `j < 0` implies `E(i, j) (k, l) = 0` for `j < l`;
- `0 < i` implies `E(i, j) (k, l) = 0` for `k < i`;
- `i < 0` implies `E(i, j) (k, l) = 0` for `i < k`. -/
theorem basisArray_eq_zero_of_two_by_two {B : Overlay F}
    (hB : IsRectOverlay B 1 1) {i j : ℤ} (hij : (i, j) ∈ standardLayout 1 1 1 0 0) :
    (0 < j → ∀ (k : ℤ) {l : ℤ}, l < j →
      basisArray B (hB.isInitialLayout_standardLayout 0 0) (i, j) (k, l) = 0) ∧
    (j < 0 → ∀ (k : ℤ) {l : ℤ}, j < l →
      basisArray B (hB.isInitialLayout_standardLayout 0 0) (i, j) (k, l) = 0) ∧
    (0 < i → ∀ {k : ℤ} (l : ℤ), k < i →
      basisArray B (hB.isInitialLayout_standardLayout 0 0) (i, j) (k, l) = 0) ∧
    (i < 0 → ∀ {k : ℤ} (l : ℤ), i < k →
      basisArray B (hB.isInitialLayout_standardLayout 0 0) (i, j) (k, l) = 0) :=
  ⟨fun hj k {l} hl ↦ basisArray_eq_zero_of_ge_col hB hij (by omega) k (l := l) hl,
    fun hj k {l} hl ↦ basisArray_eq_zero_of_lt_zero_col hB hij hj k (l := l) hl,
    fun hi {k} l hk ↦ basisArray_eq_zero_of_ge_row hB hij (by omega) (k := k) hk l,
    fun hi {k} l hk ↦ basisArray_eq_zero_of_lt_zero_row hB hij hi (k := k) hk l⟩

end RectangularZeroBounds

section WorkedExampleAndCounterexamples

/-- Zero-region bounds for the basis arrays `E(i, j)` of the worked-example template
`T = XY + 3Y + 2X - I` on the origin-anchored standard layout `standardLayout 1 1 1 0 0`. -/
theorem workedOverlay_basisArray_eq_zero {i j : ℤ}
    (hij : (i, j) ∈ standardLayout 1 1 1 0 0) :
    (0 < j → ∀ (k : ℤ) {l : ℤ}, l < j →
      basisArray (Overlay.ofTemplate workedTemplate)
        (workedOverlay_isInitialLayout_standardLayout 0 0) (i, j) (k, l) = 0) ∧
    (j < 0 → ∀ (k : ℤ) {l : ℤ}, j < l →
      basisArray (Overlay.ofTemplate workedTemplate)
        (workedOverlay_isInitialLayout_standardLayout 0 0) (i, j) (k, l) = 0) ∧
    (0 < i → ∀ {k : ℤ} (l : ℤ), k < i →
      basisArray (Overlay.ofTemplate workedTemplate)
        (workedOverlay_isInitialLayout_standardLayout 0 0) (i, j) (k, l) = 0) ∧
    (i < 0 → ∀ {k : ℤ} (l : ℤ), i < k →
      basisArray (Overlay.ofTemplate workedTemplate)
        (workedOverlay_isInitialLayout_standardLayout 0 0) (i, j) (k, l) = 0) :=
  basisArray_eq_zero_of_two_by_two workedOverlay_isRectOverlay hij

/-- Sharpness witness for the four-corner nonvanishing hypothesis on `2 × 2` overlays: for Pascal's
template `T = I - Y(I + X)` over `ℚ` (whose `2 × 2` overlay has `b_{0,1} = 0` while `b_{0,0} = 1`,
`b_{1,0} = -1`, `b_{1,1} = -1`) on the origin-anchored standard layout `standardLayout 1 1 0 0 0`,
the initial point `(0, -1)` satisfies `j = -1 < 0` and `l = 0 > j`, yet
`E(0, -1)_{1, 0} = 1 ≠ 0`. -/
theorem pascalOverlay_lemma4_counterexample :
    Overlay.ofTemplate (pascalTemplate ℚ) (0, 1) = 0 ∧
    ((0 : ℤ), (-1 : ℤ)) ∈ standardLayout 1 1 0 0 0 ∧
    (-1 : ℤ) < (0 : ℤ) ∧
    basisArray (Overlay.ofTemplate (pascalTemplate ℚ))
      (pascalOverlay_isInitialLayout_standardLayout ℚ 0 0) (0, -1) (1, 0) = 1 ∧
    basisArray (Overlay.ofTemplate (pascalTemplate ℚ))
      (pascalOverlay_isInitialLayout_standardLayout ℚ 0 0) (0, -1) (1, 0) ≠ 0 := by
  let B := Overlay.ofTemplate (pascalTemplate ℚ)
  let hγ := pascalOverlay_isInitialLayout_standardLayout ℚ 0 0
  let E := basisArray B hγ (0, -1)
  have hb01 : B (0, 1) = 0 := by
    rw [ofTemplate_pascalTemplate_entry]
    norm_num
  have hmem_m1 : ((0 : ℤ), (-1 : ℤ)) ∈ standardLayout 1 1 0 0 0 :=
    (mem_standardLayout_iff 1 1 0 0 0 0 (-1)).mpr (Or.inl ⟨by omega, by omega⟩)
  have hmem_0 : ((0 : ℤ), (0 : ℤ)) ∈ standardLayout 1 1 0 0 0 :=
    (mem_standardLayout_iff 1 1 0 0 0 0 0).mpr (Or.inl ⟨by omega, by omega⟩)
  have hT : IsTemplateArray (pascalTemplate ℚ) E := by
    rw [isTemplateArray_iff, ← Overlay.apply_ofTemplate]
    exact apply_basisArray B hγ (0, -1)
  have hrec := (isTemplateArray_pascalTemplate_iff ℚ E).mp hT 1 0
  have h00 : E (0, 0) = 0 := basisArray_of_ne B hγ (0, -1) hmem_0 (by decide)
  have h0m1 : E (0, -1) = 1 := basisArray_self B hγ hmem_m1
  have h10 : E (1, 0) = 1 := by
    norm_num at hrec
    linarith
  exact ⟨hb01, hmem_m1, by omega, h10, by linarith⟩

/-- Sharpness witness for anchoring the standard layout at `(0, 0)`: for `workedTemplate`
(`T = XY + 3Y + 2X - I`, which satisfies `IsRectOverlay` with `m = n = 1`) on the shifted standard
layout `standardLayout 1 1 1 2 2`, the initial point `(0, 1)` satisfies `j = 1 > 0` and `l = 0 < j`,
yet `E(0, 1)_{1, 0} = -7/4 ≠ 0`. -/
theorem workedOverlay_shifted_lemma4_counterexample :
    IsRectOverlay (Overlay.ofTemplate workedTemplate) 1 1 ∧
    ((0 : ℤ), (1 : ℤ)) ∈ standardLayout 1 1 1 2 2 ∧
    (0 : ℤ) < (1 : ℤ) ∧
    basisArray (Overlay.ofTemplate workedTemplate)
      (workedOverlay_isInitialLayout_standardLayout 2 2) (0, 1) (1, 0) = -(7 / 4 : ℚ) ∧
    basisArray (Overlay.ofTemplate workedTemplate)
      (workedOverlay_isInitialLayout_standardLayout 2 2) (0, 1) (1, 0) ≠ 0 := by
  let B := Overlay.ofTemplate workedTemplate
  let hγ := workedOverlay_isInitialLayout_standardLayout 2 2
  let E := basisArray B hγ (0, 1)
  have hmem_01 : ((0 : ℤ), (1 : ℤ)) ∈ standardLayout 1 1 1 2 2 :=
    (mem_standardLayout_iff 1 1 1 2 2 0 1).mpr (Or.inl ⟨by omega, by omega⟩)
  have hmem_02 : ((0 : ℤ), (2 : ℤ)) ∈ standardLayout 1 1 1 2 2 :=
    (mem_standardLayout_iff 1 1 1 2 2 0 2).mpr (Or.inl ⟨by omega, by omega⟩)
  have hmem_00 : ((0 : ℤ), (0 : ℤ)) ∈ standardLayout 1 1 1 2 2 :=
    (mem_standardLayout_iff 1 1 1 2 2 0 0).mpr (Or.inl ⟨by omega, by omega⟩)
  have hmem_12 : ((1 : ℤ), (2 : ℤ)) ∈ standardLayout 1 1 1 2 2 :=
    (mem_standardLayout_iff 1 1 1 2 2 1 2).mpr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
  have hT : IsTemplateArray workedTemplate E := by
    rw [isTemplateArray_iff, ← Overlay.apply_ofTemplate]
    exact apply_basisArray B hγ (0, 1)
  have hrec := (isTemplateArray_workedTemplate_iff E).mp hT
  have h01 : E (0, 1) = 1 := basisArray_self B hγ hmem_01
  have h02 : E (0, 2) = 0 := basisArray_of_ne B hγ (0, 1) hmem_02 (by decide)
  have h00 : E (0, 0) = 0 := basisArray_of_ne B hγ (0, 1) hmem_00 (by decide)
  have h12 : E (1, 2) = 0 := basisArray_of_ne B hγ (0, 1) hmem_12 (by decide)
  have h11 : E (1, 1) = -(1 / 2 : ℚ) := by
    have hr := hrec 1 2
    norm_num at hr
    linarith
  have h10 : E (1, 0) = -(7 / 4 : ℚ) := by
    have hr := hrec 1 1
    norm_num at hr
    linarith
  exact ⟨workedOverlay_isRectOverlay, hmem_01, by omega, h10, by linarith⟩

/-- The `2 × 3` overlay (`m = 1`, `n = 2`) over `ℚ` corresponding to `(I - 2Y)(I - 3X + 2X²)`,
with nonzero entries `1, -3, 2` in row `0` and `-2, 6, -4` in row `1`. -/
noncomputable def rectTwoByThreeOverlay : Overlay ℚ :=
  Finsupp.single (0, 0) 1 + Finsupp.single (0, 1) (-3) + Finsupp.single (0, 2) 2 +
    Finsupp.single (1, 0) (-2) + Finsupp.single (1, 1) 6 + Finsupp.single (1, 2) (-4)

lemma rectTwoByThreeOverlay_def :
    rectTwoByThreeOverlay =
      Finsupp.single (0, 0) 1 + Finsupp.single (0, 1) (-3) + Finsupp.single (0, 2) 2 +
        Finsupp.single (1, 0) (-2) + Finsupp.single (1, 1) 6 + Finsupp.single (1, 2) (-4) := by
  rfl

/-- Explicit entry lookup formula for `rectTwoByThreeOverlay`. -/
lemma rectTwoByThreeOverlay_entry (i j : ℤ) :
    rectTwoByThreeOverlay (i, j) =
      if i = 0 ∧ j = 0 then 1
      else if i = 0 ∧ j = 1 then -3
      else if i = 0 ∧ j = 2 then 2
      else if i = 1 ∧ j = 0 then -2
      else if i = 1 ∧ j = 1 then 6
      else if i = 1 ∧ j = 2 then -4
      else 0 := by
  rw [rectTwoByThreeOverlay_def]
  simp only [Finsupp.add_apply]
  rcases eq_or_ne i 0 with rfl | hi0
  · rcases eq_or_ne j 0 with rfl | hj0
    · norm_num [Finsupp.single_apply]
    · rcases eq_or_ne j 1 with rfl | hj1
      · norm_num [Finsupp.single_apply]
      · rcases eq_or_ne j 2 with rfl | hj2
        · norm_num [Finsupp.single_apply]
        · simp [hj0, hj1, hj2]
  · rcases eq_or_ne i 1 with rfl | hi1
    · rcases eq_or_ne j 0 with rfl | hj0
      · norm_num [Finsupp.single_apply]
      · rcases eq_or_ne j 1 with rfl | hj1
        · norm_num [Finsupp.single_apply]
        · rcases eq_or_ne j 2 with rfl | hj2
          · norm_num [Finsupp.single_apply]
          · simp [hj0, hj1, hj2]
    · simp [hi0, hi1]

/-- Every entry of `rectTwoByThreeOverlay` in the `2 × 3` rectangle `{0, 1} × {0, 1, 2}` is
nonzero. -/
lemma rectTwoByThreeOverlay_all_entries_ne_zero :
    ∀ i ∈ Finset.Icc (0 : ℤ) 1, ∀ j ∈ Finset.Icc (0 : ℤ) 2,
      rectTwoByThreeOverlay (i, j) ≠ 0 := by
  intro i hi j hj
  rw [Finset.mem_Icc] at hi hj
  have hij : (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1 ∨ j = 2) := by omega
  rcases hij with ⟨rfl | rfl, rfl | rfl | rfl⟩ <;> rw [rectTwoByThreeOverlay_entry] <;> norm_num

/-- `rectTwoByThreeOverlay` is a `2 × 3` rectangular overlay (`m = 1`, `n = 2`) with four nonzero
corners. -/
lemma rectTwoByThreeOverlay_isRectOverlay : IsRectOverlay rectTwoByThreeOverlay 1 2 where
  support_subset p hp := by
    rcases p with ⟨i, j⟩
    have hne := Finsupp.mem_support_iff.mp hp
    rw [rectTwoByThreeOverlay_entry] at hne
    split_ifs at hne <;> try omega
    exact absurd rfl hne
  bot_right_ne_zero := by rw [rectTwoByThreeOverlay_entry]; norm_num
  bot_left_ne_zero := by rw [Nat.cast_ofNat, rectTwoByThreeOverlay_entry]; norm_num
  top_right_ne_zero := by rw [Nat.cast_one, rectTwoByThreeOverlay_entry]; norm_num
  top_left_ne_zero := by rw [Nat.cast_one, Nat.cast_ofNat, rectTwoByThreeOverlay_entry]; norm_num

/-- Sharpness witness showing that column zero-region bounds for an `(m + 1) × (n + 1)` rectangular
overlay require `j ≥ n` rather than `j ≥ m`: for `rectTwoByThreeOverlay` (`m = 1`, `n = 2`) on
`standardLayout 1 2 2 0 0`, the initial point `(1, 1)` satisfies `j = 1 ≥ m` and `l = -1 < j`, yet
`E(1, 1)_{1, -1} = -1/2 ≠ 0`. -/
theorem rectTwoByThreeOverlay_case1_counterexample :
    ((1 : ℤ), (1 : ℤ)) ∈ standardLayout 1 2 2 0 0 ∧
    ((1 : ℕ) : ℤ) ≤ (1 : ℤ) ∧ (-1 : ℤ) < (1 : ℤ) ∧
    basisArray rectTwoByThreeOverlay
      (rectTwoByThreeOverlay_isRectOverlay.isInitialLayout_standardLayout 0 0)
      (1, 1) (1, -1) = -(1 / 2 : ℚ) ∧
    basisArray rectTwoByThreeOverlay
      (rectTwoByThreeOverlay_isRectOverlay.isInitialLayout_standardLayout 0 0)
      (1, 1) (1, -1) ≠ 0 := by
  let hB := rectTwoByThreeOverlay_isRectOverlay
  let hγ := hB.isInitialLayout_standardLayout 0 0
  let E := basisArray rectTwoByThreeOverlay hγ (1, 1)
  have hmem_11 : ((1 : ℤ), (1 : ℤ)) ∈ standardLayout 1 2 2 0 0 :=
    (mem_standardLayout_iff 1 2 2 0 0 1 1).mpr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
  have hmem_10 : ((1 : ℤ), (0 : ℤ)) ∈ standardLayout 1 2 2 0 0 :=
    (mem_standardLayout_iff 1 2 2 0 0 1 0).mpr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
  have hrow0 : ∀ c : ℤ, E (0, c) = 0 := fun c ↦
    basisArray_of_ne rectTwoByThreeOverlay hγ (1, 1)
      ((mem_standardLayout_iff 1 2 2 0 0 0 c).mpr (Or.inl ⟨by omega, by omega⟩))
      (fun heq ↦ by have hfst : (0 : ℤ) = 1 := congrArg Prod.fst heq; omega)
  have h11 : E (1, 1) = 1 := basisArray_self rectTwoByThreeOverlay hγ hmem_11
  have h10 : E (1, 0) = 0 := basisArray_of_ne rectTwoByThreeOverlay hγ (1, 1) hmem_10 (by decide)
  have happly : rectTwoByThreeOverlay.apply E (1, 1) = 0 :=
    congrFun (apply_basisArray rectTwoByThreeOverlay hγ (1, 1)) (1, 1)
  rw [rectTwoByThreeOverlay.apply_eq_double_sum E hB.support_subset 1 1] at happly
  have hIcc1 : Finset.Icc (0 : ℤ) (1 : ℕ) = {0, 1} := by decide
  have hIcc2 : Finset.Icc (0 : ℤ) (2 : ℕ) = {0, 1, 2} := by decide
  rw [hIcc1, hIcc2] at happly
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    OfNat.zero_ne_ofNat, zero_ne_one, not_false_eq_true, or_self, Finset.sum_singleton,
    rectTwoByThreeOverlay_entry] at happly
  norm_num [hrow0 1, hrow0 0, hrow0 (-1), h11, h10] at happly
  have h1m1 : E (1, -1) = -(1 / 2 : ℚ) := by linarith
  exact ⟨hmem_11, by omega, by omega, h1m1, by linarith⟩

/-- The `3 × 2` overlay (`m = 2`, `n = 1`) over `ℚ` corresponding to `(I - 2X)(I - 3Y + 2Y²)`,
with nonzero entries `1, -3, 2` in column `0` and `-2, 6, -4` in column `1`. -/
noncomputable def rectThreeByTwoOverlay : Overlay ℚ :=
  Finsupp.single (0, 0) 1 + Finsupp.single (1, 0) (-3) + Finsupp.single (2, 0) 2 +
    Finsupp.single (0, 1) (-2) + Finsupp.single (1, 1) 6 + Finsupp.single (2, 1) (-4)

lemma rectThreeByTwoOverlay_def :
    rectThreeByTwoOverlay =
      Finsupp.single (0, 0) 1 + Finsupp.single (1, 0) (-3) + Finsupp.single (2, 0) 2 +
        Finsupp.single (0, 1) (-2) + Finsupp.single (1, 1) 6 + Finsupp.single (2, 1) (-4) := by
  rfl

private lemma rectThreeByTwoOverlay_eq_swap :
    rectThreeByTwoOverlay = swapOverlay rectTwoByThreeOverlay := by
  ext ⟨i, j⟩
  rw [swapOverlay_apply, rectThreeByTwoOverlay_def, rectTwoByThreeOverlay_def]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq]
  have hcomm (a b : ℤ) (v : ℚ) :
      (if a = i ∧ b = j then v else 0) = (if b = j ∧ a = i then v else 0) :=
    if_congr and_comm rfl rfl
  rw [hcomm 0 0, hcomm 1 0, hcomm 2 0, hcomm 0 1, hcomm 1 1, hcomm 2 1]

/-- Explicit entry lookup formula for `rectThreeByTwoOverlay`. -/
lemma rectThreeByTwoOverlay_entry (i j : ℤ) :
    rectThreeByTwoOverlay (i, j) =
      if i = 0 ∧ j = 0 then 1
      else if i = 1 ∧ j = 0 then -3
      else if i = 2 ∧ j = 0 then 2
      else if i = 0 ∧ j = 1 then -2
      else if i = 1 ∧ j = 1 then 6
      else if i = 2 ∧ j = 1 then -4
      else 0 := by
  rw [rectThreeByTwoOverlay_eq_swap, swapOverlay_apply, rectTwoByThreeOverlay_entry]
  have hcomm (a b : ℤ) : (j = b ∧ i = a) ↔ (i = a ∧ j = b) := and_comm
  simp only [hcomm 0 0, hcomm 1 0, hcomm 2 0, hcomm 0 1, hcomm 1 1, hcomm 2 1]

/-- Every entry of `rectThreeByTwoOverlay` in the `3 × 2` rectangle `{0, 1, 2} × {0, 1}` is
nonzero. -/
lemma rectThreeByTwoOverlay_all_entries_ne_zero :
    ∀ i ∈ Finset.Icc (0 : ℤ) 2, ∀ j ∈ Finset.Icc (0 : ℤ) 1,
      rectThreeByTwoOverlay (i, j) ≠ 0 := by
  intro i hi j hj
  rw [rectThreeByTwoOverlay_eq_swap, swapOverlay_apply]
  exact rectTwoByThreeOverlay_all_entries_ne_zero j hj i hi

/-- `rectThreeByTwoOverlay` is a `3 × 2` rectangular overlay (`m = 2`, `n = 1`) with four nonzero
corners. -/
lemma rectThreeByTwoOverlay_isRectOverlay : IsRectOverlay rectThreeByTwoOverlay 2 1 := by
  rw [rectThreeByTwoOverlay_eq_swap]
  exact rectTwoByThreeOverlay_isRectOverlay.swap

/-- Sharpness witness showing that row zero-region bounds for an `(m + 1) × (n + 1)` rectangular
overlay require `i ≥ m` rather than `i ≥ n`: for `rectThreeByTwoOverlay` (`m = 2`, `n = 1`) on
`standardLayout 2 1 1 0 0`, the initial point `(1, 1)` satisfies `i = 1 ≥ n` and `k = -1 < i`, yet
`E(1, 1)_{-1, 1} = -1/2 ≠ 0`. -/
theorem rectThreeByTwoOverlay_case3_counterexample :
    ((1 : ℤ), (1 : ℤ)) ∈ standardLayout 2 1 1 0 0 ∧
    ((1 : ℕ) : ℤ) ≤ (1 : ℤ) ∧ (-1 : ℤ) < (1 : ℤ) ∧
    basisArray rectThreeByTwoOverlay
      (rectThreeByTwoOverlay_isRectOverlay.isInitialLayout_standardLayout 0 0)
      (1, 1) (-1, 1) = -(1 / 2 : ℚ) ∧
    basisArray rectThreeByTwoOverlay
      (rectThreeByTwoOverlay_isRectOverlay.isInitialLayout_standardLayout 0 0)
      (1, 1) (-1, 1) ≠ 0 := by
  have hmem_11 : ((1 : ℤ), (1 : ℤ)) ∈ standardLayout 2 1 1 0 0 :=
    (mem_standardLayout_iff 2 1 1 0 0 1 1).mpr (Or.inl ⟨by omega, by omega⟩)
  have hswap_val : ∀ hγ : IsInitialLayout (swapOverlay rectTwoByThreeOverlay)
      (standardLayout 2 1 1 0 0),
      basisArray (swapOverlay rectTwoByThreeOverlay) hγ (1, 1) (-1, 1) = -(1 / 2 : ℚ) :=
    fun hγ ↦
      (basisArray_swapOverlay rectTwoByThreeOverlay_isRectOverlay (1, 1) (1, -1)).symm.trans
        rectTwoByThreeOverlay_case1_counterexample.2.2.2.1
  rw [← rectThreeByTwoOverlay_eq_swap] at hswap_val
  have hm11 : basisArray rectThreeByTwoOverlay
      (rectThreeByTwoOverlay_isRectOverlay.isInitialLayout_standardLayout 0 0)
      (1, 1) (-1, 1) = -(1 / 2 : ℚ) :=
    hswap_val (rectThreeByTwoOverlay_isRectOverlay.isInitialLayout_standardLayout 0 0)
  exact ⟨hmem_11, by omega, by omega, hm11, by linarith⟩

/-- Disproof of the literal `2 × 2` Case 2 zero-region claim without four-corner nonvanishing:
not every `2 × 2` template overlay `B = Overlay.ofTemplate T` satisfying
`IsOverlayBounds B 1 1 u l s t` on `standardLayout 1 u l 0 0` has `E(i, j)_{k, l} = 0` for
`j < 0 < l`. -/
theorem not_forall_basisArray_eq_zero_two_by_two_missing_corner :
    ¬ ∀ (T : Template ℚ) (u l s t : ℕ)
      (hB : IsOverlayBounds (Overlay.ofTemplate T) 1 1 u l s t)
      (i j : ℤ), (i, j) ∈ standardLayout 1 u l 0 0 →
      j < 0 → ∀ (k l : ℤ), j < l →
        basisArray (Overlay.ofTemplate T)
          (isInitialLayout_standardLayout hB 0 0) (i, j) (k, l) = 0 := by
  intro h
  rcases pascalOverlay_lemma4_counterexample with ⟨_, hmem, hj, _, hne⟩
  exact hne (h (pascalTemplate ℚ) 1 0 0 0 (pascalOverlay_isOverlayBounds ℚ) 0 (-1) hmem hj 1 0 hj)

/-- Disproof of the literal `2 × 2` Case 1 zero-region claim across arbitrary initial layouts:
even when `B = Overlay.ofTemplate T` satisfies `IsRectOverlay B 1 1`, `E(i, j)_{k, l} = 0` need not
hold for `0 < j` and `l < j` on a non-origin-anchored initial layout `γ`. -/
theorem not_forall_basisArray_eq_zero_two_by_two_unanchored :
    ¬ ∀ (T : Template ℚ), IsRectOverlay (Overlay.ofTemplate T) 1 1 →
      ∀ (γ : Set (ℤ × ℤ)) (hγ : IsInitialLayout (Overlay.ofTemplate T) γ)
      (i j : ℤ), (i, j) ∈ γ →
      0 < j → ∀ (k l : ℤ), l < j →
        basisArray (Overlay.ofTemplate T) hγ (i, j) (k, l) = 0 := by
  intro h
  rcases workedOverlay_shifted_lemma4_counterexample with ⟨hRect, hmem, hj, _, hne⟩
  exact hne (h workedTemplate hRect (standardLayout 1 1 1 2 2)
    (workedOverlay_isInitialLayout_standardLayout 2 2) 0 1 hmem hj 1 0 hj)

/-- Disproof of the swapped column threshold `j ≥ m` in rectangular Case 1: even for overlays
`B = Overlay.ofTemplate T` with all `(m + 1) × (n + 1)` entries nonzero on
`standardLayout m n n 0 0`, `(m : ℤ) ≤ j` does not imply `E(i, j)_{k, l} = 0` for `l < j`. -/
theorem not_forall_basisArray_eq_zero_case1_swapped :
    ¬ ∀ (m n : ℕ) (T : Template ℚ)
      (hB : IsRectOverlay (Overlay.ofTemplate T) m n),
      (∀ r ∈ Finset.Icc (0 : ℤ) m, ∀ c ∈ Finset.Icc (0 : ℤ) n,
        Overlay.ofTemplate T (r, c) ≠ 0) →
      ∀ (i j : ℤ), (i, j) ∈ standardLayout m n n 0 0 →
      (m : ℤ) ≤ j → ∀ (k l : ℤ), l < j →
        basisArray (Overlay.ofTemplate T)
          (hB.isInitialLayout_standardLayout 0 0) (i, j) (k, l) = 0 := by
  intro h
  have hof : Overlay.ofTemplate rectTwoByThreeOverlay.toTemplate = rectTwoByThreeOverlay :=
    Overlay.ofTemplate_toTemplate rectTwoByThreeOverlay fun p hp ↦
      ⟨(rectTwoByThreeOverlay_isRectOverlay.support_subset p hp).1,
       (rectTwoByThreeOverlay_isRectOverlay.support_subset p hp).2.2.1⟩
  have hRect : IsRectOverlay (Overlay.ofTemplate rectTwoByThreeOverlay.toTemplate) 1 2 := by
    rw [hof]
    exact rectTwoByThreeOverlay_isRectOverlay
  have hall : ∀ r ∈ Finset.Icc (0 : ℤ) (1 : ℕ), ∀ c ∈ Finset.Icc (0 : ℤ) (2 : ℕ),
      Overlay.ofTemplate rectTwoByThreeOverlay.toTemplate (r, c) ≠ 0 := by
    rw [hof]
    exact rectTwoByThreeOverlay_all_entries_ne_zero
  rcases rectTwoByThreeOverlay_case1_counterexample with ⟨hmem, hmj, hlj, _, hne⟩
  have hzero := h 1 2 rectTwoByThreeOverlay.toTemplate hRect hall 1 1 hmem hmj 1 (-1) hlj
  revert hzero hRect
  rw [hof]
  intro _ hzero'
  exact hne hzero'

/-- Disproof of the swapped row threshold `i ≥ n` in rectangular Case 3: even for overlays
`B = Overlay.ofTemplate T` with all `(m + 1) × (n + 1)` entries nonzero on
`standardLayout m n n 0 0`, `(n : ℤ) ≤ i` does not imply `E(i, j)_{k, l} = 0` for `k < i`. -/
theorem not_forall_basisArray_eq_zero_case3_swapped :
    ¬ ∀ (m n : ℕ) (T : Template ℚ)
      (hB : IsRectOverlay (Overlay.ofTemplate T) m n),
      (∀ r ∈ Finset.Icc (0 : ℤ) m, ∀ c ∈ Finset.Icc (0 : ℤ) n,
        Overlay.ofTemplate T (r, c) ≠ 0) →
      ∀ (i j : ℤ), (i, j) ∈ standardLayout m n n 0 0 →
      (n : ℤ) ≤ i → ∀ (k l : ℤ), k < i →
        basisArray (Overlay.ofTemplate T)
          (hB.isInitialLayout_standardLayout 0 0) (i, j) (k, l) = 0 := by
  intro h
  have hof : Overlay.ofTemplate rectThreeByTwoOverlay.toTemplate = rectThreeByTwoOverlay :=
    Overlay.ofTemplate_toTemplate rectThreeByTwoOverlay fun p hp ↦
      ⟨(rectThreeByTwoOverlay_isRectOverlay.support_subset p hp).1,
       (rectThreeByTwoOverlay_isRectOverlay.support_subset p hp).2.2.1⟩
  have hRect : IsRectOverlay (Overlay.ofTemplate rectThreeByTwoOverlay.toTemplate) 2 1 := by
    rw [hof]
    exact rectThreeByTwoOverlay_isRectOverlay
  have hall : ∀ r ∈ Finset.Icc (0 : ℤ) (2 : ℕ), ∀ c ∈ Finset.Icc (0 : ℤ) (1 : ℕ),
      Overlay.ofTemplate rectThreeByTwoOverlay.toTemplate (r, c) ≠ 0 := by
    rw [hof]
    exact rectThreeByTwoOverlay_all_entries_ne_zero
  rcases rectThreeByTwoOverlay_case3_counterexample with ⟨hmem, hni, hki, _, hne⟩
  have hzero := h 2 1 rectThreeByTwoOverlay.toTemplate hRect hall 1 1 hmem hni (-1) 1 hki
  revert hzero hRect
  rw [hof]
  intro _ hzero'
  exact hne hzero'

end WorkedExampleAndCounterexamples

end Papers.arxiv_2011_10693

end
