module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jordan Broussard, "Templates, Arrays, and Overlays", arXiv:2011.10693 (v1),
https://arxiv.org/abs/2011.10693v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2011_10693.Defs

import Mathlib.Tactic.LinearCombination

/-!
# Alternative Diagonal-and-Half-Row Initial Conditions Layout

This module proves that the non-standard initial conditions layout `diagonalHalfRowLayout k`
consisting of the main diagonal `{(i, i) | i ∈ ℤ}` together with the strict left half-row
`{(k, c) | c < k}` at a fixed row `k ∈ ℤ` is a valid initial conditions layout for any three-term
triangular template `T = b₀₀ + b₁₀ Y + b₁₁ X Y` with `b₀₀, b₁₀, b₁₁ ≠ 0`.

Passing to diagonal coordinates `(d, r) ↦ (r, r + d)` (`d = c - r`) transforms the two-dimensional
recurrence `b₀₀ A_{r,c} + b₁₀ A_{r-1,c} + b₁₁ A_{r-1,c-1} = 0` into
`b₀₀ D_d(r + 1) + b₁₀ D_{d+1}(r) + b₁₁ D_d(r) = 0`. From the prescribed main diagonal `D_0`:
* Super-diagonals `d ≥ 0` propagate upward in `d` via `b₁₀ ≠ 0`.
* Sub-diagonals `d = -(q + 1) < 0` propagate downward in `d` from `D_{-q}` as a bi-infinite
  first-order recurrence in `r` anchored at `D_{-(q+1)}(k)` using `b₀₀ ≠ 0` (`r > k`) and
  `b₁₁ ≠ 0` (`r < k`).

## Main declarations

* `Papers.arxiv_2011_10693.isInitialLayout_diagonalHalfRowLayout`: for nonzero `b₀₀, b₁₀, b₁₁`
  over a field `F` and any `k : ℤ`, `diagonalHalfRowLayout k` is an initial conditions layout for
  `triangularOverlay b₀₀ b₁₀ b₁₁`.
* `Papers.arxiv_2011_10693.existsUnique_isTemplateArray_diagonalHalfRowLayout`: every assignment
  of initial values on `diagonalHalfRowLayout k` extends to a unique template array annihilated by
  `triangularTemplate b₀₀ b₁₀ b₁₁`.
* `Papers.arxiv_2011_10693.pascalOverlay_isInitialLayout_diagonalHalfRowLayout`: specialization
  showing that `diagonalHalfRowLayout k` is an initial conditions layout for the Pascal-triangle
  overlay `Overlay.ofTemplate (pascalTemplate F)`.

## Source correspondence

* Motivating example and propagation diagrams (`Templates_Arrays_and_Overlays.tex:982-1045`,
  `1070-1216`): `isInitialLayout_diagonalHalfRowLayout`,
  `pascalOverlay_isInitialLayout_diagonalHalfRowLayout`
* Lemma 3 (`Templates_Arrays_and_Overlays.tex:1047-1067`):
  `isInitialLayout_diagonalHalfRowLayout`, `existsUnique_isTemplateArray_diagonalHalfRowLayout`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_10693

section Helpers

variable {F : Type*} [Field F]

private noncomputable def stepFwd (b₀₀ b₁₀ b₁₁ : F) (k : ℤ) (init : F) (prev : ℤ → F) : ℕ → F
  | 0 => init
  | m + 1 => -b₀₀⁻¹ * (b₁₀ * prev (k + m) + b₁₁ * stepFwd b₀₀ b₁₀ b₁₁ k init prev m)

private noncomputable def stepBwd (b₀₀ b₁₀ b₁₁ : F) (k : ℤ) (init : F) (prev : ℤ → F) : ℕ → F
  | 0 => init
  | m + 1 => -b₁₁⁻¹ * (b₀₀ * stepBwd b₀₀ b₁₀ b₁₁ k init prev m + b₁₀ * prev (k - (m + 1 : ℕ)))

private noncomputable def stepDiag (b₀₀ b₁₀ b₁₁ : F) (k : ℤ) (init : F) (prev : ℤ → F)
    (r : ℤ) : F :=
  if k ≤ r then stepFwd b₀₀ b₁₀ b₁₁ k init prev (r - k).toNat
  else stepBwd b₀₀ b₁₀ b₁₁ k init prev (k - r).toNat

private lemma stepDiag_add_nat (b₀₀ b₁₀ b₁₁ : F) (k : ℤ) (init : F) (prev : ℤ → F) (m : ℕ) :
    stepDiag b₀₀ b₁₀ b₁₁ k init prev (k + m) = stepFwd b₀₀ b₁₀ b₁₁ k init prev m := by
  have hk : k ≤ k + (m : ℤ) := by omega
  have hsub : (k + (m : ℤ) - k).toNat = m := by omega
  rw [stepDiag, ite_eq_left hk, hsub]

private lemma stepDiag_sub_nat (b₀₀ b₁₀ b₁₁ : F) (k : ℤ) (init : F) (prev : ℤ → F) (m : ℕ) :
    stepDiag b₀₀ b₁₀ b₁₁ k init prev (k - m) = stepBwd b₀₀ b₁₀ b₁₁ k init prev m := by
  cases m with
  | zero =>
    have hsub : (k - (0 : ℕ) - k).toNat = 0 := by omega
    rw [stepDiag, ite_eq_left (by omega), hsub]; rfl
  | succ m =>
    have hk : ¬ k ≤ k - ((m + 1 : ℕ) : ℤ) := by omega
    have hsub : (k - (k - ((m + 1 : ℕ) : ℤ))).toNat = m + 1 := by omega
    rw [stepDiag, ite_eq_right hk, hsub]

private lemma stepDiag_at_k (b₀₀ b₁₀ b₁₁ : F) (k : ℤ) (init : F) (prev : ℤ → F) :
    stepDiag b₀₀ b₁₀ b₁₁ k init prev k = init := by
  simpa [stepFwd] using stepDiag_add_nat b₀₀ b₁₀ b₁₁ k init prev 0

private lemma stepDiag_rec {b₀₀ b₁₀ b₁₁ : F} (hb₀₀ : b₀₀ ≠ 0) (hb₁₁ : b₁₁ ≠ 0) (k : ℤ)
    (init : F) (prev : ℤ → F) (r : ℤ) :
    b₀₀ * stepDiag b₀₀ b₁₀ b₁₁ k init prev (r + 1) + b₁₀ * prev r +
      b₁₁ * stepDiag b₀₀ b₁₀ b₁₁ k init prev r = 0 := by
  by_cases hkr : k ≤ r
  · let m : ℕ := (r - k).toNat
    have hr : r = k + (m : ℤ) := by omega
    have hr1 : r + 1 = k + ((m + 1 : ℕ) : ℤ) := by omega
    rw [hr1, stepDiag_add_nat, hr, stepDiag_add_nat, stepFwd]
    have hinv : b₀₀ * b₀₀⁻¹ = 1 := mul_inv_cancel₀ hb₀₀
    linear_combination
      -hinv * (b₁₀ * prev (k + (m : ℤ)) + b₁₁ * stepFwd b₀₀ b₁₀ b₁₁ k init prev m)
  · let m : ℕ := (k - 1 - r).toNat
    have hr : r = k - ((m + 1 : ℕ) : ℤ) := by omega
    have hr1 : r + 1 = k - (m : ℤ) := by omega
    rw [hr1, stepDiag_sub_nat, hr, stepDiag_sub_nat, stepBwd]
    have hinv : b₁₁ * b₁₁⁻¹ = 1 := mul_inv_cancel₀ hb₁₁
    linear_combination
      -hinv * (b₀₀ * stepBwd b₀₀ b₁₀ b₁₁ k init prev m + b₁₀ * prev (k - ((m + 1 : ℕ) : ℤ)))

private lemma stepDiag_unique {b₀₀ b₁₀ b₁₁ : F} (hb₀₀ : b₀₀ ≠ 0) (hb₁₁ : b₁₁ ≠ 0) (k : ℤ)
    (init : F) (prev : ℤ → F) {f : ℤ → F} (hk : f k = init)
    (hrec : ∀ r : ℤ, b₀₀ * f (r + 1) + b₁₀ * prev r + b₁₁ * f r = 0) :
    f = stepDiag b₀₀ b₁₀ b₁₁ k init prev := by
  have hfwd : ∀ m : ℕ, f (k + m) = stepFwd b₀₀ b₁₀ b₁₁ k init prev m := by
    intro m
    induction m with
    | zero => simpa [stepFwd] using hk
    | succ m ih =>
      have hr := hrec (k + m)
      have h1 : k + (m : ℤ) + 1 = k + ((m + 1 : ℕ) : ℤ) := by omega
      rw [h1, ih] at hr
      rw [stepFwd]
      have hinv : b₀₀⁻¹ * b₀₀ = 1 := inv_mul_cancel₀ hb₀₀
      linear_combination b₀₀⁻¹ * hr - hinv * f (k + ((m + 1 : ℕ) : ℤ))
  have hbwd : ∀ m : ℕ, f (k - m) = stepBwd b₀₀ b₁₀ b₁₁ k init prev m := by
    intro m
    induction m with
    | zero => simpa [stepBwd] using hk
    | succ m ih =>
      have hr := hrec (k - ((m + 1 : ℕ) : ℤ))
      have h1 : k - ((m + 1 : ℕ) : ℤ) + 1 = k - (m : ℤ) := by omega
      rw [h1, ih] at hr
      rw [stepBwd]
      have hinv : b₁₁⁻¹ * b₁₁ = 1 := inv_mul_cancel₀ hb₁₁
      linear_combination b₁₁⁻¹ * hr - hinv * f (k - ((m + 1 : ℕ) : ℤ))
  ext r
  by_cases hkr : k ≤ r
  · have hr : r = k + ((r - k).toNat : ℤ) := by omega
    rw [hr, hfwd, stepDiag_add_nat]
  · have hr : r = k - ((k - r).toNat : ℤ) := by omega
    rw [hr, hbwd, stepDiag_sub_nat]

private lemma diagMem (k r : ℤ) : (r, r) ∈ diagonalHalfRowLayout k :=
  (mem_diagonalHalfRowLayout_iff k r r).mpr (Or.inl rfl)

private lemma halfRowMem (k : ℤ) (q : ℕ) :
    (k, k - ((q + 1 : ℕ) : ℤ)) ∈ diagonalHalfRowLayout k :=
  (mem_diagonalHalfRowLayout_iff k k (k - ((q + 1 : ℕ) : ℤ))).mpr (Or.inr ⟨rfl, by omega⟩)

private noncomputable def upperDiag (b₀₀ b₁₀ b₁₁ : F) (k : ℤ)
    (g : diagonalHalfRowLayout k → F) : ℕ → ℤ → F
  | 0 => fun r ↦ g ⟨(r, r), diagMem k r⟩
  | n + 1 => fun r ↦
      -b₁₀⁻¹ * (b₀₀ * upperDiag b₀₀ b₁₀ b₁₁ k g n (r + 1) +
        b₁₁ * upperDiag b₀₀ b₁₀ b₁₁ k g n r)

private noncomputable def lowerDiag (b₀₀ b₁₀ b₁₁ : F) (k : ℤ)
    (g : diagonalHalfRowLayout k → F) : ℕ → ℤ → F
  | 0 => fun r ↦ g ⟨(r, r), diagMem k r⟩
  | q + 1 => stepDiag b₀₀ b₁₀ b₁₁ k (g ⟨(k, k - ((q + 1 : ℕ) : ℤ)), halfRowMem k q⟩)
      (lowerDiag b₀₀ b₁₀ b₁₁ k g q)

private noncomputable def diagFn (b₀₀ b₁₀ b₁₁ : F) (k : ℤ)
    (g : diagonalHalfRowLayout k → F) (d : ℤ) : ℤ → F :=
  if 0 ≤ d then upperDiag b₀₀ b₁₀ b₁₁ k g d.toNat
  else lowerDiag b₀₀ b₁₀ b₁₁ k g (-d).toNat

private lemma diagFn_natCast (b₀₀ b₁₀ b₁₁ : F) (k : ℤ) (g : diagonalHalfRowLayout k → F)
    (n : ℕ) : diagFn b₀₀ b₁₀ b₁₁ k g n = upperDiag b₀₀ b₁₀ b₁₁ k g n := by
  rw [diagFn, ite_eq_left (Nat.cast_nonneg n), Int.toNat_natCast]

private lemma diagFn_neg_natCast (b₀₀ b₁₀ b₁₁ : F) (k : ℤ) (g : diagonalHalfRowLayout k → F)
    (q : ℕ) : diagFn b₀₀ b₁₀ b₁₁ k g (-(q : ℤ)) = lowerDiag b₀₀ b₁₀ b₁₁ k g q := by
  cases q with
  | zero =>
    simpa [upperDiag, lowerDiag] using diagFn_natCast b₀₀ b₁₀ b₁₁ k g 0
  | succ q =>
    have hneg : ¬ (0 : ℤ) ≤ -((q + 1 : ℕ) : ℤ) := by omega
    rw [diagFn, ite_eq_right hneg, neg_neg, Int.toNat_natCast]

private lemma diagFn_rec {b₀₀ b₁₀ b₁₁ : F} (hb₀₀ : b₀₀ ≠ 0) (hb₁₀ : b₁₀ ≠ 0) (hb₁₁ : b₁₁ ≠ 0)
    (k : ℤ) (g : diagonalHalfRowLayout k → F) (d r : ℤ) :
    b₀₀ * diagFn b₀₀ b₁₀ b₁₁ k g d (r + 1) + b₁₀ * diagFn b₀₀ b₁₀ b₁₁ k g (d + 1) r +
      b₁₁ * diagFn b₀₀ b₁₀ b₁₁ k g d r = 0 := by
  by_cases hd : 0 ≤ d
  · let n : ℕ := d.toNat
    have hdn : d = (n : ℤ) := by omega
    have hd1 : d + 1 = ((n + 1 : ℕ) : ℤ) := by omega
    rw [hd1, hdn, diagFn_natCast, diagFn_natCast, upperDiag]
    have hinv : b₁₀ * b₁₀⁻¹ = 1 := mul_inv_cancel₀ hb₁₀
    linear_combination -hinv *
      (b₀₀ * upperDiag b₀₀ b₁₀ b₁₁ k g n (r + 1) + b₁₁ * upperDiag b₀₀ b₁₀ b₁₁ k g n r)
  · let q : ℕ := (-1 - d).toNat
    have hdq : d = -((q + 1 : ℕ) : ℤ) := by omega
    have hd1 : d + 1 = -(q : ℤ) := by omega
    rw [hd1, hdq, diagFn_neg_natCast, diagFn_neg_natCast, lowerDiag]
    exact stepDiag_rec hb₀₀ hb₁₁ k _ (lowerDiag b₀₀ b₁₀ b₁₁ k g q) r

end Helpers

/-- For any three-term triangular overlay with nonzero coefficients `b₀₀, b₁₀, b₁₁` over a field
`F` and any integer row index `k`, the union `diagonalHalfRowLayout k` of the main diagonal
`{(i, i) | i ∈ ℤ}` and the strict left half-row `{(k, c) | c < k}` is an initial conditions
layout. -/
theorem isInitialLayout_diagonalHalfRowLayout {F : Type*} [Field F] {b₀₀ b₁₀ b₁₁ : F}
    (hb₀₀ : b₀₀ ≠ 0) (hb₁₀ : b₁₀ ≠ 0) (hb₁₁ : b₁₁ ≠ 0) (k : ℤ) :
    IsInitialLayout (triangularOverlay b₀₀ b₁₀ b₁₁) (diagonalHalfRowLayout k) := by
  rw [isInitialLayout_def]
  intro g
  refine ⟨fun p ↦ diagFn b₀₀ b₁₀ b₁₁ k g (p.2 - p.1) p.1, ⟨?_, ?_⟩, ?_⟩
  · ext ⟨r, c⟩
    rw [Pi.zero_apply, triangularOverlay_apply_array]
    have h1 : c - (r - 1) = c - r + 1 := by omega
    have h2 : c - 1 - (r - 1) = c - r := by omega
    have h3 : r - 1 + 1 = r := by omega
    have hrec := diagFn_rec hb₀₀ hb₁₀ hb₁₁ k g (c - r) (r - 1)
    rw [h3] at hrec
    simpa only [h1, h2] using hrec
  · rintro ⟨⟨r, c⟩, hp⟩
    dsimp only
    rcases (mem_diagonalHalfRowLayout_iff k r c).mp hp with rfl | ⟨hrk, hck⟩
    · have hsub : r - r = ((0 : ℕ) : ℤ) := by omega
      rw [hsub, diagFn_natCast, upperDiag]
    · subst r
      let q : ℕ := (k - 1 - c).toNat
      have hsub : c - k = -((q + 1 : ℕ) : ℤ) := by omega
      have hc : k - ((q + 1 : ℕ) : ℤ) = c := by omega
      rw [hsub, diagFn_neg_natCast, lowerDiag, stepDiag_at_k]
      exact congrArg g (Subtype.ext (Prod.ext rfl hc))
  · rintro A' ⟨hA', hA'g⟩
    have hD_rec : ∀ d r : ℤ,
        b₀₀ * A' (r + 1, r + 1 + d) + b₁₀ * A' (r, r + (d + 1)) + b₁₁ * A' (r, r + d) = 0 := by
      intro d r
      have h0 : (triangularOverlay b₀₀ b₁₀ b₁₁).apply A' (r + 1, r + 1 + d) = 0 := by
        rw [hA', Pi.zero_apply]
      rw [triangularOverlay_apply_array] at h0
      have hr : r + 1 - 1 = r := by omega
      have hc1 : r + 1 + d = r + (d + 1) := by omega
      have hc2 : r + (d + 1) - 1 = r + d := by omega
      rw [hr, hc1, hc2] at h0
      simpa only [hc1] using h0
    have hupper : ∀ n : ℕ,
        (fun r ↦ A' (r, r + n)) = upperDiag b₀₀ b₁₀ b₁₁ k g n := by
      intro n
      induction n with
      | zero =>
        ext r
        have hr0 : r + ((0 : ℕ) : ℤ) = r := by omega
        rw [hr0, upperDiag]
        exact hA'g ⟨(r, r), diagMem k r⟩
      | succ n ih =>
        ext r
        have hr := hD_rec n r
        have h1 : r + 1 + (n : ℤ) = (r + 1) + (n : ℤ) := by omega
        have h2 : r + ((n : ℤ) + 1) = r + ((n + 1 : ℕ) : ℤ) := by omega
        rw [h1, h2, congrFun ih (r + 1), congrFun ih r] at hr
        rw [upperDiag]
        have hinv : b₁₀⁻¹ * b₁₀ = 1 := inv_mul_cancel₀ hb₁₀
        linear_combination b₁₀⁻¹ * hr - hinv * A' (r, r + ((n + 1 : ℕ) : ℤ))
    have hlower : ∀ q : ℕ,
        (fun r ↦ A' (r, r + -(q : ℤ))) = lowerDiag b₀₀ b₁₀ b₁₁ k g q := by
      intro q
      induction q with
      | zero =>
        ext r
        have hr0 : r + -((0 : ℕ) : ℤ) = r := by omega
        rw [hr0, lowerDiag]
        exact hA'g ⟨(r, r), diagMem k r⟩
      | succ q ih =>
        rw [lowerDiag]
        refine stepDiag_unique hb₀₀ hb₁₁ k _ _ ?_ (fun r ↦ ?_)
        · have hksub : k + -((q + 1 : ℕ) : ℤ) = k - ((q + 1 : ℕ) : ℤ) := by omega
          rw [hksub]
          exact hA'g ⟨(k, k - ((q + 1 : ℕ) : ℤ)), halfRowMem k q⟩
        · have hr := hD_rec (-((q + 1 : ℕ) : ℤ)) r
          have h1 : -((q + 1 : ℕ) : ℤ) + 1 = -(q : ℤ) := by omega
          rw [h1, congrFun ih r] at hr
          exact hr
    ext ⟨r, c⟩
    dsimp only
    by_cases hd : 0 ≤ c - r
    · let n : ℕ := (c - r).toNat
      have hc : c = r + (n : ℤ) := by omega
      have hdn : c - r = (n : ℤ) := by omega
      rw [hdn, hc, diagFn_natCast]
      exact congrFun (hupper n) r
    · let q : ℕ := (r - c).toNat
      have hc : c = r + -(q : ℤ) := by omega
      have hdq : c - r = -(q : ℤ) := by omega
      rw [hdq, hc, diagFn_neg_natCast]
      exact congrFun (hlower q) r

/-- For any three-term triangular template `T = b₀₀ + b₁₀ Y + b₁₁ X Y` with nonzero coefficients
`b₀₀, b₁₀, b₁₁` over a field `F`, any integer row index `k`, and any initial-value assignment `g`
on `diagonalHalfRowLayout k`, there exists a unique bi-infinite array `A` annihilated by `T` whose
restriction to `diagonalHalfRowLayout k` agrees with `g`. -/
theorem existsUnique_isTemplateArray_diagonalHalfRowLayout {F : Type*} [Field F] {b₀₀ b₁₀ b₁₁ : F}
    (hb₀₀ : b₀₀ ≠ 0) (hb₁₀ : b₁₀ ≠ 0) (hb₁₁ : b₁₁ ≠ 0) (k : ℤ)
    (g : diagonalHalfRowLayout k → F) :
    ∃! A : BiArray F,
      IsTemplateArray (triangularTemplate b₀₀ b₁₀ b₁₁) A ∧
        ∀ p : diagonalHalfRowLayout k, A p.1 = g p := by
  have hlayout := isInitialLayout_diagonalHalfRowLayout hb₀₀ hb₁₀ hb₁₁ k
  rw [isInitialLayout_def] at hlayout
  simpa only [isTemplateArray_iff, triangularOverlay_def, Overlay.apply_ofTemplate] using hlayout g

/-- Over any field `F` and for any integer row index `k`, `diagonalHalfRowLayout k` is an initial
conditions layout for the overlay of the Pascal-triangle template `T = 1 - Y (1 + X)`. -/
theorem pascalOverlay_isInitialLayout_diagonalHalfRowLayout (F : Type*) [Field F] (k : ℤ) :
    IsInitialLayout (Overlay.ofTemplate (pascalTemplate F)) (diagonalHalfRowLayout k) := by
  rw [pascalTemplate_eq_triangularTemplate, ← triangularOverlay_def]
  exact isInitialLayout_diagonalHalfRowLayout one_ne_zero
    (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero) k

end Papers.arxiv_2011_10693

end
