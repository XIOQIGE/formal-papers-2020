module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jordan Broussard, "Templates, Arrays, and Overlays", arXiv:2011.10693 (v1),
https://arxiv.org/abs/2011.10693v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2011_10693.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Standard Initial Conditions Layout Theorem

This module formalizes Theorem 2 and Definition 6 (standard
initial conditions layout) of Broussard's *Templates, Arrays, and Overlays*
(`arXiv:2011.10693v1`).

Given an overlay `B : Overlay F` satisfying `IsOverlayBounds B m n u l s t`:
- `B` is supported in the rectangle `[0, m] × [0, n]` with nonzero entries in columns `0` and `n`;
- the top row (`i = m`) has nonzero entries spanning `[s, s + u]` (`B (m, s) ≠ 0`,
  `B (m, s + u) ≠ 0`, width `u + 1`);
- the bottom row (`i = 0`) has nonzero entries spanning `[t, t + l]` (`B (0, t) ≠ 0`,
  `B (0, t + l) ≠ 0`, width `l + 1`),

the standard initial conditions layout `standardLayout m u l a d` — consisting of `m` consecutive
rows (`0 ≤ r < m`), `u` consecutive columns extending upward (`r < 0`, `a ≤ c < a + u`), and `l`
consecutive columns extending downward (`m ≤ r`, `d ≤ c < d + l`) — satisfies
`IsInitialLayout B (standardLayout m u l a d)` for arbitrary horizontal offsets `a, d : ℤ`, and
similarly `IsInitialLayout B (standardLayoutAt r₀ m u l a d)` at any anchor row `r₀ : ℤ`.

## Main declarations

* `Papers.arxiv_2011_10693.existsUnique_row_solution`: existence and uniqueness for bi-infinite
  one-dimensional linear recurrences with nonzero endpoint coefficients on `[s, s + w]` from `w`
  consecutive initial entries `[a, a + w)`.
* `Papers.arxiv_2011_10693.isInitialLayout_standardLayout_of_zero`: `IsInitialLayout` for
  height-`1` (`m = 0`) overlays and arbitrary column offsets `a, d : ℤ`.
* `Papers.arxiv_2011_10693.isInitialLayout_standardLayout_of_pos`: `IsInitialLayout` for overlays
  of height `m + 1` (`1 ≤ m`) and arbitrary column offsets `a, d : ℤ`.
* `isInitialLayout_standardLayout`: unified statement of Theorem 2 for all `m, n ≥ 0` and
  arbitrary `a, d : ℤ`.
* `Papers.arxiv_2011_10693.isInitialLayout_standardLayoutAt`: vertical-shift form anchored at any
  row `r₀ : ℤ`.
* `Papers.arxiv_2011_10693.isInitialLayout_standardLayoutAt_of_support_bounds`: direct
  bounding-box and row-span formulation of Theorem 2 without auxiliary offset parameters.
* `Papers.arxiv_2011_10693.IsRectOverlay.isInitialLayout_standardLayout`: specialization to
  `(m + 1) × (n + 1)` rectangular overlays with four nonzero corners.
* `Papers.arxiv_2011_10693.workedOverlay_isInitialLayout_standardLayout`,
  `Papers.arxiv_2011_10693.workedOverlay_basisArray_origin_entries`,
  `Papers.arxiv_2011_10693.pascalOverlay_isInitialLayout_standardLayout`: concrete corollaries and
  inhabited grid evaluation for `T = XY + 3Y + 2X - I` and `T = I - Y(I + X)`.

## Source correspondence

* Theorem 2 (, `Templates_Arrays_and_Overlays.tex:633-966`) &
  Definition 6 (`Templates_Arrays_and_Overlays.tex:978-980`): `existsUnique_row_solution`,
  `isInitialLayout_standardLayout_of_zero`, `isInitialLayout_standardLayout_of_pos`,
  `isInitialLayout_standardLayout`, `isInitialLayout_standardLayoutAt`,
  `isInitialLayout_standardLayoutAt_of_support_bounds`,
  `IsRectOverlay.isInitialLayout_standardLayout`, `workedOverlay_isInitialLayout_standardLayout`,
  `workedOverlay_basisArray_origin_entries`, `pascalOverlay_isInitialLayout_standardLayout`.

## Formalization Notes

In the `m = 0`, `n ≠ 0` case (`Templates_Arrays_and_Overlays.tex:645-650`), the narrative takes `n`
pre-populated full columns (`a = d`); `isInitialLayout_standardLayout_of_zero` and
`isInitialLayout_standardLayout` hold more generally for arbitrary `a, d ∈ ℤ` because a height-`1`
overlay acts purely horizontally and decouples across rows (`r < 0` with `[a, a + n)` and `r ≥ 0`
with `[d, d + n)`). Minor typographical slips in intermediate proof lines (`a ∈ ℤ` for `s ∈ ℤ` at
line 662, `s + a - u - s` at line 905, omitted `∑_{j=s+1}^n` at line 910, and `s + u - 1 - j` at
line 935) do not affect the theorem statement.
-/

public section

namespace Papers.arxiv_2011_10693

section OneDimensionalPropagation

variable {F : Type*} [Field F]

private lemma sum_Icc_shift_eq_range (b g : ℤ → F) (s w : ℕ) (c : ℤ) :
    ∑ j ∈ Finset.Icc (s : ℤ) ((s + w : ℕ) : ℤ), b j * g (c - j) =
      ∑ d ∈ Finset.range (w + 1), b ((s + d : ℕ) : ℤ) * g (c - ((s + d : ℕ) : ℤ)) := by
  refine Finset.sum_nbij (fun j ↦ (j - s).toNat) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range]
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
    dsimp only at heq
    omega
  · intro d hd
    rw [Finset.mem_coe, Finset.mem_range] at hd
    refine ⟨((s + d : ℕ) : ℤ), Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
    dsimp only
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    have hcast : (((s + (j - s).toNat : ℕ) : ℤ)) = j := by omega
    rw [hcast]

private lemma row_solution_unique {b : ℤ → F} {s w : ℕ}
    (hbs : b (s : ℤ) ≠ 0) (hbend : b ((s + w : ℕ) : ℤ) ≠ 0)
    {rhs : ℤ → F} {a : ℤ} {g f : ℤ → F}
    (hinit : ∀ c : ℤ, a ≤ c → c < a + w → g c = f c)
    (hg_rec : ∀ c : ℤ, ∑ j ∈ Finset.Icc (s : ℤ) ((s + w : ℕ) : ℤ), b j * g (c - j) = rhs c)
    (hf_rec : ∀ c : ℤ, ∑ j ∈ Finset.Icc (s : ℤ) ((s + w : ℕ) : ℤ), b j * f (c - j) = rhs c) :
    g = f := by
  have hagree_right : ∀ k : ℕ, g (a + k) = f (a + k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk : k < w
      · exact hinit (a + k) (by omega) (by omega)
      · have hg := hg_rec (a + k + s)
        have hf := hf_rec (a + k + s)
        rw [sum_Icc_shift_eq_range, Finset.sum_range_succ'] at hg hf
        have h0 : a + k + s - ((s + 0 : ℕ) : ℤ) = a + k := by omega
        rw [h0, Nat.add_zero] at hg hf
        have htail :
            ∑ d ∈ Finset.range w,
                b ((s + (d + 1) : ℕ) : ℤ) * g (a + k + s - ((s + (d + 1) : ℕ) : ℤ)) =
              ∑ d ∈ Finset.range w,
                b ((s + (d + 1) : ℕ) : ℤ) * f (a + k + s - ((s + (d + 1) : ℕ) : ℤ)) := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          rw [Finset.mem_range] at hd
          have hidx : a + k + s - ((s + (d + 1) : ℕ) : ℤ) = a + ((k - (d + 1) : ℕ) : ℤ) := by
            omega
          rw [hidx, ih (k - (d + 1)) (by omega)]
        have heq : b (s : ℤ) * g (a + k) = b (s : ℤ) * f (a + k) := by
          linear_combination hg - hf - htail
        exact mul_left_cancel₀ hbs heq
  have hagree_left : ∀ k : ℕ, g (a - 1 - k) = f (a - 1 - k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hg := hg_rec (a - 1 - k + (s + w : ℕ))
      have hf := hf_rec (a - 1 - k + (s + w : ℕ))
      rw [sum_Icc_shift_eq_range, Finset.sum_range_succ] at hg hf
      have hlast : a - 1 - k + (s + w : ℕ) - ((s + w : ℕ) : ℤ) = a - 1 - k := by omega
      rw [hlast] at hg hf
      have hfront :
          ∑ d ∈ Finset.range w,
              b ((s + d : ℕ) : ℤ) * g (a - 1 - k + (s + w : ℕ) - ((s + d : ℕ) : ℤ)) =
            ∑ d ∈ Finset.range w,
              b ((s + d : ℕ) : ℤ) * f (a - 1 - k + (s + w : ℕ) - ((s + d : ℕ) : ℤ)) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [Finset.mem_range] at hd
        by_cases hkd : k + d < w
        · have hidx :
              a - 1 - k + (s + w : ℕ) - ((s + d : ℕ) : ℤ) =
                a + ((w - d - 1 - k : ℕ) : ℤ) := by omega
          rw [hidx, hagree_right]
        · have hidx :
              a - 1 - k + (s + w : ℕ) - ((s + d : ℕ) : ℤ) =
                a - 1 - ((k + d - w : ℕ) : ℤ) := by omega
          rw [hidx, ih (k + d - w) (by omega)]
      have heq : b ((s + w : ℕ) : ℤ) * g (a - 1 - k) = b ((s + w : ℕ) : ℤ) * f (a - 1 - k) := by
        linear_combination hg - hf - hfront
      exact mul_left_cancel₀ hbend heq
  ext c
  by_cases hc : a ≤ c
  · have hceq : c = a + ((c - a).toNat : ℤ) := by omega
    rw [hceq]
    exact hagree_right (c - a).toNat
  · have hceq : c = a - 1 - ((a - 1 - c).toNat : ℤ) := by omega
    rw [hceq]
    exact hagree_left (a - 1 - c).toNat

/-- Given coefficients `b : ℤ → F` with nonzero endpoints `b s ≠ 0` and `b (s + w) ≠ 0` and a
forcing sequence `rhs : ℤ → F`, any initial values `init` prescribed on the `w` consecutive indices
`[a, a + w)` extend to a unique bi-infinite sequence `f : ℤ → F` satisfying the linear recurrence
`∑ j ∈ Finset.Icc (s : ℤ) ((s + w : ℕ) : ℤ), b j * f (c - j) = rhs c` for all `c : ℤ`. -/
theorem existsUnique_row_solution (b : ℤ → F) (s w : ℕ)
    (hbs : b (s : ℤ) ≠ 0) (hbend : b ((s + w : ℕ) : ℤ) ≠ 0)
    (rhs : ℤ → F) (a : ℤ) (init : ℤ → F) :
    ∃! f : ℤ → F,
      (∀ c : ℤ, a ≤ c → c < a + w → f c = init c) ∧
      (∀ c : ℤ, ∑ j ∈ Finset.Icc (s : ℤ) ((s + w : ℕ) : ℤ), b j * f (c - j) = rhs c) := by
  let stepR : (k : ℕ) → ((m : ℕ) → m < k → F) → F := fun k rec ↦
    if hk : k < w then init (a + k)
    else
      -(b (s : ℤ))⁻¹ *
        ((∑ d ∈ (Finset.Icc 1 w).attach,
            b ((s + d.1 : ℕ) : ℤ) * rec (k - d.1) (by
              have hd : 1 ≤ d.1 ∧ d.1 ≤ w := Finset.mem_Icc.mp d.2
              omega)) - rhs (a + k + s))
  let R : ℕ → F := fun k₀ ↦ Nat.strongRecOn k₀ stepR
  have hR_lt : ∀ k < w, R k = init (a + k) := by
    intro k hk
    dsimp only [R]
    rw [Nat.strongRecOn_eq stepR k]
    simp [stepR, hk]
  have hR_ge : ∀ k, w ≤ k →
      R k = -(b (s : ℤ))⁻¹ *
        ((∑ d ∈ Finset.Icc 1 w, b ((s + d : ℕ) : ℤ) * R (k - d)) - rhs (a + k + s)) := by
    intro k hk
    have hnot : ¬ k < w := by omega
    dsimp only [R]
    rw [Nat.strongRecOn_eq stepR k]
    simp only [stepR, hnot, ↓reduceDIte]
    congr 2
    rw [← Finset.sum_attach (Finset.Icc 1 w)]
  let stepL : (k : ℕ) → ((m : ℕ) → m < k → F) → F := fun k rec ↦
    -(b ((s + w : ℕ) : ℤ))⁻¹ *
      ((∑ d ∈ (Finset.range w).attach,
          b ((s + d.1 : ℕ) : ℤ) *
            (if hd : k + d.1 < w then R (w - d.1 - 1 - k)
             else rec (k + d.1 - w) (by
               have hdw : d.1 < w := Finset.mem_range.mp d.2
               omega))) -
        rhs (a - 1 - k + (s + w : ℕ)))
  let L'' : ℕ → F := fun k₀ ↦ Nat.strongRecOn k₀ stepL
  have hL'' : ∀ k : ℕ,
      L'' k = -(b ((s + w : ℕ) : ℤ))⁻¹ *
        ((∑ d ∈ Finset.range w,
            b ((s + d : ℕ) : ℤ) *
              (if k + d < w then R (w - d - 1 - k) else L'' (k + d - w))) -
          rhs (a - 1 - k + (s + w : ℕ))) := by
    intro k
    dsimp only [L'']
    rw [Nat.strongRecOn_eq stepL k]
    dsimp only [stepL]
    congr 2
    rw [← Finset.sum_attach (Finset.range w)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    split_ifs <;> rfl
  let f : ℤ → F := fun c ↦
    if a ≤ c then R (c - a).toNat else L'' (a - 1 - c).toNat
  have hf_ge : ∀ k : ℕ, f (a + k) = R k := by
    intro k
    have h : a ≤ a + k := by omega
    simp only [f, h, ↓reduceIte]
    exact congrArg R (by omega)
  have hf_lt : ∀ k : ℕ, f (a - 1 - k) = L'' k := by
    intro k
    have h : ¬ a ≤ a - 1 - k := by omega
    simp only [f, h, ↓reduceIte]
    exact congrArg L'' (by omega)
  have hf_init : ∀ c : ℤ, a ≤ c → c < a + w → f c = init c := by
    intro c h1 h2
    have hk : (c - a).toNat < w := by omega
    simp only [f, h1, ↓reduceIte, hR_lt (c - a).toNat hk]
    exact congrArg init (by omega)
  have hf_rec : ∀ c : ℤ,
      ∑ j ∈ Finset.Icc (s : ℤ) ((s + w : ℕ) : ℤ), b j * f (c - j) = rhs c := by
    intro c
    rw [sum_Icc_shift_eq_range]
    by_cases hc : a + w ≤ c - s
    · set k : ℕ := (c - s - a).toNat
      have hkw : w ≤ k := by omega
      have hc_eq : c = a + k + s := by omega
      rw [hc_eq, Finset.sum_range_succ']
      have h0 : a + k + s - ((s + 0 : ℕ) : ℤ) = a + k := by omega
      rw [h0, hf_ge k, Nat.add_zero]
      have htail :
          ∑ d ∈ Finset.range w,
              b ((s + (d + 1) : ℕ) : ℤ) * f (a + k + s - ((s + (d + 1) : ℕ) : ℤ)) =
            ∑ d ∈ Finset.Icc 1 w, b ((s + d : ℕ) : ℤ) * R (k - d) := by
        refine Finset.sum_nbij (fun d ↦ d + 1) ?_ ?_ ?_ ?_
        · intro d hd; rw [Finset.mem_range] at hd; rw [Finset.mem_Icc]; omega
        · intro d₁ hd₁ d₂ hd₂ h; dsimp only at h; omega
        · intro d hd
          rw [Finset.mem_coe, Finset.mem_Icc] at hd
          refine ⟨d - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
          dsimp only
          omega
        · intro d hd
          rw [Finset.mem_range] at hd
          have hidx : a + k + s - ((s + (d + 1) : ℕ) : ℤ) = a + ((k - (d + 1) : ℕ) : ℤ) := by
            omega
          rw [hidx, hf_ge]
      rw [htail, hR_ge k hkw]
      field_simp [hbs]
      ring
    · set k : ℕ := (a - 1 - (c - (s + w : ℕ))).toNat
      have hc_eq : c = a - 1 - k + (s + w : ℕ) := by omega
      rw [hc_eq, Finset.sum_range_succ]
      have hlast : a - 1 - k + (s + w : ℕ) - ((s + w : ℕ) : ℤ) = a - 1 - k := by omega
      rw [hlast, hf_lt k]
      have hfront :
          ∑ d ∈ Finset.range w,
              b ((s + d : ℕ) : ℤ) * f (a - 1 - k + (s + w : ℕ) - ((s + d : ℕ) : ℤ)) =
            ∑ d ∈ Finset.range w,
              b ((s + d : ℕ) : ℤ) *
                (if k + d < w then R (w - d - 1 - k) else L'' (k + d - w)) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [Finset.mem_range] at hd
        congr 1
        split_ifs with hkd
        · have hidx :
              a - 1 - k + (s + w : ℕ) - ((s + d : ℕ) : ℤ) =
                a + ((w - d - 1 - k : ℕ) : ℤ) := by omega
          rw [hidx, hf_ge]
        · have hidx :
              a - 1 - k + (s + w : ℕ) - ((s + d : ℕ) : ℤ) =
                a - 1 - ((k + d - w : ℕ) : ℤ) := by omega
          rw [hidx, hf_lt]
      rw [hfront, hL'' k]
      field_simp [hbend]
      ring
  refine ⟨f, ⟨hf_init, hf_rec⟩, ?_⟩
  rintro g ⟨hg_init, hg_rec⟩
  exact row_solution_unique hbs hbend
    (fun c hc1 hc2 ↦ by rw [hg_init c hc1 hc2, hf_init c hc1 hc2]) hg_rec hf_rec

end OneDimensionalPropagation

section RowShift

private def rowShift {F : Type*} (δ : ℤ) (A : BiArray F) : BiArray F :=
  fun p ↦ A (p.1 + δ, p.2)

private lemma rowShift_add {F : Type*} (δ₁ δ₂ : ℤ) (A : BiArray F) :
    rowShift δ₁ (rowShift δ₂ A) = rowShift (δ₂ + δ₁) A := by
  ext ⟨r, c⟩
  dsimp only [rowShift]
  exact congrArg A (Prod.ext (by omega) rfl)

private lemma rowShift_zero {F : Type*} (A : BiArray F) : rowShift 0 A = A := by
  ext ⟨r, c⟩
  dsimp only [rowShift]
  exact congrArg A (Prod.ext (by omega) rfl)

end RowShift

section StandardLayoutTheorem

variable {F : Type*} [Field F]

private lemma overlay_apply_split_top {B : Overlay F} {m n u l s t : ℕ}
    (hB : IsOverlayBounds B m n u l s t) (hm : 1 ≤ m) (A : BiArray F) (r c : ℤ) :
    B.apply A (r, c) =
      (∑ j ∈ Finset.Icc (s : ℤ) ((s + u : ℕ) : ℤ), B ((m : ℤ), j) * A (r - m, c - j)) +
      (∑ i ∈ Finset.Icc (0 : ℤ) ((m - 1 : ℕ) : ℤ),
        ∑ j ∈ Finset.Icc (0 : ℤ) (n : ℤ), B (i, j) * A (r - i, c - j)) := by
  rw [B.apply_eq_double_sum A hB.support_subset]
  have hIcc : Finset.Icc (0 : ℤ) (m : ℤ) =
      insert (m : ℤ) (Finset.Icc (0 : ℤ) ((m - 1 : ℕ) : ℤ)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : (m : ℤ) ∉ Finset.Icc (0 : ℤ) ((m - 1 : ℕ) : ℤ) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hnotmem]
  congr 1
  symm
  refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hjS hj ↦ ?_)
  · rw [Finset.mem_Icc] at hj ⊢
    have hspan := hB.top_span_le
    omega
  · rw [Finset.mem_Icc] at hj
    have hor : j < (s : ℤ) ∨ ((s + u : ℕ) : ℤ) < j := by omega
    rw [hB.top_eq_zero_outside j hor, zero_mul]

private lemma overlay_apply_split_bot {B : Overlay F} {m n u l s t : ℕ}
    (hB : IsOverlayBounds B m n u l s t) (hm : 1 ≤ m) (A : BiArray F) (r c : ℤ) :
    B.apply A (r, c) =
      (∑ j ∈ Finset.Icc (t : ℤ) ((t + l : ℕ) : ℤ), B (0, j) * A (r, c - j)) +
      (∑ i ∈ Finset.Icc (1 : ℤ) (m : ℤ),
        ∑ j ∈ Finset.Icc (0 : ℤ) (n : ℤ), B (i, j) * A (r - i, c - j)) := by
  rw [B.apply_eq_double_sum A hB.support_subset]
  have hIcc : Finset.Icc (0 : ℤ) (m : ℤ) = insert (0 : ℤ) (Finset.Icc (1 : ℤ) (m : ℤ)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : (0 : ℤ) ∉ Finset.Icc (1 : ℤ) (m : ℤ) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hnotmem]
  congr 1
  simp only [sub_zero]
  symm
  refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hjS hj ↦ ?_)
  · rw [Finset.mem_Icc] at hj ⊢
    have hspan := hB.bot_span_le
    omega
  · rw [Finset.mem_Icc] at hj
    have hor : j < (t : ℤ) ∨ ((t + l : ℕ) : ℤ) < j := by omega
    rw [hB.bot_eq_zero_outside j hor, zero_mul]

/-- For an overlay `B` of height `1` (`m = 0`) and width `n + 1` satisfying
`IsOverlayBounds B 0 n u l s t`, the standard layout `standardLayout 0 u l a d` (giving `n`
consecutive upper half-columns `[a, a + n)` for `r < 0` and `n` consecutive lower half-columns
`[d, d + n)` for `0 ≤ r`) is an initial conditions layout for arbitrary `a, d : ℤ`. -/
theorem isInitialLayout_standardLayout_of_zero {B : Overlay F} {n u l s t : ℕ}
    (hB : IsOverlayBounds B 0 n u l s t) (a d : ℤ) :
    IsInitialLayout B (standardLayout 0 u l a d) := by
  obtain ⟨i0, hi0, h0ne⟩ := hB.exists_col_zero
  obtain ⟨in_, hin_, hnne⟩ := hB.exists_col_left
  have hi0_eq : i0 = 0 := by omega
  have hin_eq : in_ = 0 := by omega
  subst hi0_eq hin_eq
  have hs0 : s = 0 := by
    by_contra hne
    exact h0ne (hB.top_eq_zero_outside 0 (Or.inl (by omega)))
  have hsu : s + u = n := by
    by_contra hne
    have hlt : s + u < n := lt_of_le_of_ne hB.top_span_le hne
    exact hnne (hB.top_eq_zero_outside n (Or.inr (by omega)))
  have ht0 : t = 0 := by
    by_contra hne
    exact h0ne (hB.bot_eq_zero_outside 0 (Or.inl (by omega)))
  have htl : t + l = n := by
    by_contra hne
    have hlt : t + l < n := lt_of_le_of_ne hB.bot_span_le hne
    exact hnne (hB.bot_eq_zero_outside n (Or.inr (by omega)))
  have hu : n = u := by omega
  have hl : u = l := by omega
  subst hs0 ht0 hu hl
  have hrec_iff : ∀ A : BiArray F, B.apply A = 0 ↔
      ∀ r c : ℤ, ∑ j ∈ Finset.Icc (0 : ℤ) (n : ℤ), B (0, j) * A (r, c - j) = 0 := by
    intro A
    rw [funext_iff]
    simp only [Prod.forall, Pi.zero_apply]
    refine forall₂_congr fun r c ↦ ?_
    rw [B.apply_eq_double_sum A hB.support_subset]
    simp only [Nat.cast_zero, Finset.Icc_self, Finset.sum_singleton, sub_zero]
  rw [isInitialLayout_def]
  intro g
  let rowOffset (r : ℤ) : ℤ := if r < 0 then a else d
  have hmem : ∀ r c : ℤ,
      (r, c) ∈ standardLayout 0 n n a d ↔ rowOffset r ≤ c ∧ c < rowOffset r + n := by
    intro r c
    rw [mem_standardLayout_iff]
    dsimp only [rowOffset]
    split_ifs with hr <;> omega
  have hrow : ∀ r : ℤ, ∃! f : ℤ → F,
      (∀ (c : ℤ) (h1 : rowOffset r ≤ c) (h2 : c < rowOffset r + n),
        f c = g ⟨(r, c), (hmem r c).mpr ⟨h1, h2⟩⟩) ∧
      (∀ c : ℤ, ∑ j ∈ Finset.Icc (0 : ℤ) (n : ℤ), B (0, j) * f (c - j) = 0) := by
    intro r
    have hsol := existsUnique_row_solution (fun j ↦ B (0, j)) 0 n
      (by simpa using hB.top_right_ne_zero)
      (by simpa using hB.top_left_ne_zero)
      (fun c ↦ 0) (rowOffset r)
      (fun c ↦ if hc : rowOffset r ≤ c ∧ c < rowOffset r + n then
        g ⟨(r, c), (hmem r c).mpr hc⟩ else 0)
    obtain ⟨f, ⟨hf_init, hf_rec⟩, huniq⟩ := hsol
    refine ⟨f, ⟨fun c h1 h2 ↦ ?_, fun c ↦ by simpa using hf_rec c⟩, ?_⟩
    · simpa [h1, h2] using hf_init c h1 h2
    · rintro f' ⟨hf'_init, hf'_rec⟩
      refine huniq f' ⟨fun c h1 h2 ↦ ?_, fun c ↦ by simpa using hf'_rec c⟩
      simpa [h1, h2] using hf'_init c h1 h2
  choose rowSol hrowSol hrowUniq using hrow
  refine ⟨fun p ↦ rowSol p.1 p.2, ⟨?_, ?_⟩, ?_⟩
  · rw [hrec_iff]
    intro r c
    exact (hrowSol r).2 c
  · rintro ⟨⟨r, c⟩, hp⟩
    have hpc : rowOffset r ≤ c ∧ c < rowOffset r + n := (hmem r c).mp hp
    exact (hrowSol r).1 c hpc.1 hpc.2
  · rintro A' ⟨hA', hA'g⟩
    rw [hrec_iff] at hA'
    ext ⟨r, c⟩
    have hrow_eq : (fun c' ↦ A' (r, c')) = rowSol r :=
      hrowUniq r (fun c' ↦ A' (r, c'))
        ⟨fun c' h1 h2 ↦ hA'g ⟨(r, c'), (hmem r c').mpr ⟨h1, h2⟩⟩, fun c' ↦ hA' r c'⟩
    exact congrFun hrow_eq c

private noncomputable def solveNextUp {B : Overlay F} {m n u l s t : ℕ}
    (hB : IsOverlayBounds B m n u l s t) (a : ℤ)
    (prevRows : ℕ → ℤ → F) (initRow : ℤ → F) : ℤ → F :=
  (existsUnique_row_solution (fun j ↦ B ((m : ℤ), j)) s u
    hB.top_right_ne_zero hB.top_left_ne_zero
    (fun c ↦ -∑ i ∈ Finset.Icc (0 : ℤ) ((m - 1 : ℕ) : ℤ),
      ∑ j ∈ Finset.Icc (0 : ℤ) (n : ℤ), B (i, j) * prevRows (m - 1 - i.toNat) (c - j))
    a initRow).choose

private lemma solveNextUp_spec {B : Overlay F} {m n u l s t : ℕ}
    (hB : IsOverlayBounds B m n u l s t) (a : ℤ)
    (prevRows : ℕ → ℤ → F) (initRow : ℤ → F) :
    (∀ c : ℤ, a ≤ c → c < a + u → solveNextUp hB a prevRows initRow c = initRow c) ∧
    (∀ c : ℤ,
      (∑ j ∈ Finset.Icc (s : ℤ) ((s + u : ℕ) : ℤ),
          B ((m : ℤ), j) * solveNextUp hB a prevRows initRow (c - j)) +
      (∑ i ∈ Finset.Icc (0 : ℤ) ((m - 1 : ℕ) : ℤ),
        ∑ j ∈ Finset.Icc (0 : ℤ) (n : ℤ),
          B (i, j) * prevRows (m - 1 - i.toNat) (c - j)) = 0) := by
  have h := (existsUnique_row_solution (fun j ↦ B ((m : ℤ), j)) s u
    hB.top_right_ne_zero hB.top_left_ne_zero
    (fun c ↦ -∑ i ∈ Finset.Icc (0 : ℤ) ((m - 1 : ℕ) : ℤ),
      ∑ j ∈ Finset.Icc (0 : ℤ) (n : ℤ), B (i, j) * prevRows (m - 1 - i.toNat) (c - j))
    a initRow).choose_spec.1
  exact ⟨h.1, fun c ↦ by dsimp only [solveNextUp]; rw [h.2 c, neg_add_cancel]⟩

private noncomputable def solveNextDown {B : Overlay F} {m n u l s t : ℕ}
    (hB : IsOverlayBounds B m n u l s t) (d : ℤ)
    (prevRows : ℕ → ℤ → F) (initRow : ℤ → F) : ℤ → F :=
  (existsUnique_row_solution (fun j ↦ B (0, j)) t l
    hB.bot_right_ne_zero hB.bot_left_ne_zero
    (fun c ↦ -∑ i ∈ Finset.Icc (1 : ℤ) (m : ℤ),
      ∑ j ∈ Finset.Icc (0 : ℤ) (n : ℤ), B (i, j) * prevRows (i.toNat - 1) (c - j))
    d initRow).choose

private lemma solveNextDown_spec {B : Overlay F} {m n u l s t : ℕ}
    (hB : IsOverlayBounds B m n u l s t) (d : ℤ)
    (prevRows : ℕ → ℤ → F) (initRow : ℤ → F) :
    (∀ c : ℤ, d ≤ c → c < d + l → solveNextDown hB d prevRows initRow c = initRow c) ∧
    (∀ c : ℤ,
      (∑ j ∈ Finset.Icc (t : ℤ) ((t + l : ℕ) : ℤ),
          B (0, j) * solveNextDown hB d prevRows initRow (c - j)) +
      (∑ i ∈ Finset.Icc (1 : ℤ) (m : ℤ),
        ∑ j ∈ Finset.Icc (0 : ℤ) (n : ℤ),
          B (i, j) * prevRows (i.toNat - 1) (c - j)) = 0) := by
  have h := (existsUnique_row_solution (fun j ↦ B (0, j)) t l
    hB.bot_right_ne_zero hB.bot_left_ne_zero
    (fun c ↦ -∑ i ∈ Finset.Icc (1 : ℤ) (m : ℤ),
      ∑ j ∈ Finset.Icc (0 : ℤ) (n : ℤ), B (i, j) * prevRows (i.toNat - 1) (c - j))
    d initRow).choose_spec.1
  exact ⟨h.1, fun c ↦ by dsimp only [solveNextDown]; rw [h.2 c, neg_add_cancel]⟩

private lemma exists_standardLayout_of_pos {B : Overlay F} {m n u l s t : ℕ}
    (hB : IsOverlayBounds B m n u l s t) (hm : 1 ≤ m) (a d : ℤ)
    (g : standardLayout m u l a d → F) :
    ∃ A : BiArray F, B.apply A = 0 ∧ ∀ p : standardLayout m u l a d, A p.1 = g p := by
  let midRow (k : ℕ) (c : ℤ) : F :=
    if hk : k < m then
      g ⟨(k, c), (mem_standardLayout_iff m u l a d k c).mpr (Or.inl ⟨by omega, by omega⟩)⟩
    else 0
  let stepUp : (k : ℕ) → ((q : ℕ) → q < k → ℤ → F) → ℤ → F := fun k rec ↦
    solveNextUp hB a
      (fun q c ↦ if hq : q < k then rec (k - 1 - q) (by omega) c else midRow (q - k) c)
      (fun c ↦ if hc : a ≤ c ∧ c < a + u then
        g ⟨(-1 - (k : ℤ), c), (mem_standardLayout_iff m u l a d (-1 - (k : ℤ)) c).mpr
          (Or.inr (Or.inl ⟨by omega, hc.1, hc.2⟩))⟩ else 0)
  let upRow : ℕ → ℤ → F := fun k₀ ↦ Nat.strongRecOn k₀ stepUp
  have hupRow_eq : ∀ k : ℕ,
      upRow k = solveNextUp hB a
        (fun q c ↦ if q < k then upRow (k - 1 - q) c else midRow (q - k) c)
        (fun c ↦ if hc : a ≤ c ∧ c < a + u then
          g ⟨(-1 - (k : ℤ), c), (mem_standardLayout_iff m u l a d (-1 - (k : ℤ)) c).mpr
            (Or.inr (Or.inl ⟨by omega, hc.1, hc.2⟩))⟩ else 0) :=
    fun k ↦ Nat.strongRecOn_eq stepUp k
  let stepDown : (k : ℕ) → ((q : ℕ) → q < k → ℤ → F) → ℤ → F := fun k rec ↦
    solveNextDown hB d
      (fun q c ↦ if hq : q < k then rec (k - 1 - q) (by omega) c else midRow (m + k - q - 1) c)
      (fun c ↦ if hc : d ≤ c ∧ c < d + l then
        g ⟨((m : ℤ) + k, c), (mem_standardLayout_iff m u l a d ((m : ℤ) + k) c).mpr
          (Or.inr (Or.inr ⟨by omega, hc.1, hc.2⟩))⟩ else 0)
  let downRow : ℕ → ℤ → F := fun k₀ ↦ Nat.strongRecOn k₀ stepDown
  have hdownRow_eq : ∀ k : ℕ,
      downRow k = solveNextDown hB d
        (fun q c ↦ if q < k then downRow (k - 1 - q) c else midRow (m + k - q - 1) c)
        (fun c ↦ if hc : d ≤ c ∧ c < d + l then
          g ⟨((m : ℤ) + k, c), (mem_standardLayout_iff m u l a d ((m : ℤ) + k) c).mpr
            (Or.inr (Or.inr ⟨by omega, hc.1, hc.2⟩))⟩ else 0) :=
    fun k ↦ Nat.strongRecOn_eq stepDown k
  let A : BiArray F := fun p ↦
    if p.1 < 0 then upRow (-1 - p.1).toNat p.2
    else if p.1 < m then midRow p.1.toNat p.2
    else downRow (p.1 - m).toNat p.2
  have hA_up : ∀ k : ℕ, ∀ c : ℤ, A (-1 - (k : ℤ), c) = upRow k c := by
    intro k c
    have h1 : (-1 - (k : ℤ)) < 0 := by omega
    simp only [A, h1, ↓reduceIte]
    exact congrFun (congrArg upRow (by omega)) c
  have hA_mid : ∀ k : ℕ, k < m → ∀ c : ℤ, A ((k : ℤ), c) = midRow k c := by
    intro k hk c
    have h1 : ¬ ((k : ℤ) < 0) := by omega
    have h2 : (k : ℤ) < (m : ℤ) := by omega
    simp only [A, h1, h2, ↓reduceIte, Int.toNat_natCast]
  have hA_down : ∀ k : ℕ, ∀ c : ℤ, A ((m : ℤ) + k, c) = downRow k c := by
    intro k c
    have h1 : ¬ ((m : ℤ) + k < 0) := by omega
    have h2 : ¬ ((m : ℤ) + k < (m : ℤ)) := by omega
    simp only [A, h1, h2, ↓reduceIte]
    exact congrFun (congrArg downRow (by omega)) c
  refine ⟨A, ?_, ?_⟩
  · ext ⟨r, c⟩
    simp only [Pi.zero_apply]
    by_cases hr : r < (m : ℤ)
    · rw [overlay_apply_split_top hB hm A r c]
      set k : ℕ := (m - 1 - r).toNat
      have hrm_eq : r - (m : ℤ) = -1 - (k : ℤ) := by omega
      have htop_eq :
          ∑ j ∈ Finset.Icc (s : ℤ) ((s + u : ℕ) : ℤ), B ((m : ℤ), j) * A (r - m, c - j) =
            ∑ j ∈ Finset.Icc (s : ℤ) ((s + u : ℕ) : ℤ), B ((m : ℤ), j) * upRow k (c - j) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hrm_eq, hA_up]
      have hbot_eq :
          ∑ i ∈ Finset.Icc (0 : ℤ) ((m - 1 : ℕ) : ℤ),
              ∑ j ∈ Finset.Icc (0 : ℤ) (n : ℤ), B (i, j) * A (r - i, c - j) =
            ∑ i ∈ Finset.Icc (0 : ℤ) ((m - 1 : ℕ) : ℤ),
              ∑ j ∈ Finset.Icc (0 : ℤ) (n : ℤ),
                B (i, j) *
                  (if m - 1 - i.toNat < k then upRow (k - 1 - (m - 1 - i.toNat)) (c - j)
                   else midRow (m - 1 - i.toNat - k) (c - j)) := by
        refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hi
        congr 1
        split_ifs with hq
        · have hrow_eq : r - i = -1 - ((k - 1 - (m - 1 - i.toNat) : ℕ) : ℤ) := by omega
          rw [hrow_eq, hA_up]
        · have hrow_eq : r - i = ((m - 1 - i.toNat - k : ℕ) : ℤ) := by omega
          rw [hrow_eq, hA_mid (m - 1 - i.toNat - k) (by omega)]
      rw [htop_eq, hbot_eq, hupRow_eq k]
      exact (solveNextUp_spec hB a _ _).2 c
    · rw [overlay_apply_split_bot hB hm A r c]
      set k : ℕ := (r - m).toNat
      have hr_eq : r = (m : ℤ) + k := by omega
      have hbot_eq :
          ∑ j ∈ Finset.Icc (t : ℤ) ((t + l : ℕ) : ℤ), B (0, j) * A (r, c - j) =
            ∑ j ∈ Finset.Icc (t : ℤ) ((t + l : ℕ) : ℤ), B (0, j) * downRow k (c - j) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hr_eq, hA_down]
      have htop_eq :
          ∑ i ∈ Finset.Icc (1 : ℤ) (m : ℤ),
              ∑ j ∈ Finset.Icc (0 : ℤ) (n : ℤ), B (i, j) * A (r - i, c - j) =
            ∑ i ∈ Finset.Icc (1 : ℤ) (m : ℤ),
              ∑ j ∈ Finset.Icc (0 : ℤ) (n : ℤ),
                B (i, j) *
                  (if i.toNat - 1 < k then downRow (k - 1 - (i.toNat - 1)) (c - j)
                   else midRow (m + k - (i.toNat - 1) - 1) (c - j)) := by
        refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hi
        congr 1
        split_ifs with hq
        · have hrow_eq : r - i = (m : ℤ) + ((k - 1 - (i.toNat - 1) : ℕ) : ℤ) := by omega
          rw [hrow_eq, hA_down]
        · have hrow_eq : r - i = ((m + k - (i.toNat - 1) - 1 : ℕ) : ℤ) := by omega
          rw [hrow_eq, hA_mid (m + k - (i.toNat - 1) - 1) (by omega)]
      rw [hbot_eq, htop_eq, hdownRow_eq k]
      exact (solveNextDown_spec hB d _ _).2 c
  · rintro ⟨⟨r, c⟩, hp⟩
    dsimp only
    rcases (mem_standardLayout_iff m u l a d r c).mp hp with
      ⟨hr0, hrm⟩ | ⟨hrneg, hc1, hc2⟩ | ⟨hrm, hc1, hc2⟩
    · lift r to ℕ using hr0
      have hrlt : r < m := by omega
      rw [hA_mid r hrlt c]
      simp [midRow, hrlt]
    · set k : ℕ := (-1 - r).toNat
      have hr_eq : r = -1 - (k : ℤ) := by omega
      have hspec := (solveNextUp_spec hB a
        (fun q c ↦ if q < k then upRow (k - 1 - q) c else midRow (q - k) c)
        (fun c ↦ if hc : a ≤ c ∧ c < a + u then
          g ⟨(-1 - (k : ℤ), c), (mem_standardLayout_iff m u l a d (-1 - (k : ℤ)) c).mpr
            (Or.inr (Or.inl ⟨by omega, hc.1, hc.2⟩))⟩ else 0)).1 c hc1 hc2
      calc
        A (r, c) = A (-1 - (k : ℤ), c) := congrArg (fun r' ↦ A (r', c)) hr_eq
        _ = upRow k c := hA_up k c
        _ = g ⟨(-1 - (k : ℤ), c), (mem_standardLayout_iff m u l a d (-1 - (k : ℤ)) c).mpr
              (Or.inr (Or.inl ⟨by omega, hc1, hc2⟩))⟩ := by
            rw [hupRow_eq k, hspec, dite_eq_left ⟨hc1, hc2⟩]
        _ = g ⟨(r, c), hp⟩ := congrArg g (Subtype.ext (Prod.ext hr_eq.symm rfl))
    · set k : ℕ := (r - m).toNat
      have hr_eq : r = (m : ℤ) + k := by omega
      have hspec := (solveNextDown_spec hB d
        (fun q c ↦ if q < k then downRow (k - 1 - q) c else midRow (m + k - q - 1) c)
        (fun c ↦ if hc : d ≤ c ∧ c < d + l then
          g ⟨((m : ℤ) + k, c), (mem_standardLayout_iff m u l a d ((m : ℤ) + k) c).mpr
            (Or.inr (Or.inr ⟨by omega, hc.1, hc.2⟩))⟩ else 0)).1 c hc1 hc2
      calc
        A (r, c) = A ((m : ℤ) + k, c) := congrArg (fun r' ↦ A (r', c)) hr_eq
        _ = downRow k c := hA_down k c
        _ = g ⟨((m : ℤ) + k, c), (mem_standardLayout_iff m u l a d ((m : ℤ) + k) c).mpr
              (Or.inr (Or.inr ⟨by omega, hc1, hc2⟩))⟩ := by
            rw [hdownRow_eq k, hspec, dite_eq_left ⟨hc1, hc2⟩]
        _ = g ⟨(r, c), hp⟩ := congrArg g (Subtype.ext (Prod.ext hr_eq.symm rfl))

private lemma unique_standardLayout_of_pos {B : Overlay F} {m n u l s t : ℕ}
    (hB : IsOverlayBounds B m n u l s t) (hm : 1 ≤ m) (a d : ℤ)
    {A' A : BiArray F} (hA'_annih : B.apply A' = 0) (hA_annih : B.apply A = 0)
    (hinit : ∀ p : standardLayout m u l a d, A' p.1 = A p.1) : A' = A := by
  have hmid : ∀ r : ℤ, 0 ≤ r → r < (m : ℤ) → ∀ c : ℤ, A' (r, c) = A (r, c) := by
    intro r hr0 hrm c
    exact hinit ⟨(r, c), (mem_standardLayout_iff m u l a d r c).mpr (Or.inl ⟨hr0, hrm⟩)⟩
  have hup : ∀ k : ℕ, ∀ c : ℤ, A' (-1 - (k : ℤ), c) = A (-1 - (k : ℤ), c) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      let rhs : ℤ → F := fun c ↦
        -∑ i ∈ Finset.Icc (0 : ℤ) ((m - 1 : ℕ) : ℤ),
          ∑ j ∈ Finset.Icc (0 : ℤ) (n : ℤ), B (i, j) * A ((m : ℤ) - 1 - k - i, c - j)
      have hprev : ∀ i ∈ Finset.Icc (0 : ℤ) ((m - 1 : ℕ) : ℤ), ∀ c' : ℤ,
          A' ((m : ℤ) - 1 - k - i, c') = A ((m : ℤ) - 1 - k - i, c') := by
        intro i hi c'
        rw [Finset.mem_Icc] at hi
        by_cases hneg : (m : ℤ) - 1 - k - i < 0
        · set k' : ℕ := (-1 - ((m : ℤ) - 1 - k - i)).toNat
          have hkeq : (m : ℤ) - 1 - k - i = -1 - (k' : ℤ) := by omega
          rw [hkeq]
          exact ih k' (by omega) c'
        · exact hmid ((m : ℤ) - 1 - k - i) (by omega) (by omega) c'
      have h1 : ∀ c : ℤ,
          ∑ j ∈ Finset.Icc (s : ℤ) ((s + u : ℕ) : ℤ),
            B ((m : ℤ), j) * A' (-1 - (k : ℤ), c - j) = rhs c := by
        intro c
        have heq := congrFun hA'_annih ((m : ℤ) - 1 - k, c)
        simp only [Pi.zero_apply] at heq
        rw [overlay_apply_split_top hB hm A' ((m : ℤ) - 1 - k) c] at heq
        have hrow_sub : (m : ℤ) - 1 - k - m = -1 - (k : ℤ) := by ring
        simp only [hrow_sub] at heq
        have hsum_eq :
            ∑ i ∈ Finset.Icc (0 : ℤ) ((m - 1 : ℕ) : ℤ),
                ∑ j ∈ Finset.Icc (0 : ℤ) (n : ℤ),
                  B (i, j) * A' ((m : ℤ) - 1 - k - i, c - j) = -rhs c := by
          simp only [rhs, neg_neg]
          exact Finset.sum_congr rfl fun i hi ↦
            Finset.sum_congr rfl fun j hj ↦ by rw [hprev i hi]
        rw [hsum_eq] at heq
        linear_combination heq
      have h2 : ∀ c : ℤ,
          ∑ j ∈ Finset.Icc (s : ℤ) ((s + u : ℕ) : ℤ),
            B ((m : ℤ), j) * A (-1 - (k : ℤ), c - j) = rhs c := by
        intro c
        have heq := congrFun hA_annih ((m : ℤ) - 1 - k, c)
        simp only [Pi.zero_apply] at heq
        rw [overlay_apply_split_top hB hm A ((m : ℤ) - 1 - k) c] at heq
        have hrow_sub : (m : ℤ) - 1 - k - m = -1 - (k : ℤ) := by ring
        simp only [hrow_sub] at heq
        have hsum_eq :
            ∑ i ∈ Finset.Icc (0 : ℤ) ((m - 1 : ℕ) : ℤ),
                ∑ j ∈ Finset.Icc (0 : ℤ) (n : ℤ),
                  B (i, j) * A ((m : ℤ) - 1 - k - i, c - j) = -rhs c := by
          simp [rhs]
        rw [hsum_eq] at heq
        linear_combination heq
      have hrow_eq := row_solution_unique hB.top_right_ne_zero hB.top_left_ne_zero
        (a := a) (g := fun c ↦ A' (-1 - (k : ℤ), c)) (f := fun c ↦ A (-1 - (k : ℤ), c))
        (fun c hc1 hc2 ↦ hinit ⟨(-1 - (k : ℤ), c),
          (mem_standardLayout_iff m u l a d (-1 - (k : ℤ)) c).mpr
            (Or.inr (Or.inl ⟨by omega, hc1, hc2⟩))⟩)
        h1 h2
      exact fun c ↦ congrFun hrow_eq c
  have hdown : ∀ k : ℕ, ∀ c : ℤ, A' ((m : ℤ) + k, c) = A ((m : ℤ) + k, c) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      let rhs : ℤ → F := fun c ↦
        -∑ i ∈ Finset.Icc (1 : ℤ) (m : ℤ),
          ∑ j ∈ Finset.Icc (0 : ℤ) (n : ℤ), B (i, j) * A ((m : ℤ) + k - i, c - j)
      have hprev : ∀ i ∈ Finset.Icc (1 : ℤ) (m : ℤ), ∀ c' : ℤ,
          A' ((m : ℤ) + k - i, c') = A ((m : ℤ) + k - i, c') := by
        intro i hi c'
        rw [Finset.mem_Icc] at hi
        by_cases hge : (m : ℤ) ≤ (m : ℤ) + k - i
        · set k' : ℕ := ((m : ℤ) + k - i - m).toNat
          have hkeq : (m : ℤ) + k - i = (m : ℤ) + k' := by omega
          rw [hkeq]
          exact ih k' (by omega) c'
        · exact hmid ((m : ℤ) + k - i) (by omega) (by omega) c'
      have h1 : ∀ c : ℤ,
          ∑ j ∈ Finset.Icc (t : ℤ) ((t + l : ℕ) : ℤ),
            B (0, j) * A' ((m : ℤ) + k, c - j) = rhs c := by
        intro c
        have heq := congrFun hA'_annih ((m : ℤ) + k, c)
        simp only [Pi.zero_apply] at heq
        rw [overlay_apply_split_bot hB hm A' ((m : ℤ) + k) c] at heq
        have hsum_eq :
            ∑ i ∈ Finset.Icc (1 : ℤ) (m : ℤ),
                ∑ j ∈ Finset.Icc (0 : ℤ) (n : ℤ),
                  B (i, j) * A' ((m : ℤ) + k - i, c - j) = -rhs c := by
          simp only [rhs, neg_neg]
          exact Finset.sum_congr rfl fun i hi ↦
            Finset.sum_congr rfl fun j hj ↦ by rw [hprev i hi]
        rw [hsum_eq] at heq
        linear_combination heq
      have h2 : ∀ c : ℤ,
          ∑ j ∈ Finset.Icc (t : ℤ) ((t + l : ℕ) : ℤ),
            B (0, j) * A ((m : ℤ) + k, c - j) = rhs c := by
        intro c
        have heq := congrFun hA_annih ((m : ℤ) + k, c)
        simp only [Pi.zero_apply] at heq
        rw [overlay_apply_split_bot hB hm A ((m : ℤ) + k) c] at heq
        have hsum_eq :
            ∑ i ∈ Finset.Icc (1 : ℤ) (m : ℤ),
                ∑ j ∈ Finset.Icc (0 : ℤ) (n : ℤ),
                  B (i, j) * A ((m : ℤ) + k - i, c - j) = -rhs c := by
          simp [rhs]
        rw [hsum_eq] at heq
        linear_combination heq
      have hrow_eq := row_solution_unique hB.bot_right_ne_zero hB.bot_left_ne_zero
        (a := d) (g := fun c ↦ A' ((m : ℤ) + k, c)) (f := fun c ↦ A ((m : ℤ) + k, c))
        (fun c hc1 hc2 ↦ hinit ⟨((m : ℤ) + k, c),
          (mem_standardLayout_iff m u l a d ((m : ℤ) + k) c).mpr
            (Or.inr (Or.inr ⟨by omega, hc1, hc2⟩))⟩)
        h1 h2
      exact fun c ↦ congrFun hrow_eq c
  ext ⟨r, c⟩
  by_cases hr1 : r < 0
  · set k : ℕ := (-1 - r).toNat
    have hreq : r = -1 - (k : ℤ) := by omega
    rw [hreq]
    exact hup k c
  · by_cases hr2 : r < (m : ℤ)
    · exact hmid r (by omega) hr2 c
    · set k : ℕ := (r - m).toNat
      have hreq : r = (m : ℤ) + k := by omega
      rw [hreq]
      exact hdown k c

/-- For an overlay `B` of height `m + 1` (`1 ≤ m`), width `n + 1`, top-row width `u + 1`, and
bottom-row width `l + 1`, the standard layout consisting of `m` consecutive rows together with `u`
consecutive columns above and `l` consecutive columns below is an initial conditions layout. -/
theorem isInitialLayout_standardLayout_of_pos {B : Overlay F} {m n u l s t : ℕ}
    (hB : IsOverlayBounds B m n u l s t) (hm : 1 ≤ m) (a d : ℤ) :
    IsInitialLayout B (standardLayout m u l a d) := by
  rw [isInitialLayout_def]
  intro g
  obtain ⟨A, hA_annih, hA_init⟩ := exists_standardLayout_of_pos hB hm a d g
  refine ⟨A, ⟨hA_annih, hA_init⟩, fun A' ⟨hA'_annih, hA'_init⟩ ↦ ?_⟩
  exact unique_standardLayout_of_pos hB hm a d hA'_annih hA_annih
    fun p ↦ by rw [hA'_init p, hA_init p]

/-- For any overlay `B` satisfying `IsOverlayBounds B m n u l s t` and any horizontal column
offsets `a, d : ℤ`, the standard layout `standardLayout m u l a d` (`m` consecutive rows `0 ≤ r < m`
with `u` columns `[a, a + u)` above and `l` columns `[d, d + l)` below) is an initial conditions
layout. -/
theorem isInitialLayout_standardLayout {B : Overlay F} {m n u l s t : ℕ}
    (hB : IsOverlayBounds B m n u l s t) (a d : ℤ) :
    IsInitialLayout B (standardLayout m u l a d) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact isInitialLayout_standardLayout_of_zero hB a d
  · exact isInitialLayout_standardLayout_of_pos hB hm a d

private lemma apply_rowShift (B : Overlay F) (δ : ℤ) (A : BiArray F) :
    B.apply (rowShift δ A) = rowShift δ (B.apply A) := by
  ext ⟨r, c⟩
  dsimp only [rowShift]
  rw [Overlay.apply_def, Overlay.apply_def]
  exact Finset.sum_congr rfl fun q hq ↦
    congrArg (fun v ↦ B q * v) (congrArg A (Prod.ext (by omega) rfl))

private lemma apply_rowShift_eq_zero_iff (B : Overlay F) (δ : ℤ) (A : BiArray F) :
    B.apply (rowShift δ A) = 0 ↔ B.apply A = 0 := by
  constructor
  · intro h
    have h' : rowShift (-δ) (B.apply (rowShift δ A)) = rowShift (-δ) 0 := congrArg (rowShift (-δ)) h
    rw [apply_rowShift, rowShift_add, add_neg_cancel, rowShift_zero] at h'
    exact h'
  · intro h
    rw [apply_rowShift, h]
    rfl

/-- For any overlay `B` satisfying `IsOverlayBounds B m n u l s t`, any anchor row `r₀ : ℤ`, and
any horizontal column offsets `a, d : ℤ`, the vertically shifted standard layout
`standardLayoutAt r₀ m u l a d` (`m` consecutive rows `r₀ ≤ r < r₀ + m` with `u` columns
`[a, a + u)` above and `l` columns `[d, d + l)` below) is an initial conditions layout. -/
theorem isInitialLayout_standardLayoutAt {B : Overlay F} {m n u l s t : ℕ}
    (hB : IsOverlayBounds B m n u l s t) (r₀ a d : ℤ) :
    IsInitialLayout B (standardLayoutAt r₀ m u l a d) := by
  have hmem_shift : ∀ r c : ℤ,
      (r, c) ∈ standardLayout m u l a d ↔ (r + r₀, c) ∈ standardLayoutAt r₀ m u l a d := by
    intro r c
    rw [mem_standardLayout_iff, mem_standardLayoutAt_iff]
    omega
  rw [isInitialLayout_def]
  intro g
  let g₀ : standardLayout m u l a d → F :=
    fun p ↦ g ⟨(p.1.1 + r₀, p.1.2), (hmem_shift p.1.1 p.1.2).mp p.2⟩
  have hstd := (isInitialLayout_def B (standardLayout m u l a d)).mp
    (isInitialLayout_standardLayout hB a d) g₀
  obtain ⟨A₀, ⟨hA₀_annih, hA₀_init⟩, hA₀_uniq⟩ := hstd
  refine ⟨rowShift (-r₀) A₀, ⟨(apply_rowShift_eq_zero_iff B (-r₀) A₀).mpr hA₀_annih, ?_⟩, ?_⟩
  · rintro ⟨⟨r, c⟩, hp⟩
    have hp₀ : (r - r₀, c) ∈ standardLayout m u l a d :=
      (hmem_shift (r - r₀) c).mpr (by
        have hreq : r - r₀ + r₀ = r := by omega
        rwa [hreq])
    have hval := hA₀_init ⟨(r - r₀, c), hp₀⟩
    dsimp only [rowShift, g₀] at hval ⊢
    have hsub : r + -r₀ = r - r₀ := by omega
    rw [hsub, hval]
    exact congrArg g (Subtype.ext (Prod.ext (by dsimp only; omega) rfl))
  · rintro A' ⟨hA'_annih, hA'_init⟩
    have hshift_eq : rowShift r₀ A' = A₀ := by
      refine hA₀_uniq (rowShift r₀ A')
        ⟨(apply_rowShift_eq_zero_iff B r₀ A').mpr hA'_annih, ?_⟩
      rintro ⟨⟨r, c⟩, hp⟩
      exact hA'_init ⟨(r + r₀, c), (hmem_shift r c).mp hp⟩
    calc
      A' = rowShift (-r₀) (rowShift r₀ A') := by
        rw [rowShift_add, add_neg_cancel, rowShift_zero]
      _ = rowShift (-r₀) A₀ := congrArg (rowShift (-r₀)) hshift_eq

/-- Direct bounding-box and row-span formulation: if `B` has support in `[0, m] × [0, n]` with
nonzero entries in columns `0` and `n`, top row `m` of nonzero column span `u` (width `u + 1`),
and bottom row `0` of nonzero column span `l` (width `l + 1`), then `standardLayoutAt r₀ m u l a d`
is an initial conditions layout for any `r₀, a, d : ℤ`. -/
theorem isInitialLayout_standardLayoutAt_of_support_bounds {B : Overlay F} {m n u l : ℕ}
    (hsupp : ∀ p ∈ B.support, 0 ≤ p.1 ∧ p.1 ≤ m ∧ 0 ≤ p.2 ∧ p.2 ≤ n)
    (hcol0 : ∃ i : ℕ, i ≤ m ∧ B ((i : ℤ), 0) ≠ 0)
    (hcoln : ∃ i : ℕ, i ≤ m ∧ B ((i : ℤ), (n : ℤ)) ≠ 0)
    (htop : ∃ j₁ j₂ : ℕ, j₁ ≤ j₂ ∧ j₂ ≤ n ∧ j₂ - j₁ = u ∧
      B ((m : ℤ), (j₁ : ℤ)) ≠ 0 ∧ B ((m : ℤ), (j₂ : ℤ)) ≠ 0 ∧
      ∀ j : ℤ, B ((m : ℤ), j) ≠ 0 → (j₁ : ℤ) ≤ j ∧ j ≤ (j₂ : ℤ))
    (hbot : ∃ j₁ j₂ : ℕ, j₁ ≤ j₂ ∧ j₂ ≤ n ∧ j₂ - j₁ = l ∧
      B (0, (j₁ : ℤ)) ≠ 0 ∧ B (0, (j₂ : ℤ)) ≠ 0 ∧
      ∀ j : ℤ, B (0, j) ≠ 0 → (j₁ : ℤ) ≤ j ∧ j ≤ (j₂ : ℤ))
    (r₀ a d : ℤ) :
    IsInitialLayout B (standardLayoutAt r₀ m u l a d) := by
  obtain ⟨s, t, hB⟩ := exists_isOverlayBounds_of_support_bounds hsupp hcol0 hcoln htop hbot
  exact isInitialLayout_standardLayoutAt hB r₀ a d

/-- For an `(m + 1) × (n + 1)` rectangular overlay `B` with four nonzero corners, the standard
layout `standardLayout m n n a d` (`m` consecutive rows together with `n` columns above and `n`
columns below) is an initial conditions layout for arbitrary `a, d : ℤ`. -/
theorem IsRectOverlay.isInitialLayout_standardLayout {B : Overlay F} {m n : ℕ}
    (hB : IsRectOverlay B m n) (a d : ℤ) :
    IsInitialLayout B (standardLayout m n n a d) :=
  Papers.arxiv_2011_10693.isInitialLayout_standardLayout hB.isOverlayBounds a d

end StandardLayoutTheorem

section WorkedExamples

/-- For `T = X Y + 3 Y + 2 X - 1` over `ℚ`, the standard layout `standardLayout 1 1 1 a d` (one row
together with one column above and one column below) is an initial conditions layout for arbitrary
`a, d : ℤ`. -/
theorem workedOverlay_isInitialLayout_standardLayout (a d : ℤ) :
    IsInitialLayout (Overlay.ofTemplate workedTemplate) (standardLayout 1 1 1 a d) :=
  workedOverlay_isRectOverlay.isInitialLayout_standardLayout a d

/-- Unconditional concrete evaluation of the unique array `E(0, 0)` annihilated by
`workedTemplate` with Kronecker-delta initial conditions on `standardLayout 1 1 1 0 0`. -/
theorem workedOverlay_basisArray_origin_entries :
    let E := basisArray (Overlay.ofTemplate workedTemplate)
      (workedOverlay_isInitialLayout_standardLayout 0 0) (0, 0)
    E (1, 1) = 1 ∧ E (1, 2) = 2 ∧ E (1, 3) = 4 ∧
      E (2, 1) = 3 ∧ E (2, 2) = 13 ∧ E (2, 3) = 40 ∧
      E (3, 1) = 9 ∧ E (3, 2) = 60 ∧ E (3, 3) = 253 ∧
      E (-1, -1) = 1 ∧ E (-1, 1) = -(2 / 3 : ℚ) ∧
      E (-1, 2) = 2 / 9 ∧ E (-1, 3) = -(2 / 27 : ℚ) ∧
      E (1, -1) = -(3 / 2 : ℚ) ∧ E (2, -1) = 3 / 4 ∧ E (3, -1) = -(3 / 8 : ℚ) := by
  let B := Overlay.ofTemplate workedTemplate
  let hγ := workedOverlay_isInitialLayout_standardLayout 0 0
  let E := basisArray B hγ (0, 0)
  have hT : IsTemplateArray workedTemplate E := by
    rw [isTemplateArray_iff, ← Overlay.apply_ofTemplate]
    exact apply_basisArray B hγ (0, 0)
  have h00 : E (0, 0) = 1 :=
    basisArray_self B hγ ((mem_standardLayout_iff 1 1 1 0 0 0 0).mpr (Or.inl ⟨by omega, by omega⟩))
  have hrow0 : ∀ c : ℤ, c ≠ 0 → E (0, c) = 0 := fun c hc ↦
    basisArray_of_ne B hγ (0, 0)
      ((mem_standardLayout_iff 1 1 1 0 0 0 c).mpr (Or.inl ⟨by omega, by omega⟩))
      (fun h ↦ hc (congrArg Prod.snd h))
  have hcol0 : ∀ r : ℤ, r ≠ 0 → E (r, 0) = 0 := fun r hr ↦ by
    have hmem : (r, (0 : ℤ)) ∈ standardLayout 1 1 1 0 0 := by
      rw [mem_standardLayout_iff]; omega
    exact basisArray_of_ne B hγ (0, 0) hmem (fun h ↦ hr (congrArg Prod.fst h))
  exact worked_example_entries E hT h00 hrow0 hcol0

/-- For Pascal's template `T = 1 - Y (1 + X)` over any field `F`, the standard layout
`standardLayout 1 1 0 a d` (one row together with one column above and zero columns below) is an
initial conditions layout for arbitrary `a, d : ℤ`. -/
theorem pascalOverlay_isInitialLayout_standardLayout (F : Type*) [Field F] (a d : ℤ) :
    IsInitialLayout (Overlay.ofTemplate (pascalTemplate F)) (standardLayout 1 1 0 a d) :=
  isInitialLayout_standardLayout (pascalOverlay_isOverlayBounds F) a d

end WorkedExamples

end Papers.arxiv_2011_10693

end
