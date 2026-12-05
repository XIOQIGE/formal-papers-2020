module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac DeJager, Madeleine Naquin, Frank
   Seidl, Paul Drube, "Colored Motzkin Paths of Higher Order", arXiv:2012.14947,
   https://arxiv.org/abs/2012.14947. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2012_14947.MotzkinPaths

import Mathlib.Tactic.Ring

/-!
# Colored Motzkin Paths of Higher Order: Recurrences and Generating Series

This module establishes boundary vanishing formulas, last-step decomposition bijections and
recurrence relations (including the classical $\ell = 1$ recurrence of Proposition 1.1) for
$(\vec{\alpha}, \vec{\beta})$-colored order-$\ell$ Motzkin paths, and defines their column
and row-sum ordinary formal power series.

## Main declarations

- `snocColoredMotzkin`, `snocView`, `lastStepSuccEquiv`, `lastStepZeroEquiv`: last-step
  bijections on `ColoredMotzkinPath`.
- `coloredMotzkinCount_zero_zero`, `coloredMotzkinCount_zero_succ`,
  `coloredMotzkinCount_zero_left`, `coloredMotzkinCount_eq_zero_of_lt`,
  `coloredMotzkinCount_succ_succ`, `coloredMotzkinCount_succ_zero`,
  `classicalColoredMotzkinCount_succ`: boundary formulas and triangle recurrences.
- `coloredMotzkinSeries`, `coloredMotzkinRowSumSeries`: column generating series
  $M_m^\ell(\vec{\alpha}, \vec{\beta}, t)$ and row-sum generating series.

## Source correspondence

Compiled source `main.tex` (`arXiv:2012.14947`):
- Section , Proposition :
  `classicalColoredMotzkinCount_succ`.
- Section : `coloredMotzkinCount_zero_zero`,
  `coloredMotzkinCount_eq_zero_of_lt`, `coloredMotzkinCount_succ_succ`,
  `coloredMotzkinCount_succ_zero`, `coloredMotzkinSeries`, `coloredMotzkinRowSumSeries`.

## Formalization Notes

None in this module (note that the proof text of Propositions 1.1 and 2.1 in the source prints
`m = 1` as a typographical slip for `m = 0` while stating the `m = 0` recurrence accurately).
-/

public section

namespace Papers.arxiv_2012_14947

open Finset

/-! ### Boundary Formulas and Last-Step Recurrence -/

/-- When `n = 0` and `m = 0`, there is a unique `(α, β)`-colored Motzkin path (the empty path). -/
@[simp]
theorem coloredMotzkinCount_zero_zero (ℓ : ℕ) (α β : Fin ℓ → ℕ) :
    coloredMotzkinCount ℓ α β 0 0 = 1 := by
  rw [coloredMotzkinCount_def, Fintype.card_eq_one_iff]
  refine ⟨⟨[], rfl, rfl⟩, fun P ↦ ?_⟩
  rcases P with ⟨steps, hlen, _⟩
  cases steps with
  | nil => rfl
  | cons _ _ => simp at hlen

/-- `coloredMotzkinCount ℓ α β n m = 0` whenever `n < m`. -/
theorem coloredMotzkinCount_eq_zero_of_lt (ℓ : ℕ) (α β : Fin ℓ → ℕ) {n m : ℕ} (hnm : n < m) :
    coloredMotzkinCount ℓ α β n m = 0 := by
  rw [coloredMotzkinCount_def, Fintype.card_eq_zero_iff]
  refine ⟨fun P ↦ ?_⟩
  have h := le_add_length_of_validColoredMotzkinFrom α β P.steps P.valid
  rw [P.length_steps] at h
  omega

/-- When `n = 0` and `m = k + 1 > 0`, there are no `(α, β)`-colored Motzkin paths. -/
@[simp]
theorem coloredMotzkinCount_zero_succ (ℓ : ℕ) (α β : Fin ℓ → ℕ) (m : ℕ) :
    coloredMotzkinCount ℓ α β 0 (m + 1) = 0 :=
  coloredMotzkinCount_eq_zero_of_lt ℓ α β (Nat.zero_lt_succ m)

/-- For `n = 0`, `coloredMotzkinCount ℓ α β 0 m = if m = 0 then 1 else 0`. -/
theorem coloredMotzkinCount_zero_left (ℓ : ℕ) (α β : Fin ℓ → ℕ) (m : ℕ) :
    coloredMotzkinCount ℓ α β 0 m = if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp
  | succ k => simp

/-- Appending a single valid final step `s` to a colored path of length `n` and height `z` yields
a colored path of length `n + 1` and height `m`. -/
@[expose] def snocColoredMotzkin {ℓ : ℕ} {α β : Fin ℓ → ℕ} {n z m : ℕ}
    (P : ColoredMotzkinPath ℓ α β n z) (s : ColoredStep ℓ)
    (hs : validColoredMotzkinFrom α β z m [s]) :
    ColoredMotzkinPath ℓ α β (n + 1) m where
  steps := P.steps ++ [s]
  length_steps := by simp [P.length_steps]
  valid := by
    rw [validColoredMotzkinFrom_append_iff, coloredEndHeight_eq_of_valid α β P.steps P.valid]
    exact ⟨P.valid, hs⟩

/-- Split a non-empty list into its initial segment and final element. -/
@[expose] def snocView {α : Type*} :
    (l : List α) → l ≠ [] → { p : List α × α // p.1 ++ [p.2] = l }
  | [], h => absurd rfl h
  | [x], _ => ⟨([], x), rfl⟩
  | x :: y :: xs, _ =>
    let r := snocView (y :: xs) (List.cons_ne_nil y xs)
    ⟨(x :: r.1.1, r.1.2), by simp [r.2]⟩

theorem snocView_append_singleton {α : Type*} (init : List α) (last : α) :
    (snocView (init ++ [last])
      (List.append_ne_nil_of_right_ne_nil init (List.cons_ne_nil last []))).1 = (init, last) := by
  induction init with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [List.cons_append, snocView] at ih ⊢
      rw [ih]

private def lastStepSuccAux (ℓ : ℕ) (α β : Fin ℓ → ℕ) (n m : ℕ)
    (init : List (ColoredStep ℓ)) (last : ColoredStep ℓ)
    (hlen : (init ++ [last]).length = n + 1)
    (hval : validColoredMotzkinFrom α β 0 (m + 1) (init ++ [last])) :
    ColoredMotzkinPath ℓ α β n m ⊕
      ((i : Fin (ℓ + 1)) ×
        (ColoredMotzkinPath ℓ α β n (m + 1 + i.val) ×
          Fin ((MotzkinStep.down i).numColors α β (m + 1)))) :=
  have hinit_len : init.length = n := by
    simp only [List.length_append, List.length_singleton] at hlen
    omega
  have hpair := (validColoredMotzkinFrom_append_iff α β init [last]).mp hval
  match last with
  | .up =>
    have hzm : coloredEndHeight 0 init = m := by
      have hz_last := hpair.2
      simp only [validColoredMotzkinFrom_cons_up, validColoredMotzkinFrom_nil] at hz_last
      omega
    Sum.inl ⟨init, hinit_len,
      Eq.mp (congrArg (fun z ↦ validColoredMotzkinFrom α β 0 z init) hzm) hpair.1⟩
  | .down i c =>
    have hzi : coloredEndHeight 0 init = m + 1 + i.val := by
      have hz_last := hpair.2
      simp only [validColoredMotzkinFrom_cons_down, validColoredMotzkinFrom_nil] at hz_last
      omega
    have hc : c < (MotzkinStep.down i).numColors α β (m + 1) := by
      have hz_last := hpair.2
      simp only [validColoredMotzkinFrom_cons_down, validColoredMotzkinFrom_nil] at hz_last
      have hsub : coloredEndHeight 0 init - i.val = m + 1 := hz_last.2.2
      rw [hsub] at hz_last
      exact hz_last.2.1
    Sum.inr ⟨i,
      ⟨init, hinit_len,
        Eq.mp (congrArg (fun z ↦ validColoredMotzkinFrom α β 0 z init) hzi) hpair.1⟩,
      ⟨c, hc⟩⟩

private def lastStepSuccToFun (ℓ : ℕ) (α β : Fin ℓ → ℕ) (n m : ℕ)
    (P : ColoredMotzkinPath ℓ α β (n + 1) (m + 1)) :
    ColoredMotzkinPath ℓ α β n m ⊕
      ((i : Fin (ℓ + 1)) ×
        (ColoredMotzkinPath ℓ α β n (m + 1 + i.val) ×
          Fin ((MotzkinStep.down i).numColors α β (m + 1)))) :=
  have hne : P.steps ≠ [] := by intro h0; have := P.length_steps; simp [h0] at this
  let sv := snocView P.steps hne
  lastStepSuccAux ℓ α β n m sv.1.1 sv.1.2
    (by rw [sv.2]; exact P.length_steps)
    (by rw [sv.2]; exact P.valid)

private theorem lastStepSuccAux_left_inv (ℓ : ℕ) (α β : Fin ℓ → ℕ) (n m : ℕ)
    (init : List (ColoredStep ℓ)) (last : ColoredStep ℓ)
    (hlen : (init ++ [last]).length = n + 1)
    (hval : validColoredMotzkinFrom α β 0 (m + 1) (init ++ [last])) :
    (match lastStepSuccAux ℓ α β n m init last hlen hval with
      | Sum.inl q => snocColoredMotzkin q .up rfl
      | Sum.inr ⟨i, q, c⟩ =>
        snocColoredMotzkin q (.down i c.val)
          ⟨Nat.le_add_left _ _, by simpa only [Nat.add_sub_cancel] using c.2,
            Nat.add_sub_cancel _ _⟩) = ⟨init ++ [last], hlen, hval⟩ := by
  rcases last with _ | ⟨i, c⟩ <;> rfl

private theorem lastStepSucc_left_inv (ℓ : ℕ) (α β : Fin ℓ → ℕ) (n m : ℕ)
    (P : ColoredMotzkinPath ℓ α β (n + 1) (m + 1)) :
    (match lastStepSuccToFun ℓ α β n m P with
      | Sum.inl q => snocColoredMotzkin q .up rfl
      | Sum.inr ⟨i, q, c⟩ =>
        snocColoredMotzkin q (.down i c.val)
          ⟨Nat.le_add_left _ _, by simpa only [Nat.add_sub_cancel] using c.2,
            Nat.add_sub_cancel _ _⟩) = P := by
  dsimp only [lastStepSuccToFun]
  have hne : P.steps ≠ [] := by intro h0; have := P.length_steps; simp [h0] at this
  rw [lastStepSuccAux_left_inv]
  exact ColoredMotzkinPath.ext (snocView P.steps hne).2

private theorem lastStepSucc_right_inv (ℓ : ℕ) (α β : Fin ℓ → ℕ) (n m : ℕ)
    (x : ColoredMotzkinPath ℓ α β n m ⊕
      ((i : Fin (ℓ + 1)) ×
        (ColoredMotzkinPath ℓ α β n (m + 1 + i.val) ×
          Fin ((MotzkinStep.down i).numColors α β (m + 1))))) :
    lastStepSuccToFun ℓ α β n m
      (match x with
        | Sum.inl q => snocColoredMotzkin q .up rfl
        | Sum.inr ⟨i, q, c⟩ =>
          snocColoredMotzkin q (.down i c.val)
            ⟨Nat.le_add_left _ _, by simpa only [Nat.add_sub_cancel] using c.2,
              Nat.add_sub_cancel _ _⟩) = x := by
  rcases x with q | ⟨i, q, c⟩
  · dsimp only [lastStepSuccToFun, snocColoredMotzkin]
    have hsv := snocView_append_singleton q.steps ColoredStep.up
    simp only [hsv]
    rfl
  · dsimp only [lastStepSuccToFun, snocColoredMotzkin]
    have hsv := snocView_append_singleton q.steps (ColoredStep.down i c.val)
    simp only [hsv]
    rfl

/-- Decomposition of `(α, β)`-colored Motzkin paths of length `n + 1` and height `m + 1` by their
final step (`U` from `m`, or `D_i` from `m + 1 + i` for `0 ≤ i ≤ ℓ`). -/
def lastStepSuccEquiv (ℓ : ℕ) (α β : Fin ℓ → ℕ) (n m : ℕ) :
    ColoredMotzkinPath ℓ α β (n + 1) (m + 1) ≃
      ColoredMotzkinPath ℓ α β n m ⊕
        ((i : Fin (ℓ + 1)) ×
          (ColoredMotzkinPath ℓ α β n (m + 1 + i.val) ×
            Fin ((MotzkinStep.down i).numColors α β (m + 1)))) where
  toFun := lastStepSuccToFun ℓ α β n m
  invFun
    | Sum.inl q => snocColoredMotzkin q .up rfl
    | Sum.inr ⟨i, q, c⟩ =>
      snocColoredMotzkin q (.down i c.val)
        ⟨Nat.le_add_left _ _, by simpa only [Nat.add_sub_cancel] using c.2, Nat.add_sub_cancel _ _⟩
  left_inv := lastStepSucc_left_inv ℓ α β n m
  right_inv := lastStepSucc_right_inv ℓ α β n m

private def lastStepZeroAux (ℓ : ℕ) (α β : Fin ℓ → ℕ) (n : ℕ)
    (init : List (ColoredStep ℓ)) (last : ColoredStep ℓ)
    (hlen : (init ++ [last]).length = n + 1)
    (hval : validColoredMotzkinFrom α β 0 0 (init ++ [last])) :
    (i : Fin (ℓ + 1)) ×
      (ColoredMotzkinPath ℓ α β n i.val ×
        Fin ((MotzkinStep.down i).numColors α β 0)) :=
  have hinit_len : init.length = n := by
    simp only [List.length_append, List.length_singleton] at hlen
    omega
  have hpair := (validColoredMotzkinFrom_append_iff α β init [last]).mp hval
  match last with
  | .up =>
    False.elim (by
      have hz_last := hpair.2
      simp only [validColoredMotzkinFrom_cons_up, validColoredMotzkinFrom_nil] at hz_last
      omega)
  | .down i c =>
    have hzi : coloredEndHeight 0 init = i.val := by
      have hz_last := hpair.2
      simp only [validColoredMotzkinFrom_cons_down, validColoredMotzkinFrom_nil] at hz_last
      omega
    have hc : c < (MotzkinStep.down i).numColors α β 0 := by
      have hz_last := hpair.2
      simp only [validColoredMotzkinFrom_cons_down, validColoredMotzkinFrom_nil] at hz_last
      have hsub : coloredEndHeight 0 init - i.val = 0 := hz_last.2.2
      rw [hsub] at hz_last
      exact hz_last.2.1
    ⟨i,
      ⟨init, hinit_len,
        Eq.mp (congrArg (fun z ↦ validColoredMotzkinFrom α β 0 z init) hzi) hpair.1⟩,
      ⟨c, hc⟩⟩

private def lastStepZeroToFun (ℓ : ℕ) (α β : Fin ℓ → ℕ) (n : ℕ)
    (P : ColoredMotzkinPath ℓ α β (n + 1) 0) :
    (i : Fin (ℓ + 1)) ×
      (ColoredMotzkinPath ℓ α β n i.val ×
        Fin ((MotzkinStep.down i).numColors α β 0)) :=
  have hne : P.steps ≠ [] := by intro h0; have := P.length_steps; simp [h0] at this
  let sv := snocView P.steps hne
  lastStepZeroAux ℓ α β n sv.1.1 sv.1.2
    (by rw [sv.2]; exact P.length_steps)
    (by rw [sv.2]; exact P.valid)

private theorem lastStepZeroAux_left_inv (ℓ : ℕ) (α β : Fin ℓ → ℕ) (n : ℕ)
    (init : List (ColoredStep ℓ)) (last : ColoredStep ℓ)
    (hlen : (init ++ [last]).length = n + 1)
    (hval : validColoredMotzkinFrom α β 0 0 (init ++ [last])) :
    snocColoredMotzkin (lastStepZeroAux ℓ α β n init last hlen hval).2.1
      (.down (lastStepZeroAux ℓ α β n init last hlen hval).1
        (lastStepZeroAux ℓ α β n init last hlen hval).2.2.val)
      ⟨le_rfl,
        by simpa only [Nat.sub_self] using (lastStepZeroAux ℓ α β n init last hlen hval).2.2.2,
        Nat.sub_self _⟩ = ⟨init ++ [last], hlen, hval⟩ := by
  rcases last with _ | ⟨i, c⟩
  · have hpair := (validColoredMotzkinFrom_append_iff α β init [.up]).mp hval
    have hz := hpair.2
    simp only [validColoredMotzkinFrom_cons_up, validColoredMotzkinFrom_nil] at hz
    omega
  · rfl

private theorem lastStepZero_left_inv (ℓ : ℕ) (α β : Fin ℓ → ℕ) (n : ℕ)
    (P : ColoredMotzkinPath ℓ α β (n + 1) 0) :
    snocColoredMotzkin (lastStepZeroToFun ℓ α β n P).2.1
      (.down (lastStepZeroToFun ℓ α β n P).1 (lastStepZeroToFun ℓ α β n P).2.2.val)
      ⟨le_rfl, by simpa only [Nat.sub_self] using (lastStepZeroToFun ℓ α β n P).2.2.2,
        Nat.sub_self _⟩ = P := by
  dsimp only [lastStepZeroToFun]
  have hne : P.steps ≠ [] := by intro h0; have := P.length_steps; simp [h0] at this
  rw [lastStepZeroAux_left_inv]
  exact ColoredMotzkinPath.ext (snocView P.steps hne).2

private theorem lastStepZero_right_inv (ℓ : ℕ) (α β : Fin ℓ → ℕ) (n : ℕ)
    (x : (i : Fin (ℓ + 1)) ×
      (ColoredMotzkinPath ℓ α β n i.val ×
        Fin ((MotzkinStep.down i).numColors α β 0))) :
    lastStepZeroToFun ℓ α β n
      (snocColoredMotzkin x.2.1 (.down x.1 x.2.2.val)
        ⟨le_rfl, by simpa only [Nat.sub_self] using x.2.2.2, Nat.sub_self _⟩) = x := by
  rcases x with ⟨i, q, c⟩
  dsimp only [lastStepZeroToFun, snocColoredMotzkin]
  have hsv := snocView_append_singleton q.steps (ColoredStep.down i c.val)
  simp only [hsv]
  rfl

/-- Decomposition of `(α, β)`-colored Motzkin paths of length `n + 1` and height `0` by their
final step (`D_i` from `i` for `0 ≤ i ≤ ℓ`). -/
def lastStepZeroEquiv (ℓ : ℕ) (α β : Fin ℓ → ℕ) (n : ℕ) :
    ColoredMotzkinPath ℓ α β (n + 1) 0 ≃
      (i : Fin (ℓ + 1)) ×
        (ColoredMotzkinPath ℓ α β n i.val ×
          Fin ((MotzkinStep.down i).numColors α β 0)) where
  toFun := lastStepZeroToFun ℓ α β n
  invFun
    | ⟨i, q, c⟩ =>
      snocColoredMotzkin q (.down i c.val)
        ⟨le_rfl, by simpa only [Nat.sub_self] using c.2, Nat.sub_self _⟩
  left_inv := lastStepZero_left_inv ℓ α β n
  right_inv := lastStepZero_right_inv ℓ α β n

/-- General recurrence for `(α, β)`-colored order-`ℓ` Motzkin numbers at height `m + 1 ≥ 1`:
$$M_{n+1, m+1}^\ell(\vec{\alpha}, \vec{\beta}) = M_{n, m}^\ell(\vec{\alpha}, \vec{\beta}) +
  \sum_{i=0}^{\ell - 1} \beta_i M_{n, m + 1 + i}^\ell(\vec{\alpha}, \vec{\beta}) +
  M_{n, m + 1 + \ell}^\ell(\vec{\alpha}, \vec{\beta}).$$ -/
theorem coloredMotzkinCount_succ_succ (ℓ : ℕ) (α β : Fin ℓ → ℕ) (n m : ℕ) :
    coloredMotzkinCount ℓ α β (n + 1) (m + 1) =
      coloredMotzkinCount ℓ α β n m +
        (∑ i : Fin ℓ, β i * coloredMotzkinCount ℓ α β n (m + 1 + i.val)) +
        coloredMotzkinCount ℓ α β n (m + 1 + ℓ) := by
  have hcard := Fintype.card_congr (lastStepSuccEquiv ℓ α β n m)
  rw [← coloredMotzkinCount_def, Fintype.card_sum, ← coloredMotzkinCount_def,
    Fintype.card_sigma, Fin.sum_univ_castSucc (n := ℓ)] at hcard
  simp only [Fintype.card_prod, Fintype.card_fin,
    MotzkinStep.numColors_down_castSucc_of_pos _ _ _ (Nat.succ_pos m),
    MotzkinStep.numColors_down_last, mul_one, Fin.val_castSucc, Fin.val_last,
    ← coloredMotzkinCount_def] at hcard
  simp only [mul_comm] at hcard
  rw [hcard]
  ring_nf

/-- General recurrence for `(α, β)`-colored order-`ℓ` Motzkin numbers at height `0`:
$$M_{n+1, 0}^\ell(\vec{\alpha}, \vec{\beta}) =
  \sum_{i=0}^{\ell - 1} \alpha_i M_{n, i}^\ell(\vec{\alpha}, \vec{\beta}) +
  M_{n, \ell}^\ell(\vec{\alpha}, \vec{\beta}).$$ -/
theorem coloredMotzkinCount_succ_zero (ℓ : ℕ) (α β : Fin ℓ → ℕ) (n : ℕ) :
    coloredMotzkinCount ℓ α β (n + 1) 0 =
      (∑ i : Fin ℓ, α i * coloredMotzkinCount ℓ α β n i.val) +
        coloredMotzkinCount ℓ α β n ℓ := by
  have hcard := Fintype.card_congr (lastStepZeroEquiv ℓ α β n)
  rw [← coloredMotzkinCount_def, Fintype.card_sigma, Fin.sum_univ_castSucc (n := ℓ)] at hcard
  simp only [Fintype.card_prod, Fintype.card_fin, MotzkinStep.numColors_down_castSucc_zero,
    MotzkinStep.numColors_down_last, mul_one, Fin.val_castSucc, Fin.val_last,
    ← coloredMotzkinCount_def] at hcard
  simp only [mul_comm] at hcard
  exact hcard

/-! ### Classical Order-1 Recurrence -/

/-- Classical `(a, b)`-colored Motzkin triangle recurrence (`ℓ = 1`) for all `n, m : ℕ`. -/
theorem classicalColoredMotzkinCount_succ (a b n m : ℕ) :
    classicalColoredMotzkinCount a b (n + 1) m =
      if 1 ≤ m then
        classicalColoredMotzkinCount a b n (m - 1) +
          b * classicalColoredMotzkinCount a b n m +
          classicalColoredMotzkinCount a b n (m + 1)
      else
        a * classicalColoredMotzkinCount a b n 0 +
          classicalColoredMotzkinCount a b n 1 := by
  cases m with
  | zero =>
    simp only [classicalColoredMotzkinCount_def, Nat.not_le.mpr Nat.zero_lt_one, ↓reduceIte,
      coloredMotzkinCount_succ_zero, Fin.sum_univ_one]
    rfl
  | succ k =>
    simp only [classicalColoredMotzkinCount_def, Nat.le_add_left 1 k, ↓reduceIte,
      Nat.add_sub_cancel, coloredMotzkinCount_succ_succ, Fin.sum_univ_one, Fin.val_zero, add_zero]

/-! ### Ordinary Generating Series -/

/-- The column ordinary generating series $M_m^\ell(\vec{\alpha}, \vec{\beta}, t) =
\sum_{n=0}^\infty M_{n,m}^\ell(\vec{\alpha}, \vec{\beta}) t^n$ over a semiring `R`. -/
noncomputable def coloredMotzkinSeries (R : Type*) [Semiring R] (ℓ : ℕ)
    (α β : Fin ℓ → ℕ) (m : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (coloredMotzkinCount ℓ α β n m : R)

@[simp]
theorem coeff_coloredMotzkinSeries (R : Type*) [Semiring R] (ℓ : ℕ) (α β : Fin ℓ → ℕ) (m n : ℕ) :
    PowerSeries.coeff n (coloredMotzkinSeries R ℓ α β m) = (coloredMotzkinCount ℓ α β n m : R) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_coloredMotzkinSeries (R : Type*) [Semiring R] (ℓ : ℕ) (α β : Fin ℓ → ℕ)
    (m : ℕ) :
    PowerSeries.constantCoeff (coloredMotzkinSeries R ℓ α β m) = if m = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coloredMotzkinSeries,
    coloredMotzkinCount_zero_left]
  split_ifs <;> simp

/-- The row-sum ordinary generating series
$\sum_{m=0}^\infty M_m^\ell(\vec{\alpha}, \vec{\beta}, t) =
\sum_{n=0}^\infty \bigl(\sum_{m=0}^n M_{n,m}^\ell(\vec{\alpha}, \vec{\beta})\bigr) t^n$ over a
semiring `R`. -/
noncomputable def coloredMotzkinRowSumSeries (R : Type*) [Semiring R] (ℓ : ℕ)
    (α β : Fin ℓ → ℕ) : PowerSeries R :=
  PowerSeries.mk (R := R) fun n ↦
    ∑ m ∈ Finset.range (n + 1), (coloredMotzkinCount ℓ α β n m : R)

@[simp]
theorem coeff_coloredMotzkinRowSumSeries (R : Type*) [Semiring R] (ℓ : ℕ) (α β : Fin ℓ → ℕ)
    (n : ℕ) :
    PowerSeries.coeff n (coloredMotzkinRowSumSeries R ℓ α β) =
      ∑ m ∈ Finset.range (n + 1), (coloredMotzkinCount ℓ α β n m : R) :=
  PowerSeries.coeff_mk n _

end Papers.arxiv_2012_14947
