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

public import Papers.arxiv_2012_14947.RiordanMotzkin

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Color-Change Row-Sum Bijections and Binomial Transforms for Colored Motzkin Paths

This module formalizes Theorems 2.5 and 2.7 and Corollary 2.6 of Section 2 of *Colored Motzkin
Paths of Higher Order* (`arXiv:2012.14947`), establishing the rightmost visible-$U$-step row-sum
color-change bijection, its general $(\vec{\alpha}, \vec{\beta})$ corollary, and both the
bijective and Riordan-group proofs of the binomial transform identity.

## Main declarations

- `shiftAlpha0`, `rowSumColorChangeEquiv`, `sum_coloredMotzkinCount_eq_shiftAlpha0`,
  `coloredMotzkinRowSumSeries_eq_shiftAlpha0`: rightmost visible-$U$-step bijection proving
  $\sum_{m=0}^\infty M_m^\ell(\vec{\alpha}, \vec{\alpha}, t) =
  M_0^\ell(\vec{\alpha} + \hat{e}_1, \vec{\alpha}, t)$.
- `coloredMotzkinRowSumSeries_eq_add_mul_shiftAlpha0`: color-change row-sum formula for general
  $(\vec{\alpha}, \vec{\beta})$.
- `binomialTransformEquiv`, `sum_choose_mul_coloredMotzkinCount`,
  `pascalArray_mul_motzkinRiordanArray`, `sum_choose_mul_coloredMotzkinCount_cast`: bijective and
  Riordan-group proofs of the binomial transform identity
  $\sum_{i=0}^n \binom{n}{i} M_{i,m}^\ell(\vec{\alpha}, \vec{\beta}) =
  M_{n,m}^\ell(\vec{\alpha} + \hat{e}_1, \vec{\beta} + \hat{e}_1)$.

## Source correspondence

Compiled source `main.tex` (`arXiv:2012.14947`), Section
:
- Theorem :
  `shiftAlpha0`, `rowSumColorChangeEquiv`, `sum_coloredMotzkinCount_eq_shiftAlpha0`,
  `coloredMotzkinRowSumSeries_eq_shiftAlpha0`.
- Corollary :
  `coloredMotzkinRowSumSeries_eq_add_mul_shiftAlpha0`.
- Theorem :
  `binomialTransformEquiv`, `sum_choose_mul_coloredMotzkinCount`,
  `pascalArray_mul_motzkinRiordanArray`, `sum_choose_mul_coloredMotzkinCount_cast`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_14947

open Finset PowerSeries

/-! ### Theorem 2.5 & Corollary 2.6: Color-Change Row-Sum Bijection -/

/-- Add `1` to the first entry of an `ℓ`-tuple: $\vec{\alpha} + \hat{e}_1$. -/
@[expose] def shiftAlpha0 (ℓ : ℕ) (α : Fin ℓ → ℕ) : Fin ℓ → ℕ :=
  fun i ↦ if i.val = 0 then α i + 1 else α i

@[simp]
theorem shiftAlpha0_apply {ℓ : ℕ} (α : Fin ℓ → ℕ) (i : Fin ℓ) :
    shiftAlpha0 ℓ α i = if i.val = 0 then α i + 1 else α i :=
  rfl

private def d0Step {ℓ : ℕ} (c : ℕ) : ColoredStep ℓ :=
  .down 0 c

private theorem numColors_d0Step_aa {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ → ℕ) (y : ℕ) :
    (MotzkinStep.down (0 : Fin (ℓ + 1))).numColors α α y = α ⟨0, hℓ⟩ := by
  have h0 : ((0 : Fin (ℓ + 1)).val) < ℓ := by simpa using Nat.succ_le_iff.mp hℓ
  rw [MotzkinStep.numColors_down_of_lt α α h0]
  split_ifs <;> rfl

private theorem numColors_d0Step_shiftAlpha0 {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ → ℕ) (y : ℕ) :
    (MotzkinStep.down (0 : Fin (ℓ + 1))).numColors (shiftAlpha0 ℓ α) α y =
      if y = 0 then α ⟨0, hℓ⟩ + 1 else α ⟨0, hℓ⟩ := by
  have h0 : ((0 : Fin (ℓ + 1)).val) < ℓ := by simpa using Nat.succ_le_iff.mp hℓ
  rw [MotzkinStep.numColors_down_of_lt _ _ h0]
  simp only [shiftAlpha0_apply, Fin.val_zero, ↓reduceIte]

private theorem numColors_d0Step_ab {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α β : Fin ℓ → ℕ) (y : ℕ) :
    (MotzkinStep.down (0 : Fin (ℓ + 1))).numColors α β y =
      if y = 0 then α ⟨0, hℓ⟩ else β ⟨0, hℓ⟩ := by
  have h0 : ((0 : Fin (ℓ + 1)).val) < ℓ := by simpa using Nat.succ_le_iff.mp hℓ
  rw [MotzkinStep.numColors_down_of_lt _ _ h0]
  rfl

private theorem numColors_d0Step_shiftBoth {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α β : Fin ℓ → ℕ) (y : ℕ) :
    (MotzkinStep.down (0 : Fin (ℓ + 1))).numColors (shiftAlpha0 ℓ α) (shiftAlpha0 ℓ β) y =
      (if y = 0 then α ⟨0, hℓ⟩ else β ⟨0, hℓ⟩) + 1 := by
  have h0 : ((0 : Fin (ℓ + 1)).val) < ℓ := by simpa using Nat.succ_le_iff.mp hℓ
  rw [MotzkinStep.numColors_down_of_lt _ _ h0]
  simp only [shiftAlpha0_apply, Fin.val_zero, ↓reduceIte]
  split_ifs <;> rfl

private theorem valid_of_valid_aa {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ → ℕ) :
    ∀ (y m : ℕ) (steps : List (ColoredStep ℓ)),
      validColoredMotzkinFrom α α y m steps →
        validColoredMotzkinFrom (shiftAlpha0 ℓ α) α y m steps ∧
          d0Step (ℓ := ℓ) (α ⟨0, hℓ⟩) ∉ steps
  | _, _, [], h => ⟨h, List.not_mem_nil⟩
  | y, m, .up :: rest, h => by
    obtain ⟨h1, h2⟩ := valid_of_valid_aa hℓ α (y + 1) m rest h
    refine ⟨h1, ?_⟩
    simp only [List.mem_cons, not_or]
    exact ⟨fun heq ↦ (by rw [d0Step] at heq; cases heq), h2⟩
  | y, m, .down i c :: rest, h => by
    rw [validColoredMotzkinFrom_cons_down] at h ⊢
    obtain ⟨hi, hc, hrest⟩ := h
    obtain ⟨hrest', hmem⟩ := valid_of_valid_aa hℓ α (y - i.val) m rest hrest
    have hneq : ColoredStep.down i c ≠ d0Step (ℓ := ℓ) (α ⟨0, hℓ⟩) := by
      intro heq
      simp only [d0Step, ColoredStep.down.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      rw [numColors_d0Step_aa hℓ α] at hc
      exact Nat.lt_irrefl _ hc
    have hc' : c < (MotzkinStep.down i).numColors (shiftAlpha0 ℓ α) α (y - i.val) := by
      rw [MotzkinStep.numColors_down_def] at hc ⊢
      split_ifs at hc ⊢ with hlt hy
      · simp only [shiftAlpha0_apply]
        split_ifs <;> omega
      · exact hc
      · exact hc
    exact ⟨⟨hi, hc', hrest'⟩, by simp [Ne.symm hneq, hmem]⟩

private def splitFirstD0Star {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ → ℕ) :
    List (ColoredStep ℓ) → Option (List (ColoredStep ℓ) × List (ColoredStep ℓ))
  | [] => none
  | s :: rest =>
    if s = d0Step (α ⟨0, hℓ⟩) then
      some ([], rest)
    else
      match splitFirstD0Star hℓ α rest with
      | none => none
      | some (p, q) => some (s :: p, q)

private theorem splitFirstD0Star_spec {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ → ℕ) :
    ∀ (y m : ℕ) (steps : List (ColoredStep ℓ)),
      validColoredMotzkinFrom (shiftAlpha0 ℓ α) α y m steps →
        match splitFirstD0Star hℓ α steps with
        | none => validColoredMotzkinFrom α α y m steps
        | some (p, q) =>
          steps = p ++ [d0Step (α ⟨0, hℓ⟩)] ++ q ∧
            validColoredMotzkinFrom α α y 0 p ∧
            validColoredMotzkinFrom (shiftAlpha0 ℓ α) α 0 m q
  | _, _, [], h => h
  | y, m, s :: rest, h => by
    dsimp only [splitFirstD0Star]
    by_cases hs : s = d0Step (α ⟨0, hℓ⟩)
    · subst hs
      rw [ite_eq_left rfl]
      simp only [d0Step, validColoredMotzkinFrom_cons_down, Fin.val_zero, Nat.sub_zero,
        numColors_d0Step_shiftAlpha0 hℓ α y] at h ⊢
      by_cases hy : y = 0
      · subst hy
        exact ⟨rfl, rfl, h.2.2⟩
      · rw [ite_eq_right hy] at h
        exact absurd h.2.1 (Nat.lt_irrefl _)
    · rw [ite_eq_right hs]
      cases s with
      | up =>
        have ih := splitFirstD0Star_spec hℓ α (y + 1) m rest h
        cases hsp : splitFirstD0Star hℓ α rest with
        | none => rw [hsp] at ih; exact ih
        | some pq => rw [hsp] at ih; exact ⟨by simp [ih.1], ih.2.1, ih.2.2⟩
      | down i c =>
        rw [validColoredMotzkinFrom_cons_down] at h
        obtain ⟨hi, hc, hrest⟩ := h
        have hc_aa : c < (MotzkinStep.down i).numColors α α (y - i.val) := by
          by_cases hi0 : i = 0
          · subst hi0
            simp only [Fin.val_zero, Nat.sub_zero, numColors_d0Step_shiftAlpha0 hℓ α y,
              numColors_d0Step_aa hℓ α y] at hc ⊢
            by_cases hy : y = 0
            · rw [ite_eq_left hy] at hc
              have hc_ne : c ≠ α ⟨0, hℓ⟩ := fun hca ↦ hs (by simp [d0Step, hca])
              omega
            · rwa [ite_eq_right hy] at hc
          · rw [MotzkinStep.numColors_down_def] at hc ⊢
            split_ifs at hc ⊢ with hlt hy
            · have hi_ne : i.val ≠ 0 := fun h0 ↦ hi0 (Fin.ext h0)
              simpa [shiftAlpha0_apply, hi_ne] using hc
            · exact hc
            · exact hc
        have ih := splitFirstD0Star_spec hℓ α (y - i.val) m rest hrest
        cases hsp : splitFirstD0Star hℓ α rest with
        | none => rw [hsp] at ih; exact ⟨hi, hc_aa, ih⟩
        | some pq => rw [hsp] at ih; exact ⟨by simp [ih.1], ⟨hi, hc_aa, ih.2.1⟩, ih.2.2⟩

private theorem splitFirstD0Star_append_of_not_mem {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ → ℕ)
    (p q : List (ColoredStep ℓ)) (hp : d0Step (ℓ := ℓ) (α ⟨0, hℓ⟩) ∉ p) :
    splitFirstD0Star hℓ α (p ++ [d0Step (α ⟨0, hℓ⟩)] ++ q) = some (p, q) := by
  induction p with
  | nil => simp [splitFirstD0Star]
  | cons s rest ih =>
    simp only [List.mem_cons, not_or] at hp
    simp only [List.cons_append, splitFirstD0Star, ite_eq_right (Ne.symm hp.1), ih hp.2]

private noncomputable def rowSumChangeToFun {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ → ℕ) :
    (m : ℕ) → List (ColoredStep ℓ) → List (ColoredStep ℓ)
  | 0, steps => steps
  | m + 1, steps =>
    let pq := splitRightmostZero steps
    pq.1 ++ [d0Step (α ⟨0, hℓ⟩)] ++ rowSumChangeToFun hℓ α m pq.2

private theorem rowSumChangeToFun_valid {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ → ℕ) :
    ∀ (m : ℕ) (steps : List (ColoredStep ℓ)),
      validColoredMotzkinFrom α α 0 m steps →
        validColoredMotzkinFrom (shiftAlpha0 ℓ α) α 0 0 (rowSumChangeToFun hℓ α m steps) ∧
          (rowSumChangeToFun hℓ α m steps).length = steps.length
  | 0, steps, hval => ⟨(valid_of_valid_aa hℓ α 0 0 steps hval).1, rfl⟩
  | m + 1, steps, hval => by
    dsimp only [rowSumChangeToFun]
    rcases splitRightmostZero_spec α α m steps hval with ⟨hsteps, hp, hq⟩
    have ih := rowSumChangeToFun_valid hℓ α m (splitRightmostZero steps).2 hq
    have hp_val := (valid_of_valid_aa hℓ α 0 0 _ hp).1
    refine ⟨?_, ?_⟩
    · rw [List.append_assoc, validColoredMotzkinFrom_append_iff,
        coloredEndHeight_eq_of_valid (shiftAlpha0 ℓ α) α _ hp_val]
      refine ⟨hp_val, ?_⟩
      change validColoredMotzkinFrom (shiftAlpha0 ℓ α) α 0 0
        (ColoredStep.down 0 (α ⟨0, hℓ⟩) :: rowSumChangeToFun hℓ α m (splitRightmostZero steps).2)
      rw [validColoredMotzkinFrom_cons_down]
      refine ⟨Nat.zero_le _, ?_, ih.1⟩
      rw [Fin.val_zero, Nat.sub_zero, numColors_d0Step_shiftAlpha0 hℓ α 0, ite_eq_left rfl]
      exact Nat.lt_succ_self _
    · have hlen := congrArg List.length hsteps
      simp only [List.length_append, List.length_singleton, ih.2] at hlen ⊢
      exact hlen.symm

private def rowSumChangeInvFun {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ → ℕ) :
    List (ColoredStep ℓ) → ℕ × List (ColoredStep ℓ)
  | steps =>
    match h : splitFirstD0Star hℓ α steps with
    | none => (0, steps)
    | some (p, q) =>
      have _hlen : q.length < steps.length := by
        have hstep : ∀ u v, splitFirstD0Star hℓ α u = some v → v.2.length < u.length := by
          intro u
          induction u with
          | nil => simp [splitFirstD0Star]
          | cons s tl ihu =>
            intro v hv
            simp only [splitFirstD0Star] at hv
            split_ifs at hv with hs
            · cases hv; simp
            · cases htl : splitFirstD0Star hℓ α tl with
              | none => rw [htl] at hv; cases hv
              | some pq =>
                rw [htl] at hv; cases hv
                have := ihu pq htl
                simp only [List.length_cons]
                omega
        exact hstep steps (p, q) h
      let res := rowSumChangeInvFun hℓ α q
      (res.1 + 1, p ++ [.up] ++ res.2)
termination_by steps => steps.length

private theorem rowSumChangeInvFun_of_none {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ → ℕ)
    (steps : List (ColoredStep ℓ)) (h : splitFirstD0Star hℓ α steps = none) :
    rowSumChangeInvFun hℓ α steps = (0, steps) := by
  rw [rowSumChangeInvFun]
  split
  · rfl
  · next h' => simp [h] at h'

private theorem rowSumChangeInvFun_of_some {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ → ℕ)
    (steps p q : List (ColoredStep ℓ)) (h : splitFirstD0Star hℓ α steps = some (p, q)) :
    rowSumChangeInvFun hℓ α steps =
      ((rowSumChangeInvFun hℓ α q).1 + 1, p ++ [.up] ++ (rowSumChangeInvFun hℓ α q).2) := by
  rw [rowSumChangeInvFun]
  split
  · next h' => simp [h] at h'
  · next p' q' h' =>
    have hpq : (p', q') = (p, q) := Option.some.inj (h'.symm.trans h)
    rcases Prod.ext_iff.mp hpq with ⟨rfl, rfl⟩
    rfl

private theorem rowSumChangeInvFun_valid {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ → ℕ) :
    ∀ (steps : List (ColoredStep ℓ)),
      validColoredMotzkinFrom (shiftAlpha0 ℓ α) α 0 0 steps →
        validColoredMotzkinFrom α α 0 (rowSumChangeInvFun hℓ α steps).1
          (rowSumChangeInvFun hℓ α steps).2 ∧
        (rowSumChangeInvFun hℓ α steps).2.length = steps.length
  | steps, hval => by
    have hsp := splitFirstD0Star_spec hℓ α 0 0 steps hval
    cases h : splitFirstD0Star hℓ α steps with
    | none =>
      rw [h] at hsp
      rw [rowSumChangeInvFun_of_none hℓ α steps h]
      exact ⟨hsp, rfl⟩
    | some pq =>
      rw [h] at hsp
      obtain ⟨hsteps_eq, hp, hq⟩ := hsp
      have _hlen : pq.2.length < steps.length := by
        have h1 := congrArg List.length hsteps_eq
        simp only [List.length_append, List.length_singleton] at h1
        omega
      have ih := rowSumChangeInvFun_valid hℓ α pq.2 hq
      rw [rowSumChangeInvFun_of_some hℓ α steps pq.1 pq.2 h]
      refine ⟨?_, ?_⟩
      · rw [List.append_assoc, validColoredMotzkinFrom_append_iff,
          coloredEndHeight_eq_of_valid α α pq.1 hp]
        refine ⟨hp, ?_⟩
        rw [List.singleton_append]
        exact valid_cons_up_of_valid_zero α α _ _ ih.1
      · have h1 := congrArg List.length hsteps_eq
        simp only [List.length_append, List.length_singleton, ih.2] at h1 ⊢
        omega
termination_by steps => steps.length

private theorem rowSumChange_left_inv {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ → ℕ) :
    ∀ (m : ℕ) (steps : List (ColoredStep ℓ)),
      validColoredMotzkinFrom α α 0 m steps →
        rowSumChangeInvFun hℓ α (rowSumChangeToFun hℓ α m steps) = (m, steps)
  | 0, steps, hval => by
    dsimp only [rowSumChangeToFun]
    have hnone : splitFirstD0Star hℓ α steps = none := by
      have hnot := (valid_of_valid_aa hℓ α 0 0 steps hval).2
      clear hval
      induction steps with
      | nil => rfl
      | cons s rest ih =>
        simp only [List.mem_cons, not_or] at hnot
        dsimp only [splitFirstD0Star]
        rw [ite_eq_right (Ne.symm hnot.1), ih hnot.2]
    exact rowSumChangeInvFun_of_none hℓ α steps hnone
  | m + 1, steps, hval => by
    dsimp only [rowSumChangeToFun]
    rcases splitRightmostZero_spec α α m steps hval with ⟨hsteps, hp, hq⟩
    have hnot := (valid_of_valid_aa hℓ α 0 0 _ hp).2
    have hsp := splitFirstD0Star_append_of_not_mem hℓ α _
      (rowSumChangeToFun hℓ α m (splitRightmostZero steps).2) hnot
    rw [rowSumChangeInvFun_of_some hℓ α _ _ _ hsp,
      rowSumChange_left_inv hℓ α m (splitRightmostZero steps).2 hq]
    simp [← hsteps]

private theorem rowSumChange_right_inv {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ → ℕ) :
    ∀ (steps : List (ColoredStep ℓ)),
      validColoredMotzkinFrom (shiftAlpha0 ℓ α) α 0 0 steps →
        rowSumChangeToFun hℓ α (rowSumChangeInvFun hℓ α steps).1
          (rowSumChangeInvFun hℓ α steps).2 = steps
  | steps, hval => by
    have hsp := splitFirstD0Star_spec hℓ α 0 0 steps hval
    cases h : splitFirstD0Star hℓ α steps with
    | none =>
      rw [rowSumChangeInvFun_of_none hℓ α steps h]
      rfl
    | some pq =>
      rw [h] at hsp
      obtain ⟨hsteps_eq, hp, hq⟩ := hsp
      have _hlen : pq.2.length < steps.length := by
        have h1 := congrArg List.length hsteps_eq
        simp only [List.length_append, List.length_singleton] at h1
        omega
      have ih := rowSumChange_right_inv hℓ α pq.2 hq
      have hq_val := (rowSumChangeInvFun_valid hℓ α pq.2 hq).1
      rw [rowSumChangeInvFun_of_some hℓ α steps pq.1 pq.2 h]
      dsimp only [rowSumChangeToFun]
      rw [splitRightmostZero_append_up α α _ pq.1 _ hp hq_val, ih]
      exact hsteps_eq.symm
termination_by steps => steps.length

/-- For `1 ≤ ℓ`, replacing the `m` rightmost visible `U` steps of an `(α, α)`-colored Motzkin
path of length `n` and height `m` with `D_0` steps of the extra color `α_0` gives an explicit
equivalence $\bigsqcup_{m=0}^n \mathcal{M}_{n,m}^\ell(\vec{\alpha}, \vec{\alpha}) \simeq
\mathcal{M}_{n,0}^\ell(\vec{\alpha} + \hat{e}_1, \vec{\alpha})$. -/
noncomputable def rowSumColorChangeEquiv {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ → ℕ) (n : ℕ) :
    (Σ m : Fin (n + 1), ColoredMotzkinPath ℓ α α n m.val) ≃
      ColoredMotzkinPath ℓ (shiftAlpha0 ℓ α) α n 0 where
  toFun x :=
    ⟨rowSumChangeToFun hℓ α x.1.val x.2.steps,
      (rowSumChangeToFun_valid hℓ α x.1.val x.2.steps x.2.valid).2.trans x.2.length_steps,
      (rowSumChangeToFun_valid hℓ α x.1.val x.2.steps x.2.valid).1⟩
  invFun Q :=
    let res := rowSumChangeInvFun hℓ α Q.steps
    have hres := rowSumChangeInvFun_valid hℓ α Q.steps Q.valid
    have hm : res.1 ≤ n := by
      have h1 := le_add_length_of_validColoredMotzkinFrom α α res.2 hres.1
      rw [hres.2, Q.length_steps, Nat.zero_add] at h1
      exact h1
    ⟨⟨res.1, Nat.lt_succ_of_le hm⟩, ⟨res.2, hres.2.trans Q.length_steps, hres.1⟩⟩
  left_inv x := by
    rcases x with ⟨⟨m, hm⟩, ⟨steps, hlen, hval⟩⟩
    have hli := rowSumChange_left_inv hℓ α m steps hval
    have hm_eq : (rowSumChangeInvFun hℓ α (rowSumChangeToFun hℓ α m steps)).1 = m :=
      congrArg Prod.fst hli
    have hst_eq : (rowSumChangeInvFun hℓ α (rowSumChangeToFun hℓ α m steps)).2 = steps :=
      congrArg Prod.snd hli
    refine Sigma.ext (Fin.ext hm_eq) ?_
    have heq_path :
        ∀ (m' : ℕ) (hm' : m' = m) (P : ColoredMotzkinPath ℓ α α n m'),
          P.steps = steps →
            HEq P (⟨steps, hlen, hval⟩ : ColoredMotzkinPath ℓ α α n m) := by
      rintro m' rfl ⟨s, hl, hv⟩ rfl
      rfl
    exact heq_path _ hm_eq _ hst_eq
  right_inv Q := by
    ext1
    exact rowSumChange_right_inv hℓ α Q.steps Q.valid

@[simp]
theorem rowSumColorChangeEquiv_zero_steps {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ → ℕ) (n : ℕ)
    (P : ColoredMotzkinPath ℓ α α n 0) :
    (rowSumColorChangeEquiv hℓ α n ⟨0, P⟩).steps = P.steps := by
  unfold rowSumColorChangeEquiv
  rfl

theorem rowSumColorChangeEquiv_succ_steps {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ → ℕ)
    {n m : ℕ} (hm : m + 1 ≤ n) (P : ColoredMotzkinPath ℓ α α n (m + 1))
    (p q : List (ColoredStep ℓ)) (hp : validColoredMotzkinFrom α α 0 0 p)
    (hq : validColoredMotzkinFrom α α 0 m q) (heq : P.steps = p ++ [.up] ++ q)
    (hmq : m ≤ q.length) :
    (rowSumColorChangeEquiv hℓ α n ⟨⟨m + 1, Nat.lt_succ_of_le hm⟩, P⟩).steps =
      p ++ [.down 0 (α ⟨0, hℓ⟩)] ++
        (rowSumColorChangeEquiv hℓ α q.length
          ⟨⟨m, Nat.lt_succ_of_le hmq⟩, ⟨q, rfl, hq⟩⟩).steps := by
  unfold rowSumColorChangeEquiv
  dsimp only [Equiv.coe_fn_mk, rowSumChangeToFun]
  rw [heq, splitRightmostZero_append_up α α m p q hp hq]
  rfl

/-- Enumerative row-sum color-change identity: for `1 ≤ ℓ`,
$\sum_{m=0}^n M_{n,m}^\ell(\vec{\alpha}, \vec{\alpha}) =
M_{n,0}^\ell(\vec{\alpha} + \hat{e}_1, \vec{\alpha})$. -/
theorem sum_coloredMotzkinCount_eq_shiftAlpha0 {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ → ℕ) (n : ℕ) :
    (∑ m ∈ Finset.range (n + 1), coloredMotzkinCount ℓ α α n m) =
      coloredMotzkinCount ℓ (shiftAlpha0 ℓ α) α n 0 := by
  have hcard := Fintype.card_congr (rowSumColorChangeEquiv hℓ α n)
  rw [Fintype.card_sigma] at hcard
  simp only [← coloredMotzkinCount_def] at hcard
  rw [← hcard]
  exact (Fin.sum_univ_eq_sum_range (fun m ↦ coloredMotzkinCount ℓ α α n m) (n + 1)).symm

/-- Generating function row-sum color-change identity: for `1 ≤ ℓ`,
$\sum_{m=0}^\infty M_m^\ell(\vec{\alpha}, \vec{\alpha}, t) =
M_0^\ell(\vec{\alpha} + \hat{e}_1, \vec{\alpha}, t)$. -/
theorem coloredMotzkinRowSumSeries_eq_shiftAlpha0 (R : Type*) [Semiring R] {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (α : Fin ℓ → ℕ) :
    coloredMotzkinRowSumSeries R ℓ α α = coloredMotzkinSeries R ℓ (shiftAlpha0 ℓ α) α 0 := by
  ext n
  rw [coeff_coloredMotzkinRowSumSeries, coeff_coloredMotzkinSeries,
    ← sum_coloredMotzkinCount_eq_shiftAlpha0 hℓ α n, Nat.cast_sum]

/-- General color-change row-sum formula: for `1 ≤ ℓ`,
$\sum_{m=0}^\infty M_m^\ell(\vec{\alpha}, \vec{\beta}, t) =
M_0^\ell(\vec{\alpha}, \vec{\beta}, t) +
t \cdot M_0^\ell(\vec{\alpha}, \vec{\beta}, t) \cdot
M_0^\ell(\vec{\beta} + \hat{e}_1, \vec{\beta}, t)$. -/
theorem coloredMotzkinRowSumSeries_eq_add_mul_shiftAlpha0 (R : Type*) [Semiring R] {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (α β : Fin ℓ → ℕ) :
    coloredMotzkinRowSumSeries R ℓ α β =
      coloredMotzkinSeries R ℓ α β 0 +
        PowerSeries.X * coloredMotzkinSeries R ℓ α β 0 *
          coloredMotzkinSeries R ℓ (shiftAlpha0 ℓ β) β 0 := by
  ext (_ | n)
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [map_add, map_mul, constantCoeff_X, zero_mul, add_zero]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coloredMotzkinRowSumSeries,
      Finset.sum_range_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_coloredMotzkinSeries]
  · rw [map_add, coeff_coloredMotzkinRowSumSeries, Finset.sum_range_succ',
      add_comm _ (Nat.cast _), coeff_coloredMotzkinSeries, mul_assoc,
      PowerSeries.coeff_succ_X_mul, ← coloredMotzkinRowSumSeries_eq_shiftAlpha0 R hℓ β]
    congr 1
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hswap : (∑ m ∈ Finset.range (n + 1),
          (coloredMotzkinCount ℓ α β (n + 1) (m + 1) : R)) =
        ∑ k ∈ Finset.range (n + 1),
          (coloredMotzkinCount ℓ α β k 0 : R) *
            ∑ m ∈ Finset.range (n - k + 1), (coloredMotzkinCount ℓ β β (n - k) m : R) := by
      simp_rw [coloredMotzkinCount_succ_conv, Nat.add_sub_cancel, Nat.cast_sum, Nat.cast_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← Finset.mul_sum]
      congr 1
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm ↦ ?_).symm
      simp only [Finset.mem_range, not_lt] at hm
      rw [coloredMotzkinCount_eq_zero_of_lt ℓ β β hm, Nat.cast_zero]
    rw [hswap]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_coloredMotzkinSeries, coeff_coloredMotzkinRowSumSeries]

/-! ### Theorem 2.7: Binomial Transform of Colored Motzkin Numbers -/

private def extraD0Step {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α β : Fin ℓ → ℕ) (y : ℕ) : ColoredStep ℓ :=
  d0Step (if y = 0 then α ⟨0, hℓ⟩ else β ⟨0, hℓ⟩)

private def restrictPredFin {n : ℕ} (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ j.succ ∈ S

private theorem card_restrictPredFin {n : ℕ} (S : Finset (Fin (n + 1))) :
    S.card = (if 0 ∈ S then 1 else 0) + (restrictPredFin S).card := by
  have hpart :=
    (Finset.card_filter_add_card_filter_not (fun x : Fin (n + 1) ↦ x = 0) (s := S)).symm
  have h0 : (S.filter fun x : Fin (n + 1) ↦ x = 0).card = if 0 ∈ S then 1 else 0 := by
    by_cases h : 0 ∈ S
    · have heq : (S.filter fun x : Fin (n + 1) ↦ x = 0) = {0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hx ▸ h, hx⟩⟩
      simp [h, heq]
    · have heq : (S.filter fun x : Fin (n + 1) ↦ x = 0) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro hx rfl
        exact h hx
      simp [h, heq]
  have hne : (S.filter fun x : Fin (n + 1) ↦ ¬x = 0).card = (restrictPredFin S).card := by
    refine Finset.card_bij (fun (x : Fin (n + 1)) hx ↦ x.pred (Finset.mem_filter.mp hx).2)
      ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter] at hx
      simp only [restrictPredFin, Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_pred]
      exact hx.1
    · intro x₁ _ x₂ _ h
      exact Fin.pred_inj.mp h
    · intro j hj
      simp only [restrictPredFin, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨j.succ, Finset.mem_filter.mpr ⟨hj, Fin.succ_ne_zero j⟩, Fin.pred_succ j⟩
  rw [hpart, h0, hne]

private def mergeInsertSteps {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α β : Fin ℓ → ℕ) :
    ∀ (n : ℕ) (S : Finset (Fin n)), ℕ → ∀ (steps : List (ColoredStep ℓ)),
      steps.length = S.card → List (ColoredStep ℓ)
  | 0, _, _, _, _ => []
  | n + 1, S, y, steps, hlen =>
    if h0 : 0 ∈ S then
      match hst : steps with
      | [] => []
      | s :: rest =>
        have hlen' : rest.length = (restrictPredFin S).card := by
          have hc := card_restrictPredFin S
          rw [ite_eq_left h0] at hc
          rw [hst, List.length_cons] at hlen
          omega
        s :: mergeInsertSteps hℓ α β n (restrictPredFin S) (motzkinNextHeight y s) rest hlen'
    else
      have hlen' : steps.length = (restrictPredFin S).card := by
        have hc := card_restrictPredFin S
        rw [ite_eq_right h0] at hc
        omega
      extraD0Step hℓ α β y :: mergeInsertSteps hℓ α β n (restrictPredFin S) y steps hlen'

private theorem mergeInsertSteps_length {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α β : Fin ℓ → ℕ) :
    ∀ (n : ℕ) (S : Finset (Fin n)) (y : ℕ) (steps : List (ColoredStep ℓ))
      (hlen : steps.length = S.card),
      (mergeInsertSteps hℓ α β n S y steps hlen).length = n
  | 0, _, _, _, _ => rfl
  | n + 1, S, y, steps, hlen => by
    dsimp only [mergeInsertSteps]
    split_ifs with h0
    · cases steps with
      | nil =>
        have hc := card_restrictPredFin S
        rw [ite_eq_left h0] at hc
        simp only [List.length_nil] at hlen
        omega
      | cons s rest => simp [mergeInsertSteps_length]
    · simp [mergeInsertSteps_length]

private theorem mergeInsertSteps_valid {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α β : Fin ℓ → ℕ) :
    ∀ (n : ℕ) (S : Finset (Fin n)) (y m : ℕ) (steps : List (ColoredStep ℓ))
      (hlen : steps.length = S.card),
      validColoredMotzkinFrom α β y m steps →
        validColoredMotzkinFrom (shiftAlpha0 ℓ α) (shiftAlpha0 ℓ β) y m
          (mergeInsertSteps hℓ α β n S y steps hlen)
  | 0, S, _, _, steps, hlen, hval => by
    have hS : S = ∅ := Subsingleton.elim S ∅
    subst hS
    cases steps with
    | nil => exact hval
    | cons _ _ => simp at hlen
  | n + 1, S, y, m, steps, hlen, hval => by
    dsimp only [mergeInsertSteps]
    split_ifs with h0
    · cases steps with
      | nil =>
        have hc := card_restrictPredFin S
        rw [ite_eq_left h0] at hc
        simp only [List.length_nil] at hlen
        omega
      | cons s rest =>
        cases s with
        | up =>
          exact mergeInsertSteps_valid hℓ α β n (restrictPredFin S) (y + 1) m rest _ hval
        | down i c =>
          rw [validColoredMotzkinFrom_cons_down] at hval ⊢
          obtain ⟨hi, hc, hrest⟩ := hval
          have hc' : c < (MotzkinStep.down i).numColors
              (shiftAlpha0 ℓ α) (shiftAlpha0 ℓ β) (y - i.val) := by
            rw [MotzkinStep.numColors_down_def] at hc ⊢
            split_ifs at hc ⊢ with hlt hy
            · simp only [shiftAlpha0_apply]
              split_ifs <;> omega
            · simp only [shiftAlpha0_apply]
              split_ifs <;> omega
            · exact hc
          exact ⟨hi, hc',
            mergeInsertSteps_valid hℓ α β n (restrictPredFin S) (y - i.val) m rest _ hrest⟩
    · simp only [extraD0Step, d0Step, validColoredMotzkinFrom_cons_down, Fin.val_zero,
        Nat.zero_le, Nat.sub_zero, numColors_d0Step_shiftBoth hℓ α β y,
        Nat.lt_succ_self, true_and]
      exact mergeInsertSteps_valid hℓ α β n (restrictPredFin S) y m steps _ hval

private def splitExtractSteps {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α β : Fin ℓ → ℕ) :
    ∀ (n _y : ℕ) (steps : List (ColoredStep ℓ)),
      steps.length = n →
        (S : Finset (Fin n)) × { orig : List (ColoredStep ℓ) // orig.length = S.card }
  | 0, _, _, _ => ⟨∅, ⟨[], rfl⟩⟩
  | n + 1, _, [], hlen => by simp at hlen
  | n + 1, y, s :: rest, hlen =>
    if s = extraD0Step hℓ α β y then
      let res := splitExtractSteps hℓ α β n y rest (Nat.succ.inj hlen)
      ⟨res.1.image Fin.succ, ⟨res.2.1, by
        rw [res.2.2, Finset.card_image_of_injective _ (Fin.succ_injective n)]⟩⟩
    else
      let res := splitExtractSteps hℓ α β n (motzkinNextHeight y s) rest (Nat.succ.inj hlen)
      ⟨insert 0 (res.1.image Fin.succ),
        ⟨s :: res.2.1, by
          have h0 : (0 : Fin (n + 1)) ∉ res.1.image Fin.succ := by simp
          rw [List.length_cons, Finset.card_insert_of_notMem h0,
            Finset.card_image_of_injective _ (Fin.succ_injective n), res.2.2]⟩⟩

private theorem splitExtractSteps_valid {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α β : Fin ℓ → ℕ) :
    ∀ (n y m : ℕ) (steps : List (ColoredStep ℓ)) (hlen : steps.length = n),
      validColoredMotzkinFrom (shiftAlpha0 ℓ α) (shiftAlpha0 ℓ β) y m steps →
        validColoredMotzkinFrom α β y m (splitExtractSteps hℓ α β n y steps hlen).2.1
  | 0, _, _, steps, hlen, hval => by
    cases steps with
    | nil => exact hval
    | cons _ _ => simp at hlen
  | n + 1, _, _, [], hlen, _ => by simp at hlen
  | n + 1, y, m, s :: rest, hlen, hval => by
    dsimp only [splitExtractSteps]
    by_cases hs : s = extraD0Step hℓ α β y
    · subst hs
      rw [ite_eq_left rfl]
      have h2 := hval.2.2
      simp only [Fin.val_zero, Nat.sub_zero] at h2
      exact splitExtractSteps_valid hℓ α β n y m rest (Nat.succ.inj hlen) h2
    · rw [ite_eq_right hs]
      cases s with
      | up =>
        exact splitExtractSteps_valid hℓ α β n (y + 1) m rest (Nat.succ.inj hlen) hval
      | down i c =>
        rw [validColoredMotzkinFrom_cons_down] at hval ⊢
        obtain ⟨hi, hc, hrest⟩ := hval
        have hc' : c < (MotzkinStep.down i).numColors α β (y - i.val) := by
          by_cases hi0 : i = 0
          · subst hi0
            simp only [Fin.val_zero, Nat.sub_zero, numColors_d0Step_shiftBoth hℓ α β y,
              numColors_d0Step_ab hℓ α β y] at hc ⊢
            have hc_ne : c ≠ if y = 0 then α ⟨0, hℓ⟩ else β ⟨0, hℓ⟩ :=
              fun hca ↦ hs (by simp [extraD0Step, d0Step, hca])
            omega
          · rw [MotzkinStep.numColors_down_def] at hc ⊢
            have hi_ne : i.val ≠ 0 := fun h0 ↦ hi0 (Fin.ext h0)
            split_ifs at hc ⊢ with hlt hy
            · simpa [shiftAlpha0_apply, hi_ne] using hc
            · simpa [shiftAlpha0_apply, hi_ne] using hc
            · exact hc
        exact ⟨hi, hc',
          splitExtractSteps_valid hℓ α β n (y - i.val) m rest (Nat.succ.inj hlen) hrest⟩

private theorem splitExtract_left_inv {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α β : Fin ℓ → ℕ) :
    ∀ (n : ℕ) (S : Finset (Fin n)) (y m : ℕ) (steps : List (ColoredStep ℓ))
      (hlen : steps.length = S.card),
      validColoredMotzkinFrom α β y m steps →
        splitExtractSteps hℓ α β n y (mergeInsertSteps hℓ α β n S y steps hlen)
          (mergeInsertSteps_length hℓ α β n S y steps hlen) = ⟨S, ⟨steps, hlen⟩⟩
  | 0, S, _, _, steps, hlen, _ => by
    have hS : S = ∅ := Subsingleton.elim S ∅
    subst hS
    cases steps with
    | nil => rfl
    | cons _ _ => simp at hlen
  | n + 1, S, y, m, steps, hlen, hval => by
    dsimp only [mergeInsertSteps]
    split_ifs with h0
    · cases steps with
      | nil =>
        have hc := card_restrictPredFin S
        rw [ite_eq_left h0] at hc
        simp only [List.length_nil] at hlen
        omega
      | cons s rest =>
        have hneq : s ≠ extraD0Step hℓ α β y := by
          intro heq
          subst heq
          simp only [extraD0Step, d0Step, validColoredMotzkinFrom_cons_down, Fin.val_zero,
            Nat.sub_zero, numColors_d0Step_ab hℓ α β y] at hval
          exact Nat.lt_irrefl _ hval.2.1
        dsimp only [splitExtractSteps]
        rw [ite_eq_right hneq]
        have hval' : validColoredMotzkinFrom α β (motzkinNextHeight y s) m rest := by
          cases s with
          | up => exact hval
          | down _ _ => exact hval.2.2
        have hlen' : rest.length = (restrictPredFin S).card := by
          have hc := card_restrictPredFin S
          rw [ite_eq_left h0] at hc
          simp only [List.length_cons] at hlen
          omega
        have ih :=
          splitExtract_left_inv hℓ α β n (restrictPredFin S) (motzkinNextHeight y s) m rest
            hlen' hval'
        have hS_eq : insert 0 ((restrictPredFin S).image Fin.succ) = S := by
          ext x
          cases x using Fin.cases with
          | zero => simp [h0]
          | succ j => simp [restrictPredFin]
        set merged := mergeInsertSteps hℓ α β n (restrictPredFin S) (motzkinNextHeight y s)
          rest hlen'
        have hm_len : merged.length = n := mergeInsertSteps_length _ _ _ _ _ _ _ hlen'
        have hS_fst : (splitExtractSteps hℓ α β n (motzkinNextHeight y s) merged hm_len).1 =
            restrictPredFin S := congrArg Sigma.fst ih
        have hS_snd : (splitExtractSteps hℓ α β n (motzkinNextHeight y s) merged hm_len).2.1 =
            rest := congrArg (fun z ↦ z.2.1) ih
        have hS_eq' : insert 0
            ((splitExtractSteps hℓ α β n (motzkinNextHeight y s) merged hm_len).1.image
              Fin.succ) = S := by
          rw [hS_fst, hS_eq]
        refine Sigma.ext hS_eq' ?_
        have heq_sub :
            ∀ (S' : Finset (Fin (n + 1))) (hS' : S' = S)
              (st : { orig : List (ColoredStep ℓ) // orig.length = S'.card }),
              st.1 = s :: rest →
                HEq st (⟨s :: rest, hlen⟩ :
                  { orig : List (ColoredStep ℓ) // orig.length = S.card }) := by
          rintro S' rfl ⟨o, ho⟩ rfl
          rfl
        exact heq_sub _ hS_eq' _ (congrArg (s :: ·) hS_snd)
    · dsimp only [splitExtractSteps]
      rw [ite_eq_left rfl]
      have hlen' : steps.length = (restrictPredFin S).card := by
        have hc := card_restrictPredFin S
        rw [ite_eq_right h0] at hc
        omega
      have ih := splitExtract_left_inv hℓ α β n (restrictPredFin S) y m steps hlen' hval
      have hS_eq : (restrictPredFin S).image Fin.succ = S := by
        ext x
        cases x using Fin.cases with
        | zero => simp [h0]
        | succ j => simp [restrictPredFin]
      set merged := mergeInsertSteps hℓ α β n (restrictPredFin S) y steps hlen'
      have hm_len : merged.length = n := mergeInsertSteps_length _ _ _ _ _ _ _ hlen'
      have hS_fst : (splitExtractSteps hℓ α β n y merged hm_len).1 = restrictPredFin S :=
        congrArg Sigma.fst ih
      have hS_snd : (splitExtractSteps hℓ α β n y merged hm_len).2.1 = steps :=
        congrArg (fun z ↦ z.2.1) ih
      have hS_eq' : (splitExtractSteps hℓ α β n y merged hm_len).1.image Fin.succ = S := by
        rw [hS_fst, hS_eq]
      refine Sigma.ext hS_eq' ?_
      have heq_sub :
          ∀ (S' : Finset (Fin (n + 1))) (hS' : S' = S)
            (st : { orig : List (ColoredStep ℓ) // orig.length = S'.card }),
            st.1 = steps →
              HEq st (⟨steps, hlen⟩ :
                { orig : List (ColoredStep ℓ) // orig.length = S.card }) := by
        rintro S' rfl ⟨o, ho⟩ rfl
        rfl
      exact heq_sub _ hS_eq' _ hS_snd

private theorem splitExtract_right_inv {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α β : Fin ℓ → ℕ) :
    ∀ (n y : ℕ) (steps : List (ColoredStep ℓ)) (hlen : steps.length = n),
      let res := splitExtractSteps hℓ α β n y steps hlen
      mergeInsertSteps hℓ α β n res.1 y res.2.1 res.2.2 = steps
  | 0, _, steps, hlen => by
    cases steps with
    | nil => rfl
    | cons _ _ => simp at hlen
  | n + 1, _, [], hlen => by simp at hlen
  | n + 1, y, s :: rest, hlen => by
    dsimp only [splitExtractSteps]
    by_cases hs : s = extraD0Step hℓ α β y
    · subst hs
      rw [ite_eq_left rfl]
      have h0 : (0 : Fin (n + 1)) ∉
          (splitExtractSteps hℓ α β n y rest (Nat.succ.inj hlen)).1.image Fin.succ := by simp
      have hres : restrictPredFin
            ((splitExtractSteps hℓ α β n y rest (Nat.succ.inj hlen)).1.image Fin.succ) =
          (splitExtractSteps hℓ α β n y rest (Nat.succ.inj hlen)).1 := by
        ext j; simp [restrictPredFin]
      have ih := splitExtract_right_inv hℓ α β n y rest (Nat.succ.inj hlen)
      dsimp only [mergeInsertSteps]
      rw [dite_eq_right h0]
      congr 1
      have hgen : ∀ (S₁ S₂ : Finset (Fin n)) (h12 : S₁ = S₂) (st : List (ColoredStep ℓ))
          (hl₁ : st.length = S₁.card) (hl₂ : st.length = S₂.card),
          mergeInsertSteps hℓ α β n S₁ y st hl₁ = mergeInsertSteps hℓ α β n S₂ y st hl₂ := by
        intro S₁ S₂ h12; subst h12; intros; rfl
      exact (hgen _ _ hres _ _ _).trans ih
    · rw [ite_eq_right hs]
      have h0 : (0 : Fin (n + 1)) ∈ insert 0
            ((splitExtractSteps hℓ α β n (motzkinNextHeight y s) rest
              (Nat.succ.inj hlen)).1.image Fin.succ) :=
        Finset.mem_insert_self _ _
      have hres : restrictPredFin (insert 0
            ((splitExtractSteps hℓ α β n (motzkinNextHeight y s) rest
              (Nat.succ.inj hlen)).1.image Fin.succ)) =
          (splitExtractSteps hℓ α β n (motzkinNextHeight y s) rest (Nat.succ.inj hlen)).1 := by
        ext j; simp [restrictPredFin]
      have ih :=
        splitExtract_right_inv hℓ α β n (motzkinNextHeight y s) rest (Nat.succ.inj hlen)
      dsimp only [mergeInsertSteps]
      rw [dite_eq_left h0]
      congr 1
      have hgen : ∀ (S₁ S₂ : Finset (Fin n)) (h12 : S₁ = S₂) (st : List (ColoredStep ℓ))
          (hl₁ : st.length = S₁.card) (hl₂ : st.length = S₂.card),
          mergeInsertSteps hℓ α β n S₁ (motzkinNextHeight y s) st hl₁ =
            mergeInsertSteps hℓ α β n S₂ (motzkinNextHeight y s) st hl₂ := by
        intro S₁ S₂ h12; subst h12; intros; rfl
      exact (hgen _ _ hres _ _ _).trans ih

/-- For `1 ≤ ℓ`, selecting a subset `S : Finset (Fin n)` of positions for an `(α, β)`-colored
Motzkin path of length `S.card` and height `m` and filling the remaining `n - S.card`
positions with extra-color `D_0` steps yields an equivalence
$\bigsqcup_{S \subseteq \{0,\dots,n-1\}} \mathcal{M}_{|S|, m}^\ell(\vec{\alpha}, \vec{\beta})
\simeq \mathcal{M}_{n, m}^\ell(\vec{\alpha} + \hat{e}_1, \vec{\beta} + \hat{e}_1)$. -/
noncomputable def binomialTransformEquiv {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α β : Fin ℓ → ℕ) (n m : ℕ) :
    (Σ S : Finset (Fin n), ColoredMotzkinPath ℓ α β S.card m) ≃
      ColoredMotzkinPath ℓ (shiftAlpha0 ℓ α) (shiftAlpha0 ℓ β) n m where
  toFun x :=
    ⟨mergeInsertSteps hℓ α β n x.1 0 x.2.steps x.2.length_steps,
      mergeInsertSteps_length hℓ α β n x.1 0 x.2.steps x.2.length_steps,
      mergeInsertSteps_valid hℓ α β n x.1 0 m x.2.steps x.2.length_steps x.2.valid⟩
  invFun Q :=
    let res := splitExtractSteps hℓ α β n 0 Q.steps Q.length_steps
    ⟨res.1,
      ⟨res.2.1, res.2.2,
        splitExtractSteps_valid hℓ α β n 0 m Q.steps Q.length_steps Q.valid⟩⟩
  left_inv x := by
    rcases x with ⟨S, ⟨steps, hlen, hval⟩⟩
    have hli := splitExtract_left_inv hℓ α β n S 0 m steps hlen hval
    have hS : (splitExtractSteps hℓ α β n 0
        (mergeInsertSteps hℓ α β n S 0 steps hlen) _).1 = S := congrArg Sigma.fst hli
    have hst : (splitExtractSteps hℓ α β n 0
        (mergeInsertSteps hℓ α β n S 0 steps hlen) _).2.1 = steps :=
      congrArg (fun z ↦ z.2.1) hli
    refine Sigma.ext hS ?_
    have heq_path :
        ∀ (S' : Finset (Fin n)) (hS' : S' = S) (P : ColoredMotzkinPath ℓ α β S'.card m),
          P.steps = steps →
            HEq P (⟨steps, hlen, hval⟩ : ColoredMotzkinPath ℓ α β S.card m) := by
      rintro S' rfl ⟨s, hl, hv⟩ rfl
      rfl
    exact heq_path _ hS _ hst
  right_inv Q := by
    ext1
    exact splitExtract_right_inv hℓ α β n 0 Q.steps Q.length_steps

/-- Combinatorial binomial transform identity: for `1 ≤ ℓ`,
$\sum_{i=0}^n \binom{n}{i} M_{i, m}^\ell(\vec{\alpha}, \vec{\beta}) =
M_{n, m}^\ell(\vec{\alpha} + \hat{e}_1, \vec{\beta} + \hat{e}_1)$. -/
theorem sum_choose_mul_coloredMotzkinCount {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α β : Fin ℓ → ℕ) (n m : ℕ) :
    (∑ i ∈ Finset.range (n + 1), n.choose i * coloredMotzkinCount ℓ α β i m) =
      coloredMotzkinCount ℓ (shiftAlpha0 ℓ α) (shiftAlpha0 ℓ β) n m := by
  have hcard := Fintype.card_congr (binomialTransformEquiv hℓ α β n m)
  rw [Fintype.card_sigma] at hcard
  simp only [← coloredMotzkinCount_def] at hcard
  rw [← hcard, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
    (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      simpa using Finset.card_le_univ S)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpow : (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = i) =
      Finset.powersetCard i Finset.univ := by
    ext S; simp [Finset.mem_powersetCard]
  have hfib : (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = i).card = n.choose i := by
    rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hcongr : (∑ S ∈ Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = i,
        coloredMotzkinCount ℓ α β S.card m) =
      ∑ _ ∈ Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = i,
        coloredMotzkinCount ℓ α β i m :=
    Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
  rw [hcongr, Finset.sum_const, hfib, smul_eq_mul]

private theorem motzkinASeries_shiftAlpha0 (R : Type*) [Semiring R] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (β : Fin ℓ → ℕ) :
    motzkinASeries R ℓ (shiftAlpha0 ℓ β) = motzkinASeries R ℓ β + PowerSeries.X := by
  ext j
  rw [map_add, coeff_motzkinASeries, coeff_motzkinASeries, PowerSeries.coeff_X]
  rcases j with _ | _ | k
  · simp
  · have hlt : (0 : ℕ) < ℓ := Nat.succ_le_iff.mp hℓ
    simp only [one_ne_zero, ↓reduceIte, zero_add, Nat.sub_self, hlt, ↓reduceDIte,
      shiftAlpha0_apply, Nat.cast_add, Nat.cast_one]
  · have hk_ne2 : k + 2 ≠ 1 := by omega
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      ite_eq_right hk_ne2, add_zero]
    split_ifs with hk
    · simp [shiftAlpha0_apply]
    · rfl
    · rfl

private theorem motzkinZSeries_shiftAlpha0 (R : Type*) [Semiring R] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (α : Fin ℓ → ℕ) :
    motzkinZSeries R ℓ (shiftAlpha0 ℓ α) = motzkinZSeries R ℓ α + 1 := by
  ext j
  rw [map_add, coeff_motzkinZSeries, coeff_motzkinZSeries, PowerSeries.coeff_one]
  rcases j with _ | k
  · have hlt : (0 : ℕ) < ℓ := Nat.succ_le_iff.mp hℓ
    simp only [hlt, ↓reduceDIte, shiftAlpha0_apply, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero]
    split_ifs with hk
    · simp [shiftAlpha0_apply]
    · rfl
    · rfl

/-- Riordan group action of Pascal's array: for `1 ≤ ℓ`, left-multiplying the `(α, β)`-colored
Motzkin Riordan array by Pascal's array $\mathcal{R}(1/(1-t), t/(1-t))$ produces the
`(α + e₁, β + e₁)`-colored Motzkin Riordan array. -/
theorem pascalArray_mul_motzkinRiordanArray (R : Type*) [CommRing R] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (α β : Fin ℓ → ℕ) :
    RiordanArray.map (Int.castRingHom R) RiordanArray.pascalArray *
        motzkinRiordanArray R ℓ α β =
      motzkinRiordanArray R ℓ (shiftAlpha0 ℓ α) (shiftAlpha0 ℓ β) := by
  set P := RiordanArray.map (Int.castRingHom R) RiordanArray.pascalArray
  set D := motzkinRiordanArray R ℓ α β
  set D' := motzkinRiordanArray R ℓ (shiftAlpha0 ℓ α) (shiftAlpha0 ℓ β)
  have hPa : P.h.aSeries = 1 + PowerSeries.X := by
    refine (TauCeti.FormalCoordinate.aSeries_unique_of_subst ?_).symm
    have hsub := congrArg (PowerSeries.map (Int.castRingHom R))
      RiordanArray.pascalArray.h.X_mul_aSeries_subst
    rw [RiordanArray.aSeries_pascalArray, map_mul, PowerSeries.map_X,
      ← TauCeti.FormalCoordinate.substAlgEquiv_apply,
      TauCeti.FormalCoordinate.map_substAlgEquiv,
      TauCeti.FormalCoordinate.substAlgEquiv_apply, map_add, map_one, PowerSeries.map_X,
      ← TauCeti.FormalCoordinate.toPowerSeries_map] at hsub
    exact hsub
  have hPz : P.zSeries = 1 := by
    refine (RiordanArray.zSeries_unique_of_recurrence fun n ↦ ?_).symm
    rw [Finset.sum_eq_single 0]
    · rw [PowerSeries.coeff_one, ite_eq_left rfl, one_mul]
      dsimp only [P]
      rw [RiordanArray.entry_map, RiordanArray.entry_map, RiordanArray.entry_pascalArray,
        RiordanArray.entry_pascalArray, Nat.choose_zero_right, Nat.choose_zero_right]
    · intro j _ hj
      simp [PowerSeries.coeff_one, hj]
    · intro h0
      simp at h0
  have hh_a : (P * D).h.aSeries = D'.h.aSeries := by
    rw [RiordanArray.h_mul, TauCeti.FormalCoordinate.aSeries_mul, hPa,
      subst_add D.h⁻¹.hasSubst, PowerSeries.subst_one, subst_X D.h⁻¹.hasSubst,
      mul_add, mul_one, mul_comm D.h.aSeries, D.h.toPowerSeries_inv_mul_aSeries]
    dsimp only [D, D']
    rw [motzkinRiordanArray_def, motzkinRiordanArray_def,
      RiordanArray.aSeries_ofAZSequences, RiordanArray.aSeries_ofAZSequences]
    exact (motzkinASeries_shiftAlpha0 R hℓ β).symm
  have hh : (P * D).h = D'.h :=
    TauCeti.FormalCoordinate.ofASeriesEquiv.symm.injective (Subtype.ext hh_a)
  have hz : (P * D).zSeries = D'.zSeries := by
    have hd0 : PowerSeries.constantCoeff D.d = 1 := by
      dsimp only [D]
      rw [motzkinRiordanArray_def, RiordanArray.constantCoeff_d_ofAZSequences, Units.val_one]
    have hinv_subst : ((D.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧).subst D.h⁻¹.toPowerSeries =
        1 - D.h⁻¹.toPowerSeries * D.zSeries := by
      have hmul : (((D.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧).subst D.h⁻¹.toPowerSeries) *
            D.d.subst D.h⁻¹.toPowerSeries = 1 := by
        rw [← subst_mul D.h⁻¹.hasSubst, ← RiordanArray.val_dUnit D, Units.inv_mul]
        exact PowerSeries.subst_one _
      have hd_sub := congrArg (PowerSeries.subst D.h⁻¹.toPowerSeries)
        D.d_mul_one_sub_X_mul_zSeries_subst
      rw [hd0, map_one, PowerSeries.subst_one,
        subst_mul D.h⁻¹.hasSubst, subst_sub D.h⁻¹.hasSubst, PowerSeries.subst_one,
        subst_mul D.h⁻¹.hasSubst, subst_X D.h⁻¹.hasSubst,
        TauCeti.FormalCoordinate.subst_subst D.h D.h⁻¹ D.zSeries, mul_inv_cancel,
        TauCeti.FormalCoordinate.toPowerSeries_one, X_subst] at hd_sub
      have h1 := congrArg (((D.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧).subst D.h⁻¹.toPowerSeries * ·) hd_sub
      rw [← mul_assoc, hmul, one_mul, mul_one] at h1
      exact h1.symm
    rw [RiordanArray.zSeries_mul, hd0, map_one, hPz, hPa, one_mul, one_mul, hinv_subst,
      subst_add D.h⁻¹.hasSubst, PowerSeries.subst_one, subst_X D.h⁻¹.hasSubst]
    dsimp only [D, D']
    rw [motzkinRiordanArray_def, motzkinRiordanArray_def,
      RiordanArray.zSeries_ofAZSequences, RiordanArray.zSeries_ofAZSequences,
      motzkinZSeries_shiftAlpha0 R hℓ α]
    ring
  ext1
  · rw [RiordanArray.d_eq_C_mul_inv_one_sub_X_mul_zSeries (P * D),
      RiordanArray.d_eq_C_mul_inv_one_sub_X_mul_zSeries D', hh, hz]
    have hc1 : PowerSeries.constantCoeff (P * D).d = 1 := by
      rw [RiordanArray.d_mul, map_mul,
        TauCeti.FormalCoordinate.constantCoeff_subst_toPowerSeries]
      have hDd : PowerSeries.constantCoeff D.d = 1 := by
        dsimp only [D]
        rw [motzkinRiordanArray_def, RiordanArray.constantCoeff_d_ofAZSequences, Units.val_one]
      have hPd : PowerSeries.constantCoeff P.d = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, RiordanArray.d_map,
          PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          ← RiordanArray.entry_zero_zero, RiordanArray.entry_pascalArray]
        simp
      rw [hPd, hDd, mul_one]
    have hc2 : PowerSeries.constantCoeff D'.d = 1 := by
      dsimp only [D']
      rw [motzkinRiordanArray_def, RiordanArray.constantCoeff_d_ofAZSequences, Units.val_one]
    rw [hc1, hc2]
  · exact hh

/-- Ring-valued binomial transform identity: for `1 ≤ ℓ` and any commutative ring `R`,
$\sum_{i=0}^n \binom{n}{i} M_{i, m}^\ell(\vec{\alpha}, \vec{\beta}) =
M_{n, m}^\ell(\vec{\alpha} + \hat{e}_1, \vec{\beta} + \hat{e}_1)$ in `R`. -/
theorem sum_choose_mul_coloredMotzkinCount_cast (R : Type*) [CommRing R] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (α β : Fin ℓ → ℕ) (n m : ℕ) :
    (∑ i ∈ Finset.range (n + 1),
        (n.choose i : R) * (coloredMotzkinCount ℓ α β i m : R)) =
      (coloredMotzkinCount ℓ (shiftAlpha0 ℓ α) (shiftAlpha0 ℓ β) n m : R) := by
  have he := congrArg (fun D ↦ D.entry n m) (pascalArray_mul_motzkinRiordanArray R hℓ α β)
  rw [RiordanArray.entry_mul, ← coloredMotzkinCount_eq_riordanArray_entry] at he
  simpa only [RiordanArray.entry_map, RiordanArray.entry_pascalArray, map_natCast,
    ← coloredMotzkinCount_eq_riordanArray_entry] using he

end Papers.arxiv_2012_14947
