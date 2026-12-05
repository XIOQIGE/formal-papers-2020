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

public import Papers.arxiv_2012_14947.GeneralizedKDyck
public import Papers.arxiv_2012_14947.MotzkinTransforms

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized $k$-Dyck Path Bijection with Colored Motzkin Paths and Row Sums

This module formalizes the explicit step-block bijection and maximal-depth row-sum identity of
Subsection 3.1 of *Colored Motzkin Paths of Higher Order* (`arXiv:2012.14947`), together with an
explicit counterexample and sharp repair for Corollary 3.4.

## Main declarations

- `kDyckAlpha`, `kDyckBeta`, `expandColoredStep`, `expandColoredSteps`,
  `kDyckEquivColoredMotzkin`, `kDyckCount_eq_coloredMotzkinCount`: explicit step-block bijection
  $\mathcal{M}_{n,m}^{k-1}(\vec{\alpha}, \vec{\beta}) \simeq \mathcal{D}_{n,m}^{k,a}$ and
  enumeration $D_{n,m}^{k,a} = M_{n,m}^{k-1}(\vec{\alpha}, \vec{\beta})$ for `2 ≤ k` and
  `a ≤ k - 1`.
- `sum_kDyckCount_top_eq_coloredMotzkinCount`: sharp repaired row-sum identity
  $\sum_{m=0}^n D_{n,m}^{k, k - 1} = M_{n,0}^{k-1}(\vec{\alpha}', \vec{\beta})$ via
  `sum_coloredMotzkinCount_eq_shiftAlpha0` and `shiftAlpha0`.
- `erratum_cor_3_4_counterexample`: explicit counterexample at `k = 2`, `n = 3` showing that
  $\sum_{m=0}^3 D_{3,m}^{2,1} = 35 \ne M_{3,m}^1((3), (3))$ for every `m : ℕ`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2012.14947`), Subsection
:
- Corollary : `kDyckAlpha`, `kDyckBeta`,
  `expandColoredStep`, `expandColoredSteps`, `kDyckEquivColoredMotzkin`,
  `kDyckCount_eq_coloredMotzkinCount`.
- Corollary : `sum_kDyckCount_top_eq_coloredMotzkinCount`,
  `erratum_cor_3_4_counterexample`.

## Formalization Notes

In Corollary  of `arXiv:2012.14947`, the stated identity
$\sum_{m=0}^n D_{n,m}^{k, k-1} = M_{n,m}^{k-1}(\vec{\alpha}, \vec{\alpha})$ has two slips: the
height index on the right-hand side is $0$ rather than a free $m$, and only the ground-level
tuple shifts by $\hat{e}_1$ while the interior tuple remains $\vec{\beta}$ (not $\vec{\alpha}$).
`sum_kDyckCount_top_eq_coloredMotzkinCount` proves the sharp corrected formula, and
`erratum_cor_3_4_counterexample` refutes the printed formula at `k = 2`, `n = 3` for all `m`.
-/

public section

namespace Papers.arxiv_2012_14947

open Finset

/-! ### Explicit Step-Block Bijection with Colored Motzkin Paths -/

/-- Boundary color tuple $\vec{\alpha}$ for order-$(k - 1)$ Motzkin paths corresponding to
depth-$a$ generalized $k$-Dyck paths: $\alpha_i = \binom{k}{i + 1} - \binom{k - 1 - a}{i + 1}$. -/
def kDyckAlpha (k a : ℕ) : Fin (k - 1) → ℕ :=
  fun i ↦ Nat.choose k (i.val + 1) - Nat.choose (k - 1 - a) (i.val + 1)

@[simp]
theorem kDyckAlpha_apply (k a : ℕ) (i : Fin (k - 1)) :
    kDyckAlpha k a i = Nat.choose k (i.val + 1) - Nat.choose (k - 1 - a) (i.val + 1) := by
  unfold kDyckAlpha
  rfl

/-- Interior color tuple $\vec{\beta}$ for order-$(k - 1)$ Motzkin paths corresponding to
depth-$a$ generalized $k$-Dyck paths: $\beta_i = \binom{k}{i + 1}$. -/
def kDyckBeta (k : ℕ) : Fin (k - 1) → ℕ :=
  fun i ↦ Nat.choose k (i.val + 1)

@[simp]
theorem kDyckBeta_apply (k : ℕ) (i : Fin (k - 1)) :
    kDyckBeta k i = Nat.choose k (i.val + 1) := by
  unfold kDyckBeta
  rfl

private theorem kDyck_numColors_succ {k : ℕ} (a : ℕ) (hk : 2 ≤ k) (i : Fin ((k - 1) + 1))
    (m : ℕ) :
    (MotzkinStep.down i).numColors (kDyckAlpha k a) (kDyckBeta k) (m + 1) =
      Nat.choose k (i.val + 1) := by
  rw [MotzkinStep.numColors_down_def]
  by_cases hi : i.val < k - 1
  · rw [dite_eq_left hi, ite_eq_right (Nat.succ_ne_zero m), kDyckBeta_apply]
  · have hik : i.val + 1 = k := by omega
    rw [dite_eq_right hi, hik, Nat.choose_self]

private theorem kDyck_numColors_zero {k a : ℕ} (hk : 2 ≤ k) (ha : a ≤ k - 1)
    (i : Fin ((k - 1) + 1)) :
    (MotzkinStep.down i).numColors (kDyckAlpha k a) (kDyckBeta k) 0 =
      Nat.choose k (i.val + 1) - Nat.choose (k - 1 - a) (i.val + 1) := by
  rw [MotzkinStep.numColors_down_def]
  by_cases hi : i.val < k - 1
  · rw [dite_eq_left hi, ite_eq_left rfl, kDyckAlpha_apply]
  · have hik : i.val + 1 = k := by omega
    rw [dite_eq_right hi, hik, Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega), Nat.sub_zero]

/-- Explicit length-`k` block in $\{U, D_{k-1}\}^k$ replacing a single colored step of an
order-$(k - 1)$ Motzkin path when its right endpoint has height `y_next`. -/
noncomputable def expandColoredStep (k a : ℕ) (hk : 1 ≤ k) (ha : a ≤ k - 1) (y_next : ℕ) :
    ColoredStep (k - 1) → List Bool
  | .up => List.replicate k true
  | .down i c =>
    if y_next = 0 then
      if hc : c < Nat.choose k (i.val + 1) - Nat.choose (k - 1 - a) (i.val + 1) then
        ((validZeroBlockEquiv k a (i.val + 1) hk ha).symm ⟨c, hc⟩).1
      else List.replicate k false
    else
      if hc : c < Nat.choose k (i.val + 1) then
        ((binaryBlockEquiv k (i.val + 1)).symm ⟨c, hc⟩).1
      else List.replicate k false

/-- Step-by-step expansion of a colored step sequence starting at height `y` into a generalized
$k$-Dyck step sequence. -/
noncomputable def expandColoredSteps (k a : ℕ) (hk : 1 ≤ k) (ha : a ≤ k - 1) :
    ℕ → List (ColoredStep (k - 1)) → List Bool
  | _, [] => []
  | y, .up :: rest =>
    expandColoredStep k a hk ha (y + 1) .up ++ expandColoredSteps k a hk ha (y + 1) rest
  | y, .down i c :: rest =>
    expandColoredStep k a hk ha (y - i.val) (.down i c) ++
      expandColoredSteps k a hk ha (y - i.val) rest

private noncomputable def collapseKDyckBlock (k a : ℕ) (hk : 2 ≤ k) (ha : a ≤ k - 1)
    (y : ℕ) (blk : List Bool) (hlen : blk.length = k) : ColoredStep (k - 1) :=
  if hj0 : blk.count false = 0 then
    .up
  else
    let i : Fin ((k - 1) + 1) := ⟨blk.count false - 1, by
      have : blk.count false ≤ k := hlen ▸ List.count_le_length
      omega⟩
    have hcnt : blk.count false = i.val + 1 := (Nat.succ_pred_eq_of_ne_zero hj0).symm
    if y - i.val = 0 then
      if hnosuf : ¬ (List.replicate (a + 1) true <:+ blk) then
        .down i ((validZeroBlockEquiv k a (i.val + 1) (by omega) ha
          ⟨blk, hlen, hcnt, hnosuf⟩).val)
      else
        .down i 0
    else
      .down i ((binaryBlockEquiv k (i.val + 1) ⟨blk, hlen, hcnt⟩).val)

private noncomputable def collapseKDyckSteps (k a : ℕ) (hk : 2 ≤ k) (ha : a ≤ k - 1) :
    ℕ → ℕ → List Bool → List (ColoredStep (k - 1))
  | 0, _, _ => []
  | n + 1, y, l =>
    let blk := l.take k
    let rest := l.drop k
    if hlen : blk.length = k then
      let step := collapseKDyckBlock k a hk ha y blk hlen
      step :: collapseKDyckSteps k a hk ha n (motzkinNextHeight y step) rest
    else []

private theorem validZeroBlockEquiv_val_congr {k a j₁ j₂ : ℕ} (hk : 1 ≤ k) (ha : a ≤ k - 1)
    (hj : j₁ = j₂) (w₁ : ValidZeroBlock k a j₁) (w₂ : ValidZeroBlock k a j₂) (hw : w₁.1 = w₂.1) :
    (validZeroBlockEquiv k a j₁ hk ha w₁).val =
      (validZeroBlockEquiv k a j₂ hk ha w₂).val := by
  subst hj
  congr 2
  exact Subtype.ext hw

private theorem binaryBlockEquiv_val_congr {k j₁ j₂ : ℕ} (hj : j₁ = j₂)
    (w₁ : BinaryBlock k j₁) (w₂ : BinaryBlock k j₂) (hw : w₁.1 = w₂.1) :
    (binaryBlockEquiv k j₁ w₁).val = (binaryBlockEquiv k j₂ w₂).val := by
  subst hj
  congr 2
  exact Subtype.ext hw

private theorem collapseKDyckBlock_replicate_true {k a : ℕ} (hk : 2 ≤ k) (ha : a ≤ k - 1)
    (y : ℕ) (hlen : (List.replicate k true).length = k) :
    collapseKDyckBlock k a hk ha y (List.replicate k true) hlen = .up := by
  have hcnt0 : (List.replicate k true).count false = 0 := by
    rw [List.count_replicate]
    simp
  simp [collapseKDyckBlock, hcnt0]

private theorem collapseKDyckBlock_validZero {k a : ℕ} (hk : 2 ≤ k) (ha : a ≤ k - 1)
    (y : ℕ) (i : Fin ((k - 1) + 1)) (hy0 : y - i.val = 0)
    (w : ValidZeroBlock k a (i.val + 1)) :
    collapseKDyckBlock k a hk ha y w.1 w.2.1 =
      .down i ((validZeroBlockEquiv k a (i.val + 1) (by omega) ha w).val) := by
  have hcnt : w.1.count false = i.val + 1 := w.2.2.1
  have hcnt_ne : w.1.count false ≠ 0 := by omega
  have hnosuf : ¬ (List.replicate (a + 1) true <:+ w.1) := w.2.2.2
  have hfin : (⟨w.1.count false - 1, by
      have hi_lt : i.val < (k - 1) + 1 := i.isLt
      omega⟩ : Fin ((k - 1) + 1)) = i :=
    Fin.ext (by change w.1.count false - 1 = i.val; omega)
  have hsub0 : y - (⟨w.1.count false - 1, by
      have hi_lt : i.val < (k - 1) + 1 := i.isLt
      omega⟩ : Fin ((k - 1) + 1)).val = 0 := by
    rw [hfin, hy0]
  simp only [collapseKDyckBlock, dite_eq_right hcnt_ne, ite_eq_left hsub0, dite_eq_left hnosuf]
  refine congrArg₂ ColoredStep.down hfin ?_
  exact validZeroBlockEquiv_val_congr (by omega) ha (by omega) _ w rfl

private theorem collapseKDyckBlock_binary {k a : ℕ} (hk : 2 ≤ k) (ha : a ≤ k - 1)
    (y : ℕ) (i : Fin ((k - 1) + 1)) (hy0 : y - i.val ≠ 0)
    (w : BinaryBlock k (i.val + 1)) :
    collapseKDyckBlock k a hk ha y w.1 w.2.1 =
      .down i ((binaryBlockEquiv k (i.val + 1) w).val) := by
  have hcnt : w.1.count false = i.val + 1 := w.2.2
  have hcnt_ne : w.1.count false ≠ 0 := by omega
  have hfin : (⟨w.1.count false - 1, by
      have hi_lt : i.val < (k - 1) + 1 := i.isLt
      omega⟩ : Fin ((k - 1) + 1)) = i :=
    Fin.ext (by change w.1.count false - 1 = i.val; omega)
  have hsub_ne : y - (⟨w.1.count false - 1, by
      have hi_lt : i.val < (k - 1) + 1 := i.isLt
      omega⟩ : Fin ((k - 1) + 1)).val ≠ 0 := by
    rw [hfin]
    exact hy0
  simp only [collapseKDyckBlock, dite_eq_right hcnt_ne, ite_eq_right hsub_ne]
  refine congrArg₂ ColoredStep.down hfin ?_
  exact binaryBlockEquiv_val_congr (by omega) _ w rfl

private theorem expandColoredSteps_valid {k a : ℕ} (hk : 2 ≤ k) (ha : a ≤ k - 1)
    (steps : List (ColoredStep (k - 1))) :
    ∀ y m : ℕ, validColoredMotzkinFrom (kDyckAlpha k a) (kDyckBeta k) y m steps →
      (expandColoredSteps k a (by omega) ha y steps).length = k * steps.length ∧
        validKDyckFrom k (k * y + a) (k * m + a)
          (expandColoredSteps k a (by omega) ha y steps) := by
  induction steps with
  | nil =>
    intro y m hval
    simp only [validColoredMotzkinFrom_nil] at hval
    subst hval
    simp [expandColoredSteps]
  | cons s rest ih =>
    intro y m hval
    cases s with
    | up =>
      obtain ⟨hlen, hv⟩ := ih (y + 1) m hval
      simp only [expandColoredSteps, expandColoredStep, List.length_append, List.length_replicate,
        List.length_cons, validKDyckFrom_append_iff]
      refine ⟨by ring_nf at hlen ⊢; omega, ?_⟩
      have hrep : ∀ r h : ℕ, validKDyckFrom k h (h + r) (List.replicate r true) := by
        intro r
        induction r with
        | zero => intro h; simp
        | succ r ihr =>
          intro h
          have := ihr (h + 1)
          rwa [Nat.add_right_comm] at this
      have hend : kDyckEndHeight k (k * y + a) (List.replicate k true) = k * (y + 1) + a := by
        rw [kDyckEndHeight_eq_of_valid k _ (by
          have := hrep k (k * y + a)
          have hmul : k * y + a + k = k * (y + 1) + a := by ring
          rwa [hmul] at this)]
      rw [hend]
      refine ⟨?_, hv⟩
      have := hrep k (k * y + a)
      have hmul : k * y + a + k = k * (y + 1) + a := by ring
      rwa [hmul] at this
    | down i c =>
      simp only [validColoredMotzkinFrom_cons_down] at hval
      obtain ⟨hi, hc, hrest⟩ := hval
      obtain ⟨hlen, hv⟩ := ih (y - i.val) m hrest
      simp only [expandColoredSteps, List.length_append, List.length_cons]
      by_cases hy0 : y - i.val = 0
      · rw [hy0, kDyck_numColors_zero hk ha i] at hc
        have hexp : expandColoredStep k a (by omega) ha (y - i.val) (.down i c) =
            ((validZeroBlockEquiv k a (i.val + 1) (by omega) ha).symm ⟨c, hc⟩).1 := by
          simp only [expandColoredStep, ite_eq_left hy0, dite_eq_left hc]
        let w := (validZeroBlockEquiv k a (i.val + 1) (by omega) ha).symm ⟨c, hc⟩
        have hyi : y = i.val := by omega
        have hb0 := (validKDyckFrom_block_zero_iff hk ha (by omega : 1 ≤ i.val + 1)
          w.2.1 w.2.2.1).mpr w.2.2.2
        have hb : validKDyckFrom k (k * y + a) a w.1 := by
          rw [hyi]
          simpa only [Nat.add_sub_cancel] using hb0
        have hend : kDyckEndHeight k (k * y + a) w.1 = k * (y - i.val) + a := by
          rw [hy0, mul_zero, zero_add]
          exact kDyckEndHeight_eq_of_valid k w.1 hb
        rw [hexp]
        refine ⟨by change w.1.length + _ = _; rw [w.2.1, hlen]; ring, ?_⟩
        rw [validKDyckFrom_append_iff, hend]
        refine ⟨?_, hv⟩
        rw [hy0, mul_zero, zero_add]
        exact hb
      · have hypos : 1 ≤ y - i.val := by omega
        have hcol := kDyck_numColors_succ a hk i (y - i.val - 1)
        have hsub1 : y - i.val - 1 + 1 = y - i.val := Nat.sub_add_cancel hypos
        rw [hsub1] at hcol
        rw [hcol] at hc
        have hexp : expandColoredStep k a (by omega) ha (y - i.val) (.down i c) =
            ((binaryBlockEquiv k (i.val + 1)).symm ⟨c, hc⟩).1 := by
          simp only [expandColoredStep, ite_eq_right hy0, dite_eq_left hc]
        let w := (binaryBlockEquiv k (i.val + 1)).symm ⟨c, hc⟩
        have hb := validKDyckFrom_block_of_pos hk a (y - i.val) hypos w.2.1
        rw [w.2.2] at hb
        have hstart : k * (y - i.val - 1 + (i.val + 1)) + a = k * y + a := by
          have : y - i.val - 1 + (i.val + 1) = y := by omega
          rw [this]
        rw [hstart] at hb
        have hend : kDyckEndHeight k (k * y + a) w.1 = k * (y - i.val) + a :=
          kDyckEndHeight_eq_of_valid k w.1 hb
        rw [hexp]
        refine ⟨by change w.1.length + _ = _; rw [w.2.1, hlen]; ring, ?_⟩
        rw [validKDyckFrom_append_iff, hend]
        exact ⟨hb, hv⟩

private theorem collapse_expandColoredSteps {k a : ℕ} (hk : 2 ≤ k) (ha : a ≤ k - 1)
    (steps : List (ColoredStep (k - 1))) :
    ∀ y m : ℕ, validColoredMotzkinFrom (kDyckAlpha k a) (kDyckBeta k) y m steps →
      collapseKDyckSteps k a hk ha steps.length y
        (expandColoredSteps k a (by omega) ha y steps) = steps := by
  induction steps with
  | nil => intro _ _ _; rfl
  | cons s rest ih =>
    intro y m hval
    cases s with
    | up =>
      have hlen_rep : (List.replicate k true).length = k := List.length_replicate
      have htake : (expandColoredStep k a (by omega) ha (y + 1) .up ++
          expandColoredSteps k a (by omega) ha (y + 1) rest).take k =
          List.replicate k true := by
        simp only [expandColoredStep]
        exact List.take_left' hlen_rep
      have hdrop : (expandColoredStep k a (by omega) ha (y + 1) .up ++
          expandColoredSteps k a (by omega) ha (y + 1) rest).drop k =
          expandColoredSteps k a (by omega) ha (y + 1) rest := by
        simp only [expandColoredStep]
        exact List.drop_left' hlen_rep
      dsimp only [List.length_cons, collapseKDyckSteps, expandColoredSteps]
      have hlen_take : ((expandColoredStep k a (by omega) ha (y + 1) .up ++
          expandColoredSteps k a (by omega) ha (y + 1) rest).take k).length = k := by
        rw [htake, hlen_rep]
      rw [dite_eq_left hlen_take]
      have hblk : ∀ (blk : List Bool) (hl : blk.length = k), blk = List.replicate k true →
          collapseKDyckBlock k a hk ha y blk hl = .up := by
        rintro blk hl rfl
        exact collapseKDyckBlock_replicate_true hk ha y hl
      have hstep_eq : collapseKDyckBlock k a hk ha y _ hlen_take = .up :=
        hblk _ hlen_take htake
      rw [hstep_eq, hdrop, motzkinNextHeight_up]
      exact congrArg (.up :: ·) (ih (y + 1) m hval)
    | down i c =>
      simp only [validColoredMotzkinFrom_cons_down] at hval
      obtain ⟨hi, hc, hrest⟩ := hval
      by_cases hy0 : y - i.val = 0
      · rw [hy0, kDyck_numColors_zero hk ha i] at hc
        let w := (validZeroBlockEquiv k a (i.val + 1) (by omega) ha).symm ⟨c, hc⟩
        have hstep : expandColoredStep k a (by omega) ha (y - i.val) (.down i c) = w.1 := by
          simp only [expandColoredStep, ite_eq_left hy0, dite_eq_left hc]
          rfl
        have htake : (expandColoredStep k a (by omega) ha (y - i.val) (.down i c) ++
            expandColoredSteps k a (by omega) ha (y - i.val) rest).take k = w.1 := by
          rw [hstep]
          exact List.take_left' w.2.1
        have hdrop : (expandColoredStep k a (by omega) ha (y - i.val) (.down i c) ++
            expandColoredSteps k a (by omega) ha (y - i.val) rest).drop k =
            expandColoredSteps k a (by omega) ha (y - i.val) rest := by
          rw [hstep]
          exact List.drop_left' w.2.1
        dsimp only [List.length_cons, collapseKDyckSteps, expandColoredSteps]
        have hlen_take : ((expandColoredStep k a (by omega) ha (y - i.val) (.down i c) ++
            expandColoredSteps k a (by omega) ha (y - i.val) rest).take k).length = k := by
          rw [htake, w.2.1]
        rw [dite_eq_left hlen_take]
        have hblk : ∀ (blk : List Bool) (hl : blk.length = k), blk = w.1 →
            collapseKDyckBlock k a hk ha y blk hl = .down i c := by
          intro blk hl hbw
          have h1 : collapseKDyckBlock k a hk ha y blk hl =
              collapseKDyckBlock k a hk ha y w.1 w.2.1 := by
            subst hbw; rfl
          rw [h1, collapseKDyckBlock_validZero hk ha y i hy0 w]
          congr 2
          exact congrArg Fin.val
            ((validZeroBlockEquiv k a (i.val + 1) (by omega) ha).apply_symm_apply ⟨c, hc⟩)
        rw [hblk _ hlen_take htake, hdrop, motzkinNextHeight_down]
        exact congrArg (.down i c :: ·) (ih (y - i.val) m hrest)
      · have hypos : 1 ≤ y - i.val := by omega
        have hcol := kDyck_numColors_succ a hk i (y - i.val - 1)
        have hsub1 : y - i.val - 1 + 1 = y - i.val := Nat.sub_add_cancel hypos
        rw [hsub1] at hcol
        rw [hcol] at hc
        let w := (binaryBlockEquiv k (i.val + 1)).symm ⟨c, hc⟩
        have hstep : expandColoredStep k a (by omega) ha (y - i.val) (.down i c) = w.1 := by
          simp only [expandColoredStep, ite_eq_right hy0, dite_eq_left hc]
          rfl
        have htake : (expandColoredStep k a (by omega) ha (y - i.val) (.down i c) ++
            expandColoredSteps k a (by omega) ha (y - i.val) rest).take k = w.1 := by
          rw [hstep]
          exact List.take_left' w.2.1
        have hdrop : (expandColoredStep k a (by omega) ha (y - i.val) (.down i c) ++
            expandColoredSteps k a (by omega) ha (y - i.val) rest).drop k =
            expandColoredSteps k a (by omega) ha (y - i.val) rest := by
          rw [hstep]
          exact List.drop_left' w.2.1
        dsimp only [List.length_cons, collapseKDyckSteps, expandColoredSteps]
        have hlen_take : ((expandColoredStep k a (by omega) ha (y - i.val) (.down i c) ++
            expandColoredSteps k a (by omega) ha (y - i.val) rest).take k).length = k := by
          rw [htake, w.2.1]
        rw [dite_eq_left hlen_take]
        have hblk : ∀ (blk : List Bool) (hl : blk.length = k), blk = w.1 →
            collapseKDyckBlock k a hk ha y blk hl = .down i c := by
          intro blk hl hbw
          have h1 : collapseKDyckBlock k a hk ha y blk hl =
              collapseKDyckBlock k a hk ha y w.1 w.2.1 := by
            subst hbw; rfl
          rw [h1, collapseKDyckBlock_binary hk ha y i hy0 w]
          congr 2
          exact congrArg Fin.val ((binaryBlockEquiv k (i.val + 1)).apply_symm_apply ⟨c, hc⟩)
        rw [hblk _ hlen_take htake, hdrop, motzkinNextHeight_down]
        exact congrArg (.down i c :: ·) (ih (y - i.val) m hrest)

private theorem collapseKDyckSteps_valid_and_expand {k a : ℕ} (hk : 2 ≤ k) (ha : a ≤ k - 1) :
    ∀ (n y m : ℕ) (l : List Bool),
      l.length = k * n → validKDyckFrom k (k * y + a) (k * m + a) l →
        (collapseKDyckSteps k a hk ha n y l).length = n ∧
          validColoredMotzkinFrom (kDyckAlpha k a) (kDyckBeta k) y m
            (collapseKDyckSteps k a hk ha n y l) ∧
          expandColoredSteps k a (by omega) ha y (collapseKDyckSteps k a hk ha n y l) = l
  | 0, y, m, l, hlen, hval => by
    rw [mul_zero] at hlen
    cases l with
    | nil =>
      simp only [validKDyckFrom_nil] at hval
      have hmul : k * y = k * m := Nat.add_right_cancel hval
      have hym : y = m := Nat.eq_of_mul_eq_mul_left (by omega) hmul
      subst hym
      simp [collapseKDyckSteps, expandColoredSteps]
    | cons _ _ => simp at hlen
  | n + 1, y, m, l, hlen, hval => by
    let blk := l.take k
    let rest := l.drop k
    have hlen_blk : blk.length = k := by
      simp only [blk, List.length_take, hlen]
      have : k ≤ k * (n + 1) := Nat.le_mul_of_pos_right k (Nat.succ_pos n)
      exact Nat.min_eq_left this
    have hlen_rest : rest.length = k * n := by
      simp only [rest, List.length_drop, hlen]
      have : k * (n + 1) = k + k * n := by ring
      omega
    have hsplit : blk ++ rest = l := List.take_append_drop k l
    have hpair := (validKDyckFrom_append_iff k blk rest).mp (hsplit ▸ hval)
    have hbal_blk := validKDyckFrom_height_balance hk blk hpair.1
    rw [hlen_blk] at hbal_blk
    have hj_le : blk.count false ≤ k := hlen_blk ▸ List.count_le_length
    dsimp only [collapseKDyckSteps]
    rw [dite_eq_left hlen_blk]
    by_cases hj0 : blk.count false = 0
    · have hblk_rep : blk = List.replicate k true := by
        rw [← hlen_blk]
        apply List.eq_replicate_of_mem
        intro b hb
        cases b with
        | true => rfl
        | false =>
          have := List.count_pos_iff.mpr hb
          omega
      have hstep_eq : collapseKDyckBlock k a hk ha y blk hlen_blk = .up := by
        simp [collapseKDyckBlock, hj0]
      have hend : kDyckEndHeight k (k * y + a) blk = k * (y + 1) + a := by
        rw [hj0, mul_zero, add_zero] at hbal_blk
        have : k * y + a + k = k * (y + 1) + a := by ring
        omega
      obtain ⟨ih_len, ih_val, ih_exp⟩ :=
        collapseKDyckSteps_valid_and_expand hk ha n (y + 1) m rest hlen_rest (hend ▸ hpair.2)
      rw [hstep_eq, motzkinNextHeight_up]
      refine ⟨by rw [List.length_cons, ih_len], ih_val, ?_⟩
      simp only [expandColoredSteps, expandColoredStep]
      rw [← hblk_rep, ih_exp]
      exact hsplit
    · have hr : blk.count false - 1 < (k - 1) + 1 := by omega
      let i : Fin ((k - 1) + 1) := ⟨blk.count false - 1, hr⟩
      have hcnt : blk.count false = i.val + 1 := by
        change blk.count false = blk.count false - 1 + 1
        omega
      have hiy : i.val ≤ y := by
        by_contra hlt
        have hy_lt : y + 1 ≤ i.val := by omega
        have h1 : k * blk.count false = k * i.val + k := by
          rw [hcnt]; ring
        have h2 : k * (y + 1) ≤ k * i.val := Nat.mul_le_mul_left k hy_lt
        have h3 : k * y + k = k * (y + 1) := by ring
        omega
      have hend : kDyckEndHeight k (k * y + a) blk = k * (y - i.val) + a := by
        have h1 : k * blk.count false = k * i.val + k := by
          rw [hcnt]; ring
        have h2 : k * (y - i.val) + k * i.val = k * y := by
          rw [← mul_add, Nat.sub_add_cancel hiy]
        omega
      obtain ⟨ih_len, ih_val, ih_exp⟩ :=
        collapseKDyckSteps_valid_and_expand hk ha n (y - i.val) m rest hlen_rest (hend ▸ hpair.2)
      by_cases hy0 : y - i.val = 0
      · have hyi : y = i.val := by omega
        have hnosuf : ¬ (List.replicate (a + 1) true <:+ blk) :=
          (validKDyckFrom_block_zero_iff hk ha (by omega : 1 ≤ i.val + 1) hlen_blk hcnt).mp
            (by
              have h1 := hpair.1
              rw [hend, hy0, mul_zero, zero_add, hyi] at h1
              exact h1)
        let w : ValidZeroBlock k a (i.val + 1) := ⟨blk, hlen_blk, hcnt, hnosuf⟩
        let c := (validZeroBlockEquiv k a (i.val + 1) (by omega) ha w).val
        have hstep_eq : collapseKDyckBlock k a hk ha y blk hlen_blk = .down i c :=
          collapseKDyckBlock_validZero hk ha y i hy0 w
        have hc : c < (MotzkinStep.down i).numColors (kDyckAlpha k a) (kDyckBeta k) (y - i.val) :=
          by
          rw [hy0, kDyck_numColors_zero hk ha i]
          exact (validZeroBlockEquiv k a (i.val + 1) (by omega) ha w).2
        have hc' : c < Nat.choose k (i.val + 1) - Nat.choose (k - 1 - a) (i.val + 1) :=
          (validZeroBlockEquiv k a (i.val + 1) (by omega) ha w).2
        have hexp_step : expandColoredStep k a (by omega) ha (y - i.val) (.down i c) = blk := by
          simp only [expandColoredStep, ite_eq_left hy0, dite_eq_left hc']
          exact congrArg Subtype.val
            ((validZeroBlockEquiv k a (i.val + 1) (by omega) ha).symm_apply_apply w)
        rw [hstep_eq, motzkinNextHeight_down]
        refine ⟨by rw [List.length_cons, ih_len], ?_, ?_⟩
        · rw [validColoredMotzkinFrom_cons_down]
          exact ⟨hiy, hc, ih_val⟩
        · simp only [expandColoredSteps]
          rw [hexp_step, ih_exp]
          exact hsplit
      · let w : BinaryBlock k (i.val + 1) := ⟨blk, hlen_blk, hcnt⟩
        let c := (binaryBlockEquiv k (i.val + 1) w).val
        have hstep_eq : collapseKDyckBlock k a hk ha y blk hlen_blk = .down i c :=
          collapseKDyckBlock_binary hk ha y i hy0 w
        have hypos : 1 ≤ y - i.val := by omega
        have hc : c < (MotzkinStep.down i).numColors (kDyckAlpha k a) (kDyckBeta k) (y - i.val) :=
          by
          have hcol := kDyck_numColors_succ a hk i (y - i.val - 1)
          have hsub1 : y - i.val - 1 + 1 = y - i.val := Nat.sub_add_cancel hypos
          rw [hsub1] at hcol
          rw [hcol]
          exact (binaryBlockEquiv k (i.val + 1) w).2
        have hc' : c < Nat.choose k (i.val + 1) := (binaryBlockEquiv k (i.val + 1) w).2
        have hexp_step : expandColoredStep k a (by omega) ha (y - i.val) (.down i c) = blk := by
          simp only [expandColoredStep, ite_eq_right hy0, dite_eq_left hc']
          exact congrArg Subtype.val
            ((binaryBlockEquiv k (i.val + 1)).symm_apply_apply w)
        rw [hstep_eq, motzkinNextHeight_down]
        refine ⟨by rw [List.length_cons, ih_len], ?_, ?_⟩
        · rw [validColoredMotzkinFrom_cons_down]
          exact ⟨hiy, hc, ih_val⟩
        · simp only [expandColoredSteps]
          rw [hexp_step, ih_exp]
          exact hsplit

/-- For `2 ≤ k` and `a ≤ k - 1`, replacing each colored step of an order-$(k - 1)$
$(\vec{\alpha}, \vec{\beta})$-colored Motzkin path by its corresponding length-$k$ block in
$\{U, D_{k-1}\}^k$ gives an explicit bijection with generalized $k$-Dyck paths of depth $a$. -/
noncomputable def kDyckEquivColoredMotzkin (k a n m : ℕ) (hk : 2 ≤ k) (ha : a ≤ k - 1) :
    ColoredMotzkinPath (k - 1) (kDyckAlpha k a) (kDyckBeta k) n m ≃
      KGeneralizedDyckPath k a n m where
  toFun P :=
    have hv := expandColoredSteps_valid hk ha P.steps 0 m P.valid
    ⟨expandColoredSteps k a (by omega) ha 0 P.steps,
      by rw [hv.1, P.length_steps],
      by simpa only [mul_zero, zero_add] using hv.2⟩
  invFun Q :=
    have hv := collapseKDyckSteps_valid_and_expand hk ha n 0 m Q.steps Q.length_steps
      (by simpa only [mul_zero, zero_add] using Q.valid)
    ⟨collapseKDyckSteps k a hk ha n 0 Q.steps, hv.1, hv.2.1⟩
  left_inv P := by
    ext1
    have hrec := collapse_expandColoredSteps hk ha P.steps 0 m P.valid
    rw [P.length_steps] at hrec
    exact hrec
  right_inv Q := by
    ext1
    exact (collapseKDyckSteps_valid_and_expand hk ha n 0 m Q.steps Q.length_steps
      (by simpa only [mul_zero, zero_add] using Q.valid)).2.2

/-- Enumeration identity $D_{n,m}^{k,a} = M_{n,m}^{k-1}(\vec{\alpha}, \vec{\beta})$ for all
`2 ≤ k` and `a ≤ k - 1`. -/
theorem kDyckCount_eq_coloredMotzkinCount {k a : ℕ} (hk : 2 ≤ k) (ha : a ≤ k - 1) (n m : ℕ) :
    kDyckCount k a n m =
      coloredMotzkinCount (k - 1) (kDyckAlpha k a) (kDyckBeta k) n m := by
  rw [kDyckCount_def, ← Fintype.card_congr (kDyckEquivColoredMotzkin k a n m hk ha),
    coloredMotzkinCount_def]

/-! ### Maximal-Depth Row Sums and Counterexample -/

/-- For every `k ≥ 2` and `n ≥ 0`, the row sum $\sum_{m=0}^n D_{n,m}^{k, k - 1}$ equals
$M_{n, 0}^{k - 1}(\vec{\alpha}', \vec{\beta})$, where
$\vec{\beta} = \bigl(\binom{k}{1}, \dots, \binom{k}{k-1}\bigr)$ and
$\vec{\alpha}' = \bigl(k + 1, \binom{k}{2}, \dots, \binom{k}{k-1}\bigr)$. -/
theorem sum_kDyckCount_top_eq_coloredMotzkinCount {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), kDyckCount k (k - 1) n m =
      coloredMotzkinCount (k - 1)
        (fun i ↦ if i.val = 0 then k + 1 else Nat.choose k (i.val + 1))
        (kDyckBeta k) n 0 := by
  have hℓ : 1 ≤ k - 1 := by omega
  have hα' :
      (fun i : Fin (k - 1) ↦ if i.val = 0 then k + 1 else Nat.choose k (i.val + 1)) =
        shiftAlpha0 (k - 1) (kDyckBeta k) := by
    ext i
    simp only [shiftAlpha0_apply, kDyckBeta_apply]
    split_ifs with hi
    · rw [hi, zero_add, Nat.choose_one_right]
    · rfl
  have htop : kDyckAlpha k (k - 1) = kDyckBeta k := by
    ext i
    simp only [kDyckAlpha_apply, kDyckBeta_apply, Nat.sub_self,
      Nat.choose_eq_zero_of_lt (Nat.succ_pos i.val), Nat.sub_zero]
  have hsum_k :
      ∑ m ∈ Finset.range (n + 1), kDyckCount k (k - 1) n m =
        ∑ m ∈ Finset.range (n + 1),
          coloredMotzkinCount (k - 1) (kDyckBeta k) (kDyckBeta k) n m := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [kDyckCount_eq_coloredMotzkinCount hk le_rfl n m, htop]
  rw [hsum_k, hα', sum_coloredMotzkinCount_eq_shiftAlpha0 hℓ (kDyckBeta k) n]

/-- Counterexample at $k = 2$ and $n = 3$ refuting the un-repaired row-sum formula: the row sum
$\sum_{m=0}^3 D_{3,m}^{2,1}$ equals $35$, whereas $M_{3,0}^1((3), (3)) = 36$ and
$M_{3,m}^1((3), (3)) \ne 35$ for every $m \in \mathbb{N}$. -/
theorem erratum_cor_3_4_counterexample :
    ∑ m ∈ Finset.range 4, kDyckCount 2 1 3 m = 35 ∧
      coloredMotzkinCount 1 (fun _ ↦ 3) (fun _ ↦ 3) 3 0 = 36 ∧
      ∀ m : ℕ, ∑ j ∈ Finset.range 4, kDyckCount 2 1 3 j ≠
        coloredMotzkinCount 1 (fun _ ↦ 3) (fun _ ↦ 3) 3 m := by
  have h1 : ∑ m ∈ Finset.range 4, kDyckCount 2 1 3 m = 35 := by
    have hstep : ∑ m ∈ Finset.range 4, kDyckCount 2 1 3 m =
        coloredMotzkinCount 1 (fun _ ↦ 3) (fun _ ↦ 2) 3 0 := by
      have hraw := sum_kDyckCount_top_eq_coloredMotzkinCount (by decide : 2 ≤ 2) 3
      have hbeta : kDyckBeta 2 = fun _ : Fin 1 ↦ 2 := by
        ext i
        fin_cases i
        simp
      have halpha : (fun i : Fin 1 ↦ if i.val = 0 then 3 else Nat.choose 2 (i.val + 1)) =
          fun _ : Fin 1 ↦ 3 := by
        ext i
        fin_cases i
        rfl
      simpa only [hbeta, halpha] using hraw
    rw [hstep]
    simp only [coloredMotzkinCount_succ_zero, coloredMotzkinCount_succ_succ,
      coloredMotzkinCount_zero_zero, coloredMotzkinCount_zero_succ, Fin.sum_univ_one, Fin.val_zero]
  have h2 : coloredMotzkinCount 1 (fun _ ↦ 3) (fun _ ↦ 3) 3 0 = 36 := by
    simp only [coloredMotzkinCount_succ_zero, coloredMotzkinCount_succ_succ,
      coloredMotzkinCount_zero_zero, coloredMotzkinCount_zero_succ, Fin.sum_univ_one, Fin.val_zero]
  refine ⟨h1, h2, fun m ↦ ?_⟩
  rw [h1]
  rcases m with _ | _ | _ | _ | m'
  · rw [h2]; decide
  · have hm1 : coloredMotzkinCount 1 (fun _ ↦ 3) (fun _ ↦ 3) 3 1 = 29 := by
      simp only [coloredMotzkinCount_succ_zero, coloredMotzkinCount_succ_succ,
        coloredMotzkinCount_zero_zero, coloredMotzkinCount_zero_succ, Fin.sum_univ_one,
        Fin.val_zero]
    rw [hm1]; decide
  · have hm2 : coloredMotzkinCount 1 (fun _ ↦ 3) (fun _ ↦ 3) 3 2 = 9 := by
      simp only [coloredMotzkinCount_succ_zero, coloredMotzkinCount_succ_succ,
        coloredMotzkinCount_zero_zero, coloredMotzkinCount_zero_succ, Fin.sum_univ_one,
        Fin.val_zero]
    rw [hm2]; decide
  · have hm3 : coloredMotzkinCount 1 (fun _ ↦ 3) (fun _ ↦ 3) 3 3 = 1 := by
      simp only [coloredMotzkinCount_succ_succ, coloredMotzkinCount_zero_zero,
        coloredMotzkinCount_zero_succ, Fin.sum_univ_one, Fin.val_zero]
    rw [hm3]; decide
  · have hm4 : coloredMotzkinCount 1 (fun _ ↦ 3) (fun _ ↦ 3) 3 (m' + 4) = 0 :=
      coloredMotzkinCount_eq_zero_of_lt 1 (fun _ ↦ 3) (fun _ ↦ 3) (by omega)
    rw [hm4]; decide

end Papers.arxiv_2012_14947
