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

public import Papers.arxiv_2012_14947.GeneralizedKDyckBijection
public import Papers.arxiv_2012_14947.GeneralizedKFine

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $(k, r)$-Fine Path Bijection with Colored Motzkin Paths and Fuss–Catalan Generating Series

This module formalizes the explicit step-block bijection between generalized $(k, r)$-Fine paths
and $(\vec{\alpha}, \vec{\beta})$-colored order-$(k - 1)$ Motzkin paths, together with the
Fuss–Catalan generating function characterization of $F^{k,a,r}$ and its depth-$0$ and classical
Fine specializations in Subsection  of *Colored Motzkin Paths of
Higher Order* (`arXiv:2012.14947`).

## Main declarations

- `noHillAtHeight_prepend_block_iff`: block-prepend characterization of `noHillAtHeight` for
  length-`k` blocks starting at height `k * y + a`.
- `kFineAlpha`, `expandFineStep`, `expandFineSteps`, `kFineEquivColoredMotzkin`,
  `kFineCount_eq_coloredMotzkinCount`: explicit bijection
  $\mathcal{M}_{n,m}^{k-1}(\vec{\alpha}, \vec{\beta}) \simeq \mathcal{F}_{n,m}^{k,a,r}$ and
  enumeration $F_{n,m}^{k,a,r} = M_{n,m}^{k-1}(\vec{\alpha}, \vec{\beta})$ for `2 ≤ k`,
  `a ≤ k - 1`, and `1 ≤ r ≤ k - 1`.
- `kFine_riordan_d_and_h`, `kFine_zero_depth_gf`, `kFine_classical_gf`: Fuss–Catalan closed
  forms for `(d(t), h(t))`, the depth-$0$ generating series $F_{k,r}(t)$, and the classical
  $k = 2, a = 0, r = 1$ Fine generating function identity.

## Source correspondence

Compiled source `main.tex` (`arXiv:2012.14947`), Subsection
:
- Corollary  and step-block bijection:
  `kFineAlpha`, `expandFineStep`, `expandFineSteps`, `kFineEquivColoredMotzkin`,
  `kFineCount_eq_coloredMotzkinCount`.
- Corollary  and specializations:
  `kFine_riordan_d_and_h`, `kFine_zero_depth_gf`, `kFine_classical_gf`.

## Formalization Notes

In Subsection  of `arXiv:2012.14947`, the sentence immediately
following Corollary  prints
$\mathcal{M}_{n,0}^{k-1}(\vec{\alpha}, \vec{\beta})$ for
$\mathcal{M}_{n,m}^{k-1}(\vec{\alpha}, \vec{\beta})$ (whereas the corollary itself correctly
states $F_{n,m}^{k,a,r} = M_{n,m}^{k-1}(\vec{\alpha}, \vec{\beta})$, formalized here for all
$m$).
-/

public section

namespace Papers.arxiv_2012_14947

open Finset PowerSeries

/-! ### Block-Prepend Characterization of `noHillAtHeight` -/

private theorem prefix_of_append_eq_append_of_le' {α : Type*} {u v p q : List α}
    (heq : u ++ v = p ++ q) (hle : u.length ≤ p.length) : ∃ w : List α, p = u ++ w := by
  refine ⟨v.take (p.length - u.length), ?_⟩
  have htake := congrArg (List.take p.length) heq
  rw [List.take_left' rfl, List.take_append, List.take_of_length_le hle] at htake
  exact htake.symm

/-- Prepending a length-`k` block `blk` starting at shifted height `k * y + a` to `rest`
preserves `noHillAtHeight` if and only if `rest` satisfies `noHillAtHeight` from the end height
of `blk` and (when `blk` returns to shifted height `a`) `blk` does not end with $U^r D_{k-1}$. -/
theorem noHillAtHeight_prepend_block_iff {k a r y h_end : ℕ} (hk : 2 ≤ k) (hr2 : r ≤ k - 1)
    {blk rest : List Bool} (hblk : blk.length = k)
    (hval : validKDyckFrom k (k * y + a) h_end (blk ++ rest)) :
    noHillAtHeight k a r (k * y + a) (blk ++ rest) ↔
      (kDyckEndHeight k (k * y + a) blk = a → ¬ (List.replicate r true ++ [false] <:+ blk)) ∧
        noHillAtHeight k a r (kDyckEndHeight k (k * y + a) blk) rest := by
  constructor
  · intro hno
    refine ⟨fun hend ⟨w, hw⟩ ↦ ?_, noHillAtHeight_append_right hno⟩
    rw [noHillAtHeight_iff_forall_split] at hno
    rcases hno w rest with hne | hhend
    · exact hne (by rw [← hw])
    · exact hhend (by
        have hjoin : w ++ List.replicate r true ++ [false] = blk := by
          simpa only [List.append_assoc] using hw
        rw [hjoin]; exact hend)
  · rintro ⟨hnoblk, hnore⟩
    rw [noHillAtHeight_iff_forall_split] at hnore ⊢
    intro u v
    by_cases heq : blk ++ rest = u ++ (List.replicate r true ++ [false]) ++ v
    · right
      intro hend
      have heq' : (u ++ (List.replicate r true ++ [false])) ++ v = blk ++ rest := by
        simpa only [List.append_assoc] using heq.symm
      have hpair := (validKDyckFrom_append_iff k (u ++ (List.replicate r true ++ [false])) v).mp
        (heq' ▸ hval)
      have hend' :
          kDyckEndHeight k (k * y + a) (u ++ (List.replicate r true ++ [false])) = a := by
        simpa only [List.append_assoc] using hend
      have hbal := validKDyckFrom_height_balance hk (u ++ (List.replicate r true ++ [false]))
        (hend' ▸ hpair.1)
      have hdvd : k ∣ (u ++ (List.replicate r true ++ [false])).length := by
        have hsub : y ≤ (u ++ (List.replicate r true ++ [false])).count false := by
          by_contra hlt
          have : (u ++ (List.replicate r true ++ [false])).count false + 1 ≤ y := by omega
          have := Nat.mul_le_mul_left k this
          linarith
        refine ⟨(u ++ (List.replicate r true ++ [false])).count false - y, ?_⟩
        have hmul : k * ((u ++ (List.replicate r true ++ [false])).count false - y) + k * y =
            k * (u ++ (List.replicate r true ++ [false])).count false := by
          rw [← mul_add, Nat.sub_add_cancel hsub]
        omega
      rcases hdvd with ⟨t, ht⟩
      have ht_pos : 1 ≤ t := by
        have hpos : 1 ≤ (u ++ (List.replicate r true ++ [false])).length := by
          simp only [List.length_append, List.length_replicate, List.length_singleton]; omega
        rw [ht] at hpos
        by_contra ht0
        have : t = 0 := by omega
        subst this; simp at hpos
      by_cases ht1 : t = 1
      · have hlen_k : (u ++ (List.replicate r true ++ [false])).length = blk.length := by
          rw [ht, ht1, mul_one, hblk]
        have htake := congrArg (List.take blk.length) heq'
        rw [List.take_left' rfl, ← hlen_k, List.take_left' rfl] at htake
        exact hnoblk (htake ▸ hend') ⟨u, by simpa only [List.append_assoc] using htake⟩
      · have hlen_2k : 2 * k ≤ (u ++ (List.replicate r true ++ [false])).length := by
          rw [ht]; have := Nat.mul_le_mul_left k (show 2 ≤ t by omega); linarith
        have hblk_le_u : blk.length ≤ u.length := by
          rw [hblk]
          simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen_2k
          omega
        obtain ⟨u', hu'⟩ := prefix_of_append_eq_append_of_le'
          (show blk ++ rest = u ++ ((List.replicate r true ++ [false]) ++ v) by
            simpa only [List.append_assoc] using heq) hblk_le_u
        have hrest_eq : rest = u' ++ (List.replicate r true ++ [false]) ++ v :=
          List.append_cancel_left (by rw [heq, hu']; simp only [List.append_assoc])
        rcases hnore u' v with hne | hhend
        · exact hne hrest_eq
        · apply hhend
          rw [← kDyckEndHeight_append,
            show blk ++ (u' ++ List.replicate r true ++ [false]) =
              u ++ List.replicate r true ++ [false] by rw [hu']; simp only [List.append_assoc]]
          exact hend
    · exact Or.inl heq

/-! ### Explicit Step-Block Bijection with Colored Motzkin Paths -/

/-- Boundary color tuple $\vec{\alpha}$ for order-$(k - 1)$ Motzkin paths corresponding to
depth-$a$ generalized $(k, r)$-Fine paths:
$\alpha_i = \binom{k}{i + 1} - \binom{k - 1 - a}{i + 1} - \binom{k - 1 - r}{i}$. -/
def kFineAlpha (k a r : ℕ) : Fin (k - 1) → ℕ :=
  fun i ↦ Nat.choose k (i.val + 1) - Nat.choose (k - 1 - a) (i.val + 1) -
    Nat.choose (k - 1 - r) i.val

@[simp]
theorem kFineAlpha_apply (k a r : ℕ) (i : Fin (k - 1)) :
    kFineAlpha k a r i =
      Nat.choose k (i.val + 1) - Nat.choose (k - 1 - a) (i.val + 1) -
        Nat.choose (k - 1 - r) i.val := by
  unfold kFineAlpha
  rfl

private theorem kFine_numColors_succ {k : ℕ} (a r : ℕ) (hk : 2 ≤ k) (i : Fin ((k - 1) + 1))
    (m : ℕ) :
    (MotzkinStep.down i).numColors (kFineAlpha k a r) (kDyckBeta k) (m + 1) =
      Nat.choose k (i.val + 1) := by
  rw [MotzkinStep.numColors_down_def]
  by_cases hi : i.val < k - 1
  · rw [dite_eq_left hi, ite_eq_right (Nat.succ_ne_zero m), kDyckBeta_apply]
  · have hik : i.val + 1 = k := by omega
    rw [dite_eq_right hi, hik, Nat.choose_self]

private theorem kFine_numColors_zero {k a r : ℕ} (hk : 2 ≤ k) (ha : a ≤ k - 1) (hr1 : 1 ≤ r)
    (i : Fin ((k - 1) + 1)) :
    (MotzkinStep.down i).numColors (kFineAlpha k a r) (kDyckBeta k) 0 =
      Nat.choose k (i.val + 1) - Nat.choose (k - 1 - a) (i.val + 1) -
        Nat.choose (k - 1 - r) i.val := by
  rw [MotzkinStep.numColors_down_def]
  by_cases hi : i.val < k - 1
  · rw [dite_eq_left hi, ite_eq_left rfl, kFineAlpha_apply]
  · have hik : i.val + 1 = k := by omega
    have hlt1 : k - 1 - a < k := by omega
    have hlt2 : k - 1 - r < i.val := by omega
    rw [dite_eq_right hi, hik, Nat.choose_self, Nat.choose_eq_zero_of_lt hlt1, Nat.sub_zero,
      Nat.choose_eq_zero_of_lt hlt2, Nat.sub_zero]

/-- Explicit length-`k` block in $\{U, D_{k-1}\}^k$ replacing a single colored step of an
order-$(k - 1)$ Motzkin path when its right endpoint has height `y_next`, avoiding $U^r D_{k-1}$
at height `0`. -/
noncomputable def expandFineStep (k a r : ℕ) (hk : 2 ≤ k) (ha : a ≤ k - 1)
    (hr2 : r ≤ k - 1) (y_next : ℕ) : ColoredStep (k - 1) → List Bool
  | .up => List.replicate k true
  | .down i c =>
    if y_next = 0 then
      if hc : c < Nat.choose k (i.val + 1) - Nat.choose (k - 1 - a) (i.val + 1) -
          Nat.choose (k - 1 - r) i.val then
        ((validFineZeroBlockEquiv k a r (i.val + 1) hk ha hr2
          (Nat.succ_pos i.val)).symm ⟨c, by simpa only [Nat.add_sub_cancel] using hc⟩).1
      else List.replicate k false
    else
      if hc : c < Nat.choose k (i.val + 1) then
        ((binaryBlockEquiv k (i.val + 1)).symm ⟨c, hc⟩).1
      else List.replicate k false

/-- Step-by-step expansion of a colored step sequence starting at height `y` into a generalized
$(k, r)$-Fine step sequence. -/
noncomputable def expandFineSteps (k a r : ℕ) (hk : 2 ≤ k) (ha : a ≤ k - 1)
    (hr2 : r ≤ k - 1) : ℕ → List (ColoredStep (k - 1)) → List Bool
  | _, [] => []
  | y, .up :: rest =>
    expandFineStep k a r hk ha hr2 (y + 1) .up ++
      expandFineSteps k a r hk ha hr2 (y + 1) rest
  | y, .down i c :: rest =>
    expandFineStep k a r hk ha hr2 (y - i.val) (.down i c) ++
      expandFineSteps k a r hk ha hr2 (y - i.val) rest

private noncomputable def collapseFineBlock (k a r : ℕ) (hk : 2 ≤ k) (ha : a ≤ k - 1)
    (hr2 : r ≤ k - 1) (y : ℕ) (blk : List Bool) (hlen : blk.length = k) :
    ColoredStep (k - 1) :=
  if hj0 : blk.count false = 0 then
    .up
  else
    let i : Fin ((k - 1) + 1) := ⟨blk.count false - 1, by
      have : blk.count false ≤ k := hlen ▸ List.count_le_length
      omega⟩
    have hcnt : blk.count false = i.val + 1 := (Nat.succ_pred_eq_of_ne_zero hj0).symm
    if y - i.val = 0 then
      if hnosuf : ¬ (List.replicate (a + 1) true <:+ blk) ∧
          ¬ (List.replicate r true ++ [false] <:+ blk) then
        .down i ((validFineZeroBlockEquiv k a r (i.val + 1) hk ha hr2 (Nat.succ_pos i.val)
          ⟨blk, hlen, hcnt, hnosuf.1, hnosuf.2⟩).val)
      else
        .down i 0
    else
      .down i ((binaryBlockEquiv k (i.val + 1) ⟨blk, hlen, hcnt⟩).val)

private noncomputable def collapseFineSteps (k a r : ℕ) (hk : 2 ≤ k) (ha : a ≤ k - 1)
    (hr2 : r ≤ k - 1) : ℕ → ℕ → List Bool → List (ColoredStep (k - 1))
  | 0, _, _ => []
  | n + 1, y, l =>
    let blk := l.take k
    let rest := l.drop k
    if hlen : blk.length = k then
      let step := collapseFineBlock k a r hk ha hr2 y blk hlen
      step :: collapseFineSteps k a r hk ha hr2 n (motzkinNextHeight y step) rest
    else []

private theorem validFineZeroBlockEquiv_val_congr {k a r j₁ j₂ : ℕ} (hk : 2 ≤ k)
    (ha : a ≤ k - 1) (hr2 : r ≤ k - 1) (hj1 : 1 ≤ j₁) (hj2 : 1 ≤ j₂)
    (hj : j₁ = j₂) (w₁ : ValidFineZeroBlock k a r j₁) (w₂ : ValidFineZeroBlock k a r j₂)
    (hw : w₁.1 = w₂.1) :
    (validFineZeroBlockEquiv k a r j₁ hk ha hr2 hj1 w₁).val =
      (validFineZeroBlockEquiv k a r j₂ hk ha hr2 hj2 w₂).val := by
  subst hj; congr 2; exact Subtype.ext hw

private theorem binaryBlockEquiv_val_congr' {k j₁ j₂ : ℕ} (hj : j₁ = j₂)
    (w₁ : BinaryBlock k j₁) (w₂ : BinaryBlock k j₂) (hw : w₁.1 = w₂.1) :
    (binaryBlockEquiv k j₁ w₁).val = (binaryBlockEquiv k j₂ w₂).val := by
  subst hj; congr 2; exact Subtype.ext hw

private theorem collapseFineBlock_replicate_true {k a r : ℕ} (hk : 2 ≤ k) (ha : a ≤ k - 1)
    (hr2 : r ≤ k - 1) (y : ℕ) (hlen : (List.replicate k true).length = k) :
    collapseFineBlock k a r hk ha hr2 y (List.replicate k true) hlen = .up := by
  have hcnt0 : (List.replicate k true).count false = 0 := by rw [List.count_replicate]; simp
  simp [collapseFineBlock, hcnt0]

private theorem collapseFineBlock_validFineZero {k a r : ℕ} (hk : 2 ≤ k) (ha : a ≤ k - 1)
    (hr2 : r ≤ k - 1) (y : ℕ) (i : Fin ((k - 1) + 1)) (hy0 : y - i.val = 0)
    (w : ValidFineZeroBlock k a r (i.val + 1)) :
    collapseFineBlock k a r hk ha hr2 y w.1 w.2.1 =
      .down i
        ((validFineZeroBlockEquiv k a r (i.val + 1) hk ha hr2
          (Nat.succ_pos i.val) w).val) := by
  have hcnt : w.1.count false = i.val + 1 := w.2.2.1
  have hcnt_ne : w.1.count false ≠ 0 := by omega
  have hnosuf : ¬ (List.replicate (a + 1) true <:+ w.1) ∧
      ¬ (List.replicate r true ++ [false] <:+ w.1) := w.2.2.2
  have hfin : (⟨w.1.count false - 1, by
      have hi_lt : i.val < (k - 1) + 1 := i.isLt
      omega⟩ : Fin ((k - 1) + 1)) = i :=
    Fin.ext (by change w.1.count false - 1 = i.val; omega)
  have hsub0 : y - (⟨w.1.count false - 1, by
      have hi_lt : i.val < (k - 1) + 1 := i.isLt
      omega⟩ : Fin ((k - 1) + 1)).val = 0 := by rw [hfin, hy0]
  simp only [collapseFineBlock, dite_eq_right hcnt_ne, ite_eq_left hsub0, dite_eq_left hnosuf]
  refine congrArg₂ ColoredStep.down hfin ?_
  exact validFineZeroBlockEquiv_val_congr hk ha hr2 (Nat.succ_pos _) (Nat.succ_pos i.val)
    (by omega) _ w rfl

private theorem collapseFineBlock_binary {k a r : ℕ} (hk : 2 ≤ k) (ha : a ≤ k - 1)
    (hr2 : r ≤ k - 1) (y : ℕ) (i : Fin ((k - 1) + 1)) (hy0 : y - i.val ≠ 0)
    (w : BinaryBlock k (i.val + 1)) :
    collapseFineBlock k a r hk ha hr2 y w.1 w.2.1 =
      .down i ((binaryBlockEquiv k (i.val + 1) w).val) := by
  have hcnt : w.1.count false = i.val + 1 := w.2.2
  have hcnt_ne : w.1.count false ≠ 0 := by omega
  have hfin : (⟨w.1.count false - 1, by
      have hi_lt : i.val < (k - 1) + 1 := i.isLt
      omega⟩ : Fin ((k - 1) + 1)) = i :=
    Fin.ext (by change w.1.count false - 1 = i.val; omega)
  have hsub_ne : y - (⟨w.1.count false - 1, by
      have hi_lt : i.val < (k - 1) + 1 := i.isLt
      omega⟩ : Fin ((k - 1) + 1)).val ≠ 0 := by rw [hfin]; exact hy0
  simp only [collapseFineBlock, dite_eq_right hcnt_ne, ite_eq_right hsub_ne]
  refine congrArg₂ ColoredStep.down hfin ?_
  exact binaryBlockEquiv_val_congr' (by omega) _ w rfl

private theorem valid_replicate_true (k r h : ℕ) :
    validKDyckFrom k h (h + r) (List.replicate r true) := by
  induction r generalizing h with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, validKDyckFrom_cons_true, show h + (r + 1) = h + 1 + r by omega]
    exact ih (h + 1)

private theorem expandFineSteps_valid {k a r : ℕ} (hk : 2 ≤ k) (ha : a ≤ k - 1)
    (hr1 : 1 ≤ r) (hr2 : r ≤ k - 1) (steps : List (ColoredStep (k - 1))) :
    ∀ y m : ℕ, validColoredMotzkinFrom (kFineAlpha k a r) (kDyckBeta k) y m steps →
      (expandFineSteps k a r hk ha hr2 y steps).length = k * steps.length ∧
        validKDyckFrom k (k * y + a) (k * m + a)
          (expandFineSteps k a r hk ha hr2 y steps) ∧
        noHillAtHeight k a r (k * y + a) (expandFineSteps k a r hk ha hr2 y steps) := by
  induction steps with
  | nil =>
    intro y m hval
    simp only [validColoredMotzkinFrom_nil] at hval
    subst hval
    simp [expandFineSteps]
  | cons s rest ih =>
    intro y m hval
    cases s with
    | up =>
      obtain ⟨hlen, hv, hno⟩ := ih (y + 1) m hval
      simp only [expandFineSteps, expandFineStep, List.length_append, List.length_replicate,
        List.length_cons]
      have hmul : k * y + a + k = k * (y + 1) + a := by ring
      have hb : validKDyckFrom k (k * y + a) (k * (y + 1) + a) (List.replicate k true) :=
        hmul ▸ valid_replicate_true k k (k * y + a)
      have hend : kDyckEndHeight k (k * y + a) (List.replicate k true) = k * (y + 1) + a :=
        kDyckEndHeight_eq_of_valid k _ hb
      have hfull : validKDyckFrom k (k * y + a) (k * m + a)
          (List.replicate k true ++ expandFineSteps k a r hk ha hr2 (y + 1) rest) := by
        rw [validKDyckFrom_append_iff, hend]
        exact ⟨hb, hv⟩
      refine ⟨by ring_nf at hlen ⊢; omega, hfull, ?_⟩
      rw [noHillAtHeight_prepend_block_iff hk hr2 List.length_replicate hfull, hend]
      exact ⟨fun h ↦ by omega, hno⟩
    | down i c =>
      rw [validColoredMotzkinFrom_cons_down] at hval
      obtain ⟨hi, hc, hrest⟩ := hval
      obtain ⟨hlen, hv, hno⟩ := ih (y - i.val) m hrest
      simp only [expandFineSteps, List.length_append, List.length_cons]
      by_cases hy0 : y - i.val = 0
      · rw [hy0, kFine_numColors_zero hk ha hr1 i] at hc
        let w := (validFineZeroBlockEquiv k a r (i.val + 1) hk ha hr2
          (Nat.succ_pos i.val)).symm ⟨c, by simpa only [Nat.add_sub_cancel] using hc⟩
        have hexp : expandFineStep k a r hk ha hr2 (y - i.val) (.down i c) = w.1 := by
          simp only [expandFineStep, ite_eq_left hy0, dite_eq_left hc]; rfl
        have hyi : y = i.val := by omega
        have hb0 := (validKDyckFrom_block_zero_iff hk ha (by omega : 1 ≤ i.val + 1)
          w.2.1 w.2.2.1).mpr w.2.2.2.1
        have hb : validKDyckFrom k (k * y + a) a w.1 := by
          rw [hyi]; simpa only [Nat.add_sub_cancel] using hb0
        have hend : kDyckEndHeight k (k * y + a) w.1 = k * (y - i.val) + a := by
          rw [hy0, mul_zero, zero_add]; exact kDyckEndHeight_eq_of_valid k w.1 hb
        have hfull : validKDyckFrom k (k * y + a) (k * m + a)
            (w.1 ++ expandFineSteps k a r hk ha hr2 (y - i.val) rest) := by
          rw [validKDyckFrom_append_iff, hend]
          exact ⟨by simpa only [hy0, mul_zero, zero_add] using hb, hv⟩
        rw [hexp]
        refine ⟨by rw [w.2.1, hlen]; ring, hfull, ?_⟩
        rw [noHillAtHeight_prepend_block_iff hk hr2 w.2.1 hfull, hend]
        exact ⟨fun _ ↦ w.2.2.2.2, hno⟩
      · have hypos : 1 ≤ y - i.val := by omega
        have hcol := kFine_numColors_succ a r hk i (y - i.val - 1)
        rw [Nat.sub_add_cancel hypos] at hcol
        rw [hcol] at hc
        let w := (binaryBlockEquiv k (i.val + 1)).symm ⟨c, hc⟩
        have hexp : expandFineStep k a r hk ha hr2 (y - i.val) (.down i c) = w.1 := by
          simp only [expandFineStep, ite_eq_right hy0, dite_eq_left hc]; rfl
        have hb := validKDyckFrom_block_of_pos hk a (y - i.val) hypos w.2.1
        rw [w.2.2] at hb
        have hstart : k * (y - i.val - 1 + (i.val + 1)) + a = k * y + a := by
          rw [show y - i.val - 1 + (i.val + 1) = y by omega]
        rw [hstart] at hb
        have hend : kDyckEndHeight k (k * y + a) w.1 = k * (y - i.val) + a :=
          kDyckEndHeight_eq_of_valid k w.1 hb
        have hfull : validKDyckFrom k (k * y + a) (k * m + a)
            (w.1 ++ expandFineSteps k a r hk ha hr2 (y - i.val) rest) := by
          rw [validKDyckFrom_append_iff, hend]; exact ⟨hb, hv⟩
        rw [hexp]
        refine ⟨by rw [w.2.1, hlen]; ring, hfull, ?_⟩
        rw [noHillAtHeight_prepend_block_iff hk hr2 w.2.1 hfull, hend]
        have hne_a : k * (y - i.val) + a ≠ a := by
          have : 1 ≤ k * (y - i.val) := Nat.mul_pos (by omega) hypos
          omega
        exact ⟨fun h ↦ absurd h hne_a, hno⟩

private theorem collapse_expandFineSteps {k a r : ℕ} (hk : 2 ≤ k) (ha : a ≤ k - 1)
    (hr1 : 1 ≤ r) (hr2 : r ≤ k - 1) (steps : List (ColoredStep (k - 1))) :
    ∀ y m : ℕ, validColoredMotzkinFrom (kFineAlpha k a r) (kDyckBeta k) y m steps →
      collapseFineSteps k a r hk ha hr2 steps.length y
        (expandFineSteps k a r hk ha hr2 y steps) = steps := by
  induction steps with
  | nil => intro _ _ _; rfl
  | cons s rest ih =>
    intro y m hval
    cases s with
    | up =>
      have hlen_rep : (List.replicate k true).length = k := List.length_replicate
      have htake : (expandFineStep k a r hk ha hr2 (y + 1) .up ++
          expandFineSteps k a r hk ha hr2 (y + 1) rest).take k =
          List.replicate k true := by
        simp only [expandFineStep]; exact List.take_left' hlen_rep
      have hdrop : (expandFineStep k a r hk ha hr2 (y + 1) .up ++
          expandFineSteps k a r hk ha hr2 (y + 1) rest).drop k =
          expandFineSteps k a r hk ha hr2 (y + 1) rest := by
        simp only [expandFineStep]; exact List.drop_left' hlen_rep
      dsimp only [List.length_cons, collapseFineSteps, expandFineSteps]
      have hlen_take : ((expandFineStep k a r hk ha hr2 (y + 1) .up ++
          expandFineSteps k a r hk ha hr2 (y + 1) rest).take k).length = k := by
        rw [htake, hlen_rep]
      rw [dite_eq_left hlen_take]
      have hblk : ∀ (blk : List Bool) (hl : blk.length = k), blk = List.replicate k true →
          collapseFineBlock k a r hk ha hr2 y blk hl = .up := by
        rintro blk hl rfl; exact collapseFineBlock_replicate_true hk ha hr2 y hl
      rw [hblk _ hlen_take htake, hdrop, motzkinNextHeight_up]
      exact congrArg (.up :: ·) (ih (y + 1) m hval)
    | down i c =>
      rw [validColoredMotzkinFrom_cons_down] at hval
      obtain ⟨_, hc, hrest⟩ := hval
      by_cases hy0 : y - i.val = 0
      · rw [hy0, kFine_numColors_zero hk ha hr1 i] at hc
        let w := (validFineZeroBlockEquiv k a r (i.val + 1) hk ha hr2
          (Nat.succ_pos i.val)).symm ⟨c, by simpa only [Nat.add_sub_cancel] using hc⟩
        have hstep : expandFineStep k a r hk ha hr2 (y - i.val) (.down i c) = w.1 := by
          simp only [expandFineStep, ite_eq_left hy0, dite_eq_left hc]; rfl
        have htake : (expandFineStep k a r hk ha hr2 (y - i.val) (.down i c) ++
            expandFineSteps k a r hk ha hr2 (y - i.val) rest).take k = w.1 := by
          rw [hstep]; exact List.take_left' w.2.1
        have hdrop : (expandFineStep k a r hk ha hr2 (y - i.val) (.down i c) ++
            expandFineSteps k a r hk ha hr2 (y - i.val) rest).drop k =
            expandFineSteps k a r hk ha hr2 (y - i.val) rest := by
          rw [hstep]; exact List.drop_left' w.2.1
        dsimp only [List.length_cons, collapseFineSteps, expandFineSteps]
        have hlen_take : ((expandFineStep k a r hk ha hr2 (y - i.val) (.down i c) ++
            expandFineSteps k a r hk ha hr2 (y - i.val) rest).take k).length = k := by
          rw [htake, w.2.1]
        rw [dite_eq_left hlen_take]
        have hblk : ∀ (blk : List Bool) (hl : blk.length = k), blk = w.1 →
            collapseFineBlock k a r hk ha hr2 y blk hl = .down i c := by
          rintro blk hl rfl
          rw [collapseFineBlock_validFineZero hk ha hr2 y i hy0 w]
          congr 2
          exact congrArg Fin.val ((validFineZeroBlockEquiv k a r (i.val + 1) hk ha hr2
            (Nat.succ_pos i.val)).apply_symm_apply
            ⟨c, by simpa only [Nat.add_sub_cancel] using hc⟩)
        rw [hblk _ hlen_take htake, hdrop, motzkinNextHeight_down]
        exact congrArg (.down i c :: ·) (ih (y - i.val) m hrest)
      · have hypos : 1 ≤ y - i.val := by omega
        have hcol := kFine_numColors_succ a r hk i (y - i.val - 1)
        rw [Nat.sub_add_cancel hypos] at hcol
        rw [hcol] at hc
        let w := (binaryBlockEquiv k (i.val + 1)).symm ⟨c, hc⟩
        have hstep : expandFineStep k a r hk ha hr2 (y - i.val) (.down i c) = w.1 := by
          simp only [expandFineStep, ite_eq_right hy0, dite_eq_left hc]; rfl
        have htake : (expandFineStep k a r hk ha hr2 (y - i.val) (.down i c) ++
            expandFineSteps k a r hk ha hr2 (y - i.val) rest).take k = w.1 := by
          rw [hstep]; exact List.take_left' w.2.1
        have hdrop : (expandFineStep k a r hk ha hr2 (y - i.val) (.down i c) ++
            expandFineSteps k a r hk ha hr2 (y - i.val) rest).drop k =
            expandFineSteps k a r hk ha hr2 (y - i.val) rest := by
          rw [hstep]; exact List.drop_left' w.2.1
        dsimp only [List.length_cons, collapseFineSteps, expandFineSteps]
        have hlen_take : ((expandFineStep k a r hk ha hr2 (y - i.val) (.down i c) ++
            expandFineSteps k a r hk ha hr2 (y - i.val) rest).take k).length = k := by
          rw [htake, w.2.1]
        rw [dite_eq_left hlen_take]
        have hblk : ∀ (blk : List Bool) (hl : blk.length = k), blk = w.1 →
            collapseFineBlock k a r hk ha hr2 y blk hl = .down i c := by
          rintro blk hl rfl
          rw [collapseFineBlock_binary hk ha hr2 y i hy0 w]
          congr 2
          exact congrArg Fin.val ((binaryBlockEquiv k (i.val + 1)).apply_symm_apply ⟨c, hc⟩)
        rw [hblk _ hlen_take htake, hdrop, motzkinNextHeight_down]
        exact congrArg (.down i c :: ·) (ih (y - i.val) m hrest)

private theorem collapseFineSteps_valid_and_expand {k a r : ℕ} (hk : 2 ≤ k) (ha : a ≤ k - 1)
    (hr1 : 1 ≤ r) (hr2 : r ≤ k - 1) :
    ∀ (n y m : ℕ) (l : List Bool),
      l.length = k * n → validKDyckFrom k (k * y + a) (k * m + a) l →
        noHillAtHeight k a r (k * y + a) l →
        (collapseFineSteps k a r hk ha hr2 n y l).length = n ∧
          validColoredMotzkinFrom (kFineAlpha k a r) (kDyckBeta k) y m
            (collapseFineSteps k a r hk ha hr2 n y l) ∧
          expandFineSteps k a r hk ha hr2 y (collapseFineSteps k a r hk ha hr2 n y l) = l
  | 0, y, m, l, hlen, hval, _ => by
    rw [mul_zero] at hlen
    cases l with
    | nil =>
      simp only [validKDyckFrom_nil] at hval
      have hym : y = m := Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel hval)
      subst hym
      simp [collapseFineSteps, expandFineSteps]
    | cons _ _ => simp at hlen
  | n + 1, y, m, l, hlen, hval, hno => by
    let blk := l.take k
    let rest := l.drop k
    have hlen_blk : blk.length = k := by
      simp only [blk, List.length_take, hlen]
      exact Nat.min_eq_left (Nat.le_mul_of_pos_right k (Nat.succ_pos n))
    have hlen_rest : rest.length = k * n := by
      simp only [rest, List.length_drop, hlen]
      have : k * (n + 1) = k + k * n := by ring
      omega
    have hsplit : blk ++ rest = l := List.take_append_drop k l
    have hpair := (validKDyckFrom_append_iff k blk rest).mp (hsplit ▸ hval)
    have hbal_blk := validKDyckFrom_height_balance hk blk hpair.1
    rw [hlen_blk] at hbal_blk
    have hj_le : blk.count false ≤ k := hlen_blk ▸ List.count_le_length
    dsimp only [collapseFineSteps]
    rw [dite_eq_left hlen_blk]
    by_cases hj0 : blk.count false = 0
    · have hblk_rep : blk = List.replicate k true := by
        rw [← hlen_blk]
        apply List.eq_replicate_of_mem
        intro b hb
        cases b with
        | true => rfl
        | false => have := List.count_pos_iff.mpr hb; omega
      have hstep_eq : collapseFineBlock k a r hk ha hr2 y blk hlen_blk = .up := by
        simp [collapseFineBlock, hj0]
      have hend : kDyckEndHeight k (k * y + a) blk = k * (y + 1) + a := by
        rw [hj0, mul_zero, add_zero] at hbal_blk
        have : k * y + a + k = k * (y + 1) + a := by ring
        omega
      have hno_rest : noHillAtHeight k a r (k * (y + 1) + a) rest :=
        hend ▸ ((noHillAtHeight_prepend_block_iff hk hr2 hlen_blk (hsplit ▸ hval)).mp
          (hsplit ▸ hno)).2
      obtain ⟨ih_len, ih_val, ih_exp⟩ :=
        collapseFineSteps_valid_and_expand hk ha hr1 hr2 n (y + 1) m rest hlen_rest
          (hend ▸ hpair.2) hno_rest
      rw [hstep_eq, motzkinNextHeight_up]
      refine ⟨by rw [List.length_cons, ih_len], ih_val, ?_⟩
      simp only [expandFineSteps, expandFineStep]; rw [← hblk_rep, ih_exp]; exact hsplit
    · have hr : blk.count false - 1 < (k - 1) + 1 := by omega
      let i : Fin ((k - 1) + 1) := ⟨blk.count false - 1, hr⟩
      have hcnt : blk.count false = i.val + 1 := by
        change blk.count false = blk.count false - 1 + 1; omega
      have hiy : i.val ≤ y := by
        by_contra hlt
        have h1 : k * blk.count false = k * i.val + k := by rw [hcnt]; ring
        have h2 : k * (y + 1) ≤ k * i.val := Nat.mul_le_mul_left k (by omega)
        have h3 : k * y + k = k * (y + 1) := by ring
        omega
      have hend : kDyckEndHeight k (k * y + a) blk = k * (y - i.val) + a := by
        have h1 : k * blk.count false = k * i.val + k := by rw [hcnt]; ring
        have h2 : k * (y - i.val) + k * i.val = k * y := by
          rw [← mul_add, Nat.sub_add_cancel hiy]
        omega
      have hno_blk_rest :=
        (noHillAtHeight_prepend_block_iff hk hr2 hlen_blk (hsplit ▸ hval)).mp (hsplit ▸ hno)
      obtain ⟨ih_len, ih_val, ih_exp⟩ :=
        collapseFineSteps_valid_and_expand hk ha hr1 hr2 n (y - i.val) m rest hlen_rest
          (hend ▸ hpair.2) (hend ▸ hno_blk_rest.2)
      by_cases hy0 : y - i.val = 0
      · have hyi : y = i.val := by omega
        have hnosuf1 : ¬ (List.replicate (a + 1) true <:+ blk) :=
          (validKDyckFrom_block_zero_iff hk ha (by omega : 1 ≤ i.val + 1) hlen_blk hcnt).mp
            (by have h1 := hpair.1; rw [hend, hy0, mul_zero, zero_add, hyi] at h1; exact h1)
        have hnosuf2 : ¬ (List.replicate r true ++ [false] <:+ blk) :=
          hno_blk_rest.1 (by rw [hend, hy0, mul_zero, zero_add])
        let w : ValidFineZeroBlock k a r (i.val + 1) :=
          ⟨blk, hlen_blk, hcnt, hnosuf1, hnosuf2⟩
        let c :=
          (validFineZeroBlockEquiv k a r (i.val + 1) hk ha hr2 (Nat.succ_pos i.val) w).val
        have hstep_eq : collapseFineBlock k a r hk ha hr2 y blk hlen_blk = .down i c :=
          collapseFineBlock_validFineZero hk ha hr2 y i hy0 w
        have hc' : c < Nat.choose k (i.val + 1) - Nat.choose (k - 1 - a) (i.val + 1) -
            Nat.choose (k - 1 - r) i.val := by
          simpa only [Nat.add_sub_cancel] using
            (validFineZeroBlockEquiv k a r (i.val + 1) hk ha hr2 (Nat.succ_pos i.val) w).2
        have hc : c < (MotzkinStep.down i).numColors (kFineAlpha k a r) (kDyckBeta k)
            (y - i.val) := by rw [hy0, kFine_numColors_zero hk ha hr1 i]; exact hc'
        have hexp_step : expandFineStep k a r hk ha hr2 (y - i.val) (.down i c) = blk := by
          simp only [expandFineStep, ite_eq_left hy0, dite_eq_left hc']
          exact congrArg Subtype.val ((validFineZeroBlockEquiv k a r (i.val + 1) hk ha hr2
            (Nat.succ_pos i.val)).symm_apply_apply w)
        rw [hstep_eq, motzkinNextHeight_down]
        refine ⟨by rw [List.length_cons, ih_len], ?_, ?_⟩
        · rw [validColoredMotzkinFrom_cons_down]; exact ⟨hiy, hc, ih_val⟩
        · simp only [expandFineSteps]; rw [hexp_step, ih_exp]; exact hsplit
      · let w : BinaryBlock k (i.val + 1) := ⟨blk, hlen_blk, hcnt⟩
        let c := (binaryBlockEquiv k (i.val + 1) w).val
        have hstep_eq : collapseFineBlock k a r hk ha hr2 y blk hlen_blk = .down i c :=
          collapseFineBlock_binary hk ha hr2 y i hy0 w
        have hypos : 1 ≤ y - i.val := by omega
        have hc' : c < Nat.choose k (i.val + 1) := (binaryBlockEquiv k (i.val + 1) w).2
        have hc : c < (MotzkinStep.down i).numColors (kFineAlpha k a r) (kDyckBeta k)
            (y - i.val) := by
          have hcol := kFine_numColors_succ a r hk i (y - i.val - 1)
          rw [Nat.sub_add_cancel hypos] at hcol; rw [hcol]; exact hc'
        have hexp_step : expandFineStep k a r hk ha hr2 (y - i.val) (.down i c) = blk := by
          simp only [expandFineStep, ite_eq_right hy0, dite_eq_left hc']
          exact congrArg Subtype.val ((binaryBlockEquiv k (i.val + 1)).symm_apply_apply w)
        rw [hstep_eq, motzkinNextHeight_down]
        refine ⟨by rw [List.length_cons, ih_len], ?_, ?_⟩
        · rw [validColoredMotzkinFrom_cons_down]; exact ⟨hiy, hc, ih_val⟩
        · simp only [expandFineSteps]; rw [hexp_step, ih_exp]; exact hsplit

/-- For `2 ≤ k`, `a ≤ k - 1`, and `1 ≤ r ≤ k - 1`, replacing each colored step of an
order-$(k - 1)$ $(\vec{\alpha}, \vec{\beta})$-colored Motzkin path by its corresponding
length-$k$ block in $\{U, D_{k-1}\}^k$ gives an explicit bijection with generalized
$(k, r)$-Fine paths of depth `a`. -/
noncomputable def kFineEquivColoredMotzkin (k a r n m : ℕ) (hk : 2 ≤ k) (ha : a ≤ k - 1)
    (hr1 : 1 ≤ r) (hr2 : r ≤ k - 1) :
    ColoredMotzkinPath (k - 1) (kFineAlpha k a r) (kDyckBeta k) n m ≃
      KGeneralizedFinePath k a r n m where
  toFun P :=
    have hv := expandFineSteps_valid hk ha hr1 hr2 P.steps 0 m P.valid
    ⟨expandFineSteps k a r hk ha hr2 0 P.steps,
      by rw [hv.1, P.length_steps],
      by simpa only [mul_zero, zero_add] using hv.2.1,
      by simpa only [mul_zero, zero_add] using hv.2.2⟩
  invFun Q :=
    have hv := collapseFineSteps_valid_and_expand hk ha hr1 hr2 n 0 m Q.steps Q.length_steps
      (by simpa only [mul_zero, zero_add] using Q.valid)
      (by simpa only [mul_zero, zero_add] using Q.noHill)
    ⟨collapseFineSteps k a r hk ha hr2 n 0 Q.steps, hv.1, hv.2.1⟩
  left_inv P := by
    ext1
    have hrec := collapse_expandFineSteps hk ha hr1 hr2 P.steps 0 m P.valid
    rw [P.length_steps] at hrec
    exact hrec
  right_inv Q := by
    ext1
    exact (collapseFineSteps_valid_and_expand hk ha hr1 hr2 n 0 m Q.steps Q.length_steps
      (by simpa only [mul_zero, zero_add] using Q.valid)
      (by simpa only [mul_zero, zero_add] using Q.noHill)).2.2

/-- Enumeration identity $F_{n,m}^{k,a,r} = M_{n,m}^{k-1}(\vec{\alpha}, \vec{\beta})$ for all
`2 ≤ k`, `a ≤ k - 1`, and `1 ≤ r ≤ k - 1`. -/
theorem kFineCount_eq_coloredMotzkinCount {k a r : ℕ} (hk : 2 ≤ k) (ha : a ≤ k - 1)
    (hr1 : 1 ≤ r) (hr2 : r ≤ k - 1) (n m : ℕ) :
    kFineCount k a r n m =
      coloredMotzkinCount (k - 1) (kFineAlpha k a r) (kDyckBeta k) n m := by
  rw [kFineCount_def, ← Fintype.card_congr (kFineEquivColoredMotzkin k a r n m hk ha hr1 hr2),
    coloredMotzkinCount_def]

/-! ### Fuss–Catalan Generating Series and Specializations -/

/-- Over any commutative ring `R`, for `2 ≤ k`, `a ≤ k - 1`, and `0 ≤ r ≤ k - 1`, the proper
Riordan array `(d(t), h(t))` of $F^{k,a,r}$ satisfies
$d(t) = C_k(t)^k / (C_k(t)^{k - a - 1} + t C_k(t)^{2k - r - 1})$ and $h(t) = t C_k(t)^k$,
where $C_k(t)$ is the $k$-Fuss–Catalan generating series. -/
theorem kFine_riordan_d_and_h (R : Type*) [CommRing R] {k a r : ℕ}
    (hk : 2 ≤ k) (ha : a ≤ k - 1) (hr2 : r ≤ k - 1) :
    let D := RiordanArray.ofAZSequences (1 : Rˣ) ⟨(1 + X) ^ k, by simp⟩ (kFineZSeries R k a r)
    let G := (PowerSeries.raneyCatalanSeries k).map (Nat.castRingHom R)
    (∀ n m, (kFineCount k a r n m : R) = D.entry n m) ∧
      D.d * (G ^ (k - 1 - a) + X * G ^ (2 * k - 1 - r)) = G ^ k ∧
      D.d = G ^ k * PowerSeries.invOfUnit (G ^ (k - 1 - a) + X * G ^ (2 * k - 1 - r)) 1 ∧
      D.h.toPowerSeries = X * G ^ k := by
  intro D G
  refine ⟨fun n m ↦ kFineCount_eq_riordan_entry R hk ha hr2 n m, ?_⟩
  have hG_eq : G = 1 + X * G ^ k := (PowerSeries.eq_map_raneyCatalanSeries_iff k).mp rfl
  have hG_const : constantCoeff G = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_raneyCatalanSeries,
      Nat.raneyCatalan_zero_right, map_one]
  let h₀ : TauCeti.FormalCoordinate R :=
    { toPowerSeries := X * G ^ k
      constantCoeff_toPowerSeries := by simp
      isUnit_coeff_one := by
        rw [coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply, map_pow, hG_const, one_pow]
        exact isUnit_one }
  have h₀_subst : ((1 + X : R⟦X⟧) ^ k).subst h₀.toPowerSeries = G ^ k := by
    have hs := h₀.hasSubst
    rw [← coe_substAlgHom hs, map_pow, map_add, map_one, coe_substAlgHom, subst_X hs]
    exact congrArg (· ^ k) hG_eq.symm
  have hD_h : D.h = h₀ := by
    rw [RiordanArray.h_ofAZSequences]
    apply TauCeti.FormalCoordinate.ofASeriesEquiv.symm.injective
    apply Subtype.ext
    rw [TauCeti.FormalCoordinate.ofASeriesEquiv_symm_apply,
      TauCeti.FormalCoordinate.ofASeriesEquiv_symm_apply,
      TauCeti.FormalCoordinate.aSeries_ofASeriesEquiv]
    exact TauCeti.FormalCoordinate.aSeries_unique_of_subst (by rw [h₀_subst])
  have hD_h_ps : D.h.toPowerSeries = X * G ^ k :=
    congrArg TauCeti.FormalCoordinate.toPowerSeries hD_h
  have hs := h₀.hasSubst
  have hZ_dyck : (X * G ^ k) * (kDyckZSeries R k a).subst (X * G ^ k) =
      G ^ k - G ^ (k - 1 - a) := by
    have hsub := congrArg (PowerSeries.subst h₀.toPowerSeries) (X_mul_kDyckZSeries R k a)
    rw [← coe_substAlgHom hs, map_mul, map_sub, map_pow, map_pow, map_add, map_one,
      coe_substAlgHom, subst_X hs] at hsub
    exact hsub.trans (by rw [← hG_eq])
  have hZ_fine : (kFineZSeries R k a r).subst (X * G ^ k) =
      (kDyckZSeries R k a).subst (X * G ^ k) - G ^ (k - 1 - r) := by
    rw [kFineZSeries_eq_kDyckZSeries_sub R hk, ← coe_substAlgHom hs, map_sub, map_pow,
      map_add, map_one, coe_substAlgHom, subst_X hs, ← hG_eq]
  have hpow_2k : k + (k - 1 - r) = 2 * k - 1 - r := by omega
  have hmul_denom : G ^ k * (1 - X * (kFineZSeries R k a r).subst (X * G ^ k)) =
      G ^ (k - 1 - a) + X * G ^ (2 * k - 1 - r) := by
    calc
      G ^ k * (1 - X * (kFineZSeries R k a r).subst (X * G ^ k))
          = G ^ k - (X * G ^ k) * (kDyckZSeries R k a).subst (X * G ^ k) +
              X * (G ^ k * G ^ (k - 1 - r)) := by rw [hZ_fine]; ring
      _ = G ^ k - (G ^ k - G ^ (k - 1 - a)) + X * G ^ (k + (k - 1 - r)) := by
            rw [hZ_dyck, pow_add]
      _ = G ^ (k - 1 - a) + X * G ^ (2 * k - 1 - r) := by rw [hpow_2k]; ring
  have hD_rel := D.d_mul_one_sub_X_mul_zSeries_subst
  dsimp only [D] at hD_rel
  rw [RiordanArray.zSeries_ofAZSequences, hD_h_ps,
    RiordanArray.constantCoeff_d_ofAZSequences (1 : Rˣ) ⟨(1 + X) ^ k, by simp⟩
      (kFineZSeries R k a r), Units.val_one, map_one] at hD_rel
  have hD_mul : D.d * (G ^ (k - 1 - a) + X * G ^ (2 * k - 1 - r)) = G ^ k := by
    calc
      D.d * (G ^ (k - 1 - a) + X * G ^ (2 * k - 1 - r))
          = (D.d * (1 - X * (kFineZSeries R k a r).subst (X * G ^ k))) * G ^ k := by
            rw [← hmul_denom]; ring
      _ = G ^ k := by rw [hD_rel, one_mul]
  have hQ_const : constantCoeff (G ^ (k - 1 - a) + X * G ^ (2 * k - 1 - r)) = ((1 : Rˣ) : R) := by
    simp [hG_const]
  have hD_eq :
      D.d = G ^ k * PowerSeries.invOfUnit (G ^ (k - 1 - a) + X * G ^ (2 * k - 1 - r)) 1 := by
    calc
      D.d = D.d * ((G ^ (k - 1 - a) + X * G ^ (2 * k - 1 - r)) *
              PowerSeries.invOfUnit (G ^ (k - 1 - a) + X * G ^ (2 * k - 1 - r)) 1) := by
            rw [PowerSeries.mul_invOfUnit _ 1 hQ_const, mul_one]
      _ = G ^ k * PowerSeries.invOfUnit (G ^ (k - 1 - a) + X * G ^ (2 * k - 1 - r)) 1 := by
            rw [← mul_assoc, hD_mul]
  exact ⟨hD_mul, hD_eq, hD_h_ps⟩

/-- Depth-$0$ specialization ($a = 0$): the $(k, r)$-Fine generating series $F_{k,r}(t)$
satisfies $F_{k,r}(t) (1 + t C_k(t)^{k - r}) = C_k(t)$ and
$F_{k,r}(t) = C_k(t) / (1 + t C_k(t)^{k - r})$. -/
theorem kFine_zero_depth_gf (R : Type*) [CommRing R] {k r : ℕ}
    (hk : 2 ≤ k) (hr2 : r ≤ k - 1) :
    let D := RiordanArray.ofAZSequences (1 : Rˣ) ⟨(1 + X) ^ k, by simp⟩ (kFineZSeries R k 0 r)
    let G := (PowerSeries.raneyCatalanSeries k).map (Nat.castRingHom R)
    (∀ n, (kFineCount k 0 r n 0 : R) = coeff n D.d) ∧
      D.d * (1 + X * G ^ (k - r)) = G ∧
      D.d = G * PowerSeries.invOfUnit (1 + X * G ^ (k - r)) 1 := by
  intro D G
  obtain ⟨hent, hmul, _, _⟩ := kFine_riordan_d_and_h R hk (Nat.zero_le _) hr2
  have hcol : ∀ n, (kFineCount k 0 r n 0 : R) = coeff n D.d := fun n ↦ by
    rw [hent n 0, RiordanArray.entry_zero_col]
  have hG_const : constantCoeff G = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_raneyCatalanSeries,
      Nat.raneyCatalan_zero_right, map_one]
  have hunit : IsUnit (G ^ (k - 1)) :=
    (isUnit_iff_constantCoeff.mpr (by simp [hG_const])).pow (k - 1)
  have hpow1 : 2 * k - 1 - r = (k - 1) + (k - r) := by omega
  have hpow2 : k = (k - 1) + 1 := by omega
  have hmul' : G ^ (k - 1) * (D.d * (1 + X * G ^ (k - r))) = G ^ (k - 1) * G := by
    calc
      G ^ (k - 1) * (D.d * (1 + X * G ^ (k - r)))
          = D.d * (G ^ (k - 1 - 0) + X * G ^ (2 * k - 1 - r)) := by
            rw [Nat.sub_zero, hpow1, pow_add]; ring
      _ = G ^ k := hmul
      _ = G ^ (k - 1) * G := by nth_rw 1 [hpow2]; rw [pow_succ]
  have hrel : D.d * (1 + X * G ^ (k - r)) = G := hunit.mul_left_cancel hmul'
  have hconst : constantCoeff (1 + X * G ^ (k - r)) = ((1 : Rˣ) : R) := by simp
  have hinv : D.d = G * PowerSeries.invOfUnit (1 + X * G ^ (k - r)) 1 := by
    calc
      D.d = D.d * ((1 + X * G ^ (k - r)) * PowerSeries.invOfUnit (1 + X * G ^ (k - r)) 1) := by
            rw [PowerSeries.mul_invOfUnit _ 1 hconst, mul_one]
      _ = G * PowerSeries.invOfUnit (1 + X * G ^ (k - r)) 1 := by rw [← mul_assoc, hrel]
  exact ⟨hcol, hrel, hinv⟩

/-- Classical specialization ($k = 2$, $a = 0$, $r = 1$): the ordinary generating function of the
classical Fine numbers satisfies $F(t) (1 + t C_2(t)) = C_2(t)$,
$F(t) = C_2(t) / (1 + t C_2(t))$, $F(t) (1 - t^2 C_2(t)^2) = 1$, and
$F(t) = (1 - t^2 C_2(t)^2)^{-1}$ in terms of `PowerSeries.catalanSeries`. -/
theorem kFine_classical_gf (R : Type*) [CommRing R] :
    let D := RiordanArray.ofAZSequences (1 : Rˣ) ⟨(1 + X) ^ 2, by simp⟩ (kFineZSeries R 2 0 1)
    let G := PowerSeries.catalanSeries.map (Nat.castRingHom R)
    (∀ n, (kFineCount 2 0 1 n 0 : R) = coeff n D.d) ∧
      D.d * (1 + X * G) = G ∧
      D.d = G * PowerSeries.invOfUnit (1 + X * G) 1 ∧
      D.d * (1 - X ^ 2 * G ^ 2) = 1 ∧
      D.d = PowerSeries.invOfUnit (1 - X ^ 2 * G ^ 2) 1 := by
  intro D G
  have hG : G = (PowerSeries.raneyCatalanSeries 2).map (Nat.castRingHom R) := by
    dsimp only [G]; rw [PowerSeries.raneyCatalanSeries_two]
  have hz := kFine_zero_depth_gf R (k := 2) (r := 1) (by omega) (by omega)
  have hz' : (∀ n, (kFineCount 2 0 1 n 0 : R) = coeff n D.d) ∧
      D.d * (1 + X * G) = G ∧
      D.d = G * PowerSeries.invOfUnit (1 + X * G) 1 := by
    simpa only [← hG, show (2 : ℕ) - 1 = 1 by rfl, pow_one] using hz
  have hG_eq : G = 1 + X * G ^ 2 := by
    simpa only [← hG] using (PowerSeries.eq_map_raneyCatalanSeries_iff (R := R) 2).mp rfl
  have hG_cancel : G * (1 - X * G) = 1 := by
    calc
      G * (1 - X * G) = G - X * G ^ 2 := by ring
      _ = 1 := by linear_combination hG_eq
  have hsq_rel : D.d * (1 - X ^ 2 * G ^ 2) = 1 := by
    calc
      D.d * (1 - X ^ 2 * G ^ 2) = (D.d * (1 + X * G)) * (1 - X * G) := by ring
      _ = G * (1 - X * G) := by rw [hz'.2.1]
      _ = 1 := hG_cancel
  have hconst_sq : constantCoeff (1 - X ^ 2 * G ^ 2) = ((1 : Rˣ) : R) := by simp
  have hsq_inv : D.d = PowerSeries.invOfUnit (1 - X ^ 2 * G ^ 2) 1 := by
    calc
      D.d = D.d * ((1 - X ^ 2 * G ^ 2) * PowerSeries.invOfUnit (1 - X ^ 2 * G ^ 2) 1) := by
            rw [PowerSeries.mul_invOfUnit _ 1 hconst_sq, mul_one]
      _ = PowerSeries.invOfUnit (1 - X ^ 2 * G ^ 2) 1 := by rw [← mul_assoc, hsq_rel, one_mul]
  exact ⟨hz'.1, hz'.2.1, hz'.2.2, hsq_rel, hsq_inv⟩

end Papers.arxiv_2012_14947
