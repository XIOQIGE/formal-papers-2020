module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Andersen, "A Bijection Between Two
   Different Classes of Partitions Enumerated by $p_\nu(n)$", arXiv:2007.09794 (v1),
   https://arxiv.org/abs/2007.09794v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_09794.Defs

/-!
# Andersen's Hook-Splitting Bijection Between $\mathcal{O}_{2n+1}$ and $\mathcal{S}_{4n+1}$

This module formalizes under standard Lean axioms Andersen's explicit hook-splitting bijection
between self-conjugate odd Ferrers graphs of weight $2n + 1$ and self-conjugate partitions of
$4n + 1$ into odd parts, from A. S. Andersen, *A Bijection Between Two Different Classes of
Partitions Enumerated by $p_\nu(n)$* (`arXiv:2007.09794v1`):

1. **Forward hook-splitting construction**: given a non-empty self-conjugate Young diagram `D` with
   `d = D.durfee` principal hooks of odd Ferrers weights `|h_i|`, `andersenTargetHook D` builds the
   `2 * d - 1` strictly decreasing odd main-diagonal hook lengths `2 * |h_1| - 1` followed by
   `|h_i| + 1, |h_i| - 1` for `i > 1`. Reconstructing via `YoungDiagram.ofMainDiagHooks` yields
   `andersenDiagram D`, a self-conjugate diagram of size `2 * (|h_1| + t) - 1 =
   2 * oddFerrersWeight D - 1` whose positive row lengths are all odd.
2. **Structural characterization and explicit inverse**: every non-empty self-conjugate Young
   diagram whose positive row lengths are all odd has odd Durfee size, equal paired rows
   `M.rowLen (2 * k + 1) = M.rowLen (2 * k + 2)`, and main-diagonal hook lengths satisfying
   `M.mainDiagHook (2 * k + 1) = M.mainDiagHook (2 * k + 2) + 2`. Recombining paired hooks via
   `andersenInvHooks M` and `andersenInvDiagram M` inverts `andersenDiagram` on both sides.
3. **Equinumerosity and graded union bijection**: `andersenBij n` establishes
   `selfConjOddFerrers (2 * n + 1) ≃ selfConjOddParts (4 * n + 1)` for every `n : ℕ`, yielding
   `(selfConjOddFerrers (2 * n + 1)).card = (selfConjOddParts (4 * n + 1)).card`, together with the
   graded bijection `andersenUnionBij : selfConjOddFerrersUnion ≃ selfConjOddPartsUnion`.
4. **Worked example**: for `exampleThreeFiveThree` (`3 + 5 + 3` in $\mathcal{O}_{11}$), the target
   hooks are `9, 7, 5` and the resulting partition in $\mathcal{S}_{21}$ has row lengths
   `[5, 5, 5, 3, 3]` and parts `{5, 5, 5, 3, 3}`.

## Main declarations

- `Papers.arxiv_2007_09794.andersenTargetHook`, `Papers.arxiv_2007_09794.andersenTargetHooks`,
  `Papers.arxiv_2007_09794.andersenDiagram`: forward hook-splitting sequence, hook finset, and
  target Young diagram, with decreasing odd hooks `strictAntiOn_andersenTargetHook`,
  `odd_andersenTargetHook`, hook/row formulas `mainDiagHook_andersenDiagram`,
  `rowLen_andersenDiagram_zero`, size identity `card_andersenDiagram`, and odd-row property
  `odd_rowLen_andersenDiagram`.
- `Papers.arxiv_2007_09794.andersenInvHook`, `Papers.arxiv_2007_09794.andersenInvHooks`,
  `Papers.arxiv_2007_09794.andersenInvDiagram`: inverse hook-merging construction on diagrams.
- `Papers.arxiv_2007_09794.andersenMap`, `Papers.arxiv_2007_09794.andersenInvMap`,
  `Papers.arxiv_2007_09794.andersenBij`,
  `Papers.arxiv_2007_09794.card_selfConjOddFerrers_eq_card_selfConjOddParts`,
  `Papers.arxiv_2007_09794.andersenUnionBij`: forward/inverse maps, levelwise bijection
  $\mathcal{O}_{2n+1} \simeq \mathcal{S}_{4n+1}$, equinumerosity for all $n \in \mathbb{N}$, and
  graded union bijection $\mathcal{O} \simeq \mathcal{S}$.
- `Papers.arxiv_2007_09794.rowLens_andersenDiagram_exampleThreeFiveThree`,
  `Papers.arxiv_2007_09794.parts_andersenBij_exampleThreeFiveThree`: worked evaluation sending
  `3 + 5 + 3` in $\mathcal{O}_{11}$ (target hooks `9, 7, 5`) to `5 + 5 + 5 + 3 + 3` in
  $\mathcal{S}_{21}$.

## Source correspondence

Source file: `main.tex` (`arXiv:2007.09794v1`):

- Section 1 (`|\mathcal{O}_{2n+1}| = |\mathcal{S}_{4n+1}|`, graded sets $\mathcal{O}$ and
  $\mathcal{S}$, and example `3 + 5 + 3` in $\mathcal{O}_{11}$):
  `card_selfConjOddFerrers_eq_card_selfConjOddParts`, `andersenBij`, `andersenUnionBij`,
  `parts_andersenBij_exampleThreeFiveThree`.
- Section 2 (Steps 1–2 hook-splitting construction $\phi$, size $2(h_1 + t) - 1 = 4n + 1$, odd-parts
  verification, inverse map $\phi^{-1}$, and worked hooks $9, 7, 5$ yielding $5 + 5 + 5 + 3 + 3$):
  `andersenTargetHook`, `andersenTargetHooks`, `andersenDiagram`, `strictAntiOn_andersenTargetHook`,
  `odd_andersenTargetHook`, `rowLen_andersenDiagram_zero`, `mainDiagHook_andersenDiagram_zero`,
  `mainDiagHook_andersenDiagram_two_mul_add_one`, `mainDiagHook_andersenDiagram_two_mul_add_two`,
  `card_andersenDiagram_eq_hookWeight_add_interior`, `card_andersenDiagram`,
  `odd_rowLen_andersenDiagram`, `andersenInvHook`, `andersenInvHooks`, `andersenInvDiagram`,
  `andersenMap`, `andersenInvMap`, `andersenTargetHook_exampleThreeFiveThree_zero`,
  `andersenTargetHook_exampleThreeFiveThree_one`, `andersenTargetHook_exampleThreeFiveThree_two`,
  `rowLens_andersenDiagram_exampleThreeFiveThree`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2007_09794

/-! ### 1. Forward Hook-Splitting Construction of Andersen's Map -/

/-- Target `0`-indexed main-diagonal hook length sequence for Andersen's map $\phi$: index `0` has
hook length `2 * oddFerrersHookWeight D 0 - 1`, and for each `k ≥ 0`, indices `2 * k + 1` and
`2 * k + 2` have hook lengths `oddFerrersHookWeight D (k + 1) + 1` and
`oddFerrersHookWeight D (k + 1) - 1`. -/
def andersenTargetHook (D : YoungDiagram) : ℕ → ℕ
  | 0 => 2 * oddFerrersHookWeight D 0 - 1
  | j + 1 =>
    if j % 2 = 0 then oddFerrersHookWeight D (j / 2 + 1) + 1
    else oddFerrersHookWeight D (j / 2 + 1) - 1

/-- Definitional formula for `andersenTargetHook`. -/
theorem andersenTargetHook_def (D : YoungDiagram) (j : ℕ) :
    andersenTargetHook D j =
      match j with
      | 0 => 2 * oddFerrersHookWeight D 0 - 1
      | m + 1 =>
        if m % 2 = 0 then oddFerrersHookWeight D (m / 2 + 1) + 1
        else oddFerrersHookWeight D (m / 2 + 1) - 1 := by rfl

@[simp, grind =] theorem andersenTargetHook_zero (D : YoungDiagram) :
    andersenTargetHook D 0 = 2 * oddFerrersHookWeight D 0 - 1 := by rfl

@[simp, grind =] theorem andersenTargetHook_two_mul_add_one (D : YoungDiagram) (k : ℕ) :
    andersenTargetHook D (2 * k + 1) = oddFerrersHookWeight D (k + 1) + 1 := by
  have hmod : (2 * k) % 2 = 0 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  simp [andersenTargetHook_def, hmod, hdiv]

@[simp, grind =] theorem andersenTargetHook_two_mul_add_two (D : YoungDiagram) (k : ℕ) :
    andersenTargetHook D (2 * k + 2) = oddFerrersHookWeight D (k + 1) - 1 := by
  change andersenTargetHook D ((2 * k + 1) + 1) = _
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [andersenTargetHook_def, hdiv]

/-- Finite set of target main-diagonal hook lengths produced by Andersen's hook-splitting
construction on `D`. -/
def andersenTargetHooks (D : YoungDiagram) : Finset ℕ :=
  if D = ⊥ then ∅ else (Finset.range (2 * D.durfee - 1)).image (andersenTargetHook D)

/-- Definitional formula for `andersenTargetHooks`. -/
theorem andersenTargetHooks_def (D : YoungDiagram) :
    andersenTargetHooks D =
      if D = ⊥ then ∅ else (Finset.range (2 * D.durfee - 1)).image (andersenTargetHook D) := by rfl

@[simp] theorem andersenTargetHooks_bot : andersenTargetHooks ⊥ = ∅ := by
  simp [andersenTargetHooks_def]

theorem andersenTargetHooks_of_ne_bot {D : YoungDiagram} (hne : D ≠ ⊥) :
    andersenTargetHooks D = (Finset.range (2 * D.durfee - 1)).image (andersenTargetHook D) := by
  simp [andersenTargetHooks_def, hne]

/-- Self-conjugate target Young diagram constructed from `andersenTargetHooks D` via
`YoungDiagram.ofMainDiagHooks`. -/
def andersenDiagram (D : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofMainDiagHooks (andersenTargetHooks D)

/-- Definitional formula for `andersenDiagram`. -/
theorem andersenDiagram_def (D : YoungDiagram) :
    andersenDiagram D = YoungDiagram.ofMainDiagHooks (andersenTargetHooks D) := by rfl

@[simp] theorem andersenDiagram_bot : andersenDiagram ⊥ = ⊥ := by simp [andersenDiagram_def]

/-- Every target diagram `andersenDiagram D` is self-conjugate. -/
theorem isSelfConjugate_andersenDiagram (D : YoungDiagram) :
    (andersenDiagram D).IsSelfConjugate := by
  rw [andersenDiagram_def]; exact YoungDiagram.isSelfConjugate_ofMainDiagHooks _

private theorem durfee_pos_of_ne_bot {D : YoungDiagram} (hne : D ≠ ⊥) : 0 < D.durfee :=
  Nat.pos_of_ne_zero (mt YoungDiagram.durfee_eq_zero_iff.mp hne)

private theorem strictAntiOn_Iio_of_succ_lt {f : ℕ → ℕ} {B : ℕ}
    (hstep : ∀ j, j + 1 < B → f (j + 1) < f j) : StrictAntiOn f (Set.Iio B) := by
  have haux : ∀ d i, i + d + 1 < B → f (i + d + 1) < f i := by
    intro d; induction d with
    | zero => intro i hi; exact hstep i (by omega)
    | succ d ih => intro i hi; exact lt_trans (hstep (i + d + 1) (by omega)) (ih i (by omega))
  intro i _ j hj hij
  have hjB : j < B := hj
  have heq : i + (j - i - 1) + 1 = j := by omega
  rw [← heq]; exact haux (j - i - 1) i (by omega)

private theorem descOrder_apply_of_strictAntiOn {S : Finset ℕ} {B : ℕ} {f : ℕ → ℕ}
    (hS : S = (Finset.range B).image f) (hf : StrictAntiOn f (Set.Iio B)) :
    ∀ {j : ℕ} (hj : j < S.card), YoungDiagram.betaDescElem S ⟨j, hj⟩ = f j := by
  have hcard : S.card = B := by
    rw [hS, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb; exact hf.injOn (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
  have hmem : ∀ k : Fin S.card, f (Fin.rev k) ∈ S := fun k ↦ by
    set idx : ℕ := (Fin.rev k : ℕ)
    have hlt : idx < B := by have := (Fin.rev k).isLt; omega
    exact hS ▸ Finset.mem_image.mpr ⟨idx, Finset.mem_range.mpr hlt, rfl⟩
  have hmono : StrictMono (fun k : Fin S.card ↦ f (Fin.rev k)) := fun k₁ k₂ hlt ↦ by
    have h1 : (Fin.rev k₂ : ℕ) < B := by have := (Fin.rev k₂).isLt; omega
    have h2 : (Fin.rev k₁ : ℕ) < B := by have := (Fin.rev k₁).isLt; omega
    exact hf h1 h2 (Fin.rev_lt_rev.mpr hlt)
  have hfun : (fun k : Fin S.card ↦ f (Fin.rev k)) = ⇑(S.orderEmbOfFin rfl) :=
    Finset.orderEmbOfFin_unique rfl hmem hmono
  intro j hj
  have hcongr := congrFun hfun (Fin.rev ⟨j, hj⟩)
  rw [YoungDiagram.betaDescElem_apply, ← hcongr, Fin.rev_rev]

private theorem andersenTargetHook_zero_eq_arm {D : YoungDiagram} (hD : D.IsSelfConjugate)
    (hne : D ≠ ⊥) : andersenTargetHook D 0 = 4 * D.frobeniusArm 0 + 1 := by
  rw [andersenTargetHook_zero, oddFerrersHookWeight_zero_eq_frobeniusArm hD hne]; omega

private theorem andersenTargetHook_odd_idx_eq_arm {D : YoungDiagram} (hD : D.IsSelfConjugate)
    {k : ℕ} (hk : k + 1 < D.durfee) :
    andersenTargetHook D (2 * k + 1) = 4 * D.frobeniusArm (k + 1) + 3 := by
  rw [andersenTargetHook_two_mul_add_one, oddFerrersHookWeight_succ_eq_frobeniusArm hD hk]

private theorem andersenTargetHook_even_idx_eq_arm {D : YoungDiagram} (hD : D.IsSelfConjugate)
    {k : ℕ} (hk : k + 1 < D.durfee) :
    andersenTargetHook D (2 * k + 2) = 4 * D.frobeniusArm (k + 1) + 1 := by
  rw [andersenTargetHook_two_mul_add_two, oddFerrersHookWeight_succ_eq_frobeniusArm hD hk]; omega

/-- On any non-empty self-conjugate diagram `D`, `andersenTargetHook D` is strictly decreasing on
`{j | j < 2 * D.durfee - 1}`. -/
theorem strictAntiOn_andersenTargetHook {D : YoungDiagram} (hD : D.IsSelfConjugate)
    (hne : D ≠ ⊥) : StrictAntiOn (andersenTargetHook D) (Set.Iio (2 * D.durfee - 1)) := by
  refine strictAntiOn_Iio_of_succ_lt fun j hj ↦ ?_
  rcases eq_or_ne j 0 with rfl | hj0
  · have hk : 1 < D.durfee := by omega
    have harm := D.strictAntiOn_frobeniusArm (by omega : 0 < D.durfee) hk (by omega)
    rw [andersenTargetHook_zero_eq_arm hD hne, show (0 : ℕ) + 1 = 2 * 0 + 1 by rfl,
      andersenTargetHook_odd_idx_eq_arm hD hk]
    change 4 * D.frobeniusArm 1 + 3 < 4 * D.frobeniusArm 0 + 1; omega
  · rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hk1 : k + 1 < D.durfee := by omega
      have hk2 : k + 2 < D.durfee := by omega
      have harm : D.frobeniusArm (k + 2) < D.frobeniusArm (k + 1) :=
        D.strictAntiOn_frobeniusArm hk1 hk2 (by omega)
      have h1 := andersenTargetHook_even_idx_eq_arm hD hk1
      have h2 := andersenTargetHook_odd_idx_eq_arm hD (k := k + 1) hk2
      rw [show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by omega] at h2 ⊢
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, h1, h2]
      change 4 * D.frobeniusArm (k + 2) + 3 < 4 * D.frobeniusArm (k + 1) + 1; omega
    · have hk : m + 1 < D.durfee := by omega
      rw [andersenTargetHook_odd_idx_eq_arm hD hk, show (2 * m + 1) + 1 = 2 * m + 2 by omega,
        andersenTargetHook_even_idx_eq_arm hD hk]; omega

/-- Every target hook length `andersenTargetHook D j` (`j < 2 * D.durfee - 1`) of a non-empty
self-conjugate diagram `D` is odd. -/
theorem odd_andersenTargetHook {D : YoungDiagram} (hD : D.IsSelfConjugate) (hne : D ≠ ⊥)
    {j : ℕ} (hj : j < 2 * D.durfee - 1) : Odd (andersenTargetHook D j) := by
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [andersenTargetHook_zero_eq_arm hD hne]; exact ⟨2 * D.frobeniusArm 0, by omega⟩
  · rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [show 2 * (k + 1) = 2 * k + 2 by omega,
        andersenTargetHook_even_idx_eq_arm hD (by omega : k + 1 < D.durfee)]
      exact ⟨2 * D.frobeniusArm (k + 1), by omega⟩
    · rw [andersenTargetHook_odd_idx_eq_arm hD (by omega : m + 1 < D.durfee)]
      exact ⟨2 * D.frobeniusArm (m + 1) + 1, by omega⟩

/-- Every element of `andersenTargetHooks D` for a self-conjugate diagram `D` is odd. -/
theorem odd_of_mem_andersenTargetHooks {D : YoungDiagram} (hD : D.IsSelfConjugate)
    {h : ℕ} (hh : h ∈ andersenTargetHooks D) : Odd h := by
  by_cases hne : D = ⊥
  · subst hne; simp at hh
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (andersenTargetHooks_of_ne_bot hne ▸ hh)
    exact odd_andersenTargetHook hD hne (Finset.mem_range.mp hj)

/-- For a self-conjugate diagram `D`, the main-diagonal hook set of `andersenDiagram D` equals
`andersenTargetHooks D`. -/
theorem mainDiagHooks_andersenDiagram {D : YoungDiagram} (hD : D.IsSelfConjugate) :
    (andersenDiagram D).mainDiagHooks = andersenTargetHooks D := by
  rw [andersenDiagram_def]
  exact YoungDiagram.mainDiagHooks_ofMainDiagHooks (fun _ hh ↦ odd_of_mem_andersenTargetHooks hD hh)

/-- For a non-empty self-conjugate diagram `D`, `(andersenDiagram D).durfee = 2 * D.durfee - 1`. -/
theorem durfee_andersenDiagram {D : YoungDiagram} (hD : D.IsSelfConjugate) (hne : D ≠ ⊥) :
    (andersenDiagram D).durfee = 2 * D.durfee - 1 := by
  rw [andersenDiagram_def,
    YoungDiagram.durfee_ofMainDiagHooks (fun _ hh ↦ odd_of_mem_andersenTargetHooks hD hh),
    andersenTargetHooks_of_ne_bot hne, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj
  exact (strictAntiOn_andersenTargetHook hD hne).injOn
    (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)

/-- For a non-empty self-conjugate diagram `D`, `(andersenDiagram D).durfee` is odd. -/
theorem odd_durfee_andersenDiagram {D : YoungDiagram} (hD : D.IsSelfConjugate) (hne : D ≠ ⊥) :
    Odd (andersenDiagram D).durfee := by
  have hd := durfee_pos_of_ne_bot hne
  rw [durfee_andersenDiagram hD hne]; exact ⟨D.durfee - 1, by omega⟩

/-- On a non-empty self-conjugate diagram `D`, the `j`-th main-diagonal hook length of
`andersenDiagram D` equals `andersenTargetHook D j` for every `j < 2 * D.durfee - 1`. -/
theorem mainDiagHook_andersenDiagram {D : YoungDiagram} (hD : D.IsSelfConjugate) (hne : D ≠ ⊥)
    {j : ℕ} (hj : j < 2 * D.durfee - 1) :
    (andersenDiagram D).mainDiagHook j = andersenTargetHook D j := by
  have hmd : (andersenDiagram D).mainDiagHooks =
      (Finset.range (2 * D.durfee - 1)).image (andersenTargetHook D) := by
    rw [mainDiagHooks_andersenDiagram hD, andersenTargetHooks_of_ne_bot hne]
  have hjc : j < (andersenDiagram D).mainDiagHooks.card := by
    rw [YoungDiagram.card_mainDiagHooks, durfee_andersenDiagram hD hne]; exact hj
  rw [← YoungDiagram.betaDescElem_mainDiagHooks hjc]
  exact descOrder_apply_of_strictAntiOn hmd (strictAntiOn_andersenTargetHook hD hne) hjc

/-- Step 1 hook length formula:
`(andersenDiagram D).mainDiagHook 0 = 2 * oddFerrersHookWeight D 0 - 1`. -/
theorem mainDiagHook_andersenDiagram_zero {D : YoungDiagram} (hD : D.IsSelfConjugate)
    (hne : D ≠ ⊥) : (andersenDiagram D).mainDiagHook 0 = 2 * oddFerrersHookWeight D 0 - 1 := by
  have hd := durfee_pos_of_ne_bot hne
  rw [mainDiagHook_andersenDiagram hD hne (by omega), andersenTargetHook_zero]

/-- Step 1 largest-part formula: the top row length of `andersenDiagram D` equals the outer odd
Ferrers hook weight `oddFerrersHookWeight D 0`. -/
theorem rowLen_andersenDiagram_zero {D : YoungDiagram} (hD : D.IsSelfConjugate) (hne : D ≠ ⊥) :
    (andersenDiagram D).rowLen 0 = oddFerrersHookWeight D 0 := by
  have hd := durfee_pos_of_ne_bot hne
  have hrel := (isSelfConjugate_andersenDiagram D).mainDiagHook_add_two_mul_add_one
    (by rw [durfee_andersenDiagram hD hne]; omega : 0 < (andersenDiagram D).durfee)
  have hw_pos : 0 < oddFerrersHookWeight D 0 := by
    rw [oddFerrersHookWeight_zero_eq_frobeniusArm hD hne]; omega
  rw [mainDiagHook_andersenDiagram_zero hD hne] at hrel; omega

/-- Step 2 upper hook length formula: for `k + 1 < D.durfee`,
`(andersenDiagram D).mainDiagHook (2 * k + 1) = oddFerrersHookWeight D (k + 1) + 1`. -/
theorem mainDiagHook_andersenDiagram_two_mul_add_one {D : YoungDiagram} (hD : D.IsSelfConjugate)
    (hne : D ≠ ⊥) {k : ℕ} (hk : k + 1 < D.durfee) :
    (andersenDiagram D).mainDiagHook (2 * k + 1) = oddFerrersHookWeight D (k + 1) + 1 := by
  rw [mainDiagHook_andersenDiagram hD hne (by omega), andersenTargetHook_two_mul_add_one]

/-- Step 2 lower hook length formula: for `k + 1 < D.durfee`,
`(andersenDiagram D).mainDiagHook (2 * k + 2) = oddFerrersHookWeight D (k + 1) - 1`. -/
theorem mainDiagHook_andersenDiagram_two_mul_add_two {D : YoungDiagram} (hD : D.IsSelfConjugate)
    (hne : D ≠ ⊥) {k : ℕ} (hk : k + 1 < D.durfee) :
    (andersenDiagram D).mainDiagHook (2 * k + 2) = oddFerrersHookWeight D (k + 1) - 1 := by
  rw [mainDiagHook_andersenDiagram hD hne (by omega), andersenTargetHook_two_mul_add_two]

/-- Paired row equality on `andersenDiagram D`: for every `k + 1 < D.durfee`, rows `2 * k + 1` and
`2 * k + 2` of `andersenDiagram D` have equal length `2 * (D.frobeniusArm (k + 1) + k + 1) + 1`. -/
theorem rowLen_andersenDiagram_pair {D : YoungDiagram} (hD : D.IsSelfConjugate) (hne : D ≠ ⊥)
    {k : ℕ} (hk : k + 1 < D.durfee) :
    (andersenDiagram D).rowLen (2 * k + 1) = 2 * (D.frobeniusArm (k + 1) + k + 1) + 1 ∧
      (andersenDiagram D).rowLen (2 * k + 2) = 2 * (D.frobeniusArm (k + 1) + k + 1) + 1 := by
  have hr1 := (isSelfConjugate_andersenDiagram D).mainDiagHook_add_two_mul_add_one
    (by rw [durfee_andersenDiagram hD hne]; omega : 2 * k + 1 < (andersenDiagram D).durfee)
  have hr2 := (isSelfConjugate_andersenDiagram D).mainDiagHook_add_two_mul_add_one
    (by rw [durfee_andersenDiagram hD hne]; omega : 2 * k + 2 < (andersenDiagram D).durfee)
  rw [mainDiagHook_andersenDiagram_two_mul_add_one hD hne hk,
    oddFerrersHookWeight_succ_eq_frobeniusArm hD hk] at hr1
  rw [mainDiagHook_andersenDiagram_two_mul_add_two hD hne hk,
    oddFerrersHookWeight_succ_eq_frobeniusArm hD hk] at hr2
  omega

/-- Size identity in terms of outer hook weight `|h_1|` and interior weight `t`: for any non-empty
self-conjugate diagram `D`,
`(andersenDiagram D).card = 2 * (oddFerrersHookWeight D 0 + oddFerrersInteriorWeight D) - 1`. -/
theorem card_andersenDiagram_eq_hookWeight_add_interior {D : YoungDiagram}
    (hD : D.IsSelfConjugate) (hne : D ≠ ⊥) :
    (andersenDiagram D).card =
      2 * (oddFerrersHookWeight D 0 + oddFerrersInteriorWeight D) - 1 := by
  have hd := durfee_pos_of_ne_bot hne
  rw [YoungDiagram.card_eq_sum_mainDiagHooks, mainDiagHooks_andersenDiagram hD,
    andersenTargetHooks_of_ne_bot hne, Finset.sum_image]
  · obtain ⟨m, hm⟩ : ∃ m, D.durfee = m + 1 := ⟨D.durfee - 1, by omega⟩
    have hsplit : ∑ j ∈ Finset.range (2 * (m + 1) - 1), andersenTargetHook D j =
        andersenTargetHook D 0 + ∑ k ∈ Finset.range m,
          (andersenTargetHook D (2 * k + 1) + andersenTargetHook D (2 * k + 2)) := by
      clear hm hd; induction m with
      | zero => simp
      | succ m ih =>
        have hr : 2 * (m + 1 + 1) - 1 = (2 * m + 1) + 1 + 1 := by omega
        have hm1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [hm1] at ih
        rw [hr, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
          show (2 * m + 1) + 1 = 2 * m + 2 by omega]; omega
    rw [hm, hsplit]
    have hpair : ∑ k ∈ Finset.range m,
          (andersenTargetHook D (2 * k + 1) + andersenTargetHook D (2 * k + 2)) =
        2 * ∑ k ∈ Finset.Ico 1 (m + 1), oddFerrersHookWeight D k := by
      rw [Finset.mul_sum]
      have hico : ∑ k ∈ Finset.Ico 1 (m + 1), 2 * oddFerrersHookWeight D k =
          ∑ k ∈ Finset.range m, 2 * oddFerrersHookWeight D (k + 1) := by
        refine Finset.sum_nbij' (fun k ↦ k - 1) (fun k ↦ k + 1)
          (fun k hk ↦ Finset.mem_range.mpr (by simp only [Finset.mem_Ico] at hk; omega))
          (fun k hk ↦ Finset.mem_Ico.mpr (by simp only [Finset.mem_range] at hk; omega))
          (fun k hk ↦ by simp only [Finset.mem_Ico] at hk; omega) (fun _ _ ↦ by omega)
          (fun k hk ↦ by simp only [Finset.mem_Ico] at hk; congr 2; omega)
      rw [hico]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hklt : k + 1 < D.durfee := by simp only [Finset.mem_range] at hk; omega
      have hw := oddFerrersHookWeight_succ_eq_frobeniusArm hD hklt
      rw [andersenTargetHook_two_mul_add_one, andersenTargetHook_two_mul_add_two]; omega
    rw [hpair, ← hm, ← oddFerrersInteriorWeight_def, andersenTargetHook_zero]
    have hw0 : 0 < oddFerrersHookWeight D 0 := by
      rw [oddFerrersHookWeight_zero_eq_frobeniusArm hD hne]; omega
    omega
  · intro i hi j hj
    exact (strictAntiOn_andersenTargetHook hD hne).injOn
      (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)

/-- Size identity `(andersenDiagram D).card = 2 * oddFerrersWeight D - 1` for any non-empty
self-conjugate diagram `D`. -/
theorem card_andersenDiagram {D : YoungDiagram} (hD : D.IsSelfConjugate) (hne : D ≠ ⊥) :
    (andersenDiagram D).card = 2 * oddFerrersWeight D - 1 := by
  rw [card_andersenDiagram_eq_hookWeight_add_interior hD hne,
    oddFerrersHookWeight_zero_add_interiorWeight hne]

/-- Every positive row length of `andersenDiagram D` is odd for any self-conjugate diagram `D`. -/
theorem odd_rowLen_andersenDiagram {D : YoungDiagram} (hD : D.IsSelfConjugate) {i : ℕ}
    (hi : 0 < (andersenDiagram D).rowLen i) : Odd ((andersenDiagram D).rowLen i) := by
  by_cases hne : D = ⊥
  · subst hne; simp at hi
  have hsc : (andersenDiagram D).IsSelfConjugate := isSelfConjugate_andersenDiagram D
  have hdur : (andersenDiagram D).durfee = 2 * D.durfee - 1 := durfee_andersenDiagram hD hne
  rcases lt_or_ge i (andersenDiagram D).durfee with hilt | hige
  · rcases eq_or_ne i 0 with rfl | hi0
    · rw [rowLen_andersenDiagram_zero hD hne]; exact odd_oddFerrersHookWeight_zero hD hne
    · rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [show 2 * (k + 1) = 2 * k + 2 by omega,
          (rowLen_andersenDiagram_pair hD hne (by omega)).2]
        exact ⟨D.frobeniusArm (k + 1) + k + 1, rfl⟩
      · rw [(rowLen_andersenDiagram_pair hD hne (by omega)).1]
        exact ⟨D.frobeniusArm (m + 1) + m + 1, rfl⟩
  · have hle_dur : (andersenDiagram D).rowLen i ≤ (andersenDiagram D).durfee := by
      by_contra! hgt
      have hcell := (andersenDiagram D).mem_iff_lt_rowLen.mpr hgt
      exact (lt_irrefl (andersenDiagram D).durfee)
        ((andersenDiagram D).lt_durfee_iff.mpr ((andersenDiagram D).up_left_mem hige le_rfl hcell))
    have hlt_r : i < (andersenDiagram D).rowLen ((andersenDiagram D).rowLen i - 1) :=
      (andersenDiagram D).mem_iff_lt_rowLen.mp (hsc.mem_swap_iff.mp
        ((andersenDiagram D).mem_iff_lt_rowLen.mpr (Nat.sub_lt hi Nat.one_pos)))
    have hge_r : (andersenDiagram D).rowLen ((andersenDiagram D).rowLen i) ≤ i := by
      by_contra! hlt'
      exact (lt_irrefl ((andersenDiagram D).rowLen i)) ((andersenDiagram D).mem_iff_lt_rowLen.mp
        (hsc.mem_swap_iff.mp ((andersenDiagram D).mem_iff_lt_rowLen.mpr hlt')))
    by_contra hnot_odd
    obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hnot_odd
    have hm_pos : 0 < m := by omega
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hr_eq : (andersenDiagram D).rowLen i = 2 * k + 2 := by omega
    have hk : k + 1 < D.durfee := by omega
    have hpair : (andersenDiagram D).rowLen (2 * k + 1) = (andersenDiagram D).rowLen (2 * k + 2) :=
      (rowLen_andersenDiagram_pair hD hne hk).1.trans (rowLen_andersenDiagram_pair hD hne hk).2.symm
    rw [hr_eq, show 2 * k + 2 - 1 = 2 * k + 1 by omega, hpair] at hlt_r
    rw [hr_eq] at hge_r; omega

/-! ### 2. Structural Characterization and Explicit Inverse Map -/

/-- On any self-conjugate diagram `M` whose positive row lengths are all odd, any index `j` with a
strict row drop `M.rowLen (j + 1) < M.rowLen j` is even. -/
theorem even_of_rowLen_succ_lt_of_odd_rows {M : YoungDiagram} (hM : M.IsSelfConjugate)
    (hodd : ∀ i, 0 < M.rowLen i → Odd (M.rowLen i)) {j : ℕ}
    (hj : M.rowLen (j + 1) < M.rowLen j) : Even j := by
  have hj_lt : j < M.rowLen (M.rowLen (j + 1)) :=
    M.mem_iff_lt_rowLen.mp (hM.mem_swap_iff.mp (M.mem_iff_lt_rowLen.mpr hj))
  have hnot_mem : (M.rowLen (j + 1), j + 1) ∉ M := fun h ↦
    (lt_irrefl (M.rowLen (j + 1))) (M.mem_iff_lt_rowLen.mp (hM.mem_swap_iff.mp h))
  have hi_le : M.rowLen (M.rowLen (j + 1)) ≤ j + 1 :=
    not_lt.mp (mt M.mem_iff_lt_rowLen.mpr hnot_mem)
  obtain ⟨k, hk⟩ := hodd (M.rowLen (j + 1)) (by omega)
  exact ⟨k, by omega⟩

/-- On any self-conjugate diagram `M` whose positive row lengths are all odd, every odd row index
`2 * k + 1` satisfies `M.rowLen (2 * k + 2) = M.rowLen (2 * k + 1)`. -/
theorem rowLen_two_mul_add_two_eq_of_odd_rows {M : YoungDiagram} (hM : M.IsSelfConjugate)
    (hodd : ∀ i, 0 < M.rowLen i → Odd (M.rowLen i)) (k : ℕ) :
    M.rowLen (2 * k + 2) = M.rowLen (2 * k + 1) := by
  rcases eq_or_lt_of_le (M.rowLen_anti (2 * k + 1) (2 * k + 2) (by omega)) with heq | hlt
  · exact heq
  · obtain ⟨m, hm⟩ := even_of_rowLen_succ_lt_of_odd_rows hM hodd hlt; omega

/-- Every non-empty self-conjugate diagram `M` whose positive row lengths are all odd has odd
Durfee square side length `M.durfee`. -/
theorem odd_durfee_of_odd_rows {M : YoungDiagram} (hM : M.IsSelfConjugate) (hne : M ≠ ⊥)
    (hodd : ∀ i, 0 < M.rowLen i → Odd (M.rowLen i)) : Odd M.durfee := by
  have hd : 0 < M.durfee := durfee_pos_of_ne_bot hne
  by_contra hnot_odd
  obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hnot_odd
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hrow_gt : 2 * k + 1 < M.rowLen (2 * k + 1) :=
    M.mem_iff_lt_rowLen.mp (M.lt_durfee_iff.mp (by omega : 2 * k + 1 < M.durfee))
  obtain ⟨q, hq⟩ := hodd (2 * k + 1) (by omega)
  have hpair := rowLen_two_mul_add_two_eq_of_odd_rows hM hodd k
  have hlt' := M.lt_durfee_iff.mpr
    (M.mem_iff_lt_rowLen.mpr (by omega : 2 * k + 2 < M.rowLen (2 * k + 2)))
  omega

/-- On any self-conjugate diagram `M` whose positive row lengths are all odd, paired interior
main-diagonal hooks satisfy `M.mainDiagHook (2 * k + 1) = M.mainDiagHook (2 * k + 2) + 2` whenever
`2 * k + 2 < M.durfee`. -/
theorem mainDiagHook_pair_of_odd_rows {M : YoungDiagram} (hM : M.IsSelfConjugate)
    (hodd : ∀ i, 0 < M.rowLen i → Odd (M.rowLen i)) {k : ℕ} (hk : 2 * k + 2 < M.durfee) :
    M.mainDiagHook (2 * k + 1) = M.mainDiagHook (2 * k + 2) + 2 := by
  have h1 := hM.mainDiagHook_add_two_mul_add_one (by omega : 2 * k + 1 < M.durfee)
  have h2 := hM.mainDiagHook_add_two_mul_add_one hk
  have hp := rowLen_two_mul_add_two_eq_of_odd_rows hM hodd k
  omega

/-- Inverse hook-merging sequence $\phi^{-1}$ on a self-conjugate diagram `M`: index `0` recovers
outer hook length `M.rowLen 0`, and index `k + 1` merges the `(2 * k + 1, 2 * k + 2)` hook pair into
a single principal hook of length `(M.mainDiagHook (2 * k + 1) - 1) / 2`. -/
def andersenInvHook (M : YoungDiagram) : ℕ → ℕ
  | 0 => M.rowLen 0
  | k + 1 => (M.mainDiagHook (2 * k + 1) - 1) / 2

/-- Definitional formula for `andersenInvHook`. -/
theorem andersenInvHook_def (M : YoungDiagram) (i : ℕ) :
    andersenInvHook M i =
      match i with
      | 0 => M.rowLen 0
      | k + 1 => (M.mainDiagHook (2 * k + 1) - 1) / 2 := by rfl

@[simp, grind =] theorem andersenInvHook_zero (M : YoungDiagram) :
    andersenInvHook M 0 = M.rowLen 0 := by rfl

@[simp, grind =] theorem andersenInvHook_succ (M : YoungDiagram) (k : ℕ) :
    andersenInvHook M (k + 1) = (M.mainDiagHook (2 * k + 1) - 1) / 2 := by rfl

/-- Finite set of merged main-diagonal hook lengths for the inverse map $\phi^{-1}$. -/
def andersenInvHooks (M : YoungDiagram) : Finset ℕ :=
  (Finset.range ((M.durfee + 1) / 2)).image (andersenInvHook M)

/-- Definitional formula for `andersenInvHooks`. -/
theorem andersenInvHooks_def (M : YoungDiagram) :
    andersenInvHooks M = (Finset.range ((M.durfee + 1) / 2)).image (andersenInvHook M) := by rfl

/-- Inverse Young diagram reconstructed from `andersenInvHooks M` via
`YoungDiagram.ofMainDiagHooks`. -/
def andersenInvDiagram (M : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofMainDiagHooks (andersenInvHooks M)

/-- Definitional formula for `andersenInvDiagram`. -/
theorem andersenInvDiagram_def (M : YoungDiagram) :
    andersenInvDiagram M = YoungDiagram.ofMainDiagHooks (andersenInvHooks M) := by rfl

@[simp] theorem andersenInvDiagram_bot : andersenInvDiagram ⊥ = ⊥ := by
  simp [andersenInvDiagram_def, andersenInvHooks_def]

/-- Every diagram reconstructed by `andersenInvDiagram M` is self-conjugate. -/
theorem isSelfConjugate_andersenInvDiagram (M : YoungDiagram) :
    (andersenInvDiagram M).IsSelfConjugate := by
  rw [andersenInvDiagram_def]; exact YoungDiagram.isSelfConjugate_ofMainDiagHooks _

/-- Left-inverse property on Young diagrams: for any self-conjugate diagram `D`,
`andersenInvDiagram (andersenDiagram D) = D`. -/
theorem andersenInvDiagram_andersenDiagram {D : YoungDiagram} (hD : D.IsSelfConjugate) :
    andersenInvDiagram (andersenDiagram D) = D := by
  by_cases hne : D = ⊥
  · subst hne; simp
  have hdur : ((andersenDiagram D).durfee + 1) / 2 = D.durfee := by
    have := durfee_pos_of_ne_bot hne; rw [durfee_andersenDiagram hD hne]; omega
  have hhooks : andersenInvHooks (andersenDiagram D) = D.mainDiagHooks := by
    rw [andersenInvHooks_def, hdur, YoungDiagram.mainDiagHooks_def]
    refine Finset.image_congr fun i hi ↦ ?_
    have hilt := Finset.mem_range.mp hi
    rcases i with _ | k
    · rw [andersenInvHook_zero, rowLen_andersenDiagram_zero hD hne, oddFerrersHookWeight_zero hne]
    · rw [andersenInvHook_succ, mainDiagHook_andersenDiagram_two_mul_add_one hD hne hilt,
        oddFerrersHookWeight_succ hilt]
      exact (fun x : ℕ ↦ (by omega : (2 * x + 1 - 1) / 2 = x)) (D.mainDiagHook (k + 1))
  rw [andersenInvDiagram_def, hhooks, YoungDiagram.ofMainDiagHooks_mainDiagHooks hD]

private theorem andersenInvHook_eq_mod_arm {M : YoungDiagram} (hM : M.IsSelfConjugate)
    (hodd : ∀ i, 0 < M.rowLen i → Odd (M.rowLen i)) {k : ℕ} (hk : 2 * k + 1 < M.durfee) :
    ∃ a : ℕ, M.rowLen (2 * k + 1) = 2 * (a + k + 1) + 1 ∧
      M.mainDiagHook (2 * k + 1) = 4 * a + 3 ∧
      andersenInvHook M (k + 1) = 2 * a + 1 := by
  have hgt : 2 * k + 1 < M.rowLen (2 * k + 1) := M.mem_iff_lt_rowLen.mp (M.lt_durfee_iff.mp hk)
  obtain ⟨b, hb⟩ := hodd (2 * k + 1) (by omega)
  obtain ⟨a, rfl⟩ : ∃ a, b = a + k + 1 := ⟨b - k - 1, by omega⟩
  have hm := hM.mainDiagHook_add_two_mul_add_one hk
  have hm_eq : M.mainDiagHook (2 * k + 1) = 4 * a + 3 := by omega
  refine ⟨a, hb, hm_eq, ?_⟩
  rw [andersenInvHook_succ, hm_eq]
  exact (fun x : ℕ ↦ (by omega : (4 * x + 3 - 1) / 2 = 2 * x + 1)) a

/-- On any non-empty self-conjugate diagram `M` whose positive row lengths are all odd,
`andersenInvHook M` is strictly decreasing on `{i | i < (M.durfee + 1) / 2}`. -/
theorem strictAntiOn_andersenInvHook {M : YoungDiagram} (hM : M.IsSelfConjugate) (hne : M ≠ ⊥)
    (hodd : ∀ i, 0 < M.rowLen i → Odd (M.rowLen i)) :
    StrictAntiOn (andersenInvHook M) (Set.Iio ((M.durfee + 1) / 2)) := by
  obtain ⟨d, hd_eq⟩ := odd_durfee_of_odd_rows hM hne hodd
  refine strictAntiOn_Iio_of_succ_lt fun i hi ↦ ?_
  rcases i with _ | k
  · obtain ⟨a, hrow1, _, hinv1⟩ := andersenInvHook_eq_mod_arm hM hodd (k := 0) (by omega)
    have hle01 : M.rowLen 1 ≤ M.rowLen 0 := M.rowLen_anti 0 1 (by omega)
    have hrow1' : M.rowLen 1 = 2 * a + 3 := by
      change M.rowLen (2 * 0 + 1) = 2 * a + 3; rw [hrow1]; omega
    rw [andersenInvHook_zero, hinv1]; omega
  · obtain ⟨a₁, hrow1, _, hinv1⟩ := andersenInvHook_eq_mod_arm hM hodd (k := k) (by omega)
    obtain ⟨a₂, hrow2, _, hinv2⟩ := andersenInvHook_eq_mod_arm hM hodd (k := k + 1) (by omega)
    have hanti := M.rowLen_anti (2 * k + 1) (2 * (k + 1) + 1) (by omega)
    rw [hinv1, hinv2]; omega

/-- Every element of `andersenInvHooks M` is odd when `M` is self-conjugate with all positive row
lengths odd. -/
theorem odd_of_mem_andersenInvHooks {M : YoungDiagram} (hM : M.IsSelfConjugate)
    (hodd : ∀ i, 0 < M.rowLen i → Odd (M.rowLen i)) {h : ℕ} (hh : h ∈ andersenInvHooks M) :
    Odd h := by
  by_cases hne : M = ⊥
  · subst hne; simp [andersenInvHooks_def] at hh
  obtain ⟨d, hd_eq⟩ := odd_durfee_of_odd_rows hM hne hodd
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (andersenInvHooks_def M ▸ hh)
  have hilt : i < d + 1 := by simp only [Finset.mem_range] at hi; omega
  rcases i with _ | k
  · rw [andersenInvHook_zero]
    exact hodd 0 (M.mem_iff_lt_rowLen.mp (M.lt_durfee_iff.mp (by omega : 0 < M.durfee)))
  · obtain ⟨a, _, _, hinv⟩ := andersenInvHook_eq_mod_arm hM hodd (k := k) (by omega)
    rw [hinv]; exact ⟨a, rfl⟩

/-- On any non-empty self-conjugate diagram `M` whose positive row lengths are all odd, the `i`-th
main-diagonal hook length of `andersenInvDiagram M` equals `andersenInvHook M i` for every
`i < (M.durfee + 1) / 2`. -/
theorem mainDiagHook_andersenInvDiagram {M : YoungDiagram} (hM : M.IsSelfConjugate) (hne : M ≠ ⊥)
    (hodd : ∀ i, 0 < M.rowLen i → Odd (M.rowLen i)) {i : ℕ} (hi : i < (M.durfee + 1) / 2) :
    (andersenInvDiagram M).mainDiagHook i = andersenInvHook M i := by
  have hodd_set : ∀ h ∈ andersenInvHooks M, Odd h :=
    fun _ hh ↦ odd_of_mem_andersenInvHooks hM hodd hh
  have hmd : (andersenInvDiagram M).mainDiagHooks =
      (Finset.range ((M.durfee + 1) / 2)).image (andersenInvHook M) := by
    rw [andersenInvDiagram_def, YoungDiagram.mainDiagHooks_ofMainDiagHooks hodd_set,
      andersenInvHooks_def]
  have hic : i < (andersenInvDiagram M).mainDiagHooks.card := by
    rw [YoungDiagram.card_mainDiagHooks, andersenInvDiagram_def,
      YoungDiagram.durfee_ofMainDiagHooks hodd_set, andersenInvHooks_def,
      Finset.card_image_of_injOn, Finset.card_range]
    · exact hi
    · intro a ha b hb
      exact (strictAntiOn_andersenInvHook hM hne hodd).injOn
        (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
  rw [← YoungDiagram.betaDescElem_mainDiagHooks hic]
  exact descOrder_apply_of_strictAntiOn hmd (strictAntiOn_andersenInvHook hM hne hodd) hic

/-- Right-inverse property on Young diagrams: for any self-conjugate diagram `M` whose positive row
lengths are all odd, `andersenDiagram (andersenInvDiagram M) = M`. -/
theorem andersenDiagram_andersenInvDiagram {M : YoungDiagram} (hM : M.IsSelfConjugate)
    (hodd : ∀ i, 0 < M.rowLen i → Odd (M.rowLen i)) :
    andersenDiagram (andersenInvDiagram M) = M := by
  by_cases hne : M = ⊥
  · subst hne; simp
  obtain ⟨d, hd_eq⟩ := odd_durfee_of_odd_rows hM hne hodd
  let D := andersenInvDiagram M
  have hscD : D.IsSelfConjugate := isSelfConjugate_andersenInvDiagram M
  have hodd_set : ∀ h ∈ andersenInvHooks M, Odd h :=
    fun _ hh ↦ odd_of_mem_andersenInvHooks hM hodd hh
  have hdurD : D.durfee = d + 1 := by
    dsimp only [D]
    rw [andersenInvDiagram_def, YoungDiagram.durfee_ofMainDiagHooks hodd_set,
      andersenInvHooks_def, Finset.card_image_of_injOn, Finset.card_range]
    · omega
    · intro a ha b hb
      exact (strictAntiOn_andersenInvHook hM hne hodd).injOn
        (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
  have hneD : D ≠ ⊥ := fun hbot ↦ by rw [hbot, YoungDiagram.durfee_bot] at hdurD; omega
  apply YoungDiagram.eq_of_mainDiagHooks_eq (isSelfConjugate_andersenDiagram D) hM
  rw [mainDiagHooks_andersenDiagram hscD, andersenTargetHooks_of_ne_bot hneD,
    YoungDiagram.mainDiagHooks_def, hdurD, show 2 * (d + 1) - 1 = M.durfee by omega]
  refine Finset.image_congr fun j hj ↦ ?_
  have hjlt : j < M.durfee := Finset.mem_range.mp hj
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [andersenTargetHook_zero, oddFerrersHookWeight_zero hneD]
    have hm0 := mainDiagHook_andersenInvDiagram hM hne hodd (i := 0) (by omega)
    have hr0 := hM.mainDiagHook_add_two_mul_add_one (by omega : 0 < M.durfee)
    dsimp only [D] at hm0 ⊢; rw [hm0, andersenInvHook_zero]; omega
  · rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hkD : k + 1 < D.durfee := by omega
      have hmk := mainDiagHook_andersenInvDiagram hM hne hodd (i := k + 1) (by omega)
      have hpair := mainDiagHook_pair_of_odd_rows hM hodd (k := k) (by omega)
      obtain ⟨a, _, hm_odd, hinv⟩ := andersenInvHook_eq_mod_arm hM hodd (k := k) (by omega)
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, andersenTargetHook_two_mul_add_two,
        oddFerrersHookWeight_succ hkD]
      dsimp only [D] at hmk ⊢; rw [hmk, hinv]; omega
    · have hkD : m + 1 < D.durfee := by omega
      have hmk := mainDiagHook_andersenInvDiagram hM hne hodd (i := m + 1) (by omega)
      obtain ⟨a, _, hm_odd, hinv⟩ := andersenInvHook_eq_mod_arm hM hodd (k := m) (by omega)
      rw [andersenTargetHook_two_mul_add_one, oddFerrersHookWeight_succ hkD]
      dsimp only [D] at hmk ⊢; rw [hmk, hinv]; omega

/-- Odd Ferrers weight of `andersenInvDiagram M`: for any non-empty self-conjugate diagram `M`
whose positive row lengths are all odd,
`2 * oddFerrersWeight (andersenInvDiagram M) - 1 = M.card`. -/
theorem two_mul_oddFerrersWeight_andersenInvDiagram_sub_one {M : YoungDiagram}
    (hM : M.IsSelfConjugate) (hne : M ≠ ⊥)
    (hodd : ∀ i, 0 < M.rowLen i → Odd (M.rowLen i)) :
    2 * oddFerrersWeight (andersenInvDiagram M) - 1 = M.card := by
  obtain ⟨d, hd_eq⟩ := odd_durfee_of_odd_rows hM hne hodd
  have hodd_set : ∀ h ∈ andersenInvHooks M, Odd h :=
    fun _ hh ↦ odd_of_mem_andersenInvHooks hM hodd hh
  have hneD : andersenInvDiagram M ≠ ⊥ := fun hbot ↦ by
    have hdur : (andersenInvDiagram M).durfee = (andersenInvHooks M).card := by
      rw [andersenInvDiagram_def, YoungDiagram.durfee_ofMainDiagHooks hodd_set]
    rw [hbot, YoungDiagram.durfee_bot, andersenInvHooks_def, Finset.card_image_of_injOn,
      Finset.card_range] at hdur
    · omega
    · intro a ha b hb
      exact (strictAntiOn_andersenInvHook hM hne hodd).injOn
        (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
  have hcard := card_andersenDiagram (isSelfConjugate_andersenInvDiagram M) hneD
  rw [andersenDiagram_andersenInvDiagram hM hodd] at hcard; exact hcard.symm

/-! ### 3. Bundled Equivalence, Theorem 1, and Graded Union Bijection -/

private theorem odd_rowLen_of_mem_selfConjOddParts {m : ℕ} {μ : Nat.Partition m}
    (hμ : μ ∈ selfConjOddParts m) {i : ℕ} (hi : 0 < (YoungDiagram.ofPartition μ).rowLen i) :
    Odd ((YoungDiagram.ofPartition μ).rowLen i) := by
  obtain ⟨_, hparts⟩ := mem_selfConjOddParts_iff_parts.mp hμ
  have hlt_len : i < (YoungDiagram.ofPartition μ).rowLens.length := by
    rw [YoungDiagram.length_rowLens]
    exact YoungDiagram.lt_colLen_zero_of_mem (YoungDiagram.mem_iff_lt_rowLen.mpr hi)
  have hmem_rowLens : (YoungDiagram.ofPartition μ).rowLen i ∈
      (YoungDiagram.ofPartition μ).rowLens := by
    rw [← YoungDiagram.get_rowLens (h := hlt_len)]; exact List.getElem_mem hlt_len
  rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts] at hmem_rowLens
  exact hparts _ ((Multiset.mem_sort (· ≥ ·)).mp hmem_rowLens)

private theorem card_andersenDiagram_of_mem {n : ℕ} (D : selfConjOddFerrers (2 * n + 1)) :
    (andersenDiagram D.1).card = 4 * n + 1 := by
  obtain ⟨hsc, hw⟩ := mem_selfConjOddFerrers.mp D.2
  rw [card_andersenDiagram hsc (ne_bot_of_mem_selfConjOddFerrers (by omega) D.2), hw]; omega

/-- Forward map $\phi : \mathcal{O}_{2n+1} \to \mathcal{S}_{4n+1}$ sending a self-conjugate odd
Ferrers graph `D` of weight `2 * n + 1` to the self-conjugate odd-parts partition of `4 * n + 1`
with diagram `andersenDiagram D`. -/
def andersenMap (n : ℕ) (D : selfConjOddFerrers (2 * n + 1)) : selfConjOddParts (4 * n + 1) :=
  ⟨(andersenDiagram D.1).toPartition (card_andersenDiagram_of_mem D), by
    obtain ⟨hsc, _⟩ := mem_selfConjOddFerrers.mp D.2
    refine mem_selfConjOddParts_iff_parts.mpr ⟨?_, fun p hp ↦ ?_⟩
    · rw [Nat.Partition.isSelfConjugate_iff_ofPartition, YoungDiagram.ofPartition_toPartition]
      exact isSelfConjugate_andersenDiagram D.1
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Multiset.mem_coe.mp hp)
      rw [YoungDiagram.get_rowLens]; refine odd_rowLen_andersenDiagram hsc ?_
      rw [← YoungDiagram.get_rowLens (h := hi)]
      exact (andersenDiagram D.1).pos_of_mem_rowLens _ (List.getElem_mem hi)⟩

/-- Definitional formula for the underlying partition of `andersenMap n D`. -/
theorem andersenMap_def (n : ℕ) (D : selfConjOddFerrers (2 * n + 1)) :
    YoungDiagram.ofPartition (andersenMap n D).1 = andersenDiagram D.1 :=
  YoungDiagram.ofPartition_toPartition (card_andersenDiagram_of_mem D)

@[simp] theorem ofPartition_andersenMap (n : ℕ) (D : selfConjOddFerrers (2 * n + 1)) :
    YoungDiagram.ofPartition (andersenMap n D).1 = andersenDiagram D.1 :=
  andersenMap_def n D

@[simp] theorem parts_andersenMap (n : ℕ) (D : selfConjOddFerrers (2 * n + 1)) :
    (andersenMap n D).1.parts = (andersenDiagram D.1).rowLens := by rfl

/-- Inverse map $\phi^{-1} : \mathcal{S}_{4n+1} \to \mathcal{O}_{2n+1}$ sending a self-conjugate
partition `μ` of `4 * n + 1` into odd parts to `andersenInvDiagram (YoungDiagram.ofPartition μ)`. -/
def andersenInvMap (n : ℕ) (μ : selfConjOddParts (4 * n + 1)) :
    selfConjOddFerrers (2 * n + 1) :=
  ⟨andersenInvDiagram (YoungDiagram.ofPartition μ.1), by
    let M := YoungDiagram.ofPartition μ.1
    have hscM : M.IsSelfConjugate :=
      Nat.Partition.isSelfConjugate_iff_ofPartition.mp (mem_selfConjOddParts.mp μ.2).1
    have hcardM : M.card = 4 * n + 1 := YoungDiagram.card_ofPartition μ.1
    have hneM : M ≠ ⊥ := fun hbot ↦ by
      have h0 : M.card = 0 := by rw [hbot]; rfl
      omega
    have hw := two_mul_oddFerrersWeight_andersenInvDiagram_sub_one hscM hneM
      (fun _ hi ↦ odd_rowLen_of_mem_selfConjOddParts μ.2 hi)
    rw [hcardM] at hw
    exact mem_selfConjOddFerrers.mpr ⟨isSelfConjugate_andersenInvDiagram M,
      (fun x : ℕ ↦ fun hx : 2 * x - 1 = 4 * n + 1 ↦ (by omega : x = 2 * n + 1)) _ hw⟩⟩

/-- Definitional formula for `andersenInvMap`. -/
theorem andersenInvMap_def (n : ℕ) (μ : selfConjOddParts (4 * n + 1)) :
    (andersenInvMap n μ).1 = andersenInvDiagram (YoungDiagram.ofPartition μ.1) := by rfl

@[simp] theorem coe_andersenInvMap (n : ℕ) (μ : selfConjOddParts (4 * n + 1)) :
    (andersenInvMap n μ).1 = andersenInvDiagram (YoungDiagram.ofPartition μ.1) := by rfl

/-- Andersen's hook-splitting bijection $\phi : \mathcal{O}_{2n+1} \simeq \mathcal{S}_{4n+1}$
between self-conjugate odd Ferrers graphs of weight `2 * n + 1` and self-conjugate partitions of
`4 * n + 1` into odd parts. -/
def andersenBij (n : ℕ) : selfConjOddFerrers (2 * n + 1) ≃ selfConjOddParts (4 * n + 1) where
  toFun := andersenMap n
  invFun := andersenInvMap n
  left_inv D := by
    apply Subtype.ext; rw [coe_andersenInvMap, ofPartition_andersenMap]
    exact andersenInvDiagram_andersenDiagram (mem_selfConjOddFerrers.mp D.2).1
  right_inv μ := by
    apply Subtype.ext; apply YoungDiagram.ofPartition_injective
    rw [ofPartition_andersenMap, coe_andersenInvMap]
    exact andersenDiagram_andersenInvDiagram
      (Nat.Partition.isSelfConjugate_iff_ofPartition.mp (mem_selfConjOddParts.mp μ.2).1)
      (fun _ hi ↦ odd_rowLen_of_mem_selfConjOddParts μ.2 hi)

@[simp] theorem andersenBij_apply (n : ℕ) (D : selfConjOddFerrers (2 * n + 1)) :
    andersenBij n D = andersenMap n D := by rfl

@[simp] theorem andersenBij_symm_apply (n : ℕ) (μ : selfConjOddParts (4 * n + 1)) :
    (andersenBij n).symm μ = andersenInvMap n μ := by rfl

/-- Equinumerosity $|\mathcal{O}_{2n+1}| = |\mathcal{S}_{4n+1}|$ of self-conjugate odd Ferrers
graphs of `2 * n + 1` and self-conjugate partitions of `4 * n + 1` into odd parts for every
`n : ℕ`. -/
theorem card_selfConjOddFerrers_eq_card_selfConjOddParts (n : ℕ) :
    (selfConjOddFerrers (2 * n + 1)).card = (selfConjOddParts (4 * n + 1)).card := by
  rw [← Fintype.card_coe (selfConjOddFerrers (2 * n + 1)),
    ← Fintype.card_coe (selfConjOddParts (4 * n + 1))]
  exact Fintype.card_congr (andersenBij n)

private theorem mem_selfConjOddFerrersUnion_iff_props {D : YoungDiagram} :
    D ∈ selfConjOddFerrersUnion ↔ D.IsSelfConjugate ∧ 3 ≤ oddFerrersWeight D := by
  rw [mem_selfConjOddFerrersUnion]
  refine ⟨fun ⟨n, hn, hsc, hw⟩ ↦ ⟨hsc, by omega⟩, fun ⟨hsc, hge⟩ ↦ ?_⟩
  obtain ⟨n, hn⟩ := odd_oddFerrersWeight hsc (fun h ↦ by rw [h, oddFerrersWeight_bot] at hge; omega)
  exact ⟨n, by omega, hsc, hn⟩

private theorem mem_selfConjOddFerrers_of_mem_union (D : selfConjOddFerrersUnion) :
    D.1 ∈ selfConjOddFerrers (2 * ((oddFerrersWeight D.1 - 1) / 2) + 1) := by
  obtain ⟨hsc, hge⟩ := mem_selfConjOddFerrersUnion_iff_props.mp D.2
  obtain ⟨m, hm⟩ := odd_oddFerrersWeight hsc (fun h ↦ by rw [h, oddFerrersWeight_bot] at hge; omega)
  exact mem_selfConjOddFerrers.mpr ⟨hsc, by omega⟩

private theorem union_toFun_mem (D : selfConjOddFerrersUnion) :
    let n := (oddFerrersWeight D.1 - 1) / 2
    let μ := andersenBij n ⟨D.1, mem_selfConjOddFerrers_of_mem_union D⟩
    (⟨4 * n + 1, μ.1⟩ : Σ m : ℕ, Nat.Partition m) ∈ selfConjOddPartsUnion := by
  obtain ⟨hsc, hge⟩ := mem_selfConjOddFerrersUnion_iff_props.mp D.2
  obtain ⟨m, hm⟩ := odd_oddFerrersWeight hsc (fun h ↦ by rw [h, oddFerrersWeight_bot] at hge; omega)
  let n := (oddFerrersWeight D.1 - 1) / 2
  let μ := andersenBij n ⟨D.1, mem_selfConjOddFerrers_of_mem_union D⟩
  exact mem_selfConjOddPartsUnion.mpr ⟨n, by dsimp only [n]; omega, μ.1,
    mem_selfConjOddParts.mp μ.2, rfl⟩

private theorem union_invFun_mem (x : selfConjOddPartsUnion) :
    andersenInvDiagram (YoungDiagram.ofPartition x.1.2) ∈ selfConjOddFerrersUnion := by
  rcases x with ⟨⟨m, μ⟩, hx⟩
  obtain ⟨n, hn_pos, ν, hν, heq⟩ := mem_selfConjOddPartsUnion.mp hx
  cases congrArg Sigma.fst heq; cases eq_of_heq (Sigma.mk.inj heq).2
  obtain ⟨hscD, hwD⟩ := mem_selfConjOddFerrers.mp
    ((andersenBij n).symm ⟨ν, mem_selfConjOddParts.mpr ⟨hν.1, hν.2⟩⟩).2
  exact mem_selfConjOddFerrersUnion.mpr ⟨n, hn_pos, hscD, hwD⟩

/-- Graded union bijection $\mathcal{O} \simeq \mathcal{S}$ induced by `andersenBij` across all
positive indices `n > 0`. -/
def andersenUnionBij : selfConjOddFerrersUnion ≃ selfConjOddPartsUnion where
  toFun D := ⟨⟨4 * ((oddFerrersWeight D.1 - 1) / 2) + 1, (andersenBij
    ((oddFerrersWeight D.1 - 1) / 2) ⟨D.1, mem_selfConjOddFerrers_of_mem_union D⟩).1⟩,
    union_toFun_mem D⟩
  invFun x := ⟨andersenInvDiagram (YoungDiagram.ofPartition x.1.2), union_invFun_mem x⟩
  left_inv D := by
    apply Subtype.ext
    change andersenInvDiagram (YoungDiagram.ofPartition (andersenBij
      ((oddFerrersWeight D.1 - 1) / 2) ⟨D.1, mem_selfConjOddFerrers_of_mem_union D⟩).1) = D.1
    rw [andersenBij_apply, ofPartition_andersenMap]
    exact andersenInvDiagram_andersenDiagram (mem_selfConjOddFerrersUnion_iff_props.mp D.2).1
  right_inv x := by
    rcases x with ⟨⟨m, μ⟩, hx⟩
    obtain ⟨n, hn_pos, ν, hν, heq⟩ := mem_selfConjOddPartsUnion.mp hx
    cases congrArg Sigma.fst heq; cases eq_of_heq (Sigma.mk.inj heq).2
    let D := (andersenBij n).symm ⟨ν, mem_selfConjOddParts.mpr ⟨hν.1, hν.2⟩⟩
    obtain ⟨_, hwD⟩ := mem_selfConjOddFerrers.mp D.2
    have hd_eq : andersenInvDiagram (YoungDiagram.ofPartition ν) = D.1 := by
      dsimp only [D]; rw [andersenBij_symm_apply, coe_andersenInvMap]
    have hn_w : (oddFerrersWeight (andersenInvDiagram (YoungDiagram.ofPartition ν)) - 1) / 2 =
        n := by rw [hd_eq]; omega
    apply Subtype.ext
    have key : ∀ {k : ℕ} (hk : k = 4 * n + 1) (p : Nat.Partition k),
        YoungDiagram.ofPartition p = YoungDiagram.ofPartition ν →
        (⟨k, p⟩ : Σ r : ℕ, Nat.Partition r) = ⟨4 * n + 1, ν⟩ := by
      rintro k rfl p hp; exact congrArg (Sigma.mk _) (YoungDiagram.ofPartition_injective hp)
    refine key (by change 4 * ((oddFerrersWeight
        (andersenInvDiagram (YoungDiagram.ofPartition ν)) - 1) / 2) + 1 = 4 * n + 1; rw [hn_w]) _ ?_
    rw [andersenBij_apply, ofPartition_andersenMap]
    exact andersenDiagram_andersenInvDiagram
      (Nat.Partition.isSelfConjugate_iff_ofPartition.mp hν.1)
      (fun _ hi ↦ odd_rowLen_of_mem_selfConjOddParts (mem_selfConjOddParts.mpr ⟨hν.1, hν.2⟩) hi)

@[simp]
theorem andersenUnionBij_apply_fst (D : selfConjOddFerrersUnion) :
    (andersenUnionBij D).1.1 = 2 * oddFerrersWeight D.1 - 1 := by
  obtain ⟨hsc, hge⟩ := mem_selfConjOddFerrersUnion_iff_props.mp D.2
  obtain ⟨m, hm⟩ := odd_oddFerrersWeight hsc (fun h ↦ by rw [h, oddFerrersWeight_bot] at hge; omega)
  change 4 * ((oddFerrersWeight D.1 - 1) / 2) + 1 = 2 * oddFerrersWeight D.1 - 1; omega

@[simp]
theorem ofPartition_andersenUnionBij_apply (D : selfConjOddFerrersUnion) :
    YoungDiagram.ofPartition (andersenUnionBij D).1.2 = andersenDiagram D.1 := by
  change YoungDiagram.ofPartition (andersenBij ((oddFerrersWeight D.1 - 1) / 2)
    ⟨D.1, mem_selfConjOddFerrers_of_mem_union D⟩).1 = andersenDiagram D.1
  rw [andersenBij_apply, ofPartition_andersenMap]

@[simp]
theorem andersenUnionBij_symm_apply (x : selfConjOddPartsUnion) :
    ((andersenUnionBij.symm x) : YoungDiagram) =
      andersenInvDiagram (YoungDiagram.ofPartition x.1.2) := by rfl

/-! ### 4. Worked Example: `3 + 5 + 3` in $\mathcal{O}_{11}$ to `5 + 5 + 5 + 3 + 3` -/

/-- Target hook `0` (`\eta_1`) of `exampleThreeFiveThree` has length `9`. -/
theorem andersenTargetHook_exampleThreeFiveThree_zero :
    andersenTargetHook exampleThreeFiveThree 0 = 9 := by
  rw [andersenTargetHook_zero, oddFerrersHookWeight_exampleThreeFiveThree_zero]

/-- Target hook `1` (`\eta_2`) of `exampleThreeFiveThree` has length `7`. -/
theorem andersenTargetHook_exampleThreeFiveThree_one :
    andersenTargetHook exampleThreeFiveThree 1 = 7 :=
  (andersenTargetHook_two_mul_add_one exampleThreeFiveThree 0).trans
    (congrArg (· + 1) oddFerrersHookWeight_exampleThreeFiveThree_one)

/-- Target hook `2` (`\eta_3`) of `exampleThreeFiveThree` has length `5`. -/
theorem andersenTargetHook_exampleThreeFiveThree_two :
    andersenTargetHook exampleThreeFiveThree 2 = 5 :=
  (andersenTargetHook_two_mul_add_two exampleThreeFiveThree 0).trans
    (congrArg (· - 1) oddFerrersHookWeight_exampleThreeFiveThree_one)

/-- The target diagram `andersenDiagram exampleThreeFiveThree` has row lengths `[5, 5, 5, 3, 3]`. -/
theorem rowLens_andersenDiagram_exampleThreeFiveThree :
    (andersenDiagram exampleThreeFiveThree).rowLens = [5, 5, 5, 3, 3] := by
  have hne : exampleThreeFiveThree ≠ ⊥ :=
    ne_bot_of_mem_selfConjOddFerrers (by decide) exampleThreeFiveThree_mem_selfConjOddFerrers
  let N : YoungDiagram := YoungDiagram.ofRowLens [5, 5, 5, 3, 3] (by decide)
  have hN_sc : N.IsSelfConjugate := by
    rw [YoungDiagram.isSelfConjugate_iff, YoungDiagram.ext_iff, Finset.ext_iff]; intro ⟨i, j⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose]
    dsimp only [Prod.swap, N]; rw [YoungDiagram.mem_ofRowLens, YoungDiagram.mem_ofRowLens]
    rcases i with _ | _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | _ | j <;> simp
  have hN_dur : N.durfee = 3 := by
    have h2 : 2 < N.durfee := by
      rw [YoungDiagram.lt_durfee_iff, YoungDiagram.mem_iff_lt_rowLen]
      exact (YoungDiagram.rowLen_ofRowLens (w := [5, 5, 5, 3, 3]) ⟨2, by decide⟩).symm ▸ by decide
    have h3 : ¬ (3 < N.durfee) := by
      rw [YoungDiagram.lt_durfee_iff, YoungDiagram.mem_iff_lt_rowLen]
      exact (YoungDiagram.rowLen_ofRowLens (w := [5, 5, 5, 3, 3]) ⟨3, by decide⟩).symm ▸ by decide
    omega
  have hN_h : N.mainDiagHook 0 = 9 ∧ N.mainDiagHook 1 = 7 ∧ N.mainDiagHook 2 = 5 := by
    have hr0 := hN_sc.mainDiagHook_add_two_mul_add_one (by omega : 0 < N.durfee)
    have hr1 := hN_sc.mainDiagHook_add_two_mul_add_one (by omega : 1 < N.durfee)
    have hr2 := hN_sc.mainDiagHook_add_two_mul_add_one (by omega : 2 < N.durfee)
    have hw0 : N.rowLen 0 = 5 := YoungDiagram.rowLen_ofRowLens (w := [5, 5, 5, 3, 3]) ⟨0, by decide⟩
    have hw1 : N.rowLen 1 = 5 := YoungDiagram.rowLen_ofRowLens (w := [5, 5, 5, 3, 3]) ⟨1, by decide⟩
    have hw2 : N.rowLen 2 = 5 := YoungDiagram.rowLen_ofRowLens (w := [5, 5, 5, 3, 3]) ⟨2, by decide⟩
    exact ⟨by omega, by omega, by omega⟩
  have hrange3 : Finset.range 3 = ({2, 1, 0} : Finset ℕ) := by decide
  have hmd_lhs : (andersenDiagram exampleThreeFiveThree).mainDiagHooks = {5, 7, 9} := by
    rw [mainDiagHooks_andersenDiagram isSelfConjugate_exampleThreeFiveThree,
      andersenTargetHooks_of_ne_bot hne, durfee_exampleThreeFiveThree, show 2 * 2 - 1 = 3 by rfl,
      hrange3]
    simp only [Finset.image_insert, Finset.image_singleton,
      andersenTargetHook_exampleThreeFiveThree_two, andersenTargetHook_exampleThreeFiveThree_one,
      andersenTargetHook_exampleThreeFiveThree_zero]
  have hmd_rhs : N.mainDiagHooks = {5, 7, 9} := by
    rw [YoungDiagram.mainDiagHooks_def, hN_dur, hrange3]
    simp only [Finset.image_insert, Finset.image_singleton, hN_h.2.2, hN_h.2.1, hN_h.1]
  rw [YoungDiagram.eq_of_mainDiagHooks_eq (isSelfConjugate_andersenDiagram _) hN_sc
    (hmd_lhs.trans hmd_rhs.symm)]
  exact YoungDiagram.rowLens_ofRowLens_eq_self (by decide)

/-- Applying `andersenBij 5` to `exampleThreeFiveThree` (`3 + 5 + 3` in $\mathcal{O}_{11}$) produces
the partition `5 + 5 + 5 + 3 + 3` in $\mathcal{S}_{21}$. -/
theorem parts_andersenBij_exampleThreeFiveThree :
    (andersenBij 5 ⟨exampleThreeFiveThree, exampleThreeFiveThree_mem_selfConjOddFerrers⟩).1.parts =
      ({5, 5, 5, 3, 3} : Multiset ℕ) := by
  rw [andersenBij_apply, parts_andersenMap, rowLens_andersenDiagram_exampleThreeFiveThree]; rfl

end Papers.arxiv_2007_09794
