module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Bishop, Michal Ferov, "Density of
   Metric Small Cancellation in Finitely Presented Groups", arXiv:2002.07356 (updated 2020-09-08),
   https://arxiv.org/abs/2002.07356, DOI: https://doi.org/10.46298/jgcc.2020.12.2.6200 (J. Groups
   Complex. Cryptol. 12(2), 2020, gcc:6200). Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.SmallCancellation.FreeGroupMetric
import TauCeti.GroupTheory.FreeGroup.ProperPower.Basic

/-!
# Random Presentations, Counting Formulas, and the Small Cancellation Lower Bound

This module formalizes the foundational definitions, word-counting formulas, random presentation
spaces, failure sets $\mathrm{NC}^1_\lambda$ and $\mathrm{NC}^2_\lambda$, and Equation (3.1) from
Sections 2–3.1 of Alex Bishop and Michal Ferov, *Density of Metric Small Cancellation in Finitely
Presented Groups* (`arXiv:2002.07356`, DOI `10.46298/jgcc.2020.12.2.6200`).

## Main declarations

* **Word-counting formulas**: `frCount`, `frFormula`, `crCount`, `crRange`, `crFormulaReal`,
  `card_wordSphereFinset_eq_frCount`, `card_wordSphereFinset_eq_frFormula`,
  `card_wordSphereFinset_zero_ne_frFormula`, `card_cycWordSphereFinset_eq_crCount`,
  `crCount_cast_eq_crFormulaReal`, `card_cycWordBallFinset_eq_crRange`, `frCount_pos`,
  `crCount_pos`, `pow_le_crCount`, `crCount_le_pow_add`, `crCount_le_two_mul_pow`,
  `pow_le_crRange`, `crRange_pos`.
* **Random presentation spaces & probability**: `presSpace`, `presSphereSpace`, `presBallSpace`,
  `smallCancFinset`, `smallCancProb`, `mem_presSpace_iff`, `card_presSpace`, `presSpace_nonempty`,
  `mem_smallCancFinset_iff`, `smallCancProb_nonneg`, `smallCancProb_le_one`,
  `smallCancProb_congr_card`, and permutation/relator-equiv invariance.
* **Failure sets & Equation (3.1)**: `nc1Finset`, `nc1Count`, `nc1BallCount`, `nc2PairFinset`,
  `nc2Count`, `nc2SelfCount`, `nc1BallCount_eq_card_filter`, `hasPairOverlap_comm`,
  `swap_mem_nc2PairFinset_iff`, `overall_lower_bound_of_pos`, `overall_lower_bound`, and
  `erratum_eq_overall_bound_zero_witness`.

## Formalization notes

* **Empty relator at $\ell_1 = 0$ in Equation (3.1)**: when $\ell_1 = 0$, the identity word `1`
  lies in `cycWordBallFinset α 0 l₂` and fails `IsMinimalRelatorList` without triggering
  `HasSelfOverlap` or `HasPairOverlap` (`erratum_eq_overall_bound_zero_witness` at
  `(Fin 2, 1/6, 0, 1, 1)` gives `smallCancProb = 4 / 5 < 1`). `overall_lower_bound_of_pos` proves
  the exact printed inequality for `1 ≤ l₁`, and `overall_lower_bound` covers all `l₁ ≤ l₂` by
  adding `if l₁ = 0 then 1 else 0` to the numerator of the `m` term.
* **Sphere formulas at length `0`**: `frFormula` and `crFormulaReal` agree with exact sphere
  counts for `1 ≤ l` and differ from `1` at `l = 0` when `2 ≤ r`. See `README.md`.
-/

@[expose] public section

open FreeGroup

namespace Papers.arxiv_2002_07356

section WordCounting

/-- Exact number of freely reduced words of length `l` in a free group of rank `r`:
`1` for `l = 0` and `2 * r * (2 * r - 1) ^ (l - 1)` for `1 ≤ l`. -/
def frCount (r l : ℕ) : ℕ :=
  if l = 0 then 1 else 2 * r * (2 * r - 1) ^ (l - 1)

/-- Definitional unfolding of `Papers.arxiv_2002_07356.frCount`. -/
lemma frCount_def (r l : ℕ) :
    frCount r l = if l = 0 then 1 else 2 * r * (2 * r - 1) ^ (l - 1) := rfl

/-- Base case `frCount r 0 = 1`. -/
@[simp, grind =]
lemma frCount_zero (r : ℕ) : frCount r 0 = 1 := rfl

/-- Successor evaluation of `frCount`. -/
@[simp, grind =]
lemma frCount_succ (r l : ℕ) : frCount r (l + 1) = 2 * r * (2 * r - 1) ^ l := rfl

/-- Closed-form expression `2 * r * (2 * r - 1) ^ (l - 1)` for the freely reduced sphere count at
positive length `l ≥ 1`. -/
def frFormula (r l : ℕ) : ℕ :=
  2 * r * (2 * r - 1) ^ (l - 1)

/-- Definitional unfolding of `Papers.arxiv_2002_07356.frFormula`. -/
lemma frFormula_def (r l : ℕ) :
    frFormula r l = 2 * r * (2 * r - 1) ^ (l - 1) := rfl

/-- Evaluation of `frFormula` at length `0` (equal to `2 * r`). -/
@[simp, grind =]
lemma frFormula_zero (r : ℕ) : frFormula r 0 = 2 * r := by
  simp [frFormula_def]

/-- Successor evaluation of `frFormula`. -/
@[simp, grind =]
lemma frFormula_succ (r l : ℕ) : frFormula r (l + 1) = 2 * r * (2 * r - 1) ^ l := rfl

/-- For `1 ≤ l`, `frCount r l` agrees with the closed-form formula `frFormula r l`. -/
lemma frCount_eq_frFormula (r : ℕ) {l : ℕ} (hl : 1 ≤ l) : frCount r l = frFormula r l := by
  have hl0 : l ≠ 0 := by omega
  simp [frCount_def, frFormula_def, hl0]

/-- For `1 ≤ r`, `frCount r l` is strictly positive for every `l : ℕ`. -/
theorem frCount_pos {r : ℕ} (hr : 1 ≤ r) (l : ℕ) : 0 < frCount r l := by
  cases l with
  | zero => simp
  | succ l =>
    rw [frCount_succ]
    exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))

/-- Exact number of cyclically reduced words of length `l` in a free group of rank `r ≥ 1`:
`1` for `l = 0` and `(2 * r - 1) ^ l + 1 + (if Even l then 2 * (r - 1) else 0)` for `1 ≤ l`. -/
def crCount (r l : ℕ) : ℕ :=
  if l = 0 then 1 else (2 * r - 1) ^ l + 1 + if Even l then 2 * (r - 1) else 0

/-- Definitional unfolding of `Papers.arxiv_2002_07356.crCount`. -/
lemma crCount_def (r l : ℕ) :
    crCount r l =
      if l = 0 then 1 else (2 * r - 1) ^ l + 1 + if Even l then 2 * (r - 1) else 0 := rfl

/-- Base case `crCount r 0 = 1`. -/
@[simp, grind =]
lemma crCount_zero (r : ℕ) : crCount r 0 = 1 := rfl

/-- Successor evaluation of `crCount`. -/
lemma crCount_succ (r l : ℕ) :
    crCount r (l + 1) = (2 * r - 1) ^ (l + 1) + 1 + if Even (l + 1) then 2 * (r - 1) else 0 :=
  rfl

/-- Evaluation of `crCount r l` at positive length `1 ≤ l`. -/
lemma crCount_of_pos (r : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    crCount r l = (2 * r - 1) ^ l + 1 + if Even l then 2 * (r - 1) else 0 := by
  have hl0 : l ≠ 0 := by omega
  simp [crCount_def, hl0]

/-- At length `1` and rank `1 ≤ r`, `crCount r 1 = 2 * r`. -/
lemma crCount_one {r : ℕ} (hr : 1 ≤ r) : crCount r 1 = 2 * r := by
  rw [crCount_of_pos r le_rfl, pow_one]
  simp only [Nat.not_even_one, ↓reduceIte]
  omega

/-- At length `2` and rank `1 ≤ r`, `crCount r 2 = 2 * r * (2 * r - 1)`. -/
lemma crCount_two {r : ℕ} (hr : 1 ≤ r) : crCount r 2 = 2 * r * (2 * r - 1) := by
  rw [crCount_of_pos r (by omega)]
  simp only [show Even 2 by decide, ↓reduceIte]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  have h1 : 2 * (1 + k) - 1 = 2 * k + 1 := by omega
  have h2 : 1 + k - 1 = k := by omega
  rw [h1, h2]
  ring

/-- Total number of cyclically reduced words of length in `[l₁, l₂]` in a free group of rank
`r ≥ 1`. -/
def crRange (r l₁ l₂ : ℕ) : ℕ :=
  ∑ l ∈ Finset.Icc l₁ l₂, crCount r l

/-- Definitional unfolding of `Papers.arxiv_2002_07356.crRange`. -/
lemma crRange_def (r l₁ l₂ : ℕ) :
    crRange r l₁ l₂ = ∑ l ∈ Finset.Icc l₁ l₂, crCount r l := rfl

/-- Single-length range `crRange r l l = crCount r l`. -/
@[simp, grind =]
lemma crRange_self (r l : ℕ) : crRange r l l = crCount r l := by
  simp [crRange_def]

/-- `crRange` vanishes whenever `l₂ < l₁`. -/
lemma crRange_eq_zero_of_lt (r : ℕ) {l₁ l₂ : ℕ} (h : l₂ < l₁) : crRange r l₁ l₂ = 0 := by
  rw [crRange_def, Finset.Icc_eq_empty_of_lt h, Finset.sum_empty]

/-- `crRange` is monotone under widening the length interval `[a₁, a₂] ⊆ [b₁, b₂]`. -/
lemma crRange_mono (r : ℕ) {a₁ a₂ b₁ b₂ : ℕ} (ha : b₁ ≤ a₁) (hb : a₂ ≤ b₂) :
    crRange r a₁ a₂ ≤ crRange r b₁ b₂ :=
  Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc ha hb)

/-- Real-valued Rivin closed-form expression
`(2 * r - 1) ^ l + 1 + (r - 1) * (1 + (-1) ^ l)` for `crCount r l` at `1 ≤ r` and `1 ≤ l`. -/
def crFormulaReal (r l : ℕ) : ℝ :=
  (2 * (r : ℝ) - 1) ^ l + 1 + ((r : ℝ) - 1) * (1 + (-1 : ℝ) ^ l)

/-- Definitional unfolding of `Papers.arxiv_2002_07356.crFormulaReal`. -/
lemma crFormulaReal_def (r l : ℕ) :
    crFormulaReal r l = (2 * (r : ℝ) - 1) ^ l + 1 + ((r : ℝ) - 1) * (1 + (-1 : ℝ) ^ l) := rfl

/-- Evaluation of `crFormulaReal` at length `0` (equal to `2 * r`). -/
@[simp, grind =]
lemma crFormulaReal_zero (r : ℕ) : crFormulaReal r 0 = 2 * (r : ℝ) := by
  rw [crFormulaReal_def]
  ring

/-- The cardinality of `wordSphereFinset α l` equals `frCount (Fintype.card α) l`. -/
theorem card_wordSphereFinset_eq_frCount (α : Type*) [DecidableEq α] [Fintype α] (l : ℕ) :
    (wordSphereFinset α l).card = frCount (Fintype.card α) l := by
  cases l with
  | zero => simp
  | succ l => simp [card_wordSphereFinset_succ]

/-- For `1 ≤ l`, `(wordSphereFinset α l).card` equals `frFormula (Fintype.card α) l`. -/
theorem card_wordSphereFinset_eq_frFormula (α : Type*) [DecidableEq α] [Fintype α]
    {l : ℕ} (hl : 1 ≤ l) :
    (wordSphereFinset α l).card = frFormula (Fintype.card α) l := by
  rw [card_wordSphereFinset_eq_frCount, frCount_eq_frFormula _ hl]

/-- At `l = 0`, `frFormula (Fintype.card α) 0 = 2 * Fintype.card α` disagrees with
`(wordSphereFinset α 0).card = 1` whenever `2 ≤ Fintype.card α`. -/
theorem card_wordSphereFinset_zero_ne_frFormula (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 2 ≤ Fintype.card α) :
    (wordSphereFinset α 0).card ≠ frFormula (Fintype.card α) 0 := by
  rw [card_wordSphereFinset_zero, frFormula_zero]
  omega

/-- For `1 ≤ Fintype.card α`, `(cycWordSphereFinset α l).card` equals
`crCount (Fintype.card α) l`. -/
theorem card_cycWordSphereFinset_eq_crCount (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 1 ≤ Fintype.card α) (l : ℕ) :
    (cycWordSphereFinset α l).card = crCount (Fintype.card α) l := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · rw [card_cycWordSphereFinset_nat α hr hl, crCount_of_pos _ hl]

/-- For `1 ≤ r` and `1 ≤ l`, `(crCount r l : ℝ)` equals `crFormulaReal r l`. -/
theorem crCount_cast_eq_crFormulaReal {r l : ℕ} (hr : 1 ≤ r) (hl : 1 ≤ l) :
    (crCount r l : ℝ) = crFormulaReal r l := by
  rw [crCount_of_pos r hl, crFormulaReal_def]
  have hr1 : 1 ≤ 2 * r := by omega
  by_cases hev : Even l
  · simp only [hev, ↓reduceIte, hev.neg_one_pow]
    push_cast [Nat.cast_sub hr, Nat.cast_sub hr1]
    ring
  · simp only [hev, ↓reduceIte, (Nat.not_even_iff_odd.mp hev).neg_one_pow]
    push_cast [Nat.cast_sub hr1]
    ring

/-- For `1 ≤ Fintype.card α`, `(cycWordBallFinset α l₁ l₂).card` equals
`crRange (Fintype.card α) l₁ l₂`. -/
theorem card_cycWordBallFinset_eq_crRange (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 1 ≤ Fintype.card α) (l₁ l₂ : ℕ) :
    (cycWordBallFinset α l₁ l₂).card = crRange (Fintype.card α) l₁ l₂ := by
  rw [card_cycWordBallFinset_eq_sum, crRange_def]
  exact Finset.sum_congr rfl fun l _ ↦ card_cycWordSphereFinset_eq_crCount α hr l

/-- `crCount r l` is strictly positive for all `r, l : ℕ`. -/
theorem crCount_pos (r l : ℕ) : 0 < crCount r l := by
  rw [crCount_def]
  split_ifs <;> omega

/-- Lower bound `(2 * r - 1) ^ l ≤ crCount r l` for all `r, l : ℕ`. -/
theorem pow_le_crCount (r l : ℕ) : (2 * r - 1) ^ l ≤ crCount r l := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · rw [crCount_of_pos r hl]
    omega

/-- Upper bound `crCount r l ≤ (2 * r - 1) ^ l + (2 * r - 1)` for `1 ≤ r` and all `l : ℕ`. -/
theorem crCount_le_pow_add {r : ℕ} (hr : 1 ≤ r) (l : ℕ) :
    crCount r l ≤ (2 * r - 1) ^ l + (2 * r - 1) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [crCount_zero, pow_zero]
    omega
  · rw [crCount_of_pos r hl]
    split_ifs <;> omega

/-- Upper bound `crCount r l ≤ 2 * (2 * r - 1) ^ l` for `1 ≤ r` and all `l : ℕ`. -/
theorem crCount_le_two_mul_pow {r : ℕ} (hr : 1 ≤ r) (l : ℕ) :
    crCount r l ≤ 2 * (2 * r - 1) ^ l := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · have h1 := crCount_le_pow_add hr l
    have h2 : 2 * r - 1 ≤ (2 * r - 1) ^ l := Nat.le_self_pow hl.ne' _
    omega

/-- Lower bound `(2 * r - 1) ^ l₂ ≤ crRange r l₁ l₂` whenever `l₁ ≤ l₂`. -/
theorem pow_le_crRange (r : ℕ) {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) :
    (2 * r - 1) ^ l₂ ≤ crRange r l₁ l₂ := by
  refine (pow_le_crCount r l₂).trans ?_
  rw [← crRange_self r l₂]
  exact crRange_mono r h le_rfl

/-- `crRange r l₁ l₂` is strictly positive whenever `l₁ ≤ l₂`. -/
theorem crRange_pos (r : ℕ) {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) : 0 < crRange r l₁ l₂ := by
  refine (crCount_pos r l₂).trans_le ?_
  rw [← crRange_self r l₂]
  exact crRange_mono r h le_rfl

/-- When `l₁ = l₂ = l`, `cycWordBallFinset α l l` equals `cycWordSphereFinset α l`. -/
@[simp]
theorem cycWordBallFinset_self (α : Type*) [DecidableEq α] [Fintype α] (l : ℕ) :
    cycWordBallFinset α l l = cycWordSphereFinset α l := by
  ext w
  simp only [mem_cycWordBallFinset_iff, mem_cycWordSphereFinset_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨le_antisymm h2 h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.ge, h1.le, h2⟩⟩

end WordCounting

section EquivAndPermInvariance

private lemma freeGroupMap_mk {α β : Type*} (f : α → β) (L : List (α × Bool)) :
    FreeGroup.map f (mk L) = mk (L.map (Prod.map f id)) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hmk : mk (a :: L) = mk [a] * mk L := (mul_mk (L₁ := [a]) (L₂ := L)).symm
    have hmk' : mk (Prod.map f id a :: L.map (Prod.map f id)) =
        mk [Prod.map f id a] * mk (L.map (Prod.map f id)) :=
      (mul_mk (L₁ := [Prod.map f id a]) (L₂ := L.map (Prod.map f id))).symm
    rw [hmk, (FreeGroup.map f).map_mul, ih, List.map_cons, hmk']
    congr 1

private lemma isReduced_map_prod_map_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (L : List (α × Bool)) :
    FreeGroup.IsReduced (L.map (Prod.map f id)) ↔ FreeGroup.IsReduced L := by
  simp only [FreeGroup.IsReduced, List.isChain_map]
  constructor <;> intro h <;> refine h.imp fun a b hab hfst ↦ ?_
  · exact hab (congrArg f hfst)
  · exact hab (hf hfst)

private lemma toWord_freeGroupMap {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (x : FreeGroup α) :
    (FreeGroup.map f x).toWord = x.toWord.map (Prod.map f id) := by
  conv_lhs => rw [← mk_toWord (x := x)]
  rw [freeGroupMap_mk, toWord_mk,
    ((isReduced_map_prod_map_iff hf x.toWord).mpr isReduced_toWord).reduce_eq]

private lemma freeGroupMap_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (FreeGroup.map f) := by
  classical
  intro x y hxy
  have hinj : Function.Injective (Prod.map f (id : Bool → Bool)) :=
    hf.prodMap Function.injective_id
  have hword := congrArg toWord hxy
  rw [toWord_freeGroupMap hf, toWord_freeGroupMap hf] at hword
  exact toWord_injective (hinj.list_map hword)

private lemma isCyclicallyReduced_freeGroupMap_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (x : FreeGroup α) :
    IsCyclicallyReduced (FreeGroup.map f x).toWord ↔ IsCyclicallyReduced x.toWord := by
  rw [toWord_freeGroupMap hf, isCyclicallyReduced_iff, isCyclicallyReduced_iff,
    isReduced_map_prod_map_iff hf]
  refine and_congr_right fun _ ↦ ?_
  simp only [List.getLast?_map, List.head?_map, Option.mem_map, Prod.exists, Prod.map_apply, id_eq]
  constructor
  · intro h a ha b hb hfst
    exact h (f a.1, a.2) ⟨a.1, a.2, ha, rfl⟩ (f b.1, b.2) ⟨b.1, b.2, hb, rfl⟩ (congrArg f hfst)
  · rintro h _ ⟨a₁, a₂, ha, rfl⟩ _ ⟨b₁, b₂, hb, rfl⟩ hfst
    exact h (a₁, a₂) ha (b₁, b₂) hb (hf hfst)

private lemma freeGroupMap_cyclicRotate {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (x : FreeGroup α) (d : ℕ) :
    FreeGroup.map f (cyclicRotate x d) = cyclicRotate (FreeGroup.map f x) d := by
  rw [cyclicRotate_def, cyclicRotate_def, freeGroupMap_mk, toWord_freeGroupMap hf, List.map_rotate]

private lemma lcp_freeGroupMap {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (u w : FreeGroup α) :
    lcp (FreeGroup.map f u) (FreeGroup.map f w) = lcp u w := by
  have hinj : Function.Injective (Prod.map f (id : Bool → Bool)) :=
    hf.prodMap Function.injective_id
  refine Nat.le_antisymm ?_ ?_ <;> rw [le_lcp_iff]
  · refine ⟨?_, ?_, ?_⟩
    · simpa [toWord_freeGroupMap hf] using
        lcp_le_length_left (FreeGroup.map f u) (FreeGroup.map f w)
    · simpa [toWord_freeGroupMap hf] using
        lcp_le_length_right (FreeGroup.map f u) (FreeGroup.map f w)
    · have h := take_lcp_eq (FreeGroup.map f u) (FreeGroup.map f w)
      rw [toWord_freeGroupMap hf, toWord_freeGroupMap hf, ← List.map_take, ← List.map_take] at h
      exact hinj.list_map h
  · refine ⟨?_, ?_, ?_⟩
    · simpa [toWord_freeGroupMap hf] using lcp_le_length_left u w
    · simpa [toWord_freeGroupMap hf] using lcp_le_length_right u w
    · rw [toWord_freeGroupMap hf, toWord_freeGroupMap hf, ← List.map_take, ← List.map_take,
        take_lcp_eq]

private lemma cyclicSymmFinset_map_freeGroupMap {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (W : List (FreeGroup α)) :
    cyclicSymmFinset (W.map (FreeGroup.map f)) = (cyclicSymmFinset W).image (FreeGroup.map f) := by
  ext z
  simp only [mem_cyclicSymmFinset_iff, List.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨w', ⟨w, hw, rfl⟩, d, hd, rfl | rfl⟩
    · refine ⟨cyclicRotate w d, ⟨w, hw, d, ?_, Or.inl rfl⟩, freeGroupMap_cyclicRotate hf w d⟩
      simpa [toWord_freeGroupMap hf] using hd
    · refine ⟨(cyclicRotate w d)⁻¹, ⟨w, hw, d, ?_, Or.inr rfl⟩, ?_⟩
      · simpa [toWord_freeGroupMap hf] using hd
      · rw [(FreeGroup.map f).map_inv, freeGroupMap_cyclicRotate hf]
  · rintro ⟨u, ⟨w, hw, d, hd, rfl | rfl⟩, rfl⟩
    · refine ⟨FreeGroup.map f w, ⟨w, hw, rfl⟩, d, ?_,
        Or.inl (freeGroupMap_cyclicRotate hf w d)⟩
      simpa [toWord_freeGroupMap hf] using hd
    · refine ⟨FreeGroup.map f w, ⟨w, hw, rfl⟩, d, ?_, Or.inr ?_⟩
      · simpa [toWord_freeGroupMap hf] using hd
      · rw [(FreeGroup.map f).map_inv, freeGroupMap_cyclicRotate hf]

private lemma isMinimalRelatorList_of_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {W : List (FreeGroup α)}
    (h : IsMinimalRelatorList (W.map (FreeGroup.map f))) :
    IsMinimalRelatorList W := by
  rw [isMinimalRelatorList_def] at h ⊢
  intro U hsub heq
  have hsub' : List.Sublist (U.map (FreeGroup.map f)) (W.map (FreeGroup.map f)) := hsub.map _
  have heq' : cyclicSymmFinset (U.map (FreeGroup.map f)) =
      cyclicSymmFinset (W.map (FreeGroup.map f)) := by
    rw [cyclicSymmFinset_map_freeGroupMap hf, cyclicSymmFinset_map_freeGroupMap hf, heq]
  exact ((freeGroupMap_injective hf).list_map) (h _ hsub' heq')

private lemma isMinimalRelatorList_map_freeGroupCongr_iff {α β : Type*}
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (W : List (FreeGroup α)) :
    IsMinimalRelatorList (W.map (FreeGroup.map e)) ↔ IsMinimalRelatorList W := by
  refine ⟨isMinimalRelatorList_of_map e.injective, fun h ↦ ?_⟩
  apply isMinimalRelatorList_of_map e.symm.injective
  have hcomp : (W.map (FreeGroup.map e)).map (FreeGroup.map e.symm) = W := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id W]
    refine List.map_congr_left fun w _ ↦ ?_
    rw [Function.comp_apply, FreeGroup.map.comp, e.symm_comp_self, FreeGroup.map.id, id_eq]
  rwa [hcomp]

/-- Equivalence of alphabets preserves `IsMetricSmallCancellation`. -/
theorem isMetricSmallCancellation_map_freeGroupCongr_iff {α β : Type*}
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {lam : ℝ} {W : List (FreeGroup α)} :
    IsMetricSmallCancellation lam (W.map (freeGroupCongr e)) ↔ IsMetricSmallCancellation lam W := by
  have he_eq : W.map (freeGroupCongr e) = W.map (FreeGroup.map e) :=
    List.map_congr_left fun w _ ↦ freeGroupCongr_apply e w
  rw [he_eq, isMetricSmallCancellation_iff_lcp, isMetricSmallCancellation_iff_lcp,
    isMinimalRelatorList_map_freeGroupCongr_iff]
  refine and_congr_right fun _ ↦ ?_
  have hcr : (∀ w ∈ W.map (FreeGroup.map e), IsCyclicallyReduced w.toWord) ↔
      (∀ w ∈ W, IsCyclicallyReduced w.toWord) := by
    simp [isCyclicallyReduced_freeGroupMap_iff e.injective]
  have hpf : (∀ w ∈ W.map (FreeGroup.map e), ¬ Group.IsProperPower w) ↔
      (∀ w ∈ W, ¬ Group.IsProperPower w) := by
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun w _ ↦ ?_
    exact not_congr <| by
      simpa [freeGroupCongr_apply] using MulEquiv.isProperPower_map_iff (freeGroupCongr e) (x := w)
  refine and_congr hcr (and_congr hpf ?_)
  rw [cyclicSymmFinset_map_freeGroupMap e.injective]
  constructor
  · intro h u hu w hw huw
    have hlt := h _ (Finset.mem_image_of_mem _ hu) _ (Finset.mem_image_of_mem _ hw)
      (fun heq ↦ huw (freeGroupMap_injective e.injective heq))
    simpa [lcp_freeGroupMap e.injective, toWord_freeGroupMap e.injective] using hlt
  · intro h u' hu' w' hw' huw'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hw'
    have hlt := h u hu w hw (fun heq ↦ huw' (congrArg (FreeGroup.map e) heq))
    simpa [lcp_freeGroupMap e.injective, toWord_freeGroupMap e.injective] using hlt

private lemma hasSelfOverlap_freeGroupMap {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {lam : ℝ} {w : FreeGroup α}
    (hw : HasSelfOverlap lam w) : HasSelfOverlap lam (FreeGroup.map f w) := by
  rw [hasSelfOverlap_def] at hw ⊢
  obtain ⟨d₁, d₂, hd₁, hd₂, x, y, a, b, h1, h2, h3, h4, hxy, hlen⟩ := hw
  refine ⟨d₁, d₂, hd₁, by simpa [toWord_freeGroupMap hf] using hd₂,
    FreeGroup.map f x, FreeGroup.map f y, FreeGroup.map f a, FreeGroup.map f b, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [← freeGroupMap_cyclicRotate hf, h1, (FreeGroup.map f).map_mul]
  · rw [← freeGroupMap_cyclicRotate hf, h2, (FreeGroup.map f).map_mul]
  · simpa [← freeGroupMap_cyclicRotate hf, toWord_freeGroupMap hf] using h3
  · simpa [← freeGroupMap_cyclicRotate hf, toWord_freeGroupMap hf] using h4
  · rcases hxy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ((FreeGroup.map f).map_inv _)
  · simpa [toWord_freeGroupMap hf] using hlen

/-- Equivalence of alphabets preserves `HasSelfOverlap`. -/
theorem hasSelfOverlap_freeGroupCongr_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {lam : ℝ} {w : FreeGroup α} :
    HasSelfOverlap lam (freeGroupCongr e w) ↔ HasSelfOverlap lam w := by
  rw [freeGroupCongr_apply]
  refine ⟨fun h ↦ ?_, hasSelfOverlap_freeGroupMap e.injective⟩
  have h' := hasSelfOverlap_freeGroupMap e.symm.injective h
  rwa [FreeGroup.map.comp, e.symm_comp_self, FreeGroup.map.id] at h'

private lemma hasPairOverlap_freeGroupMap {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {lam : ℝ} {w₁ w₂ : FreeGroup α}
    (h : HasPairOverlap lam w₁ w₂) :
    HasPairOverlap lam (FreeGroup.map f w₁) (FreeGroup.map f w₂) := by
  rw [hasPairOverlap_def] at h ⊢
  obtain ⟨d₁, d₂, hd₁, hd₂, x, y, a, b, h1, h2, h3, h4, hxy, hlen⟩ := h
  refine ⟨d₁, d₂, by simpa [toWord_freeGroupMap hf] using hd₁,
    by simpa [toWord_freeGroupMap hf] using hd₂,
    FreeGroup.map f x, FreeGroup.map f y, FreeGroup.map f a, FreeGroup.map f b, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [← freeGroupMap_cyclicRotate hf, h1, (FreeGroup.map f).map_mul]
  · rw [← freeGroupMap_cyclicRotate hf, h2, (FreeGroup.map f).map_mul]
  · simpa [← freeGroupMap_cyclicRotate hf, toWord_freeGroupMap hf] using h3
  · simpa [← freeGroupMap_cyclicRotate hf, toWord_freeGroupMap hf] using h4
  · rcases hxy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ((FreeGroup.map f).map_inv _)
  · simpa [toWord_freeGroupMap hf] using hlen

/-- Equivalence of alphabets preserves `HasPairOverlap`. -/
theorem hasPairOverlap_freeGroupCongr_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {lam : ℝ} {w₁ w₂ : FreeGroup α} :
    HasPairOverlap lam (freeGroupCongr e w₁) (freeGroupCongr e w₂) ↔ HasPairOverlap lam w₁ w₂ := by
  rw [freeGroupCongr_apply, freeGroupCongr_apply]
  refine ⟨fun h ↦ ?_, hasPairOverlap_freeGroupMap e.injective⟩
  have h' := hasPairOverlap_freeGroupMap e.symm.injective h
  simpa [FreeGroup.map.comp, e.symm_comp_self, FreeGroup.map.id] using h'

private lemma mem_cycWordBallFinset_freeGroupMap_iff {α β : Type*} [DecidableEq α] [Fintype α]
    [DecidableEq β] [Fintype β] {f : α → β} (hf : Function.Injective f) (l₁ l₂ : ℕ)
    (w : FreeGroup α) :
    FreeGroup.map f w ∈ cycWordBallFinset β l₁ l₂ ↔ w ∈ cycWordBallFinset α l₁ l₂ := by
  rw [mem_cycWordBallFinset_iff, mem_cycWordBallFinset_iff,
    isCyclicallyReduced_freeGroupMap_iff hf, toWord_freeGroupMap hf, List.length_map]

private lemma mem_cycWordSphereFinset_freeGroupMap_iff {α β : Type*} [DecidableEq α] [Fintype α]
    [DecidableEq β] [Fintype β] {f : α → β} (hf : Function.Injective f) (l : ℕ)
    (w : FreeGroup α) :
    FreeGroup.map f w ∈ cycWordSphereFinset β l ↔ w ∈ cycWordSphereFinset α l := by
  rw [mem_cycWordSphereFinset_iff, mem_cycWordSphereFinset_iff,
    isCyclicallyReduced_freeGroupMap_iff hf, toWord_freeGroupMap hf, List.length_map]

private lemma freeGroupMap_symm_apply {α β : Type*} (e : α ≃ β) (v : FreeGroup β) :
    FreeGroup.map e (FreeGroup.map e.symm v) = v := by
  rw [FreeGroup.map.comp, e.self_comp_symm, FreeGroup.map.id]

private lemma eraseIdx_perm_erase {γ : Type*} [DecidableEq γ] :
    ∀ (L : List γ) (i : ℕ) (hi : i < L.length), (L.eraseIdx i).Perm (L.erase (L[i]'hi))
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => by simp
  | x :: xs, i + 1, hi => by
    have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
    rw [List.eraseIdx_cons_succ, List.getElem_cons_succ]
    by_cases hxeq : x = xs[i]'hi'
    · subst hxeq
      rw [List.erase_cons_head]
      have hsub := eraseIdx_perm_erase xs i hi'
      have hmem : xs[i]'hi' ∈ xs := List.getElem_mem hi'
      exact (List.Perm.cons (xs[i]'hi') hsub).trans (List.perm_cons_erase hmem).symm
    · rw [List.erase_cons_tail (by simpa [beq_iff_eq] using hxeq)]
      exact List.Perm.cons x (eraseIdx_perm_erase xs i hi')

private lemma cyclicSymmFinset_perm {α : Type*} [DecidableEq α] {A B : List (FreeGroup α)}
    (hab : A.Perm B) : cyclicSymmFinset A = cyclicSymmFinset B := by
  ext z
  simp only [mem_cyclicSymmFinset_iff]
  exact ⟨fun ⟨w, hw, d, hd, h⟩ ↦ ⟨w, hab.mem_iff.mp hw, d, hd, h⟩,
    fun ⟨w, hw, d, hd, h⟩ ↦ ⟨w, hab.mem_iff.mpr hw, d, hd, h⟩⟩

/-- Minimality of a relator list is invariant under list permutations. -/
theorem IsMinimalRelatorList.perm {α : Type*} [DecidableEq α] {U W : List (FreeGroup α)}
    (hperm : U.Perm W) (hmin : IsMinimalRelatorList W) : IsMinimalRelatorList U := by
  rw [isMinimalRelatorList_iff_eraseIdx] at hmin ⊢
  intro i heq
  obtain ⟨j, hj, hWj⟩ := List.mem_iff_getElem.mp (hperm.mem_iff.mp (List.getElem_mem i.2))
  have hperm_erase : (U.eraseIdx i.1).Perm (W.eraseIdx j) :=
    (eraseIdx_perm_erase U i.1 i.2).trans
      ((hperm.erase U[i.1]).trans (hWj ▸ (eraseIdx_perm_erase W j hj).symm))
  apply hmin ⟨j, hj⟩
  rw [← cyclicSymmFinset_perm hperm_erase, ← cyclicSymmFinset_perm hperm, heq]

/-- Metric small cancellation $C'(\lambda)$ is preserved under relator-list permutations. -/
theorem isMetricSmallCancellation_of_perm {α : Type*} [DecidableEq α] {lam : ℝ}
    {U W : List (FreeGroup α)} (hperm : U.Perm W) (hW : IsMetricSmallCancellation lam W) :
    IsMetricSmallCancellation lam U := by
  rw [isMetricSmallCancellation_iff_lcp] at hW ⊢
  exact ⟨IsMinimalRelatorList.perm hperm hW.1, fun w hw ↦ hW.2.1 w (hperm.mem_iff.mp hw),
    fun w hw ↦ hW.2.2.1 w (hperm.mem_iff.mp hw),
    by simpa [cyclicSymmFinset_perm hperm] using hW.2.2.2⟩

/-- Metric small cancellation $C'(\lambda)$ is invariant under relator-list permutations. -/
theorem isMetricSmallCancellation_perm_iff {α : Type*} [DecidableEq α] {lam : ℝ}
    {U W : List (FreeGroup α)} (hperm : U.Perm W) :
    IsMetricSmallCancellation lam U ↔ IsMetricSmallCancellation lam W :=
  ⟨isMetricSmallCancellation_of_perm hperm.symm, isMetricSmallCancellation_of_perm hperm⟩

private lemma list_ofFn_comp_perm {α : Type*} {m : ℕ}
    (W : Fin m → α) (σ : Equiv.Perm (Fin m)) :
    (List.ofFn (W ∘ σ)).Perm (List.ofFn W) := by
  classical
  rw [List.perm_iff_count]
  intro a
  rw [List.count_ofFn, List.count_ofFn]
  refine Finset.card_bij (fun i _ ↦ σ i) ?_ ?_ ?_
  · intro i hi
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] using hi
  · intro i₁ _ i₂ _ h
    exact σ.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨σ.symm j, by simpa using hj, by simp⟩

end EquivAndPermInvariance

section PresentationSpace

/-- Random presentation space of ordered `m`-tuples of cyclically reduced words over `α`
with lengths in `[l₁, l₂]`, allowing repeated relators. -/
def presSpace (α : Type*) [DecidableEq α] [Fintype α] (l₁ l₂ m : ℕ) :
    Finset (Fin m → FreeGroup α) :=
  Fintype.piFinset fun _ : Fin m ↦ cycWordBallFinset α l₁ l₂

/-- Definitional unfolding of `Papers.arxiv_2002_07356.presSpace`. -/
lemma presSpace_def (α : Type*) [DecidableEq α] [Fintype α] (l₁ l₂ m : ℕ) :
    presSpace α l₁ l₂ m = Fintype.piFinset fun _ : Fin m ↦ cycWordBallFinset α l₁ l₂ := rfl

/-- Membership characterization for `Papers.arxiv_2002_07356.presSpace`. -/
@[simp, grind =]
theorem mem_presSpace_iff {α : Type*} [DecidableEq α] [Fintype α]
    {l₁ l₂ m : ℕ} {W : Fin m → FreeGroup α} :
    W ∈ presSpace α l₁ l₂ m ↔ ∀ i : Fin m, W i ∈ cycWordBallFinset α l₁ l₂ :=
  Fintype.mem_piFinset

/-- Fixed-length presentation space of ordered `m`-tuples of cyclically reduced words of exact
length `l`. -/
def presSphereSpace (α : Type*) [DecidableEq α] [Fintype α] (l m : ℕ) :
    Finset (Fin m → FreeGroup α) :=
  presSpace α l l m

/-- Definitional unfolding of `Papers.arxiv_2002_07356.presSphereSpace`. -/
lemma presSphereSpace_def (α : Type*) [DecidableEq α] [Fintype α] (l m : ℕ) :
    presSphereSpace α l m = presSpace α l l m := rfl

/-- Membership characterization for `Papers.arxiv_2002_07356.presSphereSpace`. -/
@[simp, grind =]
theorem mem_presSphereSpace_iff {α : Type*} [DecidableEq α] [Fintype α]
    {l m : ℕ} {W : Fin m → FreeGroup α} :
    W ∈ presSphereSpace α l m ↔ ∀ i : Fin m, W i ∈ cycWordSphereFinset α l := by
  simp [presSphereSpace_def]

/-- Ball presentation space of ordered `m`-tuples of cyclically reduced words of length at most
`l`. -/
def presBallSpace (α : Type*) [DecidableEq α] [Fintype α] (l m : ℕ) :
    Finset (Fin m → FreeGroup α) :=
  presSpace α 0 l m

/-- Definitional unfolding of `Papers.arxiv_2002_07356.presBallSpace`. -/
lemma presBallSpace_def (α : Type*) [DecidableEq α] [Fintype α] (l m : ℕ) :
    presBallSpace α l m = presSpace α 0 l m := rfl

/-- Membership characterization for `Papers.arxiv_2002_07356.presBallSpace`. -/
@[simp, grind =]
theorem mem_presBallSpace_iff {α : Type*} [DecidableEq α] [Fintype α]
    {l m : ℕ} {W : Fin m → FreeGroup α} :
    W ∈ presBallSpace α l m ↔ ∀ i : Fin m, W i ∈ cycWordBallFinset α 0 l := by
  simp [presBallSpace_def]

/-- Exact cardinality of `presSpace α l₁ l₂ m`. -/
theorem card_presSpace (α : Type*) [DecidableEq α] [Fintype α] (l₁ l₂ m : ℕ) :
    (presSpace α l₁ l₂ m).card = (cycWordBallFinset α l₁ l₂).card ^ m := by
  rw [presSpace_def, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ Fintype.card α`, `(presSpace α l₁ l₂ m).card = crRange (Fintype.card α) l₁ l₂ ^ m`. -/
theorem card_presSpace_eq_crRange (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 1 ≤ Fintype.card α) (l₁ l₂ m : ℕ) :
    (presSpace α l₁ l₂ m).card = crRange (Fintype.card α) l₁ l₂ ^ m := by
  rw [card_presSpace, card_cycWordBallFinset_eq_crRange α hr]

/-- Exact cardinality of `presSphereSpace α l m`. -/
theorem card_presSphereSpace (α : Type*) [DecidableEq α] [Fintype α] (l m : ℕ) :
    (presSphereSpace α l m).card = (cycWordSphereFinset α l).card ^ m := by
  rw [presSphereSpace_def, card_presSpace, cycWordBallFinset_self]

/-- Exact cardinality of `presBallSpace α l m`. -/
theorem card_presBallSpace (α : Type*) [DecidableEq α] [Fintype α] (l m : ℕ) :
    (presBallSpace α l m).card = (cycWordBallFinset α 0 l).card ^ m := by
  rw [presBallSpace_def, card_presSpace]

/-- For `1 ≤ Fintype.card α` and `l₁ ≤ l₂`, `presSpace α l₁ l₂ m` is nonempty. -/
theorem presSpace_nonempty (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 1 ≤ Fintype.card α) {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) (m : ℕ) :
    (presSpace α l₁ l₂ m).Nonempty := by
  rw [← Finset.card_pos, card_presSpace_eq_crRange α hr]
  exact pow_pos (crRange_pos (Fintype.card α) hl) m

/-- Permuting relator indices preserves membership in `presSpace α l₁ l₂ m`. -/
theorem comp_perm_mem_presSpace_iff {α : Type*} [DecidableEq α] [Fintype α]
    {l₁ l₂ m : ℕ} {W : Fin m → FreeGroup α} (σ : Equiv.Perm (Fin m)) :
    W ∘ σ ∈ presSpace α l₁ l₂ m ↔ W ∈ presSpace α l₁ l₂ m := by
  simp only [mem_presSpace_iff]
  exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩

/-- Subset of presentations in `presSpace α l₁ l₂ m` satisfying metric small cancellation
$C'(\lambda)$. -/
noncomputable def smallCancFinset (α : Type*) [DecidableEq α] [Fintype α]
    (lam : ℝ) (l₁ l₂ m : ℕ) : Finset (Fin m → FreeGroup α) := by
  classical
  exact (presSpace α l₁ l₂ m).filter fun W ↦ IsMetricSmallCancellation lam (List.ofFn W)

/-- Definitional unfolding of `Papers.arxiv_2002_07356.smallCancFinset`. -/
lemma smallCancFinset_def (α : Type*) [DecidableEq α] [Fintype α]
    (lam : ℝ) (l₁ l₂ m : ℕ)
    [DecidablePred fun W : Fin m → FreeGroup α ↦ IsMetricSmallCancellation lam (List.ofFn W)] :
    smallCancFinset α lam l₁ l₂ m =
      (presSpace α l₁ l₂ m).filter fun W ↦ IsMetricSmallCancellation lam (List.ofFn W) := by
  unfold smallCancFinset
  exact Finset.filter_congr_decidable _ _ _

/-- Membership characterization for `Papers.arxiv_2002_07356.smallCancFinset`. -/
@[simp, grind =]
theorem mem_smallCancFinset_iff {α : Type*} [DecidableEq α] [Fintype α]
    {lam : ℝ} {l₁ l₂ m : ℕ} {W : Fin m → FreeGroup α} :
    W ∈ smallCancFinset α lam l₁ l₂ m ↔
      W ∈ presSpace α l₁ l₂ m ∧ IsMetricSmallCancellation lam (List.ofFn W) := by
  classical
  rw [smallCancFinset_def, Finset.mem_filter]

/-- `smallCancFinset α lam l₁ l₂ m` is a subset of `presSpace α l₁ l₂ m`. -/
theorem smallCancFinset_subset_presSpace (α : Type*) [DecidableEq α] [Fintype α]
    (lam : ℝ) (l₁ l₂ m : ℕ) :
    smallCancFinset α lam l₁ l₂ m ⊆ presSpace α l₁ l₂ m := by
  classical
  rw [smallCancFinset_def]
  exact Finset.filter_subset _ _

/-- Permuting relator indices preserves membership in `smallCancFinset α lam l₁ l₂ m`. -/
theorem comp_perm_mem_smallCancFinset_iff {α : Type*} [DecidableEq α] [Fintype α]
    {lam : ℝ} {l₁ l₂ m : ℕ} {W : Fin m → FreeGroup α} (σ : Equiv.Perm (Fin m)) :
    W ∘ σ ∈ smallCancFinset α lam l₁ l₂ m ↔ W ∈ smallCancFinset α lam l₁ l₂ m := by
  simp only [mem_smallCancFinset_iff, comp_perm_mem_presSpace_iff,
    isMetricSmallCancellation_perm_iff (list_ofFn_comp_perm W σ)]

/-- Uniform probability $p_\lambda(|\alpha|, \ell_1, \ell_2, m)$ that a random `m`-relator
presentation in `presSpace α l₁ l₂ m` satisfies metric small cancellation $C'(\lambda)$. -/
noncomputable def smallCancProb (α : Type*) [DecidableEq α] [Fintype α]
    (lam : ℝ) (l₁ l₂ m : ℕ) : ℝ :=
  ((smallCancFinset α lam l₁ l₂ m).card : ℝ) / ((presSpace α l₁ l₂ m).card : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2002_07356.smallCancProb`. -/
lemma smallCancProb_def (α : Type*) [DecidableEq α] [Fintype α] (lam : ℝ) (l₁ l₂ m : ℕ) :
    smallCancProb α lam l₁ l₂ m =
      ((smallCancFinset α lam l₁ l₂ m).card : ℝ) / ((presSpace α l₁ l₂ m).card : ℝ) := rfl

/-- `smallCancProb α lam l₁ l₂ m` is always nonnegative. -/
theorem smallCancProb_nonneg (α : Type*) [DecidableEq α] [Fintype α] (lam : ℝ) (l₁ l₂ m : ℕ) :
    0 ≤ smallCancProb α lam l₁ l₂ m := by
  rw [smallCancProb_def]
  positivity

/-- `smallCancProb α lam l₁ l₂ m` is at most `1`. -/
theorem smallCancProb_le_one (α : Type*) [DecidableEq α] [Fintype α] (lam : ℝ) (l₁ l₂ m : ℕ) :
    smallCancProb α lam l₁ l₂ m ≤ 1 := by
  rw [smallCancProb_def]
  have hle : ((smallCancFinset α lam l₁ l₂ m).card : ℝ) ≤ ((presSpace α l₁ l₂ m).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (smallCancFinset_subset_presSpace α lam l₁ l₂ m)
  exact div_le_one_of_le₀ hle (Nat.cast_nonneg _)

/-- With `m = 0` relators, every presentation is empty and satisfies $C'(\lambda)$, so
`smallCancProb α lam l₁ l₂ 0 = 1`. -/
@[simp]
theorem smallCancProb_zero (α : Type*) [DecidableEq α] [Fintype α] (lam : ℝ) (l₁ l₂ : ℕ) :
    smallCancProb α lam l₁ l₂ 0 = 1 := by
  have hpres : (presSpace α l₁ l₂ 0).card = 1 := by rw [card_presSpace, pow_zero]
  have hsc : smallCancFinset α lam l₁ l₂ 0 = presSpace α l₁ l₂ 0 := by
    ext W
    simp [mem_smallCancFinset_iff, isMetricSmallCancellation_nil]
  rw [smallCancProb_def, hsc, hpres]
  norm_num

/-- `smallCancProb α lam l₁ l₂ m` is monotone in `λ`. -/
theorem smallCancProb_mono_lam (α : Type*) [DecidableEq α] [Fintype α]
    {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) (l₁ l₂ m : ℕ) :
    smallCancProb α lam₁ l₁ l₂ m ≤ smallCancProb α lam₂ l₁ l₂ m := by
  rw [smallCancProb_def, smallCancProb_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (Finset.card_le_card fun W hW ↦ ?_)
  rw [mem_smallCancFinset_iff] at hW ⊢
  exact ⟨hW.1, hW.2.mono hlam⟩

/-- Alphabet-cardinality invariance: `smallCancProb` depends on `α` only through
`Fintype.card α`. -/
theorem smallCancProb_congr_card {α β : Type*} [DecidableEq α] [Fintype α]
    [DecidableEq β] [Fintype β] (hcard : Fintype.card α = Fintype.card β)
    (lam : ℝ) (l₁ l₂ m : ℕ) :
    smallCancProb α lam l₁ l₂ m = smallCancProb β lam l₁ l₂ m := by
  refine Trunc.induction_on (Fintype.truncEquivOfCardEq hcard) fun e ↦ ?_
  have hpres : (presSpace α l₁ l₂ m).card = (presSpace β l₁ l₂ m).card := by
    rw [card_presSpace, card_presSpace]
    congr 1
    refine Finset.card_bij (fun w _ ↦ FreeGroup.map e w)
      (fun w hw ↦ (mem_cycWordBallFinset_freeGroupMap_iff e.injective l₁ l₂ w).mpr hw)
      (fun _ _ _ _ h ↦ freeGroupMap_injective e.injective h)
      (fun v hv ↦ ⟨FreeGroup.map e.symm v,
        (mem_cycWordBallFinset_freeGroupMap_iff e.symm.injective l₁ l₂ v).mpr hv,
        freeGroupMap_symm_apply e v⟩)
  have hsc : (smallCancFinset α lam l₁ l₂ m).card = (smallCancFinset β lam l₁ l₂ m).card := by
    refine Finset.card_bij (fun W _ i ↦ FreeGroup.map e (W i)) ?_ ?_ ?_
    · intro W hW
      rw [mem_smallCancFinset_iff, mem_presSpace_iff] at hW ⊢
      refine ⟨fun i ↦ (mem_cycWordBallFinset_freeGroupMap_iff e.injective l₁ l₂ (W i)).mpr
        (hW.1 i), ?_⟩
      have hmap : List.ofFn (fun i ↦ FreeGroup.map e (W i)) =
          (List.ofFn W).map (freeGroupCongr e) := by
        rw [List.map_ofFn]
        exact congrArg List.ofFn (funext fun i ↦ (freeGroupCongr_apply e (W i)).symm)
      rw [hmap, isMetricSmallCancellation_map_freeGroupCongr_iff]
      exact hW.2
    · intro W₁ _ W₂ _ h
      ext i
      exact freeGroupMap_injective e.injective (congrFun h i)
    · intro V hV
      refine ⟨fun i ↦ FreeGroup.map e.symm (V i), ?_, funext fun i ↦ freeGroupMap_symm_apply e _⟩
      rw [mem_smallCancFinset_iff, mem_presSpace_iff] at hV ⊢
      refine ⟨fun i ↦ (mem_cycWordBallFinset_freeGroupMap_iff e.symm.injective l₁ l₂ (V i)).mpr
        (hV.1 i), ?_⟩
      have hmap : List.ofFn V =
          (List.ofFn (fun i ↦ FreeGroup.map e.symm (V i))).map (freeGroupCongr e) := by
        rw [List.map_ofFn]
        exact congrArg List.ofFn (funext fun i ↦ by
          simp [freeGroupCongr_apply, freeGroupMap_symm_apply])
      rw [hmap, isMetricSmallCancellation_map_freeGroupCongr_iff] at hV
      exact hV.2
  rw [smallCancProb_def, smallCancProb_def, hsc, hpres]

end PresentationSpace

section FailureSetsAndOverallBound

/-- The finite set of cyclically reduced words of length `l` over `α` satisfying `HasSelfOverlap`
($\mathrm{NC}^1_\lambda$). -/
noncomputable def nc1Finset (α : Type*) [DecidableEq α] [Fintype α] (lam : ℝ) (l : ℕ) :
    Finset (FreeGroup α) := by
  classical
  exact (cycWordSphereFinset α l).filter fun w ↦ HasSelfOverlap lam w

/-- Definitional unfolding of `Papers.arxiv_2002_07356.nc1Finset`. -/
lemma nc1Finset_def (α : Type*) [DecidableEq α] [Fintype α] (lam : ℝ) (l : ℕ)
    [DecidablePred fun w : FreeGroup α ↦ HasSelfOverlap lam w] :
    nc1Finset α lam l = (cycWordSphereFinset α l).filter fun w ↦ HasSelfOverlap lam w := by
  unfold nc1Finset
  exact Finset.filter_congr_decidable _ _ _

/-- Membership characterization for `Papers.arxiv_2002_07356.nc1Finset`. -/
@[simp, grind =]
theorem mem_nc1Finset_iff {α : Type*} [DecidableEq α] [Fintype α]
    {lam : ℝ} {l : ℕ} {w : FreeGroup α} :
    w ∈ nc1Finset α lam l ↔ w ∈ cycWordSphereFinset α l ∧ HasSelfOverlap lam w := by
  classical
  rw [nc1Finset_def, Finset.mem_filter]

/-- `nc1Finset α lam l` is a subset of `cycWordSphereFinset α l`. -/
theorem nc1Finset_subset_cycWordSphereFinset (α : Type*) [DecidableEq α] [Fintype α]
    (lam : ℝ) (l : ℕ) :
    nc1Finset α lam l ⊆ cycWordSphereFinset α l := by
  classical
  rw [nc1Finset_def]
  exact Finset.filter_subset _ _

private lemma not_hasSelfOverlap_of_length_le_one {α : Type*} [DecidableEq α]
    {lam : ℝ} {w : FreeGroup α} (hw : w.toWord.length ≤ 1) :
    ¬ HasSelfOverlap lam w := by
  rw [hasSelfOverlap_def]
  rintro ⟨d₁, d₂, hd₁, hd₂, _⟩
  omega

/-- There are no self-overlapping cyclically reduced words of length `0`. -/
@[simp]
lemma nc1Finset_zero (α : Type*) [DecidableEq α] [Fintype α] (lam : ℝ) :
    nc1Finset α lam 0 = ∅ := by
  ext w
  simp only [mem_nc1Finset_iff, Finset.notMem_empty, iff_false, not_and]
  intro hw
  rw [mem_cycWordSphereFinset_iff] at hw
  exact not_hasSelfOverlap_of_length_le_one (by omega)

/-- There are no self-overlapping cyclically reduced words of length `1`. -/
@[simp]
lemma nc1Finset_one (α : Type*) [DecidableEq α] [Fintype α] (lam : ℝ) :
    nc1Finset α lam 1 = ∅ := by
  ext w
  simp only [mem_nc1Finset_iff, Finset.notMem_empty, iff_false, not_and]
  intro hw
  rw [mem_cycWordSphereFinset_iff] at hw
  exact not_hasSelfOverlap_of_length_le_one hw.1.le

/-- Exact count $\mathrm{NC}^1_\lambda(|\alpha|, \ell)$ of cyclically reduced length-`l` words
over `α` satisfying `HasSelfOverlap`. -/
noncomputable def nc1Count (α : Type*) [DecidableEq α] [Fintype α] (lam : ℝ) (l : ℕ) : ℕ :=
  (nc1Finset α lam l).card

/-- Definitional unfolding of `Papers.arxiv_2002_07356.nc1Count`. -/
lemma nc1Count_def (α : Type*) [DecidableEq α] [Fintype α] (lam : ℝ) (l : ℕ) :
    nc1Count α lam l = (nc1Finset α lam l).card := rfl

/-- At length `0`, `nc1Count α lam 0 = 0`. -/
@[simp]
lemma nc1Count_zero (α : Type*) [DecidableEq α] [Fintype α] (lam : ℝ) :
    nc1Count α lam 0 = 0 := by
  simp [nc1Count_def]

/-- At length `1`, `nc1Count α lam 1 = 0`. -/
@[simp]
lemma nc1Count_one (α : Type*) [DecidableEq α] [Fintype α] (lam : ℝ) :
    nc1Count α lam 1 = 0 := by
  simp [nc1Count_def]

/-- `nc1Count α lam l` is bounded above by `(cycWordSphereFinset α l).card`. -/
theorem nc1Count_le_card_cycWordSphereFinset (α : Type*) [DecidableEq α] [Fintype α]
    (lam : ℝ) (l : ℕ) :
    nc1Count α lam l ≤ (cycWordSphereFinset α l).card :=
  Finset.card_le_card (nc1Finset_subset_cycWordSphereFinset α lam l)

/-- For `1 ≤ Fintype.card α`, `nc1Count α lam l ≤ crCount (Fintype.card α) l`. -/
theorem nc1Count_le_crCount (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 1 ≤ Fintype.card α) (lam : ℝ) (l : ℕ) :
    nc1Count α lam l ≤ crCount (Fintype.card α) l := by
  rw [← card_cycWordSphereFinset_eq_crCount α hr l]
  exact nc1Count_le_card_cycWordSphereFinset α lam l

/-- `nc1Count α lam l` is antitone in `λ`. -/
theorem nc1Count_antitone (α : Type*) [DecidableEq α] [Fintype α]
    {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) (l : ℕ) :
    nc1Count α lam₂ l ≤ nc1Count α lam₁ l := by
  refine Finset.card_le_card fun w hw ↦ ?_
  rw [mem_nc1Finset_iff] at hw ⊢
  exact ⟨hw.1, hw.2.mono hlam⟩

/-- Alphabet-cardinality invariance of `nc1Count`. -/
theorem nc1Count_congr_card {α β : Type*} [DecidableEq α] [Fintype α]
    [DecidableEq β] [Fintype β] (hcard : Fintype.card α = Fintype.card β)
    (lam : ℝ) (l : ℕ) :
    nc1Count α lam l = nc1Count β lam l := by
  refine Trunc.induction_on (Fintype.truncEquivOfCardEq hcard) fun e ↦ ?_
  rw [nc1Count_def, nc1Count_def]
  refine Finset.card_bij (fun w _ ↦ FreeGroup.map e w) ?_
    (fun _ _ _ _ h ↦ freeGroupMap_injective e.injective h) ?_
  · intro w hw
    rw [mem_nc1Finset_iff] at hw ⊢
    exact ⟨(mem_cycWordSphereFinset_freeGroupMap_iff e.injective l w).mpr hw.1,
      by simpa [← freeGroupCongr_apply] using (hasSelfOverlap_freeGroupCongr_iff e).mpr hw.2⟩
  · intro v hv
    refine ⟨FreeGroup.map e.symm v, ?_, freeGroupMap_symm_apply e v⟩
    rw [mem_nc1Finset_iff] at hv ⊢
    exact ⟨(mem_cycWordSphereFinset_freeGroupMap_iff e.symm.injective l v).mpr hv.1,
      by simpa [← freeGroupCongr_apply] using
        (hasSelfOverlap_freeGroupCongr_iff e.symm).mpr hv.2⟩

/-- Ball sum $\mathrm{NC}^1_\lambda(|\alpha|, \ell_1, \ell_2) =
\sum_{\ell=\ell_1}^{\ell_2} \mathrm{NC}^1_\lambda(|\alpha|, \ell)$. -/
noncomputable def nc1BallCount (α : Type*) [DecidableEq α] [Fintype α]
    (lam : ℝ) (l₁ l₂ : ℕ) : ℕ :=
  ∑ l ∈ Finset.Icc l₁ l₂, nc1Count α lam l

/-- Definitional unfolding of `Papers.arxiv_2002_07356.nc1BallCount`. -/
lemma nc1BallCount_def (α : Type*) [DecidableEq α] [Fintype α] (lam : ℝ) (l₁ l₂ : ℕ) :
    nc1BallCount α lam l₁ l₂ = ∑ l ∈ Finset.Icc l₁ l₂, nc1Count α lam l := rfl

/-- Single-length specialization `nc1BallCount α lam l l = nc1Count α lam l`. -/
@[simp]
lemma nc1BallCount_self (α : Type*) [DecidableEq α] [Fintype α] (lam : ℝ) (l : ℕ) :
    nc1BallCount α lam l l = nc1Count α lam l := by
  simp [nc1BallCount_def]

/-- For `1 ≤ Fintype.card α`, `nc1BallCount α lam l₁ l₂ ≤ crRange (Fintype.card α) l₁ l₂`. -/
theorem nc1BallCount_le_crRange (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 1 ≤ Fintype.card α) (lam : ℝ) (l₁ l₂ : ℕ) :
    nc1BallCount α lam l₁ l₂ ≤ crRange (Fintype.card α) l₁ l₂ := by
  rw [nc1BallCount_def, crRange_def]
  exact Finset.sum_le_sum fun l _ ↦ nc1Count_le_crCount α hr lam l

/-- Alphabet-cardinality invariance of `nc1BallCount`. -/
theorem nc1BallCount_congr_card {α β : Type*} [DecidableEq α] [Fintype α]
    [DecidableEq β] [Fintype β] (hcard : Fintype.card α = Fintype.card β)
    (lam : ℝ) (l₁ l₂ : ℕ) :
    nc1BallCount α lam l₁ l₂ = nc1BallCount β lam l₁ l₂ := by
  rw [nc1BallCount_def, nc1BallCount_def]
  exact Finset.sum_congr rfl fun l _ ↦ nc1Count_congr_card hcard lam l

/-- `nc1BallCount α lam l₁ l₂` equals the number of elements in `cycWordBallFinset α l₁ l₂`
satisfying `HasSelfOverlap lam`. -/
theorem nc1BallCount_eq_card_filter (α : Type*) [DecidableEq α] [Fintype α]
    (lam : ℝ) (l₁ l₂ : ℕ) [DecidablePred fun w : FreeGroup α ↦ HasSelfOverlap lam w] :
    nc1BallCount α lam l₁ l₂ =
      ((cycWordBallFinset α l₁ l₂).filter fun w ↦ HasSelfOverlap lam w).card := by
  have hbi : ((cycWordBallFinset α l₁ l₂).filter fun w ↦ HasSelfOverlap lam w) =
      (Finset.Icc l₁ l₂).biUnion fun l ↦
        (cycWordSphereFinset α l).filter fun w ↦ HasSelfOverlap lam w := by
    ext w
    simp [cycWordBallFinset_def, and_assoc]
  have hdisj : Set.PairwiseDisjoint (Finset.Icc l₁ l₂ : Set ℕ)
      fun l ↦ (cycWordSphereFinset α l).filter fun w ↦ HasSelfOverlap lam w := by
    intro a _ b _ hab
    exact (disjoint_cycWordSphereFinset α hab).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [hbi, Finset.card_biUnion hdisj, nc1BallCount_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [nc1Count_def, nc1Finset_def]

/-- `HasPairOverlap` is symmetric in its two relator arguments. -/
theorem hasPairOverlap_comm {α : Type*} [DecidableEq α] {lam : ℝ} {w₁ w₂ : FreeGroup α} :
    HasPairOverlap lam w₁ w₂ ↔ HasPairOverlap lam w₂ w₁ :=
  ⟨HasPairOverlap.symm, HasPairOverlap.symm⟩

/-- Finite set of ordered pairs `(w₁, w₂)` of cyclically reduced words in
`cycWordBallFinset α l₁ l₂` satisfying `HasPairOverlap lam w₁ w₂` ($\mathrm{NC}^2_\lambda$). -/
noncomputable def nc2PairFinset (α : Type*) [DecidableEq α] [Fintype α]
    (lam : ℝ) (l₁ l₂ : ℕ) : Finset (FreeGroup α × FreeGroup α) := by
  classical
  exact ((cycWordBallFinset α l₁ l₂) ×ˢ (cycWordBallFinset α l₁ l₂)).filter
    fun p ↦ HasPairOverlap lam p.1 p.2

/-- Definitional unfolding of `Papers.arxiv_2002_07356.nc2PairFinset`. -/
lemma nc2PairFinset_def (α : Type*) [DecidableEq α] [Fintype α]
    (lam : ℝ) (l₁ l₂ : ℕ)
    [DecidablePred fun p : FreeGroup α × FreeGroup α ↦ HasPairOverlap lam p.1 p.2] :
    nc2PairFinset α lam l₁ l₂ =
      ((cycWordBallFinset α l₁ l₂) ×ˢ (cycWordBallFinset α l₁ l₂)).filter
        fun p ↦ HasPairOverlap lam p.1 p.2 := by
  unfold nc2PairFinset
  exact Finset.filter_congr_decidable _ _ _

/-- Membership characterization for `Papers.arxiv_2002_07356.nc2PairFinset`. -/
@[simp, grind =]
theorem mem_nc2PairFinset_iff {α : Type*} [DecidableEq α] [Fintype α]
    {lam : ℝ} {l₁ l₂ : ℕ} {p : FreeGroup α × FreeGroup α} :
    p ∈ nc2PairFinset α lam l₁ l₂ ↔
      p.1 ∈ cycWordBallFinset α l₁ l₂ ∧ p.2 ∈ cycWordBallFinset α l₁ l₂ ∧
        HasPairOverlap lam p.1 p.2 := by
  classical
  rw [nc2PairFinset_def, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- `nc2PairFinset α lam l₁ l₂` is contained in `(cycWordBallFinset α l₁ l₂) ×ˢ
(cycWordBallFinset α l₁ l₂)`. -/
theorem nc2PairFinset_subset_product (α : Type*) [DecidableEq α] [Fintype α]
    (lam : ℝ) (l₁ l₂ : ℕ) :
    nc2PairFinset α lam l₁ l₂ ⊆ (cycWordBallFinset α l₁ l₂) ×ˢ (cycWordBallFinset α l₁ l₂) := by
  classical
  rw [nc2PairFinset_def]
  exact Finset.filter_subset _ _

/-- Swapping coordinates preserves `nc2PairFinset α lam l₁ l₂`. -/
theorem swap_mem_nc2PairFinset_iff {α : Type*} [DecidableEq α] [Fintype α]
    {lam : ℝ} {l₁ l₂ : ℕ} {p : FreeGroup α × FreeGroup α} :
    p.swap ∈ nc2PairFinset α lam l₁ l₂ ↔ p ∈ nc2PairFinset α lam l₁ l₂ := by
  simp only [mem_nc2PairFinset_iff, Prod.fst_swap, Prod.snd_swap, hasPairOverlap_comm]
  tauto

/-- Exact count $\mathrm{NC}^2_\lambda(|\alpha|, \ell_1, \ell_2)$ of ordered pairs of cyclically
reduced words of lengths in `[l₁, l₂]` satisfying `HasPairOverlap`. -/
noncomputable def nc2Count (α : Type*) [DecidableEq α] [Fintype α]
    (lam : ℝ) (l₁ l₂ : ℕ) : ℕ :=
  (nc2PairFinset α lam l₁ l₂).card

/-- Definitional unfolding of `Papers.arxiv_2002_07356.nc2Count`. -/
lemma nc2Count_def (α : Type*) [DecidableEq α] [Fintype α] (lam : ℝ) (l₁ l₂ : ℕ) :
    nc2Count α lam l₁ l₂ = (nc2PairFinset α lam l₁ l₂).card := rfl

/-- `nc2Count α lam l₁ l₂` is bounded above by `(cycWordBallFinset α l₁ l₂).card ^ 2`. -/
theorem nc2Count_le_sq (α : Type*) [DecidableEq α] [Fintype α] (lam : ℝ) (l₁ l₂ : ℕ) :
    nc2Count α lam l₁ l₂ ≤ (cycWordBallFinset α l₁ l₂).card ^ 2 := by
  rw [nc2Count_def, sq, ← Finset.card_product]
  exact Finset.card_le_card (nc2PairFinset_subset_product α lam l₁ l₂)

/-- For `1 ≤ Fintype.card α`, `nc2Count α lam l₁ l₂ ≤ crRange (Fintype.card α) l₁ l₂ ^ 2`. -/
theorem nc2Count_le_crRange_sq (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 1 ≤ Fintype.card α) (lam : ℝ) (l₁ l₂ : ℕ) :
    nc2Count α lam l₁ l₂ ≤ crRange (Fintype.card α) l₁ l₂ ^ 2 := by
  rw [← card_cycWordBallFinset_eq_crRange α hr l₁ l₂]
  exact nc2Count_le_sq α lam l₁ l₂

/-- `nc2Count α lam l₁ l₂` is antitone in `λ`. -/
theorem nc2Count_antitone (α : Type*) [DecidableEq α] [Fintype α]
    {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) (l₁ l₂ : ℕ) :
    nc2Count α lam₂ l₁ l₂ ≤ nc2Count α lam₁ l₁ l₂ := by
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [mem_nc2PairFinset_iff] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.mono hlam⟩

/-- Alphabet-cardinality invariance of `nc2Count`. -/
theorem nc2Count_congr_card {α β : Type*} [DecidableEq α] [Fintype α]
    [DecidableEq β] [Fintype β] (hcard : Fintype.card α = Fintype.card β)
    (lam : ℝ) (l₁ l₂ : ℕ) :
    nc2Count α lam l₁ l₂ = nc2Count β lam l₁ l₂ := by
  refine Trunc.induction_on (Fintype.truncEquivOfCardEq hcard) fun e ↦ ?_
  rw [nc2Count_def, nc2Count_def]
  refine Finset.card_bij (fun p _ ↦ (FreeGroup.map e p.1, FreeGroup.map e p.2)) ?_ ?_ ?_
  · intro p hp
    rw [mem_nc2PairFinset_iff] at hp ⊢
    exact ⟨(mem_cycWordBallFinset_freeGroupMap_iff e.injective l₁ l₂ p.1).mpr hp.1,
      (mem_cycWordBallFinset_freeGroupMap_iff e.injective l₁ l₂ p.2).mpr hp.2.1,
      by simpa [← freeGroupCongr_apply] using (hasPairOverlap_freeGroupCongr_iff e).mpr hp.2.2⟩
  · intro p₁ _ p₂ _ h
    ext
    · exact freeGroupMap_injective e.injective (congrArg Prod.fst h)
    · exact freeGroupMap_injective e.injective (congrArg Prod.snd h)
  · rintro ⟨v₁, v₂⟩ hv
    refine ⟨(FreeGroup.map e.symm v₁, FreeGroup.map e.symm v₂), ?_,
      Prod.ext (freeGroupMap_symm_apply e v₁) (freeGroupMap_symm_apply e v₂)⟩
    rw [mem_nc2PairFinset_iff] at hv ⊢
    exact ⟨(mem_cycWordBallFinset_freeGroupMap_iff e.symm.injective l₁ l₂ v₁).mpr hv.1,
      (mem_cycWordBallFinset_freeGroupMap_iff e.symm.injective l₁ l₂ v₂).mpr hv.2.1,
      by simpa [← freeGroupCongr_apply] using
        (hasPairOverlap_freeGroupCongr_iff e.symm).mpr hv.2.2⟩

/-- Equal-length pair failure count $\mathrm{NC}^2_\lambda(|\alpha|, \ell) =
\mathrm{NC}^2_\lambda(|\alpha|, \ell, \ell)$. -/
noncomputable def nc2SelfCount (α : Type*) [DecidableEq α] [Fintype α] (lam : ℝ) (l : ℕ) : ℕ :=
  nc2Count α lam l l

/-- Definitional unfolding of `Papers.arxiv_2002_07356.nc2SelfCount`. -/
lemma nc2SelfCount_def (α : Type*) [DecidableEq α] [Fintype α] (lam : ℝ) (l : ℕ) :
    nc2SelfCount α lam l = nc2Count α lam l l := rfl

/-- Alphabet-cardinality invariance of `nc2SelfCount`. -/
theorem nc2SelfCount_congr_card {α β : Type*} [DecidableEq α] [Fintype α]
    [DecidableEq β] [Fintype β] (hcard : Fintype.card α = Fintype.card β)
    (lam : ℝ) (l : ℕ) :
    nc2SelfCount α lam l = nc2SelfCount β lam l :=
  nc2Count_congr_card hcard lam l l

/-- `nc2SelfCount α lam l` counts ordered pairs in `cycWordSphereFinset α l ×ˢ
cycWordSphereFinset α l` satisfying `HasPairOverlap lam`. -/
theorem nc2SelfCount_eq_card_filter (α : Type*) [DecidableEq α] [Fintype α]
    (lam : ℝ) (l : ℕ)
    [DecidablePred fun p : FreeGroup α × FreeGroup α ↦ HasPairOverlap lam p.1 p.2] :
    nc2SelfCount α lam l =
      ((cycWordSphereFinset α l ×ˢ cycWordSphereFinset α l).filter
        fun p ↦ HasPairOverlap lam p.1 p.2).card := by
  rw [nc2SelfCount_def, nc2Count_def, nc2PairFinset_def, cycWordBallFinset_self]

private lemma card_filter_lt_pairs (m : ℕ) :
    ((Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 < p.2).card = m.choose 2 := by
  trans ((Finset.univ : Finset (Fin m)).powersetCard 2).card
  swap
  · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin m))) ?_ ?_ ?_
  · rintro ⟨i, j⟩ hij
    rw [Finset.mem_filter] at hij
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij.2.ne⟩
  · rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
    have hlt₁ : i₁ < j₁ := (Finset.mem_filter.mp h₁).2
    have hlt₂ : i₂ < j₂ := (Finset.mem_filter.mp h₂).2
    have hmem : ∀ x ∈ ({i₁, j₁} : Finset (Fin m)), x ∈ ({i₂, j₂} : Finset (Fin m)) :=
      fun x hx ↦ heq ▸ hx
    have h1 := hmem i₁ (by simp)
    have h2 := hmem j₁ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hlt₁.ne
    · exact Prod.ext h1 h2
    · exact absurd (hlt₂.trans (h2 ▸ h1 ▸ hlt₁)) (lt_irrefl _)
    · exact absurd (h1.trans h2.symm) hlt₁.ne
  · intro s hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩

private lemma card_presSpace_filter_mem {α : Type*} [DecidableEq α] [Fintype α]
    (l₁ l₂ m : ℕ) (S : Finset (FreeGroup α)) (hS : S ⊆ cycWordBallFinset α l₁ l₂)
    (i : Fin m) :
    ((presSpace α l₁ l₂ m).filter fun W ↦ W i ∈ S).card =
      S.card * (cycWordBallFinset α l₁ l₂).card ^ (m - 1) := by
  have heq : ((presSpace α l₁ l₂ m).filter fun W ↦ W i ∈ S) =
      Fintype.piFinset fun k : Fin m ↦ if k = i then S else cycWordBallFinset α l₁ l₂ := by
    ext W
    simp only [Finset.mem_filter, mem_presSpace_iff, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hW, hi⟩ k
      split_ifs with hk
      · rwa [hk]
      · exact hW k
    · intro hW
      refine ⟨fun k ↦ ?_, by simpa using hW i⟩
      have hk := hW k
      split_ifs at hk with hki
      · exact hS hk
      · exact hk
  rw [heq, Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  congr 1
  have hprod : (∏ k ∈ Finset.univ.erase i,
      (if k = i then S else cycWordBallFinset α l₁ l₂).card) =
      ∏ _k ∈ Finset.univ.erase i, (cycWordBallFinset α l₁ l₂).card := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    simp only [hki, ↓reduceIte]
  rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin]

private lemma card_presSpace_filter_pair {α : Type*} [DecidableEq α] [Fintype α]
    (lam : ℝ) (l₁ l₂ m : ℕ) {i j : Fin m} (hij : i ≠ j)
    [DecidablePred fun W : Fin m → FreeGroup α ↦ HasPairOverlap lam (W i) (W j)] :
    ((presSpace α l₁ l₂ m).filter fun (W : Fin m → FreeGroup α) ↦
        HasPairOverlap lam (W i) (W j)).card =
      nc2Count α lam l₁ l₂ * (cycWordBallFinset α l₁ l₂).card ^ (m - 2) := by
  classical
  let R := {k : Fin m // k ≠ i ∧ k ≠ j}
  have hcardR : Fintype.card R = m - 2 := by
    have hsub : (Finset.univ.filter fun k : Fin m ↦ k ≠ i ∧ k ≠ j) =
        (Finset.univ.erase i).erase j := by
      ext k; simp [and_comm]
    rw [Fintype.card_subtype, hsub, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm,
      Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
    omega
  rw [nc2Count_def, ← hcardR, ← Finset.card_univ (α := R), ← Finset.prod_const,
    ← Fintype.card_piFinset (fun _ : R ↦ cycWordBallFinset α l₁ l₂), ← Finset.card_product]
  refine Finset.card_bij
    (fun (W : Fin m → FreeGroup α) _ ↦ ((W i, W j), fun k : R ↦ W k.1)) ?_ ?_ ?_
  · intro W hW
    rw [Finset.mem_filter, mem_presSpace_iff] at hW
    rw [Finset.mem_product, mem_nc2PairFinset_iff, Fintype.mem_piFinset]
    exact ⟨⟨hW.1 i, hW.1 j, hW.2⟩, fun k ↦ hW.1 k.1⟩
  · intro W₁ _ W₂ _ heq
    ext k
    by_cases hki : k = i
    · subst hki; exact congrArg (Prod.fst ∘ Prod.fst) heq
    · by_cases hkj : k = j
      · subst hkj; exact congrArg (Prod.snd ∘ Prod.fst) heq
      · exact congrFun (congrArg Prod.snd heq) ⟨k, hki, hkj⟩
  · rintro ⟨⟨u, v⟩, g⟩ hmem
    rw [Finset.mem_product, mem_nc2PairFinset_iff, Fintype.mem_piFinset] at hmem
    refine ⟨fun k ↦ if h1 : k = i then u else if h2 : k = j then v else g ⟨k, h1, h2⟩, ?_, ?_⟩
    · rw [Finset.mem_filter, mem_presSpace_iff]
      refine ⟨fun k ↦ ?_, ?_⟩
      · split_ifs
        · exact hmem.1.1
        · exact hmem.1.2.1
        · exact hmem.2 _
      · simp [hij.symm, hmem.1.2.2]
    · exact Prod.ext (Prod.ext (by simp) (by simp [hij.symm]))
        (funext fun ⟨k, hki, hkj⟩ ↦ by simp [hki, hkj])

/-- Repaired lower bound on metric small cancellation probability valid for all `l₁ ≤ l₂`
(including `l₁ = 0`): when `l₁ = 0`, the numerator of the `m` term includes `+ 1` for the empty
relator `1 ∈ cycWordBallFinset α 0 l₂`. -/
theorem overall_lower_bound (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 1 ≤ Fintype.card α) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) (m : ℕ) :
    1 - (m : ℝ) *
          ((((if l₁ = 0 then 1 else 0) + nc1BallCount α lam l₁ l₂ : ℕ) : ℝ) /
            (crRange (Fintype.card α) l₁ l₂ : ℝ)) -
        ((m.choose 2 : ℕ) : ℝ) *
          ((nc2Count α lam l₁ l₂ : ℝ) / (crRange (Fintype.card α) l₁ l₂ : ℝ) ^ 2) ≤
      smallCancProb α lam l₁ l₂ m := by
  classical
  set B := cycWordBallFinset α l₁ l₂
  set CR := crRange (Fintype.card α) l₁ l₂
  have hB_card : B.card = CR := card_cycWordBallFinset_eq_crRange α hr l₁ l₂
  have hCR_pos : 0 < CR := crRange_pos (Fintype.card α) hl
  have hpres_card : (presSpace α l₁ l₂ m).card = CR ^ m := by rw [card_presSpace, hB_card]
  have hpres_posR : (0 : ℝ) < ((CR : ℝ) ^ m) := pow_pos (Nat.cast_pos.mpr hCR_pos) m
  let nc1Ball : Finset (FreeGroup α) := B.filter fun w ↦ HasSelfOverlap lam w
  have hnc1Ball_card : nc1Ball.card = nc1BallCount α lam l₁ l₂ :=
    (nc1BallCount_eq_card_filter α lam l₁ l₂).symm
  let badWords : Finset (FreeGroup α) := if l₁ = 0 then insert 1 nc1Ball else nc1Ball
  have hbadWords_sub : badWords ⊆ B := by
    intro w hw
    dsimp only [badWords] at hw
    split_ifs at hw with hl0
    · rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact (mem_cycWordBallFinset_iff α).mpr
          ⟨Nat.le_of_eq (by simp [hl0]), Nat.zero_le _, by simp⟩
      · exact Finset.filter_subset _ _ hw'
    · exact Finset.filter_subset _ _ hw
  have hbadWords_card : badWords.card = (if l₁ = 0 then 1 else 0) + nc1BallCount α lam l₁ l₂ := by
    dsimp only [badWords]
    split_ifs with hl0
    · have h1not : (1 : FreeGroup α) ∉ nc1Ball := fun hmem ↦
        not_hasSelfOverlap_of_length_le_one (by simp) (Finset.mem_filter.mp hmem).2
      rw [Finset.card_insert_of_notMem h1not, hnc1Ball_card]; omega
    · rw [hnc1Ball_card, zero_add]
  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 < p.2
  let bad1 : Fin m → Finset (Fin m → FreeGroup α) :=
    fun i ↦ (presSpace α l₁ l₂ m).filter fun W ↦ W i ∈ badWords
  let bad2 : Fin m × Fin m → Finset (Fin m → FreeGroup α) :=
    fun p ↦ (presSpace α l₁ l₂ m).filter fun W ↦ HasPairOverlap lam (W p.1) (W p.2)
  have hbad_sub : presSpace α l₁ l₂ m \ smallCancFinset α lam l₁ l₂ m ⊆
      Finset.univ.biUnion bad1 ∪ pairs.biUnion bad2 := by
    intro W hW
    rw [Finset.mem_sdiff, mem_smallCancFinset_iff] at hW
    have hWpres := hW.1
    have hnot : ¬ IsMetricSmallCancellation lam (List.ofFn W) := fun h ↦ hW.2 ⟨hWpres, h⟩
    have hcr : ∀ w ∈ List.ofFn W, IsCyclicallyReduced w.toWord := fun w hw ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      exact ((mem_cycWordBallFinset_iff α).mp (mem_presSpace_iff.mp hWpres i)).2.2
    by_cases hone : ∃ i : Fin m, W i = 1
    · obtain ⟨i, hi1⟩ := hone
      have hl0 : l₁ = 0 := by
        have hle := ((mem_cycWordBallFinset_iff α).mp (mem_presSpace_iff.mp hWpres i)).1
        rw [hi1, toWord_one, List.length_nil] at hle; omega
      refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_filter.mpr ⟨hWpres, ?_⟩⟩)
      dsimp only [badWords]; simp only [hl0, ↓reduceIte, hi1]; exact Finset.mem_insert_self 1 _
    · push Not at hone
      have hne : ∀ w ∈ List.ofFn W, w ≠ 1 := fun w hw ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw; exact hone i
      rcases (not_isMetricSmallCancellation_iff hlam0 hlam1 hcr hne).mp hnot with
        ⟨w, hw, hself⟩ | ⟨i, j, hij, hpair⟩
      · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hw
        refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
          Finset.mem_filter.mpr ⟨hWpres, ?_⟩⟩)
        have hmem_nc1 : W k ∈ nc1Ball :=
          Finset.mem_filter.mpr ⟨mem_presSpace_iff.mp hWpres k, hself⟩
        dsimp only [badWords]; split_ifs
        · exact Finset.mem_insert_of_mem hmem_nc1
        · exact hmem_nc1
      · let i' : Fin m := ⟨i.1, by simpa [List.length_ofFn] using i.2⟩
        let j' : Fin m := ⟨j.1, by simpa [List.length_ofFn] using j.2⟩
        have hij' : i' ≠ j' := fun h ↦ hij (Fin.ext (by simpa [i', j'] using congrArg Fin.val h))
        have hpair' : HasPairOverlap lam (W i') (W j') := by simpa [i', j'] using hpair
        refine Finset.mem_union_right _ ?_
        rcases lt_or_gt_of_ne hij' with hlt | hgt
        · exact Finset.mem_biUnion.mpr ⟨(i', j'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
            Finset.mem_filter.mpr ⟨hWpres, hpair'⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨(j', i'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
            Finset.mem_filter.mpr ⟨hWpres, hpair'.symm⟩⟩
  have hbad_le : (presSpace α l₁ l₂ m \ smallCancFinset α lam l₁ l₂ m).card ≤
      (∑ i : Fin m, (bad1 i).card) + ∑ p ∈ pairs, (bad2 p).card :=
    (Finset.card_le_card hbad_sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le))
  have hsum1 : (∑ i : Fin m, ((bad1 i).card : ℝ)) / ((CR : ℝ) ^ m) =
      (m : ℝ) * (((badWords.card : ℕ) : ℝ) / (CR : ℝ)) := by
    cases m with
    | zero => simp
    | succ m' =>
      have hterm : ∀ i : Fin (m' + 1), (bad1 i).card = badWords.card * CR ^ m' := fun i ↦ by
        simpa [bad1, B, hB_card] using
          card_presSpace_filter_mem l₁ l₂ (m' + 1) badWords hbadWords_sub i
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; rw [pow_succ']; field_simp
  have hsum2 : (∑ p ∈ pairs, ((bad2 p).card : ℝ)) / ((CR : ℝ) ^ m) =
      ((m.choose 2 : ℕ) : ℝ) * ((nc2Count α lam l₁ l₂ : ℝ) / (CR : ℝ) ^ 2) := by
    rcases lt_or_ge m 2 with hm2 | hm2
    · have hp_empty : pairs = ∅ := Finset.filter_eq_empty_iff.mpr fun ⟨a, b⟩ _ hab ↦ by omega
      simp [hp_empty, Nat.choose_eq_zero_of_lt hm2]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm2
      have hterm : ∀ p ∈ pairs, (bad2 p).card = nc2Count α lam l₁ l₂ * CR ^ k := fun p hp ↦ by
        have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        have hkm : 2 + k - 2 = k := by omega
        dsimp only [bad2]
        rw [card_presSpace_filter_pair lam l₁ l₂ (2 + k) hp_lt.ne, hB_card, hkm]
      have hsum_nat : ∑ p ∈ pairs, (bad2 p).card =
          (2 + k).choose 2 * (nc2Count α lam l₁ l₂ * CR ^ k) := by
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_filter_lt_pairs, smul_eq_mul]
      have hsumR : (∑ p ∈ pairs, ((bad2 p).card : ℝ)) =
          (((2 + k).choose 2 : ℕ) : ℝ) * ((nc2Count α lam l₁ l₂ : ℝ) * (CR : ℝ) ^ k) := by
        exact_mod_cast hsum_nat
      rw [hsumR, add_comm 2 k, pow_add]; field_simp
  have hsplit : (smallCancFinset α lam l₁ l₂ m).card +
      (presSpace α l₁ l₂ m \ smallCancFinset α lam l₁ l₂ m).card = CR ^ m := by
    rw [← hpres_card, add_comm]
    exact Finset.card_sdiff_add_card_eq_card (smallCancFinset_subset_presSpace α lam l₁ l₂ m)
  have hbadR : ((presSpace α l₁ l₂ m \ smallCancFinset α lam l₁ l₂ m).card : ℝ) ≤
      (∑ i : Fin m, ((bad1 i).card : ℝ)) + ∑ p ∈ pairs, ((bad2 p).card : ℝ) := by
    exact_mod_cast hbad_le
  have hsplitR : ((smallCancFinset α lam l₁ l₂ m).card : ℝ) +
      ((presSpace α l₁ l₂ m \ smallCancFinset α lam l₁ l₂ m).card : ℝ) = (CR : ℝ) ^ m := by
    exact_mod_cast hsplit
  rw [smallCancProb_def, hpres_card]
  have hprob : ((smallCancFinset α lam l₁ l₂ m).card : ℝ) / ((CR ^ m : ℕ) : ℝ) =
      1 - ((presSpace α l₁ l₂ m \ smallCancFinset α lam l₁ l₂ m).card : ℝ) / (CR : ℝ) ^ m := by
    push_cast; field_simp; linarith
  rw [hprob, ← hbadWords_card, ← hsum1, ← hsum2]
  have hdiv : ((presSpace α l₁ l₂ m \ smallCancFinset α lam l₁ l₂ m).card : ℝ) / (CR : ℝ) ^ m ≤
      (∑ i : Fin m, ((bad1 i).card : ℝ)) / (CR : ℝ) ^ m +
        (∑ p ∈ pairs, ((bad2 p).card : ℝ)) / (CR : ℝ) ^ m := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hbadR hpres_posR.le
  linarith

/-- Exact printed union-bound lower estimate (`eq:overall-bound`) on metric small cancellation
probability when `1 ≤ l₁` and `l₁ ≤ l₂`. -/
theorem overall_lower_bound_of_pos (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 1 ≤ Fintype.card α) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {l₁ l₂ : ℕ} (hl₁ : 1 ≤ l₁) (hl : l₁ ≤ l₂) (m : ℕ) :
    1 - (m : ℝ) * ((nc1BallCount α lam l₁ l₂ : ℝ) / (crRange (Fintype.card α) l₁ l₂ : ℝ)) -
        ((m.choose 2 : ℕ) : ℝ) *
          ((nc2Count α lam l₁ l₂ : ℝ) / (crRange (Fintype.card α) l₁ l₂ : ℝ) ^ 2) ≤
      smallCancProb α lam l₁ l₂ m := by
  have h := overall_lower_bound α hr hlam0 hlam1 hl m
  have hl0 : l₁ ≠ 0 := by omega
  simpa [hl0] using h

private lemma isMetricSmallCancellation_singleton_of_length_one {α : Type*} [DecidableEq α]
    {lam : ℝ} (hlam : 0 < lam) {w : FreeGroup α} (hw : w.toWord.length = 1) :
    IsMetricSmallCancellation lam [w] := by
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hw
  have hw_eq : w = mk [a] := by rw [← mk_toWord (x := w), ha]
  have hw1 : w ≠ 1 := by
    intro h
    simp [h] at hw
  have hcr : IsCyclicallyReduced w.toWord := by
    rw [ha]
    exact IsCyclicallyReduced.singleton
  have hpf : ¬ Group.IsProperPower w := by
    rw [hw_eq]
    rcases a with ⟨x, _ | _⟩
    · change ¬ Group.IsProperPower (of x)⁻¹
      simp [Group.isProperPower_inv]
    · change ¬ Group.IsProperPower (of x)
      exact not_isProperPower_of x
  rw [isMetricSmallCancellation_iff_lcp]
  refine ⟨isMinimalRelatorList_singleton_iff.mpr hw1, fun v hv ↦ by rwa [List.mem_singleton.mp hv],
    fun v hv ↦ by rwa [List.mem_singleton.mp hv], fun u hu v hv huv ↦ ?_⟩
  simp only [mem_cyclicSymmFinset_iff, List.mem_singleton, exists_eq_left, hw] at hu hv
  have hlen_u : u.toWord.length = 1 := by
    rcases hu with ⟨d, hd, rfl | rfl⟩ <;>
      · have hd0 : d = 0 := by omega
        subst hd0
        simpa using hw
  have hlen_v : v.toWord.length = 1 := by
    rcases hv with ⟨d, hd, rfl | rfl⟩ <;>
      · have hd0 : d = 0 := by omega
        subst hd0
        simpa using hw
  have hlcp0 : lcp u v = 0 := by
    by_contra hne0
    have h1 : 1 ≤ lcp u v := Nat.pos_of_ne_zero hne0
    have htake : u.toWord.take u.toWord.length = v.toWord.take v.toWord.length := by
      simpa [hlen_u, hlen_v] using (le_lcp_iff.mp h1).2.2
    rw [List.take_length, List.take_length] at htake
    exact huv (toWord_injective htake)
  rw [hlcp0, hlen_u, hlen_v, min_self]
  simpa using hlam

/-- Explicit counterexample disproving the printed bound `eq:overall-bound` at `l₁ = 0`:
for `α = Fin 2`, `lam = 1 / 6`, `l₁ = 0`, `l₂ = 1`, `m = 1`, we have `smallCancProb = 4 / 5 < 1`
whereas the printed right-hand side evaluates to `1`. -/
theorem erratum_eq_overall_bound_zero_witness :
    smallCancProb (Fin 2) (1 / 6) 0 1 1 = 4 / 5 ∧
      1 - (1 : ℝ) *
          ((nc1BallCount (Fin 2) (1 / 6) 0 1 : ℝ) /
            (crRange (Fintype.card (Fin 2)) 0 1 : ℝ)) -
        ((Nat.choose 1 2 : ℕ) : ℝ) *
          ((nc2Count (Fin 2) (1 / 6) 0 1 : ℝ) /
            (crRange (Fintype.card (Fin 2)) 0 1 : ℝ) ^ 2) = 1 ∧
      smallCancProb (Fin 2) (1 / 6) 0 1 1 <
        1 - (1 : ℝ) *
            ((nc1BallCount (Fin 2) (1 / 6) 0 1 : ℝ) /
              (crRange (Fintype.card (Fin 2)) 0 1 : ℝ)) -
          ((Nat.choose 1 2 : ℕ) : ℝ) *
            ((nc2Count (Fin 2) (1 / 6) 0 1 : ℝ) /
              (crRange (Fintype.card (Fin 2)) 0 1 : ℝ) ^ 2) := by
  have hcr : crRange (Fintype.card (Fin 2)) 0 1 = 5 := by
    rw [Fintype.card_fin, crRange_def, show Finset.Icc 0 1 = {0, 1} by decide,
      Finset.sum_pair (by decide), crCount_zero, crCount_one (by decide)]
  have hnc1 : nc1BallCount (Fin 2) (1 / 6) 0 1 = 0 := by
    rw [nc1BallCount_def, show Finset.Icc 0 1 = {0, 1} by decide,
      Finset.sum_pair (by decide), nc1Count_zero, nc1Count_one]
  have hpres : (presSpace (Fin 2) 0 1 1).card = 5 := by
    rw [card_presSpace_eq_crRange (Fin 2) (by decide), hcr, pow_one]
  have hsc : (smallCancFinset (Fin 2) (1 / 6) 0 1 1).card = 4 := by
    have hbij : (smallCancFinset (Fin 2) (1 / 6) 0 1 1).card =
        (cycWordSphereFinset (Fin 2) 1).card := by
      refine Finset.card_bij (fun W _ ↦ W 0) ?_ ?_ ?_
      · intro W hW
        rw [mem_smallCancFinset_iff, mem_presSpace_iff] at hW
        have hball := (mem_cycWordBallFinset_iff (Fin 2)).mp (hW.1 0)
        have hmin := (isMetricSmallCancellation_iff_lcp.mp hW.2).1
        have hne1 : W 0 ≠ 1 := IsMinimalRelatorList.ne_one hmin _ (List.mem_ofFn.mpr ⟨0, rfl⟩)
        have hlen1 : (W 0).toWord.length = 1 := by
          have hpos : 0 < (W 0).toWord.length :=
            List.length_pos_of_ne_nil (toWord_eq_nil_iff.not.mpr hne1)
          omega
        exact (mem_cycWordSphereFinset_iff (Fin 2)).mpr ⟨hlen1, hball.2.2⟩
      · intro W₁ _ W₂ _ heq
        ext i
        fin_cases i
        exact heq
      · intro w hw
        refine ⟨fun _ ↦ w, ?_, rfl⟩
        rw [mem_cycWordSphereFinset_iff] at hw
        rw [mem_smallCancFinset_iff, mem_presSpace_iff]
        refine ⟨fun _ ↦ (mem_cycWordBallFinset_iff (Fin 2)).mpr ⟨Nat.zero_le _, hw.1.le, hw.2⟩,
          ?_⟩
        have hlist : List.ofFn (fun _ : Fin 1 ↦ w) = [w] := by simp
        rw [hlist]
        exact isMetricSmallCancellation_singleton_of_length_one (by norm_num) hw.1
    rw [hbij, card_cycWordSphereFinset_eq_crCount (Fin 2) (by decide) 1, Fintype.card_fin,
      crCount_one (by decide)]
  have hp : smallCancProb (Fin 2) (1 / 6) 0 1 1 = 4 / 5 := by
    rw [smallCancProb_def, hsc, hpres]
    norm_num
  have hrhs : 1 - (1 : ℝ) *
      ((nc1BallCount (Fin 2) (1 / 6) 0 1 : ℝ) /
        (crRange (Fintype.card (Fin 2)) 0 1 : ℝ)) -
      ((Nat.choose 1 2 : ℕ) : ℝ) *
        ((nc2Count (Fin 2) (1 / 6) 0 1 : ℝ) /
          (crRange (Fintype.card (Fin 2)) 0 1 : ℝ) ^ 2) = 1 := by
    rw [hnc1, hcr]
    norm_num
  refine ⟨hp, hrhs, ?_⟩
  rw [hp, hrhs]
  norm_num

end FailureSetsAndOverallBound

end Papers.arxiv_2002_07356
