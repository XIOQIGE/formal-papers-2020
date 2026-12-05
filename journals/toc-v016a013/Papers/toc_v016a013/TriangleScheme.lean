module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Garg, Mika Göös, Pritish Kamath,
   Dmitry Sokolov, "Monotone Circuit Lower Bounds from Resolution", toc-v016a013, DOI:
   https://doi.org/10.4086/toc.2020.v016a013. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v016a013.Defs
public import Papers.toc_v016a013.RectangleScheme
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Triangle Scheme, Column Cleanup, and Invariants (Sections 7.2–7.3)

This module formalizes:

* **Column Cleanup** (`columnCleanup`) and **Claim 7.3** (`claim_7_3_empty_or_heavy`,
  `claim_7_3_card`, `paper.md:361-383`): empty-or-heavy dichotomy `≥ 2^(mn - n²)` for all column
  fibers and error column size bound `|Y_err| ≤ (2 m)^(2 n) · 2^(mn - n²)`.
* **Triangle Scheme** (`RowPart`, `TriRect`, `triState`, `paper.md:337-353`).
* **Lemma 7.4** (`lemma_7_4`, `paper.md:386-399`): row partition sequence `X^r` satisfying
  invariants (P1)–(P5).

Lemma 7.5 (`lemma_7_5`) and Lemma 6.1 (`lemma_6_1`) are proved in
`Papers.«toc-v016a013».TriangleLemma`.
-/

public section

namespace Papers.toc_v016a013

open Finset Cslib.Communication.Lifting

/-! ### Triangle slices, row projections, and ordered half-splitting -/

/-- The combinatorial triangle `{(x, y) | aT x < bT y}` determined by row/column labels. -/
@[expose] def triSet {n m : ℕ} (aT : (Fin n → Fin m) → ℝ)
    (bT : (Fin n → Fin m → Bool) → ℝ) :
    Set ((Fin n → Fin m) × (Fin n → Fin m → Bool)) :=
  {p | aT p.1 < bT p.2}

/-- Row projection `X^{T ∩ (X × Y)} = {x ∈ X | ∃ y ∈ Y, aT x < bT y}` (`paper.md:332`). -/
noncomputable def rowProj {n m : ℕ} (aT : (Fin n → Fin m) → ℝ)
    (bT : (Fin n → Fin m → Bool) → ℝ)
    (X : Finset (Fin n → Fin m)) (Y : Finset (Fin n → Fin m → Bool)) :
    Finset (Fin n → Fin m) := by
  classical
  exact X.filter fun x => ∃ y ∈ Y, aT x < bT y

/-- `rowProj aT bT X Y ⊆ X`. -/
theorem rowProj_subset {n m : ℕ} (aT : (Fin n → Fin m) → ℝ)
    (bT : (Fin n → Fin m → Bool) → ℝ)
    (X : Finset (Fin n → Fin m)) (Y : Finset (Fin n → Fin m → Bool)) :
    rowProj aT bT X Y ⊆ X := by
  classical
  exact filter_subset _ _

/-- Membership characterization of `rowProj`. -/
theorem mem_rowProj {n m : ℕ} (aT : (Fin n → Fin m) → ℝ)
    (bT : (Fin n → Fin m → Bool) → ℝ)
    {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)}
    {x : Fin n → Fin m} :
    x ∈ rowProj aT bT X Y ↔ x ∈ X ∧ ∃ y ∈ Y, aT x < bT y := by
  classical
  simp [rowProj]

/-- Column slice `{y ∈ Y | aT x < bT y}` of triangle `T` at row `x`. -/
noncomputable def rowSlice {n m : ℕ} (aT : (Fin n → Fin m) → ℝ)
    (bT : (Fin n → Fin m → Bool) → ℝ)
    (Y : Finset (Fin n → Fin m → Bool)) (x : Fin n → Fin m) :
    Finset (Fin n → Fin m → Bool) := by
  classical
  exact Y.filter fun y => aT x < bT y

/-- `rowSlice aT bT Y x ⊆ Y`. -/
theorem rowSlice_subset {n m : ℕ} (aT : (Fin n → Fin m) → ℝ)
    (bT : (Fin n → Fin m → Bool) → ℝ)
    (Y : Finset (Fin n → Fin m → Bool)) (x : Fin n → Fin m) :
    rowSlice aT bT Y x ⊆ Y := by
  classical
  exact filter_subset _ _

/-- Membership characterization of `rowSlice`. -/
theorem mem_rowSlice {n m : ℕ} (aT : (Fin n → Fin m) → ℝ)
    (bT : (Fin n → Fin m → Bool) → ℝ)
    {Y : Finset (Fin n → Fin m → Bool)} {x : Fin n → Fin m} {y : Fin n → Fin m → Bool} :
    y ∈ rowSlice aT bT Y x ↔ y ∈ Y ∧ aT x < bT y := by
  classical
  simp [rowSlice]

/-- Any finite set `X` can be split into disjoint `Xtop` (`|Xtop| = s`) and `Xbot` such that
`f x ≤ f x'` for all `x ∈ Xtop` and `x' ∈ Xbot`. -/
theorem exists_ordered_split {α : Type*} [DecidableEq α] (f : α → ℝ) (X : Finset α)
    {s : ℕ} (hs : s ≤ X.card) :
    ∃ Xtop Xbot : Finset α,
      Disjoint Xtop Xbot ∧ Xtop ∪ Xbot = X ∧ Xtop.card = s ∧
      ∀ x ∈ Xtop, ∀ x' ∈ Xbot, f x ≤ f x' := by
  induction s with
  | zero =>
    exact ⟨∅, X, disjoint_empty_left X, empty_union X, card_empty,
      fun _ h => (notMem_empty _ h).elim⟩
  | succ s ih =>
    obtain ⟨Xtop, Xbot, hdisj, hunion, hcard, hord⟩ := ih (Nat.le_of_succ_le hs)
    have hbot_card : Xtop.card + Xbot.card = X.card := by
      rw [← card_union_of_disjoint hdisj, hunion]
    have hbot_ne : Xbot.Nonempty := card_pos.mp (by omega)
    obtain ⟨x₀, hx₀, hmin⟩ := Xbot.exists_min_image f hbot_ne
    have hx₀_not_top : x₀ ∉ Xtop := Finset.disjoint_right.mp hdisj hx₀
    refine ⟨insert x₀ Xtop, Xbot.erase x₀, ?_, ?_, ?_, ?_⟩
    · rw [disjoint_insert_left]
      exact ⟨notMem_erase x₀ Xbot, disjoint_of_subset_right (erase_subset x₀ Xbot) hdisj⟩
    · rw [← hunion]
      ext a
      simp only [mem_union, mem_insert, mem_erase]
      by_cases ha : a = x₀
      · subst ha; simp [hx₀]
      · simp [ha]
    · rw [card_insert_of_notMem hx₀_not_top, hcard]
    · intro x hx x' hx'
      have hx'bot : x' ∈ Xbot := mem_of_mem_erase hx'
      rcases mem_insert.mp hx with rfl | hxtop
      · exact hmin x' hx'bot
      · exact hord x hxtop x' hx'bot

/-- Split `X` into top half (`⌊|X|/2⌋` elements with smallest `aT`) and bottom half. -/
noncomputable def halfSplit {n m : ℕ} (aT : (Fin n → Fin m) → ℝ) (X : Finset (Fin n → Fin m)) :
    Finset (Fin n → Fin m) × Finset (Fin n → Fin m) :=
  let h := exists_ordered_split aT X (Nat.div_le_self X.card 2)
  (h.choose, h.choose_spec.choose)

theorem halfSplit_disjoint {n m : ℕ} (aT : (Fin n → Fin m) → ℝ) (X : Finset (Fin n → Fin m)) :
    Disjoint (halfSplit aT X).1 (halfSplit aT X).2 :=
  (exists_ordered_split aT X (Nat.div_le_self X.card 2)).choose_spec.choose_spec.1

theorem halfSplit_union {n m : ℕ} (aT : (Fin n → Fin m) → ℝ) (X : Finset (Fin n → Fin m)) :
    (halfSplit aT X).1 ∪ (halfSplit aT X).2 = X :=
  (exists_ordered_split aT X (Nat.div_le_self X.card 2)).choose_spec.choose_spec.2.1

theorem halfSplit_fst_card {n m : ℕ} (aT : (Fin n → Fin m) → ℝ) (X : Finset (Fin n → Fin m)) :
    (halfSplit aT X).1.card = X.card / 2 :=
  (exists_ordered_split aT X (Nat.div_le_self X.card 2)).choose_spec.choose_spec.2.2.1

theorem halfSplit_snd_card {n m : ℕ} (aT : (Fin n → Fin m) → ℝ) (X : Finset (Fin n → Fin m)) :
    (halfSplit aT X).2.card = X.card - X.card / 2 := by
  have hsum : (halfSplit aT X).1.card + (halfSplit aT X).2.card = X.card := by
    rw [← card_union_of_disjoint (halfSplit_disjoint aT X), halfSplit_union]
  rw [halfSplit_fst_card] at hsum
  omega

theorem halfSplit_le {n m : ℕ} (aT : (Fin n → Fin m) → ℝ) (X : Finset (Fin n → Fin m))
    {x x' : Fin n → Fin m} (hx : x ∈ (halfSplit aT X).1) (hx' : x' ∈ (halfSplit aT X).2) :
    aT x ≤ aT x' :=
  (exists_ordered_split aT X (Nat.div_le_self X.card 2)).choose_spec.choose_spec.2.2.2 x hx x' hx'

/-- If fewer than half the rows of `X` hit `T` in `Y`, then every row hitting `T` lies in the top
half `(halfSplit aT X).1` (for all cardinalities `|X|`, even or odd; `paper.md:350`). -/
theorem rowProj_subset_halfSplit_fst {n m : ℕ} (aT : (Fin n → Fin m) → ℝ)
    (bT : (Fin n → Fin m → Bool) → ℝ)
    (X : Finset (Fin n → Fin m)) (Y : Finset (Fin n → Fin m → Bool))
    (hlt : 2 * (rowProj aT bT X Y).card < X.card) :
    rowProj aT bT X Y ⊆ (halfSplit aT X).1 := by
  classical
  intro x' hx'
  by_contra hnot
  have hx'X : x' ∈ X := (mem_filter.mp hx').1
  have hx'bot : x' ∈ (halfSplit aT X).2 := by
    rw [← halfSplit_union aT X, mem_union] at hx'X
    exact hx'X.resolve_left hnot
  obtain ⟨y, hyY, hlt_xy⟩ := (mem_filter.mp hx').2
  have hsub : insert x' (halfSplit aT X).1 ⊆ rowProj aT bT X Y := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hxtop
    · exact hx'
    · have hxX : x ∈ X := by
        rw [← halfSplit_union aT X, mem_union]; exact .inl hxtop
      exact mem_filter.mpr ⟨hxX, y, hyY, (halfSplit_le aT X hxtop hx'bot).trans_lt hlt_xy⟩
  have hcard : (halfSplit aT X).1.card + 1 ≤ (rowProj aT bT X Y).card := by
    rw [← card_insert_of_notMem hnot]
    exact card_le_card hsub
  rw [halfSplit_fst_card] at hcard
  omega

/-! ### Section 7.2–7.3: Column Cleanup and Claim 7.3 -/

/-- Auxiliary builder for Column Cleanup (`paper.md:361-372`, Claim 7.3 `paper.md:378-383`). -/
private theorem exists_columnCleanup {n m : ℕ} (aT : (Fin n → Fin m) → ℝ)
    (bT : (Fin n → Fin m → Bool) → ℝ) :
    ∃ Yerr : Finset (Fin n → Fin m → Bool),
      (∀ (I : Finset (Fin n)) (α : Fin n → Fin m) (γ : I → Bool) (x : Fin n → Fin m),
        let S := rowSlice aT bT (colFiber univ I α γ \ Yerr) x
        S = ∅ ∨ (2 : ℝ) ^ (m * n) ≤ (2 : ℝ) ^ (n ^ 2) * (S.card : ℝ)) ∧
      (Yerr.card : ℝ) * (2 : ℝ) ^ (n ^ 2) ≤
        (2 * (m : ℝ)) ^ (2 * n) * (2 : ℝ) ^ (m * n) := by
  classical
  let Key := Finset (Fin n) × (Fin n → Fin m) × (Fin n → Bool) × (Fin n → Fin m)
  let sliceOf (κ : Key) : Finset (Fin n → Fin m → Bool) :=
    univ.filter fun y => (∀ i ∈ κ.1, y i (κ.2.1 i) = κ.2.2.1 i) ∧ aT κ.2.2.2 < bT y
  let thresh : ℝ := (2 : ℝ) ^ (m * n) / (2 : ℝ) ^ (n ^ 2)
  have hthresh_pos : 0 < thresh := by positivity
  -- Strong induction on the number of unused keys `|(univ : Finset Key) \ used|`.
  have hloop : ∀ (rem : ℕ) (used : Finset Key) (Yerr : Finset (Fin n → Fin m → Bool)),
      (univ \ used).card = rem →
      (∀ κ ∈ used, sliceOf κ ⊆ Yerr) →
      (Yerr.card : ℝ) ≤ (used.card : ℝ) * thresh →
      ∃ Yerr' : Finset (Fin n → Fin m → Bool),
        (∀ κ : Key, (sliceOf κ \ Yerr') = ∅ ∨ thresh ≤ ((sliceOf κ \ Yerr').card : ℝ)) ∧
        (Yerr'.card : ℝ) ≤ (Fintype.card Key : ℝ) * thresh := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | _ rem ih =>
      intro used Yerr hrem hused hcard
      by_cases hlight : ∃ κ : Key,
          (sliceOf κ \ Yerr).Nonempty ∧ ((sliceOf κ \ Yerr).card : ℝ) < thresh
      · obtain ⟨κ, hκne, hκlt⟩ := hlight
        have hκ_not : κ ∉ used := fun h => by
          have hsub := hused κ h
          have hemp : sliceOf κ \ Yerr = ∅ := sdiff_eq_empty_iff_subset.mpr hsub
          rw [hemp] at hκne
          exact hκne.ne_empty rfl
        let used' := insert κ used
        let Yerr' := Yerr ∪ sliceOf κ
        have hrem' : (univ \ used').card < rem := by
          rw [← hrem]
          refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨sdiff_subset_sdiff subset_rfl (subset_insert _ _), ?_⟩)
          intro heq
          have hmem : κ ∈ univ \ used := mem_sdiff.mpr ⟨mem_univ _, hκ_not⟩
          rw [← heq, mem_sdiff] at hmem
          exact hmem.2 (mem_insert_self _ _)
        have hused' : ∀ κ' ∈ used', sliceOf κ' ⊆ Yerr' := by
          intro κ' hκ'
          rcases mem_insert.mp hκ' with rfl | hκ'u
          · exact subset_union_right
          · exact (hused κ' hκ'u).trans subset_union_left
        have hcard' : (Yerr'.card : ℝ) ≤ (used'.card : ℝ) * thresh := by
          have hunion_eq : Yerr' = Yerr ∪ (sliceOf κ \ Yerr) := by
            ext y; simp [Yerr']
          have hdisj : Disjoint Yerr (sliceOf κ \ Yerr) := disjoint_sdiff
          have hadd : (Yerr'.card : ℝ) = (Yerr.card : ℝ) + ((sliceOf κ \ Yerr).card : ℝ) := by
            rw [hunion_eq, card_union_of_disjoint hdisj, Nat.cast_add]
          have hu_card : (used'.card : ℝ) = (used.card : ℝ) + 1 := by
            rw [card_insert_of_notMem hκ_not, Nat.cast_add, Nat.cast_one]
          rw [hadd, hu_card]
          linarith
        exact ih _ hrem' used' Yerr' rfl hused' hcard'
      · push Not at hlight
        refine ⟨Yerr, fun κ => ?_, ?_⟩
        · by_cases hne : (sliceOf κ \ Yerr).Nonempty
          · exact .inr (hlight κ hne)
          · exact .inl (not_nonempty_iff_eq_empty.mp hne)
        · have hule : (used.card : ℝ) ≤ Fintype.card Key := by
            exact_mod_cast card_le_univ used
          exact hcard.trans (mul_le_mul_of_nonneg_right hule hthresh_pos.le)
  obtain ⟨Yerr, hdich, hYcard⟩ := hloop (univ : Finset Key).card ∅ ∅ (by simp) (by simp) (by simp)
  have hKey_card : (Fintype.card Key : ℝ) = (2 * (m : ℝ)) ^ (2 * n) := by
    have hnat : Fintype.card Key = (2 * m) ^ (2 * n) := by
      simp only [Key, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool]
      calc 2 ^ n * (m ^ n * (2 ^ n * m ^ n))
          = (2 ^ n * 2 ^ n) * (m ^ n * m ^ n) := by ring
        _ = 2 ^ (n + n) * m ^ (n + n) := by rw [← pow_add, ← pow_add]
        _ = (2 * m) ^ (2 * n) := by rw [← mul_pow, show n + n = 2 * n by omega]
    exact_mod_cast hnat
  refine ⟨Yerr, ?_, ?_⟩
  · intro I α γ x
    let γfull : Fin n → Bool := fun i => if hi : i ∈ I then γ ⟨i, hi⟩ else false
    let κ : Key := (I, α, γfull, x)
    have hSeq : rowSlice aT bT (colFiber univ I α γ \ Yerr) x = sliceOf κ \ Yerr := by
      ext y
      simp only [rowSlice, mem_colFiber_iff, sliceOf, κ, γfull, mem_filter, mem_sdiff, mem_univ,
        true_and, Subtype.forall]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨fun i hi => by simpa [hi] using h1 i hi, h3⟩, h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩
        refine ⟨⟨fun i hi => by simpa [hi] using h1 i hi, h2⟩, h3⟩
    rw [hSeq]
    rcases hdich κ with hemp | hge
    · exact .inl hemp
    · right
      dsimp only [thresh] at hge
      rw [div_le_iff₀ (by positivity)] at hge
      linarith
  · rw [hKey_card] at hYcard
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (n ^ 2) := by positivity
    calc (Yerr.card : ℝ) * (2 : ℝ) ^ (n ^ 2)
        ≤ ((2 * (m : ℝ)) ^ (2 * n) * thresh) * (2 : ℝ) ^ (n ^ 2) := by gcongr
      _ = (2 * (m : ℝ)) ^ (2 * n) * (2 : ℝ) ^ (m * n) := by
          simp only [thresh]; field_simp [hpos.ne']

/-- Error column set `Y_err` computed by Column Cleanup on triangle `(aT, bT)` (`paper.md:361`). -/
noncomputable def columnCleanup {n m : ℕ} (aT : (Fin n → Fin m) → ℝ)
    (bT : (Fin n → Fin m → Bool) → ℝ) : Finset (Fin n → Fin m → Bool) :=
  (exists_columnCleanup aT bT).choose

/-- **Claim 7.3 (Empty-or-heavy)** (`paper.md:380`): for every `(I, α, γ)` and `x`, the row slice
`T ∩ ({x} × (Y_{I, α, γ} \ Y_err))` is either empty or has size at least `2^(mn - n²)`. -/
theorem claim_7_3_empty_or_heavy {n m : ℕ} (aT : (Fin n → Fin m) → ℝ)
    (bT : (Fin n → Fin m → Bool) → ℝ) (I : Finset (Fin n)) (α : Fin n → Fin m) (γ : I → Bool)
    (x : Fin n → Fin m) :
    let S := rowSlice aT bT (colFiber univ I α γ \ columnCleanup aT bT) x
    S = ∅ ∨ (2 : ℝ) ^ (m * n) ≤ (2 : ℝ) ^ (n ^ 2) * (S.card : ℝ) :=
  (exists_columnCleanup aT bT).choose_spec.1 I α γ x

/-- **Claim 7.3 (Size bound)** (`paper.md:381`): `|Y_err| ≤ (2 m)^(2 n) · 2^(mn - n²)`. -/
theorem claim_7_3_card {n m : ℕ} (aT : (Fin n → Fin m) → ℝ)
    (bT : (Fin n → Fin m → Bool) → ℝ) :
    ((columnCleanup aT bT).card : ℝ) * (2 : ℝ) ^ (n ^ 2) ≤
      (2 * (m : ℝ)) ^ (2 * n) * (2 : ℝ) ^ (m * n) :=
  (exists_columnCleanup aT bT).choose_spec.2

/-! ### Triangle Scheme state and round transition (`paper.md:337-353`, `386-399`) -/

/-- A row part `X^i ∈ X^r` labeled by `(I_i, α_i)` (`paper.md:388`). -/
structure RowPart (n m : ℕ) where
  /-- Subset of rows `X^i ⊆ [m]^n`. -/
  rows : Finset (Fin n → Fin m)
  /-- Fixed coordinates `I_i ⊆ [n]`. -/
  fixed : Finset (Fin n)
  /-- Pointer values `α_i` fixed on `I_i`. -/
  ptr : Fin n → Fin m

/-- A rectangle tracked by Triangle Scheme, carrying its fixed coordinates `I`, pointers `α`, and
gadget outputs `γ` (`paper.md:344-352`, `374`). -/
structure TriRect (n m : ℕ) where
  /-- Row set `X^R`. -/
  row : Finset (Fin n → Fin m)
  /-- Column set `Y^R = Y_{I, α, γ} \ Y_err`. -/
  col : Finset (Fin n → Fin m → Bool)
  /-- Fixed coordinates `I = [n] \ J_R`. -/
  fixed : Finset (Fin n)
  /-- Pointer values `α` on `I`. -/
  ptr : Fin n → Fin m
  /-- Gadget output values `γ` on `I`. -/
  val : Fin n → Bool

/-- Partial assignment `ρ` associated with a `TriRect`: fixes `R.fixed` to `R.val`. -/
@[expose] def TriRect.assign {n m : ℕ} (R : TriRect n m) : PartialAssign n :=
  fun i => if i ∈ R.fixed then some (R.val i) else none

/-- Characterization of fixed coordinate values of `R.assign`. -/
theorem TriRect.assign_eq_some_iff {n m : ℕ} (R : TriRect n m) (i : Fin n) (b : Bool) :
    R.assign i = some b ↔ i ∈ R.fixed ∧ R.val i = b := by
  by_cases hi : i ∈ R.fixed <;> simp [TriRect.assign, hi]

@[simp] theorem TriRect.fix_assign {n m : ℕ} (R : TriRect n m) : R.assign.fix = R.fixed := by
  ext i
  by_cases hi : i ∈ R.fixed <;> simp [TriRect.assign, hi]

@[simp] theorem TriRect.free_assign {n m : ℕ} (R : TriRect n m) : R.assign.free = R.fixedᶜ := by
  rw [← PartialAssign.compl_fix, TriRect.fix_assign]

@[simp] theorem TriRect.width_assign {n m : ℕ} (R : TriRect n m) :
    R.assign.width = R.fixed.card := by
  rw [PartialAssign.width_eq_card_fix, TriRect.fix_assign]

/-- Complete state of Triangle Scheme after `r` rounds: row partition `X^r`, alive rectangles
`R_alive^r`, and finalized rectangles `R_final^r`. -/
structure TriState (n m : ℕ) where
  /-- Current row partition `X^r` of `[m]^n`. -/
  rowParts : List (RowPart n m)
  /-- Current pool of alive rectangles `R_alive^r`. -/
  alive : List (TriRect n m)
  /-- Accumulated pool of final rectangles `R_final^r`. -/
  final : List (TriRect n m)

/-- Refine one row part `p` via Round 1 of Rectangle Scheme + half-split (`paper.md:397`). -/
@[expose] noncomputable def refineRowPart {n m : ℕ} (hm : 1 ≤ m) (aT : (Fin n → Fin m) → ℝ)
    (p : RowPart n m) : List (RowPart n m) :=
  (rectSchemeRound1 hm p.fixedᶜ p.rows).flatMap fun q =>
    let I' := p.fixed ∪ q.I
    let α' : Fin n → Fin m := fun i => if i ∈ q.I then q.α i else p.ptr i
    if q.P.card ≤ 1 then [⟨q.P, I', α'⟩]
    else
      let sp := halfSplit aT q.P
      [⟨sp.1, I', α'⟩, ⟨sp.2, I', α'⟩]

/-- Sum of a real-valued function mapped over `refineRowPart hm aT p`. -/
theorem sum_map_refineRowPart {n m : ℕ} (hm : 1 ≤ m) (aT : (Fin n → Fin m) → ℝ)
    (p : RowPart n m) (f : RowPart n m → ℝ) :
    ((refineRowPart hm aT p).map f).sum =
      ((rectSchemeRound1 hm p.fixedᶜ p.rows).map fun q =>
        ((let I' := p.fixed ∪ q.I
          let α' : Fin n → Fin m := fun i => if i ∈ q.I then q.α i else p.ptr i
          if q.P.card ≤ 1 then [⟨q.P, I', α'⟩]
          else
            let sp := halfSplit aT q.P
            [⟨sp.1, I', α'⟩, ⟨sp.2, I', α'⟩]).map f).sum).sum := by
  have hsum_flatMap : ∀ {α : Type} (M : List α) (g : α → List ℝ),
      (M.flatMap g).sum = (M.map fun a => (g a).sum).sum := by
    intro α M g
    induction M with
    | nil => simp
    | cons a M ih => simp [List.flatMap_cons, List.sum_append, ih]
  rw [refineRowPart, List.map_flatMap]
  exact hsum_flatMap _ _

/-- Advance Triangle Scheme by one round (`paper.md:344-351`, `397`). -/
noncomputable def triStep {n m : ℕ} (hm : 1 ≤ m) (aT : (Fin n → Fin m) → ℝ)
    (bT : (Fin n → Fin m → Bool) → ℝ) (st : TriState n m) : TriState n m := by
  classical
  let nextRowParts : List (RowPart n m) :=
    st.rowParts.flatMap fun p =>
      if ∃ R ∈ st.alive, R.row = p.rows then refineRowPart hm aT p else [p]
  let spawned : List (TriRect n m × Bool) :=
    st.alive.flatMap fun R =>
      (rectSchemeRound1 hm R.fixedᶜ R.row).flatMap fun q =>
        ((univ : Finset (q.I → Bool)).toList).filterMap fun γnew =>
          let Y' := colFiber R.col q.I q.α γnew
          if Y'.Nonempty then
            let I' := R.fixed ∪ q.I
            let α' : Fin n → Fin m := fun i => if i ∈ q.I then q.α i else R.ptr i
            let γ' : Fin n → Bool := fun i =>
              if hi : i ∈ q.I then γnew ⟨i, hi⟩ else R.val i
            if q.P.card ≤ 2 * (rowProj aT bT q.P Y').card then
              some ((⟨q.P, Y', I', α', γ'⟩ : TriRect n m), true)
            else if 2 ≤ q.P.card ∧ (rowProj aT bT q.P Y').Nonempty then
              some ((⟨(halfSplit aT q.P).1, Y', I', α', γ'⟩ : TriRect n m), false)
            else none
          else none
  let newFinal := spawned.filterMap fun p => if p.2 then some p.1 else none
  let nextAlive := spawned.filterMap fun p => if !p.2 then some p.1 else none
  exact ⟨nextRowParts, nextAlive, newFinal ++ st.final⟩

/-- Next-round row parts produced by `triStep`. -/
theorem triStep_rowParts {n m : ℕ} (hm : 1 ≤ m) (aT : (Fin n → Fin m) → ℝ)
    (bT : (Fin n → Fin m → Bool) → ℝ) (st : TriState n m) :
    (triStep hm aT bT st).rowParts =
      st.rowParts.flatMap fun p =>
        by classical exact if ∃ R ∈ st.alive, R.row =
          p.rows then refineRowPart hm aT p else [p] := by
  unfold triStep
  dsimp only

/-- Once `st.alive = []`, `triStep` leaves `rowParts` unchanged and `alive = []`. -/
theorem triStep_of_alive_nil {n m : ℕ} (hm : 1 ≤ m) (aT : (Fin n → Fin m) → ℝ)
    (bT : (Fin n → Fin m → Bool) → ℝ) {st : TriState n m} (h : st.alive = []) :
    (triStep hm aT bT st).rowParts = st.rowParts ∧ (triStep hm aT bT st).alive = [] := by
  classical
  simp only [triStep, h, List.not_mem_nil, false_and, exists_false, ↓reduceIte,
    List.flatMap_nil, List.filterMap_nil]
  refine ⟨?_, trivial⟩
  induction st.rowParts with
  | nil => rfl
  | cons a L ih => simp [ih]

/-- State of Triangle Scheme after `r` rounds (`paper.md:342-352`). -/
@[expose] noncomputable def triState {n m : ℕ} (hm : 1 ≤ m) (aT : (Fin n → Fin m) → ℝ)
    (bT : (Fin n → Fin m → Bool) → ℝ) : ℕ → TriState n m
  | 0 =>
    let Yclean := univ \ columnCleanup aT bT
    let initRow : RowPart n m := ⟨univ, ∅, fun _ => ⟨0, hm⟩⟩
    let initAlive : List (TriRect n m) :=
      if Yclean.Nonempty then [⟨univ, Yclean, ∅, fun _ => ⟨0, hm⟩, fun _ => false⟩] else []
    ⟨[initRow], initAlive, []⟩
  | r + 1 => triStep hm aT bT (triState hm aT bT r)

/-- Initial row partition at round `0` of Triangle Scheme. -/
theorem triState_zero_rowParts {n m : ℕ} (hm : 1 ≤ m) (aT : (Fin n → Fin m) → ℝ)
    (bT : (Fin n → Fin m → Bool) → ℝ) :
    (triState hm aT bT 0).rowParts = [⟨univ, ∅, fun _ => ⟨0, hm⟩⟩] :=
  rfl

/-- One-round step equation for `triState`. -/
theorem triState_succ {n m : ℕ} (hm : 1 ≤ m) (aT : (Fin n → Fin m) → ℝ)
    (bT : (Fin n → Fin m → Bool) → ℝ) (r : ℕ) :
    triState hm aT bT (r + 1) = triStep hm aT bT (triState hm aT bT r) :=
  rfl

/-- Union of rows of all alive rectangles at round `r`. -/
@[expose] noncomputable def aliveRows {n m : ℕ} (st : TriState n m) : Finset (Fin n → Fin m) :=
  st.alive.foldr (fun R acc => R.row ∪ acc) ∅

/-- Membership in a `List.foldr` union of finite sets. -/
theorem mem_foldr_union {α β : Type*} [DecidableEq β] (f : α → Finset β)
    (L : List α) (x : β) :
    x ∈ L.foldr (fun a acc => f a ∪ acc) ∅ ↔ ∃ a ∈ L, x ∈ f a := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

/-! ### Invariants of Triangle Scheme (Lemma 7.4) -/

/-- Full invariant bundle maintained by `triState hm aT bT r` across all rounds `r`. -/
structure TriInv {n m : ℕ} (aT : (Fin n → Fin m) → ℝ) (bT : (Fin n → Fin m → Bool) → ℝ)
    (st : TriState n m) : Prop where
  /-- Every row part in `X^r` is nonempty. -/
  rowPart_nonempty : ∀ p ∈ st.rowParts, p.rows.Nonempty
  /-- Row parts in `X^r` are pairwise disjoint. -/
  rowPart_pairwise : st.rowParts.Pairwise (fun p₁ p₂ => Disjoint p₁.rows p₂.rows)
  /-- Row parts in `X^r` cover `[m]^n`. -/
  rowPart_cover : ∀ x : Fin n → Fin m, ∃ p ∈ st.rowParts, x ∈ p.rows
  /-- (P2): each `p ∈ X^r` is fixed to `p.ptr` on `p.fixed`. -/
  rowPart_fixed : ∀ p ∈ st.rowParts, ∀ x ∈ p.rows, ∀ i ∈ p.fixed, x i = p.ptr i
  /-- (P1) with label consistency: every `R ∈ alive` matches a unique `p ∈ X^r` with the same
  rows, fixed coordinates, and pointer values on `fixed`. -/
  alive_mem_rowParts : ∀ R ∈ st.alive,
    ∃ p ∈ st.rowParts, R.row = p.rows ∧ R.fixed = p.fixed ∧ ∀ i ∈ p.fixed, R.ptr i = p.ptr i
  /-- Every `R ∈ alive` has `R.col = Y_{I, α, γ} \ Y_err` nonempty. -/
  alive_col_eq : ∀ R ∈ st.alive,
    R.col.Nonempty ∧
    R.col = colFiber univ R.fixed R.ptr (fun i => R.val i.1) \ columnCleanup aT bT
  /-- Every `R ∈ final` has `R.row` nonempty, fixed on `R.fixed`, `0.95`-dense on `R.fixedᶜ`,
  `R.col = Y_{I, α, γ} \ Y_err` nonempty, and `|X^{T ∩ R}| ≥ |X^R| / 2`. -/
  final_props : ∀ R ∈ st.final,
    R.row.Nonempty ∧
    (∀ x ∈ R.row, ∀ i ∈ R.fixed, x i = R.ptr i) ∧
    IsDeltaDense (19 / 20 : ℝ) R.fixedᶜ R.row ∧
    R.col.Nonempty ∧
    R.col = colFiber univ R.fixed R.ptr (fun i => R.val i.1) \ columnCleanup aT bT ∧
    R.row.card ≤ 2 * (rowProj aT bT R.row R.col).card
  /-- (P4) at round `r`: every `R ∈ final` is a union of parts of `X^r` whose fixed sets contain
  `R.fixed`. -/
  final_union_rowParts : ∀ R ∈ st.final, ∀ p ∈ st.rowParts,
    (p.rows ∩ R.row).Nonempty → p.rows ⊆ R.row ∧ R.fixed ⊆ p.fixed
  /-- All rectangles in `alive ++ final` are pairwise disjoint. -/
  rects_pairwise : (st.alive ++ st.final).Pairwise
    (fun R₁ R₂ => Disjoint (R₁.row ×ˢ R₁.col) (R₂.row ×ˢ R₂.col))
  /-- Every `(x, y) ∈ T` with `y ∉ Y_err` is covered by `alive ++ final`. -/
  rects_cover_tri : ∀ x y, aT x < bT y → y ∉ columnCleanup aT bT →
    ∃ R ∈ st.alive ++ st.final, x ∈ R.row ∧ y ∈ R.col

private theorem pairwise_flatMap {α β : Type*} {R : β → β → Prop} {L : List α} {f : α → List β}
    (hinner : ∀ a ∈ L, (f a).Pairwise R)
    (hcross : L.Pairwise fun a₁ a₂ => ∀ b₁ ∈ f a₁, ∀ b₂ ∈ f a₂, R b₁ b₂) :
    (L.flatMap f).Pairwise R := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.pairwise_append]
    rw [List.pairwise_cons] at hcross
    refine ⟨hinner a List.mem_cons_self, ih (fun b hb => hinner b (List.mem_cons_of_mem _ hb))
      hcross.2, fun b₁ hb₁ b₂ hb₂ => ?_⟩
    obtain ⟨a₂, ha₂, hb₂'⟩ := List.mem_flatMap.mp hb₂
    exact hcross.1 a₂ ha₂ b₁ hb₁ b₂ hb₂'

private theorem pairwise_filterMap {α β : Type*} {R : β → β → Prop} {L : List α}
    {f : α → Option β}
    (h : L.Pairwise fun a₁ a₂ => ∀ b₁ b₂, f a₁ = some b₁ → f a₂ = some b₂ → R b₁ b₂) :
    (L.filterMap f).Pairwise R := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.pairwise_cons] at h
    cases hfa : f a with
    | none =>
      simp only [List.filterMap_cons_none hfa]
      exact ih h.2
    | some b =>
      simp only [List.filterMap_cons_some hfa, List.pairwise_cons]
      refine ⟨fun b' hb' => ?_, ih h.2⟩
      obtain ⟨a', ha', hfa'⟩ := List.mem_filterMap.mp hb'
      exact h.1 a' ha' b b' hfa hfa'

/-- Helper: `colFiber` accumulates fixed constraints along disjoint `q.I ⊆ Iᶜ`. -/
private theorem colFiber_accum {n m : ℕ} (Yerr : Finset (Fin n → Fin m → Bool))
    (I : Finset (Fin n)) (α : Fin n → Fin m) (γ : Fin n → Bool)
    (qI : Finset (Fin n)) (hqI : qI ⊆ Iᶜ) (qα : Fin n → Fin m) (γnew : qI → Bool) :
    colFiber (colFiber univ I α (fun i => γ i.1) \ Yerr) qI qα γnew =
      colFiber univ (I ∪ qI) (fun i => if i ∈ qI then qα i else α i)
        (fun i => if hi : i.1 ∈ qI then γnew ⟨i.1, hi⟩ else γ i.1) \ Yerr := by
  ext y
  simp only [mem_colFiber_iff, mem_sdiff, mem_univ, true_and, Subtype.forall, mem_union]
  constructor
  · rintro ⟨⟨h1, hyerr⟩, h2⟩
    refine ⟨fun i hi => ?_, hyerr⟩
    by_cases hiq : i ∈ qI
    · simpa [hiq] using h2 i hiq
    · have hiI : i ∈ I := hi.resolve_right hiq
      simpa [hiq] using h1 i hiI
  · rintro ⟨h1, hyerr⟩
    refine ⟨⟨fun i hiI => ?_, hyerr⟩, fun i hiq => ?_⟩
    · have hnotq : i ∉ qI := fun h => (mem_compl.mp (hqI h)) hiI
      simpa [hnotq] using h1 i (.inl hiI)
    · simpa [hiq] using h1 i (.inr hiq)

/-- One step of `triStep` preserves `TriInv`, refines `rowParts` respecting labels (P3), leaves
inactive parts unchanged, and halves `aliveRows`. -/
theorem triStep_inv {n m : ℕ} (hm : 1 ≤ m) (aT : (Fin n → Fin m) → ℝ)
    (bT : (Fin n → Fin m → Bool) → ℝ) {st : TriState n m} (h : TriInv aT bT st) :
    TriInv aT bT (triStep hm aT bT st) ∧
    (∀ p' ∈ (triStep hm aT bT st).rowParts, ∃ p ∈ st.rowParts,
      p'.rows ⊆ p.rows ∧ p.fixed ⊆ p'.fixed ∧ ∀ i ∈ p.fixed, p'.ptr i = p.ptr i) ∧
    (∀ p ∈ st.rowParts, Disjoint p.rows (aliveRows st) → p ∈ (triStep hm aT bT st).rowParts) ∧
    aliveRows (triStep hm aT bT st) ⊆ aliveRows st ∧
    2 * (aliveRows (triStep hm aT bT st)).card ≤ (aliveRows st).card := by
  classical
  -- Unfold `triStep` pieces cleanly.
  let nextRP := (triStep hm aT bT st).rowParts
  let nextAl := (triStep hm aT bT st).alive
  let nextFin := (triStep hm aT bT st).final
  -- Properties of `refineRowPart hm aT p` for any `p ∈ st.rowParts`.
  have href_props (p : RowPart n m) (hp : p ∈ st.rowParts) :
      (∀ p' ∈ refineRowPart hm aT p, p'.rows.Nonempty) ∧
      (refineRowPart hm aT p).Pairwise (fun p₁ p₂ => Disjoint p₁.rows p₂.rows) ∧
      (∀ p' ∈ refineRowPart hm aT p, p'.rows ⊆ p.rows ∧ p.fixed ⊆ p'.fixed ∧
        (∀ i ∈ p.fixed, p'.ptr i = p.ptr i) ∧
        (∀ x ∈ p'.rows, ∀ i ∈ p'.fixed, x i = p'.ptr i)) ∧
      (∀ x ∈ p.rows, ∃ p' ∈ refineRowPart hm aT p, x ∈ p'.rows) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p' hp'
      simp only [refineRowPart, List.mem_flatMap] at hp'
      obtain ⟨q, hq, hp'q⟩ := hp'
      have hqne := rectSchemeRound1_nonempty hm p.fixedᶜ p.rows hq
      split_ifs at hp'q with hle1
      · simp only [List.mem_singleton] at hp'q; subst hp'q; exact hqne
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'q
        rcases hp'q with rfl | rfl
        · exact card_pos.mp (by rw [halfSplit_fst_card]; omega)
        · exact card_pos.mp (by rw [halfSplit_snd_card]; omega)
    · refine pairwise_flatMap (fun q _ => ?_) ?_
      · split_ifs with hle1
        · simp
        · simp [halfSplit_disjoint]
      · refine (rectSchemeRound1_pairwise hm p.fixedᶜ p.rows).imp ?_
        intro q₁ q₂ hdisj p₁ hp₁ p₂ hp₂
        have hsub (q : Piece n m) (p' : RowPart n m)
            (hp' : p' ∈
              (let α' : Fin n → Fin m := fun i => if i ∈ q.I then q.α i else p.ptr i
               if q.P.card ≤ 1 then [⟨q.P, p.fixed ∪ q.I, α'⟩]
               else [⟨(halfSplit aT q.P).1, p.fixed ∪ q.I, α'⟩,
                 ⟨(halfSplit aT q.P).2, p.fixed ∪ q.I, α'⟩])) : p'.rows ⊆ q.P := by
          split_ifs at hp' with h1
          · simp only [List.mem_singleton] at hp'; subst hp'; exact subset_rfl
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
            rcases hp' with rfl | rfl
            · calc (halfSplit aT q.P).1 ⊆ (halfSplit aT q.P).1 ∪ (halfSplit aT q.P).2 :=
                    subset_union_left
                _ = q.P := halfSplit_union aT q.P
            · calc (halfSplit aT q.P).2 ⊆ (halfSplit aT q.P).1 ∪ (halfSplit aT q.P).2 :=
                    subset_union_right
                _ = q.P := halfSplit_union aT q.P
        exact Disjoint.mono (hsub q₁ p₁ hp₁) (hsub q₂ p₂ hp₂) hdisj
    · intro p' hp'
      simp only [refineRowPart, List.mem_flatMap] at hp'
      obtain ⟨q, hq, hp'q⟩ := hp'
      have hqsub := rectSchemeRound1_subset hm p.fixedᶜ p.rows hq
      have hqI := rectSchemeRound1_I_subset hm p.fixedᶜ p.rows hq
      have hsub_q : p'.rows ⊆ q.P ∧ p'.fixed = p.fixed ∪ q.I ∧
          p'.ptr = (fun i => if i ∈ q.I then q.α i else p.ptr i) := by
        split_ifs at hp'q with h1
        · simp only [List.mem_singleton] at hp'q; subst hp'q; exact ⟨subset_rfl, rfl, rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'q
          rcases hp'q with rfl | rfl
          · exact ⟨(subset_union_left.trans_eq (halfSplit_union aT q.P)), rfl, rfl⟩
          · exact ⟨(subset_union_right.trans_eq (halfSplit_union aT q.P)), rfl, rfl⟩
      rcases hsub_q with ⟨hrows_q, hfix_eq, hptr_eq⟩
      refine ⟨hrows_q.trans hqsub, hfix_eq ▸ subset_union_left, fun i hi => ?_, fun x hx i hi => ?_⟩
      · have hnotq : i ∉ q.I := fun h' => (mem_compl.mp (hqI h')) hi
        simp [hptr_eq, hnotq]
      · rw [hfix_eq, mem_union] at hi
        rw [hptr_eq]
        by_cases hiq : i ∈ q.I
        · simp only [hiq, ↓reduceIte]
          exact rectSchemeRound1_fixed hm p.fixedᶜ p.rows hq (hrows_q hx) hiq
        · simp only [hiq, ↓reduceIte]
          exact h.rowPart_fixed p hp x (hqsub (hrows_q hx)) i (hi.resolve_right hiq)
    · intro x hx
      obtain ⟨q, hq, hxq⟩ := rectSchemeRound1_cover hm p.fixedᶜ p.rows hx
      simp only [refineRowPart, List.mem_flatMap]
      let α' : Fin n → Fin m := fun i => if i ∈ q.I then q.α i else p.ptr i
      by_cases h1 : q.P.card ≤ 1
      · exact ⟨⟨q.P, p.fixed ∪ q.I, α'⟩, ⟨q, hq, by simp [h1, α']⟩, hxq⟩
      · rw [← halfSplit_union aT q.P, mem_union] at hxq
        rcases hxq with hx1 | hx2
        · exact ⟨⟨(halfSplit aT q.P).1, p.fixed ∪ q.I, α'⟩, ⟨q, hq, by simp [h1, α']⟩, hx1⟩
        · exact ⟨⟨(halfSplit aT q.P).2, p.fixed ∪ q.I, α'⟩, ⟨q, hq, by simp [h1, α']⟩, hx2⟩
  -- Unpack helper for elements of `nextRP`.
  have hnextRP_mem (p' : RowPart n m) (hp' : p' ∈ nextRP) :
      ∃ p ∈ st.rowParts, p'.rows ⊆ p.rows ∧ p.fixed ⊆ p'.fixed ∧
        (∀ i ∈ p.fixed, p'.ptr i = p.ptr i) ∧ p'.rows.Nonempty ∧
        (∀ x ∈ p'.rows, ∀ i ∈ p'.fixed, x i = p'.ptr i) := by
    simp only [nextRP, triStep, List.mem_flatMap] at hp'
    obtain ⟨p, hp, hp'p⟩ := hp'
    split_ifs at hp'p with hact
    · obtain ⟨h1, _, h3, _⟩ := href_props p hp
      obtain ⟨hsub, hfix, hptr, hvals⟩ := h3 p' hp'p
      exact ⟨p, hp, hsub, hfix, hptr, h1 p' hp'p, hvals⟩
    · simp only [List.mem_singleton] at hp'p
      subst hp'p
      exact ⟨p', hp, subset_rfl, subset_rfl, fun _ _ => rfl, h.rowPart_nonempty p' hp,
        h.rowPart_fixed p' hp⟩
  -- Helper: any `R ∈ st.alive` determines a unique active `p ∈ st.rowParts`.
  have halive_active (R : TriRect n m) (hR : R ∈ st.alive) :
      ∃ p ∈ st.rowParts, (∃ R' ∈ st.alive, R'.row = p.rows) ∧
        R.row = p.rows ∧ R.fixed = p.fixed ∧ ∀ i ∈ p.fixed, R.ptr i = p.ptr i := by
    obtain ⟨p, hp, hrow, hfix, hptr⟩ := h.alive_mem_rowParts R hR
    exact ⟨p, hp, ⟨R, hR, hrow⟩, hrow, hfix, hptr⟩
  -- Helper: characterization of `spawned`.
  have hspawn_props :
      (∀ R' ∈ nextAl, ∃ p ∈ nextRP, R'.row = p.rows ∧ R'.fixed = p.fixed ∧
        ∀ i ∈ p.fixed, R'.ptr i = p.ptr i) ∧
      (∀ R' ∈ nextAl, R'.col.Nonempty ∧
        R'.col = colFiber univ R'.fixed R'.ptr (fun i => R'.val i.1) \ columnCleanup aT bT) ∧
      (∀ R' ∈ nextFin,
        R'.row.Nonempty ∧
        (∀ x ∈ R'.row, ∀ i ∈ R'.fixed, x i = R'.ptr i) ∧
        IsDeltaDense (19 / 20 : ℝ) R'.fixedᶜ R'.row ∧
        R'.col.Nonempty ∧
        R'.col = colFiber univ R'.fixed R'.ptr (fun i => R'.val i.1) \ columnCleanup aT bT ∧
        R'.row.card ≤ 2 * (rowProj aT bT R'.row R'.col).card) ∧
      (∀ R' ∈ nextFin, ∀ p' ∈ nextRP, (p'.rows ∩ R'.row).Nonempty →
        p'.rows ⊆ R'.row ∧ R'.fixed ⊆ p'.fixed) := by
    -- Inspect an element produced by `spawned`.
    have hsp_mem (R' : TriRect n m) (flag : Bool)
        (hmem : (R', flag) ∈
          st.alive.flatMap fun R =>
            (rectSchemeRound1 hm R.fixedᶜ R.row).flatMap fun q =>
              ((univ : Finset (q.I → Bool)).toList).filterMap fun γnew =>
                let Y' := colFiber R.col q.I q.α γnew
                if Y'.Nonempty then
                  let I' := R.fixed ∪ q.I
                  let α' : Fin n → Fin m := fun i => if i ∈ q.I then q.α i else R.ptr i
                  let γ' : Fin n → Bool := fun i =>
                    if hi : i ∈ q.I then γnew ⟨i, hi⟩ else R.val i
                  if q.P.card ≤ 2 * (rowProj aT bT q.P Y').card then
                    some (⟨q.P, Y', I', α', γ'⟩, true)
                  else if 2 ≤ q.P.card ∧ (rowProj aT bT q.P Y').Nonempty then
                    some (⟨(halfSplit aT q.P).1, Y', I', α', γ'⟩, false)
                  else none
                else none) :
        ∃ R ∈ st.alive, ∃ q ∈ rectSchemeRound1 hm R.fixedᶜ R.row, ∃ γnew : q.I → Bool,
          let Y' := colFiber R.col q.I q.α γnew
          Y'.Nonempty ∧
          R'.col = Y' ∧
          R'.fixed = R.fixed ∪ q.I ∧
          R'.ptr = (fun i => if i ∈ q.I then q.α i else R.ptr i) ∧
          R'.val = (fun i => if hi : i ∈ q.I then γnew ⟨i, hi⟩ else R.val i) ∧
          ((flag = true ∧ R'.row = q.P ∧ q.P.card ≤ 2 * (rowProj aT bT q.P Y').card) ∨
           (flag = false ∧ R'.row = (halfSplit aT q.P).1 ∧ 2 ≤ q.P.card)) := by
      simp only [List.mem_flatMap, List.mem_filterMap, mem_toList, mem_univ, true_and] at hmem
      obtain ⟨R, hR, q, hq, γnew, hsome⟩ := hmem
      split_ifs at hsome with hYne hbig htop
      · simp only [Option.some.injEq, Prod.mk.injEq] at hsome
        rcases hsome with ⟨rfl, rfl⟩
        exact ⟨R, hR, q, hq, γnew, hYne, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, hbig⟩⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at hsome
        rcases hsome with ⟨rfl, rfl⟩
        exact ⟨R, hR, q, hq, γnew, hYne, rfl, rfl, rfl, rfl, .inr ⟨rfl, rfl, htop.1⟩⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro R' hR'
      simp only [nextAl, triStep, List.mem_filterMap] at hR'
      obtain ⟨⟨R1, flag⟩, hmem, hif⟩ := hR'
      cases flag
      · simp only [Bool.not_false, ↓reduceIte, Option.some.injEq] at hif
        subst hif
        obtain ⟨R, hR, q, hq, γnew, _, _, hfix_eq, hptr_eq, _, hbr⟩ := hsp_mem R1 false hmem
        rcases hbr with ⟨hc, _⟩ | ⟨_, hrow_eq, hcard2⟩
        · cases hc
        obtain ⟨p, hp, hact, hRrow, hRfix, hRptr⟩ := halive_active R hR
        have hq' : q ∈ rectSchemeRound1 hm p.fixedᶜ p.rows := by rwa [← hRrow, ← hRfix]
        have hnotle1 : ¬ q.P.card ≤ 1 := by omega
        let p' : RowPart n m := ⟨(halfSplit aT q.P).1, p.fixed ∪ q.I,
          fun i => if i ∈ q.I then q.α i else p.ptr i⟩
        refine ⟨p', ?_, ?_, ?_, ?_⟩
        · simp only [nextRP, triStep, List.mem_flatMap]
          refine ⟨p, hp, ?_⟩
          simp only [hact, ↓reduceIte, refineRowPart, List.mem_flatMap]
          exact ⟨q, hq', by simp [hnotle1, p']⟩
        · exact hrow_eq
        · rw [hfix_eq, hRfix]
        · intro i hi
          rw [hptr_eq]
          simp only [p', mem_union] at hi ⊢
          by_cases hiq : i ∈ q.I
          · simp [hiq]
          · simp only [hiq, ↓reduceIte]
            exact hRptr i (hi.resolve_right hiq)
      · simp at hif
    · intro R' hR'
      simp only [nextAl, triStep, List.mem_filterMap] at hR'
      obtain ⟨⟨R1, flag⟩, hmem, hif⟩ := hR'
      cases flag
      · simp only [Bool.not_false, ↓reduceIte, Option.some.injEq] at hif
        subst hif
        obtain ⟨R, hR, q, hq, γnew, hYne, hcol_eq, hfix_eq, hptr_eq, hval_eq, _⟩ :=
          hsp_mem R1 false hmem
        refine ⟨hcol_eq ▸ hYne, ?_⟩
        rw [hcol_eq, (h.alive_col_eq R hR).2, hfix_eq, hptr_eq, hval_eq]
        exact colFiber_accum _ R.fixed R.ptr R.val q.I
          (rectSchemeRound1_I_subset hm R.fixedᶜ R.row hq) q.α γnew
      · simp at hif
    · intro R' hR'
      simp only [nextFin, triStep, List.mem_append] at hR'
      rcases hR' with hnew | hold
      · simp only [List.mem_filterMap] at hnew
        obtain ⟨⟨R1, flag⟩, hmem, hif⟩ := hnew
        cases flag
        · simp at hif
        · simp only [↓reduceIte, Option.some.injEq] at hif
          subst hif
          obtain ⟨R, hR, q, hq, γnew, hYne, hcol_eq, hfix_eq, hptr_eq, hval_eq, hbr⟩ :=
            hsp_mem R1 true hmem
          rcases hbr with ⟨_, hrow_eq, hbig⟩ | ⟨hc, _⟩
          · obtain ⟨p, hp, _, hRrow, hRfix, hRptr⟩ := halive_active R hR
            have hqI := rectSchemeRound1_I_subset hm R.fixedᶜ R.row hq
            have hqsub := rectSchemeRound1_subset hm R.fixedᶜ R.row hq
            refine ⟨hrow_eq ▸ rectSchemeRound1_nonempty hm R.fixedᶜ R.row hq, ?_, ?_,
              hcol_eq ▸ hYne, ?_, hrow_eq ▸ hcol_eq ▸ hbig⟩
            · intro x hx i hi
              rw [hrow_eq] at hx; rw [hfix_eq, mem_union] at hi; rw [hptr_eq]
              by_cases hiq : i ∈ q.I
              · simp only [hiq, ↓reduceIte]
                exact rectSchemeRound1_fixed hm R.fixedᶜ R.row hq hx hiq
              · simp only [hiq, ↓reduceIte]
                have hiR : i ∈ R.fixed := hi.resolve_right hiq
                rw [hRptr i (hRfix ▸ hiR)]
                exact h.rowPart_fixed p hp x (hRrow ▸ hqsub hx) i (hRfix ▸ hiR)
            · rw [hrow_eq, hfix_eq]
              have hcompl : (R.fixed ∪ q.I)ᶜ = R.fixedᶜ \ q.I := by ext i; simp
              rw [hcompl]
              exact claim_7_2_dense hm R.fixedᶜ R.row hq
            · rw [hcol_eq, (h.alive_col_eq R hR).2, hfix_eq, hptr_eq, hval_eq]
              exact colFiber_accum _ R.fixed R.ptr R.val q.I hqI q.α γnew
          · cases hc
      · exact h.final_props R' hold
    · intro R' hR' p' hp' hne
      simp only [nextFin, triStep, List.mem_append] at hR'
      rcases hR' with hnew | hold
      · simp only [List.mem_filterMap] at hnew
        obtain ⟨⟨R1, flag⟩, hmem, hif⟩ := hnew
        cases flag
        · simp at hif
        · simp only [↓reduceIte, Option.some.injEq] at hif
          subst hif
          obtain ⟨R, hR, q, hq, _, _, _, hfix_eq, _, _, hbr⟩ := hsp_mem R1 true hmem
          rcases hbr with ⟨_, hrow_eq, _⟩ | ⟨hc, _⟩
          · obtain ⟨pR, hpR, hactR, hRrow, hRfix, _⟩ := halive_active R hR
            -- `p'` came from some `p0 ∈ st.rowParts`; since `p'.rows ∩ R1.row` is nonempty and
            -- `R1.row = q.P ⊆ R.row = pR.rows`, disjointness of `st.rowParts` forces `p0 = pR`.
            simp only [nextRP, triStep, List.mem_flatMap] at hp'
            obtain ⟨p0, hp0, hp'p0⟩ := hp'
            obtain ⟨x, hx⟩ := hne
            obtain ⟨hxp', hxR1⟩ := mem_inter.mp hx
            have hxpR : x ∈ pR.rows := by
              rw [← hRrow]
              exact rectSchemeRound1_subset hm R.fixedᶜ R.row hq (hrow_eq ▸ hxR1)
            have hxp0 : x ∈ p0.rows := by
              split_ifs at hp'p0 with hact0
              · exact ((href_props p0 hp0).2.2.1 p' hp'p0).1 hxp'
              · simp only [List.mem_singleton] at hp'p0; subst hp'p0; exact hxp'
            have hp0_eq : p0 = pR := by
              obtain ⟨i0, rfl⟩ := List.mem_iff_get.mp hp0
              obtain ⟨iR, rfl⟩ := List.mem_iff_get.mp hpR
              by_contra hneq
              have hni : i0 ≠ iR := fun e => hneq (congrArg st.rowParts.get e)
              have hd : Disjoint (st.rowParts.get i0).rows (st.rowParts.get iR).rows := by
                rcases lt_or_gt_of_ne hni with hlt | hgt
                · exact (List.pairwise_iff_get.mp h.rowPart_pairwise) i0 iR hlt
                · exact ((List.pairwise_iff_get.mp h.rowPart_pairwise) iR i0 hgt).symm
              exact Finset.disjoint_left.mp hd hxp0 hxpR
            subst hp0_eq
            simp only [hactR, ↓reduceIte, refineRowPart, List.mem_flatMap] at hp'p0
            obtain ⟨q', hq', hp'q'⟩ := hp'p0
            have hq_in : q ∈ rectSchemeRound1 hm p0.fixedᶜ p0.rows := by rwa [← hRrow, ← hRfix]
            have hsub_q' : p'.rows ⊆ q'.P ∧ p'.fixed = p0.fixed ∪ q'.I := by
              split_ifs at hp'q' with h1
              · simp only [List.mem_singleton] at hp'q'; subst hp'q'; exact ⟨subset_rfl, rfl⟩
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'q'
                rcases hp'q' with rfl | rfl
                · exact ⟨subset_union_left.trans_eq (halfSplit_union aT q'.P), rfl⟩
                · exact ⟨subset_union_right.trans_eq (halfSplit_union aT q'.P), rfl⟩
            have hqq' : q' = q := by
              obtain ⟨j1, rfl⟩ := List.mem_iff_get.mp hq'
              obtain ⟨j2, rfl⟩ := List.mem_iff_get.mp hq_in
              by_contra hneq
              have hnj : j1 ≠ j2 := fun e => hneq (congrArg _ e)
              have hd : Disjoint ((rectSchemeRound1 hm p0.fixedᶜ p0.rows).get j1).P
                  ((rectSchemeRound1 hm p0.fixedᶜ p0.rows).get j2).P := by
                rcases lt_or_gt_of_ne hnj with hlt | hgt
                · exact (List.pairwise_iff_get.mp (rectSchemeRound1_pairwise hm _ _)) j1 j2 hlt
                · exact ((List.pairwise_iff_get.mp
                    (rectSchemeRound1_pairwise hm _ _)) j2 j1 hgt).symm
              exact Finset.disjoint_left.mp hd (hsub_q'.1 hxp') (hrow_eq ▸ hxR1)
            subst hqq'
            rw [hrow_eq, hfix_eq, hRfix]
            exact ⟨hsub_q'.1, hsub_q'.2 ▸ subset_rfl⟩
          · cases hc
      · -- `R' ∈ st.final`: `p'` refines some `p ∈ st.rowParts`, so `(p.rows ∩ R'.row).Nonempty`.
        obtain ⟨p, hp, hsub, hfix, _, _, _⟩ := hnextRP_mem p' hp'
        obtain ⟨x, hx⟩ := hne
        obtain ⟨hxp', hxR'⟩ := mem_inter.mp hx
        obtain ⟨hsub_old, hfix_old⟩ :=
          h.final_union_rowParts R' hold p hp ⟨x, mem_inter.mpr ⟨hsub hxp', hxR'⟩⟩
        exact ⟨hsub.trans hsub_old, hfix_old.trans hfix⟩
  -- Pairwise disjointness and triangle coverage of `nextAl ++ nextFin`.
  have hrects_pw : (nextAl ++ nextFin).Pairwise
      (fun R₁ R₂ => Disjoint (R₁.row ×ˢ R₁.col) (R₂.row ×ˢ R₂.col)) := by
    -- Every spawned rectangle is contained in its parent `R ∈ st.alive`, and children of the same
    -- parent `R` are pairwise disjoint (different Round 1 pieces `q` have disjoint `q.P`, same `q`
    -- and different `γnew` have disjoint `colFiber`s).
    let spawned := st.alive.flatMap fun R =>
      (rectSchemeRound1 hm R.fixedᶜ R.row).flatMap fun q =>
        ((univ : Finset (q.I → Bool)).toList).filterMap fun γnew =>
          let Y' := colFiber R.col q.I q.α γnew
          if Y'.Nonempty then
            let I' := R.fixed ∪ q.I
            let α' : Fin n → Fin m := fun i => if i ∈ q.I then q.α i else R.ptr i
            let γ' : Fin n → Bool := fun i =>
              if hi : i ∈ q.I then γnew ⟨i, hi⟩ else R.val i
            if q.P.card ≤ 2 * (rowProj aT bT q.P Y').card then
              some ((⟨q.P, Y', I', α', γ'⟩ : TriRect n m), true)
            else if 2 ≤ q.P.card ∧ (rowProj aT bT q.P Y').Nonempty then
              some ((⟨(halfSplit aT q.P).1, Y', I', α', γ'⟩ : TriRect n m), false)
            else none
          else none
    have hsp_sub (R : TriRect n m) (q : Piece n m)
        (γnew : q.I → Bool) (pr : TriRect n m × Bool)
        (hsome : (let Y' := colFiber R.col q.I q.α γnew
          if Y'.Nonempty then
            let I' := R.fixed ∪ q.I
            let α' : Fin n → Fin m := fun i => if i ∈ q.I then q.α i else R.ptr i
            let γ' : Fin n → Bool := fun i =>
              if hi : i ∈ q.I then γnew ⟨i, hi⟩ else R.val i
            if q.P.card ≤ 2 * (rowProj aT bT q.P Y').card then
              some ((⟨q.P, Y', I', α', γ'⟩ : TriRect n m), true)
            else if 2 ≤ q.P.card ∧ (rowProj aT bT q.P Y').Nonempty then
              some ((⟨(halfSplit aT q.P).1, Y', I', α', γ'⟩ : TriRect n m), false)
            else none
          else none) = some pr) :
        pr.1.row ⊆ q.P ∧ pr.1.col = colFiber R.col q.I q.α γnew := by
      dsimp only at hsome
      split_ifs at hsome with h1 h2 h3
      · simp only [Option.some.injEq] at hsome; subst hsome; exact ⟨subset_rfl, rfl⟩
      · simp only [Option.some.injEq] at hsome; subst hsome
        exact ⟨subset_union_left.trans_eq (halfSplit_union aT q.P), rfl⟩
    have hsp_parent (R : TriRect n m) (pr : TriRect n m × Bool)
        (hpr : pr ∈ (rectSchemeRound1 hm R.fixedᶜ R.row).flatMap fun q =>
          ((univ : Finset (q.I → Bool)).toList).filterMap fun γnew =>
            let Y' := colFiber R.col q.I q.α γnew
            if Y'.Nonempty then
              let I' := R.fixed ∪ q.I
              let α' : Fin n → Fin m := fun i => if i ∈ q.I then q.α i else R.ptr i
              let γ' : Fin n → Bool := fun i =>
                if hi : i ∈ q.I then γnew ⟨i, hi⟩ else R.val i
              if q.P.card ≤ 2 * (rowProj aT bT q.P Y').card then
                some (⟨q.P, Y', I', α', γ'⟩, true)
              else if 2 ≤ q.P.card ∧ (rowProj aT bT q.P Y').Nonempty then
                some (⟨(halfSplit aT q.P).1, Y', I', α', γ'⟩, false)
              else none
            else none) :
        pr.1.row ×ˢ pr.1.col ⊆ R.row ×ˢ R.col := by
      simp only [List.mem_flatMap, List.mem_filterMap, mem_toList, mem_univ, true_and] at hpr
      obtain ⟨q, hq, γnew, hsome⟩ := hpr
      obtain ⟨hr, hc⟩ := hsp_sub R q γnew pr hsome
      exact product_subset_product (hr.trans (rectSchemeRound1_subset hm R.fixedᶜ R.row hq))
        (hc ▸ filter_subset _ _)
    have hsp_pw : spawned.Pairwise
        (fun a b => Disjoint (a.1.row ×ˢ a.1.col) (b.1.row ×ˢ b.1.col)) := by
      refine pairwise_flatMap (fun R _ => ?_) ?_
      · refine pairwise_flatMap (fun q _ => ?_) ?_
        · refine pairwise_filterMap ?_
          refine (nodup_toList (univ : Finset (q.I → Bool))).imp ?_
          intro γ₁ γ₂ hne pr₁ pr₂ h1 h2
          obtain ⟨_, hc1⟩ := hsp_sub R q γ₁ pr₁ h1
          obtain ⟨_, hc2⟩ := hsp_sub R q γ₂ pr₂ h2
          rw [hc1, hc2, Finset.disjoint_left]
          rintro ⟨x, y⟩ hmem1 hmem2
          rw [mem_product] at hmem1 hmem2
          apply hne
          funext i
          exact ((mem_filter.mp hmem1.2).2 i).symm.trans ((mem_filter.mp hmem2.2).2 i)
        · refine (rectSchemeRound1_pairwise hm R.fixedᶜ R.row).imp ?_
          intro q₁ q₂ hdisj pr₁ hpr₁ pr₂ hpr₂
          obtain ⟨γ₁, _, h1⟩ := List.mem_filterMap.mp hpr₁
          obtain ⟨γ₂, _, h2⟩ := List.mem_filterMap.mp hpr₂
          obtain ⟨hr1, _⟩ := hsp_sub R q₁ γ₁ pr₁ h1
          obtain ⟨hr2, _⟩ := hsp_sub R q₂ γ₂ pr₂ h2
          rw [Finset.disjoint_left]
          rintro ⟨x, y⟩ hmem1 hmem2
          rw [mem_product] at hmem1 hmem2
          exact Finset.disjoint_left.mp hdisj (hr1 hmem1.1) (hr2 hmem2.1)
      · have hal_pw : st.alive.Pairwise
            (fun R₁ R₂ => Disjoint (R₁.row ×ˢ R₁.col) (R₂.row ×ˢ R₂.col)) :=
          (List.pairwise_append.mp h.rects_pairwise).1
        exact hal_pw.imp fun {R₁ R₂} hdisj pr₁ hpr₁ pr₂ hpr₂ =>
          Disjoint.mono (hsp_parent R₁ pr₁ hpr₁) (hsp_parent R₂ pr₂ hpr₂) hdisj
    -- Split `spawned` into `nextAl` (`flag = false`) and `newFinal` (`flag = true`).
    let newFin := spawned.filterMap fun p => if p.2 then some p.1 else none
    have hnextFin_eq : nextFin = newFin ++ st.final := rfl
    have hnextAl_eq : nextAl = spawned.filterMap fun p => if !p.2 then some p.1 else none := rfl
    have hal_pw : nextAl.Pairwise
        (fun R₁ R₂ => Disjoint (R₁.row ×ˢ R₁.col) (R₂.row ×ˢ R₂.col)) := by
      rw [hnextAl_eq]
      refine pairwise_filterMap (hsp_pw.imp ?_)
      intro a b hdisj R₁ R₂ h1 h2
      split_ifs at h1 h2
      · simp only [Option.some.injEq] at h1 h2; subst h1 h2; exact hdisj
    have hnf_pw : newFin.Pairwise
        (fun R₁ R₂ => Disjoint (R₁.row ×ˢ R₁.col) (R₂.row ×ˢ R₂.col)) := by
      refine pairwise_filterMap (hsp_pw.imp ?_)
      intro a b hdisj R₁ R₂ h1 h2
      split_ifs at h1 h2
      · simp only [Option.some.injEq] at h1 h2; subst h1 h2; exact hdisj
    have hcross_al_nf : ∀ R₁ ∈ nextAl, ∀ R₂ ∈ newFin,
        Disjoint (R₁.row ×ˢ R₁.col) (R₂.row ×ˢ R₂.col) := by
      intro R₁ hR₁ R₂ hR₂
      rw [hnextAl_eq, List.mem_filterMap] at hR₁
      rw [List.mem_filterMap] at hR₂
      obtain ⟨⟨a₁, f₁⟩, ha₁, hf₁⟩ := hR₁
      obtain ⟨⟨a₂, f₂⟩, ha₂, hf₂⟩ := hR₂
      cases f₁ with
      | true => simp at hf₁
      | false =>
        cases f₂ with
        | false => simp at hf₂
        | true =>
          simp only [Bool.not_false, ↓reduceIte, Option.some.injEq] at hf₁ hf₂
          subst hf₁; subst hf₂
          obtain ⟨i1, hi1⟩ := List.mem_iff_get.mp ha₁
          obtain ⟨i2, hi2⟩ := List.mem_iff_get.mp ha₂
          have hne : i1 ≠ i2 := fun e => by
            have := hi1.symm.trans (congrArg spawned.get e |>.trans hi2)
            simp at this
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hd := (List.pairwise_iff_get.mp hsp_pw) i1 i2 hlt
            simp only [List.get_eq_getElem] at hi1 hi2
            simpa [hi1, hi2] using hd
          · have hd := ((List.pairwise_iff_get.mp hsp_pw) i2 i1 hgt).symm
            simp only [List.get_eq_getElem] at hi1 hi2
            simpa [hi1, hi2] using hd
    have hsp_vs_old : ∀ R₁ ∈ nextAl ++ newFin, ∀ R₂ ∈ st.final,
        Disjoint (R₁.row ×ˢ R₁.col) (R₂.row ×ˢ R₂.col) := by
      intro R₁ hR₁ R₂ hR₂
      have hmem_sp : ∃ flag, (R₁, flag) ∈ spawned := by
        rcases List.mem_append.mp hR₁ with h1 | h2
        · rw [hnextAl_eq, List.mem_filterMap] at h1
          obtain ⟨⟨a, fl⟩, ha, hfl⟩ := h1
          cases fl with
          | true => simp at hfl
          | false =>
            simp only [Bool.not_false, ↓reduceIte, Option.some.injEq] at hfl
            subst hfl; exact ⟨false, ha⟩
        · rw [List.mem_filterMap] at h2
          obtain ⟨⟨a, fl⟩, ha, hfl⟩ := h2
          cases fl with
          | false => simp at hfl
          | true =>
            simp only [↓reduceIte, Option.some.injEq] at hfl
            subst hfl; exact ⟨true, ha⟩
      obtain ⟨flag, hsp⟩ := hmem_sp
      obtain ⟨R0, hR0, hchild⟩ := List.mem_flatMap.mp hsp
      have hdisj0 := (List.pairwise_append.mp h.rects_pairwise).2.2 R0 hR0 R₂ hR₂
      exact disjoint_of_subset_left (hsp_parent R0 (R₁, flag) hchild) hdisj0
    have hfin_pw : st.final.Pairwise
        (fun R₁ R₂ => Disjoint (R₁.row ×ˢ R₁.col) (R₂.row ×ˢ R₂.col)) :=
      (List.pairwise_append.mp h.rects_pairwise).2.1
    rw [hnextFin_eq, ← List.append_assoc, List.pairwise_append]
    exact ⟨List.pairwise_append.mpr ⟨hal_pw, hnf_pw, hcross_al_nf⟩, hfin_pw, hsp_vs_old⟩
  -- Coverage of `T` outside `Y_err`.
  have hrects_cov : ∀ x y, aT x < bT y → y ∉ columnCleanup aT bT →
      ∃ R ∈ nextAl ++ nextFin, x ∈ R.row ∧ y ∈ R.col := by
    intro x y hlt hyerr
    obtain ⟨R, hR, hxR, hyR⟩ := h.rects_cover_tri x y hlt hyerr
    rcases List.mem_append.mp hR with hRal | hRfin
    · obtain ⟨q, hq, hxq⟩ := rectSchemeRound1_cover hm R.fixedᶜ R.row hxR
      let γnew : q.I → Bool := fun i => y i.1 (q.α i.1)
      let Y' := colFiber R.col q.I q.α γnew
      have hyY' : y ∈ Y' := mem_filter.mpr ⟨hyR, fun _ => rfl⟩
      have hY'ne : Y'.Nonempty := ⟨y, hyY'⟩
      have hxproj : x ∈ rowProj aT bT q.P Y' := mem_filter.mpr ⟨hxq, y, hyY', hlt⟩
      have hproj_ne : (rowProj aT bT q.P Y').Nonempty := ⟨x, hxproj⟩
      let I' := R.fixed ∪ q.I
      let α' : Fin n → Fin m := fun i => if i ∈ q.I then q.α i else R.ptr i
      let γ' : Fin n → Bool := fun i => if hi : i ∈ q.I then γnew ⟨i, hi⟩ else R.val i
      by_cases hbig : q.P.card ≤ 2 * (rowProj aT bT q.P Y').card
      · refine ⟨⟨q.P, Y', I', α', γ'⟩, List.mem_append_right _ (List.mem_append_left _ ?_),
          hxq, hyY'⟩
        simp only [List.mem_filterMap, List.mem_flatMap, mem_toList, mem_univ, true_and]
        refine ⟨(⟨q.P, Y', I', α', γ'⟩, true), ⟨R, hRal, q, hq, γnew, ?_⟩, rfl⟩
        simp [Y', hY'ne, hbig, I', α', γ']
      · push Not at hbig
        have hproj_pos : 1 ≤ (rowProj aT bT q.P Y').card := hproj_ne.card_pos
        have hcard2 : 2 ≤ q.P.card := by omega
        have hxtop : x ∈ (halfSplit aT q.P).1 :=
          rowProj_subset_halfSplit_fst aT bT q.P Y' hbig hxproj
        refine ⟨⟨(halfSplit aT q.P).1, Y', I', α', γ'⟩, List.mem_append_left _ ?_, hxtop, hyY'⟩
        simp only [nextAl, triStep, List.mem_filterMap, List.mem_flatMap, mem_toList, mem_univ,
          true_and]
        refine ⟨(⟨(halfSplit aT q.P).1, Y', I', α', γ'⟩, false), ⟨R, hRal, q, hq, γnew, ?_⟩, rfl⟩
        have hnotbig : ¬ q.P.card ≤ 2 * (rowProj aT bT q.P Y').card := by omega
        simp [Y', hY'ne, hnotbig, hcard2, hproj_ne, I', α', γ']
    · exact ⟨R, List.mem_append_right _ (List.mem_append_right _ hRfin), hxR, hyR⟩
  -- Row-partition pairwise disjointness & coverage.
  have hnextRP_pw : nextRP.Pairwise (fun p₁ p₂ => Disjoint p₁.rows p₂.rows) := by
    refine pairwise_flatMap (fun p hp => ?_) ?_
    · split_ifs
      · exact (href_props p hp).2.1
      · simp
    · refine h.rowPart_pairwise.imp_of_mem ?_
      intro p₁ p₂ hp₁ hp₂ hdisj q₁ hq₁ q₂ hq₂
      have hsub1 : q₁.rows ⊆ p₁.rows := by
        split_ifs at hq₁
        · exact ((href_props p₁ hp₁).2.2.1 q₁ hq₁).1
        · simp only [List.mem_singleton] at hq₁; subst hq₁; exact subset_rfl
      have hsub2 : q₂.rows ⊆ p₂.rows := by
        split_ifs at hq₂
        · exact ((href_props p₂ hp₂).2.2.1 q₂ hq₂).1
        · simp only [List.mem_singleton] at hq₂; subst hq₂; exact subset_rfl
      exact Disjoint.mono hsub1 hsub2 hdisj
  have hnextRP_cov : ∀ x : Fin n → Fin m, ∃ p' ∈ nextRP, x ∈ p'.rows := by
    intro x
    obtain ⟨p, hp, hxp⟩ := h.rowPart_cover x
    by_cases hact : ∃ R ∈ st.alive, R.row = p.rows
    · obtain ⟨p', hp', hxp'⟩ := (href_props p hp).2.2.2 x hxp
      refine ⟨p', ?_, hxp'⟩
      simp only [nextRP, triStep, List.mem_flatMap]
      exact ⟨p, hp, by simp [hact, hp']⟩
    · refine ⟨p, ?_, hxp⟩
      simp only [nextRP, triStep, List.mem_flatMap]
      exact ⟨p, hp, by simp [hact]⟩
  -- Inactive parts stay untouched in `nextRP`.
  have hinactive : ∀ p ∈ st.rowParts, Disjoint p.rows (aliveRows st) → p ∈ nextRP := by
    intro p hp hdisj
    have hnotact : ¬ ∃ R ∈ st.alive, R.row = p.rows := by
      rintro ⟨R, hR, hReq⟩
      obtain ⟨x, hx⟩ := h.rowPart_nonempty p hp
      have hxal : x ∈ aliveRows st :=
        (mem_foldr_union TriRect.row st.alive x).mpr ⟨R, hR, hReq.symm ▸ hx⟩
      exact Finset.disjoint_left.mp hdisj hx hxal
    simp only [nextRP, triStep, List.mem_flatMap]
    exact ⟨p, hp, by simp [hnotact]⟩
  -- `aliveRows` shrinks by at least a factor of 2.
  let actParts := st.rowParts.filter fun p => decide (∃ R ∈ st.alive, R.row = p.rows)
  have halive_eq : aliveRows st = actParts.foldr (fun p acc => p.rows ∪ acc) ∅ := by
    ext x
    rw [aliveRows, mem_foldr_union, mem_foldr_union]
    constructor
    · rintro ⟨R, hR, hxR⟩
      obtain ⟨p, hp, hrow, _, _⟩ := h.alive_mem_rowParts R hR
      exact ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true ⟨R, hR, hrow⟩⟩, hrow ▸ hxR⟩
    · rintro ⟨p, hp, hxp⟩
      obtain ⟨_, hact⟩ := List.mem_filter.mp hp
      obtain ⟨R, hR, hrow⟩ := of_decide_eq_true hact
      exact ⟨R, hR, hrow.symm ▸ hxp⟩
  have hnextAl_sub_top :
      aliveRows (triStep hm aT bT st) ⊆
        actParts.foldr (fun p acc =>
          (rectSchemeRound1 hm p.fixedᶜ p.rows).foldr
            (fun q acc2 => (halfSplit aT q.P).1 ∪ acc2) ∅ ∪ acc) ∅ := by
    intro x hx
    obtain ⟨R', hR', hxR'⟩ := (mem_foldr_union TriRect.row nextAl x).mp hx
    simp only [nextAl, triStep, List.mem_filterMap, List.mem_flatMap, mem_toList, mem_univ,
      true_and] at hR'
    obtain ⟨⟨R1, flag⟩, ⟨R, hR, q, hq, γnew, hsome⟩, hif⟩ := hR'
    cases flag
    · simp only [Bool.not_false, ↓reduceIte, Option.some.injEq] at hif
      subst hif
      split_ifs at hsome with h1 h2 h3
      · simp at hsome
      · simp only [Option.some.injEq, Prod.mk.injEq] at hsome
        obtain ⟨rfl, _⟩ := hsome
        obtain ⟨p, hp, hact, hRrow, hRfix, _⟩ := halive_active R hR
        rw [mem_foldr_union]
        refine ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true hact⟩, ?_⟩
        rw [mem_foldr_union]
        exact ⟨q, hRrow ▸ hRfix ▸ hq, hxR'⟩
    · simp at hif
  have halive_sub : aliveRows (triStep hm aT bT st) ⊆ aliveRows st := by
    intro x hx
    have hx' := hnextAl_sub_top hx
    rw [mem_foldr_union] at hx'
    obtain ⟨p, hp, hxq⟩ := hx'
    rw [mem_foldr_union] at hxq
    obtain ⟨q, hq, hxtop⟩ := hxq
    have hxp : x ∈ p.rows :=
      rectSchemeRound1_subset hm p.fixedᶜ p.rows hq
        (by rw [← halfSplit_union aT q.P, mem_union]; exact .inl hxtop)
    rw [halive_eq, mem_foldr_union]
    exact ⟨p, hp, hxp⟩
  have halive_half : 2 * (aliveRows (triStep hm aT bT st)).card ≤ (aliveRows st).card := by
    have hfold_card_le : ∀ {α : Type} (L : List α) (g : α → Finset (Fin n → Fin m)),
        (L.foldr (fun a acc => g a ∪ acc) ∅).card ≤ (L.map fun a => (g a).card).sum := by
      intro α L g
      induction L with
      | nil => simp
      | cons a L ih =>
        simp only [List.foldr_cons, List.map_cons, List.sum_cons]
        exact (card_union_le _ _).trans (Nat.add_le_add_left ih _)
    have hfold_card_eq : ∀ {α : Type} {L : List α} {g : α → Finset (Fin n → Fin m)},
        L.Pairwise (fun a b => Disjoint (g a) (g b)) →
        (L.foldr (fun a acc => g a ∪ acc) ∅).card = (L.map fun a => (g a).card).sum := by
      intro α L g hpw
      induction L with
      | nil => simp
      | cons a L ih =>
        rw [List.pairwise_cons] at hpw
        simp only [List.foldr_cons, List.map_cons, List.sum_cons]
        have hdisj : Disjoint (g a) (L.foldr (fun b acc => g b ∪ acc) ∅) := by
          rw [Finset.disjoint_right]
          intro x hx
          obtain ⟨b, hb, hxb⟩ := (mem_foldr_union g L x).mp hx
          exact Finset.disjoint_right.mp (hpw.1 b hb) hxb
        rw [card_union_of_disjoint hdisj, ih hpw.2]
    have hper_p (p : RowPart n m) :
        2 * ((rectSchemeRound1 hm p.fixedᶜ p.rows).foldr
            (fun q acc2 => (halfSplit aT q.P).1 ∪ acc2) ∅).card ≤ p.rows.card := by
      have h1 := hfold_card_le (rectSchemeRound1 hm p.fixedᶜ p.rows)
        (fun q : Piece n m => (halfSplit aT q.P).1)
      have h2 : 2 * ((rectSchemeRound1 hm p.fixedᶜ p.rows).map
          fun q => (halfSplit aT q.P).1.card).sum ≤
          ((rectSchemeRound1 hm p.fixedᶜ p.rows).map fun q => q.P.card).sum := by
        induction rectSchemeRound1 hm p.fixedᶜ p.rows with
        | nil => simp
        | cons q L ihL =>
          simp only [List.map_cons, List.sum_cons]
          have hq2 : 2 * (halfSplit aT q.P).1.card ≤ q.P.card := by
            rw [halfSplit_fst_card]; omega
          omega
      have h3 : ((rectSchemeRound1 hm p.fixedᶜ p.rows).map fun q => q.P.card).sum =
        p.rows.card := by
        rw [← hfold_card_eq (rectSchemeRound1_pairwise hm p.fixedᶜ p.rows)]
        congr 1
        ext x
        rw [mem_foldr_union]
        exact ⟨fun ⟨q, hq, hxq⟩ => rectSchemeRound1_subset hm p.fixedᶜ p.rows hq hxq,
          fun hx => rectSchemeRound1_cover hm p.fixedᶜ p.rows hx⟩
      omega
    have hact_pw : actParts.Pairwise (fun p₁ p₂ => Disjoint p₁.rows p₂.rows) :=
      h.rowPart_pairwise.filter _
    have hal_card : (aliveRows st).card = (actParts.map fun p => p.rows.card).sum := by
      rw [halive_eq, hfold_card_eq hact_pw]
    have hsum_le : ∀ (L : List (RowPart n m)),
        2 * (L.map fun p => ((rectSchemeRound1 hm p.fixedᶜ p.rows).foldr
          (fun q acc2 => (halfSplit aT q.P).1 ∪ acc2) ∅).card).sum ≤
          (L.map fun p => p.rows.card).sum := by
      intro L
      induction L with
      | nil => simp
      | cons p L ihL =>
        simp only [List.map_cons, List.sum_cons]
        have hp := hper_p p
        omega
    calc 2 * (aliveRows (triStep hm aT bT st)).card
        ≤ 2 * (actParts.foldr (fun p acc =>
            (rectSchemeRound1 hm p.fixedᶜ p.rows).foldr
              (fun q acc2 => (halfSplit aT q.P).1 ∪ acc2) ∅ ∪ acc) ∅).card :=
          Nat.mul_le_mul_left 2 (card_le_card hnextAl_sub_top)
      _ ≤ 2 * (actParts.map fun p => ((rectSchemeRound1 hm p.fixedᶜ p.rows).foldr
            (fun q acc2 => (halfSplit aT q.P).1 ∪ acc2) ∅).card).sum :=
          Nat.mul_le_mul_left 2 (hfold_card_le actParts _)
      _ ≤ (actParts.map fun p => p.rows.card).sum := hsum_le actParts
      _ = (aliveRows st).card := hal_card.symm
  refine ⟨⟨fun p' hp' => by obtain ⟨_, _, _, _, _, hne, _⟩ := hnextRP_mem p' hp'; exact hne,
    hnextRP_pw, hnextRP_cov,
    fun p' hp' => by obtain ⟨_, _, _, _, _, _, hfix⟩ := hnextRP_mem p' hp'; exact hfix,
    hspawn_props.1, hspawn_props.2.1, hspawn_props.2.2.1, hspawn_props.2.2.2,
    hrects_pw, hrects_cov⟩,
    fun p' hp' => by
      obtain ⟨p, hp, h1, h2, h3, _, _⟩ := hnextRP_mem p' hp'
      exact ⟨p, hp, h1, h2, h3⟩,
    hinactive, halive_sub, halive_half⟩

/-- **Lemma 7.4** (`paper.md:386-399`): `triState hm aT bT r` satisfies all invariants `TriInv`,
exponentially shrinking alive rows `2^r · |aliveRows r| ≤ m^n`, stabilization of inactive parts,
and termination (`alive = []`) by round `r* = m ^ n`. -/
theorem lemma_7_4 {n m : ℕ} (hm : 1 ≤ m) (aT : (Fin n → Fin m) → ℝ)
    (bT : (Fin n → Fin m → Bool) → ℝ) :
    (∀ r : ℕ, TriInv aT bT (triState hm aT bT r)) ∧
    (∀ r : ℕ, 2 ^ r * (aliveRows (triState hm aT bT r)).card ≤ m ^ n) ∧
    (∀ r₁ r₂ : ℕ, r₁ ≤ r₂ →
      ∀ p ∈ (triState hm aT bT r₁).rowParts,
        Disjoint p.rows (aliveRows (triState hm aT bT r₁)) →
        p ∈ (triState hm aT bT r₂).rowParts) ∧
    (triState hm aT bT (m ^ n)).alive = [] := by
  classical
  have hbase : TriInv aT bT (triState hm aT bT 0) := by
    have huniv_ne : (univ : Finset (Fin n → Fin m)).Nonempty := ⟨fun _ => ⟨0, hm⟩, mem_univ _⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; simp only [triState, List.mem_singleton] at hp; subst hp; exact huniv_ne
    · simp [triState]
    · intro x; exact ⟨⟨univ, ∅, fun _ => ⟨0, hm⟩⟩, by simp [triState], mem_univ x⟩
    · intro p hp x _ i hi; simp only [triState, List.mem_singleton] at hp; subst hp; simp at hi
    · intro R hR
      simp only [triState] at hR
      split_ifs at hR with hYne
      · simp only [List.mem_singleton] at hR; subst hR
        exact ⟨⟨univ, ∅, fun _ => ⟨0, hm⟩⟩, by simp [triState], rfl, rfl, fun _ hi => by simp at hi⟩
      · simp at hR
    · intro R hR
      simp only [triState] at hR
      split_ifs at hR with hYne
      · simp only [List.mem_singleton] at hR; subst hR
        refine ⟨hYne, ?_⟩
        rw [colFiber_empty]
      · simp at hR
    · intro R hR; simp [triState] at hR
    · intro R hR; simp [triState] at hR
    · simp only [triState, List.append_nil]; split_ifs <;> simp
    · intro x y _ hyerr
      have hyclean : y ∈ (univ : Finset (Fin n → Fin m → Bool)) \ columnCleanup aT bT :=
        mem_sdiff.mpr ⟨mem_univ y, hyerr⟩
      have hYne : ((univ : Finset (Fin n → Fin m → Bool)) \ columnCleanup aT bT).Nonempty :=
        ⟨y, hyclean⟩
      refine ⟨⟨univ, univ \ columnCleanup aT bT, ∅, fun _ => ⟨0, hm⟩, fun _ => false⟩, ?_,
        mem_univ x, hyclean⟩
      simp [triState, hYne]
  have hinv : ∀ r : ℕ, TriInv aT bT (triState hm aT bT r) := by
    intro r
    induction r with
    | zero => exact hbase
    | succ r ih => exact (triStep_inv hm aT bT ih).1
  have halive_mono : ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ →
      aliveRows (triState hm aT bT r₂) ⊆ aliveRows (triState hm aT bT r₁) := by
    intro r₁ r₂ hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => exact subset_rfl
    | succ d ih =>
      exact (triStep_inv hm aT bT (hinv (r₁ + d))).2.2.2.1.trans (ih (Nat.le_add_right r₁ d))
  have hpow : ∀ r : ℕ, 2 ^ r * (aliveRows (triState hm aT bT r)).card ≤ m ^ n := by
    intro r
    induction r with
    | zero =>
      simp only [pow_zero, one_mul]
      calc (aliveRows (triState hm aT bT 0)).card
          ≤ (univ : Finset (Fin n → Fin m)).card := card_le_univ _
        _ = m ^ n := by simp
    | succ r ih =>
      have hhalf := (triStep_inv hm aT bT (hinv r)).2.2.2.2
      rw [pow_succ, mul_assoc]
      exact (Nat.mul_le_mul_left (2 ^ r) hhalf).trans ih
  have hstab : ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ →
      ∀ p ∈ (triState hm aT bT r₁).rowParts,
        Disjoint p.rows (aliveRows (triState hm aT bT r₁)) →
        p ∈ (triState hm aT bT r₂).rowParts := by
    intro r₁ r₂ hle p hp hdisj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => exact hp
    | succ d ih =>
      have hdisj_d : Disjoint p.rows (aliveRows (triState hm aT bT (r₁ + d))) :=
        disjoint_of_subset_right (halive_mono r₁ (r₁ + d) (Nat.le_add_right r₁ d)) hdisj
      exact (triStep_inv hm aT bT (hinv (r₁ + d))).2.2.1 p (ih (Nat.le_add_right r₁ d)) hdisj_d
  have hterm : (triState hm aT bT (m ^ n)).alive = [] := by
    have hb := hpow (m ^ n)
    have hlt : m ^ n < 2 ^ (m ^ n) := Nat.lt_two_pow_self
    have hzero : (aliveRows (triState hm aT bT (m ^ n))).card = 0 := by
      by_contra hne
      have hpos : 1 ≤ (aliveRows (triState hm aT bT (m ^ n))).card := Nat.pos_of_ne_zero hne
      have : 2 ^ (m ^ n) ≤ 2 ^ (m ^ n) * (aliveRows (triState hm aT bT (m ^ n))).card :=
        Nat.le_mul_of_pos_right _ hpos
      omega
    have hemp : aliveRows (triState hm aT bT (m ^ n)) = ∅ := card_eq_zero.mp hzero
    cases hal : (triState hm aT bT (m ^ n)).alive with
    | nil => rfl
    | cons R tl =>
      have hRmem : R ∈ (triState hm aT bT (m ^ n)).alive := by rw [hal]; exact List.mem_cons_self
      obtain ⟨p, hp, hrow, _, _⟩ := (hinv (m ^ n)).alive_mem_rowParts R hRmem
      obtain ⟨x, hx⟩ := (hinv (m ^ n)).rowPart_nonempty p hp
      have hxal : x ∈ aliveRows (triState hm aT bT (m ^ n)) :=
        (mem_foldr_union TriRect.row _ x).mpr ⟨R, hRmem, hrow.symm ▸ hx⟩
      rw [hemp] at hxal
      exact (notMem_empty x hxal).elim
  exact ⟨hinv, hpow, hstab, hterm⟩

end Papers.toc_v016a013
