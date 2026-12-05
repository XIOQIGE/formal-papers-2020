module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Gvozdevsky, "Commutator lengths in
   general linear group over a skew-field", arXiv:2008.11773 (v3),
   https://arxiv.org/abs/2008.11773, DOI: https://doi.org/10.1007/s10958-022-05975-w. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.GroupTheory.Commutator.CommutatorLength
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.GroupTheory.Perm.Fin

/-!
# Word Commutator-Length Bounds in Arbitrary Groups

Word-rearrangement commutator-length estimates in an arbitrary group `G` on top of
`Group.IsCommutatorProduct` and `Group.commutatorLength`:

1. **Single-letter commutation and cyclic rotation**: moving a letter across a prefix or suffix
   changes the group product by one simple commutator (`list_prod_cons_append_eq`,
   `isCommutatorProduct_cons_append`, `list_prod_append_singleton_eq`,
   `isCommutatorProduct_append_singleton`), cyclic shifts preserve unit products
   (`list_prod_append_comm_of_prod_eq_one`), and conjugation preserves commutator products
   (`IsCommutatorProduct.conj_inv`, `isCommutatorProduct_conj_iff`,
   `isCommutatorProduct_conj_inv_iff`).
2. **Interleaved unit-product words** (Lemma 7, `main.tex` lines 445–453): if a word
   containing each `a_i⁻¹` (`i : Fin p`, increasing index order) and `b_j` (`j : Fin q`, `1 ≤ q`)
   once equals `1`, then `b⁻¹` times a conjugate of `a` is a product of `q - 1` commutators
   (`exists_conj_isCommutatorProduct_inv_mul_of_interleaved_prod_eq_one`), so `a` and `b` lie
   together in `commutator G` (`mem_commutator_iff_of_interleaved_prod_eq_one`,
   `mem_commutator_and_of_interleaved_prod_eq_one`) with `cl(b) ≤ cl(a) + (q - 1)`
   (`isCommutatorProduct_of_interleaved_prod_eq_one`,
   `commutatorLength_le_of_interleaved_prod_eq_one`), plus list-filtering form
   (`isCommutatorProduct_filter_true_of_prod_eq_one`).
3. **Elementwise-inverted unit-product words** (Lemma 8, `main.tex` lines 455–461):
   if `a_1 ⋯ a_k = 1`, then `a_1⁻¹ ⋯ a_k⁻¹` is a product of `k - 2` commutators
   (`isCommutatorProduct_map_inv_prod_of_prod_eq_one`,
   `mem_commutator_map_inv_prod_of_prod_eq_one`, `isCommutatorProduct_prod_inv_of_prod_eq_one`,
   `mem_commutator_prod_inv_of_prod_eq_one`, `commutatorLength_prod_inv_le_of_prod_eq_one`,
   `natCast_commutatorLength_prod_inv_le_max_of_prod_eq_one`), witnessed at `k = 4` on
   `Equiv.Perm (Fin 3)` (`exists_perm_fin_three_prod_eq_one_and_prod_inv_ne_one`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2008.11773v3`, Section 3, lines 441–461): Lemma 7 and Lemma 8.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2008_11773

open Group (IsCommutatorProduct commutatorLength
  isCommutatorProduct_zero_iff isCommutatorProduct_one_iff_mem_commutatorSet
  mem_commutator_iff_exists_isCommutatorProduct
  commutatorLength_le_of_isCommutatorProduct isCommutatorProduct_commutatorLength)

/-! ### Combinatorial helpers on finite index prefixes and `Sum`-lists -/

section CombinatorialHelpers

private def projLeftVal {α : Type*} {q : ℕ} : α ⊕ Fin q → Option α :=
  Sum.elim some (fun _ ↦ none)

private def projRightFin {α : Type*} {q : ℕ} : α ⊕ Fin q → Option (Fin q) :=
  Sum.elim (fun _ ↦ none) some

private lemma filterMap_projRightFin_map_inr {α : Type*} {q : ℕ} :
    ∀ l : List (Fin q), (l.map (Sum.inr : Fin q → α ⊕ Fin q)).filterMap projRightFin = l
  | [] => rfl
  | j :: tl => congrArg (j :: ·) (filterMap_projRightFin_map_inr tl)

private lemma filterMap_projLeftVal_map_sumMap {α β : Type*} {q : ℕ} (f : α → β) :
    ∀ l : List (α ⊕ Fin q),
      (l.map (Sum.map f id)).filterMap projLeftVal =
        (l.filterMap (Sum.elim some (fun _ ↦ none))).map f
  | [] => rfl
  | .inl x :: tl => congrArg (f x :: ·) (filterMap_projLeftVal_map_sumMap f tl)
  | .inr _ :: tl => filterMap_projLeftVal_map_sumMap f tl

private lemma map_eval_eq_filterMap_projLeftVal {α : Type*} {q : ℕ} (b : Fin q → α) :
    ∀ {R : List (α ⊕ Fin q)}, R.filterMap projRightFin = [] →
      R.map (Sum.elim id b) = R.filterMap projLeftVal
  | [], _ => rfl
  | .inl g :: _, h => congrArg (g :: ·) (map_eval_eq_filterMap_projLeftVal b h)
  | .inr _ :: _, h => by simp [projRightFin] at h

private lemma filterMap_projLeftVal_map_succ {α : Type*} {n : ℕ} :
    ∀ l : List (α ⊕ Fin n),
      (l.map (Sum.map id Fin.succ)).filterMap projLeftVal = l.filterMap projLeftVal
  | [] => rfl
  | .inl g :: tl => congrArg (g :: ·) (filterMap_projLeftVal_map_succ tl)
  | .inr _ :: tl => filterMap_projLeftVal_map_succ tl

private lemma filterMap_projRightFin_map_succ {α : Type*} {n : ℕ} :
    ∀ l : List (α ⊕ Fin n),
      (l.map (Sum.map id Fin.succ)).filterMap projRightFin =
        (l.filterMap projRightFin).map Fin.succ
  | [] => rfl
  | .inl _ :: tl => filterMap_projRightFin_map_succ tl
  | .inr j :: tl => congrArg (j.succ :: ·) (filterMap_projRightFin_map_succ tl)

private def revFinPrefix {q : ℕ} : (m : ℕ) → m ≤ q → List (Fin q)
  | 0, _ => []
  | m + 1, hm => ⟨m, hm⟩ :: revFinPrefix m (Nat.le_of_succ_le hm)

private lemma revFinPrefix_succ {q : ℕ} (m : ℕ) (hm : m + 1 ≤ q) :
    revFinPrefix (m + 1) hm = ⟨m, hm⟩ :: revFinPrefix m (Nat.le_of_succ_le hm) :=
  rfl

private lemma length_revFinPrefix {q : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ q), (revFinPrefix m hm).length = m
  | 0, _ => rfl
  | m + 1, hm => by simp [revFinPrefix, length_revFinPrefix m (Nat.le_of_succ_le hm)]

private lemma val_lt_of_mem_revFinPrefix {q : ℕ} :
    ∀ {m : ℕ} (hm : m ≤ q) {j : Fin q}, j ∈ revFinPrefix m hm → j.1 < m
  | 0, _, _, hj => by simp [revFinPrefix] at hj
  | m + 1, hm, j, hj => by
    simp only [revFinPrefix, List.mem_cons] at hj
    rcases hj with rfl | hj'
    · exact Nat.lt_succ_self m
    · exact Nat.lt_succ_of_lt (val_lt_of_mem_revFinPrefix (Nat.le_of_succ_le hm) hj')

private lemma getElem_reverse_revFinPrefix {q : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ q) (k : ℕ) (hk : k < (revFinPrefix m hm).reverse.length),
      (revFinPrefix m hm).reverse[k] = ⟨k, by
        have hlen : (revFinPrefix m hm).reverse.length = m := by
          simp [length_revFinPrefix]
        omega⟩
  | 0, hm, k, hk => by simp [revFinPrefix] at hk
  | m + 1, hm, k, hk => by
    have hm' : m ≤ q := Nat.le_of_succ_le hm
    have hlen : (revFinPrefix m hm').reverse.length = m := by simp [length_revFinPrefix]
    simp only [revFinPrefix, List.reverse_cons] at hk ⊢
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa [hlen] using hk)) with hlt | rfl
    · rw [List.getElem_append_left (by omega)]
      exact getElem_reverse_revFinPrefix m hm' k (by omega)
    · rw [List.getElem_append_right (by omega)]
      simp [hlen]

private lemma revFinPrefix_self_eq_reverse_ofFn (q : ℕ) :
    revFinPrefix q le_rfl = (List.ofFn (id : Fin q → Fin q)).reverse := by
  rw [← List.reverse_inj, List.reverse_reverse]
  refine List.ext_getElem ?_ fun k hk₁ hk₂ ↦ ?_
  · simp [length_revFinPrefix]
  · rw [getElem_reverse_revFinPrefix q le_rfl k hk₁, List.getElem_ofFn]
    rfl

private lemma pairwise_filterMap_of_pairwise {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    {f : α → Option β} {l : List α} (hl : l.Pairwise R)
    (hRS : ∀ {a₁ a₂ b₁ b₂}, R a₁ a₂ → f a₁ = some b₁ → f a₂ = some b₂ → S b₁ b₂) :
    (l.filterMap f).Pairwise S := by
  induction hl with
  | nil => simp
  | @cons a tl ha _ ih =>
    simp only [List.filterMap_cons]
    cases hfa : f a with
    | none => exact ih
    | some b =>
      refine List.Pairwise.cons (fun b' hb' ↦ ?_) ih
      obtain ⟨a', ha', hfa'⟩ := List.mem_filterMap.mp hb'
      exact hRS (ha a' ha') hfa hfa'

private lemma eq_of_pairwise_lt_of_perm {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁.Perm l₂ → l₁ = l₂
  | [], _, _, _, hp => hp.nil_eq
  | _ :: _, [], _, _, hp => absurd hp.symm.nil_eq (by simp)
  | x :: xs, y :: ys, h₁, h₂, hp => by
    obtain ⟨hx_lt, hxs⟩ := List.pairwise_cons.mp h₁
    obtain ⟨hy_lt, hys⟩ := List.pairwise_cons.mp h₂
    have hxy : x = y := by
      have hx_mem : x ∈ y :: ys := hp.subset (List.mem_cons_self ..)
      have hy_mem : y ∈ x :: xs := hp.symm.subset (List.mem_cons_self ..)
      rcases List.mem_cons.mp hx_mem with rfl | hxy'
      · rfl
      · rcases List.mem_cons.mp hy_mem with rfl | hyx'
        · rfl
        · exact absurd (lt_trans (hy_lt x hxy') (hx_lt y hyx')) (lt_irrefl y)
    subst hxy
    exact congrArg (x :: ·) (eq_of_pairwise_lt_of_perm hxs hys hp.cons_inv)

private lemma filterMap_inl_ofFn_eq_finRange {p q : ℕ} (σ : Fin (p + q) ≃ Fin p ⊕ Fin q)
    (hmono : ∀ i₁ i₂ : Fin p, i₁ < i₂ → σ.symm (.inl i₁) < σ.symm (.inl i₂)) :
    (List.ofFn σ).filterMap (Sum.elim some (fun _ ↦ none)) = List.finRange p := by
  let f : Fin (p + q) → Option (Fin p) := fun r ↦ Sum.elim some (fun _ ↦ none) (σ r)
  have hmap : (List.ofFn σ).filterMap (Sum.elim some (fun _ ↦ none)) =
      (List.finRange (p + q)).filterMap f := by
    rw [List.ofFn_eq_map, List.filterMap_map]
    rfl
  rw [hmap]
  have hpw₁ : ((List.finRange (p + q)).filterMap f).Pairwise (· < ·) := by
    refine pairwise_filterMap_of_pairwise (List.pairwise_lt_finRange (p + q)) ?_
    intro r₁ r₂ i₁ i₂ hr hf₁ hf₂
    have hσ₁ : σ r₁ = .inl i₁ := by
      rcases h : σ r₁ with x | y
      · simp only [f, h, Sum.elim_inl, Option.some.injEq] at hf₁
        exact congrArg Sum.inl hf₁
      · simp [f, h] at hf₁
    have hσ₂ : σ r₂ = .inl i₂ := by
      rcases h : σ r₂ with x | y
      · simp only [f, h, Sum.elim_inl, Option.some.injEq] at hf₂
        exact congrArg Sum.inl hf₂
      · simp [f, h] at hf₂
    have hr₁ : r₁ = σ.symm (.inl i₁) := σ.eq_symm_apply.mpr hσ₁
    have hr₂ : r₂ = σ.symm (.inl i₂) := σ.eq_symm_apply.mpr hσ₂
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact hlt
    · exact absurd (hr₁.trans hr₂.symm) hr.ne
    · exact absurd (lt_trans hr (hr₂ ▸ hr₁ ▸ hmono i₂ i₁ hgt)) (lt_irrefl r₁)
  have hpw₂ : (List.finRange p).Pairwise (· < ·) := List.pairwise_lt_finRange p
  have hn₁ : ((List.finRange (p + q)).filterMap f).Nodup := hpw₁.imp ne_of_lt
  have hn₂ : (List.finRange p).Nodup := List.nodup_finRange p
  refine eq_of_pairwise_lt_of_perm hpw₁ hpw₂ ((List.perm_ext_iff_of_nodup hn₁ hn₂).mpr fun i ↦ ?_)
  simp only [List.mem_finRange, iff_true, List.mem_filterMap]
  exact ⟨σ.symm (.inl i), trivial, by simp [f]⟩

private lemma nodup_filterMap_of_inj {α β : Type*} {f : α → Option β}
    (hf : ∀ {a₁ a₂ b}, f a₁ = some b → f a₂ = some b → a₁ = a₂) :
    ∀ {l : List α}, l.Nodup → (l.filterMap f).Nodup
  | [], _ => by simp
  | a :: tl, hl => by
    obtain ⟨ha, htl⟩ := List.nodup_cons.mp hl
    simp only [List.filterMap_cons]
    cases hfa : f a with
    | none => exact nodup_filterMap_of_inj hf htl
    | some b =>
      refine List.nodup_cons.mpr ⟨fun hb ↦ ?_, nodup_filterMap_of_inj hf htl⟩
      obtain ⟨a', ha', hfa'⟩ := List.mem_filterMap.mp hb
      exact ha (hf hfa hfa' ▸ ha')

end CombinatorialHelpers

/-! ### Cyclic word and single-letter commutation helpers -/

section WordHelpers

variable {G : Type*} [Group G]

private lemma isCommutatorProduct_one_commutatorElement (x y : G) :
    IsCommutatorProduct 1 ⁅x, y⁆ :=
  isCommutatorProduct_one_iff_mem_commutatorSet.mpr ⟨x, y, rfl⟩

/-- Moving a letter `y` across a prefix list `X` to the front of `X ++ y :: Z` left-multiplies the
list product by the commutator `⁅y, X.prod⁆`. -/
theorem list_prod_cons_append_eq (y : G) (X Z : List G) :
    (y :: (X ++ Z)).prod = ⁅y, X.prod⁆ * (X ++ y :: Z).prod := by
  simp only [List.prod_cons, List.prod_append, commutatorElement_def]
  group

/-- Moving a single letter across a prefix to the front of a word increases the commutator-product
count by at most `1`. -/
theorem isCommutatorProduct_cons_append {k : ℕ} {y : G} {X Z : List G}
    (h : IsCommutatorProduct k (X ++ y :: Z).prod) :
    IsCommutatorProduct (k + 1) (y :: (X ++ Z)).prod := by
  rw [list_prod_cons_append_eq, Nat.add_comm]
  exact (isCommutatorProduct_one_commutatorElement y X.prod).mul h

/-- Moving a letter `y` across a suffix list `Z` to the back of `X ++ y :: Z` right-multiplies the
list product by the commutator `⁅Z.prod⁻¹, y⁻¹⁆`. -/
theorem list_prod_append_singleton_eq (y : G) (X Z : List G) :
    (X ++ Z ++ [y]).prod = (X ++ y :: Z).prod * ⁅Z.prod⁻¹, y⁻¹⁆ := by
  simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, commutatorElement_def]
  group

/-- Moving a single letter across a suffix to the back of a word increases the commutator-product
count by at most `1`. -/
theorem isCommutatorProduct_append_singleton {k : ℕ} {y : G} {X Z : List G}
    (h : IsCommutatorProduct k (X ++ y :: Z).prod) :
    IsCommutatorProduct (k + 1) (X ++ Z ++ [y]).prod := by
  rw [list_prod_append_singleton_eq]
  exact h.mul (isCommutatorProduct_one_commutatorElement Z.prod⁻¹ y⁻¹)

/-- Cyclically rotating a group word whose product is `1` preserves the unit product. -/
theorem list_prod_append_comm_of_prod_eq_one {L₁ L₂ : List G} (h : (L₁ ++ L₂).prod = 1) :
    (L₂ ++ L₁).prod = 1 := by
  rw [List.prod_append] at h ⊢
  calc L₂.prod * L₁.prod
      = L₁.prod⁻¹ * (L₁.prod * L₂.prod) * L₁.prod := by group
    _ = 1 := by rw [h]; group

/-- Conjugating a product of `k` commutators by `x⁻¹` on the left (`x⁻¹ * g * x`) preserves the
commutator count. -/
theorem IsCommutatorProduct.conj_inv {k : ℕ} {g : G} (h : IsCommutatorProduct k g) (x : G) :
    IsCommutatorProduct k (x⁻¹ * g * x) := by
  simpa using h.conj x⁻¹

/-- Conjugation by `x` preserves `Group.IsCommutatorProduct`. -/
@[scoped simp]
theorem isCommutatorProduct_conj_iff (x : G) {k : ℕ} {g : G} :
    IsCommutatorProduct k (x * g * x⁻¹) ↔ IsCommutatorProduct k g :=
  ⟨fun h ↦ by simpa [mul_assoc] using IsCommutatorProduct.conj_inv h x, fun h ↦ h.conj x⟩

/-- Inverse conjugation `x⁻¹ * g * x` preserves `Group.IsCommutatorProduct`. -/
@[scoped simp]
theorem isCommutatorProduct_conj_inv_iff (x : G) {k : ℕ} {g : G} :
    IsCommutatorProduct k (x⁻¹ * g * x) ↔ IsCommutatorProduct k g :=
  ⟨fun h ↦ by simpa [mul_assoc] using h.conj x, fun h ↦ IsCommutatorProduct.conj_inv h x⟩

private lemma list_map_inv_prod_inv (l : List G) :
    ((l.map Inv.inv).prod)⁻¹ = l.reverse.prod := by
  induction l with
  | nil => simp
  | cons g tl ih =>
    simp only [List.map_cons, List.prod_cons, mul_inv_rev, inv_inv, ih, List.reverse_cons,
      List.prod_append, List.prod_nil, mul_one]

private lemma list_reverse_prod_inv (l : List G) :
    l.reverse.prod⁻¹ = (l.map Inv.inv).prod := by
  rw [← list_map_inv_prod_inv, inv_inv]

/-! ### Interleaved words with unit product -/

private lemma pull_revFinPrefix_front {q : ℕ} (b : Fin q → G)
    {W' R₀ : List (G ⊕ Fin q)} (hq : 1 ≤ q)
    (hW' : W' = .inr ⟨0, hq⟩ :: R₀)
    (hW'_mem : ∀ j : Fin q, .inr j ∈ W')
    (hW'_prod : (W'.map (Sum.elim id b)).prod = 1) :
    ∀ (m : ℕ), 1 ≤ m → ∀ (hm₂ : m ≤ q),
      ∃ R : List (G ⊕ Fin q),
        ((revFinPrefix m hm₂).map Sum.inr ++ R).Perm W' ∧
          R.filterMap projLeftVal = R₀.filterMap projLeftVal ∧
          IsCommutatorProduct (m - 1)
            ((((revFinPrefix m hm₂).map Sum.inr ++ R).map (Sum.elim id b)).prod)
  | 0, hm₁, _ => absurd hm₁ (by omega)
  | 1, _, hm₂ => by
    refine ⟨R₀, ?_, rfl, ?_⟩
    · simp [revFinPrefix, hW']
    · simp [revFinPrefix, ← hW', hW'_prod]
  | m + 2, _, hm₂ => by
    have hm_le : m + 1 ≤ q := Nat.le_of_succ_le hm₂
    obtain ⟨R, hperm, hL, hcl⟩ :=
      pull_revFinPrefix_front b hq hW' hW'_mem hW'_prod (m + 1) (by omega) hm_le
    let jm : Fin q := ⟨m + 1, hm₂⟩
    have hnot_pref : (.inr jm : G ⊕ Fin q) ∉ (revFinPrefix (m + 1) hm_le).map Sum.inr := by
      intro hmem
      simp only [List.mem_map, Sum.inr.injEq, exists_eq_right] at hmem
      exact Nat.lt_irrefl (m + 1) (val_lt_of_mem_revFinPrefix hm_le hmem)
    have hin_all : (.inr jm : G ⊕ Fin q) ∈ (revFinPrefix (m + 1) hm_le).map Sum.inr ++ R :=
      hperm.mem_iff.mpr (hW'_mem jm)
    have hin_R : (.inr jm : G ⊕ Fin q) ∈ R :=
      (List.mem_append.mp hin_all).resolve_left hnot_pref
    obtain ⟨R₁, R₂, rfl⟩ := List.append_of_mem hin_R
    refine ⟨R₁ ++ R₂, ?_, ?_, ?_⟩
    · rw [revFinPrefix_succ (m + 1) hm₂, List.map_cons, List.cons_append]
      have hmid :
          (revFinPrefix (m + 1) hm_le).map Sum.inr ++ (R₁ ++ .inr jm :: R₂) =
            ((revFinPrefix (m + 1) hm_le).map Sum.inr ++ R₁) ++ .inr jm :: R₂ := by
        simp [List.append_assoc]
      rw [hmid] at hperm
      have hreassoc :
          (revFinPrefix (m + 1) hm_le).map Sum.inr ++ (R₁ ++ R₂) =
            ((revFinPrefix (m + 1) hm_le).map Sum.inr ++ R₁) ++ R₂ := by
        simp [List.append_assoc]
      rw [hreassoc]
      exact List.perm_middle.symm.trans hperm
    · rw [List.filterMap_append, List.filterMap_cons] at hL
      rw [List.filterMap_append]
      exact hL
    · rw [revFinPrefix_succ (m + 1) hm₂, List.map_cons, List.cons_append, List.map_cons]
      have hcl' :
          IsCommutatorProduct m
            ((((revFinPrefix (m + 1) hm_le).map Sum.inr ++ R₁).map (Sum.elim id b)) ++
              b jm :: R₂.map (Sum.elim id b)).prod := by
        simpa [List.append_assoc] using hcl
      have hstep := isCommutatorProduct_cons_append hcl'
      simpa [List.append_assoc] using hstep

private lemma exists_conj_isCommutatorProduct_of_sum_list {q : ℕ} (hq : 1 ≤ q)
    (b : Fin q → G) (W : List (G ⊕ Fin q))
    (hR_nodup : (W.filterMap projRightFin).Nodup)
    (hR_mem : ∀ j : Fin q, .inr j ∈ W)
    (hprod : (W.map (Sum.elim id b)).prod = 1) :
    ∃ x : G, IsCommutatorProduct (q - 1)
      (((List.ofFn fun j : Fin q ↦ (b j)⁻¹).prod)⁻¹ *
        (x * (W.filterMap projLeftVal).prod * x⁻¹)) := by
  let j₀ : Fin q := ⟨0, hq⟩
  obtain ⟨W₁, W₂, rfl⟩ := List.append_of_mem (hR_mem j₀)
  let R₀ : List (G ⊕ Fin q) := W₂ ++ W₁
  let W' : List (G ⊕ Fin q) := .inr j₀ :: R₀
  have hW'_perm : W'.Perm (W₁ ++ .inr j₀ :: W₂) := by
    change (.inr j₀ :: W₂ ++ W₁).Perm (W₁ ++ .inr j₀ :: W₂)
    exact List.perm_append_comm
  have hW'_mem : ∀ j : Fin q, .inr j ∈ W' := fun j ↦ hW'_perm.mem_iff.mpr (hR_mem j)
  have hW'_R_nodup : (W'.filterMap projRightFin).Nodup :=
    (hW'_perm.filterMap projRightFin).nodup_iff.mpr hR_nodup
  have hW'_prod : (W'.map (Sum.elim id b)).prod = 1 := by
    change (((.inr j₀ :: W₂) ++ W₁).map (Sum.elim id b)).prod = 1
    rw [List.map_append]
    refine list_prod_append_comm_of_prod_eq_one ?_
    simpa [List.map_append] using hprod
  obtain ⟨R, hperm, hL, hcl⟩ :=
    pull_revFinPrefix_front b hq rfl hW'_mem hW'_prod q hq le_rfl
  have hR_right_nil : R.filterMap projRightFin = [] := by
    have hpR := hperm.filterMap projRightFin
    rw [List.filterMap_append, filterMap_projRightFin_map_inr] at hpR
    have hcard : ((.inr j₀ :: R₀ : List (G ⊕ Fin q)).filterMap projRightFin).length ≤ q := by
      simpa [W'] using hW'_R_nodup.length_le_card
    have hlen_eq :
        (revFinPrefix q le_rfl ++ R.filterMap projRightFin).length =
          ((.inr j₀ :: R₀ : List (G ⊕ Fin q)).filterMap projRightFin).length :=
      hpR.length_eq
    rw [List.length_append, length_revFinPrefix] at hlen_eq
    exact List.length_eq_zero_iff.mp (by omega)
  have hR_map : R.map (Sum.elim id b) = R₀.filterMap projLeftVal :=
    (map_eval_eq_filterMap_projLeftVal b hR_right_nil).trans hL
  have hpref_prod :
      (((revFinPrefix q le_rfl).map Sum.inr).map (Sum.elim id b)).prod =
        ((List.ofFn fun j : Fin q ↦ (b j)⁻¹).prod)⁻¹ := by
    have hfn : (List.ofFn fun j : Fin q ↦ (b j)⁻¹) = (List.ofFn b).map Inv.inv := by
      simp [List.ofFn_eq_map]
    rw [hfn, list_map_inv_prod_inv, revFinPrefix_self_eq_reverse_ofFn]
    simp [List.map_reverse, List.ofFn_eq_map]
  refine ⟨(W₂.filterMap projLeftVal).prod, ?_⟩
  have hconj :
      (R₀.filterMap projLeftVal).prod =
        (W₂.filterMap projLeftVal).prod *
          ((W₁ ++ .inr j₀ :: W₂).filterMap projLeftVal).prod *
          (W₂.filterMap projLeftVal).prod⁻¹ := by
    simp only [R₀, projLeftVal, List.filterMap_append, List.filterMap_cons, Sum.elim_inr,
      List.prod_append]
    group
  rw [List.map_append, List.prod_append, hpref_prod, hR_map, hconj] at hcl
  exact hcl

/-- If a word built from each `a_i⁻¹` (`i : Fin p`, appearing in strictly increasing index order)
and each `b_j` (`j : Fin q`, `1 ≤ q`) once has group product `1`, then the inverse of
`b_0⁻¹ ⋯ b_{q - 1}⁻¹` multiplied on the right by a conjugate of `a_0⁻¹ ⋯ a_{p - 1}⁻¹` is a product
of `q - 1` simple commutators. -/
theorem exists_conj_isCommutatorProduct_inv_mul_of_interleaved_prod_eq_one
    {p q : ℕ} (hq : 1 ≤ q) {a : Fin p → G} {b : Fin q → G}
    {σ : Fin (p + q) ≃ Fin p ⊕ Fin q}
    (hmono : ∀ i₁ i₂ : Fin p, i₁ < i₂ → σ.symm (.inl i₁) < σ.symm (.inl i₂))
    (hprod : (List.ofFn fun r : Fin (p + q) ↦
      Sum.elim (fun i ↦ (a i)⁻¹) b (σ r)).prod = 1) :
    ∃ x : G, IsCommutatorProduct (q - 1)
      (((List.ofFn fun j : Fin q ↦ (b j)⁻¹).prod)⁻¹ *
        (x * (List.ofFn fun i : Fin p ↦ (a i)⁻¹).prod * x⁻¹)) := by
  let W : List (G ⊕ Fin q) := (List.ofFn σ).map (Sum.map (fun i ↦ (a i)⁻¹) id)
  have hR_eq :
      W.filterMap projRightFin = (List.ofFn σ).filterMap (Sum.elim (fun _ ↦ none) some) := by
    simp only [W, List.filterMap_map]
    congr 1
    ext s
    cases s <;> rfl
  have hR_nodup : (W.filterMap projRightFin).Nodup := by
    rw [hR_eq]
    refine nodup_filterMap_of_inj ?_ (List.nodup_ofFn.mpr σ.injective)
    intro s₁ s₂ j hs₁ hs₂
    cases s₁ <;> cases s₂ <;> simp at hs₁ hs₂
    exact congrArg Sum.inr (hs₁.trans hs₂.symm)
  have hR_mem : ∀ j : Fin q, .inr j ∈ W := by
    intro j
    simp only [W, List.mem_map]
    exact ⟨.inr j, List.mem_ofFn.mpr ⟨σ.symm (.inr j), by simp⟩, rfl⟩
  have hW_prod : (W.map (Sum.elim id b)).prod = 1 := by
    have hmap : W.map (Sum.elim id b) =
        List.ofFn (fun r : Fin (p + q) ↦ Sum.elim (fun i ↦ (a i)⁻¹) b (σ r)) := by
      simp only [W, List.map_map, List.ofFn_eq_map]
      congr 1
      ext r
      dsimp only [Function.comp_apply]
      cases σ r <;> rfl
    rwa [hmap]
  have hL_eq : W.filterMap projLeftVal = List.ofFn (fun i : Fin p ↦ (a i)⁻¹) := by
    rw [filterMap_projLeftVal_map_sumMap, filterMap_inl_ofFn_eq_finRange σ hmono,
      List.ofFn_eq_map]
  simpa only [hL_eq] using
    exists_conj_isCommutatorProduct_of_sum_list hq b W hR_nodup hR_mem hW_prod

/-- Under an interleaved unit-product word in `a_i⁻¹` (`i : Fin p`, in increasing index order) and
`b_j` (`j : Fin q`, `1 ≤ q`), if `a_0⁻¹ ⋯ a_{p - 1}⁻¹` is a product of `k` commutators, then
`b_0⁻¹ ⋯ b_{q - 1}⁻¹` is a product of `k + (q - 1)` commutators. -/
theorem isCommutatorProduct_of_interleaved_prod_eq_one
    {p q k : ℕ} (hq : 1 ≤ q) {a : Fin p → G} {b : Fin q → G}
    {σ : Fin (p + q) ≃ Fin p ⊕ Fin q}
    (hmono : ∀ i₁ i₂ : Fin p, i₁ < i₂ → σ.symm (.inl i₁) < σ.symm (.inl i₂))
    (hprod : (List.ofFn fun r : Fin (p + q) ↦
      Sum.elim (fun i ↦ (a i)⁻¹) b (σ r)).prod = 1)
    (hk : IsCommutatorProduct k (List.ofFn fun i : Fin p ↦ (a i)⁻¹).prod) :
    IsCommutatorProduct (k + (q - 1)) (List.ofFn fun j : Fin q ↦ (b j)⁻¹).prod := by
  obtain ⟨x, hx⟩ :=
    exists_conj_isCommutatorProduct_inv_mul_of_interleaved_prod_eq_one hq hmono hprod
  have hmul := (hk.conj x).mul hx.inv
  have heq :
      (x * (List.ofFn fun i : Fin p ↦ (a i)⁻¹).prod * x⁻¹) *
        (((List.ofFn fun j : Fin q ↦ (b j)⁻¹).prod)⁻¹ *
          (x * (List.ofFn fun i : Fin p ↦ (a i)⁻¹).prod * x⁻¹))⁻¹ =
        (List.ofFn fun j : Fin q ↦ (b j)⁻¹).prod := by
    group
  rwa [heq] at hmul

/-- Under an interleaved unit-product word in `a_i⁻¹` (`i : Fin p`, in increasing index order) and
`b_j` (`j : Fin q`, `1 ≤ q`), `a_0⁻¹ ⋯ a_{p - 1}⁻¹` lies in `_root_.commutator G` if and only if
`b_0⁻¹ ⋯ b_{q - 1}⁻¹` lies in `_root_.commutator G`. -/
theorem mem_commutator_iff_of_interleaved_prod_eq_one
    {p q : ℕ} (hq : 1 ≤ q) {a : Fin p → G} {b : Fin q → G}
    {σ : Fin (p + q) ≃ Fin p ⊕ Fin q}
    (hmono : ∀ i₁ i₂ : Fin p, i₁ < i₂ → σ.symm (.inl i₁) < σ.symm (.inl i₂))
    (hprod : (List.ofFn fun r : Fin (p + q) ↦
      Sum.elim (fun i ↦ (a i)⁻¹) b (σ r)).prod = 1) :
    (List.ofFn fun i : Fin p ↦ (a i)⁻¹).prod ∈ _root_.commutator G ↔
      (List.ofFn fun j : Fin q ↦ (b j)⁻¹).prod ∈ _root_.commutator G := by
  obtain ⟨x, hx⟩ :=
    exists_conj_isCommutatorProduct_inv_mul_of_interleaved_prod_eq_one hq hmono hprod
  refine ⟨fun ha ↦ ?_, fun hb ↦ ?_⟩
  · obtain ⟨k, hk⟩ := mem_commutator_iff_exists_isCommutatorProduct.mp ha
    exact (isCommutatorProduct_of_interleaved_prod_eq_one hq hmono hprod hk).mem_commutator
  · obtain ⟨k, hk⟩ := mem_commutator_iff_exists_isCommutatorProduct.mp hb
    have hmul := IsCommutatorProduct.conj_inv (hk.mul hx) x
    have heq :
        x⁻¹ * ((List.ofFn fun j : Fin q ↦ (b j)⁻¹).prod *
          (((List.ofFn fun j : Fin q ↦ (b j)⁻¹).prod)⁻¹ *
            (x * (List.ofFn fun i : Fin p ↦ (a i)⁻¹).prod * x⁻¹))) * x =
          (List.ofFn fun i : Fin p ↦ (a i)⁻¹).prod := by
      group
    rw [heq] at hmul
    exact hmul.mem_commutator

/-- Under an interleaved unit-product word in `a_i⁻¹` (`i : Fin p`, in increasing index order) and
`b_j` (`j : Fin q`, `1 ≤ q`), if at least one of `a_0⁻¹ ⋯ a_{p - 1}⁻¹` and `b_0⁻¹ ⋯ b_{q - 1}⁻¹`
belongs to `_root_.commutator G`, then both belong to `_root_.commutator G`. -/
theorem mem_commutator_and_of_interleaved_prod_eq_one
    {p q : ℕ} (hq : 1 ≤ q) {a : Fin p → G} {b : Fin q → G}
    {σ : Fin (p + q) ≃ Fin p ⊕ Fin q}
    (hmono : ∀ i₁ i₂ : Fin p, i₁ < i₂ → σ.symm (.inl i₁) < σ.symm (.inl i₂))
    (hprod : (List.ofFn fun r : Fin (p + q) ↦
      Sum.elim (fun i ↦ (a i)⁻¹) b (σ r)).prod = 1)
    (hcomm : (List.ofFn fun i : Fin p ↦ (a i)⁻¹).prod ∈ _root_.commutator G ∨
      (List.ofFn fun j : Fin q ↦ (b j)⁻¹).prod ∈ _root_.commutator G) :
    (List.ofFn fun i : Fin p ↦ (a i)⁻¹).prod ∈ _root_.commutator G ∧
      (List.ofFn fun j : Fin q ↦ (b j)⁻¹).prod ∈ _root_.commutator G := by
  have hiff := mem_commutator_iff_of_interleaved_prod_eq_one hq hmono hprod
  rcases hcomm with ha | hb
  · exact ⟨ha, hiff.mp ha⟩
  · exact ⟨hiff.mpr hb, hb⟩

/-- Under an interleaved unit-product word in `a_i⁻¹` (`i : Fin p`, in increasing index order) and
`b_j` (`j : Fin q`, `1 ≤ q`), if either `a = a_0⁻¹ ⋯ a_{p - 1}⁻¹` or `b = b_0⁻¹ ⋯ b_{q - 1}⁻¹`
lies in `_root_.commutator G`, then `commutatorLength b ≤ commutatorLength a + (q - 1)`. -/
theorem commutatorLength_le_of_interleaved_prod_eq_one
    {p q : ℕ} (hq : 1 ≤ q) {a : Fin p → G} {b : Fin q → G}
    {σ : Fin (p + q) ≃ Fin p ⊕ Fin q}
    (hmono : ∀ i₁ i₂ : Fin p, i₁ < i₂ → σ.symm (.inl i₁) < σ.symm (.inl i₂))
    (hprod : (List.ofFn fun r : Fin (p + q) ↦
      Sum.elim (fun i ↦ (a i)⁻¹) b (σ r)).prod = 1)
    (hcomm : (List.ofFn fun i : Fin p ↦ (a i)⁻¹).prod ∈ _root_.commutator G ∨
      (List.ofFn fun j : Fin q ↦ (b j)⁻¹).prod ∈ _root_.commutator G) :
    commutatorLength
        ⟨(List.ofFn fun j : Fin q ↦ (b j)⁻¹).prod,
          (mem_commutator_and_of_interleaved_prod_eq_one hq hmono hprod hcomm).2⟩ ≤
      commutatorLength
        ⟨(List.ofFn fun i : Fin p ↦ (a i)⁻¹).prod,
          (mem_commutator_and_of_interleaved_prod_eq_one hq hmono hprod hcomm).1⟩ + (q - 1) := by
  let ha := (mem_commutator_and_of_interleaved_prod_eq_one hq hmono hprod hcomm).1
  exact commutatorLength_le_of_isCommutatorProduct
    (isCommutatorProduct_of_interleaved_prod_eq_one hq hmono hprod
      (isCommutatorProduct_commutatorLength ⟨_, ha⟩))

/-! ### List-filtering form of the interleaved word bound -/

private def tagBoolWord :
    (L : List (Bool × G)) → List (G ⊕ Fin (((L.filter fun p ↦ p.1).map Prod.snd).length))
  | [] => []
  | (false, g) :: tl => .inl g⁻¹ :: tagBoolWord tl
  | (true, _) :: tl =>
    .inr ⟨0, by simp⟩ :: (tagBoolWord tl).map (Sum.map id Fin.succ)

private lemma map_eval_tagBoolWord :
    ∀ L : List (Bool × G),
      (tagBoolWord L).map (Sum.elim id ((L.filter fun p ↦ p.1).map Prod.snd).get) =
        L.map (fun p ↦ if p.1 then p.2 else p.2⁻¹)
  | [] => rfl
  | (false, g) :: tl => congrArg (g⁻¹ :: ·) (map_eval_tagBoolWord tl)
  | (true, g) :: tl => by
    dsimp only [tagBoolWord, List.filter, List.map, Sum.elim_inr, ↓reduceIte]
    congr 1
    rw [List.map_map, ← map_eval_tagBoolWord tl]
    congr 1
    ext s
    cases s <;> rfl

private lemma filterMap_left_tagBoolWord :
    ∀ L : List (Bool × G),
      (tagBoolWord L).filterMap projLeftVal =
        (((L.filter fun p ↦ !p.1).map Prod.snd).map Inv.inv)
  | [] => rfl
  | (false, g) :: tl => congrArg (g⁻¹ :: ·) (filterMap_left_tagBoolWord tl)
  | (true, _) :: tl =>
    (filterMap_projLeftVal_map_succ (tagBoolWord tl)).trans (filterMap_left_tagBoolWord tl)

private lemma nodup_filterMap_right_tagBoolWord :
    ∀ L : List (Bool × G), ((tagBoolWord L).filterMap projRightFin).Nodup
  | [] => List.nodup_nil
  | (false, _) :: tl => nodup_filterMap_right_tagBoolWord tl
  | (true, _) :: tl => by
    dsimp only [tagBoolWord, projRightFin, List.filterMap_cons, Sum.elim_inr]
    change (⟨0, _⟩ :: ((tagBoolWord tl).map (Sum.map id Fin.succ)).filterMap projRightFin).Nodup
    rw [filterMap_projRightFin_map_succ]
    refine List.nodup_cons.mpr
      ⟨?_, (nodup_filterMap_right_tagBoolWord tl).map (Fin.succ_injective _)⟩
    intro h0
    obtain ⟨j, _, hj⟩ := List.mem_map.mp h0
    exact Fin.succ_ne_zero j hj

private lemma mem_inr_tagBoolWord :
    ∀ (L : List (Bool × G)) (j : Fin (((L.filter fun p ↦ p.1).map Prod.snd).length)),
      .inr j ∈ tagBoolWord L
  | [], j => Fin.elim0 j
  | (false, _) :: tl, j => List.mem_cons_of_mem _ (mem_inr_tagBoolWord tl j)
  | (true, _) :: tl, j =>
    Fin.cases (List.mem_cons_self ..)
      (fun j' ↦ List.mem_cons_of_mem _ (List.mem_map.mpr ⟨.inr j', mem_inr_tagBoolWord tl j', rfl⟩))
      j

/-- For any `Bool`-tagged list `L : List (Bool × G)` whose signed group product `(true, g) ↦ g`,
`(false, g) ↦ g⁻¹` equals `1`, if the `true`-sublist `bs` is nonempty (`1 ≤ bs.length`) and the
inverse product of the `false`-sublist `as` is a product of `k` commutators, then the inverse
product of `bs` is a product of `k + (bs.length - 1)` commutators. -/
theorem isCommutatorProduct_filter_true_of_prod_eq_one
    {L : List (Bool × G)} {k : ℕ}
    (hprod : (L.map fun p ↦ if p.1 then p.2 else p.2⁻¹).prod = 1)
    (hbs : 1 ≤ ((L.filter fun p ↦ p.1).map Prod.snd).length)
    (has : IsCommutatorProduct k (((L.filter fun p ↦ !p.1).map Prod.snd).map Inv.inv).prod) :
    IsCommutatorProduct
      (k + (((L.filter fun p ↦ p.1).map Prod.snd).length - 1))
      (((L.filter fun p ↦ p.1).map Prod.snd).map Inv.inv).prod := by
  let bs := (L.filter fun p ↦ p.1).map Prod.snd
  have hW_prod : ((tagBoolWord L).map (Sum.elim id bs.get)).prod = 1 := by
    rwa [map_eval_tagBoolWord]
  obtain ⟨x, hx⟩ :=
    exists_conj_isCommutatorProduct_of_sum_list hbs bs.get (tagBoolWord L)
      (nodup_filterMap_right_tagBoolWord L) (mem_inr_tagBoolWord L) hW_prod
  rw [filterMap_left_tagBoolWord] at hx
  have hbs_ofFn : (List.ofFn fun j : Fin bs.length ↦ (bs.get j)⁻¹) = bs.map Inv.inv := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp
  rw [hbs_ofFn] at hx
  have hmul := (has.conj x).mul hx.inv
  have heq :
      (x * (((L.filter fun p ↦ !p.1).map Prod.snd).map Inv.inv).prod * x⁻¹) *
        (((bs.map Inv.inv).prod)⁻¹ *
          (x * (((L.filter fun p ↦ !p.1).map Prod.snd).map Inv.inv).prod * x⁻¹))⁻¹ =
        (bs.map Inv.inv).prod := by
    group
  rwa [heq] at hmul

/-! ### Elementwise-inverted words with unit product -/

private lemma isCommutatorProduct_append_reverse :
    ∀ (M X : List G) {m : ℕ},
      IsCommutatorProduct m (X ++ M).prod →
        IsCommutatorProduct (m + (M.length - 1)) (X ++ M.reverse).prod
  | [], X, _, hm => by simpa using hm
  | [y], X, _, hm => by simpa using hm
  | y :: z :: tl, X, m, hm => by
    have hm' : IsCommutatorProduct m ((X ++ [y]) ++ (z :: tl)).prod := by
      simpa [List.append_assoc] using hm
    have hih := isCommutatorProduct_append_reverse (z :: tl) (X ++ [y]) hm'
    have hih' :
        IsCommutatorProduct (m + ((z :: tl).length - 1))
          (X ++ y :: (z :: tl).reverse).prod := by
      simpa [List.append_assoc] using hih
    have hstep := isCommutatorProduct_append_singleton hih'
    have hlen : m + ((z :: tl).length - 1) + 1 = m + ((y :: z :: tl).length - 1) := by
      simp
      omega
    rw [hlen] at hstep
    simpa [List.append_assoc] using hstep

/-- If a list `l : List G` of group elements multiplies to `1`, then the product of its
elementwise inverses `(l.map Inv.inv).prod` is a product of `l.length - 2` simple commutators. -/
theorem isCommutatorProduct_map_inv_prod_of_prod_eq_one {l : List G} (h : l.prod = 1) :
    IsCommutatorProduct (l.length - 2) (l.map Inv.inv).prod := by
  rcases l with _ | ⟨a₁, tl⟩
  · simp
  · have h0 : IsCommutatorProduct 0 ([a₁] ++ tl).prod := by
      simpa using isCommutatorProduct_zero_iff.mpr h
    have hrev := isCommutatorProduct_append_reverse tl [a₁] h0
    have hconj := IsCommutatorProduct.conj_inv hrev a₁
    have hprod_eq : a₁⁻¹ * ([a₁] ++ tl.reverse).prod * a₁ = (a₁ :: tl).reverse.prod := by
      simp only [List.singleton_append, List.prod_cons, List.reverse_cons, List.prod_append,
        List.prod_nil, mul_one]
      group
    rw [Nat.zero_add, hprod_eq] at hconj
    have hinv := hconj.inv
    rwa [list_reverse_prod_inv, show tl.length - 1 = (a₁ :: tl).length - 2 by simp] at hinv

/-- If a list `l : List G` multiplies to `1`, then `(l.map Inv.inv).prod` belongs to the commutator
subgroup `_root_.commutator G`. -/
theorem mem_commutator_map_inv_prod_of_prod_eq_one {l : List G} (h : l.prod = 1) :
    (l.map Inv.inv).prod ∈ _root_.commutator G :=
  (isCommutatorProduct_map_inv_prod_of_prod_eq_one h).mem_commutator

/-- If `a : Fin k → G` satisfies `(List.ofFn a).prod = 1`, then `(List.ofFn fun i ↦ (a i)⁻¹).prod`
is a product of `k - 2` simple commutators. -/
theorem isCommutatorProduct_prod_inv_of_prod_eq_one {k : ℕ} {a : Fin k → G}
    (h : (List.ofFn a).prod = 1) :
    IsCommutatorProduct (k - 2) (List.ofFn fun i ↦ (a i)⁻¹).prod := by
  have hfn : (List.ofFn fun i ↦ (a i)⁻¹) = (List.ofFn a).map Inv.inv := by
    simp [List.ofFn_eq_map]
  rw [hfn]
  simpa using isCommutatorProduct_map_inv_prod_of_prod_eq_one h

/-- If `a : Fin k → G` satisfies `(List.ofFn a).prod = 1`, then `(List.ofFn fun i ↦ (a i)⁻¹).prod`
belongs to `_root_.commutator G`. -/
theorem mem_commutator_prod_inv_of_prod_eq_one {k : ℕ} {a : Fin k → G}
    (h : (List.ofFn a).prod = 1) :
    (List.ofFn fun i ↦ (a i)⁻¹).prod ∈ _root_.commutator G :=
  (isCommutatorProduct_prod_inv_of_prod_eq_one h).mem_commutator

/-- If `a : Fin k → G` satisfies `(List.ofFn a).prod = 1`, then the commutator length of
`a_0⁻¹ ⋯ a_{k - 1}⁻¹` is at most `k - 2`. -/
theorem commutatorLength_prod_inv_le_of_prod_eq_one {k : ℕ} {a : Fin k → G}
    (h : (List.ofFn a).prod = 1) :
    commutatorLength
        ⟨(List.ofFn fun i ↦ (a i)⁻¹).prod, mem_commutator_prod_inv_of_prod_eq_one h⟩ ≤
      k - 2 :=
  commutatorLength_le_of_isCommutatorProduct (isCommutatorProduct_prod_inv_of_prod_eq_one h)

/-- Integer-cast form of `commutatorLength_prod_inv_le_of_prod_eq_one`: if
`(List.ofFn a).prod = 1` for `a : Fin k → G`, then `(commutatorLength (a_0⁻¹ ⋯ a_{k - 1}⁻¹) : ℤ) ≤
max 0 ((k : ℤ) - 2)`. -/
theorem natCast_commutatorLength_prod_inv_le_max_of_prod_eq_one {k : ℕ} {a : Fin k → G}
    (h : (List.ofFn a).prod = 1) :
    (commutatorLength
        ⟨(List.ofFn fun i ↦ (a i)⁻¹).prod, mem_commutator_prod_inv_of_prod_eq_one h⟩ : ℤ) ≤
      max 0 ((k : ℤ) - 2) := by
  have hle := commutatorLength_prod_inv_le_of_prod_eq_one h
  omega

end WordHelpers

/-! ### Non-abelian sanity check on `Equiv.Perm (Fin 3)` -/

/-- Non-vacuity witness at `k = 4` in the symmetric group `Equiv.Perm (Fin 3)`: there exist four
permutations multiplying to `1` whose elementwise-inverted product is nontrivial (`≠ 1`) and has
commutator length at most `2` (in fact `1`). -/
theorem exists_perm_fin_three_prod_eq_one_and_prod_inv_ne_one :
    ∃ a : Fin 4 → Equiv.Perm (Fin 3),
      ∃ h : (List.ofFn a).prod = 1,
        (List.ofFn fun i ↦ (a i)⁻¹).prod ≠ 1 ∧
          commutatorLength
            ⟨(List.ofFn fun i ↦ (a i)⁻¹).prod,
              mem_commutator_prod_inv_of_prod_eq_one h⟩ ≤ 2 := by
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let t : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let c : Equiv.Perm (Fin 3) := s * t
  let a : Fin 4 → Equiv.Perm (Fin 3) := ![c, c, s, s * c]
  have hprod : (List.ofFn a).prod = 1 := by
    simp only [a, c, s, t, List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, List.prod_cons, List.prod_nil]
    decide
  have hne : (List.ofFn fun i ↦ (a i)⁻¹).prod ≠ 1 := by
    simp only [a, c, s, t, List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, List.prod_cons, List.prod_nil]
    decide
  exact ⟨a, hprod, hne, commutatorLength_prod_inv_le_of_prod_eq_one hprod⟩

end Papers.arxiv_2008_11773
