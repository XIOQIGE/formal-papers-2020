module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengcheng Yang, "A Problem of Erd\"{o}s
   Concerning Lattice Cubes", arXiv:2011.15010, https://arxiv.org/abs/2011.15010. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_15010.MinorDefs

import Mathlib.Algebra.BigOperators.Fin

/-!
# Odd Middle Case: Trial Constructions and Upper Bounds

This module formalizes the Trial 1 and Trial 2 $\{0, 1\}$-matrix constructions and upper bounds on
$\alpha(k, 2k + 1)$ from Section 3.2 of Chengcheng Yang's *A Problem of Erd\"{o}s Concerning Lattice
Cubes* (`arXiv:2011.15010`), under standard Lean axioms: the reusable $3$-regular expansion block
giving $\alpha(k, 2k + 1) \le 4k + 5$, the paired-column / cyclic triple-row matrices giving
$\alpha(k, 2k + 1) \le (7k + 11) / 2$ (odd $k$) and $(7k + 12) / 2$ (even $k$), and the small-$k$
values $\alpha(2, 5) = 13$, $\alpha(3, 7) \le 16$, and $\alpha(4, 9) \le 20$.

## Main declarations

* `Papers.arxiv_2011_15010.trial1Block`, `trial1Matrix`, `alpha_odd_mid_le_four_mul_add_five`:
  $3$-regular expansion block, Trial 1 matrix, and upper bound $\alpha(k, 2k + 1) \le 4k + 5$.
* `Papers.arxiv_2011_15010.trial2OddBot`, `trial2OddMatrix`, `trial2EvenBot`, `trial2EvenMatrix`:
  Trial 2 blocks and matrices for odd and even $k$.
* `Papers.arxiv_2011_15010.alpha_odd_mid_le_seven_mul_odd`, `alpha_odd_mid_le_seven_mul_even`,
  `alpha_odd_mid_le_trial2`: Trial 2 upper bounds on $\alpha(k, 2k + 1)$.
* `Papers.arxiv_2011_15010.alpha_two_five`, `alpha_three_seven_le`, `alpha_four_nine_le`,
  `card_rowSum_eq_one_trial1Matrix_two`, `card_rowSum_eq_one_trial2EvenMatrix_four`,
  `trial2OddMatrix_three_apply`: exact evaluation $\alpha(2, 5) = 13$, upper-bound specializations
  at $k = 3, 4$, and concrete row-sum and entry evaluations at $k = 2, 3, 4$.

## Source correspondence

* `part2.tex` (lines 31--196): block $C$, matrix
  $N$, $\alpha(k, 2k + 1) \le 4k + 5$, and $\alpha(2, 5) = 13$.
* `part2.tex` (lines 198--318): matrices $L$,
  $L'$, bounds $(7k + 11) / 2$ and $(7k + 12) / 2$, and small-$k$ bounds for $k = 3, 4$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_15010

open scoped Finset Matrix

/-! ## Cyclic Expansion and Block-Assembly Helpers -/

section Helpers

private def cycSucc {m : ℕ} (hm : 1 ≤ m) : Equiv.Perm (Fin m) where
  toFun x := ⟨(x.1 + 1) % m, Nat.mod_lt _ hm⟩
  invFun x := ⟨(x.1 + m - 1) % m, Nat.mod_lt _ hm⟩
  left_inv x := by
    ext; dsimp
    by_cases hx : x.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hx, show x.1 + 1 + m - 1 = x.1 + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt x.2]
    · rw [show x.1 + 1 = m by have := x.2; omega, Nat.mod_self, Nat.zero_add,
        Nat.mod_eq_of_lt (Nat.sub_lt hm zero_lt_one)]; omega
  right_inv x := by
    ext; dsimp
    by_cases hx : x.1 = 0
    · rw [hx, Nat.zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hm zero_lt_one),
        show m - 1 + 1 = m by omega, Nat.mod_self]
    · have h1 : (x.1 + m - 1) % m = x.1 - 1 := by
        rw [show x.1 + m - 1 = (x.1 - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by have := x.2; omega)]
      rw [h1, show x.1 - 1 + 1 = x.1 by omega, Nat.mod_eq_of_lt x.2]

private lemma cycSucc_eq_iff {m : ℕ} (hm : 1 ≤ m) (t u : Fin m) :
    u = cycSucc hm t ↔ (t.1 + 1 < m ∧ u.1 = t.1 + 1) ∨ (t.1 + 1 = m ∧ u.1 = 0) := by
  rw [Fin.ext_iff]; dsimp [cycSucc]
  by_cases h : t.1 + 1 < m
  · rw [Nat.mod_eq_of_lt h]; have hne : t.1 + 1 ≠ m := by omega
    simp [h, hne]
  · rw [show t.1 + 1 = m by have := t.2; omega, Nat.mod_self]; simp

private lemma cycPred_last_one {p : ℕ} (hp : 3 ≤ p) :
    (cycSucc (m := p) (by omega)).symm ⟨p - 1, by omega⟩ = ⟨p - 2, by omega⟩ := by
  apply (cycSucc (m := p) (by omega)).injective; rw [Equiv.apply_symm_apply]
  exact (cycSucc_eq_iff (m := p) (by omega) ⟨p - 2, by omega⟩ ⟨p - 1, by omega⟩).mpr
    (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)

private lemma cycPred_last_two {p : ℕ} (hp : 3 ≤ p) :
    (cycSucc (m := p) (by omega)).symm ((cycSucc (m := p) (by omega)).symm ⟨p - 1, by omega⟩) =
      ⟨p - 3, by omega⟩ := by
  rw [cycPred_last_one hp]; apply (cycSucc (m := p) (by omega)).injective
  rw [Equiv.apply_symm_apply]
  exact (cycSucc_eq_iff (m := p) (by omega) ⟨p - 3, by omega⟩ ⟨p - 2, by omega⟩).mpr
    (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)

private lemma cycSucc_iterate_val {m : ℕ} (hm : 1 ≤ m) (t : ℕ) (x : Fin m) :
    ((cycSucc hm)^[t] x).1 = (x.1 + t) % m := by
  induction t generalizing x with
  | zero => simp [Nat.mod_eq_of_lt x.2]
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih]; dsimp [cycSucc]
    rw [Nat.mod_add_mod, show x.1 + 1 + t = x.1 + (t + 1) by omega]

private lemma card_union_image_cycSucc_ge {m : ℕ} (hm : 1 ≤ m) {X : Finset (Fin m)}
    (hXpos : 1 ≤ #X) (hXlt : #X < m) : #X + 1 ≤ #(X ∪ X.image (cycSucc hm)) := by
  by_contra! hle
  have heq : X ∪ X.image (cycSucc hm) = X :=
    (Finset.eq_of_subset_of_card_le Finset.subset_union_left (Nat.lt_succ_iff.mp hle)).symm
  have hclosed : ∀ x ∈ X, cycSucc hm x ∈ X := fun x hx ↦
    heq ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
  have hiter : ∀ (t : ℕ) {x : Fin m}, x ∈ X → (cycSucc hm)^[t] x ∈ X := fun t ↦ by
    induction t with
    | zero => exact fun h ↦ h
    | succ t ih => exact fun h ↦ Function.iterate_succ_apply _ t _ ▸ ih (hclosed _ h)
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hXpos
  have hall : X = Finset.univ := by
    ext y; simp only [Finset.mem_univ, iff_true]
    have hval : (cycSucc hm)^[y.1 + m - x₀.1] x₀ = y := by
      ext; rw [cycSucc_iterate_val, show x₀.1 + (y.1 + m - x₀.1) = y.1 + m by have := x₀.2; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt y.2]
    exact hval ▸ hiter _ hx₀
  rw [hall, Finset.card_fin] at hXlt; exact lt_irrefl m hXlt

private lemma card_union_image_cycPred_ge {m : ℕ} (hm : 1 ≤ m) {X : Finset (Fin m)}
    (hXpos : 1 ≤ #X) (hXlt : #X < m) : #X + 1 ≤ #(X ∪ X.image (cycSucc hm).symm) := by
  let σ := cycSucc hm
  have himg : (X ∪ X.image σ.symm).image σ = X.image σ ∪ X := by
    simp [Finset.image_union, Finset.image_image]
  calc #X + 1 ≤ #(X ∪ X.image σ) := card_union_image_cycSucc_ge hm hXpos hXlt
    _ = #(X.image σ ∪ X) := by rw [Finset.union_comm]
    _ = #((X ∪ X.image σ.symm).image σ) := himg.symm ▸ rfl
    _ = #(X ∪ X.image σ.symm) := Finset.card_image_of_injective _ σ.injective

private lemma card_union_cycSucc_two_ge {m : ℕ} (hm : 2 ≤ m) {S : Finset (Fin m)}
    (hSpos : 1 ≤ #S) (hSle : #S ≤ m - 2) :
    #S + 2 ≤ #(S ∪ S.image (cycSucc (by omega)) ∪
      S.image (fun x ↦ cycSucc (by omega) (cycSucc (by omega) x))) := by
  let σ := cycSucc (by omega : 1 ≤ m); let A := S ∪ S.image σ
  have hA1 : #S + 1 ≤ #A := card_union_image_cycSucc_ge (by omega) hSpos (by omega)
  have hunion : A ∪ A.image σ = S ∪ S.image σ ∪ S.image (fun x ↦ σ (σ x)) := by
    ext y; simp only [A, Finset.mem_union, Finset.mem_image]
    exact ⟨fun h ↦ by
        rcases h with (hy | hy) | ⟨x, hx | ⟨z, hz, rfl⟩, rfl⟩
        exacts [Or.inl (Or.inl hy), Or.inl (Or.inr hy), Or.inl (Or.inr ⟨x, hx, rfl⟩),
          Or.inr ⟨z, hz, rfl⟩],
      fun h ↦ by
        rcases h with (hy | ⟨x, hx, rfl⟩) | ⟨z, hz, rfl⟩
        exacts [Or.inl (Or.inl hy), Or.inl (Or.inr ⟨x, hx, rfl⟩),
          Or.inr ⟨σ z, Or.inr ⟨z, hz, rfl⟩, rfl⟩]⟩
  rw [← hunion]
  by_cases hAm : m ≤ #A
  · exact (by omega : #S + 2 ≤ m).trans (hAm.trans (Finset.card_le_card Finset.subset_union_left))
  · have hA2 : #A + 1 ≤ #(A ∪ A.image σ) :=
      card_union_image_cycSucc_ge (by omega) (by omega) (by omega)
    omega

private lemma card_union_cycSucc_symm_ge {m : ℕ} (hm : 2 ≤ m) {S : Finset (Fin m)}
    (hSpos : 1 ≤ #S) (hSle : #S ≤ m - 2) :
    #S + 2 ≤ #(S ∪ S.image (cycSucc (by omega)) ∪ S.image (cycSucc (by omega)).symm) := by
  let σ := cycSucc (by omega : 1 ≤ m); let S' := S.image σ.symm
  have hcard : #S' = #S := Finset.card_image_of_injective _ σ.symm.injective
  have heq : S' ∪ S'.image σ ∪ S'.image (fun x ↦ σ (σ x)) = S ∪ S.image σ ∪ S.image σ.symm := by
    ext y; simp only [S', Finset.mem_union, Finset.mem_image]
    exact ⟨fun h ↦ by
        rcases h with (⟨a, ha, rfl⟩ | ⟨_, ⟨a, ha, rfl⟩, rfl⟩) | ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exacts [Or.inr ⟨a, ha, rfl⟩, by simpa using Or.inl (Or.inl ha),
          Or.inl (Or.inr ⟨a, ha, by simp⟩)],
      fun h ↦ by
        rcases h with (hy | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
        exacts [Or.inl (Or.inr ⟨σ.symm y, ⟨y, hy, rfl⟩, by simp⟩),
          Or.inr ⟨σ.symm a, ⟨a, ha, rfl⟩, by simp⟩, Or.inl (Or.inl ⟨a, ha, rfl⟩)]⟩
  rw [← hcard, ← heq]; exact card_union_cycSucc_two_ge hm (by omega) (by omega)

private lemma card_union_cycPred_two_ge {m : ℕ} (hm : 2 ≤ m) {S : Finset (Fin m)}
    (hSpos : 1 ≤ #S) (hSle : #S ≤ m - 2) :
    #S + 2 ≤ #(S ∪ S.image (cycSucc (by omega)).symm ∪
      S.image (fun x ↦ (cycSucc (by omega)).symm ((cycSucc (by omega)).symm x))) := by
  let σ := cycSucc (by omega : 1 ≤ m); let S' := S.image σ.symm
  have hcard : #S' = #S := Finset.card_image_of_injective _ σ.symm.injective
  have heq : S' ∪ S'.image σ ∪ S'.image σ.symm =
      S ∪ S.image σ.symm ∪ S.image (fun x ↦ σ.symm (σ.symm x)) := by
    ext y; simp only [S', Finset.mem_union, Finset.mem_image]
    exact ⟨fun h ↦ by
        rcases h with (⟨a, ha, rfl⟩ | ⟨_, ⟨a, ha, rfl⟩, rfl⟩) | ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exacts [Or.inl (Or.inr ⟨a, ha, rfl⟩), by simpa using Or.inl (Or.inl ha),
          Or.inr ⟨a, ha, rfl⟩],
      fun h ↦ by
        rcases h with (hy | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
        exacts [Or.inl (Or.inr ⟨σ.symm y, ⟨y, hy, rfl⟩, by simp⟩),
          Or.inl (Or.inl ⟨a, ha, rfl⟩), Or.inr ⟨σ.symm a, ⟨a, ha, rfl⟩, rfl⟩]⟩
  rw [← hcard, ← heq]; exact card_union_cycSucc_symm_ge hm (by omega) (by omega)

private lemma colSum_single_helper {n : ℕ} (a : Fin n) (f : Fin n → ℕ)
    (ha : f a = 1) (ho : ∀ x, x ≠ a → f x = 0) : ∑ x : Fin n, f x = 1 := by
  rw [Finset.sum_eq_single a]; exacts [ha, fun x _ hx ↦ ho x hx, by simp]

private lemma colSum_pair_helper {n : ℕ} {a b : Fin n} (hab : a ≠ b) (f : Fin n → ℕ)
    (ha : f a = 1) (hb : f b = 1) (ho : ∀ x, x ≠ a → x ≠ b → f x = 0) :
    ∑ x : Fin n, f x = 2 := by
  rw [Finset.sum_eq_add a b hab]; exacts [by omega, fun x _ hx ↦ ho x hx.1 hx.2, by simp, by simp]

private lemma sum_range_one_two (m : ℕ) :
    (∑ c ∈ Finset.range (2 * m), if c % 2 = 0 then 1 else 2) = 3 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h0 : (2 * m) % 2 = 0 := by omega
    have h1 : (2 * m + 1) % 2 = 1 := by omega
    simp [h0, h1]; omega

private lemma pair_group_cover_bound {m : ℕ} (U : Finset (Fin m)) (b : Fin m → ℕ)
    (hb : ∀ g, b g ≤ 2) :
    #(Finset.univ.filter (fun g : Fin m ↦ 1 ≤ b g)) +
      #(U ∪ Finset.univ.filter (fun g : Fin m ↦ b g = 2)) ≤
      ∑ g : Fin m, if g ∈ U then 2 else b g := by
  have hunion : U ∪ Finset.univ.filter (fun g : Fin m ↦ b g = 2) =
      Finset.univ.filter (fun g : Fin m ↦ g ∈ U ∨ b g = 2) := by ext g; simp
  rw [hunion, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  by_cases hU : g ∈ U
  · simp only [hU, true_or, ↓reduceIte]; split_ifs <;> decide
  · have hbg := hb g
    by_cases h1 : 1 ≤ b g <;> by_cases h2 : b g = 2 <;> simp [hU, h1, h2]

private def sliceFinset {n a m : ℕ} (R : Finset (Fin n)) (_ha : a + m ≤ n) : Finset (Fin m) :=
  (R.filter (fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < a + m)).attach.image
    fun x ↦ ⟨x.1.1 - a, by have := (Finset.mem_filter.mp x.2).2; omega⟩

private lemma card_sliceFinset {n a m : ℕ} (R : Finset (Fin n)) (ha : a + m ≤ n) :
    #(sliceFinset R ha) = #(R.filter (fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < a + m)) := by
  unfold sliceFinset
  rw [Finset.card_image_of_injective _ (fun x y hxy ↦ by
    ext1; apply Fin.ext
    have hx := (Finset.mem_filter.mp x.2).2; have hy := (Finset.mem_filter.mp y.2).2
    have hv := congrArg Fin.val hxy; dsimp at hv; omega), Finset.card_attach]

private lemma mem_sliceFinset_iff {n a m : ℕ} (R : Finset (Fin n)) (ha : a + m ≤ n) (x : Fin m) :
    x ∈ sliceFinset R ha ↔ (⟨a + x.1, by omega⟩ : Fin n) ∈ R := by
  unfold sliceFinset
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨i, hi, heq⟩ ↦ by
      have hiR := (Finset.mem_filter.mp hi).1; have hia := (Finset.mem_filter.mp hi).2
      have hv := congrArg Fin.val heq; dsimp at hv
      convert hiR using 1; ext; dsimp; omega,
    fun hxR ↦ ⟨⟨a + x.1, by omega⟩, Finset.mem_filter.mpr ⟨hxR, by dsimp; omega⟩,
      by ext; dsimp; omega⟩⟩

private lemma card_top_rows_le {n d : ℕ} (R : Finset (Fin n)) :
    #(R.filter (fun i : Fin n ↦ i.1 < d)) ≤ d := by
  have hsub : (R.filter (fun i : Fin n ↦ i.1 < d)).image Fin.val ⊆ Finset.range d := by
    intro y hy; rw [Finset.mem_image] at hy; obtain ⟨i, hi, rfl⟩ := hy
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  exact (Finset.card_image_of_injective _ Fin.val_injective).symm.trans_le
    ((Finset.card_le_card hsub).trans (Finset.card_range d).le)

private lemma card_partition_three {n d m t : ℕ} (hdmt : d + m + t = n) (R : Finset (Fin n)) :
    #(R.filter (fun i : Fin n ↦ i.1 < d)) +
      #(sliceFinset R (by omega : d + m ≤ n)) +
      #(sliceFinset R (by omega : (d + m) + t ≤ n)) = #R := by
  rw [card_sliceFinset, card_sliceFinset]
  have h1 := Finset.card_filter_add_card_filter_not (fun i : Fin n ↦ i.1 < d) (s := R)
  have h2 := Finset.card_filter_add_card_filter_not (fun i : Fin n ↦ i.1 < d + m)
    (s := R.filter (fun i : Fin n ↦ ¬ i.1 < d))
  have heq1 : (R.filter (fun i : Fin n ↦ ¬ i.1 < d)).filter (fun i : Fin n ↦ i.1 < d + m) =
      R.filter (fun i : Fin n ↦ d ≤ i.1 ∧ i.1 < d + m) := by
    ext i; simp only [Finset.mem_filter, not_lt, and_assoc]
  have heq2 : (R.filter (fun i : Fin n ↦ ¬ i.1 < d)).filter (fun i : Fin n ↦ ¬ i.1 < d + m) =
      R.filter (fun i : Fin n ↦ d + m ≤ i.1 ∧ i.1 < (d + m) + t) := by
    ext i; simp only [Finset.mem_filter, not_lt]
    exact ⟨fun ⟨⟨hiR, _⟩, hge⟩ ↦ ⟨hiR, hge, by have := i.2; omega⟩,
      fun ⟨hiR, hge, _⟩ ↦ ⟨⟨hiR, by omega⟩, hge⟩⟩
  rw [heq1, heq2] at h2; omega

/-- Generic three-tier block matrix: `d` diagonal ones, `m` adjacent pair-rows, and a `t × cRight`
bottom-right block `B`. -/
private def mkBlockMatrix (n d m t cRight : ℕ) (B : Matrix (Fin t) (Fin cRight) ℕ) :
    Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j ↦
    if i.1 < d then if i.1 = j.1 then 1 else 0
    else if i.1 < d + m then
      let g := i.1 - d
      if j.1 = d + 2 * g ∨ j.1 = d + 2 * g + 1 then 1 else 0
    else if j.1 < d then 0
    else if h : i.1 - (d + m) < t ∧ j.1 - d < cRight then
      B ⟨i.1 - (d + m), h.1⟩ ⟨j.1 - d, h.2⟩
    else 0

private lemma isZeroOneMatrix_mkBlockMatrix {n d m t cRight : ℕ}
    {B : Matrix (Fin t) (Fin cRight) ℕ} (hB : IsZeroOneMatrix B) :
    IsZeroOneMatrix (mkBlockMatrix n d m t cRight B) := by
  intro i j; dsimp [mkBlockMatrix]
  split_ifs <;> first | exact Or.inr rfl | exact Or.inl rfl | exact hB _ _

private lemma onesCount_mkBlockMatrix {n d m t cRight : ℕ}
    {B : Matrix (Fin t) (Fin cRight) ℕ} (hB : IsZeroOneMatrix B)
    (hdmt : d + m + t = n) (hdc : d + cRight = n) (hmc : 2 * m ≤ cRight) :
    onesCount (mkBlockMatrix n d m t cRight B) = d + 2 * m + onesCount B := by
  rw [onesCount_eq_sum_rowSum (isZeroOneMatrix_mkBlockMatrix hB)]
  let f : ℕ → ℕ := fun r ↦
    if hr : r < n then rowSum (mkBlockMatrix n d m t cRight B) ⟨r, hr⟩ else 0
  have hfeq : (∑ i : Fin n, rowSum (mkBlockMatrix n d m t cRight B) i) =
      ∑ r ∈ Finset.range n, f r := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ ↦ by simp [f, i.2]
  rw [hfeq, ← hdmt, Finset.sum_range_add, Finset.sum_range_add]
  have hs1 : (∑ r ∈ Finset.range d, f r) = d := by
    trans ∑ _r ∈ Finset.range d, 1
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr; dsimp [f]; rw [dite_eq_left (by omega), rowSum_def]
      refine colSum_single_helper ⟨r, by omega⟩ _
        (by dsimp [mkBlockMatrix]; rw [ite_eq_left hr]; simp) fun j hj ↦ by
          have hne : r ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
          dsimp [mkBlockMatrix]; rw [ite_eq_left hr]; simp [hne]
    · simp
  have hs2 : (∑ g ∈ Finset.range m, f (d + g)) = 2 * m := by
    trans ∑ _g ∈ Finset.range m, 2
    · refine Finset.sum_congr rfl fun g hg ↦ ?_
      rw [Finset.mem_range] at hg; dsimp [f]; rw [dite_eq_left (by omega), rowSum_def]
      refine colSum_pair_helper (a := ⟨d + 2 * g, by omega⟩) (b := ⟨d + 2 * g + 1, by omega⟩)
        (by simp [Fin.ext_iff]) _
        (by dsimp [mkBlockMatrix]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; simp)
        (by dsimp [mkBlockMatrix]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; simp)
        fun j hj1 hj2 ↦ by
          have h1 : j.1 ≠ d + 2 * g := fun h ↦ hj1 (Fin.ext h)
          have h2 : j.1 ≠ d + 2 * g + 1 := fun h ↦ hj2 (Fin.ext h)
          dsimp [mkBlockMatrix]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          simp [h1, h2]
    · simp [mul_comm]
  have hs3 : (∑ r ∈ Finset.range t, f (d + m + r)) = onesCount B := by
    rw [onesCount_eq_sum_rowSum hB, ← Fin.sum_univ_eq_sum_range (fun r ↦ f (d + m + r)) t]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp [f]; rw [dite_eq_left (by have := r.2; omega), rowSum_def, rowSum_def]
    let i0 : Fin n := ⟨d + m + r.1, by have := r.2; omega⟩
    let gc : ℕ → ℕ := fun c ↦ if hc : c < n then mkBlockMatrix n d m t cRight B i0 ⟨c, hc⟩ else 0
    have hgc : (∑ j : Fin n, mkBlockMatrix n d m t cRight B i0 j) = ∑ c ∈ Finset.range n, gc c := by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun j _ ↦ by simp [gc, j.2]
    rw [hgc, ← hdc, Finset.sum_range_add]
    have hgl : (∑ c ∈ Finset.range d, gc c) = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      rw [Finset.mem_range] at hc; dsimp [gc, mkBlockMatrix, i0]
      rw [dite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hc]
    have hgr : (∑ c ∈ Finset.range cRight, gc (d + c)) = ∑ j : Fin cRight, B r j := by
      rw [← Fin.sum_univ_eq_sum_range (fun c ↦ gc (d + c)) cRight]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [gc, mkBlockMatrix, i0]
      have h3 : (d + m + r.1) - (d + m) < t ∧ (d + j.1) - d < cRight := by
        have := r.2; have := j.2; omega
      rw [dite_eq_left (by have := j.2; omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), dite_eq_left h3]
      exact congrArg₂ B (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    rw [hgl, zero_add, hgr]
  rw [hs1, hs2, hs3]

private lemma mkBlockMatrix_nonnull_cols_cover {n d m t cRight : ℕ}
    {B : Matrix (Fin t) (Fin cRight) ℕ}
    (hdmt : d + m + t = n) (hdc : d + cRight = n) (hmc : 2 * m ≤ cRight)
    (R : Finset (Fin n)) (Pbot : Fin m → Fin 2 → Prop) [∀ g c, Decidable (Pbot g c)] (extra : ℕ)
    (hbot : ∀ g c, Pbot g c →
      ∃ r ∈ sliceFinset R (by omega : (d + m) + t ≤ n),
        B r ⟨2 * g.1 + c.1, by have := g.2; have := c.2; omega⟩ ≠ 0)
    (hextra : extra ≤ #(Finset.univ.filter (fun c : Fin cRight ↦
      2 * m ≤ c.1 ∧ ∃ r ∈ sliceFinset R (by omega : (d + m) + t ≤ n), B r c ≠ 0))) :
    let Rtop := R.filter (fun i : Fin n ↦ i.1 < d)
    let U := sliceFinset R (by omega : d + m ≤ n)
    let b : Fin m → ℕ := fun g ↦ (if Pbot g 0 then 1 else 0) + (if Pbot g 1 then 1 else 0)
    let H₁ := Finset.univ.filter (fun g : Fin m ↦ 1 ≤ b g)
    let H₂ := Finset.univ.filter (fun g : Fin m ↦ b g = 2)
    (#Rtop + (∑ g : Fin m, if g ∈ U then 2 else b g) + extra ≤
      #(Finset.univ.filter (fun j : Fin n ↦ ∃ i ∈ R, mkBlockMatrix n d m t cRight B i j ≠ 0))) ∧
    (#Rtop + #H₁ + #(U ∪ H₂) + extra ≤
      #(Finset.univ.filter (fun j : Fin n ↦ ∃ i ∈ R, mkBlockMatrix n d m t cRight B i j ≠ 0))) := by
  intro Rtop U b H₁ H₂
  let T := sliceFinset R (by omega : (d + m) + t ≤ n)
  let N := Finset.univ.filter (fun j : Fin n ↦ ∃ i ∈ R, mkBlockMatrix n d m t cRight B i j ≠ 0)
  let N1 := N.filter (fun j : Fin n ↦ j.1 < d)
  let N2 := N.filter (fun j : Fin n ↦ d ≤ j.1 ∧ j.1 < d + 2 * m)
  let N3 := N.filter (fun j : Fin n ↦ d + 2 * m ≤ j.1)
  have hN1 : #Rtop ≤ #N1 := Finset.card_le_card fun j hj ↦ by
    obtain ⟨hjR, hjlt⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, j, hjR, ?_⟩, hjlt⟩
    dsimp [mkBlockMatrix]; rw [ite_eq_left hjlt]; simp
  have hN2 : (∑ g : Fin m, if g ∈ U then 2 else b g) ≤ #N2 := by
    let P : Fin m × Fin 2 → Prop := fun p ↦ p.1 ∈ U ∨ Pbot p.1 p.2
    classical
    let W := Finset.univ.filter P
    let f : Fin m × Fin 2 → Fin n := fun p ↦
      ⟨d + 2 * p.1.1 + p.2.1, by have := p.1.2; have := p.2.2; omega⟩
    have hfinj : Function.Injective f := fun ⟨g₁, c₁⟩ ⟨g₂, c₂⟩ hfg ↦ by
      have hval := congrArg Fin.val hfg; dsimp [f] at hval
      have := c₁.2; have := c₂.2; ext <;> dsimp <;> omega
    have hsub : W.image f ⊆ N2 := by
      intro j hj; rw [Finset.mem_image] at hj; obtain ⟨⟨g, c⟩, hgc, rfl⟩ := hj
      rw [Finset.mem_filter] at hgc ⊢
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        by dsimp [f]; omega, by dsimp [f]; have := g.2; have := c.2; omega⟩
      rcases hgc.2 with hgU | hpb
      · refine ⟨⟨d + g.1, by have := g.2; omega⟩,
          (mem_sliceFinset_iff R (by omega : d + m ≤ n) g).mp hgU, ?_⟩
        dsimp [mkBlockMatrix, f]
        rw [ite_eq_right (by omega), ite_eq_left (by have := g.2; omega),
          ite_eq_left (by have := c.2; omega)]; decide
      · obtain ⟨r, hrT, hBr⟩ := hbot g c hpb
        refine ⟨⟨d + m + r.1, by have := r.2; omega⟩,
          (mem_sliceFinset_iff R (by omega : (d + m) + t ≤ n) r).mp hrT, ?_⟩
        dsimp [mkBlockMatrix, f]
        have h3 : (d + m + r.1) - (d + m) < t ∧ (d + 2 * g.1 + c.1) - d < cRight := by
          have := r.2; have := g.2; have := c.2; omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          dite_eq_left h3, show B ⟨(d + m + r.1) - (d + m), h3.1⟩ ⟨(d + 2 * g.1 + c.1) - d, h3.2⟩ =
            B r ⟨2 * g.1 + c.1, by have := g.2; have := c.2; omega⟩ from
            congrArg₂ B (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))]
        exact hBr
    have hWcard : #W = ∑ g : Fin m, if g ∈ U then 2 else b g := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Fin.sum_univ_two]
      by_cases hU : g ∈ U <;> by_cases h0 : Pbot g 0 <;> by_cases h1 : Pbot g 1 <;>
        simp [b, hU, h0, h1]
    exact hWcard.symm.trans_le
      ((Finset.card_image_of_injective W hfinj).symm.trans_le (Finset.card_le_card hsub))
  have hN3 : extra ≤ #N3 := by
    let E := Finset.univ.filter (fun c : Fin cRight ↦ 2 * m ≤ c.1 ∧ ∃ r ∈ T, B r c ≠ 0)
    let f3 : Fin cRight → Fin n := fun c ↦ ⟨d + c.1, by have := c.2; omega⟩
    have hf3inj : Function.Injective f3 := fun c₁ c₂ h ↦ by
      have hv := congrArg Fin.val h; dsimp [f3] at hv; ext; omega
    have hsub3 : E.image f3 ⊆ N3 := by
      intro j hj; rw [Finset.mem_image] at hj; obtain ⟨c, hc, rfl⟩ := hj
      obtain ⟨_, _, r, hrT, hBrc⟩ := Finset.mem_filter.mp hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨d + m + r.1, by have := r.2; omega⟩,
          (mem_sliceFinset_iff R (by omega : (d + m) + t ≤ n) r).mp hrT, ?_⟩, by dsimp [f3]; omega⟩
      dsimp [mkBlockMatrix, f3]
      have h3 : (d + m + r.1) - (d + m) < t ∧ (d + c.1) - d < cRight := by
        have := r.2; have := c.2; omega
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        dite_eq_left h3, show B ⟨(d + m + r.1) - (d + m), h3.1⟩ ⟨(d + c.1) - d, h3.2⟩ = B r c from
          congrArg₂ B (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))]
      exact hBrc
    exact hextra.trans
      ((Finset.card_image_of_injective E hf3inj).symm.trans_le (Finset.card_le_card hsub3))
  have hd12 : Disjoint N1 N2 := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hd123 : Disjoint (N1 ∪ N2) N3 := Finset.disjoint_left.mpr fun j h12 h3 ↦ by
    have := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2 <;>
      [have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2] <;> omega
  have htot : #N1 + #N2 + #N3 ≤ #N := by
    rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123]
    exact Finset.card_le_card (Finset.union_subset
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _))
  have hb2 : ∀ g, b g ≤ 2 := fun g ↦ by dsimp [b]; split_ifs <;> decide
  have hpg : #H₁ + #(U ∪ H₂) ≤ ∑ g : Fin m, if g ∈ U then 2 else b g :=
    pair_group_cover_bound U b hb2
  change (#Rtop + (∑ g : Fin m, if g ∈ U then 2 else b g) + extra ≤ #N) ∧
    (#Rtop + #H₁ + #(U ∪ H₂) + extra ≤ #N)
  exact ⟨by omega, by omega⟩

end Helpers

/-! ## Trial 1: Reusable $3$-Regular Expansion Block and $4k + 5$ Bound -/

section Trial1

/-- The $m \times m$ $3$-regular $\{0, 1\}$ expansion block ($4 \le m$): rows $0$ and $1$ have
$1$s at columns $\{0, 1, 2\}$ and $\{0, 1, 3\}$, middle rows $2 \le i \le m - 3$ have $1$s at
$\{i - 2, i, i + 2\}$, row $m - 2$ has $1$s at $\{m - 4, m - 2, m - 1\}$, and row $m - 1$ has $1$s
at $\{m - 3, m - 2, m - 1\}$. -/
def trial1Block (m : ℕ) : Matrix (Fin m) (Fin m) ℕ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then if j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 then 1 else 0
    else if i.1 = 1 then if j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 3 then 1 else 0
    else if i.1 + 2 < m then if j.1 + 2 = i.1 ∨ j.1 = i.1 ∨ j.1 = i.1 + 2 then 1 else 0
    else if i.1 + 2 = m then if j.1 + 4 = m ∨ j.1 + 2 = m ∨ j.1 + 1 = m then 1 else 0
    else if j.1 + 3 = m ∨ j.1 + 2 = m ∨ j.1 + 1 = m then 1 else 0

/-- Definitional unfolding of `trial1Block`. -/
lemma trial1Block_def (m : ℕ) :
    trial1Block m = Matrix.of fun i j ↦
      if i.1 = 0 then if j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 then 1 else 0
      else if i.1 = 1 then if j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 3 then 1 else 0
      else if i.1 + 2 < m then if j.1 + 2 = i.1 ∨ j.1 = i.1 ∨ j.1 = i.1 + 2 then 1 else 0
      else if i.1 + 2 = m then if j.1 + 4 = m ∨ j.1 + 2 = m ∨ j.1 + 1 = m then 1 else 0
      else if j.1 + 3 = m ∨ j.1 + 2 = m ∨ j.1 + 1 = m then 1 else 0 := by rfl

/-- Entrywise formula for `trial1Block`. -/
lemma trial1Block_apply (m : ℕ) (i j : Fin m) :
    trial1Block m i j =
      if i.1 = 0 then if j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 then 1 else 0
      else if i.1 = 1 then if j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 3 then 1 else 0
      else if i.1 + 2 < m then if j.1 + 2 = i.1 ∨ j.1 = i.1 ∨ j.1 = i.1 + 2 then 1 else 0
      else if i.1 + 2 = m then if j.1 + 4 = m ∨ j.1 + 2 = m ∨ j.1 + 1 = m then 1 else 0
      else if j.1 + 3 = m ∨ j.1 + 2 = m ∨ j.1 + 1 = m then 1 else 0 := by rfl

/-- `trial1Block m` is a $\{0, 1\}$-matrix for every $m$. -/
lemma isZeroOneMatrix_trial1Block (m : ℕ) : IsZeroOneMatrix (trial1Block m) := by
  intro i j; rw [trial1Block_apply]; split_ifs <;> simp

private def cycleEmbFun (m t : ℕ) : ℕ :=
  if t = 0 then 0 else if 2 * t ≤ m then 2 * t - 1 else 2 * (m - t)
private def cycleInvFun (m v : ℕ) : ℕ :=
  if v = 0 then 0 else if v % 2 = 1 then (v + 1) / 2 else m - v / 2
private lemma cycleEmbFun_lt {m t : ℕ} (hm : 4 ≤ m) (ht : t < m) : cycleEmbFun m t < m := by
  unfold cycleEmbFun; split_ifs <;> omega
private lemma cycleInvFun_lt {m v : ℕ} (hm : 4 ≤ m) (hv : v < m) : cycleInvFun m v < m := by
  unfold cycleInvFun; split_ifs <;> omega

private def cycleEmb {m : ℕ} (hm : 4 ≤ m) : Fin m ≃ Fin m where
  toFun t := ⟨cycleEmbFun m t.1, cycleEmbFun_lt hm t.2⟩
  invFun v := ⟨cycleInvFun m v.1, cycleInvFun_lt hm v.2⟩
  left_inv t := by ext; dsimp [cycleEmbFun, cycleInvFun]; have := t.2; split_ifs <;> omega
  right_inv v := by ext; dsimp [cycleEmbFun, cycleInvFun]; have := v.2; split_ifs <;> omega

private lemma trial1Block_cycleEmb {m : ℕ} (hm : 4 ≤ m) (t u : Fin m) :
    trial1Block m (cycleEmb hm t) (cycleEmb hm u) =
      if u = t ∨ u = cycSucc (by omega) t ∨ t = cycSucc (by omega) u then 1 else 0 := by
  have hiff : trial1Block m (cycleEmb hm t) (cycleEmb hm u) = 1 ↔
      (u = t ∨ u = cycSucc (by omega) t ∨ t = cycSucc (by omega) u) := by
    rw [Fin.ext_iff, cycSucc_eq_iff (by omega) t u, cycSucc_eq_iff (by omega) u t,
      trial1Block_apply]
    have vt : (cycleEmb hm t).1 = cycleEmbFun m t.1 := rfl
    have vu : (cycleEmb hm u).1 = cycleEmbFun m u.1 := rfl
    rw [vt, vu]; have ht := t.2; have hu := u.2; unfold cycleEmbFun
    by_cases ht0 : t.1 = 0 <;> simp only [ht0, ↓reduceIte]
    · by_cases hu0 : u.1 = 0 <;> by_cases hu2 : 2 * u.1 ≤ m <;>
        simp only [hu0, hu2, ↓reduceIte] <;> split_ifs <;> simp_all <;> omega
    · by_cases ht2 : 2 * t.1 ≤ m <;> simp only [ht2, ↓reduceIte] <;>
        by_cases hu0 : u.1 = 0 <;> by_cases hu2 : 2 * u.1 ≤ m <;>
        simp only [hu0, hu2, ↓reduceIte] <;> split_ifs <;> simp_all <;> omega
  rcases isZeroOneMatrix_trial1Block m (cycleEmb hm t) (cycleEmb hm u) with h0 | h1
  · rw [h0, eq_comm, ite_eq_right_iff]; intro h; have := hiff.mpr h; omega
  · rw [h1, eq_comm, ite_eq_left_iff]; intro h; exact absurd (hiff.mp h1) h

/-- Every diagonal entry of `trial1Block m` equals `1` for $4 \le m$. -/
lemma trial1Block_diag {m : ℕ} (hm : 4 ≤ m) (i : Fin m) : trial1Block m i i = 1 := by
  let t := (cycleEmb hm).symm i
  rw [show i = cycleEmb hm t from ((cycleEmb hm).apply_symm_apply i).symm,
    trial1Block_cycleEmb hm t t]; simp

/-- `trial1Block m` is symmetric for $4 \le m$. -/
lemma trial1Block_symm {m : ℕ} (hm : 4 ≤ m) (i j : Fin m) :
    trial1Block m i j = trial1Block m j i := by
  let t := (cycleEmb hm).symm i; let u := (cycleEmb hm).symm j
  rw [show i = cycleEmb hm t from ((cycleEmb hm).apply_symm_apply i).symm,
    show j = cycleEmb hm u from ((cycleEmb hm).apply_symm_apply j).symm,
    trial1Block_cycleEmb hm t u, trial1Block_cycleEmb hm u t]
  congr 1; exact propext ⟨fun h ↦ by rcases h with h | h | h <;> simp [h],
    fun h ↦ by rcases h with h | h | h <;> simp [h]⟩

/-- Every row of `trial1Block m` has sum `3` for $4 \le m$. -/
lemma rowSum_trial1Block {m : ℕ} (hm : 4 ≤ m) (i : Fin m) : rowSum (trial1Block m) i = 3 := by
  rw [rowSum_def, ← Equiv.sum_comp (cycleEmb hm)]
  let t := (cycleEmb hm).symm i; let σ := cycSucc (by omega : 1 ≤ m)
  have hi : i = cycleEmb hm t := ((cycleEmb hm).apply_symm_apply i).symm
  have h12 : t ≠ σ t := fun h ↦ by have := (cycSucc_eq_iff (by omega) t t).mp h; omega
  have h13 : t ≠ σ.symm t := fun h ↦ h12 (by simpa using (congrArg σ h).symm)
  have h23 : σ t ≠ σ.symm t := fun h ↦ by
    have hval := congrArg Fin.val (show σ (σ t) = t by simpa using congrArg σ h)
    have hiter := cycSucc_iterate_val (by omega : 1 ≤ m) 2 t
    change (σ (σ t)).1 = (t.1 + 2) % m at hiter; rw [hval] at hiter; have ht := t.2
    by_cases hlt : t.1 + 2 < m
    · rw [Nat.mod_eq_of_lt hlt] at hiter; omega
    · have hadd : (t.1 + 2 - m) + m = t.1 + 2 := by omega
      rw [← hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hiter; omega
  rw [← Finset.sum_subset (Finset.subset_univ ({t, σ t, σ.symm t} : Finset (Fin m)))]
  · rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton, hi, trial1Block_cycleEmb hm t t, trial1Block_cycleEmb hm t (σ t),
      trial1Block_cycleEmb hm t (σ.symm t)]; simp [σ]
  · intro u _ hu; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    rw [hi, trial1Block_cycleEmb hm t u, ite_eq_right_iff]
    rintro (rfl | rfl | h)
    exacts [absurd rfl hu.1, absurd rfl hu.2.1,
      absurd (by simpa [σ] using congrArg σ.symm h.symm) hu.2.2]

/-- Every column of `trial1Block m` has sum `3` for $4 \le m$. -/
lemma colSum_trial1Block {m : ℕ} (hm : 4 ≤ m) (j : Fin m) : colSum (trial1Block m) j = 3 := by
  rw [colSum_def, Finset.sum_congr rfl fun i _ ↦ trial1Block_symm hm i j, ← rowSum_def,
    rowSum_trial1Block hm j]

/-- Total number of `1`s in `trial1Block m` equals `3 * m` for $4 \le m$. -/
lemma onesCount_trial1Block {m : ℕ} (hm : 4 ≤ m) : onesCount (trial1Block m) = 3 * m := by
  rw [onesCount_eq_sum_rowSum (isZeroOneMatrix_trial1Block m)]
  simp [rowSum_trial1Block hm, mul_comm]

/-- Vertex/column expansion of `trial1Block m`: for $4 \le m$, any subset $T$ of rows with
$1 \le |T| \le m - 2$ has at least $|T| + 2$ non-null columns. -/
lemma card_nonnull_cols_trial1Block {m : ℕ} (hm : 4 ≤ m) {T : Finset (Fin m)}
    (hTpos : 1 ≤ #T) (hTle : #T ≤ m - 2) :
    #T + 2 ≤ #(Finset.univ.filter (fun j : Fin m ↦ ∃ i ∈ T, trial1Block m i j ≠ 0)) := by
  let e := cycleEmb hm; let σ := cycSucc (by omega : 1 ≤ m); let S := T.image e.symm
  have hScard : #S = #T := Finset.card_image_of_injective _ e.symm.injective
  let U := S ∪ S.image σ ∪ S.image σ.symm
  have hUge : #S + 2 ≤ #U := card_union_cycSucc_symm_ge (by omega) (by omega) (by omega)
  have hsub : U.image e ⊆ Finset.univ.filter (fun j : Fin m ↦ ∃ i ∈ T, trial1Block m i j ≠ 0) := by
    intro j hj; rw [Finset.mem_image] at hj; obtain ⟨u, hu, rfl⟩ := hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [U, S, Finset.mem_union, Finset.mem_image] at hu
    rcases hu with ((⟨i, hi, rfl⟩ | ⟨_, ⟨i, hi, rfl⟩, rfl⟩) | ⟨_, ⟨i, hi, rfl⟩, rfl⟩) <;>
      refine ⟨i, hi, ?_⟩ <;>
      rw [show i = e (e.symm i) from (e.apply_symm_apply i).symm, trial1Block_cycleEmb hm] <;>
      simp [σ]
  exact (hScard ▸ hUge).trans
    ((Finset.card_image_of_injective _ e.injective).symm.trans_le (Finset.card_le_card hsub))

/-- When $m - 1 \le |T|$ and $4 \le m$, every column of `trial1Block m` contains at least two `1`s
in rows belonging to $T$. -/
lemma two_le_card_rows_trial1Block_of_card_ge {m : ℕ} (hm : 4 ≤ m) {T : Finset (Fin m)}
    (hT : m - 1 ≤ #T) (j : Fin m) :
    2 ≤ #(T.filter (fun i : Fin m ↦ trial1Block m i j = 1)) := by
  have hcol := colSum_eq_card_filter (isZeroOneMatrix_trial1Block m) j
  rw [colSum_trial1Block hm j] at hcol
  let F := Finset.univ.filter (fun i : Fin m ↦ trial1Block m i j = 1)
  have hsplit := Finset.card_filter_add_card_filter_not (· ∈ T) (s := F)
  have hcompl : #(F.filter (· ∉ T)) ≤ #(Tᶜ) :=
    Finset.card_le_card fun i hi ↦ Finset.mem_compl.mpr (Finset.mem_filter.mp hi).2
  rw [Finset.card_compl, Fintype.card_fin] at hcompl
  have heq : F.filter (· ∈ T) = T.filter (fun i : Fin m ↦ trial1Block m i j = 1) := by
    ext i; simp [F, and_comm]
  rw [heq, show #F = 3 from hcol.symm] at hsplit; omega

/-- When $m - 1 \le |T|$ and $4 \le m$, every column of `trial1Block m` is non-null on $T$. -/
lemma nonnull_cols_trial1Block_eq_univ {m : ℕ} (hm : 4 ≤ m) {T : Finset (Fin m)}
    (hT : m - 1 ≤ #T) :
    Finset.univ.filter (fun j : Fin m ↦ ∃ i ∈ T, trial1Block m i j ≠ 0) = Finset.univ := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  have h2 := two_le_card_rows_trial1Block_of_card_ge hm hT j
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < #(T.filter (fun i ↦ trial1Block m i j = 1)))
  rw [Finset.mem_filter] at hi; exact ⟨i, hi.1, by rw [hi.2]; decide⟩

/-- The Trial 1 $(2k + 1) \times (2k + 1)$ $\{0, 1\}$-matrix: all-ones for $k < 2$, and block
diagonal $I_{k - 1} \oplus \mathrm{trial1Block}(k + 2)$ for $k \ge 2$. -/
def trial1Matrix (k : ℕ) : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℕ :=
  if k < 2 then Matrix.of fun _ _ ↦ 1
  else mkBlockMatrix (2 * k + 1) (k - 1) 0 (k + 2) (k + 2) (trial1Block (k + 2))

/-- `trial1Matrix k` is a $\{0, 1\}$-matrix for every $k$. -/
lemma isZeroOneMatrix_trial1Matrix (k : ℕ) : IsZeroOneMatrix (trial1Matrix k) := by
  unfold trial1Matrix; split_ifs
  · exact fun _ _ ↦ Or.inr rfl
  · exact isZeroOneMatrix_mkBlockMatrix (isZeroOneMatrix_trial1Block (k + 2))

/-- `trial1Matrix k` has `4 * k + 5` ones for every $k \ge 1$. -/
lemma onesCount_trial1Matrix {k : ℕ} (hk : 1 ≤ k) : onesCount (trial1Matrix k) = 4 * k + 5 := by
  unfold trial1Matrix; split_ifs with hk2
  · obtain rfl : k = 1 := by omega
    decide
  · rw [onesCount_mkBlockMatrix (isZeroOneMatrix_trial1Block (k + 2))
      (by omega) (by omega) (by omega), onesCount_trial1Block (by omega)]; omega

/-- `trial1Matrix k` has no $k \times k$ zero minor for $k \ge 1$. -/
lemma hasNoZeroMinor_trial1Matrix {k : ℕ} (hk : 1 ≤ k) : HasNoZeroMinor k (trial1Matrix k) := by
  unfold trial1Matrix; split_ifs with hk2
  · obtain rfl : k = 1 := by omega
    intro R C hR hC; obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < #R)
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < #C); exact ⟨i, hi, j, hj, by simp⟩
  · rw [hasNoZeroMinor_iff_card_nonnull_cols hk (by omega)]
    intro R hR; rw [show 2 * k + 1 - k + 1 = k + 2 by omega]
    let Rtop := R.filter (fun i : Fin (2 * k + 1) ↦ i.1 < k - 1)
    let U := sliceFinset R (by omega : (k - 1) + 0 ≤ 2 * k + 1)
    let T := sliceFinset R (by omega : ((k - 1) + 0) + (k + 2) ≤ 2 * k + 1)
    have hU0 : #U = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)
    have hpart : #Rtop + #T = k := by
      have hp := card_partition_three (show (k - 1) + 0 + (k + 2) = 2 * k + 1 by omega) R
      change #Rtop + #U + #T = #R at hp; omega
    have hRtop_le : #Rtop ≤ k - 1 := card_top_rows_le R
    have hTge : #T + 2 ≤
        #(Finset.univ.filter (fun c : Fin (k + 2) ↦ ∃ r ∈ T, trial1Block (k + 2) r c ≠ 0)) :=
      card_nonnull_cols_trial1Block (by omega) (by omega) (by omega)
    have hcov := (mkBlockMatrix_nonnull_cols_cover (d := k - 1) (m := 0)
      (B := trial1Block (k + 2)) (by omega) (by omega) (by omega) R
      (fun _ _ ↦ False) (#T + 2) (fun _ _ h ↦ False.elim h)
      (by simpa only [Nat.mul_zero, Nat.zero_le, true_and] using hTge)).1
    let f0 : Fin 0 → ℕ := fun g ↦
      if g ∈ sliceFinset R (by omega : (k - 1) + 0 ≤ 2 * k + 1) then 2
      else (if False then 1 else 0) + (if False then 1 else 0)
    change #Rtop + (∑ g : Fin 0, f0 g) + (#T + 2) ≤ _ at hcov
    rw [Fin.sum_univ_zero] at hcov; omega

/-- Upper bound for $n = 2k + 1$: $\alpha(k, 2k + 1) \le 4k + 5$ for all $k \ge 1$. -/
theorem alpha_odd_mid_le_four_mul_add_five {k : ℕ} (hk : 1 ≤ k) :
    alpha k (2 * k + 1) ≤ 4 * k + 5 :=
  (alpha_le_onesCount (isZeroOneMatrix_trial1Matrix k)
    (hasNoZeroMinor_trial1Matrix hk)).trans (onesCount_trial1Matrix hk).le

end Trial1

/-! ## Trial 2: Paired-Column and Cyclic Triple-Row Bounds -/

section Trial2Odd

/-- The $m \times 2m$ bottom triple-row block for Trial 2 with odd $k \ge 3$ ($m = (k + 3) / 2$). -/
def trial2OddBot (m : ℕ) : Matrix (Fin m) (Fin (2 * m)) ℕ :=
  Matrix.of fun r c ↦
    if c.1 % 2 = 0 then if r.1 = c.1 / 2 then 1 else 0
    else if r.1 = (c.1 / 2 + 1) % m ∨ r.1 = (c.1 / 2 + 2) % m then 1 else 0

private lemma trial2OddBot_apply (m : ℕ) (r : Fin m) (c : Fin (2 * m)) :
    trial2OddBot m r c =
      if c.1 % 2 = 0 then if r.1 = c.1 / 2 then 1 else 0
      else if r.1 = (c.1 / 2 + 1) % m ∨ r.1 = (c.1 / 2 + 2) % m then 1 else 0 := rfl

/-- `trial2OddBot m` is a $\{0, 1\}$-matrix for every $m$. -/
lemma isZeroOneMatrix_trial2OddBot (m : ℕ) : IsZeroOneMatrix (trial2OddBot m) := by
  intro r c; rw [trial2OddBot_apply]; split_ifs <;> simp

/-- For $3 \le m$, `trial2OddBot m` has `3 * m` ones. -/
lemma onesCount_trial2OddBot {m : ℕ} (hm : 3 ≤ m) : onesCount (trial2OddBot m) = 3 * m := by
  rw [onesCount_eq_sum_colSum (isZeroOneMatrix_trial2OddBot m)]
  have hcol : ∀ c : Fin (2 * m),
      colSum (trial2OddBot m) c = if c.1 % 2 = 0 then 1 else 2 := by
    intro c; rw [colSum_def]
    by_cases hce : c.1 % 2 = 0
    · rw [ite_eq_left hce]
      exact colSum_single_helper ⟨c.1 / 2, by have := c.2; omega⟩ _
        (by rw [trial2OddBot_apply, ite_eq_left hce]; simp) fun r hr ↦ by
          have hne : r.1 ≠ c.1 / 2 := fun h ↦ hr (Fin.ext h)
          rw [trial2OddBot_apply, ite_eq_left hce]; simp [hne]
    · rw [ite_eq_right hce]
      have hg_lt : c.1 / 2 < m := by have := c.2; omega
      let r1 := (c.1 / 2 + 1) % m; let r2 := (c.1 / 2 + 2) % m
      have hr12 : r1 ≠ r2 := by
        dsimp [r1, r2]
        by_cases h2 : c.1 / 2 + 2 < m
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2]; omega
        · by_cases h1 : c.1 / 2 + 1 < m
          · rw [Nat.mod_eq_of_lt h1, show c.1 / 2 + 2 = m by omega, Nat.mod_self]; omega
          · rw [show c.1 / 2 + 1 = m by omega, Nat.mod_self, show c.1 / 2 + 2 = 1 + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      exact colSum_pair_helper (a := ⟨r1, Nat.mod_lt _ (by omega)⟩)
        (b := ⟨r2, Nat.mod_lt _ (by omega)⟩) (by simp [Fin.ext_iff, hr12]) _
        (by rw [trial2OddBot_apply, ite_eq_right hce]; simp [r1])
        (by rw [trial2OddBot_apply, ite_eq_right hce]; simp [r2]) fun r hr1 hr2 ↦ by
          have h1 : r.1 ≠ r1 := fun h ↦ hr1 (Fin.ext h)
          have h2 : r.1 ≠ r2 := fun h ↦ hr2 (Fin.ext h)
          rw [trial2OddBot_apply, ite_eq_right hce]; simp [r1, r2, h1, h2]
  rw [Finset.sum_congr rfl fun c _ ↦ hcol c,
    Fin.sum_univ_eq_sum_range (fun c ↦ if c % 2 = 0 then 1 else 2) (2 * m), sum_range_one_two]

/-- The Trial 2 $(2k + 1) \times (2k + 1)$ $\{0, 1\}$-matrix for odd $k$. -/
def trial2OddMatrix (k : ℕ) : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℕ :=
  if k < 3 then trial1Matrix k
  else mkBlockMatrix (2 * k + 1) (k - 2) ((k + 3) / 2) ((k + 3) / 2) (2 * ((k + 3) / 2))
    (trial2OddBot ((k + 3) / 2))

/-- `trial2OddMatrix k` is a $\{0, 1\}$-matrix for every $k$. -/
lemma isZeroOneMatrix_trial2OddMatrix (k : ℕ) : IsZeroOneMatrix (trial2OddMatrix k) := by
  unfold trial2OddMatrix; split_ifs
  · exact isZeroOneMatrix_trial1Matrix k
  · exact isZeroOneMatrix_mkBlockMatrix (isZeroOneMatrix_trial2OddBot _)

/-- For odd $k \ge 1$, `trial2OddMatrix k` has `(7 * k + 11) / 2` ones. -/
lemma onesCount_trial2OddMatrix {k : ℕ} (hk : 1 ≤ k) (hodd : Odd k) :
    onesCount (trial2OddMatrix k) = (7 * k + 11) / 2 := by
  rcases hodd with ⟨q, rfl⟩; unfold trial2OddMatrix; split_ifs with hk3
  · obtain rfl : q = 0 := by omega
    simp [onesCount_trial1Matrix le_rfl]
  · rw [onesCount_mkBlockMatrix (isZeroOneMatrix_trial2OddBot _) (by omega) (by omega) le_rfl,
      onesCount_trial2OddBot (by omega)]; omega

/-- For odd $k \ge 1$, `trial2OddMatrix k` has no $k \times k$ zero minor. -/
lemma hasNoZeroMinor_trial2OddMatrix {k : ℕ} (hk : 1 ≤ k) (hodd : Odd k) :
    HasNoZeroMinor k (trial2OddMatrix k) := by
  rcases hodd with ⟨q, rfl⟩; unfold trial2OddMatrix; split_ifs with hk3
  · exact hasNoZeroMinor_trial1Matrix hk
  · generalize hm_def : (2 * q + 1 + 3) / 2 = m
    have hm_eq : m = q + 2 := by omega
    have hm3 : 3 ≤ m := by omega
    rw [hasNoZeroMinor_iff_card_nonnull_cols hk (by omega)]
    intro R hR; rw [show 2 * (2 * q + 1) + 1 - (2 * q + 1) + 1 = 2 * q + 3 by omega]
    let Rtop := R.filter (fun i : Fin (2 * (2 * q + 1) + 1) ↦ i.1 < 2 * q + 1 - 2)
    let U := sliceFinset R (by omega : (2 * q + 1 - 2) + m ≤ 2 * (2 * q + 1) + 1)
    let T := sliceFinset R (by omega : ((2 * q + 1 - 2) + m) + m ≤ 2 * (2 * q + 1) + 1)
    have hpart : #Rtop + #U + #T = 2 * q + 1 := by
      simpa [Rtop, U, T, hR] using card_partition_three
        (show (2 * q + 1 - 2) + m + m = 2 * (2 * q + 1) + 1 by omega) R
    have hRtop_le : #Rtop ≤ 2 * q - 1 := by
      simpa [Rtop] using card_top_rows_le (d := 2 * q + 1 - 2) R
    let σ := cycSucc (by omega : 1 ≤ m)
    let Pbot : Fin m → Fin 2 → Prop := fun g c ↦
      if c.1 = 0 then g ∈ T else σ g ∈ T ∨ σ (σ g) ∈ T
    classical
    have hbot : ∀ g c, Pbot g c →
        ∃ r ∈ T, trial2OddBot m r ⟨2 * g.1 + c.1, by have := g.2; have := c.2; omega⟩ ≠ 0 := by
      intro g c hpb; dsimp [Pbot] at hpb
      have hdiv : (2 * g.1 + c.1) / 2 = g.1 := by have := c.2; omega
      by_cases hc0 : c.1 = 0
      · rw [ite_eq_left hc0] at hpb
        exact ⟨g, hpb, by rw [trial2OddBot_apply]; dsimp; rw [hdiv, ite_eq_left (by omega)]; simp⟩
      · rw [ite_eq_right hc0] at hpb
        have hmod : ¬ (2 * g.1 + c.1) % 2 = 0 := by have := c.2; omega
        rcases hpb with hr1 | hr2
        · have hσ1 : (σ g).1 = (g.1 + 1) % m := rfl
          exact ⟨σ g, hr1,
            by rw [trial2OddBot_apply]; dsimp; rw [hdiv, ite_eq_right hmod, hσ1]; simp⟩
        · have hσ2 : (σ (σ g)).1 = (g.1 + 2) % m := cycSucc_iterate_val (by omega) 2 g
          exact ⟨σ (σ g), hr2,
            by rw [trial2OddBot_apply]; dsimp; rw [hdiv, ite_eq_right hmod, hσ2]; simp⟩
    obtain ⟨hcov_sum, hcov_H⟩ := mkBlockMatrix_nonnull_cols_cover
      (B := trial2OddBot m) (by omega) (by omega) le_rfl R Pbot 0 hbot (Nat.zero_le _)
    let b : Fin m → ℕ := fun g ↦ (if Pbot g 0 then 1 else 0) + (if Pbot g 1 then 1 else 0)
    let H₁ := Finset.univ.filter (fun g : Fin m ↦ 1 ≤ b g)
    let H₂ := Finset.univ.filter (fun g : Fin m ↦ b g = 2)
    by_cases hT0 : #T = 0
    · have hTe : T = ∅ := Finset.card_eq_zero.mp hT0
      have hb0 : ∀ g, b g = 0 := fun g ↦ by simp [b, Pbot, hTe]
      change #Rtop + (∑ g : Fin m, if g ∈ U then 2 else b g) + 0 ≤ _ at hcov_sum
      rw [show (∑ g : Fin m, if g ∈ U then 2 else b g) = 2 * #U by
        simp [hb0, Finset.sum_ite_mem, mul_comm]] at hcov_sum; omega
    · change #Rtop + #H₁ + #(U ∪ H₂) + 0 ≤ _ at hcov_H
      by_cases hTle : #T ≤ m - 2
      · have hH₁_sub : T ∪ T.image σ.symm ∪ T.image (fun x ↦ σ.symm (σ.symm x)) ⊆ H₁ := by
          intro g hg
          simp only [H₁, b, Pbot, Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [Finset.mem_union, Finset.mem_image] at hg
          rcases hg with ((hg | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) <;> [simp [hg]; simp [hx]; simp [hx]]
        have hH₁_ge : #T + 2 ≤ #H₁ :=
          (card_union_cycPred_two_ge (by omega) (by omega) hTle).trans
            (Finset.card_le_card hH₁_sub)
        have hU_le : #U ≤ #(U ∪ H₂) := Finset.card_le_card Finset.subset_union_left
        omega
      · by_cases hTm1 : #T = m - 1
        · obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp
            (show #(Tᶜ) = 1 by rw [Finset.card_compl, Fintype.card_fin]; omega)
          have hmemT : ∀ x : Fin m, x ∈ T ↔ x ≠ r₀ := fun x ↦ by
            rw [← Finset.notMem_compl, hr₀, Finset.mem_singleton]
          have h12_ne : ∀ g : Fin m, σ g ≠ σ (σ g) := fun g h ↦ by
            have := (cycSucc_eq_iff (by omega) g g).mp (σ.injective h); omega
          have hH₁_univ : H₁ = Finset.univ := by
            ext g; simp only [H₁, b, Pbot, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            by_cases hgr : g = r₀
            · have hmem : σ g ∈ T := (hmemT _).mpr fun h ↦ by
                have := (cycSucc_eq_iff (by omega) g g).mp (hgr.trans h.symm); omega
              simp [hmem]
            · simp [(hmemT _).mpr hgr]
          have hH₂_sub : Finset.univ.erase r₀ ⊆ H₂ := fun g hg ↦ by
            have hgT : g ∈ T := (hmemT g).mpr (Finset.ne_of_mem_erase hg)
            have hright : σ g ∈ T ∨ σ (σ g) ∈ T := by
              by_cases h1 : σ g = r₀
              · exact Or.inr ((hmemT _).mpr fun h2 ↦ h12_ne g (h1.trans h2.symm))
              · exact Or.inl ((hmemT _).mpr h1)
            simp [H₂, b, Pbot, hgT, hright]
          have h1 : #H₁ = m := by rw [hH₁_univ, Finset.card_fin]
          have h2 : m - 1 ≤ #(U ∪ H₂) := (by simp : m - 1 = #(Finset.univ.erase r₀)).le.trans
            ((Finset.card_le_card hH₂_sub).trans (Finset.card_le_card Finset.subset_union_right))
          omega
        · have hTuniv : T = Finset.univ := Finset.eq_univ_of_card T
            (by have := Finset.card_le_univ T; simp at this ⊢; omega)
          have hH₁_univ : H₁ = Finset.univ := by ext g; simp [H₁, b, Pbot, hTuniv]
          have hH₂_univ : H₂ = Finset.univ := by ext g; simp [H₂, b, Pbot, hTuniv]
          have h1 : #H₁ = m := by rw [hH₁_univ, Finset.card_fin]
          have h2 : m ≤ #(U ∪ H₂) := by
            rw [hH₂_univ]
            exact (Finset.card_fin m).symm.trans_le (Finset.card_le_card Finset.subset_union_right)
          omega

/-- Upper bound for odd $k \ge 1$: $\alpha(k, 2k + 1) \le (7k + 11) / 2$. -/
theorem alpha_odd_mid_le_seven_mul_odd {k : ℕ} (hk : 1 ≤ k) (hodd : Odd k) :
    alpha k (2 * k + 1) ≤ (7 * k + 11) / 2 :=
  (alpha_le_onesCount (isZeroOneMatrix_trial2OddMatrix k)
    (hasNoZeroMinor_trial2OddMatrix hk hodd)).trans (onesCount_trial2OddMatrix hk hodd).le

end Trial2Odd

section Trial2Even

/-- The $(p + 1) \times (2p + 1)$ bottom triple-row block for Trial 2 with even $k \ge 4$
($p = (k + 2) / 2 \ge 3$). -/
def trial2EvenBot (p : ℕ) : Matrix (Fin (p + 1)) (Fin (2 * p + 1)) ℕ :=
  Matrix.of fun r c ↦
    if c.1 + 4 < 2 * p then
      if c.1 % 2 = 0 then if r.1 = c.1 / 2 then 1 else 0
      else if r.1 = c.1 / 2 + 1 ∨ r.1 = c.1 / 2 + 2 then 1 else 0
    else if c.1 + 4 = 2 * p then if r.1 = 1 ∨ r.1 = p then 1 else 0
    else if c.1 + 3 = 2 * p then if r.1 = 0 ∨ r.1 = p - 1 then 1 else 0
    else if c.1 + 2 = 2 * p then if r.1 = p - 2 then 1 else 0
    else if c.1 + 1 = 2 * p then if r.1 = 0 ∨ r.1 = p then 1 else 0
    else if r.1 = p - 1 ∨ r.1 = p then 1 else 0

private lemma trial2EvenBot_apply (p : ℕ) (r : Fin (p + 1)) (c : Fin (2 * p + 1)) :
    trial2EvenBot p r c =
      if c.1 + 4 < 2 * p then
        if c.1 % 2 = 0 then if r.1 = c.1 / 2 then 1 else 0
        else if r.1 = c.1 / 2 + 1 ∨ r.1 = c.1 / 2 + 2 then 1 else 0
      else if c.1 + 4 = 2 * p then if r.1 = 1 ∨ r.1 = p then 1 else 0
      else if c.1 + 3 = 2 * p then if r.1 = 0 ∨ r.1 = p - 1 then 1 else 0
      else if c.1 + 2 = 2 * p then if r.1 = p - 2 then 1 else 0
      else if c.1 + 1 = 2 * p then if r.1 = 0 ∨ r.1 = p then 1 else 0
      else if r.1 = p - 1 ∨ r.1 = p then 1 else 0 := rfl

/-- `trial2EvenBot p` is a $\{0, 1\}$-matrix for every $p$. -/
lemma isZeroOneMatrix_trial2EvenBot (p : ℕ) : IsZeroOneMatrix (trial2EvenBot p) := by
  intro r c; rw [trial2EvenBot_apply]; split_ifs <;> simp

/-- For $3 \le p$, `trial2EvenBot p` has `3 * p + 3` ones. -/
lemma onesCount_trial2EvenBot {p : ℕ} (hp : 3 ≤ p) :
    onesCount (trial2EvenBot p) = 3 * p + 3 := by
  rw [onesCount_eq_sum_colSum (isZeroOneMatrix_trial2EvenBot p)]
  let cf : ℕ → ℕ := fun c ↦
    if c + 4 < 2 * p then (if c % 2 = 0 then 1 else 2)
    else if c + 2 = 2 * p then 1 else 2
  have hpair_eq : ∀ (c : Fin (2 * p + 1)) (a b : Fin (p + 1)), a ≠ b →
      (∀ r : Fin (p + 1), trial2EvenBot p r c = if r.1 = a.1 ∨ r.1 = b.1 then 1 else 0) →
      ∑ r : Fin (p + 1), trial2EvenBot p r c = 2 := fun c a b hab hform ↦
    colSum_pair_helper hab _ (by rw [hform]; simp) (by rw [hform]; simp) fun r hr1 hr2 ↦ by
      have h1 : r.1 ≠ a.1 := fun h ↦ hr1 (Fin.ext h)
      have h2 : r.1 ≠ b.1 := fun h ↦ hr2 (Fin.ext h)
      rw [hform]; simp [h1, h2]
  have hsingle_eq : ∀ (c : Fin (2 * p + 1)) (a : Fin (p + 1)),
      (∀ r : Fin (p + 1), trial2EvenBot p r c = if r.1 = a.1 then 1 else 0) →
      ∑ r : Fin (p + 1), trial2EvenBot p r c = 1 := fun c a hform ↦
    colSum_single_helper a _ (by rw [hform]; simp) fun r hr ↦ by
      have h1 : r.1 ≠ a.1 := fun h ↦ hr (Fin.ext h)
      rw [hform]; simp [h1]
  have hcol : ∀ c : Fin (2 * p + 1), colSum (trial2EvenBot p) c = cf c.1 := by
    intro c; rw [colSum_def]; dsimp [cf]
    by_cases hc4lt : c.1 + 4 < 2 * p
    · rw [ite_eq_left hc4lt]
      by_cases hce : c.1 % 2 = 0
      · rw [ite_eq_left hce]
        exact hsingle_eq c ⟨c.1 / 2, by omega⟩ fun r ↦ by
          rw [trial2EvenBot_apply, ite_eq_left hc4lt, ite_eq_left hce]
      · rw [ite_eq_right hce]
        exact hpair_eq c ⟨c.1 / 2 + 1, by omega⟩ ⟨c.1 / 2 + 2, by omega⟩
          (by simp [Fin.ext_iff]) fun r ↦ by
            rw [trial2EvenBot_apply, ite_eq_left hc4lt, ite_eq_right hce]
    · rw [ite_eq_right hc4lt]
      by_cases hc4 : c.1 + 4 = 2 * p
      · rw [ite_eq_right (by omega)]
        exact hpair_eq c ⟨1, by omega⟩ ⟨p, by omega⟩ (by simp [Fin.ext_iff]; omega) fun r ↦ by
          rw [trial2EvenBot_apply, ite_eq_right hc4lt, ite_eq_left hc4]
      · by_cases hc3 : c.1 + 3 = 2 * p
        · rw [ite_eq_right (by omega)]
          exact hpair_eq c ⟨0, by omega⟩ ⟨p - 1, by omega⟩ (by simp [Fin.ext_iff]; omega) fun r ↦ by
            rw [trial2EvenBot_apply, ite_eq_right hc4lt, ite_eq_right hc4, ite_eq_left hc3]
        · by_cases hc2 : c.1 + 2 = 2 * p
          · rw [ite_eq_left hc2]
            exact hsingle_eq c ⟨p - 2, by omega⟩ fun r ↦ by
              rw [trial2EvenBot_apply, ite_eq_right hc4lt, ite_eq_right hc4, ite_eq_right hc3,
                ite_eq_left hc2]
          · rw [ite_eq_right hc2]
            by_cases hc1 : c.1 + 1 = 2 * p
            · exact hpair_eq c ⟨0, by omega⟩ ⟨p, by omega⟩ (by simp [Fin.ext_iff]; omega) fun r ↦ by
                rw [trial2EvenBot_apply, ite_eq_right hc4lt, ite_eq_right hc4, ite_eq_right hc3,
                  ite_eq_right hc2, ite_eq_left hc1]
            · exact hpair_eq c ⟨p - 1, by omega⟩ ⟨p, by omega⟩
                (by simp [Fin.ext_iff]; omega) fun r ↦ by
                  rw [trial2EvenBot_apply, ite_eq_right hc4lt, ite_eq_right hc4, ite_eq_right hc3,
                    ite_eq_right hc2, ite_eq_right hc1]
  rw [Finset.sum_congr rfl fun c _ ↦ hcol c, Fin.sum_univ_eq_sum_range cf (2 * p + 1),
    show 2 * p + 1 = 2 * (p - 2) + 5 by omega, Finset.sum_range_add]
  have hs1 : (∑ c ∈ Finset.range (2 * (p - 2)), cf c) = 3 * (p - 2) := by
    rw [← sum_range_one_two (p - 2)]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [Finset.mem_range] at hc; dsimp [cf]; rw [ite_eq_left (by omega)]
  have v0 : cf (2 * (p - 2) + 0) = 2 := by dsimp [cf]; split_ifs <;> omega
  have v1 : cf (2 * (p - 2) + 1) = 2 := by dsimp [cf]; split_ifs <;> omega
  have v2 : cf (2 * (p - 2) + 2) = 1 := by dsimp [cf]; split_ifs <;> omega
  have v3 : cf (2 * (p - 2) + 3) = 2 := by dsimp [cf]; split_ifs <;> omega
  have v4 : cf (2 * (p - 2) + 4) = 2 := by dsimp [cf]; split_ifs <;> omega
  rw [hs1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, v0, v1, v2, v3, v4]
  omega

/-- The Trial 2 $(2k + 1) \times (2k + 1)$ $\{0, 1\}$-matrix for even $k$. -/
def trial2EvenMatrix (k : ℕ) : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℕ :=
  if k < 4 then trial1Matrix k
  else mkBlockMatrix (2 * k + 1) (k - 2) ((k + 2) / 2) ((k + 2) / 2 + 1) (2 * ((k + 2) / 2) + 1)
    (trial2EvenBot ((k + 2) / 2))

/-- `trial2EvenMatrix k` is a $\{0, 1\}$-matrix for every $k$. -/
lemma isZeroOneMatrix_trial2EvenMatrix (k : ℕ) : IsZeroOneMatrix (trial2EvenMatrix k) := by
  unfold trial2EvenMatrix; split_ifs
  · exact isZeroOneMatrix_trial1Matrix k
  · exact isZeroOneMatrix_mkBlockMatrix (isZeroOneMatrix_trial2EvenBot _)

/-- For even $k \ge 1$, `trial2EvenMatrix k` has `(7 * k + 12) / 2` ones. -/
lemma onesCount_trial2EvenMatrix {k : ℕ} (hk : 1 ≤ k) (heven : Even k) :
    onesCount (trial2EvenMatrix k) = (7 * k + 12) / 2 := by
  rcases heven with ⟨q, rfl⟩; unfold trial2EvenMatrix; split_ifs with hk4
  · obtain rfl : q = 1 := by omega
    simp [onesCount_trial1Matrix (by omega)]
  · rw [onesCount_mkBlockMatrix (isZeroOneMatrix_trial2EvenBot _) (by omega) (by omega) (by omega),
      onesCount_trial2EvenBot (by omega)]; omega

private def evenBotPbot (p : ℕ) (hp : 3 ≤ p) (T : Finset (Fin (p + 1))) (g : Fin p)
    (c : Fin 2) : Prop :=
  if hg1 : g.1 < p - 2 then
    if c.1 = 0 then (⟨g.1, by omega⟩ : Fin (p + 1)) ∈ T
    else (⟨g.1 + 1, by omega⟩ : Fin (p + 1)) ∈ T ∨ (⟨g.1 + 2, by omega⟩ : Fin (p + 1)) ∈ T
  else if g.1 = p - 2 then
    if c.1 = 0 then (⟨1, by omega⟩ : Fin (p + 1)) ∈ T ∨ (⟨p, by omega⟩ : Fin (p + 1)) ∈ T
    else (⟨0, by omega⟩ : Fin (p + 1)) ∈ T ∨ (⟨p - 1, by omega⟩ : Fin (p + 1)) ∈ T
  else
    if c.1 = 0 then (⟨p - 2, by omega⟩ : Fin (p + 1)) ∈ T
    else (⟨0, by omega⟩ : Fin (p + 1)) ∈ T ∨ (⟨p, by omega⟩ : Fin (p + 1)) ∈ T

private lemma evenBotPbot_imp_mem {p : ℕ} (hp : 3 ≤ p) {T : Finset (Fin (p + 1))}
    {g : Fin p} {c : Fin 2} (h : evenBotPbot p hp T g c) :
    ∃ r ∈ T, trial2EvenBot p r ⟨2 * g.1 + c.1, by have := g.2; have := c.2; omega⟩ ≠ 0 := by
  unfold evenBotPbot at h
  let col : Fin (2 * p + 1) := ⟨2 * g.1 + c.1, by have := g.2; have := c.2; omega⟩
  have hcol : col.1 = 2 * g.1 + c.1 := rfl
  have hg := g.2; have hc := c.2; have hdiv : (2 * g.1 + c.1) / 2 = g.1 := by omega
  change ∃ r ∈ T, trial2EvenBot p r col ≠ 0
  by_cases hg1 : g.1 < p - 2
  · rw [dite_eq_left hg1] at h
    have hlt4 : col.1 + 4 < 2 * p := by omega
    by_cases hc0 : c.1 = 0
    · rw [ite_eq_left hc0] at h
      exact ⟨⟨g.1, by omega⟩, h, by
        rw [trial2EvenBot_apply, ite_eq_left hlt4, hcol, hdiv, ite_eq_left (by omega)]; simp⟩
    · rw [ite_eq_right hc0] at h
      have hmod : ¬ col.1 % 2 = 0 := by omega
      rcases h with h1 | h2 <;>
        [refine ⟨⟨g.1 + 1, by omega⟩, h1, ?_⟩; refine ⟨⟨g.1 + 2, by omega⟩, h2, ?_⟩] <;>
        (rw [trial2EvenBot_apply, ite_eq_left hlt4, ite_eq_right hmod, hcol, hdiv]; simp)
  · rw [dite_eq_right hg1] at h
    have hge4 : ¬ col.1 + 4 < 2 * p := by omega
    by_cases hg2 : g.1 = p - 2
    · rw [ite_eq_left hg2] at h
      by_cases hc0 : c.1 = 0
      · rw [ite_eq_left hc0] at h
        have heq4 : col.1 + 4 = 2 * p := by omega
        rcases h with h1 | h2 <;> [refine ⟨⟨1, by omega⟩, h1, ?_⟩; refine ⟨⟨p, by omega⟩, h2, ?_⟩]
          <;> (rw [trial2EvenBot_apply, ite_eq_right hge4, ite_eq_left heq4]; simp)
      · rw [ite_eq_right hc0] at h
        rcases h with h1 | h2 <;>
          [refine ⟨⟨0, by omega⟩, h1, ?_⟩; refine ⟨⟨p - 1, by omega⟩, h2, ?_⟩] <;>
          (rw [trial2EvenBot_apply, ite_eq_right hge4, ite_eq_right (by omega),
            ite_eq_left (by omega)]; simp)
    · rw [ite_eq_right hg2] at h
      by_cases hc0 : c.1 = 0
      · rw [ite_eq_left hc0] at h
        exact ⟨⟨p - 2, by omega⟩, h, by
          rw [trial2EvenBot_apply, ite_eq_right hge4, ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega)]; simp⟩
      · rw [ite_eq_right hc0] at h
        rcases h with h1 | h2 <;> [refine ⟨⟨0, by omega⟩, h1, ?_⟩; refine ⟨⟨p, by omega⟩, h2, ?_⟩]
          <;> (rw [trial2EvenBot_apply, ite_eq_right hge4, ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; simp)

private def evenGroupSwap {p : ℕ} (hp : 3 ≤ p) : Equiv.Perm (Fin p) :=
  Equiv.swap ⟨p - 2, by omega⟩ ⟨p - 1, by omega⟩

private lemma evenGroupSwap_val {p : ℕ} (hp : 3 ≤ p) (u : Fin p) :
    (evenGroupSwap hp u).1 =
      if u.1 = p - 2 then p - 1 else if u.1 = p - 1 then p - 2 else u.1 := by
  unfold evenGroupSwap
  rcases eq_or_ne u ⟨p - 2, by omega⟩ with rfl | h1
  · simp
  · rcases eq_or_ne u ⟨p - 1, by omega⟩ with rfl | h2
    · rw [Equiv.swap_apply_right]; dsimp; split_ifs <;> omega
    · have hne1 : u.1 ≠ p - 2 := fun h ↦ h1 (Fin.ext h)
      have hne2 : u.1 ≠ p - 1 := fun h ↦ h2 (Fin.ext h)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [hne1, hne2]

private lemma evenBotPbot_low_row {p : ℕ} (hp : 3 ≤ p) (T : Finset (Fin (p + 1)))
    {x : Fin p} (hx : x.1 ≤ p - 2) (hxT : (⟨x.1, by omega⟩ : Fin (p + 1)) ∈ T) {u : Fin p}
    (hu : u = x ∨ u = (cycSucc (by omega)).symm x ∨
      u = (cycSucc (by omega)).symm ((cycSucc (by omega)).symm x)) :
    evenBotPbot p hp T (evenGroupSwap hp u) 0 ∨ evenBotPbot p hp T (evenGroupSwap hp u) 1 := by
  let σ := cycSucc (by omega : 1 ≤ p)
  have hu_lin : u.1 = x.1 ∨ (u.1 + 1 < p ∧ x.1 = u.1 + 1) ∨ (u.1 + 1 = p ∧ x.1 = 0) ∨
      (u.1 + 2 < p ∧ x.1 = u.1 + 2) ∨ (u.1 + 2 = p ∧ x.1 = 0) ∨ (u.1 + 1 = p ∧ x.1 = 1) := by
    rcases hu with rfl | h1 | h2
    · exact Or.inl rfl
    · rcases (cycSucc_eq_iff (by omega) u x).mp (by simpa [σ] using congrArg σ h1.symm) with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · have h2' : x.1 = (u.1 + 2) % p := by
        have hss : σ (σ u) = x := by simpa [σ] using congrArg (fun z ↦ σ (σ z)) h2
        rw [← hss]; exact cycSucc_iterate_val (by omega) 2 u
      have hu_lt := u.2
      by_cases hlt2 : u.1 + 2 < p
      · rw [Nat.mod_eq_of_lt hlt2] at h2'; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hlt2, h2'⟩)))
      · by_cases heq2 : u.1 + 2 = p
        · rw [heq2, Nat.mod_self] at h2'
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨heq2, h2'⟩))))
        · rw [show u.1 + 2 = 1 + p by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at h2'
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, h2'⟩))))
  let g := evenGroupSwap hp u
  have hg_val : g.1 = if u.1 = p - 2 then p - 1 else if u.1 = p - 1 then p - 2 else u.1 :=
    evenGroupSwap_val hp u
  have hu_bound := u.2
  have hmem_of_eq : ∀ (a : ℕ) (ha : a < p + 1), a = x.1 → (⟨a, ha⟩ : Fin (p + 1)) ∈ T :=
    fun a ha hax ↦ (Fin.ext hax : (⟨a, ha⟩ : Fin (p + 1)) = ⟨x.1, by omega⟩) ▸ hxT
  change evenBotPbot p hp T g 0 ∨ evenBotPbot p hp T g 1; unfold evenBotPbot
  rw [show (0 : Fin 2).1 = 0 from rfl, show (1 : Fin 2).1 = 1 from rfl]
  by_cases hg_lt : g.1 < p - 2
  · simp only [dite_eq_left hg_lt, ↓reduceIte]
    have hgu : g.1 = u.1 := by split_ifs at hg_val <;> omega
    rcases hu_lin with h | h | h | h | h | h <;> try omega
    · exact Or.inl (hmem_of_eq _ _ (by omega))
    · exact Or.inr (Or.inl (hmem_of_eq _ _ (by omega)))
    · exact Or.inr (Or.inr (hmem_of_eq _ _ (by omega)))
  · simp only [dite_eq_right hg_lt]
    by_cases hg_eq : g.1 = p - 2
    · simp only [ite_eq_left hg_eq, ↓reduceIte]
      have hu_eq : u.1 = p - 1 := by split_ifs at hg_val <;> omega
      rcases hu_lin with h | h | (h | h | h | h) <;> try omega
      · exact Or.inr (Or.inl (hmem_of_eq _ _ (by omega)))
      · exact Or.inl (Or.inl (hmem_of_eq _ _ (by omega)))
    · simp only [ite_eq_right hg_eq, ↓reduceIte]
      have hu_eq : u.1 = p - 2 := by have := g.2; split_ifs at hg_val <;> omega
      rcases hu_lin with h | h | h | h | h | h <;> try omega
      · exact Or.inl (hmem_of_eq _ _ (by omega))
      · exact Or.inr (Or.inl (hmem_of_eq _ _ (by omega)))

/-- For even $k \ge 1$, `trial2EvenMatrix k` has no $k \times k$ zero minor. -/
lemma hasNoZeroMinor_trial2EvenMatrix {k : ℕ} (hk : 1 ≤ k) (heven : Even k) :
    HasNoZeroMinor k (trial2EvenMatrix k) := by
  rcases heven with ⟨q, rfl⟩; unfold trial2EvenMatrix; split_ifs with hk4
  · exact hasNoZeroMinor_trial1Matrix hk
  · generalize hp_def : (q + q + 2) / 2 = p
    have hp_eq : p = q + 1 := by omega
    have hp3 : 3 ≤ p := by omega
    rw [hasNoZeroMinor_iff_card_nonnull_cols hk (by omega)]
    intro R hR; rw [show 2 * (q + q) + 1 - (q + q) + 1 = 2 * q + 2 by omega]
    let Rtop := R.filter (fun i : Fin (2 * (q + q) + 1) ↦ i.1 < (q + q) - 2)
    let U := sliceFinset R (by omega : ((q + q) - 2) + p ≤ 2 * (q + q) + 1)
    let T := sliceFinset R (by omega : (((q + q) - 2) + p) + (p + 1) ≤ 2 * (q + q) + 1)
    have hpart : #Rtop + #U + #T = 2 * q := by
      have hp := card_partition_three
        (show ((q + q) - 2) + p + (p + 1) = 2 * (q + q) + 1 by omega) R
      change #Rtop + #U + #T = #R at hp; omega
    have hRtop_le : #Rtop ≤ 2 * q - 2 := by
      have := card_top_rows_le (d := (q + q) - 2) R; change #Rtop ≤ (q + q) - 2 at this; omega
    let rp1 : Fin (p + 1) := ⟨p - 1, by omega⟩; let rp : Fin (p + 1) := ⟨p, by omega⟩
    let extra : ℕ := if rp1 ∈ T ∨ rp ∈ T then 1 else 0
    have hextra : extra ≤ #(Finset.univ.filter (fun c : Fin (2 * p + 1) ↦
        2 * p ≤ c.1 ∧ ∃ r ∈ T, trial2EvenBot p r c ≠ 0)) := by
      dsimp [extra]; split_ifs with hex
      · refine Finset.card_pos.mpr ⟨⟨2 * p, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, ?_⟩⟩
        rcases hex with hp1T | hpT <;> [refine ⟨rp1, hp1T, ?_⟩; refine ⟨rp, hpT, ?_⟩] <;>
          (rw [trial2EvenBot_apply]; dsimp [rp1, rp];
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega)]; simp)
      · exact Nat.zero_le _
    let Pbot := evenBotPbot p hp3 T
    classical
    obtain ⟨hcov_sum, hcov_H⟩ := mkBlockMatrix_nonnull_cols_cover
      (B := trial2EvenBot p) (by omega) (by omega) (by omega) R Pbot extra
      (fun g c h ↦ evenBotPbot_imp_mem hp3 h) hextra
    let b : Fin p → ℕ := fun g ↦ (if Pbot g 0 then 1 else 0) + (if Pbot g 1 then 1 else 0)
    let H₁ := Finset.univ.filter (fun g : Fin p ↦ 1 ≤ b g)
    let H₂ := Finset.univ.filter (fun g : Fin p ↦ b g = 2)
    have hmem_H₁ : ∀ g : Fin p, Pbot g 0 ∨ Pbot g 1 → g ∈ H₁ := fun g hg ↦ by
      simp only [H₁, b, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hg with h0 | h1 <;> [simp [h0]; simp [h1]]
    have hmem_H₂ : ∀ g : Fin p, Pbot g 0 ∧ Pbot g 1 → g ∈ H₂ := fun g ⟨h0, h1⟩ ↦ by
      simp [H₂, b, h0, h1]
    have hp1_H₁ : rp1 ∈ T →
        (⟨p - 3, by omega⟩ : Fin p) ∈ H₁ ∧ (⟨p - 2, by omega⟩ : Fin p) ∈ H₁ := fun hp1T ↦
      ⟨hmem_H₁ _ (Or.inr (by
        unfold Pbot evenBotPbot; rw [dite_eq_left (by dsimp; omega)]; dsimp
        exact Or.inr ((Fin.ext (by dsimp [rp1]; omega) : ⟨p - 3 + 2, _⟩ = rp1) ▸ hp1T))),
       hmem_H₁ _ (Or.inr (by
        unfold Pbot evenBotPbot; rw [dite_eq_right (by dsimp; omega), ite_eq_left rfl]
        exact Or.inr hp1T))⟩
    have hp_H₁ : rp ∈ T →
        (⟨p - 2, by omega⟩ : Fin p) ∈ H₁ ∧ (⟨p - 1, by omega⟩ : Fin p) ∈ H₁ := fun hpT ↦
      ⟨hmem_H₁ _ (Or.inl (by
        unfold Pbot evenBotPbot; rw [dite_eq_right (by dsimp; omega), ite_eq_left rfl]
        exact Or.inr hpT)),
       hmem_H₁ _ (Or.inr (by
        unfold Pbot evenBotPbot
        rw [dite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)]; exact Or.inr hpT))⟩
    let S₀ := sliceFinset T (by omega : 0 + (p - 1) ≤ p + 1)
    let embP : Fin (p - 1) ↪ Fin p := ⟨fun x ↦ ⟨x.1, by have := x.2; omega⟩,
      fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
    let S : Finset (Fin p) := S₀.map embP; let Thigh := T.filter (fun r : Fin (p + 1) ↦ p - 1 ≤ r.1)
    have hScard : #S = #S₀ := Finset.card_map embP
    have hSle : #S ≤ p - 1 := by rw [hScard]; simpa using Finset.card_le_univ S₀
    have hS_add_high : #S + #Thigh = #T := by
      rw [hScard, card_sliceFinset]
      have hpT := Finset.card_filter_add_card_filter_not
        (fun r : Fin (p + 1) ↦ r.1 < p - 1) (s := T)
      have heq1 : T.filter (fun r : Fin (p + 1) ↦ 0 ≤ r.1 ∧ r.1 < 0 + (p - 1)) =
          T.filter (fun r : Fin (p + 1) ↦ r.1 < p - 1) := by ext r; simp
      have heq2 : T.filter (fun r : Fin (p + 1) ↦ ¬ r.1 < p - 1) = Thigh := by
        ext r; simp only [Thigh, Finset.mem_filter, not_lt]
      rw [heq1, ← heq2]; exact hpT
    let σ := cycSucc (by omega : 1 ≤ p); let ψ := evenGroupSwap hp3
    have hS_mem : ∀ x ∈ S, x.1 ≤ p - 2 ∧ (⟨x.1, by omega⟩ : Fin (p + 1)) ∈ T := by
      intro x hx; rw [Finset.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx
      have hyT := (mem_sliceFinset_iff T (by omega : 0 + (p - 1) ≤ p + 1) y).mp hy
      have hy_val : (embP y).1 = y.1 := rfl
      have hy_lt : y.1 + 1 < p := by have := y.2; omega
      exact ⟨by rw [hy_val]; omega, (Fin.ext (show 0 + y.1 = (embP y).1 by rw [hy_val, zero_add]) :
        (⟨0 + y.1, by omega⟩ : Fin (p + 1)) = ⟨(embP y).1, by omega⟩) ▸ hyT⟩
    have hS_sub_H₁ :
        (S ∪ S.image σ.symm ∪ S.image (fun x ↦ σ.symm (σ.symm x))).image ψ ⊆ H₁ := by
      intro g hg; rw [Finset.mem_image] at hg; obtain ⟨u, hu, rfl⟩ := hg
      apply hmem_H₁; simp only [Finset.mem_union, Finset.mem_image] at hu
      rcases hu with ((hu | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
      · exact evenBotPbot_low_row hp3 T (hS_mem u hu).1 (hS_mem u hu).2 (Or.inl rfl)
      · exact evenBotPbot_low_row hp3 T (hS_mem x hx).1 (hS_mem x hx).2 (Or.inr (Or.inl rfl))
      · exact evenBotPbot_low_row hp3 T (hS_mem x hx).1 (hS_mem x hx).2 (Or.inr (Or.inr rfl))
    by_cases hT0 : #T = 0
    · have hTe : T = ∅ := Finset.card_eq_zero.mp hT0
      have hb0 : ∀ g, b g = 0 := fun g ↦ by simp [b, Pbot, evenBotPbot, hTe]
      change #Rtop + (∑ g : Fin p, if g ∈ U then 2 else b g) + extra ≤ _ at hcov_sum
      rw [show (∑ g : Fin p, if g ∈ U then 2 else b g) = 2 * #U by
        simp [hb0, Finset.sum_ite_mem, mul_comm]] at hcov_sum; omega
    · change #Rtop + #H₁ + #(U ∪ H₂) + extra ≤ _ at hcov_H
      by_cases hSphigh : #S = p - 1
      · have hS₀_univ : S₀ = Finset.univ :=
          Finset.eq_univ_of_card S₀ (by rw [← hScard, hSphigh]; simp)
        have hall : ∀ r : Fin (p + 1), r.1 ≤ p - 2 → r ∈ T := fun r hrle ↦ by
          have hy : (⟨r.1, by omega⟩ : Fin (p - 1)) ∈ S₀ := hS₀_univ ▸ Finset.mem_univ _
          simpa using (mem_sliceFinset_iff T (by omega : 0 + (p - 1) ≤ p + 1) ⟨r.1, by omega⟩).mp hy
        have hH₂_all : H₂ = Finset.univ := by
          ext g; simp only [Finset.mem_univ, iff_true]; apply hmem_H₂
          unfold Pbot evenBotPbot; have hg := g.2
          rw [show (0 : Fin 2).1 = 0 from rfl, show (1 : Fin 2).1 = 1 from rfl]
          by_cases hg1 : g.1 < p - 2
          · simp only [dite_eq_left hg1, ↓reduceIte]
            exact ⟨hall ⟨g.1, by omega⟩ (by dsimp; omega),
              Or.inl (hall ⟨g.1 + 1, by omega⟩ (by dsimp; omega))⟩
          · simp only [dite_eq_right hg1]
            by_cases hg2 : g.1 = p - 2
            · simp only [ite_eq_left hg2, ↓reduceIte]
              exact ⟨Or.inl (hall ⟨1, by omega⟩ (by dsimp; omega)),
                Or.inl (hall ⟨0, by omega⟩ (by dsimp; omega))⟩
            · simp only [ite_eq_right hg2, ↓reduceIte]
              exact ⟨hall ⟨p - 2, by omega⟩ (by dsimp; omega),
                Or.inl (hall ⟨0, by omega⟩ (by dsimp; omega))⟩
        have hH₁_all : H₁ = Finset.univ := by
          ext g; simp only [Finset.mem_univ, iff_true]
          have hgH₂ : g ∈ H₂ := hH₂_all ▸ Finset.mem_univ g
          simp only [H₁, H₂, Finset.mem_filter, Finset.mem_univ, true_and] at hgH₂ ⊢; omega
        have h1 : #H₁ = p := by rw [hH₁_all, Finset.card_fin]
        have h2 : p ≤ #(U ∪ H₂) := (hH₂_all ▸ (Finset.card_fin p).symm).trans_le
          (Finset.card_le_card Finset.subset_union_right)
        omega
      · have hSle2 : #S ≤ p - 2 := by omega
        have hex_pos : 1 ≤ #Thigh → (rp1 ∈ T ∨ rp ∈ T) ∧ extra = 1 := fun hpos ↦ by
          obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos; obtain ⟨hrT, hrge⟩ := Finset.mem_filter.mp hr
          have hor : rp1 ∈ T ∨ rp ∈ T := by
            by_cases heq : r.1 = p - 1
            · exact Or.inl ((Fin.ext heq : r = rp1) ▸ hrT)
            · exact Or.inr ((Fin.ext (by have := r.2; dsimp [rp]; omega) : r = rp) ▸ hrT)
          exact ⟨hor, by dsimp [extra]; exact ite_eq_left hor⟩
        by_cases hTh_le1 : #Thigh ≤ 1
        · by_cases hS0 : #S = 0
          · obtain ⟨hor_high, hex_one⟩ := hex_pos (by omega)
            have hH₁_ge2 : 2 ≤ #H₁ := by
              rcases hor_high with hp1T | hpT
              · obtain ⟨h1, h2⟩ := hp1_H₁ hp1T
                have hne : (⟨p - 3, by omega⟩ : Fin p) ≠ ⟨p - 2, by omega⟩ := by
                  simp [Fin.ext_iff]; omega
                exact (Finset.card_pair hne).symm.trans_le
                  (Finset.card_le_card (Finset.insert_subset h1 (by simpa using h2)))
              · obtain ⟨h1, h2⟩ := hp_H₁ hpT
                have hne : (⟨p - 2, by omega⟩ : Fin p) ≠ ⟨p - 1, by omega⟩ := by
                  simp [Fin.ext_iff]; omega
                exact (Finset.card_pair hne).symm.trans_le
                  (Finset.card_le_card (Finset.insert_subset h1 (by simpa using h2)))
            have hU_le : #U ≤ #(U ∪ H₂) := Finset.card_le_card Finset.subset_union_left; omega
          · have hex_eq : extra = #Thigh := by
              by_cases h0 : #Thigh = 0
              · have hnot : ¬ (rp1 ∈ T ∨ rp ∈ T) := by
                  rintro (hp1T | hpT)
                  · have hm : rp1 ∈ Thigh := Finset.mem_filter.mpr ⟨hp1T, le_rfl⟩
                    have := Finset.card_pos.mpr ⟨rp1, hm⟩; omega
                  · have hm : rp ∈ Thigh := Finset.mem_filter.mpr ⟨hpT, by dsimp [rp]; omega⟩
                    have := Finset.card_pos.mpr ⟨rp, hm⟩; omega
                dsimp [extra]; rw [ite_eq_right hnot, h0]
              · rw [(hex_pos (by omega)).2]; omega
            have hH₁_ge : #S + 2 ≤ #H₁ :=
              (card_union_cycPred_two_ge (by omega) (by omega) hSle2).trans
                ((Finset.card_image_of_injective _ ψ.injective).symm.trans_le
                  (Finset.card_le_card hS_sub_H₁))
            have hU_le : #U ≤ #(U ∪ H₂) := Finset.card_le_card Finset.subset_union_left; omega
        · obtain ⟨_, hex_one⟩ := hex_pos (by omega)
          have hTh_sub : Thigh ⊆ {rp1, rp} := fun r hr ↦ by
            have hrge := (Finset.mem_filter.mp hr).2
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_cases heq : r.1 = p - 1
            exacts [Or.inl (Fin.ext heq), Or.inr (Fin.ext (by have := r.2; dsimp [rp]; omega))]
          have hrp_ne : rp1 ≠ rp := by simp [rp1, rp, Fin.ext_iff]; omega
          have hTh_le2 : #Thigh ≤ 2 :=
            (Finset.card_le_card hTh_sub).trans (Finset.card_pair hrp_ne).le
          have hTh_eq : Thigh = {rp1, rp} :=
            Finset.eq_of_subset_of_card_le hTh_sub (by rw [Finset.card_pair hrp_ne]; omega)
          have hp1T : rp1 ∈ T := (Finset.mem_filter.mp (by rw [hTh_eq]; simp : rp1 ∈ Thigh)).1
          have hpT : rp ∈ T := (Finset.mem_filter.mp (by rw [hTh_eq]; simp : rp ∈ Thigh)).1
          obtain ⟨hg_p3, hg_p2⟩ := hp1_H₁ hp1T; obtain ⟨_, hg_p1⟩ := hp_H₁ hpT
          let xp1 : Fin p := ⟨p - 1, by omega⟩
          have hxp1_notS : xp1 ∉ S := fun hx ↦ by
            have := (hS_mem xp1 hx).1; dsimp [xp1] at this; omega
          let S' : Finset (Fin p) := insert xp1 S
          have hS'card : #S' = #S + 1 := Finset.card_insert_of_notMem hxp1_notS
          have hS'_sub_H₁ :
              (S' ∪ S'.image σ.symm ∪ S'.image (fun x ↦ σ.symm (σ.symm x))).image ψ ⊆ H₁ := by
            intro g hg; rw [Finset.mem_image] at hg; obtain ⟨u, hu, rfl⟩ := hg
            simp only [S', Finset.mem_union, Finset.mem_image, Finset.mem_insert] at hu
            have hxp1_case : ∀ z : Fin p,
                (z = xp1 ∨ z = σ.symm xp1 ∨ z = σ.symm (σ.symm xp1)) → ψ z ∈ H₁ := by
              intro z hz; rcases hz with rfl | rfl | rfl
              · rw [show ψ xp1 = ⟨p - 2, by omega⟩ by simp [ψ, evenGroupSwap, xp1]]; exact hg_p2
              · rw [show σ.symm xp1 = ⟨p - 2, by omega⟩ from cycPred_last_one hp3,
                  show ψ ⟨p - 2, by omega⟩ = ⟨p - 1, by omega⟩ by simp [ψ, evenGroupSwap]]
                exact hg_p1
              · rw [show σ.symm (σ.symm xp1) = ⟨p - 3, by omega⟩ from cycPred_last_two hp3,
                  show ψ ⟨p - 3, by omega⟩ = ⟨p - 3, by omega⟩ from
                    Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
                      (by simp [Fin.ext_iff]; omega)]; exact hg_p3
            rcases hu with ((rfl | huS) | ⟨x, rfl | hxS, rfl⟩) | ⟨x, rfl | hxS, rfl⟩
            exacts [hxp1_case xp1 (Or.inl rfl),
              hS_sub_H₁ (Finset.mem_image_of_mem _
                (Finset.mem_union_left _ (Finset.mem_union_left _ huS))),
              hxp1_case _ (Or.inr (Or.inl rfl)),
              hS_sub_H₁ (Finset.mem_image_of_mem _
                (Finset.mem_union_left _
                  (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxS)))),
              hxp1_case _ (Or.inr (Or.inr rfl)),
              hS_sub_H₁ (Finset.mem_image_of_mem _
                (Finset.mem_union_right _
                  (Finset.mem_image_of_mem (fun y ↦ σ.symm (σ.symm y)) hxS)))]
          by_cases hS_lt : #S < p - 2
          · have hH₁_ge : #S' + 2 ≤ #H₁ :=
              (card_union_cycPred_two_ge (by omega) (by omega) (by omega)).trans
                ((Finset.card_image_of_injective _ ψ.injective).symm.trans_le
                  (Finset.card_le_card hS'_sub_H₁))
            have hU_le : #U ≤ #(U ∪ H₂) := Finset.card_le_card Finset.subset_union_left; omega
          · obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp
              (show #(Tᶜ) = 1 by rw [Finset.card_compl, Fintype.card_fin]; omega)
            have hmemT : ∀ r : Fin (p + 1), r ∈ T ↔ r ≠ r₀ := fun r ↦ by
              rw [← Finset.notMem_compl, hr₀, Finset.mem_singleton]
            have hH₁_eq_p : #H₁ = p := le_antisymm (by simpa using Finset.card_le_univ H₁) <|
              (by omega : p ≤ #S' + 1).trans <|
                (card_union_image_cycPred_ge (by omega) (by omega) (by omega)).trans <|
                  (Finset.card_le_card Finset.subset_union_left).trans <|
                    (Finset.card_image_of_injective _ ψ.injective).symm.trans_le
                      (Finset.card_le_card hS'_sub_H₁)
            let g_bad : Fin p :=
              if h : r₀.1 < p - 2 then ⟨r₀.1, by omega⟩ else ⟨p - 1, by omega⟩
            have hH₂_sub : Finset.univ.erase g_bad ⊆ H₂ := fun g hg ↦ by
              have hg_ne : g ≠ g_bad := Finset.ne_of_mem_erase hg
              apply hmem_H₂; unfold Pbot evenBotPbot; have hg_lt := g.2
              rw [show (0 : Fin 2).1 = 0 from rfl, show (1 : Fin 2).1 = 1 from rfl]
              by_cases hg1 : g.1 < p - 2
              · simp only [dite_eq_left hg1, ↓reduceIte]
                refine ⟨(hmemT _).mpr fun heq ↦ hg_ne ?_, ?_⟩
                · have hr₀_val : r₀.1 = g.1 := (congrArg Fin.val heq).symm
                  dsimp [g_bad]; rw [dite_eq_left (by omega)]; ext; exact hr₀_val.symm
                · by_cases h1 : (⟨g.1 + 1, by omega⟩ : Fin (p + 1)) = r₀
                  · exact Or.inr ((hmemT _).mpr fun h2 ↦ by
                      have := congrArg Fin.val (h1.trans h2.symm); dsimp at this; omega)
                  · exact Or.inl ((hmemT _).mpr h1)
              · simp only [dite_eq_right hg1]
                by_cases hg2 : g.1 = p - 2
                · simp only [ite_eq_left hg2, ↓reduceIte]; exact ⟨Or.inr hpT, Or.inr hp1T⟩
                · simp only [ite_eq_right hg2, ↓reduceIte]
                  have hg3 : g.1 = p - 1 := by omega
                  refine ⟨(hmemT _).mpr fun heq ↦ hg_ne ?_, Or.inr hpT⟩
                  have hr₀_val : r₀.1 = p - 2 := (congrArg Fin.val heq).symm
                  dsimp [g_bad]; rw [dite_eq_right (by omega)]; ext; exact hg3
            have hH₂_ge : p - 1 ≤ #H₂ :=
              (by simp : p - 1 = #(Finset.univ.erase g_bad)).le.trans (Finset.card_le_card hH₂_sub)
            have hH₂_le : #H₂ ≤ #(U ∪ H₂) := Finset.card_le_card Finset.subset_union_right; omega

/-- Upper bound for even $k \ge 1$: $\alpha(k, 2k + 1) \le (7k + 12) / 2$. -/
theorem alpha_odd_mid_le_seven_mul_even {k : ℕ} (hk : 1 ≤ k) (heven : Even k) :
    alpha k (2 * k + 1) ≤ (7 * k + 12) / 2 :=
  (alpha_le_onesCount (isZeroOneMatrix_trial2EvenMatrix k)
    (hasNoZeroMinor_trial2EvenMatrix hk heven)).trans (onesCount_trial2EvenMatrix hk heven).le

/-- Combined Trial 2 upper bound on $\alpha(k, 2k + 1)$ for all $k \ge 1$. -/
theorem alpha_odd_mid_le_trial2 {k : ℕ} (hk : 1 ≤ k) :
    alpha k (2 * k + 1) ≤ if Odd k then (7 * k + 11) / 2 else (7 * k + 12) / 2 := by
  split_ifs with hodd
  · exact alpha_odd_mid_le_seven_mul_odd hk hodd
  · exact alpha_odd_mid_le_seven_mul_even hk (Nat.not_odd_iff_even.mp hodd)
end Trial2Even

/-! ## Small-$k$ Values and Specializations -/
section SmallValues

/-- Upper bound specialization at $k = 2$: $\alpha(2, 5) \le 13$. -/
theorem alpha_two_five_le : alpha 2 5 ≤ 13 := by
  simpa using alpha_odd_mid_le_seven_mul_even (k := 2) (by omega) ⟨1, rfl⟩

/-- Exact value at $k = 2$: $\alpha(2, 5) = 13$. -/
theorem alpha_two_five : alpha 2 5 = 13 := by
  apply le_antisymm alpha_two_five_le
  obtain ⟨A, h01, hA, hcnt⟩ :=
    exists_isZeroOneMatrix_onesCount_eq_alpha (k := 2) (n := 5) (by omega) (by omega)
  rw [← hcnt]
  let r : Fin 5 → ℕ := rowSum A; let σ : Equiv.Perm (Fin 5) := Tuple.sort r
  let r' : Fin 5 → ℕ := r ∘ σ; have hmono : Monotone r' := Tuple.monotone_sort r
  let A' := A.submatrix σ (Equiv.refl (Fin 5))
  have h01' : IsZeroOneMatrix A' := h01.submatrix σ (Equiv.refl _)
  have hA' : HasNoZeroMinor 2 A' := (hasNoZeroMinor_submatrix_perm_iff A σ (Equiv.refl _)).mpr hA
  have hr'_eq : ∀ i : Fin 5, rowSum A' i = r' i :=
    fun i ↦ rowSum_submatrix_perm A σ (Equiv.refl _) i
  have hcnt' : onesCount A = ∑ i : Fin 5, r' i := by
    rw [onesCount_eq_sum_rowSum h01]; exact (Equiv.sum_comp σ r).symm
  have hpair : ∀ {i j : Fin 5}, i ≠ j →
      4 ≤ #(Finset.univ.filter (fun c : Fin 5 ↦ ∃ x ∈ ({i, j} : Finset (Fin 5)), A' x c ≠ 0)) :=
    fun hij ↦ by
      simpa using (hasNoZeroMinor_iff_card_nonnull_cols (by omega) (by omega) A').mp hA' _
        (Finset.card_pair hij)
  have h01_ge4 : 4 ≤ r' 0 + r' 1 := by
    have hij : (0 : Fin 5) ≠ 1 := by decide
    have hle := card_nonnull_cols_le_sum_rowSum h01' ({0, 1} : Finset (Fin 5))
    rw [Finset.sum_pair hij, hr'_eq, hr'_eq] at hle; exact (hpair hij).trans hle
  have h01_m : r' 0 ≤ r' 1 := hmono (by decide); have h12_m : r' 1 ≤ r' 2 := hmono (by decide)
  have h23_m : r' 2 ≤ r' 3 := hmono (by decide); have h34_m : r' 3 ≤ r' 4 := hmono (by decide)
  by_cases hr2 : 3 ≤ r' 2
  · rw [hcnt', Fin.sum_univ_five]; omega
  · have hr0_eq : rowSum A' 0 = 2 := by rw [hr'_eq]; omega
    have hr1_eq : rowSum A' 1 = 2 := by rw [hr'_eq]; omega
    have hr2_eq : rowSum A' 2 = 2 := by rw [hr'_eq]; omega
    let supp : Fin 5 → Finset (Fin 5) := fun i ↦ Finset.univ.filter (fun c ↦ A' i c = 1)
    have hcard_supp : ∀ i, #(supp i) = rowSum A' i := fun i ↦ (rowSum_eq_card_filter h01' i).symm
    have hdisj_pair : ∀ {i j : Fin 5}, i ≠ j → rowSum A' i = 2 → rowSum A' j = 2 →
        Disjoint (supp i) (supp j) := fun {i j} hij hi2 hj2 ↦ by
      have hunion_eq : supp i ∪ supp j =
          Finset.univ.filter (fun c : Fin 5 ↦ ∃ x ∈ ({i, j} : Finset (Fin 5)), A' x c ≠ 0) := by
        ext c; simp only [supp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, h01'.ne_zero_iff_eq_one]
        exact ⟨fun h ↦ by rcases h with hc | hc; exacts [⟨i, Or.inl rfl, hc⟩, ⟨j, Or.inr rfl, hc⟩],
          fun ⟨x, hx, hc⟩ ↦ by rcases hx with rfl | rfl; exacts [Or.inl hc, Or.inr hc]⟩
      have hcard_u : 4 ≤ #(supp i ∪ supp j) := hunion_eq ▸ hpair hij
      have hadd := Finset.card_union_add_card_inter (supp i) (supp j)
      rw [hcard_supp i, hcard_supp j, hi2, hj2] at hadd
      exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
    have hd01 := hdisj_pair (by decide : (0 : Fin 5) ≠ 1) hr0_eq hr1_eq
    have hd01_2 : Disjoint (supp 0 ∪ supp 1) (supp 2) := Finset.disjoint_union_left.mpr
      ⟨hdisj_pair (by decide) hr0_eq hr2_eq, hdisj_pair (by decide) hr1_eq hr2_eq⟩
    have hcard6 : #(supp 0 ∪ supp 1 ∪ supp 2) = 6 := by
      rw [Finset.card_union_of_disjoint hd01_2, Finset.card_union_of_disjoint hd01,
        hcard_supp 0, hcard_supp 1, hcard_supp 2, hr0_eq, hr1_eq, hr2_eq]
    have hle5 : #(supp 0 ∪ supp 1 ∪ supp 2) ≤ 5 := (Finset.card_le_univ _).trans (by simp)
    omega

/-- Upper bound specialization at $k = 3$: $\alpha(3, 7) \le 16$. -/
theorem alpha_three_seven_le : alpha 3 7 ≤ 16 := by
  simpa using alpha_odd_mid_le_seven_mul_odd (k := 3) (by omega) ⟨1, rfl⟩

/-- Upper bound specialization at $k = 4$: $\alpha(4, 9) \le 20$. -/
theorem alpha_four_nine_le : alpha 4 9 ≤ 20 := by
  simpa using alpha_odd_mid_le_seven_mul_even (k := 4) (by omega) ⟨2, rfl⟩

/-- In `trial1Matrix 2`, exactly `1` row has row sum equal to `1`. -/
theorem card_rowSum_eq_one_trial1Matrix_two :
    #(Finset.univ.filter (fun i : Fin 5 ↦ rowSum (trial1Matrix 2) i = 1)) = 1 := by decide

/-- In `trial2EvenMatrix 4`, exactly `2` rows have row sum equal to `1`. -/
theorem card_rowSum_eq_one_trial2EvenMatrix_four :
    #(Finset.univ.filter (fun i : Fin 9 ↦ rowSum (trial2EvenMatrix 4) i = 1)) = 2 := by decide

/-- Explicit entrywise formula for the $7 \times 7$ Trial 2 matrix `trial2OddMatrix 3`. -/
theorem trial2OddMatrix_three_apply (i j : Fin 7) :
    trial2OddMatrix 3 i j =
      if (i.1 = 0 ∧ j.1 = 0) ∨
         (i.1 = 1 ∧ (j.1 = 1 ∨ j.1 = 2)) ∨
         (i.1 = 2 ∧ (j.1 = 3 ∨ j.1 = 4)) ∨
         (i.1 = 3 ∧ (j.1 = 5 ∨ j.1 = 6)) ∨
         (i.1 = 4 ∧ (j.1 = 1 ∨ j.1 = 4 ∨ j.1 = 6)) ∨
         (i.1 = 5 ∧ (j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 6)) ∨
         (i.1 = 6 ∧ (j.1 = 2 ∨ j.1 = 4 ∨ j.1 = 5)) then 1 else 0 := by
  rcases i with ⟨a, ha⟩; rcases j with ⟨b, hb⟩; revert a ha b hb; decide

end SmallValues

end Papers.arxiv_2011_15010
