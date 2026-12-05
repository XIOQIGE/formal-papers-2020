module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Noga Alon, Ron Holzman, "Near-sunflowers and focal families", arXiv:2010.05992v1,
https://arxiv.org/abs/2010.05992, DOI: https://doi.org/10.1007/s11856-023-2500-1. Original
paper copyright (c) 2020 the author(s) (published in Israel Journal of Mathematics, 2023),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2010_05992.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Fintype.Pi

/-!
# One-Sided Focal Families: Uniform and General Bounds (Section 5)

Formalization of Section 5 of Alon–Holzman, *Near-sunflowers and focal families*
(`arXiv:2010.05992v1`, `near1.tex`), under standard Lean axioms:
- `oneSidedCeil`, `oneSidedUpperSum`, and `oneSidedAsympBase`;
- Theorem 5.2: `maxUniformOneSidedFocalFreeCard_one_le` via double counting over pairwise
  disjoint `⌊k / (r - 1)⌋`-tuples, plus the `b = 0` dual bound
  `maxUniformOneSidedFocalFreeCard_zero_le` via complement symmetry;
- Corollary 5.3: `maxOneSidedFocalFreeCard_le_sum`, `oneSidedUpperSum_eventually_between`,
  `tendsto_oneSidedUpperSum_rpow`, and `maxOneSidedFocalFreeCard_eventually_le`;
- Specializations to `r = 3` (`5 / 4`, Erdős–Frankl–Füredi) and `r = 4` (`< 2 ^ (47 / 100)`),
  and concrete witness `oneSided_witness_three_four_two` (`r = 3, n = 4, k = 2`).
-/

public section

namespace Papers.arxiv_2010_05992

open Finset

/-! ### Core Definitions -/

/-- Ceiling parameter `⌈(r - 2) * k / (r - 1)⌉` appearing in Theorem 5.2 and Corollary 5.3. -/
@[expose] noncomputable def oneSidedCeil (r k : ℕ) : ℕ :=
  ⌈((r : ℝ) - 2) * (k : ℝ) / ((r : ℝ) - 1)⌉₊

theorem oneSidedCeil_def (r k : ℕ) :
    oneSidedCeil r k = ⌈((r : ℝ) - 2) * (k : ℝ) / ((r : ℝ) - 1)⌉₊ := rfl

/-- Exact natural-number formula for `oneSidedCeil r k` when `2 ≤ r`. -/
theorem oneSidedCeil_eq_div {r k : ℕ} (hr : 2 ≤ r) :
    oneSidedCeil r k = ((r - 2) * k + (r - 2)) / (r - 1) :=
  ceil_sub_two_mul_div_sub_one hr

/-- Complement formula `oneSidedCeil r k = k - k / (r - 1)` when `2 ≤ r`. -/
theorem oneSidedCeil_eq_sub_div {r k : ℕ} (hr : 2 ≤ r) :
    oneSidedCeil r k = k - k / (r - 1) := by
  rw [oneSidedCeil_eq_div hr]
  have hm : 0 < r - 1 := by omega
  have hmul_le := Nat.mul_div_le k (r - 1)
  have hlt_mul := Nat.lt_mul_div_succ k hm
  have hr_eq : (r - 1) * (k - k / (r - 1)) + (r - 1) * (k / (r - 1)) = (r - 1) * k := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.div_le_self k (r - 1))]
  have hr2_eq : (r - 2) * k + k = (r - 1) * k := by
    calc (r - 2) * k + k = (r - 2 + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
      _ = (r - 1) * k := by congr 1; omega
  have h1 : (r - 1) * (k / (r - 1) + 1) = (r - 1) * (k / (r - 1)) + (r - 1) := by ring
  have h2 : (r - 1) * (k - k / (r - 1) + 1) = (r - 1) * (k - k / (r - 1)) + (r - 1) := by ring
  have hlo : (r - 1) * (k - k / (r - 1)) ≤ (r - 2) * k + (r - 2) := by omega
  have hhi : (r - 2) * k + (r - 2) < (r - 1) * (k - k / (r - 1) + 1) := by omega
  exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hhi))
    ((Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact hlo))

/-- `oneSidedCeil r k ≤ k` when `2 ≤ r`. -/
theorem oneSidedCeil_le {r k : ℕ} (hr : 2 ≤ r) : oneSidedCeil r k ≤ k := by
  rw [oneSidedCeil_eq_sub_div hr]; exact Nat.sub_le k _

/-- Summation upper bound `∑_{k=0}^n C(n, s_k) / C(k, s_k)` in Corollary 5.3. -/
@[expose] noncomputable def oneSidedUpperSum (r n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (n.choose (oneSidedCeil r k) : ℝ) / (k.choose (oneSidedCeil r k) : ℝ)

theorem oneSidedUpperSum_def (r n : ℕ) :
    oneSidedUpperSum r n = ∑ k ∈ Finset.range (n + 1),
      (n.choose (oneSidedCeil r k) : ℝ) / (k.choose (oneSidedCeil r k) : ℝ) := rfl

/-- Exponential asymptotic base `1 + (r - 2) / (r - 1) ^ ((r - 1) / (r - 2))` in Corollary 5.3. -/
@[expose] noncomputable def oneSidedAsympBase (r : ℕ) : ℝ :=
  1 + ((r : ℝ) - 2) / ((r : ℝ) - 1) ^ (((r : ℝ) - 1) / ((r : ℝ) - 2))

theorem oneSidedAsympBase_def (r : ℕ) :
    oneSidedAsympBase r =
      1 + ((r : ℝ) - 2) / ((r : ℝ) - 1) ^ (((r : ℝ) - 1) / ((r : ℝ) - 2)) := rfl

/-! ### Theorem 5.2: Uniform One-Sided Focal-Free Bound -/

private noncomputable def disjTuples (m q : ℕ) {α : Type*} (B : Finset α) :
    Finset (Fin m → Finset α) := by
  classical
  exact (Fintype.piFinset fun _ : Fin m ↦ B.powersetCard q).filter
    fun T ↦ Pairwise fun j₁ j₂ ↦ Disjoint (T j₁) (T j₂)

private lemma mem_disjTuples {m q : ℕ} {α : Type*} {B : Finset α}
    {T : Fin m → Finset α} :
    T ∈ disjTuples m q B ↔
      (∀ j, T j ⊆ B ∧ #(T j) = q) ∧ Pairwise fun j₁ j₂ ↦ Disjoint (T j₁) (T j₂) := by
  classical simp [disjTuples, Fintype.mem_piFinset, mem_powersetCard]

private lemma card_disjTuples_eq_of_card_eq {m q n N : ℕ} {B : Finset (Fin n)} (hBN : #B = N) :
    #(disjTuples m q B) = #(disjTuples m q (Finset.univ : Finset (Fin N))) := by
  classical
  let e : B ≃ Fin N := B.equivFinOfCardEq hBN
  let emb : Fin N ↪ Fin n := ⟨fun x ↦ (e.symm x).1, fun x y h ↦ e.symm.injective (Subtype.ext h)⟩
  refine (Finset.card_bij (fun (R : Fin m → Finset (Fin N)) _ j ↦ (R j).map emb) ?_ ?_ ?_).symm
  · intro R hR; obtain ⟨hRq, hRdisj⟩ := mem_disjTuples.mp hR
    refine mem_disjTuples.mpr ⟨fun j ↦ ⟨fun y hy ↦ ?_, by rw [card_map]; exact (hRq j).2⟩,
      fun j₁ j₂ hne ↦ by
        dsimp only; rw [disjoint_left]; rintro y hy₁ hy₂
        obtain ⟨x₁, hx₁, rfl⟩ := mem_map.mp hy₁; obtain ⟨x₂, hx₂, heq⟩ := mem_map.mp hy₂
        exact disjoint_left.mp (hRdisj hne) hx₁ ((emb.injective heq) ▸ hx₂)⟩
    obtain ⟨x, _, rfl⟩ := mem_map.mp hy; exact (e.symm x).2
  · intro R₁ _ R₂ _ h; ext j x
    exact Finset.ext_iff.mp (Finset.map_injective emb (congrFun h j)) x
  · intro T hT; obtain ⟨hTq, hTdisj⟩ := mem_disjTuples.mp hT
    let R : Fin m → Finset (Fin N) := fun j ↦ Finset.univ.filter fun x ↦ emb x ∈ T j
    have hmap_eq : ∀ j, (R j).map emb = T j := fun j ↦ by
      ext y; simp only [R, mem_map, mem_filter, mem_univ, true_and]; constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy; refine ⟨e ⟨y, (hTq j).1 hy⟩, ?_, ?_⟩
        · change (e.symm (e ⟨y, (hTq j).1 hy⟩)).1 ∈ T j; rw [e.symm_apply_apply]; exact hy
        · change (e.symm (e ⟨y, (hTq j).1 hy⟩)).1 = y; rw [e.symm_apply_apply]
    have hRmem : R ∈ disjTuples m q (Finset.univ : Finset (Fin N)) := by
      refine mem_disjTuples.mpr ⟨fun j ↦ ⟨subset_univ _, ?_⟩, fun j₁ j₂ hne ↦ ?_⟩
      · rw [← card_map (f := emb), hmap_eq j]; exact (hTq j).2
      · dsimp only; rw [disjoint_left]; intro x hx₁ hx₂
        exact disjoint_left.mp (hTdisj hne) (mem_filter.mp hx₁).2 (mem_filter.mp hx₂).2
    exact ⟨R, hRmem, funext hmap_eq⟩

private lemma card_disjTuples_filter_eq {m m' q n : ℕ} (hm : m = m' + 1)
    {A U : Finset (Fin n)} (hUA : U ∈ A.powersetCard q) (j : Fin m) :
    #((disjTuples m q A).filter fun T ↦ T j = U) = #(disjTuples m' q (A \ U)) := by
  classical subst hm; obtain ⟨hUA_sub, hUcard⟩ := mem_powersetCard.mp hUA
  refine Finset.card_bij (fun T _ i ↦ T (j.succAbove i)) ?_ ?_ ?_
  · intro T hT; obtain ⟨hTmem, hTj⟩ := mem_filter.mp hT
    obtain ⟨hTq, hTdisj⟩ := mem_disjTuples.mp hTmem
    exact mem_disjTuples.mpr ⟨fun i ↦ ⟨subset_sdiff.mpr ⟨(hTq _).1, hTj ▸
      hTdisj (Fin.succAbove_ne j i)⟩, (hTq _).2⟩,
      fun _ _ hne ↦ hTdisj (Fin.succAbove_right_injective.ne hne)⟩
  · intro T₁ hT₁ T₂ hT₂ h; ext l x
    rcases eq_or_ne l j with rfl | hlj
    · rw [(mem_filter.mp hT₁).2, (mem_filter.mp hT₂).2]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hlj; rw [congrFun h i]
  · intro S hS; obtain ⟨hSq, hSdisj⟩ := mem_disjTuples.mp hS
    let T : Fin (m' + 1) → Finset (Fin n) := j.insertNth U S
    have hT0 : T j = U := by dsimp [T]; rw [Fin.insertNth_apply_same]
    have hT1 : (fun i ↦ T (j.succAbove i)) = S :=
      funext fun i ↦ by dsimp [T]; rw [Fin.insertNth_apply_succAbove]
    refine ⟨T, mem_filter.mpr ⟨mem_disjTuples.mpr ⟨fun l ↦ ?_, fun l₁ l₂ hne ↦ ?_⟩, hT0⟩, hT1⟩
    · refine j.succAboveCases ?_ (fun i ↦ ?_) l
      · rw [hT0]; exact ⟨hUA_sub, hUcard⟩
      · rw [congrFun hT1 i]; exact ⟨(hSq i).1.trans sdiff_subset, (hSq i).2⟩
    · revert hne
      refine j.succAboveCases ?_ (fun i₁ ↦ ?_) l₁ <;>
        refine j.succAboveCases ?_ (fun i₂ ↦ ?_) l₂ <;> dsimp only
      · intro h; exact absurd rfl h
      · intro _; rw [hT0, congrFun hT1 i₂]; exact (subset_sdiff.mp (hSq i₂).1).2.symm
      · intro _; rw [hT0, congrFun hT1 i₁]; exact (subset_sdiff.mp (hSq i₁).1).2
      · intro h; rw [congrFun hT1 i₁, congrFun hT1 i₂]
        exact hSdisj fun hi ↦ h (congrArg j.succAbove hi)

private lemma card_disjTuples_univ_pos {m' q N : ℕ} (hbound : m' * q ≤ N) :
    0 < #(disjTuples m' q (Finset.univ : Finset (Fin N))) := by
  rw [Finset.card_pos]
  let T : Fin m' → Finset (Fin N) := fun i ↦
    Finset.univ.filter fun x : Fin N ↦ i.1 * q ≤ x.1 ∧ x.1 < (i.1 + 1) * q
  refine ⟨T, mem_disjTuples.mpr ⟨fun i ↦ ⟨subset_univ _, ?_⟩, fun i₁ i₂ hne ↦ ?_⟩⟩
  · have hi1 : (i.1 + 1) * q = i.1 * q + q := by ring
    have hiq : i.1 * q + q ≤ N := by
      have : (i.1 + 1) * q ≤ m' * q := Nat.mul_le_mul_right q i.2; omega
    let f : Fin q → Fin N := fun t ↦ ⟨i.1 * q + t.1, by have := t.2; omega⟩
    have hf_inj : Function.Injective f := fun t₁ t₂ h ↦ by
      have hv : (f t₁).1 = (f t₂).1 := congrArg Fin.val h
      change i.1 * q + t₁.1 = i.1 * q + t₂.1 at hv; exact Fin.ext (by omega)
    have himg : (Finset.univ : Finset (Fin q)).image f = T i := by
      ext x; simp only [mem_image, mem_univ, true_and, T, mem_filter]; constructor
      · rintro ⟨t, rfl⟩; have := t.2
        exact ⟨Nat.le_add_right _ _, by change i.1 * q + t.1 < (i.1 + 1) * q; omega⟩
      · rintro ⟨h1, h2⟩; rw [hi1] at h2
        exact ⟨⟨x.1 - i.1 * q, by omega⟩,
          Fin.ext (by change i.1 * q + (x.1 - i.1 * q) = x.1; omega)⟩
    rw [← himg, card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin]
  · dsimp only; rw [disjoint_left]; intro x hx₁ hx₂
    obtain ⟨h1a, h1b⟩ := (mem_filter.mp hx₁).2; obtain ⟨h2a, h2b⟩ := (mem_filter.mp hx₂).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have : (i₁.1 + 1) * q ≤ i₂.1 * q := Nat.mul_le_mul_right q hlt; omega
    · have : (i₂.1 + 1) * q ≤ i₁.1 * q := Nat.mul_le_mul_right q hgt; omega

private lemma exists_sdiff_mem_ownSubsets {r n k : ℕ} (hr : 3 ≤ r)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hℱ : ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsSetOneFocalFamily ℋ) {A : Finset (Fin n)} (hA : A ∈ ℱ)
    {T : Fin (r - 1) → Finset (Fin n)} (hT : T ∈ disjTuples (r - 1) (k / (r - 1)) A) :
    ∃ j : Fin (r - 1), A \ T j ∈
      (A.powersetCard (oneSidedCeil r k)).filter fun S ↦ ∀ B ∈ ℱ, S ⊆ B → B = A := by
  classical
  let s := oneSidedCeil r k; let q := k / (r - 1)
  have hs : s = k - q := oneSidedCeil_eq_sub_div (by omega : 2 ≤ r)
  obtain ⟨hTq, hTdisj⟩ := mem_disjTuples.mp hT
  by_contra hnone; push Not at hnone
  have hex : ∀ j : Fin (r - 1), ∃ B ∈ ℱ, A \ T j ⊆ B ∧ B ≠ A := fun j ↦ by
    have hmem : A \ T j ∈ A.powersetCard s := mem_powersetCard.mpr ⟨sdiff_subset, by
      rw [card_sdiff_of_subset (hTq j).1, hsz hA, (hTq j).2, hs]⟩
    have hnot := hnone j; rw [mem_filter] at hnot; push Not at hnot; exact hnot hmem
  choose B hBℱ hBsub hBne using hex
  have hB_inj : Function.Injective B := fun j₁ j₂ heq ↦ by
    by_contra hne
    have hU : A ⊆ B j₁ := fun x hx ↦ by
      by_cases hx1 : x ∈ T j₁
      · exact heq ▸ hBsub j₂ (mem_sdiff.mpr ⟨hx, disjoint_left.mp (hTdisj hne) hx1⟩)
      · exact hBsub j₁ (mem_sdiff.mpr ⟨hx, hx1⟩)
    exact hBne j₁ (Finset.eq_of_subset_of_card_le hU (by rw [hsz hA, hsz (hBℱ j₁)])).symm
  let ℋ : Finset (Finset (Fin n)) := insert A (Finset.univ.image B)
  have hAnot : A ∉ Finset.univ.image B := fun hmem ↦ by
    obtain ⟨j, _, hj⟩ := mem_image.mp hmem; exact hBne j hj
  have hℋ_card : #ℋ = r := by
    rw [card_insert_of_notMem hAnot, card_image_of_injective _ hB_inj, card_univ,
      Fintype.card_fin]; omega
  refine hℱ ⟨ℋ, fun X hX ↦ ?_, hℋ_card, ⟨A, mem_insert_self A _, fun i hiA ↦ ?_⟩⟩
  · rcases mem_insert.mp hX with rfl | hXimg
    · exact hA
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hXimg; exact hBℱ j
  · rw [hℋ_card, erase_insert hAnot]
    let goodJ : Finset (Fin (r - 1)) := Finset.univ.filter fun j ↦ i ∉ T j
    have hbad_le : #(Finset.univ.filter fun j : Fin (r - 1) ↦ i ∈ T j) ≤ 1 :=
      card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ by
        by_contra hne
        exact disjoint_left.mp (hTdisj hne) (mem_filter.mp hj₁).2 (mem_filter.mp hj₂).2
    have hpart := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (r - 1))))
      (p := fun j ↦ i ∈ T j)
    rw [card_univ, Fintype.card_fin] at hpart
    calc r - 2 ≤ #goodJ := by change r - 2 ≤ #(Finset.univ.filter fun j ↦ ¬ i ∈ T j); omega
      _ = #(goodJ.image B) := (card_image_of_injective _ hB_inj).symm
      _ ≤ #((Finset.univ.image B).filter (i ∈ ·)) := card_le_card fun X hX ↦ by
          obtain ⟨j, hj, rfl⟩ := mem_image.mp hX
          exact mem_filter.mpr ⟨mem_image.mpr ⟨j, mem_univ j, rfl⟩,
            hBsub j (mem_sdiff.mpr ⟨hiA, (mem_filter.mp hj).2⟩)⟩

/-- **Theorem 5.2**: For `r ≥ 3` and `k ≤ n`, every `k`-uniform family
on `Fin n` avoiding `1`-focal families of size `r` has cardinality at most
`(r - 1) * C(n, ⌈(r - 2)k / (r - 1)⌉) / C(k, ⌈(r - 2)k / (r - 1)⌉)`. -/
theorem maxUniformOneSidedFocalFreeCard_one_le {r n k : ℕ} (hr : 3 ≤ r) (hkn : k ≤ n) :
    (maxUniformOneSidedFocalFreeCard 1 r n k : ℝ) ≤
      ((r : ℝ) - 1) * (n.choose (oneSidedCeil r k) : ℝ) /
        (k.choose (oneSidedCeil r k) : ℝ) := by
  classical
  obtain ⟨ℱ, hsz, hℱ, hcard⟩ := exists_card_eq_maxUniformOneSidedFocalFreeCard 1 r n k
  have hℱ_set : ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsSetOneFocalFamily ℋ := fun ⟨ℋ, hℋℱ, hℋr, hℋfoc⟩ ↦
    hℱ ⟨ℋ, hℋℱ, hℋr, isOneSidedFocalFamily_one_image_equivZMod2Fun.mpr hℋfoc⟩
  let s := oneSidedCeil r k; let q := k / (r - 1)
  have hs_le : s ≤ k := oneSidedCeil_le (by omega : 2 ≤ r)
  have hs_eq : s = k - q := oneSidedCeil_eq_sub_div (by omega : 2 ≤ r)
  have hq_le : q ≤ k := Nat.div_le_self k (r - 1)
  let own : Finset (Fin n) → Finset (Finset (Fin n)) := fun A ↦
    (A.powersetCard s).filter fun S ↦ ∀ B ∈ ℱ, S ⊆ B → B = A
  have hA_bound : ∀ A ∈ ℱ, k.choose s ≤ (r - 1) * #(own A) := fun A hA ↦ by
    let m' := r - 2; have hm' : r - 1 = m' + 1 := by omega
    let DT := disjTuples (r - 1) q A
    let M := #(disjTuples m' q (Finset.univ : Finset (Fin (k - q))))
    have hm'q : m' * q ≤ k - q := by
      have hmul : (m' + 1) * q ≤ k := by rw [← hm']; exact Nat.mul_div_le k (r - 1)
      have hmul' : (m' + 1) * q = m' * q + q := by ring
      omega
    have hM_pos : 0 < M := card_disjTuples_univ_pos hm'q
    have hfiber_eq : ∀ (j : Fin (r - 1)) (U : Finset (Fin n)), U ∈ A.powersetCard q →
        #(DT.filter fun T ↦ T j = U) = M := fun j U hUA ↦ by
      have hUcard : #(A \ U) = k - q := by
        obtain ⟨hsub, hUc⟩ := mem_powersetCard.mp hUA; rw [card_sdiff_of_subset hsub, hsz hA, hUc]
      exact (card_disjTuples_filter_eq hm' hUA j).trans (card_disjTuples_eq_of_card_eq hUcard)
    have hDT_card : #DT = k.choose q * M := by
      let j0 : Fin (r - 1) := ⟨0, by omega⟩
      rw [card_eq_sum_card_fiberwise (t := A.powersetCard q) (f := fun T ↦ T j0)
        fun T hT ↦ mem_powersetCard.mpr ((mem_disjTuples.mp hT).1 j0)]
      calc ∑ U ∈ A.powersetCard q, #(DT.filter fun T ↦ T j0 = U)
          = ∑ _U ∈ A.powersetCard q, M := sum_congr rfl fun U hU ↦ hfiber_eq j0 U hU
        _ = k.choose q * M := by rw [sum_const, smul_eq_mul, card_powersetCard, hsz hA]
    have hgood_card : ∀ j : Fin (r - 1),
        #(DT.filter fun T ↦ A \ T j ∈ own A) = #(own A) * M := fun j ↦ by
      let subQ := (A.powersetCard q).filter fun U ↦ A \ U ∈ own A
      rw [card_eq_sum_card_fiberwise (t := subQ) (f := fun T ↦ T j) fun T hT ↦
        mem_filter.mpr ⟨mem_powersetCard.mpr ((mem_disjTuples.mp (mem_filter.mp hT).1).1 j),
          (mem_filter.mp hT).2⟩]
      have hsubQ_card : #subQ = #(own A) := by
        refine Finset.card_bij (fun U _ ↦ A \ U) (fun U hU ↦ (mem_filter.mp hU).2) ?_ ?_
        · intro U₁ hU₁ U₂ hU₂ heq
          have h1 := (mem_powersetCard.mp (mem_filter.mp hU₁).1).1
          have h2 := (mem_powersetCard.mp (mem_filter.mp hU₂).1).1
          rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, heq]
        · intro S hS; obtain ⟨hSA, hSc⟩ := mem_powersetCard.mp (mem_filter.mp hS).1
          refine ⟨A \ S, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩, ?_⟩,
            Finset.sdiff_sdiff_eq_self hSA⟩
          · rw [card_sdiff_of_subset hSA, hsz hA, hSc]; omega
          · rw [Finset.sdiff_sdiff_eq_self hSA]; exact hS
      calc ∑ U ∈ subQ, #((DT.filter fun T ↦ A \ T j ∈ own A).filter fun T ↦ T j = U)
          = ∑ _U ∈ subQ, M := sum_congr rfl fun U hU ↦ by
              obtain ⟨hUq, hUown⟩ := mem_filter.mp hU
              have hEq : (DT.filter fun T ↦ A \ T j ∈ own A).filter (fun T ↦ T j = U) =
                  DT.filter fun T ↦ T j = U := by
                ext T; simp only [mem_filter]
                exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3 ▸ hUown⟩, h3⟩⟩
              rw [hEq]; exact hfiber_eq j U hUq
        _ = #(own A) * M := by rw [sum_const, smul_eq_mul, hsubQ_card]
    have hDT_le : #DT ≤ ∑ j : Fin (r - 1), #(DT.filter fun T ↦ A \ T j ∈ own A) := by
      refine (card_le_card fun T hT ↦ ?_).trans card_biUnion_le
      obtain ⟨j, hj⟩ := exists_sdiff_mem_ownSubsets hr hsz hℱ_set hA hT
      exact mem_biUnion.mpr ⟨j, mem_univ j, mem_filter.mpr ⟨hT, hj⟩⟩
    have hmul_le : k.choose q * M ≤ ((r - 1) * #(own A)) * M := by
      calc k.choose q * M = #DT := hDT_card.symm
        _ ≤ ∑ j : Fin (r - 1), #(DT.filter fun T ↦ A \ T j ∈ own A) := hDT_le
        _ = ((r - 1) * #(own A)) * M := by
            simp_rw [hgood_card, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
    have hq_le_own := Nat.le_of_mul_le_mul_right hmul_le hM_pos
    rwa [hs_eq, Nat.choose_symm hq_le]
  rcases ℱ.eq_empty_or_nonempty with rfl | _
  · rw [← hcard, card_empty, Nat.cast_zero]
    have hn_pos : (0 : ℝ) < (n.choose s : ℝ) := by
      exact_mod_cast Nat.choose_pos (hs_le.trans hkn)
    have hr_pos : (0 : ℝ) < (r : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < r))
    have hk_pos : (0 : ℝ) < (k.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hs_le
    exact (div_pos (mul_pos hr_pos hn_pos) hk_pos).le
  · have hdisj : (ℱ : Set (Finset (Fin n))).PairwiseDisjoint own := fun A₁ _ A₂ hA₂ hne ↦ by
      rw [Function.onFun, disjoint_left]; intro S hS₁ hS₂
      exact hne ((mem_filter.mp hS₁).2 A₂ hA₂ (mem_powersetCard.mp (mem_filter.mp hS₂).1).1).symm
    have hsum_own : ∑ A ∈ ℱ, #(own A) ≤ n.choose s := by
      calc ∑ A ∈ ℱ, #(own A) = #(ℱ.biUnion own) := (card_biUnion hdisj).symm
        _ ≤ #((Finset.univ : Finset (Fin n)).powersetCard s) := card_le_card fun S hS ↦ by
            obtain ⟨A, _, hSA⟩ := mem_biUnion.mp hS
            exact mem_powersetCard.mpr
              ⟨subset_univ S, (mem_powersetCard.mp (mem_filter.mp hSA).1).2⟩
        _ = n.choose s := by rw [card_powersetCard, card_univ, Fintype.card_fin]
    have hnat : #ℱ * k.choose s ≤ (r - 1) * n.choose s := by
      calc #ℱ * k.choose s = ∑ _A ∈ ℱ, k.choose s := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ A ∈ ℱ, (r - 1) * #(own A) := sum_le_sum hA_bound
        _ ≤ (r - 1) * n.choose s := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ hsum_own
    have hk_pos : (0 : ℝ) < (k.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hs_le
    have hreal : (#ℱ : ℝ) * (k.choose s : ℝ) ≤ ((r : ℝ) - 1) * (n.choose s : ℝ) := by
      have hcast : ((#ℱ * k.choose s : ℕ) : ℝ) ≤ (((r - 1) * n.choose s : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hcast
    rw [← hcard, le_div_iff₀ hk_pos]; exact hreal

/-- Complement-symmetric `b = 0` bound from Theorem 5.2. -/
theorem maxUniformOneSidedFocalFreeCard_zero_le {r n k : ℕ} (hr : 3 ≤ r) (hkn : k ≤ n) :
    (maxUniformOneSidedFocalFreeCard 0 r n k : ℝ) ≤
      ((r : ℝ) - 1) * (n.choose (oneSidedCeil r (n - k)) : ℝ) /
        ((n - k).choose (oneSidedCeil r (n - k)) : ℝ) := by
  rw [maxUniformOneSidedFocalFreeCard_zero_eq_one hkn]
  exact maxUniformOneSidedFocalFreeCard_one_le hr (Nat.sub_le n k)

/-! ### Corollary 5.3: Summation and Asymptotic Bounds -/

/-- Summation bound of Corollary 5.3. -/
theorem maxOneSidedFocalFreeCard_le_sum {r : ℕ} (hr : 3 ≤ r) (b : ZMod 2) (n : ℕ) :
    (maxOneSidedFocalFreeCard b r n : ℝ) ≤ ((r : ℝ) - 1) * oneSidedUpperSum r n := by
  have hb : b = 0 ∨ b = 1 := by revert b; decide
  have h1 : (maxOneSidedFocalFreeCard 1 r n : ℝ) ≤ ((r : ℝ) - 1) * oneSidedUpperSum r n := by
    obtain ⟨ℱ', hℱ', hcard⟩ := exists_card_eq_maxOneSidedFocalFreeCard 1 r n
    let ℱ : Finset (Finset (Fin n)) := ℱ'.image equivZMod2Fun.symm
    have hℱ_card : #ℱ = maxOneSidedFocalFreeCard 1 r n :=
      (card_image_of_injective _ equivZMod2Fun.symm.injective).trans hcard
    have hℱ_set : ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsSetOneFocalFamily ℋ := by
      rintro ⟨ℋ, hℋℱ, hℋr, hℋfoc⟩
      refine hℱ' ⟨ℋ.image equivZMod2Fun, fun x hx ↦ ?_,
        (card_image_of_injective _ equivZMod2Fun.injective).trans hℋr,
        isOneSidedFocalFamily_one_image_equivZMod2Fun.mpr hℋfoc⟩
      obtain ⟨A, hAℋ, rfl⟩ := mem_image.mp hx
      obtain ⟨y, hyℱ', hyA⟩ := mem_image.mp (hℋℱ hAℋ); simpa [← hyA] using hyℱ'
    let slice : ℕ → Finset (Finset (Fin n)) := fun k ↦ ℱ.filter fun A ↦ #A = k
    have hpart : ℱ = (Finset.range (n + 1)).biUnion slice := by
      ext A; simp only [mem_biUnion, mem_range, slice, mem_filter]
      exact ⟨fun hA ↦ ⟨#A, Nat.lt_succ_of_le (by simpa using card_le_univ A), hA, rfl⟩,
        fun ⟨_, _, hA, _⟩ ↦ hA⟩
    have hdisj : (Finset.range (n + 1) : Set ℕ).PairwiseDisjoint slice := fun _ _ _ _ hne ↦ by
      rw [Function.onFun, disjoint_left]; intro A hA₁ hA₂
      exact hne ((mem_filter.mp hA₁).2.symm.trans (mem_filter.mp hA₂).2)
    have hsum_nat : #ℱ = ∑ k ∈ Finset.range (n + 1), #(slice k) := by
      conv_lhs => rw [hpart]; exact card_biUnion hdisj
    rw [← hℱ_card, hsum_nat, Nat.cast_sum, oneSidedUpperSum_def, mul_sum]
    refine sum_le_sum fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hle_u := card_le_maxUniformOneSidedFocalFreeCard_one (r := r) (n := n) (k := k)
      (fun A hA ↦ (mem_filter.mp hA).2) fun ⟨ℋ, hℋs, hℋr, hℋfoc⟩ ↦
        hℱ_set ⟨ℋ, hℋs.trans (filter_subset _ _), hℋr, hℋfoc⟩
    simpa [mul_div_assoc] using (Nat.cast_le.mpr hle_u).trans
      (maxUniformOneSidedFocalFreeCard_one_le hr hkn)
  rcases hb with rfl | rfl
  · rwa [maxOneSidedFocalFreeCard_zero_eq_one]
  · exact h1

private noncomputable def asympAlpha (r : ℕ) : ℝ :=
  ((r : ℝ) - 2) / ((r : ℝ) - 1) ^ (((r : ℝ) - 1) / ((r : ℝ) - 2))

private lemma asympAlpha_pos {r : ℕ} (hr : 3 ≤ r) : 0 < asympAlpha r := by
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  exact div_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)

private lemma asympAlpha_lt_one {r : ℕ} (hr : 3 ≤ r) : asympAlpha r < 1 := by
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog_lt : Real.log ((r : ℝ) - 2) <
      (((r : ℝ) - 1) / ((r : ℝ) - 2)) * Real.log ((r : ℝ) - 1) := by
    have hlogc_pos : 0 < Real.log ((r : ℝ) - 1) := Real.log_pos (by linarith)
    have hlog_le : Real.log ((r : ℝ) - 2) < Real.log ((r : ℝ) - 1) :=
      Real.log_lt_log (by linarith) (by linarith)
    have hratio : 1 < ((r : ℝ) - 1) / ((r : ℝ) - 2) :=
      (one_lt_div (by linarith)).mpr (by linarith)
    nlinarith
  have hpow : (r : ℝ) - 2 < ((r : ℝ) - 1) ^ (((r : ℝ) - 1) / ((r : ℝ) - 2)) := by
    rw [← Real.log_lt_log_iff (by linarith) (Real.rpow_pos_of_pos (by linarith) _),
      Real.log_rpow (by linarith)]
    exact hlog_lt
  exact (div_lt_one (Real.rpow_pos_of_pos (by linarith) _)).mpr hpow

private lemma log_asympAlpha {r : ℕ} (hr : 3 ≤ r) :
    Real.log (asympAlpha r) =
      Real.log ((r : ℝ) - 2) - (((r : ℝ) - 1) / ((r : ℝ) - 2)) * Real.log ((r : ℝ) - 1) := by
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hc : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hd : (0 : ℝ) < (r : ℝ) - 2 := by linarith
  dsimp [asympAlpha]
  rw [Real.log_div hd.ne' (Real.rpow_pos_of_pos hc _).ne', Real.log_rpow hc]

private lemma binEntropy_ratio_eq {r : ℕ} (hr : 3 ≤ r) :
    Real.binEntropy (((r : ℝ) - 2) / ((r : ℝ) - 1)) =
      -(((r : ℝ) - 2) / ((r : ℝ) - 1)) * Real.log (asympAlpha r) := by
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hc : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hd : (0 : ℝ) < (r : ℝ) - 2 := by linarith
  have h1sub : 1 - ((r : ℝ) - 2) / ((r : ℝ) - 1) = 1 / ((r : ℝ) - 1) := by
    rw [one_sub_div hc.ne']; ring
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def, h1sub]; dsimp only
  rw [log_asympAlpha hr, Real.log_div hd.ne' hc.ne', Real.log_div one_ne_zero hc.ne',
    Real.log_one]
  field_simp [hc.ne', hd.ne']; ring

private lemma asympAlpha_pow_le_inv_choose {r j : ℕ} (hr : 3 ≤ r) :
    asympAlpha r ^ j ≤ 1 / ((((r - 1) * j / (r - 2)).choose j) : ℝ) := by
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have ha_pos : 0 < asympAlpha r := asympAlpha_pos hr
  have ha_lt : asympAlpha r < 1 := asympAlpha_lt_one hr
  set k := (r - 1) * j / (r - 2)
  rcases eq_or_ne j 0 with rfl | hj0
  · simp [k]
  have hjk : j ≤ k := (Nat.le_div_iff_mul_le (by omega : 0 < r - 2)).mpr
    (by calc j * (r - 2) = (r - 2) * j := mul_comm _ _
      _ ≤ (r - 1) * j := Nat.mul_le_mul_right j (by omega))
  have hk_pos : 0 < k := lt_of_lt_of_le (Nat.pos_of_ne_zero hj0) hjk
  rcases eq_or_lt_of_le hjk with hjk_eq | hjlt
  · rw [← hjk_eq, Nat.choose_self, Nat.cast_one, div_one]; exact pow_le_one₀ ha_pos.le ha_lt.le
  · have hc : (0 : ℝ) < (r : ℝ) - 1 := by linarith
    have hd : (0 : ℝ) < (r : ℝ) - 2 := by linarith
    have hk_le_rat : (k : ℝ) ≤ (((r : ℝ) - 1) / ((r : ℝ) - 2)) * (j : ℝ) := by
      rw [mul_comm, ← mul_div_assoc, le_div_iff₀ hd]
      have hcast : (((r - 2) * k : ℕ) : ℝ) ≤ (((r - 1) * j : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_div_le ((r - 1) * j) (r - 2)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ r),
        Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_ofNat, Nat.cast_one] at hcast
      linarith
    have hk_posR : (0 : ℝ) < k := by exact_mod_cast hk_pos
    have hρ_le : ((r : ℝ) - 2) / ((r : ℝ) - 1) ≤ (j : ℝ) / k := by
      rw [div_le_div_iff₀ hc hk_posR]
      calc ((r : ℝ) - 2) * k ≤ ((r : ℝ) - 2) * ((((r : ℝ) - 1) / ((r : ℝ) - 2)) * j) :=
            mul_le_mul_of_nonneg_left hk_le_rat hd.le
        _ = j * ((r : ℝ) - 1) := by field_simp [hd.ne']
    have hx_lt : (j : ℝ) / k < 1 := (div_lt_one hk_posR).mpr (by exact_mod_cast hjlt)
    have hent_le : Real.binEntropy ((j : ℝ) / k) ≤
        Real.binEntropy (((r : ℝ) - 2) / ((r : ℝ) - 1)) -
          Real.log ((r : ℝ) - 2) * ((j : ℝ) / k - ((r : ℝ) - 2) / ((r : ℝ) - 1)) := by
      rcases eq_or_lt_of_le hρ_le with heq | hlt
      · rw [← heq]; simp
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.binEntropy _ hlt
          Real.binEntropy_continuous.continuousOn fun x hx ↦ Real.hasDerivAt_binEntropy
            (by linarith [hx.1, div_pos hd hc]) (by linarith [hx.2, hx_lt])
        have hder_le : Real.log (1 - ξ) - Real.log ξ ≤ -Real.log ((r : ℝ) - 2) := by
          have h1c : 1 - ((r : ℝ) - 2) / ((r : ℝ) - 1) = 1 / ((r : ℝ) - 1) := by
            rw [one_sub_div hc.ne']; ring
          have hlog1 := Real.log_le_log (by linarith [hξ.2, hx_lt] : 0 < 1 - ξ)
            (by linarith [hξ.1, h1c] : 1 - ξ ≤ 1 / ((r : ℝ) - 1))
          have hlog2 := Real.log_le_log (div_pos hd hc) hξ.1.le
          rw [Real.log_div one_ne_zero hc.ne', Real.log_one] at hlog1
          rw [Real.log_div hd.ne' hc.ne'] at hlog2; linarith
        rw [hslope, div_le_iff₀ (sub_pos.mpr hlt)] at hder_le; linarith
    have hbin : (k : ℝ) * Real.binEntropy ((j : ℝ) / k) ≤ (j : ℝ) * (-Real.log (asympAlpha r)) := by
      have h1 := mul_le_mul_of_nonneg_left hent_le hk_posR.le
      have hbin_ρ : Real.binEntropy (((r : ℝ) - 2) / ((r : ℝ) - 1)) =
          Real.log ((r : ℝ) - 1) - (((r : ℝ) - 2) / ((r : ℝ) - 1)) * Real.log ((r : ℝ) - 2) := by
        rw [binEntropy_ratio_eq hr, log_asympAlpha hr]; field_simp [hc.ne', hd.ne']; ring
      have h2 : (k : ℝ) * (Real.binEntropy (((r : ℝ) - 2) / ((r : ℝ) - 1)) -
          Real.log ((r : ℝ) - 2) * ((j : ℝ) / k - ((r : ℝ) - 2) / ((r : ℝ) - 1))) =
          (k : ℝ) * Real.log ((r : ℝ) - 1) - (j : ℝ) * Real.log ((r : ℝ) - 2) := by
        rw [hbin_ρ]; field_simp [hk_posR.ne', hc.ne']; ring
      have hlogc_pos : 0 ≤ Real.log ((r : ℝ) - 1) := Real.log_nonneg (by linarith)
      have h3 : (k : ℝ) * Real.log ((r : ℝ) - 1) - (j : ℝ) * Real.log ((r : ℝ) - 2) ≤
          (((r : ℝ) - 1) / ((r : ℝ) - 2)) * (j : ℝ) * Real.log ((r : ℝ) - 1) -
            (j : ℝ) * Real.log ((r : ℝ) - 2) := by gcongr
      have h4 : (((r : ℝ) - 1) / ((r : ℝ) - 2)) * (j : ℝ) * Real.log ((r : ℝ) - 1) -
          (j : ℝ) * Real.log ((r : ℝ) - 2) = (j : ℝ) * (-Real.log (asympAlpha r)) := by
        rw [log_asympAlpha hr]; ring
      linarith
    have hch_le : (k.choose j : ℝ) ≤ (asympAlpha r ^ j)⁻¹ := by
      calc (k.choose j : ℝ) ≤ Real.exp ((k : ℝ) * Real.binEntropy ((j : ℝ) / k)) :=
            Real.choose_le_exp_mul_binEntropy hk_pos hjk
        _ ≤ Real.exp ((j : ℝ) * (-Real.log (asympAlpha r))) := Real.exp_le_exp.mpr hbin
        _ = (asympAlpha r ^ j)⁻¹ := by
            rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log ha_pos, inv_pow]
    have hch_pos : (0 : ℝ) < (k.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hjk
    rw [le_div_iff₀ hch_pos, mul_comm]
    have hmul := mul_le_mul_of_nonneg_right hch_le (pow_nonneg ha_pos.le j)
    rwa [inv_mul_cancel₀ (pow_ne_zero j ha_pos.ne')] at hmul

private lemma sum_choose_mul_pow (a : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * a ^ j = (1 + a) ^ n := by
  calc ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * a ^ j
      = ∑ j ∈ Finset.range (n + 1), a ^ j * 1 ^ (n - j) * (n.choose j : ℝ) :=
        sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one, mul_comm]
    _ = (1 + a) ^ n := by rw [← add_pow a 1 n, add_comm]

private lemma oneSidedCeil_mul_div_eq {r j : ℕ} (hr : 3 ≤ r) :
    oneSidedCeil r ((r - 1) * j / (r - 2)) = j := by
  rw [oneSidedCeil_eq_div (by omega : 2 ≤ r)]
  have hdiv := Nat.div_add_mod ((r - 1) * j) (r - 2)
  have hrem := Nat.mod_lt ((r - 1) * j) (by omega : 0 < r - 2)
  have hnum : (r - 2) * ((r - 1) * j / (r - 2)) + (r - 2) =
      (r - 2 - (r - 1) * j % (r - 2)) + (r - 1) * j := by omega
  rw [hnum, Nat.add_mul_div_left _ _ (by omega : 0 < r - 1),
    Nat.div_eq_of_lt (by omega : r - 2 - (r - 1) * j % (r - 2) < r - 1), zero_add]

private lemma oneSidedUpperSum_lower_const {r : ℕ} (hr : 3 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      C * (oneSidedAsympBase r) ^ n ≤ ((r : ℝ) - 1) * oneSidedUpperSum r n := by
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  set α := asympAlpha r
  have ha_pos : 0 < α := asympAlpha_pos hr
  have hc : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hd : (0 : ℝ) < (r : ℝ) - 2 := by linarith
  let ρ : ℝ := ((r : ℝ) - 2) / ((r : ℝ) - 1); let p : ℝ := α / (1 + α)
  have hp_lt_ρ : p < ρ := by
    have ha_lt_d : α < (r : ℝ) - 2 :=
      div_lt_self hd (Real.one_lt_rpow (by linarith) (div_pos hc hd))
    dsimp [p, ρ]; rw [div_lt_div_iff₀ (by positivity) hc]; nlinarith
  refine ⟨1 - p / ρ, sub_pos.mpr ((div_lt_one (div_pos hd hc)).mpr hp_lt_ρ), fun n hn ↦ ?_⟩
  change _ * (1 + α) ^ n ≤ _
  let J : ℕ := (r - 2) * n / (r - 1); let f : ℕ → ℕ := fun j ↦ (r - 1) * j / (r - 2)
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
    have := congrArg (oneSidedCeil r) h
    simpa [f, oneSidedCeil_mul_div_eq hr] using this
  let g : ℕ → ℝ := fun k ↦ (n.choose (oneSidedCeil r k) : ℝ) / (k.choose (oneSidedCeil r k) : ℝ)
  have hsum_le : ∑ j ∈ Finset.range (J + 1), (n.choose j : ℝ) * α ^ j ≤ oneSidedUpperSum r n := by
    calc ∑ j ∈ Finset.range (J + 1), (n.choose j : ℝ) * α ^ j
        ≤ ∑ j ∈ Finset.range (J + 1), g (f j) := by
          refine sum_le_sum fun j _ ↦ ?_; dsimp [g]
          rw [oneSidedCeil_mul_div_eq hr, ← mul_one_div]
          exact mul_le_mul_of_nonneg_left (asympAlpha_pow_le_inv_choose hr) (by positivity)
      _ = ∑ k ∈ (Finset.range (J + 1)).image f, g k :=
          (sum_image fun _ _ _ _ h ↦ hf_inj h).symm
      _ ≤ oneSidedUpperSum r n := by
          rw [oneSidedUpperSum_def]
          refine sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ by positivity)
          obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
          have hfn : f j ≤ n := Nat.div_le_of_le_mul <| by
            have hJn : (r - 1) * J ≤ (r - 2) * n := Nat.mul_div_le ((r - 2) * n) (r - 1)
            have hmul := Nat.mul_le_mul_left (r - 1) (Nat.lt_succ_iff.mp (mem_range.mp hj))
            omega
          exact mem_range.mpr (Nat.lt_succ_of_le hfn)
  have hmarkov : ∑ j ∈ Finset.range (n + 1), (j : ℝ) * (n.choose j : ℝ) * α ^ j =
      (n : ℝ) * p * (1 + α) ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ i ∈ Finset.range (m + 1),
        ((i + 1 : ℕ) : ℝ) * ((m + 1).choose (i + 1) : ℝ) * α ^ (i + 1) =
          ((m + 1 : ℕ) : ℝ) * α * ((m.choose i : ℝ) * α ^ i) := fun i _ ↦ by
      have hcast : ((m + 1 : ℕ) : ℝ) * (m.choose i : ℝ) =
          ((m + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq m i
      calc ((i + 1 : ℕ) : ℝ) * ((m + 1).choose (i + 1) : ℝ) * α ^ (i + 1)
          = ((m + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) * (α * α ^ i) := by
            rw [pow_succ']; ring
        _ = ((m + 1 : ℕ) : ℝ) * α * ((m.choose i : ℝ) * α ^ i) := by rw [← hcast]; ring
    rw [sum_congr rfl hterm, ← mul_sum, sum_choose_mul_pow α m, pow_succ]
    dsimp [p]; field_simp [(by linarith : 1 + α ≠ 0)]
  have htail_le : ∑ j ∈ (Finset.range (n + 1)).filter (J < ·), (n.choose j : ℝ) * α ^ j ≤
      (p / ρ) * (1 + α) ^ n := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : ρ * (n : ℝ) * ∑ j ∈ (Finset.range (n + 1)).filter (J < ·),
        (n.choose j : ℝ) * α ^ j ≤ (n : ℝ) * p * (1 + α) ^ n := by
      rw [mul_sum]
      calc ∑ j ∈ (Finset.range (n + 1)).filter (J < ·),
              ρ * (n : ℝ) * ((n.choose j : ℝ) * α ^ j)
          ≤ ∑ j ∈ (Finset.range (n + 1)).filter (J < ·),
              (j : ℝ) * ((n.choose j : ℝ) * α ^ j) := by
            refine sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hlt := Nat.lt_mul_div_succ ((r - 2) * n) (by omega : 0 < r - 1)
            have hcast : (((r - 2) * n : ℕ) : ℝ) ≤ (((r - 1) * j : ℕ) : ℝ) := by
              exact_mod_cast hlt.le.trans (Nat.mul_le_mul_left _ (mem_filter.mp hj).2)
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ r),
              Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_ofNat, Nat.cast_one] at hcast
            rw [div_mul_eq_mul_div, div_le_iff₀ hc]; linarith
        _ ≤ ∑ j ∈ Finset.range (n + 1), (j : ℝ) * (n.choose j : ℝ) * α ^ j := by
            simp_rw [← mul_assoc]
            exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)
        _ = (n : ℝ) * p * (1 + α) ^ n := hmarkov
    rw [div_mul_eq_mul_div, le_div_iff₀ (div_pos hd hc)]
    nlinarith [show (n : ℝ) * p * (1 + α) ^ n = (p * (1 + α) ^ n) * (n : ℝ) by ring]
  have hhead_filter : (Finset.range (n + 1)).filter (¬ J < ·) = Finset.range (J + 1) := by
    have hJn : J ≤ n := Nat.div_le_of_le_mul (Nat.mul_le_mul_right n (by omega))
    ext j; simp only [mem_filter, mem_range, not_lt]; omega
  have hsplit := sum_filter_add_sum_filter_not (Finset.range (n + 1)) (J < ·)
    (fun j ↦ (n.choose j : ℝ) * α ^ j)
  rw [hhead_filter, sum_choose_mul_pow α n] at hsplit
  have hhead_ge : (1 - p / ρ) * (1 + α) ^ n ≤
      ∑ j ∈ Finset.range (J + 1), (n.choose j : ℝ) * α ^ j := by linarith
  calc (1 - p / ρ) * (1 + α) ^ n ≤ oneSidedUpperSum r n := hhead_ge.trans hsum_le
    _ ≤ ((r : ℝ) - 1) * oneSidedUpperSum r n :=
        le_mul_of_one_le_left (sum_nonneg fun _ _ ↦ by positivity) (by linarith)

private lemma oneSidedCeil_fiber_card_le {r n j : ℕ} (hr : 3 ≤ r) :
    #((Finset.range (n + 1)).filter fun k ↦ oneSidedCeil r k = j) ≤ 2 := by
  let S := (Finset.range (n + 1)).filter fun k ↦ oneSidedCeil r k = j
  change #S ≤ 2
  by_cases hS : S.Nonempty
  · obtain ⟨k₀, hk₀, hmin⟩ := S.exists_min_image id hS
    refine (card_le_card (t := {k₀, k₀ + 1}) fun k hk ↦ ?_).trans card_le_two
    have hk_ge : k₀ ≤ k := hmin k hk
    have hs0 : ((r - 2) * k₀ + (r - 2)) / (r - 1) = j :=
      oneSidedCeil_eq_div (by omega : 2 ≤ r) ▸ (mem_filter.mp hk₀).2
    have hsk : ((r - 2) * k + (r - 2)) / (r - 1) = j :=
      oneSidedCeil_eq_div (by omega : 2 ≤ r) ▸ (mem_filter.mp hk).2
    have h1 : (r - 1) * j ≤ (r - 2) * k₀ + (r - 2) := hs0 ▸ Nat.mul_div_le _ _
    have h2 : (r - 2) * k + (r - 2) < (r - 1) * j + (r - 1) := by
      have := Nat.lt_mul_div_succ ((r - 2) * k + (r - 2)) (by omega : 0 < r - 1)
      rw [hsk] at this; linarith
    have hdiff : (r - 2) * (k - k₀) < r - 1 := by nlinarith [Nat.add_sub_of_le hk_ge]
    have hr2 : r - 1 ≤ 2 * (r - 2) := by omega
    have hk_lt : k - k₀ < 2 := by nlinarith
    simp only [mem_insert, mem_singleton]; omega
  · rw [not_nonempty_iff_eq_empty.mp hS, card_empty]; exact Nat.zero_le 2

private lemma oneSidedUpperSum_upper_const {r : ℕ} (hr : 3 ≤ r) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      ((r : ℝ) - 1) * oneSidedUpperSum r n ≤ K * (n + 1 : ℝ) * (oneSidedAsympBase r) ^ n := by
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  set α := asympAlpha r
  have ha_pos : 0 < α := asympAlpha_pos hr
  have ha_lt : α < 1 := asympAlpha_lt_one hr
  set c : ℝ := (r : ℝ) - 1; set d : ℝ := (r : ℝ) - 2
  have hc : 2 ≤ c := by dsimp [c]; linarith
  have hd : 1 ≤ d := by dsimp [d]; linarith
  let ρ : ℝ := d / c
  let K₁ : ℝ := max (2 * c / α) (α⁻¹ ^ (2 * (r - 1)))
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hterm : ∀ n k : ℕ, k ≤ n →
      (n.choose (oneSidedCeil r k) : ℝ) / (k.choose (oneSidedCeil r k) : ℝ) ≤
        K₁ * (n + 1 : ℝ) * ((n.choose (oneSidedCeil r k) : ℝ) * α ^ oneSidedCeil r k) := by
    intro n k hkn; set s := oneSidedCeil r k
    have hs_le : s ≤ k := oneSidedCeil_le (by omega : 2 ≤ r)
    have hinv_le : 1 / (k.choose s : ℝ) ≤ K₁ * (n + 1 : ℝ) * α ^ s := by
      by_cases hk_big : 2 * (r - 1) ≤ k
      · have hk_pos : 0 < k := by omega
        have hk_real : (0 : ℝ) < k := by exact_mod_cast hk_pos
        have hs_low : ρ * (k : ℝ) ≤ (s : ℝ) := by
          have h1 : d * (k : ℝ) / c ≤ (s : ℝ) := Nat.le_ceil (d * (k : ℝ) / c)
          linarith [show ρ * (k : ℝ) = d * (k : ℝ) / c by ring]
        have hs_high : (s : ℝ) ≤ ρ * (k : ℝ) + ρ := by
          rw [show s = ((r - 2) * k + (r - 2)) / (r - 1) from oneSidedCeil_eq_div (by omega)]
          have hcast : (((r - 1) * (((r - 2) * k + (r - 2)) / (r - 1)) : ℕ) : ℝ) ≤
              (((r - 2) * k + (r - 2) : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_div_le ((r - 2) * k + (r - 2)) (r - 1)
          rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r),
            Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_one, Nat.cast_ofNat] at hcast
          rw [← le_div_iff₀' (by linarith : 0 < c)] at hcast
          linarith [show ρ * (k : ℝ) + ρ = (d * (k : ℝ) + d) / c by dsimp [ρ]; ring]
        let u : ℝ := 1 - 1 / (2 * c)
        have hu_lt : u < 1 := by dsimp [u]; linarith [show 0 < 1 / (2 * c) by positivity]
        have hx_lo : ρ ≤ (s : ℝ) / (k : ℝ) := (le_div_iff₀ hk_real).mpr hs_low
        have hx_hi : (s : ℝ) / (k : ℝ) ≤ u := by
          have hk2c : 2 * c ≤ (k : ℝ) := by
            have hcast : ((2 * (r - 1) : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_big
            rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
              at hcast
          have hρ_eq : ρ = 1 - 1 / c := by dsimp [ρ]; rw [one_sub_div (by linarith)]; ring
          have hρ1 : ρ < 1 := (div_lt_one (by linarith)).mpr (by dsimp [c, d]; linarith)
          calc (s : ℝ) / (k : ℝ) ≤ ρ + ρ / (k : ℝ) := by
                rw [div_le_iff₀ hk_real, add_mul, div_mul_cancel₀ _ hk_real.ne']; exact hs_high
            _ ≤ ρ + 1 / (2 * c) := by gcongr
            _ = u := by dsimp [u]; rw [hρ_eq]; ring
        have hent_lo : Real.binEntropy ((s : ℝ) / (k : ℝ)) ≥
            Real.binEntropy ρ + Real.log (1 / (2 * c)) * ((s : ℝ) / (k : ℝ) - ρ) := by
          rcases eq_or_lt_of_le hx_lo with heq | hlt
          · rw [← heq]; simp
          · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.binEntropy _ hlt
              Real.binEntropy_continuous.continuousOn fun x hx ↦
                Real.hasDerivAt_binEntropy (by linarith [hx.1, show 0 < ρ by positivity])
                  (by linarith [hx.2, hx_hi, hu_lt])
            have hder_ge : Real.log (1 / (2 * c)) ≤ Real.log (1 - ξ) - Real.log ξ := by
              have hlog1 := Real.log_le_log (by positivity)
                (by linarith [hξ.2, hx_hi] : 1 / (2 * c) ≤ 1 - ξ)
              have hlog2 := Real.log_nonpos (by linarith [hξ.1, show 0 < ρ by positivity])
                (by linarith [hξ.2, hx_hi, hu_lt] : ξ ≤ 1)
              linarith
            rw [hslope, le_div_iff₀ (sub_pos.mpr hlt)] at hder_ge; linarith
        have hk_ent : (k : ℝ) * Real.binEntropy ((s : ℝ) / (k : ℝ)) ≥
            (s : ℝ) * (-Real.log α) + Real.log α + Real.log (1 / (2 * c)) := by
          have hlog1 : Real.log (1 / (2 * c)) ≤ 0 :=
            Real.log_nonpos (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
          have hloga : Real.log α < 0 := Real.log_neg ha_pos ha_lt
          have h1 := mul_le_mul_of_nonneg_left hent_lo hk_real.le
          have hkeq : (k : ℝ) * (Real.log (1 / (2 * c)) * ((s : ℝ) / (k : ℝ) - ρ)) =
              Real.log (1 / (2 * c)) * ((s : ℝ) - ρ * (k : ℝ)) := by field_simp [hk_real.ne']
          have hρ_le : ρ ≤ 1 := (div_le_one (by linarith)).mpr (by dsimp [c, d]; linarith)
          have h3 : (k : ℝ) * Real.binEntropy ρ = (s : ℝ) * (-Real.log α) -
              ((s : ℝ) - ρ * (k : ℝ)) * (-Real.log α) := by
            rw [binEntropy_ratio_eq hr]; change (k : ℝ) * (-ρ * Real.log α) = _; ring
          nlinarith
        have hch_lo : (α / (2 * c)) / ((n : ℝ) + 1) * α⁻¹ ^ s ≤ (k.choose s : ℝ) := by
          have h1 := Real.exp_mul_binEntropy_div_le_choose hk_pos hs_le
          have h2 := Real.exp_le_exp.mpr hk_ent
          have h3 : Real.exp ((s : ℝ) * (-Real.log α) + Real.log α + Real.log (1 / (2 * c))) =
              (α / (2 * c)) * α⁻¹ ^ s := by
            rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_neg,
              Real.exp_log ha_pos, Real.exp_log (by positivity)]; ring
          have hkn1 : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by
            have hkR : (k : ℝ) ≤ n := by exact_mod_cast hkn
            linarith
          calc (α / (2 * c)) / ((n : ℝ) + 1) * α⁻¹ ^ s
              = ((α / (2 * c)) * α⁻¹ ^ s) / ((n : ℝ) + 1) := by ring
            _ ≤ ((α / (2 * c)) * α⁻¹ ^ s) / ((k : ℝ) + 1) := by gcongr
            _ ≤ Real.exp ((k : ℝ) * Real.binEntropy ((s : ℝ) / (k : ℝ))) / (k + 1 : ℝ) := by
                rw [← h3]; gcongr
            _ ≤ (k.choose s : ℝ) := h1
        have hch_pos : (0 : ℝ) < (k.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hs_le
        have hinv : 1 / (k.choose s : ℝ) ≤ (2 * c / α) * ((n : ℝ) + 1) * α ^ s := by
          rw [div_le_iff₀ hch_pos]
          have hone : ((α / (2 * c)) / ((n : ℝ) + 1) * α⁻¹ ^ s) *
              ((2 * c / α) * ((n : ℝ) + 1) * α ^ s) = 1 := by
            have hi : α⁻¹ ^ s * α ^ s = 1 := by
              rw [← mul_pow, inv_mul_cancel₀ ha_pos.ne', one_pow]
            calc ((α / (2 * c)) / ((n : ℝ) + 1) * α⁻¹ ^ s) *
                  ((2 * c / α) * ((n : ℝ) + 1) * α ^ s)
                = ((α / (2 * c)) / ((n : ℝ) + 1) * ((2 * c / α) * ((n : ℝ) + 1))) *
                    (α⁻¹ ^ s * α ^ s) := by ring
              _ = 1 := by
                  rw [hi, mul_one]
                  field_simp [ha_pos.ne', (by linarith : c ≠ 0),
                    (by positivity : (n : ℝ) + 1 ≠ 0)]
          have hmul := mul_le_mul_of_nonneg_right hch_lo
            (by positivity : 0 ≤ (2 * c / α) * ((n : ℝ) + 1) * α ^ s)
          linarith
        exact hinv.trans (by gcongr; exact le_max_left _ _)
      · have hs_lt : s ≤ 2 * (r - 1) := hs_le.trans (lt_of_not_ge hk_big).le
        have hch1 : (1 : ℝ) ≤ (k.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hs_le
        have hpow_le := pow_le_pow_right₀ ((one_le_inv₀ ha_pos).mpr ha_lt.le) hs_lt
        have hpow1 : (1 : ℝ) ≤ α⁻¹ ^ (2 * (r - 1)) * α ^ s := by
          calc (1 : ℝ) = α⁻¹ ^ s * α ^ s := by
                rw [← mul_pow, inv_mul_cancel₀ ha_pos.ne', one_pow]
            _ ≤ α⁻¹ ^ (2 * (r - 1)) * α ^ s := mul_le_mul_of_nonneg_right hpow_le (by positivity)
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ n by positivity]
        calc 1 / (k.choose s : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hch1
          _ ≤ (α⁻¹ ^ (2 * (r - 1)) * α ^ s) * ((n : ℝ) + 1) := by nlinarith
          _ = α⁻¹ ^ (2 * (r - 1)) * ((n : ℝ) + 1) * α ^ s := by ring
          _ ≤ K₁ * (n + 1 : ℝ) * α ^ s := by gcongr; exact le_max_right _ _
    calc (n.choose s : ℝ) / (k.choose s : ℝ)
        = (n.choose s : ℝ) * (1 / (k.choose s : ℝ)) := by ring
      _ ≤ K₁ * (n + 1 : ℝ) * ((n.choose s : ℝ) * α ^ s) := by
          have hm := mul_le_mul_of_nonneg_left hinv_le (by positivity : (0 : ℝ) ≤ n.choose s)
          linarith
  refine ⟨2 * c * K₁, by positivity, fun n ↦ ?_⟩
  have hsum1 : oneSidedUpperSum r n ≤ K₁ * (n + 1 : ℝ) * ∑ k ∈ Finset.range (n + 1),
      (n.choose (oneSidedCeil r k) : ℝ) * α ^ oneSidedCeil r k := by
    rw [oneSidedUpperSum_def, mul_sum]
    exact sum_le_sum fun k hk ↦ hterm n k (Nat.lt_succ_iff.mp (mem_range.mp hk))
  have hfiber : ∑ k ∈ Finset.range (n + 1),
      (n.choose (oneSidedCeil r k) : ℝ) * α ^ oneSidedCeil r k ≤ 2 * (1 + α) ^ n := by
    have hrewrite : ∀ k ∈ Finset.range (n + 1),
        (n.choose (oneSidedCeil r k) : ℝ) * α ^ oneSidedCeil r k =
          ∑ j ∈ Finset.range (n + 1),
            if oneSidedCeil r k = j then (n.choose j : ℝ) * α ^ j else 0 := fun k hk ↦ by
      have hsn : oneSidedCeil r k ∈ Finset.range (n + 1) :=
        mem_range.mpr (Nat.lt_succ_of_le ((oneSidedCeil_le (by omega)).trans
          (Nat.lt_succ_iff.mp (mem_range.mp hk))))
      simp [hsn]
    rw [sum_congr rfl hrewrite, sum_comm]
    calc ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            (if oneSidedCeil r k = j then (n.choose j : ℝ) * α ^ j else 0)
        ≤ ∑ j ∈ Finset.range (n + 1), 2 * ((n.choose j : ℝ) * α ^ j) := by
          refine sum_le_sum fun j _ ↦ ?_; rw [← sum_filter, sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast oneSidedCeil_fiber_card_le (n := n) (j := j) hr) (by positivity)
      _ = 2 * (1 + α) ^ n := by rw [← mul_sum, sum_choose_mul_pow α n]
  change _ ≤ _ * (1 + α) ^ n
  calc ((r : ℝ) - 1) * oneSidedUpperSum r n
      ≤ c * (K₁ * (n + 1 : ℝ) * (2 * (1 + α) ^ n)) :=
        mul_le_mul_of_nonneg_left (hsum1.trans (mul_le_mul_of_nonneg_left hfiber (by positivity)))
          (by linarith)
    _ = 2 * c * K₁ * (n + 1 : ℝ) * (1 + α) ^ n := by ring

private lemma tendsto_const_mul_add_one_mul_pow_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * q ^ n) Filter.atTop (nhds 0) := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · exact tendsto_const_nhds.congr'
      (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; simp [Nat.ne_of_gt hn])
  have hb : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq_pos hq1)
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-Real.log q) hb).comp
    tendsto_natCast_atTop_atTop).const_mul (2 : ℝ)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hnq : q ^ n = Real.exp (-(-Real.log q) * (n : ℝ)) := by
    rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hq_pos]
  have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [Function.comp_apply, hnq]
  exact (mul_le_mul_of_nonneg_right hn1 (Real.exp_pos _).le).trans_eq (by ring)

private lemma oneSidedUpperSum_eventually_le {r : ℕ} (hr : 3 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((r : ℝ) - 1) * oneSidedUpperSum r n ≤ (oneSidedAsympBase r + ε) ^ n := by
  obtain ⟨K, hK_pos, hK⟩ := oneSidedUpperSum_upper_const hr
  set L := oneSidedAsympBase r
  have hL_pos : 1 < L := by have := asympAlpha_pos hr; change 1 < 1 + asympAlpha r; linarith
  have hlim : Filter.Tendsto (fun n : ℕ ↦ K * (((n : ℝ) + 1) * (L / (L + ε)) ^ n))
      Filter.atTop (nhds (K * 0)) :=
    tendsto_const_nhds.mul (tendsto_const_mul_add_one_mul_pow_zero
      (by positivity) ((div_lt_one (by linarith)).mpr (by linarith)))
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (Iic_mem_nhds zero_lt_one)] with n hn
  have hmul := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (L + ε) ^ n)
  rw [one_mul, mul_assoc, mul_assoc, ← mul_pow,
    div_mul_cancel₀ _ (by linarith : L + ε ≠ 0)] at hmul
  exact (hK n).trans (by linarith [hmul])

/-- Asymptotic sandwich of Corollary 5.3:
for `r ≥ 3` and `0 < ε ≤ oneSidedAsympBase r`, eventually `(oneSidedAsympBase r - ε) ^ n ≤`
`((r : ℝ) - 1) * oneSidedUpperSum r n ≤ (oneSidedAsympBase r + ε) ^ n`. -/
theorem oneSidedUpperSum_eventually_between {r : ℕ} (hr : 3 ≤ r) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε ≤ oneSidedAsympBase r) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (oneSidedAsympBase r - ε) ^ n ≤ ((r : ℝ) - 1) * oneSidedUpperSum r n ∧
        ((r : ℝ) - 1) * oneSidedUpperSum r n ≤ (oneSidedAsympBase r + ε) ^ n := by
  obtain ⟨C, hC_pos, hC⟩ := oneSidedUpperSum_lower_const hr
  set L := oneSidedAsympBase r
  have hL_pos : 0 < L := by have := asympAlpha_pos hr; change 0 < 1 + asympAlpha r; linarith
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ((L - ε) / L) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (sub_nonneg.mpr hε₁) hL_pos.le)
      ((div_lt_one hL_pos).mpr (by linarith))
  filter_upwards [Filter.eventually_ge_atTop 1, hlim.eventually (Iic_mem_nhds hC_pos),
    oneSidedUpperSum_eventually_le hr hε₀] with n hn hlo hhi
  refine ⟨?_, hhi⟩
  have hmul := mul_le_mul_of_nonneg_right hlo (pow_nonneg hL_pos.le n)
  rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hL_pos.ne')] at hmul
  exact hmul.trans (hC n hn)

/-- `n`-th root convergence of `(r - 1) * oneSidedUpperSum r n` to `oneSidedAsympBase r`. -/
theorem tendsto_oneSidedUpperSum_rpow {r : ℕ} (hr : 3 ≤ r) :
    Filter.Tendsto
      (fun n : ℕ ↦ (((r : ℝ) - 1) * oneSidedUpperSum r n) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds (oneSidedAsympBase r)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set L := oneSidedAsympBase r
  have hL_pos : 0 < L := by have := asympAlpha_pos hr; change 0 < 1 + asympAlpha r; linarith
  let δ : ℝ := min (ε / 2) (L / 2)
  have hδ₀ : 0 < δ := lt_min (half_pos hε) (half_pos hL_pos)
  have hδ₁ : δ ≤ L := (min_le_right _ _).trans (half_le_self hL_pos.le)
  have hδ_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((oneSidedUpperSum_eventually_between hr hδ₀ hδ₁).and (Filter.eventually_ge_atTop 1))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨⟨hlo, hhi⟩, hn1⟩ := hN n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hrR : (0 : ℝ) ≤ (r : ℝ) - 1 := by
    have h3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hlo' : ((L - δ) ^ (n : ℝ)) ^ (1 / (n : ℝ)) ≤
      (((r : ℝ) - 1) * oneSidedUpperSum r n) ^ (1 / (n : ℝ)) := by
    rw [Real.rpow_natCast]
    exact Real.rpow_le_rpow (pow_nonneg (sub_nonneg.mpr hδ₁) n) hlo (by positivity)
  have hhi' : (((r : ℝ) - 1) * oneSidedUpperSum r n) ^ (1 / (n : ℝ)) ≤
      ((L + δ) ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by
    rw [Real.rpow_natCast]
    exact Real.rpow_le_rpow (mul_nonneg hrR (sum_nonneg fun _ _ ↦ by positivity)) hhi
      (by positivity)
  rw [← Real.rpow_mul (sub_nonneg.mpr hδ₁), mul_one_div_cancel hn_pos.ne', Real.rpow_one] at hlo'
  rw [← Real.rpow_mul (by linarith), mul_one_div_cancel hn_pos.ne', Real.rpow_one] at hhi'
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Asymptotic upper bound of Corollary 5.3:
for `r ≥ 3`, `b : ZMod 2`, and `ε > 0`, eventually
`maxOneSidedFocalFreeCard b r n ≤ (oneSidedAsympBase r + ε) ^ n`. -/
theorem maxOneSidedFocalFreeCard_eventually_le {r : ℕ} (hr : 3 ≤ r) (b : ZMod 2) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (maxOneSidedFocalFreeCard b r n : ℝ) ≤ (oneSidedAsympBase r + ε) ^ n := by
  filter_upwards [oneSidedUpperSum_eventually_le hr hε] with n hn
  exact (maxOneSidedFocalFreeCard_le_sum hr b n).trans hn

/-! ### Specializations (`r = 3, 4`) and Concrete Witness -/

/-- For `r = 3`, `oneSidedAsympBase 3 = 5 / 4`, recovering Erdős–Frankl–Füredi (line 252). -/
theorem oneSidedAsympBase_three : oneSidedAsympBase 3 = 5 / 4 := by
  rw [oneSidedAsympBase_def]
  have hexp : (((3 : ℕ) : ℝ) - 1) / (((3 : ℕ) : ℝ) - 2) = ((2 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_natCast]; norm_num

/-- For `r = 4`, `oneSidedAsympBase 4 < 2 ^ (47 / 100)` (line 253). -/
theorem oneSidedAsympBase_four_lt : oneSidedAsympBase 4 < (2 : ℝ) ^ (47 / 100 : ℝ) := by
  rw [oneSidedAsympBase_def]
  have hsqrt : (213 / 41 : ℝ) < (3 : ℝ) ^ (((4 : ℝ) - 1) / ((4 : ℝ) - 2)) := by
    have hpow_eq : ((3 : ℝ) ^ (((4 : ℝ) - 1) / ((4 : ℝ) - 2))) ^ (2 : ℕ) = 27 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num [show ((4 : ℝ) - 1) / ((4 : ℝ) - 2) * 2 = ((3 : ℕ) : ℝ) by norm_num]
    have hsq : ((213 / 41 : ℝ)) ^ (2 : ℕ) <
        ((3 : ℝ) ^ (((4 : ℝ) - 1) / ((4 : ℝ) - 2))) ^ (2 : ℕ) := by rw [hpow_eq]; norm_num
    exact (pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq
  have h1 : 1 + ((4 : ℝ) - 2) / (3 : ℝ) ^ (((4 : ℝ) - 1) / ((4 : ℝ) - 2)) < 295 / 213 := by
    have hdiv := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 4 - 2) (by norm_num) hsqrt
    linarith
  have h2 : (295 / 213 : ℝ) < (2 : ℝ) ^ (47 / 100 : ℝ) := by
    have hpow_eq : ((2 : ℝ) ^ (47 / 100 : ℝ)) ^ (100 : ℕ) = (2 : ℝ) ^ (47 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hpow_lt : ((295 / 213 : ℝ)) ^ (100 : ℕ) < ((2 : ℝ) ^ (47 / 100 : ℝ)) ^ (100 : ℕ) := by
      rw [hpow_eq]; norm_num
    exact (pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : 100 ≠ 0)).mp hpow_lt
  calc 1 + (((4 : ℕ) : ℝ) - 2) / (((4 : ℕ) : ℝ) - 1) ^ ((((4 : ℕ) : ℝ) - 1) / (((4 : ℕ) : ℝ) - 2))
      = 1 + ((4 : ℝ) - 2) / (3 : ℝ) ^ (((4 : ℝ) - 1) / ((4 : ℝ) - 2)) := by norm_num
    _ < 295 / 213 := h1
    _ < (2 : ℝ) ^ (47 / 100 : ℝ) := h2

/-- Concrete non-vacuity witness at `(r, n, k) = (3, 4, 2)` verifying Theorem 5.2 and
exhibiting a `3`-element `2`-uniform `1`-focal-free family on `Fin 4`. -/
theorem oneSided_witness_three_four_two :
    3 ≤ maxUniformOneSidedFocalFreeCard 1 3 4 2 ∧
      (maxUniformOneSidedFocalFreeCard 1 3 4 2 : ℝ) ≤
        ((3 : ℝ) - 1) * ((4 : ℕ).choose (oneSidedCeil 3 2) : ℝ) /
          ((2 : ℕ).choose (oneSidedCeil 3 2) : ℝ) ∧
      ((3 : ℝ) - 1) * ((4 : ℕ).choose (oneSidedCeil 3 2) : ℝ) /
          ((2 : ℕ).choose (oneSidedCeil 3 2) : ℝ) = 4 := by
  let A : Finset (Fin 4) := {0, 1}; let B : Finset (Fin 4) := {0, 2}
  let C : Finset (Fin 4) := {0, 3}; let ℱ : Finset (Finset (Fin 4)) := {A, B, C}
  have hsz : (ℱ : Set (Finset (Fin 4))).Sized 2 := fun X hX ↦ by
    simp only [ℱ, mem_coe, mem_insert, mem_singleton] at hX
    rcases hX with rfl | rfl | rfl <;> decide
  have hno : ¬ ∃ ℋ ⊆ ℱ, #ℋ = 3 ∧ IsOneSidedFocalFamily 1 (ℋ.image equivZMod2Fun) := by
    rintro ⟨ℋ, hℋℱ, hℋ3, hℋfoc⟩
    have hℱ3 : #ℱ = 3 := by decide
    have hℋ_eq : ℋ = ℱ := eq_of_subset_of_card_le hℋℱ (by omega)
    subst hℋ_eq
    have h3 := (isSetOneFocalFamily_three_iff (by decide : A ≠ B) (by decide : A ≠ C)
      (by decide : B ≠ C)).mp (isOneSidedFocalFamily_one_image_equivZMod2Fun.mp hℋfoc)
    revert h3; decide
  refine ⟨(le_maxUniformOneSidedFocalFreeCard_iff 3 1 3 4 2).mpr ⟨ℱ, hsz, hno, by decide⟩,
    maxUniformOneSidedFocalFreeCard_one_le (by omega) (by omega), ?_⟩
  rw [oneSidedCeil_eq_div (by omega : 2 ≤ 3)]; norm_num

end Papers.arxiv_2010_05992
end
