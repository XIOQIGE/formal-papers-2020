module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "A new class of
   minimal asymptotic bases", arXiv:2006.14562 (v1), https://arxiv.org/abs/2006.14562v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_14562.GAdicBasis

import PaperLib.NumberTheory.AsymptoticBasis.BinaryPowerBasis
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# $\mathcal{G}$-adic Asymptotic Bases and Non-Minimal Augmented Bases

This module formalizes Theorems 1 and 2 from Section 1 of Melvyn B. Nathanson,
*A new class of minimal asymptotic bases* (`arXiv:2006.14562v1`).

## Main declarations

- `nsmul_gAdicPartitionBasis_eq_Ici_of_iUnion`,
  `isAsymptoticAddBasisOfOrder_gAdicPartitionBasis_of_iUnion`: exact `h`-fold sumset
  `h • gAdicPartitionBasis g W = Set.Ici h` and asymptotic basis property for any `1 ≤ h` and
  cover `⋃ i, W i = Set.univ`.
- `nsmul_gAdicPartitionBasis_eq_Ici`, `isAsymptoticAddBasisOfOrder_gAdicPartitionBasis`,
  `gAdicPartitionBasis_isAsymptoticAddBasis_and_nsmul`: `gAdicPartitionBasis g W` is an
  asymptotic additive basis of order `h ≥ 2` with `h`-fold sumset `Set.Ici h`.
- `insert_zero_isAddBasisOfOrder`, `insert_zero_not_isMinimalAsymptoticAddBasisOfOrder`,
  `insert_zero_isAddBasisOfOrder_and_not_minimal`: `{0} ∪ gAdicPartitionBasis g W` is an exact
  additive basis of order `h ≥ 2` that is not a minimal asymptotic additive basis of order `h`.

## Source correspondence

- `main.tex` (`arXiv:2006.14562v1`, Section 1):
  - Theorem : `gAdicPartitionBasis_isAsymptoticAddBasis_and_nsmul`,
    `nsmul_gAdicPartitionBasis_eq_Ici`, `isAsymptoticAddBasisOfOrder_gAdicPartitionBasis`.
  - Theorem : `insert_zero_isAddBasisOfOrder_and_not_minimal`,
    `insert_zero_isAddBasisOfOrder`, `insert_zero_not_isMinimalAsymptoticAddBasisOfOrder`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2006_14562

open PaperLib
open scoped Pointwise

/-! ### 1. Exact Sumset Completeness (`h • A_G(W) = [h, ∞)`) -/

section SumsetBasis

private lemma exists_nsmul_le_of_pos {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) {h : ℕ}
    {W : Fin h → Set ℕ} (hcov : (⋃ i, W i) = Set.univ) {n : ℕ} (hn : 0 < n) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ h ∧ n ∈ ℓ • gAdicPartitionBasis g W := by
  classical
  have hmem_iUnion : ∀ j : ℕ, ∃ i : Fin h, j ∈ W i := fun j ↦ by
    have hj : j ∈ ⋃ i, W i := hcov.symm ▸ Set.mem_univ j
    exact Set.mem_iUnion.mp hj
  let c : ℕ → Fin h := fun j ↦ (hmem_iUnion j).choose
  have hc : ∀ j, j ∈ W (c j) := fun j ↦ (hmem_iUnion j).choose_spec
  obtain ⟨F, hrep⟩ := exists_gAdicFinsetRep hg hn
  let Fi : Fin h → Finset ℕ := fun i ↦ F.filter (fun j ↦ c j = i)
  let L : Finset (Fin h) := Finset.univ.filter (fun i ↦ (Fi i).Nonempty)
  have hL_ne : L.Nonempty := by
    obtain ⟨j₀, hj₀⟩ := hrep.1
    refine ⟨c j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j₀, ?_⟩⟩⟩
    exact Finset.mem_filter.mpr ⟨hj₀, rfl⟩
  have hL_card_pos : 1 ≤ L.card := Finset.one_le_card.mpr hL_ne
  have hL_card_le : L.card ≤ h := by
    calc
      L.card ≤ (Finset.univ : Finset (Fin h)).card := Finset.card_le_univ L
      _ = h := Fintype.card_fin h
  let partVal : Fin h → ℕ := fun i ↦ ∑ j ∈ Fi i, Nat.GAdic.digit g n j * g j
  have hpart_mem : ∀ i ∈ L, partVal i ∈ gAdicPartitionBasis g W := by
    intro i hi
    have hne : (Fi i).Nonempty := (Finset.mem_filter.mp hi).2
    refine mem_gAdicPartitionBasis_iff.mpr ⟨i, ?_⟩
    rw [mem_gAdicSet_iff]
    refine ⟨Fi i, hne, fun j hj ↦ ?_, Nat.GAdic.digit g n, fun j hj ↦ ?_, rfl⟩
    · rw [Finset.mem_coe, Finset.mem_filter] at hj
      exact hj.2 ▸ hc j
    · exact hrep.2.1 j (Finset.mem_filter.mp hj).1
  have hpart_sum : ∑ i ∈ L, partVal i = n := by
    have hL_eq : ∑ i ∈ L, partVal i = ∑ i : Fin h, partVal i := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiL ↦ ?_
      have hempty : Fi i = ∅ := by
        by_contra hne
        exact hiL (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          Finset.nonempty_iff_ne_empty.mpr hne⟩)
      simp [partVal, hempty]
    rw [hL_eq]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := F) (t := Finset.univ) (g := c)
      (fun _ _ ↦ Finset.mem_univ _) (fun j ↦ Nat.GAdic.digit g n j * g j)
    exact hfib.trans hrep.2.2
  let e : Fin L.card ≃ ↥L := (Fintype.equivFinOfCardEq (Fintype.card_coe L)).symm
  refine ⟨L.card, hL_card_pos, hL_card_le, ?_⟩
  rw [Set.mem_nsmul_iff_exists_fin_sum]
  refine ⟨fun p ↦ partVal (e p).1, fun p ↦ hpart_mem (e p).1 (e p).2, ?_⟩
  calc
    ∑ p : Fin L.card, partVal (e p).1
        = ∑ x : ↥L, partVal x.1 := Fintype.sum_equiv e _ (fun x ↦ partVal x.1) (fun _ ↦ rfl)
    _ = ∑ i ∈ L, partVal i := Finset.sum_coe_sort L partVal
    _ = n := hpart_sum

private lemma exists_split_of_mem_gAdicPartitionBasis {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    {h : ℕ} {W : Fin h → Set ℕ} (hcov : (⋃ i, W i) = Set.univ)
    {ℓ n : ℕ} (v : Fin ℓ → ℕ) (hv : ∀ p, v p ∈ gAdicPartitionBasis g W)
    (hsum : ∑ p, v p = n) (hn : ℓ < n) :
    ∃ p₀ : Fin ℓ, ∃ x₁ ∈ gAdicPartitionBasis g W, ∃ x₂ ∈ gAdicPartitionBasis g W,
      x₁ + x₂ = v p₀ := by
  classical
  let A : Set ℕ := gAdicPartitionBasis g W
  have hrep_p : ∀ p : Fin ℓ, ∃ i : Fin h, ∃ F : Finset ℕ, F.Nonempty ∧ (F : Set ℕ) ⊆ W i ∧
      ∃ x : ℕ → ℕ, (∀ j ∈ F, 1 ≤ x j ∧ x j ≤ Nat.GAdic.quotBase g j - 1) ∧
        ∑ j ∈ F, x j * g j = v p := by
    intro p
    obtain ⟨i, hi⟩ := mem_gAdicPartitionBasis_iff.mp (hv p)
    obtain ⟨F, hFne, hFW, x, hx, hsum_p⟩ := mem_gAdicSet_iff.mp hi
    exact ⟨i, F, hFne, hFW, x, hx, hsum_p⟩
  let s : Fin ℓ → Fin h := fun p ↦ (hrep_p p).choose
  let F : Fin ℓ → Finset ℕ := fun p ↦ (hrep_p p).choose_spec.choose
  have hFne : ∀ p, (F p).Nonempty := fun p ↦ (hrep_p p).choose_spec.choose_spec.1
  have hFW : ∀ p, ((F p : Set ℕ)) ⊆ W (s p) := fun p ↦ (hrep_p p).choose_spec.choose_spec.2.1
  let x : Fin ℓ → ℕ → ℕ := fun p ↦ (hrep_p p).choose_spec.choose_spec.2.2.choose
  have hx : ∀ p, ∀ j ∈ F p, 1 ≤ x p j ∧ x p j ≤ Nat.GAdic.quotBase g j - 1 :=
    fun p ↦ (hrep_p p).choose_spec.choose_spec.2.2.choose_spec.1
  have hv_eq : ∀ p, ∑ j ∈ F p, x p j * g j = v p :=
    fun p ↦ (hrep_p p).choose_spec.choose_spec.2.2.choose_spec.2
  by_cases hcard : ∃ p₀ : Fin ℓ, 2 ≤ (F p₀).card
  · obtain ⟨p₀, hp₀⟩ := hcard
    obtain ⟨j₀, hj₀⟩ := hFne p₀
    let F' : Finset ℕ := {j₀}
    let F'' : Finset ℕ := (F p₀).erase j₀
    have hF''_ne : F''.Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hj₀]
      omega
    have hx₁ : ∑ j ∈ F', x p₀ j * g j ∈ A := by
      refine mem_gAdicPartitionBasis_iff.mpr ⟨s p₀, mem_gAdicSet_iff.mpr
        ⟨F', Finset.singleton_nonempty j₀, ?_, x p₀, ?_, rfl⟩⟩
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_singleton] at hj
        exact hj ▸ hFW p₀ hj₀
      · intro j hj
        rw [Finset.mem_singleton] at hj
        exact hj ▸ hx p₀ j₀ hj₀
    have hx₂ : ∑ j ∈ F'', x p₀ j * g j ∈ A := by
      refine mem_gAdicPartitionBasis_iff.mpr ⟨s p₀, mem_gAdicSet_iff.mpr
        ⟨F'', hF''_ne, ?_, x p₀, ?_, rfl⟩⟩
      · intro j hj
        exact hFW p₀ (Finset.mem_of_mem_erase hj)
      · intro j hj
        exact hx p₀ j (Finset.mem_of_mem_erase hj)
    have hsplit : (∑ j ∈ F', x p₀ j * g j) + (∑ j ∈ F'', x p₀ j * g j) = v p₀ := by
      rw [Finset.sum_singleton, Finset.add_sum_erase (F p₀) (fun j ↦ x p₀ j * g j) hj₀, hv_eq p₀]
    exact ⟨p₀, _, hx₁, _, hx₂, hsplit⟩
  · push Not at hcard
    have hcard1 : ∀ p, (F p).card = 1 := fun p ↦ by
      have hpos : 1 ≤ (F p).card := Finset.card_pos.mpr (hFne p)
      have hlt2 := hcard p
      omega
    let idx : Fin ℓ → ℕ := fun p ↦ (Finset.card_eq_one.mp (hcard1 p)).choose
    have hF_sing : ∀ p, F p = {idx p} := fun p ↦ (Finset.card_eq_one.mp (hcard1 p)).choose_spec
    have hidx_mem : ∀ p, idx p ∈ F p := fun p ↦ by rw [hF_sing p]; exact Finset.mem_singleton_self _
    have hidx_W : ∀ p, idx p ∈ W (s p) := fun p ↦ hFW p (hidx_mem p)
    have hv_mono : ∀ p, x p (idx p) * g (idx p) = v p := fun p ↦ by
      rw [← hv_eq p, hF_sing p, Finset.sum_singleton]
    have hx_bd : ∀ p, 1 ≤ x p (idx p) ∧ x p (idx p) ≤ Nat.GAdic.quotBase g (idx p) - 1 :=
      fun p ↦ hx p (idx p) (hidx_mem p)
    by_cases hcoeff : ∃ p₀ : Fin ℓ, 2 ≤ x p₀ (idx p₀)
    · obtain ⟨p₀, hp₀⟩ := hcoeff
      have hx₁ : 1 * g (idx p₀) ∈ A := by
        refine mem_gAdicPartitionBasis_iff.mpr ⟨s p₀, ?_⟩
        have hq : 2 ≤ Nat.GAdic.quotBase g (idx p₀) := hg.two_le_quotBase (idx p₀)
        exact mul_g_mem_gAdicSet (hidx_W p₀) le_rfl (by omega)
      have hx₂ : (x p₀ (idx p₀) - 1) * g (idx p₀) ∈ A := by
        refine mem_gAdicPartitionBasis_iff.mpr ⟨s p₀, ?_⟩
        have hbd := (hx_bd p₀).2
        exact mul_g_mem_gAdicSet (hidx_W p₀) (by omega) (by omega)
      have hsplit : 1 * g (idx p₀) + (x p₀ (idx p₀) - 1) * g (idx p₀) = v p₀ := by
        rw [← add_mul, Nat.add_sub_of_le (by omega : 1 ≤ x p₀ (idx p₀)), hv_mono p₀]
      exact ⟨p₀, _, hx₁, _, hx₂, hsplit⟩
    · push Not at hcoeff
      have hx1 : ∀ p, x p (idx p) = 1 := fun p ↦ by
        have h1 := (hx_bd p).1
        have h2 := hcoeff p
        omega
      have hv_g : ∀ p, g (idx p) = v p := fun p ↦ by
        simpa [hx1 p, one_mul] using hv_mono p
      by_cases hpos_j : ∃ p₀ : Fin ℓ, 1 ≤ idx p₀
      · obtain ⟨p₀, hp₀⟩ := hpos_j
        let j' : ℕ := idx p₀ - 1
        have hj'_univ : j' ∈ ⋃ i, W i := hcov.symm ▸ Set.mem_univ j'
        obtain ⟨s', hs'⟩ := Set.mem_iUnion.mp hj'_univ
        have hq : 2 ≤ Nat.GAdic.quotBase g j' := hg.two_le_quotBase j'
        have hx₁ : g j' ∈ A := mem_gAdicPartitionBasis_iff.mpr ⟨s', g_mem_gAdicSet hg hs'⟩
        have hx₂ : (Nat.GAdic.quotBase g j' - 1) * g j' ∈ A :=
          mem_gAdicPartitionBasis_iff.mpr
            ⟨s', mul_g_mem_gAdicSet hs' (by omega) le_rfl⟩
        have hsplit : g j' + (Nat.GAdic.quotBase g j' - 1) * g j' = v p₀ := by
          calc
            g j' + (Nat.GAdic.quotBase g j' - 1) * g j'
                = 1 * g j' + (Nat.GAdic.quotBase g j' - 1) * g j' := by rw [one_mul]
            _ = (1 + (Nat.GAdic.quotBase g j' - 1)) * g j' := (add_mul _ _ _).symm
            _ = Nat.GAdic.quotBase g j' * g j' := by rw [Nat.add_sub_of_le (by omega : 1 ≤ _)]
            _ = g j' * Nat.GAdic.quotBase g j' := mul_comm _ _
            _ = g (j' + 1) := hg.mul_quotBase j'
            _ = g (idx p₀) := by rw [Nat.sub_add_cancel hp₀]
            _ = v p₀ := hv_g p₀
        exact ⟨p₀, _, hx₁, _, hx₂, hsplit⟩
      · push Not at hpos_j
        have hv1 : ∀ p, v p = 1 := fun p ↦ by
          have hj0 : idx p = 0 := by
            have := hpos_j p
            omega
          rw [← hv_g p, hj0, hg.2.1]
        have hsum_eq : n = ℓ := by
          calc
            n = ∑ p : Fin ℓ, v p := hsum.symm
            _ = ∑ _p : Fin ℓ, 1 := Finset.sum_congr rfl fun p _ ↦ hv1 p
            _ = ℓ := by simp
        omega

/-- For `1 ≤ h` and any cover `⋃ i : Fin h, W i = Set.univ`, the `h`-fold sumset of
`gAdicPartitionBasis g W` equals `Set.Ici h`. -/
theorem nsmul_gAdicPartitionBasis_eq_Ici_of_iUnion {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    {h : ℕ} (hh : 1 ≤ h) {W : Fin h → Set ℕ} (hcov : (⋃ i, W i) = Set.univ) :
    h • gAdicPartitionBasis g W = Set.Ici h := by
  classical
  let A : Set ℕ := gAdicPartitionBasis g W
  ext n
  rw [Set.mem_Ici]
  constructor
  · intro hn
    obtain ⟨v, hvA, rfl⟩ := (Set.mem_nsmul_iff_exists_fin_sum A h n).mp hn
    calc
      h = ∑ _p : Fin h, 1 := by simp
      _ ≤ ∑ p : Fin h, v p :=
          Finset.sum_le_sum fun p _ ↦ pos_of_mem_gAdicPartitionBasis hg (hvA p)
  · intro hn
    let S : Finset ℕ := (Finset.Icc 1 h).filter (fun m ↦ n ∈ m • A)
    have hS_ne : S.Nonempty := by
      obtain ⟨ℓ₀, hℓ1, hℓh, hmem⟩ := exists_nsmul_le_of_pos hg hcov (lt_of_lt_of_le hh hn)
      exact ⟨ℓ₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hℓ1, hℓh⟩, hmem⟩⟩
    let ℓ : ℕ := S.max' hS_ne
    have hℓ_mem : ℓ ∈ S := Finset.max'_mem S hS_ne
    have hℓ_Icc : ℓ ∈ Finset.Icc 1 h := (Finset.mem_filter.mp hℓ_mem).1
    have hℓ_le : ℓ ≤ h := (Finset.mem_Icc.mp hℓ_Icc).2
    have hnℓ : n ∈ ℓ • A := (Finset.mem_filter.mp hℓ_mem).2
    rcases lt_or_eq_of_le hℓ_le with hℓ_lt | hℓ_eq
    · exfalso
      obtain ⟨v, hvA, hvsum⟩ := (Set.mem_nsmul_iff_exists_fin_sum A ℓ n).mp hnℓ
      obtain ⟨p₀, x₁, hx₁, x₂, hx₂, hxsum⟩ :=
        exists_split_of_mem_gAdicPartitionBasis hg hcov v hvA hvsum (lt_of_lt_of_le hℓ_lt hn)
      let v' : Fin (ℓ + 1) → ℕ := Fin.snoc (Function.update v p₀ x₁) x₂
      have hv'A : ∀ q, v' q ∈ A := by
        intro q
        refine Fin.lastCases ?_ (fun p ↦ ?_) q
        · dsimp [v']
          rw [Fin.snoc_last]
          exact hx₂
        · dsimp [v']
          rw [Fin.snoc_castSucc]
          by_cases hp : p = p₀
          · rw [hp, Function.update_self]
            exact hx₁
          · rw [Function.update_of_ne hp]
            exact hvA p
      have hv'sum : ∑ q : Fin (ℓ + 1), v' q = n := by
        rw [Fin.sum_univ_castSucc]
        have hsnoc_last : v' (Fin.last ℓ) = x₂ := Fin.snoc_last _ _
        have hsnoc_cast : ∀ p : Fin ℓ, v' p.castSucc = Function.update v p₀ x₁ p :=
          fun p ↦ Fin.snoc_castSucc _ _ p
        simp_rw [hsnoc_last, hsnoc_cast]
        have hsplit_upd :
            ∑ p : Fin ℓ, Function.update v p₀ x₁ p =
              x₁ + ∑ p ∈ Finset.univ.erase p₀, v p := by
          rw [← Finset.add_sum_erase Finset.univ (Function.update v p₀ x₁) (Finset.mem_univ p₀),
            Function.update_self]
          congr 1
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          exact Function.update_of_ne (Finset.ne_of_mem_erase hp) x₁ v
        have hsplit_v : v p₀ + ∑ p ∈ Finset.univ.erase p₀, v p = n := by
          rw [Finset.add_sum_erase Finset.univ v (Finset.mem_univ p₀), hvsum]
        omega
      have hn_succ : n ∈ (ℓ + 1) • A :=
        (Set.mem_nsmul_iff_exists_fin_sum A (ℓ + 1) n).mpr ⟨v', hv'A, hv'sum⟩
      have hsucc_mem : ℓ + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hℓ_lt⟩, hn_succ⟩
      have hle_max : ℓ + 1 ≤ ℓ := Finset.le_max' S (ℓ + 1) hsucc_mem
      omega
    · change n ∈ h • A
      rw [← hℓ_eq]
      exact hnℓ

/-- For `1 ≤ h` and any cover `⋃ i : Fin h, W i = Set.univ`, `gAdicPartitionBasis g W` is an
asymptotic additive basis of order `h`. -/
theorem isAsymptoticAddBasisOfOrder_gAdicPartitionBasis_of_iUnion {g : ℕ → ℕ}
    (hg : Nat.GAdic.IsSeq g) {h : ℕ} (hh : 1 ≤ h) {W : Fin h → Set ℕ}
    (hcov : (⋃ i, W i) = Set.univ) :
    (gAdicPartitionBasis g W).IsAsymptoticAddBasisOfOrder h := by
  rw [Set.isAsymptoticAddBasisOfOrder_def, nsmul_gAdicPartitionBasis_eq_Ici_of_iUnion hg hh hcov]
  refine (Set.finite_Iio h).subset fun n hn ↦ ?_
  rw [Set.mem_Iio]
  have hnot : ¬ h ≤ n := hn.2
  omega

/-- For `h ≥ 2`, a partition `W` of `ℕ`, and a $\mathcal{G}$-adic sequence `g`, the `h`-fold
sumset of `gAdicPartitionBasis g W` equals `{n : ℕ | n ≥ h}`. -/
theorem nsmul_gAdicPartitionBasis_eq_Ici {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) {h : ℕ}
    (hh : 2 ≤ h) {W : Fin h → Set ℕ} (hW : IsPartition h W) :
    h • gAdicPartitionBasis g W = Set.Ici h :=
  nsmul_gAdicPartitionBasis_eq_Ici_of_iUnion hg (by omega) hW.iUnion_eq

/-- For `h ≥ 2`, a partition `W` of `ℕ`, and a $\mathcal{G}$-adic sequence `g`,
`gAdicPartitionBasis g W` is an asymptotic additive basis of order `h`. -/
theorem isAsymptoticAddBasisOfOrder_gAdicPartitionBasis {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    {h : ℕ} (hh : 2 ≤ h) {W : Fin h → Set ℕ} (hW : IsPartition h W) :
    (gAdicPartitionBasis g W).IsAsymptoticAddBasisOfOrder h :=
  isAsymptoticAddBasisOfOrder_gAdicPartitionBasis_of_iUnion hg (by omega) hW.iUnion_eq

/-- For `h ≥ 2`, a partition `W` of `ℕ`, and a $\mathcal{G}$-adic sequence `g`,
`gAdicPartitionBasis g W` is an asymptotic additive basis of order `h` with `h`-fold sumset
`Set.Ici h`. -/
theorem gAdicPartitionBasis_isAsymptoticAddBasis_and_nsmul {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    {h : ℕ} (hh : 2 ≤ h) {W : Fin h → Set ℕ} (hW : IsPartition h W) :
    (gAdicPartitionBasis g W).IsAsymptoticAddBasisOfOrder h ∧
      h • gAdicPartitionBasis g W = Set.Ici h :=
  ⟨isAsymptoticAddBasisOfOrder_gAdicPartitionBasis hg hh hW,
    nsmul_gAdicPartitionBasis_eq_Ici hg hh hW⟩

end SumsetBasis

/-! ### 2. Exact Non-Minimal Basis Obtained by Adjoining Zero -/

section ZeroAugmentedBasis

/-- For `h ≥ 2`, a partition `W` of `ℕ`, and a $\mathcal{G}$-adic sequence `g`, the augmented set
`{0} ∪ gAdicPartitionBasis g W` is an exact additive basis of order `h`. -/
theorem insert_zero_isAddBasisOfOrder {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) {h : ℕ}
    (hh : 2 ≤ h) {W : Fin h → Set ℕ} (hW : IsPartition h W) :
    IsAddBasisOfOrder (insert 0 (gAdicPartitionBasis g W)) h := by
  let B : Set ℕ := gAdicPartitionBasis g W
  let A : Set ℕ := insert 0 B
  have h0A : 0 ∈ A := Set.mem_insert 0 B
  have h1A : 1 ∈ A := Set.mem_insert_of_mem 0 (one_mem_gAdicPartitionBasis hg hW.iUnion_eq)
  rw [isAddBasisOfOrder_iff]
  intro n
  rcases lt_or_ge n h with hlt | hge
  · rw [Set.mem_nsmul_iff_exists_fin_sum]
    refine ⟨fun p : Fin h ↦ if p.val < n then 1 else 0, fun p ↦ ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact h1A
      · exact h0A
    · have hsum_ite :
          ∑ p : Fin h, (if p.val < n then 1 else 0) =
            (Finset.univ.filter fun p : Fin h ↦ p.val < n).card := by
        simp [Finset.sum_boole]
      rw [hsum_ite]
      have hcard_lt : (Finset.univ.filter fun p : Fin h ↦ p.val < n).card = n := by
        have hbij :
            Finset.univ.filter (fun p : Fin h ↦ p.val < n) =
              (Finset.range n).attach.image fun k ↦
                ⟨k.1, lt_trans (Finset.mem_range.mp k.2) hlt⟩ := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hp
            exact ⟨p.1, hp, Fin.ext rfl⟩
          · rintro ⟨k, hk, hpk⟩
            rw [← hpk]
            exact hk
        rw [hbij, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_range]
        · intro a b hab
          exact Subtype.ext (congrArg Fin.val hab)
      exact hcard_lt
  · have hnB : n ∈ h • B := by
      rw [nsmul_gAdicPartitionBasis_eq_Ici hg hh hW]
      exact hge
    exact Set.nsmul_subset_nsmul_left (Set.subset_insert 0 B) hnB

/-- For `h ≥ 2`, a partition `W` of `ℕ`, and a $\mathcal{G}$-adic sequence `g`,
`{0} ∪ gAdicPartitionBasis g W` is not a minimal asymptotic additive basis of order `h`, because
removing `0` leaves `gAdicPartitionBasis g W`. -/
theorem insert_zero_not_isMinimalAsymptoticAddBasisOfOrder {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    {h : ℕ} (hh : 2 ≤ h) {W : Fin h → Set ℕ} (hW : IsPartition h W) :
    ¬ (insert 0 (gAdicPartitionBasis g W)).IsMinimalAsymptoticAddBasisOfOrder h := by
  let B : Set ℕ := gAdicPartitionBasis g W
  let A : Set ℕ := insert 0 B
  rw [Set.isMinimalAsymptoticAddBasisOfOrder_iff_erase]
  rintro ⟨_, herase⟩
  have hdiff : A \ {0} = B := Set.insert_sdiff_self_of_notMem (zero_notMem_gAdicPartitionBasis hg W)
  have hB_basis : B.IsAsymptoticAddBasisOfOrder h :=
    isAsymptoticAddBasisOfOrder_gAdicPartitionBasis hg hh hW
  exact herase 0 (Set.mem_insert 0 B) (hdiff ▸ hB_basis)

/-- For `h ≥ 2`, a partition `W` of `ℕ`, and a $\mathcal{G}$-adic sequence `g`,
`{0} ∪ gAdicPartitionBasis g W` is an additive basis of order `h` that is not a minimal asymptotic
additive basis of order `h`. -/
theorem insert_zero_isAddBasisOfOrder_and_not_minimal {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    {h : ℕ} (hh : 2 ≤ h) {W : Fin h → Set ℕ} (hW : IsPartition h W) :
    IsAddBasisOfOrder (insert 0 (gAdicPartitionBasis g W)) h ∧
      ¬ (insert 0 (gAdicPartitionBasis g W)).IsMinimalAsymptoticAddBasisOfOrder h :=
  ⟨insert_zero_isAddBasisOfOrder hg hh hW,
    insert_zero_not_isMinimalAsymptoticAddBasisOfOrder hg hh hW⟩

end ZeroAugmentedBasis

end Papers.arxiv_2006_14562
