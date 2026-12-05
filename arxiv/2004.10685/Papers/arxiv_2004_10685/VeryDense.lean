module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Korándi, Alexander Roberts, Alex
   Scott, "Exact stability for Tur\'an's Theorem", arXiv:2004.10685,
   https://arxiv.org/abs/2004.10685, DOI: https://doi.org/10.19086/aic.31079. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_10685.PentagonalTuran

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Very Dense `K_{r+1}`-Free Graphs (Section 3)

This module formalizes Section 3 of Korándi, Roberts, and Scott (`arXiv:2004.10685`):

## Main declarations

- `exists_delete_vertex_colorable_of_very_dense`: deleting a single vertex from a very dense
  `K_{r+1}`-free graph on `n ≥ 9 r⁴` vertices produces an `r`-colorable graph.
- `exists_cprGraph_of_very_dense`: every very dense `K_{r+1}`-free graph on `n ≥ 2⁸ r⁴` vertices
  is dominated in edge count and `r`-partite edit distance by a `CPR_r` graph.

## Source correspondence

-  (Lemma 3.1): `exists_delete_vertex_colorable_of_very_dense`.
-  (Theorem 3.2): `exists_cprGraph_of_very_dense`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2004_10685

private lemma card_edgeFinset_delete_vertex_add_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.induce ({v}ᶜ : Set V)).edgeFinset.card + G.degree v = G.edgeFinset.card := by
  classical
  let incV := G.incidenceFinset v
  let emb : Sym2 ({v}ᶜ : Set V) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, fun e₁ e₂ h ↦ by
      induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Subtype.ext h1, Subtype.ext h2]
      · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]⟩
  let indE := (G.induce ({v}ᶜ : Set V)).edgeFinset.map emb
  have hdisj : Disjoint indE incV := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [Finset.mem_map] at he1
    obtain ⟨e', _, rfl⟩ := he1
    induction e' using Sym2.ind with | _ a b =>
    have hmem : v ∈ Sym2.map Subtype.val s(a, b) := (G.mem_incidenceFinset.mp he2).2
    rw [Sym2.map_mk, Sym2.mem_iff] at hmem
    rcases hmem with h | h
    · exact a.2 h.symm
    · exact b.2 h.symm
  have hunion : indE ∪ incV = G.edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [Finset.mem_union, Finset.mem_map, G.mem_edgeFinset, G.mem_incidenceFinset, incV,
      indE, emb]
    constructor
    · rintro (⟨e', he', heq⟩ | ⟨hab, _⟩)
      · induction e' using Sym2.ind with | _ u w =>
        rw [(G.induce ({v}ᶜ : Set V)).mem_edgeFinset] at he'
        change Sym2.map Subtype.val s(u, w) = s(a, b) at heq
        rw [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact he'
        · exact he'.symm
      · exact hab
    · intro hab
      by_cases ha : a = v
      · exact Or.inr ⟨hab, ha ▸ Sym2.mem_mk_left a b⟩
      · by_cases hb : b = v
        · exact Or.inr ⟨hab, hb ▸ Sym2.mem_mk_right a b⟩
        · exact Or.inl ⟨s(⟨a, ha⟩, ⟨b, hb⟩),
            (G.induce ({v}ᶜ : Set V)).mem_edgeFinset.mpr hab, rfl⟩
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_map, G.card_incidenceFinset_eq_degree] at hcard
  exact hcard.symm

/-- For every `r ≥ 2` and every `K_{r+1}`-free graph `G` on `n ≥ 9 r⁴` vertices with
`e(G) ≥ t_r(n) - (n / r)(1 + 1 / r³)`, there exists a vertex `v` such that `G - v` is
`r`-colorable. -/
theorem exists_delete_vertex_colorable_of_very_dense {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hcf : G.CliqueFree (r + 1)) (hn : 9 * r ^ 4 ≤ Fintype.card V)
    (hedge :
      (turanNumber (Fintype.card V) r : ℝ) -
        ((Fintype.card V : ℝ) / (r : ℝ)) * (1 + 1 / (r : ℝ) ^ 3) ≤
        (G.edgeFinset.card : ℝ)) :
    ∃ v : V, (G.induce ({v}ᶜ : Set V)).Colorable r := by
  classical
  set n := Fintype.card V
  have hn_pos : 0 < n := by
    have : 0 < 9 * r ^ 4 := by positivity
    omega
  have hne : Nonempty V := Fintype.card_pos_iff.mp hn_pos
  by_cases hdeg : ∀ v : V,
      ((3 * (r : ℝ) - 4) / (3 * (r : ℝ) - 1)) * (n : ℝ) < (G.degree v : ℝ)
  · obtain ⟨vmin, hvmin⟩ := G.exists_minimal_degree_vertex
    have hmin_gt :
        ((3 * (r : ℝ) - 4) / (3 * (r : ℝ) - 1)) * (Fintype.card V : ℝ) < (G.minDegree : ℝ) := by
      rw [hvmin]
      exact hdeg vmin
    obtain ⟨C⟩ := SimpleGraph.colorable_of_cliqueFree_minDegree_gt_real G hr hcf hmin_gt
    obtain ⟨v⟩ := hne
    exact ⟨v, ⟨C.comp (SimpleGraph.Embedding.induce ({v}ᶜ : Set V)).toHom⟩⟩
  · push Not at hdeg
    obtain ⟨v, hv_deg⟩ := hdeg
    refine ⟨v, SimpleGraph.colorable_of_cliqueFree_of_turanNumber_sub_real_le
      (G.induce ({v}ᶜ : Set V)) hr ?_ ?_⟩
    · intro C hC
      refine hcf (C.map ⟨Subtype.val, Subtype.val_injective⟩) ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_map] at hx hy
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        exact hC.1 ha hb (fun h ↦ hxy (congrArg Subtype.val h))
      · rw [Finset.card_map, hC.2]
    · have hcard_sub : Fintype.card ({v}ᶜ : Set V) = n - 1 := by
        rw [Fintype.card_of_subtype (Finset.univ.erase v) (fun x ↦ by simp [ne_comm]),
          Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      rw [hcard_sub]
      have hsub_turan :
          (turanNumber (n - 1) r : ℝ) + ((r : ℝ) - 1) / (r : ℝ) * ((n - 1 : ℕ) : ℝ) ≤
            (turanNumber n r : ℝ) := by
        have h := SimpleGraph.turanNumber_add_one_ge_real (n - 1) r (by omega)
        rwa [Nat.sub_add_cancel hn_pos] at h
      have hdel_edges : ((G.induce ({v}ᶜ : Set V)).edgeFinset.card : ℝ) =
          (G.edgeFinset.card : ℝ) - (G.degree v : ℝ) := by
        have hnat := card_edgeFinset_delete_vertex_add_degree G v
        have hR : ((G.induce ({v}ᶜ : Set V)).edgeFinset.card : ℝ) + (G.degree v : ℝ) =
            (G.edgeFinset.card : ℝ) := by exact_mod_cast hnat
        linarith
      have hrR : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr
      have hnR : 9 * (r : ℝ) ^ 4 ≤ (n : ℝ) := by exact_mod_cast hn
      have hr_posR : (0 : ℝ) < r := by linarith
      have h3r1_pos : (0 : ℝ) < 3 * (r : ℝ) - 1 := by linarith
      have h3r4_pos : (0 : ℝ) < 3 * (r : ℝ) ^ 4 := by positivity
      have hstep1 :
          (turanNumber (n - 1) r : ℝ) + ((r : ℝ) - 1) / (r : ℝ) * ((n : ℝ) - 1) -
            ((n : ℝ) / (r : ℝ)) * (1 + 1 / (r : ℝ) ^ 3) -
            ((3 * (r : ℝ) - 4) / (3 * (r : ℝ) - 1)) * (n : ℝ) ≤
            ((G.induce ({v}ᶜ : Set V)).edgeFinset.card : ℝ) := by
        have hn1R : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub hn_pos, Nat.cast_one]
        rw [hn1R] at hsub_turan
        linarith
      have hid :
          ((r : ℝ) - 1) / (r : ℝ) * ((n : ℝ) - 1) -
            ((n : ℝ) / (r : ℝ)) * (1 + 1 / (r : ℝ) ^ 3) -
            ((3 * (r : ℝ) - 4) / (3 * (r : ℝ) - 1)) * (n : ℝ) =
          -(((n : ℝ) - 1) / (r : ℝ)) +
            ((n : ℝ) / ((r : ℝ) * (3 * (r : ℝ) - 1)) - (n : ℝ) / (r : ℝ) ^ 4) - 1 := by
        have hr_ne : (r : ℝ) ≠ 0 := hr_posR.ne'
        have h3r1_ne : 3 * (r : ℝ) - 1 ≠ 0 := h3r1_pos.ne'
        set d : ℝ := 3 * (r : ℝ) - 1
        have hrat : (3 * (r : ℝ) - 4) / d = 1 - 3 / d := by
          apply mul_right_cancel₀ h3r1_ne
          rw [div_mul_cancel₀ _ h3r1_ne, sub_mul, one_mul, div_mul_cancel₀ _ h3r1_ne]
          dsimp [d]; ring
        have hsplit : (n : ℝ) / ((r : ℝ) * d) =
            (n : ℝ) - (n : ℝ) / (r : ℝ) - ((3 * (r : ℝ) - 4) / d) * (n : ℝ) := by
          rw [hrat]
          have h1 : (n : ℝ) / ((r : ℝ) * d) = (n : ℝ) * (1 / ((r : ℝ) * d)) := by ring
          have h2 : 1 / ((r : ℝ) * d) = 1 - 1 / (r : ℝ) - (1 - 3 / d) := by
            apply mul_right_cancel₀ (mul_ne_zero hr_ne h3r1_ne)
            rw [div_mul_cancel₀ _ (mul_ne_zero hr_ne h3r1_ne)]
            simp only [sub_mul, one_mul]
            rw [show (1 / (r : ℝ)) * ((r : ℝ) * d) = d by field_simp [hr_ne],
              show (3 / d) * ((r : ℝ) * d) = 3 * (r : ℝ) by
                calc (3 / d) * ((r : ℝ) * d) = (3 / d * d) * (r : ℝ) := by ring
                  _ = 3 * (r : ℝ) := by rw [div_mul_cancel₀ _ h3r1_ne]]
            dsimp [d]; ring
          rw [h1, h2]
          ring
        have hpow : ((n : ℝ) / (r : ℝ)) * (1 + 1 / (r : ℝ) ^ 3) =
            (n : ℝ) / (r : ℝ) + (n : ℝ) / (r : ℝ) ^ 4 := by
          rw [mul_add, mul_one, show ((n : ℝ) / (r : ℝ)) * (1 / (r : ℝ) ^ 3) =
            (n : ℝ) / (r : ℝ) ^ 4 by ring]
        have hlin : ((r : ℝ) - 1) / (r : ℝ) * ((n : ℝ) - 1) =
            (n : ℝ) - (n : ℝ) / (r : ℝ) - 1 + 1 / (r : ℝ) := by
          have hr1 : ((r : ℝ) - 1) / (r : ℝ) = 1 - 1 / (r : ℝ) := by
            rw [sub_div, div_self hr_ne]
          rw [hr1]
          ring
        have hr1' : -(((n : ℝ) - 1) / (r : ℝ)) = -((n : ℝ) / (r : ℝ)) + 1 / (r : ℝ) := by ring
        linarith only [hsplit, hpow, hlin, hr1']
      have hdiff_ge :
          (n : ℝ) / (3 * (r : ℝ) ^ 4) ≤
            (n : ℝ) / ((r : ℝ) * (3 * (r : ℝ) - 1)) - (n : ℝ) / (r : ℝ) ^ 4 := by
        have hr_ne : (r : ℝ) ≠ 0 := hr_posR.ne'
        have h3r1_ne : 3 * (r : ℝ) - 1 ≠ 0 := h3r1_pos.ne'
        set d : ℝ := 3 * (r : ℝ) - 1
        have hcomb :
            (n : ℝ) / ((r : ℝ) * d) - (n : ℝ) / (r : ℝ) ^ 4 -
              (n : ℝ) / (3 * (r : ℝ) ^ 4) =
            (n : ℝ) * (3 * (r : ℝ) ^ 3 - 4 * d) / (3 * (r : ℝ) ^ 4 * d) := by
          have hden : 3 * (r : ℝ) ^ 4 * d ≠ 0 := by positivity
          apply mul_right_cancel₀ hden
          rw [div_mul_cancel₀ _ hden]
          have ht1 : ((n : ℝ) / ((r : ℝ) * d)) * (3 * (r : ℝ) ^ 4 * d) =
              3 * (n : ℝ) * (r : ℝ) ^ 3 := by
            calc ((n : ℝ) / ((r : ℝ) * d)) * (3 * (r : ℝ) ^ 4 * d)
                = ((n : ℝ) / ((r : ℝ) * d) * ((r : ℝ) * d)) * (3 * (r : ℝ) ^ 3) := by ring
              _ = (n : ℝ) * (3 * (r : ℝ) ^ 3) := by
                  rw [div_mul_cancel₀ _ (mul_ne_zero hr_ne h3r1_ne)]
              _ = 3 * (n : ℝ) * (r : ℝ) ^ 3 := by ring
          have ht2 : ((n : ℝ) / (r : ℝ) ^ 4) * (3 * (r : ℝ) ^ 4 * d) = (n : ℝ) * (3 * d) := by
            calc ((n : ℝ) / (r : ℝ) ^ 4) * (3 * (r : ℝ) ^ 4 * d)
                = ((n : ℝ) / (r : ℝ) ^ 4 * (r : ℝ) ^ 4) * (3 * d) := by ring
              _ = (n : ℝ) * (3 * d) := by rw [div_mul_cancel₀ _ (pow_ne_zero 4 hr_ne)]
          have ht3 : ((n : ℝ) / (3 * (r : ℝ) ^ 4)) * (3 * (r : ℝ) ^ 4 * d) = (n : ℝ) * d := by
            calc ((n : ℝ) / (3 * (r : ℝ) ^ 4)) * (3 * (r : ℝ) ^ 4 * d)
                = ((n : ℝ) / (3 * (r : ℝ) ^ 4) * (3 * (r : ℝ) ^ 4)) * d := by ring
              _ = (n : ℝ) * d := by rw [div_mul_cancel₀ _ (by positivity)]
          rw [sub_mul, sub_mul, ht1, ht2, ht3]
          ring
        have hpoly : 0 ≤ 3 * (r : ℝ) ^ 3 - 4 * d := by
          have : 0 ≤ ((r : ℝ) - 2) * (3 * (r : ℝ) ^ 2 + 6 * (r : ℝ)) := by positivity
          dsimp [d]; linarith
        have hden : 0 < 3 * (r : ℝ) ^ 4 * d := by positivity
        have hnonneg : 0 ≤ (n : ℝ) * (3 * (r : ℝ) ^ 3 - 4 * d) / (3 * (r : ℝ) ^ 4 * d) :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg n) hpoly) hden.le
        linarith only [hcomb, hnonneg]
      have h2_le : (2 : ℝ) ≤ (n : ℝ) / (3 * (r : ℝ) ^ 4) - 1 := by
        rw [le_sub_iff_add_le, le_div_iff₀ h3r4_pos]
        linarith
      have hn1R : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn_pos, Nat.cast_one]
      rw [hn1R]
      linarith

private lemma prod_le_mul_add_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a ^ 2 + b ≤ a * b + a := by
  have h : (a - 1) * (b - a) ≥ 0 := Nat.zero_le _
  zify [ha, hab] at h ⊢
  nlinarith

private lemma very_dense_ratio_le (r : ℕ) (hr : 2 ≤ r) :
    (1 : ℝ) / (r : ℝ) * (1 + 1 / (r : ℝ) ^ 3) ≤ 1 := by
  have hrR : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr
  have hr_pos : (0 : ℝ) < r := by linarith
  have hr4 : (16 : ℝ) ≤ (r : ℝ) ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ (r : ℝ) ^ 4 := by gcongr
  have hr3 : (8 : ℝ) ≤ (r : ℝ) ^ 3 := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ (r : ℝ) ^ 3 := by gcongr
  have hpow : (r : ℝ) ^ 3 + 1 ≤ (r : ℝ) ^ 4 := by
    have : 2 * (r : ℝ) ^ 3 ≤ (r : ℝ) ^ 4 := by
      have : (r : ℝ) ^ 4 = (r : ℝ) * (r : ℝ) ^ 3 := by ring
      nlinarith
    linarith
  have heq : (1 : ℝ) / (r : ℝ) * (1 + 1 / (r : ℝ) ^ 3) = ((r : ℝ) ^ 3 + 1) / (r : ℝ) ^ 4 := by
    field_simp [hr_pos.ne']
  rw [heq, div_le_one (by positivity)]
  exact hpow

private lemma turanNumber_pred_le_real (n r : ℕ) (hr : 2 ≤ r) :
    (turanNumber n (r - 1) : ℝ) ≤ ((r : ℝ) - 2) / ((r : ℝ) - 1) * (n : ℝ) ^ 2 / 2 := by
  set k := r - 1
  have hk_pos : 0 < k := by omega
  have hnat : 2 * k * turanNumber n k ≤ (k - 1) * n ^ 2 :=
    SimpleGraph.mul_turanNumber_le
  have hR : 2 * (k : ℝ) * (turanNumber n k : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hnat
  have hkR : (k : ℝ) = (r : ℝ) - 1 := by
    dsimp [k]; rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have hk1R : ((k - 1 : ℕ) : ℝ) = (r : ℝ) - 2 := by
    dsimp [k]; rw [Nat.cast_sub (by omega : 1 ≤ r - 1), Nat.cast_sub (by omega : 1 ≤ r)]
    push_cast; ring
  have hk_posR : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr
    linarith
  rw [hkR, hk1R] at hR
  have hdiv : ((r : ℝ) - 2) / ((r : ℝ) - 1) * (n : ℝ) ^ 2 / 2 =
      (((r : ℝ) - 2) * (n : ℝ) ^ 2) / (2 * ((r : ℝ) - 1)) := by
    field_simp [hk_posR.ne']
  rw [hdiv, le_div_iff₀ (by linarith)]
  linarith

private lemma two_mul_sum_pair_lt_eq_sum_ne' {r : ℕ} (T : Fin r → ℕ) :
    2 * (∑ i : Fin r, ∑ j : Fin r, if i < j then T i * T j else 0) =
      ∑ i : Fin r, ∑ j : Fin r, if i ≠ j then T i * T j else 0 := by
  have h1 :
      (∑ i : Fin r, ∑ j : Fin r, if i ≠ j then T i * T j else 0) =
        (∑ i : Fin r, ∑ j : Fin r, if i < j then T i * T j else 0) +
        (∑ i : Fin r, ∑ j : Fin r, if j < i then T i * T j else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hne : i ≠ j := hij.ne
      have hnot : ¬ j < i := hij.not_gt
      simp [hij, hne, hnot]
    · simp
    · have hne : i ≠ j := hji.ne'
      have hnot : ¬ i < j := hji.not_gt
      simp [hji, hne, hnot]
  have h2 :
      (∑ i : Fin r, ∑ j : Fin r, if j < i then T i * T j else 0) =
        ∑ i : Fin r, ∑ j : Fin r, if i < j then T i * T j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm]
  omega

private lemma sum_pair_lt_succAbove {r' : ℕ} (T : Fin (r' + 1) → ℕ) (i₀ : Fin (r' + 1)) :
    (∑ i : Fin (r' + 1), ∑ j : Fin (r' + 1), if i < j then T i * T j else 0) ≤
      (∑ p : Fin r', ∑ q : Fin r',
        if p < q then T (Fin.succAbove i₀ p) * T (Fin.succAbove i₀ q) else 0) +
      T i₀ * (∑ p : Fin r', T (Fin.succAbove i₀ p)) := by
  have h2 :
      2 * (∑ i : Fin (r' + 1), ∑ j : Fin (r' + 1), if i < j then T i * T j else 0) =
        2 * ((∑ p : Fin r', ∑ q : Fin r',
          if p < q then T (Fin.succAbove i₀ p) * T (Fin.succAbove i₀ q) else 0) +
          T i₀ * (∑ p : Fin r', T (Fin.succAbove i₀ p))) := by
    rw [Nat.mul_add, two_mul_sum_pair_lt_eq_sum_ne' T,
      two_mul_sum_pair_lt_eq_sum_ne' (fun p : Fin r' ↦ T (Fin.succAbove i₀ p))]
    rw [Fin.sum_univ_succAbove _ i₀]
    simp_rw [Fin.sum_univ_succAbove _ i₀]
    have h00 : (if i₀ ≠ i₀ then T i₀ * T i₀ else 0) = 0 := by simp
    have h0R :
        (∑ p : Fin r', if i₀ ≠ Fin.succAbove i₀ p then T i₀ * T (Fin.succAbove i₀ p) else 0) =
          T i₀ * ∑ p : Fin r', T (Fin.succAbove i₀ p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp
    have hR0 :
        (∑ p : Fin r', if Fin.succAbove i₀ p ≠ i₀ then T (Fin.succAbove i₀ p) * T i₀ else 0) =
          T i₀ * ∑ p : Fin r', T (Fin.succAbove i₀ p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [mul_comm]
    have hRR :
        (∑ p : Fin r', ∑ q : Fin r',
          if Fin.succAbove i₀ p ≠ Fin.succAbove i₀ q then
            T (Fin.succAbove i₀ p) * T (Fin.succAbove i₀ q)
          else 0) =
        ∑ p : Fin r', ∑ q : Fin r',
          if p ≠ q then T (Fin.succAbove i₀ p) * T (Fin.succAbove i₀ q) else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      have hinj : (Fin.succAbove i₀ p ≠ Fin.succAbove i₀ q) ↔ (p ≠ q) :=
        not_congr (Fin.succAbove_right_injective.eq_iff)
      simp [hinj]
    rw [h00, h0R, zero_add, Finset.sum_add_distrib, hR0, hRR]
    ring
  omega

/-- For every `r ≥ 2` and every `K_{r+1}`-free graph `G` on `n ≥ 2⁸ r⁴` vertices with
`e(G) ≥ t_r(n) - (n / r)(1 + 1 / r³)`, there exists a `CPR_r` graph `G*` on `n` vertices with
`e(G*) ≥ e(G)` and `D_r(G*) ≥ D_r(G)`. -/
theorem exists_cprGraph_of_very_dense {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hcf : G.CliqueFree (r + 1)) (hn : 2 ^ 8 * r ^ 4 ≤ Fintype.card V)
    (hedge :
      (turanNumber (Fintype.card V) r : ℝ) -
        ((Fintype.card V : ℝ) / (r : ℝ)) * (1 + 1 / (r : ℝ) ^ 3) ≤
        (G.edgeFinset.card : ℝ)) :
    ∃ (GStar : SimpleGraph (Fin (Fintype.card V))) (_ : DecidableRel GStar.Adj),
      IsCPRGraph r GStar ∧
      G.edgeFinset.card ≤ GStar.edgeFinset.card ∧
      G.partiteDist r ≤ GStar.partiteDist r := by
  classical
  set n := Fintype.card V
  have hr_pos : 0 < r := by omega
  have h01 : (0 : ℕ) < r := by omega
  have h11 : (1 : ℕ) < r := by omega
  have hn_pos : 0 < n := by
    have : 0 < 2 ^ 8 * r ^ 4 := by positivity
    omega
  by_cases hcol : G.Colorable r
  · have hdist0 : G.partiteDist r = 0 := (G.partiteDist_eq_zero_iff_colorable hr_pos).mpr hcol
    obtain ⟨x, y, m, hm_cpr, hcard_m, hedge_m, _⟩ :=
      exists_cprGraph_sample (r := r) (n := n) (s := 0) hr
        (by simp only [CharP.cast_eq_zero]; positivity)
    rw [card_cprVertex hr x y m] at hcard_m
    let GStar := cprGraphOnFin hr x y m hcard_m
    refine ⟨GStar, inferInstance, isCPRGraph_cprGraphOnFin hr hm_cpr hcard_m, ?_, ?_⟩
    · rw [card_edgeFinset_cprGraphOnFin hr x y m hcard_m]
      have hedge_nat : turanNumber n r ≤ (cprGraph r x y m).edgeFinset.card := by
        have : (turanNumber n r : ℝ) ≤ ((cprGraph r x y m).edgeFinset.card : ℝ) := by
          simpa using hedge_m
        exact_mod_cast this
      exact hcf.card_edgeFinset_le.trans hedge_nat
    · rw [hdist0]
      exact Nat.zero_le _
  · have hn_almost : 9 * r ^ 4 ≤ n := le_trans (by omega : 9 * r ^ 4 ≤ 2 ^ 8 * r ^ 4) hn
    obtain ⟨v, ⟨C⟩⟩ := exists_delete_vertex_colorable_of_very_dense G hr hcf hn_almost hedge
    let U : Fin r → Finset V := fun i ↦
      Finset.univ.filter fun w ↦ ∃ hw : w ≠ v, C ⟨w, hw⟩ = i
    have hU_disj : Pairwise fun i j : Fin r ↦ Disjoint (U i) (U j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro w hwi hwj
      rw [Finset.mem_filter] at hwi hwj
      obtain ⟨_, hw, hci⟩ := hwi
      obtain ⟨_, hw', hcj⟩ := hwj
      exact hij (hci.symm.trans hcj)
    have hU_cov : (Finset.univ : Finset (Fin r)).biUnion U = Finset.univ.erase v := by
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase, U,
        Finset.mem_filter]
      constructor
      · rintro ⟨i, hw, _⟩
        exact ⟨hw, trivial⟩
      · intro hw
        exact ⟨C ⟨w, hw.1⟩, hw.1, rfl⟩
    let degInU : Fin r → ℕ := fun i ↦ (G.neighborFinset v ∩ U i).card
    let σ : Equiv.Perm (Fin r) := Tuple.sort degInU
    have hσ_mono : Monotone (degInU ∘ σ) := Tuple.monotone_sort degInU
    let U' : Fin r → Finset V := fun i ↦ U (σ i)
    have hU'_disj : Pairwise fun i j : Fin r ↦ Disjoint (U' i) (U' j) :=
      fun i j hij ↦ hU_disj (σ.injective.ne hij)
    have hU'_cov : (Finset.univ : Finset (Fin r)).biUnion U' = Finset.univ.erase v := by
      rw [← hU_cov]
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, U']
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simpa using hi⟩⟩
    have hv_not_mem : ∀ i : Fin r, v ∉ U' i := fun i hv ↦ by
      have : v ∈ Finset.univ.erase v := hU'_cov ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩
      exact (Finset.mem_erase.mp this).1 rfl
    have hU'_indep : ∀ i : Fin r, ∀ x ∈ U' i, ∀ y ∈ U' i, ¬ G.Adj x y := fun i x hx y hy hxy ↦ by
      simp only [U', U, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      obtain ⟨hx_ne, hCx⟩ := hx
      obtain ⟨hy_ne, hCy⟩ := hy
      exact C.valid (v := ⟨x, hx_ne⟩) (w := ⟨y, hy_ne⟩) hxy (hCx.trans hCy.symm)
    let m₀ : Fin r → ℕ := fun i ↦ (U' i).card
    let a : Fin r → ℕ := fun i ↦ (G.neighborFinset v ∩ U' i).card
    have ha_mono : Monotone a := fun _ _ hij ↦ hσ_mono hij
    have ha_le_m : ∀ i : Fin r, a i ≤ m₀ i := fun i ↦
      Finset.card_le_card Finset.inter_subset_right
    have ha0_pos : 1 ≤ a ⟨0, h01⟩ := by
      by_contra h0
      have ha0_zero : a ⟨0, h01⟩ = 0 := by omega
      have hdisj_v : Disjoint (G.neighborFinset v) (U' ⟨0, h01⟩) := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        exact Finset.card_eq_zero.mp ha0_zero
      let C' : V → Fin r := fun w ↦
        if h : w = v then σ ⟨0, h01⟩ else C ⟨w, h⟩
      refine hcol ⟨SimpleGraph.Coloring.mk C' fun {x y} hxy heq ↦ ?_⟩
      by_cases hxv : x = v
      · subst hxv
        have hyv : y ≠ x := hxy.ne'
        have hyC : C ⟨y, hyv⟩ = σ ⟨0, h01⟩ := by
          simpa [C', hyv] using heq.symm
        have hyU : y ∈ U' ⟨0, h01⟩ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyv, hyC⟩
        exact Finset.disjoint_left.mp hdisj_v ((G.mem_neighborFinset x y).mpr hxy) hyU
      · by_cases hyv : y = v
        · subst hyv
          have hxC : C ⟨x, hxv⟩ = σ ⟨0, h01⟩ := by
            simpa [C', hxv] using heq
          have hxU : x ∈ U' ⟨0, h01⟩ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv, hxC⟩
          exact Finset.disjoint_left.mp hdisj_v ((G.mem_neighborFinset y x).mpr hxy.symm) hxU
        · have hCeq : C ⟨x, hxv⟩ = C ⟨y, hyv⟩ := by simpa [C', hxv, hyv] using heq
          exact C.valid (v := ⟨x, hxv⟩) (w := ⟨y, hyv⟩) hxy hCeq
    have hdist_le : G.partiteDist r ≤ a ⟨0, h01⟩ := by
      let S₀ := G.neighborFinset v ∩ U' ⟨0, h01⟩
      let delE : Finset (Sym2 V) := S₀.image (fun w ↦ s(v, w))
      let C' : V → Fin r := fun w ↦
        if h : w = v then σ ⟨0, h01⟩ else C ⟨w, h⟩
      have hcol' : (G.deleteEdges (delE : Set (Sym2 V))).Colorable r := by
        refine ⟨SimpleGraph.Coloring.mk C' fun {x y} hxy heq ↦ ?_⟩
        rw [SimpleGraph.deleteEdges_adj, Finset.mem_coe] at hxy
        by_cases hxv : x = v
        · subst hxv
          have hyv : y ≠ x := hxy.1.ne'
          have hyC : C ⟨y, hyv⟩ = σ ⟨0, h01⟩ := by simpa [C', hyv] using heq.symm
          have hyU : y ∈ U' ⟨0, h01⟩ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyv, hyC⟩
          have hyS : y ∈ S₀ := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr hxy.1, hyU⟩
          exact hxy.2 (Finset.mem_image.mpr ⟨y, hyS, rfl⟩)
        · by_cases hyv : y = v
          · subst hyv
            have hxC : C ⟨x, hxv⟩ = σ ⟨0, h01⟩ := by simpa [C', hxv] using heq
            have hxU : x ∈ U' ⟨0, h01⟩ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv, hxC⟩
            have hxS : x ∈ S₀ :=
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr hxy.1.symm, hxU⟩
            exact hxy.2 (Finset.mem_image.mpr ⟨x, hxS, Sym2.eq_swap⟩)
          · have hCeq : C ⟨x, hxv⟩ = C ⟨y, hyv⟩ := by simpa [C', hxv, hyv] using heq
            exact C.valid (v := ⟨x, hxv⟩) (w := ⟨y, hyv⟩) hxy.1 hCeq
      exact (G.partiteDist_le_card_of_deleteEdges hcol').trans Finset.card_image_le
    have hsum_m : (∑ i : Fin r, m₀ i) = n - 1 := by
      have h1 : ((Finset.univ : Finset (Fin r)).biUnion U').card = ∑ i : Fin r, (U' i).card :=
        Finset.card_biUnion (fun i _ j _ hij ↦ hU'_disj hij)
      rw [hU'_cov, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at h1
      exact h1.symm
    have hsum_a : (∑ i : Fin r, a i) = G.degree v := by
      have hinter :
          (Finset.univ : Finset (Fin r)).biUnion (fun i ↦ G.neighborFinset v ∩ U' i) =
            G.neighborFinset v := by
        rw [← Finset.inter_biUnion, hU'_cov]
        ext w
        simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ,
          and_true]
        exact ⟨And.left, fun hvw ↦ ⟨hvw, G.ne_of_adj hvw.symm⟩⟩
      have hdisj_a :
          Pairwise fun i j : Fin r ↦
            Disjoint (G.neighborFinset v ∩ U' i) (G.neighborFinset v ∩ U' j) :=
        fun i j hij ↦ (hU'_disj hij).mono Finset.inter_subset_right Finset.inter_subset_right
      have hcard := Finset.card_biUnion (s := Finset.univ) (fun i _ j _ hij ↦ hdisj_a hij)
      rw [hinter, G.card_neighborFinset_eq_degree] at hcard
      exact hcard.symm
    have hedge_upper :
        G.edgeFinset.card + a ⟨0, h01⟩ * a ⟨1, h11⟩ ≤
          (∑ i : Fin r, ∑ j : Fin r, if i < j then m₀ i * m₀ j else 0) +
            ∑ i : Fin r, a i := by
      have hdel := card_edgeFinset_delete_vertex_add_degree G v
      let U'_sub : Fin r → Finset ({v}ᶜ : Set V) := fun i ↦
        Finset.univ.filter fun w ↦ w.1 ∈ U' i
      have hU'sub_card : ∀ i : Fin r, (U'_sub i).card = m₀ i := fun i ↦ by
        refine Finset.card_bij (fun w _ ↦ w.1)
          (fun w hw ↦ (Finset.mem_filter.mp hw).2)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun w hw ↦ ?_)
        have hwv : w ≠ v := fun h ↦ hv_not_mem i (h ▸ hw)
        exact ⟨⟨w, hwv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
      have hU'sub_disj : Pairwise fun i j : Fin r ↦ Disjoint (U'_sub i) (U'_sub j) := by
        intro i j hij
        rw [Finset.disjoint_left]
        intro w hwi hwj
        exact Finset.disjoint_left.mp (hU'_disj hij)
          (Finset.mem_filter.mp hwi).2 (Finset.mem_filter.mp hwj).2
      have hU'sub_cov : (Finset.univ : Finset (Fin r)).biUnion U'_sub = Finset.univ := by
        ext w
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        have hw_cov : w.1 ∈ (Finset.univ : Finset (Fin r)).biUnion U' := by
          rw [hU'_cov]
          exact Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hw_cov
        exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩⟩
      have hpart_sub :=
        SimpleGraph.card_edgeFinset_add_sdiff_completeMultipartiteOn
          (G.induce ({v}ᶜ : Set V)) hU'sub_disj hU'sub_cov
      have hind_zero :
          (∑ i : Fin r,
            ((G.induce ({v}ᶜ : Set V)).induce
              (U'_sub i : Set ({v}ᶜ : Set V))).edgeFinset.card) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        rcases e with ⟨x, y⟩
        rw [SimpleGraph.mem_edgeFinset] at he
        exact hU'_indep i x.1.1 (Finset.mem_filter.mp x.2).2 y.1.1 (Finset.mem_filter.mp y.2).2 he
      rw [hind_zero, add_zero] at hpart_sub
      have hK_card :
          (SimpleGraph.completeMultipartiteOn U'_sub).edgeFinset.card =
            ∑ i : Fin r, ∑ j : Fin r, if i < j then m₀ i * m₀ j else 0 := by
        have h2a := SimpleGraph.two_mul_card_edgeFinset_completeMultipartiteOn hU'sub_disj
        have h2b := two_mul_sum_pair_lt_eq_sum_ne' m₀
        simp_rw [hU'sub_card] at h2a
        omega
      have hmiss_le :
          a ⟨0, h01⟩ * a ⟨1, h11⟩ ≤
            ((SimpleGraph.completeMultipartiteOn U'_sub).edgeFinset \
              (G.induce ({v}ᶜ : Set V)).edgeFinset).card := by
        let S_sub : Fin r → Finset ({v}ᶜ : Set V) := fun i ↦
          Finset.univ.filter fun w ↦ w.1 ∈ G.neighborFinset v ∩ U' i
        have hsub : ∀ i : Fin r, S_sub i ⊆ U'_sub i := fun i w hw ↦ by
          simp only [S_sub, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter] at hw
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2⟩
        have hS_card : ∀ i : Fin r, (S_sub i).card = a i := fun i ↦ by
          refine Finset.card_bij (fun w _ ↦ w.1)
            (fun w hw ↦ (Finset.mem_filter.mp hw).2)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun w hw ↦ ?_)
          have hwv : w ≠ v := fun h ↦ hv_not_mem i (h ▸ (Finset.mem_inter.mp hw).2)
          exact ⟨⟨w, hwv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
        have hcf_sub :
            ((G.induce ({v}ᶜ : Set V)).induce
              (((Finset.univ : Finset (Fin r)).biUnion S_sub : Finset ({v}ᶜ : Set V)) :
                Set ({v}ᶜ : Set V))).CliqueFree r := by
          intro C hC
          let fEmb :
              (((Finset.univ : Finset (Fin r)).biUnion S_sub : Finset ({v}ᶜ : Set V)) :
                Set ({v}ᶜ : Set V)) ↪ V :=
            ⟨fun x ↦ x.1.1, fun x y h ↦ Subtype.ext (Subtype.ext h)⟩
          let C' : Finset V := insert v (C.map fEmb)
          have hv_not : v ∉ C.map fEmb := by
            rw [Finset.mem_map]
            rintro ⟨x, _, hx⟩
            exact x.1.2 hx
          have hC' : G.IsNClique (r + 1) C' := by
            refine ⟨?_, ?_⟩
            · intro x hx y hy hxy
              rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_map] at hx hy
              rcases hx with rfl | ⟨x', hx', rfl⟩ <;> rcases hy with rfl | ⟨y', hy', rfl⟩
              · exact (hxy rfl).elim
              · have hy_mem := Finset.mem_biUnion.mp (Finset.mem_coe.mp y'.2)
                obtain ⟨i, _, hi⟩ := hy_mem
                simp only [S_sub, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
                  G.mem_neighborFinset] at hi
                exact hi.1
              · have hx_mem := Finset.mem_biUnion.mp (Finset.mem_coe.mp x'.2)
                obtain ⟨i, _, hi⟩ := hx_mem
                simp only [S_sub, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
                  G.mem_neighborFinset] at hi
                exact hi.1.symm
              · have hne' : x' ≠ y' := fun h ↦ hxy (congrArg fEmb h)
                exact hC.1 hx' hy' hne'
            · rw [Finset.card_insert_of_notMem hv_not, Finset.card_map, hC.2]
          exact hcf C' hC'
        have hm_prod : ∀ i j : Fin r, i ≠ j →
            a ⟨0, h01⟩ * a ⟨1, h11⟩ ≤ (S_sub i).card * (S_sub j).card := fun i j hij ↦ by
          rw [hS_card i, hS_card j]
          have h0_le : ∀ k : Fin r, a ⟨0, h01⟩ ≤ a k := fun k ↦
            ha_mono (Fin.mk_le_mk.mpr (Nat.zero_le k.1))
          have h1_le : ∀ k : Fin r, k ≠ ⟨0, h01⟩ → a ⟨1, h11⟩ ≤ a k := fun k hk ↦ by
            have hk1 : 1 ≤ k.1 := by
              by_contra hlt
              exact hk (Fin.ext (by simp; omega))
            exact ha_mono (Fin.mk_le_mk.mpr hk1)
          by_cases hi0 : i = ⟨0, h01⟩
          · subst hi0
            exact Nat.mul_le_mul le_rfl (h1_le j hij.symm)
          · rw [mul_comm]
            exact Nat.mul_le_mul (h1_le i hi0) (h0_le j)
        exact SimpleGraph.card_sdiff_completeMultipartiteOn_ge_of_cliqueFree
          (G.induce ({v}ᶜ : Set V)) hr hU'sub_disj hsub hcf_sub hm_prod
      omega
    set a₁ : ℕ := a ⟨0, h01⟩
    set a₂ : ℕ := a ⟨1, h11⟩
    have ha12 : a₁ ≤ a₂ := ha_mono (Fin.mk_le_mk.mpr (by decide : 0 ≤ 1))
    have hm_ge_2a1 : ∀ i' : Fin r, 2 * a₁ ≤ m₀ i' := by
      have ha1_sq_le : (a₁ : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by
        have hblow :
            (∑ i : Fin r, ∑ j : Fin r, if i < j then m₀ i * m₀ j else 0) ≤
              turanNumber (n - 1) r := by
          rw [sum_pair_lt_eq_card_edgeFinset_blowup_top m₀]
          have hT := SimpleGraph.card_edgeFinset_blowup_top_le_turanNumber m₀
          rwa [hsum_m] at hT
        have hturan_mono : (turanNumber (n - 1) r : ℝ) ≤ (turanNumber n r : ℝ) := by
          have h := SimpleGraph.turanNumber_mono_add_real (r := r) hr_pos (Nat.sub_le n 1)
          have hnn : 0 ≤ ((r : ℝ) - 1) / (r : ℝ) * ((n - 1 : ℕ) : ℝ) *
              ((n : ℝ) - ((n - 1 : ℕ) : ℝ)) := by
            have hr1R : (1 : ℝ) ≤ r := by exact_mod_cast hr_pos
            have hleR : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
            positivity
          linarith
        have hsum_a_le : ∑ i : Fin r, a i ≤ n := by
          have hle : ∑ i : Fin r, a i ≤ ∑ i : Fin r, m₀ i :=
            Finset.sum_le_sum fun i _ ↦ ha_le_m i
          omega
        have ha1_sq_nat : a₁ ^ 2 ≤ a₁ * a₂ := by nlinarith
        have hupperR :
            (G.edgeFinset.card : ℝ) + (a₁ : ℝ) ^ 2 ≤ (turanNumber n r : ℝ) + (n : ℝ) := by
          have h1 : (G.edgeFinset.card : ℝ) + (a₁ : ℝ) * (a₂ : ℝ) ≤
              ((∑ i : Fin r, ∑ j : Fin r, if i < j then m₀ i * m₀ j else 0 : ℕ) : ℝ) +
                ((∑ i : Fin r, a i : ℕ) : ℝ) := by
            exact_mod_cast hedge_upper
          have h2 : ((∑ i : Fin r, ∑ j : Fin r, if i < j then m₀ i * m₀ j else 0 : ℕ) : ℝ) ≤
              (turanNumber (n - 1) r : ℝ) := by exact_mod_cast hblow
          have h3 : ((∑ i : Fin r, a i : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsum_a_le
          have h4 : (a₁ : ℝ) ^ 2 ≤ (a₁ : ℝ) * (a₂ : ℝ) := by exact_mod_cast ha1_sq_nat
          linarith
        have herr_le : ((n : ℝ) / (r : ℝ)) * (1 + 1 / (r : ℝ) ^ 3) ≤ (n : ℝ) := by
          have hcoeff := very_dense_ratio_le r hr
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          calc ((n : ℝ) / (r : ℝ)) * (1 + 1 / (r : ℝ) ^ 3)
              = (n : ℝ) * ((1 : ℝ) / (r : ℝ) * (1 + 1 / (r : ℝ) ^ 3)) := by ring
            _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hcoeff hn0
            _ = (n : ℝ) := mul_one _
        linarith
      intro i'
      by_contra hlt
      have hm_ltR : (m₀ i' : ℝ) < 2 * (a₁ : ℝ) := by exact_mod_cast (by omega : m₀ i' < 2 * a₁)
      have hm_nn : (0 : ℝ) ≤ m₀ i' := Nat.cast_nonneg (m₀ i')
      have ha1_nn : (0 : ℝ) ≤ a₁ := Nat.cast_nonneg a₁
      have hrR : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr
      have hnR : 256 * (r : ℝ) ^ 4 ≤ (n : ℝ) := by
        have h256 : 256 * r ^ 4 ≤ n := by simpa using hn
        exact_mod_cast h256
      have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hm_bound : (m₀ i' : ℝ) < (n : ℝ) / (4 * (r : ℝ) ^ 2) := by
        have hsq1 : (m₀ i' : ℝ) ^ 2 < 4 * (a₁ : ℝ) ^ 2 := by nlinarith
        have hsq2 : (m₀ i' : ℝ) ^ 2 < 8 * (n : ℝ) := by linarith
        have hsq3 : 8 * (n : ℝ) * (16 * (r : ℝ) ^ 4) < (n : ℝ) ^ 2 := by
          have : 128 * (r : ℝ) ^ 4 < 256 * (r : ℝ) ^ 4 := by
            have : (0 : ℝ) < (r : ℝ) ^ 4 := by positivity
            linarith
          nlinarith
        have hsq4 : (m₀ i' : ℝ) ^ 2 < ((n : ℝ) / (4 * (r : ℝ) ^ 2)) ^ 2 := by
          rw [div_pow, lt_div_iff₀ (by positivity)]
          have h16 : (4 * (r : ℝ) ^ 2) ^ 2 = 16 * (r : ℝ) ^ 4 := by ring
          rw [h16]
          nlinarith
        nlinarith [div_nonneg (Nat.cast_nonneg n) (by positivity : (0 : ℝ) ≤ 4 * (r : ℝ) ^ 2)]
      obtain ⟨m', hsucc, hsum_m'_eq⟩ :
          ∃ m' : Fin (r - 1) → ℕ,
            (∑ i : Fin r, ∑ j : Fin r, if i < j then m₀ i * m₀ j else 0) ≤
              (∑ p : Fin (r - 1), ∑ q : Fin (r - 1), if p < q then m' p * m' q else 0) +
                m₀ i' * (∑ p : Fin (r - 1), m' p) ∧
            (∑ p : Fin (r - 1), m' p) + m₀ i' = ∑ i : Fin r, m₀ i := by
        let eR : Fin r ≃ Fin ((r - 1) + 1) := finCongr (by omega)
        let i'₁ : Fin ((r - 1) + 1) := eR i'
        let m₀₁ : Fin ((r - 1) + 1) → ℕ := fun i ↦ m₀ (eR.symm i)
        let m' : Fin (r - 1) → ℕ := fun p ↦ m₀₁ (Fin.succAbove i'₁ p)
        refine ⟨m', ?_, ?_⟩
        · have hsum_eq :
              (∑ i : Fin r, ∑ j : Fin r, if i < j then m₀ i * m₀ j else 0) =
                ∑ i : Fin ((r - 1) + 1), ∑ j : Fin ((r - 1) + 1),
                  if i < j then m₀₁ i * m₀₁ j else 0 := by
            refine Fintype.sum_equiv eR _ _ fun i ↦ ?_
            refine Fintype.sum_equiv eR _ _ fun j ↦ ?_
            have hlt : i < j ↔ eR i < eR j := Iff.rfl
            simp [m₀₁, hlt]
          rw [hsum_eq]
          have h1 := sum_pair_lt_succAbove m₀₁ i'₁
          simpa [m₀₁, i'₁, m'] using h1
        · have hsu := Fin.sum_univ_succAbove m₀₁ i'₁
          have htot : (∑ i : Fin ((r - 1) + 1), m₀₁ i) = ∑ i : Fin r, m₀ i :=
            Fintype.sum_equiv eR.symm _ _ (fun _ ↦ rfl)
          rw [htot] at hsu
          have hi'eq : m₀₁ i'₁ = m₀ i' := by simp [m₀₁, i'₁]
          rw [hi'eq] at hsu
          dsimp [m']
          omega
      have hsum_m'_le : ∑ p : Fin (r - 1), m' p ≤ n := by omega
      have hm'_turan :
          ((∑ p : Fin (r - 1), ∑ q : Fin (r - 1), if p < q then m' p * m' q else 0 : ℕ) : ℝ) ≤
            ((r : ℝ) - 2) / ((r : ℝ) - 1) * (n : ℝ) ^ 2 / 2 := by
        have h1 :
            (∑ p : Fin (r - 1), ∑ q : Fin (r - 1), if p < q then m' p * m' q else 0) ≤
              turanNumber (∑ p : Fin (r - 1), m' p) (r - 1) := by
          rw [sum_pair_lt_eq_card_edgeFinset_blowup_top m']
          exact SimpleGraph.card_edgeFinset_blowup_top_le_turanNumber m'
        have h2 :
            (turanNumber (∑ p : Fin (r - 1), m' p) (r - 1) : ℝ) ≤
              (turanNumber n (r - 1) : ℝ) := by
          have hr1_pos : 0 < r - 1 := by omega
          have hm := SimpleGraph.turanNumber_mono_add_real hr1_pos hsum_m'_le
          have hr2R : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr hr1_pos
          have hsub_nn : (0 : ℝ) ≤ (n : ℝ) - ((∑ p : Fin (r - 1), m' p : ℕ) : ℝ) := by
            have hleR : ((∑ p : Fin (r - 1), m' p : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hsum_m'_le
            linarith
          have hprod_nn : 0 ≤ (((r - 1 : ℕ) : ℝ) - 1) / ((r - 1 : ℕ) : ℝ) *
              ((∑ p : Fin (r - 1), m' p : ℕ) : ℝ) *
              ((n : ℝ) - ((∑ p : Fin (r - 1), m' p : ℕ) : ℝ)) :=
            mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by positivity)) (Nat.cast_nonneg _))
              hsub_nn
          linarith
        have h3 := turanNumber_pred_le_real n r hr
        have h1R :
            ((∑ p : Fin (r - 1), ∑ q : Fin (r - 1), if p < q then m' p * m' q else 0 : ℕ) : ℝ) ≤
              (turanNumber (∑ p : Fin (r - 1), m' p) (r - 1) : ℝ) := Nat.cast_le.mpr h1
        linarith
      have hsum_a_le : ∑ i : Fin r, a i ≤ n := by
        have hle : ∑ i : Fin r, a i ≤ ∑ i : Fin r, m₀ i :=
          Finset.sum_le_sum fun i _ ↦ ha_le_m i
        omega
      have hG_upper_i' :
          (G.edgeFinset.card : ℝ) ≤
            ((r : ℝ) - 2) / ((r : ℝ) - 1) * (n : ℝ) ^ 2 / 2 +
              (m₀ i' : ℝ) * (n : ℝ) + (n : ℝ) := by
        have h1 : (G.edgeFinset.card : ℝ) ≤
            ((∑ i : Fin r, ∑ j : Fin r, if i < j then m₀ i * m₀ j else 0 : ℕ) : ℝ) +
              ((∑ i : Fin r, a i : ℕ) : ℝ) := by
          have ha12_nn : (0 : ℝ) ≤ (a₁ : ℝ) * (a₂ : ℝ) := by positivity
          have huR :
              (G.edgeFinset.card : ℝ) + (a₁ : ℝ) * (a₂ : ℝ) ≤
                ((∑ i : Fin r, ∑ j : Fin r, if i < j then m₀ i * m₀ j else 0 : ℕ) : ℝ) +
                  ((∑ i : Fin r, a i : ℕ) : ℝ) := by exact_mod_cast hedge_upper
          linarith
        have h2 :
            ((∑ i : Fin r, ∑ j : Fin r, if i < j then m₀ i * m₀ j else 0 : ℕ) : ℝ) ≤
              ((∑ p : Fin (r - 1), ∑ q : Fin (r - 1), if p < q then m' p * m' q else 0 : ℕ) : ℝ) +
                (m₀ i' : ℝ) * ((∑ p : Fin (r - 1), m' p : ℕ) : ℝ) := by exact_mod_cast hsucc
        have h3 : (m₀ i' : ℝ) * ((∑ p : Fin (r - 1), m' p : ℕ) : ℝ) ≤ (m₀ i' : ℝ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsum_m'_le) hm_nn
        have h4 : ((∑ i : Fin r, a i : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hsum_a_le
        linarith only [h1, h2, h3, h4, hm'_turan]
      have hturan_sub := SimpleGraph.turanNumber_ge_sub_self n r hr_pos
      have hgap :
          (1 - 1 / (r : ℝ)) * (n : ℝ) ^ 2 / 2 -
            ((r : ℝ) - 2) / ((r : ℝ) - 1) * (n : ℝ) ^ 2 / 2 =
            (n : ℝ) ^ 2 / (2 * (r : ℝ) * ((r : ℝ) - 1)) := by
        have hr0 : (r : ℝ) ≠ 0 := by linarith only [hrR]
        have hr1 : (r : ℝ) - 1 ≠ 0 := by linarith only [hrR]
        apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (two_ne_zero' ℝ) hr0) hr1)
        have hA : ((1 - 1 / (r : ℝ)) * (n : ℝ) ^ 2 / 2) * (2 * (r : ℝ) * ((r : ℝ) - 1)) =
            ((r : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2 := by
          have : 1 - 1 / (r : ℝ) = ((r : ℝ) - 1) / (r : ℝ) := by rw [sub_div, div_self hr0]
          rw [this]
          have hmul : (((r : ℝ) - 1) / (r : ℝ)) * (2 * (r : ℝ) * ((r : ℝ) - 1)) =
              2 * ((r : ℝ) - 1) ^ 2 := by
            calc (((r : ℝ) - 1) / (r : ℝ)) * (2 * (r : ℝ) * ((r : ℝ) - 1))
                = (((r : ℝ) - 1) / (r : ℝ) * (r : ℝ)) * (2 * ((r : ℝ) - 1)) := by ring
              _ = ((r : ℝ) - 1) * (2 * ((r : ℝ) - 1)) := by rw [div_mul_cancel₀ _ hr0]
              _ = 2 * ((r : ℝ) - 1) ^ 2 := by ring
          calc (((r : ℝ) - 1) / (r : ℝ)) * (n : ℝ) ^ 2 / 2 * (2 * (r : ℝ) * ((r : ℝ) - 1))
              = ((((r : ℝ) - 1) / (r : ℝ)) * (2 * (r : ℝ) * ((r : ℝ) - 1))) * (n : ℝ) ^ 2 / 2 := by
                  ring
            _ = (2 * ((r : ℝ) - 1) ^ 2) * (n : ℝ) ^ 2 / 2 := by rw [hmul]
            _ = ((r : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2 := by ring
        have hB : (((r : ℝ) - 2) / ((r : ℝ) - 1) * (n : ℝ) ^ 2 / 2) *
            (2 * (r : ℝ) * ((r : ℝ) - 1)) = (r : ℝ) * ((r : ℝ) - 2) * (n : ℝ) ^ 2 := by
          have hmul : (((r : ℝ) - 2) / ((r : ℝ) - 1)) * (2 * (r : ℝ) * ((r : ℝ) - 1)) =
              2 * (r : ℝ) * ((r : ℝ) - 2) := by
            calc (((r : ℝ) - 2) / ((r : ℝ) - 1)) * (2 * (r : ℝ) * ((r : ℝ) - 1))
                = (((r : ℝ) - 2) / ((r : ℝ) - 1) * ((r : ℝ) - 1)) * (2 * (r : ℝ)) := by ring
              _ = ((r : ℝ) - 2) * (2 * (r : ℝ)) := by rw [div_mul_cancel₀ _ hr1]
              _ = 2 * (r : ℝ) * ((r : ℝ) - 2) := by ring
          calc (((r : ℝ) - 2) / ((r : ℝ) - 1) * (n : ℝ) ^ 2 / 2) * (2 * (r : ℝ) * ((r : ℝ) - 1))
              = ((((r : ℝ) - 2) / ((r : ℝ) - 1)) * (2 * (r : ℝ) * ((r : ℝ) - 1))) *
                  (n : ℝ) ^ 2 / 2 := by ring
            _ = (2 * (r : ℝ) * ((r : ℝ) - 2)) * (n : ℝ) ^ 2 / 2 := by rw [hmul]
            _ = (r : ℝ) * ((r : ℝ) - 2) * (n : ℝ) ^ 2 := by ring
        have hC : ((n : ℝ) ^ 2 / (2 * (r : ℝ) * ((r : ℝ) - 1))) * (2 * (r : ℝ) * ((r : ℝ) - 1)) =
            (n : ℝ) ^ 2 :=
          div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero (two_ne_zero' ℝ) hr0) hr1)
        rw [sub_mul, hA, hB, hC]
        ring
      have hgap_ge :
          (n : ℝ) ^ 2 / (2 * (r : ℝ) ^ 2) ≤
            (n : ℝ) ^ 2 / (2 * (r : ℝ) * ((r : ℝ) - 1)) := by
        have hpos1 : (0 : ℝ) < 2 * (r : ℝ) * ((r : ℝ) - 1) := by
          have : 0 < (r : ℝ) - 1 := by linarith only [hrR]
          have : 0 < (r : ℝ) := by linarith only [hrR]
          positivity
        have hle_den : 2 * (r : ℝ) * ((r : ℝ) - 1) ≤ 2 * (r : ℝ) ^ 2 := by
          have hr_nn : (0 : ℝ) ≤ r := by linarith only [hrR]
          nlinarith only [hr_nn]
        exact div_le_div_of_nonneg_left (sq_nonneg (n : ℝ)) hpos1 hle_den
      have hm_n_lt : (m₀ i' : ℝ) * (n : ℝ) < (n : ℝ) ^ 2 / (4 * (r : ℝ) ^ 2) := by
        calc (m₀ i' : ℝ) * (n : ℝ)
            < ((n : ℝ) / (4 * (r : ℝ) ^ 2)) * (n : ℝ) := mul_lt_mul_of_pos_right hm_bound hn_posR
          _ = (n : ℝ) ^ 2 / (4 * (r : ℝ) ^ 2) := by ring
      have herr_tail :
          2 * (n : ℝ) + ((n : ℝ) / (r : ℝ)) * (1 + 1 / (r : ℝ) ^ 3) ≤
            (n : ℝ) ^ 2 / (8 * (r : ℝ) ^ 2) := by
        have herr1 : ((n : ℝ) / (r : ℝ)) * (1 + 1 / (r : ℝ) ^ 3) ≤ (n : ℝ) := by
          have hcoeff := very_dense_ratio_le r hr
          calc ((n : ℝ) / (r : ℝ)) * (1 + 1 / (r : ℝ) ^ 3)
              = (n : ℝ) * ((1 : ℝ) / (r : ℝ) * (1 + 1 / (r : ℝ) ^ 3)) := by ring
            _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hcoeff hn_posR.le
            _ = (n : ℝ) := mul_one _
        have h3n : 3 * (n : ℝ) ≤ (n : ℝ) ^ 2 / (8 * (r : ℝ) ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          have hr2_ge : (4 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith only [hrR]
          have h24 : 24 * (r : ℝ) ^ 2 ≤ 256 * (r : ℝ) ^ 4 := by nlinarith only [hr2_ge]
          nlinarith only [hnR, hn_posR, h24]
        linarith only [herr1, h3n]
      have h8pos : (0 : ℝ) < (n : ℝ) ^ 2 / (8 * (r : ℝ) ^ 2) := by positivity
      have h2eq : (n : ℝ) ^ 2 / (2 * (r : ℝ) ^ 2) = 4 * ((n : ℝ) ^ 2 / (8 * (r : ℝ) ^ 2)) := by
        ring
      have h4eq : (n : ℝ) ^ 2 / (4 * (r : ℝ) ^ 2) = 2 * ((n : ℝ) ^ 2 / (8 * (r : ℝ) ^ 2)) := by
        ring
      linarith only [hedge, hG_upper_i', hturan_sub, hgap, hgap_ge, hm_n_lt, herr_tail, h8pos,
        h2eq, h4eq]
    let m : Fin r → ℕ := fun i ↦ if i.1 < 2 then m₀ i - a₁ else m₀ i
    have hm_cpr : IsCPR 1 a₁ m := by
      refine ⟨ha0_pos, fun i ↦ ?_⟩
      have h2a := hm_ge_2a1 i
      dsimp [m]
      split_ifs <;> omega
    have hN : 1 + 2 * a₁ + ∑ i : Fin r, m i = n := by
      rw [sum_fin_split_two hr m]
      have hm0 : m ⟨0, h01⟩ = m₀ ⟨0, h01⟩ - a₁ := by simp [m]
      have hm1 : m ⟨1, h11⟩ = m₀ ⟨1, h11⟩ - a₁ := by simp [m]
      have htail :
          (∑ i : Fin r, if 2 ≤ i.1 then m i else 0) =
            ∑ i : Fin r, if 2 ≤ i.1 then m₀ i else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [m]
        split_ifs <;> omega
      have hm0_ge := hm_ge_2a1 ⟨0, h01⟩
      have hm1_ge := hm_ge_2a1 ⟨1, h11⟩
      have hsum_m_split := hsum_m
      rw [sum_fin_split_two hr m₀] at hsum_m_split
      omega
    let GStar := cprGraphOnFin hr 1 a₁ m hN
    refine ⟨GStar, inferInstance, isCPRGraph_cprGraphOnFin hr hm_cpr hN, ?_, ?_⟩
    · rw [card_edgeFinset_cprGraphOnFin hr 1 a₁ m hN]
      have hstd := card_edgeFinset_cprGraph_eq_std hr 1 a₁ m
      dsimp only at hstd
      let T : Fin r → ℕ := fun i ↦
        if i.1 = 0 then a₁ + m i else if i.1 = 1 then 1 + a₁ + m i else m i
      have hm0_ge := hm_ge_2a1 ⟨0, h01⟩
      have hm1_ge := hm_ge_2a1 ⟨1, h11⟩
      have hT0 : T ⟨0, h01⟩ = m₀ ⟨0, h01⟩ := by
        simp [T, m]; omega
      have hT1 : T ⟨1, h11⟩ = m₀ ⟨1, h11⟩ + 1 := by
        simp [T, m]; omega
      have hTtail : ∀ i : Fin r, 2 ≤ i.1 → T i = m₀ i := fun i hi ↦ by
        dsimp [T, m]
        split_ifs <;> omega
      have hsumT_eq :
          (∑ i : Fin r, ∑ j : Fin r, if i < j then T i * T j else 0) =
            (∑ i : Fin r, ∑ j : Fin r, if i < j then m₀ i * m₀ j else 0) +
              m₀ ⟨0, h01⟩ + (∑ j : Fin r, if 2 ≤ j.1 then m₀ j else 0) := by
        rw [sum_pair_lt_split_two hr T, sum_pair_lt_split_two hr m₀]
        have htailT :
            (∑ j : Fin r, if 2 ≤ j.1 then T j else 0) =
              ∑ j : Fin r, if 2 ≤ j.1 then m₀ j else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with hj
          · exact hTtail j hj
          · rfl
        have hpairsT :
            (∑ i : Fin r, ∑ j : Fin r, if 2 ≤ i.1 ∧ i < j then T i * T j else 0) =
              ∑ i : Fin r, ∑ j : Fin r, if 2 ≤ i.1 ∧ i < j then m₀ i * m₀ j else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with hij
          · rw [hTtail i hij.1, hTtail j (lt_of_le_of_lt hij.1 hij.2).le]
          · rfl
        rw [hT0, hT1, htailT, hpairsT]
        ring
      have hGStar_eq :
          (cprGraph r 1 a₁ m).edgeFinset.card + a₁ ^ 2 =
            (∑ i : Fin r, ∑ j : Fin r, if i < j then m₀ i * m₀ j else 0) +
              (∑ j : Fin r, if 2 ≤ j.1 then m₀ j else 0) + 2 * a₁ := by
        have hm0' : m ⟨0, h01⟩ = m₀ ⟨0, h01⟩ - a₁ := by simp [m]
        change (cprGraph r 1 a₁ m).edgeFinset.card + a₁ ^ 2 + 1 * m ⟨0, h01⟩ =
          (∑ i : Fin r, ∑ j : Fin r, if i < j then T i * T j else 0) + 1 * a₁ at hstd
        rw [hsumT_eq, hm0'] at hstd
        omega
      have ha_tail_le :
          (∑ j : Fin r, if 2 ≤ j.1 then a j else 0) ≤
            ∑ j : Fin r, if 2 ≤ j.1 then m₀ j else 0 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs
        · exact ha_le_m j
        · exact le_rfl
      have ha_sum_split :
          ∑ i : Fin r, a i = a₁ + a₂ + ∑ j : Fin r, if 2 ≤ j.1 then a j else 0 :=
        sum_fin_split_two hr a
      have hprod_ineq : a₁ ^ 2 + a₂ ≤ a₁ * a₂ + a₁ :=
        prod_le_mul_add_of_le ha0_pos ha12
      omega
    · rw [partiteDist_cprGraphOnFin hr hm_cpr hN, one_mul]
      exact hdist_le

end Papers.arxiv_2004_10685
