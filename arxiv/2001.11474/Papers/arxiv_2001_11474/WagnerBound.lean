module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Łuczak, Joanna Polcyn, Christian
   Reiher, "On the Ramsey–Turán density of triangles", arXiv:2001.11474v2,
   https://arxiv.org/abs/2001.11474, DOI: https://doi.org/10.1007/s00493-021-4340-0. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RamseyTuran.QuadraticBound
import PaperLib.Combinatorics.RamseyTuran.Extremal
import Mathlib.Tactic.FinCases
import Papers.arxiv_2001_11474.ThreeSets

/-!
# Blow-Ups of Wagner Graphs and the Ramsey–Turán Density on `[3 / 8, 2 / 5]`

Formalization of Theorem 1.2, Figure 1.2, and Theorem 3.9 (including Eqs. (3.6) and (3.7)) in
Subsection 3.2 ("Blow-ups of Wagner graphs") of Tomasz Łuczak, Joanna Polcyn, and Christian Reiher,
*On the Ramsey–Turán density of triangles* (`arXiv:2001.11474v2`, `main.tex`, lines 475–543 and
1626–1697).

Combining the three-independent-set edge bounds of `Papers.arxiv_2001_11474.ThreeSets` with
double-symmetrised extremal core existence and strong vertex-pair deletion induction on `n`, this
module proves the unconditional global Wagner bound `ex_3(n, s) ≤ g_3(n, s) = 3n^2 - 15ns + 20s^2`,
deduces exact equality on `[3n / 8, 2n / 5]` and the quadratic Ramsey–Turán density formula
`f_3(α) = 6 - 30α + 40α^2` on `[3 / 8, 2 / 5]`, verifies `andrasfaiExtremalBound` across
`(3 / 8) * n ≤ s` and `andrasfaiDensity` across `[3 / 8, 1]`, and constructs explicit extremal
blow-ups of the `8`-vertex cubic Wagner graph `Γ_3` (`andrasfaiGraph 3`) with three fibers of size
`2n - 5s` and five fibers of size `3s - n`.

## Main declarations

* `Papers.arxiv_2001_11474.ramseyTuranNumber_three_le_andrasfaiQuad_three`,
  `Papers.arxiv_2001_11474.ramseyTuranNumber_three_le_wagner`: Theorem 3.9 and Eq. (3.6),
  global upper bound `ex_3(n, s) ≤ g_3(n, s) = 3n^2 - 15ns + 20s^2`.
* `Papers.arxiv_2001_11474.ramseyTuranNumber_three_eq_andrasfaiQuad_three`,
  `Papers.arxiv_2001_11474.ramseyTuranNumber_three_eq_of_mem_wagner`: Theorem 1.2 part 1
  and Theorem 3.9 equality case on `[3n / 8, 2n / 5]`.
* `Papers.arxiv_2001_11474.ramseyTuranDensity_three_eq_of_mem_wagner`: Theorem 1.2 part 2,
  `f_3(α) = 6 - 30α + 40α^2` for all `α ∈ [3 / 8, 2 / 5]`.
* `Papers.arxiv_2001_11474.ramseyTuranNumber_three_eq_andrasfaiExtremalBound_of_three_eighths_le`,
  `Papers.arxiv_2001_11474.ramseyTuranDensity_three_eq_andrasfaiDensity_of_three_eighths_le`:
  unconditional verification of `andrasfaiExtremalBound` on `(3 / 8) * n ≤ s` and `andrasfaiDensity`
  on `[3 / 8, 1]`.
* `Papers.arxiv_2001_11474.exists_isBlowup_andrasfaiGraph_three_isRamseyTuranExtremal`: Figure 1.2,
  explicit extremal Wagner blow-up in `ℰ_3(n, s)` with three fibers of size `2n - 5s` and five
  fibers of size `3s - n` for every `s ∈ [3n / 8, 2n / 5]`.
* `Papers.arxiv_2001_11474.ramseyTuranNumber_three_eight_three`,
  `Papers.arxiv_2001_11474.ramseyTuranNumber_three_thirteen_five`: concrete finite evaluations
  `ex_3(8, 3) = 12` and `ex_3(13, 5) = 32`.

## Source correspondence

* Theorem 1.2 (`main.tex` lines 475–490) —
  `Papers.arxiv_2001_11474.ramseyTuranNumber_three_eq_of_mem_wagner`,
  `Papers.arxiv_2001_11474.ramseyTuranDensity_three_eq_of_mem_wagner`.
* Figure 1.2 (`main.tex` lines 498–543) —
  `Papers.arxiv_2001_11474.exists_isBlowup_andrasfaiGraph_three_isRamseyTuranExtremal`.
* Theorem 3.9 & Eqs. (3.6)–(3.7) (`main.tex` lines 1626–1697) —
  `Papers.arxiv_2001_11474.ramseyTuranNumber_three_le_andrasfaiQuad_three`,
  `Papers.arxiv_2001_11474.ramseyTuranNumber_three_le_wagner`,
  `Papers.arxiv_2001_11474.ramseyTuranNumber_three_eq_andrasfaiQuad_three`.
-/

@[expose] public section

namespace Papers.arxiv_2001_11474

open Filter Finset SimpleGraph PaperLib.SimpleGraph

/-! ### 1. The Wagner Bound and Ramsey–Turán Theorem on `[3 / 8, 2 / 5]` -/

section WagnerMainTheorem

/-- Global Wagner quadratic upper bound: for all natural numbers `n` and `s`,
`(ramseyTuranNumber 3 n s : ℤ) ≤ andrasfaiQuad 3 n s`. -/
theorem ramseyTuranNumber_three_le_andrasfaiQuad_three (n s : ℕ) :
    (ramseyTuranNumber 3 n s : ℤ) ≤ andrasfaiQuad 3 n s := by
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases hstrict : 3 * n < 8 * s ∧ 5 * s < 2 * n
    · rcases hstrict with ⟨hlo, hhi⟩
      have hn13 : 13 ≤ n := by omega
      have hs5 : 5 ≤ s := by omega
      have hcard_3s : Fintype.card (Fin n) ≤ 3 * s := by rw [Fintype.card_fin]; omega
      have hcard_2s : 2 * s ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
      have hcard_lt : Fintype.card (Fin n) < 3 * s ∨ Fintype.card (Fin n) = 0 :=
        Or.inl (by rw [Fintype.card_fin]; omega)
      obtain ⟨G, _, A, B, A', B', hG_ext, hAB, hA_ind, hB_ind, hA_card, hB_card,
          hA'B, hB'A, hA'_card, hB'_card, hK_A, hK_B⟩ :=
        exists_isRamseyTuranExtremal_three_symmetrized_of_lt_three_mul hcard_3s hcard_2s hcard_lt
      classical
      obtain ⟨hcf, _, hedges⟩ := isRamseyTuranExtremal_iff.mp hG_ext
      have hind : G.indepNum = s := hG_ext.indepNum_eq hcard_2s
      rw [Fintype.card_fin] at hedges hA'_card hB'_card
      have hA'_ne : A'.Nonempty := Finset.card_pos.mp (by omega)
      have hB'_ne : B'.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, haA'⟩ := hA'_ne
      obtain ⟨b, hbB'⟩ := hB'_ne
      have hab_ne : a ≠ b := fun h ↦ Finset.disjoint_left.mp hAB (hB'A hbB') (h ▸ hA'B haA')
      have hab_adj : G.Adj a b := hK_A a haA' b (hB'A hbB')
      let P : Finset (Fin n) := {a, b}
      let U : Finset (Fin n) := Pᶜ
      let G' : SimpleGraph ↥(U : Set (Fin n)) := G.induce (U : Set (Fin n))
      have hN_a : G.neighborFinset a = A :=
        neighborFinset_eq_of_forall_adj_of_indepNum_le hcf hind.le hA_card (hK_A a haA')
      have hN_b : G.neighborFinset b = B :=
        neighborFinset_eq_of_forall_adj_of_indepNum_le hcf hind.le hB_card (hK_B b hbB')
      have hG'_ind_le : G'.indepNum ≤ s := by
        obtain ⟨J₀, hJ₀, hJ₀_card⟩ := G'.exists_isNIndepSet_indepNum
        rw [← hJ₀_card, ← hind]
        let J : Finset (Fin n) := J₀.map (Function.Embedding.subtype _)
        have hJ_G : G.IsIndepSet (J : Set (Fin n)) := by
          intro x hx y hy hne hadj
          obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
          exact hJ₀ hu hv (Subtype.ext_iff.not.mpr hne) hadj
        exact (Finset.card_map _).symm.trans_le hJ_G.card_le_indepNum
      rcases eq_or_lt_of_le hG'_ind_le with hG'_eq | hG'_lt
      · -- Case 1: `α(G') = s`; lift an `s`-set `C` in `G'`, which meets both `A` and `B`.
        obtain ⟨C₀, hC₀_ind, hC₀_card⟩ := G'.exists_isNIndepSet_indepNum
        let C : Finset (Fin n) := C₀.map (Function.Embedding.subtype _)
        have hC_card : C.card = s := (Finset.card_map _).trans (hC₀_card.trans hG'_eq)
        have hC_ind : G.IsIndepSet (C : Set (Fin n)) := by
          intro x hx y hy hne hadj
          obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
          exact hC₀_ind hu hv (Subtype.ext_iff.not.mpr hne) hadj
        have haC : a ∉ C := by
          rintro haC
          obtain ⟨u, _, hu_eq⟩ := Finset.mem_map.mp haC
          have hu_val : u.1 = a := hu_eq
          exact (Finset.mem_compl.mp u.2) (hu_val ▸ Finset.mem_insert_self a {b})
        have hbC : b ∉ C := by
          rintro hbC
          obtain ⟨u, _, hu_eq⟩ := Finset.mem_map.mp hbC
          have hu_val : u.1 = b := hu_eq
          exact (Finset.mem_compl.mp u.2)
            (hu_val ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        have hCA_ne : ((A : Set (Fin n)) ∩ (C : Set (Fin n))).Nonempty := by
          by_contra hnot
          rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hnot
          have hCa_ind : G.IsIndepSet (((insert a C : Finset (Fin n)) : Set (Fin n))) := by
            intro x hx y hy hne hadj
            rw [Finset.coe_insert, Set.mem_insert_iff] at hx hy
            rcases hx with hxa | hxC
            · rcases hy with hya | hyC
              · exact (hne (hxa.trans hya.symm)).elim
              · rw [hxa] at hadj
                exact Set.disjoint_right.mp hnot hyC (hN_a ▸ (G.mem_neighborFinset a y).mpr hadj)
            · rcases hy with hya | hyC
              · rw [hya] at hadj
                exact Set.disjoint_right.mp hnot hxC
                  (hN_a ▸ (G.mem_neighborFinset a x).mpr (G.adj_symm hadj))
              · exact hC_ind hxC hyC hne hadj
          have hle := hCa_ind.card_le_indepNum
          rw [Finset.card_insert_of_notMem haC, hC_card, hind] at hle
          omega
        have hCB_ne : ((B : Set (Fin n)) ∩ (C : Set (Fin n))).Nonempty := by
          by_contra hnot
          rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hnot
          have hCb_ind : G.IsIndepSet (((insert b C : Finset (Fin n)) : Set (Fin n))) := by
            intro x hx y hy hne hadj
            rw [Finset.coe_insert, Set.mem_insert_iff] at hx hy
            rcases hx with hxb | hxC
            · rcases hy with hyb | hyC
              · exact (hne (hxb.trans hyb.symm)).elim
              · rw [hxb] at hadj
                exact Set.disjoint_right.mp hnot hyC (hN_b ▸ (G.mem_neighborFinset b y).mpr hadj)
            · rcases hy with hyb | hyC
              · rw [hyb] at hadj
                exact Set.disjoint_right.mp hnot hxC
                  (hN_b ▸ (G.mem_neighborFinset b x).mpr (G.adj_symm hadj))
              · exact hC_ind hxC hyC hne hadj
          have hle := hCb_ind.card_le_indepNum
          rw [Finset.card_insert_of_notMem hbC, hC_card, hind] at hle
          omega
        have hbound := card_edgeFinset_le_wagner_of_inter_three_indepSets hcf hind hAB
          hA_ind hB_ind hC_ind hA_card hB_card hC_card hA'B hB'A
          (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
          hK_A hK_B hCA_ne hCB_ne
        have hedges' : G.edgeFinset.card = ramseyTuranNumber 3 n s := by convert hedges
        rw [Fintype.card_fin, hedges', ← andrasfaiQuad_three] at hbound
        exact hbound
      · -- Case 2: `α(G') ≤ s - 1`; apply the induction hypothesis at `(n - 2, s - 1)`.
        have hG'_cf : G'.CliqueFree 3 := cliqueFree_comap Subtype.val hcf
        have hG'_ind_s1 : G'.indepNum ≤ s - 1 := by omega
        have hU_card : Fintype.card ↥(U : Set (Fin n)) = n - 2 := by
          change Fintype.card ↥U = n - 2
          rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, Finset.card_pair hab_ne]
        have hG'_rt : G'.edgeFinset.card ≤ ramseyTuranNumber 3 (n - 2) (s - 1) := by
          rw [← hU_card]
          exact card_edgeFinset_le_ramseyTuranNumber hG'_cf hG'_ind_s1
        have hind_P : (G.induce (P : Set (Fin n))).edgeFinset.card = 1 := by
          have haP : a ∈ (P : Set (Fin n)) := Finset.mem_insert_self a {b}
          have hbP : b ∈ (P : Set (Fin n)) :=
            Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          have heq : (G.induce (P : Set (Fin n))).edgeFinset = {s(⟨a, haP⟩, ⟨b, hbP⟩)} := by
            ext e
            induction e using Sym2.ind with | _ x y =>
              simp only [mem_edgeFinset, mem_edgeSet, induce_adj, Finset.mem_singleton,
                Sym2.eq_iff, Subtype.ext_iff]
              refine ⟨fun hxy ↦ ?_, ?_⟩
              · rcases Finset.mem_insert.mp x.2 with hx | hx <;>
                rcases Finset.mem_insert.mp y.2 with hy | hy
                · exact False.elim (hxy.ne (hx.trans hy.symm))
                · exact Or.inl ⟨hx, Finset.mem_singleton.mp hy⟩
                · exact Or.inr ⟨Finset.mem_singleton.mp hx, hy⟩
                · exact False.elim (hxy.ne ((Finset.mem_singleton.mp hx).trans
                    (Finset.mem_singleton.mp hy).symm))
              · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
                · rw [hx, hy]; exact hab_adj
                · rw [hx, hy]; exact G.adj_symm hab_adj
          rw [heq, Finset.card_singleton]
        have hdeg_a : G.degree a = s := by
          rw [← G.card_neighborFinset_eq_degree, hN_a, hA_card]
        have hdeg_b : G.degree b = s := by
          rw [← G.card_neighborFinset_eq_degree, hN_b, hB_card]
        have hid := card_edgeFinset_induce_compl_add_sum_degree G P
        rw [hind_P, Finset.sum_pair hab_ne, hdeg_a, hdeg_b] at hid
        have hedges' : G.edgeFinset.card = ramseyTuranNumber 3 n s := by convert hedges
        have hG'_card_eq : G'.edgeFinset.card =
            (G.induce ((Pᶜ : Finset (Fin n)) : Set (Fin n))).edgeFinset.card := by convert rfl
        have hih := ih (n - 2) (by omega) (s - 1)
        rw [andrasfaiQuad_three] at hih ⊢
        push_cast [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ s)] at hih
        have hG'_Z : (G'.edgeFinset.card : ℤ) ≤
            (ramseyTuranNumber 3 (n - 2) (s - 1) : ℤ) := Int.ofNat_le.mpr hG'_rt
        have hidZ : (G'.edgeFinset.card : ℤ) + 2 * (s : ℤ) =
            (ramseyTuranNumber 3 n s : ℤ) + 1 := by omega
        linarith
    · have hnot_Ioo : (s : ℝ) ∉ Set.Ioo ((3 : ℝ) / (3 * 3 - 1 : ℝ) * n)
          (((3 : ℝ) - 1) / (3 * 3 - 4 : ℝ) * n) := by
        rintro ⟨hlo, hhi⟩
        have h1 : 3 * n < 8 * s := by
          exact_mod_cast (by push_cast; linarith : (3 * n : ℝ) < (8 * s : ℕ))
        have h2 : 5 * s < 2 * n := by
          exact_mod_cast (by push_cast; linarith : (5 * s : ℝ) < (2 * n : ℕ))
        exact hstrict ⟨h1, h2⟩
      exact ramseyTuranNumber_three_le_andrasfaiQuad_of_notMem_Ioo (k := 3) (by omega) hnot_Ioo

/-- Explicit polynomial form of the global Wagner upper bound: for all natural numbers `n` and `s`,
`(ramseyTuranNumber 3 n s : ℤ) ≤ 3 * n^2 - 15 * n * s + 20 * s^2`. -/
theorem ramseyTuranNumber_three_le_wagner (n s : ℕ) :
    (ramseyTuranNumber 3 n s : ℤ) ≤ 3 * (n : ℤ) ^ 2 - 15 * n * s + 20 * (s : ℤ) ^ 2 := by
  rw [← andrasfaiQuad_three]
  exact ramseyTuranNumber_three_le_andrasfaiQuad_three n s

/-- Exact `andrasfaiQuad 3` formula for `ramseyTuranNumber 3 n s` across `3 * n ≤ 8 * s` and
`5 * s ≤ 2 * n`. -/
theorem ramseyTuranNumber_three_eq_andrasfaiQuad_three {n s : ℕ}
    (hlo : 3 * n ≤ 8 * s) (hhi : 5 * s ≤ 2 * n) :
    (ramseyTuranNumber 3 n s : ℤ) = andrasfaiQuad 3 n s := by
  have hlo_R : (3 : ℝ) / (3 * 3 - 1 : ℝ) * n ≤ s := by
    have hZ : 3 * (n : ℝ) ≤ 8 * s := mod_cast hlo
    linarith
  have hhi_R : (s : ℝ) ≤ ((3 : ℝ) - 1) / (3 * 3 - 4 : ℝ) * n := by
    have hZ : 5 * (s : ℝ) ≤ 2 * n := mod_cast hhi
    linarith
  exact le_antisymm (ramseyTuranNumber_three_le_andrasfaiQuad_three n s)
    (andrasfaiQuad_le_ramseyTuranNumber_three (by omega) hlo_R hhi_R)

/-- Exact finite Ramsey–Turán number on the Wagner regime `[3n / 8, 2n / 5]`: for all natural
numbers `n` and `s` satisfying `(3 / 8) * n ≤ s ≤ (2 / 5) * n`,
`(ramseyTuranNumber 3 n s : ℤ) = 3 * n^2 - 15 * n * s + 20 * s^2`. -/
theorem ramseyTuranNumber_three_eq_of_mem_wagner {n s : ℕ}
    (hlo : (3 / 8 : ℝ) * n ≤ s) (hhi : (s : ℝ) ≤ (2 / 5 : ℝ) * n) :
    (ramseyTuranNumber 3 n s : ℤ) = 3 * (n : ℤ) ^ 2 - 15 * n * s + 20 * (s : ℤ) ^ 2 := by
  have hlo' : 3 * n ≤ 8 * s := by exact_mod_cast (by linarith : 3 * (n : ℝ) ≤ 8 * s)
  have hhi' : 5 * s ≤ 2 * n := by exact_mod_cast (by linarith : 5 * (s : ℝ) ≤ 2 * n)
  rw [ramseyTuranNumber_three_eq_andrasfaiQuad_three hlo' hhi', andrasfaiQuad_three]

/-- Exact quadratic Ramsey–Turán density on `[3 / 8, 2 / 5]`: for every real
`α ∈ [3 / 8, 2 / 5]`, `ramseyTuranDensity 3 α = 6 - 30 * α + 40 * α ^ 2`. -/
theorem ramseyTuranDensity_three_eq_of_mem_wagner {α : ℝ}
    (hα : α ∈ Set.Icc (3 / 8 : ℝ) (2 / 5)) :
    ramseyTuranDensity 3 α = 6 - 30 * α + 40 * α ^ 2 := by
  rcases hα with ⟨hlo, hhi⟩
  have hlo_k3 : (3 : ℝ) / (3 * 3 - 1 : ℝ) ≤ α := by linarith
  have hhi_k3 : α ≤ ((3 : ℝ) - 1) / (3 * 3 - 4 : ℝ) := by linarith
  rw [← andrasfaiDensityPiece_three α]
  exact ramseyTuranDensity_three_eq_andrasfaiDensityPiece_of_le (by omega) hlo_k3 hhi_k3
    (Eventually.of_forall fun n ↦
      mod_cast ramseyTuranNumber_three_le_andrasfaiQuad_three n ⌊α * n⌋₊)

/-- Unconditional verification of `andrasfaiExtremalBound` across the entire regime
`(3 / 8) * n ≤ s`: `(ramseyTuranNumber 3 n s : ℝ) = andrasfaiExtremalBound n s`. -/
theorem ramseyTuranNumber_three_eq_andrasfaiExtremalBound_of_three_eighths_le {n s : ℕ}
    (hlo : (3 / 8 : ℝ) * n ≤ s) :
    (ramseyTuranNumber 3 n s : ℝ) = andrasfaiExtremalBound n s := by
  rcases lt_or_ge (s : ℝ) ((2 / 5 : ℝ) * n) with hlt | hge
  · have hlo_k3 : (3 : ℝ) / (3 * 3 - 1 : ℝ) * n ≤ s := by linarith
    have hhi_k3 : (s : ℝ) < ((3 : ℝ) - 1) / (3 * 3 - 4 : ℝ) * n := by linarith
    rw [andrasfaiExtremalBound_of_mem_Ico (k := 3) (by omega) hlo_k3 hhi_k3]
    have hlo' : 3 * n ≤ 8 * s := by exact_mod_cast (by linarith : 3 * (n : ℝ) ≤ 8 * s)
    have hhi' : 5 * s ≤ 2 * n := by exact_mod_cast (by linarith : 5 * (s : ℝ) ≤ 2 * n)
    exact_mod_cast ramseyTuranNumber_three_eq_andrasfaiQuad_three hlo' hhi'
  · exact ramseyTuranNumber_three_eq_andrasfaiExtremalBound_of_two_fifths_le hge

/-- Unconditional verification of `andrasfaiDensity` across `[3 / 8, 1]`: for every
`α ∈ [3 / 8, 1]`, `ramseyTuranDensity 3 α = andrasfaiDensity α`. -/
theorem ramseyTuranDensity_three_eq_andrasfaiDensity_of_three_eighths_le {α : ℝ}
    (hα : α ∈ Set.Icc (3 / 8 : ℝ) 1) :
    ramseyTuranDensity 3 α = andrasfaiDensity α := by
  rcases hα with ⟨hlo, hhi⟩
  rcases lt_or_ge α (2 / 5) with hlt | hge
  · have hlo_k3 : (3 : ℝ) / (3 * 3 - 1 : ℝ) ≤ α := by linarith
    have hhi_k3 : α < ((3 : ℝ) - 1) / (3 * 3 - 4 : ℝ) := by linarith
    rw [andrasfaiDensity_of_mem_Ico (k := 3) (by omega) hlo_k3 hhi_k3,
      andrasfaiDensityPiece_three, ramseyTuranDensity_three_eq_of_mem_wagner ⟨hlo, hlt.le⟩]
  · exact ramseyTuranDensity_three_eq_andrasfaiDensity_of_two_fifths_le ⟨hge, hhi⟩

end WagnerMainTheorem

/-! ### 2. Explicit Extremal Wagner Blow-Ups and Concrete Evaluations -/

section WagnerBlowupAndWitnesses

/-- Explicit extremal blow-up of the Wagner graph `Γ_3` (`andrasfaiGraph 3`) for every finite
vertex type `V` (`n = Fintype.card V`) and every `s ∈ [3n / 8, 2n / 5]`: replacing the three
vertices `{2, 4, 7}` of `Fin 8` (`{x_3, x_5, x_8}` in 1-indexed cyclic order) by independent sets
of size `2n - 5s` and the remaining five vertices `{0, 1, 3, 5, 6}` by independent sets of size
`3s - n` produces an extremal graph `G ∈ ℰ_3(n, s)` that is a blow-up of `andrasfaiGraph 3`. -/
theorem exists_isBlowup_andrasfaiGraph_three_isRamseyTuranExtremal {V : Type*} [Fintype V] {s : ℕ}
    (hlo : (3 / 8 : ℝ) * Fintype.card V ≤ s) (hhi : (s : ℝ) ≤ (2 / 5 : ℝ) * Fintype.card V) :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj) (f : V → Fin 8),
      IsBlowupOf G (andrasfaiGraph 3) f ∧
      IsBlowup G (andrasfaiGraph 3) ∧
      G.IsRamseyTuranExtremal 3 s ∧
      (∀ i ∈ ({2, 4, 7} : Finset (Fin 8)), (f ⁻¹' {i}).ncard = 2 * Fintype.card V - 5 * s) ∧
      (∀ i ∈ ({0, 1, 3, 5, 6} : Finset (Fin 8)), (f ⁻¹' {i}).ncard = 3 * s - Fintype.card V) := by
  classical
  set n : ℕ := Fintype.card V
  have hlo' : 3 * n ≤ 8 * s := by exact_mod_cast (by linarith : 3 * (n : ℝ) ≤ 8 * s)
  have hhi' : 5 * s ≤ 2 * n := by exact_mod_cast (by linarith : 5 * (s : ℝ) ≤ 2 * n)
  set a : ℕ := 2 * n - 5 * s
  set b : ℕ := 3 * s - n
  let R : Finset (Fin 8) := {2, 4, 7}
  let w : Fin 8 → ℕ := fun i ↦ if i ∈ R then a else b
  let W : Type := Σ i : Fin 8, Fin (w i)
  have hsum_R : (Finset.univ.filter (· ∈ R)).card = 3 := by decide
  have hsum_notR : (Finset.univ.filter (· ∉ R)).card = 5 := by decide
  have hW_card : Fintype.card W = n := by
    have hsum : ∑ i : Fin 8, w i = 3 * a + 5 * b := by
      dsimp [w]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hsum_R, hsum_notR,
        smul_eq_mul, smul_eq_mul]
    simp only [W, Fintype.card_sigma, Fintype.card_fin, hsum]
    omega
  obtain ⟨e⟩ := Fintype.truncEquivOfCardEq (show Fintype.card V = Fintype.card W from hW_card.symm)
  let f : V → Fin 8 := fun v ↦ (e v).1
  let G : SimpleGraph V := (andrasfaiGraph 3).comap f
  let B : SimpleGraph W := (andrasfaiGraph 3).comap Sigma.fst
  let isoGB : G ≃g B := ⟨e, Iff.rfl⟩
  have hcf_G : G.CliqueFree 3 := cliqueFree_comap f (cliqueFree_three_andrasfaiGraph 3)
  have hind_B : B.indepNum ≤ s := by
    refine indepNum_comap_sigma_fst_le (andrasfaiGraph 3) w fun J hJ ↦ ?_
    obtain ⟨x, hx⟩ := exists_subset_andrasfaiInterval_of_isIndepSet (by omega : 1 ≤ 3) hJ
    set I : Finset (Fin 8) := (andrasfaiInterval 3 x).toFinset
    have hsub : J ⊆ I := fun u hu ↦ Set.mem_toFinset.mpr (hx hu)
    have hI_le : ∑ i ∈ I, w i ≤ a + 2 * b := by
      have hmeet : ∃ u₀ ∈ I, u₀ ∈ R := by
        fin_cases x <;>
          [exact ⟨2, by decide, by decide⟩; exact ⟨2, by decide, by decide⟩;
           exact ⟨2, by decide, by decide⟩; exact ⟨4, by decide, by decide⟩;
           exact ⟨4, by decide, by decide⟩; exact ⟨7, by decide, by decide⟩;
           exact ⟨7, by decide, by decide⟩; exact ⟨7, by decide, by decide⟩]
      obtain ⟨u₀, hu₀I, hu₀R⟩ := hmeet
      rw [← Finset.add_sum_erase I w hu₀I]
      have hw0 : w u₀ = a := by simp [w, hu₀R]
      have hle_b : ∀ u ∈ I.erase u₀, w u ≤ b := fun u _ ↦ by dsimp [w]; split_ifs <;> omega
      have hI_card : I.card = 3 := card_toFinset_andrasfaiInterval (by omega : 1 ≤ 3) x
      have her_card : (I.erase u₀).card = 2 := by rw [Finset.card_erase_of_mem hu₀I, hI_card]
      calc w u₀ + ∑ u ∈ I.erase u₀, w u
          ≤ a + ∑ _u ∈ I.erase u₀, b := by
              rw [hw0]; exact Nat.add_le_add_left (Finset.sum_le_sum hle_b) a
        _ = a + 2 * b := by rw [Finset.sum_const, her_card, smul_eq_mul]
    exact (Finset.sum_le_sum_of_subset hsub).trans (hI_le.trans_eq (by omega))
  have hind_G : G.indepNum ≤ s := isoGB.indepNum_eq.trans_le hind_B
  -- Compute `2 * #B.edgeFinset` via the 8×8 indicator sums over `andrasfaiGraph 3`.
  have hedges_B : (B.edgeFinset.card : ℤ) = 3 * (n : ℤ) ^ 2 - 15 * n * s + 20 * (s : ℤ) ^ 2 := by
    let δ : Fin 8 → ℤ := fun i ↦ if i ∈ R then 1 else 0
    have hwZ : ∀ i : Fin 8, (w i : ℤ) = (b : ℤ) + ((a : ℤ) - b) * δ i := fun i ↦ by
      dsimp [w, δ]; split_ifs <;> ring
    have hc_all : (∑ i : Fin 8, ∑ j : Fin 8,
        if (andrasfaiGraph 3).Adj i j then (1 : ℤ) else 0) = 24 := by decide
    have hc_left : (∑ i : Fin 8, ∑ j : Fin 8,
        if (andrasfaiGraph 3).Adj i j then δ i else 0) = 9 := by decide
    have hc_right : (∑ i : Fin 8, ∑ j : Fin 8,
        if (andrasfaiGraph 3).Adj i j then δ j else 0) = 9 := by decide
    have hc_both : (∑ i : Fin 8, ∑ j : Fin 8,
        if (andrasfaiGraph 3).Adj i j then δ i * δ j else 0) = 4 := by decide
    have h2 : (2 * B.edgeFinset.card : ℤ) =
        2 * (3 * (n : ℤ) ^ 2 - 15 * n * s + 20 * (s : ℤ) ^ 2) := by
      have hnat := congrArg (Nat.cast (R := ℤ))
        (two_mul_card_edgeFinset_comap_sigma_fst (andrasfaiGraph 3) w)
      push_cast at hnat
      rw [hnat]
      have hterm : ∀ i j : Fin 8,
          (if (andrasfaiGraph 3).Adj i j then (w i : ℤ) * (w j : ℤ) else 0) =
            (b : ℤ) ^ 2 * (if (andrasfaiGraph 3).Adj i j then 1 else 0) +
            (b : ℤ) * ((a : ℤ) - b) * (if (andrasfaiGraph 3).Adj i j then δ i else 0) +
            (b : ℤ) * ((a : ℤ) - b) * (if (andrasfaiGraph 3).Adj i j then δ j else 0) +
            ((a : ℤ) - b) ^ 2 * (if (andrasfaiGraph 3).Adj i j then δ i * δ j else 0) :=
        fun i j ↦ by rw [hwZ i, hwZ j]; split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hc_all, hc_left, hc_right, hc_both]
      have haZ : (a : ℤ) = 2 * (n : ℤ) - 5 * s := by dsimp [a]; omega
      have hbZ : (b : ℤ) = 3 * (s : ℤ) - n := by dsimp [b]; omega
      rw [haZ, hbZ]; ring
    linarith
  have hedges_G : G.edgeFinset.card = B.edgeFinset.card := by
    let emb : Sym2 V ↪ Sym2 W := ⟨Sym2.map e, Sym2.map.injective e.injective⟩
    have hmap : B.edgeFinset = G.edgeFinset.map emb := by
      ext edge
      induction edge using Sym2.ind with | _ u v =>
        simp only [mem_edgeFinset, Finset.mem_map]
        refine ⟨fun huv ↦ ⟨s(e.symm u, e.symm v), ?_, by simp [emb]⟩, ?_⟩
        · change (andrasfaiGraph 3).Adj (e (e.symm u)).1 (e (e.symm v)).1
          rw [e.apply_symm_apply, e.apply_symm_apply]
          exact huv
        · rintro ⟨edge', hedge', heq⟩
          induction edge' using Sym2.ind with | _ x y =>
            dsimp [emb] at heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hedge'
            · exact B.adj_symm hedge'
    rw [hmap, Finset.card_map]
  have hrt_eq := ramseyTuranNumber_three_eq_of_mem_wagner hlo hhi
  have hG_ext : G.IsRamseyTuranExtremal 3 s := by
    refine isRamseyTuranExtremal_iff.mpr ⟨hcf_G, hind_G, ?_⟩
    have : (G.edgeFinset.card : ℤ) = (ramseyTuranNumber 3 n s : ℤ) := by
      rw [hedges_G, hedges_B, hrt_eq]
    exact_mod_cast this
  have hfiber_card : ∀ i : Fin 8, (f ⁻¹' {i}).ncard = w i := by
    intro i
    let fiberW : Set W := Sigma.fst ⁻¹' {i}
    have himg : f ⁻¹' {i} = e.symm '' fiberW := by
      ext v
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, f, fiberW]
      exact ⟨fun hv ↦ ⟨e v, hv, e.symm_apply_apply v⟩, by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
    have hinj_mk : Function.Injective (fun j : Fin (w i) ↦ (⟨i, j⟩ : W)) :=
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have hW_fin : fiberW =
        (((Finset.univ : Finset (Fin (w i))).map ⟨fun j ↦ (⟨i, j⟩ : W), hinj_mk⟩ :
          Finset W) : Set W) := by
      ext ⟨i', j'⟩
      simp only [fiberW, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_map,
        Finset.mem_univ, true_and]
      refine ⟨fun h ↦ ?_, by rintro ⟨j, h⟩; exact (Sigma.mk.inj_iff.mp h).1.symm⟩
      subst h
      exact ⟨j', rfl⟩
    rw [himg, Set.ncard_image_of_injective _ e.symm.injective, hW_fin, Set.ncard_coe_finset,
      Finset.card_map, Finset.card_univ, Fintype.card_fin]
  refine ⟨G, inferInstance, f, isBlowupOf_comap (andrasfaiGraph 3) f,
    isBlowup_comap (andrasfaiGraph 3) f, hG_ext, ?_, ?_⟩
  · intro i hi
    rw [hfiber_card i]
    dsimp [w]
    split_ifs with hR
    · rfl
    · exact (hR hi).elim
  · intro i hi
    rw [hfiber_card i]
    have hnotR : ∀ j : Fin 8, j ∈ ({0, 1, 3, 5, 6} : Finset (Fin 8)) → j ∉ R := by decide
    dsimp [w]
    split_ifs with hR
    · exact (hnotR i hi hR).elim
    · rfl

/-- Exact finite evaluation at the Wagner critical point `(n, s) = (8, 3)` (`s / n = 3 / 8`):
`ex_3(8, 3) = 3 * 8^2 - 15 * 8 * 3 + 20 * 3^2 = 12`. -/
theorem ramseyTuranNumber_three_eight_three : ramseyTuranNumber 3 8 3 = 12 := by
  have h := ramseyTuranNumber_three_eq_of_mem_wagner (n := 8) (s := 3) (by norm_num) (by norm_num)
  omega

/-- Exact finite interior non-vacuity witness at `(n, s) = (13, 5)` (`s / n = 5 / 13 ∈
(3 / 8, 2 / 5)`, the smallest integer pair strictly inside the open Wagner regime), attained by the
unbalanced `(2, 2, 1, 2, 1, 2, 2, 1)` blow-up of the Wagner graph `Γ_3`:
`ex_3(13, 5) = 3 * 13^2 - 15 * 13 * 5 + 20 * 5^2 = 32`. -/
theorem ramseyTuranNumber_three_thirteen_five : ramseyTuranNumber 3 13 5 = 32 := by
  have h := ramseyTuranNumber_three_eq_of_mem_wagner (n := 13) (s := 5) (by norm_num) (by norm_num)
  omega

end WagnerBlowupAndWitnesses

end Papers.arxiv_2001_11474
