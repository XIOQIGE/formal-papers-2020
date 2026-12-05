module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Charbel Bou Hanna, "Paths in tournaments, a simple proof of Rosenfeld's Conjecture",
arXiv:2011.14394 (v1), https://arxiv.org/abs/2011.14394v1. Original paper copyright (c) 2020
Charbel Bou Hanna, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2011_14394.CaseOneB1Two

/-!
# Main Theorem, Case 1: $b_1 = 2$ Completion and Forward-Prefix Subcase

Formalizes the completion of Case 1 ($T_1 \not\supseteq x_1 \dots x_i$) in the proof of Theorem 4
(Rosenfeld's conjecture) from Charbel Bou Hanna, "Paths in tournaments, a simple proof of
Rosenfeld's Conjecture" (`arXiv:2011.14394v1`): the full $b_1 = 2$ subcase with
$(x_i, x_{i-1}) \in E(P)$ (`case_one_b1_eq_two_backward`) and the subcase $(x_{i-1}, x_i) \in E(P)$
(`case_one_forward`).

## Main declarations

- `Papers.arxiv_2011_14394.case_one_b1_eq_two_backward`
- `Papers.arxiv_2011_14394.case_one_forward`

## Source correspondence

- `arXiv:2011.14394v1` (`Thesis.tex`, Section 2, Proof of Theorem 4, Case 1):
  - Subcase $b_1 = 2$ with $(x_i, x_{i-1}) \in E(P)$ (`case_one_b1_eq_two_backward`).
  - Subcase $(x_{i-1}, x_i) \in E(P)$ (`case_one_forward`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_14394

open Digraph Finset Function

universe u

section Helpers

private lemma cast_dir_apply {m n : ℕ} (h : m = n) (d : Fin m → Bool) (j : Fin n) :
    (h ▸ d) j = d (j.cast h.symm) := by subst h; rfl

end Helpers

/-! ### Section 1: Theorem 4, Case 1 with $b_1 = 2$ and $(x_i, x_{i-1}) \in E(P)$ -/

section CaseOneB1EqTwoBackward

private lemma case_one_reduce_of_antiDirected_tail {V : Type u} [Fintype V] {D : Digraph V}
    {n k i m : ℕ} {dirs : Fin k → Bool} {v : V}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hcard : Fintype.card V = n)
    (hk : k + 1 = n) (hnot : ¬ (D.IsGrunbaumException ∧ (orientedPath k dirs).IsAntiDirected))
    (hmax : D.reverse.maxOutDegree ≤ D.maxOutDegree) (hmin : D.minInDegree = i) (hi1 : 1 ≤ i)
    (hv : D.inDegree v = i) (hi3 : 3 ≤ i) (hi_le_out : i ≤ k - i)
    [Fintype ↑(D.inNeighborSet v)] (hex1 : (D.induce (D.inNeighborSet v)).IsGrunbaumException)
    (hm_le : m ≤ k - i - 1)
    (had_tail : (orientedPath (k - m) (sliceDirs dirs m k le_rfl)).IsAntiDirected) :
    (orientedPath k dirs).ContainsCopy D := by
  have hik2 : 2 * i ≤ k := by omega
  have hcard1 : Fintype.card ↑(D.inNeighborSet v) = i := by rw [card_inNeighborSet_eq, hv]
  have hcheck : ∀ (dirs' : Fin k → Bool)
      (h_eq : (∀ j : Fin k, dirs' j = dirs j.rev) ∨ (∀ j : Fin k, dirs' j = !dirs j.rev))
      (hxi' : dirs' ⟨i - 1, by omega⟩ = true) (hdi' : dirs' ⟨i, by omega⟩ = false)
      (hback' : dirs' ⟨i - 2, by omega⟩ = false)
      (hanti' : (orientedPath k dirs').IsAntiDirected ↔ (orientedPath k dirs).IsAntiDirected)
      (hback_iff : (orientedPath k dirs').ContainsCopy D ↔ (orientedPath k dirs).ContainsCopy D),
      (orientedPath k dirs).ContainsCopy D := by
    intro dirs' h_eq hxi' hdi' hback' hanti' hback_iff
    have hnot' : ¬ (D.IsGrunbaumException ∧ (orientedPath k dirs').IsAntiDirected) := by
      rwa [hanti']
    have hb1' : firstBlockLen dirs' (i - 1) = 1 := by
      rw [firstBlockLen_of_true dirs' (by omega) hxi', show i - 1 + 1 = i by omega,
        firstBlockLen_of_false dirs' (by omega) hdi']
    have hhad1' : (orientedPath (i - 1) (sliceDirs dirs' 0 (i - 1) (by omega))).IsAntiDirected := by
      rw [isAntiDirected_orientedPath_iff] at had_tail ⊢; intro j hj
      have h := had_tail (k - 2 - j - m) (by omega)
      simp only [sliceDirs_apply, Nat.zero_add] at h ⊢
      rw [show (⟨m + (k - 2 - j - m), by omega⟩ : Fin k) = ⟨k - 2 - j, by omega⟩ from
            Fin.ext (by dsimp; omega),
          show (⟨m + (k - 2 - j - m + 1), by omega⟩ : Fin k) = ⟨k - 1 - j, by omega⟩ from
            Fin.ext (by dsimp; omega)] at h
      have hr0 : (⟨j, by omega⟩ : Fin k).rev = ⟨k - 1 - j, by omega⟩ :=
        Fin.ext (by simp [Fin.val_rev]; omega)
      have hr1 : (⟨j + 1, by omega⟩ : Fin k).rev = ⟨k - 2 - j, by omega⟩ :=
        Fin.ext (by simp [Fin.val_rev]; omega)
      rcases h_eq with h_dir | h_flip
      · exact fun hEq ↦ h (by
          rw [h_dir ⟨j, by omega⟩, h_dir ⟨j + 1, by omega⟩, hr0, hr1] at hEq
          exact hEq.symm)
      · exact fun hEq ↦ h (by
          rw [h_flip ⟨j, by omega⟩, h_flip ⟨j + 1, by omega⟩, hr0, hr1] at hEq
          exact (bool_not_injective hEq).symm)
    have hcase1' : ¬ (orientedPath (i - 1) (sliceDirs dirs' 0 (i - 1) (by omega))).ContainsCopy
        (D.induce (D.inNeighborSet v)) :=
      hex1.not_containsCopy_orientedPath_of_isAntiDirected hhad1' (by omega)
    exact hback_iff.mp (case_one_b1_eq_one_backward ih hD hcard hk dirs' hnot' hmax hmin hi1 hv
      (by omega) hxi' hcase1' hb1' hback')
  rw [isAntiDirected_orientedPath_iff] at had_tail
  have hne_lo := had_tail (k - i - 1 - m) (by omega)
  have hne_hi := had_tail (k - i - m) (by omega)
  simp only [sliceDirs_apply] at hne_lo hne_hi
  rw [show (⟨m + (k - i - 1 - m), by omega⟩ : Fin k) = ⟨k - i - 1, by omega⟩ from
        Fin.ext (by dsimp; omega),
      show (⟨m + (k - i - 1 - m + 1), by omega⟩ : Fin k) = ⟨k - i, by omega⟩ from
        Fin.ext (by dsimp; omega)] at hne_lo
  rw [show (⟨m + (k - i - m), by omega⟩ : Fin k) = ⟨k - i, by omega⟩ from
        Fin.ext (by dsimp; omega),
      show (⟨m + (k - i - m + 1), by omega⟩ : Fin k) = ⟨k - i + 1, by omega⟩ from
        Fin.ext (by dsimp; omega)] at hne_hi
  have hr_xi : (⟨i - 1, by omega⟩ : Fin k).rev = ⟨k - i, by omega⟩ :=
    Fin.ext (by simp [Fin.val_rev]; omega)
  have hr_di : (⟨i, by omega⟩ : Fin k).rev = ⟨k - i - 1, by omega⟩ :=
    Fin.ext (by simp [Fin.val_rev]; omega)
  have hr_back : (⟨i - 2, by omega⟩ : Fin k).rev = ⟨k - i + 1, by omega⟩ :=
    Fin.ext (by simp [Fin.val_rev]; omega)
  cases hki : dirs ⟨k - i, by omega⟩
  · refine hcheck (reverseDirs dirs) (.inr (reverseDirs_apply dirs))
      (by simp [hr_xi, hki])
      (by simp only [reverseDirs_apply, hr_di]; rw [hki] at hne_lo
          rw [Bool.eq_true_of_not_eq_false hne_lo]; rfl)
      (by simp only [reverseDirs_apply, hr_back]; rw [hki] at hne_hi
          rw [Bool.eq_true_of_not_eq_false hne_hi.symm]; rfl)
      isAntiDirected_orientedPath_reverseDirs_iff (containsCopy_orientedPath_reverseDirs_iff D dirs)
  · refine hcheck (revFlipDirs dirs) (.inl (revFlipDirs_apply dirs))
      (by simp [hr_xi, hki])
      (by simp only [revFlipDirs_apply, hr_di]; rw [hki] at hne_lo
          exact Bool.eq_false_of_not_eq_true hne_lo)
      (by simp only [revFlipDirs_apply, hr_back]; rw [hki] at hne_hi
          exact Bool.eq_false_of_not_eq_true hne_hi.symm)
      isAntiDirected_orientedPath_revFlipDirs_iff
      (containsCopy_orientedPath_revFlipDirs_iff hD dirs)

private lemma exists_in_adj_out_of_grunbaum {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hmax : D.reverse.maxOutDegree ≤ D.maxOutDegree)
    {i : ℕ} (hmin : D.minInDegree = i) {v : V} (hv : D.inDegree v = i)
    [Fintype ↑(D.inNeighborSet v)] (hex1 : (D.induce (D.inNeighborSet v)).IsGrunbaumException) :
    ∀ x ∈ D.inNeighborSet v, ∃ a ∈ D.outNeighborSet v, D.Adj x a := fun x hx1 ↦ by
  classical
  have : Nonempty V := ⟨v⟩
  by_contra hno; push Not at hno
  have hadj_x : ∀ a ∈ D.outNeighborSet v, D.Adj a x := fun a ha2 ↦
    (hD.adj_or_adj fun h ↦ not_mem_in_and_out hD hx1 ha2 h).resolve_left (hno a ha2)
  have hbal1 := hex1.two_mul_inDegree_add_one ⟨x, hx1⟩; rw [inDegree_eq_card_filter] at hbal1
  let S₁ : Finset V := (Finset.univ.filter fun u : ↑(D.inNeighborSet v) ↦
    (D.induce (D.inNeighborSet v)).Adj u ⟨x, hx1⟩).map ⟨Subtype.val, Subtype.val_injective⟩
  let S₂ : Finset V := Finset.univ.filter fun u : V ↦ u ∈ D.outNeighborSet v
  have hdisj_S : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
    obtain ⟨⟨u', hu'1⟩, _, rfl⟩ := Finset.mem_map.mp hu1
    exact not_mem_in_and_out hD hu'1 (Finset.mem_filter.mp hu2).2 rfl
  have hsub_in : S₁ ∪ S₂ ⊆ Finset.univ.filter fun u : V ↦ D.Adj u x := fun u hu ↦ by
    simp only [Finset.mem_union, S₁, S₂, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.Embedding.coeFn_mk, induce_adj] at hu ⊢
    rcases hu with ⟨⟨u', _⟩, hadj, rfl⟩ | hu2; exacts [hadj, hadj_x u hu2]
  have h1 : #S₁ = #(Finset.univ.filter fun u : ↑(D.inNeighborSet v) ↦
      (D.induce (D.inNeighborSet v)).Adj u ⟨x, hx1⟩) := Finset.card_map _
  have h2 : #S₂ = D.outDegree v := by rw [outDegree_eq_card_filter]; rfl
  have hu := (Finset.card_union_of_disjoint hdisj_S).symm.trans_le (Finset.card_le_card hsub_in)
  have h3 : #(Finset.univ.filter fun u : V ↦ D.Adj u x) = D.inDegree x := by
    rw [inDegree_eq_card_filter]
  have hcard1 : Fintype.card ↑(D.inNeighborSet v) = i := by rw [card_inNeighborSet_eq, hv]
  have hi3 : 3 ≤ i := by rcases hex1.card_eq with h | h | h <;> omega
  have hmin_max := hD.minInDegree_add_maxOutDegree; have hdeg_v := hD.outDegree_add_inDegree v
  have hrev : D.inDegree x ≤ D.reverse.maxOutDegree := by
    simpa [outDegree_reverse] using D.reverse.outDegree_le_maxOutDegree x
  omega

private lemma case_one_b1_eq_two_i_eq_three_symm {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hmax : D.reverse.maxOutDegree ≤ D.maxOutDegree)
    (hmin : D.minInDegree = 3) {v : V} (hv : D.inDegree v = 3) (hv_out : D.outDegree v = 3)
    {k : ℕ} (hk6 : k = 6) {dirs : Fin k → Bool}
    (hd0 : dirs ⟨0, by omega⟩ = true) (hd1 : dirs ⟨1, by omega⟩ = false)
    (hd2 : dirs ⟨2, by omega⟩ = true) (hd3 : dirs ⟨3, by omega⟩ = true)
    (hd4 : dirs ⟨4, by omega⟩ = false) (hd5 : dirs ⟨5, by omega⟩ = true)
    [Fintype ↑(D.inNeighborSet v)] [Fintype ↑(D.outNeighborSet v)]
    (hex1 : (D.induce (D.inNeighborSet v)).IsGrunbaumException)
    (hex2 : (D.induce (D.outNeighborSet v)).IsGrunbaumException) :
    (orientedPath k dirs).ContainsCopy D := by
  classical
  subst hk6; have : Nonempty V := ⟨v⟩
  have hcard1 : Fintype.card ↑(D.inNeighborSet v) = 3 := by rw [card_inNeighborSet_eq, hv]
  have hcard2 : Fintype.card ↑(D.outNeighborSet v) = 3 := by rw [card_outNeighborSet_eq, hv_out]
  have hmin_max := hD.minInDegree_add_maxOutDegree; have hdeg_v := hD.outDegree_add_inDegree v
  have hmax_eq : D.maxOutDegree = 3 := by omega
  obtain ⟨⟨x, hx1⟩⟩ : Nonempty ↑(D.inNeighborSet v) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a, ha2, hxa⟩ := exists_in_adj_out_of_grunbaum hD hmax hmin hv hex1 x hx1
  have hex_out2 : ∀ u ∈ D.outNeighborSet v, ∃ w ∈ D.outNeighborSet v, D.Adj u w :=
    fun u hu2 ↦ by
      have hbal := hex2.two_mul_outDegree_add_one ⟨u, hu2⟩; rw [outDegree_eq_card_filter] at hbal
      obtain ⟨⟨w, hw2⟩, huw⟩ := Finset.card_pos.mp (by
        omega : 0 < #(Finset.univ.filter fun w : ↑(D.outNeighborSet v) ↦
          (D.induce (D.outNeighborSet v)).Adj ⟨u, hu2⟩ w))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, induce_adj] at huw
      exact ⟨w, hw2, huw⟩
  obtain ⟨b, hb2, hab_in⟩ := hex_out2 a ha2
  have hab_ne : a ≠ b := hD.isLoopless.ne_of_adj hab_in
  obtain ⟨c, hc2, hbc_in⟩ := hex_out2 b hb2
  have hbc_ne : b ≠ c := hD.isLoopless.ne_of_adj hbc_in
  have hca_ne : c ≠ a := fun h ↦ hD.isOriented.not_adj_symm hab_in (h ▸ hbc_in)
  have hca : D.Adj c a := by
    by_contra hnot_ca
    have hac : D.Adj a c := (hD.adj_or_adj hca_ne.symm).resolve_right hnot_ca
    have hbal_a := hex2.two_mul_outDegree_add_one ⟨a, ha2⟩; rw [outDegree_eq_card_filter] at hbal_a
    have hsub : ({⟨b, hb2⟩, ⟨c, hc2⟩} : Finset ↑(D.outNeighborSet v)) ⊆
        Finset.univ.filter fun u ↦ (D.induce (D.outNeighborSet v)).Adj ⟨a, ha2⟩ u := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> simp [induce_adj, hab_in, hac]
    have hle := (Finset.card_pair (fun h ↦ hbc_ne (congrArg Subtype.val h))).symm.trans_le
      (Finset.card_le_card hsub)
    omega
  have hx_only_a : ∀ y ∈ D.outNeighborSet v, D.Adj x y → y = a := fun y hy2 hxy ↦ by
    by_contra hya
    have hbal_x := hex1.two_mul_outDegree_add_one ⟨x, hx1⟩; rw [outDegree_eq_card_filter] at hbal_x
    obtain ⟨⟨x', hx'1⟩, hxx'⟩ := Finset.card_pos.mp (by
      omega : 0 < #(Finset.univ.filter fun u : ↑(D.inNeighborSet v) ↦
        (D.induce (D.inNeighborSet v)).Adj ⟨x, hx1⟩ u))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, induce_adj] at hxx'
    have hsub : ({x', v, a, y} : Finset V) ⊆ Finset.univ.filter fun u ↦ D.Adj x u := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hu with rfl | rfl | rfl | rfl
      · exact hxx'
      · exact hx1
      · exact hxa
      · exact hxy
    have hcard4 : ({x', v, a, y} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ not_mem_in_of_eq hD hx'1 h,
            fun h ↦ not_mem_in_and_out hD hx'1 ha2 h, fun h ↦ not_mem_in_and_out hD hx'1 hy2 h⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ not_mem_out_of_eq hD ha2 h.symm,
            fun h ↦ not_mem_out_of_eq hD hy2 h.symm⟩),
        Finset.card_pair (Ne.symm hya)]
    have hle : D.outDegree x ≥ 4 := by
      rw [outDegree_eq_card_filter]
      exact hcard4 ▸ Finset.card_le_card hsub
    have hmax_x := D.outDegree_le_maxOutDegree x
    omega
  have hbx : D.Adj b x := (hD.adj_or_adj fun h ↦ not_mem_in_and_out hD hx1 hb2 h).resolve_left
    fun hxb ↦ hab_ne (hx_only_a b hb2 hxb).symm
  have hcx : D.Adj c x := (hD.adj_or_adj fun h ↦ not_mem_in_and_out hD hx1 hc2 h).resolve_left
    fun hxc ↦ hca_ne (hx_only_a c hc2 hxc)
  have hex_wb : ∃ w ∈ D.inNeighborSet v, D.Adj w b := by
    by_contra hno; push Not at hno
    have hbw : ∀ w ∈ D.inNeighborSet v, D.Adj b w := fun w hw1 ↦
      (hD.adj_or_adj fun h ↦ not_mem_in_and_out hD hw1 hb2 h).resolve_left (hno w hw1)
    let T₁_fs : Finset V := Finset.univ.filter fun u : V ↦ u ∈ D.inNeighborSet v
    have hsub : insert c T₁_fs ⊆ Finset.univ.filter fun u : V ↦ D.Adj b u := fun u hu ↦ by
      simp only [Finset.mem_insert, T₁_fs, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rcases hu with rfl | hu1; exacts [hbc_in, hbw u hu1]
    have hc_not : c ∉ T₁_fs := fun h ↦
      not_mem_in_and_out hD (Finset.mem_filter.mp h).2 hc2 rfl
    have hcard_t1 : #T₁_fs = 3 := by
      rw [← hcard1]; exact (Fintype.card_of_subtype T₁_fs (by simp [T₁_fs])).symm
    have hle : D.outDegree b ≥ 4 := by
      rw [outDegree_eq_card_filter]
      have hcard_ins : (insert c T₁_fs).card = 4 := by
        rw [Finset.card_insert_of_notMem hc_not, hcard_t1]
      exact hcard_ins ▸ Finset.card_le_card hsub
    have hmax_b := D.outDegree_le_maxOutDegree b
    omega
  obtain ⟨w, hw1, hwb⟩ := hex_wb
  have hwx : w ≠ x := fun h ↦ hD.isOriented.not_adj_symm hbx (h ▸ hwb)
  have hcard_nxw : Fintype.card ↑((D.inNeighborSet v \ {x}) \ {w}) = 1 := by
    rw [card_sdiff_singleton_eq (S := D.inNeighborSet v \ {x}) ⟨hw1, hwx⟩,
      card_sdiff_singleton_eq hx1, hcard1]
  obtain ⟨⟨z, ⟨hz1, hzx⟩, hzw⟩⟩ : Nonempty ↑((D.inNeighborSet v \ {x}) \ {w}) :=
    Fintype.card_pos_iff.mp (by omega)
  let pts : Fin 7 → V := ![z, v, w, b, x, c, a]
  have hio : ∀ u ∈ D.inNeighborSet v, ∀ u' ∈ D.outNeighborSet v, u ≠ u' :=
    fun _ hu _ hu' h ↦ not_mem_in_and_out hD hu hu' h
  have hiv : ∀ u ∈ D.inNeighborSet v, u ≠ v := fun _ hu h ↦ not_mem_in_of_eq hD hu h
  have hov : ∀ u' ∈ D.outNeighborSet v, v ≠ u' := fun _ hu' h ↦ not_mem_out_of_eq hD hu' h.symm
  have hpts_inj : Function.Injective pts := fun s₁ s₂ h ↦ by
    have hne : ∀ (p q : Fin 7), p < q → pts p ≠ pts q := fun p q hpq ↦ by
      fin_cases p <;> fin_cases q <;> dsimp only [pts]
      all_goals first
        | exact absurd hpq (by decide)
        | exact hzw | exact hzx | exact hwx | exact hab_ne.symm | exact hbc_ne | exact hca_ne
        | exact hiv _ (by assumption) | exact (hiv _ (by assumption)).symm
        | exact hov _ (by assumption)
        | exact hio _ (by assumption) _ (by assumption)
        | exact (hio _ (by assumption) _ (by assumption)).symm
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    exacts [(hne s₁ s₂ hlt h).elim, rfl, (hne s₂ s₁ hgt h.symm).elim]
  refine ⟨ofOrientedPathDirAdj pts hpts_inj fun e ↦ ?_⟩
  fin_cases e <;> dsimp only
  · rw [hd0, orientedPathDirAdj_true]; exact hz1
  · rw [hd1, orientedPathDirAdj_false]; exact hw1
  · rw [hd2, orientedPathDirAdj_true]; exact hwb
  · rw [hd3, orientedPathDirAdj_true]; exact hbx
  · rw [hd4, orientedPathDirAdj_false]; exact hcx
  · rw [hd5, orientedPathDirAdj_true]; exact hca

private lemma exists_copy_insert_sink_end_at_of_grunbaum {V : Type u} {D : Digraph V}
    {n m : ℕ} {d : Fin m → Bool} {v z : V} {S : Set V}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hm_le : m + 1 ≤ n)
    (hm3 : 3 ≤ m) [Fintype S] (hcardS : Fintype.card S = m) (hv_not : v ∉ S)
    (hv_sink : ∀ u ∈ S, D.Adj u v) (hex : (D.induce S).IsGrunbaumException)
    (h01 : d ⟨0, by omega⟩ ≠ d ⟨1, by omega⟩)
    (hnot_p12 : ∀ h3 : m = 3, (h3 ▸ reverseDirs d) ≠ pMinusOneTwo) (hz : z ∈ S) :
    ∃ f : (orientedPath m d).Copy (D.induce (insert v S)),
      f (Fin.last m) = ⟨z, Set.mem_insert_of_mem v hz⟩ := by
  classical
  have hcard_ins : Fintype.card ↑(insert v S) = m + 1 := by
    rw [card_insert_of_notMem hv_not, hcardS]
  have hndir : ¬ IsDirectedDirs m (reverseDirs d) := by
    have hr0 : (⟨m - 1, by omega⟩ : Fin m).rev = ⟨0, by omega⟩ :=
      Fin.ext (by simp [Fin.val_rev]; omega)
    have hr1 : (⟨m - 2, by omega⟩ : Fin m).rev = ⟨1, by omega⟩ :=
      Fin.ext (by simp [Fin.val_rev]; omega)
    rw [isDirectedDirs_iff]; rintro (h | h) <;>
      · have ha := h ⟨m - 1, by omega⟩; have hb := h ⟨m - 2, by omega⟩
        simp only [reverseDirs_apply, hr0, hr1] at ha hb
        exact h01 (bool_not_injective (ha.trans hb.symm))
  have hex_c : ((D.induce (insert v S)).induce ({⟨v, Set.mem_insert v S⟩}ᶜ)).IsGrunbaumException :=
    (isoInduceComplInsert D hv_not).isGrunbaumException_iff.mpr hex
  have hz_ne : (⟨z, Set.mem_insert_of_mem v hz⟩ : ↑(insert v S)) ≠ ⟨v, Set.mem_insert v S⟩ :=
    fun h ↦ hv_not ((show z = v from congrArg Subtype.val h) ▸ hz)
  obtain ⟨g, hg0⟩ := simple_lemma_dual_part_two ih (hD.induce _) (by omega) (by omega)
    (outDegree_insert_eq_zero hD hv_sink) (by omega) hndir hex_c
    (by rintro ⟨h3, hdir, -⟩; exact hnot_p12 h3 hdir) hz_ne
  refine ⟨orientedPathCast rfl (fun j ↦ by simp) (orientedPathReverse g), ?_⟩
  rw [orientedPathCast_last, orientedPathReverse_last, hg0]

private lemma case_one_b1_eq_two_not_hT2 {V : Type u} [Fintype V] {D : Digraph V}
    {n k i : ℕ} {dirs : Fin k → Bool} {v : V}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hcard : Fintype.card V = n)
    (hk : k + 1 = n) (hnot : ¬ (D.IsGrunbaumException ∧ (orientedPath k dirs).IsAntiDirected))
    (hmax : D.reverse.maxOutDegree ≤ D.maxOutDegree) (hmin : D.minInDegree = i) (hi1 : 1 ≤ i)
    (hv : D.inDegree v = i) (hi3 : 3 ≤ i) (hi_le_out : i ≤ k - i)
    [Fintype ↑(D.inNeighborSet v)] (hex1 : (D.induce (D.inNeighborSet v)).IsGrunbaumException)
    (had1 : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) (by omega))).IsAntiDirected)
    (hback : dirs ⟨i - 2, by omega⟩ = false) (hxi : dirs ⟨i - 1, by omega⟩ = true)
    (hdi : dirs ⟨i, by omega⟩ = true) (hdi1 : dirs ⟨i + 1, by omega⟩ = false)
    (hnoT2 : ¬ (orientedPath (k - (i + 1)) (sliceDirs dirs (i + 1) k le_rfl)).ContainsCopy
      (D.induce (D.outNeighborSet v))) :
    (orientedPath k dirs).ContainsCopy D := by
  classical
  have hik2 : 2 * i ≤ k := by omega
  have hcard1 : Fintype.card ↑(D.inNeighborSet v) = i := by rw [card_inNeighborSet_eq, hv]
  have hcard2 : Fintype.card ↑(D.outNeighborSet v) = k - i := by
    rw [card_outNeighborSet_eq]; have := hD.outDegree_add_inDegree v; omega
  obtain ⟨hex2, had2⟩ : (D.induce (D.outNeighborSet v)).IsGrunbaumException ∧
      (orientedPath (k - (i + 1)) (sliceDirs dirs (i + 1) k le_rfl)).IsAntiDirected := by
    by_contra h
    exact hnoT2 (((rosenfeldIH_iff n).mp ih) _ (by omega) (hD.induce _) _ _ (by omega) h)
  by_cases hlt_out : i < k - i
  · have hi_add2 : i + 2 ≤ k - i := by
      rcases hex1.card_eq with h1 | h1 | h1 <;> rcases hex2.card_eq with h2 | h2 | h2 <;> omega
    exact case_one_reduce_of_antiDirected_tail ih hD hcard hk hnot hmax hmin hi1 hv hi3
      hi_le_out hex1 (by omega : i + 1 ≤ k - i - 1) had2
  · have hi_eq_out : i = k - i := by omega
    have hk_eq : k = 2 * i := by omega
    obtain ⟨⟨x, hx1⟩⟩ : Nonempty ↑(D.inNeighborSet v) := Fintype.card_pos_iff.mp (by omega)
    have hx_not2 : x ∉ D.outNeighborSet v := fun h2 ↦ not_mem_in_and_out hD hx1 h2 rfl
    let d_suf : Fin (k - i) → Bool := sliceDirs dirs i k le_rfl
    have had_suf' :
        (orientedPath (k - i - 1) (sliceDirs d_suf 1 (k - i) le_rfl)).IsAntiDirected := by
      rw [isAntiDirected_orientedPath_iff] at had2 ⊢; intro j hj
      have h := had2 j (by omega); simp only [d_suf, sliceDirs_apply] at h ⊢
      rwa [show (⟨i + (1 + j), by omega⟩ : Fin k) = ⟨i + 1 + j, by omega⟩ from
            Fin.ext (by dsimp; omega),
          show (⟨i + (1 + (j + 1)), by omega⟩ : Fin k) = ⟨i + 1 + (j + 1), by omega⟩ from
            Fin.ext (by dsimp; omega)]
    obtain ⟨vpath_in, hvp0_ne⟩ := exists_copy_insert_vertex_of_grunbaum_suffix ih hD hex2
      hcard2 (by omega) hx_not2 had_suf'
    let vpath : (orientedPath (k - (i + 0)) (sliceDirs dirs i k le_rfl)).Copy
        (D.induce (insert x (D.outNeighborSet v))) :=
      orientedPathCast (by omega) (fun j ↦ by simp [d_suf, sliceDirs_apply]) vpath_in
    let w₁ : V := (vpath 0).1
    have hw1_ne_x : w₁ ≠ x := by simpa [w₁, vpath] using hvp0_ne
    have hw1_2 : w₁ ∈ D.outNeighborSet v := (vpath 0).2.elim (fun h ↦ (hw1_ne_x h).elim) id
    by_cases hex_y : ∃ y ∈ D.inNeighborSet v \ {x}, D.Adj y w₁
    · obtain ⟨y, ⟨hy1, hyx⟩, hyw1⟩ := hex_y
      let S₁ := (D.inNeighborSet v \ {x}) \ {y}
      have hcard_S1 : Fintype.card S₁ = i - 2 := by
        rw [card_sdiff_singleton_eq (S := D.inNeighborSet v \ {x}) ⟨hy1, hyx⟩,
          card_sdiff_singleton_eq hx1, hcard1]; omega
      let w₀ : (orientedPath (k - (i - 1 + 1)) (sliceDirs dirs (i - 1 + 1) k le_rfl)).Copy D :=
        orientedPathCast (by omega)
          (fun j ↦ by simp only [sliceDirs_apply]; congr 1; ext; dsimp; omega)
          ((Copy.induce D (insert x (D.outNeighborSet v))).comp vpath)
      have hw₀_sub : Set.range w₀ ⊆ insert x (D.outNeighborSet v) := by
        rw [range_orientedPathCast]; exact range_comp_induce_subset vpath
      have hw₀_0 : w₀ 0 = (vpath 0).1 := by
        simp only [w₀, orientedPathCast_zero, Copy.comp_apply, Copy.induce_apply]
      have hodd1 : i % 2 = 1 := by rcases hex1.card_eq with h | h | h <;> omega
      have hp_ex : ∃ p : (orientedPath ((i - 1) - 0)
          (sliceDirs dirs 0 (i - 1) (by omega))).Copy D,
          p (Fin.last ((i - 1) - 0)) = y ∧ Set.range p ⊆ insert v (D.inNeighborSet v \ {x}) := by
        by_cases hgr_xy : (D.induce S₁).IsGrunbaumException
        · have hi5 : 5 ≤ i := by rcases hgr_xy.card_eq with h | h | h <;> omega
          have hbal1 := hex1.two_mul_outDegree_add_one ⟨y, hy1⟩
          let out_y : Finset ↑(D.inNeighborSet v) :=
            Finset.univ.filter fun u ↦ (D.induce (D.inNeighborSet v)).Adj ⟨y, hy1⟩ u
          have hout_card : #out_y = (D.induce (D.inNeighborSet v)).outDegree ⟨y, hy1⟩ := by
            rw [outDegree_eq_card_filter]
          have hy_not : (⟨y, hy1⟩ : ↑(D.inNeighborSet v)) ∉ out_y.erase ⟨x, hx1⟩ := fun h ↦ by
            have hadj := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2
            rw [induce_adj] at hadj
            exact hD.isLoopless.not_adj_self y hadj
          have hpos : 0 < #((out_y.erase ⟨x, hx1⟩).erase ⟨y, hy1⟩) := by
            have h1 := Finset.pred_card_le_card_erase (s := out_y) (a := ⟨x, hx1⟩)
            rw [Finset.erase_eq_of_notMem hy_not]; omega
          obtain ⟨⟨z, hz1⟩, hz_mem⟩ := Finset.card_pos.mp hpos
          simp only [Finset.mem_erase, out_y, Finset.mem_filter, Finset.mem_univ, true_and,
            induce_adj] at hz_mem
          have h01 : sliceDirs dirs 0 (i - 2) (by omega) ⟨0, by omega⟩ ≠
              sliceDirs dirs 0 (i - 2) (by omega) ⟨1, by omega⟩ := by
            rw [isAntiDirected_orientedPath_iff] at had1
            simpa [sliceDirs_apply] using had1 0 (by omega)
          obtain ⟨f_pre_in, hf_last_in⟩ := exists_copy_insert_sink_end_at_of_grunbaum ih hD
            (by omega) (by omega) hcard_S1 (fun h ↦ not_mem_in_of_eq hD h.1.1 rfl)
            (fun _ hu ↦ hu.1.1) hgr_xy h01
            (fun h3 hdir ↦ by
              have hd0 : dirs ⟨0, by omega⟩ = true := by
                simpa using antipath_parity_dirs hi3 (by omega) hodd1 had1 hback 0 (by omega)
              have h2 := (cast_dir_apply h3 _ 2).symm.trans (congrFun hdir 2)
              rw [show (2 : Fin 3).cast h3.symm = ⟨2, by omega⟩ from Fin.ext (by simp),
                pMinusOneTwo_two] at h2
              simp only [reverseDirs_apply, sliceDirs_apply, Nat.zero_add] at h2
              rw [show (⟨2, by omega⟩ : Fin (i - 2)).rev = ⟨0, by omega⟩ from
                Fin.ext (by simp [Fin.val_rev]; omega), hd0] at h2
              exact Bool.false_ne_true h2)
            ⟨⟨hz1, fun h ↦ hz_mem.2.1 (Subtype.ext h)⟩, fun h ↦ hz_mem.1 (Subtype.ext h)⟩
          let f_pre : (orientedPath ((i - 2) - 0) (sliceDirs dirs 0 (i - 2) (by omega))).Copy D :=
            orientedPathCast (by omega) (fun j ↦ by simp [sliceDirs_apply])
              ((Copy.induce D (insert v S₁)).comp f_pre_in)
          have hf_last : f_pre (Fin.last (i - 2 - 0)) = z := by
            rw [orientedPathCast_last]; exact congrArg Subtype.val hf_last_in
          have hf_sub : Set.range f_pre ⊆ insert v S₁ := by
            rw [range_orientedPathCast]; exact range_comp_induce_subset f_pre_in
          let p1 := sliceSnoc (by omega : 0 ≤ i - 2) (by omega) f_pre y
            (fun h ↦ (hf_sub h).elim (not_mem_in_of_eq hD hy1) (fun h' ↦ h'.2 rfl))
            (by rw [hback, orientedPathDirAdj_false, hf_last]; exact hz_mem.2.2)
          refine ⟨orientedPathCast (by omega) (fun j ↦ by simp [sliceDirs_apply]) p1,
            by rw [orientedPathCast_last]; exact sliceSnoc_last _ _, ?_⟩
          rw [range_orientedPathCast, range_sliceSnoc]
          rintro u (rfl | h)
          · exact .inr ⟨hy1, hyx⟩
          · exact (hf_sub h).elim .inl (fun h' ↦ .inr h'.1)
        · obtain ⟨m_in⟩ := ((rosenfeldIH_iff n).mp ih) (D.induce S₁) (by omega) (hD.induce S₁)
            (i - 3) (sliceDirs dirs 0 (i - 3) (by omega)) (by omega) (fun h ↦ hgr_xy h.1)
          let mCopy : (orientedPath ((i - 3) - 0) (sliceDirs dirs 0 (i - 3) (by omega))).Copy D :=
            (Copy.induce D S₁).comp m_in
          have hm_sub : Set.range mCopy ⊆ S₁ := range_comp_induce_subset m_in
          have hdi3 : dirs ⟨i - 3, by omega⟩ = true := by
            have h := antipath_parity_dirs hi3 (by omega) hodd1 had1 hback (i - 3) (by omega)
            rw [show (i - 3) % 2 = 0 by omega] at h; simpa using h
          let p1 := sliceSnoc (by omega : 0 ≤ i - 3) (by omega) mCopy v
            (fun h ↦ not_mem_in_of_eq hD (hm_sub h).1.1 rfl)
            (by rw [hdi3, orientedPathDirAdj_true]; exact (hm_sub ⟨Fin.last _, rfl⟩).1.1)
          let p2 := sliceSnoc (by omega : 0 ≤ i - 3 + 1) (by omega) p1 y
            (by rw [range_sliceSnoc]; rintro (rfl | h)
                exacts [not_mem_in_of_eq hD hy1 rfl, (hm_sub h).2 rfl])
            (by rw [show (⟨i - 3 + 1, by omega⟩ : Fin k) = ⟨i - 2, by omega⟩ from
                  Fin.ext (by dsimp; omega), hback, orientedPathDirAdj_false,
                    sliceSnoc_last]; exact hy1)
          refine ⟨orientedPathCast (by omega) (fun j ↦ by simp [sliceDirs_apply]) p2,
            by rw [orientedPathCast_last]; exact sliceSnoc_last _ _, ?_⟩
          rw [range_orientedPathCast, range_sliceSnoc, range_sliceSnoc]
          rintro u (rfl | rfl | h)
          exacts [.inr ⟨hy1, hyx⟩, .inl rfl, .inr (hm_sub h).1]
      obtain ⟨p, hp_last, hp_sub⟩ := hp_ex
      have hdisj : Disjoint (Set.range p) (Set.range w₀) := by
        refine Set.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
        rcases hw₀_sub hu2 with rfl | hu2_2
        · rcases hp_sub hu1 with rfl | ⟨_, hnx⟩
          exacts [not_mem_in_of_eq hD hx1 rfl, hnx rfl]
        · rcases hp_sub hu1 with rfl | ⟨hu1_1, _⟩
          exacts [not_mem_out_of_eq hD hu2_2 rfl, not_mem_in_and_out hD hu1_1 hu2_2 rfl]
      exact containsCopy_of_sliceZero (sliceJoin (by omega : 0 ≤ i - 1)
        (by omega : (i - 1) + 1 ≤ k) le_rfl p w₀
        (by rw [hxi, orientedPathDirAdj_true, hp_last, hw₀_0]; exact hyw1) hdisj)
    · push Not at hex_y
      have hw1_dom : ∀ y ∈ D.inNeighborSet v \ {x}, D.Adj w₁ y := fun y hy ↦
        (hD.adj_or_adj fun h ↦ not_mem_in_and_out hD hy.1 hw1_2 h).resolve_left (hex_y y hy)
      have hi_eq3 : i = 3 := by
        have : Nonempty V := ⟨v⟩
        have hbal2 := hex2.two_mul_outDegree_add_one ⟨w₁,
          hw1_2⟩; rw [outDegree_eq_card_filter] at hbal2
        let S₁ : Finset V := Finset.univ.filter fun u : V ↦ u ∈ D.inNeighborSet v \ {x}
        let S₂ : Finset V := (Finset.univ.filter fun u : ↑(D.outNeighborSet v) ↦
          (D.induce (D.outNeighborSet v)).Adj ⟨w₁, hw1_2⟩ u).map ⟨Subtype.val,
            Subtype.val_injective⟩
        have hdisj_S : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
          obtain ⟨⟨u', hu'2⟩, _, rfl⟩ := Finset.mem_map.mp hu2
          exact not_mem_in_and_out hD (Finset.mem_filter.mp hu1).2.1 hu'2 rfl
        have hsub_out : S₁ ∪ S₂ ⊆ Finset.univ.filter fun u : V ↦ D.Adj w₁ u := fun u hu ↦ by
          simp only [Finset.mem_union, S₁, S₂, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and, Function.Embedding.coeFn_mk, induce_adj] at hu ⊢
          rcases hu with hu1 | ⟨⟨u', _⟩, hadj, rfl⟩; exacts [hw1_dom u hu1, hadj]
        have h1 : #S₁ = i - 1 := by
          rw [← hcard1, ← card_sdiff_singleton_eq hx1]
          exact (Fintype.card_of_subtype S₁ (by simp [S₁])).symm
        have h2 : #S₂ = #(Finset.univ.filter fun u : ↑(D.outNeighborSet v) ↦
            (D.induce (D.outNeighborSet v)).Adj ⟨w₁, hw1_2⟩ u) := Finset.card_map _
        have hu := (Finset.card_union_of_disjoint hdisj_S).symm.trans_le
          (Finset.card_le_card hsub_out)
        have h3 : #(Finset.univ.filter fun u : V ↦ D.Adj w₁ u) = D.outDegree w₁ := by
          rw [outDegree_eq_card_filter]
        have hle_max := D.outDegree_le_maxOutDegree w₁
        have hmin_max := hD.minInDegree_add_maxOutDegree; have hdeg_v := hD.outDegree_add_inDegree v
        rcases hex1.card_eq with h | h | h <;> omega
      subst hi_eq3
      have hd0 : dirs ⟨0, by omega⟩ = true := by
        simpa using antipath_parity_dirs le_rfl (by omega) rfl had1 hback 0 (by omega)
      have hd5 : dirs ⟨5, by omega⟩ = true := by
        rw [isAntiDirected_orientedPath_iff] at had2
        have h01 := had2 0 (by omega); simp only [sliceDirs_apply, Nat.reduceAdd] at h01
        cases h5 : dirs ⟨5, by omega⟩; exacts [(h01 (hdi1.trans h5.symm)).elim, rfl]
      have hdeg_v := hD.outDegree_add_inDegree v
      exact case_one_b1_eq_two_i_eq_three_symm hD hmax hmin hv (by omega) hk_eq hd0 hback hxi
        hdi hdi1 hd5 hex1 hex2

/-- **Theorem 4, Case 1 ($b_1 = 2$, $(x_i, x_{i-1}) \in E(P)$)**: under `RosenfeldIH n`, if
`T₁ ⊉ x₁...x_i`, `firstBlockLen dirs (i - 1) = 2`, and `dirs ⟨i - 2, _⟩ = false`, then `D`
contains a spanning copy of `orientedPath k dirs`. -/
theorem case_one_b1_eq_two_backward {V : Type u} [Fintype V] {D : Digraph V}
    {n : ℕ} (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hcard : Fintype.card V = n)
    {k : ℕ} (hk : k + 1 = n) (dirs : Fin k → Bool)
    (hnot : ¬ (D.IsGrunbaumException ∧ (orientedPath k dirs).IsAntiDirected))
    (hmax : D.reverse.maxOutDegree ≤ D.maxOutDegree)
    {i : ℕ} (hmin : D.minInDegree = i) (hi1 : 1 ≤ i) {v : V} (hv : D.inDegree v = i)
    (hi_lt : i - 1 < k) (hxi : dirs ⟨i - 1, hi_lt⟩ = true)
    (hcase1 : ¬ (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) (by omega))).ContainsCopy
      (D.induce (D.inNeighborSet v)))
    (hb1 : firstBlockLen dirs (i - 1) = 2) (hback : dirs ⟨i - 2, by omega⟩ = false) :
    (orientedPath k dirs).ContainsCopy D := by
  classical
  obtain ⟨hex1, had1⟩ :=
    caseOne_prefix_antiDirected_and_grunbaum ih hD hcard hk dirs hv hi1 (by omega) hcase1
  have hcard1 : Fintype.card ↑(D.inNeighborSet v) = i := by rw [card_inNeighborSet_eq, hv]
  have hi3 : 3 ≤ i := by rcases hex1.card_eq with h | h | h <;> omega
  have hi_le_out : i ≤ k - i := by
    have hle := inDegree_le_outDegree_of_minInDegree hD hmax (hv.trans hmin.symm)
    have := hD.outDegree_add_inDegree v; omega
  have hik2 : 2 * i ≤ k := by omega
  have hdi : dirs ⟨i, by omega⟩ = true :=
    firstBlockLen_true_of_mem dirs (i := i - 1) (by omega) (by omega) (by omega)
  have hdi1 : dirs ⟨i + 1, by omega⟩ = false := by
    have hspec := (firstBlockLen_spec dirs (i - 1)).2
      (by omega : (i - 1) + firstBlockLen dirs (i - 1) < k)
    rwa [show (⟨(i - 1) + firstBlockLen dirs (i - 1), by omega⟩ : Fin k) = ⟨i + 1, by omega⟩ from
      Fin.ext (by dsimp; omega)] at hspec
  by_cases hT2 : (orientedPath (k - (i + 1)) (sliceDirs dirs (i + 1) k le_rfl)).ContainsCopy
      (D.induce (D.outNeighborSet v))
  · obtain ⟨vpath⟩ := hT2
    by_cases hex0 : ∃ x ∈ D.inNeighborSet v, D.Adj x (vpath 0).1
    · obtain ⟨x, hx1, hxv0⟩ := hex0
      obtain ⟨f_pre, hflast⟩ := exists_copy_prefix_end_at_of_grunbaum ih hD hex1 hcard1
        (by omega) (fun h ↦ not_mem_in_of_eq hD h rfl) (.inl fun _ hu ↦ hu)
        (isAntiDirected_slice_prefix (by omega) had1)
        (by simpa [sliceDirs_apply] using hback) (by simpa [sliceDirs_apply] using hxi) hx1
      let f₀ : (orientedPath (i - 0) (sliceDirs dirs 0 i (by omega))).Copy D :=
        (Copy.induce D (insert v (D.inNeighborSet v))).comp f_pre
      let g₀ : (orientedPath (k - (i + 1)) (sliceDirs dirs (i + 1) k le_rfl)).Copy D :=
        (Copy.induce D (D.outNeighborSet v)).comp vpath
      have hbridge : D.orientedPathDirAdj (dirs ⟨i, by omega⟩) (f₀ (Fin.last (i - 0))) (g₀ 0) := by
        rw [hdi, orientedPathDirAdj_true]
        change D.Adj (f_pre (Fin.last i)).1 (vpath 0).1; rw [hflast]; exact hxv0
      exact containsCopy_of_sliceZero (sliceJoin (by omega : 0 ≤ i) (by omega : i + 1 ≤ k) le_rfl
        f₀ g₀ hbridge (Set.disjoint_left.mpr fun _ hu1 hu2 ↦ by
          have hu2' := range_comp_induce_subset vpath hu2
          rcases range_comp_induce_subset f_pre hu1 with huv | h1
          exacts [not_mem_out_of_eq hD hu2' huv, not_mem_in_and_out hD h1 hu2' rfl]))
    · push Not at hex0
      have hdom0 : ∀ x ∈ D.inNeighborSet v, D.Adj (vpath 0).1 x := fun x hx1 ↦
        (hD.adj_or_adj fun h ↦ not_mem_in_and_out hD hx1 (vpath 0).2 h).resolve_left (hex0 x hx1)
      by_cases hex1' : ∃ x ∈ D.inNeighborSet v, D.Adj x (vpath ⟨1, by omega⟩).1
      · obtain ⟨x, hx1, hxv1⟩ := hex1'
        obtain ⟨f_pre, hflast⟩ := exists_copy_prefix_end_at_of_grunbaum ih hD hex1 hcard1
          (by omega) (fun h1 ↦ not_mem_in_and_out hD h1 (vpath 0).2 rfl) (.inr hdom0)
          (isAntiDirected_slice_prefix (by omega) had1)
          (by simpa [sliceDirs_apply] using hback) (by simpa [sliceDirs_apply] using hxi) hx1
        let f₀ : (orientedPath (i - 0) (sliceDirs dirs 0 i (by omega))).Copy D :=
          (Copy.induce D (insert (vpath 0).1 (D.inNeighborSet v))).comp f_pre
        have hf_sub : Set.range f₀ ⊆ insert (vpath 0).1 (D.inNeighborSet v) :=
          range_comp_induce_subset f_pre
        obtain ⟨w₀, hw0_eq, hw0_sub⟩ := exists_copy_insert_v_into_vpath_suffix hD
          le_rfl (by omega) hdi1 vpath
        have hdisj : Disjoint (Set.range f₀) (Set.range w₀) := by
          refine Set.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
          rcases hw0_sub hu2 with hEq2 | ⟨r, hr1, rfl⟩
          · rcases hf_sub hu1 with rfl | h1
            exacts [not_mem_out_of_eq hD (vpath 0).2 hEq2, not_mem_in_of_eq hD h1 hEq2]
          · rcases hf_sub hu1 with hEq | h1
            · have hv' := congrArg Fin.val (vpath.injective (Subtype.ext hEq)); dsimp at hv'; omega
            · exact not_mem_in_and_out hD h1 (vpath r).2 rfl
        have hbridge : D.orientedPathDirAdj (dirs ⟨i, by omega⟩)
            (f₀ (Fin.last (i - 0))) (w₀ 0) := by
          rw [hdi, orientedPathDirAdj_true, hw0_eq]
          change D.Adj (f_pre (Fin.last i)).1 (vpath ⟨1, by omega⟩).1; rw [hflast]; exact hxv1
        exact containsCopy_of_sliceZero (sliceJoin (by omega : 0 ≤ i) (by omega : i + 1 ≤ k)
          le_rfl f₀ w₀ hbridge hdisj)
      · push Not at hex1'
        have hdom1 : ∀ x ∈ D.inNeighborSet v, D.Adj (vpath ⟨1, by omega⟩).1 x := fun x hx1 ↦
          (hD.adj_or_adj fun h ↦ not_mem_in_and_out hD hx1 (vpath ⟨1, by omega⟩).2 h).resolve_left
            (hex1' x hx1)
        let b₂ := firstBlockLen (flipDirs dirs) (i + 1)
        have hb2_pos : 1 ≤ b₂ := one_le_firstBlockLen (flipDirs dirs) (by omega) (by simp [hdi1])
        have hb2_le : (i + 1) + b₂ ≤ k := add_firstBlockLen_le (flipDirs dirs) (i + 1) (by omega)
        have hfalse : ∀ (j : ℕ), i + 1 ≤ j → j < i + 1 + b₂ → ∀ (hj : j < k),
            dirs ⟨j, hj⟩ = false := fun j hij hjb hj ↦ by
          simpa [flipDirs_apply] using firstBlockLen_true_of_mem (flipDirs dirs) hij hjb hj
        have hnext_true : ∀ h : i + 1 + b₂ < k, dirs ⟨i + 1 + b₂, h⟩ = true := fun h ↦ by
          simpa [flipDirs_apply] using (firstBlockLen_spec (flipDirs dirs) (i + 1)).2 h
        by_cases hb2_ge : 2 ≤ b₂
        · exact case_one_b1_eq_two_t_ge_four ih hD hk hv hi3 hi_le_out hex1 had1 hback hxi
            hdi hdi1 hb2_ge hb2_le hfalse hnext_true vpath hdom0 hdom1
        · have hb2_eq : b₂ = 1 := by omega
          exact case_one_b1_eq_two_t_eq_three ih hD hcard hk hmax hmin hv hi3 hi_le_out hex1 had1
            hback hxi hdi hdi1 (by simpa [hb2_eq] using hnext_true (by omega)) vpath hdom0 hdom1
  · exact case_one_b1_eq_two_not_hT2 ih hD hcard hk hnot hmax hmin hi1 hv hi3 hi_le_out hex1 had1
      hback hxi hdi hdi1 hT2

end CaseOneB1EqTwoBackward

/-! ### Section 2: Theorem 4, Case 1 with $(x_{i-1}, x_i) \in E(P)$ -/

section CaseOneForward

/-- **Theorem 4, Case 1 ($(x_{i-1}, x_i) \in E(P)$)**: under `RosenfeldIH n`, if
`T₁ ⊉ x₁...x_i` and `dirs ⟨i - 2, _⟩ = true`, then `D` contains a spanning copy of
`orientedPath k dirs`. -/
theorem case_one_forward {V : Type u} [Fintype V] {D : Digraph V}
    {n : ℕ} (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hcard : Fintype.card V = n)
    {k : ℕ} (hk : k + 1 = n) (dirs : Fin k → Bool)
    (hnot : ¬ (D.IsGrunbaumException ∧ (orientedPath k dirs).IsAntiDirected))
    (hmax : D.reverse.maxOutDegree ≤ D.maxOutDegree)
    {i : ℕ} (hmin : D.minInDegree = i) (hi1 : 1 ≤ i) {v : V} (hv : D.inDegree v = i)
    (hi_lt : i - 1 < k) (hxi : dirs ⟨i - 1, hi_lt⟩ = true)
    (hcase1 : ¬ (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) (by omega))).ContainsCopy
      (D.induce (D.inNeighborSet v)))
    (hfwd : dirs ⟨i - 2, by omega⟩ = true) :
    (orientedPath k dirs).ContainsCopy D := by
  classical
  obtain ⟨hex1, had1⟩ :=
    caseOne_prefix_antiDirected_and_grunbaum ih hD hcard hk dirs hv hi1 (by omega) hcase1
  have hcard1 : Fintype.card ↑(D.inNeighborSet v) = i := by rw [card_inNeighborSet_eq, hv]
  have hi3 : 3 ≤ i := by rcases hex1.card_eq with h | h | h <;> omega
  have hodd : i % 2 = 1 := by rcases hex1.card_eq with h | h | h <;> omega
  have hi_le_out : i ≤ k - i := by
    have hle := inDegree_le_outDegree_of_minInDegree hD hmax (hv.trans hmin.symm)
    have := hD.outDegree_add_inDegree v; omega
  have hik2 : 2 * i ≤ k := by omega
  obtain ⟨⟨x, hx1⟩⟩ : Nonempty ↑(D.inNeighborSet v) := Fintype.card_pos_iff.mp (by omega)
  by_cases hT2x : (orientedPath (k - i) (sliceDirs dirs i k le_rfl)).ContainsCopy
      (D.induce (insert x (D.outNeighborSet v)))
  · obtain ⟨g⟩ := hT2x
    let g₀ : (orientedPath (k - (i - 1 + 1)) (sliceDirs dirs (i - 1 + 1) k le_rfl)).Copy D :=
      orientedPathCast (by omega)
        (fun j ↦ by simp only [sliceDirs_apply]; congr 1; ext; dsimp; omega)
        ((Copy.induce D (insert x (D.outNeighborSet v))).comp g)
    have hg₀_sub : Set.range g₀ ⊆ insert x (D.outNeighborSet v) := by
      rw [range_orientedPathCast]; exact range_comp_induce_subset g
    have hg₀_0 : g₀ 0 = (g 0).1 := by
      simp only [g₀, orientedPathCast_zero, Copy.comp_apply, Copy.induce_apply]
    by_cases hg0 : (g 0).1 = x
    · have h01 : sliceDirs dirs 0 i (by omega) ⟨0, by omega⟩ ≠
          sliceDirs dirs 0 i (by omega) ⟨1, by omega⟩ := by
        rw [isAntiDirected_orientedPath_iff] at had1
        simpa [sliceDirs_apply] using had1 0 (by omega)
      obtain ⟨f_pre, hf_last⟩ := exists_copy_insert_sink_end_at_of_grunbaum ih hD (by omega) hi3
        hcard1 (fun h ↦ not_mem_in_of_eq hD h rfl) (fun _ hu ↦ hu) hex1 h01
        (fun h3 hdir ↦ by
          have h1 := (cast_dir_apply h3 _ 1).symm.trans (congrFun hdir 1)
          rw [show (1 : Fin 3).cast h3.symm = ⟨1, by omega⟩ from Fin.ext (by simp),
            pMinusOneTwo_one] at h1
          simp only [reverseDirs_apply, sliceDirs_apply, Nat.zero_add] at h1
          rw [show (⟨1, by omega⟩ : Fin i).rev = ⟨i - 2, by omega⟩ from
            Fin.ext (by simp [Fin.val_rev]), hfwd] at h1
          exact Bool.false_ne_true h1) hx1
      let f_sub := orientedPathSubslice f_pre 0 (i - 1) (by omega) (by omega)
      let f₀ : (orientedPath ((i - 1) - 0) (sliceDirs dirs 0 (i - 1) (by omega))).Copy D :=
        orientedPathCast (by omega) (fun j ↦ by simp [sliceDirs_apply])
          ((Copy.induce D (insert v (D.inNeighborSet v))).comp f_sub)
      have hf₀_val : ∀ t : Fin ((i - 1) - 0 + 1), f₀ t = (f_pre ⟨t.val, by omega⟩).1 := fun t ↦ by
        simp only [f₀, f_sub, orientedPathCast_apply, Copy.comp_apply, Copy.induce_apply,
          orientedPathSubslice_apply]; congr 2; ext; dsimp; omega
      have hf₀_range : Set.range f₀ ⊆ insert v (D.inNeighborSet v \ {x}) := by
        rintro u ⟨t, rfl⟩; rw [hf₀_val t]
        rcases (f_pre ⟨t.val, by omega⟩).2 with hEq | h1
        · exact .inl hEq
        · refine .inr ⟨h1, fun hEq ↦ ?_⟩
          have hv' := congrArg Fin.val
            (f_pre.injective (Subtype.ext (hEq.trans (congrArg Subtype.val hf_last).symm)))
          dsimp at hv'; omega
      have hstep := orientedPath_step f_pre ⟨i - 1, by omega⟩
      simp only [sliceDirs_apply, Nat.zero_add, hxi, orientedPathDirAdj_true, induce_adj] at hstep
      rw [show (⟨i - 1, by omega⟩ : Fin i).succ = Fin.last i from Fin.ext (by simp; omega),
        hf_last] at hstep
      have hdisj : Disjoint (Set.range f₀) (Set.range g₀) := by
        refine Set.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
        rcases hg₀_sub hu2 with rfl | hu2_2
        · rcases hf₀_range hu1 with rfl | ⟨_, hnx⟩
          exacts [not_mem_in_of_eq hD hx1 rfl, hnx rfl]
        · rcases hf₀_range hu1 with rfl | ⟨hu1_1, _⟩
          exacts [not_mem_out_of_eq hD hu2_2 rfl, not_mem_in_and_out hD hu1_1 hu2_2 rfl]
      exact containsCopy_of_sliceZero (sliceJoin (by omega : 0 ≤ i - 1)
        (by omega : (i - 1) + 1 ≤ k) le_rfl f₀ g₀
        (by rw [hxi, orientedPathDirAdj_true, hf₀_val, hg₀_0, hg0]; exact hstep) hdisj)
    · have hg0_2 : (g 0).1 ∈ D.outNeighborSet v := (g 0).2.elim (fun h ↦ (hg0 h).elim) id
      have hcard_nx : Fintype.card ↑(D.inNeighborSet v \ {x}) = i - 1 := by
        rw [card_sdiff_singleton_eq hx1, hcard1]
      obtain ⟨q_in⟩ := ((rosenfeldIH_iff n).mp ih) (D.induce (D.inNeighborSet v \ {x})) (by omega)
        (hD.induce _) (i - 2) (sliceDirs dirs 0 (i - 2) (by omega)) (by omega)
        (fun h ↦ not_isGrunbaumException_of_card_even (by omega) h.1)
      let q₀ : (orientedPath ((i - 2) - 0) (sliceDirs dirs 0 (i - 2) (by omega))).Copy D :=
        (Copy.induce D (D.inNeighborSet v \ {x})).comp q_in
      have hq_sub : Set.range q₀ ⊆ D.inNeighborSet v \ {x} := range_comp_induce_subset q_in
      let p1 := sliceSnoc (by omega : 0 ≤ i - 2) (by omega) q₀ v
        (fun h ↦ not_mem_in_of_eq hD (hq_sub h).1 rfl)
        (by rw [hfwd, orientedPathDirAdj_true]; exact (hq_sub ⟨Fin.last _, rfl⟩).1)
      let p1' : (orientedPath ((i - 1) - 0) (sliceDirs dirs 0 (i - 1) (by omega))).Copy D :=
        orientedPathCast (by omega) (fun j ↦ by simp [sliceDirs_apply]) p1
      have hdisj : Disjoint (Set.range p1') (Set.range g₀) := by
        rw [range_orientedPathCast,
          range_sliceSnoc]; refine Set.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
        rcases hg₀_sub hu2 with rfl | hu2_2
        · rcases hu1 with rfl | h
          exacts [not_mem_in_of_eq hD hx1 rfl, (hq_sub h).2 rfl]
        · rcases hu1 with rfl | h
          exacts [not_mem_out_of_eq hD hu2_2 rfl, not_mem_in_and_out hD (hq_sub h).1 hu2_2 rfl]
      exact containsCopy_of_sliceZero (sliceJoin (by omega : 0 ≤ i - 1)
        (by omega : (i - 1) + 1 ≤ k) le_rfl p1' g₀
        (by rw [hxi, orientedPathDirAdj_true, orientedPathCast_last, sliceSnoc_last, hg₀_0]
            exact hg0_2) hdisj)
  · have hcard2x : Fintype.card ↑(insert x (D.outNeighborSet v)) = k - i + 1 := by
      have hcard2 : Fintype.card ↑(D.outNeighborSet v) = k - i := by
        rw [card_outNeighborSet_eq]; have := hD.outDegree_add_inDegree v; omega
      rw [card_insert_of_notMem (fun h2 ↦ not_mem_in_and_out hD hx1 h2 rfl), hcard2]
    obtain ⟨hex2x, had2x⟩ : (D.induce (insert x (D.outNeighborSet v))).IsGrunbaumException ∧
        (orientedPath (k - i) (sliceDirs dirs i k le_rfl)).IsAntiDirected := by
      by_contra h
      exact hT2x (((rosenfeldIH_iff n).mp ih) _ (by omega) (hD.induce _) _ _ (by omega) h)
    have hi_add1 : i + 1 ≤ k - i := by
      rcases hex1.card_eq with h1 | h1 | h1 <;> rcases hex2x.card_eq with h2 | h2 | h2 <;> omega
    exact case_one_reduce_of_antiDirected_tail ih hD hcard hk hnot hmax hmin hi1 hv hi3
      hi_le_out hex1 (by omega : i ≤ k - i - 1) had2x

end CaseOneForward

end Papers.arxiv_2011_14394
