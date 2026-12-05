module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: József Balogh, Felix Christian Clemen, "On
   stability of the Erd\H{o}s-Rademacher Problem", arXiv:2003.12917,
   https://arxiv.org/abs/2003.12917. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_12917.Defs

import Papers.arxiv_2003_12917.StructureTheorem
import Papers.arxiv_2003_12917.TriangleConstruction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Main Triangle Theorem, Sharpness, and Non-Vacuity (`arXiv:2003.12917`)

Proof of Theorem  (`Katona.tex:158-161, 276-308`), sharpness witnesses
for `G₁` and `G₂` (`Katona.tex:175`), and unconditional non-vacuity (`trianglemain_nonvacuous`).
-/

public section

namespace Papers.arxiv_2003_12917

open Finset SimpleGraph

/-! ### 1. `Fin 2` Symmetry and Partition Arithmetic -/

private def flipFin2 (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨v, hv⟩
  have h : v = 0 ∨ v = 1 := by omega
  rcases h with rfl | rfl <;> [left; right] <;> rfl

private lemma flipFin2_involutive : Function.Involutive flipFin2 := by
  intro i
  rcases fin2_eq_zero_or_one i with rfl | rfl <;> decide

private lemma flipFin2_inj : Function.Injective flipFin2 :=
  flipFin2_involutive.injective

private lemma isInFamilyH_flip {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {s t : ℕ} {c : V → Fin 2}
    (hc : IsInFamilyH H c s t) : IsInFamilyH H (fun v ↦ flipFin2 (c v)) s t := by
  let c' : V → Fin 2 := fun v ↦ flipFin2 (c v)
  have hmono : H.monoEdges c' = H.monoEdges c := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_monoEdges, c', flipFin2_inj.eq_iff]
  have hmiss : missingCrossEdges H c' = missingCrossEdges H c := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [mk'_mem_missingCrossEdges_iff, c', ne_eq, flipFin2_inj.eq_iff]
  have hcev : classEdgeVertices H c' = classEdgeVertices H c := by
    ext v
    simp only [mem_classEdgeVertices_iff, hmono]
  refine ⟨hc.edge_card, hmono ▸ hc.classEdges_card, hmono ▸ hc.classEdges_matching,
    hmiss ▸ hc.missingCrossEdges_le, ?_, ?_⟩
  · intro u v huv
    rw [hcev]
    exact hc.missing_incident_classEdge u v (hmiss ▸ huv)
  · intro hnot u v huv
    have hnot' : ¬ ∃ i : Fin 2, ∀ x y : V, s(x, y) ∈ H.monoEdges c → c x = i := by
      rintro ⟨i, hi⟩
      refine hnot ⟨flipFin2 i, fun x y hxy ↦ ?_⟩
      rw [hmono] at hxy
      exact congrArg flipFin2 (hi x y hxy)
    rw [hcev]
    exact hc.missing_both_incident_if_mixed hnot' u v (hmiss ▸ huv)

private lemma card_part_zero_add_one {V : Type*} [Fintype V] (c : V → Fin 2) :
    #(Finset.univ.filter fun v : V ↦ c v = 0) +
        #(Finset.univ.filter fun v : V ↦ c v = 1) = Fintype.card V := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset V)) (fun v ↦ c v = 0)
  have hnot : (Finset.univ.filter fun v : V ↦ ¬ c v = 0) =
      Finset.univ.filter fun v : V ↦ c v = 1 := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases fin2_eq_zero_or_one (c v) with h | h <;> simp [h]
  rwa [hnot, Finset.card_univ] at hsplit

private lemma card_edgeFinset_completeMultipartite_fin2 {V : Type*} [Fintype V] (c : V → Fin 2) :
    #(completeMultipartite c).edgeFinset =
      #(Finset.univ.filter fun v : V ↦ c v = 0) *
        #(Finset.univ.filter fun v : V ↦ c v = 1) := by
  have h2 := two_mul_card_edgeFinset_completeMultipartite c
  rw [Fin.sum_univ_two] at h2
  set p := #(Finset.univ.filter fun v : V ↦ c v = 0)
  set q := #(Finset.univ.filter fun v : V ↦ c v = 1)
  have hpq : p + q = Fintype.card V := card_part_zero_add_one c
  have hsq : p ^ 2 + q ^ 2 ≤ (Fintype.card V) ^ 2 := by nlinarith
  have hid : 2 * (p * q) = (Fintype.card V) ^ 2 - (p ^ 2 + q ^ 2) := by
    zify [hpq, hsq]
    rw [← hpq]
    push_cast
    ring
  omega

private lemma card_missingCrossEdges_eq_alphaOffset {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {s t : ℕ} {c : V → Fin 2}
    (hc : IsInFamilyH H c s t)
    (hle : #(Finset.univ.filter fun v : V ↦ c v = 1) ≤
      #(Finset.univ.filter fun v : V ↦ c v = 0)) :
    let n := Fintype.card V
    let a := #(Finset.univ.filter fun v : V ↦ c v = 0) - (n + 1) / 2
    #(Finset.univ.filter fun v : V ↦ c v = 0) = (n + 1) / 2 + a ∧
      #(Finset.univ.filter fun v : V ↦ c v = 1) = n / 2 - a ∧
      a ≤ n / 2 ∧
      (#(missingCrossEdges H c) : ℤ) = alphaOffset n s t a := by
  dsimp only
  set n := Fintype.card V
  set a := #(Finset.univ.filter fun v : V ↦ c v = 0) - (n + 1) / 2
  have hsum : #(Finset.univ.filter fun v : V ↦ c v = 0) +
      #(Finset.univ.filter fun v : V ↦ c v = 1) = n := card_part_zero_add_one c
  have hp0 : #(Finset.univ.filter fun v : V ↦ c v = 0) = (n + 1) / 2 + a := by omega
  have hp1 : #(Finset.univ.filter fun v : V ↦ c v = 1) = n / 2 - a := by omega
  have ha_le : a ≤ n / 2 := by omega
  refine ⟨hp0, hp1, ha_le, ?_⟩
  have hadd := card_edgeFinset_add_card_missingCrossEdges H c
  have hedge := hc.edge_card
  rw [turanNumber_two] at hedge
  have hnat : n ^ 2 / 4 + t + #(missingCrossEdges H c) =
      ((n + 1) / 2 + a) * (n / 2 - a) + s := by
    rw [hedge, card_edgeFinset_completeMultipartite_fin2, hp0, hp1, hc.classEdges_card] at hadd
    exact hadd
  have hcast : ((n ^ 2 / 4 + t + #(missingCrossEdges H c) : ℕ) : ℤ) =
      (((n + 1) / 2 + a : ℕ) : ℤ) * ((n / 2 - a : ℕ) : ℤ) + (s : ℤ) := by
    exact_mod_cast hnat
  zify [ha_le] at hcast
  rw [alphaOffset_def]
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · have hne1 : n % 2 ≠ 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne1)]
    set k : ℤ := (n : ℤ) / 2
    have hn2 : (n : ℤ) = 2 * k := by omega
    have hdiv1 : ((n : ℤ) + 1) / 2 = k := by omega
    have hdiv2 : (n : ℤ) ^ 2 / 4 = k ^ 2 := by
      have hsq : (n : ℤ) ^ 2 = k ^ 2 * 4 := by rw [hn2]; ring
      rw [hsq]
      set q := k ^ 2
      omega
    rw [hdiv1, hdiv2] at hcast
    nlinarith
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
    set k : ℤ := (n : ℤ) / 2
    have hn2 : (n : ℤ) = 2 * k + 1 := by omega
    have hdiv1 : ((n : ℤ) + 1) / 2 = k + 1 := by omega
    have hdiv2 : (n : ℤ) ^ 2 / 4 = k * (k + 1) := by
      have hsq : (n : ℤ) ^ 2 = 1 + k * (k + 1) * 4 := by rw [hn2]; ring
      rw [hsq]
      set q := k * (k + 1)
      omega
    rw [hdiv1, hdiv2] at hcast
    nlinarith

/-! ### 2. Triangle Counting from Monochromatic Class-Edge Matchings -/

private lemma card_toFinset_of_mem_monoEdges {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Fin 2} {e : Sym2 V}
    (he : e ∈ H.monoEdges c) : e.toFinset.card = 2 := by
  induction e using Sym2.ind with | _ x y =>
  rw [SimpleGraph.mem_monoEdges] at he
  rw [Sym2.toFinset_mk_eq, Finset.card_pair he.1.ne]

private lemma eq_of_toFinset_eq_of_mem_monoEdges {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Fin 2} {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ H.monoEdges c) (ht : e₁.toFinset = e₂.toFinset) : e₁ = e₂ := by
  induction e₁ using Sym2.ind with | _ x y =>
  rw [SimpleGraph.mem_monoEdges] at he₁
  have hx : x ∈ e₂ := Sym2.mem_toFinset.mp (ht ▸ (by simp : x ∈ s(x, y).toFinset))
  have hy : y ∈ e₂ := Sym2.mem_toFinset.mp (ht ▸ (by simp : y ∈ s(x, y).toFinset))
  induction e₂ using Sym2.ind with | _ a b =>
  simp only [Sym2.mem_iff, Sym2.eq_iff] at hx hy ⊢
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl he₁.1.ne
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl he₁.1.ne

private lemma exists_missing_of_not_mem_cliqueFinset {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Fin 2} {k₀ k₁ : Fin 2} (hk : k₀ ≠ k₁)
    {e : Sym2 V} (he : e ∈ H.monoEdges c) (he_col : ∀ w ∈ e, c w = k₀)
    {v : V} (hv_col : c v = k₁) (hncl : insert v e.toFinset ∉ H.cliqueFinset 3) :
    ∃ w ∈ e, ¬ H.Adj w v := by
  by_contra! hadj
  apply hncl
  rw [mem_cliqueFinset_iff]
  induction e using Sym2.ind with | _ x y =>
  rw [SimpleGraph.mem_monoEdges] at he
  have hvx : v ≠ x := fun h ↦ hk ((he_col x (by simp)).symm.trans (h ▸ hv_col))
  have hvy : v ≠ y := fun h ↦ hk ((he_col y (by simp)).symm.trans (h ▸ hv_col))
  have hv_nmem : v ∉ s(x, y).toFinset := by
    rw [Sym2.mem_toFinset]
    intro h
    rcases Sym2.mem_iff.mp h with rfl | rfl <;> contradiction
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_insert, Sym2.mem_toFinset] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact (hadj b hb).symm
    · exact hadj a ha
    · rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with rfl | rfl
      · exact absurd rfl hab
      · exact he.1
      · exact he.1.symm
      · exact absurd rfl hab
  · rw [Finset.card_insert_of_notMem hv_nmem, Sym2.toFinset_mk_eq, Finset.card_pair he.1.ne]

private lemma card_cliques_of_monoEdges {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : V → Fin 2)
    (hmatch : ∀ e₁ ∈ H.monoEdges c, ∀ e₂ ∈ H.monoEdges c,
      e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset)
    {k₀ k₁ : Fin 2} (hk : k₀ ≠ k₁) :
    ((H.monoEdges c).filter fun e ↦ ∀ v ∈ e, c v = k₀).card *
        (Finset.univ.filter fun v : V ↦ c v = k₁).card ≤
      ((H.cliqueFinset 3).filter fun C ↦ (C.filter fun v ↦ c v = k₀).card = 2).card +
        #(missingCrossEdges H c) := by
  classical
  set Ek := (H.monoEdges c).filter fun e ↦ ∀ v ∈ e, c v = k₀
  set Pk := Finset.univ.filter fun v : V ↦ c v = k₁
  let P := Ek ×ˢ Pk
  let mkTri : Sym2 V × V → Finset V := fun p ↦ insert p.2 p.1.toFinset
  let Good := P.filter fun p ↦ mkTri p ∈ H.cliqueFinset 3
  let Bad := P.filter fun p ↦ mkTri p ∉ H.cliqueFinset 3
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := P) (fun p ↦ mkTri p ∈ H.cliqueFinset 3)
  have hP_card : P.card = Ek.card * Pk.card := Finset.card_product Ek Pk
  have hfilt0 : ∀ p ∈ P, (mkTri p).filter (fun v ↦ c v = k₀) = p.1.toFinset := by
    intro p hp
    rw [Finset.mem_product] at hp
    have he_col : ∀ w ∈ p.1, c w = k₀ := (Finset.mem_filter.mp hp.1).2
    have hv_col : c p.2 = k₁ := (Finset.mem_filter.mp hp.2).2
    ext w
    simp only [mkTri, Finset.mem_filter, Finset.mem_insert, Sym2.mem_toFinset]
    constructor
    · rintro ⟨rfl | hw, hcw⟩
      · exact absurd (hv_col.symm.trans hcw) hk.symm
      · exact hw
    · intro hw
      exact ⟨Or.inr hw, he_col w hw⟩
  have hfilt1 : ∀ p ∈ P, (mkTri p).filter (fun v ↦ c v = k₁) = {p.2} := by
    intro p hp
    rw [Finset.mem_product] at hp
    have he_col : ∀ w ∈ p.1, c w = k₀ := (Finset.mem_filter.mp hp.1).2
    have hv_col : c p.2 = k₁ := (Finset.mem_filter.mp hp.2).2
    ext w
    simp only [mkTri, Finset.mem_filter, Finset.mem_insert, Sym2.mem_toFinset,
      Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hw, hcw⟩
      · rfl
      · exact absurd ((he_col w hw).symm.trans hcw) hk
    · rintro rfl
      exact ⟨Or.inl rfl, hv_col⟩
  have hGood_le :
      Good.card ≤
        ((H.cliqueFinset 3).filter fun C ↦ (C.filter fun v ↦ c v = k₀).card = 2).card := by
    refine Finset.card_le_card_of_injOn mkTri ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
      have he_mono : p.1 ∈ H.monoEdges c :=
        (Finset.mem_filter.mp (Finset.mem_product.mp hp.1).1).1
      refine ⟨hp.2, ?_⟩
      rw [hfilt0 p hp.1, card_toFinset_of_mem_monoEdges he_mono]
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      have he₁ : p₁.1 ∈ H.monoEdges c :=
        (Finset.mem_filter.mp (Finset.mem_product.mp hp₁.1).1).1
      have h0 : p₁.1.toFinset = p₂.1.toFinset := by
        rw [← hfilt0 p₁ hp₁.1, ← hfilt0 p₂ hp₂.1, heq]
      have h1 : ({p₁.2} : Finset V) = {p₂.2} := by
        rw [← hfilt1 p₁ hp₁.1, ← hfilt1 p₂ hp₂.1, heq]
      exact Prod.ext (eq_of_toFinset_eq_of_mem_monoEdges he₁ h0)
        (Finset.singleton_injective h1)
  have hBad_ex : ∀ p ∈ Bad, ∃ w ∈ p.1, ¬ H.Adj w p.2 := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact exists_missing_of_not_mem_cliqueFinset hk
      (Finset.mem_filter.mp hp.1.1).1 (Finset.mem_filter.mp hp.1.1).2
      (Finset.mem_filter.mp hp.1.2).2 hp.2
  let f : Sym2 V × V → Sym2 V := fun p ↦
    if h : ∃ w ∈ p.1, ¬ H.Adj w p.2 then s(Classical.choose h, p.2) else s(p.2, p.2)
  have hBad_le : Bad.card ≤ #(missingCrossEdges H c) := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro p hp
      rw [Finset.mem_coe] at hp ⊢
      have hex := hBad_ex p hp
      simp only [f, hex, ↓reduceDIte, mk'_mem_missingCrossEdges_iff]
      rw [Finset.mem_filter, Finset.mem_product] at hp
      have hw := Classical.choose_spec hex
      have hcw : c (Classical.choose hex) = k₀ :=
        (Finset.mem_filter.mp hp.1.1).2 _ hw.1
      have hcv : c p.2 = k₁ := (Finset.mem_filter.mp hp.1.2).2
      exact ⟨by rw [hcw, hcv]; exact hk, hw.2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe] at hp₁ hp₂
      have hex₁ := hBad_ex p₁ hp₁
      have hex₂ := hBad_ex p₂ hp₂
      simp only [f, hex₁, hex₂, ↓reduceDIte, Sym2.eq_iff] at heq
      rw [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      have hw₁ := Classical.choose_spec hex₁
      have hw₂ := Classical.choose_spec hex₂
      have hcw₁ : c (Classical.choose hex₁) = k₀ :=
        (Finset.mem_filter.mp hp₁.1.1).2 _ hw₁.1
      have hcv₂ : c p₂.2 = k₁ := (Finset.mem_filter.mp hp₂.1.2).2
      rcases heq with ⟨hw_eq, hv_eq⟩ | ⟨hwv, -⟩
      · have he₁ : p₁.1 ∈ H.monoEdges c := (Finset.mem_filter.mp hp₁.1.1).1
        have he₂ : p₂.1 ∈ H.monoEdges c := (Finset.mem_filter.mp hp₂.1.1).1
        have he_eq : p₁.1 = p₂.1 := by
          by_contra hne
          exact Finset.disjoint_left.mp (hmatch p₁.1 he₁ p₂.1 he₂ hne)
            (Sym2.mem_toFinset.mpr hw₁.1) (Sym2.mem_toFinset.mpr (hw_eq ▸ hw₂.1))
        exact Prod.ext he_eq hv_eq
      · exact absurd (hcw₁.symm.trans (hwv ▸ hcv₂)) hk
  change Good.card + Bad.card = P.card at hsplit
  omega

private lemma familyH_card_cliqueFinset_ge_of_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {s t : ℕ}
    {c : V → Fin 2} (hc : IsInFamilyH H c s t)
    (hle : #(Finset.univ.filter fun v : V ↦ c v = 1) ≤
      #(Finset.univ.filter fun v : V ↦ c v = 0)) :
    min (minG1Triangles (Fintype.card V) s t) (minG2Triangles (Fintype.card V) s t) ≤
      (#(H.cliqueFinset 3) : ℤ) := by
  set n := Fintype.card V
  set a := #(Finset.univ.filter fun v : V ↦ c v = 0) - (n + 1) / 2
  obtain ⟨hp0, hp1, ha_le, hmiss_eq⟩ := card_missingCrossEdges_eq_alphaOffset H hc hle
  change #(Finset.univ.filter fun v : V ↦ c v = 0) = (n + 1) / 2 + a at hp0
  change #(Finset.univ.filter fun v : V ↦ c v = 1) = n / 2 - a at hp1
  change a ≤ n / 2 at ha_le
  change (#(missingCrossEdges H c) : ℤ) = alphaOffset n s t a at hmiss_eq
  have hα_nn : 0 ≤ alphaOffset n s t a := by
    rw [← hmiss_eq]
    exact Int.natCast_nonneg _
  let EA := (H.monoEdges c).filter fun e ↦ ∀ v ∈ e, c v = 0
  let EB := (H.monoEdges c).filter fun e ↦ ∀ v ∈ e, c v = 1
  have hE_disj : Disjoint EA EB := by
    rw [Finset.disjoint_left]
    intro e heA heB
    induction e using Sym2.ind with | _ u v =>
    have h0 : c u = 0 := (Finset.mem_filter.mp heA).2 u (by simp)
    have h1 : c u = 1 := (Finset.mem_filter.mp heB).2 u (by simp)
    exact absurd (h0.symm.trans h1) (by decide)
  have hE_union : EA ∪ EB = H.monoEdges c := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [EA, EB, Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_monoEdges]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rintro ⟨hadj, hcol⟩
      rcases fin2_eq_zero_or_one (c u) with h0 | h1
      · refine Or.inl ⟨⟨hadj, hcol⟩, fun w hw ↦ ?_⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> [exact h0; exact hcol.symm.trans h0]
      · refine Or.inr ⟨⟨hadj, hcol⟩, fun w hw ↦ ?_⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> [exact h1; exact hcol.symm.trans h1]
  have hEA_EB : EA.card + EB.card = s := by
    rw [← Finset.card_union_of_disjoint hE_disj, hE_union, hc.classEdges_card]
  let S0 := (H.cliqueFinset 3).filter fun C ↦ (C.filter fun v ↦ c v = 0).card = 2
  let S1 := (H.cliqueFinset 3).filter fun C ↦ (C.filter fun v ↦ c v = 1).card = 2
  have hS_disj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro C h0 h1
    rw [Finset.mem_filter, mem_cliqueFinset_iff] at h0 h1
    have hd : Disjoint (C.filter fun v ↦ c v = 0) (C.filter fun v ↦ c v = 1) := by
      rw [Finset.disjoint_left]
      intro v hv0 hv1
      have h0' : c v = 0 := (Finset.mem_filter.mp hv0).2
      have h1' : c v = 1 := (Finset.mem_filter.mp hv1).2
      exact absurd (h0'.symm.trans h1') (by decide)
    have hsub : (C.filter fun v ↦ c v = 0) ∪ (C.filter fun v ↦ c v = 1) ⊆ C :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, h0.2, h1.2, h0.1.card_eq] at hcard
    omega
  have hS_sum : S0.card + S1.card ≤ #(H.cliqueFinset 3) := by
    rw [← Finset.card_union_of_disjoint hS_disj]
    exact Finset.card_le_card
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hA := card_cliques_of_monoEdges H c hc.classEdges_matching (by decide : (0 : Fin 2) ≠ 1)
  have hB := card_cliques_of_monoEdges H c hc.classEdges_matching (by decide : (1 : Fin 2) ≠ 0)
  by_cases hEB : EB.card = 0
  · have hEA_s : EA.card = s := by omega
    have hS0_le : S0.card ≤ #(H.cliqueFinset 3) := Finset.card_le_card (Finset.filter_subset _ _)
    have hnat : s * (n / 2 - a) ≤ #(H.cliqueFinset 3) + #(missingCrossEdges H c) := by
      change EA.card * #(Finset.univ.filter fun v : V ↦ c v = 1) ≤
        S0.card + #(missingCrossEdges H c) at hA
      rw [hEA_s, hp1] at hA
      omega
    have hcast : (s : ℤ) * ((n / 2 - a : ℕ) : ℤ) ≤
        (#(H.cliqueFinset 3) : ℤ) + (#(missingCrossEdges H c) : ℤ) := by
      exact_mod_cast hnat
    zify [ha_le] at hcast
    rw [hmiss_eq] at hcast
    have hc2 : constr2Formula n s t a ≤ (#(H.cliqueFinset 3) : ℤ) := by
      rw [constr2Formula_def]
      push_cast
      linarith
    exact (min_le_right _ _).trans ((minG2Triangles_le hα_nn).trans hc2)
  · have hEB_pos : 1 ≤ EB.card := Nat.pos_of_ne_zero hEB
    have hnat : EA.card * #(Finset.univ.filter fun v : V ↦ c v = 1) +
        EB.card * #(Finset.univ.filter fun v : V ↦ c v = 0) ≤
        #(H.cliqueFinset 3) + 2 * #(missingCrossEdges H c) := by
      change EA.card * #(Finset.univ.filter fun v : V ↦ c v = 1) ≤
        S0.card + #(missingCrossEdges H c) at hA
      change EB.card * #(Finset.univ.filter fun v : V ↦ c v = 0) ≤
        S1.card + #(missingCrossEdges H c) at hB
      omega
    have hcast : (EA.card : ℤ) * (#(Finset.univ.filter fun v : V ↦ c v = 1) : ℤ) +
        (EB.card : ℤ) * (#(Finset.univ.filter fun v : V ↦ c v = 0) : ℤ) ≤
        (#(H.cliqueFinset 3) : ℤ) + 2 * (#(missingCrossEdges H c) : ℤ) := by
      exact_mod_cast hnat
    have hEB_z : (1 : ℤ) ≤ (EB.card : ℤ) := by exact_mod_cast hEB_pos
    have hEA_z : (EA.card : ℤ) + (EB.card : ℤ) = (s : ℤ) := by exact_mod_cast hEA_EB
    have hle_z : (#(Finset.univ.filter fun v : V ↦ c v = 1) : ℤ) ≤
        (#(Finset.univ.filter fun v : V ↦ c v = 0) : ℤ) := by exact_mod_cast hle
    have hprod : ((s : ℤ) - 1) * (#(Finset.univ.filter fun v : V ↦ c v = 1) : ℤ) +
        (#(Finset.univ.filter fun v : V ↦ c v = 0) : ℤ) ≤
        (EA.card : ℤ) * (#(Finset.univ.filter fun v : V ↦ c v = 1) : ℤ) +
          (EB.card : ℤ) * (#(Finset.univ.filter fun v : V ↦ c v = 0) : ℤ) := by
      nlinarith
    rw [hp0, hp1] at hprod hcast
    have hcomb : ((s : ℤ) - 1) * ((n / 2 - a : ℕ) : ℤ) + (((n + 1) / 2 + a : ℕ) : ℤ) ≤
        (#(H.cliqueFinset 3) : ℤ) + 2 * (#(missingCrossEdges H c) : ℤ) := hprod.trans hcast
    zify [ha_le] at hcomb
    rw [hmiss_eq] at hcomb
    have hc1 : constr1Formula n s t a ≤ (#(H.cliqueFinset 3) : ℤ) := by
      rw [constr1Formula_def]
      push_cast
      linarith
    exact (min_le_left _ _).trans ((minG1Triangles_le hα_nn).trans hc1)

private lemma familyH_card_cliqueFinset_ge {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {s t : ℕ}
    {c : V → Fin 2} (hc : IsInFamilyH H c s t) :
    min (minG1Triangles (Fintype.card V) s t) (minG2Triangles (Fintype.card V) s t) ≤
      (#(H.cliqueFinset 3) : ℤ) := by
  by_cases hle : #(Finset.univ.filter fun v : V ↦ c v = 1) ≤
      #(Finset.univ.filter fun v : V ↦ c v = 0)
  · exact familyH_card_cliqueFinset_ge_of_le H hc hle
  · have hsum : #(Finset.univ.filter fun v : V ↦ c v = 0) +
        #(Finset.univ.filter fun v : V ↦ c v = 1) = Fintype.card V := card_part_zero_add_one c
    have hpart0 : (Finset.univ.filter fun v : V ↦ flipFin2 (c v) = 0) =
        Finset.univ.filter fun v : V ↦ c v = 1 := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases fin2_eq_zero_or_one (c v) with h | h <;> simp [h, flipFin2]
    have hpart1 : (Finset.univ.filter fun v : V ↦ flipFin2 (c v) = 1) =
        Finset.univ.filter fun v : V ↦ c v = 0 := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases fin2_eq_zero_or_one (c v) with h | h <;> simp [h, flipFin2]
    have hle' : #(Finset.univ.filter fun v : V ↦ flipFin2 (c v) = 1) ≤
        #(Finset.univ.filter fun v : V ↦ flipFin2 (c v) = 0) := by
      rw [hpart0, hpart1]
      omega
    exact familyH_card_cliqueFinset_ge_of_le H (isInFamilyH_flip H hc) hle'

/-! ### 3. Main Triangle Theorem -/

/-- **Main triangle theorem** (, `Katona.tex:158-161, 276-308`): for
`0 < t < s` and sufficiently large `n`, every `n`-vertex graph `G` with `⌊n² / 4⌋ + t` edges and
`τ_3(G) ≥ s` contains at least `min (minG1Triangles n s t) (minG2Triangles n s t)` triangles. -/
theorem trianglemain (t s : ℕ) (ht : 0 < t) (hts : t < s) :
    ∃ N : ℕ, ∀ n ≥ N,
      ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Fintype.card V = n →
        #G.edgeFinset = n ^ 2 / 4 + t →
        s ≤ cliqueCoveringNumber G 3 →
        min (minG1Triangles n s t) (minG2Triangles n s t) ≤ (#(G.cliqueFinset 3) : ℤ) := by
  obtain ⟨N, hN⟩ := propositionmainclique 2 t s (by omega) ht hts
  refine ⟨N, fun n hn V _ _ G _ hcard hedge hcov ↦ ?_⟩
  rw [← turanNumber_two] at hedge
  obtain ⟨H, hHdec, hfam, hHclq⟩ := hN n hn V G hcard hedge hcov
  obtain ⟨c, hc⟩ := (familyH_def 2 s t H).mp hfam
  have hmin := @familyH_card_cliqueFinset_ge V _ _ H hHdec s t c hc
  rw [hcard] at hmin
  have hclq_z : (#(H.cliqueFinset 3) : ℤ) ≤ (#(G.cliqueFinset 3) : ℤ) := by exact_mod_cast hHclq
  exact hmin.trans hclq_z

/-! ### 4. Universal Comparison and Sharpness Witnesses (`Katona.tex:175`) -/

/-- For all `n` and `0 < t < s`, `minG2Triangles n s t ≤ minG1Triangles n s t`: either `a + 1` is
admissible for `G₂` with `constr2Formula n s t (a + 1) ≤ constr1Formula n s t a`, or `a` itself
already satisfies `constr2Formula n s t a ≤ constr1Formula n s t a`. -/
theorem minG2Triangles_le_minG1Triangles (n s t : ℕ) (ht : 0 < t) (hts : t < s) :
    minG2Triangles n s t ≤ minG1Triangles n s t := by
  let S := (Finset.range (s + 1)).filter fun a ↦ 0 ≤ alphaOffset n s t a
  have h0_mem : 0 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [alphaOffset_def]
    split_ifs <;> omega
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  have himg_ne : (S.image (constr1Formula n s t)).Nonempty := Finset.image_nonempty.mpr hS_ne
  obtain ⟨a, ha_mem, ha_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ himg_ne)
  have ha : 0 ≤ alphaOffset n s t a := (Finset.mem_filter.mp ha_mem).2
  have hmin1 : minG1Triangles n s t = constr1Formula n s t a := by
    rw [minG1Triangles_def]
    change (if h : S.Nonempty then (S.image (constr1Formula n s t)).min'
      (Finset.image_nonempty.mpr h) else 0) = constr1Formula n s t a
    split_ifs
    exact ha_eq.symm
  rw [hmin1]
  by_cases ha1 : 0 ≤ alphaOffset n s t (a + 1)
  · refine (minG2Triangles_le ha1).trans ?_
    rw [constr2Formula_def, constr1Formula_def, alphaOffset_def, alphaOffset_def]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1m
    · have hne : n % 2 ≠ 1 := by omega
      have hite : ∀ x : ℤ, (if n % 2 = 1 then x else 0) = 0 :=
        fun _ ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hne)
      rw [hite, hite]
      have hdiv0 : (n + 1) / 2 = n / 2 := by omega
      rw [hdiv0]
      push_cast
      nlinarith [sq_nonneg (a : ℤ)]
    · have hite : ∀ x : ℤ, (if n % 2 = 1 then x else 0) = x :=
        fun _ ↦ ite_eq_left_iff.mpr (fun h ↦ absurd h1m h)
      rw [hite, hite]
      have hdiv1 : (n + 1) / 2 = n / 2 + 1 := by omega
      rw [hdiv1]
      push_cast
      nlinarith [sq_nonneg (a : ℤ)]
  · refine (minG2Triangles_le ha).trans ?_
    rw [constr2Formula_def, constr1Formula_def, alphaOffset_def]
    rw [alphaOffset_def] at ha1
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1m
    · have hne : n % 2 ≠ 1 := by omega
      have hite : ∀ x : ℤ, (if n % 2 = 1 then x else 0) = 0 :=
        fun _ ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hne)
      rw [hite] at ha1 ⊢
      have hdiv0 : (n + 1) / 2 = n / 2 := by omega
      rw [hdiv0]
      push_cast at ha1 ⊢
      nlinarith [sq_nonneg (a : ℤ)]
    · have hite : ∀ x : ℤ, (if n % 2 = 1 then x else 0) = x :=
        fun _ ↦ ite_eq_left_iff.mpr (fun h ↦ absurd h1m h)
      rw [hite] at ha1 ⊢
      have hdiv1 : (n + 1) / 2 = n / 2 + 1 := by omega
      rw [hdiv1]
      push_cast at ha1 ⊢
      nlinarith [sq_nonneg (a : ℤ)]

/-- **Sharpness of Construction 1** (`Katona.tex:175`): for `s = 2`, `t = 1`, and even `n ≥ 12`,
`G₁(n, 2, 1, 0)` attains `min (minG1Triangles n 2 1) (minG2Triangles n 2 1) = n - 2`, matching
`minG1Triangles n 2 1 = minG2Triangles n 2 1` (note `G₂(n, 2, 1, 1)` also achieves `n - 2`). -/
theorem trianglemain_sharp_G1 (n : ℕ) (hn : 12 ≤ n) (heven : n % 2 = 0) :
    minG1Triangles n 2 1 = minG2Triangles n 2 1 ∧
      (#((graphG1 n 2 1 0).cliqueFinset 3) : ℤ) =
        min (minG1Triangles n 2 1) (minG2Triangles n 2 1) := by
  have hne : n % 2 ≠ 1 := by omega
  have hdiv : (n + 1) / 2 = n / 2 := by omega
  have h2n : 2 * ((n : ℤ) / 2) = (n : ℤ) := by omega
  have hα0 : alphaOffset n 2 1 0 = 1 := by
    rw [alphaOffset_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    norm_num
  have hα1 : alphaOffset n 2 1 1 = 0 := by
    rw [alphaOffset_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    norm_num
  have ha0 : 0 ≤ alphaOffset n 2 1 0 := by rw [hα0]; norm_num
  have ha1 : 0 ≤ alphaOffset n 2 1 1 := by rw [hα1]
  have hmin1_le : minG1Triangles n 2 1 ≤ (n : ℤ) - 2 := by
    have hle := minG1Triangles_le ha0
    rw [constr1Formula_def, hα0, hdiv] at hle
    push_cast at hle
    linarith
  have hmin1_ge : (n : ℤ) - 2 ≤ minG1Triangles n 2 1 := by
    rw [minG1Triangles_def]
    dsimp only
    split_ifs with hneS
    · apply Finset.le_min'
      rintro y hy
      obtain ⟨a, ha_mem, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_filter, Finset.mem_range, alphaOffset_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at ha_mem
      have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases ha_cases with rfl | rfl | rfl
      · rw [constr1Formula_def, hα0, hdiv]
        push_cast
        linarith
      · rw [constr1Formula_def, hα1, hdiv]
        push_cast
        linarith
      · norm_num at ha_mem
    · exfalso
      exact hneS ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ha0⟩⟩
  have hmin2_le : minG2Triangles n 2 1 ≤ (n : ℤ) - 2 := by
    have hle := minG2Triangles_le ha1
    rw [constr2Formula_def, hα1] at hle
    push_cast at hle
    linarith
  have hmin2_ge : (n : ℤ) - 2 ≤ minG2Triangles n 2 1 := by
    rw [minG2Triangles_def]
    dsimp only
    split_ifs with hneS
    · apply Finset.le_min'
      rintro y hy
      obtain ⟨a, ha_mem, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_filter, Finset.mem_range, alphaOffset_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at ha_mem
      have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases ha_cases with rfl | rfl | rfl
      · rw [constr2Formula_def, hα0]
        push_cast
        linarith
      · rw [constr2Formula_def, hα1]
        push_cast
        linarith
      · norm_num at ha_mem
    · exfalso
      exact hneS ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ha0⟩⟩
  have hmin1 : minG1Triangles n 2 1 = (n : ℤ) - 2 := le_antisymm hmin1_le hmin1_ge
  have hmin2 : minG2Triangles n 2 1 = (n : ℤ) - 2 := le_antisymm hmin2_le hmin2_ge
  have hclq := card_cliqueFinset_graphG1 n 2 1 0 (by omega) (by omega) ha0 (by omega)
  rw [constr1Formula_def, hα0, hdiv] at hclq
  push_cast at hclq
  have hclq_eq : (#((graphG1 n 2 1 0).cliqueFinset 3) : ℤ) = (n : ℤ) - 2 := by linarith
  rw [hmin1, hmin2, hclq_eq, min_self]
  exact ⟨rfl, rfl⟩

/-- **Sharpness of Construction 2** (`Katona.tex:175`): for `s = 5`, `t = 1`, and even `n ≥ 24`,
`G₂(n, 5, 1, 2)` attains `minG2Triangles n 5 1 = 5 * (n / 2) - 10 < 5 * (n / 2) - 9 =
  minG1Triangles n 5 1`. -/
theorem trianglemain_sharp_G2 (n : ℕ) (hn : 24 ≤ n) (heven : n % 2 = 0) :
    minG2Triangles n 5 1 < minG1Triangles n 5 1 ∧
      (#((graphG2 n 5 1 2).cliqueFinset 3) : ℤ) =
        min (minG1Triangles n 5 1) (minG2Triangles n 5 1) := by
  have hne : n % 2 ≠ 1 := by omega
  have hdiv : (n + 1) / 2 = n / 2 := by omega
  have hα0 : alphaOffset n 5 1 0 = 4 := by
    rw [alphaOffset_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    norm_num
  have hα1 : alphaOffset n 5 1 1 = 3 := by
    rw [alphaOffset_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    norm_num
  have hα2 : alphaOffset n 5 1 2 = 0 := by
    rw [alphaOffset_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    norm_num
  have ha0 : 0 ≤ alphaOffset n 5 1 0 := by rw [hα0]; norm_num
  have ha2 : 0 ≤ alphaOffset n 5 1 2 := by rw [hα2]
  have hmin1_ge : 5 * ((n : ℤ) / 2) - 9 ≤ minG1Triangles n 5 1 := by
    rw [minG1Triangles_def]
    dsimp only
    split_ifs with hneS
    · apply Finset.le_min'
      rintro y hy
      obtain ⟨a, ha_mem, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_filter, Finset.mem_range, alphaOffset_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at ha_mem
      have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
      rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [constr1Formula_def, hα0, hdiv]; push_cast; linarith
      · rw [constr1Formula_def, hα1, hdiv]; push_cast; linarith
      · rw [constr1Formula_def, hα2, hdiv]; push_cast; linarith
      · norm_num at ha_mem
      · norm_num at ha_mem
      · norm_num at ha_mem
    · exfalso
      exact hneS ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ha0⟩⟩
  have hmin2_le : minG2Triangles n 5 1 ≤ 5 * ((n : ℤ) / 2) - 10 := by
    have hle := minG2Triangles_le ha2
    rw [constr2Formula_def, hα2] at hle
    push_cast at hle
    linarith
  have hmin2_ge : 5 * ((n : ℤ) / 2) - 10 ≤ minG2Triangles n 5 1 := by
    rw [minG2Triangles_def]
    dsimp only
    split_ifs with hneS
    · apply Finset.le_min'
      rintro y hy
      obtain ⟨a, ha_mem, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_filter, Finset.mem_range, alphaOffset_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at ha_mem
      have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
      rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [constr2Formula_def, hα0]; push_cast; linarith
      · rw [constr2Formula_def, hα1]; push_cast; linarith
      · rw [constr2Formula_def, hα2]; push_cast; linarith
      · norm_num at ha_mem
      · norm_num at ha_mem
      · norm_num at ha_mem
    · exfalso
      exact hneS ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ha0⟩⟩
  have hmin2 : minG2Triangles n 5 1 = 5 * ((n : ℤ) / 2) - 10 :=
    le_antisymm hmin2_le hmin2_ge
  have hclq := card_cliqueFinset_graphG2 n 5 1 2 (by omega) (by omega) ha2 (by omega)
  rw [constr2Formula_def, hα2] at hclq
  push_cast at hclq
  have hclq_eq : (#((graphG2 n 5 1 2).cliqueFinset 3) : ℤ) =
      5 * ((n : ℤ) / 2) - 10 := by linarith
  have hlt : minG2Triangles n 5 1 < minG1Triangles n 5 1 := by linarith
  refine ⟨hlt, ?_⟩
  rw [hclq_eq, ← hmin2, min_eq_right hlt.le]

/-! ### 5. Unconditional Non-Vacuity Witness (`trianglemain_nonvacuous`) -/

/-- Unconditional non-vacuity witness for `trianglemain`: for every `0 < t < s` and `n ≥ 4 * s + 4`,
`G₁(n, s, t, 0)` is an `n`-vertex graph with `⌊n² / 4⌋ + t` edges and `τ_3(G₁) ≥ s`. -/
theorem trianglemain_nonvacuous (t s : ℕ) (ht : 0 < t) (hts : t < s) :
    ∃ N : ℕ, ∀ n ≥ N,
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        Fintype.card (Fin n) = n ∧
        #G.edgeFinset = n ^ 2 / 4 + t ∧
        s ≤ cliqueCoveringNumber G 3 := by
  refine ⟨4 * s + 4, fun n hn ↦ ?_⟩
  have ha0 : 0 ≤ alphaOffset n s t 0 := by
    rw [alphaOffset_def]
    split_ifs <;> omega
  exact ⟨graphG1 n s t 0, inferInstance, Fintype.card_fin n,
    card_edgeFinset_graphG1 n s t 0 ht hts ha0 hn,
    (cliqueCoveringNumber_graphG1 n s t 0 ht hts ha0 hn).ge⟩

end Papers.arxiv_2003_12917
