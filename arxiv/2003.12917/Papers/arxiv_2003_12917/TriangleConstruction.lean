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

import Papers.arxiv_2003_12917.StructureHelpers
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Extremal Constructions `G₁`, `G₂` and Refutation of Conjecture 1 (`arXiv:2003.12917`)

Exact edge counts, 3-clique covering numbers, and triangle counts for Constructions 1 and 2
(`graphG1`, `graphG2`, `Katona.tex:129-157`), together with the refutation of Conjecture 1
(, `Katona.tex:120-127`) via `G₂(n, 5, 1, 2)` for even `n ≥ 24`.
-/

public section

namespace Papers.arxiv_2003_12917

open Finset SimpleGraph

/-! ### Shared Bipartite Partition and Arithmetic Helpers -/

private def c12 (n a : ℕ) (i : Fin n) : Fin 2 :=
  if i.1 < (n + 1) / 2 + a then 0 else 1

private lemma a_lt_s {n s t a : ℕ} (ht : 0 < t) (ha : 0 ≤ alphaOffset n s t a) : a < s := by
  rw [alphaOffset_def] at ha
  have h1 : (a : ℤ) ^ 2 ≤ (s : ℤ) - t - if n % 2 = 1 then (a : ℤ) else 0 := by linarith
  have h2 : (a : ℤ) ^ 2 ≤ (s : ℤ) - 1 := by
    have : 0 ≤ (if n % 2 = 1 then (a : ℤ) else 0) := by split_ifs <;> positivity
    omega
  have h3 : a * a < s := by exact_mod_cast (by nlinarith : (a : ℤ) * a < s)
  exact (Nat.le_mul_self a).trans_lt h3

private lemma alphaOffset_lt_s {n s t a : ℕ} (ht : 0 < t) (ha : 0 ≤ alphaOffset n s t a) :
    (alphaOffset n s t a).toNat < s := by
  rw [alphaOffset_def] at ha ⊢
  have h0 : 0 ≤ (a : ℤ) ^ 2 := sq_nonneg _
  have h1 : 0 ≤ (if n % 2 = 1 then (a : ℤ) else 0) := by split_ifs <;> positivity
  omega

private lemma c12_eq_zero_iff {n a : ℕ} (i : Fin n) :
    c12 n a i = 0 ↔ i.1 < (n + 1) / 2 + a := by
  unfold c12
  split_ifs with h <;> simp [h]

private lemma c12_eq_one_iff {n a : ℕ} (i : Fin n) :
    c12 n a i = 1 ↔ (n + 1) / 2 + a ≤ i.1 := by
  unfold c12
  split_ifs with h
  · simp [Nat.not_le.mpr h]
  · simp [Nat.le_of_not_lt h]

private lemma c12_eq_zero_or_one (n a : ℕ) (i : Fin n) : c12 n a i = 0 ∨ c12 n a i = 1 := by
  unfold c12
  split_ifs <;> simp

private lemma ne_of_c12_ne {n a : ℕ} {i j : Fin n} (hi : c12 n a i = 0) (hj : c12 n a j = 1) :
    i ≠ j := fun h ↦ absurd ((congrArg (c12 n a) h).symm.trans hi |>.symm.trans hj) (by decide)

private lemma card_part0_c12 {n s t a : ℕ} (ht : 0 < t) (ha : 0 ≤ alphaOffset n s t a)
    (hn : 4 * s + 4 ≤ n) :
    #(Finset.univ.filter fun v : Fin n ↦ c12 n a v = 0) = (n + 1) / 2 + a := by
  have has : a < s := a_lt_s ht ha
  have hle : (n + 1) / 2 + a ≤ n := by omega
  rw [← Finset.card_range ((n + 1) / 2 + a)]
  refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
  · intro v hv
    exact Finset.mem_range.mpr ((c12_eq_zero_iff v).mp (Finset.mem_filter.mp hv).2)
  · intro _ _ _ _ heq
    exact Fin.ext heq
  · intro m hm
    have hm_lt : m < (n + 1) / 2 + a := Finset.mem_range.mp hm
    exact ⟨⟨m, hm_lt.trans_le hle⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (c12_eq_zero_iff _).mpr hm_lt⟩, rfl⟩

private lemma card_part1_c12 {n s t a : ℕ} (ht : 0 < t) (ha : 0 ≤ alphaOffset n s t a)
    (hn : 4 * s + 4 ≤ n) :
    #(Finset.univ.filter fun v : Fin n ↦ c12 n a v = 1) = n / 2 - a := by
  have h0 := card_part0_c12 ht ha hn
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun v ↦ c12 n a v = 0)
  have hnot : (Finset.univ.filter fun v : Fin n ↦ ¬ c12 n a v = 0) =
      Finset.univ.filter fun v : Fin n ↦ c12 n a v = 1 := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases c12_eq_zero_or_one n a v with h | h <;> simp [h]
  rw [hnot, Finset.card_univ, Fintype.card_fin] at hsplit
  omega

private lemma card_edgeFinset_completeMultipartite_c12 {n s t a : ℕ} (ht : 0 < t)
    (ha : 0 ≤ alphaOffset n s t a) (hn : 4 * s + 4 ≤ n) :
    #(completeMultipartite (c12 n a)).edgeFinset =
      ((n + 1) / 2 + a) * (n / 2 - a) := by
  have h2 := two_mul_card_edgeFinset_completeMultipartite (c12 n a)
  rw [Fintype.card_fin, Fin.sum_univ_two, card_part0_c12 ht ha hn, card_part1_c12 ht ha hn] at h2
  set p := (n + 1) / 2 + a
  set q := n / 2 - a
  have has : a < s := a_lt_s ht ha
  have hpq : p + q = n := by omega
  have hsq : p ^ 2 + q ^ 2 ≤ n ^ 2 := by nlinarith
  have hid : 2 * (p * q) = n ^ 2 - (p ^ 2 + q ^ 2) := by
    zify [hpq, hsq]
    rw [← hpq]
    push_cast
    ring
  omega

private lemma completeMultipartite_c12_arith (n s t a : ℕ) :
    (((n + 1) / 2 + a) * (n / 2 - a) : ℤ) + (s : ℤ) - alphaOffset n s t a =
      (n ^ 2 / 4 + t : ℕ) := by
  rw [alphaOffset_def]
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · have hne1 : n % 2 ≠ 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne1)]
    push_cast
    set k : ℤ := (n : ℤ) / 2
    have hn2 : (n : ℤ) = 2 * k := by omega
    have hdiv1 : ((n : ℤ) + 1) / 2 = k := by omega
    have hdiv2 : (n : ℤ) ^ 2 / 4 = k ^ 2 := by
      have hsq : (n : ℤ) ^ 2 = k ^ 2 * 4 := by rw [hn2]; ring
      rw [hsq]
      set q := k ^ 2
      omega
    rw [hdiv1, hdiv2]
    ring
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
    push_cast
    set k : ℤ := (n : ℤ) / 2
    have hn2 : (n : ℤ) = 2 * k + 1 := by omega
    have hdiv1 : ((n : ℤ) + 1) / 2 = k + 1 := by omega
    have hdiv2 : (n : ℤ) ^ 2 / 4 = k * (k + 1) := by
      have hsq : (n : ℤ) ^ 2 = 1 + k * (k + 1) * 4 := by rw [hn2]; ring
      rw [hsq]
      set q := k * (k + 1)
      omega
    rw [hdiv1, hdiv2]
    ring

private lemma edgeFinset_arith {n s t a e m : ℕ} (ht : 0 < t)
    (ha : 0 ≤ alphaOffset n s t a) (hn : 4 * s + 4 ≤ n)
    (h1 : e + (alphaOffset n s t a).toNat = ((n + 1) / 2 + a) * (n / 2 - a) + s)
    (h2 : e + m = ((n + 1) / 2 + a) * (n / 2 - a) + s) : e = n ^ 2 / 4 + t := by
  have h3 := completeMultipartite_c12_arith n s t a
  have hto : ((alphaOffset n s t a).toNat : ℤ) = alphaOffset n s t a := Int.toNat_of_nonneg ha
  have h1z : (e : ℤ) + ((alphaOffset n s t a).toNat : ℤ) =
      (((n + 1) / 2 + a : ℕ) : ℤ) * ((n / 2 - a : ℕ) : ℤ) + (s : ℤ) := by
    exact_mod_cast h1
  have has : a < s := a_lt_s ht ha
  have hle1 : a ≤ n / 2 := by omega
  zify [hle1] at h1z
  rw [hto] at h1z
  omega

private lemma adj_of_div_two_eq {n : ℕ} {i j : Fin n} (hne : i ≠ j) (h : i.1 / 2 = j.1 / 2) :
    s(i, j) = s(⟨2 * (i.1 / 2), by omega⟩, ⟨2 * (i.1 / 2) + 1, by omega⟩) := by
  have hne' : i.1 ≠ j.1 := fun h' ↦ hne (Fin.ext h')
  have hi : i.1 = 2 * (i.1 / 2) ∨ i.1 = 2 * (i.1 / 2) + 1 := by omega
  have hj : j.1 = 2 * (i.1 / 2) ∨ j.1 = 2 * (i.1 / 2) + 1 := by omega
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact absurd (hi.trans hj.symm) hne'
  · exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext hi, Fin.ext hj⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext hi, Fin.ext hj⟩)
  · exact absurd (hi.trans hj.symm) hne'

private lemma le_coveringNumber_of_disjoint_cliques {V : Type*} [Finite V] (G : SimpleGraph V)
    (r s : ℕ) (hr : 1 ≤ r) (f : Fin s → Finset V) (hf : ∀ k : Fin s, G.IsNClique r (f k))
    (hdisj : ∀ k₁ k₂ : Fin s, k₁ ≠ k₂ → Disjoint (f k₁) (f k₂)) :
    s ≤ cliqueCoveringNumber G r := by
  classical
  rw [le_cliqueCoveringNumber_iff G hr]
  intro S hS
  have hne : ∀ k : Fin s, (f k ∩ S).Nonempty := fun k ↦
    (isCliqueCoveringSet_iff_inter_nonempty G r S).mp hS (f k) (hf k)
  let g : Fin s → S := fun k ↦ ⟨(hne k).choose, (Finset.mem_inter.mp (hne k).choose_spec).2⟩
  have hinj : Function.Injective g := by
    intro k₁ k₂ heq
    by_contra hne_k
    have hmem1 : (g k₁).1 ∈ f k₁ := (Finset.mem_inter.mp (hne k₁).choose_spec).1
    have hmem2 : (g k₂).1 ∈ f k₂ := (Finset.mem_inter.mp (hne k₂).choose_spec).1
    have hval : (g k₁).1 = (g k₂).1 := congrArg Subtype.val heq
    exact Finset.disjoint_left.mp (hdisj k₁ k₂ hne_k) hmem1 (hval ▸ hmem2)
  calc s = Fintype.card (Fin s) := (Fintype.card_fin s).symm
    _ ≤ Fintype.card S := Fintype.card_le_of_injective g hinj
    _ = S.card := Fintype.card_coe S

private lemma filter_c12_not_zero_eq_one {n a : ℕ} (C : Finset (Fin n)) :
    C.filter (fun v ↦ ¬ c12 n a v = 0) = C.filter (fun v ↦ c12 n a v = 1) := by
  ext v
  simp only [Finset.mem_filter]
  rcases c12_eq_zero_or_one n a v with h | h <;> simp [h]

/-! ### Unified Helpers for `G₁` and `G₂` -/

private lemma card_missingCrossEdges_of_crossAdj {n s t a : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (ht : 0 < t) (ha : 0 ≤ alphaOffset n s t a) (hn : 4 * s + 4 ≤ n)
    (hAB : ∀ i j : Fin n, c12 n a i = 0 → c12 n a j = 1 →
      (G.Adj i j ↔ ¬ (j.1 = (n + 1) / 2 + a ∧ i.1 < 2 * (alphaOffset n s t a).toNat ∧
        i.1 % 2 = 0))) :
    #(missingCrossEdges G (c12 n a)) = (alphaOffset n s t a).toNat := by
  set α := (alphaOffset n s t a).toNat
  have hα_lt : α < s := alphaOffset_lt_s ht ha
  have has : a < s := a_lt_s ht ha
  have ha0 : (n + 1) / 2 + a < n := by omega
  let u0 : Fin n := ⟨(n + 1) / 2 + a, ha0⟩
  let g : Fin α → Sym2 (Fin n) := fun k ↦ s(⟨2 * k.1, by omega⟩, u0)
  have hmem : ∀ k : Fin α, g k ∈ missingCrossEdges G (c12 n a) := by
    intro k
    rw [mk'_mem_missingCrossEdges_iff]
    have hkA : 2 * k.1 < (n + 1) / 2 + a := by omega
    have hx0 : c12 n a ⟨2 * k.1, by omega⟩ = 0 := (c12_eq_zero_iff _).mpr hkA
    have hu1 : c12 n a u0 = 1 := (c12_eq_one_iff _).mpr (by simp [u0])
    refine ⟨by rw [hx0, hu1]; decide, ?_⟩
    rw [hAB _ _ hx0 hu1]
    simp [u0]
  have hsurj : ∀ e ∈ missingCrossEdges G (c12 n a), ∃ k : Fin α, g k = e := by
    intro e he
    induction e using Sym2.ind with | _ i j =>
    rw [mk'_mem_missingCrossEdges_iff] at he
    rcases he with ⟨hc, hnadj⟩
    rcases c12_eq_zero_or_one n a i with hi | hi <;> rcases c12_eq_zero_or_one n a j with hj | hj
    · exact absurd (hi.trans hj.symm) hc
    · rw [hAB i j hi hj, not_not] at hnadj
      refine ⟨⟨i.1 / 2, by omega⟩,
        Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext (by dsimp; omega), Fin.ext hnadj.1.symm⟩)⟩
    · have hnadj' : ¬ G.Adj j i := fun h ↦ hnadj h.symm
      rw [hAB j i hj hi, not_not] at hnadj'
      refine ⟨⟨j.1 / 2, by omega⟩,
        Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (by dsimp; omega), Fin.ext hnadj'.1.symm⟩)⟩
    · exact absurd (hi.trans hj.symm) hc
  have hinj : Function.Injective g := by
    intro k₁ k₂ heq
    simp only [g, Sym2.eq_iff] at heq
    have hlt1 : 2 * k₁.1 < (n + 1) / 2 + a := by omega
    have hlt2 : 2 * k₂.1 < (n + 1) / 2 + a := by omega
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · have := congrArg Fin.val h1; dsimp at this; exact Fin.ext (by omega)
    · have := congrArg Fin.val h1; simp [u0] at this; omega
  exact ((Fintype.card_fin α).symm.trans (Finset.card_bij (fun k _ ↦ g k) (fun k _ ↦ hmem k)
    (fun k₁ _ k₂ _ h ↦ hinj h)
    (fun e he ↦ let ⟨k, hk⟩ := hsurj e he; ⟨k, Finset.mem_univ k, hk⟩))).symm

private lemma card_monoEdgesA_of_adj {n s t a m : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (ht : 0 < t) (ha : 0 ≤ alphaOffset n s t a) (hn : 4 * s + 4 ≤ n)
    (hms : m ≤ s)
    (hAA : ∀ i j : Fin n, c12 n a i = 0 → c12 n a j = 0 →
      (G.Adj i j ↔ i ≠ j ∧ i.1 / 2 = j.1 / 2 ∧ i.1 / 2 < m)) :
    #((G.monoEdges (c12 n a)).filter fun e ↦ ∀ v ∈ e, c12 n a v = 0) = m := by
  have has : a < s := a_lt_s ht ha
  let f : Fin m → Sym2 (Fin n) := fun k ↦
    have hk1 : 2 * k.1 + 1 < n := by omega
    s(⟨2 * k.1, by omega⟩, ⟨2 * k.1 + 1, hk1⟩)
  have hmem : ∀ k : Fin m,
      f k ∈ (G.monoEdges (c12 n a)).filter (fun e ↦ ∀ v ∈ e, c12 n a v = 0) := by
    intro k
    have hkA : 2 * k.1 + 1 < (n + 1) / 2 + a := by omega
    have hx0 : c12 n a ⟨2 * k.1, by omega⟩ = 0 := (c12_eq_zero_iff _).mpr (by dsimp; omega)
    have hy0 : c12 n a ⟨2 * k.1 + 1, by omega⟩ = 0 := (c12_eq_zero_iff _).mpr hkA
    refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_monoEdges.mpr ⟨?_, hx0.trans hy0.symm⟩, ?_⟩
    · rw [hAA _ _ hx0 hy0]
      refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, ?_, ?_⟩ <;>
        dsimp <;> omega
    · intro v hv
      rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
  have hsurj : ∀ e ∈ (G.monoEdges (c12 n a)).filter (fun e ↦ ∀ v ∈ e, c12 n a v = 0),
      ∃ k : Fin m, f k = e := by
    intro e he
    induction e using Sym2.ind with | _ i j =>
    rw [Finset.mem_filter, SimpleGraph.mem_monoEdges] at he
    have hi0 : c12 n a i = 0 := he.2 i (by simp)
    have hj0 : c12 n a j = 0 := he.2 j (by simp)
    obtain ⟨hne, hdiv, hlt⟩ := (hAA i j hi0 hj0).mp he.1.1
    exact ⟨⟨i.1 / 2, hlt⟩, (adj_of_div_two_eq hne hdiv).symm⟩
  have hinj : Function.Injective f := by
    intro k₁ k₂ heq
    simp only [f, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      have := congrArg Fin.val h1 <;> dsimp at this <;> exact Fin.ext (by omega)
  exact ((Fintype.card_fin m).symm.trans (Finset.card_bij (fun k _ ↦ f k) (fun k _ ↦ hmem k)
    (fun k₁ _ k₂ _ h ↦ hinj h)
    (fun e he ↦ let ⟨k, hk⟩ := hsurj e he; ⟨k, Finset.mem_univ k, hk⟩))).symm

private lemma disjoint_typeA_triangles {n s t a m : ℕ} (G : SimpleGraph (Fin n))
    (ht : 0 < t) (ha : 0 ≤ alphaOffset n s t a) (hn : 4 * s + 4 ≤ n) (hms : m ≤ s)
    (hAA : ∀ i j : Fin n, c12 n a i = 0 → c12 n a j = 0 →
      (G.Adj i j ↔ i ≠ j ∧ i.1 / 2 = j.1 / 2 ∧ i.1 / 2 < m))
    (hAB : ∀ i j : Fin n, c12 n a i = 0 → c12 n a j = 1 →
      (G.Adj i j ↔ ¬ (j.1 = (n + 1) / 2 + a ∧ i.1 < 2 * (alphaOffset n s t a).toNat ∧
        i.1 % 2 = 0))) :
    ∀ k : Fin m,
      G.IsNClique 3 {⟨2 * k.1, by omega⟩, ⟨2 * k.1 + 1, by omega⟩,
        ⟨(n + 1) / 2 + a + 2 + k.1, by have := a_lt_s ht ha; omega⟩} := by
  intro k
  have has : a < s := a_lt_s ht ha
  have hkA : 2 * k.1 + 1 < (n + 1) / 2 + a := by omega
  have hkn : (n + 1) / 2 + a + 2 + k.1 < n := by omega
  let x : Fin n := ⟨2 * k.1, by omega⟩
  let y : Fin n := ⟨2 * k.1 + 1, by omega⟩
  let w : Fin n := ⟨(n + 1) / 2 + a + 2 + k.1, hkn⟩
  have hx0 : c12 n a x = 0 := (c12_eq_zero_iff _).mpr (by dsimp [x]; omega)
  have hy0 : c12 n a y = 0 := (c12_eq_zero_iff _).mpr hkA
  have hw1 : c12 n a w = 1 := (c12_eq_one_iff _).mpr (by simp [w]; omega)
  rw [SimpleGraph.is3Clique_iff]
  refine ⟨x, y, w, ?_, ?_, ?_, rfl⟩
  · rw [hAA x y hx0 hy0]
    refine ⟨by intro h; have := congrArg Fin.val h; dsimp [x, y] at this; omega, ?_, ?_⟩ <;>
      dsimp [x, y] <;> omega
  · rw [hAB x w hx0 hw1]
    rintro ⟨h1, -⟩
    simp [w] at h1
    omega
  · rw [hAB y w hy0 hw1]
    rintro ⟨h1, -⟩
    simp [w] at h1
    omega

private lemma card_filter_partA_le_two {n a : ℕ} (G : SimpleGraph (Fin n))
    (hAA : ∀ u v : Fin n, c12 n a u = 0 → c12 n a v = 0 → u ≠ v → G.Adj u v →
      u.1 / 2 = v.1 / 2)
    {C : Finset (Fin n)} (hC : G.IsNClique 3 C) :
    (C.filter fun v ↦ c12 n a v = 0).card ≤ 2 := by
  by_contra! hgt
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hgt
  rw [Finset.mem_filter] at hx hy hz
  have h1 := hAA x y hx.2 hy.2 hxy (hC.isClique hx.1 hy.1 hxy)
  have h2 := hAA x z hx.2 hz.2 hxz (hC.isClique hx.1 hz.1 hxz)
  have hxy' : x.1 ≠ y.1 := fun h ↦ hxy (Fin.ext h)
  have hxz' : x.1 ≠ z.1 := fun h ↦ hxz (Fin.ext h)
  have hyz' : y.1 ≠ z.1 := fun h ↦ hyz (Fin.ext h)
  omega

private lemma pairA_insert_B_eq_iff {n a : ℕ} {x₁ y₁ b₁ x₂ y₂ b₂ : Fin n} {k₁ k₂ : ℕ}
    (hx₁ : c12 n a x₁ = 0) (hb₁ : c12 n a b₁ = 1)
    (hx₂ : c12 n a x₂ = 0) (hy₂ : c12 n a y₂ = 0) (hb₂ : c12 n a b₂ = 1)
    (hx₁v : x₁.1 = 2 * k₁) (hx₂v : x₂.1 = 2 * k₂) (hy₂v : y₂.1 = 2 * k₂ + 1)
    (heq : ({x₁, y₁, b₁} : Finset (Fin n)) = {x₂, y₂, b₂}) :
    k₁ = k₂ ∧ b₁ = b₂ := by
  have hb_mem : b₁ ∈ ({x₂, y₂, b₂} : Finset (Fin n)) := heq ▸ (by simp)
  have hb_eq : b₁ = b₂ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
    rcases hb_mem with rfl | rfl | rfl
    · exact absurd (hb₁.symm.trans hx₂) (by decide)
    · exact absurd (hb₁.symm.trans hy₂) (by decide)
    · rfl
  have hx_mem : x₁ ∈ ({x₂, y₂, b₂} : Finset (Fin n)) := heq ▸ (by simp)
  have hk_eq : k₁ = k₂ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
    rcases hx_mem with rfl | rfl | rfl
    · omega
    · omega
    · exact absurd (hx₁.symm.trans hb₂) (by decide)
  exact ⟨hk_eq, hb_eq⟩

private lemma card_cliquesA_of_adj {n s t a m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : 0 < t) (ha : 0 ≤ alphaOffset n s t a) (hn : 4 * s + 4 ≤ n) (hms : m ≤ s)
    (hαm : (alphaOffset n s t a).toNat ≤ m)
    (hAA : ∀ i j : Fin n, c12 n a i = 0 → c12 n a j = 0 →
      (G.Adj i j ↔ i ≠ j ∧ i.1 / 2 = j.1 / 2 ∧ i.1 / 2 < m))
    (hAB : ∀ i j : Fin n, c12 n a i = 0 → c12 n a j = 1 →
      (G.Adj i j ↔ ¬ (j.1 = (n + 1) / 2 + a ∧ i.1 < 2 * (alphaOffset n s t a).toNat ∧
        i.1 % 2 = 0))) :
    ((G.cliqueFinset 3).filter fun C ↦ (C.filter fun v ↦ c12 n a v = 0).card = 2).card =
      m * (n / 2 - a) - (alphaOffset n s t a).toNat := by
  set α := (alphaOffset n s t a).toNat
  have hα_lt : α < s := alphaOffset_lt_s ht ha
  have has : a < s := a_lt_s ht ha
  have hB : #(Finset.univ.filter fun v : Fin n ↦ c12 n a v = 1) = n / 2 - a :=
    card_part1_c12 ht ha hn
  let partB := Finset.univ.filter fun v : Fin n ↦ c12 n a v = 1
  let U : Finset (Fin m × partB) := Finset.univ
  let P : Fin m × partB → Prop := fun p ↦ p.2.1.1 = (n + 1) / 2 + a ∧ p.1.1 < α
  let T1 := U.filter fun p ↦ ¬ P p
  let mkTri : Fin m × partB → Finset (Fin n) := fun p ↦
    {⟨2 * p.1.1, by omega⟩, ⟨2 * p.1.1 + 1, by omega⟩, p.2.1}
  have hmem : ∀ p ∈ T1,
      mkTri p ∈ (G.cliqueFinset 3).filter fun C ↦ (C.filter fun v ↦ c12 n a v = 0).card = 2 := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hkA : 2 * p.1.1 + 1 < (n + 1) / 2 + a := by omega
    let x : Fin n := ⟨2 * p.1.1, by omega⟩
    let y : Fin n := ⟨2 * p.1.1 + 1, by omega⟩
    have hx0 : c12 n a x = 0 := (c12_eq_zero_iff _).mpr (by dsimp [x]; omega)
    have hy0 : c12 n a y = 0 := (c12_eq_zero_iff _).mpr hkA
    have hb1 : c12 n a p.2.1 = 1 := (Finset.mem_filter.mp p.2.2).2
    have hcl : G.IsNClique 3 (mkTri p) := by
      rw [SimpleGraph.is3Clique_iff]
      refine ⟨x, y, p.2.1, ?_, ?_, ?_, rfl⟩
      · rw [hAA x y hx0 hy0]
        refine ⟨by intro h; have := congrArg Fin.val h; dsimp [x, y] at this; omega, ?_, ?_⟩ <;>
          dsimp [x, y] <;> omega
      · rw [hAB x p.2.1 hx0 hb1]
        rintro ⟨h1, h2, _⟩
        exact hp.2 ⟨h1, by dsimp [x] at h2; omega⟩
      · rw [hAB y p.2.1 hy0 hb1]
        rintro ⟨_, _, h3⟩
        simp [y] at h3
    have hfilt : ((mkTri p).filter fun v ↦ c12 n a v = 0) = {x, y} := by
      ext v
      simp only [mkTri, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hv⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd (hb1.symm.trans hv) (by decide)
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hx0⟩
        · exact ⟨Or.inr (Or.inl rfl), hy0⟩
    refine Finset.mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr hcl, ?_⟩
    have hxy_ne : x ≠ y := by
      intro h; have := congrArg Fin.val h; dsimp [x, y] at this; omega
    rw [hfilt, Finset.card_pair hxy_ne]
  have hinj : ∀ p₁ ∈ T1, ∀ p₂ ∈ T1, mkTri p₁ = mkTri p₂ → p₁ = p₂ := by
    intro p₁ _ p₂ _ heq
    have hx1 : c12 n a ⟨2 * p₁.1.1, by omega⟩ = 0 := (c12_eq_zero_iff _).mpr (by dsimp; omega)
    have hb1 : c12 n a p₁.2.1 = 1 := (Finset.mem_filter.mp p₁.2.2).2
    have hx2 : c12 n a ⟨2 * p₂.1.1, by omega⟩ = 0 := (c12_eq_zero_iff _).mpr (by dsimp; omega)
    have hy2 : c12 n a ⟨2 * p₂.1.1 + 1, by omega⟩ = 0 := (c12_eq_zero_iff _).mpr (by dsimp; omega)
    have hb2 : c12 n a p₂.2.1 = 1 := (Finset.mem_filter.mp p₂.2.2).2
    obtain ⟨hk, hb⟩ := pairA_insert_B_eq_iff hx1 hb1 hx2 hy2 hb2 rfl rfl rfl heq
    exact Prod.ext (Fin.ext hk) (Subtype.ext hb)
  have hsurj : ∀ C ∈ (G.cliqueFinset 3).filter fun C ↦ (C.filter fun v ↦ c12 n a v = 0).card = 2,
      ∃ p ∈ T1, mkTri p = C := by
    intro C hC
    rw [Finset.mem_filter, mem_cliqueFinset_iff] at hC
    rcases hC with ⟨hCcl, hCA2⟩
    let CA := C.filter fun v ↦ c12 n a v = 0
    let CB := C.filter fun v ↦ c12 n a v = 1
    have hsplit := Finset.card_filter_add_card_filter_not (s := C) (fun v ↦ c12 n a v = 0)
    rw [filter_c12_not_zero_eq_one, hCcl.card_eq] at hsplit
    have hCA2' : CA.card = 2 := hCA2
    have hCB1 : CB.card = 1 := by
      have : CA.card + CB.card = 3 := hsplit
      omega
    obtain ⟨u, v, huv, hCA_pair⟩ := Finset.card_eq_two.mp hCA2'
    obtain ⟨b, hCB_sing⟩ := Finset.card_eq_one.mp hCB1
    have huC : u ∈ C := (Finset.mem_filter.mp (hCA_pair ▸ by simp : u ∈ CA)).1
    have hu0 : c12 n a u = 0 := (Finset.mem_filter.mp (hCA_pair ▸ by simp : u ∈ CA)).2
    have hvC : v ∈ C := (Finset.mem_filter.mp (hCA_pair ▸ by simp : v ∈ CA)).1
    have hv0 : c12 n a v = 0 := (Finset.mem_filter.mp (hCA_pair ▸ by simp : v ∈ CA)).2
    have hbC : b ∈ C := (Finset.mem_filter.mp (hCB_sing ▸ by simp : b ∈ CB)).1
    have hb1 : c12 n a b = 1 := (Finset.mem_filter.mp (hCB_sing ▸ by simp : b ∈ CB)).2
    obtain ⟨_, hdiv, hkm⟩ := (hAA u v hu0 hv0).mp (hCcl.isClique huC hvC huv)
    let k : Fin m := ⟨u.1 / 2, hkm⟩
    have hbB : b ∈ partB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb1⟩
    have hnotP : ¬ P (k, ⟨b, hbB⟩) := by
      rintro ⟨hb_val, hk_lt⟩
      dsimp only [P] at hb_val hk_lt
      have hxk_lt : 2 * k.1 < n := by dsimp [k]; omega
      let xk : Fin n := ⟨2 * k.1, hxk_lt⟩
      have hxb : xk ∈ C := by
        have hmemA : xk ∈ CA := by
          rw [hCA_pair, Finset.mem_insert, Finset.mem_singleton]
          have : u.1 = 2 * k.1 ∨ v.1 = 2 * k.1 := by dsimp [k]; omega
          rcases this with h | h <;> [exact Or.inl (Fin.ext h.symm); exact Or.inr (Fin.ext h.symm)]
        exact (Finset.mem_filter.mp hmemA).1
      have hx0 : c12 n a xk = 0 := (c12_eq_zero_iff _).mpr (by simp [xk, k]; omega)
      have hadj := (hAB xk b hx0 hb1).mp (hCcl.isClique hxb hbC (ne_of_c12_ne hx0 hb1))
      exact hadj ⟨hb_val, by simp [xk]; omega, by simp [xk]⟩
    refine ⟨(k, ⟨b, hbB⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotP⟩, ?_⟩
    ext z
    simp only [mkTri, Finset.mem_insert, Finset.mem_singleton]
    have hzC : z ∈ C ↔ z ∈ CA ∨ z ∈ CB := by
      simp only [CA, CB, Finset.mem_filter]
      rcases c12_eq_zero_or_one n a z with h | h <;> simp [h]
    rw [hzC, hCA_pair, hCB_sing, Finset.mem_insert, Finset.mem_singleton, Finset.mem_singleton]
    have huv' : u.1 ≠ v.1 := fun h ↦ huv (Fin.ext h)
    simp only [Fin.ext_iff]
    dsimp [k]
    omega
  have hcard_eq : T1.card =
      ((G.cliqueFinset 3).filter fun C ↦ (C.filter fun v ↦ c12 n a v = 0).card = 2).card :=
    Finset.card_bij (fun p _ ↦ mkTri p) hmem hinj
      fun C hC ↦ let ⟨p, hp, heq⟩ := hsurj C hC; ⟨p, hp, heq⟩
  rw [← hcard_eq]
  have hsplit := Finset.card_filter_add_card_filter_not (s := U) (fun p ↦ ¬ P p)
  have hP_card : (U.filter fun p ↦ ¬ ¬ P p).card = α := by
    have ha0 : (n + 1) / 2 + a < n := by omega
    let u0 : Fin n := ⟨(n + 1) / 2 + a, ha0⟩
    have hu0B : u0 ∈ partB :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (c12_eq_one_iff _).mpr (by simp [u0])⟩
    refine ((Fintype.card_fin α).symm.trans (Finset.card_bij
      (fun (k : Fin α) _ ↦ (⟨k.1, k.2.trans_le hαm⟩, ⟨u0, hu0B⟩)) ?_ ?_ ?_)).symm
    · intro k _
      simp [U, P, u0]
    · intro k₁ _ k₂ _ heq
      exact Fin.ext (congrArg (fun p : Fin m × partB ↦ p.1.1) heq)
    · intro p hp
      simp only [U, P, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
      refine ⟨⟨p.1.1, hp.2⟩, Finset.mem_univ _, ?_⟩
      exact Prod.ext (Fin.ext rfl) (Subtype.ext (Fin.ext hp.1.symm))
  have hU_card : U.card = m * (n / 2 - a) := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hB]
  dsimp only [T1]
  omega

/-! ### Construction 1 (`graphG1`) -/

private lemma adj_graphG1_iff {n s t a : ℕ} (i j : Fin n) :
    (graphG1 n s t a).Adj i j ↔
      i ≠ j ∧
        ((c12 n a i = 0 ∧ c12 n a j = 0 ∧ i.1 / 2 = j.1 / 2 ∧ i.1 / 2 < s - 1) ∨
        (c12 n a i = 0 ∧ c12 n a j = 1 ∧
          ¬ (j.1 = (n + 1) / 2 + a ∧ i.1 < 2 * (alphaOffset n s t a).toNat ∧ i.1 % 2 = 0)) ∨
        (c12 n a i = 1 ∧ c12 n a j = 0 ∧
          ¬ (i.1 = (n + 1) / 2 + a ∧ j.1 < 2 * (alphaOffset n s t a).toNat ∧ j.1 % 2 = 0)) ∨
        (c12 n a i = 1 ∧ c12 n a j = 1 ∧
          ((i.1 = (n + 1) / 2 + a ∧ j.1 = (n + 1) / 2 + a + 1) ∨
           (i.1 = (n + 1) / 2 + a + 1 ∧ j.1 = (n + 1) / 2 + a)))) := by
  change (i ≠ j ∧ _) ↔ _
  by_cases hi : i.1 < (n + 1) / 2 + a <;> by_cases hj : j.1 < (n + 1) / 2 + a <;>
    simp [c12, hi, hj]

private lemma graphG1_AA {n s t a : ℕ} {i j : Fin n} (hi : c12 n a i = 0) (hj : c12 n a j = 0) :
    (graphG1 n s t a).Adj i j ↔ i ≠ j ∧ i.1 / 2 = j.1 / 2 ∧ i.1 / 2 < s - 1 := by
  rw [adj_graphG1_iff]
  simp [hi, hj]

private lemma graphG1_AB {n s t a : ℕ} {i j : Fin n} (hi : c12 n a i = 0) (hj : c12 n a j = 1) :
    (graphG1 n s t a).Adj i j ↔
      ¬ (j.1 = (n + 1) / 2 + a ∧ i.1 < 2 * (alphaOffset n s t a).toNat ∧ i.1 % 2 = 0) := by
  rw [adj_graphG1_iff]
  have hne : i ≠ j := ne_of_c12_ne hi hj
  simp [hne, hi, hj]

private lemma graphG1_BB {n s t a : ℕ} {i j : Fin n} (hi : c12 n a i = 1) (hj : c12 n a j = 1) :
    (graphG1 n s t a).Adj i j ↔
      (i.1 = (n + 1) / 2 + a ∧ j.1 = (n + 1) / 2 + a + 1) ∨
      (i.1 = (n + 1) / 2 + a + 1 ∧ j.1 = (n + 1) / 2 + a) := by
  rw [adj_graphG1_iff]
  have hne : ∀ h : (i.1 = (n + 1) / 2 + a ∧ j.1 = (n + 1) / 2 + a + 1) ∨
      (i.1 = (n + 1) / 2 + a + 1 ∧ j.1 = (n + 1) / 2 + a), i ≠ j := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) h <;> have := congrArg Fin.val h <;> omega
  simp only [hi, hj]
  tauto

private lemma card_monoEdges_graphG1 {n s t a : ℕ} (ht : 0 < t) (hts : t < s)
    (ha : 0 ≤ alphaOffset n s t a) (hn : 4 * s + 4 ≤ n) :
    #((graphG1 n s t a).monoEdges (c12 n a)) = s := by
  have has : a < s := a_lt_s ht ha
  have hA := card_monoEdgesA_of_adj (graphG1 n s t a) ht ha hn (Nat.sub_le s 1)
    (fun _ _ hi hj ↦ graphG1_AA hi hj)
  have hun : (n + 1) / 2 + a + 1 < n := by omega
  let u0 : Fin n := ⟨(n + 1) / 2 + a, by omega⟩
  let u1 : Fin n := ⟨(n + 1) / 2 + a + 1, hun⟩
  let eB : Sym2 (Fin n) := s(u0, u1)
  have hu0B : c12 n a u0 = 1 := (c12_eq_one_iff _).mpr (by simp [u0])
  have hu1B : c12 n a u1 = 1 := (c12_eq_one_iff _).mpr (by simp [u1])
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (graphG1 n s t a).monoEdges (c12 n a)) (fun e ↦ ∀ v ∈ e, c12 n a v = 0)
  have hB_eq : ((graphG1 n s t a).monoEdges (c12 n a)).filter
      (fun e ↦ ¬ ∀ v ∈ e, c12 n a v = 0) = {eB} := by
    ext e
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · induction e using Sym2.ind with | _ i j =>
      rw [SimpleGraph.mem_monoEdges]
      rintro ⟨⟨hadj, hc⟩, hnot⟩
      rcases c12_eq_zero_or_one n a i with hi | hi <;>
        rcases c12_eq_zero_or_one n a j with hj | hj
      · exact absurd (fun v hv ↦ (Sym2.mem_iff.mp hv).elim (· ▸ hi) (· ▸ hj)) hnot
      · rw [hi, hj] at hc; exact absurd hc (by decide)
      · rw [hi, hj] at hc; exact absurd hc (by decide)
      · rcases (graphG1_BB hi hj).mp hadj with ⟨hi', hj'⟩ | ⟨hi', hj'⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext hi', Fin.ext hj'⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext hi', Fin.ext hj'⟩)
    · rintro rfl
      refine ⟨SimpleGraph.mem_monoEdges.mpr
        ⟨(graphG1_BB hu0B hu1B).mpr (Or.inl ⟨rfl, rfl⟩), hu0B.trans hu1B.symm⟩, ?_⟩
      intro h
      exact absurd (h u0 (by simp [eB]) ▸ hu0B) (by decide)
  rw [hA, hB_eq, Finset.card_singleton] at hsplit
  omega

/-- Exact edge count of `G₁(n, s, t, a)` (`Katona.tex:135`). -/
theorem card_edgeFinset_graphG1 (n s t a : ℕ) (ht : 0 < t) (hts : t < s)
    (ha : 0 ≤ alphaOffset n s t a) (hn : 4 * s + 4 ≤ n) :
    #(graphG1 n s t a).edgeFinset = n ^ 2 / 4 + t := by
  have h1 := card_edgeFinset_add_card_missingCrossEdges (graphG1 n s t a) (c12 n a)
  rw [card_edgeFinset_completeMultipartite_c12 ht ha hn,
    card_monoEdges_graphG1 ht hts ha hn,
    card_missingCrossEdges_of_crossAdj (graphG1 n s t a) ht ha hn
      (fun _ _ hi hj ↦ graphG1_AB hi hj)] at h1
  exact edgeFinset_arith ht ha hn h1 h1

/-- Exact 3-clique covering number of `G₁(n, s, t, a)` (`Katona.tex:135`). -/
theorem cliqueCoveringNumber_graphG1 (n s t a : ℕ) (ht : 0 < t) (hts : t < s)
    (ha : 0 ≤ alphaOffset n s t a) (hn : 4 * s + 4 ≤ n) :
    cliqueCoveringNumber (graphG1 n s t a) 3 = s := by
  have hle : cliqueCoveringNumber (graphG1 n s t a) 3 ≤ s := by
    have h1 := cliqueCoveringNumber_le_card_classEdges (graphG1 n s t a) (c12 n a)
    rwa [card_monoEdges_graphG1 ht hts ha hn] at h1
  have hα_lt : (alphaOffset n s t a).toNat < s := alphaOffset_lt_s ht ha
  have has : a < s := a_lt_s ht ha
  have hun : (n + 1) / 2 + a + 1 < n := by omega
  let u0 : Fin n := ⟨(n + 1) / 2 + a, by omega⟩
  let u1 : Fin n := ⟨(n + 1) / 2 + a + 1, hun⟩
  let wA : Fin n := ⟨2 * (s - 1), by omega⟩
  let f : Fin s → Finset (Fin n) := fun k ↦
    if hk : k.1 < s - 1 then
      {⟨2 * k.1, by omega⟩, ⟨2 * k.1 + 1, by omega⟩, ⟨(n + 1) / 2 + a + 2 + k.1, by omega⟩}
    else {u0, u1, wA}
  have hf : ∀ k : Fin s, (graphG1 n s t a).IsNClique 3 (f k) := by
    intro k
    by_cases hk : k.1 < s - 1
    · simp only [f, hk, ↓reduceDIte]
      exact disjoint_typeA_triangles (graphG1 n s t a) ht ha hn (Nat.sub_le s 1)
        (fun _ _ hi hj ↦ graphG1_AA hi hj) (fun _ _ hi hj ↦ graphG1_AB hi hj) ⟨k.1, hk⟩
    · simp only [f, hk, ↓reduceDIte]
      rw [SimpleGraph.is3Clique_iff]
      have hu0B : c12 n a u0 = 1 := (c12_eq_one_iff _).mpr (by simp [u0])
      have hu1B : c12 n a u1 = 1 := (c12_eq_one_iff _).mpr (by simp [u1])
      have hwAA : c12 n a wA = 0 := (c12_eq_zero_iff _).mpr (by dsimp [wA]; omega)
      refine ⟨u0, u1, wA, ?_, ?_, ?_, rfl⟩
      · exact (graphG1_BB hu0B hu1B).mpr (Or.inl ⟨rfl, rfl⟩)
      · rw [(graphG1 n s t a).adj_comm, graphG1_AB hwAA hu0B]
        rintro ⟨-, h2, -⟩
        simp [wA] at h2
        omega
      · rw [(graphG1 n s t a).adj_comm, graphG1_AB hwAA hu1B]
        rintro ⟨h1, -⟩
        simp [u1] at h1
  have hdisj : ∀ k₁ k₂ : Fin s, k₁ ≠ k₂ → Disjoint (f k₁) (f k₂) := by
    intro k₁ k₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    by_cases h1 : k₁.1 < s - 1 <;> by_cases h2 : k₂.1 < s - 1
    · simp only [f, h1, h2, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
      rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with h | h | h
      all_goals
        have hval := congrArg Fin.val h
        simp only at hval
        exact hne (Fin.ext (by omega))
    · simp only [f, h1, h2, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
      rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with h | h | h
      all_goals
        have hval := congrArg Fin.val h
        simp only [u0, u1, wA] at hval
        omega
    · simp only [f, h1, h2, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
      rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with h | h | h
      all_goals
        have hval := congrArg Fin.val h
        simp only [u0, u1, wA] at hval
        omega
    · exact hne (Fin.ext (by omega))
  have hge := le_coveringNumber_of_disjoint_cliques (graphG1 n s t a) 3 s (by omega) f hf hdisj
  omega

private lemma card_cliquesB_graphG1 {n s t a : ℕ} (ht : 0 < t) (ha : 0 ≤ alphaOffset n s t a)
    (hn : 4 * s + 4 ≤ n) :
    (((graphG1 n s t a).cliqueFinset 3).filter
      fun C ↦ (C.filter fun v ↦ c12 n a v = 0).card = 1).card =
      (n + 1) / 2 + a - (alphaOffset n s t a).toNat := by
  set α := (alphaOffset n s t a).toNat
  have hα_lt : α < s := alphaOffset_lt_s ht ha
  have has : a < s := a_lt_s ht ha
  have hA := card_part0_c12 ht ha hn
  have hun : (n + 1) / 2 + a + 1 < n := by omega
  let partA := Finset.univ.filter fun v : Fin n ↦ c12 n a v = 0
  let u0 : Fin n := ⟨(n + 1) / 2 + a, by omega⟩
  let u1 : Fin n := ⟨(n + 1) / 2 + a + 1, hun⟩
  have hu0B : c12 n a u0 = 1 := (c12_eq_one_iff _).mpr (by simp [u0])
  have hu1B : c12 n a u1 = 1 := (c12_eq_one_iff _).mpr (by simp [u1])
  let P : Fin n → Prop := fun w ↦ w.1 < 2 * α ∧ w.1 % 2 = 0
  let T2 := partA.filter fun w ↦ ¬ P w
  let mkTri : Fin n → Finset (Fin n) := fun w ↦ {u0, u1, w}
  have hmem : ∀ w ∈ T2, mkTri w ∈ ((graphG1 n s t a).cliqueFinset 3).filter
      fun C ↦ (C.filter fun v ↦ c12 n a v = 0).card = 1 := by
    intro w hw
    rw [Finset.mem_filter] at hw
    have hwA : c12 n a w = 0 := (Finset.mem_filter.mp hw.1).2
    have hcl : (graphG1 n s t a).IsNClique 3 (mkTri w) := by
      rw [SimpleGraph.is3Clique_iff]
      refine ⟨u0, u1, w, (graphG1_BB hu0B hu1B).mpr (Or.inl ⟨rfl, rfl⟩), ?_, ?_, rfl⟩
      · rw [(graphG1 n s t a).adj_comm, graphG1_AB hwA hu0B]
        rintro ⟨-, h2, h3⟩
        exact hw.2 ⟨h2, h3⟩
      · rw [(graphG1 n s t a).adj_comm, graphG1_AB hwA hu1B]
        rintro ⟨h1, -⟩
        simp [u1] at h1
    have hfilt : ((mkTri w).filter fun v ↦ c12 n a v = 0) = {w} := by
      ext v
      simp only [mkTri, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hv⟩
        · exact absurd (hu0B.symm.trans hv) (by decide)
        · exact absurd (hu1B.symm.trans hv) (by decide)
        · rfl
      · rintro rfl
        exact ⟨Or.inr (Or.inr rfl), hwA⟩
    refine Finset.mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr hcl, ?_⟩
    rw [hfilt, Finset.card_singleton]
  have hinj : ∀ w₁ ∈ T2, ∀ w₂ ∈ T2, mkTri w₁ = mkTri w₂ → w₁ = w₂ := by
    intro w₁ hw1 w₂ _ heq
    have hw1A : c12 n a w₁ = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw1).1).2
    have hmem' : w₁ ∈ mkTri w₂ := heq ▸ (by simp [mkTri])
    simp only [mkTri, Finset.mem_insert, Finset.mem_singleton] at hmem'
    rcases hmem' with rfl | rfl | rfl
    · exact absurd (hw1A.symm.trans hu0B) (by decide)
    · exact absurd (hw1A.symm.trans hu1B) (by decide)
    · rfl
  have hsurj : ∀ C ∈ ((graphG1 n s t a).cliqueFinset 3).filter
      (fun C ↦ (C.filter fun v ↦ c12 n a v = 0).card = 1), ∃ w ∈ T2, mkTri w = C := by
    intro C hC
    rw [Finset.mem_filter, mem_cliqueFinset_iff] at hC
    rcases hC with ⟨hCcl, hCA1⟩
    let CA := C.filter fun v ↦ c12 n a v = 0
    let CB := C.filter fun v ↦ c12 n a v = 1
    have hsplit := Finset.card_filter_add_card_filter_not (s := C) (fun v ↦ c12 n a v = 0)
    rw [filter_c12_not_zero_eq_one, hCcl.card_eq] at hsplit
    have hCA1' : CA.card = 1 := hCA1
    have hCB2 : CB.card = 2 := by
      have : CA.card + CB.card = 3 := hsplit
      omega
    obtain ⟨w, hCA_sing⟩ := Finset.card_eq_one.mp hCA1'
    obtain ⟨u, v, huv, hCB_pair⟩ := Finset.card_eq_two.mp hCB2
    have hwCA : w ∈ CA := hCA_sing ▸ (by simp)
    have hwC : w ∈ C := (Finset.mem_filter.mp hwCA).1
    have hwA : c12 n a w = 0 := (Finset.mem_filter.mp hwCA).2
    have huCB : u ∈ CB := hCB_pair ▸ (by simp)
    have huC : u ∈ C := (Finset.mem_filter.mp huCB).1
    have huB : c12 n a u = 1 := (Finset.mem_filter.mp huCB).2
    have hvCB : v ∈ CB := hCB_pair ▸ (by simp)
    have hvC : v ∈ C := (Finset.mem_filter.mp hvCB).1
    have hvB : c12 n a v = 1 := (Finset.mem_filter.mp hvCB).2
    have huv_bb := (graphG1_BB huB hvB).mp (hCcl.isClique huC hvC huv)
    have hu0_mem : u0 ∈ C := by
      rcases huv_bb with ⟨hu', _⟩ | ⟨_, hv'⟩
      · exact (Fin.ext hu' : u = u0) ▸ huC
      · exact (Fin.ext hv' : v = u0) ▸ hvC
    have hadj := (graphG1_AB hwA hu0B).mp
      (hCcl.isClique hwC hu0_mem (ne_of_c12_ne hwA hu0B))
    have hnotP : ¬ P w := fun hPw ↦ hadj ⟨rfl, hPw.1, hPw.2⟩
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwA⟩, hnotP⟩, ?_⟩
    ext z
    simp only [mkTri, Finset.mem_insert, Finset.mem_singleton]
    have hzC : z ∈ C ↔ z ∈ CA ∨ z ∈ CB := by
      simp only [CA, CB, Finset.mem_filter]
      rcases c12_eq_zero_or_one n a z with h | h <;> simp [h]
    rw [hzC, hCA_sing, hCB_pair, Finset.mem_singleton, Finset.mem_insert, Finset.mem_singleton]
    rcases huv_bb with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
    · rw [(Fin.ext hu' : u = u0), (Fin.ext hv' : v = u1)]
      constructor <;> rintro (rfl | rfl | rfl) <;> simp
    · rw [(Fin.ext hu' : u = u1), (Fin.ext hv' : v = u0)]
      constructor <;> rintro (rfl | rfl | rfl) <;> simp
  have hcard_eq : T2.card = (((graphG1 n s t a).cliqueFinset 3).filter
      fun C ↦ (C.filter fun v ↦ c12 n a v = 0).card = 1).card :=
    Finset.card_bij (fun w _ ↦ mkTri w) hmem hinj
      fun C hC ↦ let ⟨w, hw, heq⟩ := hsurj C hC; ⟨w, hw, heq⟩
  rw [← hcard_eq]
  have hsplit := Finset.card_filter_add_card_filter_not (s := partA) (fun w ↦ ¬ P w)
  have hP_card : (partA.filter fun w ↦ ¬ ¬ P w).card = α := by
    refine ((Fintype.card_fin α).symm.trans (Finset.card_bij
      (fun (k : Fin α) _ ↦ (⟨2 * k.1, by omega⟩ : Fin n)) ?_ ?_ ?_)).symm
    · intro k _
      have hkA : 2 * k.1 < (n + 1) / 2 + a := by omega
      have hx0 : c12 n a ⟨2 * k.1, by omega⟩ = 0 := (c12_eq_zero_iff _).mpr hkA
      simp [partA, P, hx0]
    · intro k₁ _ k₂ _ heq
      have := congrArg Fin.val heq
      dsimp at this
      exact Fin.ext (by omega)
    · intro w hw
      simp only [partA, P, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hw
      exact ⟨⟨w.1 / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  have hA' : partA.card = (n + 1) / 2 + a := hA
  dsimp only [T2]
  omega

/-- Exact triangle count of `G₁(n, s, t, a)` (`\eqref{constr1}`, `Katona.tex:138`). -/
theorem card_cliqueFinset_graphG1 (n s t a : ℕ) (ht : 0 < t) (hts : t < s)
    (ha : 0 ≤ alphaOffset n s t a) (hn : 4 * s + 4 ≤ n) :
    (#((graphG1 n s t a).cliqueFinset 3) : ℤ) = constr1Formula n s t a := by
  set α := (alphaOffset n s t a).toNat
  have hα_lt : α < s := alphaOffset_lt_s ht ha
  have has : a < s := a_lt_s ht ha
  let S := (graphG1 n s t a).cliqueFinset 3
  let S2 := S.filter fun C ↦ (C.filter fun v ↦ c12 n a v = 0).card = 2
  let S1 := S.filter fun C ↦ (C.filter fun v ↦ c12 n a v = 0).card = 1
  have hdisj : Disjoint S2 S1 := by
    rw [Finset.disjoint_left]
    intro C h2 h1
    rw [Finset.mem_filter] at h2 h1
    omega
  have hunion : S = S2 ∪ S1 := by
    ext C
    simp only [S, S2, S1, Finset.mem_union, Finset.mem_filter, mem_cliqueFinset_iff]
    constructor
    · intro hC
      have hle2 := card_filter_partA_le_two (graphG1 n s t a)
        (fun u v hu hv hne hadj ↦ ((graphG1_AA hu hv).mp hadj).2.1) hC
      have hCB_le2 : (C.filter fun v ↦ c12 n a v = 1).card ≤ 2 := by
        by_contra! hgt
        obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hgt
        rw [Finset.mem_filter] at hx hy hz
        have h1 := (graphG1_BB hx.2 hy.2).mp (hC.isClique hx.1 hy.1 hxy)
        have h2 := (graphG1_BB hx.2 hz.2).mp (hC.isClique hx.1 hz.1 hxz)
        have hxy' : x.1 ≠ y.1 := fun h ↦ hxy (Fin.ext h)
        have hxz' : x.1 ≠ z.1 := fun h ↦ hxz (Fin.ext h)
        have hyz' : y.1 ≠ z.1 := fun h ↦ hyz (Fin.ext h)
        omega
      have hsplit := Finset.card_filter_add_card_filter_not (s := C) (fun v ↦ c12 n a v = 0)
      rw [filter_c12_not_zero_eq_one, hC.card_eq] at hsplit
      have hcases : (C.filter fun v ↦ c12 n a v = 0).card = 2 ∨
          (C.filter fun v ↦ c12 n a v = 0).card = 1 := by omega
      rcases hcases with h | h <;> [exact Or.inl ⟨hC, h⟩; exact Or.inr ⟨hC, h⟩]
    · rintro (⟨hC, _⟩ | ⟨hC, _⟩) <;> exact hC
  have hS2 : S2.card = (s - 1) * (n / 2 - a) - α :=
    card_cliquesA_of_adj (graphG1 n s t a) ht ha hn (Nat.sub_le s 1)
      (by change α ≤ s - 1; omega)
      (fun _ _ hi hj ↦ graphG1_AA hi hj) (fun _ _ hi hj ↦ graphG1_AB hi hj)
  have hS1 : S1.card = (n + 1) / 2 + a - α := card_cliquesB_graphG1 ht ha hn
  have hle_prod : α ≤ (s - 1) * (n / 2 - a) := by
    have h1 : 1 ≤ s - 1 := by omega
    have h2 : s ≤ n / 2 - a := by omega
    nlinarith
  have hle_A : α ≤ (n + 1) / 2 + a := by omega
  have hle_B : a ≤ n / 2 := by omega
  have hto : (α : ℤ) = alphaOffset n s t a := Int.toNat_of_nonneg ha
  have hs1 : 1 ≤ s := by omega
  change (S.card : ℤ) = constr1Formula n s t a
  rw [hunion, Finset.card_union_of_disjoint hdisj, hS2, hS1, constr1Formula_def]
  zify [hs1, hle_prod, hle_A, hle_B]
  rw [hto]
  ring

/-- Existence of a minimizer `a` for Construction 1 (`Katona.tex:140`). -/
theorem exists_minG1Triangles_eq_card_cliqueFinset (n s t : ℕ) (ht : 0 < t) (hts : t < s)
    (hn : 4 * s + 4 ≤ n) :
    ∃ a : ℕ, 0 ≤ alphaOffset n s t a ∧
      (#((graphG1 n s t a).cliqueFinset 3) : ℤ) = minG1Triangles n s t := by
  let S := (Finset.range (s + 1)).filter fun a ↦ 0 ≤ alphaOffset n s t a
  have h0_mem : 0 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [alphaOffset_def]
    split_ifs <;> omega
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  have himg_ne : (S.image (constr1Formula n s t)).Nonempty := Finset.image_nonempty.mpr hS_ne
  obtain ⟨a, ha_mem, ha_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ himg_ne)
  have ha : 0 ≤ alphaOffset n s t a := (Finset.mem_filter.mp ha_mem).2
  refine ⟨a, ha, ?_⟩
  rw [card_cliqueFinset_graphG1 n s t a ht hts ha hn, minG1Triangles_def]
  change constr1Formula n s t a =
    if h : S.Nonempty then (S.image (constr1Formula n s t)).min' (Finset.image_nonempty.mpr h)
    else 0
  split_ifs
  exact ha_eq

/-! ### Construction 2 (`graphG2`) -/

private lemma adj_graphG2_iff {n s t a : ℕ} (i j : Fin n) :
    (graphG2 n s t a).Adj i j ↔
      i ≠ j ∧
        ((c12 n a i = 0 ∧ c12 n a j = 0 ∧ i.1 / 2 = j.1 / 2 ∧ i.1 / 2 < s) ∨
        (c12 n a i = 0 ∧ c12 n a j = 1 ∧
          ¬ (j.1 = (n + 1) / 2 + a ∧ i.1 < 2 * (alphaOffset n s t a).toNat ∧ i.1 % 2 = 0)) ∨
        (c12 n a i = 1 ∧ c12 n a j = 0 ∧
          ¬ (i.1 = (n + 1) / 2 + a ∧ j.1 < 2 * (alphaOffset n s t a).toNat ∧ j.1 % 2 = 0))) := by
  change (i ≠ j ∧ _) ↔ _
  by_cases hi : i.1 < (n + 1) / 2 + a <;> by_cases hj : j.1 < (n + 1) / 2 + a <;>
    simp [c12, hi, hj]

private lemma graphG2_AA {n s t a : ℕ} {i j : Fin n} (hi : c12 n a i = 0) (hj : c12 n a j = 0) :
    (graphG2 n s t a).Adj i j ↔ i ≠ j ∧ i.1 / 2 = j.1 / 2 ∧ i.1 / 2 < s := by
  rw [adj_graphG2_iff]
  simp [hi, hj]

private lemma graphG2_AB {n s t a : ℕ} {i j : Fin n} (hi : c12 n a i = 0) (hj : c12 n a j = 1) :
    (graphG2 n s t a).Adj i j ↔
      ¬ (j.1 = (n + 1) / 2 + a ∧ i.1 < 2 * (alphaOffset n s t a).toNat ∧ i.1 % 2 = 0) := by
  rw [adj_graphG2_iff]
  have hne : i ≠ j := ne_of_c12_ne hi hj
  simp [hne, hi, hj]

private lemma graphG2_BB_not_adj {n s t a : ℕ} {i j : Fin n}
    (hi : c12 n a i = 1) (hj : c12 n a j = 1) : ¬ (graphG2 n s t a).Adj i j := by
  rw [adj_graphG2_iff]
  simp [hi, hj]

private lemma card_monoEdges_graphG2 {n s t a : ℕ} (ht : 0 < t)
    (ha : 0 ≤ alphaOffset n s t a) (hn : 4 * s + 4 ≤ n) :
    #((graphG2 n s t a).monoEdges (c12 n a)) = s := by
  have hA := card_monoEdgesA_of_adj (graphG2 n s t a) ht ha hn le_rfl
    (fun _ _ hi hj ↦ graphG2_AA hi hj)
  have h_eq : ((graphG2 n s t a).monoEdges (c12 n a)).filter (fun e ↦ ∀ v ∈ e, c12 n a v = 0) =
      (graphG2 n s t a).monoEdges (c12 n a) := by
    rw [Finset.filter_eq_self]
    intro e he
    induction e using Sym2.ind with | _ i j =>
    rw [SimpleGraph.mem_monoEdges] at he
    intro v hv
    rcases c12_eq_zero_or_one n a i with hi | hi
    · rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact hi
      · exact he.2.symm.trans hi
    · exact absurd he.1 (graphG2_BB_not_adj hi (he.2.symm.trans hi))
  rwa [h_eq] at hA

/-- Exact edge count of `G₂(n, s, t, a)` (`Katona.tex:152`). -/
theorem card_edgeFinset_graphG2 (n s t a : ℕ) (ht : 0 < t)
    (ha : 0 ≤ alphaOffset n s t a) (hn : 4 * s + 4 ≤ n) :
    #(graphG2 n s t a).edgeFinset = n ^ 2 / 4 + t := by
  have h1 := card_edgeFinset_add_card_missingCrossEdges (graphG2 n s t a) (c12 n a)
  rw [card_edgeFinset_completeMultipartite_c12 ht ha hn,
    card_monoEdges_graphG2 ht ha hn,
    card_missingCrossEdges_of_crossAdj (graphG2 n s t a) ht ha hn
      (fun _ _ hi hj ↦ graphG2_AB hi hj)] at h1
  exact edgeFinset_arith ht ha hn h1 h1

/-- Exact 3-clique covering number of `G₂(n, s, t, a)` (`Katona.tex:152`). -/
theorem cliqueCoveringNumber_graphG2 (n s t a : ℕ) (ht : 0 < t)
    (ha : 0 ≤ alphaOffset n s t a) (hn : 4 * s + 4 ≤ n) :
    cliqueCoveringNumber (graphG2 n s t a) 3 = s := by
  have hle : cliqueCoveringNumber (graphG2 n s t a) 3 ≤ s := by
    have h1 := cliqueCoveringNumber_le_card_classEdges (graphG2 n s t a) (c12 n a)
    rwa [card_monoEdges_graphG2 ht ha hn] at h1
  have has : a < s := a_lt_s ht ha
  let f : Fin s → Finset (Fin n) := fun k ↦
    {⟨2 * k.1, by omega⟩, ⟨2 * k.1 + 1, by omega⟩, ⟨(n + 1) / 2 + a + 2 + k.1, by omega⟩}
  have hf := disjoint_typeA_triangles (graphG2 n s t a) ht ha hn le_rfl
    (fun _ _ hi hj ↦ graphG2_AA hi hj) (fun _ _ hi hj ↦ graphG2_AB hi hj)
  have hdisj : ∀ k₁ k₂ : Fin s, k₁ ≠ k₂ → Disjoint (f k₁) (f k₂) := by
    intro k₁ k₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [f, Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
    rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with h | h | h
    all_goals
      have hval := congrArg Fin.val h
      simp only at hval
      exact hne (Fin.ext (by omega))
  have hge := le_coveringNumber_of_disjoint_cliques (graphG2 n s t a) 3 s (by omega) f hf hdisj
  omega

/-- Exact triangle count of `G₂(n, s, t, a)` (`\eqref{constr2}`, `Katona.tex:155`). -/
theorem card_cliqueFinset_graphG2 (n s t a : ℕ) (ht : 0 < t) (hts : t < s)
    (ha : 0 ≤ alphaOffset n s t a) (hn : 4 * s + 4 ≤ n) :
    (#((graphG2 n s t a).cliqueFinset 3) : ℤ) = constr2Formula n s t a := by
  set α := (alphaOffset n s t a).toNat
  have hα_lt : α < s := alphaOffset_lt_s ht ha
  have has : a < s := a_lt_s ht ha
  have h_eq : ((graphG2 n s t a).cliqueFinset 3).filter
      (fun C ↦ (C.filter fun v ↦ c12 n a v = 0).card = 2) =
      (graphG2 n s t a).cliqueFinset 3 := by
    rw [Finset.filter_eq_self]
    intro C hC
    rw [mem_cliqueFinset_iff] at hC
    have hle2 := card_filter_partA_le_two (graphG2 n s t a)
      (fun u v hu hv hne hadj ↦ ((graphG2_AA hu hv).mp hadj).2.1) hC
    have hCB_le1 : (C.filter fun v ↦ c12 n a v = 1).card ≤ 1 := by
      by_contra! hgt
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
      rw [Finset.mem_filter] at hu hv
      exact graphG2_BB_not_adj hu.2 hv.2 (hC.isClique hu.1 hv.1 huv)
    have hsplit := Finset.card_filter_add_card_filter_not (s := C) (fun v ↦ c12 n a v = 0)
    rw [filter_c12_not_zero_eq_one, hC.card_eq] at hsplit
    omega
  have hcard := card_cliquesA_of_adj (graphG2 n s t a) ht ha hn le_rfl hα_lt.le
    (fun _ _ hi hj ↦ graphG2_AA hi hj) (fun _ _ hi hj ↦ graphG2_AB hi hj)
  rw [h_eq] at hcard
  change #((graphG2 n s t a).cliqueFinset 3) = s * (n / 2 - a) - α at hcard
  have hle_prod : α ≤ s * (n / 2 - a) := by
    have h1 : 1 ≤ s := by omega
    have h2 : s ≤ n / 2 - a := by omega
    nlinarith
  have hle_B : a ≤ n / 2 := by omega
  have hto : (α : ℤ) = alphaOffset n s t a := Int.toNat_of_nonneg ha
  change ((#((graphG2 n s t a).cliqueFinset 3) : ℤ)) = constr2Formula n s t a
  rw [hcard, constr2Formula_def]
  zify [hle_prod, hle_B]
  rw [hto]

/-- Existence of a minimizer `a` for Construction 2 (`Katona.tex:157`). -/
theorem exists_minG2Triangles_eq_card_cliqueFinset (n s t : ℕ) (ht : 0 < t) (hts : t < s)
    (hn : 4 * s + 4 ≤ n) :
    ∃ a : ℕ, 0 ≤ alphaOffset n s t a ∧
      (#((graphG2 n s t a).cliqueFinset 3) : ℤ) = minG2Triangles n s t := by
  let S := (Finset.range (s + 1)).filter fun a ↦ 0 ≤ alphaOffset n s t a
  have h0_mem : 0 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [alphaOffset_def]
    split_ifs <;> omega
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  have himg_ne : (S.image (constr2Formula n s t)).Nonempty := Finset.image_nonempty.mpr hS_ne
  obtain ⟨a, ha_mem, ha_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ himg_ne)
  have ha : 0 ≤ alphaOffset n s t a := (Finset.mem_filter.mp ha_mem).2
  refine ⟨a, ha, ?_⟩
  rw [card_cliqueFinset_graphG2 n s t a ht hts ha hn, minG2Triangles_def]
  change constr2Formula n s t a =
    if h : S.Nonempty then (S.image (constr2Formula n s t)).min' (Finset.image_nonempty.mpr h)
    else 0
  split_ifs
  exact ha_eq

/-! ### Refutation of Conjecture 1 (`Katona.tex:120-127`) -/

/-- Counterexample to Xiao–Katona Conjecture (, `Katona.tex:120-127`) using
`G₂(n, 5, 1, 2)` for even `n ≥ 24`. -/
theorem not_katona1Conjecture : ¬ Katona1Conjecture := by
  intro hconj
  rw [katona1Conjecture_def] at hconj
  obtain ⟨N, hN⟩ := hconj 1 5 (by omega) (by omega)
  let n : ℕ := 2 * max N 12
  have hnN : N ≤ n := by omega
  have hn24 : 24 ≤ n := by omega
  have hn_even : n % 2 = 0 := by omega
  have halpha : alphaOffset n 5 1 2 = 0 := by
    rw [alphaOffset_def]
    have hne : n % 2 ≠ 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    norm_num
  have ha0 : 0 ≤ alphaOffset n 5 1 2 := by rw [halpha]
  have hedge : #(graphG2 n 5 1 2).edgeFinset = n ^ 2 / 4 + 1 :=
    card_edgeFinset_graphG2 n 5 1 2 (by omega) ha0 (by omega)
  have hcov : 5 ≤ cliqueCoveringNumber (graphG2 n 5 1 2) 3 := by
    rw [cliqueCoveringNumber_graphG2 n 5 1 2 (by omega) ha0 (by omega)]
  have hbound := hN n hnN (Fin n) (graphG2 n 5 1 2) (Fintype.card_fin n) hedge hcov
  have htri : (#((graphG2 n 5 1 2).cliqueFinset 3) : ℤ) = 5 * (n / 2 : ℕ) - 10 := by
    rw [card_cliqueFinset_graphG2 n 5 1 2 (by omega) (by omega) ha0 (by omega),
      constr2Formula_def, halpha]
    have h2n : 2 ≤ n / 2 := by omega
    zify [h2n]
    ring
  have hdiv : (n + 1) / 2 = n / 2 := by omega
  rw [htri, hdiv] at hbound
  omega

end Papers.arxiv_2003_12917
