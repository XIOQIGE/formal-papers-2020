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

import PaperLib.Combinatorics.ExtremalGraphTheory.TuranStability
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Structural Helper Lemmas for `arXiv:2003.12917`

Turán edge bounds, part-size stability bounds, clique covering/counting bounds, explicit `ℋ`
witness, and edge-swap reductions for  (`Katona.tex:188-271`).
-/

public section

namespace Papers.arxiv_2003_12917

open Finset SimpleGraph

/-! ### 1. Turán Number Bounds and Class-Size Balance -/

/-- Upper bound `t_r(n) ≤ (1 - 1/r) * n² / 2` for `r ≥ 1`. -/
theorem turanNumber_le_real (n r : ℕ) (hr : 1 ≤ r) :
    (turanNumber n r : ℝ) ≤ (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) :=
  card_edgeFinset_turanGraph_le_real n r hr

private lemma two_mul_r_mul_turan_diff (n r : ℕ) (hr : 1 ≤ r) :
    2 * (r : ℝ) * ((1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) - (turanNumber n r : ℝ)) =
      ((n % r : ℕ) : ℝ) * ((r : ℝ) - ((n % r : ℕ) : ℝ)) := by
  set s := n % r; set q := n / r
  have hs2 : s ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (Nat.mod_le n r) 2
  obtain ⟨k, hk⟩ := Int.even_mul_pred_self (r : ℤ)
  have hdvd : 2 * r ∣ (n ^ 2 - s ^ 2) * (r - 1) := by
    apply Int.ofNat_dvd.mp; push_cast [hs2, hr]; refine ⟨q * s * ((r : ℤ) - 1) + q ^ 2 * k, ?_⟩
    have hnq : (n : ℤ) = (r : ℤ) * q + s := by exact_mod_cast (Nat.div_add_mod n r).symm
    rw [hnq]; linear_combination (q : ℤ) ^ 2 * (r : ℤ) * hk
  have hch : 2 * s.choose 2 = s * (s - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd
  have hnat : 2 * r * turanNumber n r = (n ^ 2 - s ^ 2) * (r - 1) + r * (s * (s - 1)) := by
    rw [turanNumber_eq, mul_add, Nat.mul_div_cancel' hdvd,
      show 2 * r * s.choose 2 = r * (2 * s.choose 2) by ring, hch]
  have hpred : ((s * (s - 1) : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) - 1) := by cases s <;> simp
  have h1 := congrArg (Nat.cast : ℕ → ℝ) hnat; push_cast [hs2, hr, hpred] at h1
  have hr_ne : (r : ℝ) ≠ 0 := by positivity
  have hrhs : 2 * (r : ℝ) * ((1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2)) =
      ((r : ℝ) - 1) * (n : ℝ) ^ 2 := by field_simp [hr_ne]
  linear_combination hrhs - h1

/-- Lower bound `(1 - 1/r) * n² / 2 - r ≤ t_r(n)` for `r ≥ 1`. -/
theorem turanNumber_ge_real (n r : ℕ) (hr : 1 ≤ r) :
    (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) - (r : ℝ) ≤ (turanNumber n r : ℝ) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hs_nn : (0 : ℝ) ≤ (n % r : ℕ) := Nat.cast_nonneg _
  have hs_le : ((n % r : ℕ) : ℝ) ≤ r := Nat.cast_le.mpr (Nat.mod_lt n hr).le
  have hmul := two_mul_r_mul_turan_diff n r hr ▸ (by nlinarith : ((n % r : ℕ) : ℝ) *
    ((r : ℝ) - ((n % r : ℕ) : ℝ)) ≤ 2 * (r : ℝ) * (r : ℝ))
  nlinarith

private abbrev part {V : Type*} [Fintype V] {r : ℕ} (c : V → Fin r) (i : Fin r) : Finset V :=
  Finset.univ.filter fun v ↦ c v = i

/-- Cauchy–Schwarz part-size deviation bound for a complete `r`-partite graph (`r ≥ 2`). -/
theorem part_card_sub_div_sq_le_of_card_edgeFinset_completeMultipartite
    {V : Type*} [Fintype V] {r : ℕ} (hr : 2 ≤ r) (c : V → Fin r) (k : Fin r) :
    ((#(Finset.univ.filter fun v ↦ c v = k) : ℝ) - (Fintype.card V : ℝ) / (r : ℝ)) ^ 2 ≤
      2 * ((1 - 1 / (r : ℝ)) * ((Fintype.card V : ℝ) ^ 2 / 2) -
        (#(completeMultipartite c).edgeFinset : ℝ)) := by
  classical
  let n := Fintype.card V; let S := Finset.univ.erase k
  have hsum_nat : ∑ i : Fin r, #(part c i) = n := by
    rw [← card_biUnion fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun v h1 h2 ↦
        hij ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2),
      show (Finset.univ : Finset (Fin r)).biUnion (part c) = Finset.univ by ext v; simp [part],
      card_univ]
  have h1 : 2 * (#(completeMultipartite c).edgeFinset : ℝ) +
      ∑ i : Fin r, (#(part c i) : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
    have h := two_mul_card_edgeFinset_completeMultipartite c
    have hsq : ∑ i : Fin r, (#(part c i)) ^ 2 ≤ n ^ 2 := calc
      ∑ i, (#(part c i)) ^ 2 = ∑ i, #(part c i) * #(part c i) := by simp [sq]
      _ ≤ ∑ i, #(part c i) * n := sum_le_sum fun i _ ↦
          Nat.mul_le_mul_left _ (by simpa [n] using card_le_univ (part c i))
      _ = n ^ 2 := by rw [← sum_mul, hsum_nat, sq]
    change 2 * #(completeMultipartite c).edgeFinset = n ^ 2 - ∑ i, (#(part c i)) ^ 2 at h
    exact_mod_cast (by omega : 2 * #(completeMultipartite c).edgeFinset +
      ∑ i, (#(part c i)) ^ 2 = n ^ 2)
  have hScard : (S.card : ℝ) = (r : ℝ) - 1 := by
    rw [card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have hSsum : ∑ i ∈ S, (#(part c i) : ℝ) = (n : ℝ) - (#(part c k) : ℝ) := by
    rw [← (by exact_mod_cast hsum_nat : ∑ i : Fin r, (#(part c i) : ℝ) = (n : ℝ))]
    exact sum_erase_eq_sub (mem_univ k)
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun i ↦ (#(part c i) : ℝ))
  rw [hSsum, hScard] at hcs
  have hsplit : ∑ i : Fin r, (#(part c i) : ℝ) ^ 2 =
      (#(part c k) : ℝ) ^ 2 + ∑ i ∈ S, (#(part c i) : ℝ) ^ 2 :=
    (add_sum_erase Finset.univ (fun i ↦ (#(part c i) : ℝ) ^ 2) (mem_univ k)).symm
  have hr_ne : (r : ℝ) ≠ 0 := by positivity
  have hid1 : (r : ℝ) * ((#(part c k) : ℝ) - (n : ℝ) / r) ^ 2 +
      ((r : ℝ) - 1) * ((n : ℝ) ^ 2 / r) =
      ((r : ℝ) - 1) * (#(part c k) : ℝ) ^ 2 + ((n : ℝ) - (#(part c k) : ℝ)) ^ 2 := by
    field_simp [hr_ne]; ring
  have hkey : (r : ℝ) * ((#(part c k) : ℝ) - (n : ℝ) / (r : ℝ)) ^ 2 ≤
      ((r : ℝ) - 1) * (∑ i : Fin r, (#(part c i) : ℝ) ^ 2 - (n : ℝ) ^ 2 / (r : ℝ)) := by
    rw [hsplit]; linarith
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hmul : 2 * ((1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2)) = (n : ℝ) ^ 2 - (n : ℝ) ^ 2 / (r : ℝ) :=
    by field_simp [hr_ne]
  have hrhs : 2 * ((1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) -
      (#(completeMultipartite c).edgeFinset : ℝ)) =
      ∑ i : Fin r, (#(part c i) : ℝ) ^ 2 - (n : ℝ) ^ 2 / (r : ℝ) := by linarith
  rw [hrhs]; nlinarith [sq_nonneg ((#(part c k) : ℝ) - (n : ℝ) / (r : ℝ))]

/-- Upper bound `| |P_k| - n/r | < m` from `e(K(c)) > t_r(n) - C` and `2(C + r) ≤ m²`. -/
theorem abs_part_card_sub_div_lt {V : Type*} [Fintype V] {r : ℕ} (hr : 2 ≤ r) (c : V → Fin r)
    {C m : ℝ} (hm : 0 ≤ m) (hCm : 2 * (C + (r : ℝ)) ≤ m ^ 2)
    (hcard : (turanNumber (Fintype.card V) r : ℝ) - C <
      (#(completeMultipartite c).edgeFinset : ℝ)) (k : Fin r) :
    |(#(Finset.univ.filter fun v ↦ c v = k) : ℝ) - (Fintype.card V : ℝ) / (r : ℝ)| < m := by
  have htur := turanNumber_ge_real (Fintype.card V) r (by omega)
  have hsq := part_card_sub_div_sq_le_of_card_edgeFinset_completeMultipartite hr c k
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' (by linarith) hm)

/-! ### 2. Shared Clique, Matching, and Counting Helpers -/

private lemma sym2_mem {V : Type*} (e : Sym2 V) : ∃ v : V, v ∈ e :=
  Sym2.ind (fun u _ ↦ ⟨u, by simp⟩) e
private noncomputable def edgeRep {V : Type*} (e : Sym2 V) : V := Classical.choose (sym2_mem e)
private lemma edgeRep_mem {V : Type*} (e : Sym2 V) : edgeRep e ∈ e :=
  Classical.choose_spec (sym2_mem e)
private noncomputable def edgeCol {V : Type*} {r : ℕ} (c : V → Fin r) (e : Sym2 V) : Fin r :=
  c (edgeRep e)

private lemma sym2_eq {V : Type*} {e : Sym2 V} {u v : V} (hu : u ∈ e) (hv : v ∈ e)
    (huv : u ≠ v) : e = s(u, v) := by
  induction e using Sym2.ind; simp only [Sym2.mem_iff, Sym2.eq_iff] at hu hv ⊢
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> tauto

private lemma s_ne_col {V : Type*} {r : ℕ} {c : V → Fin r} {a b p q : V}
    (h1 : c a = c b) (h2 : c p ≠ c q) : s(a, b) ≠ s(p, q) := fun h ↦ by
  rcases Sym2.mem_iff.mp (h ▸ (by simp : p ∈ s(p, q))) with rfl | rfl <;>
    rcases Sym2.mem_iff.mp (h ▸ (by simp : q ∈ s(p, q))) with rfl | rfl <;>
    exact h2 (by first | rfl | exact h1 | exact h1.symm)

private lemma le_cover_mul {α β : Type*} [DecidableEq β] (S : Finset β) (I : Finset α)
    (fib : α → Finset β) (B : ℕ) (hcov : S ⊆ I.biUnion fib)
    (hfib : ∀ i ∈ I, (fib i).Nonempty → (fib i).card ≤ B) : S.card ≤ I.card * B :=
  (card_le_card hcov).trans (card_biUnion_le.trans ((sum_le_sum fun i hi ↦ by
    by_cases h : (fib i).Nonempty
    · exact hfib i hi h
    · simp [not_nonempty_iff_eq_empty.mp h]).trans (by simp)))

private lemma card_lt_of_sdiff_lt {α : Type*} [DecidableEq α] (A B : Finset α)
    (h : (A \ B).card < (B \ A).card) : A.card < B.card := by
  have h1 := card_sdiff_add_card_inter A B; have h2 := card_sdiff_add_card_inter B A
  rw [inter_comm] at h2; omega

private lemma card_sdiff_fin {r : ℕ} (S : Finset (Fin r)) : (Finset.univ \ S).card = r - S.card :=
  by rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]

private lemma card_erase2 {r : ℕ} {a b : Fin r} (hab : a ≠ b) :
    ((Finset.univ.erase a).erase b).card = r - 2 := by
  rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin]; omega

private lemma card_zero_pairs {V : Type*} (S : Finset (Finset V))
    (h : ∀ C ∈ S, ∃ A B : Finset V,
      Disjoint A B ∧ A.card = 2 ∧ B.card = 2 ∧ A ⊆ C ∧ B ⊆ C ∧ C.card = 3) : S.card = 0 := by
  classical
  refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun C hC ↦ ?_)
  obtain ⟨A, B, hd, hA, hB, hAC, hBC, hC3⟩ := h C hC
  have := card_le_card (union_subset hAC hBC); rw [card_union_of_disjoint hd, hA, hB, hC3] at this
  omega

private lemma univ_le_mul {V : Type*} [Fintype V] {r U : ℕ} (c : V → Fin r)
    (hU : ∀ i : Fin r, #(part c i) ≤ U) : (Finset.univ : Finset V).card ≤ r * U := by
  classical
  rw [show (Finset.univ : Finset V) = Finset.univ.biUnion (part c) by ext v; simp [part]]
  exact (card_biUnion_le.trans (sum_le_sum fun i _ ↦ hU i)).trans_eq (by simp)

private lemma card_pow_le {V : Type*} [DecidableEq V] (S : Finset (Finset V)) (A W : Finset V)
    (k : ℕ) (hS : ∀ C ∈ S, A ⊆ C ∧ C \ A ⊆ W ∧ (C \ A).card = k) : S.card ≤ W.card ^ k := by
  have hle : S.card ≤ (W.powersetCard k).card := card_le_card_of_injOn (· \ A)
    (fun C hC ↦ mem_coe.mpr (mem_powersetCard.mpr ⟨(hS C hC).2.1, (hS C hC).2.2⟩))
    fun C1 hC1 C2 hC2 heq ↦ by
      dsimp only at heq
      rw [← sdiff_union_of_subset (hS C1 hC1).1, ← sdiff_union_of_subset (hS C2 hC2).1, heq]
  rw [card_powersetCard] at hle; exact hle.trans (Nat.choose_le_pow W.card k)

section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} {c : V → Fin r}

private lemma ce_unpk {e : Sym2 V} (he : e ∈ G.monoEdges c) :
    ∃ u v : V, e = s(u, v) ∧ u ≠ v ∧ G.Adj u v ∧ c u = c v := by
  induction e using Sym2.ind; rw [SimpleGraph.mem_monoEdges] at he; exact ⟨_, _, rfl, he.1.ne, he⟩

private lemma ce_adj {e : Sym2 V} (he : e ∈ G.monoEdges c) {a b : V} (ha : a ∈ e) (hb : b ∈ e)
    (hab : a ≠ b) : G.Adj a b := by
  obtain ⟨u, v, rfl, -, hadj, -⟩ := ce_unpk he
  rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with rfl | rfl <;>
    first | exact (hab rfl).elim | exact hadj | exact hadj.symm

private lemma ce_col {e : Sym2 V} (he : e ∈ G.monoEdges c) {u v : V} (hu : u ∈ e)
    (hv : v ∈ e) : c u = c v := by
  induction e using Sym2.ind
  rw [SimpleGraph.mem_monoEdges] at he; simp only [Sym2.mem_iff] at hu hv
  have h2 := he.2.symm
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> first | rfl | exact he.2 | exact h2

private lemma ce_col_eq {e : Sym2 V} (he : e ∈ G.monoEdges c) {v : V} (hv : v ∈ e) :
    c v = edgeCol c e := ce_col he hv (edgeRep_mem e)
end

section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} {c : V → Fin r}

private lemma clique_has_ce (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r)
    {C : Finset V} (hC : G.IsNClique (r + 1) C) : ∃ e ∈ G.monoEdges c, e.toFinset ⊆ C := by
  have hnc : ¬ (G.deleteEdges (G.monoEdges c : Set (Sym2 V))).IsClique (C : Set V) := fun hcl ↦
    (G.colorable_deleteEdges_monoEdges c).cliqueFree (Nat.lt_succ_self r) C ⟨hcl, hC.card_eq⟩
  simp only [isClique_iff, Set.Pairwise, mem_coe, not_forall] at hnc
  obtain ⟨u, hu, v, hv, huv, hna⟩ := hnc
  exact ⟨s(u, v), Classical.byContradiction
      fun hns ↦ hna (deleteEdges_adj.mpr ⟨hC.isClique hu hv huv, hns⟩),
    fun w hw ↦ (Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hw)).elim (· ▸ hu) (· ▸ hv)⟩

section
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma mc_unpk {f : Sym2 V} (hf : f ∈ missingCrossEdges G c) :
    ∃ a b : V, f = s(a, b) ∧ c a ≠ c b ∧ ¬ G.Adj a b := by
  induction f using Sym2.ind; rw [mk'_mem_missingCrossEdges_iff] at hf; exact ⟨_, _, rfl, hf⟩

private lemma ce_card2 {e : Sym2 V} (he : e ∈ G.monoEdges c) : e.toFinset.card = 2 := by
  obtain ⟨u, v, rfl, huv, -, -⟩ := ce_unpk he; rw [Sym2.toFinset_mk_eq, card_pair huv]

private lemma ce_eq_toFinset {e1 e2 : Sym2 V} (he1 : e1 ∈ G.monoEdges c)
    (ht : e1.toFinset = e2.toFinset) : e1 = e2 := by
  obtain ⟨u, v, rfl, huv, -, -⟩ := ce_unpk he1
  have hm : ∀ w, w ∈ s(u, v) → w ∈ e2 :=
    fun w hw ↦ Sym2.mem_toFinset.mp (ht ▸ Sym2.mem_toFinset.mpr hw)
  exact (sym2_eq (hm u (by simp)) (hm v (by simp)) huv).symm

private lemma match_eq
    (hm : ∀ e1 ∈ G.monoEdges c, ∀ e2 ∈ G.monoEdges c,
      e1 ≠ e2 → Disjoint e1.toFinset e2.toFinset)
    {e1 e2 : Sym2 V} (he1 : e1 ∈ G.monoEdges c) (he2 : e2 ∈ G.monoEdges c) {v : V}
    (hv1 : v ∈ e1) (hv2 : v ∈ e2) : e1 = e2 :=
  by_contra fun hne ↦ Finset.disjoint_left.mp (hm e1 he1 e2 he2 hne)
    (Sym2.mem_toFinset.mpr hv1) (Sym2.mem_toFinset.mpr hv2)

private lemma adj_nmiss {u v : V} (hcol : c u ≠ c v)
    (hmiss : s(u, v) ∉ missingCrossEdges G c) : G.Adj u v :=
  by_contra fun hn ↦ hmiss ((mk'_mem_missingCrossEdges_iff G c).mpr ⟨hcol, hn⟩)
end

private lemma good_card_ge (G : SimpleGraph V) [DecidableRel G.Adj] {L M : ℕ} (c : V → Fin r)
    (hL : ∀ i : Fin r, L ≤ #(part c i)) (hM : #(missingCrossEdges G c) ≤ M) (i : Fin r) :
    L - M ≤ #((part c i).filter fun v ↦ ∀ f ∈ missingCrossEdges G c, v ∉ f) := by
  let good := (part c i).filter fun v ↦ ∀ f ∈ missingCrossEdges G c, v ∉ f
  have hsub : part c i \ good ⊆ (missingCrossEdges G c).biUnion fun f ↦ f.toFinset ∩ part c i :=
    fun v hv ↦ by
      rw [mem_sdiff] at hv; simp only [good, mem_filter, not_and, not_forall] at hv
      obtain ⟨f, hf, hvf⟩ := hv.2 hv.1; exact mem_biUnion.mpr ⟨f, hf, mem_inter.mpr
        ⟨Sym2.mem_toFinset.mpr (by simpa using hvf), mem_filter.mpr hv.1⟩⟩
  have h1 : ∀ f ∈ missingCrossEdges G c, (f.toFinset ∩ part c i).card ≤ 1 := fun f hf ↦
    card_le_one.mpr fun x hx y hy ↦ by_contra fun hxy ↦ by
      rw [mem_inter, Sym2.mem_toFinset, mem_filter] at hx hy
      exact ((mk'_mem_missingCrossEdges_iff G c).mp (sym2_eq hx.1 hy.1 hxy ▸ hf)).1
        (hx.2.2.trans hy.2.2.symm)
  have hbad := (le_cover_mul (part c i \ good) (missingCrossEdges G c) _ 1 hsub
    fun f hf _ ↦ h1 f hf).trans_eq (mul_one _)
  have hsplit := card_sdiff_add_card_eq_card
    (filter_subset (s := part c i) fun v ↦ ∀ f ∈ missingCrossEdges G c, v ∉ f)
  have hLP : L ≤ #(part c i) := hL i
  change (part c i \ good).card + good.card = #(part c i) at hsplit
  change L - M ≤ good.card; omega

private lemma card_col1_le (c : V → Fin r) (S : Finset (Finset V)) (A : Finset V)
    (J : Finset (Fin r)) {U : ℕ} (hU : ∀ j ∈ J, #(part c j) ≤ U)
    (hS : ∀ C ∈ S, A ⊆ C ∧ (∀ v ∈ C, v ∈ A ∨ c v ∈ J) ∧ ∀ j ∈ J, (C ∩ part c j).card = 1) :
    S.card ≤ U ^ J.card := by
  have hnon : ∀ C ∈ S, ∀ j : J, ∃ v : V, v ∈ C ∩ part c j.1 := fun C hC j ↦
    card_pos.mp (by rw [(hS C hC).2.2 j.1 j.2]; omega)
  let toT (C : {C : Finset V // C ∈ S}) : (j : J) → {v : V // v ∈ part c j.1} := fun j ↦
    ⟨Classical.choose (hnon C.1 C.2 j), (mem_inter.mp (Classical.choose_spec (hnon C.1 C.2 j))).2⟩
  have hEq : ∀ C (hC : C ∈ S), C = A ∪ Finset.univ.image fun j : J ↦ (toT ⟨C, hC⟩ j).1 :=
    fun C hC ↦ by
      ext w; simp only [mem_union, mem_image, mem_univ, true_and]
      refine ⟨fun hw ↦ ((hS C hC).2.1 w hw).imp id fun hcJ ↦ ⟨⟨c w, hcJ⟩,
          card_le_one.mp ((hS C hC).2.2 (c w) hcJ).le _ (Classical.choose_spec
            (hnon C hC ⟨c w, hcJ⟩)) w (mem_inter.mpr ⟨hw, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩)⟩,
        fun h ↦ h.elim (fun hA ↦ (hS C hC).1 hA)
          fun ⟨j, hj⟩ ↦ hj ▸ (mem_inter.mp (Classical.choose_spec (hnon C hC j))).1⟩
  calc S.card = Fintype.card {C : Finset V // C ∈ S} := (Fintype.card_coe S).symm
    _ ≤ Fintype.card ((j : J) → {v : V // v ∈ part c j.1}) := Fintype.card_le_of_injective toT
        fun C1 C2 heq ↦ Subtype.ext (by rw [hEq C1.1 C1.2, hEq C2.1 C2.2, heq])
    _ = ∏ j : J, #(part c j.1) := by
        rw [Fintype.card_pi]; exact prod_congr rfl fun j _ ↦ Fintype.card_coe _
    _ ≤ ∏ _j : J, U := prod_le_prod fun j _ ↦ hU j.1 j.2
    _ = U ^ J.card := by rw [prod_const, card_univ, Fintype.card_coe]

private lemma clique_ext_ge (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (c : V → Fin r)
    (A : Finset V) (J : Finset (Fin r)) (good : Fin r → Finset V)
    (hA_cl : G.IsClique (A : Set V)) (hA_col : ∀ v ∈ A, c v ∉ J)
    (hgood_col : ∀ j ∈ J, ∀ v ∈ good j, c v = j)
    (hgood_adjA : ∀ j ∈ J, ∀ v ∈ good j, ∀ u ∈ A, G.Adj u v)
    (hgood_adj : ∀ j1 ∈ J, ∀ j2 ∈ J, j1 ≠ j2 → ∀ v1 ∈ good j1, ∀ v2 ∈ good j2, G.Adj v1 v2)
    (hcard_eq : A.card + J.card = r + 1) (hm : ∀ j ∈ J, m ≤ #(good j)) :
    m ^ J.card ≤ #((G.cliqueFinset (r + 1)).filter fun C ↦ A ⊆ C ∧
      (∀ v ∈ C, c v ∉ J → v ∈ A) ∧ ∀ j ∈ J, (C ∩ part c j).card = 1 ∧ C ∩ part c j ⊆ good j) := by
  let T := (j : J) → {v : V // v ∈ good j.1}
  let Target := (G.cliqueFinset (r + 1)).filter fun C ↦ A ⊆ C ∧
    (∀ v ∈ C, c v ∉ J → v ∈ A) ∧ ∀ j ∈ J, (C ∩ part c j).card = 1 ∧ C ∩ part c j ⊆ good j
  let mkC (f : T) : Finset V := A ∪ Finset.univ.image fun j : J ↦ (f j).1
  have hfc : ∀ (f : T) (j : J), c (f j).1 = j.1 := fun f j ↦ hgood_col j.1 j.2 _ (f j).2
  have hinter : ∀ f (j : J), mkC f ∩ part c j.1 = {(f j).1} := fun f j ↦ by
    ext w; simp only [mkC, mem_inter, mem_union, mem_image, mem_univ, true_and, mem_filter, part,
      mem_singleton]
    refine ⟨?_, fun h ↦ h ▸ ⟨Or.inr ⟨j, rfl⟩, hfc f j⟩⟩
    rintro ⟨hw | ⟨k, rfl⟩, hcw⟩
    · exact (hA_col w hw (hcw ▸ j.2)).elim
    · exact congrArg (fun x : J ↦ (f x).1) (Subtype.ext ((hfc f k).symm.trans hcw))
  have hmem : ∀ f : T, mkC f ∈ Target := fun f ↦ by
    have hdisj : Disjoint A (Finset.univ.image fun j : J ↦ (f j).1) := Finset.disjoint_left.mpr
      fun w hwA hwI ↦ let ⟨j, _, hj⟩ := mem_image.mp hwI; hA_col _ hwA (hj ▸ (hfc f j).symm ▸ j.2)
    have hinj_f : Function.Injective (fun j : J ↦ (f j).1) := fun j1 j2 h ↦
      Subtype.ext ((hfc f j1).symm.trans ((congrArg c h).trans (hfc f j2)))
    have hcardC : (mkC f).card = r + 1 := by
      dsimp only [mkC]; rw [card_union_of_disjoint hdisj, card_image_of_injective _ hinj_f,
        card_univ, Fintype.card_coe, hcard_eq]
    have hcl : G.IsClique (↑(mkC f) : Set V) := fun x hx y hy hxy ↦ by
      rw [mem_coe] at hx hy; dsimp only [mkC] at hx hy; rw [mem_union, mem_image] at hx hy
      rcases hx with hx | ⟨jx, _, rfl⟩ <;> rcases hy with hy | ⟨jy, _, rfl⟩
      · exact hA_cl hx hy hxy
      · exact hgood_adjA jy.1 jy.2 _ (f jy).2 x hx
      · exact (hgood_adjA jx.1 jx.2 _ (f jx).2 y hy).symm
      · exact hgood_adj jx.1 jx.2 jy.1 jy.2
          (fun h ↦ hxy (congrArg (fun k ↦ (f k).1) (Subtype.ext h))) _ (f jx).2 _ (f jy).2
    refine mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ⟨hcl, hcardC⟩, subset_union_left,
      fun v hv hnv ↦ (mem_union.mp hv).elim id fun hw ↦
        let ⟨j, _, hj⟩ := mem_image.mp hw; (hnv (hj ▸ (hfc f j).symm ▸ j.2)).elim,
      fun j hj ↦ ⟨by rw [hinter f ⟨j, hj⟩, card_singleton],
        by rw [hinter f ⟨j, hj⟩]; exact singleton_subset_iff.mpr (f ⟨j, hj⟩).2⟩⟩
  have hinj : Function.Injective mkC := fun f1 f2 heq ↦ funext fun j ↦
    Subtype.ext (singleton_injective ((hinter f1 j).symm.trans (heq ▸ hinter f2 j)))
  calc m ^ J.card = ∏ _j : J, m := by rw [prod_const, card_univ, Fintype.card_coe]
    _ ≤ ∏ j : J, Fintype.card {v : V // v ∈ good j.1} :=
        prod_le_prod fun j _ ↦ by rw [Fintype.card_coe]; exact hm j.1 j.2
    _ ≤ Target.card := by
        rw [← Fintype.card_pi, ← Fintype.card_coe Target]
        exact Fintype.card_le_of_injective (fun f ↦ ⟨mkC f, hmem f⟩)
          fun _ _ h ↦ hinj (congrArg Subtype.val h)

private lemma clique_ext_nmiss (G : SimpleGraph V) [DecidableRel G.Adj] {L M : ℕ}
    (c : V → Fin r) (A : Finset V) (J : Finset (Fin r)) (hA_cl : G.IsClique (A : Set V))
    (hA_col : ∀ v ∈ A, c v ∉ J) (hcard_eq : A.card + J.card = r + 1)
    (hL : ∀ i : Fin r, L ≤ #(part c i)) (hM : #(missingCrossEdges G c) ≤ M) :
    (L - M) ^ J.card ≤ #((G.cliqueFinset (r + 1)).filter fun C ↦
      A ⊆ C ∧ (∀ v ∈ C, c v ∉ J → v ∈ A) ∧ ∀ j ∈ J, (C ∩ part c j).card = 1) := by
  let good (i : Fin r) := (part c i).filter fun v ↦ ∀ f ∈ missingCrossEdges G c, v ∉ f
  have hgc : ∀ j : Fin r, ∀ v ∈ good j, c v = j :=
    fun j v hv ↦ (mem_filter.mp (mem_filter.mp hv).1).2
  refine (clique_ext_ge G c A J good hA_cl hA_col (fun j _ ↦ hgc j)
    (fun j hj v hv u hu ↦ adj_nmiss (fun h ↦ hA_col u hu ((h.trans (hgc j v hv)) ▸ hj))
      fun hf ↦ (mem_filter.mp hv).2 s(u, v) hf (by simp))
    (fun j1 _ j2 _ hj v1 hv1 v2 hv2 ↦ adj_nmiss
      ((hgc j1 v1 hv1).symm ▸ (hgc j2 v2 hv2).symm ▸ hj)
      fun hf ↦ (mem_filter.mp hv2).2 s(v1, v2) hf (by simp))
    hcard_eq fun j _ ↦ good_card_ge G c hL hM j).trans (card_le_card fun C hC ↦ ?_)
  simp only [mem_filter] at hC ⊢; exact ⟨hC.1, hC.2.1, hC.2.2.1, fun j hj ↦ (hC.2.2.2 j hj).1⟩

section
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma uniq_ce_cols {e : Sym2 V} (he : e ∈ G.monoEdges c) {i0 : Fin r}
    (hi0 : ∀ v ∈ e, c v = i0) {C : Finset V} (hC : G.IsNClique (r + 1) C) (hesub : e.toFinset ⊆ C)
    (huniq : ∀ e' ∈ G.monoEdges c, e'.toFinset ⊆ C → e' = e) :
    C ∩ part c i0 = e.toFinset ∧ ∀ j ∈ (Finset.univ : Finset (Fin r)).erase i0,
      (C ∩ part c j).card = 1 := by
  let J := Finset.univ.erase i0; have hr1 : 1 ≤ r := Fin.pos i0
  have hJcard : J.card = r - 1 := by
    rw [card_erase_of_mem (mem_univ i0), card_univ, Fintype.card_fin]
  have hi0_eq : C ∩ part c i0 = e.toFinset := by
    ext w; rw [mem_inter, mem_filter, Sym2.mem_toFinset]
    refine ⟨fun ⟨hwC, _, hw0⟩ ↦ by_contra fun hnw ↦ ?_,
      fun hw ↦ ⟨hesub (Sym2.mem_toFinset.mpr hw), mem_univ _, hi0 w hw⟩⟩
    obtain ⟨a, ha⟩ := sym2_mem e
    have hmem : s(w, a) ∈ G.monoEdges c := SimpleGraph.mem_monoEdges.mpr
      ⟨hC.isClique hwC (hesub (Sym2.mem_toFinset.mpr ha)) (fun h ↦ hnw (h ▸ ha)),
        hw0.trans (hi0 a ha).symm⟩
    have hsub : s(w, a).toFinset ⊆ C := fun z hz ↦
      (Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hz)).elim (· ▸ hwC)
        (· ▸ hesub (Sym2.mem_toFinset.mpr ha))
    exact hnw (huniq s(w, a) hmem hsub ▸ (by simp : w ∈ s(w, a)))
  have hj_le : ∀ j ∈ J, (C ∩ part c j).card ≤ 1 := fun j hj ↦ card_le_one.mpr fun x hx y hy ↦ by
    by_contra hxy; rw [mem_inter] at hx hy
    have hmem : s(x, y) ∈ G.monoEdges c := SimpleGraph.mem_monoEdges.mpr
      ⟨hC.isClique hx.1 hy.1 hxy, (mem_filter.mp hx.2).2.trans (mem_filter.mp hy.2).2.symm⟩
    have hsub : s(x, y).toFinset ⊆ C := fun z hz ↦
      (Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hz)).elim (· ▸ hx.1) (· ▸ hy.1)
    exact (mem_erase.mp hj).1 ((mem_filter.mp hx.2).2.symm.trans
      (hi0 x ((huniq s(x, y) hmem hsub) ▸ (by simp : x ∈ s(x, y)))))
  have hsumC : C.card = (C ∩ part c i0).card + ∑ k ∈ J, (C ∩ part c k).card := by
    conv_lhs => rw [show C = (Finset.univ : Finset (Fin r)).biUnion (fun i ↦ C ∩ part c i) by
        ext w; simp [part], card_biUnion fun i1 _ i2 _ hii ↦ Finset.disjoint_left.mpr
          fun w hw1 hw2 ↦
        hii ((mem_filter.mp (mem_inter.mp hw1).2).2.symm.trans
          (mem_filter.mp (mem_inter.mp hw2).2).2)]
    exact (add_sum_erase Finset.univ (fun k ↦ (C ∩ part c k).card) (mem_univ i0)).symm
  rw [hi0_eq, ce_card2 he, hC.card_eq] at hsumC; refine ⟨hi0_eq, fun j hj ↦ ?_⟩
  have hle1 := hj_le j hj; by_contra hne1
  have hlt : ∑ k ∈ J, (C ∩ part c k).card < J.card := by
    rw [← add_sum_erase J (fun k ↦ (C ∩ part c k).card) hj]
    have hsum : ∑ k ∈ J.erase j, (C ∩ part c k).card ≤ ∑ _k ∈ J.erase j, 1 :=
      sum_le_sum fun k hk ↦ hj_le k (mem_of_mem_erase hk)
    have hlt1 : (J.erase j).card < J.card := card_erase_lt_of_mem hj
    simp only [sum_const, smul_eq_mul, mul_one] at hsum; omega
  rw [hJcard] at hlt; omega
end

private lemma fiber_uniq_ce_le (G : SimpleGraph V) [DecidableRel G.Adj] {U : ℕ} (c : V → Fin r)
    (S : Finset (Finset V)) (e : Sym2 V) (he : e ∈ G.monoEdges c) (B : Finset V)
    (Scol : Finset (Fin r)) (hU : ∀ i : Fin r, #(part c i) ≤ U)
    (hS : ∀ C ∈ S, G.IsNClique (r + 1) C ∧ e.toFinset ⊆ C ∧ B ⊆ C ∧
      ∀ e' ∈ G.monoEdges c, e'.toFinset ⊆ C → e' = e)
    (he_col : edgeCol c e ∈ Scol) (hrep : ∀ i ∈ Scol, i = edgeCol c e ∨ ∃ v ∈ B, c v = i) :
    S.card ≤ U ^ (r - Scol.card) := by
  let J : Finset (Fin r) := Finset.univ \ Scol
  have hi0 : ∀ v ∈ e, c v = edgeCol c e := fun v hv ↦ ce_col_eq he hv
  rw [← card_sdiff_fin Scol]
  refine card_col1_le c S (e.toFinset ∪ B) J (fun j _ ↦ hU j) fun C hC ↦ ?_
  obtain ⟨hCcl, heC, hBC, huniq⟩ := hS C hC
  obtain ⟨hcolE, hcolJ⟩ := uniq_ce_cols he hi0 hCcl heC huniq
  refine ⟨union_subset heC hBC, fun v hv ↦ ?_, fun j hj ↦
    hcolJ j (mem_erase.mpr ⟨fun h ↦ (mem_sdiff.mp hj).2 (h ▸ he_col), mem_univ _⟩)⟩
  by_cases hcv : c v ∈ Scol
  · left; by_cases h0 : c v = edgeCol c e
    · exact mem_union_left _ (hcolE ▸ mem_inter.mpr ⟨hv, mem_filter.mpr ⟨mem_univ _, h0⟩⟩)
    · obtain ⟨z, hzB, hcz⟩ := (hrep (c v) hcv).resolve_left h0
      exact mem_union_right _ ((card_le_one.mp (hcolJ (c v) (mem_erase.mpr ⟨h0, mem_univ _⟩)).le
        v (mem_inter.mpr ⟨hv, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩)
        z (mem_inter.mpr ⟨hBC hzB, mem_filter.mpr ⟨mem_univ _, hcz⟩⟩)) ▸ hzB)
  · right; exact mem_sdiff.mpr ⟨mem_univ _, hcv⟩

private lemma le_ce_mul (G : SimpleGraph V) [DecidableRel G.Adj] {B : ℕ} (c : V → Fin r)
    (S : Finset (Finset V)) (hcov : ∀ C ∈ S, ∃ e ∈ G.monoEdges c, e.toFinset ⊆ C)
    (hB : ∀ e ∈ G.monoEdges c, (S.filter fun C ↦ e.toFinset ⊆ C).card ≤ B) :
    S.card ≤ #(G.monoEdges c) * B :=
  le_cover_mul S (G.monoEdges c) _ B (fun C hC ↦
      let ⟨e, he, hs⟩ := hcov C hC; mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨hC, hs⟩⟩)
    fun e he _ ↦ hB e he
end

/-! ### 3. Covering Number, Upper Bounds, Lower Bounds, and Matching Property -/

/-- Picking one endpoint from each class-edge yields a `K_{r+1}`-covering set. -/
theorem cliqueCoveringNumber_le_card_classEdges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r) :
    cliqueCoveringNumber G (r + 1) ≤ #(G.monoEdges c) := by
  classical
  refine (cliqueCoveringNumber_le_card G (S := (G.monoEdges c).image edgeRep) ?_).trans
    card_image_le
  rw [isCliqueCoveringSet_def]; intro C hC; obtain ⟨e, he, hesub⟩ := clique_has_ce G c hC
  exact ⟨edgeRep e, hesub (Sym2.mem_toFinset.mpr (edgeRep_mem e)), mem_image_of_mem _ he⟩

/-- Every `(r + 1)`-clique contains a class-edge, giving
`#(G.cliqueFinset (r + 1)) ≤ #(G.monoEdges c) * n^{r-1}`. -/
theorem card_cliqueFinset_le_of_card_classEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r) :
    #(G.cliqueFinset (r + 1)) ≤ #(G.monoEdges c) * (Fintype.card V) ^ (r - 1) := by
  refine le_ce_mul G c _ (fun C hC ↦ clique_has_ce G c (mem_cliqueFinset_iff.mp hC)) fun e he ↦ ?_
  simpa [card_univ] using card_pow_le _ e.toFinset Finset.univ (r - 1) fun C hC ↦ by
    simp only [mem_filter, mem_cliqueFinset_iff] at hC; exact ⟨hC.2, subset_univ _, by
      rw [card_sdiff_of_subset hC.2, hC.1.card_eq, ce_card2 he]; omega⟩

/-- Tighter upper bound when all class-edges form a matching inside a single part `i0`. -/
theorem card_cliqueFinset_le_of_mono_classEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r) (i0 : Fin r)
    (hmono : ∀ u v : V, s(u, v) ∈ G.monoEdges c → c u = i0)
    (hmatch : ∀ e1 ∈ G.monoEdges c, ∀ e2 ∈ G.monoEdges c,
      e1 ≠ e2 → Disjoint e1.toFinset e2.toFinset)
    {M : ℕ} (hM : ∀ i : Fin r, #(Finset.univ.filter fun v ↦ c v = i) ≤ M) :
    #(G.cliqueFinset (r + 1)) ≤ #(G.monoEdges c) * M ^ (r - 1) := by
  refine le_ce_mul G c _ (fun C hC ↦ clique_has_ce G c (mem_cliqueFinset_iff.mp hC)) fun e he ↦ ?_
  obtain ⟨a, b, rfl, -, -, -⟩ := ce_unpk he
  have hec : edgeCol c s(a, b) = i0 :=
    (ce_col_eq he (by simp : a ∈ s(a, b))).symm.trans (hmono a b he)
  simpa [card_singleton] using fiber_uniq_ce_le G c _ s(a, b) he ∅ {i0} hM
    (fun C hC ↦ by
      simp only [mem_filter, mem_cliqueFinset_iff] at hC
      refine ⟨hC.1, hC.2, empty_subset _, fun e' he' hsub' ↦ ?_⟩
      obtain ⟨u, w, rfl, -, -, -⟩ := ce_unpk he'; by_contra hne
      have hua : u ≠ a := fun h ↦ hne
        (match_eq hmatch he' he (v := a) (h ▸ (by simp : u ∈ s(u, w))) (by simp))
      have hm : s(u, a) ∈ G.monoEdges c := SimpleGraph.mem_monoEdges.mpr
        ⟨hC.1.isClique (hsub' (by simp)) (hC.2 (by simp)) hua,
          (hmono u _ he').trans (hmono a b he).symm⟩
      exact absurd (match_eq hmatch hm he (v := a) (by simp) (by simp)) fun h ↦
        hne (match_eq hmatch he' he (v := u) (by simp) (h ▸ (by simp : u ∈ s(u, a)))))
    (mem_singleton.mpr hec) fun i hi ↦ Or.inl ((mem_singleton.mp hi).trans hec.symm)

/-- Explicit balanced graph in `ℋ` with all `s` class-edges in part `0` and
`#(H.cliqueFinset (r + 1)) ≤ s * (n / r + 1) ^ (r - 1)`. -/
theorem exists_mem_familyH_and_card_cliqueFinset_le {V : Type*} [Fintype V] [DecidableEq V]
    {r s t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) (hts : t < s) (hn : 2 * s ≤ Fintype.card V / r) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      FamilyH r s t H ∧ #(H.cliqueFinset (r + 1)) ≤ s * (Fintype.card V / r + 1) ^ (r - 1) := by
  classical
  let n : ℕ := Fintype.card V; let e : V ≃ Fin n := Fintype.equivFin V
  let c : V → Fin r := fun v ↦ ⟨(e v).1 % r, Nat.mod_lt _ (by omega)⟩
  let pt (m : ℕ) (hm : m < n) : V := e.symm ⟨m, hm⟩
  have hpt : ∀ m hm, (e (pt m hm)).1 = m := fun m hm ↦ by simp [pt]
  have hcpt : ∀ m hm, c (pt m hm) = ⟨m % r, Nat.mod_lt _ (by omega)⟩ :=
    fun m hm ↦ Fin.ext (by simp [c, hpt])
  have hn_ge : 2 * s * r ≤ n := (Nat.mul_le_mul_right r hn).trans (Nat.div_mul_le_self n r)
  have h1n : 1 < n := by nlinarith
  have hlt : ∀ k : Fin s, 2 * k.1 * r < n ∧ (2 * k.1 + 1) * r < n := fun k ↦ by
    have hk := k.2; have h1 : (2 * k.1 + 1) * r < 2 * s * r := by nlinarith
    exact ⟨(by nlinarith : 2 * k.1 * r < (2 * k.1 + 1) * r).trans (h1.trans_le hn_ge),
      h1.trans_le hn_ge⟩
  let ef (k : Fin s) := s(pt (2 * k.1 * r) (hlt k).1, pt ((2 * k.1 + 1) * r) (hlt k).2)
  let mf (k : Fin (s - t)) := s(pt 1 h1n, pt (2 * k.1 * r) (hlt ⟨k.1, by omega⟩).1)
  let Ea := Finset.univ.image ef; let Ed := Finset.univ.image mf
  have hdiag : ∀ u : V, s(u, u) ∉ Ea := fun u hu ↦ by
    obtain ⟨k, -, hmk⟩ := mem_image.mp hu; rcases Sym2.eq_iff.mp hmk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact absurd (by simpa [hpt] using congrArg (fun v ↦ (e v).1) (h1.trans h2.symm))
        (by nlinarith)
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ ((completeMultipartite c).Adj u v ∧ s(u, v) ∉ Ed) ∨ s(u, v) ∈ Ea
      symm := ⟨fun _ _ h ↦ by
        rw [Sym2.eq_swap]; exact h.elim (fun ⟨ha, hd⟩ ↦ Or.inl ⟨ha.symm, hd⟩) Or.inr⟩
      loopless := ⟨fun u h ↦
        h.elim (fun ⟨ha, _⟩ ↦ (completeMultipartite c).loopless.irrefl u ha) (hdiag u)⟩ }
  let hHdec : DecidableRel H.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))
  have hc_iff : ∀ u v : V, c u = c v ↔ (e u).1 % r = (e v).1 % r := fun _ _ ↦ Fin.ext_iff
  have hef0 : ∀ k x, x ∈ ef k → c x = ⟨0, by omega⟩ := fun k x hx ↦ by
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp [hcpt, Nat.mul_mod_left]
  have hEa0 : ∀ f ∈ Ea, ∀ u v : V, f = s(u, v) → c u = ⟨0, by omega⟩ ∧ c v = ⟨0, by omega⟩ := by
    rintro f hf u v rfl; obtain ⟨k, -, hmk⟩ := mem_image.mp hf
    exact ⟨hef0 k u (hmk ▸ by simp), hef0 k v (hmk ▸ by simp)⟩
  have hEdc : ∀ f ∈ Ed, ∀ u v : V, f = s(u, v) → c u ≠ c v := by
    rintro f hf u v rfl; obtain ⟨k, -, hmk⟩ := mem_image.mp hf
    have hmod : c (pt 1 h1n) ≠ c (pt (2 * k.1 * r) (hlt ⟨k.1, by omega⟩).1) := fun h ↦ by
      have h' := congrArg Fin.val h; simp [hcpt, Nat.mod_eq_of_lt hr, Nat.mul_mod_left] at h'
    rcases Sym2.eq_iff.mp hmk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      [exact h1 ▸ h2 ▸ hmod; exact h1 ▸ h2 ▸ hmod.symm]
  have hce : H.monoEdges c = Ea := by
    ext f; induction f using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_monoEdges]; exact ⟨fun ⟨ha, hc⟩ ↦ ha.elim
        (fun ⟨ha', _⟩ ↦ ((completeMultipartite_adj c u v).mp ha' hc).elim) id,
      fun hf ↦ ⟨Or.inr hf, (hEa0 _ hf u v rfl).1.trans (hEa0 _ hf u v rfl).2.symm⟩⟩
  have hme : missingCrossEdges H c = Ed := by
    ext f; induction f using Sym2.ind with | _ u v =>
    rw [mk'_mem_missingCrossEdges_iff]; refine ⟨fun ⟨hc, hn⟩ ↦ by_contra
        fun hd ↦ hn (Or.inl ⟨(completeMultipartite_adj c u v).mpr hc, hd⟩),
      fun hf ↦ ⟨hEdc _ hf u v rfl, fun ha ↦ ha.elim (fun ⟨_, hd⟩ ↦ hd hf)
        fun h ↦ let hc := hEa0 _ h u v rfl; hEdc _ hf u v rfl (hc.1.trans hc.2.symm)⟩⟩
  have hd2 : ∀ k v, v ∈ ef k → ((e v).1 / r) / 2 = k.1 := fun k v hv ↦ by
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> (rw [hpt, Nat.mul_div_cancel _ (by omega)]; omega)
  have heinj : Function.Injective ef := fun k1 k2 heq ↦ Fin.ext
    ((hd2 k1 _ (by simp [ef])).symm.trans
      (hd2 k2 _ (heq ▸ (by simp [ef] : pt (2 * k1.1 * r) (hlt k1).1 ∈ ef k1))))
  have hminj : Function.Injective mf := fun k1 k2 heq ↦ by
    have hm : pt (2 * k1.1 * r) (hlt ⟨k1.1, by omega⟩).1 ∈ mf k2 :=
      heq ▸ (by simp [mf] : pt (2 * k1.1 * r) (hlt ⟨k1.1, by omega⟩).1 ∈ mf k1)
    rcases Sym2.mem_iff.mp hm with h | h <;>
      have hv := congrArg (fun v ↦ (e v).1) h <;> simp only [hpt] at hv
    · have := congrArg (· % r) hv; simp [Nat.mul_mod_left, Nat.mod_eq_of_lt hr] at this
    · exact Fin.ext (Nat.mul_right_cancel (by omega : 0 < 2 * r) (by linarith))
  have hcc : #(H.monoEdges c) = s := by rw [hce, card_image_of_injective _ heinj]; simp
  have hmc : #(missingCrossEdges H c) = s - t := by
    rw [hme, card_image_of_injective _ hminj]; simp
  have hcm : ∀ e1 ∈ H.monoEdges c, ∀ e2 ∈ H.monoEdges c,
      e1 ≠ e2 → Disjoint e1.toFinset e2.toFinset := fun e1 he1 e2 he2 hne ↦ by
    rw [hce, mem_image] at he1 he2; obtain ⟨k1, -, rfl⟩ := he1; obtain ⟨k2, -, rfl⟩ := he2
    exact Finset.disjoint_left.mpr fun v hv1 hv2 ↦ hne (congrArg ef (Fin.ext
      ((hd2 k1 v (Sym2.mem_toFinset.mp hv1)).symm.trans (hd2 k2 v (Sym2.mem_toFinset.mp hv2)))))
  have hcomp : #(completeMultipartite c).edgeFinset = turanNumber n r := by
    change #(completeMultipartite c).edgeFinset = #(turanGraph n r).edgeFinset
    refine card_bij (fun f _ ↦ f.map e)
      (fun f hf ↦ by induction f using Sym2.ind; simpa [turanGraph_adj, hc_iff] using hf)
      (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h)
      (fun g hg ↦ by induction g using Sym2.ind with | _ a b =>
        exact ⟨s(e.symm a, e.symm b), by simpa [turanGraph_adj, hc_iff] using hg, by simp⟩)
  have hed : #H.edgeFinset = turanNumber n r + t := by
    have hs := card_edgeFinset_add_card_missingCrossEdges H c; rw [hmc, hcomp, hcc] at hs; omega
  have hinc : ∀ u v : V,
      s(u, v) ∈ missingCrossEdges H c → u ∈ classEdgeVertices H c ∨ v ∈ classEdgeVertices H c :=
    fun u v huv ↦ by
      rw [hme, mem_image] at huv; obtain ⟨k, -, hmk⟩ := huv
      have he_in : ef ⟨k.1, by omega⟩ ∈ H.monoEdges c := hce ▸ mem_image_of_mem _ (mem_univ _)
      have hm_uv : pt (2 * k.1 * r) (hlt ⟨k.1, by omega⟩).1 ∈ s(u, v) := hmk ▸ (by simp [mf])
      exact (Sym2.mem_iff.mp hm_uv).elim
        (fun h ↦ Or.inl ((mem_classEdgeVertices_iff H c).mpr ⟨_, he_in, h ▸ by simp [ef]⟩))
        (fun h ↦ Or.inr ((mem_classEdgeVertices_iff H c).mpr ⟨_, he_in, h ▸ by simp [ef]⟩))
  have hmono : ∀ u v : V, s(u, v) ∈ H.monoEdges c → c u = ⟨0, by omega⟩ :=
    fun u v huv ↦ (hEa0 s(u, v) (hce ▸ huv) u v rfl).1
  have hp_le : ∀ i : Fin r, #(part c i) ≤ n / r + 1 := fun i ↦ by
    have hfin := Fintype.card_le_of_injective (fun v : part c i ↦ (⟨(e v.1).1 / r,
      Nat.lt_succ_of_le (Nat.div_le_div_right (e v.1).2.le)⟩ : Fin (n / r + 1)))
      fun v1 v2 heq ↦ Subtype.ext (e.injective (Fin.ext (by
        have h1 : (e v1.1).1 % r = (e v2.1).1 % r :=
          Fin.ext_iff.mp ((mem_filter.mp v1.2).2.trans (mem_filter.mp v2.2).2.symm)
        have hq : r * ((e v1.1).1 / r) = r * ((e v2.1).1 / r) :=
          congrArg (r * ·) (Fin.ext_iff.mp heq)
        linarith [Nat.div_add_mod (e v1.1).1 r, Nat.div_add_mod (e v2.1).1 r])))
    change #(part c i) ≤ n / r + 1
    rw [← Fintype.card_coe]
    exact hfin.trans_eq (Fintype.card_fin _)
  refine ⟨H, hHdec, (familyH_def r s t H).mpr
    ⟨c, ⟨hed, hcc, hcm, hmc.le, hinc, fun hnot ↦ absurd ⟨⟨0, by omega⟩, hmono⟩ hnot⟩⟩, ?_⟩
  have hle := card_cliqueFinset_le_of_mono_classEdges H c ⟨0, by omega⟩
    hmono hcm hp_le
  rwa [hcc] at hle

/-- Lower bound on `#(G.cliqueFinset (r + 1))` from class-edges, part lower bounds, and
missing cross-edges (`Katona.tex:239-242`). -/
theorem card_cliqueFinset_ge_of_more_than_s_classEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r) (c : V → Fin r)
    {L M : ℕ} (hL : ∀ i : Fin r, L ≤ #(Finset.univ.filter fun v ↦ c v = i))
    (hM : #(missingCrossEdges G c) ≤ M) :
    #(G.monoEdges c) * (L - M) ^ (r - 1) ≤ #(G.cliqueFinset (r + 1)) := by
  let cliquesOf (e : Sym2 V) := (G.cliqueFinset (r + 1)).filter fun C ↦ e.toFinset ⊆ C ∧
    (∀ v ∈ C, c v = edgeCol c e → v ∈ e) ∧ ∀ j : Fin r, j ≠ edgeCol c e → (C ∩ part c j).card = 1
  have hdisj : (↑(G.monoEdges c) : Set (Sym2 V)).PairwiseDisjoint cliquesOf := by
    intro e1 he1 e2 he2 hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro C hC1 hC2; simp only [cliquesOf, mem_filter] at hC1 hC2
    by_cases hcol : edgeCol c e1 = edgeCol c e2
    · exact hne (ce_eq_toFinset he1 (by
        ext v; rw [Sym2.mem_toFinset, Sym2.mem_toFinset]; exact
          ⟨fun hv ↦ hC2.2.2.1 v (hC1.2.1 (Sym2.mem_toFinset.mpr hv)) (hcol ▸ ce_col_eq he1 hv),
           fun hv ↦ hC1.2.2.1 v (hC2.2.1 (Sym2.mem_toFinset.mpr hv))
            (hcol.symm ▸ ce_col_eq he2 hv)⟩))
    · have h1 := hC1.2.2.2 (edgeCol c e2) (Ne.symm hcol); have hcard2 := ce_card2 he2
      have hsub : e2.toFinset ⊆ C ∩ part c (edgeCol c e2) := fun v hv ↦ mem_inter.mpr
        ⟨hC2.2.1 hv, mem_filter.mpr ⟨mem_univ _, ce_col_eq he2 (Sym2.mem_toFinset.mp hv)⟩⟩
      have hle := card_le_card hsub; omega
  have hfib_ge : ∀ e ∈ G.monoEdges c, (L - M) ^ (r - 1) ≤ (cliquesOf e).card := fun e he ↦ by
    let J := (Finset.univ : Finset (Fin r)).erase (edgeCol c e)
    have hJcard : J.card = r - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have hext := clique_ext_nmiss G c e.toFinset J
      (fun x hx y hy hxy ↦ ce_adj he (Sym2.mem_toFinset.mp hx) (Sym2.mem_toFinset.mp hy) hxy)
      (fun v hv ↦ by simp [J, ce_col_eq he (Sym2.mem_toFinset.mp hv)])
      (by rw [ce_card2 he, hJcard]; omega) hL hM
    rw [hJcard] at hext; refine hext.trans (card_le_card fun C hC ↦ ?_)
    simp only [mem_filter, cliquesOf] at hC ⊢
    exact ⟨hC.1, hC.2.1, fun v hv hcv ↦ Sym2.mem_toFinset.mp (hC.2.2.1 v hv (by simp [J, hcv])),
      fun j hj ↦ hC.2.2.2 j (mem_erase.mpr ⟨hj, mem_univ _⟩)⟩
  calc #(G.monoEdges c) * (L - M) ^ (r - 1) = ∑ _e ∈ G.monoEdges c, (L - M) ^ (r - 1) := by simp
    _ ≤ ∑ e ∈ G.monoEdges c, (cliquesOf e).card := sum_le_sum hfib_ge
    _ = #((G.monoEdges c).biUnion cliquesOf) := (card_biUnion hdisj).symm
    _ ≤ #(G.cliqueFinset (r + 1)) :=
        card_le_card fun C hC ↦ (mem_filter.mp (mem_biUnion.mp hC).choose_spec.2).1

/-- If `#(G.monoEdges c) = s` and `τ_{r+1}(G) ≥ s`, then `G.monoEdges c` is a matching. -/
theorem classEdges_matching_of_card_eq_s {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r s : ℕ} (c : V → Fin r)
    (hcard : #(G.monoEdges c) = s) (hcov : s ≤ cliqueCoveringNumber G (r + 1)) :
    ∀ e1 ∈ G.monoEdges c, ∀ e2 ∈ G.monoEdges c,
      e1 ≠ e2 → Disjoint e1.toFinset e2.toFinset := by
  intro e1 he1 e2 he2 hne; by_contra hnot
  obtain ⟨v, hv1, hv2⟩ := not_disjoint_iff.mp hnot; rw [Sym2.mem_toFinset] at hv1 hv2
  let R := ((G.monoEdges c).erase e1).erase e2; let S := insert v (R.image edgeRep)
  have hcovS : IsCliqueCoveringSet G (r + 1) S := by
    rw [isCliqueCoveringSet_def]; intro C hC; obtain ⟨e, he, hesub⟩ := clique_has_ce G c hC
    by_cases h1 : e = e1
    · exact ⟨v, hesub (Sym2.mem_toFinset.mpr (h1 ▸ hv1)), mem_insert_self v _⟩
    · by_cases h2 : e = e2
      · exact ⟨v, hesub (Sym2.mem_toFinset.mpr (h2 ▸ hv2)), mem_insert_self v _⟩
      · exact ⟨edgeRep e, hesub (Sym2.mem_toFinset.mpr (edgeRep_mem e)),
          mem_insert_of_mem (mem_image_of_mem _ (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, he⟩⟩))⟩
  have h2_le_s : 2 ≤ s := by
    have hsub : ({e1, e2} : Finset (Sym2 V)) ⊆ G.monoEdges c :=
      fun x hx ↦ (mem_insert.mp hx).elim (· ▸ he1) fun hx2 ↦ (mem_singleton.mp hx2) ▸ he2
    have := card_le_card hsub; rw [card_pair hne, hcard] at this; exact this
  have hRcard : R.card = s - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, he2⟩), card_erase_of_mem he1, hcard]; omega
  have hS_le : S.card ≤ s - 1 := by
    have h1 := card_insert_le v (R.image edgeRep)
    have h2 : (R.image edgeRep).card ≤ R.card := card_image_le
    dsimp only [S] at h1 ⊢; rw [hRcard] at h2; omega
  have hle := hcov.trans (cliqueCoveringNumber_le_card G hcovS); omega

/-- A matching of class-edges covers `2 * #(G.monoEdges c)` vertices. -/
theorem card_classEdgeVertices_eq_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r)
    (hmatch : ∀ e1 ∈ G.monoEdges c, ∀ e2 ∈ G.monoEdges c,
      e1 ≠ e2 → Disjoint e1.toFinset e2.toFinset) :
    #(classEdgeVertices G c) = 2 * #(G.monoEdges c) := by
  have heq : classEdgeVertices G c = (G.monoEdges c).biUnion Sym2.toFinset := by
    ext v; rw [mem_classEdgeVertices_iff, mem_biUnion]; simp only [Sym2.mem_toFinset]
  rw [heq, card_biUnion (fun e1 he1 e2 he2 hne ↦ hmatch e1 he1 e2 he2 hne),
    sum_congr rfl fun e he ↦ ce_card2 he, sum_const, smul_eq_mul, mul_comm]

/-! ### 4. Eliminating Unincident Missing Cross-Edges -/

private def flipEdgeGraph {V : Type*} (G : SimpleGraph V) (u v x y : V) (huv : u ≠ v) :
    SimpleGraph V where
  Adj a b := (G.Adj a b ∨ s(a, b) = s(u, v)) ∧ s(a, b) ≠ s(x, y)
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦
    ⟨by simpa [Sym2.eq_swap] using h1.imp (·.symm) id, by simpa [Sym2.eq_swap] using h2⟩⟩
  loopless := ⟨fun a ⟨h1, _⟩ ↦ h1.elim (G.loopless.irrefl a) fun h ↦ huv (by
    have ha : u ∈ s(a, a) ∧ v ∈ s(a, a) := ⟨h ▸ by simp, h ▸ by simp⟩
    simp only [Sym2.mem_iff, or_self] at ha; exact ha.1.trans ha.2.symm)⟩

/-- Repeatedly flip an unincident missing cross-edge for a cross-edge incident to one
class-edge until every missing cross-edge touches `classEdgeVertices` (`Katona.tex:248-258`). -/
theorem exists_graph_swap_unincident_missing {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r s L U : ℕ} (hr : 2 ≤ r) (hs : 0 < s)
    (c : V → Fin r) (hcard : #(G.monoEdges c) = s)
    (hmatch : ∀ e1 ∈ G.monoEdges c, ∀ e2 ∈ G.monoEdges c,
      e1 ≠ e2 → Disjoint e1.toFinset e2.toFinset)
    (hmiss : #(missingCrossEdges G c) ≤ s)
    (hL : ∀ i : Fin r, L ≤ #(Finset.univ.filter fun v ↦ c v = i))
    (hU : ∀ i : Fin r, #(Finset.univ.filter fun v ↦ c v = i) ≤ U) (hsL : 3 * s < L)
    (hswap : 3 ≤ r → s * ((r - 3) * U) ^ (r - 3) < (L - s) ^ (r - 2)) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      #H.edgeFinset = #G.edgeFinset ∧ H.monoEdges c = G.monoEdges c ∧
      #(missingCrossEdges H c) = #(missingCrossEdges G c) ∧
      #(H.cliqueFinset (r + 1)) ≤ #(G.cliqueFinset (r + 1)) ∧
      ∀ u v : V, s(u, v) ∈ missingCrossEdges H c →
        u ∈ classEdgeVertices H c ∨ v ∈ classEdgeVertices H c := by
  classical
  suffices hind : ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      #(G.cliqueFinset (r + 1)) = m → #(G.monoEdges c) = s →
      (∀ e1 ∈ G.monoEdges c, ∀ e2 ∈ G.monoEdges c, e1 ≠ e2 → Disjoint e1.toFinset e2.toFinset) →
      #(missingCrossEdges G c) ≤ s →
      ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj), #H.edgeFinset = #G.edgeFinset ∧
        H.monoEdges c = G.monoEdges c ∧ #(missingCrossEdges H c) = #(missingCrossEdges G c) ∧
        #(H.cliqueFinset (r + 1)) ≤ #(G.cliqueFinset (r + 1)) ∧
        ∀ u v : V, s(u, v) ∈ missingCrossEdges H c →
          u ∈ classEdgeVertices H c ∨ v ∈ classEdgeVertices H c from
    hind #(G.cliqueFinset (r + 1)) G rfl hcard hmatch hmiss
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro G _ hm hcardG hmatchG hmissG
    by_cases hall : ∀ u v : V, s(u, v) ∈ missingCrossEdges G c →
        u ∈ classEdgeVertices G c ∨ v ∈ classEdgeVertices G c
    · exact ⟨G, inferInstance, rfl, rfl, rfl, le_rfl, hall⟩
    push Not at hall; obtain ⟨u, v, huv_miss, hu_n, hv_n⟩ := hall
    let CE := G.monoEdges c; let MC := missingCrossEdges G c; let CV := classEdgeVertices G c
    have hcuv : c u ≠ c v := ((mk'_mem_missingCrossEdges_iff G c).mp huv_miss).1
    have huv_ne : u ≠ v := fun h ↦ hcuv (congrArg c h)
    obtain ⟨e0, he0⟩ := card_pos.mp (hcardG ▸ hs)
    obtain ⟨x, x', rfl, hxx', hx_adj, hcxx'⟩ := ce_unpk he0
    have hnt : Nontrivial (Fin r) :=
      ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne Nat.zero_ne_one⟩⟩
    obtain ⟨j0, hj0⟩ := exists_ne (c x)
    let good (i : Fin r) := (part c i).filter fun w ↦ ∀ f ∈ MC, w ∉ f
    have hgood_ge : ∀ i : Fin r, L - s ≤ #(good i) := good_card_ge G c hL hmissG
    have hy_pos : 0 < #(good j0 \ CV) := by
      have hce : #CV = 2 * s :=
        (card_classEdgeVertices_eq_two_mul G c hmatchG).trans (by rw [hcardG])
      have := card_le_card_sdiff_add_card (s := good j0) (t := CV); have hgj := hgood_ge j0; omega
    obtain ⟨y, hy⟩ := card_pos.mp hy_pos; rw [mem_sdiff, mem_filter, mem_filter] at hy
    have hcyx : c x ≠ c y := fun h ↦ hj0 (hy.1.1.2.symm.trans h.symm)
    have hxy_adj : G.Adj x y := adj_nmiss hcyx fun hf ↦ hy.1.2 _ hf (by simp)
    have hx'y_adj : G.Adj x' y :=
      adj_nmiss (fun h ↦ hcyx (hcxx'.trans h)) fun hf ↦ hy.1.2 _ hf (by simp)
    let G' := flipEdgeGraph G u v x y huv_ne
    have hclass_eq : G'.monoEdges c = CE := by
      ext f; induction f using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_monoEdges, SimpleGraph.mem_monoEdges]
      exact ⟨fun ⟨⟨hab, _⟩, hcab⟩ ↦ ⟨hab.elim id fun h ↦ absurd h (s_ne_col hcab hcuv), hcab⟩,
        fun ⟨hab, hcab⟩ ↦ ⟨⟨Or.inl hab, s_ne_col hcab hcyx⟩, hcab⟩⟩
    have hmiss_eq : missingCrossEdges G' c = insert s(x, y) (MC.erase s(u, v)) := by
      ext f; induction f using Sym2.ind with | _ a b =>
      rw [mem_insert, mem_erase, mk'_mem_missingCrossEdges_iff, mk'_mem_missingCrossEdges_iff]
      by_cases hxya : s(a, b) = s(x, y)
      · exact ⟨fun _ ↦ Or.inl hxya, fun _ ↦ ⟨fun h ↦ s_ne_col h hcyx hxya, (·.2 hxya)⟩⟩
      · exact ⟨fun ⟨hc, hn⟩ ↦
            Or.inr ⟨fun h ↦ hn ⟨Or.inr h, hxya⟩, hc, fun ha ↦ hn ⟨Or.inl ha, hxya⟩⟩,
          fun h ↦ h.elim (absurd · hxya) fun ⟨hne, hc, hna⟩ ↦ ⟨hc, fun ⟨h1, _⟩ ↦ h1.elim hna hne⟩⟩
    have hmiss_card : #(missingCrossEdges G' c) = #MC := by
      have hnot : s(x, y) ∉ MC.erase s(u, v) :=
        fun h ↦ ((mk'_mem_missingCrossEdges_iff G c).mp (mem_of_mem_erase h)).2 hxy_adj
      rw [hmiss_eq, card_insert_of_notMem hnot, card_erase_of_mem huv_miss]
      have hpos : 0 < #MC := card_pos.mpr ⟨s(u, v), huv_miss⟩; dsimp only [MC] at hpos ⊢; omega
    have hedge_eq : #G'.edgeFinset = #G.edgeFinset := by
      have h1 := card_edgeFinset_add_card_missingCrossEdges G c
      have h2 := card_edgeFinset_add_card_missingCrossEdges G' c
      rw [hclass_eq, hmiss_card] at h2; dsimp only [CE, MC] at h2; omega
    let New := G'.cliqueFinset (r + 1) \ G.cliqueFinset (r + 1)
    let Del := G.cliqueFinset (r + 1) \ G'.cliqueFinset (r + 1)
    have hnew_lt : New.card < Del.card := by
      have hdel_ge : (L - s) ^ (r - 2) ≤ Del.card := by
        let J := (Finset.univ.erase (c x)).erase (c y); let A : Finset V := {x, x', y}
        have hxy_ne : x ≠ y := fun h ↦ hcyx (congrArg c h)
        have hx'y_ne : x' ≠ y := fun h ↦ hcyx (hcxx'.trans (congrArg c h))
        have hA_card : A.card = 3 := by
          rw [card_insert_of_notMem (by simp [hxx', hxy_ne]),
            card_insert_of_notMem (by simp [hx'y_ne]), card_singleton]
        have hA_cl : G.IsClique (A : Set V) := fun a ha b hb hab ↦ by
          simp only [A, mem_coe, mem_insert, mem_singleton] at ha hb
          have := hx_adj.symm; have := hxy_adj.symm; have := hx'y_adj.symm
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            first | exact (hab rfl).elim | assumption
        have hext := clique_ext_nmiss G c A J hA_cl
          (fun w hw ↦ by
            rcases (by simpa [A] using hw : w = x ∨ w = x' ∨ w = y) with
              rfl | rfl | rfl <;> simp [J, hcxx'])
          (by rw [hA_card, card_erase2 hcyx]; omega) hL hmissG
        rw [card_erase2 hcyx] at hext; refine hext.trans (card_le_card fun C hC ↦ ?_)
        rw [mem_filter] at hC
        exact mem_sdiff.mpr ⟨hC.1, fun hG' ↦ ((mem_cliqueFinset_iff.mp hG').1
          (hC.2.1 (by simp [A])) (hC.2.1 (by simp [A])) (fun h ↦ hcyx (congrArg c h))).2 rfl⟩
      have hnew_le : New.card ≤ if 3 ≤ r then s * ((r - 3) * U) ^ (r - 3) else 0 := by
        have hsub_uv : ∀ C ∈ New, u ∈ C ∧ v ∈ C := fun C hC ↦ by
          rw [mem_sdiff, mem_cliqueFinset_iff, mem_cliqueFinset_iff] at hC; by_contra hnuv
          refine hC.2 ⟨fun a ha b hb hab ↦ (hC.1.isClique ha hb hab).1.elim id
              fun h ↦ False.elim ?_, hC.1.card_eq⟩
          rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact hnuv ⟨by assumption, by assumption⟩
        have hdisj_e : ∀ e ∈ CE, Disjoint e.toFinset {u, v} := fun e he ↦
          Finset.disjoint_left.mpr fun w hwe hwuv ↦ by
            have hw' := (mem_classEdgeVertices_iff G c).mpr ⟨e, he, Sym2.mem_toFinset.mp hwe⟩
            exact (by simpa using hwuv : w = u ∨ w = v).elim
              (fun h ↦ hu_n (h ▸ hw')) (fun h ↦ hv_n (h ▸ hw'))
        have hG_ne : ∀ {C : Finset V}, C ∈ New →
            ∀ {p q : V}, p ∈ C → q ∈ C → p ≠ q → s(p, q) ≠ s(u, v) → G.Adj p q :=
          fun {C} hC {p q} hp hq hpq hspq ↦
            ((mem_cliqueFinset_iff.mp (mem_sdiff.mp hC).1).isClique hp hq hpq).1.elim id
              (absurd · hspq)
        have hcw_n : ∀ {C : Finset V}, C ∈ New → ∀ {z w : V},
            (z = u ∨ z = v) → w ∈ C → w ≠ u → w ≠ v → c w ≠ c z := by
          intro C hC z w hzu hw hwu hwv hc
          have hzC : z ∈ C := hzu.elim (· ▸ (hsub_uv C hC).1) (· ▸ (hsub_uv C hC).2)
          have hwz : w ≠ z := hzu.elim (· ▸ hwu) (· ▸ hwv)
          have hsp : s(z, w) ≠ s(u, v) := fun h ↦
            (Sym2.mem_iff.mp (h ▸ (by simp : w ∈ s(z, w)))).elim hwu hwv
          have hce_mem : s(z, w) ∈ G.monoEdges c :=
            SimpleGraph.mem_monoEdges.mpr ⟨hG_ne hC hzC hw hwz.symm hsp, hc.symm⟩
          have hzCV := (mem_classEdgeVertices_iff G c).mpr
            ⟨s(z, w), hce_mem, (by simp : z ∈ s(z, w))⟩
          exact hzu.elim (fun h ↦ hu_n (h ▸ hzCV)) (fun h ↦ hv_n (h ▸ hzCV))
        split_ifs with hr3
        · refine (le_ce_mul G c New (fun C hC ↦ by
              obtain ⟨e, he, hs⟩ :=
                clique_has_ce G' c (mem_cliqueFinset_iff.mp (mem_sdiff.mp hC).1)
              exact ⟨e, (hclass_eq ▸ he : e ∈ CE), hs⟩)
            fun e he ↦ ?_).trans_eq (by rw [hcardG])
          by_cases hne : (New.filter fun C ↦ e.toFinset ⊆ C).Nonempty
          swap; · simp [not_nonempty_iff_eq_empty.mp hne]
          obtain ⟨C0, hC0⟩ := hne
          have hC0m := (mem_filter.mp hC0).1; have hC0s := (mem_filter.mp hC0).2
          have ha_mem : edgeRep e ∈ e.toFinset := Sym2.mem_toFinset.mpr (edgeRep_mem e)
          have ha_uv : edgeRep e ≠ u ∧ edgeRep e ≠ v := by
            simpa using Finset.disjoint_left.mp (hdisj_e e he) ha_mem
          have hca_u := hcw_n hC0m (Or.inl rfl) (hC0s ha_mem) ha_uv.1 ha_uv.2
          have hca_v := hcw_n hC0m (Or.inr rfl) (hC0s ha_mem) ha_uv.1 ha_uv.2
          let S3 : Finset (Fin r) := {c (edgeRep e), c u, c v}
          have hS3 : S3.card = 3 := by
            rw [card_insert_of_notMem (by simp [hca_u, hca_v]),
              card_insert_of_notMem (by simp [hcuv]), card_singleton]
          let W := ((Finset.univ : Finset (Fin r)) \ S3).biUnion (part c)
          have hW_le : W.card ≤ (r - 3) * U :=
            (card_biUnion_le.trans (sum_le_sum fun i _ ↦ hU i)).trans_eq
              (by simp [card_sdiff_fin S3, hS3])
          refine (card_pow_le _ (e.toFinset ∪ {u, v}) W (r - 3) fun C hC ↦ ?_).trans
            (Nat.pow_le_pow_left hW_le _)
          have hCm := (mem_filter.mp hC).1; have huvC := hsub_uv C hCm
          have hCsub : e.toFinset ∪ {u, v} ⊆ C := union_subset (mem_filter.mp hC).2
            (insert_subset huvC.1 (singleton_subset_iff.mpr huvC.2))
          have hC4 : (e.toFinset ∪ {u, v}).card = 4 := by
            rw [card_union_of_disjoint (hdisj_e e he), ce_card2 he, card_pair huv_ne]
          have hCc := (mem_cliqueFinset_iff.mp (mem_sdiff.mp hCm).1).card_eq
          refine ⟨hCsub, fun w hw ↦ ?_, by rw [card_sdiff_of_subset hCsub, hCc, hC4]; omega⟩
          rw [mem_sdiff, mem_union, Sym2.mem_toFinset, mem_insert, mem_singleton,
            not_or, not_or] at hw
          rcases hw with ⟨hwC, hwe, hwu, hwv⟩
          refine mem_biUnion.mpr
            ⟨c w, mem_sdiff.mpr ⟨mem_univ _, ?_⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
          simp only [S3, mem_insert, mem_singleton, not_or]
          refine ⟨fun h ↦ hwe ?_, hcw_n hCm (Or.inl rfl) hwC hwu hwv,
            hcw_n hCm (Or.inr rfl) hwC hwu hwv⟩
          have hw_sp : s(w, edgeRep e) ≠ s(u, v) := fun h1 ↦
            (Sym2.mem_iff.mp (h1 ▸ (by simp : w ∈ s(w, edgeRep e)))).elim hwu hwv
          have hmem : s(w, edgeRep e) ∈ G.monoEdges c := SimpleGraph.mem_monoEdges.mpr
            ⟨hG_ne hCm hwC ((mem_filter.mp hC).2 ha_mem) (fun h1 ↦ hwe (h1 ▸ edgeRep_mem e))
              hw_sp, h⟩
          exact (match_eq hmatchG hmem he (v := edgeRep e) (by simp) (edgeRep_mem e)) ▸
            (by simp : w ∈ s(w, edgeRep e))
        · have hr2 : r = 2 := by omega
          rw [card_zero_pairs New fun C hC ↦ by
            obtain ⟨e, he, hesub⟩ :=
              clique_has_ce G' c (mem_cliqueFinset_iff.mp (mem_sdiff.mp hC).1)
            have he' : e ∈ CE := hclass_eq ▸ he; have huvC := hsub_uv C hC
            exact ⟨e.toFinset, {u, v}, hdisj_e e he', ce_card2 he', card_pair huv_ne, hesub,
              insert_subset huvC.1 (singleton_subset_iff.mpr huvC.2),
              by rw [(mem_cliqueFinset_iff.mp (mem_sdiff.mp hC).1).card_eq, hr2]⟩]
      split_ifs at hnew_le with hr3
      · exact (hnew_le.trans_lt (hswap hr3)).trans_le hdel_ge
      · have hpow : (L - s) ^ (r - 2) = 1 := by rw [(by omega : r = 2)]; simp
        rw [hpow] at hdel_ge; omega
    have hm_lt : #(G'.cliqueFinset (r + 1)) < m :=
      hm ▸ card_lt_of_sdiff_lt (G'.cliqueFinset (r + 1)) (G.cliqueFinset (r + 1)) hnew_lt
    obtain ⟨H, hHdec, hHe, hHcl, hHm, hHclq, hHall⟩ := ih #(G'.cliqueFinset (r + 1)) hm_lt G' rfl
      (by rw [hclass_eq, hcardG]) (by rw [hclass_eq]; exact hmatchG)
      (by rw [hmiss_card]; exact hmissG)
    exact ⟨H, hHdec, hHe.trans hedge_eq, hHcl.trans hclass_eq, hHm.trans hmiss_card,
      hHclq.trans (hm ▸ hm_lt.le), hHall⟩

/-! ### 5. Reducing Mixed Class-Edges to Both-Endpoint-Incident Missing Cross-Edges -/

/-- If class-edges form a matching of size `s` and are not all in one class, completing all
cross-edges and deleting `M = #(missingCrossEdges G c)` cross-edges matching onto class-edges
produces `H ∈ FamilyH` with `#(H.cliqueFinset (r + 1)) ≤ #(G.cliqueFinset (r + 1))`
(`Katona.tex:259-270`). -/
theorem exists_graph_swap_mixed_classEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r s t L U : ℕ} (hr : 2 ≤ r) (ht : 0 < t)
    (hts : t < s) (c : V → Fin r)
    (hedge : #G.edgeFinset = turanNumber (Fintype.card V) r + t)
    (hcard : #(G.monoEdges c) = s)
    (hmatch : ∀ e1 ∈ G.monoEdges c, ∀ e2 ∈ G.monoEdges c,
      e1 ≠ e2 → Disjoint e1.toFinset e2.toFinset)
    (hmiss : #(missingCrossEdges G c) ≤ s - t)
    (hinc : ∀ u v : V, s(u, v) ∈ missingCrossEdges G c →
      u ∈ classEdgeVertices G c ∨ v ∈ classEdgeVertices G c)
    (hmixed : ¬ ∃ i : Fin r, ∀ u v : V, s(u, v) ∈ G.monoEdges c → c u = i)
    (hL : ∀ i : Fin r, L ≤ #(Finset.univ.filter fun v ↦ c v = i))
    (hU : ∀ i : Fin r, #(Finset.univ.filter fun v ↦ c v = i) ≤ U) (hsL : 2 * s < L)
    (hbound : (2 * #(missingCrossEdges G c) - 1) * U ^ (r - 2) +
        (if 3 ≤ r then #(missingCrossEdges G c) * s * U ^ (r - 3) + s ^ 2 * (r * U) ^ (r - 3)
          else 0) ≤
        2 * #(missingCrossEdges G c) * (L - 2 * s) ^ (r - 2)) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      IsInFamilyH H c s t ∧ #(H.cliqueFinset (r + 1)) ≤ #(G.cliqueFinset (r + 1)) := by
  classical
  by_cases hboth : ∀ u v : V, s(u, v) ∈ missingCrossEdges G c →
      u ∈ classEdgeVertices G c ∧ v ∈ classEdgeVertices G c
  · exact ⟨G, inferInstance, ⟨hedge, hcard, hmatch, hmiss, hinc, fun _ ↦ hboth⟩, le_rfl⟩
  push Not at hboth; obtain ⟨u0, v0, hf0_miss, hf0_not⟩ := hboth
  let CE := G.monoEdges c; let MC := missingCrossEdges G c; let CV := classEdgeVertices G c
  set M := #MC; have hM_pos : 0 < M := card_pos.mpr ⟨s(u0, v0), hf0_miss⟩
  have hrep_inj : ∀ e1 ∈ CE, ∀ e2 ∈ CE, edgeRep e1 = edgeRep e2 → e1 = e2 :=
    fun e1 he1 e2 he2 heq ↦ match_eq hmatch he1 he2 (edgeRep_mem e1) (heq ▸ edgeRep_mem e2)
  obtain ⟨e1, he1⟩ := card_pos.mp (by rw [hcard]; omega : 0 < #CE)
  let i1 := edgeCol c e1; have hmix := hmixed; push Not at hmix
  obtain ⟨a2, b2, he2, ha2_ne⟩ := hmix i1; let e2 := s(a2, b2); let i2 := edgeCol c e2
  have hi12 : i1 ≠ i2 := fun h ↦ ha2_ne ((ce_col_eq he2 (by simp)).trans h.symm)
  let ce (e : Sym2 V) : Sym2 V := if edgeCol c e = i1 then e2 else e1
  have hce_mem : ∀ x, ce x ∈ CE := fun x ↦ by dsimp [ce]; split_ifs <;> assumption
  have hcol_ce : ∀ x, edgeCol c (ce x) ≠ edgeCol c x := fun x ↦ by
    dsimp [ce]; split_ifs with hc <;> [exact hc ▸ hi12.symm; exact Ne.symm hc]
  let phi (e : Sym2 V) : Sym2 V := s(edgeRep (ce e), edgeRep e); let R := CE.erase e1
  have hce_swap : ∀ f ∈ R, ∀ g ∈ R, ce f = g → f = ce g → False := fun f hf g hg h1 h2 ↦ by
    have hce_r : ∀ x, ce x ∈ R → edgeCol c x = i1 ∧ ce x = e2 := fun x hx ↦ by
      by_cases hc : edgeCol c x = i1
      · simp [ce, hc]
      · simp only [ce, hc, ↓reduceIte] at hx; exact absurd hx (notMem_erase e1 _)
    obtain ⟨hfc, -⟩ := hce_r f (h1 ▸ hg); obtain ⟨-, hge2⟩ := hce_r g (h2 ▸ hf)
    exact hi12 (hfc.symm.trans (congrArg (edgeCol c) (h2.trans hge2)))
  have hphi_inj : Set.InjOn phi R := fun e he e' he' heq ↦ by
    rw [mem_coe, mem_erase] at he he'
    rcases Sym2.mem_iff.mp (heq ▸ (by simp [phi] : edgeRep e ∈ phi e)) with h | h
    · have hm2 : edgeRep (ce e) ∈ phi e' := heq ▸ (by simp [phi] : edgeRep (ce e) ∈ phi e)
      have he_eq : e = ce e' := hrep_inj e he.2 (ce e') (hce_mem e') h
      rcases Sym2.mem_iff.mp hm2 with h1 | h1
      · exact absurd (congrArg (edgeCol c)
          (he_eq.trans (hrep_inj _ (hce_mem e) _ (hce_mem e') h1).symm)).symm (hcol_ce e)
      · exact absurd (hce_swap e' (mem_erase.mpr he') e (mem_erase.mpr he) he_eq.symm
          (hrep_inj _ (hce_mem e) _ he'.2 h1).symm) id
    · exact hrep_inj e he.2 e' he'.2 h
  have hMR : M ≤ R.card := by rw [card_erase_of_mem he1, hcard]; omega
  obtain ⟨S0, hS0_sub, hS0_card⟩ := exists_subset_card_eq hMR; let D := S0.image phi
  have hD_card : D.card = M := by
    rw [card_image_of_injOn (hphi_inj.mono (coe_subset.mpr hS0_sub)), hS0_card]
  have hD_col : ∀ d ∈ D, ∀ u v : V, d = s(u, v) → c u ≠ c v := by
    rintro d hd u v rfl; obtain ⟨e, -, hde⟩ := mem_image.mp hd
    rcases Sym2.eq_iff.mp hde with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      [exact h1 ▸ h2 ▸ hcol_ce e; exact h1 ▸ h2 ▸ (hcol_ce e).symm]
  let G' : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∨ c u ≠ c v
      symm := ⟨fun _ _ h ↦ h.elim (fun ha ↦ Or.inl ha.symm) (fun hc ↦ Or.inr hc.symm)⟩
      loopless := ⟨fun _ h ↦ h.elim (G.loopless.irrefl _) (· rfl)⟩ }
  let H := G'.deleteEdges (D : Set (Sym2 V))
  let hHdec : DecidableRel H.Adj := inferInstanceAs (DecidableRel (G'.deleteEdges _).Adj)
  have hclassG' : G'.monoEdges c = CE := by
    ext f; induction f using Sym2.ind; rw [SimpleGraph.mem_monoEdges, SimpleGraph.mem_monoEdges]
    exact ⟨fun ⟨ha, hc⟩ ↦ ⟨ha.elim id (absurd hc), hc⟩, fun ⟨ha, hc⟩ ↦ ⟨Or.inl ha, hc⟩⟩
  have hclassH : H.monoEdges c = CE := by
    ext f; induction f using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_monoEdges, SimpleGraph.mem_monoEdges, deleteEdges_adj]
    exact ⟨fun ⟨⟨ha, _⟩, hc⟩ ↦ ⟨ha.elim id (absurd hc), hc⟩,
      fun ⟨ha, hc⟩ ↦ ⟨⟨Or.inl ha, fun hd ↦ hD_col _ hd u v rfl hc⟩, hc⟩⟩
  have hmissH : missingCrossEdges H c = D := by
    ext f; induction f using Sym2.ind with | _ u v =>
    rw [mk'_mem_missingCrossEdges_iff, deleteEdges_adj, mem_coe]
    exact ⟨fun ⟨hc, hn⟩ ↦ by_contra fun hd ↦ hn ⟨Or.inr hc, hd⟩,
      fun hd ↦ ⟨hD_col _ hd u v rfl, (·.2 hd)⟩⟩
  have hedgeH : #H.edgeFinset = turanNumber (Fintype.card V) r + t := by
    have h1 := card_edgeFinset_add_card_missingCrossEdges G c
    have h2 := card_edgeFinset_add_card_missingCrossEdges H c
    rw [hclassH, hmissH, hD_card] at h2; dsimp only [CE, M, MC] at h1 h2; omega
  have hbothH : ∀ u v : V, s(u, v) ∈ missingCrossEdges H c →
      u ∈ classEdgeVertices H c ∧ v ∈ classEdgeVertices H c := fun u v huv ↦ by
    rw [hmissH, mem_image] at huv; obtain ⟨e, heS, heq⟩ := huv
    have hrv : ∀ x ∈ CE, edgeRep x ∈ classEdgeVertices H c :=
      fun x hx ↦ (mem_classEdgeVertices_iff H c).mpr ⟨x, hclassH ▸ hx, edgeRep_mem x⟩
    have heG := (mem_erase.mp (hS0_sub heS)).2
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      [exact ⟨hrv _ (hce_mem e), hrv _ heG⟩; exact ⟨hrv _ heG, hrv _ (hce_mem e)⟩]
  have hfam : IsInFamilyH H c s t := ⟨hedgeH, hclassH ▸ hcard, hclassH ▸ hmatch,
    (hmissH ▸ hD_card).symm ▸ hmiss, fun u v huv ↦ Or.inl (hbothH u v huv).1, fun _ ↦ hbothH⟩
  let good (i : Fin r) := part c i \ CV
  have hgood_ge : ∀ i : Fin r, L - 2 * s ≤ #(good i) := fun i ↦ by
    have hce : #CV = 2 * s := (card_classEdgeVertices_eq_two_mul G c hmatch).trans (by rw [hcard])
    have h1 := card_le_card_sdiff_add_card (s := part c i) (t := CV)
    have hLi : L ≤ #(part c i) := hL i; dsimp only [good] at h1 ⊢; omega
  let Del := G'.cliqueFinset (r + 1) \ H.cliqueFinset (r + 1)
  let New := G'.cliqueFinset (r + 1) \ G.cliqueFinset (r + 1)
  have hdel_ge : 2 * M * (L - 2 * s) ^ (r - 2) ≤ Del.card := by
    let efullFn (p : Sym2 V × Bool) := if p.2 then p.1 else ce p.1
    let eothFn (p : Sym2 V × Bool) := if p.2 then ce p.1 else p.1
    let clq (p : Sym2 V × Bool) := (G'.cliqueFinset (r + 1)).filter fun C ↦
      C ∩ CV = insert (edgeRep (eothFn p)) (efullFn p).toFinset
    let idxSet := S0 ×ˢ (Finset.univ : Finset Bool)
    have hmemG : ∀ p ∈ idxSet,
        efullFn p ∈ CE ∧ eothFn p ∈ CE ∧ edgeCol c (efullFn p) ≠ edgeCol c (eothFn p) :=
      fun p hp ↦ by
        have hp1G := (mem_erase.mp (hS0_sub (mem_product.mp hp).1)).2; cases pb : p.2 <;>
          simp [efullFn, eothFn, pb, hp1G, hce_mem p.1, hcol_ce p.1, (hcol_ce p.1).symm]
    have hsubD : idxSet.biUnion clq ⊆ Del := fun C hC ↦ by
      obtain ⟨p, hp, hCp⟩ := mem_biUnion.mp hC; simp only [clq, mem_filter] at hCp
      refine mem_sdiff.mpr ⟨hCp.1, fun hH ↦ ?_⟩
      have h1C : edgeRep (efullFn p) ∈ C := (mem_inter.mp
        (hCp.2.symm ▸ mem_insert_of_mem (Sym2.mem_toFinset.mpr (edgeRep_mem _)))).1
      have h2C : edgeRep (eothFn p) ∈ C := (mem_inter.mp (hCp.2.symm ▸ mem_insert_self _ _)).1
      have hadj := (mem_cliqueFinset_iff.mp hH).1 h1C h2C
        (fun h ↦ (hmemG p hp).2.2 (congrArg c h))
      rw [deleteEdges_adj, mem_coe] at hadj
      have hdeq : s(edgeRep (efullFn p), edgeRep (eothFn p)) = phi p.1 := by
        cases pb : p.2 <;> simp [efullFn, eothFn, pb, phi, Sym2.eq_swap]
      exact hadj.2 (hdeq ▸ mem_image_of_mem _ (mem_product.mp hp).1)
    have hdisj : (idxSet : Set (Sym2 V × Bool)).PairwiseDisjoint clq := by
      intro p1 hp1 p2 hp2 hpne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro C hC1 hC2; simp only [clq, mem_filter] at hC1 hC2
      have heq_set : insert (edgeRep (eothFn p1)) (efullFn p1).toFinset =
          insert (edgeRep (eothFn p2)) (efullFn p2).toFinset := hC1.2.symm.trans hC2.2
      have hm1 := hmemG p1 hp1; have hm2 := hmemG p2 hp2
      have hefull_eq : efullFn p1 = efullFn p2 := by
        by_contra hne; have hdis := hmatch _ hm1.1 _ hm2.1 hne
        have hsub : (efullFn p1).toFinset ⊆ {edgeRep (eothFn p2)} := fun x hx ↦ mem_singleton.mpr
          ((mem_insert.mp (heq_set ▸ mem_insert_of_mem hx)).resolve_right
            (Finset.disjoint_left.mp hdis hx))
        have := (ce_card2 hm1.1).symm.trans_le (card_le_card hsub); rw [card_singleton] at this
        omega
      have hz_eq : edgeRep (eothFn p1) = edgeRep (eothFn p2) :=
        (mem_insert.mp (heq_set ▸ mem_insert_self _ _)).resolve_right
          fun h ↦ hm1.2.2 (hefull_eq ▸ ce_col_eq hm2.1 (Sym2.mem_toFinset.mp h)).symm
      have heoth_eq : eothFn p1 = eothFn p2 := hrep_inj _ hm1.2.1 _ hm2.2.1 hz_eq
      rcases p1 with ⟨f1, b1⟩; rcases p2 with ⟨f2, b2⟩
      have hf1 := hS0_sub (mem_product.mp hp1).1; have hf2 := hS0_sub (mem_product.mp hp2).1
      cases b1 <;> cases b2
      · exact hpne (Prod.ext heoth_eq rfl)
      · exact hce_swap f1 hf1 f2 hf2 hefull_eq heoth_eq
      · exact hce_swap f2 hf2 f1 hf1 hefull_eq.symm heoth_eq.symm
      · exact hpne (Prod.ext hefull_eq rfl)
    have hfib : ∀ p ∈ idxSet, (L - 2 * s) ^ (r - 2) ≤ (clq p).card := fun p hp ↦ by
      obtain ⟨hm_e, hm_o, hcol_ne⟩ := hmemG p hp
      let z := edgeRep (eothFn p); let A := insert z (efullFn p).toFinset
      let J := (Finset.univ.erase (edgeCol c (efullFn p))).erase (edgeCol c (eothFn p))
      have hJcard := card_erase2 hcol_ne
      have hz_not : z ∉ (efullFn p).toFinset :=
        fun h ↦ hcol_ne (ce_col_eq hm_e (Sym2.mem_toFinset.mp h)).symm
      have hA_card : A.card = 3 := by rw [card_insert_of_notMem hz_not, ce_card2 hm_e]
      have hA_col : ∀ w ∈ A, c w ∉ J := fun w hw ↦ by
        rcases (by simpa [A] using hw : w = z ∨ w ∈ efullFn p) with rfl | hw
        · simp [J, z, edgeCol]
        · simp [J, ce_col_eq hm_e hw]
      have hA_cl : G'.IsClique (A : Set V) := fun a ha b hb hab ↦ by
        simp only [A, mem_coe, mem_insert, Sym2.mem_toFinset] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact (hab rfl).elim
        · exact Or.inr fun h ↦ hcol_ne ((ce_col_eq hm_e hb).symm.trans h.symm)
        · exact Or.inr fun h ↦ hcol_ne ((ce_col_eq hm_e ha).symm.trans h)
        · exact Or.inl (ce_adj hm_e ha hb hab)
      have hext := clique_ext_ge G' c A J good hA_cl hA_col
        (fun j _ w hw ↦ (mem_filter.mp (mem_sdiff.mp hw).1).2)
        (fun j hj w hw a ha ↦
          Or.inr fun h ↦ hA_col a ha (h ▸ ((mem_filter.mp (mem_sdiff.mp hw).1).2 ▸ hj)))
        (fun _ _ _ _ hj12 w1 hw1 w2 hw2 ↦ Or.inr (by
          rw [(mem_filter.mp (mem_sdiff.mp hw1).1).2, (mem_filter.mp (mem_sdiff.mp hw2).1).2]
          exact hj12))
        (by rw [hA_card, hJcard]; omega) (fun j _ ↦ hgood_ge j)
      rw [hJcard] at hext; refine hext.trans (card_le_card fun C hC ↦ ?_); rw [mem_filter] at hC
      refine mem_filter.mpr ⟨hC.1, Subset.antisymm (fun v hv ↦ ?_) (subset_inter hC.2.1
        (insert_subset ((mem_classEdgeVertices_iff G c).mpr ⟨eothFn p, hm_o, edgeRep_mem _⟩)
          fun w hw ↦ (mem_classEdgeVertices_iff G c).mpr
            ⟨efullFn p, hm_e, Sym2.mem_toFinset.mp hw⟩))⟩
      rw [mem_inter] at hv; by_contra hvA; by_cases hcJ : c v ∈ J
      · exact (mem_sdiff.mp ((hC.2.2.2 (c v) hcJ).2
          (mem_inter.mpr ⟨hv.1, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩))).2 hv.2
      · exact absurd (hC.2.2.1 v hv.1 hcJ) hvA
    calc 2 * M * (L - 2 * s) ^ (r - 2) = idxSet.card * (L - 2 * s) ^ (r - 2) := by
          rw [card_product, hS0_card, card_univ, Fintype.card_bool]; ring
      _ = ∑ _p ∈ idxSet, (L - 2 * s) ^ (r - 2) := by simp
      _ ≤ ∑ p ∈ idxSet, (clq p).card := sum_le_sum hfib
      _ = #(idxSet.biUnion clq) := (card_biUnion hdisj).symm
      _ ≤ Del.card := card_le_card hsubD
  have hnew_le : New.card ≤ (2 * M - 1) * U ^ (r - 2) +
      (if 3 ≤ r then M * s * U ^ (r - 3) + s ^ 2 * (r * U) ^ (r - 3) else 0) := by
    have hNew_cl : ∀ {C}, C ∈ New → G'.IsNClique (r + 1) C :=
      fun hC ↦ mem_cliqueFinset_iff.mp (mem_sdiff.mp hC).1
    have hNew_prop : ∀ C ∈ New, (∃ f ∈ MC, f.toFinset ⊆ C) ∧ (∃ e ∈ CE, e.toFinset ⊆ C) :=
      fun C hC ↦ by
        have hCc := hNew_cl hC
        refine ⟨by_contra fun hnf ↦ (mem_sdiff.mp hC).2 (mem_cliqueFinset_iff.mpr
            ⟨fun a ha b hb hab ↦ (hCc.isClique ha hb hab).elim id fun hc ↦
              by_contra fun hn ↦ hnf ⟨s(a, b), (mk'_mem_missingCrossEdges_iff G c).mpr ⟨hc, hn⟩,
                fun w hw ↦ (Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hw)).elim (· ▸ ha) (· ▸ hb)⟩,
              hCc.card_eq⟩), ?_⟩
        obtain ⟨e, he, hs⟩ := clique_has_ce G' c hCc; exact ⟨e, hclassG' ▸ he, hs⟩
    let New2 := New.filter fun C ↦
      ∃ e1 ∈ CE, ∃ e2 ∈ CE, e1 ≠ e2 ∧ e1.toFinset ⊆ C ∧ e2.toFinset ⊆ C
    let New1 := New \ New2
    let New1a := New1.filter fun C ↦
      ∃ f ∈ MC, ∃ e ∈ CE, f.toFinset ⊆ C ∧ e.toFinset ⊆ C ∧ ¬ Disjoint f.toFinset e.toFinset
    let New1b := New1 \ New1a
    have hnew_split : New.card ≤ New1a.card + New1b.card + New2.card := by
      have h1 : New1.card + New2.card = New.card :=
        card_sdiff_add_card_eq_card (filter_subset _ _)
      have h2 : New1b.card + New1a.card = New1.card :=
        card_sdiff_add_card_eq_card (filter_subset _ _)
      omega
    have hNew1_uniq : ∀ C ∈ New1, ∀ e ∈ CE, e.toFinset ⊆ C → ∀ e' ∈ CE, e'.toFinset ⊆ C →
        e' = e := fun C hC e he h1 e' he' h2 ↦ by
      rw [mem_sdiff, mem_filter] at hC; by_contra hne
      exact hC.2 ⟨hC.1, e', he', e, he, hne, h2, h1⟩
    have hNew2_le : New2.card ≤ if 3 ≤ r then s ^ 2 * (r * U) ^ (r - 3) else 0 := by
      split_ifs with hr3
      · let E2 := CE ×ˢ CE
        let fib2 (p : Sym2 V × Sym2 V) :=
          New2.filter fun C ↦ p.1 ≠ p.2 ∧ p.1.toFinset ⊆ C ∧ p.2.toFinset ⊆ C
        refine (le_cover_mul New2 E2 fib2 ((r * U) ^ (r - 3)) (fun C hC ↦ by
            obtain ⟨e1, he1, e2, he2, hne, h1, h2⟩ := (mem_filter.mp hC).2
            exact mem_biUnion.mpr ⟨(e1, e2), mem_product.mpr ⟨he1, he2⟩,
              mem_filter.mpr ⟨hC, hne, h1, h2⟩⟩)
          fun p hp ⟨C0, hC0⟩ ↦ ?_).trans_eq (by simp [E2, card_product, CE, hcard, sq])
        rw [mem_filter] at hC0; obtain ⟨hp1, hp2⟩ := mem_product.mp hp
        refine (card_pow_le (fib2 p) (p.1.toFinset ∪ p.2.toFinset) Finset.univ (r - 3)
          fun C hC ↦ ?_).trans (Nat.pow_le_pow_left (univ_le_mul c hU) _)
        rw [mem_filter, mem_filter] at hC
        have hA4 : (p.1.toFinset ∪ p.2.toFinset).card = 4 := by
          rw [card_union_of_disjoint (hmatch _ hp1 _ hp2 hC0.2.1), ce_card2 hp1, ce_card2 hp2]
        have hsub := union_subset hC.2.2.1 hC.2.2.2
        exact ⟨hsub, subset_univ _,
          by rw [card_sdiff_of_subset hsub, (hNew_cl hC.1.1).card_eq, hA4]; omega⟩
      · have hr2 : r = 2 := by omega
        rw [card_zero_pairs New2 fun C hC ↦ by
          obtain ⟨e1, he1, e2, he2, hne, h1, h2⟩ := (mem_filter.mp hC).2
          exact ⟨e1.toFinset, e2.toFinset, hmatch _ he1 _ he2 hne, ce_card2 he1, ce_card2 he2,
            h1, h2, by rw [(hNew_cl (mem_filter.mp hC).1).card_eq, hr2]⟩]
    have hNew1a_le : New1a.card ≤ (2 * M - 1) * U ^ (r - 2) := by
      let hit (f : Sym2 V) := CE.filter fun e ↦ ¬ Disjoint f.toFinset e.toFinset
      let I1a := MC.biUnion fun f ↦ (hit f).image (f, ·)
      let fib1a (p : Sym2 V × Sym2 V) := New1a.filter fun C ↦ p.1.toFinset ⊆ C ∧ p.2.toFinset ⊆ C
      have hhit_le : ∀ f : Sym2 V, (hit f).card ≤ (f.toFinset ∩ CV).card := fun f ↦
        (le_cover_mul (hit f) (f.toFinset ∩ CV) (fun w ↦ CE.filter (w ∈ ·)) 1
          (fun e he ↦ by
            obtain ⟨w, hwf, hwe⟩ := not_disjoint_iff.mp (mem_filter.mp he).2
            rw [Sym2.mem_toFinset] at hwf hwe
            exact mem_biUnion.mpr ⟨w, mem_inter.mpr ⟨Sym2.mem_toFinset.mpr hwf,
              (mem_classEdgeVertices_iff G c).mpr ⟨e, (mem_filter.mp he).1, hwe⟩⟩,
              mem_filter.mpr ⟨(mem_filter.mp he).1, hwe⟩⟩)
          fun w _ _ ↦ card_le_one.mpr fun e1 h1 e2 h2 ↦ match_eq hmatch (mem_filter.mp h1).1
            (mem_filter.mp h2).1 (mem_filter.mp h1).2 (mem_filter.mp h2).2).trans_eq (mul_one _)
      have hf0_le : (hit s(u0, v0)).card ≤ 1 := (hhit_le s(u0, v0)).trans (card_le_one.mpr
        fun x hx y hy ↦ by_contra fun hxy ↦ by
          rw [mem_inter, Sym2.mem_toFinset] at hx hy
          rcases Sym2.mem_iff.mp hx.1 with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hy.1 with rfl | rfl
          · exact hxy rfl
          · exact hf0_not hx.2 hy.2
          · exact hf0_not hy.2 hx.2
          · exact hxy rfl)
      have hI1a_le : I1a.card ≤ 2 * M - 1 := by
        have h1 : I1a.card ≤ ∑ f ∈ MC, (hit f).card :=
          card_biUnion_le.trans (sum_le_sum fun f _ ↦ card_image_le)
        rw [← add_sum_erase MC (fun f ↦ (hit f).card) hf0_miss] at h1
        have h2 : ∀ f : Sym2 V, (hit f).card ≤ 2 := fun f ↦ (hhit_le f).trans
          ((card_le_card inter_subset_left).trans (by
            induction f using Sym2.ind
            rw [Sym2.toFinset_mk_eq]; exact (card_insert_le _ _).trans (by simp)))
        have hrest : ∑ f ∈ MC.erase s(u0, v0), (hit f).card ≤ 2 * (M - 1) :=
          (sum_le_sum fun f _ ↦ h2 f).trans_eq
            (by rw [sum_const, smul_eq_mul, card_erase_of_mem hf0_miss]; ring)
        omega
      refine (le_cover_mul New1a I1a fib1a (U ^ (r - 2)) (fun C hC ↦ ?_)
          fun p hp _ ↦ ?_).trans (Nat.mul_le_mul_right _ hI1a_le)
      · obtain ⟨f, hf, e, he, hfs, hes, hnd⟩ := (mem_filter.mp hC).2
        exact mem_biUnion.mpr ⟨(f, e), mem_biUnion.mpr ⟨f, hf, mem_image_of_mem _
          (mem_filter.mpr ⟨he, hnd⟩)⟩, mem_filter.mpr ⟨hC, hfs, hes⟩⟩
      · obtain ⟨f, hf, hp'⟩ := mem_biUnion.mp hp; obtain ⟨e, he, rfl⟩ := mem_image.mp hp'
        rw [mem_filter] at he; obtain ⟨a, b, rfl, hcab, -⟩ := mc_unpk hf
        obtain ⟨w, hwf, hwe⟩ := not_disjoint_iff.mp he.2; rw [Sym2.mem_toFinset] at hwf hwe
        obtain ⟨z, hzf, hcz⟩ : ∃ z, z ∈ s(a, b) ∧ c z ≠ edgeCol c e :=
          (Sym2.mem_iff.mp hwf).elim
            (fun h ↦ ⟨b, by simp, (ce_col_eq he.1 hwe).symm ▸ (h ▸ hcab).symm⟩)
            (fun h ↦ ⟨a, by simp, (ce_col_eq he.1 hwe).symm ▸ (h ▸ hcab)⟩)
        rw [← card_pair hcz.symm]
        refine fiber_uniq_ce_le G' c (fib1a (s(a, b), e)) e (hclassG' ▸ he.1) {z}
          {edgeCol c e, c z} hU (fun C hC ↦ by
            rw [mem_filter] at hC; have hC1 := (mem_filter.mp hC.1).1
            exact ⟨hNew_cl (sdiff_subset hC1), hC.2.2,
              singleton_subset_iff.mpr (hC.2.1 (Sym2.mem_toFinset.mpr hzf)),
              fun e' he' hsub' ↦ hNew1_uniq C hC1 e he.1 hC.2.2 e' (hclassG' ▸ he') hsub'⟩)
          (by simp) fun i hi ↦ (mem_insert.mp hi).elim Or.inl
            fun h ↦ Or.inr ⟨z, mem_singleton_self z, (mem_singleton.mp h).symm⟩
    have hNew1b_le : New1b.card ≤ if 3 ≤ r then M * s * U ^ (r - 3) else 0 := by
      split_ifs with hr3
      · let E1b := MC ×ˢ CE
        let fib1b (p : Sym2 V × Sym2 V) := New1b.filter fun C ↦
          p.1.toFinset ⊆ C ∧ p.2.toFinset ⊆ C ∧ Disjoint p.1.toFinset p.2.toFinset
        have hM_eq : #MC = M := rfl
        refine (le_cover_mul New1b E1b fib1b (U ^ (r - 3)) (fun C hC ↦ by
            have hC1 := hC; rw [mem_sdiff, mem_filter] at hC
            obtain ⟨⟨f, hf, hfsub⟩, ⟨e, he, hesub⟩⟩ := hNew_prop C (sdiff_subset hC.1)
            have hdisj_fe : Disjoint f.toFinset e.toFinset := by
              by_contra hnd; exact hC.2 ⟨hC.1, f, hf, e, he, hfsub, hesub, hnd⟩
            exact mem_biUnion.mpr ⟨(f, e), mem_product.mpr ⟨hf, he⟩,
              mem_filter.mpr ⟨hC1, hfsub, hesub, hdisj_fe⟩⟩)
          fun ⟨f, e⟩ hp ⟨C0, hC0⟩ ↦ ?_).trans_eq
            (by simp [E1b, card_product, CE, hcard, hM_eq])
        obtain ⟨hf, he⟩ := mem_product.mp hp; rw [mem_filter] at hC0
        obtain ⟨a, b, rfl, hcab, -⟩ := mc_unpk hf
        obtain ⟨hcolE0, -⟩ := uniq_ce_cols (hclassG' ▸ he) (fun v hv ↦ ce_col_eq he hv)
          (hNew_cl (sdiff_subset (sdiff_subset hC0.1))) hC0.2.2.1
          fun e' he' hsub' ↦ hNew1_uniq C0 (sdiff_subset hC0.1) e he hC0.2.2.1 e'
            (hclassG' ▸ he') hsub'
        have hne_col : ∀ x ∈ s(a, b), c x ≠ edgeCol c e := fun x hx hc ↦
          Finset.disjoint_left.mp hC0.2.2.2 (Sym2.mem_toFinset.mpr hx)
            (hcolE0 ▸ mem_inter.mpr ⟨hC0.2.1 (Sym2.mem_toFinset.mpr hx),
              mem_filter.mpr ⟨mem_univ _, hc⟩⟩)
        have hS3 : ({edgeCol c e, c a, c b} : Finset (Fin r)).card = 3 := by
          rw [card_insert_of_notMem (by simp [(hne_col a (by simp)).symm,
            (hne_col b (by simp)).symm]), card_pair hcab]
        rw [← hS3]
        refine fiber_uniq_ce_le G' c (fib1b (s(a, b), e)) e (hclassG' ▸ he) s(a, b).toFinset
          {edgeCol c e, c a, c b} hU (fun C hC ↦ by
            rw [mem_filter] at hC
            exact ⟨hNew_cl (sdiff_subset (sdiff_subset hC.1)), hC.2.2.1, hC.2.1,
              fun e' he' hsub' ↦ hNew1_uniq C (sdiff_subset hC.1) e he hC.2.2.1 e'
                (hclassG' ▸ he') hsub'⟩) (by simp) fun i hi ↦ ?_
        rcases (by simpa using hi : i = edgeCol c e ∨ i = c a ∨ i = c b) with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨a, by simp, rfl⟩
        · exact Or.inr ⟨b, by simp, rfl⟩
      · have hr2 : r = 2 := by omega
        rw [card_zero_pairs New1b fun C hC ↦ by
          rw [mem_sdiff, mem_filter] at hC
          obtain ⟨⟨f, hf, hfsub⟩, ⟨e, he, hesub⟩⟩ := hNew_prop C (sdiff_subset hC.1)
          have hdisj_fe : Disjoint f.toFinset e.toFinset := by
            by_contra hnd; exact hC.2 ⟨hC.1, f, hf, e, he, hfsub, hesub, hnd⟩
          have hf2 : f.toFinset.card = 2 := by
            obtain ⟨a, b, rfl, hcab, -⟩ := mc_unpk hf
            rw [Sym2.toFinset_mk_eq, card_pair (fun h ↦ hcab (congrArg c h))]
          exact ⟨f.toFinset, e.toFinset, hdisj_fe, hf2, ce_card2 he, hfsub, hesub,
            by rw [(hNew_cl (sdiff_subset hC.1)).card_eq, hr2]⟩]
    split_ifs at hNew2_le hNew1b_le ⊢ with hr3 <;> omega
  have hle_G' : #(G'.cliqueFinset (r + 1)) ≤ #(G.cliqueFinset (r + 1)) + New.card :=
    card_le_card_sdiff_add_card.trans_eq (Nat.add_comm _ _)
  have hsub_HG' : H.cliqueFinset (r + 1) ⊆ G'.cliqueFinset (r + 1) := fun C hC ↦ by
    rw [mem_cliqueFinset_iff] at hC ⊢
    exact ⟨fun a ha b hb hab ↦ (hC.isClique ha hb hab).1, hC.card_eq⟩
  have hcard_HG' : Del.card + #(H.cliqueFinset (r + 1)) = #(G'.cliqueFinset (r + 1)) :=
    card_sdiff_add_card_eq_card hsub_HG'
  exact ⟨H, hHdec, hfam, by omega⟩

end Papers.arxiv_2003_12917
