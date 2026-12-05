module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, "On Tur\'an-good graphs",
   arXiv:2012.12646, https://arxiv.org/abs/2012.12646. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12646.MultipartiteCompletionBase

import PaperLib.Combinatorics.ExtremalGraphTheory.CompleteMultipartiteTuran
import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
import Mathlib.Analysis.MeanInequalities
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced Multipartite Completion Helpers (`arXiv:2012.12646`, Section 3)

Partition, subgraph-counting, Turán lower-bound, real simplex, greedy `F`-embedding, and
k-partite reduction helpers for `Theorem \ref{compl}` in Section 3 of Dániel Gerbner,
"On Turán-good graphs" (`arXiv:2012.12646`).
-/

public section

namespace Papers.arxiv_2012_12646

open Finset SimpleGraph

/-- Balanced complete `k`-partite target graph `K_{b,...,b}` for `Theorem \ref{compl}`. -/
abbrev complTarget (k b : ℕ) := completeMultipartiteGraph (fun _ : Fin k ↦ Fin b)
/-- Forbidden complete `(k+1)`-partite graph `K_{1,a,...,a}` for `Theorem \ref{compl}`. -/
abbrev complForbidden (k a : ℕ) :=
  completeMultipartiteGraph (fun i : Fin (k + 1) ↦ Fin (if i = 0 then 1 else a))
/-- Almost-balanced complete `k`-partite graph `K_{b-1,b,...,b}` obtained by deleting one vertex
from `complTarget k b`. -/
abbrev complSmaller (k b : ℕ) :=
  completeMultipartiteGraph (fun i : Fin k ↦ Fin (if i.val = 0 then b - 1 else b))

/-! ### 1. Partition, Subgraph Counting, and Turán Lower-Bound Helpers -/

lemma sub_pow_le_descFactorial (m r : ℕ) : (m - r) ^ r ≤ m.descFactorial r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.descFactorial_succ, mul_comm (m - r)]
    rcases lt_or_ge m (r + 1) with h | h
    · simp [Nat.sub_eq_zero_of_le h.le]
    · exact Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) _).trans ih) (by omega)

private lemma complTarget_indep_same_part {V : Type*} {G : SimpleGraph V} {k b : ℕ}
    {K : G.Subgraph} (φ : complTarget k b ≃g K.coe) (S : Finset V)
    (hS : ∀ u ∈ S, ∀ v ∈ S, u ∈ K.verts ∧ ¬ K.Adj u v) :
    S.card ≤ b ∧ ∀ u (hu : u ∈ S) v (hv : v ∈ S),
      (φ.symm ⟨u, (hS u hu u hu).1⟩).1 = (φ.symm ⟨v, (hS v hv v hv).1⟩).1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · exact ⟨by simp, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  · have hsame : ∀ u (hu : u ∈ S) v (hv : v ∈ S),
        (φ.symm ⟨u, (hS u hu u hu).1⟩).1 = (φ.symm ⟨v, (hS v hv v hv).1⟩).1 := fun u hu v hv ↦ by
      by_contra hne
      have hadj : K.coe.Adj (φ (φ.symm ⟨u, (hS u hu u hu).1⟩))
          (φ (φ.symm ⟨v, (hS v hv v hv).1⟩)) := φ.map_rel_iff.mpr hne
      simp only [RelIso.apply_symm_apply] at hadj
      exact (hS u hu v hv).2 hadj
    let g : S → Fin b := fun x ↦ (φ.symm ⟨x.1, (hS x.1 x.2 x.1 x.2).1⟩).2
    have hginj : Function.Injective g := fun x₁ x₂ hEq ↦ by
      have hp := (hsame x₁.1 x₁.2 u₀ hu₀).trans (hsame x₂.1 x₂.2 u₀ hu₀).symm
      exact Subtype.ext (congrArg (Subtype.val : K.verts → V)
        (φ.symm.injective (Sigma.ext hp (heq_of_eq hEq))))
    exact ⟨by simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective g hginj,
      hsame⟩

private lemma complTarget_not_same_part_of_card_b {V : Type*}
    {G : SimpleGraph V} {k b : ℕ}
    {K : G.Subgraph} (φ : complTarget k b ≃g K.coe) {S : Finset V} (hSc : S.card = b)
    (hS : ∀ u ∈ S, ∀ v ∈ S, u ∈ K.verts ∧ ¬ K.Adj u v)
    {x : V} (hxK : x ∈ K.verts) (hxS : x ∉ S) {u₀ : V} (hu₀ : u₀ ∈ S) :
    (φ.symm ⟨x, hxK⟩).1 ≠ (φ.symm ⟨u₀, (hS u₀ hu₀ u₀ hu₀).1⟩).1 := by
  classical
  intro hEq
  let p₀ := (φ.symm ⟨u₀, (hS u₀ hu₀ u₀ hu₀).1⟩).1
  have hpart (y : V) (hy : y ∈ insert x S) :
      ∃ hyK : y ∈ K.verts, (φ.symm ⟨y, hyK⟩).1 = p₀ := by
    rcases Finset.mem_insert.mp hy with rfl | hyS
    · exact ⟨hxK, hEq⟩
    · exact ⟨(hS y hyS y hyS).1, (complTarget_indep_same_part φ S hS).2 y hyS u₀ hu₀⟩
  have hle := (complTarget_indep_same_part φ (insert x S) fun y₁ hy₁ y₂ hy₂ ↦
    ⟨(hpart y₁ hy₁).1, fun hxy ↦
      (φ.symm.map_rel_iff (a := ⟨y₁, (hpart y₁ hy₁).1⟩) (b := ⟨y₂, (hpart y₂ hy₂).1⟩)).mpr hxy
        ((hpart y₁ hy₁).2.trans (hpart y₂ hy₂).2.symm)⟩).1
  rw [Finset.card_insert_of_notMem hxS, hSc] at hle; omega

private lemma complTarget_part_card_le_of_adj {V : Type*} [Finite V] {k a b : ℕ}
    (G : SimpleGraph V) (P : Fin k → Finset V)
    (hdeg : ∀ i : Fin k, ∀ v ∈ P i, Nat.card {w : V // w ∈ P i ∧ G.Adj v w} < a)
    {K : G.Subgraph} (φ : complTarget k b ≃g K.coe)
    (i : Fin k) {u v : V} (huK : u ∈ K.verts) (huP : u ∈ P i)
    (hvK : v ∈ K.verts) (hvP : v ∈ P i) (huv : K.Adj u v) :
    Nat.card {w : V // w ∈ K.verts ∧ w ∈ P i} ≤ 2 * a - 2 := by
  classical
  have := Fintype.ofFinite V
  have hdeg' : ∀ x ∈ P i, (Finset.univ.filter fun w ↦ w ∈ P i ∧ G.Adj x w).card < a :=
    fun x hx ↦ by
      have hc : (Finset.univ.filter fun w ↦ w ∈ P i ∧ G.Adj x w).card =
          Nat.card {w : V // w ∈ P i ∧ G.Adj x w} := by
        rw [← Fintype.card_coe, Fintype.card_eq_nat_card]
        exact Nat.card_congr
          ⟨fun z ↦ ⟨z.1, (Finset.mem_filter.mp z.2).2⟩,
           fun z ↦ ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩,
           fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [hc]; exact hdeg i x hx
  have huv_part : (φ.symm ⟨u, huK⟩).1 ≠ (φ.symm ⟨v, hvK⟩).1 :=
    (φ.symm.map_rel_iff (a := ⟨u, huK⟩) (b := ⟨v, hvK⟩)).mpr huv
  let Nu := Finset.univ.filter fun w ↦ w ∈ P i ∧ G.Adj u w
  let Nv := Finset.univ.filter fun w ↦ w ∈ P i ∧ G.Adj v w
  have ha2 : 2 ≤ a := by
    have hlt := hdeg' u huP
    have hpos : 0 < (Finset.univ.filter fun w ↦ w ∈ P i ∧ G.Adj u w).card := Finset.card_pos.mpr
      ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvP, K.adj_sub huv⟩⟩
    omega
  have hsub : Finset.univ.filter (fun w ↦ w ∈ K.verts ∧ w ∈ P i) ⊆
      insert u (insert v (Nu.erase v ∪ Nv.erase u)) := fun w hw ↦ by
    rcases (Finset.mem_filter.mp hw).2 with ⟨hwK, hwP⟩
    by_cases hwu : w = u
    · subst hwu; simp
    · by_cases hwv : w = v
      · subst hwv; simp
      · have hne : (φ.symm ⟨w, hwK⟩).1 ≠ (φ.symm ⟨u, huK⟩).1 ∨
            (φ.symm ⟨w, hwK⟩).1 ≠ (φ.symm ⟨v, hvK⟩).1 := by
          by_contra hboth; push Not at hboth; exact huv_part (hboth.1.symm.trans hboth.2)
        rcases hne with h1 | h2
        · have hwu' : K.coe.Adj (φ (φ.symm ⟨w, hwK⟩)) (φ (φ.symm ⟨u, huK⟩)) :=
            φ.map_rel_iff.mpr h1
          simp only [RelIso.apply_symm_apply] at hwu'
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_erase.mpr ⟨hwv, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hwP, (K.adj_sub hwu').symm⟩⟩)))
        · have hwv' : K.coe.Adj (φ (φ.symm ⟨w, hwK⟩)) (φ (φ.symm ⟨v, hvK⟩)) :=
            φ.map_rel_iff.mpr h2
          simp only [RelIso.apply_symm_apply] at hwv'
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_erase.mpr ⟨hwu, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hwP, (K.adj_sub hwv').symm⟩⟩)))
  have hNu_le : (Nu.erase v).card ≤ a - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvP, K.adj_sub huv⟩)]
    have := hdeg' u huP; omega
  have hNv_le : (Nv.erase u).card ≤ a - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, huP, (K.adj_sub huv).symm⟩)]
    have := hdeg' v hvP; omega
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le u (insert v (Nu.erase v ∪ Nv.erase u))
  have h3 := Finset.card_insert_le v (Nu.erase v ∪ Nv.erase u)
  have h4 := Finset.card_union_le (Nu.erase v) (Nv.erase u)
  have hcard_eq : Nat.card {w : V // w ∈ K.verts ∧ w ∈ P i} =
      (Finset.univ.filter fun w ↦ w ∈ K.verts ∧ w ∈ P i).card := by
    rw [← Fintype.card_coe (Finset.univ.filter fun w ↦ w ∈ K.verts ∧ w ∈ P i),
      Fintype.card_eq_nat_card]
    exact Nat.card_congr
      ⟨fun z ↦ ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩,
       fun z ↦ ⟨z.1, (Finset.mem_filter.mp z.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hcard_eq]; omega

lemma complTarget_respects_partition {V : Type*} [Finite V] {k a b : ℕ}
    (hb : 2 * a - 2 < b) (G : SimpleGraph V) (P : Fin k → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hcov : ∀ v : V, ∃ i : Fin k, v ∈ P i)
    (hdeg : ∀ i : Fin k, ∀ v ∈ P i, Nat.card {w : V // w ∈ P i ∧ G.Adj v w} < a)
    {K : G.Subgraph} (φ : complTarget k b ≃g K.coe) :
    (∀ i : Fin k, Nat.card {v : V // v ∈ K.verts ∧ v ∈ P i} = b) ∧
    (∀ i : Fin k, ∀ u ∈ P i, ∀ v ∈ P i, ¬ K.Adj u v) ∧
    (∀ i j : Fin k, i ≠ j → ∀ u ∈ K.verts, u ∈ P i → ∀ v ∈ K.verts, v ∈ P j → K.Adj u v) := by
  classical
  have := Fintype.ofFinite V
  have hb1 : 1 ≤ b := by omega
  let partK (i : Fin k) : Finset V := Finset.univ.filter fun v ↦ v ∈ K.verts ∧ v ∈ P i
  have hpartK_card (i : Fin k) :
      (partK i).card = Nat.card {v : V // v ∈ K.verts ∧ v ∈ P i} := by
    rw [← Fintype.card_coe (partK i), Fintype.card_eq_nat_card]
    exact Nat.card_congr
      ⟨fun z ↦ ⟨z.1, (Finset.mem_filter.mp z.2).2⟩,
       fun z ↦ ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hle_b : ∀ i : Fin k, (partK i).card ≤ b := fun i ↦ by
    by_cases hadj : ∃ u ∈ partK i, ∃ v ∈ partK i, K.Adj u v
    · obtain ⟨u, hu, v, hv, huv⟩ := hadj
      rw [hpartK_card i]
      exact (complTarget_part_card_le_of_adj G P hdeg φ i
        (Finset.mem_filter.mp hu).2.1 (Finset.mem_filter.mp hu).2.2
        (Finset.mem_filter.mp hv).2.1 (Finset.mem_filter.mp hv).2.2 huv).trans (Nat.le_of_lt hb)
    · push Not at hadj
      exact (complTarget_indep_same_part φ (partK i)
        fun u hu v hv ↦ ⟨(Finset.mem_filter.mp hu).2.1, hadj u hu v hv⟩).1
  have hbi : Finset.univ.biUnion partK = Finset.univ.filter fun v : V ↦ v ∈ K.verts := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, partK]
    exact ⟨fun ⟨_, hvK, _⟩ ↦ hvK, fun hvK ↦ let ⟨i, hi⟩ := hcov v; ⟨i, hvK, hi⟩⟩
  have hdisjK : Pairwise fun i j : Fin k ↦ Disjoint (partK i) (partK j) := fun i j hij ↦
    Finset.disjoint_left.mpr fun v hv1 hv2 ↦ Finset.disjoint_left.mp (hdisj hij)
      (Finset.mem_filter.mp hv1).2.2 (Finset.mem_filter.mp hv2).2.2
  have hcardK : (Finset.univ.filter fun v : V ↦ v ∈ K.verts).card = k * b := by
    rw [← Fintype.card_coe (Finset.univ.filter fun v : V ↦ v ∈ K.verts)]
    have he : {v : V // v ∈ Finset.univ.filter fun v : V ↦ v ∈ K.verts} ≃ K.verts :=
      ⟨fun v ↦ ⟨v.1, (Finset.mem_filter.mp v.2).2⟩,
       fun v ↦ ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr he, ← Fintype.card_congr φ.toEquiv, Fintype.card_sigma]
    simp
  have hsum : ∑ i : Fin k, (partK i).card = k * b := by
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hdisjK hij), hbi, hcardK]
  have heq_b : ∀ i : Fin k, (partK i).card = b := fun i ↦ by
    by_contra hne
    have hlt := Finset.sum_lt_sum (fun j _ ↦ hle_b j)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle_b i) hne⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
    omega
  have hno_in : ∀ i : Fin k, ∀ u ∈ P i, ∀ v ∈ P i, ¬ K.Adj u v := fun i u huP v hvP huv ↦ by
    have h1 := complTarget_part_card_le_of_adj G P hdeg φ i
      (K.edge_vert huv) huP (K.edge_vert huv.symm) hvP huv
    have h2 := (hpartK_card i).symm.trans (heq_b i); omega
  refine ⟨fun i ↦ (hpartK_card i).symm.trans (heq_b i), hno_in,
    fun i j hij u huK huP v hvK hvP ↦ ?_⟩
  have hpart_indep : ∀ r : Fin k, ∀ x ∈ partK r, ∀ y ∈ partK r, x ∈ K.verts ∧ ¬ K.Adj x y :=
    fun r x hx y hy ↦ ⟨(Finset.mem_filter.mp hx).2.1,
      hno_in r x (Finset.mem_filter.mp hx).2.2 y (Finset.mem_filter.mp hy).2.2⟩
  have hne_part := complTarget_not_same_part_of_card_b φ (heq_b j) (hpart_indep j) huK
    (fun h ↦ Finset.disjoint_left.mp (hdisj hij) huP (Finset.mem_filter.mp h).2.2)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvK, hvP⟩)
  exact (φ.symm.map_rel_iff (a := ⟨u, huK⟩) (b := ⟨v, hvK⟩)).mp hne_part

lemma copyCount_complTarget_le_prod_choose {V : Type*} [Fintype V] {k a b : ℕ}
    (hb : 2 * a - 2 < b) (G : SimpleGraph V) (P : Fin k → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hcov : ∀ v : V, ∃ i : Fin k, v ∈ P i)
    (hdeg : ∀ i : Fin k, ∀ v ∈ P i, Nat.card {w : V // w ∈ P i ∧ G.Adj v w} < a) :
    G.copyCount (complTarget k b) ≤ ∏ i : Fin k, (P i).card.choose b := by
  classical
  let Target := ∀ i : Fin k, ↥((P i).powersetCard b)
  have hTarget_card : Nat.card Target = ∏ i : Fin k, (P i).card.choose b := by
    rw [Nat.card_pi]; simp_rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard]
  rw [copyCount_eq_nat_card, ← hTarget_card]
  let toT : {K : G.Subgraph // Nonempty (complTarget k b ≃g K.coe)} → Target := fun K i ↦
    let hresp := complTarget_respects_partition hb G P hdisj hcov hdeg K.2.some
    ⟨Finset.univ.filter fun v ↦ v ∈ K.1.verts ∧ v ∈ P i,
      Finset.mem_powersetCard.mpr ⟨fun _ hv ↦ (Finset.mem_filter.mp hv).2.2, by
        have hc : (Finset.univ.filter fun v ↦ v ∈ K.1.verts ∧ v ∈ P i).card =
            Nat.card {v : V // v ∈ K.1.verts ∧ v ∈ P i} := by
          rw [← Fintype.card_coe, Fintype.card_eq_nat_card]
          exact Nat.card_congr
            ⟨fun z ↦ ⟨z.1, (Finset.mem_filter.mp z.2).2⟩,
             fun z ↦ ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩,
             fun _ ↦ rfl, fun _ ↦ rfl⟩
        exact hc.trans (hresp.1 i)⟩⟩
  refine Nat.card_le_card_of_injective toT fun K₁ K₂ hEq ↦ ?_
  have hpart (i : Fin k) (v : V) :
      (v ∈ K₁.1.verts ∧ v ∈ P i) ↔ (v ∈ K₂.1.verts ∧ v ∈ P i) := by
    simpa [toT] using Finset.ext_iff.mp (congrArg Subtype.val (congrFun hEq i)) v
  have hverts : K₁.1.verts = K₂.1.verts := Set.ext fun v ↦ by
    obtain ⟨i, hi⟩ := hcov v; simpa [hi] using hpart i v
  have hr1 := complTarget_respects_partition hb G P hdisj hcov hdeg K₁.2.some
  have hr2 := complTarget_respects_partition hb G P hdisj hcov hdeg K₂.2.some
  refine Subtype.ext (Subgraph.ext hverts (funext₂ fun u v ↦ propext ?_))
  by_cases hu : u ∈ K₁.1.verts <;> by_cases hv : v ∈ K₁.1.verts
  · obtain ⟨iu, hiu⟩ := hcov u; obtain ⟨iv, hiv⟩ := hcov v
    by_cases hiu_iv : iu = iv
    · subst hiu_iv; exact iff_of_false (hr1.2.1 iu u hiu v hiv) (hr2.2.1 iu u hiu v hiv)
    · exact iff_of_true (hr1.2.2 iu iv hiu_iv u hu hiu v hv hiv)
        (hr2.2.2 iu iv hiu_iv u (hverts ▸ hu) hiu v (hverts ▸ hv) hiv)
  · exact iff_of_false (fun h ↦ hv (K₁.1.edge_vert h.symm))
      (fun h ↦ hv (hverts ▸ K₂.1.edge_vert h.symm))
  · exact iff_of_false (fun h ↦ hu (K₁.1.edge_vert h))
      (fun h ↦ hu (hverts ▸ K₂.1.edge_vert h))
  · exact iff_of_false (fun h ↦ hu (K₁.1.edge_vert h))
      (fun h ↦ hu (hverts ▸ K₂.1.edge_vert h))

lemma copyCountIntersecting_complTarget_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k b : ℕ) (S : Finset V) :
    copyCountIntersecting (complTarget k b) G S ≤
      (k * b) * S.card * (Fintype.card V) ^ (k * b - 1) := by
  classical
  let W := Σ _ : Fin k, Fin b; have hW : Fintype.card W = k * b := by simp [W]
  let Target := {K : G.Subgraph // Nonempty (complTarget k b ≃g K.coe) ∧
    (K.verts ∩ (S : Set V)).Nonempty}
  have hex (K : Target) : ∃ p : W, (K.2.1.some p).1 ∈ S := by
    obtain ⟨u, huK, huS⟩ := K.2.2; let φ := K.2.1.some
    exact ⟨φ.symm ⟨u, huK⟩, by simpa [φ] using Finset.mem_coe.mp huS⟩
  have hfib (p : W) : Fintype.card {z : W // z ≠ p} = k * b - 1 := by
    rw [Fintype.card_congr ⟨fun z ↦ ⟨z.1, Finset.mem_compl.mpr (by simp [z.2])⟩,
      fun z ↦ ⟨z.1, by simpa using Finset.mem_compl.mp z.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      (β := ↥(({p} : Finset W)ᶜ)), Fintype.card_coe, Finset.card_compl, hW, Finset.card_singleton]
  let eqv (p : W) := (Fintype.equivFinOfCardEq (hfib p)).symm
  let Cod := Σ p : W, S × (Fin (k * b - 1) → V)
  let mkInj : Target → Cod := fun K ↦ let p := (hex K).choose; let φ := K.2.1.some
    ⟨p, ⟨(φ p).1, (hex K).choose_spec⟩, fun i ↦ (φ (eqv p i).1).1⟩
  have hinj : Function.Injective mkInj := fun K₁ K₂ hEq ↦ by
    have hp := congrArg Sigma.fst hEq
    have hfun (z : W) : (K₁.2.1.some z).1 = (K₂.2.1.some z).1 := by
      by_cases hz : z = (hex K₁).choose
      · subst hz; exact (congrArg (fun x : Cod ↦ x.2.1.1) hEq).trans
          (congrArg (fun p : W ↦ (K₂.2.1.some p).1) hp.symm)
      · let fK (K : Target) : Fin (k * b - 1) → V := fun i ↦
          (K.2.1.some (eqv (hex K).choose i).1).1
        have hf_heq : HEq (fK K₁) (fK K₂) := by
          have hpair : ∀ (p₁ p₂ : W) (_ : p₁ = p₂) (s₁ s₂ : S × (Fin (k * b - 1) → V)),
              HEq s₁ s₂ → s₁.2 = s₂.2 := by
            rintro _ _ rfl _ _ hs; exact congrArg Prod.snd (eq_of_heq hs)
          exact heq_of_eq (hpair _ _ hp _ _ (Sigma.ext_iff.mp hEq).2)
        have hf := congrFun (eq_of_heq hf_heq) ((eqv (hex K₁).choose).symm ⟨z, hz⟩)
        have hval : ∀ {a c : W} (_ : a = c) x, (eqv c ((eqv a).symm x)).1 = x.1 := by
          rintro a _ rfl x; simp
        dsimp only [fK] at hf; rwa [hval rfl ⟨z, hz⟩, hval hp ⟨z, hz⟩] at hf
    have hv (K : G.Subgraph) (φ : complTarget k b ≃g K.coe) (v) : v ∈ K.verts ↔ ∃ z, (φ z).1 = v :=
      ⟨fun h ↦ ⟨φ.symm ⟨v, h⟩, congrArg Subtype.val (φ.apply_symm_apply _)⟩,
        fun ⟨_, h⟩ ↦ h ▸ (φ _).2⟩
    have ha (K : G.Subgraph) (φ : complTarget k b ≃g K.coe) (u v) :
        K.Adj u v ↔ ∃ a c, (complTarget k b).Adj a c ∧ (φ a).1 = u ∧ (φ c).1 = v :=
      ⟨fun e ↦ ⟨_, _, (φ.symm.map_rel_iff (a := ⟨u, K.edge_vert e⟩)
          (b := ⟨v, K.edge_vert e.symm⟩)).mpr e,
        congrArg Subtype.val (φ.apply_symm_apply _), congrArg Subtype.val (φ.apply_symm_apply _)⟩,
       fun ⟨_, _, hac, h1, h2⟩ ↦ h1 ▸ h2 ▸ (φ.map_rel_iff.mpr hac)⟩
    refine Subtype.ext (Subgraph.ext (Set.ext fun v ↦ ?_) (funext₂ fun u v ↦ propext ?_)) <;>
      [rw [hv K₁.1 K₁.2.1.some, hv K₂.1 K₂.2.1.some];
       rw [ha K₁.1 K₁.2.1.some, ha K₂.1 K₂.2.1.some]] <;> simp_rw [hfun]
  rw [copyCountIntersecting_def, copyCountIntersectingSet_def]
  calc Nat.card Target ≤ Nat.card Cod := Nat.card_le_card_of_injective mkInj hinj
    _ = (k * b) * S.card * (Fintype.card V) ^ (k * b - 1) := by
          simp [Cod, Nat.card_eq_fintype_card, hW, mul_assoc]

lemma card_complTarget_pair_in_finset_le' {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k b : ℕ) (U₁ U₂ : Finset V) (P : G.Subgraph → Prop)
    (hP : ∀ K : G.Subgraph, Nonempty (complTarget k b ≃g K.coe) → P K →
      ∃ u₁ ∈ K.verts, ∃ u₂ ∈ K.verts, u₁ ≠ u₂ ∧ u₁ ∈ U₁ ∧ u₂ ∈ U₂) :
    Nat.card {K : G.Subgraph // Nonempty (complTarget k b ≃g K.coe) ∧ P K} ≤
      (k * b) ^ 2 * U₁.card * U₂.card * (Fintype.card V) ^ (k * b - 2) := by
  classical
  let W := Σ _ : Fin k, Fin b; have hW : Fintype.card W = k * b := by simp [W]
  let PairW := {p : W × W // p.1 ≠ p.2}
  let Target := {K : G.Subgraph // Nonempty (complTarget k b ≃g K.coe) ∧ P K}
  have hex (K : Target) : ∃ p : PairW, (K.2.1.some p.1.1).1 ∈ U₁ ∧ (K.2.1.some p.1.2).1 ∈ U₂ := by
    obtain ⟨u₁, h1, u₂, h2, hne, hu₁, hu₂⟩ := hP K.1 K.2.1 K.2.2; let φ := K.2.1.some
    exact ⟨⟨(φ.symm ⟨u₁, h1⟩, φ.symm ⟨u₂, h2⟩),
      fun h ↦ hne (by simpa using congrArg (fun x ↦ (φ x).1) h)⟩, by simpa [φ], by simpa [φ]⟩
  have hfib (p : PairW) : Fintype.card {z : W // z ≠ p.1.1 ∧ z ≠ p.1.2} = k * b - 2 := by
    rw [Fintype.card_congr ⟨fun z ↦ ⟨z.1, Finset.mem_compl.mpr (by simp [z.2.1, z.2.2])⟩,
      fun z ↦ ⟨z.1, by simpa [not_or] using Finset.mem_compl.mp z.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      (β := ↥(({p.1.1, p.1.2} : Finset W)ᶜ)), Fintype.card_coe, Finset.card_compl, hW,
      Finset.card_pair p.2]
  let eqv (p : PairW) := (Fintype.equivFinOfCardEq (hfib p)).symm
  let Cod := PairW × U₁ × U₂ × (Fin (k * b - 2) → V)
  let mkInj : Target → Cod := fun K ↦ let p := (hex K).choose; let φ := K.2.1.some
    (p, ⟨(φ p.1.1).1, (hex K).choose_spec.1⟩, ⟨(φ p.1.2).1, (hex K).choose_spec.2⟩,
      fun i ↦ (φ (eqv p i).1).1)
  have hinj : Function.Injective mkInj := fun K₁ K₂ hEq ↦ by
    have hp := congrArg Prod.fst hEq
    have hfun (z : W) : (K₁.2.1.some z).1 = (K₂.2.1.some z).1 := by
      by_cases hz₁ : z = (hex K₁).choose.1.1
      · exact hz₁ ▸ (congrArg (fun x : Cod ↦ x.2.1.1) hEq).trans
          (congrArg (fun p : PairW ↦ (K₂.2.1.some p.1.1).1) hp.symm)
      · by_cases hz₂ : z = (hex K₁).choose.1.2
        · exact hz₂ ▸ (congrArg (fun x : Cod ↦ x.2.2.1.1) hEq).trans
            (congrArg (fun p : PairW ↦ (K₂.2.1.some p.1.2).1) hp.symm)
        · have hf := congrFun (congrArg (fun x : Cod ↦ x.2.2.2) hEq)
            ((eqv (hex K₁).choose).symm ⟨z, hz₁, hz₂⟩)
          have hval : ∀ {a c : PairW} (_ : a = c) x, (eqv c ((eqv a).symm x)).1 = x.1 := by
            rintro a _ rfl x; simp
          dsimp only [mkInj] at hf; rwa [hval rfl ⟨z, hz₁, hz₂⟩, hval hp ⟨z, hz₁, hz₂⟩] at hf
    have hv (K : G.Subgraph) (φ : complTarget k b ≃g K.coe) (v) : v ∈ K.verts ↔ ∃ z, (φ z).1 = v :=
      ⟨fun h ↦ ⟨φ.symm ⟨v, h⟩, congrArg Subtype.val (φ.apply_symm_apply _)⟩,
        fun ⟨_, h⟩ ↦ h ▸ (φ _).2⟩
    have ha (K : G.Subgraph) (φ : complTarget k b ≃g K.coe) (u v) :
        K.Adj u v ↔ ∃ a c, (complTarget k b).Adj a c ∧ (φ a).1 = u ∧ (φ c).1 = v :=
      ⟨fun e ↦ ⟨_, _, (φ.symm.map_rel_iff (a := ⟨u, K.edge_vert e⟩)
          (b := ⟨v, K.edge_vert e.symm⟩)).mpr e,
        congrArg Subtype.val (φ.apply_symm_apply _), congrArg Subtype.val (φ.apply_symm_apply _)⟩,
       fun ⟨_, _, hac, h1, h2⟩ ↦ h1 ▸ h2 ▸ (φ.map_rel_iff.mpr hac)⟩
    refine Subtype.ext (Subgraph.ext (Set.ext fun v ↦ ?_) (funext₂ fun u v ↦ propext ?_)) <;>
      [rw [hv K₁.1 K₁.2.1.some, hv K₂.1 K₂.2.1.some];
       rw [ha K₁.1 K₁.2.1.some, ha K₂.1 K₂.2.1.some]] <;> simp_rw [hfun]
  calc Nat.card Target ≤ Nat.card Cod := Nat.card_le_card_of_injective mkInj hinj
    _ = Fintype.card PairW * (U₁.card * U₂.card * (Fintype.card V) ^ (k * b - 2)) := by
          simp [Cod, Nat.card_eq_fintype_card, mul_assoc]
    _ ≤ _ := by
          simpa only [mul_assoc] using Nat.mul_le_mul_right _
            ((Fintype.card_subtype_le _).trans_eq (by simp [hW, sq]))

lemma copyCountIntersecting_singleton_le_of_lt_part {n k a b : ℕ}
    (hk : 2 ≤ k) (ha : 1 ≤ a) (hb : 2 * a - 2 < b) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (Q : Fin k → Finset (Fin n))
    (hQ_disj : Pairwise fun i j ↦ Disjoint (Q i) (Q j))
    (hQ_deg : ∀ i : Fin k, ∀ u ∈ Q i,
      (Finset.univ.filter fun w ↦ w ∈ Q i ∧ G.Adj u w).card < a)
    (w : Fin n) (r : Fin k)
    (hw_deg : (Finset.univ.filter fun u ↦ u ∈ Q r ∧ G.Adj w u).card < a) :
    let Q' := Finset.univ.biUnion Q
    let Bad := Finset.univ \ Q'
    copyCountIntersecting (complTarget k b) G {w} ≤
      (k * b) ^ 2 * Bad.card * n ^ (k * b - 2) +
        (Q r).card.choose (b - 1) *
          ∏ j ∈ Finset.univ.erase r, (Q j ∩ G.neighborFinset w).card.choose b := by
  classical
  intro Q' Bad
  have hk1 : 1 ≤ k := by omega
  have hb1 : 1 ≤ b := by omega
  let AllW := {K : G.Subgraph // Nonempty (complTarget k b ≃g K.coe) ∧
    (K.verts ∩ ({w} : Set (Fin n))).Nonempty}
  let pHitBad (K : AllW) : Prop := ∃ u ∈ K.1.verts, u ≠ w ∧ u ∈ Bad
  let HitBad := {K : AllW // pHitBad K}
  let InQ := {K : AllW // ¬ pHitBad K}
  have hHitBad_le : Nat.card HitBad ≤ (k * b) ^ 2 * Bad.card * n ^ (k * b - 2) := by
    let P1 (K : G.Subgraph) : Prop :=
      (K.verts ∩ ({w} : Set (Fin n))).Nonempty ∧ ∃ u ∈ K.verts, u ≠ w ∧ u ∈ Bad
    refine (Nat.card_le_card_of_injective (fun K : HitBad ↦ (⟨K.1.1, K.1.2.1, K.1.2.2, K.2⟩ :
        {K : G.Subgraph // Nonempty (complTarget k b ≃g K.coe) ∧ P1 K}))
      fun _ _ h ↦ Subtype.ext (Subtype.ext (by injection h))).trans ?_
    simpa [Finset.card_singleton, Fintype.card_fin] using
      card_complTarget_pair_in_finset_le' G k b {w} Bad P1
        fun K _ ⟨⟨_, hK, hxw⟩, u, huK, huw, huB⟩ ↦
          ⟨w, (Set.mem_singleton_iff.mp hxw) ▸ hK, u, huK, huw.symm,
            Finset.mem_singleton_self _, huB⟩
  let Q_in (i : Fin k) : Finset ↥(Q' : Set (Fin n)) := Finset.univ.filter fun x ↦ x.1 ∈ Q i
  have hQin_disj : Pairwise fun i j ↦ Disjoint (Q_in i) (Q_in j) := fun i j hij ↦
    Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ Finset.disjoint_left.mp (hQ_disj hij) h1 h2
  have hQin_cov : ∀ x : ↥(Q' : Set (Fin n)), ∃ i : Fin k, x ∈ Q_in i := fun x ↦ by
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp x.2) with ⟨i, _, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hQin_deg : ∀ i : Fin k, ∀ x ∈ Q_in i,
      Nat.card {y : ↥(Q' : Set (Fin n)) // y ∈ Q_in i ∧ (G.induce (Q' : Set (Fin n))).Adj x y} <
        a := fun i x hx ↦ by
    refine lt_of_le_of_lt ?_ (hQ_deg i x.1 (Finset.mem_filter.mp hx).2)
    rw [← Fintype.card_coe (Finset.univ.filter fun u ↦ u ∈ Q i ∧ G.Adj x.1 u),
      Fintype.card_eq_nat_card]
    exact Nat.card_le_card_of_injective
      (fun y ↦ ⟨y.1.1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp y.2.1).2, y.2.2⟩⟩)
      fun ⟨⟨y₁, _⟩, _⟩ ⟨⟨y₂, _⟩, _⟩ h ↦ by obtain rfl : y₁ = y₂ := congrArg Subtype.val h; rfl
  let Target := ↥((Q r).powersetCard (b - 1)) ×
    ∀ j : ↥(Finset.univ.erase r), ↥((Q j.1 ∩ G.neighborFinset w).powersetCard b)
  have hTarget_card : Nat.card Target =
      (Q r).card.choose (b - 1) *
        ∏ j ∈ Finset.univ.erase r, (Q j ∩ G.neighborFinset w).card.choose b := by
    rw [Nat.card_prod, Nat.card_pi, Nat.card_eq_fintype_card, Fintype.card_coe,
      Finset.card_powersetCard]
    simp_rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard]
    congr 1; exact Finset.prod_coe_sort (Finset.univ.erase r)
      fun j ↦ (Q j ∩ G.neighborFinset w).card.choose b
  let S_of (K : InQ) (j : Fin k) : Finset (Fin n) :=
    Finset.univ.filter fun u ↦ u ∈ K.1.1.verts ∧ u ≠ w ∧ u ∈ Q j
  have hInQ_adj (K : InQ) :
      (S_of K r).card = b - 1 ∧
      (∀ j : Fin k, j ≠ r → (S_of K j).card = b ∧ S_of K j ⊆ Q j ∩ G.neighborFinset w) ∧
      (K.1.1.verts =
        (insert w (S_of K r ∪ (Finset.univ.erase r).biUnion (S_of K)) : Set (Fin n))) ∧
      (∀ x ∈ K.1.1.verts, ∀ y ∈ K.1.1.verts, K.1.1.Adj x y ↔
        ((x = w ∨ x ∈ S_of K r) ∧ ∃ j ≠ r, y ∈ S_of K j) ∨
        ((y = w ∨ y ∈ S_of K r) ∧ ∃ i ≠ r, x ∈ S_of K i) ∨
        (∃ i ≠ r, ∃ j ≠ r, i ≠ j ∧ x ∈ S_of K i ∧ y ∈ S_of K j)) := by
    obtain ⟨u_w, hK_w⟩ := K.1.2.2
    have hwK : w ∈ K.1.1.verts := by
      rcases hK_w with ⟨huK, huw⟩; exact (Set.mem_singleton_iff.mp huw) ▸ huK
    let φ := K.1.2.1.some
    have hmemQ' : ∀ u ∈ K.1.1.verts, u ≠ w → u ∈ Q' := fun u huK huw ↦ by
      by_contra hnot; exact K.2 ⟨u, huK, huw, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩⟩
    let K₀ : (G.induce (Q' : Set (Fin n))).Subgraph :=
      { verts := {x : ↥(Q' : Set (Fin n)) | x.1 ∈ K.1.1.verts ∧ x.1 ≠ w}
        Adj := fun x y ↦ x.1 ≠ w ∧ y.1 ≠ w ∧ K.1.1.Adj x.1 y.1
        adj_sub := fun h ↦ K.1.1.adj_sub h.2.2
        edge_vert := fun h ↦ ⟨K.1.1.edge_vert h.2.2, h.1⟩
        symm := ⟨fun {_ _} h ↦ ⟨h.2.1, h.1, K.1.1.adj_symm h.2.2⟩⟩ }
    let eDel : K₀.coe ≃g ((complTarget k b).induce ({φ.symm ⟨w, hwK⟩}ᶜ : Set _)) :=
      { toFun := fun x ↦ ⟨φ.symm ⟨x.1.1, x.2.1⟩, fun h ↦ x.2.2 (by
          simpa using congrArg (fun z ↦ (φ z).1) h)⟩
        invFun := fun z ↦ ⟨⟨(φ z.1).1, hmemQ' (φ z.1).1 (φ z.1).2 fun h ↦
          z.2 (Set.mem_singleton_iff.mpr (φ.eq_symm_apply.mpr (Subtype.ext h)))⟩,
          (φ z.1).2, fun h ↦ z.2 (Set.mem_singleton_iff.mpr (φ.eq_symm_apply.mpr (Subtype.ext h)))⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext (by simp))
        right_inv := fun z ↦ Subtype.ext (φ.symm_apply_apply z.1)
        map_rel_iff' := fun {a c} ↦ by
          change (complTarget k b).Adj (φ.symm ⟨a.1.1, a.2.1⟩) (φ.symm ⟨c.1.1, c.2.1⟩) ↔
            a.1.1 ≠ w ∧ c.1.1 ≠ w ∧ K.1.1.Adj a.1.1 c.1.1
          rw [φ.symm.map_rel_iff]; exact ⟨fun h ↦ ⟨a.2.2, c.2.2, h⟩, fun h ↦ h.2.2⟩ }
    have hK₀_iso : Nonempty (complSmaller k b ≃g K₀.coe) :=
      ⟨(complTargetInduceComplSingletonIso hk1 (φ.symm ⟨w, hwK⟩)).symm.trans eDel.symm⟩
    obtain ⟨i₀, ⟨hi₀, hrest, hno_other⟩, _⟩ :=
      completeMultipartite_sub_one_part_sizes hk hb (G.induce (Q' : Set (Fin n)))
        Q_in hQin_disj hQin_cov hQin_deg hK₀_iso
    have hS_card_eq (j : Fin k) :
        (S_of K j).card = Nat.card {x : ↥(Q' : Set (Fin n)) // x ∈ K₀.verts ∧ x ∈ Q_in j} := by
      rw [← Fintype.card_coe (S_of K j), Fintype.card_eq_nat_card]
      refine Nat.card_congr
        ⟨fun x ↦ ⟨⟨x.1, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ _, (Finset.mem_filter.mp x.2).2.2.2⟩)⟩,
          ⟨(Finset.mem_filter.mp x.2).2.1, (Finset.mem_filter.mp x.2).2.2.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.2).2.2.2⟩⟩,
         fun x ↦ ⟨x.1.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, x.2.1.1, x.2.1.2, (Finset.mem_filter.mp x.2.2).2⟩⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hS_indep_other (j : Fin k) (hj : j ≠ i₀) :
        ∀ u (hu : u ∈ S_of K j) v (hv : v ∈ S_of K j), u ∈ K.1.1.verts ∧ ¬ K.1.1.Adj u v := by
      intro u hu v hv
      have hu' := Finset.mem_filter.mp hu; have hv' := Finset.mem_filter.mp hv
      refine ⟨hu'.2.1, fun huv ↦ hno_other j hj
        ⟨u, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hu'.2.2.2⟩)⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'.2.2.2⟩)
        ⟨v, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hv'.2.2.2⟩)⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'.2.2.2⟩) ⟨hu'.2.2.1, hv'.2.2.1, huv⟩⟩
    have hw_adj_other (j : Fin k) (hj : j ≠ i₀) : ∀ u ∈ S_of K j, K.1.1.Adj w u := fun u hu ↦ by
      have hne_part := complTarget_not_same_part_of_card_b φ ((hS_card_eq j).trans (hrest j hj))
        (hS_indep_other j hj) hwK (fun h ↦ (Finset.mem_filter.mp h).2.2.1 rfl) hu
      exact (φ.symm.map_rel_iff (a := ⟨w, hwK⟩)
        (b := ⟨u, (hS_indep_other j hj u hu u hu).1⟩)).mp hne_part
    have hi₀_eq : i₀ = r := by
      by_contra hne
      have hcard_r : (S_of K r).card = b := (hS_card_eq r).trans (hrest r (Ne.symm hne))
      have hsub_deg : S_of K r ⊆ Finset.univ.filter fun u ↦ u ∈ Q r ∧ G.Adj w u := fun u hu ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.2.2,
          K.1.1.adj_sub (hw_adj_other r (Ne.symm hne) u hu)⟩
      have hle_deg := (Finset.card_le_card hsub_deg).trans_lt hw_deg; omega
    subst i₀
    have hSr_card : (S_of K r).card = b - 1 := (hS_card_eq r).trans hi₀
    have hSj_prop (j : Fin k) (hj : j ≠ r) :
        (S_of K j).card = b ∧ S_of K j ⊆ Q j ∩ G.neighborFinset w :=
      ⟨(hS_card_eq j).trans (hrest j hj), fun u hu ↦ Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp hu).2.2.2,
          (G.mem_neighborFinset w u).mpr (K.1.1.adj_sub (hw_adj_other j hj u hu))⟩⟩
    have hS_inj : ∀ j₁ j₂ : Fin k, j₁ ≠ r → j₂ ≠ r → j₁ ≠ j₂ →
        ∀ u (hu : u ∈ S_of K j₁) v (hv : v ∈ S_of K j₂),
        (φ.symm ⟨u, (Finset.mem_filter.mp hu).2.1⟩).1 ≠
          (φ.symm ⟨v, (Finset.mem_filter.mp hv).2.1⟩).1 := fun j₁ j₂ h1 h2 h12 u hu v hv hEq ↦ by
      have hu_not : u ∉ S_of K j₂ := fun h ↦ Finset.disjoint_left.mp (hQ_disj h12)
        (Finset.mem_filter.mp hu).2.2.2 (Finset.mem_filter.mp h).2.2.2
      exact complTarget_not_same_part_of_card_b φ (hSj_prop j₂ h2).1 (hS_indep_other j₂ h2)
        (Finset.mem_filter.mp hu).2.1 hu_not hv hEq
    have hSr_part (u : Fin n) (hu : u ∈ S_of K r) :
        (φ.symm ⟨u, (Finset.mem_filter.mp hu).2.1⟩).1 = (φ.symm ⟨w, hwK⟩).1 := by
      by_contra hne_w
      let v₀ := φ.symm ⟨w, hwK⟩
      let rep (j : ↥(Finset.univ.erase r)) : Fin k :=
        let hne : (S_of K j.1).Nonempty := Finset.card_pos.mp (by
          rw [(hSj_prop j.1 (Finset.mem_erase.mp j.2).1).1]; exact hb1)
        (φ.symm ⟨hne.choose, (Finset.mem_filter.mp hne.choose_spec).2.1⟩).1
      have hrep_inj : Function.Injective rep := fun j₁ j₂ hEq ↦ by
        by_contra hne_j
        have h1 := (Finset.mem_erase.mp j₁.2).1; have h2 := (Finset.mem_erase.mp j₂.2).1
        have hne1 : (S_of K j₁.1).Nonempty :=
          Finset.card_pos.mp (by rw [(hSj_prop j₁.1 h1).1]; exact hb1)
        have hne2 : (S_of K j₂.1).Nonempty :=
          Finset.card_pos.mp (by rw [(hSj_prop j₂.1 h2).1]; exact hb1)
        exact hS_inj j₁.1 j₂.1 h1 h2 (fun h ↦ hne_j (Subtype.ext h))
          hne1.choose hne1.choose_spec hne2.choose hne2.choose_spec hEq
      have hrep_ne_w (j : ↥(Finset.univ.erase r)) : rep j ≠ v₀.1 := fun hEq ↦ by
        have h1 := (Finset.mem_erase.mp j.2).1
        have hne1 : (S_of K j.1).Nonempty :=
          Finset.card_pos.mp (by rw [(hSj_prop j.1 h1).1]; exact hb1)
        exact (φ.symm.map_rel_iff (a := ⟨w, hwK⟩)
          (b := ⟨hne1.choose, (Finset.mem_filter.mp hne1.choose_spec).2.1⟩)).mpr
          (hw_adj_other j.1 h1 hne1.choose hne1.choose_spec) hEq.symm
      by_cases hu_hit : ∃ j : ↥(Finset.univ.erase r),
          (φ.symm ⟨u, (Finset.mem_filter.mp hu).2.1⟩).1 = rep j
      · obtain ⟨j, hj⟩ := hu_hit
        have hjr := (Finset.mem_erase.mp j.2).1
        have hne1 : (S_of K j.1).Nonempty :=
          Finset.card_pos.mp (by rw [(hSj_prop j.1 hjr).1]; exact hb1)
        have hu_not_Sj : u ∉ S_of K j.1 := fun h ↦ Finset.disjoint_left.mp (hQ_disj hjr.symm)
          (Finset.mem_filter.mp hu).2.2.2 (Finset.mem_filter.mp h).2.2.2
        exact complTarget_not_same_part_of_card_b φ (hSj_prop j.1 hjr).1 (hS_indep_other j.1 hjr)
          (Finset.mem_filter.mp hu).2.1 hu_not_Sj hne1.choose_spec hj
      · push Not at hu_hit
        let T_parts := insert (φ.symm ⟨u, (Finset.mem_filter.mp hu).2.1⟩).1
          (Finset.univ.image rep)
        have hT_sub := (Finset.card_le_univ (insert v₀.1 T_parts)).trans_eq (Fintype.card_fin k)
        have hv0_not : v₀.1 ∉ T_parts := fun h ↦ by
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hne_w h1.symm
          · rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩; exact hrep_ne_w j hj
        have hu_not : (φ.symm ⟨u, (Finset.mem_filter.mp hu).2.1⟩).1 ∉ Finset.univ.image rep :=
          fun h ↦ by rcases Finset.mem_image.mp h with ⟨j, _, hj⟩; exact hu_hit j hj.symm
        rw [Finset.card_insert_of_notMem hv0_not, Finset.card_insert_of_notMem hu_not,
          Finset.card_image_of_injective _ hrep_inj, Finset.card_univ, Fintype.card_coe,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin] at hT_sub
        omega
    have hVerts : K.1.1.verts =
        (insert w (S_of K r ∪ (Finset.univ.erase r).biUnion (S_of K)) : Set (Fin n)) :=
      Set.ext fun u ↦ by
        simp only [Finset.coe_biUnion, Set.mem_insert_iff, Set.mem_union,
          Set.mem_iUnion, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_filter, true_and, S_of]
        refine ⟨fun huK ↦ ?_, fun h ↦ ?_⟩
        · by_cases huw : u = w
          · exact Or.inl huw
          · rcases Finset.mem_biUnion.mp (hmemQ' u huK huw) with ⟨i, _, hiQ⟩
            by_cases hir : i = r
            · subst hir; exact Or.inr (Or.inl ⟨huK, huw, hiQ⟩)
            · exact Or.inr (Or.inr ⟨i, hir, huK, huw, hiQ⟩)
        · rcases h with rfl | ⟨huK, _⟩ | ⟨_, _, huK, _⟩
          exacts [hwK, huK, huK]
    refine ⟨hSr_card, hSj_prop, hVerts, fun x hx y hy ↦ ?_⟩
    have hpart_of : ∀ z ∈ K.1.1.verts,
        (z = w ∨ z ∈ S_of K r) ∨ ∃ j ≠ r, z ∈ S_of K j := fun z hz ↦ by
      rw [hVerts] at hz
      rcases hz with rfl | hzR | hzU
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr hzR)
      · rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hzU) with ⟨j, hj, hzj⟩
        exact Or.inr ⟨j, (Finset.mem_erase.mp hj).1, hzj⟩
    have hnot_r {a b' : Fin n} (haR : a = w ∨ a ∈ S_of K r) (hbR : b' = w ∨ b' ∈ S_of K r) :
        ¬ K.1.1.Adj a b' := fun hab ↦ by
      have haK : a ∈ K.1.1.verts := by
        rcases haR with rfl | h; exacts [hwK, (Finset.mem_filter.mp h).2.1]
      have hbK : b' ∈ K.1.1.verts := by
        rcases hbR with rfl | h; exacts [hwK, (Finset.mem_filter.mp h).2.1]
      have ha_p : (φ.symm ⟨a, haK⟩).1 = (φ.symm ⟨w, hwK⟩).1 := by
        rcases haR with rfl | h; exacts [rfl, hSr_part a h]
      have hb_p : (φ.symm ⟨b', hbK⟩).1 = (φ.symm ⟨w, hwK⟩).1 := by
        rcases hbR with rfl | h; exacts [rfl, hSr_part b' h]
      exact (φ.symm.map_rel_iff (a := ⟨a, haK⟩) (b := ⟨b', hbK⟩)).mpr hab
        (ha_p.trans hb_p.symm)
    have hadj_rj {a b' : Fin n} (haR : a = w ∨ a ∈ S_of K r) {j : Fin k} (hj : j ≠ r)
        (hbJ : b' ∈ S_of K j) : K.1.1.Adj a b' := by
      have haK : a ∈ K.1.1.verts := by
        rcases haR with rfl | h; exacts [hwK, (Finset.mem_filter.mp h).2.1]
      have hbK := (Finset.mem_filter.mp hbJ).2.1
      have ha_p : (φ.symm ⟨a, haK⟩).1 = (φ.symm ⟨w, hwK⟩).1 := by
        rcases haR with rfl | h; exacts [rfl, hSr_part a h]
      have hb_p : (φ.symm ⟨b', hbK⟩).1 ≠ (φ.symm ⟨w, hwK⟩).1 :=
        (φ.symm.map_rel_iff (a := ⟨b', hbK⟩) (b := ⟨w, hwK⟩)).mpr (hw_adj_other j hj b' hbJ).symm
      exact (φ.symm.map_rel_iff (a := ⟨a, haK⟩) (b := ⟨b', hbK⟩)).mp
        (by simpa [ha_p] using hb_p.symm)
    rcases hpart_of x hx with hxR | ⟨ix, hix, hxI⟩ <;>
      rcases hpart_of y hy with hyR | ⟨iy, hiy, hyI⟩
    · refine ⟨fun h ↦ absurd h (hnot_r hxR hyR), ?_⟩
      rintro (⟨_, j, hj, hyJ⟩ | ⟨_, i, hi, hxI⟩ | ⟨i, hi, _, _, _, hxI, _⟩)
      · rcases hyR with rfl | hyr
        · exact False.elim ((Finset.mem_filter.mp hyJ).2.2.1 rfl)
        · exact False.elim (Finset.disjoint_left.mp (hQ_disj hj.symm)
            (Finset.mem_filter.mp hyr).2.2.2 (Finset.mem_filter.mp hyJ).2.2.2)
      · rcases hxR with rfl | hxr
        · exact False.elim ((Finset.mem_filter.mp hxI).2.2.1 rfl)
        · exact False.elim (Finset.disjoint_left.mp (hQ_disj hi.symm)
            (Finset.mem_filter.mp hxr).2.2.2 (Finset.mem_filter.mp hxI).2.2.2)
      · rcases hxR with rfl | hxr
        · exact False.elim ((Finset.mem_filter.mp hxI).2.2.1 rfl)
        · exact False.elim (Finset.disjoint_left.mp (hQ_disj hi.symm)
            (Finset.mem_filter.mp hxr).2.2.2 (Finset.mem_filter.mp hxI).2.2.2)
    · exact iff_of_true (hadj_rj hxR hiy hyI) (Or.inl ⟨hxR, iy, hiy, hyI⟩)
    · exact iff_of_true (hadj_rj hyR hix hxI).symm (Or.inr (Or.inl ⟨hyR, ix, hix, hxI⟩))
    · by_cases hij : ix = iy
      · subst hij; refine ⟨fun h ↦ absurd h ((hS_indep_other ix hix x hxI y hyI).2), ?_⟩
        rintro (⟨hxR, _⟩ | ⟨hyR, _⟩ | ⟨i, hi, j, hj, hij, hxI', hyI'⟩)
        · rcases hxR with rfl | hxr
          · exact False.elim ((Finset.mem_filter.mp hxI).2.2.1 rfl)
          · exact False.elim (Finset.disjoint_left.mp (hQ_disj hix)
              (Finset.mem_filter.mp hxI).2.2.2 (Finset.mem_filter.mp hxr).2.2.2)
        · rcases hyR with rfl | hyr
          · exact False.elim ((Finset.mem_filter.mp hyI).2.2.1 rfl)
          · exact False.elim (Finset.disjoint_left.mp (hQ_disj hix)
              (Finset.mem_filter.mp hyI).2.2.2 (Finset.mem_filter.mp hyr).2.2.2)
        · have hx_eq : i = ix := by
            by_contra hne; exact Finset.disjoint_left.mp (hQ_disj hne)
              (Finset.mem_filter.mp hxI').2.2.2 (Finset.mem_filter.mp hxI).2.2.2
          have hy_eq : j = ix := by
            by_contra hne; exact Finset.disjoint_left.mp (hQ_disj hne)
              (Finset.mem_filter.mp hyI').2.2.2 (Finset.mem_filter.mp hyI).2.2.2
          exact False.elim (hij (hx_eq.trans hy_eq.symm))
      · exact iff_of_true ((φ.symm.map_rel_iff (a := ⟨x, (Finset.mem_filter.mp hxI).2.1⟩)
          (b := ⟨y, (Finset.mem_filter.mp hyI).2.1⟩)).mp (hS_inj ix iy hix hiy hij x hxI y hyI))
          (Or.inr (Or.inr ⟨ix, hix, iy, hiy, hij, hxI, hyI⟩))
  let toT : InQ → Target := fun K ↦
    let hP := hInQ_adj K
    (⟨S_of K r, Finset.mem_powersetCard.mpr ⟨fun _ hu ↦ (Finset.mem_filter.mp hu).2.2.2, hP.1⟩⟩,
     fun j ↦ ⟨S_of K j.1, Finset.mem_powersetCard.mpr
        ⟨(hP.2.1 j.1 (Finset.mem_erase.mp j.2).1).2, (hP.2.1 j.1 (Finset.mem_erase.mp j.2).1).1⟩⟩)
  have hInQ_le : Nat.card InQ ≤ Nat.card Target := by
    refine Nat.card_le_card_of_injective toT fun K₁ K₂ hEq ↦ ?_
    have hSr : S_of K₁ r = S_of K₂ r := congrArg (fun x : Target ↦ x.1.1) hEq
    have hS_all (j : Fin k) : S_of K₁ j = S_of K₂ j :=
      if hj : j = r then hj ▸ hSr else congrArg Subtype.val
        (congrFun (congrArg Prod.snd hEq) ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩)
    have hP₁ := hInQ_adj K₁; have hP₂ := hInQ_adj K₂
    have hverts : K₁.1.1.verts = K₂.1.1.verts := by
      rw [hP₁.2.2.1, hP₂.2.2.1, hSr]
      congr 3; exact Finset.biUnion_congr rfl fun j _ ↦ hS_all j
    refine Subtype.ext (Subtype.ext (Subgraph.ext hverts (funext₂ fun u v ↦ propext ?_)))
    by_cases hu : u ∈ K₁.1.1.verts <;> by_cases hv : v ∈ K₁.1.1.verts
    · rw [hP₁.2.2.2 u hu v hv, hP₂.2.2.2 u (hverts ▸ hu) v (hverts ▸ hv)]
      simp only [hS_all]
    · exact iff_of_false (fun h ↦ hv (K₁.1.1.edge_vert h.symm))
        (fun h ↦ hv (hverts ▸ K₂.1.1.edge_vert h.symm))
    · exact iff_of_false (fun h ↦ hu (K₁.1.1.edge_vert h))
        (fun h ↦ hu (hverts ▸ K₂.1.1.edge_vert h))
    · exact iff_of_false (fun h ↦ hu (K₁.1.1.edge_vert h))
        (fun h ↦ hu (hverts ▸ K₂.1.1.edge_vert h))
  rw [copyCountIntersecting_def, copyCountIntersectingSet_def, Finset.coe_singleton]
  have hsplit : Nat.card AllW = Nat.card HitBad + Nat.card InQ :=
    (Nat.card_congr (Equiv.sumCompl pHitBad).symm).trans Nat.card_sum
  change Nat.card AllW ≤ _; rw [hsplit, ← hTarget_card]; exact Nat.add_le_add hHitBad_le hInQ_le

lemma sharp_lower_bound_copyCountIntersecting_turanGraph_last
    {n k b : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) (hn : k * (b + 2) ≤ n) :
    have hn1 : 1 ≤ n := by nlinarith
    (n / k - 1 - b) ^ (k * b - 1) ≤
      (Nat.factorial (b - 1) * (Nat.factorial b) ^ (k - 1)) *
        copyCountIntersecting (complTarget k b) (turanGraph n k)
          {⟨n - 1, Nat.sub_lt hn1 Nat.zero_lt_one⟩} := by
  classical
  have hn1 : 1 ≤ n := by nlinarith
  let u₀ : Fin n := ⟨n - 1, Nat.sub_lt hn1 Nat.zero_lt_one⟩
  let P (z : Fin n) : Fin k := ⟨z.val % k, Nat.mod_lt _ hk⟩
  let i₀ := P u₀; let M := n / k - 1
  have hdiv1 : b + 2 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by simpa [mul_comm] using hn)
  let C (r : Fin k) : Finset (Fin n) := (Finset.univ.erase u₀).filter fun z ↦ P z = r
  have hC_card (r : Fin k) : M ≤ (C r).card := by
    have hvtx (t : Fin M) : t.val * k + r.val < n - 1 := by
      have h1 : t.val * k + r.val < M * k := by
        have ht := Nat.mul_le_mul_right k (Nat.succ_le_of_lt t.isLt)
        rw [Nat.add_one_mul] at ht; have hr := r.isLt; omega
      have h2 : M * k + k ≤ n := by
        dsimp [M]; rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
        exact Nat.div_mul_le_self n k
      have hMk : M * k ≤ n - 1 := by omega
      exact lt_of_lt_of_le h1 hMk
    let g : Fin M → Fin n := fun t ↦
      ⟨t.val * k + r.val, Nat.lt_of_lt_of_le (hvtx t) (Nat.sub_le n 1)⟩
    have hle : (Finset.univ : Finset (Fin M)).card ≤ (C r).card :=
      Finset.card_le_card_of_injOn g
        (fun t _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨fun (h : g t = u₀) ↦ by
            have hlt := hvtx t
            have hval : t.val * k + r.val = n - 1 := congrArg Fin.val h
            omega,
            Finset.mem_univ _⟩,
          Fin.ext (by
            change (t.val * k + r.val) % k = r.val
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt])⟩))
        fun t₁ _ t₂ _ h ↦ Fin.ext (Nat.eq_of_mul_eq_mul_right hk
          (by have hval : t₁.val * k + r.val = t₂.val * k + r.val := congrArg Fin.val h; omega))
    simpa [Fintype.card_fin] using hle
  let Target := ∀ r : Fin k, ↥((C r).powersetCard (if r = i₀ then b - 1 else b))
  let Vfin (p : Target) : Finset (Fin n) := insert u₀ (Finset.univ.biUnion fun r ↦ (p r).1)
  have hmem_Vfin (p : Target) {z : Fin n} :
      z ∈ Vfin p ↔ z = u₀ ∨ (z ≠ u₀ ∧ z ∈ (p (P z)).1) := by
    simp only [Vfin, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine or_congr_right ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨_, hz⟩ ↦ ⟨P z, hz⟩⟩
    have hcr := Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (p r).2).1 hr)
    exact ⟨(Finset.mem_erase.mp hcr.1).1, hcr.2.symm ▸ hr⟩
  let mkK : Target → {K : (turanGraph n k).Subgraph //
      Nonempty (complTarget k b ≃g K.coe) ∧ (K.verts ∩ ({u₀} : Set (Fin n))).Nonempty} := fun p ↦
    ⟨(⊤ : (turanGraph n k).Subgraph).induce (Vfin p : Set (Fin n)),
      complTarget_iso_of_partition (Vfin p : Set (Fin n)) P
        (fun x _ y _ ↦ by simp [turanGraph_adj, P, Fin.ext_iff]) fun r ↦ by
        let S : Finset (Fin n) := if r = i₀ then insert u₀ (p r).1 else (p r).1
        have hu_not : u₀ ∉ (p r).1 := fun h ↦
          (Finset.mem_erase.mp (Finset.mem_filter.mp
            ((Finset.mem_powersetCard.mp (p r).2).1 h)).1).1 rfl
        have hpr := (Finset.mem_powersetCard.mp (p r).2).2
        rw [Nat.card_congr ⟨fun ⟨z, hz, hzP⟩ ↦ ⟨z, by
            dsimp only [S]
            split_ifs with hr <;>
              rcases (hmem_Vfin p).mp (Finset.mem_coe.mp hz) with rfl | ⟨_, h2⟩
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hzP ▸ h2)
            · exact absurd hzP.symm hr
            · exact hzP ▸ h2⟩,
          fun ⟨z, hz⟩ ↦ ⟨z, Finset.mem_coe.mpr (by
              dsimp only [S] at hz; split_ifs at hz with hr
              · rcases Finset.mem_insert.mp hz with rfl | h
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, h⟩)
              · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hz⟩)),
            by dsimp only [S] at hz; split_ifs at hz with hr
               · rcases Finset.mem_insert.mp hz with rfl | h
                 · exact hr.symm
                 · exact (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (p r).2).1 h)).2
               · exact (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (p r).2).1 hz)).2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩ (β := ↥S), Nat.card_eq_fintype_card, Fintype.card_coe]
        dsimp only [S]; by_cases hr : r = i₀
        · simp only [hr, ↓reduceIte] at hpr ⊢
          rw [Finset.card_insert_of_notMem hu_not, hpr]; omega
        · simp only [hr, ↓reduceIte] at hpr ⊢; exact hpr,
      ⟨u₀, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), rfl⟩⟩
  have hmkK_inj : Function.Injective mkK := fun p₁ p₂ hEq ↦ funext fun r ↦ Subtype.ext (Finset.ext
    fun z ↦ by
      by_cases hz : z ∈ C r
      · have h1 := Finset.mem_filter.mp hz
        have hV : z ∈ (Vfin p₁ : Set (Fin n)) ↔ z ∈ (Vfin p₂ : Set (Fin n)) :=
          Set.ext_iff.mp (congrArg (fun x ↦ x.1.verts) hEq) z
        rw [Finset.mem_coe, Finset.mem_coe, hmem_Vfin, hmem_Vfin, h1.2] at hV
        simpa [(Finset.mem_erase.mp h1.1).1] using hV
      · exact iff_of_false (fun h ↦ hz ((Finset.mem_powersetCard.mp (p₁ r).2).1 h))
          (fun h ↦ hz ((Finset.mem_powersetCard.mp (p₂ r).2).1 h)))
  have hcard_target : M.choose (b - 1) * (M.choose b) ^ (k - 1) ≤ Nat.card Target := by
    rw [Nat.card_pi]; simp_rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard]
    calc M.choose (b - 1) * (M.choose b) ^ (k - 1)
        = M.choose (if i₀ = i₀ then b - 1 else b) *
            ∏ r ∈ Finset.univ.erase i₀, M.choose (if r = i₀ then b - 1 else b) := by
              rw [Finset.prod_congr rfl fun r hr ↦ by
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hr).1]]
              simp [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                Fintype.card_fin]
      _ = ∏ r : Fin k, M.choose (if r = i₀ then b - 1 else b) :=
            Finset.mul_prod_erase Finset.univ (fun r ↦ M.choose (if r = i₀ then b - 1 else b))
              (Finset.mem_univ i₀)
      _ ≤ _ := Finset.prod_le_prod fun r _ ↦ Nat.choose_le_choose _ (hC_card r)
  have hle_cnt : M.choose (b - 1) * (M.choose b) ^ (k - 1) ≤
      copyCountIntersecting (complTarget k b) (turanGraph n k) {u₀} := by
    rw [copyCountIntersecting_def, copyCountIntersectingSet_def, Finset.coe_singleton]
    exact hcard_target.trans (Nat.card_le_card_of_injective mkK hmkK_inj)
  have hnat_mul : (M - b) ^ (k * b - 1) ≤ (Nat.factorial (b - 1) * (Nat.factorial b) ^ (k - 1)) *
      (M.choose (b - 1) * (M.choose b) ^ (k - 1)) := by
    have : k * b = b + b * (k - 1) := by
      rw [mul_comm k b, ← mul_one_add, Nat.add_sub_cancel' hk, mul_comm]
    calc (M - b) ^ (k * b - 1) = (M - b) ^ (b - 1) * ((M - b) ^ b) ^ (k - 1) := by
          rw [show k * b - 1 = (b - 1) + b * (k - 1) by omega, pow_add, pow_mul]
      _ ≤ M.descFactorial (b - 1) * (M.descFactorial b) ^ (k - 1) := Nat.mul_le_mul
            ((Nat.pow_le_pow_left (by omega) _).trans (sub_pow_le_descFactorial M (b - 1)))
            (Nat.pow_le_pow_left (sub_pow_le_descFactorial M b) _)
      _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose,
          Nat.descFactorial_eq_factorial_mul_choose, mul_pow]; ring
  exact hnat_mul.trans (Nat.mul_le_mul_left _ hle_cnt)

/-! ### 2. Real Simplex Inequalities, Greedy `F`-Embedding, and Nice-Copy Neighbors -/

private lemma one_add_mul_one_sub_pow_le (m : ℕ) (y : ℝ)
    (hy_lo : -1 / ((m + 1 : ℕ) : ℝ) ≤ y) (hy_hi : y ≤ 1) :
    (1 + ((m + 1 : ℕ) : ℝ) * y) * (1 - y) ^ (m + 1) ≤ 1 - y ^ 2 := by
  induction m with
  | zero => simp; linarith
  | succ m ih =>
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlo' : -1 / ((m + 1 : ℕ) : ℝ) ≤ y := by
      have hdiv : -1 / ((m + 1 : ℕ) : ℝ) ≤ -1 / ((m + 2 : ℕ) : ℝ) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact one_div_le_one_div_of_le hm1_pos (by exact_mod_cast Nat.le_succ (m + 1))
      exact hdiv.trans hy_lo
    have hstep : (1 + ((m + 2 : ℕ) : ℝ) * y) * (1 - y) ≤ 1 + ((m + 1 : ℕ) : ℝ) * y := by
      have hcast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]; nlinarith [sq_nonneg y]
    calc (1 + ((m + 2 : ℕ) : ℝ) * y) * (1 - y) ^ (m + 2)
        = ((1 + ((m + 2 : ℕ) : ℝ) * y) * (1 - y)) * (1 - y) ^ (m + 1) := by rw [pow_succ']; ring
      _ ≤ (1 + ((m + 1 : ℕ) : ℝ) * y) * (1 - y) ^ (m + 1) :=
            mul_le_mul_of_nonneg_right hstep (pow_nonneg (by linarith) _)
      _ ≤ 1 - y ^ 2 := ih hlo'

lemma prod_fin_simplex_abs_sub_le {k : ℕ} (hk : 2 ≤ k) (x : Fin k → ℝ)
    (hx : ∀ r, 0 ≤ x r) (hsum : ∑ r : Fin k, x r ≤ 1) {η : ℝ} (hη : 0 ≤ η)
    (hprod : (1 / (k : ℝ)) ^ k * (1 - η ^ 2) ≤ ∏ r : Fin k, x r) :
    ∀ r₀ : Fin k, |x r₀ - 1 / (k : ℝ)| ≤ η := by
  intro r₀
  let s := x r₀
  have hs_le : s ≤ 1 := (Finset.single_le_sum (fun r _ ↦ hx r) (Finset.mem_univ r₀)).trans hsum
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  let y : ℝ := ((k : ℝ) * s - 1) / ((k - 1 : ℕ) : ℝ)
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hy_lo : -1 / ((k - 1 : ℕ) : ℝ) ≤ y :=
    div_le_div_of_nonneg_right (by nlinarith [hx r₀]) hk1_pos.le
  have hy_hi : y ≤ 1 := by rw [div_le_one hk1_pos, hk_cast]; nlinarith
  let t : Finset (Fin k) := Finset.univ.erase r₀
  have ht_card : t.card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hgm := Real.geom_mean_le_arith_mean_weighted t (fun _ ↦ ((k - 1 : ℕ) : ℝ)⁻¹) x
    (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, ht_card, nsmul_eq_mul, mul_inv_cancel₀ hk1_pos.ne'])
    (fun r _ ↦ hx r)
  have hpow_gm := pow_le_pow_left₀
    (Finset.prod_nonneg fun r _ ↦ Real.rpow_nonneg (hx r) _) hgm (k - 1)
  have hLHS_gm : (∏ r ∈ t, x r ^ ((k - 1 : ℕ) : ℝ)⁻¹) ^ (k - 1) = ∏ r ∈ t, x r := by
    rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [← Real.rpow_mul_natCast (hx r), inv_mul_cancel₀ hk1_pos.ne', Real.rpow_one]
  have hRHS_gm : ∑ r ∈ t, ((k - 1 : ℕ) : ℝ)⁻¹ * x r ≤ (1 - s) / ((k - 1 : ℕ) : ℝ) := by
    rw [← Finset.mul_sum, ← div_eq_inv_mul]; refine div_le_div_of_nonneg_right ?_ hk1_pos.le
    have hsplit := Finset.add_sum_erase Finset.univ x (Finset.mem_univ r₀)
    dsimp only [s, t] at *; linarith
  have hprod_t : ∏ r ∈ t, x r ≤ ((1 - s) / ((k - 1 : ℕ) : ℝ)) ^ (k - 1) :=
    hLHS_gm ▸ hpow_gm.trans (pow_le_pow_left₀
      (Finset.sum_nonneg fun r _ ↦ mul_nonneg (by positivity) (hx r)) hRHS_gm _)
  have hkm1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  have hs_eq : s = (1 + ((k - 1 : ℕ) : ℝ) * y) / (k : ℝ) := by
    dsimp only [y]; field_simp [hk_pos.ne', hk1_pos.ne']; ring
  have h1s_eq : (1 - s) / ((k - 1 : ℕ) : ℝ) = (1 - y) / (k : ℝ) := by
    dsimp only [y]; rw [hk_cast]; field_simp [hk_pos.ne', hkm1_ne]; ring
  have hpoly : (1 + ((k - 1 : ℕ) : ℝ) * y) * (1 - y) ^ (k - 1) ≤ 1 - y ^ 2 := by
    have hk_sub : k - 1 = (k - 2) + 1 := by omega
    rw [hk_sub]; exact one_add_mul_one_sub_pow_le (k - 2) y (by simpa [← hk_sub] using hy_lo) hy_hi
  have hprod_upp : ∏ r : Fin k, x r ≤ (1 / (k : ℝ)) ^ k * (1 - y ^ 2) := by
    rw [← Finset.mul_prod_erase Finset.univ x (Finset.mem_univ r₀)]
    calc s * ∏ r ∈ t, x r ≤ s * ((1 - s) / ((k - 1 : ℕ) : ℝ)) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left hprod_t (hx r₀)
      _ = ((1 + ((k - 1 : ℕ) : ℝ) * y) / (k : ℝ)) * ((1 - y) / (k : ℝ)) ^ (k - 1) := by
          rw [h1s_eq, hs_eq]
      _ = (1 / (k : ℝ)) ^ k * ((1 + ((k - 1 : ℕ) : ℝ) * y) * (1 - y) ^ (k - 1)) := by
          rw [one_div_pow, div_pow, div_mul_div_comm, ← pow_succ', Nat.sub_add_cancel (by omega)]
          ring
      _ ≤ (1 / (k : ℝ)) ^ k * (1 - y ^ 2) := mul_le_mul_of_nonneg_left hpoly (by positivity)
  have h1m : 1 - η ^ 2 ≤ 1 - y ^ 2 := le_of_mul_le_mul_left (hprod.trans hprod_upp) (by positivity)
  have hy_abs : |y| ≤ η := abs_le_of_sq_le_sq (by linarith) hη
  have hs_sub : s - 1 / (k : ℝ) = (((k - 1 : ℕ) : ℝ) / (k : ℝ)) * y := by rw [hs_eq]; ring
  rw [show x r₀ - 1 / (k : ℝ) = s - 1 / (k : ℝ) from rfl, hs_sub, abs_mul,
    abs_of_nonneg (by positivity)]
  calc ((k - 1 : ℕ) : ℝ) / (k : ℝ) * |y| ≤ 1 * η := by
        refine mul_le_mul ?_ hy_abs (abs_nonneg y) zero_le_one
        rw [div_le_one hk_pos, hk_cast]; linarith
    _ = η := one_mul η

lemma one_add_pow_le {x : ℝ} (m : ℕ) (hx : 0 ≤ x) (hmx : (m : ℝ) * x ≤ 1 / 2) :
    (1 + x) ^ m ≤ 1 + 2 * (m : ℝ) * x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmx' : (m : ℝ) * x ≤ 1 / 2 :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hx) hmx
    have h1 := mul_le_mul_of_nonneg_right (ih hmx') (by linarith : 0 ≤ 1 + x)
    have hquad : 2 * (m : ℝ) * x ^ 2 ≤ x := by
      have : 2 * (m : ℝ) * x ^ 2 = (2 * ((m : ℝ) * x)) * x := by ring
      rw [this]; nlinarith
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [pow_succ, hcast]; linarith

lemma one_sub_mul_le_pow' {x : ℝ} (m : ℕ) (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - x)
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [pow_succ, hcast]; nlinarith [mul_nonneg (Nat.cast_nonneg m : 0 ≤ (m : ℝ)) (sq_nonneg x)]

lemma not_free_of_common_neighbors_sets
    {V : Type*} [Fintype V] [DecidableEq V] {k a : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : (complForbidden k a).Free G)
    (i : Fin k) (v : V) (T₀ : Finset V) (hvT₀ : v ∉ T₀) (hT₀_card : T₀.card = a)
    (hT₀_adj : ∀ u ∈ T₀, G.Adj v u) (Q : Fin k → Finset V)
    (hQ_disj : Pairwise fun r s ↦ Disjoint (Q r) (Q s))
    (hv_not_Q : ∀ j : Fin k, j ≠ i → v ∉ Q j)
    (hT₀_not_Q : ∀ j : Fin k, j ≠ i → Disjoint T₀ (Q j))
    (hstep_cand : ∀ j : Fin k, j ≠ i → ∀ S : Finset V, S.card ≤ (k - 1) * a →
      (∀ w ∈ S, ∃ r : Fin k, r ≠ i ∧ r ≠ j ∧ w ∈ Q r) →
      a ≤ ((Q j).filter fun w ↦ G.Adj v w ∧ (∀ u ∈ T₀, G.Adj u w) ∧
        (∀ u ∈ S, G.Adj u w)).card) :
    False := by
  classical
  have hbuild : ∀ J : Finset (Fin k), J ⊆ Finset.univ.erase i →
      ∃ T : Fin k → Finset V, (∀ j ∈ J, T j ⊆ Q j ∧ (T j).card = a) ∧
        (∀ j ∈ J, ∀ w ∈ T j, G.Adj v w ∧ ∀ u ∈ T₀, G.Adj u w) ∧
        (∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ → ∀ w₁ ∈ T j₁, ∀ w₂ ∈ T j₂, G.Adj w₁ w₂) := by
    intro J; induction J using Finset.induction with
    | empty => intro _; exact ⟨fun _ ↦ ∅, by simp, by simp, by simp⟩
    | @insert j₀ J hj₀_not ih =>
      intro hsub
      have hJ_sub : J ⊆ Finset.univ.erase i :=
        Finset.Subset.trans (Finset.subset_insert j₀ J) hsub
      obtain ⟨T, hT_mem, hT_v, hT_cross⟩ := ih hJ_sub
      have hj₀_ne : j₀ ≠ i := (Finset.mem_erase.mp (hsub (Finset.mem_insert_self _ _))).1
      let S : Finset V := J.biUnion T
      have hS_card : S.card ≤ (k - 1) * a := by
        calc S.card ≤ ∑ j ∈ J, (T j).card := Finset.card_biUnion_le
          _ = ∑ _j ∈ J, a := Finset.sum_congr rfl fun j hj ↦ (hT_mem j hj).2
          _ = J.card * a := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (k - 1) * a := Nat.mul_le_mul_right a ((Finset.card_le_card hJ_sub).trans_eq (by
                rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                  Fintype.card_fin]))
      have hS_inQ : ∀ w ∈ S, ∃ r : Fin k, r ≠ i ∧ r ≠ j₀ ∧ w ∈ Q r := fun w hw ↦ by
        rcases Finset.mem_biUnion.mp hw with ⟨r, hrJ, hwr⟩
        exact ⟨r, (Finset.mem_erase.mp (hJ_sub hrJ)).1, fun h ↦ hj₀_not (h ▸ hrJ),
          (hT_mem r hrJ).1 hwr⟩
      obtain ⟨Tj₀, hTj₀_sub, hTj₀_card⟩ :=
        Finset.exists_subset_card_eq (hstep_cand j₀ hj₀_ne S hS_card hS_inQ)
      let T' : Fin k → Finset V := fun j ↦ if j = j₀ then Tj₀ else T j
      refine ⟨T', fun j hj ↦ ?_, fun j hj w hw ↦ ?_, fun j₁ hj₁ j₂ hj₂ h12 w₁ hw₁ w₂ hw₂ ↦ ?_⟩
      · rcases Finset.mem_insert.mp hj with rfl | hjJ
        · simp only [T', ↓reduceIte]; exact ⟨hTj₀_sub.trans (Finset.filter_subset _ _), hTj₀_card⟩
        · have hj_ne : j ≠ j₀ := fun h ↦ hj₀_not (h ▸ hjJ)
          simp only [T', hj_ne, ↓reduceIte]; exact hT_mem j hjJ
      · rcases Finset.mem_insert.mp hj with rfl | hjJ
        · simp only [T', ↓reduceIte] at hw
          have hf := (Finset.mem_filter.mp (hTj₀_sub hw)).2; exact ⟨hf.1, hf.2.1⟩
        · have hj_ne : j ≠ j₀ := fun h ↦ hj₀_not (h ▸ hjJ)
          simp only [T', hj_ne, ↓reduceIte] at hw; exact hT_v j hjJ w hw
      · rcases Finset.mem_insert.mp hj₁ with rfl | h1J <;>
          rcases Finset.mem_insert.mp hj₂ with rfl | h2J
        · exact absurd rfl h12
        · have h2_ne : j₂ ≠ j₁ := h12.symm; simp only [T', ↓reduceIte, h2_ne] at hw₁ hw₂
          exact ((Finset.mem_filter.mp (hTj₀_sub hw₁)).2.2.2 w₂
            (Finset.mem_biUnion.mpr ⟨j₂, h2J, hw₂⟩)).symm
        · have h1_ne : j₁ ≠ j₂ := h12; simp only [T', ↓reduceIte, h1_ne] at hw₁ hw₂
          exact (Finset.mem_filter.mp (hTj₀_sub hw₂)).2.2.2 w₁
            (Finset.mem_biUnion.mpr ⟨j₁, h1J, hw₁⟩)
        · have h1_ne : j₁ ≠ j₀ := fun h ↦ hj₀_not (h ▸ h1J)
          have h2_ne : j₂ ≠ j₀ := fun h ↦ hj₀_not (h ▸ h2J)
          simp only [T', h1_ne, h2_ne, ↓reduceIte] at hw₁ hw₂
          exact hT_cross j₁ h1J j₂ h2J h12 w₁ hw₁ w₂ hw₂
  obtain ⟨T, hT_mem, hT_v, hT_cross⟩ := hbuild (Finset.univ.erase i) (Finset.Subset.refl _)
  let S : Fin k → Finset V := fun j ↦ if j = i then T₀ else T j
  refine not_free_completeMultipartiteGraph_one_const_of_sets v S ?_ ?_ ?_ ?_ ?_ hfree
  · intro j; by_cases hji : j = i
    · subst hji; simp [S, hvT₀]
    · simp only [S, hji, ↓reduceIte]; intro hv
      exact hv_not_Q j hji ((hT_mem j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)).1 hv)
  · intro j₁ j₂ h12; by_cases h1 : j₁ = i <;> by_cases h2 : j₂ = i
    · exact absurd (h1.trans h2.symm) h12
    · subst h1; simp only [S, ↓reduceIte, h12.symm]
      exact (hT₀_not_Q j₂ h2).mono_right
        (hT_mem j₂ (Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩)).1
    · subst h2; simp only [S, h1, ↓reduceIte]
      exact ((hT₀_not_Q j₁ h1).mono_right
        (hT_mem j₁ (Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩)).1).symm
    · simp only [S, h1, h2, ↓reduceIte]
      exact (hQ_disj h12).mono (hT_mem j₁ (Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩)).1
        (hT_mem j₂ (Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩)).1
  · intro j; by_cases hji : j = i
    · subst hji; simp [S, hT₀_card]
    · simp only [S, hji, ↓reduceIte]
      exact le_of_eq (hT_mem j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)).2.symm
  · intro j u hu; by_cases hji : j = i
    · subst hji; simp only [S, ↓reduceIte] at hu; exact hT₀_adj u hu
    · simp only [S, hji, ↓reduceIte] at hu
      exact (hT_v j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩) u hu).1
  · intro j₁ j₂ h12 u hu w hw; by_cases h1 : j₁ = i <;> by_cases h2 : j₂ = i
    · exact absurd (h1.trans h2.symm) h12
    · subst h1; simp only [S, ↓reduceIte, h12.symm] at hu hw
      exact (hT_v j₂ (Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩) w hw).2 u hu
    · subst h2; simp only [S, h1, ↓reduceIte] at hu hw
      exact ((hT_v j₁ (Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩) u hu).2 w hw).symm
    · simp only [S, h1, h2, ↓reduceIte] at hu hw
      exact hT_cross j₁ (Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩)
        j₂ (Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩) h12 u hu w hw

lemma nice_copy_exists_neighbor_in_Q {n k a b : ℕ}
    (hk : 2 ≤ k) (ha : 1 ≤ a) (hb : 2 * a - 2 < b) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Fin k → Finset (Fin n)) (hAc : ∀ r : Fin k, (A r).card = 2 * a - 1)
    (Q : Fin k → Finset (Fin n)) (hQ_disj : Pairwise fun r s ↦ Disjoint (Q r) (Q s))
    (hQ_sub_U' : ∀ r : Fin k, Disjoint (Q r) (Finset.univ.biUnion A))
    (hQ_deg : ∀ r : Fin k, ∀ u ∈ Q r,
      (Finset.univ.filter fun w ↦ w ∈ Q r ∧ G.Adj u w).card < a)
    (hQ_deg_A : ∀ r : Fin k, ∀ u ∈ Q r, Nat.card {w : Fin n // w ∈ A r ∧ G.Adj u w} < a)
    (i : Fin k) (v : Fin n) (hv : v ∉ Finset.univ.biUnion A)
    {K : (G.induce ((Finset.univ.biUnion A : Finset (Fin n)) : Set (Fin n))ᶜ).Subgraph}
    (hK : Nonempty (complTarget k b ≃g K.coe))
    (hvK : (⟨v, hv⟩ : ↥((Finset.univ.biUnion A : Finset (Fin n)) : Set (Fin n))ᶜ) ∈ K.verts)
    (hnice : IsNiceCopyOfSubOneFor b G A i (subgraphDeleteVert K ⟨v, hv⟩))
    (hK_inQ : ∀ u ∈ K.verts, u ≠ ⟨v, hv⟩ → u.1 ∈ Finset.univ.biUnion Q) :
    ∀ j : Fin k, j ≠ i → ∃ w ∈ K.verts, w ≠ ⟨v, hv⟩ ∧ w.1 ∈ Q j ∧ G.Adj v w.1 := by
  classical
  let U' := Finset.univ.biUnion A; let Q' := Finset.univ.biUnion Q
  let v' : ↥((U' : Set (Fin n))ᶜ) := ⟨v, hv⟩
  let toG' (x : ↥(Q' : Set (Fin n))) : ↥((U' : Set (Fin n))ᶜ) := ⟨x.1, fun hU ↦ by
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp x.2) with ⟨r, _, hr⟩
    exact Finset.disjoint_left.mp (hQ_sub_U' r) hr hU⟩
  let K₀ : (G.induce (Q' : Set (Fin n))).Subgraph :=
    { verts := {x : ↥(Q' : Set (Fin n)) | toG' x ∈ K.verts ∧ toG' x ≠ v'}
      Adj := fun x y ↦ toG' x ≠ v' ∧ toG' y ≠ v' ∧ K.Adj (toG' x) (toG' y)
      adj_sub := fun h ↦ K.adj_sub h.2.2
      edge_vert := fun h ↦ ⟨K.edge_vert h.2.2, h.1⟩
      symm := ⟨fun {_ _} h ↦ ⟨h.2.1, h.1, K.adj_symm h.2.2⟩⟩ }
  let eK₀ : (subgraphDeleteVert K v').coe ≃g K₀.coe :=
    ⟨⟨fun x ↦ ⟨⟨x.1.1, hK_inQ x.1
        ((mem_subgraphDeleteVert_verts (K := K) (v := v') (x := x.1)).mp x.2).1
        ((mem_subgraphDeleteVert_verts (K := K) (v := v') (x := x.1)).mp x.2).2⟩,
        (mem_subgraphDeleteVert_verts (K := K) (v := v') (x := x.1)).mp x.2⟩,
      fun y ↦ ⟨toG' y.1, (mem_subgraphDeleteVert_verts (K := K) (v := v') (x := toG' y.1)).mpr y.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun {a c} ↦ (subgraphDeleteVert_adj (K := K) (v := v') (x := a.1) (y := c.1)).symm⟩
  obtain ⟨ψ₀, hψ₀⟩ := (isNiceCopyOfSubOneFor_iff b G A i (subgraphDeleteVert K v')).mp hnice
  let ψ : complSmaller k b ≃g K₀.coe := ψ₀.trans eK₀
  let Q_in (r : Fin k) : Finset ↥(Q' : Set (Fin n)) := Finset.univ.filter fun x ↦ x.1 ∈ Q r
  have hQin_disj : Pairwise fun r s ↦ Disjoint (Q_in r) (Q_in s) := fun r s hrs ↦
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ Finset.disjoint_left.mp (hQ_disj hrs) h1 h2
  have hQin_cov : ∀ x : ↥(Q' : Set (Fin n)), ∃ r : Fin k, x ∈ Q_in r := fun x ↦ by
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp x.2) with ⟨r, _, hr⟩
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  have hQin_deg (r : Fin k) : ∀ x ∈ Q_in r,
      Nat.card {y : ↥(Q' : Set (Fin n)) // y ∈ Q_in r ∧ (G.induce (Q' : Set (Fin n))).Adj x y} <
        a := fun x hx ↦ by
    refine lt_of_le_of_lt ?_ (hQ_deg r x.1 (Finset.mem_filter.mp hx).2)
    rw [← Fintype.card_coe (Finset.univ.filter fun u ↦ u ∈ Q r ∧ G.Adj x.1 u),
      Fintype.card_eq_nat_card]
    exact Nat.card_le_card_of_injective (fun y ↦ ⟨y.1.1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp y.2.1).2, y.2.2⟩⟩)
      fun ⟨⟨y₁, _⟩, _⟩ ⟨⟨y₂, _⟩, _⟩ h ↦ by obtain rfl : y₁ = y₂ := congrArg Subtype.val h; rfl
  obtain ⟨i₀, ⟨_, hrest, hno_other⟩, _⟩ := completeMultipartite_sub_one_part_sizes hk hb
    (G.induce (Q' : Set (Fin n))) Q_in hQin_disj hQin_cov hQin_deg ⟨ψ⟩
  have hb1 : 1 ≤ b := by omega
  have hi₀_eq : i₀ = i := by
    by_contra hne
    let Si := Finset.univ.filter fun x : ↥(Q' : Set (Fin n)) ↦ x ∈ K₀.verts ∧ x ∈ Q_in i
    have hSi_card : Si.card = b := by
      have hc : Si.card = Nat.card {v : ↥(Q' : Set (Fin n)) // v ∈ K₀.verts ∧ v ∈ Q_in i} := by
        rw [← Fintype.card_coe Si, Fintype.card_eq_nat_card]
        exact Nat.card_congr
          ⟨fun z ↦ ⟨z.1, (Finset.mem_filter.mp z.2).2⟩,
           fun z ↦ ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      exact hc.trans (hrest i (Ne.symm hne))
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by rw [hSi_card]; exact hb1)
    have hx₀K := (Finset.mem_filter.mp hx₀).2.1
    have hsame : ∀ x (hx : x ∈ Si),
        (ψ.symm ⟨x, (Finset.mem_filter.mp hx).2.1⟩).1 = (ψ.symm ⟨x₀, hx₀K⟩).1 := fun x hx ↦ by
      by_contra hp
      have hadj : K₀.coe.Adj (ψ (ψ.symm ⟨x, (Finset.mem_filter.mp hx).2.1⟩))
          (ψ (ψ.symm ⟨x₀, hx₀K⟩)) :=
        ψ.map_rel_iff.mpr hp
      simp only [RelIso.apply_symm_apply] at hadj
      exact hno_other i (Ne.symm hne) x (Finset.mem_filter.mp hx).2.2 x₀
        (Finset.mem_filter.mp hx₀).2.2 hadj
    have hnz : (ψ.symm ⟨x₀, hx₀K⟩).1.val ≠ 0 := fun h0 ↦ by
      let g : Si → Fin (b - 1) := fun x ↦ Fin.cast (by rw [hsame x.1 x.2, h0]; simp)
        (ψ.symm ⟨x.1, (Finset.mem_filter.mp x.2).2.1⟩).2
      have hginj : Function.Injective g := fun x₁ x₂ hEq ↦ by
        have hp := (hsame x₁.1 x₁.2).trans (hsame x₂.1 x₂.2).symm
        have hv : (ψ.symm ⟨x₁.1, (Finset.mem_filter.mp x₁.2).2.1⟩).2.val =
            (ψ.symm ⟨x₂.1, (Finset.mem_filter.mp x₂.2).2.1⟩).2.val := congrArg Fin.val hEq
        have hphi : ψ.symm ⟨x₁.1, (Finset.mem_filter.mp x₁.2).2.1⟩ =
            ψ.symm ⟨x₂.1, (Finset.mem_filter.mp x₂.2).2.1⟩ := by
          refine Sigma.ext hp ?_
          have heq_t : (if (ψ.symm ⟨x₁.1, (Finset.mem_filter.mp x₁.2).2.1⟩).1.val = 0
              then b - 1 else b) =
              (if (ψ.symm ⟨x₂.1, (Finset.mem_filter.mp x₂.2).2.1⟩).1.val = 0
              then b - 1 else b) := congrArg (fun r : Fin k ↦ if r.val = 0 then b - 1 else b) hp
          exact Fin.heq_ext_iff heq_t |>.mpr hv
        exact Subtype.ext (congrArg (Subtype.val : K₀.verts → ↥(Q' : Set (Fin n)))
          (ψ.symm.injective hphi))
      have hle := Fintype.card_le_of_injective g hginj
      rw [Fintype.card_coe, Fintype.card_fin, hSi_card] at hle; omega
    have hadj_A : ∀ u ∈ A i, G.Adj x₀.1 u := fun u hu ↦ by
      have h1 := hψ₀ _ hnz (ψ.symm ⟨x₀, hx₀K⟩).2 u hu
      have h2 : (ψ₀ ⟨(ψ.symm ⟨x₀, hx₀K⟩).1, (ψ.symm ⟨x₀, hx₀K⟩).2⟩).1.1 = x₀.1 := by
        have := congrArg (fun z : K₀.verts ↦ z.1.1) (ψ.apply_symm_apply ⟨x₀, hx₀K⟩)
        exact this
      exact (h2 ▸ h1).symm
    have hcard_A : Nat.card {w : Fin n // w ∈ A i ∧ G.Adj x₀.1 w} = 2 * a - 1 := by
      rw [← hAc i, ← Fintype.card_coe (A i), Fintype.card_eq_nat_card]
      exact Nat.card_congr ⟨fun z ↦ ⟨z.1, z.2.1⟩, fun z ↦ ⟨z.1, z.2, hadj_A z.1 z.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hlt := hQ_deg_A i x₀.1 (Finset.mem_filter.mp (Finset.mem_filter.mp hx₀).2.2).2
    omega
  subst hi₀_eq
  intro j hj
  let Sj := Finset.univ.filter fun x : ↥(Q' : Set (Fin n)) ↦ x ∈ K₀.verts ∧ x ∈ Q_in j
  have hSj_card : Sj.card = b := by
    have hc : Sj.card = Nat.card {v : ↥(Q' : Set (Fin n)) // v ∈ K₀.verts ∧ v ∈ Q_in j} := by
      rw [← Fintype.card_coe Sj, Fintype.card_eq_nat_card]
      exact Nat.card_congr
        ⟨fun z ↦ ⟨z.1, (Finset.mem_filter.mp z.2).2⟩,
         fun z ↦ ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact hc.trans (hrest j hj)
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by rw [hSj_card]; exact hb1)
  refine ⟨toG' x₀, (Finset.mem_filter.mp hx₀).2.1.1, (Finset.mem_filter.mp hx₀).2.1.2,
    (Finset.mem_filter.mp (Finset.mem_filter.mp hx₀).2.2).2, ?_⟩
  let φ := hK.some
  let Tj : Finset ↥((U' : Set (Fin n))ᶜ) := Sj.image toG'
  have hTj_card : Tj.card = b := by
    dsimp only [Tj]
    rw [Finset.card_image_of_injective Sj
      (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥((U' : Set (Fin n))ᶜ) → Fin n) h)),
      hSj_card]
  have hTj_indep : ∀ u ∈ Tj, ∀ w ∈ Tj, u ∈ K.verts ∧ ¬ K.Adj u w := by
    intro u hu w hw
    rcases Finset.mem_image.mp hu with ⟨xu, hxu, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨xw, hxw, rfl⟩
    exact ⟨(Finset.mem_filter.mp hxu).2.1.1, fun hadj ↦ hno_other j hj xu
      (Finset.mem_filter.mp hxu).2.2 xw (Finset.mem_filter.mp hxw).2.2
      ⟨(Finset.mem_filter.mp hxu).2.1.2, (Finset.mem_filter.mp hxw).2.1.2, hadj⟩⟩
  have hv_not_Tj : v' ∉ Tj := fun h ↦ by
    rcases Finset.mem_image.mp h with ⟨x, hx, hEq⟩
    exact (Finset.mem_filter.mp hx).2.1.2 hEq
  have hK_adj : K.Adj v' (toG' x₀) := by
    by_contra hnad
    have hsame_p : (φ.symm ⟨v', hvK⟩).1 =
        (φ.symm ⟨toG' x₀, (Finset.mem_filter.mp hx₀).2.1.1⟩).1 := by
      by_contra hne_p
      exact hnad ((φ.symm.map_rel_iff (a := ⟨v', hvK⟩)
        (b := ⟨toG' x₀, (Finset.mem_filter.mp hx₀).2.1.1⟩)).mp hne_p)
    exact complTarget_not_same_part_of_card_b φ hTj_card hTj_indep hvK hv_not_Tj
      (Finset.mem_image_of_mem toG' hx₀) hsame_p
  exact K.adj_sub hK_adj

lemma compl_step_final_kPartite {n k a b : ℕ}
    (hk1 : 1 ≤ k) (ha : 1 ≤ a) (hb : 2 * a - 2 < b) (hk_b_le : k * b ≤ n)
    (G : SimpleGraph (Fin n))
    (hG_ext : IsExtremalGraph G (complTarget k b) (complForbidden k a))
    (hG_notT : ¬ turanGraph n k ⊑ G)
    (P' : Fin k → Finset (Fin n))
    (hP'_disj : Pairwise fun i j ↦ Disjoint (P' i) (P' j))
    (hP'_cov : ∀ v : Fin n, ∃ r : Fin k, v ∈ P' r)
    (hP'_deg : ∀ i : Fin k, ∀ v ∈ P' i,
      Nat.card {w : Fin n // w ∈ P' i ∧ G.Adj v w} < a) : False := by
  classical
  have hb1 : 1 ≤ b := by omega
  let partP' (v : Fin n) : Fin k := (hP'_cov v).choose
  have hpartP'_mem (v : Fin n) : v ∈ P' (partP' v) := (hP'_cov v).choose_spec
  let G'' : SimpleGraph (Fin n) :=
    { Adj := fun u v ↦ partP' u ≠ partP' v ∧ G.Adj u v
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun _ ⟨h1, _⟩ ↦ h1 rfl⟩ }
  have hG''_le : G'' ≤ G := fun _ _ h ↦ h.2
  have hG''_no : ∀ i : Fin k, ∀ u ∈ P' i, ∀ v ∈ P' i, ¬ G''.Adj u v := fun i u hu v hv h ↦ by
    have hpi (x : Fin n) (hx : x ∈ P' i) : partP' x = i := by
      by_contra hne; exact Finset.disjoint_left.mp (hP'_disj hne) (hpartP'_mem x) hx
    exact h.1 ((hpi u hu).trans (hpi v hv).symm)
  have hG_le_G'' : G.copyCount (complTarget k b) ≤ G''.copyCount (complTarget k b) := by
    rw [copyCount_eq_nat_card, copyCount_eq_nat_card]
    refine Nat.card_le_card_of_injective (fun ⟨K, hK⟩ ↦
      have hresp := (complTarget_respects_partition hb G P' hP'_disj hP'_cov hP'_deg hK.some).2.1
      ⟨{ verts := K.verts
         Adj := K.Adj
         adj_sub := fun {u v} huv ↦ ⟨fun hEq ↦ hresp (partP' u) u (hpartP'_mem u) v
           (hEq ▸ hpartP'_mem v) huv, K.adj_sub huv⟩
         edge_vert := K.edge_vert
         symm := K.symm }, hK⟩) fun ⟨K₁, _⟩ ⟨K₂, _⟩ hEq ↦
      Subtype.ext (Subgraph.ext (congrArg (fun x ↦ x.1.verts) hEq)
        (congrArg (fun x ↦ x.1.Adj) hEq))
  have hG''_le_G : G''.copyCount (complTarget k b) ≤ G.copyCount (complTarget k b) := by
    rw [copyCount_eq_nat_card, copyCount_eq_nat_card]
    refine Nat.card_le_card_of_injective (fun ⟨K, hK⟩ ↦
      ⟨{ verts := K.verts
         Adj := K.Adj
         adj_sub := fun huv ↦ hG''_le (K.adj_sub huv)
         edge_vert := K.edge_vert
         symm := K.symm },
       hK.map fun φ ↦ φ.trans ⟨Equiv.refl _, Iff.rfl⟩⟩) fun ⟨K₁, _⟩ ⟨K₂, _⟩ hEq ↦
      Subtype.ext (Subgraph.ext (congrArg (fun x ↦ x.1.verts) hEq)
        (congrArg (fun x ↦ x.1.Adj) hEq))
  have hG''_cf : G''.CliqueFree (k + 1) :=
    SimpleGraph.Colorable.cliqueFree
      ⟨Coloring.mk partP' fun h ↦ h.1⟩ (by omega)
  have hG''_le_T : G''.copyCount (complTarget k b) ≤
      (turanGraph n k).copyCount (complTarget k b) := by
    have h := copyCount_completeMultipartiteGraph_le_turanGraph G'' hk1 hG''_cf (fun _ ↦ b)
      (fun _ ↦ hb1) (fun _ _ ↦ by omega)
    rwa [Fintype.card_fin] at h
  have hT_le_G : (turanGraph n k).copyCount (complTarget k b) ≤ G.copyCount (complTarget k b) :=
    copyCount_le_generalizedExtremalNumber (Fintype.card_fin n)
      (free_completeMultipartiteGraph_one_const_turanGraph n k a hk1 ha) |>.trans
      (by simpa [Fintype.card_fin] using hG_ext.copyCount_eq.symm.le)
  have hG''_eq_T : G''.copyCount (complTarget k b) =
      (turanGraph n k).copyCount (complTarget k b) := by omega
  have hT_in_G'' := turanGraph_isContained_of_kPartite_copyCount_eq hk1 hb1 hk_b_le P'
    hP'_disj hP'_cov hG''_no hG''_eq_T
  exact hG_notT (hT_in_G''.trans ⟨⟨id, fun h ↦ hG''_le h⟩, Function.injective_id⟩)


end Papers.arxiv_2012_12646
