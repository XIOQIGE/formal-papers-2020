module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, "On Tur\'an-good graphs",
   arXiv:2012.12646, https://arxiv.org/abs/2012.12646. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12646.ProgressiveInduction
public import Papers.arxiv_2012_12646.MultipartiteAux

import PaperLib.Combinatorics.ExtremalGraphTheory.CompleteMultipartiteTuran
import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
import PaperLib.Combinatorics.ExtremalGraphTheory.GraphRemovalTuran
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced Complete Multipartite Completion Base (`arXiv:2012.12646`, Section 3)

First wave of ingredients for `Theorem \ref{compl}` in Section 3 of Dániel Gerbner,
"On Turán-good graphs" (`arXiv:2012.12646`), on `Mathlib`/`PaperLib` `SimpleGraph` carriers
using standard Lean axioms: `copyCountIntersecting_turanGraph_last_eq_min`,
`exists_pos_mul_pow_le_copyCountIntersecting_turanGraph_last`, `compl_claim_turi`
(`Claim \ref{turi}` + `L370`), `IsNiceCopyOfSubOne` / `compl_copyCount_sub_one_le` /
`compl_claim_nice` (`Claim \ref{clam}`), and `replaceablePart` / `compl_claim_all_but_littleO_adj`
(`L409`, `Claim L411-417`).
-/

public section

namespace Papers.arxiv_2012_12646

open Filter Finset SimpleGraph

private abbrev complTarget (k b : ℕ) := completeMultipartiteGraph (fun _ : Fin k ↦ Fin b)
private abbrev complForbidden (k a : ℕ) :=
  completeMultipartiteGraph (fun i : Fin (k + 1) ↦ Fin (if i = 0 then 1 else a))
private abbrev complSmaller (k b : ℕ) :=
  completeMultipartiteGraph (fun i : Fin k ↦ Fin (if i.val = 0 then b - 1 else b))

/-! ### 1. Combinatorial, Subgraph-Deletion, and Asymptotic Helpers -/

private lemma natCard_split {α : Type*} [Finite α] (p : α → Prop) :
    Nat.card α = Nat.card {x // p x} + Nat.card {x // ¬ p x} := by
  classical exact (Nat.card_congr (Equiv.sumCompl p).symm).trans Nat.card_sum

private lemma relIso_nonAdj_natCard {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (x : V) :
    Nat.card {w : W // ¬ H.Adj (φ x) w} = Nat.card {z : V // ¬ G.Adj x z} :=
  Nat.card_congr ⟨fun ⟨w, hw⟩ ↦ ⟨φ.symm w, fun h ↦ hw (by simpa using φ.map_rel_iff.mpr h)⟩,
    fun ⟨z, hz⟩ ↦ ⟨φ z, fun h ↦ hz (φ.map_rel_iff.mp h)⟩,
    fun _ ↦ Subtype.ext (φ.apply_symm_apply _), fun _ ↦ Subtype.ext (φ.symm_apply_apply _)⟩

private lemma free_induce {W V : Type*} {F : SimpleGraph W} {G : SimpleGraph V}
    (hG : F.Free G) (S : Set V) : F.Free (G.induce S) :=
  fun ⟨f⟩ ↦ hG ⟨(Embedding.induce S).toCopy.comp f⟩

private lemma card_compl_finset {n : ℕ} (S : Finset (Fin n)) :
    Fintype.card ↥((S : Set (Fin n))ᶜ) = n - S.card := by
  rw [show Fintype.card ↥((S : Set (Fin n))ᶜ) = Fintype.card {x : Fin n // x ∉ S} from rfl,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

private lemma card_biUnion_const {V : Type*} [DecidableEq V] {k c : ℕ} {A : Fin k → Finset V}
    (hAd : Pairwise fun i j ↦ Disjoint (A i) (A j)) (hAc : ∀ i, (A i).card = c) :
    (Finset.univ.biUnion A).card = k * c := by
  rw [Finset.card_biUnion fun i _ j _ hij ↦ hAd hij]; simp [hAc]

private lemma card_complSmaller_eq {k b : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) :
    Fintype.card (Σ i : Fin k, Fin (if i.val = 0 then b - 1 else b)) = k * b - 1 := by
  rw [Fintype.card_sigma]; simp_rw [Fintype.card_fin]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hk⟩ : Fin k)),
    Finset.sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun hv ↦
      absurd (Fin.ext hv) (Finset.mem_erase.mp hi).1]
  have : k * b = b + (k - 1) * b := by rw [← one_add_mul, Nat.add_sub_cancel' hk]
  simp [Finset.card_erase_of_mem]; omega

private lemma sub_pow_le_descFactorial (m r : ℕ) : (m - r) ^ r ≤ m.descFactorial r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.descFactorial_succ, mul_comm (m - r)]
    rcases lt_or_ge m (r + 1) with h | h
    · simp [Nat.sub_eq_zero_of_le h.le]
    · exact Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) _).trans ih) (by omega)

private lemma eventually_mul_pow_pred_le (C : ℕ) {c : ℝ} (hc : 0 < c) {e : ℕ} (he : 2 ≤ e) :
    ∀ᶠ n : ℕ in atTop, (C : ℝ) * (n : ℝ) ^ (e - 2) ≤ c * (n : ℝ) ^ (e - 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((C : ℝ) / c)
  refine eventually_atTop.mpr ⟨max 1 N, fun n hn ↦ ?_⟩
  have hC : (C : ℝ) ≤ c * (n : ℝ) :=
    ((div_lt_iff₀' hc).mp (hN.trans_le (by exact_mod_cast le_trans (le_max_right _ _) hn))).le
  rw [show e - 1 = (e - 2) + 1 by omega, pow_succ]
  nlinarith [pow_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)) (e - 2)]

private lemma card_complTarget_pair_in_finset_le {V : Type*} [Fintype V]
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
    have hv (K : G.Subgraph) (φ : complTarget k b ≃g K.coe) (v) :
        v ∈ K.verts ↔ ∃ z, (φ z).1 = v :=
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

private noncomputable def turanLastSetIso (n k : ℕ) (hn : 1 ≤ n) :
    let u₀ : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
    (turanGraph n k).induce (({u₀} : Finset (Fin n)) : Set (Fin n))ᶜ ≃g turanGraph (n - 1) k :=
  RelIso.trans ⟨⟨fun x ↦ ⟨x.1, fun h ↦ x.2 (Finset.mem_coe.mpr (Finset.mem_singleton.mpr h))⟩,
    fun x ↦ ⟨x.1, fun h ↦ x.2 (Finset.mem_singleton.mp (Finset.mem_coe.mp h))⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩ (turanGraphInduceLastIso n k hn)

private noncomputable def induceSubgraphCompl {V : Type*} {G : SimpleGraph V} {S : Set V}
    (K : G.Subgraph) : (G.induce Sᶜ).Subgraph where
  verts := {x : ↥Sᶜ | x.1 ∈ K.verts}; Adj x y := K.Adj x.1 y.1
  adj_sub h := K.adj_sub h; edge_vert h := K.edge_vert h; symm := ⟨fun {_ _} h ↦ K.adj_symm h⟩

private lemma induceSubgraphCompl_eq {V : Type*} {G : SimpleGraph V} {S : Set V}
    {K₁ K₂ : G.Subgraph} (h₁ : K₁.verts ⊆ Sᶜ) (h₂ : K₂.verts ⊆ Sᶜ)
    (hEq : induceSubgraphCompl (S := S) K₁ = induceSubgraphCompl (S := S) K₂) : K₁ = K₂ := by
  refine Subgraph.ext (Set.ext fun x ↦ ?_) (funext₂ fun x y ↦ propext ?_)
  · by_cases hx : x ∈ S
    · exact iff_of_false (fun h ↦ h₁ h hx) (fun h ↦ h₂ h hx)
    · exact Set.ext_iff.mp (congrArg Subgraph.verts hEq) ⟨x, hx⟩
  · by_cases hx : x ∈ S
    · exact iff_of_false (fun h ↦ h₁ (K₁.edge_vert h) hx) (fun h ↦ h₂ (K₂.edge_vert h) hx)
    · by_cases hy : y ∈ S
      · exact iff_of_false (fun h ↦ h₁ (K₁.edge_vert h.symm) hy)
          (fun h ↦ h₂ (K₂.edge_vert h.symm) hy)
      · exact eq_iff_iff.mp (congrFun₂ (congrArg Subgraph.Adj hEq) ⟨x, hx⟩ ⟨y, hy⟩)

/-- Deleting a single vertex `v` from a subgraph `K`. -/
def subgraphDeleteVert {V : Type*} {G : SimpleGraph V} (K : G.Subgraph) (v : V) : G.Subgraph where
  verts := K.verts \ {v}; Adj x y := x ≠ v ∧ y ≠ v ∧ K.Adj x y
  adj_sub h := K.adj_sub h.2.2; edge_vert h := ⟨K.edge_vert h.2.2, h.1⟩
  symm := ⟨fun {_ _} h ↦ ⟨h.2.1, h.1, K.adj_symm h.2.2⟩⟩

@[simp] theorem mem_subgraphDeleteVert_verts {V : Type*} {G : SimpleGraph V}
    (K : G.Subgraph) (v x : V) :
    x ∈ (subgraphDeleteVert K v).verts ↔ x ∈ K.verts ∧ x ≠ v := Iff.rfl

@[simp] theorem subgraphDeleteVert_adj {V : Type*} {G : SimpleGraph V}
    (K : G.Subgraph) (v x y : V) :
    (subgraphDeleteVert K v).Adj x y ↔ x ≠ v ∧ y ≠ v ∧ K.Adj x y := Iff.rfl

private lemma complSmaller_nonNeighbor_natCard {k b : ℕ}
    (z : Σ i : Fin k, Fin (if i.val = 0 then b - 1 else b)) :
    Nat.card {w : Σ i : Fin k, Fin (if i.val = 0 then b - 1 else b) //
      ¬ (complSmaller k b).Adj z w} = if z.1.val = 0 then b - 1 else b := by
  let e : {w // ¬ (complSmaller k b).Adj z w} ≃ Fin (if z.1.val = 0 then b - 1 else b) :=
    ⟨fun ⟨⟨i, y⟩, h⟩ ↦ Fin.cast (by have hi : i = z.1 := (not_not.mp h).symm; subst hi; rfl) y,
     fun y ↦ ⟨⟨z.1, y⟩, fun h ↦ h rfl⟩,
     fun ⟨⟨i, y⟩, h⟩ ↦ by have hi : i = z.1 := (not_not.mp h).symm; subst hi; rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma complSmaller_forall_nonzero_iff {V : Type*} {k b : ℕ} {K₀ : SimpleGraph V}
    (φ ψ : complSmaller k b ≃g K₀) (P : V → Prop) :
    (∀ i : Fin k, i.val ≠ 0 → ∀ y, P (φ ⟨i, y⟩)) ↔
      (∀ i : Fin k, i.val ≠ 0 → ∀ y, P (ψ ⟨i, y⟩)) := by
  have one (α β : complSmaller k b ≃g K₀) (h : ∀ i : Fin k, i.val ≠ 0 → ∀ y, P (α ⟨i, y⟩))
      (i : Fin k) (hi : i.val ≠ 0) (y) : P (β ⟨i, y⟩) := by
    let σ := α.symm.comp β; let z : Σ j : Fin k, Fin (if j.val = 0 then b - 1 else b) := ⟨i, y⟩
    have h0 : (σ z).1.val ≠ 0 := by
      by_cases hb0 : b ≤ 1
      · intro h0; have := (σ z).2.isLt
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb0 with rfl | rfl <;> simp [h0] at this
      · have hc := (relIso_nonAdj_natCard σ z).symm
        rw [complSmaller_nonNeighbor_natCard, complSmaller_nonNeighbor_natCard,
          ite_eq_right_iff.mpr fun h ↦ absurd h hi] at hc
        intro h1; rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h] at hc; omega
    simpa [σ] using h (σ z).1 h0 (σ z).2
  exact ⟨one φ ψ, one ψ φ⟩

private noncomputable def subgraphDeleteVertIsoOfIso {V : Type*} {G : SimpleGraph V}
    {k b : ℕ} (hk : 1 ≤ k) {K : G.Subgraph} {v : V} (hv : v ∈ K.verts)
    (φ : complTarget k b ≃g K.coe) : complSmaller k b ≃g (subgraphDeleteVert K v).coe :=
  let w := φ.symm ⟨v, hv⟩
  have hne (x : ↥({w}ᶜ : Set _)) : (φ x.1).1 ≠ v := fun h ↦
    x.2 (Set.mem_singleton_iff.mpr (φ.eq_symm_apply.mpr (Subtype.ext h)))
  (complTargetInduceComplSingletonIso hk w).symm.trans
    ⟨⟨fun x ↦ ⟨(φ x.1).1, (φ x.1).2, fun h ↦ hne x (Set.mem_singleton_iff.mp h)⟩,
      fun y ↦ ⟨φ.symm ⟨y.1, y.2.1⟩, fun h ↦ y.2.2 (by
        simpa [w] using congrArg (fun z ↦ (φ z).1) (Set.mem_singleton_iff.mp h))⟩,
      fun x ↦ Subtype.ext (φ.symm_apply_apply x.1), fun _ ↦ Subtype.ext (by simp)⟩,
     fun {a c} ↦ by
       change ((φ a.1).1 ≠ v ∧ (φ c.1).1 ≠ v ∧ K.Adj (φ a.1).1 (φ c.1).1) ↔
         (complTarget k b).Adj a.1 c.1
       simp only [hne a, hne c, ne_eq, not_false_eq_true, true_and]; exact φ.map_rel_iff⟩

private lemma subgraphDeleteVertIsoOfIso_adj_iff {V : Type*} {G : SimpleGraph V}
    {k b : ℕ} (hb : 1 ≤ b) {K : G.Subgraph} {v : V} (hv : v ∈ K.verts)
    (φ : complTarget k b ≃g K.coe) (ψ : complSmaller k b ≃g (subgraphDeleteVert K v).coe)
    (y : (subgraphDeleteVert K v).verts) : K.Adj v y.1 ↔ (ψ.symm y).1.val ≠ 0 := by
  let w := φ.symm ⟨v, hv⟩; let u := φ.symm ⟨y.1, y.2.1⟩
  have hK_adj : K.Adj v y.1 ↔ u.1 ≠ w.1 := by
    change K.coe.Adj ⟨v, hv⟩ ⟨y.1, y.2.1⟩ ↔ _; rw [← φ.symm.map_rel_iff]; exact ne_comm
  rw [hK_adj]
  by_cases hb1 : b = 1
  · subst hb1; refine iff_of_true (fun h ↦ y.2.2 ?_) fun h ↦ by
      have := (ψ.symm y).2.isLt; simp [h] at this
    simpa [u, w] using congrArg (fun x ↦ (φ x).1) (Sigma.ext h (heq_of_eq (Subsingleton.elim _ _)))
  · have hcard := (relIso_nonAdj_natCard ψ.symm y).symm
    rw [complSmaller_nonNeighbor_natCard] at hcard
    have hnon (z : (subgraphDeleteVert K v).verts) :
        ¬ (subgraphDeleteVert K v).coe.Adj y z ↔ (φ.symm ⟨z.1, z.2.1⟩).1 = u.1 := by
      rw [show (subgraphDeleteVert K v).coe.Adj y z ↔ K.coe.Adj ⟨y.1, y.2.1⟩ ⟨z.1, z.2.1⟩ from
        ⟨fun h ↦ h.2.2, fun h ↦ ⟨y.2.2, z.2.2, h⟩⟩, ← φ.symm.map_rel_iff]
      change ¬ u.1 ≠ _ ↔ _; rw [not_not, eq_comm]
    let S := Finset.univ.filter fun q : Fin b ↦ (⟨u.1, q⟩ : Σ _ : Fin k, Fin b) ≠ w
    let e : {z // ¬ (subgraphDeleteVert K v).coe.Adj y z} ≃ S :=
      ⟨fun ⟨z, hz⟩ ↦ ⟨(φ.symm ⟨z.1, z.2.1⟩).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦
        z.2.2 (by
          have h1 : ⟨u.1, (φ.symm ⟨z.1, z.2.1⟩).2⟩ = φ.symm ⟨z.1, z.2.1⟩ :=
            Sigma.ext ((hnon z).mp hz).symm .rfl
          simpa [w] using congrArg (fun a ↦ (φ a).1) (h1.symm.trans h))⟩⟩,
       fun q ↦ ⟨⟨(φ ⟨u.1, q.1⟩).1, (φ ⟨u.1, q.1⟩).2, fun h ↦
          (Finset.mem_filter.mp q.2).2 (φ.eq_symm_apply.mpr (Subtype.ext h))⟩,
          (hnon _).mpr (by simp [u])⟩,
       fun ⟨z, hz⟩ ↦ Subtype.ext (Subtype.ext (by
        have h1 : ⟨u.1, (φ.symm ⟨z.1, z.2.1⟩).2⟩ = φ.symm ⟨z.1, z.2.1⟩ :=
          Sigma.ext ((hnon z).mp hz).symm .rfl
        simpa using congrArg (fun a ↦ (φ a).1) h1)),
       fun _ ↦ Subtype.ext (by simp)⟩
    have hS : S.card = if u.1 = w.1 then b - 1 else b := by
      by_cases huw : u.1 = w.1 <;> simp only [huw, ↓reduceIte]
      · rw [show S = Finset.univ.erase w.2 by ext q; simp [S, huw, Sigma.ext_iff],
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      · rw [show S = Finset.univ by ext q; simp [S, huw, Sigma.ext_iff],
          Finset.card_univ, Fintype.card_fin]
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hS] at hcard
    by_cases h0 : (ψ.symm y).1.val = 0 <;> by_cases huw : u.1 = w.1 <;>
      simp only [h0, huw, ↓reduceIte] at hcard
    all_goals first
      | exact iff_of_false (not_not.mpr huw) (not_not.mpr h0)
      | omega

private lemma eq_of_subgraphDeleteVert_eq {V : Type*} {G : SimpleGraph V}
    {k b : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) {K₁ K₂ : G.Subgraph} {v : V}
    (hv₁ : v ∈ K₁.verts) (hv₂ : v ∈ K₂.verts)
    (φ₁ : complTarget k b ≃g K₁.coe) (φ₂ : complTarget k b ≃g K₂.coe)
    (hdel : subgraphDeleteVert K₁ v = subgraphDeleteVert K₂ v) : K₁ = K₂ := by
  have hAdj (x y) : (subgraphDeleteVert K₁ v).Adj x y ↔ (subgraphDeleteVert K₂ v).Adj x y := by
    rw [hdel]
  have hverts : K₁.verts = K₂.verts := Set.ext fun x ↦ by
    by_cases hxv : x = v
    · subst x; exact iff_of_true hv₁ hv₂
    · simpa [mem_subgraphDeleteVert_verts, hxv] using
        Set.ext_iff.mp (congrArg Subgraph.verts hdel) x
  have hrow (y) (hyv : y ≠ v) : K₁.Adj v y ↔ K₂.Adj v y := by
    by_cases hy₁ : y ∈ (subgraphDeleteVert K₁ v).verts
    · let ψ₁ := subgraphDeleteVertIsoOfIso hk hv₁ φ₁
      let eDel : (subgraphDeleteVert K₁ v).coe ≃g (subgraphDeleteVert K₂ v).coe :=
        ⟨⟨fun z ↦ ⟨z.1, hdel ▸ z.2⟩, fun z ↦ ⟨z.1, hdel.symm ▸ z.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
          fun {a c} ↦ (hAdj a.1 c.1).symm⟩
      rw [subgraphDeleteVertIsoOfIso_adj_iff hb hv₁ φ₁ ψ₁ ⟨y, hy₁⟩,
        subgraphDeleteVertIsoOfIso_adj_iff hb hv₂ φ₂ (ψ₁.trans eDel) ⟨y, hdel ▸ hy₁⟩]; rfl
    · exact iff_of_false (fun h ↦ hy₁ ⟨K₁.edge_vert h.symm, hyv⟩)
        (fun h ↦ (hdel ▸ hy₁) ⟨K₂.edge_vert h.symm, hyv⟩)
  refine Subgraph.ext hverts (funext₂ fun x y ↦ propext ?_)
  by_cases hxv : x = v <;> by_cases hyv : y = v
  · subst x y; exact iff_of_false (K₁.loopless.irrefl v) (K₂.loopless.irrefl v)
  · subst x; exact hrow y hyv
  · subst y; rw [K₁.adj_comm, K₂.adj_comm]; exact hrow x hxv
  · simpa [subgraphDeleteVert_adj, hxv, hyv] using hAdj x y

private lemma not_free_complSmaller_of_set {V : Type*}
    {k a b : ℕ} (hk : 2 ≤ k) (hab : a ≤ b) {G : SimpleGraph V}
    (hfree : (complForbidden k a).Free G)
    {U : Set V} {K₀ : (G.induce Uᶜ).Subgraph} (φ : complSmaller k b ≃g K₀.coe)
    (v : V) (T : Finset V) (hvT : v ∉ T) (hTa : a ≤ T.card) (hTv : ∀ u ∈ T, G.Adj v u)
    (hnot : ∀ r : Fin k, r.val ≠ 0 → ∀ y, (φ ⟨r, y⟩).1.1 ≠ v ∧ (φ ⟨r, y⟩).1.1 ∉ T)
    (hTv_adj : ∀ r : Fin k, r.val ≠ 0 → ∀ y, G.Adj v (φ ⟨r, y⟩).1.1)
    (hT_adj : ∀ u ∈ T, ∀ r : Fin k, r.val ≠ 0 → ∀ y, G.Adj u (φ ⟨r, y⟩).1.1) : False := by
  classical
  let z0 : Fin k := ⟨0, by omega⟩
  let S : Fin k → Finset V := fun r ↦ if r = z0 then T else
    Finset.univ.image fun y : Fin (if r.val = 0 then b - 1 else b) ↦ (φ ⟨r, y⟩).1.1
  have hne0 {r : Fin k} (hr : r ≠ z0) : r.val ≠ 0 := fun h ↦ hr (Fin.ext h)
  refine not_free_completeMultipartiteGraph_one_const_of_sets v S ?_ ?_ ?_ ?_ ?_ hfree
  · intro r h; dsimp only [S] at h; by_cases hr : r = z0
    · simp only [hr, ↓reduceIte] at h; exact hvT h
    · simp only [hr, ↓reduceIte] at h; rcases Finset.mem_image.mp h with ⟨y, _, rfl⟩
      exact (hnot r (hne0 hr) y).1 rfl
  · intro r₁ r₂ hne; refine Finset.disjoint_left.mpr fun u h1 h2 ↦ ?_
    dsimp only [S] at h1 h2; by_cases hr1 : r₁ = z0 <;> by_cases hr2 : r₂ = z0
    · exact hne (hr1.trans hr2.symm)
    · simp only [hr1, hr2, ↓reduceIte] at h1 h2
      rcases Finset.mem_image.mp h2 with ⟨y, _, rfl⟩; exact (hnot r₂ (hne0 hr2) y).2 h1
    · simp only [hr1, hr2, ↓reduceIte] at h1 h2
      rcases Finset.mem_image.mp h1 with ⟨y, _, rfl⟩; exact (hnot r₁ (hne0 hr1) y).2 h2
    · simp only [hr1, hr2, ↓reduceIte] at h1 h2
      rcases Finset.mem_image.mp h1 with ⟨y₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨y₂, _, hEq⟩
      exact hne (Sigma.ext_iff.mp (φ.injective (Subtype.ext (Subtype.ext hEq)))).1.symm
  · intro r; dsimp only [S]; by_cases hr : r = z0
    · simp only [hr, ↓reduceIte]; exact hTa
    · simp only [hr, ↓reduceIte]
      rw [Finset.card_image_of_injective _ fun _ _ hEq ↦
        eq_of_heq (Sigma.ext_iff.mp (φ.injective (Subtype.ext (Subtype.ext hEq)))).2,
        Finset.card_univ, Fintype.card_fin, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (hne0 hr)]
      exact hab
  · intro r u hu; dsimp only [S] at hu; by_cases hr : r = z0
    · simp only [hr, ↓reduceIte] at hu; exact hTv u hu
    · simp only [hr, ↓reduceIte] at hu
      rcases Finset.mem_image.mp hu with ⟨y, _, rfl⟩; exact hTv_adj r (hne0 hr) y
  · intro r₁ r₂ hne u hu w hw; dsimp only [S] at hu hw
    by_cases hr1 : r₁ = z0 <;> by_cases hr2 : r₂ = z0
    · exact absurd (hr1.trans hr2.symm) hne
    · simp only [hr1, hr2, ↓reduceIte] at hu hw
      rcases Finset.mem_image.mp hw with ⟨y, _, rfl⟩; exact hT_adj u hu r₂ (hne0 hr2) y
    · simp only [hr1, hr2, ↓reduceIte] at hu hw
      rcases Finset.mem_image.mp hu with ⟨y, _, rfl⟩; exact (hT_adj w hw r₁ (hne0 hr1) y).symm
    · simp only [hr1, hr2, ↓reduceIte] at hu hw
      rcases Finset.mem_image.mp hu with ⟨y₁, _, rfl⟩
      rcases Finset.mem_image.mp hw with ⟨y₂, _, rfl⟩
      exact K₀.adj_sub (φ.map_rel_iff.mpr hne)

/-! ### 2. Turán Intersecting Lower Bounds and `Claim \ref{turi}` -/

/-- `⟨n - 1, _⟩` minimizes `copyCountIntersecting (K_{b,...,b}) (turanGraph n k) {u}` over
all vertices `u : Fin n`. -/
theorem copyCountIntersecting_turanGraph_last_eq_min
    {n k b : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hb : 1 ≤ b) (u : Fin n) :
    copyCountIntersecting (completeMultipartiteGraph (fun _ : Fin k ↦ Fin b))
        (turanGraph n k) {⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩} ≤
      copyCountIntersecting (completeMultipartiteGraph (fun _ : Fin k ↦ Fin b))
        (turanGraph n k) {u} := by
  classical
  let H := complTarget k b; let T := turanGraph n k
  let u₀ : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  have := copyCount_eq_copyCountIntersecting_add_induce H T {u₀}
  have := copyCount_eq_copyCountIntersecting_add_induce H T {u}
  have hlast : (T.induce (({u₀} : Finset (Fin n)) : Set (Fin n))ᶜ).copyCount H =
      (turanGraph (n - 1) k).copyCount H := copyCount_iso_congr (turanLastSetIso n k hn) .refl
  have hcf : (T.induce (({u} : Finset (Fin n)) : Set (Fin n))ᶜ).CliqueFree (k + 1) :=
    SimpleGraph.Colorable.cliqueFree
      ⟨Coloring.mk (fun v ↦ ⟨v.1.val % k, Nat.mod_lt _ hk⟩) fun h e ↦ h (congrArg Fin.val e)⟩
      (by omega)
  have hle := copyCount_completeMultipartiteGraph_le_turanGraph
    (T.induce (({u} : Finset (Fin n)) : Set (Fin n))ᶜ) hk hcf (fun _ ↦ b) (fun _ ↦ hb)
    (fun _ _ ↦ by omega)
  rw [card_compl_finset, Finset.card_singleton] at hle
  change copyCountIntersecting H T {u₀} ≤ copyCountIntersecting H T {u}
  change (T.induce (({u} : Finset (Fin n)) : Set (Fin n))ᶜ).copyCount H ≤
    (turanGraph (n - 1) k).copyCount H at hle; omega

/-- Lower bound `Ω(n^{kb - 1})` on the minimum single-vertex intersecting copy count of
`K_{b,...,b}` in `T_k(n)`. -/
theorem exists_pos_mul_pow_le_copyCountIntersecting_turanGraph_last
    {k b : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 1 ≤ n,
      c * (n : ℝ) ^ (k * b - 1) ≤
        (copyCountIntersecting (completeMultipartiteGraph (fun _ : Fin k ↦ Fin b))
          (turanGraph n k) {⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩} : ℝ) := by
  classical
  let denom : ℝ := ((Nat.factorial (b - 1) * (Nat.factorial b) ^ (k - 1) : ℕ) : ℝ)
  have hdenom_pos : 0 < denom := by dsimp only [denom]; positivity
  let c : ℝ := (1 / (2 * (k : ℝ))) ^ (k * b - 1) / denom
  refine ⟨c, by dsimp only [c]; positivity,
    eventually_atTop.mpr ⟨max 1 (2 * k * (b + 2)), fun n hn_ge hn ↦ ?_⟩⟩
  let u₀ : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  let P (z : Fin n) : Fin k := ⟨z.val % k, Nat.mod_lt _ hk⟩
  let i₀ := P u₀; let M := n / k - 1
  have hdiv1 : 1 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr
    (by have := le_trans (le_max_right _ _) hn_ge; nlinarith)
  let C (r : Fin k) : Finset (Fin n) := (Finset.univ.erase u₀).filter fun z ↦ P z = r
  have hC_card (r : Fin k) : M ≤ (C r).card := by
    have hvtx (t : Fin M) : t.val * k + r.val < n - 1 := by
      have h1 : t.val * k + r.val < M * k := by
        have ht := Nat.mul_le_mul_right k (Nat.succ_le_of_lt t.isLt)
        rw [Nat.add_one_mul] at ht; have hr := r.isLt; omega
      have h2 : M * k + k ≤ n := by
        dsimp [M]; rw [← Nat.add_one_mul, Nat.sub_add_cancel hdiv1]; exact Nat.div_mul_le_self n k
      rcases Nat.eq_or_lt_of_le hk with hk_eq | hk_gt
      · subst hk_eq
        have ht_lt : t.val < M := t.isLt
        have hM_eq : M = n - 1 := by simp [M]
        have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
        rw [mul_one, hr0, add_zero, ← hM_eq]; exact ht_lt
      · have hmk_lt : M * k + 1 < M * k + k := Nat.add_lt_add_left hk_gt (M * k)
        have hlt_n : M * k + 1 < n := lt_of_lt_of_le hmk_lt h2
        have hlt_sub : M * k < n - 1 := Nat.lt_sub_of_add_lt hlt_n
        exact lt_trans h1 hlt_sub
    let g : Fin M → Fin n := fun t ↦ ⟨t.val * k + r.val, lt_of_lt_of_le (hvtx t) (Nat.sub_le n 1)⟩
    calc M = (Finset.univ : Finset (Fin M)).card := (Fintype.card_fin M).symm
      _ ≤ (C r).card := Finset.card_le_card_of_injOn g
          (fun t _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
            ⟨fun h ↦ by
              have hv1 := hvtx t
              have hv2 : (g t).val = u₀.val := congrArg Fin.val h
              dsimp [g, u₀] at hv2; omega,
              Finset.mem_univ _⟩,
            Fin.ext (Nat.mul_add_mod_of_lt r.isLt)⟩))
          fun t₁ _ t₂ _ h ↦ Fin.ext (Nat.eq_of_mul_eq_mul_right hk
            (by have := congrArg Fin.val h; dsimp [g] at *; omega))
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
            split_ifs with hr <;> rcases (hmem_Vfin p).mp (Finset.mem_coe.mp hz) with
              rfl | ⟨_, h2⟩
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
        · simp only [hr, ↓reduceIte] at hpr ⊢
          exact hpr,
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
  have hnat_le : n ≤ (M - b) * (2 * k) := by
    have : 2 * (b + 2) ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr
      (by have := le_trans (le_max_right _ _) hn_ge; nlinarith)
    have h1 := Nat.div_add_mod n k; have h2 := Nat.mod_lt n hk
    have : n / k + 1 ≤ 2 * (M - b) := by omega
    nlinarith
  have hpow1 : ((n : ℝ) / (2 * (k : ℝ))) ^ (k * b - 1) ≤ ((M - b : ℕ) : ℝ) ^ (k * b - 1) :=
    pow_le_pow_left₀ (by positivity)
      ((div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hnat_le)) _
  have hpow2 : ((M - b : ℕ) : ℝ) ^ (k * b - 1) ≤
      denom * (copyCountIntersecting (complTarget k b) (turanGraph n k) {u₀} : ℝ) := by
    dsimp only [denom]; exact_mod_cast hnat_mul.trans (Nat.mul_le_mul_left _ hle_cnt)
  have hmul : (1 / (2 * (k : ℝ))) ^ (k * b - 1) * (n : ℝ) ^ (k * b - 1) =
      ((n : ℝ) / (2 * (k : ℝ))) ^ (k * b - 1) := by rw [← mul_pow]; ring_nf
  dsimp only [c]; rw [div_mul_eq_mul_div, hmul, div_le_iff₀ hdenom_pos]; linarith

private lemma copyCountIntersecting_singleton_le_degree_mul {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k b : ℕ} (hk : 2 ≤ k) (hb : 1 ≤ b) (v : V) :
    copyCountIntersecting (complTarget k b) G {v} ≤
      (k * b) ^ 2 * G.degree v * (Fintype.card V) ^ (k * b - 2) := by
  classical
  rw [copyCountIntersecting_def, copyCountIntersectingSet_def, Finset.coe_singleton]
  simpa [Finset.card_singleton, G.card_neighborFinset_eq_degree] using
    card_complTarget_pair_in_finset_le G k b {v} (G.neighborFinset v)
      (fun K ↦ (K.verts ∩ ({v} : Set V)).Nonempty) fun K hK ⟨u, huK, hu_eq⟩ ↦ by
        have hvK : v ∈ K.verts := (Set.mem_singleton_iff.mp hu_eq) ▸ huK
        let φ := hK.some; let x₀ := φ.symm ⟨v, hvK⟩
        let x₁ : Σ _ : Fin k, Fin b := ⟨⟨(x₀.1.val + 1) % k, Nat.mod_lt _ (by omega)⟩, ⟨0, hb⟩⟩
        have hne : x₀.1 ≠ x₁.1 := fun h ↦ by
          have h1 : x₀.1.val = (x₀.1.val + 1) % k := congrArg Fin.val h; have := x₀.1.isLt
          by_cases hc : x₀.1.val + 1 < k
          · rw [Nat.mod_eq_of_lt hc] at h1; omega
          · rw [show x₀.1.val + 1 = k by omega, Nat.mod_self] at h1; omega
        have hadj : G.Adj v (φ x₁).1 := K.adj_sub (by
          change K.coe.Adj ⟨v, hvK⟩ (φ x₁); rw [← φ.apply_symm_apply ⟨v, hvK⟩]
          exact φ.map_rel_iff.mpr hne)
        exact ⟨v, hvK, (φ x₁).1, (φ x₁).2, hadj.ne, Finset.mem_singleton_self _,
          (G.mem_neighborFinset v _).mpr hadj⟩

/-- `Claim \ref{turi}` and linear minimum degree bound (`L370`): for sufficiently large `n`,
either single-vertex deletion finishes the progressive induction step for `𝒢 n G := F.Free G ∧
T_k(n) ⊑ G`, or `¬ 𝒢 n G`, every vertex `v` lies in at least `N_I(H, T_k(n), {n - 1})` copies
of `H`, and every vertex has degree at least `δ₀ * n`. -/
theorem compl_claim_turi {k a b : ℕ} (hk : 2 ≤ k) (ha : 1 ≤ a) (hb : 2 * a - 2 < b) :
    let H := completeMultipartiteGraph (fun _ : Fin k ↦ Fin b)
    let F := completeMultipartiteGraph (fun i : Fin (k + 1) ↦ Fin (if i = 0 then 1 else a))
    let 𝒢 : (n : ℕ) → SimpleGraph (Fin n) → Prop := fun n G ↦ F.Free G ∧ turanGraph n k ⊑ G
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 1 ≤ n,
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], F.Free G →
        (∃ (S : Finset (Fin n)) (G₀ : SimpleGraph (Fin n)) (S₀ : Finset (Fin n)),
          𝒢 n G₀ ∧ 1 ≤ S.card ∧ S.card ≤ n / 2 ∧
          copyCountIntersecting H G S ≤ copyCountIntersecting H G₀ S₀ ∧
          (copyCountIntersecting H G S = copyCountIntersecting H G₀ S₀ → 𝒢 n G) ∧
          ∃ G' : SimpleGraph (Fin (n - S.card)), 𝒢 (n - S.card) G' ∧
            G'.copyCount H ≤ (G₀.induce (S₀ : Set (Fin n))ᶜ).copyCount H) ∨
        (¬ 𝒢 n G ∧
          (∀ v : Fin n,
            copyCountIntersecting H (turanGraph n k) {⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩} ≤
              copyCountIntersecting H G {v}) ∧
          ∀ v : Fin n, δ₀ * (n : ℝ) ≤ (G.degree v : ℝ)) := by
  classical
  have hb1 : 1 ≤ b := by omega
  obtain ⟨c_low, hc_low, hlow_ev⟩ :=
    exists_pos_mul_pow_le_copyCountIntersecting_turanGraph_last (b := b) (by omega : 1 ≤ k) hb1
  let δ₀ : ℝ := c_low / (((k * b) ^ 2 : ℕ) : ℝ)
  have hkb_pos : (0 : ℝ) < (((k * b) ^ 2 : ℕ) : ℝ) := by positivity
  refine ⟨δ₀, div_pos hc_low hkb_pos, ?_⟩
  filter_upwards [hlow_ev, eventually_ge_atTop (max 2 (k * a + 1))] with n hN_low hn_ge hn G _ hfree
  let H := complTarget k b; let F := complForbidden k a
  let 𝒢 : (m : ℕ) → SimpleGraph (Fin m) → Prop := fun m Gm ↦ F.Free Gm ∧ turanGraph m k ⊑ Gm
  let u₀ : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  have hT_free (m : ℕ) : F.Free (turanGraph m k) :=
    free_completeMultipartiteGraph_one_const_turanGraph m k a (by omega) ha
  let isoT := turanLastSetIso n k hn
  have hT_del_eq : ((turanGraph n k).induce (({u₀} : Finset (Fin n)) : Set (Fin n))ᶜ).copyCount H =
      (turanGraph (n - 1) k).copyCount H := copyCount_iso_congr isoT .refl
  have mkStep (v : Fin n)
      (hle : copyCountIntersecting H G {v} ≤ copyCountIntersecting H (turanGraph n k) {u₀})
      (himp :
        copyCountIntersecting H G {v} = copyCountIntersecting H (turanGraph n k) {u₀} → 𝒢 n G) :
      ∃ (S : Finset (Fin n)) (G₀ : SimpleGraph (Fin n)) (S₀ : Finset (Fin n)),
        𝒢 n G₀ ∧ 1 ≤ S.card ∧ S.card ≤ n / 2 ∧
        copyCountIntersecting H G S ≤ copyCountIntersecting H G₀ S₀ ∧
        (copyCountIntersecting H G S = copyCountIntersecting H G₀ S₀ → 𝒢 n G) ∧
        ∃ G' : SimpleGraph (Fin (n - S.card)), 𝒢 (n - S.card) G' ∧
          G'.copyCount H ≤ (G₀.induce (S₀ : Set (Fin n))ᶜ).copyCount H :=
    ⟨{v}, turanGraph n k, {u₀}, ⟨hT_free n, IsContained.refl _⟩, by simp, by simp; omega, hle,
      himp, turanGraph (n - ({v} : Finset (Fin n)).card) k, ⟨hT_free _, IsContained.refl _⟩,
      by rw [Finset.card_singleton, hT_del_eq]⟩
  by_cases hG_mem : 𝒢 n G
  · left; obtain ⟨f⟩ := hG_mem.2
    let e : Fin n ≃ Fin n :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, rfl⟩)
    let G₁ := G.comap e; let hG₁_iso : G₁ ≃g G := ⟨e, Iff.rfl⟩
    have hT_le : turanGraph n k ≤ G₁ := fun {_ _} huv ↦ f.toHom.map_adj huv
    have hG₁_free : F.Free G₁ := (free_congr .refl hG₁_iso).mpr hfree
    have hS_cnt : copyCountIntersecting H G₁ {u₀} = copyCountIntersecting H G {f u₀} :=
      copyCountIntersecting_iso_congr .refl hG₁_iso fun v ↦ by
        simp [show hG₁_iso v = e v from rfl,
          show f u₀ = e u₀ from (Equiv.ofBijective_apply _ _ _).symm]
    have hG₁_copy : G₁.copyCount H = (turanGraph n k).copyCount H :=
      copyCount_eq_turanGraph_of_free_of_turanGraph_isContained (by omega) ha hb (by omega)
        hG₁_free ⟨⟨⟨id, fun {_ _} h ↦ hT_le h⟩, Function.injective_id⟩⟩
    have hG₁_del : (G₁.induce (({u₀} : Finset (Fin n)) : Set (Fin n))ᶜ).copyCount H =
        ((turanGraph n k).induce (({u₀} : Finset (Fin n)) : Set (Fin n))ᶜ).copyCount H := by
      let G₂ := (G₁.induce (({u₀} : Finset (Fin n)) : Set (Fin n))ᶜ).map isoT.toEquiv.toEmbedding
      have hG₂_iso : G₁.induce (({u₀} : Finset (Fin n)) : Set (Fin n))ᶜ ≃g G₂ := Iso.map _ _
      rw [copyCount_iso_congr hG₂_iso .refl, hT_del_eq]
      exact copyCount_eq_turanGraph_of_free_of_turanGraph_isContained (by omega) ha hb (by omega)
        ((free_congr .refl hG₂_iso).mp (free_induce hG₁_free _))
        ⟨⟨⟨id, fun {x y} hxy ↦ by rw [SimpleGraph.map_adj]; exact ⟨isoT.symm x, isoT.symm y,
          hT_le (isoT.symm.map_rel_iff.mpr hxy), isoT.apply_symm_apply x,
          isoT.apply_symm_apply y⟩⟩, Function.injective_id⟩⟩
    have := copyCount_eq_copyCountIntersecting_add_induce H G₁ {u₀}
    have := copyCount_eq_copyCountIntersecting_add_induce H (turanGraph n k) {u₀}
    exact mkStep (f u₀) (by omega) (fun _ ↦ hG_mem)
  · by_cases hex : ∃ v : Fin n,
        copyCountIntersecting H G {v} < copyCountIntersecting H (turanGraph n k) {u₀}
    · left; obtain ⟨v, hv⟩ := hex; exact mkStep v hv.le fun heq ↦ absurd heq hv.ne
    · right; push Not at hex; refine ⟨hG_mem, hex, fun v ↦ ?_⟩
      have hupp : (copyCountIntersecting H G {v} : ℝ) ≤
          (((k * b) ^ 2 : ℕ) : ℝ) * (G.degree v : ℝ) * (n : ℝ) ^ (k * b - 2) := by
        simpa [Fintype.card_fin] using (Nat.cast_le.mpr
          (copyCountIntersecting_singleton_le_degree_mul G hk hb1 v) :
          (copyCountIntersecting H G {v} : ℝ) ≤ _)
      have hpow : (n : ℝ) ^ (k * b - 1) = (n : ℝ) ^ (k * b - 2) * (n : ℝ) := by
        have : 2 ≤ k * b := by nlinarith
        rw [show k * b - 1 = (k * b - 2) + 1 by omega, pow_succ]
      have hle_real : (c_low * (n : ℝ)) * (n : ℝ) ^ (k * b - 2) ≤
          (((k * b) ^ 2 : ℕ) : ℝ) * (G.degree v : ℝ) * (n : ℝ) ^ (k * b - 2) := by
        nlinarith [hN_low hn, (Nat.cast_le.mpr (hex v)).trans hupp]
      have hlin := le_of_mul_le_mul_right hle_real (pow_pos (by exact_mod_cast hn : 0 < (n : ℝ)) _)
      dsimp only [δ₀]; rw [div_mul_eq_mul_div, div_le_iff₀ hkb_pos]; linarith

/-! ### 3. Nice Copies of `H₀ = K_{b-1, b, ..., b}` (`Claim \ref{clam}`) -/

/-- `K₀` is **nice for part `j`** of `A : Fin k → Finset V` if every vertex in `A j` is
`G`-adjacent to every vertex in the `k - 1` larger parts (`i.val ≠ 0`) of `K₀`. -/
def IsNiceCopyOfSubOneFor {V : Type*} [DecidableEq V] {k : ℕ} (b : ℕ) (G : SimpleGraph V)
    (A : Fin k → Finset V) (j : Fin k)
    (K₀ : (G.induce ((Finset.univ.biUnion A : Finset V) : Set V)ᶜ).Subgraph) : Prop :=
  ∃ φ : completeMultipartiteGraph (fun i : Fin k ↦ Fin (if i.val = 0 then b - 1 else b)) ≃g
      K₀.coe, ∀ i : Fin k, i.val ≠ 0 → ∀ y, ∀ u ∈ A j, G.Adj u (φ ⟨i, y⟩).1.1

theorem isNiceCopyOfSubOneFor_def {V : Type*} [DecidableEq V] {k : ℕ} (b : ℕ)
    (G : SimpleGraph V) (A : Fin k → Finset V) (j : Fin k)
    (K₀ : (G.induce ((Finset.univ.biUnion A : Finset V) : Set V)ᶜ).Subgraph) :
    IsNiceCopyOfSubOneFor b G A j K₀ = (∃ φ : completeMultipartiteGraph
        (fun i : Fin k ↦ Fin (if i.val = 0 then b - 1 else b)) ≃g K₀.coe,
      ∀ i : Fin k, i.val ≠ 0 → ∀ y, ∀ u ∈ A j, G.Adj u (φ ⟨i, y⟩).1.1) := by rfl

@[grind =] theorem isNiceCopyOfSubOneFor_iff {V : Type*} [DecidableEq V] {k : ℕ} (b : ℕ)
    (G : SimpleGraph V) (A : Fin k → Finset V) (j : Fin k)
    (K₀ : (G.induce ((Finset.univ.biUnion A : Finset V) : Set V)ᶜ).Subgraph) :
    IsNiceCopyOfSubOneFor b G A j K₀ ↔ ∃ φ : completeMultipartiteGraph
        (fun i : Fin k ↦ Fin (if i.val = 0 then b - 1 else b)) ≃g K₀.coe,
      ∀ i : Fin k, i.val ≠ 0 → ∀ y, ∀ u ∈ A j, G.Adj u (φ ⟨i, y⟩).1.1 := by rfl

private lemma isNiceCopyOfSubOneFor_iff_of_iso {V : Type*} [DecidableEq V] {k b : ℕ}
    (G : SimpleGraph V) (A : Fin k → Finset V) (j : Fin k)
    {K₀ : (G.induce ((Finset.univ.biUnion A : Finset V) : Set V)ᶜ).Subgraph}
    (φ : complSmaller k b ≃g K₀.coe) : IsNiceCopyOfSubOneFor b G A j K₀ ↔
      ∀ i : Fin k, i.val ≠ 0 → ∀ y, ∀ u ∈ A j, G.Adj u (φ ⟨i, y⟩).1.1 := by
  rw [isNiceCopyOfSubOneFor_iff]
  exact ⟨fun ⟨ψ, hψ⟩ ↦ (complSmaller_forall_nonzero_iff ψ φ fun x ↦ ∀ u ∈ A j, G.Adj u x.1.1).mp
    hψ, fun h ↦ ⟨φ, h⟩⟩

/-- A copy `K₀` of `H₀ = K_{b-1, b, ..., b}` in `G[U'ᶜ]` is **nice** if it is nice for some
part `A j`. -/
def IsNiceCopyOfSubOne {V : Type*} [DecidableEq V] {k : ℕ} (b : ℕ) (G : SimpleGraph V)
    (A : Fin k → Finset V)
    (K₀ : (G.induce ((Finset.univ.biUnion A : Finset V) : Set V)ᶜ).Subgraph) : Prop :=
  ∃ j : Fin k, IsNiceCopyOfSubOneFor b G A j K₀

theorem isNiceCopyOfSubOne_def {V : Type*} [DecidableEq V] {k : ℕ} (b : ℕ) (G : SimpleGraph V)
    (A : Fin k → Finset V)
    (K₀ : (G.induce ((Finset.univ.biUnion A : Finset V) : Set V)ᶜ).Subgraph) :
    IsNiceCopyOfSubOne b G A K₀ = (∃ j : Fin k, IsNiceCopyOfSubOneFor b G A j K₀) := by rfl

@[grind =] theorem isNiceCopyOfSubOne_iff {V : Type*} [DecidableEq V] {k : ℕ} (b : ℕ)
    (G : SimpleGraph V) (A : Fin k → Finset V)
    (K₀ : (G.induce ((Finset.univ.biUnion A : Finset V) : Set V)ᶜ).Subgraph) :
    IsNiceCopyOfSubOne b G A K₀ ↔ ∃ j : Fin k, IsNiceCopyOfSubOneFor b G A j K₀ := by rfl

/-- The set `U''(K₀)` of vertices in `U' = biUnion A` adjacent to all vertices in the `k - 1`
larger parts (`i.val ≠ 0`) of `K₀`. -/
noncomputable def complExtSet {V : Type*} [DecidableEq V] {k : ℕ} (b : ℕ) (G : SimpleGraph V)
    (A : Fin k → Finset V)
    (K₀ : (G.induce ((Finset.univ.biUnion A : Finset V) : Set V)ᶜ).Subgraph) : Finset V :=
  @Finset.filter V (fun u ↦
    ∃ φ : completeMultipartiteGraph (fun i : Fin k ↦ Fin (if i.val = 0 then b - 1 else b)) ≃g
        K₀.coe, ∀ i : Fin k, i.val ≠ 0 → ∀ y, G.Adj u (φ ⟨i, y⟩).1.1)
    (Classical.decPred _) (Finset.univ.biUnion A)

theorem complExtSet_def {V : Type*} [DecidableEq V] {k : ℕ} (b : ℕ) (G : SimpleGraph V)
    (A : Fin k → Finset V)
    (K₀ : (G.induce ((Finset.univ.biUnion A : Finset V) : Set V)ᶜ).Subgraph) :
    complExtSet b G A K₀ = @Finset.filter V (fun u ↦ ∃ φ : completeMultipartiteGraph
        (fun i : Fin k ↦ Fin (if i.val = 0 then b - 1 else b)) ≃g K₀.coe,
      ∀ i : Fin k, i.val ≠ 0 → ∀ y, G.Adj u (φ ⟨i, y⟩).1.1)
      (Classical.decPred _) (Finset.univ.biUnion A) := by rfl

@[simp, grind =] theorem mem_complExtSet_iff {V : Type*} [DecidableEq V] {k : ℕ} (b : ℕ)
    (G : SimpleGraph V) (A : Fin k → Finset V)
    (K₀ : (G.induce ((Finset.univ.biUnion A : Finset V) : Set V)ᶜ).Subgraph) (u : V) :
    u ∈ complExtSet b G A K₀ ↔ u ∈ Finset.univ.biUnion A ∧ ∃ φ : completeMultipartiteGraph
        (fun i : Fin k ↦ Fin (if i.val = 0 then b - 1 else b)) ≃g K₀.coe,
      ∀ i : Fin k, i.val ≠ 0 → ∀ y, G.Adj u (φ ⟨i, y⟩).1.1 := by
  simp only [complExtSet_def, Finset.mem_filter]

private lemma mem_complExtSet_iff_of_iso {V : Type*} [DecidableEq V] {k b : ℕ}
    (G : SimpleGraph V) (A : Fin k → Finset V)
    {K₀ : (G.induce ((Finset.univ.biUnion A : Finset V) : Set V)ᶜ).Subgraph}
    (φ : complSmaller k b ≃g K₀.coe) (u : V) : u ∈ complExtSet b G A K₀ ↔
      u ∈ Finset.univ.biUnion A ∧ ∀ i : Fin k, i.val ≠ 0 → ∀ y, G.Adj u (φ ⟨i, y⟩).1.1 := by
  rw [mem_complExtSet_iff]
  exact and_congr_right fun _ ↦ ⟨fun ⟨ψ, hψ⟩ ↦
    (complSmaller_forall_nonzero_iff ψ φ fun x ↦ G.Adj u x.1.1).mp hψ, fun h ↦ ⟨φ, h⟩⟩

private lemma complExtSet_card_le_and_eq {V : Type*} [DecidableEq V] {k a b : ℕ} (hk : 2 ≤ k)
    (ha : 1 ≤ a) (hb : 2 * a - 2 < b) (G : SimpleGraph V) (hfree : (complForbidden k a).Free G)
    (A : Fin k → Finset V) (hA_card : ∀ i, (A i).card = 2 * a - 1)
    (hA_adj : ∀ i j : Fin k, i ≠ j → ∀ u ∈ A i, ∀ v ∈ A j, G.Adj u v)
    {K₀ : (G.induce ((Finset.univ.biUnion A : Finset V) : Set V)ᶜ).Subgraph}
    (hK₀ : Nonempty (complSmaller k b ≃g K₀.coe)) : (complExtSet b G A K₀).card ≤ 2 * a - 1 ∧
      ((complExtSet b G A K₀).card = 2 * a - 1 → IsNiceCopyOfSubOne b G A K₀) ∧
      (¬ IsNiceCopyOfSubOne b G A K₀ → (complExtSet b G A K₀).card ≤ 2 * a - 2) := by
  classical
  obtain ⟨φ⟩ := hK₀; let U'' := complExtSet b G A K₀
  have hU_sub : U'' ⊆ Finset.univ.biUnion A := fun u hu ↦
    ((mem_complExtSet_iff_of_iso G A φ u).mp hu).1
  have hU_adj : ∀ u ∈ U'', ∀ i : Fin k, i.val ≠ 0 → ∀ y, G.Adj u (φ ⟨i, y⟩).1.1 :=
    fun u hu ↦ ((mem_complExtSet_iff_of_iso G A φ u).mp hu).2
  have himp (hcard : 2 * a - 1 ≤ U''.card) (hnot : ∀ j : Fin k, ¬ U'' ⊆ A j) : False := by
    have ⟨v, hvU, T, hTU, hvT, hTa, hTv⟩ : ∃ v ∈ U'',
        ∃ T : Finset V, T ⊆ U'' ∧ v ∉ T ∧ a ≤ T.card ∧ ∀ w ∈ T, G.Adj v w := by
      by_cases hex : ∃ j₀ : Fin k, a ≤ (U'' ∩ A j₀).card
      · obtain ⟨j₀, hj₀⟩ := hex; obtain ⟨v, hvU, hv_not⟩ := Finset.not_subset.mp (hnot j₀)
        rcases Finset.mem_biUnion.mp (hU_sub hvU) with ⟨j₁, _, hvA⟩
        exact ⟨v, hvU, U'' ∩ A j₀, Finset.inter_subset_left,
          fun h ↦ hv_not (Finset.mem_inter.mp h).2, hj₀,
          fun w hw ↦ hA_adj j₁ j₀ (fun h ↦ hv_not (h ▸ hvA)) v hvA w (Finset.mem_inter.mp hw).2⟩
      · push Not at hex; obtain ⟨v, hvU⟩ := Finset.card_pos.mp (by omega : 0 < U''.card)
        rcases Finset.mem_biUnion.mp (hU_sub hvU) with ⟨j₁, _, hvA⟩
        refine ⟨v, hvU, U'' \ A j₁, Finset.sdiff_subset, fun h ↦ (Finset.mem_sdiff.mp h).2 hvA,
          by have := Finset.card_inter_add_card_sdiff U'' (A j₁); have := hex j₁; omega,
          fun w hw ↦ ?_⟩
        rcases Finset.mem_sdiff.mp hw with ⟨hwU, hw_not⟩
        rcases Finset.mem_biUnion.mp (hU_sub hwU) with ⟨j₂, _, hwA⟩
        exact hA_adj j₁ j₂ (fun h ↦ hw_not (h ▸ hwA)) v hvA w hwA
    exact not_free_complSmaller_of_set hk (by omega) hfree φ v T hvT hTa hTv
      (fun r _ y ↦ ⟨fun h ↦ (φ ⟨r, y⟩).1.2 (h.symm ▸ hU_sub hvU),
        fun h ↦ (φ ⟨r, y⟩).1.2 (hU_sub (hTU h))⟩) (hU_adj v hvU) (fun u hu ↦ hU_adj u (hTU hu))
  have hle : U''.card ≤ 2 * a - 1 := by
    by_contra! hgt; exact himp (by omega) fun j hsub ↦ by
      have := Finset.card_le_card hsub; rw [hA_card j] at this; omega
  have heq (hcard : U''.card = 2 * a - 1) : IsNiceCopyOfSubOne b G A K₀ := by
    by_contra hni; refine himp hcard.ge fun j hsub ↦ hni ⟨j,
      (isNiceCopyOfSubOneFor_iff_of_iso G A j φ).mpr fun i hi y u hu ↦
        hU_adj u ((Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hA_card j])) ▸ hu) i hi y⟩
  exact ⟨hle, heq, fun hni ↦ Nat.le_pred_of_lt (lt_of_le_of_ne hle fun h ↦ hni (heq h))⟩

/-- Upper bound `N(H₀, G[U'ᶜ]) ≤ N(H₀, T_k(n - kc)) + ε * n^{kb - 1}` (`main.tex:391`) via
`Theorem \ref{gepa}` and `generalizedExtremalNumber_completeMultipartiteGraph_sub_one_top`. -/
theorem compl_copyCount_sub_one_le {k a b : ℕ} (hk : 2 ≤ k) (ha : 1 ≤ a) (hb : 2 * a - 2 < b)
    {ε : ℝ} (hε : 0 < ε) :
    let H₀ := completeMultipartiteGraph (fun i : Fin k ↦ Fin (if i.val = 0 then b - 1 else b))
    let F := completeMultipartiteGraph (fun i : Fin (k + 1) ↦ Fin (if i = 0 then 1 else a))
    let c := 2 * a - 1
    ∀ᶠ n : ℕ in atTop,
      ∀ (G : SimpleGraph (Fin n)), F.Free G →
        ∀ U' : Finset (Fin n), U'.card = k * c →
          ((G.induce (U' : Set (Fin n))ᶜ).copyCount H₀ : ℝ) ≤
            ((turanGraph (n - k * c) k).copyCount H₀ : ℝ) + ε * (n : ℝ) ^ (k * b - 1) := by
  classical
  have hb1 : 1 ≤ b := by omega
  let H₀ := complSmaller k b; let F := complForbidden k a
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (eventually_generalizedExtremalNumber_le_top_add
    H₀ F (by omega : 2 ≤ k + 1) (chromaticNumber_completeMultipartiteGraph_one_const ha) hε)
  refine eventually_atTop.mpr ⟨M₀ + k * (2 * a - 1), fun n hn G hfree U' hU' ↦ ?_⟩
  have hgepa := hM₀ (n - k * (2 * a - 1)) (by omega)
  rw [card_complSmaller_eq (by omega) hb1,
    generalizedExtremalNumber_completeMultipartiteGraph_sub_one_top hk hb1] at hgepa
  have hcopy_r : ((G.induce (U' : Set (Fin n))ᶜ).copyCount H₀ : ℝ) ≤
      (generalizedExtremalNumber (n - k * (2 * a - 1)) H₀ F : ℝ) := by
    exact_mod_cast copyCount_le_generalizedExtremalNumber (H := H₀)
      (by rw [card_compl_finset, hU']) (free_induce hfree _)
  have hpow_le : ((n - k * (2 * a - 1) : ℕ) : ℝ) ^ (k * b - 1) ≤ (n : ℝ) ^ (k * b - 1) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n _) _
  nlinarith

/-- `Claim \ref{clam}` (`main.tex:385-399`): if `N_I(H, T_k(n), turanFirstBlock n k c) ≤
N_I(H, G, U')`, then all but `o(n^{kb - 1})` copies of `H₀ = K_{b-1, b, ..., b}` in `G[U'ᶜ]`
are nice. -/
theorem compl_claim_nice {k a b : ℕ} (hk : 2 ≤ k) (ha : 1 ≤ a) (hb : 2 * a - 2 < b)
    {ε : ℝ} (hε : 0 < ε) :
    let H := completeMultipartiteGraph (fun _ : Fin k ↦ Fin b)
    let H₀ := completeMultipartiteGraph
      (fun i : Fin k ↦ Fin (if i.val = 0 then b - 1 else b))
    let F := completeMultipartiteGraph (fun i : Fin (k + 1) ↦ Fin (if i = 0 then 1 else a))
    let c := 2 * a - 1
    ∀ᶠ n : ℕ in atTop,
      ∀ (G : SimpleGraph (Fin n)), F.Free G →
        ∀ (A : Fin k → Finset (Fin n)),
          (Pairwise fun i j ↦ Disjoint (A i) (A j)) →
          (∀ i : Fin k, (A i).card = c) →
          (∀ i j : Fin k, i ≠ j → ∀ u ∈ A i, ∀ v ∈ A j, G.Adj u v) →
          copyCountIntersecting H (turanGraph n k) (turanFirstBlock n k c) ≤
            copyCountIntersecting H G (Finset.univ.biUnion A) →
          (Nat.card {K₀ : (G.induce ((Finset.univ.biUnion A : Finset (Fin n)) :
              Set (Fin n))ᶜ).Subgraph //
            Nonempty (H₀ ≃g K₀.coe) ∧ ¬ IsNiceCopyOfSubOne b G A K₀} : ℝ) ≤
            ε * (n : ℝ) ^ (k * b - 1) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hb1 : 1 ≤ b := by omega
  let c := 2 * a - 1
  have hc1 : 1 ≤ c := by dsimp only [c]; omega
  let ε₁ : ℝ := ε / (2 * (c : ℝ)); let C₂ : ℕ := (k * b) ^ 2 * (k * c) * (k * c)
  filter_upwards [compl_copyCount_sub_one_le hk ha hb (ε := ε₁) (by positivity),
    eventually_mul_pow_pred_le C₂ (by positivity : 0 < ε / 2) (by nlinarith : 2 ≤ k * b),
    eventually_ge_atTop (k * c)] with n hN₁ hN₂ hn G hfree A hAd hAc hAa hNI
  let H := complTarget k b; let H₀ := complSmaller k b; let U' := Finset.univ.biUnion A
  have hU'_card : U'.card = k * c := card_biUnion_const hAd hAc
  let G' := G.induce (U' : Set (Fin n))ᶜ
  let AllK := {K : G.Subgraph // Nonempty (H ≃g K.coe) ∧ (K.verts ∩ (U' : Set (Fin n))).Nonempty}
  let qK (K : AllK) : Prop := 2 ≤ Fintype.card {v : Fin n // v ∈ K.1.verts ∧ v ∈ U'}
  let Kge2 := {K : AllK // qK K}; let Keq1 := {K : AllK // ¬ qK K}
  have hKge2_le : Nat.card Kge2 ≤ C₂ * n ^ (k * b - 2) := by
    let P2 (K : G.Subgraph) : Prop := (K.verts ∩ (U' : Set (Fin n))).Nonempty ∧
      2 ≤ Fintype.card {v : Fin n // v ∈ K.verts ∧ v ∈ U'}
    refine (Nat.card_le_card_of_injective (fun K : Kge2 ↦ (⟨K.1.1, K.1.2.1, K.1.2.2, K.2⟩ :
        {K : G.Subgraph // Nonempty (complTarget k b ≃g K.coe) ∧ P2 K}))
      fun _ _ h ↦ Subtype.ext (Subtype.ext (by injection h))).trans ?_
    simpa [Fintype.card_fin, hU'_card, C₂] using
      card_complTarget_pair_in_finset_le G k b U' U' P2 fun K _ ⟨_, h2⟩ ↦ by
        obtain ⟨⟨v₁, hv₁K, hv₁U⟩, ⟨v₂, hv₂K, hv₂U⟩, hne⟩ :=
          Fintype.one_lt_card_iff.mp (Nat.lt_of_lt_of_le Nat.one_lt_two h2)
        exact ⟨v₁, hv₁K, v₂, hv₂K, fun h ↦ hne (Subtype.ext h), hv₁U, hv₂U⟩
  let CopyH₀ := {K₀ : G'.Subgraph // Nonempty (H₀ ≃g K₀.coe)}
  let ExtPairs := Σ K₀ : CopyH₀, ↥(complExtSet b G A K₀.1)
  let NonNiceH₀ := {K₀ : CopyH₀ // ¬ IsNiceCopyOfSubOne b G A K₀.1}
  have hKeq1_le : Nat.card Keq1 ≤ Nat.card ExtPairs := by
    have huniq (K : Keq1) {v : Fin n} (hvK : v ∈ K.1.1.verts) (hvU : v ∈ U') :
        v = K.1.2.2.choose := by
      have : Subsingleton {x : Fin n // x ∈ K.1.1.verts ∧ x ∈ U'} :=
        Fintype.card_le_one_iff_subsingleton.mp (by have := K.2; dsimp [qK] at this; omega)
      exact congrArg Subtype.val (@Subsingleton.elim _ this ⟨v, hvK, hvU⟩
        ⟨_, K.1.2.2.choose_spec.1, K.1.2.2.choose_spec.2⟩)
    let toExt : Keq1 → ExtPairs := fun K ↦
      let u := K.1.2.2.choose; have huK := K.1.2.2.choose_spec.1; have huU := K.1.2.2.choose_spec.2
      let K₀ : G'.Subgraph := induceSubgraphCompl (subgraphDeleteVert K.1.1 u)
      let eDel : (subgraphDeleteVert K.1.1 u).coe ≃g K₀.coe :=
        ⟨⟨fun x ↦ ⟨⟨x.1, fun h ↦ x.2.2 (huniq K x.2.1 h)⟩, x.2⟩,
          fun y ↦ ⟨y.1.1, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
      let ψ₀ := subgraphDeleteVertIsoOfIso hk1 huK K.1.2.1.some
      ⟨⟨K₀, ⟨ψ₀.trans eDel⟩⟩, ⟨u, (mem_complExtSet_iff_of_iso G A (ψ₀.trans eDel) u).mpr
        ⟨huU, fun i hi y ↦ K.1.1.adj_sub ((subgraphDeleteVertIsoOfIso_adj_iff hb1 huK K.1.2.1.some
          ψ₀ (ψ₀ ⟨i, y⟩)).mpr (by simpa using hi))⟩⟩⟩
    refine Nat.card_le_card_of_injective toExt fun K₁ K₂ hEq ↦ ?_
    have hu_eq : K₁.1.2.2.choose = K₂.1.2.2.choose := congrArg (fun p : ExtPairs ↦ p.2.1) hEq
    refine Subtype.ext (Subtype.ext (eq_of_subgraphDeleteVert_eq hk1 hb1 K₁.1.2.2.choose_spec.1
      (hu_eq ▸ K₂.1.2.2.choose_spec.1) K₁.1.2.1.some K₂.1.2.1.some (induceSubgraphCompl_eq
        (fun x hx hxU ↦ hx.2 (huniq K₁ hx.1 hxU))
        (fun x hx hxU ↦ hx.2 ((huniq K₂ hx.1 hxU).trans hu_eq.symm))
        (by simpa [toExt, hu_eq] using congrArg (fun p : ExtPairs ↦ p.1.1) hEq))))
  have hExt_le : Nat.card ExtPairs + Nat.card NonNiceH₀ ≤ c * G'.copyCount H₀ := by
    have hpt (K₀ : CopyH₀) : (complExtSet b G A K₀.1).card +
        (if ¬ IsNiceCopyOfSubOne b G A K₀.1 then 1 else 0) ≤ c := by
      have hinfo := complExtSet_card_le_and_eq hk ha hb G hfree A hAc hAa K₀.2
      by_cases hni : IsNiceCopyOfSubOne b G A K₀.1 <;>
        [simp only [hni, not_true_eq_false, ↓reduceIte, add_zero];
         simp only [hni, not_false_eq_true, ↓reduceIte]] <;>
        [exact hinfo.1; exact Nat.succ_le_of_lt (lt_of_le_of_lt (hinfo.2.2 hni) (by omega))]
    have hsum_le := Finset.sum_le_sum fun K₀ (_ : K₀ ∈ Finset.univ) ↦ hpt K₀
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      smul_eq_mul, mul_comm, Finset.sum_boole, Nat.cast_id] at hsum_le
    have hExt_eq : Nat.card ExtPairs = ∑ K₀ : CopyH₀, (complExtSet b G A K₀.1).card := by
      rw [Nat.card_sigma]; simp_rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have hNon_eq : (Finset.univ.filter fun K₀ : CopyH₀ ↦ ¬ IsNiceCopyOfSubOne b G A K₀.1).card =
        Nat.card NonNiceH₀ := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← hExt_eq, hNon_eq] at hsum_le; rw [copyCount_eq_nat_card]; exact hsum_le
  have hNI_c : c * (turanGraph (n - k * c) k).copyCount H₀ ≤ Nat.card Kge2 + Nat.card Keq1 := by
    rw [← natCard_split qK]
    change copyCountIntersecting H (turanGraph n k) (turanFirstBlock n k c) ≤
      copyCountIntersecting H G U' at hNI
    exact (copyCountIntersecting_turanGraph_firstBlock_ge n k b c hk hb1 hc1 hn).trans
      (hNI.trans_eq (by rw [copyCountIntersecting_def, copyCountIntersectingSet_def]))
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
  have hreal_comb : (c : ℝ) * ((turanGraph (n - k * c) k).copyCount H₀ : ℝ) +
      (Nat.card NonNiceH₀ : ℝ) ≤
      (c : ℝ) * (G'.copyCount H₀ : ℝ) + (C₂ : ℝ) * (n : ℝ) ^ (k * b - 2) := by
    exact_mod_cast (by omega : c * (turanGraph (n - k * c) k).copyCount H₀ + Nat.card NonNiceH₀ ≤
      c * G'.copyCount H₀ + C₂ * n ^ (k * b - 2))
  have hmul_G' := mul_le_mul_of_nonneg_left (hN₁ G hfree U' hU'_card) hc_pos.le
  have hc_eps : (c : ℝ) * (ε₁ * (n : ℝ) ^ (k * b - 1)) = (ε / 2) * (n : ℝ) ^ (k * b - 1) := by
    dsimp only [ε₁]; field_simp
  rw [show Nat.card {K₀ : G'.Subgraph // Nonempty (H₀ ≃g K₀.coe) ∧ ¬ IsNiceCopyOfSubOne b G A K₀} =
      Nat.card NonNiceH₀ from Nat.card_congr ⟨fun ⟨K, h1, h2⟩ ↦ ⟨⟨K, h1⟩, h2⟩,
        fun ⟨⟨K, h1⟩, h2⟩ ↦ ⟨K, h1, h2⟩, fun ⟨_, _, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩]
  linarith

/-! ### 4. Replaceable Parts `B_i` and Full Cross-Adjacency (`Claim L411-417`) -/

/-- `replaceablePart G A b δ i` (`B_i`) is the finset of vertices `v ∉ biUnion A` replaceable
by `A i` in at least `δ * |V| ^ (k * b - 1)` copies `K` of `K_{b,...,b}` inside
`G[(biUnion A)ᶜ]`. -/
noncomputable def replaceablePart {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) (A : Fin k → Finset V) (b : ℕ) (δ : ℝ) (i : Fin k) : Finset V :=
  @Finset.filter V (fun v : V ↦ ∃ hv : v ∉ Finset.univ.biUnion A,
    δ * (Fintype.card V : ℝ) ^ (k * b - 1) ≤
      (Nat.card {K : (G.induce ((Finset.univ.biUnion A : Finset V) : Set V)ᶜ).Subgraph //
        Nonempty (completeMultipartiteGraph (fun _ : Fin k ↦ Fin b) ≃g K.coe) ∧
        (⟨v, hv⟩ : ↥(((Finset.univ.biUnion A : Finset V) : Set V)ᶜ)) ∈ K.verts ∧
        IsNiceCopyOfSubOneFor b G A i (subgraphDeleteVert K ⟨v, hv⟩)} : ℝ))
    (Classical.decPred _) Finset.univ

theorem replaceablePart_def {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) (A : Fin k → Finset V) (b : ℕ) (δ : ℝ) (i : Fin k) :
    replaceablePart G A b δ i = @Finset.filter V (fun v : V ↦ ∃ hv : v ∉ Finset.univ.biUnion A,
      δ * (Fintype.card V : ℝ) ^ (k * b - 1) ≤
        (Nat.card {K : (G.induce ((Finset.univ.biUnion A : Finset V) : Set V)ᶜ).Subgraph //
          Nonempty (completeMultipartiteGraph (fun _ : Fin k ↦ Fin b) ≃g K.coe) ∧
          (⟨v, hv⟩ : ↥(((Finset.univ.biUnion A : Finset V) : Set V)ᶜ)) ∈ K.verts ∧
          IsNiceCopyOfSubOneFor b G A i (subgraphDeleteVert K ⟨v, hv⟩)} : ℝ))
      (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =] theorem mem_replaceablePart_iff {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) (A : Fin k → Finset V) (b : ℕ) (δ : ℝ) (i : Fin k) (v : V) :
    v ∈ replaceablePart G A b δ i ↔ ∃ hv : v ∉ Finset.univ.biUnion A,
      δ * (Fintype.card V : ℝ) ^ (k * b - 1) ≤
        (Nat.card {K : (G.induce ((Finset.univ.biUnion A : Finset V) : Set V)ᶜ).Subgraph //
          Nonempty (completeMultipartiteGraph (fun _ : Fin k ↦ Fin b) ≃g K.coe) ∧
          (⟨v, hv⟩ : ↥(((Finset.univ.biUnion A : Finset V) : Set V)ᶜ)) ∈ K.verts ∧
          IsNiceCopyOfSubOneFor b G A i (subgraphDeleteVert K ⟨v, hv⟩)} : ℝ) := by
  simp only [replaceablePart_def, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma replaceablePart_bad_in_copy {V : Type*} [DecidableEq V] {k a b : ℕ} (hk : 2 ≤ k)
    (ha : 1 ≤ a) (hb : 2 * a - 2 < b) (G : SimpleGraph V) (hfree : (complForbidden k a).Free G)
    (A : Fin k → Finset V) (hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hA_card : ∀ i, (A i).card = 2 * a - 1)
    (hA_adj : ∀ i j : Fin k, i ≠ j → ∀ u ∈ A i, ∀ v ∈ A j, G.Adj u v)
    (i : Fin k) {v : V} (hv : v ∉ Finset.univ.biUnion A)
    (hdeg_lt : Nat.card {u : V // u ∈ A i ∧ G.Adj v u} < a)
    (hbad_v : ∃ j : Fin k, j ≠ i ∧ ∃ u ∈ A j, ¬ G.Adj v u)
    {K : (G.induce ((Finset.univ.biUnion A : Finset V) : Set V)ᶜ).Subgraph}
    (hK : Nonempty (complTarget k b ≃g K.coe))
    (hvK : (⟨v, hv⟩ : ↥((Finset.univ.biUnion A : Finset V) : Set V)ᶜ) ∈ K.verts)
    (hnice : IsNiceCopyOfSubOneFor b G A i (subgraphDeleteVert K ⟨v, hv⟩)) :
    ∃ u_r ∈ K.verts, u_r ≠ ⟨v, hv⟩ ∧ ¬ IsNiceCopyOfSubOne b G A (subgraphDeleteVert K u_r) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hb1 : 1 ≤ b := by omega
  let U' := Finset.univ.biUnion A; let φ := hK.some; let v' : ↥((U' : Set V)ᶜ) := ⟨v, hv⟩
  rcases hpw : φ.symm ⟨v', hvK⟩ with ⟨p₀, y₀⟩
  let u_of (r : Fin k) : ↥((U' : Set V)ᶜ) := (φ ⟨r, ⟨0, hb1⟩⟩).1
  have hu_mem (r : Fin k) : u_of r ∈ K.verts := (φ ⟨r, ⟨0, hb1⟩⟩).2
  have hu_ne (r : Fin k) (hr : r ≠ p₀) : u_of r ≠ v' := fun h ↦ hr
    ((congrArg Sigma.fst (φ.eq_symm_apply.mpr (Subtype.ext h))).trans (congrArg Sigma.fst hpw))
  by_contra hall_nice; push Not at hall_nice
  have hf_ex : ∀ r : ↥(Finset.univ.erase p₀),
      ∃ j : Fin k, IsNiceCopyOfSubOneFor b G A j (subgraphDeleteVert K (u_of r.1)) := fun r ↦
    (isNiceCopyOfSubOne_iff b G A _).mp
      (hall_nice (u_of r.1) (hu_mem r.1) (hu_ne r.1 (Finset.mem_erase.mp r.2).1))
  let f : ↥(Finset.univ.erase p₀) → Fin k := fun r ↦ (hf_ex r).choose
  have hpart_adj {q} {w₀ : ↥((U' : Set V)ᶜ)} (hw₀ : w₀ ∈ K.verts) (hq : (φ.symm ⟨w₀, hw₀⟩).1 = q)
      (j) (hjn : IsNiceCopyOfSubOneFor b G A j (subgraphDeleteVert K w₀))
      {p} (hp : p ≠ q) (y : Fin b) {u : V} (hu : u ∈ A j) : G.Adj u (φ ⟨p, y⟩).1.1 := by
    let ψ := subgraphDeleteVertIsoOfIso hk1 hw₀ φ
    have hdel : (φ ⟨p, y⟩).1 ∈ (subgraphDeleteVert K w₀).verts := ⟨(φ ⟨p, y⟩).2, fun h ↦ hp
      ((congrArg Sigma.fst (φ.injective (Subtype.ext (h.trans (congrArg Subtype.val
        (φ.apply_symm_apply ⟨w₀, hw₀⟩)).symm)))).trans hq)⟩
    have hadj : K.Adj w₀ (φ ⟨p, y⟩).1 := by
      change K.coe.Adj ⟨w₀, hw₀⟩ (φ ⟨p, y⟩); rw [← φ.apply_symm_apply ⟨w₀, hw₀⟩]
      exact φ.map_rel_iff.mpr fun h ↦ hp (h.symm.trans hq)
    simpa using (isNiceCopyOfSubOneFor_iff_of_iso G A j ψ).mp hjn _
      ((subgraphDeleteVertIsoOfIso_adj_iff hb1 hw₀ φ ψ ⟨_, hdel⟩).mp hadj)
      (ψ.symm ⟨(φ ⟨p, y⟩).1, hdel⟩).2 u hu
  have hv_eq : (φ ⟨p₀, y₀⟩).1 = v' := hpw ▸ congrArg Subtype.val (φ.apply_symm_apply ⟨v', hvK⟩)
  have hf_ne_i (r : ↥(Finset.univ.erase p₀)) : f r ≠ i := fun heq ↦ by
    have hadj (w) (hw : w ∈ A i) : G.Adj v w := by
      have h1 := hpart_adj (hu_mem r.1) (congrArg Sigma.fst (φ.symm_apply_apply ⟨r.1, ⟨0, hb1⟩⟩))
        (f r) (hf_ex r).choose_spec (Finset.mem_erase.mp r.2).1.symm y₀ (heq.symm ▸ hw)
      rw [hv_eq] at h1; exact h1.symm
    have hEq : Nat.card {u : V // u ∈ A i ∧ G.Adj v u} = (A i).card :=
      (Nat.card_congr (β := ↥(A i)) ⟨fun x ↦ ⟨x.1, x.2.1⟩, fun x ↦ ⟨x.1, x.2, hadj x.1 x.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (by rw [Nat.card_eq_fintype_card, Fintype.card_coe])
    rw [hA_card i] at hEq; omega
  by_cases hinj : Function.Injective f
  · have himg : (Finset.univ : Finset ↥(Finset.univ.erase p₀)).image f = Finset.univ.erase i :=
      Finset.eq_of_subset_of_card_le (fun j hj ↦ by
        rcases Finset.mem_image.mp hj with ⟨r, _, rfl⟩
        exact Finset.mem_erase.mpr ⟨hf_ne_i r, Finset.mem_univ _⟩)
        (by simp [Finset.card_image_of_injective _ hinj])
    obtain ⟨j, hjne, w, hwA, hnad⟩ := hbad_v
    rcases Finset.mem_image.mp
        (himg ▸ Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ _⟩) with ⟨r, _, hr⟩
    have h1 := hpart_adj (hu_mem r.1) (congrArg Sigma.fst (φ.symm_apply_apply ⟨r.1, ⟨0, hb1⟩⟩))
      (f r) (hf_ex r).choose_spec (Finset.mem_erase.mp r.2).1.symm y₀ (hr ▸ hwA)
    rw [hv_eq] at h1; exact hnad h1.symm
  · rw [Function.not_injective_iff] at hinj; obtain ⟨r₁, r₂, hfeq, hrne⟩ := hinj
    let r₀ := f r₁; have hr₀_ne := hf_ne_i r₁; have hr₁p := (Finset.mem_erase.mp r₁.2).1
    have hAi_adj {p} (hp : p ≠ p₀) (y) {w} (hw : w ∈ A i) : G.Adj w (φ ⟨p, y⟩).1.1 :=
      hpart_adj hvK (congrArg Sigma.fst hpw) i hnice hp y hw
    have hAr₀_adj {p} (hp : p ≠ p₀) (y) {w} (hw : w ∈ A r₀) : G.Adj w (φ ⟨p, y⟩).1.1 := by
      by_cases hpr : p = r₁.1
      · subst hpr; exact hpart_adj (hu_mem r₂.1)
          (congrArg Sigma.fst (φ.symm_apply_apply ⟨r₂.1, ⟨0, hb1⟩⟩))
          (f r₂) (hf_ex r₂).choose_spec (fun h ↦ hrne (Subtype.ext h)) y (hfeq ▸ hw)
      · exact hpart_adj (hu_mem r₁.1) (congrArg Sigma.fst (φ.symm_apply_apply ⟨r₁.1, ⟨0, hb1⟩⟩))
          r₀ (hf_ex r₁).choose_spec hpr y hw
    let S : Fin k → Finset V := fun p ↦ if p = p₀ then A i else if p = r₁.1 then A r₀
      else Finset.univ.image fun y : Fin b ↦ (φ ⟨p, y⟩).1.1
    have hS_mem {p : Fin k} {u : V} : u ∈ S p ↔ (p = p₀ ∧ u ∈ A i) ∨
        (p ≠ p₀ ∧ p = r₁.1 ∧ u ∈ A r₀) ∨
        (p ≠ p₀ ∧ p ≠ r₁.1 ∧ ∃ y : Fin b, (φ ⟨p, y⟩).1.1 = u) := by
      by_cases h1 : p = p₀ <;> by_cases h2 : p = r₁.1 <;> simp [S, h1, h2, hr₁p]
    have hdu {j p} {y} (h : (φ ⟨p, y⟩).1.1 ∈ A j) : False :=
      (φ ⟨p, y⟩).1.2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩)
    refine not_free_completeMultipartiteGraph_one_const_of_sets (u_of r₁.1).1 S (fun p h ↦ ?_)
      (fun p₁ p₂ hp12 ↦ Finset.disjoint_left.mpr fun u hu1 hu2 ↦ ?_) (fun p ↦ ?_)
      (fun p u hu ↦ ?_) (fun p₁ p₂ hp12 u hu w hw ↦ ?_) hfree
    · rcases hS_mem.mp h with ⟨_, hu⟩ | ⟨_, _, hu⟩ | ⟨_, h2, y, hEq⟩
      all_goals first
        | exact (u_of r₁.1).2 (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hu⟩)
        | exact h2 (congrArg Sigma.fst (φ.injective (Subtype.ext (Subtype.ext hEq))))
    · rcases hS_mem.mp hu1 with ⟨hp1, h1⟩ | ⟨_, hp1, h1⟩ | ⟨_, _, y₁, rfl⟩ <;>
        rcases hS_mem.mp hu2 with ⟨hp2, h2⟩ | ⟨_, hp2, h2⟩ | ⟨_, _, y₂, h2⟩
      all_goals first
        | exact hp12 (hp1.trans hp2.symm)
        | exact Finset.disjoint_left.mp (hA_disj hr₀_ne.symm) h1 h2
        | exact Finset.disjoint_left.mp (hA_disj hr₀_ne) h1 h2
        | exact hdu (h2 ▸ h1)
        | exact hdu h2
        | exact hp12 (Sigma.ext_iff.mp (φ.injective (Subtype.ext (Subtype.ext h2)))).1.symm
    · by_cases hp1 : p = p₀
      · simp only [S, hp1, ↓reduceIte, hA_card i]; omega
      · by_cases hp2 : p = r₁.1
        · simp only [S, hp2, hr₁p, ↓reduceIte, hA_card r₀]; omega
        · simp only [S, hp1, hp2, ↓reduceIte]
          rw [Finset.card_image_of_injective _ fun _ _ hEq ↦
            eq_of_heq (Sigma.ext_iff.mp (φ.injective (Subtype.ext (Subtype.ext hEq)))).2,
            Finset.card_univ, Fintype.card_fin]; omega
    · rcases hS_mem.mp hu with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h2, y, rfl⟩
      · exact (hAi_adj hr₁p ⟨0, hb1⟩ h).symm
      · exact (hAr₀_adj hr₁p ⟨0, hb1⟩ h).symm
      · exact K.adj_sub (φ.map_rel_iff.mpr fun h ↦ h2 h.symm)
    · rcases hS_mem.mp hu with ⟨h1, huA⟩ | ⟨_, h1, huA⟩ | ⟨hp1, _, y₁, rfl⟩ <;>
        rcases hS_mem.mp hw with ⟨h2, hwA⟩ | ⟨_, h2, hwA⟩ | ⟨hp2, _, y₂, rfl⟩
      all_goals first
        | exact absurd (h1.trans h2.symm) hp12
        | exact hA_adj i r₀ hr₀_ne.symm u huA w hwA
        | exact hA_adj r₀ i hr₀_ne u huA w hwA
        | exact hAi_adj hp2 y₂ huA
        | exact hAr₀_adj hp2 y₂ huA
        | exact (hAi_adj hp1 y₁ hwA).symm
        | exact (hAr₀_adj hp1 y₁ hwA).symm
        | exact K.adj_sub (φ.map_rel_iff.mpr hp12)

/-- `Claim L411-417`: there exists `δ > 0` (depending only on `k, a, b`) such that for any `ε > 0`
and sufficiently large `n`:
1. Every `v ∉ biUnion A` lies in `replaceablePart G A b δ i` (`B_i`) for some `i : Fin k`;
2. Every `v ∈ B_i` has `< a` neighbors in `A i` (`L409`);
3. At most `ε * n` vertices of `B_i` fail full adjacency to some `A j` (`j ≠ i`). -/
theorem compl_claim_all_but_littleO_adj {k a b : ℕ} (hk : 2 ≤ k) (ha : 1 ≤ a) (hb : 2 * a - 2 < b) :
    let H := completeMultipartiteGraph (fun _ : Fin k ↦ Fin b)
    let F := completeMultipartiteGraph (fun i : Fin (k + 1) ↦ Fin (if i = 0 then 1 else a))
    let c := 2 * a - 1
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ hn : 1 ≤ n,
      ∀ (G : SimpleGraph (Fin n)), F.Free G →
        (∀ v : Fin n,
          copyCountIntersecting H (turanGraph n k) {⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩} ≤
            copyCountIntersecting H G {v}) →
        ∀ (A : Fin k → Finset (Fin n)), (Pairwise fun i j ↦ Disjoint (A i) (A j)) →
          (∀ i : Fin k, (A i).card = c) →
          (∀ i j : Fin k, i ≠ j → ∀ u ∈ A i, ∀ v ∈ A j, G.Adj u v) →
          copyCountIntersecting H (turanGraph n k) (turanFirstBlock n k c) ≤
            copyCountIntersecting H G (Finset.univ.biUnion A) →
          (∀ v : Fin n, v ∉ Finset.univ.biUnion A → ∃ i : Fin k, v ∈ replaceablePart G A b δ i) ∧
          (∀ i : Fin k, ∀ v ∈ replaceablePart G A b δ i,
            Nat.card {u : Fin n // u ∈ A i ∧ G.Adj v u} < a) ∧
          (∀ i : Fin k, (Nat.card {v : Fin n // v ∈ replaceablePart G A b δ i ∧
              ∃ j : Fin k, j ≠ i ∧ ∃ u ∈ A j, ¬ G.Adj v u} : ℝ) ≤ ε * (n : ℝ)) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hb1 : 1 ≤ b := by omega
  let c := 2 * a - 1
  obtain ⟨c_low, hc_low, hlow_ev⟩ :=
    exists_pos_mul_pow_le_copyCountIntersecting_turanGraph_last (b := b) hk1 hb1
  let δ : ℝ := c_low / (4 * (k : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hkb_pos : (0 : ℝ) < ((k * b : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hk1 hb1
  let C_hit : ℕ := (k * b) ^ 2 * 1 * (k * c); refine ⟨δ, hδ_pos, fun {ε} hε ↦ ?_⟩
  let ε₂ : ℝ := (ε * δ) / ((k * b : ℕ) : ℝ)
  filter_upwards [hlow_ev, compl_claim_nice hk ha hb (ε := c_low / 4) (by positivity),
    eventually_mul_pow_pred_le C_hit (by positivity : 0 < c_low / 2) (by nlinarith : 2 ≤ k * b),
    compl_claim_nice hk ha hb (ε := ε₂) (by positivity)] with
    n hN_low hN_cov_nice hN_hit hN_bad_nice hn G hfree hmin A hAd hAc hAa hNI
  let H := complTarget k b; let H₀ := complSmaller k b; let U' := Finset.univ.biUnion A
  let G' := G.induce (U' : Set (Fin n))ᶜ
  have hU'_card : U'.card = k * c := card_biUnion_const hAd hAc
  let NiceAt (i : Fin k) (v : Fin n) (hv : v ∉ U') := {K : G'.Subgraph // Nonempty (H ≃g K.coe) ∧
    (⟨v, hv⟩ : ↥((U' : Set (Fin n))ᶜ)) ∈ K.verts ∧
    IsNiceCopyOfSubOneFor b G A i (subgraphDeleteVert K ⟨v, hv⟩)}
  have hcov : ∀ v : Fin n, v ∉ U' → ∃ i : Fin k, v ∈ replaceablePart G A b δ i := by
    intro v hv; let v' : ↥((U' : Set (Fin n))ᶜ) := ⟨v, hv⟩
    let AllV := {K : G.Subgraph // Nonempty (H ≃g K.coe) ∧ (K.verts ∩ ({v} : Set (Fin n))).Nonempty}
    let pHit (K : AllV) : Prop := (K.1.verts ∩ (U' : Set (Fin n))).Nonempty
    let HitU' := {K : AllV // pHit K}; let InG' := {K : AllV // ¬ pHit K}
    let CopiesV := {K : G'.Subgraph // Nonempty (H ≃g K.coe) ∧ v' ∈ K.verts}
    let pNiceV (K : CopiesV) : Prop := IsNiceCopyOfSubOne b G A (subgraphDeleteVert K.1 v')
    let NiceV := {K : CopiesV // pNiceV K}; let BadV := {K : CopiesV // ¬ pNiceV K}
    have hHit_le : Nat.card HitU' ≤ C_hit * n ^ (k * b - 2) := by
      let P1 (K : G.Subgraph) : Prop :=
        (K.verts ∩ ({v} : Set (Fin n))).Nonempty ∧ (K.verts ∩ (U' : Set (Fin n))).Nonempty
      refine (Nat.card_le_card_of_injective (fun K : HitU' ↦ (⟨K.1.1, K.1.2.1, K.1.2.2, K.2⟩ :
          {K : G.Subgraph // Nonempty (complTarget k b ≃g K.coe) ∧ P1 K}))
        fun _ _ h ↦ Subtype.ext (Subtype.ext (by injection h))).trans ?_
      simpa [Finset.card_singleton, hU'_card, Fintype.card_fin, C_hit] using
        card_complTarget_pair_in_finset_le G k b {v} U' P1
          fun K _ ⟨⟨_, hK, hxv⟩, ⟨u, huK, huU⟩⟩ ↦ ⟨v, (Set.mem_singleton_iff.mp hxv) ▸ hK,
            u, huK, fun h ↦ hv (h ▸ huU), Finset.mem_singleton_self _, huU⟩
    have hInG'_le : Nat.card InG' ≤ Nat.card CopiesV := by
      let toG' : InG' → CopiesV := fun K ↦
        let K' : G'.Subgraph := induceSubgraphCompl K.1.1
        let e : K.1.1.coe ≃g K'.coe := ⟨⟨fun x ↦ ⟨⟨x.1, fun hxU ↦ K.2 ⟨x.1, x.2, hxU⟩⟩, x.2⟩,
          fun y ↦ ⟨y.1.1, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
        ⟨K', K.1.2.1.map fun φ ↦ e.comp φ, by
          obtain ⟨u, huK, hEq⟩ := K.1.2.2; change v ∈ K.1.1.verts
          exact (Set.mem_singleton_iff.mp hEq) ▸ huK⟩
      exact Nat.card_le_card_of_injective toG' fun K₁ K₂ hEq ↦ Subtype.ext (Subtype.ext
        (induceSubgraphCompl_eq (fun x hx hxU ↦ K₁.2 ⟨x, hx, hxU⟩)
          (fun x hx hxU ↦ K₂.2 ⟨x, hx, hxU⟩) (congrArg Subtype.val hEq)))
    have hBad_le : Nat.card BadV ≤
        Nat.card {K₀ : G'.Subgraph // Nonempty (H₀ ≃g K₀.coe) ∧ ¬ IsNiceCopyOfSubOne b G A K₀} :=
      Nat.card_le_card_of_injective (fun K : BadV ↦ ⟨subgraphDeleteVert K.1.1 v',
          ⟨subgraphDeleteVertIsoOfIso hk1 K.1.2.2 K.1.2.1.some⟩, K.2⟩)
        fun K₁ K₂ hEq ↦ Subtype.ext (Subtype.ext (eq_of_subgraphDeleteVert_eq hk1 hb1 K₁.1.2.2
          K₂.1.2.2 K₁.1.2.1.some K₂.1.2.1.some (congrArg Subtype.val hEq)))
    have hNice_ge : (c_low / 4) * (n : ℝ) ^ (k * b - 1) ≤ (Nat.card NiceV : ℝ) := by
      have hmin_nat : copyCountIntersecting H (turanGraph n k)
          {⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩} ≤
          Nat.card HitU' + Nat.card NiceV + Nat.card BadV := calc
        _ ≤ copyCountIntersecting H G {v} := hmin v
        _ = Nat.card HitU' + Nat.card InG' := by
              rw [copyCountIntersecting_def, copyCountIntersectingSet_def, Finset.coe_singleton]
              exact natCard_split pHit
        _ ≤ Nat.card HitU' + Nat.card NiceV + Nat.card BadV := by
              rw [add_assoc, ← natCard_split pNiceV]; exact Nat.add_le_add_left hInG'_le _
      have hhit_r := (by exact_mod_cast hHit_le : (Nat.card HitU' : ℝ) ≤
        (C_hit : ℝ) * (n : ℝ) ^ (k * b - 2)).trans hN_hit
      have hbad_r := (by exact_mod_cast hBad_le : (Nat.card BadV : ℝ) ≤ _).trans
        (hN_cov_nice G hfree A hAd hAc hAa hNI)
      linarith [(hN_low hn).trans (by exact_mod_cast hmin_nat : (copyCountIntersecting H
        (turanGraph n k) {⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩} : ℝ) ≤
        (Nat.card HitU' : ℝ) + (Nat.card NiceV : ℝ) + (Nat.card BadV : ℝ))]
    have hsum_ge : (Nat.card NiceV : ℝ) ≤ ∑ i : Fin k, (Nat.card (NiceAt i v hv) : ℝ) := by
      exact_mod_cast (show Nat.card NiceV ≤ ∑ i : Fin k, Nat.card (NiceAt i v hv) by
        rw [← Nat.card_sigma]; exact Nat.card_le_card_of_injective
          (fun K : NiceV ↦ ⟨K.2.choose, K.1.1, K.1.2.1, K.1.2.2, K.2.choose_spec⟩)
          fun _ _ hEq ↦ Subtype.ext (Subtype.ext
            (congrArg (fun p : Σ i, NiceAt i v hv ↦ p.2.1) hEq)))
    by_contra hnone; push Not at hnone; have : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
    have hlt : ∑ i : Fin k, (Nat.card (NiceAt i v hv) : ℝ) <
        ∑ _i : Fin k, δ * (n : ℝ) ^ (k * b - 1) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ by
        by_contra! hge; exact hnone i ((mem_replaceablePart_iff G A b δ i v).mpr
          ⟨hv, by simpa [Fintype.card_fin, Nat.card_eq_fintype_card] using hge⟩)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show (k : ℝ) * (δ * (n : ℝ) ^ (k * b - 1)) = (c_low / 4) * (n : ℝ) ^ (k * b - 1) by
        dsimp only [δ]; field_simp] at hlt
    linarith
  have hdeg_lt : ∀ i : Fin k, ∀ v ∈ replaceablePart G A b δ i,
      Nat.card {u : Fin n // u ∈ A i ∧ G.Adj v u} < a := by
    intro i v hv_rep; obtain ⟨hvU, hcnt⟩ := (mem_replaceablePart_iff G A b δ i v).mp hv_rep
    have hn_pos : (0 : ℝ) < δ * (n : ℝ) ^ (k * b - 1) := by positivity
    have hpos : 0 < Nat.card (NiceAt i v hvU) := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, Nat.cast_zero, Fintype.card_fin] at hcnt; linarith
    obtain ⟨⟨K, hK, hvK, hnice⟩⟩ := Nat.card_pos_iff.mp hpos |>.1; by_contra! hge
    let φ := hK.some; let ψ := subgraphDeleteVertIsoOfIso hk1 hvK φ
    exact not_free_complSmaller_of_set hk (by omega) hfree ψ v
      (Finset.univ.filter fun u ↦ u ∈ A i ∧ G.Adj v u)
      (fun h ↦ G.loopless.irrefl v (Finset.mem_filter.mp h).2.2)
      (by simpa [Fintype.card_subtype, Nat.card_eq_fintype_card] using hge)
      (fun u hu ↦ (Finset.mem_filter.mp hu).2.2)
      (fun r _ y ↦ ⟨fun h ↦ (ψ ⟨r, y⟩).2.2 (Subtype.ext h), fun h ↦ (ψ ⟨r, y⟩).1.2
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩)⟩)
      (fun r hr y ↦ K.adj_sub ((subgraphDeleteVertIsoOfIso_adj_iff hb1 hvK φ ψ (ψ ⟨r, y⟩)).mpr
        (by simp only [RelIso.symm_apply_apply]; exact hr)))
      (fun u hu r hr y ↦ (isNiceCopyOfSubOneFor_iff_of_iso G A i ψ).mp hnice r hr y u
        (Finset.mem_filter.mp hu).2.1)
  refine ⟨hcov, hdeg_lt, fun i ↦ ?_⟩
  let S_bad := {v : Fin n // v ∈ replaceablePart G A b δ i ∧
    ∃ j : Fin k, j ≠ i ∧ ∃ u ∈ A j, ¬ G.Adj v u}
  let Pairs := Σ v : S_bad, NiceAt i v.1 ((mem_replaceablePart_iff G A b δ i v.1).mp v.2.1).choose
  have hPairs_ge : (Nat.card S_bad : ℝ) * (δ * (n : ℝ) ^ (k * b - 1)) ≤ (Nat.card Pairs : ℝ) := by
    rw [Nat.card_sigma, Nat.cast_sum, Nat.card_eq_fintype_card, ← nsmul_eq_mul,
      ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v _ ↦ by
      simpa [Fintype.card_fin] using ((mem_replaceablePart_iff G A b δ i v.1).mp v.2.1).choose_spec
  let NonNiceH₀ := {K₀ : G'.Subgraph // Nonempty (H₀ ≃g K₀.coe) ∧ ¬ IsNiceCopyOfSubOne b G A K₀}
  let Cod := NonNiceH₀ × Fin n × (Σ r : Fin k, Fin (if r.val = 0 then b - 1 else b))
  have hBad_ex : ∀ p : Pairs, ∃ u_r ∈ p.2.1.verts,
      u_r ≠ ⟨p.1.1, ((mem_replaceablePart_iff G A b δ i p.1.1).mp p.1.2.1).choose⟩ ∧
      ¬ IsNiceCopyOfSubOne b G A (subgraphDeleteVert p.2.1 u_r) := fun ⟨v, ⟨K, hK, hvK, hnice⟩⟩ ↦
    replaceablePart_bad_in_copy hk ha hb G hfree A hAd hAc hAa i
      ((mem_replaceablePart_iff G A b δ i v.1).mp v.2.1).choose
      (hdeg_lt i v.1 v.2.1) v.2.2 hK hvK hnice
  let toCod : Pairs → Cod := fun p ↦
    let u_r := (hBad_ex p).choose; let hu := (hBad_ex p).choose_spec
    let X : NonNiceH₀ := ⟨subgraphDeleteVert p.2.1 u_r,
      ⟨subgraphDeleteVertIsoOfIso hk1 hu.1 p.2.2.1.some⟩, hu.2.2⟩
    (X, u_r.1, X.2.1.some.symm ⟨⟨p.1.1, _⟩, ⟨p.2.2.2.1, hu.2.1.symm⟩⟩)
  have htoCod_inj : Function.Injective toCod := by
    rintro ⟨v₁, ⟨K₁, hK₁, hvK₁, hnice₁⟩⟩ ⟨v₂, ⟨K₂, hK₂, hvK₂, hnice₂⟩⟩ hEq
    have hv_eq : v₁ = v₂ := Subtype.ext (by
      simpa [toCod] using congrArg (fun p : Cod ↦ (p.1.2.1.some p.2.2).1.1) hEq)
    subst hv_eq; let p₁ : Pairs := ⟨v₁, ⟨K₁, hK₁, hvK₁, hnice₁⟩⟩
    let p₂ : Pairs := ⟨v₁, ⟨K₂, hK₂, hvK₂, hnice₂⟩⟩
    have hu : (hBad_ex p₁).choose = (hBad_ex p₂).choose :=
      Subtype.ext (congrArg (fun p : Cod ↦ p.2.1) hEq)
    have hdel : subgraphDeleteVert K₁ (hBad_ex p₁).choose =
        subgraphDeleteVert K₂ (hBad_ex p₁).choose := by
      have h0 := congrArg (fun p : Cod ↦ p.1.1) hEq
      dsimp only [toCod] at h0; rwa [← hu] at h0
    have hK_eq := eq_of_subgraphDeleteVert_eq hk1 hb1 (hBad_ex p₁).choose_spec.1
      (hu ▸ (hBad_ex p₂).choose_spec.1) hK₁.some hK₂.some hdel
    subst hK_eq; rfl
  have hPairs_le : Nat.card Pairs ≤ Nat.card NonNiceH₀ * n * (k * b) := by
    refine (Nat.card_le_card_of_injective toCod htoCod_inj).trans ?_
    rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin n),
      Nat.card_eq_fintype_card (α := Σ r : Fin k, Fin (if r.val = 0 then b - 1 else b)),
      Fintype.card_fin, card_complSmaller_eq hk1 hb1, ← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hcomb : (Nat.card S_bad : ℝ) * (δ * (n : ℝ) ^ (k * b - 1)) ≤
      ε * (n : ℝ) * (δ * (n : ℝ) ^ (k * b - 1)) := calc
    _ ≤ (Nat.card Pairs : ℝ) := hPairs_ge
    _ ≤ (Nat.card NonNiceH₀ : ℝ) * (n : ℝ) * ((k * b : ℕ) : ℝ) := by exact_mod_cast hPairs_le
    _ ≤ (ε₂ * (n : ℝ) ^ (k * b - 1)) * (n : ℝ) * ((k * b : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (hN_bad_nice G hfree A hAd hAc hAa hNI) (by positivity)) (by positivity)
    _ = ε * (n : ℝ) * (δ * (n : ℝ) ^ (k * b - 1)) := by dsimp only [ε₂]; field_simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact le_of_mul_le_mul_right hcomb (by positivity)

end Papers.arxiv_2012_12646
