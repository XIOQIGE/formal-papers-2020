module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Ihringer, "Switching for Small
   Strongly Regular Graphs", arXiv:2012.08390 (source file paper_all_srgs_v16.tex, 2022 revision),
   https://arxiv.org/abs/2012.08390. Original paper copyright (c) 2020-2022 the author(s),
   licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Godsil–McKay and Wang–Qiu–Hu Graph Switchings

Formalization of Godsil–McKay (GM) switching (Theorem 1 and Section 2.1) and
Wang–Qiu–Hu (WQH) switching (Theorem 2 and Section 2.2) from Sections 1 and 2
of Ferdinand Ihringer, *Switching for Small Strongly Regular Graphs*.

## Main declarations

- **Godsil–McKay switching**: `gmSwitch`, `gmSwitch_adj`, `IsGMValid`, `isGMValid_def`,
  `gmSwitch_ne_self_iff`, `gmOrthogonalMatrix`, `gmOrthogonalMatrix_apply`,
  `gmOrthogonalMatrix_isSymm`, `gmOrthogonalMatrix_mul_self`,
  `gmOrthogonalMatrix_conj_adjMatrix`, `gm_switching_areCospectral`.
- **Wang–Qiu–Hu switching**: `wqhSwitch`, `wqhSwitch_adj`, `IsWQHValid`, `isWQHValid_def`,
  `isWQHValid_iff_bipartiteRegular`, `wqhSwitch_ne_self_iff`, `wqhOrthogonalMatrix`,
  `wqhOrthogonalMatrix_apply`, `wqhOrthogonalMatrix_isSymm`, `wqhOrthogonalMatrix_mul_self`,
  `wqhOrthogonalMatrix_conj_adjMatrix`, `wqh_switching_areCospectral`.
-/

@[expose] public section

namespace Papers.arxiv_2012_08390

open scoped Matrix

section FinsetHelpers

variable {V : Type*} [DecidableEq V]

private lemma inter_eq_self_of_inter_union_eq {N A B : Finset V} (h : N ∩ (A ∪ B) = A) :
    N ∩ A = A := by
  calc N ∩ A = (N ∩ (A ∪ B)) ∩ A := by
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.subset_union_left]
    _ = A := by rw [h, Finset.inter_self]

private lemma inter_eq_empty_of_inter_union_eq {N A B : Finset V} (hdisj : Disjoint A B)
    (h : N ∩ (A ∪ B) = A) : N ∩ B = ∅ := by
  calc N ∩ B = (N ∩ (A ∪ B)) ∩ B := by
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.subset_union_right]
    _ = ∅ := by rw [h, Finset.disjoint_iff_inter_eq_empty.mp hdisj]

end FinsetHelpers

section GraphHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma degree_induce_eq_card_inter_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {x : V} (hx : x ∈ S) :
    (G.induce (S : Set V)).degree ⟨x, hx⟩ = (G.neighborFinset x ∩ S).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (y : (S : Set V)) _ ↦ y.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj, Function.Embedding.coe_subtype]
      at hy
    exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x y.1).mpr hy, y.2⟩
  · intro y hy; rcases Finset.mem_inter.mp hy with ⟨hyG, hyS⟩
    refine ⟨⟨y, hyS⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj, Function.Embedding.coe_subtype]
    exact (SimpleGraph.mem_neighborFinset G x y).mp hyG

private lemma isRegularOfDegree_induce_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (r : ℕ) :
    (G.induce (S : Set V)).IsRegularOfDegree r ↔ ∀ x ∈ S, (G.neighborFinset x ∩ S).card = r :=
  ⟨fun h x hx ↦ by rw [← degree_induce_eq_card_inter_neighborFinset G S hx]; exact h ⟨x, hx⟩,
   fun h ⟨x, hx⟩ ↦ by rw [degree_induce_eq_card_inter_neighborFinset G S hx]; exact h x hx⟩

private lemma sum_adjMatrix_real_eq_card_inter (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (x : V) :
    ∑ y ∈ S, (G.adjMatrix ℝ) x y = ((G.neighborFinset x ∩ S).card : ℝ) := by
  simp only [SimpleGraph.adjMatrix_apply, Finset.sum_boole]; congr 2; ext y; simp [and_comm]

private lemma sum_adjMatrix_real_left_eq_card_inter (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) :
    ∑ x ∈ S, (G.adjMatrix ℝ) x v = ((G.neighborFinset v ∩ S).card : ℝ) := by
  simp_rw [show ∀ x, (G.adjMatrix ℝ) x v = (G.adjMatrix ℝ) v x from fun x ↦ by
    simp [SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]]
  exact sum_adjMatrix_real_eq_card_inter G S v

private lemma areCospectral_of_orthog_conj {G H : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (Q : Matrix V V ℝ) (hQQ : Q * Q = 1)
    (hconj : Q * G.adjMatrix ℝ * Q = H.adjMatrix ℝ) : G.AreCospectral H := by
  rw [SimpleGraph.areCospectral_def, ← hconj, Matrix.charpoly_mul_comm (Q * G.adjMatrix ℝ) Q,
    ← Matrix.mul_assoc, hQQ, Matrix.one_mul]

end GraphHelpers

/-! ### 1. Godsil–McKay (GM) Switching -/

section GodsilMcKayMatrix

variable {V : Type*} [DecidableEq V]

/-- The symmetric orthogonal involution matrix associated with Godsil–McKay switching on `C`:
`Q = diag((2 / |C|) J - I, I)`. -/
noncomputable def gmOrthogonalMatrix (C : Finset V) : Matrix V V ℝ :=
  Matrix.of fun u v ↦
    if u ∈ C ∧ v ∈ C then (2 : ℝ) / (C.card : ℝ) - (if u = v then 1 else 0)
    else if u ∉ C ∧ v ∉ C then (if u = v then 1 else 0)
    else 0

/-- Entry formula for `gmOrthogonalMatrix`. -/
@[simp]
theorem gmOrthogonalMatrix_apply (C : Finset V) (u v : V) :
    gmOrthogonalMatrix C u v =
      if u ∈ C ∧ v ∈ C then (2 : ℝ) / (C.card : ℝ) - (if u = v then 1 else 0)
      else if u ∉ C ∧ v ∉ C then (if u = v then 1 else 0)
      else 0 := rfl

/-- `gmOrthogonalMatrix C` is symmetric. -/
theorem gmOrthogonalMatrix_isSymm (C : Finset V) : (gmOrthogonalMatrix C).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, gmOrthogonalMatrix_apply]
  by_cases hu : u ∈ C <;> by_cases hv : v ∈ C <;> simp [hu, hv, eq_comm]

end GodsilMcKayMatrix

section GodsilMcKay

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Godsil–McKay (GM) switched graph of `G` with respect to a vertex subset `C`. Adjacency
between `u ∈ C` and `d ∉ C` is toggled precisely when `d` has `|C| / 2` neighbors in `C`
(expressed without integer floor division as `2 * |N(d) ∩ C| = |C|`). -/
def gmSwitch (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧
    if (u ∈ C ↔ v ∈ C) then G.Adj u v
    else if 2 * (G.neighborFinset (if u ∈ C then v else u) ∩ C).card = C.card then ¬G.Adj u v
    else G.Adj u v
  symm := ⟨fun u v ⟨hne, hadj⟩ ↦ by
    refine ⟨hne.symm, ?_⟩
    by_cases hiff : u ∈ C ↔ v ∈ C
    · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hiff))] at hadj
      rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hiff.symm))]
      exact hadj.symm
    · have hiff' : ¬(v ∈ C ↔ u ∈ C) := fun h ↦ hiff h.symm
      rw [ite_eq_right_iff.mpr (fun hp ↦ False.elim (hiff hp))] at hadj
      rw [ite_eq_right_iff.mpr (fun hp ↦ False.elim (hiff' hp))]
      have hd : (if u ∈ C then v else u) = (if v ∈ C then u else v) := by
        by_cases hu : u ∈ C <;> by_cases hv : v ∈ C <;> simp_all
      rw [hd] at hadj
      by_cases hcard : 2 * (G.neighborFinset (if v ∈ C then u else v) ∩ C).card = C.card
      · simp only [hcard, ↓reduceIte] at hadj ⊢; exact fun hvu ↦ hadj hvu.symm
      · simp only [hcard, ↓reduceIte] at hadj ⊢; exact hadj.symm⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelGmSwitchAdj (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    DecidableRel (gmSwitch G C).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Definitional adjacency characterization of `gmSwitch`. -/
theorem gmSwitch_adj (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (u v : V) :
    (gmSwitch G C).Adj u v ↔ u ≠ v ∧ if (u ∈ C ↔ v ∈ C) then G.Adj u v
      else if 2 * (G.neighborFinset (if u ∈ C then v else u) ∩ C).card = C.card then ¬G.Adj u v
      else G.Adj u v := Iff.rfl

private lemma gmSwitch_adj_of_mem_of_notMem (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V)
    {u v : V} (hu : u ∈ C) (hv : v ∉ C) :
    (gmSwitch G C).Adj u v ↔
      if 2 * (G.neighborFinset v ∩ C).card = C.card then ¬G.Adj u v else G.Adj u v := by
  have hne : u ≠ v := fun h ↦ hv (h ▸ hu)
  have hiff : ¬(u ∈ C ↔ v ∈ C) := fun h ↦ hv (h.mp hu)
  rw [gmSwitch_adj, ite_eq_right_iff.mpr (fun hp ↦ False.elim (hiff hp)),
    ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hu))]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hne, h⟩⟩

/-- A subset `C` is valid for Godsil–McKay switching on `G` if `G[C]` is regular and every
vertex outside `C` has `0`, `|C| / 2`, or `|C|` neighbors in `C`. -/
def IsGMValid (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) : Prop :=
  (∃ r, (G.induce (C : Set V)).IsRegularOfDegree r) ∧
    ∀ x ∉ C, (G.neighborFinset x ∩ C).card = 0 ∨
      2 * (G.neighborFinset x ∩ C).card = C.card ∨ (G.neighborFinset x ∩ C).card = C.card

/-- Definitional expansion of `IsGMValid`. -/
theorem isGMValid_def (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    IsGMValid G C ↔ (∃ r, (G.induce (C : Set V)).IsRegularOfDegree r) ∧
      ∀ x ∉ C, (G.neighborFinset x ∩ C).card = 0 ∨
        2 * (G.neighborFinset x ∩ C).card = C.card ∨ (G.neighborFinset x ∩ C).card = C.card :=
  Iff.rfl

/-- Section 2.1 condition `(C)`: for a nonempty subset `C`, GM switching changes `G` if and only
if some vertex outside `C` has `|C| / 2` neighbors in `C`. -/
theorem gmSwitch_ne_self_iff (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V)
    (hC : C.Nonempty) :
    gmSwitch G C ≠ G ↔ ∃ x ∉ C, 2 * (G.neighborFinset x ∩ C).card = C.card := by
  constructor
  · intro hne; by_contra! hall; apply hne; ext u v
    by_cases hiff : u ∈ C ↔ v ∈ C
    · rw [gmSwitch_adj, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hiff))]
      exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨h'.ne, h'⟩⟩
    · by_cases hu : u ∈ C
      · have hv : v ∉ C := fun hv ↦ hiff ⟨fun _ ↦ hv, fun _ ↦ hu⟩
        rw [gmSwitch_adj_of_mem_of_notMem G C hu hv]; simp [hall v hv]
      · have hv : v ∈ C := by
          by_contra hv; exact hiff ⟨fun h ↦ False.elim (hu h), fun h ↦ False.elim (hv h)⟩
        rw [SimpleGraph.adj_comm, gmSwitch_adj_of_mem_of_notMem G C hv hu, SimpleGraph.adj_comm]
        simp [hall u hu]
  · rintro ⟨x, hx, hcard⟩ heq; rcases hC with ⟨y, hy⟩
    have hadj : (gmSwitch G C).Adj y x ↔ G.Adj y x := by rw [heq]
    rw [gmSwitch_adj_of_mem_of_notMem G C hy hx] at hadj
    simp only [hcard, ↓reduceIte] at hadj; exact iff_not_self hadj.symm

private lemma gmOrthogonalMatrix_mulVec_of_mem {C : Finset V} (f : V → ℝ) {u : V} (hu : u ∈ C) :
    (gmOrthogonalMatrix C *ᵥ f) u = (2 : ℝ) / (C.card : ℝ) * (∑ x ∈ C, f x) - f u := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ C) (fun x _ hx ↦ by simp [hu, hx])]
  have hsub : ∀ x ∈ C, gmOrthogonalMatrix C u x * f x =
      (2 : ℝ) / (C.card : ℝ) * f x - (if u = x then f x else 0) := fun x hx ↦ by
    simp only [gmOrthogonalMatrix_apply, hu, hx, and_self, ↓reduceIte]; split_ifs <;> ring
  rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq C u f]
  simp [hu]

private lemma gmOrthogonalMatrix_mulVec_of_notMem {C : Finset V} (f : V → ℝ) {u : V} (hu : u ∉ C) :
    (gmOrthogonalMatrix C *ᵥ f) u = f u := by
  simp only [Matrix.mulVec, dotProduct]
  have hsingle : ∀ x ∈ (Finset.univ : Finset V),
      gmOrthogonalMatrix C u x * f x = if u = x then f x else 0 := fun x _ ↦ by
    by_cases hx : x ∈ C
    · simp [hu, hx, show u ≠ x from fun h ↦ hu (h ▸ hx)]
    · by_cases hux : u = x <;> simp [hu, hx, hux]
  rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq Finset.univ u f]
  simp

/-- `gmOrthogonalMatrix C` is an involution (`Q * Q = 1`), hence orthogonal. -/
theorem gmOrthogonalMatrix_mul_self (C : Finset V) :
    gmOrthogonalMatrix C * gmOrthogonalMatrix C = 1 := by
  ext u v
  change (gmOrthogonalMatrix C *ᵥ fun x ↦ gmOrthogonalMatrix C x v) u = (1 : Matrix V V ℝ) u v
  rw [Matrix.one_apply]
  by_cases hv : v ∈ C
  · have hc : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨v, hv⟩)
    have hsum : (∑ x ∈ C, gmOrthogonalMatrix C x v) = 1 := by
      have hcongr : ∀ x ∈ C, gmOrthogonalMatrix C x v =
          (2 : ℝ) / (C.card : ℝ) - (if x = v then 1 else 0) := fun x hx ↦ by simp [hx, hv]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_ite_eq' C v (fun _ ↦ (1 : ℝ))]
      simp only [hv, ↓reduceIte]; field_simp [hc]; ring
    by_cases hu : u ∈ C
    · rw [gmOrthogonalMatrix_mulVec_of_mem _ hu, hsum]
      simp only [gmOrthogonalMatrix_apply, hu, hv, and_self, ↓reduceIte]; field_simp [hc]; ring
    · rw [gmOrthogonalMatrix_mulVec_of_notMem _ hu]
      simp [hu, hv, show u ≠ v from fun h ↦ hu (h ▸ hv)]
  · by_cases hu : u ∈ C
    · have hsum : (∑ x ∈ C, gmOrthogonalMatrix C x v) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by simp [hx, hv]
      rw [gmOrthogonalMatrix_mulVec_of_mem _ hu, hsum]
      simp [hu, hv, show u ≠ v from fun h ↦ hv (h ▸ hu)]
    · rw [gmOrthogonalMatrix_mulVec_of_notMem _ hu]
      simp [hu, hv]

/-- Matrix conjugation identity for GM switching: `Q * A(G) * Q = A(gmSwitch G C)`. -/
theorem gmOrthogonalMatrix_conj_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hvalid : IsGMValid G C) :
    gmOrthogonalMatrix C * G.adjMatrix ℝ * gmOrthogonalMatrix C = (gmSwitch G C).adjMatrix ℝ := by
  rcases hvalid with ⟨⟨r, hreg⟩, hdeg⟩
  rw [isRegularOfDegree_induce_iff] at hreg
  have h_same_side : ∀ {u v : V}, (u ∈ C ↔ v ∈ C) → ((gmSwitch G C).Adj u v ↔ G.Adj u v) := by
    intro u v h
    rw [gmSwitch_adj, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h))]
    exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨h'.ne, h'⟩⟩
  have hsymm := gmOrthogonalMatrix_isSymm C
  have houter : ∀ u v, (gmOrthogonalMatrix C * G.adjMatrix ℝ * gmOrthogonalMatrix C) u v =
      (gmOrthogonalMatrix C *ᵥ fun x ↦
        (gmOrthogonalMatrix C *ᵥ fun y ↦ G.adjMatrix ℝ x y) v) u := by
    intro u v; simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hsymm.apply v y]; ring
  have h_in_out : ∀ {u v : V}, u ∈ C → v ∉ C →
      (gmOrthogonalMatrix C *ᵥ fun x ↦
        (gmOrthogonalMatrix C *ᵥ fun y ↦ G.adjMatrix ℝ x y) v) u =
      (gmSwitch G C).adjMatrix ℝ u v := by
    intro u v hu hv
    have hc : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨u, hu⟩)
    simp_rw [fun x ↦ gmOrthogonalMatrix_mulVec_of_notMem (fun y ↦ G.adjMatrix ℝ x y) hv]
    rw [gmOrthogonalMatrix_mulVec_of_mem _ hu, sum_adjMatrix_real_left_eq_card_inter]
    rcases hdeg v hv with hm0 | hmhalf | hmfull
    · have hnotadj : ¬G.Adj u v := fun hadj ↦ by
        have hmem : u ∈ G.neighborFinset v ∩ C :=
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v u).mpr hadj.symm, hu⟩
        rw [Finset.card_eq_zero.mp hm0] at hmem; exact Finset.notMem_empty u hmem
      simp [hm0, Ne.symm (Finset.card_ne_zero.mpr ⟨u, hu⟩), SimpleGraph.adjMatrix_apply,
        gmSwitch_adj_of_mem_of_notMem G C hu hv, hnotadj]
    · have hm_real : ((G.neighborFinset v ∩ C).card : ℝ) = (C.card : ℝ) / 2 := by
        have h2 : (2 : ℝ) * ((G.neighborFinset v ∩ C).card : ℝ) = (C.card : ℝ) := by
          exact_mod_cast hmhalf
        linarith
      rw [hm_real]
      simp only [SimpleGraph.adjMatrix_apply, gmSwitch_adj_of_mem_of_notMem G C hu hv,
        hmhalf, ↓reduceIte]
      by_cases hadj : G.Adj u v
      · simp only [hadj, ↓reduceIte, not_true_eq_false]; field_simp [hc]; ring
      · simp only [hadj, ↓reduceIte, not_false_eq_true]; field_simp [hc]; ring
    · have heqC : G.neighborFinset v ∩ C = C :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have hadj_uv : G.Adj u v :=
        ((SimpleGraph.mem_neighborFinset G v u).mp
          (Finset.mem_inter.mp (heqC.symm ▸ hu)).1).symm
      have hhalf_ne : 2 * (G.neighborFinset v ∩ C).card ≠ C.card := by
        have hpos : 0 < C.card := Finset.card_pos.mpr ⟨u, hu⟩; omega
      rw [hmfull]
      simp only [SimpleGraph.adjMatrix_apply, gmSwitch_adj_of_mem_of_notMem G C hu hv,
        hhalf_ne, hadj_uv, ↓reduceIte]
      field_simp [hc]; ring
  ext u v
  rw [houter]
  by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
  · have hc : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨v, hv⟩)
    rw [gmOrthogonalMatrix_mulVec_of_mem _ hu]
    have hg : ∀ x ∈ C, (gmOrthogonalMatrix C *ᵥ fun y ↦ G.adjMatrix ℝ x y) v =
        (2 : ℝ) / (C.card : ℝ) * (r : ℝ) - G.adjMatrix ℝ x v := fun x hx ↦ by
      rw [gmOrthogonalMatrix_mulVec_of_mem _ hv, sum_adjMatrix_real_eq_card_inter, hreg x hx]
    have hsum_g : (∑ x ∈ C, (gmOrthogonalMatrix C *ᵥ fun y ↦ G.adjMatrix ℝ x y) v) = (r : ℝ) := by
      rw [Finset.sum_congr rfl hg, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        sum_adjMatrix_real_left_eq_card_inter, hreg v hv]
      field_simp [hc]; ring
    rw [hsum_g, hg u hu]
    simp only [SimpleGraph.adjMatrix_apply, h_same_side (iff_of_true hu hv)]
    field_simp [hc]; ring
  · exact h_in_out hu hv
  · have hT : (gmOrthogonalMatrix C * G.adjMatrix ℝ * gmOrthogonalMatrix C).IsSymm := by
      simp [Matrix.IsSymm, Matrix.transpose_mul, hsymm.eq, Matrix.mul_assoc]
    rw [← houter u v, ← hT.apply u v, houter v u, h_in_out hv hu]
    simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
  · simp_rw [fun x ↦ gmOrthogonalMatrix_mulVec_of_notMem (fun y ↦ G.adjMatrix ℝ x y) hv]
    rw [gmOrthogonalMatrix_mulVec_of_notMem _ hu]
    simp [SimpleGraph.adjMatrix_apply, h_same_side (iff_of_false hu hv)]

/-- **Theorem 1**: Godsil–McKay switching on a valid vertex subset `C` yields
a cospectral graph. -/
theorem gm_switching_areCospectral (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V)
    (hvalid : IsGMValid G C) : G.AreCospectral (gmSwitch G C) :=
  areCospectral_of_orthog_conj (gmOrthogonalMatrix C) (gmOrthogonalMatrix_mul_self C)
    (gmOrthogonalMatrix_conj_adjMatrix G C hvalid)

end GodsilMcKay

/-! ### 2. Wang–Qiu–Hu (WQH) Switching -/

section WangQiuHuMatrix

variable {V : Type*} [DecidableEq V]

/-- The symmetric orthogonal involution matrix associated with Wang–Qiu–Hu switching on `(C₁, C₂)`.
On `C₁ ∪ C₂` it equals `[[I - (1/|C₁|)J, (1/|C₁|)J], [(1/|C₁|)J, I - (1/|C₁|)J]]`, and on the
complement it is the identity. -/
noncomputable def wqhOrthogonalMatrix (C₁ C₂ : Finset V) : Matrix V V ℝ :=
  Matrix.of fun u v ↦
    if (u ∈ C₁ ∧ v ∈ C₁) ∨ (u ∈ C₂ ∧ v ∈ C₂) then
      (if u = v then 1 else 0) - 1 / (C₁.card : ℝ)
    else if (u ∈ C₁ ∧ v ∈ C₂) ∨ (u ∈ C₂ ∧ v ∈ C₁) then
      1 / (C₁.card : ℝ)
    else if u ∉ C₁ ∪ C₂ ∧ v ∉ C₁ ∪ C₂ then
      if u = v then 1 else 0
    else 0

/-- Entry formula for `wqhOrthogonalMatrix`. -/
@[simp]
theorem wqhOrthogonalMatrix_apply (C₁ C₂ : Finset V) (u v : V) :
    wqhOrthogonalMatrix C₁ C₂ u v =
      if (u ∈ C₁ ∧ v ∈ C₁) ∨ (u ∈ C₂ ∧ v ∈ C₂) then
        (if u = v then 1 else 0) - 1 / (C₁.card : ℝ)
      else if (u ∈ C₁ ∧ v ∈ C₂) ∨ (u ∈ C₂ ∧ v ∈ C₁) then
        1 / (C₁.card : ℝ)
      else if u ∉ C₁ ∪ C₂ ∧ v ∉ C₁ ∪ C₂ then
        if u = v then 1 else 0
      else 0 := rfl

/-- `wqhOrthogonalMatrix C₁ C₂` is symmetric. -/
theorem wqhOrthogonalMatrix_isSymm (C₁ C₂ : Finset V) :
    (wqhOrthogonalMatrix C₁ C₂).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, wqhOrthogonalMatrix_apply]
  by_cases hu₁ : u ∈ C₁ <;> by_cases hv₁ : v ∈ C₁ <;>
    by_cases hu₂ : u ∈ C₂ <;> by_cases hv₂ : v ∈ C₂ <;>
    simp [hu₁, hv₁, hu₂, hv₂, eq_comm]

private lemma wqhOrthogonalMatrix_comm {C₁ C₂ : Finset V} (hcard : C₁.card = C₂.card) :
    wqhOrthogonalMatrix C₂ C₁ = wqhOrthogonalMatrix C₁ C₂ := by
  ext u v
  simp only [wqhOrthogonalMatrix_apply, hcard, Finset.union_comm C₂ C₁]
  by_cases hu₁ : u ∈ C₁ <;> by_cases hv₁ : v ∈ C₁ <;>
    by_cases hu₂ : u ∈ C₂ <;> by_cases hv₂ : v ∈ C₂ <;>
    simp [hu₁, hv₁, hu₂, hv₂]

private lemma sum_wqhOrthogonalMatrix_left {C₁ C₂ : Finset V} (hdisj : Disjoint C₁ C₂)
    (hcard : C₁.card = C₂.card) (v : V) :
    (∑ x ∈ C₁, wqhOrthogonalMatrix C₁ C₂ x v) =
      if v ∈ C₁ then 0 else if v ∈ C₂ then 1 else 0 := by
  by_cases hv₁ : v ∈ C₁
  · have hc : (C₁.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨v, hv₁⟩)
    simp only [hv₁, ↓reduceIte]
    have hcongr : ∀ x ∈ C₁, wqhOrthogonalMatrix C₁ C₂ x v =
        (if x = v then 1 else 0) - 1 / (C₁.card : ℝ) := fun x hx ↦ by simp [hx, hv₁]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_ite_eq' C₁ v (fun _ ↦ (1 : ℝ))]
    simp only [hv₁, ↓reduceIte]; field_simp [hc]; ring
  · by_cases hv₂ : v ∈ C₂
    · have hc : (C₁.card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (hcard ▸ Finset.card_ne_zero.mpr ⟨v, hv₂⟩)
      simp only [hv₁, hv₂, ↓reduceIte]
      have hcongr : ∀ x ∈ C₁, wqhOrthogonalMatrix C₁ C₂ x v = 1 / (C₁.card : ℝ) := fun x hx ↦ by
        simp [hx, show x ∉ C₂ from Finset.disjoint_left.mp hdisj hx, hv₁, hv₂]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]; field_simp [hc]
    · simp only [hv₁, hv₂, ↓reduceIte]
      exact Finset.sum_eq_zero fun x hx ↦ by simp [hx, hv₁, hv₂]

private lemma sum_wqhOrthogonalMatrix_right {C₁ C₂ : Finset V} (hdisj : Disjoint C₁ C₂)
    (hcard : C₁.card = C₂.card) (v : V) :
    (∑ x ∈ C₂, wqhOrthogonalMatrix C₁ C₂ x v) =
      if v ∈ C₁ then 1 else if v ∈ C₂ then 0 else 0 := by
  rw [← wqhOrthogonalMatrix_comm hcard, sum_wqhOrthogonalMatrix_left hdisj.symm hcard.symm]
  by_cases hv₁ : v ∈ C₁ <;> by_cases hv₂ : v ∈ C₂
  · exact False.elim (Finset.disjoint_left.mp hdisj hv₁ hv₂)
  · simp [hv₁, hv₂]
  · simp [hv₁, hv₂]
  · simp [hv₁, hv₂]

end WangQiuHuMatrix

section WangQiuHu

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Predicate testing whether WQH switching toggles adjacency between `u` and `v`. -/
def wqhToggles (G : SimpleGraph V) [DecidableRel G.Adj] (C₁ C₂ : Finset V) (u v : V) : Prop :=
  (u ∈ C₁ ∪ C₂ ∧ v ∉ C₁ ∪ C₂ ∧
      (G.neighborFinset v ∩ (C₁ ∪ C₂) = C₁ ∨ G.neighborFinset v ∩ (C₁ ∪ C₂) = C₂)) ∨
    (v ∈ C₁ ∪ C₂ ∧ u ∉ C₁ ∪ C₂ ∧
      (G.neighborFinset u ∩ (C₁ ∪ C₂) = C₁ ∨ G.neighborFinset u ∩ (C₁ ∪ C₂) = C₂))

instance instDecidableWqhToggles (G : SimpleGraph V) [DecidableRel G.Adj]
    (C₁ C₂ : Finset V) (u v : V) : Decidable (wqhToggles G C₁ C₂ u v) :=
  inferInstanceAs (Decidable (_ ∨ _))

private lemma wqhToggles_comm (G : SimpleGraph V) [DecidableRel G.Adj] (C₁ C₂ : Finset V)
    (u v : V) : wqhToggles G C₁ C₂ u v ↔ wqhToggles G C₁ C₂ v u :=
  or_comm

/-- The Wang–Qiu–Hu (WQH) switched graph of `G` with respect to vertex subsets `C₁` and `C₂`.
Adjacency between `u ∈ C₁ ∪ C₂` and `x ∉ C₁ ∪ C₂` is toggled precisely when
`N(x) ∩ (C₁ ∪ C₂) ∈ {C₁, C₂}`. -/
def wqhSwitch (G : SimpleGraph V) [DecidableRel G.Adj] (C₁ C₂ : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ if wqhToggles G C₁ C₂ u v then ¬G.Adj u v else G.Adj u v
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨hne, hadj⟩
    refine ⟨hne.symm, ?_⟩
    by_cases htog : wqhToggles G C₁ C₂ u v
    · have htog' : wqhToggles G C₁ C₂ v u := (wqhToggles_comm G C₁ C₂ u v).mp htog
      simp only [htog, htog', ↓reduceIte] at hadj ⊢
      exact fun hvu ↦ hadj hvu.symm
    · have htog' : ¬wqhToggles G C₁ C₂ v u := fun h' ↦ htog ((wqhToggles_comm G C₁ C₂ u v).mpr h')
      simp only [htog, htog', ↓reduceIte] at hadj ⊢
      exact hadj.symm⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelWqhSwitchAdj (G : SimpleGraph V) [DecidableRel G.Adj]
    (C₁ C₂ : Finset V) : DecidableRel (wqhSwitch G C₁ C₂).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Definitional adjacency characterization of `wqhSwitch`. -/
theorem wqhSwitch_adj (G : SimpleGraph V) [DecidableRel G.Adj] (C₁ C₂ : Finset V) (u v : V) :
    (wqhSwitch G C₁ C₂).Adj u v ↔
      u ≠ v ∧
        if (u ∈ C₁ ∪ C₂ ∧ v ∉ C₁ ∪ C₂ ∧
              (G.neighborFinset v ∩ (C₁ ∪ C₂) = C₁ ∨ G.neighborFinset v ∩ (C₁ ∪ C₂) = C₂)) ∨
            (v ∈ C₁ ∪ C₂ ∧ u ∉ C₁ ∪ C₂ ∧
              (G.neighborFinset u ∩ (C₁ ∪ C₂) = C₁ ∨ G.neighborFinset u ∩ (C₁ ∪ C₂) = C₂)) then
          ¬G.Adj u v
        else G.Adj u v := Iff.rfl

private lemma wqhSwitch_adj_of_mem_union_of_notMem (G : SimpleGraph V) [DecidableRel G.Adj]
    (C₁ C₂ : Finset V) {u v : V} (hu : u ∈ C₁ ∪ C₂) (hv : v ∉ C₁ ∪ C₂) :
    (wqhSwitch G C₁ C₂).Adj u v ↔
      if G.neighborFinset v ∩ (C₁ ∪ C₂) = C₁ ∨ G.neighborFinset v ∩ (C₁ ∪ C₂) = C₂ then
        ¬G.Adj u v
      else G.Adj u v := by
  have hne : u ≠ v := fun h ↦ hv (h ▸ hu)
  have htog : wqhToggles G C₁ C₂ u v ↔
      G.neighborFinset v ∩ (C₁ ∪ C₂) = C₁ ∨ G.neighborFinset v ∩ (C₁ ∪ C₂) = C₂ :=
    ⟨fun h ↦ h.elim (fun h₁ ↦ h₁.2.2) (fun h₂ ↦ False.elim (hv h₂.1)), fun h ↦ Or.inl ⟨hu, hv, h⟩⟩
  change u ≠ v ∧ (if wqhToggles G C₁ C₂ u v then ¬G.Adj u v else G.Adj u v) ↔ _
  by_cases hcond : G.neighborFinset v ∩ (C₁ ∪ C₂) = C₁ ∨ G.neighborFinset v ∩ (C₁ ∪ C₂) = C₂
  · have ht : wqhToggles G C₁ C₂ u v := htog.mpr hcond
    simp only [ht, hcond, ↓reduceIte]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hne, h⟩⟩
  · have hnt : ¬wqhToggles G C₁ C₂ u v := fun h ↦ hcond (htog.mp h)
    simp only [hnt, hcond, ↓reduceIte]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hne, h⟩⟩

/-- A pair `(C₁, C₂)` is valid for Wang–Qiu–Hu switching on `G` if `C₁` and `C₂` are disjoint of
equal size, `G[C₁]` and `G[C₂]` are regular of the same degree `k₁`, `G[C₁ ∪ C₂]` is regular,
and every vertex outside `C₁ ∪ C₂` either has equally many neighbors in `C₁` and `C₂` or has
neighborhood in `C₁ ∪ C₂` equal to `C₁` or `C₂`. -/
def IsWQHValid (G : SimpleGraph V) [DecidableRel G.Adj] (C₁ C₂ : Finset V) : Prop :=
  Disjoint C₁ C₂ ∧ C₁.card = C₂.card ∧
    (∃ k₁, (G.induce (C₁ : Set V)).IsRegularOfDegree k₁ ∧
      (G.induce (C₂ : Set V)).IsRegularOfDegree k₁) ∧
    (∃ k₁₂, (G.induce ((C₁ ∪ C₂ : Finset V) : Set V)).IsRegularOfDegree k₁₂) ∧
    ∀ x ∉ C₁ ∪ C₂, (G.neighborFinset x ∩ C₁).card = (G.neighborFinset x ∩ C₂).card ∨
      G.neighborFinset x ∩ (C₁ ∪ C₂) = C₁ ∨
      G.neighborFinset x ∩ (C₁ ∪ C₂) = C₂

/-- Definitional expansion of `IsWQHValid`. -/
theorem isWQHValid_def (G : SimpleGraph V) [DecidableRel G.Adj] (C₁ C₂ : Finset V) :
    IsWQHValid G C₁ C₂ ↔
      Disjoint C₁ C₂ ∧ C₁.card = C₂.card ∧
        (∃ k₁, (G.induce (C₁ : Set V)).IsRegularOfDegree k₁ ∧
          (G.induce (C₂ : Set V)).IsRegularOfDegree k₁) ∧
        (∃ k₁₂, (G.induce ((C₁ ∪ C₂ : Finset V) : Set V)).IsRegularOfDegree k₁₂) ∧
        ∀ x ∉ C₁ ∪ C₂, (G.neighborFinset x ∩ C₁).card = (G.neighborFinset x ∩ C₂).card ∨
          G.neighborFinset x ∩ (C₁ ∪ C₂) = C₁ ∨
          G.neighborFinset x ∩ (C₁ ∪ C₂) = C₂ := Iff.rfl

/-- Section 2.2 equivalence: given disjoint equal-size sets `C₁, C₂` whose induced subgraphs are
`k₁`-regular, regularity of `G[C₁ ∪ C₂]` is equivalent to biregularity of the bipartite subgraph
between `C₁` and `C₂`. -/
theorem isWQHValid_iff_bipartiteRegular (G : SimpleGraph V) [DecidableRel G.Adj]
    (C₁ C₂ : Finset V) (hdisj : Disjoint C₁ C₂) (hcard : C₁.card = C₂.card) :
    IsWQHValid G C₁ C₂ ↔
      (∃ k₁, (G.induce (C₁ : Set V)).IsRegularOfDegree k₁ ∧
        (G.induce (C₂ : Set V)).IsRegularOfDegree k₁) ∧
      (∃ b, (∀ u ∈ C₁, (G.neighborFinset u ∩ C₂).card = b) ∧
        (∀ v ∈ C₂, (G.neighborFinset v ∩ C₁).card = b)) ∧
      ∀ x ∉ C₁ ∪ C₂, (G.neighborFinset x ∩ C₁).card = (G.neighborFinset x ∩ C₂).card ∨
        G.neighborFinset x ∩ (C₁ ∪ C₂) = C₁ ∨ G.neighborFinset x ∩ (C₁ ∪ C₂) = C₂ := by
  have hcard_union : ∀ w : V, (G.neighborFinset w ∩ (C₁ ∪ C₂)).card =
      (G.neighborFinset w ∩ C₁).card + (G.neighborFinset w ∩ C₂).card := fun w ↦ by
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
    exact hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  rw [isWQHValid_def]
  refine ⟨fun ⟨_, _, ⟨k₁, hk₁₁, hk₁₂⟩, ⟨k₁₂, hreg12⟩, hout⟩ ↦ ?_,
    fun ⟨⟨k₁, hk₁₁, hk₁₂⟩, ⟨b, hb₁, hb₂⟩, hout⟩ ↦ ?_⟩
  · have h₁ := (isRegularOfDegree_induce_iff G C₁ k₁).mp hk₁₁
    have h₂ := (isRegularOfDegree_induce_iff G C₂ k₁).mp hk₁₂
    rw [isRegularOfDegree_induce_iff] at hreg12
    refine ⟨⟨k₁, hk₁₁, hk₁₂⟩, ⟨k₁₂ - k₁, ?_, ?_⟩, hout⟩
    · intro u hu; have htot := hreg12 u (Finset.mem_union_left C₂ hu)
      rw [hcard_union, h₁ u hu] at htot; omega
    · intro v hv; have htot := hreg12 v (Finset.mem_union_right C₁ hv)
      rw [hcard_union, h₂ v hv] at htot; omega
  · have h₁ := (isRegularOfDegree_induce_iff G C₁ k₁).mp hk₁₁
    have h₂ := (isRegularOfDegree_induce_iff G C₂ k₁).mp hk₁₂
    refine ⟨hdisj, hcard, ⟨k₁, hk₁₁, hk₁₂⟩, ⟨k₁ + b, ?_⟩, hout⟩
    rw [isRegularOfDegree_induce_iff]; intro w hw; rw [hcard_union]
    rcases Finset.mem_union.mp hw with hw₁ | hw₂
    · rw [h₁ w hw₁, hb₁ w hw₁]
    · rw [hb₂ w hw₂, h₂ w hw₂, Nat.add_comm]

/-- Section 2.2 condition `(E)`: for nonempty `C₁`, WQH switching changes `G` if and only if
some vertex `x ∉ C₁ ∪ C₂` has `N(x) ∩ (C₁ ∪ C₂) ∈ {C₁, C₂}`. -/
theorem wqhSwitch_ne_self_iff (G : SimpleGraph V) [DecidableRel G.Adj] (C₁ C₂ : Finset V)
    (hC₁ : C₁.Nonempty) :
    wqhSwitch G C₁ C₂ ≠ G ↔
      ∃ x ∉ C₁ ∪ C₂,
        G.neighborFinset x ∩ (C₁ ∪ C₂) = C₁ ∨ G.neighborFinset x ∩ (C₁ ∪ C₂) = C₂ := by
  constructor
  · intro hne; by_contra! hall; apply hne; ext u v
    by_cases hiff : u ∈ C₁ ∪ C₂ ↔ v ∈ C₁ ∪ C₂
    · dsimp [wqhSwitch]
      have hntog : ¬wqhToggles G C₁ C₂ u v := by
        rintro (⟨hu, hv, _⟩ | ⟨hv, hu, _⟩); exacts [hv (hiff.mp hu), hu (hiff.mpr hv)]
      simp only [hntog, ↓reduceIte]; exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨h'.ne, h'⟩⟩
    · by_cases hu : u ∈ C₁ ∪ C₂
      · have hv : v ∉ C₁ ∪ C₂ := fun hv ↦ hiff ⟨fun _ ↦ hv, fun _ ↦ hu⟩
        rw [wqhSwitch_adj_of_mem_union_of_notMem G C₁ C₂ hu hv]
        simp [(hall v hv).1, (hall v hv).2]
      · have hv : v ∈ C₁ ∪ C₂ := by
          by_contra hv; exact hiff ⟨fun h ↦ False.elim (hu h), fun h ↦ False.elim (hv h)⟩
        rw [SimpleGraph.adj_comm, wqhSwitch_adj_of_mem_union_of_notMem G C₁ C₂ hv hu,
          SimpleGraph.adj_comm]
        simp [(hall u hu).1, (hall u hu).2]
  · rintro ⟨x, hx, hcond⟩ heq; rcases hC₁ with ⟨y, hy₁⟩
    have hadj : (wqhSwitch G C₁ C₂).Adj y x ↔ G.Adj y x := by rw [heq]
    rw [wqhSwitch_adj_of_mem_union_of_notMem G C₁ C₂ (Finset.mem_union_left C₂ hy₁) hx] at hadj
    simp only [hcond, ↓reduceIte] at hadj; exact iff_not_self hadj.symm

private lemma wqhOrthogonalMatrix_mulVec_of_mem_left {C₁ C₂ : Finset V} (hdisj : Disjoint C₁ C₂)
    (f : V → ℝ) {u : V} (hu₁ : u ∈ C₁) :
    (wqhOrthogonalMatrix C₁ C₂ *ᵥ f) u =
      f u + (1 / (C₁.card : ℝ)) * ((∑ x ∈ C₂, f x) - (∑ x ∈ C₁, f x)) := by
  have hu₂ : u ∉ C₂ := Finset.disjoint_left.mp hdisj hu₁
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ (C₁ ∪ C₂)) (fun x _ hx ↦ by
    simp [hu₁, hu₂, hx, show x ∉ C₁ from fun h ↦ hx (Finset.mem_union_left C₂ h),
      show x ∉ C₂ from fun h ↦ hx (Finset.mem_union_right C₁ h)]), Finset.sum_union hdisj]
  have hc₁ : ∀ x ∈ C₁, wqhOrthogonalMatrix C₁ C₂ u x * f x =
      (if u = x then f x else 0) - (1 / (C₁.card : ℝ)) * f x := fun x hx ↦ by
    simp only [wqhOrthogonalMatrix_apply, hu₁, hx, and_self, true_or, ↓reduceIte]
    split_ifs <;> ring
  have hc₂ : ∀ x ∈ C₂, wqhOrthogonalMatrix C₁ C₂ u x * f x =
      (1 / (C₁.card : ℝ)) * f x := fun x hx ↦ by
    simp [hu₁, hu₂, hx, show x ∉ C₁ from Finset.disjoint_right.mp hdisj hx]
  rw [Finset.sum_congr rfl hc₁, Finset.sum_sub_distrib, Finset.sum_ite_eq C₁ u f,
    ← Finset.mul_sum, Finset.sum_congr rfl hc₂, ← Finset.mul_sum]
  simp only [hu₁, ↓reduceIte]; ring

private lemma wqhOrthogonalMatrix_mulVec_of_mem_right {C₁ C₂ : Finset V} (hdisj : Disjoint C₁ C₂)
    (hcard : C₁.card = C₂.card) (f : V → ℝ) {u : V} (hu₂ : u ∈ C₂) :
    (wqhOrthogonalMatrix C₁ C₂ *ᵥ f) u =
      f u + (1 / (C₁.card : ℝ)) * ((∑ x ∈ C₁, f x) - (∑ x ∈ C₂, f x)) := by
  rw [← wqhOrthogonalMatrix_comm hcard, hcard]
  exact wqhOrthogonalMatrix_mulVec_of_mem_left hdisj.symm f hu₂

private lemma wqhOrthogonalMatrix_mulVec_of_notMem {C₁ C₂ : Finset V} (f : V → ℝ) {u : V}
    (hu : u ∉ C₁ ∪ C₂) : (wqhOrthogonalMatrix C₁ C₂ *ᵥ f) u = f u := by
  have hu₁ : u ∉ C₁ := fun h ↦ hu (Finset.mem_union_left C₂ h)
  have hu₂ : u ∉ C₂ := fun h ↦ hu (Finset.mem_union_right C₁ h)
  simp only [Matrix.mulVec, dotProduct]
  have hsingle : ∀ x ∈ (Finset.univ : Finset V),
      wqhOrthogonalMatrix C₁ C₂ u x * f x = if u = x then f x else 0 := fun x _ ↦ by
    by_cases hx₁ : x ∈ C₁
    · simp [hu₁, hu₂, hx₁, show u ≠ x from fun h ↦ hu₁ (h ▸ hx₁)]
    · by_cases hx₂ : x ∈ C₂
      · simp [hu₁, hu₂, hx₁, hx₂, show u ≠ x from fun h ↦ hu₂ (h ▸ hx₂)]
      · by_cases hux : u = x <;> simp [hu₁, hu₂, hx₁, hx₂, hux]
  rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq Finset.univ u f]
  simp

/-- `wqhOrthogonalMatrix C₁ C₂` is an involution (`Q * Q = 1`) whenever `C₁` and `C₂` are
disjoint of equal cardinality. -/
theorem wqhOrthogonalMatrix_mul_self {C₁ C₂ : Finset V} (hdisj : Disjoint C₁ C₂)
    (hcard : C₁.card = C₂.card) :
    wqhOrthogonalMatrix C₁ C₂ * wqhOrthogonalMatrix C₁ C₂ = 1 := by
  ext u v
  change (wqhOrthogonalMatrix C₁ C₂ *ᵥ fun x ↦ wqhOrthogonalMatrix C₁ C₂ x v) u =
    (1 : Matrix V V ℝ) u v
  rw [Matrix.one_apply]
  by_cases hu₁ : u ∈ C₁
  · have hu₂ : u ∉ C₂ := Finset.disjoint_left.mp hdisj hu₁
    rw [wqhOrthogonalMatrix_mulVec_of_mem_left hdisj _ hu₁,
      sum_wqhOrthogonalMatrix_left hdisj hcard, sum_wqhOrthogonalMatrix_right hdisj hcard]
    by_cases hv₁ : v ∈ C₁
    · have hc : (C₁.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨v, hv₁⟩)
      simp only [wqhOrthogonalMatrix_apply, hu₁, hv₁, and_self, true_or, ↓reduceIte]
      field_simp [hc]; ring
    · by_cases hv₂ : v ∈ C₂
      · have hc : (C₁.card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (hcard ▸ Finset.card_ne_zero.mpr ⟨v, hv₂⟩)
        have huv : u ≠ v := fun h ↦ hv₁ (h ▸ hu₁)
        simp only [wqhOrthogonalMatrix_apply, hu₁, hu₂, hv₁, hv₂, and_self, or_self,
          false_and, and_false, true_or, ↓reduceIte, huv]
        field_simp [hc]; ring
      · simp [hu₁, hv₁, hv₂, show u ≠ v from fun h ↦ hv₁ (h ▸ hu₁)]
  · by_cases hu₂ : u ∈ C₂
    · rw [wqhOrthogonalMatrix_mulVec_of_mem_right hdisj hcard _ hu₂,
        sum_wqhOrthogonalMatrix_left hdisj hcard, sum_wqhOrthogonalMatrix_right hdisj hcard]
      by_cases hv₁ : v ∈ C₁
      · have hv₂ : v ∉ C₂ := Finset.disjoint_left.mp hdisj hv₁
        have huv : u ≠ v := fun h ↦ hu₁ (h ▸ hv₁)
        simp [wqhOrthogonalMatrix_apply, hu₁, hu₂, hv₁, hv₂, huv]
      · by_cases hv₂ : v ∈ C₂
        · simp [wqhOrthogonalMatrix_apply, hu₁, hu₂, hv₁, hv₂]
        · simp [hu₁, hu₂, hv₁, hv₂, show u ≠ v from fun h ↦ hv₂ (h ▸ hu₂)]
    · rw [wqhOrthogonalMatrix_mulVec_of_notMem _ (by simp [hu₁, hu₂])]
      by_cases hv₁ : v ∈ C₁
      · simp [hu₁, hu₂, hv₁, show u ≠ v from fun h ↦ hu₁ (h ▸ hv₁)]
      · by_cases hv₂ : v ∈ C₂
        · simp [hu₁, hu₂, hv₁, hv₂, show u ≠ v from fun h ↦ hu₂ (h ▸ hv₂)]
        · simp [hu₁, hu₂, hv₁, hv₂]

/-- Matrix conjugation identity for WQH switching: `Q * A(G) * Q = A(wqhSwitch G C₁ C₂)`. -/
theorem wqhOrthogonalMatrix_conj_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (C₁ C₂ : Finset V) (hvalid : IsWQHValid G C₁ C₂) :
    wqhOrthogonalMatrix C₁ C₂ * G.adjMatrix ℝ * wqhOrthogonalMatrix C₁ C₂ =
      (wqhSwitch G C₁ C₂).adjMatrix ℝ := by
  rcases hvalid with ⟨hdisj, hcard, hrest⟩
  rcases ((isWQHValid_iff_bipartiteRegular G C₁ C₂ hdisj hcard).mp
    ⟨hdisj, hcard, hrest⟩) with ⟨⟨k₁, hk₁₁, hk₁₂⟩, ⟨b, hb₁, hb₂⟩, hout⟩
  rw [isRegularOfDegree_induce_iff] at hk₁₁ hk₁₂
  have h_same_side : ∀ {u v : V}, (u ∈ C₁ ∪ C₂ ↔ v ∈ C₁ ∪ C₂) →
      ((wqhSwitch G C₁ C₂).Adj u v ↔ G.Adj u v) := by
    intro u v h; dsimp [wqhSwitch]
    have hntog : ¬wqhToggles G C₁ C₂ u v := by
      rintro (⟨hu, hv, _⟩ | ⟨hv, hu, _⟩); exacts [hv (h.mp hu), hu (h.mpr hv)]
    simp only [hntog, ↓reduceIte]; exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨h'.ne, h'⟩⟩
  have hsymm := wqhOrthogonalMatrix_isSymm C₁ C₂
  have houter : ∀ u v,
      (wqhOrthogonalMatrix C₁ C₂ * G.adjMatrix ℝ * wqhOrthogonalMatrix C₁ C₂) u v =
        (wqhOrthogonalMatrix C₁ C₂ *ᵥ fun x ↦
          (wqhOrthogonalMatrix C₁ C₂ *ᵥ fun y ↦ G.adjMatrix ℝ x y) v) u := by
    intro u v; simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hsymm.apply v y]; ring
  have h_in_out_side : ∀ {A B : Finset V}, Disjoint A B → A.card = B.card →
      ∀ {u v : V}, u ∈ A ∪ B → v ∉ A ∪ B → G.neighborFinset v ∩ (A ∪ B) = A →
      (wqhOrthogonalMatrix A B *ᵥ fun x ↦
        (wqhOrthogonalMatrix A B *ᵥ fun y ↦ G.adjMatrix ℝ x y) v) u =
      if G.Adj u v then 0 else 1 := by
    intro A B hAB hcAB u v hu hv hA
    have hc : (A.card : ℝ) ≠ 0 := by
      rcases Finset.mem_union.mp hu with huA | huB
      · exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨u, huA⟩)
      · exact Nat.cast_ne_zero.mpr (hcAB ▸ Finset.card_ne_zero.mpr ⟨u, huB⟩)
    simp_rw [fun x ↦ wqhOrthogonalMatrix_mulVec_of_notMem (fun y ↦ G.adjMatrix ℝ x y) hv]
    have hm₁ := congrArg Finset.card (inter_eq_self_of_inter_union_eq hA)
    have hm₂ := congrArg Finset.card (inter_eq_empty_of_inter_union_eq hAB hA)
    rw [Finset.card_empty] at hm₂
    rcases Finset.mem_union.mp hu with huA | huB
    · have hadj : G.Adj u v :=
        ((SimpleGraph.mem_neighborFinset G v u).mp (Finset.mem_inter.mp (hA.symm ▸ huA)).1).symm
      rw [wqhOrthogonalMatrix_mulVec_of_mem_left hAB _ huA, sum_adjMatrix_real_left_eq_card_inter,
        sum_adjMatrix_real_left_eq_card_inter, hm₁, hm₂]
      simp only [hadj, ↓reduceIte, SimpleGraph.adjMatrix_apply]; field_simp [hc]; ring
    · have huA : u ∉ A := Finset.disjoint_right.mp hAB huB
      have hnotadj : ¬G.Adj u v := fun hadj ↦
        huA (hA ▸ Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v u).mpr hadj.symm, hu⟩)
      rw [wqhOrthogonalMatrix_mulVec_of_mem_right hAB hcAB _ huB,
        sum_adjMatrix_real_left_eq_card_inter, sum_adjMatrix_real_left_eq_card_inter, hm₁, hm₂]
      simp only [hnotadj, ↓reduceIte, SimpleGraph.adjMatrix_apply]; field_simp [hc]; ring
  have h_in_out : ∀ {u v : V}, u ∈ C₁ ∪ C₂ → v ∉ C₁ ∪ C₂ →
      (wqhOrthogonalMatrix C₁ C₂ *ᵥ fun x ↦
        (wqhOrthogonalMatrix C₁ C₂ *ᵥ fun y ↦ G.adjMatrix ℝ x y) v) u =
      (wqhSwitch G C₁ C₂).adjMatrix ℝ u v := by
    intro u v hu hv
    have hc : (C₁.card : ℝ) ≠ 0 := by
      rcases Finset.mem_union.mp hu with hu₁ | hu₂
      · exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨u, hu₁⟩)
      · exact Nat.cast_ne_zero.mpr (hcard ▸ Finset.card_ne_zero.mpr ⟨u, hu₂⟩)
    rcases hout v hv with heq | hC₁ | hC₂
    · simp_rw [fun x ↦ wqhOrthogonalMatrix_mulVec_of_notMem (fun y ↦ G.adjMatrix ℝ x y) hv]
      have hnotC₁ : G.neighborFinset v ∩ (C₁ ∪ C₂) ≠ C₁ := fun h1 ↦ by
        have hm₁ := congrArg Finset.card (inter_eq_self_of_inter_union_eq h1)
        have hm₂ := congrArg Finset.card (inter_eq_empty_of_inter_union_eq hdisj h1)
        rw [Finset.card_empty] at hm₂; exact hc (Nat.cast_eq_zero.mpr (by omega))
      have hnotC₂ : G.neighborFinset v ∩ (C₁ ∪ C₂) ≠ C₂ := fun h2 ↦ by
        have hm₁ := congrArg Finset.card
          (inter_eq_empty_of_inter_union_eq hdisj.symm (Finset.union_comm C₁ C₂ ▸ h2))
        have hm₂ := congrArg Finset.card
          (inter_eq_self_of_inter_union_eq (Finset.union_comm C₁ C₂ ▸ h2))
        rw [Finset.card_empty] at hm₁; exact hc (Nat.cast_eq_zero.mpr (by omega))
      have hB : (wqhSwitch G C₁ C₂).adjMatrix ℝ u v = G.adjMatrix ℝ u v := by
        simp [SimpleGraph.adjMatrix_apply, wqhSwitch_adj_of_mem_union_of_notMem G C₁ C₂ hu hv,
          hnotC₁, hnotC₂]
      rw [hB]
      rcases Finset.mem_union.mp hu with hu₁ | hu₂
      · rw [wqhOrthogonalMatrix_mulVec_of_mem_left hdisj _ hu₁,
          sum_adjMatrix_real_left_eq_card_inter, sum_adjMatrix_real_left_eq_card_inter, heq]; ring
      · rw [wqhOrthogonalMatrix_mulVec_of_mem_right hdisj hcard _ hu₂,
          sum_adjMatrix_real_left_eq_card_inter, sum_adjMatrix_real_left_eq_card_inter, heq]; ring
    · rw [h_in_out_side hdisj hcard hu hv hC₁]
      simp [SimpleGraph.adjMatrix_apply, wqhSwitch_adj_of_mem_union_of_notMem G C₁ C₂ hu hv, hC₁]
    · rw [← wqhOrthogonalMatrix_comm hcard, h_in_out_side hdisj.symm hcard.symm
        (Finset.union_comm C₁ C₂ ▸ hu) (Finset.union_comm C₁ C₂ ▸ hv)
        (Finset.union_comm C₁ C₂ ▸ hC₂)]
      simp [SimpleGraph.adjMatrix_apply, wqhSwitch_adj_of_mem_union_of_notMem G C₁ C₂ hu hv, hC₂]
  have h_mem_left : ∀ {A B : Finset V}, Disjoint A B → A.card = B.card →
      (∀ x ∈ A, (G.neighborFinset x ∩ A).card = k₁) →
      (∀ x ∈ B, (G.neighborFinset x ∩ B).card = k₁) →
      (∀ x ∈ A, (G.neighborFinset x ∩ B).card = b) →
      (∀ x ∈ B, (G.neighborFinset x ∩ A).card = b) →
      ∀ {u v : V}, u ∈ A ∪ B → v ∈ A →
      (wqhOrthogonalMatrix A B *ᵥ fun x ↦
        (wqhOrthogonalMatrix A B *ᵥ fun y ↦ G.adjMatrix ℝ x y) v) u = G.adjMatrix ℝ u v := by
    intro A B hAB hcAB hkA hkB hbA hbB u v hu hvA
    have hc : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨v, hvA⟩)
    have hgA : ∀ x ∈ A, (wqhOrthogonalMatrix A B *ᵥ fun y ↦ G.adjMatrix ℝ x y) v =
        G.adjMatrix ℝ x v + (1 / (A.card : ℝ)) * ((b : ℝ) - (k₁ : ℝ)) := fun x hx ↦ by
      rw [wqhOrthogonalMatrix_mulVec_of_mem_left hAB _ hvA,
        sum_adjMatrix_real_eq_card_inter, sum_adjMatrix_real_eq_card_inter, hbA x hx, hkA x hx]
    have hgB : ∀ x ∈ B, (wqhOrthogonalMatrix A B *ᵥ fun y ↦ G.adjMatrix ℝ x y) v =
        G.adjMatrix ℝ x v + (1 / (A.card : ℝ)) * ((k₁ : ℝ) - (b : ℝ)) := fun x hx ↦ by
      rw [wqhOrthogonalMatrix_mulVec_of_mem_left hAB _ hvA,
        sum_adjMatrix_real_eq_card_inter, sum_adjMatrix_real_eq_card_inter, hkB x hx, hbB x hx]
    have hsumA :
        (∑ x ∈ A, (wqhOrthogonalMatrix A B *ᵥ fun y ↦ G.adjMatrix ℝ x y) v) = (b : ℝ) := by
      rw [Finset.sum_congr rfl hgA, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        sum_adjMatrix_real_left_eq_card_inter, hkA v hvA]; field_simp [hc]; ring
    have hsumB :
        (∑ x ∈ B, (wqhOrthogonalMatrix A B *ᵥ fun y ↦ G.adjMatrix ℝ x y) v) = (k₁ : ℝ) := by
      rw [Finset.sum_congr rfl hgB, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← hcAB, sum_adjMatrix_real_left_eq_card_inter, hbA v hvA]; field_simp [hc]; ring
    rcases Finset.mem_union.mp hu with huA | huB
    · rw [wqhOrthogonalMatrix_mulVec_of_mem_left hAB _ huA, hsumB, hsumA, hgA u huA]; ring
    · rw [wqhOrthogonalMatrix_mulVec_of_mem_right hAB hcAB _ huB, hsumA, hsumB, hgB u huB]; ring
  ext u v
  rw [houter]
  by_cases hu : u ∈ C₁ ∪ C₂ <;> by_cases hv : v ∈ C₁ ∪ C₂
  · have hB : (wqhSwitch G C₁ C₂).adjMatrix ℝ u v = G.adjMatrix ℝ u v := by
      simp [SimpleGraph.adjMatrix_apply, h_same_side (iff_of_true hu hv)]
    rw [hB]
    rcases Finset.mem_union.mp hv with hv₁ | hv₂
    · exact h_mem_left hdisj hcard hk₁₁ hk₁₂ hb₁ hb₂ hu hv₁
    · rw [← wqhOrthogonalMatrix_comm hcard]
      exact h_mem_left hdisj.symm hcard.symm hk₁₂ hk₁₁ hb₂ hb₁ (Finset.union_comm C₁ C₂ ▸ hu) hv₂
  · exact h_in_out hu hv
  · have hT : (wqhOrthogonalMatrix C₁ C₂ * G.adjMatrix ℝ * wqhOrthogonalMatrix C₁ C₂).IsSymm := by
      simp [Matrix.IsSymm, Matrix.transpose_mul, hsymm.eq, Matrix.mul_assoc]
    rw [← houter u v, ← hT.apply u v, houter v u, h_in_out hv hu]
    simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
  · simp_rw [fun x ↦ wqhOrthogonalMatrix_mulVec_of_notMem (fun y ↦ G.adjMatrix ℝ x y) hv]
    rw [wqhOrthogonalMatrix_mulVec_of_notMem _ hu]
    simp [SimpleGraph.adjMatrix_apply, h_same_side (iff_of_false hu hv)]

/-- **Theorem 2**: Wang–Qiu–Hu switching on a valid pair `(C₁, C₂)` yields
a cospectral graph. -/
theorem wqh_switching_areCospectral (G : SimpleGraph V) [DecidableRel G.Adj]
    (C₁ C₂ : Finset V) (hvalid : IsWQHValid G C₁ C₂) : G.AreCospectral (wqhSwitch G C₁ C₂) :=
  areCospectral_of_orthog_conj (wqhOrthogonalMatrix C₁ C₂)
    (wqhOrthogonalMatrix_mul_self hvalid.1 hvalid.2.1)
    (wqhOrthogonalMatrix_conj_adjMatrix G C₁ C₂ hvalid)

end WangQiuHu

end Papers.arxiv_2012_08390
