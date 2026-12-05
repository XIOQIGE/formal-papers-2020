module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabeth Gaar, Daniel Krenn, "A
   characterization of graphs with regular distance-$2$ graphs", arXiv:2005.14121 (v6),
   https://arxiv.org/abs/2005.14121, DOI: https://doi.org/10.1016/j.dam.2022.09.020. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2005_14121.Defs
public import Papers.arxiv_2005_14121.ExceptionalGraphs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Non-Hamiltonian $2$-Metamour-Regular Graphs with Cycle Metamour Graph

Classification of finite connected non-tree, non-Hamiltonian $2$-metamour-regular graphs whose
metamour graph is isomorphic to `cycleGraph (Fintype.card V)`: every such graph is isomorphic to
one of the three exceptional graphs `graphH6a`, `graphH6b`, or `graphH7a`, formalized under
standard Lean axioms inside `namespace Papers.arxiv_2005_14121`.

## Main declarations

- `Papers.arxiv_2005_14121.nonHamiltonian_metamourGraph_cycle_iso`: if `G` is finite,
  connected, $2$-metamour-regular, has `metamourGraph G ≃g cycleGraph (Fintype.card V)`, is not a
  tree, and is not Hamiltonian, then `G` is isomorphic to `graphH6a`, `graphH6b`, or `graphH7a`.

## Source correspondence

Section 9.1 (`sec:2mmr:connected-not-ham`) of Gaar–Krenn (`arXiv:2005.14121v6`): Lemma 9.1
(`lem:2mmr:contain-Cn`) and internal Claims A–I (`beh:2mmr:vertex-adjacent-consec`,
`beh:2mmr:exist-w`, `beh:2mmr:edge-v2-vr`, `beh:2mmr:r-is-3`, `beh:2mmr:v1-not-adj-vi`,
`beh:2mmr:r-is-4`, `beh:2mmr:metamours-of-v2`, `beh:2mmr:r-is-5`, and `beh:2mmr:r-is-6`).

## Formalization notes

In the proof of `beh:2mmr:vertex-adjacent-consec` (`r = 4` subcase), Figure 9.1(b) depicts the
chord `{v₂, v₄}` to form the $5$-cycle `(u, v₁, v₂, v₄, v₃, u)` without explicitly treating the
complementary subcase `{v₂, v₄} ∉ E(G)`; when `{v₂, v₄} ∉ E(G)`, `{u, v₂, v₄}` induces a
$3$-cycle in `metamourGraph G` omitting `v₁`, contradicting `metamourGraph G ≃g C_n` (`n ≥ 5`).
Both subcases are proved unconditionally below without altering any theorem statement.
-/

public section

namespace Papers.arxiv_2005_14121

open SimpleGraph

variable {V : Type*}

/-! ### 1. Metamour-Degree-2 and Metamour-Cycle Closure Helpers -/

private lemma two_lt_card_of_reg [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hreg : IsMetamourRegular G 2) : 2 < Fintype.card V := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have hlt := metamourDegree_lt_card G v₀
  rw [hreg.metamourDegree_eq v₀] at hlt
  exact hlt

private lemma three_metamours_false [Finite V] {G : SimpleGraph V}
    (hreg : IsMetamourRegular G 2) {x u₁ u₂ u₃ : V}
    (hm₁ : IsMetamour G x u₁) (hm₂ : IsMetamour G x u₂) (hm₃ : IsMetamour G x u₃)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) : False := by
  classical
  let _ := Fintype.ofFinite V
  have hsub : ({u₁, u₂, u₃} : Finset V) ⊆ (metamourGraph G).neighborFinset x := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_neighborFinset, metamourGraph_adj]
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard : ({u₁, u₂, u₃} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hle := Finset.card_le_card hsub
  rw [hcard, ← SimpleGraph.degree, ← metamourDegree_eq_degree, hreg.metamourDegree_eq x] at hle
  omega

private lemma eq_or_eq_of_isMetamour [Finite V] {G : SimpleGraph V}
    (hreg : IsMetamourRegular G 2) {x u₁ u₂ z : V}
    (hm₁ : IsMetamour G x u₁) (hm₂ : IsMetamour G x u₂) (h12 : u₁ ≠ u₂)
    (hmz : IsMetamour G x z) : z = u₁ ∨ z = u₂ := by
  by_contra h
  push Not at h
  exact three_metamours_false hreg hm₁ hm₂ hmz h12 h.1.symm h.2.symm

private lemma exists_second_metamour [Finite V] {G : SimpleGraph V}
    (hreg : IsMetamourRegular G 2) {x u₁ : V} (hm₁ : IsMetamour G x u₁) :
    ∃ u₂ : V, u₂ ≠ u₁ ∧ IsMetamour G x u₂ := by
  classical
  let _ := Fintype.ofFinite V
  have hmem : u₁ ∈ (metamourGraph G).neighborFinset x := by
    rwa [mem_neighborFinset, metamourGraph_adj]
  have hcard : (((metamourGraph G).neighborFinset x).erase u₁).card = 1 := by
    rw [Finset.card_erase_of_mem hmem, ← SimpleGraph.degree, ← metamourDegree_eq_degree,
      hreg.metamourDegree_eq x]
  obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (hcard ▸ Nat.one_pos)
  rw [Finset.mem_erase, mem_neighborFinset, metamourGraph_adj] at hu₂
  exact ⟨u₂, hu₂.1, hu₂.2⟩

private lemma exists_two_metamours [Finite V] {G : SimpleGraph V}
    (hreg : IsMetamourRegular G 2) (x : V) :
    ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ IsMetamour G x u₁ ∧ IsMetamour G x u₂ := by
  classical
  let _ := Fintype.ofFinite V
  have hcard : 1 < ((metamourGraph G).neighborFinset x).card := by
    rw [← SimpleGraph.degree, ← metamourDegree_eq_degree, hreg.metamourDegree_eq x]
    omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp hcard
  rw [mem_neighborFinset, metamourGraph_adj] at hu₁ hu₂
  exact ⟨u₁, u₂, hne, hu₁, hu₂⟩

private lemma mem_of_walk_closed {H : SimpleGraph V} {S : Set V}
    (hclosed : ∀ x ∈ S, ∀ y, H.Adj x y → y ∈ S) {u v : V} (hu : u ∈ S) (p : H.Walk u v) :
    v ∈ S := by
  induction p with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hclosed _ hu _ hadj)

private lemma metamourGraph_connected [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V))) :
    (metamourGraph G).Connected := by
  obtain ⟨φ⟩ := hM
  have hn : 2 < Fintype.card V := two_lt_card_of_reg hconn hreg
  have hcn : (cycleGraph (Fintype.card V)).Connected := by
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨Fintype.card V - 1, by omega⟩
    rw [hm]
    exact connected_cycleGraph_add_one
  exact φ.connected_iff.mpr hcn

private lemma metamour_closed_forall_mem [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V)))
    {S : Set V} (hne : S.Nonempty)
    (hcl : ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ IsMetamour G x y ∧ IsMetamour G x z) :
    ∀ v : V, v ∈ S := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hMc := metamourGraph_connected hconn hreg hM
  have hstep : ∀ x ∈ S, ∀ w, (metamourGraph G).Adj x w → w ∈ S := by
    intro x hx w hadj
    rw [metamourGraph_adj] at hadj
    obtain ⟨y, hy, z, hz, hyz, hxy, hxz⟩ := hcl x hx
    rcases eq_or_eq_of_isMetamour hreg hxy hxz hyz hadj with rfl | rfl <;> assumption
  intro v
  obtain ⟨p⟩ := hMc x₀ v
  exact mem_of_walk_closed hstep hx₀ p

private lemma no_metamour_triangle [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V)))
    {a b c v : V} (hab : IsMetamour G a b) (hbc : IsMetamour G b c) (hca : IsMetamour G c a)
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) : False := by
  have hall := metamour_closed_forall_mem hconn hreg hM (S := {a, b, c}) ⟨a, by simp⟩ ?_
  · have hv := hall v
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl <;> contradiction
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨b, by simp, c, by simp, hbc.ne, hab, hca.symm⟩
    · exact ⟨a, by simp, c, by simp, hca.symm.ne, hab.symm, hbc⟩
    · exact ⟨a, by simp, b, by simp, hab.ne, hca, hbc.symm⟩

private lemma no_metamour_four_cycle [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V)))
    {a b c d v : V} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : IsMetamour G a b) (hbc : IsMetamour G b c)
    (hcd : IsMetamour G c d) (hda : IsMetamour G d a)
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (hvd : v ≠ d) : False := by
  have hall := metamour_closed_forall_mem hconn hreg hM (S := {a, b, c, d}) ⟨a, by simp⟩ ?_
  · have hv := hall v
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> contradiction
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨b, by simp, d, by simp, hbd, hab, hda.symm⟩
    · exact ⟨a, by simp, c, by simp, hac, hab.symm, hbc⟩
    · exact ⟨b, by simp, d, by simp, hbd, hbc.symm, hcd⟩
    · exact ⟨a, by simp, c, by simp, hac, hda, hcd.symm⟩

private noncomputable def isoOfUpperTriangular {n : ℕ} {H : SimpleGraph (Fin n)}
    {G : SimpleGraph V} (f : Fin n → V)
    (hfi : Function.Injective f)
    (hsurj : Function.Surjective f)
    (hadj : ∀ i j : Fin n, i < j → (H.Adj i j ↔ G.Adj (f i) (f j))) : G ≃g H :=
  have hbij : Function.Bijective f := ⟨hfi, hsurj⟩
  SimpleGraph.Iso.symm
    { toEquiv := Equiv.ofBijective f hbij
      map_rel_iff' := fun {i j} ↦ by
        simp only [Equiv.ofBijective_apply]
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact (hadj i j hlt).symm
        · simp
        · rw [G.adj_comm, H.adj_comm]
          exact (hadj j i hgt).symm }

/-! ### 2. Cyclic Vertex Embeddings and Maximal Non-Hamiltonian Cycles -/

private structure IsCycleMap (G : SimpleGraph V) {r : ℕ} [NeZero r] (γ : Fin r → V) : Prop where
  three_le : 3 ≤ r
  injective : Function.Injective γ
  adj_succ : ∀ i : Fin r, G.Adj (γ i) (γ (i + 1))

private lemma IsCycleMap.val_one {G : SimpleGraph V} {r : ℕ} [NeZero r] {γ : Fin r → V}
    (hγ : IsCycleMap G γ) : (1 : Fin r).1 = 1 := by
  have := hγ.three_le
  rw [Fin.val_one']
  exact Nat.mod_eq_of_lt (by omega)

private lemma IsCycleMap.val_neg_one {G : SimpleGraph V} {r : ℕ} [NeZero r] {γ : Fin r → V}
    (hγ : IsCycleMap G γ) : (-1 : Fin r).1 = r - 1 := by
  have := hγ.three_le
  simp only [Fin.neg_def, hγ.val_one]
  exact Nat.mod_eq_of_lt (by omega)

private lemma IsCycleMap.two_vals {G : SimpleGraph V} {r : ℕ} [NeZero r] {γ : Fin r → V}
    (hγ : IsCycleMap G γ) (hr4 : 4 ≤ r) :
    (1 : Fin r) + 1 = 2 ∧ (-1 : Fin r) - 1 = -2 ∧
      (2 : Fin r).1 = 2 ∧ (-2 : Fin r).1 = r - 2 := by
  have h2 : (2 : Fin r).1 = 2 := by
    change 2 % r = 2; exact Nat.mod_eq_of_lt (by omega)
  have h1p1 : (1 : Fin r) + 1 = 2 :=
    Fin.ext (by rw [Fin.val_add, hγ.val_one, h2, Nat.mod_eq_of_lt (by omega)])
  refine ⟨h1p1, by rw [sub_eq_add_neg, ← neg_add, h1p1], h2, ?_⟩
  simp only [Fin.neg_def, h2]; exact Nat.mod_eq_of_lt (by omega)

private lemma IsCycleMap.adj_pred {G : SimpleGraph V} {r : ℕ} [NeZero r] {γ : Fin r → V}
    (hγ : IsCycleMap G γ) (i : Fin r) : G.Adj (γ i) (γ (i - 1)) := by
  have h := hγ.adj_succ (i - 1)
  rw [sub_add_cancel] at h
  exact h.symm

private lemma IsCycleMap.adj_zero_one {G : SimpleGraph V} {r : ℕ} [NeZero r] {γ : Fin r → V}
    (hγ : IsCycleMap G γ) : G.Adj (γ 0) (γ 1) := by
  simpa using hγ.adj_succ 0

private lemma IsCycleMap.adj_zero_neg_one {G : SimpleGraph V} {r : ℕ} [NeZero r] {γ : Fin r → V}
    (hγ : IsCycleMap G γ) : G.Adj (γ 0) (γ (-1)) := by
  simpa using hγ.adj_pred 0

private lemma IsCycleMap.rotate {G : SimpleGraph V} {r : ℕ} [NeZero r] {γ : Fin r → V}
    (hγ : IsCycleMap G γ) (i₀ : Fin r) : IsCycleMap G (fun i ↦ γ (i₀ + i)) where
  three_le := hγ.three_le
  injective := hγ.injective.comp (add_right_injective i₀)
  adj_succ i := by
    rw [← add_assoc]
    exact hγ.adj_succ (i₀ + i)

private lemma range_rotate {r : ℕ} [NeZero r] (γ : Fin r → V) (i₀ : Fin r) :
    Set.range (fun i ↦ γ (i₀ + i)) = Set.range γ := by
  ext x
  simp only [Set.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i₀ + i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨j - i₀, by rw [add_sub_cancel]; exact hj⟩⟩

private lemma IsCycleMap.rev {G : SimpleGraph V} {r : ℕ} [NeZero r] {γ : Fin r → V}
    (hγ : IsCycleMap G γ) : IsCycleMap G (fun i ↦ γ (-i)) where
  three_le := hγ.three_le
  injective := hγ.injective.comp neg_injective
  adj_succ i := by
    have h : -(i + 1) = -i - 1 := by rw [neg_add, sub_eq_add_neg]
    rw [h]
    exact hγ.adj_pred (-i)

private lemma range_rev {r : ℕ} (γ : Fin r → V) :
    Set.range (fun i ↦ γ (-i)) = Set.range γ := by
  ext x
  simp only [Set.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨-i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨-j, by rw [neg_neg]; exact hj⟩⟩

private lemma isCycleMap_iff_cycleGraph_isContained {G : SimpleGraph V} {r : ℕ} [NeZero r]
    (hr : 3 ≤ r) : (∃ γ : Fin r → V, IsCycleMap G γ) ↔ cycleGraph r ⊑ G := by
  have hone : (1 : Fin r).1 = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fun ⟨γ, hγ⟩ ↦ ?_, fun ⟨f⟩ ↦ ⟨f, hr, f.injective, fun i ↦ f.toHom.map_adj ?_⟩⟩
  · refine ⟨⟨⟨γ, ?_⟩, hγ.injective⟩⟩
    intro i j hij
    rw [cycleGraph_adj'] at hij
    rcases hij with h1 | h1
    · have heq : i - j = 1 := Fin.ext (h1.trans hone.symm)
      rw [sub_eq_iff_eq_add.mp heq, add_comm]
      exact (hγ.adj_succ j).symm
    · have heq : j - i = 1 := Fin.ext (h1.trans hone.symm)
      rw [sub_eq_iff_eq_add.mp heq, add_comm]
      exact hγ.adj_succ i
  · rw [cycleGraph_adj']
    right
    rw [add_sub_cancel_left, hone]

private lemma exists_longest_nonHamiltonian_cycle [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hntree : ¬G.IsTree) (hnham : ¬G.IsHamiltonian) :
    ∃ r : ℕ, ∃ _ : NeZero r, 3 ≤ r ∧ r < Fintype.card V ∧
      (∃ γ : Fin r → V, IsCycleMap G γ) ∧
      ∀ {k : ℕ} [NeZero k] (γ' : Fin k → V), IsCycleMap G γ' → k ≤ r := by
  classical
  have hnac : ¬G.IsAcyclic := fun hac ↦ hntree ⟨hconn, hac⟩
  obtain ⟨v₀, c₀, hc₀⟩ := not_isAcyclic_iff_exists_isCycle.mp hnac
  have hc₀_len : 3 ≤ c₀.length := hc₀.three_le_length
  have hc₀_sub : cycleGraph c₀.length ⊑ G :=
    (cycleGraph_isContained_iff (by omega)).mpr ⟨v₀, c₀, hc₀, rfl⟩
  have hle_card : ∀ k : ℕ, cycleGraph k ⊑ G → k ≤ Fintype.card V := by
    rintro k ⟨f⟩
    simpa using Fintype.card_le_of_embedding ⟨f, f.injective⟩
  let _ : DecidablePred (fun k : ℕ ↦ cycleGraph k ⊑ G) := Classical.decPred _
  let S : Finset ℕ := (Finset.Icc 3 (Fintype.card V)).filter (fun k ↦ cycleGraph k ⊑ G)
  have hS_ne : S.Nonempty :=
    ⟨c₀.length, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc₀_len, hle_card _ hc₀_sub⟩, hc₀_sub⟩⟩
  let r := S.max' hS_ne
  have hr_mem : r ∈ S := Finset.max'_mem S hS_ne
  rw [Finset.mem_filter, Finset.mem_Icc] at hr_mem
  have hr3 : 3 ≤ r := hr_mem.1.1
  have hr_le : r ≤ Fintype.card V := hr_mem.1.2
  have hr_ne : r ≠ Fintype.card V := by
    intro heq
    rw [heq] at hr_mem
    exact hnham ((isHamiltonian_iff_cycleGraph_isContained (heq ▸ hr3)).mpr hr_mem.2)
  have : NeZero r := ⟨by omega⟩
  refine ⟨r, inferInstance, hr3, by omega,
    (isCycleMap_iff_cycleGraph_isContained hr3).mpr hr_mem.2, ?_⟩
  intro k _ γ' hγ'
  have hk_sub : cycleGraph k ⊑ G :=
    (isCycleMap_iff_cycleGraph_isContained hγ'.three_le).mp ⟨γ', hγ'⟩
  exact Finset.le_max' S k
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hγ'.three_le, hle_card k hk_sub⟩, hk_sub⟩)

private lemma not_adj_consec_of_max {G : SimpleGraph V} {r : ℕ} [NeZero r] {γ : Fin r → V}
    (hγ : IsCycleMap G γ)
    (hmax : ∀ {k : ℕ} [NeZero k] (γ' : Fin k → V), IsCycleMap G γ' → k ≤ r)
    {u : V} (hu : u ∉ Set.range γ) (i : Fin r)
    (h1 : G.Adj u (γ i)) (h2 : G.Adj u (γ (i + 1))) : False := by
  have hr3 := hγ.three_le
  let γ₀ := fun j : Fin r ↦ γ (i + j)
  have hγ₀ : IsCycleMap G γ₀ := hγ.rotate i
  have hu₀ : u ∉ Set.range γ₀ := by rwa [range_rotate]
  have ha0 : G.Adj u (γ₀ 0) := by simpa [γ₀] using h1
  have ha1 : G.Adj u (γ₀ 1) := by simpa [γ₀] using h2
  have h1r : (1 : Fin r).1 = 1 := hγ₀.val_one
  let γ' : Fin (r + 1) → V := fun k ↦
    if hk0 : k.1 = 0 then γ₀ 0 else if hk1 : k.1 = 1 then u else γ₀ ⟨k.1 - 1, by omega⟩
  have hγ' : IsCycleMap G γ' := by
    refine ⟨by omega, ?_, ?_⟩
    · intro a b hab
      have ha_lt := a.2; have hb_lt := b.2
      dsimp [γ'] at hab
      split_ifs at hab with ha_0 ha_1 hb_0 hb_1 hb_0 hb_1
      · exact Fin.ext (by omega)
      · exact False.elim (hu₀ ⟨0, hab⟩)
      · have h := congr_arg Fin.val (hγ₀.injective hab); simp only [Fin.val_zero] at h; omega
      · exact False.elim (hu₀ ⟨0, hab.symm⟩)
      · exact Fin.ext (by omega)
      · exact False.elim (hu₀ ⟨_, hab.symm⟩)
      · have h := congr_arg Fin.val (hγ₀.injective hab); simp only [Fin.val_zero] at h; omega
      · exact False.elim (hu₀ ⟨_, hab⟩)
      · have h := congr_arg Fin.val (hγ₀.injective hab); dsimp at h; exact Fin.ext (by omega)
    · intro k
      have hk_lt := k.2
      have hk1_val : (1 : Fin (r + 1)).1 = 1 := by
        rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
      by_cases hk0 : k.1 = 0
      · have hks : (k + 1).1 = 1 := by
          rw [Fin.val_add, hk0, hk1_val, zero_add, Nat.mod_eq_of_lt (by omega)]
        simp only [γ', hk0, ↓reduceDIte, hks, one_ne_zero]; exact ha0.symm
      · by_cases hk1 : k.1 = 1
        · have hks : (k + 1).1 = 2 := by
            rw [Fin.val_add, hk1, hk1_val, Nat.mod_eq_of_lt (by omega)]
          simp only [γ', hk1, ↓reduceDIte, hks, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
          have hidx : (⟨2 - 1, by omega⟩ : Fin r) = 1 := Fin.ext h1r.symm
          rwa [hidx]
        · by_cases hkr : k.1 = r
          · have hks : (k + 1).1 = 0 := by rw [Fin.val_add, hkr, hk1_val, Nat.mod_self]
            simp only [γ', hk0, hk1, ↓reduceDIte, hks]
            have hstep := hγ₀.adj_succ ⟨r - 1, by omega⟩
            have hidx1 : (⟨k.1 - 1, by omega⟩ : Fin r) = ⟨r - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hidx2 : (⟨r - 1, by omega⟩ : Fin r) + 1 = 0 := by
              ext; rw [Fin.val_add, h1r]; dsimp; rw [show r - 1 + 1 = r by omega, Nat.mod_self]
            rw [hidx1]; rwa [hidx2] at hstep
          · have hks : (k + 1).1 = k.1 + 1 := by
              rw [Fin.val_add, hk1_val, Nat.mod_eq_of_lt (by omega)]
            have hks0 : k.1 + 1 ≠ 0 := by omega
            have hks1 : k.1 + 1 ≠ 1 := by omega
            simp only [γ', hk0, hk1, ↓reduceDIte, hks, hks0, hks1]
            have hstep := hγ₀.adj_succ ⟨k.1 - 1, by omega⟩
            have hidx : (⟨k.1 - 1, by omega⟩ : Fin r) + 1 = ⟨k.1 + 1 - 1, by omega⟩ := by
              ext; rw [Fin.val_add, h1r]; dsimp
              rw [show k.1 - 1 + 1 = k.1 by omega, Nat.mod_eq_of_lt (by omega)]
            rwa [hidx] at hstep
  have hle := hmax γ' hγ'; omega

/-! ### 3. Claims A, B, and C: External Cycle Neighbors and the `{v₂, v_r}` Chord -/

private lemma claimA_unique_cycle_neighbor [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V)))
    {r : ℕ} [NeZero r] {γ : Fin r → V} (hγ : IsCycleMap G γ)
    (hmax : ∀ {k : ℕ} [NeZero k] (γ' : Fin k → V), IsCycleMap G γ' → k ≤ r)
    {u : V} (hu : u ∉ Set.range γ) {i₁ i₂ : Fin r}
    (ha₁ : G.Adj u (γ i₁)) (ha₂ : G.Adj u (γ i₂)) : i₁ = i₂ := by
  by_contra hne
  have hr3 := hγ.three_le
  let γ₀ := fun k : Fin r ↦ γ (i₁ + k)
  have hγ₀ : IsCycleMap G γ₀ := hγ.rotate i₁
  have hu₀ : u ∉ Set.range γ₀ := by rwa [range_rotate]
  let j : Fin r := i₂ - i₁
  have hj0 : j ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hu_0 : G.Adj u (γ₀ 0) := by simpa [γ₀] using ha₁
  have hu_j : G.Adj u (γ₀ j) := by simpa [γ₀, j, add_sub_cancel] using ha₂
  have hnot_1 : ¬G.Adj u (γ₀ 1) := fun h ↦
    not_adj_consec_of_max hγ₀ hmax hu₀ 0 hu_0 (by simpa using h)
  have hnot_m1 : ¬G.Adj u (γ₀ (-1)) := fun h ↦
    not_adj_consec_of_max hγ₀ hmax hu₀ (-1) h (by simpa using hu_0)
  have hnot_jm1 : ¬G.Adj u (γ₀ (j - 1)) := fun h ↦
    not_adj_consec_of_max hγ₀ hmax hu₀ (j - 1) h (by simpa [sub_add_cancel] using hu_j)
  have hnot_jp1 : ¬G.Adj u (γ₀ (j + 1)) := fun h ↦
    not_adj_consec_of_max hγ₀ hmax hu₀ j hu_j h
  have h1_val : (1 : Fin r).1 = 1 := hγ₀.val_one
  have hm1_val : (-1 : Fin r).1 = r - 1 := hγ₀.val_neg_one
  have hj_ne1 : j ≠ 1 := fun h ↦ hnot_1 (h ▸ hu_j)
  have hj_nem1 : j ≠ -1 := fun h ↦ hnot_m1 (h ▸ hu_j)
  have hj_ge2 : 2 ≤ j.1 := by
    have h0 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
    have h1 : j.1 ≠ 1 := fun h ↦ hj_ne1 (Fin.ext (h.trans h1_val.symm))
    omega
  have hj_le : j.1 ≤ r - 2 := by
    have hm1 : j.1 ≠ r - 1 := fun h ↦ hj_nem1 (Fin.ext (h.trans hm1_val.symm))
    have hlt := j.2; omega
  have hr4 : 4 ≤ r := by omega
  have hm_u1 : IsMetamour G u (γ₀ 1) :=
    isMetamour_iff.mpr ⟨fun h ↦ hu₀ ⟨1, h.symm⟩, hnot_1, γ₀ 0, hu_0, hγ₀.adj_zero_one⟩
  have hm_um1 : IsMetamour G u (γ₀ (-1)) :=
    isMetamour_iff.mpr ⟨fun h ↦ hu₀ ⟨-1, h.symm⟩, hnot_m1, γ₀ 0, hu_0, hγ₀.adj_zero_neg_one⟩
  by_cases hr_eq4 : r = 4
  · subst hr_eq4
    have hj2 : j = 2 := Fin.ext (by change j.1 = 2; omega)
    have hm1_eq3 : (-1 : Fin 4) = 3 := Fin.ext hm1_val
    rw [hj2] at hu_j; rw [hm1_eq3] at hm_um1 hnot_m1
    by_cases h13 : G.Adj (γ₀ 1) (γ₀ 3)
    · let γ5 : Fin 5 → V := ![u, γ₀ 0, γ₀ 1, γ₀ 3, γ₀ 2]
      have hγ5 : IsCycleMap G γ5 := by
        refine ⟨by omega, ?_, ?_⟩
        · rw [← List.nodup_ofFn]
          simp [γ5, hγ₀.injective.eq_iff, show ∀ i, u ≠ γ₀ i from fun i h ↦ hu₀ ⟨i, h.symm⟩]
        · intro k
          fin_cases k
          exacts [hu_0, hγ₀.adj_zero_one, h13, (hγ₀.adj_succ 2).symm, hu_j.symm]
      have hle := hmax γ5 hγ5; omega
    · have h03 : G.Adj (γ₀ 0) (γ₀ 3) := hm1_eq3 ▸ hγ₀.adj_zero_neg_one
      have h1_ne3 : γ₀ 1 ≠ γ₀ 3 := fun h ↦ by have := hγ₀.injective h; nomatch this
      have hm13 : IsMetamour G (γ₀ 1) (γ₀ 3) :=
        isMetamour_iff.mpr ⟨h1_ne3, h13, γ₀ 0, hγ₀.adj_zero_one.symm, h03⟩
      exact no_metamour_triangle hconn hreg hM hm_u1 hm13 hm_um1.symm (fun h ↦ hu₀ ⟨0, h⟩)
        (fun h ↦ by have := hγ₀.injective h; nomatch this)
        (fun h ↦ by have := hγ₀.injective h; nomatch this)
  · have hr5 : 5 ≤ r := by omega
    have hm_jm1 : IsMetamour G u (γ₀ (j - 1)) :=
      isMetamour_iff.mpr ⟨fun h ↦ hu₀ ⟨j - 1, h.symm⟩, hnot_jm1, γ₀ j, hu_j, hγ₀.adj_pred j⟩
    have hm_jp1 : IsMetamour G u (γ₀ (j + 1)) :=
      isMetamour_iff.mpr ⟨fun h ↦ hu₀ ⟨j + 1, h.symm⟩, hnot_jp1, γ₀ j, hu_j, hγ₀.adj_succ j⟩
    have h1_ne_m1 : γ₀ 1 ≠ γ₀ (-1) := fun h ↦ by
      have := congr_arg Fin.val (hγ₀.injective h); rw [h1_val, hm1_val] at this; omega
    by_cases hj2 : j.1 = 2
    · have hjp1_val : (j + 1).1 = 3 := by
        rw [Fin.val_add, hj2, h1_val, Nat.mod_eq_of_lt (by omega)]
      exact three_metamours_false hreg hm_u1 hm_um1 hm_jp1 h1_ne_m1
        (fun h ↦ by
          have := congr_arg Fin.val (hγ₀.injective h); rw [h1_val, hjp1_val] at this; omega)
        (fun h ↦ by
          have := congr_arg Fin.val (hγ₀.injective h); rw [hm1_val, hjp1_val] at this; omega)
    · have hj_ge3 : 3 ≤ j.1 := by omega
      have hjm1_val : (j - 1).1 = j.1 - 1 := Fin.val_sub_one_of_ne_zero hj0
      exact three_metamours_false hreg hm_u1 hm_um1 hm_jm1 h1_ne_m1
        (fun h ↦ by
          have := congr_arg Fin.val (hγ₀.injective h); rw [h1_val, hjm1_val] at this; omega)
        (fun h ↦ by
          have := congr_arg Fin.val (hγ₀.injective h); rw [hm1_val, hjm1_val] at this; omega)

private lemma claimA_metamours [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V)))
    {r : ℕ} [NeZero r] {γ : Fin r → V} (hγ : IsCycleMap G γ)
    (hmax : ∀ {k : ℕ} [NeZero k] (γ' : Fin k → V), IsCycleMap G γ' → k ≤ r)
    {u : V} (hu : u ∉ Set.range γ) {i : Fin r} (ha : G.Adj u (γ i)) :
    IsMetamour G u (γ (i - 1)) ∧ IsMetamour G u (γ (i + 1)) := by
  have h1_ne0 : (1 : Fin r) ≠ 0 := fun h ↦ by
    have := congr_arg Fin.val h; rw [hγ.val_one, Fin.val_zero] at this; omega
  have hm1_ne : i - 1 ≠ i := fun h ↦ h1_ne0 (sub_eq_self.mp h)
  have hp1_ne : i + 1 ≠ i := fun h ↦ h1_ne0 (add_eq_left.mp h)
  refine ⟨isMetamour_iff.mpr ⟨fun h ↦ hu ⟨i - 1, h.symm⟩,
      fun h ↦ hm1_ne (claimA_unique_cycle_neighbor hconn hreg hM hγ hmax hu h ha),
      γ i, ha, hγ.adj_pred i⟩,
    isMetamour_iff.mpr ⟨fun h ↦ hu ⟨i + 1, h.symm⟩,
      fun h ↦ hp1_ne (claimA_unique_cycle_neighbor hconn hreg hM hγ hmax hu h ha),
      γ i, ha, hγ.adj_succ i⟩⟩

private lemma exists_boundary_edge {G : SimpleGraph V} {S : Set V} {x y : V}
    (hx : x ∈ S) (hy : y ∉ S) (p : G.Walk x y) : ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  induction p with
  | nil => exact False.elim (hy hx)
  | @cons u v _ hadj _ ih =>
    by_cases hv : v ∈ S
    · exact ih hv hy
    · exact ⟨u, hx, v, hv, hadj⟩

private lemma claimB_exists_ext_neighbor [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {r : ℕ} [NeZero r] (hr_lt : r < Fintype.card V)
    {γ₀ : Fin r → V} (hγ₀ : IsCycleMap G γ₀) :
    ∃ (γ : Fin r → V) (w : V), IsCycleMap G γ ∧ w ∉ Set.range γ ∧ G.Adj w (γ 0) := by
  classical
  have hcard : ((Finset.univ : Finset (Fin r)).image γ₀).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_image_of_injective _ hγ₀.injective, Finset.card_fin, Finset.card_univ]
    exact hr_lt
  obtain ⟨w', _, hw'⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hw'_out : w' ∉ Set.range γ₀ := fun ⟨i, hi⟩ ↦
    hw' (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
  obtain ⟨p⟩ := hconn (γ₀ 0) w'
  obtain ⟨_, ⟨i₀, rfl⟩, w, hw, hadj⟩ :=
    exists_boundary_edge (S := Set.range γ₀) ⟨0, rfl⟩ hw'_out p
  exact ⟨fun i ↦ γ₀ (i₀ + i), w, hγ₀.rotate i₀, (range_rotate γ₀ i₀).symm ▸ hw,
    by simpa using hadj.symm⟩

private lemma claimC_adj_one_neg_one [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V)))
    {r : ℕ} [NeZero r] {γ : Fin r → V} (hγ : IsCycleMap G γ)
    (hmax : ∀ {k : ℕ} [NeZero k] (γ' : Fin k → V), IsCycleMap G γ' → k ≤ r)
    {w : V} (hw : w ∉ Set.range γ) (hw0 : G.Adj w (γ 0)) :
    G.Adj (γ 1) (γ (-1)) := by
  by_contra hnot
  have hr3 := hγ.three_le
  obtain ⟨hm_wm1, hm_w1⟩ := claimA_metamours hconn hreg hM hγ hmax hw hw0
  rw [zero_sub] at hm_wm1; rw [zero_add] at hm_w1
  have h1_val : (1 : Fin r).1 = 1 := hγ.val_one
  have hm1_val : (-1 : Fin r).1 = r - 1 := hγ.val_neg_one
  have h1_ne_m1 : γ 1 ≠ γ (-1) := fun h ↦ by
    have := congr_arg Fin.val (hγ.injective h); rw [h1_val, hm1_val] at this; omega
  have hm_1_m1 : IsMetamour G (γ 1) (γ (-1)) :=
    isMetamour_iff.mpr ⟨h1_ne_m1, hnot, γ 0, hγ.adj_zero_one.symm, hγ.adj_zero_neg_one⟩
  exact no_metamour_triangle hconn hreg hM hm_w1 hm_1_m1 hm_wm1.symm (fun h ↦ hw ⟨0, h⟩)
    (fun h ↦ by
      have := congr_arg Fin.val (hγ.injective h); rw [Fin.val_zero, h1_val] at this; omega)
    (fun h ↦ by
      have := congr_arg Fin.val (hγ.injective h); rw [Fin.val_zero, hm1_val] at this; omega)

/-! ### 4. Claim D: Triangle Case (`r = 3`) Yields `graphH6a` -/

private lemma mem_range_fin3 {f : Fin 3 → V} {x : V} :
    x ∈ Set.range f ↔ x = f 0 ∨ x = f 1 ∨ x = f 2 := by
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private lemma claimD_v1_neighbors [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V)))
    {γ : Fin 3 → V} (hγ : IsCycleMap G γ)
    (hmax : ∀ {k : ℕ} [NeZero k] (γ' : Fin k → V), IsCycleMap G γ' → k ≤ 3)
    {w : V} (hw : w ∉ Set.range γ) (hw0 : G.Adj w (γ 0)) {x : V}
    (hx : G.Adj (γ 0) x) : x = γ 1 ∨ x = γ 2 ∨ x = w := by
  by_cases hxr : x ∈ Set.range γ
  · rw [mem_range_fin3] at hxr
    rcases hxr with rfl | rfl | rfl
    · exact False.elim (G.irrefl hx)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · by_cases hxw : x = w
    · exact Or.inr (Or.inr hxw)
    · obtain ⟨hm_w2, hm_w1⟩ : IsMetamour G w (γ 2) ∧ IsMetamour G w (γ 1) :=
        claimA_metamours hconn hreg hM hγ hmax hw hw0
      obtain ⟨hm_x2, hm_x1⟩ : IsMetamour G x (γ 2) ∧ IsMetamour G x (γ 1) :=
        claimA_metamours hconn hreg hM hγ hmax hxr hx.symm
      have h12 : γ 1 ≠ γ 2 := fun h ↦ by have := hγ.injective h; nomatch this
      exact False.elim (no_metamour_four_cycle hconn hreg hM (Ne.symm hxw) h12
        hm_w1 hm_x1.symm hm_x2 hm_w2.symm
        (fun h ↦ hw ⟨0, h⟩) (fun h ↦ by have := hγ.injective h; nomatch this)
        (fun h ↦ hxr ⟨0, h⟩) (fun h ↦ by have := hγ.injective h; nomatch this))

private lemma claimD_exists_ext_neighbor [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V)))
    {γ : Fin 3 → V} (hγ : IsCycleMap G γ)
    (hmax : ∀ {k : ℕ} [NeZero k] (γ' : Fin k → V), IsCycleMap G γ' → k ≤ 3)
    {w : V} (hw : w ∉ Set.range γ) (hw0 : G.Adj w (γ 0)) :
    ∃ u ∉ Set.range γ, G.Adj (γ 1) u := by
  classical
  by_contra hno
  push Not at hno
  have hv1_nb : ∀ x, G.Adj (γ 1) x → x = γ 0 ∨ x = γ 2 := by
    intro x hx
    by_cases hxr : x ∈ Set.range γ
    · rw [mem_range_fin3] at hxr
      rcases hxr with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact False.elim (G.irrefl hx)
      · exact Or.inr rfl
    · exact False.elim (hno x hxr hx)
  obtain ⟨hm_w2, hm_w1⟩ : IsMetamour G w (γ 2) ∧ IsMetamour G w (γ 1) :=
    claimA_metamours hconn hreg hM hγ hmax hw hw0
  obtain ⟨v₃', hv₃'_ne_w, hm_1_v3p⟩ := exists_second_metamour hreg hm_w1.symm
  obtain ⟨hv₃'_ne1, hnot_1_v3p, mid₀, h1_mid0, hmid0_v3p⟩ := isMetamour_iff.mp hm_1_v3p
  have ha10 : G.Adj (γ 1) (γ 0) := hγ.adj_zero_one.symm
  have ha12 : G.Adj (γ 1) (γ 2) := hγ.adj_succ 1
  have hv₃'_out : v₃' ∉ Set.range γ := by
    intro hmem; rw [mem_range_fin3] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact hnot_1_v3p ha10
    · exact hv₃'_ne1 rfl
    · exact hnot_1_v3p ha12
  have ha2_v3p : G.Adj (γ 2) v₃' := by
    rcases hv1_nb mid₀ h1_mid0 with rfl | rfl
    · rcases claimD_v1_neighbors hconn hreg hM hγ hmax hw hw0 hmid0_v3p with rfl | rfl | rfl
      · exact False.elim (hv₃'_ne1 rfl)
      · exact False.elim (hnot_1_v3p ha12)
      · exact False.elim (hv₃'_ne_w rfl)
    · exact hmid0_v3p
  obtain ⟨hm_v3p_1, hm_v3p_0⟩ : IsMetamour G v₃' (γ 1) ∧ IsMetamour G v₃' (γ 0) :=
    claimA_metamours hconn hreg hM hγ hmax hv₃'_out ha2_v3p.symm
  have hv2_nb : ∀ x, G.Adj (γ 2) x → x = γ 0 ∨ x = γ 1 ∨ x = v₃' := by
    intro x hx
    by_cases hxr : x ∈ Set.range γ
    · rw [mem_range_fin3] at hxr
      rcases hxr with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact False.elim (G.irrefl hx)
    · obtain ⟨hm_x1, _⟩ : IsMetamour G x (γ 1) ∧ IsMetamour G x (γ 0) :=
        claimA_metamours hconn hreg hM hγ hmax hxr hx.symm
      rcases eq_or_eq_of_isMetamour hreg hm_w1.symm hm_1_v3p hv₃'_ne_w.symm hm_x1.symm with
        rfl | rfl
      · have h02 := claimA_unique_cycle_neighbor hconn hreg hM hγ hmax hw hw0 hx.symm; nomatch h02
      · exact Or.inr (Or.inr rfl)
  let P : Set V := (Set.range γ)ᶜ
  let Gp : SimpleGraph P := G.induce P
  have hnot_reach : ¬Gp.Reachable ⟨w, hw⟩ ⟨v₃', hv₃'_out⟩ := by
    intro hreach
    obtain ⟨q, hqp⟩ := hreach.exists_isPath
    have hq_pos : 0 < q.length := by
      cases q with
      | nil => exact False.elim (hv₃'_ne_w rfl)
      | cons _ _ => simp
    let k := q.length + 3
    have : NeZero k := ⟨by omega⟩
    let γ' : Fin k → V := fun i ↦
      if i.1 ≤ q.length then (q.getVert i.1).1 else if i.1 = q.length + 1 then γ 2 else γ 0
    have hγ' : IsCycleMap G γ' := by
      refine ⟨by omega, ?_, ?_⟩
      · intro a b hab
        have ha_lt := a.2; have hb_lt := b.2
        by_cases ha_q : a.1 ≤ q.length <;> by_cases hb_q : b.1 ≤ q.length
        · simp only [γ', ha_q, hb_q, ↓reduceIte] at hab
          exact Fin.ext (hqp.getVert_injOn ha_q hb_q (Subtype.ext hab))
        · simp only [γ', ha_q, hb_q, ↓reduceIte] at hab
          split_ifs at hab <;> exact False.elim ((q.getVert a.1).2 ⟨_, hab.symm⟩)
        · simp only [γ', ha_q, hb_q, ↓reduceIte] at hab
          split_ifs at hab <;> exact False.elim ((q.getVert b.1).2 ⟨_, hab⟩)
        · simp only [γ', ha_q, hb_q, ↓reduceIte] at hab
          split_ifs at hab <;>
            first | exact Fin.ext (by omega) | (have := hγ.injective hab; nomatch this)
      · intro i
        have hi_lt := i.2
        have hk1 : (1 : Fin k).1 = 1 := by
          rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
        by_cases hi_q : i.1 < q.length
        · have his : (i + 1).1 = i.1 + 1 := by
            rw [Fin.val_add, hk1, Nat.mod_eq_of_lt (by omega)]
          have hi_le : i.1 ≤ q.length := by omega
          have his_le : i.1 + 1 ≤ q.length := by omega
          simp only [γ', hi_le, ↓reduceIte, his, his_le]; exact q.adj_getVert_succ hi_q
        · by_cases hi_eq : i.1 = q.length
          · have his : (i + 1).1 = q.length + 1 := by
              rw [Fin.val_add, hi_eq, hk1, Nat.mod_eq_of_lt (by omega)]
            have his_nle : ¬q.length + 1 ≤ q.length := by omega
            simp only [γ', hi_eq, le_refl, ↓reduceIte, his, his_nle]
            rw [congr_arg Subtype.val q.getVert_length]; exact ha2_v3p.symm
          · by_cases hi_p1 : i.1 = q.length + 1
            · have his : (i + 1).1 = q.length + 2 := by
                rw [Fin.val_add, hi_p1, hk1, Nat.mod_eq_of_lt (by omega)]
              have hi_nle : ¬q.length + 1 ≤ q.length := by omega
              have his_nle : ¬q.length + 2 ≤ q.length := by omega
              have his_ne1 : q.length + 2 ≠ q.length + 1 := by omega
              simp only [γ', hi_p1, hi_nle, ↓reduceIte, his, his_nle, his_ne1]
              simpa using hγ.adj_succ 2
            · have hi_p2 : i.1 = q.length + 2 := by omega
              have his : (i + 1).1 = 0 := by rw [Fin.val_add, hi_p2, hk1]; exact Nat.mod_self k
              have hi_nle : ¬q.length + 2 ≤ q.length := by omega
              have hi_ne1 : q.length + 2 ≠ q.length + 1 := by omega
              simp only [γ', hi_p2, hi_nle, hi_ne1, ↓reduceIte, his, Nat.zero_le]
              rw [congr_arg Subtype.val q.getVert_zero]; exact hw0.symm
    have hle := hmax γ' hγ'; omega
  let A : Set V := {x : V | x = γ 0 ∨ ∃ hx : x ∈ P, Gp.Reachable ⟨w, hw⟩ ⟨x, hx⟩}
  let H : SimpleGraph A := (metamourGraph G).induce A
  let a0 : A := ⟨γ 0, Or.inl rfl⟩
  let aw : A := ⟨w, Or.inr ⟨hw, Reachable.refl _⟩⟩
  have haw_ne_a0 : aw ≠ a0 := fun h ↦ hw ⟨0, (congr_arg Subtype.val h).symm⟩
  have hv1_notA : γ 1 ∉ A := by
    rintro (h | ⟨hx, _⟩); · have := hγ.injective h; nomatch this
    · exact hx ⟨1, rfl⟩
  have hv2_notA : γ 2 ∉ A := by
    rintro (h | ⟨hx, _⟩); · have := hγ.injective h; nomatch this
    · exact hx ⟨2, rfl⟩
  have hv3p_notA : v₃' ∉ A := by
    rintro (rfl | ⟨_, hr⟩); · exact hv₃'_out ⟨0, rfl⟩
    · exact hnot_reach hr
  have hdeg_w : H.degree aw = 0 := by
    rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro b hb; rw [mem_neighborFinset] at hb
    have h12 : γ 1 ≠ γ 2 := fun h ↦ by have := hγ.injective h; nomatch this
    rcases eq_or_eq_of_isMetamour hreg hm_w1 hm_w2 h12 (metamourGraph_adj.mp hb) with h | h
    · exact hv1_notA (h ▸ b.2)
    · exact hv2_notA (h ▸ b.2)
  obtain ⟨z, hz_ne_v3p, hm_0_z⟩ := exists_second_metamour hreg hm_v3p_0.symm
  have hz_memA : z ∈ A := by
    obtain ⟨hz_ne0, hnot_0z, mid, h0_mid, hmid_z⟩ := isMetamour_iff.mp hm_0_z
    have hzP : z ∈ P := by
      intro hmem; rw [mem_range_fin3] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact hz_ne0 rfl
      · exact hnot_0z hγ.adj_zero_one
      · exact hnot_0z (hγ.adj_succ 2).symm
    rcases claimD_v1_neighbors hconn hreg hM hγ hmax hw hw0 h0_mid with rfl | rfl | rfl
    · rcases hv1_nb z hmid_z with rfl | rfl
      · exact False.elim (hz_ne0 rfl)
      · exact False.elim (hzP ⟨2, rfl⟩)
    · rcases hv2_nb z hmid_z with rfl | rfl | rfl
      · exact False.elim (hz_ne0 rfl)
      · exact False.elim (hzP ⟨1, rfl⟩)
      · exact False.elim (hz_ne_v3p rfl)
    · exact Or.inr ⟨hzP, Adj.reachable hmid_z⟩
  let az : A := ⟨z, hz_memA⟩
  have hdeg_0 : H.degree a0 = 1 := by
    have hnb : H.neighborFinset a0 = {az} := by
      ext b; rw [mem_neighborFinset, Finset.mem_singleton]
      refine ⟨fun hb ↦ ?_, fun h ↦ h ▸ metamourGraph_adj.mpr hm_0_z⟩
      rcases eq_or_eq_of_isMetamour hreg hm_v3p_0.symm hm_0_z hz_ne_v3p.symm
        (metamourGraph_adj.mp hb) with h | h
      · exact False.elim (hv3p_notA (h ▸ b.2))
      · exact Subtype.ext h
    rw [SimpleGraph.degree, hnb, Finset.card_singleton]
  have hdeg_other : ∀ a : A, a ≠ a0 → a ≠ aw → H.degree a = 2 := by
    intro a ha_ne0 ha_new
    rcases a.2 with h0 | ⟨haP, hra⟩
    · exact False.elim (ha_ne0 (Subtype.ext h0))
    · have ha_ne_w : a.1 ≠ w := fun h ↦ ha_new (Subtype.ext h)
      have hclosed_a : ∀ y : V, IsMetamour G a.1 y → y ∈ A := by
        intro y hmy
        obtain ⟨_, _, mid, ha_mid, hmid_y⟩ := isMetamour_iff.mp hmy
        have hmidP : mid ∈ P := by
          intro hmem; rw [mem_range_fin3] at hmem
          rcases hmem with rfl | rfl | rfl
          · rcases claimD_v1_neighbors hconn hreg hM hγ hmax hw hw0 ha_mid.symm with h | h | h
            · exact haP ⟨1, h.symm⟩
            · exact haP ⟨2, h.symm⟩
            · exact ha_ne_w h
          · rcases hv1_nb a.1 ha_mid.symm with h | h
            · exact haP ⟨0, h.symm⟩
            · exact haP ⟨2, h.symm⟩
          · rcases hv2_nb a.1 ha_mid.symm with h | h | h
            · exact haP ⟨0, h.symm⟩
            · exact haP ⟨1, h.symm⟩
            · exact hnot_reach (by simpa [h] using hra)
        have hrmid : Gp.Reachable ⟨w, hw⟩ ⟨mid, hmidP⟩ := hra.trans (Adj.reachable ha_mid)
        by_cases hyr : y ∈ Set.range γ
        · rw [mem_range_fin3] at hyr
          rcases hyr with rfl | rfl | rfl
          · exact Or.inl rfl
          · rcases hv1_nb mid hmid_y.symm with h | h
            · exact False.elim (hmidP ⟨0, h.symm⟩)
            · exact False.elim (hmidP ⟨2, h.symm⟩)
          · rcases hv2_nb mid hmid_y.symm with h | h | h
            · exact False.elim (hmidP ⟨0, h.symm⟩)
            · exact False.elim (hmidP ⟨1, h.symm⟩)
            · exact False.elim (hnot_reach (by simpa [h] using hrmid))
        · exact Or.inr ⟨hyr, hrmid.trans (Adj.reachable hmid_y)⟩
      obtain ⟨y₁, y₂, hy12, hmy1, hmy2⟩ := exists_two_metamours hreg a.1
      let by₁ : A := ⟨y₁, hclosed_a y₁ hmy1⟩
      let by₂ : A := ⟨y₂, hclosed_a y₂ hmy2⟩
      have hb12 : by₁ ≠ by₂ := fun h ↦ hy12 (congr_arg Subtype.val h)
      have hnb : H.neighborFinset a = {by₁, by₂} := by
        ext b; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hb ↦ ?_, fun h ↦ ?_⟩
        · rcases eq_or_eq_of_isMetamour hreg hmy1 hmy2 hy12 (metamourGraph_adj.mp hb) with h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
        · rcases h with rfl | rfl
          · exact metamourGraph_adj.mpr hmy1
          · exact metamourGraph_adj.mpr hmy2
      rw [SimpleGraph.degree, hnb, Finset.card_pair hb12]
  have hsum := H.sum_degrees_eq_twice_card_edges
  have ha0_univ : a0 ∈ (Finset.univ : Finset A) := Finset.mem_univ a0
  have haw_er : aw ∈ (Finset.univ : Finset A).erase a0 :=
    Finset.mem_erase.mpr ⟨haw_ne_a0, Finset.mem_univ aw⟩
  rw [← Finset.add_sum_erase _ _ ha0_univ, ← Finset.add_sum_erase _ _ haw_er, hdeg_0, hdeg_w]
    at hsum
  have hrest :
      ∑ x ∈ ((Finset.univ : Finset A).erase a0).erase aw, H.degree x =
        ∑ _ ∈ ((Finset.univ : Finset A).erase a0).erase aw, 2 := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    exact hdeg_other x hx.2.1 hx.1
  rw [hrest, Finset.sum_const_nat (fun _ _ ↦ rfl)] at hsum
  omega

private lemma claimD_r_eq_three [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V)))
    {γ : Fin 3 → V} (hγ : IsCycleMap G γ)
    (hmax : ∀ {k : ℕ} [NeZero k] (γ' : Fin k → V), IsCycleMap G γ' → k ≤ 3)
    {w : V} (hw : w ∉ Set.range γ) (hw0 : G.Adj w (γ 0)) :
    Nonempty (G ≃g graphH6a) := by
  obtain ⟨v₂', hv₂'_out, ha1_v2p⟩ := claimD_exists_ext_neighbor hconn hreg hM hγ hmax hw hw0
  obtain ⟨v₃', hv₃'_rev, ha2_v3p⟩ :
      ∃ u ∉ Set.range (fun i ↦ γ (-i)), G.Adj (γ 2) u :=
    claimD_exists_ext_neighbor hconn hreg hM hγ.rev hmax ((range_rev γ).symm ▸ hw) hw0
  have hv₃'_out : v₃' ∉ Set.range γ := by rwa [range_rev] at hv₃'_rev
  obtain ⟨hm_w2, hm_w1⟩ : IsMetamour G w (γ 2) ∧ IsMetamour G w (γ 1) :=
    claimA_metamours hconn hreg hM hγ hmax hw hw0
  obtain ⟨hm_v2p_0, hm_v2p_2⟩ : IsMetamour G v₂' (γ 0) ∧ IsMetamour G v₂' (γ 2) :=
    claimA_metamours hconn hreg hM hγ hmax hv₂'_out ha1_v2p.symm
  obtain ⟨hm_v3p_1, hm_v3p_0⟩ : IsMetamour G v₃' (γ 1) ∧ IsMetamour G v₃' (γ 0) :=
    claimA_metamours hconn hreg hM hγ hmax hv₃'_out ha2_v3p.symm
  have hw_ne_v2p : w ≠ v₂' := fun h ↦ hm_v2p_0.not_adj (h ▸ hw0)
  have hw_ne_v3p : w ≠ v₃' := fun h ↦ hm_v3p_0.not_adj (h ▸ hw0)
  have hv2p_ne_v3p : v₂' ≠ v₃' := fun h ↦ hm_v3p_1.not_adj (h ▸ ha1_v2p.symm)
  have hn_Four : ∀ {x y : V} {i j : Fin 3}, i ≠ j → x ∉ Set.range γ → y ∉ Set.range γ →
      x ≠ y → G.Adj x (γ i) → G.Adj y (γ j) → G.Adj (γ i) (γ j) → ¬G.Adj x y := by
    intro x y i j hij hx hy hxy hxi hyj hij_adj hxy_adj
    let γ4 : Fin 4 → V := ![x, y, γ j, γ i]
    have hγ4 : IsCycleMap G γ4 := by
      refine ⟨by omega, ?_, ?_⟩
      · rw [← List.nodup_ofFn]
        simp [γ4, hxy, hij.symm, hγ.injective.eq_iff,
          show ∀ k, x ≠ γ k from fun k h ↦ hx ⟨k, h.symm⟩,
          show ∀ k, y ≠ γ k from fun k h ↦ hy ⟨k, h.symm⟩]
      · intro k; fin_cases k; exacts [hxy_adj, hyj, hij_adj.symm, hxi.symm]
    have hle := hmax γ4 hγ4; omega
  have hn_w_v2p : ¬G.Adj w v₂' :=
    hn_Four (by decide) hw hv₂'_out hw_ne_v2p hw0 ha1_v2p.symm hγ.adj_zero_one
  have hn_w_v3p : ¬G.Adj w v₃' :=
    hn_Four (by decide) hw hv₃'_out hw_ne_v3p hw0 ha2_v3p.symm (hγ.adj_succ 2).symm
  have hn_v2p_v3p : ¬G.Adj v₂' v₃' :=
    hn_Four (by decide) hv₂'_out hv₃'_out hv2p_ne_v3p ha1_v2p.symm ha2_v3p.symm (hγ.adj_succ 1)
  have hall := metamour_closed_forall_mem hconn hreg hM
    (S := {γ 0, γ 1, γ 2, w, v₂', v₃'}) ⟨γ 0, by simp⟩ ?_
  · let f : Fin 6 → V := ![γ 0, γ 1, γ 2, w, v₂', v₃']
    refine ⟨isoOfUpperTriangular f ?_ ?_ ?_⟩
    · rw [← List.nodup_ofFn]
      simp [f, hγ.injective.eq_iff, hw_ne_v2p, hw_ne_v3p, hv2p_ne_v3p,
        show ∀ i, γ i ≠ w from fun i h ↦ hw ⟨i, h⟩,
        show ∀ i, γ i ≠ v₂' from fun i h ↦ hv₂'_out ⟨i, h⟩,
        show ∀ i, γ i ≠ v₃' from fun i h ↦ hv₃'_out ⟨i, h⟩]
    · intro v
      rcases hall v with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
    · have ha01 : G.Adj (γ 0) (γ 1) := hγ.adj_zero_one
      have ha12 : G.Adj (γ 1) (γ 2) := hγ.adj_succ 1
      have ha02 : G.Adj (γ 0) (γ 2) := (hγ.adj_succ 2).symm
      have ha0w : G.Adj (γ 0) w := hw0.symm
      have hn0_v2p : ¬G.Adj (γ 0) v₂' := fun h ↦ hm_v2p_0.not_adj h.symm
      have hn0_v3p : ¬G.Adj (γ 0) v₃' := fun h ↦ hm_v3p_0.not_adj h.symm
      have hn1_w : ¬G.Adj (γ 1) w := fun h ↦ hm_w1.not_adj h.symm
      have hn1_v3p : ¬G.Adj (γ 1) v₃' := fun h ↦ hm_v3p_1.not_adj h.symm
      have hn2_w : ¬G.Adj (γ 2) w := fun h ↦ hm_w2.not_adj h.symm
      have hn2_v2p : ¬G.Adj (γ 2) v₂' := fun h ↦ hm_v2p_2.not_adj h.symm
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals try exact absurd hij (by decide)
      all_goals
        simp [f, graphH6a_def, edgeListGraph_adj, ha01, ha02, ha0w, hn0_v2p, hn0_v3p,
          ha12, hn1_w, ha1_v2p, hn1_v3p, hn2_w, hn2_v2p, ha2_v3p, hn_w_v2p, hn_w_v3p,
          hn_v2p_v3p]
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have h01_ne : γ 0 ≠ γ 1 := fun h ↦ by have := hγ.injective h; nomatch this
    have h02_ne : γ 0 ≠ γ 2 := fun h ↦ by have := hγ.injective h; nomatch this
    have h12_ne : γ 1 ≠ γ 2 := fun h ↦ by have := hγ.injective h; nomatch this
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨v₂', by simp, v₃', by simp, hv2p_ne_v3p, hm_v2p_0.symm, hm_v3p_0.symm⟩
    · exact ⟨w, by simp, v₃', by simp, hw_ne_v3p, hm_w1.symm, hm_v3p_1.symm⟩
    · exact ⟨w, by simp, v₂', by simp, hw_ne_v2p, hm_w2.symm, hm_v2p_2.symm⟩
    · exact ⟨γ 1, by simp, γ 2, by simp, h12_ne, hm_w1, hm_w2⟩
    · exact ⟨γ 0, by simp, γ 2, by simp, h02_ne, hm_v2p_0, hm_v2p_2⟩
    · exact ⟨γ 0, by simp, γ 1, by simp, h01_ne, hm_v3p_0, hm_v3p_1⟩

/-! ### 5. Claims E, F, and G: Cycle-Length Bounds for `r ≥ 4` -/

private lemma claimE_not_adj_zero [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V)))
    {r : ℕ} [NeZero r] {γ : Fin r → V} (hγ : IsCycleMap G γ)
    (hmax : ∀ {k : ℕ} [NeZero k] (γ' : Fin k → V), IsCycleMap G γ' → k ≤ r)
    {w : V} (hw : w ∉ Set.range γ) (hw0 : G.Adj w (γ 0))
    {i : Fin r} (hi0 : i ≠ 0) (hi1 : i ≠ 1) (him1 : i ≠ -1) :
    ¬G.Adj (γ 0) (γ i) := by
  intro hadj
  have hr3 := hγ.three_le
  obtain ⟨hm_wm1, hm_w1⟩ := claimA_metamours hconn hreg hM hγ hmax hw hw0
  rw [zero_sub] at hm_wm1; rw [zero_add] at hm_w1
  have hnot_wi : ¬G.Adj w (γ i) := fun hwi ↦
    hi0 (claimA_unique_cycle_neighbor hconn hreg hM hγ hmax hw hwi hw0)
  have hm_wi : IsMetamour G w (γ i) :=
    isMetamour_iff.mpr ⟨fun h ↦ hw ⟨i, h.symm⟩, hnot_wi, γ 0, hw0, hadj⟩
  have h1_m1 : γ 1 ≠ γ (-1) := fun h ↦ by
    have := congr_arg Fin.val (hγ.injective h); rw [hγ.val_one, hγ.val_neg_one] at this; omega
  exact three_metamours_false hreg hm_w1 hm_wm1 hm_wi h1_m1
    (fun h ↦ hi1 (hγ.injective h).symm) (fun h ↦ him1 (hγ.injective h).symm)

private lemma claimE_metamours_zero [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V)))
    {r : ℕ} [NeZero r] (hr4 : 4 ≤ r) {γ : Fin r → V} (hγ : IsCycleMap G γ)
    (hmax : ∀ {k : ℕ} [NeZero k] (γ' : Fin k → V), IsCycleMap G γ' → k ≤ r)
    {w : V} (hw : w ∉ Set.range γ) (hw0 : G.Adj w (γ 0)) :
    IsMetamour G (γ 0) (γ 2) ∧ IsMetamour G (γ 0) (γ (-2)) := by
  have h1_val := hγ.val_one; have hm1_val := hγ.val_neg_one
  obtain ⟨h1p1, hm1m1, h2_val, hm2_val⟩ := hγ.two_vals hr4
  have h2_ne0 : (2 : Fin r) ≠ 0 := fun h ↦ by
    have := congr_arg Fin.val h; rw [h2_val, Fin.val_zero] at this; omega
  have h2_ne1 : (2 : Fin r) ≠ 1 := fun h ↦ by
    have := congr_arg Fin.val h; rw [h2_val, h1_val] at this; omega
  have h2_nem1 : (2 : Fin r) ≠ -1 := fun h ↦ by
    have := congr_arg Fin.val h; rw [h2_val, hm1_val] at this; omega
  have hm2_ne0 : (-2 : Fin r) ≠ 0 := fun h ↦ by
    have := congr_arg Fin.val h; rw [hm2_val, Fin.val_zero] at this; omega
  have hm2_ne1 : (-2 : Fin r) ≠ 1 := fun h ↦ by
    have := congr_arg Fin.val h; rw [hm2_val, h1_val] at this; omega
  have hm2_nem1 : (-2 : Fin r) ≠ -1 := fun h ↦ by
    have := congr_arg Fin.val h; rw [hm2_val, hm1_val] at this; omega
  refine ⟨isMetamour_iff.mpr ⟨fun h ↦ h2_ne0 (hγ.injective h).symm,
      claimE_not_adj_zero hconn hreg hM hγ hmax hw hw0 h2_ne0 h2_ne1 h2_nem1,
      γ 1, hγ.adj_zero_one, h1p1 ▸ hγ.adj_succ 1⟩,
    isMetamour_iff.mpr ⟨fun h ↦ hm2_ne0 (hγ.injective h).symm,
      claimE_not_adj_zero hconn hreg hM hγ hmax hw hw0 hm2_ne0 hm2_ne1 hm2_nem1,
      γ (-1), hγ.adj_zero_neg_one, hm1m1 ▸ hγ.adj_pred (-1)⟩⟩

private lemma claimF_r_ne_four [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V)))
    {γ : Fin 4 → V} (hγ : IsCycleMap G γ)
    (hmax : ∀ {k : ℕ} [NeZero k] (γ' : Fin k → V), IsCycleMap G γ' → k ≤ 4)
    {w : V} (hw : w ∉ Set.range γ) (hw0 : G.Adj w (γ 0)) : False := by
  obtain ⟨hm02, _⟩ := claimE_metamours_zero hconn hreg hM (by omega) hγ hmax hw hw0
  obtain ⟨hm_w3, hm_w1⟩ : IsMetamour G w (γ 3) ∧ IsMetamour G w (γ 1) :=
    claimA_metamours hconn hreg hM hγ hmax hw hw0
  have hno2 : ∀ u ∉ Set.range γ, ¬G.Adj u (γ 2) := by
    intro u hu ha
    obtain ⟨hm_u1, hm_u3⟩ : IsMetamour G u (γ 1) ∧ IsMetamour G u (γ 3) :=
      claimA_metamours hconn hreg hM hγ hmax hu ha
    have hwu : w ≠ u := fun h ↦ by
      have := claimA_unique_cycle_neighbor hconn hreg hM hγ hmax hw hw0 (h ▸ ha); nomatch this
    have h13 : γ 1 ≠ γ 3 := fun h ↦ by have := hγ.injective h; nomatch this
    exact no_metamour_four_cycle hconn hreg hM hwu h13 hm_w1 hm_u1.symm hm_u3 hm_w3.symm
      (fun h ↦ hw ⟨0, h⟩) (fun h ↦ by have := hγ.injective h; nomatch this)
      (fun h ↦ hu ⟨0, h⟩) (fun h ↦ by have := hγ.injective h; nomatch this)
  have hno1 : ∀ u ∉ Set.range γ, ¬G.Adj u (γ 1) := by
    intro u hu ha
    obtain ⟨hm_u0, hm_u2⟩ : IsMetamour G u (γ 0) ∧ IsMetamour G u (γ 2) :=
      claimA_metamours hconn hreg hM hγ hmax hu ha
    exact no_metamour_triangle hconn hreg hM hm_u0 hm02 hm_u2.symm
      (fun h ↦ by
        have := claimA_unique_cycle_neighbor hconn hreg hM hγ hmax hw hw0 (h ▸ ha); nomatch this)
      (fun h ↦ hw ⟨0, h.symm⟩) (fun h ↦ hw ⟨2, h.symm⟩)
  have hno3 : ∀ u ∉ Set.range γ, ¬G.Adj u (γ 3) := by
    intro u hu ha
    obtain ⟨hm_u2, hm_u0⟩ : IsMetamour G u (γ 2) ∧ IsMetamour G u (γ 0) :=
      claimA_metamours hconn hreg hM hγ hmax hu ha
    exact no_metamour_triangle hconn hreg hM hm_u0 hm02 hm_u2.symm
      (fun h ↦ by
        have := claimA_unique_cycle_neighbor hconn hreg hM hγ hmax hw hw0 (h ▸ ha); nomatch this)
      (fun h ↦ hw ⟨0, h.symm⟩) (fun h ↦ hw ⟨2, h.symm⟩)
  obtain ⟨z, hz_ne0, hm2z⟩ := exists_second_metamour hreg hm02.symm
  obtain ⟨hz_ne2, hnot_2z, mid, h2_mid, hmid_z⟩ := isMetamour_iff.mp hm2z
  have hz_out : z ∉ Set.range γ := by
    rintro ⟨i, rfl⟩
    fin_cases i
    · exact hz_ne0 rfl
    · exact hnot_2z (hγ.adj_succ 1).symm
    · exact hz_ne2 rfl
    · exact hnot_2z (hγ.adj_succ 2)
  by_cases hmid_r : mid ∈ Set.range γ
  · obtain ⟨i, rfl⟩ := hmid_r
    fin_cases i
    · exact hm02.not_adj h2_mid.symm
    · exact hno1 z hz_out hmid_z.symm
    · exact G.irrefl h2_mid
    · exact hno3 z hz_out hmid_z.symm
  · exact hno2 mid hmid_r h2_mid.symm

private lemma claimG_r_eq_five_or_six [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V)))
    {r : ℕ} [NeZero r] (hr5 : 5 ≤ r) {γ : Fin r → V} (hγ : IsCycleMap G γ)
    (hmax : ∀ {k : ℕ} [NeZero k] (γ' : Fin k → V), IsCycleMap G γ' → k ≤ r)
    {w : V} (hw : w ∉ Set.range γ) (hw0 : G.Adj w (γ 0)) :
    r = 5 ∨ (r = 6 ∧ G.Adj (γ 1) (γ (-2)) ∧ IsMetamour G (γ 1) w ∧ IsMetamour G (γ 1) (γ 3)) := by
  obtain ⟨hm02, hm0_m2⟩ := claimE_metamours_zero hconn hreg hM (by omega) hγ hmax hw hw0
  obtain ⟨_, hm_w1⟩ := claimA_metamours hconn hreg hM hγ hmax hw hw0
  rw [zero_add] at hm_w1
  have h1_val := hγ.val_one; have hm1_val := hγ.val_neg_one
  obtain ⟨h1p1, hm1m1, h2_val, hm2_val⟩ := hγ.two_vals (by omega)
  have h2_ne_m2 : γ 2 ≠ γ (-2) := fun h ↦ by
    have := congr_arg Fin.val (hγ.injective h); rw [h2_val, hm2_val] at this; omega
  have h1_nb : ∀ i : Fin r, G.Adj (γ 1) (γ i) → i = 0 ∨ i = 2 ∨ i = -2 ∨ i = -1 := by
    intro i hai
    by_contra hnot; push Not at hnot
    have hi1 : i ≠ 1 := fun h ↦ G.irrefl (h ▸ hai)
    have hnot_0i := claimE_not_adj_zero hconn hreg hM hγ hmax hw hw0 hnot.1 hi1 hnot.2.2.2
    have hm0i : IsMetamour G (γ 0) (γ i) :=
      isMetamour_iff.mpr ⟨fun h ↦ hnot.1 (hγ.injective h).symm, hnot_0i, γ 1, hγ.adj_zero_one, hai⟩
    exact three_metamours_false hreg hm02 hm0_m2 hm0i h2_ne_m2
      (fun h ↦ hnot.2.1 (hγ.injective h).symm) (fun h ↦ hnot.2.2.1 (hγ.injective h).symm)
  by_cases hr_eq5 : r = 5
  · exact Or.inl hr_eq5
  · have hr6 : 6 ≤ r := by omega
    have h2p1 : (2 : Fin r) + 1 = 3 := Fin.ext (by
      change ((2 : Fin r).1 + (1 : Fin r).1) % r = 3 % r
      rw [h2_val, h1_val])
    have h3_val : (3 : Fin r).1 = 3 := by
      rw [← h2p1, Fin.val_add, h2_val, h1_val, Nat.mod_eq_of_lt (by omega)]
    have hnot_13 : ¬G.Adj (γ 1) (γ 3) := by
      intro ha
      rcases h1_nb 3 ha with h | h | h | h <;>
        (have := congr_arg Fin.val h
         simp only [h3_val, Fin.val_zero, h2_val, hm2_val, hm1_val] at this; omega)
    have h1_ne3 : γ 1 ≠ γ 3 := fun h ↦ by
      have := congr_arg Fin.val (hγ.injective h); rw [h1_val, h3_val] at this; omega
    have hm13 : IsMetamour G (γ 1) (γ 3) :=
      isMetamour_iff.mpr ⟨h1_ne3, hnot_13, γ 2, h1p1 ▸ hγ.adj_succ 1, h2p1 ▸ hγ.adj_succ 2⟩
    have ha1_m1 : G.Adj (γ 1) (γ (-1)) := claimC_adj_one_neg_one hconn hreg hM hγ hmax hw hw0
    by_cases ha1_m2 : G.Adj (γ 1) (γ (-2))
    · by_cases hr_eq6 : r = 6
      · exact Or.inr ⟨hr_eq6, ha1_m2, hm_w1.symm, hm13⟩
      · have hr7 : 7 ≤ r := by omega
        have hm2m1 : (-2 : Fin r) - 1 = -3 := by rw [sub_eq_add_neg, ← neg_add, h2p1]
        have hm3_val : (-3 : Fin r).1 = r - 3 := by
          simp only [Fin.neg_def, h3_val]; exact Nat.mod_eq_of_lt (by omega)
        have hnot_1_m3 : ¬G.Adj (γ 1) (γ (-3)) := by
          intro ha
          rcases h1_nb (-3) ha with h | h | h | h <;>
            (have := congr_arg Fin.val h
             simp only [hm3_val, Fin.val_zero, h2_val, hm2_val, hm1_val] at this; omega)
        have h1_ne_m3 : γ 1 ≠ γ (-3) := fun h ↦ by
          have := congr_arg Fin.val (hγ.injective h); rw [h1_val, hm3_val] at this; omega
        have hm1_m3 : IsMetamour G (γ 1) (γ (-3)) :=
          isMetamour_iff.mpr ⟨h1_ne_m3, hnot_1_m3, γ (-2), ha1_m2, hm2m1 ▸ hγ.adj_pred (-2)⟩
        exact False.elim (three_metamours_false hreg hm_w1.symm hm13 hm1_m3
          (fun h ↦ hw ⟨3, h.symm⟩) (fun h ↦ hw ⟨-3, h.symm⟩)
          (fun h ↦ by
            have := congr_arg Fin.val (hγ.injective h); rw [h3_val, hm3_val] at this; omega))
    · have h1_ne_m2 : γ 1 ≠ γ (-2) := fun h ↦ by
        have := congr_arg Fin.val (hγ.injective h); rw [h1_val, hm2_val] at this; omega
      have hm1_m2 : IsMetamour G (γ 1) (γ (-2)) :=
        isMetamour_iff.mpr ⟨h1_ne_m2, ha1_m2, γ (-1), ha1_m1, hm1m1 ▸ hγ.adj_pred (-1)⟩
      exact False.elim (three_metamours_false hreg hm_w1.symm hm13 hm1_m2
        (fun h ↦ hw ⟨3, h.symm⟩) (fun h ↦ hw ⟨-2, h.symm⟩)
        (fun h ↦ by
          have := congr_arg Fin.val (hγ.injective h); rw [h3_val, hm2_val] at this; omega))

/-! ### 6. Claims H (`r = 5`), I (`r = 6`), and Main Characterization -/

private lemma claimH1_setup [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V)))
    {γ : Fin 5 → V} (hγ : IsCycleMap G γ)
    (hmax : ∀ {k : ℕ} [NeZero k] (γ' : Fin k → V), IsCycleMap G γ' → k ≤ 5)
    {w : V} (hw : w ∉ Set.range γ) (hw0 : G.Adj w (γ 0)) :
    IsMetamour G (γ 0) (γ 2) ∧ IsMetamour G (γ 0) (γ 3) ∧
      IsMetamour G w (γ 4) ∧ IsMetamour G w (γ 1) ∧ G.Adj (γ 1) (γ 4) ∧
      ¬G.Adj w (γ 2) ∧ ¬G.Adj w (γ 3) ∧
      (∀ u ∉ Set.range γ, ¬G.Adj u (γ 1)) ∧ (∀ u ∉ Set.range γ, ¬G.Adj u (γ 4)) := by
  obtain ⟨hm02, hm03⟩ : IsMetamour G (γ 0) (γ 2) ∧ IsMetamour G (γ 0) (γ 3) :=
    claimE_metamours_zero hconn hreg hM (by omega) hγ hmax hw hw0
  obtain ⟨hm_w4, hm_w1⟩ : IsMetamour G w (γ 4) ∧ IsMetamour G w (γ 1) :=
    claimA_metamours hconn hreg hM hγ hmax hw hw0
  have ha14 : G.Adj (γ 1) (γ 4) := claimC_adj_one_neg_one hconn hreg hM hγ hmax hw hw0
  have hnw2 : ¬G.Adj w (γ 2) := fun h ↦ by
    have := claimA_unique_cycle_neighbor hconn hreg hM hγ hmax hw hw0 h; nomatch this
  have hnw3 : ¬G.Adj w (γ 3) := fun h ↦ by
    have := claimA_unique_cycle_neighbor hconn hreg hM hγ hmax hw hw0 h; nomatch this
  have h2_ne3 : γ 2 ≠ γ 3 := fun h ↦ by have := hγ.injective h; nomatch this
  refine ⟨hm02, hm03, hm_w4, hm_w1, ha14, hnw2, hnw3, ?_, ?_⟩
  · intro u hu ha
    obtain ⟨hm_u0, _⟩ : IsMetamour G u (γ 0) ∧ IsMetamour G u (γ 2) :=
      claimA_metamours hconn hreg hM hγ hmax hu ha
    exact three_metamours_false hreg hm02 hm03 hm_u0.symm h2_ne3
      (fun h ↦ hu ⟨2, h⟩) (fun h ↦ hu ⟨3, h⟩)
  · intro u hu ha
    obtain ⟨_, hm_u0⟩ : IsMetamour G u (γ 3) ∧ IsMetamour G u (γ 0) :=
      claimA_metamours hconn hreg hM hγ hmax hu ha
    exact three_metamours_false hreg hm02 hm03 hm_u0.symm h2_ne3
      (fun h ↦ hu ⟨2, h⟩) (fun h ↦ hu ⟨3, h⟩)

private lemma claimH1_neither_chord [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V)))
    {γ : Fin 5 → V} (hγ : IsCycleMap G γ)
    (hmax : ∀ {k : ℕ} [NeZero k] (γ' : Fin k → V), IsCycleMap G γ' → k ≤ 5)
    {w : V} (hw : w ∉ Set.range γ) (hw0 : G.Adj w (γ 0))
    (hn13 : ¬G.Adj (γ 1) (γ 3)) (hn24 : ¬G.Adj (γ 2) (γ 4)) :
    Nonempty (G ≃g graphH6b) := by
  obtain ⟨hm02, hm03, hm_w4, hm_w1, ha14, hnw2, hnw3, _, _⟩ :=
    claimH1_setup hconn hreg hM hγ hmax hw hw0
  have h1_ne3 : γ 1 ≠ γ 3 := fun h ↦ by have := hγ.injective h; nomatch this
  have h2_ne4 : γ 2 ≠ γ 4 := fun h ↦ by have := hγ.injective h; nomatch this
  have hm13 : IsMetamour G (γ 1) (γ 3) :=
    isMetamour_iff.mpr ⟨h1_ne3, hn13, γ 2, hγ.adj_succ 1, hγ.adj_succ 2⟩
  have hm24 : IsMetamour G (γ 2) (γ 4) :=
    isMetamour_iff.mpr ⟨h2_ne4, hn24, γ 3, hγ.adj_succ 2, hγ.adj_succ 3⟩
  have hall := metamour_closed_forall_mem hconn hreg hM
    (S := {γ 0, γ 1, γ 4, w, γ 2, γ 3}) ⟨γ 0, by simp⟩ ?_
  · let f : Fin 6 → V := ![γ 0, γ 1, γ 4, w, γ 2, γ 3]
    refine ⟨isoOfUpperTriangular f ?_ ?_ ?_⟩
    · rw [← List.nodup_ofFn]
      simp [f, hγ.injective.eq_iff, show ∀ i, γ i ≠ w from fun i h ↦ hw ⟨i, h⟩,
        show ∀ i, w ≠ γ i from fun i h ↦ hw ⟨i, h.symm⟩]
    · intro v
      rcases hall v with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
    · have ha01 : G.Adj (γ 0) (γ 1) := hγ.adj_zero_one
      have ha04 : G.Adj (γ 0) (γ 4) := (hγ.adj_succ 4).symm
      have ha0w : G.Adj (γ 0) w := hw0.symm
      have ha12 : G.Adj (γ 1) (γ 2) := hγ.adj_succ 1
      have ha23 : G.Adj (γ 2) (γ 3) := hγ.adj_succ 2
      have ha43 : G.Adj (γ 4) (γ 3) := (hγ.adj_succ 3).symm
      have hn02 := hm02.not_adj; have hn03 := hm03.not_adj
      have hn1w : ¬G.Adj (γ 1) w := fun h ↦ hm_w1.not_adj h.symm
      have hn4w : ¬G.Adj (γ 4) w := fun h ↦ hm_w4.not_adj h.symm
      have hn42 : ¬G.Adj (γ 4) (γ 2) := fun h ↦ hn24 h.symm
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals try exact absurd hij (by decide)
      all_goals
        simp [f, graphH6b_def, edgeListGraph_adj, ha01, ha04, ha0w, hn02, hn03, ha14, hn1w,
          ha12, hn13, hn4w, hn42, ha43, hnw2, hnw3, ha23]
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have h23_ne : γ 2 ≠ γ 3 := fun h ↦ by have := hγ.injective h; nomatch this
    have h14_ne : γ 1 ≠ γ 4 := fun h ↦ by have := hγ.injective h; nomatch this
    have h01_ne : γ 0 ≠ γ 1 := fun h ↦ by have := hγ.injective h; nomatch this
    have h04_ne : γ 0 ≠ γ 4 := fun h ↦ by have := hγ.injective h; nomatch this
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨γ 2, by simp, γ 3, by simp, h23_ne, hm02, hm03⟩
    · exact ⟨w, by simp, γ 3, by simp, fun h ↦ hw ⟨3, h.symm⟩, hm_w1.symm, hm13⟩
    · exact ⟨w, by simp, γ 2, by simp, fun h ↦ hw ⟨2, h.symm⟩, hm_w4.symm, hm24.symm⟩
    · exact ⟨γ 1, by simp, γ 4, by simp, h14_ne, hm_w1, hm_w4⟩
    · exact ⟨γ 0, by simp, γ 4, by simp, h04_ne, hm02.symm, hm24⟩
    · exact ⟨γ 0, by simp, γ 1, by simp, h01_ne, hm03.symm, hm13.symm⟩

private lemma claimH1_one_chord [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V)))
    {γ : Fin 5 → V} (hγ : IsCycleMap G γ)
    (hmax : ∀ {k : ℕ} [NeZero k] (γ' : Fin k → V), IsCycleMap G γ' → k ≤ 5)
    {w : V} (hw : w ∉ Set.range γ) (hw0 : G.Adj w (γ 0))
    (hn13 : ¬G.Adj (γ 1) (γ 3)) (ha24 : G.Adj (γ 2) (γ 4)) :
    Nonempty (G ≃g graphH7a) := by
  obtain ⟨hm02, hm03, hm_w4, hm_w1, ha14, hnw2, hnw3, hno1, hno4⟩ :=
    claimH1_setup hconn hreg hM hγ hmax hw hw0
  have h1_ne3 : γ 1 ≠ γ 3 := fun h ↦ by have := hγ.injective h; nomatch this
  have h2_ne3 : γ 2 ≠ γ 3 := fun h ↦ by have := hγ.injective h; nomatch this
  have h0_ne1 : γ 0 ≠ γ 1 := fun h ↦ by have := hγ.injective h; nomatch this
  have h1_ne4 : γ 1 ≠ γ 4 := fun h ↦ by have := hγ.injective h; nomatch this
  have hm13 : IsMetamour G (γ 1) (γ 3) :=
    isMetamour_iff.mpr ⟨h1_ne3, hn13, γ 2, hγ.adj_succ 1, hγ.adj_succ 2⟩
  have hno2 : ∀ u ∉ Set.range γ, ¬G.Adj u (γ 2) := by
    intro u hu ha
    obtain ⟨_, hm_u3⟩ : IsMetamour G u (γ 1) ∧ IsMetamour G u (γ 3) :=
      claimA_metamours hconn hreg hM hγ hmax hu ha
    exact three_metamours_false hreg hm03.symm hm13.symm hm_u3.symm h0_ne1
      (fun h ↦ hu ⟨0, h⟩) (fun h ↦ hu ⟨1, h⟩)
  obtain ⟨v₄', hv4p_ne0, hm2_v4p⟩ := exists_second_metamour hreg hm02.symm
  obtain ⟨hv4p_ne2, hnot_2_v4p, mid, h2_mid, hmid_v4p⟩ := isMetamour_iff.mp hm2_v4p
  have hv4p_out : v₄' ∉ Set.range γ := by
    rintro ⟨i, rfl⟩; fin_cases i
    · exact hv4p_ne0 rfl
    · exact hnot_2_v4p (hγ.adj_succ 1).symm
    · exact hv4p_ne2 rfl
    · exact hnot_2_v4p (hγ.adj_succ 2)
    · exact hnot_2_v4p ha24
  have hv4p_ne_w : v₄' ≠ w := by
    rintro rfl
    rcases eq_or_eq_of_isMetamour hreg hm_w1 hm_w4 h1_ne4 hm2_v4p.symm with h | h <;>
      (have := hγ.injective h; nomatch this)
  have ha3_v4p : G.Adj (γ 3) v₄' := by
    by_cases hmid_r : mid ∈ Set.range γ
    · obtain ⟨i, rfl⟩ := hmid_r; fin_cases i
      · exact False.elim (hm02.not_adj h2_mid.symm)
      · exact False.elim (hno1 v₄' hv4p_out hmid_v4p.symm)
      · exact False.elim (G.irrefl h2_mid)
      · exact hmid_v4p
      · exact False.elim (hno4 v₄' hv4p_out hmid_v4p.symm)
    · exact False.elim (hno2 mid hmid_r h2_mid.symm)
  obtain ⟨hm_v4p_2, hm_v4p_4⟩ : IsMetamour G v₄' (γ 2) ∧ IsMetamour G v₄' (γ 4) :=
    claimA_metamours hconn hreg hM hγ hmax hv4p_out ha3_v4p.symm
  have hn_v4p_0 : ¬G.Adj v₄' (γ 0) := fun h ↦ by
    have := claimA_unique_cycle_neighbor hconn hreg hM hγ hmax hv4p_out h ha3_v4p.symm; nomatch this
  have hn_w_v4p : ¬G.Adj w v₄' := by
    intro h
    have hm0_v4p : IsMetamour G (γ 0) v₄' :=
      isMetamour_iff.mpr ⟨fun heq ↦ hv4p_out ⟨0, heq⟩, fun ha ↦ hn_v4p_0 ha.symm, w, hw0.symm, h⟩
    exact three_metamours_false hreg hm02 hm03 hm0_v4p h2_ne3
      (fun heq ↦ hv4p_out ⟨2, heq⟩) (fun heq ↦ hv4p_out ⟨3, heq⟩)
  have hall := metamour_closed_forall_mem hconn hreg hM
    (S := {w, γ 0, γ 1, γ 4, γ 2, γ 3, v₄'}) ⟨w, by simp⟩ ?_
  · let f : Fin 7 → V := ![w, γ 0, γ 1, γ 4, γ 2, γ 3, v₄']
    refine ⟨isoOfUpperTriangular f ?_ ?_ ?_⟩
    · rw [← List.nodup_ofFn]
      simp [f, hγ.injective.eq_iff, hv4p_ne_w.symm,
        show ∀ i, w ≠ γ i from fun i h ↦ hw ⟨i, h.symm⟩,
        show ∀ i, γ i ≠ v₄' from fun i h ↦ hv4p_out ⟨i, h⟩]
    · intro v
      rcases hall v with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩]
    · have ha01 : G.Adj (γ 0) (γ 1) := hγ.adj_zero_one
      have ha04 : G.Adj (γ 0) (γ 4) := (hγ.adj_succ 4).symm
      have ha12 : G.Adj (γ 1) (γ 2) := hγ.adj_succ 1
      have ha23 : G.Adj (γ 2) (γ 3) := hγ.adj_succ 2
      have ha43 : G.Adj (γ 4) (γ 3) := (hγ.adj_succ 3).symm
      have ha42 := ha24.symm
      have hnw1 := hm_w1.not_adj; have hnw4 := hm_w4.not_adj
      have hn02 := hm02.not_adj; have hn03 := hm03.not_adj
      have hn0_v4p : ¬G.Adj (γ 0) v₄' := fun h ↦ hn_v4p_0 h.symm
      have hn1_v4p : ¬G.Adj (γ 1) v₄' := fun h ↦ hno1 v₄' hv4p_out h.symm
      have hn4_v4p : ¬G.Adj (γ 4) v₄' := fun h ↦ hno4 v₄' hv4p_out h.symm
      have hn2_v4p : ¬G.Adj (γ 2) v₄' := fun h ↦ hm_v4p_2.not_adj h.symm
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals try exact absurd hij (by decide)
      all_goals
        simp [f, graphH7a_def, edgeListGraph_adj, hw0, hnw1, hnw4, hnw2, hnw3, hn_w_v4p,
          ha01, ha04, hn02, hn03, hn0_v4p, ha14, ha12, hn13, hn1_v4p, ha42, ha43, hn4_v4p,
          ha23, hn2_v4p, ha3_v4p]
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have h24_ne : γ 2 ≠ γ 4 := fun h ↦ by have := hγ.injective h; nomatch this
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨γ 1, by simp, γ 4, by simp, h1_ne4, hm_w1, hm_w4⟩
    · exact ⟨γ 2, by simp, γ 3, by simp, h2_ne3, hm02, hm03⟩
    · exact ⟨w, by simp, γ 3, by simp, fun h ↦ hw ⟨3, h.symm⟩, hm_w1.symm, hm13⟩
    · exact ⟨w, by simp, v₄', by simp, hv4p_ne_w.symm, hm_w4.symm, hm_v4p_4.symm⟩
    · exact ⟨γ 0, by simp, v₄', by simp, fun h ↦ hv4p_out ⟨0, h⟩, hm02.symm, hm_v4p_2.symm⟩
    · exact ⟨γ 0, by simp, γ 1, by simp, h0_ne1, hm03.symm, hm13.symm⟩
    · exact ⟨γ 2, by simp, γ 4, by simp, h24_ne, hm_v4p_2, hm_v4p_4⟩

private lemma claimH1_both_chords_false [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V)))
    {γ : Fin 5 → V} (hγ : IsCycleMap G γ)
    (hmax : ∀ {k : ℕ} [NeZero k] (γ' : Fin k → V), IsCycleMap G γ' → k ≤ 5)
    {w : V} (hw : w ∉ Set.range γ) (hw0 : G.Adj w (γ 0))
    (ha13 : G.Adj (γ 1) (γ 3)) (ha24 : G.Adj (γ 2) (γ 4)) : False := by
  obtain ⟨_, _, hm_w4, hm_w1, ha14, _, _, hno1, hno4⟩ :=
    claimH1_setup hconn hreg hM hγ hmax hw hw0
  have h1_ne4 : γ 1 ≠ γ 4 := fun h ↦ by have := hγ.injective h; nomatch this
  have hno0 : ∀ u ∉ Set.range γ, u ≠ w → ¬G.Adj u (γ 0) := by
    intro u hu huw ha
    obtain ⟨hm_u4, hm_u1⟩ : IsMetamour G u (γ 4) ∧ IsMetamour G u (γ 1) :=
      claimA_metamours hconn hreg hM hγ hmax hu ha
    exact no_metamour_four_cycle hconn hreg hM (Ne.symm huw) h1_ne4
      hm_w1 hm_u1.symm hm_u4 hm_w4.symm
      (fun h ↦ hw ⟨0, h⟩) (fun h ↦ by have := hγ.injective h; nomatch this)
      (fun h ↦ hu ⟨0, h⟩) (fun h ↦ by have := hγ.injective h; nomatch this)
  have hno2 : ∀ u ∉ Set.range γ, ¬G.Adj u (γ 2) := by
    intro u hu ha
    obtain ⟨hm_u1, hm_u3⟩ : IsMetamour G u (γ 1) ∧ IsMetamour G u (γ 3) :=
      claimA_metamours hconn hreg hM hγ hmax hu ha
    have hm_u4 : IsMetamour G u (γ 4) :=
      isMetamour_iff.mpr ⟨fun h ↦ hu ⟨4, h.symm⟩, hno4 u hu, γ 2, ha, ha24⟩
    exact three_metamours_false hreg hm_u1 hm_u3 hm_u4
      (fun h ↦ by have := hγ.injective h; nomatch this)
      (fun h ↦ by have := hγ.injective h; nomatch this)
      (fun h ↦ by have := hγ.injective h; nomatch this)
  have hno3 : ∀ u ∉ Set.range γ, ¬G.Adj u (γ 3) := by
    intro u hu ha
    obtain ⟨hm_u2, hm_u4⟩ : IsMetamour G u (γ 2) ∧ IsMetamour G u (γ 4) :=
      claimA_metamours hconn hreg hM hγ hmax hu ha
    have hm_u1 : IsMetamour G u (γ 1) :=
      isMetamour_iff.mpr ⟨fun h ↦ hu ⟨1, h.symm⟩, hno1 u hu, γ 3, ha, ha13.symm⟩
    exact three_metamours_false hreg hm_u1 hm_u2 hm_u4
      (fun h ↦ by have := hγ.injective h; nomatch this)
      (fun h ↦ by have := hγ.injective h; nomatch this)
      (fun h ↦ by have := hγ.injective h; nomatch this)
  obtain ⟨z, hz_new, hm1z⟩ := exists_second_metamour hreg hm_w1.symm
  obtain ⟨hz_ne1, hnot_1z, mid, h1_mid, hmid_z⟩ := isMetamour_iff.mp hm1z
  have hz_out : z ∉ Set.range γ := by
    rintro ⟨i, rfl⟩; fin_cases i
    · exact hnot_1z hγ.adj_zero_one.symm
    · exact hz_ne1 rfl
    · exact hnot_1z (hγ.adj_succ 1)
    · exact hnot_1z ha13
    · exact hnot_1z ha14
  by_cases hmid_r : mid ∈ Set.range γ
  · obtain ⟨i, rfl⟩ := hmid_r; fin_cases i
    · exact hno0 z hz_out hz_new hmid_z.symm
    · exact G.irrefl h1_mid
    · exact hno2 z hz_out hmid_z.symm
    · exact hno3 z hz_out hmid_z.symm
    · exact hno4 z hz_out hmid_z.symm
  · exact hno1 mid hmid_r h1_mid.symm

private lemma claimH2_r_ne_six [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V)))
    {γ : Fin 6 → V} (hγ : IsCycleMap G γ)
    (hmax : ∀ {k : ℕ} [NeZero k] (γ' : Fin k → V), IsCycleMap G γ' → k ≤ 6)
    {w : V} (hw : w ∉ Set.range γ) (hw0 : G.Adj w (γ 0))
    (ha14 : G.Adj (γ 1) (γ 4)) (hm_1w : IsMetamour G (γ 1) w)
    (hm13 : IsMetamour G (γ 1) (γ 3)) : False := by
  obtain ⟨hm02, hm04⟩ : IsMetamour G (γ 0) (γ 2) ∧ IsMetamour G (γ 0) (γ 4) :=
    claimE_metamours_zero hconn hreg hM (by omega) hγ hmax hw hw0
  obtain ⟨hm_w5, _⟩ : IsMetamour G w (γ 5) ∧ IsMetamour G w (γ 1) :=
    claimA_metamours hconn hreg hM hγ hmax hw hw0
  have h2_ne4 : γ 2 ≠ γ 4 := fun h ↦ by have := hγ.injective h; nomatch this
  have h1_ne5 : γ 1 ≠ γ 5 := fun h ↦ by have := hγ.injective h; nomatch this
  have ha24 : G.Adj (γ 2) (γ 4) := by
    by_contra hn24
    have hm24 : IsMetamour G (γ 2) (γ 4) :=
      isMetamour_iff.mpr ⟨h2_ne4, hn24, γ 3, hγ.adj_succ 2, hγ.adj_succ 3⟩
    exact no_metamour_triangle hconn hreg hM hm02 hm24 hm04.symm
      (fun h ↦ hw ⟨0, h.symm⟩) (fun h ↦ hw ⟨2, h.symm⟩) (fun h ↦ hw ⟨4, h.symm⟩)
  have ha35 : G.Adj (γ 3) (γ 5) := by
    by_contra hn35
    have h3_ne5 : γ 3 ≠ γ 5 := fun h ↦ by have := hγ.injective h; nomatch this
    have hm35 : IsMetamour G (γ 3) (γ 5) :=
      isMetamour_iff.mpr ⟨h3_ne5, hn35, γ 4, hγ.adj_succ 3, hγ.adj_succ 4⟩
    exact no_metamour_four_cycle hconn hreg hM (fun h ↦ hw ⟨3, h.symm⟩) h1_ne5
      hm_1w.symm hm13 hm35 hm_w5.symm
      (fun h ↦ hw ⟨0, h⟩) (fun h ↦ by have := hγ.injective h; nomatch this)
      (fun h ↦ by have := hγ.injective h; nomatch this)
      (fun h ↦ by have := hγ.injective h; nomatch this)
  have hno1 : ∀ u ∉ Set.range γ, ¬G.Adj u (γ 1) := by
    intro u hu ha
    obtain ⟨hm_u0, _⟩ : IsMetamour G u (γ 0) ∧ IsMetamour G u (γ 2) :=
      claimA_metamours hconn hreg hM hγ hmax hu ha
    exact three_metamours_false hreg hm02 hm04 hm_u0.symm h2_ne4
      (fun h ↦ hu ⟨2, h⟩) (fun h ↦ hu ⟨4, h⟩)
  have hno5 : ∀ u ∉ Set.range γ, ¬G.Adj u (γ 5) := by
    intro u hu ha
    obtain ⟨_, hm_u0⟩ : IsMetamour G u (γ 4) ∧ IsMetamour G u (γ 0) :=
      claimA_metamours hconn hreg hM hγ hmax hu ha
    exact three_metamours_false hreg hm02 hm04 hm_u0.symm h2_ne4
      (fun h ↦ hu ⟨2, h⟩) (fun h ↦ hu ⟨4, h⟩)
  have h0_ext : ∀ u ∉ Set.range γ, G.Adj u (γ 0) → u = w := by
    intro u hu ha
    obtain ⟨_, hm_u1⟩ : IsMetamour G u (γ 5) ∧ IsMetamour G u (γ 1) :=
      claimA_metamours hconn hreg hM hγ hmax hu ha
    rcases eq_or_eq_of_isMetamour hreg hm_1w hm13 (fun h ↦ hw ⟨3, h.symm⟩) hm_u1.symm with
      h | h
    · exact h
    · exact False.elim (hu ⟨3, h.symm⟩)
  have hno2 : ∀ u ∉ Set.range γ, ¬G.Adj u (γ 2) := by
    intro u hu ha
    obtain ⟨hm_u1, _⟩ : IsMetamour G u (γ 1) ∧ IsMetamour G u (γ 3) :=
      claimA_metamours hconn hreg hM hγ hmax hu ha
    exact three_metamours_false hreg hm_1w hm13 hm_u1.symm (fun h ↦ hw ⟨3, h.symm⟩)
      (fun h ↦ by
        have hw_eq := h0_ext u hu (h ▸ hw0)
        have := claimA_unique_cycle_neighbor hconn hreg hM hγ hmax hw hw0 (hw_eq ▸ ha)
        nomatch this)
      (fun h ↦ hu ⟨3, h⟩)
  have hno4 : ∀ u ∉ Set.range γ, ¬G.Adj u (γ 4) := by
    intro u hu ha
    have hm_u1 : IsMetamour G u (γ 1) :=
      isMetamour_iff.mpr ⟨fun h ↦ hu ⟨1, h.symm⟩, hno1 u hu, γ 4, ha, ha14.symm⟩
    exact three_metamours_false hreg hm_1w hm13 hm_u1.symm (fun h ↦ hw ⟨3, h.symm⟩)
      (fun h ↦ by
        have := claimA_unique_cycle_neighbor hconn hreg hM hγ hmax hw hw0 (h ▸ ha); nomatch this)
      (fun h ↦ hu ⟨3, h⟩)
  obtain ⟨z, hz_ne1, hm3z⟩ := exists_second_metamour hreg hm13.symm
  obtain ⟨hz_ne3, hnot_3z, v₄', h3_v4p, hv4p_z⟩ := isMetamour_iff.mp hm3z
  have hz_out : z ∉ Set.range γ := by
    rintro ⟨i, rfl⟩; fin_cases i
    · rcases eq_or_eq_of_isMetamour hreg hm02 hm04 h2_ne4 hm3z.symm with h | h <;>
        (have := hγ.injective h; nomatch this)
    · exact hz_ne1 rfl
    · exact hnot_3z (hγ.adj_succ 2).symm
    · exact hz_ne3 rfl
    · exact hnot_3z (hγ.adj_succ 3)
    · exact hnot_3z ha35
  have hz_new : z ≠ w := by
    rintro rfl
    rcases eq_or_eq_of_isMetamour hreg hm_1w.symm hm_w5 h1_ne5 hm3z.symm with h | h <;>
      (have := hγ.injective h; nomatch this)
  have hv4p_out : v₄' ∉ Set.range γ := by
    rintro ⟨i, rfl⟩; fin_cases i
    · exact hz_new (h0_ext z hz_out hv4p_z.symm)
    · exact hno1 z hz_out hv4p_z.symm
    · exact hno2 z hz_out hv4p_z.symm
    · exact G.irrefl h3_v4p
    · exact hno4 z hz_out hv4p_z.symm
    · exact hno5 z hz_out hv4p_z.symm
  obtain ⟨hm_v4p_2, hm_v4p_4⟩ : IsMetamour G v₄' (γ 2) ∧ IsMetamour G v₄' (γ 4) :=
    claimA_metamours hconn hreg hM hγ hmax hv4p_out h3_v4p.symm
  exact no_metamour_four_cycle hconn hreg hM (fun h ↦ hv4p_out ⟨0, h⟩) h2_ne4
    hm02 hm_v4p_2.symm hm_v4p_4 hm04.symm
    (fun h ↦ hw ⟨0, h.symm⟩) (fun h ↦ hw ⟨2, h.symm⟩)
    (fun h ↦ by
      have := claimA_unique_cycle_neighbor hconn hreg hM hγ hmax hw hw0 (h ▸ h3_v4p.symm)
      nomatch this)
    (fun h ↦ hw ⟨4, h.symm⟩)

/-- If a finite connected $2$-metamour-regular graph `G` has metamour graph isomorphic to
`cycleGraph (Fintype.card V)`, is not a tree, and is not Hamiltonian, then `G` is isomorphic to
`graphH6a`, `graphH6b`, or `graphH7a`. -/
theorem nonHamiltonian_metamourGraph_cycle_iso [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V)))
    (hntree : ¬G.IsTree) (hnham : ¬G.IsHamiltonian) :
    Nonempty (G ≃g graphH6a) ∨ Nonempty (G ≃g graphH6b) ∨ Nonempty (G ≃g graphH7a) := by
  obtain ⟨r, _, hr3, hr_lt, ⟨γ₀, hγ₀⟩, hmax⟩ :=
    exists_longest_nonHamiltonian_cycle hconn hntree hnham
  obtain ⟨γ, w, hγ, hw, hw0⟩ := claimB_exists_ext_neighbor hconn hr_lt hγ₀
  by_cases hr_eq3 : r = 3
  · subst hr_eq3
    exact Or.inl (claimD_r_eq_three hconn hreg hM hγ hmax hw hw0)
  · by_cases hr_eq4 : r = 4
    · subst hr_eq4
      exact False.elim (claimF_r_ne_four hconn hreg hM hγ hmax hw hw0)
    · have hr5 : 5 ≤ r := by omega
      rcases claimG_r_eq_five_or_six hconn hreg hM hr5 hγ hmax hw hw0 with
        hr_eq5 | ⟨hr_eq6, ha1_m2, hm_1w, hm13⟩
      · subst hr_eq5
        by_cases h13 : G.Adj (γ 1) (γ 3) <;> by_cases h24 : G.Adj (γ 2) (γ 4)
        · exact False.elim (claimH1_both_chords_false hconn hreg hM hγ hmax hw hw0 h13 h24)
        · have hn13_rev : ¬G.Adj ((fun i ↦ γ (-i)) 1) ((fun i ↦ γ (-i)) 3) := fun h ↦ h24 h.symm
          have ha24_rev : G.Adj ((fun i ↦ γ (-i)) 2) ((fun i ↦ γ (-i)) 4) := h13.symm
          exact Or.inr (Or.inr (claimH1_one_chord hconn hreg hM hγ.rev hmax
            ((range_rev γ).symm ▸ hw) hw0 hn13_rev ha24_rev))
        · exact Or.inr (Or.inr (claimH1_one_chord hconn hreg hM hγ hmax hw hw0 h13 h24))
        · exact Or.inr (Or.inl (claimH1_neither_chord hconn hreg hM hγ hmax hw hw0 h13 h24))
      · subst hr_eq6
        have hm2_6 : (-2 : Fin 6) = 4 := Fin.ext rfl
        rw [hm2_6] at ha1_m2
        exact False.elim (claimH2_r_ne_six hconn hreg hM hγ hmax hw hw0 ha1_m2 hm_1w hm13)

end Papers.arxiv_2005_14121
