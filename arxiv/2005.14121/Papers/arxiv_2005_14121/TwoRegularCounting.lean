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

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2005_14121.Defs
public import Papers.arxiv_2005_14121.ExceptionalGraphs

import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.Sort
import Papers.arxiv_2005_14121.ComponentTrichotomy
import Papers.arxiv_2005_14121.HamiltonianDegrees
import Papers.arxiv_2005_14121.OneRegular
import Papers.arxiv_2005_14121.TwoRegular

/-!
# Enumeration of Connected $2$-Metamour-Regular Graphs

Exact enumerations, isomorphism classification of `cycleComplJoin`, and structural bijections for
unlabeled connected $2$-metamour-regular graphs, formalized under standard Lean axioms inside
`namespace Papers.arxiv_2005_14121`:

1. **Integer partitions with parts at least $3$ (`countPartitionsAtLeastThree`)**: subtype
   cardinality identity on `n.Partition` and equivalence with a structural-recursion partition
   counter for fast evaluation.
2. **Isomorphism classification of `cycleComplJoin` and family disjointness**: two
   cycle-complement joins with block sizes at least $3$ are isomorphic if and only if their
   multisets of block sizes coincide (`nonempty_cycleComplJoin_iso_iff`), and for $n \ge 6$ the
   cycle-complement-join, cycle-graph, and exceptional families are pairwise non-isomorphic.
3. **Connected $2$-metamour-regular enumeration**: exact values of
   `countConnectedMetamourRegular 2 n` for $0 \le n \le 8$, explicit bijection with
   `Option {p : n.Partition // ∀ x ∈ p.parts, 3 ≤ x}` and formula $p_3(n) + 1$ for $n \ge 9$,
   explicit $6$-graph classification on $10$ vertices (`connected_isMetamourRegular_two_ten_iff`),
   and the $20$-entry table for $1 \le n \le 20$ (`countConnectedMetamourRegular_two_table`).

## Main declarations

- `Papers.arxiv_2005_14121.countPartitionsAtLeastThree`,
  `Papers.arxiv_2005_14121.countPartitionsAtLeastThree_card_subtype`
- `Papers.arxiv_2005_14121.nonempty_cycleComplJoin_iso_iff`,
  `Papers.arxiv_2005_14121.not_nonempty_cycleGraph_iso_cycleComplJoin_of_six_le`,
  `Papers.arxiv_2005_14121.not_isExceptionalTwoMetamourGraph_cycleComplJoin`
- `Papers.arxiv_2005_14121.countConnectedMetamourRegular_two_zero`,
  `Papers.arxiv_2005_14121.countConnectedMetamourRegular_two_of_le_four`,
  `Papers.arxiv_2005_14121.countConnectedMetamourRegular_two_five`,
  `Papers.arxiv_2005_14121.countConnectedMetamourRegular_two_six`,
  `Papers.arxiv_2005_14121.countConnectedMetamourRegular_two_seven`,
  `Papers.arxiv_2005_14121.countConnectedMetamourRegular_two_eight`,
  `Papers.arxiv_2005_14121.unlabeledConnectedTwoMetamourRegularOfNineLeEquiv`,
  `Papers.arxiv_2005_14121.countConnectedMetamourRegular_two_of_nine_le`,
  `Papers.arxiv_2005_14121.connected_isMetamourRegular_two_ten_iff`,
  `Papers.arxiv_2005_14121.countConnectedMetamourRegular_two_ten`,
  `Papers.arxiv_2005_14121.countConnectedMetamourRegular_two_table`

## Source correspondence

Section 3.4 (`sec:results:2mr`, `metamour-graphs.tex` L1492–1503, L1647–1701) and Section 9.3
(`metamour-graphs.tex` L6242–6258) of Gaar–Krenn (`arXiv:2005.14121v6`):
- order-$10$ connected list (`connected_isMetamourRegular_two_ten_iff`,
  `countConnectedMetamourRegular_two_ten`), and
- `cor:2mmr:counting` (`countPartitionsAtLeastThree`, `nonempty_cycleComplJoin_iso_iff`,
  `countConnectedMetamourRegular_two_of_nine_le`, `countConnectedMetamourRegular_two_table`).
-/

public section

namespace Papers.arxiv_2005_14121

open SimpleGraph

/-! ### 1. Integer Partitions with Parts at Least $3$ -/

/-- Number $p_3(n)$ of integer partitions of `n` whose parts are all at least `3`. -/
def countPartitionsAtLeastThree (n : ℕ) : ℕ :=
  ((Finset.univ : Finset n.Partition).filter (fun p ↦ ∀ x ∈ p.parts, 3 ≤ x)).card

/-- Definitional expansion of `countPartitionsAtLeastThree`. -/
theorem countPartitionsAtLeastThree_def (n : ℕ) :
    countPartitionsAtLeastThree n =
      ((Finset.univ : Finset n.Partition).filter (fun p ↦ ∀ x ∈ p.parts, 3 ≤ x)).card := by rfl

/-- Cardinality of the subtype of partitions of `n` with parts at least `3`. -/
theorem countPartitionsAtLeastThree_card_subtype (n : ℕ) :
    Fintype.card {p : n.Partition // ∀ x ∈ p.parts, 3 ≤ x} = countPartitionsAtLeastThree n :=
  Fintype.card_subtype _

private def partFuel : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 1
  | 0, _, _ + 1 => 0
  | fuel + 1, m, n + 1 =>
    if n + 1 < m then 0
    else partFuel fuel m (n + 1 - m) + partFuel fuel (m + 1) (n + 1)

private def partAtLeast (m n : ℕ) : ℕ :=
  partFuel (2 * n) m n

private lemma card_partition_atLeast_of_lt {m n : ℕ} (hn : 1 ≤ n) (hnm : n < m) :
    Fintype.card {p : n.Partition // ∀ x ∈ p.parts, m ≤ x} = 0 := by
  refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨p, hp⟩ ↦ ?_⟩
  have hne : p.parts ≠ 0 := by
    intro h0
    have hsum := p.parts_sum
    rw [h0, Multiset.sum_zero] at hsum
    omega
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  have hmx : m ≤ x := hp x hx
  have hxn : x ≤ n := p.parts_sum ▸ Multiset.le_sum_of_mem hx
  omega

private noncomputable def partitionStepEquiv {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    {p : n.Partition // ∀ x ∈ p.parts, m ≤ x} ≃
      {q : (n - m).Partition // ∀ x ∈ q.parts, m ≤ x} ⊕
        {p : n.Partition // ∀ x ∈ p.parts, m + 1 ≤ x} := by
  classical
  exact {
    toFun := fun p ↦
      if hm_mem : m ∈ p.1.parts then
        Sum.inl ⟨{
          parts := p.1.parts.erase m
          parts_pos := fun {i} hi ↦ p.1.parts_pos (Multiset.mem_of_mem_erase hi)
          parts_sum := by
            have hcons := Multiset.cons_erase hm_mem
            have hsum : (m ::ₘ p.1.parts.erase m).sum = n := by rw [hcons, p.1.parts_sum]
            rw [Multiset.sum_cons] at hsum
            omega },
          fun x hx ↦ p.2 x (Multiset.mem_of_mem_erase hx)⟩
      else
        Sum.inr ⟨p.1, fun x hx ↦ by
          have hle := p.2 x hx
          have hne : x ≠ m := fun h ↦ hm_mem (h ▸ hx)
          omega⟩
    invFun := fun s ↦
      match s with
      | Sum.inl q =>
        ⟨{
          parts := m ::ₘ q.1.parts
          parts_pos := fun {i} hi ↦ by
            rcases Multiset.mem_cons.mp hi with rfl | hi'
            · omega
            · exact q.1.parts_pos hi'
          parts_sum := by
            rw [Multiset.sum_cons, q.1.parts_sum]
            omega },
          fun x hx ↦ by
            rcases Multiset.mem_cons.mp hx with rfl | hx'
            · exact le_rfl
            · exact q.2 x hx'⟩
      | Sum.inr p =>
        ⟨p.1, fun x hx ↦ Nat.le_of_succ_le (p.2 x hx)⟩
    left_inv := fun p ↦ by
      dsimp only
      split_ifs with hm_mem
      · apply Subtype.ext; ext1; exact Multiset.cons_erase hm_mem
      · rfl
    right_inv := fun s ↦ by
      rcases s with q | p
      · dsimp only
        split_ifs with hm_mem
        · congr 1; apply Subtype.ext; ext1
          exact Multiset.erase_cons_head m q.1.parts
        · exact False.elim (hm_mem (Multiset.mem_cons_self m q.1.parts))
      · dsimp only
        split_ifs with hm_mem
        · exfalso; have := p.2 m hm_mem; omega
        · rfl }

private lemma card_partition_atLeast_eq_partFuel :
    ∀ (fuel m n : ℕ), 1 ≤ m → 2 * n ≤ fuel + m →
      Fintype.card {p : n.Partition // ∀ x ∈ p.parts, m ≤ x} = partFuel fuel m n
  | _, _, 0, _, _ => by simp [partFuel]
  | 0, m, n + 1, _, hfuel =>
    card_partition_atLeast_of_lt (Nat.succ_pos n) (by omega)
  | fuel + 1, m, n + 1, hm1, hfuel => by
    dsimp [partFuel]
    split_ifs with hlt
    · exact card_partition_atLeast_of_lt (Nat.succ_pos n) hlt
    · have hmn : m ≤ n + 1 := Nat.not_lt.mp hlt
      rw [Fintype.card_congr (partitionStepEquiv hm1 hmn), Fintype.card_sum,
        card_partition_atLeast_eq_partFuel fuel m (n + 1 - m) hm1 (by omega),
        card_partition_atLeast_eq_partFuel fuel (m + 1) (n + 1) (by omega) (by omega)]

private lemma countPartitionsAtLeastThree_eq_partAtLeast (n : ℕ) :
    countPartitionsAtLeastThree n = partAtLeast 3 n := by
  rw [← countPartitionsAtLeastThree_card_subtype, partAtLeast]
  exact card_partition_atLeast_eq_partFuel (2 * n) 3 n (by omega) (by omega)

/-! ### 2. Cycle-Complement Join Isomorphism Criterion and Family Disjointness -/

private def sigmaJoinReindexIso {ι κ : Type*} {F : ι → Type*} {F' : κ → Type*}
    {K : ∀ i, SimpleGraph (F i)} {K' : ∀ j, SimpleGraph (F' j)}
    (e : ι ≃ κ) (φ : ∀ i, K i ≃g K' (e i)) :
    sigmaJoin K ≃g sigmaJoin K' where
  toEquiv := Equiv.sigmaCongr e fun i ↦ (φ i).toEquiv
  map_rel_iff' := by
    rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩
    dsimp [Equiv.sigmaCongr, Equiv.sigmaCongrRight, Equiv.sigmaCongrLeft]
    simp only [sigmaJoin_adj, ne_eq, e.apply_eq_iff_eq]
    refine or_congr_right ⟨fun ⟨h, hadj⟩ ↦ ?_, fun ⟨h, hadj⟩ ↦ ?_⟩
    · subst h; exact ⟨rfl, (φ i₁).map_adj_iff.mp hadj⟩
    · subst h; exact ⟨rfl, (φ i₁).map_adj_iff.mpr hadj⟩

private noncomputable def sigmaSumReindexIso {ι κ : Type*} {F : ι → Type*} {F' : κ → Type*}
    {K : ∀ i, SimpleGraph (F i)} {K' : ∀ j, SimpleGraph (F' j)}
    (e : ι ≃ κ) (φ : ∀ i, K i ≃g K' (e i)) :
    sigmaSum K ≃g sigmaSum K' where
  toEquiv := Equiv.sigmaCongr e fun i ↦ (φ i).toEquiv
  map_rel_iff' := by
    rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩
    dsimp [Equiv.sigmaCongr, Equiv.sigmaCongrRight, Equiv.sigmaCongrLeft]
    simp only [sigmaSum_adj, e.apply_eq_iff_eq]
    exact ⟨fun ⟨h, hadj⟩ ↦ by subst h; exact ⟨rfl, (φ i₁).map_adj_iff.mp hadj⟩,
      fun ⟨h, hadj⟩ ↦ by subst h; exact ⟨rfl, (φ i₁).map_adj_iff.mpr hadj⟩⟩

private lemma univ_val_map_getElem {α : Type*} (l : List α) :
    (Finset.univ : Finset (Fin l.length)).val.map (fun i ↦ l[i.1]) = Multiset.ofList l := by
  rw [Fin.univ_def]
  change (Multiset.ofList (List.finRange l.length)).map l.get = Multiset.ofList l
  rw [Multiset.map_coe, ← List.ofFn_eq_map, List.ofFn_get]

private lemma fin_sum_getElem (l : List ℕ) : (∑ i : Fin l.length, l[i.1]) = l.sum := by
  rw [Finset.sum_eq_multiset_sum, univ_val_map_getElem, Multiset.sum_coe]

private lemma multiset_count_univ_map {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (b : β) :
    (Finset.univ.val.map f).count b = (Finset.univ.filter fun a : α ↦ f a = b).card := by
  rw [Multiset.count_map]
  change (Finset.univ.val.filter fun a ↦ b = f a).card =
    (Finset.univ.filter fun a ↦ f a = b).val.card
  rw [Finset.filter_val]; congr 2; ext a; exact eq_comm

private lemma exists_equiv_of_multiset_map_eq {α γ β : Type*} [Fintype α] [Fintype γ]
    {f : α → β} {g : γ → β} (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : α ≃ γ, ∀ a, g (e a) = f a := by
  classical
  have hcard : ∀ b : β, Fintype.card {a : α // f a = b} = Fintype.card {c : γ // g c = b} := by
    intro b
    rw [Fintype.card_subtype, Fintype.card_subtype, ← multiset_count_univ_map f b,
      ← multiset_count_univ_map g b, h]
  let efib : ∀ b : β, {a : α // f a = b} ≃ {c : γ // g c = b} :=
    fun b ↦ Fintype.equivOfCardEq (hcard b)
  let e : α ≃ γ := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight efib).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨e, fun a ↦ (efib (f a) ⟨a, rfl⟩).2⟩

private lemma connectedComponentEquiv_sigmaSum {ι : Type*} {F : ι → Type*}
    {K : ∀ i, SimpleGraph (F i)} (hconn : ∀ i, (K i).Connected) :
    ∃ (e : ι ≃ (sigmaSum K).ConnectedComponent),
      ∀ i, Nonempty (K i ≃g (e i).toSimpleGraph) := by
  classical
  have hne : ∀ i, Nonempty (F i) := fun i ↦ (hconn i).nonempty
  have hreach_iff : ∀ (x y : Σ i, F i), (sigmaSum K).Reachable x y ↔ x.1 = y.1 := by
    intro x y
    refine ⟨fun hr ↦ ?_, fun hij ↦ ?_⟩
    · obtain ⟨p⟩ := hr
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (sigmaSum_adj.mp hadj).1.trans ih
    · rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
      dsimp only at hij; subst hij
      exact ((hconn i) u v).map (Embedding.sigmaSumIn i).toHom
  let f : ι → (sigmaSum K).ConnectedComponent :=
    fun i ↦ (sigmaSum K).connectedComponentMk ⟨i, Classical.arbitrary (F i)⟩
  have hf_inj : Function.Injective f := fun _ _ hij ↦
    (hreach_iff _ _).mp (ConnectedComponent.eq.mp hij)
  have hf_surj : Function.Surjective f := fun C ↦ by
    obtain ⟨⟨i, _⟩, rfl⟩ := C.exists_rep
    exact ⟨i, ConnectedComponent.eq.mpr ((hreach_iff _ _).mpr rfl)⟩
  let e : ι ≃ (sigmaSum K).ConnectedComponent := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine ⟨e, fun i ↦ ?_⟩
  have hmem : ∀ u : F i, (⟨i, u⟩ : Σ j, F j) ∈ e i := fun u ↦
    ConnectedComponent.eq.mpr ((hreach_iff _ _).mpr rfl)
  refine ⟨{
    toFun := fun u ↦ ⟨⟨i, u⟩, hmem u⟩
    invFun := fun x ↦ by
      have hx : x.1.1 = i := (hreach_iff _ _).mp (ConnectedComponent.eq.mp x.2)
      exact hx ▸ x.1.2
    left_inv := fun _ ↦ rfl
    right_inv := by
      rintro ⟨⟨j, v⟩, hv⟩
      have hji : j = i := (hreach_iff _ _).mp (ConnectedComponent.eq.mp hv)
      subst hji; rfl
    map_rel_iff' := fun {u v} ↦
      (ConnectedComponent.toSimpleGraph_adj (e i) (hmem u) (hmem v)).trans sigmaSum_adj_mk_same }⟩

private lemma connected_cycleGraph_of_one_le {m : ℕ} (hm : 1 ≤ m) :
    (cycleGraph m).Connected := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact connected_cycleGraph_add_one

/-- Two cycle-complement joins `cycleComplJoin ns₁` and `cycleComplJoin ns₂` with block sizes at
least `3` are isomorphic if and only if their multisets of block sizes are equal. -/
theorem nonempty_cycleComplJoin_iso_iff {t₁ t₂ : ℕ} {ns₁ : Fin t₁ → ℕ} {ns₂ : Fin t₂ → ℕ}
    (hns₁ : ∀ i, 3 ≤ ns₁ i) (hns₂ : ∀ j, 3 ≤ ns₂ j) :
    Nonempty (cycleComplJoin ns₁ ≃g cycleComplJoin ns₂) ↔
      (Finset.univ : Finset (Fin t₁)).val.map ns₁ =
        (Finset.univ : Finset (Fin t₂)).val.map ns₂ := by
  classical
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun hm ↦ ?_⟩
  · have hsum_eq : ∑ i, ns₁ i = ∑ j, ns₂ j := by
      have hc := Fintype.card_congr φ.toEquiv
      simpa using hc
    have hge₁ : 3 * t₁ ≤ ∑ i, ns₁ i := by
      simpa [mul_comm] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hns₁ i
    have hge₂ : 3 * t₂ ≤ ∑ j, ns₂ j := by
      simpa [mul_comm] using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hns₂ j
    rcases Nat.eq_zero_or_pos t₁ with rfl | ht₁_pos
    · have ht₂0 : t₂ = 0 := by simp at hsum_eq; omega
      subst ht₂0; simp
    · have ht₁ : 1 ≤ t₁ := ht₁_pos
      by_cases hsum5 : 5 ≤ ∑ i, ns₁ i
      · have hsum5₂ : 5 ≤ ∑ j, ns₂ j := hsum_eq ▸ hsum5
        have ht₂ : 1 ≤ t₂ := by
          rcases Nat.eq_zero_or_pos t₂ with rfl | hpos
          · simp at hsum5₂
          · exact hpos
        let M₁ := sigmaSum fun i ↦ cycleGraph (ns₁ i)
        let M₂ := sigmaSum fun j ↦ cycleGraph (ns₂ j)
        have hM₁ : metamourGraph (cycleComplJoin ns₁) = M₁ :=
          metamourGraph_cycleComplJoin_eq_sigmaSum ht₁ hns₁ hsum5
        have hM₂ : metamourGraph (cycleComplJoin ns₂) = M₂ :=
          metamourGraph_cycleComplJoin_eq_sigmaSum ht₂ hns₂ hsum5₂
        let ψ : M₁ ≃g M₂ := hM₁ ▸ hM₂ ▸ isoMetamourGraph φ
        obtain ⟨e₁, he₁⟩ := connectedComponentEquiv_sigmaSum (K := fun i ↦ cycleGraph (ns₁ i))
          fun i ↦ connected_cycleGraph_of_one_le (by have := hns₁ i; omega)
        obtain ⟨e₂, he₂⟩ := connectedComponentEquiv_sigmaSum (K := fun j ↦ cycleGraph (ns₂ j))
          fun j ↦ connected_cycleGraph_of_one_le (by have := hns₂ j; omega)
        let σ : Fin t₁ ≃ Fin t₂ := e₁.trans (ψ.connectedComponentEquiv.trans e₂.symm)
        have hmap : (Finset.univ : Finset (Fin t₂)).val =
            (Finset.univ : Finset (Fin t₁)).val.map σ :=
          congrArg Finset.val (Finset.map_univ_equiv σ).symm
        rw [hmap, Multiset.map_map]
        congr 1; ext i; dsimp [σ]
        obtain ⟨α₁⟩ := he₁ i
        obtain ⟨α₂⟩ := he₂ (e₂.symm (ψ.connectedComponentEquiv (e₁ i)))
        have hc₁ : ns₁ i = Nat.card (e₁ i) :=
          (Nat.card_fin (ns₁ i)).symm.trans (Nat.card_congr α₁.toEquiv)
        have hc₂ : ns₂ (e₂.symm (ψ.connectedComponentEquiv (e₁ i))) =
            Nat.card (e₂ (e₂.symm (ψ.connectedComponentEquiv (e₁ i)))) :=
          (Nat.card_fin _).symm.trans (Nat.card_congr α₂.toEquiv)
        rw [hc₁, hc₂, e₂.apply_symm_apply]
        exact Nat.card_congr (isoConnectedComponentToSimpleGraph ψ (e₁ i)).toEquiv
      · have ht₁1 : t₁ = 1 := by omega
        have ht₂1 : t₂ = 1 := by
          rcases Nat.eq_zero_or_pos t₂ with rfl | hpos
          · have h0 : ∑ i, ns₁ i = 0 := by simpa using hsum_eq
            omega
          · omega
        subst ht₁1 ht₂1
        have h0 : ns₁ 0 = ns₂ 0 := by simpa using hsum_eq
        simp [h0]
  · obtain ⟨σ, hσ⟩ := exists_equiv_of_multiset_map_eq hm
    have φi : ∀ i : Fin t₁, (cycleGraph (ns₁ i))ᶜ ≃g (cycleGraph (ns₂ (σ i)))ᶜ :=
      fun i ↦ hσ i ▸ Iso.refl
    rw [cycleComplJoin_def, cycleComplJoin_def]
    exact ⟨sigmaJoinReindexIso σ φi⟩

/-- For `6 ≤ n`, `cycleGraph n` is not isomorphic to any cycle-complement join `cycleComplJoin ns`
with `1 ≤ t` and block sizes at least `3` summing to `n`. -/
theorem not_nonempty_cycleGraph_iso_cycleComplJoin_of_six_le {n t : ℕ} {ns : Fin t → ℕ}
    (hn : 6 ≤ n) (ht : 1 ≤ t) (hns : ∀ i, 3 ≤ ns i) (hsum : ∑ i, ns i = n) :
    ¬Nonempty (cycleGraph n ≃g cycleComplJoin ns) := by
  rintro ⟨φ⟩
  have hconn : (cycleGraph n).Connected := connected_cycleGraph_of_one_le (by omega)
  have hreg : IsMetamourRegular (cycleGraph n) 2 := isMetamourRegular_cycleGraph (by omega)
  have hJc : metamourGraph (cycleComplJoin ns) = (cycleComplJoin ns)ᶜ :=
    metamourGraph_cycleComplJoin ht hns (by omega)
  have heq : metamourGraph (cycleGraph n) = (cycleGraph n)ᶜ := by
    ext x y
    rw [← (isoMetamourGraph φ).map_adj_iff, isoMetamourGraph_apply, isoMetamourGraph_apply,
      hJc, compl_adj, compl_adj, φ.injective.ne_iff, φ.map_adj_iff]
  have hcyc_iso : cycleGraph n ≃g cycleGraph (Fintype.card (Fin n)) :=
    (Fintype.card_fin n).symm ▸ Iso.refl
  have h2 : (6 ≤ Fintype.card (Fin n) ∧
      Nonempty (cycleGraph n ≃g cycleGraph (Fintype.card (Fin n)))) ∨
      IsExceptionalTwoMetamourGraph (cycleGraph n) :=
    Or.inl ⟨by simpa using hn, ⟨hcyc_iso⟩⟩
  have hlt : metamourGraph (cycleGraph n) < (cycleGraph n)ᶜ :=
    ((metamourGraph_lt_compl_two_regular_tfae hconn hreg).out 2 1).mp h2
  exact hlt.ne heq

/-- No cycle-complement join `cycleComplJoin ns` with `1 ≤ t`, block sizes at least `3`, and total
order at least `5` is an exceptional $2$-metamour-regular graph. -/
theorem not_isExceptionalTwoMetamourGraph_cycleComplJoin {t : ℕ} {ns : Fin t → ℕ}
    (ht : 1 ≤ t) (hns : ∀ i, 3 ≤ ns i) (hsum : 5 ≤ ∑ i, ns i) :
    ¬IsExceptionalTwoMetamourGraph (cycleComplJoin ns) :=
  fun hEx ↦ hEx.metamourGraph_lt_compl.ne (metamourGraph_cycleComplJoin ht hns hsum)

/-! ### 3. Connected Unlabeled $2$-Metamour-Regular Counts and Order-$10$ Classification -/

/-- There are no connected $2$-metamour-regular graphs on `0` vertices. -/
@[simp] theorem countConnectedMetamourRegular_two_zero :
    countConnectedMetamourRegular 2 0 = 0 := by
  rw [countConnectedMetamourRegular_def]
  have : IsEmpty {g : UnlabeledGraph 0 // g.Connected ∧ g.IsMetamourRegular 2} :=
    ⟨fun ⟨g, hg, _⟩ ↦ Quotient.inductionOn g
      (fun G hG ↦ Fin.elim0 ((UnlabeledGraph.connected_mk G).mp hG).nonempty.some) hg⟩
  simp

/-- For `n ≤ 4`, there are no connected $2$-metamour-regular graphs on `n` vertices. -/
theorem countConnectedMetamourRegular_two_of_le_four {n : ℕ} (hn : n ≤ 4) :
    countConnectedMetamourRegular 2 n = 0 := by
  rw [countConnectedMetamourRegular_def]
  have : IsEmpty {g : UnlabeledGraph n // g.Connected ∧ g.IsMetamourRegular 2} :=
    ⟨fun ⟨g, hgc, hgr⟩ ↦ Quotient.inductionOn g (fun G hGc hGr ↦ by
      have : Nonempty (Fin n) := ((UnlabeledGraph.connected_mk G).mp hGc).nonempty
      have h5 := five_le_card_of_isMetamourRegular_two
        ((UnlabeledGraph.isMetamourRegular_mk G 2).mp hGr)
      rw [Fintype.card_fin] at h5
      omega) hgc hgr⟩
  simp

/-- On `5` vertices, there is a unique unlabeled connected $2$-metamour-regular graph
(`cycleGraph 5`). -/
theorem countConnectedMetamourRegular_two_five :
    countConnectedMetamourRegular 2 5 = 1 := by
  rw [countConnectedMetamourRegular_def]
  let g₅ : {g : UnlabeledGraph 5 // g.Connected ∧ g.IsMetamourRegular 2} :=
    ⟨Quotient.mk (isoSetoid (Fin 5)) (cycleGraph 5),
      ⟨(UnlabeledGraph.connected_mk _).mpr connected_cycleGraph_add_one,
       (UnlabeledGraph.isMetamourRegular_mk _ 2).mpr (isMetamourRegular_cycleGraph (by omega))⟩⟩
  refine Nat.card_eq_one_iff_exists.mpr ⟨g₅, fun ⟨g, hgc, hgr⟩ ↦ Subtype.ext ?_⟩
  change g = Quotient.mk (isoSetoid (Fin 5)) (cycleGraph 5)
  refine Quotient.inductionOn g (fun G _ hGr ↦ ?_) hgc hgr
  rw [UnlabeledGraph.isMetamourRegular_mk] at hGr
  exact UnlabeledGraph.mk_eq_mk_iff.mpr
    (nonempty_iso_cycleGraph_five_of_isMetamourRegular_two (Fintype.card_fin 5) hGr)

private def isExceptionalUnlabeled {n : ℕ} (g : UnlabeledGraph n) : Prop :=
  Quotient.liftOn g IsExceptionalTwoMetamourGraph
    fun _ _ ⟨φ⟩ ↦ propext (iso_isExceptionalTwoMetamourGraph_iff φ)

private lemma isExceptionalUnlabeled_mk {n : ℕ} (G : SimpleGraph (Fin n)) :
    isExceptionalUnlabeled (Quotient.mk (isoSetoid (Fin n)) G) ↔
      IsExceptionalTwoMetamourGraph G := Iff.rfl

private noncomputable def partitionCycleComplJoinGraph {n : ℕ}
    (p : {p : n.Partition // ∀ x ∈ p.parts, 3 ≤ x}) : SimpleGraph (Fin n) := by
  classical
  let l : List ℕ := p.1.parts.sort (· ≤ ·)
  have hcard : Fintype.card (Σ i : Fin l.length, Fin l[i.1]) = n := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [fin_sum_getElem l, ← Multiset.sum_coe, Multiset.sort_eq, p.1.parts_sum]
  exact (cycleComplJoin (fun i : Fin l.length ↦ l[i.1])).map
    (Fintype.equivFinOfCardEq hcard).toEmbedding

private lemma partitionCycleComplJoinGraph_iso {n : ℕ}
    (p : {p : n.Partition // ∀ x ∈ p.parts, 3 ≤ x}) :
    let l := p.1.parts.sort (· ≤ ·)
    (1 ≤ n → 1 ≤ l.length) ∧
      (∀ i : Fin l.length, 3 ≤ l[i.1]) ∧
      (∑ i : Fin l.length, l[i.1]) = n ∧
      Nonempty
        (partitionCycleComplJoinGraph p ≃g cycleComplJoin (fun i : Fin l.length ↦ l[i.1])) := by
  classical
  let l : List ℕ := p.1.parts.sort (· ≤ ·)
  have hsum : (∑ i : Fin l.length, l[i.1]) = n := by
    rw [fin_sum_getElem l, ← Multiset.sum_coe, Multiset.sort_eq, p.1.parts_sum]
  have hge3 : ∀ i : Fin l.length, 3 ≤ l[i.1] := fun i ↦
    p.2 l[i.1] ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem i.2))
  have hlen : 1 ≤ n → 1 ≤ l.length := fun hn1 ↦ by
    rcases Nat.eq_zero_or_pos l.length with h0 | hpos
    · have hs := hsum; simp [h0] at hs; omega
    · exact hpos
  have hcard : Fintype.card (Σ i : Fin l.length, Fin l[i.1]) = n := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact hsum
  exact ⟨hlen, hge3, hsum, ⟨(Iso.map (Fintype.equivFinOfCardEq hcard) _).symm⟩⟩

private noncomputable def connectedSixLeFromSum {n : ℕ} (hn : 6 ≤ n) :
    Option {p : n.Partition // ∀ x ∈ p.parts, 3 ≤ x} ⊕
      {g : UnlabeledGraph n // isExceptionalUnlabeled g} →
      {g : UnlabeledGraph n // g.Connected ∧ g.IsMetamourRegular 2}
  | Sum.inl none =>
    ⟨Quotient.mk (isoSetoid (Fin n)) (cycleGraph n),
      ⟨(UnlabeledGraph.connected_mk _).mpr (connected_cycleGraph_of_one_le (by omega)),
       (UnlabeledGraph.isMetamourRegular_mk _ 2).mpr
         (isMetamourRegular_cycleGraph (by omega))⟩⟩
  | Sum.inl (some p) =>
    ⟨Quotient.mk (isoSetoid (Fin n)) (partitionCycleComplJoinGraph p), by
      obtain ⟨hlen, hge3, hsum, ⟨φ⟩⟩ := partitionCycleComplJoinGraph_iso p
      have ht : 1 ≤ (p.1.parts.sort (· ≤ ·)).length := hlen (by omega)
      exact ⟨(UnlabeledGraph.connected_mk _).mpr
          (φ.connected_iff.mpr (connected_cycleComplJoin ht hge3 (by omega))),
        (UnlabeledGraph.isMetamourRegular_mk _ 2).mpr
          ((iso_isMetamourRegular_iff φ).mpr
            (isMetamourRegular_cycleComplJoin_of_sum_ge_five ht hge3 (by omega)))⟩⟩
  | Sum.inr ⟨g, hg⟩ =>
    ⟨g, Quotient.inductionOn g (fun G hG ↦ by
      rw [isExceptionalUnlabeled_mk] at hG
      exact ⟨(UnlabeledGraph.connected_mk G).mpr hG.connected,
        (UnlabeledGraph.isMetamourRegular_mk G 2).mpr hG.isMetamourRegular⟩) hg⟩

private lemma connectedSixLeFromSum_bijective {n : ℕ} (hn : 6 ≤ n) :
    Function.Bijective (connectedSixLeFromSum hn) := by
  refine ⟨?_, ?_⟩
  · rintro ((_ | p₁) | ⟨g₁, hg₁⟩) ((_ | p₂) | ⟨g₂, hg₂⟩) heq
    · rfl
    · exfalso
      obtain ⟨hlen, hge3, hsum, ⟨φ₂⟩⟩ := partitionCycleComplJoinGraph_iso p₂
      obtain ⟨ψ⟩ := UnlabeledGraph.mk_eq_mk_iff.mp (congrArg Subtype.val heq)
      exact not_nonempty_cycleGraph_iso_cycleComplJoin_of_six_le hn (hlen (by omega)) hge3 hsum
        ⟨ψ.trans φ₂⟩
    · exfalso
      refine Quotient.inductionOn g₂ (fun G₂ hG₂ heq' ↦ ?_) hg₂ (congrArg Subtype.val heq)
      obtain ⟨ψ⟩ := UnlabeledGraph.mk_eq_mk_iff.mp heq'
      exact not_isExceptionalTwoMetamourGraph_cycleGraph n
        ((iso_isExceptionalTwoMetamourGraph_iff ψ).mpr hG₂)
    · exfalso
      obtain ⟨hlen, hge3, hsum, ⟨φ₁⟩⟩ := partitionCycleComplJoinGraph_iso p₁
      obtain ⟨ψ⟩ := UnlabeledGraph.mk_eq_mk_iff.mp (congrArg Subtype.val heq)
      exact not_nonempty_cycleGraph_iso_cycleComplJoin_of_six_le hn (hlen (by omega)) hge3 hsum
        ⟨ψ.symm.trans φ₁⟩
    · obtain ⟨_, hge₁, _, ⟨φ₁⟩⟩ := partitionCycleComplJoinGraph_iso p₁
      obtain ⟨_, hge₂, _, ⟨φ₂⟩⟩ := partitionCycleComplJoinGraph_iso p₂
      obtain ⟨ψ⟩ := UnlabeledGraph.mk_eq_mk_iff.mp (congrArg Subtype.val heq)
      have hm := (nonempty_cycleComplJoin_iso_iff hge₁ hge₂).mp ⟨φ₁.symm.trans (ψ.trans φ₂)⟩
      rw [univ_val_map_getElem, univ_val_map_getElem, Multiset.sort_eq, Multiset.sort_eq] at hm
      exact congrArg Sum.inl (congrArg some (Subtype.ext (Nat.Partition.ext hm)))
    · exfalso
      obtain ⟨hlen, hge3, hsum, ⟨φ₁⟩⟩ := partitionCycleComplJoinGraph_iso p₁
      refine Quotient.inductionOn g₂ (fun G₂ hG₂ heq' ↦ ?_) hg₂ (congrArg Subtype.val heq)
      obtain ⟨ψ⟩ := UnlabeledGraph.mk_eq_mk_iff.mp heq'
      exact not_isExceptionalTwoMetamourGraph_cycleComplJoin (hlen (by omega)) hge3 (by omega)
        ((iso_isExceptionalTwoMetamourGraph_iff (φ₁.symm.trans ψ)).mpr hG₂)
    · exfalso
      refine Quotient.inductionOn g₁ (fun G₁ hG₁ heq' ↦ ?_) hg₁ (congrArg Subtype.val heq)
      obtain ⟨ψ⟩ := UnlabeledGraph.mk_eq_mk_iff.mp heq'
      exact not_isExceptionalTwoMetamourGraph_cycleGraph n
        ((iso_isExceptionalTwoMetamourGraph_iff ψ.symm).mpr hG₁)
    · exfalso
      obtain ⟨hlen, hge3, hsum, ⟨φ₂⟩⟩ := partitionCycleComplJoinGraph_iso p₂
      refine Quotient.inductionOn g₁ (fun G₁ hG₁ heq' ↦ ?_) hg₁ (congrArg Subtype.val heq)
      obtain ⟨ψ⟩ := UnlabeledGraph.mk_eq_mk_iff.mp heq'
      exact not_isExceptionalTwoMetamourGraph_cycleComplJoin (hlen (by omega)) hge3 (by omega)
        ((iso_isExceptionalTwoMetamourGraph_iff (ψ.trans φ₂)).mp hG₁)
    · have hg_eq : g₁ = g₂ := congrArg Subtype.val heq
      exact congrArg Sum.inr (Subtype.ext hg_eq)
  · rintro ⟨g, hgc, hgr⟩
    refine Quotient.inductionOn g (fun G hGc hGr ↦ ?_) hgc hgr
    rw [UnlabeledGraph.connected_mk] at hGc
    rw [UnlabeledGraph.isMetamourRegular_mk] at hGr
    obtain ⟨_, hcases⟩ := (isMetamourRegular_two_iff hGc).mp hGr
    rcases hcases with ⟨t, ns, _, hns, hsum, ⟨φ⟩⟩ | hC | hEx
    · rw [Fintype.card_fin] at hsum
      let p : {p : n.Partition // ∀ x ∈ p.parts, 3 ≤ x} :=
        ⟨{ parts := (Finset.univ : Finset (Fin t)).val.map ns
           parts_pos := fun {m} hm ↦ by
             obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hm
             have := hns i; omega
           parts_sum := by rw [← Finset.sum_eq_multiset_sum, hsum] },
         fun x hx ↦ by
           change x ∈ (Finset.univ : Finset (Fin t)).val.map ns at hx
           obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
           exact hns i⟩
      obtain ⟨_, hge_p, _, ⟨φp⟩⟩ := partitionCycleComplJoinGraph_iso p
      have hm : (Finset.univ : Finset (Fin (p.1.parts.sort (· ≤ ·)).length)).val.map
          (fun i ↦ (p.1.parts.sort (· ≤ ·))[i.1]) =
          (Finset.univ : Finset (Fin t)).val.map ns := by
        rw [univ_val_map_getElem, Multiset.sort_eq]
      obtain ⟨ψ⟩ := (nonempty_cycleComplJoin_iso_iff hge_p hns).mpr hm
      refine ⟨Sum.inl (some p), Subtype.ext ?_⟩
      exact UnlabeledGraph.mk_eq_mk_iff.mpr ⟨φp.trans (ψ.trans φ.symm)⟩
    · obtain ⟨φ⟩ := hC
      have hcyc_iso : cycleGraph n ≃g cycleGraph (Fintype.card (Fin n)) :=
        (Fintype.card_fin n).symm ▸ Iso.refl
      exact ⟨Sum.inl none,
        Subtype.ext (UnlabeledGraph.mk_eq_mk_iff.mpr ⟨(φ.trans hcyc_iso.symm).symm⟩)⟩
    · exact ⟨Sum.inr ⟨Quotient.mk (isoSetoid (Fin n)) G, hEx⟩, rfl⟩

private noncomputable def unlabeledConnectedTwoRegSixLeEquiv {n : ℕ} (hn : 6 ≤ n) :
    {g : UnlabeledGraph n // g.Connected ∧ g.IsMetamourRegular 2} ≃
      Option {p : n.Partition // ∀ x ∈ p.parts, 3 ≤ x} ⊕
        {g : UnlabeledGraph n // isExceptionalUnlabeled g} :=
  (Equiv.ofBijective (connectedSixLeFromSum hn) (connectedSixLeFromSum_bijective hn)).symm

private lemma countConnectedTwo_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    countConnectedMetamourRegular 2 n =
      countPartitionsAtLeastThree n + 1 +
        Nat.card {g : UnlabeledGraph n // isExceptionalUnlabeled g} := by
  classical
  let _ : Fintype {g : UnlabeledGraph n // isExceptionalUnlabeled g} := Fintype.ofFinite _
  rw [countConnectedMetamourRegular_def,
    Nat.card_congr (unlabeledConnectedTwoRegSixLeEquiv hn),
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_option,
    countPartitionsAtLeastThree_card_subtype, Nat.card_eq_fintype_card]

private lemma card_subtype_of_nodup_list {α : Type*} {P : α → Prop} {L : List α}
    (hnodup : L.Nodup) (hmem : ∀ x, x ∈ L ↔ P x) :
    Nat.card {x : α // P x} = L.length := by
  let f : Fin L.length → {x : α // P x} :=
    fun i ↦ ⟨L[i.1], (hmem L[i.1]).mp (List.getElem_mem i.2)⟩
  have hf_inj : Function.Injective f := fun i j hij ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp (congrArg Subtype.val hij))
  have hf_surj : Function.Surjective f := fun ⟨x, hx⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hmem x).mpr hx)
    exact ⟨⟨i, hi⟩, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm).trans
    (Nat.card_fin L.length)

private lemma mem_exceptionalUnlabeled_iff {n : ℕ} {L : List (UnlabeledGraph n)}
    (hmk : ∀ G : SimpleGraph (Fin n), Quotient.mk (isoSetoid (Fin n)) G ∈ L ↔
      IsExceptionalTwoMetamourGraph G)
    (g : UnlabeledGraph n) :
    g ∈ L ↔ isExceptionalUnlabeled g :=
  Quotient.inductionOn g hmk

/-- On `6` vertices, there are `11` unlabeled connected $2$-metamour-regular graphs (`2`
cycle-complement joins, `cycleGraph 6`, and `8` exceptional graphs). -/
theorem countConnectedMetamourRegular_two_six :
    countConnectedMetamourRegular 2 6 = 11 := by
  rw [countConnectedTwo_of_six_le (by omega), countPartitionsAtLeastThree_eq_partAtLeast,
    card_subtype_of_nodup_list nodup_exceptionalClasses6
      (mem_exceptionalUnlabeled_iff fun _ ↦ mem_exceptionalClasses6_iff),
    length_exceptionalClasses6]
  decide

/-- On `7` vertices, there are `9` unlabeled connected $2$-metamour-regular graphs (`2`
cycle-complement joins, `cycleGraph 7`, and `6` exceptional graphs). -/
theorem countConnectedMetamourRegular_two_seven :
    countConnectedMetamourRegular 2 7 = 9 := by
  rw [countConnectedTwo_of_six_le (by omega), countPartitionsAtLeastThree_eq_partAtLeast,
    card_subtype_of_nodup_list nodup_exceptionalClasses7
      (mem_exceptionalUnlabeled_iff fun _ ↦ mem_exceptionalClasses7_iff),
    length_exceptionalClasses7]
  decide

/-- On `8` vertices, there are `7` unlabeled connected $2$-metamour-regular graphs (`3`
cycle-complement joins, `cycleGraph 8`, and `3` exceptional graphs). -/
theorem countConnectedMetamourRegular_two_eight :
    countConnectedMetamourRegular 2 8 = 7 := by
  rw [countConnectedTwo_of_six_le (by omega), countPartitionsAtLeastThree_eq_partAtLeast,
    card_subtype_of_nodup_list nodup_exceptionalClasses8
      (mem_exceptionalUnlabeled_iff fun _ ↦ mem_exceptionalClasses8_iff),
    length_exceptionalClasses8]
  decide

/-- Explicit bijection for `9 ≤ n` between unlabeled connected $2$-metamour-regular graphs on `n`
vertices and `Option {p : n.Partition // ∀ x ∈ p.parts, 3 ≤ x}`, sending `cycleGraph n` to `none`
and each cycle-complement join to `some p`. -/
noncomputable def unlabeledConnectedTwoMetamourRegularOfNineLeEquiv {n : ℕ} (hn : 9 ≤ n) :
    {g : UnlabeledGraph n // g.Connected ∧ g.IsMetamourRegular 2} ≃
      Option {p : n.Partition // ∀ x ∈ p.parts, 3 ≤ x} := by
  have hempty : IsEmpty {g : UnlabeledGraph n // isExceptionalUnlabeled g} :=
    ⟨fun ⟨g, hg⟩ ↦ Quotient.inductionOn g (fun G hG ↦ by
      have hmem := hG.card_mem
      rw [Fintype.card_fin] at hmem
      omega) hg⟩
  exact (unlabeledConnectedTwoRegSixLeEquiv (by omega)).trans (Equiv.sumEmpty _ _)

/-- For `9 ≤ n`, the number $m_{=2}(n)$ of unlabeled connected $2$-metamour-regular graphs on `n`
vertices equals `countPartitionsAtLeastThree n + 1`. -/
theorem countConnectedMetamourRegular_two_of_nine_le {n : ℕ} (hn : 9 ≤ n) :
    countConnectedMetamourRegular 2 n = countPartitionsAtLeastThree n + 1 := by
  rw [countConnectedMetamourRegular_def,
    Nat.card_congr (unlabeledConnectedTwoMetamourRegularOfNineLeEquiv hn),
    Nat.card_eq_fintype_card, Fintype.card_option, countPartitionsAtLeastThree_card_subtype]

private lemma sorted_parts_ten_classification {l : List ℕ}
    (hsort : l.Pairwise (· ≤ ·)) (hge3 : ∀ x ∈ l, 3 ≤ x) (hsum : l.sum = 10) :
    l = [10] ∨ l = [3, 7] ∨ l = [4, 6] ∨ l = [5, 5] ∨ l = [3, 3, 4] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  · simp at hsum
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum; subst hsum; exact Or.inl rfl
  · have ha := hge3 a (by simp); have hb := hge3 b (by simp)
    have hab := (List.pairwise_cons.mp hsort).1 b (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    rcases (by omega : (a = 3 ∧ b = 7) ∨ (a = 4 ∧ b = 6) ∨ (a = 5 ∧ b = 5)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · have ha := hge3 a (by simp); have hb := hge3 b (by simp); have hc := hge3 c (by simp)
    have hab := (List.pairwise_cons.mp hsort).1 b (by simp)
    have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 c (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    obtain ⟨rfl, rfl, rfl⟩ := (by omega : a = 3 ∧ b = 3 ∧ c = 4)
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · have ha := hge3 a (by simp); have hb := hge3 b (by simp)
    have hc := hge3 c (by simp); have hd := hge3 d (by simp)
    simp only [List.sum_cons] at hsum; omega

/-- Complete classification of finite connected $2$-metamour-regular graphs on `10` vertices into
the `6` isomorphism classes $C_{10}$, $\overline{C_{10}}$, $\overline{C_7} \nabla \overline{C_3}$,
$\overline{C_6} \nabla \overline{C_4}$, $\overline{C_5} \nabla \overline{C_5}$, and
$\overline{C_4} \nabla \overline{C_3} \nabla \overline{C_3}$. -/
theorem connected_isMetamourRegular_two_ten_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : Fintype.card V = 10) :
    IsMetamourRegular G 2 ↔
      Nonempty (G ≃g cycleGraph 10) ∨
      Nonempty (G ≃g (cycleGraph 10)ᶜ) ∨
      Nonempty (G ≃g cycleComplJoin ![7, 3]) ∨
      Nonempty (G ≃g cycleComplJoin ![6, 4]) ∨
      Nonempty (G ≃g cycleComplJoin ![5, 5]) ∨
      Nonempty (G ≃g cycleComplJoin ![4, 3, 3]) := by
  refine ⟨fun hreg ↦ ?_, fun hcases ↦ ?_⟩
  · obtain hC | ⟨t, ns, _, hns, hsum, ⟨φ⟩⟩ :=
      (isMetamourRegular_two_iff_of_nine_le hconn (by omega)).mp hreg
    · exact Or.inl (hcard ▸ hC)
    · rw [hcard] at hsum
      let mset : Multiset ℕ := (Finset.univ : Finset (Fin t)).val.map ns
      let l : List ℕ := mset.sort (· ≤ ·)
      have hl_eq : Multiset.ofList l = mset := Multiset.sort_eq _ _
      have hsort : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
      have hge3 : ∀ x ∈ l, 3 ≤ x := fun x hx ↦ by
        obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ((Multiset.mem_sort (· ≤ ·)).mp hx)
        exact hns i
      have hl_sum : l.sum = 10 := by
        rw [← Multiset.sum_coe, hl_eq, ← Finset.sum_eq_multiset_sum, hsum]
      have hiso_bang : ∀ {k : ℕ} (bs : Fin k → ℕ), (∀ j, 3 ≤ bs j) →
          (Finset.univ : Finset (Fin k)).val.map bs = Multiset.ofList l →
          Nonempty (G ≃g cycleComplJoin bs) := fun bs hbs hm ↦ by
        obtain ⟨ψ⟩ := (nonempty_cycleComplJoin_iso_iff hns hbs).mpr (hl_eq.symm.trans hm.symm)
        exact ⟨φ.trans ψ⟩
      rcases sorted_parts_ten_classification hsort hge3 hl_sum with h10 | h37 | h46 | h55 | h334
      · obtain ⟨ψ1⟩ := hiso_bang ![10] (by decide) (by rw [h10]; decide)
        obtain ⟨ψ2⟩ := cycleComplJoin_one_iso_compl_cycleGraph 10
        exact Or.inr (Or.inl ⟨ψ1.trans ψ2⟩)
      · exact Or.inr (Or.inr (Or.inl (hiso_bang ![7, 3] (by decide) (by rw [h37]; decide))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          (hiso_bang ![6, 4] (by decide) (by rw [h46]; decide)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (hiso_bang ![5, 5] (by decide) (by rw [h55]; decide))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (hiso_bang ![4, 3, 3] (by decide) (by rw [h334]; decide))))))
  · rcases hcases with h1 | h2 | h3 | h4 | h5 | h6
    · obtain ⟨φ⟩ := h1
      exact (iso_isMetamourRegular_iff φ).mpr (isMetamourRegular_cycleGraph (by decide))
    · obtain ⟨φ⟩ := h2
      exact (iso_isMetamourRegular_iff φ).mpr (isMetamourRegular_compl_cycleGraph (by decide))
    · obtain ⟨φ⟩ := h3
      exact (iso_isMetamourRegular_iff φ).mpr
        (isMetamourRegular_cycleComplJoin_of_sum_ge_five (by decide) (by decide) (by decide))
    · obtain ⟨φ⟩ := h4
      exact (iso_isMetamourRegular_iff φ).mpr
        (isMetamourRegular_cycleComplJoin_of_sum_ge_five (by decide) (by decide) (by decide))
    · obtain ⟨φ⟩ := h5
      exact (iso_isMetamourRegular_iff φ).mpr
        (isMetamourRegular_cycleComplJoin_of_sum_ge_five (by decide) (by decide) (by decide))
    · obtain ⟨φ⟩ := h6
      exact (iso_isMetamourRegular_iff φ).mpr
        (isMetamourRegular_cycleComplJoin_of_sum_ge_five (by decide) (by decide) (by decide))

/-- On `10` vertices, there are `6` unlabeled connected $2$-metamour-regular graphs. -/
theorem countConnectedMetamourRegular_two_ten :
    countConnectedMetamourRegular 2 10 = 6 := by
  rw [countConnectedMetamourRegular_two_of_nine_le (by omega),
    countPartitionsAtLeastThree_eq_partAtLeast]
  decide

private def connTwoCount : ℕ → ℕ
  | 0 | 1 | 2 | 3 | 4 => 0
  | 5 => 1
  | 6 => 11
  | 7 => 9
  | 8 => 7
  | n + 9 => partAtLeast 3 (n + 9) + 1

private lemma countConnectedMetamourRegular_two_eq_connTwoCount (n : ℕ) :
    countConnectedMetamourRegular 2 n = connTwoCount n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 => exact countConnectedMetamourRegular_two_of_le_four (by omega)
  | 5 => exact countConnectedMetamourRegular_two_five
  | 6 => exact countConnectedMetamourRegular_two_six
  | 7 => exact countConnectedMetamourRegular_two_seven
  | 8 => exact countConnectedMetamourRegular_two_eight
  | m + 9 =>
    rw [countConnectedMetamourRegular_two_of_nine_le (by omega),
      countPartitionsAtLeastThree_eq_partAtLeast]
    rfl

/-- Exact values of $m_{=2}(n)$ for $1 \le n \le 20$. -/
theorem countConnectedMetamourRegular_two_table :
    List.map (countConnectedMetamourRegular 2) (List.range' 1 20) =
      [0, 0, 0, 0, 1, 11, 9, 7, 5, 6, 7, 10, 11, 14, 18, 22, 26, 34, 40, 50] := by
  rw [show countConnectedMetamourRegular 2 = connTwoCount from
    funext countConnectedMetamourRegular_two_eq_connTwoCount]
  decide

end Papers.arxiv_2005_14121
