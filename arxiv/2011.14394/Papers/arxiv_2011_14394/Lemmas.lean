module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Charbel Bou Hanna, "Paths in tournaments, a simple proof of Rosenfeld's Conjecture",
arXiv:2011.14394 (v1), https://arxiv.org/abs/2011.14394v1. Original paper copyright (c) 2020
Charbel Bou Hanna, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.AntidirectedPath
public import Papers.arxiv_2011_14394.BaseCases

/-!
# Preliminary Theorems, Exception-Deletion Bound, and the Simple Lemma

Formalizes Theorems 1–3, Lemma 1 (with its out-neighbor deletion corollary), and Lemma 2
(the Simple Lemma, its outdegree-zero dual, and non-extremity corollary) from Charbel Bou Hanna,
"Paths in tournaments, a simple proof of Rosenfeld's Conjecture" (`arXiv:2011.14394v1`).

## Main declarations

- `Papers.arxiv_2011_14394.theorem_one`,
  `Papers.arxiv_2011_14394.scc_initial_segment_directedPath_ending`
- `Papers.arxiv_2011_14394.theorem_two`,
  `Papers.arxiv_2011_14394.isGrunbaumException_copy_any_origin`
- `Papers.arxiv_2011_14394.theorem_three`
- `Papers.arxiv_2011_14394.lemma_one`,
  `Papers.arxiv_2011_14394.exists_outNeighbor_erase_not_isGrunbaumException`
- `Papers.arxiv_2011_14394.RosenfeldIH`,
  `Papers.arxiv_2011_14394.rosenfeldIH_iff`,
  `Papers.arxiv_2011_14394.simple_lemma_part_one`,
  `Papers.arxiv_2011_14394.simple_lemma_part_two`,
  `Papers.arxiv_2011_14394.simple_lemma_dual_part_one`,
  `Papers.arxiv_2011_14394.simple_lemma_dual_part_two`,
  `Papers.arxiv_2011_14394.exists_copy_avoiding_source_ends`

## Source correspondence

- `arXiv:2011.14394v1` (`Thesis.tex`, Section 1–2):
  - Theorem 1 (Camion) and SCC initial-segment directed path consequence (`theorem_one`,
    `scc_initial_segment_directedPath_ending`).
  - Theorem 2 (Grünbaum) and vertex-transitivity remark (`theorem_two`,
    `isGrunbaumException_copy_any_origin`).
  - Theorem 3 (El Sahili–Ghazo Hanna) (`theorem_three`).
  - Lemma 1 (`lemma_one`) and out-neighbor deletion corollary
    (`exists_outNeighbor_erase_not_isGrunbaumException`, for `|V| ∈ {5, 7}`; `T₃` is covered in
    base cases and its `1`-vertex deletion is not a Grünbaum exception).
  - Lemma 2 (Simple Lemma) (`simple_lemma_part_one`, `simple_lemma_part_two`), dual
    (`simple_lemma_dual_part_one`, `simple_lemma_dual_part_two`), and non-extremity corollary
    (`exists_copy_avoiding_source_ends`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_14394

open Digraph Finset Function

/-! ### Section 1: Paper Preliminaries (Theorems 1, 2, 3) -/

section UpstreamTheorems

/-- **Theorem 1** (Camion 1959): a finite tournament `D` (`3 ≤ |V|`) is strongly connected iff it
contains a Hamiltonian directed cycle. -/
theorem theorem_one {V : Type*} [Fintype V] {D : Digraph V} (hD : D.IsTournament)
    (hcard : 3 ≤ Fintype.card V) :
    @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩ ↔
      ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle ∧ c.length = Fintype.card V :=
  hD.isStronglyConnected_iff_exists_hamiltonian_cycle hcard

/-- Consequence of Theorem 1: in a finite tournament `D`, every initial condensation segment
`{v : V | D.toSCC v ≤ C}` has a directed Hamiltonian path ending at any `x ∈ C.carrier`. -/
theorem scc_initial_segment_directedPath_ending {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsTournament) (C : D.SCC) {x : V} (hx : x ∈ C.carrier) :
    ∃ (k : ℕ) (f : (orientedPath k (directedDirs true k)).Copy D),
      k + 1 = {v : V | D.toSCC v ≤ C}.ncard ∧ f (Fin.last k) = x ∧
        Set.range f = {v : V | D.toSCC v ≤ C} := by
  obtain ⟨k, f, hk, hlast, hrange⟩ := hD.exists_copy_directedPath_initial_sccs C hx
  refine ⟨k, orientedPathCast rfl (fun i ↦ ?_) f, hk, ?_, ?_⟩
  · simp
  · rw [orientedPathCast_last]; exact hlast
  · rw [range_orientedPathCast]; exact Set.ext hrange

/-- **Theorem 2** (Grünbaum 1971): a finite tournament `D` contains a Hamiltonian copy of any
antidirected oriented path `P` (`|U| = |V|`) iff `¬ D.IsGrunbaumException`. -/
theorem theorem_two {U V : Type*} [Fintype U] [Fintype V] {P : Digraph U} (hP : P.IsOrientedPath)
    (had : P.IsAntiDirected) {D : Digraph V} (hD : D.IsTournament)
    (hcard : Fintype.card U = Fintype.card V) :
    P.ContainsCopy D ↔ ¬ D.IsGrunbaumException :=
  hD.containsCopy_isOrientedPath_isAntiDirected_iff hP had hcard

/-- Vertex-transitivity remark following Theorem 2: if `D ∈ {T₃, T₅, T₇}` contains a copy of `P`,
then every vertex `x : V` is the origin of a copy of `P` in `D`. -/
theorem isGrunbaumException_copy_any_origin {U V : Type*} [Fintype V] {P : Digraph U}
    {D : Digraph V} (hex : D.IsGrunbaumException) (hc : P.ContainsCopy D) (u₀ : U) (x : V) :
    ∃ f : P.Copy D, f u₀ = x :=
  hex.exists_copy_apply_eq_of_containsCopy hc u₀ x

/-- **Theorem 3** (El Sahili–Ghazo Hanna): an oriented path `P` lies in a finite tournament `D`
iff `P` lies in `D.reverse`. -/
theorem theorem_three {U V : Type*} [Fintype U] [Finite V] {P : Digraph U} (hP : P.IsOrientedPath)
    {D : Digraph V} (hD : D.IsTournament) :
    P.ContainsCopy D.reverse ↔ P.ContainsCopy D :=
  hD.containsCopy_isOrientedPath_reverse_iff hP

end UpstreamTheorems

/-! ### Section 2: Lemma 1 and Out-Neighbor Exception Deletion -/

section LemmaOne

private lemma card_compl_singleton {V : Type*} [Fintype V] (v : V)
    [Fintype ↑({v}ᶜ : Set V)] : Fintype.card ↑({v}ᶜ : Set V) = Fintype.card V - 1 := by
  classical
  have heq : ↑({v}ᶜ : Set V) ≃ Finset.univ.erase v := Equiv.subtypeEquivRight fun x ↦ by simp
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ]

private lemma card_compl_pair {V : Type*} [Fintype V] {x y : V} (hxy : x ≠ y)
    [Fintype ↑({x, y}ᶜ : Set V)] : Fintype.card ↑({x, y}ᶜ : Set V) = Fintype.card V - 2 := by
  classical
  have heq : ↑({x, y}ᶜ : Set V) ≃ ((Finset.univ.erase x).erase y) :=
    Equiv.subtypeEquivRight fun z ↦ by simp [and_comm]
  rw [Fintype.card_congr heq, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩),
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  omega

private lemma outDegree_eq_induce_compl_add {V : Type*} [Fintype V] (D : Digraph V) {x w : V}
    (hxw : x ≠ w) [Fintype ↑({w}ᶜ : Set V)] :
    D.outDegree x = (D.induce ({w}ᶜ : Set V)).outDegree ⟨x, hxw⟩ +
      by classical exact if D.Adj x w then 1 else 0 := by
  classical
  rw [outDegree_eq_card_filter, outDegree_eq_card_filter]
  have hcard_map : #{u : ↑({w}ᶜ : Set V) | (D.induce ({w}ᶜ : Set V)).Adj ⟨x, hxw⟩ u} =
      #((Finset.univ.filter fun u : V ↦ D.Adj x u).erase w) := by
    refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ?_)
    · simp only [mem_filter, mem_univ, true_and, induce_adj, mem_erase] at hu ⊢
      exact ⟨u.2, hu⟩
    · simp only [mem_erase, mem_filter, mem_univ, true_and] at hu
      exact ⟨⟨u, hu.1⟩, by simp [hu.2], rfl⟩
  rw [hcard_map]
  by_cases hxw_adj : D.Adj x w
  · simp only [hxw_adj, ↓reduceIte]
    have hwmem : w ∈ Finset.univ.filter fun u : V ↦ D.Adj x u := by simp [hxw_adj]
    exact (Finset.card_erase_add_one hwmem).symm
  · simp only [hxw_adj, ↓reduceIte, Nat.add_zero]
    have hwnot : w ∉ Finset.univ.filter fun u : V ↦ D.Adj x u := by simp [hxw_adj]
    rw [Finset.erase_eq_of_notMem hwnot]

/-- **Lemma 1**: For any finite tournament `D`, at most two vertices `v : V` satisfy
`(D.induce ({v}ᶜ : Set V)).IsGrunbaumException`. -/
theorem lemma_one {V : Type*} [Finite V] (D : Digraph V) (hD : D.IsTournament) :
    ({v : V | ∃ _ : Fintype ↑({v}ᶜ : Set V),
      (D.induce ({v}ᶜ : Set V)).IsGrunbaumException}).ncard ≤ 2 := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  by_contra hgt
  have hlt : 3 ≤ ({v : V | ∃ _ : Fintype ↑({v}ᶜ : Set V),
      (D.induce ({v}ᶜ : Set V)).IsGrunbaumException}).ncard := by omega
  obtain ⟨S, hS_sub, hS_card⟩ := Set.exists_subset_card_eq hlt
  obtain ⟨a, b, c, hab, hac, hbc, hS_eq⟩ := Set.ncard_eq_three.mp hS_card
  have ha : (D.induce ({a}ᶜ : Set V)).IsGrunbaumException := by
    have ha_mem : a ∈ S := by rw [hS_eq]; simp
    obtain ⟨_, h⟩ := hS_sub ha_mem
    convert h
  have hb : (D.induce ({b}ᶜ : Set V)).IsGrunbaumException := by
    have hb_mem : b ∈ S := by rw [hS_eq]; simp
    obtain ⟨_, h⟩ := hS_sub hb_mem
    convert h
  have hc : (D.induce ({c}ᶜ : Set V)).IsGrunbaumException := by
    have hc_mem : c ∈ S := by rw [hS_eq]; simp
    obtain ⟨_, h⟩ := hS_sub hc_mem
    convert h
  have hadj_iff : ∀ x y z : V, x ≠ y → x ≠ z →
      (D.induce ({y}ᶜ : Set V)).IsGrunbaumException →
      (D.induce ({z}ᶜ : Set V)).IsGrunbaumException →
      (D.Adj x y ↔ D.Adj x z) := by
    intro x y z hxy hxz hy hz
    have hcy : Fintype.card ↑({y}ᶜ : Set V) = Fintype.card V - 1 := card_compl_singleton y
    have hcz : Fintype.card ↑({z}ᶜ : Set V) = Fintype.card V - 1 := card_compl_singleton z
    have hdy := hy.two_mul_outDegree_add_one ⟨x, hxy⟩
    have hdz := hz.two_mul_outDegree_add_one ⟨x, hxz⟩
    have hd_eq : (D.induce ({y}ᶜ : Set V)).outDegree ⟨x, hxy⟩ =
        (D.induce ({z}ᶜ : Set V)).outDegree ⟨x, hxz⟩ := by omega
    have hx1 := outDegree_eq_induce_compl_add D hxy
    have hx2 := outDegree_eq_induce_compl_add D hxz
    by_cases h1 : D.Adj x y <;> by_cases h2 : D.Adj x z
    · exact iff_of_true h1 h2
    · simp only [h1, h2, ↓reduceIte] at hx1 hx2; omega
    · simp only [h1, h2, ↓reduceIte] at hx1 hx2; omega
    · exact iff_of_false h1 h2
  rcases hD.adj_or_adj hab with h_ab | h_ba
  · have h_ac : D.Adj a c := (hadj_iff a b c hab hac hb hc).mp h_ab
    have h_ca : ¬ D.Adj c a := hD.isOriented.not_adj_symm h_ac
    have h_cb : ¬ D.Adj c b := (hadj_iff c a b hac.symm hbc.symm ha hb).not.mp h_ca
    have h_bc : D.Adj b c := (hD.adj_or_adj hbc).resolve_right h_cb
    have h_ba : D.Adj b a := (hadj_iff b c a hbc hab.symm hc ha).mp h_bc
    exact hD.isOriented.not_adj_symm h_ab h_ba
  · have h_bc : D.Adj b c := (hadj_iff b a c hab.symm hbc ha hc).mp h_ba
    have h_cb : ¬ D.Adj c b := hD.isOriented.not_adj_symm h_bc
    have h_ca : ¬ D.Adj c a := (hadj_iff c b a hbc.symm hac.symm hb ha).not.mp h_cb
    have h_ac : D.Adj a c := (hD.adj_or_adj hac).resolve_right h_ca
    have h_ab : D.Adj a b := (hadj_iff a c b hac hab hc hb).mp h_ac
    exact hD.isOriented.not_adj_symm h_ba h_ab

/-- Corollary following Lemma 1: if `D ∈ {T₃, T₅, T₇}`, then for every `x : V` there exists an
out-neighbor `y ∈ D.outNeighborSet x` such that `D - {x, y} ∉ {T₃, T₅, T₇}`. -/
theorem exists_outNeighbor_erase_not_isGrunbaumException {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hex : D.IsGrunbaumException) (x : V) :
    ∃ y : V, D.Adj x y ∧ ¬ (D.induce ({x, y}ᶜ : Set V)).IsGrunbaumException := by
  classical
  have hD := hex.isTournament
  have hdeg_x : 2 * D.outDegree x + 1 = Fintype.card V := hex.two_mul_outDegree_add_one x
  rcases hex.card_eq with h3 | h5 | h7
  · have hpos : 0 < D.outDegree x := by omega
    obtain ⟨y, hxy⟩ := outDegree_pos_iff.mp hpos
    refine ⟨y, hxy, fun hgr ↦ ?_⟩
    have hcxy := card_compl_pair (hD.isLoopless.ne_of_adj hxy)
    rcases hgr.card_eq with h | h | h <;> omega
  · obtain ⟨φ⟩ := iso_regTournamentFive_of_isBalanced h5 hD hex.isBalanced
    let y := φ.symm (φ x + 1)
    have hxy : D.Adj x y := by
      rw [← φ.map_rel_iff, φ.apply_symm_apply, regTournamentFive_adj]
      exact .inl (by ring)
    have hne : ∀ k : ZMod 5, k ≠ 0 → k ≠ 1 →
        φ.symm (φ x + k) ≠ x ∧ φ.symm (φ x + k) ≠ y := by
      intro k hk0 hk1
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h' := congrArg φ h
        rw [φ.apply_symm_apply] at h'
        have hk : k = 0 := by rw [← add_sub_cancel_left (φ x) k, h', sub_self]
        exact hk0 hk
      · have h' := congrArg φ h
        rw [φ.apply_symm_apply] at h'
        have hk : k = 1 := by
          have h1 : φ x + k = φ x + 1 := by simpa [y] using h'
          exact add_left_cancel h1
        exact hk1 hk
    obtain ⟨hz2x, hz2y⟩ := hne 2 (by decide) (by decide)
    obtain ⟨hz3x, hz3y⟩ := hne 3 (by decide) (by decide)
    obtain ⟨hz4x, hz4y⟩ := hne 4 (by decide) (by decide)
    let z : ↑({x, y}ᶜ : Set V) := ⟨φ.symm (φ x + 2), by simp [hz2x, hz2y]⟩
    let w₃ : ↑({x, y}ᶜ : Set V) := ⟨φ.symm (φ x + 3), by simp [hz3x, hz3y]⟩
    let w₄ : ↑({x, y}ᶜ : Set V) := ⟨φ.symm (φ x + 4), by simp [hz4x, hz4y]⟩
    refine ⟨y, hxy, fun hgr ↦ ?_⟩
    have hw_ne : w₃ ≠ w₄ := fun h ↦ by
      have h' := congrArg (fun u : ↑({x, y}ᶜ : Set V) ↦ φ u.1) h
      simp only [w₃, w₄, φ.apply_symm_apply] at h'
      exact absurd (add_left_cancel h') (by decide)
    have hadj₃ : (D.induce ({x, y}ᶜ : Set V)).Adj z w₃ := by
      rw [induce_adj, ← φ.map_rel_iff]; simp only [z, w₃, φ.apply_symm_apply, regTournamentFive_adj]
      exact .inl (by ring)
    have hadj₄ : (D.induce ({x, y}ᶜ : Set V)).Adj z w₄ := by
      rw [induce_adj, ← φ.map_rel_iff]; simp only [z, w₄, φ.apply_symm_apply, regTournamentFive_adj]
      exact .inr (by ring)
    have h2le : 2 ≤ (D.induce ({x, y}ᶜ : Set V)).outDegree z := by
      rw [outDegree_eq_card_filter]
      have hsub : {w₃, w₄} ⊆ Finset.univ.filter
          fun u ↦ (D.induce ({x, y}ᶜ : Set V)).Adj z u := by
        intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · simp only [mem_filter, mem_univ, true_and]; exact hadj₃
        · simp only [mem_filter, mem_univ, true_and]; exact hadj₄
      calc 2 = ({w₃, w₄} : Finset _).card := (Finset.card_pair hw_ne).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hbal := hgr.two_mul_outDegree_add_one z
    have hcz := card_compl_pair (hD.isLoopless.ne_of_adj hxy)
    omega
  · by_contra hall
    push Not at hall
    let Dx := D.induce ({x}ᶜ : Set V)
    have hDx : Dx.IsTournament := hD.induce ({x}ᶜ : Set V)
    have hlem := lemma_one Dx hDx
    let S : Set ↑({x}ᶜ : Set V) := {z : ↑({x}ᶜ : Set V) | D.Adj x z.1}
    have hS_sub : S ⊆ {z : ↑({x}ᶜ : Set V) |
        ∃ _ : Fintype ↑({z}ᶜ : Set ↑({x}ᶜ : Set V)),
          (Dx.induce ({z}ᶜ : Set ↑({x}ᶜ : Set V))).IsGrunbaumException} := by
      intro z hz
      refine ⟨inferInstance, ?_⟩
      let heq : ↑({x, z.1}ᶜ : Set V) ≃ ↑({z}ᶜ : Set ↑({x}ᶜ : Set V)) :=
        { toFun := fun w ↦ ⟨⟨w.1, fun hwx ↦ w.2 (by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwx ⊢
              exact .inl hwx)⟩, fun hwz ↦
            w.2 (Set.mem_insert_of_mem x (by
              simp only [Set.mem_singleton_iff] at hwz ⊢
              exact congrArg Subtype.val hwz))⟩
          invFun := fun w ↦ ⟨w.1.1, fun hw ↦ by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
            rcases hw with hwx | hwz
            · exact w.1.2 hwx
            · exact w.2 (Subtype.ext hwz)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let ψ : (D.induce ({x, z.1}ᶜ : Set V)).Iso (Dx.induce ({z}ᶜ : Set ↑({x}ᶜ : Set V))) :=
        { toEquiv := heq
          map_rel_iff' := fun {a b} ↦ by simp only [Dx, induce_adj]; rfl }
      exact ψ.isGrunbaumException_iff.mp (hall z.1 hz)
    have hS_card : S.ncard = D.outDegree x := by
      rw [outDegree_eq_ncard]
      refine Set.ncard_congr (fun z _ ↦ z.1) (fun _ hz ↦ hz)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ⟨⟨w, (hD.isLoopless.ne_of_adj hw).symm⟩, hw, rfl⟩)
    have hle := Set.ncard_le_ncard hS_sub (Set.toFinite _)
    omega

end LemmaOne

/-! ### Section 3: Inductive Hypothesis and the Simple Lemma (Lemma 2) -/

section SimpleLemma

universe u

/-- Strong inductive hypothesis up to `n`: every finite tournament `E : Digraph W` (`|W| < n`)
contains a spanning copy of every oriented path `orientedPath k dirs` (`k + 1 = |W|`), unless
`E.IsGrunbaumException` and `orientedPath k dirs` is anti-directed. -/
def RosenfeldIH (n : ℕ) : Prop :=
  ∀ ⦃W : Type u⦄ [Fintype W] (E : Digraph W),
    Fintype.card W < n → E.IsTournament →
    ∀ (k : ℕ) (dirs : Fin k → Bool), k + 1 = Fintype.card W →
      ¬ (E.IsGrunbaumException ∧ (orientedPath k dirs).IsAntiDirected) →
      (orientedPath k dirs).ContainsCopy E

lemma rosenfeldIH_def (n : ℕ) :
    RosenfeldIH.{u} n =
      (∀ ⦃W : Type u⦄ [Fintype W] (E : Digraph W),
        Fintype.card W < n → E.IsTournament →
        ∀ (k : ℕ) (dirs : Fin k → Bool), k + 1 = Fintype.card W →
          ¬ (E.IsGrunbaumException ∧ (orientedPath k dirs).IsAntiDirected) →
          (orientedPath k dirs).ContainsCopy E) := by rfl

theorem rosenfeldIH_iff (n : ℕ) :
    RosenfeldIH.{u} n ↔
      ∀ ⦃W : Type u⦄ [Fintype W] (E : Digraph W),
        Fintype.card W < n → E.IsTournament →
        ∀ (k : ℕ) (dirs : Fin k → Bool), k + 1 = Fintype.card W →
          ¬ (E.IsGrunbaumException ∧ (orientedPath k dirs).IsAntiDirected) →
          (orientedPath k dirs).ContainsCopy E := by rfl

private lemma exists_min_source_of_not_isDirected {k : ℕ} (hk2 : 2 ≤ k) {dirs : Fin k → Bool}
    (hndir : ¬ IsDirectedDirs k dirs) :
    (∃ (j : ℕ) (hj0 : 0 < j) (hjk : j < k),
      dirs ⟨j - 1, by omega⟩ = false ∧ dirs ⟨j, hjk⟩ = true) ∨
    (dirs ⟨k - 1, by omega⟩ = false ∧
      ∀ (j : ℕ) (hj0 : 0 < j) (hjk : j < k),
        ¬ (dirs ⟨j - 1, by omega⟩ = false ∧ dirs ⟨j, hjk⟩ = true)) := by
  by_cases hex : ∃ (j : ℕ) (hj0 : 0 < j) (hjk : j < k),
      dirs ⟨j - 1, by omega⟩ = false ∧ dirs ⟨j, hjk⟩ = true
  · exact .inl hex
  · refine .inr ⟨?_, fun j hj0 hjk hbad ↦ hex ⟨j, hj0, hjk, hbad⟩⟩
    by_contra htrue
    have hlast : dirs ⟨k - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false htrue
    have hall : ∀ (m : ℕ) (hm : m < k), dirs ⟨k - 1 - m, by omega⟩ = true := by
      intro m
      induction m with
      | zero => intro _; simpa using hlast
      | succ m ih =>
        intro hm
        have ihm := ih (by omega)
        by_contra hfalse
        have hbf : dirs ⟨k - 1 - (m + 1), by omega⟩ = false :=
          Bool.eq_false_of_not_eq_true hfalse
        have heq : (⟨k - 1 - (m + 1), by omega⟩ : Fin k) =
            ⟨(k - 1 - m) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        exact hex ⟨k - 1 - m, by omega, by omega, heq ▸ hbf, ihm⟩
    apply hndir
    rw [isDirectedDirs_iff]
    refine .inl fun i ↦ ?_
    have hm := hall (k - 1 - i.val) (by omega)
    have hi : (⟨k - 1 - (k - 1 - i.val), by omega⟩ : Fin k) = i :=
      Fin.ext (by dsimp; omega)
    rwa [hi] at hm

private lemma isTThree_and_pPlusOneTwo_of_antiDirected_init {k : ℕ} (hk3 : 3 ≤ k)
    {dirs : Fin k → Bool}
    (hlast : dirs ⟨k - 1, by omega⟩ = false)
    (hno : ∀ (j : ℕ) (hj0 : 0 < j) (hjk : j < k),
      ¬ (dirs ⟨j - 1, by omega⟩ = false ∧ dirs ⟨j, hjk⟩ = true))
    (hndir : ¬ IsDirectedDirs k dirs)
    (had : (orientedPath (k - 1) (sliceDirs dirs 0 (k - 1) (by omega))).IsAntiDirected) :
    ∃ hk : k = 3, (hk ▸ dirs) = pPlusOneTwo := by
  have hmono : ∀ (a b : ℕ) (ha : a ≤ b) (hb : b < k),
      dirs ⟨a, by omega⟩ = false → dirs ⟨b, hb⟩ = false := by
    intro a b ha hb hfa
    have hdiff : ∀ (d : ℕ) (hd : a + d < k), dirs ⟨a + d, hd⟩ = false := by
      intro d
      induction d with
      | zero => intro _; simpa using hfa
      | succ d ih =>
        intro had1
        have hprev := ih (by omega)
        by_contra hnt
        have ht : dirs ⟨a + d + 1, had1⟩ = true := Bool.eq_true_of_not_eq_false hnt
        have hpre' : dirs ⟨(a + d + 1) - 1, by omega⟩ = false := by
          simpa [Nat.add_sub_cancel] using hprev
        exact hno (a + d + 1) (by omega) had1 ⟨hpre', ht⟩
    have hba := hdiff (b - a) (by omega)
    have hidx : (⟨a + (b - a), by omega⟩ : Fin k) = ⟨b, hb⟩ := Fin.ext (by dsimp; omega)
    rwa [hidx] at hba
  have hd0 : dirs ⟨0, by omega⟩ = true := by
    by_contra hf
    have hf0 := Bool.eq_false_of_not_eq_true hf
    apply hndir
    rw [isDirectedDirs_iff]
    exact .inr fun i ↦ hmono 0 i.val (Nat.zero_le _) i.isLt hf0
  rw [isAntiDirected_orientedPath_iff] at had
  have had0 := had 0 (by omega)
  simp only [sliceDirs_apply, Nat.zero_add, hd0] at had0
  have hd1 : dirs ⟨1, by omega⟩ = false := by
    cases h1 : dirs ⟨1, by omega⟩
    · rfl
    · exact absurd h1.symm had0
  have hd2 : dirs ⟨2, by omega⟩ = false := hmono 1 2 (by omega) (by omega) hd1
  by_cases hgt : 3 < k
  · have had1 := had 1 (by omega)
    simp only [sliceDirs_apply, Nat.zero_add, hd1, hd2, ne_eq, not_true_eq_false] at had1
  · have hk : k = 3 := by omega
    subst hk
    refine ⟨rfl, ?_⟩
    funext i
    fin_cases i
    · simpa [pPlusOneTwo_zero] using hd0
    · simpa [pPlusOneTwo_one] using hd1
    · simpa [pPlusOneTwo_two] using hd2

private lemma spliceDirs_not_both_isAntiDirected {k : ℕ} (hk3 : 3 ≤ k) {dirs : Fin k → Bool}
    {j : ℕ} (hj0 : 0 < j) (hjk : j < k) :
    ∃ b : Bool, ¬ (orientedPath (k - 1) (fun i : Fin (k - 1) ↦
      if i.val + 1 < j then dirs ⟨i.val, by omega⟩
      else if i.val + 1 = j then b
      else dirs ⟨i.val + 1, by omega⟩)).IsAntiDirected := by
  by_cases hj1 : j = 1
  · subst hj1
    refine ⟨dirs ⟨2, by omega⟩, fun had ↦ ?_⟩
    rw [isAntiDirected_orientedPath_iff] at had
    have h01 := had 0 (by omega)
    simp only [Nat.reduceAdd, ↓reduceIte] at h01
    exact h01 rfl
  · refine ⟨dirs ⟨j - 2, by omega⟩, fun had ↦ ?_⟩
    rw [isAntiDirected_orientedPath_iff] at had
    have hadj := had (j - 2) (by omega)
    have h1 : (j - 2) + 1 < j := by omega
    have h3 : (j - 2 + 1) + 1 = j := by omega
    simp only [h1, ↓reduceIte, h3, lt_irrefl] at hadj
    exact hadj rfl

private lemma insert_interior_source {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {v : V} (hv : D.inDegree v = 0) {k : ℕ} (hk3 : 3 ≤ k)
    {dirs : Fin k → Bool} {j : ℕ} (hj0 : 0 < j) (hjk : j < k)
    (hprev : dirs ⟨j - 1, by omega⟩ = false) (hnext : dirs ⟨j, hjk⟩ = true)
    {b : Bool}
    (g : (orientedPath (k - 1) (fun i : Fin (k - 1) ↦
      if i.val + 1 < j then dirs ⟨i.val, by omega⟩
      else if i.val + 1 = j then b
      else dirs ⟨i.val + 1, by omega⟩)).Copy (D.induce ({v}ᶜ : Set V))) :
    ∃ f : (orientedPath k dirs).Copy D,
      f 0 = (g 0).1 ∧ f (Fin.last k) = (g (Fin.last (k - 1))).1 := by
  let d' : Fin (k - 1) → Bool := fun i ↦
    if i.val + 1 < j then dirs ⟨i.val, by omega⟩
    else if i.val + 1 = j then b
    else dirs ⟨i.val + 1, by omega⟩
  let g₀ : (orientedPath (k - 1) d').Copy D := (Copy.induce D ({v}ᶜ : Set V)).comp g
  have hv_not : v ∉ Set.range g₀ := by rintro ⟨t, ht⟩; exact (g t).2 ht
  have hv_adj : ∀ t : Fin ((k - 1) + 1), D.Adj v (g₀ t) :=
    fun t ↦ hD.inDegree_eq_zero_iff_forall_ne_adj.mp hv (g₀ t) (g t).2
  have hk_eq : k = (k - 1) + 1 := by omega
  let dirs' : Fin ((k - 1) + 1) → Bool := fun i ↦ dirs (i.cast hk_eq.symm)
  have hleft : ∀ (i : ℕ) (hi : i + 1 < j), d' ⟨i, by omega⟩ = dirs' ⟨i, by omega⟩ := fun i hi ↦ by
    simp [d', dirs', hi]
  have hright : ∀ (i : ℕ), j ≤ i → ∀ (hi2 : i < k - 1),
      d' ⟨i, hi2⟩ = dirs' ⟨i + 1, by omega⟩ := fun i hij hi2 ↦ by
    have h1 : ¬ i + 1 < j := by omega
    have h2 : i + 1 ≠ j := by omega
    simp [d', dirs', h1, h2]
  have hprev' : 0 < j →
      D.orientedPathDirAdj (dirs' ⟨j - 1, by omega⟩) (g₀ ⟨j - 1, by omega⟩) v := fun _ ↦ by
    simp only [dirs', Fin.cast_mk]
    rw [show dirs ⟨j - 1, by omega⟩ = false from hprev, orientedPathDirAdj_false]
    exact hv_adj _
  have hnext' : ∀ hjlt : j < (k - 1) + 1,
      D.orientedPathDirAdj (dirs' ⟨j, hjlt⟩) v (g₀ ⟨j, hjlt⟩) := fun hjlt ↦ by
    simp only [dirs', Fin.cast_mk]
    rw [show dirs ⟨j, hjk⟩ = true from hnext, orientedPathDirAdj_true]
    exact hv_adj _
  let f₀ : (orientedPath ((k - 1) + 1) dirs').Copy D :=
    orientedPathInsertAt g₀ v hv_not j (by omega) hleft hright hprev' hnext'
  let f : (orientedPath k dirs).Copy D := orientedPathCast hk_eq.symm (fun i ↦ rfl) f₀
  refine ⟨f, ?_, ?_⟩
  · have h0 := orientedPathInsertAt_zero_of_pos g₀ v hv_not j (by omega)
      hleft hright hprev' hnext' hj0
    rw [orientedPathCast_zero, h0]; rfl
  · have hl := orientedPathInsertAt_last_of_lt g₀ v hv_not j (by omega)
      hleft hright hprev' hnext' (by omega)
    have hfl : f (Fin.last k) = f₀ (Fin.last ((k - 1) + 1)) := by
      simp only [f, orientedPathCast_apply]; congr 1; ext; simp
    rw [hfl, hl]; rfl

private lemma insert_final_source {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {v : V} (hv : D.inDegree v = 0) {k : ℕ} (hk1 : 1 ≤ k)
    {dirs : Fin k → Bool} (hlast : dirs ⟨k - 1, by omega⟩ = false)
    (g : (orientedPath (k - 1) (sliceDirs dirs 0 (k - 1) (by omega))).Copy
      (D.induce ({v}ᶜ : Set V))) :
    ∃ f : (orientedPath k dirs).Copy D, f 0 = (g 0).1 := by
  let g₀ : (orientedPath (k - 1) (sliceDirs dirs 0 (k - 1) (by omega))).Copy D :=
    (Copy.induce D ({v}ᶜ : Set V)).comp g
  have hv_not : v ∉ Set.range g₀ := by rintro ⟨t, ht⟩; exact (g t).2 ht
  have hk_eq : k = (k - 1) + 1 := by omega
  let dirs' : Fin ((k - 1) + 1) → Bool := fun i ↦ dirs (i.cast hk_eq.symm)
  have hleft : ∀ (i : ℕ) (hi : i + 1 < k),
      sliceDirs dirs 0 (k - 1) (by omega) ⟨i, by omega⟩ = dirs' ⟨i, by omega⟩ := fun i hi ↦ by
    simp [dirs', sliceDirs_apply]
  have hright : ∀ (i : ℕ), k ≤ i → ∀ (hi2 : i < k - 1),
      sliceDirs dirs 0 (k - 1) (by omega) ⟨i, hi2⟩ = dirs' ⟨i + 1, by omega⟩ := fun i hij hi2 ↦ by
    omega
  have hprev' : 0 < k →
      D.orientedPathDirAdj (dirs' ⟨k - 1, by omega⟩) (g₀ ⟨k - 1, by omega⟩) v := fun _ ↦ by
    simp only [dirs', Fin.cast_mk]
    rw [hlast, orientedPathDirAdj_false]
    exact hD.inDegree_eq_zero_iff_forall_ne_adj.mp hv _ (g _).2
  have hnext' : ∀ hjk : k < (k - 1) + 1,
      D.orientedPathDirAdj (dirs' ⟨k, hjk⟩) v (g₀ ⟨k, hjk⟩) := fun hjk ↦ by omega
  let f₀ : (orientedPath ((k - 1) + 1) dirs').Copy D :=
    orientedPathInsertAt g₀ v hv_not k (by omega) hleft hright hprev' hnext'
  let f : (orientedPath k dirs).Copy D := orientedPathCast hk_eq.symm (fun i ↦ rfl) f₀
  have h0 := orientedPathInsertAt_zero_of_pos g₀ v hv_not k (by omega)
    hleft hright hprev' hnext' hk1
  refine ⟨f, ?_⟩
  rw [orientedPathCast_zero, h0]; rfl

/-- **Lemma 2 (Simple Lemma), Part 1**: under `RosenfeldIH n`, if `4 ≤ |V| ≤ n`, `D.inDegree v = 0`,
`orientedPath k dirs` (`k + 1 = |V|`) is non-directed, and `(k = 3 ∧ dirs = pPlusOneTwo ∧ ...)`
fails, then `D` contains a spanning copy of `orientedPath k dirs` with origin `≠ v`. -/
theorem simple_lemma_part_one {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hn4 : 4 ≤ Fintype.card V)
    (hle : Fintype.card V ≤ n) {v : V} (hv : D.inDegree v = 0) {k : ℕ}
    (hk : k + 1 = Fintype.card V) {dirs : Fin k → Bool}
    (hndir : ¬ IsDirectedDirs k dirs)
    (hnot : ¬ (∃ hk3 : k = 3, (hk3 ▸ dirs) = pPlusOneTwo ∧
      Nonempty ((D.induce ({v}ᶜ : Set V)).Iso cycTournamentFinThree))) :
    ∃ f : (orientedPath k dirs).Copy D, f 0 ≠ v := by
  classical
  have hcard_c : Fintype.card ↑({v}ᶜ : Set V) = Fintype.card V - 1 := card_compl_singleton v
  rcases exists_min_source_of_not_isDirected (by omega : 2 ≤ k) hndir with
    ⟨j, hj0, hjk, hprev, hnext⟩ | ⟨hlast, hno⟩
  · obtain ⟨b, hnb⟩ := spliceDirs_not_both_isAntiDirected (by omega : 3 ≤ k) hj0 hjk
    let d' : Fin (k - 1) → Bool := fun i ↦
      if i.val + 1 < j then dirs ⟨i.val, by omega⟩
      else if i.val + 1 = j then b
      else dirs ⟨i.val + 1, by omega⟩
    obtain ⟨g⟩ := ih (D.induce ({v}ᶜ : Set V)) (by omega) (hD.induce _) (k - 1) d' (by omega)
      (fun h ↦ hnb h.2)
    obtain ⟨f, hf0, _⟩ := insert_interior_source hD hv (by omega : 3 ≤ k) hj0 hjk hprev hnext g
    exact ⟨f, hf0 ▸ (g 0).2⟩
  · have hnot_ex : ¬ ((D.induce ({v}ᶜ : Set V)).IsGrunbaumException ∧
        (orientedPath (k - 1) (sliceDirs dirs 0 (k - 1) (by omega))).IsAntiDirected) := by
      rintro ⟨hex, had⟩
      obtain ⟨hk3, hdir3⟩ := isTThree_and_pPlusOneTwo_of_antiDirected_init (by omega : 3 ≤ k)
        hlast hno hndir had
      have hc3 : Fintype.card ↑({v}ᶜ : Set V) = 3 := by omega
      have hcyc : Nonempty ((D.induce ({v}ᶜ : Set V)).Iso cycTournamentFinThree) := by
        rw [isGrunbaumException_iff] at hex
        rcases hex with ⟨_, h⟩ | ⟨h5, _⟩ | ⟨h7, _⟩
        · exact h
        · omega
        · omega
      exact hnot ⟨hk3, hdir3, hcyc⟩
    obtain ⟨g⟩ := ih (D.induce ({v}ᶜ : Set V)) (by omega) (hD.induce _)
      (k - 1) (sliceDirs dirs 0 (k - 1) (by omega)) (by omega) hnot_ex
    obtain ⟨f, hf0⟩ := insert_final_source hD hv (by omega : 1 ≤ k) hlast g
    exact ⟨f, hf0 ▸ (g 0).2⟩

/-- **Lemma 2 (Simple Lemma), Part 2**: under the assumptions of Part 1, if in addition
`(D.induce ({v}ᶜ)).IsGrunbaumException`, then every vertex `x ≠ v` is the origin of a spanning
copy of `orientedPath k dirs` in `D`. -/
theorem simple_lemma_part_two {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hn4 : 4 ≤ Fintype.card V)
    (hle : Fintype.card V ≤ n) {v : V} (hv : D.inDegree v = 0) {k : ℕ}
    (hk : k + 1 = Fintype.card V) {dirs : Fin k → Bool}
    (hndir : ¬ IsDirectedDirs k dirs)
    [Fintype ↑({v}ᶜ : Set V)]
    (hex : (D.induce ({v}ᶜ : Set V)).IsGrunbaumException)
    (hnot : ¬ (∃ hk3 : k = 3, (hk3 ▸ dirs) = pPlusOneTwo ∧
      Nonempty ((D.induce ({v}ᶜ : Set V)).Iso cycTournamentFinThree)))
    {x : V} (hx : x ≠ v) :
    ∃ f : (orientedPath k dirs).Copy D, f 0 = x := by
  classical
  have hcard_c : Fintype.card ↑({v}ᶜ : Set V) = Fintype.card V - 1 := card_compl_singleton v
  rcases exists_min_source_of_not_isDirected (by omega : 2 ≤ k) hndir with
    ⟨j, hj0, hjk, hprev, hnext⟩ | ⟨hlast, hno⟩
  · obtain ⟨b, hnb⟩ := spliceDirs_not_both_isAntiDirected (by omega : 3 ≤ k) hj0 hjk
    let d' : Fin (k - 1) → Bool := fun i ↦
      if i.val + 1 < j then dirs ⟨i.val, by omega⟩
      else if i.val + 1 = j then b
      else dirs ⟨i.val + 1, by omega⟩
    have hc := ih (D.induce ({v}ᶜ : Set V)) (by omega) (hD.induce _) (k - 1) d' (by omega)
      (fun h ↦ hnb h.2)
    obtain ⟨g, hg0⟩ := hex.exists_copy_apply_eq_of_containsCopy hc 0 ⟨x, hx⟩
    obtain ⟨f, hf0, _⟩ := insert_interior_source hD hv (by omega : 3 ≤ k) hj0 hjk hprev hnext g
    exact ⟨f, hf0.trans (congrArg Subtype.val hg0)⟩
  · have hnot_ex : ¬ ((D.induce ({v}ᶜ : Set V)).IsGrunbaumException ∧
        (orientedPath (k - 1) (sliceDirs dirs 0 (k - 1) (by omega))).IsAntiDirected) := by
      rintro ⟨hex', had⟩
      obtain ⟨hk3, hdir3⟩ := isTThree_and_pPlusOneTwo_of_antiDirected_init (by omega : 3 ≤ k)
        hlast hno hndir had
      have hc3 : Fintype.card ↑({v}ᶜ : Set V) = 3 := by omega
      have hcyc : Nonempty ((D.induce ({v}ᶜ : Set V)).Iso cycTournamentFinThree) := by
        rw [isGrunbaumException_iff] at hex'
        rcases hex' with ⟨_, h⟩ | ⟨h5, _⟩ | ⟨h7, _⟩
        · exact h
        · omega
        · omega
      exact hnot ⟨hk3, hdir3, hcyc⟩
    have hc := ih (D.induce ({v}ᶜ : Set V)) (by omega) (hD.induce _)
      (k - 1) (sliceDirs dirs 0 (k - 1) (by omega)) (by omega) hnot_ex
    obtain ⟨g, hg0⟩ := hex.exists_copy_apply_eq_of_containsCopy hc 0 ⟨x, hx⟩
    obtain ⟨f, hf0⟩ := insert_final_source hD hv (by omega : 1 ≤ k) hlast g
    exact ⟨f, hf0.trans (congrArg Subtype.val hg0)⟩

/-- **Lemma 2 (Dual, Part 1)**: dual of `simple_lemma_part_one` for `D.outDegree v = 0` and
exception `pMinusOneTwo`. -/
theorem simple_lemma_dual_part_one {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hn4 : 4 ≤ Fintype.card V)
    (hle : Fintype.card V ≤ n) {v : V} (hv : D.outDegree v = 0) {k : ℕ}
    (hk : k + 1 = Fintype.card V) {dirs : Fin k → Bool}
    (hndir : ¬ IsDirectedDirs k dirs)
    (hnot : ¬ (∃ hk3 : k = 3, (hk3 ▸ dirs) = pMinusOneTwo ∧
      Nonempty ((D.induce ({v}ᶜ : Set V)).Iso cycTournamentFinThree))) :
    ∃ f : (orientedPath k dirs).Copy D, f 0 ≠ v := by
  classical
  have hrev_ndir : ¬ IsDirectedDirs k (flipDirs dirs) := by
    rw [isDirectedDirs_iff] at hndir ⊢
    rintro (ht | hf)
    · exact hndir (.inr fun i ↦ by simpa [flipDirs_apply] using ht i)
    · exact hndir (.inl fun i ↦ by simpa [flipDirs_apply] using hf i)
  have hrev_not : ¬ (∃ hk3 : k = 3, (hk3 ▸ flipDirs dirs) = pPlusOneTwo ∧
      Nonempty ((D.reverse.induce ({v}ᶜ : Set V)).Iso cycTournamentFinThree)) := by
    rintro ⟨hk3, hdir, ⟨ψ⟩⟩
    obtain ⟨χ⟩ := iso_cycTournamentFinThree_reverse
    refine hnot ⟨hk3, ?_, ⟨?_⟩⟩
    · subst hk3
      have hflip := congrArg flipDirs hdir
      simpa using hflip
    · exact (RelIso.mk ψ.toEquiv fun {a b} ↦ by
        simpa [induce_adj, reverse_adj] using ψ.map_rel_iff (a := b) (b := a)).trans χ
  obtain ⟨g, hg0⟩ := simple_lemma_part_one ih (isTournament_reverse_iff.mpr hD) hn4 hle
    (by simpa [inDegree_reverse] using hv) hk hrev_ndir hrev_not
  let f : (orientedPath k dirs).Copy D :=
    orientedPathCast rfl (fun i ↦ by simp)
      ((Copy.ofLE (le_of_eq (reverse_reverse D))).comp (orientedPathFlip g))
  refine ⟨f, ?_⟩
  rw [show f 0 = g 0 from by
    simp only [f, orientedPathCast_zero, Copy.comp_apply, orientedPathFlip_apply]; rfl]
  exact hg0

/-- **Lemma 2 (Dual, Part 2)**: dual of `simple_lemma_part_two` for `D.outDegree v = 0` and
exception `pMinusOneTwo`. -/
theorem simple_lemma_dual_part_two {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hn4 : 4 ≤ Fintype.card V)
    (hle : Fintype.card V ≤ n) {v : V} (hv : D.outDegree v = 0) {k : ℕ}
    (hk : k + 1 = Fintype.card V) {dirs : Fin k → Bool}
    (hndir : ¬ IsDirectedDirs k dirs)
    [Fintype ↑({v}ᶜ : Set V)]
    (hex : (D.induce ({v}ᶜ : Set V)).IsGrunbaumException)
    (hnot : ¬ (∃ hk3 : k = 3, (hk3 ▸ dirs) = pMinusOneTwo ∧
      Nonempty ((D.induce ({v}ᶜ : Set V)).Iso cycTournamentFinThree)))
    {x : V} (hx : x ≠ v) :
    ∃ f : (orientedPath k dirs).Copy D, f 0 = x := by
  classical
  have hrev_ndir : ¬ IsDirectedDirs k (flipDirs dirs) := by
    rw [isDirectedDirs_iff] at hndir ⊢
    rintro (ht | hf)
    · exact hndir (.inr fun i ↦ by simpa [flipDirs_apply] using ht i)
    · exact hndir (.inl fun i ↦ by simpa [flipDirs_apply] using hf i)
  have hrev_hex : (D.reverse.induce ({v}ᶜ : Set V)).IsGrunbaumException := by
    rw [← reverse_induce, isGrunbaumException_reverse_iff]; exact hex
  have hrev_not : ¬ (∃ hk3 : k = 3, (hk3 ▸ flipDirs dirs) = pPlusOneTwo ∧
      Nonempty ((D.reverse.induce ({v}ᶜ : Set V)).Iso cycTournamentFinThree)) := by
    rintro ⟨hk3, hdir, ⟨ψ⟩⟩
    obtain ⟨χ⟩ := iso_cycTournamentFinThree_reverse
    refine hnot ⟨hk3, ?_, ⟨?_⟩⟩
    · subst hk3
      have hflip := congrArg flipDirs hdir
      simpa using hflip
    · exact (RelIso.mk ψ.toEquiv fun {a b} ↦ by
        simpa [induce_adj, reverse_adj] using ψ.map_rel_iff (a := b) (b := a)).trans χ
  obtain ⟨g, hg0⟩ := simple_lemma_part_two ih (isTournament_reverse_iff.mpr hD) hn4 hle
    (by simpa [inDegree_reverse] using hv) hk hrev_ndir hrev_hex hrev_not hx
  let f : (orientedPath k dirs).Copy D :=
    orientedPathCast rfl (fun i ↦ by simp)
      ((Copy.ofLE (le_of_eq (reverse_reverse D))).comp (orientedPathFlip g))
  refine ⟨f, ?_⟩
  rw [show f 0 = g 0 from by
    simp only [f, orientedPathCast_zero, Copy.comp_apply, orientedPathFlip_apply]; rfl]
  exact hg0

/-- **Non-extremity remark following Lemma 2**: if `D.inDegree v = 0` and `orientedPath k dirs`
has an interior vertex `j` (`0 < j < k`) with `inDegree j = 0` (i.e., `dirs (j - 1) = false` and
`dirs j = true`), then `D` contains a spanning copy `f` of `orientedPath k dirs` with
`f 0 ≠ v` and `f (Fin.last k) ≠ v`. -/
theorem exists_copy_avoiding_source_ends {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hn4 : 4 ≤ Fintype.card V)
    (hle : Fintype.card V ≤ n) {v : V} (hv : D.inDegree v = 0) {k : ℕ}
    (hk : k + 1 = Fintype.card V) {dirs : Fin k → Bool} {j : ℕ} (hj0 : 0 < j) (hjk : j < k)
    (hprev : dirs ⟨j - 1, by omega⟩ = false) (hnext : dirs ⟨j, hjk⟩ = true) :
    ∃ f : (orientedPath k dirs).Copy D, f 0 ≠ v ∧ f (Fin.last k) ≠ v := by
  classical
  have hcard_c : Fintype.card ↑({v}ᶜ : Set V) = Fintype.card V - 1 := card_compl_singleton v
  obtain ⟨b, hnb⟩ := spliceDirs_not_both_isAntiDirected (by omega : 3 ≤ k) hj0 hjk
  let d' : Fin (k - 1) → Bool := fun i ↦
    if i.val + 1 < j then dirs ⟨i.val, by omega⟩
    else if i.val + 1 = j then b
    else dirs ⟨i.val + 1, by omega⟩
  obtain ⟨g⟩ := ih (D.induce ({v}ᶜ : Set V)) (by omega) (hD.induce _) (k - 1) d' (by omega)
    (fun h ↦ hnb h.2)
  obtain ⟨f, hf0, hfl⟩ := insert_interior_source hD hv (by omega : 3 ≤ k) hj0 hjk hprev hnext g
  exact ⟨f, hf0 ▸ (g 0).2, hfl ▸ (g (Fin.last (k - 1))).2⟩

end SimpleLemma

end Papers.arxiv_2011_14394
