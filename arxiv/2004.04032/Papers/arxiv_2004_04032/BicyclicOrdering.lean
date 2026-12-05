module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumaira Hafeez, Rashid Farooq, "On energy
   ordering of vertex-disjoint bicyclic sidigraphs", arXiv:2004.04032 (v1),
   https://arxiv.org/abs/2004.04032. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_04032.BicyclicStructure
public import Papers.arxiv_2004_04032.EvenCycleEnergies
public import Papers.arxiv_2004_04032.OddCycleEnergies
public import Papers.arxiv_2004_04032.MixedCycleTheorem

import PaperLib.Combinatorics.Digraph.Components
import PaperLib.Combinatorics.Digraph.Connectivity
import PaperLib.Combinatorics.Digraph.Unilateral

/-!
# Graph-Level Extremal Energy, Ordering Bridges, and Counterexamples for `\mathcal{D}_n^s`

Graph-level extremal energy bounds, complete ordering chains, strong-component core isomorphisms,
and Section 3 discrepancy counterexamples on `Sidigraph V` (`arXiv:2004.04032v1`, Sections 2–3),
proved under standard Lean axioms.

## Main declarations

* **Isomorphism and component reduction**: `Sidigraph.Iso.isBicyclic`,
  `Sidigraph.Iso.isVertexDisjointBicyclic`, `Sidigraph.Iso.isEvenBicyclic`,
  `Sidigraph.Iso.isOddBicyclic`, `Sidigraph.Iso.isMixedBicyclic`, `Sidigraph.sccSubgraph`,
  `Sidigraph.switch`, `IsVertexDisjointBicyclic.exists_disjointCycleUnion_core`.
* **Graph-level extremal theorems**: `even_bicyclic_extremal`, `odd_bicyclic_extremal`,
  `mixed_bicyclic_extremal`, `mixed_bicyclic_extremal_even`.
* **Graph-level complete ordering bridges**: `odd_complete_ordering_sidigraph`,
  `mixed_chain_sidigraph_pos`, `mixed_chain_sidigraph_neg`, `IsMixedPosSidigraphChain`,
  `IsMixedPosMod0SidigraphChain`, `IsMixedNegSidigraphChain`, `mixed_complete_ordering_sidigraph`.
* **Genuine `Sidigraph` counterexamples**: `l1_sidigraph_counterexample`,
  `l4_sidigraph_counterexample`, `l2_sidigraph_counterexample`, `l3_sidigraph_counterexample`,
  `lem13_sidigraph_counterexample`, `lem14_sidigraph_counterexample`,
  `mixed_vertex_sum_sidigraph_counterexample`, `mixed_pos_four_three_sidigraph_counterexample`,
  `mixed_two_two_not_mixed_counterexample`.

## Source correspondence

* `main.tex` (Sections 2–3, `arXiv:2004.04032v1`):
  - Section 2 strong-component reduction (`disjointCycleUnion` core):
    `IsVertexDisjointBicyclic.exists_disjointCycleUnion_core`.
  - Theorem 3.12 (`even_bicyclic_extremal`), Theorem 3.19 (`odd_bicyclic_extremal`),
    Theorem 3.20 (`odd_complete_ordering_sidigraph`), Theorem 3.27
    (`mixed_bicyclic_extremal`, `mixed_bicyclic_extremal_even`), and Theorem 3.28
    (`mixed_complete_ordering_sidigraph`).
  - Lemmas 3.2–3.5, 3.8–3.9, Corollaries 3.6, 3.11, Lemmas 3.21–3.23, and Theorem 3.28
    discrepancy witnesses: `*_sidigraph_counterexample` and
    `mixed_two_two_not_mixed_counterexample`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full discrepancy details verified here on genuine
`IsEvenBicyclic` / `IsMixedBicyclic` sidigraphs.
-/

public section

open Relation

namespace Papers.arxiv_2004_04032

section CoreAndIso

/-- Every finite vertex-disjoint bicyclic sidigraph has at least `4` vertices. -/
theorem IsVertexDisjointBicyclic.four_le_card {V : Type*} [Fintype V] {S : Sidigraph V}
    (hS : IsVertexDisjointBicyclic S) : 4 ≤ Fintype.card V := by
  obtain ⟨_, _, _, _, hp, hq, hpq, -⟩ := hS.exists_cycle_lengths_signs_energy_eq; omega
/-- Every finite even-cycle vertex-disjoint bicyclic sidigraph has at least `4` vertices. -/
theorem IsEvenBicyclic.four_le_card {V : Type*} [Fintype V] {S : Sidigraph V}
    (hS : IsEvenBicyclic S) : 4 ≤ Fintype.card V := hS.isVertexDisjointBicyclic.four_le_card
/-- Every finite odd-cycle vertex-disjoint bicyclic sidigraph has at least `6` vertices. -/
theorem IsOddBicyclic.six_le_card {V : Type*} [Fintype V] {S : Sidigraph V}
    (hS : IsOddBicyclic S) : 6 ≤ Fintype.card V := by
  obtain ⟨_, _, _, _, hp, hq, _, _, hpq, -⟩ := hS.exists_cycle_lengths_signs_energy_eq; omega
/-- Every finite mixed-parity vertex-disjoint bicyclic sidigraph has at least `5` vertices. -/
theorem IsMixedBicyclic.five_le_card {V : Type*} [Fintype V] {S : Sidigraph V}
    (hS : IsMixedBicyclic S) : 5 ≤ Fintype.card V := by
  obtain ⟨_, _, _, _, hp, hq, _, _, hpq, -⟩ := hS.exists_cycle_lengths_signs_energy_eq; omega

private lemma map_isDirectedCycle {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W} (e : V ≃ W)
    (hadj : ∀ u v, D₂.Adj (e u) (e v) ↔ D₁.Adj u v) {C : List V} (hC : D₁.IsDirectedCycle C) :
    D₂.IsDirectedCycle (C.map e) := by
  have hne : C.map e ≠ [] := List.ne_nil_of_length_pos (by simp [List.length_pos_iff.mpr hC.ne_nil])
  exact ⟨hne, hC.nodup.map e.injective,
    by rw [List.isChain_map]; exact hC.isChain.imp fun u v h ↦ (hadj u v).mpr h,
    by rw [List.getLast_map hne, List.head_map hne]; exact (hadj _ _).mpr hC.adj_getLast_head⟩
private lemma map_isRotated_iff {V W : Type*} (e : V ≃ W) {C₁ C₂ : List V} :
    (C₁.map e).IsRotated (C₂.map e) ↔ C₁.IsRotated C₂ :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨k, List.map_injective_iff.mpr e.injective (by rwa [List.map_rotate])⟩,
   fun ⟨k, hk⟩ ↦ ⟨k, by rw [← List.map_rotate, hk]⟩⟩

section IsoInvariance
variable {V W : Type*} {S₁ : Sidigraph V} {S₂ : Sidigraph W}

private lemma iso_connected (φ : S₁.Iso S₂) (hc : S₁.digraph.toSimpleGraphInclusive.Connected) :
    S₂.digraph.toSimpleGraphInclusive.Connected := by
  have hd : S₂.digraph = S₁.digraph.mapEquiv φ.toEquiv := by
    ext u v; exact (φ.symm.map_adj_iff' u v).symm.trans (Digraph.mapEquiv_adj _ _ u v).symm
  exact { preconnected := hd ▸ Digraph.preconnected_mapEquiv_iff.mpr hc.preconnected
          nonempty := hc.nonempty.map φ.toEquiv }
private lemma iso_exhaust_cycles (φ : S₁.Iso S₂) {C₁ C₂ : List V}
    (hexh : ∀ C : List V, S₁.digraph.IsDirectedCycle C → C ~r C₁ ∨ C ~r C₂) (C' : List W)
    (hC' : S₂.digraph.IsDirectedCycle C') : C' ~r C₁.map φ.toEquiv ∨ C' ~r C₂.map φ.toEquiv := by
  have hmap : (C'.map φ.toEquiv.symm).map φ.toEquiv = C' := by rw [List.map_map]; simp
  exact (hexh _ (map_isDirectedCycle φ.toEquiv.symm φ.symm.map_adj_iff' hC')).imp
    (fun hr ↦ hmap ▸ (map_isRotated_iff φ.toEquiv).mpr hr)
    (fun hr ↦ hmap ▸ (map_isRotated_iff φ.toEquiv).mpr hr)

/-- Sidigraph isomorphism preserves `IsBicyclic`. -/
theorem Sidigraph.Iso.isBicyclic (φ : S₁.Iso S₂) (h : IsBicyclic S₁) : IsBicyclic S₂ := by
  rcases h with ⟨hl, hc, C₁, C₂, hC₁, hC₂, hnr, hexh⟩
  exact ⟨fun w hw ↦ hl (φ.toEquiv.symm w) ((φ.symm.map_adj_iff' w w).mpr hw), iso_connected φ hc,
    C₁.map φ.toEquiv, C₂.map φ.toEquiv, map_isDirectedCycle φ.toEquiv φ.map_adj_iff' hC₁,
    map_isDirectedCycle φ.toEquiv φ.map_adj_iff' hC₂,
    fun hr ↦ hnr ((map_isRotated_iff φ.toEquiv).mp hr), iso_exhaust_cycles φ hexh⟩
/-- Equivalence of `IsBicyclic` across a sidigraph isomorphism. -/
theorem Sidigraph.Iso.isBicyclic_iff (φ : S₁.Iso S₂) : IsBicyclic S₁ ↔ IsBicyclic S₂ :=
  ⟨φ.isBicyclic, φ.symm.isBicyclic⟩
/-- Sidigraph isomorphism preserves `IsVertexDisjointBicyclic`. -/
theorem Sidigraph.Iso.isVertexDisjointBicyclic (φ : S₁.Iso S₂)
    (h : IsVertexDisjointBicyclic S₁) : IsVertexDisjointBicyclic S₂ := by
  rcases h with ⟨hl, hc, C₁, C₂, hC₁, hC₂, hdisj, hexh⟩
  refine ⟨fun w hw ↦ hl (φ.toEquiv.symm w) ((φ.symm.map_adj_iff' w w).mpr hw), iso_connected φ hc,
    C₁.map φ.toEquiv, C₂.map φ.toEquiv, map_isDirectedCycle φ.toEquiv φ.map_adj_iff' hC₁,
    map_isDirectedCycle φ.toEquiv φ.map_adj_iff' hC₂, fun w ⟨hw1, hw2⟩ ↦ ?_,
    iso_exhaust_cycles φ hexh⟩
  obtain ⟨x₁, hx₁, rfl⟩ := List.mem_map.mp hw1; obtain ⟨x₂, hx₂, heq⟩ := List.mem_map.mp hw2
  exact hdisj x₁ ⟨hx₁, φ.toEquiv.injective heq ▸ hx₂⟩
/-- Equivalence of `IsVertexDisjointBicyclic` across a sidigraph isomorphism. -/
theorem Sidigraph.Iso.isVertexDisjointBicyclic_iff (φ : S₁.Iso S₂) :
    IsVertexDisjointBicyclic S₁ ↔ IsVertexDisjointBicyclic S₂ :=
  ⟨φ.isVertexDisjointBicyclic, φ.symm.isVertexDisjointBicyclic⟩
/-- Sidigraph isomorphism preserves `IsEvenBicyclic`. -/
theorem Sidigraph.Iso.isEvenBicyclic (φ : S₁.Iso S₂) (h : IsEvenBicyclic S₁) : IsEvenBicyclic S₂ :=
  ⟨φ.isVertexDisjointBicyclic h.1, fun _ hC ↦ by
    simpa using h.2 _ (map_isDirectedCycle φ.toEquiv.symm φ.symm.map_adj_iff' hC)⟩
/-- Equivalence of `IsEvenBicyclic` across a sidigraph isomorphism. -/
theorem Sidigraph.Iso.isEvenBicyclic_iff (φ : S₁.Iso S₂) : IsEvenBicyclic S₁ ↔ IsEvenBicyclic S₂ :=
  ⟨φ.isEvenBicyclic, φ.symm.isEvenBicyclic⟩
/-- Sidigraph isomorphism preserves `IsOddBicyclic`. -/
theorem Sidigraph.Iso.isOddBicyclic (φ : S₁.Iso S₂) (h : IsOddBicyclic S₁) : IsOddBicyclic S₂ :=
  ⟨φ.isVertexDisjointBicyclic h.1, fun _ hC ↦ by
    simpa using h.2 _ (map_isDirectedCycle φ.toEquiv.symm φ.symm.map_adj_iff' hC)⟩
/-- Equivalence of `IsOddBicyclic` across a sidigraph isomorphism. -/
theorem Sidigraph.Iso.isOddBicyclic_iff (φ : S₁.Iso S₂) : IsOddBicyclic S₁ ↔ IsOddBicyclic S₂ :=
  ⟨φ.isOddBicyclic, φ.symm.isOddBicyclic⟩
/-- Sidigraph isomorphism preserves `IsMixedBicyclic`. -/
theorem Sidigraph.Iso.isMixedBicyclic (φ : S₁.Iso S₂) (h : IsMixedBicyclic S₁) :
    IsMixedBicyclic S₂ := by
  rcases h with ⟨hd, ⟨Ce, hCe, he⟩, ⟨Co, hCo, ho⟩⟩
  exact ⟨φ.isVertexDisjointBicyclic hd,
    ⟨Ce.map φ.toEquiv, map_isDirectedCycle φ.toEquiv φ.map_adj_iff' hCe, by simpa using he⟩,
    ⟨Co.map φ.toEquiv, map_isDirectedCycle φ.toEquiv φ.map_adj_iff' hCo, by simpa using ho⟩⟩
/-- Equivalence of `IsMixedBicyclic` across a sidigraph isomorphism. -/
theorem Sidigraph.Iso.isMixedBicyclic_iff (φ : S₁.Iso S₂) :
    IsMixedBicyclic S₁ ↔ IsMixedBicyclic S₂ := ⟨φ.isMixedBicyclic, φ.symm.isMixedBicyclic⟩
end IsoInvariance

/-- The strong-component sub-sidigraph of `S`, retaining only intra-component arcs of `S`. -/
def Sidigraph.sccSubgraph {V : Type*} (S : Sidigraph V) : Sidigraph V :=
  ⟨⟨fun u v ↦ S.digraph.Adj u v ∧ S.toSCC u = S.toSCC v⟩, S.sign⟩
/-- Definitional unfolding of `Sidigraph.sccSubgraph`. -/
lemma Sidigraph.sccSubgraph_def {V : Type*} (S : Sidigraph V) :
    S.sccSubgraph = ⟨⟨fun u v ↦ S.digraph.Adj u v ∧ S.toSCC u = S.toSCC v⟩, S.sign⟩ := by rfl
/-- Adjacency characterization for `S.sccSubgraph`. -/
@[simp] theorem Sidigraph.sccSubgraph_adj {V : Type*} (S : Sidigraph V) (u v : V) :
    S.sccSubgraph.digraph.Adj u v ↔ S.digraph.Adj u v ∧ S.toSCC u = S.toSCC v := by rfl
/-- Arc signs of `S.sccSubgraph` coincide with those of `S`. -/
@[simp] theorem Sidigraph.sccSubgraph_sign {V : Type*} (S : Sidigraph V) (u v : V) :
    S.sccSubgraph.sign u v = S.sign u v := by rfl
/-- Diagonal vertex sign-switching `S.switch d` of a sidigraph `S` by `d : V → ℤˣ`. -/
def Sidigraph.switch {V : Type*} (S : Sidigraph V) (d : V → ℤˣ) : Sidigraph V :=
  ⟨S.digraph, fun u v ↦ d u * S.sign u v * d v⟩
/-- Definitional unfolding of `Sidigraph.switch`. -/
lemma Sidigraph.switch_def {V : Type*} (S : Sidigraph V) (d : V → ℤˣ) :
    S.switch d = ⟨S.digraph, fun u v ↦ d u * S.sign u v * d v⟩ := by rfl
/-- Sign-switching preserves the underlying digraph of `S`. -/
@[simp] theorem Sidigraph.switch_digraph {V : Type*} (S : Sidigraph V) (d : V → ℤˣ) :
    (S.switch d).digraph = S.digraph := by rfl
/-- Arc sign evaluation for `S.switch d`. -/
@[simp] theorem Sidigraph.switch_sign {V : Type*} (S : Sidigraph V) (d : V → ℤˣ) (u v : V) :
    (S.switch d).sign u v = d u * S.sign u v * d v := by rfl

private lemma cycle_chordless {V : Type*} {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C) (honly : ∀ C', D.IsDirectedCycle C' → (∀ x ∈ C', x ∈ C) → C' ~r C)
    {i j : Fin C.length} (hadj : D.Adj C[i.val] C[j.val]) : (i.val + 1) % C.length = j.val := by
  have h2 := hC.two_le_length_of_isLoopless hloop
  let R := C.rotate j.val; have hR : D.IsDirectedCycle R := hC.rotate j.val
  obtain ⟨R₁, R₂, hReq⟩ := List.append_of_mem
    (List.mem_rotate.mpr (List.getElem_mem i.isLt) : C[i.val] ∈ R)
  let P := R₁ ++ [C[i.val]]
  have hRsplit : R = P ++ R₂ := by dsimp only [R, P]; rw [hReq]; simp
  have hPne : P ≠ [] := List.append_ne_nil_of_right_ne_nil R₁ (List.cons_ne_nil _ [])
  have hPhead : P.head hPne = C[j.val] := by
    have h1 : (P ++ R₂).head? = P.head? := List.head?_append_of_ne_nil P hPne
    rw [← hRsplit, List.head?_rotate j.isLt, List.getElem?_eq_getElem j.isLt,
      List.head?_eq_some_head hPne] at h1; exact (Option.some.inj h1).symm
  have hP : D.IsDirectedCycle P :=
    ⟨hPne, hR.nodup.sublist (hRsplit ▸ List.prefix_append P R₂).sublist,
      (List.isChain_append.mp (hRsplit ▸ hR.isChain)).1,
      by rw [show P.getLast hPne = C[i.val] by simp [P], hPhead]; exact hadj⟩
  have hRlen : R.length = C.length := List.length_rotate C j.val
  have hlen := (honly P hP fun x hx ↦
    List.mem_rotate.mp (hRsplit ▸ List.mem_append_left R₂ hx)).perm.length_eq.trans hRlen.symm
  have hR2 : R₂ = [] := List.eq_nil_of_length_eq_zero
    (by have := congrArg List.length hRsplit; rw [List.length_append] at this; omega)
  have hRlast : R.getLast hR.ne_nil = C[i.val] := by
    have hRP : R = P := by rw [hRsplit, hR2, List.append_nil]
    simpa [hRP] using (by simp [P] : P.getLast hPne = C[i.val])
  have hidx : R.length - 1 < (C.rotate j.val).length := by rw [hRlen]; omega
  have hget : R.getLast hR.ne_nil =
      C[(C.length - 1 + j.val) % C.length]'(Nat.mod_lt _ (by omega)) :=
    (List.getLast_eq_getElem _).trans
      ((List.getElem_rotate C j.val _ hidx).trans (by congr 1; rw [hRlen]))
  have hi_eq := hC.nodup.getElem_inj_iff.mp (hget.symm.trans hRlast)
  rw [← hi_eq, Nat.mod_add_mod, show C.length - 1 + j.val + 1 = C.length + j.val by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]

private lemma scc_mem_cycle_of_exhaust {V : Type*} {D : Digraph V} {C₁ C₂ : List V}
    (hC₁ : D.IsDirectedCycle C₁) (hdisj : ∀ x, ¬ (x ∈ C₁ ∧ x ∈ C₂))
    (hexh : ∀ C : List V, D.IsDirectedCycle C → C ~r C₁ ∨ C ~r C₂)
    {u w : V} (hu : u ∈ C₁) (heq : D.toSCC u = D.toSCC w) : w ∈ C₁ := by
  by_contra hw_not; classical
  have ⟨huw, hwu⟩ := Digraph.toSCC_eq_iff.mp heq
  have hleave : ∀ {z : V}, ReflTransGen D.Adj z w → z ∈ C₁ →
      ∃ a ∈ C₁, ∃ x₁ ∉ C₁, D.Adj a x₁ ∧ ReflTransGen D.Adj x₁ w := fun hzw ↦
    ReflTransGen.head_induction_on hzw (fun hz ↦ absurd hz hw_not) fun {z' y} hzy hyw ih hz' ↦
      if hy : y ∈ C₁ then ih hy else ⟨z', hz', y, hy, hzy, hyw⟩
  obtain ⟨a, ha, x₁, hx₁, hax₁, hx₁w⟩ := hleave huw hu
  have henter : ∀ {z : V}, ReflTransGen D.Adj z u → (hz : z ∉ C₁) → ∃ (y : V) (hy : y ∉ C₁) (b : V),
      b ∈ C₁ ∧ ReflTransGen (D.induce {v | v ∉ C₁}).Adj ⟨z, hz⟩ ⟨y, hy⟩ ∧ D.Adj y b := fun hzu ↦
    ReflTransGen.head_induction_on hzu (fun hz ↦ absurd hu hz) fun {c d} hcd _ ih hc ↦
      if hd : d ∈ C₁ then ⟨c, hc, d, hd, .refl, hcd⟩
      else let ⟨y, hy, b, hb, hcy, hyb⟩ := ih hd
        ⟨y, hy, b, hb, ReflTransGen.head (Digraph.induce_adj.mpr hcd) hcy, hyb⟩
  obtain ⟨y, hy, b, hb, hx₁y, hyb⟩ := henter (hx₁w.trans hwu) hx₁
  obtain ⟨Q₀, hQ₀⟩ := Digraph.reflTransGen_iff_exists_isDirectedPathFromTo.mp hx₁y
  let Q := Q₀.map Subtype.val; have hQp : D.IsDirectedPath Q := hQ₀.isDirectedPath.map_subtypeVal
  have hQ_head : Q.head? = some x₁ := by rw [List.head?_map, hQ₀.head?_eq]; rfl
  obtain ⟨P, hP, hP_mem⟩ := isDirectedCycle_exists_path_mem hC₁ hb ha
  let C' := P ++ Q
  have hC'ne : C' ≠ [] := List.append_ne_nil_of_left_ne_nil hP.isDirectedPath.ne_nil Q
  have hC'nd : C'.Nodup := List.nodup_append.mpr ⟨hP.isDirectedPath.nodup, hQp.nodup,
    fun z hzP _ hzQ h ↦ by
      obtain ⟨⟨v, hz'⟩, _, hq⟩ := List.mem_map.mp hzQ
      change v = _ at hq; rw [hq, ← h] at hz'; exact hz' (hP_mem z hzP)⟩
  have hC'ch : C'.IsChain D.Adj := List.isChain_append.mpr ⟨hP.isDirectedPath.isChain, hQp.isChain,
    fun z₁ hz₁ z₂ hz₂ ↦ (show a = z₁ by simpa [hP.getLast?_eq] using hz₁) ▸
      (show x₁ = z₂ by simpa [hQ_head] using hz₂) ▸ hax₁⟩
  have hC'cl : D.Adj (C'.getLast hC'ne) (C'.head hC'ne) := by
    have hl : Q.getLast? = some y := by rw [List.getLast?_map, hQ₀.getLast?_eq]; rfl
    rw [List.getLast?_eq_some_getLast hQp.ne_nil] at hl
    have hh := hP.head?_eq; rw [List.head?_eq_some_head hP.isDirectedPath.ne_nil] at hh
    rw [List.getLast_append_of_ne_nil _ hQp.ne_nil, Option.some.inj hl,
      List.head_append_of_ne_nil hP.isDirectedPath.ne_nil, Option.some.inj hh]; exact hyb
  exact (hexh C' ⟨hC'ne, hC'nd, hC'ch, hC'cl⟩).elim
    (fun hr ↦ hx₁ (hr.mem_iff.mp (List.mem_append_right P (List.mem_of_head? hQ_head))))
    (fun hr ↦ hdisj a ⟨ha,
      hr.mem_iff.mp (List.mem_append_left Q (List.mem_of_getLast? hP.getLast?_eq))⟩)

private def cycleGauge {V : Type*} (S : Sidigraph V) (C : List V) (k : Fin C.length) : ℤˣ :=
  ∏ x ∈ Finset.univ.filter (fun x : Fin C.length ↦ x.val < k.val),
    S.sign C[x.val] (C[(x.val + 1) % C.length]'(Nat.mod_lt _ x.pos))
private lemma cycle_scc_step {V : Type*} {S : Sidigraph V} (hloop : S.digraph.IsLoopless)
    {C : List V} (hC : S.digraph.IsDirectedCycle C)
    (honly : ∀ C' : List V, S.digraph.IsDirectedCycle C' → (∀ x ∈ C', x ∈ C) → C' ~r C)
    (i j : Fin C.length) :
    ((cycleDigraph C.length).Adj i j ↔ S.sccSubgraph.digraph.Adj C[i.val] C[j.val]) ∧
    ((cycleDigraph C.length).Adj i j →
      (if i.val + 1 = C.length ∧ j.val = 0 then directedCycleSign S C else 1) =
        cycleGauge S C i * S.sign C[i.val] C[j.val] * cycleGauge S C j) := by
  refine ⟨⟨fun h ↦ ⟨by
        rw [show j = ⟨(i.val + 1) % C.length, Nat.mod_lt _ i.pos⟩ from Fin.ext h.symm]
        exact isDirectedCycle_adj_getElem hC i,
      Digraph.toSCC_eq_iff.mpr ⟨isDirectedCycle_reflTransGen_mem hC (List.getElem_mem _)
        (List.getElem_mem _), isDirectedCycle_reflTransGen_mem hC (List.getElem_mem _)
        (List.getElem_mem _)⟩⟩, fun ⟨hadj, _⟩ ↦ cycle_chordless hloop hC honly hadj⟩, fun hmod ↦ ?_⟩
  let s (x : Fin C.length) : ℤˣ := S.sign C[x.val] (C[(x.val + 1) % C.length]'(Nat.mod_lt _ x.pos))
  change (if i.val + 1 = C.length ∧ j.val = 0 then ∏ x, s x else 1) =
    cycleGauge S C i * S.sign C[i.val] C[j.val] * cycleGauge S C j
  rw [show C[j.val] = C[(i.val + 1) % C.length]'(Nat.mod_lt _ i.pos) by congr 1; exact hmod.symm]
  change _ = cycleGauge S C i * s i * cycleGauge S C j
  by_cases hlast : i.val + 1 = C.length
  · have hj0 : j.val = 0 := by rw [← (hmod : (i.val + 1) % C.length = j.val), hlast, Nat.mod_self]
    have hgj : cycleGauge S C j = 1 := by
      rw [cycleGauge, show Finset.univ.filter (fun x : Fin C.length ↦ x.val < j.val) = ∅ by
        ext x; simp [hj0], Finset.prod_empty]
    have hflt : Finset.univ.filter (fun x : Fin C.length ↦ x.val < i.val) =
        Finset.univ.erase i := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        Fin.ext_iff, and_true]
      exact ⟨ne_of_lt, fun h ↦ by have := x.isLt; omega⟩
    rw [hgj, mul_one]; simp only [hlast, hj0, and_self, ↓reduceIte, cycleGauge, hflt]
    exact (Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i)).symm.trans (mul_comm _ _)
  · have hj_val : j.val = i.val + 1 := by
      have := i.isLt; rw [← (hmod : (i.val + 1) % C.length = j.val), Nat.mod_eq_of_lt (by omega)]
    have hflt : Finset.univ.filter (fun x : Fin C.length ↦ x.val < j.val) =
        insert i (Finset.univ.filter (fun x : Fin C.length ↦ x.val < i.val)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, hj_val]; omega
    have hgj : cycleGauge S C j = s i * cycleGauge S C i := by
      dsimp only [cycleGauge]; rw [hflt]; exact Finset.prod_insert (by simp)
    have hsq (u : ℤˣ) : u * u = 1 := by rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
    simp only [hlast, false_and, ↓reduceIte, hgj]
    rw [mul_assoc (cycleGauge S C i) (s i), ← mul_assoc (s i) (s i), hsq, one_mul, hsq]

/-- Strong-component `disjointCycleUnion` core correspondence for `IsVertexDisjointBicyclic S`. -/
theorem IsVertexDisjointBicyclic.exists_disjointCycleUnion_core {V : Type*} [Fintype V]
    {S : Sidigraph V} (hS : IsVertexDisjointBicyclic S) :
    ∃ (p q : ℕ) (σ₁ σ₂ : ℤˣ) (U : Set V), 2 ≤ p ∧ 2 ≤ q ∧ p + q ≤ Fintype.card V ∧
      (∀ v ∉ U, ∀ w, ¬ S.sccSubgraph.digraph.Adj v w ∧ ¬ S.sccSubgraph.digraph.Adj w v) ∧
      (∃ d : U → ℤˣ, Nonempty (((S.sccSubgraph.induce U).switch d).Iso
        (disjointCycleUnion p σ₁ q σ₂))) ∧
      S.energy = (disjointCycleUnion p σ₁ q σ₂).energy ∧
      (disjointCycleUnion p σ₁ q σ₂).energy =
        (disjointBicyclic (Fintype.card V) p σ₁ q σ₂).energy := by
  rcases hS with ⟨hloop, _, C₁, C₂, hC₁, hC₂, hdisj, hexh⟩
  obtain ⟨hp, hq, hpq, heS⟩ := energy_eq_add_of_two_disjoint_cycles hloop hC₁ hC₂ hdisj hexh
  let p := C₁.length; let q := C₂.length; let U : Set V := {x | x ∈ C₁ ∨ x ∈ C₂}
  let σ₁ := directedCycleSign S C₁; let σ₂ := directedCycleSign S C₂
  have hiso_out : ∀ v ∉ U, ∀ w,
      ¬ S.sccSubgraph.digraph.Adj v w ∧ ¬ S.sccSubgraph.digraph.Adj w v := by
    have hsub : ∀ {x y : V}, x ∉ U → S.digraph.toSCC x = S.digraph.toSCC y → x = y := by
      intro x y hx hxy; by_contra hne; have ⟨hxy', hyx⟩ := Digraph.toSCC_eq_iff.mp hxy
      obtain ⟨z, hxz, hzx⟩ := TransGen.head'_iff.mp
        (((reflTransGen_iff_eq_or_transGen.mp hxy').resolve_left (Ne.symm hne)).trans
          ((reflTransGen_iff_eq_or_transGen.mp hyx).resolve_left hne))
      obtain ⟨P, hP⟩ := Digraph.reflTransGen_iff_exists_isDirectedPathFromTo.mp hzx
      have hh := hP.head?_eq; rw [List.head?_eq_some_head hP.isDirectedPath.ne_nil] at hh
      have hl := hP.getLast?_eq; rw [List.getLast?_eq_some_getLast hP.isDirectedPath.ne_nil] at hl
      have hPcyc : S.digraph.IsDirectedCycle P :=
        ⟨hP.isDirectedPath.ne_nil, hP.isDirectedPath.nodup, hP.isDirectedPath.isChain,
          by rw [Option.some.inj hl, Option.some.inj hh]; exact hxz⟩
      exact (hexh P hPcyc).elim
        (fun hr ↦ hx (.inl (hr.mem_iff.mp (List.mem_of_getLast? hP.getLast?_eq))))
        (fun hr ↦ hx (.inr (hr.mem_iff.mp (List.mem_of_getLast? hP.getLast?_eq))))
    exact fun v hv w ↦ ⟨fun ⟨hadj, hscc⟩ ↦ hloop v (hsub hv hscc ▸ hadj),
      fun ⟨hadj, hscc⟩ ↦ hloop v (hsub hv hscc.symm ▸ hadj)⟩
  let f : Fin p ⊕ Fin q → U := Sum.elim (fun i ↦ ⟨C₁[i.val], .inl (List.getElem_mem i.isLt)⟩)
    (fun j ↦ ⟨C₂[j.val], .inr (List.getElem_mem j.isLt)⟩)
  have hf_bij : Function.Bijective f := ⟨fun a b heq ↦ by
    rcases a with i₁ | j₁ <;> rcases b with i₂ | j₂
    · exact congrArg Sum.inl (Fin.ext (hC₁.nodup.getElem_inj_iff.mp (congrArg Subtype.val heq)))
    · have hv : C₁[i₁.val] = C₂[j₂.val] := congrArg Subtype.val heq
      exact absurd ⟨List.getElem_mem i₁.isLt, by rw [hv]; exact List.getElem_mem j₂.isLt⟩
        (hdisj _)
    · have hv : C₂[j₁.val] = C₁[i₂.val] := congrArg Subtype.val heq
      exact absurd ⟨List.getElem_mem i₂.isLt, by rw [← hv]; exact List.getElem_mem j₁.isLt⟩
        (hdisj _)
    · exact congrArg Sum.inr (Fin.ext (hC₂.nodup.getElem_inj_iff.mp (congrArg Subtype.val heq))),
    fun ⟨x, hx⟩ ↦ hx.elim
      (fun h1 ↦ let ⟨i, hi, heq⟩ := List.getElem_of_mem h1; ⟨.inl ⟨i, hi⟩, Subtype.ext heq⟩)
      (fun h2 ↦ let ⟨j, hj, heq⟩ := List.getElem_of_mem h2; ⟨.inr ⟨j, hj⟩, Subtype.ext heq⟩)⟩
  let e : U ≃ Fin p ⊕ Fin q := (Equiv.ofBijective f hf_bij).symm
  let d : U → ℤˣ := fun u ↦ Sum.elim (cycleGauge S C₁) (cycleGauge S C₂) (e u)
  have honly₁ : ∀ C', S.digraph.IsDirectedCycle C' → (∀ x ∈ C', x ∈ C₁) → C' ~r C₁ :=
    fun C' hC' hs ↦ (hexh C' hC').resolve_right fun hr ↦
      let ⟨x, hx⟩ := List.exists_mem_of_ne_nil C' hC'.ne_nil; hdisj x ⟨hs x hx, hr.mem_iff.mp hx⟩
  have honly₂ : ∀ C', S.digraph.IsDirectedCycle C' → (∀ x ∈ C', x ∈ C₂) → C' ~r C₂ :=
    fun C' hC' hs ↦ (hexh C' hC').symm.resolve_right fun hr ↦
      let ⟨x, hx⟩ := List.exists_mem_of_ne_nil C' hC'.ne_nil; hdisj x ⟨hr.mem_iff.mp hx, hs x hx⟩
  have he_inl (k : Fin p) : (e.symm (.inl k)).1 = C₁[k.val] := rfl
  have he_inr (k : Fin q) : (e.symm (.inr k)).1 = C₂[k.val] := rfl
  have hadj_iff : ∀ u v : U, (disjointCycleUnion p σ₁ q σ₂).digraph.Adj (e u) (e v) ↔
      ((S.sccSubgraph.induce U).switch d).digraph.Adj u v := fun u v ↦ by
    obtain ⟨s, rfl⟩ := e.symm.surjective u; obtain ⟨t, rfl⟩ := e.symm.surjective v
    simp only [Equiv.apply_symm_apply, Sidigraph.switch_digraph, Sidigraph.induce_adj]
    rcases s with i | i <;> rcases t with j | j
    · rw [disjointCycleUnion_adj_inl_inl, he_inl, he_inl]
      exact (cycle_scc_step hloop hC₁ honly₁ i j).1
    · rw [he_inl, he_inr, Sidigraph.sccSubgraph_adj]
      refine ⟨fun h ↦ False.elim (disjointCycleUnion_adj_inl_inr p σ₁ q σ₂ i j h),
        fun ⟨_, hscc⟩ ↦ hdisj C₂[j.val] ⟨scc_mem_cycle_of_exhaust hC₁ hdisj hexh
          (List.getElem_mem i.isLt) hscc, List.getElem_mem j.isLt⟩⟩
    · rw [he_inr, he_inl, Sidigraph.sccSubgraph_adj]
      refine ⟨fun h ↦ False.elim (disjointCycleUnion_adj_inr_inl p σ₁ q σ₂ i j h),
        fun ⟨_, hscc⟩ ↦ hdisj C₁[j.val] ⟨List.getElem_mem j.isLt,
          scc_mem_cycle_of_exhaust hC₂ (fun x ⟨h2, h1⟩ ↦ hdisj x ⟨h1, h2⟩)
            (fun C hC ↦ (hexh C hC).symm) (List.getElem_mem i.isLt) hscc⟩⟩
    · rw [disjointCycleUnion_adj_inr_inr, he_inr, he_inr]
      exact (cycle_scc_step hloop hC₂ honly₂ i j).1
  have hsign_eq : ∀ u v : U, ((S.sccSubgraph.induce U).switch d).digraph.Adj u v →
      (disjointCycleUnion p σ₁ q σ₂).sign (e u) (e v) =
        ((S.sccSubgraph.induce U).switch d).sign u v := fun u v huv ↦ by
    have hadj' := (hadj_iff u v).mpr huv
    obtain ⟨s, rfl⟩ := e.symm.surjective u; obtain ⟨t, rfl⟩ := e.symm.surjective v
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hadj'
    simp only [Equiv.apply_symm_apply, Sidigraph.switch_sign, Sidigraph.induce_def,
      Sidigraph.sccSubgraph_sign, d]
    rcases s with i | i <;> rcases t with j | j
    · rw [disjointCycleUnion_sign_inl_inl, he_inl, he_inl]
      simpa using (cycle_scc_step hloop hC₁ honly₁ i j).2 (by simpa using hadj')
    · exact False.elim (disjointCycleUnion_adj_inl_inr p σ₁ q σ₂ i j hadj')
    · exact False.elim (disjointCycleUnion_adj_inr_inl p σ₁ q σ₂ i j hadj')
    · rw [disjointCycleUnion_sign_inr_inr, he_inr, he_inr]
      simpa using (cycle_scc_step hloop hC₂ honly₂ i j).2 (by simpa using hadj')
  have heU := energy_disjointCycleUnion hp hq σ₁ σ₂
  exact ⟨p, q, σ₁, σ₂, U, hp, hq, hpq, hiso_out, ⟨d, ⟨⟨e, hadj_iff, hsign_eq⟩⟩⟩,
    heS.trans heU.symm, heU.trans (energy_disjointBicyclic hp hq hpq σ₁ σ₂).symm⟩

end CoreAndIso

section ExtremalTheorems

/-- Extremal energy of even-cycle vertex-disjoint bicyclic sidigraphs (`4 ≤ n`). -/
theorem even_bicyclic_extremal {V : Type*} [Fintype V] {S : Sidigraph V} {n : ℕ}
    (hS : IsEvenBicyclic S) (hn : Fintype.card V = n) :
    4 ≤ n ∧ ((disjointBicyclic n 2 (-1) 2 (-1)).energy = 0 ∧
      (disjointBicyclic n 2 (-1) 2 (-1)).energy ≤ S.energy ∧
      IsEvenBicyclic (disjointBicyclic n 2 (-1) 2 (-1)) ∧
      (Nonempty (S.Iso (disjointBicyclic n 2 (-1) 2 (-1))) → S.energy = 0) ∧
      (S.energy = 0 ↔ ∀ C : List V, S.digraph.IsDirectedCycle C →
        C.length = 2 ∧ directedCycleSign S C = -1)) ∧
    (n % 4 = 0 → S.energy ≤ (disjointBicyclic n 2 1 (n - 2) 1).energy ∧
      IsEvenBicyclic (disjointBicyclic n 2 1 (n - 2) 1) ∧
      (Nonempty (S.Iso (disjointBicyclic n 2 1 (n - 2) 1)) →
        S.energy = (disjointBicyclic n 2 1 (n - 2) 1).energy)) ∧
    (n % 4 = 2 → S.energy ≤ (disjointBicyclic n 2 1 (n - 2) (-1)).energy ∧
      IsEvenBicyclic (disjointBicyclic n 2 1 (n - 2) (-1)) ∧
      (Nonempty (S.Iso (disjointBicyclic n 2 1 (n - 2) (-1))) →
        S.energy = (disjointBicyclic n 2 1 (n - 2) (-1)).energy)) ∧
    (n % 4 = 1 → S.energy ≤ (disjointBicyclic n 2 1 (n - 3) 1).energy ∧
      IsEvenBicyclic (disjointBicyclic n 2 1 (n - 3) 1) ∧
      (Nonempty (S.Iso (disjointBicyclic n 2 1 (n - 3) 1)) →
        S.energy = (disjointBicyclic n 2 1 (n - 3) 1).energy)) ∧
    (n % 4 = 3 → S.energy ≤ (disjointBicyclic n 2 1 (n - 3) (-1)).energy ∧
      IsEvenBicyclic (disjointBicyclic n 2 1 (n - 3) (-1)) ∧
      (Nonempty (S.Iso (disjointBicyclic n 2 1 (n - 3) (-1))) →
        S.energy = (disjointBicyclic n 2 1 (n - 3) (-1)).energy)) := by
  have hn4 : 4 ≤ n := hn ▸ hS.four_le_card
  obtain ⟨hl, _, C₁, C₂, hC₁, hC₂, he₁, he₂, hdisj, hexh⟩ := isEvenBicyclic_iff_exists.mp hS
  obtain ⟨hp2, hq2, hpq_card, heS⟩ := energy_eq_add_of_two_disjoint_cycles hl hC₁ hC₂ hdisj hexh
  have hext := even_extremal_le hn4 (Nat.even_iff.mp he₁) (Nat.even_iff.mp he₂) hp2 hq2
    (hn ▸ hpq_card) (directedCycleSign S C₁) (directedCycleSign S C₂)
  have he_min : (disjointBicyclic n 2 (-1) 2 (-1)).energy = 0 := by
    rw [energy_disjointBicyclic (n := n) (p := 2) (q := 2) (by decide) (by decide) (by omega)]; simp
  have hzero_single : ∀ {r : ℕ} {σ : ℤˣ}, 2 ≤ r → Even r → (cycleEnergy r σ = 0 ↔ r = 2 ∧ σ = -1) :=
    fun {r σ} hr2 hre ↦ ⟨fun hz ↦ by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · linarith [posCycleEnergy_even_ge_two hr2 hre, show posCycleEnergy r = 0 from hz]
      refine ⟨?_, rfl⟩; by_contra hne; obtain ⟨k, rfl⟩ := hre
      linarith [negCycleEnergy_even_pos (by omega : 4 ≤ k + k) ⟨k, rfl⟩,
        show negCycleEnergy (k + k) = 0 from hz], fun ⟨hr, hσ⟩ ↦ by subst hr hσ; simp⟩
  have hbr (q : ℕ) (σ : ℤˣ) (hq : 2 ≤ q ∧ q % 2 = 0 ∧ 2 + q ≤ n)
      (hb : cycleEnergy C₁.length (directedCycleSign S C₁) +
        cycleEnergy C₂.length (directedCycleSign S C₂) ≤ cycleEnergy 2 1 + cycleEnergy q σ) :
      S.energy ≤ (disjointBicyclic n 2 1 q σ).energy ∧ IsEvenBicyclic (disjointBicyclic n 2 1 q σ) ∧
        (Nonempty (S.Iso (disjointBicyclic n 2 1 q σ)) →
          S.energy = (disjointBicyclic n 2 1 q σ).energy) :=
    ⟨by rwa [energy_disjointBicyclic (by decide) hq.1 hq.2.2, heS],
      isEvenBicyclic_disjointBicyclic (by decide) hq.1 hq.2.2 (by decide)
        (Nat.even_iff.mpr hq.2.1) 1 σ, fun ⟨φ⟩ ↦ φ.energy_eq⟩
  refine ⟨hn4, ⟨he_min, he_min ▸ S.energy_nonneg,
      isEvenBicyclic_disjointBicyclic (n := n) (p := 2) (q := 2) (by decide) (by decide) (by omega)
        (by decide) (by decide) (-1) (-1), fun ⟨φ⟩ ↦ φ.energy_eq.trans he_min,
      ⟨fun hz C hC ↦ ?_, fun hall ↦ by
        rw [heS, (hall C₁ hC₁).1, (hall C₁ hC₁).2, (hall C₂ hC₂).1, (hall C₂ hC₂).2]; simp⟩⟩,
    fun hm0 ↦ hbr _ _ (by omega) (hext.2.1 hm0), fun hm2 ↦ hbr _ _ (by omega) (hext.2.2.1 hm2),
    fun hm1 ↦ hbr _ _ (by omega) (hext.2.2.2.1 hm1),
    fun hm3 ↦ hbr _ _ (by omega) (hext.2.2.2.2 hm3)⟩
  rw [heS] at hz
  have h10 : cycleEnergy C₁.length (directedCycleSign S C₁) = 0 := by
    linarith [cycleEnergy_nonneg hp2 (directedCycleSign S C₁),
      cycleEnergy_nonneg hq2 (directedCycleSign S C₂)]
  have ⟨hl1, hs1⟩ := (hzero_single hp2 he₁).mp h10
  have ⟨hl2, hs2⟩ :=
    (hzero_single (r := C₂.length) (σ := directedCycleSign S C₂) hq2 he₂).mp (by linarith)
  exact (hexh C hC).elim
    (fun hr ↦ ⟨hr.perm.length_eq.trans hl1, (directedCycleSign_of_isRotated hr).trans hs1⟩)
    (fun hr ↦ ⟨hr.perm.length_eq.trans hl2, (directedCycleSign_of_isRotated hr).trans hs2⟩)

/-- Extremal energy of odd-cycle vertex-disjoint bicyclic sidigraphs (`6 ≤ n`). -/
theorem odd_bicyclic_extremal {V : Type*} [Fintype V] {S : Sidigraph V} {n : ℕ}
    (hS : IsOddBicyclic S) (hn : Fintype.card V = n) :
    6 ≤ n ∧ (n % 2 = 0 → S.energy ≤ (disjointBicyclic n 3 1 (n - 3) 1).energy ∧
      IsOddBicyclic (disjointBicyclic n 3 1 (n - 3) 1) ∧
      (Nonempty (S.Iso (disjointBicyclic n 3 1 (n - 3) 1)) →
        S.energy = (disjointBicyclic n 3 1 (n - 3) 1).energy)) ∧
    (n % 2 = 1 → S.energy ≤ (disjointBicyclic n 3 1 (n - 4) 1).energy ∧
      IsOddBicyclic (disjointBicyclic n 3 1 (n - 4) 1) ∧
      (Nonempty (S.Iso (disjointBicyclic n 3 1 (n - 4) 1)) →
        S.energy = (disjointBicyclic n 3 1 (n - 4) 1).energy)) ∧
    ((disjointBicyclic n 3 1 3 1).energy ≤ S.energy ∧ IsOddBicyclic (disjointBicyclic n 3 1 3 1) ∧
      (Nonempty (S.Iso (disjointBicyclic n 3 1 3 1)) →
        S.energy = (disjointBicyclic n 3 1 3 1).energy) ∧
      (S.energy = (disjointBicyclic n 3 1 3 1).energy ↔
        ∀ C : List V, S.digraph.IsDirectedCycle C → C.length = 3)) := by
  have hn6 : 6 ≤ n := hn ▸ hS.six_le_card
  obtain ⟨hl, _, C₁, C₂, hC₁, hC₂, ho₁, ho₂, hdisj, hexh⟩ := isOddBicyclic_iff_exists.mp hS
  obtain ⟨_, _, hpq_card, heS⟩ := energy_eq_add_of_two_disjoint_cycles hl hC₁ hC₂ hdisj hexh
  have hp3 : 3 ≤ C₁.length := by obtain ⟨k, hk⟩ := ho₁; omega
  have hq3 : 3 ≤ C₂.length := by obtain ⟨k, hk⟩ := ho₂; omega
  have hext := odd_extremal_le hn6 ho₁ ho₂ hp3 hq3 (hn ▸ hpq_card)
    (directedCycleSign S C₁) (directedCycleSign S C₂)
  have he33 : (disjointBicyclic n 3 1 3 1).energy = posCycleEnergy 3 + posCycleEnergy 3 := by
    rw [energy_disjointBicyclic (n := n) (p := 3) (q := 3) (by decide) (by decide) (by omega),
      cycleEnergy_one]
  have hbr (q : ℕ) (hq : 3 ≤ q ∧ q % 2 = 1 ∧ 3 + q ≤ n)
      (hb : cycleEnergy C₁.length (directedCycleSign S C₁) +
        cycleEnergy C₂.length (directedCycleSign S C₂) ≤ posCycleEnergy 3 + posCycleEnergy q) :
      S.energy ≤ (disjointBicyclic n 3 1 q 1).energy ∧ IsOddBicyclic (disjointBicyclic n 3 1 q 1) ∧
        (Nonempty (S.Iso (disjointBicyclic n 3 1 q 1)) →
          S.energy = (disjointBicyclic n 3 1 q 1).energy) :=
    ⟨by have := hq.1; rwa [energy_disjointBicyclic (by decide) (by omega) hq.2.2,
          cycleEnergy_one, cycleEnergy_one, heS],
      isOddBicyclic_disjointBicyclic (by decide) hq.1 hq.2.2 (by decide)
        (Nat.odd_iff.mpr hq.2.1) 1 1, fun ⟨φ⟩ ↦ φ.energy_eq⟩
  refine ⟨hn6, fun he0 ↦ hbr _ (by omega) (hext.1 (Nat.even_iff.mpr he0)),
    fun ho1 ↦ hbr _ (by omega) (hext.2.1 (Nat.odd_iff.mpr ho1)),
    ⟨by rw [he33, heS]; exact hext.2.2.1,
      isOddBicyclic_disjointBicyclic (n := n) (p := 3) (q := 3) (by decide) (by decide) (by omega)
        (by decide) (by decide) 1 1, fun ⟨φ⟩ ↦ φ.energy_eq, ?_⟩⟩
  rw [he33, heS]
  refine ⟨fun h C hC ↦ ?_, fun hall ↦ (hext.2.2.2.mpr ⟨hall C₁ hC₁, hall C₂ hC₂⟩).symm⟩
  obtain ⟨hl1, hl2⟩ := hext.2.2.2.mp h.symm
  exact (hexh C hC).elim (fun hr ↦ hr.perm.length_eq.trans hl1)
    (fun hr ↦ hr.perm.length_eq.trans hl2)

/-- Extremal energy of mixed even-odd cycle vertex-disjoint bicyclic sidigraphs (`5 ≤ n`). -/
theorem mixed_bicyclic_extremal {V : Type*} [Fintype V] {S : Sidigraph V} {n : ℕ}
    (hS : IsMixedBicyclic S) (hn : Fintype.card V = n) :
    5 ≤ n ∧ (Odd n → S.energy ≤ (disjointBicyclic n 2 1 (n - 2) 1).energy ∧
      IsMixedBicyclic (disjointBicyclic n 2 1 (n - 2) 1) ∧
      (Nonempty (S.Iso (disjointBicyclic n 2 1 (n - 2) 1)) →
        S.energy = (disjointBicyclic n 2 1 (n - 2) 1).energy)) ∧
    ((disjointBicyclic n 2 (-1) 3 1).energy ≤ S.energy ∧
      IsMixedBicyclic (disjointBicyclic n 2 (-1) 3 1) ∧
      (Nonempty (S.Iso (disjointBicyclic n 2 (-1) 3 1)) →
        S.energy = (disjointBicyclic n 2 (-1) 3 1).energy) ∧
      (S.energy = (disjointBicyclic n 2 (-1) 3 1).energy ↔
        ∀ C : List V, S.digraph.IsDirectedCycle C →
          (Even C.length → C.length = 2 ∧ directedCycleSign S C = -1) ∧
          (Odd C.length → C.length = 3))) := by
  have hn5 : 5 ≤ n := hn ▸ hS.five_le_card
  obtain ⟨hl, _, C₁, C₂, hC₁, hC₂, he₁, ho₂, hdisj, hexh⟩ := isMixedBicyclic_iff_exists.mp hS
  obtain ⟨hp2, _, hpq_card, heS⟩ := energy_eq_add_of_two_disjoint_cycles hl hC₁ hC₂ hdisj hexh
  have hq3 : 3 ≤ C₂.length := by obtain ⟨k, hk⟩ := ho₂; omega
  have hmin := mixed_extremal_min_le he₁ hp2 ho₂ hq3
    (directedCycleSign S C₁) (directedCycleSign S C₂)
  have he23 : (disjointBicyclic n 2 (-1) 3 1).energy = negCycleEnergy 2 + posCycleEnergy 3 := by
    rw [energy_disjointBicyclic (n := n) (p := 2) (q := 3) (by decide) (by decide) (by omega),
      cycleEnergy_neg_one, cycleEnergy_one]
  refine ⟨hn5, fun ho ↦ ?_, ⟨by rw [he23, heS]; exact hmin.1,
    isMixedBicyclic_disjointBicyclic (n := n) (p := 2) (q := 3) (by decide) (by decide) (by omega)
      (by decide) (by decide) (-1) 1, fun ⟨φ⟩ ↦ φ.energy_eq, ?_⟩⟩
  · have hno := Nat.odd_iff.mp ho
    exact ⟨by rw [energy_disjointBicyclic (by decide) (by omega) (by omega), cycleEnergy_one,
          cycleEnergy_one, heS]
              exact mixed_extremal_max_le hn5 ho he₁ hp2 ho₂ hq3 (hn ▸ hpq_card) _ _,
      isMixedBicyclic_disjointBicyclic (by decide) (by omega) (by omega) (by decide)
        (Nat.odd_iff.mpr (by omega)) 1 1, fun ⟨φ⟩ ↦ φ.energy_eq⟩
  · rw [he23, heS]
    refine ⟨fun h C hC ↦ ?_, fun hall ↦
      (hmin.2.mpr ⟨((hall C₁ hC₁).1 he₁).1, ((hall C₁ hC₁).1 he₁).2, (hall C₂ hC₂).2 ho₂⟩).symm⟩
    obtain ⟨hl1, hs1, hl2⟩ := hmin.2.mp h.symm
    exact (hexh C hC).elim
      (fun hr ↦ ⟨fun _ ↦ ⟨hr.perm.length_eq.trans hl1,
          (directedCycleSign_of_isRotated hr).trans hs1⟩,
        fun hoC ↦ absurd (hr.perm.length_eq ▸ he₁) (Nat.not_even_iff_odd.mpr hoC)⟩)
      (fun hr ↦ ⟨fun heC ↦ absurd heC (Nat.not_even_iff_odd.mpr (hr.perm.length_eq ▸ ho₂)),
        fun _ ↦ hr.perm.length_eq.trans hl2⟩)

/-- Maximal energy bound for mixed even-odd bicyclic sidigraphs when `Even n`. -/
theorem mixed_bicyclic_extremal_even {V : Type*} [Fintype V] {S : Sidigraph V} {n : ℕ}
    (hS : IsMixedBicyclic S) (hn : Fintype.card V = n) (he : Even n) :
    6 ≤ n ∧ S.energy ≤ (disjointBicyclic n 2 1 (n - 3) 1).energy ∧
    IsMixedBicyclic (disjointBicyclic n 2 1 (n - 3) 1) ∧
    (Nonempty (S.Iso (disjointBicyclic n 2 1 (n - 3) 1)) →
      S.energy = (disjointBicyclic n 2 1 (n - 3) 1).energy) := by
  have hn5 : 5 ≤ n := hn ▸ hS.five_le_card; have he0 := Nat.even_iff.mp he
  obtain ⟨p, q, σ₁, σ₂, hp2, hq3, hep, hoq, hpq_card, heS⟩ :=
    hS.exists_cycle_lengths_signs_energy_eq
  have hpq1 : p + q ≤ n - 1 := by
    have hpq : p + q ≤ n := hn ▸ hpq_card; obtain ⟨a, rfl⟩ := hep; obtain ⟨b, rfl⟩ := hoq; omega
  have hmax := mixed_extremal_max_le (n := n - 1) (by omega) (Nat.odd_iff.mpr (by omega))
    hep hp2 hoq hq3 hpq1 σ₁ σ₂
  rw [show n - 1 - 2 = n - 3 by omega] at hmax
  refine ⟨by omega, ?_, isMixedBicyclic_disjointBicyclic (by decide) (by omega) (by omega)
      (by decide) (Nat.odd_iff.mpr (by omega)) 1 1, fun ⟨φ⟩ ↦ φ.energy_eq⟩
  rwa [energy_disjointBicyclic (by decide) (by omega) (by omega), cycleEnergy_one, cycleEnergy_one,
    heS]

end ExtremalTheorems

section CompleteOrderingBridges

private lemma odd_chain_mem_bounds {n m hi₁ q₁ hi₂ p q : ℕ}
    (hmem : (p, q) ∈ oddDiagList m ++ oddLeftDownList hi₁ q₁ ++ oddRightDownList 3 hi₂)
    (h : 6 ≤ m ∧ m % 2 = 0 ∧ m ≤ n ∧ hi₁ % 2 = 1 ∧ q₁ % 2 = 1 ∧ 3 ≤ q₁ ∧ hi₂ % 2 = 1 ∧
      hi₁ + q₁ ≤ n ∧ 3 + hi₂ ≤ n) : Odd p ∧ Odd q ∧ 3 ≤ p ∧ 3 ≤ q ∧ p + q ≤ n := by
  rcases h with ⟨hm6, hme, hmn, ho1, hoq1, hq1, ho2, hsum1, hsum2⟩
  rcases List.mem_append.mp hmem with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨hp, hq, hp3, hpq, hs⟩ := (mem_oddDiagList_iff hm6 (Nat.even_iff.mpr hme)).mp h1
      exact ⟨hp, hq, hp3, hp3.trans hpq, hs ▸ hmn⟩
    · obtain ⟨hp, hp3, _, rfl⟩ := (mem_oddLeftDownList_iff (Nat.odd_iff.mpr ho1)).mp h2
      exact ⟨hp, Nat.odd_iff.mpr hoq1, hp3, hq1, by omega⟩
  · obtain ⟨rfl, hq, hq3, _⟩ := (mem_oddRightDownList_iff (Nat.odd_iff.mpr ho2)).mp h3
    exact ⟨by decide, hq, by decide, hq3, by omega⟩

/-- Graph-level complete energy ordering for odd-cycle bicyclic sidigraphs (`5 < n`). -/
theorem odd_complete_ordering_sidigraph {n : ℕ} (hn : 5 < n) (σ₁ σ₂ : ℕ × ℕ → ℤˣ := fun _ ↦ 1) :
    (∀ pq ∈ oddCompleteChain n,
      IsOddBicyclic (disjointBicyclic n pq.1 (σ₁ pq) pq.2 (σ₂ pq)) ∧
        (disjointBicyclic n pq.1 (σ₁ pq) pq.2 (σ₂ pq)).energy = oddPairEnergy pq) ∧
    ((oddCompleteChain n).map fun pq ↦ (disjointBicyclic n pq.1 (σ₁ pq) pq.2 (σ₂ pq)).energy) =
      (oddCompleteChain n).map oddPairEnergy ∧
    (((oddCompleteChain n).map fun pq ↦
      (disjointBicyclic n pq.1 (σ₁ pq) pq.2 (σ₂ pq)).energy).IsChain (· > ·)) ∧
    (((oddCompleteChain n).map fun pq ↦
      (disjointBicyclic n pq.1 1 pq.2 1).energy).IsChain (· > ·)) ∧
    (oddCompleteChain n).head? = some (3, 2 * (n / 2) - 3) ∧
    (oddCompleteChain n).getLast? = some (3, 3) := by
  have hord := odd_complete_ordering hn
  have hvalid : ∀ {p q}, (p, q) ∈ oddCompleteChain n → Odd p ∧ Odd q ∧ 3 ≤ p ∧ 3 ≤ q ∧ p + q ≤ n :=
    fun hmem ↦ by
      rcases show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega with hm | hm | hm | hm
      · exact odd_chain_mem_bounds (n := n) (hord.1.1 hm ▸ hmem) (by omega)
      · exact odd_chain_mem_bounds (n := n) (hord.1.2.1 hm ▸ hmem) (by omega)
      · exact odd_chain_mem_bounds (n := n) (hord.1.2.2.1 hm ▸ hmem) (by omega)
      · exact odd_chain_mem_bounds (n := n) (hord.1.2.2.2 hm ▸ hmem) (by omega)
  have hm (τ₁ τ₂ : ℕ × ℕ → ℤˣ) : ∀ pq ∈ oddCompleteChain n,
      IsOddBicyclic (disjointBicyclic n pq.1 (τ₁ pq) pq.2 (τ₂ pq)) ∧
        (disjointBicyclic n pq.1 (τ₁ pq) pq.2 (τ₂ pq)).energy = oddPairEnergy pq := by
    rintro ⟨p, q⟩ hmem; obtain ⟨hop, hoq, hp3, hq3, hsum⟩ := hvalid hmem
    refine ⟨isOddBicyclic_disjointBicyclic hp3 hq3 hsum hop hoq _ _, ?_⟩
    rw [energy_disjointBicyclic (by omega) (by omega) hsum, cycleEnergy_odd_eq hop,
      cycleEnergy_odd_eq hoq, oddPairEnergy_pair]
  have hmap (τ₁ τ₂ : ℕ × ℕ → ℤˣ) := List.map_congr_left fun pq hpq ↦ (hm τ₁ τ₂ pq hpq).2
  exact ⟨hm σ₁ σ₂, hmap σ₁ σ₂, hmap σ₁ σ₂ ▸ hord.2.1,
    hmap (fun _ ↦ 1) (fun _ ↦ 1) ▸ hord.2.1, hord.2.2.1, hord.2.2.2⟩

/-- Transfer lemma for positive-even mixed-cycle chains onto `disjointBicyclic`. -/
theorem mixed_chain_sidigraph_pos {n : ℕ} {L : List (ℕ × ℕ)}
    (hL : ∀ pq ∈ L, Even pq.1 ∧ Odd pq.2 ∧ 2 ≤ pq.1 ∧ 3 ≤ pq.2 ∧ pq.1 + pq.2 ≤ n) (σ₂ : ℤˣ) :
    (∀ pq ∈ L, IsMixedBicyclic (disjointBicyclic n pq.1 1 pq.2 σ₂)) ∧
    (L.map fun pq ↦ (disjointBicyclic n pq.1 1 pq.2 σ₂).energy) = L.map mixedPosEnergy :=
  ⟨fun _ hpq ↦ let ⟨hep, hoq, hp2, hq3, hsum⟩ := hL _ hpq
    isMixedBicyclic_disjointBicyclic hp2 hq3 hsum hep hoq 1 σ₂,
   List.map_congr_left fun _ hpq ↦ by
    obtain ⟨_, hoq, hp2, hq3, hsum⟩ := hL _ hpq
    rw [energy_disjointBicyclic hp2 (by omega) hsum, cycleEnergy_one, cycleEnergy_odd_eq hoq,
      mixedPosEnergy_def]⟩
/-- Transfer lemma for negative-even mixed-cycle chains onto `disjointBicyclic`. -/
theorem mixed_chain_sidigraph_neg {n : ℕ} {L : List (ℕ × ℕ)}
    (hL : ∀ pq ∈ L, Even pq.1 ∧ Odd pq.2 ∧ 2 ≤ pq.1 ∧ 3 ≤ pq.2 ∧ pq.1 + pq.2 ≤ n) (σ₂ : ℤˣ) :
    (∀ pq ∈ L, IsMixedBicyclic (disjointBicyclic n pq.1 (-1) pq.2 σ₂)) ∧
    (L.map fun pq ↦ (disjointBicyclic n pq.1 (-1) pq.2 σ₂).energy) = L.map mixedNegEnergy :=
  ⟨fun _ hpq ↦ let ⟨hep, hoq, hp2, hq3, hsum⟩ := hL _ hpq
    isMixedBicyclic_disjointBicyclic hp2 hq3 hsum hep hoq (-1) σ₂,
   List.map_congr_left fun _ hpq ↦ by
    obtain ⟨_, hoq, hp2, hq3, hsum⟩ := hL _ hpq
    rw [energy_disjointBicyclic hp2 (by omega) hsum, cycleEnergy_neg_one, cycleEnergy_odd_eq hoq,
      ← negCycleEnergy_eq_posCycleEnergy_of_odd (Nat.odd_iff.mp hoq), mixedNegEnergy_def]⟩

/-- Graph-level bundle for a strict positive-even mixed-cycle chain `L`. -/
def IsMixedPosSidigraphChain (n : ℕ) (σ₂ : ℤˣ) (L : List (ℕ × ℕ)) : Prop :=
  (∀ pq ∈ L, IsMixedBicyclic (disjointBicyclic n pq.1 1 pq.2 σ₂)) ∧
  ((L.map fun pq : ℕ × ℕ ↦ (disjointBicyclic n pq.1 1 pq.2 σ₂).energy).IsChain (· > ·))
/-- Graph-level bundle for a positive-even mixed-cycle `r ≡ 0 mod 4` chain `L`. -/
def IsMixedPosMod0SidigraphChain (n : ℕ) (σ₂ : ℤˣ) (L : List (ℕ × ℕ)) : Prop :=
  (∀ pq ∈ L ++ ([(2, 3)] : List (ℕ × ℕ)), IsMixedBicyclic (disjointBicyclic n pq.1 1 pq.2 σ₂)) ∧
  ((L.map fun pq : ℕ × ℕ ↦ (disjointBicyclic n pq.1 1 pq.2 σ₂).energy).IsChain (· > ·)) ∧
  (((L ++ ([(2, 3)] : List (ℕ × ℕ))).map fun pq : ℕ × ℕ ↦
    (disjointBicyclic n pq.1 1 pq.2 σ₂).energy).IsChain (· ≥ ·))
/-- Graph-level bundle for a strict negative-even mixed-cycle chain `L`. -/
def IsMixedNegSidigraphChain (n : ℕ) (σ₂ : ℤˣ) (L : List (ℕ × ℕ)) : Prop :=
  (∀ pq ∈ L, IsMixedBicyclic (disjointBicyclic n pq.1 (-1) pq.2 σ₂)) ∧
  ((L.map fun pq : ℕ × ℕ ↦ (disjointBicyclic n pq.1 (-1) pq.2 σ₂).energy).IsChain (· > ·))
/-- Definitional unfolding of `IsMixedPosSidigraphChain`. -/
lemma isMixedPosSidigraphChain_def (n : ℕ) (σ₂ : ℤˣ) (L : List (ℕ × ℕ)) :
    IsMixedPosSidigraphChain n σ₂ L =
      ((∀ pq ∈ L, IsMixedBicyclic (disjointBicyclic n pq.1 1 pq.2 σ₂)) ∧
        ((L.map fun pq : ℕ × ℕ ↦
          (disjointBicyclic n pq.1 1 pq.2 σ₂).energy).IsChain (· > ·))) := by rfl
/-- Definitional unfolding of `IsMixedPosMod0SidigraphChain`. -/
lemma isMixedPosMod0SidigraphChain_def (n : ℕ) (σ₂ : ℤˣ) (L : List (ℕ × ℕ)) :
    IsMixedPosMod0SidigraphChain n σ₂ L =
      ((∀ pq ∈ L ++ ([(2, 3)] : List (ℕ × ℕ)),
          IsMixedBicyclic (disjointBicyclic n pq.1 1 pq.2 σ₂)) ∧
        ((L.map fun pq : ℕ × ℕ ↦ (disjointBicyclic n pq.1 1 pq.2 σ₂).energy).IsChain (· > ·)) ∧
        (((L ++ ([(2, 3)] : List (ℕ × ℕ))).map fun pq : ℕ × ℕ ↦
          (disjointBicyclic n pq.1 1 pq.2 σ₂).energy).IsChain (· ≥ ·))) := by rfl
/-- Definitional unfolding of `IsMixedNegSidigraphChain`. -/
lemma isMixedNegSidigraphChain_def (n : ℕ) (σ₂ : ℤˣ) (L : List (ℕ × ℕ)) :
    IsMixedNegSidigraphChain n σ₂ L =
      ((∀ pq ∈ L, IsMixedBicyclic (disjointBicyclic n pq.1 (-1) pq.2 σ₂)) ∧
        ((L.map fun pq : ℕ × ℕ ↦
          (disjointBicyclic n pq.1 (-1) pq.2 σ₂).energy).IsChain (· > ·))) := by rfl

section MixedBridgeHelpers
variable {n r p q c lo hi : ℕ} {σ₂ : ℤˣ}
private abbrev Adm (n : ℕ) (pq : ℕ × ℕ) : Prop :=
  pq.1 % 2 = 0 ∧ pq.2 % 2 = 1 ∧ 2 ≤ pq.1 ∧ 3 ≤ pq.2 ∧ pq.1 + pq.2 ≤ n
private lemma adm_eo {L : List (ℕ × ℕ)} (h : ∀ x ∈ L, Adm n x) :
    ∀ x ∈ L, Even x.1 ∧ Odd x.2 ∧ 2 ≤ x.1 ∧ 3 ≤ x.2 ∧ x.1 + x.2 ≤ n := fun _ hx ↦
  let ⟨h1, h2, h3, h4, h5⟩ := h _ hx; ⟨Nat.even_iff.mpr h1, Nat.odd_iff.mpr h2, h3, h4, h5⟩
private lemma adm_app {L₁ L₂ : List (ℕ × ℕ)} (h₁ : ∀ x ∈ L₁, Adm n x) (h₂ : ∀ x ∈ L₂, Adm n x) :
    ∀ x ∈ L₁ ++ L₂, Adm n x := fun x hx ↦ (List.mem_append.mp hx).elim (h₁ x) (h₂ x)
private lemma adm_23 (hn : 5 ≤ n) : ∀ x ∈ ([(2, 3)] : List (ℕ × ℕ)), Adm n x :=
  fun _ h ↦ (List.mem_singleton.mp h) ▸ ⟨rfl, rfl, le_rfl, le_rfl, hn⟩
private lemma adm_rng {f : ℕ → ℕ × ℕ} (hf : ∀ i < c, Adm n (f i)) :
    ∀ x ∈ (List.range c).map f, Adm n x := fun _ h ↦
  let ⟨i, hi, heq⟩ := List.mem_map.mp h; heq ▸ hf i (List.mem_range.mp hi)
private lemma adm_asc (h : r % 2 = 0 ∧ n % 2 = 1 ∧ 2 ≤ r ∧ (0 < c → r + 4 * (c - 1) ≤ n - 3)) :
    ∀ x ∈ stepAscDiagList r n c, Adm n x :=
  stepAscDiagList_def r n c ▸ adm_rng fun _ _ ↦ by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
private lemma adm_desc (h : r % 2 = 0 ∧ n % 2 = 1 ∧ r ≤ n - 3 ∧ (0 < c → 4 * (c - 1) + 2 ≤ r)) :
    ∀ x ∈ stepDescDiagList r n c, Adm n x :=
  stepDescDiagList_def r n c ▸ adm_rng fun _ _ ↦ by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
private lemma adm_fst
    (h : r % 2 = 0 ∧ q % 2 = 1 ∧ 3 ≤ q ∧ r + q ≤ n ∧ (0 < c → 4 * (c - 1) + 2 ≤ r)) :
    ∀ x ∈ stepDownFstList r q c, Adm n x :=
  stepDownFstList_def r q c ▸ adm_rng fun _ _ ↦ by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
private lemma adm_snd
    (h : p % 2 = 0 ∧ 2 ≤ p ∧ q % 2 = 1 ∧ p + q ≤ n ∧ (0 < c → 2 * (c - 1) + 3 ≤ q)) :
    ∀ x ∈ stepDownSndList p q c, Adm n x :=
  stepDownSndList_def p q c ▸ adm_rng fun _ _ ↦ by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
private lemma adm_pLR (h : p % 4 = 2 ∧ q % 2 = 1 ∧ 3 ≤ q ∧ p + q ≤ n) :
    ∀ x ∈ mixedPosTailLR p q, Adm n x :=
  mixedPosTailLR_def p q ▸ adm_app (adm_fst (by omega)) (adm_snd (by omega))
private lemma adm_nLR (h : p % 4 = 0 ∧ 4 ≤ p ∧ q % 2 = 1 ∧ 3 ≤ q ∧ p + q ≤ n) :
    ∀ x ∈ mixedNegTailLR p q, Adm n x :=
  mixedNegTailLR_def p q ▸
    adm_app (adm_app (adm_fst (by omega)) (adm_snd (by omega))) (adm_23 (by omega))
private lemma mk_pos {L : List (ℕ × ℕ)} (ha : ∀ x ∈ L, Adm n x)
    (hc : (L.map mixedPosEnergy).IsChain (· > ·)) : IsMixedPosSidigraphChain n σ₂ L :=
  let ⟨hm, heq⟩ := mixed_chain_sidigraph_pos (adm_eo ha) σ₂; ⟨hm, heq ▸ hc⟩
private lemma mk_neg {L : List (ℕ × ℕ)} (ha : ∀ x ∈ L, Adm n x)
    (hc : (L.map mixedNegEnergy).IsChain (· > ·)) : IsMixedNegSidigraphChain n σ₂ L :=
  let ⟨hm, heq⟩ := mixed_chain_sidigraph_neg (adm_eo ha) σ₂; ⟨hm, heq ▸ hc⟩
private lemma c_pAsc (h : 5 < n ∧ n % 2 = 1 ∧ hi % 4 = 2 ∧ 2 ≤ hi ∧ 3 * hi ≤ 2 * n)
    (hc : ((mixedPosChainAscLR 2 hi n).map mixedPosEnergy).IsChain (· > ·)) :
    IsMixedPosSidigraphChain n σ₂ (mixedPosChainAscLR 2 hi n) := mk_pos (by
  rw [mixedPosChainAscLR_def]; simp only [h.2.2.2.1, ↓reduceIte]
  exact adm_app (adm_asc (by omega)) (adm_pLR (by omega))) hc
private lemma c_pDLR (h : n % 2 = 1 ∧ lo % 4 = 2 ∧ hi % 4 = 2 ∧ hi ≤ n - 3)
    (hc : ((mixedPosChainDescLR lo hi n).map mixedPosEnergy).IsChain (· > ·)) :
    IsMixedPosSidigraphChain n σ₂ (mixedPosChainDescLR lo hi n) := mk_pos (by
  rw [mixedPosChainDescLR_def]; split_ifs
  exacts [adm_app (adm_desc (by omega)) (adm_pLR (by omega)), by simp]) hc
private lemma c_pDRL (h : n % 2 = 1 ∧ lo % 4 = 2 ∧ 2 ≤ lo ∧ hi % 4 = 2 ∧ hi ≤ n - 3)
    (hc : ((mixedPosChainDescRL lo hi n).map mixedPosEnergy).IsChain (· > ·)) :
    IsMixedPosSidigraphChain n σ₂ (mixedPosChainDescRL lo hi n) := mk_pos (by
  rw [mixedPosChainDescRL_def]; split_ifs
  exacts [adm_app (adm_desc (by omega))
    (mixedPosTailRL_def _ _ ▸ adm_app (adm_snd (by omega)) (adm_fst (by omega))), by simp]) hc
private lemma c_nM2 (h : 5 < n ∧ n % 2 = 1 ∧ hi % 4 = 2 ∧ hi ≤ n - 3)
    (hc : ((mixedNegChainMod2 hi n).map mixedNegEnergy).IsChain (· > ·)) :
    IsMixedNegSidigraphChain n σ₂ (mixedNegChainMod2 hi n) := mk_neg (by
  rw [mixedNegChainMod2_def, mixedNegTailR_def]
  exact adm_app (adm_desc (by omega)) (adm_snd (by omega))) hc
private lemma c_pM0 {P : Prop} (h : 5 < n ∧ n % 2 = 1 ∧ hi % 4 = 0 ∧ 4 ≤ hi ∧ hi ≤ n - 3)
    (hc : ((mixedPosChainMod0 hi n).map mixedPosEnergy).IsChain (· > ·) ∧
      (((mixedPosChainMod0 hi n ++ [(2, 3)]).map mixedPosEnergy).IsChain (· ≥ ·) ∧ P)) :
    IsMixedPosMod0SidigraphChain n σ₂ (mixedPosChainMod0 hi n) :=
  let ha : ∀ x ∈ mixedPosChainMod0 hi n, Adm n x :=
    mixedPosChainMod0_def hi n ▸ adm_app (adm_desc (by omega)) (adm_snd (by omega))
  let ⟨_, heq0⟩ := mixed_chain_sidigraph_pos (adm_eo ha) σ₂
  let ⟨hm, heq⟩ := mixed_chain_sidigraph_pos (adm_eo (adm_app ha (adm_23 (by omega)))) σ₂
  ⟨hm, heq0 ▸ hc.1, heq ▸ hc.2.1⟩
private lemma c_nAsc (h : 5 < n ∧ n % 2 = 1 ∧ hi % 4 = 0 ∧ 4 ≤ hi ∧ 3 * hi ≤ 2 * n)
    (hc : ((mixedNegChainAscLR 4 hi n).map mixedNegEnergy).IsChain (· > ·)) :
    IsMixedNegSidigraphChain n σ₂ (mixedNegChainAscLR 4 hi n) := mk_neg (by
  rw [mixedNegChainAscLR_def]; simp only [h.2.2.2.1, ↓reduceIte]
  exact adm_app (adm_asc (by omega)) (adm_nLR (by omega))) hc
private lemma c_nDLR (h : n % 2 = 1 ∧ lo % 4 = 0 ∧ 4 ≤ lo ∧ hi % 4 = 0 ∧ hi ≤ n - 3)
    (hc : ((mixedNegChainDescLR lo hi n).map mixedNegEnergy).IsChain (· > ·)) :
    IsMixedNegSidigraphChain n σ₂ (mixedNegChainDescLR lo hi n) := mk_neg (by
  rw [mixedNegChainDescLR_def]; split_ifs
  exacts [adm_app (adm_desc (by omega)) (adm_nLR (by omega)), by simp]) hc
private lemma c_nDRL (h : n % 2 = 1 ∧ lo % 4 = 0 ∧ 4 ≤ lo ∧ hi % 4 = 0 ∧ hi ≤ n - 3)
    (hc : ((mixedNegChainDescRL lo hi n).map mixedNegEnergy).IsChain (· > ·)) :
    IsMixedNegSidigraphChain n σ₂ (mixedNegChainDescRL lo hi n) := mk_neg (by
  rw [mixedNegChainDescRL_def]; split_ifs
  exacts [adm_app (adm_desc (by omega)) (mixedNegTailRL_def _ _ ▸
    adm_app (adm_app (adm_snd (by omega)) (adm_fst (by omega))) (adm_23 (by omega))), by simp]) hc
end MixedBridgeHelpers

/-- Graph-level complete energy ordering for mixed even-odd bicyclic sidigraphs (`5 < n`, `Odd n`),
covering all 30 branches across `n mod 3 ∈ {0, 1, 2}` for any odd-cycle sign `σ₂ : ℤˣ`. -/
theorem mixed_complete_ordering_sidigraph {n : ℕ} (hn : 5 < n) (ho : Odd n) (σ₂ : ℤˣ := 1) :
    (n % 3 = 0 →
      IsMixedPosSidigraphChain n σ₂ (mixedPosChainAscLR 2 (2 * n / 3) n) ∧
      ((n - 3) % 4 = 2 →
        IsMixedPosSidigraphChain n σ₂ (mixedPosChainDescRL (2 * n / 3) (n - 3) n)) ∧
      ((n - 3) % 4 = 0 →
        IsMixedPosSidigraphChain n σ₂ (mixedPosChainDescLR (2 * n / 3) (n - 5) n)) ∧
      ((n - 3) % 4 = 2 → IsMixedNegSidigraphChain n σ₂ (mixedNegChainMod2 (n - 3) n)) ∧
      ((n - 3) % 4 = 0 → IsMixedNegSidigraphChain n σ₂ (mixedNegChainMod2 (n - 5) n)) ∧
      ((n - 3) % 4 = 2 → IsMixedPosMod0SidigraphChain n σ₂ (mixedPosChainMod0 (n - 5) n)) ∧
      ((n - 3) % 4 = 0 → IsMixedPosMod0SidigraphChain n σ₂ (mixedPosChainMod0 (n - 3) n)) ∧
      IsMixedNegSidigraphChain n σ₂ (mixedNegChainAscLR 4 ((2 * n - 6) / 3) n) ∧
      ((n - 3) % 4 = 2 →
        IsMixedNegSidigraphChain n σ₂ (mixedNegChainDescLR ((2 * n + 6) / 3) (n - 5) n)) ∧
      ((n - 3) % 4 = 0 →
        IsMixedNegSidigraphChain n σ₂ (mixedNegChainDescRL ((2 * n + 6) / 3) (n - 3) n))) ∧
    (n % 3 = 1 →
      IsMixedPosSidigraphChain n σ₂ (mixedPosChainAscLR 2 ((2 * n - 8) / 3) n) ∧
      ((n - 3) % 4 = 2 →
        IsMixedPosSidigraphChain n σ₂ (mixedPosChainDescLR ((2 * n + 4) / 3) (n - 3) n)) ∧
      ((n - 3) % 4 = 0 →
        IsMixedPosSidigraphChain n σ₂ (mixedPosChainDescRL ((2 * n + 4) / 3) (n - 5) n)) ∧
      ((n - 3) % 4 = 2 → IsMixedNegSidigraphChain n σ₂ (mixedNegChainMod2 (n - 3) n)) ∧
      ((n - 3) % 4 = 0 → IsMixedNegSidigraphChain n σ₂ (mixedNegChainMod2 (n - 5) n)) ∧
      ((n - 3) % 4 = 2 → IsMixedPosMod0SidigraphChain n σ₂ (mixedPosChainMod0 (n - 5) n)) ∧
      ((n - 3) % 4 = 0 → IsMixedPosMod0SidigraphChain n σ₂ (mixedPosChainMod0 (n - 3) n)) ∧
      IsMixedNegSidigraphChain n σ₂ (mixedNegChainAscLR 4 ((2 * n - 2) / 3) n) ∧
      ((n - 3) % 4 = 2 →
        IsMixedNegSidigraphChain n σ₂ (mixedNegChainDescLR ((2 * n + 10) / 3) (n - 5) n)) ∧
      ((n - 3) % 4 = 0 →
        IsMixedNegSidigraphChain n σ₂ (mixedNegChainDescRL ((2 * n + 10) / 3) (n - 3) n))) ∧
    (n % 3 = 2 →
      IsMixedPosSidigraphChain n σ₂ (mixedPosChainAscLR 2 ((2 * n - 4) / 3) n) ∧
      ((n - 3) % 4 = 2 →
        IsMixedPosSidigraphChain n σ₂ (mixedPosChainDescLR ((2 * n + 8) / 3) (n - 3) n)) ∧
      ((n - 3) % 4 = 0 →
        IsMixedPosSidigraphChain n σ₂ (mixedPosChainDescRL ((2 * n + 8) / 3) (n - 5) n)) ∧
      ((n - 3) % 4 = 2 → IsMixedNegSidigraphChain n σ₂ (mixedNegChainMod2 (n - 3) n)) ∧
      ((n - 3) % 4 = 0 → IsMixedNegSidigraphChain n σ₂ (mixedNegChainMod2 (n - 5) n)) ∧
      ((n - 3) % 4 = 2 → IsMixedPosMod0SidigraphChain n σ₂ (mixedPosChainMod0 (n - 5) n)) ∧
      ((n - 3) % 4 = 0 → IsMixedPosMod0SidigraphChain n σ₂ (mixedPosChainMod0 (n - 3) n)) ∧
      IsMixedNegSidigraphChain n σ₂ (mixedNegChainAscLR 4 ((2 * n - 10) / 3) n) ∧
      ((n - 3) % 4 = 2 →
        IsMixedNegSidigraphChain n σ₂ (mixedNegChainDescLR ((2 * n + 2) / 3) (n - 5) n)) ∧
      ((n - 3) % 4 = 0 →
        IsMixedNegSidigraphChain n σ₂ (mixedNegChainDescRL ((2 * n + 2) / 3) (n - 3) n))) := by
  have hno : n % 2 = 1 := Nat.odd_iff.mp ho; have hord := mixed_complete_ordering hn ho
  refine ⟨fun hm0 ↦ ?_, fun hm1 ↦ ?_, fun hm2 ↦ ?_⟩
  · rcases hord.1 hm0 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨c_pAsc (by omega) h1.1, fun h ↦ c_pDRL (by omega) (h2 h).1,
      fun h ↦ c_pDLR (by omega) (h3 h).1, fun h ↦ c_nM2 (by omega) (h4 h).1,
      fun h ↦ c_nM2 (by omega) (h5 h).1, fun h ↦ c_pM0 (by omega) (h6 h),
      fun h ↦ c_pM0 (by omega) (h7 h), c_nAsc (by omega) h8.1,
      fun h ↦ c_nDLR (by omega) (h9 h).1, fun h ↦ c_nDRL (by omega) (h10 h).1⟩
  · rcases hord.2.1 hm1 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨c_pAsc (by omega) h1.1, fun h ↦ c_pDLR (by omega) (h2 h).1,
      fun h ↦ c_pDRL (by omega) (h3 h).1, fun h ↦ c_nM2 (by omega) (h4 h).1,
      fun h ↦ c_nM2 (by omega) (h5 h).1, fun h ↦ c_pM0 (by omega) (h6 h),
      fun h ↦ c_pM0 (by omega) (h7 h), c_nAsc (by omega) h8.1,
      fun h ↦ c_nDLR (by omega) (h9 h).1, fun h ↦ c_nDRL (by omega) (h10 h).1⟩
  · rcases hord.2.2 hm2 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨c_pAsc (by omega) h1.1, fun h ↦ c_pDLR (by omega) (h2 h).1,
      fun h ↦ c_pDRL (by omega) (h3 h).1, fun h ↦ c_nM2 (by omega) (h4 h).1,
      fun h ↦ c_nM2 (by omega) (h5 h).1, fun h ↦ c_pM0 (by omega) (h6 h),
      fun h ↦ c_pM0 (by omega) (h7 h), c_nAsc (by omega) h8.1,
      fun h ↦ c_nDLR (by omega) (h9 h).1, fun h ↦ c_nDRL (by omega) (h10 h).1⟩

end CompleteOrderingBridges

section SidigraphCounterexamples

private lemma even_pair_lt {n p₁ q₁ p₂ q₂ : ℕ} {σ₁ τ₁ σ₂ τ₂ : ℤˣ}
    (h : 2 ≤ p₁ ∧ 2 ≤ q₁ ∧ p₁ + q₁ ≤ n ∧ p₁ % 2 = 0 ∧ q₁ % 2 = 0 ∧
      2 ≤ p₂ ∧ 2 ≤ q₂ ∧ p₂ + q₂ ≤ n ∧ p₂ % 2 = 0 ∧ q₂ % 2 = 0)
    (hlt : cycleEnergy p₁ σ₁ + cycleEnergy q₁ τ₁ < cycleEnergy p₂ σ₂ + cycleEnergy q₂ τ₂) :
    IsEvenBicyclic (disjointBicyclic n p₁ σ₁ q₁ τ₁) ∧
    IsEvenBicyclic (disjointBicyclic n p₂ σ₂ q₂ τ₂) ∧
    (disjointBicyclic n p₁ σ₁ q₁ τ₁).energy < (disjointBicyclic n p₂ σ₂ q₂ τ₂).energy := by
  rcases h with ⟨hp₁, hq₁, hs₁, ep₁, eq₁, hp₂, hq₂, hs₂, ep₂, eq₂⟩
  refine ⟨isEvenBicyclic_disjointBicyclic hp₁ hq₁ hs₁ (Nat.even_iff.mpr ep₁) (Nat.even_iff.mpr eq₁)
      σ₁ τ₁, isEvenBicyclic_disjointBicyclic hp₂ hq₂ hs₂ (Nat.even_iff.mpr ep₂)
      (Nat.even_iff.mpr eq₂) σ₂ τ₂, ?_⟩
  rwa [energy_disjointBicyclic hp₁ hq₁ hs₁, energy_disjointBicyclic hp₂ hq₂ hs₂]

/-- Genuine `IsEvenBicyclic` `Sidigraph (Fin 10)` counterexample to the `[2, n - 2]` global
maximum claim in Lemma 3.2 and Corollary 3.6 `(ii)`. -/
theorem l1_sidigraph_counterexample :
    IsEvenBicyclic (disjointBicyclic 10 4 (-1) 6 1) ∧
    IsEvenBicyclic (disjointBicyclic 10 8 (-1) 2 1) ∧
    (disjointBicyclic 10 4 (-1) 6 1).energy < (disjointBicyclic 10 8 (-1) 2 1).energy :=
  even_pair_lt (by decide) (by simpa using cor2_ii_counterexample)
/-- Genuine `IsEvenBicyclic` `Sidigraph (Fin 11)` counterexample to the `[2, n - 2]` global
maximum claim in Lemma 3.5 and Corollary 3.6 `(iii)`. -/
theorem l4_sidigraph_counterexample :
    IsEvenBicyclic (disjointBicyclic 11 4 (-1) 6 1) ∧
    IsEvenBicyclic (disjointBicyclic 11 8 (-1) 2 1) ∧
    (disjointBicyclic 11 4 (-1) 6 1).energy < (disjointBicyclic 11 8 (-1) 2 1).energy :=
  even_pair_lt (by decide) (by simpa using cor2_iii_counterexample)
/-- Genuine `IsEvenBicyclic` `Sidigraph (Fin 12)` counterexample to the prose maximum `r = 4`
in Lemma 3.3 `(i)`. -/
theorem l2_sidigraph_counterexample :
    IsEvenBicyclic (disjointBicyclic 12 4 1 8 (-1)) ∧
    IsEvenBicyclic (disjointBicyclic 12 8 1 4 (-1)) ∧
    (disjointBicyclic 12 4 1 8 (-1)).energy < (disjointBicyclic 12 8 1 4 (-1)).energy :=
  even_pair_lt (by decide) (by simpa using l2_prose_counterexample)
/-- Genuine `IsEvenBicyclic` `Sidigraph (Fin 13)` counterexample to the prose maximum `r = 4`
in Lemma 3.4 `(i)`. -/
theorem l3_sidigraph_counterexample :
    IsEvenBicyclic (disjointBicyclic 13 4 1 8 (-1)) ∧
    IsEvenBicyclic (disjointBicyclic 13 8 1 4 (-1)) ∧
    (disjointBicyclic 13 4 1 8 (-1)).energy < (disjointBicyclic 13 8 1 4 (-1)).energy :=
  even_pair_lt (by decide) (by simpa using l3_prose_counterexample)
/-- Genuine `IsEvenBicyclic` `Sidigraph (Fin 10)` counterexample to the decreasing direction
claimed in Lemma 3.8 and Corollary 3.11 `(ii)`. -/
theorem lem13_sidigraph_counterexample :
    IsEvenBicyclic (disjointBicyclic 10 2 (-1) 8 (-1)) ∧
    IsEvenBicyclic (disjointBicyclic 10 6 (-1) 4 (-1)) ∧
    IsEvenBicyclic (disjointBicyclic 10 4 (-1) 6 (-1)) ∧
    (disjointBicyclic 10 2 (-1) 8 (-1)).energy < (disjointBicyclic 10 6 (-1) 4 (-1)).energy ∧
    (disjointBicyclic 10 2 (-1) 8 (-1)).energy < (disjointBicyclic 10 4 (-1) 6 (-1)).energy :=
  let h1 := even_pair_lt (n := 10) (p₁ := 2) (q₁ := 8) (p₂ := 6) (q₂ := 4) (σ₁ := -1) (τ₁ := -1)
    (σ₂ := -1) (τ₂ := -1) (by decide) (by simpa using lem13_counterexample.1)
  let h2 := even_pair_lt (n := 10) (p₁ := 2) (q₁ := 8) (p₂ := 4) (q₂ := 6) (σ₁ := -1) (τ₁ := -1)
    (σ₂ := -1) (τ₂ := -1) (by decide) (by simpa using lem13_counterexample.2)
  ⟨h1.1, h1.2.1, h2.2.1, h1.2.2, h2.2.2⟩
/-- Genuine `IsEvenBicyclic` `Sidigraph (Fin 11)` counterexample to the decreasing direction
claimed in Lemma 3.9 and Corollary 3.11 `(iii)`. -/
theorem lem14_sidigraph_counterexample :
    IsEvenBicyclic (disjointBicyclic 11 2 (-1) 8 (-1)) ∧
    IsEvenBicyclic (disjointBicyclic 11 6 (-1) 4 (-1)) ∧
    IsEvenBicyclic (disjointBicyclic 11 4 (-1) 6 (-1)) ∧
    (disjointBicyclic 11 2 (-1) 8 (-1)).energy < (disjointBicyclic 11 6 (-1) 4 (-1)).energy ∧
    (disjointBicyclic 11 2 (-1) 8 (-1)).energy < (disjointBicyclic 11 4 (-1) 6 (-1)).energy :=
  let h1 := even_pair_lt (n := 11) (p₁ := 2) (q₁ := 8) (p₂ := 6) (q₂ := 4) (σ₁ := -1) (τ₁ := -1)
    (σ₂ := -1) (τ₂ := -1) (by decide) (by simpa using lem14_counterexample.1)
  let h2 := even_pair_lt (n := 11) (p₁ := 2) (q₁ := 8) (p₂ := 4) (q₂ := 6) (σ₁ := -1) (τ₁ := -1)
    (σ₂ := -1) (τ₂ := -1) (by decide) (by simpa using lem14_counterexample.2)
  ⟨h1.1, h1.2.1, h2.2.1, h1.2.2, h2.2.2⟩
/-- Genuine `Sidigraph (Fin n)` impossibility witness for the `(n - 3, 5)` starting pair in
Lemmas 3.21–3.23 `(ii)(b)` and Theorem 3.28 `(ii)(b)`. -/
theorem mixed_vertex_sum_sidigraph_counterexample {n : ℕ} (hn : 5 < n) :
    IsMixedBicyclic (disjointBicyclic n 2 1 3 1) ∧ ∀ S : Sidigraph (Fin n),
      ¬ ∃ C₁ C₂ : List (Fin n), S.digraph.IsDirectedCycle C₁ ∧ S.digraph.IsDirectedCycle C₂ ∧
        (∀ x, ¬ (x ∈ C₁ ∧ x ∈ C₂)) ∧ C₁.length = n - 3 ∧ C₂.length = 5 := by
  refine ⟨isMixedBicyclic_disjointBicyclic (by decide) (by decide) (by omega) (by decide)
      (by decide) 1 1, fun S ⟨C₁, C₂, hC₁, hC₂, hdisj, hl1, hl2⟩ ↦ ?_⟩
  have hcard := (List.nodup_append.mpr ⟨hC₁.nodup, hC₂.nodup,
    fun x hx1 y hy2 heq ↦ hdisj x ⟨hx1, heq ▸ hy2⟩⟩).length_le_card
  rw [List.length_append, hl1, hl2, Fintype.card_fin] at hcard; omega
/-- Genuine `IsMixedBicyclic` `Sidigraph (Fin 9)` counterexample showing `(4, 3)` and `(2, 3)`
both have energy `4`, refuting strict `E(D_n^s[4, 3]) > E(D_n^s[2, 3])`. -/
theorem mixed_pos_four_three_sidigraph_counterexample :
    IsMixedBicyclic (disjointBicyclic 9 4 1 3 1) ∧ IsMixedBicyclic (disjointBicyclic 9 2 1 3 1) ∧
    (disjointBicyclic 9 4 1 3 1).energy = 4 ∧ (disjointBicyclic 9 2 1 3 1).energy = 4 ∧
    ¬ ((disjointBicyclic 9 4 1 3 1).energy > (disjointBicyclic 9 2 1 3 1).energy) := by
  have he1 : (disjointBicyclic 9 4 1 3 1).energy = 4 := by
    rw [energy_disjointBicyclic (by decide) (by decide) (by decide)]; norm_num
  have he2 : (disjointBicyclic 9 2 1 3 1).energy = 4 := by
    rw [energy_disjointBicyclic (by decide) (by decide) (by decide)]; norm_num
  exact ⟨isMixedBicyclic_disjointBicyclic (by decide) (by decide) (by decide) (by decide)
      (by decide) 1 1, isMixedBicyclic_disjointBicyclic (by decide) (by decide) (by decide)
      (by decide) (by decide) 1 1, he1, he2, by rw [he1, he2]; exact lt_irrefl 4⟩
/-- Genuine `Sidigraph` witness confirming `disjointBicyclic n 2 (-1) 2 (-1)` is `IsEvenBicyclic`
(not `IsMixedBicyclic`) and strictly lower in energy than `disjointBicyclic n 2 (-1) 3 (-1)`. -/
theorem mixed_two_two_not_mixed_counterexample :
    (∀ {n : ℕ}, 4 ≤ n → IsEvenBicyclic (disjointBicyclic n 2 (-1) 2 (-1)) ∧
      ¬ IsMixedBicyclic (disjointBicyclic n 2 (-1) 2 (-1))) ∧
    (∀ {n : ℕ}, 5 ≤ n → IsMixedBicyclic (disjointBicyclic n 2 (-1) 3 (-1)) ∧
      (disjointBicyclic n 2 (-1) 3 (-1)).energy > (disjointBicyclic n 2 (-1) 2 (-1)).energy) :=
  ⟨fun hn4 ↦ by
     have hev := isEvenBicyclic_disjointBicyclic (p := 2) (q := 2) (by decide) (by decide)
       (by omega) (by decide) (by decide) (-1) (-1)
     exact ⟨hev, hev.not_isMixedBicyclic⟩,
   fun hn5 ↦ ⟨isMixedBicyclic_disjointBicyclic (p := 2) (q := 3) (by decide) (by decide)
      (by omega) (by decide) (by decide) (-1) (-1), by
    rw [energy_disjointBicyclic (p := 2) (q := 3) (by decide) (by decide) (by omega),
      energy_disjointBicyclic (p := 2) (q := 2) (by decide) (by decide) (by omega)]; simp⟩⟩

end SidigraphCounterexamples

end Papers.arxiv_2004_04032
