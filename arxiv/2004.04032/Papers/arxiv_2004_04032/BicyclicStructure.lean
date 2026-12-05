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

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.List.Rotate
public import Papers.arxiv_2004_04032.SidigraphEnergy

import PaperLib.Combinatorics.Digraph.Components
import PaperLib.Combinatorics.Digraph.Unilateral
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Bicyclic Signed Digraphs, Cycle Decomposition, and Strong-Component Energy

This module formalizes the combinatorial class `\mathcal{D}_n^s` of vertex-disjoint bicyclic
signed digraphs and the strong-component energy decomposition from Sections 1 and 2 of Hafeez and
Farooq (`arXiv:2004.04032v1`):

1. **Cycle signs (`directedCycleSign`) and cycle helpers**:
   product of arc signs along a directed cycle list, invariant under cyclic rotation, induced
   sub-sidigraph inclusion, and sidigraph isomorphism.
2. **Bicyclic and vertex-disjoint bicyclic sidigraphs**:
   `IsBicyclic`, `IsVertexDisjointBicyclic`, and the parity subfamilies `IsEvenBicyclic`,
   `IsOddBicyclic`, and `IsMixedBicyclic`.
3. **Canonical disjoint cycle unions and connected representatives**:
   `disjointCycleUnion p σ₁ q σ₂` on `Fin p ⊕ Fin q` with energy
   `cycleEnergy p σ₁ + cycleEnergy q σ₂`, and the canonical connected vertex-disjoint bicyclic
   sidigraph `disjointBicyclic n p σ₁ q σ₂` on `Fin n` (`2 ≤ p`, `2 ≤ q`, `p + q ≤ n`).
4. **Structure theorem for vertex-disjoint bicyclic sidigraphs**:
   chordlessness of each cycle, containment of each cycle as an entire strong component, singleton
   triviality of every strong component outside the two cycles, and the resulting energy formula
   `S.energy = cycleEnergy p σ₁ + cycleEnergy q σ₂` (plus parity specializations and witnesses on
   `Fin 4`, `Fin 5`, `Fin 6`, and `Fin 7`).

## Main declarations

* `directedCycleSign`, `directedCycleSign_rotate`, `directedCycleSign_of_isRotated`.
* `IsBicyclic`, `IsVertexDisjointBicyclic`, `IsEvenBicyclic`, `IsOddBicyclic`, `IsMixedBicyclic`.
* `disjointCycleUnion`, `energy_disjointCycleUnion`, `disjointBicyclic`,
  `isVertexDisjointBicyclic_disjointBicyclic`, `energy_disjointBicyclic`.
* `IsVertexDisjointBicyclic.energy_eq_add`,
  `IsVertexDisjointBicyclic.exists_cycle_lengths_signs_energy_eq`,
  `IsEvenBicyclic.exists_cycle_lengths_signs_energy_eq`,
  `IsOddBicyclic.exists_cycle_lengths_signs_energy_eq`,
  `IsMixedBicyclic.exists_cycle_lengths_signs_energy_eq`.

## Source correspondence

* `main.tex` (Sections 1–2, `arXiv:2004.04032v1`):
  - Section 1 (`\mathcal{D}_n^s`, positive/negative cycles): `directedCycleSign`, `IsBicyclic`,
    `IsVertexDisjointBicyclic`, `IsEvenBicyclic`, `IsOddBicyclic`, `IsMixedBicyclic`.
  - Section 2 (`D_n^s[p,q]` and strong-component reduction): `disjointCycleUnion`,
    `energy_disjointCycleUnion`, `disjointBicyclic`, `isVertexDisjointBicyclic_disjointBicyclic`,
    `IsVertexDisjointBicyclic.energy_eq_add`, `energy_disjointBicyclic`.

## Formalization notes

None in the definitions or strong-component reduction from Sections 1–2.
-/

@[expose] public section

open Relation

namespace Papers.arxiv_2004_04032

/-! ### Cycle Signs and Directed Cycle Helpers -/

section CycleSigns
variable {V W : Type*}

/-- The total sign of a directed cycle (or cyclic vertex list) `C` in a sidigraph `S`, defined as
the product of `S.sign` along consecutive cyclic steps `C[i] → C[(i + 1) % C.length]`. -/
def directedCycleSign (S : Sidigraph V) (C : List V) : ℤˣ :=
  ∏ i : Fin C.length,
    S.sign C[i.val] (C[(i.val + 1) % C.length]'(Nat.mod_lt _ i.pos))

/-- Definitional unfolding of `directedCycleSign`. -/
lemma directedCycleSign_def (S : Sidigraph V) (C : List V) :
    directedCycleSign S C =
      ∏ i : Fin C.length,
        S.sign C[i.val] (C[(i.val + 1) % C.length]'(Nat.mod_lt _ i.pos)) :=
  rfl

/-- The cycle sign of the empty vertex list is `1`. -/
@[simp]
theorem directedCycleSign_nil (S : Sidigraph V) : directedCycleSign S [] = 1 := by
  simp [directedCycleSign]

/-- Cyclically rotating a vertex list preserves `directedCycleSign`. -/
theorem directedCycleSign_rotate (S : Sidigraph V) (C : List V) (k : ℕ) :
    directedCycleSign S (C.rotate k) = directedCycleSign S C := by
  rcases Nat.eq_zero_or_pos C.length with h0 | hpos
  · have hnil : C = [] := List.eq_nil_of_length_eq_zero h0; subst hnil; simp
  · let e : Fin (C.rotate k).length ≃ Fin C.length :=
      { toFun := fun i ↦ ⟨(i.val + k) % C.length, Nat.mod_lt _ hpos⟩
        invFun := fun j ↦ ⟨(j.val + (C.length - k % C.length)) % C.length,
          (Nat.mod_lt _ hpos).trans_eq (List.length_rotate C k).symm⟩
        left_inv := fun i ↦ Fin.ext <| by
          have hi : i.val < C.length := i.isLt.trans_eq (List.length_rotate C k)
          have hk : k % C.length < C.length := Nat.mod_lt _ hpos
          calc ((i.val + k) % C.length + (C.length - k % C.length)) % C.length
              = (i.val + k % C.length + (C.length - k % C.length)) % C.length := by
                simp only [Nat.add_mod, Nat.mod_mod]
            _ = (i.val + C.length) % C.length := by congr 1; omega
            _ = i.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        right_inv := fun j ↦ Fin.ext <| by
          have hk : k % C.length < C.length := Nat.mod_lt _ hpos
          calc ((j.val + (C.length - k % C.length)) % C.length + k) % C.length
              = (j.val + (C.length - k % C.length) + k % C.length) % C.length := by
                simp only [Nat.add_mod, Nat.mod_mod]
            _ = (j.val + C.length) % C.length := by congr 1; omega
            _ = j.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] }
    refine Fintype.prod_equiv e _ _ fun i ↦ ?_
    have hidx : ((i.val + 1) % (C.rotate k).length + k) % C.length =
        ((e i).val + 1) % C.length := by
      simp only [e, Equiv.coe_fn_mk, List.length_rotate, Nat.mod_add_mod]; congr 1; omega
    have h1 : (C.rotate k)[i.val] = C[(e i).val] := List.getElem_rotate C k i.val i.isLt
    have h2 : (C.rotate k)[(i.val + 1) % (C.rotate k).length]'(Nat.mod_lt _ i.pos) =
        C[((e i).val + 1) % C.length]'(Nat.mod_lt _ (e i).pos) := by
      rw [List.getElem_rotate]; simp only [hidx]
    rw [h1, h2]

/-- Rotation-equivalent lists have the same `directedCycleSign`. -/
theorem directedCycleSign_of_isRotated {S : Sidigraph V} {C₁ C₂ : List V} (h : C₁ ~r C₂) :
    directedCycleSign S C₁ = directedCycleSign S C₂ :=
  let ⟨k, hk⟩ := h; hk ▸ (directedCycleSign_rotate S C₁ k).symm

/-- `directedCycleSign` in an induced sub-sidigraph agrees with `directedCycleSign` on the mapped
vertex list. -/
theorem directedCycleSign_induce (S : Sidigraph V) (U : Set V) (C : List U) :
    directedCycleSign (S.induce U) C = directedCycleSign S (C.map Subtype.val) := by
  let e : Fin C.length ≃ Fin (C.map Subtype.val).length := finCongr (List.length_map _).symm
  refine Fintype.prod_equiv e _ _ fun i ↦ ?_
  have h1 : (C.map Subtype.val)[(e i).val] = C[i.val].1 := List.getElem_map _
  have h2 : (C.map Subtype.val)[((e i).val + 1) % (C.map Subtype.val).length]'
      (Nat.mod_lt _ (e i).pos) = (C[(i.val + 1) % C.length]'(Nat.mod_lt _ i.pos)).1 := by
    rw [List.getElem_map]; simp only [e, finCongr_apply, Fin.val_cast, List.length_map]
  simp only [Sidigraph.induce_def, h1, h2]

/-- Every consecutive pair `(C[i], C[(i + 1) % C.length])` along a directed cycle is an arc of
the digraph. -/
theorem isDirectedCycle_adj_getElem {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C)
    (i : Fin C.length) :
    D.Adj C[i.val] (C[(i.val + 1) % C.length]'(Nat.mod_lt _ i.pos)) := by
  by_cases hlast : i.val + 1 < C.length
  · simpa [Nat.mod_eq_of_lt hlast] using List.isChain_iff_getElem.mp hC.isChain i.val hlast
  · have hmod : (i.val + 1) % C.length = 0 := by
      rw [show i.val + 1 = C.length by omega, Nat.mod_self]
    rw [show C[i.val] = C.getLast hC.ne_nil by rw [List.getLast_eq_getElem]; congr 1; omega,
      show C[(i.val + 1) % C.length]'(Nat.mod_lt _ i.pos) = C.head hC.ne_nil by
        rw [List.head_eq_getElem_zero]; congr 1]
    exact hC.adj_getLast_head

/-- Sidigraph isomorphisms preserve `directedCycleSign` on directed cycles. -/
theorem Sidigraph.Iso.directedCycleSign_map {S₁ : Sidigraph V} {S₂ : Sidigraph W}
    (φ : S₁.Iso S₂) {C : List V} (hC : S₁.digraph.IsDirectedCycle C) :
    directedCycleSign S₂ (C.map φ.toEquiv) = directedCycleSign S₁ C := by
  let e : Fin C.length ≃ Fin (C.map φ.toEquiv).length := finCongr (List.length_map _).symm
  refine (Fintype.prod_equiv e _ _ fun i ↦ ?_).symm
  have h1 : (C.map φ.toEquiv)[(e i).val] = φ.toEquiv C[i.val] := List.getElem_map _
  have h2 : (C.map φ.toEquiv)[((e i).val + 1) % (C.map φ.toEquiv).length]'
      (Nat.mod_lt _ (e i).pos) =
      φ.toEquiv (C[(i.val + 1) % C.length]'(Nat.mod_lt _ i.pos)) := by
    rw [List.getElem_map]; simp only [e, finCongr_apply, Fin.val_cast, List.length_map]
  rw [h1, h2]; exact (φ.map_sign' _ _ (isDirectedCycle_adj_getElem hC i)).symm

/-- Any two vertices lying on a directed cycle `C` reach one another along `D.Adj`. -/
theorem isDirectedCycle_reflTransGen_mem {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C)
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) : ReflTransGen D.Adj u v := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  have hstep : ∀ d : ℕ,
      ReflTransGen D.Adj C[i] (C[(i + d) % C.length]'(Nat.mod_lt _ (by omega))) := fun d ↦ by
    induction d with
    | zero => simpa [Nat.mod_eq_of_lt hi] using ReflTransGen.refl
    | succ d ih =>
      have hadj := isDirectedCycle_adj_getElem hC ⟨(i + d) % C.length, Nat.mod_lt _ (by omega)⟩
      have hidx : ((i + d) % C.length + 1) % C.length = (i + (d + 1)) % C.length := by
        simp only [Nat.mod_add_mod, add_assoc]
      exact ih.tail (by simpa [hidx] using hadj)
  have hwrap : (i + (j + (C.length - i)) % C.length) % C.length = j := by
    calc (i + (j + (C.length - i)) % C.length) % C.length
        = (i + (j + (C.length - i))) % C.length := by simp [Nat.add_mod]
      _ = (j + C.length) % C.length := by congr 1; omega
      _ = j := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  simpa [hwrap] using hstep ((j + (C.length - i)) % C.length)

/-- Every vertex on a directed cycle `C` reaches itself in at least one step along `D.Adj`. -/
theorem isDirectedCycle_transGen_self {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C)
    {v : V} (hv : v ∈ C) : TransGen D.Adj v v := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  exact TransGen.head' (isDirectedCycle_adj_getElem hC ⟨i, hi⟩)
    (isDirectedCycle_reflTransGen_mem hC
      (List.getElem_mem (Nat.mod_lt (i + 1) (Nat.zero_lt_of_lt hi))) (List.getElem_mem hi))

/-- Between any two vertices `u, v` on a directed cycle `C`, there is a simple directed path from
`u` to `v` whose vertices all belong to `C`. -/
theorem isDirectedCycle_exists_path_mem {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C)
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) :
    ∃ P : List V, D.IsDirectedPathFromTo P u v ∧ ∀ w ∈ P, w ∈ C := by
  by_cases huv : u = v
  · subst huv
    exact ⟨[u], ⟨Digraph.isDirectedPath_singleton D u, rfl, rfl⟩,
      fun w hw ↦ (List.mem_singleton.mp hw) ▸ hu⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    let R := C.rotate i; have hR : D.IsDirectedCycle R := hC.rotate i
    have hvR : v ∈ R := List.mem_rotate.mpr hv
    obtain ⟨R₁, R₂, hReq⟩ := List.append_of_mem hvR
    let P := R₁ ++ [v]; have hRsplit : R = P ++ R₂ := by simp [P, hReq]
    have hPne : P ≠ [] := List.append_ne_nil_of_right_ne_nil R₁ (List.cons_ne_nil v [])
    have hPhead : P.head? = some C[i] := by
      have h1 : (P ++ R₂).head? = P.head? := List.head?_append_of_ne_nil P hPne
      rw [← hRsplit, List.head?_rotate hi, List.getElem?_eq_getElem hi] at h1; exact h1.symm
    exact ⟨P, ⟨⟨hPne, hR.nodup.sublist (hRsplit ▸ List.prefix_append P R₂).sublist,
        (List.isChain_append.mp (hRsplit ▸ hR.isChain)).1⟩, hPhead, List.getLast?_concat⟩,
      fun w hw ↦ List.mem_rotate.mp (hRsplit ▸ List.mem_append_left R₂ hw)⟩

private lemma list_iterate_succ {L : List V} (hL : 0 < L.length) (f : V → V)
    (hLf : ∀ i : Fin L.length, L[(i.val + 1) % L.length]'(Nat.mod_lt _ i.pos) = f L[i.val])
    (j : ℕ) (hj : j < L.length) (k : ℕ) :
    L[(j + k) % L.length]'(Nat.mod_lt _ hL) = (f^[k]) L[j] := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt hj]
  | succ k ih =>
    have hidx : ((j + k) % L.length + 1) % L.length = (j + (k + 1)) % L.length := by
      simp only [Nat.mod_add_mod, add_assoc]
    have hstep := hLf ⟨(j + k) % L.length, Nat.mod_lt _ hL⟩
    dsimp only at hstep; rw [Function.iterate_succ_apply', ← ih, ← hstep]; simp only [hidx]

/-- Any duplicate-free cycle `C` contained in a duplicate-free cycle `L` that evolves along the
same deterministic successor function `f` is a cyclic rotation of `L`. -/
private lemma isRotated_of_cycle_succ {L C : List V} (hL_ne : L ≠ []) (hL_nd : L.Nodup)
    (hC_ne : C ≠ []) (hC_nd : C.Nodup) (hsub : ∀ x ∈ C, x ∈ L) (f : V → V)
    (hLf : ∀ i : Fin L.length, L[(i.val + 1) % L.length]'(Nat.mod_lt _ i.pos) = f L[i.val])
    (hCf : ∀ i : Fin C.length, C[(i.val + 1) % C.length]'(Nat.mod_lt _ i.pos) = f C[i.val]) :
    C ~r L := by
  have hLpos := List.length_pos_of_ne_nil hL_ne; have hCpos := List.length_pos_of_ne_nil hC_ne
  obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (hsub C[0] (List.getElem_mem hCpos))
  have hiter_L := fun k ↦ hj_eq ▸ list_iterate_succ hLpos f hLf j hj k
  have hiter_C : ∀ k, C[k % C.length]'(Nat.mod_lt _ hCpos) = (f^[k]) C[0] := fun k ↦ by
    simpa using list_iterate_succ hCpos f hCf 0 hCpos k
  have hwrap : L[(j + C.length) % L.length]'(Nat.mod_lt _ hLpos) = L[j] := by
    rw [hiter_L C.length, ← hiter_C C.length]; simp [hj_eq]
  have hmod_eq : (j + C.length) % L.length = j := hL_nd.getElem_inj_iff.mp hwrap
  have hdvd : L.length ∣ C.length := Nat.dvd_of_mod_eq_zero <| by
    by_contra hne
    have hlt := Nat.mod_lt C.length hLpos; have hpos_m := Nat.pos_of_ne_zero hne
    have hmod1 : (j + C.length % L.length) % L.length = j := by
      simpa [Nat.add_mod_mod] using hmod_eq
    rcases lt_or_ge (j + C.length % L.length) L.length with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at hmod1; omega
    · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at hmod1; omega
  have hC_le_L : C.length ≤ L.length := by
    classical
    simpa [List.toFinset_card_of_nodup hC_nd, List.toFinset_card_of_nodup hL_nd] using
      Finset.card_le_card (fun x hx ↦ List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx)))
  have hlen : C.length = L.length := Nat.le_antisymm hC_le_L (Nat.le_of_dvd hCpos hdvd)
  exact List.IsRotated.symm ⟨j, List.ext_getElem (by rw [List.length_rotate, hlen]) fun k _ hk2 ↦ by
    rw [List.getElem_rotate, Nat.add_comm k j, hiter_L k, ← hiter_C k]; simp [Nat.mod_eq_of_lt hk2]⟩

end CycleSigns

/-! ### Bicyclic and Vertex-Disjoint Bicyclic Sidigraphs -/

section BicyclicDefs
variable {V : Type*}

/-- A sidigraph `S` is bicyclic if its underlying digraph is loopless, weakly connected, and
possesses exactly two directed cycles up to cyclic rotation. -/
def IsBicyclic (S : Sidigraph V) : Prop :=
  S.digraph.IsLoopless ∧ S.digraph.toSimpleGraphInclusive.Connected ∧
    ∃ C₁ C₂ : List V, S.digraph.IsDirectedCycle C₁ ∧ S.digraph.IsDirectedCycle C₂ ∧
      ¬ C₁.IsRotated C₂ ∧
      ∀ C : List V, S.digraph.IsDirectedCycle C → C.IsRotated C₁ ∨ C.IsRotated C₂

/-- Definitional unfolding of `IsBicyclic`. -/
lemma isBicyclic_def (S : Sidigraph V) :
    IsBicyclic S =
      (S.digraph.IsLoopless ∧ S.digraph.toSimpleGraphInclusive.Connected ∧
        ∃ C₁ C₂ : List V, S.digraph.IsDirectedCycle C₁ ∧ S.digraph.IsDirectedCycle C₂ ∧
          ¬ C₁.IsRotated C₂ ∧
          ∀ C : List V, S.digraph.IsDirectedCycle C → C.IsRotated C₁ ∨ C.IsRotated C₂) := rfl

/-- Characterization of `IsBicyclic`. -/
@[grind =]
theorem isBicyclic_iff {S : Sidigraph V} :
    IsBicyclic S ↔
      S.digraph.IsLoopless ∧ S.digraph.toSimpleGraphInclusive.Connected ∧
        ∃ C₁ C₂ : List V, S.digraph.IsDirectedCycle C₁ ∧ S.digraph.IsDirectedCycle C₂ ∧
          ¬ C₁.IsRotated C₂ ∧
          ∀ C : List V, S.digraph.IsDirectedCycle C → C.IsRotated C₁ ∨ C.IsRotated C₂ := .rfl

/-- Underlying digraph looplessness extracted from `IsBicyclic`. -/
theorem IsBicyclic.isLoopless {S : Sidigraph V} (h : IsBicyclic S) : S.digraph.IsLoopless := h.1

/-- Underlying weak connectivity extracted from `IsBicyclic`. -/
theorem IsBicyclic.connected {S : Sidigraph V} (h : IsBicyclic S) :
    S.digraph.toSimpleGraphInclusive.Connected := h.2.1

/-- Every bicyclic sidigraph has a nonempty vertex type. -/
theorem IsBicyclic.nonempty {S : Sidigraph V} (h : IsBicyclic S) : Nonempty V :=
  h.connected.nonempty

/-- A sidigraph `S` is vertex-disjoint bicyclic (in `\mathcal{D}_n^s`) if its underlying digraph
is loopless, weakly connected, and has two vertex-disjoint directed cycles exhausting all directed
cycles of `S` up to cyclic rotation. -/
def IsVertexDisjointBicyclic (S : Sidigraph V) : Prop :=
  S.digraph.IsLoopless ∧ S.digraph.toSimpleGraphInclusive.Connected ∧
    ∃ C₁ C₂ : List V, S.digraph.IsDirectedCycle C₁ ∧ S.digraph.IsDirectedCycle C₂ ∧
      (∀ x, ¬ (x ∈ C₁ ∧ x ∈ C₂)) ∧
      ∀ C : List V, S.digraph.IsDirectedCycle C → C.IsRotated C₁ ∨ C.IsRotated C₂

/-- Definitional unfolding of `IsVertexDisjointBicyclic`. -/
lemma isVertexDisjointBicyclic_def (S : Sidigraph V) :
    IsVertexDisjointBicyclic S =
      (S.digraph.IsLoopless ∧ S.digraph.toSimpleGraphInclusive.Connected ∧
        ∃ C₁ C₂ : List V, S.digraph.IsDirectedCycle C₁ ∧ S.digraph.IsDirectedCycle C₂ ∧
          (∀ x, ¬ (x ∈ C₁ ∧ x ∈ C₂)) ∧
          ∀ C : List V, S.digraph.IsDirectedCycle C → C.IsRotated C₁ ∨ C.IsRotated C₂) := rfl

/-- Characterization of `IsVertexDisjointBicyclic`. -/
@[grind =]
theorem isVertexDisjointBicyclic_iff {S : Sidigraph V} :
    IsVertexDisjointBicyclic S ↔
      S.digraph.IsLoopless ∧ S.digraph.toSimpleGraphInclusive.Connected ∧
        ∃ C₁ C₂ : List V, S.digraph.IsDirectedCycle C₁ ∧ S.digraph.IsDirectedCycle C₂ ∧
          (∀ x, ¬ (x ∈ C₁ ∧ x ∈ C₂)) ∧
          ∀ C : List V, S.digraph.IsDirectedCycle C → C.IsRotated C₁ ∨ C.IsRotated C₂ := .rfl

/-- Underlying digraph looplessness extracted from `IsVertexDisjointBicyclic`. -/
theorem IsVertexDisjointBicyclic.isLoopless {S : Sidigraph V}
    (h : IsVertexDisjointBicyclic S) : S.digraph.IsLoopless := h.1

/-- Underlying weak connectivity extracted from `IsVertexDisjointBicyclic`. -/
theorem IsVertexDisjointBicyclic.connected {S : Sidigraph V}
    (h : IsVertexDisjointBicyclic S) : S.digraph.toSimpleGraphInclusive.Connected := h.2.1

/-- Every vertex-disjoint bicyclic sidigraph has a nonempty vertex type. -/
theorem IsVertexDisjointBicyclic.nonempty {S : Sidigraph V}
    (h : IsVertexDisjointBicyclic S) : Nonempty V := h.connected.nonempty

/-- Every vertex-disjoint bicyclic sidigraph is bicyclic. -/
theorem IsVertexDisjointBicyclic.isBicyclic {S : Sidigraph V} (h : IsVertexDisjointBicyclic S) :
    IsBicyclic S := by
  rcases h with ⟨hl, hc, C₁, C₂, hC₁, hC₂, hdisj, hexh⟩
  refine ⟨hl, hc, C₁, C₂, hC₁, hC₂, fun hrot ↦ ?_, hexh⟩
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil C₁ hC₁.ne_nil
  exact hdisj x ⟨hx, hrot.mem_iff.mp hx⟩

/-- A vertex-disjoint bicyclic sidigraph whose directed cycles all have even length. -/
def IsEvenBicyclic (S : Sidigraph V) : Prop :=
  IsVertexDisjointBicyclic S ∧ ∀ C : List V, S.digraph.IsDirectedCycle C → Even C.length

/-- A vertex-disjoint bicyclic sidigraph whose directed cycles all have odd length. -/
def IsOddBicyclic (S : Sidigraph V) : Prop :=
  IsVertexDisjointBicyclic S ∧ ∀ C : List V, S.digraph.IsDirectedCycle C → Odd C.length

/-- A vertex-disjoint bicyclic sidigraph having one cycle of even length and one of odd length. -/
def IsMixedBicyclic (S : Sidigraph V) : Prop :=
  IsVertexDisjointBicyclic S ∧
    (∃ C : List V, S.digraph.IsDirectedCycle C ∧ Even C.length) ∧
    (∃ C : List V, S.digraph.IsDirectedCycle C ∧ Odd C.length)

/-- Definitional unfolding of `IsEvenBicyclic`. -/
lemma isEvenBicyclic_def (S : Sidigraph V) : IsEvenBicyclic S =
    (IsVertexDisjointBicyclic S ∧ ∀ C : List V, S.digraph.IsDirectedCycle C → Even C.length) := rfl

/-- Definitional unfolding of `IsOddBicyclic`. -/
lemma isOddBicyclic_def (S : Sidigraph V) : IsOddBicyclic S =
    (IsVertexDisjointBicyclic S ∧ ∀ C : List V, S.digraph.IsDirectedCycle C → Odd C.length) := rfl

/-- Definitional unfolding of `IsMixedBicyclic`. -/
lemma isMixedBicyclic_def (S : Sidigraph V) : IsMixedBicyclic S =
    (IsVertexDisjointBicyclic S ∧
      (∃ C : List V, S.digraph.IsDirectedCycle C ∧ Even C.length) ∧
      (∃ C : List V, S.digraph.IsDirectedCycle C ∧ Odd C.length)) := rfl

/-- Extract `IsVertexDisjointBicyclic` from `IsEvenBicyclic`. -/
theorem IsEvenBicyclic.isVertexDisjointBicyclic {S : Sidigraph V} (h : IsEvenBicyclic S) :
    IsVertexDisjointBicyclic S := h.1

/-- Extract `IsVertexDisjointBicyclic` from `IsOddBicyclic`. -/
theorem IsOddBicyclic.isVertexDisjointBicyclic {S : Sidigraph V} (h : IsOddBicyclic S) :
    IsVertexDisjointBicyclic S := h.1

/-- Extract `IsVertexDisjointBicyclic` from `IsMixedBicyclic`. -/
theorem IsMixedBicyclic.isVertexDisjointBicyclic {S : Sidigraph V} (h : IsMixedBicyclic S) :
    IsVertexDisjointBicyclic S := h.1

/-- Characterization of `IsEvenBicyclic` via existence of two disjoint even cycles exhausting all
directed cycles. -/
theorem isEvenBicyclic_iff_exists {S : Sidigraph V} :
    IsEvenBicyclic S ↔
      S.digraph.IsLoopless ∧ S.digraph.toSimpleGraphInclusive.Connected ∧
        ∃ C₁ C₂ : List V, S.digraph.IsDirectedCycle C₁ ∧ S.digraph.IsDirectedCycle C₂ ∧
          Even C₁.length ∧ Even C₂.length ∧ (∀ x, ¬ (x ∈ C₁ ∧ x ∈ C₂)) ∧
          ∀ C : List V, S.digraph.IsDirectedCycle C → C.IsRotated C₁ ∨ C.IsRotated C₂ := by
  constructor
  · rintro ⟨⟨hl, hc, C₁, C₂, hC₁, hC₂, hdisj, hexh⟩, heven⟩
    exact ⟨hl, hc, C₁, C₂, hC₁, hC₂, heven C₁ hC₁, heven C₂ hC₂, hdisj, hexh⟩
  · rintro ⟨hl, hc, C₁, C₂, hC₁, hC₂, he₁, he₂, hdisj, hexh⟩
    refine ⟨⟨hl, hc, C₁, C₂, hC₁, hC₂, hdisj, hexh⟩, fun C hC ↦ ?_⟩
    rcases hexh C hC with hr | hr
    · exact hr.perm.length_eq ▸ he₁
    · exact hr.perm.length_eq ▸ he₂

/-- Characterization of `IsOddBicyclic` via existence of two disjoint odd cycles exhausting all
directed cycles. -/
theorem isOddBicyclic_iff_exists {S : Sidigraph V} :
    IsOddBicyclic S ↔
      S.digraph.IsLoopless ∧ S.digraph.toSimpleGraphInclusive.Connected ∧
        ∃ C₁ C₂ : List V, S.digraph.IsDirectedCycle C₁ ∧ S.digraph.IsDirectedCycle C₂ ∧
          Odd C₁.length ∧ Odd C₂.length ∧ (∀ x, ¬ (x ∈ C₁ ∧ x ∈ C₂)) ∧
          ∀ C : List V, S.digraph.IsDirectedCycle C → C.IsRotated C₁ ∨ C.IsRotated C₂ := by
  refine ⟨fun ⟨⟨hl, hc, C₁, C₂, hC₁, hC₂, hdisj, hexh⟩, ho⟩ ↦
      ⟨hl, hc, C₁, C₂, hC₁, hC₂, ho C₁ hC₁, ho C₂ hC₂, hdisj, hexh⟩,
    fun ⟨hl, hc, C₁, C₂, hC₁, hC₂, ho₁, ho₂, hdisj, hexh⟩ ↦
      ⟨⟨hl, hc, C₁, C₂, hC₁, hC₂, hdisj, hexh⟩, fun C hC ↦
        (hexh C hC).elim (fun hr ↦ hr.perm.length_eq ▸ ho₁) (fun hr ↦ hr.perm.length_eq ▸ ho₂)⟩⟩

/-- Characterization of `IsMixedBicyclic` via existence of one even cycle and one odd cycle that are
vertex-disjoint and exhaust all directed cycles. -/
theorem isMixedBicyclic_iff_exists {S : Sidigraph V} :
    IsMixedBicyclic S ↔
      S.digraph.IsLoopless ∧ S.digraph.toSimpleGraphInclusive.Connected ∧
        ∃ C₁ C₂ : List V, S.digraph.IsDirectedCycle C₁ ∧ S.digraph.IsDirectedCycle C₂ ∧
          Even C₁.length ∧ Odd C₂.length ∧ (∀ x, ¬ (x ∈ C₁ ∧ x ∈ C₂)) ∧
          ∀ C : List V, S.digraph.IsDirectedCycle C → C.IsRotated C₁ ∨ C.IsRotated C₂ := by
  refine ⟨?_, fun ⟨hl, hc, C₁, C₂, hC₁, hC₂, he₁, ho₂, hdisj, hexh⟩ ↦
      ⟨⟨hl, hc, C₁, C₂, hC₁, hC₂, hdisj, hexh⟩, ⟨C₁, hC₁, he₁⟩, ⟨C₂, hC₂, ho₂⟩⟩⟩
  rintro ⟨⟨hl, hc, C₁, C₂, hC₁, hC₂, hdisj, hexh⟩, ⟨Ce, hCe, he⟩, ⟨Co, hCo, ho⟩⟩
  rcases hexh Ce hCe with hre | hre <;> rcases hexh Co hCo with hro | hro
  · exact (Nat.not_even_iff_odd.mpr (hro.perm.length_eq.symm ▸ ho)
      (hre.perm.length_eq.symm ▸ he)).elim
  · exact ⟨hl, hc, C₁, C₂, hC₁, hC₂, hre.perm.length_eq.symm ▸ he,
      hro.perm.length_eq.symm ▸ ho, hdisj, hexh⟩
  · exact ⟨hl, hc, C₂, C₁, hC₂, hC₁, hre.perm.length_eq.symm ▸ he,
      hro.perm.length_eq.symm ▸ ho, fun x ⟨hx₂, hx₁⟩ ↦ hdisj x ⟨hx₁, hx₂⟩,
      fun C hC ↦ (hexh C hC).symm⟩
  · exact (Nat.not_even_iff_odd.mpr (hro.perm.length_eq.symm ▸ ho)
      (hre.perm.length_eq.symm ▸ he)).elim

/-- Every vertex-disjoint bicyclic sidigraph belongs to one of the three cycle-parity classes. -/
theorem IsVertexDisjointBicyclic.even_or_odd_or_mixed {S : Sidigraph V}
    (h : IsVertexDisjointBicyclic S) :
    IsEvenBicyclic S ∨ IsOddBicyclic S ∨ IsMixedBicyclic S := by
  rcases h with ⟨hl, hc, C₁, C₂, hC₁, hC₂, hdisj, hexh⟩
  have hS : IsVertexDisjointBicyclic S := ⟨hl, hc, C₁, C₂, hC₁, hC₂, hdisj, hexh⟩
  rcases Nat.even_or_odd C₁.length with he₁ | ho₁ <;>
    rcases Nat.even_or_odd C₂.length with he₂ | ho₂
  · exact .inl (isEvenBicyclic_iff_exists.mpr ⟨hl, hc, C₁, C₂, hC₁, hC₂, he₁, he₂, hdisj, hexh⟩)
  · exact .inr (.inr ⟨hS, ⟨C₁, hC₁, he₁⟩, ⟨C₂, hC₂, ho₂⟩⟩)
  · exact .inr (.inr ⟨hS, ⟨C₂, hC₂, he₂⟩, ⟨C₁, hC₁, ho₁⟩⟩)
  · exact .inr (.inl (isOddBicyclic_iff_exists.mpr
      ⟨hl, hc, C₁, C₂, hC₁, hC₂, ho₁, ho₂, hdisj, hexh⟩))

/-- An even-cycle vertex-disjoint bicyclic sidigraph cannot be odd-bicyclic. -/
theorem IsEvenBicyclic.not_isOddBicyclic {S : Sidigraph V} (h : IsEvenBicyclic S) :
    ¬ IsOddBicyclic S := fun ho ↦ by
  rcases h.1 with ⟨_, _, C₁, _, hC₁, -⟩; exact Nat.not_even_iff_odd.mpr (ho.2 C₁ hC₁) (h.2 C₁ hC₁)

/-- An even-cycle vertex-disjoint bicyclic sidigraph cannot be mixed-bicyclic. -/
theorem IsEvenBicyclic.not_isMixedBicyclic {S : Sidigraph V} (h : IsEvenBicyclic S) :
    ¬ IsMixedBicyclic S := by
  rintro ⟨-, -, C, hC, ho⟩; exact Nat.not_even_iff_odd.mpr ho (h.2 C hC)

/-- An odd-cycle vertex-disjoint bicyclic sidigraph cannot be mixed-bicyclic. -/
theorem IsOddBicyclic.not_isMixedBicyclic {S : Sidigraph V} (h : IsOddBicyclic S) :
    ¬ IsMixedBicyclic S := by
  rintro ⟨-, ⟨C, hC, he⟩, -⟩; exact Nat.not_even_iff_odd.mpr (h.2 C hC) he

end BicyclicDefs

/-! ### Canonical Disjoint Cycle Union and Connected Bicyclic Models -/

section CanonicalModels

/-- The disjoint union of two signed directed cycles of orders `p, q` and signs `σ₁, σ₂` on
`Fin p ⊕ Fin q` (representing `D_n^s[\mathfrak{p}, \mathfrak{q}]` up to isolated vertices). -/
def disjointCycleUnion (p : ℕ) (σ₁ : ℤˣ) (q : ℕ) (σ₂ : ℤˣ) : Sidigraph (Fin p ⊕ Fin q) where
  digraph :=
    { Adj := fun x y ↦
        match x, y with
        | .inl i, .inl j => (cycleDigraph p).Adj i j
        | .inr i, .inr j => (cycleDigraph q).Adj i j
        | _, _ => False }
  sign := fun x y ↦
    match x, y with
    | .inl i, .inl j => if i.val + 1 = p ∧ j.val = 0 then σ₁ else 1
    | .inr i, .inr j => if i.val + 1 = q ∧ j.val = 0 then σ₂ else 1
    | _, _ => 1

/-- Adjacency on two left-cycle vertices in `disjointCycleUnion`. -/
@[simp]
theorem disjointCycleUnion_adj_inl_inl (p : ℕ) (σ₁ : ℤˣ) (q : ℕ) (σ₂ : ℤˣ) (i j : Fin p) :
    (disjointCycleUnion p σ₁ q σ₂).digraph.Adj (.inl i) (.inl j) ↔ (cycleDigraph p).Adj i j :=
  Iff.rfl

/-- Adjacency on two right-cycle vertices in `disjointCycleUnion`. -/
@[simp]
theorem disjointCycleUnion_adj_inr_inr (p : ℕ) (σ₁ : ℤˣ) (q : ℕ) (σ₂ : ℤˣ) (i j : Fin q) :
    (disjointCycleUnion p σ₁ q σ₂).digraph.Adj (.inr i) (.inr j) ↔ (cycleDigraph q).Adj i j :=
  Iff.rfl

/-- There are no arcs from the first cycle to the second in `disjointCycleUnion`. -/
@[simp]
theorem disjointCycleUnion_adj_inl_inr (p : ℕ) (σ₁ : ℤˣ) (q : ℕ) (σ₂ : ℤˣ)
    (i : Fin p) (j : Fin q) :
    ¬ (disjointCycleUnion p σ₁ q σ₂).digraph.Adj (.inl i) (.inr j) :=
  id

/-- There are no arcs from the second cycle to the first in `disjointCycleUnion`. -/
@[simp]
theorem disjointCycleUnion_adj_inr_inl (p : ℕ) (σ₁ : ℤˣ) (q : ℕ) (σ₂ : ℤˣ)
    (i : Fin q) (j : Fin p) :
    ¬ (disjointCycleUnion p σ₁ q σ₂).digraph.Adj (.inr i) (.inl j) :=
  id

/-- Arc sign on two left-cycle vertices in `disjointCycleUnion`. -/
@[simp]
theorem disjointCycleUnion_sign_inl_inl (p : ℕ) (σ₁ : ℤˣ) (q : ℕ) (σ₂ : ℤˣ) (i j : Fin p) :
    (disjointCycleUnion p σ₁ q σ₂).sign (.inl i) (.inl j) =
      if i.val + 1 = p ∧ j.val = 0 then σ₁ else 1 :=
  rfl

/-- Arc sign on two right-cycle vertices in `disjointCycleUnion`. -/
@[simp]
theorem disjointCycleUnion_sign_inr_inr (p : ℕ) (σ₁ : ℤˣ) (q : ℕ) (σ₂ : ℤˣ) (i j : Fin q) :
    (disjointCycleUnion p σ₁ q σ₂).sign (.inr i) (.inr j) =
      if i.val + 1 = q ∧ j.val = 0 then σ₂ else 1 :=
  rfl

/-- Default cross-component sign on `.inl` to `.inr` in `disjointCycleUnion`. -/
@[simp]
theorem disjointCycleUnion_sign_inl_inr (p : ℕ) (σ₁ : ℤˣ) (q : ℕ) (σ₂ : ℤˣ)
    (i : Fin p) (j : Fin q) :
    (disjointCycleUnion p σ₁ q σ₂).sign (.inl i) (.inr j) = 1 :=
  rfl

/-- Default cross-component sign on `.inr` to `.inl` in `disjointCycleUnion`. -/
@[simp]
theorem disjointCycleUnion_sign_inr_inl (p : ℕ) (σ₁ : ℤˣ) (q : ℕ) (σ₂ : ℤˣ)
    (i : Fin q) (j : Fin p) :
    (disjointCycleUnion p σ₁ q σ₂).sign (.inr i) (.inl j) = 1 :=
  rfl

private lemma energy_block_stdCycle {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ} (hp : 2 ≤ p)
    (S : Sidigraph V) (b : V → Fin 2) (k : Fin 2) (f : Fin p → V)
    (hf : ∀ i, b (f i) = k) (hinj : Function.Injective f)
    (hsurj : ∀ x, b x = k → ∃ i, f i = x) (σ : ℤˣ)
    (hadj : ∀ i j, S.digraph.Adj (f i) (f j) ↔ (cycleDigraph p).Adj i j)
    (hsign : ∀ i j, S.sign (f i) (f j) = if i.val + 1 = p ∧ j.val = 0 then σ else 1) :
    matrixEnergy (S.adjMatrix.toSquareBlock b k) = cycleEnergy p σ := by
  classical
  let e : Fin p ≃ {x // b x = k} :=
    { toFun := fun i ↦ ⟨f i, hf i⟩
      invFun := fun ⟨x, hx⟩ ↦ (hsurj x hx).choose
      left_inv := fun i ↦ hinj (hsurj (f i) (hf i)).choose_spec
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (hsurj x hx).choose_spec }
  let C_S : Sidigraph (Fin p) :=
    { digraph := cycleDigraph p
      sign := fun i j ↦ if i.val + 1 = p ∧ j.val = 0 then σ else 1 }
  have hsub : (S.adjMatrix.toSquareBlock b k).submatrix e e = C_S.adjMatrix := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.toSquareBlock_def, Matrix.of_apply, e,
      Equiv.coe_fn_mk]
    by_cases h : (cycleDigraph p).Adj i j
    · rw [S.adjMatrix_apply_of_adj ((hadj i j).mpr h), C_S.adjMatrix_apply_of_adj h, hsign i j]
    · rw [S.adjMatrix_apply_of_not_adj (fun hs ↦ h ((hadj i j).mp hs)),
        C_S.adjMatrix_apply_of_not_adj h]
  have hprod : (∏ i : Fin p, C_S.sign i ⟨(i.val + 1) % p, Nat.mod_lt _ (by omega)⟩) = σ := by
    rw [Finset.prod_eq_single ⟨p - 1, by omega⟩]
    · simp [C_S, show p - 1 + 1 = p by omega]
    · intro i _ hne
      have hne' : i.val + 1 ≠ p := fun h ↦ hne (Fin.ext (by dsimp; omega))
      simp [C_S, hne']
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [← matrixEnergy_submatrix_equiv e, hsub, ← C_S.energy_eq_matrixEnergy,
    energy_eq_cycleEnergy_of_eq_cycleDigraph hp C_S rfl, hprod]

/-- The energy of `disjointCycleUnion p σ₁ q σ₂` (`2 ≤ p`, `2 ≤ q`) equals
`cycleEnergy p σ₁ + cycleEnergy q σ₂`. -/
theorem energy_disjointCycleUnion {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (σ₁ σ₂ : ℤˣ) :
    (disjointCycleUnion p σ₁ q σ₂).energy = cycleEnergy p σ₁ + cycleEnergy q σ₂ := by
  classical
  let S := disjointCycleUnion p σ₁ q σ₂
  let b : Fin p ⊕ Fin q → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  have hbt : S.adjMatrix.BlockTriangular b := by
    rintro (i | i) (j | j) hlt
    · exact absurd hlt (lt_irrefl _)
    · exact absurd hlt (by simp [b])
    · exact S.adjMatrix_apply_of_not_adj (fun h ↦ h)
    · exact absurd hlt (lt_irrefl _)
  have himg : Finset.univ.image b = Finset.univ := by
    ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    fin_cases a
    · exact ⟨.inl ⟨0, by omega⟩, rfl⟩
    · exact ⟨.inr ⟨0, by omega⟩, rfl⟩
  have hb0 : matrixEnergy (S.adjMatrix.toSquareBlock b 0) = cycleEnergy p σ₁ :=
    energy_block_stdCycle hp S b 0 .inl (fun _ ↦ rfl) Sum.inl_injective
      (fun x hx ↦ match x, hx with | .inl i, _ => ⟨i, rfl⟩ | .inr _, h => absurd h (by simp [b]))
      σ₁ (fun _ _ ↦ Iff.rfl) fun _ _ ↦ rfl
  have hb1 : matrixEnergy (S.adjMatrix.toSquareBlock b 1) = cycleEnergy q σ₂ :=
    energy_block_stdCycle hq S b 1 .inr (fun _ ↦ rfl) Sum.inr_injective
      (fun x hx ↦ match x, hx with | .inl _, h => absurd h (by simp [b]) | .inr j, _ => ⟨j, rfl⟩)
      σ₂ (fun _ _ ↦ Iff.rfl) fun _ _ ↦ rfl
  rw [S.energy_eq_matrixEnergy, matrixEnergy_of_blockTriangular hbt, himg, Fin.sum_univ_two,
    hb0, hb1]

/-- Directed adjacency of the canonical connected vertex-disjoint bicyclic sidigraph on `Fin n`
with cycle orders `p, q` (`2 ≤ p`, `2 ≤ q`, `p + q ≤ n`): a `p`-cycle on `{0, ..., p - 1}`, a
`q`-cycle on `{p, ..., p + q - 1}`, bridge arc `0 → p`, and if `p + q < n` an acyclic tail
`p → p + q → p + q + 1 → ... → n - 1`. -/
def disjointBicyclicAdj (n p q : ℕ) (i j : Fin n) : Prop :=
  (i.val < p ∧ j.val = (i.val + 1) % p) ∨
  (p ≤ i.val ∧ i.val < p + q ∧ j.val = p + (i.val - p + 1) % q) ∨
  (i.val = 0 ∧ j.val = p) ∨
  (p + q < n ∧ i.val = p ∧ j.val = p + q) ∨
  (p + q ≤ i.val ∧ i.val + 1 < n ∧ j.val = i.val + 1)

/-- Arc sign assignment for `disjointBicyclic`: `σ₁` on `(p - 1) → 0`, `σ₂` on
`(p + q - 1) → p`, and `1` on all other arcs. -/
def disjointBicyclicSign (p : ℕ) (σ₁ : ℤˣ) (q : ℕ) (σ₂ : ℤˣ) {n : ℕ} (i j : Fin n) : ℤˣ :=
  if i.val + 1 = p ∧ j.val = 0 then σ₁
  else if i.val + 1 = p + q ∧ j.val = p then σ₂
  else 1

/-- Canonical connected member of `\mathcal{D}_n^s` having cycle lengths `p, q` and signs
`σ₁, σ₂` (valid for `2 ≤ p`, `2 ≤ q`, `p + q ≤ n`). -/
def disjointBicyclic (n p : ℕ) (σ₁ : ℤˣ) (q : ℕ) (σ₂ : ℤˣ) : Sidigraph (Fin n) where
  digraph := ⟨disjointBicyclicAdj n p q⟩
  sign := disjointBicyclicSign p σ₁ q σ₂

/-- First canonical directed cycle `[0, 1, ..., p - 1]` inside `disjointBicyclic`. -/
def disjointBicyclicCycle₁ (n p q : ℕ) (hpq : p + q ≤ n) : List (Fin n) :=
  (List.finRange p).map fun i ↦ ⟨i.val, by have := i.isLt; omega⟩

/-- Second canonical directed cycle `[p, p + 1, ..., p + q - 1]` inside `disjointBicyclic`. -/
def disjointBicyclicCycle₂ (n p q : ℕ) (hpq : p + q ≤ n) : List (Fin n) :=
  (List.finRange q).map fun j ↦ ⟨p + j.val, by have := j.isLt; omega⟩

/-- Length of the first canonical cycle `disjointBicyclicCycle₁`. -/
@[simp]
theorem length_disjointBicyclicCycle₁ (n p q : ℕ) (hpq : p + q ≤ n) :
    (disjointBicyclicCycle₁ n p q hpq).length = p := by simp [disjointBicyclicCycle₁]

/-- Length of the second canonical cycle `disjointBicyclicCycle₂`. -/
@[simp]
theorem length_disjointBicyclicCycle₂ (n p q : ℕ) (hpq : p + q ≤ n) :
    (disjointBicyclicCycle₂ n p q hpq).length = q := by simp [disjointBicyclicCycle₂]

@[simp]
private lemma getElem_disjointBicyclicCycle₁ {n p q : ℕ} (hpq : p + q ≤ n) {i : ℕ}
    (hi : i < (disjointBicyclicCycle₁ n p q hpq).length) :
    (disjointBicyclicCycle₁ n p q hpq)[i] =
      ⟨i, by rw [length_disjointBicyclicCycle₁] at hi; omega⟩ := by
  ext; simp [disjointBicyclicCycle₁]

@[simp]
private lemma getElem_disjointBicyclicCycle₂ {n p q : ℕ} (hpq : p + q ≤ n) {j : ℕ}
    (hj : j < (disjointBicyclicCycle₂ n p q hpq).length) :
    (disjointBicyclicCycle₂ n p q hpq)[j] =
      ⟨p + j, by rw [length_disjointBicyclicCycle₂] at hj; omega⟩ := by
  ext; simp [disjointBicyclicCycle₂]

/-- Membership characterization for `disjointBicyclicCycle₁` (`x.val < p`). -/
theorem mem_disjointBicyclicCycle₁_iff {n p q : ℕ} (hpq : p + q ≤ n) (x : Fin n) :
    x ∈ disjointBicyclicCycle₁ n p q hpq ↔ x.val < p := by
  simp only [disjointBicyclicCycle₁, List.mem_map, List.mem_finRange, true_and]
  refine ⟨fun ⟨i, heq⟩ ↦ ?_, fun hx ↦ ⟨⟨x.val, hx⟩, rfl⟩⟩
  have hv := congrArg Fin.val heq; change i.val = x.val at hv; have := i.isLt; omega

/-- Membership characterization for `disjointBicyclicCycle₂` (`p ≤ x.val < p + q`). -/
theorem mem_disjointBicyclicCycle₂_iff {n p q : ℕ} (hpq : p + q ≤ n) (x : Fin n) :
    x ∈ disjointBicyclicCycle₂ n p q hpq ↔ p ≤ x.val ∧ x.val < p + q := by
  simp only [disjointBicyclicCycle₂, List.mem_map, List.mem_finRange, true_and]
  refine ⟨fun ⟨j, heq⟩ ↦ ?_, fun ⟨hx1, hx2⟩ ↦ ⟨⟨x.val - p, by omega⟩, Fin.ext (by dsimp; omega)⟩⟩
  have hv := congrArg Fin.val heq; change p + j.val = x.val at hv; have := j.isLt; omega

/-- `disjointBicyclicCycle₁` is a directed cycle in `disjointBicyclic n p σ₁ q σ₂` (`2 ≤ p`). -/
theorem isDirectedCycle_disjointBicyclicCycle₁ {n p q : ℕ} (hp : 2 ≤ p) (hpq : p + q ≤ n)
    (σ₁ σ₂ : ℤˣ) :
    (disjointBicyclic n p σ₁ q σ₂).digraph.IsDirectedCycle
      (disjointBicyclicCycle₁ n p q hpq) := by
  have hne : disjointBicyclicCycle₁ n p q hpq ≠ [] :=
    List.ne_nil_of_length_pos (by simp; omega)
  refine ⟨hne, (List.nodup_map_iff_inj_on (List.nodup_finRange p)).mpr
      fun _ _ _ _ heq ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq), ?_, ?_⟩
  · rw [List.isChain_iff_getElem]; intro i hi
    have hip : i + 1 < p := by rwa [length_disjointBicyclicCycle₁] at hi
    simp only [getElem_disjointBicyclicCycle₁, disjointBicyclic, disjointBicyclicAdj]
    exact .inl ⟨by omega, (Nat.mod_eq_of_lt hip).symm⟩
  · rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
    simp only [getElem_disjointBicyclicCycle₁, length_disjointBicyclicCycle₁,
      disjointBicyclic, disjointBicyclicAdj]
    exact .inl ⟨by omega, by rw [show p - 1 + 1 = p by omega, Nat.mod_self]⟩

/-- `disjointBicyclicCycle₂` is a directed cycle in `disjointBicyclic n p σ₁ q σ₂` (`2 ≤ q`). -/
theorem isDirectedCycle_disjointBicyclicCycle₂ {n p q : ℕ} (hq : 2 ≤ q) (hpq : p + q ≤ n)
    (σ₁ σ₂ : ℤˣ) :
    (disjointBicyclic n p σ₁ q σ₂).digraph.IsDirectedCycle
      (disjointBicyclicCycle₂ n p q hpq) := by
  have hne : disjointBicyclicCycle₂ n p q hpq ≠ [] :=
    List.ne_nil_of_length_pos (by simp; omega)
  refine ⟨hne, (List.nodup_map_iff_inj_on (List.nodup_finRange q)).mpr
      fun _ _ _ _ heq ↦ Fin.ext (by have hv := congrArg Fin.val heq; dsimp at hv; omega), ?_, ?_⟩
  · rw [List.isChain_iff_getElem]; intro i hi
    have hiq : i + 1 < q := by rwa [length_disjointBicyclicCycle₂] at hi
    simp only [getElem_disjointBicyclicCycle₂, disjointBicyclic, disjointBicyclicAdj]
    refine .inr (.inl ⟨by omega, by omega, ?_⟩)
    rw [show p + i - p + 1 = i + 1 by omega, Nat.mod_eq_of_lt hiq]
  · rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
    simp only [getElem_disjointBicyclicCycle₂, length_disjointBicyclicCycle₂,
      disjointBicyclic, disjointBicyclicAdj]
    refine .inr (.inl ⟨by omega, by omega, ?_⟩)
    rw [show p + (q - 1) - p + 1 = q by omega, Nat.mod_self, add_zero]

/-- Cycle sign of `disjointBicyclicCycle₁` in `disjointBicyclic n p σ₁ q σ₂` equals `σ₁`. -/
theorem directedCycleSign_disjointBicyclicCycle₁ {n p q : ℕ} (hp : 2 ≤ p) (hpq : p + q ≤ n)
    (σ₁ σ₂ : ℤˣ) :
    directedCycleSign (disjointBicyclic n p σ₁ q σ₂) (disjointBicyclicCycle₁ n p q hpq) = σ₁ := by
  have hlen := length_disjointBicyclicCycle₁ n p q hpq
  let lastIdx : Fin (disjointBicyclicCycle₁ n p q hpq).length := ⟨p - 1, by omega⟩
  rw [directedCycleSign_def, Finset.prod_eq_single lastIdx]
  · simp only [getElem_disjointBicyclicCycle₁, hlen, lastIdx, disjointBicyclic,
      disjointBicyclicSign]
    simp [show p - 1 + 1 = p by omega]
  · intro i _ hne
    have hilt : i.val < p := i.isLt.trans_eq hlen
    have hne' : i.val ≠ p - 1 := fun h ↦ hne (Fin.ext h)
    simp only [getElem_disjointBicyclicCycle₁, hlen, disjointBicyclic, disjointBicyclicSign]
    simp [show i.val + 1 ≠ p by omega, show i.val + 1 ≠ p + q by omega]
  · intro h; exact absurd (Finset.mem_univ lastIdx) h

/-- Cycle sign of `disjointBicyclicCycle₂` in `disjointBicyclic n p σ₁ q σ₂` equals `σ₂`. -/
theorem directedCycleSign_disjointBicyclicCycle₂ {n p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : p + q ≤ n) (σ₁ σ₂ : ℤˣ) :
    directedCycleSign (disjointBicyclic n p σ₁ q σ₂) (disjointBicyclicCycle₂ n p q hpq) = σ₂ := by
  have hlen := length_disjointBicyclicCycle₂ n p q hpq
  let lastIdx : Fin (disjointBicyclicCycle₂ n p q hpq).length := ⟨q - 1, by omega⟩
  rw [directedCycleSign_def, Finset.prod_eq_single lastIdx]
  · simp only [getElem_disjointBicyclicCycle₂, hlen, lastIdx, disjointBicyclic,
      disjointBicyclicSign]
    have h2 : p + (q - 1) + 1 = p + q := by omega
    have h3 : p + (q - 1 + 1) % q = p := by rw [show q - 1 + 1 = q by omega, Nat.mod_self, add_zero]
    simp [show q ≠ 0 by omega, show p ≠ 0 by omega, h2, h3]
  · intro i _ hne
    have hilt : i.val < q := i.isLt.trans_eq hlen
    have hne' : i.val ≠ q - 1 := fun h ↦ hne (Fin.ext h)
    simp only [getElem_disjointBicyclicCycle₂, hlen, disjointBicyclic, disjointBicyclicSign]
    simp [show p + i.val + 1 ≠ p by omega, show p + i.val + 1 ≠ p + q by omega]
  · intro h; exact absurd (Finset.mem_univ lastIdx) h

private lemma disjointBicyclic_transGen_tail_gt {n p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {σ₁ σ₂ : ℤˣ} {u w : Fin n}
    (h : TransGen (disjointBicyclic n p σ₁ q σ₂).digraph.Adj u w) (hu : p + q ≤ u.val) :
    u.val < w.val := by
  induction h with
  | single hadj => rcases hadj with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  | @tail b c _ hbc ih =>
    have hb : p + q ≤ b.val := by omega
    rcases hbc with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

private lemma disjointBicyclic_cycles_exhaust {n p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : p + q ≤ n) (σ₁ σ₂ : ℤˣ) :
    (disjointBicyclic n p σ₁ q σ₂).digraph.IsLoopless ∧
    (disjointBicyclic n p σ₁ q σ₂).digraph.toSimpleGraphInclusive.Connected ∧
    (∀ x : Fin n,
      ¬ (x ∈ disjointBicyclicCycle₁ n p q hpq ∧ x ∈ disjointBicyclicCycle₂ n p q hpq)) ∧
    ∀ C : List (Fin n), (disjointBicyclic n p σ₁ q σ₂).digraph.IsDirectedCycle C →
      C ~r disjointBicyclicCycle₁ n p q hpq ∨ C ~r disjointBicyclicCycle₂ n p q hpq := by
  let S := disjointBicyclic n p σ₁ q σ₂; let D := S.digraph
  have hloop : D.IsLoopless := fun v hadj ↦ by
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, _, h3⟩
    · by_cases hlt : v.val + 1 < p
      · rw [Nat.mod_eq_of_lt hlt] at h2; omega
      · rw [show v.val + 1 = p by omega, Nat.mod_self] at h2; omega
    · by_cases hlt : v.val - p + 1 < q
      · rw [Nat.mod_eq_of_lt hlt] at h3; omega
      · rw [show v.val - p + 1 = q by omega, Nat.mod_self] at h3; omega
    all_goals omega
  have hreach_zero : ∀ v : Fin n, ReflTransGen D.Adj ⟨0, by omega⟩ v := by
    have h1 : ∀ (k : ℕ) (hk : k < p), ReflTransGen D.Adj ⟨0, by omega⟩ ⟨k, by omega⟩ :=
      fun k hk ↦ by
        induction k with
        | zero => exact .refl
        | succ k ih =>
          refine (ih (by omega)).tail (.inl ⟨by dsimp; omega, ?_⟩)
          dsimp; exact (Nat.mod_eq_of_lt hk).symm
    have h0p : D.Adj ⟨0, by omega⟩ ⟨p, by omega⟩ := .inr (.inr (.inl ⟨rfl, rfl⟩))
    have h2 : ∀ (k : ℕ) (hk : k < q), ReflTransGen D.Adj ⟨p, by omega⟩ ⟨p + k, by omega⟩ :=
      fun k hk ↦ by
        induction k with
        | zero => exact .refl
        | succ k ih =>
          refine (ih (by omega)).tail (.inr (.inl ⟨by dsimp; omega, by dsimp; omega, ?_⟩))
          dsimp; rw [show p + k - p + 1 = k + 1 by omega, Nat.mod_eq_of_lt hk]
    have h3 : ∀ (k : ℕ) (hk : p + q + k < n),
        ReflTransGen D.Adj ⟨p, by omega⟩ ⟨p + q + k, hk⟩ := fun k hk ↦ by
      induction k with
      | zero => exact .single (.inr (.inr (.inr (.inl ⟨by omega, rfl, rfl⟩))))
      | succ k ih =>
        exact (ih (by omega)).tail
          (.inr (.inr (.inr (.inr ⟨by dsimp; omega, by dsimp; omega, rfl⟩))))
    intro v; have hv_lt := v.isLt
    by_cases hv1 : v.val < p
    · simpa using h1 v.val hv1
    · by_cases hv2 : v.val < p + q
      · have hveq : (⟨p + (v.val - p), by omega⟩ : Fin n) = v := Fin.ext (by dsimp; omega)
        exact (ReflTransGen.single h0p).trans (hveq ▸ h2 (v.val - p) (by omega))
      · have hveq : (⟨p + q + (v.val - (p + q)), by omega⟩ : Fin n) = v :=
          Fin.ext (by dsimp; omega)
        exact (ReflTransGen.single h0p).trans (hveq ▸ h3 (v.val - (p + q)) (by omega))
  have hconn : D.toSimpleGraphInclusive.Connected :=
    { preconnected := Digraph.IsQuasiStronglyConnected.preconnected ⟨⟨0, by omega⟩, hreach_zero⟩
      nonempty := ⟨⟨0, by omega⟩⟩ }
  let C₁ := disjointBicyclicCycle₁ n p q hpq; let C₂ := disjointBicyclicCycle₂ n p q hpq
  have hC₁ := isDirectedCycle_disjointBicyclicCycle₁ hp hpq σ₁ σ₂
  have hC₂ := isDirectedCycle_disjointBicyclicCycle₂ hq hpq σ₁ σ₂
  have hdisj : ∀ x : Fin n, ¬ (x ∈ C₁ ∧ x ∈ C₂) := fun x ⟨hx1, hx2⟩ ↦ by
    rw [mem_disjointBicyclicCycle₁_iff] at hx1; rw [mem_disjointBicyclicCycle₂_iff] at hx2; omega
  refine ⟨hloop, hconn, hdisj, fun C hC ↦ ?_⟩
  have hnot_tail : ∀ v ∈ C, v.val < p + q := fun v hv ↦ by
    by_contra hge
    exact lt_irrefl v.val (disjointBicyclic_transGen_tail_gt hp hq
      (isDirectedCycle_transGen_self hC hv) (by omega))
  have hstay2 : ∀ {a b : Fin n}, ReflTransGen D.Adj a b → p ≤ a.val → b.val < p + q →
      p ≤ b.val := fun hab ↦
    ReflTransGen.head_induction_on hab (fun ha _ ↦ ha) fun {x y} hxy hyb ih hx hb ↦ by
      have hy_lt : y.val < p + q := by
        by_contra hy_ge
        rcases reflTransGen_iff_eq_or_transGen.mp hyb with rfl | hyb'
        · omega
        · exact absurd (disjointBicyclic_transGen_tail_gt hp hq hyb' (by omega)) (by omega)
      have hy_ge : p ≤ y.val := by
        rcases hxy with ⟨h1, _⟩ | ⟨_, _, h3⟩ | ⟨h1, _⟩ | ⟨_, _, h2⟩ | ⟨h1, _⟩ <;> omega
      exact ih hy_ge hb
  by_cases hhas2 : ∃ v ∈ C, p ≤ v.val
  · right; obtain ⟨v₀, hv₀, hv₀_ge⟩ := hhas2
    have hsub2 : ∀ w ∈ C, w ∈ C₂ := fun w hw ↦ (mem_disjointBicyclicCycle₂_iff hpq w).mpr
      ⟨hstay2 (isDirectedCycle_reflTransGen_mem hC hv₀ hw) hv₀_ge (hnot_tail w hw), hnot_tail w hw⟩
    let f₂ : Fin n → Fin n := fun x ↦ ⟨p + (x.val - p + 1) % q,
      by have hmod := Nat.mod_lt (x.val - p + 1) (show 0 < q by omega); omega⟩
    refine isRotated_of_cycle_succ hC₂.ne_nil hC₂.nodup hC.ne_nil hC.nodup hsub2 f₂ ?_ ?_
    · intro i; have hi : i.val < q := i.isLt.trans_eq (length_disjointBicyclicCycle₂ n p q hpq)
      simp only [getElem_disjointBicyclicCycle₂, length_disjointBicyclicCycle₂]
      ext; dsimp only [f₂]; rw [show p + i.val - p + 1 = i.val + 1 by omega]
    · intro i; have hadj := isDirectedCycle_adj_getElem hC i
      have hi2 := (mem_disjointBicyclicCycle₂_iff hpq _).mp (hsub2 _ (List.getElem_mem i.isLt))
      have hnext2 := (mem_disjointBicyclicCycle₂_iff hpq _).mp
        (hsub2 _ (List.getElem_mem (Nat.mod_lt (i.val + 1) i.pos)))
      ext; rcases hadj with ⟨h1, _⟩ | ⟨_, _, h3⟩ | ⟨h1, _⟩ | ⟨_, _, h2⟩ | ⟨h1, _⟩ <;>
        first | exact h3 | omega
  · left
    have hsub1 : ∀ w ∈ C, w ∈ C₁ := fun w hw ↦ (mem_disjointBicyclicCycle₁_iff hpq w).mpr <| by
      by_contra hge; exact hhas2 ⟨w, hw, by omega⟩
    let f₁ : Fin n → Fin n := fun x ↦
      ⟨(x.val + 1) % p, by have hmod := Nat.mod_lt (x.val + 1) (show 0 < p by omega); omega⟩
    refine isRotated_of_cycle_succ hC₁.ne_nil hC₁.nodup hC.ne_nil hC.nodup hsub1 f₁ ?_ ?_
    · intro i; have hi : i.val < p := i.isLt.trans_eq (length_disjointBicyclicCycle₁ n p q hpq)
      simp only [getElem_disjointBicyclicCycle₁, length_disjointBicyclicCycle₁]; ext; rfl
    · intro i; have hadj := isDirectedCycle_adj_getElem hC i
      have hi1 := (mem_disjointBicyclicCycle₁_iff hpq _).mp (hsub1 _ (List.getElem_mem i.isLt))
      have hnext1 := (mem_disjointBicyclicCycle₁_iff hpq _).mp
        (hsub1 _ (List.getElem_mem (Nat.mod_lt (i.val + 1) i.pos)))
      ext; rcases hadj with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩ <;>
        first | exact h2 | omega

/-- The canonical `disjointBicyclic n p σ₁ q σ₂` (`2 ≤ p`, `2 ≤ q`, `p + q ≤ n`) is vertex-disjoint
bicyclic. -/
theorem isVertexDisjointBicyclic_disjointBicyclic {n p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : p + q ≤ n) (σ₁ σ₂ : ℤˣ) :
    IsVertexDisjointBicyclic (disjointBicyclic n p σ₁ q σ₂) := by
  obtain ⟨hloop, hconn, hdisj, hexh⟩ := disjointBicyclic_cycles_exhaust hp hq hpq σ₁ σ₂
  exact ⟨hloop, hconn, disjointBicyclicCycle₁ n p q hpq, disjointBicyclicCycle₂ n p q hpq,
    isDirectedCycle_disjointBicyclicCycle₁ hp hpq σ₁ σ₂,
    isDirectedCycle_disjointBicyclicCycle₂ hq hpq σ₁ σ₂, hdisj, hexh⟩

/-- For even `p, q ≥ 2` with `p + q ≤ n`, `disjointBicyclic n p σ₁ q σ₂` is `IsEvenBicyclic`. -/
theorem isEvenBicyclic_disjointBicyclic {n p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : p + q ≤ n) (hep : Even p) (heq : Even q) (σ₁ σ₂ : ℤˣ) :
    IsEvenBicyclic (disjointBicyclic n p σ₁ q σ₂) := by
  refine ⟨isVertexDisjointBicyclic_disjointBicyclic hp hq hpq σ₁ σ₂, fun C hC ↦ ?_⟩
  rcases (disjointBicyclic_cycles_exhaust hp hq hpq σ₁ σ₂).2.2.2 C hC with h | h
  · simpa [h.perm.length_eq] using hep
  · simpa [h.perm.length_eq] using heq

/-- For odd `p, q ≥ 3` with `p + q ≤ n`, `disjointBicyclic n p σ₁ q σ₂` is `IsOddBicyclic`. -/
theorem isOddBicyclic_disjointBicyclic {n p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    (hpq : p + q ≤ n) (hop : Odd p) (hoq : Odd q) (σ₁ σ₂ : ℤˣ) :
    IsOddBicyclic (disjointBicyclic n p σ₁ q σ₂) := by
  have hp2 : 2 ≤ p := by omega
  have hq2 : 2 ≤ q := by omega
  refine ⟨isVertexDisjointBicyclic_disjointBicyclic hp2 hq2 hpq σ₁ σ₂, fun C hC ↦ ?_⟩
  rcases (disjointBicyclic_cycles_exhaust hp2 hq2 hpq σ₁ σ₂).2.2.2 C hC with h | h
  · simpa [h.perm.length_eq] using hop
  · simpa [h.perm.length_eq] using hoq

/-- For even `p ≥ 2` and odd `q ≥ 3` with `p + q ≤ n`, `disjointBicyclic n p σ₁ q σ₂` is
`IsMixedBicyclic`. -/
theorem isMixedBicyclic_disjointBicyclic {n p q : ℕ} (hp : 2 ≤ p) (hq : 3 ≤ q)
    (hpq : p + q ≤ n) (hep : Even p) (hoq : Odd q) (σ₁ σ₂ : ℤˣ) :
    IsMixedBicyclic (disjointBicyclic n p σ₁ q σ₂) :=
  ⟨isVertexDisjointBicyclic_disjointBicyclic hp (by omega) hpq σ₁ σ₂,
    ⟨_, isDirectedCycle_disjointBicyclicCycle₁ hp hpq σ₁ σ₂, by simpa using hep⟩,
    ⟨_, isDirectedCycle_disjointBicyclicCycle₂ (by omega) hpq σ₁ σ₂, by simpa using hoq⟩⟩

end CanonicalModels

/-! ### Structure Theorem for Vertex-Disjoint Bicyclic Sidigraphs -/

section StructureTheorem

private noncomputable def cycleIndexEquiv {V : Type*} (C : List V) (hnd : C.Nodup) :
    Fin C.length ≃ {x : V // x ∈ C} :=
  Equiv.ofBijective (fun i ↦ ⟨C[i.val], List.getElem_mem i.isLt⟩)
    ⟨fun _ _ hij ↦ Fin.ext (hnd.getElem_inj_iff.mp (congrArg Subtype.val hij)),
     fun ⟨_, hx⟩ ↦ let ⟨i, hi, hix⟩ := List.getElem_of_mem hx; ⟨⟨i, hi⟩, Subtype.ext hix⟩⟩

private lemma path_head_eq {V : Type*} {D : Digraph V} {P : List V} {u v : V}
    (hP : D.IsDirectedPathFromTo P u v) : P.head hP.isDirectedPath.ne_nil = u := by
  have h := hP.head?_eq; rw [List.head?_eq_some_head hP.isDirectedPath.ne_nil] at h
  exact Option.some.inj h

private lemma path_getLast_eq {V : Type*} {D : Digraph V} {P : List V} {u v : V}
    (hP : D.IsDirectedPathFromTo P u v) : P.getLast hP.isDirectedPath.ne_nil = v := by
  have h := hP.getLast?_eq; rw [List.getLast?_eq_some_getLast hP.isDirectedPath.ne_nil] at h
  exact Option.some.inj h

private lemma cycle_no_chord_of_subset {V : Type*} {D : Digraph V} (hloop : D.IsLoopless)
    {C : List V} (hC : D.IsDirectedCycle C)
    (honly : ∀ C' : List V, D.IsDirectedCycle C' → (∀ x ∈ C', x ∈ C) → C' ~r C)
    {i j : Fin C.length} (hadj : D.Adj C[i.val] C[j.val]) :
    (i.val + 1) % C.length = j.val := by
  have h2 : 2 ≤ C.length := hC.two_le_length_of_isLoopless hloop
  let R := C.rotate j.val
  have hR : D.IsDirectedCycle R := hC.rotate j.val
  have hRhead : R.head? = some C[j.val] := by
    rw [List.head?_rotate j.isLt, List.getElem?_eq_getElem j.isLt]
  have hiR : C[i.val] ∈ R := List.mem_rotate.mpr (List.getElem_mem i.isLt)
  obtain ⟨R₁, R₂, hReq⟩ := List.append_of_mem hiR
  let P := R₁ ++ [C[i.val]]
  have hRsplit : R = P ++ R₂ := by simp [P, hReq]
  have hPne : P ≠ [] := List.append_ne_nil_of_right_ne_nil R₁ (List.cons_ne_nil _ [])
  have hPhead_eq : P.head hPne = C[j.val] := by
    have h1 : (P ++ R₂).head? = P.head? := List.head?_append_of_ne_nil P hPne
    rw [← hRsplit, hRhead, List.head?_eq_some_head hPne] at h1; exact (Option.some.inj h1).symm
  have hP : D.IsDirectedCycle P :=
    ⟨hPne, hR.nodup.sublist (hRsplit ▸ List.prefix_append P R₂).sublist,
     (List.isChain_append.mp (hRsplit ▸ hR.isChain)).1,
     by rw [show P.getLast hPne = C[i.val] by simp [P], hPhead_eq]; exact hadj⟩
  have hPC : ∀ x ∈ P, x ∈ C := fun x hx ↦
    List.mem_rotate.mp (hRsplit ▸ List.mem_append_left R₂ hx)
  have hlen_eq : P.length = R.length :=
    (honly P hP hPC).perm.length_eq.trans (List.length_rotate C j.val).symm
  have hR2_nil : R₂ = [] := List.eq_nil_of_length_eq_zero <| by
    have hsum : R.length = P.length + R₂.length := by rw [hRsplit, List.length_append]
    omega
  have hRlast_eq : R.getLast hR.ne_nil = C[i.val] := by
    simpa [show R = P by rw [hRsplit, hR2_nil, List.append_nil]] using
      (by simp [P] : P.getLast hPne = C[i.val])
  have hRlen : R.length = C.length := List.length_rotate C j.val
  have hRlast_get : R.getLast hR.ne_nil =
      C[(C.length - 1 + j.val) % C.length]'(Nat.mod_lt _ (by omega)) := by
    rw [List.getLast_eq_getElem]
    have hidx : R.length - 1 < (C.rotate j.val).length := by rw [hRlen]; omega
    calc R[R.length - 1]
        = C[(R.length - 1 + j.val) % C.length]'(Nat.mod_lt _ (by omega)) :=
          List.getElem_rotate C j.val _ hidx
      _ = C[(C.length - 1 + j.val) % C.length]'(Nat.mod_lt _ (by omega)) := by
          congr 1; rw [hRlen]
  have hi_eq : (C.length - 1 + j.val) % C.length = i.val :=
    hC.nodup.getElem_inj_iff.mp (hRlast_get.symm.trans hRlast_eq)
  calc (i.val + 1) % C.length
      = ((C.length - 1 + j.val) % C.length + 1) % C.length := by rw [hi_eq]
    _ = ((C.length - 1 + j.val) + 1) % C.length := by simp only [Nat.mod_add_mod]
    _ = (C.length + j.val) % C.length := by congr 1; omega
    _ = j.val := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]

private lemma scc_subset_cycle_of_exhaust {V : Type*} {D : Digraph V} {C₁ C₂ : List V}
    (hC₁ : D.IsDirectedCycle C₁) (hdisj : ∀ x, ¬ (x ∈ C₁ ∧ x ∈ C₂))
    (hexh : ∀ C : List V, D.IsDirectedCycle C → C ~r C₁ ∨ C ~r C₂)
    {u w : V} (hu : u ∈ C₁) (huw : ReflTransGen D.Adj u w) (hwu : ReflTransGen D.Adj w u) :
    w ∈ C₁ := by
  by_contra hw_not
  classical
  have hleave : ∃ a ∈ C₁, ∃ x₁ : V, x₁ ∉ C₁ ∧ D.Adj a x₁ ∧ ReflTransGen D.Adj x₁ w := by
    have haux : ∀ {z : V}, ReflTransGen D.Adj z w → z ∈ C₁ →
        ∃ a ∈ C₁, ∃ x₁ : V, x₁ ∉ C₁ ∧ D.Adj a x₁ ∧ ReflTransGen D.Adj x₁ w := fun hzw ↦
      ReflTransGen.head_induction_on hzw (fun hz ↦ absurd hz hw_not) fun {z' y} hzy hyw ih hz' ↦
        if hy : y ∈ C₁ then ih hy else ⟨z', hz', y, hy, hzy, hyw⟩
    exact haux huw hu
  obtain ⟨a, ha, x₁, hx₁, hax₁, hx₁w⟩ := hleave
  have henter : ∃ (y : V) (hy : y ∉ C₁) (b : V), b ∈ C₁ ∧
      ReflTransGen (D.induce {v | v ∉ C₁}).Adj ⟨x₁, hx₁⟩ ⟨y, hy⟩ ∧ D.Adj y b := by
    have haux : ∀ {z : V}, ReflTransGen D.Adj z u → (hz : z ∉ C₁) →
        ∃ (y : V) (hy : y ∉ C₁) (b : V), b ∈ C₁ ∧
          ReflTransGen (D.induce {v | v ∉ C₁}).Adj ⟨z, hz⟩ ⟨y, hy⟩ ∧ D.Adj y b := fun hzu ↦
      ReflTransGen.head_induction_on hzu (fun hz ↦ absurd hu hz) fun {c d} hcd _ ih hc ↦
        if hd : d ∈ C₁ then ⟨c, hc, d, hd, .refl, hcd⟩
        else let ⟨y, hy, b, hb, hcy, hyb⟩ := ih hd
          ⟨y, hy, b, hb, ReflTransGen.head (Digraph.induce_adj.mpr hcd) hcy, hyb⟩
    exact haux (hx₁w.trans hwu) hx₁
  obtain ⟨y, hy, b, hb, hx₁y, hyb⟩ := henter
  obtain ⟨Q₀, hQ₀⟩ := Digraph.reflTransGen_iff_exists_isDirectedPathFromTo.mp hx₁y
  let Q := Q₀.map Subtype.val
  have hQp : D.IsDirectedPath Q := hQ₀.isDirectedPath.map_subtypeVal
  have hQ_head : Q.head? = some x₁ := by rw [List.head?_map, hQ₀.head?_eq]; rfl
  have hQ_not : ∀ z ∈ Q, z ∉ C₁ := fun z hz ↦
    let ⟨⟨_, hz'⟩, _, heq⟩ := List.mem_map.mp hz; heq ▸ hz'
  obtain ⟨P, hP, hP_mem⟩ := isDirectedCycle_exists_path_mem hC₁ hb ha
  let C' := P ++ Q
  have hC'ne : C' ≠ [] := List.append_ne_nil_of_left_ne_nil hP.isDirectedPath.ne_nil Q
  have hC'nd : C'.Nodup := List.nodup_append.mpr
    ⟨hP.isDirectedPath.nodup, hQp.nodup, fun z hzP z' hzQ heq ↦ hQ_not z' hzQ (heq ▸ hP_mem z hzP)⟩
  have hC'chain : C'.IsChain D.Adj := List.isChain_append.mpr
    ⟨hP.isDirectedPath.isChain, hQp.isChain, fun z₁ hz₁ z₂ hz₂ ↦ by
      have hz1 : a = z₁ := by simpa [hP.getLast?_eq] using hz₁
      have hz2 : x₁ = z₂ := by simpa [hQ_head] using hz₂
      exact hz1 ▸ hz2 ▸ hax₁⟩
  have hC'close : D.Adj (C'.getLast hC'ne) (C'.head hC'ne) := by
    have hl : C'.getLast hC'ne = y := by
      rw [List.getLast_append_of_ne_nil _ hQp.ne_nil]
      have h : Q.getLast? = some y := by rw [List.getLast?_map, hQ₀.getLast?_eq]; rfl
      rw [List.getLast?_eq_some_getLast hQp.ne_nil] at h; exact Option.some.inj h
    rw [hl, List.head_append_of_ne_nil hP.isDirectedPath.ne_nil, path_head_eq hP]; exact hyb
  rcases hexh C' ⟨hC'ne, hC'nd, hC'chain, hC'close⟩ with hr1 | hr2
  · exact hx₁ (hr1.mem_iff.mp (List.mem_append_right P (List.mem_of_head? hQ_head)))
  · exact hdisj a
      ⟨ha, hr2.mem_iff.mp (List.mem_append_left Q (List.mem_of_getLast? hP.getLast?_eq))⟩

private lemma singleton_scc_outside_cycles {V : Type*} {D : Digraph V}
    {C₁ C₂ : List V} (hexh : ∀ C : List V, D.IsDirectedCycle C → C ~r C₁ ∨ C ~r C₂)
    {u : V} (hu1 : u ∉ C₁) (hu2 : u ∉ C₂) :
    Subsingleton {x : V // D.toSCC x = D.toSCC u} := by
  have hsub : ∀ z : V, D.toSCC z = D.toSCC u → z = u := fun z hz ↦ by
    by_contra hzu
    have hrt := Digraph.toSCC_eq_iff.mp hz
    have hzu' : TransGen D.Adj z u :=
      (reflTransGen_iff_eq_or_transGen.mp hrt.1).resolve_left (Ne.symm hzu)
    have huz' : TransGen D.Adj u z := (reflTransGen_iff_eq_or_transGen.mp hrt.2).resolve_left hzu
    obtain ⟨w, huw, hwu⟩ := TransGen.head'_iff.mp (huz'.trans hzu')
    obtain ⟨P, hP⟩ := Digraph.reflTransGen_iff_exists_isDirectedPathFromTo.mp hwu
    have hPcyc : D.IsDirectedCycle P :=
      ⟨hP.isDirectedPath.ne_nil, hP.isDirectedPath.nodup, hP.isDirectedPath.isChain,
        by rw [path_getLast_eq hP, path_head_eq hP]; exact huw⟩
    rcases hexh P hPcyc with hr1 | hr2
    · exact hu1 (hr1.mem_iff.mp (List.mem_of_getLast? hP.getLast?_eq))
    · exact hu2 (hr2.mem_iff.mp (List.mem_of_getLast? hP.getLast?_eq))
  exact ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ((hsub x hx).trans (hsub y hy).symm)⟩

private lemma scc_carrier_eq_cycle_mem {V : Type*} {D : Digraph V} {C₁ C₂ : List V}
    (hC₁ : D.IsDirectedCycle C₁) (hdisj : ∀ x, ¬ (x ∈ C₁ ∧ x ∈ C₂))
    (hexh : ∀ C : List V, D.IsDirectedCycle C → C ~r C₁ ∨ C ~r C₂) :
    (D.toSCC (C₁.head hC₁.ne_nil)).carrier = {x : V | x ∈ C₁} := by
  have hv₁ : C₁.head hC₁.ne_nil ∈ C₁ := List.head_mem hC₁.ne_nil
  ext w; rw [Digraph.SCC.mem_carrier]
  exact ⟨fun hw ↦ let hrt := Digraph.toSCC_eq_iff.mp hw
    scc_subset_cycle_of_exhaust hC₁ hdisj hexh hv₁ hrt.2 hrt.1,
    fun hw ↦ Digraph.toSCC_eq_iff.mpr
      ⟨isDirectedCycle_reflTransGen_mem hC₁ hw hv₁,
        isDirectedCycle_reflTransGen_mem hC₁ hv₁ hw⟩⟩

private lemma cycle_only_of_exhaust {V : Type*} {D : Digraph V} {C₁ C₂ : List V}
    (hdisj : ∀ x, ¬ (x ∈ C₁ ∧ x ∈ C₂))
    (hexh : ∀ C : List V, D.IsDirectedCycle C → C ~r C₁ ∨ C ~r C₂) :
    ∀ C' : List V, D.IsDirectedCycle C' → (∀ x ∈ C', x ∈ C₁) → C' ~r C₁ := fun C' hC' hsub ↦ by
  rcases hexh C' hC' with hr1 | hr2
  · exact hr1
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil C' hC'.ne_nil
    exact absurd ⟨hsub x hx, hr2.mem_iff.mp hx⟩ (hdisj x)

private lemma energy_induce_cycle_scc {V : Type*} {S : Sidigraph V}
    (hloop : S.digraph.IsLoopless) {C : List V} (hC : S.digraph.IsDirectedCycle C)
    (honly : ∀ C' : List V, S.digraph.IsDirectedCycle C' → (∀ x ∈ C', x ∈ C) → C' ~r C)
    {Q : S.SCC} (hcar : Q.carrier = {x : V | x ∈ C}) [Fintype Q.carrier] :
    (S.induce Q.carrier).energy = cycleEnergy C.length (directedCycleSign S C) := by
  have h2 : 2 ≤ C.length := hC.two_le_length_of_isLoopless hloop
  let e₀ : Q.carrier ≃ {x : V // x ∈ C} :=
    { toFun := fun x ↦ ⟨x.1, (Set.ext_iff.mp hcar x.1).mp x.2⟩
      invFun := fun x ↦ ⟨x.1, (Set.ext_iff.mp hcar x.1).mpr x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let e : Q.carrier ≃ Fin C.length := e₀.trans (cycleIndexEquiv C hC.nodup).symm
  have hsymm : ∀ i : Fin C.length, (e.symm i).1 = C[i.val] := fun _ ↦ rfl
  have hadj : ∀ x y : Q.carrier,
      (S.induce Q.carrier).digraph.Adj x y ↔ (cycleDigraph C.length).Adj (e x) (e y) := by
    intro x y; obtain ⟨i, rfl⟩ := e.symm.surjective x; obtain ⟨j, rfl⟩ := e.symm.surjective y
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, S.induce_adj, cycleDigraph_adj,
      hsymm i, hsymm j]
    refine ⟨fun h ↦ cycle_no_chord_of_subset hloop hC honly h, fun hij ↦ ?_⟩
    rw [show j = ⟨(i.val + 1) % C.length, Nat.mod_lt _ i.pos⟩ from Fin.ext hij.symm]
    exact isDirectedCycle_adj_getElem hC i
  have hsign : (∏ i : Fin C.length, (S.induce Q.carrier).sign (e.symm i)
        (e.symm ⟨(i.val + 1) % C.length, Nat.mod_lt _ i.pos⟩)) = directedCycleSign S C :=
    Finset.prod_congr rfl fun i _ ↦ by simp only [Sidigraph.induce_def, hsymm]
  rw [energy_eq_cycleEnergy_of_iso_cycleDigraph h2 (S.induce Q.carrier) e hadj, hsign]

/-- **Strong-component energy formula for two disjoint cycles exhausting all cycles**:
given a loopless finite sidigraph `S` whose directed cycles are up to rotation precisely two
vertex-disjoint cycles `C₁` and `C₂`, we have `2 ≤ C₁.length`, `2 ≤ C₂.length`,
`C₁.length + C₂.length ≤ Fintype.card V`, and
`S.energy = cycleEnergy C₁.length (directedCycleSign S C₁) +
cycleEnergy C₂.length (directedCycleSign S C₂)`. -/
theorem energy_eq_add_of_two_disjoint_cycles {V : Type*} [Fintype V] {S : Sidigraph V}
    (hloop : S.digraph.IsLoopless) {C₁ C₂ : List V}
    (hC₁ : S.digraph.IsDirectedCycle C₁) (hC₂ : S.digraph.IsDirectedCycle C₂)
    (hdisj : ∀ x, ¬ (x ∈ C₁ ∧ x ∈ C₂))
    (hexh : ∀ C : List V, S.digraph.IsDirectedCycle C → C ~r C₁ ∨ C ~r C₂) :
    2 ≤ C₁.length ∧ 2 ≤ C₂.length ∧ C₁.length + C₂.length ≤ Fintype.card V ∧
      S.energy =
        cycleEnergy C₁.length (directedCycleSign S C₁) +
          cycleEnergy C₂.length (directedCycleSign S C₂) := by
  classical
  let _ : Fintype S.SCC := Fintype.ofFinite S.SCC
  have hsum_le : C₁.length + C₂.length ≤ Fintype.card V := by
    have hnd : (C₁ ++ C₂).Nodup := List.nodup_append.mpr
      ⟨hC₁.nodup, hC₂.nodup, fun x hx1 y hy2 heq ↦ hdisj x ⟨hx1, heq ▸ hy2⟩⟩
    simpa [List.length_append] using hnd.length_le_card
  let Q₁ : S.SCC := S.toSCC (C₁.head hC₁.ne_nil)
  let Q₂ : S.SCC := S.toSCC (C₂.head hC₂.ne_nil)
  have hcar₁ : Q₁.carrier = {x : V | x ∈ C₁} := scc_carrier_eq_cycle_mem hC₁ hdisj hexh
  have hcar₂ : Q₂.carrier = {x : V | x ∈ C₂} := scc_carrier_eq_cycle_mem hC₂
    (fun x ⟨h2, h1⟩ ↦ hdisj x ⟨h1, h2⟩) (fun C hC ↦ (hexh C hC).symm)
  have hQne : Q₁ ≠ Q₂ := fun heq ↦ by
    have hv₂ : C₂.head hC₂.ne_nil ∈ Q₁.carrier := by rw [Sidigraph.SCC.mem_carrier, heq]
    rw [hcar₁] at hv₂; exact hdisj _ ⟨hv₂, List.head_mem hC₂.ne_nil⟩
  have hzero : ∀ Q : S.SCC, Q ≠ Q₁ → Q ≠ Q₂ → (S.induce Q.carrier).energy = 0 := by
    intro Q hne1 hne2; obtain ⟨u, hu⟩ := S.digraph.toSCC_surjective Q
    change S.toSCC u = Q at hu
    have hu1 : u ∉ C₁ := fun hc1 ↦
      hne1 (hu.symm.trans (by rw [← Sidigraph.SCC.mem_carrier, hcar₁]; exact hc1))
    have hu2 : u ∉ C₂ := fun hc2 ↦
      hne2 (hu.symm.trans (by rw [← Sidigraph.SCC.mem_carrier, hcar₂]; exact hc2))
    have hsub_u : Subsingleton Q.carrier := by
      have heq_set : Q.carrier = {x : V | S.digraph.toSCC x = S.digraph.toSCC u} := by
        ext x; simp only [Sidigraph.SCC.mem_carrier, Set.mem_ofPred_eq]
        change S.toSCC x = Q ↔ S.toSCC x = S.toSCC u; rw [hu]
      rw [heq_set]; exact singleton_scc_outside_cycles hexh hu1 hu2
    exact Sidigraph.energy_eq_zero_of_subsingleton (S.induce Q.carrier)
      fun v hv ↦ hloop v.1 ((S.induce_adj Q.carrier v v).mp hv)
  refine ⟨hC₁.two_le_length_of_isLoopless hloop, hC₂.two_le_length_of_isLoopless hloop, hsum_le, ?_⟩
  rw [S.energy_eq_sum_scc, Finset.sum_eq_add_of_mem Q₁ Q₂ (Finset.mem_univ _) (Finset.mem_univ _)
      hQne (fun Q _ h ↦ hzero Q h.1 h.2),
    energy_induce_cycle_scc hloop hC₁ (cycle_only_of_exhaust hdisj hexh) hcar₁,
    energy_induce_cycle_scc hloop hC₂
      (cycle_only_of_exhaust (fun x ⟨h2, h1⟩ ↦ hdisj x ⟨h1, h2⟩) fun C hC ↦ (hexh C hC).symm)
      hcar₂]

/-- **Structure theorem for vertex-disjoint bicyclic sidigraphs**:
every finite `IsVertexDisjointBicyclic S` admits vertex-disjoint directed cycles `C₁, C₂` of
lengths `≥ 2` summing to at most `Fintype.card V` such that
`S.energy = cycleEnergy C₁.length (directedCycleSign S C₁) +
cycleEnergy C₂.length (directedCycleSign S C₂)`. -/
theorem IsVertexDisjointBicyclic.energy_eq_add {V : Type*} [Fintype V] {S : Sidigraph V}
    (hS : IsVertexDisjointBicyclic S) :
    ∃ C₁ C₂ : List V,
      S.digraph.IsDirectedCycle C₁ ∧ S.digraph.IsDirectedCycle C₂ ∧
      (∀ x, ¬ (x ∈ C₁ ∧ x ∈ C₂)) ∧
      2 ≤ C₁.length ∧ 2 ≤ C₂.length ∧ C₁.length + C₂.length ≤ Fintype.card V ∧
      S.energy =
        cycleEnergy C₁.length (directedCycleSign S C₁) +
          cycleEnergy C₂.length (directedCycleSign S C₂) := by
  rcases hS with ⟨hloop, _, C₁, C₂, hC₁, hC₂, hdisj, hexh⟩
  obtain ⟨hp, hq, hpq, he⟩ := energy_eq_add_of_two_disjoint_cycles hloop hC₁ hC₂ hdisj hexh
  exact ⟨C₁, C₂, hC₁, hC₂, hdisj, hp, hq, hpq, he⟩

/-- Existential cycle-parameter energy decomposition for any finite `IsVertexDisjointBicyclic S`. -/
theorem IsVertexDisjointBicyclic.exists_cycle_lengths_signs_energy_eq {V : Type*} [Fintype V]
    {S : Sidigraph V} (hS : IsVertexDisjointBicyclic S) :
    ∃ p q : ℕ, ∃ σ₁ σ₂ : ℤˣ,
      2 ≤ p ∧ 2 ≤ q ∧ p + q ≤ Fintype.card V ∧
        S.energy = cycleEnergy p σ₁ + cycleEnergy q σ₂ :=
  let ⟨C₁, C₂, _, _, _, hp, hq, hpq, he⟩ := hS.energy_eq_add
  ⟨C₁.length, C₂.length, directedCycleSign S C₁, directedCycleSign S C₂, hp, hq, hpq, he⟩

/-- Existential cycle-parameter energy decomposition for any finite `IsEvenBicyclic S`. -/
theorem IsEvenBicyclic.exists_cycle_lengths_signs_energy_eq {V : Type*} [Fintype V]
    {S : Sidigraph V} (hS : IsEvenBicyclic S) :
    ∃ p q : ℕ, ∃ σ₁ σ₂ : ℤˣ,
      2 ≤ p ∧ 2 ≤ q ∧ Even p ∧ Even q ∧ p + q ≤ Fintype.card V ∧
        S.energy = cycleEnergy p σ₁ + cycleEnergy q σ₂ :=
  let ⟨C₁, C₂, hC₁, hC₂, _, hp, hq, hpq, he⟩ := hS.1.energy_eq_add
  ⟨C₁.length, C₂.length, directedCycleSign S C₁, directedCycleSign S C₂,
    hp, hq, hS.2 C₁ hC₁, hS.2 C₂ hC₂, hpq, he⟩

/-- Existential cycle-parameter energy decomposition for any finite `IsOddBicyclic S`. -/
theorem IsOddBicyclic.exists_cycle_lengths_signs_energy_eq {V : Type*} [Fintype V]
    {S : Sidigraph V} (hS : IsOddBicyclic S) :
    ∃ p q : ℕ, ∃ σ₁ σ₂ : ℤˣ,
      3 ≤ p ∧ 3 ≤ q ∧ Odd p ∧ Odd q ∧ p + q ≤ Fintype.card V ∧
        S.energy = cycleEnergy p σ₁ + cycleEnergy q σ₂ :=
  let ⟨C₁, C₂, hC₁, hC₂, _, _, _, hpq, he⟩ := hS.1.energy_eq_add
  let ho₁ := hS.2 C₁ hC₁; let ho₂ := hS.2 C₂ hC₂
  ⟨C₁.length, C₂.length, directedCycleSign S C₁, directedCycleSign S C₂,
    by obtain ⟨k, hk⟩ := ho₁; omega, by obtain ⟨k, hk⟩ := ho₂; omega, ho₁, ho₂, hpq, he⟩

/-- Existential cycle-parameter energy decomposition for any finite `IsMixedBicyclic S`, ordered
so that the first cycle has even length `p ≥ 2` and the second has odd length `q ≥ 3`. -/
theorem IsMixedBicyclic.exists_cycle_lengths_signs_energy_eq {V : Type*} [Fintype V]
    {S : Sidigraph V} (hS : IsMixedBicyclic S) :
    ∃ p q : ℕ, ∃ σ₁ σ₂ : ℤˣ,
      2 ≤ p ∧ 3 ≤ q ∧ Even p ∧ Odd q ∧ p + q ≤ Fintype.card V ∧
        S.energy = cycleEnergy p σ₁ + cycleEnergy q σ₂ :=
  let ⟨hl, _, C₁, C₂, hC₁, hC₂, he₁, ho₂, hdisj, hexh⟩ := isMixedBicyclic_iff_exists.mp hS
  let ⟨hp, _, hpq, he⟩ := energy_eq_add_of_two_disjoint_cycles hl hC₁ hC₂ hdisj hexh
  ⟨C₁.length, C₂.length, directedCycleSign S C₁, directedCycleSign S C₂,
    hp, by obtain ⟨k, hk⟩ := ho₂; omega, he₁, ho₂, hpq, he⟩

/-- Energy of the canonical connected bicyclic sidigraph `disjointBicyclic n p σ₁ q σ₂`. -/
theorem energy_disjointBicyclic {n p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p + q ≤ n)
    (σ₁ σ₂ : ℤˣ) :
    (disjointBicyclic n p σ₁ q σ₂).energy = cycleEnergy p σ₁ + cycleEnergy q σ₂ := by
  obtain ⟨hloop, _, hdisj, hexh⟩ := disjointBicyclic_cycles_exhaust hp hq hpq σ₁ σ₂
  obtain ⟨-, -, -, he⟩ := energy_eq_add_of_two_disjoint_cycles hloop
    (isDirectedCycle_disjointBicyclicCycle₁ hp hpq σ₁ σ₂)
    (isDirectedCycle_disjointBicyclicCycle₂ hq hpq σ₁ σ₂) hdisj hexh
  simpa [length_disjointBicyclicCycle₁, length_disjointBicyclicCycle₂,
    directedCycleSign_disjointBicyclicCycle₁ hp hpq σ₁ σ₂,
    directedCycleSign_disjointBicyclicCycle₂ hp hq hpq σ₁ σ₂] using he

end StructureTheorem

/-! ### Non-Vacuity Witnesses on `Fin 4`, `Fin 5`, `Fin 6`, and `Fin 7` -/

section Witnesses

/-- Non-vacuity witness on `Fin 4`: `disjointBicyclic 4 2 1 2 1` is `IsEvenBicyclic` with energy
`4`. -/
theorem witness_even_fin4 :
    IsEvenBicyclic (disjointBicyclic 4 2 1 2 1) ∧
      (disjointBicyclic 4 2 1 2 1).energy = 4 :=
  ⟨isEvenBicyclic_disjointBicyclic (by decide) (by decide) (by decide) (by decide) (by decide) 1 1,
    by rw [energy_disjointBicyclic (by decide) (by decide) (by decide)]; norm_num⟩

/-- Non-vacuity witness on `Fin 5`: `disjointBicyclic 5 2 1 3 1` is `IsMixedBicyclic` with energy
`4`, whereas `disjointBicyclic 5 2 (-1) 3 1` is `IsMixedBicyclic` with energy `2`. -/
theorem witness_mixed_fin5 :
    (IsMixedBicyclic (disjointBicyclic 5 2 1 3 1) ∧
      (disjointBicyclic 5 2 1 3 1).energy = 4) ∧
    (IsMixedBicyclic (disjointBicyclic 5 2 (-1) 3 1) ∧
      (disjointBicyclic 5 2 (-1) 3 1).energy = 2) :=
  ⟨⟨isMixedBicyclic_disjointBicyclic (by decide) (by decide) (by decide) (by decide) (by decide)
      1 1, by rw [energy_disjointBicyclic (by decide) (by decide) (by decide)]; norm_num⟩,
   ⟨isMixedBicyclic_disjointBicyclic (by decide) (by decide) (by decide) (by decide) (by decide)
      (-1) 1, by rw [energy_disjointBicyclic (by decide) (by decide) (by decide)]; norm_num⟩⟩

/-- Non-vacuity witness on `Fin 6`: `disjointBicyclic 6 3 1 3 1` is `IsOddBicyclic` with energy
`4`. -/
theorem witness_odd_fin6 :
    IsOddBicyclic (disjointBicyclic 6 3 1 3 1) ∧ (disjointBicyclic 6 3 1 3 1).energy = 4 :=
  ⟨isOddBicyclic_disjointBicyclic (by decide) (by decide) (by decide) (by decide) (by decide) 1 1,
    by rw [energy_disjointBicyclic (by decide) (by decide) (by decide)]; norm_num⟩

/-- Non-vacuity witness on `Fin 7` with an acyclic tail: `disjointBicyclic 7 2 1 4 (-1)` is
`IsEvenBicyclic` with energy `2 + 2 * √2`. -/
theorem witness_even_tail_fin7 :
    IsEvenBicyclic (disjointBicyclic 7 2 1 4 (-1)) ∧
      (disjointBicyclic 7 2 1 4 (-1)).energy = 2 + 2 * Real.sqrt 2 :=
  ⟨isEvenBicyclic_disjointBicyclic (by decide) (by decide) (by decide) (by decide) (by decide)
      1 (-1), by rw [energy_disjointBicyclic (by decide) (by decide) (by decide)]; simp⟩

end Witnesses

end Papers.arxiv_2004_04032
