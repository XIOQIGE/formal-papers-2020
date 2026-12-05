module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salwa Faour, Fabian Kuhn, "Approximate
   Bipartite Vertex Cover in the CONGEST Model", arXiv:2011.10014,
   https://arxiv.org/abs/2011.10014. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10014.Model

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Round CONGEST Message Serialization and Virtual Degree-2 Split-Graph Lifting

Provides two reusable deterministic `CONGEST` protocol compilers:

1. `chunkCongest`: compiles any `(k * B)`-bit `CongestProtocol` into a `B`-bit `CongestProtocol`
   by transmitting each `(k * B)`-bit message as `k` consecutive `B`-bit base-`2^B` digits,
   multiplying round complexity by `k` while preserving outputs identically (`chunkCongest_run`).
2. `splitGraph` & `liftSplitProtocol`: given a symmetric subset of edges `edgeMask` of `G`,
   partitions each vertex `u`'s incident active edges into disjoint pairs (plus at most one
   singleton) to form a degree-`≤ 2` bipartite-preserving virtual simple graph `splitGraph N
   edgeMask`, and compiles any `B`-bit `CongestProtocol` on the virtual split graph into a `B`-bit
   `CongestProtocol` on `(G, N)` with zero round or bandwidth overhead (`liftSplitProtocol_run`).

## Main definitions

* `Papers.arxiv_2011_10014.ChunkState`, `chunkCongest`: `k`-round `B`-bit message serializer.
* `Papers.arxiv_2011_10014.SplitNode`, `splitGraph`, `splitPortNumbering`, `liftSplitProtocol`:
  degree-`≤ 2` virtual split graph and zero-overhead `CONGEST` protocol lifter.

## Main results

* `Papers.arxiv_2011_10014.chunkCongest_run`: exact output equivalence after `r * k` rounds.
* `Papers.arxiv_2011_10014.splitGraph_degree_le_two`, `splitGraph_isBipartite`: structural
  guarantees of the virtual split graph.
* `Papers.arxiv_2011_10014.liftSplitProtocol_run`: exact zero-overhead simulation theorem.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib.Distributed.LocalGraph SimpleGraph

/-! ### Multi-Round Base-`2^B` Message Serializer (`chunkCongest`) -/

/-- State of the `k`-round `B`-bit serializer simulating a `(k * B)`-bit protocol. -/
structure ChunkState (S : Type*) where
  /-- Current state of the simulated `(k * B)`-bit protocol. -/
  inner : S
  /-- Accumulated incoming base-`2^B` value per local port during the current `k`-round chunk. -/
  acc : ℕ → ℕ

/-- Extract the `j`-th base-`2^B` digit (`0 ≤ j < k`) of `m : Fin (2 ^ (k * B))`. -/
@[expose] def chunkDigit (k B : ℕ) (m : Fin (2 ^ (k * B))) (j : ℕ) : Fin (2 ^ B) :=
  ⟨(m.val / (2 ^ B) ^ j) % 2 ^ B, Nat.mod_lt _ (Nat.two_pow_pos B)⟩

/-- Compile any `(k * B)`-bit `CongestProtocol` (`k ≥ 1`) into a `B`-bit `CongestProtocol` by
transmitting each `(k * B)`-bit message across `k` consecutive rounds. -/
@[expose] def chunkCongest {k B : ℕ} {I S O : Type*}
    (P : CongestProtocol (k * B) I S O) : CongestProtocol B I (ChunkState S) O where
  init deg x := { inner := P.init deg x, acc := fun _ ↦ 0 }
  send r deg s p := chunkDigit k B (P.send (r / k) deg s.inner p) (r % k)
  recv r deg s incoming :=
    let acc' : ℕ → ℕ := fun p ↦
      if hp : p < deg then s.acc p + (incoming ⟨p, hp⟩).val * (2 ^ B) ^ (r % k) else 0
    if r % k + 1 = k then
      let msg : Fin deg → Fin (2 ^ (k * B)) := fun p ↦
        if hm : acc' p.val < 2 ^ (k * B) then ⟨acc' p.val, hm⟩
        else ⟨0, Nat.two_pow_pos (k * B)⟩
      { inner := P.recv (r / k) deg s.inner msg, acc := fun _ ↦ 0 }
    else
      { inner := s.inner, acc := acc' }
  output s := P.output s.inner

private theorem chunkCongest_send_eq {k B : ℕ} {I S O : Type*}
    (P : CongestProtocol (k * B) I S O) (r deg : ℕ) (s : ChunkState S) (p : Fin deg) :
    (chunkCongest P).send r deg s p = chunkDigit k B (P.send (r / k) deg s.inner p) (r % k) :=
  rfl

private theorem chunkCongest_recv_lt {k B : ℕ} {I S O : Type*}
    (P : CongestProtocol (k * B) I S O) {r : ℕ} (hne : r % k + 1 ≠ k)
    (deg : ℕ) (s : ChunkState S) (incoming : Fin deg → Fin (2 ^ B)) :
    (chunkCongest P).recv r deg s incoming =
      { inner := s.inner
        acc := fun p ↦
          if hp : p < deg then s.acc p + (incoming ⟨p, hp⟩).val * (2 ^ B) ^ (r % k) else 0 } := by
  change (if r % k + 1 = k then _ else _) = _
  rw [ite_eq_right hne]

private theorem chunkCongest_recv_last {k B : ℕ} {I S O : Type*}
    (P : CongestProtocol (k * B) I S O) {r : ℕ} (heq : r % k + 1 = k)
    (deg : ℕ) (s : ChunkState S) (incoming : Fin deg → Fin (2 ^ B)) :
    (chunkCongest P).recv r deg s incoming =
      { inner := P.recv (r / k) deg s.inner (fun p ↦
          let v := s.acc p.val + (incoming p).val * (2 ^ B) ^ (r % k)
          if hm : v < 2 ^ (k * B) then ⟨v, hm⟩ else ⟨0, Nat.two_pow_pos (k * B)⟩)
        acc := fun _ ↦ 0 } := by
  change (if r % k + 1 = k then _ else _) = _
  rw [ite_eq_left heq]
  dsimp only
  congr 1; congr 1; funext p
  simp only [p.isLt, ↓reduceDIte]

private theorem nat_sum_digits_eq (d : ℕ) (hd : 0 < d) :
    ∀ k m, m < d ^ k → (∑ j ∈ Finset.range k, ((m / d ^ j) % d) * d ^ j) = m
  | 0, m, hm => by
    simp only [pow_zero] at hm; simp only [Finset.range_zero, Finset.sum_empty]; omega
  | k + 1, m, hm => by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, mul_one]
    have hq : m / d < d ^ k := by
      rw [Nat.div_lt_iff_lt_mul hd, ← pow_succ]; exact hm
    have ih := nat_sum_digits_eq d hd k (m / d) hq
    have hshift :
        (∑ j ∈ Finset.range k, ((m / d ^ (j + 1)) % d) * d ^ (j + 1)) =
          (∑ j ∈ Finset.range k, (((m / d) / d ^ j) % d) * d ^ j) * d := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm d (d ^ j), Nat.mul_assoc]
    rw [hshift, ih, Nat.mul_comm (m / d) d, Nat.div_add_mod]

private theorem chunkCongest_sub_state {V I S O : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {k B : ℕ} (hk : 0 < k) (P : CongestProtocol (k * B) I S O)
    (x : V → I) (q : ℕ)
    (hq : ∀ u, (chunkCongest P).state N x (q * k) u =
      { inner := P.state N x q u, acc := fun _ ↦ 0 })
    (j : ℕ) (hj : j < k) (u : V) :
    (chunkCongest P).state N x (q * k + j) u =
      { inner := P.state N x q u
        acc := fun p ↦
          if hp : p < G.degree u then
            let w := (N.port u).symm ⟨p, hp⟩
            let m := P.send q (G.degree w.1) (P.state N x q w.1) (N.port w.1 ⟨u, w.2.symm⟩)
            ∑ i ∈ Finset.range j, ((m.val / (2 ^ B) ^ i) % 2 ^ B) * (2 ^ B) ^ i
          else 0 } := by
  induction j generalizing u with
  | zero =>
    rw [Nat.add_zero, hq u]
    congr 1; funext p
    split_ifs <;> simp
  | succ j ih =>
    have hj_lt : j < k := by omega
    have hdiv : (q * k + j) / k = q := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hj_lt, Nat.zero_add]
    have hmod : (q * k + j) % k = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj_lt]
    have hne : (q * k + j) % k + 1 ≠ k := by rw [hmod]; omega
    rw [← Nat.add_assoc, PortProtocol.state_succ, chunkCongest_recv_lt P hne, ih hj_lt u]
    congr 1; funext p
    by_cases hp : p < G.degree u
    · rw [dite_eq_left hp, dite_eq_left hp, chunkCongest_send_eq,
        ih hj_lt ((N.port u).symm ⟨p, hp⟩).1, hdiv, hmod, Finset.sum_range_succ]
      dsimp only [chunkDigit]
      rw [dite_eq_left hp]
    · rw [dite_eq_right hp, dite_eq_right hp]

/-- After `q * k` rounds (`k ≥ 1`), `chunkCongest P` reaches the exact state `P.state N x q`. -/
theorem chunkCongest_state {V I S O : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {k B : ℕ} (hk : 0 < k) (P : CongestProtocol (k * B) I S O)
    (x : V → I) (q : ℕ) (u : V) :
    (chunkCongest P).state N x (q * k) u = { inner := P.state N x q u, acc := fun _ ↦ 0 } := by
  induction q generalizing u with
  | zero => simp [PortProtocol.state, chunkCongest]
  | succ q ih =>
    have hstep : (q + 1) * k = (q * k + (k - 1)) + 1 := by
      rw [Nat.add_mul, one_mul]; omega
    have hdiv : (q * k + (k - 1)) / k = q := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hmod : (q * k + (k - 1)) % k = k - 1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have heq_k : (q * k + (k - 1)) % k + 1 = k := by rw [hmod]; omega
    rw [hstep, PortProtocol.state_succ, chunkCongest_recv_last P heq_k,
      chunkCongest_sub_state N hk P x q ih (k - 1) (by omega) u, hdiv, hmod]
    congr 1
    rw [PortProtocol.state_succ]
    congr 1
    funext i
    dsimp only
    rw [dite_eq_left i.isLt, chunkCongest_send_eq,
      chunkCongest_sub_state N hk P x q ih (k - 1) (by omega) ((N.port u).symm i).1, hdiv, hmod]
    dsimp only
    have hi_eta : (⟨i.val, i.isLt⟩ : Fin (G.degree u)) = i := Fin.ext rfl
    simp only [hi_eta]
    set m := P.send q (G.degree ((N.port u).symm i).1)
      (P.state N x q ((N.port u).symm i).1)
      (N.port ((N.port u).symm i).1 ⟨u, ((N.port u).symm i).2.symm⟩)
    have hval_eq :
        (∑ j ∈ Finset.range (k - 1), ((m.val / (2 ^ B) ^ j) % 2 ^ B) * (2 ^ B) ^ j) +
          (chunkDigit k B m (k - 1)).val * (2 ^ B) ^ (k - 1) = m.val := by
      dsimp only [chunkDigit]
      rw [← Finset.sum_range_succ, show k - 1 + 1 = k by omega]
      have hlt : m.val < (2 ^ B) ^ k :=
        lt_of_lt_of_eq m.isLt (by rw [Nat.mul_comm, pow_mul])
      exact nat_sum_digits_eq (2 ^ B) (Nat.two_pow_pos B) k m.val hlt
    change (if hm : _ < 2 ^ (k * B) then ⟨_, hm⟩ else _) = m
    rw [dite_eq_left (lt_of_eq_of_lt hval_eq m.isLt)]
    exact Fin.ext hval_eq

/-- Running `chunkCongest P` for `r * k` rounds produces the exact output `P.run N x r`. -/
theorem chunkCongest_run {V I S O : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {k B : ℕ} (hk : 0 < k) (P : CongestProtocol (k * B) I S O)
    (x : V → I) (r : ℕ) (u : V) :
    (chunkCongest P).run N x (r * k) u = P.run N x r u := by
  rw [PortProtocol.run, chunkCongest_state N hk P x r u]
  rfl

/-! ### Degree-2 Virtual Split Graph and Zero-Overhead CONGEST Lifter -/

/-- Local list of active ports in `edgeMask` at a degree-`deg` vertex. -/
@[expose] def splitActiveList (deg : ℕ) (edgeMask : ℕ → Bool) : List (Fin deg) :=
  (List.finRange deg).filter fun p ↦ edgeMask p.val

/-- Explicit list-filter characterization of `splitActiveList`. -/
theorem splitActiveList_eq (deg : ℕ) (edgeMask : ℕ → Bool) :
    splitActiveList deg edgeMask = (List.finRange deg).filter fun p ↦ edgeMask p.val :=
  rfl

/-- Number of virtual degree-`≤ 2` copies hosted at a vertex with `m` active incident edges:
`⌈m / 2⌉ = (m + 1) / 2`. -/
@[expose] def splitCopyCount (m : ℕ) : ℕ := (m + 1) / 2

/-- Explicit arithmetic formula for `splitCopyCount`. -/
theorem splitCopyCount_eq (m : ℕ) : splitCopyCount m = (m + 1) / 2 :=
  rfl

/-- For a virtual copy index `j` at a vertex with active port list `L`, the list of 1 or 2 physical
ports assigned to copy `j` (taking `L[2*j]` and, if present, `L[2*j + 1]`). -/
@[expose] def splitCopyPorts {deg : ℕ} (L : List (Fin deg)) (j : ℕ) : List (Fin deg) :=
  (L.drop (2 * j)).take 2

/-- Explicit slice characterization of `splitCopyPorts`. -/
theorem splitCopyPorts_eq {deg : ℕ} (L : List (Fin deg)) (j : ℕ) :
    splitCopyPorts L j = (L.drop (2 * j)).take 2 :=
  rfl

/-- Rank (position) of physical port `p` inside `L`, or `none` if inactive. -/
@[expose] def splitPortRank {deg : ℕ} (L : List (Fin deg)) (p : Fin deg) : Option ℕ :=
  L.idxOf? p

/-- Explicit `idxOf?` characterization of `splitPortRank`. -/
theorem splitPortRank_eq {deg : ℕ} (L : List (Fin deg)) (p : Fin deg) :
    splitPortRank L p = L.idxOf? p :=
  rfl

/-- Virtual node type of the degree-`≤ 2` split graph induced by a symmetric subgraph `edgeMask` of
`G`: pairs `(u, j)` where `j < splitCopyCount (activeDeg u)`. -/
abbrev SplitNode {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (edgeMask : V → ℕ → Bool) :=
  Σ u : V, Fin (splitCopyCount (splitActiveList (G.degree u) (edgeMask u)).length)

private theorem splitCopyPorts_length_le_two {deg : ℕ} (L : List (Fin deg)) (j : ℕ) :
    (splitCopyPorts L j).length ≤ 2 := by
  simp [splitCopyPorts]

private theorem splitCopyPorts_getElem {deg : ℕ} {L : List (Fin deg)} {j k : ℕ}
    (hk : k < (splitCopyPorts L j).length) :
    (splitCopyPorts L j)[k] = L[2 * j + k]'(by
      simp only [splitCopyPorts, List.length_take, List.length_drop] at hk; omega) := by
  simp [splitCopyPorts]

private theorem splitPortRank_eq_some_iff {deg : ℕ} {L : List (Fin deg)} (hnd : L.Nodup)
    {p : Fin deg} {idx : ℕ} :
    splitPortRank L p = some idx ↔ ∃ h : idx < L.length, L[idx] = p := by
  unfold splitPortRank
  constructor
  · intro h
    obtain ⟨h1, h2, _⟩ := List.idxOf?_eq_some_iff.1 h
    exact ⟨h1, h2⟩
  · rintro ⟨h, rfl⟩
    rw [List.idxOf?_eq_some_iff]
    refine ⟨h, rfl, fun j hj heq ↦ ?_⟩
    exact absurd ((List.Nodup.getElem_inj_iff hnd).1 heq) (Nat.ne_of_lt hj)

private theorem split_rank_bij {deg : ℕ} {L : List (Fin deg)} (hnd : L.Nodup)
    (j : Fin (splitCopyCount L.length)) (s : Fin (splitCopyPorts L j.val).length) :
    splitPortRank L (splitCopyPorts L j.val)[s.val] = some (2 * j.val + s.val) := by
  have hlt : 2 * j.val + s.val < L.length := by
    have hs := s.isLt
    simp only [splitCopyPorts, List.length_take, List.length_drop] at hs
    omega
  rw [splitPortRank_eq_some_iff hnd]
  exact ⟨hlt, by rw [splitCopyPorts_getElem s.isLt]⟩

/-- Symmetry condition for a local `edgeMask : V → ℕ → Bool` on `(G, N)`. -/
@[expose] def SymmEdgeMask {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (edgeMask : V → ℕ → Bool) : Prop :=
  ∀ (u : V) (p : Fin (G.degree u)),
    edgeMask u p.val = true →
      let w := (N.port u).symm p
      edgeMask w.1 (N.port w.1 ⟨u, w.2.symm⟩).val = true

/-- The virtual degree-`≤ 2` simple graph induced by a symmetric `edgeMask` on `(G, N)`. Two
virtual nodes `(u, j₁)` and `(v, j₂)` are adjacent iff there is a physical `G`-edge `{u, v}` whose
port at `u` belongs to copy `j₁` and whose port at `v` belongs to copy `j₂`. -/
@[expose] def splitGraph {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (edgeMask : V → ℕ → Bool) :
    SimpleGraph (SplitNode G edgeMask) where
  Adj a b :=
    ∃ (huv : G.Adj a.1 b.1),
      edgeMask a.1 (N.port a.1 ⟨b.1, huv⟩).val = true ∧
      edgeMask b.1 (N.port b.1 ⟨a.1, huv.symm⟩).val = true ∧
      (splitPortRank (splitActiveList (G.degree a.1) (edgeMask a.1))
        (N.port a.1 ⟨b.1, huv⟩)).map (· / 2) = some a.2.val ∧
      (splitPortRank (splitActiveList (G.degree b.1) (edgeMask b.1))
        (N.port b.1 ⟨a.1, huv.symm⟩)).map (· / 2) = some b.2.val
  symm := ⟨fun _ _ ⟨huv, hm1, hm2, hr1, hr2⟩ ↦ ⟨huv.symm, hm2, hm1, hr2, hr1⟩⟩
  loopless := ⟨fun a ⟨h, _⟩ ↦ G.loopless.irrefl a.1 h⟩

/-- Splitting preserves bipartiteness: any 2-coloring of `G` lifts to `splitGraph N edgeMask` by
projecting onto the underlying physical vertex. -/
theorem splitGraph_isBipartite {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (edgeMask : V → ℕ → Bool) (hbip : G.IsBipartite) :
    (splitGraph N edgeMask).IsBipartite := by
  obtain ⟨c⟩ := hbip
  exact ⟨SimpleGraph.Coloring.mk (fun a ↦ c a.1) fun {a b} ⟨huv, _⟩ ↦ c.valid huv⟩

/-- Canonical port bijection on `splitGraph N edgeMask`: the neighbor set of `(u, j)` corresponds
bijectively to `Fin (splitCopyPorts (splitActiveList (G.degree u) (edgeMask u)) j.val).length`. -/
noncomputable def splitNeighborEquiv {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {edgeMask : V → ℕ → Bool} (hsymm : SymmEdgeMask N edgeMask)
    (a : SplitNode G edgeMask) :
    (splitGraph N edgeMask).neighborSet a ≃
      Fin (splitCopyPorts (splitActiveList (G.degree a.1) (edgeMask a.1)) a.2.val).length := by
  classical
  let L := splitActiveList (G.degree a.1) (edgeMask a.1)
  have hnd : L.Nodup := (List.nodup_finRange _).filter _
  refine
    { toFun := fun b ↦
        have huv : G.Adj a.1 b.1.1 := by obtain ⟨h, _⟩ := b.2; exact h
        have hma : edgeMask a.1 (N.port a.1 ⟨b.1.1, huv⟩).val = true := by
          obtain ⟨_, h, _⟩ := b.2; exact h
        have hra : (splitPortRank L (N.port a.1 ⟨b.1.1, huv⟩)).map (· / 2) = some a.2.val := by
          obtain ⟨_, _, _, h, _⟩ := b.2; exact h
        let p := N.port a.1 ⟨b.1.1, huv⟩
        have hp_mem : p ∈ L := List.mem_filter.2 ⟨List.mem_finRange p, hma⟩
        let r := L.idxOf p
        have hr_lt : r < L.length := List.idxOf_lt_length_of_mem hp_mem
        have hr_eq : splitPortRank L p = some r := by
          rw [splitPortRank_eq_some_iff hnd]; exact ⟨hr_lt, List.getElem_idxOf _⟩
        have hdiv : r / 2 = a.2.val := by rw [hr_eq] at hra; exact Option.some.inj hra
        ⟨r % 2, by
          change r % 2 < (splitCopyPorts L a.2.val).length
          simp only [splitCopyPorts, List.length_take, List.length_drop]; omega⟩
      invFun := fun s ↦
        let p : Fin (G.degree a.1) := (splitCopyPorts L a.2.val)[s.val]
        let w := (N.port a.1).symm p
        have hp_mem : p ∈ L := by
          change (splitCopyPorts L a.2.val)[s.val] ∈ L
          rw [splitCopyPorts_getElem s.isLt]; exact List.getElem_mem _
        have hma : edgeMask a.1 p.val = true := (List.mem_filter.1 hp_mem).2
        have hmb : edgeMask w.1 (N.port w.1 ⟨a.1, w.2.symm⟩).val = true := hsymm a.1 p hma
        let Lw := splitActiveList (G.degree w.1) (edgeMask w.1)
        let qw := N.port w.1 ⟨a.1, w.2.symm⟩
        have hqw_mem : qw ∈ Lw := List.mem_filter.2 ⟨List.mem_finRange qw, hmb⟩
        let rw_idx := Lw.idxOf qw
        have hrw_lt : rw_idx < Lw.length := List.idxOf_lt_length_of_mem hqw_mem
        let jb : Fin (splitCopyCount Lw.length) := ⟨rw_idx / 2, by
          dsimp only [splitCopyCount]; omega⟩
        ⟨⟨w.1, jb⟩, by
          have hp_eq : N.port a.1 ⟨w.1, w.2⟩ = p := by
            have : (⟨w.1, w.2⟩ : G.neighborSet a.1) = (N.port a.1).symm p := Subtype.ext rfl
            rw [this, Equiv.apply_symm_apply]
          have hnd_w : Lw.Nodup := (List.nodup_finRange _).filter _
          refine ⟨w.2, hp_eq ▸ hma, hmb, ?_, ?_⟩
          · change (splitPortRank L (N.port a.1 ⟨w.1, w.2⟩)).map (· / 2) = some a.2.val
            rw [hp_eq]
            have hrb := split_rank_bij hnd a.2 s
            rw [hrb]
            simp [Option.map, Nat.mul_add_div (by decide : 0 < 2),
              Nat.div_eq_of_lt (lt_of_lt_of_le s.isLt (splitCopyPorts_length_le_two L a.2.val))]
          · have hrw_eq : splitPortRank Lw qw = some rw_idx := by
              rw [splitPortRank_eq_some_iff hnd_w]
              exact ⟨hrw_lt, List.getElem_idxOf _⟩
            change (splitPortRank Lw qw).map (· / 2) = some jb.val
            rw [hrw_eq]; rfl⟩
      left_inv := by
        rintro ⟨⟨v, jv⟩, huv, hma, hmb, hra, hrb⟩
        apply Subtype.ext
        let p := N.port a.1 ⟨v, huv⟩
        have hp_mem : p ∈ L := List.mem_filter.2 ⟨List.mem_finRange p, hma⟩
        let r := L.idxOf p
        have hr_lt : r < L.length := List.idxOf_lt_length_of_mem hp_mem
        have hr_eq : splitPortRank L p = some r := by
          rw [splitPortRank_eq_some_iff hnd]; exact ⟨hr_lt, List.getElem_idxOf _⟩
        have hdiv : r / 2 = a.2.val := by rw [hr_eq] at hra; exact Option.some.inj hra
        have hs_lt : r % 2 < (splitCopyPorts L a.2.val).length := by
          simp only [splitCopyPorts, List.length_take, List.length_drop]; omega
        have hport_eq : (splitCopyPorts L a.2.val)[r % 2] = p := by
          rw [splitCopyPorts_getElem hs_lt]
          have hidx : 2 * a.2.val + r % 2 = r := by omega
          simp_rw [hidx]
          exact List.getElem_idxOf _
        have hw_eq : (N.port a.1).symm (splitCopyPorts L a.2.val)[r % 2] = ⟨v, huv⟩ := by
          rw [hport_eq]; simp [p]
        have hv_eq : ((N.port a.1).symm (splitCopyPorts L a.2.val)[r % 2]).1 = v :=
          congrArg Subtype.val hw_eq
        refine Sigma.ext hv_eq ?_
        have hjv_heq : ∀ (w : G.neighborSet a.1) (hw : w = ⟨v, huv⟩)
            (hmb' : edgeMask w.1 (N.port w.1 ⟨a.1, w.2.symm⟩).val = true),
            let Lw := splitActiveList (G.degree w.1) (edgeMask w.1)
            let qw := N.port w.1 ⟨a.1, w.2.symm⟩
            HEq (⟨Lw.idxOf qw / 2, by
              have hqmem : qw ∈ Lw := List.mem_filter.2 ⟨List.mem_finRange qw, hmb'⟩
              have := List.idxOf_lt_length_of_mem hqmem
              dsimp only [splitCopyCount]; omega⟩ : Fin (splitCopyCount Lw.length)) jv := by
          rintro w rfl hmb'
          apply heq_of_eq
          ext
          let Lw := splitActiveList (G.degree v) (edgeMask v)
          let qw := N.port v ⟨a.1, huv.symm⟩
          have hnd_w : Lw.Nodup := (List.nodup_finRange _).filter _
          have hqw_mem : qw ∈ Lw := List.mem_filter.2 ⟨List.mem_finRange qw, hmb'⟩
          have hrw_eq : splitPortRank Lw qw = some (Lw.idxOf qw) := by
            rw [splitPortRank_eq_some_iff hnd_w]
            exact ⟨List.idxOf_lt_length_of_mem hqw_mem, List.getElem_idxOf _⟩
          change Lw.idxOf qw / 2 = jv.val
          change (splitPortRank Lw qw).map (· / 2) = some jv.val at hrb
          rw [hrw_eq] at hrb
          exact Option.some.inj hrb
        have hma_cp : edgeMask a.1 ((splitCopyPorts L a.2.val)[r % 2]).val = true := by
          rw [hport_eq]; exact hma
        dsimp only
        exact hjv_heq _ hw_eq (hsymm a.1 _ hma_cp)
      right_inv := fun s ↦ by
        ext
        let p := (splitCopyPorts L a.2.val)[s.val]
        let w := (N.port a.1).symm p
        have hp_eq : N.port a.1 ⟨w.1, w.2⟩ = p := by
          have : (⟨w.1, w.2⟩ : G.neighborSet a.1) = (N.port a.1).symm p := Subtype.ext rfl
          rw [this, Equiv.apply_symm_apply]
        have hp_mem : p ∈ L := by
          change (splitCopyPorts L a.2.val)[s.val] ∈ L
          rw [splitCopyPorts_getElem s.isLt]; exact List.getElem_mem _
        have hidx : L.idxOf p = 2 * a.2.val + s.val := by
          have hr2 : splitPortRank L p = some (L.idxOf p) := by
            rw [splitPortRank_eq_some_iff hnd]
            exact ⟨List.idxOf_lt_length_of_mem hp_mem, List.getElem_idxOf _⟩
          have heq := (split_rank_bij hnd a.2 s).symm.trans hr2
          exact (Option.some.inj heq).symm
        change L.idxOf (N.port a.1 ⟨w.1, w.2⟩) % 2 = s.val
        rw [hp_eq, hidx, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (lt_of_lt_of_le s.isLt (splitCopyPorts_length_le_two L a.2.val)) }

/-- `splitGraph N edgeMask` is locally finite whenever `G` is locally finite and `edgeMask` is
symmetric. -/
@[instance_reducible] noncomputable def splitGraphLocallyFinite {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G) {edgeMask : V → ℕ → Bool}
    (hsymm : SymmEdgeMask N edgeMask) :
    (splitGraph N edgeMask).LocallyFinite := fun a ↦
  Fintype.ofEquiv _ (splitNeighborEquiv N hsymm a).symm

/-- Every vertex of `splitGraph N edgeMask` has degree equal to `(splitCopyPorts L j).length`. -/
theorem splitGraph_degree_eq {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {edgeMask : V → ℕ → Bool} (hsymm : SymmEdgeMask N edgeMask)
    (a : SplitNode G edgeMask) :
    @SimpleGraph.degree _ (splitGraph N edgeMask) a (splitGraphLocallyFinite N hsymm a) =
      (splitCopyPorts (splitActiveList (G.degree a.1) (edgeMask a.1)) a.2.val).length := by
  let _ := splitGraphLocallyFinite N hsymm
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  exact (Fintype.card_congr (splitNeighborEquiv N hsymm a)).trans (Fintype.card_fin _)

/-- Every vertex of `splitGraph N edgeMask` has degree at most `2`. -/
theorem splitGraph_degree_le_two {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {edgeMask : V → ℕ → Bool} (hsymm : SymmEdgeMask N edgeMask)
    (a : SplitNode G edgeMask) :
    @SimpleGraph.degree _ (splitGraph N edgeMask) a (splitGraphLocallyFinite N hsymm a) ≤ 2 :=
  (splitGraph_degree_eq N hsymm a).le.trans (splitCopyPorts_length_le_two _ _)

/-- Canonical `PortNumbering` on `splitGraph N edgeMask`. -/
noncomputable def splitPortNumbering {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {edgeMask : V → ℕ → Bool} (hsymm : SymmEdgeMask N edgeMask) :
    @PortNumbering _ (splitGraph N edgeMask) (splitGraphLocallyFinite N hsymm) :=
  let _ := splitGraphLocallyFinite N hsymm
  { port := fun a ↦
      (splitNeighborEquiv N hsymm a).trans (finCongr (splitGraph_degree_eq N hsymm a).symm) }

/-- Local input to a lifted virtual split-graph protocol at physical vertex `u`: active port mask
plus per-virtual-copy local inputs `copyInput j`. -/
structure SplitLiftInput (I : Type*) where
  /-- Active edges participating in the virtual split graph. -/
  edgeMask : ℕ → Bool
  /-- Input for the `j`-th virtual copy hosted at this physical vertex. -/
  copyInput : ℕ → I

/-- Local state of `liftSplitProtocol` at a physical vertex: retains `edgeMask` and stores the
simulated virtual state for each virtual copy index `j`. -/
structure SplitLiftState (S : Type*) where
  /-- Active edges participating in the virtual split graph. -/
  edgeMask : ℕ → Bool
  /-- Simulated virtual state at copy index `j`. -/
  copyState : ℕ → S

/-- Compile any `PortProtocol I S M O` (with default filler message `m₀ : M` for inactive edges)
into a `PortProtocol` on the physical graph `(G, N)` simulating `P` on `splitGraph N edgeMask` with
zero round overhead and identical message alphabet `M`. Outputs `copyOut j` for every copy `j`. -/
@[expose] def liftSplitProtocol {I S M O : Type*} (m₀ : M)
    (P : PortProtocol I S M O) :
    PortProtocol (SplitLiftInput I) (SplitLiftState S) M (ℕ → O) where
  init deg x :=
    let L := splitActiveList deg x.edgeMask
    { edgeMask := x.edgeMask
      copyState := fun j ↦ P.init (splitCopyPorts L j).length (x.copyInput j) }
  send r deg s p :=
    let L := splitActiveList deg s.edgeMask
    match splitPortRank L p with
    | none => m₀
    | some idx =>
      let j := idx / 2
      let slot := idx % 2
      let cp := splitCopyPorts L j
      if h : slot < cp.length then P.send r cp.length (s.copyState j) ⟨slot, h⟩ else m₀
  recv r deg s incoming :=
    let L := splitActiveList deg s.edgeMask
    { edgeMask := s.edgeMask
      copyState := fun j ↦
        let cp := splitCopyPorts L j
        P.recv r cp.length (s.copyState j) fun slot ↦ incoming (cp[slot.val]) }
  output s j := P.output (s.copyState j)

private theorem liftSplitProtocol_send_some {I S M O : Type*} (m₀ : M)
    (P : PortProtocol I S M O) (r deg : ℕ) (s : SplitLiftState S) (p : Fin deg)
    {idx : ℕ} (hrank : splitPortRank (splitActiveList deg s.edgeMask) p = some idx)
    (hslot : idx % 2 < (splitCopyPorts (splitActiveList deg s.edgeMask) (idx / 2)).length) :
    (liftSplitProtocol m₀ P).send r deg s p =
      P.send r (splitCopyPorts (splitActiveList deg s.edgeMask) (idx / 2)).length
        (s.copyState (idx / 2)) ⟨idx % 2, hslot⟩ := by
  change (match splitPortRank (splitActiveList deg s.edgeMask) p with
    | none => m₀
    | some i =>
      if h : i % 2 < (splitCopyPorts (splitActiveList deg s.edgeMask) (i / 2)).length then
        P.send r (splitCopyPorts (splitActiveList deg s.edgeMask) (i / 2)).length
          (s.copyState (i / 2)) ⟨i % 2, h⟩
      else m₀) = _
  rw [hrank]
  exact dite_eq_left hslot

/-- Exact zero-overhead simulation theorem: for every round `r` and every virtual node `a = (u, j)`,
`liftSplitProtocol m₀ P` maintains the exact state of `P` on `(splitGraph, splitPortNumbering)`. -/
theorem liftSplitProtocol_state {V I S M O : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {edgeMask : V → ℕ → Bool} (hsymm : SymmEdgeMask N edgeMask)
    (m₀ : M) (P : PortProtocol I S M O)
    (copyIn : ∀ _u : V, ℕ → I) (r : ℕ) (a : SplitNode G edgeMask) :
    let _ := splitGraphLocallyFinite N hsymm
    ((liftSplitProtocol m₀ P).state N
        (fun u ↦ { edgeMask := edgeMask u, copyInput := copyIn u }) r a.1).edgeMask =
      edgeMask a.1 ∧
    ((liftSplitProtocol m₀ P).state N
        (fun u ↦ { edgeMask := edgeMask u, copyInput := copyIn u }) r a.1).copyState a.2.val =
      P.state (splitPortNumbering N hsymm) (fun b ↦ copyIn b.1 b.2.val) r a := by
  let _ := splitGraphLocallyFinite N hsymm
  let x : V → SplitLiftInput I := fun u ↦ { edgeMask := edgeMask u, copyInput := copyIn u }
  let xS : SplitNode G edgeMask → I := fun b ↦ copyIn b.1 b.2.val
  have hmask : ∀ t u, ((liftSplitProtocol m₀ P).state N x t u).edgeMask = edgeMask u := by
    intro t u
    induction t with
    | zero => rfl
    | succ t ih => rw [PortProtocol.state_succ]; exact ih
  refine ⟨hmask r a.1, ?_⟩
  induction r generalizing a with
  | zero =>
    change P.init _ (copyIn a.1 a.2.val) = P.init _ (copyIn a.1 a.2.val)
    rw [splitGraph_degree_eq N hsymm a]
  | succ r ih =>
    rw [PortProtocol.state_succ, PortProtocol.state_succ]
    change P.recv r
      (splitCopyPorts (splitActiveList (G.degree a.1)
        (((liftSplitProtocol m₀ P).state N x r a.1).edgeMask)) a.2.val).length
      (((liftSplitProtocol m₀ P).state N x r a.1).copyState a.2.val) _ = _
    have hdeg_a := splitGraph_degree_eq N hsymm a
    have hst_a := ih a
    have hma := hmask r a.1
    have hrecv_congr : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (s₁ s₂ : S) (hs : s₁ = s₂)
        (f₁ : Fin d₁ → M) (f₂ : Fin d₂ → M),
        (∀ i : Fin d₁, f₁ i = f₂ (Fin.cast hd i)) →
        P.recv r d₁ s₁ f₁ = P.recv r d₂ s₂ f₂ := by
      rintro d _ rfl s _ rfl f₁ f₂ hf
      congr 1; funext i; exact hf i
    have hlen_eq : (splitCopyPorts (splitActiveList (G.degree a.1)
        (((liftSplitProtocol m₀ P).state N x r a.1).edgeMask)) a.2.val).length =
        (splitGraph N edgeMask).degree a := by rw [hma, hdeg_a]
    refine hrecv_congr hlen_eq _ _ hst_a _ _ fun slot ↦ ?_
    set La := splitActiveList (G.degree a.1) (edgeMask a.1)
    have hslot_lt : slot.val < (splitCopyPorts La a.2.val).length :=
      lt_of_lt_of_eq slot.isLt
        (congrArg (fun em ↦
          (splitCopyPorts (splitActiveList (G.degree a.1) em) a.2.val).length) hma)
    have hslot_eq : (splitCopyPorts (splitActiveList (G.degree a.1)
        (((liftSplitProtocol m₀ P).state N x r a.1).edgeMask)) a.2.val)[slot.val] =
        (splitCopyPorts La a.2.val)[slot.val]'hslot_lt := by
      have hgen : ∀ (em : ℕ → Bool) (hem : em = edgeMask a.1)
          (hlt : slot.val < (splitCopyPorts (splitActiveList (G.degree a.1) em) a.2.val).length),
          (splitCopyPorts (splitActiveList (G.degree a.1) em) a.2.val)[slot.val]'hlt =
            (splitCopyPorts La a.2.val)[slot.val]'hslot_lt := by
        rintro _ rfl _; rfl
      exact hgen _ hma slot.isLt
    set p : Fin (G.degree a.1) := (splitCopyPorts La a.2.val)[slot.val]'hslot_lt
    set w := (N.port a.1).symm p
    set qw := N.port w.1 ⟨a.1, w.2.symm⟩
    set b_nbr := ((splitPortNumbering N hsymm).port a).symm (Fin.cast hlen_eq slot)
    have hb_eq : b_nbr = (splitNeighborEquiv N hsymm a).symm ⟨slot.val, hslot_lt⟩ := by
      dsimp only [b_nbr, splitPortNumbering]
      simp only [Equiv.symm_trans_apply, finCongr_symm]
      congr 1
    have hb1 : b_nbr.1.1 = w.1 := by rw [hb_eq]; rfl
    set Lw := splitActiveList (G.degree w.1) (edgeMask w.1)
    have hnd_w : Lw.Nodup := (List.nodup_finRange _).filter _
    have hp_mem : p ∈ La := by
      change (splitCopyPorts La a.2.val)[slot.val]'hslot_lt ∈ La
      rw [splitCopyPorts_getElem hslot_lt]; exact List.getElem_mem _
    have hmb : edgeMask w.1 qw.val = true := hsymm a.1 p (List.mem_filter.1 hp_mem).2
    have hqw_mem : qw ∈ Lw := List.mem_filter.2 ⟨List.mem_finRange qw, hmb⟩
    set rw_idx := Lw.idxOf qw
    have hrw_eq : splitPortRank Lw qw = some rw_idx := by
      rw [splitPortRank_eq_some_iff hnd_w]
      exact ⟨List.idxOf_lt_length_of_mem hqw_mem, List.getElem_idxOf _⟩
    have hrw_lt : rw_idx < Lw.length := List.idxOf_lt_length_of_mem hqw_mem
    have hslot_w_lt : rw_idx % 2 < (splitCopyPorts Lw (rw_idx / 2)).length := by
      simp only [splitCopyPorts, List.length_take, List.length_drop]; omega
    have hb2 : b_nbr.1.2.val = rw_idx / 2 := by rw [hb_eq]; rfl
    have hmw := hmask r w.1
    have hlhs : (liftSplitProtocol m₀ P).send r (G.degree w.1)
        ((liftSplitProtocol m₀ P).state N x r w.1) qw =
        P.send r (splitCopyPorts Lw (rw_idx / 2)).length
          (((liftSplitProtocol m₀ P).state N x r w.1).copyState (rw_idx / 2))
          ⟨rw_idx % 2, hslot_w_lt⟩ := by
      have hrank' : splitPortRank (splitActiveList (G.degree w.1)
          ((liftSplitProtocol m₀ P).state N x r w.1).edgeMask) qw = some rw_idx := by
        rwa [hmw]
      have hslot' : rw_idx % 2 < (splitCopyPorts (splitActiveList (G.degree w.1)
          ((liftSplitProtocol m₀ P).state N x r w.1).edgeMask) (rw_idx / 2)).length := by
        rwa [hmw]
      rw [liftSplitProtocol_send_some m₀ P r (G.degree w.1) _ qw hrank' hslot']
      have hgen : ∀ (em : ℕ → Bool) (hem : em = edgeMask w.1)
          (hs : rw_idx % 2 < (splitCopyPorts (splitActiveList (G.degree w.1) em)
            (rw_idx / 2)).length),
          P.send r (splitCopyPorts (splitActiveList (G.degree w.1) em) (rw_idx / 2)).length
            (((liftSplitProtocol m₀ P).state N x r w.1).copyState (rw_idx / 2)) ⟨rw_idx % 2, hs⟩ =
          P.send r (splitCopyPorts Lw (rw_idx / 2)).length
            (((liftSplitProtocol m₀ P).state N x r w.1).copyState (rw_idx / 2))
            ⟨rw_idx % 2, hslot_w_lt⟩ := by
        rintro _ rfl _; rfl
      exact hgen _ hmw hslot'
    change (liftSplitProtocol m₀ P).send r (G.degree ((N.port a.1).symm _).1) _ _ = _
    have harg_eq : ∀ (p₁ p₂ : Fin (G.degree a.1)), p₁ = p₂ →
        (liftSplitProtocol m₀ P).send r (G.degree ((N.port a.1).symm p₁).1)
          ((liftSplitProtocol m₀ P).state N x r ((N.port a.1).symm p₁).1)
          (N.port ((N.port a.1).symm p₁).1 ⟨a.1, ((N.port a.1).symm p₁).2.symm⟩) =
        (liftSplitProtocol m₀ P).send r (G.degree ((N.port a.1).symm p₂).1)
          ((liftSplitProtocol m₀ P).state N x r ((N.port a.1).symm p₂).1)
          (N.port ((N.port a.1).symm p₂).1 ⟨a.1, ((N.port a.1).symm p₂).2.symm⟩) := by
      rintro _ _ rfl; rfl
    rw [harg_eq _ p hslot_eq, hlhs]
    have hsend_congr : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (s₁ s₂ : S) (hs : s₁ = s₂)
        (p₁ : Fin d₁) (p₂ : Fin d₂), p₁.val = p₂.val →
        P.send r d₁ s₁ p₁ = P.send r d₂ s₂ p₂ := by
      rintro d _ rfl s _ rfl p₁ p₂ hp; exact congrArg (P.send r d s) (Fin.ext hp)
    have hdeg_b : (splitCopyPorts Lw (rw_idx / 2)).length =
        (splitGraph N edgeMask).degree b_nbr.1 := by
      rw [splitGraph_degree_eq N hsymm b_nbr.1]
      have h1 : ∀ (b : SplitNode G edgeMask) (hb1' : b.1 = w.1) (hb2' : b.2.val = rw_idx / 2),
          (splitCopyPorts (splitActiveList (G.degree b.1) (edgeMask b.1)) b.2.val).length =
            (splitCopyPorts Lw (rw_idx / 2)).length := by
        rintro ⟨u', j'⟩ rfl hj'; dsimp only at hj'; rw [hj']
      exact (h1 b_nbr.1 hb1 hb2).symm
    have hst_b : ((liftSplitProtocol m₀ P).state N x r w.1).copyState (rw_idx / 2) =
        P.state (splitPortNumbering N hsymm) xS r b_nbr.1 := by
      have h1 := ih b_nbr.1
      have h2 : ∀ (b : SplitNode G edgeMask) (hb1' : b.1 = w.1) (hb2' : b.2.val = rw_idx / 2),
          ((liftSplitProtocol m₀ P).state N x r w.1).copyState (rw_idx / 2) =
            ((liftSplitProtocol m₀ P).state N x r b.1).copyState b.2.val := by
        rintro ⟨u', j'⟩ rfl hj'; dsimp only at hj'; rw [hj']
      exact (h2 b_nbr.1 hb1 hb2).trans h1
    refine hsend_congr hdeg_b _ _ hst_b _ _ ?_
    dsimp only [splitPortNumbering]
    simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast]
    have hport_val : ∀ (b : SplitNode G edgeMask) (hba : (splitGraph N edgeMask).Adj b a)
        (hb1' : b.1 = w.1),
        (splitNeighborEquiv N hsymm b ⟨a, hba⟩).val = rw_idx % 2 := by
      rintro ⟨u', j'⟩ hba rfl
      rfl
    exact (hport_val b_nbr.1 b_nbr.2.symm hb1).symm

/-- Exact zero-overhead output simulation theorem for `liftSplitProtocol`. -/
theorem liftSplitProtocol_run {V I S M O : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {edgeMask : V → ℕ → Bool} (hsymm : SymmEdgeMask N edgeMask)
    (m₀ : M) (P : PortProtocol I S M O)
    (copyIn : ∀ _u : V, ℕ → I) (r : ℕ) (a : SplitNode G edgeMask) :
    let _ := splitGraphLocallyFinite N hsymm
    (liftSplitProtocol m₀ P).run N
        (fun u ↦ { edgeMask := edgeMask u, copyInput := copyIn u }) r a.1 a.2.val =
      P.run (splitPortNumbering N hsymm) (fun b ↦ copyIn b.1 b.2.val) r a :=
  congrArg P.output (liftSplitProtocol_state N hsymm m₀ P copyIn r a).2

/-- Explicit neighbor and reverse-port coordinates of `splitPortNumbering N hsymm` at virtual node
`a` and virtual port `slot`. -/
theorem splitPortNumbering_symm_spec {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {edgeMask : V → ℕ → Bool} (hsymm : SymmEdgeMask N edgeMask)
    (a : SplitNode G edgeMask)
    (slot : Fin (@SimpleGraph.degree _ (splitGraph N edgeMask) a
      (splitGraphLocallyFinite N hsymm a))) :
    let _ := splitGraphLocallyFinite N hsymm
    let L := splitActiveList (G.degree a.1) (edgeMask a.1)
    let hlt : slot.val < (splitCopyPorts L a.2.val).length :=
      lt_of_lt_of_eq slot.isLt (splitGraph_degree_eq N hsymm a)
    let p : Fin (G.degree a.1) := (splitCopyPorts L a.2.val)[slot.val]'hlt
    let w := (N.port a.1).symm p
    let qw := N.port w.1 ⟨a.1, w.2.symm⟩
    let Lw := splitActiveList (G.degree w.1) (edgeMask w.1)
    let nb := ((splitPortNumbering N hsymm).port a).symm slot
    let hba : (splitGraph N edgeMask).Adj nb.1 a :=
      ((SimpleGraph.mem_neighborSet (splitGraph N edgeMask) a nb.1).1 nb.2).symm
    let qp := (splitPortNumbering N hsymm).port nb.1
      ⟨a, (SimpleGraph.mem_neighborSet (splitGraph N edgeMask) nb.1 a).2 hba⟩
    nb.1.1 = w.1 ∧ nb.1.2.val = Lw.idxOf qw / 2 ∧ qp.val = Lw.idxOf qw % 2 := by
  intro _ L hlt p w qw Lw nb hba qp
  let _ := splitGraphLocallyFinite N hsymm
  have hnb_eq : nb = (splitNeighborEquiv N hsymm a).symm ⟨slot.val, hlt⟩ := by
    dsimp only [nb, splitPortNumbering]
    simp only [Equiv.symm_trans_apply, finCongr_symm]
    congr 1
  have hnb1 : nb.1.1 = w.1 := by rw [hnb_eq]; rfl
  have hnb2 : nb.1.2.val = Lw.idxOf qw / 2 := by rw [hnb_eq]; rfl
  refine ⟨hnb1, hnb2, ?_⟩
  dsimp only [qp, splitPortNumbering]
  simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  have hport_val : ∀ (b : SplitNode G edgeMask) (hba : (splitGraph N edgeMask).Adj b a),
      b.1 = w.1 → (splitNeighborEquiv N hsymm b ⟨a, hba⟩).val = Lw.idxOf qw % 2 := by
    rintro ⟨u', j'⟩ hba rfl; rfl
  exact hport_val nb.1 hba hnb1

end Papers.arxiv_2011_10014
