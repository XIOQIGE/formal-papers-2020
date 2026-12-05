module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhanth Mohanty, Ryan O'Donnell, and
   Pedro Paredes, "The SDP Value for Random Two-Eigenvalue CSPs", lipics-stacs-2020-50, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.50. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2020_50.RandomLiftMatching
public import Papers.lipics_stacs_2020_50.SDPConstruction
public import Papers.lipics_stacs_2020_50.TangleFreeGraph

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Tree-Likeness, Tangle-Freeness, and SDP Witnesses for Random Lifts

Formalizes Lemma 59, Proposition 64, and Theorem 24 / Theorem 48 of Mohanty–O'Donnell–Paredes
(STACS 2020):

* `prob_isLBad_le`, `expected_card_isLBad_le`, and `prob_card_isLBad_ge_le` (**Lemma 59**).
* `prob_not_isTangleFree_explicit` and `prob_not_isTangleFree_le` (**Proposition 64**).
* `exists_sdp_witness_whp` (**Theorem 24 / Theorem 48**, with exact vertex count `|V(I_n)| = r n`).
-/

public section

namespace Papers.lipics_stacs_2020_50

open scoped BigOperators
open SimpleGraph Filter Topology

/-- Deterministic branch-tree code with `B` branches of max length `R` from a fixed `root`. -/
private structure BranchCode (r c n R B : ℕ) where
  lens : Fin B → Fin (R + 1)
  attach : Fin B → Fin (1 + B * R)
  fresh : (b : Fin B) → Fin (lens b).1 → ConstraintVertex r c n

private instance instFintypeBranchCode (r c n R B : ℕ) :
    Fintype (BranchCode r c n R B) :=
  Fintype.ofEquiv
    ((lens : Fin B → Fin (R + 1)) ×
      ((Fin B → Fin (1 + B * R)) × ((b : Fin B) → Fin (lens b).1 → ConstraintVertex r c n)))
    { toFun := fun x ↦ ⟨x.1, x.2.1, x.2.2⟩
      invFun := fun cd ↦ ⟨cd.lens, cd.attach, cd.fresh⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Total number of fresh vertices across the `B` branches of a `BranchCode`. -/
private def BranchCode.totalFresh {r c n R B : ℕ} (cd : BranchCode r c n R B) : ℕ :=
  ∑ b : Fin B, (cd.lens b).1

/-- Reconstruct the discovered vertex list, branch endpoints, and undirected tree edges
deterministically from `(root, cd)`. -/
private def BranchCode.eval {r c n R B : ℕ} (root : ConstraintVertex r c n)
    (cd : BranchCode r c n R B) :
    List (ConstraintVertex r c n) × (Fin B → ConstraintVertex r c n) ×
      List (ConstraintVertex r c n × ConstraintVertex r c n) :=
  go 0 [root] (fun _ ↦ root) []
where
  go (idx : ℕ) (verts : List (ConstraintVertex r c n))
      (eps : Fin B → ConstraintVertex r c n)
      (edges : List (ConstraintVertex r c n × ConstraintVertex r c n)) :
      List (ConstraintVertex r c n) × (Fin B → ConstraintVertex r c n) ×
        List (ConstraintVertex r c n × ConstraintVertex r c n) :=
    if h : idx < B then
      let b : Fin B := ⟨idx, h⟩
      let attVert : ConstraintVertex r c n :=
        if ha : (cd.attach b).1 < verts.length then verts[(cd.attach b).1]'ha else root
      let fr : List (ConstraintVertex r c n) := List.ofFn (cd.fresh b)
      let newEdges : List (ConstraintVertex r c n × ConstraintVertex r c n) :=
        match fr with
        | [] => []
        | first :: tl =>
            (attVert, first) ::
              (List.ofFn fun k : Fin tl.length ↦
                ((first :: tl)[k.1]'(by simp), tl[k.1]'k.isLt))
      let ep : ConstraintVertex r c n :=
        match hfr : fr with
        | [] => attVert
        | _ :: _ => fr.getLast (by simp [hfr])
      go (idx + 1) (verts ++ fr) (Function.update eps b ep) (edges ++ newEdges)
    else
      (verts, eps, edges)
  termination_by B - idx

/-- Extract the finite set of bipartite edges from a list of vertex pairs. -/
private def pairsToEdgeSet {r c n : ℕ}
    (ps : List (ConstraintVertex r c n × ConstraintVertex r c n)) :
    Finset (BipartiteEdge r c n) :=
  (ps.filterMap fun p ↦ toBipartiteEdge? p.1 p.2).toFinset

/-- For fixed `root` and fixed `lens`, the sum of `Pr[H contains edges]` over all valid codes
producing `totalFresh + t` edges is bounded by
`(1 + B * R)^B * (2 * (r + c))^totalFresh * (2 / n)^t` whenever `2 * (B * R + t) ≤ n`. -/
private theorem sum_prob_branchCode_fixed_lens {r c n R B t : ℕ}
    [DecidablePred (IsValidBipartiteEdgeSet (r := r) (c := c) (n := n))]
    (root : ConstraintVertex r c n) (lens : Fin B → Fin (R + 1))
    (extraEdges : (Fin B → ConstraintVertex r c n) →
      List (ConstraintVertex r c n × ConstraintVertex r c n))
    (h2n : 2 * (B * R + t) ≤ n) (hn : 0 < n) :
    let s := ∑ b : Fin B, (lens b).1
    (∑ p : (Fin B → Fin (1 + B * R)) × ((b : Fin B) → Fin (lens b).1 → ConstraintVertex r c n),
      let cd : BranchCode r c n R B := ⟨lens, p.1, p.2⟩
      let res := cd.eval root
      let E := pairsToEdgeSet (res.2.2 ++ extraEdges res.2.1)
      if IsValidBipartiteEdgeSet E ∧ E.card = s + t then
        ∑ H : ConstraintLift r c n,
          if H.containsEdgeSet E then (randomLiftPMF r c n H).toReal else 0
      else 0) ≤
      (((1 + B * R : ℕ) : ℝ) ^ B) * ((2 * (r + c : ℕ) : ℝ) ^ s) * (2 / (n : ℝ)) ^ t := by
  classical
  intro s
  have hs_le : s ≤ B * R := by
    calc s = ∑ b : Fin B, (lens b).1 := rfl
      _ ≤ ∑ _b : Fin B, R := Finset.sum_le_sum fun b _ ↦ Nat.lt_succ_iff.mp (lens b).isLt
      _ = B * R := by simp
  have hterm : ∀ p : (Fin B → Fin (1 + B * R)) ×
        ((b : Fin B) → Fin (lens b).1 → ConstraintVertex r c n),
      (let cd : BranchCode r c n R B := ⟨lens, p.1, p.2⟩
       let res := cd.eval root
       let E := pairsToEdgeSet (res.2.2 ++ extraEdges res.2.1)
       if IsValidBipartiteEdgeSet E ∧ E.card = s + t then
         ∑ H : ConstraintLift r c n,
           if H.containsEdgeSet E then (randomLiftPMF r c n H).toReal else 0
       else 0) ≤ (2 / (n : ℝ)) ^ (s + t) := by
    intro p
    dsimp only
    split_ifs with h
    · rw [← h.2]
      exact randomLiftPMF_containsEdgeSet_le_two_div h.1 (by omega) hn
    · positivity
  have hcard : (Fintype.card ((Fin B → Fin (1 + B * R)) ×
        ((b : Fin B) → Fin (lens b).1 → ConstraintVertex r c n)) : ℝ) =
      (((1 + B * R : ℕ) : ℝ) ^ B) * (((r + c : ℕ) : ℝ) * (n : ℝ)) ^ s := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_pi]
    have hcv : Fintype.card (ConstraintVertex r c n) = (r + c) * n := by
      change Fintype.card ((Fin r × Fin n) ⊕ (Fin c × Fin n)) = (r + c) * n
      simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      ring
    simp_rw [Fintype.card_fun, Fintype.card_fin, hcv, Finset.prod_pow_eq_pow_sum]
    push_cast
    rfl
  calc (∑ p : (Fin B → Fin (1 + B * R)) × ((b : Fin B) → Fin (lens b).1 → ConstraintVertex r c n),
        let cd : BranchCode r c n R B := ⟨lens, p.1, p.2⟩
        let res := cd.eval root
        let E := pairsToEdgeSet (res.2.2 ++ extraEdges res.2.1)
        if IsValidBipartiteEdgeSet E ∧ E.card = s + t then
          ∑ H : ConstraintLift r c n,
            if H.containsEdgeSet E then (randomLiftPMF r c n H).toReal else 0
        else 0)
      ≤ ∑ _p : (Fin B → Fin (1 + B * R)) ×
          ((b : Fin B) → Fin (lens b).1 → ConstraintVertex r c n), (2 / (n : ℝ)) ^ (s + t) :=
        Finset.sum_le_sum fun p _ ↦ hterm p
    _ = (Fintype.card ((Fin B → Fin (1 + B * R)) ×
          ((b : Fin B) → Fin (lens b).1 → ConstraintVertex r c n)) : ℝ) *
        (2 / (n : ℝ)) ^ (s + t) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (((1 + B * R : ℕ) : ℝ) ^ B) * (((r + c : ℕ) : ℝ) * (n : ℝ)) ^ s *
          ((2 / (n : ℝ)) ^ s * (2 / (n : ℝ)) ^ t) := by
        rw [hcard, pow_add]
    _ = (((1 + B * R : ℕ) : ℝ) ^ B) * ((2 * (r + c : ℕ) : ℝ) ^ s) * (2 / (n : ℝ)) ^ t := by
        have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        have hcancel : (((r + c : ℕ) : ℝ) * (n : ℝ)) ^ s * (2 / (n : ℝ)) ^ s =
            (2 * (r + c : ℕ) : ℝ) ^ s := by
          rw [← mul_pow]
          congr 1
          field_simp [hn_ne]
        calc (((1 + B * R : ℕ) : ℝ) ^ B) * (((r + c : ℕ) : ℝ) * (n : ℝ)) ^ s *
              ((2 / (n : ℝ)) ^ s * (2 / (n : ℝ)) ^ t)
            = (((1 + B * R : ℕ) : ℝ) ^ B) *
              ((((r + c : ℕ) : ℝ) * (n : ℝ)) ^ s * (2 / (n : ℝ)) ^ s) *
              (2 / (n : ℝ)) ^ t := by ring
          _ = (((1 + B * R : ℕ) : ℝ) ^ B) * ((2 * (r + c : ℕ) : ℝ) ^ s) * (2 / (n : ℝ)) ^ t := by
              rw [hcancel]

/-- Helper: given a list of `B` endpoints `target : Fin B → S` inside the BFS ball `S`, build a
`BranchCode r c n R B` whose `eval root` produces `totalFresh` DISTINCT tree edges (all in `T`)
and endpoints equal to `fun b ↦ (target b).1`. -/
private theorem exists_branchCode_of_bfs_targets {r c n R B : ℕ}
    {H : ConstraintLift r c n} {root : ConstraintVertex r c n}
    {T : SimpleGraph {y | H.bipartiteGraph.Reachable root y ∧ H.bipartiteGraph.dist root y ≤ R}}
    {par : {y | H.bipartiteGraph.Reachable root y ∧ H.bipartiteGraph.dist root y ≤ R} →
      {y | H.bipartiteGraph.Reachable root y ∧ H.bipartiteGraph.dist root y ≤ R}}
    (_hT_le : T ≤ H.bipartiteGraph.induce _)
    (hpar : ∀ x, x.1 ≠ root →
      T.Adj x (par x) ∧ H.bipartiteGraph.dist root (par x).1 + 1 = H.bipartiteGraph.dist root x.1)
    (target : Fin B → {y | H.bipartiteGraph.Reachable root y ∧ H.bipartiteGraph.dist root y ≤ R}) :
    ∃ cd : BranchCode r c n R B,
      let res := cd.eval root
      (∀ b : Fin B, res.2.1 b = (target b).1) ∧
      res.2.2.length = cd.totalFresh ∧
      (∀ p ∈ res.2.2, ∃ (x y : {y | H.bipartiteGraph.Reachable root y ∧
          H.bipartiteGraph.dist root y ≤ R}), x.1 = p.1 ∧ y.1 = p.2 ∧ T.Adj x y) ∧
      (res.2.2.map fun p ↦ s(p.1, p.2)).Nodup := by
  classical
  let S := {y | H.bipartiteGraph.Reachable root y ∧ H.bipartiteGraph.dist root y ≤ R}
  let rootS : S := ⟨root, SimpleGraph.Reachable.refl root, by simp⟩
  let IsBranchTail (attVert x : S) : List S → Prop
    | [] => x = attVert
    | first :: tl =>
        T.Adj attVert first ∧
        (first :: tl).getLast (List.cons_ne_nil _ _) = x ∧
        ∀ (k : ℕ) (hk : k + 1 < (first :: tl).length),
          T.Adj ((first :: tl)[k]'(by omega)) ((first :: tl)[k + 1]'hk)
  let stepFn (verts : List S) (hroot : rootS ∈ verts) (hnd : verts.Nodup)
      (hlen_le : verts.length ≤ 1 + B * R) (x : S) :
      { data : Fin (R + 1) × Fin (1 + B * R) × List S //
          data.2.2.length = data.1.1 ∧
          data.2.2.Nodup ∧
          (∀ z ∈ data.2.2, z ∉ verts) ∧
          ∃ hlt : data.2.1.1 < verts.length,
            IsBranchTail (verts[data.2.1.1]'hlt) x data.2.2 } := by
    refine Classical.choice ?_
    obtain ⟨att, fresh, hlen, hnd', hdisj, htail⟩ :=
      extract_bfs_branch hpar (fun z ↦ z.2.2) verts ⟨rootS, rfl, hroot⟩ hnd x
    refine ⟨⟨(⟨fresh.length, Nat.lt_succ_of_le hlen⟩,
      ⟨att.1, lt_of_lt_of_le att.isLt hlen_le⟩, fresh),
      rfl, hnd', hdisj, att.isLt, ?_⟩⟩
    cases fresh with
    | nil => exact htail
    | cons first tl => exact htail
  -- Run `stepFn` sequentially for `b = 0, ..., B - 1`.
  have hseq : ∀ m : ℕ, (hm : m ≤ B) →
      ∃ (verts : List S) (lens : Fin B → Fin (R + 1)) (att : Fin B → Fin (1 + B * R))
        (fr : (b : Fin B) → Fin (lens b).1 → ConstraintVertex r c n)
        (eps : Fin B → ConstraintVertex r c n)
        (edges : List (ConstraintVertex r c n × ConstraintVertex r c n)),
        rootS ∈ verts ∧
        verts.Nodup ∧
        verts.length = 1 + ∑ b ∈ Finset.univ.filter (fun b : Fin B ↦ b.1 < m), (lens b).1 ∧
        verts.length ≤ 1 + m * R ∧
        edges.length = ∑ b ∈ Finset.univ.filter (fun b : Fin B ↦ b.1 < m), (lens b).1 ∧
        (∀ b : Fin B, b.1 < m → eps b = (target b).1) ∧
        (∀ p ∈ edges, ∃ x y : S, x.1 = p.1 ∧ y.1 = p.2 ∧ T.Adj x y ∧ x ∈ verts ∧ y ∈ verts) ∧
        (edges.map fun p ↦ s(p.1, p.2)).Nodup ∧
        (∀ cd : BranchCode r c n R B,
          (∀ b : Fin B, b.1 < m → cd.lens b = lens b) →
          (∀ b : Fin B, b.1 < m → cd.attach b = att b) →
          (∀ (b : Fin B) (hb : b.1 < m) (k : ℕ) (hk1 : k < (cd.lens b).1) (hk2 : k < (lens b).1),
            cd.fresh b ⟨k, hk1⟩ = fr b ⟨k, hk2⟩) →
          BranchCode.eval.go root cd 0 [root] (fun _ ↦ root) [] =
            BranchCode.eval.go root cd m (verts.map Subtype.val) eps edges) := by
    intro m hm
    induction m with
    | zero =>
        refine ⟨[rootS], fun _ ↦ ⟨0, Nat.succ_pos R⟩, fun _ ↦ ⟨0, by omega⟩,
          fun _ i ↦ Fin.elim0 (by simpa using i), fun _ ↦ root, [],
          by simp, List.nodup_singleton _, by simp, by simp, by simp,
          fun b h ↦ by omega, by simp, by simp, fun cd _ _ _ ↦ rfl⟩
    | succ m ih =>
        obtain ⟨verts, lens, att, fr, eps, edges, hroot, hnd, hlen, hlen_le, hed_len, heps,
          hed_in, hed_nd, hgo⟩ := ih (by omega)
        have hlen_B : verts.length ≤ 1 + B * R :=
          hlen_le.trans (Nat.add_le_add_left (Nat.mul_le_mul_right R (by omega)) 1)
        let bm : Fin B := ⟨m, by omega⟩
        let st := stepFn verts hroot hnd hlen_B (target bm)
        let len_m : Fin (R + 1) := st.1.1
        let att_m : Fin (1 + B * R) := st.1.2.1
        let frS : List S := st.1.2.2
        have hfrS_len : frS.length = len_m.1 := st.2.1
        have hfrS_nd : frS.Nodup := st.2.2.1
        have hfrS_disj : ∀ z ∈ frS, z ∉ verts := st.2.2.2.1
        obtain ⟨hatt_lt0, hfrS_prop0⟩ := st.2.2.2.2
        have hatt_lt : att_m.1 < verts.length := hatt_lt0
        have hfrS_prop : IsBranchTail (verts[att_m.1]'hatt_lt) (target bm) frS := hfrS_prop0
        let lens' : Fin B → Fin (R + 1) := Function.update lens bm len_m
        let att' : Fin B → Fin (1 + B * R) := Function.update att bm att_m
        let fr' : (b : Fin B) → Fin (lens' b).1 → ConstraintVertex r c n := fun b i ↦
          if h : b = bm then
            (frS[i.1]'(by rw [hfrS_len]; simpa [lens', h] using i.isLt)).1
          else
            fr b ⟨i.1, by simpa [lens', h] using i.isLt⟩
        let attVert : ConstraintVertex r c n := (verts[att_m.1]'hatt_lt).1
        let frC : List (ConstraintVertex r c n) := frS.map Subtype.val
        let newEdges : List (ConstraintVertex r c n × ConstraintVertex r c n) :=
          match frC with
          | [] => []
          | first :: tl =>
              (attVert, first) ::
                (List.ofFn fun k : Fin tl.length ↦
                  ((first :: tl)[k.1]'(by simp), tl[k.1]'k.isLt))
        let ep_m : ConstraintVertex r c n := (target bm).1
        let eps' := Function.update eps bm ep_m
        let verts' := verts ++ frS
        let edges' := edges ++ newEdges
        have hfilt_eq : Finset.univ.filter (fun b : Fin B ↦ b.1 < m + 1) =
            insert bm (Finset.univ.filter fun b : Fin B ↦ b.1 < m) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, bm]; omega
        have hbm_notmem : bm ∉ Finset.univ.filter (fun b : Fin B ↦ b.1 < m) := by
          simp [bm]
        have hsum_new : ∑ b ∈ Finset.univ.filter (fun b : Fin B ↦ b.1 < m + 1), (lens' b).1 =
            (∑ b ∈ Finset.univ.filter (fun b : Fin B ↦ b.1 < m), (lens b).1) + len_m.1 := by
          rw [hfilt_eq, Finset.sum_insert hbm_notmem]
          have hcongr : ∑ b ∈ Finset.univ.filter (fun b : Fin B ↦ b.1 < m), (lens' b).1 =
              ∑ b ∈ Finset.univ.filter (fun b : Fin B ↦ b.1 < m), (lens b).1 := by
            refine Finset.sum_congr rfl fun b hb ↦ ?_
            have hne : b ≠ bm := by
              intro h; exact hbm_notmem (h ▸ hb)
            simp [lens', hne]
          rw [hcongr, add_comm]
          simp [lens']
        have hnewEdges_len : newEdges.length = len_m.1 := by
          rw [← hfrS_len]
          cases hfr : frS with
          | nil => simp [newEdges, frC, hfr]
          | cons a tl => simp [newEdges, frC, hfr]
        have hnewEdges_in : ∀ p ∈ newEdges,
            ∃ x y : S, x.1 = p.1 ∧ y.1 = p.2 ∧ T.Adj x y ∧ x ∈ verts' ∧ y ∈ verts' := by
          intro p hp
          cases hfr : frS with
          | nil => simp [newEdges, frC, hfr] at hp
          | cons a tl =>
              simp only [newEdges, frC, hfr, List.map_cons, List.mem_cons, List.mem_ofFn] at hp
              rw [hfr] at hfrS_prop
              rcases hp with rfl | ⟨k, rfl⟩
              · exact ⟨verts[att_m.1]'hatt_lt, a, rfl, rfl, hfrS_prop.1,
                  List.mem_append_left _ (List.getElem_mem _),
                  List.mem_append_right _ (by simp [hfr])⟩
              · rcases k with ⟨kv, hkv⟩
                have hklt : kv < tl.length := by simpa using hkv
                have hstep := hfrS_prop.2.2 kv (by simp; omega)
                refine ⟨(a :: tl)[kv]'(by simp; omega), tl[kv]'hklt, ?_, ?_, hstep,
                  List.mem_append_right _ (by rw [hfr]; exact List.getElem_mem _),
                  List.mem_append_right _
                    (by rw [hfr]; exact List.mem_cons_of_mem _ (List.getElem_mem _))⟩
                · cases kv with
                  | zero => simp
                  | succ k' => simp
                · simp
        -- Every edge in `newEdges` uses a strictly new vertex in `frS`!
        -- Specifically, the `k`-th edge in `newEdges` has endpoint `frS[k]` which does not appear
        -- in `verts` nor in `frS[0..k-1]`, so ALL edges in `newEdges` are pairwise distinct AND
        -- disjoint from `edges`!
        have hnewEdges_nd : (edges'.map fun p ↦ s(p.1, p.2)).Nodup := by
          rw [List.map_append, List.nodup_append]
          refine ⟨hed_nd, ?_, ?_⟩
          · cases hfr : frS with
            | nil => simp [newEdges, frC, hfr]
            | cons a tl =>
                simp only [newEdges, frC, hfr, List.map_cons, List.nodup_cons]
                rw [hfr] at hfrS_nd hfrS_disj
                constructor
                · intro hmem
                  simp only [List.mem_map, List.mem_ofFn] at hmem
                  obtain ⟨p, ⟨k, rfl⟩, heq⟩ := hmem
                  have hklt : k.1 < tl.length := by simpa using k.isLt
                  have hne_att : attVert ≠ (tl[k.1]'hklt).1 := fun h ↦
                    hfrS_disj (tl[k.1]'hklt) (List.mem_cons_of_mem _ (List.getElem_mem _))
                      (Subtype.ext h.symm ▸ List.getElem_mem _)
                  have hne_a : a.1 ≠ (tl[k.1]'hklt).1 := fun h ↦
                    (List.nodup_cons.mp hfrS_nd).1
                      (Subtype.ext h ▸ List.getElem_mem _)
                  have hmem_sym : (tl[k.1]'hklt).1 ∈ s(attVert, a.1) := by
                    rw [← heq]; simp
                  rw [Sym2.mem_iff] at hmem_sym
                  rcases hmem_sym with h | h
                  · exact hne_att h.symm
                  · exact hne_a h.symm
                · rw [List.map_ofFn, List.nodup_ofFn]
                  intro k₁ k₂ heq
                  by_contra hne
                  have hk1 : k₁.1 < tl.length := by simpa using k₁.isLt
                  have hk2 : k₂.1 < tl.length := by simpa using k₂.isLt
                  have hlt_or : k₁.1 < k₂.1 ∨ k₂.1 < k₁.1 := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
                  have hnd_list : (a :: tl).Nodup := hfrS_nd
                  have hsym_ne : ∀ (i j : ℕ) (hi : i < tl.length) (hj : j < tl.length), i < j →
                      s(((a :: tl)[i]'(by simp; omega)).1, (tl[i]'hi).1) ≠
                      s(((a :: tl)[j]'(by simp; omega)).1, (tl[j]'hj).1) := by
                    intro i j hi hj hij heq'
                    have hmem_j : (tl[j]'hj).1 ∈
                        s(((a :: tl)[i]'(by simp; omega)).1, (tl[i]'hi).1) := by
                      rw [heq']; simp
                    rw [Sym2.mem_iff] at hmem_j
                    have hget_j : (a :: tl)[j + 1]'(by simp; omega) = tl[j]'hj := rfl
                    rcases hmem_j with h | h
                    · have hsub : (a :: tl)[j + 1]'(by simp; omega) =
                          (a :: tl)[i]'(by simp; omega) := Subtype.ext h
                      have := (List.nodup_iff_injective_getElem.mp hnd_list)
                        (a₁ := ⟨j + 1, by simp; omega⟩) (a₂ := ⟨i, by simp; omega⟩) hsub
                      have : j + 1 = i := congr_arg Fin.val this
                      omega
                    · have hsub : (a :: tl)[j + 1]'(by simp; omega) =
                          (a :: tl)[i + 1]'(by simp; omega) := Subtype.ext h
                      have := (List.nodup_iff_injective_getElem.mp hnd_list)
                        (a₁ := ⟨j + 1, by simp; omega⟩) (a₂ := ⟨i + 1, by simp; omega⟩) hsub
                      have : j + 1 = i + 1 := congr_arg Fin.val this
                      omega
                  have hmap_get : ∀ (idx : ℕ) (hidx : idx < (a :: tl).length),
                      (a.1 :: tl.map Subtype.val)[idx]'(by simpa using hidx) =
                        ((a :: tl)[idx]'hidx).1 := fun idx hidx ↦ by
                    cases idx <;> simp
                  simp only [Function.comp_apply] at heq
                  rw [hmap_get k₁.1 (by simp; omega), hmap_get k₂.1 (by simp; omega)] at heq
                  rcases hlt_or with hij | hji
                  · exact hsym_ne k₁.1 k₂.1 hk1 hk2 hij (by simpa using heq)
                  · exact hsym_ne k₂.1 k₁.1 hk2 hk1 hji (by simpa using heq.symm)
          · -- Every edge in `edges` has both endpoints in `verts`, while every edge in `newEdges`
            -- has at least one endpoint in `frS`, so the two lists are disjoint.
            intro e₁ he₁ e₂ he₂ heq
            subst heq
            obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp he₁
            obtain ⟨p₂, hp₂, hp2eq⟩ := List.mem_map.mp he₂
            obtain ⟨x₁, y₁, hx₁, hy₁, _, hx₁v, hy₁v⟩ := hed_in p₁ hp₁
            -- Find a vertex `z ∈ frS` with `z.1 ∈ s(p₂.1, p₂.2)`.
            have hz_ex : ∃ z ∈ frS, z.1 = p₂.2 := by
              cases hfr : frS with
              | nil => simp [newEdges, frC, hfr] at hp₂
              | cons a tl =>
                  simp only [newEdges, frC, hfr, List.map_cons, List.mem_cons,
                    List.mem_ofFn] at hp₂
                  rcases hp₂ with rfl | ⟨k, rfl⟩
                  · exact ⟨a, by simp, rfl⟩
                  · exact ⟨tl[k.1]'(by simpa using k.isLt),
                      List.mem_cons_of_mem _ (List.getElem_mem _), by simp⟩
            obtain ⟨z, hz_fr, hz_eq⟩ := hz_ex
            have hz_mem : z.1 ∈ s(p₁.1, p₁.2) := by
              rw [← hp2eq, hz_eq]; simp
            rw [Sym2.mem_iff] at hz_mem
            rcases hz_mem with h | h
            · exact hfrS_disj z hz_fr (Subtype.ext (h.trans hx₁.symm) ▸ hx₁v)
            · exact hfrS_disj z hz_fr (Subtype.ext (h.trans hy₁.symm) ▸ hy₁v)
        refine ⟨verts', lens', att', fr', eps', edges',
          List.mem_append_left _ hroot, ?_, ?_, ?_, ?_, ?_, ?_, hnewEdges_nd, ?_⟩
        · rw [List.nodup_append]
          exact ⟨hnd, hfrS_nd, fun a ha b hb heq ↦ hfrS_disj b hb (heq ▸ ha)⟩
        · simp only [verts', List.length_append, hlen, hfrS_len, hsum_new]; omega
        · simp only [verts', List.length_append, hfrS_len]
          have : len_m.1 ≤ R := Nat.lt_succ_iff.mp len_m.isLt
          calc verts.length + len_m.1 ≤ 1 + m * R + R := by omega
            _ = 1 + (m + 1) * R := by ring
        · simp only [edges', List.length_append, hed_len, hnewEdges_len, hsum_new]
        · intro b hb
          by_cases hbm : b = bm
          · subst hbm; simp [eps', ep_m]
          · have hlt : b.1 < m := by
              have : b.1 ≠ m := fun h ↦ hbm (Fin.ext h)
              omega
            simp [eps', hbm, heps b hlt]
        · intro p hp
          rcases List.mem_append.mp hp with h | h
          · obtain ⟨x, y, hx, hy, hadj, hxv, hyv⟩ := hed_in p h
            exact ⟨x, y, hx, hy, hadj, List.mem_append_left _ hxv, List.mem_append_left _ hyv⟩
          · exact hnewEdges_in p h
        · intro cd hcd_len hcd_att hcd_fr
          have hprev := hgo cd
            (fun b hb ↦ by
              have hne : b ≠ bm := fun h ↦ by have := congr_arg Fin.val h; dsimp [bm] at this; omega
              simpa [lens', hne] using hcd_len b (by omega))
            (fun b hb ↦ by
              have hne : b ≠ bm := fun h ↦ by have := congr_arg Fin.val h; dsimp [bm] at this; omega
              simpa [att', hne] using hcd_att b (by omega))
            (fun b hb k hk1 hk2 ↦ by
              have hne : b ≠ bm := fun h ↦ by have := congr_arg Fin.val h; dsimp [bm] at this; omega
              have h := hcd_fr b (by omega) k hk1 (by simpa [lens', hne] using hk2)
              simpa [fr', hne] using h)
          rw [hprev]
          conv_lhs => rw [BranchCode.eval.go]
          have hm_lt : m < B := by omega
          rw [dite_eq_left_of_eq_true (eq_true hm_lt)]
          have hlm : cd.lens bm = len_m := by simpa [lens'] using hcd_len bm (by simp [bm])
          have ham : cd.attach bm = att_m := by simpa [att'] using hcd_att bm (by simp [bm])
          have hfr_eq : List.ofFn (cd.fresh bm) = frC := by
            refine List.ext_getElem ?_ ?_
            · simp [frC, hfrS_len, hlm]
            · intro k hk1 hk2
              simp only [List.getElem_ofFn, frC, List.getElem_map]
              have hk1' : k < (cd.lens bm).1 := by simpa using hk1
              have hk2' : k < (lens' bm).1 := by
                simp only [lens', Function.update_self]
                rw [← hfrS_len]
                simpa [frC] using hk2
              have h := hcd_fr bm (by simp [bm]) k hk1' hk2'
              simpa [fr'] using h
          have hatt_eq : (if ha : (cd.attach bm).1 < (verts.map Subtype.val).length then
              (verts.map Subtype.val)[(cd.attach bm).1]'ha else root) = attVert := by
            have hlt : (cd.attach bm).1 < (verts.map Subtype.val).length := by
              rw [ham, List.length_map]; exact hatt_lt
            rw [dite_eq_left_of_eq_true (eq_true hlt)]
            simp [attVert, ham]
          have hep_eq : (match hfr : List.ofFn (cd.fresh bm) with
              | [] => if ha : (cd.attach bm).1 < (verts.map Subtype.val).length then
                  (verts.map Subtype.val)[(cd.attach bm).1]'ha else root
              | _ :: _ => (List.ofFn (cd.fresh bm)).getLast (by simp [hfr])) = ep_m := by
            split
            · rename_i hnil
              have hfrS_nil : frS = [] := by
                have : frC = [] := hfr_eq.symm.trans hnil
                simpa [frC] using this
              rw [hatt_eq]
              rw [hfrS_nil] at hfrS_prop
              dsimp only [IsBranchTail] at hfrS_prop
              simp [attVert, ep_m, hfrS_prop]
            · rename_i hd tl' hcons
              have hne_frS : frS ≠ [] := by
                intro h0
                have : frC = [] := by simp [frC, h0]
                rw [hfr_eq, this] at hcons
                cases hcons
              cases hfrS : frS with
              | nil => exact absurd hfrS hne_frS
              | cons a tl =>
                  rw [hfrS] at hfrS_prop
                  dsimp only [IsBranchTail] at hfrS_prop
                  have hlast := congr_arg Subtype.val hfrS_prop.2.1
                  have heq_l : List.ofFn (cd.fresh bm) = (a :: tl).map Subtype.val := by
                    rw [hfr_eq]; simp [frC, hfrS]
                  simp only [heq_l, List.getLast_map, ep_m]
                  exact hlast
          have hverts_map : verts'.map Subtype.val = verts.map Subtype.val ++ frC := by
            simp [verts', frC]
          simp only [bm] at hlm ham hfr_eq hatt_eq hep_eq ⊢
          rw [hverts_map]
          have hnew_eq : (match List.ofFn (cd.fresh ⟨m, hm_lt⟩) with
              | [] => []
              | first :: tl =>
                  ((if ha : (cd.attach ⟨m, hm_lt⟩).1 < (verts.map Subtype.val).length then
                      (verts.map Subtype.val)[(cd.attach ⟨m, hm_lt⟩).1]'ha else root), first) ::
                    List.ofFn fun k : Fin tl.length ↦
                      ((first :: tl)[k.1]'(by simp), tl[k.1]'k.isLt)) = newEdges := by
            simp only [hfr_eq, hatt_eq, newEdges]
          have harg1 : verts.map Subtype.val ++ List.ofFn (cd.fresh ⟨m, hm_lt⟩) =
              verts.map Subtype.val ++ frC := by rw [hfr_eq]
          have harg2 : Function.update eps ⟨m, hm_lt⟩
              (match hfr : List.ofFn (cd.fresh ⟨m, hm_lt⟩) with
                | [] => if ha : (cd.attach ⟨m, hm_lt⟩).1 < (verts.map Subtype.val).length then
                    (verts.map Subtype.val)[(cd.attach ⟨m, hm_lt⟩).1]'ha else root
                | _ :: _ => (List.ofFn (cd.fresh ⟨m, hm_lt⟩)).getLast (by simp [hfr])) = eps' := by
            simp only [eps', bm, hep_eq]
          have harg3 : edges ++ (match List.ofFn (cd.fresh ⟨m, hm_lt⟩) with
              | [] => []
              | first :: tl =>
                  ((if ha : (cd.attach ⟨m, hm_lt⟩).1 < (verts.map Subtype.val).length then
                      (verts.map Subtype.val)[(cd.attach ⟨m, hm_lt⟩).1]'ha else root), first) ::
                    List.ofFn fun k : Fin tl.length ↦
                      ((first :: tl)[k.1]'(by simp), tl[k.1]'k.isLt)) = edges' := by
            simp only [edges', hnew_eq]
          have hcongr3 : ∀ {v₁ v₂ e₁ e₂ ed₁ ed₂}, v₁ = v₂ → e₁ = e₂ → ed₁ = ed₂ →
              BranchCode.eval.go root cd (m + 1) v₁ e₁ ed₁ =
                BranchCode.eval.go root cd (m + 1) v₂ e₂ ed₂ := by
            rintro _ _ _ _ _ _ rfl rfl rfl; rfl
          exact hcongr3 harg1 harg2 harg3
  obtain ⟨verts, lens, att, fr, eps, edges, _, _, _, _, hed_len, heps, hed_in, hed_nd, hgo⟩ :=
    hseq B le_rfl
  let cd : BranchCode r c n R B := ⟨lens, att, fr⟩
  refine ⟨cd, ?_, ?_, ?_, ?_⟩
  · have hrun := hgo cd (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
    have hstop : BranchCode.eval.go root cd B (verts.map Subtype.val) eps edges =
        (verts.map Subtype.val, eps, edges) := by
      rw [BranchCode.eval.go, dite_eq_right_of_eq_false (eq_false (lt_irrefl B))]
    have heval : cd.eval root = (verts.map Subtype.val, eps, edges) := hrun.trans hstop
    intro b
    rw [heval]
    exact heps b b.isLt
  · have hrun := hgo cd (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
    have hstop : BranchCode.eval.go root cd B (verts.map Subtype.val) eps edges =
        (verts.map Subtype.val, eps, edges) := by
      rw [BranchCode.eval.go, dite_eq_right_of_eq_false (eq_false (lt_irrefl B))]
    have heval : cd.eval root = (verts.map Subtype.val, eps, edges) := hrun.trans hstop
    rw [heval, hed_len, BranchCode.totalFresh]
    have hfilt : Finset.univ.filter (fun b : Fin B ↦ b.1 < B) = Finset.univ := by
      ext b; simp
    rw [hfilt]
  · have hrun := hgo cd (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
    have hstop : BranchCode.eval.go root cd B (verts.map Subtype.val) eps edges =
        (verts.map Subtype.val, eps, edges) := by
      rw [BranchCode.eval.go, dite_eq_right_of_eq_false (eq_false (lt_irrefl B))]
    have heval : cd.eval root = (verts.map Subtype.val, eps, edges) := hrun.trans hstop
    rw [heval]
    intro p hp
    obtain ⟨x, y, hx, hy, hadj, _, _⟩ := hed_in p hp
    exact ⟨x, y, hx, hy, hadj⟩
  · have hrun := hgo cd (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
    have hstop : BranchCode.eval.go root cd B (verts.map Subtype.val) eps edges =
        (verts.map Subtype.val, eps, edges) := by
      rw [BranchCode.eval.go, dite_eq_right_of_eq_false (eq_false (lt_irrefl B))]
    have heval : cd.eval root = (verts.map Subtype.val, eps, edges) := hrun.trans hstop
    rw [heval]
    exact hed_nd

/-- Helper: if every pair in `ps` is an edge of `H.bipartiteGraph` and the undirected pairs
`ps.map (fun p ↦ s(p.1, p.2))` are `Nodup`, then `E = pairsToEdgeSet ps` is valid, contained in
`H`, and has `E.card = ps.length`. -/
private theorem pairsToEdgeSet_spec_of_adj_nodup {r c n : ℕ} {H : ConstraintLift r c n}
    (ps : List (ConstraintVertex r c n × ConstraintVertex r c n))
    (hadj : ∀ p ∈ ps, H.bipartiteGraph.Adj p.1 p.2)
    (hnd : (ps.map fun p ↦ s(p.1, p.2)).Nodup) :
    IsValidBipartiteEdgeSet (pairsToEdgeSet ps) ∧
    H.containsEdgeSet (pairsToEdgeSet ps) ∧
    (pairsToEdgeSet ps).card = ps.length := by
  classical
  have hfm_nd : (ps.filterMap fun p ↦ toBipartiteEdge? p.1 p.2).Nodup ∧
      (ps.filterMap fun p ↦ toBipartiteEdge? p.1 p.2).length = ps.length := by
    induction ps with
    | nil => simp
    | cons p tl ih =>
        obtain ⟨e, he, _⟩ := toBipartiteEdge?_of_adj (hadj p (by simp))
        have hnd_tl : (tl.map fun q ↦ s(q.1, q.2)).Nodup := (List.nodup_cons.mp hnd).2
        have hp_not : s(p.1, p.2) ∉ tl.map fun q ↦ s(q.1, q.2) := (List.nodup_cons.mp hnd).1
        obtain ⟨ih_nd, ih_len⟩ := ih (fun q hq ↦ hadj q (List.mem_cons_of_mem _ hq)) hnd_tl
        simp only [List.filterMap_cons, he, List.nodup_cons, List.length_cons, ih_len, and_true]
        refine ⟨fun hmem ↦ ?_, ih_nd⟩
        obtain ⟨q, hq, hqe⟩ := List.mem_filterMap.mp hmem
        have hsym := toBipartiteEdge?_inj he hqe
        exact hp_not (List.mem_map.mpr ⟨q, hq, hsym.symm⟩)
  have hcont : H.containsEdgeSet (pairsToEdgeSet ps) := by
    intro e he
    rw [pairsToEdgeSet, List.mem_toFinset, List.mem_filterMap] at he
    obtain ⟨p, hp, hpe⟩ := he
    obtain ⟨e', he', hH⟩ := toBipartiteEdge?_of_adj (hadj p hp)
    have heq : e' = e := Option.some.inj (he'.symm.trans hpe)
    exact heq ▸ hH
  have hval : IsValidBipartiteEdgeSet (pairsToEdgeSet ps) := by
    rw [isValidBipartiteEdgeSet_iff]
    intro e₁ he₁ e₂ he₂
    have h1 := hcont e₁ he₁
    have h2 := hcont e₂ he₂
    constructor
    · rintro ⟨h11, h12⟩
      have ha1 : e₁.1.1 = e₂.1.1 := congr_arg Prod.fst h11
      have ha2 : e₁.1.2 = e₂.1.2 := congr_arg Prod.snd h11
      rw [← h1, ← h2, ha1, ha2, h12]
    · rintro ⟨h21, h11⟩
      have hb1 : e₁.2.1 = e₂.2.1 := congr_arg Prod.fst h21
      have hb2 : e₁.2.2 = e₂.2.2 := congr_arg Prod.snd h21
      rw [h11, hb1, hb2] at h1
      exact (H e₂.1.1 e₂.2.1).injective (h1.trans h2.symm)
  refine ⟨hval, hcont, ?_⟩
  rw [pairsToEdgeSet, List.toFinset_card_of_nodup hfm_nd.1, hfm_nd.2]

/-! ### Lemma 59: `O(log n)` `K`-bad vertices with high probability -/

/-- Explicit upper bound on `Pr[IsLBad H K v]` for any single variable vertex `v`:
`Pr[IsLBad H K v] ≤ (2K + 1)² · (1 + 4K)² · (2 (r + c))^(4K) · (2 / n)` whenever `8K + 2 ≤ n`. -/
theorem prob_isLBad_le {r c n K : ℕ} (v : Fin r × Fin n)
    (hn : 2 * (2 * (2 * K) + 1) ≤ n) (hn0 : 0 < n) :
    (∑ H : ConstraintLift r c n,
        if @decide (IsLBad H K v) (Classical.propDecidable _) then
          (randomLiftPMF r c n H).toReal
        else 0) ≤
      (((2 * K + 1 : ℕ) : ℝ) ^ 2) * (((1 + 2 * (2 * K) : ℕ) : ℝ) ^ 2) *
        ((2 * (r + c : ℕ) : ℝ) ^ (2 * (2 * K))) * (2 / (n : ℝ)) := by
  classical
  let R := 2 * K
  let root : ConstraintVertex r c n := Sum.inl v
  let extra (eps : Fin 2 → ConstraintVertex r c n) :
      List (ConstraintVertex r c n × ConstraintVertex r c n) := [(eps 0, eps 1)]
  -- Every `H` with `IsLBad H K v` is covered by some valid `BranchCode r c n R 2` with `t = 1`.
  have hcover : ∀ H : ConstraintLift r c n, IsLBad H K v →
      ∃ cd : BranchCode r c n R 2,
        let res := cd.eval root
        let E := pairsToEdgeSet (res.2.2 ++ extra res.2.1)
        IsValidBipartiteEdgeSet E ∧ E.card = cd.totalFresh + 1 ∧ H.containsEdgeSet E := by
    intro H hbad
    obtain ⟨T, par, hT_le, hT_acyc, hpar, _⟩ := exists_bfs_tree_on_ball H.bipartiteGraph root R
    have hnot : ¬ (H.bipartiteGraph.induce
        {y | H.bipartiteGraph.Reachable root y ∧ H.bipartiteGraph.dist root y ≤ R}).IsAcyclic :=
      (isLBad_iff H K v).mp hbad
    obtain ⟨x, y, hxyG, hxyT⟩ := exists_edge_not_in_tree_of_not_isAcyclic hT_le hT_acyc hnot
    let target : Fin 2 → _ := ![x, y]
    obtain ⟨cd, heps, hlen, hinT, hndT⟩ :=
      exists_branchCode_of_bfs_targets (B := 2) hT_le hpar target
    refine ⟨cd, ?_⟩
    set res := cd.eval root
    have hadj_all : ∀ p ∈ res.2.2 ++ extra res.2.1, H.bipartiteGraph.Adj p.1 p.2 := by
      intro p hp
      rcases List.mem_append.mp hp with h | h
      · obtain ⟨a, b, ha, hb, hTab⟩ := hinT p h
        rw [← ha, ← hb]
        exact hT_le hTab
      · simp only [extra, List.mem_singleton] at h
        rw [h, heps 0, heps 1]
        exact hxyG
    have hnd_all : ((res.2.2 ++ extra res.2.1).map fun p ↦ s(p.1, p.2)).Nodup := by
      rw [List.map_append, List.nodup_append]
      refine ⟨hndT, by simp [extra], ?_⟩
      intro e₁ he₁ e₂ he₂ heq
      subst heq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he₁
      simp only [extra, List.map_singleton, List.mem_singleton] at he₂
      obtain ⟨a, b, ha, hb, hTab⟩ := hinT p hp
      rw [heps 0, heps 1] at he₂
      have hsym : s(a.1, b.1) = s(x.1, y.1) := by rw [ha, hb, he₂]; rfl
      rcases Sym2.eq_iff.mp hsym with ⟨hax, hby⟩ | ⟨hay, hbx⟩
      · exact hxyT (Subtype.ext hax ▸ Subtype.ext hby ▸ hTab)
      · exact hxyT (Subtype.ext hay ▸ Subtype.ext hbx ▸ hTab.symm)
    obtain ⟨hval, hcont, hcard⟩ := pairsToEdgeSet_spec_of_adj_nodup _ hadj_all hnd_all
    refine ⟨hval, ?_, hcont⟩
    rw [hcard, List.length_append, hlen]
    rfl
  -- Union bound over `cd : BranchCode r c n R 2`!
  exact le_trans (by
    calc (∑ H : ConstraintLift r c n,
            if @decide (IsLBad H K v) (Classical.propDecidable _) then
              (randomLiftPMF r c n H).toReal
            else 0)
        ≤ ∑ H : ConstraintLift r c n,
            ∑ cd : BranchCode r c n R 2,
              let res := cd.eval root
              let E := pairsToEdgeSet (res.2.2 ++ extra res.2.1)
              if (IsValidBipartiteEdgeSet E ∧ E.card = cd.totalFresh + 1) ∧
                  H.containsEdgeSet E then
                (randomLiftPMF r c n H).toReal
              else 0 := by
          refine Finset.sum_le_sum fun H _ ↦ ?_
          split_ifs with hbad
          · obtain ⟨cd, hval, hcard, hcont⟩ := hcover H (of_decide_eq_true hbad)
            have hle := Finset.single_le_sum
              (f := fun cd : BranchCode r c n R 2 ↦
                let res := cd.eval root
                let E := pairsToEdgeSet (res.2.2 ++ extra res.2.1)
                if (IsValidBipartiteEdgeSet E ∧ E.card = cd.totalFresh + 1) ∧
                    H.containsEdgeSet E then
                  (randomLiftPMF r c n H).toReal
                else 0)
              (fun cd _ ↦ by dsimp; split_ifs <;> positivity) (Finset.mem_univ cd)
            simpa [hval, hcard, hcont] using hle
          · exact Finset.sum_nonneg fun _ _ ↦ by dsimp; split_ifs <;> positivity
      _ = ∑ cd : BranchCode r c n R 2,
            let res := cd.eval root
            let E := pairsToEdgeSet (res.2.2 ++ extra res.2.1)
            if IsValidBipartiteEdgeSet E ∧ E.card = cd.totalFresh + 1 then
              ∑ H : ConstraintLift r c n,
                if H.containsEdgeSet E then (randomLiftPMF r c n H).toReal else 0
            else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun cd _ ↦ ?_
          dsimp only
          split_ifs with h
          · exact Finset.sum_congr rfl fun H _ ↦ by simp [h]
          · exact Finset.sum_eq_zero fun H _ ↦ by simp [h]) (by
    -- Re-index `BranchCode r c n R 2` by `lens : Fin 2 → Fin (R + 1)` and apply
    -- `sum_prob_branchCode_fixed_lens`!
    let eqv : BranchCode r c n R 2 ≃
        (lens : Fin 2 → Fin (R + 1)) ×
          ((Fin 2 → Fin (1 + 2 * R)) × ((b : Fin 2) → Fin (lens b).1 → ConstraintVertex r c n)) :=
      { toFun := fun cd ↦ ⟨cd.lens, cd.attach, cd.fresh⟩
        invFun := fun x ↦ ⟨x.1, x.2.1, x.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Equiv.sum_comp eqv.symm, Fintype.sum_sigma]
    have hlens_bound : ∀ lens : Fin 2 → Fin (R + 1),
        (∑ p : (Fin 2 → Fin (1 + 2 * R)) × ((b : Fin 2) → Fin (lens b).1 → ConstraintVertex r c n),
          let cd : BranchCode r c n R 2 := ⟨lens, p.1, p.2⟩
          let res := cd.eval root
          let E := pairsToEdgeSet (res.2.2 ++ extra res.2.1)
          if IsValidBipartiteEdgeSet E ∧ E.card = cd.totalFresh + 1 then
            ∑ H : ConstraintLift r c n,
              if H.containsEdgeSet E then (randomLiftPMF r c n H).toReal else 0
          else 0) ≤
        (((1 + 2 * R : ℕ) : ℝ) ^ 2) * ((2 * (r + c : ℕ) : ℝ) ^ (2 * R)) * (2 / (n : ℝ)) := by
      intro lens
      have h1 := sum_prob_branchCode_fixed_lens (t := 1) root lens extra hn hn0
      have hs_le : ∑ b : Fin 2, (lens b).1 ≤ 2 * R := by
        calc ∑ b : Fin 2, (lens b).1 ≤ ∑ _b : Fin 2, R :=
              Finset.sum_le_sum fun b _ ↦ Nat.lt_succ_iff.mp (lens b).isLt
          _ = 2 * R := by simp
      have hbase_ge : (1 : ℝ) ≤ (2 * (r + c : ℕ) : ℝ) := by
        have hv : 0 < r := Fin.pos v.1
        have : (1 : ℕ) ≤ 2 * (r + c) := by omega
        exact_mod_cast this
      calc _ ≤ (((1 + 2 * R : ℕ) : ℝ) ^ 2) * ((2 * (r + c : ℕ) : ℝ) ^ (∑ b : Fin 2, (lens b).1)) *
              (2 / (n : ℝ)) ^ 1 := h1
        _ ≤ (((1 + 2 * R : ℕ) : ℝ) ^ 2) * ((2 * (r + c : ℕ) : ℝ) ^ (2 * R)) * (2 / (n : ℝ)) := by
            rw [pow_one]
            gcongr
    calc ∑ lens : Fin 2 → Fin (R + 1), _
        ≤ ∑ _lens : Fin 2 → Fin (R + 1),
            (((1 + 2 * R : ℕ) : ℝ) ^ 2) * ((2 * (r + c : ℕ) : ℝ) ^ (2 * R)) * (2 / (n : ℝ)) :=
          Finset.sum_le_sum fun lens _ ↦ hlens_bound lens
      _ = (((2 * K + 1 : ℕ) : ℝ) ^ 2) * (((1 + 2 * (2 * K) : ℕ) : ℝ) ^ 2) *
            ((2 * (r + c : ℕ) : ℝ) ^ (2 * (2 * K))) * (2 / (n : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, R]
          ring)

/-- **Lemma 59 (expected count)**: The expected number of `K`-bad vertices in a random `n`-lift
`H ~ randomLiftPMF r c n` is bounded by a constant `C(r, c, K)` independent of `n`
(for `n ≥ 8K + 2`). -/
theorem expected_card_isLBad_le {r c n K : ℕ} (hn : 8 * K + 2 ≤ n) (hn0 : 0 < n) :
    (∑ H : ConstraintLift r c n,
        (randomLiftPMF r c n H).toReal *
          ((@Finset.filter _ (IsLBad H K) (Classical.decPred _) Finset.univ).card : ℝ)) ≤
      2 * (r : ℝ) * (((2 * K + 1 : ℕ) : ℝ) ^ 2) * (((1 + 4 * K : ℕ) : ℝ) ^ 2) *
        ((2 * (r + c : ℕ) : ℝ) ^ (4 * K)) := by
  classical
  have hswap : (∑ H : ConstraintLift r c n,
        (randomLiftPMF r c n H).toReal *
          ((@Finset.filter _ (IsLBad H K) (Classical.decPred _) Finset.univ).card : ℝ)) =
      ∑ v : Fin r × Fin n, ∑ H : ConstraintLift r c n,
        if @decide (IsLBad H K v) (Classical.propDecidable _) then
          (randomLiftPMF r c n H).toReal
        else 0 := by
    have hcard_eq : ∀ H : ConstraintLift r c n,
        ((@Finset.filter _ (IsLBad H K) (Classical.decPred _) Finset.univ).card : ℝ) =
        ∑ v : Fin r × Fin n,
          if @decide (IsLBad H K v) (Classical.propDecidable _) then (1 : ℝ) else 0 := by
      intro H
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases h : IsLBad H K v <;> simp [h]
    simp_rw [hcard_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun H _ ↦ ?_
    split_ifs <;> ring
  rw [hswap]
  calc (∑ v : Fin r × Fin n, ∑ H : ConstraintLift r c n,
          if @decide (IsLBad H K v) (Classical.propDecidable _) then
            (randomLiftPMF r c n H).toReal
          else 0)
      ≤ ∑ _v : Fin r × Fin n,
          (((2 * K + 1 : ℕ) : ℝ) ^ 2) * (((1 + 2 * (2 * K) : ℕ) : ℝ) ^ 2) *
            ((2 * (r + c : ℕ) : ℝ) ^ (2 * (2 * K))) * (2 / (n : ℝ)) :=
        Finset.sum_le_sum fun v _ ↦ prob_isLBad_le v (by omega) hn0
    _ = ((r * n : ℕ) : ℝ) *
          ((((2 * K + 1 : ℕ) : ℝ) ^ 2) * (((1 + 2 * (2 * K) : ℕ) : ℝ) ^ 2) *
            ((2 * (r + c : ℕ) : ℝ) ^ (2 * (2 * K))) * (2 / (n : ℝ))) := by
        simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin]
    _ = 2 * (r : ℝ) * (((2 * K + 1 : ℕ) : ℝ) ^ 2) * (((1 + 4 * K : ℕ) : ℝ) ^ 2) *
          ((2 * (r + c : ℕ) : ℝ) ^ (4 * K)) := by
        have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        have h1 : 2 * (2 * K) = 4 * K := by omega
        rw [h1, Nat.cast_mul]
        field_simp [hn_ne]

/-- **Lemma 59 (Markov tail)**: For any threshold `T > 0` and `n ≥ 8K + 2`,
`Pr[#(K-bad) ≥ T] ≤ C(r, c, K) / T`. In particular, setting `T = log n` shows `#(K-bad) ≤ log n`
with probability `1 - O(1 / log n) = 1 - o(1)`. -/
theorem prob_card_isLBad_ge_le {r c n K : ℕ} {T : ℝ} (hT : 0 < T)
    (hn : 8 * K + 2 ≤ n) (hn0 : 0 < n) :
    (∑ H : ConstraintLift r c n,
        if T ≤ ((@Finset.filter _ (IsLBad H K) (Classical.decPred _) Finset.univ).card : ℝ) then
          (randomLiftPMF r c n H).toReal
        else 0) ≤
      (2 * (r : ℝ) * (((2 * K + 1 : ℕ) : ℝ) ^ 2) * (((1 + 4 * K : ℕ) : ℝ) ^ 2) *
        ((2 * (r + c : ℕ) : ℝ) ^ (4 * K))) / T := by
  classical
  rw [le_div_iff₀ hT, Finset.sum_mul]
  calc ∑ H : ConstraintLift r c n,
          (if T ≤ ((@Finset.filter _ (IsLBad H K) (Classical.decPred _) Finset.univ).card : ℝ) then
            (randomLiftPMF r c n H).toReal
          else 0) * T
      ≤ ∑ H : ConstraintLift r c n,
          (randomLiftPMF r c n H).toReal *
            ((@Finset.filter _ (IsLBad H K) (Classical.decPred _) Finset.univ).card : ℝ) := by
        refine Finset.sum_le_sum fun H _ ↦ ?_
        split_ifs with hge
        · exact mul_le_mul_of_nonneg_left hge ENNReal.toReal_nonneg
        · simp only [zero_mul]
          positivity
    _ ≤ _ := expected_card_isLBad_le hn hn0

/-! ### Proposition 64: `ℓ = ⌊κ log n⌋`-tangle-freeness with probability `1 - O(n⁻⁰·⁹⁹)` -/

/-- Explicit non-asymptotic upper bound on `Pr[¬ IsTangleFree H.bipartiteGraph ℓ]`:
for `32 ℓ + 4 ≤ n` and `1 ≤ r + c`,
`Pr[¬ IsTangleFree H.bipartiteGraph ℓ] ≤ 4 (r + c) (4ℓ + 1)⁴ (1 + 16ℓ)⁴ (2(r + c))^(16ℓ) / n`. -/
theorem prob_not_isTangleFree_explicit {r c n ℓ : ℕ} (hrc : 1 ≤ r + c)
    (hn : 2 * (4 * (4 * ℓ) + 2) ≤ n) (hn0 : 0 < n) :
    (∑ H : ConstraintLift r c n,
        if @decide (¬ IsTangleFree H.bipartiteGraph ℓ) (Classical.propDecidable _) then
          (randomLiftPMF r c n H).toReal
        else 0) ≤
      4 * ((r + c : ℕ) : ℝ) * (((4 * ℓ + 1 : ℕ) : ℝ) ^ 4) * (((1 + 16 * ℓ : ℕ) : ℝ) ^ 4) *
        ((2 * (r + c : ℕ) : ℝ) ^ (16 * ℓ)) / (n : ℝ) := by
  classical
  let R := 4 * ℓ
  let extra (eps : Fin 4 → ConstraintVertex r c n) :
      List (ConstraintVertex r c n × ConstraintVertex r c n) :=
    [(eps 0, eps 1), (eps 2, eps 3)]
  have hcover : ∀ H : ConstraintLift r c n, ¬ IsTangleFree H.bipartiteGraph ℓ →
      ∃ (root : ConstraintVertex r c n) (cd : BranchCode r c n R 4),
        let res := cd.eval root
        let E := pairsToEdgeSet (res.2.2 ++ extra res.2.1)
        IsValidBipartiteEdgeSet E ∧ E.card = cd.totalFresh + 2 ∧ H.containsEdgeSet E := by
    intro H hnotTF
    rw [isTangleFree_iff] at hnotTF
    push Not at hnotTF
    obtain ⟨root, hroot_bad⟩ := hnotTF
    rw [isVertexTangleFree_iff] at hroot_bad
    dsimp only at hroot_bad
    push Not at hroot_bad
    obtain ⟨u₁, u₂, p₁, p₂, hp₁, hp₂, hdiff⟩ := hroot_bad
    obtain ⟨T, par, hT_le, hT_acyc, hpar, _⟩ := exists_bfs_tree_on_ball H.bipartiteGraph root R
    have hdiff_sub : ¬ ∀ e : Sym2 {u | H.bipartiteGraph.Reachable root u ∧
        H.bipartiteGraph.dist root u ≤ R}, e ∈ p₁.edges ↔ e ∈ p₂.edges := by
      intro hall
      obtain ⟨e, he⟩ := hdiff
      have he_iff : e ∈ p₁.edges.map (Sym2.map Subtype.val) ↔
          e ∈ p₂.edges.map (Sym2.map Subtype.val) := by
        simp only [List.mem_map]
        constructor
        · rintro ⟨e', he', rfl⟩; exact ⟨e', (hall e').mp he', rfl⟩
        · rintro ⟨e', he', rfl⟩; exact ⟨e', (hall e').mpr he', rfl⟩
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (he_iff.mp h1)
      · exact h1 (he_iff.mpr h2)
    obtain ⟨a₁, b₁, a₂, b₂, h1G, h1T, h2G, h2T, h12ne⟩ :=
      exists_two_edges_not_in_tree_of_two_cycles hT_le hT_acyc hp₁ hp₂ hdiff_sub
    let target : Fin 4 → _ := ![a₁, b₁, a₂, b₂]
    obtain ⟨cd, heps, hlen, hinT, hndT⟩ :=
      exists_branchCode_of_bfs_targets (B := 4) hT_le hpar target
    refine ⟨root, cd, ?_⟩
    set res := cd.eval root
    have hadj_all : ∀ p ∈ res.2.2 ++ extra res.2.1, H.bipartiteGraph.Adj p.1 p.2 := by
      intro p hp
      rcases List.mem_append.mp hp with h | h
      · obtain ⟨x, y, hx, hy, hTxy⟩ := hinT p h
        rw [← hx, ← hy]
        exact hT_le hTxy
      · simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · rw [heps 0, heps 1]; exact h1G
        · rw [heps 2, heps 3]; exact h2G
    have hnd_all : ((res.2.2 ++ extra res.2.1).map fun p ↦ s(p.1, p.2)).Nodup := by
      rw [List.map_append, List.nodup_append]
      refine ⟨hndT, ?_, ?_⟩
      · simp only [extra, List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
          List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true]
        rw [heps 0, heps 1, heps 2, heps 3]
        intro hsym
        apply h12ne
        rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · change a₁.1 = a₂.1 at h1
          change b₁.1 = b₂.1 at h2
          rw [Subtype.ext h1, Subtype.ext h2]
        · change a₁.1 = b₂.1 at h1
          change b₁.1 = a₂.1 at h2
          rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
      · intro e₁ he₁ e₂ he₂ heq
        subst heq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he₁
        obtain ⟨x, y, hx, hy, hTxy⟩ := hinT p hp
        simp only [extra, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at he₂
        rcases he₂ with h | h
        · rw [heps 0, heps 1] at h
          have hsym : s(x.1, y.1) = s(a₁.1, b₁.1) := by rw [hx, hy, h]; rfl
          rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h1T (Subtype.ext h1 ▸ Subtype.ext h2 ▸ hTxy)
          · exact h1T (Subtype.ext h1 ▸ Subtype.ext h2 ▸ hTxy.symm)
        · rw [heps 2, heps 3] at h
          have hsym : s(x.1, y.1) = s(a₂.1, b₂.1) := by rw [hx, hy, h]; rfl
          rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h2T (Subtype.ext h1 ▸ Subtype.ext h2 ▸ hTxy)
          · exact h2T (Subtype.ext h1 ▸ Subtype.ext h2 ▸ hTxy.symm)
    obtain ⟨hval, hcont, hcard⟩ := pairsToEdgeSet_spec_of_adj_nodup _ hadj_all hnd_all
    refine ⟨hval, ?_, hcont⟩
    rw [hcard, List.length_append, hlen]
    rfl
  -- Union bound over `(root, cd)`
  have h1 : (∑ H : ConstraintLift r c n,
        if @decide (¬ IsTangleFree H.bipartiteGraph ℓ) (Classical.propDecidable _) then
          (randomLiftPMF r c n H).toReal
        else 0) ≤
      ∑ root : ConstraintVertex r c n, ∑ cd : BranchCode r c n R 4,
        let res := cd.eval root
        let E := pairsToEdgeSet (res.2.2 ++ extra res.2.1)
        if IsValidBipartiteEdgeSet E ∧ E.card = cd.totalFresh + 2 then
          ∑ H : ConstraintLift r c n,
            if H.containsEdgeSet E then (randomLiftPMF r c n H).toReal else 0
        else 0 := by
    calc _ ≤ ∑ H : ConstraintLift r c n,
            ∑ p : ConstraintVertex r c n × BranchCode r c n R 4,
              let res := p.2.eval p.1
              let E := pairsToEdgeSet (res.2.2 ++ extra res.2.1)
              if (IsValidBipartiteEdgeSet E ∧ E.card = p.2.totalFresh + 2) ∧
                  H.containsEdgeSet E then
                (randomLiftPMF r c n H).toReal
              else 0 := by
          refine Finset.sum_le_sum fun H _ ↦ ?_
          split_ifs with hbad
          · obtain ⟨root, cd, hval, hcard, hcont⟩ :=
              hcover H (@of_decide_eq_true _ (Classical.propDecidable _) hbad)
            have hle := Finset.single_le_sum
              (f := fun p : ConstraintVertex r c n × BranchCode r c n R 4 ↦
                let res := p.2.eval p.1
                let E := pairsToEdgeSet (res.2.2 ++ extra res.2.1)
                if (IsValidBipartiteEdgeSet E ∧ E.card = p.2.totalFresh + 2) ∧
                    H.containsEdgeSet E then
                  (randomLiftPMF r c n H).toReal
                else 0)
              (fun _ _ ↦ by dsimp; split_ifs <;> positivity) (Finset.mem_univ (root, cd))
            simpa [hval, hcard, hcont] using hle
          · exact Finset.sum_nonneg fun _ _ ↦ by dsimp; split_ifs <;> positivity
      _ = ∑ p : ConstraintVertex r c n × BranchCode r c n R 4,
            let res := p.2.eval p.1
            let E := pairsToEdgeSet (res.2.2 ++ extra res.2.1)
            if IsValidBipartiteEdgeSet E ∧ E.card = p.2.totalFresh + 2 then
              ∑ H : ConstraintLift r c n,
                if H.containsEdgeSet E then (randomLiftPMF r c n H).toReal else 0
            else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          dsimp only
          split_ifs with h
          · exact Finset.sum_congr rfl fun H _ ↦ by simp [h]
          · exact Finset.sum_eq_zero fun H _ ↦ by simp [h]
      _ = _ := Fintype.sum_prod_type _
  have hper_root : ∀ root : ConstraintVertex r c n,
      (∑ cd : BranchCode r c n R 4,
        let res := cd.eval root
        let E := pairsToEdgeSet (res.2.2 ++ extra res.2.1)
        if IsValidBipartiteEdgeSet E ∧ E.card = cd.totalFresh + 2 then
          ∑ H : ConstraintLift r c n,
            if H.containsEdgeSet E then (randomLiftPMF r c n H).toReal else 0
        else 0) ≤
      (((4 * ℓ + 1 : ℕ) : ℝ) ^ 4) * (((1 + 16 * ℓ : ℕ) : ℝ) ^ 4) *
        ((2 * (r + c : ℕ) : ℝ) ^ (16 * ℓ)) * (2 / (n : ℝ)) ^ 2 := by
    intro root
    let eqv : BranchCode r c n R 4 ≃
        (lens : Fin 4 → Fin (R + 1)) ×
          ((Fin 4 → Fin (1 + 4 * R)) × ((b : Fin 4) → Fin (lens b).1 → ConstraintVertex r c n)) :=
      { toFun := fun cd ↦ ⟨cd.lens, cd.attach, cd.fresh⟩
        invFun := fun x ↦ ⟨x.1, x.2.1, x.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Equiv.sum_comp eqv.symm, Fintype.sum_sigma]
    have hbase_ge : (1 : ℝ) ≤ (2 * (r + c : ℕ) : ℝ) := by
      have : (1 : ℕ) ≤ 2 * (r + c) := by omega
      exact_mod_cast this
    calc ∑ lens : Fin 4 → Fin (R + 1), _
        ≤ ∑ _lens : Fin 4 → Fin (R + 1),
            (((1 + 4 * R : ℕ) : ℝ) ^ 4) * ((2 * (r + c : ℕ) : ℝ) ^ (4 * R)) *
              (2 / (n : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun lens _ ↦ ?_
          have hfl := sum_prob_branchCode_fixed_lens (t := 2) root lens extra hn hn0
          have hs_le : ∑ b : Fin 4, (lens b).1 ≤ 4 * R := by
            calc ∑ b : Fin 4, (lens b).1 ≤ ∑ _b : Fin 4, R :=
                  Finset.sum_le_sum fun b _ ↦ Nat.lt_succ_iff.mp (lens b).isLt
              _ = 4 * R := by simp
          exact hfl.trans (by gcongr)
      _ = (((4 * ℓ + 1 : ℕ) : ℝ) ^ 4) * (((1 + 16 * ℓ : ℕ) : ℝ) ^ 4) *
            ((2 * (r + c : ℕ) : ℝ) ^ (16 * ℓ)) * (2 / (n : ℝ)) ^ 2 := by
          have h16 : 4 * R = 16 * ℓ := by dsimp [R]; omega
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, h16, R]
          ring
  refine h1.trans ?_
  calc ∑ root : ConstraintVertex r c n, _
      ≤ ∑ _root : ConstraintVertex r c n,
          (((4 * ℓ + 1 : ℕ) : ℝ) ^ 4) * (((1 + 16 * ℓ : ℕ) : ℝ) ^ 4) *
            ((2 * (r + c : ℕ) : ℝ) ^ (16 * ℓ)) * (2 / (n : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun root _ ↦ hper_root root
    _ = (((r + c : ℕ) : ℝ) * (n : ℝ)) *
          ((((4 * ℓ + 1 : ℕ) : ℝ) ^ 4) * (((1 + 16 * ℓ : ℕ) : ℝ) ^ 4) *
            ((2 * (r + c : ℕ) : ℝ) ^ (16 * ℓ)) * (2 / (n : ℝ)) ^ 2) := by
        have hcv : (Fintype.card (ConstraintVertex r c n) : ℝ) = ((r + c : ℕ) : ℝ) * (n : ℝ) := by
          change (Fintype.card ((Fin r × Fin n) ⊕ (Fin c × Fin n)) : ℝ) = _
          simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
          ring
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcv]
    _ = 4 * ((r + c : ℕ) : ℝ) * (((4 * ℓ + 1 : ℕ) : ℝ) ^ 4) * (((1 + 16 * ℓ : ℕ) : ℝ) ^ 4) *
          ((2 * (r + c : ℕ) : ℝ) ^ (16 * ℓ)) / (n : ℝ) := by
        have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        field_simp [hn_ne]
        ring

/-- Explicit universal tangle-free constant `κ(r, c) > 0` for Proposition 64. -/
noncomputable def tangleFreeKappa (r c : ℕ) : ℝ :=
  1 / (3200 * Real.log (2 * ((r + c : ℕ) : ℝ) + 2))

theorem tangleFreeKappa_pos (r c : ℕ) : 0 < tangleFreeKappa r c := by
  unfold tangleFreeKappa
  have hgt : (1 : ℝ) < 2 * ((r + c : ℕ) : ℝ) + 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) (r + c)]
  have hlog : 0 < Real.log (2 * ((r + c : ℕ) : ℝ) + 2) := Real.log_pos hgt
  positivity

/-- **Proposition 64**: With `κ = tangleFreeKappa r c > 0`, for any `ℓ ≤ κ · log n`, a random
`n`-lift `H ~ randomLiftPMF r c n` is `ℓ`-tangle-free except with probability `O(1 / n^0.99)`. -/
theorem prob_not_isTangleFree_le (r c : ℕ) (hrc : 1 ≤ r + c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n ℓ : ℕ), 1 ≤ n → (ℓ : ℝ) ≤ tangleFreeKappa r c * Real.log (n : ℝ) →
      (∑ H : ConstraintLift r c n,
          if @decide (¬ IsTangleFree H.bipartiteGraph ℓ) (Classical.propDecidable _) then
            (randomLiftPMF r c n H).toReal
          else 0) ≤ C / ((n : ℝ) ^ (99 / 100 : ℝ)) := by
  classical
  -- Elementary bound: `Real.log x ≤ x ^ a / a` for `x ≥ 1, a > 0`.
  have hlog_pow : ∀ (x a : ℝ), 1 ≤ x → 0 < a → Real.log x ≤ x ^ a / a := by
    intro x a hx ha
    have hx_pos : 0 < x := by linarith
    have h1 : a * Real.log x ≤ x ^ a := by
      have h2 := Real.add_one_le_exp (a * Real.log x)
      have h3 : Real.exp (a * Real.log x) = x ^ a := by
        rw [Real.rpow_def_of_pos hx_pos, mul_comm]
      linarith
    exact (le_div_iff₀ ha).mpr (by linarith)
  -- For `n ≥ 1` and `ℓ ≤ κ log n`:
  -- `(2(r+c))^(16 ℓ) ≤ n^(1/200)` and `(16 ℓ + 1)^8 ≤ C₁ * n^(1/200)`, giving `C / n^0.99`.
  let base : ℝ := 2 * ((r + c : ℕ) : ℝ) + 2
  have hbase_gt1 : (1 : ℝ) < base := by
    dsimp [base]; linarith [Nat.cast_nonneg (α := ℝ) (r + c)]
  have hlog_base_pos : 0 < Real.log base := Real.log_pos hbase_gt1
  let κ := tangleFreeKappa r c
  have hκ_pos : 0 < κ := tangleFreeKappa_pos r c
  -- Pick `C` large enough to cover BOTH small `n` (`n < 64 ℓ + 4` cannot happen once `n ≥ 100`)
  -- and large `n`!
  let C_poly : ℝ := (1 + 16 * κ * 1600) ^ 8
  let C : ℝ := max (1000 : ℝ) (4 * ((r + c : ℕ) : ℝ) * C_poly)
  refine ⟨C, by positivity, fun n ℓ hn1 hℓ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  by_cases hsmall : n < 2 * (4 * (4 * ℓ) + 2)
  · -- When `n < 32 ℓ + 4`, we must have `n ≤ 100`, hence `C / n^0.99 ≥ 1000 / 100 ≥ 1 ≥ Pr[...]`.
    have hprob_le1 : (∑ H : ConstraintLift r c n,
          if @decide (¬ IsTangleFree H.bipartiteGraph ℓ) (Classical.propDecidable _) then
            (randomLiftPMF r c n H).toReal
          else 0) ≤ 1 := by
      calc _ ≤ ∑ H : ConstraintLift r c n, (randomLiftPMF r c n H).toReal :=
            Finset.sum_le_sum fun H _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
        _ = 1 := by
            have hsum := (randomLiftPMF r c n).tsum_coe
            rw [tsum_fintype] at hsum
            have hne : ∀ H ∈ (Finset.univ : Finset (ConstraintLift r c n)),
                randomLiftPMF r c n H ≠ ⊤ := fun H _ ↦ (randomLiftPMF r c n).apply_ne_top H
            rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log base := by
      have h2 : (2 : ℝ) ≤ base := by dsimp [base]; linarith [Nat.cast_nonneg (α := ℝ) (r + c)]
      have hlog_ge := Real.log_le_log (by norm_num) h2
      have hhalf : Real.log (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by norm_num)
      rw [one_div, Real.log_inv] at hhalf
      linarith
    have hκ_le : κ ≤ 1 / 1600 := by
      dsimp [κ, tangleFreeKappa]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hlogn_le : Real.log (n : ℝ) ≤ (n : ℝ) := by
      have := Real.log_le_sub_one_of_pos hn_pos
      linarith
    have hℓ_le : (ℓ : ℝ) ≤ (n : ℝ) / 1600 := by
      calc (ℓ : ℝ) ≤ κ * Real.log (n : ℝ) := hℓ
        _ ≤ (1 / 1600) * (n : ℝ) :=
            mul_le_mul hκ_le hlogn_le (Real.log_nonneg hn_ge1) (by norm_num)
        _ = (n : ℝ) / 1600 := by ring
    have hn_lt10 : (n : ℝ) < 10 := by
      have hsm : (n : ℝ) < ((2 * (4 * (4 * ℓ) + 2) : ℕ) : ℝ) := by exact_mod_cast hsmall
      push_cast at hsm
      linarith
    have hpow_le : (n : ℝ) ^ (99 / 100 : ℝ) ≤ (n : ℝ) := by
      calc (n : ℝ) ^ (99 / 100 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    have hC_ge : 1 ≤ C / (n : ℝ) ^ (99 / 100 : ℝ) := by
      rw [one_le_div (Real.rpow_pos_of_pos hn_pos _)]
      have : (1000 : ℝ) ≤ C := le_max_left _ _
      linarith
    exact hprob_le1.trans hC_ge
  · push Not at hsmall
    have hexp := prob_not_isTangleFree_explicit hrc hsmall hn1
    refine hexp.trans ?_
    -- Bound `(2(r+c))^(16ℓ) ≤ n^(1/200)`
    have hpow_base : ((2 * (r + c : ℕ) : ℝ) ^ (16 * ℓ)) ≤ (n : ℝ) ^ (1 / 200 : ℝ) := by
      have h1 : (2 * (r + c : ℕ) : ℝ) ≤ base := by dsimp [base]; linarith
      calc ((2 * (r + c : ℕ) : ℝ) ^ (16 * ℓ)) ≤ base ^ (16 * ℓ) :=
            pow_le_pow_left₀ (by positivity) h1 _
        _ = Real.exp (((16 * ℓ : ℕ) : ℝ) * Real.log base) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm]
        _ ≤ Real.exp ((1 / 200 : ℝ) * Real.log (n : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have h16 : (((16 * ℓ : ℕ) : ℝ)) * Real.log base ≤
                16 * (κ * Real.log (n : ℝ)) * Real.log base := by
              push_cast
              nlinarith [hlog_base_pos]
            have hcancel : 16 * (κ * Real.log (n : ℝ)) * Real.log base =
                (1 / 200 : ℝ) * Real.log (n : ℝ) := by
              have hκ_eq : κ = (3200 * Real.log base)⁻¹ := by
                simp [κ, tangleFreeKappa, base, one_div]
              rw [hκ_eq, mul_inv]
              have hne : Real.log base ≠ 0 := hlog_base_pos.ne'
              calc 16 * ((3200⁻¹ * (Real.log base)⁻¹) * Real.log (n : ℝ)) * Real.log base
                  = (16 * 3200⁻¹) * ((Real.log base)⁻¹ * Real.log base) * Real.log (n : ℝ) := by
                    ring
                _ = (1 / 200 : ℝ) * 1 * Real.log (n : ℝ) := by
                    rw [inv_mul_cancel₀ hne]; norm_num
                _ = (1 / 200 : ℝ) * Real.log (n : ℝ) := by ring
            linarith
        _ = (n : ℝ) ^ (1 / 200 : ℝ) := by
            rw [Real.rpow_def_of_pos hn_pos, mul_comm]
    -- Bound `(4ℓ + 1)^4 * (1 + 16ℓ)^4 ≤ (1 + 16ℓ)^8 ≤ C_poly * n^(1/200)`
    have hpoly : (((4 * ℓ + 1 : ℕ) : ℝ) ^ 4) * (((1 + 16 * ℓ : ℕ) : ℝ) ^ 4) ≤
        C_poly * (n : ℝ) ^ (1 / 200 : ℝ) := by
      have hle1 : ((4 * ℓ + 1 : ℕ) : ℝ) ≤ ((1 + 16 * ℓ : ℕ) : ℝ) := by
        exact_mod_cast (show 4 * ℓ + 1 ≤ 1 + 16 * ℓ by omega)
      have hlog_n := hlog_pow (n : ℝ) (1 / 1600 : ℝ) hn_ge1 (by norm_num)
      have hn_rpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 1600 : ℝ) :=
        Real.one_le_rpow hn_ge1 (by norm_num)
      have h16ℓ : ((1 + 16 * ℓ : ℕ) : ℝ) ≤ (1 + 16 * κ * 1600) * (n : ℝ) ^ (1 / 1600 : ℝ) := by
        push_cast
        have hstep : 16 * (ℓ : ℝ) ≤ 16 * κ * 1600 * (n : ℝ) ^ (1 / 1600 : ℝ) := by
          have : Real.log (n : ℝ) ≤ 1600 * (n : ℝ) ^ (1 / 1600 : ℝ) := by
            have := hlog_n; linarith
          nlinarith [hℓ, hκ_pos]
        nlinarith
      calc (((4 * ℓ + 1 : ℕ) : ℝ) ^ 4) * (((1 + 16 * ℓ : ℕ) : ℝ) ^ 4)
          ≤ (((1 + 16 * ℓ : ℕ) : ℝ) ^ 4) * (((1 + 16 * ℓ : ℕ) : ℝ) ^ 4) := by gcongr
        _ = ((1 + 16 * ℓ : ℕ) : ℝ) ^ 8 := by ring
        _ ≤ ((1 + 16 * κ * 1600) * (n : ℝ) ^ (1 / 1600 : ℝ)) ^ 8 :=
            pow_le_pow_left₀ (by positivity) h16ℓ 8
        _ = C_poly * ((n : ℝ) ^ (1 / 1600 : ℝ)) ^ 8 := by rw [mul_pow]
        _ = C_poly * (n : ℝ) ^ (1 / 200 : ℝ) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 1600 : ℝ)) 8,
              ← Real.rpow_mul hn_pos.le]
            norm_num
    -- Combine: `4 (r+c) * (C_poly * n^(1/200)) * n^(1/200) / n ≤ C / n^(99/100)`!
    have hC_ge : 4 * ((r + c : ℕ) : ℝ) * C_poly ≤ C := le_max_right _ _
    have hpow_comb : (n : ℝ) ^ (1 / 200 : ℝ) * (n : ℝ) ^ (1 / 200 : ℝ) / (n : ℝ) =
        1 / (n : ℝ) ^ (99 / 100 : ℝ) := by
      rw [← Real.rpow_add hn_pos]
      have h99 : (1 / 200 : ℝ) + 1 / 200 = 1 / 100 := by norm_num
      rw [h99, div_eq_div_iff hn_pos.ne' (Real.rpow_pos_of_pos hn_pos _).ne', one_mul,
        ← Real.rpow_add hn_pos]
      have h100 : (1 / 100 : ℝ) + 99 / 100 = 1 := by norm_num
      rw [h100, Real.rpow_one]
    calc 4 * ((r + c : ℕ) : ℝ) * (((4 * ℓ + 1 : ℕ) : ℝ) ^ 4) * (((1 + 16 * ℓ : ℕ) : ℝ) ^ 4) *
            ((2 * (r + c : ℕ) : ℝ) ^ (16 * ℓ)) / (n : ℝ)
        = 4 * ((r + c : ℕ) : ℝ) *
            ((((4 * ℓ + 1 : ℕ) : ℝ) ^ 4) * (((1 + 16 * ℓ : ℕ) : ℝ) ^ 4)) *
            ((2 * (r + c : ℕ) : ℝ) ^ (16 * ℓ)) / (n : ℝ) := by ring
      _ ≤ 4 * ((r + c : ℕ) : ℝ) * (C_poly * (n : ℝ) ^ (1 / 200 : ℝ)) *
            (n : ℝ) ^ (1 / 200 : ℝ) / (n : ℝ) := by
          gcongr
      _ = (4 * ((r + c : ℕ) : ℝ) * C_poly) *
            ((n : ℝ) ^ (1 / 200 : ℝ) * (n : ℝ) ^ (1 / 200 : ℝ) / (n : ℝ)) := by ring
      _ = (4 * ((r + c : ℕ) : ℝ) * C_poly) / (n : ℝ) ^ (99 / 100 : ℝ) := by
          rw [hpow_comb, mul_one_div]
      _ ≤ C / (n : ℝ) ^ (99 / 100 : ℝ) := by gcongr

/-! ### Theorem 24 / Theorem 48: SDP witness matrices with high probability -/

/-- **Theorem 24 / Theorem 48** (with exact vertex count `|V(I_n)| = r · n`):
For any `c ≥ 2` two-eigenvalue `±1`-weighted atoms `A`, any per-constraint negation law `ν`, and
any `ε > 0`, with probability `1 - o_n(1)` over `(H, ξ) ~ randomSignedLiftPMF ν n` there exist
positive semidefinite unit-diagonal matrices `M₊, M₋` achieving
`tr(A_{I_n} M₊) ≥ (λ₁ + λ₂ + r_X - ε) · (r n)` and
`tr(A_{I_n} M₋) ≤ (λ₁ + λ₂ - r_X + ε) · (r n)`. -/
theorem exists_sdp_witness_whp {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (hpm : ∀ j, IsPmOneMatrix (A j)) (hc : 2 ≤ c) (hr : 1 ≤ r)
    (ν : Fin c → PMF (Fin r → ℤˣ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      ∑ p : ConstraintLift r c n × SignAssignment r c n,
        if @decide
          (∃ M_pos M_neg : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ,
            M_pos.PosSemidef ∧ (∀ u, M_pos u u = 1) ∧
            (lam₁ + lam₂ + rX lam₁ lam₂ c - ε) * ((r * n : ℕ) : ℝ) ≤
              Matrix.trace (instanceAdjMatrix A p.1 p.2 * M_pos) ∧
            M_neg.PosSemidef ∧ (∀ u, M_neg u u = 1) ∧
            Matrix.trace (instanceAdjMatrix A p.1 p.2 * M_neg) ≤
              (lam₁ + lam₂ - rX lam₁ lam₂ c + ε) * ((r * n : ℕ) : ℝ))
          (Classical.propDecidable _)
        then (randomSignedLiftPMF ν n p).toReal
        else 0) atTop (𝓝 1) := by
  classical
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hc1_pos : (0 : ℝ) < (c : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  -- Choose radius `L ≥ 1` so the truncation error on BOTH `s = +1` and `s = -1` is `≤ ε / 2`.
  let V_pos : ℝ := lam₁ + lam₂ + rX lam₁ lam₂ c
  let V_neg : ℝ := lam₁ + lam₂ - rX lam₁ lam₂ c
  let Vmax : ℝ := max |V_pos| |V_neg| + 1
  obtain ⟨L, hLgt⟩ := exists_nat_gt (((c : ℝ) - 1) * Vmax / ((c : ℝ) * (ε / 2)) + 1)
  have hL1 : 1 ≤ L := by
    have h1 : (1 : ℝ) < (L : ℝ) := by
      have : (0 : ℝ) ≤ ((c : ℝ) - 1) * Vmax / ((c : ℝ) * (ε / 2)) := by positivity
      linarith
    exact_mod_cast h1.le
  let fac : ℝ := (c : ℝ) * (L : ℝ) / ((c : ℝ) * (L : ℝ) + ((c : ℝ) - 1))
  have hfac_pos : 0 < fac := by dsimp [fac]; positivity
  have hfac_le1 : fac ≤ 1 := by
    dsimp [fac]
    rw [div_le_one (by positivity)]
    linarith
  have htrunc_err : ∀ V : ℝ, |V| ≤ Vmax → |fac * V - V| ≤ ε / 2 := by
    intro V hV
    have hden_pos : (0 : ℝ) < (c : ℝ) * (L : ℝ) + ((c : ℝ) - 1) := by positivity
    have hdiff : fac * V - V = -(((c : ℝ) - 1) / ((c : ℝ) * (L : ℝ) + ((c : ℝ) - 1))) * V := by
      dsimp [fac]; field_simp [hden_pos.ne']; ring
    rw [hdiff, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    have h1 : ((c : ℝ) - 1) * Vmax / ((c : ℝ) * (ε / 2)) < (L : ℝ) := by linarith
    have h2 : ((c : ℝ) - 1) * Vmax < (c : ℝ) * (L : ℝ) * (ε / 2) := by
      have := (div_lt_iff₀ (by positivity)).mp h1
      linarith
    have h3 : ((c : ℝ) - 1) * |V| ≤ ((c : ℝ) * (L : ℝ) + ((c : ℝ) - 1)) * (ε / 2) := by
      nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    linarith [h3]
  -- Bad-vertex budget `B_L := Vmax + (c * r) * (c * r + 1)^L > 0`.
  let K : ℕ := 2 * L + 1
  let B_L : ℝ := Vmax + ((c * r : ℕ) : ℝ) * (((c * r + 1 : ℕ) : ℝ) ^ L)
  have hBL_pos : 0 < B_L := by dsimp [B_L, Vmax]; positivity
  -- Constant upper bound on `E[#(K-bad)]` from Lemma 59.
  let C_bad : ℝ :=
    2 * (r : ℝ) * (((2 * K + 1 : ℕ) : ℝ) ^ 2) * (((1 + 4 * K : ℕ) : ℝ) ^ 2) *
      ((2 * (r + c : ℕ) : ℝ) ^ (4 * K))
  -- Show failure probability is `≤ (2 * C_bad * B_L / (ε * r)) / n → 0`!
  let failBound (n : ℕ) : ℝ := (2 * C_bad * B_L / (ε * (r : ℝ))) / (n : ℝ)
  have htend_fail : Tendsto failBound atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [failBound, div_eq_mul_inv] using hinv.const_mul (2 * C_bad * B_L / (ε * (r : ℝ)))
  have htend_lb : Tendsto (fun n : ℕ ↦ 1 - failBound n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub htend_fail
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lb tendsto_const_nhds ?_ ?_
  · -- Eventually `1 - failBound n ≤ Pr[good]`
    filter_upwards [Filter.eventually_ge_atTop (8 * K + 2)] with n hn
    have hn0 : 0 < n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
    -- Marginal over `H`: whenever `#(K-bad) ≤ (ε / (2 B_L)) * (r n)`, both `M₊, M₋` work for
    -- every signing `ξ`.
    let thresh : ℝ := (ε / (2 * B_L)) * ((r * n : ℕ) : ℝ)
    have hthresh_pos : 0 < thresh := by
      dsimp [thresh]
      have : (0 : ℝ) < ((r * n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hr hn0
      positivity
    have hgood_of_small : ∀ (H : ConstraintLift r c n) (ξ : SignAssignment r c n),
        ((@Finset.filter _ (IsLBad H K) (Classical.decPred _) Finset.univ).card : ℝ) < thresh →
        ∃ M_pos M_neg : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ,
          M_pos.PosSemidef ∧ (∀ u, M_pos u u = 1) ∧
          (lam₁ + lam₂ + rX lam₁ lam₂ c - ε) * ((r * n : ℕ) : ℝ) ≤
            Matrix.trace (instanceAdjMatrix A H ξ * M_pos) ∧
          M_neg.PosSemidef ∧ (∀ u, M_neg u u = 1) ∧
          Matrix.trace (instanceAdjMatrix A H ξ * M_neg) ≤
            (lam₁ + lam₂ - rX lam₁ lam₂ c + ε) * ((r * n : ℕ) : ℝ) := by
      intro H ξ hsmall
      refine ⟨sdpWitnessMatrix A H ξ lam₁ lam₂ 1 L, sdpWitnessMatrix A H ξ lam₁ lam₂ (-1) L,
        sdpWitnessMatrix_posSemidef _ _ _ _ _ _ _,
        sdpWitnessMatrix_diag hA hc (by norm_num) H ξ L, ?_,
        sdpWitnessMatrix_posSemidef _ _ _ _ _ _ _,
        sdpWitnessMatrix_diag hA hc (by norm_num) H ξ L, ?_⟩
      · have hdet := abs_trace_instanceAdjMatrix_mul_sdpWitnessMatrix_sub_le
          hA hpm hc (by norm_num : (1 : ℝ) ^ 2 = 1) H ξ hL1
        dsimp only at hdet
        have hVeq : ((c : ℝ) * (L : ℝ) / ((c : ℝ) * (L : ℝ) + ((c : ℝ) - 1))) *
            (lam₁ + lam₂ + 1 * rX lam₁ lam₂ c) = fac * V_pos := by dsimp [fac, V_pos]; ring
        rw [hVeq] at hdet
        have htr := htrunc_err V_pos (by dsimp [Vmax]; linarith [le_max_left |V_pos| |V_neg|])
        have hbad_err :
            ((@Finset.filter _ (IsLBad H K) (Classical.decPred _) Finset.univ).card : ℝ) *
            (|fac * V_pos| + ((c * r : ℕ) : ℝ) * (((c * r + 1 : ℕ) : ℝ) ^ L)) ≤
            (ε / 2) * ((r * n : ℕ) : ℝ) := by
          have hfV : |fac * V_pos| ≤ Vmax := by
            rw [abs_mul, abs_of_pos hfac_pos]
            calc fac * |V_pos| ≤ 1 * |V_pos| :=
                  mul_le_mul_of_nonneg_right hfac_le1 (abs_nonneg _)
              _ ≤ Vmax := by dsimp [Vmax]; linarith [le_max_left |V_pos| |V_neg|]
          have hcoef : |fac * V_pos| + ((c * r : ℕ) : ℝ) * (((c * r + 1 : ℕ) : ℝ) ^ L) ≤ B_L := by
            dsimp [B_L]; linarith
          calc _ ≤ thresh * B_L :=
                mul_le_mul hsmall.le hcoef (by positivity) hthresh_pos.le
            _ = (ε / 2) * ((r * n : ℕ) : ℝ) := by
                dsimp [thresh]; field_simp [hBL_pos.ne']
        have habs_lo := (abs_le.mp hdet).1
        have habs_tr := (abs_le.mp htr).1
        have hrn_nn : (0 : ℝ) ≤ ((r * n : ℕ) : ℝ) := Nat.cast_nonneg _
        have hmul_tr : -(ε / 2) * ((r * n : ℕ) : ℝ) ≤ (fac * V_pos - V_pos) * ((r * n : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right habs_tr hrn_nn
        dsimp [V_pos] at hmul_tr habs_lo hbad_err ⊢
        linarith
      · have hdet := abs_trace_instanceAdjMatrix_mul_sdpWitnessMatrix_sub_le
          hA hpm hc (by norm_num : (-1 : ℝ) ^ 2 = 1) H ξ hL1
        dsimp only at hdet
        have hVeq : ((c : ℝ) * (L : ℝ) / ((c : ℝ) * (L : ℝ) + ((c : ℝ) - 1))) *
            (lam₁ + lam₂ + (-1) * rX lam₁ lam₂ c) = fac * V_neg := by dsimp [fac, V_neg]; ring
        rw [hVeq] at hdet
        have htr := htrunc_err V_neg (by dsimp [Vmax]; linarith [le_max_right |V_pos| |V_neg|])
        have hbad_err :
            ((@Finset.filter _ (IsLBad H K) (Classical.decPred _) Finset.univ).card : ℝ) *
            (|fac * V_neg| + ((c * r : ℕ) : ℝ) * (((c * r + 1 : ℕ) : ℝ) ^ L)) ≤
            (ε / 2) * ((r * n : ℕ) : ℝ) := by
          have hfV : |fac * V_neg| ≤ Vmax := by
            rw [abs_mul, abs_of_pos hfac_pos]
            calc fac * |V_neg| ≤ 1 * |V_neg| :=
                  mul_le_mul_of_nonneg_right hfac_le1 (abs_nonneg _)
              _ ≤ Vmax := by dsimp [Vmax]; linarith [le_max_right |V_pos| |V_neg|]
          have hcoef : |fac * V_neg| + ((c * r : ℕ) : ℝ) * (((c * r + 1 : ℕ) : ℝ) ^ L) ≤ B_L := by
            dsimp [B_L]; linarith
          calc _ ≤ thresh * B_L :=
                mul_le_mul hsmall.le hcoef (by positivity) hthresh_pos.le
            _ = (ε / 2) * ((r * n : ℕ) : ℝ) := by
                dsimp [thresh]; field_simp [hBL_pos.ne']
        have habs_hi := (abs_le.mp hdet).2
        have habs_tr := (abs_le.mp htr).2
        have hrn_nn : (0 : ℝ) ≤ ((r * n : ℕ) : ℝ) := Nat.cast_nonneg _
        have hmul_tr : (fac * V_neg - V_neg) * ((r * n : ℕ) : ℝ) ≤ (ε / 2) * ((r * n : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right habs_tr hrn_nn
        dsimp [V_neg] at hmul_tr habs_hi hbad_err ⊢
        linarith
    -- Sum over `ξ` collapses `randomSignedLiftPMF ν n (H, ξ)` to `randomLiftPMF r c n H`!
    have hsign_sum : ∑ ξ : SignAssignment r c n,
        (∏ f : Fin c × Fin n, ν f.1 (ξ f)).toReal = 1 := by
      have htsum : ∑ ξ : SignAssignment r c n, ∏ f : Fin c × Fin n, ν f.1 (ξ f) = 1 := by
        rw [← Fintype.prod_sum]
        refine Finset.prod_eq_one fun f _ ↦ ?_
        simpa [tsum_fintype] using (ν f.1).tsum_coe
      have hne : ∀ ξ ∈ (Finset.univ : Finset (SignAssignment r c n)),
          ∏ f : Fin c × Fin n, ν f.1 (ξ f) ≠ ⊤ := fun ξ _ ↦
        ENNReal.prod_ne_top fun f _ ↦ (ν f.1).apply_ne_top (ξ f)
      rw [← ENNReal.toReal_sum hne, htsum, ENNReal.toReal_one]
    let Good (p : ConstraintLift r c n × SignAssignment r c n) : Prop :=
      ∃ M_pos M_neg : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ,
        M_pos.PosSemidef ∧ (∀ u, M_pos u u = 1) ∧
        (lam₁ + lam₂ + rX lam₁ lam₂ c - ε) * ((r * n : ℕ) : ℝ) ≤
          Matrix.trace (instanceAdjMatrix A p.1 p.2 * M_pos) ∧
        M_neg.PosSemidef ∧ (∀ u, M_neg u u = 1) ∧
        Matrix.trace (instanceAdjMatrix A p.1 p.2 * M_neg) ≤
          (lam₁ + lam₂ - rX lam₁ lam₂ c + ε) * ((r * n : ℕ) : ℝ)
    let badCard (H : ConstraintLift r c n) : ℝ :=
      ((@Finset.filter _ (IsLBad H K) (Classical.decPred _) Finset.univ).card : ℝ)
    have hprob_ge : (∑ H : ConstraintLift r c n,
          if badCard H < thresh then (randomLiftPMF r c n H).toReal else 0) ≤
        ∑ p : ConstraintLift r c n × SignAssignment r c n,
          if @decide (Good p) (Classical.propDecidable _) then
            (randomSignedLiftPMF ν n p).toReal
          else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun H _ ↦ ?_
      split_ifs with hsm
      · have hterm : ∀ ξ : SignAssignment r c n,
            (if @decide (Good (H, ξ)) (Classical.propDecidable _) then
              (randomSignedLiftPMF ν n (H, ξ)).toReal
            else 0) =
            (randomLiftPMF r c n H).toReal * (∏ f : Fin c × Fin n, ν f.1 (ξ f)).toReal := by
          intro ξ
          have hg : @decide (Good (H, ξ)) (Classical.propDecidable _) = true :=
            decide_eq_true (hgood_of_small H ξ hsm)
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hg h, randomSignedLiftPMF_apply,
            ENNReal.toReal_mul]
        simp_rw [hterm, ← Finset.mul_sum, hsign_sum, mul_one]
        exact le_rfl
      · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have htot1 : ∑ H : ConstraintLift r c n, (randomLiftPMF r c n H).toReal = 1 := by
      have hsum := (randomLiftPMF r c n).tsum_coe
      rw [tsum_fintype] at hsum
      rw [← ENNReal.toReal_sum (fun H _ ↦ (randomLiftPMF r c n).apply_ne_top H), hsum,
        ENNReal.toReal_one]
    have hcomp : (∑ H : ConstraintLift r c n,
          if badCard H < thresh then (randomLiftPMF r c n H).toReal else 0) =
        1 - ∑ H : ConstraintLift r c n,
          if thresh ≤ badCard H then (randomLiftPMF r c n H).toReal else 0 := by
      have hadd : (∑ H : ConstraintLift r c n,
            if badCard H < thresh then (randomLiftPMF r c n H).toReal else 0) +
          (∑ H : ConstraintLift r c n,
            if thresh ≤ badCard H then (randomLiftPMF r c n H).toReal else 0) = 1 := by
        rw [← Finset.sum_add_distrib, ← htot1]
        refine Finset.sum_congr rfl fun H _ ↦ ?_
        by_cases h : badCard H < thresh
        · simp [h, not_le.mpr h]
        · simp [h, not_lt.mp h]
      linarith
    have hmarkov := prob_card_isLBad_ge_le (r := r) (c := c) (n := n) (K := K) hthresh_pos hn hn0
    have hfail_eq : C_bad / thresh = failBound n := by
      dsimp [C_bad, thresh, failBound]
      rw [Nat.cast_mul]
      field_simp [hε.ne', hr_pos.ne', hn_pos.ne', hBL_pos.ne']
    change 1 - failBound n ≤ ∑ p : ConstraintLift r c n × SignAssignment r c n,
      if @decide (Good p) (Classical.propDecidable _) then
        (randomSignedLiftPMF ν n p).toReal
      else 0
    linarith
  · -- Always `Pr[good] ≤ 1`
    refine Filter.Eventually.of_forall fun n ↦ ?_
    calc _ ≤ ∑ p : ConstraintLift r c n × SignAssignment r c n,
            (randomSignedLiftPMF ν n p).toReal :=
          Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
      _ = 1 := by
          have hsum := (randomSignedLiftPMF ν n).tsum_coe
          rw [tsum_fintype] at hsum
          rw [← ENNReal.toReal_sum (fun p _ ↦ (randomSignedLiftPMF ν n).apply_ne_top p), hsum,
            ENNReal.toReal_one]

end Papers.lipics_stacs_2020_50
