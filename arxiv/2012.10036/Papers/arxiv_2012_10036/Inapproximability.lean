module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palash Dey, Suman Kalyan Maity, Sourav
   Medya, Arlei Silva, "Network Robustness via Global k-cores", arXiv:2012.10036,
   https://arxiv.org/abs/2012.10036. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import Papers.arxiv_2012_10036.Defs
public import Papers.arxiv_2012_10036.InapproxGadget

import CslibFrontier.Computability.Complexity.Problems.SetCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Papers.arxiv_2012_10036.SetCoverGadget
import Papers.arxiv_2012_10036.SetCoverW2Hard

/-!
# Inapproximability of TMCV (`arXiv:2012.10036`, Theorem 3)

Formalizes **Theorem 3** (`\label{thm:inapprox_tmcv}`, `main.tex:530-555`) of Palash Dey, Suman
Kalyan Maity, Sourav Medya, and Arlei Silva, *Network Robustness via Global k-cores*
(`arXiv:2012.10036`), addressing both the literal printed exponents and the sharp repaired regime:

- **Refutation of the literal printed `l₁ > 1, l₂ > 1` statement**: `main.tex:532-535` states that
  for any constants `l₁ > 1` and `l₂ > 1`, TMCV is `NP`-hard to approximate within
  `m^{-l₁} n^{-l₂}` even when `D(G) ≥ 3`. However, whenever `l₁ ≥ 0` and `l₂ ≥ 1` (in particular
  `l₁ > 1, l₂ > 1`), `m^{-l₁} n^{-l₂} ≤ 1 / n`, and TMCV admits an explicit polynomial-time
  `(1 / n)`-approximation algorithm (`tmcvOneOverNApprox`, `tmcv_polyTime_approx_of_ge_one`).
  Consequently, for all `l₁ ≥ 0, l₂ ≥ 1` with `l₁ > 0 ∨ l₂ > 1` (and in particular for all
  `l₁ > 1, l₂ > 1`), the gap problem `gapTMCV l₁ l₂` lies in `PromiseP`
  (`gapTMCV_mem_PromiseP_of_gt_one`) and cannot be `NP`-hard unless `P = NP`
  (`P_eq_NP_of_gapTMCV_npHard_of_gt_one`, `gapTMCV_not_npHard_of_gt_one`).
- **Sharp repair (`0 ≤ l₁, 0 ≤ l₂, 0 < l₁ + l₂ < 1`)**: using the degeneracy-`3` prism-minus-edge
  gadget (`InapproxGadget.lean`), we prove that for every pair of nonnegative constants `l₁, l₂`
  with `0 < l₁ + l₂ < 1`, `gapTMCV l₁ l₂` is `NP`-hard (`gapTMCV_npHard_of_add_lt_one`) under
  standard Lean axioms. (The boundary `l₁ = l₂ = 0` corresponds to exact `TMCV` at `D(G) = 3`,
  proved `NP`-hard in `ParameterizedHardness.lean`.)
-/

public section

namespace Papers.arxiv_2012_10036

open Finset SimpleGraph Cslib.Complexity Turing.MultiTapeTM

section Theorem3

/-! ### Gap Problem Definition and Degeneracy-`3` Size Lower Bounds -/

/-- The gap maximization promise problem for approximating `TMCV` within factor
`m^{-l₁} n^{-l₂}` on graphs with degeneracy `D(G) ≥ 3` (`main.tex:530-535`):
- **YES**: `D(G) ≥ 3` and `tmcvOpt G Γ b ≥ t`.
- **NO**: `D(G) ≥ 3`, `m^{-l₁} n^{-l₂} t < t`, and `tmcvOpt G Γ b ≤ m^{-l₁} n^{-l₂} t`. -/
noncomputable def gapTMCV (l₁ l₂ : ℝ) : PromiseProblem TMCVDecisionInstance :=
  PromiseProblem.restrict
    (PromiseProblem.gapMax
      (fun x => (x.inst.opt : ℝ))
      (fun x => (x.threshold : ℝ))
      (fun x => (x.inst.numEdges : ℝ) ^ (-l₁) * (x.inst.numVertices : ℝ) ^ (-l₂) *
        (x.threshold : ℝ)))
    {x | 3 ≤ x.inst.degeneracy}

private lemma nonempty_verts_of_pos_degeneracy {x : TMCVInstance} (hdeg : 1 ≤ x.degeneracy) :
    Nonempty {v : ℕ // v ∈ x.graph.vertices} := by
  rw [TMCVInstance.degeneracy_eq] at hdeg
  by_contra h
  have : IsEmpty {v : ℕ // v ∈ x.graph.vertices} := not_nonempty_iff.mp h
  have hbot : x.graph.induced = ⊥ := Subsingleton.elim _ _
  rw [hbot, SimpleGraph.degeneracy_bot] at hdeg
  omega

/-- Every graph with degeneracy at least `3` has at least `4` vertices. -/
theorem four_le_numVertices_of_three_le_degeneracy {x : TMCVInstance} (hdeg : 3 ≤ x.degeneracy) :
    4 ≤ x.numVertices := by
  have : Nonempty {v : ℕ // v ∈ x.graph.vertices} :=
    nonempty_verts_of_pos_degeneracy (by omega)
  rw [TMCVInstance.degeneracy_eq] at hdeg
  rw [TMCVInstance.numVertices_eq]
  have hne : (kCoreVerts x.graph.induced 3).Nonempty :=
    (kCoreVerts_nonempty_iff_le_degeneracy x.graph.induced 3).mpr hdeg
  obtain ⟨v, hv⟩ := hne
  have h3 : 3 ≤ ((kCoreVerts x.graph.induced 3).filter (x.graph.induced.Adj v)).card :=
    le_card_filter_adj_kCoreVerts x.graph.induced 3 v hv
  have hsub : insert v ((kCoreVerts x.graph.induced 3).filter (x.graph.induced.Adj v)) ⊆
      Finset.univ := Finset.subset_univ _
  have hnotmem : v ∉ (kCoreVerts x.graph.induced 3).filter (x.graph.induced.Adj v) := by
    simp
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnotmem, Finset.card_univ] at hcard
  omega

/-- Every graph with degeneracy at least `3` has at least `6` edges. -/
theorem six_le_numEdges_of_three_le_degeneracy {x : TMCVInstance} (hdeg : 3 ≤ x.degeneracy) :
    6 ≤ x.numEdges := by
  classical
  have : Nonempty {v : ℕ // v ∈ x.graph.vertices} :=
    nonempty_verts_of_pos_degeneracy (by omega)
  rw [TMCVInstance.degeneracy_eq] at hdeg
  rw [TMCVInstance.numEdges_eq]
  let G := x.graph.induced
  let K3 := kCoreVerts G 3
  have hne : K3.Nonempty := (kCoreVerts_nonempty_iff_le_degeneracy G 3).mpr hdeg
  obtain ⟨v0, hv0⟩ := hne
  have hK4 : 4 ≤ K3.card := by
    have h3 : 3 ≤ (K3.filter (G.Adj v0)).card := le_card_filter_adj_kCoreVerts G 3 v0 hv0
    have hsub : insert v0 (K3.filter (G.Adj v0)) ⊆ K3 := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hv0
      · exact (Finset.mem_filter.mp hw').1
    have hnotmem : v0 ∉ K3.filter (G.Adj v0) := by simp
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnotmem] at hc
    omega
  have hsum_ge : 3 * K3.card ≤ ∑ v ∈ K3, G.degree v := by
    calc 3 * K3.card = ∑ _v ∈ K3, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ K3, G.degree v := by
        refine Finset.sum_le_sum fun v hv => ?_
        have h3 := le_card_filter_adj_kCoreVerts G 3 v hv
        rw [← G.card_neighborFinset_eq_degree]
        exact h3.trans (Finset.card_le_card fun w hw =>
          (G.mem_neighborFinset v w).mpr (Finset.mem_filter.mp hw).2)
  have hsum_le : ∑ v ∈ K3, G.degree v ≤ ∑ v : {w : ℕ // w ∈ x.graph.vertices}, G.degree v :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hhand := G.sum_degrees_eq_twice_card_edges
  change 6 ≤ #G.edgeFinset
  omega

private lemma rpow_neg_lt_one {m n : ℝ} {l₁ l₂ : ℝ} (hm : 1 < m) (hn : 1 < n)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hpos : 0 < l₁ + l₂) :
    m ^ (-l₁) * n ^ (-l₂) < 1 := by
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < n := by linarith
  have h2 : n ^ (-l₂) ≤ 1 := by
    rw [Real.rpow_neg hn0.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hn.le hl₂)
  have h1pos : 0 < m ^ (-l₁) := Real.rpow_pos_of_pos hm0 _
  rcases lt_or_eq_of_le hl₁ with hl1pos | rfl
  · have h1lt : m ^ (-l₁) < 1 := by
      rw [Real.rpow_neg hm0.le]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hm hl1pos)
    calc m ^ (-l₁) * n ^ (-l₂) ≤ m ^ (-l₁) * 1 := mul_le_mul_of_nonneg_left h2 h1pos.le
      _ < 1 := by linarith
  · have hl2pos : 0 < l₂ := by linarith
    have h2lt : n ^ (-l₂) < 1 := by
      rw [Real.rpow_neg hn0.le]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hn hl2pos)
    calc m ^ (-(0 : ℝ)) * n ^ (-l₂) = n ^ (-l₂) := by simp
      _ < 1 := h2lt

/-! ### Part A: Polynomial-Time `(1 / n)`-Approximation and Literal `l₁ > 1, l₂ > 1` Refutation -/

/-- Candidate deletion subset of size at most `x.budget` targeting vertex `v`: up to `x.budget`
candidate neighbors of `v` inside `v`'s own `coreness(v)`-core. -/
@[expose] def targetCandSet (x : TMCVInstance) (v : ℕ) : List ℕ :=
  let V := x.graph.distinctVertices
  let k := corenessList x.graph v
  let K := kCoreListOn x.graph V k
  let cands := V.filter fun w =>
    decide (w ∈ K) && x.graph.adjBool v w && decide (w ∈ x.candidates)
  ((List.range cands.length).filter fun t => decide (t < x.budget)).map fun t => cands.getD t 0

/-- Polynomial-time `(1 / n)`-approximation algorithm for `TMCV`: scans all vertices `v ∈ V` for
one whose targeted candidate deletion achieves positive `tmcvObj`, returning that deletion set (or
`[]` when `opt = 0`). -/
@[expose] def tmcvOneOverNApprox (x : TMCVInstance) : List ℕ :=
  let good := x.graph.distinctVertices.filter fun v =>
    decide (0 < tmcvObjList x.graph (targetCandSet x v))
  if good.length == 0 then [] else targetCandSet x (good.headD 0)

private lemma targetCandSet_mem {x : TMCVInstance} {v w : ℕ} (hw : w ∈ targetCandSet x v) :
    w ∈ x.graph.distinctVertices ∧
      w ∈ kCoreListOn x.graph x.graph.distinctVertices (corenessList x.graph v) ∧
      x.graph.adjBool v w = true ∧ w ∈ x.candidates := by
  simp only [targetCandSet, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at hw
  rcases hw with ⟨t, ⟨ht, _⟩, rfl⟩
  let V := x.graph.distinctVertices
  let k := corenessList x.graph v
  let K := kCoreListOn x.graph V k
  let cands := V.filter fun u =>
    decide (u ∈ K) && x.graph.adjBool v u && decide (u ∈ x.candidates)
  have hmem : cands.getD t 0 ∈ cands := by
    rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
  rcases List.mem_filter.mp hmem with ⟨hwV, hcond⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  exact ⟨hwV, hcond.1.1, hcond.1.2, hcond.2⟩

private lemma targetCandSet_length_le (x : TMCVInstance) (v : ℕ) :
    (targetCandSet x v).length ≤ x.budget := by
  simp only [targetCandSet, List.length_map]
  let cands := x.graph.distinctVertices.filter fun w =>
    decide (w ∈ kCoreListOn x.graph x.graph.distinctVertices (corenessList x.graph v)) &&
      x.graph.adjBool v w && decide (w ∈ x.candidates)
  have hsub : ((List.range cands.length).filter fun t => decide (t < x.budget)).toFinset ⊆
      Finset.range x.budget := by
    intro t ht
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at ht
    exact Finset.mem_range.mpr ht.2
  have hnd : ((List.range cands.length).filter fun t => decide (t < x.budget)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])

/-- `tmcvOneOverNApprox x` always returns a feasible candidate deletion set achieving at most
`x.opt`. -/
theorem tmcvOneOverNApprox_feasible (x : TMCVInstance) :
    ∃ B : Finset {w : ℕ // w ∈ x.graph.vertices},
      B ⊆ x.candFinset ∧ B.card ≤ x.budget ∧
      tmcvObj x.graph.induced B = tmcvObjList x.graph (tmcvOneOverNApprox x) := by
  let S := tmcvOneOverNApprox x
  let B : Finset {w : ℕ // w ∈ x.graph.vertices} := Finset.univ.filter fun u => u.1 ∈ S
  refine ⟨B, ?_, ?_, (tmcvObjList_eq_tmcvObj x.graph S).symm⟩
  · intro u hu
    have huS : u.1 ∈ S := (Finset.mem_filter.mp hu).2
    rw [TMCVInstance.mem_candFinset]
    simp only [S, tmcvOneOverNApprox] at huS
    split_ifs at huS with he
    · simp at huS
    · exact (targetCandSet_mem huS).2.2.2
  · have hcard : B.card ≤ S.length := by
      have h1 : B.card ≤ S.toFinset.card :=
        Finset.card_le_card_of_injOn Subtype.val
          (fun u hu => Finset.mem_coe.mpr (List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2))
          (fun _ _ _ _ h => Subtype.ext h)
      exact h1.trans (List.toFinset_card_le S)
    have hlen : S.length ≤ x.budget := by
      simp only [S, tmcvOneOverNApprox]
      split_ifs
      · simp
      · exact targetCandSet_length_le x _
    exact hcard.trans hlen

/-- The objective achieved by `tmcvOneOverNApprox x` never exceeds `x.opt`. -/
theorem tmcvOneOverNApprox_le_opt (x : TMCVInstance) :
    tmcvObjList x.graph (tmcvOneOverNApprox x) ≤ x.opt := by
  obtain ⟨B, hBΓ, hBb, hEq⟩ := tmcvOneOverNApprox_feasible x
  rw [TMCVInstance.opt_eq, ← hEq]
  exact tmcvObj_le_tmcvOpt x.graph.induced hBΓ hBb

/-- Whenever `0 < x.opt`, `tmcvOneOverNApprox x` affects at least one vertex. -/
theorem tmcvOneOverNApprox_pos_of_opt_pos {x : TMCVInstance} (hpos : 0 < x.opt) :
    1 ≤ tmcvObjList x.graph (tmcvOneOverNApprox x) := by
  rw [TMCVInstance.opt_eq] at hpos
  obtain ⟨B, hBΓ, hBb, hEq⟩ := exists_tmcvObj_eq_tmcvOpt x.graph.induced x.candFinset x.budget
  rw [← hEq, tmcvObj_pos_iff] at hpos
  obtain ⟨v, hvB, hlt⟩ := hpos
  let G := x.graph.induced
  let V := x.graph.distinctVertices
  let k := coreness G v
  let K := kCoreVerts G k
  have hk_eq : corenessList x.graph v.1 = k := corenessList_eq_coreness x.graph v
  let Klist := kCoreListOn x.graph V (corenessList x.graph v.1)
  have hKlist_mem : ∀ u : {w : ℕ // w ∈ x.graph.vertices}, u.1 ∈ Klist ↔ u ∈ K := by
    intro u
    change u.1 ∈ kCoreListOn x.graph V (corenessList x.graph v.1) ↔ u ∈ K
    rw [hk_eq]
    have huV : u.1 ∈ V := Graph.mem_distinctVertices.mpr u.2
    have h1 := mem_kCoreListOn_iff (G := x.graph) x.graph.nodup_distinctVertices k ⟨u.1, huV⟩
    let e : (⟨V, x.graph.edges⟩ : Cslib.Complexity.Graph).induced ≃g G :=
      { toFun := fun z => ⟨z.1, Graph.mem_distinctVertices.mp z.2⟩
        invFun := fun z => ⟨z.1, Graph.mem_distinctVertices.mpr z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    constructor
    · intro hu
      exact (Iso.mem_kCoreVerts_iff e k ⟨u.1, huV⟩).mpr (h1.mp hu)
    · intro hu
      exact h1.mpr ((Iso.mem_kCoreVerts_iff e k ⟨u.1, huV⟩).mp hu)
  let cands := V.filter fun w =>
    decide (w ∈ Klist) && x.graph.adjBool v.1 w && decide (w ∈ x.candidates)
  have hcands_nd : cands.Nodup := x.graph.nodup_distinctVertices.filter _
  let B' : Finset {w : ℕ // w ∈ x.graph.vertices} :=
    Finset.univ.filter fun u => u.1 ∈ targetCandSet x v.1
  let N : Finset {w : ℕ // w ∈ x.graph.vertices} := K.filter (G.Adj v)
  let C : Finset {w : ℕ // w ∈ x.graph.vertices} := N.filter (· ∈ x.candFinset)
  have hC_eq_cands : C.card = cands.length := by
    rw [← List.toFinset_card_of_nodup hcands_nd]
    refine Finset.card_bij (fun u _ => u.1) (fun u hu => ?_) (fun _ _ _ _ h => Subtype.ext h)
      (fun w hw => ?_)
    · rcases Finset.mem_filter.mp hu with ⟨huN, huΓ⟩
      rcases Finset.mem_filter.mp huN with ⟨huK, hadj⟩
      rw [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨Graph.mem_distinctVertices.mpr u.2, ⟨(hKlist_mem u).mpr huK,
        (Graph.adjBool_eq_true_iff x.graph v.1 u.1).mpr (Graph.induced_adj.mp hadj)⟩,
        (TMCVInstance.mem_candFinset x u).mp huΓ⟩
    · rw [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, decide_eq_true_eq] at hw
      rcases hw with ⟨hwV, ⟨hwK, hadj⟩, hwΓ⟩
      let u : {z : ℕ // z ∈ x.graph.vertices} := ⟨w, Graph.mem_distinctVertices.mp hwV⟩
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(hKlist_mem u).mp hwK,
        Graph.induced_adj.mpr ((Graph.adjBool_eq_true_iff x.graph v.1 w).mp hadj)⟩,
        (TMCVInstance.mem_candFinset x u).mpr hwΓ⟩, rfl⟩
  have hB'_sub_N : B' ⊆ N := by
    intro u hu
    have hu' := targetCandSet_mem (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨(hKlist_mem u).mp hu'.2.1,
      Graph.induced_adj.mpr ((Graph.adjBool_eq_true_iff x.graph v.1 u.1).mp hu'.2.2.1)⟩
  have hB'_card : B'.card = min cands.length x.budget := by
    rw [← Finset.card_range (min cands.length x.budget)]
    symm
    refine Finset.card_bij
      (fun t ht =>
        have htc : t < cands.length :=
          lt_of_lt_of_le (Finset.mem_range.mp ht) (Nat.min_le_left _ _)
        ⟨cands.getD t 0, Graph.mem_distinctVertices.mp (by
          have hmem : cands.getD t 0 ∈ cands := by
            rw [List.getD_eq_getElem _ _ htc]; exact List.getElem_mem htc
          exact (List.mem_filter.mp hmem).1)⟩)
      (fun t ht => ?_) (fun t₁ ht₁ t₂ ht₂ hEq => ?_) (fun u hu => ?_)
    · have ht' := Finset.mem_range.mp ht
      have htc : t < cands.length := lt_of_lt_of_le ht' (Nat.min_le_left _ _)
      have htb : t < x.budget := lt_of_lt_of_le ht' (Nat.min_le_right _ _)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [targetCandSet, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨t, ⟨htc, htb⟩, rfl⟩
    · have ht₁c : t₁ < cands.length :=
        lt_of_lt_of_le (Finset.mem_range.mp ht₁) (Nat.min_le_left _ _)
      have ht₂c : t₂ < cands.length :=
        lt_of_lt_of_le (Finset.mem_range.mp ht₂) (Nat.min_le_left _ _)
      have hv := congrArg Subtype.val hEq
      dsimp only at hv
      rw [List.getD_eq_getElem _ _ ht₁c, List.getD_eq_getElem _ _ ht₂c] at hv
      exact (List.Nodup.getElem_inj_iff hcands_nd).mp hv
    · have hmem := (Finset.mem_filter.mp hu).2
      simp only [targetCandSet, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hmem
      rcases hmem with ⟨t, ⟨htc, htb⟩, hget⟩
      exact ⟨t, Finset.mem_range.mpr (lt_min htc htb), Subtype.ext hget⟩
  have hNB_sub_C : N ∩ B ⊆ C := fun u hu => by
    rcases Finset.mem_inter.mp hu with ⟨huN, huB⟩
    exact Finset.mem_filter.mpr ⟨huN, hBΓ huB⟩
  have hNB_le_B' : (N ∩ B).card ≤ B'.card := by
    rw [hB'_card, ← hC_eq_cands]
    exact le_min (Finset.card_le_card hNB_sub_C)
      ((Finset.card_le_card Finset.inter_subset_right).trans hBb)
  have hv_notB' : v ∉ B' := fun hvB' => G.irrefl (Finset.mem_filter.mp (hB'_sub_N hvB')).2
  have hdiffB : (K \ B).filter (G.Adj v) = N \ (N ∩ B) := by
    ext u; simp only [N, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hdiffB' : (K \ B').filter (G.Adj v) = N \ B' := by
    ext u; simp only [N, Finset.mem_filter, Finset.mem_sdiff]; tauto
  have hlt' : #((K \ B').filter (G.Adj v)) < k := by
    have hltG : #((K \ B).filter (G.Adj v)) < k := hlt
    rw [hdiffB', Finset.card_sdiff_of_subset hB'_sub_N]
    rw [hdiffB, Finset.card_sdiff_of_subset Finset.inter_subset_left] at hltG
    omega
  have hv_pos : 0 < tmcvObjList x.graph (targetCandSet x v.1) := by
    rw [tmcvObjList_eq_tmcvObj]
    exact (tmcvObj_pos_iff G B').mpr ⟨v, hv_notB', hlt'⟩
  let good := V.filter fun u => decide (0 < tmcvObjList x.graph (targetCandSet x u))
  have hv_good : v.1 ∈ good :=
    List.mem_filter.mpr ⟨Graph.mem_distinctVertices.mpr v.2, decide_eq_true hv_pos⟩
  have hne : good ≠ [] := List.ne_nil_of_mem hv_good
  cases hg : good with
  | nil => exact absurd hg hne
  | cons w rest =>
    have hw_good : w ∈ good := by rw [hg]; exact List.mem_cons_self
    have hw_pos : 0 < tmcvObjList x.graph (targetCandSet x w) :=
      of_decide_eq_true (List.mem_filter.mp hw_good).2
    have heq_approx : tmcvOneOverNApprox x = targetCandSet x w := by
      simp only [tmcvOneOverNApprox]
      change (if good.length == 0 then [] else targetCandSet x (good.headD 0)) = targetCandSet x w
      rw [hg]; rfl
    rw [heq_approx]
    omega

/-- `opt ≤ |V| · tmcvObjList G (tmcvOneOverNApprox x)` on every TMCV instance. -/
theorem opt_le_numVertices_mul_approx (x : TMCVInstance) :
    x.opt ≤ x.numVertices * tmcvObjList x.graph (tmcvOneOverNApprox x) := by
  by_cases h0 : x.opt = 0
  · rw [h0]; exact Nat.zero_le _
  · have hpos : 1 ≤ tmcvObjList x.graph (tmcvOneOverNApprox x) :=
      tmcvOneOverNApprox_pos_of_opt_pos (Nat.pos_of_ne_zero h0)
    have hle : x.opt ≤ x.numVertices := by
      rw [TMCVInstance.opt_eq, TMCVInstance.numVertices_eq]
      exact tmcvOpt_le_card x.graph.induced x.candFinset x.budget
    calc x.opt ≤ x.numVertices := hle
      _ = x.numVertices * 1 := (Nat.mul_one _).symm
      _ ≤ x.numVertices * tmcvObjList x.graph (tmcvOneOverNApprox x) :=
        Nat.mul_le_mul_left _ hpos

/-- `targetCandSet` is computable in polynomial time. -/
theorem computableInPolyTime_targetCandSet :
    ComputableInPolyTime (fun p : TMCVInstance × ℕ => targetCandSet p.1 p.2)
      (encPair encTMCVInstance encNat) (encList encNat) := by
  unfold targetCandSet
  have hG : ComputableInPolyTime (fun p : TMCVInstance × ℕ => p.1.graph)
      (encPair encTMCVInstance encNat) encGraph :=
    encTMCVInstance_graph_polyTime (ComputableInPolyTime.fst _ _)
  have hΓ : ComputableInPolyTime (fun p : TMCVInstance × ℕ => p.1.candidates)
      (encPair encTMCVInstance encNat) (encList encNat) :=
    encTMCVInstance_candidates_polyTime (ComputableInPolyTime.fst _ _)
  have hb : ComputableInPolyTime (fun p : TMCVInstance × ℕ => p.1.budget)
      (encPair encTMCVInstance encNat) encNat :=
    encTMCVInstance_budget_polyTime (ComputableInPolyTime.fst _ _)
  have hv : ComputableInPolyTime (fun p : TMCVInstance × ℕ => p.2)
      (encPair encTMCVInstance encNat) encNat :=
    ComputableInPolyTime.snd _ _
  have hV : ComputableInPolyTime (fun p : TMCVInstance × ℕ => p.1.graph.distinctVertices)
      (encPair encTMCVInstance encNat) (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp' hG
  have hk : ComputableInPolyTime (fun p : TMCVInstance × ℕ => corenessList p.1.graph p.2)
      (encPair encTMCVInstance encNat) encUnary :=
    computableInPolyTime_corenessList.comp' (hG.prod hv)
  have hK : ComputableInPolyTime
      (fun p : TMCVInstance × ℕ =>
        kCoreListOn p.1.graph p.1.graph.distinctVertices (corenessList p.1.graph p.2))
      (encPair encTMCVInstance encNat) (encList encNat) :=
    computableInPolyTime_kCoreListOn.comp' ((hG.prod hV).prod hk)
  have hcands : ComputableInPolyTime
      (fun p : TMCVInstance × ℕ =>
        p.1.graph.distinctVertices.filter fun w =>
          decide (w ∈ kCoreListOn p.1.graph p.1.graph.distinctVertices
            (corenessList p.1.graph p.2)) &&
            p.1.graph.adjBool p.2 w && decide (w ∈ p.1.candidates))
      (encPair encTMCVInstance encNat) (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hV ?_
    have hmemK : ComputableInPolyTime
        (fun q : (TMCVInstance × ℕ) × ℕ =>
          decide (q.2 ∈ kCoreListOn q.1.1.graph q.1.1.graph.distinctVertices
            (corenessList q.1.1.graph q.1.2)))
        (encPair (encPair encTMCVInstance encNat) encNat) encBool :=
      ComputableInPolyTime.decide_mem (hK.comp' (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _)
    have hadj : ComputableInPolyTime
        (fun q : (TMCVInstance × ℕ) × ℕ => q.1.1.graph.adjBool q.1.2 q.2)
        (encPair (encPair encTMCVInstance encNat) encNat) encBool :=
      Graph.computableInPolyTime_adjBool.comp'
        (((hG.comp' (ComputableInPolyTime.fst _ _)).prod
          (hv.comp' (ComputableInPolyTime.fst _ _))).prod (ComputableInPolyTime.snd _ _))
    have hmemΓ : ComputableInPolyTime
        (fun q : (TMCVInstance × ℕ) × ℕ => decide (q.2 ∈ q.1.1.candidates))
        (encPair (encPair encTMCVInstance encNat) encNat) encBool :=
      ComputableInPolyTime.decide_mem (hΓ.comp' (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hmemK hadj) hmemΓ
  have hidx : ComputableInPolyTime
      (fun p : TMCVInstance × ℕ =>
        (List.range (p.1.graph.distinctVertices.filter fun w =>
          decide (w ∈ kCoreListOn p.1.graph p.1.graph.distinctVertices
            (corenessList p.1.graph p.2)) &&
            p.1.graph.adjBool p.2 w && decide (w ∈ p.1.candidates)).length).filter
          fun t => decide (t < p.1.budget))
      (encPair encTMCVInstance encNat) (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput
      (ComputableInPolyTime.range.comp' ((ComputableInPolyTime.length_list encNat).comp' hcands)) ?_
    exact ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.snd _ _))
      (hb.comp' (ComputableInPolyTime.fst _ _))
  refine ComputableInPolyTime.mapWithInput hidx ?_
  exact (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp'
    ((hcands.comp' (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))

private lemma computableInPolyTime_goodTargets :
    ComputableInPolyTime
      (fun x : TMCVInstance =>
        x.graph.distinctVertices.filter fun v =>
          decide (0 < tmcvObjList x.graph (targetCandSet x v)))
      encTMCVInstance (encList encNat) := by
  have hG : ComputableInPolyTime (fun x : TMCVInstance => x.graph) encTMCVInstance encGraph :=
    encTMCVInstance_graph_polyTime .id'
  have hV : ComputableInPolyTime (fun x : TMCVInstance => x.graph.distinctVertices)
      encTMCVInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp' hG
  refine ComputableInPolyTime.filterWithInput hV ?_
  have hobj : ComputableInPolyTime
      (fun p : TMCVInstance × ℕ => tmcvObjList p.1.graph (targetCandSet p.1 p.2))
      (encPair encTMCVInstance encNat) encUnary :=
    computableInPolyTime_tmcvObjList.comp'
      ((hG.comp' (ComputableInPolyTime.fst _ _)).prod computableInPolyTime_targetCandSet)
  exact ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const (encOut := encUnary) 0) hobj

/-- `tmcvOneOverNApprox` is computable in polynomial time. -/
theorem computableInPolyTime_tmcvOneOverNApprox :
    ComputableInPolyTime tmcvOneOverNApprox encTMCVInstance (encList encNat) := by
  have hgood := computableInPolyTime_goodTargets
  have hlen0 := ComputableInPolyTime.unary_beq
    ((ComputableInPolyTime.length_list encNat).comp' hgood)
    (ComputableInPolyTime.const (encOut := encUnary) 0)
  have hhead :=
    (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp' hgood
  have hite := ComputableInPolyTime.ite' hlen0
    (ComputableInPolyTime.const (encOut := encList encNat) [])
    (computableInPolyTime_targetCandSet.comp' (ComputableInPolyTime.id'.prod hhead))
  exact hite.of_enc_eq fun _ => rfl

/-- **Optimization refutation of literal Theorem 3 (`l₁ ≥ 0, l₂ ≥ 1`)**: `tmcvOneOverNApprox` is a
polynomial-time `(m^{-l₁} n^{-l₂})`-approximation algorithm for TMCV on all graphs with
`D(G) ≥ 3` whenever `l₁ ≥ 0` and `l₂ ≥ 1` (in particular for all `l₁ > 1, l₂ > 1`). -/
theorem tmcv_polyTime_approx_of_ge_one {l₁ l₂ : ℝ} (hl₁ : 0 ≤ l₁) (hl₂ : 1 ≤ l₂)
    (x : TMCVInstance) (hdeg : 3 ≤ x.degeneracy) :
    (x.numEdges : ℝ) ^ (-l₁) * (x.numVertices : ℝ) ^ (-l₂) * (x.opt : ℝ) ≤
      (tmcvObjList x.graph (tmcvOneOverNApprox x) : ℝ) := by
  have hn4 : 4 ≤ x.numVertices := four_le_numVertices_of_three_le_degeneracy hdeg
  have hm6 : 6 ≤ x.numEdges := six_le_numEdges_of_three_le_degeneracy hdeg
  have hn1 : (1 : ℝ) ≤ (x.numVertices : ℝ) := by exact_mod_cast (by omega : 1 ≤ x.numVertices)
  have hm1 : (1 : ℝ) ≤ (x.numEdges : ℝ) := by exact_mod_cast (by omega : 1 ≤ x.numEdges)
  have hn0 : (0 : ℝ) < (x.numVertices : ℝ) := by linarith
  have hm0 : (0 : ℝ) < (x.numEdges : ℝ) := by linarith
  have hm_le : (x.numEdges : ℝ) ^ (-l₁) ≤ 1 := by
    rw [Real.rpow_neg hm0.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hm1 hl₁)
  have hn_le : (x.numVertices : ℝ) ^ (-l₂) ≤ (x.numVertices : ℝ)⁻¹ := by
    rw [Real.rpow_neg hn0.le]
    have hpow : (x.numVertices : ℝ) ≤ (x.numVertices : ℝ) ^ l₂ := by
      calc (x.numVertices : ℝ) = (x.numVertices : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (x.numVertices : ℝ) ^ l₂ := Real.rpow_le_rpow_of_exponent_le hn1 hl₂
    exact inv_anti₀ hn0 hpow
  have hprod_le :
      (x.numEdges : ℝ) ^ (-l₁) * (x.numVertices : ℝ) ^ (-l₂) ≤ (x.numVertices : ℝ)⁻¹ := by
    calc (x.numEdges : ℝ) ^ (-l₁) * (x.numVertices : ℝ) ^ (-l₂)
        ≤ 1 * (x.numVertices : ℝ)⁻¹ :=
          mul_le_mul hm_le hn_le (Real.rpow_nonneg hn0.le _) zero_le_one
      _ = (x.numVertices : ℝ)⁻¹ := one_mul _
  have hopt_le : (x.opt : ℝ) ≤
      (x.numVertices : ℝ) * (tmcvObjList x.graph (tmcvOneOverNApprox x) : ℝ) := by
    exact_mod_cast opt_le_numVertices_mul_approx x
  calc (x.numEdges : ℝ) ^ (-l₁) * (x.numVertices : ℝ) ^ (-l₂) * (x.opt : ℝ)
      ≤ (x.numVertices : ℝ)⁻¹ * (x.opt : ℝ) :=
        mul_le_mul_of_nonneg_right hprod_le (Nat.cast_nonneg _)
    _ ≤ (x.numVertices : ℝ)⁻¹ * ((x.numVertices : ℝ) *
          (tmcvObjList x.graph (tmcvOneOverNApprox x) : ℝ)) :=
        mul_le_mul_of_nonneg_left hopt_le (inv_nonneg.mpr hn0.le)
    _ = (tmcvObjList x.graph (tmcvOneOverNApprox x) : ℝ) := by
        rw [← mul_assoc, inv_mul_cancel₀ hn0.ne', one_mul]

private lemma distinctVertices_length_eq_numVertices (x : TMCVInstance) :
    x.graph.distinctVertices.length = x.numVertices := by
  rw [TMCVInstance.numVertices_eq, Graph.card_vertexSubtype,
    ← List.toFinset_card_of_nodup x.graph.nodup_distinctVertices]
  congr 1
  ext v
  simp [Graph.mem_distinctVertices]

/-- **Gap-problem refutation (sharp threshold)**: whenever `l₁ ≥ 0`, `l₂ ≥ 1`, and
`l₁ > 0 ∨ l₂ > 1`, `gapTMCV l₁ l₂` lies in `PromiseP`. -/
theorem gapTMCV_mem_PromiseP_of_gt {l₁ l₂ : ℝ} (hl₁ : 0 ≤ l₁) (hl₂ : 1 ≤ l₂)
    (hstrict : 0 < l₁ ∨ 1 < l₂) :
    gapTMCV l₁ l₂ ∈ PromiseP encTMCVDecisionInstance := by
  rw [mem_PromiseP_iff]
  let decider : TMCVDecisionInstance → Bool := fun x =>
    decide (x.threshold ≤ x.inst.graph.distinctVertices.length *
      tmcvObjList x.inst.graph (tmcvOneOverNApprox x.inst))
  refine ⟨decider, ?_, ?_⟩
  · have hinst : ComputableInPolyTime (fun x : TMCVDecisionInstance => x.inst)
        encTMCVDecisionInstance encTMCVInstance := encTMCVDecisionInstance_inst_polyTime .id'
    have hthr : ComputableInPolyTime (fun x : TMCVDecisionInstance => x.threshold)
        encTMCVDecisionInstance encNat := encTMCVDecisionInstance_threshold_polyTime .id'
    have hG : ComputableInPolyTime (fun x : TMCVDecisionInstance => x.inst.graph)
        encTMCVDecisionInstance encGraph := encTMCVInstance_graph_polyTime hinst
    have hn : ComputableInPolyTime
        (fun x : TMCVDecisionInstance => x.inst.graph.distinctVertices.length)
        encTMCVDecisionInstance encUnary :=
      (ComputableInPolyTime.length_list encNat).comp'
        (Graph.computableInPolyTime_distinctVertices.comp' hG)
    have happrox : ComputableInPolyTime
        (fun x : TMCVDecisionInstance => tmcvObjList x.inst.graph (tmcvOneOverNApprox x.inst))
        encTMCVDecisionInstance encUnary :=
      computableInPolyTime_tmcvObjList.comp'
        (hG.prod (computableInPolyTime_tmcvOneOverNApprox.comp' hinst))
    exact ComputableInPolyTime.binary_le' hthr
      (ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.unary_mul' hn happrox))
  · constructor
    · intro x hx
      rw [gapTMCV, PromiseProblem.yes_restrict] at hx
      have hyes : (x.threshold : ℝ) ≤ (x.inst.opt : ℝ) :=
        PromiseProblem.mem_yes_gapMax.mp hx.1
      have hthr_le_opt : x.threshold ≤ x.inst.opt := by exact_mod_cast hyes
      simp only [decider, decide_eq_true_eq, distinctVertices_length_eq_numVertices]
      exact hthr_le_opt.trans (opt_le_numVertices_mul_approx x.inst)
    · intro x hx
      rw [gapTMCV, PromiseProblem.no_restrict] at hx
      rcases PromiseProblem.mem_no_gapMax.mp hx.1 with ⟨hopt_le, hs_lt⟩
      have hdeg : 3 ≤ x.inst.degeneracy := hx.2
      have hn4 : 4 ≤ x.inst.numVertices := four_le_numVertices_of_three_le_degeneracy hdeg
      have hm6 : 6 ≤ x.inst.numEdges := six_le_numEdges_of_three_le_degeneracy hdeg
      simp only [decider, decide_eq_false_iff_not, not_le, distinctVertices_length_eq_numVertices]
      have hthr_pos : (0 : ℝ) < (x.threshold : ℝ) := by
        by_contra hle0
        have h0 : x.threshold = 0 := by
          have : (x.threshold : ℝ) ≤ 0 := not_lt.mp hle0
          exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
        rw [h0] at hs_lt
        simp at hs_lt
      have hm_gt1 : (1 : ℝ) < (x.inst.numEdges : ℝ) := by
        exact_mod_cast (by omega : 1 < x.inst.numEdges)
      have hn_gt1 : (1 : ℝ) < (x.inst.numVertices : ℝ) := by
        exact_mod_cast (by omega : 1 < x.inst.numVertices)
      have hn0 : (0 : ℝ) < (x.inst.numVertices : ℝ) := by linarith
      have hfactor_lt1 :
          (x.inst.numEdges : ℝ) ^ (-l₁) * (x.inst.numVertices : ℝ) ^ (-(l₂ - 1)) < 1 :=
        rpow_neg_lt_one hm_gt1 hn_gt1 hl₁ (by linarith) (by rcases hstrict with h | h <;> linarith)
      have hmul_lt : ((x.inst.numVertices *
          tmcvObjList x.inst.graph (tmcvOneOverNApprox x.inst) : ℕ) : ℝ) < (x.threshold : ℝ) := by
        push_cast
        have hle_opt : (tmcvObjList x.inst.graph (tmcvOneOverNApprox x.inst) : ℝ) ≤
            (x.inst.opt : ℝ) := by exact_mod_cast tmcvOneOverNApprox_le_opt x.inst
        calc (x.inst.numVertices : ℝ) * (tmcvObjList x.inst.graph (tmcvOneOverNApprox x.inst) : ℝ)
            ≤ (x.inst.numVertices : ℝ) * (x.inst.opt : ℝ) :=
              mul_le_mul_of_nonneg_left hle_opt hn0.le
          _ ≤ (x.inst.numVertices : ℝ) * ((x.inst.numEdges : ℝ) ^ (-l₁) *
                (x.inst.numVertices : ℝ) ^ (-l₂) * (x.threshold : ℝ)) :=
              mul_le_mul_of_nonneg_left hopt_le hn0.le
          _ = ((x.inst.numEdges : ℝ) ^ (-l₁) *
                ((x.inst.numVertices : ℝ) ^ (1 : ℝ) * (x.inst.numVertices : ℝ) ^ (-l₂))) *
                (x.threshold : ℝ) := by
              rw [Real.rpow_one]; ring
          _ = ((x.inst.numEdges : ℝ) ^ (-l₁) * (x.inst.numVertices : ℝ) ^ (-(l₂ - 1))) *
                (x.threshold : ℝ) := by
              rw [← Real.rpow_add hn0]; ring_nf
          _ < 1 * (x.threshold : ℝ) := mul_lt_mul_of_pos_right hfactor_lt1 hthr_pos
          _ = (x.threshold : ℝ) := one_mul _
      exact_mod_cast hmul_lt

/-- **Refutation of literal Theorem 3 (`l₁ > 1, l₂ > 1`, `main.tex:532-535`)**: for every
`l₁ > 1` and `l₂ > 1`, `gapTMCV l₁ l₂` lies in `PromiseP`. -/
theorem gapTMCV_mem_PromiseP_of_gt_one {l₁ l₂ : ℝ} (hl₁ : 1 < l₁) (hl₂ : 1 < l₂) :
    gapTMCV l₁ l₂ ∈ PromiseP encTMCVDecisionInstance :=
  gapTMCV_mem_PromiseP_of_gt (by linarith) (by linarith) (Or.inl (by linarith))

/-- If the literal Theorem 3 (`l₁ > 1, l₂ > 1`) held as `NP`-hardness of `gapTMCV l₁ l₂`, then
`P = NP`. -/
theorem P_eq_NP_of_gapTMCV_npHard_of_gt_one {l₁ l₂ : ℝ} (hl₁ : 1 < l₁) (hl₂ : 1 < l₂)
    (hHard : PromiseProblem.NPHard encTMCVDecisionInstance (gapTMCV l₁ l₂))
    {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc :=
  hHard.P_eq_NP_of_mem_PromiseP (gapTMCV_mem_PromiseP_of_gt_one hl₁ hl₂) enc

/-- Assuming `P ≠ NP`, the literal Theorem 3 (`l₁ > 1, l₂ > 1`) is false: `gapTMCV l₁ l₂` is NOT
`NP`-hard. -/
theorem gapTMCV_not_npHard_of_gt_one {l₁ l₂ : ℝ} (hl₁ : 1 < l₁) (hl₂ : 1 < l₂)
    {α : Type} {enc : α ↪ List Bool} (hPneNP : P enc ≠ NP enc) :
    ¬PromiseProblem.NPHard encTMCVDecisionInstance (gapTMCV l₁ l₂) :=
  fun hHard => hPneNP (P_eq_NP_of_gapTMCV_npHard_of_gt_one hl₁ hl₂ hHard enc)

/-! ### Part B: Sharp Repair (`0 ≤ l₁, 0 ≤ l₂, 0 < l₁ + l₂ < 1`) and Non-Vacuity -/

/-- Fixed YES instance on `K₄` (`degeneracy = 3`, `opt = 3 ≥ 3`) for `gapTMCV`. -/
@[expose] def fixedYesGapTMCV : TMCVDecisionInstance :=
  ⟨⟨cliqueGraph 3, [0], 1⟩, 3⟩

/-- Fixed NO instance on `K₄` (`degeneracy = 3`, `opt = 0`, `threshold = 1`) for `gapTMCV`. -/
@[expose] def fixedNoGapTMCV : TMCVDecisionInstance :=
  ⟨⟨cliqueGraph 3, [], 0⟩, 1⟩

private lemma fixedYesGapTMCV_mem_yes (l₁ l₂ : ℝ) :
    fixedYesGapTMCV ∈ (gapTMCV l₁ l₂).yes := by
  rw [gapTMCV, PromiseProblem.yes_restrict]
  have hdeg : fixedYesGapTMCV.inst.degeneracy = 3 := by
    rw [TMCVInstance.degeneracy_eq]; exact cliqueGraph_degeneracy 3
  refine ⟨PromiseProblem.mem_yes_gapMax.mpr ?_, hdeg.ge⟩
  have hopt : 3 ≤ fixedYesGapTMCV.inst.opt := by
    dsimp only [fixedYesGapTMCV]
    rw [TMCVInstance.opt_eq, le_tmcvOpt_iff]
    let v0 : {w : ℕ // w ∈ (cliqueGraph 3).vertices} := ⟨0, List.mem_range.mpr (by omega)⟩
    refine ⟨{v0}, fun u hu => ?_, by simp, ?_⟩
    · rw [Finset.mem_singleton.mp hu, TMCVInstance.mem_candFinset]; simp [v0]
    · have hcard4 : Fintype.card {w : ℕ // w ∈ (cliqueGraph 3).vertices} = 4 :=
        cliqueGraph_card_vertices 3
      have hadj : ∀ u v : {w : ℕ // w ∈ (cliqueGraph 3).vertices}, u ≠ v →
          (cliqueGraph 3).induced.Adj u v := fun _ _ hne => cliqueGraph_adj_of_ne hne
      have hcore3 : ∀ u : {w : ℕ // w ∈ (cliqueGraph 3).vertices},
          coreness (cliqueGraph 3).induced u = 3 := by
        intro u
        apply le_antisymm
        · exact Nat.lt_succ_iff.mp ((coreness_lt_card _ u).trans_eq hcard4)
        · rw [← mem_kCoreVerts_iff_le_coreness]
          have hall : (Finset.univ : Finset _) ⊆ kCoreVerts (cliqueGraph 3).induced 3 := by
            refine subset_kCoreVerts_of_minDegree fun w _ => ?_
            have hnb :
                Finset.univ.filter ((cliqueGraph 3).induced.Adj w) = Finset.univ.erase w := by
              ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
                and_true]
              exact ⟨fun h => h.ne', fun h => hadj w z h.symm⟩
            rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, hcard4]
          exact hall (Finset.mem_univ u)
      have hcard3 : Fintype.card {w : {u : ℕ // u ∈ (cliqueGraph 3).vertices} //
          w ∉ ({v0} : Finset _)} = 3 := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_singleton, hcard4]
      have hsub : Finset.univ.erase v0 ⊆ affectedVertices (cliqueGraph 3).induced {v0} := by
        intro w hw
        have hw0 : w ∉ ({v0} : Finset _) := Finset.notMem_singleton.mpr (Finset.mem_erase.mp hw).1
        refine (mem_affectedVertices_iff _ _ _).mpr ⟨hw0, ?_⟩
        rw [hcore3 w]
        exact (coreness_lt_card (deleteGraph (cliqueGraph 3).induced {v0}) ⟨w, hw0⟩).trans_eq hcard3
      rw [tmcvObj_eq_card_affectedVertices]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, hcard4] at hle
      exact hle
  exact_mod_cast hopt

private lemma fixedNoGapTMCV_mem_no {l₁ l₂ : ℝ} (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂)
    (hpos : 0 < l₁ + l₂) :
    fixedNoGapTMCV ∈ (gapTMCV l₁ l₂).no := by
  rw [gapTMCV, PromiseProblem.no_restrict]
  have hdeg : fixedNoGapTMCV.inst.degeneracy = 3 := by
    rw [TMCVInstance.degeneracy_eq]; exact cliqueGraph_degeneracy 3
  have hopt0 : fixedNoGapTMCV.inst.opt = 0 := by
    dsimp only [fixedNoGapTMCV]
    rw [TMCVInstance.opt_eq]
    obtain ⟨B, hBΓ, _, hEq⟩ := exists_tmcvObj_eq_tmcvOpt (cliqueGraph 3).induced
      (⟨cliqueGraph 3, [], 0⟩ : TMCVInstance).candFinset 0
    have hB0 : B = ∅ := by
      ext v; simp only [Finset.notMem_empty, iff_false]
      intro hv; exact List.not_mem_nil ((TMCVInstance.mem_candFinset _ _).mp (hBΓ hv))
    rw [← hEq, hB0, tmcvObj_empty]
  have hm6 := six_le_numEdges_of_three_le_degeneracy hdeg.ge
  have hn4 := four_le_numVertices_of_three_le_degeneracy hdeg.ge
  have hm1 : (1 : ℝ) < (fixedNoGapTMCV.inst.numEdges : ℝ) := by
    exact_mod_cast (by omega : 1 < fixedNoGapTMCV.inst.numEdges)
  have hn1 : (1 : ℝ) < (fixedNoGapTMCV.inst.numVertices : ℝ) := by
    exact_mod_cast (by omega : 1 < fixedNoGapTMCV.inst.numVertices)
  have hlt1 := rpow_neg_lt_one hm1 hn1 hl₁ hl₂ hpos
  refine ⟨PromiseProblem.mem_no_gapMax.mpr ⟨?_, ?_⟩, hdeg.ge⟩
  · rw [hopt0]; simp only [Nat.cast_zero, fixedNoGapTMCV, Nat.cast_one, mul_one]
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
  · simp only [fixedNoGapTMCV, Nat.cast_one, mul_one]
    exact hlt1

/-- Non-vacuity of `gapTMCV l₁ l₂`: both the YES and NO promise sets are nonempty whenever
`l₁ ≥ 0`, `l₂ ≥ 0`, and `l₁ + l₂ > 0`. -/
theorem gapTMCV_nonvacuous {l₁ l₂ : ℝ} (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hpos : 0 < l₁ + l₂) :
    (gapTMCV l₁ l₂).yes.Nonempty ∧ (gapTMCV l₁ l₂).no.Nonempty :=
  ⟨⟨fixedYesGapTMCV, fixedYesGapTMCV_mem_yes l₁ l₂⟩,
   ⟨fixedNoGapTMCV, fixedNoGapTMCV_mem_no hl₁ hl₂ hpos⟩⟩

/-- Prism length `L = 9 · (10 · K)^C` with `K = 4 m₀ + (m₀ + 3) n + 1`, polynomial in the input
size for every fixed constant `C : ℕ`. -/
@[expose] def inapproxPrismLen (C : ℕ) (S : SetSystem) : ℕ :=
  let m₀ := S.sets.length
  let n := (setSystemGroundDistinct S).length
  let K := 4 * m₀ + (m₀ + 3) * n + 1
  9 * (10 * K) ^ C

/-- Polynomial-time reduction from unweighted `SetCover` to `gapTMCV l₁ l₂` with fixed exponent
`C : ℕ`. -/
@[expose] def setCoverToGapTMCV (C : ℕ) (x : SetSystem × ℕ) : TMCVDecisionInstance :=
  if (setSystemGroundDistinct x.1).length == 0 then
    fixedYesGapTMCV
  else
    inapproxGadget (inapproxPrismLen C x.1) x.1 x.2

private lemma computableInPolyTime_setSystemGroundDistinct_ia :
    ComputableInPolyTime setSystemGroundDistinct encSetSystem (encList encNat) := by
  have hg : ComputableInPolyTime (fun S : SetSystem => (⟨S.ground, []⟩ : Cslib.Complexity.Graph))
      encSetSystem encGraph :=
    encGraph_mk_polyTime computableInPolyTime_setSystemGround (ComputableInPolyTime.const [])
  exact (Graph.computableInPolyTime_distinctVertices.comp' hg).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_unaryPow (C : ℕ) :
    ComputableInPolyTime (fun t : ℕ => t ^ C) encUnary encUnary := by
  induction C with
  | zero =>
    simpa [pow_zero] using ComputableInPolyTime.const (encIn := encUnary) (encOut := encUnary) 1
  | succ C ih =>
    simpa [pow_succ] using
      ComputableInPolyTime.unary_mul' ih (ComputableInPolyTime.id' (encIn := encUnary))

private lemma computableInPolyTime_inapproxPrismLen (C : ℕ) :
    ComputableInPolyTime (inapproxPrismLen C) encSetSystem encUnary := by
  unfold inapproxPrismLen
  have hn : ComputableInPolyTime (fun S : SetSystem => (setSystemGroundDistinct S).length)
      encSetSystem encUnary :=
    (ComputableInPolyTime.length_list encNat).comp' computableInPolyTime_setSystemGroundDistinct_ia
  have hm0 : ComputableInPolyTime (fun S : SetSystem => S.sets.length) encSetSystem encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp' computableInPolyTime_setSystemSets
  have hK : ComputableInPolyTime
      (fun S : SetSystem => 4 * S.sets.length + (S.sets.length + 3) *
        (setSystemGroundDistinct S).length + 1)
      encSetSystem encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (encOut := encUnary) 4) hm0)
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_add' hm0 (ComputableInPolyTime.const (encOut := encUnary) 3))
          hn))
      (ComputableInPolyTime.const (encOut := encUnary) 1)
  have h10K :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (encOut := encUnary) 10) hK
  exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (encOut := encUnary) 9)
    ((computableInPolyTime_unaryPow C).comp' h10K)

private lemma computableInPolyTime_iaVertP :
    ComputableInPolyTime (fun p : ℕ × ℕ => iaVertP p.1 p.2) (encPair encUnary encUnary) encNat := by
  have h1 := ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.fst encUnary encUnary)
  have h2 := ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.snd encUnary encUnary)
  exact (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4)
    (ComputableInPolyTime.binary_pair.comp' (h1.prod h2))).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_iaVertQ :
    ComputableInPolyTime (fun p : ℕ × ℕ => iaVertQ p.1 p.2) (encPair encUnary encUnary) encNat := by
  have h1 := ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.fst encUnary encUnary)
  have h2 := ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.snd encUnary encUnary)
  exact (ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4)
      (ComputableInPolyTime.binary_pair.comp' (h1.prod h2)))
    (ComputableInPolyTime.const 1)).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_iaVertT :
    ComputableInPolyTime (fun p : ℕ × ℕ => iaVertT p.1 p.2) (encPair encUnary encUnary) encNat := by
  have h1 := ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.fst encUnary encUnary)
  have h2 := ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.snd encUnary encUnary)
  exact (ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4)
      (ComputableInPolyTime.binary_pair.comp' (h1.prod h2)))
    (ComputableInPolyTime.const 3)).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_inapproxEdges_main :
    ComputableInPolyTime
      (fun S : SetSystem =>
        let U := setSystemGroundDistinct S
        let n := U.length
        let m₀ := S.sets.length
        let m := m₀ + 3
        let edgesP := (List.range m₀).flatMap fun i =>
          (List.range 4).flatMap fun t₁ =>
            ((List.range 4).filter fun t₂ => decide (t₁ < t₂)).map fun t₂ =>
              (iaVertP i t₁, iaVertP i t₂)
        let edgesQ := (List.range n).flatMap fun j =>
          (List.range m).map fun i =>
            (iaVertQ j i, iaVertQ j (if i + 1 == m then 0 else i + 1))
        let edgesLink := (List.range n).flatMap fun j =>
          (List.range m).map fun i =>
            if decide (i < m₀) && decide (U.getD j 0 ∈ S.sets.getD i []) then
              (iaVertQ j i, iaVertP i 0)
            else (iaVertQ j i, iaVertR)
        edgesP ++ edgesQ ++ edgesLink)
      encSetSystem (encList (encPair encNat encNat)) := by
  have hU := computableInPolyTime_setSystemGroundDistinct_ia
  have hn : ComputableInPolyTime (fun S : SetSystem => (setSystemGroundDistinct S).length)
      encSetSystem encUnary :=
    (ComputableInPolyTime.length_list encNat).comp' hU
  have hm0 : ComputableInPolyTime (fun S : SetSystem => S.sets.length) encSetSystem encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp' computableInPolyTime_setSystemSets
  have hm : ComputableInPolyTime (fun S : SetSystem => S.sets.length + 3) encSetSystem encUnary :=
    ComputableInPolyTime.unary_add' hm0 (ComputableInPolyTime.const (encOut := encUnary) 3)
  have heP : ComputableInPolyTime
      (fun S : SetSystem => (List.range S.sets.length).flatMap fun i =>
        (List.range 4).flatMap fun t₁ =>
          ((List.range 4).filter fun t₂ => decide (t₁ < t₂)).map fun t₂ =>
            (iaVertP i t₁, iaVertP i t₂))
      encSetSystem (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hm0) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.const (encOut := encList encUnary) (List.range 4)) ?_
    have hfilt : ComputableInPolyTime
        (fun q : (SetSystem × ℕ) × ℕ => (List.range 4).filter fun t₂ => decide (q.2 < t₂))
        (encPair (encPair encSetSystem encUnary) encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput
        (ComputableInPolyTime.const (encOut := encList encUnary) (List.range 4)) ?_
      exact ComputableInPolyTime.unary_lt'
        ((ComputableInPolyTime.snd (encPair encSetSystem encUnary) encUnary).comp'
          (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _)
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hi : ComputableInPolyTime (fun q : ((SetSystem × ℕ) × ℕ) × ℕ => q.1.1.2)
        (encPair (encPair (encPair encSetSystem encUnary) encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd encSetSystem encUnary).comp'
        ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
    have ht1 : ComputableInPolyTime (fun q : ((SetSystem × ℕ) × ℕ) × ℕ => q.1.2)
        (encPair (encPair (encPair encSetSystem encUnary) encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd (encPair encSetSystem encUnary) encUnary).comp'
        (ComputableInPolyTime.fst _ _)
    have ht2 : ComputableInPolyTime (fun q : ((SetSystem × ℕ) × ℕ) × ℕ => q.2)
        (encPair (encPair (encPair encSetSystem encUnary) encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    exact (computableInPolyTime_iaVertP.comp' (hi.prod ht1)).prod
      (computableInPolyTime_iaVertP.comp' (hi.prod ht2))
  have heQ : ComputableInPolyTime
      (fun S : SetSystem => (List.range (setSystemGroundDistinct S).length).flatMap fun j =>
        (List.range (S.sets.length + 3)).map fun i =>
          (iaVertQ j i, iaVertQ j (if i + 1 == S.sets.length + 3 then 0 else i + 1)))
      encSetSystem (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hn) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp' (hm.comp' (ComputableInPolyTime.fst _ _))) ?_
    have hS : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ => q.1.1)
        (encPair (encPair encSetSystem encUnary) encUnary) encSetSystem :=
      (ComputableInPolyTime.fst encSetSystem encUnary).comp' (ComputableInPolyTime.fst _ _)
    have hj : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ => q.1.2)
        (encPair (encPair encSetSystem encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd encSetSystem encUnary).comp' (ComputableInPolyTime.fst _ _)
    have hi : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ => q.2)
        (encPair (encPair encSetSystem encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have hi1 : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ => q.2 + 1)
        (encPair (encPair encSetSystem encUnary) encUnary) encUnary :=
      ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const (encOut := encUnary) 1)
    have hnext := ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq hi1 (hm.comp' hS))
      (ComputableInPolyTime.const (encOut := encUnary) 0) hi1
    exact (computableInPolyTime_iaVertQ.comp' (hj.prod hi)).prod
      (computableInPolyTime_iaVertQ.comp' (hj.prod hnext))
  have heLink : ComputableInPolyTime
      (fun S : SetSystem => (List.range (setSystemGroundDistinct S).length).flatMap fun j =>
        (List.range (S.sets.length + 3)).map fun i =>
          if decide (i < S.sets.length) &&
              decide ((setSystemGroundDistinct S).getD j 0 ∈ S.sets.getD i []) then
            (iaVertQ j i, iaVertP i 0)
          else (iaVertQ j i, iaVertR))
      encSetSystem (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hn) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp' (hm.comp' (ComputableInPolyTime.fst _ _))) ?_
    have hS : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ => q.1.1)
        (encPair (encPair encSetSystem encUnary) encUnary) encSetSystem :=
      (ComputableInPolyTime.fst encSetSystem encUnary).comp' (ComputableInPolyTime.fst _ _)
    have hj : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ => q.1.2)
        (encPair (encPair encSetSystem encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd encSetSystem encUnary).comp' (ComputableInPolyTime.fst _ _)
    have hi : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ => q.2)
        (encPair (encPair encSetSystem encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have hlt : ComputableInPolyTime
        (fun q : (SetSystem × ℕ) × ℕ => decide (q.2 < q.1.1.sets.length))
        (encPair (encPair encSetSystem encUnary) encUnary) encBool :=
      ComputableInPolyTime.unary_lt' hi (hm0.comp' hS)
    have huj : ComputableInPolyTime
        (fun q : (SetSystem × ℕ) × ℕ => (setSystemGroundDistinct q.1.1).getD q.1.2 0)
        (encPair (encPair encSetSystem encUnary) encUnary) encNat :=
      (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp'
        ((hU.comp' hS).prod hj)
    have hsi : ComputableInPolyTime
        (fun q : (SetSystem × ℕ) × ℕ => q.1.1.sets.getD q.2 [])
        (encPair (encPair encSetSystem encUnary) encUnary) (encList encNat) :=
      (ComputableInPolyTime.listGetD (encA := encList encNat)
        (encL := encList (encList encNat)) []).comp'
        ((computableInPolyTime_setSystemSets.comp' hS).prod hi)
    have hmem : ComputableInPolyTime
        (fun q : (SetSystem × ℕ) × ℕ =>
          decide ((setSystemGroundDistinct q.1.1).getD q.1.2 0 ∈ q.1.1.sets.getD q.2 []))
        (encPair (encPair encSetSystem encUnary) encUnary) encBool :=
      ComputableInPolyTime.decide_mem hsi huj
    have hq := computableInPolyTime_iaVertQ.comp' (hj.prod hi)
    have hp := computableInPolyTime_iaVertP.comp'
      (hi.prod (ComputableInPolyTime.const (encOut := encUnary) 0))
    exact ComputableInPolyTime.ite' (ComputableInPolyTime.bool_and' hlt hmem)
      (hq.prod hp) (hq.prod (ComputableInPolyTime.const (encOut := encNat) iaVertR))
  exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' heP heQ) heLink

private lemma computableInPolyTime_inapproxEdges_prism (C : ℕ) :
    ComputableInPolyTime
      (fun S : SetSystem =>
        let L := inapproxPrismLen C S
        let edgesTCycle := (List.range L).flatMap fun a =>
          (List.range 2).map fun b =>
            (iaVertT a b, iaVertT (if a + 1 == L then 0 else a + 1) b)
        let edgesTRung := ((List.range L).filter fun a => decide (1 ≤ a)).map fun a =>
          (iaVertT a 0, iaVertT a 1)
        edgesTCycle ++ edgesTRung ++ [(iaVertR, iaVertT 0 0), (iaVertR, iaVertT 0 1)])
      encSetSystem (encList (encPair encNat encNat)) := by
  have hL := computableInPolyTime_inapproxPrismLen C
  have heTCyc : ComputableInPolyTime
      (fun S : SetSystem => (List.range (inapproxPrismLen C S)).flatMap fun a =>
        (List.range 2).map fun b =>
          (iaVertT a b, iaVertT (if a + 1 == inapproxPrismLen C S then 0 else a + 1) b))
      encSetSystem (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hL) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.const (encOut := encList encUnary) (List.range 2)) ?_
    have hS : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ => q.1.1)
        (encPair (encPair encSetSystem encUnary) encUnary) encSetSystem :=
      (ComputableInPolyTime.fst encSetSystem encUnary).comp' (ComputableInPolyTime.fst _ _)
    have ha : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ => q.1.2)
        (encPair (encPair encSetSystem encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd encSetSystem encUnary).comp' (ComputableInPolyTime.fst _ _)
    have hb : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ => q.2)
        (encPair (encPair encSetSystem encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have ha1 : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ => q.1.2 + 1)
        (encPair (encPair encSetSystem encUnary) encUnary) encUnary :=
      ComputableInPolyTime.unary_add' ha (ComputableInPolyTime.const (encOut := encUnary) 1)
    have hnext := ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq ha1 (hL.comp' hS))
      (ComputableInPolyTime.const (encOut := encUnary) 0) ha1
    exact (computableInPolyTime_iaVertT.comp' (ha.prod hb)).prod
      (computableInPolyTime_iaVertT.comp' (hnext.prod hb))
  have heTRung : ComputableInPolyTime
      (fun S : SetSystem =>
        ((List.range (inapproxPrismLen C S)).filter fun a => decide (1 ≤ a)).map fun a =>
          (iaVertT a 0, iaVertT a 1))
      encSetSystem (encList (encPair encNat encNat)) := by
    have hfilt : ComputableInPolyTime
        (fun S : SetSystem => (List.range (inapproxPrismLen C S)).filter fun a => decide (1 ≤ a))
        encSetSystem (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp' hL) ?_
      exact ComputableInPolyTime.unary_le' (ComputableInPolyTime.const (encOut := encUnary) 1)
        (ComputableInPolyTime.snd _ _)
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have ha : ComputableInPolyTime (fun q : SetSystem × ℕ => q.2)
        (encPair encSetSystem encUnary) encUnary := ComputableInPolyTime.snd _ _
    exact (computableInPolyTime_iaVertT.comp'
        (ha.prod (ComputableInPolyTime.const (encOut := encUnary) 0))).prod
      (computableInPolyTime_iaVertT.comp'
        (ha.prod (ComputableInPolyTime.const (encOut := encUnary) 1)))
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' heTCyc heTRung)
    (ComputableInPolyTime.const (encOut := encList (encPair encNat encNat))
      [(iaVertR, iaVertT 0 0), (iaVertR, iaVertT 0 1)])

private lemma computableInPolyTime_inapproxGadgetGraph (C : ℕ) :
    ComputableInPolyTime (fun S : SetSystem => inapproxGadgetGraph (inapproxPrismLen C S) S)
      encSetSystem encGraph := by
  have hU := computableInPolyTime_setSystemGroundDistinct_ia
  have hn : ComputableInPolyTime (fun S : SetSystem => (setSystemGroundDistinct S).length)
      encSetSystem encUnary :=
    (ComputableInPolyTime.length_list encNat).comp' hU
  have hm0 : ComputableInPolyTime (fun S : SetSystem => S.sets.length) encSetSystem encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp' computableInPolyTime_setSystemSets
  have hm : ComputableInPolyTime (fun S : SetSystem => S.sets.length + 3) encSetSystem encUnary :=
    ComputableInPolyTime.unary_add' hm0 (ComputableInPolyTime.const (encOut := encUnary) 3)
  have hL := computableInPolyTime_inapproxPrismLen C
  have hvP : ComputableInPolyTime
      (fun S : SetSystem => (List.range S.sets.length).flatMap fun i =>
        (List.range 4).map fun t => iaVertP i t)
      encSetSystem (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hm0) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.const (encOut := encList encUnary) (List.range 4)) ?_
    exact computableInPolyTime_iaVertP.comp'
      (((ComputableInPolyTime.snd encSetSystem encUnary).comp'
        (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
  have hvQ : ComputableInPolyTime
      (fun S : SetSystem => (List.range (setSystemGroundDistinct S).length).flatMap fun j =>
        (List.range (S.sets.length + 3)).map fun i => iaVertQ j i)
      encSetSystem (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hn) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp' (hm.comp' (ComputableInPolyTime.fst _ _))) ?_
    exact computableInPolyTime_iaVertQ.comp'
      (((ComputableInPolyTime.snd encSetSystem encUnary).comp'
        (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
  have hvT : ComputableInPolyTime
      (fun S : SetSystem => (List.range (inapproxPrismLen C S)).flatMap fun a =>
        (List.range 2).map fun b => iaVertT a b)
      encSetSystem (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hL) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.const (encOut := encList encUnary) (List.range 2)) ?_
    exact computableInPolyTime_iaVertT.comp'
      (((ComputableInPolyTime.snd encSetSystem encUnary).comp'
        (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
  have hverts := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hvP hvQ)
      (ComputableInPolyTime.const (encOut := encList encNat) [iaVertR]))
    hvT
  have hedges := ComputableInPolyTime.listAppend'
    computableInPolyTime_inapproxEdges_main
    (computableInPolyTime_inapproxEdges_prism C)
  exact (encGraph_mk_polyTime hverts hedges).of_enc_eq fun S => by
    apply congrArg encGraph
    apply congrArg (Cslib.Complexity.Graph.mk _)
    simp only [List.append_assoc]

/-- For every fixed constant `C : ℕ`, `setCoverToGapTMCV C` is computable in polynomial time. -/
theorem computableInPolyTime_setCoverToGapTMCV (C : ℕ) :
    ComputableInPolyTime (setCoverToGapTMCV C) encSetCover encTMCVDecisionInstance := by
  unfold setCoverToGapTMCV
  have hS : ComputableInPolyTime (fun x : SetSystem × ℕ => x.1) encSetCover encSetSystem :=
    ComputableInPolyTime.fst encSetSystem encNat
  have hr : ComputableInPolyTime (fun x : SetSystem × ℕ => x.2) encSetCover encNat :=
    ComputableInPolyTime.snd encSetSystem encNat
  have hn : ComputableInPolyTime (fun x : SetSystem × ℕ => (setSystemGroundDistinct x.1).length)
      encSetCover encUnary :=
    (ComputableInPolyTime.length_list encNat).comp'
      (computableInPolyTime_setSystemGroundDistinct_ia.comp' hS)
  have hcond := ComputableInPolyTime.unary_beq hn
    (ComputableInPolyTime.const (encOut := encUnary) 0)
  have hmain : ComputableInPolyTime
      (fun x : SetSystem × ℕ => inapproxGadget (inapproxPrismLen C x.1) x.1 x.2)
      encSetCover encTMCVDecisionInstance := by
    have hgraph := (computableInPolyTime_inapproxGadgetGraph C).comp' hS
    have hm0 : ComputableInPolyTime (fun x : SetSystem × ℕ => x.1.sets.length)
        encSetCover encUnary :=
      (ComputableInPolyTime.length_list (encList encNat)).comp'
        (computableInPolyTime_setSystemSets.comp' hS)
    have hcands : ComputableInPolyTime
        (fun x : SetSystem × ℕ => (List.range x.1.sets.length).map fun i => iaVertP i 0)
        encSetCover (encList encNat) := by
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hm0) ?_
      exact computableInPolyTime_iaVertP.comp'
        ((ComputableInPolyTime.snd encSetCover encUnary).prod
          (ComputableInPolyTime.const (encOut := encUnary) 0))
    have hinst := encTMCVInstance_mk_polyTime hgraph hcands hr
    have hthr : ComputableInPolyTime
        (fun x : SetSystem × ℕ => 2 * inapproxPrismLen C x.1) encSetCover encNat :=
      ComputableInPolyTime.unary_to_binary.comp'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (encOut := encUnary) 2)
          ((computableInPolyTime_inapproxPrismLen C).comp' hS))
    exact (encTMCVDecisionInstance_mk_polyTime hinst hthr).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.ite' hcond
    (ComputableInPolyTime.const (encOut := encTMCVDecisionInstance) fixedYesGapTMCV) hmain

private lemma inapprox_gap_algebra {l₁ l₂ : ℝ} (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hlt : l₁ + l₂ < 1)
    {C K M N L : ℕ} (hC : 2 ≤ (C : ℝ) * (1 - l₁ - l₂))
    (hK : 4 ≤ K) (hL_def : L = 9 * (10 * K) ^ C)
    (hM0 : 0 < M) (hN0 : 0 < N) (hM_le : M ≤ 9 * L) (hN_le : N ≤ 9 * L) :
    (K : ℝ) ≤ (M : ℝ) ^ (-l₁) * (N : ℝ) ^ (-l₂) * ((2 * L : ℕ) : ℝ) := by
  have h10K_ge : (1 : ℝ) ≤ (10 * K : ℝ) := by exact_mod_cast (by omega : 1 ≤ 10 * K)
  have h10K_pos : (0 : ℝ) < (10 * K : ℝ) := by linarith
  have hL_ge_pow : ((10 * K : ℝ) ^ C) ≤ (L : ℝ) := by
    have hnat : (10 * K) ^ C ≤ L := by rw [hL_def]; exact Nat.le_mul_of_pos_left _ (by omega)
    exact_mod_cast hnat
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have : 0 < L := by rw [hL_def]; positivity
    exact_mod_cast this
  have h9L_pos : (0 : ℝ) < (9 * L : ℝ) := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM0
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hM_rpow : (9 * L : ℝ) ^ (-l₁) ≤ (M : ℝ) ^ (-l₁) := by
    rw [Real.rpow_neg h9L_pos.le, Real.rpow_neg hM_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hM_pos _)
      (Real.rpow_le_rpow hM_pos.le (by exact_mod_cast hM_le) hl₁)
  have hN_rpow : (9 * L : ℝ) ^ (-l₂) ≤ (N : ℝ) ^ (-l₂) := by
    rw [Real.rpow_neg h9L_pos.le, Real.rpow_neg hN_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hN_pos _)
      (Real.rpow_le_rpow hN_pos.le (by exact_mod_cast hN_le) hl₂)
  have h9_ge : (9 : ℝ) ^ (-(1 : ℝ)) ≤ (9 : ℝ) ^ (-(l₁ + l₂)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h9_inv : (9 : ℝ) ^ (-(1 : ℝ)) = 1 / 9 := by rw [Real.rpow_neg_one]; norm_num
  have hL_rpow : (10 * K : ℝ) ^ (2 : ℝ) ≤ (L : ℝ) ^ (1 - l₁ - l₂) := by
    calc (10 * K : ℝ) ^ (2 : ℝ)
        ≤ (10 * K : ℝ) ^ ((C : ℝ) * (1 - l₁ - l₂)) :=
          Real.rpow_le_rpow_of_exponent_le h10K_ge hC
      _ = ((10 * K : ℝ) ^ (C : ℝ)) ^ (1 - l₁ - l₂) := by
          rw [Real.rpow_mul h10K_pos.le]
      _ = ((10 * K : ℝ) ^ C) ^ (1 - l₁ - l₂) := by rw [Real.rpow_natCast]
      _ ≤ (L : ℝ) ^ (1 - l₁ - l₂) :=
          Real.rpow_le_rpow (pow_nonneg h10K_pos.le C) hL_ge_pow (by linarith)
  have hstep1 : (9 * L : ℝ) ^ (-l₁) * (9 * L : ℝ) ^ (-l₂) * ((2 * L : ℕ) : ℝ) =
      2 * (9 : ℝ) ^ (-(l₁ + l₂)) * (L : ℝ) ^ (1 - l₁ - l₂) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    rw [← Real.rpow_add h9L_pos, Real.mul_rpow (by norm_num) hL_pos.le]
    have hexp : (L : ℝ) ^ (-l₁ + -l₂) * (L : ℝ) = (L : ℝ) ^ (1 - l₁ - l₂) := by
      conv_lhs => rhs; rw [← Real.rpow_one (L : ℝ)]
      rw [← Real.rpow_add hL_pos]
      ring_nf
    calc (9 : ℝ) ^ (-l₁ + -l₂) * (L : ℝ) ^ (-l₁ + -l₂) * (2 * (L : ℝ))
        = 2 * (9 : ℝ) ^ (-(l₁ + l₂)) * ((L : ℝ) ^ (-l₁ + -l₂) * (L : ℝ)) := by
          have : -l₁ + -l₂ = -(l₁ + l₂) := by ring
          rw [this]; ring
      _ = 2 * (9 : ℝ) ^ (-(l₁ + l₂)) * (L : ℝ) ^ (1 - l₁ - l₂) := by rw [hexp]
  have hK_real : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hquad : (K : ℝ) ≤ 2 * (1 / 9) * (10 * (K : ℝ)) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith
  have hmid : 2 * (1 / 9) * (10 * (K : ℝ)) ^ (2 : ℝ) ≤
      2 * (9 : ℝ) ^ (-(l₁ + l₂)) * (L : ℝ) ^ (1 - l₁ - l₂) := by
    have hA : 2 * (1 / 9) ≤ 2 * (9 : ℝ) ^ (-(l₁ + l₂)) := by rw [← h9_inv]; linarith
    exact mul_le_mul hA hL_rpow (Real.rpow_nonneg h10K_pos.le _) (by positivity)
  calc (K : ℝ) ≤ 2 * (1 / 9) * (10 * (K : ℝ)) ^ (2 : ℝ) := hquad
    _ ≤ 2 * (9 : ℝ) ^ (-(l₁ + l₂)) * (L : ℝ) ^ (1 - l₁ - l₂) := hmid
    _ = (9 * L : ℝ) ^ (-l₁) * (9 * L : ℝ) ^ (-l₂) * ((2 * L : ℕ) : ℝ) := hstep1.symm
    _ ≤ (M : ℝ) ^ (-l₁) * (N : ℝ) ^ (-l₂) * ((2 * L : ℕ) : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact mul_le_mul hM_rpow hN_rpow (Real.rpow_nonneg h9L_pos.le _)
        (Real.rpow_nonneg hM_pos.le _)

/-- **Repaired Theorem 3 (`0 ≤ l₁, 0 ≤ l₂, 0 < l₁ + l₂ < 1`)**: for every pair of nonnegative
constants `l₁, l₂` with `0 < l₁ + l₂ < 1`, approximating `TMCV` within factor `m^{-l₁} n^{-l₂}` on
graphs of degeneracy `D(G) ≥ 3` (`gapTMCV l₁ l₂`) is `NP`-hard. -/
theorem gapTMCV_npHard_of_add_lt_one {l₁ l₂ : ℝ} (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂)
    (hpos : 0 < l₁ + l₂) (hlt : l₁ + l₂ < 1) :
    PromiseProblem.NPHard encTMCVDecisionInstance (gapTMCV l₁ l₂) := by
  let C : ℕ := Nat.ceil (2 / (1 - l₁ - l₂)) + 1
  have h1sub : 0 < 1 - l₁ - l₂ := by linarith
  have hC1 : 1 ≤ C := Nat.le_add_left 1 _
  have hC_bound : 2 ≤ (C : ℝ) * (1 - l₁ - l₂) := by
    have hceil : 2 / (1 - l₁ - l₂) ≤ (C : ℝ) := by
      have h1 : 2 / (1 - l₁ - l₂) ≤ (Nat.ceil (2 / (1 - l₁ - l₂)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (2 / (1 - l₁ - l₂)) : ℝ) ≤ (C : ℝ) := by
        exact_mod_cast Nat.le_succ _
      exact h1.trans h2
    calc (2 : ℝ) = (2 / (1 - l₁ - l₂)) * (1 - l₁ - l₂) := (div_mul_cancel₀ 2 h1sub.ne').symm
      _ ≤ (C : ℝ) * (1 - l₁ - l₂) := mul_le_mul_of_nonneg_right hceil h1sub.le
  refine (PromiseProblem.npHard_ofSet_iff.mpr SetCover_npHard).trans
    ⟨setCoverToGapTMCV C, computableInPolyTime_setCoverToGapTMCV C, ?_, ?_⟩
  · intro x hx
    rw [PromiseProblem.yes_ofSet] at hx
    rcases x with ⟨S, r⟩
    simp only [setCoverToGapTMCV]
    by_cases hn0 : (setSystemGroundDistinct S).length = 0
    · simp only [hn0, beq_self_eq_true, ↓reduceIte]
      exact fixedYesGapTMCV_mem_yes l₁ l₂
    · have hbf : ((setSystemGroundDistinct S).length == 0) = false := beq_false_of_ne hn0
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hn : 0 < (setSystemGroundDistinct S).length := Nat.pos_of_ne_zero hn0
      have hL3 : 3 ≤ inapproxPrismLen C S := by
        change 3 ≤ 9 * (10 * (4 * S.sets.length + (S.sets.length + 3) *
          (setSystemGroundDistinct S).length + 1)) ^ C
        have h1 : 1 ≤ (10 * (4 * S.sets.length + (S.sets.length + 3) *
            (setSystemGroundDistinct S).length + 1)) ^ C := Nat.one_le_pow _ _ (by omega)
        omega
      rw [gapTMCV, PromiseProblem.yes_restrict]
      refine ⟨PromiseProblem.mem_yes_gapMax.mpr ?_, ?_⟩
      · exact_mod_cast inapproxGadget_yes hx hn hL3
      · change 3 ≤ (inapproxGadget (inapproxPrismLen C S) S r).inst.degeneracy
        rw [inapproxGadget_degeneracy r hn hL3]
  · intro x hx
    rw [PromiseProblem.no_ofSet, Set.mem_compl_iff] at hx
    rcases x with ⟨S, r⟩
    have hn0 : (setSystemGroundDistinct S).length ≠ 0 := by
      intro h0
      apply hx
      refine mem_SetCover_iff.mpr ⟨∅, ?_, Nat.zero_le r⟩
      intro u hu
      have hu' : u ∈ setSystemGroundDistinct S := Graph.mem_distinctVertices.mpr hu
      have hlen : 0 < (setSystemGroundDistinct S).length := List.length_pos_of_mem hu'
      omega
    have hn : 0 < (setSystemGroundDistinct S).length := Nat.pos_of_ne_zero hn0
    have hbf : ((setSystemGroundDistinct S).length == 0) = false := beq_false_of_ne hn0
    simp only [setCoverToGapTMCV, hbf, Bool.false_eq_true, ↓reduceIte]
    let m₀ := S.sets.length
    let n := (setSystemGroundDistinct S).length
    let K := 4 * m₀ + (m₀ + 3) * n + 1
    let L := inapproxPrismLen C S
    have hK4 : 4 ≤ K := by
      have : 3 ≤ (m₀ + 3) * n := by
        calc 3 = 3 * 1 := by ring
          _ ≤ (m₀ + 3) * n := Nat.mul_le_mul (by omega) hn
      omega
    have hL_def : L = 9 * (10 * K) ^ C := rfl
    have hKL : K ≤ L := by
      have h1 : K ≤ 10 * K := by omega
      have h2 : 10 * K ≤ (10 * K) ^ C := Nat.le_self_pow (by omega) _
      rw [hL_def]
      omega
    have hL3 : 3 ≤ L := by omega
    have hdeg : (inapproxGadget L S r).inst.degeneracy = 3 := inapproxGadget_degeneracy r hn hL3
    have hN_eq : (inapproxGadget L S r).inst.numVertices = K + 2 * L := by
      rw [inapproxGadget_numVertices]
    have hN_le : (inapproxGadget L S r).inst.numVertices ≤ 9 * L := by omega
    have hM_le : (inapproxGadget L S r).inst.numEdges ≤ 9 * L := by
      have h1 := inapproxGadget_numEdges_le r hn hL3
      omega
    have hN4 := four_le_numVertices_of_three_le_degeneracy hdeg.ge
    have hM6 := six_le_numEdges_of_three_le_degeneracy hdeg.ge
    have hopt_le : (inapproxGadget L S r).inst.opt ≤ K :=
      (inapproxGadget_no hx hn hL3).trans (Nat.le_succ _)
    have hgap := inapprox_gap_algebra hl₁ hl₂ hlt hC_bound hK4 hL_def
      (by omega : 0 < (inapproxGadget L S r).inst.numEdges)
      (by omega : 0 < (inapproxGadget L S r).inst.numVertices) hM_le hN_le
    rw [gapTMCV, PromiseProblem.no_restrict]
    refine ⟨PromiseProblem.mem_no_gapMax.mpr ⟨?_, ?_⟩, hdeg.ge⟩
    · exact le_trans (by exact_mod_cast hopt_le) hgap
    · have hm1 : (1 : ℝ) < ((inapproxGadget L S r).inst.numEdges : ℝ) := by
        exact_mod_cast (by omega : 1 < (inapproxGadget L S r).inst.numEdges)
      have hn1 : (1 : ℝ) < ((inapproxGadget L S r).inst.numVertices : ℝ) := by
        exact_mod_cast (by omega : 1 < (inapproxGadget L S r).inst.numVertices)
      have hfac := rpow_neg_lt_one hm1 hn1 hl₁ hl₂ hpos
      have hthr_pos : (0 : ℝ) < ((inapproxGadget L S r).threshold : ℝ) := by
        rw [inapproxGadget_threshold]; exact_mod_cast (by omega : 0 < 2 * L)
      calc ((inapproxGadget L S r).inst.numEdges : ℝ) ^ (-l₁) *
              ((inapproxGadget L S r).inst.numVertices : ℝ) ^ (-l₂) *
              ((inapproxGadget L S r).threshold : ℝ)
          < 1 * ((inapproxGadget L S r).threshold : ℝ) :=
            mul_lt_mul_of_pos_right hfac hthr_pos
        _ = ((inapproxGadget L S r).threshold : ℝ) := one_mul _

end Theorem3

end Papers.arxiv_2012_10036
