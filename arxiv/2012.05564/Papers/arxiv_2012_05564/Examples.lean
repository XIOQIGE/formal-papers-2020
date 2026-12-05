module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucian-Ionut Gavrila, Alexandru Popa, "A
   novel algorithm for clearing financial obligations between companies -- an application within
   the Romanian Ministry of Economy", arXiv:2012.05564, https://arxiv.org/abs/2012.05564.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_05564.Optimization
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Worked Examples, Phase 4 Counterexamples, and Joint Non-Degenerate Witnesses

This module formalizes all three worked examples from `arXiv:2012.05564`
(`main.tex:89, 170, 313-317`), provides formal counterexamples to the two Phase 4 discrepancies
(`main.tex:313` remark on edge `BC` and `main.tex:318` single-root Algorithm 4 invocation), and
constructs an unconditional non-degenerate joint-hypothesis witness for the full 4-phase netting
pipeline.

## Main definitions

- `fig3Graph`, `fig3ABCD`, `fig3ABDEF`, `fig3BCGH`, `fig3Weight`: 8-company invoice digraph and
  circuit family from Figure 3 (`main.tex:313-317`).

## Main results

- `example1_three_companies_netting`: 3-company clearing example (`main.tex:89`).
- `example2_four_companies_netting`: 4-company Figure 2 example (`main.tex:170`).
- `figure3_general_settlement_and_BC_nonzero`: universal Figure 3 calculation (`main.tex:313`)
  proving `settleSeqWeight w [fig3ABDEF, fig3ABCD] 1 2 = 200 ≠ 0` and
  `totalNettedAmount w [fig3ABDEF, fig3ABCD, fig3BCGH] = 29000`.
- `singleRoot_optFrom_suboptimal_figure3`: disproof of `main.tex:318`'s single-arbitrary-root
  Algorithm 4 invocation (`28000 < 29000`) and sharpness of `optimizeNetting`.
- `runNettingPipeline_nondegenerate_witness`: unconditional non-degenerate 2-SCC joint-hypothesis
  witness for `runNettingPipeline_optimal_unrestricted` and `runNettingPipeline_isActiveSeq`.
-/

public section

namespace Papers.arxiv_2012_05564

open Cslib.Algorithms.Lean.DFS

/-! ### Worked Examples 1 and 2 (`main.tex:89, 170`) -/

section BasicExamples

/-- **Worked Example 1 (`main.tex:89`)**: three companies `A (0), B (1), C (2)` with debts
`A → B : 32000`, `B → C : 23000`, `C → A : 25000`. Settling the circuit `A → B → C → A` clears
`23000` per edge (`69000` total), leaving `A → B : 9000`, `B → C : 0`, `C → A : 2000`. -/
theorem example1_three_companies_netting :
    let G : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)⟩
    let w : Fin 3 → Fin 3 → ℝ := fun u v ↦
      if u = 0 ∧ v = 1 then 32000
      else if u = 1 ∧ v = 2 then 23000
      else if u = 2 ∧ v = 0 then 25000
      else 0
    let c : SimpleCircuit G :=
      SimpleCircuit.ofCycleList (s := (0 : Fin 3)) (rest := [1, 2]) (by decide) (by
        simp [G])
    c.minWeight w = 23000 ∧
      nettedAmount w c = 69000 ∧
      settleWeight w c 0 1 = 9000 ∧
      settleWeight w c 1 2 = 0 ∧
      settleWeight w c 2 0 = 2000 := by
  intro G w c
  have he : c.edges = [(0, 1), (1, 2), (2, 0)] := by
    rw [SimpleCircuit.edges_eq_zip, SimpleCircuit.vertices_ofCycleList]; rfl
  have hmin : c.minWeight w = 23000 := by
    apply le_antisymm
    · calc c.minWeight w ≤ w 1 2 := c.minWeight_le w (by simp [he])
        _ = 23000 := by simp [w]
    · refine c.le_minWeight w ?_
      intro u v huv
      rw [he] at huv
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [w]
  have hlen : c.length = 3 := by rw [SimpleCircuit.length_ofCycleList]; rfl
  refine ⟨hmin, ?_, ?_, ?_, ?_⟩
  · rw [nettedAmount_eq, hlen, hmin]; norm_num
  · rw [settleWeight_of_mem _ _ (by simp [he]), hmin]; norm_num [w]
  · rw [settleWeight_of_mem _ _ (by simp [he]), hmin]; norm_num [w]
  · rw [settleWeight_of_mem _ _ (by simp [he]), hmin]; norm_num [w]

/-- **Worked Example 2 (Figure 2, `main.tex:170`)**: four companies `A (0), B (1), C (2), D (3)`
forming circuit `A → B → C → D → A` whose unique minimum edge is `D → A` with weight `600`.
Settling clears `600` per edge (`2400` total), reducing `D → A` to `0` while keeping `A → B`,
`B → C`, and `C → D` strictly positive. -/
theorem example2_four_companies_netting (w : Fin 4 → Fin 4 → ℝ)
    (hAB : 600 < w 0 1) (hBC : 600 < w 1 2) (hCD : 600 < w 2 3) (hDA : w 3 0 = 600) :
    let G : Digraph (Fin 4) :=
      ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0)⟩
    let c : SimpleCircuit G :=
      SimpleCircuit.ofCycleList (s := (0 : Fin 4)) (rest := [1, 2, 3]) (by decide) (by
        simp [G])
    c.minWeight w = 600 ∧
      nettedAmount w c = 2400 ∧
      settleWeight w c 3 0 = 0 ∧
      0 < settleWeight w c 0 1 ∧
      0 < settleWeight w c 1 2 ∧
      0 < settleWeight w c 2 3 := by
  intro G c
  have he : c.edges = [(0, 1), (1, 2), (2, 3), (3, 0)] := by
    rw [SimpleCircuit.edges_eq_zip, SimpleCircuit.vertices_ofCycleList]; rfl
  have hmin : c.minWeight w = 600 := by
    apply le_antisymm
    · calc c.minWeight w ≤ w 3 0 := c.minWeight_le w (by simp [he])
        _ = 600 := hDA
    · refine c.le_minWeight w ?_
      intro u v huv
      rw [he] at huv
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have hlen : c.length = 4 := by rw [SimpleCircuit.length_ofCycleList]; rfl
  refine ⟨hmin, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nettedAmount_eq, hlen, hmin]; norm_num
  · rw [settleWeight_of_mem _ _ (by simp [he]), hmin, hDA]; norm_num
  · rw [settleWeight_of_mem _ _ (by simp [he]), hmin]; linarith
  · rw [settleWeight_of_mem _ _ (by simp [he]), hmin]; linarith
  · rw [settleWeight_of_mem _ _ (by simp [he]), hmin]; linarith

end BasicExamples

/-! ### Worked Example 3 (Figure 3) and Phase 4 Counterexamples (`main.tex:313-318`) -/

section Figure3Example

/-- Underlying 8-company digraph for Figure 3 (`main.tex:313-317`):
vertices `0=A, 1=B, 2=C, 3=D, 4=E, 5=F, 6=G, 7=H` supporting the three circuits
`ABCD`, `ABDEF`, and `BCGH`. -/
def fig3Graph : Digraph (Fin 8) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
    (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 0) ∨
    (u = 2 ∧ v = 6) ∨ (u = 6 ∧ v = 7) ∨ (u = 7 ∧ v = 1)

private theorem fig3ABCD_nodup : ([0, 1, 2, 3] : List (Fin 8)).Nodup := by decide

private theorem fig3ABCD_chain : List.IsChain fig3Graph.Adj ([0, 1, 2, 3] ++ [0]) := by
  simp [fig3Graph]

private theorem fig3ABDEF_nodup : ([0, 1, 3, 4, 5] : List (Fin 8)).Nodup := by decide

private theorem fig3ABDEF_chain : List.IsChain fig3Graph.Adj ([0, 1, 3, 4, 5] ++ [0]) := by
  simp [fig3Graph]

private theorem fig3BCGH_nodup : ([1, 2, 6, 7] : List (Fin 8)).Nodup := by decide

private theorem fig3BCGH_chain : List.IsChain fig3Graph.Adj ([1, 2, 6, 7] ++ [1]) := by
  simp [fig3Graph]

/-- Circuit `ABCD` (`0 → 1 → 2 → 3 → 0`) in Figure 3 (`main.tex:313`). -/
noncomputable def fig3ABCD : SimpleCircuit fig3Graph :=
  SimpleCircuit.ofCycleList fig3ABCD_nodup fig3ABCD_chain

/-- Circuit `ABDEF` (`0 → 1 → 3 → 4 → 5 → 0`) in Figure 3 (`main.tex:313`). -/
noncomputable def fig3ABDEF : SimpleCircuit fig3Graph :=
  SimpleCircuit.ofCycleList fig3ABDEF_nodup fig3ABDEF_chain

/-- Circuit `BCGH` (`1 → 2 → 6 → 7 → 1`) in Figure 3 (`main.tex:313`). -/
noncomputable def fig3BCGH : SimpleCircuit fig3Graph :=
  SimpleCircuit.ofCycleList fig3BCGH_nodup fig3BCGH_chain

private theorem fig3ABCD_length : fig3ABCD.length = 4 := by
  rw [fig3ABCD, SimpleCircuit.length_ofCycleList]; rfl

private theorem fig3ABDEF_length : fig3ABDEF.length = 5 := by
  rw [fig3ABDEF, SimpleCircuit.length_ofCycleList]; rfl

private theorem fig3BCGH_length : fig3BCGH.length = 4 := by
  rw [fig3BCGH, SimpleCircuit.length_ofCycleList]; rfl

private theorem fig3ABCD_edges : fig3ABCD.edges = [(0, 1), (1, 2), (2, 3), (3, 0)] := by
  rw [fig3ABCD, SimpleCircuit.edges_eq_zip, SimpleCircuit.vertices_ofCycleList]; rfl

private theorem fig3ABDEF_edges :
    fig3ABDEF.edges = [(0, 1), (1, 3), (3, 4), (4, 5), (5, 0)] := by
  rw [fig3ABDEF, SimpleCircuit.edges_eq_zip, SimpleCircuit.vertices_ofCycleList]; rfl

private theorem fig3BCGH_edges : fig3BCGH.edges = [(1, 2), (2, 6), (6, 7), (7, 1)] := by
  rw [fig3BCGH, SimpleCircuit.edges_eq_zip, SimpleCircuit.vertices_ofCycleList]; rfl

private theorem fig3ABDEF_disjoint_BCGH : Disjoint fig3ABDEF.edgeFinset fig3BCGH.edgeFinset := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  have h1 := (fig3ABDEF.mem_edgeFinset_iff e).1 he1
  have h2 := (fig3BCGH.mem_edgeFinset_iff e).1 he2
  rw [fig3ABDEF_edges] at h1
  rw [fig3BCGH_edges] at h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with h | h | h | h <;> cases h

/-- **Worked Example 3 & Refutation of the `main.tex:313` Remark on Edge `BC`**:
for *any* weight assignment `w` satisfying the Figure 3 parameters (`w(A,B) = w(B,C) = 7000`,
`w(C,D) ≥ 7000`, `w(D,A) ≥ 7000`, `fig3ABDEF.minWeight w = 200`, `fig3BCGH.minWeight w = 300`):
1. Settling `[ABCD]` nets `28000` and zeroes both `ABDEF` and `BCGH`.
2. Settling `[ABDEF, ABCD]` nets `28200`.
3. **Counterexample to `main.tex:313`**: after `[ABDEF, ABCD]`, edge `B → C` retains weight
   `200 ≠ 0` (not `0` as stated in `main.tex:313`), `BCGH` still has minimum edge weight `200 > 0`,
   and appending `BCGH` (`[ABDEF, ABCD, BCGH]`) nets `29000`.
4. Settling `[ABDEF, BCGH, ABCD]` also nets `29000`. -/
theorem figure3_general_settlement_and_BC_nonzero (w : Fin 8 → Fin 8 → ℝ)
    (hAB : w 0 1 = 7000) (hBC : w 1 2 = 7000) (hCD : 7000 ≤ w 2 3) (hDA : 7000 ≤ w 3 0)
    (hABDEF : fig3ABDEF.minWeight w = 200) (hBCGH : fig3BCGH.minWeight w = 300) :
    nettedAmount w fig3ABCD = 28000 ∧
      fig3ABDEF.minWeight (settleWeight w fig3ABCD) = 0 ∧
      fig3BCGH.minWeight (settleWeight w fig3ABCD) = 0 ∧
      totalNettedAmount w [fig3ABDEF, fig3ABCD] = 28200 ∧
      settleSeqWeight w [fig3ABDEF, fig3ABCD] 1 2 = 200 ∧
      fig3BCGH.minWeight (settleSeqWeight w [fig3ABDEF, fig3ABCD]) = 200 ∧
      totalNettedAmount w [fig3ABDEF, fig3ABCD, fig3BCGH] = 29000 ∧
      totalNettedAmount w [fig3ABDEF, fig3BCGH, fig3ABCD] = 29000 := by
  have hmin1 : fig3ABCD.minWeight w = 7000 := by
    apply le_antisymm
    · calc fig3ABCD.minWeight w ≤ w 0 1 := fig3ABCD.minWeight_le w (by simp [fig3ABCD_edges])
        _ = 7000 := hAB
    · refine fig3ABCD.le_minWeight w ?_
      intro u v huv
      rw [fig3ABCD_edges] at huv
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have hnet1 : nettedAmount w fig3ABCD = 28000 := by
    rw [nettedAmount_eq, fig3ABCD_length, hmin1]; norm_num
  have h2_after_1 : fig3ABDEF.minWeight (settleWeight w fig3ABCD) = 0 := by
    apply le_antisymm
    · calc fig3ABDEF.minWeight (settleWeight w fig3ABCD)
          ≤ settleWeight w fig3ABCD 0 1 := fig3ABDEF.minWeight_le _ (by simp [fig3ABDEF_edges])
        _ = 0 := by rw [settleWeight_of_mem _ _ (by simp [fig3ABCD_edges]), hAB, hmin1]; norm_num
    · refine fig3ABDEF.le_minWeight _ ?_
      intro u v huv
      by_cases hmem : (u, v) ∈ fig3ABCD.edges
      · rw [settleWeight_of_mem _ _ hmem]
        linarith [fig3ABCD.minWeight_le w hmem]
      · rw [settleWeight_of_notMem _ _ hmem]
        linarith [fig3ABDEF.minWeight_le w huv]
  have h3_after_1 : fig3BCGH.minWeight (settleWeight w fig3ABCD) = 0 := by
    apply le_antisymm
    · calc fig3BCGH.minWeight (settleWeight w fig3ABCD)
          ≤ settleWeight w fig3ABCD 1 2 := fig3BCGH.minWeight_le _ (by simp [fig3BCGH_edges])
        _ = 0 := by rw [settleWeight_of_mem _ _ (by simp [fig3ABCD_edges]), hBC, hmin1]; norm_num
    · refine fig3BCGH.le_minWeight _ ?_
      intro u v huv
      by_cases hmem : (u, v) ∈ fig3ABCD.edges
      · rw [settleWeight_of_mem _ _ hmem]
        linarith [fig3ABCD.minWeight_le w hmem]
      · rw [settleWeight_of_notMem _ _ hmem]
        linarith [fig3BCGH.minWeight_le w huv]
  set w1 := settleWeight w fig3ABDEF
  have hw1_AB : w1 0 1 = 6800 := by
    dsimp only [w1]
    rw [settleWeight_of_mem _ _ (by simp [fig3ABDEF_edges]), hAB, hABDEF]; norm_num
  have hw1_BC : w1 1 2 = 7000 := by
    dsimp only [w1]
    rw [settleWeight_of_notMem _ _ (by simp [fig3ABDEF_edges]), hBC]
  have hw1_CD : 7000 ≤ w1 2 3 := by
    dsimp only [w1]
    rw [settleWeight_of_notMem _ _ (by simp [fig3ABDEF_edges])]; exact hCD
  have hw1_DA : 7000 ≤ w1 3 0 := by
    dsimp only [w1]
    rw [settleWeight_of_notMem _ _ (by simp [fig3ABDEF_edges])]; exact hDA
  have hmin1_w1 : fig3ABCD.minWeight w1 = 6800 := by
    apply le_antisymm
    · calc fig3ABCD.minWeight w1 ≤ w1 0 1 := fig3ABCD.minWeight_le w1 (by simp [fig3ABCD_edges])
        _ = 6800 := hw1_AB
    · refine fig3ABCD.le_minWeight w1 ?_
      intro u v huv
      rw [fig3ABCD_edges] at huv
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have htot_21 : totalNettedAmount w [fig3ABDEF, fig3ABCD] = 28200 := by
    simp only [totalNettedAmount_cons, totalNettedAmount_nil, add_zero, nettedAmount_eq,
      fig3ABDEF_length, hABDEF, fig3ABCD_length]
    change (5 : ℝ) * 200 + (4 : ℝ) * fig3ABCD.minWeight w1 = 28200
    rw [hmin1_w1]; norm_num
  set w21 := settleWeight w1 fig3ABCD
  have hw21_BC : w21 1 2 = 200 := by
    dsimp only [w21]
    rw [settleWeight_of_mem _ _ (by simp [fig3ABCD_edges]), hw1_BC, hmin1_w1]; norm_num
  have hmin3_w21 : fig3BCGH.minWeight w21 = 200 := by
    apply le_antisymm
    · calc fig3BCGH.minWeight w21 ≤ w21 1 2 := fig3BCGH.minWeight_le w21 (by simp [fig3BCGH_edges])
        _ = 200 := hw21_BC
    · refine fig3BCGH.le_minWeight w21 ?_
      intro u v huv
      rw [fig3BCGH_edges] at huv
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · linarith
      · have he1 : (2, 6) ∉ fig3ABCD.edges := by simp [fig3ABCD_edges]
        have he2 : (2, 6) ∉ fig3ABDEF.edges := by simp [fig3ABDEF_edges]
        have hle : fig3BCGH.minWeight w ≤ w 2 6 :=
          fig3BCGH.minWeight_le w (by simp [fig3BCGH_edges])
        dsimp only [w21, w1]
        rw [settleWeight_of_notMem _ _ he1, settleWeight_of_notMem _ _ he2]
        linarith
      · have he1 : (6, 7) ∉ fig3ABCD.edges := by simp [fig3ABCD_edges]
        have he2 : (6, 7) ∉ fig3ABDEF.edges := by simp [fig3ABDEF_edges]
        have hle : fig3BCGH.minWeight w ≤ w 6 7 :=
          fig3BCGH.minWeight_le w (by simp [fig3BCGH_edges])
        dsimp only [w21, w1]
        rw [settleWeight_of_notMem _ _ he1, settleWeight_of_notMem _ _ he2]
        linarith
      · have he1 : (7, 1) ∉ fig3ABCD.edges := by simp [fig3ABCD_edges]
        have he2 : (7, 1) ∉ fig3ABDEF.edges := by simp [fig3ABDEF_edges]
        have hle : fig3BCGH.minWeight w ≤ w 7 1 :=
          fig3BCGH.minWeight_le w (by simp [fig3BCGH_edges])
        dsimp only [w21, w1]
        rw [settleWeight_of_notMem _ _ he1, settleWeight_of_notMem _ _ he2]
        linarith
  have htot_213 : totalNettedAmount w [fig3ABDEF, fig3ABCD, fig3BCGH] = 29000 := by
    have happ : ([fig3ABDEF, fig3ABCD] ++ [fig3BCGH]) = [fig3ABDEF, fig3ABCD, fig3BCGH] := rfl
    rw [← happ, totalNettedAmount_append, htot_21]
    simp only [settleSeqWeight_cons, settleSeqWeight_nil, totalNettedAmount_cons,
      totalNettedAmount_nil, add_zero, nettedAmount_eq, fig3BCGH_length]
    change 28200 + (4 : ℝ) * fig3BCGH.minWeight w21 = 29000
    rw [hmin3_w21]; norm_num
  have hmin3_w1 : fig3BCGH.minWeight w1 = 300 := by
    rw [minWeight_settleWeight_of_disjoint w fig3ABDEF_disjoint_BCGH, hBCGH]
  set w23 := settleWeight w1 fig3BCGH
  have hw23_AB : w23 0 1 = 6800 := by
    dsimp only [w23]
    rw [settleWeight_of_notMem _ _ (by simp [fig3BCGH_edges]), hw1_AB]
  have hw23_BC : w23 1 2 = 6700 := by
    dsimp only [w23]
    rw [settleWeight_of_mem _ _ (by simp [fig3BCGH_edges]), hw1_BC, hmin3_w1]; norm_num
  have hw23_CD : 7000 ≤ w23 2 3 := by
    dsimp only [w23]
    rw [settleWeight_of_notMem _ _ (by simp [fig3BCGH_edges])]; exact hw1_CD
  have hw23_DA : 7000 ≤ w23 3 0 := by
    dsimp only [w23]
    rw [settleWeight_of_notMem _ _ (by simp [fig3BCGH_edges])]; exact hw1_DA
  have hmin1_w23 : fig3ABCD.minWeight w23 = 6700 := by
    apply le_antisymm
    · calc fig3ABCD.minWeight w23 ≤ w23 1 2 := fig3ABCD.minWeight_le w23 (by simp [fig3ABCD_edges])
        _ = 6700 := hw23_BC
    · refine fig3ABCD.le_minWeight w23 ?_
      intro u v huv
      rw [fig3ABCD_edges] at huv
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have htot_231 : totalNettedAmount w [fig3ABDEF, fig3BCGH, fig3ABCD] = 29000 := by
    simp only [totalNettedAmount_cons, totalNettedAmount_nil, add_zero, nettedAmount_eq,
      fig3ABDEF_length, hABDEF, fig3BCGH_length, fig3ABCD_length]
    change (5 : ℝ) * 200 + ((4 : ℝ) * fig3BCGH.minWeight w1 +
      (4 : ℝ) * fig3ABCD.minWeight w23) = 29000
    rw [hmin3_w1, hmin1_w23]; norm_num
  have hw21_eq : settleSeqWeight w [fig3ABDEF, fig3ABCD] = w21 := by
    simp [w21, w1, settleSeqWeight_cons, settleSeqWeight_nil]
  exact ⟨hnet1, h2_after_1, h3_after_1, htot_21, hw21_eq ▸ hw21_BC, hw21_eq ▸ hmin3_w21,
    htot_213, htot_231⟩

/-- Concrete weight function instantiating Figure 3 (`main.tex:313, 317`). -/
def fig3Weight : Fin 8 → Fin 8 → ℝ := fun u v ↦
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0) then 7000
  else if (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 0) then 200
  else if (u = 2 ∧ v = 6) ∨ (u = 6 ∧ v = 7) ∨ (u = 7 ∧ v = 1) then 300
  else 0

/-- **Counterexample to single-root Algorithm 4 (`main.tex:318`) & Sharpness of Multi-Root Repair**:
on the Figure 3 circuit pool `[ABCD, ABDEF, BCGH]`, selecting `ABCD` as the single arbitrary root
for `OptimizationAlgorithm(v)` (`optFrom`) nets only `28000`, whereas the repaired multi-root
`optimizeNetting` attains the exact pool optimum `29000`. -/
theorem singleRoot_optFrom_suboptimal_figure3 :
    let pool : List (SimpleCircuit fig3Graph) := [fig3ABCD, fig3ABDEF, fig3BCGH]
    totalNettedAmount fig3Weight (optFrom fig3Weight fig3ABCD pool) = 28000 ∧
      totalNettedAmount fig3Weight (optimizeNetting fig3Weight pool) = 29000 ∧
      totalNettedAmount fig3Weight (optFrom fig3Weight fig3ABCD pool) <
        totalNettedAmount fig3Weight (optimizeNetting fig3Weight pool) := by
  intro pool
  have hw : ∀ u v : Fin 8, fig3Graph.Adj u v → 0 ≤ fig3Weight u v := by
    intro u v _
    unfold fig3Weight
    split_ifs <;> norm_num
  have hAB : fig3Weight 0 1 = 7000 := by simp [fig3Weight]
  have hBC : fig3Weight 1 2 = 7000 := by simp [fig3Weight]
  have hCD : 7000 ≤ fig3Weight 2 3 := by simp [fig3Weight]
  have hDA : 7000 ≤ fig3Weight 3 0 := by simp [fig3Weight]
  have hABDEF : fig3ABDEF.minWeight fig3Weight = 200 := by
    apply le_antisymm
    · calc fig3ABDEF.minWeight fig3Weight
          ≤ fig3Weight 1 3 := fig3ABDEF.minWeight_le _ (by simp [fig3ABDEF_edges])
        _ = 200 := by simp [fig3Weight]
    · refine fig3ABDEF.le_minWeight _ ?_
      intro u v huv
      rw [fig3ABDEF_edges] at huv
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        norm_num [fig3Weight]
  have hBCGH : fig3BCGH.minWeight fig3Weight = 300 := by
    apply le_antisymm
    · calc fig3BCGH.minWeight fig3Weight
          ≤ fig3Weight 2 6 := fig3BCGH.minWeight_le _ (by simp [fig3BCGH_edges])
        _ = 300 := by simp [fig3Weight]
    · refine fig3BCGH.le_minWeight _ ?_
      intro u v huv
      rw [fig3BCGH_edges] at huv
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        norm_num [fig3Weight]
  obtain ⟨hnet1, h2_0, h3_0, htot_21, _, _, htot_213, htot_231⟩ :=
    figure3_general_settlement_and_BC_nonzero fig3Weight hAB hBC hCD hDA hABDEF hBCGH
  have h1_0 : fig3ABCD.minWeight (settleWeight fig3Weight fig3ABCD) = 0 :=
    minWeight_settleWeight_self hw fig3ABCD
  have h1_pos : 0 < fig3ABCD.minWeight fig3Weight := by
    rw [nettedAmount_eq, fig3ABCD_length] at hnet1
    norm_num at hnet1
    linarith
  have hoptFrom : totalNettedAmount fig3Weight (optFrom fig3Weight fig3ABCD pool) = 28000 := by
    have hsing : optFrom fig3Weight fig3ABCD pool = [fig3ABCD] := by
      refine optFrom_eq_singleton_of_forall_not_pos fig3Weight fig3ABCD pool h1_pos ?_
      intro c hc
      simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · linarith
      · linarith
      · linarith
    rw [hsing, totalNettedAmount_cons, totalNettedAmount_nil, add_zero, hnet1]
  have hoptNet : totalNettedAmount fig3Weight (optimizeNetting fig3Weight pool) = 29000 := by
    have hopt := (isOptimalNettingSeqFrom_iff fig3Graph fig3Weight pool _).1
      (optimizeNetting_optimal hw pool)
    apply le_antisymm
    · have hact := optimizeNetting_isActiveSeq hw pool
      have hsub := hopt.1
      set seq := optimizeNetting fig3Weight pool
      have hnd := hact.nodup hw
      cases hseq : seq with
      | nil => simp [totalNettedAmount_nil]
      | cons c cs =>
        have hc_pool : c ∈ pool := hsub c (by simp [hseq])
        simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at hc_pool
        have hcs_pool : ∀ d ∈ cs, d ∈ pool := fun d hd ↦ hsub d (by simp [hseq, hd])
        rcases hc_pool with rfl | rfl | rfl
        · have hle := optFrom_optimal_among_head hw fig3ABCD pool cs hcs_pool
          rw [ite_eq_left_iff.2 (fun h ↦ absurd h1_pos h), hoptFrom] at hle
          linarith
        · have hnd_c : (fig3ABDEF :: cs).Nodup := hseq ▸ hnd
          have hnot_abdef : fig3ABDEF ∉ cs := (List.nodup_cons.1 hnd_c).1
          have hcs_nd : cs.Nodup := (List.nodup_cons.1 hnd_c).2
          have hcs_two : ∀ d ∈ cs, d = fig3ABCD ∨ d = fig3BCGH := by
            intro d hd
            have := hcs_pool d hd
            simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at this
            rcases this with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd hd hnot_abdef
            · exact Or.inr rfl
          cases cs with
          | nil =>
            rw [totalNettedAmount_cons, totalNettedAmount_nil, add_zero, nettedAmount_eq,
              fig3ABDEF_length, hABDEF]
            norm_num
          | cons d₁ tl =>
            rcases List.nodup_cons.1 hcs_nd with ⟨hd₁_not, htl_nd⟩
            rcases hcs_two d₁ List.mem_cons_self with rfl | rfl
            · cases tl with
              | nil => linarith
              | cons d₂ tl2 =>
                have hd₂ : d₂ = fig3BCGH := by
                  rcases hcs_two d₂ (List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl
                  · exact absurd List.mem_cons_self hd₁_not
                  · rfl
                subst hd₂
                cases tl2 with
                | nil => linarith
                | cons d₃ _ =>
                  rcases List.nodup_cons.1 htl_nd with ⟨hd₂_not, _⟩
                  rcases hcs_two d₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    List.mem_cons_self)) with rfl | rfl
                  · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hd₁_not
                  · exact absurd List.mem_cons_self hd₂_not
            · cases tl with
              | nil =>
                simp only [totalNettedAmount_cons, totalNettedAmount_nil, add_zero,
                  nettedAmount_eq, fig3ABDEF_length, hABDEF, fig3BCGH_length,
                  minWeight_settleWeight_of_disjoint _ fig3ABDEF_disjoint_BCGH, hBCGH]
                norm_num
              | cons d₂ tl2 =>
                have hd₂ : d₂ = fig3ABCD := by
                  rcases hcs_two d₂ (List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl
                  · rfl
                  · exact absurd List.mem_cons_self hd₁_not
                subst hd₂
                cases tl2 with
                | nil => linarith
                | cons d₃ _ =>
                  rcases List.nodup_cons.1 htl_nd with ⟨hd₂_not, _⟩
                  rcases hcs_two d₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    List.mem_cons_self)) with rfl | rfl
                  · exact absurd List.mem_cons_self hd₂_not
                  · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hd₁_not
        · have hnd_c : (fig3BCGH :: cs).Nodup := hseq ▸ hnd
          have hnot_bcgh : fig3BCGH ∉ cs := (List.nodup_cons.1 hnd_c).1
          have hcs_nd : cs.Nodup := (List.nodup_cons.1 hnd_c).2
          have hcs_two : ∀ d ∈ cs, d = fig3ABCD ∨ d = fig3ABDEF := by
            intro d hd
            have := hcs_pool d hd
            simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at this
            rcases this with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hd hnot_bcgh
          set w3 := settleWeight fig3Weight fig3BCGH
          have hw3_BC : w3 1 2 = 6700 := by
            dsimp only [w3]
            rw [settleWeight_of_mem _ _ (by simp [fig3BCGH_edges]), hBC, hBCGH]; norm_num
          have hw3_AB : w3 0 1 = 7000 := by
            dsimp only [w3]
            rw [settleWeight_of_notMem _ _ (by simp [fig3BCGH_edges]), hAB]
          have hw3_CD : w3 2 3 = 7000 := by
            dsimp only [w3]
            rw [settleWeight_of_notMem _ _ (by simp [fig3BCGH_edges])]; simp [fig3Weight]
          have hw3_DA : w3 3 0 = 7000 := by
            dsimp only [w3]
            rw [settleWeight_of_notMem _ _ (by simp [fig3BCGH_edges])]; simp [fig3Weight]
          have hmin1_w3 : fig3ABCD.minWeight w3 = 6700 := by
            apply le_antisymm
            · calc fig3ABCD.minWeight w3 ≤ w3 1 2 :=
                  fig3ABCD.minWeight_le w3 (by simp [fig3ABCD_edges])
                _ = 6700 := hw3_BC
            · refine fig3ABCD.le_minWeight w3 ?_
              intro u v huv
              rw [fig3ABCD_edges] at huv
              simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at huv
              rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
          have hmin2_w3 : fig3ABDEF.minWeight w3 = 200 := by
            rw [minWeight_settleWeight_of_disjoint _ fig3ABDEF_disjoint_BCGH.symm, hABDEF]
          have hstep_le : ∀ (l : List (SimpleCircuit fig3Graph)) (w' : Fin 8 → Fin 8 → ℝ),
              (∀ x y, fig3Graph.Adj x y → 0 ≤ w' x y) →
              (∀ x y, fig3Graph.Adj x y → w' x y ≤ w3 x y) →
              l.Nodup → (∀ d ∈ l, d = fig3ABCD ∨ d = fig3ABDEF) →
              totalNettedAmount w' l ≤ 27800 := by
            intro l
            cases l with
            | nil => intro _ _ _ _ _; simp
            | cons d₁ tl =>
              intro w' hw' hle' hnd_l hmem_l
              rcases List.nodup_cons.1 hnd_l with ⟨hd₁_not, htl_nd⟩
              have hnet_bound : ∀ (d : SimpleCircuit fig3Graph) (w'' : Fin 8 → Fin 8 → ℝ),
                  (∀ x y, fig3Graph.Adj x y → w'' x y ≤ w3 x y) →
                  nettedAmount w'' d ≤ nettedAmount w3 d := by
                intro d w'' hw''
                rw [nettedAmount_eq, nettedAmount_eq]
                exact mul_le_mul_of_nonneg_left (d.minWeight_mono hw'') (Nat.cast_nonneg _)
              have hnet_1 : nettedAmount w3 fig3ABCD = 26800 := by
                rw [nettedAmount_eq, fig3ABCD_length, hmin1_w3]; norm_num
              have hnet_2 : nettedAmount w3 fig3ABDEF = 1000 := by
                rw [nettedAmount_eq, fig3ABDEF_length, hmin2_w3]; norm_num
              rcases hmem_l d₁ List.mem_cons_self with rfl | rfl
              · cases tl with
                | nil =>
                  rw [totalNettedAmount_cons, totalNettedAmount_nil, add_zero]
                  linarith [hnet_bound fig3ABCD w' hle']
                | cons d₂ tl2 =>
                  have hd₂ : d₂ = fig3ABDEF := by
                    rcases hmem_l d₂ (List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl
                    · exact absurd List.mem_cons_self hd₁_not
                    · rfl
                  subst hd₂
                  cases tl2 with
                  | nil =>
                    rw [totalNettedAmount_cons, totalNettedAmount_cons, totalNettedAmount_nil,
                      add_zero]
                    have hle1 := hnet_bound fig3ABCD w' hle'
                    have hle2 := hnet_bound fig3ABDEF (settleWeight w' fig3ABCD)
                      (fun x y hxy ↦ le_trans (settleWeight_le hw' _ x y) (hle' x y hxy))
                    linarith
                  | cons d₃ _ =>
                    rcases List.nodup_cons.1 htl_nd with ⟨hd₂_not, _⟩
                    rcases hmem_l d₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      List.mem_cons_self)) with rfl | rfl
                    · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hd₁_not
                    · exact absurd List.mem_cons_self hd₂_not
              · cases tl with
                | nil =>
                  rw [totalNettedAmount_cons, totalNettedAmount_nil, add_zero]
                  linarith [hnet_bound fig3ABDEF w' hle']
                | cons d₂ tl2 =>
                  have hd₂ : d₂ = fig3ABCD := by
                    rcases hmem_l d₂ (List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl
                    · rfl
                    · exact absurd List.mem_cons_self hd₁_not
                  subst hd₂
                  cases tl2 with
                  | nil =>
                    rw [totalNettedAmount_cons, totalNettedAmount_cons, totalNettedAmount_nil,
                      add_zero]
                    have hle1 := hnet_bound fig3ABDEF w' hle'
                    have hle2 := hnet_bound fig3ABCD (settleWeight w' fig3ABDEF)
                      (fun x y hxy ↦ le_trans (settleWeight_le hw' _ x y) (hle' x y hxy))
                    linarith
                  | cons d₃ _ =>
                    rcases List.nodup_cons.1 htl_nd with ⟨hd₂_not, _⟩
                    rcases hmem_l d₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      List.mem_cons_self)) with rfl | rfl
                    · exact absurd List.mem_cons_self hd₂_not
                    · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hd₁_not
          rw [totalNettedAmount_cons]
          have hnet3 : nettedAmount fig3Weight fig3BCGH = 1200 := by
            rw [nettedAmount_eq, fig3BCGH_length, hBCGH]; norm_num
          have hcs_le := hstep_le cs w3 (settleWeight_nonneg hw fig3BCGH)
            (fun _ _ _ ↦ le_rfl) hcs_nd hcs_two
          linarith
    · rw [← htot_231]
      exact hopt.2 [fig3ABDEF, fig3BCGH, fig3ABCD] (by simp [pool])
  exact ⟨hoptFrom, hoptNet, by linarith⟩

end Figure3Example

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness -/

section NonDegenerateWitness

/-- **Unconditional Non-Degenerate Joint-Hypothesis Witness**: a 6-company, 2-SCC invoice digraph
(SCC 1 = `{0, 1, 2}` containing intersecting circuits `0 → 1 → 2 → 0` and `0 → 1 → 0`, connected by
a cross-SCC bridge `2 → 3` to SCC 2 = `{3, 4, 5}` containing `3 → 4 → 5 → 3`) on which all
hypotheses of `runNettingPipeline_optimal_unrestricted` and `runNettingPipeline_optimal_bounded`
hold simultaneously, Tarjan identifies both nontrivial SCCs, and the 4-phase pipeline achieves
strictly positive globally optimal netting (`≥ 500`). -/
theorem runNettingPipeline_nondegenerate_witness :
    let G : Digraph (Fin 6) :=
      ⟨fun u v ↦
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 0) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 3)⟩
    let w : Fin 6 → Fin 6 → ℝ := fun _ _ ↦ 100
    let vs : List (Fin 6) := List.finRange 6
    (∀ v : Fin 6, v ∈ vs) ∧
      (∀ u v : Fin 6, G.Adj u v → 0 ≤ w u v) ∧
      (tarjan (digraphAdjList G vs) vs).length = 2 ∧
      IsOptimalNettingSeq G w (runNettingPipeline G vs w (Fintype.card (Fin 6))) ∧
      IsActiveSeq w (runNettingPipeline G vs w (Fintype.card (Fin 6))) ∧
      500 ≤ totalNettedAmount w (runNettingPipeline G vs w (Fintype.card (Fin 6))) := by
  intro G w vs
  have hvs : ∀ v : Fin 6, v ∈ vs := List.mem_finRange
  have hw : ∀ u v : Fin 6, G.Adj u v → 0 ≤ w u v := fun _ _ _ ↦ by norm_num [w]
  have hlen_scc : (tarjan (digraphAdjList G vs) vs).length = 2 := by
    have hcond := isSCCCondensation_tarjan_digraph G hvs
    have hno_back : ∀ u v : Fin 6, 3 ≤ u.val → Relation.ReflTransGen G.Adj u v → 3 ≤ v.val := by
      intro u v hu hrt
      induction hrt with
      | refl => exact hu
      | @tail b c _ hbc ih =>
        rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hedge : Edge (digraphAdjList G vs) = G.Adj := by
      funext x y
      exact propext (edge_digraphAdjList_iff G hvs x y)
    have h01 : StronglyConnected (digraphAdjList G vs) (0 : Fin 6) 1 := by
      rw [StronglyConnected, hedge]
      exact ⟨.single (by simp [G]), .single (by simp [G])⟩
    have h12 : StronglyConnected (digraphAdjList G vs) (1 : Fin 6) 2 := by
      rw [StronglyConnected, hedge]
      exact ⟨.single (by simp [G]),
        (Relation.ReflTransGen.single (b := (0 : Fin 6)) (by simp [G])).tail (by simp [G])⟩
    have h34 : StronglyConnected (digraphAdjList G vs) (3 : Fin 6) 4 := by
      rw [StronglyConnected, hedge]
      exact ⟨.single (by simp [G]),
        (Relation.ReflTransGen.single (b := (5 : Fin 6)) (by simp [G])).tail (by simp [G])⟩
    have h45 : StronglyConnected (digraphAdjList G vs) (4 : Fin 6) 5 := by
      rw [StronglyConnected, hedge]
      exact ⟨.single (by simp [G]),
        (Relation.ReflTransGen.single (b := (3 : Fin 6)) (by simp [G])).tail (by simp [G])⟩
    have h03_not : ¬ StronglyConnected (digraphAdjList G vs) (0 : Fin 6) 3 := by
      rw [StronglyConnected, hedge]
      rintro ⟨_, h30⟩
      have := hno_back 3 0 (by decide) h30
      omega
    obtain ⟨c0, hc0, h0_in, _⟩ := (hcond.same_comp_iff (0 : Fin 6) 0).2 ⟨.refl, .refl⟩
    obtain ⟨c3, hc3, h3_in, _⟩ := (hcond.same_comp_iff (3 : Fin 6) 3).2 ⟨.refl, .refl⟩
    have hc03 : c0 ≠ c3 := fun h ↦ h03_not ((hcond.same_comp_iff 0 3).1 ⟨c0, hc0, h0_in, h ▸ h3_in⟩)
    have hall : ∀ c ∈ tarjan (digraphAdjList G vs) vs, c = c0 ∨ c = c3 := by
      intro c hc
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil c (hcond.ne_nil c hc)
      have heq_of_sc : ∀ {y : Fin 6} {cy : List (Fin 6)}, cy ∈ tarjan (digraphAdjList G vs) vs →
          y ∈ cy → StronglyConnected (digraphAdjList G vs) x y → c = cy := by
        intro y cy hcy hy hsc
        obtain ⟨cz, hcz, hxz, hyz⟩ := (hcond.same_comp_iff x y).2 hsc
        have hnd := List.nodup_flatten.1 hcond.nodup_flatten
        have huniq : ∀ {a b : List (Fin 6)} {z : Fin 6},
            a ∈ tarjan (digraphAdjList G vs) vs → b ∈ tarjan (digraphAdjList G vs) vs →
            z ∈ a → z ∈ b → a = b := by
          intro a b z ha hb hza hzb
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
          by_contra hab
          have hij : i ≠ j := fun h ↦ hab (by subst h; rfl)
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact (List.pairwise_iff_getElem.1 hnd.2) i j hi hj hlt hza hzb
          · exact (List.pairwise_iff_getElem.1 hnd.2) j i hj hi hgt hzb hza
        exact (huniq hc hcz hx hxz).trans (huniq hcy hcz hy hyz).symm
      fin_cases x
      · exact Or.inl (heq_of_sc hc0 h0_in ⟨.refl, .refl⟩)
      · exact Or.inl (heq_of_sc hc0 h0_in ⟨h01.2, h01.1⟩)
      · exact Or.inl (heq_of_sc hc0 h0_in ⟨h12.2.trans h01.2, h01.1.trans h12.1⟩)
      · exact Or.inr (heq_of_sc hc3 h3_in ⟨.refl, .refl⟩)
      · exact Or.inr (heq_of_sc hc3 h3_in ⟨h34.2, h34.1⟩)
      · exact Or.inr (heq_of_sc hc3 h3_in ⟨h45.2.trans h34.2, h34.1.trans h45.1⟩)
    have hnd_comps : (tarjan (digraphAdjList G vs) vs).Nodup := by
      have hpw := (List.nodup_flatten.1 hcond.nodup_flatten).2
      rw [List.nodup_iff_injective_getElem]
      intro i j heq
      dsimp at heq
      by_contra hij
      have hne := hcond.ne_nil _ (List.getElem_mem i.isLt)
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
      have hx' : x ∈ (tarjan (digraphAdjList G vs) vs)[j.val] := by rw [← heq]; exact hx
      rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with hlt | hgt
      · exact (List.pairwise_iff_getElem.1 hpw) i.val j.val i.isLt j.isLt hlt hx hx'
      · exact (List.pairwise_iff_getElem.1 hpw) j.val i.val j.isLt i.isLt hgt hx' hx
    have hperm : (tarjan (digraphAdjList G vs) vs).toFinset = {c0, c3} := by
      ext c
      simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hall c, fun h ↦ h.elim (fun h' ↦ h' ▸ hc0) (fun h' ↦ h' ▸ hc3)⟩
    have hcard := congrArg Finset.card hperm
    rw [List.toFinset_card_of_nodup hnd_comps, Finset.card_pair hc03] at hcard
    exact hcard
  have hopt := runNettingPipeline_optimal_unrestricted G hvs hw
  have hact := runNettingPipeline_isActiveSeq G hvs hw (Fintype.card (Fin 6))
  let c1 : SimpleCircuit G :=
    SimpleCircuit.ofCycleList (s := (0 : Fin 6)) (rest := [1, 2]) (by decide) (by simp [G])
  let c2 : SimpleCircuit G :=
    SimpleCircuit.ofCycleList (s := (3 : Fin 6)) (rest := [4, 5]) (by decide) (by simp [G])
  have hc1_edges : c1.edges = [(0, 1), (1, 2), (2, 0)] := by
    rw [SimpleCircuit.edges_eq_zip, SimpleCircuit.vertices_ofCycleList]; rfl
  have hc2_edges : c2.edges = [(3, 4), (4, 5), (5, 3)] := by
    rw [SimpleCircuit.edges_eq_zip, SimpleCircuit.vertices_ofCycleList]; rfl
  have hdisj : Disjoint c1.edgeFinset c2.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have h1 := (c1.mem_edgeFinset_iff e).1 he1
    have h2 := (c2.mem_edgeFinset_iff e).1 he2
    rw [hc1_edges] at h1
    rw [hc2_edges] at h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;> cases h
  have hmin1 : c1.minWeight w = 100 := by
    apply le_antisymm
    · exact c1.minWeight_le w (u := 0) (v := 1) (by simp [hc1_edges])
    · exact c1.le_minWeight w (fun _ _ _ ↦ le_rfl)
  have hmin2 : c2.minWeight w = 100 := by
    apply le_antisymm
    · exact c2.minWeight_le w (u := 3) (v := 4) (by simp [hc2_edges])
    · exact c2.le_minWeight w (fun _ _ _ ↦ le_rfl)
  have htot12 : totalNettedAmount w [c1, c2] = 600 := by
    have hl1 : c1.length = 3 := by rw [SimpleCircuit.length_ofCycleList]; rfl
    have hl2 : c2.length = 3 := by rw [SimpleCircuit.length_ofCycleList]; rfl
    simp only [totalNettedAmount_cons, totalNettedAmount_nil, add_zero, nettedAmount_eq,
      hl1, hl2, hmin1, minWeight_settleWeight_of_disjoint _ hdisj, hmin2]
    norm_num
  have hge : 500 ≤ totalNettedAmount w (runNettingPipeline G vs w (Fintype.card (Fin 6))) := by
    have hle := (isOptimalNettingSeq_iff G w _).1 hopt [c1, c2]
    linarith
  exact ⟨hvs, hw, hlen_scc, hopt, hact, hge⟩

end NonDegenerateWitness

end Papers.arxiv_2012_05564
