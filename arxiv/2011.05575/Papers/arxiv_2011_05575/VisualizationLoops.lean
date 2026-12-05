module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avraham N. Trahtman, "Some new Features and
   Algorithms for the Study of DFA", arXiv:2011.05575, https://arxiv.org/abs/2011.05575.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05575.VisualizationLayout
public import CslibFrontier.Computability.WordRAM.Footprint
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.Ring

/-!
# Linear-Time and Linear-Space Word-RAM Visualization Algorithm (Section 4, Lemma 1)

This module implements the Section 4 digraph visualization algorithm of Trahtman
(arXiv:2011.05575, `main.tex:292-392`) as a deterministic, width-independent, `rand`-free
standard-basis Word-RAM program (`visualizationProgram : Program .standard 28`) built on top of
Kosaraju's linear-time SCC algorithm (`Cslib.Algorithms.WordRAM.DFS.sccIndexCode`), and proves
**Lemma 1** (, `main.tex:385-388`):

- **Linear Word-RAM time:** `≤ 400 * (G.n + G.m + 1)` instructions (`ComputesListInTime`),
- **Linear Word-RAM space:** read/write memory footprints `R.card, W.card ≤ 400 * (G.n + G.m + 1)`
  (via `Cslib.WordRAM.Runs.exists_footprints`), with every address and word value fitting inside
  `visWordBound G = 24 * (G.n + G.m + 1)`,
- **Full generality (`main.tex:389-391`):** accepts arbitrary CSR digraphs `G`, including both
  complete DFAs (`fltsToDFSGraph`) and non-complete DFAs (`PartialDFA.toDFSGraph`).

## Main definitions

- `visWordBound`, `visTimeBound`: linear word-size envelope (`24 * (n + m + 1)`) and linear time
  bound (`400 * (n + m + 1)`).
- `visualizationCode`, `visualizationProgram`: structured and flat Word-RAM implementations of the
  two-level circular SCC + edge-shift visualization algorithm.

## Main results

- `visualizationCode_spec`: end-to-end Word-RAM functional correctness and `400 * (n + m + 1) - 1`
  instruction bound.
- `lemma_1_visualization_linear_complexity`: **Lemma 1** (, `main.tex:385-388`) proving
  both linear Word-RAM time (`ComputesListInTime`) and linear Word-RAM space (bounded read/write
  memory footprints via `Runs.exists_footprints`) for arbitrary complete or partial automaton
  transition graphs.
-/

public section

namespace Papers.arxiv_2011_05575

open Cslib.WordRAM
open Cslib.Algorithms.Lean.DFS
open Cslib.Algorithms.WordRAM.DFS
open Cslib.Algorithms.WordRAM.DFS.Reg

/-! ### Register aliases and linear bounds -/

/-- Arc count register `m`. -/
abbrev rMArcs : Fin 28 := ⟨2, by decide⟩
/-- Base address of the edge-multiplicity output slice. -/
abbrev rOutMultB : Fin 28 := ⟨4, by decide⟩
/-- Base address of the outer-circle SCC index output slice. -/
abbrev rOutOuterB : Fin 28 := ⟨5, by decide⟩
/-- Base address of the SCC size scratch array (reusing `visB`). -/
abbrev rSizeB : Fin 28 := visB
/-- Base address of the counting-sort bucket array (reusing `finB`). -/
abbrev rBucketB : Fin 28 := finB
/-- Base address of the size-sorted SCC rank array (reusing `stkB`). -/
abbrev rRankB : Fin 28 := stkB
/-- Base address of the per-vertex target multiplicity counter array (reusing `curB`). -/
abbrev rSeenB : Fin 28 := curB
/-- Base address of the intra-SCC local index output slice (reusing `revOffB`). -/
abbrev rOutInnerB : Fin 28 := revOffB
/-- Base address of the per-vertex SCC size output slice (reusing `revEdgeB`). -/
abbrev rOutSizeB : Fin 28 := revEdgeB
/-- Base address of the edge-shift output slice (reusing `ordB`). -/
abbrev rOutShiftB : Fin 28 := ordB

/-- Linear word-size envelope covering the CSR input, Kosaraju SCC scratch arrays, counting-sort
buckets, edge-multiplicity counters, and output layout array. -/
@[expose] def visWordBound (G : Graph) : ℕ := 24 * (G.n + G.m + 1)

/-- Linear Word-RAM instruction-count bound for `visualizationProgram` (`main.tex:385-388`). -/
@[expose] def visTimeBound (G : Graph) : ℕ := 400 * (G.n + G.m + 1)

theorem visWordBound_ge_graphWordBound (G : Graph) : G.wordBound ≤ visWordBound G := by
  unfold visWordBound Graph.wordBound
  omega

theorem visWordBound_le_of_nm (G : Graph) {N M : ℕ} (hn : G.n ≤ N) (hm : G.m ≤ M) :
    visWordBound G ≤ 24 * (N + M + 1) := by
  unfold visWordBound
  omega

theorem visTimeBound_sub_one_add_one (G : Graph) : visTimeBound G - 1 + 1 = visTimeBound G := by
  unfold visTimeBound
  omega

theorem visTimeBound_ge_empty (G : Graph) : 25 + (1 + 2) ≤ visTimeBound G - 1 := by
  unfold visTimeBound
  omega

theorem visTimeBound_ge_steps (G : Graph) :
    25 + (7 * (G.n + G.m) + 12 +
      (220 * G.n + 92 * G.m + 42 + (81 * G.n + 27 * G.m + 60)) + 2) ≤ visTimeBound G - 1 := by
  unfold visTimeBound
  omega

/-! ### Structured Word-RAM implementation of Section 4 -/

/-- Initialize constants, read `n` and `m`, and set Kosaraju scratch base registers. -/
@[expose] def visInitSetupCode : Code .standard 28 := ram[
  cZero ← #0; cOne ← #1; cThree ← #3;
  nVerts ← *cOne; addr ← cOne + cOne; rMArcs ← *addr;
  offB ← cThree + nVerts; offB ← offB + cOne; offB ← offB + rMArcs;
  edgeB ← offB + nVerts; edgeB ← edgeB + cOne;
  revOffB ← edgeB + rMArcs;
  revEdgeB ← revOffB + nVerts; revEdgeB ← revEdgeB + cOne;
  curB ← revEdgeB + rMArcs;
  visB ← curB + nVerts; visB ← visB + cOne;
  ordB ← visB + nVerts;
  finB ← ordB;
  stkB ← ordB + nVerts; stkB ← stkB + nVerts;
  compB ← stkB + nVerts; compB ← compB + nVerts; compB ← compB + nVerts ]

/-- Loop body copying one CSR word from `[3, 4 + n + m)` into the Kosaraju scratch copy. -/
@[expose] def copyCSRBody : Code .standard 28 := ram[
  addr ← cThree + iReg; uReg ← *addr;
  addr ← offB + iReg; *addr ← uReg;
  iReg ← iReg + cOne ]

/-- Copy the input CSR array into the scratch region above `visWb G`. -/
@[expose] def copyCSRCode : Code .standard 28 :=
  (ram[ iReg ← cZero; jEndReg ← nVerts + rMArcs; jEndReg ← jEndReg + cOne ]).seq
    (.loop (.lt iReg jEndReg) copyCSRBody)

/-- Set up post-SCC scratch and output slice base registers for layout assembly. -/
@[expose] def visLayoutSetupCode : Code .standard 28 := ram[
  offB ← cThree;
  edgeB ← offB + nVerts; edgeB ← edgeB + cOne;
  rSizeB ← compB + nVerts;
  rBucketB ← rSizeB + nVerts;
  rRankB ← rBucketB + nVerts; rRankB ← rRankB + cOne;
  rSeenB ← rRankB + nVerts;
  outReg ← rSeenB + nVerts;
  rOutOuterB ← outReg + cOne;
  rOutInnerB ← rOutOuterB + nVerts;
  rOutSizeB ← rOutInnerB + nVerts;
  rOutShiftB ← rOutSizeB + nVerts;
  rOutMultB ← rOutShiftB + rMArcs ]

/-- Loop body recording each vertex's intra-SCC slot index and incrementing its SCC size. -/
@[expose] def countLocalBody : Code .standard 28 := ram[
  addr ← compB + iReg; uReg ← *addr;
  addr ← rSizeB + uReg; vReg ← *addr;
  jReg ← rOutInnerB + iReg; *jReg ← vReg;
  vReg ← vReg + cOne; *addr ← vReg;
  iReg ← iReg + cOne ]

/-- Zero SCC size counters and compute `visSCCSize` and `visLocalIdx` in one linear pass. -/
@[expose] def countLocalCode : Code .standard 28 :=
  (zeroBlockCode rSizeB).seq
    ((ram[ iReg ← cZero ]).seq
      (.loop (.lt iReg nVerts) countLocalBody))

/-- Loop body tallying nonempty SCCs into counting-sort size buckets. -/
@[expose] def bucketCountBody : Code .standard 28 :=
  (ram[ addr ← rSizeB + iReg; uReg ← *addr ]).seq
    ((Code.branch (.lt cZero uReg)
        (ram[ addr ← rBucketB + uReg; vReg ← *addr; vReg ← vReg + cOne; *addr ← vReg ])
        (ram[ uReg ← uReg ])).seq
      (ram[ iReg ← iReg + cOne ]))

/-- Zero the size-bucket array and count how many SCCs have each cardinality `s ≤ n`. -/
@[expose] def bucketCountCode : Code .standard 28 :=
  (zeroBlockCode rBucketB).seq
    ((ram[ addr ← rBucketB + nVerts; *addr ← cZero; iReg ← cZero ]).seq
      (.loop (.lt iReg nVerts) bucketCountBody))

/-- Loop body converting a size-bucket entry in place to its exclusive prefix sum. -/
@[expose] def bucketPrefixBody : Code .standard 28 := ram[
  addr ← rBucketB + iReg; uReg ← *addr;
  *addr ← pReg;
  pReg ← pReg + uReg;
  iReg ← iReg + cOne ]

/-- Compute exclusive prefix sums `visSizeStart G s` across buckets `0 ≤ s ≤ n`. -/
@[expose] def bucketPrefixCode : Code .standard 28 :=
  (ram[ pReg ← cZero; iReg ← cZero; jEndReg ← nVerts + cOne ]).seq
    (.loop (.lt iReg jEndReg) bucketPrefixBody)

/-- Loop body assigning each nonempty SCC its size-sorted outer-circle rank. -/
@[expose] def assignRankBody : Code .standard 28 :=
  (ram[ addr ← rSizeB + iReg; uReg ← *addr ]).seq
    ((Code.branch (.lt cZero uReg)
        (ram[ addr ← rBucketB + uReg; vReg ← *addr;
              jReg ← rRankB + iReg; *jReg ← vReg;
              vReg ← vReg + cOne; *addr ← vReg ])
        (ram[ uReg ← uReg ])).seq
      (ram[ iReg ← iReg + cOne ]))

/-- Assign size-sorted outer-circle ranks `visSCCRank G c` to all nonempty SCCs. -/
@[expose] def assignRankCode : Code .standard 28 :=
  (ram[ iReg ← cZero ]).seq
    (.loop (.lt iReg nVerts) assignRankBody)

/-- Loop body writing each vertex's outer-circle SCC index and SCC size to the output slices. -/
@[expose] def fillVertexLayoutBody : Code .standard 28 := ram[
  addr ← compB + iReg; uReg ← *addr;
  addr ← rRankB + uReg; vReg ← *addr;
  jReg ← rOutOuterB + iReg; *jReg ← vReg;
  addr ← rSizeB + uReg; vReg ← *addr;
  jReg ← rOutSizeB + iReg; *jReg ← vReg;
  iReg ← iReg + cOne ]

/-- Fill per-vertex outer-circle rank and SCC size output slices in one linear pass. -/
@[expose] def fillVertexLayoutCode : Code .standard 28 :=
  (ram[ iReg ← cZero ]).seq
    (.loop (.lt iReg nVerts) fillVertexLayoutBody)

/-- Edge pass 1: write each outgoing arc's shift index and increment target multiplicity. -/
@[expose] def edgePass1Body : Code .standard 28 := ram[
  addr ← edgeB + jReg; vReg ← *addr;
  addr ← rSeenB + vReg; uReg ← *addr;
  pReg ← rOutShiftB + jReg; *pReg ← uReg;
  uReg ← uReg + cOne; *addr ← uReg;
  jReg ← jReg + cOne ]

/-- Edge pass 2: write the total parallel-edge multiplicity for each outgoing arc. -/
@[expose] def edgePass2Body : Code .standard 28 := ram[
  addr ← edgeB + jReg; vReg ← *addr;
  addr ← rSeenB + vReg; uReg ← *addr;
  pReg ← rOutMultB + jReg; *pReg ← uReg;
  jReg ← jReg + cOne ]

/-- Edge pass 3: reset touched target multiplicity counters back to `0`. -/
@[expose] def edgePass3Body : Code .standard 28 := ram[
  addr ← edgeB + jReg; vReg ← *addr;
  addr ← rSeenB + vReg; *addr ← cZero;
  jReg ← jReg + cOne ]

/-- Per-vertex three-pass loop computing shift and multiplicity for every outgoing arc. -/
@[expose] def edgeLayoutBody : Code .standard 28 :=
  (ram[ addr ← offB + iReg; finCnt ← *addr;
        addr ← addr + cOne; jEndReg ← *addr;
        jReg ← finCnt ]).seq
    ((Code.loop (.lt jReg jEndReg) edgePass1Body).seq
      ((ram[ jReg ← finCnt ]).seq
        ((Code.loop (.lt jReg jEndReg) edgePass2Body).seq
          ((ram[ jReg ← finCnt ]).seq
            ((Code.loop (.lt jReg jEndReg) edgePass3Body).seq
              (ram[ iReg ← iReg + cOne ]))))))

/-- Zero the multiplicity scratch array and compute all arc shift and multiplicity values. -/
@[expose] def edgeLayoutCode : Code .standard 28 :=
  (zeroBlockCode rSeenB).seq
    ((ram[ iReg ← cZero ]).seq
      (.loop (.lt iReg nVerts) edgeLayoutBody))

/-- Write the output list length `3 * n + 2 * m` at the output header address `outReg`. -/
@[expose] def writeHeaderCode : Code .standard 28 := ram[
  pReg ← nVerts + nVerts; pReg ← pReg + nVerts;
  pReg ← pReg + rMArcs; pReg ← pReg + rMArcs;
  *outReg ← pReg ]

/-! ### Stage-by-stage Word-RAM verification -/

/-- Scratch base address `wb = 4 + G.n + G.m`, placed directly above the CSR input so that
`sccIndexCode_spec` preserves the original input CSR at `[3, 4 + G.n + G.m)`. -/
@[expose] def visWb (G : Graph) : ℕ := 4 + G.n + G.m

theorem offAddr_lt_visWb (G : Graph) {u : ℕ} (hu : u ≤ G.n) : 3 + u < visWb G := by
  unfold visWb; omega

theorem edgeAddr_lt_visWb (G : Graph) {j : ℕ} (hj : j < G.m) : 4 + G.n + j < visWb G := by
  unfold visWb; omega

theorem kTopAddr_visWb_le_visWordBound (G : Graph) :
    kTopAddr (visWb G) G.n G.m + G.m + 4 ≤ visWordBound G := by
  simp only [kTopAddr, visWb, visWordBound]; omega

theorem kCompAddr_visWb_ge (G : Graph) : 4 + G.n + G.m ≤ kCompAddr (visWb G) G.n G.m := by
  simp only [kCompAddr, visWb]; omega

theorem kCompAddr_visWb_top_le_visWordBound (G : Graph) :
    kCompAddr (visWb G) G.n G.m + 9 * G.n + 2 * G.m + 5 ≤ visWordBound G := by
  simp only [kCompAddr, visWb, visWordBound]; omega

theorem not_readsWidth_countLocalCode : ¬ countLocalCode.ReadsWidth := by
  simp only [countLocalCode, Code.ReadsWidth, not_or, not_readsWidth_zeroBlockCode,
    not_false_eq_true, true_and]
  decide +kernel

theorem not_readsWidth_bucketCountCode : ¬ bucketCountCode.ReadsWidth := by
  simp only [bucketCountCode, Code.ReadsWidth, not_or, not_readsWidth_zeroBlockCode,
    not_false_eq_true, true_and]
  decide +kernel

theorem not_readsWidth_edgeLayoutCode : ¬ edgeLayoutCode.ReadsWidth := by
  simp only [edgeLayoutCode, Code.ReadsWidth, not_or, not_readsWidth_zeroBlockCode,
    not_false_eq_true, true_and]
  decide +kernel

theorem isRandFree_countLocalCode : countLocalCode.IsRandFree := by
  simp only [countLocalCode, Code.IsRandFree, isRandFree_zeroBlockCode, true_and]
  decide +kernel

theorem isRandFree_bucketCountCode : bucketCountCode.IsRandFree := by
  simp only [bucketCountCode, Code.IsRandFree, isRandFree_zeroBlockCode, true_and]
  decide +kernel

theorem isRandFree_edgeLayoutCode : edgeLayoutCode.IsRandFree := by
  simp only [edgeLayoutCode, Code.IsRandFree, isRandFree_zeroBlockCode, true_and]
  decide +kernel

/-- Register invariant holding all 17 post-SCC scratch and output base registers. -/
structure VisLayoutRegs (G : Graph) (C : ℕ) (x : Data 28) : Prop where
  /-- Constant `0` register. -/
  hc0 : x.regs cZero = 0
  /-- Constant `1` register. -/
  hc1 : x.regs cOne = 1
  /-- Vertex count `n` register. -/
  hNv : x.regs nVerts = G.n
  /-- Arc count `m` register. -/
  hMa : x.regs rMArcs = G.m
  /-- CSR offsets base register `3`. -/
  hO : x.regs offB = 3
  /-- CSR edges base register `4 + n`. -/
  hE : x.regs edgeB = 4 + G.n
  /-- Kosaraju component array base register `C`. -/
  hC : x.regs compB = C
  /-- SCC size counter base register `C + n`. -/
  hS : x.regs rSizeB = C + G.n
  /-- Size bucket array base register `C + 2n`. -/
  hB : x.regs rBucketB = C + 2 * G.n
  /-- Size-sorted SCC rank base register `C + 3n + 1`. -/
  hR : x.regs rRankB = C + 3 * G.n + 1
  /-- Edge target multiplicity scratch base register `C + 4n + 1`. -/
  hSN : x.regs rSeenB = C + 4 * G.n + 1
  /-- Output header address register `C + 5n + 1`. -/
  hH : x.regs outReg = C + 5 * G.n + 1
  /-- Outer-circle SCC index output slice base register. -/
  hOO : x.regs rOutOuterB = C + 5 * G.n + 2
  /-- Intra-SCC local index output slice base register. -/
  hOI : x.regs rOutInnerB = C + 6 * G.n + 2
  /-- Per-vertex SCC size output slice base register. -/
  hOS : x.regs rOutSizeB = C + 7 * G.n + 2
  /-- Edge-shift output slice base register. -/
  hSH : x.regs rOutShiftB = C + 8 * G.n + 2
  /-- Edge-multiplicity output slice base register. -/
  hMU : x.regs rOutMultB = C + 8 * G.n + 2 + G.m

theorem VisLayoutRegs.of_frame {G : Graph} {C : ℕ} {x y : Data 28}
    (hx : VisLayoutRegs G C x) (hfr : ∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r) :
    VisLayoutRegs G C y where
  hc0 := (hfr cZero (by decide)).trans hx.hc0
  hc1 := (hfr cOne (by decide)).trans hx.hc1
  hNv := (hfr nVerts (by decide)).trans hx.hNv
  hMa := (hfr rMArcs (by decide)).trans hx.hMa
  hO := (hfr offB (by decide)).trans hx.hO
  hE := (hfr edgeB (by decide)).trans hx.hE
  hC := (hfr compB (by decide)).trans hx.hC
  hS := (hfr rSizeB (by decide)).trans hx.hS
  hB := (hfr rBucketB (by decide)).trans hx.hB
  hR := (hfr rRankB (by decide)).trans hx.hR
  hSN := (hfr rSeenB (by decide)).trans hx.hSN
  hH := (hfr outReg (by decide)).trans hx.hH
  hOO := (hfr rOutOuterB (by decide)).trans hx.hOO
  hOI := (hfr rOutInnerB (by decide)).trans hx.hOI
  hOS := (hfr rOutSizeB (by decide)).trans hx.hOS
  hSH := (hfr rOutShiftB (by decide)).trans hx.hSH
  hMU := (hfr rOutMultB (by decide)).trans hx.hMU

theorem visLayoutSetupCode_spec (G : Graph) {w : ℕ} (C : ℕ)
    (hfit : Fits w (C + 9 * G.n + 2 * G.m + 5)) {x : Data 28}
    (hc0 : x.regs cZero = 0) (hc1 : x.regs cOne = 1) (hc3 : x.regs cThree = 3)
    (hNv : x.regs nVerts = G.n) (hMa : x.regs rMArcs = G.m) (hC : x.regs compB = C) :
    ∃ y, ExecWithin w visLayoutSetupCode x y 14 ∧ y.mem = x.mem ∧ VisLayoutRegs G C y := by
  unfold visLayoutSetupCode
  wram_exec [hc0, hc1, hc3, hNv, hMa, hC]
  refine ⟨rfl, ⟨hc0, hc1, hNv, hMa, ?_, ?_, hC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    wram_simp <;> omega

theorem writeHeaderCode_spec (G : Graph) {w : ℕ} (H : ℕ)
    (hfit : Fits w (H + 3 * G.n + 2 * G.m + 1)) {x : Data 28}
    (hNv : x.regs nVerts = G.n) (hMa : x.regs rMArcs = G.m) (hH : x.regs outReg = H) :
    ∃ y, ExecWithin w writeHeaderCode x y 5 ∧
      y.regs outReg = H ∧
      y.mem H = 3 * G.n + 2 * G.m ∧
      (∀ a, a ≠ H → y.mem a = x.mem a) := by
  unfold writeHeaderCode
  wram_exec [hNv, hMa, hH]
  refine ⟨by wram_simp [hH], by simp [Data.write_mem, Data.set_mem]; omega, fun a ha => ?_⟩
  simp only [Data.write_mem, Data.set_mem]
  exact Function.update_of_ne ha _ _

theorem visInitSetupCode_spec (G : Graph) {w : ℕ} (hfit : Fits w (visWordBound G)) :
    ∃ s, ExecWithin w visInitSetupCode (Data.init G.encodeCSR) s 25 ∧
      s.mem = (Data.init G.encodeCSR : Data 28).mem ∧
      s.regs outReg = 0 ∧ s.regs nVerts = G.n ∧ s.regs rMArcs = G.m ∧
      DfsRegs (kOffAddr (visWb G)) (kEdgeAddr (visWb G) G.n) (kVisAddr (visWb G) G.n G.m)
        (kOrdAddr (visWb G) G.n G.m) (kStkAddr (visWb G) G.n G.m) s ∧
      s.regs curB = kCurAddr (visWb G) G.n G.m ∧
      s.regs revOffB = kRevOffAddr (visWb G) G.n G.m ∧
      s.regs revEdgeB = kRevEdgeAddr (visWb G) G.n G.m ∧
      s.regs ordB = kOrdAddr (visWb G) G.n G.m ∧
      s.regs compB = kCompAddr (visWb G) G.n G.m := by
  have hm1 : (Data.init G.encodeCSR : Data 28).mem 1 = G.n := rfl
  have hm2 : (Data.init G.encodeCSR : Data 28).mem 2 = G.m := rfl
  unfold visInitSetupCode
  wram_exec [Data.init_regs, hm1, hm2]
  · refine ⟨rfl, by wram_simp [Data.init_regs], ?_, ?_,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp <;>
      dsimp only [visWb, kOffAddr, kEdgeAddr, kRevOffAddr, kRevEdgeAddr, kCurAddr, kVisAddr,
        kOrdAddr, kStkAddr, kCompAddr] <;> omega
  all_goals exact hfit.of_le (by unfold visWordBound; omega)

private theorem copyCSRLoop_spec (L wb : ℕ) {w : ℕ} (hwb : 3 + L ≤ wb)
    (hfit : Fits w (wb + L + 1)) :
    ∀ (rem k : ℕ) (x : Data 28) (_ : k + rem = L),
      (∀ q < k, x.mem (wb + q) = x.mem (3 + q)) →
      x.regs cOne = 1 → x.regs cThree = 3 → x.regs offB = wb →
      x.regs jEndReg = L → x.regs iReg = k →
      ∃ y, ExecWithin w (.loop (.lt iReg jEndReg) copyCSRBody) x y (7 * rem + 2) ∧
        (∀ q < L, y.mem (wb + q) = x.mem (3 + q)) ∧
        (∀ a < wb, y.mem a = x.mem a) ∧
        (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r)
  | 0, k, x, hk, hcp, _, _, _, hjend, hi => by
    have hk_eq : k = L := by omega
    subst hk_eq
    have hend : ¬ (Cond.lt iReg jEndReg).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨x, ExecWithin.loop_exit hend, hcp, fun _ _ => rfl, fun _ _ => rfl⟩
  | rem + 1, k, x, hk, hcp, hc1, hc3, hoff, hjend, hi => by
    obtain ⟨x₁, hx₁_ex, hx₁_cp, hx₁_low, hx₁_i, hx₁_j, hx₁_fr⟩ :
        ∃ x₁, ExecWithin w copyCSRBody x x₁ 5 ∧
          (∀ q < k + 1, x₁.mem (wb + q) = x.mem (3 + q)) ∧
          (∀ a < wb, x₁.mem a = x.mem a) ∧
          x₁.regs iReg = k + 1 ∧ x₁.regs jEndReg = L ∧
          (∀ r : Fin 28, r.val < 18 → x₁.regs r = x.regs r) := by
      unfold copyCSRBody
      wram_exec [hc1, hc3, hoff, hi]
      · refine ⟨fun q hq => ?_, fun a ha => ?_, by wram_simp, by wram_simp [hjend],
          fun r hr => by wram_simp⟩
        · simp only [Data.set_mem, Data.write_mem]
          by_cases hqk : q = k
          · subst hqk; rw [Function.update_self]
          · rw [Function.update_of_ne (by omega)]; exact hcp q (by omega)
        · simp (disch := omega) only [Data.set_mem, Data.write_mem, Function.update_of_ne]
    obtain ⟨y, hy_ex, hy_cp, hy_low, hy_fr⟩ :=
      copyCSRLoop_spec L wb hwb hfit rem (k + 1) x₁ (by omega)
        (fun q hq => (hx₁_cp q hq).trans (hx₁_low (3 + q) (by omega)).symm)
        (by wram_simp [hx₁_fr, hc1]) (by wram_simp [hx₁_fr, hc3]) (by wram_simp [hx₁_fr, hoff])
        hx₁_j hx₁_i
    have hlt : (Cond.lt iReg jEndReg).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨y, (hx₁_ex.loop_iter hlt hy_ex).mono (by omega),
      fun q hq => (hy_cp q hq).trans (hx₁_low (3 + q) (by omega)),
      fun a ha => (hy_low a ha).trans (hx₁_low a ha),
      fun r hr => (hy_fr r hr).trans (hx₁_fr r hr)⟩

/-- Copy the CSR input `[3, 4 + G.n + G.m)` to `[visWb G, visWb G + G.n + 1 + G.m)` in
`7 * (G.n + G.m) + 12` instructions while preserving memory below `visWb G`. -/
theorem copyCSRCode_spec (G : Graph) {w : ℕ} (hfit : Fits w (visWordBound G)) {x : Data 28}
    (hc0 : x.regs cZero = 0) (hc1 : x.regs cOne = 1) (hc3 : x.regs cThree = 3)
    (hNv : x.regs nVerts = G.n) (hMa : x.regs rMArcs = G.m) (hoff : x.regs offB = visWb G)
    (hcsr : CSRAt G.adj (kOffAddr 3) (kEdgeAddr 3 G.n) x.mem) :
    ∃ y, ExecWithin w copyCSRCode x y (7 * (G.n + G.m) + 12) ∧
      CSRAt G.adj (kOffAddr (visWb G)) (kEdgeAddr (visWb G) G.n) y.mem ∧
      (∀ a < visWb G, y.mem a = x.mem a) ∧
      (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r) := by
  let x₀ := (x.set iReg 0).set jEndReg (G.n + G.m + 1)
  have hx₀_ex : ExecWithin (B := .standard) w
      (ram[ iReg ← cZero; jEndReg ← nVerts + rMArcs; jEndReg ← jEndReg + cOne ]) x x₀ 3 := by
    have htriv : x₀ = ((x.set iReg 0).set jEndReg (G.n + G.m)).set jEndReg (G.n + G.m + 1) := by
      simp only [x₀, Data.set, Function.update_idem]
    rw [htriv]
    wram_exec [hc0, hc1, hNv, hMa]
    all_goals exact hfit.of_le (by unfold visWordBound; omega)
  obtain ⟨y, hy_ex, hy_cp, hy_low, hy_fr⟩ :=
    copyCSRLoop_spec (G.n + G.m + 1) (visWb G) (by unfold visWb; omega)
      (hfit.of_le (by unfold visWb visWordBound; omega)) (G.n + G.m + 1) 0 x₀ (by omega)
      (fun _ hq => by omega) (by wram_simp [x₀, hc1]) (by wram_simp [x₀, hc3])
      (by wram_simp [x₀, hoff]) (by wram_simp [x₀]) (by wram_simp [x₀])
  refine ⟨y, (hx₀_ex.seq hy_ex).mono (by omega), ⟨fun u hu => ?_, fun u k hk => ?_⟩,
    fun a ha => hy_low a ha, fun r hr => (hy_fr r hr).trans (by wram_simp [x₀])⟩
  · have hq : u < G.n + G.m + 1 := by omega
    have h1 := hy_cp u hq
    simpa [kOffAddr] using h1.trans (hcsr.1 u hu)
  · have hk_lt : csrOffset G.adj u.val + k < G.m := by
      have h1 := csrOffset_succ G.adj u.isLt
      simp only [Fin.eta] at h1
      have h2 := csrOffset_mono G.adj (by omega : u.val + 1 ≤ G.n)
      unfold Graph.m; omega
    have hq : G.n + 1 + (csrOffset G.adj u.val + k) < G.n + G.m + 1 := by omega
    have h1 := hy_cp (G.n + 1 + (csrOffset G.adj u.val + k)) hq
    have hadr1 : kEdgeAddr (visWb G) G.n + csrOffset G.adj u.val + k =
        visWb G + (G.n + 1 + (csrOffset G.adj u.val + k)) := by
      simp only [kEdgeAddr]; omega
    have hadr2 : kEdgeAddr 3 G.n + csrOffset G.adj u.val + k =
        3 + (G.n + 1 + (csrOffset G.adj u.val + k)) := by
      simp only [kEdgeAddr]; omega
    rw [hadr1, h1, ← hadr2]
    exact hcsr.2 u k hk

/-- Helper: length of filtering `(List.finRange N).take (k + 1)` vs `.take k`. -/
private theorem length_filter_finRange_take_succ {N : ℕ} (f : Fin N → ℕ) (c : ℕ)
    {k : ℕ} (hk : k < N) :
    (((List.finRange N).take (k + 1)).filter fun v => decide (f v = c)).length =
      (((List.finRange N).take k).filter fun v => decide (f v = c)).length +
        if f ⟨k, hk⟩ = c then 1 else 0 := by
  have hk_len : k < (List.finRange N).length := by simpa using hk
  rw [List.take_add_one, List.getElem?_eq_getElem hk_len, Option.toList_some,
    List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  simp only [List.getElem_finRange, Fin.cast_mk]
  by_cases h : f ⟨k, hk⟩ = c <;> simp [h]

private theorem length_filter_range_succ (p : ℕ → Bool) (k : ℕ) :
    ((List.range (k + 1)).filter p).length =
      ((List.range k).filter p).length + if p k then 1 else 0 := by
  rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  cases p k <;> simp

/-! #### Loop 1: SCC sizes and intra-SCC local indices -/

theorem countLocalLoop_spec (G : Graph) {w : ℕ} (C S I : ℕ)
    (hCS : C + G.n ≤ S) (hSI : S + G.n ≤ I) (hfit : Fits w (I + G.n + 1)) :
    ∀ (rem k : ℕ) (x : Data 28) (_ : k + rem = G.n),
      (∀ u : Fin G.n, x.mem (C + u.val) = visCompIdx G u) →
      (∀ c < G.n, x.mem (S + c) =
        (((List.finRange G.n).take k).filter fun v => decide (visCompIdx G v = c)).length) →
      (∀ u : Fin G.n, u.val < k → x.mem (I + u.val) = visLocalIdx G u) →
      x.regs cOne = 1 → x.regs nVerts = G.n → x.regs compB = C →
      x.regs rSizeB = S → x.regs rOutInnerB = I → x.regs iReg = k →
      ∃ y, ExecWithin w (.loop (.lt iReg nVerts) countLocalBody) x y (11 * rem + 2) ∧
        (∀ c < G.n, y.mem (S + c) = visSCCSize G c) ∧
        (∀ u : Fin G.n, y.mem (I + u.val) = visLocalIdx G u) ∧
        (∀ a, ¬ ((S ≤ a ∧ a < S + G.n) ∨ (I ≤ a ∧ a < I + G.n)) → y.mem a = x.mem a) ∧
        (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r)
  | 0, k, x, hk, _, hsz, hloc, _, hNv, _, _, _, hi => by
    have hk_eq : k = G.n := by omega
    subst hk_eq
    have hend : ¬ (Cond.lt iReg nVerts).Holds x := by rw [Cond.holds_lt]; omega
    refine ⟨x, ExecWithin.loop_exit hend, fun c hc => ?_, fun u => hloc u u.isLt,
      fun _ _ => rfl, fun _ _ => rfl⟩
    rw [visSCCSize_eq_filter_length]
    simpa [List.take_of_length_le (by simp : (List.finRange G.n).length ≤ G.n)] using hsz c hc
  | rem + 1, k, x, hk, hcomp, hsz, hloc, hc1, hNv, hC, hS, hI, hi => by
    have hk_lt : k < G.n := by omega
    let u₀ : Fin G.n := ⟨k, hk_lt⟩
    let c₀ := visCompIdx G u₀
    have hc₀_lt : c₀ < G.n := visCompIdx_lt_n G u₀
    have hm_c : x.mem (C + k) = c₀ := hcomp u₀
    have hm_s : x.mem (S + c₀) = visLocalIdx G u₀ := hsz c₀ hc₀_lt
    have hloc_le : visLocalIdx G u₀ + 1 ≤ G.n := by
      have h1 := visLocalIdx_lt_visCompSize G u₀
      have h2 := visCompSize_le_n G u₀
      omega
    obtain ⟨x₁, hx₁_ex, hx₁_comp, hx₁_sz, hx₁_loc, hx₁_out, hx₁_i, hx₁_fr⟩ :
        ∃ x₁, ExecWithin w countLocalBody x x₁ 9 ∧
          (∀ u : Fin G.n, x₁.mem (C + u.val) = visCompIdx G u) ∧
          (∀ c < G.n, x₁.mem (S + c) =
            (((List.finRange G.n).take (k + 1)).filter
              fun v => decide (visCompIdx G v = c)).length) ∧
          (∀ u : Fin G.n, u.val < k + 1 → x₁.mem (I + u.val) = visLocalIdx G u) ∧
          (∀ a, ¬ ((S ≤ a ∧ a < S + G.n) ∨ (I ≤ a ∧ a < I + G.n)) → x₁.mem a = x.mem a) ∧
          x₁.regs iReg = k + 1 ∧
          (∀ r : Fin 28, r.val < 18 → x₁.regs r = x.regs r) := by
      unfold countLocalBody
      wram_exec [hc1, hNv, hC, hS, hI, hi, hm_c, hm_s]
      · refine ⟨fun u => ?_, fun c hc => ?_, fun u hu => ?_, fun a ha => ?_,
          by wram_simp, fun r hr => ?_⟩
        · simp (disch := have := u.isLt; omega) only [Data.set_mem, Data.write_mem,
            Function.update_of_ne, hcomp u]
        · rw [length_filter_finRange_take_succ (visCompIdx G) c hk_lt]
          simp only [Data.set_mem, Data.write_mem]
          by_cases hcc : c₀ = c
          · subst hcc
            rw [Function.update_self, visLocalIdx_eq_take_filter_length]
            simp [u₀, c₀]
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hsz c hc]
            simp [u₀, c₀, hcc]
        · simp only [Data.set_mem, Data.write_mem]
          rw [Function.update_of_ne (by have := u.isLt; omega)]
          by_cases huk : u.val = k
          · have hu_eq : u = u₀ := Fin.ext huk
            subst hu_eq; simp [u₀]
          · rw [Function.update_of_ne (by omega)]
            exact hloc u (by omega)
        · simp (disch := omega) only [Data.set_mem, Data.write_mem, Function.update_of_ne]
        · wram_simp
    obtain ⟨y, hy_ex, hy_sz, hy_loc, hy_out, hy_fr⟩ :=
      countLocalLoop_spec G C S I hCS hSI hfit rem (k + 1) x₁ (by omega) hx₁_comp hx₁_sz hx₁_loc
        (by wram_simp [hx₁_fr, hc1]) (by wram_simp [hx₁_fr, hNv]) (by wram_simp [hx₁_fr, hC])
        (by wram_simp [hx₁_fr, hS]) (by wram_simp [hx₁_fr, hI]) hx₁_i
    have hlt : (Cond.lt iReg nVerts).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨y, (hx₁_ex.loop_iter hlt hy_ex).mono (by omega), hy_sz, hy_loc,
      fun a ha => (hy_out a ha).trans (hx₁_out a ha),
      fun r hr => (hy_fr r hr).trans (hx₁_fr r hr)⟩

/-! #### Loop 2: Counting-sort size buckets -/

theorem bucketCountLoop_spec (G : Graph) {w : ℕ} (S B : ℕ)
    (hSB : S + G.n ≤ B) (hfit : Fits w (B + G.n + 2)) :
    ∀ (rem k : ℕ) (x : Data 28) (_ : k + rem = G.n),
      (∀ c < G.n, x.mem (S + c) = visSCCSize G c) →
      (∀ s ≤ G.n, x.mem (B + s) =
        ((List.range k).filter fun c => decide (0 < visSCCSize G c ∧ visSCCSize G c = s)).length) →
      x.regs cZero = 0 → x.regs cOne = 1 → x.regs nVerts = G.n →
      x.regs rSizeB = S → x.regs rBucketB = B → x.regs iReg = k →
      ∃ y, ExecWithin w (.loop (.lt iReg nVerts) bucketCountBody) x y (10 * rem + 2) ∧
        (∀ s ≤ G.n, y.mem (B + s) = visSizeBucket G s) ∧
        (∀ a, ¬ (B ≤ a ∧ a < B + G.n + 1) → y.mem a = x.mem a) ∧
        (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r)
  | 0, k, x, hk, _, hbk, _, _, hNv, _, _, hi => by
    have hk_eq : k = G.n := by omega
    subst hk_eq
    have hend : ¬ (Cond.lt iReg nVerts).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨x, ExecWithin.loop_exit hend, hbk, fun _ _ => rfl, fun _ _ => rfl⟩
  | rem + 1, k, x, hk, hsz, hbk, hc0, hc1, hNv, hS, hB, hi => by
    have hk_lt : k < G.n := by omega
    let sk := visSCCSize G k
    have hsk_le : sk ≤ G.n := visSCCSize_le_n G k
    have hm_s : x.mem (S + k) = sk := hsz k hk_lt
    have hm_b : x.mem (B + sk) =
        ((List.range k).filter fun c => decide (0 < visSCCSize G c ∧ visSCCSize G c = sk)).length :=
      hbk sk hsk_le
    have hbk_le : ((List.range k).filter fun c =>
        decide (0 < visSCCSize G c ∧ visSCCSize G c = sk)).length + 1 ≤ G.n := by
      have h1 := List.length_filter_le
        (fun c => decide (0 < visSCCSize G c ∧ visSCCSize G c = sk)) (List.range k)
      rw [List.length_range] at h1
      omega
    obtain ⟨x₁, hx₁_ex, hx₁_sz, hx₁_bk, hx₁_out, hx₁_i, hx₁_fr⟩ :
        ∃ x₁, ExecWithin w bucketCountBody x x₁ 8 ∧
          (∀ c < G.n, x₁.mem (S + c) = visSCCSize G c) ∧
          (∀ s ≤ G.n, x₁.mem (B + s) =
            ((List.range (k + 1)).filter fun c =>
              decide (0 < visSCCSize G c ∧ visSCCSize G c = s)).length) ∧
          (∀ a, ¬ (B ≤ a ∧ a < B + G.n + 1) → x₁.mem a = x.mem a) ∧
          x₁.regs iReg = k + 1 ∧
          (∀ r : Fin 28, r.val < 18 → x₁.regs r = x.regs r) := by
      unfold bucketCountBody
      wram_exec [hc0, hc1, hNv, hS, hB, hi, hm_s, hm_b]
      · refine ⟨fun c hc => ?_, fun s hs => ?_, fun a ha => ?_, by wram_simp, fun r hr => ?_⟩
        · simp (disch := omega) only [Data.set_mem, Data.write_mem, Function.update_of_ne, hsz c hc]
        · rw [length_filter_range_succ]
          simp only [Data.set_mem, Data.write_mem]
          by_cases hss : s = sk
          · subst hss
            rw [Function.update_self]
            have hpos : 0 < visSCCSize G k := by omega
            simp [sk, hpos]
          · rw [Function.update_of_ne (by omega), hbk s hs]
            have hne : visSCCSize G k ≠ s := Ne.symm hss
            simp [hne]
        · simp (disch := omega) only [Data.set_mem, Data.write_mem, Function.update_of_ne]
        · wram_simp
      · refine ⟨fun c hc => ?_, fun s hs => ?_, fun a ha => ?_, by wram_simp, fun r hr => ?_⟩
        · simp [hsz c hc]
        · rw [length_filter_range_succ]
          have hnot : ¬ (0 < visSCCSize G k) := by omega
          simp [hbk s hs, hnot]
        · rfl
        · wram_simp
    obtain ⟨y, hy_ex, hy_bk, hy_out, hy_fr⟩ :=
      bucketCountLoop_spec G S B hSB hfit rem (k + 1) x₁ (by omega) hx₁_sz hx₁_bk
        (by wram_simp [hx₁_fr, hc0]) (by wram_simp [hx₁_fr, hc1]) (by wram_simp [hx₁_fr, hNv])
        (by wram_simp [hx₁_fr, hS]) (by wram_simp [hx₁_fr, hB]) hx₁_i
    have hlt : (Cond.lt iReg nVerts).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨y, (hx₁_ex.loop_iter hlt hy_ex).mono (by omega), hy_bk,
      fun a ha => (hy_out a ha).trans (hx₁_out a ha),
      fun r hr => (hy_fr r hr).trans (hx₁_fr r hr)⟩

/-! #### Loop 3: Prefix sum over size buckets -/

theorem bucketPrefixLoop_spec (G : Graph) {w : ℕ} (B : ℕ) (hfit : Fits w (B + G.n + 2)) :
    ∀ (rem k : ℕ) (x : Data 28) (_ : k + rem = G.n + 1),
      (∀ s ≤ G.n, x.mem (B + s) = if s < k then visSizeStart G s else visSizeBucket G s) →
      x.regs cOne = 1 → x.regs rBucketB = B → x.regs jEndReg = G.n + 1 →
      x.regs pReg = visSizeStart G k → x.regs iReg = k →
      ∃ y, ExecWithin w (.loop (.lt iReg jEndReg) bucketPrefixBody) x y (7 * rem + 2) ∧
        (∀ s ≤ G.n, y.mem (B + s) = visSizeStart G s) ∧
        (∀ a, ¬ (B ≤ a ∧ a < B + G.n + 1) → y.mem a = x.mem a) ∧
        (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r)
  | 0, k, x, hk, hbk, _, _, hjend, _, hi => by
    have hk_eq : k = G.n + 1 := by omega
    subst hk_eq
    have hend : ¬ (Cond.lt iReg jEndReg).Holds x := by rw [Cond.holds_lt]; omega
    refine ⟨x, ExecWithin.loop_exit hend, fun s hs => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    simpa [show s < G.n + 1 by omega] using hbk s hs
  | rem + 1, k, x, hk, hbk, hc1, hB, hjend, hp, hi => by
    have hk_le : k ≤ G.n := by omega
    have hm_k : x.mem (B + k) = visSizeBucket G k := by
      simpa using hbk k hk_le
    have hsum_le : visSizeStart G k + visSizeBucket G k ≤ G.n := by
      rw [← visSizeStart_succ]
      exact (visSizeStart_mono G (by omega : k + 1 ≤ G.n + 1)).trans
        (visSizeStart_n_succ G ▸ visNumSCCs_le_n G)
    obtain ⟨x₁, hx₁_ex, hx₁_bk, hx₁_out, hx₁_p, hx₁_i, hx₁_j, hx₁_fr⟩ :
        ∃ x₁, ExecWithin w bucketPrefixBody x x₁ 5 ∧
          (∀ s ≤ G.n, x₁.mem (B + s) = if s < k + 1 then visSizeStart G s else visSizeBucket G s) ∧
          (∀ a, ¬ (B ≤ a ∧ a < B + G.n + 1) → x₁.mem a = x.mem a) ∧
          x₁.regs pReg = visSizeStart G (k + 1) ∧
          x₁.regs iReg = k + 1 ∧
          x₁.regs jEndReg = G.n + 1 ∧
          (∀ r : Fin 28, r.val < 18 → x₁.regs r = x.regs r) := by
      unfold bucketPrefixBody
      wram_exec [hc1, hB, hp, hi, hm_k]
      · refine ⟨fun s hs => ?_, fun a ha => ?_, by wram_simp [visSizeStart_succ], by wram_simp,
          by wram_simp [hjend], fun r hr => ?_⟩
        · simp only [Data.set_mem, Data.write_mem]
          by_cases hsk : s = k
          · subst hsk; simp
          · rw [Function.update_of_ne (by omega), hbk s hs]
            split_ifs <;> first | rfl | omega
        · simp (disch := omega) only [Data.set_mem, Data.write_mem, Function.update_of_ne]
        · wram_simp
    obtain ⟨y, hy_ex, hy_bk, hy_out, hy_fr⟩ :=
      bucketPrefixLoop_spec G B hfit rem (k + 1) x₁ (by omega) hx₁_bk
        (by wram_simp [hx₁_fr, hc1]) (by wram_simp [hx₁_fr, hB]) hx₁_j hx₁_p hx₁_i
    have hlt : (Cond.lt iReg jEndReg).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨y, (hx₁_ex.loop_iter hlt hy_ex).mono (by omega), hy_bk,
      fun a ha => (hy_out a ha).trans (hx₁_out a ha),
      fun r hr => (hy_fr r hr).trans (hx₁_fr r hr)⟩

/-! #### Loop 4: Assign size-sorted SCC ranks -/

theorem assignRankLoop_spec (G : Graph) {w : ℕ} (S B R : ℕ)
    (hSB : S + G.n ≤ B) (hBR : B + G.n + 1 ≤ R) (hfit : Fits w (R + G.n + 1)) :
    ∀ (rem k : ℕ) (x : Data 28) (_ : k + rem = G.n),
      (∀ c < G.n, x.mem (S + c) = visSCCSize G c) →
      (∀ s ≤ G.n, x.mem (B + s) = visSizeStart G s +
        ((List.range k).filter fun c => decide (0 < visSCCSize G c ∧ visSCCSize G c = s)).length) →
      (∀ c < k, 0 < visSCCSize G c → x.mem (R + c) = visSCCRank G c) →
      x.regs cZero = 0 → x.regs cOne = 1 → x.regs nVerts = G.n →
      x.regs rSizeB = S → x.regs rBucketB = B → x.regs rRankB = R → x.regs iReg = k →
      ∃ y, ExecWithin w (.loop (.lt iReg nVerts) assignRankBody) x y (12 * rem + 2) ∧
        (∀ c < G.n, 0 < visSCCSize G c → y.mem (R + c) = visSCCRank G c) ∧
        (∀ a, ¬ ((B ≤ a ∧ a < B + G.n + 1) ∨ (R ≤ a ∧ a < R + G.n)) → y.mem a = x.mem a) ∧
        (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r)
  | 0, k, x, hk, _, _, hrk, _, _, hNv, _, _, _, hi => by
    have hk_eq : k = G.n := by omega
    subst hk_eq
    have hend : ¬ (Cond.lt iReg nVerts).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨x, ExecWithin.loop_exit hend, hrk, fun _ _ => rfl, fun _ _ => rfl⟩
  | rem + 1, k, x, hk, hsz, hbk, hrk, hc0, hc1, hNv, hS, hB, hR, hi => by
    have hk_lt : k < G.n := by omega
    let sk := visSCCSize G k
    have hsk_le : sk ≤ G.n := visSCCSize_le_n G k
    have hm_s : x.mem (S + k) = sk := hsz k hk_lt
    have hm_b : x.mem (B + sk) = visSizeStart G sk +
        ((List.range k).filter fun c => decide (0 < visSCCSize G c ∧ visSCCSize G c = sk)).length :=
      hbk sk hsk_le
    obtain ⟨x₁, hx₁_ex, hx₁_sz, hx₁_bk, hx₁_rk, hx₁_out, hx₁_i, hx₁_fr⟩ :
        ∃ x₁, ExecWithin w assignRankBody x x₁ 10 ∧
          (∀ c < G.n, x₁.mem (S + c) = visSCCSize G c) ∧
          (∀ s ≤ G.n, x₁.mem (B + s) = visSizeStart G s +
            ((List.range (k + 1)).filter fun c =>
              decide (0 < visSCCSize G c ∧ visSCCSize G c = s)).length) ∧
          (∀ c < k + 1, 0 < visSCCSize G c → x₁.mem (R + c) = visSCCRank G c) ∧
          (∀ a, ¬ ((B ≤ a ∧ a < B + G.n + 1) ∨ (R ≤ a ∧ a < R + G.n)) → x₁.mem a = x.mem a) ∧
          x₁.regs iReg = k + 1 ∧
          (∀ r : Fin 28, r.val < 18 → x₁.regs r = x.regs r) := by
      unfold assignRankBody
      wram_exec [hc0, hc1, hNv, hS, hB, hR, hi, hm_s, hm_b]
      · have hpos_k : 0 < visSCCSize G k := by omega
        have hk_num : k < visNumSCCs G := (visSCCSize_pos_iff G k).mp hpos_k
        have hrk_val : visSCCRank G k = visSizeStart G sk +
            ((List.range k).filter fun c =>
              decide (0 < visSCCSize G c ∧ visSCCSize G c = sk)).length := by
          exact visSCCRank_of_pos G hpos_k
        refine ⟨fun c hc => ?_, fun s hs => ?_, fun c hc hpos => ?_, fun a ha => ?_,
          by wram_simp, fun r hr => ?_⟩
        · simp (disch := omega) only [Data.set_mem, Data.write_mem, Function.update_of_ne, hsz c hc]
        · rw [length_filter_range_succ]
          simp only [Data.set_mem, Data.write_mem]
          by_cases hss : s = sk
          · subst hss
            rw [Function.update_self]
            simp [sk, hpos_k]; omega
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hbk s hs]
            have hne : visSCCSize G k ≠ s := Ne.symm hss
            simp [hne]
        · simp only [Data.set_mem, Data.write_mem]
          rw [Function.update_of_ne (by omega)]
          by_cases hck : c = k
          · subst hck; rw [Function.update_self]; exact hrk_val.symm
          · rw [Function.update_of_ne (by omega)]
            exact hrk c (by omega) hpos
        · simp (disch := omega) only [Data.set_mem, Data.write_mem, Function.update_of_ne]
        · wram_simp
      · refine ⟨fun c hc => ?_, fun s hs => ?_, fun c hc hpos => ?_, fun a ha => ?_,
          by wram_simp, fun r hr => ?_⟩
        · simp [hsz c hc]
        · rw [length_filter_range_succ]
          have hnot : ¬ (0 < visSCCSize G k) := by omega
          simp [hbk s hs, hnot]
        · have hne : c ≠ k := fun h => by subst h; omega
          exact hrk c (by omega) hpos
        · rfl
        · wram_simp
      · have hpos_k : 0 < visSCCSize G k := by omega
        have hk_num : k < visNumSCCs G := (visSCCSize_pos_iff G k).mp hpos_k
        have hrk_lt : visSCCRank G k < G.n :=
          lt_of_lt_of_le (visSCCRank_lt_numSCCs G hk_num) (visNumSCCs_le_n G)
        have hrk_val : visSCCRank G k = visSizeStart G sk +
            ((List.range k).filter fun c =>
              decide (0 < visSCCSize G c ∧ visSCCSize G c = sk)).length := by
          exact visSCCRank_of_pos G hpos_k
        exact hfit.of_le (by omega)
    obtain ⟨y, hy_ex, hy_rk, hy_out, hy_fr⟩ :=
      assignRankLoop_spec G S B R hSB hBR hfit rem (k + 1) x₁ (by omega) hx₁_sz hx₁_bk hx₁_rk
        (by wram_simp [hx₁_fr, hc0]) (by wram_simp [hx₁_fr, hc1]) (by wram_simp [hx₁_fr, hNv])
        (by wram_simp [hx₁_fr, hS]) (by wram_simp [hx₁_fr, hB]) (by wram_simp [hx₁_fr, hR]) hx₁_i
    have hlt : (Cond.lt iReg nVerts).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨y, (hx₁_ex.loop_iter hlt hy_ex).mono (by omega), hy_rk,
      fun a ha => (hy_out a ha).trans (hx₁_out a ha),
      fun r hr => (hy_fr r hr).trans (hx₁_fr r hr)⟩

/-! #### Loop 5: Fill per-vertex outer-circle rank and SCC size -/

theorem fillVertexLayoutLoop_spec (G : Graph) {w : ℕ} (C S R OO OS : ℕ)
    (hCS : C + G.n ≤ S) (hSR : S + G.n ≤ R) (hROO : R + G.n ≤ OO) (hOOOS : OO + G.n ≤ OS)
    (hfit : Fits w (OS + G.n + 1)) :
    ∀ (rem k : ℕ) (x : Data 28) (_ : k + rem = G.n),
      (∀ u : Fin G.n, x.mem (C + u.val) = visCompIdx G u) →
      (∀ c < G.n, x.mem (S + c) = visSCCSize G c) →
      (∀ c < G.n, 0 < visSCCSize G c → x.mem (R + c) = visSCCRank G c) →
      (∀ u : Fin G.n, u.val < k → x.mem (OO + u.val) = visOuterIdx G u) →
      (∀ u : Fin G.n, u.val < k → x.mem (OS + u.val) = visCompSize G u) →
      x.regs cOne = 1 → x.regs nVerts = G.n → x.regs compB = C →
      x.regs rSizeB = S → x.regs rRankB = R →
      x.regs rOutOuterB = OO → x.regs rOutSizeB = OS → x.regs iReg = k →
      ∃ y, ExecWithin w (.loop (.lt iReg nVerts) fillVertexLayoutBody) x y (13 * rem + 2) ∧
        (∀ u : Fin G.n, y.mem (OO + u.val) = visOuterIdx G u) ∧
        (∀ u : Fin G.n, y.mem (OS + u.val) = visCompSize G u) ∧
        (∀ a, ¬ ((OO ≤ a ∧ a < OO + G.n) ∨ (OS ≤ a ∧ a < OS + G.n)) → y.mem a = x.mem a) ∧
        (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r)
  | 0, k, x, hk, _, _, _, hoo, hos, _, hNv, _, _, _, _, _, hi => by
    have hk_eq : k = G.n := by omega
    subst hk_eq
    have hend : ¬ (Cond.lt iReg nVerts).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨x, ExecWithin.loop_exit hend, fun u => hoo u u.isLt, fun u => hos u u.isLt,
      fun _ _ => rfl, fun _ _ => rfl⟩
  | rem + 1, k, x, hk, hcomp, hsz, hrk, hoo, hos, hc1, hNv, hC, hS, hR, hOO, hOS, hi => by
    have hk_lt : k < G.n := by omega
    let u₀ : Fin G.n := ⟨k, hk_lt⟩
    let c₀ := visCompIdx G u₀
    have hc₀_lt : c₀ < G.n := visCompIdx_lt_n G u₀
    have hc₀_pos : 0 < visSCCSize G c₀ := visCompSize_pos G u₀
    have hm_c : x.mem (C + k) = c₀ := hcomp u₀
    have hm_r : x.mem (R + c₀) = visOuterIdx G u₀ := hrk c₀ hc₀_lt hc₀_pos
    have hm_s : x.mem (S + c₀) = visCompSize G u₀ := hsz c₀ hc₀_lt
    obtain ⟨x₁, hx₁_ex, hx₁_oo, hx₁_os, hx₁_out, hx₁_i, hx₁_fr⟩ :
        ∃ x₁, ExecWithin w fillVertexLayoutBody x x₁ 11 ∧
          (∀ u : Fin G.n, u.val < k + 1 → x₁.mem (OO + u.val) = visOuterIdx G u) ∧
          (∀ u : Fin G.n, u.val < k + 1 → x₁.mem (OS + u.val) = visCompSize G u) ∧
          (∀ a, ¬ ((OO ≤ a ∧ a < OO + G.n) ∨ (OS ≤ a ∧ a < OS + G.n)) → x₁.mem a = x.mem a) ∧
          x₁.regs iReg = k + 1 ∧
          (∀ r : Fin 28, r.val < 18 → x₁.regs r = x.regs r) := by
      unfold fillVertexLayoutBody
      wram_exec [hc1, hNv, hC, hS, hR, hOO, hOS, hi, hm_c, hm_r, hm_s]
      · refine ⟨fun u hu => ?_, fun u hu => ?_, fun a ha => ?_, by wram_simp, fun r hr => ?_⟩
        · simp only [Data.set_mem, Data.write_mem]
          rw [Function.update_of_ne (by have := u.isLt; omega)]
          by_cases huk : u.val = k
          · have hu_eq : u = u₀ := Fin.ext huk
            subst hu_eq; simp [u₀]
          · rw [Function.update_of_ne (by omega)]
            exact hoo u (by omega)
        · simp only [Data.set_mem, Data.write_mem]
          by_cases huk : u.val = k
          · have hu_eq : u = u₀ := Fin.ext huk
            subst hu_eq; simp [u₀]
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by have := u.isLt; omega)]
            exact hos u (by omega)
        · simp (disch := omega) only [Data.set_mem, Data.write_mem, Function.update_of_ne]
        · wram_simp
    have hx₁_comp : ∀ u : Fin G.n, x₁.mem (C + u.val) = visCompIdx G u := fun u =>
      (hx₁_out _ (by have := u.isLt; omega)).trans (hcomp u)
    have hx₁_sz : ∀ c < G.n, x₁.mem (S + c) = visSCCSize G c := fun c hc =>
      (hx₁_out _ (by omega)).trans (hsz c hc)
    have hx₁_rk : ∀ c < G.n, 0 < visSCCSize G c → x₁.mem (R + c) = visSCCRank G c :=
      fun c hc hp => (hx₁_out _ (by omega)).trans (hrk c hc hp)
    obtain ⟨y, hy_ex, hy_oo, hy_os, hy_out, hy_fr⟩ :=
      fillVertexLayoutLoop_spec G C S R OO OS hCS hSR hROO hOOOS hfit rem (k + 1) x₁ (by omega)
        hx₁_comp hx₁_sz hx₁_rk hx₁_oo hx₁_os
        (by wram_simp [hx₁_fr, hc1]) (by wram_simp [hx₁_fr, hNv]) (by wram_simp [hx₁_fr, hC])
        (by wram_simp [hx₁_fr, hS]) (by wram_simp [hx₁_fr, hR]) (by wram_simp [hx₁_fr, hOO])
        (by wram_simp [hx₁_fr, hOS]) hx₁_i
    have hlt : (Cond.lt iReg nVerts).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨y, (hx₁_ex.loop_iter hlt hy_ex).mono (by omega), hy_oo, hy_os,
      fun a ha => (hy_out a ha).trans (hx₁_out a ha),
      fun r hr => (hy_fr r hr).trans (hx₁_fr r hr)⟩

/-! #### Loop 6: Three-pass per-vertex loop and parallel-edge shifts (`O(n + m)`) -/

private theorem count_take_succ {α : Type*} [DecidableEq α] (l : List α) {k : ℕ}
    (hk : k < l.length) (v : α) :
    (l.take (k + 1)).count v = (l.take k).count v + if l[k] = v then 1 else 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.count_append,
    List.count_singleton]
  by_cases h : l[k] = v <;> simp [h]

private theorem csrAt_edge_mem {G : Graph} {O E : ℕ} {mem : ℕ → ℕ}
    (hcsr : CSRAt G.adj O E mem) (u : Fin G.n) {k : ℕ} (hk : k < (G.adj u).length) :
    mem (E + (csrOffset G.adj u.val + k)) = ((G.adj u)[k]).val := by
  simpa only [← Nat.add_assoc] using hcsr.2 u k hk

private theorem edgePass1_spec (G : Graph) {w : ℕ} (O E SN SH : ℕ)
    (hOE : O + G.n + 1 ≤ E) (hESN : E + G.m ≤ SN) (hSNSH : SN + G.n ≤ SH)
    (hfit : Fits w (SH + G.m + 1)) (u : Fin G.n) :
    ∀ (rem k : ℕ) (x : Data 28) (_ : k + rem = (G.adj u).length),
      CSRAt G.adj O E x.mem →
      (∀ v : Fin G.n, x.mem (SN + v.val) = ((G.adj u).take k).count v) →
      (∀ j (hj : j < k), x.mem (SH + (csrOffset G.adj u.val + j)) =
        visEdgeShift G u j (by omega)) →
      x.regs cOne = 1 → x.regs edgeB = E → x.regs rSeenB = SN → x.regs rOutShiftB = SH →
      x.regs jReg = csrOffset G.adj u.val + k →
      x.regs jEndReg = csrOffset G.adj u.val + (G.adj u).length →
      ∃ y, ExecWithin w (.loop (.lt jReg jEndReg) edgePass1Body) x y (11 * rem + 2) ∧
        (∀ v : Fin G.n, y.mem (SN + v.val) = (G.adj u).count v) ∧
        (∀ j (hj : j < (G.adj u).length),
          y.mem (SH + (csrOffset G.adj u.val + j)) = visEdgeShift G u j hj) ∧
        (∀ a, ¬ ((SN ≤ a ∧ a < SN + G.n) ∨
            (SH + csrOffset G.adj u.val ≤ a ∧
              a < SH + csrOffset G.adj u.val + (G.adj u).length)) → y.mem a = x.mem a) ∧
        (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r) ∧
        y.regs iReg = x.regs iReg ∧ y.regs finCnt = x.regs finCnt ∧
        y.regs jEndReg = x.regs jEndReg
  | 0, k, x, hk, _, hsn, hsh, _, _, _, _, hj, hjend => by
    have hk_eq : k = (G.adj u).length := by omega
    subst hk_eq
    have hend : ¬ (Cond.lt jReg jEndReg).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨x, ExecWithin.loop_exit hend, fun v => by simpa [List.take_length] using hsn v,
      hsh, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
  | rem + 1, k, x, hk, hcsr, hsn, hsh, hc1, hE, hSN, hSH, hj, hjend => by
    have hk_lt : k < (G.adj u).length := by omega
    have heIdx_lt := csrOffset_add_lt_m G u hk_lt
    let v₀ : Fin G.n := (G.adj u)[k]
    have hm_e : x.mem (E + (csrOffset G.adj u.val + k)) = v₀.val := csrAt_edge_mem hcsr u hk_lt
    have hm_sn : x.mem (SN + v₀.val) = visEdgeShift G u k hk_lt := hsn v₀
    have hcnt_le : visEdgeShift G u k hk_lt + 1 ≤ G.m := by
      have h1 : visEdgeShift G u k hk_lt ≤ ((G.adj u).take k).length := List.count_le_length
      have h2 : ((G.adj u).take k).length ≤ k := List.length_take_le _ _
      omega
    obtain ⟨x₁, hx₁_ex, hx₁_sn, hx₁_sh, hx₁_out, hx₁_j, hx₁_fr, hx₁_i, hx₁_fc, hx₁_je⟩ :
        ∃ x₁, ExecWithin w edgePass1Body x x₁ 9 ∧
          (∀ v : Fin G.n, x₁.mem (SN + v.val) = ((G.adj u).take (k + 1)).count v) ∧
          (∀ j (hj : j < k + 1), x₁.mem (SH + (csrOffset G.adj u.val + j)) =
            visEdgeShift G u j (by omega)) ∧
          (∀ a, ¬ ((SN ≤ a ∧ a < SN + G.n) ∨
              (SH + csrOffset G.adj u.val ≤ a ∧
                a < SH + csrOffset G.adj u.val + (G.adj u).length)) → x₁.mem a = x.mem a) ∧
          x₁.regs jReg = csrOffset G.adj u.val + (k + 1) ∧
          (∀ r : Fin 28, r.val < 18 → x₁.regs r = x.regs r) ∧
          x₁.regs iReg = x.regs iReg ∧ x₁.regs finCnt = x.regs finCnt ∧
          x₁.regs jEndReg = x.regs jEndReg := by
      unfold edgePass1Body
      wram_exec [hc1, hE, hSN, hSH, hj, hm_e, hm_sn]
      · refine ⟨fun v => ?_, fun j hj' => ?_, fun a ha => ?_, by wram_simp; omega,
          fun r hr => ?_, by wram_simp, by wram_simp, by wram_simp⟩
        · rw [count_take_succ (G.adj u) hk_lt v]
          simp only [Data.set_mem, Data.write_mem]
          by_cases hv : v = v₀
          · subst hv
            rw [Function.update_self, visEdgeShift_eq_take_count]
            simp [v₀]
          · have hne : SN + v.val ≠ SN + v₀.val := fun h => hv (Fin.ext (by omega))
            rw [Function.update_of_ne hne, Function.update_of_ne (by have := v.isLt; omega), hsn v]
            have hne' : ¬ (v₀ = v) := fun h => hv h.symm
            simp [v₀, hne']
        · simp only [Data.set_mem, Data.write_mem]
          rw [Function.update_of_ne (by have := v₀.isLt; omega)]
          by_cases hjk : j = k
          · subst hjk
            rw [Function.update_self]
          · rw [Function.update_of_ne (by omega)]
            exact hsh j (by omega)
        · simp (disch := have := v₀.isLt; omega) only [Data.set_mem, Data.write_mem,
            Function.update_of_ne]
        · wram_simp
    have hx₁_csr : CSRAt G.adj O E x₁.mem := by
      refine ⟨fun v hv => (hx₁_out _ (by omega)).trans (hcsr.1 v hv), fun v j hj' => ?_⟩
      have hj_lt := csrOffset_add_lt_m G v hj'
      exact (hx₁_out _ (by omega)).trans (hcsr.2 v j hj')
    obtain ⟨y, hy_ex, hy_sn, hy_sh, hy_out, hy_fr, hy_i, hy_fc, hy_je⟩ :=
      edgePass1_spec G O E SN SH hOE hESN hSNSH hfit u rem (k + 1) x₁ (by omega) hx₁_csr hx₁_sn
        hx₁_sh (by wram_simp [hx₁_fr, hc1]) (by wram_simp [hx₁_fr, hE]) (by wram_simp [hx₁_fr, hSN])
        (by wram_simp [hx₁_fr, hSH]) hx₁_j (hx₁_je.trans hjend)
    have hlt : (Cond.lt jReg jEndReg).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨y, (hx₁_ex.loop_iter hlt hy_ex).mono (by omega), hy_sn, hy_sh,
      fun a ha => (hy_out a ha).trans (hx₁_out a ha),
      fun r hr => (hy_fr r hr).trans (hx₁_fr r hr),
      hy_i.trans hx₁_i, hy_fc.trans hx₁_fc, hy_je.trans hx₁_je⟩

private theorem edgePass2_spec (G : Graph) {w : ℕ} (O E SN MU : ℕ)
    (hOE : O + G.n + 1 ≤ E) (hESN : E + G.m ≤ SN) (hSNMU : SN + G.n ≤ MU)
    (hfit : Fits w (MU + G.m + 1)) (u : Fin G.n) :
    ∀ (rem k : ℕ) (x : Data 28) (_ : k + rem = (G.adj u).length),
      CSRAt G.adj O E x.mem →
      (∀ v : Fin G.n, x.mem (SN + v.val) = (G.adj u).count v) →
      (∀ j (hj : j < k), x.mem (MU + (csrOffset G.adj u.val + j)) =
        visEdgeMult G u j (by omega)) →
      x.regs cOne = 1 → x.regs edgeB = E → x.regs rSeenB = SN → x.regs rOutMultB = MU →
      x.regs jReg = csrOffset G.adj u.val + k →
      x.regs jEndReg = csrOffset G.adj u.val + (G.adj u).length →
      ∃ y, ExecWithin w (.loop (.lt jReg jEndReg) edgePass2Body) x y (9 * rem + 2) ∧
        (∀ j (hj : j < (G.adj u).length),
          y.mem (MU + (csrOffset G.adj u.val + j)) = visEdgeMult G u j hj) ∧
        (∀ a, ¬ (MU + csrOffset G.adj u.val ≤ a ∧
            a < MU + csrOffset G.adj u.val + (G.adj u).length) → y.mem a = x.mem a) ∧
        (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r) ∧
        y.regs iReg = x.regs iReg ∧ y.regs finCnt = x.regs finCnt ∧
        y.regs jEndReg = x.regs jEndReg
  | 0, k, x, hk, _, _, hmu, _, _, _, _, hj, hjend => by
    have hk_eq : k = (G.adj u).length := by omega
    subst hk_eq
    have hend : ¬ (Cond.lt jReg jEndReg).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨x, ExecWithin.loop_exit hend, hmu, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
  | rem + 1, k, x, hk, hcsr, hsn, hmu, hc1, hE, hSN, hMU, hj, hjend => by
    have hk_lt : k < (G.adj u).length := by omega
    have heIdx_lt := csrOffset_add_lt_m G u hk_lt
    let v₀ : Fin G.n := (G.adj u)[k]
    have hm_e : x.mem (E + (csrOffset G.adj u.val + k)) = v₀.val := csrAt_edge_mem hcsr u hk_lt
    have hm_sn : x.mem (SN + v₀.val) = visEdgeMult G u k hk_lt := hsn v₀
    obtain ⟨x₁, hx₁_ex, hx₁_mu, hx₁_out, hx₁_j, hx₁_fr, hx₁_i, hx₁_fc, hx₁_je⟩ :
        ∃ x₁, ExecWithin w edgePass2Body x x₁ 7 ∧
          (∀ j (hj : j < k + 1), x₁.mem (MU + (csrOffset G.adj u.val + j)) =
            visEdgeMult G u j (by omega)) ∧
          (∀ a, ¬ (MU + csrOffset G.adj u.val ≤ a ∧
              a < MU + csrOffset G.adj u.val + (G.adj u).length) → x₁.mem a = x.mem a) ∧
          x₁.regs jReg = csrOffset G.adj u.val + (k + 1) ∧
          (∀ r : Fin 28, r.val < 18 → x₁.regs r = x.regs r) ∧
          x₁.regs iReg = x.regs iReg ∧ x₁.regs finCnt = x.regs finCnt ∧
          x₁.regs jEndReg = x.regs jEndReg := by
      unfold edgePass2Body
      wram_exec [hc1, hE, hSN, hMU, hj, hm_e, hm_sn]
      · refine ⟨fun j hj' => ?_, fun a ha => ?_, by wram_simp; omega,
          fun r hr => ?_, by wram_simp, by wram_simp, by wram_simp⟩
        · simp only [Data.set_mem, Data.write_mem]
          by_cases hjk : j = k
          · subst hjk
            rw [Function.update_self]
          · rw [Function.update_of_ne (by omega)]
            exact hmu j (by omega)
        · simp (disch := omega) only [Data.set_mem, Data.write_mem, Function.update_of_ne]
        · wram_simp
    have hx₁_csr : CSRAt G.adj O E x₁.mem := by
      refine ⟨fun v hv => (hx₁_out _ (by omega)).trans (hcsr.1 v hv), fun v j hj' => ?_⟩
      have hj_lt := csrOffset_add_lt_m G v hj'
      exact (hx₁_out _ (by omega)).trans (hcsr.2 v j hj')
    have hx₁_sn : ∀ v : Fin G.n, x₁.mem (SN + v.val) = (G.adj u).count v := fun v =>
      (hx₁_out _ (by have := v.isLt; omega)).trans (hsn v)
    obtain ⟨y, hy_ex, hy_mu, hy_out, hy_fr, hy_i, hy_fc, hy_je⟩ :=
      edgePass2_spec G O E SN MU hOE hESN hSNMU hfit u rem (k + 1) x₁ (by omega) hx₁_csr hx₁_sn
        hx₁_mu (by wram_simp [hx₁_fr, hc1]) (by wram_simp [hx₁_fr, hE]) (by wram_simp [hx₁_fr, hSN])
        (by wram_simp [hx₁_fr, hMU]) hx₁_j (hx₁_je.trans hjend)
    have hlt : (Cond.lt jReg jEndReg).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨y, (hx₁_ex.loop_iter hlt hy_ex).mono (by omega), hy_mu,
      fun a ha => (hy_out a ha).trans (hx₁_out a ha),
      fun r hr => (hy_fr r hr).trans (hx₁_fr r hr),
      hy_i.trans hx₁_i, hy_fc.trans hx₁_fc, hy_je.trans hx₁_je⟩

private theorem edgePass3_spec (G : Graph) {w : ℕ} (O E SN : ℕ)
    (hOE : O + G.n + 1 ≤ E) (hESN : E + G.m ≤ SN) (hfit : Fits w (SN + G.n + 1))
    (u : Fin G.n) :
    ∀ (rem k : ℕ) (x : Data 28) (_ : k + rem = (G.adj u).length),
      CSRAt G.adj O E x.mem →
      (∀ v : Fin G.n, v ∉ (G.adj u).drop k → x.mem (SN + v.val) = 0) →
      x.regs cZero = 0 → x.regs cOne = 1 → x.regs edgeB = E → x.regs rSeenB = SN →
      x.regs jReg = csrOffset G.adj u.val + k →
      x.regs jEndReg = csrOffset G.adj u.val + (G.adj u).length →
      ∃ y, ExecWithin w (.loop (.lt jReg jEndReg) edgePass3Body) x y (7 * rem + 2) ∧
        (∀ v : Fin G.n, y.mem (SN + v.val) = 0) ∧
        (∀ a, ¬ (SN ≤ a ∧ a < SN + G.n) → y.mem a = x.mem a) ∧
        (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r) ∧
        y.regs iReg = x.regs iReg
  | 0, k, x, hk, _, hsn, _, _, _, _, hj, hjend => by
    have hk_eq : k = (G.adj u).length := by omega
    subst hk_eq
    have hend : ¬ (Cond.lt jReg jEndReg).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨x, ExecWithin.loop_exit hend, fun v => hsn v (by simp),
      fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  | rem + 1, k, x, hk, hcsr, hsn, hc0, hc1, hE, hSN, hj, hjend => by
    have hk_lt : k < (G.adj u).length := by omega
    have heIdx_lt := csrOffset_add_lt_m G u hk_lt
    let v₀ : Fin G.n := (G.adj u)[k]
    have hm_e : x.mem (E + (csrOffset G.adj u.val + k)) = v₀.val := csrAt_edge_mem hcsr u hk_lt
    obtain ⟨x₁, hx₁_ex, hx₁_sn, hx₁_out, hx₁_j, hx₁_fr, hx₁_i, hx₁_je⟩ :
        ∃ x₁, ExecWithin w edgePass3Body x x₁ 5 ∧
          (∀ v : Fin G.n, v ∉ (G.adj u).drop (k + 1) → x₁.mem (SN + v.val) = 0) ∧
          (∀ a, ¬ (SN ≤ a ∧ a < SN + G.n) → x₁.mem a = x.mem a) ∧
          x₁.regs jReg = csrOffset G.adj u.val + (k + 1) ∧
          (∀ r : Fin 28, r.val < 18 → x₁.regs r = x.regs r) ∧
          x₁.regs iReg = x.regs iReg ∧ x₁.regs jEndReg = x.regs jEndReg := by
      unfold edgePass3Body
      wram_exec [hc0, hc1, hE, hSN, hj, hm_e]
      · refine ⟨fun v hv => ?_, fun a ha => ?_, by wram_simp; omega,
          fun r hr => ?_, by wram_simp, by wram_simp⟩
        · simp only [Data.set_mem, Data.write_mem]
          by_cases hvv : v = v₀
          · subst hvv; simp
          · rw [Function.update_of_ne (fun h => hvv (Fin.ext (by omega)))]
            apply hsn v
            rw [List.drop_eq_getElem_cons hk_lt, List.mem_cons, not_or]
            exact ⟨hvv, hv⟩
        · simp (disch := have := v₀.isLt; omega) only [Data.set_mem, Data.write_mem,
            Function.update_of_ne]
        · wram_simp
    have hx₁_csr : CSRAt G.adj O E x₁.mem := by
      refine ⟨fun v hv => (hx₁_out _ (by omega)).trans (hcsr.1 v hv), fun v j hj' => ?_⟩
      have hj_lt := csrOffset_add_lt_m G v hj'
      exact (hx₁_out _ (by omega)).trans (hcsr.2 v j hj')
    obtain ⟨y, hy_ex, hy_sn, hy_out, hy_fr, hy_i⟩ :=
      edgePass3_spec G O E SN hOE hESN hfit u rem (k + 1) x₁ (by omega) hx₁_csr hx₁_sn
        (by wram_simp [hx₁_fr, hc0]) (by wram_simp [hx₁_fr, hc1]) (by wram_simp [hx₁_fr, hE])
        (by wram_simp [hx₁_fr, hSN]) hx₁_j (hx₁_je.trans hjend)
    have hlt : (Cond.lt jReg jEndReg).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨y, (hx₁_ex.loop_iter hlt hy_ex).mono (by omega), hy_sn,
      fun a ha => (hy_out a ha).trans (hx₁_out a ha),
      fun r hr => (hy_fr r hr).trans (hx₁_fr r hr),
      hy_i.trans hx₁_i⟩

theorem edgeLayoutLoop_spec (G : Graph) {w : ℕ} (O E SN SH MU : ℕ)
    (hOE : O + G.n + 1 ≤ E) (hESN : E + G.m ≤ SN) (hSNSH : SN + G.n ≤ SH) (hSHMU : SH + G.m ≤ MU)
    (hfit : Fits w (MU + G.m + 1)) :
    ∀ (rem k : ℕ) (x : Data 28) (_ : k + rem = G.n),
      CSRAt G.adj O E x.mem →
      (∀ v : Fin G.n, x.mem (SN + v.val) = 0) →
      (∀ (u : Fin G.n), u.val < k → ∀ j (hj : j < (G.adj u).length),
        x.mem (SH + (csrOffset G.adj u.val + j)) = visEdgeShift G u j hj ∧
        x.mem (MU + (csrOffset G.adj u.val + j)) = visEdgeMult G u j hj) →
      x.regs cZero = 0 → x.regs cOne = 1 → x.regs nVerts = G.n →
      x.regs offB = O → x.regs edgeB = E → x.regs rSeenB = SN →
      x.regs rOutShiftB = SH → x.regs rOutMultB = MU → x.regs iReg = k →
      ∃ y, ExecWithin w (.loop (.lt iReg nVerts) edgeLayoutBody) x y
          (16 * rem + 27 * (G.m - csrOffset G.adj k) + 2) ∧
        (∀ (u : Fin G.n) j (hj : j < (G.adj u).length),
          y.mem (SH + (csrOffset G.adj u.val + j)) = visEdgeShift G u j hj ∧
          y.mem (MU + (csrOffset G.adj u.val + j)) = visEdgeMult G u j hj) ∧
        (∀ a, ¬ ((SN ≤ a ∧ a < SN + G.n) ∨ (SH ≤ a ∧ a < SH + G.m) ∨
            (MU ≤ a ∧ a < MU + G.m)) → y.mem a = x.mem a) ∧
        (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r)
  | 0, k, x, hk, _, _, hedge, _, _, hNv, _, _, _, _, _, hi => by
    have hk_eq : k = G.n := by omega
    subst hk_eq
    have hend : ¬ (Cond.lt iReg nVerts).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨x, (ExecWithin.loop_exit hend).mono (by omega), fun u => hedge u u.isLt,
      fun _ _ => rfl, fun _ _ => rfl⟩
  | rem + 1, k, x, hk, hcsr, hsn, hedge, hc0, hc1, hNv, hO, hE, hSN, hSH, hMU, hi => by
    have hk_lt : k < G.n := by omega
    let u₀ : Fin G.n := ⟨k, hk_lt⟩
    let d₀ := (G.adj u₀).length
    have hoff_k : x.mem (O + k) = csrOffset G.adj k := hcsr.1 k (le_of_lt hk_lt)
    have hoff_k1 : x.mem (O + k + 1) = csrOffset G.adj (k + 1) := by
      simpa only [Nat.add_assoc] using hcsr.1 (k + 1) (by omega)
    have hsucc : csrOffset G.adj (k + 1) = csrOffset G.adj k + d₀ := csrOffset_succ G.adj hk_lt
    have hoff_le : csrOffset G.adj (k + 1) ≤ G.m := csrOffset_mono G.adj (by omega)
    -- Prep step: load `finCnt := off[k]`, `jEndReg := off[k + 1]`, `jReg := off[k]`.
    obtain ⟨x₁, hx₁_ex, hx₁_mem, hx₁_fc, hx₁_je, hx₁_j, hx₁_i, hx₁_fr⟩ :
        ∃ x₁, ExecWithin (B := .standard) w (ram[ addr ← offB + iReg; finCnt ← *addr;
          addr ← addr + cOne; jEndReg ← *addr; jReg ← finCnt ]) x x₁ 5 ∧
          x₁.mem = x.mem ∧
          x₁.regs finCnt = csrOffset G.adj k ∧
          x₁.regs jEndReg = csrOffset G.adj k + d₀ ∧
          x₁.regs jReg = csrOffset G.adj k ∧
          x₁.regs iReg = k ∧
          (∀ r : Fin 28, r.val < 18 → x₁.regs r = x.regs r) := by
      wram_exec [hc1, hO, hi, hoff_k, hoff_k1]
      · exact ⟨rfl, by wram_simp, by wram_simp [hsucc], by wram_simp, by wram_simp [hi],
          fun r hr => by wram_simp⟩
    -- Pass 1.
    have hu₀_val : u₀.val = k := rfl
    have hd₀_eq : (G.adj u₀).length = d₀ := rfl
    obtain ⟨x₂, hx₂_ex, hx₂_sn, hx₂_sh, hx₂_out, hx₂_fr, hx₂_i, hx₂_fc, hx₂_je⟩ :=
      edgePass1_spec G O E SN SH hOE hESN hSNSH (hfit.of_le (by omega)) u₀ d₀ 0 x₁ (by omega)
        (hx₁_mem ▸ hcsr) (fun v => by simpa [hx₁_mem] using hsn v)
        (fun j hj => by omega) (by wram_simp [hx₁_fr, hc1]) (by wram_simp [hx₁_fr, hE])
        (by wram_simp [hx₁_fr, hSN]) (by wram_simp [hx₁_fr, hSH]) (by simpa [hu₀_val] using hx₁_j)
        (by simpa [hu₀_val, hd₀_eq] using hx₁_je)
    -- Reset `jReg := finCnt`.
    let x₃ := x₂.set jReg (csrOffset G.adj k)
    have hx₃_ex : ExecWithin (B := .standard) w (ram[ jReg ← finCnt ]) x₂ x₃ 1 := by
      wram_exec [hx₂_fc, hx₁_fc]
    have hx₃_csr : CSRAt G.adj O E x₃.mem := by
      refine ⟨fun v hv => ?_, fun v j hj' => ?_⟩
      · exact (hx₂_out _ (by rw [hu₀_val]; omega)).trans (hx₁_mem ▸ hcsr.1 v hv)
      · have hj_lt := csrOffset_add_lt_m G v hj'
        exact (hx₂_out _ (by rw [hu₀_val]; omega)).trans (hx₁_mem ▸ hcsr.2 v j hj')
    -- Pass 2.
    obtain ⟨x₄, hx₄_ex, hx₄_mu, hx₄_out, hx₄_fr, hx₄_i, hx₄_fc, hx₄_je⟩ :=
      edgePass2_spec G O E SN MU hOE hESN (by omega) hfit u₀ d₀ 0 x₃ (by omega) hx₃_csr hx₂_sn
        (fun j hj => by omega) (by wram_simp [x₃, hx₂_fr, hx₁_fr, hc1])
        (by wram_simp [x₃, hx₂_fr, hx₁_fr, hE]) (by wram_simp [x₃, hx₂_fr, hx₁_fr, hSN])
        (by wram_simp [x₃, hx₂_fr, hx₁_fr, hMU]) (by wram_simp [x₃, hu₀_val])
        (by wram_simp [x₃, hx₂_je, hx₁_je, hu₀_val, hd₀_eq])
    -- Reset `jReg := finCnt`.
    let x₅ := x₄.set jReg (csrOffset G.adj k)
    have hx₅_ex : ExecWithin (B := .standard) w (ram[ jReg ← finCnt ]) x₄ x₅ 1 := by
      wram_exec [hx₄_fc, x₃, hx₂_fc, hx₁_fc]
    have hx₅_csr : CSRAt G.adj O E x₅.mem := by
      refine ⟨fun v hv => (hx₄_out _ (by rw [hu₀_val]; omega)).trans (hx₃_csr.1 v hv),
        fun v j hj' => ?_⟩
      have hj_lt := csrOffset_add_lt_m G v hj'
      exact (hx₄_out _ (by rw [hu₀_val]; omega)).trans (hx₃_csr.2 v j hj')
    have hx₅_sn : ∀ v : Fin G.n, v ∉ (G.adj u₀).drop 0 → x₅.mem (SN + v.val) = 0 := fun v hv => by
      have hcnt0 : (G.adj u₀).count v = 0 := List.count_eq_zero.mpr (by simpa using hv)
      exact (hx₄_out _ (by have := v.isLt; rw [hu₀_val]; omega)).trans ((hx₂_sn v).trans hcnt0)
    -- Pass 3.
    obtain ⟨x₆, hx₆_ex, hx₆_sn, hx₆_out, hx₆_fr, hx₆_i⟩ :=
      edgePass3_spec G O E SN hOE hESN (hfit.of_le (by omega)) u₀ d₀ 0 x₅ (by omega) hx₅_csr hx₅_sn
        (by wram_simp [x₅, hx₄_fr, x₃, hx₂_fr, hx₁_fr, hc0])
        (by wram_simp [x₅, hx₄_fr, x₃, hx₂_fr, hx₁_fr, hc1])
        (by wram_simp [x₅, hx₄_fr, x₃, hx₂_fr, hx₁_fr, hE])
        (by wram_simp [x₅, hx₄_fr, x₃, hx₂_fr, hx₁_fr, hSN]) (by wram_simp [x₅, hu₀_val])
        (by wram_simp [x₅, hx₄_je, x₃, hx₂_je, hx₁_je, hu₀_val, hd₀_eq])
    -- Increment `iReg`.
    let x₇ := x₆.set iReg (k + 1)
    have hx₇_ex : ExecWithin (B := .standard) w (ram[ iReg ← iReg + cOne ]) x₆ x₇ 1 := by
      wram_exec [hx₆_i, x₅, hx₄_i, x₃, hx₂_i, hx₁_i, hx₆_fr, hx₄_fr, hx₂_fr, hx₁_fr, hc1]
    have hbody_ex : ExecWithin w edgeLayoutBody x x₇ (14 + 27 * d₀) :=
      (hx₁_ex.seq (hx₂_ex.seq (hx₃_ex.seq (hx₄_ex.seq (hx₅_ex.seq (hx₆_ex.seq hx₇_ex)))))).mono
        (by omega)
    have hx₇_fr : ∀ r : Fin 28, r.val < 18 → x₇.regs r = x.regs r := fun r hr => by
      have h1 := hx₆_fr r hr
      have h2 := hx₄_fr r hr
      have h3 := hx₂_fr r hr
      have h4 := hx₁_fr r hr
      wram_simp [x₇, x₅, x₃, h1, h2, h3, h4]
    have hx₇_out : ∀ a, ¬ ((SN ≤ a ∧ a < SN + G.n) ∨ (SH ≤ a ∧ a < SH + G.m) ∨
        (MU ≤ a ∧ a < MU + G.m)) → x₇.mem a = x.mem a := fun a ha => by
      simp only [x₇, Data.set_mem]
      rw [hx₆_out a (by omega)]
      simp only [x₅, Data.set_mem]
      rw [hx₄_out a (by rw [hu₀_val, hd₀_eq]; omega)]
      simp only [x₃, Data.set_mem]
      rw [hx₂_out a (by rw [hu₀_val, hd₀_eq]; omega), hx₁_mem]
    have hx₇_csr : CSRAt G.adj O E x₇.mem := by
      refine ⟨fun v hv => (hx₇_out _ (by omega)).trans (hcsr.1 v hv), fun v j hj' => ?_⟩
      have hj_lt := csrOffset_add_lt_m G v hj'
      exact (hx₇_out _ (by omega)).trans (hcsr.2 v j hj')
    have hx₇_edge : ∀ (u : Fin G.n), u.val < k + 1 → ∀ j (hj : j < (G.adj u).length),
        x₇.mem (SH + (csrOffset G.adj u.val + j)) = visEdgeShift G u j hj ∧
        x₇.mem (MU + (csrOffset G.adj u.val + j)) = visEdgeMult G u j hj := by
      intro u hu j hj
      have hj_lt_m := csrOffset_add_lt_m G u hj
      by_cases huk : u.val = k
      · have hu_eq : u = u₀ := Fin.ext huk
        subst hu_eq
        refine ⟨?_, ?_⟩
        · simp only [x₇, Data.set_mem]
          rw [hx₆_out _ (by omega)]
          simp only [x₅, Data.set_mem]
          rw [hx₄_out _ (by rw [hu₀_val, hd₀_eq]; omega)]
          exact hx₂_sh j hj
        · simp only [x₇, Data.set_mem]
          rw [hx₆_out _ (by omega)]
          exact hx₄_mu j hj
      · have hlt_u : u.val < k := by omega
        have hdisj_u : csrOffset G.adj u.val + j < csrOffset G.adj k := by
          have h1 := csrOffset_succ G.adj u.isLt
          simp only [Fin.eta] at h1
          have h2 := csrOffset_mono G.adj (by omega : u.val + 1 ≤ k)
          omega
        refine ⟨?_, ?_⟩
        · simp only [x₇, Data.set_mem]
          rw [hx₆_out _ (by omega)]
          simp only [x₅, Data.set_mem]
          rw [hx₄_out _ (by rw [hu₀_val, hd₀_eq]; omega)]
          simp only [x₃, Data.set_mem]
          rw [hx₂_out _ (by rw [hu₀_val, hd₀_eq]; omega), hx₁_mem]
          exact (hedge u hlt_u j hj).1
        · simp only [x₇, Data.set_mem]
          rw [hx₆_out _ (by omega)]
          simp only [x₅, Data.set_mem]
          rw [hx₄_out _ (by rw [hu₀_val, hd₀_eq]; omega)]
          simp only [x₃, Data.set_mem]
          rw [hx₂_out _ (by rw [hu₀_val, hd₀_eq]; omega), hx₁_mem]
          exact (hedge u hlt_u j hj).2
    obtain ⟨y, hy_ex, hy_edge, hy_out, hy_fr⟩ :=
      edgeLayoutLoop_spec G O E SN SH MU hOE hESN hSNSH hSHMU hfit rem (k + 1) x₇ (by omega)
        hx₇_csr hx₆_sn hx₇_edge
        (by wram_simp [hx₇_fr, hc0]) (by wram_simp [hx₇_fr, hc1]) (by wram_simp [hx₇_fr, hNv])
        (by wram_simp [hx₇_fr, hO]) (by wram_simp [hx₇_fr, hE]) (by wram_simp [hx₇_fr, hSN])
        (by wram_simp [hx₇_fr, hSH]) (by wram_simp [hx₇_fr, hMU]) (by wram_simp [x₇])
    have hlt : (Cond.lt iReg nVerts).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨y, (hbody_ex.loop_iter hlt hy_ex).mono (by omega), hy_edge,
      fun a ha => (hy_out a ha).trans (hx₇_out a ha),
      fun r hr => (hy_fr r hr).trans (hx₇_fr r hr)⟩


end Papers.arxiv_2011_05575
