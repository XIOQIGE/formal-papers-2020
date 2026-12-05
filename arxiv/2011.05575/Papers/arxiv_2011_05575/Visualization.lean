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

public import Papers.arxiv_2011_05575.VisualizationLoops
public import CslibFrontier.Computability.WordRAM.Footprint
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Linear-Time and Linear-Space Word-RAM Visualization Algorithm (Section 4, Lemma 1)

This module assembles the Section 4 digraph visualization algorithm of Trahtman
(arXiv:2011.05575, `main.tex:292-392`) as a deterministic, width-independent, `rand`-free
standard-basis Word-RAM program (`visualizationProgram : Program .standard 28`) and proves
**Lemma 1** (, `main.tex:385-388`): linear Word-RAM time (`≤ 400 * (G.n + G.m + 1)`) and
linear Word-RAM space (bounded read/write footprints and `visWordBound G = 24 * (G.n + G.m + 1)`)
for arbitrary complete or partial automaton transition graphs.

## Main definitions

- `visualizationCode`, `visualizationProgram`: structured and flat Word-RAM implementations of the
  two-level circular SCC + edge-shift visualization algorithm.

## Main results

- `visualizationCode_spec`: end-to-end Word-RAM functional correctness and linear instruction bound.
- `lemma_1_visualization_linear_complexity`: **Lemma 1** (, `main.tex:385-388`).
-/

public section

namespace Papers.arxiv_2011_05575

open Cslib.WordRAM
open Cslib.Algorithms.Lean.DFS
open Cslib.Algorithms.WordRAM.DFS
open Cslib.Algorithms.WordRAM.DFS.Reg

/-- Complete structured Word-RAM program implementing the Section 4 visualization algorithm:
1. Kosaraju linear-time SCC decomposition (`sccIndexCode`),
2. SCC size counting and intra-SCC circular slot assignment (`countLocalCode`),
3. Counting sort of SCCs by size on the outer circle (`bucketCountCode`, `bucketPrefixCode`,
   `assignRankCode`),
4. Vertex layout assembly (`fillVertexLayoutCode`),
5. Three-pass per-vertex loop and parallel-edge shift/multiplicity computation
   (`edgeLayoutCode`). -/
def visualizationCode : Code .standard 28 :=
  visInitSetupCode.seq
    (Code.branch (.eq nVerts cZero)
      (ram[ *cZero ← cZero ])
      (copyCSRCode.seq
        (sccIndexCode.seq
          (visLayoutSetupCode.seq
            (countLocalCode.seq
              (bucketCountCode.seq
                (bucketPrefixCode.seq
                  (assignRankCode.seq
                    (fillVertexLayoutCode.seq
                      (edgeLayoutCode.seq writeHeaderCode))))))))))

/-- Flat standard-basis Word-RAM program returning `visualizationWords G` via `ExecutesList`. -/
def visualizationProgram : Program .standard 28 :=
  visualizationCode.program outReg

/-- `visualizationProgram` does not read the word width. -/
theorem not_readsWidth_visualizationProgram : ¬ visualizationProgram.ReadsWidth := by
  apply Code.not_readsWidth_program (c := visualizationCode) _ outReg
  simp only [visualizationCode, Code.ReadsWidth, not_or, not_readsWidth_sccIndexCode,
    not_readsWidth_countLocalCode, not_readsWidth_bucketCountCode, not_readsWidth_edgeLayoutCode,
    not_false_eq_true, true_and]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `visualizationProgram` is deterministic (`rand`-free). -/
theorem isRandFree_visualizationProgram : visualizationProgram.IsRandFree := by
  apply Code.isRandFree_program.2
  simp only [visualizationCode, Code.IsRandFree, isRandFree_sccIndexCode,
    isRandFree_countLocalCode, isRandFree_bucketCountCode, isRandFree_edgeLayoutCode, true_and]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### Stage-wrapper specifications -/

private theorem countLocalCode_spec (G : Graph) {w : ℕ} (C S OI : ℕ)
    (hCS : C + G.n ≤ S) (hSOI : S + G.n ≤ OI) (hfit : Fits w (OI + G.n + 1)) {x : Data 28}
    (hcomp : ∀ u : Fin G.n, x.mem (C + u.val) = visCompIdx G u)
    (hc0 : x.regs cZero = 0) (hc1 : x.regs cOne = 1) (hNv : x.regs nVerts = G.n)
    (hC : x.regs compB = C) (hS : x.regs rSizeB = S) (hOI : x.regs rOutInnerB = OI) :
    ∃ y, ExecWithin w countLocalCode x y (15 * G.n + 7) ∧
      (∀ c < G.n, y.mem (S + c) = visSCCSize G c) ∧
      (∀ u : Fin G.n, y.mem (OI + u.val) = visLocalIdx G u) ∧
      (∀ a, ¬ ((S ≤ a ∧ a < S + G.n) ∨ (OI ≤ a ∧ a < OI + G.n)) → y.mem a = x.mem a) ∧
      (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r) := by
  obtain ⟨s₁, hs₁_ex, hs₁_zero, hs₁_out, hs₁_fr⟩ :=
    zeroBlockCode_spec rSizeB (by decide) S G.n (hfit.of_le (by omega)) hc0 hc1 hS hNv
  let s₂ := s₁.set iReg 0
  have hs₂_ex : ExecWithin (B := .standard) w (ram[ iReg ← cZero ]) s₁ s₂ 1 := by
    wram_exec [(hs₁_fr cZero (by decide)).trans hc0]
  obtain ⟨y, hy_ex, hy_sz, hy_loc, hy_out, hy_fr⟩ :=
    countLocalLoop_spec G C S OI hCS hSOI hfit G.n 0 s₂ (by omega)
      (fun u => (hs₁_out _ (by have := u.isLt; omega)).trans (hcomp u))
      (fun c hc => by simpa [s₂] using hs₁_zero c hc) (fun _ hu => by omega)
      (by wram_simp [s₂, hs₁_fr, hc1]) (by wram_simp [s₂, hs₁_fr, hNv])
      (by wram_simp [s₂, hs₁_fr, hC]) (by wram_simp [s₂, hs₁_fr, hS])
      (by wram_simp [s₂, hs₁_fr, hOI]) (by wram_simp [s₂])
  exact ⟨y, (hs₁_ex.seq (hs₂_ex.seq hy_ex)).mono (by omega), hy_sz, hy_loc,
    fun a ha => (hy_out a ha).trans (hs₁_out a (by omega)),
    fun r hr => (hy_fr r hr).trans (by wram_simp [s₂, hs₁_fr r hr])⟩

private theorem bucketCountCode_spec (G : Graph) {w : ℕ} (S B : ℕ)
    (hSB : S + G.n ≤ B) (hfit : Fits w (B + G.n + 2)) {x : Data 28}
    (hsz : ∀ c < G.n, x.mem (S + c) = visSCCSize G c)
    (hc0 : x.regs cZero = 0) (hc1 : x.regs cOne = 1) (hNv : x.regs nVerts = G.n)
    (hS : x.regs rSizeB = S) (hB : x.regs rBucketB = B) :
    ∃ y, ExecWithin w bucketCountCode x y (14 * G.n + 9) ∧
      (∀ s ≤ G.n, y.mem (B + s) = visSizeBucket G s) ∧
      (∀ a, ¬ (B ≤ a ∧ a < B + G.n + 1) → y.mem a = x.mem a) ∧
      (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r) := by
  obtain ⟨s₁, hs₁_ex, hs₁_zero, hs₁_out, hs₁_fr⟩ :=
    zeroBlockCode_spec rBucketB (by decide) B G.n (hfit.of_le (by omega)) hc0 hc1 hB hNv
  let s₂ := ((s₁.set addr (B + G.n)).write (B + G.n) 0).set iReg 0
  have hs₂_ex : ExecWithin (B := .standard) w
      (ram[ addr ← rBucketB + nVerts; *addr ← cZero; iReg ← cZero ]) s₁ s₂ 3 := by
    have h1 : s₁.regs rBucketB = B := (hs₁_fr rBucketB (by decide)).trans hB
    have h2 : s₁.regs nVerts = G.n := (hs₁_fr nVerts (by decide)).trans hNv
    have h3 : s₁.regs cZero = 0 := (hs₁_fr cZero (by decide)).trans hc0
    wram_exec [h1, h2, h3]
  obtain ⟨y, hy_ex, hy_bk, hy_out, hy_fr⟩ :=
    bucketCountLoop_spec G S B hSB hfit G.n 0 s₂ (by omega)
      (fun c hc => by
        simp only [s₂, Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (by omega), hs₁_out _ (by omega)]
        exact hsz c hc)
      (fun s hs => by
        simp only [s₂, Data.set_mem, Data.write_mem, List.range_zero, List.filter_nil,
          List.length_nil]
        by_cases hsn : s = G.n
        · subst hsn; simp
        · rw [Function.update_of_ne (by omega)]; exact hs₁_zero s (by omega))
      (by wram_simp [s₂, hs₁_fr, hc0]) (by wram_simp [s₂, hs₁_fr, hc1])
      (by wram_simp [s₂, hs₁_fr, hNv]) (by wram_simp [s₂, hs₁_fr, hS])
      (by wram_simp [s₂, hs₁_fr, hB]) (by wram_simp [s₂])
  refine ⟨y, (hs₁_ex.seq (hs₂_ex.seq hy_ex)).mono (by omega), hy_bk, fun a ha => ?_,
    fun r hr => (hy_fr r hr).trans (by wram_simp [s₂, hs₁_fr r hr])⟩
  rw [hy_out a ha]
  simp only [s₂, Data.set_mem, Data.write_mem]
  rw [Function.update_of_ne (by omega)]
  exact hs₁_out a (by omega)

private theorem bucketPrefixCode_spec (G : Graph) {w : ℕ} (B : ℕ)
    (hfit : Fits w (B + G.n + 2)) {x : Data 28}
    (hbk : ∀ s ≤ G.n, x.mem (B + s) = visSizeBucket G s)
    (hc0 : x.regs cZero = 0) (hc1 : x.regs cOne = 1) (hNv : x.regs nVerts = G.n)
    (hB : x.regs rBucketB = B) :
    ∃ y, ExecWithin w bucketPrefixCode x y (7 * G.n + 12) ∧
      (∀ s ≤ G.n, y.mem (B + s) = visSizeStart G s) ∧
      (∀ a, ¬ (B ≤ a ∧ a < B + G.n + 1) → y.mem a = x.mem a) ∧
      (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r) := by
  let s₁ := ((x.set pReg 0).set iReg 0).set jEndReg (G.n + 1)
  have hs₁_ex : ExecWithin (B := .standard) w
      (ram[ pReg ← cZero; iReg ← cZero; jEndReg ← nVerts + cOne ]) x s₁ 3 := by
    wram_exec [hc0, hNv, hc1]
  obtain ⟨y, hy_ex, hy_bk, hy_out, hy_fr⟩ :=
    bucketPrefixLoop_spec G B hfit (G.n + 1) 0 s₁ (by omega)
      (fun s hs => by simpa [s₁] using hbk s hs)
      (by wram_simp [s₁, hc1]) (by wram_simp [s₁, hB]) (by wram_simp [s₁])
      (by wram_simp [s₁, visSizeStart_zero]) (by wram_simp [s₁])
  exact ⟨y, (hs₁_ex.seq hy_ex).mono (by omega), hy_bk, hy_out,
    fun r hr => (hy_fr r hr).trans (by wram_simp [s₁])⟩

private theorem assignRankCode_spec (G : Graph) {w : ℕ} (S B R : ℕ)
    (hSB : S + G.n ≤ B) (hBR : B + G.n + 1 ≤ R) (hfit : Fits w (R + G.n + 1)) {x : Data 28}
    (hsz : ∀ c < G.n, x.mem (S + c) = visSCCSize G c)
    (hbk : ∀ s ≤ G.n, x.mem (B + s) = visSizeStart G s)
    (hc0 : x.regs cZero = 0) (hc1 : x.regs cOne = 1) (hNv : x.regs nVerts = G.n)
    (hS : x.regs rSizeB = S) (hB : x.regs rBucketB = B) (hR : x.regs rRankB = R) :
    ∃ y, ExecWithin w assignRankCode x y (12 * G.n + 3) ∧
      (∀ c < G.n, 0 < visSCCSize G c → y.mem (R + c) = visSCCRank G c) ∧
      (∀ a, ¬ ((B ≤ a ∧ a < B + G.n + 1) ∨ (R ≤ a ∧ a < R + G.n)) → y.mem a = x.mem a) ∧
      (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r) := by
  let s₁ := x.set iReg 0
  have hs₁_ex : ExecWithin (B := .standard) w (ram[ iReg ← cZero ]) x s₁ 1 := by
    wram_exec [hc0]
  obtain ⟨y, hy_ex, hy_rk, hy_out, hy_fr⟩ :=
    assignRankLoop_spec G S B R hSB hBR hfit G.n 0 s₁ (by omega)
      hsz (fun s hs => by simpa [s₁] using hbk s hs) (fun _ hc => by omega)
      (by wram_simp [s₁, hc0]) (by wram_simp [s₁, hc1]) (by wram_simp [s₁, hNv])
      (by wram_simp [s₁, hS]) (by wram_simp [s₁, hB]) (by wram_simp [s₁, hR]) (by wram_simp [s₁])
  exact ⟨y, (hs₁_ex.seq hy_ex).mono (by omega), hy_rk, hy_out,
    fun r hr => (hy_fr r hr).trans (by wram_simp [s₁])⟩

private theorem fillVertexLayoutCode_spec (G : Graph) {w : ℕ} (C S R OO OS : ℕ)
    (hCS : C + G.n ≤ S) (hSR : S + G.n ≤ R) (hROO : R + G.n ≤ OO) (hOOOS : OO + G.n ≤ OS)
    (hfit : Fits w (OS + G.n + 1)) {x : Data 28}
    (hcomp : ∀ u : Fin G.n, x.mem (C + u.val) = visCompIdx G u)
    (hsz : ∀ c < G.n, x.mem (S + c) = visSCCSize G c)
    (hrk : ∀ c < G.n, 0 < visSCCSize G c → x.mem (R + c) = visSCCRank G c)
    (hc0 : x.regs cZero = 0) (hc1 : x.regs cOne = 1) (hNv : x.regs nVerts = G.n)
    (hC : x.regs compB = C) (hS : x.regs rSizeB = S) (hR : x.regs rRankB = R)
    (hOO : x.regs rOutOuterB = OO) (hOS : x.regs rOutSizeB = OS) :
    ∃ y, ExecWithin w fillVertexLayoutCode x y (13 * G.n + 3) ∧
      (∀ u : Fin G.n, y.mem (OO + u.val) = visOuterIdx G u) ∧
      (∀ u : Fin G.n, y.mem (OS + u.val) = visCompSize G u) ∧
      (∀ a, ¬ ((OO ≤ a ∧ a < OO + G.n) ∨ (OS ≤ a ∧ a < OS + G.n)) → y.mem a = x.mem a) ∧
      (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r) := by
  let s₁ := x.set iReg 0
  have hs₁_ex : ExecWithin (B := .standard) w (ram[ iReg ← cZero ]) x s₁ 1 := by
    wram_exec [hc0]
  obtain ⟨y, hy_ex, hy_oo, hy_os, hy_out, hy_fr⟩ :=
    fillVertexLayoutLoop_spec G C S R OO OS hCS hSR hROO hOOOS hfit G.n 0 s₁ (by omega)
      hcomp hsz hrk (fun _ hu => by omega) (fun _ hu => by omega)
      (by wram_simp [s₁, hc1]) (by wram_simp [s₁, hNv]) (by wram_simp [s₁, hC])
      (by wram_simp [s₁, hS]) (by wram_simp [s₁, hR]) (by wram_simp [s₁, hOO])
      (by wram_simp [s₁, hOS]) (by wram_simp [s₁])
  exact ⟨y, (hs₁_ex.seq hy_ex).mono (by omega), hy_oo, hy_os, hy_out,
    fun r hr => (hy_fr r hr).trans (by wram_simp [s₁])⟩

private theorem edgeLayoutCode_spec (G : Graph) {w : ℕ} (O E SN SH MU : ℕ)
    (hOE : O + G.n + 1 ≤ E) (hESN : E + G.m ≤ SN) (hSNSH : SN + G.n ≤ SH) (hSHMU : SH + G.m ≤ MU)
    (hfit : Fits w (MU + G.m + 1)) {x : Data 28}
    (hcsr : CSRAt G.adj O E x.mem)
    (hc0 : x.regs cZero = 0) (hc1 : x.regs cOne = 1) (hNv : x.regs nVerts = G.n)
    (hO : x.regs offB = O) (hE : x.regs edgeB = E) (hSN : x.regs rSeenB = SN)
    (hSH : x.regs rOutShiftB = SH) (hMU : x.regs rOutMultB = MU) :
    ∃ y, ExecWithin w edgeLayoutCode x y (20 * G.n + 27 * G.m + 7) ∧
      (∀ (u : Fin G.n) j (hj : j < (G.adj u).length),
        y.mem (SH + (csrOffset G.adj u.val + j)) = visEdgeShift G u j hj ∧
        y.mem (MU + (csrOffset G.adj u.val + j)) = visEdgeMult G u j hj) ∧
      (∀ a, ¬ ((SN ≤ a ∧ a < SN + G.n) ∨ (SH ≤ a ∧ a < SH + G.m) ∨
        (MU ≤ a ∧ a < MU + G.m)) → y.mem a = x.mem a) ∧
      (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r) := by
  obtain ⟨s₁, hs₁_ex, hs₁_zero, hs₁_out, hs₁_fr⟩ :=
    zeroBlockCode_spec rSeenB (by decide) SN G.n (hfit.of_le (by omega)) hc0 hc1 hSN hNv
  let s₂ := s₁.set iReg 0
  have hs₂_ex : ExecWithin (B := .standard) w (ram[ iReg ← cZero ]) s₁ s₂ 1 := by
    wram_exec [(hs₁_fr cZero (by decide)).trans hc0]
  have hs₂_csr : CSRAt G.adj O E s₂.mem := by
    refine ⟨fun v hv => (hs₁_out _ (by omega)).trans (hcsr.1 v hv), fun v j hj' => ?_⟩
    have hj_lt := csrOffset_add_lt_m G v hj'
    exact (hs₁_out _ (by omega)).trans (hcsr.2 v j hj')
  obtain ⟨y, hy_ex, hy_edge, hy_out, hy_fr⟩ :=
    edgeLayoutLoop_spec G O E SN SH MU hOE hESN hSNSH hSHMU hfit G.n 0 s₂ (by omega) hs₂_csr
      (fun v => hs₁_zero v.val v.isLt) (fun _ hu => by omega)
      (by wram_simp [s₂, hs₁_fr, hc0]) (by wram_simp [s₂, hs₁_fr, hc1])
      (by wram_simp [s₂, hs₁_fr, hNv]) (by wram_simp [s₂, hs₁_fr, hO])
      (by wram_simp [s₂, hs₁_fr, hE]) (by wram_simp [s₂, hs₁_fr, hSN])
      (by wram_simp [s₂, hs₁_fr, hSH]) (by wram_simp [s₂, hs₁_fr, hMU]) (by wram_simp [s₂])
  exact ⟨y, (hs₁_ex.seq (hs₂_ex.seq hy_ex)).mono
      (by simp only [csrOffset_zero, Nat.sub_zero]; omega),
    hy_edge, fun a ha => (hy_out a ha).trans (hs₁_out a (by omega)),
    fun r hr => (hy_fr r hr).trans (by wram_simp [s₂, hs₁_fr r hr])⟩

private theorem outputList_visualizationWords_eq (G : Graph) (H : ℕ) (mem : ℕ → ℕ)
    (hhdr : mem H = 3 * G.n + 2 * G.m)
    (hoo : ∀ u : Fin G.n, mem (H + 1 + u.val) = visOuterIdx G u)
    (hoi : ∀ u : Fin G.n, mem (H + 1 + G.n + u.val) = visLocalIdx G u)
    (hos : ∀ u : Fin G.n, mem (H + 1 + 2 * G.n + u.val) = visCompSize G u)
    (hedge : ∀ (u : Fin G.n) j (hj : j < (G.adj u).length),
      mem (H + 1 + 3 * G.n + (csrOffset G.adj u.val + j)) = visEdgeShift G u j hj ∧
      mem (H + 1 + 3 * G.n + G.m + (csrOffset G.adj u.val + j)) = visEdgeMult G u j hj) :
    outputList mem H = visualizationWords G := by
  rw [outputList_eq_iff]
  refine ⟨by rw [hhdr, length_visualizationWords], fun i => ?_⟩
  change mem (H + 1 + i.val) = (visualizationWords G)[i.val]
  have hi_lt : i.val < 3 * G.n + 2 * G.m := by
    simpa [length_visualizationWords] using i.isLt
  by_cases h1 : i.val < G.n
  · exact (hoo ⟨i.val, h1⟩).trans (getElem_visualizationWords_outer G ⟨i.val, h1⟩).symm
  · by_cases h2 : i.val < 2 * G.n
    · let u : Fin G.n := ⟨i.val - G.n, by omega⟩
      have hi_eq : i.val = G.n + u.val := by simp [u]; omega
      rw [show H + 1 + i.val = H + 1 + G.n + u.val by omega, hoi u]
      have hget := getElem_visualizationWords_inner G u
      simpa only [← hi_eq] using hget.symm
    · by_cases h3 : i.val < 3 * G.n
      · let u : Fin G.n := ⟨i.val - 2 * G.n, by omega⟩
        have hi_eq : i.val = 2 * G.n + u.val := by simp [u]; omega
        rw [show H + 1 + i.val = H + 1 + 2 * G.n + u.val by omega, hos u]
        have hget := getElem_visualizationWords_size G u
        simpa only [← hi_eq] using hget.symm
      · have hex_edge : ∀ e < G.m, ∃ (u : Fin G.n) (k : ℕ) (hk : k < (G.adj u).length),
            csrOffset G.adj u.val + k = e := by
          intro e he
          have hex_u : ∃ u ≤ G.n, e < csrOffset G.adj u := ⟨G.n, le_rfl, he⟩
          set u1 := Nat.find hex_u
          have hu1_spec : u1 ≤ G.n ∧ e < csrOffset G.adj u1 := Nat.find_spec hex_u
          have hu1_pos : 0 < u1 := by
            by_contra h0
            have hu0 : u1 = 0 := by omega
            have hlt := hu1_spec.2
            rw [hu0, csrOffset_zero] at hlt
            omega
          let u : Fin G.n := ⟨u1 - 1, by omega⟩
          have hu_val : u.val = u1 - 1 := rfl
          have hle_u : csrOffset G.adj u.val ≤ e := by
            rw [hu_val]
            by_contra hgt
            exact Nat.find_min hex_u (m := u1 - 1) (by omega) ⟨by omega, by omega⟩
          have hsucc_u : csrOffset G.adj (u.val + 1) = csrOffset G.adj u.val + (G.adj u).length :=
            csrOffset_succ G.adj u.isLt
          have hlt_u1 : e < csrOffset G.adj (u.val + 1) := by
            have : u.val + 1 = u1 := by omega
            rw [this]; exact hu1_spec.2
          exact ⟨u, e - csrOffset G.adj u.val, by omega, by omega⟩
        by_cases h4 : i.val < 3 * G.n + G.m
        · obtain ⟨u, k, hk, huk⟩ := hex_edge (i.val - 3 * G.n) (by omega)
          have hi_eq : i.val = 3 * G.n + (csrOffset G.adj u.val + k) := by omega
          rw [show H + 1 + i.val = H + 1 + 3 * G.n + (csrOffset G.adj u.val + k) by omega,
            (hedge u k hk).1]
          have hget := getElem_visualizationWords_shift G u hk
          simpa only [← hi_eq] using hget.symm
        · obtain ⟨u, k, hk, huk⟩ := hex_edge (i.val - (3 * G.n + G.m)) (by omega)
          have hi_eq : i.val = 3 * G.n + G.m + (csrOffset G.adj u.val + k) := by omega
          rw [show H + 1 + i.val = H + 1 + 3 * G.n + G.m + (csrOffset G.adj u.val + k) by omega,
            (hedge u k hk).2]
          have hget := getElem_visualizationWords_mult G u hk
          simpa only [← hi_eq] using hget.symm

private theorem visSortSCCsCode_spec (G : Graph) {w : ℕ} (C : ℕ)
    (hC_ge : 4 + G.n + G.m ≤ C) (hfit_top : Fits w (C + 9 * G.n + 2 * G.m + 5)) {s₁ : Data 28}
    (hs₁_comp : ∀ u : Fin G.n, s₁.mem (C + u.val) = visCompIdx G u)
    (hs₁_csr : CSRAt G.adj 3 (4 + G.n) s₁.mem)
    (hc0 : s₁.regs cZero = 0) (hc1 : s₁.regs cOne = 1) (hc3 : s₁.regs cThree = 3)
    (hNv : s₁.regs nVerts = G.n) (hMa : s₁.regs rMArcs = G.m) (hC : s₁.regs compB = C) :
    ∃ s₆, ExecWithin w
        (visLayoutSetupCode.seq
          (countLocalCode.seq
            (bucketCountCode.seq
              (bucketPrefixCode.seq assignRankCode))))
        s₁ s₆ (48 * G.n + 45) ∧
      (∀ u : Fin G.n, s₆.mem (C + u.val) = visCompIdx G u) ∧
      (∀ c < G.n, s₆.mem (C + G.n + c) = visSCCSize G c) ∧
      (∀ c < G.n, 0 < visSCCSize G c → s₆.mem (C + 3 * G.n + 1 + c) = visSCCRank G c) ∧
      (∀ u : Fin G.n, s₆.mem (C + 6 * G.n + 2 + u.val) = visLocalIdx G u) ∧
      CSRAt G.adj 3 (4 + G.n) s₆.mem ∧
      VisLayoutRegs G C s₆ := by
  obtain ⟨s₂, hs₂_ex, hs₂_mem, hr₂⟩ :=
    visLayoutSetupCode_spec G C hfit_top hc0 hc1 hc3 hNv hMa hC
  obtain ⟨s₃, hs₃_ex, hs₃_sz, hs₃_loc, hs₃_out, hs₃_fr⟩ :=
    countLocalCode_spec G C (C + G.n) (C + 6 * G.n + 2) (by omega) (by omega)
      (hfit_top.of_le (by omega)) (fun u => hs₂_mem ▸ hs₁_comp u)
      hr₂.hc0 hr₂.hc1 hr₂.hNv hr₂.hC hr₂.hS hr₂.hOI
  have hr₃ := hr₂.of_frame hs₃_fr
  obtain ⟨s₄, hs₄_ex, hs₄_bk, hs₄_out, hs₄_fr⟩ :=
    bucketCountCode_spec G (C + G.n) (C + 2 * G.n) (by omega) (hfit_top.of_le (by omega)) hs₃_sz
      hr₃.hc0 hr₃.hc1 hr₃.hNv hr₃.hS hr₃.hB
  have hr₄ := hr₃.of_frame hs₄_fr
  obtain ⟨s₅, hs₅_ex, hs₅_bk, hs₅_out, hs₅_fr⟩ :=
    bucketPrefixCode_spec G (C + 2 * G.n) (hfit_top.of_le (by omega)) hs₄_bk
      hr₄.hc0 hr₄.hc1 hr₄.hNv hr₄.hB
  have hr₅ := hr₄.of_frame hs₅_fr
  obtain ⟨s₆, hs₆_ex, hs₆_rk, hs₆_out, hs₆_fr⟩ :=
    assignRankCode_spec G (C + G.n) (C + 2 * G.n) (C + 3 * G.n + 1) (by omega) (by omega)
      (hfit_top.of_le (by omega))
      (fun c hc => (hs₅_out _ (by omega)).trans ((hs₄_out _ (by omega)).trans (hs₃_sz c hc)))
      hs₅_bk hr₅.hc0 hr₅.hc1 hr₅.hNv hr₅.hS hr₅.hB hr₅.hR
  have hs₆_pres3 : ∀ a, ¬ (C + 2 * G.n ≤ a ∧ a < C + 4 * G.n + 1) →
      s₆.mem a = s₃.mem a := fun a ha =>
    (hs₆_out a (by omega)).trans ((hs₅_out a (by omega)).trans (hs₄_out a (by omega)))
  have hs₆_csr : CSRAt G.adj 3 (4 + G.n) s₆.mem := by
    have hlow : ∀ a < C, s₆.mem a = s₁.mem a := fun a ha =>
      (hs₆_pres3 a (by omega)).trans ((hs₃_out a (by omega)).trans (congrFun hs₂_mem a))
    refine ⟨fun v hv => (hlow _ (by omega)).trans (hs₁_csr.1 v hv), fun v j hj' => ?_⟩
    have hj_lt := csrOffset_add_lt_m G v hj'
    exact (hlow _ (by omega)).trans (hs₁_csr.2 v j hj')
  have hs₆_total : ExecWithin w _ s₁ s₆ (48 * G.n + 45) :=
    (hs₂_ex.seq (hs₃_ex.seq (hs₄_ex.seq (hs₅_ex.seq hs₆_ex)))).mono (by omega)
  exact ⟨s₆, hs₆_total,
    fun u => (hs₆_pres3 _ (by have := u.isLt; omega)).trans
      ((hs₃_out _ (by have := u.isLt; omega)).trans (hs₂_mem ▸ hs₁_comp u)),
    fun c hc => (hs₆_pres3 _ (by omega)).trans (hs₃_sz c hc),
    hs₆_rk,
    fun u => (hs₆_pres3 _ (by have := u.isLt; omega)).trans (hs₃_loc u),
    hs₆_csr, hr₅.of_frame hs₆_fr⟩

private theorem visEmitOutputCode_spec (G : Graph) {w : ℕ} (C : ℕ)
    (hC_ge : 4 + G.n + G.m ≤ C) (hfit_top : Fits w (C + 9 * G.n + 2 * G.m + 5)) {s₆ : Data 28}
    (hs₆_comp : ∀ u : Fin G.n, s₆.mem (C + u.val) = visCompIdx G u)
    (hs₆_sz : ∀ c < G.n, s₆.mem (C + G.n + c) = visSCCSize G c)
    (hs₆_rk : ∀ c < G.n, 0 < visSCCSize G c → s₆.mem (C + 3 * G.n + 1 + c) = visSCCRank G c)
    (hs₆_loc : ∀ u : Fin G.n, s₆.mem (C + 6 * G.n + 2 + u.val) = visLocalIdx G u)
    (hs₆_csr : CSRAt G.adj 3 (4 + G.n) s₆.mem) (hr₆ : VisLayoutRegs G C s₆) :
    ∃ y, ExecWithin w
        (fillVertexLayoutCode.seq (edgeLayoutCode.seq writeHeaderCode))
        s₆ y (33 * G.n + 27 * G.m + 15) ∧
      outputList y.mem (y.regs outReg) = visualizationWords G ∧
      y.regs outReg = C + 5 * G.n + 1 := by
  obtain ⟨s₇, hs₇_ex, hs₇_oo, hs₇_os, hs₇_out, hs₇_fr⟩ :=
    fillVertexLayoutCode_spec G C (C + G.n) (C + 3 * G.n + 1) (C + 5 * G.n + 2) (C + 7 * G.n + 2)
      (by omega) (by omega) (by omega) (by omega) (hfit_top.of_le (by omega))
      hs₆_comp hs₆_sz hs₆_rk hr₆.hc0 hr₆.hc1 hr₆.hNv hr₆.hC hr₆.hS hr₆.hR hr₆.hOO hr₆.hOS
  have hr₇ := hr₆.of_frame hs₇_fr
  have hs₇_csr : CSRAt G.adj 3 (4 + G.n) s₇.mem := by
    refine ⟨fun v hv => (hs₇_out _ (by omega)).trans (hs₆_csr.1 v hv), fun v j hj' => ?_⟩
    have hj_lt := csrOffset_add_lt_m G v hj'
    exact (hs₇_out _ (by omega)).trans (hs₆_csr.2 v j hj')
  obtain ⟨s₈, hs₈_ex, hs₈_edge, hs₈_out, hs₈_fr⟩ :=
    edgeLayoutCode_spec G 3 (4 + G.n) (C + 4 * G.n + 1) (C + 8 * G.n + 2)
      (C + 8 * G.n + 2 + G.m) (by omega) (by omega) (by omega) (by omega)
      (hfit_top.of_le (by omega)) hs₇_csr
      hr₇.hc0 hr₇.hc1 hr₇.hNv hr₇.hO hr₇.hE hr₇.hSN hr₇.hSH hr₇.hMU
  have hr₈ := hr₇.of_frame hs₈_fr
  obtain ⟨y, hy_ex9, hy_out, hy_hdr, hy_pres⟩ :=
    writeHeaderCode_spec G (C + 5 * G.n + 1) (hfit_top.of_le (by omega))
      hr₈.hNv hr₈.hMa hr₈.hH
  have hy_ex : ExecWithin w _ s₆ y (33 * G.n + 27 * G.m + 15) :=
    (hs₇_ex.seq (hs₈_ex.seq hy_ex9)).mono (by omega)
  refine ⟨y, hy_ex, ?_, hy_out⟩
  rw [hy_out]
  refine outputList_visualizationWords_eq G (C + 5 * G.n + 1) y.mem hy_hdr
    (fun u => ?_) (fun u => ?_) (fun u => ?_) (fun u j hj => ?_)
  · rw [hy_pres _ (by omega), hs₈_out _ (by have := u.isLt; omega)]
    simpa only [show C + 5 * G.n + 1 + 1 + u.val = C + 5 * G.n + 2 + u.val by omega] using
      hs₇_oo u
  · rw [hy_pres _ (by omega), hs₈_out _ (by have := u.isLt; omega),
      hs₇_out _ (by have := u.isLt; omega)]
    simpa only [show C + 5 * G.n + 1 + 1 + G.n + u.val = C + 6 * G.n + 2 + u.val by omega] using
      hs₆_loc u
  · rw [hy_pres _ (by omega), hs₈_out _ (by have := u.isLt; omega)]
    simpa only [show C + 5 * G.n + 1 + 1 + 2 * G.n + u.val =
      C + 7 * G.n + 2 + u.val by omega] using hs₇_os u
  · have hj_lt := csrOffset_add_lt_m G u hj
    refine ⟨?_, ?_⟩
    · rw [hy_pres _ (by omega)]
      simpa only [show C + 5 * G.n + 1 + 1 + 3 * G.n + (csrOffset G.adj u.val + j) =
        C + 8 * G.n + 2 + (csrOffset G.adj u.val + j) by omega] using (hs₈_edge u j hj).1
    · rw [hy_pres _ (by omega)]
      simpa only [show C + 5 * G.n + 1 + 1 + 3 * G.n + G.m + (csrOffset G.adj u.val + j) =
        C + 8 * G.n + 2 + G.m + (csrOffset G.adj u.val + j) by omega] using (hs₈_edge u j hj).2

private theorem visPostSCCCode_spec (G : Graph) {w : ℕ} (C : ℕ)
    (hC_ge : 4 + G.n + G.m ≤ C) (hfit_top : Fits w (C + 9 * G.n + 2 * G.m + 5)) {s₁ : Data 28}
    (hs₁_comp : ∀ u : Fin G.n, s₁.mem (C + u.val) = visCompIdx G u)
    (hs₁_csr : CSRAt G.adj 3 (4 + G.n) s₁.mem)
    (hc0 : s₁.regs cZero = 0) (hc1 : s₁.regs cOne = 1) (hc3 : s₁.regs cThree = 3)
    (hNv : s₁.regs nVerts = G.n) (hMa : s₁.regs rMArcs = G.m) (hC : s₁.regs compB = C) :
    ∃ y, ExecWithin w
        (visLayoutSetupCode.seq
          (countLocalCode.seq
            (bucketCountCode.seq
              (bucketPrefixCode.seq
                (assignRankCode.seq
                  (fillVertexLayoutCode.seq
                    (edgeLayoutCode.seq writeHeaderCode)))))))
        s₁ y (81 * G.n + 27 * G.m + 60) ∧
      outputList y.mem (y.regs outReg) = visualizationWords G ∧
      y.regs outReg = C + 5 * G.n + 1 := by
  obtain ⟨s₆, hs₆_ex, hs₆_comp, hs₆_sz, hs₆_rk, hs₆_loc, hs₆_csr, hr₆⟩ :=
    visSortSCCsCode_spec G C hC_ge hfit_top hs₁_comp hs₁_csr hc0 hc1 hc3 hNv hMa hC
  obtain ⟨y, hy_emit, hy_out_list, hy_out⟩ :=
    visEmitOutputCode_spec G C hC_ge hfit_top hs₆_comp hs₆_sz hs₆_rk hs₆_loc hs₆_csr hr₆
  refine ⟨y, ?_, hy_out_list, hy_out⟩
  obtain ⟨n₆, hn₆, h₆⟩ := hs₆_ex
  obtain ⟨ny, hny, hy⟩ := hy_emit
  cases h₆ with
  | seq h2 hrest =>
    cases hrest with
    | seq h3 hrest =>
      cases hrest with
      | seq h4 hrest =>
        cases hrest with
        | seq h5 h6 =>
          exact ⟨_, by omega, h2.seq (h3.seq (h4.seq (h5.seq (h6.seq hy))))⟩

/-! ### End-to-end Word-RAM theorem and Lemma 1 (, `main.tex:385-388`) -/

/-- **End-to-end Word-RAM correctness and linear-time bound (`main.tex:351-388`):**
From the CSR input `G.encodeCSR`, `visualizationCode` computes `visualizationWords G` (size-ordered
outer-circle SCC indices, intra-SCC circular vertex slots, SCC sizes, and loop/parallel-edge shift
and multiplicity arrays) in at most `visTimeBound G - 1 = 400 * (G.n + G.m + 1) - 1` instructions
at every word width `w` with `Fits w (visWordBound G)`. -/
theorem visualizationCode_spec (G : Graph) {w : ℕ} (hfit : Fits w (visWordBound G)) :
    ∃ y, ExecWithin w visualizationCode (Data.init G.encodeCSR) y (visTimeBound G - 1) ∧
      outputList y.mem (y.regs outReg) = visualizationWords G ∧
      y.regs outReg + (visualizationWords G).length ≤ visWordBound G := by
  obtain ⟨s₀, hs₀_ex, hs₀_mem, hs₀_out, hs₀_n, hs₀_m, hs₀_r, hs₀_cur, hs₀_roff, hs₀_redge,
      hs₀_ord, hs₀_comp⟩ := visInitSetupCode_spec G hfit
  by_cases hn0 : G.n = 0
  · have hm0 : G.m = 0 := by simp [Graph.m, hn0]
    have hwords : visualizationWords G = [] :=
      List.eq_nil_of_length_eq_zero (by rw [length_visualizationWords, hn0, hm0])
    have hst : ExecWithin (B := .standard) w (ram[ *cZero ← cZero ]) s₀ (s₀.write 0 0) 1 := by
      wram_exec [hs₀_r.czero]
    refine ⟨s₀.write 0 0,
      (hs₀_ex.seq (hst.branch_pos (by rw [Cond.holds_eq, hs₀_n, hn0, hs₀_r.czero]))).mono
        (le_trans (by omega) (visTimeBound_ge_empty G)), ?_, ?_⟩
    · rw [show (s₀.write 0 0).regs outReg = 0 from hs₀_out, hwords, outputList_eq_iff]
      exact ⟨Data.write_mem_self _ _ _, Block.holdsList_nil _ _⟩
    · rw [show (s₀.write 0 0).regs outReg = 0 from hs₀_out, hwords, List.length_nil]
      exact Nat.zero_le _
  have hN : 0 < G.n := Nat.pos_of_ne_zero hn0
  have hncond : ¬ (Cond.eq nVerts cZero).Holds s₀ := by
    simpa only [Cond.holds_eq, hs₀_n, hs₀_r.czero] using hn0
  -- Stage 0.5: Copy CSR input to `[visWb G, visWb G + G.n + 1 + G.m)`.
  obtain ⟨s₀', hs₀'_ex, hs₀'_csr, hs₀'_low, hs₀'_fr⟩ :=
    copyCSRCode_spec G hfit hs₀_r.czero hs₀_r.cone hs₀_r.cthree hs₀_n hs₀_m hs₀_r.hoff
      (hs₀_mem ▸ G.csrAt_init)
  have hs₀'_r : DfsRegs (kOffAddr (visWb G)) (kEdgeAddr (visWb G) G.n)
      (kVisAddr (visWb G) G.n G.m) (kOrdAddr (visWb G) G.n G.m) (kStkAddr (visWb G) G.n G.m) s₀' :=
    ⟨(hs₀'_fr cZero (by decide)).trans hs₀_r.czero,
      (hs₀'_fr cOne (by decide)).trans hs₀_r.cone,
      (hs₀'_fr cThree (by decide)).trans hs₀_r.cthree,
      (hs₀'_fr offB (by decide)).trans hs₀_r.hoff,
      (hs₀'_fr edgeB (by decide)).trans hs₀_r.hedge,
      (hs₀'_fr visB (by decide)).trans hs₀_r.hvis,
      (hs₀'_fr finB (by decide)).trans hs₀_r.hfin,
      (hs₀'_fr stkB (by decide)).trans hs₀_r.hstk⟩
  -- Stage 1: Kosaraju linear-time SCCs via `Cslib.Algorithms.WordRAM.DFS.sccIndexCode`.
  have hfit_scc : Fits w (kTopAddr (visWb G) G.n G.m + G.m + 4) :=
    hfit.of_le (kTopAddr_visWb_le_visWordBound G)
  obtain ⟨s₁, hs₁_ex, hs₁_comp, hs₁_low, hs₁_fr⟩ :=
    sccIndexCode_spec hN G.adj (visWb G) G.m le_rfl hfit_scc hs₀'_r
      ((hs₀'_fr nVerts (by decide)).trans hs₀_n)
      ((hs₀'_fr curB (by decide)).trans hs₀_cur)
      ((hs₀'_fr revOffB (by decide)).trans hs₀_roff)
      ((hs₀'_fr revEdgeB (by decide)).trans hs₀_redge)
      ((hs₀'_fr ordB (by decide)).trans hs₀_ord)
      ((hs₀'_fr compB (by decide)).trans hs₀_comp) hs₀'_csr
  have hs₁_csr : CSRAt G.adj 3 (4 + G.n) s₁.mem := by
    have hlow : ∀ a < visWb G, s₁.mem a = (Data.init G.encodeCSR : Data 28).mem a := fun a ha =>
      (hs₁_low a ha).trans ((hs₀'_low a ha).trans (congrFun hs₀_mem a))
    refine ⟨fun u hu => (hlow _ (offAddr_lt_visWb G hu)).trans (G.csrAt_init.1 u hu),
      fun u k hk => ?_⟩
    have hk_lt := csrOffset_add_lt_m G u hk
    have h2 := G.csrAt_init.2 u k hk
    simp only [kEdgeAddr] at h2
    have haddr : 4 + G.n + csrOffset G.adj u.val + k =
        4 + G.n + (csrOffset G.adj u.val + k) := by omega
    exact (hlow _ (haddr ▸ edgeAddr_lt_visWb G hk_lt)).trans
      (by rwa [show 3 + G.n + 1 = 4 + G.n by omega] at h2)
  have hC_ge : 4 + G.n + G.m ≤ kCompAddr (visWb G) G.n G.m := kCompAddr_visWb_ge G
  have htop_le : kCompAddr (visWb G) G.n G.m + 9 * G.n + 2 * G.m + 5 ≤ visWordBound G :=
    kCompAddr_visWb_top_le_visWordBound G
  obtain ⟨y, hy_post, hy_out_list, hy_out⟩ :=
    visPostSCCCode_spec G (kCompAddr (visWb G) G.n G.m) hC_ge (hfit.of_le htop_le) hs₁_comp hs₁_csr
      ((hs₁_fr cZero (by decide) (by decide) (by decide) (by decide)).trans
        ((hs₀'_fr cZero (by decide)).trans hs₀_r.czero))
      ((hs₁_fr cOne (by decide) (by decide) (by decide) (by decide)).trans
        ((hs₀'_fr cOne (by decide)).trans hs₀_r.cone))
      ((hs₁_fr cThree (by decide) (by decide) (by decide) (by decide)).trans
        ((hs₀'_fr cThree (by decide)).trans hs₀_r.cthree))
      ((hs₁_fr nVerts (by decide) (by decide) (by decide) (by decide)).trans
        ((hs₀'_fr nVerts (by decide)).trans hs₀_n))
      ((hs₁_fr rMArcs (by decide) (by decide) (by decide) (by decide)).trans
        ((hs₀'_fr rMArcs (by decide)).trans hs₀_m))
      ((hs₁_fr compB (by decide) (by decide) (by decide) (by decide)).trans
        ((hs₀'_fr compB (by decide)).trans hs₀_comp))
  have hy_ex : ExecWithin w visualizationCode (Data.init G.encodeCSR) y (visTimeBound G - 1) := by
    have hinner := hs₀'_ex.seq (hs₁_ex.seq hy_post)
    exact (hs₀_ex.seq (hinner.branch_neg hncond)).mono (visTimeBound_ge_steps G)
  exact ⟨y, hy_ex, hy_out_list, by rw [hy_out, length_visualizationWords]; omega⟩

/-- **Lemma 1 (, `main.tex:385-388`):**
The time and space complexity of the Section 4 visualization algorithm is linear in the sum of
states and edges (`G.n + G.m`) of the transition graph of the automaton (complete or partial):
1. `visualizationProgram` computes `visualizationWords G` in at most `400 * (G.n + G.m + 1)`
   Word-RAM instructions (`ComputesListInTime`),
2. For every graph `G` and fitting word width `w`, the halting Word-RAM execution touches finite
   read and write memory footprints `R, W` each of cardinality at most `400 * (G.n + G.m + 1)`
   with output address and length bounded by `visWordBound G = 24 * (G.n + G.m + 1)`. -/
theorem lemma_1_visualization_linear_complexity :
    visualizationProgram.ComputesListInTime (fun _ G => G.encodeCSR)
      (fun G _ => visTimeBound G) (fun G w => Fits w (visWordBound G)) visualizationWords ∧
    (∀ (G : Graph) (w : ℕ), Fits w (visWordBound G) →
      ∃ t m v,
        Runs w visualizationProgram (.init G.encodeCSR) t m ∧
        step w visualizationProgram t = .halt v ∧
        outputList t.data.mem v = visualizationWords G ∧
        m + 1 ≤ visTimeBound G ∧
        v + (visualizationWords G).length ≤ visWordBound G ∧
        ∃ R W : Finset ℕ,
          R.card ≤ visTimeBound G ∧
          W.card ≤ visTimeBound G ∧
          Modifies W (Data.init G.encodeCSR : Data 28).mem t.data.mem) := by
  have htime : visualizationProgram.ComputesListInTime (fun _ G => G.encodeCSR)
      (fun G _ => visTimeBound G) (fun G w => Fits w (visWordBound G)) visualizationWords := by
    intro G w hfit _
    obtain ⟨y, ⟨steps, hsteps, hexec⟩, hylist, hyle⟩ := visualizationCode_spec G hfit
    have htb := visTimeBound_sub_one_add_one G
    exact ⟨steps + 1, hylist ▸ hexec.executesList outReg (by rw [hylist]; exact hfit.of_le hyle),
      by dsimp only; omega⟩
  refine ⟨htime, fun G w hfit => ?_⟩
  obtain ⟨y, ⟨steps, hsteps, hexec⟩, hylist, hv_le⟩ := visualizationCode_spec G hfit
  have htb := visTimeBound_sub_one_add_one G
  have hruns : Runs w visualizationProgram (.init G.encodeCSR)
      ⟨visualizationCode.size, y⟩ steps := by
    simpa only [Nat.zero_add, State.init] using
      hexec.runs (pc := 0) (p := visualizationProgram) (Program.Contains.self _).append_left
  have hhalt : step w visualizationProgram ⟨visualizationCode.size, y⟩ =
      .halt (y.regs outReg) :=
    step_halt (by simp [visualizationProgram, Code.program, Code.length_assemble])
  obtain ⟨R, W, hR, hW, hmod, _⟩ := hruns.exists_footprints
  exact ⟨⟨visualizationCode.size, y⟩, steps, y.regs outReg, hruns, hhalt, hylist,
    by omega, hv_le, R, W, by omega, by omega, hmod⟩

end Papers.arxiv_2011_05575
