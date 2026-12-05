module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Chalvidal, Emilie Chouzenoux,
   "Block Distributed Majorize-Minimize Memory Gradient Algorithm and its application to 3D
   image restoration", arXiv:2002.02328 (v1), https://arxiv.org/abs/2002.02328v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
public import Papers.arxiv_2002_02328.QuadraticMajorant

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Lyapunov Sufficient Decrease and Windowed Kurdyka–Łojasiewicz Convergence of `BD3MG`

This module formalizes the asynchronous Lyapunov decrease analysis and global finite-length
Kurdyka–Łojasiewicz (`KL`) convergence theory of the Block Distributed Majorize-Minimize Memory
Gradient (`BD3MG`) algorithm of Chalvidal and Chouzenoux (`arXiv:2002.02328v1`) under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2002_02328.BD3MGState`, `historyVec`, `inFlightGradSlot`,
  `masterBD3MGStateSeq`: augmented state space $\mathbb{R}^N \times (\mathbb{R}^N)^M$, $\tau$-step
  increment history window, and distributed in-flight worker block-gradient increment state.
- `Papers.arxiv_2002_02328.paperLatencyDelay_le_of_hasBoundedActiveUnionDelay`,
  `norm_sub_delayedReadVec_sq_le_mul_sum_historyVec`, `sum_norm_blockRestrict_sq_le`,
  `masterDispatchDelay`: bounded active-union latency, Cauchy–Schwarz delay-error bound,
  pairwise-disjoint block Parseval inequality, and causal worker dispatch delay.
- `Papers.arxiv_2002_02328.bd3mgLyapunov`, `bd3mgMasterBeta`,
  `masterState_bd3mgLyapunov_sufficient_decrease`: quadratic-augmented Lyapunov functional and
  one-step sufficient decrease under Assumption 3's $\mathcal{L}\sqrt{\tau} + \underline{\nu}$
  curvature bound (`HasMajorantCurvatureSqrt`) for arbitrary bounded worker latencies $\le \tau$.
- `Papers.arxiv_2002_02328.bd3mgLyapunovFDeriv`, `hasFDerivAt_bd3mgLyapunov`,
  `norm_fderiv_bd3mgLyapunov_le`, `contDiff_one_bd3mgLyapunov`, `isSubdiffKLFun_bd3mgLyapunov`,
  `exists_norm_gradient_le_window_sum`,
  `exists_norm_fderiv_bd3mgLyapunov_masterState_le_window_sum`: $C^1$ regularity, semialgebraic
  subdifferential `KL` property, and $(\tau + B + 1)$-windowed gradient bounds.
- `Papers.arxiv_2002_02328.masterState_bd3mg_summable_and_tendsto_stationary`,
  `masterState_bd3mg_summable_and_tendsto_stationary_of_coercive`: global finite-length summability
  $\sum_k \|x^{k+1} - x^k\| < \infty$ and convergence to a stationary point of $f$ for bounded or
  coercive distributed `MasterState` execution traces.

## Source correspondence

- `main.tex` (§2.4–§2.5, lines 247–380): latency model
  $\delta_{k,n}$ and delayed vector $x^{k,\delta_k}$, Assumptions 1–3, and Theorem 1.

## Formalization Notes

In `main.tex` (§2.5, Theorem 1, ,
lines 369–379):
- Assumption 1 does not assume coercivity of $f$ or boundedness of
  $(x^k)_{k \in \mathbb{N}}$ (`Bornology.IsBounded` or coercivity `Tendsto f (cobounded _) atTop`).
- Assumption 2 bounds active-union coverage $\bigcup_{i=k-\tau}^k \mathbb{S}_i$,
  which implies `paperLatencyDelay` $\le \tau$
  (`paperLatencyDelay_le_of_hasBoundedActiveUnionDelay`) but does not enforce essential cyclic
  actual updates (`HasEssentialCyclicBlocks`) or bound the returning worker's snapshot age
  `(state k).iter - (state k).dispatchIter (cSeq k) ≤ τ` (`masterDispatchDelay`).
- Assumption 3 bounds $\Gamma^k_c \preceq \overline{\nu} \mathrm{Id}$ rather than
  $\mathcal{A}_{(\mathcal{S}_{\mathrm{upd}}^k)}(x^{k,\delta_k}) \preceq \overline{\nu}\mathrm{Id}$
  (`HasMajorantCurvatureSqrt`). Pairwise disjointness of the $C$ in-flight worker blocks yields a
  block Parseval bound across unreturned gradient increments, establishing Theorem 1 under the
  paper's exact $(\mathcal{L}\sqrt{\tau} + \underline{\nu})\mathrm{Id} \preceq \Gamma^k_c$ lower
  curvature scaling without restricting how often fast workers update within $[k - \tau, k)$.
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix InnerProductSpace MatrixOrder Gradient NNReal

namespace Papers.arxiv_2002_02328

/-! ### 1. Augmented State Space, History Window, and In-Flight Worker Increments -/

section AugmentedState

variable {N C : ℕ}

/-- Augmented state space $\mathbb{R}^N \times (\mathbb{R}^N)^M$ pairing the current iterate
with $M$ auxiliary vectors in $\mathbb{R}^N$. -/
abbrev BD3MGState (N M : ℕ) : Type :=
  EuclideanSpace ℝ (Fin N) × (Fin M → EuclideanSpace ℝ (Fin N))

/-- Window of $\tau$ recent iterate increments $(x^{k - r} - x^{k - 1 - r})_{r < \tau}$,
zero-padded whenever $k \le r$. -/
def historyVec (x : ℕ → EuclideanSpace ℝ (Fin N)) (τ k : ℕ) :
    Fin τ → EuclideanSpace ℝ (Fin N) :=
  fun r ↦ if r.1 < k then x (k - r.1) - x (k - 1 - r.1) else 0

/-- Defining formula for `historyVec`. -/
theorem historyVec_def (x : ℕ → EuclideanSpace ℝ (Fin N)) (τ k : ℕ) :
    historyVec x τ k = fun r ↦ if r.1 < k then x (k - r.1) - x (k - 1 - r.1) else 0 := rfl

/-- At iteration $k = 0$, the increment history window vanishes identically. -/
@[simp, grind =] theorem historyVec_zero (x : ℕ → EuclideanSpace ℝ (Fin N)) (τ : ℕ) :
    historyVec x τ 0 = 0 := by ext r i; simp [historyVec_def]

/-- Slot `0` of `historyVec x τ (k + 1)` stores the most recent step `x (k + 1) - x k`. -/
theorem historyVec_succ_zero (x : ℕ → EuclideanSpace ℝ (Fin N)) {τ : ℕ} (k : ℕ) (h0 : 0 < τ) :
    historyVec x τ (k + 1) ⟨0, h0⟩ = x (k + 1) - x k := by
  rw [historyVec_def]; simp [Nat.zero_lt_succ k]

/-- Shifting rule: slot `s + 1` at step `k + 1` equals slot `s` at step `k` for all `k : ℕ`. -/
theorem historyVec_succ_succ (x : ℕ → EuclideanSpace ℝ (Fin N)) {τ : ℕ} (k s : ℕ)
    (hs : s + 1 < τ) :
    historyVec x τ (k + 1) ⟨s + 1, hs⟩ = historyVec x τ k ⟨s, Nat.lt_of_succ_lt hs⟩ := by
  simp only [historyVec_def]
  by_cases hsk : s < k
  · have hsk1 : s + 1 < k + 1 := Nat.succ_lt_succ hsk
    have hidx1 : k + 1 - (s + 1) = k - s := by omega
    have hidx2 : k - (s + 1) = k - 1 - s := by omega
    simp [hsk, hsk1, hidx1, hidx2]
  · have hsk1 : ¬ s + 1 < k + 1 := by omega
    simp [hsk, hsk1]

/-- In-flight block-gradient increment slot `v_{k, c, r} ∈ ℝ^N` for worker `c : Fin C` and lag
`r : Fin τ`: stores the embedded block-gradient increment of step `k - 1 - r` on
`(state k).blocks c` whenever `r < k` and `(state k).dispatchIter c ≤ k - 1 - r`, and `0`
otherwise. -/
noncomputable def inFlightGradSlot (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (state : ℕ → MasterState N C) (τ k : ℕ) (c : Fin C) (r : Fin τ) :
    EuclideanSpace ℝ (Fin N) :=
  if r.1 < k ∧ (state k).dispatchIter c ≤ k - 1 - r.1 then
    blockEmbed ((state k).blocks c)
      (blockGrad f ((state k).blocks c) (state (k - r.1)).x -
        blockGrad f ((state k).blocks c) (state (k - 1 - r.1)).x)
  else 0

/-- Defining formula for `inFlightGradSlot`. -/
theorem inFlightGradSlot_def (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (state : ℕ → MasterState N C) (τ k : ℕ) (c : Fin C) (r : Fin τ) :
    inFlightGradSlot f state τ k c r =
      if r.1 < k ∧ (state k).dispatchIter c ≤ k - 1 - r.1 then
        blockEmbed ((state k).blocks c)
          (blockGrad f ((state k).blocks c) (state (k - r.1)).x -
            blockGrad f ((state k).blocks c) (state (k - 1 - r.1)).x)
      else 0 := rfl

/-- At iteration `k = 0`, every `inFlightGradSlot` vanishes. -/
@[simp, grind =] theorem inFlightGradSlot_zero (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (state : ℕ → MasterState N C) (τ : ℕ) (c : Fin C) (r : Fin τ) :
    inFlightGradSlot f state τ 0 c r = 0 := by
  simp [inFlightGradSlot_def]

/-- Augmented `BD3MG` state trajectory in `BD3MGState N (C * τ)` pairing `(state k).x` with all
`C * τ` in-flight worker block-gradient increment slots indexed via `finProdFinEquiv`. -/
noncomputable def masterBD3MGStateSeq (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (state : ℕ → MasterState N C) (τ k : ℕ) : BD3MGState N (C * τ) :=
  ((state k).x, fun m ↦
    inFlightGradSlot f state τ k (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2)

/-- Defining formula for `masterBD3MGStateSeq`. -/
theorem masterBD3MGStateSeq_def (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (state : ℕ → MasterState N C) (τ k : ℕ) :
    masterBD3MGStateSeq f state τ k =
      ((state k).x, fun m ↦
        inFlightGradSlot f state τ k (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2) := rfl

/-- First component of `masterBD3MGStateSeq`. -/
@[simp, grind =] theorem masterBD3MGStateSeq_fst (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (state : ℕ → MasterState N C) (τ k : ℕ) :
    (masterBD3MGStateSeq f state τ k).1 = (state k).x := rfl

/-- Second component of `masterBD3MGStateSeq` at `m : Fin (C * τ)`. -/
@[simp, grind =] theorem masterBD3MGStateSeq_snd (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (state : ℕ → MasterState N C) (τ k : ℕ) (m : Fin (C * τ)) :
    (masterBD3MGStateSeq f state τ k).2 m =
      inFlightGradSlot f state τ k (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2 := rfl

end AugmentedState

/-! ### 2. Latency Bounds, Block Parseval Inequality, and Master Dispatch Delay -/

section DelayBounds

variable {N C : ℕ}

/-- Bounded active-union coverage over `[k - τ, k]` implies `paperLatencyDelay` never exceeds `τ`.
-/
theorem paperLatencyDelay_le_of_hasBoundedActiveUnionDelay {S_union : ℕ → Finset (Fin N)}
    {τ : ℕ} (hdelay : HasBoundedActiveUnionDelay S_union τ) (k : ℕ) (n : Fin N) :
    paperLatencyDelay S_union k n ≤ τ := by
  obtain ⟨j, hjIcc, hjn⟩ := Finset.mem_biUnion.mp
    (hasBoundedActiveUnionDelay_iff.mp hdelay k (Finset.mem_univ n))
  rw [Finset.mem_Icc] at hjIcc
  let s := (Finset.range (k + 1)).filter (fun k' ↦ n ∈ S_union k')
  have hj_mem : j ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjIcc.2), hjn⟩
  obtain ⟨m, hm⟩ := Finset.max_of_mem hj_mem
  have hjm : j ≤ m := WithBot.coe_le_coe.mp (hm ▸ Finset.le_max hj_mem)
  rw [paperLatencyDelay_def]
  change (match s.max with | (k' : ℕ) => k - k' | ⊥ => k) ≤ τ
  rw [hm]; dsimp only; omega

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s 1 a

private lemma coord_sub_delayedReadVec_eq_sum_historyVec (x : ℕ → EuclideanSpace ℝ (Fin N))
    {δ : ℕ → Fin N → ℕ} {τ k : ℕ} (n : Fin N) (hδk : δ k n ≤ k) (hδτ : δ k n ≤ τ) :
    (x k - delayedReadVec x δ k).ofLp n =
      ∑ r ∈ Finset.univ.filter (fun r : Fin τ ↦ r.1 < δ k n), (historyVec x τ k r).ofLp n := by
  have htel : ∀ d ≤ k, (x k).ofLp n - (x (k - d)).ofLp n =
      ∑ i ∈ Finset.range d, ((x (k - i)).ofLp n - (x (k - (i + 1))).ofLp n) := by
    intro d; induction d with
    | zero => intro _; simp
    | succ d ih => intro hdk; rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hdk)]; ring
  have hbij : ∑ r ∈ Finset.univ.filter (fun r : Fin τ ↦ r.1 < δ k n),
      (historyVec x τ k r).ofLp n =
      ∑ i ∈ Finset.range (δ k n), ((x (k - i)).ofLp n - (x (k - (i + 1))).ofLp n) := by
    refine Finset.sum_bij (fun (r : Fin τ) _ ↦ r.1)
      (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
      (fun _ _ _ _ heq ↦ Fin.ext heq)
      (fun i hi ↦ ⟨⟨i, (Finset.mem_range.mp hi).trans_le hδτ⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩) fun r hr ↦ ?_
    have hrk : r.1 < k := (Finset.mem_filter.mp hr).2.trans_le hδk
    have hidx : k - 1 - r.1 = k - (r.1 + 1) := by omega
    simp [historyVec_def, hrk, hidx]
  rw [PiLp.sub_apply, delayedReadVec_ofLp, htel (δ k n) hδk, hbij]

/-- **Cauchy–Schwarz delay-error bound**: whenever `δ k n ≤ k` and `δ k n ≤ τ`,
`‖x k - delayedReadVec x δ k‖ ^ 2 ≤ τ * ∑ r : Fin τ, ‖historyVec x τ k r‖ ^ 2`. -/
theorem norm_sub_delayedReadVec_sq_le_mul_sum_historyVec (x : ℕ → EuclideanSpace ℝ (Fin N))
    {δ : ℕ → Fin N → ℕ} {τ : ℕ} (hδk : ∀ k n, δ k n ≤ k) (hδτ : ∀ k n, δ k n ≤ τ) (k : ℕ) :
    ‖x k - delayedReadVec x δ k‖ ^ 2 ≤ (τ : ℝ) * ∑ r : Fin τ, ‖historyVec x τ k r‖ ^ 2 := by
  have hcoord : ∀ n : Fin N, ‖(x k - delayedReadVec x δ k).ofLp n‖ ^ 2 ≤
      (τ : ℝ) * ∑ r : Fin τ, ‖(historyVec x τ k r).ofLp n‖ ^ 2 := fun n ↦ by
    let F := Finset.univ.filter (fun r : Fin τ ↦ r.1 < δ k n)
    have hcard : (F.card : ℝ) ≤ (τ : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    rw [Real.norm_eq_abs, sq_abs,
      coord_sub_delayedReadVec_eq_sum_historyVec x n (hδk k n) (hδτ k n)]
    calc (∑ r ∈ F, (historyVec x τ k r).ofLp n) ^ 2
        ≤ (F.card : ℝ) * ∑ r ∈ F, ((historyVec x τ k r).ofLp n) ^ 2 :=
          sq_sum_le_card_mul_sum_sq F _
      _ ≤ (τ : ℝ) * ∑ r ∈ F, ((historyVec x τ k r).ofLp n) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ ≤ (τ : ℝ) * ∑ r : Fin τ, ‖(historyVec x τ k r).ofLp n‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg τ)
          refine (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq ?_
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  calc ‖x k - delayedReadVec x δ k‖ ^ 2
      = ∑ n : Fin N, ‖(x k - delayedReadVec x δ k).ofLp n‖ ^ 2 := EuclideanSpace.norm_sq_eq _
    _ ≤ ∑ n : Fin N, (τ : ℝ) * ∑ r : Fin τ, ‖(historyVec x τ k r).ofLp n‖ ^ 2 :=
        Finset.sum_le_sum fun n _ ↦ hcoord n
    _ = (τ : ℝ) * ∑ r : Fin τ, ∑ n : Fin N, ‖(historyVec x τ k r).ofLp n‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (τ : ℝ) * ∑ r : Fin τ, ‖historyVec x τ k r‖ ^ 2 := congrArg ((τ : ℝ) * ·)
        (Finset.sum_congr rfl fun r _ ↦ (EuclideanSpace.norm_sq_eq (historyVec x τ k r)).symm)

/-- **Block Parseval inequality**: for any pairwise-disjoint block family
`blocks : Fin C → Finset (Fin N)` and any `g : EuclideanSpace ℝ (Fin N)`,
`∑ c : Fin C, ‖blockRestrict (blocks c) g‖ ^ 2 ≤ ‖g‖ ^ 2`. -/
theorem sum_norm_blockRestrict_sq_le {blocks : Fin C → Finset (Fin N)}
    (hdisj : PairwiseDisjointBlocks blocks) (g : EuclideanSpace ℝ (Fin N)) :
    ∑ c : Fin C, ‖blockRestrict (blocks c) g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
  have hterm : ∀ c : Fin C,
      ‖blockRestrict (blocks c) g‖ ^ 2 = ∑ n ∈ blocks c, ‖g.ofLp n‖ ^ 2 := fun c ↦
    (EuclideanSpace.norm_sq_eq (blockRestrict (blocks c) g)).trans
      (Finset.sum_coe_sort (blocks c) fun n ↦ ‖g.ofLp n‖ ^ 2)
  have hdisj_on : ((Finset.univ : Finset (Fin C)) : Set (Fin C)).PairwiseDisjoint blocks :=
    fun _ _ _ _ hne ↦ pairwiseDisjointBlocks_iff.mp hdisj hne
  calc ∑ c : Fin C, ‖blockRestrict (blocks c) g‖ ^ 2
      = ∑ c ∈ Finset.univ, ∑ n ∈ blocks c, ‖g.ofLp n‖ ^ 2 :=
        Finset.sum_congr rfl fun c _ ↦ hterm c
    _ = ∑ n ∈ Finset.univ.biUnion blocks, ‖g.ofLp n‖ ^ 2 :=
        (Finset.sum_biUnion hdisj_on).symm
    _ ≤ ∑ n : Fin N, ‖g.ofLp n‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    _ = ‖g‖ ^ 2 := (EuclideanSpace.norm_sq_eq g).symm

/-- Effective coordinate read-delay sequence induced by a `MasterState` execution trace and
returning-worker schedule `cSeq`: zero on `(state k).blocks (cSeq k)` and equal to the worker
dispatch age `(state k).iter - (state k).dispatchIter (cSeq k)` elsewhere. -/
def masterDispatchDelay (state : ℕ → MasterState N C) (cSeq : ℕ → Fin C) (k : ℕ)
    (n : Fin N) : ℕ :=
  if n ∈ (state k).blocks (cSeq k) then 0 else (state k).iter - (state k).dispatchIter (cSeq k)

/-- Defining formula for `masterDispatchDelay`. -/
theorem masterDispatchDelay_def (state : ℕ → MasterState N C) (cSeq : ℕ → Fin C) (k : ℕ)
    (n : Fin N) :
    masterDispatchDelay state cSeq k n =
      if n ∈ (state k).blocks (cSeq k) then 0
      else (state k).iter - (state k).dispatchIter (cSeq k) := rfl

/-- Bounded worker dispatch age `(state k).iter - (state k).dispatchIter (cSeq k) ≤ τ` implies
`masterDispatchDelay state cSeq k n ≤ τ` for all `k` and `n`. -/
theorem masterDispatchDelay_le_of_sub_le {state : ℕ → MasterState N C} {cSeq : ℕ → Fin C}
    {τ : ℕ} (hlat : ∀ k, (state k).iter - (state k).dispatchIter (cSeq k) ≤ τ)
    (k : ℕ) (n : Fin N) :
    masterDispatchDelay state cSeq k n ≤ τ := by
  rw [masterDispatchDelay_def]; split_ifs
  · exact Nat.zero_le τ
  · exact hlat k

/-- Along any valid `MasterState` trace, the delayed read vector associated with
`masterDispatchDelay` coincides with `(state k).xSent (cSeq k)`. -/
theorem delayedReadVec_masterDispatchDelay {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ}
    {x0 : EuclideanSpace ℝ (Fin N)} {blocks0 : Fin C → Finset (Fin N)}
    (hdisj0 : PairwiseDisjointBlocks blocks0)
    {state : ℕ → MasterState N C} {cSeq : ℕ → Fin C} {SNext : ℕ → Finset (Fin N)}
    (hinit : state 0 = initMasterState x0 blocks0)
    (hstep : ∀ k, state (k + 1) = masterStep f A (state k) (cSeq k) (SNext k))
    (hS : ∀ k,
      SNext k ⊆ Finset.univ \ (activeUnion (state k).blocks \ (state k).blocks (cSeq k)))
    (k : ℕ) :
    delayedReadVec (fun m ↦ (state m).x) (masterDispatchDelay state cSeq) k =
      (state k).xSent (cSeq k) := by
  rcases masterState_booking_invariant hdisj0 hinit hstep hS k with ⟨hiter, _, hdisp, hbook⟩
  ext n; rw [delayedReadVec_ofLp, masterDispatchDelay_def]
  by_cases hn : n ∈ (state k).blocks (cSeq k)
  · simp only [hn, ↓reduceIte, Nat.sub_zero]
    simpa only [blockRestrict_ofLp] using
      (congr_fun (congrArg WithLp.ofLp (hbook (cSeq k))) ⟨n, hn⟩).symm
  · simp only [hn, ↓reduceIte, hiter]
    rw [Nat.sub_sub_self (hdisp (cSeq k)).1, (hdisp (cSeq k)).2]

private lemma isSubspaceBD3MGSequence_masterDispatchDelay {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ}
    {x0 : EuclideanSpace ℝ (Fin N)} {blocks0 : Fin C → Finset (Fin N)}
    (hdisj0 : PairwiseDisjointBlocks blocks0)
    {state : ℕ → MasterState N C} {cSeq : ℕ → Fin C} {SNext : ℕ → Finset (Fin N)}
    (hinit : state 0 = initMasterState x0 blocks0)
    (hstep : ∀ k, state (k + 1) = masterStep f A (state k) (cSeq k) (SNext k))
    (hS : ∀ k,
      SNext k ⊆ Finset.univ \ (activeUnion (state k).blocks \ (state k).blocks (cSeq k))) :
    IsSubspaceBD3MGSequence f A (fun k ↦ (state k).x) (fun k ↦ (state k).blocks (cSeq k))
      (masterDispatchDelay state cSeq)
      (fun k ↦ blockRestrict ((state k).blocks (cSeq k)) ((state k).memSent (cSeq k))) := by
  rw [isSubspaceBD3MGSequence_iff]
  refine ⟨fun k n ↦ ?_, fun k n hn ↦ ?_, fun k ↦ ?_⟩
  · rw [masterDispatchDelay_def]; split_ifs
    · exact Nat.zero_le k
    · rw [(masterState_booking_invariant hdisj0 hinit hstep hS k).1]; exact Nat.sub_le k _
  · rw [masterDispatchDelay_def, ite_eq_left_iff]; exact fun h ↦ absurd hn h
  · rw [delayedReadVec_masterDispatchDelay hdisj0 hinit hstep hS k, hstep k, masterStep_def]

end DelayBounds

/-! ### 3. Quadratic-Augmented Lyapunov Energy and One-Step Sufficient Decrease -/

section LyapunovDecrease

variable {N C M : ℕ}

/-- Quadratic-augmented `BD3MG` Lyapunov functional
$\Phi_\beta(x, u) = f(x) + \sum_{m=0}^{M-1} \frac{\beta}{2}\|u_m\|^2$. -/
noncomputable def bd3mgLyapunov (f : EuclideanSpace ℝ (Fin N) → ℝ) (β : ℝ)
    (z : BD3MGState N M) : ℝ :=
  f z.1 + ∑ m : Fin M, (β / 2) * ‖z.2 m‖ ^ 2

/-- Defining formula for `bd3mgLyapunov`. -/
theorem bd3mgLyapunov_def (f : EuclideanSpace ℝ (Fin N) → ℝ) (β : ℝ) (z : BD3MGState N M) :
    bd3mgLyapunov f β z = f z.1 + ∑ m : Fin M, (β / 2) * ‖z.2 m‖ ^ 2 := rfl

/-- When `0 ≤ β`, `bd3mgLyapunov f β z` dominates `f z.1`. -/
theorem le_bd3mgLyapunov (f : EuclideanSpace ℝ (Fin N) → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (z : BD3MGState N M) : f z.1 ≤ bd3mgLyapunov f β z := by
  rw [bd3mgLyapunov_def]
  have hnn : 0 ≤ ∑ m : Fin M, (β / 2) * ‖z.2 m‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (div_nonneg hβ zero_le_two) (sq_nonneg _)
  linarith

/-- At iteration `k = 0`, `bd3mgLyapunov` along `masterBD3MGStateSeq` equals `f (state 0).x`. -/
@[simp, grind =] theorem bd3mgLyapunov_masterBD3MGStateSeq_zero
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (state : ℕ → MasterState N C) (τ : ℕ) (β : ℝ) :
    bd3mgLyapunov f β (masterBD3MGStateSeq f state τ 0) = f (state 0).x := by
  simp [bd3mgLyapunov_def]

/-- In-flight block-gradient penalty weight $\beta_{\mathrm{master}} = \sqrt{\tau} / \mathcal{L}$
($0$ when $\tau = 0$). -/
noncomputable def bd3mgMasterBeta (L : ℝ) (τ : ℕ) : ℝ :=
  if τ = 0 then 0 else Real.sqrt τ / L

/-- Defining formula for `bd3mgMasterBeta`. -/
theorem bd3mgMasterBeta_def (L : ℝ) (τ : ℕ) :
    bd3mgMasterBeta L τ = if τ = 0 then 0 else Real.sqrt τ / L := rfl

/-- Nonnegativity of `bd3mgMasterBeta L τ` when `0 ≤ L`. -/
theorem bd3mgMasterBeta_nonneg {L : ℝ} (hL : 0 ≤ L) (τ : ℕ) : 0 ≤ bd3mgMasterBeta L τ := by
  rw [bd3mgMasterBeta_def]; split_ifs
  · exact le_rfl
  · exact div_nonneg (Real.sqrt_nonneg _) hL

private lemma f_succ_sub_le_blockGrad_of_gamma_lower {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin N)} {S_upd : ℕ → Finset (Fin N)}
    {δ : ℕ → Fin N → ℕ} {dMem : ∀ k, EuclideanSpace ℝ (S_upd k)} {cγ : ℝ}
    (hMaj : IsBlockQuadraticMajorant f A)
    (hSeq : IsSubspaceBD3MGSequence f A x S_upd δ dMem) {k : ℕ}
    (hγ : cγ • (1 : Matrix (S_upd k) (S_upd k) ℝ) ≤
      gammaMatrix A (S_upd k) (delayedReadVec x δ k) (x k)) :
    f (x (k + 1)) - f (x k) ≤
      ‖blockGrad f (S_upd k) (x k) - blockGrad f (S_upd k) (delayedReadVec x δ k)‖ *
        ‖x (k + 1) - x k‖ - cγ * ‖x (k + 1) - x k‖ ^ 2 := by
  rcases isSubspaceBD3MGSequence_iff.mp hSeq with ⟨_, _, hx_upd⟩
  let S := S_upd k; let xR := delayedReadVec x δ k
  let d' := bd3mgWorkerStep f S (A S xR) xR (dMem k)
  have hnorm_eq : ‖blockRestrict S (x (k + 1) - x k)‖ = ‖x (k + 1) - x k‖ := by
    have hstep_eq : x (k + 1) - x k = blockEmbed S d' := by rw [hx_upd k, blockUpdate_sub_self]
    rw [hstep_eq, blockRestrict_blockEmbed, norm_blockEmbed]
  have hbase := f_sub_le_inner_blockGrad_sub_energyQuad_gamma hMaj hSeq k
  have hinner_le :
      ⟪blockGrad f S (x k) - blockGrad f S xR, blockRestrict S (x (k + 1) - x k)⟫_ℝ ≤
        ‖blockGrad f S (x k) - blockGrad f S xR‖ * ‖x (k + 1) - x k‖ := by
    simpa only [hnorm_eq] using
      real_inner_le_norm (blockGrad f S (x k) - blockGrad f S xR)
        (blockRestrict S (x (k + 1) - x k))
  have hquad_nn := (Matrix.le_iff.mp hγ).energyQuad_nonneg (blockRestrict S (x (k + 1) - x k)).ofLp
  have hquad_sub : Matrix.energyQuad (gammaMatrix A S xR (x k) - cγ • 1)
      (blockRestrict S (x (k + 1) - x k)).ofLp =
      Matrix.energyQuad (gammaMatrix A S xR (x k)) (blockRestrict S (x (k + 1) - x k)).ofLp -
        cγ * ‖x (k + 1) - x k‖ ^ 2 := by
    rw [Matrix.energyQuad_apply, Matrix.sub_mulVec, dotProduct_sub, ← Matrix.energyQuad_apply,
      ← Matrix.energyQuad_apply, energyQuad_smul_one, hnorm_eq]
  linarith

private lemma inFlightGradSlot_sum_succ_sub_le {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ}
    {x0 : EuclideanSpace ℝ (Fin N)} {blocks0 : Fin C → Finset (Fin N)} {L : ℝ}
    (hf : IsSmoothSemialgebraicObjective f L) (hdisj0 : PairwiseDisjointBlocks blocks0)
    {state : ℕ → MasterState N C} {cSeq : ℕ → Fin C} {SNext : ℕ → Finset (Fin N)}
    (hinit : state 0 = initMasterState x0 blocks0)
    (hstep : ∀ k, state (k + 1) = masterStep f A (state k) (cSeq k) (SNext k))
    (hS : ∀ k,
      SNext k ⊆ Finset.univ \ (activeUnion (state k).blocks \ (state k).blocks (cSeq k)))
    (m k : ℕ) :
    (∑ p : Fin (C * (m + 1)), ‖(masterBD3MGStateSeq f state (m + 1) (k + 1)).2 p‖ ^ 2) -
      (∑ p : Fin (C * (m + 1)), ‖(masterBD3MGStateSeq f state (m + 1) k).2 p‖ ^ 2) ≤
      L ^ 2 * ‖(state (k + 1)).x - (state k).x‖ ^ 2 -
        ∑ r : Fin (m + 1), ‖inFlightGradSlot f state (m + 1) k (cSeq k) r‖ ^ 2 := by
  have hinv_k := masterState_booking_invariant hdisj0 hinit hstep hS k
  have hinv_succ := masterState_booking_invariant hdisj0 hinit hstep hS (k + 1)
  have hprod_eq : ∀ t : ℕ, ∑ p : Fin (C * (m + 1)),
      ‖(masterBD3MGStateSeq f state (m + 1) t).2 p‖ ^ 2 =
      ∑ c : Fin C, ∑ r : Fin (m + 1), ‖inFlightGradSlot f state (m + 1) t c r‖ ^ 2 := fun t ↦ by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [masterBD3MGStateSeq_snd, finProdFinEquiv.symm_apply_apply]
  rw [hprod_eq (k + 1), hprod_eq k]
  have hsplit_succ : ∑ c : Fin C, ∑ r : Fin (m + 1),
      ‖inFlightGradSlot f state (m + 1) (k + 1) c r‖ ^ 2 =
      (∑ c : Fin C, ‖inFlightGradSlot f state (m + 1) (k + 1) c 0‖ ^ 2) +
        ∑ c : Fin C, ∑ s : Fin m, ‖inFlightGradSlot f state (m + 1) (k + 1) c s.succ‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ Fin.sum_univ_succ _
  have hr0_le : ∑ c : Fin C, ‖inFlightGradSlot f state (m + 1) (k + 1) c 0‖ ^ 2 ≤
      L ^ 2 * ‖(state (k + 1)).x - (state k).x‖ ^ 2 := by
    have hslot0 : ∀ c : Fin C, ‖inFlightGradSlot f state (m + 1) (k + 1) c 0‖ ^ 2 ≤
        ‖blockRestrict ((state (k + 1)).blocks c)
          (gradient f (state (k + 1)).x - gradient f (state k).x)‖ ^ 2 := fun c ↦ by
      rw [inFlightGradSlot_def]; split_ifs
      · simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, norm_blockEmbed,
          blockGrad_def, ← blockRestrict_sub, le_rfl]
      · rw [norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
    have hlip := hf.norm_gradient_sub_le (state (k + 1)).x (state k).x
    have hL_nn : 0 ≤ L := hf.2.2.2.1.le
    calc ∑ c : Fin C, ‖inFlightGradSlot f state (m + 1) (k + 1) c 0‖ ^ 2
        ≤ ∑ c : Fin C, ‖blockRestrict ((state (k + 1)).blocks c)
            (gradient f (state (k + 1)).x - gradient f (state k).x)‖ ^ 2 :=
          Finset.sum_le_sum fun c _ ↦ hslot0 c
      _ ≤ ‖gradient f (state (k + 1)).x - gradient f (state k).x‖ ^ 2 :=
          sum_norm_blockRestrict_sq_le hinv_succ.2.1 _
      _ ≤ (L * ‖(state (k + 1)).x - (state k).x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hlip 2
      _ = L ^ 2 * ‖(state (k + 1)).x - (state k).x‖ ^ 2 := mul_pow _ _ 2
  have hshift_le : (∑ c : Fin C, ∑ s : Fin m,
      ‖inFlightGradSlot f state (m + 1) (k + 1) c s.succ‖ ^ 2) -
      (∑ c : Fin C, ∑ r : Fin (m + 1), ‖inFlightGradSlot f state (m + 1) k c r‖ ^ 2) ≤
      -∑ r : Fin (m + 1), ‖inFlightGradSlot f state (m + 1) k (cSeq k) r‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (cSeq k))]
    have hc_ret : (∑ s : Fin m, ‖inFlightGradSlot f state (m + 1) (k + 1) (cSeq k) s.succ‖ ^ 2) -
        ∑ r : Fin (m + 1), ‖inFlightGradSlot f state (m + 1) k (cSeq k) r‖ ^ 2 =
        -∑ r : Fin (m + 1), ‖inFlightGradSlot f state (m + 1) k (cSeq k) r‖ ^ 2 := by
      have hdisp_ret : (state (k + 1)).dispatchIter (cSeq k) = k + 1 := by
        rw [hstep k, masterStep_def]; simp [hinv_k.1]
      have hzero : ∀ s : Fin m, inFlightGradSlot f state (m + 1) (k + 1) (cSeq k) s.succ = 0 :=
        fun s ↦ by
          rw [inFlightGradSlot_def, hdisp_ret, Fin.val_succ]
          have hnot : ¬ (s.1 + 1 < k + 1 ∧ k + 1 ≤ k + 1 - 1 - (s.1 + 1)) := by omega
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
      simp [hzero]
    have hrest_nonpos : ∑ c ∈ Finset.univ.erase (cSeq k),
        ((∑ s : Fin m, ‖inFlightGradSlot f state (m + 1) (k + 1) c s.succ‖ ^ 2) -
          ∑ r : Fin (m + 1), ‖inFlightGradSlot f state (m + 1) k c r‖ ^ 2) ≤ 0 := by
      refine Finset.sum_nonpos fun c hc ↦ ?_
      have hne : c ≠ cSeq k := (Finset.mem_erase.mp hc).1
      have hblk_eq : (state (k + 1)).blocks c = (state k).blocks c := by
        rw [hstep k, masterStep_blocks, masterUpdateBlocks_of_ne _ _ hne]
      have hdisp_eq : (state (k + 1)).dispatchIter c = (state k).dispatchIter c := by
        rw [hstep k, masterStep_def]; simp [hne]
      have hslot_eq : ∀ s : Fin m, inFlightGradSlot f state (m + 1) (k + 1) c s.succ =
          inFlightGradSlot f state (m + 1) k c s.castSucc := fun s ↦ by
        have hcond : (s.succ.1 < k + 1 ∧ (state (k + 1)).dispatchIter c ≤ k + 1 - 1 - s.succ.1) ↔
            (s.castSucc.1 < k ∧ (state k).dispatchIter c ≤ k - 1 - s.castSucc.1) := by
          rw [hdisp_eq, Fin.val_succ, Fin.val_castSucc]; omega
        rw [inFlightGradSlot_def, inFlightGradSlot_def]
        by_cases hif : s.castSucc.1 < k ∧ (state k).dispatchIter c ≤ k - 1 - s.castSucc.1
        · have hif' := hcond.mpr hif
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hif' h, ite_eq_left_iff.mpr fun h ↦ absurd hif h]
          have hi1 : k + 1 - s.succ.1 = k - s.castSucc.1 := by
            rw [Fin.val_succ, Fin.val_castSucc]; omega
          have hi2 : k + 1 - 1 - s.succ.1 = k - 1 - s.castSucc.1 := by
            rw [Fin.val_succ, Fin.val_castSucc]; omega
          rw [hblk_eq, hi1, hi2]
        · have hif' : ¬ (s.succ.1 < k + 1 ∧
              (state (k + 1)).dispatchIter c ≤ k + 1 - 1 - s.succ.1) := fun h ↦ hif (hcond.mp h)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hif',
            ite_eq_right_iff.mpr fun h ↦ absurd h hif]
      rw [Fin.sum_univ_castSucc (f := fun r : Fin (m + 1) ↦
        ‖inFlightGradSlot f state (m + 1) k c r‖ ^ 2),
        Finset.sum_congr rfl fun s _ ↦ by rw [hslot_eq s]]
      linarith [sq_nonneg ‖inFlightGradSlot f state (m + 1) k c (Fin.last m)‖]
    linarith
  rw [hsplit_succ]; linarith

private lemma norm_blockGrad_sub_xSent_sq_le_mul_sum_inFlightGradSlot
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ}
    {x0 : EuclideanSpace ℝ (Fin N)} {blocks0 : Fin C → Finset (Fin N)}
    (hdisj0 : PairwiseDisjointBlocks blocks0)
    {state : ℕ → MasterState N C} {cSeq : ℕ → Fin C} {SNext : ℕ → Finset (Fin N)}
    (hinit : state 0 = initMasterState x0 blocks0)
    (hstep : ∀ k, state (k + 1) = masterStep f A (state k) (cSeq k) (SNext k))
    (hS : ∀ k,
      SNext k ⊆ Finset.univ \ (activeUnion (state k).blocks \ (state k).blocks (cSeq k)))
    {τ k : ℕ} (hlat_k : (state k).iter - (state k).dispatchIter (cSeq k) ≤ τ) :
    ‖blockGrad f ((state k).blocks (cSeq k)) (state k).x -
        blockGrad f ((state k).blocks (cSeq k)) ((state k).xSent (cSeq k))‖ ^ 2 ≤
      (τ : ℝ) * ∑ r : Fin τ, ‖inFlightGradSlot f state τ k (cSeq k) r‖ ^ 2 := by
  rcases masterState_booking_invariant hdisj0 hinit hstep hS k with ⟨hiter, _, hdisp, _⟩
  let c₀ := cSeq k; let S := (state k).blocks c₀; let j₀ := (state k).dispatchIter c₀
  have hj₀_le : j₀ ≤ k := hdisp c₀ |>.1
  have hkj₀_τ : k - j₀ ≤ τ := by simpa only [hiter] using hlat_k
  have hxSent_eq : (state k).xSent c₀ = (state j₀).x := (hdisp c₀).2
  have htel : ∀ a b : ℕ, a ≤ b →
      blockGrad f S (state b).x - blockGrad f S (state a).x =
        ∑ i ∈ Finset.Ico a b, (blockGrad f S (state (i + 1)).x - blockGrad f S (state i).x) := by
    intro a b hab; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right a d), ← ih (Nat.le_add_right a d)]
      abel
  let g : {i // i ∈ Finset.Ico j₀ k} → Fin τ := fun i ↦
    ⟨k - 1 - i.1, by have := Finset.mem_Ico.mp i.2; omega⟩
  have hinj_g : Set.InjOn g ((Finset.Ico j₀ k).attach : Set {i // i ∈ Finset.Ico j₀ k}) := by
    intro ⟨i₁, hi₁⟩ _ ⟨i₂, hi₂⟩ _ heq
    have hv : k - 1 - i₁ = k - 1 - i₂ := by simpa only [g] using congrArg Fin.val heq
    have hi₁' := Finset.mem_Ico.mp hi₁
    have hi₂' := Finset.mem_Ico.mp hi₂
    exact Subtype.ext (by change i₁ = i₂; omega)
  have hsum_ico_le : ∑ i ∈ Finset.Ico j₀ k,
      ‖blockGrad f S (state (i + 1)).x - blockGrad f S (state i).x‖ ^ 2 ≤
      ∑ r : Fin τ, ‖inFlightGradSlot f state τ k c₀ r‖ ^ 2 := by
    rw [← Finset.sum_attach (Finset.Ico j₀ k)]
    have hmatch : ∀ u : {i // i ∈ Finset.Ico j₀ k},
        ‖blockGrad f S (state (u.1 + 1)).x - blockGrad f S (state u.1).x‖ ^ 2 =
          ‖inFlightGradSlot f state τ k c₀ (g u)‖ ^ 2 := fun ⟨i, hi⟩ ↦ by
      rcases Finset.mem_Ico.mp hi with ⟨hji, hik⟩
      have hcond : (g ⟨i, hi⟩).1 < k ∧ (state k).dispatchIter c₀ ≤ k - 1 - (g ⟨i, hi⟩).1 := by
        dsimp only [g]; exact ⟨by omega, by change j₀ ≤ _; omega⟩
      have hi1 : k - (g ⟨i, hi⟩).1 = i + 1 := by dsimp only [g]; omega
      have hi2 : k - 1 - (g ⟨i, hi⟩).1 = i := by dsimp only [g]; omega
      rw [inFlightGradSlot_def, ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
        norm_blockEmbed, hi1, hi2]
    rw [Finset.sum_congr rfl fun u _ ↦ hmatch u,
      ← Finset.sum_image (f := fun r : Fin τ ↦ ‖inFlightGradSlot f state τ k c₀ r‖ ^ 2) hinj_g]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hcard_le : ((Finset.Ico j₀ k).card : ℝ) ≤ (τ : ℝ) := by
    rw [Nat.card_Ico]; exact_mod_cast hkj₀_τ
  rw [hxSent_eq, htel j₀ k hj₀_le]
  calc ‖∑ i ∈ Finset.Ico j₀ k, (blockGrad f S (state (i + 1)).x - blockGrad f S (state i).x)‖ ^ 2
      ≤ (∑ i ∈ Finset.Ico j₀ k,
          ‖blockGrad f S (state (i + 1)).x - blockGrad f S (state i).x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ ((Finset.Ico j₀ k).card : ℝ) * ∑ i ∈ Finset.Ico j₀ k,
          ‖blockGrad f S (state (i + 1)).x - blockGrad f S (state i).x‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq _ _
    _ ≤ (τ : ℝ) * ∑ i ∈ Finset.Ico j₀ k,
          ‖blockGrad f S (state (i + 1)).x - blockGrad f S (state i).x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ ≤ (τ : ℝ) * ∑ r : Fin τ, ‖inFlightGradSlot f state τ k c₀ r‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_ico_le (Nat.cast_nonneg τ)

/-- **One-step `BD3MG` Lyapunov sufficient decrease under `HasMajorantCurvatureSqrt`**: along any
valid distributed `MasterState` execution trace with worker dispatch latency at most `τ`,
`bd3mgLyapunov f (bd3mgMasterBeta L τ)` decreases by at least
`νLow * ‖(state (k + 1)).x - (state k).x‖ ^ 2` at every iteration `k` (without requiring disjoint
coordinate updates across `[k - τ, k)`). -/
theorem masterState_bd3mgLyapunov_sufficient_decrease {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ}
    {x0 : EuclideanSpace ℝ (Fin N)} {blocks0 : Fin C → Finset (Fin N)}
    {state : ℕ → MasterState N C} {cSeq : ℕ → Fin C} {SNext : ℕ → Finset (Fin N)}
    {L νLow νBar : ℝ} {τ : ℕ}
    (hf : IsSmoothSemialgebraicObjective f L) (hMaj : IsBlockQuadraticMajorant f A)
    (hdisj0 : PairwiseDisjointBlocks blocks0) (hinit : state 0 = initMasterState x0 blocks0)
    (hstep : ∀ k, state (k + 1) = masterStep f A (state k) (cSeq k) (SNext k))
    (hS : ∀ k,
      SNext k ⊆ Finset.univ \ (activeUnion (state k).blocks \ (state k).blocks (cSeq k)))
    (hlat : ∀ k, (state k).iter - (state k).dispatchIter (cSeq k) ≤ τ)
    (hCurv : HasMajorantCurvatureSqrt A (fun m ↦ (state m).x)
      (masterDispatchDelay state cSeq) (fun m ↦ (state m).blocks (cSeq m)) L τ νLow νBar)
    (k : ℕ) :
    bd3mgLyapunov f (bd3mgMasterBeta L τ) (masterBD3MGStateSeq f state τ (k + 1)) +
        νLow * ‖(state (k + 1)).x - (state k).x‖ ^ 2 ≤
      bd3mgLyapunov f (bd3mgMasterBeta L τ) (masterBD3MGStateSeq f state τ k) := by
  rcases isSmoothSemialgebraicObjective_iff.mp hf with ⟨_, _, _, hL_pos, _⟩
  rcases hasMajorantCurvatureSqrt_iff.mp hCurv with ⟨_, _, hCurv_k⟩
  have hSeq := isSubspaceBD3MGSequence_masterDispatchDelay hdisj0 hinit hstep hS
  have hf_step := f_succ_sub_le_blockGrad_of_gamma_lower hMaj hSeq (hCurv_k k).1
  cases τ with
  | zero =>
    have hδ0 : ∀ n, masterDispatchDelay state cSeq k n = 0 := fun n ↦
      Nat.eq_zero_of_le_zero (masterDispatchDelay_le_of_sub_le hlat k n)
    rw [delayedReadVec_of_zero_delay _ hδ0, sub_self, norm_zero, zero_mul, zero_sub,
      Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_add] at hf_step
    simp only [bd3mgLyapunov_def, bd3mgMasterBeta_def, ↓reduceIte, zero_div, zero_mul,
      Finset.sum_const_zero, add_zero, masterBD3MGStateSeq_fst]
    linarith
  | succ m =>
    have hτ_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hsqrt_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hτ_pos
    have hβ_eq : bd3mgMasterBeta L (m + 1) = Real.sqrt ((m + 1 : ℕ) : ℝ) / L := by
      simp [bd3mgMasterBeta_def]
    rw [delayedReadVec_masterDispatchDelay hdisj0 hinit hstep hS k] at hf_step
    let G := ‖blockGrad f ((state k).blocks (cSeq k)) (state k).x -
      blockGrad f ((state k).blocks (cSeq k)) ((state k).xSent (cSeq k))‖
    let D := ‖(state (k + 1)).x - (state k).x‖
    let sqτ := Real.sqrt ((m + 1 : ℕ) : ℝ)
    have hsqτ_ne : sqτ ≠ 0 := hsqrt_pos.ne'
    have hsq_τ : sqτ ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt hτ_pos.le
    have hyoung : G * D ≤ (1 / (2 * L * sqτ)) * G ^ 2 + (L * sqτ / 2) * D ^ 2 := by
      have hnn : 0 ≤ (1 / (2 * L * sqτ)) * (G - L * sqτ * D) ^ 2 :=
        mul_nonneg (div_nonneg zero_le_one (by positivity)) (sq_nonneg _)
      have hexp : (1 / (2 * L * sqτ)) * (G - L * sqτ * D) ^ 2 =
          (1 / (2 * L * sqτ)) * G ^ 2 + (L * sqτ / 2) * D ^ 2 - G * D := by
        field_simp [hL_pos.ne', hsqτ_ne]; ring
      linarith
    have hslot_diff := inFlightGradSlot_sum_succ_sub_le hf hdisj0 hinit hstep hS m k
    have hG_sq : G ^ 2 ≤ ((m + 1 : ℕ) : ℝ) *
        ∑ r : Fin (m + 1), ‖inFlightGradSlot f state (m + 1) k (cSeq k) r‖ ^ 2 :=
      norm_blockGrad_sub_xSent_sq_le_mul_sum_inFlightGradSlot hdisj0 hinit hstep hS (hlat k)
    have hpen_diff :
        (∑ p : Fin (C * (m + 1)),
            (bd3mgMasterBeta L (m + 1) / 2) *
              ‖(masterBD3MGStateSeq f state (m + 1) (k + 1)).2 p‖ ^ 2) -
          (∑ p : Fin (C * (m + 1)),
            (bd3mgMasterBeta L (m + 1) / 2) *
              ‖(masterBD3MGStateSeq f state (m + 1) k).2 p‖ ^ 2) ≤
        (L * sqτ / 2) * D ^ 2 - (1 / (2 * L * sqτ)) * G ^ 2 := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, hβ_eq]
      have hβ2_nn : 0 ≤ sqτ / L / 2 := by positivity
      have h1 := mul_le_mul_of_nonneg_left hslot_diff hβ2_nn
      have h2 : (1 / (2 * L * sqτ)) * G ^ 2 ≤
          (sqτ / L / 2) * ∑ r : Fin (m + 1),
            ‖inFlightGradSlot f state (m + 1) k (cSeq k) r‖ ^ 2 := by
        have hm1 := mul_le_mul_of_nonneg_left hG_sq
          (div_nonneg zero_le_one (by positivity : 0 ≤ 2 * L * sqτ))
        have hcoef : (1 / (2 * L * sqτ)) * ((m + 1 : ℕ) : ℝ) = sqτ / L / 2 := by
          rw [← hsq_τ]; field_simp [hL_pos.ne', hsqτ_ne]
        rwa [← mul_assoc, hcoef] at hm1
      have h3 : (sqτ / L / 2) * (L ^ 2 * D ^ 2 -
          ∑ r : Fin (m + 1), ‖inFlightGradSlot f state (m + 1) k (cSeq k) r‖ ^ 2) =
          (L * sqτ / 2) * D ^ 2 - (sqτ / L / 2) * ∑ r : Fin (m + 1),
            ‖inFlightGradSlot f state (m + 1) k (cSeq k) r‖ ^ 2 := by
        field_simp [hL_pos.ne']
      linarith
    simp only [bd3mgLyapunov_def, masterBD3MGStateSeq_fst]
    change (f (state (k + 1)).x + _) + νLow * D ^ 2 ≤ f (state k).x + _
    change f (state (k + 1)).x - f (state k).x ≤ G * D - (L * sqτ + νLow) * D ^ 2 at hf_step
    linarith

end LyapunovDecrease

/-! ### 4. Smoothness, Semialgebraic KL Property, and Windowed Gradient Bounds -/

section SmoothnessAndGradientBounds

variable {N C M : ℕ}

/-- Explicit Fréchet derivative functional of `bd3mgLyapunov f β` at `z : BD3MGState N M`. -/
noncomputable def bd3mgLyapunovFDeriv (f : EuclideanSpace ℝ (Fin N) → ℝ) (β : ℝ)
    (z : BD3MGState N M) : BD3MGState N M →L[ℝ] ℝ :=
  (innerSL ℝ (gradient f z.1)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N))
        (Fin M → EuclideanSpace ℝ (Fin N))) +
    ∑ m : Fin M, β •
      ((innerSL ℝ (z.2 m)).comp
        ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin M ↦ EuclideanSpace ℝ (Fin N)) m).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N))
            (Fin M → EuclideanSpace ℝ (Fin N)))))

/-- Defining formula for `bd3mgLyapunovFDeriv`. -/
theorem bd3mgLyapunovFDeriv_def (f : EuclideanSpace ℝ (Fin N) → ℝ) (β : ℝ)
    (z : BD3MGState N M) :
    bd3mgLyapunovFDeriv f β z =
      (innerSL ℝ (gradient f z.1)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N))
            (Fin M → EuclideanSpace ℝ (Fin N))) +
        ∑ m : Fin M, β •
          ((innerSL ℝ (z.2 m)).comp
            ((ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin M ↦ EuclideanSpace ℝ (Fin N)) m).comp
              (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N))
                (Fin M → EuclideanSpace ℝ (Fin N))))) := rfl

/-- Evaluation formula for `bd3mgLyapunovFDeriv f β z` on `v : BD3MGState N M`. -/
@[simp, grind =] theorem bd3mgLyapunovFDeriv_apply (f : EuclideanSpace ℝ (Fin N) → ℝ) (β : ℝ)
    (z v : BD3MGState N M) :
    bd3mgLyapunovFDeriv f β z v =
      ⟪gradient f z.1, v.1⟫_ℝ + ∑ m : Fin M, β * ⟪z.2 m, v.2 m⟫_ℝ := by
  simp [bd3mgLyapunovFDeriv_def]

/-- If `f` is differentiable, `bd3mgLyapunov f β` has Fréchet derivative `bd3mgLyapunovFDeriv f β z`
at every `z : BD3MGState N M`. -/
theorem hasFDerivAt_bd3mgLyapunov {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : Differentiable ℝ f)
    (β : ℝ) (z : BD3MGState N M) :
    HasFDerivAt (bd3mgLyapunov (M := M) f β) (bd3mgLyapunovFDeriv f β z) z := by
  let E := EuclideanSpace ℝ (Fin N); let W := Fin M → E
  have hf_fst : HasFDerivAt (fun w : BD3MGState N M ↦ f w.1)
      ((innerSL ℝ (gradient f z.1)).comp (ContinuousLinearMap.fst ℝ E W)) z := by
    have hf1 : HasFDerivAt f (innerSL ℝ (gradient f z.1)) z.1 :=
      (hf z.1).hasFDerivAt.congr_fderiv <| by
        ext u; rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    exact hf1.comp z (ContinuousLinearMap.fst ℝ E W).hasFDerivAt
  have hslot : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      HasFDerivAt (fun w : BD3MGState N M ↦ (β / 2) * ‖w.2 m‖ ^ 2)
        (β • ((innerSL ℝ (z.2 m)).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ E) m).comp
            (ContinuousLinearMap.snd ℝ E W)))) z := by
    intro m _
    let pm : BD3MGState N M →L[ℝ] E :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ E) m).comp
        (ContinuousLinearMap.snd ℝ E W)
    have hnsq : HasFDerivAt (fun w : BD3MGState N M ↦ ‖w.2 m‖ ^ 2)
        (2 • (innerSL ℝ (z.2 m)).comp pm) z :=
      pm.hasFDerivAt.norm_sq
    refine (hnsq.const_mul (β / 2)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [pm, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]
    ring
  rw [bd3mgLyapunovFDeriv_def]
  exact (hf_fst.add (HasFDerivAt.fun_sum hslot)).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ bd3mgLyapunov_def f β w)

/-- Identification of `fderiv ℝ (bd3mgLyapunov f β) z` for differentiable `f`. -/
theorem fderiv_bd3mgLyapunov {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : Differentiable ℝ f)
    (β : ℝ) (z : BD3MGState N M) :
    fderiv ℝ (bd3mgLyapunov (M := M) f β) z = bd3mgLyapunovFDeriv f β z :=
  (hasFDerivAt_bd3mgLyapunov hf β z).fderiv

/-- Operator-norm upper bound on `fderiv ℝ (bd3mgLyapunov f β) z`. -/
theorem norm_fderiv_bd3mgLyapunov_le {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : Differentiable ℝ f)
    (β : ℝ) (z : BD3MGState N M) :
    ‖fderiv ℝ (bd3mgLyapunov (M := M) f β) z‖ ≤
      ‖gradient f z.1‖ + ∑ m : Fin M, |β| * ‖z.2 m‖ := by
  rw [fderiv_bd3mgLyapunov hf β z]
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg β) (norm_nonneg _))) fun v ↦ ?_
  rw [bd3mgLyapunovFDeriv_apply, Real.norm_eq_abs, add_mul, Finset.sum_mul]
  have h1 : |⟪gradient f z.1, v.1⟫_ℝ| ≤ ‖gradient f z.1‖ * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _))
  have h2 : |∑ m : Fin M, β * ⟪z.2 m, v.2 m⟫_ℝ| ≤ ∑ m : Fin M, |β| * ‖z.2 m‖ * ‖v‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((norm_le_pi_norm v.2 m).trans (norm_snd_le v))
          (norm_nonneg _)))
      (abs_nonneg β)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma continuous_sum_finset {ι α γ : Type*} [TopologicalSpace α] [AddCommMonoid γ]
    [TopologicalSpace γ] [ContinuousAdd γ] (s : Finset ι) {g : ι → α → γ}
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun a ↦ ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have hadd : Continuous (fun a ↦ g i a + ∑ j ∈ s, g j a) :=
      (hg i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert hi] using hadd

/-- Under `IsSmoothSemialgebraicObjective f L`, `bd3mgLyapunov f β` is `ContDiff ℝ 1`. -/
theorem contDiff_one_bd3mgLyapunov {f : EuclideanSpace ℝ (Fin N) → ℝ} {L : ℝ}
    (hf : IsSmoothSemialgebraicObjective f L) (β : ℝ) :
    ContDiff ℝ 1 (bd3mgLyapunov (M := M) f β) := by
  rcases isSmoothSemialgebraicObjective_iff.mp hf with ⟨hf_diff, _, _, _, hf_lip⟩
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun z ↦ (hasFDerivAt_bd3mgLyapunov hf_diff β z).differentiableAt, ?_⟩
  rw [show fderiv ℝ (bd3mgLyapunov (M := M) f β) = bd3mgLyapunovFDeriv f β from
    funext fun z ↦ fderiv_bd3mgLyapunov hf_diff β z]
  let E := EuclideanSpace ℝ (Fin N); let W := Fin M → E
  have hc1 : Continuous (fun z : BD3MGState N M ↦
      (innerSL ℝ (gradient f z.1)).comp (ContinuousLinearMap.fst ℝ E W)) :=
    (((ContinuousLinearMap.compL ℝ (BD3MGState N M) E ℝ).flip
      (ContinuousLinearMap.fst ℝ E W)).continuous).comp
      ((innerSL ℝ (E := E)).continuous.comp (hf_lip.continuous.comp continuous_fst))
  have hc2 : Continuous (fun z : BD3MGState N M ↦
      ∑ m : Fin M, β • ((innerSL ℝ (z.2 m)).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ E) m).comp
          (ContinuousLinearMap.snd ℝ E W)))) := by
    refine continuous_sum_finset Finset.univ fun m _ ↦ ?_
    let pm : BD3MGState N M →L[ℝ] E :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ E) m).comp
        (ContinuousLinearMap.snd ℝ E W)
    have hbase : Continuous (fun z : BD3MGState N M ↦ (innerSL ℝ (z.2 m)).comp pm) :=
      (((ContinuousLinearMap.compL ℝ (BD3MGState N M) E ℝ).flip pm).continuous).comp
        ((innerSL ℝ (E := E)).continuous.comp pm.continuous)
    exact (continuous_const_smul β).comp hbase
  exact hc1.add hc2

private noncomputable def bd3mgStateCoordEquiv (N M : ℕ) :
    (Fin (N + M * N) → ℝ) ≃L[ℝ] BD3MGState N M :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u ↦
        (WithLp.toLp 2 (fun i : Fin N ↦ u (Fin.castAdd (M * N) i)),
         fun m : Fin M ↦
           WithLp.toLp 2 (fun i : Fin N ↦ u (Fin.natAdd N (finProdFinEquiv (m, i)))))
      invFun := fun z ↦
        Fin.addCases (fun i : Fin N ↦ z.1.ofLp i)
          (fun k : Fin (M * N) ↦
            (z.2 (finProdFinEquiv.symm k).1).ofLp (finProdFinEquiv.symm k).2)
      left_inv := fun u ↦ by
        ext idx
        refine Fin.addCases (fun i ↦ Fin.addCases_left _) (fun k ↦ ?_) idx
        change Fin.addCases (fun i : Fin N ↦ u (Fin.castAdd (M * N) i))
            (fun m : Fin (M * N) ↦
              u (Fin.natAdd N (finProdFinEquiv ((finProdFinEquiv.symm m).1,
                (finProdFinEquiv.symm m).2))))
            (Fin.natAdd N k) = u (Fin.natAdd N k)
        rw [Fin.addCases_right k]
        exact congrArg (fun m ↦ u (Fin.natAdd N m)) (finProdFinEquiv.apply_symm_apply k)
      right_inv := fun z ↦ by
        refine Prod.ext (by
          ext i
          change Fin.addCases (fun j : Fin N ↦ z.1.ofLp j)
              (fun m : Fin (M * N) ↦
                (z.2 (finProdFinEquiv.symm m).1).ofLp (finProdFinEquiv.symm m).2)
              (Fin.castAdd (M * N) i) = z.1.ofLp i
          exact Fin.addCases_left i) ?_
        ext m i
        change Fin.addCases (fun j : Fin N ↦ z.1.ofLp j)
            (fun k : Fin (M * N) ↦
              (z.2 (finProdFinEquiv.symm k).1).ofLp (finProdFinEquiv.symm k).2)
            (Fin.natAdd N (finProdFinEquiv (m, i))) = (z.2 m).ofLp i
        rw [Fin.addCases_right (finProdFinEquiv (m, i)), finProdFinEquiv.symm_apply_apply]
      map_add' := fun _ _ ↦ Prod.ext (by ext; rfl) (by ext; rfl)
      map_smul' := fun _ _ ↦ Prod.ext (by ext; rfl) (by ext; rfl) }

private lemma bd3mgStateCoordEquiv_fst (u : Fin (N + M * N) → ℝ) :
    (bd3mgStateCoordEquiv N M u).1 = WithLp.toLp 2 (u ∘ Fin.castAdd (M * N)) := rfl

private lemma bd3mgStateCoordEquiv_snd (u : Fin (N + M * N) → ℝ) (m : Fin M) (i : Fin N) :
    ((bd3mgStateCoordEquiv N M u).2 m).ofLp i = u (Fin.natAdd N (finProdFinEquiv (m, i))) := rfl

/-- Under `IsSmoothSemialgebraicObjective f L`, `z ↦ (bd3mgLyapunov f β z : EReal)` is a
subdifferential Kurdyka–Łojasiewicz function on `BD3MGState N M`. -/
theorem isSubdiffKLFun_bd3mgLyapunov {f : EuclideanSpace ℝ (Fin N) → ℝ} {L : ℝ}
    (hf : IsSmoothSemialgebraicObjective f L) (β : ℝ) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun z : BD3MGState N M ↦ (bd3mgLyapunov f β z : EReal)) := by
  let e := bd3mgStateCoordEquiv N M
  let Phist : MvPolynomial (Fin (N + M * N)) ℝ :=
    ∑ m : Fin M, MvPolynomial.C (β / 2) *
      ∑ i : Fin N, (MvPolynomial.X (Fin.natAdd N (finProdFinEquiv (m, i)))) ^ 2
  have h1 := VariationalAnalysis.isSemialgebraicEReal_preimage_coord hf.isSemialgebraicEReal
    (Fin.castAdd (M * N))
  have h2 := VariationalAnalysis.isSemialgebraicEReal_mvPolynomial Phist
  have hcomp : ((fun z : BD3MGState N M ↦ (bd3mgLyapunov f β z : EReal)) ∘ e) =
      fun u : Fin (N + M * N) → ℝ ↦
        (f (WithLp.toLp 2 (u ∘ Fin.castAdd (M * N))) : EReal) +
          (MvPolynomial.eval u Phist : EReal) := by
    ext u; dsimp only [Function.comp_apply]
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff, bd3mgLyapunov_def, bd3mgStateCoordEquiv_fst]
    congr 1
    simp only [Phist, map_sum, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun m _ ↦ congrArg _ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bd3mgStateCoordEquiv_snd, Real.norm_eq_abs, sq_abs]
  refine VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp e ?_
  rw [hcomp]; exact VariationalAnalysis.isSemialgebraicEReal_add h1 h2

private lemma sum_norm_historyVec_le_window_sum (x : ℕ → EuclideanSpace ℝ (Fin N))
    {τ B k j : ℕ} (hkj : k ≤ j) (hjB : j ≤ k + B) :
    ∑ r : Fin τ, ‖historyVec x τ j r‖ ≤ ∑ m ∈ Finset.Icc (k - τ) (k + B), ‖x (m + 1) - x m‖ := by
  let F := Finset.univ.filter (fun r : Fin τ ↦ r.1 < j)
  have hF : ∑ r : Fin τ, ‖historyVec x τ j r‖ =
      ∑ r ∈ F, ‖x (j - 1 - r.1 + 1) - x (j - 1 - r.1)‖ := by
    rw [← Finset.sum_subset (Finset.subset_univ F)]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrj : r.1 < j := (Finset.mem_filter.mp hr).2
      have hidx : j - r.1 = j - 1 - r.1 + 1 := by omega
      simp [historyVec_def, hrj, hidx]
    · intro r _ hrnot
      have hrj : ¬ r.1 < j := fun h ↦ hrnot (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)
      simp [historyVec_def, hrj]
  have hinj : Set.InjOn (fun r : Fin τ ↦ j - 1 - r.1) F := by
    intro r₁ hr₁ r₂ hr₂ heq; dsimp only at heq
    have hr₁j : r₁.1 < j := (Finset.mem_filter.mp hr₁).2
    have hr₂j : r₂.1 < j := (Finset.mem_filter.mp hr₂).2
    exact Fin.ext (by omega)
  rw [hF, ← Finset.sum_image (f := fun m ↦ ‖x (m + 1) - x m‖)
    (g := fun r : Fin τ ↦ j - 1 - r.1) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ norm_nonneg _
  intro m hm; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm
  have hrj : r.1 < j := (Finset.mem_filter.mp hr).2
  have hrτ : r.1 < τ := r.2
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma norm_sub_le_sum_Ico (x : ℕ → EuclideanSpace ℝ (Fin N)) {k j : ℕ} (hkj : k ≤ j) :
    ‖x k - x j‖ ≤ ∑ m ∈ Finset.Ico k j, ‖x (m + 1) - x m‖ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right k d), norm_sub_rev]
    calc ‖x (k + d + 1) - x k‖
        = ‖(x (k + d) - x k) + (x (k + d + 1) - x (k + d))‖ := by congr 1; abel
      _ ≤ ‖x (k + d) - x k‖ + ‖x (k + d + 1) - x (k + d)‖ := norm_add_le _ _
      _ ≤ (∑ m ∈ Finset.Ico k (k + d), ‖x (m + 1) - x m‖) + ‖x (k + d + 1) - x (k + d)‖ := by
          rw [norm_sub_rev (x (k + d)) (x k)]; linarith [ih (Nat.le_add_right k d)]

/-- **Windowed objective gradient bound**: under essential cyclic block updates and uniform upper
bound `A (S_upd k) (delayedReadVec x δ k) ≤ νBar • 1`, `‖gradient f (x k)‖` is bounded at every
iteration `k` by the `(τ + B + 1)`-window sum of step norms over `Finset.Icc (k - τ) (k + B)`. -/
theorem exists_norm_gradient_le_window_sum {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin N)} {S_upd : ℕ → Finset (Fin N)}
    {δ : ℕ → Fin N → ℕ} {dMem : ∀ k, EuclideanSpace ℝ (S_upd k)} {L νBar : ℝ} {τ B : ℕ}
    (hf : IsSmoothSemialgebraicObjective f L) (hMaj : IsBlockQuadraticMajorant f A)
    (hSeq : IsSubspaceBD3MGSequence f A x S_upd δ dMem) (hδτ : ∀ k n, δ k n ≤ τ)
    (hCyc : HasEssentialCyclicBlocks S_upd B) (hνBar : 0 < νBar)
    (hA_hi : ∀ k, A (S_upd k) (delayedReadVec x δ k) ≤ νBar • 1) :
    ∃ Cg > 0, ∀ k,
      ‖gradient f (x k)‖ ≤ Cg * ∑ m ∈ Finset.Icc (k - τ) (k + B), ‖x (m + 1) - x m‖ := by
  rcases isSmoothSemialgebraicObjective_iff.mp hf with ⟨_, _, _, hL_pos, _⟩
  rcases isBlockQuadraticMajorant_iff.mp hMaj with ⟨hA_pos, _⟩
  rcases isSubspaceBD3MGSequence_iff.mp hSeq with ⟨hδk, _, hx_upd⟩
  let cStep : ℝ := L * (1 + Real.sqrt τ) + νBar
  let Cg : ℝ := (B + 1 : ℝ) * cStep
  have hcStep_pos : 0 < cStep := by dsimp only [cStep]; positivity
  refine ⟨Cg, by dsimp only [Cg]; positivity, fun k ↦ ?_⟩
  let W := ∑ m ∈ Finset.Icc (k - τ) (k + B), ‖x (m + 1) - x m‖
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hblock_j : ∀ j ∈ Finset.Icc k (k + B), ‖blockGrad f (S_upd j) (x k)‖ ≤ cStep * W := by
    intro j hjIcc; rcases Finset.mem_Icc.mp hjIcc with ⟨hkj, hjB⟩
    let S := S_upd j; let xR := delayedReadVec x δ j
    have htri : ‖blockGrad f S (x k)‖ ≤
        ‖blockGrad f S (x k) - blockGrad f S xR‖ + ‖blockGrad f S xR‖ := by
      calc ‖blockGrad f S (x k)‖
          = ‖(blockGrad f S (x k) - blockGrad f S xR) + blockGrad f S xR‖ := by congr 1; abel
        _ ≤ ‖blockGrad f S (x k) - blockGrad f S xR‖ + ‖blockGrad f S xR‖ := norm_add_le _ _
    have hgrad_xR : ‖blockGrad f S xR‖ ≤ νBar * W := by
      have h1 := norm_blockGrad_le_mul_norm_bd3mgWorkerStep (f := f) (hA_pos S xR) (hA_hi j)
        hνBar.le xR (dMem j)
      rw [show ‖bd3mgWorkerStep f S (A S xR) xR (dMem j)‖ = ‖x (j + 1) - x j‖ by
        rw [hx_upd j, norm_blockUpdate_sub_self]] at h1
      have hj_mem : j ∈ Finset.Icc (k - τ) (k + B) := Finset.mem_Icc.mpr ⟨by omega, hjB⟩
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun m ↦ ‖x (m + 1) - x m‖)
          (fun _ _ ↦ norm_nonneg _) hj_mem) hνBar.le)
    have hdiff_grad : ‖blockGrad f S (x k) - blockGrad f S xR‖ ≤ L * ‖x k - xR‖ := by
      rw [blockGrad_def, blockGrad_def, ← blockRestrict_sub]
      exact (norm_blockRestrict_le S _).trans (hf.norm_gradient_sub_le (x k) xR)
    have hx_kj : ‖x k - x j‖ ≤ W :=
      (norm_sub_le_sum_Ico x hkj).trans
        (Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm ↦ by rw [Finset.mem_Ico] at hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          fun _ _ _ ↦ norm_nonneg _)
    have hx_jR : ‖x j - xR‖ ≤ Real.sqrt τ * W := by
      have hsq : ‖x j - xR‖ ^ 2 ≤ (Real.sqrt τ * W) ^ 2 := by
        calc ‖x j - xR‖ ^ 2
            ≤ (τ : ℝ) * ∑ r : Fin τ, ‖historyVec x τ j r‖ ^ 2 :=
              norm_sub_delayedReadVec_sq_le_mul_sum_historyVec x hδk hδτ j
          _ ≤ (τ : ℝ) * (∑ r : Fin τ, ‖historyVec x τ j r‖) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _) (Nat.cast_nonneg τ)
          _ ≤ (τ : ℝ) * W ^ 2 := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
                (sum_norm_historyVec_le_window_sum x hkj hjB) 2) (Nat.cast_nonneg τ)
          _ = (Real.sqrt τ * W) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg τ)]
      nlinarith [norm_nonneg (x j - xR), mul_nonneg (Real.sqrt_nonneg τ) hW_nn]
    have hx_kR : ‖x k - xR‖ ≤ (1 + Real.sqrt τ) * W := by
      have htri_x : ‖x k - xR‖ ≤ ‖x k - x j‖ + ‖x j - xR‖ := by
        calc ‖x k - xR‖ = ‖(x k - x j) + (x j - xR)‖ := by congr 1; abel
          _ ≤ ‖x k - x j‖ + ‖x j - xR‖ := norm_add_le _ _
      linarith
    have hL_kR : L * ‖x k - xR‖ ≤ L * (1 + Real.sqrt τ) * W := by
      have := mul_le_mul_of_nonneg_left hx_kR hL_pos.le; linarith
    dsimp only [cStep]; linarith
  calc ‖gradient f (x k)‖
      ≤ ∑ j ∈ Finset.Icc k (k + B), ‖blockRestrict (S_upd j) (gradient f (x k))‖ :=
        norm_le_sum_norm_blockRestrict (Finset.Icc k (k + B)) S_upd
          (hasEssentialCyclicBlocks_iff.mp hCyc k) (gradient f (x k))
    _ = ∑ j ∈ Finset.Icc k (k + B), ‖blockGrad f (S_upd j) (x k)‖ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [blockGrad_def]
    _ ≤ ∑ _j ∈ Finset.Icc k (k + B), cStep * W := Finset.sum_le_sum hblock_j
    _ = Cg * W := by
        rw [Finset.sum_const, nsmul_eq_mul, show (Finset.Icc k (k + B)).card = B + 1 by
          rw [Nat.card_Icc]; omega, Nat.cast_add, Nat.cast_one]
        dsimp only [Cg]; ring

private lemma norm_inFlightGradSlot_le {f : EuclideanSpace ℝ (Fin N) → ℝ} {L : ℝ}
    (hf : IsSmoothSemialgebraicObjective f L) (state : ℕ → MasterState N C) (τ k : ℕ)
    (c : Fin C) (r : Fin τ) :
    ‖inFlightGradSlot f state τ k c r‖ ≤
      L * ‖historyVec (fun m ↦ (state m).x) τ k r‖ := by
  have hL_nn : 0 ≤ L := hf.2.2.2.1.le
  rw [inFlightGradSlot_def, historyVec_def]; dsimp only
  split_ifs with h1 h2
  · rw [norm_blockEmbed, blockGrad_def, blockGrad_def, ← blockRestrict_sub]
    exact (norm_blockRestrict_le _ _).trans (hf.norm_gradient_sub_le _ _)
  · exact absurd h1.1 h2
  · rw [norm_zero]; exact mul_nonneg hL_nn (norm_nonneg _)
  · rw [norm_zero, mul_zero]

/-- **Windowed Lyapunov derivative bound for `masterBD3MGStateSeq`**: along any valid `MasterState`
execution trace with worker dispatch latency at most `τ`, essential cyclic updates, and
`A ((state k).blocks (cSeq k)) _ ≤ νBar • 1`, the Fréchet derivative norm
`‖fderiv ℝ (bd3mgLyapunov f β) (masterBD3MGStateSeq f state τ k)‖` is bounded at every iteration `k`
by the `(τ + B + 1)`-window sum of step norms. -/
theorem exists_norm_fderiv_bd3mgLyapunov_masterState_le_window_sum
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ}
    {x0 : EuclideanSpace ℝ (Fin N)} {blocks0 : Fin C → Finset (Fin N)}
    {state : ℕ → MasterState N C} {cSeq : ℕ → Fin C} {SNext : ℕ → Finset (Fin N)}
    {L β νBar : ℝ} {τ B : ℕ}
    (hf : IsSmoothSemialgebraicObjective f L) (hMaj : IsBlockQuadraticMajorant f A)
    (hdisj0 : PairwiseDisjointBlocks blocks0) (hinit : state 0 = initMasterState x0 blocks0)
    (hstep : ∀ k, state (k + 1) = masterStep f A (state k) (cSeq k) (SNext k))
    (hS : ∀ k,
      SNext k ⊆ Finset.univ \ (activeUnion (state k).blocks \ (state k).blocks (cSeq k)))
    (hlat : ∀ k, (state k).iter - (state k).dispatchIter (cSeq k) ≤ τ)
    (hCyc : HasEssentialCyclicBlocks (fun k ↦ (state k).blocks (cSeq k)) B)
    (hνBar : 0 < νBar)
    (hA_hi : ∀ k, A ((state k).blocks (cSeq k))
      (delayedReadVec (fun m ↦ (state m).x) (masterDispatchDelay state cSeq) k) ≤ νBar • 1) :
    ∃ Cφ > 0, ∀ k,
      ‖fderiv ℝ (bd3mgLyapunov (M := C * τ) f β) (masterBD3MGStateSeq f state τ k)‖ ≤
        Cφ * ∑ m ∈ Finset.Icc (k - τ) (k + B), ‖(state (m + 1)).x - (state m).x‖ := by
  rcases isSmoothSemialgebraicObjective_iff.mp hf with ⟨hf_diff, _, _, hL_pos, _⟩
  let x : ℕ → EuclideanSpace ℝ (Fin N) := fun m ↦ (state m).x
  have hSeq := isSubspaceBD3MGSequence_masterDispatchDelay hdisj0 hinit hstep hS
  obtain ⟨Cg, hCg_pos, hCg⟩ := exists_norm_gradient_le_window_sum hf hMaj hSeq
    (masterDispatchDelay_le_of_sub_le hlat) hCyc hνBar hA_hi
  refine ⟨Cg + (C : ℝ) * |β| * L, add_pos_of_pos_of_nonneg hCg_pos (by positivity), fun k ↦ ?_⟩
  let W := ∑ m ∈ Finset.Icc (k - τ) (k + B), ‖x (m + 1) - x m‖
  have hslots : ∑ p : Fin (C * τ), |β| * ‖(masterBD3MGStateSeq f state τ k).2 p‖ ≤
      ((C : ℝ) * |β| * L) * W := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    have hper_c : ∀ c : Fin C,
        ∑ r : Fin τ, |β| * ‖(masterBD3MGStateSeq f state τ k).2 (finProdFinEquiv (c, r))‖ ≤
          (|β| * L) * W := fun c ↦ by
      calc ∑ r : Fin τ, |β| * ‖(masterBD3MGStateSeq f state τ k).2 (finProdFinEquiv (c, r))‖
          ≤ ∑ r : Fin τ, |β| * (L * ‖historyVec x τ k r‖) := by
            refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
            rw [masterBD3MGStateSeq_snd, finProdFinEquiv.symm_apply_apply]
            exact norm_inFlightGradSlot_le hf state τ k c r
        _ = (|β| * L) * ∑ r : Fin τ, ‖historyVec x τ k r‖ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ by ring
        _ ≤ (|β| * L) * W := mul_le_mul_of_nonneg_left
            (sum_norm_historyVec_le_window_sum x le_rfl (Nat.le_add_right k B)) (by positivity)
    calc ∑ c : Fin C,
          ∑ r : Fin τ, |β| * ‖(masterBD3MGStateSeq f state τ k).2 (finProdFinEquiv (c, r))‖
        ≤ ∑ _c : Fin C, (|β| * L) * W := Finset.sum_le_sum fun c _ ↦ hper_c c
      _ = ((C : ℝ) * |β| * L) * W := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  calc ‖fderiv ℝ (bd3mgLyapunov (M := C * τ) f β) (masterBD3MGStateSeq f state τ k)‖
      ≤ ‖gradient f (x k)‖ +
          ∑ p : Fin (C * τ), |β| * ‖(masterBD3MGStateSeq f state τ k).2 p‖ :=
        norm_fderiv_bd3mgLyapunov_le hf_diff β (masterBD3MGStateSeq f state τ k)
    _ ≤ Cg * W + ((C : ℝ) * |β| * L) * W := add_le_add (hCg k) hslots
    _ = (Cg + (C : ℝ) * |β| * L) * W := by ring

end SmoothnessAndGradientBounds

/-! ### 5. Windowed Kurdyka–Łojasiewicz Finite-Length Convergence and Theorem 1 -/

section WindowedKLConvergence

variable {N C M : ℕ}

private lemma isBounded_range_masterBD3MGStateSeq {f : EuclideanSpace ℝ (Fin N) → ℝ} {L : ℝ}
    (hf : IsSmoothSemialgebraicObjective f L) {state : ℕ → MasterState N C}
    (hbdd : Bornology.IsBounded (Set.range fun k ↦ (state k).x)) (τ : ℕ) :
    Bornology.IsBounded (Set.range (masterBD3MGStateSeq f state τ)) := by
  have hL_nn : 0 ≤ L := hf.2.2.2.1.le
  obtain ⟨Rx, hRx⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hRx_nn : 0 ≤ Rx := (norm_nonneg (state 0).x).trans (hRx (state 0).x (Set.mem_range_self 0))
  let Bz : ℝ := max Rx (2 * L * Rx)
  have hBz_nn : 0 ≤ Bz := le_max_of_le_left hRx_nn
  rw [isBounded_iff_forall_norm_le]; refine ⟨Bz, ?_⟩; rintro _ ⟨k, rfl⟩
  rw [Prod.norm_def, masterBD3MGStateSeq_fst]
  refine max_le ((hRx _ (Set.mem_range_self k)).trans (le_max_left _ _)) ?_
  refine (pi_norm_le_iff_of_nonneg hBz_nn).mpr fun p ↦ ?_
  rw [masterBD3MGStateSeq_snd]
  refine (norm_inFlightGradSlot_le hf state τ k _ _).trans ?_
  have hhist_le : ‖historyVec (fun m ↦ (state m).x) τ k (finProdFinEquiv.symm p).2‖ ≤ 2 * Rx := by
    rw [historyVec_def]; dsimp only; split_ifs with hrk
    · calc ‖(state (k - (finProdFinEquiv.symm p).2.1)).x -
            (state (k - 1 - (finProdFinEquiv.symm p).2.1)).x‖
          ≤ ‖(state (k - (finProdFinEquiv.symm p).2.1)).x‖ +
              ‖(state (k - 1 - (finProdFinEquiv.symm p).2.1)).x‖ := norm_sub_le _ _
        _ ≤ Rx + Rx := add_le_add (hRx _ (Set.mem_range_self _)) (hRx _ (Set.mem_range_self _))
        _ = 2 * Rx := by ring
    · rw [norm_zero]; positivity
  exact ((mul_le_mul_of_nonneg_left hhist_le hL_nn).trans_eq (by ring)).trans (le_max_right _ _)

private lemma tendsto_window_sum_zero {d : ℕ → ℝ} (hd_nn : ∀ m, 0 ≤ d m)
    (hd_zero : Tendsto d atTop (𝓝 0)) (τ B : ℕ) :
    Tendsto (fun k ↦ ∑ m ∈ Finset.Icc (k - τ) (k + B), d m) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let Wlen : ℝ := (τ + B + 1 : ℝ)
  have hW_pos : 0 < Wlen := by dsimp only [Wlen]; positivity
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp hd_zero) (ε / (2 * Wlen)) (by positivity)
  refine ⟨K₁ + τ, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun m _ ↦ hd_nn m)]
  have hterm : ∀ m ∈ Finset.Icc (k - τ) (k + B), d m ≤ ε / (2 * Wlen) := fun m hm ↦ by
    have hlt := hK₁ m (by have := (Finset.mem_Icc.mp hm).1; omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nn m)] at hlt; exact hlt.le
  have hcard : ((Finset.Icc (k - τ) (k + B)).card : ℝ) ≤ Wlen := by
    have hc : (Finset.Icc (k - τ) (k + B)).card ≤ τ + B + 1 := by rw [Nat.card_Icc]; omega
    dsimp only [Wlen]; exact_mod_cast hc
  calc ∑ m ∈ Finset.Icc (k - τ) (k + B), d m
      ≤ ∑ _m ∈ Finset.Icc (k - τ) (k + B), ε / (2 * Wlen) := Finset.sum_le_sum hterm
    _ = ((Finset.Icc (k - τ) (k + B)).card : ℝ) * (ε / (2 * Wlen)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Wlen * (ε / (2 * Wlen)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ε / 2 := by field_simp [hW_pos.ne']
    _ < ε := half_lt_self hε

private lemma double_sum_window_le {d : ℕ → ℝ} (hd_nn : ∀ m, 0 ≤ d m) (τ B K n : ℕ) :
    ∑ k ∈ Finset.Ico K (K + n), ∑ m ∈ Finset.Icc (k - τ) (k + B), d m ≤
      (τ + B + 1 : ℝ) * ∑ m ∈ Finset.Ico (K - τ) (K + n + B), d m := by
  let U := Finset.Ico (K - τ) (K + n + B)
  have hsub : ∀ k ∈ Finset.Ico K (K + n), Finset.Icc (k - τ) (k + B) ⊆ U := fun k hk m hm ↦ by
    rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc] at hm
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hrewrite : ∑ k ∈ Finset.Ico K (K + n), ∑ m ∈ Finset.Icc (k - τ) (k + B), d m =
      ∑ k ∈ Finset.Ico K (K + n),
        ∑ m ∈ U, (if m ∈ Finset.Icc (k - τ) (k + B) then d m else 0) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hsub k hk)]
  rw [hrewrite, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard_nat :
      ((Finset.Ico K (K + n)).filter (fun k ↦ m ∈ Finset.Icc (k - τ) (k + B))).card ≤
        τ + B + 1 := by
    have hsub_m : (Finset.Ico K (K + n)).filter (fun k ↦ m ∈ Finset.Icc (k - τ) (k + B)) ⊆
        Finset.Icc (m - B) (m + τ) := fun k hk ↦ by
      have hm_in := (Finset.mem_filter.mp hk).2; rw [Finset.mem_Icc] at hm_in ⊢; omega
    refine (Finset.card_le_card hsub_m).trans ?_; rw [Nat.card_Icc]; omega
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_nat) (hd_nn m)

private lemma omegaLimitSet_const_and_crit_of_windowed_lyapunov
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin N)}
    {z : ℕ → BD3MGState N M} {L β νLow Cφ : ℝ} {τ B : ℕ}
    (hf : IsSmoothSemialgebraicObjective f L) (hbdd_z : Bornology.IsBounded (Set.range z))
    (hνLow : 0 < νLow)
    (hdesc : ∀ k, bd3mgLyapunov f β (z (k + 1)) +
      νLow * ‖x (k + 1) - x k‖ ^ 2 ≤ bd3mgLyapunov f β (z k))
    (hgrad_φ : ∀ k, ‖fderiv ℝ (bd3mgLyapunov (M := M) f β) (z k)‖ ≤
      Cφ * ∑ m ∈ Finset.Icc (k - τ) (k + B), ‖x (m + 1) - x m‖) :
    ∃ c_star : ℝ, ∃ z₀ ∈ PaperLib.Optimization.omegaLimitSet z,
      (∀ k, c_star ≤ bd3mgLyapunov f β (z k)) ∧
      Tendsto (fun k ↦ bd3mgLyapunov f β (z k)) atTop (𝓝 c_star) ∧
      Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) ∧
      (∀ w ∈ PaperLib.Optimization.omegaLimitSet z,
        (bd3mgLyapunov f β w : EReal) = (c_star : EReal)) ∧
      (∀ w ∈ PaperLib.Optimization.omegaLimitSet z,
        (0 : BD3MGState N M →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (fun u ↦ (bd3mgLyapunov f β u : EReal)) w) := by
  let e : ℕ → ℝ := fun k ↦ bd3mgLyapunov f β (z k)
  let d : ℕ → ℝ := fun k ↦ ‖x (k + 1) - x k‖
  have hcont_c1 : ContDiff ℝ 1 (bd3mgLyapunov (M := M) f β) :=
    contDiff_one_bd3mgLyapunov (M := M) hf β
  have hcont_φ : Continuous (bd3mgLyapunov (M := M) f β) := hcont_c1.continuous
  have he_anti : Antitone e := antitone_nat_of_succ_le fun k ↦ by
    linarith [hdesc k, mul_nonneg hνLow.le (sq_nonneg (d k))]
  obtain ⟨z₀, hz₀Ω⟩ := PaperLib.Optimization.nonempty_omegaLimitSet_of_isBounded hbdd_z
  obtain ⟨σ₀, hσ₀_mono, hσ₀_lim⟩ :=
    PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.mp hz₀Ω
  let c_star : ℝ := bd3mgLyapunov f β z₀
  have hσ₀_val : Tendsto (fun j ↦ e (σ₀ j)) atTop (𝓝 c_star) :=
    (hcont_φ.tendsto z₀).comp hσ₀_lim
  have hc_le : ∀ k, c_star ≤ e k := fun k ↦
    le_of_tendsto hσ₀_val ((eventually_ge_atTop k).mono fun j hj ↦
      he_anti (hj.trans (hσ₀_mono.id_le j)))
  have he_lim : Tendsto e atTop (𝓝 c_star) := by
    have hconv := tendsto_atTop_ciInf he_anti ⟨c_star, by rintro _ ⟨k, rfl⟩; exact hc_le k⟩
    rwa [tendsto_nhds_unique (hconv.comp hσ₀_mono.tendsto_atTop) hσ₀_val] at hconv
  have hd_sq_sum : ∀ K : ℕ, ∑ k ∈ Finset.range K, νLow * d k ^ 2 ≤ e 0 - c_star := fun K ↦ by
    have htel : ∑ k ∈ Finset.range K, (e k - e (k + 1)) = e 0 - e K := by
      induction K with
      | zero => simp
      | succ K ih => rw [Finset.sum_range_succ, ih]; ring
    linarith [Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦
      (by linarith [hdesc k] : νLow * d k ^ 2 ≤ e k - e (k + 1)), hc_le K]
  have hd_tendsto : Tendsto d atTop (𝓝 0) := by
    have hsum_sq : Summable (fun k ↦ νLow * d k ^ 2) :=
      summable_of_sum_range_le (fun k ↦ mul_nonneg hνLow.le (sq_nonneg _)) hd_sq_sum
    have hsq0 : Tendsto (fun k ↦ d k ^ 2) atTop (𝓝 0) := by
      simpa [inv_mul_cancel_left₀ hνLow.ne'] using hsum_sq.tendsto_atTop_zero.const_mul νLow⁻¹
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hS_tendsto := tendsto_window_sum_zero (fun _ ↦ norm_nonneg _) hd_tendsto τ B
  have hfderiv_tendsto :
      Tendsto (fun k ↦ fderiv ℝ (bd3mgLyapunov (M := M) f β) (z k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hgrad_φ (by simpa using hS_tendsto.const_mul Cφ)
  refine ⟨c_star, z₀, hz₀Ω, hc_le, he_lim, hd_tendsto, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨σ, hσ_mono, hσ_lim⟩ :=
      PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.mp hw
    rw [tendsto_nhds_unique ((hcont_φ.tendsto w).comp hσ_lim) (he_lim.comp hσ_mono.tendsto_atTop)]
  · obtain ⟨σ, hσ_mono, hσ_lim⟩ :=
      PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.mp hw
    have hw0 : fderiv ℝ (bd3mgLyapunov (M := M) f β) w = 0 :=
      tendsto_nhds_unique (((hcont_c1.continuous_fderiv one_ne_zero).tendsto w).comp hσ_lim)
        (hfderiv_tendsto.comp hσ_mono.tendsto_atTop)
    rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hcont_c1.contDiffAt,
      hw0]
    exact Set.mem_singleton 0

private lemma summable_of_step_window_ineq {d g : ℕ → ℝ} {τ B K : ℕ} {Bd CΔ : ℝ}
    (hd_nn : ∀ m, 0 ≤ d m) (hd_bdd : ∀ m, d m ≤ Bd) (hCΔ_nn : 0 ≤ CΔ)
    (hg_nn : ∀ k ≥ K, 0 ≤ g k)
    (hstep : ∀ k ≥ K, 2 * d k ≤ (1 / (τ + B + 1 : ℝ)) *
      (∑ m ∈ Finset.Icc (k - τ) (k + B), d m) + CΔ * (g k - g (k + 1))) :
    Summable d := by
  let Wlen : ℝ := (τ + B + 1 : ℝ)
  have hW_pos : 0 < Wlen := by dsimp only [Wlen]; positivity
  let S : ℕ → ℝ := fun k ↦ ∑ m ∈ Finset.Icc (k - τ) (k + B), d m
  let Δ : ℕ → ℝ := fun k ↦ g k - g (k + 1)
  have htel_Δ : ∀ n : ℕ, ∑ k ∈ Finset.Ico K (K + n), Δ k = g K - g (K + n) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right K n), ih]
      dsimp only [Δ]; ring
  let Cinit : ℝ := ∑ m ∈ Finset.Ico (K - τ) K, d m
  have hpartial : ∀ n : ℕ, ∑ k ∈ Finset.Ico K (K + n), d k ≤
      Cinit + (B : ℝ) * Bd + CΔ * g K := fun n ↦ by
    have hsum_ineq : 2 * ∑ k ∈ Finset.Ico K (K + n), d k ≤
        (1 / Wlen) * (∑ k ∈ Finset.Ico K (K + n), S k) +
          CΔ * ∑ k ∈ Finset.Ico K (K + n), Δ k := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_Ico.mp hk).1
    have hdouble : (1 / Wlen) * (∑ k ∈ Finset.Ico K (K + n), S k) ≤
        ∑ m ∈ Finset.Ico (K - τ) (K + n + B), d m := by
      calc (1 / Wlen) * (∑ k ∈ Finset.Ico K (K + n), S k)
          ≤ (1 / Wlen) * (Wlen * ∑ m ∈ Finset.Ico (K - τ) (K + n + B), d m) :=
            mul_le_mul_of_nonneg_left (double_sum_window_le hd_nn τ B K n) (by positivity)
        _ = ∑ m ∈ Finset.Ico (K - τ) (K + n + B), d m := by field_simp [hW_pos.ne']
    have hsplit : ∑ m ∈ Finset.Ico (K - τ) (K + n + B), d m =
        Cinit + (∑ m ∈ Finset.Ico K (K + n), d m) +
          ∑ m ∈ Finset.Ico (K + n) (K + n + B), d m := by
      rw [← Finset.sum_Ico_consecutive d
          ((Nat.sub_le K τ).trans (Nat.le_add_right K n)) (Nat.le_add_right (K + n) B),
        ← Finset.sum_Ico_consecutive d (Nat.sub_le K τ) (Nat.le_add_right K n)]
    have htail_B : ∑ m ∈ Finset.Ico (K + n) (K + n + B), d m ≤ (B : ℝ) * Bd :=
      (Finset.sum_le_sum fun m _ ↦ hd_bdd m).trans_eq <| by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.add_sub_cancel_left]
    have hg_end : 0 ≤ g (K + n) := hg_nn (K + n) (Nat.le_add_right K n)
    rw [htel_Δ n] at hsum_ineq
    nlinarith
  refine (summable_nat_add_iff K).mp <| summable_of_sum_range_le (fun n ↦ hd_nn (n + K))
    fun n ↦ (Finset.sum_bij (fun j _ ↦ j + K)
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
      (fun _ _ _ _ heq ↦ by omega)
      (fun k hk ↦ ⟨k - K, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hk; omega),
        by rw [Finset.mem_Ico] at hk; omega⟩) (fun _ _ ↦ rfl)).trans_le (hpartial n)

private theorem summable_and_tendsto_stationary_of_windowed_kl
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin N)}
    {z : ℕ → BD3MGState N M} {L β νLow Cφ Cg : ℝ} {τ B : ℕ}
    (hf : IsSmoothSemialgebraicObjective f L) (hbdd : Bornology.IsBounded (Set.range x))
    (hbdd_z : Bornology.IsBounded (Set.range z)) (hνLow : 0 < νLow)
    (hdesc : ∀ k, bd3mgLyapunov f β (z (k + 1)) +
      νLow * ‖x (k + 1) - x k‖ ^ 2 ≤ bd3mgLyapunov f β (z k))
    (hCφ_pos : 0 < Cφ)
    (hgrad_φ : ∀ k, ‖fderiv ℝ (bd3mgLyapunov (M := M) f β) (z k)‖ ≤
      Cφ * ∑ m ∈ Finset.Icc (k - τ) (k + B), ‖x (m + 1) - x m‖)
    (hgrad_f : ∀ k, ‖gradient f (x k)‖ ≤
      Cg * ∑ m ∈ Finset.Icc (k - τ) (k + B), ‖x (m + 1) - x m‖) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      ∃ xStar, Tendsto x atTop (𝓝 xStar) ∧ gradient f xStar = 0 := by
  let e : ℕ → ℝ := fun k ↦ bd3mgLyapunov f β (z k)
  let d : ℕ → ℝ := fun k ↦ ‖x (k + 1) - x k‖
  let S : ℕ → ℝ := fun k ↦ ∑ m ∈ Finset.Icc (k - τ) (k + B), d m
  let φ : BD3MGState N M → EReal := fun w ↦ (bd3mgLyapunov f β w : EReal)
  have hcont_c1 : ContDiff ℝ 1 (bd3mgLyapunov (M := M) f β) :=
    contDiff_one_bd3mgLyapunov (M := M) hf β
  have he_anti : Antitone e := antitone_nat_of_succ_le fun k ↦ by
    linarith [hdesc k, mul_nonneg hνLow.le (sq_nonneg (d k))]
  obtain ⟨c_star, z₀, hz₀Ω, hc_le, he_lim, hd_tendsto, hΩ_const, hΩ_crit⟩ :=
    omegaLimitSet_const_and_crit_of_windowed_lyapunov hf hbdd_z hνLow hdesc hgrad_φ
  have hgradf_tendsto : Tendsto (fun k ↦ gradient f (x k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hgrad_f
      (by simpa using (tendsto_window_sum_zero (fun _ ↦ norm_nonneg _) hd_tendsto τ B).const_mul Cg)
  have hsumm : Summable d := by
    by_cases hhit : ∃ k₀, e k₀ = c_star
    · rcases hhit with ⟨k₀, hk₀⟩
      have hzero : ∀ k ≥ k₀, d k = 0 := fun k hk ↦ by
        have h1 : e (k + 1) = c_star :=
          le_antisymm ((he_anti (hk.trans (Nat.le_succ k))).trans_eq hk₀) (hc_le (k + 1))
        have h2 : e k = c_star := le_antisymm ((he_anti hk).trans_eq hk₀) (hc_le k)
        exact sq_eq_zero_iff.mp
          (le_antisymm (nonpos_of_mul_nonpos_right (by linarith [hdesc k]) hνLow) (sq_nonneg _))
      rw [← summable_nat_add_iff k₀]
      exact (summable_zero (α := ℝ) (β := ℕ)).congr fun k ↦
        (hzero (k + k₀) (Nat.le_add_left k₀ k)).symm
    · push Not at hhit
      have he_gt : ∀ k, c_star < e k := fun k ↦ lt_of_le_of_ne (hc_le k) (Ne.symm (hhit k))
      have hkl_fun := isSubdiffKLFun_bd3mgLyapunov (M := M) hf β
      obtain ⟨ε, hε_pos, η, ψ, hKL⟩ := VariationalAnalysis.exists_uniform_subdiffKL_of_isCompact
        (PaperLib.Optimization.isCompact_omegaLimitSet_of_isBounded hbdd_z) ⟨z₀, hz₀Ω⟩ hΩ_const
        (fun w hw ↦ VariationalAnalysis.isSubdiffKLFun_iff.mp hkl_fun w ⟨0, hΩ_crit w hw⟩)
      rcases VariationalAnalysis.satisfiesSubdiffKLOn_iff.mp hKL with ⟨hψ, hKL_ineq⟩
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp <|
        ((PaperLib.Optimization.tendsto_infDist_omegaLimitSet_of_isBounded hbdd_z).eventually
          (Iio_mem_nhds hε_pos)).and
          (he_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right c_star hψ.eta_pos)))
      let K : ℕ := max K₀ τ; let Wlen : ℝ := (τ + B + 1 : ℝ)
      have hW_pos : 0 < Wlen := by dsimp only [Wlen]; positivity
      have hstep_ineq : ∀ k ≥ K, 2 * d k ≤ (1 / Wlen) * S k +
          (Wlen * Cφ / νLow) * (ψ (e k - c_star) - ψ (e (k + 1) - c_star)) := fun k hk ↦ by
        obtain ⟨hdist_k, he_k⟩ := hK₀ k ((le_max_left K₀ τ).trans hk)
        have he_mem : (φ (z k)).toReal ∈ Set.Ioo c_star (c_star + η) := by
          dsimp only [φ]; rw [EReal.toReal_coe]; exact ⟨he_gt k, he_k⟩
        have hξ_mem : fderiv ℝ (bd3mgLyapunov (M := M) f β) (z k) ∈
            VariationalAnalysis.limitingSubdiff φ (z k) := by
          rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
            hcont_c1.contDiffAt]
          exact Set.mem_singleton _
        have hkl_k := hKL_ineq (z k) hdist_k (EReal.coe_ne_bot _) (EReal.coe_ne_top _) he_mem
          (fderiv ℝ (bd3mgLyapunov (M := M) f β) (z k)) hξ_mem
        rw [EReal.toReal_coe] at hkl_k
        have hderiv_pos : 0 < deriv ψ (e k - c_star) :=
          hψ.deriv_pos ⟨sub_pos.mpr (he_gt k), by linarith⟩
        have h1_le : 1 ≤ deriv ψ (e k - c_star) * (Cφ * S k) :=
          hkl_k.trans (mul_le_mul_of_nonneg_left (hgrad_φ k) hderiv_pos.le)
        let Δk := ψ (e k - c_star) - ψ (e (k + 1) - c_star)
        have htan : deriv ψ (e k - c_star) * (e k - e (k + 1)) ≤ Δk := by
          simpa only [Δk, sub_sub_sub_cancel_right] using
            hψ.mul_sub_le_sub (sub_nonneg.mpr (hc_le (k + 1)))
              (sub_le_sub_right (he_anti (Nat.le_succ k)) c_star) (by linarith)
              (sub_pos.mpr (he_gt k))
        have hS_nn : 0 ≤ S k := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have hΔ_nn : 0 ≤ Δk :=
          (mul_nonneg hderiv_pos.le (sub_nonneg.mpr (he_anti (Nat.le_succ k)))).trans htan
        have hquad : d k ^ 2 ≤ ((1 / Wlen) * S k) * ((Wlen * Cφ / νLow) * Δk) := by
          have hmul1 := mul_le_mul h1_le (by linarith [hdesc k] : νLow * d k ^ 2 ≤ e k - e (k + 1))
            (mul_nonneg hνLow.le (sq_nonneg _))
            (mul_nonneg hderiv_pos.le (mul_nonneg hCφ_pos.le hS_nn))
          have hmul2 : νLow * d k ^ 2 ≤ Cφ * S k * Δk :=
            calc νLow * d k ^ 2
                ≤ Cφ * S k * (deriv ψ (e k - c_star) * (e k - e (k + 1))) := by linarith
              _ ≤ Cφ * S k * Δk := mul_le_mul_of_nonneg_left htan (mul_nonneg hCφ_pos.le hS_nn)
          rw [show ((1 / Wlen) * S k) * ((Wlen * Cφ / νLow) * Δk) = (Cφ * S k * Δk) / νLow by
            field_simp [hW_pos.ne', hνLow.ne'], le_div_iff₀ hνLow]
          linarith
        have hsq : (2 * d k) ^ 2 ≤ ((1 / Wlen) * S k + (Wlen * Cφ / νLow) * Δk) ^ 2 := by
          nlinarith [sq_nonneg ((1 / Wlen) * S k - (Wlen * Cφ / νLow) * Δk)]
        nlinarith [norm_nonneg (x (k + 1) - x k),
          mul_nonneg (by positivity : 0 ≤ 1 / Wlen) hS_nn,
          mul_nonneg (by positivity : 0 ≤ Wlen * Cφ / νLow) hΔ_nn]
      obtain ⟨Rx, hRx⟩ := isBounded_iff_forall_norm_le.mp hbdd
      exact summable_of_step_window_ineq (Bd := 2 * Rx) (g := fun k ↦ ψ (e k - c_star))
        (fun _ ↦ norm_nonneg _)
        (fun m ↦ (norm_sub_le _ _).trans (by
          linarith [hRx _ (Set.mem_range_self (m + 1)), hRx _ (Set.mem_range_self m)]))
        (by positivity)
        (fun k hk ↦ hψ.nonneg ⟨sub_nonneg.mpr (hc_le k), by
          linarith [(hK₀ k ((le_max_left K₀ τ).trans hk)).2]⟩)
        hstep_ineq
  have hdist_summ : Summable (fun k ↦ dist (x k) (x (k + 1))) :=
    hsumm.congr fun k ↦ by dsimp only [d]; rw [dist_eq_norm, norm_sub_rev]
  obtain ⟨xStar, hx_lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdist_summ)
  rcases isSmoothSemialgebraicObjective_iff.mp hf with ⟨_, _, _, _, hf_lip⟩
  exact ⟨hsumm, xStar, hx_lim,
    tendsto_nhds_unique ((hf_lip.continuous.tendsto xStar).comp hx_lim) hgradf_tendsto⟩

/-- **Global finite-length convergence of distributed `BD3MG`**: any bounded `MasterState`
execution trace generated by `initMasterState` and `masterStep` with pairwise-disjoint initial
blocks, valid unbooked block reassignments, worker dispatch latency at most `τ`, essential cyclic
block updates, and `HasMajorantCurvatureSqrt` ($\mathcal{L}\sqrt{\tau} + \underline{\nu}$) has
finite trajectory length $\sum_k \|x^{k+1} - x^k\| < \infty$ and converges globally to a stationary
point of $f$. -/
theorem masterState_bd3mg_summable_and_tendsto_stationary
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ}
    {x0 : EuclideanSpace ℝ (Fin N)} {blocks0 : Fin C → Finset (Fin N)}
    {state : ℕ → MasterState N C} {cSeq : ℕ → Fin C} {SNext : ℕ → Finset (Fin N)}
    {L νLow νBar : ℝ} {τ B : ℕ}
    (hf : IsSmoothSemialgebraicObjective f L) (hMaj : IsBlockQuadraticMajorant f A)
    (hdisj0 : PairwiseDisjointBlocks blocks0) (hinit : state 0 = initMasterState x0 blocks0)
    (hstep : ∀ k, state (k + 1) = masterStep f A (state k) (cSeq k) (SNext k))
    (hS : ∀ k,
      SNext k ⊆ Finset.univ \ (activeUnion (state k).blocks \ (state k).blocks (cSeq k)))
    (hbdd : Bornology.IsBounded (Set.range fun k ↦ (state k).x))
    (hlat : ∀ k, (state k).iter - (state k).dispatchIter (cSeq k) ≤ τ)
    (hCyc : HasEssentialCyclicBlocks (fun k ↦ (state k).blocks (cSeq k)) B)
    (hCurv : HasMajorantCurvatureSqrt A (fun k ↦ (state k).x)
      (masterDispatchDelay state cSeq) (fun k ↦ (state k).blocks (cSeq k)) L τ νLow νBar) :
    Summable (fun k ↦ ‖(state (k + 1)).x - (state k).x‖) ∧
      ∃ xStar, Tendsto (fun k ↦ (state k).x) atTop (𝓝 xStar) ∧ gradient f xStar = 0 := by
  rcases hasMajorantCurvatureSqrt_iff.mp hCurv with ⟨hνLow, hνBar, hCurv_k⟩
  have hSeq := isSubspaceBD3MGSequence_masterDispatchDelay hdisj0 hinit hstep hS
  obtain ⟨Cg, _, hCg⟩ := exists_norm_gradient_le_window_sum hf hMaj hSeq
    (masterDispatchDelay_le_of_sub_le hlat) hCyc hνBar (fun k ↦ (hCurv_k k).2.2)
  obtain ⟨Cφ, hCφ_pos, hCφ⟩ := exists_norm_fderiv_bd3mgLyapunov_masterState_le_window_sum
    (β := bd3mgMasterBeta L τ) hf hMaj hdisj0 hinit hstep hS hlat hCyc hνBar
    (fun k ↦ (hCurv_k k).2.2)
  exact summable_and_tendsto_stationary_of_windowed_kl (M := C * τ)
    (x := fun k ↦ (state k).x) (z := masterBD3MGStateSeq f state τ) hf hbdd
    (isBounded_range_masterBD3MGStateSeq hf hbdd τ) hνLow
    (masterState_bd3mgLyapunov_sufficient_decrease hf hMaj hdisj0 hinit hstep hS hlat hCurv)
    hCφ_pos hCφ hCg

/-- **Coercive global convergence of distributed `BD3MG`**: when `f` is coercive
($f(x) \to +\infty$ as $\|x\| \to \infty$), Lyapunov monotonicity confines `(state k).x` to the
bounded sublevel set $\{y \mid f(y) \le f(x^0)\}$, yielding finite-length convergence to a
stationary point of $f$ without assuming trajectory boundedness a priori. -/
theorem masterState_bd3mg_summable_and_tendsto_stationary_of_coercive
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ}
    {x0 : EuclideanSpace ℝ (Fin N)} {blocks0 : Fin C → Finset (Fin N)}
    {state : ℕ → MasterState N C} {cSeq : ℕ → Fin C} {SNext : ℕ → Finset (Fin N)}
    {L νLow νBar : ℝ} {τ B : ℕ}
    (hf : IsSmoothSemialgebraicObjective f L)
    (hcoerc : Tendsto f (Bornology.cobounded (EuclideanSpace ℝ (Fin N))) atTop)
    (hMaj : IsBlockQuadraticMajorant f A) (hdisj0 : PairwiseDisjointBlocks blocks0)
    (hinit : state 0 = initMasterState x0 blocks0)
    (hstep : ∀ k, state (k + 1) = masterStep f A (state k) (cSeq k) (SNext k))
    (hS : ∀ k,
      SNext k ⊆ Finset.univ \ (activeUnion (state k).blocks \ (state k).blocks (cSeq k)))
    (hlat : ∀ k, (state k).iter - (state k).dispatchIter (cSeq k) ≤ τ)
    (hCyc : HasEssentialCyclicBlocks (fun k ↦ (state k).blocks (cSeq k)) B)
    (hCurv : HasMajorantCurvatureSqrt A (fun k ↦ (state k).x)
      (masterDispatchDelay state cSeq) (fun k ↦ (state k).blocks (cSeq k)) L τ νLow νBar) :
    Summable (fun k ↦ ‖(state (k + 1)).x - (state k).x‖) ∧
      ∃ xStar, Tendsto (fun k ↦ (state k).x) atTop (𝓝 xStar) ∧ gradient f xStar = 0 := by
  rcases isSmoothSemialgebraicObjective_iff.mp hf with ⟨_, _, _, hL_pos, _⟩
  rcases hasMajorantCurvatureSqrt_iff.mp hCurv with ⟨hνLow, _, _⟩
  let β := bd3mgMasterBeta L τ
  have hβ_nn : 0 ≤ β := bd3mgMasterBeta_nonneg hL_pos.le τ
  have hdesc := masterState_bd3mgLyapunov_sufficient_decrease hf hMaj hdisj0 hinit hstep hS hlat
    hCurv
  have hanti : Antitone (fun k ↦ bd3mgLyapunov f β (masterBD3MGStateSeq f state τ k)) :=
    antitone_nat_of_succ_le fun k ↦ by
      linarith [hdesc k, mul_nonneg hνLow.le (sq_nonneg ‖(state (k + 1)).x - (state k).x‖)]
  have hfx_le : ∀ k, f (state k).x ≤ f (state 0).x := fun k ↦
    (le_bd3mgLyapunov f hβ_nn (masterBD3MGStateSeq f state τ k)).trans
      ((hanti (Nat.zero_le k)).trans_eq (bd3mgLyapunov_masterBD3MGStateSeq_zero f state τ β))
  have hsublevel : Bornology.IsBounded {y : EuclideanSpace ℝ (Fin N) | f y ≤ f (state 0).x} := by
    rw [Bornology.isBounded_def]
    refine Filter.mem_of_superset (hcoerc.eventually (eventually_gt_atTop (f (state 0).x)))
      fun y hy ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]; exact hy
  have hbdd : Bornology.IsBounded (Set.range fun k ↦ (state k).x) :=
    hsublevel.subset (by rintro _ ⟨k, rfl⟩; exact hfx_le k)
  exact masterState_bd3mg_summable_and_tendsto_stationary hf hMaj hdisj0 hinit hstep hS hbdd hlat
    hCyc hCurv

end WindowedKLConvergence

end Papers.arxiv_2002_02328
