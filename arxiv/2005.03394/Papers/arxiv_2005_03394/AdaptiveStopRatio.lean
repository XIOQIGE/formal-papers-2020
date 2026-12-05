module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fanny Dufossé, Christoph Dürr, Noël Nadal,
   Denis Trystram, Óscar C. Vásquez, "Scheduling with a processing time oracle",
   arXiv:2005.03394, https://arxiv.org/abs/2005.03394. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2005_03394.Defs
public import Papers.arxiv_2005_03394.Dominance
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Adaptive Model: Stop Ratio & Grid-Path Formulation (Section 6, Lemma 5)

This module formalizes the stop ratio `R(c, d, e)`, Lemma 5 (,
`main.tex:1089-1131`), and the grid-path minimax reformulation (`main.tex:1035-1072`) of
*Scheduling with a processing time oracle* (`arXiv:2005.03394`).

## Main definitions

* `stopAlg`, `stopOpt`, `stopRatioAt`, `stopRatio`: stop ratio `R(c, d, e)` (`main.tex:1062-1072`).
* `stopDiffPoly`, `optStopB`, `computeStopRatioM`: constant-time `TimeM ℕ` computation of
  `R(c, d, e)` via the exact quadratic difference polynomial `h(b)` (`main.tex:1104-1130`).
* `pathMinStopRatioFrom`, `pathMinStopRatio`: grid-path walk formulation (`main.tex:1035-1065`).

## Main results

* `ratioPhase2_eq_stopRatio`: exact agreement between Section 4's phase-2 game tree and
  `stopRatio`.
* `stopRatio_eq_sup_lt`: agreement of `stopRatio` (over `0 ≤ b ≤ n - c - d`) with the paper's
  `max_{0 ≤ b < n - c - d}` for `c + d < n` and `e ≥ 0`.
* `lem_stopRatio_constTime` (, `main.tex:1089-1091`): `computeStopRatioM`
  computes `R(c, d, e)` in constant time (`20` unit real-RAM ticks).
* `ratioTwoPhase'_eq_sup_pathMinStopRatio`: exact minimax equivalence between Section 4's
  two-phase adaptive game tree and grid paths.
-/

public section

namespace Papers.arxiv_2005_03394

open Cslib.Algorithms.Lean

/-! ### Stop Ratio `R(c, d, e)` and Connection to `ratioPhase2` -/

/-- Algorithm cost when switching to the execution phase at grid cell `(c, d)` with test cost `e`,
and the adversary makes `b` of the remaining `n - c - d` untested jobs long
(`main.tex:1067-1069`). -/
noncomputable def stopAlg (p x : ℝ) (n b c d : ℕ) (e : ℝ) : ℝ :=
  baseCost p n + e +
    x * (((n - c : ℕ) : ℝ) * (((n - c : ℕ) : ℝ) + 1) -
         ((n - c - b : ℕ) : ℝ) * (((n - c - b : ℕ) : ℝ) + 1) +
         (d : ℝ) * ((d : ℝ) + 1)) / 2

/-- Optimal full-information cost when `d` tested jobs and `b` untested jobs are long
(`main.tex:1071`). -/
noncomputable def stopOpt (p x : ℝ) (n b d : ℕ) : ℝ :=
  optCostOfLong p x n (b + d)

/-- Ratio `ALG(b, c, d, e) / OPT(b, d)` at grid cell `(c, d, e)` for `b` untested long jobs. -/
noncomputable def stopRatioAt (p x : ℝ) (n b c d : ℕ) (e : ℝ) : ℝ :=
  stopAlg p x n b c d e / stopOpt p x n b d

/-- Stop ratio `R(c, d, e) = max_{0 ≤ b ≤ n - c - d} ALG(b, c, d, e) / OPT(b, d)`
(`main.tex:1063-1065`; proved below to agree identically with `0 ≤ b < n - c - d` for `c + d < n`
and to extend cleanly to final cells `c + d = n`). -/
noncomputable def stopRatio (p x : ℝ) (n c d : ℕ) (e : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun b : Fin (n - c - d + 1) => stopRatioAt p x n b.val c d e)

/-- Defining formula for `stopAlg`. -/
theorem stopAlg_eq (p x : ℝ) (n b c d : ℕ) (e : ℝ) :
    stopAlg p x n b c d e =
      baseCost p n + e +
        x * (((n - c : ℕ) : ℝ) * (((n - c : ℕ) : ℝ) + 1) -
             ((n - c - b : ℕ) : ℝ) * (((n - c - b : ℕ) : ℝ) + 1) +
             (d : ℝ) * ((d : ℝ) + 1)) / 2 := by rfl

/-- Defining formula for `stopOpt`. -/
theorem stopOpt_eq (p x : ℝ) (n b d : ℕ) :
    stopOpt p x n b d = optCostOfLong p x n (b + d) := by rfl

/-- Defining formula for `stopRatioAt`. -/
theorem stopRatioAt_eq (p x : ℝ) (n b c d : ℕ) (e : ℝ) :
    stopRatioAt p x n b c d e = stopAlg p x n b c d e / stopOpt p x n b d := by rfl

/-- Defining formula for `stopRatio`. -/
theorem stopRatio_eq (p x : ℝ) (n c d : ℕ) (e : ℝ) :
    stopRatio p x n c d e =
      Finset.univ.sup' Finset.univ_nonempty
        (fun b : Fin (n - c - d + 1) => stopRatioAt p x n b.val c d e) := by rfl

private theorem stopRatioAt_le_stopRatio (p x : ℝ) (n c d : ℕ) (e : ℝ)
    {b : ℕ} (hb : b ≤ n - c - d) :
    stopRatioAt p x n b c d e ≤ stopRatio p x n c d e := by
  let bf : Fin (n - c - d + 1) := ⟨b, Nat.lt_succ_of_le hb⟩
  have hbeq : b = bf.val := rfl
  rw [hbeq, stopRatio_eq]
  exact Finset.le_sup' (fun b' : Fin (n - c - d + 1) => stopRatioAt p x n b'.val c d e)
    (Finset.mem_univ bf)

/-- Positivity of `stopOpt` for `p > 0, x ≥ 0, n ≥ 1`. -/
theorem stopOpt_pos {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) (b d : ℕ) :
    0 < stopOpt p x n b d :=
  optCostOfLong_pos hp hx hn (b + d)

/-- Monotonicity of `stopRatioAt` in the accumulated test cost `e`. -/
theorem stopRatioAt_mono_e {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n)
    (b c d : ℕ) {e₁ e₂ : ℝ} (he : e₁ ≤ e₂) :
    stopRatioAt p x n b c d e₁ ≤ stopRatioAt p x n b c d e₂ := by
  unfold stopRatioAt stopAlg
  exact div_le_div_of_nonneg_right (by linarith) (stopOpt_pos hp hx hn b d).le

/-- Monotonicity of `stopRatio` in the accumulated test cost `e`. -/
theorem stopRatio_mono_e {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n)
    (c d : ℕ) {e₁ e₂ : ℝ} (he : e₁ ≤ e₂) :
    stopRatio p x n c d e₁ ≤ stopRatio p x n c d e₂ := by
  unfold stopRatio
  apply Finset.sup'_le
  intro b _
  refine le_trans (stopRatioAt_mono_e hp hx hn b.val c d he) ?_
  exact Finset.le_sup' (fun b' : Fin (n - c - d + 1) => stopRatioAt p x n b'.val c d e₂)
    (Finset.mem_univ b)

/-- Positivity of `stopRatio` for `p > 0, x ≥ 0, n ≥ 1, e ≥ 0`. -/
theorem stopRatio_pos {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n)
    (c d : ℕ) {e : ℝ} (he : 0 ≤ e) : 0 < stopRatio p x n c d e := by
  refine lt_of_lt_of_le ?_ (stopRatioAt_le_stopRatio p x n c d e (Nat.zero_le _))
  unfold stopRatioAt stopAlg
  have hbase := baseCost_pos hp hn
  have hopt := stopOpt_pos hp hx hn 0 d
  have hnn : 0 ≤ x * (((n - c : ℕ) : ℝ) * (((n - c : ℕ) : ℝ) + 1) -
      ((n - c - 0 : ℕ) : ℝ) * (((n - c - 0 : ℕ) : ℝ) + 1) +
      (d : ℝ) * ((d : ℝ) + 1)) / 2 := by
    simp only [Nat.sub_zero, sub_self, zero_add]
    positivity
  exact div_pos (by linarith) hopt

private noncomputable def phase2BlockRatio (p x : ℝ) (n b c d : ℕ) (e : ℝ) (f : ℕ) : ℝ :=
  (baseCost p n + e +
    x * ((b : ℝ) * (2 * ((f + d : ℕ) : ℝ) - (b : ℝ) + 1) / 2 + (d : ℝ) * ((d : ℝ) + 1) / 2)) /
    optCostOfLong p x n (n - (c + (f - b)))

private theorem ratioPhase2_eq_sup_phase2Block {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x)
    {n : ℕ} (hn : 0 < n) (f : ℕ) : ∀ (c d : ℕ) (e : ℝ),
    ratioPhase2 p x n c d e f =
      Finset.univ.sup' Finset.univ_nonempty
        (fun b : Fin (f + 1) => phase2BlockRatio p x n b.val c d e f) := by
  induction f with
  | zero =>
    intro c d e
    rw [ratioPhase2_zero]
    apply le_antisymm
    · refine le_trans ?_ (Finset.le_sup' (fun b : Fin 1 => phase2BlockRatio p x n b.val c d e 0)
        (Finset.mem_univ ⟨0, by omega⟩))
      rw [leafRatio_eq]; unfold phase2BlockRatio
      simp only [CharP.cast_eq_zero, zero_add, sub_zero, zero_mul, zero_div, tsub_self, add_zero]
      apply le_of_eq; congr 1; ring
    · apply Finset.sup'_le; intro b _
      have hb0 : b.val = 0 := by omega
      rw [hb0, leafRatio_eq]; unfold phase2BlockRatio
      simp only [CharP.cast_eq_zero, zero_add, sub_zero, zero_mul, zero_div, tsub_self, add_zero]
      apply le_of_eq; congr 1; ring
  | succ f' ih =>
    intro c d e
    rw [ratioPhase2_succ, ih (c + 1) d e, ih c d (e + x * ((f' + 1 + d : ℕ) : ℝ))]
    apply le_antisymm
    · apply max_le
      · apply Finset.sup'_le; intro b _
        have hblt : b.val < f' + 2 := by omega
        refine le_trans ?_ (Finset.le_sup'
          (fun b' : Fin (f' + 2) => phase2BlockRatio p x n b'.val c d e (f' + 1))
          (Finset.mem_univ ⟨b.val, hblt⟩))
        unfold phase2BlockRatio
        have hidx : c + 1 + (f' - b.val) = c + (f' + 1 - b.val) := by
          have : b.val ≤ f' := Nat.lt_succ_iff.mp b.isLt; omega
        rw [hidx]
        apply div_le_div_of_nonneg_right _ (optCostOfLong_pos hp hx hn _).le
        have hstep : (b.val : ℝ) * (2 * ((f' + d : ℕ) : ℝ) - (b.val : ℝ) + 1) / 2 ≤
            (b.val : ℝ) * (2 * ((f' + 1 + d : ℕ) : ℝ) - (b.val : ℝ) + 1) / 2 := by
          have hb_nn : (0 : ℝ) ≤ (b.val : ℝ) := Nat.cast_nonneg _
          push_cast; nlinarith
        nlinarith
      · apply Finset.sup'_le; intro b _
        have hb1lt : b.val + 1 < f' + 2 := by omega
        refine le_trans ?_ (Finset.le_sup'
          (fun b' : Fin (f' + 2) => phase2BlockRatio p x n b'.val c d e (f' + 1))
          (Finset.mem_univ ⟨b.val + 1, hb1lt⟩))
        unfold phase2BlockRatio
        have hidx : c + (f' - b.val) = c + (f' + 1 - (b.val + 1)) := by omega
        rw [hidx]
        apply le_of_eq
        congr 1
        push_cast
        ring
    · apply Finset.sup'_le; intro b _
      cases hbv : b.val with
      | zero =>
        refine le_trans ?_ (le_max_left _ _)
        refine le_trans ?_ (Finset.le_sup'
          (fun b' : Fin (f' + 1) => phase2BlockRatio p x n b'.val (c + 1) d e f')
          (Finset.mem_univ ⟨0, by omega⟩))
        unfold phase2BlockRatio
        have hidx : c + (f' + 1 - 0) = c + 1 + (f' - 0) := by omega
        rw [hidx]; simp
      | succ b' =>
        refine le_trans ?_ (le_max_right _ _)
        have hb'lt : b' < f' + 1 := by omega
        refine le_trans ?_ (Finset.le_sup'
          (fun k : Fin (f' + 1) =>
            phase2BlockRatio p x n k.val c d (e + x * ((f' + 1 + d : ℕ) : ℝ)) f')
          (Finset.mem_univ ⟨b', hb'lt⟩))
        unfold phase2BlockRatio
        have hidx : c + (f' + 1 - (b' + 1)) = c + (f' - b') := by omega
        rw [hidx]
        apply le_of_eq
        congr 1
        push_cast
        ring

/-- Exact agreement between Section 4's phase-2 game tree `ratioPhase2(c, d, e, n - c - d)`
and Section 6's stop ratio `stopRatio(c, d, e)` whenever `c + d ≤ n`. -/
theorem ratioPhase2_eq_stopRatio {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) {n c d : ℕ}
    (hn : 0 < n) (hcd : c + d ≤ n) (e : ℝ) :
    ratioPhase2 p x n c d e (n - c - d) = stopRatio p x n c d e := by
  rw [ratioPhase2_eq_sup_phase2Block hp hx hn (n - c - d) c d e]
  unfold stopRatio
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun b _ => ?_
  have hb_le : b.val ≤ n - c - d := Nat.lt_succ_iff.mp b.isLt
  unfold phase2BlockRatio stopRatioAt stopAlg stopOpt
  have h1 : n - (c + (n - c - d - b.val)) = b.val + d := by omega
  have h2 : n - c - d + d = n - c := by omega
  have hsub : ((n - c - b.val : ℕ) : ℝ) = ((n - c : ℕ) : ℝ) - (b.val : ℝ) :=
    Nat.cast_sub (by omega)
  rw [h1, h2, hsub]
  congr 1
  ring

/-! ### Lemma 5 (, `main.tex:1089-1131`): Constant-Time `R(c, d, e)` -/

/-- Exact discrete-difference numerator polynomial `h(b)` (`main.tex:1104-1107`) scaled by `2 / x`:
for `1 ≤ b ≤ n - c - d`, `h(b)` has the same sign as `g(b) - g(b - 1)`. -/
noncomputable def stopDiffPoly (p x : ℝ) (n c d : ℕ) (e : ℝ) (b : ℝ) : ℝ :=
  -2 * e * (b + (d : ℝ))
    + p * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) - (c : ℝ) - (d : ℝ) - 2 * b + 1)
    - x * (b + (d : ℝ)) *
        (b * ((n : ℝ) - (c : ℝ) + (d : ℝ) + 1) -
          (1 + (d : ℝ)) * ((n : ℝ) - (c : ℝ) - (d : ℝ) + 1))

/-- Exact cross-difference identity (`main.tex:1104-1107`):
`(2 / x) * (ALG(b) OPT(b - 1) - ALG(b - 1) OPT(b)) = stopDiffPoly b`. -/
theorem stopDiffPoly_eq_cross_diff {p x : ℝ} (hx : 0 < x) {n c d b : ℕ}
    (hcd : c + d ≤ n) (hb1 : 1 ≤ b) (hbu : b ≤ n - c - d) (e : ℝ) :
    (2 / x) * (stopAlg p x n b c d e * stopOpt p x n (b - 1) d -
               stopAlg p x n (b - 1) c d e * stopOpt p x n b d) =
      stopDiffPoly p x n c d e (b : ℝ) := by
  unfold stopAlg stopOpt stopDiffPoly
  rw [optCostOfLong_eq, optCostOfLong_eq, baseCost_eq]
  have hnc : ((n - c : ℕ) : ℝ) = (n : ℝ) - (c : ℝ) := Nat.cast_sub (by omega)
  have hncb : ((n - c - b : ℕ) : ℝ) = (n : ℝ) - (c : ℝ) - (b : ℝ) := by
    rw [Nat.cast_sub (by omega), hnc]
  have hncb1 : ((n - c - (b - 1) : ℕ) : ℝ) = (n : ℝ) - (c : ℝ) - ((b : ℝ) - 1) := by
    rw [Nat.cast_sub (by omega), hnc, Nat.cast_sub hb1]; push_cast; ring
  have hbsub : ((b - 1 + d : ℕ) : ℝ) = (b : ℝ) - 1 + (d : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hb1]; push_cast; ring
  rw [hnc, hncb, hncb1, hbsub]
  push_cast
  have hx_ne : x ≠ 0 := hx.ne'
  field_simp
  ring

/-- Quadratic expansion `stopDiffPoly(b) = -A b² + B b + C` matching `main.tex:1117-1122`. -/
theorem stopDiffPoly_quad (p x : ℝ) (n c d : ℕ) (e b : ℝ) :
    stopDiffPoly p x n c d e b =
      -(x * ((n : ℝ) - (c : ℝ) + (d : ℝ) + 1)) * b ^ 2
      + (((n : ℝ) - 2 * (d : ℝ) ^ 2 - (c : ℝ) - (d : ℝ) + 1) * x -
          2 * p * (n : ℝ) * ((n : ℝ) + 1) - 2 * e) * b
      + (((n : ℝ) - (c : ℝ) - (d : ℝ) + 1) *
          (p * (n : ℝ) * ((n : ℝ) + 1) + x * (d : ℝ) * ((d : ℝ) + 1)) - 2 * (d : ℝ) * e) := by
  unfold stopDiffPoly
  ring

/-- Value of `stopDiffPoly` at `b = n - c - d` (`main.tex:1126`): always `≤ 0` when `c + d < n`
and `e ≥ 0`. -/
theorem stopDiffPoly_end_nonpos {p x : ℝ} (hp : 0 < p) (hx : 0 < x) {n c d : ℕ}
    (hcd : c + d < n) {e : ℝ} (he : 0 ≤ e) :
    stopDiffPoly p x n c d e ((n - c - d : ℕ) : ℝ) ≤ 0 := by
  have hsub : ((n - c - d : ℕ) : ℝ) = (n : ℝ) - (c : ℝ) - (d : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  rw [hsub]
  have hid :
      stopDiffPoly p x n c d e ((n : ℝ) - (c : ℝ) - (d : ℝ)) =
        -2 * e * ((n : ℝ) - (c : ℝ))
        - p * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) - (c : ℝ) - (d : ℝ) - 1)
        - x * ((n : ℝ) - (c : ℝ)) * ((n : ℝ) - (c : ℝ) + 1) *
            ((n : ℝ) - (c : ℝ) - (d : ℝ) - 1) := by
    unfold stopDiffPoly; ring
  rw [hid]
  have h1 : (1 : ℝ) ≤ (n : ℝ) - (c : ℝ) - (d : ℝ) := by
    have : c + d + 1 ≤ n := hcd
    have : (c : ℝ) + (d : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  have h2 : (0 : ℝ) ≤ (n : ℝ) - (c : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have h3 : (0 : ℝ) ≤ (n : ℝ) - (c : ℝ) - (d : ℝ) - 1 := by linarith
  have h4 : (0 : ℝ) ≤ 2 * e * ((n : ℝ) - (c : ℝ)) := by positivity
  have h5 : (0 : ℝ) ≤ p * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) - (c : ℝ) - (d : ℝ) - 1) := by
    positivity
  have h6 : (0 : ℝ) ≤ x * ((n : ℝ) - (c : ℝ)) * ((n : ℝ) - (c : ℝ) + 1) *
      ((n : ℝ) - (c : ℝ) - (d : ℝ) - 1) := by positivity
  linarith

private theorem stopRatioAt_le_iff {p x : ℝ} (hp : 0 < p) (hx : 0 < x) {n c d b : ℕ}
    (hn : 0 < n) (hcd : c + d ≤ n) (hb1 : 1 ≤ b) (hbu : b ≤ n - c - d) (e : ℝ) :
    stopRatioAt p x n (b - 1) c d e ≤ stopRatioAt p x n b c d e ↔
      0 ≤ stopDiffPoly p x n c d e (b : ℝ) := by
  rw [← stopDiffPoly_eq_cross_diff hx hcd hb1 hbu e]
  unfold stopRatioAt
  have ho1 := stopOpt_pos hp hx.le hn (b - 1) d
  have ho2 := stopOpt_pos hp hx.le hn b d
  rw [div_le_div_iff₀ ho1 ho2]
  have h2x : 0 < 2 / x := div_pos two_pos hx
  constructor
  · intro h
    have : 0 ≤ stopAlg p x n b c d e * stopOpt p x n (b - 1) d -
        stopAlg p x n (b - 1) c d e * stopOpt p x n b d := by linarith
    exact mul_nonneg h2x.le this
  · intro h
    have : 0 ≤ stopAlg p x n b c d e * stopOpt p x n (b - 1) d -
        stopAlg p x n (b - 1) c d e * stopOpt p x n b d :=
      nonneg_of_mul_nonneg_right h h2x
    linarith

/-- For `c + d < n` and `e ≥ 0`, `stopRatio` (maximum over `0 ≤ b ≤ n - c - d`) agrees
identically with the paper's `max_{0 ≤ b < n - c - d}` (`main.tex:1064`). -/
theorem stopRatio_eq_sup_lt {p x : ℝ} (hp : 0 < p) (hx : 0 < x) {n c d : ℕ}
    (hn : 0 < n) (hcd : c + d < n) {e : ℝ} (he : 0 ≤ e) :
    stopRatio p x n c d e =
      Finset.univ.sup'
        (by
          have : 0 < n - c - d := by omega
          exact ⟨⟨0, this⟩, Finset.mem_univ _⟩)
        (fun b : Fin (n - c - d) => stopRatioAt p x n b.val c d e) := by
  apply le_antisymm
  · rw [stopRatio_eq]
    apply Finset.sup'_le; intro b _
    by_cases hlt : b.val < n - c - d
    · let bf : Fin (n - c - d) := ⟨b.val, hlt⟩
      have hbeq : b.val = bf.val := rfl
      rw [hbeq]
      exact Finset.le_sup' (fun b' : Fin (n - c - d) => stopRatioAt p x n b'.val c d e)
        (Finset.mem_univ bf)
    · have hbeq : b.val = n - c - d := by omega
      rw [hbeq]
      have hpos : 1 ≤ n - c - d := by omega
      have hle : stopRatioAt p x n (n - c - d) c d e ≤
          stopRatioAt p x n (n - c - d - 1) c d e := by
        have hpoly := stopDiffPoly_end_nonpos hp hx hcd he
        unfold stopRatioAt
        have ho1 := stopOpt_pos hp hx.le hn (n - c - d) d
        have ho2 := stopOpt_pos hp hx.le hn (n - c - d - 1) d
        rw [div_le_div_iff₀ ho1 ho2]
        have hdiff := stopDiffPoly_eq_cross_diff (p := p) hx (by omega) hpos le_rfl e
        have h2x : 0 < 2 / x := div_pos two_pos hx
        nlinarith
      refine le_trans hle ?_
      let bf : Fin (n - c - d) := ⟨n - c - d - 1, by omega⟩
      have hbeq' : n - c - d - 1 = bf.val := rfl
      rw [hbeq']
      exact Finset.le_sup' (fun b' : Fin (n - c - d) => stopRatioAt p x n b'.val c d e)
        (Finset.mem_univ bf)
  · apply Finset.sup'_le; intro b _
    exact stopRatioAt_le_stopRatio p x n c d e (by omega)

private noncomputable def optStopBOfQuad (m : ℕ) (A B C : ℝ) : ℕ :=
  let Δ : ℝ := B ^ 2 + 4 * A * C
  if Δ ≤ 0 then 0
  else
    let b1 : ℝ := (B - Real.sqrt Δ) / (2 * A)
    let b2 : ℝ := (B + Real.sqrt Δ) / (2 * A)
    let fb2 : ℤ := ⌊b2⌋
    if (fb2 : ℝ) < max 0 b1 then 0
    else min m (Int.toNat fb2)

private theorem optStopBOfQuad_eq_zero_of_nonpos {m : ℕ} {a b c0 : ℝ}
    (ha : 0 < a) (hb : b < 0) (hc0 : c0 ≤ 0) :
    optStopBOfQuad m a b c0 = 0 := by
  dsimp only [optStopBOfQuad]
  split_ifs with hΔ hlt
  · rfl
  · rfl
  · push Not at hΔ
    have hb2_le0 : (b + Real.sqrt (b ^ 2 + 4 * a * c0)) / (2 * a) ≤ 0 := by
      have hsq : Real.sqrt (b ^ 2 + 4 * a * c0) ≤ -b := by
        have h1 : b ^ 2 + 4 * a * c0 ≤ (-b) ^ 2 := by nlinarith
        calc Real.sqrt (b ^ 2 + 4 * a * c0) ≤ Real.sqrt ((-b) ^ 2) := Real.sqrt_le_sqrt h1
          _ = -b := Real.sqrt_sq (by linarith)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have hfb2_le0 : ⌊(b + Real.sqrt (b ^ 2 + 4 * a * c0)) / (2 * a)⌋ ≤ 0 :=
      Int.floor_le_iff.mpr (by push_cast; linarith)
    have hto0 : Int.toNat ⌊(b + Real.sqrt (b ^ 2 + 4 * a * c0)) / (2 * a)⌋ = 0 :=
      Int.toNat_of_nonpos hfb2_le0
    simp [hto0]

private theorem optStopBOfQuad_eq_min_of_pos {m : ℕ} {a b c0 : ℝ}
    (ha : 0 < a) (hc0 : 0 < c0) :
    optStopBOfQuad m a b c0 =
      min m (Int.toNat ⌊(b + Real.sqrt (b ^ 2 + 4 * a * c0)) / (2 * a)⌋) := by
  dsimp only [optStopBOfQuad]
  have hd_pos : 0 < b ^ 2 + 4 * a * c0 := by positivity
  have hs_p : 0 < Real.sqrt (b ^ 2 + 4 * a * c0) := Real.sqrt_pos.mpr hd_pos
  have hs_s : (Real.sqrt (b ^ 2 + 4 * a * c0)) ^ 2 = b ^ 2 + 4 * a * c0 :=
    Real.sq_sqrt hd_pos.le
  have hb1_n : (b - Real.sqrt (b ^ 2 + 4 * a * c0)) / (2 * a) < 0 := by
    have : b ^ 2 < (Real.sqrt (b ^ 2 + 4 * a * c0)) ^ 2 := by rw [hs_s]; nlinarith
    exact div_neg_of_neg_of_pos (by nlinarith [hs_p]) (by linarith)
  have hb2_p : 0 < (b + Real.sqrt (b ^ 2 + 4 * a * c0)) / (2 * a) := by
    have : (-b) ^ 2 < (Real.sqrt (b ^ 2 + 4 * a * c0)) ^ 2 := by rw [hs_s]; nlinarith
    exact div_pos (by nlinarith [hs_p]) (by linarith)
  have hfl_nn : (0 : ℝ) ≤ (⌊(b + Real.sqrt (b ^ 2 + 4 * a * c0)) / (2 * a)⌋ : ℝ) := by
    exact_mod_cast Int.floor_nonneg.mpr hb2_p.le
  have hnot_d : ¬ (b ^ 2 + 4 * a * c0 ≤ 0) := by linarith
  have hnot_l : ¬ ((⌊(b + Real.sqrt (b ^ 2 + 4 * a * c0)) / (2 * a)⌋ : ℝ) <
      max 0 ((b - Real.sqrt (b ^ 2 + 4 * a * c0)) / (2 * a))) := by
    rw [max_eq_left hb1_n.le]; linarith
  simp only [hnot_d, hnot_l, ↓reduceIte]

/-- Constant-time closed-form maximizer `b*` of `b ↦ stopRatioAt p x n b c d e` over
`0 ≤ b ≤ n - c - d` (`main.tex:1117-1130`). -/
noncomputable def optStopB (p x : ℝ) (n c d : ℕ) (e : ℝ) : ℕ :=
  if c + d ≥ n then 0
  else
    let A : ℝ := x * ((n : ℝ) - (c : ℝ) + (d : ℝ) + 1)
    let B : ℝ := ((n : ℝ) - 2 * (d : ℝ) ^ 2 - (c : ℝ) - (d : ℝ) + 1) * x -
        2 * p * (n : ℝ) * ((n : ℝ) + 1) - 2 * e
    let C : ℝ := ((n : ℝ) - (c : ℝ) - (d : ℝ) + 1) *
        (p * (n : ℝ) * ((n : ℝ) + 1) + x * (d : ℝ) * ((d : ℝ) + 1)) - 2 * (d : ℝ) * e
    optStopBOfQuad (n - c - d) A B C

/-- Feasibility bound `optStopB p x n c d e ≤ n - c - d`. -/
theorem optStopB_le (p x : ℝ) (n c d : ℕ) (e : ℝ) :
    optStopB p x n c d e ≤ n - c - d := by
  dsimp only [optStopB, optStopBOfQuad]
  split_ifs <;> simp

/-- Exact correctness of the closed-form maximizer `optStopB`: it achieves `stopRatio(c, d, e)`
for every `c + d ≤ n`, `e : ℝ`, `p > 0`, `x > 0`, `n ≥ 1`. -/
theorem stopRatioAt_optStopB {p x : ℝ} (hp : 0 < p) (hx : 0 < x) {n c d : ℕ}
    (hn : 0 < n) (hcd : c + d ≤ n) (e : ℝ) :
    stopRatioAt p x n (optStopB p x n c d e) c d e = stopRatio p x n c d e := by
  by_cases hge : c + d ≥ n
  · have hzero : n - c - d = 0 := by omega
    have hopt0 : optStopB p x n c d e = 0 := by unfold optStopB; simp [hge]
    rw [hopt0]
    apply le_antisymm
    · exact stopRatioAt_le_stopRatio p x n c d e (Nat.zero_le _)
    · rw [stopRatio_eq]
      apply Finset.sup'_le; intro b _
      have hb0 : b.val = 0 := by omega
      rw [hb0]
  · push Not at hge
    set A : ℝ := x * ((n : ℝ) - (c : ℝ) + (d : ℝ) + 1)
    set B : ℝ := ((n : ℝ) - 2 * (d : ℝ) ^ 2 - (c : ℝ) - (d : ℝ) + 1) * x -
        2 * p * (n : ℝ) * ((n : ℝ) + 1) - 2 * e
    set C : ℝ := ((n : ℝ) - (c : ℝ) - (d : ℝ) + 1) *
        (p * (n : ℝ) * ((n : ℝ) + 1) + x * (d : ℝ) * ((d : ℝ) + 1)) - 2 * (d : ℝ) * e
    set Δ : ℝ := B ^ 2 + 4 * A * C
    have hncd_pos : (1 : ℝ) ≤ (n : ℝ) - (c : ℝ) - (d : ℝ) := by
      have : (c : ℝ) + (d : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hge
      linarith
    have hA_pos : 0 < A := by
      dsimp only [A]
      have : 0 < (n : ℝ) - (c : ℝ) + (d : ℝ) + 1 := by
        have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
        linarith
      positivity
    have hC_nonpos_imp_B_neg : C ≤ 0 → B < 0 := by
      intro hC
      have hd_pos : 0 < d := by
        by_contra hd0
        have hd0' : d = 0 := by omega
        subst hd0'
        dsimp only [C] at hC
        simp only [Nat.cast_zero, sub_zero, mul_zero] at hC
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hpos : 0 < ((n : ℝ) - (c : ℝ) + 1) * (p * (n : ℝ) * ((n : ℝ) + 1)) := by
          have : 0 < (n : ℝ) - (c : ℝ) + 1 := by linarith
          positivity
        linarith
      have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      have h2de : ((n : ℝ) - (c : ℝ) - (d : ℝ) + 1) *
          (p * (n : ℝ) * ((n : ℝ) + 1) + x * (d : ℝ) * ((d : ℝ) + 1)) ≤ 2 * (d : ℝ) * e := by
        dsimp only [C] at hC; linarith
      have hdB_le : (d : ℝ) * B ≤
          -(d : ℝ) * x * ((d : ℝ) * ((n : ℝ) - (c : ℝ) - (d : ℝ) + 1) + 2 * (d : ℝ) ^ 2) -
          p * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) - (c : ℝ) + (d : ℝ) + 1) := by
        dsimp only [B]; nlinarith
      have hneg1 : 0 < (d : ℝ) * x *
          ((d : ℝ) * ((n : ℝ) - (c : ℝ) - (d : ℝ) + 1) + 2 * (d : ℝ) ^ 2) := by
        have : 0 < (n : ℝ) - (c : ℝ) - (d : ℝ) + 1 := by linarith
        positivity
      have hneg2 : 0 < p * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) - (c : ℝ) + (d : ℝ) + 1) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have : 0 < (n : ℝ) - (c : ℝ) + (d : ℝ) + 1 := by linarith
        positivity
      nlinarith
    have hmax_at_zero :
        (∀ k : ℕ, 1 ≤ k → k ≤ n - c - d → stopDiffPoly p x n c d e (k : ℝ) ≤ 0) →
        stopRatioAt p x n 0 c d e = stopRatio p x n c d e := by
      intro hneg
      have hdec : ∀ k : ℕ, k ≤ n - c - d →
          stopRatioAt p x n k c d e ≤ stopRatioAt p x n 0 c d e := by
        intro k
        induction k with
        | zero => intro _; exact le_rfl
        | succ k' ih =>
          intro hk
          refine le_trans ?_ (ih (by omega))
          have h1 := hneg (k' + 1) (by omega) hk
          have hiff := stopRatioAt_le_iff hp hx hn hcd (by omega : 1 ≤ k' + 1) hk e
          by_contra hgt
          push Not at hgt
          have hpos := hiff.mp hgt.le
          have heq_zero : stopDiffPoly p x n c d e ((k' + 1 : ℕ) : ℝ) = 0 := le_antisymm h1 hpos
          have hcross := stopDiffPoly_eq_cross_diff (p := p) hx hcd (by omega : 1 ≤ k' + 1) hk e
          rw [heq_zero] at hcross
          have h2x : (2 / x) ≠ 0 := (div_pos two_pos hx).ne'
          have hmul0 : stopAlg p x n (k' + 1) c d e * stopOpt p x n k' d -
              stopAlg p x n k' c d e * stopOpt p x n (k' + 1) d = 0 := by
            have := (mul_eq_zero.mp hcross).resolve_left h2x
            simpa using this
          unfold stopRatioAt at hgt
          have ho1 := stopOpt_pos hp hx.le hn k' d
          have ho2 := stopOpt_pos hp hx.le hn (k' + 1) d
          rw [div_lt_div_iff₀ ho1 ho2] at hgt
          linarith
      apply le_antisymm
      · exact stopRatioAt_le_stopRatio p x n c d e (Nat.zero_le _)
      · rw [stopRatio_eq]
        apply Finset.sup'_le; intro b _
        exact hdec b.val (Nat.lt_succ_iff.mp b.isLt)
    have hnotge : ¬ (c + d ≥ n) := by omega
    have hopt_quad : optStopB p x n c d e = optStopBOfQuad (n - c - d) A B C := by
      unfold optStopB; simp only [hnotge, ↓reduceIte]; rfl
    by_cases hC : C ≤ 0
    · have hB_neg : B < 0 := hC_nonpos_imp_B_neg hC
      have hopt0 : optStopB p x n c d e = 0 := by
        rw [hopt_quad]
        exact optStopBOfQuad_eq_zero_of_nonpos hA_pos hB_neg hC
      rw [hopt0]
      apply hmax_at_zero
      intro k hk _
      rw [stopDiffPoly_quad]
      have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1 : 0 < A * (k : ℝ) ^ 2 := by positivity
      have h2 : B * (k : ℝ) < 0 := mul_neg_of_neg_of_pos hB_neg (by linarith)
      dsimp only [A, B, C] at h1 h2 hC
      linarith
    · push Not at hC
      have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
      set s := Real.sqrt Δ
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ_pos
      have hs_sq : s ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
      set b1 := (B - s) / (2 * A)
      set b2 := (B + s) / (2 * A)
      have hb1_neg : b1 < 0 := by
        have hlt : B < s := by
          have hsq : B ^ 2 < s ^ 2 := by rw [hs_sq]; dsimp only [Δ]; nlinarith
          nlinarith [hs_pos]
        dsimp only [b1]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
      have hb2_pos : 0 < b2 := by
        have hlt : -B < s := by
          have hsq : (-B) ^ 2 < s ^ 2 := by rw [hs_sq]; dsimp only [Δ]; nlinarith
          nlinarith [hs_pos]
        dsimp only [b2]; exact div_pos (by linarith) (by linarith)
      have hfb2_nn : 0 ≤ ⌊b2⌋ := Int.floor_nonneg.mpr hb2_pos.le
      set bOpt := min (n - c - d) (Int.toNat ⌊b2⌋)
      have hopt_eq : optStopB p x n c d e = bOpt := by
        rw [hopt_quad]
        exact optStopBOfQuad_eq_min_of_pos hA_pos hC
      rw [hopt_eq]
      have hfac_gen : ∀ (a b c0 sr r1 r2 t : ℝ), a ≠ 0 → sr ^ 2 = b ^ 2 + 4 * a * c0 →
          r1 = (b - sr) / (2 * a) → r2 = (b + sr) / (2 * a) →
          -a * t ^ 2 + b * t + c0 = a * (t - r1) * (r2 - t) := by
        intro a b c0 sr r1 r2 t ha hsr hr1 hr2
        rw [hr1, hr2]
        field_simp
        linarith [hsr]
      have hfac : ∀ t : ℝ, stopDiffPoly p x n c d e t = A * (t - b1) * (b2 - t) := by
        intro t
        rw [stopDiffPoly_quad]
        exact hfac_gen A B C s b1 b2 t hA_pos.ne' hs_sq rfl rfl
      have hbOpt_le : bOpt ≤ n - c - d := min_le_left _ _
      have hbOpt_le_b2 : (bOpt : ℝ) ≤ b2 := by
        have h1 : bOpt ≤ Int.toNat ⌊b2⌋ := min_le_right _ _
        have h2 : (bOpt : ℝ) ≤ (Int.toNat ⌊b2⌋ : ℝ) := Nat.cast_le.mpr h1
        have h3 : (Int.toNat ⌊b2⌋ : ℝ) = (⌊b2⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hfb2_nn
        linarith [Int.floor_le b2]
      have hinc : ∀ k : ℕ, k ≤ bOpt →
          stopRatioAt p x n k c d e ≤ stopRatioAt p x n bOpt c d e := by
        intro k hk
        have hstep : ∀ j : ℕ, k ≤ j → j < bOpt →
            stopRatioAt p x n j c d e ≤ stopRatioAt p x n (j + 1) c d e := by
          intro j _ hj
          have hj_le : j + 1 ≤ n - c - d := by omega
          apply (stopRatioAt_le_iff hp hx hn hcd (b := j + 1) (by omega) hj_le e).mpr
          rw [hfac]
          have h1 : 0 < ((j + 1 : ℕ) : ℝ) - b1 := by
            have : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
          have h2 : 0 ≤ b2 - ((j + 1 : ℕ) : ℝ) := by
            have : ((j + 1 : ℕ) : ℝ) ≤ (bOpt : ℝ) := Nat.cast_le.mpr (by omega)
            linarith
          positivity
        have hchain : ∀ (g : ℕ → ℝ) (k₁ k₂ : ℕ), k₁ ≤ k₂ →
            (∀ j, k₁ ≤ j → j < k₂ → g j ≤ g (j + 1)) → g k₁ ≤ g k₂ := by
          intro g k₁ k₂ hle hs
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
          induction t with
          | zero => simp
          | succ t' iht =>
            refine le_trans (iht (by omega) (fun j h1 h2 => hs j h1 (by omega))) ?_
            rw [← Nat.add_assoc]
            exact hs (k₁ + t') (by omega) (by omega)
        exact hchain (fun j => stopRatioAt p x n j c d e) k bOpt hk hstep
      have hdec : ∀ k : ℕ, bOpt ≤ k → k ≤ n - c - d →
          stopRatioAt p x n k c d e ≤ stopRatioAt p x n bOpt c d e := by
        intro k hbk hkn
        have hstep : ∀ j : ℕ, bOpt ≤ j → j < k →
            stopRatioAt p x n (j + 1) c d e ≤ stopRatioAt p x n j c d e := by
          intro j hbj hjk
          have hlt_b2 : b2 < ((j + 1 : ℕ) : ℝ) := by
            have hlt_ncd : bOpt < n - c - d := by omega
            have hbe : bOpt = Int.toNat ⌊b2⌋ := by
              dsimp only [bOpt] at hlt_ncd ⊢
              rcases min_cases (n - c - d) (Int.toNat ⌊b2⌋) with ⟨hm, _⟩ | ⟨hm, _⟩
              · omega
              · exact hm
            have h1 : (⌊b2⌋ : ℝ) + 1 ≤ ((j + 1 : ℕ) : ℝ) := by
              have h2 : (Int.toNat ⌊b2⌋ : ℝ) = (⌊b2⌋ : ℝ) := by
                exact_mod_cast Int.toNat_of_nonneg hfb2_nn
              have h3 : (bOpt : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hbj
              rw [← h2, ← hbe]; push_cast; linarith
            linarith [Int.lt_floor_add_one b2]
          have hpoly_neg : stopDiffPoly p x n c d e ((j + 1 : ℕ) : ℝ) < 0 := by
            rw [hfac]
            have h1 : 0 < ((j + 1 : ℕ) : ℝ) - b1 := by
              have : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
            have h2 : b2 - ((j + 1 : ℕ) : ℝ) < 0 := by linarith
            exact mul_neg_of_pos_of_neg (mul_pos hA_pos h1) h2
          have hiff := stopRatioAt_le_iff hp hx hn hcd (by omega : 1 ≤ j + 1) (by omega) e
          exact le_of_not_gt fun hgt => not_lt.mpr (hiff.mp hgt.le) hpoly_neg
        have hchain : ∀ (g : ℕ → ℝ) (k₁ k₂ : ℕ), k₁ ≤ k₂ →
            (∀ j, k₁ ≤ j → j < k₂ → g (j + 1) ≤ g j) → g k₂ ≤ g k₁ := by
          intro g k₁ k₂ hle hs
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
          induction t with
          | zero => simp
          | succ t' iht =>
            refine le_trans ?_ (iht (by omega) (fun j h1 h2 => hs j h1 (by omega)))
            rw [← Nat.add_assoc]
            exact hs (k₁ + t') (by omega) (by omega)
        exact hchain (fun j => stopRatioAt p x n j c d e) bOpt k hbk hstep
      apply le_antisymm
      · exact stopRatioAt_le_stopRatio p x n c d e hbOpt_le
      · rw [stopRatio_eq]
        apply Finset.sup'_le; intro b _
        rcases le_total b.val bOpt with hle | hge'
        · exact hinc b.val hle
        · exact hdec b.val hge' (Nat.lt_succ_iff.mp b.isLt)

/-- Constant-time `TimeM ℕ` computation of the stop ratio `R(c, d, e)` (`main.tex:1089-1131`),
charging 20 unit real-RAM ticks for the closed-form quadratic root, floor, and evaluation. -/
noncomputable def computeStopRatioM (p x : ℝ) (n c d : ℕ) (e : ℝ) : TimeM ℕ ℝ := do
  TimeM.tick 20
  let b := optStopB p x n c d e
  pure (stopRatioAt p x n b c d e)

/-- Exact time cost of `computeStopRatioM`: always `20` ticks. -/
theorem computeStopRatioM_time (p x : ℝ) (n c d : ℕ) (e : ℝ) :
    (computeStopRatioM p x n c d e).time = 20 := by
  simp [computeStopRatioM]

/-- Lemma 5 (, `main.tex:1089-1091`): `computeStopRatioM` computes the exact stop
ratio `R(c, d, e)` in constant time (`20` unit real-RAM ticks, independent of `n`). -/
theorem lem_stopRatio_constTime {p x : ℝ} (hp : 0 < p) (hx : 0 < x) {n c d : ℕ}
    (hn : 0 < n) (hcd : c + d ≤ n) (e : ℝ) :
    (computeStopRatioM p x n c d e).ret = stopRatio p x n c d e ∧
    (computeStopRatioM p x n c d e).time = 20 := by
  refine ⟨?_, computeStopRatioM_time p x n c d e⟩
  simp only [computeStopRatioM, TimeM.ret_bind, TimeM.ret_pure]
  exact stopRatioAt_optStopB hp hx hn hcd e

/-! ### Grid Paths and Minimax Equivalence (`main.tex:1035-1065`) -/

/-- Minimum stop ratio along a grid path starting at `(c, d, e)` and following a sequence of
adversary responses (`short` = down step `c → c + 1`, `long` = right step `d → d + 1`),
updating test cost by `e ← e + (n - c)` at each step (`main.tex:1055`). -/
noncomputable def pathMinStopRatioFrom (p x : ℝ) (n : ℕ) :
    ℕ → ℕ → ℝ → List JobType → ℝ
  | c, d, e, [] => stopRatio p x n c d e
  | c, d, e, .short :: rest =>
      min (stopRatio p x n c d e)
        (pathMinStopRatioFrom p x n (c + 1) d (e + ((n - c : ℕ) : ℝ)) rest)
  | c, d, e, .long :: rest =>
      min (stopRatio p x n c d e)
        (pathMinStopRatioFrom p x n c (d + 1) (e + ((n - c : ℕ) : ℝ)) rest)

/-- Empty-path equation for `pathMinStopRatioFrom`. -/
@[simp] theorem pathMinStopRatioFrom_nil (p x : ℝ) (n c d : ℕ) (e : ℝ) :
    pathMinStopRatioFrom p x n c d e [] = stopRatio p x n c d e := by rfl

/-- Short-step equation for `pathMinStopRatioFrom`. -/
@[simp] theorem pathMinStopRatioFrom_cons_short (p x : ℝ) (n c d : ℕ) (e : ℝ)
    (rest : List JobType) :
    pathMinStopRatioFrom p x n c d e (.short :: rest) =
      min (stopRatio p x n c d e)
        (pathMinStopRatioFrom p x n (c + 1) d (e + ((n - c : ℕ) : ℝ)) rest) := by rfl

/-- Long-step equation for `pathMinStopRatioFrom`. -/
@[simp] theorem pathMinStopRatioFrom_cons_long (p x : ℝ) (n c d : ℕ) (e : ℝ)
    (rest : List JobType) :
    pathMinStopRatioFrom p x n c d e (.long :: rest) =
      min (stopRatio p x n c d e)
        (pathMinStopRatioFrom p x n c (d + 1) (e + ((n - c : ℕ) : ℝ)) rest) := by rfl

/-- Minimum stop ratio along a full grid path `P : Fin n → JobType` from the root `(0, 0, 0)` to
a final cell `c + d = n`. -/
noncomputable def pathMinStopRatio (p x : ℝ) {n : ℕ} (P : Fin n → JobType) : ℝ :=
  pathMinStopRatioFrom p x n 0 0 0 ((List.finRange n).map P)

/-- Defining formula for `pathMinStopRatio`. -/
theorem pathMinStopRatio_eq (p x : ℝ) {n : ℕ} (P : Fin n → JobType) :
    pathMinStopRatio p x P = pathMinStopRatioFrom p x n 0 0 0 ((List.finRange n).map P) := by rfl

/-- Exact minimax equivalence between Section 4's two-phase adaptive game tree `ratioTwoPhase'`
and the maximum over all grid paths of the path's minimum stop ratio. -/
theorem ratioTwoPhase'_eq_sup_pathMinStopRatioFrom {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x)
    {n : ℕ} (hn : 0 < n) (f : ℕ) : ∀ (c d : ℕ) (e : ℝ), c + d + f = n →
    ratioTwoPhase' p x n c d e f =
      Finset.univ.sup' Finset.univ_nonempty (fun P : Fin f → JobType =>
        pathMinStopRatioFrom p x n c d e ((List.finRange f).map P)) := by
  induction f with
  | zero =>
    intro c d e hsum
    rw [ratioTwoPhase'_zero]
    have hcd : c + d ≤ n := by omega
    have hst := ratioPhase2_eq_stopRatio hp hx hn hcd e
    have h0 : n - c - d = 0 := by omega
    rw [h0, ratioPhase2_zero] at hst
    rw [hst]
    apply le_antisymm
    · refine le_trans ?_ (Finset.le_sup' (fun P : Fin 0 → JobType =>
        pathMinStopRatioFrom p x n c d e ((List.finRange 0).map P))
        (Finset.mem_univ (fun i => i.elim0)))
      simp
    · apply Finset.sup'_le; intro P _
      simp
  | succ f' ih =>
    intro c d e hsum
    rw [ratioTwoPhase'_succ]
    have hcd : c + d ≤ n := by omega
    have hncd : n - c - d = f' + 1 := by omega
    have hnc : f' + 1 + d = n - c := by omega
    have hph2 : ratioPhase2 p x n c d e (f' + 1) = stopRatio p x n c d e := by
      rw [← hncd]; exact ratioPhase2_eq_stopRatio hp hx hn hcd e
    rw [hph2, hnc, ih (c + 1) d _ (by omega), ih c (d + 1) _ (by omega)]
    rw [min_comm, min_max_distrib_left]
    apply le_antisymm
    · apply max_le
      · obtain ⟨P', _, hP'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun Q : Fin f' → JobType =>
            pathMinStopRatioFrom p x n (c + 1) d (e + ((n - c : ℕ) : ℝ))
              ((List.finRange f').map Q))
        rw [hP']
        let P : Fin (f' + 1) → JobType := Fin.cons .short P'
        have hmap : (List.finRange (f' + 1)).map P = .short :: (List.finRange f').map P' := by
          rw [List.finRange_succ, List.map_cons, List.map_map]
          simp [P, Function.comp_def]
        have hval : pathMinStopRatioFrom p x n c d e ((List.finRange (f' + 1)).map P) =
            min (stopRatio p x n c d e)
              (pathMinStopRatioFrom p x n (c + 1) d (e + ((n - c : ℕ) : ℝ))
                ((List.finRange f').map P')) := by
          rw [hmap]; rfl
        rw [← hval]
        exact Finset.le_sup' (fun Q : Fin (f' + 1) → JobType =>
          pathMinStopRatioFrom p x n c d e ((List.finRange (f' + 1)).map Q)) (Finset.mem_univ P)
      · obtain ⟨P', _, hP'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun Q : Fin f' → JobType =>
            pathMinStopRatioFrom p x n c (d + 1) (e + ((n - c : ℕ) : ℝ))
              ((List.finRange f').map Q))
        rw [hP']
        let P : Fin (f' + 1) → JobType := Fin.cons .long P'
        have hmap : (List.finRange (f' + 1)).map P = .long :: (List.finRange f').map P' := by
          rw [List.finRange_succ, List.map_cons, List.map_map]
          simp [P, Function.comp_def]
        have hval : pathMinStopRatioFrom p x n c d e ((List.finRange (f' + 1)).map P) =
            min (stopRatio p x n c d e)
              (pathMinStopRatioFrom p x n c (d + 1) (e + ((n - c : ℕ) : ℝ))
                ((List.finRange f').map P')) := by
          rw [hmap]; rfl
        rw [← hval]
        exact Finset.le_sup' (fun Q : Fin (f' + 1) → JobType =>
          pathMinStopRatioFrom p x n c d e ((List.finRange (f' + 1)).map Q)) (Finset.mem_univ P)
    · apply Finset.sup'_le; intro P _
      have hmap : (List.finRange (f' + 1)).map P =
          P 0 :: (List.finRange f').map (fun i => P i.succ) := by
        rw [List.finRange_succ, List.map_cons, List.map_map]
        rfl
      rw [hmap]
      cases h0 : P 0 with
      | short =>
        refine le_trans ?_ (le_max_left _ _)
        simp only [pathMinStopRatioFrom]
        apply min_le_min le_rfl
        exact Finset.le_sup' (fun Q : Fin f' → JobType =>
          pathMinStopRatioFrom p x n (c + 1) d (e + ((n - c : ℕ) : ℝ))
            ((List.finRange f').map Q)) (Finset.mem_univ (fun i => P i.succ))
      | long =>
        refine le_trans ?_ (le_max_right _ _)
        simp only [pathMinStopRatioFrom]
        apply min_le_min le_rfl
        exact Finset.le_sup' (fun Q : Fin f' → JobType =>
          pathMinStopRatioFrom p x n c (d + 1) (e + ((n - c : ℕ) : ℝ))
            ((List.finRange f').map Q)) (Finset.mem_univ (fun i => P i.succ))

/-- Root minimax equivalence: the optimal two-phase adaptive competitive ratio equals the maximum
over all grid paths `P : Fin n → JobType` of `pathMinStopRatio p x P`. -/
theorem ratioTwoPhase'_eq_sup_pathMinStopRatio {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x)
    {n : ℕ} (hn : 0 < n) :
    ratioTwoPhase' p x n 0 0 0 n =
      Finset.univ.sup' Finset.univ_nonempty (fun P : Fin n → JobType => pathMinStopRatio p x P) :=
  ratioTwoPhase'_eq_sup_pathMinStopRatioFrom hp hx hn n 0 0 0 (by omega)

end Papers.arxiv_2005_03394
