module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yacine Al-Najjar, Walid Ben-Ameur, Jeremie
   Leguay, "On the Approximability of Robust Network Design", arXiv:2009.12291,
   https://arxiv.org/abs/2009.12291, DOI: https://doi.org/10.1016/j.tcs.2021.01.026. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.FineGrained.PowerTime
public import CslibFrontier.Computability.PCP.Approximation.MaxExactThreeSAT
public import Papers.arxiv_2009_12291.RecursiveGadget

import CslibFrontier.Computability.Complexity.FineGrained.FunctionRates
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.PCP.Encoded.GapTheorem
import CslibFrontier.Computability.PCP.Encoded.Power
import CslibFrontier.Foundations.Combinatorics.Expander.AffineFamily
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dinur PCP Polynomial Clause-Blowup and Power-Exponential Hardness (`arXiv:2009.12291`)

This module formalizes the `log n / log log n` ratio, Dinur's executable polynomial-time PCP
reduction `pcpReduce` from 3-SAT to `GapExactThreeSAT pcpSoundness` with an explicit polynomial
clause-count blowup bound, and the resulting power-exponential-time inapproximability of
`GapExactThreeSAT pcpSoundness` under both **Conjecture 3.1 (ETH)** and the
**Satisfiability Hypothesis (SH)** (used by `EthHardness.lean` to prove **Theorem 3.1**).

## Main definitions

* `Papers.«arxiv-2009.12291».logLogRatio`: the canonical ratio
  `log (max 16 n) / log (log (max 16 n))`,
  which equals `log n / log (log n)` for all `n ≥ 16` and is strictly greater than `1` for all `n`.
* `Papers.«arxiv-2009.12291».pcpReduce`: Dinur's executable polynomial-time PCP reduction from
  3-SAT to `GapExactThreeSAT pcpSoundness`, with explicit polynomial clause-count blowup.
* `Papers.«arxiv-2009.12291».pcpBlowupExp`: explicit polynomial clause-count blowup exponent of
  `pcpReduce`.

## Main results

* `Papers.«arxiv-2009.12291».pcpReduce_polyTime_and_size`: polynomial-time and polynomial
  clause-blowup certificate for Dinur's PCP reduction to `GapExactThreeSAT pcpSoundness`.
* `Papers.«arxiv-2009.12291».gapExactThreeSAT_not_powerExpTime_eth`,
  `Papers.«arxiv-2009.12291».gapExactThreeSAT_not_powerExpTime_sh`: no power-exponential-time
  separator of `GapExactThreeSAT pcpSoundness` with exponent `β < 1 / pcpBlowupExp` exists under
  `ETH` or `SH`.
-/

public section

namespace Papers.arxiv_2009_12291

open Finset PaperLib PaperLib.RobustNetwork Cslib.Logic.PL Cslib.Complexity
open Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Well-posed `log n / log log n` ratio -/

/-- The ratio `log (max 16 n) / log (log (max 16 n))`, which agrees identically with
`log n / log (log n)` for all `n ≥ 16` and stays strictly above `1` for all `n : ℕ`. -/
noncomputable def logLogRatio (n : ℕ) : ℝ :=
  Real.log (max 16 n : ℝ) / Real.log (Real.log (max 16 n : ℝ))

theorem logLogRatio_eq_of_ge {n : ℕ} (hn : 16 ≤ n) :
    logLogRatio n = Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
  have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  simp [logLogRatio, max_eq_right h16]

theorem log_two_gt_half : (1 : ℝ) / 2 < Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

theorem log_sixteen_gt_exp_one : Real.exp 1 < Real.log 16 := by
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : (2.77 : ℝ) < 4 * Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h3 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith

theorem one_lt_logLogRatio (n : ℕ) : 1 < logLogRatio n := by
  have h16 : (16 : ℝ) ≤ (max 16 n : ℝ) := le_max_left _ _
  have hlog_ge : Real.log 16 ≤ Real.log (max 16 n : ℝ) := Real.log_le_log (by norm_num) h16
  have hlog_gt_e : Real.exp 1 < Real.log (max 16 n : ℝ) :=
    lt_of_lt_of_le log_sixteen_gt_exp_one hlog_ge
  have hlog_pos : 0 < Real.log (max 16 n : ℝ) := lt_trans (Real.exp_pos 1) hlog_gt_e
  have hll_pos : 0 < Real.log (Real.log (max 16 n : ℝ)) := by
    have : (1 : ℝ) < Real.log (Real.log (max 16 n : ℝ)) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hlog_gt_e
    linarith
  rw [logLogRatio, one_lt_div hll_pos]
  linarith [Real.log_le_sub_one_of_pos hlog_pos]

/-! ### 2. Dinur PCP reduction `pcpReduce` and its polynomial clause-count blowup -/

private noncomputable def allPairs (α : Type) [Fintype α] : List (α × α) :=
  (Finset.univ : Finset (α × α)).toList

private theorem mem_allPairs {α : Type} [Fintype α] (p : α × α) : p ∈ allPairs α :=
  Finset.mem_toList.2 (Finset.mem_univ p)

private theorem length_allPairs (α : Type) [Fintype α] :
    (allPairs α).length = Fintype.card α ^ 2 := by
  simp [allPairs, Fintype.card_prod, sq]

/-- All ordered pairs of symbols from the 128-symbol PCP alphabet `Bool × (Fin 6 → Bool)`. -/
noncomputable def pcpPairs : List ((Bool × (Fin 6 → Bool)) × (Bool × (Fin 6 → Bool))) :=
  allPairs (Bool × (Fin 6 → Bool))

/-- Executable polynomial-time PCP reduction from width-`≤ 3` CNF formulas to
`GapExactThreeSAT pcpSoundness`. -/
noncomputable def pcpReduce (φ : CNF ℕ) : CNF ℕ :=
  GapExactThreeSAT.reduce
    (toThreeSAT (Graph.toCNF (Fin.consEquiv fun _ : Fin 7 => Bool) pcpPairs (gapGraph φ)))

/-- Fixed multiplicative edge-growth factor of a single arithmetic amplification round. -/
private noncomputable def ampEdgeFactor : ℕ :=
  2 * Nat.card (Graph.PowerLabel
      (Cslib.RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257)
      ConstraintGraph.Amplification.Arithmetic.walkLength
      ConstraintGraph.Amplification.Arithmetic.killRate) *
    Nat.card (Fin 5 × Cslib.PCP.HadamardTester.Rand
      (Graph.PowerAlphabet
        (Cslib.RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257)
        SelectedAlphabet
        ConstraintGraph.Amplification.Arithmetic.walkLength)) * 6

/-- Fixed edge-growth factor of selected composition from `Fin 3 → Bool`. -/
private noncomputable def selEdgeFactor : ℕ :=
  Nat.card (Fin 5 × Cslib.PCP.HadamardTester.Rand (Fin 3 → Bool)) * 6

/-- Explicit polynomial clause-count exponent of `pcpReduce`. -/
noncomputable def pcpBlowupExp : ℕ :=
  Nat.clog 2 ampEdgeFactor + 1

theorem one_le_pcpBlowupExp : 1 ≤ pcpBlowupExp := by
  unfold pcpBlowupExp; omega

section AmpEdgeBounds

private local instance instFinEnumZMod257 : FinEnum (ZMod 257) :=
  FinEnum.ofEquiv (Fin 257) (ZMod.finEquiv 257).toEquiv.symm

attribute [local instance] Cslib.PCP.HadamardTester.instFinEnumBool
  Cslib.PCP.HadamardTester.Rand.finEnum Graph.SelectedComposeSlot.finEnum

private theorem composeSelectedEnumerated_edges_length (φ : CNF ℕ) :
    (Graph.ofCompactCNF φ.to3CNF).composeSelectedEnumerated.edges.length =
      3 * selEdgeFactor * φ.to3CNF.length := by
  have h0_edges : (Graph.ofCompactCNF φ.to3CNF).edges.length = φ.to3CNF.length * 3 := by
    simp [Graph.ofCompactCNF, Graph.ofCNF, CNF.compact, CNF.relabel, List.product,
      List.length_flatMap]
  rw [Graph.length_edges_composeSelectedEnumerated, h0_edges, Fintype.card_eq_nat_card]
  dsimp only [selEdgeFactor]
  ring

private theorem gapGraph_edges_length (φ : CNF ℕ) :
    let g₁ := (Graph.ofCompactCNF φ.to3CNF).composeSelectedEnumerated
    (gapGraph φ).edges.length =
      ampEdgeFactor ^ (Nat.clog 2 g₁.edges.length) * g₁.edges.length := by
  have hiter : ∀ (k : ℕ) (g : Graph (SelectedAlphabet → SelectedAlphabet → Bool)),
      (Graph.amplifyIter (fun _ _ => true) Cslib.RotationMap.arithmeticExpanderRotate
        ConstraintGraph.Amplification.Arithmetic.walkLength
        ConstraintGraph.Amplification.Arithmetic.killRate k g).edges.length =
      ampEdgeFactor ^ k * g.edges.length := by
    intro k
    induction k with
    | zero =>
        intro g
        unfold Graph.amplifyIter
        simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
    | succ k ih =>
        intro g
        unfold Graph.amplifyIter
        rw [Function.iterate_succ_apply']
        have hstep := Graph.length_edges_amplify (α := SelectedAlphabet)
          (D := Cslib.RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257)
          id (fun _ _ => true) Cslib.RotationMap.arithmeticExpanderRotate
          ConstraintGraph.Amplification.Arithmetic.walkLength
          ConstraintGraph.Amplification.Arithmetic.killRate
          ((Graph.amplify id (fun _ _ => true) Cslib.RotationMap.arithmeticExpanderRotate
            ConstraintGraph.Amplification.Arithmetic.walkLength
            ConstraintGraph.Amplification.Arithmetic.killRate)^[k] g)
        rw [Graph.amplifyIter] at ih
        rw [hstep, ih, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
        dsimp only [ampEdgeFactor]
        ring
  intro g₁
  dsimp only [gapGraph, g₁]
  unfold Graph.arithmeticAmplify
  exact hiter _ _

end AmpEdgeBounds

private theorem two_pow_clog_le (n : ℕ) : 2 ^ Nat.clog 2 n ≤ 2 * n + 1 := by
  rcases le_or_gt n 1 with hn | hn
  · rw [Nat.clog_of_right_le_one hn]; omega
  · have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by omega) hn
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
      have := (Nat.lt_clog_iff_pow_lt (by omega : 1 < 2)).mp (Nat.sub_lt hpos zero_lt_one)
      exact this
    have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
    omega

/-- Dinur's PCP reduction `pcpReduce` is polynomial-time, maps satisfiable 3-CNFs to yes-instances
and unsatisfiable 3-CNFs to no-instances of `GapExactThreeSAT pcpSoundness`, and increases clause
count by at most `C * (φ.length + 1) ^ pcpBlowupExp`. -/
theorem pcpReduce_polyTime_and_size :
    ComputableInPolyTime pcpReduce encCNF encCNF ∧
    (∀ φ : CNF ℕ, φ ∈ ThreeSAT → pcpReduce φ ∈ (GapExactThreeSAT pcpSoundness).yes) ∧
    (∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ 3) → ¬φ.Satisfiable →
      pcpReduce φ ∈ (GapExactThreeSAT pcpSoundness).no) ∧
    (∃ C : ℕ, 1 ≤ C ∧ ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ 3) →
      (pcpReduce φ).length ≤ C * (φ.length + 1) ^ pcpBlowupExp) := by
  have hpoly : ComputableInPolyTime pcpReduce encCNF encCNF := by
    unfold pcpReduce
    exact GapExactThreeSAT.computableInPolyTime_reduce.comp
      (computableInPolyTime_toThreeSAT.comp
        ((Graph.isPolyTime_toCNF (Fin.consEquiv fun _ : Fin 7 => Bool) pcpPairs).comp
          (isPolyTime_gapGraph .id')))
  have hpairs : ∀ p, p ∈ pcpPairs := mem_allPairs
  have hlen_pairs : pcpPairs.length = 128 ^ 2 := by
    rw [pcpPairs, length_allPairs, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    norm_num
  have hyes : ∀ φ : CNF ℕ, φ ∈ ThreeSAT → pcpReduce φ ∈ (GapExactThreeSAT pcpSoundness).yes := by
    intro φ hφ
    have hsat_g : ((gapGraph φ).toGraph id).Satisfiable :=
      (satisfiable_gapGraph_iff φ).mpr hφ.2
    have hsat_t : (toThreeSAT (Graph.toCNF (Fin.consEquiv fun _ : Fin 7 => Bool) pcpPairs
        (gapGraph φ))).Satisfiable :=
      ((mem_ThreeSAT_toThreeSAT_iff _).mpr (Graph.satisfiable_toCNF _ pcpPairs hsat_g)).2
    have hmem3 : toThreeSAT (Graph.toCNF (Fin.consEquiv fun _ : Fin 7 => Bool) pcpPairs
        (gapGraph φ)) ∈ (GapThreeSAT pcpSoundness).yes := by
      rw [yes_GapThreeSAT]
      exact (mem_ThreeSAT_toThreeSAT_iff _).mpr (Graph.satisfiable_toCNF _ pcpPairs hsat_g)
    have hne : (toThreeSAT (Graph.toCNF (Fin.consEquiv fun _ : Fin 7 => Bool) pcpPairs
        (gapGraph φ))).any List.isEmpty = false := by
      rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
      rintro ⟨c, hc, hce⟩
      obtain ⟨σ, hσ⟩ := hsat_t
      simpa [List.isEmpty_iff.1 hce] using (CNF.eval_eq_true_iff σ _).1 hσ c hc
    simpa [pcpReduce, GapExactThreeSAT.reduce, hne, yes_GapExactThreeSAT] using
      (mem_ExactThreeSAT_toExactThreeSAT_iff _).2 (yes_GapThreeSAT ▸ hmem3)
  have hno : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ 3) → ¬φ.Satisfiable →
      pcpReduce φ ∈ (GapExactThreeSAT pcpSoundness).no := by
    intro φ _ hunsat
    have hgap : (1 : ℝ) / 2 ^ 61 ≤ ((gapGraph φ).toGraph id).unsatVal := by
      simpa [ConstraintGraph.Amplification.Arithmetic.gap] using
        gap_le_unsatVal_gapGraph φ hunsat
    have h3 : ∀ c ∈ toThreeSAT (Graph.toCNF (Fin.consEquiv fun _ : Fin 7 => Bool) pcpPairs
        (gapGraph φ)), c.length ≤ 3 := by
      intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      simpa using CNF.length_le_three_of_mem_to3CNF hd
    have hval := Graph.div_le_unsatVal_toThreeSAT_toCNF (Fin.consEquiv fun _ : Fin 7 => Bool)
      pcpPairs hpairs (gapGraph φ)
    have hval' : 1 - pcpSoundness ≤
        (toThreeSAT (Graph.toCNF (Fin.consEquiv fun _ : Fin 7 => Bool) pcpPairs
          (gapGraph φ))).unsatVal := by
      have hden : ((pcpPairs.length * max 1 (2 * (6 + 1) - 2) : ℕ) : ℝ) = 3 * 2 ^ 16 := by
        rw [hlen_pairs]; norm_num
      have hdiv : (1 : ℝ) / (3 * 2 ^ 77) ≤
          ((gapGraph φ).toGraph id).unsatVal / (pcpPairs.length * max 1 (2 * (6 + 1) - 2) : ℕ) := by
        rw [hden]
        calc (1 : ℝ) / (3 * 2 ^ 77) = ((1 : ℝ) / 2 ^ 61) / (3 * 2 ^ 16) := by ring
          _ ≤ ((gapGraph φ).toGraph id).unsatVal / (3 * 2 ^ 16) :=
            div_le_div_of_nonneg_right hgap (by positivity)
      have hsub : 1 - pcpSoundness = 1 / (3 * 2 ^ 77) := by rw [pcpSoundness_eq]; ring
      rw [hsub]
      exact hdiv.trans hval
    rw [mem_no_GapExactThreeSAT pcpSoundness_lt_one, pcpReduce, GapExactThreeSAT.reduce]
    split_ifs with he
    · refine ⟨by simp [GapExactThreeSAT.contradiction], ?_⟩
      rw [GapExactThreeSAT.unsatVal_contradiction, pcpSoundness_eq]; norm_num
    · refine ⟨fun c hc => ?_, hval'.trans_eq (GapExactThreeSAT.unsatVal_toExactThreeSAT _).symm⟩
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      exact ExactThreeSAT.length_padClause
        (fun h0 => he (List.any_eq_true.2 ⟨d, hd, by simp [h0]⟩)) (h3 d hd)
  refine ⟨hpoly, hyes, hno, ?_⟩
  -- Explicit clause-count blowup bound.
  set B₀ := Nat.clog 2 ampEdgeFactor
  set C₁ := 12 * 128 ^ 2 * (6 * selEdgeFactor + 1) ^ B₀ * (3 * selEdgeFactor) + 2
  refine ⟨C₁, by dsimp [C₁]; omega, fun φ h3 => ?_⟩
  have hto3 : φ.to3CNF.length = φ.length := by
    rw [CNF.length_to3CNF]
    have hmap : φ.map (fun c => max 1 (c.length - 2)) = φ.map (fun _ => 1) :=
      List.map_congr_left fun c hc => by have := h3 c hc; omega
    rw [hmap, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
  have h1_edges : (Graph.ofCompactCNF φ.to3CNF).composeSelectedEnumerated.edges.length =
      3 * selEdgeFactor * φ.length := by
    rw [composeSelectedEnumerated_edges_length, hto3]
  set g₁ := (Graph.ofCompactCNF φ.to3CNF).composeSelectedEnumerated
  have h2_edges : (gapGraph φ).edges.length =
      ampEdgeFactor ^ (Nat.clog 2 g₁.edges.length) * g₁.edges.length :=
    gapGraph_edges_length φ
  have hamp_le : ampEdgeFactor ^ (Nat.clog 2 g₁.edges.length) ≤
      (2 * g₁.edges.length + 1) ^ B₀ := by
    have h1 : ampEdgeFactor ≤ 2 ^ B₀ := Nat.le_pow_clog (by omega) ampEdgeFactor
    calc ampEdgeFactor ^ (Nat.clog 2 g₁.edges.length)
        ≤ (2 ^ B₀) ^ (Nat.clog 2 g₁.edges.length) := Nat.pow_le_pow_left h1 _
      _ = (2 ^ Nat.clog 2 g₁.edges.length) ^ B₀ := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (2 * g₁.edges.length + 1) ^ B₀ := Nat.pow_le_pow_left (two_pow_clog_le _) _
  have hg2_le : (gapGraph φ).edges.length ≤
      (6 * selEdgeFactor + 1) ^ B₀ * (3 * selEdgeFactor) * (φ.length + 1) ^ pcpBlowupExp := by
    rw [h2_edges]
    have hlin : 2 * g₁.edges.length + 1 ≤ (6 * selEdgeFactor + 1) * (φ.length + 1) := by
      rw [h1_edges]; nlinarith
    have hp1 : (2 * g₁.edges.length + 1) ^ B₀ ≤
        (6 * selEdgeFactor + 1) ^ B₀ * (φ.length + 1) ^ B₀ := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hlin _
    have hp2 : g₁.edges.length ≤ (3 * selEdgeFactor) * (φ.length + 1) := by
      rw [h1_edges]; nlinarith
    calc ampEdgeFactor ^ (Nat.clog 2 g₁.edges.length) * g₁.edges.length
        ≤ ((6 * selEdgeFactor + 1) ^ B₀ * (φ.length + 1) ^ B₀) *
            ((3 * selEdgeFactor) * (φ.length + 1)) :=
          Nat.mul_le_mul (hamp_le.trans hp1) hp2
      _ = (6 * selEdgeFactor + 1) ^ B₀ * (3 * selEdgeFactor) *
            (φ.length + 1) ^ pcpBlowupExp := by
          unfold pcpBlowupExp; rw [pow_succ]; ring
  have hcnf_le : (Graph.toCNF (Fin.consEquiv fun _ : Fin 7 => Bool) pcpPairs (gapGraph φ)).length ≤
      (gapGraph φ).edges.length * pcpPairs.length := by
    rw [Graph.toCNF, List.length_flatMap]
    refine (List.sum_le_length_nsmul _ pcpPairs.length fun n hn => ?_).trans (by simp)
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hn
    exact (List.length_map _).trans_le (List.length_filter_le _ _)
  have h3cnf_le : (toThreeSAT (Graph.toCNF (Fin.consEquiv fun _ : Fin 7 => Bool)
      pcpPairs (gapGraph φ))).length =
      (Graph.toCNF (Fin.consEquiv fun _ : Fin 7 => Bool) pcpPairs (gapGraph φ)).length * 12 := by
    rw [toThreeSAT, CNF.relabel, List.length_map, CNF.length_to3CNF]
    have hmap : ∀ c ∈ Graph.toCNF (Fin.consEquiv fun _ : Fin 7 => Bool) pcpPairs (gapGraph φ),
        max 1 (c.length - 2) = 12 := fun c hc => by
      have := Graph.length_of_mem_toCNF (Fin.consEquiv fun _ : Fin 7 => Bool) pcpPairs hc
      omega
    rw [List.map_congr_left hmap, List.map_const', List.sum_replicate, smul_eq_mul]
  have hred_le : (pcpReduce φ).length ≤
      max 2 (toThreeSAT (Graph.toCNF (Fin.consEquiv fun _ : Fin 7 => Bool)
        pcpPairs (gapGraph φ))).length := by
    unfold pcpReduce GapExactThreeSAT.reduce
    split_ifs
    · exact le_max_left _ _
    · simp [toExactThreeSAT]
  have hpow1 : 1 ≤ (φ.length + 1) ^ pcpBlowupExp := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hfinal : (toThreeSAT (Graph.toCNF (Fin.consEquiv fun _ : Fin 7 => Bool)
      pcpPairs (gapGraph φ))).length ≤
      12 * 128 ^ 2 * (6 * selEdgeFactor + 1) ^ B₀ * (3 * selEdgeFactor) *
        (φ.length + 1) ^ pcpBlowupExp := by
    rw [h3cnf_le]
    calc (Graph.toCNF (Fin.consEquiv fun _ : Fin 7 => Bool) pcpPairs (gapGraph φ)).length * 12
        ≤ ((gapGraph φ).edges.length * 128 ^ 2) * 12 :=
          Nat.mul_le_mul_right 12 (hlen_pairs ▸ hcnf_le)
      _ = 12 * 128 ^ 2 * (gapGraph φ).edges.length := by ring
      _ ≤ 12 * 128 ^ 2 *
          ((6 * selEdgeFactor + 1) ^ B₀ * (3 * selEdgeFactor) *
            (φ.length + 1) ^ pcpBlowupExp) := Nat.mul_le_mul_left _ hg2_le
      _ = 12 * 128 ^ 2 * (6 * selEdgeFactor + 1) ^ B₀ * (3 * selEdgeFactor) *
            (φ.length + 1) ^ pcpBlowupExp := by ring
  have : (pcpReduce φ).length ≤ C₁ * (φ.length + 1) ^ pcpBlowupExp := by
    refine hred_le.trans (max_le ?_ ?_)
    · dsimp [C₁]; nlinarith
    · refine hfinal.trans ?_; dsimp [C₁]; nlinarith
  exact this

/-! ### 3. Power-exponential hardness of `GapExactThreeSAT` under `ETH` and `SH` -/

/-- No algorithm separates `GapExactThreeSAT pcpSoundness` in power-exponential time with
exponent `0 < β < 1 / pcpBlowupExp` under `Cslib.Complexity.SH`. -/
theorem gapExactThreeSAT_not_powerExpTime_sh (hSH : SH)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : (pcpBlowupExp : ℝ) * β < 1)
    {dec : CNF ℕ → Bool}
    (hdec_time : ComputableInPowerExpTime dec encCNF encBool List.length β)
    (hyes : ∀ φ ∈ (GapExactThreeSAT pcpSoundness).yes, dec φ = true)
    (hno : ∀ φ ∈ (GapExactThreeSAT pcpSoundness).no, dec φ = false) : False := by
  obtain ⟨hpcp_poly, hpcp_yes, hpcp_no, C_pcp, _, hCp_size⟩ := pcpReduce_polyTime_and_size
  -- Guard `pcpReduce` by the width-`≤ 3` check to decide `ThreeSAT`.
  let reduce3 (φ : CNF ℕ) : CNF ℕ :=
    if φ.all (fun c => decide (c.length ≤ 3)) then pcpReduce φ else pcpReduce [[]]
  have hred3_poly : ComputableInPolyTime reduce3 encCNF encCNF :=
    ComputableInPolyTime.ite' (computableInPolyTime_all_length_le 3)
      hpcp_poly (ComputableInPolyTime.const _)
  have hmem : ∀ φ : CNF ℕ, φ ∈ ThreeSAT ↔ dec (reduce3 φ) = true := by
    intro φ
    dsimp only [reduce3]
    split_ifs with hw
    · have hw' : ∀ c ∈ φ, c.length ≤ 3 := by simpa using hw
      constructor
      · intro hφ; exact hyes _ (hpcp_yes φ hφ)
      · intro htrue
        refine ⟨hw', ?_⟩
        by_contra hunsat
        have hf := hno _ (hpcp_no φ hw' hunsat)
        rw [htrue] at hf; exact Bool.noConfusion hf
    · have hnot : ¬∀ c ∈ φ, c.length ≤ 3 := by simpa using hw
      constructor
      · intro hφ; exact (hnot hφ.1).elim
      · intro htrue
        have hfalse := hno _ (hpcp_no [[]] (by simp) (by
          rintro ⟨σ, hσ⟩; simp [CNF.eval] at hσ))
        rw [htrue] at hfalse; exact Bool.noConfusion hfalse
  have hcomp : ComputableInPowerExpTime (dec ∘ reduce3) encCNF encBool
      (fun φ => φ.numVars + φ.length) ((pcpBlowupExp : ℝ) * β) := by
    refine hdec_time.comp_polyTime hred3_poly (K := C_pcp + (pcpReduce [[]]).length) (fun φ => ?_)
      (by positivity) hβ0.le
    have hlen_le : (reduce3 φ).length ≤
        (C_pcp + (pcpReduce [[]]).length) * (φ.numVars + φ.length + 1) ^ pcpBlowupExp := by
      dsimp only [reduce3]
      split_ifs with hw
      · have hw' : ∀ c ∈ φ, c.length ≤ 3 := by simpa using hw
        calc (pcpReduce φ).length
            ≤ C_pcp * (φ.length + 1) ^ pcpBlowupExp := hCp_size φ hw'
          _ ≤ (C_pcp + (pcpReduce [[]]).length) * (φ.numVars + φ.length + 1) ^ pcpBlowupExp :=
            Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_left (by omega) _)
      · have hpow1 : 1 ≤ (φ.numVars + φ.length + 1) ^ pcpBlowupExp :=
          Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith
    rw [Real.rpow_natCast]
    have hR : ((reduce3 φ).length : ℝ) + 1 ≤
        ((C_pcp + (pcpReduce [[]]).length : ℕ) + 1 : ℝ) *
          ((φ.numVars + φ.length : ℕ) + 1 : ℝ) ^ pcpBlowupExp := by
      have hcast : ((reduce3 φ).length : ℝ) ≤
          ((C_pcp + (pcpReduce [[]]).length : ℕ) : ℝ) *
            ((φ.numVars + φ.length : ℕ) + 1 : ℝ) ^ pcpBlowupExp := by
        exact_mod_cast hlen_le
      have h1 : (1 : ℝ) ≤ ((φ.numVars + φ.length : ℕ) + 1 : ℝ) ^ pcpBlowupExp :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (φ.numVars + φ.length)])
      linarith
    exact hR
  obtain ⟨C, e, htime⟩ := hcomp
  have hdec3 : DecidableInPowerExpTime (KSAT 3) encCNF (fun φ => φ.numVars + φ.length)
      ((pcpBlowupExp : ℝ) * β) := by
    rw [KSAT_three]
    exact ⟨C, e, decidableInTimeO_iff_exists_computableInTimeO.mpr ⟨dec ∘ reduce3, hmem, htime⟩⟩
  exact (SH_iff_KSAT (k := 3) le_rfl).mp hSH _ (mul_pos (by exact_mod_cast one_le_pcpBlowupExp) hβ0)
    hβ1 hdec3

/-- Elementary domination: for `0 < p < 1`, `C * (m + 1) ^ p ≤ δ * m + K` for a suitable `K`. -/
private theorem rpow_le_linear_add {C : ℝ} {p δ : ℝ} (hC : 0 ≤ C) (hp0 : 0 < p) (hp1 : p < 1)
    (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, C * ((m : ℝ) + 1) ^ p ≤ δ * (m : ℝ) + K := by
  -- Use `((m + 1) ^ p) / (m + 1) = (m + 1) ^ (p - 1) → 0`, or directly Young/elementary bound!
  -- Actually `x ^ p ≤ (1 - p) * a + p * (x / a ^ ((1-p)/p))` — even simpler:
  -- For `m + 1 ≥ R` where `R = (C / δ + 1) ^ (1 / (1 - p))`, `C * (m + 1) ^ p ≤ δ * (m + 1)`.
  have h1p : 0 < 1 - p := by linarith
  set R : ℝ := max 1 ((C / δ + 1) ^ (1 / (1 - p)))
  refine ⟨C * R ^ p + δ, by positivity, fun m => ?_⟩
  by_cases hm : ((m : ℝ) + 1) ≤ R
  · have hpow : ((m : ℝ) + 1) ^ p ≤ R ^ p :=
      Real.rpow_le_rpow (by positivity) hm hp0.le
    have hmul : C * ((m : ℝ) + 1) ^ p ≤ C * R ^ p := mul_le_mul_of_nonneg_left hpow hC
    have hδm : 0 ≤ δ * (m : ℝ) := by positivity
    linarith
  · push Not at hm
    have hR_ge : (C / δ + 1) ^ (1 / (1 - p)) < (m : ℝ) + 1 :=
      lt_of_le_of_lt (le_max_right _ _) hm
    have hpow_ge : C / δ + 1 ≤ ((m : ℝ) + 1) ^ (1 - p) := by
      have h1 : ((C / δ + 1) ^ (1 / (1 - p))) ^ (1 - p) ≤ ((m : ℝ) + 1) ^ (1 - p) :=
        Real.rpow_le_rpow (by positivity) hR_ge.le h1p.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1p.ne', Real.rpow_one] at h1
      exact h1
    have hsplit : ((m : ℝ) + 1) = ((m : ℝ) + 1) ^ p * ((m : ℝ) + 1) ^ (1 - p) := by
      rw [← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one]
    have hCδ : C ≤ δ * ((m : ℝ) + 1) ^ (1 - p) := by
      have := (div_le_iff₀ hδ).mp (le_trans (le_add_of_nonneg_right zero_le_one) hpow_ge)
      linarith
    have h1 : C * ((m : ℝ) + 1) ^ p ≤ δ * ((m : ℝ) + 1) := by
      calc C * ((m : ℝ) + 1) ^ p
          ≤ (δ * ((m : ℝ) + 1) ^ (1 - p)) * ((m : ℝ) + 1) ^ p :=
            mul_le_mul_of_nonneg_right hCδ (by positivity)
        _ = δ * (((m : ℝ) + 1) ^ p * ((m : ℝ) + 1) ^ (1 - p)) := by ring
        _ = δ * ((m : ℝ) + 1) := by rw [← hsplit]
    have h2 : 0 ≤ C * R ^ p := by positivity
    linarith

/-- No algorithm separates `GapExactThreeSAT pcpSoundness` in power-exponential time with
exponent `0 < β < 1 / pcpBlowupExp` under **Conjecture 3.1 (ETH)**. -/
theorem gapExactThreeSAT_not_powerExpTime_eth (hETH : Conjecture_3_1_ETH)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : (pcpBlowupExp : ℝ) * β < 1)
    {dec : CNF ℕ → Bool}
    (hdec_time : ComputableInPowerExpTime dec encCNF encBool List.length β)
    (hyes : ∀ φ ∈ (GapExactThreeSAT pcpSoundness).yes, dec φ = true)
    (hno : ∀ φ ∈ (GapExactThreeSAT pcpSoundness).no, dec φ = false) : False := by
  obtain ⟨hpcp_poly, hpcp_yes, hpcp_no, C_pcp, _, hCp_size⟩ := pcpReduce_polyTime_and_size
  let reduce3 (φ : CNF ℕ) : CNF ℕ :=
    if φ.all (fun c => decide (c.length ≤ 3)) then pcpReduce φ else pcpReduce [[]]
  have hred3_poly : ComputableInPolyTime reduce3 encCNF encCNF :=
    ComputableInPolyTime.ite' (computableInPolyTime_all_length_le 3)
      hpcp_poly (ComputableInPolyTime.const _)
  have hmem : ∀ φ : CNF ℕ, φ ∈ ThreeSAT ↔ dec (reduce3 φ) = true := by
    intro φ
    dsimp only [reduce3]
    split_ifs with hw
    · have hw' : ∀ c ∈ φ, c.length ≤ 3 := by simpa using hw
      constructor
      · intro hφ; exact hyes _ (hpcp_yes φ hφ)
      · intro htrue
        refine ⟨hw', ?_⟩
        by_contra hunsat
        have hf := hno _ (hpcp_no φ hw' hunsat)
        rw [htrue] at hf; exact Bool.noConfusion hf
    · have hnot : ¬∀ c ∈ φ, c.length ≤ 3 := by simpa using hw
      constructor
      · intro hφ; exact (hnot hφ.1).elim
      · intro htrue
        have hfalse := hno _ (hpcp_no [[]] (by simp) (by
          rintro ⟨σ, hσ⟩; simp [CNF.eval] at hσ))
        rw [htrue] at hfalse; exact Bool.noConfusion hfalse
  have hcomp : ComputableInPowerExpTime (dec ∘ reduce3) encCNF encBool
      List.length ((pcpBlowupExp : ℝ) * β) := by
    refine hdec_time.comp_polyTime hred3_poly (K := C_pcp + (pcpReduce [[]]).length) (fun φ => ?_)
      (by positivity) hβ0.le
    have hlen_le : (reduce3 φ).length ≤
        (C_pcp + (pcpReduce [[]]).length) * (φ.length + 1) ^ pcpBlowupExp := by
      dsimp only [reduce3]
      split_ifs with hw
      · have hw' : ∀ c ∈ φ, c.length ≤ 3 := by simpa using hw
        calc (pcpReduce φ).length
            ≤ C_pcp * (φ.length + 1) ^ pcpBlowupExp := hCp_size φ hw'
          _ ≤ (C_pcp + (pcpReduce [[]]).length) * (φ.length + 1) ^ pcpBlowupExp :=
            Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      · have hpow1 : 1 ≤ (φ.length + 1) ^ pcpBlowupExp := Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith
    rw [Real.rpow_natCast]
    have hcast : ((reduce3 φ).length : ℝ) ≤
        ((C_pcp + (pcpReduce [[]]).length : ℕ) : ℝ) * ((φ.length : ℝ) + 1) ^ pcpBlowupExp := by
      exact_mod_cast hlen_le
    have h1 : (1 : ℝ) ≤ ((φ.length : ℝ) + 1) ^ pcpBlowupExp :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) φ.length])
    linarith
  obtain ⟨C, e, htime⟩ := hcomp
  have hsubexp : DecidableInSubexpTime ThreeSAT encCNF List.length := by
    intro δ hδ
    have hp_pos : 0 < (pcpBlowupExp : ℝ) * β :=
      mul_pos (by exact_mod_cast one_le_pcpBlowupExp) hβ0
    obtain ⟨K, hK, hlin⟩ := rpow_le_linear_add (Nat.cast_nonneg C) hp_pos hβ1 hδ
    refine ⟨e, decidableInTimeO_iff_exists_computableInTimeO.mpr ⟨dec ∘ reduce3, hmem, ?_⟩⟩
    refine htime.mono ⌈(2 : ℝ) ^ K⌉₊ (fun φ => ?_) (fun _ => by positivity)
    have hexp : (2 : ℝ) ^ ((C : ℝ) * ((φ.length : ℝ) + 1) ^ ((pcpBlowupExp : ℝ) * β)) ≤
        (2 : ℝ) ^ K * (2 : ℝ) ^ (δ * (φ.length : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      linarith [hlin φ.length]
    have hmul : (2 : ℝ) ^ ((C : ℝ) * ((φ.length : ℝ) + 1) ^ ((pcpBlowupExp : ℝ) * β)) *
        ((encCNF φ).length + 1) ^ e ≤
        (⌈(2 : ℝ) ^ K⌉₊ : ℝ) * ((2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((encCNF φ).length + 1) ^ e) := by
      have hceil : (2 : ℝ) ^ K ≤ (⌈(2 : ℝ) ^ K⌉₊ : ℝ) := Nat.le_ceil _
      calc (2 : ℝ) ^ ((C : ℝ) * ((φ.length : ℝ) + 1) ^ ((pcpBlowupExp : ℝ) * β)) *
              ((encCNF φ).length + 1) ^ e
          ≤ ((2 : ℝ) ^ K * (2 : ℝ) ^ (δ * (φ.length : ℝ))) * ((encCNF φ).length + 1) ^ e :=
            mul_le_mul_of_nonneg_right hexp (by positivity)
        _ = (2 : ℝ) ^ K * ((2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((encCNF φ).length + 1) ^ e) := by ring
        _ ≤ (⌈(2 : ℝ) ^ K⌉₊ : ℝ) *
              ((2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((encCNF φ).length + 1) ^ e) :=
            mul_le_mul_of_nonneg_right hceil (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) ⌈(2 : ℝ) ^ K⌉₊]
  exact (conjecture_3_1_ETH_iff_clause_form.mp hETH) hsubexp


end Papers.arxiv_2009_12291
