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

public import Papers.arxiv_2009_12291.PcpPowerExp

import CslibFrontier.Computability.Complexity.FineGrained.FunctionRates
import CslibFrontier.Computability.Complexity.FineGrained.PowerTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Variable-Depth Gadget Recursion and Theorem 3.1 (`arXiv:2009.12291`)

Proves `Ω(log n / log log n)` inapproximability of dynamic minimum congestion under both
**Conjecture 3.1 (ETH)** (`theorem_3_1_eth`, `theorem_3_1_eth_strong`) and the
**Satisfiability Hypothesis (SH)** (`theorem_3_1_sh`, `theorem_3_1_sh_strong`).
-/

public section

namespace Papers.arxiv_2009_12291

open Finset PaperLib PaperLib.RobustNetwork Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 4. Variable-depth recursion `γ(m)` and Theorem 3.1 -/

/-- Variable recursion depth `γ(m) = ⌊2^(⌊log₂(m + 1)⌋ / D) / (⌊log₂(3 m + 2)⌋ + 1)⌋`. -/
def gammaFn (D m : ℕ) : ℕ :=
  2 ^ (Nat.log 2 (m + 1) / D) / (Nat.log 2 (3 * m + 2) + 1)

/-- Piecewise-constant-then-variable recursion depth: fixed `γ₀` for `m < M₀`, `gammaFn D m`
for `m ≥ M₀`. -/
def gammaChoice (D M₀ γ₀ m : ℕ) : ℕ :=
  if m < M₀ then γ₀ else gammaFn D m

private theorem computableInPolyTime_gammaChoice (D M₀ γ₀ : ℕ) :
    ComputableInPolyTime (fun φ : CNF ℕ => gammaChoice D M₀ γ₀ φ.length) encCNF encNat := by
  have hlen : ComputableInPolyTime (List.length (α := Clause ℕ)) encCNF encUnary :=
    length_list (encList (encPair encNat encBool))
  have hnum : ComputableInPolyTime (fun m : ℕ => 2 ^ (Nat.log 2 (m + 1) / D)) encUnary encNat :=
    binary_two_pow.comp ((unary_div_const D).comp (unary_log_two.comp
      (unary_add.comp (id'.prod (const 1)))))
  have hden : ComputableInPolyTime (fun m : ℕ => Nat.log 2 (3 * m + 2) + 1) encUnary encNat :=
    unary_to_binary.comp (unary_add.comp
      ((unary_log_two.comp (unary_add.comp
        ((unary_mul.comp ((const 3).prod id')).prod (const 2)))).prod (const 1)))
  have hfn : ComputableInPolyTime (gammaFn D) encUnary encNat :=
    binary_div.comp (hnum.prod hden)
  have hlt : ComputableInPolyTime (fun m : ℕ => decide (m < M₀)) encUnary encBool :=
    unary_lt.comp (id'.prod (const M₀))
  have hch : ComputableInPolyTime (gammaChoice D M₀ γ₀) encUnary encNat := by
    unfold gammaChoice
    exact (hlt.ite (const γ₀) hfn).of_enc_eq fun x => by simp only [decide_eq_true_eq]
  exact hch.comp hlen

private theorem two_pow_log_div_le (D m : ℕ) (hD : 1 ≤ D) :
    ((2 ^ (Nat.log 2 (m + 1) / D) : ℕ) : ℝ) ≤ ((m : ℝ) + 1) ^ (1 / (D : ℝ)) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have h1 : ((2 ^ (Nat.log 2 (m + 1) / D) : ℕ) : ℝ) ^ (D : ℝ) ≤ ((m : ℝ) + 1) := by
    rw [Real.rpow_natCast, ← Nat.cast_pow, ← pow_mul]
    have hmul : Nat.log 2 (m + 1) / D * D ≤ Nat.log 2 (m + 1) := Nat.div_mul_le_self _ _
    have hpow : 2 ^ (Nat.log 2 (m + 1) / D * D) ≤ 2 ^ Nat.log 2 (m + 1) :=
      Nat.pow_le_pow_right (by omega) hmul
    have hle : 2 ^ Nat.log 2 (m + 1) ≤ m + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero m)
    exact_mod_cast hpow.trans hle
  calc ((2 ^ (Nat.log 2 (m + 1) / D) : ℕ) : ℝ)
      = (((2 ^ (Nat.log 2 (m + 1) / D) : ℕ) : ℝ) ^ (D : ℝ)) ^ (1 / (D : ℝ)) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hDpos.ne', Real.rpow_one]
    _ ≤ ((m : ℝ) + 1) ^ (1 / (D : ℝ)) := Real.rpow_le_rpow (by positivity) h1 (by positivity)

private theorem two_pow_log_div_ge (D m : ℕ) (hD : 1 ≤ D) :
    ((m : ℝ) + 1) ^ (1 / (D : ℝ)) / 2 ≤ ((2 ^ (Nat.log 2 (m + 1) / D) : ℕ) : ℝ) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have h1 : ((m : ℝ) + 1) ≤ ((2 ^ (Nat.log 2 (m + 1) / D + 1) : ℕ) : ℝ) ^ (D : ℝ) := by
    rw [Real.rpow_natCast, ← Nat.cast_pow, ← pow_mul]
    have hmul : Nat.log 2 (m + 1) + 1 ≤ (Nat.log 2 (m + 1) / D + 1) * D := by
      have := Nat.div_add_mod (Nat.log 2 (m + 1)) D
      have := Nat.mod_lt (Nat.log 2 (m + 1)) (by omega : 0 < D)
      nlinarith
    have hlt : m + 1 < 2 ^ (Nat.log 2 (m + 1) + 1) := Nat.lt_pow_succ_log_self (by omega) (m + 1)
    have hpow : 2 ^ (Nat.log 2 (m + 1) + 1) ≤ 2 ^ ((Nat.log 2 (m + 1) / D + 1) * D) :=
      Nat.pow_le_pow_right (by omega) hmul
    exact_mod_cast hlt.le.trans hpow
  have h2 : ((m : ℝ) + 1) ^ (1 / (D : ℝ)) ≤ ((2 ^ (Nat.log 2 (m + 1) / D + 1) : ℕ) : ℝ) := by
    calc ((m : ℝ) + 1) ^ (1 / (D : ℝ))
        ≤ (((2 ^ (Nat.log 2 (m + 1) / D + 1) : ℕ) : ℝ) ^ (D : ℝ)) ^ (1 / (D : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = ((2 ^ (Nat.log 2 (m + 1) / D + 1) : ℕ) : ℝ) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hDpos.ne', Real.rpow_one]
  rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat] at h2
  linarith

private theorem gammaFn_pow_le (D m : ℕ) (hD : 1 ≤ D) :
    ((3 * m + 1 : ℕ) : ℝ) ^ (gammaFn D m) ≤
      (2 : ℝ) ^ (((m : ℝ) + 1) ^ (1 / (D : ℝ))) := by
  have hlt : 3 * m + 1 < 2 ^ (Nat.log 2 (3 * m + 2) + 1) :=
    lt_of_lt_of_le (by omega) (Nat.lt_pow_succ_log_self (by omega) (3 * m + 2)).le
  have h1 : (3 * m + 1) ^ gammaFn D m ≤
      2 ^ ((Nat.log 2 (3 * m + 2) + 1) * gammaFn D m) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hlt.le _
  have h2 : (Nat.log 2 (3 * m + 2) + 1) * gammaFn D m ≤ 2 ^ (Nat.log 2 (m + 1) / D) := by
    rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have h3 : 2 ^ ((Nat.log 2 (3 * m + 2) + 1) * gammaFn D m) ≤
      2 ^ (2 ^ (Nat.log 2 (m + 1) / D)) := Nat.pow_le_pow_right (by omega) h2
  have h4 : ((2 ^ (2 ^ (Nat.log 2 (m + 1) / D)) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (((m : ℝ) + 1) ^ (1 / (D : ℝ))) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (two_pow_log_div_le D m hD)
  exact le_trans (by exact_mod_cast h1.trans h3) h4

private theorem gammaFn_lower_bound (D : ℕ) (hD : 1 ≤ D) {m : ℕ}
    (hm : (64 * D) ^ (4 * D) + 16 ≤ m) :
    ((m : ℝ) + 1) ^ (1 / (2 * (D : ℝ))) ≤ (gammaFn D m : ℝ) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hm16 : 16 ≤ m := by omega
  -- First bound `Nat.log 2 (3 * m + 2) + 1 ≤ 16 * D * (m + 1) ^ (1 / (4 * D))`.
  have hlog_le : ((Nat.log 2 (3 * m + 2) + 1 : ℕ) : ℝ) ≤
      16 * (D : ℝ) * ((m : ℝ) + 1) ^ (1 / (4 * (D : ℝ))) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 (3 * m + 2) : ℝ) ≤ (3 * (m : ℝ) + 2) := by
      rw [Real.rpow_natCast]
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog2 : (Nat.log 2 (3 * m + 2) : ℝ) * Real.log 2 ≤ Real.log (3 * (m : ℝ) + 2) := by
      have := Real.log_le_log (by positivity) hpow
      rwa [Real.log_rpow (by norm_num)] at this
    have h3m : 3 * (m : ℝ) + 2 ≤ ((m : ℝ) + 1) ^ (2 : ℕ) := by
      have : (m : ℝ) ≥ 16 := by exact_mod_cast hm16
      nlinarith
    have hlog3m : Real.log (3 * (m : ℝ) + 2) ≤ 2 * Real.log ((m : ℝ) + 1) := by
      calc Real.log (3 * (m : ℝ) + 2)
          ≤ Real.log (((m : ℝ) + 1) ^ (2 : ℕ)) := Real.log_le_log (by positivity) h3m
        _ = 2 * Real.log ((m : ℝ) + 1) := by rw [Real.log_pow]; norm_num
    have hlog_rpow : Real.log ((m : ℝ) + 1) ≤
        (4 * (D : ℝ)) * ((m : ℝ) + 1) ^ (1 / (4 * (D : ℝ))) := by
      have hsub := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < ((m : ℝ) + 1) ^ (1 / (4 * (D : ℝ))) by positivity)
      rw [Real.log_rpow (by positivity)] at hsub
      have hmul := mul_le_mul_of_nonneg_left hsub (show (0 : ℝ) ≤ 4 * (D : ℝ) by positivity)
      have hcancel : 4 * (D : ℝ) * (1 / (4 * (D : ℝ)) * Real.log ((m : ℝ) + 1)) =
          Real.log ((m : ℝ) + 1) := by field_simp [hDpos.ne']
      linarith
    have h1r : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ (1 / (4 * (D : ℝ))) :=
      Real.one_le_rpow (by linarith : (1 : ℝ) ≤ (m : ℝ) + 1) (by positivity)
    have hlog_nat : (Nat.log 2 (3 * m + 2) : ℝ) ≤ 3 * Real.log ((m : ℝ) + 1) := by
      have hl2 := Real.log_two_gt_d9
      have hlog_nn : 0 ≤ Real.log ((m : ℝ) + 1) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
      nlinarith
    have hD1_real : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    push_cast
    nlinarith
  -- Now bound `((m + 1) ^ (1 / (4 * D))) ≥ 64 * D`.
  have hroot_ge : 64 * (D : ℝ) ≤ ((m : ℝ) + 1) ^ (1 / (4 * (D : ℝ))) := by
    have hbase : ((64 * D : ℕ) : ℝ) ^ (4 * D : ℕ) ≤ (m : ℝ) + 1 := by
      have : (64 * D) ^ (4 * D) ≤ m + 1 := by omega
      exact_mod_cast this
    have h1 : ((((64 * D : ℕ) : ℝ) ^ (4 * (D : ℝ))) ^ (1 / (4 * (D : ℝ)))) ≤
        ((m : ℝ) + 1) ^ (1 / (4 * (D : ℝ))) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      have h4D : ((4 * D : ℕ) : ℝ) = 4 * (D : ℝ) := by push_cast; ring
      rw [← h4D, Real.rpow_natCast]
      exact hbase
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity : (4 * (D : ℝ)) ≠ 0),
      Real.rpow_one] at h1
    simpa using h1
  -- Combine with `two_pow_log_div_ge`: `num / den - 1 ≤ gammaFn D m`.
  have hden_pos : (0 : ℝ) < ((Nat.log 2 (3 * m + 2) + 1 : ℕ) : ℝ) := by positivity
  have hdiv : ((2 ^ (Nat.log 2 (m + 1) / D) : ℕ) : ℝ) /
      ((Nat.log 2 (3 * m + 2) + 1 : ℕ) : ℝ) - 1 ≤ (gammaFn D m : ℝ) := by
    have hlt := Nat.lt_div_mul_add (a := 2 ^ (Nat.log 2 (m + 1) / D))
      (b := Nat.log 2 (3 * m + 2) + 1) (by omega)
    have hR : ((2 ^ (Nat.log 2 (m + 1) / D) : ℕ) : ℝ) ≤
        ((gammaFn D m : ℝ) + 1) * ((Nat.log 2 (3 * m + 2) + 1 : ℕ) : ℝ) := by
      have h1 : 2 ^ (Nat.log 2 (m + 1) / D) ≤
          (gammaFn D m + 1) * (Nat.log 2 (3 * m + 2) + 1) := by
        have := Nat.div_add_mod (2 ^ (Nat.log 2 (m + 1) / D)) (Nat.log 2 (3 * m + 2) + 1)
        have := Nat.mod_lt (2 ^ (Nat.log 2 (m + 1) / D)) (by omega : 0 < Nat.log 2 (3 * m + 2) + 1)
        unfold gammaFn; nlinarith
      exact_mod_cast h1
    have := (div_le_iff₀ hden_pos).mpr hR
    linarith
  have hnum := two_pow_log_div_ge D m hD
  have hpow_split : ((m : ℝ) + 1) ^ (1 / (D : ℝ)) =
      ((m : ℝ) + 1) ^ (1 / (2 * (D : ℝ))) *
      ((m : ℝ) + 1) ^ (1 / (4 * (D : ℝ))) *
      ((m : ℝ) + 1) ^ (1 / (4 * (D : ℝ))) := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
    congr 1; field_simp [hDpos.ne']; ring
  have h1r : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ (1 / (2 * (D : ℝ))) :=
    Real.one_le_rpow (by linarith : (1 : ℝ) ≤ (m : ℝ) + 1) (by positivity)
  have hquot : 2 * ((m : ℝ) + 1) ^ (1 / (2 * (D : ℝ))) ≤
      ((2 ^ (Nat.log 2 (m + 1) / D) : ℕ) : ℝ) / ((Nat.log 2 (3 * m + 2) + 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hden_pos]
    calc 2 * ((m : ℝ) + 1) ^ (1 / (2 * (D : ℝ))) * ((Nat.log 2 (3 * m + 2) + 1 : ℕ) : ℝ)
        ≤ 2 * ((m : ℝ) + 1) ^ (1 / (2 * (D : ℝ))) *
            (16 * (D : ℝ) * ((m : ℝ) + 1) ^ (1 / (4 * (D : ℝ)))) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = (32 * (D : ℝ)) * (((m : ℝ) + 1) ^ (1 / (2 * (D : ℝ))) *
            ((m : ℝ) + 1) ^ (1 / (4 * (D : ℝ)))) := by ring
      _ ≤ (1 / 2 * ((m : ℝ) + 1) ^ (1 / (4 * (D : ℝ)))) *
            (((m : ℝ) + 1) ^ (1 / (2 * (D : ℝ))) * ((m : ℝ) + 1) ^ (1 / (4 * (D : ℝ)))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith
      _ = ((m : ℝ) + 1) ^ (1 / (D : ℝ)) / 2 := by rw [hpow_split]; ring
      _ ≤ ((2 ^ (Nat.log 2 (m + 1) / D) : ℕ) : ℝ) := hnum
  linarith

/-- Guard `φ` so that every input clause has exact length 3 (identity on `GapExactThreeSAT`). -/
private def guard3 (φ : CNF ℕ) : CNF ℕ :=
  if φ.all (fun cl => decide (cl.length = 3)) then φ else sat2CNF

private theorem computableInPolyTime_guard3 : ComputableInPolyTime guard3 encCNF encCNF := by
  have hall : ComputableInPolyTime (fun φ : CNF ℕ => φ.all fun cl => decide (cl.length = 3))
      encCNF encBool := by
    unfold encCNF
    have hclLen := (length_list (encPair encNat encBool)).comp (snd encCNF _)
    have heq3 : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => decide (p.2.length = 3))
        (encPair encCNF (encList (encPair encNat encBool))) encBool :=
      (bool_and' (unary_le' hclLen (const 3)) (unary_le' (const 3) hclLen)).of_enc_eq fun _ =>
        congrArg encBool (Bool.eq_iff_iff.2 (by simp [le_antisymm_iff]))
    exact allWithInput (encA := encList (encPair encNat encBool)) id' heq3
  exact hall.ite id' (const sat2CNF)

private theorem guard3_len3 (φ : CNF ℕ) : ∀ cl ∈ guard3 φ, cl.length = 3 := by
  intro cl hcl
  dsimp only [guard3] at hcl
  split_ifs at hcl with hw
  · simp only [List.all_eq_true, decide_eq_true_eq] at hw
    exact hw cl hcl
  · simp only [sat2CNF_eq, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl <;> rfl

/-- Real-valued exponential-times-polynomial upper bound on the uniform state-size bound `B_st`. -/
private theorem gadget_state_bound_real (D M₀ γ₀ lF df : ℕ) (hD : 2 ≤ D) (hM₀ : 16 ≤ M₀)
    (φ : CNF ℕ) :
    let B₀ : ℕ := 100000 * (3 * M₀ + 1) ^ (3 * γ₀ + 4)
    let CB0 : ℕ := 4 * lF + B₀ + 3000000000
    let B_st : ℕ :=
      2 * (lF * (((encCNF φ).length + 1) ^ df + 1)) +
        (B₀ + 100000 * (3 * (guard3 φ).length + 1) ^ (3 * gammaFn D (guard3 φ).length + 4)) + 4
    γ₀ + 1 ≤ CB0 * 1000 ∧
      ((B_st + 1 : ℕ) : ℝ) ≤
        ((CB0 * 1000 : ℕ) : ℝ) * ((2 : ℝ) ^ (3 * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) *
          (((encCNF φ).length : ℝ) + 1) ^ (df + 6)) := by
  have hD1 : 1 ≤ D := by omega
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  intro B₀ CB0 B_st
  have hγ_CB : γ₀ + 1 ≤ CB0 * 1000 := by
    have h1 : γ₀ + 1 ≤ B₀ := by
      dsimp only [B₀]
      have h3m : 2 ≤ 3 * M₀ + 1 := by omega
      have hpow : γ₀ + 1 ≤ 2 ^ (3 * γ₀ + 4) := by
        have := Nat.lt_two_pow_self (n := γ₀ + 1)
        have hp := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : γ₀ + 1 ≤ 3 * γ₀ + 4)
        omega
      have hp2 := Nat.pow_le_pow_left h3m (3 * γ₀ + 4)
      nlinarith
    have h2 : B₀ ≤ CB0 := by dsimp only [CB0]; omega
    omega
  refine ⟨hγ_CB, ?_⟩
  set L := (encCNF φ).length
  set m' := (guard3 φ).length
  have hm'_le : m' ≤ φ.length + 2 := by
    dsimp only [m', guard3]; split_ifs <;> simp
  have hpow_g : ((3 * m' + 1 : ℕ) : ℝ) ^ (3 * gammaFn D m' + 4) ≤
      ((3 * m' + 1 : ℕ) : ℝ) ^ (4 : ℕ) *
        ((2 : ℝ) ^ (((m' : ℝ) + 1) ^ (1 / (D : ℝ)))) ^ (3 : ℕ) := by
    rw [pow_add, mul_comm (((3 * m' + 1 : ℕ) : ℝ) ^ (3 * gammaFn D m')),
      mul_comm 3 (gammaFn D m'), pow_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (gammaFn_pow_le D m' hD1) 3
  have h2pow_3 : ((2 : ℝ) ^ (((m' : ℝ) + 1) ^ (1 / (D : ℝ)))) ^ (3 : ℕ) ≤
      (2 : ℝ) ^ (3 * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) * (2 : ℝ) ^ (3 * (3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hbase : ((m' : ℝ) + 1) ^ (1 / (D : ℝ)) ≤ ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ)) + 3 := by
      have hm1 : ((m' : ℝ) + 1) ≤ ((φ.length : ℝ) + 1) + 2 := by
        exact_mod_cast (by omega : m' + 1 ≤ φ.length + 1 + 2)
      have hsub : ((m' : ℝ) + 1) ^ (1 / (D : ℝ)) ≤
          ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ)) + 2 := by
        have hle_sum : ((m' : ℝ) + 1) ≤
            (((φ.length : ℝ) + 1) ^ (1 / (D : ℝ)) + 2) ^ (D : ℝ) := by
          have h1' : (((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) ^ (D : ℝ) = (φ.length : ℝ) + 1 := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hDpos.ne', Real.rpow_one]
          have h2' : (2 : ℝ) ≤ (2 : ℝ) ^ (D : ℝ) := by
            simpa only [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num)
                (show (1 : ℝ) ≤ (D : ℝ) by exact_mod_cast hD1)
          have hadd_le : (((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) ^ (D : ℝ) + (2 : ℝ) ^ (D : ℝ) ≤
              (((φ.length : ℝ) + 1) ^ (1 / (D : ℝ)) + 2) ^ (D : ℝ) := by
            rw [Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
            exact pow_add_pow_le (by positivity) (by positivity) (by omega)
          linarith
        calc ((m' : ℝ) + 1) ^ (1 / (D : ℝ))
            ≤ ((((φ.length : ℝ) + 1) ^ (1 / (D : ℝ)) + 2) ^ (D : ℝ)) ^ (1 / (D : ℝ)) :=
              Real.rpow_le_rpow (by positivity) hle_sum (by positivity)
          _ = ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ)) + 2 := by
              rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hDpos.ne', Real.rpow_one]
      linarith
    linarith
  have hm'_L : (m' : ℝ) ≤ (L : ℝ) + 2 := by
    have hlenL : φ.length ≤ L := length_le_length_encList _ φ
    exact_mod_cast hm'_le.trans (by omega)
  have h3m4 : ((3 * m' + 1 : ℕ) : ℝ) ^ (4 : ℕ) ≤ 40000 * ((L : ℝ) + 1) ^ (4 : ℕ) := by
    have h1 : ((3 * m' + 1 : ℕ) : ℝ) ≤ 10 * ((L : ℝ) + 1) := by push_cast; linarith
    calc ((3 * m' + 1 : ℕ) : ℝ) ^ (4 : ℕ)
        ≤ (10 * ((L : ℝ) + 1)) ^ (4 : ℕ) := pow_le_pow_left₀ (by positivity) h1 4
      _ = 10000 * ((L : ℝ) + 1) ^ (4 : ℕ) := by ring
      _ ≤ 40000 * ((L : ℝ) + 1) ^ (4 : ℕ) := by
        nlinarith [show (0 : ℝ) ≤ ((L : ℝ) + 1) ^ 4 by positivity]
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
  have hX1 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hP_df : ((L : ℝ) + 1) ^ df ≤ ((L : ℝ) + 1) ^ (df + 6) :=
    pow_le_pow_right₀ hL1 (by omega)
  have hP_4 : ((L : ℝ) + 1) ^ (4 : ℕ) ≤ ((L : ℝ) + 1) ^ (df + 6) :=
    pow_le_pow_right₀ hL1 (by omega)
  have hP_0 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ (df + 6) := one_le_pow₀ hL1
  have hB_def : ((B_st + 1 : ℕ) : ℝ) =
      2 * ((lF : ℝ) * (((L : ℝ) + 1) ^ df + 1)) +
      ((B₀ : ℝ) + 100000 * ((3 * m' + 1 : ℕ) : ℝ) ^ (3 * gammaFn D m' + 4)) + 5 := by
    dsimp only [B_st]; push_cast; ring
  rw [hB_def]
  have hterm_big : 100000 * ((3 * m' + 1 : ℕ) : ℝ) ^ (3 * gammaFn D m' + 4) ≤
      100000 * 40000 * 512 * ((2 : ℝ) ^ (3 * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) *
        ((L : ℝ) + 1) ^ (df + 6)) := by
    have h512 : (2 : ℝ) ^ (3 * (3 : ℝ)) = 512 := by norm_num
    rw [h512] at h2pow_3
    calc 100000 * ((3 * m' + 1 : ℕ) : ℝ) ^ (3 * gammaFn D m' + 4)
        ≤ 100000 * (((3 * m' + 1 : ℕ) : ℝ) ^ (4 : ℕ) *
            ((2 : ℝ) ^ (((m' : ℝ) + 1) ^ (1 / (D : ℝ)))) ^ (3 : ℕ)) :=
          mul_le_mul_of_nonneg_left hpow_g (by positivity)
      _ ≤ 100000 * ((40000 * ((L : ℝ) + 1) ^ (4 : ℕ)) *
            ((2 : ℝ) ^ (3 * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) * 512)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul h3m4 h2pow_3 (by positivity) (by positivity))
            (by positivity)
      _ = 100000 * 40000 * 512 * ((2 : ℝ) ^ (3 * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) *
            ((L : ℝ) + 1) ^ (4 : ℕ)) := by ring
      _ ≤ 100000 * 40000 * 512 * ((2 : ℝ) ^ (3 * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) *
            ((L : ℝ) + 1) ^ (df + 6)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP_4 (by positivity))
            (by positivity)
  have hsmall : 2 * ((lF : ℝ) * (((L : ℝ) + 1) ^ df + 1)) + (B₀ : ℝ) + 5 ≤
      (4 * (lF : ℝ) + (B₀ : ℝ) + 5) *
        ((2 : ℝ) ^ (3 * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) * ((L : ℝ) + 1) ^ (df + 6)) := by
    have hXP : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) *
        ((L : ℝ) + 1) ^ (df + 6) := one_le_mul_of_one_le_of_one_le hX1 hP_0
    have hXP2 : ((L : ℝ) + 1) ^ df ≤ (2 : ℝ) ^ (3 * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) *
        ((L : ℝ) + 1) ^ (df + 6) :=
      hP_df.trans (le_mul_of_one_le_left (by positivity) hX1)
    nlinarith only [hXP, hXP2, show (0 : ℝ) ≤ (lF : ℝ) by positivity,
      show (0 : ℝ) ≤ (B₀ : ℝ) by positivity]
  have hcoef : (4 * (lF : ℝ) + (B₀ : ℝ) + 5) + 100000 * 40000 * 512 ≤
      ((CB0 * 1000 : ℕ) : ℝ) := by
    dsimp only [CB0]; push_cast; linarith
  have hXP_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (3 * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) *
      ((L : ℝ) + 1) ^ (df + 6) := by positivity
  nlinarith only [hterm_big, hsmall, hcoef, hXP_nn]

/-- Power-exponential-time bound for computing the variable-depth gadget state `G_{γ(m)}(φ)`. -/
private theorem gadget_stateFn_powerExpTime (D M₀ γ₀ : ℕ) (hD : 2 ≤ D) (hM₀ : 16 ≤ M₀)
    (hγ₀_ge : 16 ≤ γ₀) :
    ComputableInPowerExpTime
      (fun φ : CNF ℕ =>
        (stepGadget (compact3CNFOfCNF (guard3 φ)))^[gammaChoice D M₀ γ₀ (guard3 φ).length]
          baseGadget)
      encCNF encGadgetState List.length (1 / (D : ℝ)) := by
  have hD1 : 1 ≤ D := by omega
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  let gDepth (φ : CNF ℕ) : ℕ := gammaChoice D M₀ γ₀ (guard3 φ).length
  let stateFn (φ : CNF ℕ) : GadgetState :=
    (stepGadget (compact3CNFOfCNF (guard3 φ)))^[gDepth φ] baseGadget
  let stepPair : Compact3CNF × GadgetState → Compact3CNF × GadgetState :=
    fun p => (p.1, stepGadget p.1 p.2)
  have hstep_poly : ComputableInPolyTime stepPair
      (encPair encCompact3CNF encGadgetState) (encPair encCompact3CNF encGadgetState) :=
    (fst _ _).prod computableInPolyTime_stepGadget
  obtain ⟨ds, _, hstep_deg⟩ := hstep_poly.exists_degree
  have hinit_poly : ComputableInPolyTime
      (fun φ : CNF ℕ => (compact3CNFOfCNF (guard3 φ), baseGadget)) encCNF
      (encPair encCompact3CNF encGadgetState) :=
    (computableInPolyTime_compact3CNFOfCNF.comp computableInPolyTime_guard3).prod (const baseGadget)
  obtain ⟨di, _, hinit_deg⟩ := hinit_poly.exists_degree
  have hdepth_poly : ComputableInPolyTime gDepth encCNF encNat :=
    (computableInPolyTime_gammaChoice D M₀ γ₀).comp computableInPolyTime_guard3
  obtain ⟨dn, _, hcount_deg⟩ := hdepth_poly.exists_degree
  obtain ⟨df, ef, hF_deg⟩ :=
    (computableInPolyTime_compact3CNFOfCNF.comp computableInPolyTime_guard3).exists_degree
  obtain ⟨lF, hlF⟩ := hF_deg.inO.length_le_time
  let B₀ : ℕ := 100000 * (3 * M₀ + 1) ^ (3 * γ₀ + 4)
  let B_st (φ : CNF ℕ) : ℕ :=
    2 * (lF * (((encCNF φ).length + 1) ^ df + 1)) +
      (B₀ + 100000 * (3 * (guard3 φ).length + 1) ^ (3 * gammaFn D (guard3 φ).length + 4)) + 4
  have hiter_eq : ∀ φ k,
      stepPair^[k] (compact3CNFOfCNF (guard3 φ), baseGadget) =
      (compact3CNFOfCNF (guard3 φ), iterateGadget (compact3CNFOfCNF (guard3 φ)) k) := by
    intro φ k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, iterateGadget_succ]
  have hstate_le : ∀ φ, ∀ k ≤ gDepth φ,
      (encPair encCompact3CNF encGadgetState
        (stepPair^[k] (compact3CNFOfCNF (guard3 φ), baseGadget))).length ≤ B_st φ := by
    intro φ k hk
    rw [hiter_eq, length_encPair]
    set F := compact3CNFOfCNF (guard3 φ)
    have hFp := compact3CNFOfCNF_props (guard3_len3 φ)
    have hm2 : 2 ≤ F.clauses.length := hFp.1
    have hr : F.numVars ≤ 3 * F.clauses.length := hFp.2.1.le
    have hF_enc : (encCompact3CNF F).length ≤ lF * (((encCNF φ).length + 1) ^ df + 1) := by
      simpa using hlF φ
    have hG_enc := length_encGadgetState_iterate_le F hm2 hr (gDepth φ) k hk
    have hFm_le : F.clauses.length = (normCNF (guard3 φ)).length := by
      simp [F, compact3CNFOfCNF_clauses, CNF.compact, CNF.relabel]
    have hG_le : (encGadgetState (iterateGadget F k)).length ≤
        B₀ + 100000 * (3 * (guard3 φ).length + 1) ^ (3 * gammaFn D (guard3 φ).length + 4) := by
      refine hG_enc.trans ?_
      dsimp only [gDepth, gammaChoice]
      split_ifs with hlt
      · have hm_lt : F.clauses.length ≤ M₀ := by
          rw [hFm_le, normCNF_eq_ite]
          split_ifs
          · rw [sat2CNF_length]; omega
          · rw [List.length_append]; omega
          · omega
        have : 100000 * (3 * F.clauses.length + 1) ^ (3 * γ₀ + 4) ≤ B₀ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        omega
      · have hm_eq : F.clauses.length = (guard3 φ).length := by
          rw [hFm_le, normCNF_eq_ite]
          have hne1 : ¬((guard3 φ).length = 0) := by omega
          have hne2 : ¬((guard3 φ).length = 1) := by omega
          simp only [hne1, hne2, ↓reduceIte]
        rw [hm_eq]; exact Nat.le_add_left _ _
    dsimp only [B_st]; omega
  have hround_le : ∀ φ, ∀ k ≤ gDepth φ,
      ((encPair encCompact3CNF encGadgetState
        (stepPair^[k] (compact3CNFOfCNF (guard3 φ), baseGadget))).length + 1) ^ ds ≤
      (B_st φ + 1) ^ ds :=
    fun φ k hk => Nat.pow_le_pow_left (by have := hstate_le φ k hk; omega) ds
  have : Inhabited Compact3CNF := ⟨compact3CNFOfCNF sat2CNF⟩
  have : Inhabited GadgetState := ⟨baseGadget⟩
  have hiter_inO := (ComputableInO.iterate hcount_deg.inO hinit_deg.inO hstep_deg.inO
    hround_le hround_le hstate_le).snd'
  have hfn_eq : (fun a : CNF ℕ =>
      (stepPair^[gDepth a] (compact3CNFOfCNF (guard3 a), baseGadget)).2) = stateFn :=
    funext fun φ => by rw [hiter_eq]; rfl
  rw [hfn_eq] at hiter_inO
  set CB : ℕ := (4 * lF + B₀ + 3000000000) * 1000
  set eB : ℕ := df + 6
  have hγ_CB : γ₀ + 1 ≤ CB := (gadget_state_bound_real D M₀ γ₀ lF df hD hM₀ sat2CNF).1
  have hB_real : ∀ φ : CNF ℕ, ((B_st φ + 1 : ℕ) : ℝ) ≤
      (CB : ℝ) * ((2 : ℝ) ^ (3 * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) *
        (((encCNF φ).length : ℝ) + 1) ^ eB) :=
    fun φ => (gadget_state_bound_real D M₀ γ₀ lF df hD hM₀ φ).2
  set C_fin : ℕ := 3 * (ds + 1) + 2
  set e_fin : ℕ := dn + di + eB * (ds + 1) + 4
  set M_fin : ℝ := ((γ₀ + 1 : ℕ) : ℝ) * (15 * ((CB : ℝ) + 1) ^ (ds + 1) + 20)
  refine ⟨C_fin, e_fin, ?_⟩
  refine (ComputableInTimeO.of_computableInO hiter_inO (T := fun φ =>
      M_fin * ((2 : ℝ) ^ ((C_fin : ℝ) * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) *
        (((encCNF φ).length : ℝ) + 1) ^ e_fin)) fun φ => ?_).mono
    (⌈M_fin⌉₊ + 1)
    (fun φ => by
      have hle := Nat.le_ceil M_fin
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ ((C_fin : ℝ) * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) *
          (((encCNF φ).length : ℝ) + 1) ^ e_fin := by positivity
      push_cast; nlinarith)
    (fun _ => by positivity)
  set L := (encCNF φ).length
  set X := (2 : ℝ) ^ (((φ.length : ℝ) + 1) ^ (1 / (D : ℝ)))
  set P := ((L : ℝ) + 1)
  have hX1 : 1 ≤ X := Real.one_le_rpow (by norm_num) (by positivity)
  have hP1 : 1 ≤ P := by dsimp only [P]; linarith [Nat.cast_nonneg (α := ℝ) L]
  have hXpow : ∀ a : ℕ, a ≤ C_fin →
      X ^ a ≤ (2 : ℝ) ^ ((C_fin : ℝ) * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) := fun a ha => by
    dsimp only [X]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (by positivity)
  have hgd_le : ((gDepth φ + 1 : ℕ) : ℝ) ≤ ((γ₀ + 1 : ℕ) : ℝ) * X := by
    dsimp only [gDepth, gammaChoice]
    split_ifs with hlt
    · have : (1 : ℝ) ≤ X := hX1
      nlinarith [show (0 : ℝ) ≤ ((γ₀ + 1 : ℕ) : ℝ) by positivity]
    · have hfn : (gammaFn D (guard3 φ).length : ℝ) ≤
          ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ)) + 2 := by
        have h1 : gammaFn D (guard3 φ).length ≤ 2 ^ (Nat.log 2 ((guard3 φ).length + 1) / D) :=
          Nat.div_le_self _ _
        have h2 := two_pow_log_div_le D (guard3 φ).length hD1
        have h3 : (((guard3 φ).length : ℝ) + 1) ^ (1 / (D : ℝ)) ≤
            ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ)) + 2 := by
          have hm' : (guard3 φ).length ≤ φ.length + 2 := by
            dsimp only [guard3]; split_ifs <;> simp
          have hle_sum : (((guard3 φ).length : ℝ) + 1) ≤
              (((φ.length : ℝ) + 1) ^ (1 / (D : ℝ)) + 2) ^ (D : ℝ) := by
            have h1' : (((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) ^ (D : ℝ) = (φ.length : ℝ) + 1 := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hDpos.ne', Real.rpow_one]
            have h2' : (2 : ℝ) ≤ (2 : ℝ) ^ (D : ℝ) := by
              simpa only [Real.rpow_one] using
                Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num)
                  (show (1 : ℝ) ≤ (D : ℝ) by exact_mod_cast hD1)
            have hadd_le : (((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) ^ (D : ℝ) + (2 : ℝ) ^ (D : ℝ) ≤
                (((φ.length : ℝ) + 1) ^ (1 / (D : ℝ)) + 2) ^ (D : ℝ) := by
              rw [Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
              exact pow_add_pow_le (by positivity) (by positivity) (by omega)
            have hm'R : (((guard3 φ).length : ℝ) + 1) ≤ (φ.length : ℝ) + 3 := by
              exact_mod_cast (by omega : (guard3 φ).length + 1 ≤ φ.length + 3)
            linarith
          calc (((guard3 φ).length : ℝ) + 1) ^ (1 / (D : ℝ))
              ≤ ((((φ.length : ℝ) + 1) ^ (1 / (D : ℝ)) + 2) ^ (D : ℝ)) ^ (1 / (D : ℝ)) :=
                Real.rpow_le_rpow (by positivity) hle_sum (by positivity)
            _ = ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ)) + 2 := by
                rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hDpos.ne', Real.rpow_one]
        exact (by exact_mod_cast h1 : (gammaFn D (guard3 φ).length : ℝ) ≤ _).trans (h2.trans h3)
      have hlin_X : ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ)) ≤ X := by
        have hy : ∀ y : ℝ, 0 ≤ y → y ≤ (2 : ℝ) ^ y := fun y hy0 => by
          have hl2 := log_two_gt_half
          have h1 : (1 : ℝ) + y * Real.log 2 + (y * Real.log 2) ^ 2 / 2 ≤
              Real.exp (y * Real.log 2) := by
            simpa [Finset.sum_range_succ, Nat.factorial] using
              Real.sum_le_exp_of_nonneg (show 0 ≤ y * Real.log 2 by positivity) 3
          have h2 : (2 : ℝ) ^ y = Real.exp (y * Real.log 2) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
          rw [h2]
          have h3 : (1 : ℝ) + y / 2 + y ^ 2 / 8 ≤
              (1 : ℝ) + y * Real.log 2 + (y * Real.log 2) ^ 2 / 2 := by
            have hyl : y / 2 ≤ y * Real.log 2 := by nlinarith only [hy0, hl2]
            nlinarith only [hy0, hyl]
          nlinarith only [h1, h3, sq_nonneg (y - 2)]
        exact hy _ (by positivity)
      push_cast
      have hγ0_pos : (3 : ℝ) ≤ (γ₀ : ℝ) := by exact_mod_cast (by omega : 3 ≤ γ₀)
      nlinarith only [hfn, hlin_X, hγ0_pos, hX1]
  have hcnt_poly : (((encNat (gDepth φ)).length + 1 : ℕ) : ℝ) ^ (2 : ℕ) ≤
      (10 * ((γ₀ + 1 : ℕ) : ℝ)) * P ^ (2 : ℕ) := by
    have hsz_g : (encNat (gDepth φ)).length ≤ γ₀.size + L + 4 := by
      dsimp only [gDepth, gammaChoice]
      rw [encNat_apply, Nat.size_eq_bits_len]
      split_ifs
      · omega
      · have h1 : gammaFn D (guard3 φ).length ≤ (guard3 φ).length + 1 := by
          have h2 := Nat.div_le_self (2 ^ (Nat.log 2 ((guard3 φ).length + 1) / D))
            (Nat.log 2 (3 * (guard3 φ).length + 2) + 1)
          have h3 : 2 ^ (Nat.log 2 ((guard3 φ).length + 1) / D) ≤
              2 ^ Nat.log 2 ((guard3 φ).length + 1) :=
            Nat.pow_le_pow_right (by omega) (Nat.div_le_self _ _)
          exact h2.trans (h3.trans (Nat.pow_log_le_self 2 (by omega)))
        have h4 : (guard3 φ).length ≤ L + 2 := by
          have hL : φ.length ≤ L := length_le_length_encList _ φ
          dsimp only [guard3]; split_ifs
          · omega
          · simp
        exact (Nat.size_le_self _).trans (by omega)
    have hle_R : (((encNat (gDepth φ)).length + 1 : ℕ) : ℝ) ^ (2 : ℕ) ≤
        ((γ₀.size + 1 + (L + 4) : ℕ) : ℝ) ^ (2 : ℕ) := by
      exact_mod_cast Nat.pow_le_pow_left (by omega) 2
    have hfin : ((γ₀.size + 1 + (L + 4) : ℕ) : ℝ) ^ (2 : ℕ) ≤
        (10 * ((γ₀ + 1 : ℕ) : ℝ)) * P ^ (2 : ℕ) := by
      have hnat : (γ₀.size + 1 + (L + 4)) ^ 2 ≤ 10 * (γ₀ + 1) * (L + 1) ^ 2 := by
        have hsz4 : (γ₀.size + 1) ^ 2 ≤ 4 * (γ₀ + 1) := by
          have h1 : γ₀.size ≤ Nat.log 2 γ₀ + 1 :=
            Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by omega) γ₀)
          have hind : ∀ t : ℕ, 4 ≤ t → (t + 2) ^ 2 ≤ 4 * 2 ^ t := by
            intro t ht; induction t with
            | zero => omega
            | succ t iht =>
                rcases (show t = 3 ∨ 4 ≤ t by omega) with rfl | ht'
                · norm_num
                · have := iht ht'; rw [pow_succ 2 t]; nlinarith
          have hlog4 : 4 ≤ Nat.log 2 γ₀ :=
            (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
          have h3 : 2 ^ (Nat.log 2 γ₀) ≤ γ₀ := Nat.pow_log_le_self 2 (by omega)
          have := hind _ hlog4; nlinarith
        have h1 : (γ₀.size + 1 + (L + 4)) ^ 2 ≤ 2 * (γ₀.size + 1) ^ 2 + 2 * (L + 4) ^ 2 := by
          zify; nlinarith [sq_nonneg ((γ₀.size + 1 : ℤ) - (L + 4))]
        have h2 : (L + 4) ^ 2 ≤ 16 * (L + 1) ^ 2 := by nlinarith
        have h3 : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hγ17 : 17 ≤ γ₀ + 1 := by omega
        nlinarith
      dsimp only [P]
      exact_mod_cast hnat
    exact hle_R.trans hfin
  have hB_pow : (((B_st φ + 1 : ℕ) : ℝ)) ^ ds ≤
      ((CB : ℝ) ^ ds) * (X ^ (3 * ds) * P ^ (eB * ds)) := by
    have hB1 := hB_real φ
    have hX3 : (2 : ℝ) ^ (3 * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) = X ^ (3 : ℕ) := by
      dsimp only [X]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
      norm_cast
    rw [hX3] at hB1
    calc (((B_st φ + 1 : ℕ) : ℝ)) ^ ds
        ≤ ((CB : ℝ) * (X ^ (3 : ℕ) * P ^ eB)) ^ ds :=
          pow_le_pow_left₀ (by positivity) hB1 ds
      _ = ((CB : ℝ) ^ ds) * (X ^ (3 * ds) * P ^ (eB * ds)) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  have hB_lin : ((B_st φ : ℕ) : ℝ) ≤ (CB : ℝ) * (X ^ (3 : ℕ) * P ^ eB) := by
    have hB1 := hB_real φ
    have hX3 : (2 : ℝ) ^ (3 * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) = X ^ (3 : ℕ) := by
      dsimp only [X]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
      norm_cast
    rw [hX3] at hB1
    have : ((B_st φ : ℕ) : ℝ) ≤ ((B_st φ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    exact this.trans hB1
  have hP_dn : P ^ dn ≤ P ^ e_fin := pow_le_pow_right₀ hP1 (by omega)
  have hP_di : P ^ di ≤ P ^ e_fin := pow_le_pow_right₀ hP1 (by omega)
  have hP_ds : P ^ (eB * ds) ≤ P ^ (eB * (ds + 1) + 2) := by
    refine pow_le_pow_right₀ hP1 ?_; nlinarith
  have hP_eB : P ^ eB ≤ P ^ (eB * (ds + 1) + 2) := by
    refine pow_le_pow_right₀ hP1 ?_; nlinarith
  have hP_2 : P ^ (2 : ℕ) ≤ P ^ (eB * (ds + 1) + 2) := pow_le_pow_right₀ hP1 (by omega)
  have hX_3ds : X ^ (3 * ds) ≤ X ^ (3 * ds + 3) := pow_le_pow_right₀ hX1 (by omega)
  have hX_3 : X ^ (3 : ℕ) ≤ X ^ (3 * ds + 3) := pow_le_pow_right₀ hX1 (by omega)
  have hX_0 : (1 : ℝ) ≤ X ^ (3 * ds + 3) := one_le_pow₀ hX1
  have hinner :
      (((B_st φ + 1 : ℕ) : ℝ)) ^ ds + ((B_st φ : ℕ) : ℝ) +
        (((encNat (gDepth φ)).length + 1 : ℕ) : ℝ) ^ (2 : ℕ) ≤
      (12 * ((CB : ℝ) + 1) ^ (ds + 1)) * (X ^ (3 * ds + 3) * P ^ (eB * (ds + 1) + 2)) := by
    have hCB_ds : (CB : ℝ) ^ ds ≤ ((CB : ℝ) + 1) ^ (ds + 1) :=
      (pow_le_pow_left₀ (by positivity) (by linarith) ds).trans
        (pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ (CB : ℝ) by positivity]) (by omega))
    have hCB_1 : (CB : ℝ) ≤ ((CB : ℝ) + 1) ^ (ds + 1) :=
      (by rw [pow_one]; linarith : (CB : ℝ) ≤ ((CB : ℝ) + 1) ^ (1 : ℕ)).trans
        (pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ (CB : ℝ) by positivity]) (by omega))
    have hγ_le_CB : ((γ₀ + 1 : ℕ) : ℝ) ≤ (CB : ℝ) := by exact_mod_cast hγ_CB
    have h10γ : 10 * ((γ₀ + 1 : ℕ) : ℝ) ≤ 10 * ((CB : ℝ) + 1) ^ (ds + 1) := by linarith
    have h1 := hB_pow.trans (mul_le_mul hCB_ds
      (mul_le_mul hX_3ds hP_ds (by positivity) (by positivity)) (by positivity) (by positivity))
    have h2 := hB_lin.trans (mul_le_mul hCB_1
      (mul_le_mul hX_3 hP_eB (by positivity) (by positivity)) (by positivity) (by positivity))
    have h3 := hcnt_poly.trans (mul_le_mul h10γ
      (hP_2.trans (le_mul_of_one_le_left (by positivity) hX_0)) (by positivity) (by positivity))
    linarith
  have hX_main : X ^ (3 * ds + 4) ≤
      (2 : ℝ) ^ ((C_fin : ℝ) * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) :=
    hXpow (3 * ds + 4) (by dsimp [C_fin]; omega)
  have hP_main : P ^ (eB * (ds + 1) + 2) ≤ P ^ e_fin :=
    pow_le_pow_right₀ hP1 (by dsimp [e_fin]; omega)
  have hX_ge : (1 : ℝ) ≤ (2 : ℝ) ^ ((C_fin : ℝ) * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hprod_le : ((gDepth φ + 1 : ℕ) : ℝ) *
      ((((B_st φ + 1 : ℕ) : ℝ)) ^ ds + ((B_st φ : ℕ) : ℝ) +
        (((encNat (gDepth φ)).length + 1 : ℕ) : ℝ) ^ (2 : ℕ)) ≤
      (((γ₀ + 1 : ℕ) : ℝ) * (12 * ((CB : ℝ) + 1) ^ (ds + 1))) *
        ((2 : ℝ) ^ ((C_fin : ℝ) * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) * P ^ e_fin) := by
    calc ((gDepth φ + 1 : ℕ) : ℝ) * _
        ≤ (((γ₀ + 1 : ℕ) : ℝ) * X) *
            ((12 * ((CB : ℝ) + 1) ^ (ds + 1)) * (X ^ (3 * ds + 3) * P ^ (eB * (ds + 1) + 2))) :=
          mul_le_mul hgd_le hinner (by positivity) (by positivity)
      _ = (((γ₀ + 1 : ℕ) : ℝ) * (12 * ((CB : ℝ) + 1) ^ (ds + 1))) *
            (X ^ (3 * ds + 4) * P ^ (eB * (ds + 1) + 2)) := by rw [pow_succ]; ring
      _ ≤ (((γ₀ + 1 : ℕ) : ℝ) * (12 * ((CB : ℝ) + 1) ^ (ds + 1))) *
            ((2 : ℝ) ^ ((C_fin : ℝ) * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) * P ^ e_fin) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hX_main hP_main (by positivity) (by positivity))
            (by positivity)
  have hinit_le : P ^ dn + P ^ di ≤
      2 * ((2 : ℝ) ^ ((C_fin : ℝ) * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) * P ^ e_fin) := by
    have h1 : P ^ dn ≤
      (2 : ℝ) ^ ((C_fin : ℝ) * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) * P ^ e_fin :=
      hP_dn.trans (le_mul_of_one_le_left (by positivity) hX_ge)
    have h2 : P ^ di ≤
      (2 : ℝ) ^ ((C_fin : ℝ) * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) * P ^ e_fin :=
      hP_di.trans (le_mul_of_one_le_left (by positivity) hX_ge)
    linarith
  have hcoeff_sum :
      2 + ((γ₀ + 1 : ℕ) : ℝ) * (12 * ((CB : ℝ) + 1) ^ (ds + 1)) ≤ M_fin := by
    dsimp only [M_fin]
    have hγ1 : (1 : ℝ) ≤ ((γ₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ γ₀ + 1)
    have hCB1 : (0 : ℝ) ≤ ((CB : ℝ) + 1) ^ (ds + 1) := by positivity
    nlinarith only [hγ1, hCB1]
  push_cast
  dsimp only [P] at hprod_le hinit_le
  have hXP_nn : (0 : ℝ) ≤ (2 : ℝ) ^ ((C_fin : ℝ) * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) *
      (((L : ℝ) + 1) ^ e_fin) := by positivity
  have hsum_le : (((L : ℝ) + 1) ^ dn + ((L : ℝ) + 1) ^ di) +
      ((gDepth φ + 1 : ℕ) : ℝ) *
        ((((B_st φ + 1 : ℕ) : ℝ)) ^ ds + ((B_st φ : ℕ) : ℝ) +
          (((encNat (gDepth φ)).length + 1 : ℕ) : ℝ) ^ (2 : ℕ)) ≤
      M_fin * ((2 : ℝ) ^ ((C_fin : ℝ) * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) *
        (((L : ℝ) + 1) ^ e_fin)) := by
    calc _ ≤ 2 * ((2 : ℝ) ^ ((C_fin : ℝ) * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) *
              (((L : ℝ) + 1) ^ e_fin)) +
            (((γ₀ + 1 : ℕ) : ℝ) * (12 * ((CB : ℝ) + 1) ^ (ds + 1))) *
              ((2 : ℝ) ^ ((C_fin : ℝ) * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) *
                (((L : ℝ) + 1) ^ e_fin)) := add_le_add hinit_le hprod_le
      _ = (2 + ((γ₀ + 1 : ℕ) : ℝ) * (12 * ((CB : ℝ) + 1) ^ (ds + 1))) *
            ((2 : ℝ) ^ ((C_fin : ℝ) * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) *
              (((L : ℝ) + 1) ^ e_fin)) := by ring
      _ ≤ M_fin * ((2 : ℝ) ^ ((C_fin : ℝ) * ((φ.length : ℝ) + 1) ^ (1 / (D : ℝ))) *
            (((L : ℝ) + 1) ^ e_fin)) := mul_le_mul_of_nonneg_right hcoeff_sum hXP_nn
  push_cast at hsum_le
  simpa only [L, P, add_assoc] using hsum_le

/-- Core variable-depth reduction: if `alg` is a polynomial-time congestion algorithm whose ratio
on `G_{γ(m)}(φ)` (with `|V| ≥ 16`) is strictly below `1 + γ(m) (1 - ρ)`, then `GapExactThreeSAT`
is solvable in power-exponential time with exponent `1 / D`. -/
private theorem exists_powerExpTime_of_congestion_approx (D : ℕ) (hD : 2 ≤ D) (c : ℝ)
    {alg : EncodedCongestionInstance → ℚ}
    (halg_poly : ComputableInPolyTime alg encEncodedCongestionInstance encRat)
    (halg_approx : ∀ inst : EncodedCongestionInstance, inst.WellFormed →
      16 ≤ inst.network.numVertices →
      inst.optCongestion ≤ (alg inst : ℝ) ∧
      (alg inst : ℝ) ≤
        max c (((1 - pcpSoundness) / (5 * (D : ℝ))) * logLogRatio inst.network.numVertices) *
          inst.optCongestion) :
    ∃ dec : CNF ℕ → Bool,
      ComputableInPowerExpTime dec encCNF encBool List.length (1 / (D : ℝ)) ∧
      (∀ φ ∈ (GapExactThreeSAT pcpSoundness).yes, dec φ = true) ∧
      (∀ φ ∈ (GapExactThreeSAT pcpSoundness).no, dec φ = false) := by
  have hD1 : 1 ≤ D := by omega
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  set M₀ : ℕ := (64 * D) ^ (4 * D) + (⌈max 1 c / (1 - pcpSoundness)⌉₊ + 1) ^ (2 * D) + 16
  set γ₀ : ℕ := max (12 * M₀ + 16) (⌈max 1 c / (1 - pcpSoundness)⌉₊ + 1)
  have hM₀_ge : 16 ≤ M₀ := by dsimp [M₀]; omega
  have hγ₀_ge : 16 ≤ γ₀ := by dsimp [γ₀]; omega
  let gDepth (φ : CNF ℕ) : ℕ := gammaChoice D M₀ γ₀ (guard3 φ).length
  let stateFn (φ : CNF ℕ) : GadgetState :=
    (stepGadget (compact3CNFOfCNF (guard3 φ)))^[gDepth φ] baseGadget
  let dec (φ : CNF ℕ) : Bool :=
    decide ((1 : ℚ) + (gDepth φ : ℚ) * pcpGapRat ≤ alg (toEncodedInstance (stateFn φ)))
  have hstate_time :
      ComputableInPowerExpTime stateFn encCNF encGadgetState List.length (1 / (D : ℝ)) :=
    gadget_stateFn_powerExpTime D M₀ γ₀ hD hM₀_ge hγ₀_ge
  have hdepth_pow :
      ComputableInPowerExpTime gDepth encCNF encNat List.length (1 / (D : ℝ)) := by
    have hdepth_poly : ComputableInPolyTime gDepth encCNF encNat :=
      (computableInPolyTime_gammaChoice D M₀ γ₀).comp computableInPolyTime_guard3
    obtain ⟨e, he⟩ := ComputableInExpTime.of_computableInPolyTime (μ := fun _ => 0) hdepth_poly
    refine ⟨0, e, ?_⟩
    simpa [ComputableInExpTime] using he
  have hpair_time :
      ComputableInPowerExpTime (fun φ => (gDepth φ, stateFn φ)) encCNF
        (encPair encNat encGadgetState) List.length (1 / (D : ℝ)) :=
    hdepth_pow.prod hstate_time
  have hpost_poly : ComputableInPolyTime
      (fun p : ℕ × GadgetState =>
        decide ((1 : ℚ) + (p.1 : ℚ) * pcpGapRat ≤ alg (toEncodedInstance p.2)))
      (encPair encNat encGadgetState) encBool :=
    ComputableInPolyTime.rat_le'
      (ComputableInPolyTime.rat_add' (const 1)
        (ComputableInPolyTime.rat_mul' (rat_natCast.comp (fst _ _)) (const pcpGapRat)))
      (halg_poly.comp (computableInPolyTime_toEncodedInstance.comp (snd _ _)))
  have hpost_pow : ComputableInPowerExpTime
      (fun p : ℕ × GadgetState =>
        decide ((1 : ℚ) + (p.1 : ℚ) * pcpGapRat ≤ alg (toEncodedInstance p.2)))
      (encPair encNat encGadgetState) encBool (fun _ => 0) 0 := by
    obtain ⟨e, he⟩ := ComputableInExpTime.of_computableInPolyTime (μ := fun _ => 0) hpost_poly
    exact ⟨0, e, by simpa [ComputableInExpTime] using he⟩
  have hdec_time : ComputableInPowerExpTime dec encCNF encBool List.length (1 / (D : ℝ)) := by
    have hcomp := hpost_pow.comp hpair_time (b := 0) (K := 0) (fun _ => by simp) le_rfl
    simpa [Function.comp_def, max_eq_left (by positivity : (0 : ℝ) ≤ 1 / (D : ℝ))] using hcomp
  -- Step 3: verify correctness on yes- and no-instances of `GapExactThreeSAT pcpSoundness`.
  refine ⟨dec, hdec_time, fun φ hφ => ?_, fun φ hφ => ?_⟩
  · rw [yes_GapExactThreeSAT] at hφ
    have hgf : guard3 φ = φ := by
      have hall : (φ.all fun cl => decide (cl.length = 3)) = true :=
        List.all_eq_true.mpr fun cl hcl => decide_eq_true (hφ.1 cl hcl)
      simp only [guard3, hall, ↓reduceIte]
    have hst : toEncodedInstance (stateFn φ) = gadgetReduction (gDepth φ) φ := by
      dsimp only [stateFn]; rw [gadgetReduction_eq, hgf]; rfl
    have hwf := gadgetReduction_wellFormed (gDepth φ) hφ.1
    have hge := gadgetReduction_optCongestion_ge (gDepth φ) hφ.1 hφ.2
    have hV16 : 16 ≤ (gadgetReduction (gDepth φ) φ).network.numVertices := by
      set F := compact3CNFOfCNF φ
      have hm : 2 ≤ F.clauses.length := (compact3CNFOfCNF_props hφ.1).1
      have hγ1 : 4 ≤ gDepth φ := by
        dsimp only [gDepth, gammaChoice]; rw [hgf]
        split_ifs with hlt
        · omega
        · push Not at hlt
          have hlb := gammaFn_lower_bound D hD1 (m := φ.length) (by dsimp [M₀] at hlt; omega)
          have h1 : (4 : ℝ) ≤ ((φ.length : ℝ) + 1) ^ (1 / (2 * (D : ℝ))) := by
            have hbase : (4 : ℝ) ^ (2 * (D : ℝ)) ≤ (φ.length : ℝ) + 1 := by
              have h4 : (4 : ℕ) ^ (2 * D) ≤ (64 * D) ^ (4 * D) := by
                have h1' : (4 : ℕ) ≤ 64 * D := by omega
                calc (4 : ℕ) ^ (2 * D) ≤ (64 * D) ^ (2 * D) := Nat.pow_le_pow_left h1' _
                  _ ≤ (64 * D) ^ (4 * D) := Nat.pow_le_pow_right (by omega) (by omega)
              have h5 : (4 : ℕ) ^ (2 * D) ≤ φ.length + 1 := h4.trans (by dsimp [M₀] at hlt; omega)
              have h2D : ((2 * D : ℕ) : ℝ) = 2 * (D : ℝ) := by push_cast; ring
              rw [← h2D, Real.rpow_natCast]
              exact_mod_cast h5
            calc (4 : ℝ) = ((4 : ℝ) ^ (2 * (D : ℝ))) ^ (1 / (2 * (D : ℝ))) := by
                  rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel (by positivity),
                    Real.rpow_one]
              _ ≤ ((φ.length : ℝ) + 1) ^ (1 / (2 * (D : ℝ))) :=
                  Real.rpow_le_rpow (by positivity) hbase (by positivity)
          have : (4 : ℝ) ≤ (gammaFn D φ.length : ℝ) := h1.trans hlb
          exact_mod_cast this
      have hV := ((numVertices_iterateGadget_le F hm (gDepth φ)).2.1 (by omega)).1
      have h2pow : 16 ≤ 2 ^ (gDepth φ) :=
        (by norm_num : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by omega) hγ1)
      have hmpow : 2 ^ (gDepth φ) ≤ F.clauses.length ^ (gDepth φ) := Nat.pow_le_pow_left hm _
      rw [gadgetReduction_eq, toEncodedInstance_network]
      exact h2pow.trans (hmpow.trans hV)
    have hlb := (halg_approx _ hwf hV16).1
    dsimp only [dec]
    rw [hst, decide_eq_true_eq]
    have hthr : ((1 : ℚ) + (gDepth φ : ℚ) * pcpGapRat : ℝ) =
        1 + (gDepth φ : ℝ) * (1 - pcpSoundness) := by
      push_cast; rw [pcpGapRat_cast]
    exact_mod_cast (show ((1 : ℚ) + (gDepth φ : ℚ) * pcpGapRat : ℝ) ≤
        (alg (gadgetReduction (gDepth φ) φ) : ℝ) by linarith)
  · rw [mem_no_GapExactThreeSAT pcpSoundness_lt_one] at hφ
    have hgf : guard3 φ = φ := by
      have hall : (φ.all fun cl => decide (cl.length = 3)) = true :=
        List.all_eq_true.mpr fun cl hcl => decide_eq_true (hφ.1 cl hcl)
      simp only [guard3, hall, ↓reduceIte]
    have hst : toEncodedInstance (stateFn φ) = gadgetReduction (gDepth φ) φ := by
      dsimp only [stateFn]; rw [gadgetReduction_eq, hgf]; rfl
    set F := compact3CNFOfCNF φ
    have hm : 2 ≤ F.clauses.length := (compact3CNFOfCNF_props hφ.1).1
    have hwf := gadgetReduction_wellFormed (gDepth φ) hφ.1
    have hle1 := gadgetReduction_optCongestion_le_one (gDepth φ) hφ.1 hφ.2
    -- Prove `16 ≤ |V|` and `max c (k * logLogRatio |V|) < 1 + gDepth φ * (1 - ρ)`!
    have hgap_strict : 16 ≤ (gadgetReduction (gDepth φ) φ).network.numVertices ∧
        max c (((1 - pcpSoundness) / (5 * (D : ℝ))) *
          logLogRatio (gadgetReduction (gDepth φ) φ).network.numVertices) <
        1 + (gDepth φ : ℝ) * (1 - pcpSoundness) := by
      set γ := gDepth φ
      have hFm_eq : F.clauses.length = (normCNF φ).length := by
        simp [F, compact3CNFOfCNF_clauses, CNF.compact, CNF.relabel]
      have hγ_ge4 : 4 ≤ γ ∧ (max 1 c / (1 - pcpSoundness) < (γ : ℝ)) := by
        dsimp only [γ, gDepth, gammaChoice]; rw [hgf]
        split_ifs with hlt
        · refine ⟨by omega, ?_⟩
          have h1 : ⌈max 1 c / (1 - pcpSoundness)⌉₊ + 1 ≤ γ₀ := le_max_right _ _
          have h2 : max 1 c / (1 - pcpSoundness) ≤ (⌈max 1 c / (1 - pcpSoundness)⌉₊ : ℝ) :=
            Nat.le_ceil _
          have h3 : ((⌈max 1 c / (1 - pcpSoundness)⌉₊ + 1 : ℕ) : ℝ) ≤ (γ₀ : ℝ) := by
            exact_mod_cast h1
          push_cast at h3; linarith
        · push Not at hlt
          have hlb := gammaFn_lower_bound D hD1 (m := φ.length) (by dsimp [M₀] at hlt; omega)
          have h64 : (4 : ℝ) ≤ (gammaFn D φ.length : ℝ) := by
            have hbase : (4 : ℝ) ^ (2 * (D : ℝ)) ≤ (φ.length : ℝ) + 1 := by
              have h1 : (4 : ℕ) ^ (2 * D) ≤ (64 * D) ^ (4 * D) :=
                (Nat.pow_le_pow_left (by omega) _).trans
                  (Nat.pow_le_pow_right (by omega) (by omega))
              have h2 : (4 : ℕ) ^ (2 * D) ≤ φ.length + 1 := h1.trans (by dsimp [M₀] at hlt; omega)
              have h2D : ((2 * D : ℕ) : ℝ) = 2 * (D : ℝ) := by push_cast; ring
              rw [← h2D, Real.rpow_natCast]
              exact_mod_cast h2
            have hroot : (4 : ℝ) ≤ ((φ.length : ℝ) + 1) ^ (1 / (2 * (D : ℝ))) := by
              calc (4 : ℝ) = ((4 : ℝ) ^ (2 * (D : ℝ))) ^ (1 / (2 * (D : ℝ))) := by
                    rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel (by positivity),
                      Real.rpow_one]
                _ ≤ ((φ.length : ℝ) + 1) ^ (1 / (2 * (D : ℝ))) :=
                    Real.rpow_le_rpow (by positivity) hbase (by positivity)
            exact hroot.trans hlb
          refine ⟨by exact_mod_cast h64, ?_⟩
          set Kc : ℕ := ⌈max 1 c / (1 - pcpSoundness)⌉₊ + 1
          have hKc_le : ((Kc : ℕ) : ℝ) ≤ ((φ.length : ℝ) + 1) ^ (1 / (2 * (D : ℝ))) := by
            have hbase : ((Kc : ℕ) : ℝ) ^ (2 * (D : ℝ)) ≤ (φ.length : ℝ) + 1 := by
              have h2 : Kc ^ (2 * D) ≤ φ.length + 1 := by dsimp [M₀, Kc] at hlt ⊢; omega
              have h2D : ((2 * D : ℕ) : ℝ) = 2 * (D : ℝ) := by push_cast; ring
              rw [← h2D, Real.rpow_natCast]
              exact_mod_cast h2
            calc ((Kc : ℕ) : ℝ) = (((Kc : ℕ) : ℝ) ^ (2 * (D : ℝ))) ^ (1 / (2 * (D : ℝ))) := by
                  rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity),
                    Real.rpow_one]
              _ ≤ ((φ.length : ℝ) + 1) ^ (1 / (2 * (D : ℝ))) :=
                  Real.rpow_le_rpow (by positivity) hbase (by positivity)
          have hceil : max 1 c / (1 - pcpSoundness) < ((Kc : ℕ) : ℝ) := by
            dsimp [Kc]; push_cast; linarith [Nat.le_ceil (max 1 c / (1 - pcpSoundness))]
          exact hceil.trans_le (hKc_le.trans hlb)
      have hV_ge_pow : F.clauses.length ^ γ ≤ (gadgetReduction γ φ).network.numVertices := by
        rw [gadgetReduction_eq, toEncodedInstance_network]
        exact ((numVertices_iterateGadget_le F hm γ).2.1 (by omega)).1
      have hV_le_pow : (gadgetReduction γ φ).network.numVertices ≤ (3 * F.clauses.length) ^ γ := by
        rw [gadgetReduction_eq, toEncodedInstance_network]
        exact ((numVertices_iterateGadget_le F hm γ).2.1 (by omega)).2
      have hV16 : 16 ≤ (gadgetReduction γ φ).network.numVertices :=
        ((by norm_num : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by omega) hγ_ge4.1)).trans
          ((Nat.pow_le_pow_left hm γ).trans hV_ge_pow)
      refine ⟨hV16, ?_⟩
      have hratio_lt : ((1 - pcpSoundness) / (5 * (D : ℝ))) *
          logLogRatio (gadgetReduction γ φ).network.numVertices <
          1 + (γ : ℝ) * (1 - pcpSoundness) := by
        rw [logLogRatio_eq_of_ge hV16]
        set nV : ℝ := ((gadgetReduction γ φ).network.numVertices : ℝ)
        have hnV_ge : (F.clauses.length : ℝ) ^ γ ≤ nV := by
          dsimp only [nV]; exact_mod_cast hV_ge_pow
        have hnV_le : nV ≤ (3 * (F.clauses.length : ℝ)) ^ γ := by
          have : (gadgetReduction γ φ).network.numVertices ≤ (3 * F.clauses.length) ^ γ := hV_le_pow
          simpa [Nat.cast_pow, Nat.cast_mul] using (show (nV : ℝ) ≤
            ((3 * F.clauses.length) ^ γ : ℕ) by dsimp only [nV]; exact_mod_cast this)
        have hlog_le : Real.log nV ≤ (γ : ℝ) * Real.log (3 * (F.clauses.length : ℝ)) := by
          calc Real.log nV ≤ Real.log ((3 * (F.clauses.length : ℝ)) ^ γ) :=
                Real.log_le_log (by positivity) hnV_le
            _ = (γ : ℝ) * Real.log (3 * (F.clauses.length : ℝ)) := Real.log_pow _ γ
        have hlog_ge : (γ : ℝ) * Real.log (F.clauses.length : ℝ) ≤ Real.log nV := by
          calc (γ : ℝ) * Real.log (F.clauses.length : ℝ) = Real.log ((F.clauses.length : ℝ) ^ γ) :=
                (Real.log_pow _ γ).symm
            _ ≤ Real.log nV := Real.log_le_log (by positivity) hnV_ge
        have hll_pos : 0 < Real.log (Real.log nV) := by
          have : Real.exp 1 < Real.log nV :=
            lt_of_lt_of_le log_sixteen_gt_exp_one
              (Real.log_le_log (by norm_num) (by dsimp only [nV]; exact_mod_cast hV16))
          have : (1 : ℝ) < Real.log (Real.log nV) := by
            rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) this
          linarith
        -- Split `φ.length < M₀` vs `M₀ ≤ φ.length`.
        dsimp only [γ, gDepth, gammaChoice] at *
        rw [hgf] at *
        split_ifs with hlt
        · simp only [hlt, ↓reduceIte] at hlog_ge hlog_le
          have hFm_le : F.clauses.length ≤ M₀ := by
            rw [hFm_eq, normCNF_eq_ite]; dsimp [M₀]
            split_ifs
            · rw [sat2CNF_length]; omega
            · rw [List.length_append]; omega
            · omega
          have hM16 : (16 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast (by dsimp [M₀]; omega : 16 ≤ M₀)
          have hlog3M_pos : 0 < Real.log (3 * (M₀ : ℝ)) := Real.log_pos (by linarith)
          have hlog_nV_gt : 3 * (M₀ : ℝ) < Real.log nV := by
            have h1 : (γ₀ : ℝ) * (1 / 2) < (γ₀ : ℝ) * Real.log (F.clauses.length : ℝ) := by
              have h2 : Real.log 2 ≤ Real.log (F.clauses.length : ℝ) :=
                Real.log_le_log (by norm_num) (by exact_mod_cast hm)
              have h3 := log_two_gt_half
              have hγ_pos : (0 : ℝ) < (γ₀ : ℝ) := by positivity
              nlinarith
            have h2 : 3 * (M₀ : ℝ) < (γ₀ : ℝ) * (1 / 2) := by
              have : 12 * M₀ + 16 ≤ γ₀ := le_max_left _ _
              have : (12 * (M₀ : ℝ) + 16) ≤ (γ₀ : ℝ) := by exact_mod_cast this
              linarith
            linarith
          have hll_gt : Real.log (3 * (M₀ : ℝ)) < Real.log (Real.log nV) :=
            Real.log_lt_log (by linarith) hlog_nV_gt
          have hlog_nV_le : Real.log nV ≤ (γ₀ : ℝ) * Real.log (3 * (M₀ : ℝ)) :=
            hlog_le.trans (mul_le_mul_of_nonneg_left
              (Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 3 hFm_le))
              (by positivity))
          have hquot_le : Real.log nV / Real.log (Real.log nV) ≤ (γ₀ : ℝ) := by
            rw [div_le_iff₀ hll_pos]
            exact hlog_nV_le.trans (mul_le_mul_of_nonneg_left hll_gt.le (by positivity))
          have hk_lt : (1 - pcpSoundness) / (5 * (D : ℝ)) * (Real.log nV / Real.log (Real.log nV)) ≤
              (1 - pcpSoundness) / 10 * (γ₀ : ℝ) := by
            have h1 : (1 - pcpSoundness) / (5 * (D : ℝ)) ≤ (1 - pcpSoundness) / 10 := by
              refine div_le_div_of_nonneg_left (by linarith [pcpSoundness_lt_one]) (by norm_num) ?_
              have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
              linarith
            calc _ ≤ (1 - pcpSoundness) / (5 * (D : ℝ)) * (γ₀ : ℝ) :=
                  mul_le_mul_of_nonneg_left hquot_le (by have := pcpSoundness_lt_one; positivity)
              _ ≤ (1 - pcpSoundness) / 10 * (γ₀ : ℝ) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
          have hpos_g : 0 < (γ₀ : ℝ) * (1 - pcpSoundness) := by
            have := pcpSoundness_lt_one; positivity
          linarith
        · simp only [hlt, ↓reduceIte] at hlog_ge hlog_le
          push Not at hlt
          have hFm_eq_m : F.clauses.length = φ.length := by
            rw [hFm_eq, normCNF_eq_ite]
            have hne1 : ¬(φ.length = 0) := by dsimp [M₀] at hlt; omega
            have hne2 : ¬(φ.length = 1) := by dsimp [M₀] at hlt; omega
            simp only [hne1, hne2, ↓reduceIte]
          have hlb := gammaFn_lower_bound D hD1 (m := φ.length) (by dsimp [M₀] at hlt; omega)
          have hlogm_ge1 : (1 : ℝ) ≤ Real.log (F.clauses.length : ℝ) := by
            rw [hFm_eq_m]
            have h16 : (16 : ℝ) ≤ (φ.length : ℝ) := by
              exact_mod_cast (by dsimp [M₀] at hlt; omega : 16 ≤ φ.length)
            have h1 := log_sixteen_gt_exp_one
            have h2 : (1 : ℝ) < Real.exp 1 := by
              have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num); linarith
            linarith [Real.log_le_log (by norm_num) h16]
          have hlog_ge_root : ((φ.length : ℝ) + 1) ^ (1 / (2 * (D : ℝ))) ≤ Real.log nV := by
            calc ((φ.length : ℝ) + 1) ^ (1 / (2 * (D : ℝ)))
                ≤ (gammaFn D φ.length : ℝ) := hlb
              _ ≤ (gammaFn D φ.length : ℝ) * Real.log (F.clauses.length : ℝ) :=
                le_mul_of_one_le_right (by positivity) hlogm_ge1
              _ ≤ Real.log nV := hlog_ge
          have hll_ge : (1 / (2 * (D : ℝ))) * Real.log ((φ.length : ℝ) + 1) ≤
              Real.log (Real.log nV) := by
            calc (1 / (2 * (D : ℝ))) * Real.log ((φ.length : ℝ) + 1)
                = Real.log (((φ.length : ℝ) + 1) ^ (1 / (2 * (D : ℝ)))) :=
                  (Real.log_rpow (by positivity) _).symm
              _ ≤ Real.log (Real.log nV) := Real.log_le_log (by positivity) hlog_ge_root
          have h3m_le_sq : 3 * (F.clauses.length : ℝ) ≤ ((φ.length : ℝ) + 1) ^ (2 : ℕ) := by
            rw [hFm_eq_m]
            have : (16 : ℝ) ≤ (φ.length : ℝ) := by
              exact_mod_cast (by dsimp [M₀] at hlt; omega : 16 ≤ φ.length)
            nlinarith
          have hlog3m_le : Real.log (3 * (F.clauses.length : ℝ)) ≤
            2 * Real.log ((φ.length : ℝ) + 1) := by
            calc Real.log (3 * (F.clauses.length : ℝ))
                ≤ Real.log (((φ.length : ℝ) + 1) ^ (2 : ℕ)) :=
                  Real.log_le_log (by positivity) h3m_le_sq
              _ = 2 * Real.log ((φ.length : ℝ) + 1) := by rw [Real.log_pow]; norm_num
          have hquot_le : Real.log nV / Real.log (Real.log nV) ≤
              4 * (D : ℝ) * (gammaFn D φ.length : ℝ) := by
            rw [div_le_iff₀ hll_pos]
            calc Real.log nV
                ≤ (gammaFn D φ.length : ℝ) * (2 * Real.log ((φ.length : ℝ) + 1)) :=
                  hlog_le.trans (mul_le_mul_of_nonneg_left hlog3m_le (by positivity))
              _ = (4 * (D : ℝ) * (gammaFn D φ.length : ℝ)) *
                    ((1 / (2 * (D : ℝ))) * Real.log ((φ.length : ℝ) + 1)) := by
                      field_simp [hDpos.ne']; ring
              _ ≤ (4 * (D : ℝ) * (gammaFn D φ.length : ℝ)) * Real.log (Real.log nV) :=
                  mul_le_mul_of_nonneg_left hll_ge (by positivity)
          have hmul_le : ((1 - pcpSoundness) / (5 * (D : ℝ))) *
              (Real.log nV / Real.log (Real.log nV)) ≤
              (4 / 5) * ((gammaFn D φ.length : ℝ) * (1 - pcpSoundness)) := by
            calc _ ≤ ((1 -
              pcpSoundness) / (5 * (D : ℝ))) * (4 * (D : ℝ) * (gammaFn D φ.length : ℝ)) :=
                  mul_le_mul_of_nonneg_left hquot_le (by have := pcpSoundness_lt_one; positivity)
              _ = (4 / 5) * ((gammaFn D φ.length : ℝ) * (1 - pcpSoundness)) := by
                  field_simp [hDpos.ne']
          have hpos_g : 0 < (gammaFn D φ.length : ℝ) * (1 - pcpSoundness) := by
            have h1 := pcpSoundness_lt_one
            have h2 : (0 : ℝ) < (gammaFn D φ.length : ℝ) := by
              have : (1 : ℝ) ≤ ((φ.length : ℝ) + 1) ^ (1 / (2 * (D : ℝ))) :=
                Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) φ.length]) (by positivity)
              linarith
            positivity
          linarith
      have hc_lt : c < 1 + (γ : ℝ) * (1 - pcpSoundness) := by
        have hpos : 0 < 1 - pcpSoundness := by linarith [pcpSoundness_lt_one]
        have := (div_lt_iff₀ hpos).mp hγ_ge4.2
        linarith [le_max_right (1 : ℝ) c]
      exact max_lt hc_lt hratio_lt
    have hub := (halg_approx _ hwf hgap_strict.1).2
    have hmax_nn : 0 ≤ max c (((1 - pcpSoundness) / (5 * (D : ℝ))) *
        logLogRatio (gadgetReduction (gDepth φ) φ).network.numVertices) := by
      have : 0 ≤ ((1 - pcpSoundness) / (5 * (D : ℝ))) *
          logLogRatio (gadgetReduction (gDepth φ) φ).network.numVertices := by
        have h1 := pcpSoundness_lt_one
        have h2 := one_lt_logLogRatio (gadgetReduction (gDepth φ) φ).network.numVertices
        positivity
      exact le_trans this (le_max_right _ _)
    have hthr : ((1 : ℚ) + (gDepth φ : ℚ) * pcpGapRat : ℝ) =
        1 + (gDepth φ : ℝ) * (1 - pcpSoundness) := by
      push_cast; rw [pcpGapRat_cast]
    have halt : (alg (gadgetReduction (gDepth φ) φ) : ℝ) <
        ((1 : ℚ) + (gDepth φ : ℚ) * pcpGapRat : ℝ) := by
      have h1 : max c (((1 - pcpSoundness) / (5 * (D : ℝ))) *
          logLogRatio (gadgetReduction (gDepth φ) φ).network.numVertices) *
          (gadgetReduction (gDepth φ) φ).optCongestion ≤
          max c (((1 - pcpSoundness) / (5 * (D : ℝ))) *
          logLogRatio (gadgetReduction (gDepth φ) φ).network.numVertices) * 1 :=
        mul_le_mul_of_nonneg_left hle1 hmax_nn
      rw [mul_one] at h1
      rw [hthr]
      exact (hub.trans h1).trans_lt hgap_strict.2
    dsimp only [dec]
    rw [hst, decide_eq_false_iff_not, not_le]
    exact_mod_cast halt

/-- **Theorem 3.1 (strong form under ETH)**: under Conjecture 3.1 (`ETH`), for every floor
constant `c : ℝ`, there exists `k > 0` such that no polynomial-time algorithm approximates dynamic
minimum congestion within ratio `max c (k * logLogRatio |V|)` (even only on well-formed instances
with `|V| ≥ 16`). -/
theorem theorem_3_1_eth_strong (hETH : Conjecture_3_1_ETH) (c : ℝ) :
    ∃ k : ℝ, 0 < k ∧
      ∀ alg : EncodedCongestionInstance → ℚ,
        ComputableInPolyTime alg encEncodedCongestionInstance encRat →
        ¬IsCongestionApprox alg (fun inst => max c (k * logLogRatio inst.network.numVertices)) := by
  set D : ℕ := 2 * pcpBlowupExp
  have hD : 2 ≤ D := by have := one_le_pcpBlowupExp; omega
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  refine ⟨(1 - pcpSoundness) / (5 * (D : ℝ)), by have := pcpSoundness_lt_one; positivity,
    fun alg halg_poly happrox => ?_⟩
  obtain ⟨dec, hdec_time, hyes, hno⟩ :=
    exists_powerExpTime_of_congestion_approx D hD c halg_poly
      (fun inst hwf _ => isCongestionApprox_iff.mp happrox inst hwf)
  have hβ1 : (pcpBlowupExp : ℝ) * (1 / (D : ℝ)) < 1 := by
    have hBpos : (0 : ℝ) < (pcpBlowupExp : ℝ) := by have := one_le_pcpBlowupExp; positivity
    have h1 : (D : ℝ) = 2 * (pcpBlowupExp : ℝ) := by dsimp [D]; push_cast; ring
    rw [h1]; field_simp [hBpos.ne']; norm_num
  exact gapExactThreeSAT_not_powerExpTime_eth hETH (by positivity) hβ1 hdec_time hyes hno

/-- **Theorem 3.1 (under ETH)** (`arXiv:2009.12291`, Section 3): under Conjecture 3.1 (`ETH`),
there exists `k > 0` such that no polynomial-time algorithm approximates dynamic minimum congestion
within ratio `max 1 (k * logLogRatio |V|)` (which equals `k * log |V| / log log |V|` for all
sufficiently large `|V|`). -/
theorem theorem_3_1_eth (hETH : Conjecture_3_1_ETH) :
    ∃ k : ℝ, 0 < k ∧
      ∀ alg : EncodedCongestionInstance → ℚ,
        ComputableInPolyTime alg encEncodedCongestionInstance encRat →
        ¬IsCongestionApprox alg (fun inst => max 1 (k * logLogRatio inst.network.numVertices)) :=
  theorem_3_1_eth_strong hETH 1

/-- **Theorem 3.1 (strong form under SH)**: under the Satisfiability Hypothesis (`SH`), for every
floor constant `c : ℝ`, there exists `k > 0` such that no polynomial-time algorithm approximates
dynamic minimum congestion within ratio `max c (k * logLogRatio |V|)`. -/
theorem theorem_3_1_sh_strong (hSH : SH) (c : ℝ) :
    ∃ k : ℝ, 0 < k ∧
      ∀ alg : EncodedCongestionInstance → ℚ,
        ComputableInPolyTime alg encEncodedCongestionInstance encRat →
        ¬IsCongestionApprox alg (fun inst => max c (k * logLogRatio inst.network.numVertices)) := by
  set D : ℕ := 2 * pcpBlowupExp
  have hD : 2 ≤ D := by have := one_le_pcpBlowupExp; omega
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  refine ⟨(1 - pcpSoundness) / (5 * (D : ℝ)), by have := pcpSoundness_lt_one; positivity,
    fun alg halg_poly happrox => ?_⟩
  obtain ⟨dec, hdec_time, hyes, hno⟩ :=
    exists_powerExpTime_of_congestion_approx D hD c halg_poly
      (fun inst hwf _ => isCongestionApprox_iff.mp happrox inst hwf)
  have hβ1 : (pcpBlowupExp : ℝ) * (1 / (D : ℝ)) < 1 := by
    have hBpos : (0 : ℝ) < (pcpBlowupExp : ℝ) := by have := one_le_pcpBlowupExp; positivity
    have h1 : (D : ℝ) = 2 * (pcpBlowupExp : ℝ) := by dsimp [D]; push_cast; ring
    rw [h1]; field_simp [hBpos.ne']; norm_num
  exact gapExactThreeSAT_not_powerExpTime_sh hSH (by positivity) hβ1 hdec_time hyes hno

/-- **Theorem 3.1 (under SH)** (`arXiv:2009.12291`, Section 3): under the Satisfiability Hypothesis
(`SH`), there exists `k > 0` such that no polynomial-time algorithm approximates dynamic minimum
congestion within ratio `max 1 (k * logLogRatio |V|)`. -/
theorem theorem_3_1_sh (hSH : SH) :
    ∃ k : ℝ, 0 < k ∧
      ∀ alg : EncodedCongestionInstance → ℚ,
        ComputableInPolyTime alg encEncodedCongestionInstance encRat →
        ¬IsCongestionApprox alg (fun inst => max 1 (k * logLogRatio inst.network.numVertices)) :=
  theorem_3_1_sh_strong hSH 1

end Papers.arxiv_2009_12291
