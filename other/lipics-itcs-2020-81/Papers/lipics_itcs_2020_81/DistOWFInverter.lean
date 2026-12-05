module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marshall Ball, Elette Boyle, Akshay Degwekar,
   Apoorvaa Deshpande, Alon Rosen, Vinod Vaikuntanathan, and Prashant Nalini Vasudevan,
   "Cryptography from information loss", lipics-itcs-2020-81, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2020.81. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2020_81.Basic
public import Papers.lipics_itcs_2020_81.DistOWF
import Papers.lipics_itcs_2020_81.YaoAmplification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.BitString.LinearHash
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF.Support
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size

/-!
# Distributional One-Way Functions: Full Impagliazzo–Luby TV Analysis

This file combines the single-trial hashing bounds (`DistOWF.lean`) with the independent first-hit
scanner and Markov inequality across fibers to prove the full finite Impagliazzo–Luby
distributional inversion total variation bound (`tvDist_ilDistInverter_le`) and constant-error
parameter selection (`exists_ilParams`).

## Main results

* `tvDist_ilDistInverter_le`: full Impagliazzo–Luby distributional TV bound.
* `exists_ilParams`: constant parameter selection `(s, R, K)` for any `γ ∈ (0, 1]`.
-/

open Filter Topology
open scoped ENNReal NNReal BigOperators
open Cslib Cslib.Probability Turing.MultiTapeTM

public section

namespace Papers.lipics_itcs_2020_81

/-! ### Connecting `ilDistInverter` to `firstHitFin` on independent trial seeds -/

private theorem ilDistInverter_eq_firstHitFin {m s R B : ℕ} (hR : 0 < R)
    (f : List Bool → List Bool) (evalA : List Bool → List Bool → List Bool)
    (y allSeeds : List Bool) :
    let N := (m + s + 1) * R
    let trialLen := (m + s) * m + (m + s) + B
    let lvl (k : Fin N) : ℕ := m + s - k.val / R
    let seeds : Fin N → BitString trialLen :=
      BitString.block (BitString.ofList (N * trialLen) allSeeds)
    ilDistInverter m s R B f evalA y allSeeds =
      firstHitFin
        (fun k sd => ilTrialValid m s (lvl k) f evalA y (List.ofFn sd))
        (fun k sd => ilTrialOut m s (lvl k) evalA y (List.ofFn sd))
        [] seeds := by
  intro N trialLen lvl seeds
  rw [ilDistInverter_eq, firstHitFin_eq_headD]
  have hlist : ilTrialList m s R = (List.finRange N).map fun k : Fin N => (lvl k, k.val) := by
    apply List.ext_getElem
    · simp [length_ilTrialList, N]
    · intro k hk1 _
      have hk : k < N := by rw [length_ilTrialList] at hk1; exact hk1
      rw [getElem_ilTrialList hR hk]
      simp [lvl]
  rw [hlist]
  dsimp only
  rw [List.filter_map, List.map_map]
  have hfilt : (List.finRange N).filter
        ((fun p : ℕ × ℕ => ilTrialValid m s p.1 f evalA y (BitString.listRow trialLen p.2 allSeeds))
          ∘ fun k : Fin N => (lvl k, k.val)) =
      (List.finRange N).filter
        (fun k : Fin N => ilTrialValid m s (lvl k) f evalA y (List.ofFn (seeds k))) := by
    congr 1; funext k
    simp only [Function.comp_def, seeds, BitString.listRow_eq_ofFn]
  rw [hfilt]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_def, seeds, BitString.listRow_eq_ofFn, trialLen]

private theorem ilDistInverter_dist_eq_firstHit {m s R B : ℕ} (hR : 0 < R)
    (f : List Bool → List Bool) (evalA : List Bool → List Bool → List Bool)
    (y : List Bool) :
    let N := (m + s + 1) * R
    let trialLen := (m + s) * m + (m + s) + B
    let lvl (k : Fin N) : ℕ := m + s - k.val / R
    (BitString.uniformList (N * trialLen)).map (ilDistInverter m s R B f evalA y) =
      (PMF.uniformOfFintype (Fin N → BitString trialLen)).map
        (firstHitFin
          (fun k sd => ilTrialValid m s (lvl k) f evalA y (List.ofFn sd))
          (fun k sd => ilTrialOut m s (lvl k) evalA y (List.ofFn sd)) []) := by
  intro N trialLen lvl
  rw [← BitString.uniformList_blocks N trialLen, PMF.map_comp]
  congr 1; funext allSeeds
  exact ilDistInverter_eq_firstHitFin hR f evalA y allSeeds

/-! ### Conditional distribution on a fiber `Sy` and per-`y` Impagliazzo–Luby TV bound -/

private theorem geometric_quarter_sum_le (d : ℕ) :
    ∑ j ∈ Finset.range d, ((1 / 4 : ℝ) ^ j) ≤ 4 / 3 := by
  have hgeom := geom_sum_eq (show (1 / 4 : ℝ) ≠ 1 by norm_num) d
  rw [hgeom]
  have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ d := by positivity
  norm_num at hgeom ⊢
  linarith

private theorem tvDist_il_good_y_le {m s R B : ℕ} (hR : 0 < R)
    (f : List Bool → List Bool) (evalA : List Bool → List Bool → List Bool)
    (y : List Bool) (δ : ℝ) (hδ : 0 ≤ δ) (hsd : (2 : ℝ)⁻¹ ^ s + δ ≤ 1 / 2)
    (hSy_ne : (Finset.univ.filter fun x : BitString m => f (List.ofFn x) = y).Nonempty)
    (hgood :
      let Sy : Finset (BitString m) := Finset.univ.filter fun x => f (List.ofFn x) = y
      (∑ i ∈ Finset.range (m + s + 1),
        (Sy.card : ℝ)⁻¹ * ∑ x ∈ Sy,
          (((PMF.uniformOfFintype (BitString ((m + s) * m) × BitString B)).map fun hc =>
            let h := List.ofFn hc.1
            let coins := List.ofFn hc.2
            let u := highBits (m + s).size i
            let z := BitString.LinearHash.wordHash i h (List.ofFn x)
            let Y := encPair encBits (encPair encBits (encPair encBits encBits)) (y, (u, (h, z)))
            let x' := (evalA Y coins).take m
            decide (¬(x'.length = m ∧ f x' = y ∧
              BitString.LinearHash.wordHash i h x' = z))) true).toReal) ≤ δ) :
    let Sy : Finset (BitString m) := Finset.univ.filter fun x => f (List.ofFn x) = y
    let N := (m + s + 1) * R
    let trialLen := (m + s) * m + (m + s) + B
    let unifSy : PMF (List Bool) :=
      (PMF.uniformOfFinset Sy hSy_ne).map List.ofFn
    tvDist ((BitString.uniformList (N * trialLen)).map (ilDistInverter m s R B f evalA y)) unifSy ≤
      2 * ((2 : ℝ)⁻¹ ^ s + δ) + (4 / 3 : ℝ) * R * ((2 : ℝ)⁻¹ ^ s) ^ 2 +
        (1 - (2 : ℝ)⁻¹ ^ (s + 2)) ^ R := by
  classical
  intro Sy N trialLen unifSy
  let Seed := BitString trialLen
  let lvl (k : Fin N) : ℕ := m + s - k.val / R
  let valid (k : Fin N) (sd : Seed) : Bool :=
    ilTrialValid m s (lvl k) f evalA y (List.ofFn sd)
  let out (k : Fin N) (sd : Seed) : List Bool :=
    ilTrialOut m s (lvl k) evalA y (List.ofFn sd)
  let col (k : Fin N) (sd : Seed) : Bool :=
    let h := (List.ofFn sd).take ((m + s) * m)
    let z := (((List.ofFn sd).drop ((m + s) * m)).take (m + s)).take (lvl k)
    decide (∃ x₁ ∈ Sy, ∃ x₂ ∈ Sy, x₁ ≠ x₂ ∧
      BitString.LinearHash.wordHash (lvl k) h (List.ofFn x₁) = z ∧
      BitString.LinearHash.wordHash (lvl k) h (List.ofFn x₂) = z)
  let P_all := PMF.uniformOfFintype (Fin N → Seed)
  let μ := PMF.uniformOfFintype Seed
  let Bdist := P_all.map (firstHitFin valid out [])
  have hBdist_eq :
      (BitString.uniformList (N * trialLen)).map (ilDistInverter m s R B f evalA y) = Bdist :=
    ilDistInverter_dist_eq_firstHit hR f evalA y
  rw [hBdist_eq]
  -- Choose the target level `iStar = Nat.clog 2 Sy.card + s` and prefix length `K`.
  have hcard_pos : 0 < Sy.card := Finset.card_pos.mpr hSy_ne
  have hcard_pos_r : (0 : ℝ) < (Sy.card : ℝ) := by positivity
  have hcard_le_2m : Sy.card ≤ 2 ^ m := by
    calc Sy.card ≤ Fintype.card (BitString m) := Finset.card_le_univ _
      _ = 2 ^ m := by simp [BitString]
  let cLog := Nat.clog 2 Sy.card
  have hcLog_le_m : cLog ≤ m := by
    exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr hcard_le_2m
  have hSy_le_clog : Sy.card ≤ 2 ^ cLog := Nat.le_pow_clog (by norm_num) Sy.card
  have hclog_lt_2Sy : 2 ^ cLog ≤ 2 * Sy.card := by
    by_cases h1 : Sy.card ≤ 1
    · have heq1 : Sy.card = 1 := by omega
      simp [cLog, heq1]
    · have hgt1 : 1 < Sy.card := by omega
      have hpos_c : 0 < cLog := Nat.clog_pos (by norm_num) hgt1
      have hlt : 2 ^ (cLog - 1) < Sy.card := by
        by_contra hle
        push Not at hle
        have := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
        omega
      have hpow : 2 ^ cLog = 2 * 2 ^ (cLog - 1) := by
        cases h : cLog with
        | zero => omega
        | succ d => simp [pow_succ, mul_comm]
      omega
  let iStar := cLog + s
  have hiStar_le : iStar ≤ m + s := by omega
  let K := (m + s - iStar + 1) * R
  have hKN : K ≤ N := Nat.mul_le_mul_right R (by omega)
  -- For every `k : Fin K`, its level `lvl (Fin.castLE hKN k)` lies in `[iStar, m + s]`.
  have hlvl_ge : ∀ k : Fin K, iStar ≤ lvl (Fin.castLE hKN k) := by
    intro k
    have hdiv : k.val / R < m + s - iStar + 1 :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.isLt)
    dsimp only [lvl, Fin.val_castLE]; omega
  have hlvl_le : ∀ k : Fin K, lvl (Fin.castLE hKN k) ≤ m + s := fun k => Nat.sub_le _ _
  -- Ratio `|Sy| / 2^i` at `i ≥ iStar` is `≤ 2^{-s}`, and at `iStar` is `≥ 2^{-(s+1)}`.
  have hratio_le : ∀ i, iStar ≤ i → (Sy.card : ℝ) / (2 : ℝ) ^ i ≤ (2 : ℝ)⁻¹ ^ s := by
    intro i hi
    have hpow : (2 : ℝ) ^ (cLog + s) ≤ (2 : ℝ) ^ i := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hi
    calc (Sy.card : ℝ) / (2 : ℝ) ^ i
        ≤ (2 : ℝ) ^ cLog / (2 : ℝ) ^ (cLog + s) := by
          gcongr
          exact_mod_cast hSy_le_clog
      _ = (2 : ℝ)⁻¹ ^ s := by
          rw [pow_add, inv_pow, div_eq_mul_inv, mul_inv_rev]
          field_simp
  have hratio_iStar_ge : (2 : ℝ)⁻¹ ^ (s + 1) ≤ (Sy.card : ℝ) / (2 : ℝ) ^ iStar := by
    have h2 : ((2 : ℝ) ^ cLog) ≤ 2 * (Sy.card : ℝ) := by exact_mod_cast hclog_lt_2Sy
    rw [inv_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : (2 : ℝ) ^ iStar = (2 : ℝ) ^ cLog * (2 : ℝ) ^ s := by
      dsimp only [iStar]; rw [pow_add]
    rw [hpow, pow_succ]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) s]
  -- Define `pFail k = ∏_{j < k} Pr[valid j = false]` and `W = ∑_{k : Fin K} pFail k * 2^{-lvl k}`.
  let pFail (k : Fin K) : ℝ :=
    ∏ j ∈ Finset.univ.filter (· < k), (μ.map (fun sd => !valid (Fin.castLE hKN j) sd) true).toReal
  let W : ℝ := ∑ k : Fin K, pFail k * ((2 : ℝ) ^ lvl (Fin.castLE hKN k))⁻¹
  have hpFail_nn : ∀ k : Fin K, 0 ≤ pFail k := fun k =>
    Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
  -- Define bad events `Col` (collision in `0..K-1`) and `Miss` (no valid hit in `0..K-1`).
  let Col (seeds : Fin N → Seed) : Bool :=
    decide (∃ k : Fin K, col (Fin.castLE hKN k) (seeds (Fin.castLE hKN k)) = true)
  let Miss (seeds : Fin N → Seed) : Bool :=
    decide (∀ k : Fin K, valid (Fin.castLE hKN k) (seeds (Fin.castLE hKN k)) = false)
  -- Per-level error `errY i ≤ δ` for all `i ≤ m + s`.
  let errAt (i : ℕ) (x : BitString m) : ℝ :=
    (((PMF.uniformOfFintype (BitString ((m + s) * m) × BitString B)).map fun hc =>
      let h := List.ofFn hc.1
      let coins := List.ofFn hc.2
      let u := highBits (m + s).size i
      let z := BitString.LinearHash.wordHash i h (List.ofFn x)
      let Y := encPair encBits (encPair encBits (encPair encBits encBits)) (y, (u, (h, z)))
      let x' := (evalA Y coins).take m
      decide (¬(x'.length = m ∧ f x' = y ∧
        BitString.LinearHash.wordHash i h x' = z))) true).toReal
  have herrY_le : ∀ i ≤ m + s, (Sy.card : ℝ)⁻¹ * ∑ x ∈ Sy, errAt i x ≤ δ := by
    intro i hi
    have hmem : i ∈ Finset.range (m + s + 1) := Finset.mem_range.mpr (by omega)
    have hnn : ∀ j ∈ Finset.range (m + s + 1), 0 ≤ (Sy.card : ℝ)⁻¹ * ∑ x ∈ Sy, errAt j x :=
      fun _ _ => mul_nonneg (inv_nonneg.mpr hcard_pos_r.le)
        (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
    exact (Finset.single_le_sum hnn hmem).trans hgood
  -- (A) Bound `|Sy| * W ≤ 1 / (1 - 2^{-s} - δ) ≤ 1 + 2 * (2^{-s} + δ)`.
  have hvalid_lower : ∀ k : Fin K,
      (Sy.card : ℝ) * ((2 : ℝ) ^ lvl (Fin.castLE hKN k))⁻¹ * (1 - (2 : ℝ)⁻¹ ^ s - δ) ≤
        (μ.map (valid (Fin.castLE hKN k)) true).toReal := by
    intro k
    set i := lvl (Fin.castLE hKN k)
    have hi_le : i ≤ m + s := hlvl_le k
    have hi_ge : iStar ≤ i := hlvl_ge k
    have hst := (il_single_trial_bounds (B := B) hi_le f evalA y).2.2
    have hrat := hratio_le i hi_ge
    have herr := herrY_le i hi_le
    have hsum_err : (∑ x ∈ Sy, errAt i x) / (2 : ℝ) ^ i ≤ (Sy.card : ℝ) / (2 : ℝ) ^ i * δ := by
      have h1 : ∑ x ∈ Sy, errAt i x ≤ (Sy.card : ℝ) * δ := by
        have := mul_le_mul_of_nonneg_left herr hcard_pos_r.le
        rwa [mul_inv_cancel_left₀ hcard_pos_r.ne'] at this
      calc (∑ x ∈ Sy, errAt i x) / (2 : ℝ) ^ i
          ≤ ((Sy.card : ℝ) * δ) / (2 : ℝ) ^ i := by gcongr
        _ = (Sy.card : ℝ) / (2 : ℝ) ^ i * δ := by ring
    have hmid : (Sy.card : ℝ) / (2 : ℝ) ^ i * (1 - (2 : ℝ)⁻¹ ^ s) ≤
        (Sy.card : ℝ) / (2 : ℝ) ^ i * (1 - (Sy.card : ℝ) / (2 : ℝ) ^ i) := by
      gcongr
    have hlhs : (Sy.card : ℝ) * ((2 : ℝ) ^ i)⁻¹ * (1 - (2 : ℝ)⁻¹ ^ s - δ) =
        (Sy.card : ℝ) / (2 : ℝ) ^ i * (1 - (2 : ℝ)⁻¹ ^ s) - (Sy.card : ℝ) / (2 : ℝ) ^ i * δ := by
      ring
    rw [hlhs]
    linarith
  have hsum_first_le_one :
      ∑ k : Fin K, pFail k * (μ.map (valid (Fin.castLE hKN k)) true).toReal ≤ 1 := by
    -- The events `E_k = {first valid in Fin K is k}` are pairwise disjoint!
    let E (k : Fin K) (seeds : Fin N → Seed) : Bool :=
      decide ((∀ j : Fin K, j < k →
          valid (Fin.castLE hKN j) (seeds (Fin.castLE hKN j)) = false) ∧
        valid (Fin.castLE hKN k) (seeds (Fin.castLE hKN k)) = true)
    have hterm : ∀ k : Fin K,
        pFail k * (μ.map (valid (Fin.castLE hKN k)) true).toReal = (P_all.map (E k) true).toReal :=
      fun k => (prob_firstHit_at hKN valid (fun k => valid (Fin.castLE hKN k)) k).symm
    simp_rw [hterm]
    have hdisj : ∀ seeds : Fin N → Seed,
        (∑ k : Fin K, (if E k seeds = true then (1 : ℝ) else 0)) ≤ 1 := by
      intro seeds
      have hcard : (Finset.univ.filter fun k : Fin K => E k seeds = true).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro k₁ hk₁ k₂ hk₂
        have h1 := of_decide_eq_true (Finset.mem_filter.mp hk₁).2
        have h2 := of_decide_eq_true (Finset.mem_filter.mp hk₂).2
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Bool.false_ne_true ((h2.1 k₁ hlt).symm.trans h1.2)
        · exact Bool.false_ne_true ((h1.1 k₂ hgt).symm.trans h2.2)
      simpa only [Finset.sum_boole] using (show ((Finset.univ.filter fun k : Fin K =>
        E k seeds = true).card : ℝ) ≤ 1 by exact_mod_cast hcard)
    have hrew : ∀ k : Fin K, (P_all.map (E k) true).toReal =
        ∑ seeds : Fin N →
          Seed, (P_all seeds).toReal * (if E k seeds = true then (1 : ℝ) else 0) := by
      intro k
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum fun seeds _ => by split_ifs <;> simp [P_all.apply_ne_top]]
      refine Finset.sum_congr rfl fun seeds _ => ?_
      cases E k seeds <;> simp
    simp_rw [hrew]
    rw [Finset.sum_comm]
    calc ∑ seeds : Fin N → Seed, ∑ k : Fin K,
          (P_all seeds).toReal * (if E k seeds = true then (1 : ℝ) else 0)
        = ∑ seeds : Fin N → Seed, (P_all seeds).toReal *
            ∑ k : Fin K, (if E k seeds = true then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
      _ ≤ ∑ seeds : Fin N → Seed, (P_all seeds).toReal * 1 := by
          gcongr with seeds _
          exact hdisj seeds
      _ = 1 := by
          simp_rw [mul_one]
          exact sum_pmf_toReal_eq_one (fun _ _ => Finset.mem_univ _)
  have hSyW_le : (Sy.card : ℝ) * W - 1 ≤ 2 * ((2 : ℝ)⁻¹ ^ s + δ) := by
    have hmul : (Sy.card : ℝ) * W * (1 - (2 : ℝ)⁻¹ ^ s - δ) ≤ 1 := by
      calc (Sy.card : ℝ) * W * (1 - (2 : ℝ)⁻¹ ^ s - δ)
          = ∑ k : Fin K, pFail k *
              ((Sy.card : ℝ) * ((2 : ℝ) ^ lvl (Fin.castLE hKN k))⁻¹ * (1 - (2 : ℝ)⁻¹ ^ s - δ)) := by
            dsimp only [W]; rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ ∑ k : Fin K, pFail k * (μ.map (valid (Fin.castLE hKN k)) true).toReal := by
            gcongr with k _
            exact hvalid_lower k
        _ ≤ 1 := hsum_first_le_one
    have hpos : (1 / 2 : ℝ) ≤ 1 - (2 : ℝ)⁻¹ ^ s - δ := by linarith
    have hW_nn : 0 ≤ (Sy.card : ℝ) * W :=
      mul_nonneg hcard_pos_r.le (Finset.sum_nonneg fun k _ =>
        mul_nonneg (hpFail_nn k) (by positivity))
    have hx_nn : 0 ≤ (2 : ℝ)⁻¹ ^ s + δ := by positivity
    have hprod : 0 ≤ ((2 : ℝ)⁻¹ ^ s + δ) * (1 - 2 * ((2 : ℝ)⁻¹ ^ s + δ)) :=
      mul_nonneg hx_nn (by linarith)
    nlinarith
  -- (B) Collision union bound `Pr[Col] ≤ (4 / 3) * R * (2^{-s})^2`.
  have hCol_le : (P_all.map Col true).toReal ≤ (4 / 3 : ℝ) * R * ((2 : ℝ)⁻¹ ^ s) ^ 2 := by
    have hunion : (P_all.map Col true).toReal ≤
        ∑ k : Fin K, (μ.map (col (Fin.castLE hKN k)) true).toReal := by
      -- Express each marginal `(μ.map (col k) true)` as `P_all.map (fun seeds => col k (seeds k))`.
      have hmarg : ∀ k : Fin K,
          (μ.map (col (Fin.castLE hKN k)) true).toReal =
            (P_all.map (fun seeds => col (Fin.castLE hKN k)
              (seeds (Fin.castLE hKN k))) true).toReal := by
        intro k
        let P1 (j : Fin N) (sd : Seed) : Prop :=
          if j = Fin.castLE hKN k then col (Fin.castLE hKN k) sd = true else True
        have h1 : (fun seeds : Fin N → Seed => col (Fin.castLE hKN k) (seeds (Fin.castLE hKN k))) =
            fun seeds => decide (∀ j : Fin N, P1 j (seeds j)) := by
          funext seeds
          rw [Bool.eq_iff_iff,
            show (decide (∀ j : Fin N, P1 j (seeds j)) = true) = (∀ j : Fin N, P1 j (seeds j)) from
              decide_eq_true_eq]
          constructor
          · intro hc j
            dsimp only [P1]
            by_cases h : j = Fin.castLE hKN k
            · rw [ite_eq_left h, h]; exact hc
            · rw [ite_eq_right h]; trivial
          · intro hall; simpa [P1] using hall (Fin.castLE hKN k)
        rw [h1, prob_uniformPi_all_eq_prod P1,
          Finset.prod_eq_single (Fin.castLE hKN k)]
        · have hf : (fun sd => decide (P1 (Fin.castLE hKN k) sd)) = col (Fin.castLE hKN k) := by
            funext sd; simp [P1]
          rw [hf]
        · intro j _ hj
          have hf : (fun sd => decide (P1 j sd)) = fun _ => true := by
            funext sd; simp [P1, hj]
          simp [hf]
        · intro habs; exact False.elim (habs (Finset.mem_univ _))
      simp_rw [hmarg]
      -- Now pointwise union bound on `P_all`.
      have hrew_P : ∀ (G : (Fin N → Seed) → Bool), (P_all.map G true).toReal =
          ∑ seeds : Fin N →
            Seed, (P_all seeds).toReal * (if G seeds = true then (1 : ℝ) else 0) := by
        intro G
        rw [PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum fun seeds _ => by split_ifs <;> simp [P_all.apply_ne_top]]
        refine Finset.sum_congr rfl fun seeds _ => ?_
        cases G seeds <;> simp
      rw [hrew_P Col]
      simp_rw [hrew_P]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun seeds _ => ?_
      rw [← Finset.mul_sum]
      gcongr
      by_cases hC : Col seeds = true
      · simp only [hC, ↓reduceIte]
        obtain ⟨k, hk⟩ := of_decide_eq_true hC
        have hle := Finset.single_le_sum
          (f := fun k' : Fin K => if col (Fin.castLE hKN k') (seeds (Fin.castLE hKN k')) = true
            then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ k)
        simpa [hk] using hle
      · simp only [hC]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    calc (P_all.map Col true).toReal
        ≤ ∑ k : Fin K, (μ.map (col (Fin.castLE hKN k)) true).toReal := hunion
      _ ≤ ∑ k : Fin K, ((Sy.card : ℝ) / (2 : ℝ) ^ lvl (Fin.castLE hKN k)) ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact (il_single_trial_bounds (B := B) (hlvl_le k) f evalA y).1
      _ ≤ (R : ℝ) * ∑ d ∈ Finset.range (m + s - iStar + 1),
            (((2 : ℝ)⁻¹ ^ s) ^ 2 * (1 / 4 : ℝ) ^ d) := by
          -- Group `Fin K` by `(d, r) ∈ range (m + s - iStar + 1) × range R` where `k = d * R + r`
          -- and `lvl k = m + s - d = iStar + (m + s - iStar - d)`.
          let D := m + s - iStar + 1
          have hD_pos : 0 < D := by dsimp only [D]; omega
          have hbij :
              (∑ k : Fin K, ((Sy.card : ℝ) / (2 : ℝ) ^ lvl (Fin.castLE hKN k)) ^ 2) =
              (R : ℝ) * ∑ d ∈ Finset.range D,
                ((Sy.card : ℝ) / (2 : ℝ) ^ (iStar + d)) ^ 2 := by
            have hK_eq : K = D * R := rfl
            let e : Fin D × Fin R ≃ Fin K :=
              { toFun := fun p => ⟨(D - 1 - p.1.val) * R + p.2.val, by
                  have hd : D - 1 - p.1.val < D := by omega
                  have h1 : (D - 1 - p.1.val) * R + p.2.val < (D - 1 - p.1.val + 1) * R := by
                    ring_nf; omega
                  exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right R hd)⟩
                invFun := fun k =>
                  (⟨D - 1 - k.val / R,
                      lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hD_pos Nat.one_pos)⟩,
                    ⟨k.val % R, Nat.mod_lt _ hR⟩)
                left_inv := fun ⟨⟨d, hd⟩, ⟨r, hr⟩⟩ => by
                  ext
                  · dsimp only
                    have hdiv : ((D - 1 - d) * R + r) / R = D - 1 - d := by
                      rw [mul_comm (D - 1 - d) R, Nat.mul_add_div hR, Nat.div_eq_of_lt hr, add_zero]
                    rw [hdiv]; omega
                  · dsimp only
                    rw [mul_comm (D - 1 - d) R, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
                right_inv := fun ⟨k, hk⟩ => by
                  ext; dsimp only
                  have hkD : k < R * D := by rw [mul_comm]; exact hk
                  have hdiv : k / R < D := Nat.div_lt_of_lt_mul hkD
                  have hsub : D - 1 - (D - 1 - k / R) = k / R :=
                    Nat.sub_sub_self (Nat.le_sub_one_of_lt hdiv)
                  rw [hsub, mul_comm, Nat.div_add_mod] }
            rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
            have hterm : ∀ (d : Fin D) (r : Fin R),
                ((Sy.card : ℝ) / (2 : ℝ) ^ lvl (Fin.castLE hKN (e (d, r)))) ^ 2 =
                ((Sy.card : ℝ) / (2 : ℝ) ^ (iStar + d.val)) ^ 2 := by
              intro d r
              have hdiv : ((D - 1 - d.val) * R + r.val) / R = D - 1 - d.val := by
                rw [mul_comm (D - 1 - d.val) R, Nat.mul_add_div hR, Nat.div_eq_of_lt r.isLt,
                  add_zero]
              have hl : lvl (Fin.castLE hKN (e (d, r))) = iStar + d.val := by
                dsimp only [lvl, e, Equiv.coe_fn_mk, Fin.val_castLE]
                rw [hdiv]; dsimp only [D] at d ⊢; omega
              rw [hl]
            simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum]
            rw [Fin.sum_univ_eq_sum_range (f :=
              fun d => ((Sy.card : ℝ) / (2 : ℝ) ^ (iStar + d)) ^ 2)]
          rw [hbij]
          gcongr with d _
          have hpow : (2 : ℝ) ^ (iStar + d) = (2 : ℝ) ^ iStar * (2 : ℝ) ^ d := pow_add _ _ _
          have hrat := hratio_le iStar le_rfl
          rw [hpow, ← div_div, div_pow]
          have h1 : ((Sy.card : ℝ) / (2 : ℝ) ^ iStar) ^ 2 ≤ ((2 : ℝ)⁻¹ ^ s) ^ 2 := by
            gcongr
          have h2 : ((2 : ℝ) ^ d) ^ 2 = (4 : ℝ) ^ d := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [h2, div_eq_mul_inv, ← inv_pow, ← one_div]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (R : ℝ) * ((2 : ℝ)⁻¹ ^ s) ^ 2 * ∑ d ∈ Finset.range (m + s - iStar +
        1), (1 / 4 : ℝ) ^ d := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (R : ℝ) * ((2 : ℝ)⁻¹ ^ s) ^ 2 * (4 / 3 : ℝ) := by
          gcongr; exact geometric_quarter_sum_le _
      _ = (4 / 3 : ℝ) * R * ((2 : ℝ)⁻¹ ^ s) ^ 2 := by ring
  -- (C) Miss bound `Pr[Miss] ≤ (1 - 2^{-(s+2)}) ^ R` from the `R` trials at level `iStar`.
  have hMiss_le : (P_all.map Miss true).toReal ≤ (1 - (2 : ℝ)⁻¹ ^ (s + 2)) ^ R := by
    let base := (m + s - iStar) * R
    let P_miss (j : Fin N) (sd : Seed) : Prop :=
      if base ≤ j.val ∧ j.val < base + R then valid j sd = false else True
    have himp : ∀ seeds : Fin N → Seed,
        Miss seeds = true → decide (∀ j : Fin N, P_miss j (seeds j)) = true := by
      intro seeds hM
      rw [decide_eq_true_eq]
      have hMall := of_decide_eq_true hM
      intro j
      dsimp only [P_miss]
      by_cases hrange : base ≤ j.val ∧ j.val < base + R
      · rw [ite_eq_left hrange]
        have hjK : j.val < K := by dsimp only [K, base] at hrange ⊢; ring_nf at hrange ⊢; omega
        exact hMall ⟨j.val, hjK⟩
      · rw [ite_eq_right hrange]; trivial
    have hle1 : (P_all.map Miss true).toReal ≤
        (P_all.map (fun seeds => decide (∀ j : Fin N, P_miss j (seeds j))) true).toReal := by
      apply ENNReal.toReal_mono ((P_all.map _).apply_ne_top _)
      rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
      refine Finset.sum_le_sum fun seeds _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact False.elim (h2 (himp seeds h1.symm).symm)
      · exact bot_le
      · exact le_rfl
    rw [prob_uniformPi_all_eq_prod P_miss] at hle1
    refine hle1.trans ?_
    let blockS : Finset (Fin N) := Finset.univ.filter fun j => base ≤ j.val ∧ j.val < base + R
    have hprod_eq :
        (∏ j : Fin N, (μ.map (fun sd => decide (P_miss j sd)) true).toReal) =
        ∏ j ∈ blockS, (μ.map (fun sd => !valid j sd) true).toReal := by
      rw [← Finset.prod_subset (Finset.subset_univ blockS)]
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hr := (Finset.mem_filter.mp hj).2
        have hf : (fun sd => decide (P_miss j sd)) = fun sd => !valid j sd := by
          funext sd
          rw [Bool.eq_iff_iff, decide_eq_true_eq]
          dsimp only [P_miss]
          rw [ite_eq_left hr]
          cases valid j sd <;> simp
        rw [hf]
      · intro j _ hj
        have hnr : ¬(base ≤ j.val ∧ j.val < base + R) := fun hr =>
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
        have hf : (fun sd => decide (P_miss j sd)) = fun _ => true := by
          funext sd
          rw [Bool.eq_iff_iff, decide_eq_true_eq]
          dsimp only [P_miss]
          rw [ite_eq_right hnr]
          simp
        rw [hf, show μ.map (fun _ => true) = PMF.pure true from PMF.map_const _ _,
          PMF.pure_apply_self, ENNReal.toReal_one]
    rw [hprod_eq]
    have hcard_block : blockS.card = R := by
      have hbij : blockS = (Finset.univ : Finset (Fin R)).image (fun r : Fin R =>
          (⟨base + r.val, by
            have h1 : base + r.val < K := by dsimp only [K, base]; ring_nf; omega
            exact lt_of_lt_of_le h1 hKN⟩ : Fin N)) := by
        ext j
        simp only [blockS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro ⟨h1, h2⟩
          exact ⟨⟨j.val - base, by omega⟩, Fin.ext (by dsimp only; omega)⟩
        · rintro ⟨r, rfl⟩
          dsimp only; omega
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro r₁ r₂ h; ext; have := congrArg Fin.val h; dsimp only at this; omega
    have hpt_le : ∀ j ∈ blockS,
        (μ.map (fun sd => !valid j sd) true).toReal ≤ 1 - (2 : ℝ)⁻¹ ^ (s + 2) := by
      intro j hj
      have hr := (Finset.mem_filter.mp hj).2
      have hjK : j.val < K := by dsimp only [K, base] at hr ⊢; ring_nf at hr ⊢; omega
      have hdiv : j.val / R = m + s - iStar := by
        have h1 : (m + s - iStar) * R ≤ j.val := hr.1
        have h2 : j.val < R * (m + s - iStar + 1) := by dsimp only [base] at hr; linarith
        have hd1 := (Nat.le_div_iff_mul_le hR).mpr h1
        have hd2 := Nat.div_lt_of_lt_mul h2
        omega
      have hlvl_j : lvl j = iStar := by dsimp only [lvl]; rw [hdiv]; omega
      have hval_ge : (2 : ℝ)⁻¹ ^ (s + 2) ≤ (μ.map (valid j) true).toReal := by
        have h1 := hvalid_lower ⟨j.val, hjK⟩
        have hcast : Fin.castLE hKN ⟨j.val, hjK⟩ = j := Fin.ext rfl
        rw [hcast, hlvl_j] at h1
        have hhalf : (1 / 2 : ℝ) ≤ 1 - (2 : ℝ)⁻¹ ^ s - δ := by linarith
        have h2 : (2 : ℝ)⁻¹ ^ (s + 2) ≤
            (Sy.card : ℝ) * ((2 : ℝ) ^ iStar)⁻¹ * (1 - (2 : ℝ)⁻¹ ^ s - δ) := by
          have hpow_eq : (2 : ℝ)⁻¹ ^ (s + 2) = (2 : ℝ)⁻¹ ^ (s + 1) * (1 / 2 : ℝ) := by
            rw [pow_succ]; ring
          rw [hpow_eq, ← div_eq_mul_inv]
          exact mul_le_mul hratio_iStar_ge hhalf (by norm_num) (by positivity)
        exact h2.trans h1
      have hcomp : (μ.map (fun sd => !valid j sd) true).toReal +
          (μ.map (valid j) true).toReal = 1 := by
        have hsum := congrArg ENNReal.toReal (PMF.tsum_coe (μ.map (valid j)))
        rw [tsum_fintype, Fintype.sum_bool,
          ENNReal.toReal_add ((μ.map (valid j)).apply_ne_top _) ((μ.map (valid j)).apply_ne_top _),
          ENNReal.toReal_one] at hsum
        have hnot : (μ.map (fun sd => !valid j sd) true) = (μ.map (valid j) false) := by
          simp only [PMF.map_apply]
          refine tsum_congr fun sd => ?_
          cases valid j sd <;> simp
        rw [hnot]; linarith
      linarith
    calc ∏ j ∈ blockS, (μ.map (fun sd => !valid j sd) true).toReal
        ≤ ∏ _j ∈ blockS, (1 - (2 : ℝ)⁻¹ ^ (s + 2)) := by
          gcongr with j hj
          exact hpt_le j hj
      _ = (1 - (2 : ℝ)⁻¹ ^ (s + 2)) ^ R := by rw [Finset.prod_const, hcard_block]
  -- (D) Combine `(A)`, `(B)`, `(C)` via `tvDist_eq_sum_pos_diff`!
  let T : Finset (List Bool) :=
    (Finset.univ : Finset (Fin N → Seed)).image (firstHitFin valid out []) ∪ Sy.image List.ofFn
  have hBsupp : ∀ z, Bdist z ≠ 0 → z ∈ T := by
    intro z hz
    obtain ⟨seeds, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  rw [tvDist_eq_sum_pos_diff hBsupp]
  -- Pointwise bound on `max ((Bdist z).toReal - (unifSy z).toReal) 0` for `z ∈ T`!
  let badEvent (z : List Bool) (seeds : Fin N → Seed) : Bool :=
    (firstHitFin valid out [] seeds == z) && (Col seeds || Miss seeds)
  have hpt_z : ∀ z ∈ T,
      max ((Bdist z).toReal - (unifSy z).toReal) 0 ≤
        (if z ∈ Sy.image List.ofFn then max (W - (Sy.card : ℝ)⁻¹) 0 else 0) +
        (P_all.map (badEvent z) true).toReal := by
    intro z _
    have hsplit_B : (Bdist z).toReal =
        (P_all.map (fun seeds =>
          (firstHitFin valid out [] seeds == z) && !(Col seeds || Miss seeds)) true).toReal +
        (P_all.map (badEvent z) true).toReal := by
      have hpt_s : ∀ seeds : Fin N → Seed,
          (if z = firstHitFin valid out [] seeds then P_all seeds else 0) =
          (if true = ((firstHitFin valid out [] seeds == z) && !(Col seeds || Miss seeds))
            then P_all seeds else 0) +
          (if true = badEvent z seeds then P_all seeds else 0) := by
        intro seeds
        dsimp only [badEvent]
        by_cases heq : firstHitFin valid out [] seeds = z
        · by_cases hC : Col seeds = true <;> by_cases hM : Miss seeds = true <;> simp [heq, hC, hM]
        · simp [heq, Ne.symm heq]
      have henn : Bdist z =
          (P_all.map (fun seeds =>
            (firstHitFin valid out [] seeds == z) && !(Col seeds || Miss seeds)) true) +
          (P_all.map (badEvent z) true) := by
        simp only [Bdist, PMF.map_apply, tsum_fintype, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun seeds _ => by convert hpt_s seeds
      rw [henn, ENNReal.toReal_add ((P_all.map _).apply_ne_top _) ((P_all.map _).apply_ne_top _)]
    rw [hsplit_B]
    by_cases hz : z ∈ Sy.image List.ofFn
    · simp only [hz, ↓reduceIte]
      obtain ⟨x, hxSy, rfl⟩ := Finset.mem_image.mp hz
      have hunif_val : (unifSy (List.ofFn x)).toReal = (Sy.card : ℝ)⁻¹ := by
        dsimp only [unifSy]
        rw [PMF.map_apply, tsum_eq_single x]
        · simp [PMF.uniformOfFinset_apply, hxSy]
        · intro x' hx'
          have hne : List.ofFn x ≠ List.ofFn x' := fun h => hx' (List.ofFn_injective h).symm
          simp [hne]
      rw [hunif_val]
      -- Bound the clean hit probability by `W`!
      have hclean_le :
          (P_all.map (fun seeds =>
            (firstHitFin valid out [] seeds == List.ofFn x) &&
              !(Col seeds || Miss seeds)) true).toReal ≤ W := by
        let Gx (k : Fin K) (sd : Seed) : Bool :=
          valid (Fin.castLE hKN k) sd && !col (Fin.castLE hKN k) sd &&
            (out (Fin.castLE hKN k) sd == List.ofFn x)
        let Fx (k : Fin K) (seeds : Fin N → Seed) : Bool :=
          decide ((∀ j : Fin K, j < k →
              valid (Fin.castLE hKN j) (seeds (Fin.castLE hKN j)) = false) ∧
            Gx k (seeds (Fin.castLE hKN k)) = true)
        have hrew : ∀ (G : (Fin N → Seed) → Bool), (P_all.map G true).toReal =
            ∑ seeds : Fin N → Seed,
              (P_all seeds).toReal * (if G seeds = true then (1 : ℝ) else 0) := by
          intro G
          rw [PMF.map_apply, tsum_fintype,
            ENNReal.toReal_sum fun seeds _ => by split_ifs <;> simp [P_all.apply_ne_top]]
          refine Finset.sum_congr rfl fun seeds _ => ?_
          cases G seeds <;> simp
        have hle_sum :
            (P_all.map (fun seeds =>
              (firstHitFin valid out [] seeds == List.ofFn x) &&
                !(Col seeds || Miss seeds)) true).toReal ≤
            ∑ k : Fin K, (P_all.map (Fx k) true).toReal := by
          rw [hrew]
          simp_rw [hrew]
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun seeds _ => ?_
          rw [← Finset.mul_sum]
          gcongr
          by_cases hclean : ((firstHitFin valid out [] seeds == List.ofFn x) &&
                !(Col seeds || Miss seeds)) = true
          · simp only [hclean, ↓reduceIte]
            rw [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.or_eq_false_iff] at hclean
            obtain ⟨hout_eq, hnoCol, hnoMiss⟩ := hclean
            have hany : ∃ k : Fin K,
                valid (Fin.castLE hKN k) (seeds (Fin.castLE hKN k)) = true := by
              by_contra hnone; push Not at hnone
              have hMt : Miss seeds = true := decide_eq_true fun k =>
                Bool.eq_false_iff.mpr (hnone k)
              exact Bool.false_ne_true (hnoMiss.symm.trans hMt)
            obtain ⟨k, hbef, hvalk, hfh⟩ := firstHitFin_exists_first_of_any hKN hany
            have hcolf : col (Fin.castLE hKN k) (seeds (Fin.castLE hKN k)) = false := by
              by_contra hct
              have hCt : Col seeds = true := decide_eq_true ⟨k, Bool.eq_true_of_not_eq_false hct⟩
              exact Bool.false_ne_true (hnoCol.symm.trans hCt)
            have hFxk : Fx k seeds = true := by
              apply decide_eq_true
              refine ⟨hbef, ?_⟩
              simp only [Gx, hvalk, hcolf, Bool.not_false, Bool.and_true, Bool.true_and, beq_iff_eq]
              exact hfh.symm.trans hout_eq
            have hle := Finset.single_le_sum
              (f := fun k' : Fin K => if Fx k' seeds = true then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ k)
            simpa [hFxk] using hle
          · simp only [hclean]
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        calc (P_all.map (fun seeds =>
              (firstHitFin valid out [] seeds == List.ofFn x) &&
                !(Col seeds || Miss seeds)) true).toReal
            ≤ ∑ k : Fin K, (P_all.map (Fx k) true).toReal := hle_sum
          _ = ∑ k : Fin K, pFail k * (μ.map (Gx k) true).toReal := by
              refine Finset.sum_congr rfl fun k _ => prob_firstHit_at hKN valid Gx k
          _ ≤ ∑ k : Fin K, pFail k * ((2 : ℝ) ^ lvl (Fin.castLE hKN k))⁻¹ := by
              gcongr with k _
              exact (il_single_trial_bounds (B := B) (hlvl_le k) f evalA y).2.1 x hxSy
          _ = W := rfl
      have hbad_nn : 0 ≤ (P_all.map (badEvent (List.ofFn x)) true).toReal := ENNReal.toReal_nonneg
      have hmax_le : max ((P_all.map (fun seeds =>
          (firstHitFin valid out [] seeds == List.ofFn x) &&
            !(Col seeds || Miss seeds)) true).toReal +
          (P_all.map (badEvent (List.ofFn x)) true).toReal - (Sy.card : ℝ)⁻¹) 0 ≤
          max (W - (Sy.card : ℝ)⁻¹) 0 + (P_all.map (badEvent (List.ofFn x)) true).toReal := by
        apply max_le
        · have := le_max_left (W - (Sy.card : ℝ)⁻¹) 0; linarith
        · have := le_max_right (W - (Sy.card : ℝ)⁻¹) 0; linarith
      exact hmax_le
    · -- `z ∉ Sy.image List.ofFn`: clean hit is impossible!
      simp only [hz, ↓reduceIte, zero_add]
      have hclean_zero :
          (P_all.map (fun seeds =>
            (firstHitFin valid out [] seeds == z) && !(Col seeds || Miss seeds)) true).toReal =
              0 := by
        have hzero : (P_all.map (fun seeds =>
            (firstHitFin valid out [] seeds == z) && !(Col seeds || Miss seeds)) true) = 0 := by
          rw [PMF.map_apply, tsum_fintype]
          refine Finset.sum_eq_zero fun seeds _ => ?_
          split_ifs with heq
          · exfalso
            symm at heq
            rw [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.or_eq_false_iff] at heq
            obtain ⟨hout_eq, _, hnoMiss⟩ := heq
            have hany : ∃ k : Fin K,
                valid (Fin.castLE hKN k) (seeds (Fin.castLE hKN k)) = true := by
              by_contra hnone; push Not at hnone
              exact Bool.false_ne_true (hnoMiss.symm.trans
                (decide_eq_true fun k => Bool.eq_false_iff.mpr (hnone k)))
            obtain ⟨k, _, hvalk, hfh⟩ := firstHitFin_exists_first_of_any hKN hany
            simp only [valid, ilTrialValid_eq, Bool.and_eq_true, beq_iff_eq] at hvalk
            have hz_len : z.length = m := by rw [← hout_eq, hfh]; exact hvalk.1.1
            have hfz : f z = y := by rw [← hout_eq, hfh]; exact hvalk.1.2
            have hmem : z ∈ Sy.image List.ofFn := Finset.mem_image.mpr
              ⟨BitString.ofList m z,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [BitString.ofFn_ofList hz_len]⟩,
                BitString.ofFn_ofList hz_len⟩
            exact hz hmem
          · rfl
        rw [hzero, ENNReal.toReal_zero]
      rw [hclean_zero, zero_add]
      exact max_le (sub_le_self _ ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hsum_bad : ∑ z ∈ T, (P_all.map (badEvent z) true).toReal ≤
      (P_all.map Col true).toReal + (P_all.map Miss true).toReal := by
    have hrew : ∀ (G : (Fin N → Seed) → Bool), (P_all.map G true).toReal =
        ∑ seeds : Fin N → Seed,
          (P_all seeds).toReal * (if G seeds = true then (1 : ℝ) else 0) := by
      intro G
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum fun seeds _ => by split_ifs <;> simp [P_all.apply_ne_top]]
      refine Finset.sum_congr rfl fun seeds _ => ?_
      cases G seeds <;> simp
    simp_rw [hrew]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun seeds _ => ?_
    rw [← Finset.mul_sum, ← mul_add]
    gcongr
    rw [Finset.sum_eq_single (firstHitFin valid out [] seeds)]
    · dsimp only [badEvent]
      simp only [beq_self_eq_true, Bool.true_and]
      cases Col seeds <;> cases Miss seeds <;> norm_num
    · intro z _ hz; simp [badEvent, Ne.symm hz]
    · intro habs
      exact False.elim (habs (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have hsum_main : ∑ z ∈ T, (if z ∈ Sy.image List.ofFn then max (W - (Sy.card : ℝ)⁻¹) 0 else 0) ≤
      2 * ((2 : ℝ)⁻¹ ^ s + δ) := by
    rw [← Finset.sum_filter]
    have hfilt : T.filter (· ∈ Sy.image List.ofFn) = Sy.image List.ofFn := by
      ext z
      simp only [Finset.mem_filter, T, Finset.mem_union]
      exact ⟨fun h => h.2, fun h => ⟨Or.inr h, h⟩⟩
    rw [hfilt, Finset.sum_const, Finset.card_image_of_injective _ List.ofFn_injective, nsmul_eq_mul]
    have hmul_max : (Sy.card : ℝ) * max (W - (Sy.card : ℝ)⁻¹) 0 =
      max ((Sy.card : ℝ) * W - 1) 0 := by
      rw [mul_max_of_nonneg _ _ hcard_pos_r.le, mul_sub, mul_inv_cancel₀ hcard_pos_r.ne', mul_zero]
    rw [hmul_max]
    exact max_le hSyW_le (by positivity)
  calc ∑ z ∈ T, max ((Bdist z).toReal - (unifSy z).toReal) 0
      ≤ ∑ z ∈ T, ((if z ∈ Sy.image List.ofFn then max (W - (Sy.card : ℝ)⁻¹) 0 else 0) +
          (P_all.map (badEvent z) true).toReal) := Finset.sum_le_sum hpt_z
    _ = (∑ z ∈ T, if z ∈ Sy.image List.ofFn then max (W - (Sy.card : ℝ)⁻¹) 0 else 0) +
          ∑ z ∈ T, (P_all.map (badEvent z) true).toReal := Finset.sum_add_distrib
    _ ≤ 2 * ((2 : ℝ)⁻¹ ^ s + δ) + ((4 / 3 : ℝ) * R * ((2 : ℝ)⁻¹ ^ s) ^ 2 +
          (1 - (2 : ℝ)⁻¹ ^ (s + 2)) ^ R) :=
            add_le_add hsum_main (hsum_bad.trans (add_le_add hCol_le hMiss_le))
    _ = _ := by ring

/-! ### Full finite Impagliazzo–Luby theorem and constant parameter selection -/

/-- Full finite Impagliazzo–Luby distributional TV bound: if `evalA` inverts `ilEval m s f` on
uniform `(m + (m + s).size + (m + s) * m)`-bit inputs with failure probability `ε_tot` satisfying
the four parameter inequalities, then `ilDistInverter` distributionally inverts `f` within TV
distance `9 * γ / 16`. -/
theorem tvDist_ilDistInverter_le {m s R B : ℕ} (hR : 0 < R)
    (f : List Bool → List Bool) (evalA : List Bool → List Bool → List Bool)
    {γ δ : ℝ} (hδ : 0 < δ) (hsd : (2 : ℝ)⁻¹ ^ s + δ ≤ 1 / 2)
    (h1 : (2 : ℝ) ^ (m + s).size *
      (((BitString.uniformList (m + (m + s).size + (m + s) * m)).bind fun X =>
        (BitString.uniformList B).map fun coins =>
          decide (¬((evalA (ilEval m s f X) coins).length = m + (m + s).size + (m + s) * m ∧
            ilEval m s f (evalA (ilEval m s f X) coins) = ilEval m s f X))) true).toReal / δ ≤
      γ / 8)
    (h2 : (4 / 3 : ℝ) * R * ((2 : ℝ)⁻¹ ^ s) ^ 2 ≤ γ / 8)
    (h3 : (1 - (2 : ℝ)⁻¹ ^ (s + 2)) ^ R ≤ γ / 8)
    (h4 : 2 * ((2 : ℝ)⁻¹ ^ s + δ) ≤ 3 * γ / 16) :
    let N := (m + s + 1) * R
    let trialLen := (m + s) * m + (m + s) + B
    tvDist
      ((BitString.uniformList m).map fun x => (f x, x))
      ((BitString.uniformList m).bind fun x =>
        (BitString.uniformList (N * trialLen)).map fun allSeeds =>
          (f x, ilDistInverter m s R B f evalA (f x) allSeeds)) ≤
      9 * γ / 16 := by
  classical
  intro N trialLen
  let fDist : PMF (List Bool) := (BitString.uniformList m).map f
  let Yset : Finset (List Bool) :=
    (Finset.univ : Finset (BitString m)).image fun x => f (List.ofFn x)
  have hfDist_supp : ∀ y, fDist y ≠ 0 → y ∈ Yset := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    have hlen := BitString.length_of_mem_support_uniformList hx
    exact Finset.mem_image.mpr ⟨BitString.ofList m x, Finset.mem_univ _,
      congrArg f (BitString.ofFn_ofList hlen)⟩
  have hSy_ne : ∀ y ∈ Yset,
      (Finset.univ.filter fun x : BitString m => f (List.ofFn x) = y).Nonempty := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let condUnif (y : List Bool) : PMF (List Bool) :=
    if hy : y ∈ Yset then
      (PMF.uniformOfFinset (Finset.univ.filter fun x : BitString m => f (List.ofFn x) = y)
        (hSy_ne y hy)).map List.ofFn
    else PMF.pure []
  let invDist (y : List Bool) : PMF (List Bool) :=
    (BitString.uniformList (N * trialLen)).map (ilDistInverter m s R B f evalA y)
  -- Express both joint distributions as `fDist.bind fun y => (q y).map (y, ·)`!
  have hlhs_eq : ((BitString.uniformList m).map fun x => (f x, x)) =
      fDist.bind fun y => (condUnif y).map (y, ·) := by
    ext ⟨y, x⟩
    by_cases hy : y ∈ Yset
    · have hfDist_val : fDist y =
          ((Finset.univ.filter fun x' : BitString m => f (List.ofFn x') = y).card : ENNReal) /
            2 ^ m := by
        simpa [fDist] using BitString.uniformList_map_apply f m y
      have hcard_pos : (Finset.univ.filter fun x' : BitString m => f (List.ofFn x') = y).card ≠ 0 :=
        (Finset.card_pos.mpr (hSy_ne y hy)).ne'
      rw [PMF.bind_apply, tsum_eq_single y]
      · have h2 : ((condUnif y).map (y, ·)) (y, x) = condUnif y x := by
          rw [PMF.map_apply, tsum_eq_single x]
          · simp
          · intro x' hx'; simp [hx'.symm]
        rw [h2, hfDist_val]
        simp only [condUnif, hy, ↓reduceDIte, PMF.map_apply]
        by_cases hx : x.length = m ∧ f x = y
        · have hx_eq : List.ofFn (BitString.ofList m x) = x := BitString.ofFn_ofList hx.1
          have hx_mem : BitString.ofList m x ∈
              Finset.univ.filter fun x' : BitString m => f (List.ofFn x') = y :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hx_eq]; exact hx.2⟩
          rw [tsum_eq_single (BitString.ofList m x)]
          · simp only [hx_eq, ↓reduceIte, PMF.uniformOfFinset_apply, hx_mem, div_eq_mul_inv]
            rw [mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hcard_pos)
              (by simp), one_mul]
            rw [tsum_eq_single x]
            · rw [ite_eq_left (by simp [hx.2]), uniformList_eq_map_ofFn m, PMF.map_apply,
                tsum_eq_single (BitString.ofList m x)]
              · simp [hx_eq, PMF.uniformOfFintype_apply, BitString]
              · intro x' hx'
                have hne : x ≠ List.ofFn x' := fun h =>
                  hx' (List.ofFn_injective (h.symm.trans hx_eq.symm))
                simp [hne]
            · intro a ha
              have hne : (y, x) ≠ (f a, a) := fun h => ha (Prod.mk.inj h).2.symm
              simp [hne]
          · intro x' hx'
            have hne : x ≠ List.ofFn x' := fun h =>
              hx' (List.ofFn_injective (h.symm.trans hx_eq.symm))
            simp [hne]
        · trans (0 : ENNReal)
          · rw [tsum_eq_zero_iff]
            intro x'
            split_ifs with heq
            · have hx' : x' = x := (Prod.mk.inj heq).2.symm
              have hfx' : f x = y := by rw [← hx']; exact (Prod.mk.inj heq).1.symm
              have hlen : x'.length ≠ m := fun hl => hx ⟨hx' ▸ hl, hfx'⟩
              exact by_contra fun h0 => hlen (BitString.length_of_mem_support_uniformList h0)
            · rfl
          · symm
            rw [mul_eq_zero]
            right
            rw [tsum_eq_zero_iff]
            intro a
            split_ifs with heq
            · have hnot : a ∉ Finset.univ.filter fun x' : BitString m => f (List.ofFn x') = y := by
                intro hmem
                have hfa := (Finset.mem_filter.mp hmem).2
                exact hx ⟨heq ▸ List.length_ofFn, heq ▸ hfa⟩
              simp [PMF.uniformOfFinset_apply, hnot]
            · rfl
      · intro y' hy'
        have h0 : ((condUnif y').map (y', ·)) (y, x) = 0 := by rw [PMF.map_apply]; simp [hy'.symm]
        simp [h0]
    · have hf0 : fDist y = 0 := by_contra fun h => hy (hfDist_supp y h)
      have hlhs0 : ((BitString.uniformList m).map fun x => (f x, x)) (y, x) = 0 := by
        have hle : ((BitString.uniformList m).map fun x => (f x, x)) (y, x) ≤ fDist y := by
          dsimp only [fDist]
          have hcomp : ((BitString.uniformList m).map f) =
              (((BitString.uniformList m).map fun x => (f x, x)).map Prod.fst) := by
            rw [PMF.map_comp]; rfl
          rw [hcomp, PMF.map_apply]
          exact le_trans (by simp) (le_tsum _ (y, x))
        exact le_antisymm (hle.trans_eq hf0) bot_le
      rw [hlhs0, PMF.bind_apply, tsum_eq_single y]
      · simp [hf0]
      · intro y' hy'
        have h0 : ((condUnif y').map (y', ·)) (y, x) = 0 := by rw [PMF.map_apply]; simp [hy'.symm]
        simp [h0]
  have hrhs_eq :
      ((BitString.uniformList m).bind fun x =>
        (BitString.uniformList (N * trialLen)).map fun allSeeds =>
          (f x, ilDistInverter m s R B f evalA (f x) allSeeds)) =
      fDist.bind fun y => (invDist y).map (y, ·) := by
    simp only [fDist, invDist, PMF.bind_map, PMF.map_comp, Function.comp_def]
  rw [hlhs_eq, hrhs_eq, tvDist_comm]
  let Tfin : List Bool → Finset (List Bool) := fun y =>
    (Finset.univ : Finset (BitString (N * trialLen))).image
      (fun r => ilDistInverter m s R B f evalA y (List.ofFn r)) ∪
    (Finset.univ : Finset (BitString m)).image List.ofFn
  have hq1 : ∀ y ∈ Yset, ∀ z, invDist y z ≠ 0 → z ∈ Tfin y := by
    intro y _ z hz
    dsimp only [invDist] at hz
    rw [uniformList_eq_map_ofFn, PMF.map_comp] at hz
    obtain ⟨r, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hq2 : ∀ y ∈ Yset, ∀ z, condUnif y z ≠ 0 → z ∈ Tfin y := by
    intro y hy z hz
    simp only [condUnif, hy, ↓reduceDIte] at hz
    obtain ⟨r, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  rw [tvDist_bind_pair_eq_sum hfDist_supp hq1 hq2]
  -- Define `errY y` = sum over `i ∈ range (m + s + 1)` of average error on fiber `Sy`.
  let errAt (y : List Bool) (i : ℕ) (x : BitString m) : ℝ :=
    (((PMF.uniformOfFintype (BitString ((m + s) * m) × BitString B)).map fun hc =>
      let h := List.ofFn hc.1
      let coins := List.ofFn hc.2
      let u := highBits (m + s).size i
      let z := BitString.LinearHash.wordHash i h (List.ofFn x)
      let Y := encPair encBits (encPair encBits (encPair encBits encBits)) (y, (u, (h, z)))
      let x' := (evalA Y coins).take m
      decide (¬(x'.length = m ∧ f x' = y ∧
        BitString.LinearHash.wordHash i h x' = z))) true).toReal
  let errY (y : List Bool) : ℝ :=
    let Sy : Finset (BitString m) := Finset.univ.filter fun x => f (List.ofFn x) = y
    ∑ i ∈ Finset.range (m + s + 1), (Sy.card : ℝ)⁻¹ * ∑ x ∈ Sy, errAt y i x
  -- Step 1: Markov sum bound `∑ y ∈ Yset, (fDist y).toReal * errY y ≤ 2^b * ε_tot`.
  have herrY_expect :
      ∑ y ∈ Yset, (fDist y).toReal * errY y ≤
        (2 : ℝ) ^ (m + s).size *
          (((BitString.uniformList (m + (m + s).size + (m + s) * m)).bind fun X =>
            (BitString.uniformList B).map fun coins =>
              decide (¬((evalA (ilEval m s f X) coins).length = m + (m + s).size + (m + s) * m ∧
                ilEval m s f (evalA (ilEval m s f X) coins) = ilEval m s f X))) true).toReal := by
    let b := (m + s).size
    let hLen := (m + s) * m
    let gLen := m + b + hLen
    -- Rewrite LHS as `(1 / 2^m) * ∑_{i ≤ m + s} ∑_{x : BitString m} errAt (f x) i x`!
    have hlhs_rew : ∑ y ∈ Yset, (fDist y).toReal * errY y =
        ((2 : ℝ) ^ m)⁻¹ * ∑ i ∈ Finset.range (m + s + 1),
          ∑ x : BitString m, errAt (f (List.ofFn x)) i x := by
      have hterm : ∀ y ∈ Yset, (fDist y).toReal * errY y =
          ((2 : ℝ) ^ m)⁻¹ * ∑ i ∈ Finset.range (m + s + 1),
            ∑ x ∈ Finset.univ.filter (fun x : BitString m => f (List.ofFn x) = y),
              errAt (f (List.ofFn x)) i x := by
        intro y hy
        set Sy := Finset.univ.filter fun x : BitString m => f (List.ofFn x) = y
        have hcard_pos : (0 : ℝ) < (Sy.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr (hSy_ne y hy)
        have hf_val : (fDist y).toReal = (Sy.card : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
          have h1 := BitString.uniformList_map_apply f m y
          dsimp only [fDist]
          rw [h1, div_eq_mul_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
            ENNReal.toReal_pow, ENNReal.toReal_ofNat]
        rw [hf_val]
        change ((Sy.card : ℝ) * ((2 : ℝ) ^ m)⁻¹) *
            (∑ i ∈ Finset.range (m + s + 1), (Sy.card : ℝ)⁻¹ * ∑ x ∈ Sy, errAt y i x) =
          ((2 : ℝ) ^ m)⁻¹ * ∑ i ∈ Finset.range (m + s + 1),
            ∑ x ∈ Sy, errAt (f (List.ofFn x)) i x
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hcongr : ∑ x ∈ Sy, errAt y i x = ∑ x ∈ Sy, errAt (f (List.ofFn x)) i x :=
          Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
        rw [hcongr]
        field_simp [hcard_pos.ne']
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_fiberwise_of_maps_to
        (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x)) _
    rw [hlhs_rew]
    -- Rewrite the RHS `ε_tot` as an average over `((x, u), (h, coins))`!
    let Qall := (BitString m × BitString b) × (BitString hLen × BitString B)
    let mkX : BitString m × BitString b × BitString hLen → List Bool :=
      fun p => List.ofFn p.1 ++ List.ofFn p.2.1 ++ List.ofFn p.2.2
    have hRHS_eq :
        (((BitString.uniformList gLen).bind fun X =>
          (BitString.uniformList B).map fun coins =>
            decide (¬((evalA (ilEval m s f X) coins).length = gLen ∧
              ilEval m s f (evalA (ilEval m s f X) coins) = ilEval m s f X))) true).toReal =
        ((Fintype.card (BitString m) : ℝ)⁻¹ * (Fintype.card (BitString b) : ℝ)⁻¹ *
          (Fintype.card (BitString hLen × BitString B) : ℝ)⁻¹) *
        ∑ u : BitString b, ∑ x : BitString m, ∑ hc : BitString hLen × BitString B,
          (if ¬((evalA (ilEval m s f (List.ofFn x ++ List.ofFn u ++ List.ofFn hc.1))
                (List.ofFn hc.2)).length = gLen ∧
              ilEval m s f (evalA (ilEval m s f (List.ofFn x ++ List.ofFn u ++ List.ofFn hc.1))
                (List.ofFn hc.2)) =
              ilEval m s f (List.ofFn x ++ List.ofFn u ++ List.ofFn hc.1))
            then (1 : ℝ) else 0) := by
      -- Identify `uniformList gLen` × `uniformList B` with `PMF.uniformOfFintype (BitString b ×
      -- BitString m × (BitString hLen × BitString B))`.
      let μQ := PMF.uniformOfFintype (BitString b × (BitString m × (BitString hLen × BitString B)))
      have hbind_eq :
          ((BitString.uniformList gLen).bind fun X =>
            (BitString.uniformList B).map fun coins =>
              decide (¬((evalA (ilEval m s f X) coins).length = gLen ∧
                ilEval m s f (evalA (ilEval m s f X) coins) = ilEval m s f X))) =
          μQ.map fun q =>
            let X := List.ofFn q.2.1 ++ List.ofFn q.1 ++ List.ofFn q.2.2.1
            let coins := List.ofFn q.2.2.2
            decide (¬((evalA (ilEval m s f X) coins).length = gLen ∧
              ilEval m s f (evalA (ilEval m s f X) coins) = ilEval m s f X)) := by
        have hg_dist : BitString.uniformList gLen =
            (PMF.uniformOfFintype (BitString b)).bind fun u =>
              (PMF.uniformOfFintype (BitString m)).bind fun x =>
                (PMF.uniformOfFintype (BitString hLen)).map fun h =>
                  List.ofFn x ++ List.ofFn u ++ List.ofFn h := by
          dsimp only [gLen]
          rw [BitString.uniformList_add, BitString.uniformList_add,
            uniformList_eq_map_ofFn m, uniformList_eq_map_ofFn b, uniformList_eq_map_ofFn hLen]
          simp only [PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
          rw [PMF.bind_comm]
        rw [hg_dist, uniformList_eq_map_ofFn B]
        -- Expand `μQ` via nested binds (`PMF.uniformOfFintype` on products).
        have hμQ_bind : ∀ (F : BitString b × (BitString m × (BitString hLen × BitString B)) → Bool),
            μQ.map F =
              (PMF.uniformOfFintype (BitString b)).bind fun u =>
                (PMF.uniformOfFintype (BitString m)).bind fun x =>
                  (PMF.uniformOfFintype (BitString hLen)).bind fun h =>
                    (PMF.uniformOfFintype (BitString B)).map fun c => F (u, (x, (h, c))) := by
          intro F
          ext r
          simp only [μQ, PMF.map_apply, PMF.bind_apply, PMF.uniformOfFintype_apply,
            tsum_fintype, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
            Finset.mul_sum, mul_ite, mul_zero]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ =>
            Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun c _ => ?_
          split_ifs
          · rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)),
              ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)),
              ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
          · rfl
        rw [hμQ_bind]
        simp only [PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
      rw [hbind_eq, PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum fun q _ => by split_ifs <;> simp [μQ.apply_ne_top]]
      conv_lhs =>
        rw [Fintype.sum_prod_type]
        arg 2; ext u; rw [Fintype.sum_prod_type]
      have hcard_μQ :
          (Fintype.card (BitString b × (BitString m × (BitString hLen × BitString B))) : ℝ)⁻¹ =
          (Fintype.card (BitString m) : ℝ)⁻¹ * (Fintype.card (BitString b) : ℝ)⁻¹ *
            (Fintype.card (BitString hLen × BitString B) : ℝ)⁻¹ := by
        simp only [Fintype.card_prod, Nat.cast_mul, mul_inv_rev]; ring
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun hc _ => ?_
      dsimp only
      split_ifs with h1 h2 h3
      · exfalso; exact (of_decide_eq_true h1.symm) h2
      · simp only [μQ, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          hcard_μQ, mul_one]
      · simp only [ENNReal.toReal_zero, mul_zero]
      · exfalso; exact h1 (by rw [eq_comm, decide_eq_true_eq]; exact h3)
    rw [hRHS_eq]
    have hcard_m : (Fintype.card (BitString m) : ℝ) = (2 : ℝ) ^ m := by simp [BitString]
    have hcard_b : (Fintype.card (BitString b) : ℝ) = (2 : ℝ) ^ b := by simp [BitString]
    rw [hcard_m, hcard_b]
    have hcancel : (2 : ℝ) ^ b * (((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ b)⁻¹ *
        (Fintype.card (BitString hLen × BitString B) : ℝ)⁻¹) =
        ((2 : ℝ) ^ m)⁻¹ * (Fintype.card (BitString hLen × BitString B) : ℝ)⁻¹ := by
      field_simp
    rw [← mul_assoc, hcancel, mul_assoc]
    gcongr
    -- Embed `i ∈ Finset.range (m + s + 1)` into `u : BitString b` via `u_i = BitString.ofList b
    -- (highBits b i)`!
    let uOf (i : ℕ) : BitString b := BitString.ofList b (highBits b i)
    have huOf_inj : Set.InjOn uOf (Finset.range (m + s + 1) : Set ℕ) := by
      intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁ < 2 ^ b := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁))
        (Nat.size_le.mp le_rfl)
      have h2 : i₂ < 2 ^ b := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₂))
        (Nat.size_le.mp le_rfl)
      have hlist : highBits b i₁ = highBits b i₂ := by
        have := congrArg List.ofFn heq
        simpa [uOf, BitString.ofFn_ofList (length_highBits b _)] using this
      rw [← binaryValue_highBits h1, ← binaryValue_highBits h2, hlist]
    have hsum_i_le :
        (∑ i ∈ Finset.range (m + s + 1), ∑ x : BitString m, errAt (f (List.ofFn x)) i x) ≤
        (Fintype.card (BitString hLen × BitString B) : ℝ)⁻¹ *
          ∑ i ∈ Finset.range (m + s + 1), ∑ x : BitString m,
            ∑ hc : BitString hLen × BitString B,
                (if ¬((evalA (ilEval m s f (List.ofFn x ++ List.ofFn (uOf i) ++ List.ofFn hc.1))
                      (List.ofFn hc.2)).length = gLen ∧
                    ilEval m s f
                      (evalA (ilEval m s f (List.ofFn x ++ List.ofFn (uOf i) ++ List.ofFn hc.1))
                        (List.ofFn hc.2)) =
                    ilEval m s f (List.ofFn x ++ List.ofFn (uOf i) ++ List.ofFn hc.1))
                  then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have hi_le : i ≤ m + s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hi_lt : i < 2 ^ b := lt_of_le_of_lt hi_le (Nat.size_le.mp le_rfl)
      have hu_eq : List.ofFn (uOf i) = highBits b i :=
        BitString.ofFn_ofList (length_highBits b i)
      dsimp only [errAt]
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum fun hc _ => by split_ifs <;> simp, Finset.mul_sum]
      refine Finset.sum_le_sum fun hc _ => ?_
      -- Compute `ilEval m s f (List.ofFn x ++ List.ofFn (uOf i) ++ List.ofFn hc.1)`!
      let X := List.ofFn x ++ List.ofFn (uOf i) ++ List.ofFn hc.1
      have hil_X : ilEval m s f X =
          encPair encBits (encPair encBits (encPair encBits encBits))
            (f (List.ofFn x), (highBits b i, (List.ofFn hc.1,
              BitString.LinearHash.wordHash i (List.ofFn hc.1) (List.ofFn x)))) := by
        rw [ilEval_eq]
        have hx_take : X.take m = List.ofFn x := by
          dsimp only [X]; rw [List.append_assoc, List.take_left' List.length_ofFn]
        have hu_take : (X.drop m).take b = highBits b i := by
          dsimp only [X]
          rw [List.append_assoc, List.drop_left' List.length_ofFn, List.take_left' List.length_ofFn,
            hu_eq]
        have hh_drop : X.drop (m + b) = List.ofFn hc.1 := by
          dsimp only [X]
          have hlen_xu : (List.ofFn x ++ List.ofFn (uOf i)).length = m + b := by simp
          rw [List.drop_left' hlen_xu]
        have hbbv : BitString.boundedBinaryValue (m + s) (highBits b i) = i := by
          rw [BitString.boundedBinaryValue_eq, binaryValue_highBits hi_lt, Nat.min_eq_right hi_le]
        simp only [b, hx_take, hu_take, hh_drop, hbbv]
      -- If `evalA (ilEval m s f X) coins` validly inverts `ilEval m s f X`, its `m`-bit prefix
      -- satisfies all three checks in `errAt`!
      let outA := evalA (ilEval m s f X) (List.ofFn hc.2)
      have hsucc_imp :
          outA.length = gLen ∧ ilEval m s f outA = ilEval m s f X →
          (outA.take m).length = m ∧ f (outA.take m) = f (List.ofFn x) ∧
            BitString.LinearHash.wordHash i (List.ofFn hc.1) (outA.take m) =
              BitString.LinearHash.wordHash i (List.ofFn hc.1) (List.ofFn x) := by
        rintro ⟨hlenA, heqA⟩
        rw [hil_X, ilEval_eq] at heqA
        have hinj := (encPair encBits (encPair encBits (encPair encBits encBits))).injective heqA
        have hfx' : f (outA.take m) = f (List.ofFn x) := (Prod.mk.inj hinj).1
        have hrest1 := (Prod.mk.inj hinj).2
        have hu' : (outA.drop m).take b = highBits b i := (Prod.mk.inj hrest1).1
        have hrest2 := (Prod.mk.inj hrest1).2
        have hh' : outA.drop (m + b) = List.ofFn hc.1 := (Prod.mk.inj hrest2).1
        have hwh' : BitString.LinearHash.wordHash (BitString.boundedBinaryValue (m + s)
              ((outA.drop m).take b)) (outA.drop (m + b)) (outA.take m) =
            BitString.LinearHash.wordHash i (List.ofFn hc.1) (List.ofFn x) :=
          (Prod.mk.inj hrest2).2
        rw [hu', hh', BitString.boundedBinaryValue_eq, binaryValue_highBits hi_lt,
          Nat.min_eq_right hi_le] at hwh'
        refine ⟨by rw [List.length_take, hlenA]; dsimp only [gLen]; omega, hfx', hwh'⟩
      by_cases hgoodA : outA.length = gLen ∧ ilEval m s f outA = ilEval m s f X
      · have hok := hsucc_imp hgoodA
        have hnot_f : ¬ ¬((outA.take m).length = m ∧ f (outA.take m) = f (List.ofFn x) ∧
            BitString.LinearHash.wordHash i (List.ofFn hc.1) (outA.take m) =
              BitString.LinearHash.wordHash i (List.ofFn hc.1) (List.ofFn x)) :=
          not_not.mpr hok
        have hil_eq' : outA = evalA (encPair encBits (encPair encBits (encPair encBits encBits))
            (f (List.ofFn x), (highBits b i, (List.ofFn hc.1,
              BitString.LinearHash.wordHash i (List.ofFn hc.1) (List.ofFn x)))))
            (List.ofFn hc.2) := by
          dsimp only [outA]; rw [hil_X]
        rw [← hil_eq']
        simp only [hnot_f, decide_false, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero]
        split_ifs <;> positivity
      · dsimp only [outA, X] at hgoodA
        simp only [hgoodA, not_false_eq_true, ↓reduceIte, mul_one]
        split_ifs
        · simp [PMF.uniformOfFintype_apply, hLen]
        · positivity
    refine hsum_i_le.trans ?_
    gcongr
    -- Compare sum over `i ∈ range (m + s + 1)` with sum over all `u : BitString b`.
    have himg :
        (∑ i ∈ Finset.range (m + s + 1), ∑ x : BitString m, ∑ hc : BitString hLen × BitString B,
          (if ¬((evalA (ilEval m s f (List.ofFn x ++ List.ofFn (uOf i) ++ List.ofFn hc.1))
                (List.ofFn hc.2)).length = gLen ∧
              ilEval m s f
                (evalA (ilEval m s f (List.ofFn x ++ List.ofFn (uOf i) ++ List.ofFn hc.1))
                  (List.ofFn hc.2)) =
              ilEval m s f (List.ofFn x ++ List.ofFn (uOf i) ++ List.ofFn hc.1))
            then (1 : ℝ) else 0)) =
        ∑ u ∈ (Finset.range (m + s + 1)).image uOf, ∑ x : BitString m,
          ∑ hc : BitString hLen × BitString B,
            (if ¬((evalA (ilEval m s f (List.ofFn x ++ List.ofFn u ++ List.ofFn hc.1))
                  (List.ofFn hc.2)).length = gLen ∧
                ilEval m s f (evalA (ilEval m s f (List.ofFn x ++ List.ofFn u ++ List.ofFn hc.1))
                  (List.ofFn hc.2)) =
                ilEval m s f (List.ofFn x ++ List.ofFn u ++ List.ofFn hc.1))
              then (1 : ℝ) else 0) :=
      (Finset.sum_image
        (f := fun u : BitString b => ∑ x : BitString m, ∑ hc : BitString hLen × BitString B,
          (if ¬((evalA (ilEval m s f (List.ofFn x ++ List.ofFn u ++ List.ofFn hc.1))
                (List.ofFn hc.2)).length = gLen ∧
              ilEval m s f (evalA (ilEval m s f (List.ofFn x ++ List.ofFn u ++ List.ofFn hc.1))
                (List.ofFn hc.2)) =
              ilEval m s f (List.ofFn x ++ List.ofFn u ++ List.ofFn hc.1))
            then (1 : ℝ) else 0))
        (fun a ha b hb h => huOf_inj ha hb h)).symm
    rw [himg]
    exact Finset.sum_le_univ_sum_of_nonneg fun u =>
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun hc _ => by split_ifs <;> positivity
  -- Step 2: Split `Yset` into good (`errY y ≤ δ`) and bad (`δ < errY y`) fibers!
  have hpoint : ∀ y ∈ Yset,
      (fDist y).toReal * tvDist (invDist y) (condUnif y) ≤
        (fDist y).toReal * (if errY y ≤ δ then 7 * γ / 16 else 1) := by
    intro y hy
    gcongr
    split_ifs with hgy
    · have hcu : condUnif y =
          (PMF.uniformOfFinset (Finset.univ.filter fun x : BitString m => f (List.ofFn x) = y)
            (hSy_ne y hy)).map List.ofFn := dite_eq_left hy
      rw [hcu]
      have htv := tvDist_il_good_y_le (B := B) hR f evalA y δ hδ.le hsd (hSy_ne y hy) hgy
      linarith
    · exact tvDist_le_one _ _
  have hmarkov :
      ∑ y ∈ Yset, (fDist y).toReal * (if errY y ≤ δ then (0 : ℝ) else 1) ≤ γ / 8 := by
    have hpt : ∀ y ∈ Yset,
        (fDist y).toReal * (if errY y ≤ δ then (0 : ℝ) else 1) ≤
          (fDist y).toReal * (errY y / δ) := by
      intro y _
      gcongr
      split_ifs with hgy
      · exact div_nonneg (Finset.sum_nonneg fun _ _ =>
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)) hδ.le
      · push Not at hgy
        exact (one_le_div hδ).mpr hgy.le
    calc ∑ y ∈ Yset, (fDist y).toReal * (if errY y ≤ δ then (0 : ℝ) else 1)
        ≤ ∑ y ∈ Yset, (fDist y).toReal * (errY y / δ) := Finset.sum_le_sum hpt
      _ = (∑ y ∈ Yset, (fDist y).toReal * errY y) / δ := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ γ / 8 := (div_le_div_of_nonneg_right herrY_expect hδ.le).trans h1
  calc ∑ y ∈ Yset, (fDist y).toReal * tvDist (invDist y) (condUnif y)
      ≤ ∑ y ∈ Yset, (fDist y).toReal * (if errY y ≤ δ then 7 * γ / 16 else 1) :=
        Finset.sum_le_sum hpoint
    _ ≤ ∑ y ∈ Yset, (fDist y).toReal * (7 * γ / 16 + if errY y ≤ δ then (0 : ℝ) else 1) := by
        refine Finset.sum_le_sum fun y _ => ?_
        gcongr
        split_ifs <;> linarith [show 0 ≤ γ by linarith [h2, show (0 : ℝ) ≤
          (4 / 3 : ℝ) * R * ((2 : ℝ)⁻¹ ^ s) ^ 2 by positivity]]
    _ = (7 * γ / 16) * (∑ y ∈ Yset, (fDist y).toReal) +
          ∑ y ∈ Yset, (fDist y).toReal * (if errY y ≤ δ then (0 : ℝ) else 1) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        ring
    _ = 7 * γ / 16 + ∑ y ∈ Yset, (fDist y).toReal * (if errY y ≤ δ then (0 : ℝ) else 1) := by
        rw [sum_pmf_toReal_eq_one hfDist_supp, mul_one]
    _ ≤ 7 * γ / 16 + γ / 8 := by linarith
    _ = 9 * γ / 16 := by ring

/-- Constant parameter selection `(s, R, K)` for Impagliazzo–Luby at any constant `γ ∈ (0, 1]`. -/
theorem exists_ilParams {γ : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) :
    ∃ (s R K : ℕ), 0 < R ∧ 0 < K ∧
      (2 : ℝ)⁻¹ ^ s + γ / 16 ≤ 1 / 2 ∧
      (4 / 3 : ℝ) * R * ((2 : ℝ)⁻¹ ^ s) ^ 2 ≤ γ / 8 ∧
      (1 - (2 : ℝ)⁻¹ ^ (s + 2)) ^ R ≤ γ / 8 ∧
      2 * ((2 : ℝ)⁻¹ ^ s + γ / 16) ≤ 3 * γ / 16 ∧
      ∀ (m : ℕ) (ε : ℝ), ε ≤ 1 / ((256 * (m + s + 1) * K : ℕ) : ℝ) →
        (2 : ℝ) ^ (m + s).size * ε / (γ / 16) ≤ γ / 8 := by
  -- Choose `L` with `exp (-L) ≤ γ / 8`.
  obtain ⟨L, hL⟩ := exists_nat_gt (Real.log (8 / γ))
  let L' := max L 1
  have hL'_pos : 0 < L' := by omega
  have hL'_gt : Real.log (8 / γ) < (L' : ℝ) := lt_of_lt_of_le hL (by exact_mod_cast le_max_left L 1)
  -- Choose `s` with `2^s ≥ max 32 (48 * L') * (⌈1 / γ⌉₊ + 1)`.
  obtain ⟨Mγ, hMγ⟩ := exists_nat_gt (1 / γ)
  let target : ℕ := max 32 (48 * L') * (Mγ + 1)
  let s : ℕ := target.size
  have hs_pow : (target : ℝ) < (2 : ℝ) ^ s := by exact_mod_cast Nat.size_le.mp le_rfl
  have hinv_s : (2 : ℝ)⁻¹ ^ s ≤ γ / 32 ∧ (16 / 3 : ℝ) * (L' : ℝ) * (2 : ℝ)⁻¹ ^ s ≤ γ / 8 := by
    have hMγ_pos : 1 / γ < (Mγ + 1 : ℝ) := by linarith
    have h32 : 32 / γ < (target : ℝ) := by
      have h1 : (32 : ℝ) ≤ (max 32 (48 * L') : ℕ) := by exact_mod_cast le_max_left 32 (48 * L')
      have h2 : (target : ℝ) = ((max 32 (48 * L') : ℕ) : ℝ) * ((Mγ + 1 : ℕ) : ℝ) := by
        dsimp only [target]; push_cast; ring
      rw [h2]
      calc 32 / γ = 32 * (1 / γ) := by ring
        _ < 32 * ((Mγ + 1 : ℕ) : ℝ) := by gcongr; push_cast; linarith
        _ ≤ ((max 32 (48 * L') : ℕ) : ℝ) * ((Mγ + 1 : ℕ) : ℝ) := by gcongr
    have h48 : 48 * (L' : ℝ) / γ < (target : ℝ) := by
      have h1 : (48 * L' : ℝ) ≤ (max 32 (48 * L') : ℕ) := by
        exact_mod_cast le_max_right 32 (48 * L')
      have h2 : (target : ℝ) = ((max 32 (48 * L') : ℕ) : ℝ) * ((Mγ + 1 : ℕ) : ℝ) := by
        dsimp only [target]; push_cast; ring
      rw [h2]
      calc 48 * (L' : ℝ) / γ = (48 * (L' : ℝ)) * (1 / γ) := by ring
        _ < (48 * (L' : ℝ)) * ((Mγ + 1 : ℕ) : ℝ) := by gcongr; push_cast; linarith
        _ ≤ ((max 32 (48 * L') : ℕ) : ℝ) * ((Mγ + 1 : ℕ) : ℝ) := by gcongr
    constructor
    · rw [inv_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have h32' : 32 < γ * (2 : ℝ) ^ s := by
        have := (div_lt_iff₀ hγ_pos).mp (h32.trans hs_pow); linarith
      linarith
    · rw [inv_pow, inv_eq_one_div]
      have h48' : 48 * (L' : ℝ) < γ * (2 : ℝ) ^ s := by
        have := (div_lt_iff₀ hγ_pos).mp (h48.trans hs_pow); linarith
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
  let R : ℕ := 2 ^ (s + 2) * L'
  have hR_pos : 0 < R := Nat.mul_pos (by positivity) hL'_pos
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / γ ^ 2)
  let K' := max K 1
  have hK'_pos : 0 < K' := by omega
  refine ⟨s, R, K', hR_pos, hK'_pos, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [hinv_s.1]
  · have hR_r : (R : ℝ) = 4 * (2 : ℝ) ^ s * (L' : ℝ) := by
      dsimp only [R]; push_cast; rw [pow_add]; ring
    rw [hR_r]
    have heq : (4 / 3 : ℝ) * (4 * (2 : ℝ) ^ s * (L' : ℝ)) * ((2 : ℝ)⁻¹ ^ s) ^ 2 =
        (16 / 3 : ℝ) * (L' : ℝ) * (2 : ℝ)⁻¹ ^ s := by
      rw [inv_pow]; field_simp; norm_num
    rw [heq]; exact hinv_s.2
  · -- `(1 - 2^{-(s+2)})^R ≤ exp(-R * 2^{-(s+2)}) = exp(-L') ≤ γ / 8`.
    have h1 : 1 - (2 : ℝ)⁻¹ ^ (s + 2) ≤ Real.exp (-((2 : ℝ)⁻¹ ^ (s + 2))) := by
      have := Real.add_one_le_exp (-((2 : ℝ)⁻¹ ^ (s + 2))); linarith
    have hnn : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ (s + 2) := by
      have : (2 : ℝ)⁻¹ ^ (s + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hpow := pow_le_pow_left₀ hnn h1 R
    rw [← Real.exp_nat_mul] at hpow
    have hexp_arg : (R : ℝ) * -((2 : ℝ)⁻¹ ^ (s + 2)) = -(L' : ℝ) := by
      dsimp only [R]; push_cast; rw [inv_pow]; field_simp
    rw [hexp_arg] at hpow
    have hexp_le : Real.exp (-(L' : ℝ)) ≤ γ / 8 := by
      rw [Real.exp_neg]
      have h8 : 8 / γ ≤ Real.exp (L' : ℝ) := by
        have := Real.exp_lt_exp.mpr hL'_gt
        rw [Real.exp_log (by positivity)] at this
        exact this.le
      calc (Real.exp (L' : ℝ))⁻¹ ≤ (8 / γ)⁻¹ := inv_anti₀ (by positivity) h8
        _ = γ / 8 := by field_simp
    exact hpow.trans hexp_le
  · linarith [hinv_s.1]
  · intro m ε hε
    have hpow_size : (2 : ℝ) ^ (m + s).size ≤ 2 * ((m + s + 1 : ℕ) : ℝ) := by
      exact_mod_cast two_pow_size_le (m + s)
    have hK_gt : 1 / γ ^ 2 ≤ (K' : ℝ) :=
      hK.le.trans (by exact_mod_cast le_max_left K 1)
    have hK_mul : 1 ≤ (K' : ℝ) * γ ^ 2 := (div_le_iff₀ (by positivity)).mp hK_gt
    have hε_le : ε ≤ γ ^ 2 / (256 * ((m + s + 1 : ℕ) : ℝ)) := by
      refine hε.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith [show (0 : ℝ) < ((m + s + 1 : ℕ) : ℝ) by positivity]
    calc (2 : ℝ) ^ (m + s).size * ε / (γ / 16)
        ≤ (2 : ℝ) ^ (m + s).size * (γ ^ 2 / (256 * ((m + s + 1 : ℕ) : ℝ))) / (γ / 16) := by
          gcongr
      _ ≤ (2 * ((m + s + 1 : ℕ) : ℝ)) * (γ ^ 2 / (256 * ((m + s + 1 : ℕ) : ℝ))) / (γ / 16) := by
          gcongr
      _ = γ / 8 := by field_simp [show ((m + s + 1 : ℕ) : ℝ) ≠ 0 by positivity, hγ_pos.ne']; ring


end Papers.lipics_itcs_2020_81
