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
public import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference
import Papers.lipics_itcs_2020_81.OWFExtraction
import Papers.lipics_itcs_2020_81.SZKComplement
import CslibFrontier.Computability.Circuit.Boolean.CodeSubstitution
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Circuit.Boolean.PPoly
import CslibFrontier.Computability.Circuit.Boolean.Polarization.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Average-Case Reductions, Statistical Zero Knowledge, and Randomized Encodings (Section 3)

This module proves Lemmas 16 and 18 (together with `SRE ⊆ SZK`) from Section 3 of
Ball–Boyle–Degwekar–Deshpande–Rosen–Vaikuntanathan–Vasudevan (ITCS 2020), by compiling any
non-uniform PPT sampler `N` and non-uniform PPT reduction `R` into a circuit pair `(C_N, C_{R,x})`
whose statistical distance equals `tvDist (N(1ⁿ), R(x))`.

## Main results

* `lemma16`: `HasOneSidedAverageCaseReduction L L' → InSZK L`.
* `lemma18`: `HasTwoSidedAverageCaseReduction L L' → InSRE L`.
* `inSZK_of_inSRE`: `InSRE L → InSZK L`.
-/

open Filter Topology
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF
open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Probability Cslib.ProbComp Cslib.BitString Turing.MultiTapeTM

public section

namespace Papers.lipics_itcs_2020_81

/-! ### Constant `SD` instances and basic `tvDist` / list helpers -/

/-- Constant `SDInstance` with distance `1` (a canonical YES instance of `SD`). -/
def sdYesConst : SDInstance where
  inputs := 0
  outputs := 1
  left := Circuit.oneGate (.const false) Fin.elim0
  right := Circuit.oneGate (.const true) Fin.elim0

/-- Constant `SDInstance` with distance `0` (a canonical NO instance of `SD`). -/
def sdNoConst : SDInstance where
  inputs := 0
  outputs := 1
  left := Circuit.oneGate (.const false) Fin.elim0
  right := Circuit.oneGate (.const false) Fin.elim0

/-- `sdYesConst` has statistical distance `1`. -/
theorem sdYesConst_distance : sdYesConst.distance = 1 := by
  dsimp only [SDInstance.distance, sdYesConst, Circuit.outputDist]
  have hL : (PMF.uniformOfFintype (BitString 0)).map
      ((Circuit.oneGate (n := 0) (σ := signature) (Op.const false) Fin.elim0).eval
        interpretation) =
      PMF.pure (fun _ : Fin 1 => false) := by
    have hev : (Circuit.oneGate (n := 0) (σ := signature) (Op.const false) Fin.elim0).eval
        interpretation = fun _ _ => false := by
      funext x j; fin_cases j; rfl
    rw [hev]
    exact PMF.map_const _ _
  have hR : (PMF.uniformOfFintype (BitString 0)).map
      ((Circuit.oneGate (n := 0) (σ := signature) (Op.const true) Fin.elim0).eval
        interpretation) =
      PMF.pure (fun _ : Fin 1 => true) := by
    have hev : (Circuit.oneGate (n := 0) (σ := signature) (Op.const true) Fin.elim0).eval
        interpretation = fun _ _ => true := by
      funext x j; fin_cases j; rfl
    rw [hev]
    exact PMF.map_const _ _
  rw [hL, hR, ← tvDist_eq_dist]
  have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := fun h => by
    have := congrFun h 0; simp at this
  have hle : tvDist (PMF.pure (fun _ : Fin 1 => false)) (PMF.pure (fun _ : Fin 1 => true)) ≤ 1 :=
    tvDist_le_one _ _
  have hge : 1 ≤ tvDist (PMF.pure (fun _ : Fin 1 => false)) (PMF.pure (fun _ : Fin 1 => true)) := by
    have h1 := abs_toOuterMeasure_sub_le_tvDist (PMF.pure (fun _ : Fin 1 => false))
      (PMF.pure (fun _ : Fin 1 => true)) {fun _ : Fin 1 => false}
    have hp1 : ((PMF.pure (fun _ : Fin 1 => false)).toOuterMeasure
        {fun _ : Fin 1 => false}).toReal = 1 := by
      simp
    have hp2 : ((PMF.pure (fun _ : Fin 1 => true)).toOuterMeasure
        {fun _ : Fin 1 => false}).toReal = 0 := by
      simp [hne]
    rw [hp1, hp2] at h1
    simpa using h1
  exact le_antisymm hle hge

/-- `sdNoConst` has statistical distance `0`. -/
theorem sdNoConst_distance : sdNoConst.distance = 0 := by
  dsimp only [SDInstance.distance, sdNoConst]
  exact dist_self _

/-- Mapping both distributions by a function admitting a left inverse on their supports preserves
total variation distance. -/
theorem tvDist_map_of_leftInv {α β : Type*} {μ ν : PMF α} {f : α → β} (g : β → α)
    (hμ : ∀ a ∈ μ.support, g (f a) = a) (hν : ∀ a ∈ ν.support, g (f a) = a) :
    tvDist (μ.map f) (ν.map f) = tvDist μ ν := by
  classical
  apply le_antisymm (tvDist_map_le μ ν f)
  have h1 : (μ.map f).map g = μ := by
    rw [PMF.map_comp]
    ext a
    simp only [PMF.map_apply, Function.comp_apply]
    refine (tsum_congr fun x => ?_).trans (tsum_ite_eq a μ)
    by_cases hx : μ x = 0
    · simp [hx]
    · simp [hμ x hx, eq_comm]
  have h2 : (ν.map f).map g = ν := by
    rw [PMF.map_comp]
    ext a
    simp only [PMF.map_apply, Function.comp_apply]
    refine (tsum_congr fun x => ?_).trans (tsum_ite_eq a ν)
    by_cases hx : ν x = 0
    · simp [hx]
    · simp [hν x hx, eq_comm]
  calc tvDist μ ν = tvDist ((μ.map f).map g) ((ν.map f).map g) := by rw [h1, h2]
    _ ≤ tvDist (μ.map f) (ν.map f) := tvDist_map_le _ _ g

/-- Length upper bound for `encList encBits` given a per-element bit-length bound `B`. -/
theorem encList_bits_length_le (B : ℕ) (l : List (List Bool))
    (hl : ∀ x ∈ l, x.length ≤ B) :
    (encList encBits l).length ≤ l.length * (2 * B + 2) + 1 := by
  induction l with
  | nil =>
    change ([] : List Bool).length ≤ 0 * (2 * B + 2) + 1
    simp
  | cons x xs ih =>
    simp only [encList_cons, List.length_append, length_frame, List.length_cons, encBits_apply]
    have hx := hl x List.mem_cons_self
    have hxs := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    nlinarith

/-- Mapping a uniform `1`-bit list via `headD false` yields a uniform `Bool`. -/
theorem uniformList_one_map_headD :
    (BitString.uniformList 1).map (fun w => w.headD false) = PMF.uniformOfFintype Bool := by
  let eq1 : BitString 1 ≃ Bool :=
    { toFun := fun v => v 0
      invFun := fun b _ => b
      left_inv := fun v => by funext i; fin_cases i; rfl
      right_inv := fun _ => rfl }
  unfold BitString.uniformList
  rw [PMF.map_comp, ← PMF.uniformOfFintype_map_equiv eq1.symm, PMF.map_comp]
  exact (congrArg (fun g => PMF.map g _) (funext fun b => by simp [eq1])).trans (PMF.map_id _)

/-! ### Circuit-pair compiler for `(N(1ⁿ), R(x))` (Lemmas 16 and 18) -/

/-- Compile a non-uniform sampler `N` and non-uniform algorithm `R` into a deterministic
non-uniform polynomial-time reduction emitting a circuit pair `(C_N, C_{R,x})` whose statistical
distance equals `tvDist (N.dist n) (R.dist n x)` on every `n`-bit input `x`. -/
private theorem exists_sdCircuitPairReduction (N : NonuniformSampler) (R : NonuniformAlgorithm) :
    ∃ red : NonuniformPolyTime (List Bool) (List Bool) encBits encBits,
      ∀ (n : ℕ) (x : List Bool), x.length = n →
        ∃ inst : SDInstance,
          red.run n x = encSDInstance inst ∧ inst.distance = tvDist (N.dist n) (R.dist n x) := by
  classical
  -- Step 1: Extract total seeded evaluators and polynomial coin/output bounds for `N` and `R`.
  obtain ⟨cN, dN, evN, hevN, hsuppN, hlawN⟩ := N.ppt.exists_total_seeded_evaluator
  obtain ⟨cR, dR, evR, hevR, hsuppR, hlawR⟩ := R.ppt.exists_total_seeded_evaluator
  obtain ⟨cLN, dLN, hlenN⟩ := N.ppt.length_le
  obtain ⟨cLR, dLR, hlenR⟩ := R.ppt.length_le
  obtain ⟨CaN, DaN, hCaN⟩ := polynomiallyBounded_iff_le.mp N.advicePoly
  obtain ⟨CaR, DaR, hCaR⟩ := polynomiallyBounded_iff_le.mp R.advicePoly
  let inN (n : ℕ) : ℕ := 2 * n + 1 + CaN * (n + 1) ^ DaN
  let inR (n : ℕ) : ℕ := 2 * (2 * n + 1 + CaR * (n + 1) ^ DaR) + 1 + n
  have hinN_le : ∀ n, (encPair encUnary encBits (n, N.advice n)).length ≤ inN n := fun n => by
    simp only [inN, length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
    have := hCaN n; omega
  have hinR_le : ∀ n (x : List Bool), x.length = n →
      (encPair (encPair encUnary encBits) encBits ((n, R.advice n), x)).length ≤ inR n := by
    intro n x hx
    simp only [inR, length_encPair, encUnary_apply, List.length_replicate, encBits_apply, hx]
    have := hCaR n; omega
  let K (n : ℕ) : ℕ := max (cN * (inN n + 1) ^ dN) (cR * (inR n + 1) ^ dR)
  let L (n : ℕ) : ℕ := max (cLN * (inN n + 1) ^ dLN) (cLR * (inR n + 1) ^ dLR)
  have hK_poly : PolynomiallyBounded K := by dsimp only [K, inN, inR]; fun_prop
  have hL_poly : PolynomiallyBounded L := by dsimp only [L, inN, inR]; fun_prop
  have hlawN_n : ∀ n, N.dist n = (BitString.uniformList (K n)).map (evN (n, N.advice n)) :=
    fun n => by
      rw [NonuniformSampler.dist_eq_eval]
      refine hlawN (n, N.advice n) (K n) ((Nat.mul_le_mul_left cN
        (Nat.pow_le_pow_left (Nat.add_le_add_right (hinN_le n) 1) dN)).trans (le_max_left _ _))
  have hlawR_n : ∀ n (x : List Bool), x.length = n →
      R.dist n x = (BitString.uniformList (K n)).map (evR ((n, R.advice n), x)) := by
    intro n x hx
    rw [NonuniformPPT.dist_eq_eval]
    refine hlawR ((n, R.advice n), x) (K n) ((Nat.mul_le_mul_left cR
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hinR_le n x hx) 1) dR)).trans (le_max_right _ _))
  have houtN_le : ∀ n r, (evN (n, N.advice n) r).length ≤ L n := fun n r => by
    have h1 := hlenN (n, N.advice n) _ (hsuppN (n, N.advice n) r)
    simp only [encBits_apply] at h1
    exact h1.trans ((Nat.mul_le_mul_left cLN
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hinN_le n) 1) dLN)).trans (le_max_left _ _))
  have houtR_le : ∀ n (x : List Bool), x.length = n → ∀ r,
      (evR ((n, R.advice n), x) r).length ≤ L n := by
    intro n x hx r
    have h1 := hlenR ((n, R.advice n), x) _ (hsuppR ((n, R.advice n), x) r)
    simp only [encBits_apply] at h1
    exact h1.trans ((Nat.mul_le_mul_left cLR
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hinR_le n x hx) 1) dLR)).trans (le_max_right _ _))
  -- Step 2: Compile the bit-output predicates of `padWord (L n) (evN ...)` and `padWord (L n)
  -- (evR ...)` into polynomial-size Boolean circuit families via `P ⊆ P/poly`.
  let encMeta := encPair (encPair encUnary encBits) (encPair encUnary encUnary)
  let predN : ((ℕ × List Bool) × (ℕ × ℕ)) × List Bool → Bool :=
    fun p => (padWord p.1.2.2 (evN p.1.1 p.2)).getD p.1.2.1 false
  let predR : ((ℕ × List Bool) × (ℕ × ℕ)) × List Bool → Bool :=
    fun p => (padWord p.1.2.2 (evR (p.1.1, p.2.take p.1.1.1) (p.2.drop p.1.1.1))).getD p.1.2.1 false
  have hpredN_pt : ComputableInPolyTime predN (encPair encMeta encBits) encBool := by
    let e0 := encPair encMeta encBits
    have hmeta : ComputableInPolyTime (fun p : ((ℕ × List Bool) × (ℕ × ℕ)) × List Bool => p.1)
        e0 encMeta := ComputableInPolyTime.fst encMeta encBits
    have hr : ComputableInPolyTime (fun p : ((ℕ × List Bool) × (ℕ × ℕ)) × List Bool => p.2)
        e0 encBits := ComputableInPolyTime.snd encMeta encBits
    have hna : ComputableInPolyTime (fun p : ((ℕ × List Bool) × (ℕ × ℕ)) × List Bool => p.1.1)
        e0 (encPair encUnary encBits) := (ComputableInPolyTime.fst _ _).comp hmeta
    have hj : ComputableInPolyTime (fun p : ((ℕ × List Bool) × (ℕ × ℕ)) × List Bool => p.1.2.1)
        e0 encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hmeta)
    have hL : ComputableInPolyTime (fun p : ((ℕ × List Bool) × (ℕ × ℕ)) × List Bool => p.1.2.2)
        e0 encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hmeta)
    have hw := computable_padWord.comp (hL.prod (hevN.comp (hna.prod hr)))
    exact ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.bitsToList.comp hw) hj false
  have hpredR_pt : ComputableInPolyTime predR (encPair encMeta encBits) encBool := by
    let e0 := encPair encMeta encBits
    have hmeta : ComputableInPolyTime (fun p : ((ℕ × List Bool) × (ℕ × ℕ)) × List Bool => p.1)
        e0 encMeta := ComputableInPolyTime.fst encMeta encBits
    have hxr : ComputableInPolyTime (fun p : ((ℕ × List Bool) × (ℕ × ℕ)) × List Bool => p.2)
        e0 encBits := ComputableInPolyTime.snd encMeta encBits
    have hna : ComputableInPolyTime (fun p : ((ℕ × List Bool) × (ℕ × ℕ)) × List Bool => p.1.1)
        e0 (encPair encUnary encBits) := (ComputableInPolyTime.fst _ _).comp hmeta
    have hn : ComputableInPolyTime (fun p : ((ℕ × List Bool) × (ℕ × ℕ)) × List Bool => p.1.1.1)
        e0 encUnary := (ComputableInPolyTime.fst _ _).comp hna
    have hj : ComputableInPolyTime (fun p : ((ℕ × List Bool) × (ℕ × ℕ)) × List Bool => p.1.2.1)
        e0 encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hmeta)
    have hL : ComputableInPolyTime (fun p : ((ℕ × List Bool) × (ℕ × ℕ)) × List Bool => p.1.2.2)
        e0 encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hmeta)
    have hx := ComputableInPolyTime.bitsTakeWithInput hxr hn
    have hr := ComputableInPolyTime.bitsDropWithInput hxr hn
    have hw := computable_padWord.comp (hL.prod (hevR.comp ((hna.prod hx).prod hr)))
    exact ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.bitsToList.comp hw) hj false
  obtain ⟨LN, hLN_pp, hLN_iff⟩ := PPoly.exists_of_polyTime hpredN_pt
  obtain ⟨LR, hLR_pp, hLR_iff⟩ := PPoly.exists_of_polyTime hpredR_pt
  obtain ⟨CN_raw, pN, hpN_poly, hCN_raw⟩ := mem_PPoly_iff_exists_circuits.mp hLN_pp
  obtain ⟨CR_raw, pR, hpR_poly, hCR_raw⟩ := mem_PPoly_iff_exists_circuits.mp hLR_pp
  -- Hardwire metadata prefixes and bundle output bits via `Circuit.pi`.
  let prefN (n : ℕ) (j : Fin (L n + 1)) : List Bool :=
    frame (encMeta ((n, N.advice n), (j.val, L n)))
  let prefR (n : ℕ) (j : Fin (L n + 1)) : List Bool :=
    frame (encMeta ((n, R.advice n), (j.val, L n)))
  let C_N (n : ℕ) : Circuit signature (K n) (L n + 1) :=
    Circuit.pi fun j : Fin (L n + 1) =>
      prefixCircuit (prefN n j) (CN_raw ((prefN n j).length + K n))
  let C_R (n : ℕ) : Circuit signature (n + K n) (L n + 1) :=
    Circuit.pi fun j : Fin (L n + 1) =>
      prefixCircuit (prefR n j) (CR_raw ((prefR n j).length + (n + K n)))
  have hofFn_append : ∀ {m₁ m₂ : ℕ} (u : List Bool) (hu : u.length = m₁) (v : BitString m₂),
      List.ofFn (Fin.append (fun i : Fin m₁ => u[i.val]'(by omega)) v) = u ++ List.ofFn v := by
    intro m₁ m₂ u hu v
    refine List.ext_getElem (by simp [hu]) fun k hk1 hk2 => ?_
    rw [List.getElem_ofFn]
    by_cases hk : k < m₁
    · rw [List.getElem_append_left (by omega)]
      have hca : (⟨k, by simpa using hk1⟩ : Fin (m₁ + m₂)) = Fin.castAdd m₂ ⟨k, hk⟩ := rfl
      rw [hca, Fin.append_left]
    · rw [List.getElem_append_right (by omega), List.getElem_ofFn]
      have hna : (⟨k, by simpa using hk1⟩ : Fin (m₁ + m₂)) =
          Fin.natAdd m₁ ⟨k - m₁, by simp at hk1; omega⟩ := Fin.ext (by dsimp; omega)
      rw [hna, Fin.append_right]
      congr 1; exact Fin.ext (by dsimp; omega)
  have heval_CN : ∀ (n : ℕ) (r : BitString (K n)),
      List.ofFn ((C_N n).eval interpretation r) =
        padWord (L n) (evN (n, N.advice n) (List.ofFn r)) := by
    intro n r
    have hlen_pad := length_padWord_of_le (houtN_le n (List.ofFn r))
    refine List.ext_getElem (by simp [hlen_pad]) fun j hj1 hj2 => ?_
    have hjL : j < L n + 1 := by simpa using hj1
    rw [List.getElem_ofFn]
    simp only [C_N, Circuit.eval_pi, eval_prefixCircuit]
    have hcomp := (hCN_raw ((prefN n ⟨j, hjL⟩).length + K n)).2
    have hbit : (CN_raw ((prefN n ⟨j, hjL⟩).length + K n)).eval interpretation
        (Fin.append (fun i : Fin (prefN n ⟨j, hjL⟩).length => (prefN n ⟨j, hjL⟩)[i.val]) r) 0 =
        LN.slice ((prefN n ⟨j, hjL⟩).length + K n)
          (Fin.append (fun i : Fin (prefN n ⟨j, hjL⟩).length => (prefN n ⟨j, hjL⟩)[i.val]) r) :=
      congrFun (hcomp _) 0
    rw [hbit]
    have hword : List.ofFn (Fin.append
        (fun i : Fin (prefN n ⟨j, hjL⟩).length => (prefN n ⟨j, hjL⟩)[i.val]) r) =
        encPair encMeta encBits (((n, N.advice n), (j, L n)), List.ofFn r) := by
      rw [hofFn_append _ rfl r]; rfl
    have hiff : LN.slice ((prefN n ⟨j, hjL⟩).length + K n)
          (Fin.append (fun i : Fin (prefN n ⟨j, hjL⟩).length => (prefN n ⟨j, hjL⟩)[i.val]) r) =
          true ↔
        predN (((n, N.advice n), (j, L n)), List.ofFn r) = true := by
      rw [Language.slice, decide_eq_true_eq, hword, ← hLN_iff]
    have heq_bool : LN.slice ((prefN n ⟨j, hjL⟩).length + K n)
          (Fin.append (fun i : Fin (prefN n ⟨j, hjL⟩).length => (prefN n ⟨j, hjL⟩)[i.val]) r) =
        predN (((n, N.advice n), (j, L n)), List.ofFn r) :=
      Bool.eq_iff_iff.mpr hiff
    rw [heq_bool]
    dsimp only [predN]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have heval_CR : ∀ (n : ℕ) (x : List Bool) (hx : x.length = n) (r : BitString (K n)),
      List.ofFn ((C_R n).eval interpretation
          (Fin.append (fun i : Fin n => x[i.val]'(by omega)) r)) =
        padWord (L n) (evR ((n, R.advice n), x) (List.ofFn r)) := by
    intro n x hx r
    have hlen_pad := length_padWord_of_le (houtR_le n x hx (List.ofFn r))
    refine List.ext_getElem (by simp [hlen_pad]) fun j hj1 hj2 => ?_
    have hjL : j < L n + 1 := by simpa using hj1
    rw [List.getElem_ofFn]
    simp only [C_R, Circuit.eval_pi, eval_prefixCircuit]
    let xr : BitString (n + K n) := Fin.append (fun i : Fin n => x[i.val]'(by omega)) r
    have hcomp := (hCR_raw ((prefR n ⟨j, hjL⟩).length + (n + K n))).2
    have hbit : (CR_raw ((prefR n ⟨j, hjL⟩).length + (n + K n))).eval interpretation
        (Fin.append (fun i : Fin (prefR n ⟨j, hjL⟩).length => (prefR n ⟨j, hjL⟩)[i.val]) xr) 0 =
        LR.slice ((prefR n ⟨j, hjL⟩).length + (n + K n))
          (Fin.append (fun i : Fin (prefR n ⟨j, hjL⟩).length => (prefR n ⟨j, hjL⟩)[i.val]) xr) :=
      congrFun (hcomp _) 0
    rw [hbit]
    have hxr_ofFn : List.ofFn xr = x ++ List.ofFn r := hofFn_append x hx r
    have hword : List.ofFn (Fin.append
        (fun i : Fin (prefR n ⟨j, hjL⟩).length => (prefR n ⟨j, hjL⟩)[i.val]) xr) =
        encPair encMeta encBits (((n, R.advice n), (j, L n)), x ++ List.ofFn r) := by
      rw [hofFn_append _ rfl xr, hxr_ofFn]; rfl
    have hiff : LR.slice ((prefR n ⟨j, hjL⟩).length + (n + K n))
          (Fin.append (fun i : Fin (prefR n ⟨j, hjL⟩).length => (prefR n ⟨j, hjL⟩)[i.val]) xr) =
          true ↔
        predR (((n, R.advice n), (j, L n)), x ++ List.ofFn r) = true := by
      rw [Language.slice, decide_eq_true_eq, hword, ← hLR_iff]
    have heq_bool : LR.slice ((prefR n ⟨j, hjL⟩).length + (n + K n))
          (Fin.append (fun i : Fin (prefR n ⟨j, hjL⟩).length => (prefR n ⟨j, hjL⟩)[i.val]) xr) =
        predR (((n, R.advice n), (j, L n)), x ++ List.ofFn r) :=
      Bool.eq_iff_iff.mpr hiff
    rw [heq_bool]
    dsimp only [predR]
    have htake : (x ++ List.ofFn r).take n = x := List.take_left' hx
    have hdrop : (x ++ List.ofFn r).drop n = List.ofFn r := List.drop_left' hx
    rw [htake, hdrop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some]
  -- Step 3: Build the deterministic non-uniform poly-time reduction `red` hardwiring `x` via
  -- `prefixCode`.
  let advRed (n : ℕ) : List Bool :=
    encPair (encPair encUnary encUnary) (encPair Boolean.encCode Boolean.encCode)
      ((K n, L n + 1), ((C_N n).code, (C_R n).code))
  have hadvRed_poly : PolynomiallyBounded (fun n => (advRed n).length) := by
    obtain ⟨cpN, dpN, hcpN⟩ := polynomiallyBounded_iff_le.mp hpN_poly
    obtain ⟨cpR, dpR, hcpR⟩ := polynomiallyBounded_iff_le.mp hpR_poly
    let pBoundN (n : ℕ) : ℕ :=
      2 * (2 * (2 * n + 1 + CaN * (n + 1) ^ DaN) + 1 + 2 * (L n + 1) + 1 + L n) + 1
    let pBoundR (n : ℕ) : ℕ :=
      2 * (2 * (2 * n + 1 + CaR * (n + 1) ^ DaR) + 1 + 2 * (L n + 1) + 1 + L n) + 1
    have hprefN_le : ∀ n (j : Fin (L n + 1)), (prefN n j).length ≤ pBoundN n := fun n j => by
      simp only [prefN, encMeta, pBoundN, length_frame, length_encPair, encUnary_apply,
        List.length_replicate, encBits_apply]
      have ha := hCaN n; have hj := j.isLt; omega
    have hprefR_le : ∀ n (j : Fin (L n + 1)), (prefR n j).length ≤ pBoundR n := fun n j => by
      simp only [prefR, encMeta, pBoundR, length_frame, length_encPair, encUnary_apply,
        List.length_replicate, encBits_apply]
      have ha := hCaR n; have hj := j.isLt; omega
    let sN (n : ℕ) : ℕ := (L n + 1) * (2 + cpN * (pBoundN n + K n + 1) ^ dpN)
    let sR (n : ℕ) : ℕ := (L n + 1) * (2 + cpR * (pBoundR n + (n + K n) + 1) ^ dpR)
    have hCN_size : ∀ n, (C_N n).size ≤ sN n := fun n => by
      simp only [C_N, Circuit.size_pi, size_prefixCircuit, sN]
      calc ∑ j : Fin (L n + 1), (2 + (CN_raw ((prefN n j).length + K n)).size)
          ≤ ∑ _j : Fin (L n + 1), (2 + cpN * (pBoundN n + K n + 1) ^ dpN) := by
            refine Finset.sum_le_sum fun j _ => Nat.add_le_add_left ?_ 2
            refine ((hCN_raw _).1.trans (hcpN _)).trans ?_
            exact Nat.mul_le_mul_left cpN
              (Nat.pow_le_pow_left (by have := hprefN_le n j; omega) dpN)
        _ = (L n + 1) * (2 + cpN * (pBoundN n + K n + 1) ^ dpN) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hCR_size : ∀ n, (C_R n).size ≤ sR n := fun n => by
      simp only [C_R, Circuit.size_pi, size_prefixCircuit, sR]
      calc ∑ j : Fin (L n + 1), (2 + (CR_raw ((prefR n j).length + (n + K n))).size)
          ≤ ∑ _j : Fin (L n + 1), (2 + cpR * (pBoundR n + (n + K n) + 1) ^ dpR) := by
            refine Finset.sum_le_sum fun j _ => Nat.add_le_add_left ?_ 2
            refine ((hCR_raw _).1.trans (hcpR _)).trans ?_
            exact Nat.mul_le_mul_left cpR
              (Nat.pow_le_pow_left (by have := hprefR_le n j; omega) dpR)
        _ = (L n + 1) * (2 + cpR * (pBoundR n + (n + K n) + 1) ^ dpR) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    let cLenN (n : ℕ) : ℕ :=
      2 * sN n * (23 + 8 * (K n + sN n)) + 1 + (L n + 1) * (2 * (K n + sN n) + 1)
    let cLenR (n : ℕ) : ℕ :=
      2 * sR n * (23 + 8 * (n + K n + sR n)) + 1 + (L n + 1) * (2 * (n + K n + sR n) + 1)
    let totB (n : ℕ) : ℕ :=
      2 * (2 * K n + 1 + (L n + 1)) + 1 + (2 * cLenN n + 1 + cLenR n)
    have htot_poly : PolynomiallyBounded totB := by
      have hid : PolynomiallyBounded (fun n : ℕ => n) := PolynomiallyBounded.id
      have hsucc : PolynomiallyBounded (fun n : ℕ => n + 1) := hid.add (.const 1)
      have hpBN : PolynomiallyBounded pBoundN :=
        ((PolynomiallyBounded.const 2).mul
          ((((PolynomiallyBounded.const 2).mul
              ((((PolynomiallyBounded.const 2).mul hid).add (.const 1)).add
                ((PolynomiallyBounded.const CaN).mul (hsucc.pow DaN)))).add (.const 1)).add
            (((PolynomiallyBounded.const 2).mul (hL_poly.add (.const 1))).add (.const 1))
            |>.add hL_poly)).add (.const 1)
      have hpBR : PolynomiallyBounded pBoundR :=
        ((PolynomiallyBounded.const 2).mul
          ((((PolynomiallyBounded.const 2).mul
              ((((PolynomiallyBounded.const 2).mul hid).add (.const 1)).add
                ((PolynomiallyBounded.const CaR).mul (hsucc.pow DaR)))).add (.const 1)).add
            (((PolynomiallyBounded.const 2).mul (hL_poly.add (.const 1))).add (.const 1))
            |>.add hL_poly)).add (.const 1)
      have hsN : PolynomiallyBounded sN :=
        (hL_poly.add (.const 1)).mul
          ((PolynomiallyBounded.const 2).add
            ((PolynomiallyBounded.const cpN).mul
              (((hpBN.add hK_poly).add (.const 1)).pow dpN)))
      have hsR : PolynomiallyBounded sR :=
        (hL_poly.add (.const 1)).mul
          ((PolynomiallyBounded.const 2).add
            ((PolynomiallyBounded.const cpR).mul
              (((hpBR.add (hid.add hK_poly)).add (.const 1)).pow dpR)))
      have hcLN : PolynomiallyBounded cLenN :=
        ((((PolynomiallyBounded.const 2).mul hsN).mul
            ((PolynomiallyBounded.const 23).add
              ((PolynomiallyBounded.const 8).mul (hK_poly.add hsN)))).add (.const 1)).add
          ((hL_poly.add (.const 1)).mul
            (((PolynomiallyBounded.const 2).mul (hK_poly.add hsN)).add (.const 1)))
      have hcLR : PolynomiallyBounded cLenR :=
        ((((PolynomiallyBounded.const 2).mul hsR).mul
            ((PolynomiallyBounded.const 23).add
              ((PolynomiallyBounded.const 8).mul ((hid.add hK_poly).add hsR)))).add (.const 1)).add
          ((hL_poly.add (.const 1)).mul
            (((PolynomiallyBounded.const 2).mul ((hid.add hK_poly).add hsR)).add (.const 1)))
      exact (((PolynomiallyBounded.const 2).mul
          ((((PolynomiallyBounded.const 2).mul hK_poly).add (.const 1)).add
            (hL_poly.add (.const 1)))).add (.const 1)).add
        ((((PolynomiallyBounded.const 2).mul hcLN).add (.const 1)).add hcLR)
    refine htot_poly.mono_of_le fun n => ?_
    simp only [advRed, length_encPair, encUnary_apply, List.length_replicate, totB]
    have h1 : (Boolean.encCode (C_N n).code).length ≤ cLenN n := by
      refine (Boolean.length_encCode_le (C_N n)).trans ?_
      have hs := hCN_size n
      dsimp only [cLenN]; gcongr
    have h2 : (Boolean.encCode (C_R n).code).length ≤ cLenR n := by
      refine (Boolean.length_encCode_le (C_R n)).trans ?_
      have hs := hCR_size n
      dsimp only [cLenR]; gcongr
    simp only [Boolean.encCode, length_encPair] at h1 h2
    omega
  let evalRed : (ℕ × List Bool) × List Bool → List Bool := fun p =>
    let dec := decSDCode.decode p.1.2
    let k := dec.1.1
    let m := dec.1.2
    let cN := dec.2.1
    let cR := dec.2.2
    encPair (encPair encUnary encUnary) (encPair Boolean.encCode Boolean.encCode)
      ((k, m), (cN, prefixCode p.2 k cR))
  have hevalRed_pt : ComputableInPolyTime evalRed
      (encPair (encPair encUnary encBits) encBits) encBits := by
    let e0 := encPair (encPair encUnary encBits) encBits
    have hdec : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => decSDCode.decode p.1.2)
        e0 (encPair (encPair encUnary encUnary) (encPair Boolean.encCode Boolean.encCode)) :=
      decSDCode.computableInPolyTime.comp
        ((ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst _ _))
    have hk : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool =>
        (decSDCode.decode p.1.2).1.1) e0 encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hdec)
    have hkb : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool =>
        (decSDCode.decode p.1.2).1.1) e0 encNat := ComputableInPolyTime.unary_to_binary.comp hk
    have hm : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool =>
        (decSDCode.decode p.1.2).1.2) e0 encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hdec)
    have hcN : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool =>
        (decSDCode.decode p.1.2).2.1) e0 Boolean.encCode :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec)
    have hcR : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool =>
        (decSDCode.decode p.1.2).2.2) e0 Boolean.encCode :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec)
    have hx : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) e0 encBits :=
      ComputableInPolyTime.snd _ _
    have hpref := computableInPolyTime_prefixCode hx hkb hcR
    have hpair := (hk.prod hm).prod (hcN.prod hpref)
    exact ComputableInPolyTime.of_enc_eq hpair fun _ => rfl
  let red : NonuniformPolyTime (List Bool) (List Bool) encBits encBits :=
    ⟨evalRed, advRed, hevalRed_pt, hadvRed_poly⟩
  refine ⟨red, fun n x hx => ?_⟩
  -- Step 4: Verify exact encoding and exact statistical distance on `x.length = n`.
  have hcast :
      ∃ cRx : Circuit signature (K n) (L n + 1),
        cRx.code = prefixCode x (K n) (C_R n).code ∧
        ∀ r : BitString (K n),
          List.ofFn (cRx.eval interpretation r) =
            padWord (L n) (evR ((n, R.advice n), x) (List.ofFn r)) := by
    subst hx
    refine ⟨prefixCircuit x (C_R x.length), code_prefixCircuit x (C_R x.length), fun r => ?_⟩
    rw [eval_prefixCircuit]
    exact heval_CR x.length x rfl r
  obtain ⟨cRx, hcRx_code, hcRx_eval⟩ := hcast
  let inst : SDInstance := ⟨K n, L n + 1, C_N n, cRx⟩
  refine ⟨inst, ?_, ?_⟩
  · simp only [red, NonuniformPolyTime.run_eq_eval, evalRed, advRed, decSDCode.decode_enc,
      encSDInstance_apply, inst, hcRx_code]
  · -- Show `inst.distance = tvDist (N.dist n) (R.dist n x)` via injective `padWord (L n)`.
    rw [SDInstance.distance, ← tvDist_eq_dist]
    have hL_map : (inst.left.outputDist interpretation).map List.ofFn =
        (N.dist n).map (padWord (L n)) := by
      rw [hlawN_n n, BitString.uniformList, Circuit.outputDist, PMF.map_comp,
        PMF.map_comp, PMF.map_comp]
      exact congrArg (fun g => PMF.map g _) (funext fun r => heval_CN n r)
    have hR_map : (inst.right.outputDist interpretation).map List.ofFn =
        (R.dist n x).map (padWord (L n)) := by
      rw [hlawR_n n x hx, BitString.uniformList, Circuit.outputDist, PMF.map_comp,
        PMF.map_comp, PMF.map_comp]
      exact congrArg (fun g => PMF.map g _) (funext fun r => hcRx_eval r)
    have hofFn_tv : tvDist ((inst.left.outputDist interpretation).map List.ofFn)
        ((inst.right.outputDist interpretation).map List.ofFn) =
        tvDist (inst.left.outputDist interpretation) (inst.right.outputDist interpretation) :=
      tvDist_map_of_leftInv (BitString.ofList (L n + 1))
        (fun a _ => BitString.ofList_ofFn a) (fun a _ => BitString.ofList_ofFn a)
    let unpad (w : List Bool) : List Bool :=
      if h : ∃ u : List Bool, u.length ≤ L n ∧ padWord (L n) u = w then Classical.choose h else []
    have hunpad : ∀ u : List Bool, u.length ≤ L n → unpad (padWord (L n) u) = u := fun u hu => by
      have hex : ∃ v : List Bool, v.length ≤ L n ∧ padWord (L n) v = padWord (L n) u :=
        ⟨u, hu, rfl⟩
      simp only [unpad, hex, ↓reduceDIte]
      exact padWord_inj_of_le (Classical.choose_spec hex).1 hu (Classical.choose_spec hex).2
    have hpad_tv : tvDist ((N.dist n).map (padWord (L n))) ((R.dist n x).map (padWord (L n))) =
        tvDist (N.dist n) (R.dist n x) := by
      refine tvDist_map_of_leftInv unpad (fun a ha => ?_) (fun a ha => ?_)
      · rw [hlawN_n n, PMF.support_map] at ha
        rcases ha with ⟨r, _, rfl⟩
        exact hunpad _ (houtN_le n r)
      · rw [hlawR_n n x hx, PMF.support_map] at ha
        rcases ha with ⟨r, _, rfl⟩
        exact hunpad _ (houtR_le n x hx r)
    rw [← hofFn_tv, hL_map, hR_map, hpad_tv]

/-! ### Lemma 16: One-sided average-case reduction implies `SZK` -/

/-- **Lemma 16**: If there is a one-sided average-case Karp reduction from `L` to any problem `L'`,
then `L ∈ SZK`. -/
theorem lemma16 {L L' : BitPromiseProblem} (hred : HasOneSidedAverageCaseReduction L L') :
    InSZK L := by
  rcases hred with ⟨R, N, hspec⟩
  obtain ⟨red, hred_spec⟩ := exists_sdCircuitPairReduction N R
  refine ⟨red.toPPT, ?_⟩
  filter_upwards [hspec] with n ⟨hN_no, hR_no, hR_yes⟩
  have hpure_zero : ∀ {w : List Bool} {A : Set (List Bool)}, w ∈ A →
      ((PMF.pure w).toOuterMeasure Aᶜ).toReal ≤ 0 := fun {w A} hw => by
    rw [PMF.toOuterMeasure_pure_apply]
    have : w ∉ Aᶜ := fun h => h hw
    simp [this]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨inst, hrun, hdist⟩ := hred_spec n x hx.2
    rw [NonuniformPolyTime.toPPT_dist]
    refine hpure_zero ⟨inst, hrun.symm, ?_⟩
    rw [hdist]
    have hN_yes : ((N.dist n).toOuterMeasure L'.yes).toReal ≤ 1 / 10 := by
      have hsub : L'.yes ⊆ L'.noᶜ := fun z hz hno =>
        Set.disjoint_left.mp L'.disjoint hz hno
      exact (PMF.toOuterMeasure_toReal_mono (N.dist n) hsub).trans hN_no
    have hR_yes_ge : 9 / 10 ≤ ((R.dist n x).toOuterMeasure L'.yes).toReal := by
      have hcomp := PMF.toOuterMeasure_toReal_add_compl (R.dist n x) L'.yes
      linarith [hR_yes x hx]
    have htv := abs_toOuterMeasure_sub_le_tvDist (N.dist n) (R.dist n x) L'.yes
    linarith [(abs_le.mp htv).1]
  · obtain ⟨inst, hrun, hdist⟩ := hred_spec n x hx.2
    rw [NonuniformPolyTime.toPPT_dist]
    refine hpure_zero ⟨inst, hrun.symm, ?_⟩
    rw [hdist, tvDist_comm]
    linarith [hR_no x hx]

/-! ### Lemma 18: Two-sided average-case reduction implies `SRE`, and `SRE ⊆ SZK` -/

/-- **Lemma 18**: If there is a two-sided average-case Karp reduction from `L` to any problem `L'`,
then `L ∈ SRE`. -/
theorem lemma18 {L L' : BitPromiseProblem} (hred : HasTwoSidedAverageCaseReduction L L') :
    InSRE L := by
  classical
  rcases hred with ⟨R, Y, N, hspec⟩
  refine ⟨R, N, Y, fun z => decide (z ∈ L'.yes), ?_⟩
  filter_upwards [hspec] with n ⟨hY_yes, hN_no, hR_no, hR_yes⟩
  refine ⟨fun x hx => ⟨hR_no x hx, ?_⟩, fun x hx => ⟨hR_yes x hx, ?_⟩⟩
  · have hset : {z | decide (z ∈ L'.yes) = true} = L'.yes := by ext z; simp
    rw [hset]
    have hN_yes : ((N.dist n).toOuterMeasure L'.yes).toReal ≤ 1 / 10 := by
      have hsub : L'.yes ⊆ L'.noᶜ := fun z hz hno => Set.disjoint_left.mp L'.disjoint hz hno
      exact (PMF.toOuterMeasure_toReal_mono (N.dist n) hsub).trans hN_no
    have htv := abs_toOuterMeasure_sub_le_tvDist (R.dist n x) (N.dist n) L'.yes
    linarith [(abs_le.mp htv).2, hR_no x hx]
  · have hset : {z | decide (z ∈ L'.yes) = false} = L'.yesᶜ := by ext z; simp
    rw [hset]
    have htv := abs_toOuterMeasure_sub_le_tvDist (R.dist n x) (Y.dist n) L'.yesᶜ
    linarith [(abs_le.mp htv).2, hR_yes x hx]

/-- `SRE ⊆ SZK` (Applebaum–Raykov): every promise problem admitting statistical randomized
encodings lies in `SZK`. -/
theorem inSZK_of_inSRE {L : BitPromiseProblem} (hsre : InSRE L) : InSZK L := by
  classical
  rcases hsre with ⟨E, S₀, _, D, hspec⟩
  obtain ⟨red, hred_spec⟩ := exists_sdCircuitPairReduction S₀ E
  -- Polarize `(1/2, 1/10)` at fixed parameter `k = 1` (`1/10 < (1/2)^2`) into `(3/4, 1/4) ⊆ SD`.
  obtain ⟨mPol, bPol, hmPol, -, -, hpol⟩ := SDInstance.exists_polarize
    (α := 1 / 2) (β := 1 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let lam1 : ℕ := mPol * (Nat.log 2 (1 + 1) + 1) - 1
  let ell1 : ℕ := 2 ^ (bPol * (Nat.log 2 (1 + 1) + 1))
  let pol1Raw (w : List Bool) : List Bool :=
    let dec := decSDCode.decode w
    let n := dec.1.1
    let m := dec.1.2
    let c₀ := dec.2.1
    let c₁ := dec.2.2
    let N' := 1 + 2 * (ell1 * (lam1 + (lam1 + 1) * n))
    let M' := 2 * (ell1 * ((lam1 + 1) * m))
    encPair (encPair encUnary encUnary) (encPair Boolean.encCode Boolean.encCode)
      ((N', M'), (polarizeCode n m lam1 ell1 1 false c₀ c₁,
        polarizeCode n m lam1 ell1 1 true c₀ c₁))
  have hpol1_pt : ComputableInPolyTime pol1Raw encBits encBits := by
    have hdec := decSDCode.computableInPolyTime
    have hn : ComputableInPolyTime (fun w => (decSDCode.decode w).1.1) encBits encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hdec)
    have hm : ComputableInPolyTime (fun w => (decSDCode.decode w).1.2) encBits encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hdec)
    have hc₀ : ComputableInPolyTime (fun w => (decSDCode.decode w).2.1) encBits Boolean.encCode :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec)
    have hc₁ : ComputableInPolyTime (fun w => (decSDCode.decode w).2.2) encBits Boolean.encCode :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec)
    have hN' : ComputableInPolyTime (fun w => 1 + 2 * (ell1 * (lam1 + (lam1 + 1) *
        (decSDCode.decode w).1.1))) encBits encUnary :=
      (ComputableInPolyTime.const 1).unary_add'
        ((ComputableInPolyTime.const 2).unary_mul'
          ((ComputableInPolyTime.const ell1).unary_mul'
            ((ComputableInPolyTime.const lam1).unary_add'
              ((ComputableInPolyTime.const (lam1 + 1)).unary_mul' hn))))
    have hM' : ComputableInPolyTime (fun w => 2 * (ell1 * ((lam1 + 1) *
        (decSDCode.decode w).1.2))) encBits encUnary :=
      (ComputableInPolyTime.const 2).unary_mul'
        ((ComputableInPolyTime.const ell1).unary_mul'
          ((ComputableInPolyTime.const (lam1 + 1)).unary_mul' hm))
    have hp0 := computableInPolyTime_polarizeCode false hn hm (.const lam1) (.const ell1)
      (.const 1) hc₀ hc₁
    have hp1 := computableInPolyTime_polarizeCode true hn hm (.const lam1) (.const ell1)
      (.const 1) hc₀ hc₁
    exact ComputableInPolyTime.of_enc_eq ((hN'.prod hM').prod (hp0.prod hp1)) fun _ => rfl
  have hpol1_eq : ∀ inst : SDInstance,
      pol1Raw (encSDInstance inst) = encSDInstance (inst.polarize lam1 ell1 1) := fun inst => by
    dsimp only [pol1Raw]
    rw [decSDCode_encSDInstance, encSDInstance_apply]
    simp only [SDInstance.polarize, polarizeCode_code, polarizeCircuit]
  -- Store 1 flag bit indicating whether `noSlice L n = ∅`, together with `red.advice n`.
  let decAdv := Decoder.pair Decoder.bool Decoder.bits
  let evalR : (ℕ × List Bool) × List Bool → List Bool := fun p =>
    let dec := decAdv.decode p.1.2
    if dec.1 then encSDInstance sdYesConst else pol1Raw (red.eval ((p.1.1, dec.2), p.2))
  have hevalR_pt : ComputableInPolyTime evalR
      (encPair (encPair encUnary encBits) encBits) encBits := by
    let e0 := encPair (encPair encUnary encBits) encBits
    have hdec : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => decAdv.decode p.1.2)
        e0 (encPair encBool encBits) :=
      decAdv.computableInPolyTime.comp
        ((ComputableInPolyTime.snd encUnary encBits).comp
          (ComputableInPolyTime.fst (encPair encUnary encBits) encBits))
    have hflag : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool =>
        (decAdv.decode p.1.2).1) e0 encBool := (ComputableInPolyTime.fst _ _).comp hdec
    have hadv : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool =>
        (decAdv.decode p.1.2).2) e0 encBits := (ComputableInPolyTime.snd _ _).comp hdec
    have hn : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) e0 encUnary :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hx : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) e0 encBits :=
      ComputableInPolyTime.snd _ _
    exact ComputableInPolyTime.ite' hflag (.const (encSDInstance sdYesConst))
      (hpol1_pt.comp (red.polyTime.comp ((hn.prod hadv).prod hx)))
  let advR (n : ℕ) : List Bool :=
    encPair encBool encBits (decide (noSlice L n = ∅), red.advice n)
  have hadvR_poly : PolynomiallyBounded (fun n => (advR n).length) := by
    have hlen : (fun n => (advR n).length) = fun n => 3 + (red.advice n).length := by
      funext n
      simp only [advR, length_encPair, encBits_apply]
      have hb : (encBool (decide (noSlice L n = ∅))).length = 1 := by
        cases decide (noSlice L n = ∅) <;> rfl
      omega
    rw [hlen]
    exact (PolynomiallyBounded.const 3).add red.advicePoly
  let R_szk : NonuniformPolyTime (List Bool) (List Bool) encBits encBits :=
    ⟨evalR, advR, hevalR_pt, hadvR_poly⟩
  refine ⟨R_szk.toPPT, ?_⟩
  filter_upwards [hspec] with n ⟨hno, hyes⟩
  have hpure_zero : ∀ {w : List Bool} {A : Set (List Bool)}, w ∈ A →
      ((PMF.pure w).toOuterMeasure Aᶜ).toReal ≤ 0 := fun {w A} hw => by
    rw [PMF.toOuterMeasure_pure_apply]
    have : w ∉ Aᶜ := fun h => h hw
    simp [this]
  by_cases hempty : noSlice L n = ∅
  · refine ⟨fun x _ => ?_, fun x hx => False.elim (by rw [hempty] at hx; exact hx)⟩
    rw [NonuniformPolyTime.toPPT_dist]
    have hrun : R_szk.run n x = encSDInstance sdYesConst := by
      simp only [R_szk, NonuniformPolyTime.run_eq_eval, evalR, advR, decAdv.decode_enc, hempty,
        decide_true,
        ↓reduceIte]
    rw [hrun]
    exact hpure_zero ⟨sdYesConst, rfl, by rw [sdYesConst_distance]; norm_num⟩
  · obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hempty
    have hS₀_true : ((S₀.dist n).toOuterMeasure {z | D z = true}).toReal ≤ 3 / 10 := by
      have htv := abs_toOuterMeasure_sub_le_tvDist (E.dist n x₀) (S₀.dist n) {z | D z = true}
      linarith [(abs_le.mp htv).1, (hno x₀ hx₀).1, (hno x₀ hx₀).2]
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨inst, hrun, hdist⟩ := hred_spec n x hx.2
      rw [NonuniformPolyTime.toPPT_dist]
      have hrun' : R_szk.run n x = encSDInstance (inst.polarize lam1 ell1 1) := by
        simp only [R_szk, NonuniformPolyTime.run_eq_eval, evalR, advR, decAdv.decode_enc, hempty,
          decide_false, Bool.false_eq_true, ↓reduceIte]
        change pol1Raw (red.run n x) = _
        rw [hrun, hpol1_eq]
      rw [hrun']
      have hge : 1 / 2 ≤ inst.distance := by
        rw [hdist]
        have hE_true : 4 / 5 ≤ ((E.dist n x).toOuterMeasure {z | D z = true}).toReal := by
          have hcomp := PMF.toOuterMeasure_toReal_add_compl (E.dist n x) {z | D z = true}
          have hc : {z | D z = true}ᶜ = {z | D z = false} := by ext z; cases D z <;> simp
          rw [hc] at hcomp
          linarith [(hyes x hx).2]
        have htv := abs_toOuterMeasure_sub_le_tvDist (S₀.dist n) (E.dist n x) {z | D z = true}
        linarith [(abs_le.mp htv).1]
      have hpol_ge := (hpol inst 1).1 hge
      refine hpure_zero ⟨inst.polarize lam1 ell1 1, rfl, ?_⟩
      change 2 / 3 < (inst.polarize (mPol * (Nat.log 2 (1 + 1) + 1) - 1)
        (2 ^ (bPol * (Nat.log 2 (1 + 1) + 1))) 1).distance
      linarith
    · obtain ⟨inst, hrun, hdist⟩ := hred_spec n x hx.2
      rw [NonuniformPolyTime.toPPT_dist]
      have hrun' : R_szk.run n x = encSDInstance (inst.polarize lam1 ell1 1) := by
        simp only [R_szk, NonuniformPolyTime.run_eq_eval, evalR, advR, decAdv.decode_enc, hempty,
          decide_false, Bool.false_eq_true, ↓reduceIte]
        change pol1Raw (red.run n x) = _
        rw [hrun, hpol1_eq]
      rw [hrun']
      have hle : inst.distance ≤ 1 / 10 := by
        rw [hdist, tvDist_comm]; exact (hno x hx).1
      have hpol_le := (hpol inst 1).2 hle
      refine hpure_zero ⟨inst.polarize lam1 ell1 1, rfl, ?_⟩
      change (inst.polarize (mPol * (Nat.log 2 (1 + 1) + 1) - 1)
        (2 ^ (bPol * (Nat.log 2 (1 + 1) + 1))) 1).distance < 1 / 3
      linarith

end Papers.lipics_itcs_2020_81
