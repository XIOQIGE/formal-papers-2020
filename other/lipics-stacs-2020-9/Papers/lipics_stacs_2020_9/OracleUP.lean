module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titus Dose and Christian Glaßer,
   "NP-Completeness, Proof Systems, and Disjoint NP-Pairs", lipics-stacs-2020-9, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.9. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2020_9.Defs
public import Papers.lipics_stacs_2020_9.ProofSystems
public import Papers.lipics_stacs_2020_9.OracleUPRackoff
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Section 4.1: Oracle With `P^O = UP^O` and No Complete Disjoint NP-Pairs (Theorem 11)

Constructs an oracle `O` relative to which:
1. `DisjNP^O` has no `≤_m^{pp,O}`-complete pairs (`¬HasCompleteDisjNPWithOracle O`),
2. `NP^O ∩ coNP^O` has no `≤_m^{p,O}`-complete sets (`¬HasCompleteNPInterCoNPWithOracle O`), and
3. `P^O = UP^O` (`PWithOracle O encBits = UPWithOracle O encBits`).

As a consequence (`theorem_11_pudlak_corollaries`), this answers Pudlák's open question:
relative to `O`, `UP^O` has `≤_m^{p,O}`-complete sets while `NP^O ∩ coNP^O` and `DisjNP^O` do not,
and no (P-)optimal proof systems exist.
-/

public section

namespace Papers.lipics_stacs_2020_9

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapePTM Probability

/-! ### Output length and monotonicity helpers for `OracleCandidate` / `NPCandidate` -/

theorem OracleCandidate.length_eval_le_clock (cand : OracleCandidate) (O : Set (List Bool))
    (x : List Bool) : (cand.eval O x).length ≤ cand.clock x.length := by
  classical
  have hsb := cand.2.2.1.spaceBound_replayConfig x
    (cand.2.2.1.oracleReplies (fun q => decide (q ∈ O)) (cand.clock x.length) x)
  have hout := hsb.output
  rw [MultiTapePTM.length_oracleReplies] at hout
  simpa [OracleCandidate.eval_eq, runOracleMachine_eq_replayOutput,
    MultiTapePTM.replayOutput] using hout

theorem OracleCandidate.clock_mono (cand : OracleCandidate) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    cand.clock n₁ ≤ cand.clock n₂ := by
  rw [OracleCandidate.clock_eq, OracleCandidate.clock_eq]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem NPCandidate.witnessLen_mono (nc : NPCandidate) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    nc.witnessLen n₁ ≤ nc.witnessLen n₂ := by
  rw [NPCandidate.witnessLen_eq, NPCandidate.witnessLen_eq]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem NPCandidate.stepBound_mono (nc : NPCandidate) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    nc.stepBound n₁ ≤ nc.stepBound n₂ := by
  rw [NPCandidate.stepBound_eq, NPCandidate.stepBound_eq]
  apply nc.1.clock_mono
  have hw := nc.witnessLen_mono h
  omega

/-- For any polynomial-time oracle function `F` and two `NP` candidates `M₁, M₂`, there is a
tower index `m` on track `t` (i.e. `(Nat.unpair m).1 = t`) with `tower m ≥ B` and double-counting
margin `< 2 ^ (tower m - 1)`. -/
private theorem exists_large_track_tower (t B : ℕ) (F : OracleCandidate) (M₁ M₂ : NPCandidate) :
    ∃ m : ℕ, (Nat.unpair m).1 = t ∧ B ≤ tower m ∧
      (F.clock (tower m) + M₁.stepBound (F.clock (tower m))) +
        (F.clock (tower m) + M₂.stepBound (F.clock (tower m))) < 2 ^ (tower m - 1) := by
  let pF : Polynomial ℕ := Polynomial.C F.2.2.2.1 * (Polynomial.X + 1) ^ F.2.2.2.2
  let mkP : NPCandidate → Polynomial ℕ := fun nc =>
    let pW : Polynomial ℕ := Polynomial.C nc.2.1 * (Polynomial.X + 1) ^ nc.2.2
    let pIn : Polynomial ℕ := 2 * Polynomial.X + 1 + pW
    Polynomial.C nc.1.2.2.2.1 * (pIn + 1) ^ nc.1.2.2.2.2
  let P : Polynomial ℕ := 2 * pF + (mkP M₁).comp pF + (mkP M₂).comp pF
  have hP : ∀ n : ℕ,
      (F.clock n + M₁.stepBound (F.clock n)) + (F.clock n + M₂.stepBound (F.clock n)) =
        P.eval n := by
    intro n
    simp only [P, pF, mkP, OracleCandidate.clock_eq, NPCandidate.stepBound_eq,
      NPCandidate.witnessLen_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat,
      Polynomial.eval_comp]
    ring
  let C : ℕ := P.sum (fun _ c => c)
  let D : ℕ := P.natDegree
  have hCD : ∀ n : ℕ, P.eval n ≤ C * (n + 1) ^ D := by
    intro n
    rw [Polynomial.eval_eq_sum]
    calc P.sum (fun e a => a * n ^ e)
        ≤ P.sum (fun _ a => a * (n + 1) ^ D) := by
          refine Finset.sum_le_sum fun e he => Nat.mul_le_mul_left _ ?_
          exact (Nat.pow_le_pow_left (Nat.le_succ n) e).trans
            (Nat.pow_le_pow_right (Nat.succ_pos n) (Polynomial.le_natDegree_of_mem_supp e he))
      _ = C * (n + 1) ^ D := (Finset.sum_mul P.support (fun e => P.coeff e) _).symm
  have hex : ∃ N : ℕ, ∀ n ≥ N, C * (n + 1) ^ D < 2 ^ (n - 1) := by
    have hlim : Filter.Tendsto
        (fun n : ℕ => ((C * (n + 1) ^ D : ℕ) : ℝ) / ((2 ^ (n - 1) : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℝ) ^ D) / (2 : ℝ) ^ (n + 1))
          Filter.atTop (nhds 0) := by
        have h0 := tendsto_pow_const_div_const_pow_of_one_lt D (show (1 : ℝ) < 2 by norm_num)
        simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
          h0.comp (Filter.tendsto_add_atTop_nat 1)
      have h2 : Filter.Tendsto
          (fun n : ℕ => (4 * (C : ℝ)) * (((n + 1 : ℝ) ^ D) / (2 : ℝ) ^ (n + 1)))
          Filter.atTop (nhds 0) := by
        simpa using h1.const_mul (4 * (C : ℝ))
      refine h2.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hpow : (2 : ℝ) ^ (n + 1) = 4 * (2 : ℝ) ^ (n - 1) := by
        have : n + 1 = (n - 1) + 2 := by omega
        rw [this, pow_add]; ring
      rw [hpow]
      push_cast
      ring
    have hev := (tendsto_order.mp hlim).2 1 (by norm_num)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨max N 1, fun n hn => ?_⟩
    have hlt := hN n (le_trans (le_max_left _ _) hn)
    have hpos : (0 : ℝ) < ((2 ^ (n - 1) : ℕ) : ℝ) := by positivity
    rw [div_lt_one hpos] at hlt
    exact_mod_cast hlt
  obtain ⟨N, hN⟩ := hex
  let m := Nat.pair t (max B N)
  refine ⟨m, congrArg Prod.fst (Nat.unpair_pair t (max B N)), ?_, ?_⟩
  · have h1 : max B N ≤ m := Nat.right_le_pair t (max B N)
    have h2 : m < tower m := lt_tower m
    omega
  · have h1 : max B N ≤ m := Nat.right_le_pair t (max B N)
    have h2 : m < tower m := lt_tower m
    rw [hP]
    exact lt_of_le_of_lt (hCD (tower m)) (hN (tower m) (by omega))

/-! ### Track languages `A_track` and `B_track` in `NP^O ∩ coNP^O` -/

/-- Boolean test for whether `x` is a unary all-false word whose length lies on tower track `t`
at or above threshold `b0`. -/
@[expose] def trackTest (t b0 : ℕ) (x : List Bool) : Bool :=
  x.all (!·) && isTowerOnTrack t b0 x.length

theorem trackTest_eq (t b0 : ℕ) (x : List Bool) :
    trackTest t b0 x = (x.all (!·) && isTowerOnTrack t b0 x.length) := rfl

private theorem trackTest_eq_true_iff (t b0 : ℕ) (x : List Bool) :
    trackTest t b0 x = true ↔
      x = List.replicate x.length false ∧ isTowerOnTrack t b0 x.length = true := by
  simp only [trackTest, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨hall, ht⟩
    exact ⟨List.eq_replicate_iff.mpr ⟨rfl, hall⟩, ht⟩
  · rintro ⟨hx, ht⟩
    refine ⟨fun b hb => ?_, ht⟩
    rw [hx] at hb
    exact List.eq_of_mem_replicate hb

private theorem computableInPolyTime_trackTest (t b0 : ℕ) :
    ComputableInPolyTime (trackTest t b0) encBits encBool := by
  have hall : ComputableInPolyTime (fun x : List Bool => x.all (!·)) encBits encBool :=
    ComputableInPolyTime.bitsAllWithInput (list := id) (test := fun _ b => !b)
      ComputableInPolyTime.id' (by fun_prop)
  have htw : ComputableInPolyTime (fun x : List Bool => isTowerOnTrack t b0 x.length)
      encBits encBool :=
    (computableInPolyTime_isTowerOnTrack t b0).comp ComputableInPolyTime.length_bits
  exact (ComputableInPolyTime.bool_and.comp (hall.prod htw)).of_enc_eq fun _ => rfl

private theorem oracle_mem_snd (O : Set (List Bool)) [DecidablePred (· ∈ O)] :
    ComputableInPolyTimeWithOracle O
      (fun xu : List Bool × List Bool => decide (xu.2 ∈ O))
      (encPair encBits encBits) encBool := by
  let prog : List Bool × List Bool → WordQueryComp Unit Bool := fun xu =>
    (fun r => decide (r = [true])) <$> (List.take 1 <$> OracleComp.query ((), xu.2))
  refine ⟨prog, ?_, fun xu => ?_⟩
  · have hq : IsOraclePPTOn (encPair encBits encBits) encBits
        (fun xu : List Bool × List Bool =>
          List.take 1 <$> ProbOracleComp.query
            (spec := fun _ : Unit × List Bool => List Bool) ((), xu.2)) :=
      IsOraclePPTOn.query_take () (.snd encBits encBits) (.const 1)
    have hres := hq.map (f := fun r : List Bool => decide (r = [true])) (by fun_prop)
    have heq : (fun xu => OracleComp.interpret ProbOracleComp.query (prog xu)) =
        (fun xu => (fun r : List Bool => decide (r = [true])) <$>
          (List.take 1 <$> ProbOracleComp.query
            (spec := fun _ : Unit × List Bool => List Bool) ((), xu.2))) := by
      funext xu
      simp [prog, OracleComp.interpret_map, OracleComp.interpret_query]
    rw [heq]
    exact hres
  · change decide (List.take 1 (languageOracle O ((), xu.2)) = [true]) = decide (xu.2 ∈ O)
    rw [languageOracle_apply]
    by_cases h : xu.2 ∈ O <;> simp [h]

private theorem oracle_bool_or {α : Type} {enc : α ↪ List Bool} {O : Set (List Bool)}
    {f g : α → Bool}
    (hf : ComputableInPolyTimeWithOracle O f enc encBool)
    (hg : ComputableInPolyTimeWithOracle O g enc encBool) :
    ComputableInPolyTimeWithOracle O (fun a => f a || g a) enc encBool := by
  obtain ⟨prog, hprog, hspec⟩ :=
    oracle_bool_not (oracle_bool_and (oracle_bool_not hf) (oracle_bool_not hg))
  exact ⟨prog, hprog, fun a => by rw [hspec]; dsimp only; cases f a <;> cases g a <;> rfl⟩

/-- First half of the diagonalizing disjoint NP-pair on track `t` above threshold `b0`: unary words
whose length has a `false`-prefixed witness in `O`. -/
@[expose] def A_track (t b0 : ℕ) (O : Set (List Bool)) : Set (List Bool) :=
  {x | trackTest t b0 x = true ∧ ∃ u, u.length = x.length ∧ u.head? = some false ∧ u ∈ O}

/-- Second half of the diagonalizing disjoint NP-pair on track `t` above threshold `b0`: unary words
whose length has a `true`-prefixed witness in `O`. -/
@[expose] def B_track (t b0 : ℕ) (O : Set (List Bool)) : Set (List Bool) :=
  {x | trackTest t b0 x = true ∧ ∃ u, u.length = x.length ∧ u.head? = some true ∧ u ∈ O}

private theorem trackLang_mem_NPWithOracle (t b0 : ℕ) (b : Bool) (O : Set (List Bool)) :
    {x : List Bool | trackTest t b0 x = true ∧
      ∃ u, u.length = x.length ∧ u.head? = some b ∧ u ∈ O} ∈ NPWithOracle O encBits := by
  classical
  let V : List Bool × List Bool → Bool := fun xu =>
    trackTest t b0 xu.1 && (xu.2.head? == some b) && decide (xu.2 ∈ O)
  have hV : ComputableInPolyTimeWithOracle O V (encPair encBits encBits) encBool := by
    have h1 : ComputableInPolyTimeWithOracle O
        (fun xu : List Bool × List Bool => trackTest t b0 xu.1 && (xu.2.head? == some b))
        (encPair encBits encBits) encBool := by
      have ht :=
        (computableInPolyTime_trackTest t b0).comp (ComputableInPolyTime.fst encBits encBits)
      have hh : ComputableInPolyTime
          (fun xu : List Bool × List Bool => xu.2.head? == some b)
          (encPair encBits encBits) encBool := by
        have hlen : ComputableInPolyTime
            (fun xu : List Bool × List Bool => decide (0 < xu.2.length))
            (encPair encBits encBits) encBool :=
          ComputableInPolyTime.unary_lt.comp
            ((ComputableInPolyTime.const 0).prod
              (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encBits encBits)))
        have hhd : ComputableInPolyTime
            (fun xu : List Bool × List Bool => xu.2.headD (!b) == b)
            (encPair encBits encBits) encBool := by fun_prop
        refine (ComputableInPolyTime.bool_and.comp (hlen.prod hhd)).of_enc_eq fun xu => ?_
        rcases xu with ⟨x, u⟩
        congr 1
        cases u with
        | nil => simp
        | cons c cs => cases b <;> cases c <;> simp
      exact (ComputableInPolyTime.bool_and.comp (ht.prod hh)).computableInPolyTimeWithOracle O
    exact oracle_bool_and h1 (oracle_mem_snd O)
  refine ⟨Polynomial.X, V, hV, fun x => ?_⟩
  simp only [Set.mem_ofPred_eq, Polynomial.eval_X, encBits_apply, V, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨ht, u, hlen, hhd, huO⟩
    exact ⟨u, hlen, ⟨ht, hhd⟩, huO⟩
  · rintro ⟨u, hlen, ⟨ht, hhd⟩, huO⟩
    exact ⟨ht, u, hlen, hhd, huO⟩

theorem A_track_mem_NPWithOracle (t b0 : ℕ) (O : Set (List Bool)) :
    A_track t b0 O ∈ NPWithOracle O encBits :=
  trackLang_mem_NPWithOracle t b0 false O

theorem B_track_mem_NPWithOracle (t b0 : ℕ) (O : Set (List Bool)) :
    B_track t b0 O ∈ NPWithOracle O encBits :=
  trackLang_mem_NPWithOracle t b0 true O

theorem A_track_mem_coNPWithOracle {t b0 : ℕ} {O : Set (List Bool)}
    (hnonempty : ∀ n, isTowerOnTrack t b0 n = true → ∃ u ∈ O, u.length = n)
    (hunif : ∀ n, isTowerOnTrack t b0 n = true →
      ∀ u v, u.length = n → v.length = n → u ∈ O → v ∈ O → u.head? = v.head?) :
    A_track t b0 O ∈ coNPWithOracle O encBits := by
  classical
  rw [mem_coNPWithOracle]
  let V : List Bool × List Bool → Bool := fun xu =>
    !(trackTest t b0 xu.1) || ((xu.2.head? == some true) && decide (xu.2 ∈ O))
  have hV : ComputableInPolyTimeWithOracle O V (encPair encBits encBits) encBool := by
    have h1 : ComputableInPolyTimeWithOracle O
        (fun xu : List Bool × List Bool => !(trackTest t b0 xu.1))
        (encPair encBits encBits) encBool :=
      (ComputableInPolyTime.bool_not.comp
        ((computableInPolyTime_trackTest t b0).comp
          (ComputableInPolyTime.fst encBits encBits))).computableInPolyTimeWithOracle O
    have h2 : ComputableInPolyTimeWithOracle O
        (fun xu : List Bool × List Bool => (xu.2.head? == some true) && decide (xu.2 ∈ O))
        (encPair encBits encBits) encBool := by
      have hh : ComputableInPolyTime
          (fun xu : List Bool × List Bool => xu.2.head? == some true)
          (encPair encBits encBits) encBool := by
        have hlen : ComputableInPolyTime
            (fun xu : List Bool × List Bool => decide (0 < xu.2.length))
            (encPair encBits encBits) encBool :=
          ComputableInPolyTime.unary_lt.comp
            ((ComputableInPolyTime.const 0).prod
              (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encBits encBits)))
        have hhd : ComputableInPolyTime
            (fun xu : List Bool × List Bool => xu.2.headD false == true)
            (encPair encBits encBits) encBool := by fun_prop
        refine (ComputableInPolyTime.bool_and.comp (hlen.prod hhd)).of_enc_eq fun xu => ?_
        rcases xu with ⟨x, u⟩
        congr 1
        cases u with
        | nil => simp
        | cons c cs => cases c <;> simp
      exact oracle_bool_and (hh.computableInPolyTimeWithOracle O) (oracle_mem_snd O)
    exact oracle_bool_or h1 h2
  refine ⟨Polynomial.X, V, hV, fun x => ?_⟩
  simp only [Set.mem_compl_iff, A_track, Set.mem_ofPred_eq, Polynomial.eval_X, encBits_apply, V,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro hnot
    by_cases ht : trackTest t b0 x = true
    · have htw : isTowerOnTrack t b0 x.length = true := (trackTest_eq_true_iff t b0 x).mp ht |>.2
      obtain ⟨u, huO, huLen⟩ := hnonempty x.length htw
      obtain ⟨m, _, htm, _⟩ := (isTowerOnTrack_eq_true_iff t b0 x.length).mp htw
      have hpos : 0 < u.length := by rw [huLen, ← htm]; exact tower_pos m
      cases hu : u with
      | nil => rw [hu] at hpos; simp at hpos
      | cons b rest =>
        cases b
        · exfalso
          exact hnot ⟨ht, u, huLen, by simp [hu], huO⟩
        · exact ⟨u, huLen, Or.inr ⟨by simp [hu], huO⟩⟩
    · have hbf : trackTest t b0 x = false := by cases h : trackTest t b0 x <;> simp_all
      exact ⟨List.replicate x.length false, List.length_replicate, Or.inl hbf⟩
  · rintro ⟨u, huLen, hf | ⟨huH, huO⟩⟩ ⟨ht, v, hvLen, hvH, hvO⟩
    · rw [ht] at hf; exact Bool.noConfusion hf
    · have htw : isTowerOnTrack t b0 x.length = true := (trackTest_eq_true_iff t b0 x).mp ht |>.2
      have heq := hunif x.length htw u v huLen hvLen huO hvO
      rw [huH, hvH] at heq
      simp at heq

theorem disjoint_A_track_B_track {t b0 : ℕ} {O : Set (List Bool)}
    (hunif : ∀ n, isTowerOnTrack t b0 n = true →
      ∀ u v, u.length = n → v.length = n → u ∈ O → v ∈ O → u.head? = v.head?) :
    Disjoint (A_track t b0 O) (B_track t b0 O) := by
  rw [Set.disjoint_left]
  rintro x ⟨ht, u, huLen, huH, huO⟩ ⟨_, v, hvLen, hvH, hvO⟩
  have htw : isTowerOnTrack t b0 x.length = true := (trackTest_eq_true_iff t b0 x).mp ht |>.2
  have heq := hunif x.length htw u v huLen hvLen huO hvO
  rw [huH, hvH] at heq
  simp at heq

/-! ### Stage construction for Theorem 11 -/

private structure UPStageState where
  bound : ℕ
  frozen : Set (List Bool)
  protectedTracks : Finset (ℕ × ℕ)

private def ValidExt (st : UPStageState) (D : Set (List Bool)) : Prop :=
  (∀ w, w.length % 2 = 1 → (w ∈ D ↔ w ∈ oddPSPACE)) ∧
  (∀ w ∈ D, w.length % 2 = 0 → ∃ m, w.length = tower m) ∧
  (∀ w, w.length < st.bound → (w ∈ D ↔ w ∈ st.frozen)) ∧
  (∀ tb ∈ st.protectedTracks, ∀ m, isTowerOnTrack tb.1 tb.2 (tower m) = true →
    (∃ w ∈ D, w.length = tower m) ∧
    (∀ u v, u.length = tower m → v.length = tower m → u ∈ D → v ∈ D → u.head? = v.head?))

private def defaultExt (st : UPStageState) : Set (List Bool) :=
  {w | if w.length < st.bound then w ∈ st.frozen
       else if w.length % 2 = 1 then w ∈ oddPSPACE
       else (∃ m, w.length = tower m) ∧ w = List.replicate w.length false}

private theorem validExt_defaultExt {st : UPStageState} (h : ∃ D, ValidExt st D) :
    ValidExt st (defaultExt st) := by
  obtain ⟨D, hDodd, hDeven, hDfroz, hDprot⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hodd
    simp only [defaultExt, Set.mem_ofPred_eq]
    split_ifs with hlt
    · exact (hDfroz w hlt).symm.trans (hDodd w hodd)
    · rfl
  · intro w hw heven
    simp only [defaultExt, Set.mem_ofPred_eq] at hw
    split_ifs at hw with hlt hodd
    · exact hDeven w ((hDfroz w hlt).mpr hw) heven
    · omega
    · exact hw.1
  · intro w hlt
    simp only [defaultExt, Set.mem_ofPred_eq, hlt, ↓reduceIte]
  · intro tb htb m htrack
    by_cases hlt : tower m < st.bound
    · obtain ⟨⟨w0, hw0D, hw0Len⟩, hunif⟩ := hDprot tb htb m htrack
      refine ⟨⟨w0, ?_, hw0Len⟩, ?_⟩
      · simp only [defaultExt, Set.mem_ofPred_eq, hw0Len, hlt, ↓reduceIte]
        exact (hDfroz w0 (hw0Len ▸ hlt)).mp hw0D
      · intro u v hu hv huD hvD
        simp only [defaultExt, Set.mem_ofPred_eq, hu, hlt, ↓reduceIte] at huD
        simp only [defaultExt, Set.mem_ofPred_eq, hv, hlt, ↓reduceIte] at hvD
        exact hunif u v hu hv ((hDfroz u (hu ▸ hlt)).mpr huD) ((hDfroz v (hv ▸ hlt)).mpr hvD)
    · have hnotOdd : ¬(tower m) % 2 = 1 := by have := even_tower m; omega
      refine ⟨⟨List.replicate (tower m) false, ?_, List.length_replicate⟩, ?_⟩
      · simp only [defaultExt, Set.mem_ofPred_eq, List.length_replicate, hlt, hnotOdd, ↓reduceIte]
        exact ⟨⟨m, rfl⟩, trivial⟩
      · intro u v hu hv huD hvD
        simp only [defaultExt, Set.mem_ofPred_eq, hu, hlt, hnotOdd, ↓reduceIte] at huD
        simp only [defaultExt, Set.mem_ofPred_eq, hv, hlt, hnotOdd, ↓reduceIte] at hvD
        rw [huD.2, hvD.2]

private theorem validExt_insert_protected {st : UPStageState} (t : ℕ)
    (h : ∃ D, ValidExt st D) :
    ValidExt { st with protectedTracks := insert (t, st.bound) st.protectedTracks }
      (defaultExt st) := by
  have hbase := validExt_defaultExt h
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, ?_⟩
  intro tb htb m htrack
  simp only [Finset.mem_insert] at htb
  rcases htb with rfl | htb'
  · obtain ⟨m', hb0, htm, _⟩ := (isTowerOnTrack_eq_true_iff t st.bound (tower m)).mp htrack
    have hnotLt : ¬tower m < st.bound := by omega
    have hnotOdd : ¬(tower m) % 2 = 1 := by have := even_tower m; omega
    refine ⟨⟨List.replicate (tower m) false, ?_, List.length_replicate⟩, ?_⟩
    · simp only [defaultExt, Set.mem_ofPred_eq, List.length_replicate, hnotLt, hnotOdd, ↓reduceIte]
      exact ⟨⟨m, rfl⟩, trivial⟩
    · intro u v hu hv huD hvD
      simp only [defaultExt, Set.mem_ofPred_eq, hu, hnotLt, hnotOdd, ↓reduceIte] at huD
      simp only [defaultExt, Set.mem_ofPred_eq, hv, hnotLt, hnotOdd, ↓reduceIte] at hvD
      rw [huD.2, hvD.2]
  · exact hbase.2.2.2 tb htb' m htrack

private theorem validExt_freeze {st : UPStageState} {D : Set (List Bool)} {B : ℕ}
    (hD : ValidExt st D) (_hB : st.bound ≤ B) :
    ValidExt { bound := B, frozen := D, protectedTracks := st.protectedTracks } D :=
  ⟨hD.1, hD.2.1, fun _ _ => Iff.rfl, hD.2.2.2⟩

private theorem validExt_of_le_state {st₁ st₂ : UPStageState} {D : Set (List Bool)}
    (hb : st₁.bound ≤ st₂.bound)
    (hf : ∀ w, w.length < st₁.bound → (w ∈ st₂.frozen ↔ w ∈ st₁.frozen))
    (hp : st₁.protectedTracks ⊆ st₂.protectedTracks)
    (hD : ValidExt st₂ D) : ValidExt st₁ D :=
  ⟨hD.1, hD.2.1, fun w hw => (hD.2.2.1 w (lt_of_lt_of_le hw hb)).trans (hf w hw),
    fun tb htb => hD.2.2.2 tb (hp htb)⟩

private def initState : UPStageState :=
  { bound := 0, frozen := ∅, protectedTracks := ∅ }

private theorem validExt_initState : ∃ D, ValidExt initState D :=
  ⟨{w | w.length % 2 = 1 ∧ w ∈ oddPSPACE},
    fun w hodd => by simp [hodd],
    fun w hw heven => by simp at hw; omega,
    fun w hw => by simp [initState] at hw,
    fun tb htb => by simp [initState] at htb⟩

/-- State transition at stage `s`, given the history `hist : Fin (s + 1) → UPStageState`. -/
private noncomputable def upStageStep (s : ℕ) (hist : Fin (s + 1) → UPStageState) :
    UPStageState := by
  classical
  let st := hist ⟨s, Nat.lt_succ_self s⟩
  exact if s % 3 = 0 then
    let k := s / 3
    let i := (Nat.unpair k).1
    let j := (Nat.unpair k).2
    let Mi := enumNPCandidate i
    let Mj := enumNPCandidate j
    if hV1 : ∃ D, ValidExt st D ∧ ∃ x, x ∈ Mi.lang D ∧ x ∈ Mj.lang D then
      let D := Classical.choose hV1
      let x := Classical.choose (Classical.choose_spec hV1).2
      let newB := max st.bound (max (Mi.stepBound x.length) (Mj.stepBound x.length) + 1)
      { bound := newB, frozen := D, protectedTracks := st.protectedTracks }
    else
      { bound := st.bound, frozen := st.frozen,
        protectedTracks := insert (k, st.bound) st.protectedTracks }
  else if s % 3 = 1 then
    let k := s / 3
    let Mk := enumNPCandidate k
    if hV3 : ∃ D, ValidExt st D ∧ ∃ x w₁ w₂,
        Mk.accepts D x w₁ ∧ Mk.accepts D x w₂ ∧ w₁ ≠ w₂ then
      let D := Classical.choose hV3
      let x := Classical.choose (Classical.choose_spec hV3).2
      let newB := max st.bound (Mk.stepBound x.length + 1)
      { bound := newB, frozen := D, protectedTracks := st.protectedTracks }
    else
      st
  else
    let k := s / 3
    let ij := (Nat.unpair k).1
    let r := (Nat.unpair k).2
    let i := (Nat.unpair ij).1
    let j := (Nat.unpair ij).2
    let Mi := enumNPCandidate i
    let Mj := enumNPCandidate j
    let Fr := enumOracleCandidate r
    have hij_lt : 3 * ij < s + 1 := by
      have := Nat.unpair_left_le k
      omega
    let st0 := hist ⟨3 * ij, hij_lt⟩
    let b0 := st0.bound
    if (ij, b0) ∈ st.protectedTracks then
      let hm := exists_large_track_tower ij st.bound Fr Mi Mj
      let m := Classical.choose hm
      let x := List.replicate (tower m) false
      let cF := Fr.clock (tower m)
      let ci := Mi.stepBound cF
      let cj := Mj.stepBound cF
      let Dbase : Set (List Bool) := {w | w ∈ defaultExt st ∧ w.length ≠ tower m}
      if hFailA : ∃ u : List Bool, u.length = tower m ∧ u.head? = some false ∧
          Fr.eval (insert u Dbase) x ∉ Mi.lang (insert u Dbase) then
        let u := Classical.choose hFailA
        let newB := max (tower m + 1) (max (cF + 1) (ci + 1))
        { bound := max st.bound newB, frozen := insert u Dbase,
          protectedTracks := st.protectedTracks }
      else if hFailB : ∃ v : List Bool, v.length = tower m ∧ v.head? = some true ∧
          Fr.eval (insert v Dbase) x ∉ Mj.lang (insert v Dbase) then
        let v := Classical.choose hFailB
        let newB := max (tower m + 1) (max (cF + 1) (cj + 1))
        { bound := max st.bound newB, frozen := insert v Dbase,
          protectedTracks := st.protectedTracks }
      else
        st
    else
      st

private noncomputable def upStageSeq : ℕ → UPStageState
  | 0 => initState
  | n + 1 => upStageStep n (fun i => upStageSeq i.1)

private theorem upStageSeq_zero : upStageSeq 0 = initState := by rw [upStageSeq]

private theorem upStageSeq_succ (n : ℕ) :
    upStageSeq (n + 1) = upStageStep n (fun i => upStageSeq i.1) := by rw [upStageSeq]

/-- Joint invariant maintained along `upStageSeq`:
1. `∃ D, ValidExt (upStageSeq s) D`,
2. Monotonicity of `bound`, `frozen` agreement on `< bound`, and `protectedTracks`,
3. Every `(t, b) ∈ (upStageSeq s).protectedTracks` satisfies `3 * t < s` (so track `t` is
   only ever protected at stage `3 * t`!). -/
private theorem upStageSeq_inv : ∀ s : ℕ,
    (∃ D, ValidExt (upStageSeq s) D) ∧
    (∀ t b, (t, b) ∈ (upStageSeq s).protectedTracks → 3 * t < s) ∧
    (∀ s₁ ≤ s,
      (upStageSeq s₁).bound ≤ (upStageSeq s).bound ∧
      (∀ w, w.length < (upStageSeq s₁).bound →
        (w ∈ (upStageSeq s).frozen ↔ w ∈ (upStageSeq s₁).frozen)) ∧
      (upStageSeq s₁).protectedTracks ⊆ (upStageSeq s).protectedTracks) := by
  intro s
  induction s with
  | zero =>
    refine ⟨by rw [upStageSeq_zero]; exact validExt_initState, ?_, ?_⟩
    · intro t b htb; rw [upStageSeq_zero] at htb; simp [initState] at htb
    · intro s₁ hs₁
      obtain rfl : s₁ = 0 := by omega
      exact ⟨le_rfl, fun _ _ => Iff.rfl, Finset.Subset.refl _⟩
  | succ n ih =>
    obtain ⟨hValid_n, hTrack_n, hMono_n⟩ := ih
    suffices hstep :
        (∃ D, ValidExt (upStageSeq (n + 1)) D) ∧
        (∀ t b, (t, b) ∈ (upStageSeq (n + 1)).protectedTracks → 3 * t < n + 1) ∧
        ((upStageSeq n).bound ≤ (upStageSeq (n + 1)).bound ∧
         (∀ w, w.length < (upStageSeq n).bound →
           (w ∈ (upStageSeq (n + 1)).frozen ↔ w ∈ (upStageSeq n).frozen)) ∧
         (upStageSeq n).protectedTracks ⊆ (upStageSeq (n + 1)).protectedTracks) by
      refine ⟨hstep.1, hstep.2.1, fun s₁ hs₁ => ?_⟩
      rcases eq_or_lt_of_le hs₁ with rfl | hlt
      · exact ⟨le_rfl, fun _ _ => Iff.rfl, Finset.Subset.refl _⟩
      · obtain ⟨hb1, hf1, hp1⟩ := hMono_n s₁ (by omega)
        obtain ⟨hb2, hf2, hp2⟩ := hstep.2.2
        exact ⟨hb1.trans hb2, fun w hw => (hf2 w (lt_of_lt_of_le hw hb1)).trans (hf1 w hw),
          hp1.trans hp2⟩
    rw [upStageSeq_succ]
    unfold upStageStep
    dsimp only
    by_cases h0 : n % 3 = 0
    · simp only [h0, ↓reduceIte]
      by_cases hV1 : ∃ D, ValidExt (upStageSeq n) D ∧
          ∃ x, x ∈ (enumNPCandidate (Nat.unpair (n / 3)).1).lang D ∧
            x ∈ (enumNPCandidate (Nat.unpair (n / 3)).2).lang D
      · simp only [hV1, ↓reduceDIte]
        have hD : ValidExt (upStageSeq n) (Classical.choose hV1) := (Classical.choose_spec hV1).1
        refine ⟨⟨Classical.choose hV1, validExt_freeze hD (le_max_left _ _)⟩,
          fun t b htb => lt_trans (hTrack_n t b htb) (Nat.lt_succ_self n),
          ⟨le_max_left _ _, fun w hw => hD.2.2.1 w hw, Finset.Subset.refl _⟩⟩
      · simp only [hV1, ↓reduceDIte]
        refine ⟨⟨defaultExt (upStageSeq n), validExt_insert_protected (n / 3) hValid_n⟩, ?_,
          ⟨le_rfl, fun _ _ => trivial, Finset.subset_insert _ _⟩⟩
        intro t b htb
        simp only [Finset.mem_insert, Prod.mk.injEq] at htb
        rcases htb with ⟨rfl, rfl⟩ | htb'
        · omega
        · exact lt_trans (hTrack_n t b htb') (Nat.lt_succ_self n)
    · simp only [h0, ↓reduceIte]
      by_cases h1 : n % 3 = 1
      · simp only [h1, ↓reduceIte]
        by_cases hV3 : ∃ D, ValidExt (upStageSeq n) D ∧
            ∃ x w₁ w₂, (enumNPCandidate (n / 3)).accepts D x w₁ ∧
              (enumNPCandidate (n / 3)).accepts D x w₂ ∧ w₁ ≠ w₂
        · simp only [hV3, ↓reduceDIte]
          have hD : ValidExt (upStageSeq n) (Classical.choose hV3) := (Classical.choose_spec hV3).1
          refine ⟨⟨Classical.choose hV3, validExt_freeze hD (le_max_left _ _)⟩,
            fun t b htb => lt_trans (hTrack_n t b htb) (Nat.lt_succ_self n),
            ⟨le_max_left _ _, fun w hw => hD.2.2.1 w hw, Finset.Subset.refl _⟩⟩
        · simp only [hV3, ↓reduceDIte]
          exact ⟨hValid_n, fun t b htb => lt_trans (hTrack_n t b htb) (Nat.lt_succ_self n),
            ⟨le_rfl, fun _ _ => trivial, Finset.Subset.refl _⟩⟩
      · simp only [h1, ↓reduceIte]
        by_cases hprot :
            ((Nat.unpair (n / 3)).1, (upStageSeq (3 * (Nat.unpair (n / 3)).1)).bound) ∈
              (upStageSeq n).protectedTracks
        · simp only [hprot, ↓reduceIte]
          set k := n / 3
          set ij := (Nat.unpair k).1
          set r := (Nat.unpair k).2
          set Mi := enumNPCandidate (Nat.unpair ij).1
          set Mj := enumNPCandidate (Nat.unpair ij).2
          set Fr := enumOracleCandidate r
          set m := Classical.choose (exists_large_track_tower ij (upStageSeq n).bound Fr Mi Mj)
          have hmSpec :=
            Classical.choose_spec (exists_large_track_tower ij (upStageSeq n).bound Fr Mi Mj)
          set x := List.replicate (tower m) false
          set Dbase : Set (List Bool) := {w | w ∈ defaultExt (upStageSeq n) ∧ w.length ≠ tower m}
          have hInsValid : ∀ u : List Bool, u.length = tower m →
              ValidExt (upStageSeq n) (insert u Dbase) := by
            intro u huLen
            have hdef := validExt_defaultExt hValid_n
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro w hodd
              have hne : w.length ≠ tower m := by have := even_tower m; omega
              have hwu : w ≠ u := fun h => hne (h ▸ huLen)
              simp only [Set.mem_insert_iff, hwu, false_or, Dbase, Set.mem_ofPred_eq]
              exact ⟨fun h => (hdef.1 w hodd).mp h.1, fun h => ⟨(hdef.1 w hodd).mpr h, hne⟩⟩
            · intro w hw heven
              rcases Set.mem_insert_iff.mp hw with rfl | hw'
              · exact ⟨m, huLen⟩
              · exact hdef.2.1 w hw'.1 heven
            · intro w hwlt
              have hne : w.length ≠ tower m := ne_of_lt (lt_of_lt_of_le hwlt hmSpec.2.1)
              have hwu : w ≠ u := fun h => hne (h ▸ huLen)
              simp only [Set.mem_insert_iff, hwu, false_or, Dbase, Set.mem_ofPred_eq]
              exact ⟨fun h => (hdef.2.2.1 w hwlt).mp h.1, fun h => ⟨(hdef.2.2.1 w hwlt).mpr h, hne⟩⟩
            · intro tb htb m' htrack
              by_cases hmeq : m' = m
              · subst hmeq
                refine ⟨⟨u, Set.mem_insert u Dbase, huLen⟩, ?_⟩
                intro a b ha hb haD hbD
                have haEq : a = u := by
                  rcases Set.mem_insert_iff.mp haD with rfl | ha'
                  · rfl
                  · exact absurd ha ha'.2
                have hbEq : b = u := by
                  rcases Set.mem_insert_iff.mp hbD with rfl | hb'
                  · rfl
                  · exact absurd hb hb'.2
                rw [haEq, hbEq]
              · have hne : tower m' ≠ tower m := fun h => hmeq (tower_strictMono.injective h)
                obtain ⟨⟨w0, hw0, hw0Len⟩, hunif⟩ := hdef.2.2.2 tb htb m' htrack
                refine ⟨⟨w0, Set.mem_insert_of_mem u ⟨hw0, hw0Len ▸ hne⟩, hw0Len⟩, ?_⟩
                intro a b ha hb haD hbD
                have ha' : a ∈ defaultExt (upStageSeq n) := by
                  rcases Set.mem_insert_iff.mp haD with rfl | h'
                  · exact absurd (huLen.symm.trans ha) hne.symm
                  · exact h'.1
                have hb' : b ∈ defaultExt (upStageSeq n) := by
                  rcases Set.mem_insert_iff.mp hbD with rfl | h'
                  · exact absurd (huLen.symm.trans hb) hne.symm
                  · exact h'.1
                exact hunif a b ha hb ha' hb'
          split_ifs with hFailA hFailB
          · have hDu := hInsValid (Classical.choose hFailA) (Classical.choose_spec hFailA).1
            refine ⟨⟨insert (Classical.choose hFailA) Dbase, validExt_freeze hDu (le_max_left _ _)⟩,
              fun t b htb => lt_trans (hTrack_n t b htb) (Nat.lt_succ_self n),
              ⟨le_max_left _ _, fun w hw => hDu.2.2.1 w hw, Finset.Subset.refl _⟩⟩
          · have hDv := hInsValid (Classical.choose hFailB) (Classical.choose_spec hFailB).1
            refine ⟨⟨insert (Classical.choose hFailB) Dbase,
              validExt_freeze hDv (le_max_left _ _)⟩,
              fun t b htb => lt_trans (hTrack_n t b htb) (Nat.lt_succ_self n),
              ⟨le_max_left _ _, fun w hw => hDv.2.2.1 w hw, Finset.Subset.refl _⟩⟩
          · exact ⟨hValid_n, fun t b htb => lt_trans (hTrack_n t b htb) (Nat.lt_succ_self n),
              ⟨le_rfl, fun _ _ => Iff.rfl, Finset.Subset.refl _⟩⟩
        · simp only [hprot, ↓reduceIte]
          exact ⟨hValid_n, fun t b htb => lt_trans (hTrack_n t b htb) (Nat.lt_succ_self n),
            ⟨le_rfl, fun _ _ => trivial, Finset.Subset.refl _⟩⟩

/-- The limit oracle `oracleUP`: for each word `w`, if some stage `s` has `w.length < bound s`,
use `(upStageSeq s).frozen`; otherwise use `oddPSPACE` on odd lengths and the unique all-false
word at tower lengths. -/
private noncomputable def oracleUP : Set (List Bool) := by
  classical
  exact {w | if h : ∃ s, w.length < (upStageSeq s).bound then
      w ∈ (upStageSeq (Classical.choose h)).frozen
    else if w.length % 2 = 1 then w ∈ oddPSPACE
    else (∃ m, w.length = tower m) ∧ w = List.replicate w.length false}

private theorem oracleUP_validExt (s : ℕ) : ValidExt (upStageSeq s) oracleUP := by
  have hagree : ∀ s' (w : List Bool), w.length < (upStageSeq s').bound →
      (w ∈ oracleUP ↔ w ∈ (upStageSeq s').frozen) := by
    intro s' w hw
    have hex : ∃ s₀, w.length < (upStageSeq s₀).bound := ⟨s', hw⟩
    simp only [oracleUP, Set.mem_ofPred_eq, hex, ↓reduceDIte]
    set s₀ := Classical.choose hex
    have hs₀ : w.length < (upStageSeq s₀).bound := Classical.choose_spec hex
    rcases le_total s₀ s' with hle | hle
    · exact ((upStageSeq_inv s').2.2 s₀ hle).2.1 w hs₀ |>.symm
    · exact ((upStageSeq_inv s₀).2.2 s' hle).2.1 w hw
  refine ⟨?_, ?_, hagree s, ?_⟩
  · intro w hodd
    by_cases hex : ∃ s₀, w.length < (upStageSeq s₀).bound
    · obtain ⟨s₀, hs₀⟩ := hex
      obtain ⟨D, hD⟩ := (upStageSeq_inv s₀).1
      rw [hagree s₀ w hs₀, ← hD.2.2.1 w hs₀, hD.1 w hodd]
    · simp only [oracleUP, Set.mem_ofPred_eq, hex, ↓reduceDIte, hodd, ↓reduceIte]
  · intro w hw heven
    by_cases hex : ∃ s₀, w.length < (upStageSeq s₀).bound
    · obtain ⟨s₀, hs₀⟩ := hex
      obtain ⟨D, hD⟩ := (upStageSeq_inv s₀).1
      rw [hagree s₀ w hs₀, ← hD.2.2.1 w hs₀] at hw
      exact hD.2.1 w hw heven
    · simp only [oracleUP, Set.mem_ofPred_eq, hex, ↓reduceDIte] at hw
      have hnotOdd : ¬w.length % 2 = 1 := by omega
      simp only [hnotOdd, ↓reduceIte] at hw
      exact hw.1
  · intro tb htb m htrack
    by_cases hex : ∃ s₀, tower m < (upStageSeq s₀).bound
    · obtain ⟨s₀, hs₀⟩ := hex
      let s₁ := max s s₀
      have hs₁_lt : tower m < (upStageSeq s₁).bound :=
        lt_of_lt_of_le hs₀ ((upStageSeq_inv s₁).2.2 s₀ (le_max_right _ _)).1
      have htb₁ : tb ∈ (upStageSeq s₁).protectedTracks :=
        ((upStageSeq_inv s₁).2.2 s (le_max_left _ _)).2.2 htb
      obtain ⟨D, hD⟩ := (upStageSeq_inv s₁).1
      obtain ⟨⟨w0, hw0D, hw0Len⟩, hunif⟩ := hD.2.2.2 tb htb₁ m htrack
      refine ⟨⟨w0, ?_, hw0Len⟩, ?_⟩
      · rw [hagree s₁ w0 (hw0Len ▸ hs₁_lt)]
        exact (hD.2.2.1 w0 (hw0Len ▸ hs₁_lt)).mp hw0D
      · intro u v hu hv huO hvO
        rw [hagree s₁ u (hu ▸ hs₁_lt), ← hD.2.2.1 u (hu ▸ hs₁_lt)] at huO
        rw [hagree s₁ v (hv ▸ hs₁_lt), ← hD.2.2.1 v (hv ▸ hs₁_lt)] at hvO
        exact hunif u v hu hv huO hvO
    · have hnotOdd : ¬(tower m) % 2 = 1 := by have := even_tower m; omega
      refine ⟨⟨List.replicate (tower m) false, ?_, List.length_replicate⟩, ?_⟩
      · simp only [oracleUP, Set.mem_ofPred_eq, List.length_replicate, hex, ↓reduceDIte,
          hnotOdd, ↓reduceIte]
        exact ⟨⟨m, rfl⟩, trivial⟩
      · intro u v hu hv huO hvO
        simp only [oracleUP, Set.mem_ofPred_eq, hu, hex, ↓reduceDIte, hnotOdd, ↓reduceIte] at huO
        simp only [oracleUP, Set.mem_ofPred_eq, hv, hex, ↓reduceDIte, hnotOdd, ↓reduceIte] at hvO
        rw [huO.2, hvO.2]

/-! ### Shared defeat lemma for disjoint `NP^O`-pairs and `NP^O ∩ coNP^O` -/

private theorem defeat_disj_pair {A B : Set (List Bool)}
    (hA : A ∈ NPWithOracle oracleUP encBits)
    (hB : B ∈ NPWithOracle oracleUP encBits)
    (hDisj : Disjoint A B)
    (hRed : ∀ (t b0 : ℕ),
      (∀ n, isTowerOnTrack t b0 n = true →
        (∃ w ∈ oracleUP, w.length = n) ∧
        (∀ u v, u.length = n → v.length = n → u ∈ oracleUP → v ∈ oracleUP → u.head? = v.head?)) →
      ∃ f : List Bool → List Bool,
        ComputableInPolyTimeWithOracle oracleUP f encBits encBits ∧
        Set.MapsTo f (A_track t b0 oracleUP) A ∧
        Set.MapsTo f (B_track t b0 oracleUP) B) :
    False := by
  classical
  obtain ⟨Mi, hMi⟩ := exists_npCandidate_of_mem_NPWithOracle hA
  obtain ⟨Mj, hMj⟩ := exists_npCandidate_of_mem_NPWithOracle hB
  obtain ⟨i, hi⟩ := enumNPCandidate_surjective Mi
  obtain ⟨j, hj⟩ := enumNPCandidate_surjective Mj
  let ij := Nat.pair i j
  let s0 := 3 * ij
  have hs0_mod : s0 % 3 = 0 := by omega
  have hs0_div : s0 / 3 = ij := by omega
  have hV1_false : ¬∃ D, ValidExt (upStageSeq s0) D ∧
      ∃ x, x ∈ (enumNPCandidate i).lang D ∧ x ∈ (enumNPCandidate j).lang D := by
    intro hV1
    have hsucc := upStageSeq_succ s0
    unfold upStageStep at hsucc
    simp only [hs0_mod, ↓reduceIte, hs0_div, ij, Nat.unpair_pair, hV1, ↓reduceDIte] at hsucc
    set D := Classical.choose hV1
    set x := Classical.choose (Classical.choose_spec hV1).2
    have hxspec := Classical.choose_spec (Classical.choose_spec hV1).2
    have hOvalid := oracleUP_validExt (s0 + 1)
    have hagree : ∀ q : List Bool,
        q.length < max ((enumNPCandidate i).stepBound x.length)
          ((enumNPCandidate j).stepBound x.length) + 1 →
        (q ∈ oracleUP ↔ q ∈ D) := by
      intro q hq
      have hlt : q.length < (upStageSeq (s0 + 1)).bound := by
        rw [hsucc]
        exact lt_of_lt_of_le hq (le_max_right _ _)
      have h1 := hOvalid.2.2.1 q hlt
      rw [hsucc] at h1
      exact h1
    have hxMi : x ∈ (enumNPCandidate i).lang oracleUP := by
      obtain ⟨w, hacc⟩ := hxspec.1
      refine ⟨w, ?_⟩
      rw [← (enumNPCandidate i).accepts_congr_queries (O := D) (O' := oracleUP)]
      · exact hacc
      · intro q hq
        exact (hagree q (lt_of_lt_of_le ((enumNPCandidate i).length_lt_of_mem_queries hacc.1 hq)
          (le_trans (le_max_left _ _) (Nat.le_succ _)))).symm
    have hxMj : x ∈ (enumNPCandidate j).lang oracleUP := by
      obtain ⟨w, hacc⟩ := hxspec.2
      refine ⟨w, ?_⟩
      rw [← (enumNPCandidate j).accepts_congr_queries (O := D) (O' := oracleUP)]
      · exact hacc
      · intro q hq
        exact (hagree q (lt_of_lt_of_le ((enumNPCandidate j).length_lt_of_mem_queries hacc.1 hq)
          (le_trans (le_max_right _ _) (Nat.le_succ _)))).symm
    rw [hi, hMi] at hxMi; rw [hj, hMj] at hxMj
    exact Set.disjoint_left.mp hDisj hxMi hxMj
  let b0 := (upStageSeq s0).bound
  have hprot_s0 : (ij, b0) ∈ (upStageSeq (s0 + 1)).protectedTracks := by
    have hsucc := upStageSeq_succ s0
    unfold upStageStep at hsucc
    simp only [hs0_mod, ↓reduceIte, hs0_div, ij, Nat.unpair_pair, hV1_false, ↓reduceDIte] at hsucc
    rw [hsucc]
    exact Finset.mem_insert_self _ _
  have hunif_ij : ∀ n, isTowerOnTrack ij b0 n = true →
      (∃ w ∈ oracleUP, w.length = n) ∧
      (∀ u v, u.length = n → v.length = n → u ∈ oracleUP → v ∈ oracleUP → u.head? = v.head?) := by
    intro n hn
    obtain ⟨m, _, rfl, _⟩ := (isTowerOnTrack_eq_true_iff ij b0 n).mp hn
    exact (oracleUP_validExt (s0 + 1)).2.2.2 (ij, b0) hprot_s0 m hn
  obtain ⟨f, hf, hfYes, hfNo⟩ := hRed ij b0 hunif_ij
  obtain ⟨Fr, hFr⟩ := exists_oracleCandidate_of_computableInPolyTimeWithOracle hf
  obtain ⟨r, hr⟩ := enumOracleCandidate_surjective Fr
  let k := Nat.pair ij r
  let s := 3 * k + 2
  have hs_gt : s0 + 1 ≤ s := by
    have := Nat.unpair_left_le k; rw [Nat.unpair_pair] at this; omega
  have hprot_s : (ij, b0) ∈ (upStageSeq s).protectedTracks :=
    ((upStageSeq_inv s).2.2 (s0 + 1) hs_gt).2.2 hprot_s0
  have hs_mod0 : ¬s % 3 = 0 := by omega
  have hs_mod1 : ¬s % 3 = 1 := by omega
  have hs_div : s / 3 = k := by omega
  set hm := exists_large_track_tower ij (upStageSeq s).bound (enumOracleCandidate r)
    (enumNPCandidate i) (enumNPCandidate j)
  set m := Classical.choose hm
  have hmSpec : (Nat.unpair m).1 = ij ∧ (upStageSeq s).bound ≤ tower m ∧
      ((enumOracleCandidate r).clock (tower m) +
        (enumNPCandidate i).stepBound ((enumOracleCandidate r).clock (tower m))) +
      ((enumOracleCandidate r).clock (tower m) +
        (enumNPCandidate j).stepBound ((enumOracleCandidate r).clock (tower m))) <
      2 ^ (tower m - 1) := Classical.choose_spec hm
  set x := List.replicate (tower m) false
  set cF := (enumOracleCandidate r).clock (tower m)
  set ci := (enumNPCandidate i).stepBound cF
  set cj := (enumNPCandidate j).stepBound cF
  set Dbase : Set (List Bool) := {w | w ∈ defaultExt (upStageSeq s) ∧ w.length ≠ tower m}
  have htrack_m : isTowerOnTrack ij b0 (tower m) = true := by
    rw [isTowerOnTrack_eq_true_iff]
    have hb0_le : b0 ≤ (upStageSeq s).bound := ((upStageSeq_inv s).2.2 s0 (by omega)).1
    exact ⟨m, hb0_le.trans hmSpec.2.1, rfl, hmSpec.1⟩
  have hx_track : trackTest ij b0 x = true := by
    rw [trackTest_eq_true_iff]; exact ⟨by simp [x], by simpa [x] using htrack_m⟩
  have hFailOr :
      (∃ u : List Bool, u.length = tower m ∧ u.head? = some false ∧
        (enumOracleCandidate r).eval (insert u Dbase) x ∉
          (enumNPCandidate i).lang (insert u Dbase)) ∨
      (∃ v : List Bool, v.length = tower m ∧ v.head? = some true ∧
        (enumOracleCandidate r).eval (insert v Dbase) x ∉
          (enumNPCandidate j).lang (insert v Dbase)) := by
    by_contra hNeither
    push Not at hNeither
    obtain ⟨hAllA, hAllB⟩ := hNeither
    let U : Finset (List Bool) :=
      Finset.univ.image (fun t : Fin (tower m - 1) → Bool => false :: List.ofFn t)
    let V : Finset (List Bool) :=
      Finset.univ.image (fun t : Fin (tower m - 1) → Bool => true :: List.ofFn t)
    have htm_ge2 : 2 ≤ tower m := two_le_tower m
    have hUcard : U.card = 2 ^ (tower m - 1) := by
      rw [Finset.card_image_of_injective]; · simp
      · intro a b hab; exact List.ofFn_injective (List.cons.inj hab).2
    have hVcard : V.card = 2 ^ (tower m - 1) := by
      rw [Finset.card_image_of_injective]; · simp
      · intro a b hab; exact List.ofFn_injective (List.cons.inj hab).2
    have hUmem : ∀ u ∈ U, u.length = tower m ∧ u.head? = some false := by
      intro u hu; obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hu; exact ⟨by simp; omega, rfl⟩
    have hVmem : ∀ v ∈ V, v.length = tower m ∧ v.head? = some true := by
      intro v hv; obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hv; exact ⟨by simp; omega, rfl⟩
    let w1 : List Bool → List Bool := fun u =>
      if h : u ∈ U then Classical.choose (hAllA u (hUmem u h).1 (hUmem u h).2) else []
    let w2 : List Bool → List Bool := fun v =>
      if h : v ∈ V then Classical.choose (hAllB v (hVmem v h).1 (hVmem v h).2) else []
    let E1 : List Bool → Finset (List Bool) := fun u =>
      ((enumOracleCandidate r).queries (insert u Dbase) x ++
        (enumNPCandidate i).queries (insert u Dbase)
          ((enumOracleCandidate r).eval (insert u Dbase) x) (w1 u)).toFinset
    let E2 : List Bool → Finset (List Bool) := fun v =>
      ((enumOracleCandidate r).queries (insert v Dbase) x ++
        (enumNPCandidate j).queries (insert v Dbase)
          ((enumOracleCandidate r).eval (insert v Dbase) x) (w2 v)).toFinset
    have hE1 : ∀ u ∈ U, (E1 u).card ≤ cF + ci := by
      intro u hu
      have hw1 : (enumNPCandidate i).accepts (insert u Dbase)
          ((enumOracleCandidate r).eval (insert u Dbase) x) (w1 u) := by
        simp only [w1, hu, ↓reduceDIte]
        exact Classical.choose_spec (hAllA u (hUmem u hu).1 (hUmem u hu).2)
      have hlenY : ((enumOracleCandidate r).eval (insert u Dbase) x).length ≤ cF := by
        simpa [cF, x] using (enumOracleCandidate r).length_eval_le_clock (insert u Dbase) x
      have hq1 : ((enumOracleCandidate r).queries (insert u Dbase) x).length ≤ cF := by
        simpa [cF, x] using (enumOracleCandidate r).length_queries_le (insert u Dbase) x
      have hq2 : ((enumNPCandidate i).queries (insert u Dbase)
          ((enumOracleCandidate r).eval (insert u Dbase) x) (w1 u)).length ≤ ci :=
        ((enumNPCandidate i).length_queries_le _ hw1.1).trans
          ((enumNPCandidate i).stepBound_mono hlenY)
      exact (List.toFinset_card_le _).trans (by rw [List.length_append]; omega)
    have hE2 : ∀ v ∈ V, (E2 v).card ≤ cF + cj := by
      intro v hv
      have hw2 : (enumNPCandidate j).accepts (insert v Dbase)
          ((enumOracleCandidate r).eval (insert v Dbase) x) (w2 v) := by
        simp only [w2, hv, ↓reduceDIte]
        exact Classical.choose_spec (hAllB v (hVmem v hv).1 (hVmem v hv).2)
      have hlenY : ((enumOracleCandidate r).eval (insert v Dbase) x).length ≤ cF := by
        simpa [cF, x] using (enumOracleCandidate r).length_eval_le_clock (insert v Dbase) x
      have hq1 : ((enumOracleCandidate r).queries (insert v Dbase) x).length ≤ cF := by
        simpa [cF, x] using (enumOracleCandidate r).length_queries_le (insert v Dbase) x
      have hq2 : ((enumNPCandidate j).queries (insert v Dbase)
          ((enumOracleCandidate r).eval (insert v Dbase) x) (w2 v)).length ≤ cj :=
        ((enumNPCandidate j).length_queries_le _ hw2.1).trans
          ((enumNPCandidate j).stepBound_mono hlenY)
      exact (List.toFinset_card_le _).trans (by rw [List.length_append]; omega)
    have hcard_lt : U.card * (cF + ci) + V.card * (cF + cj) < U.card * V.card := by
      rw [hUcard, hVcard, ← Nat.mul_add]
      exact Nat.mul_lt_mul_of_pos_left hmSpec.2.2 (by positivity)
    obtain ⟨u, huU, v, hvV, hvNot, huNot⟩ := exists_pair_not_adjacent U V E1 E2 hE1 hE2 hcard_lt
    let Duv : Set (List Bool) := insert u (insert v Dbase)
    have hDuv_valid : ValidExt (upStageSeq s0) Duv := by
      have hdef := validExt_defaultExt (upStageSeq_inv s).1
      have hmono0 := (upStageSeq_inv s).2.2 s0 (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro w hodd
        have hne : w.length ≠ tower m := by have := even_tower m; omega
        have hwu : w ≠ u := fun h => hne (h ▸ (hUmem u huU).1)
        have hwv : w ≠ v := fun h => hne (h ▸ (hVmem v hvV).1)
        simp only [Duv, Set.mem_insert_iff, hwu, hwv, false_or, Dbase, Set.mem_ofPred_eq]
        exact ⟨fun h => (hdef.1 w hodd).mp h.1, fun h => ⟨(hdef.1 w hodd).mpr h, hne⟩⟩
      · intro w hw heven
        rcases Set.mem_insert_iff.mp hw with hwu | hw'
        · exact ⟨m, hwu ▸ (hUmem u huU).1⟩
        · rcases Set.mem_insert_iff.mp hw' with hwv | hw''
          · exact ⟨m, hwv ▸ (hVmem v hvV).1⟩
          · exact hdef.2.1 w hw''.1 heven
      · intro w hwlt
        have hwlt_s : w.length < (upStageSeq s).bound := lt_of_lt_of_le hwlt hmono0.1
        have hne : w.length ≠ tower m := by have := hmSpec.2.1; omega
        have hwu : w ≠ u := fun h => hne (h ▸ (hUmem u huU).1)
        have hwv : w ≠ v := fun h => hne (h ▸ (hVmem v hvV).1)
        simp only [Duv, Set.mem_insert_iff, hwu, hwv, false_or, Dbase, Set.mem_ofPred_eq]
        exact ⟨fun h => ((hdef.2.2.1 w hwlt_s).trans (hmono0.2.1 w hwlt)).mp h.1,
          fun h => ⟨((hdef.2.2.1 w hwlt_s).trans (hmono0.2.1 w hwlt)).mpr h, hne⟩⟩
      · intro tb htb m' htr
        have htb_lt : 3 * tb.1 < s0 := (upStageSeq_inv s0).2.1 tb.1 tb.2 htb
        obtain ⟨m'', _, htm'', htb_eq⟩ := (isTowerOnTrack_eq_true_iff tb.1 tb.2 (tower m')).mp htr
        have hm'' : m'' = m' := tower_strictMono.injective htm''
        rw [hm''] at htb_eq
        have hne_m : m' ≠ m := by intro heq; subst heq; rw [hmSpec.1] at htb_eq; omega
        have hne : tower m' ≠ tower m := fun h => hne_m (tower_strictMono.injective h)
        obtain ⟨⟨w0, hw0, hw0Len⟩, hunif⟩ := hdef.2.2.2 tb (hmono0.2.2 htb) m' htr
        refine ⟨⟨w0, Set.mem_insert_of_mem u (Set.mem_insert_of_mem v ⟨hw0, hw0Len ▸ hne⟩),
          hw0Len⟩, ?_⟩
        intro a b ha hb haD hbD
        have ha' : a ∈ defaultExt (upStageSeq s) := by
          rcases Set.mem_insert_iff.mp haD with hau | h1
          · exact absurd ((hUmem u huU).1.symm.trans (hau ▸ ha)) hne.symm
          · rcases Set.mem_insert_iff.mp h1 with hav | h2
            · exact absurd ((hVmem v hvV).1.symm.trans (hav ▸ ha)) hne.symm
            · exact h2.1
        have hb' : b ∈ defaultExt (upStageSeq s) := by
          rcases Set.mem_insert_iff.mp hbD with hbu | h1
          · exact absurd ((hUmem u huU).1.symm.trans (hbu ▸ hb)) hne.symm
          · rcases Set.mem_insert_iff.mp h1 with hbv | h2
            · exact absurd ((hVmem v hvV).1.symm.trans (hbv ▸ hb)) hne.symm
            · exact h2.1
        exact hunif a b ha hb ha' hb'
    have hy_u : (enumOracleCandidate r).eval Duv x =
        (enumOracleCandidate r).eval (insert u Dbase) x := by
      symm
      apply OracleCandidate.eval_congr_queries
      intro q hq
      have hqv : q ≠ v := fun h => hvNot (List.mem_toFinset.mpr (List.mem_append_left _ (h ▸ hq)))
      simp [Duv, Set.mem_insert_iff, hqv]
    have hy_v : (enumOracleCandidate r).eval Duv x =
        (enumOracleCandidate r).eval (insert v Dbase) x := by
      symm
      apply OracleCandidate.eval_congr_queries
      intro q hq
      have hqu : q ≠ u := fun h => huNot (List.mem_toFinset.mpr (List.mem_append_left _ (h ▸ hq)))
      simp [Duv, Set.mem_insert_iff, hqu]
    have hw1 : (enumNPCandidate i).accepts (insert u Dbase)
        ((enumOracleCandidate r).eval (insert u Dbase) x) (w1 u) := by
      simp only [w1, huU, ↓reduceDIte]
      exact Classical.choose_spec (hAllA u (hUmem u huU).1 (hUmem u huU).2)
    have hw2 : (enumNPCandidate j).accepts (insert v Dbase)
        ((enumOracleCandidate r).eval (insert v Dbase) x) (w2 v) := by
      simp only [w2, hvV, ↓reduceDIte]
      exact Classical.choose_spec (hAllB v (hVmem v hvV).1 (hVmem v hvV).2)
    have hy_Mi : (enumOracleCandidate r).eval Duv x ∈ (enumNPCandidate i).lang Duv := by
      refine ⟨w1 u, ?_⟩
      rw [hy_u, ← (enumNPCandidate i).accepts_congr_queries (O := insert u Dbase) (O' := Duv)]
      · exact hw1
      · intro q hq
        have hqv : q ≠ v :=
          fun h => hvNot (List.mem_toFinset.mpr (List.mem_append_right _ (h ▸ hq)))
        simp [Duv, Set.mem_insert_iff, hqv]
    have hy_Mj : (enumOracleCandidate r).eval Duv x ∈ (enumNPCandidate j).lang Duv := by
      refine ⟨w2 v, ?_⟩
      rw [hy_v, ← (enumNPCandidate j).accepts_congr_queries (O := insert v Dbase) (O' := Duv)]
      · exact hw2
      · intro q hq
        have hqu : q ≠ u :=
          fun h => huNot (List.mem_toFinset.mpr (List.mem_append_right _ (h ▸ hq)))
        simp [Duv, Set.mem_insert_iff, hqu]
    exact hV1_false ⟨Duv, hDuv_valid, (enumOracleCandidate r).eval Duv x, hy_Mi, hy_Mj⟩
  have hsucc := upStageSeq_succ s
  unfold upStageStep at hsucc
  have hprot' : (ij, (upStageSeq (3 * ij)).bound) ∈ (upStageSeq s).protectedTracks := hprot_s
  simp only [hs_mod0, hs_mod1, ↓reduceIte, hs_div, k, Nat.unpair_pair, hprot'] at hsucc
  simp only [ij, Nat.unpair_pair] at hsucc
  have hOvalid := oracleUP_validExt (s + 1)
  split_ifs at hsucc with hFailA hFailB
  · set u := Classical.choose hFailA
    have huSpec := Classical.choose_spec hFailA
    have hagree : ∀ q : List Bool, q.length < max (tower m + 1) (max (cF + 1) (ci + 1)) →
        (q ∈ oracleUP ↔ q ∈ insert u Dbase) := by
      intro q hq
      have hlt : q.length < (upStageSeq (s + 1)).bound := by
        rw [hsucc]; exact lt_of_lt_of_le hq (le_max_right _ _)
      have h1 := hOvalid.2.2.1 q hlt
      rw [hsucc] at h1
      exact h1
    have huLen : u.length = tower m := huSpec.1
    have hxA : x ∈ A_track ij b0 oracleUP := by
      refine ⟨hx_track, u, by simp only [x, List.length_replicate, huLen], huSpec.2.1, ?_⟩
      rw [hagree u (by rw [huLen]; omega)]
      exact Set.mem_insert u Dbase
    have hfx_eq : f x = (enumOracleCandidate r).eval (insert u Dbase) x := by
      rw [← encBits_apply (f x), ← hFr x, ← hr]
      apply OracleCandidate.eval_congr_queries
      intro q hq
      exact hagree q (lt_of_lt_of_le ((enumOracleCandidate r).length_lt_of_mem_queries hq)
        (by simp only [x, List.length_replicate, cF]; omega))
    have hfx_in : f x ∈ (enumNPCandidate i).lang oracleUP := by rw [hi, hMi]; exact hfYes hxA
    obtain ⟨w, hacc⟩ := hfx_in
    apply huSpec.2.2
    rw [← hfx_eq]
    refine ⟨w, ?_⟩
    rw [← (enumNPCandidate i).accepts_congr_queries (O := oracleUP) (O' := insert u Dbase)]
    · exact hacc
    · intro q hq
      have hlenF : (f x).length ≤ cF := by
        rw [hfx_eq]; simpa [cF, x] using (enumOracleCandidate r).length_eval_le_clock _ x
      have hsb : (enumNPCandidate i).stepBound (f x).length ≤ ci :=
        (enumNPCandidate i).stepBound_mono hlenF
      exact hagree q (lt_of_lt_of_le ((enumNPCandidate i).length_lt_of_mem_queries hacc.1 hq)
        (by omega))
  · set v := Classical.choose hFailB
    have hvSpec := Classical.choose_spec hFailB
    have hagree : ∀ q : List Bool, q.length < max (tower m + 1) (max (cF + 1) (cj + 1)) →
        (q ∈ oracleUP ↔ q ∈ insert v Dbase) := by
      intro q hq
      have hlt : q.length < (upStageSeq (s + 1)).bound := by
        rw [hsucc]; exact lt_of_lt_of_le hq (le_max_right _ _)
      have h1 := hOvalid.2.2.1 q hlt
      rw [hsucc] at h1
      exact h1
    have hvLen : v.length = tower m := hvSpec.1
    have hxB : x ∈ B_track ij b0 oracleUP := by
      refine ⟨hx_track, v, by simp only [x, List.length_replicate, hvLen], hvSpec.2.1, ?_⟩
      rw [hagree v (by rw [hvLen]; omega)]
      exact Set.mem_insert v Dbase
    have hfx_eq : f x = (enumOracleCandidate r).eval (insert v Dbase) x := by
      rw [← encBits_apply (f x), ← hFr x, ← hr]
      apply OracleCandidate.eval_congr_queries
      intro q hq
      exact hagree q (lt_of_lt_of_le ((enumOracleCandidate r).length_lt_of_mem_queries hq)
        (by simp only [x, List.length_replicate, cF]; omega))
    have hfx_in : f x ∈ (enumNPCandidate j).lang oracleUP := by rw [hj, hMj]; exact hfNo hxB
    obtain ⟨w, hacc⟩ := hfx_in
    apply hvSpec.2.2
    rw [← hfx_eq]
    refine ⟨w, ?_⟩
    rw [← (enumNPCandidate j).accepts_congr_queries (O := oracleUP) (O' := insert v Dbase)]
    · exact hacc
    · intro q hq
      have hlenF : (f x).length ≤ cF := by
        rw [hfx_eq]; simpa [cF, x] using (enumOracleCandidate r).length_eval_le_clock _ x
      have hsb : (enumNPCandidate j).stepBound (f x).length ≤ cj :=
        (enumNPCandidate j).stepBound_mono hlenF
      exact hagree q (lt_of_lt_of_le ((enumNPCandidate j).length_lt_of_mem_queries hacc.1 hq)
        (by omega))
  · rcases hFailOr with hA' | hB'
    · exact absurd hA' hFailA
    · exact absurd hB' hFailB

/-! ### Proof of Theorem 11 and Pudlák's corollaries -/

/-- **Theorem 11**: There exists an oracle `O` such that:
1. `DisjNP^O` has no `≤_m^{pp,O}`-complete pairs,
2. `NP^O ∩ coNP^O` has no `≤_m^{p,O}`-complete sets, and
3. `P^O = UP^O`. -/
theorem theorem_11 :
    ∃ O : Set (List Bool),
      ¬HasCompleteDisjNPWithOracle O ∧
      ¬HasCompleteNPInterCoNPWithOracle O ∧
      PWithOracle O encBits = UPWithOracle O encBits := by
  classical
  refine ⟨oracleUP, ?_, ?_, ?_⟩
  · -- Part 1: `¬HasCompleteDisjNPWithOracle oracleUP`
    rintro ⟨P, ⟨hPyes, hPno⟩, hPhard⟩
    refine defeat_disj_pair hPyes hPno P.disjoint fun t b0 hunif => ?_
    let X : PromiseProblem (List Bool) :=
      { yes := A_track t b0 oracleUP
        no := B_track t b0 oracleUP
        disjoint := disjoint_A_track_B_track (fun n hn => (hunif n hn).2) }
    exact hPhard X ⟨A_track_mem_NPWithOracle t b0 oracleUP, B_track_mem_NPWithOracle t b0 oracleUP⟩
  · -- Part 2: `¬HasCompleteNPInterCoNPWithOracle oracleUP`
    rintro ⟨C, ⟨hCnp, hCconp⟩, hChard⟩
    have hCcompl : Cᶜ ∈ NPWithOracle oracleUP encBits := (mem_coNPWithOracle ..).mp hCconp
    refine defeat_disj_pair hCnp hCcompl disjoint_compl_right fun t b0 hunif => ?_
    have hA_mem : A_track t b0 oracleUP ∈
        NPWithOracle oracleUP encBits ∩ coNPWithOracle oracleUP encBits :=
      ⟨A_track_mem_NPWithOracle t b0 oracleUP,
        A_track_mem_coNPWithOracle (fun n hn => (hunif n hn).1) (fun n hn => (hunif n hn).2)⟩
    obtain ⟨f, hf, hred⟩ := hChard (A_track t b0 oracleUP) hA_mem
    refine ⟨f, hf, fun x hx => (hred x).mp hx, fun x hx hxC => ?_⟩
    exact Set.disjoint_left.mp
      (disjoint_A_track_B_track (fun n hn => (hunif n hn).2)) ((hred x).mpr hxC) hx
  · -- Part 3: `PWithOracle oracleUP encBits = UPWithOracle oracleUP encBits`
    apply Set.Subset.antisymm (PWithOracle_subset_UPWithOracle oracleUP encBits)
    intro L hL
    obtain ⟨nc, hncUniq, rfl⟩ := exists_upCandidate_of_mem_UPWithOracle hL
    obtain ⟨k, hk⟩ := enumNPCandidate_surjective nc
    subst hk
    let s := 3 * k + 1
    have hs_mod1 : s % 3 = 1 := by omega
    have hs_div : s / 3 = k := by omega
    have hV3_false : ¬∃ D, ValidExt (upStageSeq s) D ∧
        ∃ x w₁ w₂, (enumNPCandidate k).accepts D x w₁ ∧
          (enumNPCandidate k).accepts D x w₂ ∧ w₁ ≠ w₂ := by
      intro hV3
      have hsucc := upStageSeq_succ s
      unfold upStageStep at hsucc
      simp only [hs_mod1, Nat.one_ne_zero, ↓reduceIte, hs_div, hV3, ↓reduceDIte] at hsucc
      set D := Classical.choose hV3
      set x := Classical.choose (Classical.choose_spec hV3).2
      obtain ⟨w₁, w₂, hacc₁, hacc₂, hne⟩ := Classical.choose_spec (Classical.choose_spec hV3).2
      have hOvalid := oracleUP_validExt (s + 1)
      have hagree : ∀ q : List Bool, q.length < (enumNPCandidate k).stepBound x.length + 1 →
          (q ∈ oracleUP ↔ q ∈ D) := by
        intro q hq
        have hlt : q.length < (upStageSeq (s + 1)).bound := by
          rw [hsucc]; exact lt_of_lt_of_le hq (le_max_right _ _)
        have h1 := hOvalid.2.2.1 q hlt
        rw [hsucc] at h1
        exact h1
      have hacc₁' : (enumNPCandidate k).accepts oracleUP x w₁ := by
        rw [← (enumNPCandidate k).accepts_congr_queries (O := D) (O' := oracleUP)]
        · exact hacc₁
        · intro q hq
          exact (hagree q (lt_of_lt_of_le
            ((enumNPCandidate k).length_lt_of_mem_queries hacc₁.1 hq)
            (Nat.le_succ _))).symm
      have hacc₂' : (enumNPCandidate k).accepts oracleUP x w₂ := by
        rw [← (enumNPCandidate k).accepts_congr_queries (O := D) (O' := oracleUP)]
        · exact hacc₂
        · intro q hq
          exact (hagree q (lt_of_lt_of_le
            ((enumNPCandidate k).length_lt_of_mem_queries hacc₂.1 hq)
            (Nat.le_succ _))).symm
      exact hne (hncUniq x w₁ w₂ hacc₁' hacc₂')
    have hOs := oracleUP_validExt s
    apply rackoff_mem_PWithOracle (bound₀ := (upStageSeq s).bound) hOs.1 hOs.2.1
    intro D hUnif x w₁ w₂ hacc₁ hacc₂
    have hDvalid : ValidExt (upStageSeq s) D := by
      refine ⟨hUnif.1, hUnif.2.1, fun w hw => (hUnif.2.2.1 w hw).trans (hOs.2.2.1 w hw), ?_⟩
      intro tb htb m htrack
      by_cases hlt : tower m < (upStageSeq s).bound
      · obtain ⟨⟨w0, hw0O, hw0Len⟩, hunif⟩ := hOs.2.2.2 tb htb m htrack
        refine ⟨⟨w0, (hUnif.2.2.1 w0 (hw0Len ▸ hlt)).mpr hw0O, hw0Len⟩, ?_⟩
        intro u v hu hv huD hvD
        exact hunif u v hu hv ((hUnif.2.2.1 u (hu ▸ hlt)).mp huD)
          ((hUnif.2.2.1 v (hv ▸ hlt)).mp hvD)
      · obtain ⟨hOex, hOunif⟩ := hOs.2.2.2 tb htb m htrack
        exact hUnif.2.2.2 m (by omega) hOex hOunif
    by_contra hne
    exact hV3_false ⟨D, hDvalid, x, w₁, w₂, hacc₁, hacc₂, hne⟩

/-- **Corollaries of Theorem 11 (answering Pudlák's open question)**: there exists an oracle `O`
relative to which `UP^O` has a `≤_m^{p,O}`-complete set, while `NP^O ∩ coNP^O` and `DisjNP^O` have
no complete elements and neither optimal nor P-optimal proof systems exist. -/
theorem theorem_11_pudlak_corollaries :
    ∃ O : Set (List Bool),
      HasCompleteUPWithOracle O ∧
      ¬HasCompleteNPInterCoNPWithOracle O ∧
      ¬HasCompleteDisjNPWithOracle O ∧
      ¬HasOptimalPPSWithOracle O ∧
      ¬HasPOptimalPPSWithOracle O := by
  obtain ⟨O, hNoDisj, hNoInter, hPeqUP⟩ := theorem_11
  refine ⟨O, ?_, hNoInter, hNoDisj,
    fun h => hNoDisj (hasCompleteDisjNPWithOracle_of_hasOptimalPPSWithOracle h),
    fun h => hNoDisj (hasCompleteDisjNPWithOracle_of_hasOptimalPPSWithOracle h.hasOptimal)⟩
  have hC_P : ({[true]} : Set (List Bool)) ∈ PWithOracle O encBits := by
    have hf : ComputableInPolyTime (fun x : List Bool => decide (x = [true])) encBits encBool := by
      fun_prop
    refine ⟨fun x => decide (x = [true]), hf.computableInPolyTimeWithOracle O, fun x => ?_⟩
    simp
  refine ⟨{[true]}, hPeqUP ▸ hC_P, fun L hL => ?_⟩
  rw [← hPeqUP] at hL
  obtain ⟨dec, hdec, hdecSpec⟩ := hL
  refine ⟨fun x => if dec x then [true] else [],
    oracle_ite hdec (oracle_const [true]) (oracle_const []), fun x => ?_⟩
  rw [hdecSpec x]
  cases h : dec x <;> simp [h]

end Papers.lipics_stacs_2020_9
