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

public import Papers.lipics_stacs_2020_9.UniversalOracle
public import Papers.lipics_stacs_2020_9.OracleInfra
public import Papers.lipics_stacs_2020_9.OracleUPHelpers
public import CslibFrontier.Computability.Complexity.Classes.Ladner.Basic
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Normalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Factors

/-!
# Infrastructure for the P-Optimal Proof System + Union-Closed NPC Oracle (Theorem 12)

Provides:
- Shortlex index monotonicity (`index_lt_of_length_lt`, `length_le_of_index_le`),
- Finite partial oracles as Boolean lists (`partSet`, `limitOracle`, extension/agreement lemmas),
- Double-exponential machine enumerations (`NEECandidate`, `EECandidate`, `enumNEECandidate`,
  `enumEECandidate`, `enumNPCandidateLarge`),
- The tally language `tallyNEELang O ∈ NEE^O ∩ TALLY`,
- The `vWord12` universal unary-length codewords and even-length injective proof-system
  codewords `codeword i x y` with polynomial-time computability and length/disjointness bounds.
-/

public section

namespace Papers.lipics_stacs_2020_9

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapePTM Probability

/-! ### Shortlex index monotonicity -/

theorem index_lt_of_length_lt {a b : List Bool} (h : a.length < b.length) :
    Ladner.index a < Ladner.index b := by
  have h1 := Ladner.index_add_two_le a
  have h2 := Ladner.two_pow_length_word_le (Ladner.index b)
  rw [Ladner.word_index] at h2
  have h3 : 2 ^ (a.length + 1) ≤ 2 ^ b.length :=
    Nat.pow_le_pow_right (by norm_num) h
  omega

theorem length_le_of_index_le {a b : List Bool} (h : Ladner.index a ≤ Ladner.index b) :
    a.length ≤ b.length := by
  by_contra hlt
  exact absurd (index_lt_of_length_lt (by omega : b.length < a.length)) (by omega)


theorem index_lt_two_pow_succ (a : List Bool) : Ladner.index a < 2 ^ (a.length + 1) := by
  have := Ladner.index_add_two_le a
  omega

theorem length_word_le_of_le {i j : ℕ} (h : i ≤ j) :
    (Ladner.word i).length ≤ (Ladner.word j).length :=
  length_le_of_index_le (by simpa using h)

/-! ### Finite partial oracles and their limit -/

/-- The oracle set determined by a finite partial oracle `w : List Bool` (interpreting undefined
words beyond `w.length` as absent). -/
@[expose] def partSet (w : List Bool) : Set (List Bool) :=
  {z | ∃ h : Ladner.index z < w.length, w[Ladner.index z]'h = true}

theorem mem_partSet_iff {w : List Bool} {z : List Bool} :
    z ∈ partSet w ↔ ∃ h : Ladner.index z < w.length, w[Ladner.index z]'h = true := Iff.rfl

theorem index_lt_of_mem_partSet {w : List Bool} {z : List Bool} (h : z ∈ partSet w) :
    Ladner.index z < w.length := h.1

theorem notMem_partSet_of_le_index {w : List Bool} {z : List Bool} (h : w.length ≤ Ladner.index z) :
    z ∉ partSet w := fun hz => by have := hz.1; omega

theorem partSet_congr_of_prefix {u v : List Bool} (h : u <+: v) {z : List Bool}
    (hz : Ladner.index z < u.length) : z ∈ partSet u ↔ z ∈ partSet v := by
  obtain ⟨r, rfl⟩ := h
  simp only [mem_partSet_iff, List.length_append]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, ?_⟩
    rw [List.getElem_append_left h1]
    exact h2
  · rintro ⟨_, h2⟩
    refine ⟨hz, ?_⟩
    rwa [List.getElem_append_left hz] at h2

theorem partSet_subset_of_prefix {u v : List Bool} (h : u <+: v) : partSet u ⊆ partSet v := by
  intro z hz
  exact (partSet_congr_of_prefix h hz.1).mp hz

theorem partSet_append_singleton {w : List Bool} {b : Bool} {z : List Bool} :
    z ∈ partSet (w ++ [b]) ↔ z ∈ partSet w ∨ (Ladner.index z = w.length ∧ b = true) := by
  simp only [mem_partSet_iff, List.length_append, List.length_singleton]
  constructor
  · rintro ⟨hlt, hget⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
    · left
      refine ⟨hlt', ?_⟩
      rwa [List.getElem_append_left hlt'] at hget
    · right
      refine ⟨heq, ?_⟩
      have hge : w.length ≤ Ladner.index z := by omega
      rw [List.getElem_append_right hge] at hget
      simpa [heq] using hget
  · rintro (⟨hlt, hget⟩ | ⟨heq, rfl⟩)
    · refine ⟨by omega, ?_⟩
      rw [List.getElem_append_left hlt]
      exact hget
    · refine ⟨by omega, ?_⟩
      have hge : w.length ≤ Ladner.index z := by omega
      rw [List.getElem_append_right hge]
      simp [heq]

theorem word_mem_partSet_append_singleton (w : List Bool) (b : Bool) :
    Ladner.word w.length ∈ partSet (w ++ [b]) ↔ b = true := by
  rw [partSet_append_singleton, Ladner.index_word]
  constructor
  · rintro (h | ⟨-, hb⟩)
    · exact absurd h.1 (by simp)
    · exact hb
  · intro hb
    exact Or.inr ⟨rfl, hb⟩

theorem partSet_take {w : List Bool} {n : ℕ} {z : List Bool} (hz : Ladner.index z < n) :
    z ∈ partSet (w.take n) ↔ z ∈ partSet w := by
  by_cases hn : n ≤ w.length
  · have hlen : (w.take n).length = n := List.length_take_of_le hn
    exact partSet_congr_of_prefix (List.take_prefix n w) (by omega)
  · rw [List.take_of_length_le (by omega)]

/-- The limit oracle of a monotone sequence of finite partial oracles. -/
@[expose] def limitOracle (seq : ℕ → List Bool) : Set (List Bool) :=
  {z | ∃ s, z ∈ partSet (seq s)}

theorem prefix_of_le {seq : ℕ → List Bool} (hmono : ∀ s, seq s <+: seq (s + 1)) :
    ∀ {s₁ s₂}, s₁ ≤ s₂ → seq s₁ <+: seq s₂ := by
  intro s₁ s₂ hle
  induction hle with
  | refl => exact List.prefix_refl _
  | @step m _ ih => exact ih.trans (hmono m)

theorem mem_limitOracle_iff_of_prefix_mono {seq : ℕ → List Bool}
    (hmono : ∀ s, seq s <+: seq (s + 1)) {s : ℕ} {z : List Bool}
    (hz : Ladner.index z < (seq s).length) :
    z ∈ limitOracle seq ↔ z ∈ partSet (seq s) := by
  constructor
  · rintro ⟨t, ht⟩
    rcases le_total s t with hst | hts
    · exact (partSet_congr_of_prefix (prefix_of_le hmono hst) hz).mpr ht
    · exact partSet_subset_of_prefix (prefix_of_le hmono hts) ht
  · intro h
    exact ⟨s, h⟩

/-! ### Tally sets and the witness language `T^O ∈ NEE^O ∩ TALLY` -/

/-- The class of tally languages over `{0, 1}*` (`0 = false`). -/
@[expose] def Tally : Set (Set (List Bool)) :=
  {L | ∀ x ∈ L, ∀ b ∈ x, b = false}

/-- `pow3Capped cap k = min (3 ^ k) cap`, computed by `k` capped triplings. -/
@[expose] def pow3Capped (cap k : ℕ) : ℕ :=
  (fun a => min (3 * a) cap)^[k] (min 1 cap)

theorem pow3Capped_eq (cap k : ℕ) : pow3Capped cap k = min (3 ^ k) cap := by
  induction k with
  | zero => simp [pow3Capped]
  | succ k ih =>
    unfold pow3Capped at ih ⊢
    rw [Function.iterate_succ_apply', ih, pow_succ, Nat.mul_comm (3 ^ k) 3]
    omega

private theorem computableInPolyTime_pow3Capped :
    ComputableInPolyTime (fun p : ℕ × ℕ => pow3Capped p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => min (3 * p.2) p.1)
      (encPair encUnary encUnary) encUnary := by
    have h3 : ComputableInPolyTime (fun p : ℕ × ℕ => 3 * p.2)
        (encPair encUnary encUnary) encUnary :=
      ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const 3).prod (.snd encUnary encUnary))
    exact ComputableInPolyTime.unary_min.comp (h3.prod (.fst encUnary encUnary))
  exact (ComputableInPolyTime.iterateWith_spec
    (par := Prod.fst) (count := Prod.snd) (init := fun p : ℕ × ℕ => min 1 p.1)
    (step := fun cap x => min (3 * x) cap)
    (.fst encUnary encUnary) (.snd encUnary encUnary)
    (ComputableInPolyTime.unary_min.comp
      ((ComputableInPolyTime.const 1).prod (.fst encUnary encUnary)))
    hstep
    (fun p _ x => x ≤ p.1)
    (fun _ => min_le_right _ _)
    (fun _ _ _ _ _ => min_le_right _ _)
    (size := fun p => p.1)
    (PolyBounded.of_forall_le 1 1 fun p => by
      simp only [length_encPair, encUnary_apply, List.length_replicate, Nat.one_mul, pow_one]
      omega)
    (fun p _ x _ hinv => by simpa [encUnary_apply] using hinv)).1

/-- The tally witness language `T^O = {0^n | ∃ w ∈ O, |w| = 3 ^ (2 ^ n)}`. -/
@[expose] def tallyNEELang (O : Set (List Bool)) : Set (List Bool) :=
  {x | (∀ b ∈ x, b = false) ∧ ∃ w ∈ O, w.length = 3 ^ (2 ^ x.length)}

theorem tallyNEELang_mem_Tally (O : Set (List Bool)) : tallyNEELang O ∈ Tally :=
  fun _ hx => hx.1

theorem tallyNEELang_mem_NEEWithOracle (O : Set (List Bool)) :
    tallyNEELang O ∈ NEEWithOracle O encBits := by
  let checkFn : (List Bool × List Bool) → List Bool → Bool := fun xw reply =>
    let x := xw.1
    let w := xw.2
    let cap := w.length + 1
    let target := pow3Capped cap (pow2Capped cap x.length)
    x.all (!·) && decide (w.length = target) && decide (reply = [true])
  let prog : List Bool × List Bool → WordQueryComp Unit Bool := fun xw =>
    checkFn xw <$> (List.take 1 <$> OracleComp.query ((), xw.2))
  have hcheck : ComputableInPolyTime (fun p => checkFn p.1 p.2)
      (encPair (encPair encBits encBits) encBits) encBool := by
    have hx : ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool => p.1.1)
        (encPair (encPair encBits encBits) encBits) encBits :=
      (ComputableInPolyTime.fst _ _).comp (.fst _ _)
    have hw : ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool => p.1.2)
        (encPair (encPair encBits encBits) encBits) encBits :=
      (ComputableInPolyTime.snd _ _).comp (.fst _ _)
    have hxlen : ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool => p.1.1.length)
        (encPair (encPair encBits encBits) encBits) encUnary :=
      ComputableInPolyTime.length_bits.comp hx
    have hwlen : ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool => p.1.2.length)
        (encPair (encPair encBits encBits) encBits) encUnary :=
      ComputableInPolyTime.length_bits.comp hw
    have hcap : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × List Bool => p.1.2.length + 1)
        (encPair (encPair encBits encBits) encBits) encUnary :=
      ComputableInPolyTime.unary_add.comp (hwlen.prod (.const 1))
    have hpow2 : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × List Bool =>
          pow2Capped (p.1.2.length + 1) p.1.1.length)
        (encPair (encPair encBits encBits) encBits) encUnary :=
      computableInPolyTime_pow2Capped.comp (hcap.prod hxlen)
    have htarget : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × List Bool =>
          pow3Capped (p.1.2.length + 1) (pow2Capped (p.1.2.length + 1) p.1.1.length))
        (encPair (encPair encBits encBits) encBits) encUnary :=
      computableInPolyTime_pow3Capped.comp (hcap.prod hpow2)
    have h1 : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × List Bool => p.1.1.all (!·))
        (encPair (encPair encBits encBits) encBits) encBool :=
      ComputableInPolyTime.bitsAllWithInput (test := fun _ b => !b) hx (by fun_prop)
    have h2 : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × List Bool =>
          decide (p.1.2.length =
            pow3Capped (p.1.2.length + 1) (pow2Capped (p.1.2.length + 1) p.1.1.length)))
        (encPair (encPair encBits encBits) encBits) encBool :=
      ComputableInPolyTime.decide_eq' hwlen htarget
    have h3 : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × List Bool => decide (p.2 = [true]))
        (encPair (encPair encBits encBits) encBits) encBool := by fun_prop
    exact (ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)).of_enc_eq fun _ => rfl
  have hcert : IsOraclePPTOn (encPair encBits encBits) encBool
      (fun xw => OracleComp.interpret ProbOracleComp.query (prog xw)) := by
    have hq : IsOraclePPTOn (encPair encBits encBits) encBits
        (fun xw : List Bool × List Bool =>
          List.take 1 <$> ProbOracleComp.query
            (spec := fun _ : Unit × List Bool => List Bool) ((), xw.2)) :=
      IsOraclePPTOn.query_take () (.snd encBits encBits) (.const 1)
    have hres := hq.map_with (f := checkFn) hcheck
    have heq : (fun xw => OracleComp.interpret ProbOracleComp.query (prog xw)) =
        (fun xw => checkFn xw <$> (List.take 1 <$> ProbOracleComp.query
          (spec := fun _ : Unit × List Bool => List Bool) ((), xw.2))) := by
      funext xw
      simp [prog, OracleComp.interpret_map, OracleComp.interpret_query]
    rw [heq]
    exact hres
  obtain ⟨_, k, Control, hfin, machine₀, c₀, d₀, htidy⟩ := hcert.oraclePhase
  let : Fintype Control := Fintype.ofFinite Control
  let machine : MultiTapePTM k Bool (Fin (Fintype.card Control)) Unit :=
    machine₀.relabel (Fintype.equivFin Control)
  let cW : ℕ := 1
  let dW : ℕ := 2
  let cT : ℕ := max 1 (c₀ * 8 ^ d₀)
  let dT : ℕ := 2 * d₀ + 2
  have h3le4 : ∀ n, 3 ^ (2 ^ n) ≤ 2 ^ (2 * 2 ^ n) := fun n => by
    calc 3 ^ (2 ^ n) ≤ 4 ^ (2 ^ n) := Nat.pow_le_pow_left (by norm_num) _
      _ = (2 ^ 2) ^ (2 ^ n) := by norm_num
      _ = 2 ^ (2 * 2 ^ n) := by rw [← pow_mul]
  have hstep_le : ∀ (x w : List Bool), w.length ≤ cW * 2 ^ (dW * 2 ^ x.length) →
      c₀ * ((encPair encBits encBits (x, w)).length + 1) ^ d₀ ≤ cT * 2 ^ (dT * 2 ^ x.length) := by
    intro x w hw
    have hx_le : x.length ≤ 2 ^ x.length := Nat.le_of_lt Nat.lt_two_pow_self
    have hpow2 : 2 ^ x.length ≤ 2 ^ (2 * 2 ^ x.length) :=
      Nat.le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hpair_le : (encPair encBits encBits (x, w)).length + 1 ≤ 8 * 2 ^ (2 * 2 ^ x.length) := by
      have hlen : (encPair encBits encBits (x, w)).length = 2 * x.length + 1 + w.length := by
        simp [encPair_apply, encBits_apply, frame]; omega
      have h1 : 1 ≤ 2 ^ (2 * 2 ^ x.length) := Nat.one_le_two_pow
      dsimp only [cW, dW] at hw
      omega
    calc c₀ * ((encPair encBits encBits (x, w)).length + 1) ^ d₀
        ≤ c₀ * (8 * 2 ^ (2 * 2 ^ x.length)) ^ d₀ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpair_le d₀)
      _ = (c₀ * 8 ^ d₀) * 2 ^ ((2 * d₀) * 2 ^ x.length) := by
          rw [mul_pow, ← pow_mul]; ring_nf
      _ ≤ cT * 2 ^ (dT * 2 ^ x.length) := by
          refine Nat.mul_le_mul (le_max_right _ _)
            (Nat.pow_le_pow_right (by norm_num) ?_)
          dsimp only [dT]
          exact Nat.mul_le_mul_right _ (by omega)
  have htarget_iff : ∀ (n l : ℕ),
      l = pow3Capped (l + 1) (pow2Capped (l + 1) n) ↔ l = 3 ^ (2 ^ n) := by
    intro n l
    rw [pow3Capped_eq, pow2Capped_eq]
    constructor
    · intro h
      have hle : 2 ^ n ≤ l + 1 := by
        by_contra hgt
        have hmin : min (2 ^ n) (l + 1) = l + 1 := min_eq_right (by omega)
        rw [hmin] at h
        have h3pow : l + 1 ≤ 3 ^ (l + 1) := by
          have := Nat.lt_two_pow_self (n := l + 1)
          have h23 : 2 ^ (l + 1) ≤ 3 ^ (l + 1) := Nat.pow_le_pow_left (by norm_num) _
          omega
        omega
      rw [min_eq_left hle] at h
      omega
    · rintro rfl
      have hle : 2 ^ n ≤ 3 ^ (2 ^ n) + 1 := by
        have := Nat.lt_two_pow_self (n := 2 ^ n)
        have h23 : 2 ^ (2 ^ n) ≤ 3 ^ (2 ^ n) := Nat.pow_le_pow_left (by norm_num) _
        omega
      rw [min_eq_left hle]
      omega
  have hrun_eval : ∀ (x w : List Bool) (fuel : ℕ),
      c₀ * ((encPair encBits encBits (x, w)).length + 1) ^ d₀ ≤ fuel →
      runOracleMachine O machine fuel (encPair encBits encBits (x, w)) =
        encBool (checkFn (x, w) (List.take 1 (languageOracle O ((), w)))) := by
    intro x w fuel hfuel
    let inp := encPair encBits encBits (x, w)
    have hcert_eq :=
      ((htidy (x, w)).mono hfuel).runOracle
        (fun q (s : Unit) => PMF.pure (languageOracle O q, s)) ()
    rw [ProbOracleComp.runWith_eq_run_interpret,
      ProbOracleComp.runWith_eq_run_interpret] at hcert_eq
    have hrhs :
        (OracleComp.interpret
            (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
              (fun q (s : Unit) => PMF.pure (languageOracle O q, s)))
            (encBool <$> OracleComp.interpret ProbOracleComp.query (prog (x, w)))).run () =
        PMF.pure (encBool (checkFn (x, w) (List.take 1 (languageOracle O ((), w)))), ()) := by
      simp only [prog, OracleComp.interpret_map, OracleComp.interpret_query,
        ProbOracleComp.interpret_query, StateT.run_map, PMF.monad_map_eq_map]
      simp [StateT.run]
    have hmem := MultiTapePTM.mem_support_runConfigFrom_pure_stateM machine₀ false
      (fun q (s : Unit) => (languageOracle O q, s)) () fuel (machine₀.initialConfig inp)
    rw [ProbOracleComp.runWith_eq_run_interpret] at hmem
    have hmemOut :
        ((OracleComp.interpret (m := StateM Unit)
            (fun q => ((fun (s : Unit) => (languageOracle O q, s)) : StateM Unit _))
            (machine₀.run (pure false)
              (fun op word => OracleComp.query
                (spec := fun _ : Unit × List Bool => List Bool) (op, word))
              fuel inp)).run ()).1 =
          encBool (checkFn (x, w) (List.take 1 (languageOracle O ((), w)))) := by
      have hsup :
          ((OracleComp.interpret (m := StateM Unit)
              (fun q => ((fun (s : Unit) => (languageOracle O q, s)) : StateM Unit _))
              (machine₀.run (pure false)
                (fun op word => OracleComp.query
                  (spec := fun _ : Unit × List Bool => List Bool) (op, word))
                fuel inp)).run ()) ∈
            PMF.support (PMF.pure
              (encBool (checkFn (x, w) (List.take 1 (languageOracle O ((), w)))), ())) := by
        rw [← hrhs, ← hcert_eq]
        simp only [MultiTapePTM.runOracle, MultiTapePTM.run, MultiTapePTM.runFrom,
          OracleComp.interpret_map, StateT.run_map, PMF.monad_map_eq_map,
          PMF.mem_support_map_iff]
        exact ⟨_, hmem, rfl⟩
      rw [PMF.mem_support_pure_iff] at hsup
      exact congrArg Prod.fst hsup
    have hstateless :
        ((OracleComp.interpret (m := StateM Unit)
            (fun q => ((fun (s : Unit) => (languageOracle O q, s)) : StateM Unit _))
            (machine₀.run (pure false)
              (fun op word => OracleComp.query
                (spec := fun _ : Unit × List Bool => List Bool) (op, word))
              fuel inp)).run ()).1 =
          OracleComp.interpret (m := Id) (languageOracle O)
            (machine₀.run (pure false)
              (fun op word => OracleComp.query
                (spec := fun _ : Unit × List Bool => List Bool) (op, word))
              fuel inp) :=
      congrArg Prod.fst (OracleComp.run_interpret_stateless (m := Id) (languageOracle O)
        (machine₀.run (pure false)
          (fun op word => OracleComp.query
            (spec := fun _ : Unit × List Bool => List Bool) (op, word))
          fuel inp) ())
    have hrelabel :
        machine.run (pure false)
            (fun op word => OracleComp.query
              (spec := fun _ : Unit × List Bool => List Bool) (op, word)) fuel inp =
          machine₀.run (pure false)
            (fun op word => OracleComp.query
              (spec := fun _ : Unit × List Bool => List Bool) (op, word)) fuel inp := by
      rw [MultiTapePTM.run, MultiTapePTM.initialConfig_relabel, MultiTapePTM.runFrom_relabel,
        ← MultiTapePTM.run]
    rw [runOracleMachine_eq, hrelabel, ← hstateless]
    exact hmemOut
  refine ⟨k, Fintype.card Control, cW, dW, cT, dT, machine, fun x => ?_⟩
  simp only [tallyNEELang, Set.mem_ofPred_eq, encBits_apply]
  constructor
  · rintro ⟨hx, w, hwO, hwLen⟩
    have hw_le : w.length ≤ cW * 2 ^ (dW * 2 ^ x.length) := by
      dsimp only [cW, dW]
      rw [hwLen, one_mul]
      exact h3le4 x.length
    refine ⟨w, hw_le, ?_⟩
    rw [hrun_eval x w _ (hstep_le x w hw_le)]
    have hall : x.all (!·) = true := List.all_eq_true.mpr (fun b hb => by simp [hx b hb])
    have ht : w.length = pow3Capped (w.length + 1) (pow2Capped (w.length + 1) x.length) :=
      (htarget_iff x.length w.length).mpr hwLen
    have hrep : List.take 1 (languageOracle O ((), w)) = [true] := by
      rw [languageOracle_apply]; simp [hwO]
    simp only [checkFn, hall, ← ht, hrep, decide_true, Bool.and_self, encBool_apply]
  · rintro ⟨w, hw_le, hacc⟩
    rw [hrun_eval x w _ (hstep_le x w hw_le)] at hacc
    have hchk : checkFn (x, w) (List.take 1 (languageOracle O ((), w))) = true := by
      cases h : checkFn (x, w) (List.take 1 (languageOracle O ((), w)))
      · simp [h, encBool_apply] at hacc
      · rfl
    simp only [checkFn, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hchk
    refine ⟨fun b hb => hchk.1.1 b hb, w, ?_, (htarget_iff x.length w.length).mp hchk.1.2⟩
    have hrep := hchk.2
    rw [languageOracle_apply] at hrep
    by_contra hnot
    simp [hnot] at hrep

/-! ### Double-exponential machine enumerations (`NEECandidate`, `EECandidate`) -/

/-- A nondeterministic double-exponential oracle verifier candidate
`(k, m, machine, cW, dW, cT, dT)` with witness length bound `cW * 2 ^ (dW * 2 ^ n)` and clock
`cT * 2 ^ (dT * 2 ^ n)`. -/
abbrev NEECandidate :=
  Σ k m : ℕ, MultiTapePTM k Bool (Fin m) Unit × (ℕ × ℕ) × (ℕ × ℕ)

/-- Double-exponential witness length bound `cW * 2 ^ (dW * 2 ^ n)` of `nc`. -/
@[expose] def NEECandidate.wBound (nc : NEECandidate) (n : ℕ) : ℕ :=
  nc.2.2.2.1.1 * 2 ^ (nc.2.2.2.1.2 * 2 ^ n)

/-- Double-exponential step bound `cT * 2 ^ (dT * 2 ^ n)` of `nc`. -/
@[expose] def NEECandidate.clock (nc : NEECandidate) (n : ℕ) : ℕ :=
  nc.2.2.2.2.1 * 2 ^ (nc.2.2.2.2.2 * 2 ^ n)

/-- Exponent multiplier `dT` in the double-exponential clock of `nc`. -/
@[expose] def NEECandidate.deg (nc : NEECandidate) : ℕ :=
  nc.2.2.2.2.2

/-- Acceptance predicate of `nc` on input `x` and witness `w` with oracle `O`. -/
@[expose] def NEECandidate.accepts (O : Set (List Bool)) (nc : NEECandidate)
    (x w : List Bool) : Prop :=
  w.length ≤ nc.wBound x.length ∧
    runOracleMachine O nc.2.2.1 (nc.clock x.length) (encPair encBits encBits (x, w)) = [true]

/-- Language accepted by `nc` relative to oracle `O`. -/
@[expose] def NEECandidate.lang (O : Set (List Bool)) (nc : NEECandidate) : Set (List Bool) :=
  {x | ∃ w, nc.accepts O x w}

/-- Oracle queries made by `nc` on `(x, w)` with oracle `O`. -/
@[expose] noncomputable def NEECandidate.queries (O : Set (List Bool)) (nc : NEECandidate)
    (x w : List Bool) : List (List Bool) :=
  oracleQueries O nc.2.2.1 (nc.clock x.length) (encPair encBits encBits (x, w))

theorem NEECandidate.queries_eq (O : Set (List Bool)) (nc : NEECandidate) (x w : List Bool) :
    nc.queries O x w =
      oracleQueries O nc.2.2.1 (nc.clock x.length) (encPair encBits encBits (x, w)) := rfl

theorem NEECandidate.accepts_congr_queries {O O' : Set (List Bool)} {nc : NEECandidate}
    {x w : List Bool} (h : ∀ q ∈ nc.queries O x w, q ∈ O ↔ q ∈ O') :
    nc.accepts O x w ↔ nc.accepts O' x w := by
  simp only [NEECandidate.accepts, runOracleMachine_congr_queries nc.2.2.1 _ _ h]

theorem nonempty_neeCandidate : Nonempty NEECandidate :=
  let ⟨k, m, machine, _, _⟩ := Classical.choice nonempty_oracleCandidate
  ⟨⟨k, m, machine, (0, 0), (0, 0)⟩⟩

private theorem countable_neeCandidate : Countable NEECandidate := by
  have : ∀ k m : ℕ, Countable (MultiTapePTM k Bool (Fin m) Unit) :=
    fun k m => by infer_instance
  infer_instance

/-- Surjective enumeration of `NEECandidate` where every candidate `nc` appears at an index
`idx ≥ nc.deg` (its time-exponent multiplier `dT`). -/
noncomputable def enumNEECandidate (n : ℕ) : NEECandidate :=
  have _ := nonempty_neeCandidate
  have _ := countable_neeCandidate
  (Classical.choose (exists_surjective_nat NEECandidate)) (Nat.unpair n).1

theorem exists_index_ge_deg_enumNEECandidate (nc : NEECandidate) :
    ∃ idx, nc.deg ≤ idx ∧ enumNEECandidate idx = nc := by
  have := nonempty_neeCandidate
  have := countable_neeCandidate
  obtain ⟨a, ha⟩ := Classical.choose_spec (exists_surjective_nat NEECandidate) nc
  refine ⟨Nat.pair a nc.deg, Nat.right_le_pair a nc.deg, ?_⟩
  simp only [enumNEECandidate, Nat.unpair_pair, ha]

theorem exists_neeCandidate_of_mem_NEEWithOracle {O : Set (List Bool)} {L : Set (List Bool)}
    (hL : L ∈ NEEWithOracle O encBits) :
    ∃ idx, (enumNEECandidate idx).deg ≤ idx ∧ (enumNEECandidate idx).lang O = L := by
  obtain ⟨k, m, cW, dW, cT, dT, machine, hspec⟩ := hL
  let nc : NEECandidate := ⟨k, m, machine, (cW, dW), (cT, dT)⟩
  obtain ⟨idx, hdeg, hidx⟩ := exists_index_ge_deg_enumNEECandidate nc
  refine ⟨idx, hidx.symm ▸ hdeg, ?_⟩
  ext x
  rw [hidx]
  exact (hspec x).symm

/-- A deterministic double-exponential oracle decider candidate `(k, m, machine, c, d)`. -/
abbrev EECandidate :=
  Σ k m : ℕ, MultiTapePTM k Bool (Fin m) Unit × ℕ × ℕ

/-- Double-exponential step bound `c * 2 ^ (d * 2 ^ n)` of `dc`. -/
@[expose] def EECandidate.clock (dc : EECandidate) (n : ℕ) : ℕ :=
  dc.2.2.2.1 * 2 ^ (dc.2.2.2.2 * 2 ^ n)

/-- Exponent multiplier `d` in the double-exponential clock of `dc`. -/
@[expose] def EECandidate.deg (dc : EECandidate) : ℕ :=
  dc.2.2.2.2

/-- Acceptance predicate of `dc` on input `x` with oracle `O`. -/
@[expose] def EECandidate.accepts (O : Set (List Bool)) (dc : EECandidate) (x : List Bool) : Prop :=
  runOracleMachine O dc.2.2.1 (dc.clock x.length) x = [true]

/-- Oracle queries made by `dc` on input `x` with oracle `O`. -/
@[expose] noncomputable def EECandidate.queries (O : Set (List Bool)) (dc : EECandidate)
    (x : List Bool) : List (List Bool) :=
  oracleQueries O dc.2.2.1 (dc.clock x.length) x

theorem EECandidate.queries_eq (O : Set (List Bool)) (dc : EECandidate) (x : List Bool) :
    dc.queries O x = oracleQueries O dc.2.2.1 (dc.clock x.length) x := rfl

theorem EECandidate.accepts_congr_queries {O O' : Set (List Bool)} {dc : EECandidate}
    {x : List Bool} (h : ∀ q ∈ dc.queries O x, q ∈ O ↔ q ∈ O') :
    dc.accepts O x ↔ dc.accepts O' x := by
  simp only [EECandidate.accepts, runOracleMachine_congr_queries dc.2.2.1 _ _ h]

theorem nonempty_eeCandidate : Nonempty EECandidate :=
  let ⟨k, m, machine, _, _⟩ := Classical.choice nonempty_oracleCandidate
  ⟨⟨k, m, machine, 0, 0⟩⟩

private theorem countable_eeCandidate : Countable EECandidate := by
  have : ∀ k m : ℕ, Countable (MultiTapePTM k Bool (Fin m) Unit) :=
    fun k m => by infer_instance
  infer_instance

/-- Surjective enumeration of `EECandidate` where every candidate `dc` appears at an index
`idx ≥ dc.deg`. -/
noncomputable def enumEECandidate (n : ℕ) : EECandidate :=
  have _ := nonempty_eeCandidate
  have _ := countable_eeCandidate
  (Classical.choose (exists_surjective_nat EECandidate)) (Nat.unpair n).1

theorem exists_index_ge_deg_enumEECandidate (dc : EECandidate) :
    ∃ idx, dc.deg ≤ idx ∧ enumEECandidate idx = dc := by
  have := nonempty_eeCandidate
  have := countable_eeCandidate
  obtain ⟨a, ha⟩ := Classical.choose_spec (exists_surjective_nat EECandidate) dc
  refine ⟨Nat.pair a dc.deg, Nat.right_le_pair a dc.deg, ?_⟩
  simp only [enumEECandidate, Nat.unpair_pair, ha]

theorem exists_eeCandidate_of_mem_EEWithOracle {O : Set (List Bool)} {L : Set (List Bool)}
    (hL : L ∈ EEWithOracle O encBits) :
    ∃ idx, (enumEECandidate idx).deg ≤ idx ∧
      ∀ x, x ∈ L ↔ (enumEECandidate idx).accepts O x := by
  obtain ⟨k, m, c, d, machine, hspec⟩ := hL
  let dc : EECandidate := ⟨k, m, machine, c, d⟩
  obtain ⟨idx, hdeg, hidx⟩ := exists_index_ge_deg_enumEECandidate dc
  refine ⟨idx, hidx.symm ▸ hdeg, fun x => ?_⟩
  rw [hidx]
  exact hspec x

/-- Total polynomial degree `(dW + 1) * dM` of `mc.stepBound n`. -/
@[expose] def NPCandidate.totalDeg (mc : NPCandidate) : ℕ :=
  (mc.2.2 + 1) * mc.1.2.2.2.2

theorem NPCandidate.totalDeg_eq (mc : NPCandidate) :
    mc.totalDeg = (mc.2.2 + 1) * mc.1.2.2.2.2 := rfl

/-- Enumeration of `NPCandidate` where every `mc` appears at an index `idx ≥ mc.totalDeg`. -/
@[expose] noncomputable def enumNPCandidateLarge (n : ℕ) : NPCandidate :=
  enumNPCandidate (Nat.unpair n).1

theorem exists_index_ge_totalDeg_enumNPCandidateLarge (mc : NPCandidate) :
    ∃ idx, mc.totalDeg ≤ idx ∧ enumNPCandidateLarge idx = mc := by
  obtain ⟨a, ha⟩ := enumNPCandidate_surjective mc
  refine ⟨Nat.pair a mc.totalDeg, Nat.right_le_pair a mc.totalDeg, ?_⟩
  simp only [enumNPCandidateLarge, Nat.unpair_pair, ha]

/-! ### Universal unary-length codewords `vWord12` and proof-system codewords `codeword` -/

/-- The fixed `K`-encoding of `E^O` chosen from `exists_vWord`. -/
@[expose] noncomputable def vWord12 : ℕ → List Bool := Classical.choose exists_vWord

/-- Polynomial degree `eV12 ≥ 2` bounding `(vWord12 n).length`. -/
@[expose] noncomputable def eV12 : ℕ := Classical.choose (Classical.choose_spec exists_vWord)

/-- Polynomial leading coefficient `CV12` bounding `(vWord12 n).length`. -/
@[expose] noncomputable def CV12 : ℕ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec exists_vWord))

private theorem vWord12_spec :
    2 ≤ eV12 ∧
    ComputableInPolyTime vWord12 encUnary encBits ∧
    (∀ n, (vWord12 n).length ≤ CV12 * (n + 1) ^ eV12) ∧
    ∀ (O : Set (List Bool)) (n : ℕ), vWord12 n ∈ K O ↔ ∃ w ∈ O, w.length = n :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec exists_vWord))

theorem two_le_eV12 : 2 ≤ eV12 := vWord12_spec.1

theorem computableInPolyTime_vWord12 : ComputableInPolyTime vWord12 encUnary encBits :=
  vWord12_spec.2.1

theorem length_vWord12_le (n : ℕ) : (vWord12 n).length ≤ CV12 * (n + 1) ^ eV12 :=
  vWord12_spec.2.2.1 n

theorem vWord12_mem_K_iff (O : Set (List Bool)) (n : ℕ) :
    vWord12 n ∈ K O ↔ ∃ w ∈ O, w.length = n :=
  vWord12_spec.2.2.2 O n

/-- Padding parameter for proof-system codeword `codeword i x y`:
`max(2, F_i.clock |x|) ^ (4 * (i + 1) * (eV12 + 1))`. -/
@[expose] noncomputable def codePad (i : ℕ) (x : List Bool) : ℕ :=
  (max 2 ((enumOracleCandidate i).clock x.length)) ^ (4 * (i + 1) * (eV12 + 1))

theorem codePad_eq (i : ℕ) (x : List Bool) :
    codePad i x = (max 2 ((enumOracleCandidate i).clock x.length)) ^ (4 * (i + 1) * (eV12 + 1)) :=
  rfl

/-- Even-length injective codeword `c(i, x, y)` encoding an `F_i`-proof `(x, y)` into the oracle.
The trailing padding has odd length `2 * codePad i x + 1` so that together with the odd-length
frame prefix the total codeword length is always even. -/
@[expose] noncomputable def codeword (i : ℕ) (x y : List Bool) : List Bool :=
  encPair encBits encBits
    (encPair encUnary (encPair encBits encBits) (i, (x, y)),
      List.replicate (2 * codePad i x + 1) true)

theorem codeword_eq (i : ℕ) (x y : List Bool) :
    codeword i x y =
      encPair encBits encBits
        (encPair encUnary (encPair encBits encBits) (i, (x, y)),
          List.replicate (2 * codePad i x + 1) true) := rfl

theorem length_codeword_even (i : ℕ) (x y : List Bool) : (codeword i x y).length % 2 = 0 := by
  have hfr : ∀ w : List Bool, (frame w).length = 2 * w.length + 1 := fun w => by
    simp [frame, List.length_flatMap]
    omega
  simp only [codeword, encPair_apply, encBits_apply, List.length_append, hfr, List.length_replicate]
  omega

theorem codeword_injective :
    Function.Injective (fun t : ℕ × List Bool × List Bool => codeword t.1 t.2.1 t.2.2) := by
  intro ⟨i₁, x₁, y₁⟩ ⟨i₂, x₂, y₂⟩ h
  have h1 := (encPair encBits encBits).injective h
  have h2 := (encPair encUnary (encPair encBits encBits)).injective (congrArg Prod.fst h1)
  cases h2
  rfl

theorem two_mul_codePad_lt_length_codeword (i : ℕ) (x y : List Bool) :
    2 * codePad i x < (codeword i x y).length := by
  simp only [codeword, encPair_apply, encBits_apply, List.length_append, List.length_replicate]
  omega

theorem clock_lt_length_codeword (i : ℕ) (x y : List Bool) :
    (enumOracleCandidate i).clock x.length < (codeword i x y).length := by
  have h1 : 1 ≤ 4 * (i + 1) * (eV12 + 1) := by
    have := two_le_eV12
    nlinarith
  have h2 : (enumOracleCandidate i).clock x.length ≤
      max 2 ((enumOracleCandidate i).clock x.length) := le_max_right _ _
  have h3 : max 2 ((enumOracleCandidate i).clock x.length) ≤ codePad i x := by
    unfold codePad
    exact le_self_pow₀ (by omega) (by omega)
  have h4 := two_mul_codePad_lt_length_codeword i x y
  omega

theorem two_mul_clock_sq_le_length_codeword (i : ℕ) (x y : List Bool) :
    2 * ((enumOracleCandidate i).clock x.length) ^ 2 ≤ (codeword i x y).length := by
  have h1 : 2 ≤ 4 * (i + 1) * (eV12 + 1) := by
    have := two_le_eV12
    nlinarith
  have h2 : ((enumOracleCandidate i).clock x.length) ^ 2 ≤ codePad i x := by
    unfold codePad
    exact (Nat.pow_le_pow_left (le_max_right 2 _) 2).trans
      (Nat.pow_le_pow_right (by omega) h1)
  have h3 := two_mul_codePad_lt_length_codeword i x y
  omega

theorem computableInPolyTime_codeword (i : ℕ) :
    ComputableInPolyTime (fun p : List Bool × List Bool => codeword i p.1 p.2)
      (encPair encBits encBits) encBits := by
  let F := enumOracleCandidate i
  have hpad_poly : ComputableInPolyTime (fun p : List Bool × List Bool => 2 * codePad i p.1 + 1)
      (encPair encBits encBits) encUnary := by
    have hxlen : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length)
        (encPair encBits encBits) encUnary :=
      ComputableInPolyTime.length_bits.comp (.fst encBits encBits)
    have hclock : ComputableInPolyTime (fun p : List Bool × List Bool => F.clock p.1.length)
        (encPair encBits encBits) encUnary := by
      have hp : ComputableInPolyTime
          (fun n : ℕ => (Polynomial.C F.2.2.2.1 * (Polynomial.X + 1) ^ F.2.2.2.2).eval n)
          encUnary encUnary := ComputableInPolyTime.unary_eval _
      exact (hp.comp hxlen).of_enc_eq fun p => by
        simp [F, OracleCandidate.clock_eq, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    have hmax : ComputableInPolyTime
        (fun p : List Bool × List Bool => max 2 (F.clock p.1.length))
        (encPair encBits encBits) encUnary :=
      ComputableInPolyTime.unary_max.comp ((ComputableInPolyTime.const 2).prod hclock)
    have hpow : ComputableInPolyTime
        (fun n : ℕ => (Polynomial.X ^ (4 * (i + 1) * (eV12 + 1))).eval n)
        encUnary encUnary := ComputableInPolyTime.unary_eval _
    have hcp : ComputableInPolyTime (fun p : List Bool × List Bool => codePad i p.1)
        (encPair encBits encBits) encUnary :=
      (hpow.comp hmax).of_enc_eq fun p => by simp [codePad, F]
    have h2cp : ComputableInPolyTime (fun p : List Bool × List Bool => 2 * codePad i p.1)
        (encPair encBits encBits) encUnary :=
      (ComputableInPolyTime.unary_add.comp (hcp.prod hcp)).of_enc_eq fun p => by
        simp [encUnary_apply]; omega
    exact ComputableInPolyTime.unary_add.comp (h2cp.prod (.const 1))
  have hrep : ComputableInPolyTime
      (fun p : List Bool × List Bool => List.replicate (2 * codePad i p.1 + 1) true)
      (encPair encBits encBits) encBits :=
    hpad_poly.of_enc_eq fun _ => by simp [encBits_apply, encUnary_apply]
  have hcore : ComputableInPolyTime
      (fun p : List Bool × List Bool => encPair encUnary (encPair encBits encBits) (i, (p.1, p.2)))
      (encPair encBits encBits) encBits := by
    have h1 : ComputableInPolyTime
        (fun p : List Bool × List Bool => (i, p))
        (encPair encBits encBits) (encPair encUnary (encPair encBits encBits)) :=
      (ComputableInPolyTime.const i).prod ComputableInPolyTime.id'
    exact h1.of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp hcore) hrep).of_enc_eq
    fun p => by simp [codeword, encPair_apply, encBits_apply]

/-! ### Arithmetic disjointness of the three length classes -/

theorem prime_pow_odd {p k : ℕ} (hp : Nat.Prime p) (hp41 : 41 ≤ p) : (p ^ k) % 2 = 1 := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hp_odd]

theorem three_pow_two_pow_odd (n : ℕ) : (3 ^ (2 ^ n)) % 2 = 1 := by
  have h3 : ∀ m, (3 ^ m) % 2 = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih]
  exact h3 (2 ^ n)

theorem prime_pow_ne_three_pow {p k m : ℕ} (hp : Nat.Prime p) (hp41 : 41 ≤ p) (hk : 1 ≤ k) :
    p ^ k ≠ 3 ^ m := by
  intro heq
  have hdvd : p ∣ 3 ^ m := heq ▸ dvd_pow_self p (by omega)
  have hdvd3 : p ∣ 3 := hp.dvd_of_dvd_pow hdvd
  have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd3
  omega

theorem prime_pow_eq_iff {p₁ p₂ k₁ k₂ : ℕ} (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂)
    (hk₁ : 1 ≤ k₁) (_hk₂ : 1 ≤ k₂) (heq : p₁ ^ k₁ = p₂ ^ k₂) : p₁ = p₂ ∧ k₁ = k₂ := by
  have hdvd : p₁ ∣ p₂ ^ k₂ := heq ▸ dvd_pow_self p₁ (by omega)
  have hdvd2 : p₁ ∣ p₂ := hp₁.dvd_of_dvd_pow hdvd
  have hp_eq : p₁ = p₂ := (hp₂.eq_one_or_self_of_dvd p₁ hdvd2).resolve_left hp₁.ne_one
  subst hp_eq
  exact ⟨rfl, Nat.pow_right_injective hp₁.two_le heq⟩

theorem three_pow_two_pow_injective : Function.Injective (fun n : ℕ => 3 ^ (2 ^ n)) := by
  intro n₁ n₂ h
  have h1 := Nat.pow_right_injective (by norm_num : 2 ≤ 3) h
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) h1

end Papers.lipics_stacs_2020_9
