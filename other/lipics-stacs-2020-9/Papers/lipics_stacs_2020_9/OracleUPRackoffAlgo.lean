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

public import Papers.lipics_stacs_2020_9.OracleUPHelpers
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Oracle.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Foundations.Data.BitString.ShortWords

/-!
# Rackoff's Polynomial-Time Oracle Algorithm: Program and PPT Certificates

Defines the PSPACE prefix-search query language `rackoffLang`, the iterative query-learning
oracle algorithm `rackoffProg`, and certifies that `rackoffProg` runs in strict oracle polynomial
time (`isOraclePPTOn_rackoffProg`).
-/

public section

namespace Papers.lipics_stacs_2020_9

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapePTM Probability

/-! ### Encoding and decoding Rackoff's candidate word lists -/

/-- Mode filter on candidate oracle words: `0` requires leading `false`, `1` requires leading
`true`, and any other mode allows arbitrary words. -/
@[expose] def modeOk (mode : ℕ) (u : List Bool) : Bool :=
  if mode = 0 then u.headD true == false
  else if mode = 1 then u.headD false == true
  else true

/-- Characterizing equation for `modeOk`. -/
theorem modeOk_eq (mode : ℕ) (u : List Bool) :
    modeOk mode u =
      (if mode = 0 then u.headD true == false
       else if mode = 1 then u.headD false == true
       else true) := rfl

/-- Encode the `i`-th slot of a Rackoff candidate list `U` of length-`L` words. -/
@[expose] def encodeRackoffBlock (L : ℕ) (U : List (List Bool)) (i : ℕ) : List Bool :=
  match U[i]? with
  | some u => true :: u
  | none => false :: List.replicate L false

/-- Encode up to `cnt` candidate oracle words of length `L` together with a witness `w`. -/
@[expose] def encodeRackoffCand (cnt L : ℕ) (U : List (List Bool)) (w : List Bool) : List Bool :=
  (List.range cnt).flatMap (encodeRackoffBlock L U) ++ w

private theorem length_encodeRackoffBlock {L : ℕ} {U : List (List Bool)}
    (hU : ∀ u ∈ U, u.length = L) (i : ℕ) :
    (encodeRackoffBlock L U i).length = L + 1 := by
  unfold encodeRackoffBlock
  cases h : U[i]? with
  | none => simp
  | some u =>
    have hmem : u ∈ U := List.mem_of_getElem? h
    simp [hU u hmem]

private theorem length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ a ∈ l, (f a).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hf a (List.mem_cons_self ..), ih (fun b hb => hf b (List.mem_cons_of_mem _ hb))]
    ring

private theorem drop_take_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ a ∈ l, (f a).length = k) (tail : List β) (i : ℕ) (hi : i < l.length) :
    (((l.flatMap f) ++ tail).drop (i * k)).take k = f l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [Nat.zero_mul, List.drop_zero, List.flatMap_cons, List.append_assoc,
        List.getElem_cons_zero]
      exact List.take_left' (hf a (List.mem_cons_self ..))
    | succ i =>
      have ha : (f a).length = k := hf a (List.mem_cons_self ..)
      simp only [List.flatMap_cons, List.append_assoc, List.getElem_cons_succ]
      rw [show (i + 1) * k = k + i * k by ring, ← List.drop_drop, List.drop_left' ha]
      exact ih (fun b hb => hf b (List.mem_cons_of_mem _ hb)) i (by simpa using hi)

theorem length_encodeRackoffCand {cnt L : ℕ} {U : List (List Bool)} {w : List Bool}
    (hU : ∀ u ∈ U, u.length = L) :
    (encodeRackoffCand cnt L U w).length = cnt * (L + 1) + w.length := by
  unfold encodeRackoffCand
  rw [List.length_append,
    length_flatMap_const _ _ (L + 1) (fun i _ => length_encodeRackoffBlock hU i),
    List.length_range]

theorem decodeRackoffCand_encodeRackoffCand {cnt L mode : ℕ} {ruledOut : List (List Bool)}
    {U : List (List Bool)} {w : List Bool}
    (hUlen : U.length ≤ cnt)
    (hU : ∀ u ∈ U, u.length = L ∧ u ∉ ruledOut ∧ modeOk mode u = true) :
    decodeRackoffCand cnt L mode ruledOut (encodeRackoffCand cnt L U w) = (U, w) := by
  have hUeq : ∀ u ∈ U, u.length = L := fun u hu => (hU u hu).1
  have hprefixLen : ((List.range cnt).flatMap (encodeRackoffBlock L U)).length = cnt * (L + 1) := by
    rw [length_flatMap_const _ _ (L + 1) (fun i _ => length_encodeRackoffBlock hUeq i),
      List.length_range]
  have hraw : (List.range cnt).map
      (fun i => ((encodeRackoffCand cnt L U w).drop (i * (L + 1))).take (L + 1)) =
      (List.range cnt).map (encodeRackoffBlock L U) := by
    apply List.map_congr_left
    intro i hi
    have hilt : i < (List.range cnt).length := by simpa using hi
    have h := drop_take_flatMap_const (List.range cnt) (encodeRackoffBlock L U) (L + 1)
      (fun j _ => length_encodeRackoffBlock hUeq j) w i hilt
    simpa [encodeRackoffCand] using h
  have hact : (((List.range cnt).map (encodeRackoffBlock L U)).filter
      (fun blk => blk.headD false)).map List.tail = U := by
    have haux : ∀ k ≤ cnt, U.length ≤ k →
        (((List.range k).map (encodeRackoffBlock L U)).filter
          (fun blk => blk.headD false)).map List.tail = U := by
      intro k _ hk
      induction k with
      | zero =>
        have hnil : U = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp [hnil]
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.filter_append, List.map_append]
        by_cases hlt : k < U.length
        · have hEq : U.length = k + 1 := by omega
          have hblk : encodeRackoffBlock L U k = true :: U[k] := by
            simp [encodeRackoffBlock, List.getElem?_eq_getElem hlt]
          have hsub : (((List.range k).map (encodeRackoffBlock L U)).filter
              (fun blk => blk.headD false)).map List.tail = U.take k := by
            have hstep : ∀ n ≤ U.length,
                (((List.range n).map (encodeRackoffBlock L U)).filter
                  (fun blk => blk.headD false)).map List.tail = U.take n := by
              intro n hn
              induction n with
              | zero => simp
              | succ n ih2 =>
                have hnlt : n < U.length := by omega
                rw [List.range_succ, List.map_append, List.filter_append, List.map_append,
                  ih2 (by omega), List.map_singleton]
                have hbn : encodeRackoffBlock L U n = true :: U[n] := by
                  simp [encodeRackoffBlock, List.getElem?_eq_getElem hnlt]
                rw [hbn]
                simp only [List.filter_cons, List.headD_cons, ↓reduceIte, List.filter_nil,
                  List.map_cons, List.tail_cons, List.map_nil]
                rw [← List.take_succ_eq_append_getElem hnlt]
            exact hstep k (by omega)
          rw [hsub, List.map_singleton, hblk]
          simp only [List.filter_cons, List.headD_cons, ↓reduceIte, List.filter_nil, List.map_cons,
            List.tail_cons, List.map_nil]
          rw [← List.take_succ_eq_append_getElem hlt, List.take_of_length_le hEq.le]
        · have hblk : encodeRackoffBlock L U k = false :: List.replicate L false := by
            unfold encodeRackoffBlock
            rw [List.getElem?_eq_none (by omega)]
          rw [ih (by omega) (by omega), List.map_singleton, hblk]
          simp
    exact haux cnt le_rfl hUlen
  have hfilt : U.filter (fun u =>
      decide (u.length = L) && decide (u ∉ ruledOut) &&
        (if mode = 0 then u.headD true == false
         else if mode = 1 then u.headD false == true
         else true)) = U := by
    apply List.filter_eq_self.mpr
    intro u hu
    obtain ⟨hl, hro, hm⟩ := hU u hu
    simpa [hl, hro, modeOk] using hm
  rw [decodeRackoffCand_eq]
  dsimp only
  rw [hraw, hact, hfilt, encodeRackoffCand, List.drop_left' hprefixLen]

theorem mem_decodeRackoffCand_fst {cnt L mode : ℕ} {ruledOut : List (List Bool)}
    {z u : List Bool} (hu : u ∈ (decodeRackoffCand cnt L mode ruledOut z).1) :
    u.length = L ∧ u ∉ ruledOut ∧ modeOk mode u = true := by
  rw [decodeRackoffCand_eq] at hu
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hu
  exact ⟨hu.2.1.1, hu.2.1.2, hu.2.2⟩

theorem length_encList_bits_le (l : List (List Bool)) (L : ℕ)
    (hl : ∀ q ∈ l, q.length = L) :
    (encList encBits l).length = l.length * (2 * L + 1) := by
  induction l with
  | nil => simp [encList_nil]
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, encBits_apply, List.length_cons,
      hl a (List.mem_cons_self ..), ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
    ring

theorem exists_word_with_head_notMem (b : Bool) (L : ℕ) (hL : 1 ≤ L)
    (forbid : List (List Bool)) (hcard : forbid.length < 2 ^ (L - 1)) :
    ∃ w : List Bool, w.length = L ∧ w.head? = some b ∧ w ∉ forbid := by
  obtain ⟨t, htLen, htNot⟩ := BitString.exists_length_eq_notMem
    (forbid.map List.tail) (L - 1) (by simpa using hcard)
  refine ⟨b :: t, by simp [htLen]; omega, rfl, fun hmem => htNot ?_⟩
  exact List.mem_map.mpr ⟨b :: t, hmem, rfl⟩

/-! ### Auxiliary polynomial-time list postprocessors for Rackoff's loop -/

/-- Extract all queried words whose oracle reply was `[true]`. -/
@[expose] def extractFound (pairs : List (List Bool × List Bool)) : List (List Bool) :=
  (pairs.filter fun qr => decide (qr.2 = [true])).map Prod.fst

/-- Extract all queried words whose oracle reply was not `[true]`. -/
@[expose] def extractRuled (pairs : List (List Bool × List Bool)) : List (List Bool) :=
  (pairs.filter fun qr => decide (qr.2 ≠ [true])).map Prod.fst

theorem computableInPolyTime_extractFound :
    ComputableInPolyTime extractFound (encList (encPair encBits encBits)) (encList encBits) := by
  have hfilt : ComputableInPolyTime
      (fun ps : List (List Bool × List Bool) => ps.filter fun qr => decide (qr.2 = [true]))
      (encList (encPair encBits encBits)) (encList (encPair encBits encBits)) :=
    ComputableInPolyTime.filter
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd encBits encBits) (.const [true]))
  exact (ComputableInPolyTime.mapWithInput (f := fun _ (qr : List Bool × List Bool) => qr.1)
    hfilt ((ComputableInPolyTime.fst encBits encBits).comp (.snd _ _))).of_enc_eq fun _ => rfl

theorem computableInPolyTime_extractRuled :
    ComputableInPolyTime extractRuled (encList (encPair encBits encBits)) (encList encBits) := by
  have hfilt : ComputableInPolyTime
      (fun ps : List (List Bool × List Bool) => ps.filter fun qr => decide (qr.2 ≠ [true]))
      (encList (encPair encBits encBits)) (encList (encPair encBits encBits)) :=
    ComputableInPolyTime.filter
      (ComputableInPolyTime.decide_not
        (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd encBits encBits)
          (.const [true])))
  exact (ComputableInPolyTime.mapWithInput (f := fun _ (qr : List Bool × List Bool) => qr.1)
    hfilt ((ComputableInPolyTime.fst encBits encBits).comp (.snd _ _))).of_enc_eq fun _ => rfl

theorem interpret_mapM_query_take (O : Set (List Bool)) [DecidablePred (· ∈ O)]
    (qs : List (List Bool)) :
    OracleComp.interpret (m := Id) (languageOracle O)
      (qs.mapM fun q => List.take 1 <$> OracleComp.query ((), q)) =
    qs.map fun q => if q ∈ O then [true] else [false] := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.mapM_cons, OracleComp.interpret_bind, OracleComp.interpret_map,
      OracleComp.interpret_query, List.map_cons, bind_pure_comp]
    change List.take 1 (languageOracle O ((), q)) ::
        OracleComp.interpret (m := Id) (languageOracle O)
          (qs.mapM fun w => List.take 1 <$> OracleComp.query ((), w)) = _
    rw [ih, languageOracle_apply]
    by_cases hq : q ∈ O <;> simp [hq]

theorem mem_extractFound_zip_iff {O : Set (List Bool)} [DecidablePred (· ∈ O)]
    (qs : List (List Bool)) (q : List Bool) :
    q ∈ extractFound (qs.zip (qs.map fun w => if w ∈ O then [true] else [false])) ↔
      q ∈ qs ∧ q ∈ O := by
  induction qs with
  | nil => simp [extractFound]
  | cons a qs ih =>
    by_cases ha : a ∈ O <;> simp only [extractFound, List.map_cons, List.zip_cons_cons,
      List.filter_cons, ha, ↓reduceIte, decide_true, List.mem_cons] at ih ⊢
    · constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, ha⟩
        · obtain ⟨h1, h2⟩ := ih.mp h
          exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr (ih.mpr ⟨h1, h2⟩)
    · have hne : ([false] : List Bool) ≠ [true] := by simp
      simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := ih.mp h
        exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd h2 ha
        · exact ih.mpr ⟨h1, h2⟩

theorem mem_extractRuled_zip_iff {O : Set (List Bool)} [DecidablePred (· ∈ O)]
    (qs : List (List Bool)) (q : List Bool) :
    q ∈ extractRuled (qs.zip (qs.map fun w => if w ∈ O then [true] else [false])) ↔
      q ∈ qs ∧ q ∉ O := by
  induction qs with
  | nil => simp [extractRuled]
  | cons a qs ih =>
    by_cases ha : a ∈ O <;> simp only [extractRuled, List.map_cons, List.zip_cons_cons,
      List.filter_cons, ha, ↓reduceIte, ne_eq, not_true_eq_false, decide_false,
      List.mem_cons] at ih ⊢
    · constructor
      · intro h
        obtain ⟨h1, h2⟩ := ih.mp h
        exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd ha h2
        · exact ih.mpr ⟨h1, h2⟩
    · have hne : ([false] : List Bool) ≠ [true] := by simp
      simp only [hne, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.mem_cons]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, ha⟩
        · obtain ⟨h1, h2⟩ := ih.mp h
          exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr (ih.mpr ⟨h1, h2⟩)

theorem mem_extractFound_subset {ps : List (List Bool × List Bool)} {q : List Bool}
    (hq : q ∈ extractFound ps) : ∃ r, (q, r) ∈ ps := by
  unfold extractFound at hq
  obtain ⟨⟨a, r⟩, hmem, rfl⟩ := List.mem_map.mp hq
  exact ⟨r, (List.mem_filter.mp hmem).1⟩

theorem mem_extractRuled_subset {ps : List (List Bool × List Bool)} {q : List Bool}
    (hq : q ∈ extractRuled ps) : ∃ r, (q, r) ∈ ps := by
  unfold extractRuled at hq
  obtain ⟨⟨a, r⟩, hmem, rfl⟩ := List.mem_map.mp hq
  exact ⟨r, (List.mem_filter.mp hmem).1⟩

/-! ### Top-level Rackoff algorithm definitions and encodings -/

/-- Parameters for a Rackoff prefix-search query: `((x, (L, mode)), (small, (found, ruledOut)))`. -/
abbrev RackoffPfxPar :=
  (List Bool × (ℕ × ℕ)) × (List (List Bool) × (List (List Bool) × List (List Bool)))

/-- Argument type for the Rackoff PSPACE prefix-search predicate. -/
abbrev RackoffArg := RackoffPfxPar × List Bool

/-- Parameters for a single-mode Rackoff search run: `((x, (L, mode)), small)`. -/
abbrev RackoffRPar := (List Bool × (ℕ × ℕ)) × List (List Bool)

/-- State of a Rackoff search run: `(accepted?, (found, ruledOut))`. -/
abbrev RackoffRState := Bool × (List (List Bool) × List (List Bool))

/-- Canonical bitstring encoding for `RackoffPfxPar`. -/
@[expose] def encRackoffPfxPar : RackoffPfxPar ↪ List Bool :=
  encPair (encPair encBits (encPair encUnary encUnary))
    (encPair (encList encBits) (encPair (encList encBits) (encList encBits)))

/-- Canonical bitstring encoding for `RackoffArg`. -/
@[expose] def encRackoffArg : RackoffArg ↪ List Bool :=
  encPair encRackoffPfxPar encBits

/-- Canonical bitstring encoding for `RackoffRPar`. -/
@[expose] def encRackoffRPar : RackoffRPar ↪ List Bool :=
  encPair (encPair encBits (encPair encUnary encUnary)) (encList encBits)

/-- Canonical bitstring encoding for `RackoffRState`. -/
@[expose] def encRackoffRState : RackoffRState ↪ List Bool :=
  encPair encBool (encPair (encList encBits) (encList encBits))

/-- Step-bound parameter `max 2 (nc.stepBound x.length)` for Rackoff simulation. -/
@[expose] def rackoffT (nc : NPCandidate) (x : List Bool) : ℕ :=
  max 2 (nc.stepBound x.length)

/-- Witness-length parameter `nc.witnessLen x.length` for Rackoff simulation. -/
@[expose] def rackoffW (nc : NPCandidate) (x : List Bool) : ℕ :=
  nc.witnessLen x.length

/-- Largest tower value `≤ rackoffT nc x`. -/
@[expose] def rackoffLstar (nc : NPCandidate) (x : List Bool) : ℕ :=
  largestTowerLe (rackoffT nc x)

/-- Effective critical tower length used by Rackoff's algorithm on input `x`. -/
@[expose] def rackoffLeff (nc : NPCandidate) (bound₀ : ℕ) (x : List Bool) : ℕ :=
  if pow2Capped (4 * rackoffT nc x + 1) (rackoffLstar nc x) ≤ 4 * rackoffT nc x ∨
      rackoffLstar nc x < bound₀
  then rackoffLstar nc x + 1
  else rackoffLstar nc x

/-- Characterizing equation for `rackoffLeff`. -/
theorem rackoffLeff_eq (nc : NPCandidate) (bound₀ : ℕ) (x : List Bool) :
    rackoffLeff nc bound₀ x =
      if pow2Capped (4 * rackoffT nc x + 1) (rackoffLstar nc x) ≤ 4 * rackoffT nc x ∨
          rackoffLstar nc x < bound₀
      then rackoffLstar nc x + 1
      else rackoffLstar nc x := rfl

/-- Bit-length of an encoded Rackoff candidate `(U, w)` for parameter tuple `par`. -/
@[expose] def rackoffKlen (nc : NPCandidate) (par : RackoffPfxPar) : ℕ :=
  rackoffT nc par.1.1 * (par.1.2.1 + 1) + rackoffW nc par.1.1

/-- PSPACE-decidable predicate testing whether suffix `suf` completes `arg.2` to an accepting
hybrid-oracle candidate for `nc`. -/
@[expose] noncomputable def rackoffPred (nc : NPCandidate) (arg : RackoffArg)
    (suf : List Bool) : Bool :=
  let x := arg.1.1.1
  let L := arg.1.1.2.1
  let mode := arg.1.1.2.2
  let small := arg.1.2.1
  let found := arg.1.2.2.1
  let ruledOut := arg.1.2.2.2
  let pref := arg.2
  let Klen := rackoffKlen nc arg.1
  let z := (pref ++ suf).take Klen
  let uw := decodeRackoffCand (rackoffT nc x) L mode ruledOut z
  let xw := encPair encBits encBits (x, uw.2)
  decide (pref.length ≤ Klen) &&
    decide (uw.2.length = rackoffW nc x) &&
    decide (runOracleMachine (hybridOracle oddPSPACE L small (found ++ uw.1))
      nc.1.2.2.1 (nc.stepBound x.length) xw = [true])

/-- Characterizing equation for `rackoffPred`. -/
theorem rackoffPred_eq (nc : NPCandidate) (arg : RackoffArg) (suf : List Bool) :
    rackoffPred nc arg suf =
      (let x := arg.1.1.1
       let L := arg.1.1.2.1
       let mode := arg.1.1.2.2
       let small := arg.1.2.1
       let found := arg.1.2.2.1
       let ruledOut := arg.1.2.2.2
       let pref := arg.2
       let Klen := rackoffKlen nc arg.1
       let z := (pref ++ suf).take Klen
       let uw := decodeRackoffCand (rackoffT nc x) L mode ruledOut z
       let xw := encPair encBits encBits (x, uw.2)
       decide (pref.length ≤ Klen) &&
         decide (uw.2.length = rackoffW nc x) &&
         decide (runOracleMachine (hybridOracle oddPSPACE L small (found ++ uw.1))
           nc.1.2.2.1 (nc.stepBound x.length) xw = [true])) := rfl

/-- Language of prefixes extendable to an accepting hybrid-oracle candidate for `nc`. -/
@[expose] def rackoffLang (nc : NPCandidate) : Set RackoffArg :=
  {arg | ∃ suf : List Bool, suf.length = rackoffKlen nc arg.1 ∧ rackoffPred nc arg suf = true}

/-- Single bit-extension step of prefix search using a PSPACE-oracle reduction `gPSPACE`. -/
@[expose] def rackoffPfxStep (gPSPACE : RackoffArg → List Bool)
    (par : RackoffPfxPar) (pref : List Bool) : WordQueryComp Unit (List Bool) :=
  (fun r => pref ++ [!(decide (r = [true]))]) <$>
    (List.take 1 <$> OracleComp.query ((), gPSPACE (par, pref ++ [false])))

/-- Iterated prefix search recovering a candidate string `z` of length `rackoffKlen nc par`. -/
@[expose] def rackoffPfxSearch (nc : NPCandidate) (gPSPACE : RackoffArg → List Bool)
    (par : RackoffPfxPar) : WordQueryComp Unit (List Bool) :=
  OracleComp.iterate (rackoffKlen nc par) (rackoffPfxStep gPSPACE par) []

/-- Query phase of a single Rackoff round: test `z` on the real oracle and, if it fails, query all
length-`L` words touched during the hybrid execution. -/
@[expose] def rackoffStepQuery (nc : NPCandidate)
    (p : RackoffRPar × RackoffRState) (z : List Bool) : WordQueryComp Unit RackoffRState := do
  let rpar := p.1
  let st := p.2
  let x := rpar.1.1
  let L := rpar.1.2.1
  let mode := rpar.1.2.2
  let small := rpar.2
  let found := st.2.1
  let ruledOut := st.2.2
  let uw := decodeRackoffCand (rackoffT nc x) L mode ruledOut z
  let xw := encPair encBits encBits (x, uw.2)
  let realAns ← oracleTranscript nc.1.2.2.1 xw (nc.stepBound x.length)
  let realAcc :=
    decide (uw.2.length = rackoffW nc x) && decide (nc.1.2.2.1.replayOutput xw realAns = [true])
  if realAcc then
    pure (true, (found, ruledOut))
  else do
    let hybAns ← hybridTranscript nc.1.2.2.1 ((xw, L), (small, found ++ uw.1))
      (nc.stepBound x.length)
    let Q := ((replayQueries nc.1.2.2.1 xw hybAns).take (rackoffT nc x)).filter
      fun q => decide (q.length = L)
    let reps ← Q.mapM fun q => List.take 1 <$> OracleComp.query ((), q)
    let pairs := Q.zip reps
    pure (false, (found ++ extractFound pairs, ruledOut ++ extractRuled pairs))

/-- Characterizing equation for `rackoffStepQuery`. -/
theorem rackoffStepQuery_eq (nc : NPCandidate)
    (p : RackoffRPar × RackoffRState) (z : List Bool) :
    rackoffStepQuery nc p z = (do
      let rpar := p.1
      let st := p.2
      let x := rpar.1.1
      let L := rpar.1.2.1
      let mode := rpar.1.2.2
      let small := rpar.2
      let found := st.2.1
      let ruledOut := st.2.2
      let uw := decodeRackoffCand (rackoffT nc x) L mode ruledOut z
      let xw := encPair encBits encBits (x, uw.2)
      let realAns ← oracleTranscript nc.1.2.2.1 xw (nc.stepBound x.length)
      let realAcc :=
        decide (uw.2.length = rackoffW nc x) && decide (nc.1.2.2.1.replayOutput xw realAns = [true])
      if realAcc then
        pure (true, (found, ruledOut))
      else do
        let hybAns ← hybridTranscript nc.1.2.2.1 ((xw, L), (small, found ++ uw.1))
          (nc.stepBound x.length)
        let Q := ((replayQueries nc.1.2.2.1 xw hybAns).take (rackoffT nc x)).filter
          fun q => decide (q.length = L)
        let reps ← Q.mapM fun q => List.take 1 <$> OracleComp.query ((), q)
        let pairs := Q.zip reps
        pure (false, (found ++ extractFound pairs, ruledOut ++ extractRuled pairs))) := rfl

/-- One iteration of Rackoff's search loop for a fixed mode. -/
@[expose] def rackoffStep (nc : NPCandidate) (gPSPACE : RackoffArg → List Bool)
    (rpar : RackoffRPar) (st : RackoffRState) : WordQueryComp Unit RackoffRState :=
  if st.1 then pure st
  else do
    let z ← rackoffPfxSearch nc gPSPACE
      ((rpar.1.1, (rpar.1.2.1, rpar.1.2.2)), (rpar.2, (st.2.1, st.2.2)))
    rackoffStepQuery nc (rpar, st) z

/-- Characterizing equation for `rackoffStep`. -/
theorem rackoffStep_eq (nc : NPCandidate) (gPSPACE : RackoffArg → List Bool)
    (rpar : RackoffRPar) (st : RackoffRState) :
    rackoffStep nc gPSPACE rpar st =
      (if st.1 then pure st
       else do
         let z ← rackoffPfxSearch nc gPSPACE
           ((rpar.1.1, (rpar.1.2.1, rpar.1.2.2)), (rpar.2, (st.2.1, st.2.2)))
         rackoffStepQuery nc (rpar, st) z) := rfl

/-- Full Rackoff search loop for a fixed mode, running `rackoffT nc x + 1` iterations. -/
@[expose] def rackoffRunMode (nc : NPCandidate) (gPSPACE : RackoffArg → List Bool)
    (rpar : RackoffRPar) : WordQueryComp Unit RackoffRState :=
  OracleComp.iterate (rackoffT nc rpar.1.1 + 1) (rackoffStep nc gPSPACE rpar) (false, ([], []))

/-- Characterizing equation for `rackoffRunMode`. -/
theorem rackoffRunMode_eq (nc : NPCandidate) (gPSPACE : RackoffArg → List Bool)
    (rpar : RackoffRPar) :
    rackoffRunMode nc gPSPACE rpar =
      OracleComp.iterate (rackoffT nc rpar.1.1 + 1) (rackoffStep nc gPSPACE rpar)
        (false, ([], [])) := rfl

/-- Number of small words queried directly by Rackoff's algorithm before running the mode loops. -/
@[expose] def rackoffNsmall (nc : NPCandidate) (bound₀ : ℕ) (x : List Bool) : ℕ :=
  8 * rackoffT nc x + 2 ^ (bound₀ + 1)

/-- Characterizing equation for `rackoffNsmall`. -/
theorem rackoffNsmall_eq (nc : NPCandidate) (bound₀ : ℕ) (x : List Bool) :
    rackoffNsmall nc bound₀ x = 8 * rackoffT nc x + 2 ^ (bound₀ + 1) := rfl

/-- List of all small words queried upfront by Rackoff's algorithm. -/
@[expose] def rackoffSmallWords (nc : NPCandidate) (bound₀ : ℕ) (x : List Bool) :
    List (List Bool) :=
  (List.range (rackoffNsmall nc bound₀ x)).map Ladner.word

/-- Top-level polynomial-time oracle algorithm deciding `nc.lang` under `oracleUP` via Rackoff's
method across modes `0`, `1`, and `2`. -/
@[expose] def rackoffProg (nc : NPCandidate) (bound₀ : ℕ) (gPSPACE : RackoffArg → List Bool)
    (x : List Bool) : WordQueryComp Unit Bool := do
  let words := rackoffSmallWords nc bound₀ x
  let reps ← words.mapM fun w => List.take 1 <$> OracleComp.query ((), w)
  let small := extractFound (words.zip reps)
  let L := rackoffLeff nc bound₀ x
  let st0 ← rackoffRunMode nc gPSPACE ((x, (L, 0)), small)
  let st1 ← rackoffRunMode nc gPSPACE ((x, (L, 1)), small)
  let st2 ← rackoffRunMode nc gPSPACE ((x, (L, 2)), small)
  pure (st0.1 || st1.1 || st2.1)

/-- Characterizing equation for `rackoffProg`. -/
theorem rackoffProg_eq (nc : NPCandidate) (bound₀ : ℕ) (gPSPACE : RackoffArg → List Bool)
    (x : List Bool) :
    rackoffProg nc bound₀ gPSPACE x = (do
      let words := rackoffSmallWords nc bound₀ x
      let reps ← words.mapM fun w => List.take 1 <$> OracleComp.query ((), w)
      let small := extractFound (words.zip reps)
      let L := rackoffLeff nc bound₀ x
      let st0 ← rackoffRunMode nc gPSPACE ((x, (L, 0)), small)
      let st1 ← rackoffRunMode nc gPSPACE ((x, (L, 1)), small)
      let st2 ← rackoffRunMode nc gPSPACE ((x, (L, 2)), small)
      pure (st0.1 || st1.1 || st2.1)) := rfl

/-! ### Polynomial-time and PSPACE certificates -/

private theorem computableInPolyTime_rackoffW (nc : NPCandidate) :
    ComputableInPolyTime (rackoffW nc) encBits encUnary := by
  let pW : Polynomial ℕ := Polynomial.C nc.2.1 * (Polynomial.X + 1) ^ nc.2.2
  exact ((ComputableInPolyTime.unary_eval pW).comp ComputableInPolyTime.length_bits).of_enc_eq
    fun x => by simp [rackoffW, NPCandidate.witnessLen_eq, pW]

private theorem computableInPolyTime_stepBound (nc : NPCandidate) :
    ComputableInPolyTime (fun x : List Bool => nc.stepBound x.length) encBits encUnary := by
  let pW : Polynomial ℕ := Polynomial.C nc.2.1 * (Polynomial.X + 1) ^ nc.2.2
  let pIn : Polynomial ℕ := 2 * Polynomial.X + 1 + pW
  let pS : Polynomial ℕ := Polynomial.C nc.1.2.2.2.1 * (pIn + 1) ^ nc.1.2.2.2.2
  exact ((ComputableInPolyTime.unary_eval pS).comp ComputableInPolyTime.length_bits).of_enc_eq
    fun x => by simp [NPCandidate.stepBound_eq, OracleCandidate.clock_eq, NPCandidate.witnessLen_eq,
      pS, pIn, pW]

private theorem computableInPolyTime_rackoffT (nc : NPCandidate) :
    ComputableInPolyTime (rackoffT nc) encBits encUnary :=
  ComputableInPolyTime.unary_max.comp
    ((ComputableInPolyTime.const 2).prod (computableInPolyTime_stepBound nc))

private theorem computableInPolyTime_rackoffLeff (nc : NPCandidate) (bound₀ : ℕ) :
    ComputableInPolyTime (rackoffLeff nc bound₀) encBits encUnary := by
  have hT := computableInPolyTime_rackoffT nc
  have hLstar : ComputableInPolyTime (rackoffLstar nc) encBits encUnary :=
    computableInPolyTime_largestTowerLe.comp hT
  have h4T : ComputableInPolyTime (fun x : List Bool => 4 * rackoffT nc x) encBits encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 4).prod hT)
  have h4T1 : ComputableInPolyTime (fun x : List Bool => 4 * rackoffT nc x + 1) encBits encUnary :=
    ComputableInPolyTime.unary_add.comp (h4T.prod (.const 1))
  have hc1 : ComputableInPolyTime
      (fun x : List Bool => decide (pow2Capped (4 * rackoffT nc x + 1) (rackoffLstar nc x) ≤
        4 * rackoffT nc x)) encBits encBool :=
    ComputableInPolyTime.unary_le.comp
      ((computableInPolyTime_pow2Capped.comp (h4T1.prod hLstar)).prod h4T)
  have hc2 : ComputableInPolyTime (fun x : List Bool => decide (rackoffLstar nc x < bound₀))
      encBits encBool :=
    ComputableInPolyTime.unary_lt.comp (hLstar.prod (.const bound₀))
  have hcond : ComputableInPolyTime
      (fun x : List Bool => decide (pow2Capped (4 * rackoffT nc x + 1) (rackoffLstar nc x) ≤
        4 * rackoffT nc x ∨ rackoffLstar nc x < bound₀)) encBits encBool :=
    (ComputableInPolyTime.bool_or.comp (hc1.prod hc2)).of_enc_eq fun x => by
      simp [encBool_apply]
  exact (ComputableInPolyTime.ite hcond
    (ComputableInPolyTime.unary_add.comp (hLstar.prod (.const 1))) hLstar).of_enc_eq
    fun x => by simp [rackoffLeff]

private theorem computableInPolyTime_rackoffKlen (nc : NPCandidate) :
    ComputableInPolyTime (rackoffKlen nc) encRackoffPfxPar encUnary := by
  have hx : ComputableInPolyTime (fun p : RackoffPfxPar => p.1.1) encRackoffPfxPar encBits :=
    (ComputableInPolyTime.fst encBits (encPair encUnary encUnary)).comp
      (ComputableInPolyTime.fst _ _)
  have hLa : ComputableInPolyTime (fun p : RackoffPfxPar => p.1.2.1) encRackoffPfxPar encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp
      ((ComputableInPolyTime.snd encBits (encPair encUnary encUnary)).comp
        (ComputableInPolyTime.fst _ _))
  exact ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_mul.comp
      (((computableInPolyTime_rackoffT nc).comp hx).prod
        (ComputableInPolyTime.unary_add.comp (hLa.prod (.const 1))))).prod
      ((computableInPolyTime_rackoffW nc).comp hx))

theorem rackoffLang_mem_PSPACE (nc : NPCandidate) :
    rackoffLang nc ∈ PSPACE encRackoffArg := by
  classical
  apply NPWithOracle_subset_PSPACE oddPSPACE_mem_PSPACE
  have hKlen_pt : ComputableInPolyTime (fun arg : RackoffArg => rackoffKlen nc arg.1)
      encRackoffArg encUnary :=
    (computableInPolyTime_rackoffKlen nc).comp (ComputableInPolyTime.fst encRackoffPfxPar encBits)
  obtain ⟨pK, hpK⟩ : ∃ pK : Polynomial ℕ,
      ∀ arg : RackoffArg, rackoffKlen nc arg.1 ≤ pK.eval (encRackoffArg arg).length := by
    obtain ⟨c, d, hcd⟩ := hKlen_pt.polyBounded_length.exists_le
    refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ d, fun arg => ?_⟩
    simpa [encUnary_apply] using hcd arg
  let V : RackoffArg × List Bool → Bool :=
    fun p => rackoffPred nc p.1 (p.2.take (rackoffKlen nc p.1.1))
  have hV : ComputableInPolyTimeWithOracle oddPSPACE V
      (encPair encRackoffArg encBits) encBool := by
    let encI := encPair encRackoffArg encBits
    have harg : ComputableInPolyTime (fun p : RackoffArg × List Bool => p.1)
        encI encRackoffArg :=
      ComputableInPolyTime.fst encRackoffArg encBits
    have hpar : ComputableInPolyTime (fun p : RackoffArg × List Bool => p.1.1)
        encI encRackoffPfxPar :=
      (ComputableInPolyTime.fst encRackoffPfxPar encBits).comp harg
    have hx : ComputableInPolyTime (fun p : RackoffArg × List Bool => p.1.1.1.1) encI encBits :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hpar)
    have hLa : ComputableInPolyTime (fun p : RackoffArg × List Bool => p.1.1.1.2.1)
        encI encUnary :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hpar))
    have hma : ComputableInPolyTime (fun p : RackoffArg × List Bool => p.1.1.1.2.2)
        encI encUnary :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hpar))
    have hsm : ComputableInPolyTime (fun p : RackoffArg × List Bool => p.1.1.2.1)
        encI (encList encBits) :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hpar)
    have hfd : ComputableInPolyTime (fun p : RackoffArg × List Bool => p.1.1.2.2.1)
        encI (encList encBits) :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hpar))
    have hro : ComputableInPolyTime (fun p : RackoffArg × List Bool => p.1.1.2.2.2)
        encI (encList encBits) :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hpar))
    have hpr : ComputableInPolyTime (fun p : RackoffArg × List Bool => p.1.2) encI encBits :=
      (ComputableInPolyTime.snd encRackoffPfxPar encBits).comp harg
    have hK : ComputableInPolyTime (fun p : RackoffArg × List Bool => rackoffKlen nc p.1.1)
        encI encUnary :=
      (computableInPolyTime_rackoffKlen nc).comp hpar
    have hz : ComputableInPolyTime
        (fun p : RackoffArg × List Bool =>
          (p.1.2 ++ p.2.take (rackoffKlen nc p.1.1)).take (rackoffKlen nc p.1.1))
        encI encBits :=
      ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsAppend hpr
          (ComputableInPolyTime.bitsTakeWithInput
            (ComputableInPolyTime.snd encRackoffArg encBits) hK))
        hK
    have huw := computableInPolyTime_decodeRackoffCand.comp
      (((((computableInPolyTime_rackoffT nc).comp hx).prod hLa).prod (hma.prod hro)).prod hz)
    have hU := (ComputableInPolyTime.fst (encList encBits) encBits).comp huw
    have hw := (ComputableInPolyTime.snd (encList encBits) encBits).comp huw
    have hxw := ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp hx) hw
    have hmid := ComputableInPolyTime.listAppend' hfd hU
    let prep : RackoffArg × List Bool →
        ((List Bool × ℕ) × (List (List Bool) × List (List Bool))) × ℕ := fun p =>
      let z := (p.1.2 ++ p.2.take (rackoffKlen nc p.1.1)).take (rackoffKlen nc p.1.1)
      let uw := decodeRackoffCand (rackoffT nc p.1.1.1.1) p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2.2.2 z
      (((encPair encBits encBits (p.1.1.1.1, uw.2), p.1.1.1.2.1),
        (p.1.1.2.1, p.1.1.2.2.1 ++ uw.1)), nc.stepBound p.1.1.1.1.length)
    have hprep : ComputableInPolyTime prep encI
        (encPair (encPair (encPair encBits encUnary)
          (encPair (encList encBits) (encList encBits))) encUnary) :=
      (((hxw.prod hLa).prod (hsm.prod hmid)).prod
        ((computableInPolyTime_stepBound nc).comp hx)).of_enc_eq fun _ => rfl
    have htr : ComputableInPolyTimeWithOracle oddPSPACE
        (fun p : RackoffArg × List Bool =>
          nc.1.2.2.1.oracleReplies
            (fun q => decide (q ∈ hybridOracle oddPSPACE (prep p).1.1.2 (prep p).1.2.1
              (prep p).1.2.2))
            (prep p).2 (prep p).1.1.1)
        encI encBits :=
      ⟨fun p => hybridTranscript nc.1.2.2.1 (prep p).1 (prep p).2,
        (isOraclePPTOn_hybridTranscript nc.1.2.2.1).preprocess hprep,
        fun p => interpret_hybridTranscript nc.1.2.2.1 oddPSPACE _ _ _ _ _⟩
    let postV : (RackoffArg × List Bool) → List Bool → Bool := fun p ans =>
      let z := (p.1.2 ++ p.2.take (rackoffKlen nc p.1.1)).take (rackoffKlen nc p.1.1)
      let uw := decodeRackoffCand (rackoffT nc p.1.1.1.1) p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2.2.2 z
      let xw := encPair encBits encBits (p.1.1.1.1, uw.2)
      decide (p.1.2.length ≤ rackoffKlen nc p.1.1) &&
        decide (uw.2.length = rackoffW nc p.1.1.1.1) &&
        decide (nc.1.2.2.1.replayOutput xw ans = [true])
    have hpostV : ComputableInPolyTime (fun q => postV q.1 q.2) (encPair encI encBits) encBool := by
      have hc1 := ComputableInPolyTime.unary_le.comp
        ((ComputableInPolyTime.length_bits.comp
            (hpr.comp (ComputableInPolyTime.fst encI encBits))).prod
          (hK.comp (ComputableInPolyTime.fst encI encBits)))
      have hc2 := ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.length_bits.comp (hw.comp (ComputableInPolyTime.fst encI encBits)))
        (((computableInPolyTime_rackoffW nc).comp hx).comp (ComputableInPolyTime.fst encI encBits))
      have hc3 := ComputableInPolyTime.decide_eq'
        (nc.1.2.2.1.computableInPolyTime_replayOutput.comp
          ((hxw.comp (ComputableInPolyTime.fst encI encBits)).prod
            (ComputableInPolyTime.snd encI encBits)))
        (.const [true])
      exact (ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp (hc1.prod hc2)).prod hc3)).of_enc_eq fun _ => rfl
    refine oracle_of_eq (htr.map_with (g := postV) hpostV) fun p => ?_
    simp only [V, rackoffPred, postV, prep, runOracleMachine_eq_replayOutput]
  refine ⟨pK, V, hV, fun arg => ?_⟩
  simp only [rackoffLang, Set.mem_ofPred_eq, V]
  constructor
  · rintro ⟨suf, hsufLen, hacc⟩
    have hle := hpK arg
    refine ⟨suf ++ List.replicate (pK.eval (encRackoffArg arg).length - suf.length) false,
      by rw [List.length_append, List.length_replicate]; omega, ?_⟩
    rwa [List.take_left' hsufLen]
  · rintro ⟨w, hwLen, hacc⟩
    have hle := hpK arg
    exact ⟨w.take (rackoffKlen nc arg.1), by rw [List.length_take]; omega, hacc⟩

theorem isOraclePPTOn_rackoffPfxSearch (nc : NPCandidate) {gPSPACE : RackoffArg → List Bool}
    (hgPSPACE_pt : ComputableInPolyTime gPSPACE encRackoffArg encBits) :
    IsOraclePPTOn (Operation := Unit) encRackoffPfxPar encBits
      (fun par => OracleComp.interpret ProbOracleComp.query (rackoffPfxSearch nc gPSPACE par)) := by
  have hstep : IsOraclePPTOn (Operation := Unit) (encPair encRackoffPfxPar encBits) encBits
      (fun p => OracleComp.interpret ProbOracleComp.query (rackoffPfxStep gPSPACE p.1 p.2)) := by
    have hreq : ComputableInPolyTime
        (fun p : RackoffPfxPar × List Bool => gPSPACE (p.1, p.2 ++ [false]))
        (encPair encRackoffPfxPar encBits) encBits :=
      hgPSPACE_pt.comp
        ((ComputableInPolyTime.fst encRackoffPfxPar encBits).prod
          (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.snd encRackoffPfxPar encBits)
            (.const [false])))
    let fP : (RackoffPfxPar × List Bool) → List Bool → List Bool :=
      fun p r => p.2 ++ [!(decide (r = [true]))]
    have hfP : ComputableInPolyTime (fun qr => fP qr.1 qr.2)
        (encPair (encPair encRackoffPfxPar encBits) encBits) encBits :=
      (ComputableInPolyTime.bitsAppend
        ((ComputableInPolyTime.snd encRackoffPfxPar encBits).comp (.fst _ _))
        (ComputableInPolyTime.listToBits.comp
          (ComputableInPolyTime.cons'
            (ComputableInPolyTime.bool_not.comp
              (ComputableInPolyTime.decide_eq' (.snd _ _) (.const [true])))
            (.const [])))).of_enc_eq fun _ => by simp [fP]
    have hq := (IsOraclePPTOn.query_take () hreq (.const 1)).map_with (f := fP) hfP
    refine hq.congr fun p _ _ _ => ?_
    simp [rackoffPfxStep, fP, OracleComp.interpret_map, OracleComp.interpret_query]
  exact isOraclePPTOn_interpret_iterate_of_bounded_growth
    (step := rackoffPfxStep gPSPACE) (computableInPolyTime_rackoffKlen nc) (.const []) hstep
    (growth := fun _ => 1) (.const 1)
    (fun par s next hnext => by
      simp only [rackoffPfxStep, OracleComp.interpret_map, OracleComp.interpret_query,
        Functor.map_map] at hnext
      obtain ⟨r, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      simp [encBits_apply])

theorem rackoffPfxSearch_spec {nc : NPCandidate} {O : Set (List Bool)}
    {gPSPACE : RackoffArg → List Bool}
    (hgPSPACE_O : ∀ arg : RackoffArg, arg ∈ rackoffLang nc ↔ gPSPACE arg ∈ O)
    (par : RackoffPfxPar) (hinit : (par, []) ∈ rackoffLang nc) :
    let z : List Bool :=
      OracleComp.interpret (m := Id) (languageOracle O) (rackoffPfxSearch nc gPSPACE par)
    z.length = rackoffKlen nc par ∧ rackoffPred nc (par, z) [] = true := by
  classical
  set Klen := rackoffKlen nc par
  let step : List Bool → List Bool := fun s =>
    OracleComp.interpret (m := Id) (languageOracle O) (rackoffPfxStep gPSPACE par s)
  have hinv : ∀ i ≤ Klen, (step^[i] []).length = i ∧ (par, step^[i] []) ∈ rackoffLang nc := by
    intro i hi
    induction i with
    | zero => exact ⟨rfl, hinit⟩
    | succ i ih =>
      obtain ⟨hlen, hmem⟩ := ih (by omega)
      set pref : List Bool := step^[i] []
      rw [Function.iterate_succ_apply']
      have hstep_eq : step pref = pref ++ [!(decide (gPSPACE (par, pref ++ [false]) ∈ O))] := by
        change pref ++ [!(decide (List.take 1 (languageOracle O ((),
          gPSPACE (par, pref ++ [false]))) = [true]))] = _
        rw [languageOracle_apply]
        by_cases h : gPSPACE (par, pref ++ [false]) ∈ O <;> simp [h]
      rw [hstep_eq]
      refine ⟨by simp [hlen], ?_⟩
      by_cases h0 : gPSPACE (par, pref ++ [false]) ∈ O
      · simp only [decide_eq_true h0, Bool.not_true]
        exact (hgPSPACE_O _).mpr h0
      · simp only [decide_eq_false h0, Bool.not_false]
        obtain ⟨suf, hsufLen, hpred⟩ := hmem
        cases suf with
        | nil =>
          have : Klen = 0 := hsufLen.symm
          omega
        | cons b rest =>
          cases b
          · exfalso
            apply h0
            rw [← hgPSPACE_O]
            refine ⟨rest ++ [false], by simp at hsufLen ⊢; omega, ?_⟩
            have htake : ((pref ++ [false]) ++ (rest ++ [false])).take Klen =
                (pref ++ false :: rest).take Klen := by
              have h1 : (pref ++ [false]) ++ (rest ++ [false]) =
                  (pref ++ false :: rest) ++ [false] := by simp
              rw [h1, List.take_append_of_le_length (by simp [hlen, hsufLen]; omega)]
            have hpre_le : (pref ++ [false]).length ≤ Klen := by simp [hlen]; omega
            simp only [rackoffPred, Bool.and_eq_true, decide_eq_true_eq] at hpred ⊢
            rw [htake]
            exact ⟨⟨hpre_le, hpred.1.2⟩, hpred.2⟩
          · refine ⟨rest ++ [false], by simp at hsufLen ⊢; omega, ?_⟩
            have htake : ((pref ++ [true]) ++ (rest ++ [false])).take Klen =
                (pref ++ true :: rest).take Klen := by
              have h1 : (pref ++ [true]) ++ (rest ++ [false]) =
                  (pref ++ true :: rest) ++ [false] := by simp
              rw [h1, List.take_append_of_le_length (by simp [hlen, hsufLen]; omega)]
            have hpre_le : (pref ++ [true]).length ≤ Klen := by simp [hlen]; omega
            simp only [rackoffPred, Bool.and_eq_true, decide_eq_true_eq] at hpred ⊢
            rw [htake]
            exact ⟨⟨hpre_le, hpred.1.2⟩, hpred.2⟩
  obtain ⟨hzLen, hzMem⟩ := hinv Klen le_rfl
  have hzEq : (OracleComp.interpret (m := Id) (languageOracle O)
      (rackoffPfxSearch nc gPSPACE par) : List Bool) = step^[Klen] [] := by
    simp only [rackoffPfxSearch, OracleComp.interpret_id_iterate, Klen, step]
    rfl
  dsimp only
  rw [hzEq]
  refine ⟨hzLen, ?_⟩
  obtain ⟨suf, _, hpred⟩ := hzMem
  have htake : ((step^[Klen] []) ++ suf).take Klen = step^[Klen] [] := List.take_left' hzLen
  have htake' : ((step^[Klen] []) ++ []).take Klen = step^[Klen] [] := by simp [hzLen]
  simpa only [rackoffPred, Klen, htake, htake'] using hpred

private theorem isOraclePPTOn_stepQuery_template {α β γ δ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {encD : δ ↪ List Bool}
    {realProg : α → WordQueryComp Unit β}
    {accCond : α × β → Bool}
    {yesOut : α × β → δ}
    {hybProg : α × β → WordQueryComp Unit γ}
    {Qfn : (α × β) × γ → List (List Bool)}
    {postUpdate : ((α × β) × γ) → List (List Bool) → δ}
    (hReal : IsOraclePPTOn (Operation := Unit) encA encB
      (fun a => OracleComp.interpret ProbOracleComp.query (realProg a)))
    (hAcc : ComputableInPolyTime accCond (encPair encA encB) encBool)
    (hYes : ComputableInPolyTime yesOut (encPair encA encB) encD)
    (hHyb : IsOraclePPTOn (Operation := Unit) (encPair encA encB) encC
      (fun ab => OracleComp.interpret ProbOracleComp.query (hybProg ab)))
    (hQfn : ComputableInPolyTime Qfn (encPair (encPair encA encB) encC) (encList encBits))
    (hPost : ComputableInPolyTime (fun sr => postUpdate sr.1 sr.2)
      (encPair (encPair (encPair encA encB) encC) (encList encBits)) encD) :
    IsOraclePPTOn (Operation := Unit) encA encD
      (fun a => OracleComp.interpret ProbOracleComp.query (do
        let realAns ← realProg a
        if accCond (a, realAns) then
          pure (yesOut (a, realAns))
        else do
          let hybAns ← hybProg (a, realAns)
          let Q := Qfn ((a, realAns), hybAns)
          let reps ← Q.mapM fun q => List.take 1 <$> OracleComp.query ((), q)
          pure (postUpdate ((a, realAns), hybAns) reps))) := by
  have hMapM : IsOraclePPTOn (Operation := Unit) (encPair (encPair encA encB) encC)
      (encList encBits)
      (fun s => (Qfn s).mapM fun q => List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), q)) :=
    IsOraclePPTOn.mapM_query_take () hQfn (.const 1)
  have hNo : IsOraclePPTOn (Operation := Unit) (encPair encA encB) encD
      (fun ab => do
        let hybAns ← OracleComp.interpret ProbOracleComp.query (hybProg ab)
        postUpdate (ab, hybAns) <$> ((Qfn (ab, hybAns)).mapM fun w =>
          List.take 1 <$> ProbOracleComp.query
            (spec := fun _ : Unit × List Bool => List Bool) ((), w))) :=
    hHyb.bind_with
      (second := fun ab hybAns => postUpdate (ab, hybAns) <$> ((Qfn (ab, hybAns)).mapM fun w =>
        List.take 1 <$> ProbOracleComp.query
          (spec := fun _ : Unit × List Bool => List Bool) ((), w)))
      (hMapM.map_with (f := postUpdate) hPost)
  have hBranch := IsOraclePPTOn.cond hAcc hYes.isOraclePPTOn hNo
  have hbind := hReal.bind_with
    (second := fun a realAns =>
      if accCond (a, realAns) = true then pure (yesOut (a, realAns))
      else do
        let hybAns ← OracleComp.interpret ProbOracleComp.query (hybProg (a, realAns))
        postUpdate ((a, realAns), hybAns) <$> ((Qfn ((a, realAns), hybAns)).mapM fun w =>
          List.take 1 <$> ProbOracleComp.query
            (spec := fun _ : Unit × List Bool => List Bool) ((), w)))
    hBranch
  refine hbind.congr fun a _ _ _ => ?_
  have hprogEq :
      (do
        let realAns ← OracleComp.interpret ProbOracleComp.query (realProg a)
        if accCond (a, realAns) = true then pure (yesOut (a, realAns))
        else do
          let hybAns ← OracleComp.interpret ProbOracleComp.query (hybProg (a, realAns))
          postUpdate ((a, realAns), hybAns) <$> ((Qfn ((a, realAns), hybAns)).mapM fun w =>
            List.take 1 <$> ProbOracleComp.query
              (spec := fun _ : Unit × List Bool => List Bool) ((), w))) =
      OracleComp.interpret ProbOracleComp.query (do
        let realAns ← realProg a
        if accCond (a, realAns) then
          pure (yesOut (a, realAns))
        else do
          let hybAns ← hybProg (a, realAns)
          let Q := Qfn ((a, realAns), hybAns)
          let reps ← Q.mapM fun q => List.take 1 <$> OracleComp.query ((), q)
          pure (postUpdate ((a, realAns), hybAns) reps)) := by
    simp only [OracleComp.interpret_bind]
    congr 1; funext realAns
    split_ifs
    · simp [OracleComp.interpret_pure]
    · simp only [OracleComp.interpret_bind]
      congr 1; funext hybAns
      have hmap : OracleComp.interpret ProbOracleComp.query
          ((Qfn ((a, realAns), hybAns)).mapM fun q =>
            List.take 1 <$> OracleComp.query ((), q)) =
          (Qfn ((a, realAns), hybAns)).mapM fun q =>
            List.take 1 <$> ProbOracleComp.query
              (spec := fun _ : Unit × List Bool => List Bool) ((), q) := by
        induction (Qfn ((a, realAns), hybAns)) with
        | nil => simp [OracleComp.interpret_pure]
        | cons x l ih =>
          simp only [List.mapM_cons, OracleComp.interpret_bind, OracleComp.interpret_map,
            OracleComp.interpret_query, OracleComp.interpret_pure, ih]
      rw [hmap, map_eq_bind_pure_comp]
      rfl
  rw [hprogEq]

private theorem isOraclePPTOn_rackoffStepQuery (nc : NPCandidate) :
    IsOraclePPTOn (Operation := Unit)
      (encPair (encPair encRackoffRPar encRackoffRState) encBits) encRackoffRState
      (fun pz => OracleComp.interpret ProbOracleComp.query (rackoffStepQuery nc pz.1 pz.2)) := by
  let machine := nc.1.2.2.1
  let encRS := encPair encRackoffRPar encRackoffRState
  let encRSZ := encPair encRS encBits
  let encRSZA := encPair encRSZ encBits
  let encRSZAH := encPair encRSZA encBits
  have hT_pt := computableInPolyTime_rackoffT nc
  have hW_pt := computableInPolyTime_rackoffW nc
  have hstep_pt := computableInPolyTime_stepBound nc
  have hxZ : ComputableInPolyTime (fun pz : (RackoffRPar × RackoffRState) × List Bool =>
      pz.1.1.1.1) encRSZ encBits :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst encRS encBits)))
  have hLZ : ComputableInPolyTime (fun pz : (RackoffRPar × RackoffRState) × List Bool =>
      pz.1.1.1.2.1) encRSZ encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst encRS encBits))))
  have hmZ : ComputableInPolyTime (fun pz : (RackoffRPar × RackoffRState) × List Bool =>
      pz.1.1.1.2.2) encRSZ encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst encRS encBits))))
  have hsmZ : ComputableInPolyTime (fun pz : (RackoffRPar × RackoffRState) × List Bool =>
      pz.1.1.2) encRSZ (encList encBits) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst encRS encBits))
  have hfdZ : ComputableInPolyTime (fun pz : (RackoffRPar × RackoffRState) × List Bool =>
      pz.1.2.2.1) encRSZ (encList encBits) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst encRS encBits)))
  have hroZ : ComputableInPolyTime (fun pz : (RackoffRPar × RackoffRState) × List Bool =>
      pz.1.2.2.2) encRSZ (encList encBits) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst encRS encBits)))
  have huwZ := computableInPolyTime_decodeRackoffCand.comp
    ((((hT_pt.comp hxZ).prod hLZ).prod (hmZ.prod hroZ)).prod
      (ComputableInPolyTime.snd encRS encBits))
  have hUZ := (ComputableInPolyTime.fst (encList encBits) encBits).comp huwZ
  have hwZ := (ComputableInPolyTime.snd (encList encBits) encBits).comp huwZ
  have hxwZ := ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp hxZ) hwZ
  let prepReal : (RackoffRPar × RackoffRState) × List Bool → List Bool × ℕ := fun pz =>
    let uw := decodeRackoffCand (rackoffT nc pz.1.1.1.1) pz.1.1.1.2.1 pz.1.1.1.2.2
      pz.1.2.2.2 pz.2
    (encPair encBits encBits (pz.1.1.1.1, uw.2), nc.stepBound pz.1.1.1.1.length)
  have hprepReal : ComputableInPolyTime prepReal encRSZ (encPair encBits encUnary) :=
    (hxwZ.prod (hstep_pt.comp hxZ)).of_enc_eq fun _ => rfl
  have hReal := (isOraclePPTOn_oracleTranscript machine).preprocess hprepReal
  let accCond : ((RackoffRPar × RackoffRState) × List Bool) × List Bool → Bool := fun q =>
    let pz := q.1
    let uw := decodeRackoffCand (rackoffT nc pz.1.1.1.1) pz.1.1.1.2.1 pz.1.1.1.2.2
      pz.1.2.2.2 pz.2
    let xw := encPair encBits encBits (pz.1.1.1.1, uw.2)
    decide (uw.2.length = rackoffW nc pz.1.1.1.1) &&
      decide (machine.replayOutput xw q.2 = [true])
  have hAcc : ComputableInPolyTime accCond encRSZA encBool := by
    have hc1 := ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.length_bits.comp (hwZ.comp (ComputableInPolyTime.fst encRSZ encBits)))
      ((hW_pt.comp hxZ).comp (ComputableInPolyTime.fst encRSZ encBits))
    have hc2 := ComputableInPolyTime.decide_eq'
      (machine.computableInPolyTime_replayOutput.comp
        ((hxwZ.comp (ComputableInPolyTime.fst encRSZ encBits)).prod
          (ComputableInPolyTime.snd encRSZ encBits)))
      (.const [true])
    exact (ComputableInPolyTime.bool_and.comp (hc1.prod hc2)).of_enc_eq fun _ => rfl
  let yesOut : ((RackoffRPar × RackoffRState) × List Bool) × List Bool → RackoffRState :=
    fun q => (true, (q.1.1.2.2.1, q.1.1.2.2.2))
  have hYes : ComputableInPolyTime yesOut encRSZA encRackoffRState :=
    (ComputableInPolyTime.const true).prod
      ((hfdZ.comp (ComputableInPolyTime.fst encRSZ encBits)).prod
        (hroZ.comp (ComputableInPolyTime.fst encRSZ encBits)))
  let prepHyb : ((RackoffRPar × RackoffRState) × List Bool) × List Bool →
      ((List Bool × ℕ) × (List (List Bool) × List (List Bool))) × ℕ := fun q =>
    let pz := q.1
    let uw := decodeRackoffCand (rackoffT nc pz.1.1.1.1) pz.1.1.1.2.1 pz.1.1.1.2.2
      pz.1.2.2.2 pz.2
    (((encPair encBits encBits (pz.1.1.1.1, uw.2), pz.1.1.1.2.1),
      (pz.1.1.2, pz.1.2.2.1 ++ uw.1)), nc.stepBound pz.1.1.1.1.length)
  have hprepHyb : ComputableInPolyTime prepHyb encRSZA
      (encPair (encPair (encPair encBits encUnary)
        (encPair (encList encBits) (encList encBits))) encUnary) :=
    ((((hxwZ.prod hLZ).prod (hsmZ.prod (ComputableInPolyTime.listAppend' hfdZ hUZ))).prod
      (hstep_pt.comp hxZ)).comp (ComputableInPolyTime.fst encRSZ encBits)).of_enc_eq fun _ => rfl
  have hHyb := (isOraclePPTOn_hybridTranscript machine).preprocess hprepHyb
  let Qfn : (((RackoffRPar × RackoffRState) × List Bool) × List Bool) × List Bool →
      List (List Bool) := fun s =>
    let pz := s.1.1
    let uw := decodeRackoffCand (rackoffT nc pz.1.1.1.1) pz.1.1.1.2.1 pz.1.1.1.2.2
      pz.1.2.2.2 pz.2
    let xw := encPair encBits encBits (pz.1.1.1.1, uw.2)
    ((replayQueries machine xw s.2).take (rackoffT nc pz.1.1.1.1)).filter
      fun q => decide (q.length = pz.1.1.1.2.1)
  have hQfn : ComputableInPolyTime Qfn encRSZAH (encList encBits) := by
    have hpz := (ComputableInPolyTime.fst encRSZ encBits).comp
      (ComputableInPolyTime.fst encRSZA encBits)
    have hrq := (computableInPolyTime_replayQueries machine).comp
      ((hxwZ.comp hpz).prod (ComputableInPolyTime.snd encRSZA encBits))
    have htk := ComputableInPolyTime.listTakeWithInput hrq ((hT_pt.comp hxZ).comp hpz)
    have htest : ComputableInPolyTime
        (fun sq : ((((RackoffRPar × RackoffRState) × List Bool) × List Bool) × List Bool) ×
          List Bool => decide (sq.2.length = sq.1.1.1.1.1.1.2.1))
        (encPair encRSZAH encBits) encBool :=
      ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encRSZAH encBits))
        ((hLZ.comp hpz).comp (ComputableInPolyTime.fst encRSZAH encBits))
    exact (ComputableInPolyTime.filterWithInput
      (test := fun s q => decide (q.length = s.1.1.1.1.1.2.1)) htk htest).of_enc_eq fun _ => rfl
  let postUpdate :
      ((((RackoffRPar × RackoffRState) × List Bool) × List Bool) × List Bool) →
      List (List Bool) → RackoffRState := fun s reps =>
    let pairs := (Qfn s).zip reps
    (false, (s.1.1.1.2.2.1 ++ extractFound pairs, s.1.1.1.2.2.2 ++ extractRuled pairs))
  have hpostUpdate : ComputableInPolyTime (fun sr => postUpdate sr.1 sr.2)
      (encPair encRSZAH (encList encBits)) encRackoffRState := by
    have hpairs : ComputableInPolyTime
        (fun sr : (((((RackoffRPar × RackoffRState) × List Bool) × List Bool) × List Bool) ×
          List (List Bool)) => (Qfn sr.1).zip sr.2)
        (encPair encRSZAH (encList encBits)) (encList (encPair encBits encBits)) :=
      (ComputableInPolyTime.zip encBits encBits).comp
        ((hQfn.comp (ComputableInPolyTime.fst encRSZAH (encList encBits))).prod
          (ComputableInPolyTime.snd encRSZAH (encList encBits)))
    have hpz := (ComputableInPolyTime.fst encRSZ encBits).comp
      ((ComputableInPolyTime.fst encRSZA encBits).comp
        (ComputableInPolyTime.fst encRSZAH (encList encBits)))
    exact (ComputableInPolyTime.const false).prod
      ((ComputableInPolyTime.listAppend' (hfdZ.comp hpz)
          (computableInPolyTime_extractFound.comp hpairs)).prod
        (ComputableInPolyTime.listAppend' (hroZ.comp hpz)
          (computableInPolyTime_extractRuled.comp hpairs)))
  exact isOraclePPTOn_stepQuery_template
    (realProg := fun pz => oracleTranscript machine (prepReal pz).1 (prepReal pz).2)
    (accCond := accCond) (yesOut := yesOut)
    (hybProg := fun q => hybridTranscript machine (prepHyb q).1 (prepHyb q).2)
    (Qfn := Qfn) (postUpdate := postUpdate)
    hReal hAcc hYes hHyb hQfn hpostUpdate

private theorem isOraclePPTOn_rackoffStep (nc : NPCandidate) {gPSPACE : RackoffArg → List Bool}
    (hgPSPACE_pt : ComputableInPolyTime gPSPACE encRackoffArg encBits) :
    IsOraclePPTOn (Operation := Unit) (encPair encRackoffRPar encRackoffRState) encRackoffRState
      (fun p => OracleComp.interpret ProbOracleComp.query (rackoffStep nc gPSPACE p.1 p.2)) := by
  let encRS := encPair encRackoffRPar encRackoffRState
  have hst1 : ComputableInPolyTime (fun p : RackoffRPar × RackoffRState => p.2.1)
      encRS encBool :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd encRackoffRPar encRackoffRState)
  have hpar : ComputableInPolyTime
      (fun p : RackoffRPar × RackoffRState =>
        ((p.1.1.1, (p.1.1.2.1, p.1.1.2.2)), (p.1.2, (p.2.2.1, p.2.2.2))))
      encRS encRackoffPfxPar :=
    (((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst encRackoffRPar encRackoffRState))).prod
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst encRackoffRPar encRackoffRState)))).prod
      (((ComputableInPolyTime.snd _ _).comp
          (ComputableInPolyTime.fst encRackoffRPar encRackoffRState)).prod
        ((ComputableInPolyTime.snd _ _).comp
          (ComputableInPolyTime.snd encRackoffRPar encRackoffRState)))
  have hA := (isOraclePPTOn_rackoffPfxSearch nc hgPSPACE_pt).preprocess hpar
  have hFull := IsOraclePPTOn.cond hst1
    (ComputableInPolyTime.snd encRackoffRPar encRackoffRState).isOraclePPTOn
    (hA.bind_with
      (second := fun p z => OracleComp.interpret ProbOracleComp.query (rackoffStepQuery nc p z))
      (isOraclePPTOn_rackoffStepQuery nc))
  refine hFull.congr fun p _ _ _ => ?_
  have heq : (if p.2.1 = true then pure p.2
      else do
        let z ← OracleComp.interpret ProbOracleComp.query
          (rackoffPfxSearch nc gPSPACE
            ((p.1.1.1, (p.1.1.2.1, p.1.1.2.2)), (p.1.2, (p.2.2.1, p.2.2.2))))
        OracleComp.interpret ProbOracleComp.query (rackoffStepQuery nc p z)) =
      OracleComp.interpret ProbOracleComp.query (rackoffStep nc gPSPACE p.1 p.2) := by
    unfold rackoffStep
    split_ifs <;> simp [OracleComp.interpret_pure, OracleComp.interpret_bind]
  rw [heq]

private theorem isOraclePPTOn_rackoffRunMode (nc : NPCandidate) {gPSPACE : RackoffArg → List Bool}
    (hgPSPACE_pt : ComputableInPolyTime gPSPACE encRackoffArg encBits) :
    IsOraclePPTOn (Operation := Unit) encRackoffRPar encRackoffRState
      (fun rpar => OracleComp.interpret ProbOracleComp.query
        (rackoffRunMode nc gPSPACE rpar)) := by
  have hT_pt := computableInPolyTime_rackoffT nc
  have hcnt : ComputableInPolyTime (fun rpar : RackoffRPar => rackoffT nc rpar.1.1 + 1)
      encRackoffRPar encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((hT_pt.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))).prod
        (.const 1))
  let growthFn : RackoffRPar → ℕ := fun rpar => 3 * (rackoffT nc rpar.1.1 * (2 * rpar.1.2.1 + 1))
  have hgrowth_pt : ComputableInPolyTime growthFn encRackoffRPar encUnary := by
    have hx : ComputableInPolyTime (fun rpar : RackoffRPar => rpar.1.1) encRackoffRPar encBits :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hL : ComputableInPolyTime (fun rpar : RackoffRPar => rpar.1.2.1)
        encRackoffRPar encUnary :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 3).prod
      (ComputableInPolyTime.unary_mul.comp ((hT_pt.comp hx).prod
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hL)).prod
            (.const 1))))))
  have hgrowth_poly : PolyBounded (fun rpar : RackoffRPar => (encRackoffRPar rpar).length)
      growthFn := by
    simpa [encUnary_apply] using hgrowth_pt.polyBounded_length
  exact isOraclePPTOn_interpret_iterate_of_bounded_growth
    (step := rackoffStep nc gPSPACE) hcnt (.const (false, ([], [])))
    (isOraclePPTOn_rackoffStep nc hgPSPACE_pt) hgrowth_poly
    (fun rpar st next hnext => by
      unfold rackoffStep at hnext
      split_ifs at hnext with hst
      · rw [OracleComp.interpret_pure] at hnext
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hnext
        omega
      · rw [OracleComp.interpret_bind] at hnext
        obtain ⟨z, -, hq⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        unfold rackoffStepQuery at hq
        dsimp only at hq
        rw [OracleComp.interpret_bind] at hq
        obtain ⟨realAns, -, hq2⟩ := OracleComp.mem_supportWith_bind_iff.mp hq
        split_ifs at hq2
        · rw [OracleComp.interpret_pure] at hq2
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hq2
          simp only [encRackoffRState, length_encPair, encBool_apply, List.length_singleton]
          omega
        · rw [OracleComp.interpret_bind] at hq2
          obtain ⟨hybAns, -, hq3⟩ := OracleComp.mem_supportWith_bind_iff.mp hq2
          rw [OracleComp.interpret_bind] at hq3
          obtain ⟨reps, -, hq4⟩ := OracleComp.mem_supportWith_bind_iff.mp hq3
          rw [OracleComp.interpret_pure] at hq4
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hq4
          set uw := decodeRackoffCand (rackoffT nc rpar.1.1) rpar.1.2.1 rpar.1.2.2 st.2.2 z
          set Q := ((replayQueries nc.1.2.2.1 (encPair encBits encBits (rpar.1.1, uw.2))
            hybAns).take (rackoffT nc rpar.1.1)).filter fun q => decide (q.length = rpar.1.2.1)
          have hQlen : Q.length ≤ rackoffT nc rpar.1.1 :=
            (List.length_filter_le _ _).trans (List.length_take_le _ _)
          have hQall : ∀ q ∈ Q, q.length = rpar.1.2.1 := fun q hq => by
            simpa using (List.mem_filter.mp hq).2
          have hFlen : (extractFound (Q.zip reps)).length ≤ rackoffT nc rpar.1.1 := by
            unfold extractFound
            exact (List.length_map _).le.trans <| (List.length_filter_le _ _).trans <|
              (List.length_zip ..).le.trans <| (min_le_left _ _).trans hQlen
          have hRlen : (extractRuled (Q.zip reps)).length ≤ rackoffT nc rpar.1.1 := by
            unfold extractRuled
            exact (List.length_map _).le.trans <| (List.length_filter_le _ _).trans <|
              (List.length_zip ..).le.trans <| (min_le_left _ _).trans hQlen
          have hFall : ∀ q ∈ extractFound (Q.zip reps), q.length = rpar.1.2.1 := fun q hq => by
            obtain ⟨r, hr⟩ := mem_extractFound_subset hq
            exact hQall q (List.of_mem_zip hr).1
          have hRall : ∀ q ∈ extractRuled (Q.zip reps), q.length = rpar.1.2.1 := fun q hq => by
            obtain ⟨r, hr⟩ := mem_extractRuled_subset hq
            exact hQall q (List.of_mem_zip hr).1
          have hEF := length_encList_bits_le _ _ hFall
          have hER := length_encList_bits_le _ _ hRall
          have hEFle : (encList encBits (extractFound (Q.zip reps))).length ≤
              rackoffT nc rpar.1.1 * (2 * rpar.1.2.1 + 1) := by
            rw [hEF]; exact Nat.mul_le_mul_right _ hFlen
          have hERle : (encList encBits (extractRuled (Q.zip reps))).length ≤
              rackoffT nc rpar.1.1 * (2 * rpar.1.2.1 + 1) := by
            rw [hER]; exact Nat.mul_le_mul_right _ hRlen
          simp only [encRackoffRState, length_encPair, encBool_apply, List.length_singleton,
            encList_append, List.length_append, growthFn]
          omega)

private theorem isOraclePPTOn_rackoffProg_of (nc : NPCandidate) (bound₀ : ℕ)
    (runModeFn : RackoffRPar → WordQueryComp Unit RackoffRState)
    (hrunMode_PPT : IsOraclePPTOn (Operation := Unit) encRackoffRPar encRackoffRState
      (fun rpar => OracleComp.interpret ProbOracleComp.query (runModeFn rpar))) :
    IsOraclePPTOn (Operation := Unit) encBits encBool
      (fun x => OracleComp.interpret ProbOracleComp.query (do
        let words := rackoffSmallWords nc bound₀ x
        let reps ← words.mapM fun w => List.take 1 <$> OracleComp.query ((), w)
        let small := extractFound (words.zip reps)
        let L := rackoffLeff nc bound₀ x
        let st0 ← runModeFn ((x, (L, 0)), small)
        let st1 ← runModeFn ((x, (L, 1)), small)
        let st2 ← runModeFn ((x, (L, 2)), small)
        pure (st0.1 || st1.1 || st2.1))) := by
  have hT_pt := computableInPolyTime_rackoffT nc
  have hLeff_pt := computableInPolyTime_rackoffLeff nc bound₀
  have hWords_pt :
      ComputableInPolyTime (rackoffSmallWords nc bound₀) encBits (encList encBits) := by
    have hN : ComputableInPolyTime (rackoffNsmall nc bound₀) encBits encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 8).prod hT_pt)).prod
          (.const (2 ^ (bound₀ + 1))))
    exact ComputableInPolyTime.mapWithInput (f := fun _ j => Ladner.word j)
      (ComputableInPolyTime.range.comp hN)
      (computableInPolyTime_ladnerWord.comp (ComputableInPolyTime.snd encBits encUnary))
  have hQsmall : IsOraclePPTOn (Operation := Unit) encBits (encList encBits)
      (fun x => (rackoffSmallWords nc bound₀ x).mapM fun w => List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), w)) :=
    IsOraclePPTOn.mapM_query_take () hWords_pt (.const 1)
  let mkSmall : List Bool → List (List Bool) → List (List Bool) :=
    fun x reps => extractFound ((rackoffSmallWords nc bound₀ x).zip reps)
  have hmkSmall : ComputableInPolyTime (fun xr => mkSmall xr.1 xr.2)
      (encPair encBits (encList encBits)) (encList encBits) :=
    computableInPolyTime_extractFound.comp
      ((ComputableInPolyTime.zip encBits encBits).comp
        ((hWords_pt.comp (ComputableInPolyTime.fst encBits (encList encBits))).prod
          (ComputableInPolyTime.snd encBits (encList encBits))))
  have hSmall := hQsmall.map_with (f := mkSmall) hmkSmall
  let encXS := encPair encBits (encList encBits)
  have hM0 : IsOraclePPTOn (Operation := Unit) (encPair encBits (encList encBits)) encRackoffRState
      (fun xs => OracleComp.interpret ProbOracleComp.query
        (runModeFn ((xs.1, (rackoffLeff nc bound₀ xs.1, 0)), xs.2))) :=
    hrunMode_PPT.preprocess
      ((((ComputableInPolyTime.fst encBits (encList encBits)).prod
        ((hLeff_pt.comp (ComputableInPolyTime.fst encBits (encList encBits))).prod
          (.const 0))).prod
        (ComputableInPolyTime.snd encBits (encList encBits))).of_enc_eq fun _ => rfl)
  have hM1 : IsOraclePPTOn (Operation := Unit) (encPair encXS encRackoffRState) encRackoffRState
      (fun p => OracleComp.interpret ProbOracleComp.query
        (runModeFn ((p.1.1, (rackoffLeff nc bound₀ p.1.1, 1)), p.1.2))) :=
    hrunMode_PPT.preprocess
      (((((ComputableInPolyTime.fst encBits (encList encBits)).comp
          (ComputableInPolyTime.fst encXS encRackoffRState)).prod
        ((hLeff_pt.comp ((ComputableInPolyTime.fst encBits (encList encBits)).comp
          (ComputableInPolyTime.fst encXS encRackoffRState))).prod (.const 1))).prod
        ((ComputableInPolyTime.snd encBits (encList encBits)).comp
          (ComputableInPolyTime.fst encXS encRackoffRState))).of_enc_eq fun _ => rfl)
  have hM2 : IsOraclePPTOn (Operation := Unit)
      (encPair (encPair encXS encRackoffRState) encRackoffRState) encRackoffRState
      (fun p => OracleComp.interpret ProbOracleComp.query
        (runModeFn ((p.1.1.1, (rackoffLeff nc bound₀ p.1.1.1, 2)), p.1.1.2))) :=
    hrunMode_PPT.preprocess
      (((((ComputableInPolyTime.fst encBits (encList encBits)).comp
          ((ComputableInPolyTime.fst encXS encRackoffRState).comp
            (ComputableInPolyTime.fst (encPair encXS encRackoffRState) encRackoffRState))).prod
        ((hLeff_pt.comp ((ComputableInPolyTime.fst encBits (encList encBits)).comp
          ((ComputableInPolyTime.fst encXS encRackoffRState).comp
            (ComputableInPolyTime.fst (encPair encXS encRackoffRState) encRackoffRState)))).prod
          (.const 2))).prod
        ((ComputableInPolyTime.snd encBits (encList encBits)).comp
          ((ComputableInPolyTime.fst encXS encRackoffRState).comp
            (ComputableInPolyTime.fst (encPair encXS encRackoffRState)
              encRackoffRState)))).of_enc_eq
        fun _ => rfl)
  let postOr : ((List Bool × List (List Bool)) × RackoffRState) × RackoffRState →
      RackoffRState → Bool := fun p st2 => p.1.2.1 || p.2.1 || st2.1
  let encAll :=
    encPair (encPair (encPair encXS encRackoffRState) encRackoffRState) encRackoffRState
  have hpostOr : ComputableInPolyTime (fun q => postOr q.1 q.2) encAll encBool := by
    have hb0 : ComputableInPolyTime
        (fun q : (((List Bool × List (List Bool)) × RackoffRState) × RackoffRState) ×
          RackoffRState => q.1.1.2.1) encAll encBool :=
      (ComputableInPolyTime.fst encBool _).comp
        ((ComputableInPolyTime.snd encXS encRackoffRState).comp
          ((ComputableInPolyTime.fst (encPair encXS encRackoffRState) encRackoffRState).comp
            (ComputableInPolyTime.fst _ _)))
    have hb1 : ComputableInPolyTime
        (fun q : (((List Bool × List (List Bool)) × RackoffRState) × RackoffRState) ×
          RackoffRState => q.1.2.1) encAll encBool :=
      (ComputableInPolyTime.fst encBool _).comp
        ((ComputableInPolyTime.snd (encPair encXS encRackoffRState) encRackoffRState).comp
          (ComputableInPolyTime.fst _ _))
    have hb2 : ComputableInPolyTime
        (fun q : (((List Bool × List (List Bool)) × RackoffRState) × RackoffRState) ×
          RackoffRState => q.2.1) encAll encBool :=
      (ComputableInPolyTime.fst encBool _).comp (ComputableInPolyTime.snd _ _)
    exact (ComputableInPolyTime.bool_or.comp
      ((ComputableInPolyTime.bool_or.comp (hb0.prod hb1)).prod hb2)).of_enc_eq fun _ => rfl
  have hM12 := hM1.bind_with
    (second := fun q st1 => postOr (q, st1) <$> OracleComp.interpret ProbOracleComp.query
      (runModeFn ((q.1.1, (rackoffLeff nc bound₀ q.1.1, 2)), q.1.2)))
    (hM2.map_with (f := postOr) hpostOr)
  have hM012 := hM0.bind_with
    (second := fun xs st0 => do
      let st1 ← OracleComp.interpret ProbOracleComp.query
        (runModeFn ((xs.1, (rackoffLeff nc bound₀ xs.1, 1)), xs.2))
      postOr ((xs, st0), st1) <$> OracleComp.interpret ProbOracleComp.query
        (runModeFn ((xs.1, (rackoffLeff nc bound₀ xs.1, 2)), xs.2)))
    hM12
  have hComb := hSmall.bind_with
    (second := fun x small => do
      let st0 ← OracleComp.interpret ProbOracleComp.query
        (runModeFn ((x, (rackoffLeff nc bound₀ x, 0)), small))
      let st1 ← OracleComp.interpret ProbOracleComp.query
        (runModeFn ((x, (rackoffLeff nc bound₀ x, 1)), small))
      postOr (((x, small), st0), st1) <$> OracleComp.interpret ProbOracleComp.query
        (runModeFn ((x, (rackoffLeff nc bound₀ x, 2)), small)))
    hM012
  refine hComb.congr fun x _ _ _ => ?_
  have heq :
      (do
        let small ← mkSmall x <$> ((rackoffSmallWords nc bound₀ x).mapM fun w => List.take 1 <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), w))
        let st0 ← OracleComp.interpret ProbOracleComp.query
          (runModeFn ((x, (rackoffLeff nc bound₀ x, 0)), small))
        let st1 ← OracleComp.interpret ProbOracleComp.query
          (runModeFn ((x, (rackoffLeff nc bound₀ x, 1)), small))
        postOr (((x, small), st0), st1) <$> OracleComp.interpret ProbOracleComp.query
          (runModeFn ((x, (rackoffLeff nc bound₀ x, 2)), small))) =
      OracleComp.interpret ProbOracleComp.query (do
        let words := rackoffSmallWords nc bound₀ x
        let reps ← words.mapM fun w => List.take 1 <$> OracleComp.query ((), w)
        let small := extractFound (words.zip reps)
        let L := rackoffLeff nc bound₀ x
        let st0 ← runModeFn ((x, (L, 0)), small)
        let st1 ← runModeFn ((x, (L, 1)), small)
        let st2 ← runModeFn ((x, (L, 2)), small)
        pure (st0.1 || st1.1 || st2.1)) := by
    have hmap : OracleComp.interpret ProbOracleComp.query
        ((rackoffSmallWords nc bound₀ x).mapM fun w => List.take 1 <$> OracleComp.query ((), w)) =
        (rackoffSmallWords nc bound₀ x).mapM fun w => List.take 1 <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), w) := by
      induction (rackoffSmallWords nc bound₀ x) with
      | nil => simp [OracleComp.interpret_pure]
      | cons a l ih =>
        simp only [List.mapM_cons, OracleComp.interpret_bind, OracleComp.interpret_map,
          OracleComp.interpret_query, OracleComp.interpret_pure, ih]
    simp only [OracleComp.interpret_bind, hmap, bind_map_left, mkSmall, postOr]
    congr 1; funext reps
    congr 1; funext st0
    congr 1; funext st1
    simp only [OracleComp.interpret_pure, map_eq_bind_pure_comp]
    rfl
  rw [heq]

theorem isOraclePPTOn_rackoffProg (nc : NPCandidate) (bound₀ : ℕ)
    {gPSPACE : RackoffArg → List Bool}
    (hgPSPACE_pt : ComputableInPolyTime gPSPACE encRackoffArg encBits) :
    IsOraclePPTOn (Operation := Unit) encBits encBool
      (fun x => OracleComp.interpret ProbOracleComp.query
        (rackoffProg nc bound₀ gPSPACE x)) :=
  isOraclePPTOn_rackoffProg_of nc bound₀ (rackoffRunMode nc gPSPACE)
    (isOraclePPTOn_rackoffRunMode nc hgPSPACE_pt)

end Papers.lipics_stacs_2020_9
