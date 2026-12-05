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
import Papers.lipics_stacs_2020_9.ProofSystems
import Papers.lipics_stacs_2020_9.OracleInfra
import Papers.lipics_stacs_2020_9.UniversalOracle
import Papers.lipics_stacs_2020_9.OracleUPHelpers
import Papers.lipics_stacs_2020_9.OracleUP
import Papers.lipics_stacs_2020_9.OracleOptimalUnionExt
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Section 4.3: Oracle Without Complete Disjoint NP-Pairs or `H_union` (Theorem 22)

Constructs an oracle `O` relative to which:
1. `DisjNP^O` has no `≤_m^{pp,O}`-complete pair (and hence `¬HasOptimalPPSWithOracle O`), and
2. there exist disjoint `NP^O`-complete sets `A, B` whose union `A ∪ B` is not `NP^O`-complete.
-/

public section

namespace Papers.lipics_stacs_2020_9

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapePTM Probability

/-! ### Helper languages and polynomial-time primitives -/

private theorem nil_notMem_K (O : Set (List Bool)) : ([] : List Bool) ∉ K O := by
  rintro ⟨cert, -, h⟩
  simp [kVerifier_eq, kDetCheck_eq] at h

/-- Witness language at lengths `≡ 3 (mod 4)`:
`L0_22 O = {0^n | n % 4 = 3 ∧ ∃ w ∈ O, |w| = n}`. -/
private def L0_22 (O : Set (List Bool)) : Set (List Bool) :=
  {x | (∀ b ∈ x, b = false) ∧ x.length % 4 = 3 ∧ ∃ w ∈ O, w.length = x.length}

/-- Padded witness language at lengths `≡ 1 (mod 4)`:
`B_22 O = {y | ∃ pad, |pad| = 2*|y| + 3 ∧ (false :: frame y ++ pad) ∈ O}`. -/
private def B_22 (O : Set (List Bool)) : Set (List Bool) :=
  {y | ∃ pad : List Bool, pad.length = 2 * y.length + 3 ∧ (false :: frame y ++ pad) ∈ O}

private theorem length_padWord (y pad : List Bool) (hpad : pad.length = 2 * y.length + 3) :
    (false :: frame y ++ pad).length = 4 * y.length + 5 := by
  simp only [List.length_cons, List.length_append, length_frame, hpad]
  omega

private theorem padWord_inj_left {y₁ y₂ pad₁ pad₂ : List Bool}
    (h : false :: frame y₁ ++ pad₁ = false :: frame y₂ ++ pad₂) : y₁ = y₂ := by
  have htail : frame y₁ ++ pad₁ = frame y₂ ++ pad₂ := (List.cons.inj h).2
  have hunf := congrArg unframe htail
  simpa [unframe_frame_append] using hunf

private theorem oracle_mem_fun {α : Type} {enc : α ↪ List Bool} (O : Set (List Bool))
    [DecidablePred (· ∈ O)] {f : α → List Bool} (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTimeWithOracle O (fun a => decide (f a ∈ O)) enc encBool := by
  let prog : α → WordQueryComp Unit Bool := fun a =>
    (fun r => decide (r = [true])) <$> (List.take 1 <$> OracleComp.query ((), f a))
  refine ⟨prog, ?_, fun a => ?_⟩
  · have hq : IsOraclePPTOn enc encBits
        (fun a : α => List.take 1 <$> ProbOracleComp.query
          (spec := fun _ : Unit × List Bool => List Bool) ((), f a)) :=
      IsOraclePPTOn.query_take () hf (.const 1)
    have hres := hq.map (f := fun r : List Bool => decide (r = [true])) (by fun_prop)
    have heq : (fun a => OracleComp.interpret ProbOracleComp.query (prog a)) =
        (fun a => (fun r : List Bool => decide (r = [true])) <$>
          (List.take 1 <$> ProbOracleComp.query
            (spec := fun _ : Unit × List Bool => List Bool) ((), f a))) := by
      funext a; simp [prog, OracleComp.interpret_map, OracleComp.interpret_query]
    rw [heq]; exact hres
  · change decide (List.take 1 (languageOracle O ((), f a)) = [true]) = decide (f a ∈ O)
    rw [languageOracle_apply]; by_cases h : f a ∈ O <;> simp [h]

private theorem iter_stepMod4 (n : ℕ) :
    (fun r : ℕ => if r < 3 then r + 1 else 0)^[n] 0 = n % 4 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    split_ifs <;> omega

private theorem computableInPolyTime_mod4 :
    ComputableInPolyTime (fun n : ℕ => n % 4) encUnary encUnary := by
  have hstep : ComputableInPolyTime (fun p : Unit × ℕ => if p.2 < 3 then p.2 + 1 else 0)
      (encPair encUnit encUnary) encUnary := by
    have hlt : ComputableInPolyTime (fun p : Unit × ℕ => decide (p.2 < 3))
        (encPair encUnit encUnary) encBool :=
      ComputableInPolyTime.unary_lt.comp
        ((ComputableInPolyTime.snd encUnit encUnary).prod (ComputableInPolyTime.const 3))
    have hsucc : ComputableInPolyTime (fun p : Unit × ℕ => p.2 + 1)
        (encPair encUnit encUnary) encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.snd encUnit encUnary).prod (ComputableInPolyTime.const 1))
    exact (ComputableInPolyTime.ite hlt hsucc (ComputableInPolyTime.const 0)).of_enc_eq fun p => by
      by_cases h : p.2 < 3 <;> simp [h]
  have hit := (ComputableInPolyTime.iterateWith_spec
    (par := fun _ : ℕ => ()) (count := id) (init := fun _ : ℕ => (0 : ℕ))
    (step := fun (_ : Unit) (r : ℕ) => if r < 3 then r + 1 else 0)
    (ComputableInPolyTime.const ()) ComputableInPolyTime.id'
    (ComputableInPolyTime.const 0) hstep
    (fun _ _ r => r ≤ 3) (fun _ => by omega)
    (fun _ _ r _ _ => by split_ifs <;> omega)
    (size := fun _ => 3)
    (PolyBounded.of_forall_le 3 0 fun _ => by simp)
    (fun _ _ r _ hr => by simpa [encUnary_apply] using hr)).1
  exact hit.of_enc_eq fun n => by
    simpa [Function.iterate_id] using congrArg encUnary (iter_stepMod4 n).symm

private theorem L0_22_mem_NPWithOracle (O : Set (List Bool)) :
    L0_22 O ∈ NPWithOracle O encBits := by
  classical
  rw [mem_NPWithOracle]
  let V : List Bool × List Bool → Bool := fun xw =>
    (xw.1.all (fun b => !b)) && decide (xw.1.length % 4 = 3) &&
      decide (xw.2.length = xw.1.length) && decide (xw.2 ∈ O)
  have h1 : ComputableInPolyTime (fun xw : List Bool × List Bool => xw.1.all (fun b => !b))
      (encPair encBits encBits) encBool := by
    have hall : ComputableInPolyTime (fun x : List Bool => x.all (!·)) encBits encBool :=
      ComputableInPolyTime.bitsAllWithInput (list := id) (test := fun _ b => !b)
        ComputableInPolyTime.id' (by fun_prop)
    exact hall.comp (ComputableInPolyTime.fst encBits encBits)
  have h2 : ComputableInPolyTime (fun xw : List Bool × List Bool => decide (xw.1.length % 4 = 3))
      (encPair encBits encBits) encBool :=
    ComputableInPolyTime.decide_eq'
      (computableInPolyTime_mod4.comp
        (ComputableInPolyTime.length_bits.comp (.fst encBits encBits)))
      (ComputableInPolyTime.const 3)
  have h3 : ComputableInPolyTime
      (fun xw : List Bool × List Bool => decide (xw.2.length = xw.1.length))
      (encPair encBits encBits) encBool :=
    ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.length_bits.comp (.snd encBits encBits))
      (ComputableInPolyTime.length_bits.comp (.fst encBits encBits))
  have hdet : ComputableInPolyTime
      (fun xw : List Bool × List Bool =>
        (xw.1.all (fun b => !b)) && decide (xw.1.length % 4 = 3) &&
          decide (xw.2.length = xw.1.length))
      (encPair encBits encBits) encBool :=
    ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)
  have hV : ComputableInPolyTimeWithOracle O V (encPair encBits encBits) encBool :=
    oracle_bool_and (hdet.computableInPolyTimeWithOracle O)
      (oracle_mem_fun O (.snd encBits encBits))
  refine ⟨Polynomial.X, V, hV, fun x => ?_⟩
  simp only [L0_22, Set.mem_ofPred_eq, Polynomial.eval_X, encBits_apply, V,
    Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨hall, hmod, w, hwO, hwlen⟩
    exact ⟨w, hwlen, ⟨⟨fun b hb => by simp [hall b hb], hmod⟩, hwlen⟩, hwO⟩
  · rintro ⟨w, hwlen, ⟨⟨hall, hmod⟩, _⟩, hwO⟩
    exact ⟨fun b hb => by simpa using hall b hb, hmod, w, hwO, hwlen⟩

private theorem B_22_mem_NPWithOracle (O : Set (List Bool)) :
    B_22 O ∈ NPWithOracle O encBits := by
  classical
  rw [mem_NPWithOracle]
  let padWord : List Bool × List Bool → List Bool := fun yp => false :: frame yp.1 ++ yp.2
  have hpadWord : ComputableInPolyTime padWord (encPair encBits encBits) encBits := by
    have hfr : ComputableInPolyTime (fun yp : List Bool × List Bool => frame yp.1 ++ yp.2)
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.frame.comp (.fst encBits encBits))
        (.snd encBits encBits)
    exact (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [false]) hfr).of_enc_eq
      fun _ => rfl
  let V : List Bool × List Bool → Bool := fun yp =>
    decide (yp.2.length = 2 * yp.1.length + 3) && decide (padWord yp ∈ O)
  have hlen : ComputableInPolyTime
      (fun yp : List Bool × List Bool => decide (yp.2.length = 2 * yp.1.length + 3))
      (encPair encBits encBits) encBool := by
    have hrhs : ComputableInPolyTime (fun yp : List Bool × List Bool => 2 * yp.1.length + 3)
        (encPair encBits encBits) encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp
          ((ComputableInPolyTime.const 2).prod
            (ComputableInPolyTime.length_bits.comp (.fst encBits encBits)))).prod
          (ComputableInPolyTime.const 3))
    exact ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.length_bits.comp (.snd encBits encBits)) hrhs
  have hV : ComputableInPolyTimeWithOracle O V (encPair encBits encBits) encBool :=
    oracle_bool_and (hlen.computableInPolyTimeWithOracle O) (oracle_mem_fun O hpadWord)
  refine ⟨Polynomial.C 2 * Polynomial.X + Polynomial.C 3, V, hV, fun y => ?_⟩
  simp only [B_22, Set.mem_ofPred_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, encBits_apply, V, padWord, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨pad, hplen, hmem⟩; exact ⟨pad, hplen, hplen, hmem⟩
  · rintro ⟨pad, -, hplen, hmem⟩; exact ⟨pad, hplen, hmem⟩

private theorem cons_image_mem_NPWithOracle {O A : Set (List Bool)} (b : Bool)
    (hA : A ∈ NPWithOracle O encBits) (hnil : ([] : List Bool) ∉ A) :
    {z : List Bool | ∃ x ∈ A, z = b :: x} ∈ NPWithOracle O encBits := by
  let f : List Bool → List Bool := fun z => if z.head? == some b then z.tail else []
  have hf : ComputableInPolyTime f encBits encBits := by
    have hlen : ComputableInPolyTime (fun z : List Bool => decide (0 < z.length))
        encBits encBool :=
      ComputableInPolyTime.unary_lt.comp
        ((ComputableInPolyTime.const 0).prod ComputableInPolyTime.length_bits)
    have hhd0 : ComputableInPolyTime (fun z : List Bool => z.headD false == b)
        encBits encBool := by fun_prop
    have hcond : ComputableInPolyTime (fun z : List Bool => z.head? == some b)
        encBits encBool :=
      (ComputableInPolyTime.bool_and.comp (hlen.prod hhd0)).of_enc_eq fun z => by
        congr 1; cases z <;> simp
    have htail : ComputableInPolyTime (List.tail : List Bool → List Bool) encBits encBits := by
      fun_prop
    exact (ComputableInPolyTime.ite hcond htail (ComputableInPolyTime.const [])).of_enc_eq fun z =>
      by cases z with | nil => simp [f] | cons c cs => by_cases hcb : c = b <;> simp [f, hcb]
  refine PolyTimeReducibleWithOracle.mem_NPWithOracle
    ⟨f, hf.computableInPolyTimeWithOracle O, fun z => ?_⟩ hA
  cases z with
  | nil => simp [f, hnil]
  | cons c cs =>
    by_cases hcb : c = b
    · subst hcb; simp [f]
    · simp [f, hcb, hnil]

/-! ### Growth bounds for stage selection -/

private theorem exists_poly_lt_two_pow_pred (C D : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, C * (n + 1) ^ D < 2 ^ (n - 1) := by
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
    rw [hpow]; push_cast; ring
  have hev := (tendsto_order.mp hlim).2 1 (by norm_num)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨max N 1, fun n hn => ?_⟩
  have hlt := hN n (le_trans (le_max_left _ _) hn)
  have hpos : (0 : ℝ) < ((2 ^ (n - 1) : ℕ) : ℝ) := by positivity
  rw [div_lt_one hpos] at hlt
  exact_mod_cast hlt

private theorem exists_large_track_tower22 (t B : ℕ) (F : OracleCandidate) (M₁ M₂ : NPCandidate) :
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
  obtain ⟨N, hN⟩ := exists_poly_lt_two_pow_pred C D
  let m := Nat.pair t (max B N)
  refine ⟨m, congrArg Prod.fst (Nat.unpair_pair t (max B N)), ?_, ?_⟩
  · have h1 : max B N ≤ m := Nat.right_le_pair t (max B N)
    have h2 : m < tower m := lt_tower m
    omega
  · have h1 : max B N ≤ m := Nat.right_le_pair t (max B N)
    have h2 : m < tower m := lt_tower m
    rw [hP]
    exact lt_of_le_of_lt (hCD (tower m)) (hN (tower m) (by omega))

private theorem exists_m_for_L0 (B : ℕ) (F : OracleCandidate) :
    ∃ m : ℕ, B ≤ 4 * m + 3 ∧ F.clock (4 * m + 3) < 2 ^ (4 * m + 3) := by
  obtain ⟨N, hN⟩ := exists_poly_lt_two_pow_pred F.2.2.2.1 F.2.2.2.2
  refine ⟨max B N, by omega, ?_⟩
  have hlt := hN (4 * max B N + 3) (by omega)
  have hpow : 2 ^ (4 * max B N + 3 - 1) ≤ 2 ^ (4 * max B N + 3) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  exact lt_of_lt_of_le hlt hpow

/-! ### Stage construction for Theorem 22 -/

private structure Stage22State where
  bound : ℕ
  frozen : Set (List Bool)
  protectedTracks : Finset (ℕ × ℕ)

/-- Valid infinite extension of a Theorem 22 stage state. -/
private def ValidExt22 (st : Stage22State) (D : Set (List Bool)) : Prop :=
  (∀ w ∈ D, w.length % 2 = 0 → ∃ m, w.length = tower m) ∧
  (∀ w, w.length < st.bound → (w ∈ D ↔ w ∈ st.frozen)) ∧
  (∀ tb ∈ st.protectedTracks, ∀ m, isTowerOnTrack tb.1 tb.2 (tower m) = true →
    ∀ u v, u.length = tower m → v.length = tower m → u ∈ D → v ∈ D → u.head? = v.head?) ∧
  (∀ y pad : List Bool, pad.length = 2 * y.length + 3 →
    (false :: frame y ++ pad) ∈ D → y ∉ K D)

/-- State invariant: `6 ≤ bound`, `frozen` is supported below `bound`, and `frozen` itself is a
valid extension. -/
private def StateInv22 (st : Stage22State) : Prop :=
  6 ≤ st.bound ∧ (∀ w ∈ st.frozen, w.length < st.bound) ∧ ValidExt22 st st.frozen

private def initState22 : Stage22State := ⟨6, ∅, ∅⟩

private theorem stateInv22_init : StateInv22 initState22 :=
  ⟨le_refl 6, fun _ h => False.elim h,
    fun _ h => False.elim h, fun _ _ => Iff.rfl, fun _ h => False.elim (Finset.notMem_empty _ h),
    fun _ _ _ h => False.elim h⟩

private theorem validExt22_of_le {st₁ st₂ : Stage22State} {D : Set (List Bool)}
    (hle : st₁.bound ≤ st₂.bound)
    (hfr : ∀ w, w.length < st₁.bound → (w ∈ st₂.frozen ↔ w ∈ st₁.frozen))
    (hprot : st₁.protectedTracks ⊆ st₂.protectedTracks)
    (hD : ValidExt22 st₂ D) : ValidExt22 st₁ D :=
  ⟨hD.1, fun w hw => (hD.2.1 w (lt_of_lt_of_le hw hle)).trans (hfr w hw),
    fun tb htb => hD.2.2.1 tb (hprot htb), hD.2.2.2⟩

private theorem stateInv22_freeze {st : Stage22State} {D : Set (List Bool)} {B' : ℕ}
    (hinv : StateInv22 st) (hD : ValidExt22 st D) (hB : st.bound ≤ B') :
    StateInv22 ⟨B', {w | w.length < B' ∧ w ∈ D}, st.protectedTracks⟩ := by
  refine ⟨hinv.1.trans hB, fun _ hw => hw.1, ?_, ?_, ?_, ?_⟩
  · intro w hw heven; exact hD.1 w hw.2 heven
  · intro w hw; simp [hw]
  · intro tb htb m hm u v hu hv huD hvD
    exact hD.2.2.1 tb htb m hm u v hu hv huD.2 hvD.2
  · intro y pad hpad hmem
    have hy_lt : y.length < B' := by
      have hlen := length_padWord y pad hpad
      have := hmem.1; omega
    have hK_eq : y ∈ K {w | w.length < B' ∧ w ∈ D} ↔ y ∈ K D := by
      apply K_local; intro q hq; simp [lt_trans hq hy_lt]
    rw [hK_eq]
    exact hD.2.2.2 y pad hpad hmem.2

private theorem validExt22_insert_tower {st : Stage22State} {m : ℕ} {u : List Bool}
    (hinv : StateInv22 st) (hm : st.bound ≤ tower m) (hu : u.length = tower m) :
    ValidExt22 st (insert u st.frozen) := by
  have hu_ge : st.bound ≤ u.length := hu ▸ hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw heven
    rcases Set.mem_insert_iff.mp hw with rfl | hw'
    · exact ⟨m, hu⟩
    · exact hinv.2.2.1 w hw' heven
  · intro w hw
    have hne : w ≠ u := fun h => by subst h; omega
    simp [hne]
  · intro tb htb m' hm' u₁ u₂ hu₁ hu₂ h1 h2
    rcases Set.mem_insert_iff.mp h1 with rfl | h1' <;>
      rcases Set.mem_insert_iff.mp h2 with rfl | h2'
    · rfl
    · exfalso; have := hinv.2.1 u₂ h2'; omega
    · exfalso; have := hinv.2.1 u₁ h1'; omega
    · exact hinv.2.2.2.2.1 tb htb m' hm' u₁ u₂ hu₁ hu₂ h1' h2'
  · intro y pad hpad hmem
    have hlen := length_padWord y pad hpad
    have hne : false :: frame y ++ pad ≠ u := by
      intro h; have hev := even_tower m; rw [← hu, ← h, hlen] at hev; omega
    have hmem' : (false :: frame y ++ pad) ∈ st.frozen :=
      (Set.mem_insert_iff.mp hmem).resolve_left hne
    have hy_lt : y.length < u.length := by have := hinv.2.1 _ hmem'; omega
    have hK_eq : y ∈ K (insert u st.frozen) ↔ y ∈ K st.frozen := by
      apply K_local; intro q hq
      have hqu : q ≠ u := fun h => by subst h; omega
      simp [hqu]
    rw [hK_eq]
    exact hinv.2.2.2.2.2 y pad hpad hmem'

private theorem validExt22_insert_odd3 {st : Stage22State} {w : List Bool}
    (hinv : StateInv22 st) (hge : st.bound ≤ w.length) (hmod : w.length % 4 = 3) :
    ValidExt22 st (insert w st.frozen) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz heven
    rcases Set.mem_insert_iff.mp hz with rfl | hz'
    · omega
    · exact hinv.2.2.1 z hz' heven
  · intro z hz
    have hne : z ≠ w := fun h => by subst h; omega
    simp [hne]
  · intro tb htb m' hm' u₁ u₂ hu₁ hu₂ h1 h2
    have hev := even_tower m'
    have hu1_ne : u₁ ≠ w := fun h => by subst h; omega
    have hu2_ne : u₂ ≠ w := fun h => by subst h; omega
    exact hinv.2.2.2.2.1 tb htb m' hm' u₁ u₂ hu₁ hu₂
      ((Set.mem_insert_iff.mp h1).resolve_left hu1_ne)
      ((Set.mem_insert_iff.mp h2).resolve_left hu2_ne)
  · intro y pad hpad hmem
    have hlen := length_padWord y pad hpad
    have hne : false :: frame y ++ pad ≠ w := fun h => by rw [h] at hlen; omega
    have hmem' : (false :: frame y ++ pad) ∈ st.frozen :=
      (Set.mem_insert_iff.mp hmem).resolve_left hne
    have hy_lt : y.length < w.length := by have := hinv.2.1 _ hmem'; omega
    have hK_eq : y ∈ K (insert w st.frozen) ↔ y ∈ K st.frozen := by
      apply K_local; intro q hq
      have hqw : q ≠ w := fun h => by subst h; omega
      simp [hqw]
    rw [hK_eq]
    exact hinv.2.2.2.2.2 y pad hpad hmem'

private theorem validExt22_insert_pad {st : Stage22State} {y pad : List Bool}
    (hinv : StateInv22 st) (hpad : pad.length = 2 * y.length + 3)
    (hge : st.bound ≤ 4 * y.length + 5) (hnotK : y ∉ K st.frozen) :
    ValidExt22 st (insert (false :: frame y ++ pad) st.frozen) := by
  set u := false :: frame y ++ pad
  have hulen : u.length = 4 * y.length + 5 := length_padWord y pad hpad
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz heven
    rcases Set.mem_insert_iff.mp hz with rfl | hz'
    · omega
    · exact hinv.2.2.1 z hz' heven
  · intro z hz
    have hne : z ≠ u := fun h => by subst h; omega
    simp [hne]
  · intro tb htb m' hm' u₁ u₂ hu₁ hu₂ h1 h2
    have hev := even_tower m'
    have hu1_ne : u₁ ≠ u := fun h => by subst h; omega
    have hu2_ne : u₂ ≠ u := fun h => by subst h; omega
    exact hinv.2.2.2.2.1 tb htb m' hm' u₁ u₂ hu₁ hu₂
      ((Set.mem_insert_iff.mp h1).resolve_left hu1_ne)
      ((Set.mem_insert_iff.mp h2).resolve_left hu2_ne)
  · intro y' pad' hpad' hmem
    rcases Set.mem_insert_iff.mp hmem with heq | hmem'
    · have hy_eq : y' = y := padWord_inj_left heq
      subst hy_eq
      have hK_eq : y' ∈ K (insert u st.frozen) ↔ y' ∈ K st.frozen := by
        apply K_local; intro q hq
        have hqu : q ≠ u := fun h => by subst h; omega
        simp [hqu]
      rwa [hK_eq]
    · have hy'_lt : y'.length < u.length := by
        have hlen' := length_padWord y' pad' hpad'
        have := hinv.2.1 _ hmem'; omega
      have hK_eq : y' ∈ K (insert u st.frozen) ↔ y' ∈ K st.frozen := by
        apply K_local; intro q hq
        have hqu : q ≠ u := fun h => by subst h; omega
        simp [hqu]
      rw [hK_eq]
      exact hinv.2.2.2.2.2 y' pad' hpad' hmem'

private theorem exists_pad_notMem (y : List Bool) (Q : Finset (List Bool))
    (hcard : Q.card < 2 ^ (2 * y.length + 3)) :
    ∃ pad : List Bool, pad.length = 2 * y.length + 3 ∧ (false :: frame y ++ pad) ∉ Q := by
  let S : Finset (List Bool) :=
    Finset.univ.image (fun f : Fin (2 * y.length + 3) → Bool => false :: frame y ++ List.ofFn f)
  have hScard : S.card = 2 ^ (2 * y.length + 3) := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have htail : frame y ++ List.ofFn a = frame y ++ List.ofFn b := (List.cons.inj hab).2
      exact List.ofFn_injective (List.append_cancel_left htail)
  have hne : (S \ Q).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : S ⊆ Q := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨u, hu⟩ := hne
  rw [Finset.mem_sdiff] at hu
  obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hu.1
  exact ⟨List.ofFn f, by simp, hu.2⟩

/-- One stage of the Theorem 22 oracle construction:
- `s % 3 = 0`: force intersection of `(M_i, M_j)` or protect track `Nat.pair i j`;
- `s % 3 = 1`: defeat candidate reduction `F_r` to `(M_i, M_j)` on track `Nat.pair i j`;
- `s % 3 = 2`: defeat candidate reduction `F_r` from `L0_22 O` to `K O ∪ B_22 O`. -/
private noncomputable def stage22Step (s : ℕ) (st : Stage22State) : Stage22State := by
  classical
  exact
    if s % 3 = 0 then
      let ij := s / 3
      let i := (Nat.unpair ij).1
      let j := (Nat.unpair ij).2
      if h : ∃ D, ValidExt22 st D ∧
          ∃ x, x ∈ (enumNPCandidate i).lang D ∧ x ∈ (enumNPCandidate j).lang D then
        let D := Classical.choose h
        let x := Classical.choose (Classical.choose_spec h).2
        let B' := max st.bound
          (max ((enumNPCandidate i).stepBound x.length)
            ((enumNPCandidate j).stepBound x.length) + 1)
        ⟨B', {w | w.length < B' ∧ w ∈ D}, st.protectedTracks⟩
      else
        ⟨st.bound, st.frozen, insert (ij, st.bound) st.protectedTracks⟩
    else if s % 3 = 1 then
      let k := s / 3
      let ij := (Nat.unpair k).1
      let r := (Nat.unpair k).2
      let i := (Nat.unpair ij).1
      let j := (Nat.unpair ij).2
      let m := Classical.choose
        (exists_large_track_tower22 ij st.bound (enumOracleCandidate r)
          (enumNPCandidate i) (enumNPCandidate j))
      let x := List.replicate (tower m) false
      let cF := (enumOracleCandidate r).clock (tower m)
      let ci := (enumNPCandidate i).stepBound cF
      let cj := (enumNPCandidate j).stepBound cF
      if hA : ∃ u : List Bool, u.length = tower m ∧ u.head? = some false ∧
          (enumOracleCandidate r).eval (insert u st.frozen) x ∉
            (enumNPCandidate i).lang (insert u st.frozen) then
        let u := Classical.choose hA
        let B' := max (tower m + 1) (max cF ci + 1)
        ⟨B', insert u st.frozen, st.protectedTracks⟩
      else if hB : ∃ v : List Bool, v.length = tower m ∧ v.head? = some true ∧
          (enumOracleCandidate r).eval (insert v st.frozen) x ∉
            (enumNPCandidate j).lang (insert v st.frozen) then
        let v := Classical.choose hB
        let B' := max (tower m + 1) (max cF cj + 1)
        ⟨B', insert v st.frozen, st.protectedTracks⟩
      else
        st
    else
      let r := s / 3
      let Fr := enumOracleCandidate r
      let m := Classical.choose (exists_m_for_L0 st.bound Fr)
      let n := 4 * m + 3
      let x := List.replicate n false
      let y := Fr.eval st.frozen x
      if y ∈ K st.frozen ∨ y ∈ B_22 st.frozen then
        let B' := max (n + 1) (max (Fr.clock n) (4 * y.length + 6) + 1)
        ⟨B', st.frozen, st.protectedTracks⟩
      else if y.length ≤ n then
        let Q := (Fr.queries st.frozen x).toFinset
        if hQ : Q.card < 2 ^ n then
          let w := Classical.choose (exists_word_of_length_notMem hQ)
          let B' := max (n + 1) (max (Fr.clock n) (4 * y.length + 6) + 1)
          ⟨B', insert w st.frozen, st.protectedTracks⟩
        else st
      else
        let Q := (Fr.queries st.frozen x).toFinset
        if hQ : Q.card < 2 ^ (2 * y.length + 3) then
          let pad := Classical.choose (exists_pad_notMem y Q hQ)
          let B' := max (4 * y.length + 6) (Fr.clock n + 1)
          ⟨B', insert (false :: frame y ++ pad) st.frozen, st.protectedTracks⟩
        else st

private noncomputable def stage22Seq : ℕ → Stage22State
  | 0 => initState22
  | s + 1 => stage22Step s (stage22Seq s)

private def oracle22 : Set (List Bool) :=
  {w | ∃ s, w.length < (stage22Seq s).bound ∧ w ∈ (stage22Seq s).frozen}

private theorem stage22Step_preserves (s : ℕ) (st : Stage22State) (hinv : StateInv22 st) :
    StateInv22 (stage22Step s st) ∧
    st.bound ≤ (stage22Step s st).bound ∧
    (∀ w, w.length < st.bound → (w ∈ (stage22Step s st).frozen ↔ w ∈ st.frozen)) ∧
    st.protectedTracks ⊆ (stage22Step s st).protectedTracks := by
  classical
  unfold stage22Step
  by_cases h0 : s % 3 = 0
  · simp only [h0, ↓reduceIte]
    split_ifs with h1
    · set D := Classical.choose h1
      have hD : ValidExt22 st D := (Classical.choose_spec h1).1
      refine ⟨stateInv22_freeze hinv hD (le_max_left _ _), le_max_left _ _, fun w hw => ?_,
        Finset.Subset.refl _⟩
      exact ⟨fun h => (hD.2.1 w hw).mp h.2,
        fun h => ⟨lt_of_lt_of_le hw (le_max_left _ _), (hD.2.1 w hw).mpr h⟩⟩
    · refine ⟨⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, ?_, hinv.2.2.2.2.2⟩,
        le_refl _, fun _ _ => Iff.rfl, Finset.subset_insert _ _⟩
      intro tb htb m hm u v hu hv huF hvF
      rcases Finset.mem_insert.mp htb with rfl | htb'
      · exfalso
        obtain ⟨m', hm'ge, hm'eq, _⟩ :=
          (isTowerOnTrack_eq_true_iff (s / 3) st.bound (tower m)).mp hm
        have := hinv.2.1 u huF; omega
      · exact hinv.2.2.2.2.1 tb htb' m hm u v hu hv huF hvF
  · by_cases h1 : s % 3 = 1
    · simp only [h0, ↓reduceIte]
      simp only [h1, ↓reduceIte]
      set m := Classical.choose
        (exists_large_track_tower22 (Nat.unpair (s / 3)).1 st.bound
          (enumOracleCandidate (Nat.unpair (s / 3)).2)
          (enumNPCandidate (Nat.unpair (Nat.unpair (s / 3)).1).1)
          (enumNPCandidate (Nat.unpair (Nat.unpair (s / 3)).1).2))
      set hm := Classical.choose_spec
        (exists_large_track_tower22 (Nat.unpair (s / 3)).1 st.bound
          (enumOracleCandidate (Nat.unpair (s / 3)).2)
          (enumNPCandidate (Nat.unpair (Nat.unpair (s / 3)).1).1)
          (enumNPCandidate (Nat.unpair (Nat.unpair (s / 3)).1).2))
      split_ifs with hA hB
      · set u := Classical.choose hA
        have hu : u.length = tower m := (Classical.choose_spec hA).1
        have hB' : ∀ b, st.bound ≤ max (tower m + 1) b := fun b =>
          le_trans hm.2.1 (le_trans (Nat.le_succ _) (le_max_left _ b))
        have hval := validExt22_insert_tower hinv hm.2.1 hu
        have hsub : ∀ b, ∀ w ∈ insert u st.frozen, w.length < max (tower m + 1) b := by
          intro b w hw
          rcases Set.mem_insert_iff.mp hw with rfl | hw'
          · exact lt_of_lt_of_le (by omega) (le_max_left _ b)
          · exact lt_of_lt_of_le (hinv.2.1 w hw') (hB' b)
        refine ⟨⟨hinv.1.trans (hB' _), hsub _, hval.1, fun _ _ => Iff.rfl, hval.2.2.1, hval.2.2.2⟩,
          hB' _, fun w hw => ?_, Finset.Subset.refl _⟩
        have hne : w ≠ u := fun h => by subst h; have htm : st.bound ≤ tower m := hm.2.1; omega
        simp [hne]
      · set v := Classical.choose hB
        have hv : v.length = tower m := (Classical.choose_spec hB).1
        have hB' : ∀ b, st.bound ≤ max (tower m + 1) b := fun b =>
          le_trans hm.2.1 (le_trans (Nat.le_succ _) (le_max_left _ b))
        have hval := validExt22_insert_tower hinv hm.2.1 hv
        have hsub : ∀ b, ∀ w ∈ insert v st.frozen, w.length < max (tower m + 1) b := by
          intro b w hw
          rcases Set.mem_insert_iff.mp hw with rfl | hw'
          · exact lt_of_lt_of_le (by omega) (le_max_left _ b)
          · exact lt_of_lt_of_le (hinv.2.1 w hw') (hB' b)
        refine ⟨⟨hinv.1.trans (hB' _), hsub _, hval.1, fun _ _ => Iff.rfl, hval.2.2.1, hval.2.2.2⟩,
          hB' _, fun w hw => ?_, Finset.Subset.refl _⟩
        have hne : w ≠ v := fun h => by subst h; have htm : st.bound ≤ tower m := hm.2.1; omega
        simp [hne]
      · exact ⟨hinv, le_refl _, fun _ _ => Iff.rfl, Finset.Subset.refl _⟩
    · simp only [h0, h1, ↓reduceIte]
      set m := Classical.choose (exists_m_for_L0 st.bound (enumOracleCandidate (s / 3)))
      set hm := Classical.choose_spec (exists_m_for_L0 st.bound (enumOracleCandidate (s / 3)))
      set y := (enumOracleCandidate (s / 3)).eval st.frozen (List.replicate (4 * m + 3) false)
      split_ifs with hK hyle hQ1 hQ2
      · have hB : ∀ b, st.bound ≤ max (4 * m + 3 + 1) b := fun b =>
          le_trans hm.1 (le_trans (Nat.le_succ _) (le_max_left _ b))
        refine ⟨⟨hinv.1.trans (hB _), fun w hw => lt_of_lt_of_le (hinv.2.1 w hw) (hB _),
          hinv.2.2.1, fun _ _ => Iff.rfl, hinv.2.2.2.2.1, hinv.2.2.2.2.2⟩,
          hB _, fun _ _ => Iff.rfl, Finset.Subset.refl _⟩
      · set w := Classical.choose (exists_word_of_length_notMem hQ1)
        have hwlen : w.length = 4 * m + 3 :=
          (Classical.choose_spec (exists_word_of_length_notMem hQ1)).1
        have hB : ∀ b, st.bound ≤ max (4 * m + 3 + 1) b := fun b =>
          le_trans hm.1 (le_trans (Nat.le_succ _) (le_max_left _ b))
        have hm1 : st.bound ≤ 4 * m + 3 := hm.1
        have hval := validExt22_insert_odd3 (w := w) hinv (by omega) (by omega)
        have hsub : ∀ b, ∀ z ∈ insert w st.frozen, z.length < max (4 * m + 3 + 1) b := by
          intro b z hz
          rcases Set.mem_insert_iff.mp hz with rfl | hz'
          · exact lt_of_lt_of_le (by omega) (le_max_left _ b)
          · exact lt_of_lt_of_le (hinv.2.1 z hz') (hB b)
        refine ⟨⟨hinv.1.trans (hB _), hsub _, hval.1, fun _ _ => Iff.rfl, hval.2.2.1, hval.2.2.2⟩,
          hB _, fun z hz => ?_, Finset.Subset.refl _⟩
        have hne : z ≠ w := fun h => by subst h; omega
        simp [hne]
      · exact ⟨hinv, le_refl _, fun _ _ => Iff.rfl, Finset.Subset.refl _⟩
      · set pad := Classical.choose (exists_pad_notMem y _ hQ2)
        have hpad : pad.length = 2 * y.length + 3 :=
          (Classical.choose_spec (exists_pad_notMem y _ hQ2)).1
        have hnotK : y ∉ K st.frozen := fun h => hK (Or.inl h)
        have hulen := length_padWord y pad hpad
        have hm1 : st.bound ≤ 4 * m + 3 := hm.1
        change ¬y.length ≤ 4 * m + 3 at hyle
        have hge : st.bound ≤ 4 * y.length + 5 := by omega
        have hB : ∀ b, st.bound ≤ max (4 * y.length + 6) b := fun b =>
          le_trans hge (le_trans (by omega) (le_max_left _ b))
        have hval := validExt22_insert_pad hinv hpad hge hnotK
        have hsub : ∀ b, ∀ z ∈ insert (false :: frame y ++ pad) st.frozen,
            z.length < max (4 * y.length + 6) b := by
          intro b z hz
          rcases Set.mem_insert_iff.mp hz with rfl | hz'
          · exact lt_of_lt_of_le (by omega) (le_max_left _ b)
          · exact lt_of_lt_of_le (hinv.2.1 z hz') (hB b)
        refine ⟨⟨hinv.1.trans (hB _), hsub _, hval.1, fun _ _ => Iff.rfl, hval.2.2.1, hval.2.2.2⟩,
          hB _, fun z hz => ?_, Finset.Subset.refl _⟩
        have hne : z ≠ false :: (frame y ++ pad) := fun h => by
          rw [h] at hz; simp only [List.cons_append] at hulen; omega
        simp [hne]
      · exact ⟨hinv, le_refl _, fun _ _ => Iff.rfl, Finset.Subset.refl _⟩

private theorem stage22Seq_inv (s : ℕ) :
    StateInv22 (stage22Seq s) ∧
    ∀ s' ≤ s, (stage22Seq s').bound ≤ (stage22Seq s).bound ∧
      (∀ w, w.length < (stage22Seq s').bound →
        (w ∈ (stage22Seq s).frozen ↔ w ∈ (stage22Seq s').frozen)) ∧
      (stage22Seq s').protectedTracks ⊆ (stage22Seq s).protectedTracks := by
  induction s with
  | zero =>
    refine ⟨stateInv22_init, fun s' hs' => ?_⟩
    have h0 : s' = 0 := by omega
    subst h0
    exact ⟨le_refl _, fun _ _ => Iff.rfl, Finset.Subset.refl _⟩
  | succ s ih =>
    have hstep := stage22Step_preserves s (stage22Seq s) ih.1
    refine ⟨hstep.1, fun s' hs' => ?_⟩
    rcases Nat.eq_or_lt_of_le hs' with rfl | hlt
    · exact ⟨le_refl _, fun _ _ => Iff.rfl, Finset.Subset.refl _⟩
    · have hprev := ih.2 s' (Nat.le_of_lt_succ hlt)
      exact ⟨hprev.1.trans hstep.2.1,
        fun w hw => (hstep.2.2.1 w (lt_of_lt_of_le hw hprev.1)).trans (hprev.2.1 w hw),
        hprev.2.2.trans hstep.2.2.2⟩

private theorem stage22Seq_bound_unbounded (B : ℕ) : ∃ s, B < (stage22Seq s).bound := by
  classical
  -- Stage `3 * r + 2` always sets `bound ≥ 4 * m + 4 ≥ st.bound + 1`!
  suffices h : ∀ k : ℕ, k ≤ (stage22Seq (3 * k)).bound by
    exact ⟨3 * (B + 1), by have := h (B + 1); omega⟩
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    have hle1 : (stage22Seq (3 * k)).bound ≤ (stage22Seq (3 * k + 2)).bound :=
      ((stage22Seq_inv (3 * k + 2)).2 (3 * k) (by omega)).1
    have hstep_gt : (stage22Seq (3 * k + 2)).bound < (stage22Seq (3 * k + 3)).bound := by
      change (stage22Seq (3 * k + 2)).bound <
        (stage22Step (3 * k + 2) (stage22Seq (3 * k + 2))).bound
      set st := stage22Seq (3 * k + 2)
      set Fr := enumOracleCandidate ((3 * k + 2) / 3)
      set hm := Classical.choose_spec (exists_m_for_L0 st.bound Fr)
      set n := 4 * Classical.choose (exists_m_for_L0 st.bound Fr) + 3
      set x := List.replicate n false
      set y := Fr.eval st.frozen x
      have hQ_lt : (Fr.queries st.frozen x).toFinset.card < 2 ^ n :=
        lt_of_le_of_lt ((List.toFinset_card_le _).trans
          (by simpa [x] using Fr.length_queries_le st.frozen x)) hm.2
      unfold stage22Step
      have hm0 : ¬(3 * k + 2) % 3 = 0 := by omega
      have hm1 : ¬(3 * k + 2) % 3 = 1 := by omega
      simp only [hm0, hm1, ↓reduceIte]
      split_ifs with hK hyle hQ2
      · exact lt_of_le_of_lt hm.1 (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
      · exact lt_of_le_of_lt hm.1 (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
      · change ¬y.length ≤ n at hyle
        have : st.bound < 4 * y.length + 6 := by have := hm.1; omega
        exact lt_of_lt_of_le this (le_max_left _ _)
      · change ¬y.length ≤ n at hyle
        exfalso; apply hQ2
        exact lt_of_lt_of_le hQ_lt (Nat.pow_le_pow_right (by norm_num)
          (by change n ≤ 2 * y.length + 3; omega))
    have : 3 * (k + 1) = 3 * k + 3 := by omega
    rw [this]; omega

private theorem mem_oracle22_iff {s : ℕ} {w : List Bool} (hw : w.length < (stage22Seq s).bound) :
    w ∈ oracle22 ↔ w ∈ (stage22Seq s).frozen := by
  constructor
  · rintro ⟨s', hlt', hw'⟩
    rcases le_total s s' with hle | hle
    · exact (((stage22Seq_inv s').2 s hle).2.1 w hw).mp hw'
    · exact (((stage22Seq_inv s).2 s' hle).2.1 w hlt').mpr hw'
  · intro hw'; exact ⟨s, hw, hw'⟩

private theorem oracle22_validExt (s : ℕ) : ValidExt22 (stage22Seq s) oracle22 := by
  refine ⟨?_, fun w hw => mem_oracle22_iff hw, ?_, ?_⟩
  · intro w hw heven
    obtain ⟨s', hlt, hw'⟩ := hw
    exact (stage22Seq_inv s').1.2.2.1 w hw' heven
  · intro tb htb m hm u v hu hv huO hvO
    obtain ⟨s', hs'⟩ := stage22Seq_bound_unbounded (max (tower m) (stage22Seq s).bound)
    let S := max s s'
    have hlt_S : tower m < (stage22Seq S).bound :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hs')
        (((stage22Seq_inv S).2 s' (le_max_right _ _)).1)
    have htb_S : tb ∈ (stage22Seq S).protectedTracks :=
      ((stage22Seq_inv S).2 s (le_max_left _ _)).2.2 htb
    exact (stage22Seq_inv S).1.2.2.2.2.1 tb htb_S m hm u v hu hv
      ((mem_oracle22_iff (hu ▸ hlt_S)).mp huO) ((mem_oracle22_iff (hv ▸ hlt_S)).mp hvO)
  · intro y pad hpad hmem
    obtain ⟨s', hlt, hw'⟩ := hmem
    have hy_lt : y.length < (stage22Seq s').bound := by
      have := length_padWord y pad hpad; omega
    have hK_eq : y ∈ K oracle22 ↔ y ∈ K (stage22Seq s').frozen := by
      apply K_local; intro q hq; exact mem_oracle22_iff (lt_trans hq hy_lt)
    rw [hK_eq]
    exact (stage22Seq_inv s').1.2.2.2.2.2 y pad hpad hw'

/-! ### Part 1: `¬HasCompleteDisjNPWithOracle oracle22` -/

private theorem no_complete_disjNP_oracle22 : ¬HasCompleteDisjNPWithOracle oracle22 := by
  classical
  rintro ⟨⟨A, B, hDisj⟩, ⟨hA, hB⟩, hHard⟩
  dsimp only at hA hB
  obtain ⟨Mi, hMi⟩ := exists_npCandidate_of_mem_NPWithOracle hA
  obtain ⟨Mj, hMj⟩ := exists_npCandidate_of_mem_NPWithOracle hB
  obtain ⟨i, hi⟩ := enumNPCandidate_surjective Mi
  obtain ⟨j, hj⟩ := enumNPCandidate_surjective Mj
  let ij := Nat.pair i j
  let s0 := 3 * ij
  have hs0_mod : s0 % 3 = 0 := by omega
  have hs0_div : s0 / 3 = ij := by omega
  have hV1_false : ¬∃ D, ValidExt22 (stage22Seq s0) D ∧
      ∃ x, x ∈ (enumNPCandidate i).lang D ∧ x ∈ (enumNPCandidate j).lang D := by
    intro hV1
    have hsucc : stage22Seq (s0 + 1) = stage22Step s0 (stage22Seq s0) := rfl
    unfold stage22Step at hsucc
    simp only [hs0_mod, ↓reduceIte, hs0_div, ij, Nat.unpair_pair, hV1, ↓reduceDIte] at hsucc
    set D := Classical.choose hV1
    set x := Classical.choose (Classical.choose_spec hV1).2
    have hxspec := Classical.choose_spec (Classical.choose_spec hV1).2
    have hagree : ∀ q : List Bool,
        q.length < max ((enumNPCandidate i).stepBound x.length)
          ((enumNPCandidate j).stepBound x.length) + 1 →
        (q ∈ oracle22 ↔ q ∈ D) := by
      intro q hq
      have hlt : q.length < (stage22Seq (s0 + 1)).bound := by
        rw [hsucc]; exact lt_of_lt_of_le hq (le_max_right _ _)
      have h1 := mem_oracle22_iff hlt
      rw [hsucc] at h1 hlt
      exact h1.trans ⟨fun h => h.2, fun h => ⟨hlt, h⟩⟩
    have hxMi : x ∈ (enumNPCandidate i).lang oracle22 := by
      obtain ⟨w, hacc⟩ := hxspec.1
      refine ⟨w, ((enumNPCandidate i).accepts_congr_queries fun q hq => ?_).mp hacc⟩
      exact (hagree q (lt_of_lt_of_le ((enumNPCandidate i).length_lt_of_mem_queries hacc.1 hq)
        (le_trans (le_max_left _ _) (Nat.le_succ _)))).symm
    have hxMj : x ∈ (enumNPCandidate j).lang oracle22 := by
      obtain ⟨w, hacc⟩ := hxspec.2
      refine ⟨w, ((enumNPCandidate j).accepts_congr_queries fun q hq => ?_).mp hacc⟩
      exact (hagree q (lt_of_lt_of_le ((enumNPCandidate j).length_lt_of_mem_queries hacc.1 hq)
        (le_trans (le_max_right _ _) (Nat.le_succ _)))).symm
    rw [hi, hMi] at hxMi; rw [hj, hMj] at hxMj
    exact Set.disjoint_left.mp hDisj hxMi hxMj
  let b0 := (stage22Seq s0).bound
  have hprot_s0 : (ij, b0) ∈ (stage22Seq (s0 + 1)).protectedTracks := by
    have hsucc : stage22Seq (s0 + 1) = stage22Step s0 (stage22Seq s0) := rfl
    unfold stage22Step at hsucc
    simp only [hs0_mod, ↓reduceIte, hs0_div, ij, Nat.unpair_pair, hV1_false, ↓reduceDIte] at hsucc
    rw [hsucc]; exact Finset.mem_insert_self _ _
  have hunif : ∀ n, isTowerOnTrack ij b0 n = true →
      ∀ u v, u.length = n → v.length = n → u ∈ oracle22 → v ∈ oracle22 → u.head? = v.head? := by
    intro n hn
    obtain ⟨m, _, rfl, _⟩ := (isTowerOnTrack_eq_true_iff ij b0 n).mp hn
    exact (oracle22_validExt (s0 + 1)).2.2.1 (ij, b0) hprot_s0 m hn
  obtain ⟨f, hf, hfYes, hfNo⟩ := hHard
    ⟨A_track ij b0 oracle22, B_track ij b0 oracle22, disjoint_A_track_B_track hunif⟩
    ⟨A_track_mem_NPWithOracle ij b0 oracle22, B_track_mem_NPWithOracle ij b0 oracle22⟩
  obtain ⟨Fr, hFr⟩ := exists_oracleCandidate_of_computableInPolyTimeWithOracle hf
  obtain ⟨r, hr⟩ := enumOracleCandidate_surjective Fr
  let k := Nat.pair ij r
  let s := 3 * k + 1
  have hs_gt : s0 + 1 ≤ s := by
    have := Nat.unpair_left_le k; rw [Nat.unpair_pair] at this; omega
  have hs_mod0 : ¬s % 3 = 0 := by omega
  have hs_mod1 : s % 3 = 1 := by omega
  have hs_div : s / 3 = k := by omega
  set hm := exists_large_track_tower22 ij (stage22Seq s).bound (enumOracleCandidate r)
    (enumNPCandidate i) (enumNPCandidate j)
  set m := Classical.choose hm
  have hmSpec := Classical.choose_spec hm
  set x := List.replicate (tower m) false
  set cF := (enumOracleCandidate r).clock (tower m)
  set ci := (enumNPCandidate i).stepBound cF
  set cj := (enumNPCandidate j).stepBound cF
  set D0 := (stage22Seq s).frozen
  have htrack_m : isTowerOnTrack ij b0 (tower m) = true := by
    rw [isTowerOnTrack_eq_true_iff]
    have hb0_le : b0 ≤ (stage22Seq s).bound := ((stage22Seq_inv s).2 s0 (by omega)).1
    exact ⟨m, hb0_le.trans hmSpec.2.1, rfl, hmSpec.1⟩
  have hx_track : trackTest ij b0 x = true := by
    simp only [trackTest_eq, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', x,
      List.length_replicate, htrack_m, and_true]
    intro b hb; simp [List.eq_of_mem_replicate hb]
  -- Double counting proves at least one of `hA` or `hB` holds at stage `s`.
  have hFailOr :
      (∃ u : List Bool, u.length = tower m ∧ u.head? = some false ∧
        (enumOracleCandidate r).eval (insert u D0) x ∉
          (enumNPCandidate i).lang (insert u D0)) ∨
      (∃ v : List Bool, v.length = tower m ∧ v.head? = some true ∧
        (enumOracleCandidate r).eval (insert v D0) x ∉
          (enumNPCandidate j).lang (insert v D0)) := by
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
      ((enumOracleCandidate r).queries (insert u D0) x ++
        (enumNPCandidate i).queries (insert u D0)
          ((enumOracleCandidate r).eval (insert u D0) x) (w1 u)).toFinset
    let E2 : List Bool → Finset (List Bool) := fun v =>
      ((enumOracleCandidate r).queries (insert v D0) x ++
        (enumNPCandidate j).queries (insert v D0)
          ((enumOracleCandidate r).eval (insert v D0) x) (w2 v)).toFinset
    have hE1 : ∀ u ∈ U, (E1 u).card ≤ cF + ci := by
      intro u hu
      have hw1 : (enumNPCandidate i).accepts (insert u D0)
          ((enumOracleCandidate r).eval (insert u D0) x) (w1 u) := by
        simp only [w1, hu, ↓reduceDIte]
        exact Classical.choose_spec (hAllA u (hUmem u hu).1 (hUmem u hu).2)
      have hlenY : ((enumOracleCandidate r).eval (insert u D0) x).length ≤ cF := by
        simpa [cF, x] using (enumOracleCandidate r).length_eval_le_clock (insert u D0) x
      have hq1 : ((enumOracleCandidate r).queries (insert u D0) x).length ≤ cF := by
        simpa [cF, x] using (enumOracleCandidate r).length_queries_le (insert u D0) x
      have hq2 : ((enumNPCandidate i).queries (insert u D0)
          ((enumOracleCandidate r).eval (insert u D0) x) (w1 u)).length ≤ ci :=
        ((enumNPCandidate i).length_queries_le _ hw1.1).trans
          ((enumNPCandidate i).stepBound_mono hlenY)
      exact (List.toFinset_card_le _).trans (by rw [List.length_append]; omega)
    have hE2 : ∀ v ∈ V, (E2 v).card ≤ cF + cj := by
      intro v hv
      have hw2 : (enumNPCandidate j).accepts (insert v D0)
          ((enumOracleCandidate r).eval (insert v D0) x) (w2 v) := by
        simp only [w2, hv, ↓reduceDIte]
        exact Classical.choose_spec (hAllB v (hVmem v hv).1 (hVmem v hv).2)
      have hlenY : ((enumOracleCandidate r).eval (insert v D0) x).length ≤ cF := by
        simpa [cF, x] using (enumOracleCandidate r).length_eval_le_clock (insert v D0) x
      have hq1 : ((enumOracleCandidate r).queries (insert v D0) x).length ≤ cF := by
        simpa [cF, x] using (enumOracleCandidate r).length_queries_le (insert v D0) x
      have hq2 : ((enumNPCandidate j).queries (insert v D0)
          ((enumOracleCandidate r).eval (insert v D0) x) (w2 v)).length ≤ cj :=
        ((enumNPCandidate j).length_queries_le _ hw2.1).trans
          ((enumNPCandidate j).stepBound_mono hlenY)
      exact (List.toFinset_card_le _).trans (by rw [List.length_append]; omega)
    have hcard_lt : U.card * (cF + ci) + V.card * (cF + cj) < U.card * V.card := by
      rw [hUcard, hVcard, ← Nat.mul_add]
      exact Nat.mul_lt_mul_of_pos_left hmSpec.2.2 (by positivity)
    obtain ⟨u, huU, v, hvV, hvNot, huNot⟩ := exists_pair_not_adjacent U V E1 E2 hE1 hE2 hcard_lt
    let Duv : Set (List Bool) := insert u (insert v D0)
    have hDuv_valid : ValidExt22 (stage22Seq s0) Duv := by
      have hinvS := (stage22Seq_inv s).1
      have hmono0 := (stage22Seq_inv s).2 s0 (by omega)
      have huv_ge : (stage22Seq s).bound ≤ tower m := hmSpec.2.1
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro w hw heven
        rcases Set.mem_insert_iff.mp hw with hwu | hw'
        · exact ⟨m, hwu ▸ (hUmem u huU).1⟩
        · rcases Set.mem_insert_iff.mp hw' with hwv | hw''
          · exact ⟨m, hwv ▸ (hVmem v hvV).1⟩
          · exact hinvS.2.2.1 w hw'' heven
      · intro w hw
        have hw_s : w.length < (stage22Seq s).bound := lt_of_lt_of_le hw hmono0.1
        have hwu : w ≠ u := fun h => by have := (hUmem u huU).1; rw [h] at hw_s; omega
        have hwv : w ≠ v := fun h => by have := (hVmem v hvV).1; rw [h] at hw_s; omega
        simp only [Duv, Set.mem_insert_iff, hwu, hwv, false_or]
        exact hmono0.2.1 w hw
      · intro tb htb m' hm' u₁ u₂ hu₁ hu₂ h1 h2
        -- Any `(t', b') ∈ (stage22Seq s0).protectedTracks` was inserted at `3 * t' < s0 = 3 * ij`,
        -- so `t' < ij`, hence `tower m' ≠ tower m`!
        have htb_lt : tb.1 < ij := by
          have hgen : ∀ n : ℕ, ∀ p ∈ (stage22Seq n).protectedTracks, 3 * p.1 < n := by
            intro n
            induction n with
            | zero => intro p hp; exact False.elim (Finset.notMem_empty _ hp)
            | succ n ihn =>
              intro p hp
              change p ∈ (stage22Step n (stage22Seq n)).protectedTracks at hp
              unfold stage22Step at hp
              by_cases h0' : n % 3 = 0
              · simp only [h0', ↓reduceIte] at hp
                split_ifs at hp
                · exact Nat.lt_succ_of_lt (ihn p hp)
                · rcases Finset.mem_insert.mp hp with rfl | hp'
                  · omega
                  · exact Nat.lt_succ_of_lt (ihn p hp')
              · by_cases h1' : n % 3 = 1
                · simp only [h0', ↓reduceIte] at hp
                  simp only [h1', ↓reduceIte] at hp
                  split_ifs at hp <;> exact Nat.lt_succ_of_lt (ihn p hp)
                · simp only [h0', h1', ↓reduceIte] at hp
                  split_ifs at hp <;> exact Nat.lt_succ_of_lt (ihn p hp)
          have := hgen s0 tb htb; omega
        have hm'_ne : tower m' ≠ tower m := by
          intro heq
          obtain ⟨m'', -, heq', htr'⟩ := (isTowerOnTrack_eq_true_iff tb.1 tb.2 (tower m')).mp hm'
          have : m'' = m := tower_strictMono.injective (heq'.trans heq)
          have : tb.1 = ij := by rw [← htr', this, hmSpec.1]
          omega
        have hu1_u : u₁ ≠ u := fun h => hm'_ne (hu₁.symm.trans (h ▸ (hUmem u huU).1))
        have hu1_v : u₁ ≠ v := fun h => hm'_ne (hu₁.symm.trans (h ▸ (hVmem v hvV).1))
        have hu2_u : u₂ ≠ u := fun h => hm'_ne (hu₂.symm.trans (h ▸ (hUmem u huU).1))
        have hu2_v : u₂ ≠ v := fun h => hm'_ne (hu₂.symm.trans (h ▸ (hVmem v hvV).1))
        have h1' : u₁ ∈ D0 := ((Set.mem_insert_iff.mp h1).resolve_left hu1_u |>
          Set.mem_insert_iff.mp).resolve_left hu1_v
        have h2' : u₂ ∈ D0 := ((Set.mem_insert_iff.mp h2).resolve_left hu2_u |>
          Set.mem_insert_iff.mp).resolve_left hu2_v
        exact hinvS.2.2.2.2.1 tb (hmono0.2.2 htb) m' hm' u₁ u₂ hu₁ hu₂ h1' h2'
      · intro y pad hpad hmem
        have hlen := length_padWord y pad hpad
        have hev := even_tower m
        have hnu : false :: frame y ++ pad ≠ u := fun h => by
          have := (hUmem u huU).1; rw [← h, hlen] at this; omega
        have hnv : false :: frame y ++ pad ≠ v := fun h => by
          have := (hVmem v hvV).1; rw [← h, hlen] at this; omega
        have hmem' : false :: frame y ++ pad ∈ D0 :=
          ((Set.mem_insert_iff.mp hmem).resolve_left hnu |> Set.mem_insert_iff.mp).resolve_left hnv
        have hy_lt : y.length < tower m := by have := hinvS.2.1 _ hmem'; omega
        have hK_eq : y ∈ K Duv ↔ y ∈ K D0 := by
          apply K_local; intro q hq
          have hqu : q ≠ u := fun h => by have := (hUmem u huU).1; rw [h] at hq; omega
          have hqv : q ≠ v := fun h => by have := (hVmem v hvV).1; rw [h] at hq; omega
          simp [Duv, hqu, hqv]
        rw [hK_eq]
        exact hinvS.2.2.2.2.2 y pad hpad hmem'
    -- Both `M_i` and `M_j` accept `y := F_r^{Duv}(x)` under `Duv`, contradicting `hV1_false`!
    have hq_u : ∀ q ∈ (enumOracleCandidate r).queries (insert u D0) x,
        q ∈ insert u D0 ↔ q ∈ Duv := by
      intro q hq
      have hqv : q ≠ v := fun h => hvNot (List.mem_toFinset.mpr (List.mem_append_left _ (h ▸ hq)))
      simp [Duv, hqv]
    have hq_v : ∀ q ∈ (enumOracleCandidate r).queries (insert v D0) x,
        q ∈ insert v D0 ↔ q ∈ Duv := by
      intro q hq
      have hqu : q ≠ u := fun h => huNot (List.mem_toFinset.mpr (List.mem_append_left _ (h ▸ hq)))
      simp [Duv, hqu]
    have heval_u : (enumOracleCandidate r).eval (insert u D0) x =
        (enumOracleCandidate r).eval Duv x :=
      (enumOracleCandidate r).eval_congr_queries x hq_u
    have heval_v : (enumOracleCandidate r).eval (insert v D0) x =
        (enumOracleCandidate r).eval Duv x :=
      (enumOracleCandidate r).eval_congr_queries x hq_v
    have hw1 : (enumNPCandidate i).accepts (insert u D0)
        ((enumOracleCandidate r).eval (insert u D0) x) (w1 u) := by
      simp only [w1, huU, ↓reduceDIte]
      exact Classical.choose_spec (hAllA u (hUmem u huU).1 (hUmem u huU).2)
    have hw2 : (enumNPCandidate j).accepts (insert v D0)
        ((enumOracleCandidate r).eval (insert v D0) x) (w2 v) := by
      simp only [w2, hvV, ↓reduceDIte]
      exact Classical.choose_spec (hAllB v (hVmem v hvV).1 (hVmem v hvV).2)
    have hacc_i : (enumOracleCandidate r).eval Duv x ∈ (enumNPCandidate i).lang Duv := by
      refine ⟨w1 u, ?_⟩
      rw [← heval_u]
      exact ((enumNPCandidate i).accepts_congr_queries fun q hq => by
        have hqv : q ≠ v := fun h =>
          hvNot (List.mem_toFinset.mpr (List.mem_append_right _ (h ▸ hq)))
        simp [Duv, hqv]).mp hw1
    have hacc_j : (enumOracleCandidate r).eval Duv x ∈ (enumNPCandidate j).lang Duv := by
      refine ⟨w2 v, ?_⟩
      rw [← heval_v]
      exact ((enumNPCandidate j).accepts_congr_queries fun q hq => by
        have hqu : q ≠ u := fun h =>
          huNot (List.mem_toFinset.mpr (List.mem_append_right _ (h ▸ hq)))
        simp [Duv, hqu]).mp hw2
    exact hV1_false ⟨Duv, hDuv_valid, (enumOracleCandidate r).eval Duv x, hacc_i, hacc_j⟩
  -- Now stage `s` enters branch `hA` or branch `hB`, defeating `f` on `x`!
  have hsucc : stage22Seq (s + 1) = stage22Step s (stage22Seq s) := rfl
  unfold stage22Step at hsucc
  simp only [hs_mod0, ↓reduceIte] at hsucc
  simp only [hs_mod1, ↓reduceIte, hs_div, k, ij, Nat.unpair_pair] at hsucc
  split_ifs at hsucc with hA_ex hB_ex
  · set u := Classical.choose hA_ex
    have huSpec : u.length = tower m ∧ u.head? = some false ∧
        (enumOracleCandidate r).eval (insert u D0) x ∉
          (enumNPCandidate i).lang (insert u D0) := Classical.choose_spec hA_ex
    have hB_eq : (stage22Seq (s + 1)).bound = max (tower m + 1) (max cF ci + 1) := by rw [hsucc]
    have hF_eq : (stage22Seq (s + 1)).frozen = insert u D0 := by rw [hsucc]
    have huO : u ∈ oracle22 := by
      rw [mem_oracle22_iff (s := s + 1)
        (by rw [hB_eq, huSpec.1]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))]
      rw [hF_eq]; exact Set.mem_insert _ _
    have hxA : x ∈ A_track ij b0 oracle22 :=
      ⟨hx_track, u, by simpa [x] using huSpec.1, huSpec.2.1, huO⟩
    have hfxA : f x ∈ A := hfYes hxA
    have hfx_eq : f x = (enumOracleCandidate r).eval (insert u D0) x := by
      have h1 : f x = (enumOracleCandidate r).eval oracle22 x := by
        simpa [hr, encBits_apply] using (hFr x).symm
      rw [h1]
      apply (enumOracleCandidate r).eval_congr_queries x
      intro q hq
      have hql : q.length < (stage22Seq (s + 1)).bound := by
        rw [hB_eq]
        have := (enumOracleCandidate r).length_lt_of_mem_queries hq
        have hcF : (enumOracleCandidate r).clock x.length = cF := by simp [cF, x]
        omega
      rw [mem_oracle22_iff hql, hF_eq]
    rw [hfx_eq, ← hMi, ← hi] at hfxA
    obtain ⟨w, hacc⟩ := hfxA
    apply huSpec.2.2
    refine ⟨w, ((enumNPCandidate i).accepts_congr_queries fun q hq => ?_).mp hacc⟩
    have hlenY : ((enumOracleCandidate r).eval (insert u D0) x).length ≤ cF := by
      simpa [cF, x] using (enumOracleCandidate r).length_eval_le_clock (insert u D0) x
    have hql : q.length < (stage22Seq (s + 1)).bound := by
      rw [hB_eq]
      have := (enumNPCandidate i).length_lt_of_mem_queries hacc.1 hq
      have hsb := (enumNPCandidate i).stepBound_mono hlenY
      omega
    rw [mem_oracle22_iff hql, hF_eq]
  · set v := Classical.choose hB_ex
    have hvSpec : v.length = tower m ∧ v.head? = some true ∧
        (enumOracleCandidate r).eval (insert v D0) x ∉
          (enumNPCandidate j).lang (insert v D0) := Classical.choose_spec hB_ex
    have hB_eq : (stage22Seq (s + 1)).bound = max (tower m + 1) (max cF cj + 1) := by rw [hsucc]
    have hF_eq : (stage22Seq (s + 1)).frozen = insert v D0 := by rw [hsucc]
    have hvO : v ∈ oracle22 := by
      rw [mem_oracle22_iff (s := s + 1)
        (by rw [hB_eq, hvSpec.1]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))]
      rw [hF_eq]; exact Set.mem_insert _ _
    have hxB : x ∈ B_track ij b0 oracle22 :=
      ⟨hx_track, v, by simpa [x] using hvSpec.1, hvSpec.2.1, hvO⟩
    have hfxB : f x ∈ B := hfNo hxB
    have hfx_eq : f x = (enumOracleCandidate r).eval (insert v D0) x := by
      have h1 : f x = (enumOracleCandidate r).eval oracle22 x := by
        simpa [hr, encBits_apply] using (hFr x).symm
      rw [h1]
      apply (enumOracleCandidate r).eval_congr_queries x
      intro q hq
      have hql : q.length < (stage22Seq (s + 1)).bound := by
        rw [hB_eq]
        have := (enumOracleCandidate r).length_lt_of_mem_queries hq
        have hcF : (enumOracleCandidate r).clock x.length = cF := by simp [cF, x]
        omega
      rw [mem_oracle22_iff hql, hF_eq]
    rw [hfx_eq, ← hMj, ← hj] at hfxB
    obtain ⟨w, hacc⟩ := hfxB
    apply hvSpec.2.2
    refine ⟨w, ((enumNPCandidate j).accepts_congr_queries fun q hq => ?_).mp hacc⟩
    have hlenY : ((enumOracleCandidate r).eval (insert v D0) x).length ≤ cF := by
      simpa [cF, x] using (enumOracleCandidate r).length_eval_le_clock (insert v D0) x
    have hql : q.length < (stage22Seq (s + 1)).bound := by
      rw [hB_eq]
      have := (enumNPCandidate j).length_lt_of_mem_queries hacc.1 hq
      have hsb := (enumNPCandidate j).stepBound_mono hlenY
      omega
    rw [mem_oracle22_iff hql, hF_eq]
  · exfalso; rcases hFailOr with h | h <;> contradiction

/-! ### Part 2: `L0_22 oracle22 ≰_m^{p,oracle22} (K oracle22 ∪ B_22 oracle22)` and `¬H_union` -/

private theorem L0_not_reducible_K_union_B22 :
    ¬PolyTimeReducibleWithOracle oracle22 encBits encBits
      (L0_22 oracle22) (K oracle22 ∪ B_22 oracle22) := by
  classical
  rintro ⟨f, hf, hred⟩
  obtain ⟨Fr, hFr⟩ := exists_oracleCandidate_of_computableInPolyTimeWithOracle hf
  obtain ⟨r, hr⟩ := enumOracleCandidate_surjective Fr
  let s := 3 * r + 2
  have hs0 : ¬s % 3 = 0 := by omega
  have hs1 : ¬s % 3 = 1 := by omega
  have hsdiv : s / 3 = r := by omega
  set st := stage22Seq s
  set hm := Classical.choose_spec (exists_m_for_L0 st.bound (enumOracleCandidate r))
  set m := Classical.choose (exists_m_for_L0 st.bound (enumOracleCandidate r))
  set n := 4 * m + 3
  set x := List.replicate n false
  set y := (enumOracleCandidate r).eval st.frozen x
  have hQ_lt : ((enumOracleCandidate r).queries st.frozen x).toFinset.card < 2 ^ n :=
    lt_of_le_of_lt ((List.toFinset_card_le _).trans
      (by simpa [x] using (enumOracleCandidate r).length_queries_le st.frozen x)) hm.2
  have hsucc : stage22Seq (s + 1) = stage22Step s st := rfl
  unfold stage22Step at hsucc
  simp only [hs0, hs1, ↓reduceIte, hsdiv] at hsucc
  have hfx_of_agree : (∀ q ∈ (enumOracleCandidate r).queries st.frozen x,
      q ∈ st.frozen ↔ q ∈ oracle22) → f x = y := by
    intro hag
    have h1 : f x = (enumOracleCandidate r).eval oracle22 x := by
      simpa [hr, encBits_apply] using (hFr x).symm
    rw [h1]
    exact ((enumOracleCandidate r).eval_congr_queries x hag).symm
  split_ifs at hsucc with hKB hyle hQ2
  · -- Case 1: `x ∉ L0_22 O`, `f x = y ∈ K O ∪ B_22 O`.
    have hB_eq : (stage22Seq (s + 1)).bound =
        max (n + 1) (max ((enumOracleCandidate r).clock n) (4 * y.length + 6) + 1) := by rw [hsucc]
    have hF_eq : (stage22Seq (s + 1)).frozen = st.frozen := by rw [hsucc]
    have hfx : f x = y := hfx_of_agree fun q hq => by
      have hql : q.length < (stage22Seq (s + 1)).bound := by
        rw [hB_eq]
        have := (enumOracleCandidate r).length_lt_of_mem_queries hq
        simp only [List.length_replicate, x] at this
        omega
      rw [mem_oracle22_iff hql, hF_eq]
    have hx_not : x ∉ L0_22 oracle22 := by
      rintro ⟨_, _, w, hwO, hwlen⟩
      have hwl : w.length < (stage22Seq (s + 1)).bound := by
        rw [hB_eq, hwlen]; simp only [List.length_replicate, x]
        exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
      have hwF : w ∈ st.frozen := by rw [← hF_eq]; exact (mem_oracle22_iff hwl).mp hwO
      have hwlt : w.length < st.bound := (stage22Seq_inv s).1.2.1 w hwF
      have : w.length = n := by simpa [x] using hwlen
      omega
    have hy_in : y ∈ K oracle22 ∪ B_22 oracle22 := by
      rcases hKB with hyK | ⟨pad, hpad, hmem⟩
      · left
        have hy_lt : y.length < (stage22Seq (s + 1)).bound := by rw [hB_eq]; omega
        exact (K_local fun q hq => by
          rw [mem_oracle22_iff (lt_trans hq hy_lt), hF_eq]).mpr hyK
      · right
        refine ⟨pad, hpad, ?_⟩
        have hlen := length_padWord y pad hpad
        have hlt : (false :: frame y ++ pad).length < (stage22Seq (s + 1)).bound := by
          rw [hB_eq, hlen]; omega
        rw [mem_oracle22_iff hlt, hF_eq]; exact hmem
    exact hx_not ((hred x).mpr (hfx ▸ hy_in))
  · -- Case 2: `x ∈ L0_22 O`, `f x = y ∉ K O ∪ B_22 O`.
    change y.length ≤ n at hyle
    set w := Classical.choose (exists_word_of_length_notMem hQ_lt)
    have hwSpec : w.length = n ∧
        w ∉ ((enumOracleCandidate r).queries st.frozen x).toFinset :=
      Classical.choose_spec (exists_word_of_length_notMem hQ_lt)
    have hB_eq : (stage22Seq (s + 1)).bound =
        max (n + 1) (max ((enumOracleCandidate r).clock n) (4 * y.length + 6) + 1) := by
      rw [hsucc]
    have hF_eq : (stage22Seq (s + 1)).frozen = insert w st.frozen := by rw [hsucc]
    have hfx : f x = y := hfx_of_agree fun q hq => by
      have hql : q.length < (stage22Seq (s + 1)).bound := by
        rw [hB_eq]
        have := (enumOracleCandidate r).length_lt_of_mem_queries hq
        simp only [List.length_replicate, x] at this
        omega
      have hqw : q ≠ w := fun h => hwSpec.2 (List.mem_toFinset.mpr (h ▸ hq))
      rw [mem_oracle22_iff hql, hF_eq]; simp [hqw]
    have hx_in : x ∈ L0_22 oracle22 := by
      refine ⟨fun _ hb => List.eq_of_mem_replicate hb, by simp [x, n], w, ?_,
        by simp [x, hwSpec.1]⟩
      rw [mem_oracle22_iff (s := s + 1)
        (by rw [hB_eq, hwSpec.1]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))]
      rw [hF_eq]; exact Set.mem_insert _ _
    have hy_in := (hred x).mp hx_in
    rw [hfx] at hy_in
    rcases hy_in with hyK | ⟨pad, hpad, hmem⟩
    · apply hKB; left
      apply (K_local fun q hq => ?_).mp hyK
      have hql : q.length < (stage22Seq (s + 1)).bound := by rw [hB_eq]; omega
      have hqw : q ≠ w := fun h => by rw [h, hwSpec.1] at hq; omega
      rw [mem_oracle22_iff hql, hF_eq]; simp [hqw]
    · apply hKB; right
      have hlen := length_padWord y pad hpad
      have hlt : (false :: frame y ++ pad).length < (stage22Seq (s + 1)).bound := by
        rw [hB_eq, hlen]; omega
      have hmem' := (mem_oracle22_iff hlt).mp hmem
      rw [hF_eq] at hmem'
      have hne : false :: frame y ++ pad ≠ w := fun h => by rw [h, hwSpec.1] at hlen; omega
      exact ⟨pad, hpad, (Set.mem_insert_iff.mp hmem').resolve_left hne⟩
  · -- Case 3: `n < y.length`, `x ∉ L0_22 O`, `f x = y ∈ B_22 O`.
    change ¬y.length ≤ n at hyle
    set pad := Classical.choose (exists_pad_notMem y _ hQ2)
    have hpadSpec : pad.length = 2 * y.length + 3 ∧
        false :: frame y ++ pad ∉ ((enumOracleCandidate r).queries st.frozen x).toFinset :=
      Classical.choose_spec (exists_pad_notMem y _ hQ2)
    set u := false :: frame y ++ pad
    have hulen := length_padWord y pad hpadSpec.1
    have hB_eq : (stage22Seq (s + 1)).bound =
        max (4 * y.length + 6) ((enumOracleCandidate r).clock n + 1) := by rw [hsucc]
    have hF_eq : (stage22Seq (s + 1)).frozen = insert u st.frozen := by rw [hsucc]
    have hfx : f x = y := hfx_of_agree fun q hq => by
      have hql : q.length < (stage22Seq (s + 1)).bound := by
        rw [hB_eq]
        have := (enumOracleCandidate r).length_lt_of_mem_queries hq
        simp only [List.length_replicate, x] at this
        omega
      have hqu : q ≠ u := fun h => hpadSpec.2 (List.mem_toFinset.mpr (h ▸ hq))
      rw [mem_oracle22_iff hql, hF_eq]; simp [hqu]
    have hx_not : x ∉ L0_22 oracle22 := by
      rintro ⟨_, _, w, hwO, hwlen⟩
      have hwn : w.length = n := by simpa [x] using hwlen
      have hwl : w.length < (stage22Seq (s + 1)).bound := by rw [hB_eq, hwn]; omega
      have hwF := (mem_oracle22_iff hwl).mp hwO
      rw [hF_eq] at hwF
      have hwu : w ≠ u := fun h => by rw [h, hulen] at hwn; omega
      have hw0 := (Set.mem_insert_iff.mp hwF).resolve_left hwu
      have hwlt : w.length < st.bound := (stage22Seq_inv s).1.2.1 w hw0
      omega
    have hy_in : y ∈ B_22 oracle22 := by
      refine ⟨pad, hpadSpec.1, ?_⟩
      rw [mem_oracle22_iff (s := s + 1)
        (by rw [hB_eq, hulen]; exact lt_of_lt_of_le (by omega) (le_max_left _ _))]
      rw [hF_eq]; exact Set.mem_insert _ _
    exact hx_not ((hred x).mpr (hfx ▸ Or.inr hy_in))
  · change ¬y.length ≤ n at hyle
    exfalso; apply hQ2
    exact lt_of_lt_of_le hQ_lt (Nat.pow_le_pow_right (by norm_num)
      (by change n ≤ 2 * y.length + 3; omega))

/-! ### Theorem 22 -/

/-- **Theorem 22**: There exists an oracle `O` relative to which:
1. `DisjNP^O` has no `≤_m^{pp,O}`-complete pair (and hence `¬HasOptimalPPSWithOracle O`), and
2. there exist disjoint `NP^O`-complete sets `A` and `B` whose union `A ∪ B` is not
   `NP^O`-complete. -/
theorem theorem_22 :
    ∃ O : Set (List Bool),
      ¬HasCompleteDisjNPWithOracle O ∧
      ¬HasOptimalPPSWithOracle O ∧
      ∃ A B : Set (List Bool),
        NPCompleteWithOracle O encBits A ∧
        NPCompleteWithOracle O encBits B ∧
        Disjoint A B ∧
        ¬NPCompleteWithOracle O encBits (A ∪ B) := by
  have hnoDisj := no_complete_disjNP_oracle22
  have hnoOpt : ¬HasOptimalPPSWithOracle oracle22 := fun h =>
    hnoDisj (hasCompleteDisjNPWithOracle_of_hasOptimalPPSWithOracle h)
  have hdisj_KB : Disjoint (K oracle22) (B_22 oracle22) := by
    rw [Set.disjoint_left]
    rintro y hyK ⟨pad, hpad, hmem⟩
    exact (oracle22_validExt 0).2.2.2 y pad hpad hmem hyK
  have hnil_B22 : ([] : List Bool) ∉ B_22 oracle22 := by
    rintro ⟨pad, hpad, hmem⟩
    have hlen : (false :: frame [] ++ pad).length = 5 := by
      have := length_padWord [] pad hpad; simpa using this
    have hlt : (false :: frame [] ++ pad).length < (stage22Seq 0).bound := by
      rw [hlen]; simp [stage22Seq, initState22]
    have h0 := (mem_oracle22_iff hlt).mp hmem
    simp [stage22Seq, initState22] at h0
  let A : Set (List Bool) :=
    {z | ∃ x ∈ K oracle22, z = false :: x} ∪ {z | ∃ y ∈ B_22 oracle22, z = true :: y}
  let B : Set (List Bool) :=
    {z | ∃ x ∈ K oracle22, z = true :: x} ∪ {z | ∃ y ∈ B_22 oracle22, z = false :: y}
  have hA_NP : A ∈ NPWithOracle oracle22 encBits :=
    NPWithOracle_union
      (cons_image_mem_NPWithOracle false (K_mem_NPWithOracle oracle22) (nil_notMem_K oracle22))
      (cons_image_mem_NPWithOracle true (B_22_mem_NPWithOracle oracle22) hnil_B22)
  have hB_NP : B ∈ NPWithOracle oracle22 encBits :=
    NPWithOracle_union
      (cons_image_mem_NPWithOracle true (K_mem_NPWithOracle oracle22) (nil_notMem_K oracle22))
      (cons_image_mem_NPWithOracle false (B_22_mem_NPWithOracle oracle22) hnil_B22)
  have hA_comp : NPCompleteWithOracle oracle22 encBits A := by
    refine ⟨hA_NP, fun β encB L hL => ((K_npCompleteWithOracle oracle22).2 encB L hL).trans ?_⟩
    have hf : ComputableInPolyTime (fun x : List Bool => false :: x) encBits encBits :=
      (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [false])
        ComputableInPolyTime.id').of_enc_eq fun _ => rfl
    refine ⟨fun x => false :: x, hf.computableInPolyTimeWithOracle oracle22, fun x => ?_⟩
    simp [A]
  have hB_comp : NPCompleteWithOracle oracle22 encBits B := by
    refine ⟨hB_NP, fun β encB L hL => ((K_npCompleteWithOracle oracle22).2 encB L hL).trans ?_⟩
    have hf : ComputableInPolyTime (fun x : List Bool => true :: x) encBits encBits :=
      (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true])
        ComputableInPolyTime.id').of_enc_eq fun _ => rfl
    refine ⟨fun x => true :: x, hf.computableInPolyTimeWithOracle oracle22, fun x => ?_⟩
    simp [B]
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro z (⟨x, hxK, rfl⟩ | ⟨y, hyB, rfl⟩) (⟨x', hx'K, h⟩ | ⟨y', hy'B, h⟩)
    · simp at h
    · cases h; exact Set.disjoint_left.mp hdisj_KB hxK hy'B
    · cases h; exact Set.disjoint_left.mp hdisj_KB hx'K hyB
    · simp at h
  have hAB_notComp : ¬NPCompleteWithOracle oracle22 encBits (A ∪ B) := by
    intro hcomp
    have hred_tail : PolyTimeReducibleWithOracle oracle22 encBits encBits
        (A ∪ B) (K oracle22 ∪ B_22 oracle22) := by
      have ht : ComputableInPolyTime (List.tail : List Bool → List Bool) encBits encBits := by
        fun_prop
      refine ⟨List.tail, ht.computableInPolyTimeWithOracle oracle22, fun z => ?_⟩
      cases z with
      | nil => simp [A, B, nil_notMem_K, hnil_B22]
      | cons c cs => cases c <;> simp [A, B, or_comm]
    exact L0_not_reducible_K_union_B22
      ((hcomp.2 encBits (L0_22 oracle22) (L0_22_mem_NPWithOracle oracle22)).trans hred_tail)
  exact ⟨oracle22, hnoDisj, hnoOpt, A, B, hA_comp, hB_comp, hAB_disj, hAB_notComp⟩

end Papers.lipics_stacs_2020_9
