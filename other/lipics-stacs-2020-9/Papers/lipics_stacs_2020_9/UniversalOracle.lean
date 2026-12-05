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

public import Papers.lipics_stacs_2020_9.OracleInfra
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Ladner.Basic
import CslibFrontier.Computability.Complexity.Classes.Oracle.CanonicalReplay
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Oracle
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse

/-!
# Universal `NP^O`-Complete Languages `K^O` and `K_∨^O` and Claim 13

Formalizes the universal `NP^O`-complete languages `K O` and `K_or O` (`K_∨^O`) used in Section 4
of Titus Dose and Christian Glaßer, *NP-Completeness, Proof Systems, and Disjoint NP-Pairs*
(LIPIcs STACS 2020, Article 9):

* `kEnc`, `kVerifier`, `K`, `K_or`: transcript-verified universal `NP^O`-complete languages built
  directly over `Turing.MultiTapeTM.Universal.universal` and canonical oracle replay.
* **Claim 13** (`K_local`, `K_or_local`): membership of `z` in `K O` or `K_or O` depends only on
  oracle words strictly shorter than `z`.
* `K_mem_NPWithOracle`, `K_npCompleteWithOracle`, `K_or_mem_NPWithOracle`,
  `K_or_npCompleteWithOracle`, `cons_mem_K_or_iff`, `append_mem_K_or_iff`.
* `zeroLengthLang` (`E^O`) and `exists_vWord` (the oracle-independent polynomial-time reduction
  `v_n ∈ K^O ↔ ∃ w ∈ O, |w| = n` used in Theorem 12).
-/

public section

namespace Papers.lipics_stacs_2020_9

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal
  Turing.MultiTapePTM Probability

/-! ### Universal `NP^O`-complete languages `K O` and `K_or O` and Claim 13 -/

/-- Canonical encoding of a `K`-instance `(d, x, s)` with step budget `s` written in unary. -/
@[expose] def kEnc (d : Desc) (x : List Bool) (s : ℕ) : List Bool :=
  encPair eDesc (encPair encBits encUnary) (d, (x, s))

theorem unframe_kEnc (d : Desc) (x : List Bool) (s : ℕ) :
    unframe (kEnc d x s) = eDesc d := by
  simp [kEnc, encPair_apply]

theorem unframe_dropFrame_kEnc (d : Desc) (x : List Bool) (s : ℕ) :
    unframe (dropFrame (kEnc d x s)) = x := by
  simp [kEnc, encPair_apply, encBits_apply]

theorem dropFrame_dropFrame_kEnc (d : Desc) (x : List Bool) (s : ℕ) :
    dropFrame (dropFrame (kEnc d x s)) = List.replicate s true := by
  simp [kEnc, encPair_apply, encUnary_apply]

theorem length_kEnc (d : Desc) (x : List Bool) (s : ℕ) :
    (kEnc d x s).length = 2 * (eDesc d).length + 1 + (2 * x.length + 1 + s) := by
  simp [kEnc, encBits_apply, encUnary_apply]

/-- The parsed step budget `s` of a `K`-instance word `z`. -/
@[expose] def kBudget (z : List Bool) : ℕ :=
  (dropFrame (dropFrame z)).length

theorem kBudget_kEnc (d : Desc) (x : List Bool) (s : ℕ) :
    kBudget (kEnc d x s) = s := by
  simp [kBudget, dropFrame_dropFrame_kEnc]

/-- Deterministic check of the non-oracle portion of a `K`-witness. -/
@[expose] def kDetCheck (z cert : List Bool) : Bool :=
  let s := kBudget z
  let actualCert := unframe cert
  let trRaw := decodeFrames (dropFrame actualCert)
  let d := decodeDesc (unframe z)
  let x := unframe (dropFrame z)
  let simInput := encPair encBits encBits (x, actualCert)
  let res := universal (d, simInput.map eBit, s)
  decide (s < z.length) &&
    trRaw.all (fun entry => entry.isEmpty || decide (entry.tail.length < s)) &&
    res.2 && decide (res.1 = [eBit true])

/-- Characterizing equation for `kDetCheck`. -/
theorem kDetCheck_eq (z cert : List Bool) :
    kDetCheck z cert =
      (let s := kBudget z
       let actualCert := unframe cert
       let trRaw := decodeFrames (dropFrame actualCert)
       let d := decodeDesc (unframe z)
       let x := unframe (dropFrame z)
       let simInput := encPair encBits encBits (x, actualCert)
       let res := universal (d, simInput.map eBit, s)
       decide (s < z.length) &&
         trRaw.all (fun entry => entry.isEmpty || decide (entry.tail.length < s)) &&
         res.2 && decide (res.1 = [eBit true])) := rfl

/-- Oracle check of a `K`-witness: every nonempty transcript entry `b :: q` in
`decodeFrames (dropFrame (unframe cert))` agrees with oracle `O` (`decide (q ∈ O) = b`). -/
@[expose] noncomputable def kVerifier (O : Set (List Bool)) (p : List Bool × List Bool) : Bool :=
  let _ := Classical.decPred (· ∈ O)
  let trRaw := decodeFrames (dropFrame (unframe p.2))
  kDetCheck p.1 p.2 &&
    trRaw.all (fun entry => entry.isEmpty || (decide (entry.tail ∈ O) == entry.headD false))

/-- Characterizing equation for `kVerifier`. -/
theorem kVerifier_eq (O : Set (List Bool)) (p : List Bool × List Bool) :
    let _ := Classical.decPred (· ∈ O)
    kVerifier O p =
      (kDetCheck p.1 p.2 &&
        (decodeFrames (dropFrame (unframe p.2))).all
          (fun entry => entry.isEmpty || (decide (entry.tail ∈ O) == entry.headD false))) := rfl

/-- Universal `NP^O`-complete language `K^O`. -/
@[expose] def K (O : Set (List Bool)) : Set (List Bool) :=
  {z | ∃ cert : List Bool, cert.length = 2 * z.length + 1 ∧ kVerifier O (z, cert) = true}

/-- Universal disjunction-closed `NP^O`-complete language `K_∨^O`. -/
@[expose] def K_or (O : Set (List Bool)) : Set (List Bool) :=
  {z | encList encBits (decodeFrames z) = z ∧ ∃ x ∈ decodeFrames z, x ∈ K O}

/-- **Claim 13 (locality of `K`)**: membership of `z` in `K O` depends only on oracle words
strictly shorter than `z`. -/
theorem K_local {O O' : Set (List Bool)} {z : List Bool}
    (hagree : ∀ q : List Bool, q.length < z.length → (q ∈ O ↔ q ∈ O')) :
    z ∈ K O ↔ z ∈ K O' := by
  classical
  have hver : ∀ cert, kVerifier O (z, cert) = kVerifier O' (z, cert) := by
    intro cert
    unfold kVerifier
    by_cases hdet : kDetCheck z cert = true
    · simp only [hdet, Bool.true_and]
      have hdet' := hdet
      unfold kDetCheck at hdet'
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hdet'
      obtain ⟨⟨⟨hs, hlen⟩, _⟩, _⟩ := hdet'
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
      constructor <;> intro hall entry hentry <;>
        rcases hlen entry hentry with hemp | hqlt
      · exact Or.inl hemp
      · rcases hall entry hentry with hemp' | heq
        · exact Or.inl hemp'
        · right
          rw [← decide_eq_decide.mpr (hagree entry.tail (hqlt.trans hs))]
          exact heq
      · exact Or.inl hemp
      · rcases hall entry hentry with hemp' | heq
        · exact Or.inl hemp'
        · right
          rw [decide_eq_decide.mpr (hagree entry.tail (hqlt.trans hs))]
          exact heq
    · have hf : kDetCheck z cert = false := Bool.eq_false_iff.mpr hdet
      simp [hf]
  simp only [K, Set.mem_ofPred_eq, hver]

/-- **Claim 13 (locality of `K_∨`)**: membership of `z` in `K_or O` depends only on oracle words
strictly shorter than `z`. -/
theorem K_or_local {O O' : Set (List Bool)} {z : List Bool}
    (hagree : ∀ q : List Bool, q.length < z.length → (q ∈ O ↔ q ∈ O')) :
    z ∈ K_or O ↔ z ∈ K_or O' := by
  simp only [K_or, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨hcan, x, hx, hxK⟩ <;> refine ⟨hcan, x, hx, ?_⟩
  · have hxlen : x.length < z.length := by
      have h1 := length_lt_length_encList_of_mem hx
      rwa [hcan] at h1
    exact (K_local fun q hq => hagree q (hq.trans hxlen)).mp hxK
  · have hxlen : x.length < z.length := by
      have h1 := length_lt_length_encList_of_mem hx
      rwa [hcan] at h1
    exact (K_local fun q hq => hagree q (hq.trans hxlen)).mpr hxK

theorem encList_mem_K_or_iff (O : Set (List Bool)) (xs : List (List Bool)) :
    encList encBits xs ∈ K_or O ↔ ∃ x ∈ xs, x ∈ K O := by
  simp [K_or, decodeFrames_encList]

theorem cons_mem_K_or_iff (O : Set (List Bool)) (v : List Bool) (xs : List (List Bool)) :
    encList encBits (v :: xs) ∈ K_or O ↔ v ∈ K O ∨ encList encBits xs ∈ K_or O := by
  rw [encList_mem_K_or_iff, encList_mem_K_or_iff]
  simp

theorem append_mem_K_or_iff (O : Set (List Bool)) (xs ys : List (List Bool)) :
    encList encBits (xs ++ ys) ∈ K_or O ↔
      encList encBits xs ∈ K_or O ∨ encList encBits ys ∈ K_or O := by
  rw [encList_mem_K_or_iff, encList_mem_K_or_iff, encList_mem_K_or_iff]
  simp [or_and_right, exists_or]

private theorem computableInPolyTime_kDetCheck :
    ComputableInPolyTime (fun p : List Bool × List Bool => kDetCheck p.1 p.2)
      (encPair encBits encBits) encBool := by
  have hs : ComputableInPolyTime (fun p : List Bool × List Bool => kBudget p.1)
      (encPair encBits encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp
      (ComputableInPolyTime.dropFrame.comp
        (ComputableInPolyTime.dropFrame.comp (.fst encBits encBits)))
  have hact : ComputableInPolyTime (fun p : List Bool × List Bool => unframe p.2)
      (encPair encBits encBits) encBits :=
    ComputableInPolyTime.unframe.comp (.snd encBits encBits)
  have htr : ComputableInPolyTime
      (fun p : List Bool × List Bool => decodeFrames (dropFrame (unframe p.2)))
      (encPair encBits encBits) (encList encBits) :=
    computableInPolyTime_decodeFrames.comp (ComputableInPolyTime.dropFrame.comp hact)
  have hd : ComputableInPolyTime
      (fun p : List Bool × List Bool => decodeDesc (unframe p.1))
      (encPair encBits encBits) eDesc :=
    computableInPolyTime_decodeDesc.comp (ComputableInPolyTime.unframe.comp (.fst encBits encBits))
  have hx : ComputableInPolyTime
      (fun p : List Bool × List Bool => unframe (dropFrame p.1))
      (encPair encBits encBits) encBits :=
    ComputableInPolyTime.unframe.comp
      (ComputableInPolyTime.dropFrame.comp (.fst encBits encBits))
  have hsimIn : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (encPair encBits encBits (unframe (dropFrame p.1), unframe p.2)).map eBit)
      (encPair encBits encBits) (encList encUnary) :=
    computableInPolyTime_map_eBit.comp
      (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp hx) hact)
  have hres : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        universal (decodeDesc (unframe p.1),
          (encPair encBits encBits (unframe (dropFrame p.1), unframe p.2)).map eBit,
          kBudget p.1))
      (encPair encBits encBits) eOut :=
    computableInPolyTime_universal.comp (hd.prod (hsimIn.prod hs))
  have hc1 : ComputableInPolyTime
      (fun p : List Bool × List Bool => decide (kBudget p.1 < p.1.length))
      (encPair encBits encBits) encBool :=
    ComputableInPolyTime.unary_lt.comp
      (hs.prod (ComputableInPolyTime.length_bits.comp (.fst encBits encBits)))
  have hc2 : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (decodeFrames (dropFrame (unframe p.2))).all
          (fun entry => entry.isEmpty || decide (entry.tail.length < kBudget p.1)))
      (encPair encBits encBits) encBool := by
    let testFn : (List Bool × List Bool) → List Bool → Bool := fun p entry =>
      entry.isEmpty || decide (entry.tail.length < kBudget p.1)
    have htest : ComputableInPolyTime (fun q => testFn q.1 q.2)
        (encPair (encPair encBits encBits) encBits) encBool := by
      have ha : ComputableInPolyTime
          (fun q : (List Bool × List Bool) × List Bool => q.2.isEmpty)
          (encPair (encPair encBits encBits) encBits) encBool := by fun_prop
      have hb : ComputableInPolyTime
          (fun q : (List Bool × List Bool) × List Bool =>
            decide (q.2.tail.length < kBudget q.1.1))
          (encPair (encPair encBits encBits) encBits) encBool :=
        ComputableInPolyTime.unary_lt.comp
          ((by fun_prop : ComputableInPolyTime
              (fun q : (List Bool × List Bool) × List Bool => q.2.tail.length)
              (encPair (encPair encBits encBits) encBits) encUnary).prod
            (hs.comp (.fst _ _)))
      exact (ComputableInPolyTime.bool_or.comp (ha.prod hb)).of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.allWithInput (test := testFn) htr htest
  have hc3 : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (universal (decodeDesc (unframe p.1),
          (encPair encBits encBits (unframe (dropFrame p.1), unframe p.2)).map eBit,
          kBudget p.1)).2)
      (encPair encBits encBits) encBool :=
    (ComputableInPolyTime.snd (encList encUnary) encBool).comp hres
  have hc4 : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        decide ((universal (decodeDesc (unframe p.1),
          (encPair encBits encBits (unframe (dropFrame p.1), unframe p.2)).map eBit,
          kBudget p.1)).1 = [eBit true]))
      (encPair encBits encBits) encBool :=
    ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.fst (encList encUnary) encBool).comp hres)
      (.const [eBit true])
  exact (ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hc1.prod hc2)).prod hc3)).prod hc4)).of_enc_eq
    fun _ => rfl

theorem computableInPolyTimeWithOracle_kVerifier (O : Set (List Bool)) :
    ComputableInPolyTimeWithOracle O (kVerifier O) (encPair encBits encBits) encBool := by
  classical
  have htr : ComputableInPolyTime
      (fun p : List Bool × List Bool => decodeFrames (dropFrame (unframe p.2)))
      (encPair encBits encBits) (encList encBits) :=
    computableInPolyTime_decodeFrames.comp
      (ComputableInPolyTime.dropFrame.comp
        (ComputableInPolyTime.unframe.comp (.snd encBits encBits)))
  have hqs : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (decodeFrames (dropFrame (unframe p.2))).map List.tail)
      (encPair encBits encBits) (encList encBits) :=
    ComputableInPolyTime.mapWithInput htr (by fun_prop)
  let qProg : List Bool × List Bool → WordQueryComp Unit (List (List Bool)) := fun p =>
    ((decodeFrames (dropFrame (unframe p.2))).map List.tail).mapM fun q =>
      List.take 1 <$> OracleComp.query ((), q)
  have hqPPT : IsOraclePPTOn (encPair encBits encBits) (encList encBits)
      (fun p => OracleComp.interpret ProbOracleComp.query (qProg p)) := by
    have hraw := IsOraclePPTOn.mapM_query_take (Operation := Unit) () hqs
      (ComputableInPolyTime.const (encIn := encPair encBits encBits) 1)
    have heq : (fun p : List Bool × List Bool =>
        OracleComp.interpret ProbOracleComp.query (qProg p)) =
        (fun p => ((decodeFrames (dropFrame (unframe p.2))).map List.tail).mapM fun q =>
          List.take 1 <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), q)) := by
      funext p
      dsimp only [qProg]
      induction ((decodeFrames (dropFrame (unframe p.2))).map List.tail) with
      | nil => rfl
      | cons a l ih =>
        simp only [List.mapM_cons, OracleComp.interpret_bind, OracleComp.interpret_map,
          OracleComp.interpret_query, OracleComp.interpret_pure, ih]
    rw [heq]
    exact hraw
  have hqOracle : ComputableInPolyTimeWithOracle O
      (fun p : List Bool × List Bool =>
        (decodeFrames (dropFrame (unframe p.2))).map fun entry =>
          [decide (entry.tail ∈ O)])
      (encPair encBits encBits) (encList encBits) := by
    refine ⟨qProg, hqPPT, fun p => ?_⟩
    dsimp only [qProg]
    have haux : ∀ l : List (List Bool),
        OracleComp.interpret (m := Id) (languageOracle O)
          ((l.map List.tail).mapM fun q => List.take 1 <$> OracleComp.query ((), q)) =
        l.map fun entry => [decide (entry.tail ∈ O)] := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.map_cons, List.mapM_cons, OracleComp.interpret_bind,
          OracleComp.interpret_map, OracleComp.interpret_query, ih]
        change (List.take 1 (languageOracle O ((), a.tail))) :: _ = _
        rw [languageOracle_apply]
        by_cases h : a.tail ∈ O <;> simp [h]
    exact haux _
  let postFn : (List Bool × List Bool) → List (List Bool) → Bool := fun p reps =>
    kDetCheck p.1 p.2 &&
      ((decodeFrames (dropFrame (unframe p.2))).zip reps).all fun er =>
        er.1.isEmpty || (er.2.headD false == er.1.headD false)
  have hpost : ComputableInPolyTime (fun pair => postFn pair.1 pair.2)
      (encPair (encPair encBits encBits) (encList encBits)) encBool := by
    have hd : ComputableInPolyTime
        (fun pair : (List Bool × List Bool) × List (List Bool) => kDetCheck pair.1.1 pair.1.2)
        (encPair (encPair encBits encBits) (encList encBits)) encBool :=
      computableInPolyTime_kDetCheck.comp (.fst _ _)
    have hzip : ComputableInPolyTime
        (fun pair : (List Bool × List Bool) × List (List Bool) =>
          (decodeFrames (dropFrame (unframe pair.1.2))).zip pair.2)
        (encPair (encPair encBits encBits) (encList encBits))
        (encList (encPair encBits encBits)) :=
      (ComputableInPolyTime.zip encBits encBits).comp ((htr.comp (.fst _ _)).prod (.snd _ _))
    have hall : ComputableInPolyTime
        (fun pair : (List Bool × List Bool) × List (List Bool) =>
          ((decodeFrames (dropFrame (unframe pair.1.2))).zip pair.2).all fun er =>
            er.1.isEmpty || (er.2.headD false == er.1.headD false))
        (encPair (encPair encBits encBits) (encList encBits)) encBool := by
      let testFn : ((List Bool × List Bool) × List (List Bool)) → (List Bool × List Bool) → Bool :=
        fun _ er => er.1.isEmpty || (er.2.headD false == er.1.headD false)
      have htest : ComputableInPolyTime (fun q => testFn q.1 q.2)
          (encPair (encPair (encPair encBits encBits) (encList encBits))
            (encPair encBits encBits)) encBool := by
        dsimp only [testFn]; fun_prop
      exact ComputableInPolyTime.allWithInput (test := testFn) hzip htest
    exact (ComputableInPolyTime.bool_and.comp (hd.prod hall)).of_enc_eq fun _ => rfl
  refine oracle_of_eq (hqOracle.map_with (g := postFn) hpost) fun p => ?_
  dsimp only [postFn]
  unfold kVerifier
  congr 1
  have hzip_all : ∀ (l : List (List Bool)),
      (l.zip (l.map fun entry => [decide (entry.tail ∈ O)])).all
        (fun er => er.1.isEmpty || (er.2.headD false == er.1.headD false)) =
      l.all (fun entry => entry.isEmpty || (decide (entry.tail ∈ O) == entry.headD false)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.zip_cons_cons, List.all_cons, List.headD_cons, ih]
  exact hzip_all _

/-- `K O` belongs to `NP^O`. -/
theorem K_mem_NPWithOracle (O : Set (List Bool)) : K O ∈ NPWithOracle O encBits := by
  refine ⟨2 * Polynomial.X + 1, kVerifier O,
    computableInPolyTimeWithOracle_kVerifier O, fun z => ?_⟩
  simp only [K, Set.mem_ofPred_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_one, encBits_apply]

/-- `K_or O` belongs to `NP^O`. -/
theorem K_or_mem_NPWithOracle (O : Set (List Bool)) : K_or O ∈ NPWithOracle O encBits := by
  let p : Polynomial ℕ := 4 * Polynomial.X + 3
  let V : List Bool × List Bool → Bool := fun zw =>
    let xs := decodeFrames zw.1
    let idx := (unframe (unframe zw.2)).length
    let cert := dropFrame (unframe zw.2)
    let x := xs.getD idx []
    decide (encList encBits xs = zw.1) && decide (idx < xs.length) &&
      decide (cert.length = 2 * x.length + 1) && kVerifier O (x, cert)
  have hxs : ComputableInPolyTime (fun zw : List Bool × List Bool => decodeFrames zw.1)
      (encPair encBits encBits) (encList encBits) :=
    computableInPolyTime_decodeFrames.comp (.fst _ _)
  have hidx : ComputableInPolyTime
      (fun zw : List Bool × List Bool => (unframe (unframe zw.2)).length)
      (encPair encBits encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp
      (ComputableInPolyTime.unframe.comp
        (ComputableInPolyTime.unframe.comp (.snd encBits encBits)))
  have hcert : ComputableInPolyTime
      (fun zw : List Bool × List Bool => dropFrame (unframe zw.2))
      (encPair encBits encBits) encBits :=
    ComputableInPolyTime.dropFrame.comp
      (ComputableInPolyTime.unframe.comp (.snd encBits encBits))
  have hx : ComputableInPolyTime
      (fun zw : List Bool × List Bool =>
        (decodeFrames zw.1).getD (unframe (unframe zw.2)).length [])
      (encPair encBits encBits) encBits :=
    (ComputableInPolyTime.listGetD []).comp (hxs.prod hidx)
  have hcan : ComputableInPolyTime
      (fun zw : List Bool × List Bool => decide (encList encBits (decodeFrames zw.1) = zw.1))
      (encPair encBits encBits) encBool :=
    ComputableInPolyTime.decide_eq'
      (hxs.of_enc_eq fun _ => rfl) (.fst encBits encBits)
  have hlt : ComputableInPolyTime
      (fun zw : List Bool × List Bool =>
        decide ((unframe (unframe zw.2)).length < (decodeFrames zw.1).length))
      (encPair encBits encBits) encBool :=
    ComputableInPolyTime.unary_lt.comp
      (hidx.prod ((ComputableInPolyTime.length_list encBits).comp hxs))
  have hclen : ComputableInPolyTime
      (fun zw : List Bool × List Bool =>
        decide ((dropFrame (unframe zw.2)).length =
          2 * ((decodeFrames zw.1).getD (unframe (unframe zw.2)).length []).length + 1))
      (encPair encBits encBits) encBool := by
    have hl1 : ComputableInPolyTime
        (fun zw : List Bool × List Bool => (dropFrame (unframe zw.2)).length)
        (encPair encBits encBits) encUnary :=
      ComputableInPolyTime.length_bits.comp hcert
    have hl2 : ComputableInPolyTime
        (fun zw : List Bool × List Bool =>
          2 * ((decodeFrames zw.1).getD (unframe (unframe zw.2)).length []).length + 1)
        (encPair encBits encBits) encUnary :=
      ((ComputableInPolyTime.unary_eval (2 * Polynomial.X + 1)).comp
        (ComputableInPolyTime.length_bits.comp hx)).of_enc_eq fun zw => by
          simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
            Polynomial.eval_one]
    exact ComputableInPolyTime.decide_eq' hl1 hl2
  have hdet : ComputableInPolyTime
      (fun zw : List Bool × List Bool =>
        decide (encList encBits (decodeFrames zw.1) = zw.1) &&
          decide ((unframe (unframe zw.2)).length < (decodeFrames zw.1).length) &&
          decide ((dropFrame (unframe zw.2)).length =
            2 * ((decodeFrames zw.1).getD (unframe (unframe zw.2)).length []).length + 1))
      (encPair encBits encBits) encBool :=
    ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hcan.prod hlt)).prod hclen)
  have hk : ComputableInPolyTimeWithOracle O
      (fun zw : List Bool × List Bool =>
        kVerifier O ((decodeFrames zw.1).getD (unframe (unframe zw.2)).length [],
          dropFrame (unframe zw.2)))
      (encPair encBits encBits) encBool :=
    (computableInPolyTimeWithOracle_kVerifier O).preprocess (hx.prod hcert)
  have hV : ComputableInPolyTimeWithOracle O V (encPair encBits encBits) encBool :=
    oracle_bool_and (hdet.computableInPolyTimeWithOracle O) hk
  refine ⟨p, V, hV, fun z => ?_⟩
  simp only [K_or, K, Set.mem_ofPred_eq, p, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X, encBits_apply]
  constructor
  · rintro ⟨hcan, x, hxmem, cert, hclen, hkv⟩
    obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hxmem
    let raw := encPair encUnary encBits (idx, cert)
    have hraw_len : (frame raw).length ≤ 4 * z.length + 3 := by
      have hrl : raw.length = 2 * idx + 1 + cert.length := by
        simp [raw, encUnary_apply, encBits_apply]
      rw [length_frame, hrl, hclen]
      have hsum : idx + (2 * (decodeFrames z)[idx].length + 1) ≤ z.length := by
        have haux : ∀ (l : List (List Bool)) (i : ℕ) (hi : i < l.length),
            i + (2 * l[i].length + 1) ≤ (encList encBits l).length := by
          intro l
          induction l with
          | nil => intro i hi; simp at hi
          | cons a l ih =>
            intro i hi
            cases i with
            | zero =>
              simp only [List.getElem_cons_zero, encList_cons, List.length_append, length_frame,
                encBits_apply]
              omega
            | succ i =>
              have h1 := ih i (by simp at hi; omega)
              simp only [List.getElem_cons_succ, encList_cons, List.length_append, length_frame,
                encBits_apply]
              omega
        have := haux (decodeFrames z) idx hidx_lt
        rwa [hcan] at this
      omega
    refine ⟨frame raw ++ List.replicate (4 * z.length + 3 - (frame raw).length) false, ?_, ?_⟩
    · rw [List.length_append, List.length_replicate]; omega
    · simp only [V, unframe_frame_append, raw, encPair_apply, encUnary_apply, encBits_apply,
        dropFrame_frame_append, List.length_replicate,
        List.getD_eq_getElem _ _ hidx_lt, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hcan, hidx_lt⟩, hclen⟩, hkv⟩
  · rintro ⟨w, _, hacc⟩
    simp only [V, Bool.and_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨⟨⟨hcan, hidx_lt⟩, hclen⟩, hkv⟩ := hacc
    rw [List.getD_eq_getElem _ _ hidx_lt] at hclen hkv
    exact ⟨hcan, (decodeFrames z)[(unframe (unframe w)).length], List.getElem_mem hidx_lt,
      dropFrame (unframe w), hclen, hkv⟩

/-- Standalone deterministic transcript checker used in `exists_uniform_K_reduction`. -/
private def kDetTranscriptCheck {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (p q : Polynomial ℕ) (input : List Bool) : Bool :=
  let x := unframe input
  let actualCert := dropFrame input
  let w := unframe actualCert
  let trRaw := decodeFrames (dropFrame actualCert)
  let xw := encPair encBits encBits (x, w)
  let fuel := q.eval xw.length
  let answers := trRaw.map (fun e => e.headD false)
  decide (w.length = p.eval x.length) &&
    decide (trRaw.length = fuel) &&
    ((List.range fuel).all fun i =>
      let cfg := machine.replayPrefix xw answers i
      let entry := trRaw.getD i []
      if (machine.pendingQuery cfg).isSome then
        (!entry.isEmpty) && decide (entry.tail = machine.pendingRequest cfg)
      else entry.isEmpty) &&
    decide (machine.replayOutput xw answers = [true])

private theorem computableInPolyTime_kDetTranscriptCheck {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (p q : Polynomial ℕ) :
    ComputableInPolyTime (kDetTranscriptCheck machine p q) encBits encBool := by
  have hx : ComputableInPolyTime (fun u : List Bool => unframe u) encBits encBits :=
    ComputableInPolyTime.unframe
  have hact : ComputableInPolyTime (fun u : List Bool => dropFrame u) encBits encBits :=
    ComputableInPolyTime.dropFrame
  have hw : ComputableInPolyTime (fun u : List Bool => unframe (dropFrame u)) encBits encBits :=
    ComputableInPolyTime.unframe.comp hact
  have htr : ComputableInPolyTime
      (fun u : List Bool => decodeFrames (dropFrame (dropFrame u)))
      encBits (encList encBits) :=
    computableInPolyTime_decodeFrames.comp (ComputableInPolyTime.dropFrame.comp hact)
  have hxw : ComputableInPolyTime
      (fun u : List Bool => encPair encBits encBits (unframe u, unframe (dropFrame u)))
      encBits encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp hx) hw
  have hfuel : ComputableInPolyTime
      (fun u : List Bool =>
        q.eval (encPair encBits encBits (unframe u, unframe (dropFrame u))).length)
      encBits encUnary :=
    (ComputableInPolyTime.unary_eval q).comp (ComputableInPolyTime.length_bits.comp hxw)
  have hans : ComputableInPolyTime
      (fun u : List Bool =>
        (decodeFrames (dropFrame (dropFrame u))).map (fun e => e.headD false))
      encBits encBits :=
    ComputableInPolyTime.listToBits.comp (ComputableInPolyTime.mapWithInput htr (by fun_prop))
  have hc1 : ComputableInPolyTime
      (fun u : List Bool => decide ((unframe (dropFrame u)).length = p.eval (unframe u).length))
      encBits encBool :=
    ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.length_bits.comp hw)
      ((ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.length_bits.comp hx))
  have hc2 : ComputableInPolyTime
      (fun u : List Bool =>
        decide ((decodeFrames (dropFrame (dropFrame u))).length =
          q.eval (encPair encBits encBits (unframe u, unframe (dropFrame u))).length))
      encBits encBool :=
    ComputableInPolyTime.decide_eq' ((ComputableInPolyTime.length_list encBits).comp htr) hfuel
  have hrange : ComputableInPolyTime
      (fun u : List Bool =>
        List.range (q.eval (encPair encBits encBits (unframe u, unframe (dropFrame u))).length))
      encBits (encList encUnary) :=
    ComputableInPolyTime.range.comp hfuel
  let stepPred : List Bool → ℕ → Bool := fun u i =>
    let xw := encPair encBits encBits (unframe u, unframe (dropFrame u))
    let trRaw := decodeFrames (dropFrame (dropFrame u))
    let answers := trRaw.map (fun e => e.headD false)
    let cfg := machine.replayPrefix xw answers i
    let entry := trRaw.getD i []
    if (machine.pendingQuery cfg).isSome then
      (!entry.isEmpty) && decide (entry.tail = machine.pendingRequest cfg)
    else entry.isEmpty
  have hstep : ComputableInPolyTime (fun ui : List Bool × ℕ => stepPred ui.1 ui.2)
      (encPair encBits encUnary) encBool := by
    have harg : ComputableInPolyTime
        (fun ui : List Bool × ℕ =>
          ((encPair encBits encBits (unframe ui.1, unframe (dropFrame ui.1)),
            (decodeFrames (dropFrame (dropFrame ui.1))).map (fun e => e.headD false)), ui.2))
        (encPair encBits encUnary) (encPair (encPair encBits encBits) encUnary) :=
      ((hxw.comp (.fst _ _)).prod (hans.comp (.fst _ _))).prod (.snd _ _)
    have hisQ := machine.replayPrefix_isQuery_pt.comp harg
    have hreq := machine.replayPrefix_pendingRequest_pt.comp harg
    have hent : ComputableInPolyTime
        (fun ui : List Bool × ℕ => (decodeFrames (dropFrame (dropFrame ui.1))).getD ui.2 [])
        (encPair encBits encUnary) encBits :=
      (ComputableInPolyTime.listGetD []).comp ((htr.comp (.fst _ _)).prod (.snd _ _))
    have hthen : ComputableInPolyTime
        (fun ui : List Bool × ℕ =>
          !((decodeFrames (dropFrame (dropFrame ui.1))).getD ui.2 []).isEmpty &&
          decide (((decodeFrames (dropFrame (dropFrame ui.1))).getD ui.2 []).tail =
            machine.pendingRequest (machine.replayPrefix
              (encPair encBits encBits (unframe ui.1, unframe (dropFrame ui.1)))
              ((decodeFrames (dropFrame (dropFrame ui.1))).map (fun e => e.headD false)) ui.2)))
        (encPair encBits encUnary) encBool :=
      ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bitsIsEmpty.comp hent)).prod
          (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.bitsTail.comp hent) hreq))
    have helse := ComputableInPolyTime.bitsIsEmpty.comp hent
    exact (ComputableInPolyTime.ite hisQ hthen helse).of_enc_eq fun _ => rfl
  have hc3 : ComputableInPolyTime
      (fun u : List Bool =>
        (List.range
          (q.eval (encPair encBits encBits (unframe u, unframe (dropFrame u))).length)).all
          (stepPred u))
      encBits encBool :=
    ComputableInPolyTime.allWithInput (test := stepPred) hrange hstep
  have hc4 : ComputableInPolyTime
      (fun u : List Bool =>
        decide (machine.replayOutput
          (encPair encBits encBits (unframe u, unframe (dropFrame u)))
          ((decodeFrames (dropFrame (dropFrame u))).map (fun e => e.headD false)) = [true]))
      encBits encBool :=
    ComputableInPolyTime.decide_eq'
      (machine.computableInPolyTime_replayOutput.comp (hxw.prod hans)) (.const [true])
  exact (ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hc1.prod hc2)).prod hc3)).prod hc4)).of_enc_eq
    fun _ => rfl

/-- Uniform completeness lemma: any finite oracle verifier `(k, m, machine, p, q)` reduces to `K O`
via a fixed deterministic machine description `d` and polynomial clock `S` independent of `O`. -/
theorem exists_uniform_K_reduction {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (p q : Polynomial ℕ) :
    ∃ (d : Desc) (S : Polynomial ℕ),
      ∀ (O : Set (List Bool)) (x : List Bool),
        kEnc d x (S.eval x.length) ∈ K O ↔
          ∃ w : List Bool, w.length = p.eval x.length ∧
            runOracleMachine O machine (q.eval (encPair encBits encBits (x, w)).length)
              (encPair encBits encBits (x, w)) = [true] := by
  have hdetCheck := computableInPolyTime_kDetTranscriptCheck machine p q
  obtain ⟨t, s, ht, -, tk, State, hfinite, tm, htm⟩ := hdetCheck
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let d : Desc := desc eS eBit tm
  obtain ⟨ct, dt, htle⟩ := (PolyBounded.of_polynomiallyBounded List.length ht).exists_le
  let xwPoly : Polynomial ℕ := 2 * Polynomial.X + 1 + p
  let fuelPoly : Polynomial ℕ := q.comp xwPoly
  let certPoly : Polynomial ℕ := 2 * p + 1 + fuelPoly * (2 * (fuelPoly + 1) + 1)
  let simPoly : Polynomial ℕ := 2 * Polynomial.X + 1 + certPoly
  let timePoly : Polynomial ℕ := Polynomial.C ct * (simPoly + 1) ^ dt
  let S : Polynomial ℕ := fuelPoly + certPoly + timePoly + 2
  refine ⟨d, S, fun O x => ?_⟩
  classical
  have hS_ge_fuel : fuelPoly.eval x.length ≤ S.eval x.length := by
    simp only [S, Polynomial.eval_add, Polynomial.eval_ofNat]; omega
  have hS_ge_cert : certPoly.eval x.length ≤ S.eval x.length := by
    simp only [S, Polynomial.eval_add, Polynomial.eval_ofNat]; omega
  have hS_ge_time : timePoly.eval x.length ≤ S.eval x.length := by
    simp only [S, Polynomial.eval_add, Polynomial.eval_ofNat]; omega
  have htm_run : ∀ u T, ct * (u.length + 1) ^ dt ≤ T →
      universal (d, u.map eBit, T) = ([eBit (kDetTranscriptCheck machine p q u)], true) := by
    intro u T hT
    exact Ladner.universal_desc_of_halted eS tm (t := fun y => t y.length)
      (fun y => (htm y).runFrom_of_le le_rfl)
      ((htle u).trans hT)
  constructor
  · rintro ⟨cert, _, hkv⟩
    unfold kVerifier at hkv
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hkv
    obtain ⟨hdet, horacle⟩ := hkv
    unfold kDetCheck at hdet
    rw [unframe_kEnc, decodeDesc_eDesc, unframe_dropFrame_kEnc, kBudget_kEnc] at hdet
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hdet
    obtain ⟨⟨⟨_, _⟩, hhalt⟩, hout⟩ := hdet
    set actualCert := unframe cert
    set simInput := encPair encBits encBits (x, actualCert)
    have hdetTrue : kDetTranscriptCheck machine p q simInput = true := by
      let T := max (S.eval x.length) (ct * (simInput.length + 1) ^ dt)
      have hrunT := htm_run simInput T (le_max_right _ _)
      have hagree : (universal (d, simInput.map eBit, S.eval x.length)).1 =
          (universal (d, simInput.map eBit, T)).1 := by
        have hrunS := universal_desc eS eBit tm simInput (S.eval x.length)
        have hrunT' := universal_desc eS eBit tm simInput T
        rw [hrunS] at hhalt
        have hst : (tm.runFrom (tm.initCfg simInput) (S.eval x.length)).Halted := by
          simpa [Cfg.Halted] using hhalt
        rw [hrunS, hrunT', MultiTapeTM.runFrom_eq_of_halt tm _ (le_max_left _ _) hst]
      rw [hout, hrunT] at hagree
      simp only [List.cons.injEq, and_true] at hagree
      exact eBit.injective hagree.symm
    simp only [kDetTranscriptCheck, simInput, encPair_apply, encBits_apply, unframe_frame_append,
      dropFrame_frame_append, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at hdetTrue
    obtain ⟨⟨⟨hwlen, htrlen⟩, hsteps⟩, hrepOut⟩ := hdetTrue
    set w := unframe actualCert
    set trRaw := decodeFrames (dropFrame actualCert)
    set xw := encPair encBits encBits (x, w)
    have hxw_eq : frame x ++ w = xw := by simp [xw, encPair_apply, encBits_apply]
    rw [hxw_eq] at htrlen hsteps hrepOut
    set fuel := q.eval xw.length
    set answers := trRaw.map (fun e => e.headD false)
    have hansLen : answers.length = fuel := by simp [answers, htrlen, fuel]
    have hcanon : answers = machine.oracleReplies (fun u => decide (u ∈ O)) answers.length xw := by
      rw [machine.eq_oracleReplies_iff]
      intro i hi
      have hif : i < fuel := hansLen ▸ hi
      have hsi := hsteps i hif
      have hgeti : answers.getD i false = (trRaw.getD i []).headD false := by
        simp only [answers, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases trRaw[i]? <;> rfl
      rw [hgeti]
      dsimp only at hsi ⊢
      split_ifs at hsi ⊢ with hsome
      · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
          decide_eq_true_eq] at hsi
        obtain ⟨hne, hreq⟩ := hsi
        have hmem : trRaw.getD i [] ∈ trRaw := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          exact List.getElem_mem (by omega)
        rcases horacle _ hmem with hemp | hor
        · exact absurd (List.isEmpty_iff.mp hemp) hne
        · rw [← hreq, hor]
      · rw [List.isEmpty_iff.mp hsi]; rfl
    refine ⟨w, hwlen, ?_⟩
    rw [runOracleMachine_eq_replayOutput]
    change machine.replayOutput xw (machine.oracleReplies (fun u => decide (u ∈ O)) fuel xw) =
      [true]
    rw [← hansLen, ← hcanon]
    exact hrepOut
  · rintro ⟨w, hwlen, hacc⟩
    set xw := encPair encBits encBits (x, w)
    have hxw_len : xw.length = xwPoly.eval x.length := by
      simp [xw, xwPoly, encBits_apply, hwlen]
    set fuel := q.eval xw.length
    have hfuel_eq : fuel = fuelPoly.eval x.length := by
      simp [fuel, fuelPoly, Polynomial.eval_comp, hxw_len]
    set answers := machine.oracleReplies (fun u => decide (u ∈ O)) fuel xw
    have hans_len : answers.length = fuel := machine.length_oracleReplies _ fuel xw
    let trRaw : List (List Bool) := (List.range fuel).map fun i =>
      let cfg := machine.replayPrefix xw answers i
      if (machine.pendingQuery cfg).isSome then
        answers.getD i false :: machine.pendingRequest cfg
      else []
    have htr_len : trRaw.length = fuel := by simp [trRaw]
    have htr_map : trRaw.map (fun e => e.headD false) = answers := by
      apply List.ext_getElem
      · simp [trRaw, hans_len]
      · intro i hi₁ hi₂
        have hif : i < fuel := by simpa [trRaw] using hi₁
        simp only [List.getElem_map, trRaw, List.getElem_range]
        split_ifs with hsome
        · simp only [List.headD_cons]
          exact List.getD_eq_getElem answers false (by omega)
        · have hget := machine.getD_oracleReplies (fun u => decide (u ∈ O)) fuel xw i hif
          change answers.getD i false =
            if (machine.pendingQuery (machine.replayPrefix xw answers i)).isSome then _
            else false at hget
          rw [List.getD_eq_getElem _ _ (by omega)] at hget
          simpa [hsome] using hget.symm
    have htr_enc_len : (encList encBits trRaw).length ≤ fuel * (2 * (fuel + 1) + 1) := by
      have haux : ∀ (l : List (List Bool)) (B : ℕ), (∀ e ∈ l, e.length ≤ B) →
          (encList encBits l).length ≤ l.length * (2 * B + 1) := by
        intro l B hB
        induction l with
        | nil => simp
        | cons a l ih =>
          have ha := hB a (List.mem_cons_self ..)
          have hl := ih fun e he => hB e (List.mem_cons_of_mem _ he)
          simp only [encList_cons, List.length_append, length_frame, encBits_apply,
            List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
      have hB : ∀ e ∈ trRaw, e.length ≤ fuel + 1 := by
        intro e he
        simp only [trRaw, List.mem_map, List.mem_range] at he
        obtain ⟨i, hi, rfl⟩ := he
        split_ifs with hsome
        · simp only [List.length_cons]
          have hle := machine.length_pendingRequest_replayPrefix_le xw answers i
          omega
        · simp
      exact (haux trRaw (fuel + 1) hB).trans (by rw [htr_len])
    let actualCert := encPair encBits encBits (w, encList encBits trRaw)
    have hact_len : actualCert.length ≤ certPoly.eval x.length := by
      simp only [actualCert, length_encPair, encBits_apply, hwlen, certPoly, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one, ← hfuel_eq]
      omega
    let simInput := encPair encBits encBits (x, actualCert)
    have hsim_len : simInput.length ≤ simPoly.eval x.length := by
      simp only [simInput, length_encPair, encBits_apply, simPoly, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
      omega
    have htime_le : ct * (simInput.length + 1) ^ dt ≤ S.eval x.length := by
      have h1 : ct * (simInput.length + 1) ^ dt ≤ timePoly.eval x.length := by
        simp only [timePoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_one]
        exact Nat.mul_le_mul_left ct (Nat.pow_le_pow_left (by omega) dt)
      exact h1.trans hS_ge_time
    have hdetTrue : kDetTranscriptCheck machine p q simInput = true := by
      simp only [kDetTranscriptCheck, simInput, actualCert, encPair_apply, encBits_apply,
        unframe_frame_append, dropFrame_frame_append, decodeFrames_encList, Bool.and_eq_true,
        decide_eq_true_eq, List.all_eq_true, List.mem_range]
      have hxw_eq : frame x ++ w = xw := by simp [xw, encPair_apply, encBits_apply]
      refine ⟨⟨⟨hwlen, htr_len⟩, ?_⟩, ?_⟩
      · intro i hi
        rw [htr_map, hxw_eq]
        have hi' : i < fuel := by rwa [hxw_eq] at hi
        have hget : trRaw.getD i [] =
            if (machine.pendingQuery (machine.replayPrefix xw answers i)).isSome then
              answers.getD i false ::
                machine.pendingRequest (machine.replayPrefix xw answers i)
            else [] := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          simp [trRaw]
        rw [hget]
        split_ifs <;> simp
      · rw [htr_map, hxw_eq]
        rw [runOracleMachine_eq_replayOutput] at hacc
        exact hacc
    have hframe_le : (frame actualCert).length ≤ 2 * (kEnc d x (S.eval x.length)).length + 1 := by
      rw [length_frame, length_kEnc]
      omega
    let padLen := 2 * (kEnc d x (S.eval x.length)).length + 1 - (frame actualCert).length
    refine ⟨frame actualCert ++ List.replicate padLen false,
      by rw [List.length_append, List.length_replicate]; omega, ?_⟩
    unfold kVerifier
    simp only [unframe_frame_append, actualCert, encPair_apply, encBits_apply,
      dropFrame_frame_append, decodeFrames_encList, Bool.and_eq_true, List.all_eq_true,
      Bool.or_eq_true, beq_iff_eq]
    constructor
    · unfold kDetCheck
      rw [unframe_kEnc, decodeDesc_eDesc, unframe_dropFrame_kEnc, kBudget_kEnc,
        unframe_frame_append]
      simp only [encPair_apply, dropFrame_frame_append,
        decodeFrames_encList, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true]
      have hrun := htm_run simInput (S.eval x.length) htime_le
      rw [hdetTrue] at hrun
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [length_kEnc]; omega
      · intro e he
        simp only [trRaw, List.mem_map, List.mem_range] at he
        obtain ⟨i, hi, rfl⟩ := he
        split_ifs with hsome
        · right
          simp only [List.tail_cons]
          have hle := machine.length_pendingRequest_replayPrefix_le xw answers i
          omega
        · left; rfl
      · simpa [simInput, actualCert, encPair_apply, encBits_apply] using congrArg Prod.snd hrun
      · simpa [simInput, actualCert, encPair_apply, encBits_apply] using congrArg Prod.fst hrun
    · intro e he
      simp only [trRaw, List.mem_map, List.mem_range] at he
      obtain ⟨i, hi, rfl⟩ := he
      split_ifs with hsome
      · right
        simp only [List.tail_cons, List.headD_cons]
        have hget := machine.getD_oracleReplies (fun u => decide (u ∈ O)) fuel xw i hi
        change answers.getD i false =
          if (machine.pendingQuery (machine.replayPrefix xw answers i)).isSome then
            decide (machine.pendingRequest (machine.replayPrefix xw answers i) ∈ O)
          else false at hget
        simp only [hsome, ↓reduceIte] at hget
        exact hget.symm
      · left; rfl

/-- `K O` is `≤_m^{p,O}`-complete for `NP^O` (via plain polynomial-time reductions). -/
theorem K_npCompleteWithOracle (O : Set (List Bool)) :
    NPCompleteWithOracle O encBits (K O) := by
  classical
  refine ⟨K_mem_NPWithOracle O, fun {α} enc L hL => ?_⟩
  obtain ⟨p, V, hV, hVL⟩ := hL
  obtain ⟨k, m, machine, q, hrep⟩ := hV.exists_replayOutput
  obtain ⟨d, S, hS⟩ := exists_uniform_K_reduction machine p q
  refine ⟨fun a => kEnc d (enc a) (S.eval (enc a).length), ?_, fun a => ?_⟩
  · have henc : ComputableInPolyTime (fun a : α => enc a) enc encBits :=
      ComputableInPolyTime.id'.of_enc_eq fun _ => rfl
    have hSpoly : ComputableInPolyTime (fun a : α => S.eval (enc a).length) enc encUnary :=
      (ComputableInPolyTime.unary_eval S).comp (ComputableInPolyTime.length_bits.comp henc)
    exact ((ComputableInPolyTime.bitsAppend
      (.const (frame (eDesc d)))
      (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.frame.comp henc)
        (hSpoly.of_enc_eq fun _ => rfl))).of_enc_eq fun a => by
          simp [kEnc, encPair_apply, encBits_apply, encUnary_apply]).computableInPolyTimeWithOracle
      O
  · rw [hVL a, hS O (enc a)]
    refine exists_congr fun w => and_congr_right fun _ => ?_
    have hpair : encPair encBits encBits (enc a, w) = encPair enc encBits (a, w) := rfl
    rw [hpair, runOracleMachine_eq_replayOutput, hrep (a, w)]
    cases V (a, w) <;> simp [encBool_apply]

/-- `K_or O` is `≤_m^{p,O}`-complete for `NP^O`. -/
theorem K_or_npCompleteWithOracle (O : Set (List Bool)) :
    NPCompleteWithOracle O encBits (K_or O) := by
  refine ⟨K_or_mem_NPWithOracle O, fun {α} enc L hL => ?_⟩
  have hK := (K_npCompleteWithOracle O).2 enc L hL
  have hKK : PolyTimeReducibleWithOracle O encBits encBits (K O) (K_or O) := by
    refine ⟨fun x => encList encBits [x], ?_, fun x => ?_⟩
    · exact (ComputableInPolyTime.frame.of_enc_eq fun x => by
        simp [encList_cons, encList_nil, encBits_apply]).computableInPolyTimeWithOracle O
    · rw [encList_mem_K_or_iff]
      simp
  exact hK.trans hKK

/-! ### Uniform unary-length language `E^O` and its universal codes `v_n` -/

/-- `E^O = {0^n | ∃ w ∈ O, |w| = n}` from Section 4.2. -/
@[expose] def zeroLengthLang (O : Set (List Bool)) : Set (List Bool) :=
  {x | (∀ b ∈ x, b = false) ∧ ∃ w ∈ O, w.length = x.length}

/-- There is an oracle-independent `K`-encoding `vWord : ℕ → List Bool` computable in polynomial
time (from unary `n`) such that `vWord n ∈ K O ↔ ∃ w ∈ O, w.length = n` for EVERY oracle `O`. -/
theorem exists_vWord :
    ∃ (vWord : ℕ → List Bool) (e : ℕ) (C : ℕ),
      2 ≤ e ∧
      ComputableInPolyTime vWord encUnary encBits ∧
      (∀ n, (vWord n).length ≤ C * (n + 1) ^ e) ∧
      ∀ (O : Set (List Bool)) (n : ℕ),
        vWord n ∈ K O ↔ ∃ w ∈ O, w.length = n := by
  let postFn : (List Bool × List Bool) → List Bool → Bool := fun xw reply =>
    xw.1.all (!·) && (reply == [true])
  let prog : List Bool × List Bool → WordQueryComp Unit Bool := fun xw =>
    postFn xw <$> (List.take 1 <$> OracleComp.query ((), xw.2))
  have hcert : IsOraclePPTOn (encPair encBits encBits) encBool
      (fun xw => OracleComp.interpret ProbOracleComp.query (prog xw)) := by
    have hq : IsOraclePPTOn (encPair encBits encBits) encBits
        (fun xw : List Bool × List Bool =>
          List.take 1 <$> ProbOracleComp.query
            (spec := fun _ : Unit × List Bool => List Bool) ((), xw.2)) :=
      IsOraclePPTOn.query_take () (.snd encBits encBits) (.const 1)
    have hpost : ComputableInPolyTime (fun p => postFn p.1 p.2)
        (encPair (encPair encBits encBits) encBits) encBool := by
      have h1 : ComputableInPolyTime
          (fun p : (List Bool × List Bool) × List Bool => p.1.1.all (!·))
          (encPair (encPair encBits encBits) encBits) encBool :=
        ComputableInPolyTime.bitsAllWithInput
          (list := fun p : (List Bool × List Bool) × List Bool => p.1.1)
          (test := fun _ b => !b)
          ((ComputableInPolyTime.fst _ _).comp (.fst _ _)) (by fun_prop)
      have h2 : ComputableInPolyTime
          (fun p : (List Bool × List Bool) × List Bool => p.2 == [true])
          (encPair (encPair encBits encBits) encBits) encBool := by fun_prop
      exact (ComputableInPolyTime.bool_and.comp (h1.prod h2)).of_enc_eq fun _ => rfl
    have hres := hq.map_with (f := postFn) hpost
    have heq : (fun xw => OracleComp.interpret ProbOracleComp.query (prog xw)) =
        (fun xw => postFn xw <$> (List.take 1 <$> ProbOracleComp.query
          (spec := fun _ : Unit × List Bool => List Bool) ((), xw.2))) := by
      funext xw
      simp [prog, OracleComp.interpret_map, OracleComp.interpret_query]
    rw [heq]
    exact hres
  obtain ⟨k, m, machine, c, d, hrun⟩ := hcert.exists_fin_run_pure_false
  let q : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  obtain ⟨descE, SE, hSE⟩ := exists_uniform_K_reduction machine Polynomial.X q
  let vWord : ℕ → List Bool := fun n => kEnc descE (List.replicate n false) (SE.eval n)
  have hvPoly : ComputableInPolyTime vWord encUnary encBits := by
    have h1 : ComputableInPolyTime (fun n : ℕ => List.replicate n false) encUnary encBits := by
      fun_prop
    have h2 : ComputableInPolyTime (fun n : ℕ => SE.eval n) encUnary encUnary :=
      ComputableInPolyTime.unary_eval SE
    exact (ComputableInPolyTime.bitsAppend
      (.const (frame (eDesc descE)))
      (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.frame.comp h1)
        (h2.of_enc_eq fun _ => rfl))).of_enc_eq fun n => by
      simp [vWord, kEnc, encPair_apply, encBits_apply, encUnary_apply]
  obtain ⟨C, e₀, hCe⟩ := hvPoly.polyBounded_length.exists_le
  refine ⟨vWord, max e₀ 2, C, le_max_right _ _, hvPoly, fun n => ?_, fun O n => ?_⟩
  · have h1 := hCe n
    simp only [encUnary_apply, List.length_replicate] at h1
    exact h1.trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)))
  · classical
    have h := hSE O (List.replicate n false)
    simp only [List.length_replicate, Polynomial.eval_X] at h
    rw [h]
    have hprog : ∀ w : List Bool,
        OracleComp.interpret (m := Id) (languageOracle O) (prog (List.replicate n false, w)) =
          decide (w ∈ O) := by
      intro w
      change postFn (List.replicate n false, w) (List.take 1 (languageOracle O ((), w))) = _
      rw [languageOracle_apply]
      by_cases hwO : w ∈ O <;> simp [postFn, hwO]
    constructor
    · rintro ⟨w, hwl, hacc⟩
      have hrunO := hrun (List.replicate n false, w) (languageOracle O)
      simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at hacc
      change runOracleMachine O machine _ _ = _ at hacc
      rw [runOracleMachine_eq, hrunO, hprog w] at hacc
      by_cases hwO : w ∈ O
      · exact ⟨w, hwO, hwl⟩
      · simp [hwO, encBool_apply] at hacc
    · rintro ⟨w, hwO, hwl⟩
      refine ⟨w, hwl, ?_⟩
      have hrunO := hrun (List.replicate n false, w) (languageOracle O)
      simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      rw [runOracleMachine_eq, hrunO, hprog w]
      simp [hwO, encBool_apply]

end Papers.lipics_stacs_2020_9
