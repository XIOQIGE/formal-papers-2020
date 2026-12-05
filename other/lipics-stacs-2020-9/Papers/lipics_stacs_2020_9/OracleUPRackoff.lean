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
import Papers.lipics_stacs_2020_9.OracleUPRackoffAlgo
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime

/-!
# Rackoff's Polynomial-Time Decision Algorithm (`P^O = UP^O`)

Proves `rackoff_mem_PWithOracle`: whenever an oracle `O` agrees with `oddPSPACE` on odd lengths,
has even-length elements only at tower lengths `tower m`, and an `NP` verifier candidate `nc` is
unambiguous on every oracle `D` satisfying `UniformOrUnrestricted O bound₀ D`, the language
`nc.lang O` lies in `PWithOracle O encBits`.
-/

public section

namespace Papers.lipics_stacs_2020_9

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapePTM Probability

private theorem id_bind_eq {α β : Type} (a : Id α) (f : α → Id β) : (a >>= f) = f a := rfl
private theorem id_pure_eq {α : Type} (a : α) : (pure a : Id α) = a := rfl

private theorem interpret_hybridTranscript_congr_odd {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit)
    {O₁ O₂ : Set (List Bool)}
    (hodd : ∀ q : List Bool, q.length % 2 = 1 → (q ∈ O₁ ↔ q ∈ O₂))
    (p : (List Bool × ℕ) × (List (List Bool) × List (List Bool))) (fuel : ℕ) :
    OracleComp.interpret (m := Id) (languageOracle O₁) (hybridTranscript machine p fuel) =
      OracleComp.interpret (m := Id) (languageOracle O₂) (hybridTranscript machine p fuel) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [hybridTranscript_eq] at ih ⊢
    rw [OracleComp.interpret_id_iterate, Function.iterate_succ_apply',
      ← OracleComp.interpret_id_iterate, ih]
    conv_rhs =>
      rw [OracleComp.interpret_id_iterate, Function.iterate_succ_apply',
        ← OracleComp.interpret_id_iterate]
    set hist := OracleComp.interpret (m := Id) (languageOracle O₂)
      (OracleComp.iterate fuel (hybridStep machine p) [])
    rw [hybridStep_eq]
    dsimp only
    split_ifs with hsome hqOdd
    · simp only [OracleComp.interpret_map, OracleComp.interpret_query, languageOracle_apply]
      rw [decide_eq_decide.mpr (hodd _ hqOdd)]
    all_goals rfl

/-- **Rackoff's theorem**: if `O` agrees with `oddPSPACE` on odd lengths, has even words only at
tower lengths `tower m`, and `nc : NPCandidate` has at most one accepting witness per input on every
`D` satisfying `UniformOrUnrestricted O bound₀ D`, then `nc.lang O ∈ PWithOracle O encBits`. -/
theorem rackoff_mem_PWithOracle {O : Set (List Bool)} {bound₀ : ℕ} {nc : NPCandidate}
    (hO_odd : ∀ w, w.length % 2 = 1 → (w ∈ O ↔ w ∈ oddPSPACE))
    (hO_even : ∀ w ∈ O, w.length % 2 = 0 → ∃ m, w.length = tower m)
    (huniq : ∀ D, UniformOrUnrestricted O bound₀ D →
      ∀ x w₁ w₂, nc.accepts D x w₁ → nc.accepts D x w₂ → w₁ = w₂) :
    nc.lang O ∈ PWithOracle O encBits := by
  classical
  obtain ⟨gPSPACE, hgPSPACE_pt, hgPSPACE_odd, hgPSPACE_iff⟩ :=
    exists_oddPSPACE_reduction (rackoffLang_mem_PSPACE nc)
  have hgPSPACE_O : ∀ arg : RackoffArg, arg ∈ rackoffLang nc ↔ gPSPACE arg ∈ O := fun arg =>
    (hgPSPACE_iff arg).trans (hO_odd (gPSPACE arg) (hgPSPACE_odd arg)).symm
  let machine := nc.1.2.2.1
  let T := rackoffT nc
  let W := rackoffW nc
  let Lstar := rackoffLstar nc
  let Leff := rackoffLeff nc bound₀
  let KlenFn := rackoffKlen nc
  let pfxSearch := rackoffPfxSearch nc gPSPACE
  let rStep := rackoffStep nc gPSPACE
  let runMode := rackoffRunMode nc gPSPACE
  let Nsmall := rackoffNsmall nc bound₀
  let smallWords := rackoffSmallWords nc bound₀
  refine ⟨fun x => OracleComp.interpret (m := Id) (languageOracle O)
      (rackoffProg nc bound₀ gPSPACE x),
    ⟨rackoffProg nc bound₀ gPSPACE, isOraclePPTOn_rackoffProg nc bound₀ hgPSPACE_pt,
      fun _ => rfl⟩,
    fun x => ?_⟩
  set smallO : List (List Bool) :=
    extractFound ((smallWords x).zip
      ((smallWords x).map fun w => if w ∈ O then [true] else [false]))
  have hsmallO_iff : ∀ w, w ∈ smallO ↔ w ∈ smallWords x ∧ w ∈ O :=
    mem_extractFound_zip_iff (smallWords x)
  have hprog_val : OracleComp.interpret (m := Id) (languageOracle O)
      (rackoffProg nc bound₀ gPSPACE x) =
      ((OracleComp.interpret (m := Id) (languageOracle O)
          (runMode ((x, (Leff x, 0)), smallO))).1 ||
       (OracleComp.interpret (m := Id) (languageOracle O)
          (runMode ((x, (Leff x, 1)), smallO))).1 ||
       (OracleComp.interpret (m := Id) (languageOracle O)
          (runMode ((x, (Leff x, 2)), smallO))).1) := by
    rw [rackoffProg_eq]
    simp only [OracleComp.interpret_bind, OracleComp.interpret_pure, id_bind_eq,
      interpret_mapM_query_take, smallO, runMode, Leff, smallWords]
    rfl
  dsimp only
  rw [hprog_val]
  -- Soundness of one step and of `runMode`.
  have hstep_sound : ∀ (mode : ℕ) (st : RackoffRState),
      (st.1 = true → x ∈ nc.lang O) →
      (OracleComp.interpret (m := Id) (languageOracle O)
        (rStep ((x, (Leff x, mode)), smallO) st)).1 = true →
      x ∈ nc.lang O := by
    intro mode st hst hnext
    dsimp only [rStep] at hnext
    rw [rackoffStep_eq] at hnext
    split_ifs at hnext with h1
    · exact hst h1
    · simp only [OracleComp.interpret_bind, id_bind_eq] at hnext
      set z := OracleComp.interpret (m := Id) (languageOracle O)
        (pfxSearch ((x, (Leff x, mode)), (smallO, (st.2.1, st.2.2))))
      set uw := decodeRackoffCand (T x) (Leff x) mode st.2.2 z
      rw [rackoffStepQuery_eq] at hnext
      simp only [OracleComp.interpret_bind, id_bind_eq, interpret_oracleTranscript] at hnext
      split_ifs at hnext with hacc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
        refine ⟨uw.2, hacc.1, ?_⟩
        rw [OracleCandidate.eval_eq]
        rw [nc.clock_pair_eq hacc.1, runOracleMachine_eq_replayOutput]
        exact hacc.2
      · simp only [OracleComp.interpret_bind, OracleComp.interpret_pure, id_bind_eq] at hnext
        exact absurd hnext Bool.false_ne_true
  have hrun_sound : ∀ mode : ℕ,
      (OracleComp.interpret (m := Id) (languageOracle O)
        (runMode ((x, (Leff x, mode)), smallO))).1 = true →
      x ∈ nc.lang O := by
    intro mode
    dsimp only [runMode]
    rw [rackoffRunMode_eq]
    rw [OracleComp.interpret_id_iterate]
    suffices ∀ r, ((fun st => OracleComp.interpret (m := Id) (languageOracle O)
        (rStep ((x, (Leff x, mode)), smallO) st))^[r] (false, ([], []))).1 = true →
        x ∈ nc.lang O from this (T x + 1)
    intro r
    induction r with
    | zero => intro h; exact absurd h Bool.false_ne_true
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact hstep_sound mode _ ih
  -- Soundness and completeness.
  constructor
  · rintro ⟨w', hw'len, hw'acc⟩
    have hT2 : 2 ≤ T x := le_max_left _ _
    have hstep_le_T : nc.stepBound x.length ≤ T x := le_max_right _ _
    obtain ⟨mstar, hLstar_eq, htm_le, hT_lt, hsmall_k⟩ := largestTowerLe_spec hT2
    change Lstar x = tower mstar at hLstar_eq
    have hLstar_def : rackoffLstar nc x = tower mstar := hLstar_eq
    have hmem_words : ∀ w : List Bool, 2 ^ (w.length + 1) ≤ Nsmall x → w ∈ smallWords x := by
      intro w hw
      refine List.mem_map.mpr ⟨Ladner.index w, List.mem_range.mpr ?_, Ladner.word_index w⟩
      have := Ladner.index_add_two_le w
      dsimp only [Nsmall] at hw
      omega
    have hsmall_lt_Leff : ∀ q : List Bool, q.length % 2 = 0 → q.length < Leff x →
        (q ∈ smallO ↔ q ∈ O) := by
      intro q hqeven hqlt
      rw [hsmallO_iff]
      refine ⟨And.right, fun hqO => ⟨?_, hqO⟩⟩
      obtain ⟨k0, hk0⟩ := hO_even q hqO hqeven
      apply hmem_words
      simp only [Nsmall, rackoffNsmall_eq, hk0]
      dsimp only [Leff] at hqlt
      rw [rackoffLeff_eq] at hqlt
      split_ifs at hqlt with hcond
      · have hkle : k0 ≤ mstar := by
          by_contra hgt
          have : mstar + 1 ≤ k0 := by omega
          have := tower_strictMono.monotone this
          have := tower_strictMono (show mstar < mstar + 1 by omega)
          omega
        rcases lt_or_eq_of_le hkle with hlt | rfl
        · have h1 : 2 ^ (tower k0 + 1) ≤ 2 * rackoffT nc x := hsmall_k k0 hlt
          exact h1.trans (Nat.le_trans (by omega) (Nat.le_add_right _ _))
        · rcases hcond with hpow | hltb
          · rw [pow2Capped_eq] at hpow
            have hle4 : 2 ^ tower k0 ≤ 4 * rackoffT nc x := by rw [← hLstar_def]; omega
            have h1 : 2 ^ (tower k0 + 1) ≤ 8 * rackoffT nc x := by rw [pow_succ]; omega
            exact h1.trans (Nat.le_add_right _ _)
          · rw [hLstar_def] at hltb
            have h1 : 2 ^ (tower k0 + 1) ≤ 2 ^ (bound₀ + 1) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            exact h1.trans (Nat.le_add_left _ _)
      · have hklt : k0 < mstar := by
          by_contra hge
          have := tower_strictMono.monotone (show mstar ≤ k0 by omega)
          omega
        have h1 : 2 ^ (tower k0 + 1) ≤ 2 * rackoffT nc x := hsmall_k k0 hklt
        exact h1.trans (Nat.le_trans (by omega) (Nat.le_add_right _ _))
    have hO_gt_Leff : ∀ q : List Bool, q.length % 2 = 0 → Leff x < q.length →
        q.length < T x → q ∉ O := by
      intro q hqeven hqgt hqlt hqO
      obtain ⟨k0, hk0⟩ := hO_even q hqO hqeven
      have hLeff_ge : tower mstar ≤ Leff x := by
        dsimp only [Leff]; rw [rackoffLeff_eq]; split_ifs <;> omega
      have hmk : mstar < k0 := by
        by_contra hle
        have := tower_strictMono.monotone (show k0 ≤ mstar by omega)
        omega
      have := tower_strictMono.monotone (show mstar + 1 ≤ k0 by omega)
      omega
    -- Case A (`Leff x = Lstar x + 1`, odd) vs Case B (`Leff x = Lstar x = tower mstar`).
    by_cases hCaseA : pow2Capped (4 * T x + 1) (Lstar x) ≤ 4 * T x ∨ Lstar x < bound₀
    · have hLeffA : Leff x = Lstar x + 1 := by simp [Leff, rackoffLeff_eq, hCaseA, T, Lstar]
      have hLeffOdd : Leff x % 2 = 1 := by
        have := even_tower mstar
        omega
      have hHybAgree : ∀ (mid : List (List Bool)) (q : List Bool), q.length < T x →
          (q ∈ hybridOracle oddPSPACE (Leff x) smallO mid ↔ q ∈ O) := by
        intro mid q hqlt
        simp only [mem_hybridOracle_iff]
        split_ifs with hodd hlt heq
        · exact (hO_odd q hodd).symm
        · exact hsmall_lt_Leff q (by omega) hlt
        · omega
        · have hgt : Leff x < q.length := by omega
          exact ⟨False.elim, hO_gt_Leff q (by omega) hgt hqlt⟩
      suffices (OracleComp.interpret (m := Id) (languageOracle O)
          (runMode ((x, (Leff x, 2)), smallO))).1 = true by
        simp [this]
      dsimp only [runMode]
      rw [rackoffRunMode_eq]
      rw [OracleComp.interpret_id_iterate]
      have hstay : ∀ r (st : RackoffRState), st.1 = true →
          ((fun s => OracleComp.interpret (m := Id) (languageOracle O)
            (rackoffStep nc gPSPACE ((x, (Leff x, 2)), smallO) s))^[r] st).1 = true := by
        intro r
        induction r with
        | zero => intro st h; exact h
        | succ r ih =>
          intro st h
          rw [Function.iterate_succ_apply]
          apply ih
          rw [rackoffStep_eq]
          simp only [h, ↓reduceIte, OracleComp.interpret_pure, id_pure_eq]
      rw [Function.iterate_succ_apply]
      apply hstay
      set par0 : RackoffPfxPar := ((x, (Leff x, 2)), (smallO, ([], [])))
      have hmem0 : (par0, []) ∈ rackoffLang nc := by
        refine ⟨encodeRackoffCand (T x) (Leff x) [] w', ?_, ?_⟩
        · rw [length_encodeRackoffCand (fun _ h => by simp at h), hw'len]
          rfl
        · have htake : ([] ++ encodeRackoffCand (T x) (Leff x) [] w').take (rackoffKlen nc par0) =
              encodeRackoffCand (T x) (Leff x) [] w' := by
            rw [List.nil_append, List.take_of_length_le]
            rw [length_encodeRackoffCand (fun _ h => by simp at h), hw'len]
            rfl
          have hdec := decodeRackoffCand_encodeRackoffCand (cnt := T x) (L := Leff x) (mode := 2)
            (ruledOut := []) (U := []) (w := w') (Nat.zero_le _) (fun _ h => by simp at h)
          rw [rackoffPred_eq]
          dsimp only [par0]
          rw [htake, hdec]
          simp only [List.length_nil, Nat.zero_le, decide_true, Bool.true_and,
            Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨hw'len, ?_⟩
          have hrun : runOracleMachine (hybridOracle oddPSPACE (Leff x) smallO ([] ++ []))
              machine (nc.stepBound x.length) (encPair encBits encBits (x, w')) =
              runOracleMachine O machine (nc.stepBound x.length)
                (encPair encBits encBits (x, w')) :=
            runOracleMachine_congr_lt_fuel machine (nc.stepBound x.length) _
              (fun q hq => hHybAgree _ q (lt_of_lt_of_le hq hstep_le_T))
          rw [hrun]
          rw [OracleCandidate.eval_eq] at hw'acc
          rw [nc.clock_pair_eq hw'len] at hw'acc
          exact hw'acc
      obtain ⟨hzLen, hzPred⟩ := rackoffPfxSearch_spec hgPSPACE_O par0 hmem0
      set z0 : List Bool := OracleComp.interpret (m := Id) (languageOracle O) (pfxSearch par0)
      set uw0 := decodeRackoffCand (T x) (Leff x) 2 [] z0
      have htake0 : (z0 ++ []).take (rackoffKlen nc par0) = z0 := by simp [hzLen]
      simp only [rackoffPred_eq, Bool.and_eq_true, decide_eq_true_eq] at hzPred
      rw [htake0] at hzPred
      have hw0len : uw0.2.length = W x := hzPred.1.2
      have hw0hyb : runOracleMachine (hybridOracle oddPSPACE (Leff x) smallO ([] ++ uw0.1))
          machine (nc.stepBound x.length) (encPair encBits encBits (x, uw0.2)) = [true] := hzPred.2
      have hw0real : runOracleMachine O machine (nc.stepBound x.length)
          (encPair encBits encBits (x, uw0.2)) = [true] := by
        rw [← runOracleMachine_congr_lt_fuel machine (nc.stepBound x.length) _
          (fun q hq => hHybAgree _ q (lt_of_lt_of_le hq hstep_le_T))]
        exact hw0hyb
      rw [rackoffStep_eq]
      simp only [Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_bind, id_bind_eq]
      have hz0_eq : OracleComp.interpret (m := Id) (languageOracle O)
          (rackoffPfxSearch nc gPSPACE ((x, (Leff x, 2)), (smallO, ([], [])))) = z0 := rfl
      have huw0_eq : decodeRackoffCand (rackoffT nc x) (Leff x) 2 [] z0 = uw0 := rfl
      rw [rackoffStepQuery_eq]
      simp only [hz0_eq, huw0_eq, OracleComp.interpret_bind, id_bind_eq,
        interpret_oracleTranscript]
      have hrealAcc0 : (decide (uw0.2.length = rackoffW nc x) &&
          decide (nc.1.2.2.1.replayOutput (encPair encBits encBits (x, uw0.2))
            (nc.1.2.2.1.oracleReplies (fun q => decide (q ∈ O)) (nc.stepBound x.length)
              (encPair encBits encBits (x, uw0.2))) = [true])) = true := by
        rw [← runOracleMachine_eq_replayOutput]
        exact Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true hw0len, decide_eq_true hw0real⟩
      simp only [hrealAcc0, ↓reduceIte, OracleComp.interpret_pure, id_pure_eq]
    · -- Case B: `Leff x = tower mstar`, `4 * T x < 2 ^ (tower mstar)`, `bound₀ ≤ tower mstar`.
      push Not at hCaseA
      obtain ⟨hpowGt, hb0Le⟩ := hCaseA
      have hLeffB : Leff x = tower mstar := by
        dsimp only [T, Lstar] at hpowGt hb0Le
        rw [hLstar_def] at hpowGt hb0Le
        dsimp only [Leff]; rw [rackoffLeff_eq]
        rw [hLstar_def]
        split_ifs <;> omega
      have hpow4T : 4 * T x < 2 ^ (tower mstar) := by
        rw [pow2Capped_eq, hLstar_eq] at hpowGt
        omega
      have hbound0_le : bound₀ ≤ tower mstar := by rw [← hLstar_eq]; exact hb0Le
      have htm_ge2 : 2 ≤ tower mstar := by
        have := tower_strictMono.monotone (Nat.zero_le mstar)
        simpa [tower_zero] using this
      let mode : ℕ :=
        if ∀ u, u.length = tower mstar → u ∈ O → u.head? = some false then 0
        else if ∀ u, u.length = tower mstar → u ∈ O → u.head? = some true then 1
        else 2
      have hmode_lt3 : mode = 0 ∨ mode = 1 ∨ mode = 2 := by
        dsimp only [mode]; split_ifs <;> simp
      have hmode_O : ∀ u, u.length = tower mstar → u ∈ O → modeOk mode u = true := by
        intro u huLen huO
        dsimp only [mode]
        split_ifs with h0 h1
        · have hh := h0 u huLen huO
          cases u with
          | nil => simp at huLen; omega
          | cons b t => simp at hh; simp [modeOk_eq, hh]
        · have hh := h1 u huLen huO
          cases u with
          | nil => simp at huLen; omega
          | cons b t => simp at hh; simp [modeOk_eq, hh]
        · simp [modeOk_eq]
      suffices hmodeAcc : (OracleComp.interpret (m := Id) (languageOracle O)
          (runMode ((x, (Leff x, mode)), smallO))).1 = true by
        rcases hmode_lt3 with hm | hm | hm <;> rw [hm] at hmodeAcc <;> simp [hmodeAcc]
      let stepO : RackoffRState → RackoffRState := fun st =>
        OracleComp.interpret (m := Id) (languageOracle O)
          (rStep ((x, (Leff x, mode)), smallO) st)
      let stSeq : ℕ → RackoffRState := fun r => stepO^[r] (false, ([], []))
      have hStepInv : ∀ st : RackoffRState,
          (∀ q ∈ st.2.1, q.length = tower mstar ∧ q ∈ O) →
          (∀ q ∈ st.2.2, q.length = tower mstar ∧ q ∉ O) →
          (∀ q ∈ (stepO st).2.1, q.length = tower mstar ∧ q ∈ O) ∧
          (∀ q ∈ (stepO st).2.2, q.length = tower mstar ∧ q ∉ O) := by
        intro st ihF ihR
        dsimp only [stepO, rStep]; rw [rackoffStep_eq]
        split_ifs with hacc
        · rw [OracleComp.interpret_pure, id_pure_eq]
          exact ⟨ihF, ihR⟩
        · simp only [OracleComp.interpret_bind, id_bind_eq]
          rw [rackoffStepQuery_eq]
          simp only [OracleComp.interpret_bind, id_bind_eq]
          split_ifs
          · rw [OracleComp.interpret_pure, id_pure_eq]
            exact ⟨ihF, ihR⟩
          · simp only [OracleComp.interpret_bind, OracleComp.interpret_pure, id_bind_eq,
              id_pure_eq, interpret_mapM_query_take]
            constructor
            · intro q hq
              rcases List.mem_append.mp hq with hq1 | hq2
              · exact ihF q hq1
              · rw [mem_extractFound_zip_iff] at hq2
                exact ⟨by simpa [hLeffB] using (List.mem_filter.mp hq2.1).2, hq2.2⟩
            · intro q hq
              rcases List.mem_append.mp hq with hq1 | hq2
              · exact ihR q hq1
              · rw [mem_extractRuled_zip_iff] at hq2
                exact ⟨by simpa [hLeffB] using (List.mem_filter.mp hq2.1).2, hq2.2⟩
      have hInv : ∀ r,
          (∀ q ∈ (stSeq r).2.1, q.length = tower mstar ∧ q ∈ O) ∧
          (∀ q ∈ (stSeq r).2.2, q.length = tower mstar ∧ q ∉ O) := by
        intro r
        induction r with
        | zero => simp [stSeq]
        | succ r ih =>
          rw [show stSeq (r + 1) = stepO (stSeq r) from Function.iterate_succ_apply' stepO r _]
          exact hStepInv (stSeq r) ih.1 ih.2
      have hStepMono : ∀ st : RackoffRState,
          (∀ q ∈ st.2.1, q ∈ (stepO st).2.1) ∧
          (∀ q ∈ st.2.2, q ∈ (stepO st).2.2) := by
        intro st
        dsimp only [stepO, rStep]; rw [rackoffStep_eq]
        split_ifs
        · rw [OracleComp.interpret_pure, id_pure_eq]
          exact ⟨fun _ h => h, fun _ h => h⟩
        · simp only [OracleComp.interpret_bind, id_bind_eq]
          rw [rackoffStepQuery_eq]
          simp only [OracleComp.interpret_bind, id_bind_eq]
          split_ifs
          · rw [OracleComp.interpret_pure, id_pure_eq]
            exact ⟨fun _ h => h, fun _ h => h⟩
          · simp only [OracleComp.interpret_bind, OracleComp.interpret_pure, id_bind_eq, id_pure_eq]
            exact ⟨fun _ h => List.mem_append_left _ h, fun _ h => List.mem_append_left _ h⟩
      have hMono : ∀ r₁ r₂, r₁ ≤ r₂ →
          (∀ q ∈ (stSeq r₁).2.1, q ∈ (stSeq r₂).2.1) ∧
          (∀ q ∈ (stSeq r₁).2.2, q ∈ (stSeq r₂).2.2) := by
        intro r₁ r₂ hle
        induction hle with
        | refl => exact ⟨fun _ h => h, fun _ h => h⟩
        | @step r _ ih =>
          rw [show stSeq (r + 1) = stepO (stSeq r) from Function.iterate_succ_apply' stepO r _]
          exact ⟨fun q hq => (hStepMono (stSeq r)).1 q (ih.1 q hq),
            fun q hq => (hStepMono (stSeq r)).2 q (ih.2 q hq)⟩
      dsimp only [runMode]
      rw [rackoffRunMode_eq]
      rw [OracleComp.interpret_id_iterate]
      change (stSeq (T x + 1)).1 = true
      by_contra hNotAcc
      have hFalseAll : ∀ r ≤ T x + 1, (stSeq r).1 = false := by
        intro r hr
        by_contra hne
        have htrue : (stSeq r).1 = true := Bool.eq_true_of_not_eq_false hne
        have hstay : ∀ k (st : RackoffRState), st.1 = true → (stepO^[k] st).1 = true := by
          intro k
          induction k with
          | zero => intro st h; exact h
          | succ k ih =>
            intro st h
            rw [Function.iterate_succ_apply]
            apply ih
            dsimp only [stepO, rStep]; rw [rackoffStep_eq]
            simp only [h, ↓reduceIte, OracleComp.interpret_pure, id_pure_eq]
        have hfin : (stSeq (T x + 1)).1 = true := by
          have : stSeq (T x + 1) = stepO^[T x + 1 - r] (stSeq r) := by
            simp only [stSeq, ← Function.iterate_add_apply]
            congr 1; omega
          rw [this]
          exact hstay _ _ htrue
        exact hNotAcc hfin
      have hDiscover : ∀ r < T x + 1,
          ∃ q ∈ nc.queries O x w',
            q ∉ (stSeq r).2.1 ∧ q ∉ (stSeq r).2.2 ∧
            (q ∈ (stSeq (r + 1)).2.1 ∨ q ∈ (stSeq (r + 1)).2.2) := by
        intro r hr
        have hfr : (stSeq r).1 = false := hFalseAll r (by omega)
        have hfr1 : (stSeq (r + 1)).1 = false := hFalseAll (r + 1) (by omega)
        obtain ⟨hF_O, hR_nO⟩ := hInv r
        set found := (stSeq r).2.1
        set ruledOut := (stSeq r).2.2
        set par : RackoffPfxPar := ((x, (Leff x, mode)), (smallO, (found, ruledOut)))
        set Ustar : List (List Bool) :=
          (nc.queries O x w').filter fun q => decide (q.length = tower mstar) && decide (q ∈ O)
        have hUstar_len : Ustar.length ≤ T x :=
          (List.length_filter_le _ _).trans ((nc.length_queries_le O hw'len).trans hstep_le_T)
        have hUstar_ok : ∀ u ∈ Ustar, u.length = Leff x ∧ u ∉ ruledOut ∧ modeOk mode u = true := by
          intro u hu
          simp only [Ustar, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hu
          refine ⟨hLeffB ▸ hu.2.1, fun hro => (hR_nO u hro).2 hu.2.2, hmode_O u hu.2.1 hu.2.2⟩
        have hpar_mem : (par, []) ∈ rackoffLang nc := by
          refine ⟨encodeRackoffCand (T x) (Leff x) Ustar w', ?_, ?_⟩
          · rw [length_encodeRackoffCand (fun u hu => (hUstar_ok u hu).1), hw'len]
            rfl
          · have htake : ([] ++ encodeRackoffCand (T x) (Leff x) Ustar w').take
                (rackoffKlen nc par) = encodeRackoffCand (T x) (Leff x) Ustar w' := by
              rw [List.nil_append, List.take_of_length_le]
              rw [length_encodeRackoffCand (fun u hu => (hUstar_ok u hu).1), hw'len]
              rfl
            have hdec := decodeRackoffCand_encodeRackoffCand (w := w') hUstar_len hUstar_ok
            rw [rackoffPred_eq]
            dsimp only [par]
            rw [htake, hdec]
            simp only [List.length_nil, Nat.zero_le, decide_true, Bool.true_and,
              Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨hw'len, ?_⟩
            have hrun : runOracleMachine (hybridOracle oddPSPACE (Leff x) smallO (found ++ Ustar))
                machine (nc.stepBound x.length) (encPair encBits encBits (x, w')) =
                runOracleMachine O machine (nc.stepBound x.length)
                  (encPair encBits encBits (x, w')) := by
              symm
              apply runOracleMachine_congr_queries
              intro q hq
              have hqmem : q ∈ nc.queries O x w' := by
                rw [NPCandidate.queries_eq, OracleCandidate.queries_eq]
                rw [nc.clock_pair_eq hw'len]
                exact hq
              have hqlt : q.length < T x :=
                lt_of_lt_of_le (nc.length_lt_of_mem_queries hw'len hqmem) hstep_le_T
              simp only [mem_hybridOracle_iff]
              split_ifs with hodd hlt heq
              · exact hO_odd q hodd
              · exact (hsmall_lt_Leff q (by omega) hlt).symm
              · rw [hLeffB] at heq
                constructor
                · intro hqO
                  exact List.mem_append_right _ (List.mem_filter.mpr ⟨hqmem, by simp [heq, hqO]⟩)
                · intro hmem
                  rcases List.mem_append.mp hmem with hf | hu
                  · exact (hF_O q hf).2
                  · exact (by simpa [Ustar] using hu : q ∈ nc.queries O x w' ∧
                      q.length = tower mstar ∧ q ∈ O).2.2
              · have hgt : Leff x < q.length := by omega
                exact ⟨fun hqO => absurd hqO (hO_gt_Leff q (by omega) hgt hqlt), False.elim⟩
            rw [hrun]
            rw [OracleCandidate.eval_eq] at hw'acc
            rw [nc.clock_pair_eq hw'len] at hw'acc
            exact hw'acc
        obtain ⟨hzLen, hzPred⟩ := rackoffPfxSearch_spec hgPSPACE_O par hpar_mem
        set z_r : List Bool := OracleComp.interpret (m := Id) (languageOracle O) (pfxSearch par)
        set uw_r := decodeRackoffCand (T x) (Leff x) mode ruledOut z_r
        set U_r := uw_r.1
        set w_r := uw_r.2
        set Hsim := hybridOracle oddPSPACE (Leff x) smallO (found ++ U_r)
        have htake_r : (z_r ++ []).take (rackoffKlen nc par) = z_r := by simp [hzLen]
        simp only [rackoffPred_eq, Bool.and_eq_true, decide_eq_true_eq] at hzPred
        rw [htake_r] at hzPred
        have hwr_len : w_r.length = W x := hzPred.1.2
        have hwr_Hsim : nc.accepts Hsim x w_r := by
          refine ⟨hwr_len, ?_⟩
          rw [OracleCandidate.eval_eq]
          rw [nc.clock_pair_eq hwr_len]
          exact hzPred.2
        have hwr_notO : ¬nc.accepts O x w_r := by
          intro haccO
          have hrealAcc : (decide (w_r.length = rackoffW nc x) &&
              decide (nc.1.2.2.1.replayOutput (encPair encBits encBits (x, w_r))
                (nc.1.2.2.1.oracleReplies (fun q => decide (q ∈ O)) (nc.stepBound x.length)
                  (encPair encBits encBits (x, w_r))) = [true])) = true := by
            rw [← runOracleMachine_eq_replayOutput]
            have h2 : runOracleMachine O machine (nc.stepBound x.length)
                (encPair encBits encBits (x, w_r)) = [true] := by
              have hacc2 := haccO.2
              rw [OracleCandidate.eval_eq] at hacc2
              rw [nc.clock_pair_eq haccO.1] at hacc2
              exact hacc2
            exact Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true hwr_len, decide_eq_true h2⟩
          have hz_eq : OracleComp.interpret (m := Id) (languageOracle O)
              (rackoffPfxSearch nc gPSPACE ((x, (Leff x, mode)), (smallO, (found, ruledOut)))) =
              z_r := rfl
          have huw_eq : decodeRackoffCand (rackoffT nc x) (Leff x) mode ruledOut z_r = uw_r := rfl
          have hw_eq : uw_r.2 = w_r := rfl
          have hst1_true : (stSeq (r + 1)).1 = true := by
            rw [show stSeq (r + 1) = stepO (stSeq r) from Function.iterate_succ_apply' stepO r _]
            generalize hst_def : stSeq r = st_r
            have hfr' : st_r.1 = false := hst_def ▸ hfr
            have hfound' : st_r.2.1 = found := hst_def ▸ rfl
            have hruled' : st_r.2.2 = ruledOut := hst_def ▸ rfl
            dsimp only [stepO, rStep]; rw [rackoffStep_eq]
            simp only [hfr', Bool.false_eq_true, ↓reduceIte, hfound', hruled',
              OracleComp.interpret_bind, id_bind_eq, hz_eq]
            rw [rackoffStepQuery_eq]
            simp only [hfound', hruled', huw_eq, hw_eq, OracleComp.interpret_bind, id_bind_eq,
              interpret_oracleTranscript, hrealAcc, ↓reduceIte, OracleComp.interpret_pure,
              id_pure_eq]
          rw [hfr1] at hst1_true
          exact Bool.false_ne_true hst1_true
        have hwr_ne : w_r ≠ w' := fun heq => hwr_notO (heq ▸ ⟨hw'len, hw'acc⟩)
        have hhyb_O_eq : OracleComp.interpret (m := Id) (languageOracle O)
            (hybridTranscript machine ((encPair encBits encBits (x, w_r), Leff x),
              (smallO, found ++ U_r)) (nc.stepBound x.length)) =
            machine.oracleReplies (fun q => decide (q ∈ Hsim)) (nc.stepBound x.length)
              (encPair encBits encBits (x, w_r)) := by
          rw [interpret_hybridTranscript_congr_odd machine hO_odd, interpret_hybridTranscript]
        set Q_r : List (List Bool) :=
          (nc.queries Hsim x w_r).filter fun q => decide (q.length = tower mstar)
        have hQr_eq : ((replayQueries nc.1.2.2.1 (encPair encBits encBits (x, w_r))
            (OracleComp.interpret (m := Id) (languageOracle O)
              (hybridTranscript nc.1.2.2.1 ((encPair encBits encBits (x, w_r), Leff x),
                (smallO, found ++ U_r)) (nc.stepBound x.length)))).take (rackoffT nc x)).filter
            (fun q => decide (q.length = Leff x)) = Q_r := by
          rw [hhyb_O_eq]
          have hlen : (replayQueries machine (encPair encBits encBits (x, w_r))
              (machine.oracleReplies (fun q => decide (q ∈ Hsim)) (nc.stepBound x.length)
                (encPair encBits encBits (x, w_r)))).length ≤ T x :=
            (length_replayQueries_le _ _ _).trans <| by
              rw [MultiTapePTM.length_oracleReplies]; exact hstep_le_T
          rw [List.take_of_length_le hlen]
          dsimp only [Q_r]; simp only [NPCandidate.queries_eq, OracleCandidate.queries_eq,
            oracleQueries_eq]
          rw [nc.clock_pair_eq hwr_len, hLeffB]
        have hQr_in_next : ∀ q ∈ Q_r, q ∈ (stSeq (r + 1)).2.1 ∨ q ∈ (stSeq (r + 1)).2.2 := by
          intro q hq
          have hrealAccF : (decide (w_r.length = rackoffW nc x) &&
              decide (nc.1.2.2.1.replayOutput (encPair encBits encBits (x, w_r))
                (nc.1.2.2.1.oracleReplies (fun q => decide (q ∈ O)) (nc.stepBound x.length)
                  (encPair encBits encBits (x, w_r))) = [true])) = false := by
            by_contra hne
            have ht := Bool.eq_true_of_not_eq_false hne
            simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
            apply hwr_notO
            refine ⟨ht.1, ?_⟩
            rw [OracleCandidate.eval_eq]
            rw [nc.clock_pair_eq ht.1, runOracleMachine_eq_replayOutput]
            exact ht.2
          have hz_eq : OracleComp.interpret (m := Id) (languageOracle O)
              (rackoffPfxSearch nc gPSPACE ((x, (Leff x, mode)), (smallO, (found, ruledOut)))) =
              z_r := rfl
          have huw_eq : decodeRackoffCand (rackoffT nc x) (Leff x) mode ruledOut z_r = uw_r := rfl
          have hU_eq : uw_r.1 = U_r := rfl
          have hw_eq : uw_r.2 = w_r := rfl
          have hst1_eq : stSeq (r + 1) = (false,
              (found ++
                 extractFound (Q_r.zip (Q_r.map fun w => if w ∈ O then [true] else [false])),
               ruledOut ++
                 extractRuled (Q_r.zip (Q_r.map fun w => if w ∈ O then [true] else [false])))) := by
            rw [show stSeq (r + 1) = stepO (stSeq r) from Function.iterate_succ_apply' stepO r _]
            generalize hst_def : stSeq r = st_r
            have hfr' : st_r.1 = false := hst_def ▸ hfr
            have hfound' : st_r.2.1 = found := hst_def ▸ rfl
            have hruled' : st_r.2.2 = ruledOut := hst_def ▸ rfl
            dsimp only [stepO, rStep]; rw [rackoffStep_eq]
            simp only [hfr', Bool.false_eq_true, ↓reduceIte, hfound', hruled',
              OracleComp.interpret_bind, id_bind_eq, hz_eq]
            rw [rackoffStepQuery_eq]
            simp only [hfound', hruled', huw_eq, hU_eq, hw_eq, OracleComp.interpret_bind,
              id_bind_eq, interpret_oracleTranscript, hrealAccF, Bool.false_eq_true, ↓reduceIte,
              OracleComp.interpret_pure, id_pure_eq, hQr_eq, interpret_mapM_query_take]
          rw [hst1_eq]
          by_cases hqO : q ∈ O
          · left; exact List.mem_append_right _ ((mem_extractFound_zip_iff Q_r q).mpr ⟨hq, hqO⟩)
          · right; exact List.mem_append_right _ ((mem_extractRuled_zip_iff Q_r q).mpr ⟨hq, hqO⟩)
        by_contra hNoFresh
        push Not at hNoFresh
        have hDisj : ∀ q ∈ nc.queries O x w', q ∈ Q_r → q ∈ found ∨ q ∈ ruledOut := by
          intro q hq1 hq2
          by_contra hneither
          push Not at hneither
          have hnext := hQr_in_next q hq2
          exact hNoFresh q hq1 hneither.1 hneither.2 |> fun ⟨h1, h2⟩ => hnext.elim h1 h2
        have hForbidCard : (nc.queries O x w' ++ nc.queries Hsim x w_r).length <
            2 ^ (tower mstar - 1) := by
          have h1 := (nc.length_queries_le O hw'len).trans hstep_le_T
          have h2 := (nc.length_queries_le Hsim hwr_len).trans hstep_le_T
          have hpow : 2 ^ (tower mstar) = 2 * 2 ^ (tower mstar - 1) := by
            conv_lhs =>
              rw [show tower mstar = (tower mstar - 1) + 1 by omega, pow_succ, Nat.mul_comm]
          rw [List.length_append]
          omega
        let freshBit : Bool := if mode = 1 then true else false
        obtain ⟨uFresh, huFreshLen, huFreshHead, huFreshNot⟩ :=
          exists_word_with_head_notMem freshBit (tower mstar) (by omega)
            (nc.queries O x w' ++ nc.queries Hsim x w_r) hForbidCard
        have huFreshNot1 : uFresh ∉ nc.queries O x w' :=
          fun h => huFreshNot (List.mem_append_left _ h)
        have huFreshNot2 : uFresh ∉ nc.queries Hsim x w_r :=
          fun h => huFreshNot (List.mem_append_right _ h)
        let midPred : List Bool → Prop := fun q =>
          (if q ∈ Q_r then q ∈ found ++ U_r else q ∈ O) ∨ (mode ≠ 2 ∧ q = uFresh)
        let D_r : Set (List Bool) := {q |
          if q.length % 2 = 1 then q ∈ oddPSPACE
          else if q.length < tower mstar then q ∈ O
          else if q.length = tower mstar then midPred q
          else (∃ k0, q.length = tower k0) ∧ q = List.replicate q.length false}
        have hDr_valid : UniformOrUnrestricted O bound₀ D_r := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro w hw; simp [D_r, hw]
          · intro w hw hweven
            simp only [D_r, Set.mem_ofPred_eq] at hw
            have hnotOdd : ¬w.length % 2 = 1 := by omega
            simp only [hnotOdd, ↓reduceIte] at hw
            split_ifs at hw with hlt heq
            · exact hO_even w hw hweven
            · exact ⟨mstar, heq⟩
            · exact hw.1
          · intro w hwlt
            by_cases hodd : w.length % 2 = 1
            · simp only [D_r, Set.mem_ofPred_eq, hodd, ↓reduceIte]
              exact (hO_odd w hodd).symm
            · have hltm : w.length < tower mstar := lt_of_lt_of_le hwlt hbound0_le
              simp only [D_r, Set.mem_ofPred_eq, hodd, hltm, ↓reduceIte]
          · intro m0 hm0 hOex hOunif
            have hnotOdd : ¬(tower m0) % 2 = 1 := by have := even_tower m0; omega
            rcases lt_trichotomy m0 mstar with hlt | hm0_eq | hgt
            · have hlt' : tower m0 < tower mstar := tower_strictMono hlt
              obtain ⟨w0, hw0O, hw0Len⟩ := hOex
              refine ⟨⟨w0, ?_, hw0Len⟩, ?_⟩
              · simp only [D_r, Set.mem_ofPred_eq, hw0Len, hnotOdd, hlt', ↓reduceIte]
                exact hw0O
              · intro u v hu hv huD hvD
                simp only [D_r, Set.mem_ofPred_eq, hu, hnotOdd, hlt', ↓reduceIte] at huD
                simp only [D_r, Set.mem_ofPred_eq, hv, hnotOdd, hlt', ↓reduceIte] at hvD
                exact hOunif u v hu hv huD hvD
            · rw [hm0_eq] at hOunif ⊢
              have hnotOdd' : ¬(tower mstar) % 2 = 1 := by have := even_tower mstar; omega
              have hmode_ne2 : mode ≠ 2 := by
                intro h2
                have hnot0 : ¬∀ u, u.length = tower mstar → u ∈ O → u.head? = some false := by
                  intro h0
                  have hm0' : mode = 0 := ite_eq_left_iff.mpr fun hn => absurd h0 hn
                  omega
                have hnot1 : ¬∀ u, u.length = tower mstar → u ∈ O → u.head? = some true := by
                  intro h1
                  have hm1' : mode = 1 := by
                    dsimp only [mode]
                    rw [ite_eq_right_iff.mpr fun h => absurd h hnot0]
                    exact ite_eq_left_iff.mpr fun hn => absurd h1 hn
                  omega
                push Not at hnot0 hnot1
                obtain ⟨u0, hu0Len, hu0O, hu0h⟩ := hnot0
                obtain ⟨u1, hu1Len, hu1O, hu1h⟩ := hnot1
                have heq := hOunif u0 u1 hu0Len hu1Len hu0O hu1O
                cases u0 with
                | nil => simp at hu0Len; omega
                | cons b0 t0 =>
                  cases u1 with
                  | nil => simp at hu1Len; omega
                  | cons b1 t1 =>
                    cases b0 <;> cases b1 <;>
                      simp only [List.head?_cons, Option.some.injEq] at hu0h hu1h heq
                    · exact hu0h rfl
                    · exact Bool.false_ne_true heq
                    · exact Bool.false_ne_true heq.symm
                    · exact hu1h rfl
              have hmode_head : ∀ u, u.length = tower mstar → modeOk mode u = true →
                  u.head? = some freshBit := by
                intro u huLen huOk
                cases u with
                | nil => simp at huLen; omega
                | cons b t =>
                  rcases hmode_lt3 with hm0' | hm1' | hm2'
                  · simp [modeOk_eq, hm0'] at huOk
                    simp [freshBit, hm0', huOk]
                  · simp [modeOk_eq, hm1'] at huOk
                    simp [freshBit, hm1', huOk]
                  · exact absurd hm2' hmode_ne2
              refine ⟨⟨uFresh, ?_, huFreshLen⟩, ?_⟩
              · simp only [D_r, Set.mem_ofPred_eq, huFreshLen, hnotOdd', lt_irrefl, ↓reduceIte,
                  midPred]
                exact Or.inr ⟨hmode_ne2, trivial⟩
              · have hD_head : ∀ u, u.length = tower mstar → u ∈ D_r →
                    u.head? = some freshBit := by
                  intro u huLen huD
                  simp only [D_r, Set.mem_ofPred_eq, huLen, hnotOdd', lt_irrefl, ↓reduceIte,
                    midPred] at huD
                  rcases huD with hmain | ⟨-, rfl⟩
                  · split_ifs at hmain with hqQ
                    · rcases List.mem_append.mp hmain with hf | huU
                      · exact hmode_head u huLen (hmode_O u huLen (hF_O u hf).2)
                      · exact hmode_head u huLen (mem_decodeRackoffCand_fst huU).2.2
                    · exact hmode_head u huLen (hmode_O u huLen hmain)
                  · exact huFreshHead
                intro u v hu hv huD hvD
                rw [hD_head u hu huD, hD_head v hv hvD]
            · refine ⟨⟨List.replicate (tower m0) false, ?_, List.length_replicate⟩, ?_⟩
              · have hgt' : tower mstar < tower m0 := tower_strictMono hgt
                have hnotLt : ¬tower m0 < tower mstar := by omega
                have hnotEq : ¬tower m0 = tower mstar := by omega
                simp only [D_r, Set.mem_ofPred_eq, List.length_replicate, hnotOdd, hnotLt, hnotEq,
                  ↓reduceIte]
                exact ⟨⟨m0, rfl⟩, trivial⟩
              · intro u v hu hv huD hvD
                have hgt' : tower mstar < tower m0 := tower_strictMono hgt
                have huEq : u = List.replicate (tower m0) false := by
                  simp only [D_r, Set.mem_ofPred_eq, hu, hnotOdd,
                    show ¬tower m0 < tower mstar by omega, show ¬tower m0 = tower mstar by omega,
                    ↓reduceIte] at huD
                  exact huD.2
                have hvEq : v = List.replicate (tower m0) false := by
                  simp only [D_r, Set.mem_ofPred_eq, hv, hnotOdd,
                    show ¬tower m0 < tower mstar by omega, show ¬tower m0 = tower mstar by omega,
                    ↓reduceIte] at hvD
                  exact hvD.2
                rw [huEq, hvEq]
        have hacc1 : nc.accepts D_r x w' := by
          rw [← nc.accepts_congr_queries (O := O) (O' := D_r)]
          · exact ⟨hw'len, hw'acc⟩
          · intro q hq
            have hqlt : q.length < T x :=
              lt_of_lt_of_le (nc.length_lt_of_mem_queries hw'len hq) hstep_le_T
            simp only [D_r, Set.mem_ofPred_eq]
            split_ifs with hodd hlt heq
            · exact hO_odd q hodd
            · rfl
            · dsimp only [midPred]
              have hqne : q ≠ uFresh := fun h => huFreshNot1 (h ▸ hq)
              simp only [hqne, and_false, or_false]
              split_ifs with hqQ
              · rcases hDisj q hq hqQ with hf | hro
                · exact iff_of_true (hF_O q hf).2 (List.mem_append_left _ hf)
                · refine iff_of_false (hR_nO q hro).2 ?_
                  intro hmem
                  rcases List.mem_append.mp hmem with hf | hu
                  · exact (hR_nO q hro).2 (hF_O q hf).2
                  · exact (mem_decodeRackoffCand_fst hu).2.1 hro
              · rfl
            · have hgt : Leff x < q.length := by omega
              refine iff_of_false (hO_gt_Leff q (by omega) hgt hqlt) ?_
              rintro ⟨⟨k0, hk0⟩, -⟩
              have hmk : mstar < k0 := by
                by_contra hle
                have := tower_strictMono.monotone (show k0 ≤ mstar by omega)
                omega
              have := tower_strictMono.monotone (show mstar + 1 ≤ k0 by omega)
              omega
        have hacc2 : nc.accepts D_r x w_r := by
          rw [← nc.accepts_congr_queries (O := Hsim) (O' := D_r)]
          · exact hwr_Hsim
          · intro q hq
            have hqlt : q.length < T x :=
              lt_of_lt_of_le (nc.length_lt_of_mem_queries hwr_len hq) hstep_le_T
            simp only [Hsim, mem_hybridOracle_iff, D_r, Set.mem_ofPred_eq, hLeffB]
            split_ifs with hodd hlt heq
            · rfl
            · exact hsmall_lt_Leff q (by omega) (by omega)
            · dsimp only [midPred]
              have hqQ : q ∈ Q_r := List.mem_filter.mpr ⟨hq, by simp [heq]⟩
              have hqne : q ≠ uFresh := fun h => huFreshNot2 (h ▸ hq)
              simp only [hqQ, hqne, ↓reduceIte, and_false, or_false]
            · constructor
              · exact False.elim
              · rintro ⟨⟨k0, hk0⟩, -⟩
                have hmk : mstar < k0 := by
                  by_contra hle
                  have := tower_strictMono.monotone (show k0 ≤ mstar by omega)
                  omega
                have := tower_strictMono.monotone (show mstar + 1 ≤ k0 by omega)
                omega
        exact hwr_ne (huniq D_r hDr_valid x w_r w' hacc2 hacc1)
      choose qSeq hqMem hqNotF hqNotR hqInNext using hDiscover
      have hinj : Function.Injective (fun i : Fin (T x + 1) => qSeq i.1 i.2) := by
        intro i j hij
        dsimp only at hij
        by_contra hne
        have hlt_or : i.1 < j.1 ∨ j.1 < i.1 := by
          have : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
          omega
        rcases hlt_or with hlt | hlt
        · have hle : i.1 + 1 ≤ j.1 := by omega
          rcases hqInNext i.1 i.2 with hf | hr
          · exact hqNotF j.1 j.2 (hij ▸ (hMono _ _ hle).1 _ hf)
          · exact hqNotR j.1 j.2 (hij ▸ (hMono _ _ hle).2 _ hr)
        · have hle : j.1 + 1 ≤ i.1 := by omega
          rcases hqInNext j.1 j.2 with hf | hr
          · exact hqNotF i.1 i.2 (hij.symm ▸ (hMono _ _ hle).1 _ hf)
          · exact hqNotR i.1 i.2 (hij.symm ▸ (hMono _ _ hle).2 _ hr)
      have hcard : T x + 1 ≤ (nc.queries O x w').toFinset.card := by
        have hsub : Finset.image (fun i : Fin (T x + 1) => qSeq i.1 i.2) Finset.univ ⊆
            (nc.queries O x w').toFinset := by
          intro q hq
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq
          exact List.mem_toFinset.mpr (hqMem i.1 i.2)
        calc T x + 1 = Fintype.card (Fin (T x + 1)) := by simp
          _ = (Finset.image (fun i : Fin (T x + 1) => qSeq i.1 i.2) Finset.univ).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
          _ ≤ (nc.queries O x w').toFinset.card := Finset.card_le_card hsub
      have hle_len : (nc.queries O x w').toFinset.card ≤ T x :=
        (List.toFinset_card_le _).trans ((nc.length_queries_le O hw'len).trans hstep_le_T)
      omega
  · intro h
    simp only [Bool.or_eq_true] at h
    rcases h with (h0 | h1) | h2
    · exact hrun_sound 0 h0
    · exact hrun_sound 1 h1
    · exact hrun_sound 2 h2

end Papers.lipics_stacs_2020_9
