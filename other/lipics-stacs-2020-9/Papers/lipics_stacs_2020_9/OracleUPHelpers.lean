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
public import CslibFrontier.Computability.Complexity.Classes.Ladner.Basic
public import CslibFrontier.Computability.Complexity.Classes.Oracle.TQBF
public import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Complexity.Classes.Oracle.Space
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.ListOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Oracle

/-!
# Oracle Helpers for Rackoff's Algorithm and Theorem 11

Provides the `PSPACE`-base oracle (`oddPSPACE`), polynomial-time tower and track arithmetic
(`pow2Capped`, `towerCapped`, `largestTowerLe`, `isTowerOnTrack`), hybrid oracle simulation
(`hybridTranscript`, `oracleTranscript`), candidate decoding (`decodeRackoffCand`), and
`Ladner.word` polynomial-time computability.
-/

public section

namespace Papers.lipics_stacs_2020_9

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapePTM Probability

/-! ### Odd-length `PSPACE`-complete base oracle -/

/-- `PSPACE`-complete language supported exclusively on odd-length binary words. -/
@[expose] def oddPSPACE : Set (List Bool) :=
  frame '' (encQBF '' TQBF)

theorem odd_length_of_mem_oddPSPACE {w : List Bool} (hw : w ∈ oddPSPACE) :
    w.length % 2 = 1 := by
  obtain ⟨u, _, rfl⟩ := hw
  rw [length_frame]
  omega

theorem oddPSPACE_mem_PSPACE : oddPSPACE ∈ PSPACE encBits := by
  have h1 : {w : List Bool | unframe w ∈ encQBF '' TQBF} ∈ PSPACE encBits := by
    have hred : PolyTimeReducible encBits encBits
        {w : List Bool | unframe w ∈ encQBF '' TQBF} (encQBF '' TQBF) :=
      ⟨unframe, ComputableInPolyTime.unframe, fun _ => Iff.rfl⟩
    exact hred.mem_PSPACE image_TQBF_pspaceComplete.1
  have h2 : {w : List Bool | frame (unframe w) = w} ∈ PSPACE encBits := by
    apply P_subset_PSPACE
    refine ⟨fun w => decide (frame (unframe w) = w),
      ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.frame.comp ComputableInPolyTime.unframe) .id',
      fun w => by simp⟩
  have heq : oddPSPACE = {w : List Bool | frame (unframe w) = w} ∩
      {w : List Bool | unframe w ∈ encQBF '' TQBF} := by
    ext w
    simp only [oddPSPACE, Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨by simp, by simpa using hu⟩
    · rintro ⟨hfr, hu⟩
      exact ⟨unframe w, hu, hfr⟩
  rw [heq]
  exact inter_mem_PSPACE h2 h1

/-- Any `PSPACE` language reduces in plain polynomial time to `oddPSPACE`, hence is decided by a
single odd-length query to any oracle `O` agreeing with `oddPSPACE` on odd lengths. -/
theorem exists_oddPSPACE_reduction {α : Type} {enc : α ↪ List Bool} {L : Set α}
    (hL : L ∈ PSPACE enc) :
    ∃ g : α → List Bool, ComputableInPolyTime g enc encBits ∧
      (∀ a, (g a).length % 2 = 1) ∧
      ∀ a, a ∈ L ↔ g a ∈ oddPSPACE := by
  obtain ⟨f, hf, hred⟩ := image_TQBF_pspaceComplete.2 enc L hL
  refine ⟨fun a => frame (f a), ComputableInPolyTime.frame.comp hf,
    fun a => by rw [length_frame]; omega, fun a => ?_⟩
  rw [hred a]
  exact ⟨fun h => ⟨f a, h, rfl⟩, fun ⟨u, hu, hEq⟩ => frame_injective hEq ▸ hu⟩

/-! ### Capped power-of-2 and tower computation in polynomial time -/

/-- `pow2Capped cap k = min (2 ^ k) cap`, computed by `k` bounded doublings. -/
@[expose] def pow2Capped (cap k : ℕ) : ℕ :=
  (fun x => min (2 * x) cap)^[k] (min 1 cap)

theorem pow2Capped_eq (cap k : ℕ) : pow2Capped cap k = min (2 ^ k) cap := by
  induction k with
  | zero => simp [pow2Capped]
  | succ k ih =>
    unfold pow2Capped at ih ⊢
    rw [Function.iterate_succ_apply', ih, pow_succ, Nat.mul_comm]
    omega

/-- One capped tower step `v ↦ min (2 ^ (2 ^ v)) cap`. -/
@[expose] def towerCappedStep (cap v : ℕ) : ℕ :=
  pow2Capped cap (pow2Capped cap v)

theorem towerCappedStep_eq {cap v : ℕ} :
    towerCappedStep cap v = min (2 ^ (2 ^ v)) cap := by
  unfold towerCappedStep
  rw [pow2Capped_eq, pow2Capped_eq]
  by_cases h : 2 ^ v ≤ cap
  · rw [min_eq_left h]
  · rw [min_eq_right (Nat.le_of_not_le h)]
    have h1 : cap ≤ 2 ^ cap := (Nat.lt_two_pow_self).le
    have h2 : cap ≤ 2 ^ (2 ^ v) := h1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [min_eq_right h1, min_eq_right h2]

/-- `towerCapped cap m = min (tower m) cap`. -/
@[expose] def towerCapped (cap m : ℕ) : ℕ :=
  (towerCappedStep cap)^[m] (min 2 cap)

theorem towerCapped_eq (cap m : ℕ) : towerCapped cap m = min (tower m) cap := by
  induction m with
  | zero => simp [towerCapped, tower_zero]
  | succ m ih =>
    unfold towerCapped at ih ⊢
    rw [Function.iterate_succ_apply', ih, towerCappedStep_eq]
    simp only [tower_succ]
    by_cases h : tower m ≤ cap
    · rw [min_eq_left h]
    · rw [min_eq_right (Nat.le_of_not_le h)]
      have h1 : cap ≤ 2 ^ (2 ^ cap) :=
        Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)
      have h2 : cap ≤ 2 ^ (2 ^ tower m) :=
        h1.trans (Nat.pow_le_pow_right (by norm_num)
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_le h)))
      rw [min_eq_right h1, min_eq_right h2]

theorem computableInPolyTime_pow2Capped :
    ComputableInPolyTime (fun p : ℕ × ℕ => pow2Capped p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => min (2 * p.2) p.1)
      (encPair encUnary encUnary) encUnary := by
    have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.2)
        (encPair encUnary encUnary) encUnary :=
      (ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const 2).prod (.snd encUnary encUnary)))
    exact ComputableInPolyTime.unary_min.comp (h2.prod (.fst encUnary encUnary))
  exact (ComputableInPolyTime.iterateWith_spec
    (par := Prod.fst) (count := Prod.snd) (init := fun p : ℕ × ℕ => min 1 p.1)
    (step := fun cap x => min (2 * x) cap)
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

theorem computableInPolyTime_towerCappedStep :
    ComputableInPolyTime (fun p : ℕ × ℕ => towerCappedStep p.1 p.2)
      (encPair encUnary encUnary) encUnary :=
  computableInPolyTime_pow2Capped.comp
    ((ComputableInPolyTime.fst encUnary encUnary).prod computableInPolyTime_pow2Capped)

theorem computableInPolyTime_towerCapped :
    ComputableInPolyTime (fun p : ℕ × ℕ => towerCapped p.1 p.2)
      (encPair encUnary encUnary) encUnary :=
  (ComputableInPolyTime.iterateWith_spec
    (par := Prod.fst) (count := Prod.snd) (init := fun p : ℕ × ℕ => min 2 p.1)
    (step := towerCappedStep)
    (.fst encUnary encUnary) (.snd encUnary encUnary)
    (ComputableInPolyTime.unary_min.comp
      ((ComputableInPolyTime.const 2).prod (.fst encUnary encUnary)))
    computableInPolyTime_towerCappedStep
    (fun p _ x => x ≤ p.1)
    (fun _ => min_le_right _ _)
    (fun p _ x _ _ => by rw [towerCappedStep_eq]; exact min_le_right _ _)
    (size := fun p => p.1)
    (PolyBounded.of_forall_le 1 1 fun p => by
      simp only [length_encPair, encUnary_apply, List.length_replicate, Nat.one_mul, pow_one]
      omega)
    (fun p _ x _ hinv => by simpa [encUnary_apply] using hinv)).1

/-- Decide in polynomial time (in unary `n`) whether `n = tower m` for some `m` on track `t`
(i.e. `(Nat.unpair m).1 = t`) with `b0 ≤ n`. -/
@[expose] def isTowerOnTrack (t b0 n : ℕ) : Bool :=
  decide (b0 ≤ n) &&
    (List.range n).any fun m =>
      decide (towerCapped (n + 1) m = n) &&
        (List.range (n + 1)).any fun k => decide (Nat.pair t k = m)

theorem isTowerOnTrack_eq_true_iff (t b0 n : ℕ) :
    isTowerOnTrack t b0 n = true ↔
      ∃ m, b0 ≤ tower m ∧ tower m = n ∧ (Nat.unpair m).1 = t := by
  simp only [isTowerOnTrack, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range, towerCapped_eq]
  constructor
  · rintro ⟨hb0, m, _, hmin, k, _, hpair⟩
    have hm : tower m = n := by omega
    refine ⟨m, hm ▸ hb0, hm, ?_⟩
    rw [← hpair, Nat.unpair_pair]
  · rintro ⟨m, hb0, rfl, ht⟩
    refine ⟨hb0, m, lt_tower m, by omega, (Nat.unpair m).2, ?_, ?_⟩
    · have h2 : (Nat.unpair m).2 ≤ m := Nat.unpair_right_le m
      have h3 := lt_tower m
      omega
    · rw [← ht, Nat.pair_unpair]

theorem computableInPolyTime_isTowerOnTrack (t b0 : ℕ) :
    ComputableInPolyTime (isTowerOnTrack t b0) encUnary encBool := by
  have hb0 : ComputableInPolyTime (fun n : ℕ => decide (b0 ≤ n)) encUnary encBool :=
    ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const b0).prod .id')
  let inner : ℕ × ℕ → ℕ → Bool := fun nm k => decide (Nat.pair t k = nm.2)
  have hinner : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => inner p.1 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encBool :=
    ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.unary_pair.comp ((ComputableInPolyTime.const t).prod (.snd _ _)))
      ((ComputableInPolyTime.snd encUnary encUnary).comp (.fst _ _))
  let outer : ℕ → ℕ → Bool := fun n m =>
    decide (towerCapped (n + 1) m = n) && (List.range (n + 1)).any (inner (n, m))
  have houter : ComputableInPolyTime (fun p : ℕ × ℕ => outer p.1 p.2)
      (encPair encUnary encUnary) encBool := by
    have htc : ComputableInPolyTime (fun p : ℕ × ℕ => decide (towerCapped (p.1 + 1) p.2 = p.1))
        (encPair encUnary encUnary) encBool :=
      ComputableInPolyTime.decide_eq'
        (computableInPolyTime_towerCapped.comp
          ((ComputableInPolyTime.unary_add.comp
            ((ComputableInPolyTime.fst encUnary encUnary).prod (.const 1))).prod
              (.snd encUnary encUnary)))
        (.fst encUnary encUnary)
    have hr2 : ComputableInPolyTime (fun p : ℕ × ℕ => List.range (p.1 + 1))
        (encPair encUnary encUnary) (encList encUnary) :=
      ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.fst encUnary encUnary).prod (.const 1)))
    have hany2 := ComputableInPolyTime.anyWithInput (test := inner) hr2 hinner
    exact (ComputableInPolyTime.bool_and.comp (htc.prod hany2)).of_enc_eq fun _ => rfl
  have hr1 : ComputableInPolyTime List.range encUnary (encList encUnary) :=
    ComputableInPolyTime.range
  have hany1 := ComputableInPolyTime.anyWithInput (test := outer) hr1 houter
  exact (ComputableInPolyTime.bool_and.comp (hb0.prod hany1)).of_enc_eq fun _ => rfl

/-- Largest tower value `tower m ≤ T` (for `T ≥ 2`), computed in polynomial time in unary `T`. -/
@[expose] def largestTowerLe (T : ℕ) : ℕ :=
  (List.range (T + 1)).foldl
    (fun acc m => let v := towerCapped (T + 1) m; if v ≤ T then max acc v else acc) 0

theorem largestTowerLe_spec {T : ℕ} (hT : 2 ≤ T) :
    ∃ m, largestTowerLe T = tower m ∧ tower m ≤ T ∧ T < tower (m + 1) ∧
      ∀ k < m, 2 ^ (tower k + 1) ≤ 2 * T := by
  obtain ⟨m, hmle, hmgt, hk⟩ := exists_largest_tower_le hT
  refine ⟨m, ?_, hmle, hmgt, hk⟩
  have hfold : ∀ (l : List ℕ) (acc : ℕ),
      acc ≤ tower m →
      (∀ j ∈ l, tower j ≤ T → tower j ≤ tower m) →
      (acc = tower m ∨ m ∈ l) →
      l.foldl (fun a j => let v := towerCapped (T + 1) j; if v ≤ T then max a v else a) acc =
        tower m := by
    intro l
    induction l with
    | nil =>
      intro acc hle _ hor
      rcases hor with rfl | hmem
      · rfl
      · simp at hmem
    | cons a l ih =>
      intro acc hle hall hor
      rw [List.foldl_cons]
      have ha_eq : (let v := towerCapped (T + 1) a; if v ≤ T then max acc v else acc) =
          (if min (tower a) (T + 1) ≤ T then max acc (min (tower a) (T + 1)) else acc) := by
        simp [towerCapped_eq]
      rw [ha_eq]
      have ha_le : (if min (tower a) (T + 1) ≤ T then max acc (min (tower a) (T + 1)) else acc) ≤
          tower m := by
        split_ifs with hmin
        · have hta : tower a ≤ T := by omega
          have h1 : tower a ≤ tower m := hall a (List.mem_cons_self ..) hta
          exact max_le hle (by rw [min_eq_left (by omega)]; exact h1)
        · exact hle
      apply ih _ ha_le (fun j hj => hall j (List.mem_cons_of_mem _ hj))
      rcases hor with rfl | hmem
      · left
        split_ifs with hmin
        · have hta : tower a ≤ T := by omega
          have h1 : tower a ≤ tower m := hall a (List.mem_cons_self ..) hta
          rw [min_eq_left (by omega)]
          exact max_eq_left h1
        · rfl
      · rcases List.mem_cons.mp hmem with rfl | hl
        · left
          have h1 : min (tower m) (T + 1) = tower m := min_eq_left (by omega)
          rw [h1]
          simp [hmle, max_eq_right hle]
        · right; exact hl
  apply hfold (List.range (T + 1)) 0 (Nat.zero_le _)
  · intro j _ hj
    by_contra hgt
    have hmj : m + 1 ≤ j := by
      have : m < j := by
        by_contra hle
        exact hgt (tower_strictMono.monotone (by omega))
      omega
    have := tower_strictMono.monotone hmj
    omega
  · right
    rw [List.mem_range]
    have := lt_tower m
    omega

theorem computableInPolyTime_largestTowerLe :
    ComputableInPolyTime largestTowerLe encUnary encUnary := by
  let stepFn : ℕ → ℕ → ℕ → ℕ := fun T acc m =>
    let v := towerCapped (T + 1) m
    if v ≤ T then max acc v else acc
  have hstep : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
    have hT : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1)
        (encPair (encPair encUnary encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.fst _ _).comp (.fst _ _)
    have hacc : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2)
        (encPair (encPair encUnary encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd _ _).comp (.fst _ _)
    have hm : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.2)
        (encPair (encPair encUnary encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have hv : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => towerCapped (q.1.1 + 1) q.2)
        (encPair (encPair encUnary encUnary) encUnary) encUnary :=
      computableInPolyTime_towerCapped.comp
        ((ComputableInPolyTime.unary_add.comp (hT.prod (.const 1))).prod hm)
    have hcond : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => decide (towerCapped (q.1.1 + 1) q.2 ≤ q.1.1))
        (encPair (encPair encUnary encUnary) encUnary) encBool :=
      ComputableInPolyTime.unary_le.comp (hv.prod hT)
    have hmax : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => max q.1.2 (towerCapped (q.1.1 + 1) q.2))
        (encPair (encPair encUnary encUnary) encUnary) encUnary :=
      ComputableInPolyTime.unary_max.comp (hacc.prod hv)
    exact (ComputableInPolyTime.ite hcond hmax hacc).of_enc_eq fun q => by
      simp [stepFn]
  have hlist : ComputableInPolyTime (fun T : ℕ => List.range (T + 1)) encUnary (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add.comp (ComputableInPolyTime.id'.prod (.const 1)))
  have hfold := ComputableInPolyTime.foldlWith (encA := encUnary) (encB := encUnary)
    (encL := encList encUnary) (encP := encUnary) (par := id) (list := fun T => List.range (T + 1))
    (init := fun _ => 0) (step := stepFn) .id' hlist (.const 0) hstep
    (B := id) (PolyBounded.of_forall_le 1 1 fun T => by simp [encUnary_apply])
    (fun T i _ => by
      have hle : ∀ (l : List ℕ) (acc : ℕ), acc ≤ T → l.foldl (stepFn T) acc ≤ T := by
        intro l
        induction l with
        | nil => intro acc h; exact h
        | cons a l ih =>
          intro acc h
          apply ih
          dsimp only [stepFn]
          split_ifs with hv
          · exact max_le h hv
          · exact h
      simpa [encUnary_apply] using hle _ 0 (Nat.zero_le T))
  exact hfold.of_enc_eq fun _ => rfl

/-! ### Hybrid oracle replay and direct oracle execution -/

/-- The hybrid oracle agreeing with `base` on odd lengths, `small` on even lengths `< L`,
`mid` on even length `L`, and empty on even lengths `> L`. -/
@[expose] def hybridOracle (base : Set (List Bool)) (L : ℕ)
    (small mid : List (List Bool)) : Set (List Bool) :=
  {q | if q.length % 2 = 1 then q ∈ base
       else if q.length < L then q ∈ small
       else if q.length = L then q ∈ mid
       else False}

/-- Characterizing membership in `hybridOracle`. -/
theorem mem_hybridOracle_iff (base : Set (List Bool)) (L : ℕ)
    (small mid : List (List Bool)) (q : List Bool) :
    q ∈ hybridOracle base L small mid ↔
      (if q.length % 2 = 1 then q ∈ base
       else if q.length < L then q ∈ small
       else if q.length = L then q ∈ mid
       else False) := Iff.rfl

/-- One step of building the canonical reply transcript of `machine` against `hybridOracle`. -/
@[expose] def hybridStep {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (par : (List Bool × ℕ) × (List (List Bool) × List (List Bool)))
    (answers : List Bool) : WordQueryComp Unit (List Bool) :=
  let cfg := machine.replayConfig par.1.1 answers
  if (machine.pendingQuery cfg).isSome then
    let q := machine.pendingRequest cfg
    if q.length % 2 = 1 then
      (fun r => answers ++ [decide (r = [true])]) <$> (List.take 1 <$> OracleComp.query ((), q))
    else if q.length < par.1.2 then
      pure (answers ++ [decide (q ∈ par.2.1)])
    else if q.length = par.1.2 then
      pure (answers ++ [decide (q ∈ par.2.2)])
    else
      pure (answers ++ [false])
  else
    pure (answers ++ [false])

/-- Characterizing equation for `hybridStep`. -/
theorem hybridStep_eq {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (par : (List Bool × ℕ) × (List (List Bool) × List (List Bool))) (answers : List Bool) :
    hybridStep machine par answers =
      (let cfg := machine.replayConfig par.1.1 answers
       if (machine.pendingQuery cfg).isSome then
         let q := machine.pendingRequest cfg
         if q.length % 2 = 1 then
           (fun r => answers ++ [decide (r =
             [true])]) <$> (List.take 1 <$> OracleComp.query ((), q))
         else if q.length < par.1.2 then
           pure (answers ++ [decide (q ∈ par.2.1)])
         else if q.length = par.1.2 then
           pure (answers ++ [decide (q ∈ par.2.2)])
         else
           pure (answers ++ [false])
       else
         pure (answers ++ [false])) := rfl

/-- Build the `fuel`-step canonical reply transcript of `machine` against `hybridOracle`. -/
@[expose] def hybridTranscript {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (par : (List Bool × ℕ) × (List (List Bool) × List (List Bool))) (fuel : ℕ) :
    WordQueryComp Unit (List Bool) :=
  OracleComp.iterate fuel (hybridStep machine par) []

/-- Characterizing equation for `hybridTranscript`. -/
theorem hybridTranscript_eq {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (par : (List Bool × ℕ) × (List (List Bool) × List (List Bool))) (fuel : ℕ) :
    hybridTranscript machine par fuel = OracleComp.iterate fuel (hybridStep machine par) [] := rfl

theorem interpret_hybridTranscript {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (base : Set (List Bool)) (x : List Bool) (L : ℕ) (small mid : List (List Bool)) (fuel : ℕ)
    [DecidablePred (· ∈ hybridOracle base L small mid)] :
    OracleComp.interpret (m := Id) (languageOracle base)
      (hybridTranscript machine ((x, L), (small, mid)) fuel) =
    machine.oracleReplies (fun q => decide (q ∈ hybridOracle base L small mid)) fuel x := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    unfold hybridTranscript at ih ⊢
    rw [OracleComp.interpret_id_iterate, Function.iterate_succ_apply',
      ← OracleComp.interpret_id_iterate, ih, machine.oracleReplies_succ]
    unfold hybridStep
    dsimp only
    set ans := machine.oracleReplies (fun q => decide (q ∈ hybridOracle base L small mid)) fuel x
    set q := machine.pendingRequest (machine.replayConfig x ans)
    split_ifs with hsome hodd hlt heq
    · change ans ++ [decide (List.take 1 (languageOracle base ((), q)) = [true])] =
        ans ++ [decide (q ∈ hybridOracle base L small mid)]
      rw [languageOracle_apply]
      congr 2
      by_cases hmem : q ∈ base
      · simp [hmem, hybridOracle, hodd]
      · simp [hmem, hybridOracle, hodd]
    · change ans ++ [decide (q ∈ small)] = ans ++ [decide (q ∈ hybridOracle base L small mid)]
      congr 2
      have hiff : q ∈ small ↔ q ∈ hybridOracle base L small mid := by
        simp [hybridOracle, hodd, hlt]
      exact decide_eq_decide.mpr hiff
    · change ans ++ [decide (q ∈ mid)] = ans ++ [decide (q ∈ hybridOracle base L small mid)]
      congr 2
      have hiff : q ∈ mid ↔ q ∈ hybridOracle base L small mid := by
        have hoddL : ¬L % 2 = 1 := by rwa [← heq]
        simp only [hybridOracle, Set.mem_ofPred_eq, heq, hoddL, lt_irrefl, ↓reduceIte]
      exact decide_eq_decide.mpr hiff
    · change ans ++ [false] = ans ++ [decide (q ∈ hybridOracle base L small mid)]
      congr 2
      have hnot : q ∉ hybridOracle base L small mid := by
        simp only [hybridOracle, Set.mem_ofPred_eq, hodd, hlt, heq, ↓reduceIte, not_false_eq_true]
      simp [hnot]
    · rfl

private theorem computableInPolyTime_isOdd :
    ComputableInPolyTime (fun n : ℕ => decide (n % 2 = 1)) encUnary encBool := by
  have hfold : ComputableInPolyTime
      (fun n : ℕ => (List.replicate n true).foldl (fun b _ => !b) false) encUnary encBool :=
    ComputableInPolyTime.foldl' (encA := encBool) (encL := encBits) (encB := encBool)
      (ComputableInPolyTime.id'.of_enc_eq fun _ => rfl) (.const false)
      (ComputableInPolyTime.bool_not.comp (.fst encBool encBool))
      (B := fun _ => 1) (PolyBounded.of_forall_le 1 0 fun _ => by simp)
      (fun _ _ _ => by simp [encBool_apply])
  refine hfold.of_enc_eq fun n => congrArg encBool ?_
  have haux : ∀ n : ℕ,
      decide (n % 2 = 1) = (List.replicate n true).foldl (fun b _ => !b) false := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h]
  exact haux n

private theorem replayConfig_isQuery_pt {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (machine.pendingQuery (machine.replayConfig p.1 p.2)).isSome)
      (encPair encBits encBits) encBool :=
  (ComputableInPolyTime.of_finite Option.isSome).comp
    (machine.pendingQuery_pt.comp machine.replayConfig_pt)

private theorem replayConfig_pendingRequest_pt {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool => machine.pendingRequest (machine.replayConfig p.1 p.2))
      (encPair encBits encBits) encBits :=
  machine.pendingRequest_pt.comp machine.replayConfig_pt

private theorem interpret_hybridStep_eq {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (par : (List Bool × ℕ) × (List (List Bool) × List (List Bool))) (answers : List Bool) :
    OracleComp.interpret ProbOracleComp.query (hybridStep machine par answers) =
      let cfg := machine.replayConfig par.1.1 answers
      let q := machine.pendingRequest cfg
      if (machine.pendingQuery cfg).isSome = true then
        if q.length % 2 = 1 then
          (fun r => answers ++ [decide (r = [true])]) <$>
            (List.take 1 <$> ProbOracleComp.query
              (spec := fun _ : Unit × List Bool => List Bool) ((), q))
        else if q.length < par.1.2 then
          pure (answers ++ [decide (q ∈ par.2.1)])
        else if q.length = par.1.2 then
          pure (answers ++ [decide (q ∈ par.2.2)])
        else pure (answers ++ [false])
      else pure (answers ++ [false]) := by
  unfold hybridStep
  dsimp only
  split_ifs <;> simp [OracleComp.interpret_map, OracleComp.interpret_query,
    OracleComp.interpret_pure]

private theorem isOraclePPTOn_hybridStep_even_gen {k m : ℕ} {α : Type} {encIn : α ↪ List Bool}
    (machine : MultiTapePTM k Bool (Fin m) Unit)
    {xFn ansFn : α → List Bool} {LFn : α → ℕ} {smallFn midFn : α → List (List Bool)}
    (hx : ComputableInPolyTime xFn encIn encBits)
    (hans : ComputableInPolyTime ansFn encIn encBits)
    (hL : ComputableInPolyTime LFn encIn encUnary)
    (hsmall : ComputableInPolyTime smallFn encIn (encList encBits))
    (hmid : ComputableInPolyTime midFn encIn (encList encBits)) :
    IsOraclePPTOn (Operation := Unit) encIn encBits
      (fun a =>
        let q := machine.pendingRequest (machine.replayConfig (xFn a) (ansFn a))
        if q.length < LFn a then pure (ansFn a ++ [decide (q ∈ smallFn a)])
        else if q.length = LFn a then pure (ansFn a ++ [decide (q ∈ midFn a)])
        else pure (ansFn a ++ [false])) := by
  have hreq := (replayConfig_pendingRequest_pt machine).comp (hx.prod hans)
  have hreqLen := ComputableInPolyTime.length_bits.comp hreq
  have hlt := ComputableInPolyTime.unary_lt.comp (hreqLen.prod hL)
  have heq := ComputableInPolyTime.decide_eq' hreqLen hL
  have hbrSmall : ComputableInPolyTime
      (fun a => ansFn a ++
        [decide (machine.pendingRequest (machine.replayConfig (xFn a) (ansFn a)) ∈ smallFn a)])
      encIn encBits :=
    (ComputableInPolyTime.bitsAppend hans
      (ComputableInPolyTime.listToBits.comp
        (ComputableInPolyTime.cons'
          (ComputableInPolyTime.decide_mem hsmall hreq) (.const [])))).of_enc_eq
      fun _ => by simp
  have hbrMid : ComputableInPolyTime
      (fun a => ansFn a ++
        [decide (machine.pendingRequest (machine.replayConfig (xFn a) (ansFn a)) ∈ midFn a)])
      encIn encBits :=
    (ComputableInPolyTime.bitsAppend hans
      (ComputableInPolyTime.listToBits.comp
        (ComputableInPolyTime.cons'
          (ComputableInPolyTime.decide_mem hmid hreq) (.const [])))).of_enc_eq
      fun _ => by simp
  have hbrFalse : ComputableInPolyTime (fun a => ansFn a ++ [false]) encIn encBits :=
    ComputableInPolyTime.bitsAppend hans (.const [false])
  exact IsOraclePPTOn.ite hlt hbrSmall.isOraclePPTOn
    (IsOraclePPTOn.ite heq hbrMid.isOraclePPTOn hbrFalse.isOraclePPTOn)

private theorem isOraclePPTOn_hybridStep_gen {k m : ℕ} {α : Type} {encIn : α ↪ List Bool}
    (machine : MultiTapePTM k Bool (Fin m) Unit)
    {xFn ansFn : α → List Bool} {LFn : α → ℕ} {smallFn midFn : α → List (List Bool)}
    (hx : ComputableInPolyTime xFn encIn encBits)
    (hans : ComputableInPolyTime ansFn encIn encBits)
    (hL : ComputableInPolyTime LFn encIn encUnary)
    (hsmall : ComputableInPolyTime smallFn encIn (encList encBits))
    (hmid : ComputableInPolyTime midFn encIn (encList encBits)) :
    IsOraclePPTOn (Operation := Unit) encIn encBits
      (fun a => OracleComp.interpret ProbOracleComp.query
        (hybridStep machine ((xFn a, LFn a), (smallFn a, midFn a)) (ansFn a))) := by
  have hisQ := (replayConfig_isQuery_pt machine).comp (hx.prod hans)
  have hreq := (replayConfig_pendingRequest_pt machine).comp (hx.prod hans)
  have hodd := computableInPolyTime_isOdd.comp (ComputableInPolyTime.length_bits.comp hreq)
  let fOdd : α → List Bool → List Bool := fun a r => ansFn a ++ [decide (r = [true])]
  have hfOdd : ComputableInPolyTime (fun qr => fOdd qr.1 qr.2) (encPair encIn encBits) encBits :=
    (ComputableInPolyTime.bitsAppend
      (hans.comp (ComputableInPolyTime.fst encIn encBits))
      (ComputableInPolyTime.listToBits.comp
        (ComputableInPolyTime.cons'
          (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd encIn encBits) (.const [true]))
          (.const [])))).of_enc_eq
      fun _ => by simp [fOdd]
  have hbrOdd := (IsOraclePPTOn.query_take () hreq (.const 1)).map_with (f := fOdd) hfOdd
  have hbrFalse : ComputableInPolyTime (fun a => ansFn a ++ [false]) encIn encBits :=
    ComputableInPolyTime.bitsAppend hans (.const [false])
  have hcomb := IsOraclePPTOn.cond hisQ
    (IsOraclePPTOn.ite hodd hbrOdd
      (isOraclePPTOn_hybridStep_even_gen machine hx hans hL hsmall hmid))
    hbrFalse.isOraclePPTOn
  convert hcomb using 1
  funext a
  exact interpret_hybridStep_eq machine ((xFn a, LFn a), (smallFn a, midFn a)) (ansFn a)

private theorem length_mem_support_hybridStep {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit)
    (par : (List Bool × ℕ) × (List (List Bool) × List (List Bool)))
    (s next : List Bool)
    (hnext : next ∈ OracleComp.support
      (OracleComp.interpret ProbOracleComp.query (hybridStep machine par s))) :
    (encBits next).length ≤ (encBits s).length + 1 := by
  rw [interpret_hybridStep_eq] at hnext
  dsimp only at hnext
  split_ifs at hnext
  · rw [Functor.map_map] at hnext
    obtain ⟨r, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
    simp [encBits_apply]
  all_goals
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hnext
    simp [encBits_apply]

/-- Generic bridge lifting `IsOraclePPTOn.iterateWith_of_bounded_growth` across
`OracleComp.interpret ProbOracleComp.query` while keeping `step` abstract so the kernel never
unfolds `step` during typechecking. -/
theorem isOraclePPTOn_interpret_iterate_of_bounded_growth {α σ : Type}
    {encIn : α ↪ List Bool} {encState : σ ↪ List Bool}
    {initial : α → σ} {count : α → ℕ}
    {step : α → σ → WordQueryComp Unit σ}
    (hcount : ComputableInPolyTime count encIn encUnary)
    (hinitial : ComputableInPolyTime initial encIn encState)
    (hstep : IsOraclePPTOn (Operation := Unit) (encPair encIn encState) encState
      (fun p => OracleComp.interpret ProbOracleComp.query (step p.1 p.2)))
    {growth : α → ℕ} (hpoly : PolyBounded (fun a => (encIn a).length) growth)
    (hgrowth : ∀ a s, ∀ next ∈ OracleComp.support
      (OracleComp.interpret ProbOracleComp.query (step a s)),
      (encState next).length ≤ (encState s).length + growth a) :
    IsOraclePPTOn (Operation := Unit) encIn encState
      (fun a => OracleComp.interpret ProbOracleComp.query
        (OracleComp.iterate (count a) (step a) (initial a))) := by
  have hiter := IsOraclePPTOn.iterateWith_of_bounded_growth
    (Operation := Unit)
    (step := fun a s => OracleComp.interpret ProbOracleComp.query (step a s))
    hcount hinitial hstep hpoly hgrowth
  refine hiter.congr fun a _ _ _ => ?_
  rw [OracleComp.interpret_iterate]

theorem isOraclePPTOn_hybridTranscript {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit) :
    IsOraclePPTOn (Operation := Unit)
      (encPair (encPair (encPair encBits encUnary)
        (encPair (encList encBits) (encList encBits))) encUnary)
      encBits
      (fun p => OracleComp.interpret ProbOracleComp.query (hybridTranscript machine p.1 p.2)) := by
  let Par := (List Bool × ℕ) × (List (List Bool) × List (List Bool))
  let encPar : Par ↪ List Bool :=
    encPair (encPair encBits encUnary) (encPair (encList encBits) (encList encBits))
  let encS := encPair (encPair encPar encUnary) encBits
  have hp1 : ComputableInPolyTime (fun p : (Par × ℕ) × List Bool => p.1.1) encS encPar :=
    (ComputableInPolyTime.fst encPar encUnary).comp
      (ComputableInPolyTime.fst (encPair encPar encUnary) encBits)
  have hx : ComputableInPolyTime (fun p : (Par × ℕ) × List Bool => p.1.1.1.1) encS encBits :=
    (ComputableInPolyTime.fst encBits encUnary).comp
      ((ComputableInPolyTime.fst _ _).comp hp1)
  have hL : ComputableInPolyTime (fun p : (Par × ℕ) × List Bool => p.1.1.1.2) encS encUnary :=
    (ComputableInPolyTime.snd encBits encUnary).comp
      ((ComputableInPolyTime.fst _ _).comp hp1)
  have hsmall : ComputableInPolyTime (fun p : (Par × ℕ) × List Bool => p.1.1.2.1)
      encS (encList encBits) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hp1)
  have hmid : ComputableInPolyTime (fun p : (Par × ℕ) × List Bool => p.1.1.2.2)
      encS (encList encBits) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hp1)
  have hans : ComputableInPolyTime (fun p : (Par × ℕ) × List Bool => p.2) encS encBits :=
    ComputableInPolyTime.snd (encPair encPar encUnary) encBits
  have hstep : IsOraclePPTOn (Operation := Unit) encS encBits
      (fun p => OracleComp.interpret ProbOracleComp.query (hybridStep machine p.1.1 p.2)) :=
    (isOraclePPTOn_hybridStep_gen machine hx hans hL hsmall hmid).congr fun _ _ _ _ => rfl
  exact isOraclePPTOn_interpret_iterate_of_bounded_growth
    (step := fun (p : Par × ℕ) s => hybridStep machine p.1 s)
    (ComputableInPolyTime.snd encPar encUnary) (.const []) hstep
    (growth := fun _ => 1) (.const 1)
    (fun p s next hnext => length_mem_support_hybridStep machine p.1 s next hnext)

/-- Direct `fuel`-step oracle execution transcript against an arbitrary oracle `O`. -/
@[expose] def oracleStep {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (x answers : List Bool) : WordQueryComp Unit (List Bool) :=
  let cfg := machine.replayConfig x answers
  if (machine.pendingQuery cfg).isSome then
    (fun r => answers ++ [decide (r = [true])]) <$>
      (List.take 1 <$> OracleComp.query ((), machine.pendingRequest cfg))
  else
    pure (answers ++ [false])

/-- Iterated `fuel`-step oracle reply transcript of `machine` on input `x`. -/
@[expose] def oracleTranscript {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (x : List Bool) (fuel : ℕ) : WordQueryComp Unit (List Bool) :=
  OracleComp.iterate fuel (oracleStep machine x) []

theorem interpret_oracleTranscript {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (O : Set (List Bool)) [DecidablePred (· ∈ O)] (x : List Bool) (fuel : ℕ) :
    OracleComp.interpret (m := Id) (languageOracle O) (oracleTranscript machine x fuel) =
      machine.oracleReplies (fun q => decide (q ∈ O)) fuel x := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    unfold oracleTranscript at ih ⊢
    rw [OracleComp.interpret_id_iterate, Function.iterate_succ_apply',
      ← OracleComp.interpret_id_iterate, ih, machine.oracleReplies_succ]
    unfold oracleStep
    dsimp only
    split_ifs with hsome
    · change _ ++ [decide (List.take 1 (languageOracle O ((), _)) = [true])] = _
      rw [languageOracle_apply]
      by_cases hmem : machine.pendingRequest
          (machine.replayConfig x
            (machine.oracleReplies (fun q => decide (q ∈ O)) fuel x)) ∈ O <;>
        simp [hmem]
    · rfl

private theorem interpret_oracleStep_eq {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (x answers : List Bool) :
    OracleComp.interpret ProbOracleComp.query (oracleStep machine x answers) =
      if (machine.pendingQuery (machine.replayConfig x answers)).isSome = true then
        (fun r => answers ++ [decide (r = [true])]) <$>
          (List.take 1 <$> ProbOracleComp.query
            (spec := fun _ : Unit × List Bool => List Bool)
            ((), machine.pendingRequest (machine.replayConfig x answers)))
      else pure (answers ++ [false]) := by
  unfold oracleStep
  dsimp only
  split_ifs <;> simp [OracleComp.interpret_map, OracleComp.interpret_query,
    OracleComp.interpret_pure]

private theorem isOraclePPTOn_oracleStep_gen {k m : ℕ} {α : Type} {encIn : α ↪ List Bool}
    (machine : MultiTapePTM k Bool (Fin m) Unit)
    {xFn ansFn : α → List Bool}
    (hx : ComputableInPolyTime xFn encIn encBits)
    (hans : ComputableInPolyTime ansFn encIn encBits) :
    IsOraclePPTOn (Operation := Unit) encIn encBits
      (fun a => OracleComp.interpret ProbOracleComp.query
        (oracleStep machine (xFn a) (ansFn a))) := by
  have hisQ := (replayConfig_isQuery_pt machine).comp (hx.prod hans)
  have hreq := (replayConfig_pendingRequest_pt machine).comp (hx.prod hans)
  let fQ : α → List Bool → List Bool := fun a r => ansFn a ++ [decide (r = [true])]
  have hfQ : ComputableInPolyTime (fun qr => fQ qr.1 qr.2) (encPair encIn encBits) encBits :=
    (ComputableInPolyTime.bitsAppend
      (hans.comp (ComputableInPolyTime.fst encIn encBits))
      (ComputableInPolyTime.listToBits.comp
        (ComputableInPolyTime.cons'
          (ComputableInPolyTime.decide_eq'
            (ComputableInPolyTime.snd encIn encBits) (.const [true]))
          (.const [])))).of_enc_eq
      fun _ => by simp [fQ]
  have hbrT := (IsOraclePPTOn.query_take () hreq (.const 1)).map_with (f := fQ) hfQ
  have hbrF : ComputableInPolyTime (fun a => ansFn a ++ [false]) encIn encBits :=
    ComputableInPolyTime.bitsAppend hans (.const [false])
  have hcomb := IsOraclePPTOn.cond hisQ hbrT hbrF.isOraclePPTOn
  convert hcomb using 1
  funext a
  exact interpret_oracleStep_eq machine (xFn a) (ansFn a)

private theorem length_mem_support_oracleStep {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (x s next : List Bool)
    (hnext : next ∈ OracleComp.support
      (OracleComp.interpret ProbOracleComp.query (oracleStep machine x s))) :
    (encBits next).length ≤ (encBits s).length + 1 := by
  rw [interpret_oracleStep_eq] at hnext
  split_ifs at hnext
  · rw [Functor.map_map] at hnext
    obtain ⟨r, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
    simp [encBits_apply]
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hnext
    simp [encBits_apply]

theorem isOraclePPTOn_oracleTranscript {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit) :
    IsOraclePPTOn (Operation := Unit) (encPair encBits encUnary) encBits
      (fun p => OracleComp.interpret ProbOracleComp.query (oracleTranscript machine p.1 p.2)) := by
  have hx : ComputableInPolyTime (fun p : (List Bool × ℕ) × List Bool => p.1.1)
      (encPair (encPair encBits encUnary) encBits) encBits :=
    (ComputableInPolyTime.fst encBits encUnary).comp
      (ComputableInPolyTime.fst (encPair encBits encUnary) encBits)
  have hans : ComputableInPolyTime (fun p : (List Bool × ℕ) × List Bool => p.2)
      (encPair (encPair encBits encUnary) encBits) encBits :=
    ComputableInPolyTime.snd (encPair encBits encUnary) encBits
  exact isOraclePPTOn_interpret_iterate_of_bounded_growth
    (step := fun (p : List Bool × ℕ) s => oracleStep machine p.1 s)
    (ComputableInPolyTime.snd encBits encUnary) (.const [])
    (isOraclePPTOn_oracleStep_gen machine hx hans)
    (growth := fun _ => 1) (.const 1)
    (fun p s next hnext => length_mem_support_oracleStep machine p.1 s next hnext)

/-! ### Rackoff candidate decoding and `Ladner.word` enumeration -/

/-- The oracle compatibility condition required by Rackoff's algorithm for a candidate `nc` whose
uniqueness property holds on all extensions compatible with `O` beyond `bound₀`. -/
@[expose] def UniformOrUnrestricted (O : Set (List Bool)) (bound₀ : ℕ)
    (D : Set (List Bool)) : Prop :=
  (∀ w, w.length % 2 = 1 → (w ∈ D ↔ w ∈ oddPSPACE)) ∧
  (∀ w ∈ D, w.length % 2 = 0 → ∃ m, w.length = tower m) ∧
  (∀ w, w.length < bound₀ → (w ∈ D ↔ w ∈ O)) ∧
  (∀ m, bound₀ ≤ tower m →
    (∃ w ∈ O, w.length = tower m) →
    (∀ u v, u.length = tower m → v.length = tower m → u ∈ O → v ∈ O → u.head? = v.head?) →
    (∃ w ∈ D, w.length = tower m) ∧
    (∀ u v, u.length = tower m → v.length = tower m → u ∈ D → v ∈ D → u.head? = v.head?))

/-- Decode a flat bitstring `z` into a list of up to `cnt` words of length `L` (each encoded as an
active-flag bit followed by `L` bits, filtered by `mode ∈ {0, 1, 2}` and avoidance of `ruledOut`),
together with the trailing witness `w`. -/
@[expose] def decodeRackoffCand (cnt L mode : ℕ) (ruledOut : List (List Bool))
    (z : List Bool) : List (List Bool) × List Bool :=
  let raw := (List.range cnt).map fun i => (z.drop (i * (L + 1))).take (L + 1)
  let active := (raw.filter fun blk => blk.headD false).map List.tail
  let U := active.filter fun u =>
    decide (u.length = L) && decide (u ∉ ruledOut) &&
      (if mode = 0 then u.headD true == false
       else if mode = 1 then u.headD false == true
       else true)
  (U, z.drop (cnt * (L + 1)))

/-- Characterizing equation for `decodeRackoffCand`. -/
theorem decodeRackoffCand_eq (cnt L mode : ℕ) (ruledOut : List (List Bool)) (z : List Bool) :
    decodeRackoffCand cnt L mode ruledOut z =
      (let raw := (List.range cnt).map fun i => (z.drop (i * (L + 1))).take (L + 1)
       let active := (raw.filter fun blk => blk.headD false).map List.tail
       let U := active.filter fun u =>
         decide (u.length = L) && decide (u ∉ ruledOut) &&
           (if mode = 0 then u.headD true == false
            else if mode = 1 then u.headD false == true
            else true)
       (U, z.drop (cnt * (L + 1)))) := rfl

theorem computableInPolyTime_decodeRackoffCand :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool =>
        decodeRackoffCand p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary (encList encBits))) encBits)
      (encPair (encList encBits) encBits) := by
  let encP := encPair (encPair (encPair encUnary encUnary)
    (encPair encUnary (encList encBits))) encBits
  have hcnt : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool => p.1.1.1) encP encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have hL : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool => p.1.1.2) encP encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have hL1 : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool => p.1.1.2 + 1) encP encUnary :=
    ComputableInPolyTime.unary_add.comp (hL.prod (.const 1))
  have hmode : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool => p.1.2.1) encP encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
  have hro : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool => p.1.2.2)
      encP (encList encBits) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
  have hz : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool => p.2) encP encBits :=
    ComputableInPolyTime.snd _ _
  let sliceFn : (((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool) → ℕ → List Bool :=
    fun p i => (p.2.drop (i * (p.1.1.2 + 1))).take (p.1.1.2 + 1)
  have hslice : ComputableInPolyTime (fun q => sliceFn q.1 q.2)
      (encPair encP encUnary) encBits := by
    have hmul : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool) × ℕ) => q.2 * (q.1.1.1.2 + 1))
        (encPair encP encUnary) encUnary :=
      ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.snd encP encUnary).prod (hL1.comp (.fst _ _)))
    have hdrop : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool) × ℕ) =>
          q.1.2.drop (q.2 * (q.1.1.1.2 + 1)))
        (encPair encP encUnary) encBits :=
      ComputableInPolyTime.bitsDropWithInput (hz.comp (.fst _ _)) hmul
    exact (ComputableInPolyTime.bitsTakeWithInput hdrop (hL1.comp (.fst _ _))).of_enc_eq
      fun _ => rfl
  have hraw : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool =>
        (List.range p.1.1.1).map (sliceFn p))
      encP (encList encBits) :=
    ComputableInPolyTime.mapWithInput (f := sliceFn) (ComputableInPolyTime.range.comp hcnt) hslice
  have hactFilt : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool =>
        ((List.range p.1.1.1).map (sliceFn p)).filter (fun blk => blk.headD false))
      encP (encList encBits) :=
    ComputableInPolyTime.filterWithInput (test := fun _ blk => blk.headD false) hraw (by fun_prop)
  have hact : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool =>
        (((List.range p.1.1.1).map (sliceFn p)).filter (fun blk => blk.headD false)).map List.tail)
      encP (encList encBits) :=
    ComputableInPolyTime.mapWithInput (f := fun _ blk => blk.tail) hactFilt (by fun_prop)
  let filtFn : (((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool) → List Bool → Bool := fun p u =>
    decide (u.length = p.1.1.2) && decide (u ∉ p.1.2.2) &&
      (if p.1.2.1 = 0 then u.headD true == false
       else if p.1.2.1 = 1 then u.headD false == true
       else true)
  have hfilt : ComputableInPolyTime (fun q => filtFn q.1 q.2) (encPair encP encBits) encBool := by
    have hc1 : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool) × List Bool) =>
          decide (q.2.length = q.1.1.1.2))
        (encPair encP encBits) encBool :=
      ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.length_bits.comp (.snd _ _)) (hL.comp (.fst _ _))
    have hc2 : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool) × List Bool) =>
          decide (q.2 ∉ q.1.1.2.2))
        (encPair encP encBits) encBool :=
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.decide_mem (hro.comp (.fst _ _)) (.snd _ _))).of_enc_eq
        fun q => by simp [encBool_apply]
    have hm0 : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool) × List Bool) =>
          decide (q.1.1.2.1 = 0))
        (encPair encP encBits) encBool :=
      ComputableInPolyTime.decide_eq' (hmode.comp (.fst _ _)) (.const 0)
    have hm1 : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool) × List Bool) =>
          decide (q.1.1.2.1 = 1))
        (encPair encP encBits) encBool :=
      ComputableInPolyTime.decide_eq' (hmode.comp (.fst _ _)) (.const 1)
    have hb0 : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool) × List Bool) =>
          q.2.headD true == false)
        (encPair encP encBits) encBool := by fun_prop
    have hb1 : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool) × List Bool) =>
          q.2.headD false == true)
        (encPair encP encBits) encBool := by fun_prop
    have hc3 := ComputableInPolyTime.ite hm0 hb0 (ComputableInPolyTime.ite hm1 hb1 (.const true))
    exact (ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hc1.prod hc2)).prod hc3)).of_enc_eq fun q => by
      simp [filtFn]
  have hU := ComputableInPolyTime.filterWithInput (test := filtFn) hact hfilt
  have hw : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool =>
        p.2.drop (p.1.1.1 * (p.1.1.2 + 1)))
      encP encBits :=
    ComputableInPolyTime.bitsDropWithInput hz (ComputableInPolyTime.unary_mul.comp (hcnt.prod hL1))
  exact (hU.prod hw).of_enc_eq fun _ => rfl

/-- Polynomial-time computation of `Ladner.word j` from unary `j`. -/
theorem computableInPolyTime_ladnerWord :
    ComputableInPolyTime Ladner.word encUnary encBits := by
  have hbits : ComputableInPolyTime (fun j : ℕ => (j + 1).bits) encUnary encBits :=
    (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add.comp (ComputableInPolyTime.id'.prod (.const 1)))).of_enc_eq
      fun j => by simp [encNat_apply, encBits_apply]
  have hlen : ComputableInPolyTime (fun j : ℕ => (j + 1).bits.length - 1) encUnary encUnary :=
    ComputableInPolyTime.unary_sub.comp
      ((ComputableInPolyTime.length_bits.comp hbits).prod (.const 1))
  exact (ComputableInPolyTime.bitsTakeWithInput hbits hlen).of_enc_eq fun j => by
    simp [Ladner.word, List.dropLast_eq_take, encBits_apply]

end Papers.lipics_stacs_2020_9
