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
import Papers.lipics_stacs_2020_9.OracleOptimalUnionDefs
import Papers.lipics_stacs_2020_9.OracleOptimalUnionExt
import Papers.lipics_stacs_2020_9.OracleOptimalUnion
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Section 4.3: Oracle With `H_union` and Without Complete Disjoint NP-Pairs (Theorem 23)

Constructs an oracle `O` relative to which:
1. `DisjNP^O` has no `≤_m^{pp,O}`-complete pair (and hence `¬HasOptimalPPSWithOracle O`), and
2. `UnionClosedNPCWithOracle O` (`H_union^O`) holds: for every `NP^O`-complete `A` and every
   `B ∈ NP^O` disjoint from `A`, `A ∪ B` is `NP^O`-complete.
-/

public section

namespace Papers.lipics_stacs_2020_9

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapePTM Probability

/-! ### Prime-power and growth helpers -/

private theorem prime_pow_odd23 {p k : ℕ} (hp : Nat.Prime p) (h3 : 3 ≤ p) : p ^ k % 2 = 1 := by
  have hodd : Odd p := (hp.eq_two_or_odd.resolve_left (by omega)) |> Nat.odd_iff.mpr
  exact Nat.odd_iff.mp (hodd.pow)

private theorem prime_pow_ne_of_ne {p q k l : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hne : p ≠ q) (hk : 1 ≤ k) : p ^ k ≠ q ^ l := by
  intro heq
  have hdvd : p ∣ q ^ l := by
    rw [← heq]
    exact dvd_pow_self p (by omega)
  have hpq : p ∣ q := hp.dvd_of_dvd_pow hdvd
  exact hne ((hq.dvd_iff_eq hp.ne_one).mp hpq).symm

private theorem exists_poly_lt_two_pow_pred23 (C D : ℕ) :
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

private theorem exists_large_track_tower23 (t B : ℕ) (F : OracleCandidate) (M₁ M₂ : NPCandidate) :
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
  obtain ⟨N, hN⟩ := exists_poly_lt_two_pow_pred23 C D
  let m := Nat.pair t (max B N)
  refine ⟨m, congrArg Prod.fst (Nat.unpair_pair t (max B N)), ?_, ?_⟩
  · have h1 : max B N ≤ m := Nat.right_le_pair t (max B N)
    have h2 : m < tower m := lt_tower m
    omega
  · have h1 : max B N ≤ m := Nat.right_le_pair t (max B N)
    have h2 : m < tower m := lt_tower m
    rw [hP]
    exact lt_of_le_of_lt (hCD (tower m)) (hN (tower m) (by omega))

private theorem exists_prime_for_stage23 (B : ℕ) (M : NPCandidate) :
    ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ B < p ∧
      ∀ k ≥ 1, M.stepBound ((2 * CV12 + 3) * (p ^ k + 1) ^ eV12) < 2 ^ (p ^ k) := by
  let pArg : Polynomial ℕ := Polynomial.C (2 * CV12 + 3) * (Polynomial.X + 1) ^ eV12
  let pW : Polynomial ℕ := Polynomial.C M.2.1 * (pArg + 1) ^ M.2.2
  let pIn : Polynomial ℕ := 2 * pArg + 1 + pW
  let P : Polynomial ℕ := Polynomial.C M.1.2.2.2.1 * (pIn + 1) ^ M.1.2.2.2.2
  have hP : ∀ n : ℕ, M.stepBound ((2 * CV12 + 3) * (n + 1) ^ eV12) = P.eval n := by
    intro n
    simp only [P, pIn, pW, pArg, NPCandidate.stepBound_eq, OracleCandidate.clock_eq,
      NPCandidate.witnessLen_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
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
  obtain ⟨N, hN⟩ := exists_poly_lt_two_pow_pred23 C D
  obtain ⟨p, hpge, hpPrime⟩ := Nat.exists_infinite_primes (max (max 3 (B + 1)) N)
  refine ⟨p, hpPrime, by omega, by omega, fun k hk => ?_⟩
  have hpk_ge : p ≤ p ^ k := le_trans (by simp) (Nat.pow_le_pow_right (by omega) hk)
  rw [hP]
  have h1 := lt_of_le_of_lt (hCD (p ^ k)) (hN (p ^ k) (by omega))
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))

private theorem computableInPolyTime_nextPrimePow23 (p : ℕ) :
    ComputableInPolyTime (nextPrimePow p) encUnary encUnary := by
  have hstep : ComputableInPolyTime (fun x : ℕ × ℕ => if x.2 < x.1 then p * x.2 else x.2)
      (encPair encUnary encUnary) encUnary := by
    have hcond : ComputableInPolyTime (fun x : ℕ × ℕ => decide (x.2 < x.1))
        (encPair encUnary encUnary) encBool :=
      ComputableInPolyTime.unary_lt.comp
        ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.fst _ _))
    have hthen : ComputableInPolyTime (fun x : ℕ × ℕ => p * x.2)
        (encPair encUnary encUnary) encUnary :=
      ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const p).prod (ComputableInPolyTime.snd _ _))
    exact (ComputableInPolyTime.ite hcond hthen
      (ComputableInPolyTime.snd _ _)).of_enc_eq fun x => by
      by_cases h : x.2 < x.1 <;> simp [h]
  exact (ComputableInPolyTime.iterateWith_spec
    (par := id) (count := id) (init := fun _ : ℕ => p)
    (step := fun n a => if a < n then p * a else a)
    ComputableInPolyTime.id' ComputableInPolyTime.id'
    (ComputableInPolyTime.const p) hstep
    (fun n _ a => a ≤ p * (n + 1))
    (fun n => by nlinarith)
    (fun n _ a _ hinv => by
      split_ifs with hlt
      · dsimp only [id] at hlt
        exact Nat.mul_le_mul_left p (by omega)
      · exact hinv)
    (size := fun n => p * (n + 1))
    (PolyBounded.of_forall_le p 1 fun n => by
      simp only [encUnary_apply, List.length_replicate, pow_one]; omega)
    (fun _ _ _ _ hinv => by simpa [encUnary_apply] using hinv)).1

/-! ### Stage construction for Theorem 23 -/

private structure Stage23State where
  bound : ℕ
  frozen : Set (List Bool)
  protectedTracks : Finset (ℕ × ℕ)
  bannedPrimes : Finset ℕ

/-- Valid infinite extension of a Theorem 23 stage state. -/
private def ValidExt23 (st : Stage23State) (D : Set (List Bool)) : Prop :=
  (∀ w ∈ D, w.length % 2 = 0 → ∃ m, w.length = tower m) ∧
  (∀ w, w.length < st.bound → (w ∈ D ↔ w ∈ st.frozen)) ∧
  (∀ tb ∈ st.protectedTracks, ∀ m, isTowerOnTrack tb.1 tb.2 (tower m) = true →
    ∀ u v, u.length = tower m → v.length = tower m → u ∈ D → v ∈ D → u.head? = v.head?) ∧
  (∀ p ∈ st.bannedPrimes, ∀ k ≥ 1, ∀ w ∈ D, w.length ≠ p ^ k)

private def StateInv23 (st : Stage23State) : Prop :=
  (∀ w ∈ st.frozen, w.length < st.bound) ∧
  (∀ p ∈ st.bannedPrimes, Nat.Prime p ∧ 3 ≤ p) ∧
  ValidExt23 st st.frozen

private def initState23 : Stage23State := ⟨0, ∅, ∅, ∅⟩

private theorem stateInv23_init : StateInv23 initState23 :=
  ⟨fun _ h => False.elim h, fun _ h => False.elim (Finset.notMem_empty _ h),
    fun _ h => False.elim h, fun _ _ => Iff.rfl,
    fun _ h => False.elim (Finset.notMem_empty _ h),
    fun _ h => False.elim (Finset.notMem_empty _ h)⟩

private theorem stateInv23_freeze {st : Stage23State} {D : Set (List Bool)} {B' : ℕ}
    (hinv : StateInv23 st) (hD : ValidExt23 st D) :
    StateInv23 ⟨B', {w | w.length < B' ∧ w ∈ D}, st.protectedTracks, st.bannedPrimes⟩ := by
  refine ⟨fun _ hw => hw.1, hinv.2.1, ?_, ?_, ?_, ?_⟩
  · intro w hw heven; exact hD.1 w hw.2 heven
  · intro w hw; simp [hw]
  · intro tb htb m hm u v hu hv huD hvD
    exact hD.2.2.1 tb htb m hm u v hu hv huD.2 hvD.2
  · intro p hp k hk w hw; exact hD.2.2.2 p hp k hk w hw.2

private theorem validExt23_insert_tower {st : Stage23State} {m : ℕ} {u : List Bool}
    (hinv : StateInv23 st) (hm : st.bound ≤ tower m) (hu : u.length = tower m) :
    ValidExt23 st (insert u st.frozen) := by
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
    · exfalso; have := hinv.1 u₂ h2'; omega
    · exfalso; have := hinv.1 u₁ h1'; omega
    · exact hinv.2.2.2.2.1 tb htb m' hm' u₁ u₂ hu₁ hu₂ h1' h2'
  · intro p hp k hk w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw'
    · have hp_spec := hinv.2.1 p hp
      have hodd := prime_pow_odd23 hp_spec.1 hp_spec.2 (k := k)
      have hev := even_tower m
      omega
    · exact hinv.2.2.2.2.2 p hp k hk w hw'

/-- One stage of the Theorem 23 oracle construction:
- `s % 3 = 0`: force intersection of `(M_i, M_j)` or protect track `Nat.pair i j`;
- `s % 3 = 1`: defeat candidate reduction `F_r` to `(M_i, M_j)` on track `Nat.pair i j`;
- `s % 3 = 2`: force intersection of `K_or` and `M_i` or ban a fresh large odd prime `p`. -/
private noncomputable def stage23Step (s : ℕ) (st : Stage23State) : Stage23State := by
  classical
  exact
    if s % 3 = 0 then
      let ij := s / 3
      let i := (Nat.unpair ij).1
      let j := (Nat.unpair ij).2
      if h : ∃ D, ValidExt23 st D ∧
          ∃ x, x ∈ (enumNPCandidate i).lang D ∧ x ∈ (enumNPCandidate j).lang D then
        let D := Classical.choose h
        let x := Classical.choose (Classical.choose_spec h).2
        let B' := max st.bound
          (max ((enumNPCandidate i).stepBound x.length)
            ((enumNPCandidate j).stepBound x.length) + 1)
        ⟨B', {w | w.length < B' ∧ w ∈ D}, st.protectedTracks, st.bannedPrimes⟩
      else
        ⟨st.bound, st.frozen, insert (ij, st.bound) st.protectedTracks, st.bannedPrimes⟩
    else if s % 3 = 1 then
      let k := s / 3
      let ij := (Nat.unpair k).1
      let r := (Nat.unpair k).2
      let i := (Nat.unpair ij).1
      let j := (Nat.unpair ij).2
      let m := Classical.choose
        (exists_large_track_tower23 ij st.bound (enumOracleCandidate r)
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
        ⟨B', insert u st.frozen, st.protectedTracks, st.bannedPrimes⟩
      else if hB : ∃ v : List Bool, v.length = tower m ∧ v.head? = some true ∧
          (enumOracleCandidate r).eval (insert v st.frozen) x ∉
            (enumNPCandidate j).lang (insert v st.frozen) then
        let v := Classical.choose hB
        let B' := max (tower m + 1) (max cF cj + 1)
        ⟨B', insert v st.frozen, st.protectedTracks, st.bannedPrimes⟩
      else
        st
    else
      let i := s / 3
      let Mi := enumNPCandidate i
      if hF : ∃ D, ValidExt23 st D ∧ ∃ x, x ∈ K_or D ∧ x ∈ Mi.lang D then
        let D := Classical.choose hF
        let x := Classical.choose (Classical.choose_spec hF).2
        let B' := max (st.bound + 1) (max (x.length + 1) (Mi.stepBound x.length + 1))
        ⟨B', {w | w.length < B' ∧ w ∈ D}, st.protectedTracks, st.bannedPrimes⟩
      else
        let p := Classical.choose
          (exists_prime_for_stage23 (max st.bound (st.bannedPrimes.sup id)) Mi)
        ⟨st.bound + 1, st.frozen, st.protectedTracks, insert p st.bannedPrimes⟩

private noncomputable def stage23Seq : ℕ → Stage23State
  | 0 => initState23
  | s + 1 => stage23Step s (stage23Seq s)

private def oracle23 : Set (List Bool) :=
  {w | ∃ s, w.length < (stage23Seq s).bound ∧ w ∈ (stage23Seq s).frozen}

private theorem stage23Step_preserves (s : ℕ) (st : Stage23State) (hinv : StateInv23 st) :
    StateInv23 (stage23Step s st) ∧
    st.bound ≤ (stage23Step s st).bound ∧
    (∀ w, w.length < st.bound → (w ∈ (stage23Step s st).frozen ↔ w ∈ st.frozen)) ∧
    st.protectedTracks ⊆ (stage23Step s st).protectedTracks ∧
    st.bannedPrimes ⊆ (stage23Step s st).bannedPrimes := by
  classical
  unfold stage23Step
  by_cases h0 : s % 3 = 0
  · simp only [h0, ↓reduceIte]
    split_ifs with h1
    · set D := Classical.choose h1
      have hD : ValidExt23 st D := (Classical.choose_spec h1).1
      refine ⟨stateInv23_freeze hinv hD, le_max_left _ _, fun w hw => ?_,
        Finset.Subset.refl _, Finset.Subset.refl _⟩
      exact ⟨fun h => (hD.2.1 w hw).mp h.2,
        fun h => ⟨lt_of_lt_of_le hw (le_max_left _ _), (hD.2.1 w hw).mpr h⟩⟩
    · refine ⟨⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, ?_, hinv.2.2.2.2.2⟩,
        le_refl _, fun _ _ => Iff.rfl, Finset.subset_insert _ _, Finset.Subset.refl _⟩
      intro tb htb m hm u v hu hv huF hvF
      rcases Finset.mem_insert.mp htb with rfl | htb'
      · exfalso
        obtain ⟨m', hm'ge, hm'eq, _⟩ :=
          (isTowerOnTrack_eq_true_iff (s / 3) st.bound (tower m)).mp hm
        have := hinv.1 u huF; omega
      · exact hinv.2.2.2.2.1 tb htb' m hm u v hu hv huF hvF
  · by_cases h1 : s % 3 = 1
    · simp only [h0, ↓reduceIte]
      simp only [h1, ↓reduceIte]
      set m := Classical.choose
        (exists_large_track_tower23 (Nat.unpair (s / 3)).1 st.bound
          (enumOracleCandidate (Nat.unpair (s / 3)).2)
          (enumNPCandidate (Nat.unpair (Nat.unpair (s / 3)).1).1)
          (enumNPCandidate (Nat.unpair (Nat.unpair (s / 3)).1).2))
      set hm := Classical.choose_spec
        (exists_large_track_tower23 (Nat.unpair (s / 3)).1 st.bound
          (enumOracleCandidate (Nat.unpair (s / 3)).2)
          (enumNPCandidate (Nat.unpair (Nat.unpair (s / 3)).1).1)
          (enumNPCandidate (Nat.unpair (Nat.unpair (s / 3)).1).2))
      split_ifs with hA hB
      · set u := Classical.choose hA
        have hu : u.length = tower m := (Classical.choose_spec hA).1
        have hB' : ∀ b, st.bound ≤ max (tower m + 1) b := fun b =>
          le_trans hm.2.1 (le_trans (Nat.le_succ _) (le_max_left _ b))
        have hval := validExt23_insert_tower hinv hm.2.1 hu
        have hsub : ∀ b, ∀ w ∈ insert u st.frozen, w.length < max (tower m + 1) b := by
          intro b w hw
          rcases Set.mem_insert_iff.mp hw with rfl | hw'
          · exact lt_of_lt_of_le (by omega) (le_max_left _ b)
          · exact lt_of_lt_of_le (hinv.1 w hw') (hB' b)
        refine ⟨⟨hsub _, hinv.2.1, hval.1, fun _ _ => Iff.rfl, hval.2.2.1, hval.2.2.2⟩,
          hB' _, fun w hw => ?_, Finset.Subset.refl _, Finset.Subset.refl _⟩
        have hne : w ≠ u := fun h => by subst h; have htm : st.bound ≤ tower m := hm.2.1; omega
        simp [hne]
      · set v := Classical.choose hB
        have hv : v.length = tower m := (Classical.choose_spec hB).1
        have hB' : ∀ b, st.bound ≤ max (tower m + 1) b := fun b =>
          le_trans hm.2.1 (le_trans (Nat.le_succ _) (le_max_left _ b))
        have hval := validExt23_insert_tower hinv hm.2.1 hv
        have hsub : ∀ b, ∀ w ∈ insert v st.frozen, w.length < max (tower m + 1) b := by
          intro b w hw
          rcases Set.mem_insert_iff.mp hw with rfl | hw'
          · exact lt_of_lt_of_le (by omega) (le_max_left _ b)
          · exact lt_of_lt_of_le (hinv.1 w hw') (hB' b)
        refine ⟨⟨hsub _, hinv.2.1, hval.1, fun _ _ => Iff.rfl, hval.2.2.1, hval.2.2.2⟩,
          hB' _, fun w hw => ?_, Finset.Subset.refl _, Finset.Subset.refl _⟩
        have hne : w ≠ v := fun h => by subst h; have htm : st.bound ≤ tower m := hm.2.1; omega
        simp [hne]
      · exact ⟨hinv, le_refl _, fun _ _ => Iff.rfl, Finset.Subset.refl _, Finset.Subset.refl _⟩
    · simp only [h0, h1, ↓reduceIte]
      split_ifs with hF
      · set D := Classical.choose hF
        have hD : ValidExt23 st D := (Classical.choose_spec hF).1
        have hB : ∀ b, st.bound ≤ max (st.bound + 1) b := fun b =>
          le_trans (Nat.le_succ _) (le_max_left _ b)
        refine ⟨stateInv23_freeze hinv hD, hB _, fun w hw => ?_,
          Finset.Subset.refl _, Finset.Subset.refl _⟩
        exact ⟨fun h => (hD.2.1 w hw).mp h.2,
          fun h => ⟨lt_of_lt_of_le hw (hB _), (hD.2.1 w hw).mpr h⟩⟩
      · set hp := Classical.choose_spec
          (exists_prime_for_stage23 (max st.bound (st.bannedPrimes.sup id))
            (enumNPCandidate (s / 3)))
        set p := Classical.choose
          (exists_prime_for_stage23 (max st.bound (st.bannedPrimes.sup id))
            (enumNPCandidate (s / 3)))
        refine ⟨⟨fun w hw => Nat.lt_succ_of_lt (hinv.1 w hw), ?_,
          hinv.2.2.1, fun _ _ => Iff.rfl, hinv.2.2.2.2.1, ?_⟩,
          Nat.le_succ _, fun _ _ => Iff.rfl, Finset.Subset.refl _, Finset.subset_insert _ _⟩
        · intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact ⟨hp.1, hp.2.1⟩
          · exact hinv.2.1 q hq'
        · intro q hq k hk w hw
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · have hlt := hinv.1 w hw
            have hbp : st.bound < p := lt_of_le_of_lt (le_max_left _ _) hp.2.2.1
            have hpk : p ≤ p ^ k := le_trans (by simp) (Nat.pow_le_pow_right (by omega) hk)
            omega
          · exact hinv.2.2.2.2.2 q hq' k hk w hw

private theorem stage23Seq_inv (s : ℕ) :
    StateInv23 (stage23Seq s) ∧
    ∀ s' ≤ s, (stage23Seq s').bound ≤ (stage23Seq s).bound ∧
      (∀ w, w.length < (stage23Seq s').bound →
        (w ∈ (stage23Seq s).frozen ↔ w ∈ (stage23Seq s').frozen)) ∧
      (stage23Seq s').protectedTracks ⊆ (stage23Seq s).protectedTracks ∧
      (stage23Seq s').bannedPrimes ⊆ (stage23Seq s).bannedPrimes := by
  induction s with
  | zero =>
    refine ⟨stateInv23_init, fun s' hs' => ?_⟩
    have h0 : s' = 0 := by omega
    subst h0
    exact ⟨le_refl _, fun _ _ => Iff.rfl, Finset.Subset.refl _, Finset.Subset.refl _⟩
  | succ s ih =>
    have hstep := stage23Step_preserves s (stage23Seq s) ih.1
    refine ⟨hstep.1, fun s' hs' => ?_⟩
    rcases Nat.eq_or_lt_of_le hs' with rfl | hlt
    · exact ⟨le_refl _, fun _ _ => Iff.rfl, Finset.Subset.refl _, Finset.Subset.refl _⟩
    · have hprev := ih.2 s' (Nat.le_of_lt_succ hlt)
      exact ⟨hprev.1.trans hstep.2.1,
        fun w hw => (hstep.2.2.1 w (lt_of_lt_of_le hw hprev.1)).trans (hprev.2.1 w hw),
        hprev.2.2.1.trans hstep.2.2.2.1, hprev.2.2.2.trans hstep.2.2.2.2⟩

private theorem stage23Seq_bound_unbounded (B : ℕ) : ∃ s, B < (stage23Seq s).bound := by
  suffices h : ∀ k : ℕ, k ≤ (stage23Seq (3 * k)).bound by
    exact ⟨3 * (B + 1), by have := h (B + 1); omega⟩
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    have hle1 : (stage23Seq (3 * k)).bound ≤ (stage23Seq (3 * k + 2)).bound :=
      ((stage23Seq_inv (3 * k + 2)).2 (3 * k) (by omega)).1
    have hstep_gt : (stage23Seq (3 * k + 2)).bound < (stage23Seq (3 * k + 3)).bound := by
      change (stage23Seq (3 * k + 2)).bound <
        (stage23Step (3 * k + 2) (stage23Seq (3 * k + 2))).bound
      unfold stage23Step
      have hm0 : ¬(3 * k + 2) % 3 = 0 := by omega
      have hm1 : ¬(3 * k + 2) % 3 = 1 := by omega
      simp only [hm0, hm1, ↓reduceIte]
      split_ifs
      · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
      · exact Nat.lt_succ_self _
    have : 3 * (k + 1) = 3 * k + 3 := by omega
    rw [this]; omega

private theorem mem_oracle23_iff {s : ℕ} {w : List Bool} (hw : w.length < (stage23Seq s).bound) :
    w ∈ oracle23 ↔ w ∈ (stage23Seq s).frozen := by
  constructor
  · rintro ⟨s', hlt', hw'⟩
    rcases le_total s s' with hle | hle
    · exact (((stage23Seq_inv s').2 s hle).2.1 w hw).mp hw'
    · exact (((stage23Seq_inv s).2 s' hle).2.1 w hlt').mpr hw'
  · intro hw'; exact ⟨s, hw, hw'⟩

private theorem oracle23_validExt (s : ℕ) : ValidExt23 (stage23Seq s) oracle23 := by
  refine ⟨?_, fun w hw => mem_oracle23_iff hw, ?_, ?_⟩
  · intro w hw heven
    obtain ⟨s', hlt, hw'⟩ := hw
    exact (stage23Seq_inv s').1.2.2.1 w hw' heven
  · intro tb htb m hm u v hu hv huO hvO
    obtain ⟨s', hs'⟩ := stage23Seq_bound_unbounded (max (tower m) (stage23Seq s).bound)
    let S := max s s'
    have hlt_S : tower m < (stage23Seq S).bound :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hs')
        (((stage23Seq_inv S).2 s' (le_max_right _ _)).1)
    have htb_S : tb ∈ (stage23Seq S).protectedTracks :=
      ((stage23Seq_inv S).2 s (le_max_left _ _)).2.2.1 htb
    exact (stage23Seq_inv S).1.2.2.2.2.1 tb htb_S m hm u v hu hv
      ((mem_oracle23_iff (hu ▸ hlt_S)).mp huO) ((mem_oracle23_iff (hv ▸ hlt_S)).mp hvO)
  · intro p hp k hk w hw
    obtain ⟨s', hlt, hw'⟩ := hw
    let S := max s s'
    have hp_S : p ∈ (stage23Seq S).bannedPrimes :=
      ((stage23Seq_inv S).2 s (le_max_left _ _)).2.2.2 hp
    have hlt_S : w.length < (stage23Seq S).bound :=
      lt_of_lt_of_le hlt (((stage23Seq_inv S).2 s' (le_max_right _ _)).1)
    have hw_S : w ∈ (stage23Seq S).frozen :=
      (((stage23Seq_inv S).2 s' (le_max_right _ _)).2.1 w hlt).mpr hw'
    exact (stage23Seq_inv S).1.2.2.2.2.2 p hp_S k hk w hw_S

/-! ### Part 1: `¬HasCompleteDisjNPWithOracle oracle23` -/

private theorem no_complete_disjNP_oracle23 : ¬HasCompleteDisjNPWithOracle oracle23 := by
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
  have hV1_false : ¬∃ D, ValidExt23 (stage23Seq s0) D ∧
      ∃ x, x ∈ (enumNPCandidate i).lang D ∧ x ∈ (enumNPCandidate j).lang D := by
    intro hV1
    have hsucc : stage23Seq (s0 + 1) = stage23Step s0 (stage23Seq s0) := rfl
    unfold stage23Step at hsucc
    simp only [hs0_mod, ↓reduceIte, hs0_div, ij, Nat.unpair_pair, hV1, ↓reduceDIte] at hsucc
    set D := Classical.choose hV1
    set x := Classical.choose (Classical.choose_spec hV1).2
    have hxspec := Classical.choose_spec (Classical.choose_spec hV1).2
    have hagree : ∀ q : List Bool,
        q.length < max ((enumNPCandidate i).stepBound x.length)
          ((enumNPCandidate j).stepBound x.length) + 1 →
        (q ∈ oracle23 ↔ q ∈ D) := by
      intro q hq
      have hlt : q.length < (stage23Seq (s0 + 1)).bound := by
        rw [hsucc]; exact lt_of_lt_of_le hq (le_max_right _ _)
      have h1 := mem_oracle23_iff hlt
      rw [hsucc] at h1 hlt
      exact h1.trans ⟨fun h => h.2, fun h => ⟨hlt, h⟩⟩
    have hxMi : x ∈ (enumNPCandidate i).lang oracle23 := by
      obtain ⟨w, hacc⟩ := hxspec.1
      refine ⟨w, ((enumNPCandidate i).accepts_congr_queries fun q hq => ?_).mp hacc⟩
      exact (hagree q (lt_of_lt_of_le ((enumNPCandidate i).length_lt_of_mem_queries hacc.1 hq)
        (le_trans (le_max_left _ _) (Nat.le_succ _)))).symm
    have hxMj : x ∈ (enumNPCandidate j).lang oracle23 := by
      obtain ⟨w, hacc⟩ := hxspec.2
      refine ⟨w, ((enumNPCandidate j).accepts_congr_queries fun q hq => ?_).mp hacc⟩
      exact (hagree q (lt_of_lt_of_le ((enumNPCandidate j).length_lt_of_mem_queries hacc.1 hq)
        (le_trans (le_max_right _ _) (Nat.le_succ _)))).symm
    rw [hi, hMi] at hxMi; rw [hj, hMj] at hxMj
    exact Set.disjoint_left.mp hDisj hxMi hxMj
  let b0 := (stage23Seq s0).bound
  have hprot_s0 : (ij, b0) ∈ (stage23Seq (s0 + 1)).protectedTracks := by
    have hsucc : stage23Seq (s0 + 1) = stage23Step s0 (stage23Seq s0) := rfl
    unfold stage23Step at hsucc
    simp only [hs0_mod, ↓reduceIte, hs0_div, ij, Nat.unpair_pair, hV1_false, ↓reduceDIte] at hsucc
    rw [hsucc]; exact Finset.mem_insert_self _ _
  have hunif : ∀ n, isTowerOnTrack ij b0 n = true →
      ∀ u v, u.length = n → v.length = n → u ∈ oracle23 → v ∈ oracle23 → u.head? = v.head? := by
    intro n hn
    obtain ⟨m, _, rfl, _⟩ := (isTowerOnTrack_eq_true_iff ij b0 n).mp hn
    exact (oracle23_validExt (s0 + 1)).2.2.1 (ij, b0) hprot_s0 m hn
  obtain ⟨f, hf, hfYes, hfNo⟩ := hHard
    ⟨A_track ij b0 oracle23, B_track ij b0 oracle23, disjoint_A_track_B_track hunif⟩
    ⟨A_track_mem_NPWithOracle ij b0 oracle23, B_track_mem_NPWithOracle ij b0 oracle23⟩
  obtain ⟨Fr, hFr⟩ := exists_oracleCandidate_of_computableInPolyTimeWithOracle hf
  obtain ⟨r, hr⟩ := enumOracleCandidate_surjective Fr
  let k := Nat.pair ij r
  let s := 3 * k + 1
  have hs_gt : s0 + 1 ≤ s := by
    have := Nat.unpair_left_le k; rw [Nat.unpair_pair] at this; omega
  have hs_mod0 : ¬s % 3 = 0 := by omega
  have hs_mod1 : s % 3 = 1 := by omega
  have hs_div : s / 3 = k := by omega
  set hm := exists_large_track_tower23 ij (stage23Seq s).bound (enumOracleCandidate r)
    (enumNPCandidate i) (enumNPCandidate j)
  set m := Classical.choose hm
  have hmSpec := Classical.choose_spec hm
  set x := List.replicate (tower m) false
  set cF := (enumOracleCandidate r).clock (tower m)
  set ci := (enumNPCandidate i).stepBound cF
  set cj := (enumNPCandidate j).stepBound cF
  set D0 := (stage23Seq s).frozen
  have htrack_m : isTowerOnTrack ij b0 (tower m) = true := by
    rw [isTowerOnTrack_eq_true_iff]
    have hb0_le : b0 ≤ (stage23Seq s).bound := ((stage23Seq_inv s).2 s0 (by omega)).1
    exact ⟨m, hb0_le.trans hmSpec.2.1, rfl, hmSpec.1⟩
  have hx_track : trackTest ij b0 x = true := by
    simp only [trackTest_eq, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', x,
      List.length_replicate, htrack_m, and_true]
    intro b hb; simp [List.eq_of_mem_replicate hb]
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
    have hDuv_valid : ValidExt23 (stage23Seq s0) Duv := by
      have hinvS := (stage23Seq_inv s).1
      have hmono0 := (stage23Seq_inv s).2 s0 (by omega)
      have huv_ge : (stage23Seq s).bound ≤ tower m := hmSpec.2.1
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro w hw heven
        rcases Set.mem_insert_iff.mp hw with hwu | hw'
        · exact ⟨m, hwu ▸ (hUmem u huU).1⟩
        · rcases Set.mem_insert_iff.mp hw' with hwv | hw''
          · exact ⟨m, hwv ▸ (hVmem v hvV).1⟩
          · exact hinvS.2.2.1 w hw'' heven
      · intro w hw
        have hw_s : w.length < (stage23Seq s).bound := lt_of_lt_of_le hw hmono0.1
        have hwu : w ≠ u := fun h => by have := (hUmem u huU).1; rw [h] at hw_s; omega
        have hwv : w ≠ v := fun h => by have := (hVmem v hvV).1; rw [h] at hw_s; omega
        simp only [Duv, Set.mem_insert_iff, hwu, hwv, false_or]
        exact hmono0.2.1 w hw
      · intro tb htb m' hm' u₁ u₂ hu₁ hu₂ h1 h2
        have htb_lt : tb.1 < ij := by
          have hgen : ∀ n : ℕ, ∀ p ∈ (stage23Seq n).protectedTracks, 3 * p.1 < n := by
            intro n
            induction n with
            | zero => intro p hp; exact False.elim (Finset.notMem_empty _ hp)
            | succ n ihn =>
              intro p hp
              change p ∈ (stage23Step n (stage23Seq n)).protectedTracks at hp
              unfold stage23Step at hp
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
        exact hinvS.2.2.2.2.1 tb (hmono0.2.2.1 htb) m' hm' u₁ u₂ hu₁ hu₂ h1' h2'
      · intro p hp k' hk' w hw
        have hp_s : p ∈ (stage23Seq s).bannedPrimes := hmono0.2.2.2 hp
        have hpSpec := hinvS.2.1 p hp_s
        have hodd := prime_pow_odd23 hpSpec.1 hpSpec.2 (k := k')
        have hev := even_tower m
        rcases Set.mem_insert_iff.mp hw with hwu | hw'
        · have := hwu ▸ (hUmem u huU).1; omega
        · rcases Set.mem_insert_iff.mp hw' with hwv | hw''
          · have := hwv ▸ (hVmem v hvV).1; omega
          · exact hinvS.2.2.2.2.2 p hp_s k' hk' w hw''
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
  have hsucc : stage23Seq (s + 1) = stage23Step s (stage23Seq s) := rfl
  unfold stage23Step at hsucc
  simp only [hs_mod0, ↓reduceIte] at hsucc
  simp only [hs_mod1, ↓reduceIte, hs_div, k, ij, Nat.unpair_pair] at hsucc
  split_ifs at hsucc with hA_ex hB_ex
  · set u := Classical.choose hA_ex
    have huSpec : u.length = tower m ∧ u.head? = some false ∧
        (enumOracleCandidate r).eval (insert u D0) x ∉
          (enumNPCandidate i).lang (insert u D0) := Classical.choose_spec hA_ex
    have hB_eq : (stage23Seq (s + 1)).bound = max (tower m + 1) (max cF ci + 1) := by rw [hsucc]
    have hF_eq : (stage23Seq (s + 1)).frozen = insert u D0 := by rw [hsucc]
    have huO : u ∈ oracle23 := by
      rw [mem_oracle23_iff (s := s + 1)
        (by rw [hB_eq, huSpec.1]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))]
      rw [hF_eq]; exact Set.mem_insert _ _
    have hxA : x ∈ A_track ij b0 oracle23 :=
      ⟨hx_track, u, by simpa [x] using huSpec.1, huSpec.2.1, huO⟩
    have hfxA : f x ∈ A := hfYes hxA
    have hfx_eq : f x = (enumOracleCandidate r).eval (insert u D0) x := by
      have h1 : f x = (enumOracleCandidate r).eval oracle23 x := by
        simpa [hr, encBits_apply] using (hFr x).symm
      rw [h1]
      apply (enumOracleCandidate r).eval_congr_queries x
      intro q hq
      have hql : q.length < (stage23Seq (s + 1)).bound := by
        rw [hB_eq]
        have := (enumOracleCandidate r).length_lt_of_mem_queries hq
        have hcF : (enumOracleCandidate r).clock x.length = cF := by simp [cF, x]
        omega
      rw [mem_oracle23_iff hql, hF_eq]
    rw [hfx_eq, ← hMi, ← hi] at hfxA
    obtain ⟨w, hacc⟩ := hfxA
    apply huSpec.2.2
    refine ⟨w, ((enumNPCandidate i).accepts_congr_queries fun q hq => ?_).mp hacc⟩
    have hlenY : ((enumOracleCandidate r).eval (insert u D0) x).length ≤ cF := by
      simpa [cF, x] using (enumOracleCandidate r).length_eval_le_clock (insert u D0) x
    have hql : q.length < (stage23Seq (s + 1)).bound := by
      rw [hB_eq]
      have := (enumNPCandidate i).length_lt_of_mem_queries hacc.1 hq
      have hsb := (enumNPCandidate i).stepBound_mono hlenY
      omega
    rw [mem_oracle23_iff hql, hF_eq]
  · set v := Classical.choose hB_ex
    have hvSpec : v.length = tower m ∧ v.head? = some true ∧
        (enumOracleCandidate r).eval (insert v D0) x ∉
          (enumNPCandidate j).lang (insert v D0) := Classical.choose_spec hB_ex
    have hB_eq : (stage23Seq (s + 1)).bound = max (tower m + 1) (max cF cj + 1) := by rw [hsucc]
    have hF_eq : (stage23Seq (s + 1)).frozen = insert v D0 := by rw [hsucc]
    have hvO : v ∈ oracle23 := by
      rw [mem_oracle23_iff (s := s + 1)
        (by rw [hB_eq, hvSpec.1]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))]
      rw [hF_eq]; exact Set.mem_insert _ _
    have hxB : x ∈ B_track ij b0 oracle23 :=
      ⟨hx_track, v, by simpa [x] using hvSpec.1, hvSpec.2.1, hvO⟩
    have hfxB : f x ∈ B := hfNo hxB
    have hfx_eq : f x = (enumOracleCandidate r).eval (insert v D0) x := by
      have h1 : f x = (enumOracleCandidate r).eval oracle23 x := by
        simpa [hr, encBits_apply] using (hFr x).symm
      rw [h1]
      apply (enumOracleCandidate r).eval_congr_queries x
      intro q hq
      have hql : q.length < (stage23Seq (s + 1)).bound := by
        rw [hB_eq]
        have := (enumOracleCandidate r).length_lt_of_mem_queries hq
        have hcF : (enumOracleCandidate r).clock x.length = cF := by simp [cF, x]
        omega
      rw [mem_oracle23_iff hql, hF_eq]
    rw [hfx_eq, ← hMj, ← hj] at hfxB
    obtain ⟨w, hacc⟩ := hfxB
    apply hvSpec.2.2
    refine ⟨w, ((enumNPCandidate j).accepts_congr_queries fun q hq => ?_).mp hacc⟩
    have hlenY : ((enumOracleCandidate r).eval (insert v D0) x).length ≤ cF := by
      simpa [cF, x] using (enumOracleCandidate r).length_eval_le_clock (insert v D0) x
    have hql : q.length < (stage23Seq (s + 1)).bound := by
      rw [hB_eq]
      have := (enumNPCandidate j).length_lt_of_mem_queries hacc.1 hq
      have hsb := (enumNPCandidate j).stepBound_mono hlenY
      omega
    rw [mem_oracle23_iff hql, hF_eq]
  · exfalso; rcases hFailOr with h | h <;> contradiction

/-! ### Part 2: `UnionClosedNPCWithOracle oracle23` (`H_union`) -/

private theorem unionClosed_K_or_oracle23 {B : Set (List Bool)}
    (hB : B ∈ NPWithOracle oracle23 encBits) (hdisj : Disjoint (K_or oracle23) B) :
    NPCompleteWithOracle oracle23 encBits (K_or oracle23 ∪ B) := by
  classical
  obtain ⟨Mi, hMi⟩ := exists_npCandidate_of_mem_NPWithOracle hB
  obtain ⟨i, hi⟩ := enumNPCandidate_surjective Mi
  have hlang : (enumNPCandidate i).lang oracle23 = B := by rw [hi, hMi]
  let s := 3 * i + 2
  have hs0 : ¬s % 3 = 0 := by omega
  have hs1 : ¬s % 3 = 1 := by omega
  have hsdiv : s / 3 = i := by omega
  set st := stage23Seq s
  have hNoForce : ¬∃ D, ValidExt23 st D ∧ ∃ x, x ∈ K_or D ∧ x ∈ (enumNPCandidate i).lang D := by
    intro hF
    have hsucc : stage23Seq (s + 1) = stage23Step s st := rfl
    unfold stage23Step at hsucc
    simp only [hs0, hs1, ↓reduceIte, hsdiv, hF, ↓reduceDIte] at hsucc
    set D := Classical.choose hF
    set x := Classical.choose (Classical.choose_spec hF).2
    have hxspec := Classical.choose_spec (Classical.choose_spec hF).2
    have hB_eq : (stage23Seq (s + 1)).bound =
        max (st.bound + 1) (max (x.length + 1) ((enumNPCandidate i).stepBound x.length + 1)) := by
      rw [hsucc]
    have hagree : ∀ q : List Bool,
        q.length < max (x.length + 1) ((enumNPCandidate i).stepBound x.length + 1) →
        (q ∈ oracle23 ↔ q ∈ D) := by
      intro q hq
      have hlt : q.length < (stage23Seq (s + 1)).bound := by
        rw [hB_eq]; exact lt_of_lt_of_le hq (le_max_right _ _)
      have h1 := mem_oracle23_iff hlt
      rw [hsucc] at h1 hlt
      exact h1.trans ⟨fun h => h.2, fun h => ⟨hlt, h⟩⟩
    have hxK : x ∈ K_or oracle23 :=
      (K_or_local fun q hq =>
        hagree q (lt_of_lt_of_le (Nat.lt_succ_of_lt hq) (le_max_left _ _))).mpr hxspec.1
    have hxB : x ∈ B := by
      rw [← hlang]
      obtain ⟨w, hacc⟩ := hxspec.2
      refine ⟨w, ((enumNPCandidate i).accepts_congr_queries fun q hq => ?_).mp hacc⟩
      exact (hagree q (lt_of_lt_of_le
        (Nat.lt_succ_of_lt ((enumNPCandidate i).length_lt_of_mem_queries hacc.1 hq))
        (le_max_right _ _))).symm
    exact Set.disjoint_left.mp hdisj hxK hxB
  set hp := Classical.choose_spec
    (exists_prime_for_stage23 (max st.bound (st.bannedPrimes.sup id)) (enumNPCandidate i))
  set p := Classical.choose
    (exists_prime_for_stage23 (max st.bound (st.bannedPrimes.sup id)) (enumNPCandidate i))
  have hp_mem : p ∈ (stage23Seq (s + 1)).bannedPrimes := by
    have hsucc : stage23Seq (s + 1) = stage23Step s st := rfl
    unfold stage23Step at hsucc
    simp only [hs0, hs1, ↓reduceIte, hsdiv, hNoForce, ↓reduceDIte] at hsucc
    rw [hsucc]; exact Finset.mem_insert_self _ _
  have hno_pk : ∀ k ≥ 1, ∀ z ∈ oracle23, z.length ≠ p ^ k :=
    (oracle23_validExt (s + 1)).2.2.2 p hp_mem
  let f : List Bool → List Bool := fun u =>
    encList encBits [vWord12 (nextPrimePow p u.length), u]
  have hf_poly : ComputableInPolyTime f encBits encBits := by
    have hv : ComputableInPolyTime (fun u : List Bool => vWord12 (nextPrimePow p u.length))
        encBits encBits :=
      computableInPolyTime_vWord12.comp
        ((computableInPolyTime_nextPrimePow23 p).comp ComputableInPolyTime.length_bits)
    exact (ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.frame.comp hv)
      (ComputableInPolyTime.frame.comp ComputableInPolyTime.id')).of_enc_eq fun u => by
        change f u = frame (vWord12 (nextPrimePow p u.length)) ++ frame u
        simp [f, encList_cons, encList_nil, encBits_apply]
  have hred : PolyTimeReducibleWithOracle oracle23 encBits encBits
      (K oracle23) (K_or oracle23 ∪ B) := by
    refine ⟨f, hf_poly.computableInPolyTimeWithOracle oracle23, fun u => ?_⟩
    obtain ⟨k, hk, hpow, hule, _⟩ := nextPrimePow_spec (by have := hp.2.1; omega : 2 ≤ p) u.length
    have hfu_eq : f u = encList encBits (vWord12 (p ^ k) :: [u]) := by simp [f, hpow]
    have hv_notK : vWord12 (p ^ k) ∉ K oracle23 := by
      rw [vWord12_mem_K_iff]
      rintro ⟨w, hwO, hwlen⟩
      exact hno_pk k hk w hwO hwlen
    have hfu_len : (f u).length ≤ (2 * CV12 + 3) * (p ^ k + 1) ^ eV12 := by
      have hfl : (f u).length = 2 * (vWord12 (p ^ k)).length + 1 + (2 * u.length + 1) := by
        simp [hfu_eq, encList_cons, encList_nil, length_frame, encBits_apply]
      have hvle := length_vWord12_le (p ^ k)
      have hpk_ge : 1 ≤ p ^ k := Nat.one_le_pow k p (by have := hp.2.1; omega)
      have heV := two_le_eV12
      have hsq : (p ^ k + 1) ^ 2 ≤ (p ^ k + 1) ^ eV12 :=
        Nat.pow_le_pow_right (by omega) heV
      have h2u : 2 * u.length + 2 ≤ (p ^ k + 1) ^ 2 := by nlinarith
      nlinarith
    have hfu_notB : f u ∉ B := by
      intro hmem
      rw [← hlang] at hmem
      obtain ⟨w, hacc⟩ := hmem
      let Q : Finset (List Bool) := ((enumNPCandidate i).queries oracle23 (f u) w).toFinset
      have hQ_lt : Q.card < 2 ^ (p ^ k) :=
        lt_of_le_of_lt
          ((List.toFinset_card_le _).trans
            (((enumNPCandidate i).length_queries_le _ hacc.1).trans
              ((enumNPCandidate i).stepBound_mono hfu_len)))
          (hp.2.2.2 k hk)
      obtain ⟨qbar, hqbar_len, hqbar_notQ⟩ := exists_word_of_length_notMem hQ_lt
      let D' : Set (List Bool) := insert qbar oracle23
      have hD'_valid : ValidExt23 st D' := by
        have hO_val := oracle23_validExt s
        have hodd := prime_pow_odd23 hp.1 hp.2.1 (k := k)
        have hpk_ge : p ≤ p ^ k :=
          le_trans (by simp) (Nat.pow_le_pow_right (by have := hp.2.1; omega) hk)
        have hst_lt : st.bound < p := lt_of_le_of_lt (le_max_left _ _) hp.2.2.1
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro z hz heven
          rcases Set.mem_insert_iff.mp hz with rfl | hz'
          · omega
          · exact hO_val.1 z hz' heven
        · intro z hz
          have hne : z ≠ qbar := fun h => by subst h; omega
          simp only [D', Set.mem_insert_iff, hne, false_or]
          exact hO_val.2.1 z hz
        · intro tb htb m' hm' u₁ u₂ hu₁ hu₂ h1 h2
          have hev := even_tower m'
          have h1ne : u₁ ≠ qbar := fun h => by subst h; omega
          have h2ne : u₂ ≠ qbar := fun h => by subst h; omega
          exact hO_val.2.2.1 tb htb m' hm' u₁ u₂ hu₁ hu₂
            ((Set.mem_insert_iff.mp h1).resolve_left h1ne)
            ((Set.mem_insert_iff.mp h2).resolve_left h2ne)
        · intro p' hp' k' hk' z hz
          rcases Set.mem_insert_iff.mp hz with rfl | hz'
          · have hp'_le : p' ≤ st.bannedPrimes.sup id := Finset.le_sup (f := id) hp'
            have hp'_lt : p' < p := lt_of_le_of_lt (le_trans hp'_le (le_max_right _ _)) hp.2.2.1
            have hp'_prime := ((stage23Seq_inv s).1.2.1 p' hp').1
            rw [hqbar_len]
            exact prime_pow_ne_of_ne hp.1 hp'_prime (by omega) hk
          · exact hO_val.2.2.2 p' hp' k' hk' z hz'
      have hfu_in_K : f u ∈ K_or D' := by
        rw [hfu_eq, encList_mem_K_or_iff]
        refine ⟨vWord12 (p ^ k), by simp, ?_⟩
        rw [vWord12_mem_K_iff]
        exact ⟨qbar, Set.mem_insert _ _, hqbar_len⟩
      have hfu_in_M : f u ∈ (enumNPCandidate i).lang D' := by
        refine ⟨w, ((enumNPCandidate i).accepts_congr_queries fun q hq => ?_).mp hacc⟩
        have hne : q ≠ qbar := fun h => hqbar_notQ (List.mem_toFinset.mpr (h ▸ hq))
        simp [D', hne]
      exact hNoForce ⟨D', hD'_valid, f u, hfu_in_K, hfu_in_M⟩
    rw [Set.mem_union, hfu_eq, encList_mem_K_or_iff]
    constructor
    · intro huK; left; exact ⟨u, by simp, huK⟩
    · rintro (⟨x, hx, hxK⟩ | hBmem)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact absurd hxK hv_notK
        · exact hxK
      · exact absurd (hfu_eq ▸ hBmem) hfu_notB
  refine ⟨NPWithOracle_union (K_or_mem_NPWithOracle oracle23) hB, fun β encB L hL => ?_⟩
  exact ((K_npCompleteWithOracle oracle23).2 encB L hL).trans hred

private theorem unionClosedNPCWithOracle_oracle23 : UnionClosedNPCWithOracle oracle23 := by
  intro A B hA hB hdisj
  obtain ⟨f, hf, hred⟩ := hA.2 encBits (K_or oracle23) (K_or_mem_NPWithOracle oracle23)
  let B' : Set (List Bool) := f ⁻¹' B
  have hB'_NP : B' ∈ NPWithOracle oracle23 encBits :=
    PolyTimeReducibleWithOracle.mem_NPWithOracle ⟨f, hf, fun _ => Iff.rfl⟩ hB
  have hdisj' : Disjoint (K_or oracle23) B' := by
    rw [Set.disjoint_left]
    intro x hxK hxB'
    exact Set.disjoint_left.mp hdisj ((hred x).mp hxK) hxB'
  have hcomp := unionClosed_K_or_oracle23 hB'_NP hdisj'
  have hredU : PolyTimeReducibleWithOracle oracle23 encBits encBits
      (K_or oracle23 ∪ B') (A ∪ B) :=
    ⟨f, hf, fun x => by simp only [Set.mem_union, B', Set.mem_preimage, hred x]⟩
  exact ⟨NPWithOracle_union hA.1 hB, fun β encB L hL => (hcomp.2 encB L hL).trans hredU⟩

/-! ### Theorem 23 -/

/-- **Theorem 23**: There exists an oracle `O` relative to which:
1. `DisjNP^O` has no `≤_m^{pp,O}`-complete pair (and hence `¬HasOptimalPPSWithOracle O`), and
2. for every `NP^O`-complete `A` and every `B ∈ NP^O` disjoint from `A`, `A ∪ B` is
   `NP^O`-complete (`UnionClosedNPCWithOracle O`, i.e., `H_union^O`). -/
theorem theorem_23 :
    ∃ O : Set (List Bool),
      ¬HasCompleteDisjNPWithOracle O ∧
      ¬HasOptimalPPSWithOracle O ∧
      UnionClosedNPCWithOracle O :=
  ⟨oracle23, no_complete_disjNP_oracle23,
    fun h => no_complete_disjNP_oracle23 (hasCompleteDisjNPWithOracle_of_hasOptimalPPSWithOracle h),
    unionClosedNPCWithOracle_oracle23⟩

end Papers.lipics_stacs_2020_9
