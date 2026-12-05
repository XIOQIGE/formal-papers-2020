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

public import Papers.lipics_stacs_2020_9.OracleOptimalUnionExt
public import Papers.lipics_stacs_2020_9.ProofSystems
import Papers.lipics_stacs_2020_9.OracleUP
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Section 4.2: Oracle With P-Optimal Proof Systems and `H_union` (Theorem 12)

Completes the proof of **Theorem 12** using the stage construction (`OracleOptimalUnionStage.lean`)
and finite dependency-chain extension lemma (`OracleOptimalUnionExt.lean`):

* **Claim 18** (`claim_18`): when stage `4 * i + 1` chooses prime `p ≥ 41`, `M_i^O` rejects every
  sufficiently short `encList encBits (vWord12 (p ^ k) :: xs)`.
* **Claim 19** (`claim_19`): for every `B ∈ NP^O` disjoint from `K_∨^O`, `K_∨^O ∪ B` is
  `NP^O`-complete.
* **Claim 20** (`claim_20`, `unionClosedNPCWithOracle_oracleOptUnion`): `H_union^O` holds.
* **Claim 21** (`claim_21`, `hasPOptimalPPSWithOracle_oracleOptUnion`): `overline{K_∨^O}` has a
  `P^O`-optimal proof system, so `HasPOptimalPPSWithOracle O` (and `HasOptimalPPSWithOracle O`)
  hold.
* **Refutations of the converses of Köbler–Messner–Torán (Eqs. 5–6)**:
  `tallyNEELang_notMem_coNEEWithOracle` (`NEE^O ∩ TALLY ⊈ coNEE^O`) and
  `tallyNEELang_notMem_EEWithOracle` (`NEE^O ∩ TALLY ⊈ EE^O`).
* **`theorem_12`**: full statement of Theorem 12 (with both `coNEE` and `EE` separations).
-/

public section

namespace Papers.lipics_stacs_2020_9

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapePTM Probability

/-! ### Helper: polynomial-time computation of the next power `p ^ k ≥ n` -/

/-- Minimal power `p ^ k ≥ n` (`k ≥ 1`), computed by `n` guarded multiplications by `p`. -/
@[expose] def nextPrimePow (p n : ℕ) : ℕ :=
  (fun a => if a < n then p * a else a)^[n] p

theorem nextPrimePow_spec {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    ∃ k ≥ 1, nextPrimePow p n = p ^ k ∧ n ≤ nextPrimePow p n ∧ nextPrimePow p n ≤ p * max 1 n := by
  have hinv : ∀ m : ℕ,
      let a := (fun a => if a < n then p * a else a)^[m] p
      (∃ k ≥ 1, a = p ^ k) ∧ a ≤ p * max 1 n ∧ (m < a ∨ n ≤ a) := by
    intro m
    induction m with
    | zero =>
      simp only [Function.iterate_zero_apply]
      refine ⟨⟨1, le_refl 1, by simp⟩, ?_, Or.inl (by omega)⟩
      have : 1 ≤ max 1 n := le_max_left 1 n
      nlinarith
    | succ m ih =>
      simp only [Function.iterate_succ_apply']
      set a := (fun a => if a < n then p * a else a)^[m] p
      rcases ih with ⟨⟨k, hk, haeq⟩, hale, hma⟩
      split_ifs with hlt
      · refine ⟨⟨k + 1, by omega, by rw [haeq, pow_succ, Nat.mul_comm]⟩, ?_, ?_⟩
        · have : a ≤ max 1 n := le_trans (Nat.le_of_lt hlt) (le_max_right 1 n)
          exact Nat.mul_le_mul_left p this
        · rcases hma with hltm | hge
          · left; nlinarith
          · omega
      · exact ⟨⟨k, hk, haeq⟩, hale, Or.inr (by omega)⟩
  rcases hinv n with ⟨⟨k, hk, hpow⟩, hle, hcmp⟩
  dsimp only [nextPrimePow]
  exact ⟨k, hk, hpow, by omega, hle⟩

private theorem computableInPolyTime_nextPrimePow (p : ℕ) :
    ComputableInPolyTime (nextPrimePow p) encUnary encUnary := by
  have hstep : ComputableInPolyTime (fun x : ℕ × ℕ => if x.2 < x.1 then p * x.2 else x.2)
      (encPair encUnary encUnary) encUnary := by
    have hcond : ComputableInPolyTime (fun x : ℕ × ℕ => decide (x.2 < x.1))
        (encPair encUnary encUnary) encBool :=
      ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.snd _ _).prod (.fst _ _))
    have hthen : ComputableInPolyTime (fun x : ℕ × ℕ => p * x.2)
        (encPair encUnary encUnary) encUnary :=
      ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const p).prod (.snd _ _))
    exact (ComputableInPolyTime.ite hcond hthen (.snd _ _)).of_enc_eq fun x => by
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

/-! ### Helper: `OracleOptUnion` agreement with finite stages -/

private theorem K_or_oracleOptUnion_iff {s : ℕ} {z : List Bool}
    (hz : Ladner.index z ≤ (optStageSeq s).w.length) :
    z ∈ K_or oracleOptUnion ↔ z ∈ K_or (partSet (optStageSeq s).w) := by
  apply K_or_local
  intro q hq
  exact mem_oracleOptUnion_iff (lt_of_lt_of_le (index_lt_of_length_lt hq) hz)

private theorem exists_stage_for_bounds (s₀ B : ℕ) :
    ∃ J, s₀ ≤ J ∧ B < (optStageSeq J).w.length := by
  refine ⟨max s₀ (B + 1), le_max_left _ _, ?_⟩
  have h1 : B + 1 ≤ max s₀ (B + 1) := le_max_right _ _
  have h2 := (optStageSeq (max s₀ (B + 1))).hwLen
  omega

private theorem query_weight_le_sq {qs : List (List Bool)} {B : ℕ}
    (hlen : qs.length ≤ B) (hqlen : ∀ q ∈ qs, q.length < B) :
    qs.toFinset.sum (fun q => q.length + 1) ≤ (B + 1) ^ 2 := by
  have h1 : qs.toFinset.sum (fun q => q.length + 1) ≤ qs.toFinset.sum (fun _ => B + 1) := by
    refine Finset.sum_le_sum fun q hq => ?_
    have := hqlen q (List.mem_toFinset.mp hq)
    omega
  rw [Finset.sum_const, smul_eq_mul] at h1
  have hcard : qs.toFinset.card ≤ B := le_trans (List.toFinset_card_le qs) hlen
  have hmul : qs.toFinset.card * (B + 1) ≤ (B + 1) * (B + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-! ### Claim 18: `M_i^O` rejects `⟨v_{p^k}, xs⟩` when stage `4 * i + 1` chooses prime `p` -/

/-- **Claim 18**: if `M_i = enumNPCandidateLarge i` has `M_i.totalDeg ≤ i` and stage `s = 4 * i + 1`
chooses prime `p > 0`, then for every `k ≥ 1` and every `xs` with
`u' = encList encBits (vWord12 (p ^ k) :: xs)` of length `≤ (2 * CV12 + 3) * (p ^ k + 1) ^ eV12`,
`M_i^O` rejects `u'`. -/
theorem claim_18 {i : ℕ} (hdeg : (enumNPCandidateLarge i).totalDeg ≤ i)
    {p : ℕ} (hp_val : (optStageStep (4 * i + 1) (optStageSeq (4 * i + 1))).val = p)
    (hp_pos : 0 < p) {k : ℕ} (hk : 1 ≤ k) (xs : List (List Bool))
    (hlen : (encList encBits (vWord12 (p ^ k) :: xs)).length ≤
      (2 * CV12 + 3) * (p ^ k + 1) ^ eV12) :
    encList encBits (vWord12 (p ^ k) :: xs) ∉
      (enumNPCandidateLarge i).lang oracleOptUnion := by
  set s := 4 * i + 1
  set st := optStageSeq s
  set M := enumNPCandidateLarge i
  set u' := encList encBits (vWord12 (p ^ k) :: xs)
  have hsdiv : s / 4 = i := by omega
  have hspec := (optStageStep s st).hspec1 (by omega)
  rw [hp_val, hsdiv] at hspec
  rcases hspec with rfl | ⟨hpPrime, hp41, hstW_lt, hstT_lt, hNo4b, hDegBounds⟩
  · omega
  obtain ⟨hCardBnd, hStep3Bnd⟩ := hDegBounds hdeg
  rintro ⟨u, hacc⟩
  -- Pick stage `J ≥ s + 1` deciding `u'`, all words of length `p ^ k`, and `M`'s queries.
  obtain ⟨J, hJge, hJlen⟩ := exists_stage_for_bounds (s + 1)
    (max (Ladner.index u') (max (2 ^ (p ^ k + 1)) (2 ^ (M.stepBound u'.length + 1))))
  have hJ_u' : Ladner.index u' < (optStageSeq J).w.length :=
    lt_of_le_of_lt (le_max_left _ _) hJlen
  have hJ_pk : 2 ^ (p ^ k + 1) < (optStageSeq J).w.length :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hJlen
  have hJ_sb : 2 ^ (M.stepBound u'.length + 1) < (optStageSeq J).w.length :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hJlen
  have hagree_q : ∀ q ∈ M.queries oracleOptUnion u' u,
      q ∈ oracleOptUnion ↔ q ∈ partSet (optStageSeq J).w := by
    intro q hq
    have hql : q.length < M.stepBound u'.length := M.length_lt_of_mem_queries hacc.1 hq
    have hqi : Ladner.index q < 2 ^ (M.stepBound u'.length + 1) :=
      lt_of_lt_of_le (index_lt_two_pow_succ q) (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact mem_oracleOptUnion_iff (lt_trans hqi hJ_sb)
  have hacc_J : M.accepts (partSet (optStageSeq J).w) u' u :=
    (M.accepts_congr_queries hagree_q).mp hacc
  let Q₀ : Finset (List Bool) := (M.queries (partSet (optStageSeq J).w) u' u).toFinset
  have hQ₀_wt : Q₀.sum (fun q => q.length + 1) ≤ stagePrimeThreshold i (p ^ k) := by
    have h1 := query_weight_le_sq
      (M.length_queries_le (partSet (optStageSeq J).w) hacc_J.1)
      (fun q hq => M.length_lt_of_mem_queries hacc_J.1 hq)
    have h2 : M.stepBound u'.length ≤ M.stepBound ((2 * CV12 + 3) * (p ^ k + 1) ^ eV12) :=
      M.stepBound_mono hlen
    rw [stagePrimeThreshold_eq]
    dsimp only [M] at h1 h2 ⊢
    exact le_trans h1 (Nat.pow_le_pow_left (by omega) 2)
  have hTarget_valid : ∀ w : List Bool, IsTValid st.t w →
      (Ladner.word w.length).length = p ^ k → IsTValid st.t (w ++ [true]) := by
    intro w hw hwlen
    refine claim_17_4_prime st.hT hw hpPrime hp41 hk ?_ hwlen
    intro s' hs' _ heq
    have := getElem_le_listMax hs'
    omega
  have hV2_ban : ∀ (s' : ℕ) (hs' : s' < st.t.length), s' % 4 = 0 → st.t[s'] = 0 →
      ∀ x y, codeword (s' / 4) x y ∈ partSet (optStageSeq J).w →
        (codeword (s' / 4) x y).length < p := by
    intro s' hs' h0 hz x y hmem
    have hs'_lt_s : s' < s := by rw [st.htLen] at hs'; exact hs'
    have hs_lt_J : s < (optStageSeq J).t.length := by rw [(optStageSeq J).htLen]; omega
    have hts_eq : (optStageSeq J).t[s]'hs_lt_J = p := by
      rw [optStageSeq_t_getElem_of_le (Nat.lt_succ_self s) hJge, optStageSeq_t_at_step s, hp_val]
    have hts'_eq : (optStageSeq J).t[s']'(lt_trans hs'_lt_s hs_lt_J) = 0 := by
      have h1 := optStageSeq_t_getElem_of_le hs'_lt_s (by omega : s ≤ J)
      rw [h1]
      exact hz
    have hV4 := ((optStageSeq J).hw.2.2.2.1 s hs_lt_J (by omega)).1 (by rw [hts_eq]; exact hp_pos)
    have hres := hV4.2 s' (lt_trans hs'_lt_s hs_lt_J) hs'_lt_s h0 hts'_eq x y hmem
    rwa [hts_eq] at hres
  have hAllLen : ∀ q : List Bool, q.length = p ^ k → Ladner.index q < (optStageSeq J).w.length := by
    intro q hql
    have hqi : Ladner.index q < 2 ^ (p ^ k + 1) := by rw [← hql]; exact index_lt_two_pow_succ q
    exact lt_trans hqi hJ_pk
  have hCard : 2 * Q₀.sum (fun q => q.length + 1) < 2 ^ (p ^ k) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 hQ₀_wt) (hCardBnd k hk)
  have hStep3 : ∀ j : ℕ, s ≤ 4 * j →
      Q₀.sum (fun q => q.length + 1) ≤ 2 * (max 2 (p ^ k)) ^ (4 * (j + 1) * (eV12 + 1)) := by
    intro j hj
    exact le_trans hQ₀_wt (Nat.le_of_lt (hStep3Bnd k hk j (by omega)))
  obtain ⟨w', hpre', hw'_val, hw'_len, ⟨qbar, hqbar_mem, hqbar_len⟩, hagreeQ₀⟩ :=
    extend_with_planted_word st (le_self_pow₀ (by omega) (by omega)) hstW_lt hstT_lt
      hTarget_valid (optStageSeq_w_prefix_of_le (by omega : s ≤ J))
      (optStageSeq_isTValid_of_le (by omega : s ≤ J)) hV2_ban hAllLen Q₀ hCard hStep3
  apply hNo4b
  refine ⟨w', hpre', hw'_val, u', u, by omega, ?_, ?_, ?_⟩
  · rw [cons_mem_K_or_iff]
    left
    rw [vWord12_mem_K_iff]
    exact ⟨qbar, hqbar_mem, hqbar_len⟩
  · exact (M.accepts_congr_queries (fun q hq =>
      (hagreeQ₀ q (List.mem_toFinset.mpr hq)).symm)).mp hacc_J
  · intro q hq
    have hql : q.length < M.stepBound u'.length := M.length_lt_of_mem_queries hacc_J.1 hq
    have hqi : Ladner.index q < 2 ^ (M.stepBound u'.length + 1) :=
      lt_of_lt_of_le (index_lt_two_pow_succ q) (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega

/-! ### Claims 19 & 20: `H_union` relative to `oracleOptUnion` -/

/-- **Claim 19**: for every `B ∈ NP^O` disjoint from `K_∨^O`, `K_∨^O ∪ B` is `NP^O`-complete. -/
theorem claim_19 {B : Set (List Bool)} (hB : B ∈ NPWithOracle oracleOptUnion encBits)
    (hdisj : Disjoint (K_or oracleOptUnion) B) :
    NPCompleteWithOracle oracleOptUnion encBits (K_or oracleOptUnion ∪ B) := by
  obtain ⟨mc, hmc⟩ := exists_npCandidate_of_mem_NPWithOracle hB
  obtain ⟨i, hdeg, hi⟩ := exists_index_ge_totalDeg_enumNPCandidateLarge mc
  have hlang : (enumNPCandidateLarge i).lang oracleOptUnion = B := by rw [hi, hmc]
  set s := 4 * i + 1
  set st := optStageSeq s
  have hsdiv : s / 4 = i := by omega
  have hspec := (optStageStep s st).hspec1 (by omega)
  rw [hsdiv] at hspec
  set p := (optStageStep s st).val
  rcases hspec with hp0 | ⟨hpPrime, hp41, _, _, _, _⟩
  · -- Impossible: `ForceV4b i (optStageSeq (s + 1)).w` contradicts `Disjoint (K_or O) B`!
    exfalso
    have hs_lt : s < (optStageSeq (s + 1)).t.length := by rw [(optStageSeq (s + 1)).htLen]; omega
    have hts0 : (optStageSeq (s + 1)).t[s]'hs_lt = 0 := by
      rw [optStageSeq_t_at_step s]; exact hp0
    have hfv : ForceV4b i (optStageSeq (s + 1)).w := by
      have h := ((optStageSeq (s + 1)).hw.2.2.2.1 s hs_lt (by omega)).2 hts0
      simpa [hsdiv] using h
    obtain ⟨x, u, hxlt, hxK, hacc, hq⟩ := hfv
    have hxK_O : x ∈ K_or oracleOptUnion :=
      (K_or_oracleOptUnion_iff (Nat.le_of_lt hxlt)).mpr hxK
    have hxB : x ∈ B := by
      rw [← hlang]
      refine ⟨u, ((enumNPCandidateLarge i).accepts_congr_queries fun q hqm => ?_).mp hacc⟩
      exact (mem_oracleOptUnion_iff (hq q hqm)).symm
    exact Set.disjoint_left.mp hdisj hxK_O hxB
  · -- Stage `s` chose prime `p ≥ 41`; reduce `K O` to `K_or O ∪ B` via `f u = ⟨v_{p^k}, u⟩`!
    have hno_pk : ∀ k ≥ 1, ∀ z ∈ oracleOptUnion, z.length ≠ p ^ k := by
      intro k hk z hz
      obtain ⟨J, hJge, hJz⟩ := exists_stage_for_bounds (s + 1) (Ladner.index z)
      have hzJ : z ∈ partSet (optStageSeq J).w := (mem_oracleOptUnion_iff hJz).mp hz
      have hs_lt_J : s < (optStageSeq J).t.length := by rw [(optStageSeq J).htLen]; omega
      have hts_p : (optStageSeq J).t[s]'hs_lt_J = p := by
        rw [optStageSeq_t_getElem_of_le (Nat.lt_succ_self s) hJge, optStageSeq_t_at_step s]
      have hV4 := ((optStageSeq J).hw.2.2.2.1 s hs_lt_J (by omega)).1 (by rw [hts_p]; omega)
      have hne := hV4.1 z hzJ k hk
      rwa [hts_p] at hne
    let f : List Bool → List Bool := fun u =>
      encList encBits [vWord12 (nextPrimePow p u.length), u]
    have hf_poly : ComputableInPolyTime f encBits encBits := by
      have hv : ComputableInPolyTime (fun u : List Bool => vWord12 (nextPrimePow p u.length))
          encBits encBits :=
        computableInPolyTime_vWord12.comp
          ((computableInPolyTime_nextPrimePow p).comp ComputableInPolyTime.length_bits)
      exact (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.frame.comp hv)
        (ComputableInPolyTime.frame.comp ComputableInPolyTime.id')).of_enc_eq fun u => by
          change f u = frame (vWord12 (nextPrimePow p u.length)) ++ frame u
          simp [f, encList_cons, encList_nil, encBits_apply]
    have hred : PolyTimeReducibleWithOracle oracleOptUnion encBits encBits
        (K oracleOptUnion) (K_or oracleOptUnion ∪ B) := by
      refine ⟨f, hf_poly.computableInPolyTimeWithOracle oracleOptUnion, fun u => ?_⟩
      obtain ⟨k, hk, hpow, hule, _⟩ := nextPrimePow_spec (by omega : 2 ≤ p) u.length
      have hfu_eq : f u = encList encBits (vWord12 (p ^ k) :: [u]) := by simp [f, hpow]
      have hv_notK : vWord12 (p ^ k) ∉ K oracleOptUnion := by
        rw [vWord12_mem_K_iff]
        rintro ⟨w, hwO, hwlen⟩
        exact hno_pk k hk w hwO hwlen
      have hfu_len : (f u).length ≤ (2 * CV12 + 3) * (p ^ k + 1) ^ eV12 := by
        have hfl : (f u).length = 2 * (vWord12 (p ^ k)).length + 1 + (2 * u.length + 1) := by
          simp [hfu_eq, encList_cons, encList_nil, length_frame, encBits_apply]
        have hvle := length_vWord12_le (p ^ k)
        have hpk_ge : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
        have heV := two_le_eV12
        have hsq : (p ^ k + 1) ^ 2 ≤ (p ^ k + 1) ^ eV12 :=
          Nat.pow_le_pow_right (by omega) heV
        have h2u : 2 * u.length + 2 ≤ (p ^ k + 1) ^ 2 := by nlinarith
        nlinarith
      have hfu_notB : f u ∉ B := by
        rw [← hlang, hfu_eq]
        have hdeg_i : (enumNPCandidateLarge i).totalDeg ≤ i := by rw [hi]; exact hdeg
        have hp_pos : 0 < p := by omega
        exact claim_18 hdeg_i rfl hp_pos hk [u] (hfu_eq ▸ hfu_len)
      rw [Set.mem_union, hfu_eq, encList_mem_K_or_iff]
      constructor
      · intro huK
        left; exact ⟨u, by simp, huK⟩
      · rintro (⟨x, hx, hxK⟩ | hBmem)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact absurd hxK hv_notK
          · exact hxK
        · exact absurd (hfu_eq ▸ hBmem) hfu_notB
    refine ⟨NPWithOracle_union (K_or_mem_NPWithOracle oracleOptUnion) hB, fun β encB L hL => ?_⟩
    exact ((K_npCompleteWithOracle oracleOptUnion).2 encB L hL).trans hred

/-- **Claim 20 (`H_union^O`)**: relative to `oracleOptUnion`, for every `NP^O`-complete `A` and
every `B ∈ NP^O` disjoint from `A`, `A ∪ B` is `NP^O`-complete. -/
theorem claim_20 {A B : Set (List Bool)}
    (hA : NPCompleteWithOracle oracleOptUnion encBits A)
    (hB : B ∈ NPWithOracle oracleOptUnion encBits) (hdisj : Disjoint A B) :
    NPCompleteWithOracle oracleOptUnion encBits (A ∪ B) := by
  obtain ⟨f, hf, hred⟩ := hA.2 encBits (K_or oracleOptUnion)
    (K_or_mem_NPWithOracle oracleOptUnion)
  let B' : Set (List Bool) := f ⁻¹' B
  have hB'_NP : B' ∈ NPWithOracle oracleOptUnion encBits :=
    PolyTimeReducibleWithOracle.mem_NPWithOracle ⟨f, hf, fun _ => Iff.rfl⟩ hB
  have hdisj' : Disjoint (K_or oracleOptUnion) B' := by
    rw [Set.disjoint_left]
    intro x hxK hxB'
    exact Set.disjoint_left.mp hdisj ((hred x).mp hxK) hxB'
  have hcomp := claim_19 hB'_NP hdisj'
  have hredU : PolyTimeReducibleWithOracle oracleOptUnion encBits encBits
      (K_or oracleOptUnion ∪ B') (A ∪ B) :=
    ⟨f, hf, fun x => by simp only [Set.mem_union, B', Set.mem_preimage, hred x]⟩
  exact ⟨NPWithOracle_union hA.1 hB, fun β encB L hL => (hcomp.2 encB L hL).trans hredU⟩

theorem unionClosedNPCWithOracle_oracleOptUnion : UnionClosedNPCWithOracle oracleOptUnion :=
  fun _ _ hA hB hdisj => claim_20 hA hB hdisj

/-! ### Claim 21: `P^O`-optimal proof system for `overline{K_∨^O}` -/

private theorem dropFrame_dropFrame_unframe_codeword (i : ℕ) (x y : List Bool) :
    dropFrame (dropFrame (unframe (codeword i x y))) = y := by
  simp [codeword_eq, encPair_apply, encBits_apply]

private theorem nil_notMem_K_or (O : Set (List Bool)) : ([] : List Bool) ∉ K_or O := by
  have h : ([] : List Bool) = encList encBits [] := rfl
  rw [h, encList_mem_K_or_iff]
  simp

private theorem length_le_length_codeword (i : ℕ) (x y : List Bool) :
    x.length ≤ (codeword i x y).length := by
  have hfr : ∀ w : List Bool, (frame w).length = 2 * w.length + 1 := fun w => by
    simp [frame, List.length_flatMap]; omega
  simp only [codeword_eq, encPair_apply, encBits_apply, List.length_append, hfr]
  omega

/-- Finite table lookup for short proofs `x.length < m`. -/
private def lookupTable (tbl : List (List Bool × List Bool)) (x : List Bool) : List Bool :=
  match tbl with
  | [] => []
  | (k, v) :: rest => if x = k then v else lookupTable rest x

private theorem computableInPolyTime_lookupTable (tbl : List (List Bool × List Bool)) :
    ComputableInPolyTime (lookupTable tbl) encBits encBits := by
  induction tbl with
  | nil =>
    exact (ComputableInPolyTime.const ([] : List Bool)).of_enc_eq fun _ => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    have hcond : ComputableInPolyTime (fun x : List Bool => decide (x = k)) encBits encBool :=
      ComputableInPolyTime.decide_eq' ComputableInPolyTime.id' (ComputableInPolyTime.const k)
    exact (ComputableInPolyTime.ite hcond (ComputableInPolyTime.const v) ih).of_enc_eq fun x => by
      by_cases h : x = k <;> simp [lookupTable, h]

private theorem exists_lookupTable_lt (m : ℕ) (F : List Bool → List Bool) :
    ∃ tbl : List (List Bool × List Bool), ∀ x : List Bool, x.length < m →
      lookupTable tbl x = F x := by
  classical
  let allShort : List (List Bool) :=
    (List.range m).flatMap fun l =>
      ((Finset.univ : Finset (Fin l → Bool)).toList).map List.ofFn
  refine ⟨allShort.map (fun x => (x, F x)), fun x hx => ?_⟩
  have hxmem : x ∈ allShort := by
    rw [List.mem_flatMap]
    refine ⟨x.length, List.mem_range.mpr hx, ?_⟩
    rw [List.mem_map]
    refine ⟨fun i : Fin x.length => x[i.val], Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
    exact List.ofFn_getElem
  have hgen : ∀ l : List (List Bool), x ∈ l →
      lookupTable (l.map fun a => (a, F a)) x = F x := by
    intro l hl
    induction l with
    | nil => simp at hl
    | cons a rest ih =>
      simp only [List.map_cons, lookupTable]
      by_cases hxa : x = a
      · simp [hxa]
      · simp only [hxa, ite_false]
        exact ih ((List.mem_cons.mp hl).resolve_left hxa)
  exact hgen allShort hxmem

/-- The canonical `P^O`-optimal proof system for `(K_or oracleOptUnion)ᶜ`. -/
private noncomputable def optProofFun (z : List Bool) : List Bool := by
  classical
  exact if decide (z ∈ oracleOptUnion) && decide (z.length % 2 = 0) then
    dropFrame (dropFrame (unframe z))
  else []

private theorem iter_not_true (n : ℕ) : (fun b : Bool => !b)^[n] true = decide (n % 2 = 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    cases h : n % 2 <;> simp <;> omega

private theorem computableInPolyTimeWithOracle_optProofFun :
    ComputableInPolyTimeWithOracle oracleOptUnion optProofFun encBits encBits := by
  classical
  have hmem : ComputableInPolyTimeWithOracle oracleOptUnion
      (fun z : List Bool => decide (z ∈ oracleOptUnion)) encBits encBool := by
    let prog : List Bool → WordQueryComp Unit Bool := fun z =>
      (fun r => decide (r = [true])) <$> (List.take 1 <$> OracleComp.query ((), z))
    refine ⟨prog, ?_, fun z => ?_⟩
    · have hq : IsOraclePPTOn encBits encBits
          (fun z : List Bool =>
            List.take 1 <$> ProbOracleComp.query
              (spec := fun _ : Unit × List Bool => List Bool) ((), z)) :=
        IsOraclePPTOn.query_take () ComputableInPolyTime.id' (.const 1)
      have hres := hq.map (f := fun r : List Bool => decide (r = [true])) (by fun_prop)
      have heq : (fun z => OracleComp.interpret ProbOracleComp.query (prog z)) =
          (fun z => (fun r : List Bool => decide (r = [true])) <$>
            (List.take 1 <$> ProbOracleComp.query
              (spec := fun _ : Unit × List Bool => List Bool) ((), z))) := by
        funext z
        simp [prog, OracleComp.interpret_map, OracleComp.interpret_query]
      rw [heq]
      exact hres
    · change decide (List.take 1 (languageOracle oracleOptUnion ((), z)) = [true]) =
        decide (z ∈ oracleOptUnion)
      rw [languageOracle_apply]
      by_cases h : z ∈ oracleOptUnion <;> simp [h]
  have heven : ComputableInPolyTimeWithOracle oracleOptUnion
      (fun z : List Bool => decide (z.length % 2 = 0)) encBits encBool := by
    have hpar : ComputableInPolyTime (fun n : ℕ => decide (n % 2 = 0)) encUnary encBool := by
      have hstep : ComputableInPolyTime (fun p : Unit × Bool => !p.2)
          (encPair encUnit encBool) encBool :=
        ComputableInPolyTime.bool_not.comp (.snd encUnit encBool)
      have hit := (ComputableInPolyTime.iterateWith_spec
        (par := fun _ : ℕ => ()) (count := id) (init := fun _ : ℕ => true)
        (step := fun (_ : Unit) (b : Bool) => !b)
        (ComputableInPolyTime.const ()) ComputableInPolyTime.id'
        (ComputableInPolyTime.const true) hstep
        (fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
        (size := fun _ => 1)
        (PolyBounded.of_forall_le 1 0 fun _ => by simp)
        (fun _ _ b _ _ => by simp [encBool_apply])).1
      exact hit.of_enc_eq fun n => by
        simpa [Function.iterate_id] using congrArg encBool (iter_not_true n).symm
    exact (hpar.comp ComputableInPolyTime.length_bits).computableInPolyTimeWithOracle
      oracleOptUnion
  have hcond := oracle_bool_and hmem heven
  have hthen : ComputableInPolyTimeWithOracle oracleOptUnion
      (fun z : List Bool => dropFrame (dropFrame (unframe z))) encBits encBits :=
    (ComputableInPolyTime.dropFrame.comp
      (ComputableInPolyTime.dropFrame.comp
        ComputableInPolyTime.unframe)).computableInPolyTimeWithOracle oracleOptUnion
  have helse : ComputableInPolyTimeWithOracle oracleOptUnion
      (fun _ : List Bool => ([] : List Bool)) encBits encBits := oracle_const []
  exact oracle_of_eq (oracle_ite hcond hthen helse) fun z => by
    by_cases hz : z ∈ oracleOptUnion <;> by_cases he : z.length % 2 = 0 <;>
      simp [optProofFun, hz, he]

/-- **Claim 21**: `(K_or oracleOptUnion)ᶜ` has a `P^O`-optimal proof system. -/
theorem claim_21 :
    HasPOptimalProofSystem oracleOptUnion encBits (K_or oracleOptUnion)ᶜ := by
  classical
  have hsound : ∀ z : List Bool, optProofFun z ∈ (K_or oracleOptUnion)ᶜ := by
    intro z
    simp only [optProofFun, Set.mem_compl_iff]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨hzO, heven⟩
      obtain ⟨J, _, hJz⟩ := exists_stage_for_bounds 0 (Ladner.index z)
      have hzJ : z ∈ partSet (optStageSeq J).w := (mem_oracleOptUnion_iff hJz).mp hzO
      rcases (optStageSeq J).hw.1 z hzJ with ⟨i, x, y, rfl⟩ | ⟨p, k, hp, hp41, _, hlen⟩ | ⟨n, hlen⟩
      · rw [dropFrame_dropFrame_unframe_codeword]
        have ⟨hFJ, hyK⟩ := (optStageSeq J).hw.2.1 i x y hzJ
        have hylen : y.length < (codeword i x y).length := by
          rw [← hFJ]
          exact lt_of_le_of_lt ((enumOracleCandidate i).length_eval_le_clock _ x)
            (hFJ ▸ clock_lt_length_codeword i x y)
        have hyidx : Ladner.index y ≤ (optStageSeq J).w.length :=
          Nat.le_of_lt (lt_trans (index_lt_of_length_lt hylen) hJz)
        rwa [K_or_oracleOptUnion_iff hyidx]
      · have := prime_pow_odd hp hp41 (k := k); omega
      · have := three_pow_two_pow_odd n; omega
    · exact nil_notMem_K_or oracleOptUnion
  -- Helper: if `F_i^O` never outputs a word in `K_∨^O`, then stage `4 * i` chooses `m > 0`, and
  -- for all `x` with `m ≤ x.length`, `codeword i x (F_i^O x) ∈ oracleOptUnion`.
  have hcode_mem : ∀ i : ℕ,
      (∀ x, (enumOracleCandidate i).eval oracleOptUnion x ∉ K_or oracleOptUnion) →
      ∃ m > 0, ∀ x : List Bool, m ≤ x.length →
        codeword i x ((enumOracleCandidate i).eval oracleOptUnion x) ∈ oracleOptUnion := by
    intro i hnever
    set s := 4 * i
    set st := optStageSeq s
    have hsdiv : s / 4 = i := Nat.mul_div_cancel_left i (by omega : 0 < 4)
    have hspec := (optStageStep s st).hspec0 (by omega)
    set m := (optStageStep s st).val
    rcases hspec with hm0 | ⟨hm_gt, _⟩
    · exfalso
      have hs_lt : s < (optStageSeq (s + 1)).t.length := by rw [(optStageSeq (s + 1)).htLen]; omega
      have hts0 : (optStageSeq (s + 1)).t[s]'hs_lt = 0 := by rw [optStageSeq_t_at_step s]; exact hm0
      have hfv : ForceV3b i (optStageSeq (s + 1)).w := by
        have h := ((optStageSeq (s + 1)).hw.2.2.1 s hs_lt (by omega)).2 hts0
        simpa [hsdiv] using h
      obtain ⟨x, hq, hout, hK⟩ := hfv
      have heval : (enumOracleCandidate i).eval oracleOptUnion x =
          (enumOracleCandidate i).eval (partSet (optStageSeq (s + 1)).w) x :=
        (OracleCandidate.eval_congr_queries (enumOracleCandidate i) x
          (fun q hqm => (mem_oracleOptUnion_iff (hq q hqm)).symm)).symm
      have hKO : (enumOracleCandidate i).eval oracleOptUnion x ∈ K_or oracleOptUnion := by
        rw [heval]
        exact (K_or_oracleOptUnion_iff (Nat.le_of_lt hout)).mpr hK
      exact hnever x hKO
    · refine ⟨m, by omega, fun x hxm => ?_⟩
      set y := (enumOracleCandidate i).eval oracleOptUnion x
      set c := codeword i x y
      obtain ⟨J, hJge, hJc⟩ := exists_stage_for_bounds (s + 1) (Ladner.index c)
      have hqagree : ∀ q ∈ (enumOracleCandidate i).queries (partSet (optStageSeq J).w) x,
          q ∈ partSet (optStageSeq J).w ↔ q ∈ oracleOptUnion := by
        intro q hqm
        have hql : q.length < c.length :=
          lt_trans ((enumOracleCandidate i).length_lt_of_mem_queries hqm)
            (clock_lt_length_codeword i x y)
        exact (mem_oracleOptUnion_iff (lt_trans (index_lt_of_length_lt hql) hJc)).symm
      have hFJ : (enumOracleCandidate i).eval (partSet (optStageSeq J).w) x = y :=
        OracleCandidate.eval_congr_queries (enumOracleCandidate i) x hqagree
      have hs_lt_J : s < (optStageSeq J).t.length := by rw [(optStageSeq J).htLen]; omega
      have hts_m : (optStageSeq J).t[s]'hs_lt_J = m := by
        rw [optStageSeq_t_getElem_of_le (Nat.lt_succ_self s) hJge, optStageSeq_t_at_step s]
      have hm_le_c : m ≤ Ladner.index c :=
        le_trans hxm (le_trans (length_le_length_codeword i x y) (length_le_index c))
      have hV3 := ((optStageSeq J).hw.2.2.1 s hs_lt_J (by omega)).1 (by rw [hts_m]; omega)
      have hcJ : c ∈ partSet (optStageSeq J).w := by
        have h := hV3 x y (by simpa [hsdiv] using hFJ)
          (by simpa [hts_m, hsdiv] using hm_le_c) (by simpa [hsdiv] using hJc)
        simpa [hsdiv] using h
      exact (mem_oracleOptUnion_iff hJc).mpr hcJ
  have hsurj : ∀ y ∈ (K_or oracleOptUnion)ᶜ, ∃ z : List Bool, optProofFun z = y := by
    intro y hy
    obtain ⟨cand, hcand⟩ := exists_oracleCandidate_of_computableInPolyTimeWithOracle
      (oracle_const (O := oracleOptUnion) (encA := encBits) (encB := encBits) y)
    obtain ⟨i, hi⟩ := enumOracleCandidate_surjective cand
    have hev : ∀ x, (enumOracleCandidate i).eval oracleOptUnion x = y := fun x => by
      simp [hi, hcand, encBits_apply]
    obtain ⟨m, _, hmem⟩ := hcode_mem i (fun x => by rw [hev x]; exact hy)
    let x := List.replicate m false
    have hcO : codeword i x y ∈ oracleOptUnion := by
      simpa [hev x] using hmem x (by simp [x])
    refine ⟨codeword i x y, ?_⟩
    simp only [optProofFun, hcO, length_codeword_even, decide_true, Bool.and_self, ite_true,
      dropFrame_dropFrame_unframe_codeword]
  let Popt : ProofSystemWithOracle oracleOptUnion encBits (K_or oracleOptUnion)ᶜ :=
    ⟨optProofFun, computableInPolyTimeWithOracle_optProofFun,
      Set.ext fun y => ⟨fun ⟨z, hz⟩ => hz ▸ hsound z, hsurj y⟩⟩
  refine ⟨Popt, fun g => ?_⟩
  obtain ⟨cand, hcand⟩ := exists_oracleCandidate_of_computableInPolyTimeWithOracle g.computable
  obtain ⟨i, hi⟩ := enumOracleCandidate_surjective cand
  have hev : ∀ x, (enumOracleCandidate i).eval oracleOptUnion x = g.toFun x := fun x => by
    simp [hi, hcand, encBits_apply]
  obtain ⟨m, _, hmem⟩ := hcode_mem i (fun x => by rw [hev x]; exact g.mem x)
  obtain ⟨tbl, htbl⟩ := exists_lookupTable_lt m
    (fun x => Classical.choose (hsurj (g.toFun x) (g.mem x)))
  let h : List Bool → List Bool := fun x =>
    if x.length < m then lookupTable tbl x else codeword i x (g.toFun x)
  have hh_comp : ComputableInPolyTimeWithOracle oracleOptUnion h encBits encBits := by
    have hcond : ComputableInPolyTimeWithOracle oracleOptUnion
        (fun x : List Bool => decide (x.length < m)) encBits encBool :=
      (ComputableInPolyTime.unary_lt.comp
        (ComputableInPolyTime.length_bits.prod
          (ComputableInPolyTime.const m))).computableInPolyTimeWithOracle oracleOptUnion
    have hthen : ComputableInPolyTimeWithOracle oracleOptUnion
        (lookupTable tbl) encBits encBits :=
      (computableInPolyTime_lookupTable tbl).computableInPolyTimeWithOracle oracleOptUnion
    have helse : ComputableInPolyTimeWithOracle oracleOptUnion
        (fun x : List Bool => codeword i x (g.toFun x)) encBits encBits :=
      ((ComputableInPolyTime.id'.computableInPolyTimeWithOracle oracleOptUnion).prod
        g.computable).map (computableInPolyTime_codeword i)
    exact oracle_of_eq (oracle_ite hcond hthen helse) fun x => by
      by_cases hx : x.length < m <;> simp [h, hx]
  refine ⟨h, hh_comp, fun x => ?_⟩
  change optProofFun (h x) = g.toFun x
  dsimp only [h]
  split_ifs with hlt
  · rw [htbl x hlt]
    exact Classical.choose_spec (hsurj (g.toFun x) (g.mem x))
  · have hcO : codeword i x (g.toFun x) ∈ oracleOptUnion := by
      simpa [hev x] using hmem x (by omega)
    simp only [optProofFun, hcO, length_codeword_even, decide_true, Bool.and_self, ite_true,
      dropFrame_dropFrame_unframe_codeword]

theorem hasPOptimalPPSWithOracle_oracleOptUnion :
    HasPOptimalPPSWithOracle oracleOptUnion := by
  refine ⟨(K_or oracleOptUnion)ᶜ, ?_, claim_21⟩
  have hcomp := K_or_npCompleteWithOracle oracleOptUnion
  refine ⟨?_, fun β encB L hL => ?_⟩
  · simpa [mem_coNPWithOracle] using hcomp.1
  · obtain ⟨f, hf, hred⟩ := hcomp.2 encB Lᶜ hL
    exact ⟨f, hf, fun b => by have := hred b; simp only [Set.mem_compl_iff] at this ⊢; tauto⟩

/-! ### Refutations of the converses of Köbler–Messner–Torán (`NEE ∩ TALLY ⊈ coNEE`, `⊈ EE`) -/

/-- `T^O ∉ coNEE^O` (refuting the converse of Eq. 5). -/
theorem tallyNEELang_notMem_coNEEWithOracle :
    tallyNEELang oracleOptUnion ∉ coNEEWithOracle oracleOptUnion encBits := by
  intro hco
  obtain ⟨i, hdeg, hlang⟩ := exists_neeCandidate_of_mem_NEEWithOracle hco
  set s := 4 * i + 2
  set st := optStageSeq s
  set N := enumNEECandidate i
  have hsdiv : s / 4 = i := by omega
  have hspec := (optStageStep s st).hspec2 (by omega)
  rw [hsdiv] at hspec
  rcases hspec with hv0 | ⟨n, hvEq, hstW_lt, hstT_lt, hNo5b, hDegBounds⟩
  · -- Stage `s` forced `ForceV5b i`: `0^n ∈ T^O` AND `0^n ∈ N.lang O = (T^O)ᶜ`, contradiction!
    have hs_lt : s < (optStageSeq (s + 1)).t.length := by rw [(optStageSeq (s + 1)).htLen]; omega
    have hts0 : (optStageSeq (s + 1)).t[s]'hs_lt = 0 := by rw [optStageSeq_t_at_step s]; exact hv0
    have hfv : ForceV5b i (optStageSeq (s + 1)).w := by
      have h := ((optStageSeq (s + 1)).hw.2.2.2.2.1 s hs_lt (by omega)).2 hts0
      simpa [hsdiv] using h
    obtain ⟨n, u, ⟨q0, hq0, hq0l⟩, hacc, hq⟩ := hfv
    have h0_in_T : List.replicate n false ∈ tallyNEELang oracleOptUnion :=
      ⟨fun _ hb => List.eq_of_mem_replicate hb, q0,
        (mem_oracleOptUnion_iff hq0.1).mpr hq0, by simpa using hq0l⟩
    have h0_in_N : List.replicate n false ∈ N.lang oracleOptUnion :=
      ⟨u, (N.accepts_congr_queries (fun q hqm => (mem_oracleOptUnion_iff (hq q hqm)).symm)).mp hacc⟩
    rw [hlang] at h0_in_N
    exact h0_in_N h0_in_T
  · -- Stage `s` chose `L = 3 ^ (2 ^ n)`: `0^n ∉ T^O`, so `0^n ∈ N.lang O`; plant length `L`!
    set L := 3 ^ (2 ^ n)
    obtain ⟨hCardBnd, hStep3Bnd⟩ := hDegBounds hdeg
    have hno_L : ∀ z ∈ oracleOptUnion, z.length ≠ L := by
      intro z hz
      obtain ⟨J, hJge, hJz⟩ := exists_stage_for_bounds (s + 1) (Ladner.index z)
      have hzJ : z ∈ partSet (optStageSeq J).w := (mem_oracleOptUnion_iff hJz).mp hz
      have hs_lt_J : s < (optStageSeq J).t.length := by rw [(optStageSeq J).htLen]; omega
      have hts_L : (optStageSeq J).t[s]'hs_lt_J = L := by
        rw [optStageSeq_t_getElem_of_le (Nat.lt_succ_self s) hJge, optStageSeq_t_at_step s, hvEq]
      have hV5 := ((optStageSeq J).hw.2.2.2.2.1 s hs_lt_J (by omega)).1
        (by rw [hts_L]; exact Nat.pos_of_ne_zero (by positivity))
      have hne := hV5.1 z hzJ
      rwa [hts_L] at hne
    have h0_notT : List.replicate n false ∉ tallyNEELang oracleOptUnion := by
      rintro ⟨_, w, hwO, hwlen⟩
      simp only [List.length_replicate] at hwlen
      exact hno_L w hwO hwlen
    have h0_in_N : List.replicate n false ∈ N.lang oracleOptUnion := by
      rw [hlang]; exact h0_notT
    obtain ⟨u, hacc⟩ := h0_in_N
    obtain ⟨J, hJge, hJlen⟩ := exists_stage_for_bounds (s + 1)
      (max (2 ^ (L + 1)) (2 ^ (N.clock n + 1)))
    have hJ_L : 2 ^ (L + 1) < (optStageSeq J).w.length := lt_of_le_of_lt (le_max_left _ _) hJlen
    have hJ_clk : 2 ^ (N.clock n + 1) < (optStageSeq J).w.length :=
      lt_of_le_of_lt (le_max_right _ _) hJlen
    have hq_lt : ∀ (O' : Set (List Bool)) (q : List Bool),
        q ∈ N.queries O' (List.replicate n false) u → q.length < N.clock n := by
      intro O' q hq
      have h := length_lt_of_mem_oracleQueries hq
      simpa [List.length_replicate] using h
    have hagree_q : ∀ q ∈ N.queries oracleOptUnion (List.replicate n false) u,
        q ∈ oracleOptUnion ↔ q ∈ partSet (optStageSeq J).w := by
      intro q hq
      have hql := hq_lt oracleOptUnion q hq
      have hqi : Ladner.index q < 2 ^ (N.clock n + 1) :=
        lt_of_lt_of_le (index_lt_two_pow_succ q) (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact mem_oracleOptUnion_iff (lt_trans hqi hJ_clk)
    have hacc_J : N.accepts (partSet (optStageSeq J).w) (List.replicate n false) u :=
      (N.accepts_congr_queries hagree_q).mp hacc
    let Q₀ : Finset (List Bool) :=
      (N.queries (partSet (optStageSeq J).w) (List.replicate n false) u).toFinset
    have hQ₀_wt : Q₀.sum (fun q => q.length + 1) ≤ (N.clock n + 1) ^ 2 := by
      apply query_weight_le_sq
      · have h := length_oracleQueries_le N.2.2.1 (N.clock (List.replicate n false).length)
          (encPair encBits encBits (List.replicate n false, u)) (O := partSet (optStageSeq J).w)
        simpa [NEECandidate.queries_eq, List.length_replicate] using h
      · exact hq_lt (partSet (optStageSeq J).w)
    have hTarget_valid : ∀ w : List Bool, IsTValid st.t w →
        (Ladner.word w.length).length = L → IsTValid st.t (w ++ [true]) := by
      intro w hw hwlen
      refine claim_17_4_three st.hT hw ?_ hwlen
      intro s' hs' _ heq
      have := getElem_le_listMax hs'
      omega
    have hV2_ban : ∀ (s' : ℕ) (hs' : s' < st.t.length), s' % 4 = 0 → st.t[s'] = 0 →
        ∀ x y, codeword (s' / 4) x y ∈ partSet (optStageSeq J).w →
          (codeword (s' / 4) x y).length < L := by
      intro s' hs' h0 hz x y hmem
      have hs'_lt_s : s' < s := by rw [st.htLen] at hs'; exact hs'
      have hs_lt_J : s < (optStageSeq J).t.length := by rw [(optStageSeq J).htLen]; omega
      have hts_eq : (optStageSeq J).t[s]'hs_lt_J = L := by
        rw [optStageSeq_t_getElem_of_le (Nat.lt_succ_self s) hJge, optStageSeq_t_at_step s, hvEq]
      have hts'_eq : (optStageSeq J).t[s']'(lt_trans hs'_lt_s hs_lt_J) = 0 := by
        rw [optStageSeq_t_getElem_of_le hs'_lt_s (by omega : s ≤ J)]; exact hz
      have hV5 := ((optStageSeq J).hw.2.2.2.2.1 s hs_lt_J (by omega)).1
        (by rw [hts_eq]; exact Nat.pos_of_ne_zero (by positivity))
      have hres := hV5.2 s' (lt_trans hs'_lt_s hs_lt_J) hs'_lt_s h0 hts'_eq x y hmem
      rwa [hts_eq] at hres
    have hAllLen : ∀ q : List Bool, q.length = L → Ladner.index q < (optStageSeq J).w.length := by
      intro q hql
      exact lt_trans (by rw [← hql]; exact index_lt_two_pow_succ q) hJ_L
    obtain ⟨w', hpre', hw'_val, hw'_len, ⟨qbar, hqbar_mem, hqbar_len⟩, hagreeQ₀⟩ :=
      extend_with_planted_word st (le_refl L) (hvEq ▸ hstW_lt) (hvEq ▸ hstT_lt)
        hTarget_valid (optStageSeq_w_prefix_of_le (by omega : s ≤ J))
        (optStageSeq_isTValid_of_le (by omega : s ≤ J)) hV2_ban hAllLen Q₀
        (lt_of_le_of_lt (Nat.mul_le_mul_left 2 hQ₀_wt) (hvEq ▸ hCardBnd))
        (fun j hj => le_trans hQ₀_wt (Nat.le_of_lt ((hvEq ▸ hStep3Bnd) j (by omega))))
    apply hNo5b
    refine ⟨w', hpre', hw'_val, n, u, ⟨qbar, hqbar_mem, hqbar_len⟩,
      (N.accepts_congr_queries (fun q hq =>
        (hagreeQ₀ q (List.mem_toFinset.mpr hq)).symm)).mp hacc_J, fun q hq => ?_⟩
    have hql := hq_lt (partSet w') q hq
    have hqi : Ladner.index q < 2 ^ (N.clock n + 1) :=
      lt_of_lt_of_le (index_lt_two_pow_succ q) (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega

/-- `T^O ∉ EE^O` (refuting the converse of Eq. 6). -/
theorem tallyNEELang_notMem_EEWithOracle :
    tallyNEELang oracleOptUnion ∉ EEWithOracle oracleOptUnion encBits := by
  intro hee
  obtain ⟨i, hdeg, hlang⟩ := exists_eeCandidate_of_mem_EEWithOracle hee
  set s := 4 * i + 3
  set st := optStageSeq s
  set D := enumEECandidate i
  have hsdiv : s / 4 = i := by omega
  have hspec := (optStageStep s st).hspec3 (by omega)
  rw [hsdiv] at hspec
  rcases hspec with hv0 | ⟨n, hvEq, hstW_lt, hstT_lt, hNo6b, hDegBounds⟩
  · have hs_lt : s < (optStageSeq (s + 1)).t.length := by rw [(optStageSeq (s + 1)).htLen]; omega
    have hts0 : (optStageSeq (s + 1)).t[s]'hs_lt = 0 := by rw [optStageSeq_t_at_step s]; exact hv0
    have hfv : ForceV6b i (optStageSeq (s + 1)).w := by
      have h := ((optStageSeq (s + 1)).hw.2.2.2.2.2 s hs_lt (by omega)).2 hts0
      simpa [hsdiv] using h
    obtain ⟨n, ⟨q0, hq0, hq0l⟩, hrej, hq⟩ := hfv
    have h0_in_T : List.replicate n false ∈ tallyNEELang oracleOptUnion :=
      ⟨fun _ hb => List.eq_of_mem_replicate hb, q0,
        (mem_oracleOptUnion_iff hq0.1).mpr hq0, by simpa using hq0l⟩
    have h0_acc : D.accepts oracleOptUnion (List.replicate n false) := (hlang _).mp h0_in_T
    exact hrej ((D.accepts_congr_queries fun q hqm =>
      (mem_oracleOptUnion_iff (hq q hqm)).symm).mpr h0_acc)
  · set L := 3 ^ (2 ^ n)
    obtain ⟨hCardBnd, hStep3Bnd⟩ := hDegBounds hdeg
    have hno_L : ∀ z ∈ oracleOptUnion, z.length ≠ L := by
      intro z hz
      obtain ⟨J, hJge, hJz⟩ := exists_stage_for_bounds (s + 1) (Ladner.index z)
      have hzJ : z ∈ partSet (optStageSeq J).w := (mem_oracleOptUnion_iff hJz).mp hz
      have hs_lt_J : s < (optStageSeq J).t.length := by rw [(optStageSeq J).htLen]; omega
      have hts_L : (optStageSeq J).t[s]'hs_lt_J = L := by
        rw [optStageSeq_t_getElem_of_le (Nat.lt_succ_self s) hJge, optStageSeq_t_at_step s, hvEq]
      have hV6 := ((optStageSeq J).hw.2.2.2.2.2 s hs_lt_J (by omega)).1
        (by rw [hts_L]; exact Nat.pos_of_ne_zero (by positivity))
      have hne := hV6.1 z hzJ
      rwa [hts_L] at hne
    have h0_notT : List.replicate n false ∉ tallyNEELang oracleOptUnion := by
      rintro ⟨_, w, hwO, hwlen⟩
      simp only [List.length_replicate] at hwlen
      exact hno_L w hwO hwlen
    have h0_rej : ¬D.accepts oracleOptUnion (List.replicate n false) :=
      fun h => h0_notT ((hlang _).mpr h)
    obtain ⟨J, hJge, hJlen⟩ := exists_stage_for_bounds (s + 1)
      (max (2 ^ (L + 1)) (2 ^ (D.clock n + 1)))
    have hJ_L : 2 ^ (L + 1) < (optStageSeq J).w.length := lt_of_le_of_lt (le_max_left _ _) hJlen
    have hJ_clk : 2 ^ (D.clock n + 1) < (optStageSeq J).w.length :=
      lt_of_le_of_lt (le_max_right _ _) hJlen
    have hq_lt : ∀ (O' : Set (List Bool)) (q : List Bool),
        q ∈ D.queries O' (List.replicate n false) → q.length < D.clock n := by
      intro O' q hq
      have h := length_lt_of_mem_oracleQueries hq
      simpa [List.length_replicate] using h
    have hagree_q : ∀ q ∈ D.queries oracleOptUnion (List.replicate n false),
        q ∈ oracleOptUnion ↔ q ∈ partSet (optStageSeq J).w := by
      intro q hq
      have hql := hq_lt oracleOptUnion q hq
      have hqi : Ladner.index q < 2 ^ (D.clock n + 1) :=
        lt_of_lt_of_le (index_lt_two_pow_succ q) (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact mem_oracleOptUnion_iff (lt_trans hqi hJ_clk)
    have hrej_J : ¬D.accepts (partSet (optStageSeq J).w) (List.replicate n false) :=
      fun h => h0_rej ((D.accepts_congr_queries hagree_q).mpr h)
    let Q₀ : Finset (List Bool) :=
      (D.queries (partSet (optStageSeq J).w) (List.replicate n false)).toFinset
    have hQ₀_wt : Q₀.sum (fun q => q.length + 1) ≤ (D.clock n + 1) ^ 2 := by
      apply query_weight_le_sq
      · have h := length_oracleQueries_le D.2.2.1 (D.clock (List.replicate n false).length)
          (List.replicate n false) (O := partSet (optStageSeq J).w)
        simpa [EECandidate.queries_eq, List.length_replicate] using h
      · exact hq_lt (partSet (optStageSeq J).w)
    have hTarget_valid : ∀ w : List Bool, IsTValid st.t w →
        (Ladner.word w.length).length = L → IsTValid st.t (w ++ [true]) := by
      intro w hw hwlen
      refine claim_17_4_three st.hT hw ?_ hwlen
      intro s' hs' _ heq
      have := getElem_le_listMax hs'
      omega
    have hV2_ban : ∀ (s' : ℕ) (hs' : s' < st.t.length), s' % 4 = 0 → st.t[s'] = 0 →
        ∀ x y, codeword (s' / 4) x y ∈ partSet (optStageSeq J).w →
          (codeword (s' / 4) x y).length < L := by
      intro s' hs' h0 hz x y hmem
      have hs'_lt_s : s' < s := by rw [st.htLen] at hs'; exact hs'
      have hs_lt_J : s < (optStageSeq J).t.length := by rw [(optStageSeq J).htLen]; omega
      have hts_eq : (optStageSeq J).t[s]'hs_lt_J = L := by
        rw [optStageSeq_t_getElem_of_le (Nat.lt_succ_self s) hJge, optStageSeq_t_at_step s, hvEq]
      have hts'_eq : (optStageSeq J).t[s']'(lt_trans hs'_lt_s hs_lt_J) = 0 := by
        rw [optStageSeq_t_getElem_of_le hs'_lt_s (by omega : s ≤ J)]; exact hz
      have hV6 := ((optStageSeq J).hw.2.2.2.2.2 s hs_lt_J (by omega)).1
        (by rw [hts_eq]; exact Nat.pos_of_ne_zero (by positivity))
      have hres := hV6.2 s' (lt_trans hs'_lt_s hs_lt_J) hs'_lt_s h0 hts'_eq x y hmem
      rwa [hts_eq] at hres
    have hAllLen : ∀ q : List Bool, q.length = L → Ladner.index q < (optStageSeq J).w.length := by
      intro q hql
      exact lt_trans (by rw [← hql]; exact index_lt_two_pow_succ q) hJ_L
    obtain ⟨w', hpre', hw'_val, hw'_len, ⟨qbar, hqbar_mem, hqbar_len⟩, hagreeQ₀⟩ :=
      extend_with_planted_word st (le_refl L) (hvEq ▸ hstW_lt) (hvEq ▸ hstT_lt)
        hTarget_valid (optStageSeq_w_prefix_of_le (by omega : s ≤ J))
        (optStageSeq_isTValid_of_le (by omega : s ≤ J)) hV2_ban hAllLen Q₀
        (lt_of_le_of_lt (Nat.mul_le_mul_left 2 hQ₀_wt) (hvEq ▸ hCardBnd))
        (fun j hj => le_trans hQ₀_wt (Nat.le_of_lt ((hvEq ▸ hStep3Bnd) j (by omega))))
    apply hNo6b
    refine ⟨w', hpre', hw'_val, n, ⟨qbar, hqbar_mem, hqbar_len⟩, fun hacc' => hrej_J ?_,
      fun q hq => ?_⟩
    · exact (D.accepts_congr_queries (fun q hq =>
        (hagreeQ₀ q (List.mem_toFinset.mpr hq)).symm)).mpr hacc'
    · have hql := hq_lt (partSet w') q hq
      have hqi : Ladner.index q < 2 ^ (D.clock n + 1) :=
        lt_of_lt_of_le (index_lt_two_pow_succ q) (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega

/-! ### Theorem 12 -/

/-- **Theorem 12**: There exists an oracle `O` relative to which:
1. every nonempty `coNP^O` set has a `P^O`-optimal proof system (`HasPOptimalPPSWithOracle O`,
   hence `H_opps^O` holds),
2. unions of disjoint `NP^O`-complete sets remain `NP^O`-complete (`UnionClosedNPCWithOracle O`,
   i.e., `H_union^O`),
3. `NEE^O ∩ TALLY ⊈ coNEE^O` (refuting the converse of Köbler–Messner–Torán Eq. 5), and
4. `NEE^O ∩ TALLY ⊈ EE^O` (refuting the converse of Köbler–Messner–Torán Eq. 6). -/
theorem theorem_12 :
    ∃ O : Set (List Bool),
      HasPOptimalPPSWithOracle O ∧
      HasOptimalPPSWithOracle O ∧
      UnionClosedNPCWithOracle O ∧
      ¬(NEEWithOracle O encBits ∩ Tally ⊆ coNEEWithOracle O encBits) ∧
      ¬(NEEWithOracle O encBits ∩ Tally ⊆ EEWithOracle O encBits) := by
  refine ⟨oracleOptUnion, hasPOptimalPPSWithOracle_oracleOptUnion,
    hasPOptimalPPSWithOracle_oracleOptUnion.hasOptimal,
    unionClosedNPCWithOracle_oracleOptUnion, ?_, ?_⟩
  · intro hsub
    exact tallyNEELang_notMem_coNEEWithOracle
      (hsub ⟨tallyNEELang_mem_NEEWithOracle oracleOptUnion,
        tallyNEELang_mem_Tally oracleOptUnion⟩)
  · intro hsub
    exact tallyNEELang_notMem_EEWithOracle
      (hsub ⟨tallyNEELang_mem_NEEWithOracle oracleOptUnion,
        tallyNEELang_mem_Tally oracleOptUnion⟩)

end Papers.lipics_stacs_2020_9
