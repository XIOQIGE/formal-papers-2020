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

public import Papers.lipics_stacs_2020_9.OracleOptimalUnionStage
import Papers.lipics_stacs_2020_9.OracleUP
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Dependency-Chain Extension Lemma for Theorem 12

Provides `exists_word_of_length_notMem` and the unified finite dependency-chain extension lemma
`extend_with_planted_word`, used for Claim 18 (`s % 4 = 1`) as well as the `NEE ∩ TALLY ⊈ coNEE`
(`s % 4 = 2`) and `NEE ∩ TALLY ⊈ EE` (`s % 4 = 3`) diagonalizations in `OracleOptimalUnion.lean`.
-/

public section

namespace Papers.lipics_stacs_2020_9

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapePTM

/-- Existence of a binary word of length `L` outside any finite set `Q` of cardinality `< 2 ^ L`. -/
theorem exists_word_of_length_notMem {L : ℕ} {Q : Finset (List Bool)} (hcard : Q.card < 2 ^ L) :
    ∃ q : List Bool, q.length = L ∧ q ∉ Q := by
  classical
  let f : (Fin L → Bool) → List Bool := List.ofFn
  have hinj : Function.Injective f := by
    intro a b hab
    funext i
    have h := congrArg (fun l : List Bool => l[i.val]?) hab
    simpa [f] using h
  let allW : Finset (List Bool) := Finset.univ.image f
  have hall_card : allW.card = 2 ^ L := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hne : (allW \ Q).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : allW ⊆ Q := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨q, hq⟩ := hne
  rw [Finset.mem_sdiff] at hq
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hq.1
  exact ⟨f a, List.length_ofFn, hq.2⟩

/-- Unified finite dependency-chain extension lemma (Claim 18 / stages `s % 4 ∈ {1, 2, 3}`):
given a `t`-valid extension `w_j` of `st.w` deciding all words of target odd length `L_val`,
and an initial query set `Q₀` whose weight satisfies both the counting bound `2 * m₀ < 2 ^ L_val`
and the codeword-padding bound for all `4 * j ≥ s`, there exists a `t`-valid extension `w'` of
`st.w` of length `w_j.length` containing some word `qbar` of length `L_val` and agreeing with
`w_j` on every query in `Q₀`. -/
theorem extend_with_planted_word {s : ℕ} (st : OptStageState s)
    {L_t L_val : ℕ} (hLt_le : L_t ≤ L_val) (hw₀_lt : st.w.length < L_t)
    (ht_lt : listMax st.t < L_t)
    (hTarget_valid : ∀ w : List Bool, IsTValid st.t w →
      (Ladner.word w.length).length = L_val → IsTValid st.t (w ++ [true]))
    {w_j : List Bool} (hpre_j : st.w <+: w_j) (hw_j : IsTValid st.t w_j)
    (hV2_ban : ∀ (s' : ℕ) (hs' : s' < st.t.length), s' % 4 = 0 → st.t[s'] = 0 →
      ∀ x y, codeword (s' / 4) x y ∈ partSet w_j → (codeword (s' / 4) x y).length < L_t)
    (hAllLen : ∀ q : List Bool, q.length = L_val → Ladner.index q < w_j.length)
    (Q₀ : Finset (List Bool))
    (hBound_card : 2 * (Q₀.sum (fun q => q.length + 1)) < 2 ^ L_val)
    (hBound_step3 : ∀ j : ℕ, s ≤ 4 * j →
      Q₀.sum (fun q => q.length + 1) ≤ 2 * (max 2 L_val) ^ (4 * (j + 1) * (eV12 + 1))) :
    ∃ w' : List Bool, st.w <+: w' ∧ IsTValid st.t w' ∧ w'.length = w_j.length ∧
      (∃ qbar ∈ partSet w', qbar.length = L_val) ∧
      (∀ q ∈ Q₀, q ∈ partSet w' ↔ q ∈ partSet w_j) := by
  classical
  -- Step 1: Build the finite dependency chain `Q_seq` and its union `Q`.
  let stepSet : List Bool → Finset (List Bool) := fun z =>
    if h : ∃ (j : ℕ) (x y : List Bool), ∃ (hj : 4 * j < st.t.length),
        st.t[4 * j]'hj > 0 ∧ z = codeword j x y then
      let j := Classical.choose h
      let x := Classical.choose (Classical.choose_spec h)
      ((enumOracleCandidate j).queries (partSet w_j) x).toFinset
    else ∅
  have hstep_weight : ∀ z : List Bool,
      2 * ((stepSet z).sum (fun q => q.length + 1)) ≤ z.length + 1 := by
    intro z
    dsimp only [stepSet]
    split_ifs with h
    · set j := Classical.choose h
      set x := Classical.choose (Classical.choose_spec h)
      have hspec : ∃ y, ∃ (hj : 4 * j < st.t.length), st.t[4 * j]'hj > 0 ∧ z = codeword j x y :=
        Classical.choose_spec (Classical.choose_spec h)
      obtain ⟨y, _, _, hzeq⟩ := hspec
      set c := (enumOracleCandidate j).clock x.length
      set qs := (enumOracleCandidate j).queries (partSet w_j) x
      have hsum_le : qs.toFinset.sum (fun q => q.length + 1) ≤ 2 * c ^ 2 := by
        have h1 : qs.toFinset.sum (fun q => q.length + 1) ≤
            qs.toFinset.sum (fun _ => c + 1) := by
          refine Finset.sum_le_sum fun q hq => ?_
          rw [List.mem_toFinset] at hq
          have := (enumOracleCandidate j).length_lt_of_mem_queries hq
          omega
        rw [Finset.sum_const, smul_eq_mul] at h1
        have hcard : qs.toFinset.card ≤ c :=
          le_trans (List.toFinset_card_le qs) ((enumOracleCandidate j).length_queries_le _ _)
        have hmul : qs.toFinset.card * (c + 1) ≤ c * (c + 1) := Nat.mul_le_mul_right _ hcard
        have hsq : c * (c + 1) ≤ 2 * c ^ 2 := by
          rcases Nat.eq_zero_or_pos c with hc | hc
          · simp [hc]
          · nlinarith
        omega
      have hpad_le : 4 * c ^ 2 ≤ (codeword j x y).length := by
        have heV : 2 ≤ eV12 := two_le_eV12
        have hE : 3 ≤ 4 * (j + 1) * (eV12 + 1) := by nlinarith
        have hc3 : 2 * c ^ 2 ≤ codePad j x := by
          rw [codePad_eq]
          calc 2 * c ^ 2 ≤ 2 * (max 2 c) ^ 2 :=
                Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (le_max_right 2 c) 2)
            _ ≤ (max 2 c) * (max 2 c) ^ 2 := Nat.mul_le_mul_right _ (le_max_left 2 c)
            _ = (max 2 c) ^ 3 := by ring
            _ ≤ (max 2 c) ^ (4 * (j + 1) * (eV12 + 1)) :=
                Nat.pow_le_pow_right (by omega) hE
        have := two_mul_codePad_lt_length_codeword j x y
        omega
      rw [hzeq]; omega
    · simp
  have hstep_mem : ∀ {j : ℕ} {x y : List Bool} (hj : 4 * j < st.t.length),
      st.t[4 * j]'hj > 0 →
      ∀ q ∈ (enumOracleCandidate j).queries (partSet w_j) x,
        q ∈ stepSet (codeword j x y) := by
    intro j x y hj hpos q hq
    dsimp only [stepSet]
    split_ifs with hex
    · set j' := Classical.choose hex
      set x' := Classical.choose (Classical.choose_spec hex)
      have hspec : ∃ y', ∃ (hj' : 4 * j' < st.t.length),
          st.t[4 * j']'hj' > 0 ∧ codeword j x y = codeword j' x' y' :=
        Classical.choose_spec (Classical.choose_spec hex)
      obtain ⟨y', _, _, hceq⟩ := hspec
      rcases codeword_eq_iff.mp hceq with ⟨hj_eq, hx_eq, _⟩
      change q ∈ ((enumOracleCandidate j').queries (partSet w_j) x').toFinset
      rw [← hj_eq, ← hx_eq]
      exact List.mem_toFinset.mpr hq
    · exact absurd ⟨j, x, y, hj, hpos, rfl⟩ hex
  let Q_seq : ℕ → Finset (List Bool) :=
    Nat.rec Q₀ (fun _ prev => prev.biUnion stepSet)
  let wt : ℕ → ℕ := fun n => (Q_seq n).sum (fun q => q.length + 1)
  have hbiUnion_sum_le : ∀ (S : Finset (List Bool)),
      (S.biUnion stepSet).sum (fun q => q.length + 1) ≤
        S.sum (fun z => (stepSet z).sum (fun q => q.length + 1)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hunion : ((stepSet a) ∪ S.biUnion stepSet).sum (fun q => q.length + 1) ≤
          (stepSet a).sum (fun q => q.length + 1) +
            (S.biUnion stepSet).sum (fun q => q.length + 1) := by
        have h := Finset.sum_union_inter (s₁ := stepSet a) (s₂ := S.biUnion stepSet)
          (f := fun q : List Bool => q.length + 1)
        omega
      omega
  have hwt_half : ∀ n, 2 * wt (n + 1) ≤ wt n := by
    intro n
    dsimp only [wt, Q_seq]
    calc 2 * ((Q_seq n).biUnion stepSet).sum (fun q => q.length + 1)
        ≤ 2 * (Q_seq n).sum (fun z => (stepSet z).sum (fun q => q.length + 1)) :=
          Nat.mul_le_mul_left 2 (hbiUnion_sum_le (Q_seq n))
      _ = (Q_seq n).sum (fun z => 2 * (stepSet z).sum (fun q => q.length + 1)) := by
          rw [Finset.mul_sum]
      _ ≤ (Q_seq n).sum (fun z => z.length + 1) :=
          Finset.sum_le_sum fun z _ => hstep_weight z
  have hwt_le : ∀ n, wt n ≤ wt 0 := by
    intro n
    induction n with
    | zero => exact le_refl _
    | succ n ih => have := hwt_half n; omega
  have hwt_pow : ∀ n, wt n * 2 ^ n ≤ wt 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hwt_half n
      calc wt (n + 1) * 2 ^ (n + 1) = (2 * wt (n + 1)) * 2 ^ n := by rw [pow_succ]; ring
        _ ≤ wt n * 2 ^ n := Nat.mul_le_mul_right _ this
        _ ≤ wt 0 := ih
  have hwt_sum : ∀ k, (Finset.range k).sum wt + 2 * wt k ≤ 2 * wt 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hhk := hwt_half k
      change (Finset.range k).sum wt + wt k + 2 * wt (k + 1) ≤ 2 * wt 0
      omega
  let m₀ := wt 0
  have hQ_empty_top : Q_seq (m₀ + 1) = ∅ := by
    have hpow := hwt_pow (m₀ + 1)
    have hlt : m₀ < 2 ^ (m₀ + 1) := lt_trans (Nat.lt_succ_self m₀) Nat.lt_two_pow_self
    have hwt0 : wt (m₀ + 1) = 0 := by
      by_contra hne
      have hpos : 1 ≤ wt (m₀ + 1) := Nat.pos_of_ne_zero hne
      have : 2 ^ (m₀ + 1) ≤ wt (m₀ + 1) * 2 ^ (m₀ + 1) := by nlinarith
      omega
    rw [Finset.eq_empty_iff_forall_notMem]
    intro q hq
    have hqle : q.length + 1 ≤ wt (m₀ + 1) :=
      Finset.single_le_sum (f := fun z : List Bool => z.length + 1) (fun _ _ => by omega) hq
    omega
  let Q : Finset (List Bool) := (Finset.range (m₀ + 2)).biUnion Q_seq
  have hQ₀_sub : Q₀ ⊆ Q := by
    intro q hq
    exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega), hq⟩
  have hQ_closed : ∀ z ∈ Q, ∀ {j : ℕ} {x y : List Bool} (hj : 4 * j < st.t.length),
      st.t[4 * j]'hj > 0 → z = codeword j x y →
      ∀ q ∈ (enumOracleCandidate j).queries (partSet w_j) x, q ∈ Q := by
    intro z hz j x y hj hpos hzeq q hq
    obtain ⟨n, hn, hzn⟩ := Finset.mem_biUnion.mp hz
    rw [Finset.mem_range] at hn
    have hn_ne : n ≠ m₀ + 1 := by
      intro heq; rw [heq, hQ_empty_top] at hzn; exact Finset.notMem_empty _ hzn
    refine Finset.mem_biUnion.mpr ⟨n + 1, Finset.mem_range.mpr (by omega), ?_⟩
    exact Finset.mem_biUnion.mpr ⟨z, hzn, hzeq ▸ hstep_mem hj hpos q hq⟩
  have hQ_len_le : ∀ z ∈ Q, z.length + 1 ≤ m₀ := by
    intro z hz
    obtain ⟨n, _, hzn⟩ := Finset.mem_biUnion.mp hz
    have h1 : z.length + 1 ≤ wt n :=
      Finset.single_le_sum (f := fun u : List Bool => u.length + 1) (fun _ _ => by omega) hzn
    exact le_trans h1 (hwt_le n)
  have hQ_card : Q.card < 2 ^ L_val := by
    have hcard_le : ∀ n, (Q_seq n).card ≤ wt n := fun n => by
      have : (Q_seq n).card = (Q_seq n).sum (fun _ => 1) := by simp
      rw [this]
      exact Finset.sum_le_sum fun q _ => by omega
    have hsum_card : Q.card ≤ (Finset.range (m₀ + 2)).sum wt := by
      calc Q.card ≤ (Finset.range (m₀ + 2)).sum (fun n => (Q_seq n).card) := Finset.card_biUnion_le
        _ ≤ (Finset.range (m₀ + 2)).sum wt := Finset.sum_le_sum fun n _ => hcard_le n
    have h2m := hwt_sum (m₀ + 2)
    have : 2 * m₀ < 2 ^ L_val := hBound_card
    omega
  -- Step 2: Pick `qbar ∉ Q` of length `L_val`, truncate `w_j` to `v := w_j.take idx`,
  -- and append `true` (putting `qbar` into the oracle).
  obtain ⟨qbar, hqbar_len, hqbar_notQ⟩ := exists_word_of_length_notMem hQ_card
  let idx := Ladner.index qbar
  have hidx_lt : idx < w_j.length := hAllLen qbar hqbar_len
  have hw₀_lt_idx : st.w.length < idx := by
    have h1 := length_le_index qbar
    dsimp only [idx]; omega
  let v := w_j.take idx
  have hv_len : v.length = idx := List.length_take_of_le (Nat.le_of_lt hidx_lt)
  have hpre_w₀_v : st.w <+: v := by
    obtain ⟨r, hr⟩ := hpre_j
    rw [show v = (st.w ++ r).take idx by rw [hr]]
    rw [List.take_append, List.take_of_length_le (Nat.le_of_lt hw₀_lt_idx)]
    exact List.prefix_append _ _
  have hpre_v_wj : v <+: w_j := List.take_prefix idx w_j
  have hv_valid : IsTValid st.t v := claim_16_between st.hw hw_j hpre_w₀_v hpre_v_wj
  have hv1_valid : IsTValid st.t (v ++ [true]) := by
    apply hTarget_valid v hv_valid
    rw [hv_len, show Ladner.word idx = qbar from Ladner.word_index qbar]
    exact hqbar_len
  -- Step 3: Bit-by-bit extension from `v ++ [true]` up to length `w_j.length`.
  have hstep_ext : ∀ (w : List Bool), (v ++ [true]) <+: w → w.length < w_j.length →
      IsTValid st.t w →
      (∀ q ∈ Q, Ladner.index q < w.length → (q ∈ partSet w ↔ q ∈ partSet w_j)) →
      ∃ b : Bool, IsTValid st.t (w ++ [b]) ∧
        (∀ q ∈ Q, Ladner.index q < (w ++ [b]).length →
          (q ∈ partSet (w ++ [b]) ↔ q ∈ partSet w_j)) := by
    intro w hpre_v1 hlen_lt hw_val hagreeQ
    have hpre_w₀_w : st.w <+: w := hpre_w₀_v.trans ((List.prefix_append v [true]).trans hpre_v1)
    have hidx_lt_w : idx < w.length := by
      have := hpre_v1.length_le
      simp only [List.length_append, List.length_singleton, hv_len] at this
      omega
    have hagree_lt_L : ∀ q : List Bool, q.length < L_val → (q ∈ partSet w ↔ q ∈ partSet w_j) := by
      intro q hql
      have hqidx : Ladner.index q < idx := by
        dsimp only [idx]
        rw [← hqbar_len] at hql
        exact index_lt_of_length_lt hql
      have hqv : q ∈ partSet v ↔ q ∈ partSet w :=
        partSet_congr_of_prefix ((List.prefix_append v [true]).trans hpre_v1) (by omega)
      have hqwj : q ∈ partSet v ↔ q ∈ partSet w_j :=
        partSet_congr_of_prefix hpre_v_wj (by omega)
      exact hqv.symm.trans hqwj
    let z := Ladner.word w.length
    have hz_idx : Ladner.index z = w.length := Ladner.index_word w.length
    have hz_len_ge : L_val ≤ z.length := by
      rw [← hqbar_len]
      exact length_le_of_index_le (by dsimp only [idx] at hidx_lt_w; omega)
    have hlift_agree : ∀ b : Bool, (z ∈ Q → (b = true ↔ z ∈ partSet w_j)) →
        ∀ q ∈ Q, Ladner.index q < (w ++ [b]).length →
          (q ∈ partSet (w ++ [b]) ↔ q ∈ partSet w_j) := by
      intro b hzb q hqQ hqlt
      rw [List.length_append, List.length_singleton] at hqlt
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hqlt) with hlt | heq
      · exact (partSet_congr_of_prefix (List.prefix_append w [b]) hlt).symm.trans
          (hagreeQ q hqQ hlt)
      · have hqz : q = z := by dsimp only [z]; rw [← heq, Ladner.word_index]
        subst hqz
        rw [partSet_append_singleton]
        constructor
        · rintro (hm | ⟨_, hb⟩)
          · exact absurd hm.1 (by omega)
          · exact (hzb hqQ).mp hb
        · intro hmj
          exact Or.inr ⟨hz_idx, (hzb hqQ).mpr hmj⟩
    -- Case analysis on `z = Ladner.word w.length`.
    by_cases hC : ∃ j x y, z = codeword j x y
    · obtain ⟨j, x, y, hzeq⟩ := hC
      by_cases hjlt : 4 * j < st.t.length
      · by_cases hjpos : st.t[4 * j]'hjlt > 0
        · -- Case 1: `z = codeword j x y`, `4 * j < s`, `t[4 * j] > 0`.
          by_cases hFeq : (enumOracleCandidate j).eval (partSet w) x = y
          · refine ⟨true, claim_17_1a st.hT st.hNoF hpre_w₀_w hw_val hjlt hjpos hzeq hFeq,
              hlift_agree true ?_⟩
            intro hzQ
            have hqagree : ∀ q ∈ (enumOracleCandidate j).queries (partSet w_j) x,
                q ∈ partSet w_j ↔ q ∈ partSet w := by
              intro q hqm
              have hqQ : q ∈ Q := hQ_closed z hzQ hjlt hjpos hzeq q hqm
              have hql : q.length < z.length := by
                rw [hzeq]
                exact lt_trans ((enumOracleCandidate j).length_lt_of_mem_queries hqm)
                  (clock_lt_length_codeword j x y)
              have hqi : Ladner.index q < w.length := by
                rw [← hz_idx]; exact index_lt_of_length_lt hql
              exact (hagreeQ q hqQ hqi).symm
            have hFwj : (enumOracleCandidate j).eval (partSet w_j) x = y := by
              rw [OracleCandidate.eval_congr_queries (enumOracleCandidate j) x hqagree]
              exact hFeq
            have hts_le : st.t[4 * j]'hjlt ≤ Ladner.index (codeword j x y) := by
              have h1 := getElem_le_listMax hjlt
              have h2 := length_le_index qbar
              rw [← hzeq, hz_idx]; dsimp only [idx] at hidx_lt_w; omega
            have h4j : 4 * j / 4 = j := Nat.mul_div_cancel_left j (by omega : 0 < 4)
            have hmemj : codeword j x y ∈ partSet w_j := by
              have h := (hw_j.2.2.1 (4 * j) hjlt (by omega)).1 hjpos x y
                (by simpa [h4j] using hFwj)
                (by simpa [h4j] using hts_le)
                (by rw [h4j, ← hzeq, hz_idx]; exact hlen_lt)
              simpa [h4j] using h
            simp [hzeq, hmemj]
          · refine ⟨false, isTValid_append_false hw_val ?_, hlift_agree false ?_⟩
            · intro s' hs' h0' _ x' y' hword' _ hF'
              rcases codeword_eq_iff.mp (hzeq.symm.trans hword') with ⟨hj_eq, rfl, rfl⟩
              exact hFeq (hj_eq ▸ hF')
            · intro hzQ
              simp only [Bool.false_eq_true, false_iff]
              intro hmemj
              have hqagree : ∀ q ∈ (enumOracleCandidate j).queries (partSet w_j) x,
                  q ∈ partSet w_j ↔ q ∈ partSet w := by
                intro q hqm
                have hqQ : q ∈ Q := hQ_closed z hzQ hjlt hjpos hzeq q hqm
                have hql : q.length < z.length := by
                  rw [hzeq]
                  exact lt_trans ((enumOracleCandidate j).length_lt_of_mem_queries hqm)
                    (clock_lt_length_codeword j x y)
                have hqi : Ladner.index q < w.length := by
                  rw [← hz_idx]; exact index_lt_of_length_lt hql
                exact (hagreeQ q hqQ hqi).symm
              have hFwj : (enumOracleCandidate j).eval (partSet w_j) x = y :=
                (hw_j.2.1 j x y (hzeq ▸ hmemj)).1
              have hFw : (enumOracleCandidate j).eval (partSet w) x = y := by
                rw [← OracleCandidate.eval_congr_queries (enumOracleCandidate j) x hqagree]
                exact hFwj
              exact hFeq hFw
        · -- Case 2: `z = codeword j x y`, `4 * j < s`, `t[4 * j] = 0`.
          have hjzero : st.t[4 * j]'hjlt = 0 := by omega
          refine ⟨false, isTValid_append_false hw_val ?_, hlift_agree false ?_⟩
          · intro s' hs' h0' hpos' x' y' hword' _ _
            rcases codeword_eq_iff.mp (hzeq.symm.trans hword') with ⟨hj_eq, _, _⟩
            have hs'eq : s' = 4 * j := by omega
            subst hs'eq; omega
          · intro _
            simp only [Bool.false_eq_true, false_iff]
            intro hmemj
            have hlt_ban := hV2_ban (4 * j) hjlt (by omega) hjzero x y
              (by simpa [Nat.mul_div_cancel_left j (by omega : 0 < 4), ← hzeq] using hmemj)
            rw [Nat.mul_div_cancel_left j (by omega : 0 < 4), ← hzeq] at hlt_ban
            omega
      · -- Case 3: `z = codeword j x y`, `4 * j ≥ s`.
        by_cases hmemQ : z ∈ Q ∧ z ∈ partSet w_j
        · have hclk_lt : (enumOracleCandidate j).clock x.length < L_val := by
            by_contra hlt
            have hge : L_val ≤ (enumOracleCandidate j).clock x.length := by omega
            have h1 : m₀ ≤ 2 * (max 2 L_val) ^ (4 * (j + 1) * (eV12 + 1)) :=
              hBound_step3 j (by rw [← st.htLen]; omega)
            have h2 : 2 * (max 2 L_val) ^ (4 * (j + 1) * (eV12 + 1)) ≤ 2 * codePad j x := by
              rw [codePad_eq]
              exact Nat.mul_le_mul_left 2
                (Nat.pow_le_pow_left (max_le_max_left 2 hge) _)
            have h3 := two_mul_codePad_lt_length_codeword j x y
            have h4 := hQ_len_le z hmemQ.1
            rw [hzeq] at h4
            omega
          obtain ⟨hFwj, hKwj⟩ := hw_j.2.1 j x y (hzeq ▸ hmemQ.2)
          have hFw : (enumOracleCandidate j).eval (partSet w) x = y := by
            rw [← OracleCandidate.eval_congr_queries (enumOracleCandidate j) x
              (fun q hqm => (hagree_lt_L q
                (lt_trans ((enumOracleCandidate j).length_lt_of_mem_queries hqm) hclk_lt)).symm)]
            exact hFwj
          have hylen : y.length < L_val := by
            rw [← hFwj]
            exact lt_of_le_of_lt ((enumOracleCandidate j).length_eval_le_clock (partSet w_j) x)
              hclk_lt
          have hKw : y ∉ K_or (partSet w) := by
            intro h
            exact hKwj ((K_or_partSet_congr_of_length_lt hagree_lt_L (Nat.le_of_lt hylen)).mp h)
          refine ⟨true, claim_17_3b st.hT hw_val (by omega) hzeq hFw hKw,
            hlift_agree true (fun _ => by simp [hmemQ.2])⟩
        · refine ⟨false, isTValid_append_false hw_val ?_, hlift_agree false ?_⟩
          · intro s' hs' h0' _ x' y' hword' _ _
            rcases codeword_eq_iff.mp (hzeq.symm.trans hword') with ⟨hj_eq, _, _⟩
            omega
          · intro hzQ
            simp only [Bool.false_eq_true, false_iff]
            intro hmj
            exact hmemQ ⟨hzQ, hmj⟩
    · -- Cases 4 & 5: `z` is NOT a codeword.
      have hNoV3a : ∀ (s' : ℕ) (hs' : s' < st.t.length), s' % 4 = 0 → st.t[s'] > 0 →
          ∀ x y, z = codeword (s' / 4) x y →
            st.t[s'] ≤ w.length → (enumOracleCandidate (s' / 4)).eval (partSet w) x ≠ y :=
        fun s' _ _ _ x y h => absurd ⟨s' / 4, x, y, h⟩ hC
      by_cases hmemj : z ∈ partSet w_j
      · rcases hw_j.1 z hmemj with hCw | ⟨p', k', hp', hp41', hk', hlen'⟩ | ⟨n', hlen'⟩
        · exact absurd hCw hC
        · have hpNot : ∀ (s' : ℕ) (hs' : s' < st.t.length), s' % 4 = 1 → st.t[s'] ≠ p' := by
            intro s' hs' hm1 heq
            have hpos' : st.t[s'] > 0 := by omega
            exact (hw_j.2.2.2.1 s' hs' hm1).1 hpos' |>.1 z hmemj k' hk' (by rw [hlen', heq])
          refine ⟨true, claim_17_4_prime st.hT hw_val hp' hp41' hk' hpNot hlen',
            hlift_agree true (fun _ => by simp [hmemj])⟩
        · have hNot : ∀ (s' : ℕ) (hs' : s' < st.t.length),
              (s' % 4 = 2 ∨ s' % 4 = 3) → st.t[s'] ≠ 3 ^ (2 ^ n') := by
            intro s' hs' hm23 heq
            have hpos' : st.t[s'] > 0 := by
              rw [heq]; exact Nat.pos_of_ne_zero (by positivity)
            rcases hm23 with hm2 | hm3
            · exact (hw_j.2.2.2.2.1 s' hs' hm2).1 hpos' |>.1 z hmemj (by rw [hlen', heq])
            · exact (hw_j.2.2.2.2.2 s' hs' hm3).1 hpos' |>.1 z hmemj (by rw [hlen', heq])
          refine ⟨true, claim_17_4_three st.hT hw_val hNot hlen',
            hlift_agree true (fun _ => by simp [hmemj])⟩
      · refine ⟨false, isTValid_append_false hw_val hNoV3a,
          hlift_agree false (fun _ => by simp [hmemj])⟩
  -- Inductively extend `v ++ [true]` by `w_j.length - (idx + 1)` bits.
  have hbuild : ∀ d : ℕ, idx + 1 + d ≤ w_j.length →
      ∃ w : List Bool, (v ++ [true]) <+: w ∧ w.length = idx + 1 + d ∧ IsTValid st.t w ∧
        (∀ q ∈ Q, Ladner.index q < w.length → (q ∈ partSet w ↔ q ∈ partSet w_j)) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨v ++ [true], List.prefix_refl _, by simp [hv_len], hv1_valid, fun q hqQ hqlt => ?_⟩
      simp only [List.length_append, List.length_singleton, hv_len] at hqlt
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hqlt) with hlt | heq
      · exact (partSet_congr_of_prefix (List.prefix_append v [true]) (by omega)).symm.trans
          (partSet_congr_of_prefix hpre_v_wj (by omega))
      · have hqq : q = qbar := by
          rw [← Ladner.word_index q, ← Ladner.word_index qbar]
          exact congrArg Ladner.word heq
        exact absurd (hqq ▸ hqQ) hqbar_notQ
    | succ d ih =>
      intro hle
      obtain ⟨w, hpre_w, hwlen, hwval, hagree⟩ := ih (by omega)
      obtain ⟨b, hwb_val, hwb_agree⟩ := hstep_ext w hpre_w (by omega) hwval hagree
      exact ⟨w ++ [b], hpre_w.trans (List.prefix_append w [b]),
        by simp [hwlen]; omega, hwb_val, hwb_agree⟩
  obtain ⟨w', hpre_v1, hw'_len, hw'_val, hw'_agree⟩ :=
    hbuild (w_j.length - (idx + 1)) (by omega)
  have hw'_len_eq : w'.length = w_j.length := by omega
  refine ⟨w', hpre_w₀_v.trans ((List.prefix_append v [true]).trans hpre_v1), hw'_val, hw'_len_eq,
    ⟨qbar, ?_, hqbar_len⟩, fun q hq0 => ?_⟩
  · have hqbar_v1 : qbar ∈ partSet (v ++ [true]) := by
      rw [partSet_append_singleton]
      exact Or.inr ⟨hv_len.symm, rfl⟩
    exact partSet_subset_of_prefix hpre_v1 hqbar_v1
  · by_cases hlt : Ladner.index q < w_j.length
    · exact hw'_agree q (hQ₀_sub hq0) (by omega)
    · constructor
      · intro h; exact absurd h.1 (by omega)
      · intro h; exact absurd h.1 (by omega)

end Papers.lipics_stacs_2020_9
