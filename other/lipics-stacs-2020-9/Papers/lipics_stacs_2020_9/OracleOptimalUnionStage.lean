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

public import Papers.lipics_stacs_2020_9.OracleOptimalUnionDefs
import Papers.lipics_stacs_2020_9.OracleUP
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Stage Construction for Theorem 12

Formalizes the partial-oracle framework, validity invariants, and 4-way stage construction for
Theorem 12 (Section 4.2 of the paper):

* **Claim 14** (`claim_14_eval`, `claim_14_K_or`): definiteness of `F_i^w(x)` and `F_i^w(x) ∈ K_∨^w`
  whenever `Ladner.index (codeword i x y) ≤ w.length`.
* `TListValid`, `IsTValid`, `NoForceF`: validity conditions V1–V6 for partial oracles.
* **Claim 15** (`claim_15_V1_disjoint`) and **Claim 16** (`claim_16_between`): disjointness and
  convexity of `t`-valid partial oracles.
* **Claim 17** (`claim_17_*`, `exists_one_bit_ext`): one-bit extensions of `t`-valid partial
  oracles.
* `optStageSeq` and `oracleOptUnion`: 4-way stage construction (`s % 4`) for P-optimal proof
  systems (`s % 4 = 0`), `H_union` (`s % 4 = 1`), `NEE ∩ TALLY ⊈ coNEE` (`s % 4 = 2`), and
  `NEE ∩ TALLY ⊈ EE` (`s % 4 = 3`).
-/

public section

namespace Papers.lipics_stacs_2020_9

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapePTM

/-! ### Helper lemmas for Claim 13/14 and partial-oracle agreement -/

theorem K_or_partSet_congr_of_prefix {w v : List Bool} (hpre : w <+: v) {z : List Bool}
    (hz : Ladner.index z ≤ w.length) : z ∈ K_or (partSet v) ↔ z ∈ K_or (partSet w) := by
  apply K_or_local
  intro q hq
  exact (partSet_congr_of_prefix hpre (lt_of_lt_of_le (index_lt_of_length_lt hq) hz)).symm

theorem K_or_partSet_congr_of_length_lt {w₁ w₂ : List Bool} {L : ℕ}
    (hagree : ∀ q : List Bool, q.length < L → (q ∈ partSet w₁ ↔ q ∈ partSet w₂))
    {z : List Bool} (hz : z.length ≤ L) :
    z ∈ K_or (partSet w₁) ↔ z ∈ K_or (partSet w₂) :=
  K_or_local fun q hq => hagree q (lt_of_lt_of_le hq hz)

/-- **Claim 14 (part 1)**: if `Ladner.index (codeword i x y) ≤ w.length`, then every query made by
`F_i^w(x)` lies below `w.length`, `F_i^w(x)` has index strictly below `w.length`, and every
extension `v ⊇ w` gives the exact same output `F_i^v(x) = F_i^w(x)`. -/
theorem claim_14_eval {w v : List Bool} (hpre : w <+: v) {i : ℕ} {x y : List Bool}
    (hc : Ladner.index (codeword i x y) ≤ w.length) :
    (∀ q ∈ (enumOracleCandidate i).queries (partSet w) x, Ladner.index q < w.length) ∧
    Ladner.index ((enumOracleCandidate i).eval (partSet w) x) < w.length ∧
    (enumOracleCandidate i).eval (partSet v) x = (enumOracleCandidate i).eval (partSet w) x := by
  have hclk : (enumOracleCandidate i).clock x.length < (codeword i x y).length :=
    clock_lt_length_codeword i x y
  have hq : ∀ q ∈ (enumOracleCandidate i).queries (partSet w) x, Ladner.index q < w.length := by
    intro q hqm
    have hql : q.length < (codeword i x y).length :=
      lt_trans ((enumOracleCandidate i).length_lt_of_mem_queries hqm) hclk
    exact lt_of_lt_of_le (index_lt_of_length_lt hql) hc
  have hout : Ladner.index ((enumOracleCandidate i).eval (partSet w) x) < w.length := by
    have hol : ((enumOracleCandidate i).eval (partSet w) x).length < (codeword i x y).length :=
      lt_of_le_of_lt ((enumOracleCandidate i).length_eval_le_clock (partSet w) x) hclk
    exact lt_of_lt_of_le (index_lt_of_length_lt hol) hc
  refine ⟨hq, hout, ?_⟩
  exact (OracleCandidate.eval_congr_queries (enumOracleCandidate i) x
    (fun q hqm => partSet_congr_of_prefix hpre (hq q hqm))).symm

/-- **Claim 14 (part 2)**: under the same hypothesis, membership of `F_i^w(x)` in `K_∨^w` is
invariant across all extensions `v ⊇ w`. -/
theorem claim_14_K_or {w v : List Bool} (hpre : w <+: v) {i : ℕ} {x y : List Bool}
    (hc : Ladner.index (codeword i x y) ≤ w.length) :
    (enumOracleCandidate i).eval (partSet v) x ∈ K_or (partSet v) ↔
      (enumOracleCandidate i).eval (partSet w) x ∈ K_or (partSet w) := by
  obtain ⟨_, hout, heval⟩ := claim_14_eval hpre hc
  rw [heval]
  exact K_or_partSet_congr_of_prefix hpre (Nat.le_of_lt hout)

/-! ### List of stage commitments `TListValid` and `t`-valid partial oracles `IsTValid` -/

/-- Well-formedness of a stage-commitment list `t`:
- `s % 4 = 1`: `t[s]` is either `0` or a prime `p ≥ 41`;
- `s % 4 = 2` or `s % 4 = 3`: `t[s]` is either `0` or `3 ^ (2 ^ n)` for some `n`;
- nonzero entries are strictly increasing (`t[s₁] < t[s₂]` whenever `s₁ < s₂` and `t[s₂] ≠ 0`). -/
@[expose] def TListValid (t : List ℕ) : Prop :=
  (∀ (s : ℕ) (hs : s < t.length), s % 4 = 1 →
    t[s] = 0 ∨ (Nat.Prime t[s] ∧ 41 ≤ t[s])) ∧
  (∀ (s : ℕ) (hs : s < t.length), (s % 4 = 2 ∨ s % 4 = 3) →
    t[s] = 0 ∨ ∃ n : ℕ, t[s] = 3 ^ (2 ^ n)) ∧
  (∀ (s₁ s₂ : ℕ) (h₁ : s₁ < t.length) (h₂ : s₂ < t.length),
    s₁ < s₂ → t[s₂] ≠ 0 → t[s₁] < t[s₂])

/-- Stage `4 * i` forcing witness (V3b): `F_i^w(x)` is definite and outputs `y ∈ K_∨^w` with
`Ladner.index y < w.length`. -/
@[expose] def ForceV3b (i : ℕ) (w : List Bool) : Prop :=
  ∃ x : List Bool,
    (∀ q ∈ (enumOracleCandidate i).queries (partSet w) x, Ladner.index q < w.length) ∧
    Ladner.index ((enumOracleCandidate i).eval (partSet w) x) < w.length ∧
    (enumOracleCandidate i).eval (partSet w) x ∈ K_or (partSet w)

/-- Stage `4 * i + 1` forcing witness (V4b): `M_i^w(x)` definitely accepts some `x ∈ K_∨^w`
with `Ladner.index x < w.length`. -/
@[expose] def ForceV4b (i : ℕ) (w : List Bool) : Prop :=
  ∃ (x u : List Bool),
    Ladner.index x < w.length ∧
    x ∈ K_or (partSet w) ∧
    (enumNPCandidateLarge i).accepts (partSet w) x u ∧
    (∀ q ∈ (enumNPCandidateLarge i).queries (partSet w) x u, Ladner.index q < w.length)

/-- Stage `4 * i + 2` forcing witness (V5b): `N_i^w(0^n)` definitely accepts and `w` contains
some word of length `3 ^ (2 ^ n)`. -/
@[expose] def ForceV5b (i : ℕ) (w : List Bool) : Prop :=
  ∃ (n : ℕ) (u : List Bool),
    (∃ q ∈ partSet w, q.length = 3 ^ (2 ^ n)) ∧
    (enumNEECandidate i).accepts (partSet w) (List.replicate n false) u ∧
    (∀ q ∈ (enumNEECandidate i).queries (partSet w) (List.replicate n false) u,
      Ladner.index q < w.length)

/-- Stage `4 * i + 3` forcing witness (V6b): `D_i^w(0^n)` definitely rejects and `w` contains
some word of length `3 ^ (2 ^ n)`. -/
@[expose] def ForceV6b (i : ℕ) (w : List Bool) : Prop :=
  ∃ (n : ℕ),
    (∃ q ∈ partSet w, q.length = 3 ^ (2 ^ n)) ∧
    ¬(enumEECandidate i).accepts (partSet w) (List.replicate n false) ∧
    (∀ q ∈ (enumEECandidate i).queries (partSet w) (List.replicate n false),
      Ladner.index q < w.length)

theorem ForceV3b.mono {i : ℕ} {w v : List Bool} (hpre : w <+: v) (h : ForceV3b i w) :
    ForceV3b i v := by
  obtain ⟨x, hq, hout, hK⟩ := h
  have hagree : ∀ q ∈ (enumOracleCandidate i).queries (partSet w) x,
      q ∈ partSet w ↔ q ∈ partSet v :=
    fun q hqm => partSet_congr_of_prefix hpre (hq q hqm)
  have heval : (enumOracleCandidate i).eval (partSet v) x =
      (enumOracleCandidate i).eval (partSet w) x :=
    (OracleCandidate.eval_congr_queries (enumOracleCandidate i) x hagree).symm
  have hqeq : (enumOracleCandidate i).queries (partSet v) x =
      (enumOracleCandidate i).queries (partSet w) x :=
    (oracleQueries_congr_queries _ _ _ hagree).symm
  refine ⟨x, fun q hqm => lt_of_lt_of_le (hq q (hqeq ▸ hqm)) hpre.length_le,
    lt_of_lt_of_le (heval ▸ hout) hpre.length_le, ?_⟩
  rw [heval]
  exact (K_or_partSet_congr_of_prefix hpre (Nat.le_of_lt hout)).mpr hK

theorem ForceV4b.mono {i : ℕ} {w v : List Bool} (hpre : w <+: v) (h : ForceV4b i w) :
    ForceV4b i v := by
  obtain ⟨x, u, hx, hK, hacc, hq⟩ := h
  have hagree : ∀ q ∈ (enumNPCandidateLarge i).queries (partSet w) x u,
      q ∈ partSet w ↔ q ∈ partSet v :=
    fun q hqm => partSet_congr_of_prefix hpre (hq q hqm)
  have hqeq : (enumNPCandidateLarge i).queries (partSet v) x u =
      (enumNPCandidateLarge i).queries (partSet w) x u :=
    (oracleQueries_congr_queries _ _ _ hagree).symm
  exact ⟨x, u, lt_of_lt_of_le hx hpre.length_le,
    (K_or_partSet_congr_of_prefix hpre (Nat.le_of_lt hx)).mpr hK,
    ((enumNPCandidateLarge i).accepts_congr_queries hagree).mp hacc,
    fun q hqm => lt_of_lt_of_le (hq q (hqeq ▸ hqm)) hpre.length_le⟩

theorem ForceV5b.mono {i : ℕ} {w v : List Bool} (hpre : w <+: v) (h : ForceV5b i w) :
    ForceV5b i v := by
  obtain ⟨n, u, ⟨q0, hq0, hq0l⟩, hacc, hq⟩ := h
  have hagree : ∀ q ∈ (enumNEECandidate i).queries (partSet w) (List.replicate n false) u,
      q ∈ partSet w ↔ q ∈ partSet v :=
    fun q hqm => partSet_congr_of_prefix hpre (hq q hqm)
  have hqeq : (enumNEECandidate i).queries (partSet v) (List.replicate n false) u =
      (enumNEECandidate i).queries (partSet w) (List.replicate n false) u :=
    (oracleQueries_congr_queries _ _ _ hagree).symm
  exact ⟨n, u, ⟨q0, partSet_subset_of_prefix hpre hq0, hq0l⟩,
    ((enumNEECandidate i).accepts_congr_queries hagree).mp hacc,
    fun q hqm => lt_of_lt_of_le (hq q (hqeq ▸ hqm)) hpre.length_le⟩

theorem ForceV6b.mono {i : ℕ} {w v : List Bool} (hpre : w <+: v) (h : ForceV6b i w) :
    ForceV6b i v := by
  obtain ⟨n, ⟨q0, hq0, hq0l⟩, hrej, hq⟩ := h
  have hagree : ∀ q ∈ (enumEECandidate i).queries (partSet w) (List.replicate n false),
      q ∈ partSet w ↔ q ∈ partSet v :=
    fun q hqm => partSet_congr_of_prefix hpre (hq q hqm)
  have hqeq : (enumEECandidate i).queries (partSet v) (List.replicate n false) =
      (enumEECandidate i).queries (partSet w) (List.replicate n false) :=
    (oracleQueries_congr_queries _ _ _ hagree).symm
  exact ⟨n, ⟨q0, partSet_subset_of_prefix hpre hq0, hq0l⟩,
    fun hacc => hrej (((enumEECandidate i).accepts_congr_queries hagree).mpr hacc),
    fun q hqm => lt_of_lt_of_le (hq q (hqeq ▸ hqm)) hpre.length_le⟩

/-- A partial oracle `w` is `t`-valid (conditions V1–V6). -/
@[expose] def IsTValid (t : List ℕ) (w : List Bool) : Prop :=
  -- V1: only codewords, `p^k` (`p ≥ 41` prime, `k ≥ 1`), and `3 ^ (2 ^ n)`
  (∀ z ∈ partSet w,
    (∃ i x y, z = codeword i x y) ∨
    (∃ p k, Nat.Prime p ∧ 41 ≤ p ∧ 1 ≤ k ∧ z.length = p ^ k) ∨
    (∃ n, z.length = 3 ^ (2 ^ n))) ∧
  -- V2: every codeword `c(i, x, y) ∈ w` is a valid proof `F_i^w(x) = y ∉ K_∨^w`
  (∀ i x y, codeword i x y ∈ partSet w →
    (enumOracleCandidate i).eval (partSet w) x = y ∧ y ∉ K_or (partSet w)) ∧
  -- V3: proof-system stages `s % 4 = 0`
  (∀ (s : ℕ) (hs : s < t.length), s % 4 = 0 →
    (t[s] > 0 → ∀ x y, (enumOracleCandidate (s / 4)).eval (partSet w) x = y →
      t[s] ≤ Ladner.index (codeword (s / 4) x y) →
      Ladner.index (codeword (s / 4) x y) < w.length →
      codeword (s / 4) x y ∈ partSet w) ∧
    (t[s] = 0 → ForceV3b (s / 4) w)) ∧
  -- V4: `NP`-machine stages `s % 4 = 1`
  (∀ (s : ℕ) (hs : s < t.length), s % 4 = 1 →
    (t[s] > 0 →
      (∀ z ∈ partSet w, ∀ k ≥ 1, z.length ≠ t[s] ^ k) ∧
      (∀ (s' : ℕ) (hs' : s' < t.length), s' < s → s' % 4 = 0 → t[s'] = 0 →
        ∀ x y, codeword (s' / 4) x y ∈ partSet w → (codeword (s' / 4) x y).length < t[s])) ∧
    (t[s] = 0 → ForceV4b (s / 4) w)) ∧
  -- V5: `coNEE`-machine stages `s % 4 = 2`
  (∀ (s : ℕ) (hs : s < t.length), s % 4 = 2 →
    (t[s] > 0 →
      (∀ z ∈ partSet w, z.length ≠ t[s]) ∧
      (∀ (s' : ℕ) (hs' : s' < t.length), s' < s → s' % 4 = 0 → t[s'] = 0 →
        ∀ x y, codeword (s' / 4) x y ∈ partSet w → (codeword (s' / 4) x y).length < t[s])) ∧
    (t[s] = 0 → ForceV5b (s / 4) w)) ∧
  -- V6: `EE`-machine stages `s % 4 = 3`
  (∀ (s : ℕ) (hs : s < t.length), s % 4 = 3 →
    (t[s] > 0 →
      (∀ z ∈ partSet w, z.length ≠ t[s]) ∧
      (∀ (s' : ℕ) (hs' : s' < t.length), s' < s → s' % 4 = 0 → t[s'] = 0 →
        ∀ x y, codeword (s' / 4) x y ∈ partSet w → (codeword (s' / 4) x y).length < t[s])) ∧
    (t[s] = 0 → ForceV6b (s / 4) w))

/-- **Claim 15 (disjointness in V1)**: codewords, `p^k`-length words (`p ≥ 41` prime), and
`3^(2^n)`-length words are pairwise disjoint. -/
theorem claim_15_V1_disjoint :
    (∀ i x y p k, Nat.Prime p → 41 ≤ p → 1 ≤ k → (codeword i x y).length ≠ p ^ k) ∧
    (∀ i x y n, (codeword i x y).length ≠ 3 ^ (2 ^ n)) ∧
    (∀ p k n, Nat.Prime p → 41 ≤ p → 1 ≤ k → p ^ k ≠ 3 ^ (2 ^ n)) := by
  refine ⟨fun i x y p k hp hp41 _ h => ?_, fun i x y n h => ?_,
    fun p k n hp hp41 hk => prime_pow_ne_three_pow hp hp41 hk⟩
  · have h1 := length_codeword_even i x y
    have h2 := prime_pow_odd hp hp41 (k := k)
    omega
  · have h1 := length_codeword_even i x y
    have h2 := three_pow_two_pow_odd n
    omega

/-- Restricting the commitment list `t` to a prefix `t.take k` preserves `TListValid` and
`IsTValid`. -/
theorem TListValid.take {t : List ℕ} (ht : TListValid t) (k : ℕ) : TListValid (t.take k) := by
  have hle : (t.take k).length ≤ t.length := (List.take_prefix k t).length_le
  refine ⟨fun s hs h1 => ?_, fun s hs h23 => ?_, fun s₁ s₂ h₁ h₂ hlt hne => ?_⟩
  · have hs' : s < t.length := lt_of_lt_of_le hs hle
    simpa [List.getElem_take] using ht.1 s hs' h1
  · have hs' : s < t.length := lt_of_lt_of_le hs hle
    simpa [List.getElem_take] using ht.2.1 s hs' h23
  · have h₁' : s₁ < t.length := lt_of_lt_of_le h₁ hle
    have h₂' : s₂ < t.length := lt_of_lt_of_le h₂ hle
    simp only [List.getElem_take] at hne ⊢
    exact ht.2.2 s₁ s₂ h₁' h₂' hlt hne

theorem IsTValid.take {t : List ℕ} {w : List Bool} (hw : IsTValid t w) (k : ℕ) :
    IsTValid (t.take k) w := by
  have hle : (t.take k).length ≤ t.length := (List.take_prefix k t).length_le
  rcases hw with ⟨hV1, hV2, hV3, hV4, hV5, hV6⟩
  refine ⟨hV1, hV2, ?_, ?_, ?_, ?_⟩
  · intro s hs h0
    have hs' : s < t.length := lt_of_lt_of_le hs hle
    simpa [List.getElem_take] using hV3 s hs' h0
  · intro s hs h1
    have hs' : s < t.length := lt_of_lt_of_le hs hle
    have h := hV4 s hs' h1
    simp only [List.getElem_take]
    refine ⟨fun hpos => ⟨(h.1 hpos).1, fun s' hs't hlt h0 hzero => ?_⟩, h.2⟩
    have hs't' : s' < t.length := lt_of_lt_of_le hs't hle
    exact (h.1 hpos).2 s' hs't' hlt h0 hzero
  · intro s hs h2
    have hs' : s < t.length := lt_of_lt_of_le hs hle
    have h := hV5 s hs' h2
    simp only [List.getElem_take]
    refine ⟨fun hpos => ⟨(h.1 hpos).1, fun s' hs't hlt h0 hzero => ?_⟩, h.2⟩
    have hs't' : s' < t.length := lt_of_lt_of_le hs't hle
    exact (h.1 hpos).2 s' hs't' hlt h0 hzero
  · intro s hs h3
    have hs' : s < t.length := lt_of_lt_of_le hs hle
    have h := hV6 s hs' h3
    simp only [List.getElem_take]
    refine ⟨fun hpos => ⟨(h.1 hpos).1, fun s' hs't hlt h0 hzero => ?_⟩, h.2⟩
    have hs't' : s' < t.length := lt_of_lt_of_le hs't hle
    exact (h.1 hpos).2 s' hs't' hlt h0 hzero

/-- **Claim 16 (convexity of `t`-validity)**: if `u` and `w` are `t`-valid and `u <+: v <+: w`,
then `v` is `t`-valid. -/
theorem claim_16_between {t : List ℕ} {u v w : List Bool}
    (hu : IsTValid t u) (hw : IsTValid t w) (huv : u <+: v) (hvw : v <+: w) :
    IsTValid t v := by
  have hsub : ∀ z, z ∈ partSet v → z ∈ partSet w := fun z hz => partSet_subset_of_prefix hvw hz
  refine ⟨fun z hz => hw.1 z (hsub z hz), ?_, ?_, ?_, ?_, ?_⟩
  · -- V2
    intro i x y hmem
    have hmemw := hsub _ hmem
    have hlt : Ladner.index (codeword i x y) < v.length := hmem.1
    obtain ⟨_, _, heval⟩ := claim_14_eval hvw (Nat.le_of_lt hlt)
    have hK := claim_14_K_or hvw (Nat.le_of_lt hlt)
    obtain ⟨hFw, hKw⟩ := hw.2.1 i x y hmemw
    refine ⟨heval.symm.trans hFw, fun hKv => hKw ?_⟩
    rw [← hFw, hK, heval.symm.trans hFw]
    exact hKv
  · -- V3
    intro s hs h0
    refine ⟨fun hpos x y hFv hge hlt => ?_, fun hz => (hu.2.2.1 s hs h0).2 hz |>.mono huv⟩
    obtain ⟨_, _, heval⟩ := claim_14_eval hvw (Nat.le_of_lt hlt)
    have hFw : (enumOracleCandidate (s / 4)).eval (partSet w) x = y := heval.trans hFv
    have hmemw := (hw.2.2.1 s hs h0).1 hpos x y hFw hge (lt_of_lt_of_le hlt hvw.length_le)
    exact (partSet_congr_of_prefix hvw hlt).mpr hmemw
  · -- V4
    intro s hs h1
    refine ⟨fun hpos => ⟨fun z hz => (hw.2.2.2.1 s hs h1).1 hpos |>.1 z (hsub z hz),
      fun s' hs' hlt h0 hzero x y hmem =>
        (hw.2.2.2.1 s hs h1).1 hpos |>.2 s' hs' hlt h0 hzero x y (hsub _ hmem)⟩,
      fun hz => (hu.2.2.2.1 s hs h1).2 hz |>.mono huv⟩
  · -- V5
    intro s hs h2
    refine ⟨fun hpos => ⟨fun z hz => (hw.2.2.2.2.1 s hs h2).1 hpos |>.1 z (hsub z hz),
      fun s' hs' hlt h0 hzero x y hmem =>
        (hw.2.2.2.2.1 s hs h2).1 hpos |>.2 s' hs' hlt h0 hzero x y (hsub _ hmem)⟩,
      fun hz => (hu.2.2.2.2.1 s hs h2).2 hz |>.mono huv⟩
  · -- V6
    intro s hs h3
    refine ⟨fun hpos => ⟨fun z hz => (hw.2.2.2.2.2 s hs h3).1 hpos |>.1 z (hsub z hz),
      fun s' hs' hlt h0 hzero x y hmem =>
        (hw.2.2.2.2.2 s hs h3).1 hpos |>.2 s' hs' hlt h0 hzero x y (hsub _ hmem)⟩,
      fun hz => (hu.2.2.2.2.2 s hs h3).2 hz |>.mono huv⟩

/-- Stage-soundness invariant for `F_i`: whenever `t[4 * i] > 0`, no `(t.take (4 * i))`-valid
extension of `w₀` can force `F_i` to output a word in `K_∨`. -/
@[expose] def NoForceF (t : List ℕ) (w₀ : List Bool) : Prop :=
  ∀ (s : ℕ) (hs : s < t.length), s % 4 = 0 → t[s] > 0 →
    ¬∃ v : List Bool, w₀ <+: v ∧ IsTValid (t.take s) v ∧ ForceV3b (s / 4) v

/-! ### Claim 17: One-bit extensions of `t`-valid partial oracles -/

/-- General lemma for appending `false` to a `t`-valid partial oracle `w`: `w ++ [false]` is
`t`-valid whenever `Ladner.word w.length` is not required by V3a to be put into the oracle. -/
theorem isTValid_append_false {t : List ℕ} {w : List Bool} (hw : IsTValid t w)
    (hNoV3a : ∀ (s : ℕ) (hs : s < t.length), s % 4 = 0 → t[s] > 0 →
      ∀ x y, Ladner.word w.length = codeword (s / 4) x y →
        t[s] ≤ w.length → (enumOracleCandidate (s / 4)).eval (partSet w) x ≠ y) :
    IsTValid t (w ++ [false]) := by
  have hpre : w <+: w ++ [false] := List.prefix_append w [false]
  have hpart : ∀ z, z ∈ partSet (w ++ [false]) ↔ z ∈ partSet w := by
    intro z
    rw [partSet_append_singleton]
    simp
  refine ⟨fun z hz => hw.1 z ((hpart z).mp hz), ?_, ?_, ?_, ?_, ?_⟩
  · -- V2
    intro i x y hmem
    have hmemw := (hpart _).mp hmem
    obtain ⟨_, _, heval⟩ := claim_14_eval hpre (Nat.le_of_lt hmemw.1)
    have hK := claim_14_K_or hpre (Nat.le_of_lt hmemw.1)
    obtain ⟨hFw, hKw⟩ := hw.2.1 i x y hmemw
    refine ⟨heval.trans hFw, fun hKv => hKw ?_⟩
    rw [← hFw, ← hK, heval.trans hFw]
    exact hKv
  · -- V3
    intro s hs h0
    refine ⟨fun hpos x y hFv hge hlt => ?_, fun hz => (hw.2.2.1 s hs h0).2 hz |>.mono hpre⟩
    rw [List.length_append, List.length_singleton] at hlt
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hltw | heq
    · obtain ⟨_, _, heval⟩ := claim_14_eval hpre (Nat.le_of_lt hltw)
      have hFw : (enumOracleCandidate (s / 4)).eval (partSet w) x = y := heval.symm.trans hFv
      exact (hpart _).mpr ((hw.2.2.1 s hs h0).1 hpos x y hFw hge hltw)
    · obtain ⟨_, _, heval⟩ := claim_14_eval hpre (le_of_eq heq)
      have hFw : (enumOracleCandidate (s / 4)).eval (partSet w) x = y := heval.symm.trans hFv
      have hword : Ladner.word w.length = codeword (s / 4) x y := by
        rw [← heq, Ladner.word_index]
      exact absurd hFw (hNoV3a s hs h0 hpos x y hword (heq ▸ hge))
  · -- V4
    intro s hs h1
    refine ⟨fun hpos => ⟨fun z hz => (hw.2.2.2.1 s hs h1).1 hpos |>.1 z ((hpart z).mp hz),
      fun s' hs' hlt h0 hzero x y hmem =>
        (hw.2.2.2.1 s hs h1).1 hpos |>.2 s' hs' hlt h0 hzero x y ((hpart _).mp hmem)⟩,
      fun hz => (hw.2.2.2.1 s hs h1).2 hz |>.mono hpre⟩
  · -- V5
    intro s hs h2
    refine ⟨fun hpos => ⟨fun z hz => (hw.2.2.2.2.1 s hs h2).1 hpos |>.1 z ((hpart z).mp hz),
      fun s' hs' hlt h0 hzero x y hmem =>
        (hw.2.2.2.2.1 s hs h2).1 hpos |>.2 s' hs' hlt h0 hzero x y ((hpart _).mp hmem)⟩,
      fun hz => (hw.2.2.2.2.1 s hs h2).2 hz |>.mono hpre⟩
  · -- V6
    intro s hs h3
    refine ⟨fun hpos => ⟨fun z hz => (hw.2.2.2.2.2 s hs h3).1 hpos |>.1 z ((hpart z).mp hz),
      fun s' hs' hlt h0 hzero x y hmem =>
        (hw.2.2.2.2.2 s hs h3).1 hpos |>.2 s' hs' hlt h0 hzero x y ((hpart _).mp hmem)⟩,
      fun hz => (hw.2.2.2.2.2 s hs h3).2 hz |>.mono hpre⟩

/-- General lemma for appending `true` to a `t`-valid partial oracle `w`. -/
theorem isTValid_append_true {t : List ℕ} {w : List Bool} (hw : IsTValid t w)
    (hV1z : (∃ i x y, Ladner.word w.length = codeword i x y) ∨
      (∃ p k, Nat.Prime p ∧ 41 ≤ p ∧ 1 ≤ k ∧ (Ladner.word w.length).length = p ^ k) ∨
      (∃ n, (Ladner.word w.length).length = 3 ^ (2 ^ n)))
    (hV2z : ∀ i x y, Ladner.word w.length = codeword i x y →
      (enumOracleCandidate i).eval (partSet w) x = y ∧ y ∉ K_or (partSet w))
    (hV4z : ∀ (s : ℕ) (hs : s < t.length), s % 4 = 1 → t[s] > 0 →
      (∀ k ≥ 1, (Ladner.word w.length).length ≠ t[s] ^ k) ∧
      (∀ (s' : ℕ) (hs' : s' < t.length), s' < s → s' % 4 = 0 → t[s'] = 0 →
        ∀ x y, Ladner.word w.length = codeword (s' / 4) x y →
          (codeword (s' / 4) x y).length < t[s]))
    (hV56z : ∀ (s : ℕ) (hs : s < t.length), (s % 4 = 2 ∨ s % 4 = 3) → t[s] > 0 →
      (Ladner.word w.length).length ≠ t[s] ∧
      (∀ (s' : ℕ) (hs' : s' < t.length), s' < s → s' % 4 = 0 → t[s'] = 0 →
        ∀ x y, Ladner.word w.length = codeword (s' / 4) x y →
          (codeword (s' / 4) x y).length < t[s])) :
    IsTValid t (w ++ [true]) := by
  have hpre : w <+: w ++ [true] := List.prefix_append w [true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- V1
    intro z hz
    rw [partSet_append_singleton] at hz
    rcases hz with hzw | ⟨hzidx, _⟩
    · exact hw.1 z hzw
    · have hzeq : z = Ladner.word w.length := by rw [← hzidx, Ladner.word_index]
      rwa [hzeq]
  · -- V2
    intro i x y hmem
    rw [partSet_append_singleton] at hmem
    rcases hmem with hmemw | ⟨hzidx, _⟩
    · obtain ⟨_, _, heval⟩ := claim_14_eval hpre (Nat.le_of_lt hmemw.1)
      have hK := claim_14_K_or hpre (Nat.le_of_lt hmemw.1)
      obtain ⟨hFw, hKw⟩ := hw.2.1 i x y hmemw
      refine ⟨heval.trans hFw, fun hKv => hKw ?_⟩
      rw [← hFw, ← hK, heval.trans hFw]
      exact hKv
    · have hword : Ladner.word w.length = codeword i x y := by rw [← hzidx, Ladner.word_index]
      obtain ⟨_, _, heval⟩ := claim_14_eval hpre (le_of_eq hzidx)
      have hK := claim_14_K_or hpre (le_of_eq hzidx)
      obtain ⟨hFw, hKw⟩ := hV2z i x y hword
      refine ⟨heval.trans hFw, fun hKv => hKw ?_⟩
      rw [← hFw, ← hK, heval.trans hFw]
      exact hKv
  · -- V3
    intro s hs h0
    refine ⟨fun hpos x y hFv hge hlt => ?_, fun hz => (hw.2.2.1 s hs h0).2 hz |>.mono hpre⟩
    rw [List.length_append, List.length_singleton] at hlt
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hltw | heq
    · obtain ⟨_, _, heval⟩ := claim_14_eval hpre (Nat.le_of_lt hltw)
      have hFw : (enumOracleCandidate (s / 4)).eval (partSet w) x = y := heval.symm.trans hFv
      exact partSet_subset_of_prefix hpre ((hw.2.2.1 s hs h0).1 hpos x y hFw hge hltw)
    · rw [partSet_append_singleton]
      exact Or.inr ⟨heq, rfl⟩
  · -- V4
    intro s hs h1
    refine ⟨fun hpos => ⟨fun z hz k hk => ?_, fun s' hs' hlt h0 hzero x y hmem => ?_⟩,
      fun hz => (hw.2.2.2.1 s hs h1).2 hz |>.mono hpre⟩
    · rw [partSet_append_singleton] at hz
      rcases hz with hzw | ⟨hzidx, _⟩
      · exact (hw.2.2.2.1 s hs h1).1 hpos |>.1 z hzw k hk
      · have hzeq : z = Ladner.word w.length := by rw [← hzidx, Ladner.word_index]
        rw [hzeq]
        exact (hV4z s hs h1 hpos).1 k hk
    · rw [partSet_append_singleton] at hmem
      rcases hmem with hmw | ⟨hzidx, _⟩
      · exact (hw.2.2.2.1 s hs h1).1 hpos |>.2 s' hs' hlt h0 hzero x y hmw
      · have hword : Ladner.word w.length = codeword (s' / 4) x y := by
          rw [← hzidx, Ladner.word_index]
        exact (hV4z s hs h1 hpos).2 s' hs' hlt h0 hzero x y hword
  · -- V5
    intro s hs h2
    refine ⟨fun hpos => ⟨fun z hz => ?_, fun s' hs' hlt h0 hzero x y hmem => ?_⟩,
      fun hz => (hw.2.2.2.2.1 s hs h2).2 hz |>.mono hpre⟩
    · rw [partSet_append_singleton] at hz
      rcases hz with hzw | ⟨hzidx, _⟩
      · exact (hw.2.2.2.2.1 s hs h2).1 hpos |>.1 z hzw
      · have hzeq : z = Ladner.word w.length := by rw [← hzidx, Ladner.word_index]
        rw [hzeq]
        exact (hV56z s hs (Or.inl h2) hpos).1
    · rw [partSet_append_singleton] at hmem
      rcases hmem with hmw | ⟨hzidx, _⟩
      · exact (hw.2.2.2.2.1 s hs h2).1 hpos |>.2 s' hs' hlt h0 hzero x y hmw
      · have hword : Ladner.word w.length = codeword (s' / 4) x y := by
          rw [← hzidx, Ladner.word_index]
        exact (hV56z s hs (Or.inl h2) hpos).2 s' hs' hlt h0 hzero x y hword
  · -- V6
    intro s hs h3
    refine ⟨fun hpos => ⟨fun z hz => ?_, fun s' hs' hlt h0 hzero x y hmem => ?_⟩,
      fun hz => (hw.2.2.2.2.2 s hs h3).2 hz |>.mono hpre⟩
    · rw [partSet_append_singleton] at hz
      rcases hz with hzw | ⟨hzidx, _⟩
      · exact (hw.2.2.2.2.2 s hs h3).1 hpos |>.1 z hzw
      · have hzeq : z = Ladner.word w.length := by rw [← hzidx, Ladner.word_index]
        rw [hzeq]
        exact (hV56z s hs (Or.inr h3) hpos).1
    · rw [partSet_append_singleton] at hmem
      rcases hmem with hmw | ⟨hzidx, _⟩
      · exact (hw.2.2.2.2.2 s hs h3).1 hpos |>.2 s' hs' hlt h0 hzero x y hmw
      · have hword : Ladner.word w.length = codeword (s' / 4) x y := by
          rw [← hzidx, Ladner.word_index]
        exact (hV56z s hs (Or.inr h3) hpos).2 s' hs' hlt h0 hzero x y hword


/-- Injective decomposition of `codeword`. -/
theorem codeword_eq_iff {i₁ i₂ : ℕ} {x₁ x₂ y₁ y₂ : List Bool} :
    codeword i₁ x₁ y₁ = codeword i₂ x₂ y₂ ↔ i₁ = i₂ ∧ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    have hinj := @codeword_injective (i₁, (x₁, y₁)) (i₂, (x₂, y₂)) h
    exact ⟨congrArg Prod.fst hinj, congrArg (fun p => p.2.1) hinj, congrArg (fun p => p.2.2) hinj⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- **Claim 17 (part 1a, clean version with `TListValid`)**. -/
theorem claim_17_1a {t : List ℕ} {w₀ w : List Bool}
    (hT : TListValid t) (hNoF : NoForceF t w₀) (hpre₀ : w₀ <+: w) (hw : IsTValid t w)
    {i : ℕ} {x y : List Bool} (hi : 4 * i < t.length) (hpos : t[4 * i] > 0)
    (hword : Ladner.word w.length = codeword i x y)
    (hFeq : (enumOracleCandidate i).eval (partSet w) x = y) :
    IsTValid t (w ++ [true]) := by
  have hc_idx : Ladner.index (codeword i x y) = w.length := by
    rw [← hword, Ladner.index_word]
  have hnotK : y ∉ K_or (partSet w) := by
    intro hKy
    apply hNoF (4 * i) hi (by omega) hpos
    refine ⟨w, hpre₀, hw.take (4 * i), ?_⟩
    obtain ⟨hq, hout, _⟩ := claim_14_eval (List.prefix_refl w) (le_of_eq hc_idx)
    refine ⟨x, ?_, ?_, ?_⟩
    · simpa [Nat.mul_div_cancel_left i (by omega : 0 < 4)] using hq
    · simpa [Nat.mul_div_cancel_left i (by omega : 0 < 4)] using hout
    · simpa [Nat.mul_div_cancel_left i (by omega : 0 < 4), hFeq] using hKy
  apply isTValid_append_true hw (Or.inl ⟨i, x, y, hword⟩)
  · intro i' x' y' hword'
    rcases codeword_eq_iff.mp (hword.symm.trans hword') with ⟨rfl, rfl, rfl⟩
    exact ⟨hFeq, hnotK⟩
  · intro s hs h1 hpos'
    refine ⟨fun k hk => ?_, fun s' hs' hlt h0 hzero x' y' hword' => ?_⟩
    · rcases hT.1 s hs h1 with hz | ⟨hp, hp41⟩
      · omega
      · rw [hword]; exact claim_15_V1_disjoint.1 i x y t[s] k hp hp41 hk
    · rcases codeword_eq_iff.mp (hword.symm.trans hword') with ⟨hi_eq, _, _⟩
      have hs'_eq : s' = 4 * i := by omega
      subst hs'_eq
      omega
  · intro s hs h23 hpos'
    refine ⟨?_, fun s' hs' hlt h0 hzero x' y' hword' => ?_⟩
    · rcases hT.2.1 s hs h23 with hz | ⟨n, hn⟩
      · omega
      · rw [hword, hn]; exact claim_15_V1_disjoint.2.1 i x y n
    · rcases codeword_eq_iff.mp (hword.symm.trans hword') with ⟨hi_eq, _, _⟩
      have hs'_eq : s' = 4 * i := by omega
      subst hs'_eq
      omega

/-- **Claim 17 (part 3b)**: when `Ladner.word w.length = codeword i x y` with `4 * i ≥ t.length`
and `F_i^w(x) = y ∉ K_∨^w`, appending `true` is `t`-valid. -/
theorem claim_17_3b {t : List ℕ} {w : List Bool} (hT : TListValid t) (hw : IsTValid t w)
    {i : ℕ} {x y : List Bool} (hi : t.length ≤ 4 * i)
    (hword : Ladner.word w.length = codeword i x y)
    (hFeq : (enumOracleCandidate i).eval (partSet w) x = y)
    (hnotK : y ∉ K_or (partSet w)) :
    IsTValid t (w ++ [true]) := by
  apply isTValid_append_true hw (Or.inl ⟨i, x, y, hword⟩)
  · intro i' x' y' hword'
    rcases codeword_eq_iff.mp (hword.symm.trans hword') with ⟨rfl, rfl, rfl⟩
    exact ⟨hFeq, hnotK⟩
  · intro s hs h1 hpos'
    refine ⟨fun k hk => ?_, fun s' hs' hlt h0 _ x' y' hword' => ?_⟩
    · rcases hT.1 s hs h1 with hz | ⟨hp, hp41⟩
      · omega
      · rw [hword]; exact claim_15_V1_disjoint.1 i x y t[s] k hp hp41 hk
    · rcases codeword_eq_iff.mp (hword.symm.trans hword') with ⟨hi_eq, _, _⟩
      omega
  · intro s hs h23 hpos'
    refine ⟨?_, fun s' hs' hlt h0 _ x' y' hword' => ?_⟩
    · rcases hT.2.1 s hs h23 with hz | ⟨n, hn⟩
      · omega
      · rw [hword, hn]; exact claim_15_V1_disjoint.2.1 i x y n
    · rcases codeword_eq_iff.mp (hword.symm.trans hword') with ⟨hi_eq, _, _⟩
      omega

/-- **Claim 17 (part 4a)**: when `(Ladner.word w.length).length = p ^ k` with `p ≥ 41` prime,
`k ≥ 1`, and `p ∉ t`, appending `true` is `t`-valid. -/
theorem claim_17_4_prime {t : List ℕ} {w : List Bool} (hT : TListValid t) (hw : IsTValid t w)
    {p k : ℕ} (hp : Nat.Prime p) (hp41 : 41 ≤ p) (hk : 1 ≤ k)
    (hpNot : ∀ (s : ℕ) (hs : s < t.length), s % 4 = 1 → t[s] ≠ p)
    (hlen : (Ladner.word w.length).length = p ^ k) :
    IsTValid t (w ++ [true]) := by
  have hnotC : ∀ i x y, Ladner.word w.length ≠ codeword i x y := by
    intro i x y h
    exact claim_15_V1_disjoint.1 i x y p k hp hp41 hk (by rw [← h, hlen])
  apply isTValid_append_true hw (Or.inr (Or.inl ⟨p, k, hp, hp41, hk, hlen⟩))
  · intro i x y h; exact absurd h (hnotC i x y)
  · intro s hs h1 hpos'
    refine ⟨fun k' hk' => ?_, fun s' _ _ _ _ x y h => absurd h (hnotC _ x y)⟩
    rcases hT.1 s hs h1 with hz | ⟨hp', _⟩
    · omega
    · rw [hlen]
      intro heq
      exact hpNot s hs h1 (prime_pow_eq_iff hp hp' hk hk' heq).1.symm
  · intro s hs h23 hpos'
    refine ⟨?_, fun s' _ _ _ _ x y h => absurd h (hnotC _ x y)⟩
    rcases hT.2.1 s hs h23 with hz | ⟨n, hn⟩
    · omega
    · rw [hlen, hn]; exact claim_15_V1_disjoint.2.2 p k n hp hp41 hk

/-- **Claim 17 (part 4b)**: when `(Ladner.word w.length).length = 3 ^ (2 ^ n)` and `3 ^ (2 ^ n)`
does not appear in `t` at any `s % 4 ∈ {2, 3}`, appending `true` is `t`-valid. -/
theorem claim_17_4_three {t : List ℕ} {w : List Bool} (hT : TListValid t) (hw : IsTValid t w)
    {n : ℕ}
    (hNot : ∀ (s : ℕ) (hs : s < t.length), (s % 4 = 2 ∨ s % 4 = 3) → t[s] ≠ 3 ^ (2 ^ n))
    (hlen : (Ladner.word w.length).length = 3 ^ (2 ^ n)) :
    IsTValid t (w ++ [true]) := by
  have hnotC : ∀ i x y, Ladner.word w.length ≠ codeword i x y := by
    intro i x y h
    exact claim_15_V1_disjoint.2.1 i x y n (by rw [← h, hlen])
  apply isTValid_append_true hw (Or.inr (Or.inr ⟨n, hlen⟩))
  · intro i x y h; exact absurd h (hnotC i x y)
  · intro s hs h1 hpos'
    refine ⟨fun k' hk' => ?_, fun s' _ _ _ _ x y h => absurd h (hnotC _ x y)⟩
    rcases hT.1 s hs h1 with hz | ⟨hp', hp41'⟩
    · omega
    · rw [hlen]; exact (claim_15_V1_disjoint.2.2 t[s] k' n hp' hp41' hk').symm
  · intro s hs h23 hpos'
    refine ⟨?_, fun s' _ _ _ _ x y h => absurd h (hnotC _ x y)⟩
    rw [hlen]; exact (hNot s hs h23).symm

/-- **Claim 17 (existence of a one-bit extension)**: every `t`-valid `w ⊇ w₀` has a one-bit
`t`-valid extension `w ++ [b]`. -/
theorem exists_one_bit_ext {t : List ℕ} {w₀ w : List Bool}
    (hT : TListValid t) (hNoF : NoForceF t w₀) (hpre₀ : w₀ <+: w) (hw : IsTValid t w) :
    ∃ b : Bool, IsTValid t (w ++ [b]) := by
  classical
  by_cases h : ∃ (s : ℕ) (hs : s < t.length) (x y : List Bool),
      s % 4 = 0 ∧ t[s] > 0 ∧ t[s] ≤ w.length ∧
      Ladner.word w.length = codeword (s / 4) x y ∧
      (enumOracleCandidate (s / 4)).eval (partSet w) x = y
  · obtain ⟨s, hs, x, y, h0, hpos, _, hword, hFeq⟩ := h
    have hi : 4 * (s / 4) < t.length := by omega
    have hpos' : t[4 * (s / 4)]'hi > 0 := by
      have hs4 : 4 * (s / 4) = s := by omega
      simpa [hs4] using hpos
    exact ⟨true, claim_17_1a hT hNoF hpre₀ hw hi hpos' hword hFeq⟩
  · refine ⟨false, isTValid_append_false hw fun s hs h0 hpos x y hword hle hFeq => ?_⟩
    exact h ⟨s, hs, x, y, h0, hpos, hle, hword, hFeq⟩

/-! ### Elementary growth lemmas and large threshold existence for stages `s % 4 ∈ {1, 2, 3}` -/

theorem length_le_index (a : List Bool) : a.length ≤ Ladner.index a := by
  have h1 := Ladner.two_pow_length_word_le (Ladner.index a)
  rw [Ladner.word_index] at h1
  have h2 : a.length < 2 ^ a.length := Nat.lt_two_pow_self
  omega

private theorem sq_lt_two_pow_of_five_le : ∀ n : ℕ, 5 ≤ n → n ^ 2 < 2 ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : 5 ≤ m
    · have ihm := ih hm
      have hsq : 2 * m + 1 < m ^ 2 := by nlinarith
      calc (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
        _ < m ^ 2 + m ^ 2 := by omega
        _ = 2 * m ^ 2 := by ring
        _ < 2 * 2 ^ m := by omega
        _ = 2 ^ (m + 1) := by rw [pow_succ, Nat.mul_comm]
    · have hm4 : m = 4 := by omega
      subst hm4; norm_num

private theorem two_pow_succ_le_three_pow : ∀ n : ℕ, 2 ≤ n → 2 ^ (n + 1) ≤ 3 ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : 2 ≤ m
    · calc 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by rw [pow_succ, Nat.mul_comm]
        _ ≤ 2 * 3 ^ m := Nat.mul_le_mul_left 2 (ih hm)
        _ ≤ 3 * 3 ^ m := Nat.mul_le_mul_right _ (by omega)
        _ = 3 ^ (m + 1) := by rw [pow_succ, Nat.mul_comm]
    · have hm1 : m = 1 := by omega
      subst hm1; norm_num

/-- Upper bound on initial query weight of `M_i` on `u' = encList encBits (vWord12 L :: xs)` with
`u'.length ≤ (2 * CV12 + 3) * (L + 1) ^ eV12`. -/
@[expose] noncomputable def stagePrimeThreshold (i : ℕ) (L : ℕ) : ℕ :=
  ((enumNPCandidateLarge i).stepBound ((2 * CV12 + 3) * (L + 1) ^ eV12) + 1) ^ 2

theorem stagePrimeThreshold_eq (i : ℕ) (L : ℕ) :
    stagePrimeThreshold i L =
      ((enumNPCandidateLarge i).stepBound ((2 * CV12 + 3) * (L + 1) ^ eV12) + 1) ^ 2 := rfl

theorem exists_large_prime_for_stage (i B : ℕ)
    (hdeg : (enumNPCandidateLarge i).totalDeg ≤ i) :
    ∃ p : ℕ, Nat.Prime p ∧ 41 ≤ p ∧ B < p ∧
      (∀ k ≥ 1, 2 * stagePrimeThreshold i (p ^ k) < 2 ^ (p ^ k)) ∧
      (∀ k ≥ 1, ∀ j ≥ i,
        stagePrimeThreshold i (p ^ k) < 2 * (max 2 (p ^ k)) ^ (4 * (j + 1) * (eV12 + 1))) := by
  let M := enumNPCandidateLarge i; let cM := M.1.2.2.2.1; let dM := M.1.2.2.2.2
  let cW := M.2.1; let dW := M.2.2; let D := 2 * eV12 * M.totalDeg
  let A := (2 * CV12 + 4) * 2 ^ eV12; let B₁ := (2 + cW) * A ^ (dW + 1)
  let K := (cM * B₁ ^ dM + 1) ^ 2
  have hpoly : ∀ L ≥ 2, stagePrimeThreshold i L ≤ K * L ^ D := by
    intro L hL
    let n := (2 * CV12 + 3) * (L + 1) ^ eV12
    have hL1 : L + 1 ≤ 2 * L := by omega
    have h1L : 1 ≤ L ^ eV12 := Nat.one_le_pow _ _ (by omega)
    have hn1 : n + 1 ≤ A * L ^ eV12 := by
      calc n + 1 = (2 * CV12 + 3) * (L + 1) ^ eV12 + 1 := rfl
        _ ≤ (2 * CV12 + 3) * (2 * L) ^ eV12 + 2 ^ eV12 * L ^ eV12 := by
          refine Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL1 _)) ?_
          exact Nat.mul_le_mul (Nat.one_le_pow _ _ (by norm_num)) h1L
        _ = ((2 * CV12 + 3) * 2 ^ eV12 + 2 ^ eV12) * L ^ eV12 := by rw [mul_pow]; ring
        _ = A * L ^ eV12 := by dsimp only [A]; ring
    have harg : 2 * n + 1 + M.witnessLen n + 1 ≤ B₁ * L ^ (eV12 * (dW + 1)) := by
      have hpow_le : n + 1 ≤ (n + 1) ^ (dW + 1) := le_self_pow₀ (by omega) (by omega)
      have hpow_le2 : (n + 1) ^ dW ≤ (n + 1) ^ (dW + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      calc 2 * n + 1 + M.witnessLen n + 1
          = 2 * (n + 1) + cW * (n + 1) ^ dW := by rw [NPCandidate.witnessLen_eq]; ring
        _ ≤ 2 * (n + 1) ^ (dW + 1) + cW * (n + 1) ^ (dW + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 hpow_le) (Nat.mul_le_mul_left cW hpow_le2)
        _ = (2 + cW) * (n + 1) ^ (dW + 1) := by ring
        _ ≤ (2 + cW) * (A * L ^ eV12) ^ (dW + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn1 _)
        _ = B₁ * L ^ (eV12 * (dW + 1)) := by dsimp only [B₁]; rw [mul_pow, ← pow_mul]; ring
    have hstep : M.stepBound n + 1 ≤ (cM * B₁ ^ dM + 1) * L ^ (eV12 * M.totalDeg) := by
      have h1Lp : 1 ≤ L ^ (eV12 * M.totalDeg) := Nat.one_le_pow _ _ (by omega)
      have hexp : eV12 * (dW + 1) * dM = eV12 * M.totalDeg := by
        rw [NPCandidate.totalDeg_eq]; dsimp only [M, dW, dM]; ring
      calc M.stepBound n + 1
          = cM * (2 * n + 1 + M.witnessLen n + 1) ^ dM + 1 := rfl
        _ ≤ cM * (B₁ * L ^ (eV12 * (dW + 1))) ^ dM + 1 * L ^ (eV12 * M.totalDeg) := by
          refine Nat.add_le_add (Nat.mul_le_mul_left cM (Nat.pow_le_pow_left harg dM)) ?_
          simpa using h1Lp
        _ = (cM * B₁ ^ dM + 1) * L ^ (eV12 * M.totalDeg) := by
          rw [mul_pow, ← pow_mul, hexp]; ring
    calc stagePrimeThreshold i L = (M.stepBound n + 1) ^ 2 := rfl
      _ ≤ ((cM * B₁ ^ dM + 1) * L ^ (eV12 * M.totalDeg)) ^ 2 := Nat.pow_le_pow_left hstep 2
      _ = K * L ^ D := by dsimp only [K, D]; rw [mul_pow, ← pow_mul]; ring_nf
  have hlim : Filter.Tendsto (fun L : ℕ => ((L : ℝ) ^ D) / (2 : ℝ) ^ L) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt D (by norm_num : (1 : ℝ) < 2)
  have hev := hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * (K : ℝ) + 1)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  obtain ⟨p, hpGe, hpPrime⟩ := Nat.exists_infinite_primes (max (max 41 (B + 1)) (max N₀ (K + 1)))
  have hp41 : 41 ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hpGe
  have hpB : B < p := lt_of_lt_of_le (Nat.lt_succ_self B)
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hpGe)
  have hpN₀ : N₀ ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpGe
  have hpK : K + 1 ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpGe
  refine ⟨p, hpPrime, hp41, hpB, ?_, ?_⟩
  · intro k hk
    have hpk_ge : p ≤ p ^ k := le_self_pow₀ (by omega) (by omega)
    have hL2 : 2 ≤ p ^ k := by omega
    have hLN₀ : N₀ ≤ p ^ k := le_trans hpN₀ hpk_ge
    have hreal := hN₀ (p ^ k) hLN₀
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (p ^ k) := by positivity
    have hpos2 : (0 : ℝ) < 2 * (K : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ hpos hpos2, one_mul] at hreal
    have hnat : (p ^ k) ^ D * (2 * K + 1) < 2 ^ (p ^ k) := by exact_mod_cast hreal
    have hle := hpoly (p ^ k) hL2
    calc 2 * stagePrimeThreshold i (p ^ k) ≤ 2 * (K * (p ^ k) ^ D) := by omega
      _ ≤ (p ^ k) ^ D * (2 * K + 1) := by
          have : 2 * (K * (p ^ k) ^ D) = (p ^ k) ^ D * (2 * K) := by ring
          rw [this]; exact Nat.mul_le_mul_left _ (by omega)
      _ < 2 ^ (p ^ k) := hnat
  · intro k hk j hj
    have hpk_ge : p ≤ p ^ k := le_self_pow₀ (by omega) (by omega)
    have hL2 : 2 ≤ p ^ k := by omega
    have hmax : max 2 (p ^ k) = p ^ k := max_eq_right hL2
    rw [hmax]
    have hD_lt : D + 1 ≤ 4 * (j + 1) * (eV12 + 1) := by
      have heV := two_le_eV12; dsimp only [D]; nlinarith
    have hle := hpoly (p ^ k) hL2
    have hKL : K < p ^ k := by omega
    have hpow_pos : 0 < (p ^ k) ^ D := Nat.pos_of_ne_zero (by positivity)
    calc stagePrimeThreshold i (p ^ k) ≤ K * (p ^ k) ^ D := hle
      _ < (p ^ k) * (p ^ k) ^ D := Nat.mul_lt_mul_of_pos_right hKL hpow_pos
      _ = (p ^ k) ^ (D + 1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ (p ^ k) ^ (4 * (j + 1) * (eV12 + 1)) := Nat.pow_le_pow_right (by omega) hD_lt
      _ < 2 * (p ^ k) ^ (4 * (j + 1) * (eV12 + 1)) := by
        have : 0 < (p ^ k) ^ (4 * (j + 1) * (eV12 + 1)) := Nat.pos_of_ne_zero (by positivity)
        omega

/-- Large `3 ^ (2 ^ n)` witness existence for stages `s % 4 ∈ {2, 3}` (double-exponential
machines with exponent multiplier `d ≤ i`). -/
theorem exists_large_three_pow_for_stage (i B c d : ℕ) (hd : d ≤ i) :
    ∃ n : ℕ, B < 3 ^ (2 ^ n) ∧
      2 * (c * 2 ^ (d * 2 ^ n) + 1) ^ 2 < 2 ^ (3 ^ (2 ^ n)) ∧
      (∀ j ≥ i, (c * 2 ^ (d * 2 ^ n) + 1) ^ 2 <
        2 * (max 2 (3 ^ (2 ^ n))) ^ (4 * (j + 1) * (eV12 + 1))) := by
  let n := max 3 (B + 2 * (c + 1) ^ 2 + 2 * d + 5)
  let M := 2 ^ n
  have hn3 : 3 ≤ n := le_max_left _ _
  have hM5 : 5 ≤ M := by
    have : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn3
    dsimp only [M]; omega
  have hn_le_M : n ≤ M := Nat.le_of_lt Nat.lt_two_pow_self
  have hM_ge : B + 2 * (c + 1) ^ 2 + 2 * d + 5 ≤ M := le_trans (le_max_right _ _) hn_le_M
  have hsq : (c * 2 ^ (d * M) + 1) ^ 2 ≤ (c + 1) ^ 2 * 2 ^ (2 * d * M) := by
    have h1 : c * 2 ^ (d * M) + 1 ≤ (c + 1) * 2 ^ (d * M) := by
      have : 1 ≤ 2 ^ (d * M) := Nat.one_le_two_pow; nlinarith
    calc (c * 2 ^ (d * M) + 1) ^ 2 ≤ ((c + 1) * 2 ^ (d * M)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (c + 1) ^ 2 * 2 ^ (2 * d * M) := by rw [mul_pow, ← pow_mul]; ring_nf
  refine ⟨n, ?_, ?_, ?_⟩
  · have hMlt : M < 3 ^ M := lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_left (by norm_num) M)
    dsimp only [M] at hMlt hM_ge ⊢; omega
  · have h2c : 2 * (c + 1) ^ 2 < 2 ^ (2 * (c + 1) ^ 2) := Nat.lt_two_pow_self
    have hexp : 2 * (c + 1) ^ 2 + 2 * d * M < 3 ^ M := by
      have h1 : 2 * (c + 1) ^ 2 + 2 * d * M ≤ 2 * M ^ 2 := by nlinarith
      have h2 : 2 * M ^ 2 < 2 ^ (M + 1) := by
        have hsqlt := sq_lt_two_pow_of_five_le M hM5
        calc 2 * M ^ 2 < 2 * 2 ^ M := by omega
          _ = 2 ^ (M + 1) := by rw [pow_succ, Nat.mul_comm]
      have h3 : 2 ^ (M + 1) ≤ 3 ^ M := two_pow_succ_le_three_pow M (by omega)
      omega
    calc 2 * (c * 2 ^ (d * M) + 1) ^ 2
        ≤ (2 * (c + 1) ^ 2) * 2 ^ (2 * d * M) := by nlinarith
      _ < 2 ^ (2 * (c + 1) ^ 2) * 2 ^ (2 * d * M) :=
        Nat.mul_lt_mul_of_pos_right h2c (Nat.pos_of_ne_zero (by positivity))
      _ = 2 ^ (2 * (c + 1) ^ 2 + 2 * d * M) := by rw [← pow_add]
      _ < 2 ^ (3 ^ M) := Nat.pow_lt_pow_right (by norm_num) hexp
  · intro j hj
    have h3ge2 : 2 ≤ 3 ^ M := by
      have : 3 ^ 1 ≤ 3 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [max_eq_right h3ge2]
    have hE : 2 * d + 1 ≤ 4 * (j + 1) * (eV12 + 1) := by
      have := two_le_eV12; nlinarith
    have hc_lt : (c + 1) ^ 2 < 2 ^ M := lt_of_lt_of_le (by omega) Nat.lt_two_pow_self
    calc (c * 2 ^ (d * M) + 1) ^ 2
        ≤ (c + 1) ^ 2 * 2 ^ (2 * d * M) := hsq
      _ < 2 ^ M * 2 ^ (2 * d * M) :=
        Nat.mul_lt_mul_of_pos_right hc_lt (Nat.pos_of_ne_zero (by positivity))
      _ = 2 ^ ((2 * d + 1) * M) := by rw [← pow_add]; ring_nf
      _ = (2 ^ M) ^ (2 * d + 1) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ (3 ^ M) ^ (2 * d + 1) := Nat.pow_le_pow_left (Nat.pow_le_pow_left (by norm_num) M) _
      _ ≤ (3 ^ M) ^ (4 * (j + 1) * (eV12 + 1)) := Nat.pow_le_pow_right (by omega) hE
      _ < 2 * (3 ^ M) ^ (4 * (j + 1) * (eV12 + 1)) := by
        have : 0 < (3 ^ M) ^ (4 * (j + 1) * (eV12 + 1)) := Nat.pos_of_ne_zero (by positivity)
        omega

/-! ### Stage construction (`OptStageState`, `optStageSeq`, `oracleOptUnion`) -/

/-- Valid state after `s` stages of the Theorem 12 oracle construction. -/
structure OptStageState (s : ℕ) where
  /-- Stage parameter list `t` of length `s`. -/
  t : List ℕ
  /-- Finite partial oracle `w`. -/
  w : List Bool
  htLen : t.length = s
  hT : TListValid t
  hw : IsTValid t w
  hNoF : NoForceF t w
  hwLen : s ≤ w.length

/-- Upper bound on all entries of `l : List ℕ`. -/
@[expose] def listMax (l : List ℕ) : ℕ :=
  l.foldr max 0

theorem getElem_le_listMax {l : List ℕ} {k : ℕ} (hk : k < l.length) : l[k] ≤ listMax l := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a tl ih =>
    cases k with
    | zero => exact le_max_left a (listMax tl)
    | succ k' =>
      simp only [List.length_cons] at hk
      exact le_trans (ih (by omega)) (le_max_right a (listMax tl))

private theorem tListValid_append_zero {t : List ℕ} (hT : TListValid t) :
    TListValid (t ++ [0]) := by
  refine ⟨fun s hs h1 => ?_, fun s hs h23 => ?_, fun s₁ s₂ h₁ h₂ hlt hne => ?_⟩
  · rw [List.length_append, List.length_singleton] at hs
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | rfl
    · rw [List.getElem_append_left hlt]; exact hT.1 s hlt h1
    · left; simp
  · rw [List.length_append, List.length_singleton] at hs
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | rfl
    · rw [List.getElem_append_left hlt]; exact hT.2.1 s hlt h23
    · left; simp
  · rw [List.length_append, List.length_singleton] at h₂
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h₂) with hlt2 | rfl
    · have hlt1 : s₁ < t.length := lt_trans hlt hlt2
      rw [List.getElem_append_left hlt1, List.getElem_append_left hlt2]
      rw [List.getElem_append_left hlt2] at hne
      exact hT.2.2 s₁ s₂ hlt1 hlt2 hlt hne
    · simp at hne

private theorem noForceF_append_zero {t : List ℕ} {w₀ w₁ : List Bool}
    (hNoF : NoForceF t w₀) (hpre : w₀ <+: w₁) : NoForceF (t ++ [0]) w₁ := by
  intro s hs h0 hpos
  rw [List.length_append, List.length_singleton] at hs
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | rfl
  · rw [List.getElem_append_left hlt] at hpos
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
    rintro ⟨v, hv, hvt, hfv⟩
    exact hNoF s hlt h0 hpos ⟨v, hpre.trans hv, hvt, hfv⟩
  · simp at hpos

private theorem tListValid_append_pos {t : List ℕ} (hT : TListValid t) {val : ℕ}
    (hgt : listMax t < val)
    (h1 : t.length % 4 = 1 → Nat.Prime val ∧ 41 ≤ val)
    (h23 : (t.length % 4 = 2 ∨ t.length % 4 = 3) → ∃ n : ℕ, val = 3 ^ (2 ^ n)) :
    TListValid (t ++ [val]) := by
  refine ⟨fun s hs hm1 => ?_, fun s hs hm23 => ?_, fun s₁ s₂ h₁ h₂ hlt hne => ?_⟩
  · rw [List.length_append, List.length_singleton] at hs
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | rfl
    · rw [List.getElem_append_left hlt]; exact hT.1 s hlt hm1
    · right; simpa using h1 hm1
  · rw [List.length_append, List.length_singleton] at hs
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | rfl
    · rw [List.getElem_append_left hlt]; exact hT.2.1 s hlt hm23
    · right; simpa using h23 hm23
  · rw [List.length_append, List.length_singleton] at h₂
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h₂) with hlt2 | rfl
    · have hlt1 : s₁ < t.length := lt_trans hlt hlt2
      rw [List.getElem_append_left hlt1, List.getElem_append_left hlt2]
      rw [List.getElem_append_left hlt2] at hne
      exact hT.2.2 s₁ s₂ hlt1 hlt2 hlt hne
    · rw [List.getElem_append_left hlt, List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      exact lt_of_le_of_lt (getElem_le_listMax hlt) hgt

private theorem isTValid_append_entry {t : List ℕ} {w : List Bool} (hw : IsTValid t w) (val : ℕ)
    (hV3_new : t.length % 4 = 0 →
      (val > 0 → ∀ x y, (enumOracleCandidate (t.length / 4)).eval (partSet w) x = y →
        val ≤ Ladner.index (codeword (t.length / 4) x y) →
        Ladner.index (codeword (t.length / 4) x y) < w.length →
        codeword (t.length / 4) x y ∈ partSet w) ∧
      (val = 0 → ForceV3b (t.length / 4) w))
    (hV4_new : t.length % 4 = 1 →
      (val > 0 → (∀ z ∈ partSet w, ∀ k ≥ 1, z.length ≠ val ^ k) ∧
        (∀ (s' : ℕ) (hs' : s' < t.length), s' % 4 = 0 → t[s'] = 0 →
          ∀ x y, codeword (s' / 4) x y ∈ partSet w → (codeword (s' / 4) x y).length < val)) ∧
      (val = 0 → ForceV4b (t.length / 4) w))
    (hV5_new : t.length % 4 = 2 →
      (val > 0 → (∀ z ∈ partSet w, z.length ≠ val) ∧
        (∀ (s' : ℕ) (hs' : s' < t.length), s' % 4 = 0 → t[s'] = 0 →
          ∀ x y, codeword (s' / 4) x y ∈ partSet w → (codeword (s' / 4) x y).length < val)) ∧
      (val = 0 → ForceV5b (t.length / 4) w))
    (hV6_new : t.length % 4 = 3 →
      (val > 0 → (∀ z ∈ partSet w, z.length ≠ val) ∧
        (∀ (s' : ℕ) (hs' : s' < t.length), s' % 4 = 0 → t[s'] = 0 →
          ∀ x y, codeword (s' / 4) x y ∈ partSet w → (codeword (s' / 4) x y).length < val)) ∧
      (val = 0 → ForceV6b (t.length / 4) w)) :
    IsTValid (t ++ [val]) w := by
  refine ⟨hw.1, hw.2.1, ?_, ?_, ?_, ?_⟩
  · intro s hs h0
    rw [List.length_append, List.length_singleton] at hs
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | rfl
    · simpa [List.getElem_append_left hlt] using hw.2.2.1 s hlt h0
    · simpa using hV3_new h0
  · intro s hs h1
    rw [List.length_append, List.length_singleton] at hs
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | rfl
    · simp only [List.getElem_append_left hlt]
      refine ⟨fun hpos => ⟨(hw.2.2.2.1 s hlt h1).1 hpos |>.1, fun s' hs' hlt' h0' hz' => ?_⟩,
        (hw.2.2.2.1 s hlt h1).2⟩
      have hs't : s' < t.length := lt_trans hlt' hlt
      simp only [List.getElem_append_left hs't] at hz'
      exact (hw.2.2.2.1 s hlt h1).1 hpos |>.2 s' hs't hlt' h0' hz'
    · simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
      refine ⟨fun hpos => ⟨(hV4_new h1).1 hpos |>.1, fun s' hs' hlt' h0' hz' => ?_⟩,
        (hV4_new h1).2⟩
      simp only [List.getElem_append_left hlt'] at hz'
      exact (hV4_new h1).1 hpos |>.2 s' hlt' h0' hz'
  · intro s hs h2
    rw [List.length_append, List.length_singleton] at hs
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | rfl
    · simp only [List.getElem_append_left hlt]
      refine ⟨fun hpos => ⟨(hw.2.2.2.2.1 s hlt h2).1 hpos |>.1, fun s' hs' hlt' h0' hz' => ?_⟩,
        (hw.2.2.2.2.1 s hlt h2).2⟩
      have hs't : s' < t.length := lt_trans hlt' hlt
      simp only [List.getElem_append_left hs't] at hz'
      exact (hw.2.2.2.2.1 s hlt h2).1 hpos |>.2 s' hs't hlt' h0' hz'
    · simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
      refine ⟨fun hpos => ⟨(hV5_new h2).1 hpos |>.1, fun s' hs' hlt' h0' hz' => ?_⟩,
        (hV5_new h2).2⟩
      simp only [List.getElem_append_left hlt'] at hz'
      exact (hV5_new h2).1 hpos |>.2 s' hlt' h0' hz'
  · intro s hs h3
    rw [List.length_append, List.length_singleton] at hs
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | rfl
    · simp only [List.getElem_append_left hlt]
      refine ⟨fun hpos => ⟨(hw.2.2.2.2.2 s hlt h3).1 hpos |>.1, fun s' hs' hlt' h0' hz' => ?_⟩,
        (hw.2.2.2.2.2 s hlt h3).2⟩
      have hs't : s' < t.length := lt_trans hlt' hlt
      simp only [List.getElem_append_left hs't] at hz'
      exact (hw.2.2.2.2.2 s hlt h3).1 hpos |>.2 s' hs't hlt' h0' hz'
    · simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
      refine ⟨fun hpos => ⟨(hV6_new h3).1 hpos |>.1, fun s' hs' hlt' h0' hz' => ?_⟩,
        (hV6_new h3).2⟩
      simp only [List.getElem_append_left hlt'] at hz'
      exact (hV6_new h3).1 hpos |>.2 s' hlt' h0' hz'

/-- Specification of one stage transition `s ↦ s + 1` in the Theorem 12 construction. -/
structure OptStageTransition (s : ℕ) (st : OptStageState s) where
  /-- New stage parameter appended to `st.t`. -/
  val : ℕ
  /-- Resulting valid state at stage `s + 1`. -/
  next : OptStageState (s + 1)
  htEq : next.t = st.t ++ [val]
  hpreW : st.w <+: next.w
  hspec0 : s % 4 = 0 →
    val = 0 ∨ (st.w.length < val ∧
      ¬∃ v : List Bool, st.w <+: v ∧ IsTValid st.t v ∧ ForceV3b (s / 4) v)
  hspec1 : s % 4 = 1 →
    val = 0 ∨ (Nat.Prime val ∧ 41 ≤ val ∧ st.w.length < val ∧ listMax st.t < val ∧
      (¬∃ v : List Bool, st.w <+: v ∧ IsTValid st.t v ∧ ForceV4b (s / 4) v) ∧
      ((enumNPCandidateLarge (s / 4)).totalDeg ≤ s / 4 →
        (∀ k ≥ 1, 2 * stagePrimeThreshold (s / 4) (val ^ k) < 2 ^ (val ^ k)) ∧
        (∀ k ≥ 1, ∀ j ≥ s / 4,
          stagePrimeThreshold (s / 4) (val ^ k) <
            2 * (max 2 (val ^ k)) ^ (4 * (j + 1) * (eV12 + 1)))))
  hspec2 : s % 4 = 2 →
    val = 0 ∨ ∃ n : ℕ, val = 3 ^ (2 ^ n) ∧ st.w.length < val ∧ listMax st.t < val ∧
      (¬∃ v : List Bool, st.w <+: v ∧ IsTValid st.t v ∧ ForceV5b (s / 4) v) ∧
      ((enumNEECandidate (s / 4)).deg ≤ s / 4 →
        2 * ((enumNEECandidate (s / 4)).clock n + 1) ^ 2 < 2 ^ val ∧
        (∀ j ≥ s / 4, ((enumNEECandidate (s / 4)).clock n + 1) ^ 2 <
          2 * (max 2 val) ^ (4 * (j + 1) * (eV12 + 1))))
  hspec3 : s % 4 = 3 →
    val = 0 ∨ ∃ n : ℕ, val = 3 ^ (2 ^ n) ∧ st.w.length < val ∧ listMax st.t < val ∧
      (¬∃ v : List Bool, st.w <+: v ∧ IsTValid st.t v ∧ ForceV6b (s / 4) v) ∧
      ((enumEECandidate (s / 4)).deg ≤ s / 4 →
        2 * ((enumEECandidate (s / 4)).clock n + 1) ^ 2 < 2 ^ val ∧
        (∀ j ≥ s / 4, ((enumEECandidate (s / 4)).clock n + 1) ^ 2 <
          2 * (max 2 val) ^ (4 * (j + 1) * (eV12 + 1))))

/-- Existence of a valid transition from any state `st : OptStageState s`. -/
noncomputable def optStageStep (s : ℕ) (st : OptStageState s) : OptStageTransition s st := by
  classical
  have htlen : st.t.length = s := st.htLen
  by_cases hm0 : s % 4 = 0
  · by_cases hex : ∃ v : List Bool, st.w <+: v ∧ IsTValid st.t v ∧ ForceV3b (s / 4) v
    · let v := Classical.choose hex
      have hv := Classical.choose_spec hex
      have hvw : st.w.length ≤ v.length := hv.1.length_le
      have hb_ex := exists_one_bit_ext st.hT st.hNoF hv.1 hv.2.1
      let b := Classical.choose hb_ex
      have hb : IsTValid st.t (v ++ [b]) := Classical.choose_spec hb_ex
      have hpre_v : v <+: v ++ [b] := List.prefix_append v [b]
      have hpre : st.w <+: v ++ [b] := hv.1.trans hpre_v
      have hfv : ForceV3b (s / 4) (v ++ [b]) := hv.2.2.mono hpre_v
      have hnext_w : IsTValid (st.t ++ [0]) (v ++ [b]) :=
        isTValid_append_entry hb 0
          (fun _ => ⟨fun h => by omega, fun _ => by simpa [htlen] using hfv⟩)
          (fun h => by omega) (fun h => by omega) (fun h => by omega)
      exact {
        val := 0
        next := {
          t := st.t ++ [0]
          w := v ++ [b]
          htLen := by simp [htlen]
          hT := tListValid_append_zero st.hT
          hw := hnext_w
          hNoF := noForceF_append_zero st.hNoF hpre
          hwLen := by have := st.hwLen; simp only [List.length_append, List.length_singleton]; omega
        }
        htEq := rfl
        hpreW := hpre
        hspec0 := fun _ => Or.inl rfl
        hspec1 := fun h => by omega
        hspec2 := fun h => by omega
        hspec3 := fun h => by omega
      }
    · have hb_ex := exists_one_bit_ext st.hT st.hNoF (List.prefix_refl st.w) st.hw
      let b := Classical.choose hb_ex
      have hb : IsTValid st.t (st.w ++ [b]) := Classical.choose_spec hb_ex
      let w₁ := st.w ++ [b]
      have hpre : st.w <+: w₁ := List.prefix_append st.w [b]
      let m := max (w₁.length + 1) (listMax st.t + 1)
      have hm_gt_w : w₁.length < m := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
      have hm_gt_t : listMax st.t < m := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
      have hnext_w : IsTValid (st.t ++ [m]) w₁ :=
        isTValid_append_entry hb m
          (fun _ => ⟨fun _ _ _ _ hge hlt => by dsimp only [w₁] at hm_gt_w; omega,
            fun h => by omega⟩)
          (fun h => by omega) (fun h => by omega) (fun h => by omega)
      have hnext_noF : NoForceF (st.t ++ [m]) w₁ := by
        intro s' hs' h0' hpos'
        rw [List.length_append, List.length_singleton] at hs'
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs') with hlt | rfl
        · rw [List.getElem_append_left hlt] at hpos'
          rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
          rintro ⟨v, hv, hvt, hfv⟩
          exact st.hNoF s' hlt h0' hpos' ⟨v, hpre.trans hv, hvt, hfv⟩
        · rw [List.take_append_of_le_length (le_refl _), List.take_length]
          rintro ⟨v, hv, hvt, hfv⟩
          exact hex ⟨v, hpre.trans hv, hvt, by simpa [htlen] using hfv⟩
      exact {
        val := m
        next := {
          t := st.t ++ [m]
          w := w₁
          htLen := by simp [htlen]
          hT := tListValid_append_pos st.hT hm_gt_t (fun h => by omega) (fun h => by omega)
          hw := hnext_w
          hNoF := hnext_noF
          hwLen := by have := st.hwLen; simp [w₁]; omega
        }
        htEq := rfl
        hpreW := hpre
        hspec0 := fun _ => Or.inr
          ⟨by simp only [w₁, List.length_append, List.length_singleton] at hm_gt_w; omega, hex⟩
        hspec1 := fun h => by omega
        hspec2 := fun h => by omega
        hspec3 := fun h => by omega
      }
  · by_cases hm1 : s % 4 = 1
    · by_cases hex : ∃ v : List Bool, st.w <+: v ∧ IsTValid st.t v ∧ ForceV4b (s / 4) v
      · let v := Classical.choose hex
        have hv := Classical.choose_spec hex
        have hvw : st.w.length ≤ v.length := hv.1.length_le
        have hb_ex := exists_one_bit_ext st.hT st.hNoF hv.1 hv.2.1
        let b := Classical.choose hb_ex
        have hb : IsTValid st.t (v ++ [b]) := Classical.choose_spec hb_ex
        have hpre_v : v <+: v ++ [b] := List.prefix_append v [b]
        have hpre : st.w <+: v ++ [b] := hv.1.trans hpre_v
        have hfv : ForceV4b (s / 4) (v ++ [b]) := hv.2.2.mono hpre_v
        have hnext_w : IsTValid (st.t ++ [0]) (v ++ [b]) :=
          isTValid_append_entry hb 0
            (fun h => by omega)
            (fun _ => ⟨fun h => by omega, fun _ => by simpa [htlen] using hfv⟩)
            (fun h => by omega) (fun h => by omega)
        exact {
          val := 0
          next := {
            t := st.t ++ [0]
            w := v ++ [b]
            htLen := by simp [htlen]
            hT := tListValid_append_zero st.hT
            hw := hnext_w
            hNoF := noForceF_append_zero st.hNoF hpre
            hwLen := by
              have := st.hwLen; simp only [List.length_append, List.length_singleton]; omega
          }
          htEq := rfl
          hpreW := hpre
          hspec0 := fun h => by omega
          hspec1 := fun _ => Or.inl rfl
          hspec2 := fun h => by omega
          hspec3 := fun h => by omega
        }
      · have hb_ex := exists_one_bit_ext st.hT st.hNoF (List.prefix_refl st.w) st.hw
        let b := Classical.choose hb_ex
        have hb : IsTValid st.t (st.w ++ [b]) := Classical.choose_spec hb_ex
        let w₁ := st.w ++ [b]
        have hpre : st.w <+: w₁ := List.prefix_append st.w [b]
        let B := max w₁.length (listMax st.t)
        have hp_ex : ∃ p : ℕ, Nat.Prime p ∧ 41 ≤ p ∧ B < p ∧
            ((enumNPCandidateLarge (s / 4)).totalDeg ≤ s / 4 →
              (∀ k ≥ 1, 2 * stagePrimeThreshold (s / 4) (p ^ k) < 2 ^ (p ^ k)) ∧
              (∀ k ≥ 1, ∀ j ≥ s / 4,
                stagePrimeThreshold (s / 4) (p ^ k) <
                  2 * (max 2 (p ^ k)) ^ (4 * (j + 1) * (eV12 + 1)))) := by
          by_cases hdeg : (enumNPCandidateLarge (s / 4)).totalDeg ≤ s / 4
          · obtain ⟨p, hp, hp41, hpB, h1, h2⟩ := exists_large_prime_for_stage (s / 4) B hdeg
            exact ⟨p, hp, hp41, hpB, fun _ => ⟨h1, h2⟩⟩
          · obtain ⟨p, hpGe, hp⟩ := Nat.exists_infinite_primes (max 41 (B + 1))
            exact ⟨p, hp, le_trans (le_max_left _ _) hpGe,
              lt_of_lt_of_le (Nat.lt_succ_self B) (le_trans (le_max_right _ _) hpGe),
              fun h => absurd h hdeg⟩
        let p := Classical.choose hp_ex
        have hp_spec := Classical.choose_spec hp_ex
        have hp_gt_w₁ : w₁.length < p := lt_of_le_of_lt (le_max_left _ _) hp_spec.2.2.1
        have hp_gt_t : listMax st.t < p := lt_of_le_of_lt (le_max_right _ _) hp_spec.2.2.1
        have hnext_w : IsTValid (st.t ++ [p]) w₁ :=
          isTValid_append_entry hb p
            (fun h => by omega)
            (fun _ => ⟨fun _ => ⟨fun z hz k hk => by
                have hzl : z.length < w₁.length := lt_of_le_of_lt (length_le_index z) hz.1
                have hpk : p ≤ p ^ k := le_self_pow₀ (by omega) (by omega)
                omega,
              fun s' _ _ _ x y hz => by
                have hzl : (codeword (s' / 4) x y).length < w₁.length :=
                  lt_of_le_of_lt (length_le_index _) hz.1
                omega⟩,
              fun h => by omega⟩)
            (fun h => by omega) (fun h => by omega)
        have hnext_noF : NoForceF (st.t ++ [p]) w₁ := by
          intro s' hs' h0' hpos'
          rw [List.length_append, List.length_singleton] at hs'
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs') with hlt | rfl
          · rw [List.getElem_append_left hlt] at hpos'
            rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
            rintro ⟨v, hv, hvt, hfv⟩
            exact st.hNoF s' hlt h0' hpos' ⟨v, hpre.trans hv, hvt, hfv⟩
          · omega
        exact {
          val := p
          next := {
            t := st.t ++ [p]
            w := w₁
            htLen := by simp [htlen]
            hT := tListValid_append_pos st.hT hp_gt_t
              (fun _ => ⟨hp_spec.1, hp_spec.2.1⟩) (fun h => by omega)
            hw := hnext_w
            hNoF := hnext_noF
            hwLen := by have := st.hwLen; simp [w₁]; omega
          }
          htEq := rfl
          hpreW := hpre
          hspec0 := fun h => by omega
          hspec1 := fun _ => Or.inr ⟨hp_spec.1, hp_spec.2.1,
            by simp only [w₁, List.length_append, List.length_singleton] at hp_gt_w₁; omega,
            hp_gt_t, hex, hp_spec.2.2.2⟩
          hspec2 := fun h => by omega
          hspec3 := fun h => by omega
        }
    · by_cases hm2 : s % 4 = 2
      · by_cases hex : ∃ v : List Bool, st.w <+: v ∧ IsTValid st.t v ∧ ForceV5b (s / 4) v
        · let v := Classical.choose hex
          have hv := Classical.choose_spec hex
          have hvw : st.w.length ≤ v.length := hv.1.length_le
          have hb_ex := exists_one_bit_ext st.hT st.hNoF hv.1 hv.2.1
          let b := Classical.choose hb_ex
          have hb : IsTValid st.t (v ++ [b]) := Classical.choose_spec hb_ex
          have hpre_v : v <+: v ++ [b] := List.prefix_append v [b]
          have hpre : st.w <+: v ++ [b] := hv.1.trans hpre_v
          have hfv : ForceV5b (s / 4) (v ++ [b]) := hv.2.2.mono hpre_v
          have hnext_w : IsTValid (st.t ++ [0]) (v ++ [b]) :=
            isTValid_append_entry hb 0
              (fun h => by omega) (fun h => by omega)
              (fun _ => ⟨fun h => by omega, fun _ => by simpa [htlen] using hfv⟩)
              (fun h => by omega)
          exact {
            val := 0
            next := {
              t := st.t ++ [0]
              w := v ++ [b]
              htLen := by simp [htlen]
              hT := tListValid_append_zero st.hT
              hw := hnext_w
              hNoF := noForceF_append_zero st.hNoF hpre
              hwLen := by
                have := st.hwLen; simp only [List.length_append, List.length_singleton]; omega
            }
            htEq := rfl
            hpreW := hpre
            hspec0 := fun h => by omega
            hspec1 := fun h => by omega
            hspec2 := fun _ => Or.inl rfl
            hspec3 := fun h => by omega
          }
        · have hb_ex := exists_one_bit_ext st.hT st.hNoF (List.prefix_refl st.w) st.hw
          let b := Classical.choose hb_ex
          have hb : IsTValid st.t (st.w ++ [b]) := Classical.choose_spec hb_ex
          let w₁ := st.w ++ [b]
          have hpre : st.w <+: w₁ := List.prefix_append st.w [b]
          let B := max w₁.length (listMax st.t)
          have hn_ex : ∃ n : ℕ, B < 3 ^ (2 ^ n) ∧
              ((enumNEECandidate (s / 4)).deg ≤ s / 4 →
                2 * ((enumNEECandidate (s / 4)).clock n + 1) ^ 2 < 2 ^ (3 ^ (2 ^ n)) ∧
                (∀ j ≥ s / 4, ((enumNEECandidate (s / 4)).clock n + 1) ^ 2 <
                  2 * (max 2 (3 ^ (2 ^ n))) ^ (4 * (j + 1) * (eV12 + 1)))) := by
            by_cases hdeg : (enumNEECandidate (s / 4)).deg ≤ s / 4
            · obtain ⟨n, hB, h1, h2⟩ := exists_large_three_pow_for_stage (s / 4) B
                (enumNEECandidate (s / 4)).2.2.2.2.1 (enumNEECandidate (s / 4)).2.2.2.2.2 hdeg
              exact ⟨n, hB, fun _ => ⟨h1, h2⟩⟩
            · refine ⟨B + 1, ?_, fun h => absurd h hdeg⟩
              have h1 : B + 1 < 2 ^ (B + 1) := Nat.lt_two_pow_self
              have h2 : 2 ^ (B + 1) < 3 ^ (2 ^ (B + 1)) :=
                lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by norm_num) _)
              omega
          let n := Classical.choose hn_ex
          have hn_spec := Classical.choose_spec hn_ex
          let L := 3 ^ (2 ^ n)
          have hL_gt_w₁ : w₁.length < L := lt_of_le_of_lt (le_max_left _ _) hn_spec.1
          have hL_gt_t : listMax st.t < L := lt_of_le_of_lt (le_max_right _ _) hn_spec.1
          have hnext_w : IsTValid (st.t ++ [L]) w₁ :=
            isTValid_append_entry hb L
              (fun h => by omega) (fun h => by omega)
              (fun _ => ⟨fun _ => ⟨fun z hz => by
                  have hzl : z.length < w₁.length := lt_of_le_of_lt (length_le_index z) hz.1
                  omega,
                fun s' _ _ _ x y hz => by
                  have hzl : (codeword (s' / 4) x y).length < w₁.length :=
                    lt_of_le_of_lt (length_le_index _) hz.1
                  omega⟩,
                fun h => by omega⟩)
              (fun h => by omega)
          have hnext_noF : NoForceF (st.t ++ [L]) w₁ := by
            intro s' hs' h0' hpos'
            rw [List.length_append, List.length_singleton] at hs'
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs') with hlt | rfl
            · rw [List.getElem_append_left hlt] at hpos'
              rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
              rintro ⟨v, hv, hvt, hfv⟩
              exact st.hNoF s' hlt h0' hpos' ⟨v, hpre.trans hv, hvt, hfv⟩
            · omega
          exact {
            val := L
            next := {
              t := st.t ++ [L]
              w := w₁
              htLen := by simp [htlen]
              hT := tListValid_append_pos st.hT hL_gt_t (fun h => by omega) (fun _ => ⟨n, rfl⟩)
              hw := hnext_w
              hNoF := hnext_noF
              hwLen := by have := st.hwLen; simp [w₁]; omega
            }
            htEq := rfl
            hpreW := hpre
            hspec0 := fun h => by omega
            hspec1 := fun h => by omega
            hspec2 := fun _ => Or.inr ⟨n, rfl,
              by simp only [w₁, List.length_append, List.length_singleton] at hL_gt_w₁; omega,
              hL_gt_t, hex, hn_spec.2⟩
            hspec3 := fun h => by omega
          }
      · have hm3 : s % 4 = 3 := by omega
        by_cases hex : ∃ v : List Bool, st.w <+: v ∧ IsTValid st.t v ∧ ForceV6b (s / 4) v
        · let v := Classical.choose hex
          have hv := Classical.choose_spec hex
          have hvw : st.w.length ≤ v.length := hv.1.length_le
          have hb_ex := exists_one_bit_ext st.hT st.hNoF hv.1 hv.2.1
          let b := Classical.choose hb_ex
          have hb : IsTValid st.t (v ++ [b]) := Classical.choose_spec hb_ex
          have hpre_v : v <+: v ++ [b] := List.prefix_append v [b]
          have hpre : st.w <+: v ++ [b] := hv.1.trans hpre_v
          have hfv : ForceV6b (s / 4) (v ++ [b]) := hv.2.2.mono hpre_v
          have hnext_w : IsTValid (st.t ++ [0]) (v ++ [b]) :=
            isTValid_append_entry hb 0
              (fun h => by omega) (fun h => by omega) (fun h => by omega)
              (fun _ => ⟨fun h => by omega, fun _ => by simpa [htlen] using hfv⟩)
          exact {
            val := 0
            next := {
              t := st.t ++ [0]
              w := v ++ [b]
              htLen := by simp [htlen]
              hT := tListValid_append_zero st.hT
              hw := hnext_w
              hNoF := noForceF_append_zero st.hNoF hpre
              hwLen := by
                have := st.hwLen; simp only [List.length_append, List.length_singleton]; omega
            }
            htEq := rfl
            hpreW := hpre
            hspec0 := fun h => by omega
            hspec1 := fun h => by omega
            hspec2 := fun h => by omega
            hspec3 := fun _ => Or.inl rfl
          }
        · have hb_ex := exists_one_bit_ext st.hT st.hNoF (List.prefix_refl st.w) st.hw
          let b := Classical.choose hb_ex
          have hb : IsTValid st.t (st.w ++ [b]) := Classical.choose_spec hb_ex
          let w₁ := st.w ++ [b]
          have hpre : st.w <+: w₁ := List.prefix_append st.w [b]
          let B := max w₁.length (listMax st.t)
          have hn_ex : ∃ n : ℕ, B < 3 ^ (2 ^ n) ∧
              ((enumEECandidate (s / 4)).deg ≤ s / 4 →
                2 * ((enumEECandidate (s / 4)).clock n + 1) ^ 2 < 2 ^ (3 ^ (2 ^ n)) ∧
                (∀ j ≥ s / 4, ((enumEECandidate (s / 4)).clock n + 1) ^ 2 <
                  2 * (max 2 (3 ^ (2 ^ n))) ^ (4 * (j + 1) * (eV12 + 1)))) := by
            by_cases hdeg : (enumEECandidate (s / 4)).deg ≤ s / 4
            · obtain ⟨n, hB, h1, h2⟩ := exists_large_three_pow_for_stage (s / 4) B
                (enumEECandidate (s / 4)).2.2.2.1 (enumEECandidate (s / 4)).2.2.2.2 hdeg
              exact ⟨n, hB, fun _ => ⟨h1, h2⟩⟩
            · refine ⟨B + 1, ?_, fun h => absurd h hdeg⟩
              have h1 : B + 1 < 2 ^ (B + 1) := Nat.lt_two_pow_self
              have h2 : 2 ^ (B + 1) < 3 ^ (2 ^ (B + 1)) :=
                lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by norm_num) _)
              omega
          let n := Classical.choose hn_ex
          have hn_spec := Classical.choose_spec hn_ex
          let L := 3 ^ (2 ^ n)
          have hL_gt_w₁ : w₁.length < L := lt_of_le_of_lt (le_max_left _ _) hn_spec.1
          have hL_gt_t : listMax st.t < L := lt_of_le_of_lt (le_max_right _ _) hn_spec.1
          have hnext_w : IsTValid (st.t ++ [L]) w₁ :=
            isTValid_append_entry hb L
              (fun h => by omega) (fun h => by omega) (fun h => by omega)
              (fun _ => ⟨fun _ => ⟨fun z hz => by
                  have hzl : z.length < w₁.length := lt_of_le_of_lt (length_le_index z) hz.1
                  omega,
                fun s' _ _ _ x y hz => by
                  have hzl : (codeword (s' / 4) x y).length < w₁.length :=
                    lt_of_le_of_lt (length_le_index _) hz.1
                  omega⟩,
                fun h => by omega⟩)
          have hnext_noF : NoForceF (st.t ++ [L]) w₁ := by
            intro s' hs' h0' hpos'
            rw [List.length_append, List.length_singleton] at hs'
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs') with hlt | rfl
            · rw [List.getElem_append_left hlt] at hpos'
              rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
              rintro ⟨v, hv, hvt, hfv⟩
              exact st.hNoF s' hlt h0' hpos' ⟨v, hpre.trans hv, hvt, hfv⟩
            · omega
          exact {
            val := L
            next := {
              t := st.t ++ [L]
              w := w₁
              htLen := by simp [htlen]
              hT := tListValid_append_pos st.hT hL_gt_t (fun h => by omega) (fun _ => ⟨n, rfl⟩)
              hw := hnext_w
              hNoF := hnext_noF
              hwLen := by have := st.hwLen; simp [w₁]; omega
            }
            htEq := rfl
            hpreW := hpre
            hspec0 := fun h => by omega
            hspec1 := fun h => by omega
            hspec2 := fun h => by omega
            hspec3 := fun _ => Or.inr ⟨n, rfl,
              by simp only [w₁, List.length_append, List.length_singleton] at hL_gt_w₁; omega,
              hL_gt_t, hex, hn_spec.2⟩
          }

/-- Initial empty stage state `(t_0 = [], w_0 = [])`. -/
def optStageInit : OptStageState 0 where
  t := []
  w := []
  htLen := rfl
  hT := ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ _ _ h => by simp at h⟩
  hw := ⟨fun _ h => by simp [mem_partSet_iff] at h,
    fun _ _ _ h => by simp [mem_partSet_iff] at h,
    fun _ h => by simp at h, fun _ h => by simp at h,
    fun _ h => by simp at h, fun _ h => by simp at h⟩
  hNoF := fun _ h => by simp at h
  hwLen := le_refl 0

/-- Sequence of valid stage states `optStageSeq s : OptStageState s`. -/
noncomputable def optStageSeq : (s : ℕ) → OptStageState s
  | 0 => optStageInit
  | s + 1 => (optStageStep s (optStageSeq s)).next

/-- The Theorem 12 limit oracle `O = lim_{s → ∞} w_s`. -/
@[expose] noncomputable def oracleOptUnion : Set (List Bool) :=
  limitOracle (fun s => (optStageSeq s).w)

theorem optStageSeq_w_prefix_succ (s : ℕ) : (optStageSeq s).w <+: (optStageSeq (s + 1)).w :=
  (optStageStep s (optStageSeq s)).hpreW

theorem optStageSeq_w_prefix_of_le {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    (optStageSeq s₁).w <+: (optStageSeq s₂).w := prefix_of_le optStageSeq_w_prefix_succ h

theorem optStageSeq_t_prefix_succ (s : ℕ) : (optStageSeq s).t <+: (optStageSeq (s + 1)).t := by
  change (optStageSeq s).t <+: (optStageStep s (optStageSeq s)).next.t
  rw [(optStageStep s (optStageSeq s)).htEq]; exact List.prefix_append _ _

theorem optStageSeq_t_prefix_of_le {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    (optStageSeq s₁).t <+: (optStageSeq s₂).t := by
  induction h with
  | refl => exact List.prefix_refl _
  | @step m _ ih => exact ih.trans (optStageSeq_t_prefix_succ m)

theorem optStageSeq_t_take {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    (optStageSeq s₂).t.take s₁ = (optStageSeq s₁).t := by
  obtain ⟨r, hr⟩ := optStageSeq_t_prefix_of_le h
  have hlen := (optStageSeq s₁).htLen
  rw [← hr, List.take_append_of_le_length (by omega)]; exact List.take_of_length_le (by omega)

theorem optStageSeq_isTValid_of_le {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    IsTValid (optStageSeq s₁).t (optStageSeq s₂).w := by
  rw [← optStageSeq_t_take h]; exact (optStageSeq s₂).hw.take s₁

theorem optStageSeq_t_getElem_of_le {s s₁ s₂ : ℕ} (hs : s < s₁) (h : s₁ ≤ s₂) :
    (optStageSeq s₂).t[s]'(by rw [(optStageSeq s₂).htLen]; omega) =
    (optStageSeq s₁).t[s]'(by rw [(optStageSeq s₁).htLen]; omega) := by
  have htake := optStageSeq_t_take h
  have hs1 : s < (optStageSeq s₁).t.length := by rw [(optStageSeq s₁).htLen]; omega
  calc (optStageSeq s₂).t[s]'(by rw [(optStageSeq s₂).htLen]; omega)
      = ((optStageSeq s₂).t.take s₁)[s]'(by rw [htake]; exact hs1) := by rw [List.getElem_take]
    _ = (optStageSeq s₁).t[s]'hs1 := by simp [htake]

theorem optStageSeq_t_at_step (s : ℕ) :
    (optStageSeq (s + 1)).t[s]'(by rw [(optStageSeq (s + 1)).htLen]; omega) =
      (optStageStep s (optStageSeq s)).val := by
  have hEq := (optStageStep s (optStageSeq s)).htEq
  have hlen := (optStageSeq s).htLen
  change (optStageStep s (optStageSeq s)).next.t[s]'_ = _
  simp [hEq, hlen]

theorem mem_oracleOptUnion_iff {s : ℕ} {z : List Bool}
    (hz : Ladner.index z < (optStageSeq s).w.length) :
    z ∈ oracleOptUnion ↔ z ∈ partSet (optStageSeq s).w :=
  mem_limitOracle_iff_of_prefix_mono optStageSeq_w_prefix_succ hz

theorem exists_stage_gt (n : ℕ) : ∃ s, n < (optStageSeq s).w.length :=
  ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (optStageSeq (n + 1)).hwLen⟩

end Papers.lipics_stacs_2020_9
