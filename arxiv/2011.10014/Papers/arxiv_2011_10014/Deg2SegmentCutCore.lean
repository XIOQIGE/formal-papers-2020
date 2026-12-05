module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salwa Faour, Fabian Kuhn, "Approximate
   Bipartite Vertex Cover in the CONGEST Model", arXiv:2011.10014,
   https://arxiv.org/abs/2011.10014. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10014.Deg2Ruling

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge Keys, 5-Word Codec, Straight-Through Segment Geometry, and `segCutProtocol`

Core definitions, message encoding, and degree-`≤ 2` straight-through walk uniqueness lemmas
supporting `Papers.arxiv_2011_10014.Deg2SegmentCut`.

## Main definitions

* `Papers.arxiv_2011_10014.EdgeKey`, `edgeKeyLe`, `minEdgeKey`, `edgeKeyOf`, `SymmPortWeight`
* `Papers.arxiv_2011_10014.SegMsg`, `encodeSegMsg`, `decodeSegMsg`
* `Papers.arxiv_2011_10014.SegCutInput`, `SegCutState`, `segCutRawProto`, `segCutRounds`,
  `segCutProtocol`, `maskGraph`
* `Papers.arxiv_2011_10014.walkMinKey`, `pass1Walk`

## Main results

* `Papers.arxiv_2011_10014.walk_seg_unique_of_edge`, `walk_no_opp_edge`,
  `walk_dir_distinct`, `segment_length_lt`, `pass1Walk_spec`.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib.Distributed.LocalGraph

/-! ### Canonical Edge Keys and Linear Order -/

/-- Canonical edge key `(wt, min uid_u uid_v, max uid_u uid_v)` breaking weight ties uniquely. -/
structure EdgeKey where
  /-- Edge weight. -/
  wt : ℕ
  /-- Smaller endpoint identifier. -/
  lo : ℕ
  /-- Larger endpoint identifier. -/
  hi : ℕ
  deriving @[expose] DecidableEq

/-- Lexicographic `≤` comparator on `EdgeKey`. -/
@[expose] def edgeKeyLe (a b : EdgeKey) : Bool :=
  a.wt < b.wt || (a.wt == b.wt && (a.lo < b.lo || (a.lo == b.lo && a.hi ≤ b.hi)))

/-- Lexicographic minimum of two `EdgeKey`s. -/
@[expose] def minEdgeKey (a b : EdgeKey) : EdgeKey :=
  if edgeKeyLe a b then a else b

theorem edgeKeyLe_iff (a b : EdgeKey) :
    edgeKeyLe a b = true ↔
      a.wt < b.wt ∨ (a.wt = b.wt ∧ (a.lo < b.lo ∨ (a.lo = b.lo ∧ a.hi ≤ b.hi))) := by
  simp [edgeKeyLe]

theorem edgeKeyLe_refl (a : EdgeKey) : edgeKeyLe a a = true := by
  rw [edgeKeyLe_iff]; right; exact ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩

theorem edgeKeyLe_trans {a b c : EdgeKey}
    (h1 : edgeKeyLe a b = true) (h2 : edgeKeyLe b c = true) : edgeKeyLe a c = true := by
  rw [edgeKeyLe_iff] at h1 h2 ⊢; omega

theorem edgeKeyLe_antisymm {a b : EdgeKey}
    (h1 : edgeKeyLe a b = true) (h2 : edgeKeyLe b a = true) : a = b := by
  rw [edgeKeyLe_iff] at h1 h2
  cases a; cases b; simp only [EdgeKey.mk.injEq]; dsimp only at h1 h2; omega

theorem edgeKeyLe_total (a b : EdgeKey) :
    edgeKeyLe a b = true ∨ edgeKeyLe b a = true := by
  rw [edgeKeyLe_iff, edgeKeyLe_iff]; omega

theorem edgeKeyLe_wt {a b : EdgeKey} (h : edgeKeyLe a b = true) : a.wt ≤ b.wt := by
  rw [edgeKeyLe_iff] at h; omega

theorem minEdgeKey_le_left (a b : EdgeKey) : edgeKeyLe (minEdgeKey a b) a = true := by
  unfold minEdgeKey
  cases h : edgeKeyLe a b
  · rcases edgeKeyLe_total a b with h1 | h2
    · rw [h] at h1; cases h1
    · exact h2
  · exact edgeKeyLe_refl a

theorem minEdgeKey_le_right (a b : EdgeKey) : edgeKeyLe (minEdgeKey a b) b = true := by
  unfold minEdgeKey
  cases h : edgeKeyLe a b
  · exact edgeKeyLe_refl b
  · exact h

theorem minEdgeKey_eq_left_or_right (a b : EdgeKey) :
    minEdgeKey a b = a ∨ minEdgeKey a b = b := by
  unfold minEdgeKey; split_ifs <;> simp

theorem minEdgeKey_comm (a b : EdgeKey) : minEdgeKey a b = minEdgeKey b a := by
  apply edgeKeyLe_antisymm
  · rcases minEdgeKey_eq_left_or_right b a with h | h <;> rw [h]
    · exact minEdgeKey_le_right a b
    · exact minEdgeKey_le_left a b
  · rcases minEdgeKey_eq_left_or_right a b with h | h <;> rw [h]
    · exact minEdgeKey_le_right b a
    · exact minEdgeKey_le_left b a

theorem minEdgeKey_assoc (a b c : EdgeKey) :
    minEdgeKey (minEdgeKey a b) c = minEdgeKey a (minEdgeKey b c) := by
  apply edgeKeyLe_antisymm
  · rcases minEdgeKey_eq_left_or_right a (minEdgeKey b c) with h | h <;> rw [h]
    · exact edgeKeyLe_trans (minEdgeKey_le_left _ _) (minEdgeKey_le_left a b)
    · rcases minEdgeKey_eq_left_or_right b c with h2 | h2 <;> rw [h2]
      · exact edgeKeyLe_trans (minEdgeKey_le_left _ _) (minEdgeKey_le_right a b)
      · exact minEdgeKey_le_right _ _
  · rcases minEdgeKey_eq_left_or_right (minEdgeKey a b) c with h | h <;> rw [h]
    · rcases minEdgeKey_eq_left_or_right a b with h2 | h2 <;> rw [h2]
      · exact minEdgeKey_le_left _ _
      · exact edgeKeyLe_trans (minEdgeKey_le_right _ _) (minEdgeKey_le_left b c)
    · exact edgeKeyLe_trans (minEdgeKey_le_right _ _) (minEdgeKey_le_right b c)

/-- Canonical `EdgeKey` of directed edge `(u, p)` in `(S, N)`. -/
@[expose] noncomputable def edgeKeyOf {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (uid : W → ℕ) (wt : W → ℕ → ℕ) (u : W) (p : Fin (S.degree u)) :
    EdgeKey :=
  let v := ((N.port u).symm p).1
  ⟨wt u p.val, min (uid u) (uid v), max (uid u) (uid v)⟩

/-- Explicit field characterization of `edgeKeyOf`. -/
theorem edgeKeyOf_eq {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (uid : W → ℕ) (wt : W → ℕ → ℕ) (u : W) (p : Fin (S.degree u)) :
    edgeKeyOf N uid wt u p =
      ⟨wt u p.val, min (uid u) (uid ((N.port u).symm p).1),
        max (uid u) (uid ((N.port u).symm p).1)⟩ :=
  rfl

/-- Symmetric weight condition on port weights `wt`. -/
@[expose] def SymmPortWeight {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (wt : W → ℕ → ℕ) : Prop :=
  ∀ (u : W) (p : Fin (S.degree u)),
    let nb := (N.port u).symm p
    wt u p.val = wt nb.1 (N.port nb.1 ⟨u, nb.2.symm⟩).val

theorem edgeKeyOf_symm {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) {uid : W → ℕ} {wt : W → ℕ → ℕ} (hwt : SymmPortWeight N wt)
    (u : W) (p : Fin (S.degree u)) :
    let nb := (N.port u).symm p
    edgeKeyOf N uid wt u p = edgeKeyOf N uid wt nb.1 (N.port nb.1 ⟨u, nb.2.symm⟩) := by
  intro nb
  have hback : ((N.port nb.1).symm (N.port nb.1 ⟨u, nb.2.symm⟩)).1 = u := by
    rw [Equiv.symm_apply_apply]
  unfold edgeKeyOf
  dsimp only
  rw [hback, ← hwt u p, min_comm, max_comm]

theorem edgeKeyOf_eq_iff_endpoints {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) {uid : W → ℕ} (huid : Function.Injective uid) (wt : W → ℕ → ℕ)
    {u₁ u₂ : W} {p₁ : Fin (S.degree u₁)} {p₂ : Fin (S.degree u₂)}
    (heq : edgeKeyOf N uid wt u₁ p₁ = edgeKeyOf N uid wt u₂ p₂) :
    let v₁ := ((N.port u₁).symm p₁).1
    let v₂ := ((N.port u₂).symm p₂).1
    (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  intro v₁ v₂
  have hlo : min (uid u₁) (uid v₁) = min (uid u₂) (uid v₂) := congrArg EdgeKey.lo heq
  have hhi : max (uid u₁) (uid v₁) = max (uid u₂) (uid v₂) := congrArg EdgeKey.hi heq
  rcases le_total (uid u₁) (uid v₁) with h1 | h1 <;>
  rcases le_total (uid u₂) (uid v₂) with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2] at hlo
    rw [max_eq_right h1, max_eq_right h2] at hhi
    exact Or.inl ⟨huid hlo, huid hhi⟩
  · rw [min_eq_left h1, min_eq_right h2] at hlo
    rw [max_eq_right h1, max_eq_left h2] at hhi
    exact Or.inr ⟨huid hlo, huid hhi⟩
  · rw [min_eq_right h1, min_eq_left h2] at hlo
    rw [max_eq_left h1, max_eq_right h2] at hhi
    exact Or.inr ⟨huid hhi, huid hlo⟩
  · rw [min_eq_right h1, min_eq_right h2] at hlo
    rw [max_eq_left h1, max_eq_left h2] at hhi
    exact Or.inl ⟨huid hhi, huid hlo⟩

/-! ### 5-Word Message Codec (`Fin (2 ^ (5 * B))`) -/

/-- Structured message exchanged by `segCutRawProto`. -/
inductive SegMsg where
  /-- Empty / no message. -/
  | empty
  /-- Round-`0` identifier exchange. -/
  | uidMsg (u : ℕ)
  /-- Pass-`1` minimum-edge-key and hop-count token. -/
  | pass1Msg (k : EdgeKey) (len : ℕ)
  /-- Pass-`2` delete-edge-key broadcast. -/
  | pass2Msg (k : EdgeKey)
  deriving @[expose] DecidableEq

/-- Encode `SegMsg` into five base-`2 ^ B` digits (`Fin (2 ^ (5 * B))`). -/
@[expose] def encodeSegMsg (B : ℕ) (m : SegMsg) : Fin (2 ^ (5 * B)) :=
  let D := 2 ^ B
  let pack (t d1 d2 d3 d4 : ℕ) : Fin (2 ^ (5 * B)) :=
    let v := (t % D) + (d1 % D) * D + (d2 % D) * D ^ 2 + (d3 % D) * D ^ 3 + (d4 % D) * D ^ 4
    if hv : v < 2 ^ (5 * B) then ⟨v, hv⟩ else ⟨0, Nat.two_pow_pos _⟩
  match m with
  | .empty => ⟨0, Nat.two_pow_pos _⟩
  | .uidMsg u => pack 1 u 0 0 0
  | .pass1Msg k len => pack 2 k.wt k.lo k.hi len
  | .pass2Msg k => pack 3 k.wt k.lo k.hi 0

/-- Decode a 5-word message back to `SegMsg`. -/
@[expose] def decodeSegMsg (B : ℕ) (m : Fin (2 ^ (5 * B))) : SegMsg :=
  let D := 2 ^ B
  let t := m.val % D
  let d1 := (m.val / D) % D
  let d2 := (m.val / D ^ 2) % D
  let d3 := (m.val / D ^ 3) % D
  let d4 := (m.val / D ^ 4) % D
  if t = 1 then .uidMsg d1
  else if t = 2 then .pass1Msg ⟨d1, d2, d3⟩ d4
  else if t = 3 then .pass2Msg ⟨d1, d2, d3⟩
  else .empty

theorem five_digit_decode (D d0 d1 d2 d3 d4 : ℕ)
    (h0 : d0 < D) (h1 : d1 < D) (h2 : d2 < D) (h3 : d3 < D) (h4 : d4 < D) :
    let v := d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4
    v < D ^ 5 ∧ v % D = d0 ∧ (v / D) % D = d1 ∧ (v / D ^ 2) % D = d2 ∧
      (v / D ^ 3) % D = d3 ∧ (v / D ^ 4) % D = d4 := by
  have hD : 0 < D := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have step : ∀ {k a b : ℕ}, a < D ^ k → b < D → a + b * D ^ k < D ^ (k + 1) := by
    intro k a b ha hb
    have hb1 : b + 1 ≤ D := hb
    calc a + b * D ^ k < D ^ k + b * D ^ k := Nat.add_lt_add_right ha _
      _ = (b + 1) * D ^ k := by ring
      _ ≤ D * D ^ k := Nat.mul_le_mul_right _ hb1
      _ = D ^ (k + 1) := by rw [pow_succ']
  have extr : ∀ {k a b c : ℕ}, a < D ^ k → b < D →
      ((a + b * D ^ k + c * D ^ (k + 1)) / D ^ k) % D = b := by
    intro k a b c ha hb
    have hDk : 0 < D ^ k := pow_pos hD k
    have hsp : a + b * D ^ k + c * D ^ (k + 1) = a + (b + c * D) * D ^ k := by
      rw [pow_succ]; ring
    rw [hsp, Nat.add_mul_div_right _ _ hDk, Nat.div_eq_of_lt ha, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  have p1 : d0 < D ^ 1 := by simpa using h0
  have p2 : d0 + d1 * D < D ^ 2 := by simpa using step p1 h1
  have p3 : d0 + d1 * D + d2 * D ^ 2 < D ^ 3 := step p2 h2
  have p4 : d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 < D ^ 4 := step p3 h3
  have p5 : d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4 < D ^ 5 := step p4 h4
  refine ⟨p5, ?_, ?_, ?_, ?_, ?_⟩
  · have h := extr (k := 0) (a := 0) (b := d0) (c := d1 + d2 * D + d3 * D ^ 2 + d4 * D ^ 3)
      (by simp) h0
    have heq : 0 + d0 * D ^ 0 + (d1 + d2 * D + d3 * D ^ 2 + d4 * D ^ 3) * D ^ 1 =
        d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4 := by ring
    rw [heq] at h; simpa using h
  · have h := extr (k := 1) (a := d0) (b := d1) (c := d2 + d3 * D + d4 * D ^ 2) p1 h1
    have heq : d0 + d1 * D ^ 1 + (d2 + d3 * D + d4 * D ^ 2) * D ^ 2 =
        d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4 := by ring
    rw [heq] at h; simpa using h
  · have h := extr (k := 2) (a := d0 + d1 * D) (b := d2) (c := d3 + d4 * D) p2 h2
    have heq : d0 + d1 * D + d2 * D ^ 2 + (d3 + d4 * D) * D ^ 3 =
        d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4 := by ring
    rw [heq] at h; simpa using h
  · have h := extr (k := 3) (a := d0 + d1 * D + d2 * D ^ 2) (b := d3) (c := d4) p3 h3
    have heq : d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4 =
        d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4 := rfl
    rw [heq] at h; simpa using h
  · have h := extr (k := 4) (a := d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3) (b := d4) (c := 0) p4 h4
    have heq : d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4 + 0 * D ^ 5 =
        d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4 := by ring
    rw [heq] at h; simpa using h

theorem decodeSegMsg_empty (B : ℕ) :
    decodeSegMsg B (encodeSegMsg B .empty) = .empty := by
  simp [encodeSegMsg, decodeSegMsg]

theorem decodeSegMsg_uid {B u : ℕ} (hB : 3 ≤ B) (hu : u < 2 ^ B) :
    decodeSegMsg B (encodeSegMsg B (.uidMsg u)) = .uidMsg u := by
  have h8 : 8 ≤ 2 ^ B := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right two_pos hB)
  obtain ⟨hv, e0, e1, _, _, _⟩ := five_digit_decode (2 ^ B) 1 u 0 0 0
    (by omega) hu (by omega) (by omega) (by omega)
  have hpow : (2 ^ B) ^ 5 = 2 ^ (5 * B) := by rw [← pow_mul, Nat.mul_comm]
  have hv' : 1 + u * 2 ^ B + 0 * (2 ^ B) ^ 2 + 0 * (2 ^ B) ^ 3 + 0 * (2 ^ B) ^ 4 < 2 ^ (5 * B) :=
    hpow ▸ hv
  have henc : encodeSegMsg B (.uidMsg u) =
      ⟨1 + u * 2 ^ B + 0 * (2 ^ B) ^ 2 + 0 * (2 ^ B) ^ 3 + 0 * (2 ^ B) ^ 4, hv'⟩ := by
    dsimp only [encodeSegMsg]
    rw [Nat.mod_eq_of_lt (by omega : 1 < 2 ^ B), Nat.mod_eq_of_lt hu, Nat.zero_mod]
    exact dite_eq_left hv'
  rw [henc]; dsimp only [decodeSegMsg]; rw [e0, e1]; simp

theorem decodeSegMsg_pass1 {B : ℕ} (hB : 3 ≤ B) {k : EdgeKey} {len : ℕ}
    (hwt : k.wt < 2 ^ B) (hlo : k.lo < 2 ^ B) (hhi : k.hi < 2 ^ B) (hlen : len < 2 ^ B) :
    decodeSegMsg B (encodeSegMsg B (.pass1Msg k len)) = .pass1Msg k len := by
  have h8 : 8 ≤ 2 ^ B := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right two_pos hB)
  obtain ⟨hv, e0, e1, e2, e3, e4⟩ := five_digit_decode (2 ^ B) 2 k.wt k.lo k.hi len
    (by omega) hwt hlo hhi hlen
  have hpow : (2 ^ B) ^ 5 = 2 ^ (5 * B) := by rw [← pow_mul, Nat.mul_comm]
  have hv' : 2 + k.wt * 2 ^ B + k.lo * (2 ^ B) ^ 2 + k.hi * (2 ^ B) ^ 3 + len * (2 ^ B) ^ 4 <
      2 ^ (5 * B) := hpow ▸ hv
  have henc : encodeSegMsg B (.pass1Msg k len) =
      ⟨2 + k.wt * 2 ^ B + k.lo * (2 ^ B) ^ 2 + k.hi * (2 ^ B) ^ 3 + len * (2 ^ B) ^ 4, hv'⟩ := by
    dsimp only [encodeSegMsg]
    rw [Nat.mod_eq_of_lt (by omega : 2 < 2 ^ B), Nat.mod_eq_of_lt hwt, Nat.mod_eq_of_lt hlo,
      Nat.mod_eq_of_lt hhi, Nat.mod_eq_of_lt hlen]
    exact dite_eq_left hv'
  rw [henc]; dsimp only [decodeSegMsg]; rw [e0, e1, e2, e3, e4]; simp

theorem decodeSegMsg_pass2 {B : ℕ} (hB : 3 ≤ B) {k : EdgeKey}
    (hwt : k.wt < 2 ^ B) (hlo : k.lo < 2 ^ B) (hhi : k.hi < 2 ^ B) :
    decodeSegMsg B (encodeSegMsg B (.pass2Msg k)) = .pass2Msg k := by
  have h8 : 8 ≤ 2 ^ B := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right two_pos hB)
  obtain ⟨hv, e0, e1, e2, e3, _⟩ := five_digit_decode (2 ^ B) 3 k.wt k.lo k.hi 0
    (by omega) hwt hlo hhi (by omega)
  have hpow : (2 ^ B) ^ 5 = 2 ^ (5 * B) := by rw [← pow_mul, Nat.mul_comm]
  have hv' : 3 + k.wt * 2 ^ B + k.lo * (2 ^ B) ^ 2 + k.hi * (2 ^ B) ^ 3 + 0 * (2 ^ B) ^ 4 <
      2 ^ (5 * B) := hpow ▸ hv
  have henc : encodeSegMsg B (.pass2Msg k) =
      ⟨3 + k.wt * 2 ^ B + k.lo * (2 ^ B) ^ 2 + k.hi * (2 ^ B) ^ 3 + 0 * (2 ^ B) ^ 4, hv'⟩ := by
    dsimp only [encodeSegMsg]
    rw [Nat.mod_eq_of_lt (by omega : 3 < 2 ^ B), Nat.mod_eq_of_lt hwt, Nat.mod_eq_of_lt hlo,
      Nat.mod_eq_of_lt hhi, Nat.zero_mod]
    exact dite_eq_left hv'
  rw [henc]; dsimp only [decodeSegMsg]; rw [e0, e1, e2, e3]; simp

/-! ### Segment-Cutting Protocol (`segCutProtocol`) and `maskGraph` -/

/-- Local input to `segCutProtocol` at each vertex of `S`. -/
structure SegCutInput where
  /-- Unique vertex identifier. -/
  uid : ℕ
  /-- Membership in the ruling set `A`. -/
  inA : Bool
  /-- Symmetric port weights. -/
  wt : ℕ → ℕ

/-- Local state of `segCutRawProto`. -/
structure SegCutState where
  /-- Node's unique identifier. -/
  uid : ℕ
  /-- Membership in the ruling set `A`. -/
  inA : Bool
  /-- Port weights. -/
  wt : ℕ → ℕ
  /-- Neighbor UIDs on ports `0, 1`, learned in Round `0`. -/
  nbrUid : Fin 2 → ℕ
  /-- Pass-`1` token received in the previous round on ports `0, 1`. -/
  prev1 : Fin 2 → Option (EdgeKey × ℕ)
  /-- Delete key recorded at `A`-nodes on ports `0, 1` when segment length `≥ q`. -/
  delKey : Fin 2 → Option EdgeKey
  /-- Pass-`2` delete key received in the previous round on ports `0, 1`. -/
  prev2 : Fin 2 → Option EdgeKey
  /-- Whether port `0, 1` has been deleted. -/
  deleted : Fin 2 → Bool

/-- Local edge key computed from `s.uid`, `s.wt`, and learned `s.nbrUid i`. -/
@[expose] def localEdgeKey (s : SegCutState) (i : Fin 2) : EdgeKey :=
  ⟨s.wt i.val, min s.uid (s.nbrUid i), max s.uid (s.nbrUid i)⟩

/-- Explicit field characterization of `localEdgeKey`. -/
theorem localEdgeKey_eq (s : SegCutState) (i : Fin 2) :
    localEdgeKey s i = ⟨s.wt i.val, min s.uid (s.nbrUid i), max s.uid (s.nbrUid i)⟩ :=
  rfl

/-- Message-sending transition of `segCutRawProto`. -/
@[expose] def segCutRawSend (B L r deg : ℕ) (s : SegCutState) (p : Fin deg) :
    Fin (2 ^ (5 * B)) :=
  if r = 0 then
    encodeSegMsg B (.uidMsg s.uid)
  else if r < 1 + L then
    if r = 1 then
      if hp : s.inA ∧ p.val < 2 then
        encodeSegMsg B (.pass1Msg (localEdgeKey s ⟨p.val, hp.2⟩) 1)
      else encodeSegMsg B .empty
    else
      if h2 : !s.inA ∧ deg = 2 then
        let opp : Fin 2 := ⟨1 - p.val, by have := p.isLt; omega⟩
        let cur : Fin 2 := ⟨p.val, by have := p.isLt; omega⟩
        match s.prev1 opp with
        | none => encodeSegMsg B .empty
        | some (k, len) =>
          encodeSegMsg B (.pass1Msg (minEdgeKey k (localEdgeKey s cur)) (len + 1))
      else encodeSegMsg B .empty
  else if r < 1 + 2 * L then
    if r = 1 + L then
      if hp : s.inA ∧ p.val < 2 then
        match s.delKey ⟨p.val, hp.2⟩ with
        | none => encodeSegMsg B .empty
        | some k => encodeSegMsg B (.pass2Msg k)
      else encodeSegMsg B .empty
    else
      if h2 : !s.inA ∧ deg = 2 then
        let opp : Fin 2 := ⟨1 - p.val, by have := p.isLt; omega⟩
        match s.prev2 opp with
        | none => encodeSegMsg B .empty
        | some k => encodeSegMsg B (.pass2Msg k)
      else encodeSegMsg B .empty
  else encodeSegMsg B .empty

/-- Explicit phase-by-phase send formula for `segCutRawSend`. -/
theorem segCutRawSend_eq (B L r deg : ℕ) (s : SegCutState) (p : Fin deg) :
    segCutRawSend B L r deg s p =
      if r = 0 then
        encodeSegMsg B (.uidMsg s.uid)
      else if r < 1 + L then
        if r = 1 then
          if hp : s.inA ∧ p.val < 2 then
            encodeSegMsg B (.pass1Msg (localEdgeKey s ⟨p.val, hp.2⟩) 1)
          else encodeSegMsg B .empty
        else
          if h2 : !s.inA ∧ deg = 2 then
            let opp : Fin 2 := ⟨1 - p.val, by have := p.isLt; omega⟩
            let cur : Fin 2 := ⟨p.val, by have := p.isLt; omega⟩
            match s.prev1 opp with
            | none => encodeSegMsg B .empty
            | some (k, len) =>
              encodeSegMsg B (.pass1Msg (minEdgeKey k (localEdgeKey s cur)) (len + 1))
          else encodeSegMsg B .empty
      else if r < 1 + 2 * L then
        if r = 1 + L then
          if hp : s.inA ∧ p.val < 2 then
            match s.delKey ⟨p.val, hp.2⟩ with
            | none => encodeSegMsg B .empty
            | some k => encodeSegMsg B (.pass2Msg k)
          else encodeSegMsg B .empty
        else
          if h2 : !s.inA ∧ deg = 2 then
            let opp : Fin 2 := ⟨1 - p.val, by have := p.isLt; omega⟩
            match s.prev2 opp with
            | none => encodeSegMsg B .empty
            | some k => encodeSegMsg B (.pass2Msg k)
          else encodeSegMsg B .empty
      else encodeSegMsg B .empty :=
  rfl

/-- Raw `(5 * B)`-bit segment-cutting `CONGEST` protocol (`1 + 2 * L` rounds). -/
@[expose] def segCutRawProto (B q L : ℕ) :
    CongestProtocol (5 * B) SegCutInput SegCutState (ℕ → Bool) where
  init _ x :=
    { uid := x.uid, inA := x.inA, wt := x.wt
      nbrUid := fun _ ↦ 0, prev1 := fun _ ↦ none, delKey := fun _ ↦ none
      prev2 := fun _ ↦ none, deleted := fun _ ↦ false }
  send := segCutRawSend B L
  recv r deg s incoming :=
    if r = 0 then
      { s with
        nbrUid := fun i ↦
          if h : i.val < deg then
            match decodeSegMsg B (incoming ⟨i.val, h⟩) with | .uidMsg u => u | _ => 0
          else 0 }
    else if r < 1 + L then
      let inc1 (i : Fin 2) : Option (EdgeKey × ℕ) :=
        if h : i.val < deg then
          match decodeSegMsg B (incoming ⟨i.val, h⟩) with
          | .pass1Msg k len => some (k, len) | _ => none
        else none
      { s with
        prev1 := inc1
        delKey := fun i ↦
          if s.inA then
            match inc1 i with
            | some (k, len) => if q ≤ len then some k else s.delKey i
            | none => s.delKey i
          else s.delKey i }
    else if r < 1 + 2 * L then
      let inc2 (i : Fin 2) : Option EdgeKey :=
        if h : i.val < deg then
          match decodeSegMsg B (incoming ⟨i.val, h⟩) with | .pass2Msg k => some k | _ => none
        else none
      let sent2 (i : Fin 2) : Option EdgeKey :=
        if h : i.val < deg then
          match decodeSegMsg B (segCutRawSend B L r deg s ⟨i.val, h⟩) with
          | .pass2Msg k => some k | _ => none
        else none
      { s with
        prev2 := inc2
        deleted := fun i ↦
          s.deleted i || (inc2 i == some (localEdgeKey s i)) ||
            (sent2 i == some (localEdgeKey s i)) }
    else s
  output s p := if hp : p < 2 then !s.deleted ⟨p, hp⟩ else true

/-- Number of `B`-bit `CONGEST` rounds for `segCutProtocol`. -/
@[expose] def segCutRounds (L : ℕ) : ℕ := 5 * (1 + 2 * L)

/-- Explicit arithmetic formula for `segCutRounds`. -/
theorem segCutRounds_eq (L : ℕ) : segCutRounds L = 5 * (1 + 2 * L) :=
  rfl

/-- `B`-bit `CONGEST` protocol deleting the unique minimum-key edge of every `A`-to-`A`
straight-through segment of length `≥ q`. -/
@[expose] def segCutProtocol (B q L : ℕ) :
    CongestProtocol B SegCutInput (ChunkState SegCutState) (ℕ → Bool) :=
  chunkCongest (k := 5) (B := B) (segCutRawProto B q L)

/-- `segCutProtocol` is the 5-chunk serialization of `segCutRawProto`. -/
theorem segCutProtocol_eq (B q L : ℕ) :
    segCutProtocol B q L = chunkCongest (k := 5) (B := B) (segCutRawProto B q L) :=
  rfl

/-- `segCutRawProto.recv` preserves the static input fields `uid`, `inA`, and `wt`. -/
theorem segCutRawProto_recv_static (B q L r deg : ℕ) (s : SegCutState)
    (incoming : Fin deg → Fin (2 ^ (5 * B))) :
    ((segCutRawProto B q L).recv r deg s incoming).uid = s.uid ∧
    ((segCutRawProto B q L).recv r deg s incoming).inA = s.inA ∧
    ((segCutRawProto B q L).recv r deg s incoming).wt = s.wt := by
  dsimp only [segCutRawProto]
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

/-- Round-`0` receive transition of `segCutRawProto` records neighbor UIDs on ports `< deg`. -/
theorem segCutRawProto_recv_zero_nbrUid (B q L deg : ℕ) (s : SegCutState)
    (incoming : Fin deg → Fin (2 ^ (5 * B))) (i : Fin 2) :
    ((segCutRawProto B q L).recv 0 deg s incoming).nbrUid i =
      if h : i.val < deg then
        match decodeSegMsg B (incoming ⟨i.val, h⟩) with | .uidMsg u => u | _ => 0
      else 0 := by
  dsimp only [segCutRawProto]
  rw [ite_eq_left rfl]

/-- Retained subgraph of `S` under a symmetric port mask `keep`. -/
@[expose] def maskGraph {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) {keep : W → ℕ → Bool} (hsymm : SymmEdgeMask N keep) :
    SimpleGraph W where
  Adj u v := ∃ h : S.Adj u v, keep u (N.port u ⟨v, h⟩).val = true
  symm := ⟨by
    rintro u v ⟨h, hk⟩
    refine ⟨h.symm, ?_⟩
    have hnb : (N.port u).symm (N.port u ⟨v, h⟩) = ⟨v, h⟩ := (N.port u).symm_apply_apply _
    have hs := hsymm u (N.port u ⟨v, h⟩) hk
    have hgen : ∀ (z : S.neighborSet u), z = ⟨v, h⟩ →
        keep z.1 (N.port z.1 ⟨u, z.2.symm⟩).val = true →
        keep v (N.port v ⟨u, h.symm⟩).val = true := by rintro _ rfl h'; exact h'
    exact hgen _ hnb hs⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ S.irrefl h⟩

/-! ### Walk Minimum Key and Degree-2 Straight-Through Segment Geometry -/

/-- Minimum `EdgeKey` along a walk `p` (`none` iff `p = .nil`). -/
@[expose] noncomputable def walkMinKey {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (uid : W → ℕ) (wt : W → ℕ → ℕ) :
    ∀ {u v : W}, S.Walk u v → Option EdgeKey
  | _, _, .nil => none
  | u, _, .cons (v := z) h rest =>
    let ek := edgeKeyOf N uid wt u (N.port u ⟨z, h⟩)
    match walkMinKey N uid wt rest with
    | none => some ek
    | some k => some (minEdgeKey ek k)

private def minOptKey : Option EdgeKey → Option EdgeKey → Option EdgeKey
  | none, o => o
  | o, none => o
  | some a, some b => some (minEdgeKey a b)

private theorem minOptKey_comm (a b : Option EdgeKey) : minOptKey a b = minOptKey b a := by
  cases a <;> cases b <;> simp [minOptKey, minEdgeKey_comm]

private theorem minOptKey_assoc (a b c : Option EdgeKey) :
    minOptKey (minOptKey a b) c = minOptKey a (minOptKey b c) := by
  cases a <;> cases b <;> cases c <;> simp [minOptKey, minEdgeKey_assoc]

private theorem walkMinKey_cons {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (uid : W → ℕ) (wt : W → ℕ → ℕ) {u v w : W}
    (h : S.Adj u v) (p : S.Walk v w) :
    walkMinKey N uid wt (.cons h p) =
      minOptKey (some (edgeKeyOf N uid wt u (N.port u ⟨v, h⟩))) (walkMinKey N uid wt p) := by
  cases hp : walkMinKey N uid wt p <;> simp [walkMinKey, minOptKey, hp]

private theorem walkMinKey_append {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (uid : W → ℕ) (wt : W → ℕ → ℕ) {u v w : W}
    (p : S.Walk u v) (q : S.Walk v w) :
    walkMinKey N uid wt (p.append q) =
      minOptKey (walkMinKey N uid wt p) (walkMinKey N uid wt q) := by
  induction p with
  | nil => simp [walkMinKey, minOptKey]
  | cons h rest ih =>
    rw [SimpleGraph.Walk.cons_append, walkMinKey_cons, walkMinKey_cons, ih, minOptKey_assoc]

theorem walkMinKey_reverse {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) {uid : W → ℕ} {wt : W → ℕ → ℕ} (hwt : SymmPortWeight N wt)
    {u v : W} (p : S.Walk u v) :
    walkMinKey N uid wt p.reverse = walkMinKey N uid wt p := by
  induction p with
  | nil => rfl
  | @cons a b c h rest ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkMinKey_append, ih, walkMinKey_cons, minOptKey_comm]
    have hkey : edgeKeyOf N uid wt b (N.port b ⟨a, h.symm⟩) =
        edgeKeyOf N uid wt a (N.port a ⟨b, h⟩) := by
      have hs := edgeKeyOf_symm N (uid := uid) hwt a (N.port a ⟨b, h⟩)
      have hnb : (N.port a).symm (N.port a ⟨b, h⟩) = ⟨b, h⟩ := (N.port a).symm_apply_apply _
      have hgen : ∀ (z : S.neighborSet a), z = ⟨b, h⟩ →
          edgeKeyOf N uid wt a (N.port a ⟨b, h⟩) =
            edgeKeyOf N uid wt z.1 (N.port z.1 ⟨a, z.2.symm⟩) →
          edgeKeyOf N uid wt b (N.port b ⟨a, h.symm⟩) =
            edgeKeyOf N uid wt a (N.port a ⟨b, h⟩) := by rintro _ rfl h'; exact h'.symm
      exact hgen _ hnb hs
    simp only [walkMinKey, minOptKey, hkey]
    cases walkMinKey N uid wt rest <;> rfl

theorem walkMinKey_eq_of_getVert {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (uid : W → ℕ) (wt : W → ℕ → ℕ) :
    ∀ {u₁ v₁ u₂ v₂ : W} (p₁ : S.Walk u₁ v₁) (p₂ : S.Walk u₂ v₂),
      p₁.length = p₂.length → (∀ t ≤ p₁.length, p₁.getVert t = p₂.getVert t) →
      walkMinKey N uid wt p₁ = walkMinKey N uid wt p₂
  | _, _, _, _, .nil, .nil, _, _ => rfl
  | _, _, _, _, .nil, .cons _ _, hl, _ => by simp at hl
  | _, _, _, _, .cons _ _, .nil, hl, _ => by simp at hl
  | _, _, _, _, .cons h₁ r₁, .cons h₂ r₂, hl, hv => by
    have h0 : _ = _ := hv 0 (Nat.zero_le _)
    have h1 : _ = _ := hv 1 (by simp)
    simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_cons_succ] at h0 h1
    subst h0; subst h1
    rw [walkMinKey_cons, walkMinKey_cons]
    congr 1
    exact walkMinKey_eq_of_getVert N uid wt r₁ r₂
      (by simp only [SimpleGraph.Walk.length_cons] at hl; omega)
      (fun t ht ↦ by simpa [SimpleGraph.Walk.getVert_cons_succ] using hv (t + 1) (by simp; omega))

theorem walkMinKey_eq_some_of_pos {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (uid : W → ℕ) (wt : W → ℕ → ℕ) {u v : W}
    (p : S.Walk u v) (hp : 1 ≤ p.length) :
    ∃ k, walkMinKey N uid wt p = some k ∧
      (∀ (i : ℕ) (_hi : i < p.length) (h : S.Adj (p.getVert i) (p.getVert (i + 1))),
        edgeKeyLe k (edgeKeyOf N uid wt (p.getVert i)
          (N.port (p.getVert i) ⟨p.getVert (i + 1), h⟩)) = true) ∧
      (∃ (i : ℕ) (_hi : i < p.length) (h : S.Adj (p.getVert i) (p.getVert (i + 1))),
        edgeKeyOf N uid wt (p.getVert i) (N.port (p.getVert i) ⟨p.getVert (i + 1), h⟩) = k) := by
  induction p with
  | nil => simp at hp
  | @cons a b c h rest ih =>
    cases rest with
    | nil =>
      refine ⟨edgeKeyOf N uid wt a (N.port a ⟨b, h⟩), rfl, ?_, 0, by simp, h, rfl⟩
      intro i hi hab
      obtain rfl : i = 0 := by simp at hi; omega
      exact edgeKeyLe_refl (edgeKeyOf N uid wt a (N.port a ⟨b, h⟩))
    | @cons _ d _ h₂ rest₂ =>
      obtain ⟨k₂, hk₂, hle₂, idx, hidx, hadj, heq⟩ := ih (by simp)
      set k₁ := edgeKeyOf N uid wt a (N.port a ⟨b, h⟩)
      refine ⟨minEdgeKey k₁ k₂, by rw [walkMinKey_cons, hk₂]; rfl, ?_, ?_⟩
      · intro i hi hab
        cases i with
        | zero => exact minEdgeKey_le_left k₁ k₂
        | succ j =>
          exact edgeKeyLe_trans (minEdgeKey_le_right k₁ k₂)
            (hle₂ j (by simp only [SimpleGraph.Walk.length_cons] at hi ⊢; omega) hab)
      · rcases minEdgeKey_eq_left_or_right k₁ k₂ with hl | hr
        · exact ⟨0, by simp, h, hl.symm⟩
        · exact ⟨idx + 1, by simp only [SimpleGraph.Walk.length_cons] at hidx ⊢; omega,
            hadj, heq.trans hr.symm⟩

/-- Split a walk `q` at index `k ≤ q.length` into prefix and suffix preserving `getVert`. -/
theorem walk_split_at {W : Type*} {S : SimpleGraph W} :
    ∀ {u w : W} (q : S.Walk u w) (k : ℕ), k ≤ q.length →
      ∃ (q1 : S.Walk u (q.getVert k)) (q2 : S.Walk (q.getVert k) w),
        q1.length = k ∧ q2.length = q.length - k ∧
        (∀ t ≤ k, q1.getVert t = q.getVert t) ∧
        (∀ t ≤ q.length - k, q2.getVert t = q.getVert (k + t))
  | _, _, .nil, k, hk => by
    obtain rfl : k = 0 := by simp at hk; omega
    exact ⟨.nil, .nil, rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | _, _, .cons hab rest, 0, _ =>
    ⟨.nil, .cons hab rest, rfl, rfl,
      (fun t ht ↦ by obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht; rfl),
      (fun t _ ↦ congrArg _ (Nat.zero_add t).symm)⟩
  | _, _, .cons hab rest, k + 1, hk => by
    obtain ⟨q1, q2, h1, h2, hv1, hv2⟩ :=
      walk_split_at rest k (by simp only [SimpleGraph.Walk.length_cons] at hk; omega)
    refine ⟨.cons hab q1, q2, by simp [h1], by simp [h2], ?_, ?_⟩
    · intro t ht
      cases t with
      | zero => rfl
      | succ t => simp only [SimpleGraph.Walk.getVert_cons_succ]; exact hv1 t (by omega)
    · intro t ht
      simp only [SimpleGraph.Walk.length_cons, Nat.add_sub_add_right] at ht
      exact (hv2 t ht).trans (by rw [show k + 1 + t = (k + t) + 1 by omega]; rfl)

private theorem deg2_third_neighbor_eq {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (hdeg : ∀ w, S.degree w ≤ 2) {v x y z : W}
    (hx : S.Adj v x) (hy : S.Adj v y) (hz : S.Adj v z) (hxy : x ≠ y) (hzx : z ≠ x) :
    z = y := by
  by_contra hzy
  let q1 := N.port v ⟨x, hx⟩
  let q2 := N.port v ⟨y, hy⟩
  let q3 := N.port v ⟨z, hz⟩
  have h12 : q1.val ≠ q2.val := fun hv ↦
    hxy (congrArg Subtype.val ((N.port v).injective (Fin.ext hv)))
  have h31 : q3.val ≠ q1.val := fun hv ↦
    hzx (congrArg Subtype.val ((N.port v).injective (Fin.ext hv)))
  have h32 : q3.val ≠ q2.val := fun hv ↦
    hzy (congrArg Subtype.val ((N.port v).injective (Fin.ext hv)))
  have := q1.isLt; have := q2.isLt; have := q3.isLt; have := hdeg v
  omega

/-- On a degree-`≤ 2` graph, two straight-through walks hitting `A` that share their start vertex
and first step have identical lengths and identical vertices at every index. -/
theorem walk_getVert_eq_of_straight {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (hdeg : ∀ w, S.degree w ≤ 2) {A : W → Bool} :
    ∀ {u w₁ w₂ : W} (p₁ : S.Walk u w₁) (p₂ : S.Walk u w₂),
      A w₁ = true → A w₂ = true → NoBacktrack p₁ → InternalOutside A p₁ →
      NoBacktrack p₂ → InternalOutside A p₂ → 1 ≤ p₁.length → 1 ≤ p₂.length →
      p₁.getVert 1 = p₂.getVert 1 →
      p₁.length = p₂.length ∧ ∀ t ≤ p₁.length, p₁.getVert t = p₂.getVert t
  | _, _, _, .nil, _, _, _, _, _, _, _, hl₁, _, _ => by simp at hl₁
  | _, _, _, _, .nil, _, _, _, _, _, _, _, hl₂, _ => by simp at hl₂
  | u, w₁, w₂, .cons h₁ .nil, .cons (v := v₂) h₂ rest₂,
      hw₁, hw₂, _, _, _, hio₂, _, _, hv1 => by
    have hv : w₁ = v₂ := by simpa using hv1
    subst hv
    cases rest₂ with
    | nil =>
      refine ⟨rfl, fun t ht ↦ ?_⟩
      cases t with
      | zero => rfl
      | succ t =>
        have ht0 : t = 0 := by simp at ht; omega
        subst ht0; rfl
    | cons _ _ =>
      have hf := hio₂ 1 (by omega) (by simp)
      simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero] at hf
      rw [hw₁] at hf; cases hf
  | u, w₁, w₂, .cons (v := v₁) h₁ (.cons (v := z₁) h₁' rest₁),
      .cons (v := v₂) h₂ rest₂, hw₁, hw₂, hnb₁, hio₁, hnb₂, hio₂, _, _, hv1 => by
    have hv : v₁ = v₂ := by simpa using hv1
    subst hv
    cases rest₂ with
    | nil =>
      have hf := hio₁ 1 (by omega) (by simp)
      simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero] at hf
      rw [hw₂] at hf; cases hf
    | @cons _ z₂ _ h₂' rest₂' =>
      have hz₁_ne : z₁ ≠ u := by simpa using (hnb₁ 0 (by simp)).symm
      have hz₂_ne : z₂ ≠ u := by simpa using (hnb₂ 0 (by simp)).symm
      have hz_eq : z₂ = z₁ := deg2_third_neighbor_eq N hdeg h₁.symm h₁' h₂' hz₁_ne.symm hz₂_ne
      have hnb₁' : NoBacktrack (.cons h₁' rest₁) := fun i hi ↦ by
        simp only [SimpleGraph.Walk.length_cons] at hi
        simpa [SimpleGraph.Walk.getVert_cons_succ] using hnb₁ (i + 1) (by simp; omega)
      have hio₁' : InternalOutside A (.cons h₁' rest₁) := fun i a1 a2 ↦ by
        simp only [SimpleGraph.Walk.length_cons] at a2
        simpa [SimpleGraph.Walk.getVert_cons_succ] using hio₁ (i + 1) (by omega) (by simp; omega)
      have hnb₂' : NoBacktrack (.cons h₂' rest₂') := fun i hi ↦ by
        simp only [SimpleGraph.Walk.length_cons] at hi
        simpa [SimpleGraph.Walk.getVert_cons_succ] using hnb₂ (i + 1) (by simp; omega)
      have hio₂' : InternalOutside A (.cons h₂' rest₂') := fun i a1 a2 ↦ by
        simp only [SimpleGraph.Walk.length_cons] at a2
        simpa [SimpleGraph.Walk.getVert_cons_succ] using hio₂ (i + 1) (by omega) (by simp; omega)
      obtain ⟨hlen, hget⟩ := walk_getVert_eq_of_straight N hdeg (.cons h₁' rest₁) (.cons h₂' rest₂')
        hw₁ hw₂ hnb₁' hio₁' hnb₂' hio₂' (by simp) (by simp) (by simp [hz_eq])
      refine ⟨by simp [hlen], fun t ht ↦ ?_⟩
      cases t with
      | zero => rfl
      | succ t =>
        simp only [SimpleGraph.Walk.getVert_cons_succ]
        simp only [SimpleGraph.Walk.length_cons] at ht
        exact hget t (by simp only [SimpleGraph.Walk.length_cons]; omega)

/-- Two `A`-to-`A` straight-through walks on a degree-`≤ 2` graph sharing any directed edge have
identical lengths and identical vertices at every index. -/
theorem walk_seg_unique_of_edge {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (hdeg : ∀ w, S.degree w ≤ 2) {A : W → Bool}
    {a₁ b₁ a₂ b₂ : W} (p₁ : S.Walk a₁ b₁) (p₂ : S.Walk a₂ b₂)
    (ha₁ : A a₁ = true) (hb₁ : A b₁ = true) (hnb₁ : NoBacktrack p₁) (hio₁ : InternalOutside A p₁)
    (ha₂ : A a₂ = true) (hb₂ : A b₂ = true) (hnb₂ : NoBacktrack p₂) (hio₂ : InternalOutside A p₂)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < p₁.length) (hi₂ : i₂ < p₂.length)
    (hv0 : p₁.getVert i₁ = p₂.getVert i₂) (hv1 : p₁.getVert (i₁ + 1) = p₂.getVert (i₂ + 1)) :
    i₁ = i₂ ∧ p₁.length = p₂.length ∧ ∀ t ≤ p₁.length, p₁.getVert t = p₂.getVert t := by
  obtain ⟨pre1, suf1, hpre1_l, hsuf1_l, hpre1_v, hsuf1_v⟩ := walk_split_at p₁ i₁ (by omega)
  obtain ⟨pre2, suf2, hpre2_l, hsuf2_l, hpre2_v, hsuf2_v⟩ := walk_split_at p₂ i₂ (by omega)
  obtain ⟨pre1', _, hpre1'_l, _, hpre1'_v, _⟩ := walk_split_at p₁ (i₁ + 1) (by omega)
  obtain ⟨pre2', _, hpre2'_l, _, hpre2'_v, _⟩ := walk_split_at p₂ (i₂ + 1) (by omega)
  have hnb_sub : ∀ {u w a b : W} (q : S.Walk u w) (off : ℕ) (p : S.Walk a b),
      NoBacktrack p → off + q.length ≤ p.length →
      (∀ t ≤ q.length, q.getVert t = p.getVert (off + t)) → NoBacktrack q := by
    intro u w a b q off p hnb hle hv t ht
    rw [hv t (by omega), hv (t + 2) (by omega)]
    simpa [Nat.add_assoc] using hnb (off + t) (by omega)
  have hio_sub : ∀ {u w a b : W} (q : S.Walk u w) (off : ℕ) (p : S.Walk a b),
      InternalOutside A p → off + q.length ≤ p.length →
      (∀ t ≤ q.length, q.getVert t = p.getVert (off + t)) → InternalOutside A q := by
    intro u w a b q off p hio hle hv t h1 h2
    rw [hv t (by omega)]; exact hio (off + t) (by omega) (by omega)
  -- Transport `suf2` to `p₁.getVert i₁` and `pre2'.reverse` to `p₁.getVert (i₁ + 1)`
  have hsuf_res : suf1.length = suf2.length ∧
      ∀ t ≤ suf1.length, suf1.getVert t = suf2.getVert t := by
    have hgen : ∀ (x : W) (hx : x = p₁.getVert i₁) (s2 : S.Walk x b₂),
        NoBacktrack s2 → InternalOutside A s2 → 1 ≤ s2.length →
        suf1.getVert 1 = s2.getVert 1 →
        suf1.length = s2.length ∧ ∀ t ≤ suf1.length, suf1.getVert t = s2.getVert t := by
      rintro _ rfl s2 hnb2s hio2s hl2s hv1s
      exact walk_getVert_eq_of_straight N hdeg suf1 s2 hb₁ hb₂
        (hnb_sub suf1 i₁ p₁ hnb₁ (by omega) (fun t ht ↦ hsuf1_v t (by omega)))
        (hio_sub suf1 i₁ p₁ hio₁ (by omega) (fun t ht ↦ hsuf1_v t (by omega)))
        hnb2s hio2s (by omega) hl2s hv1s
    exact hgen (p₂.getVert i₂) hv0.symm suf2
      (hnb_sub suf2 i₂ p₂ hnb₂ (by omega) (fun t ht ↦ hsuf2_v t (by omega)))
      (hio_sub suf2 i₂ p₂ hio₂ (by omega) (fun t ht ↦ hsuf2_v t (by omega))) (by omega)
      ((hsuf1_v 1 (by omega)).trans (hv1.trans (hsuf2_v 1 (by omega)).symm))
  have hpre_res : pre1'.length = pre2'.length ∧
      ∀ t ≤ pre1'.length, pre1'.reverse.getVert t = pre2'.reverse.getVert t := by
    have hgen : ∀ (x : W) (hx : x = p₁.getVert (i₁ + 1)) (r2 : S.Walk x a₂),
        NoBacktrack r2 → InternalOutside A r2 → 1 ≤ r2.length →
        pre1'.reverse.getVert 1 = r2.getVert 1 →
        pre1'.reverse.length = r2.length ∧
          ∀ t ≤ pre1'.reverse.length, pre1'.reverse.getVert t = r2.getVert t := by
      rintro _ rfl r2 hnb2r hio2r hl2r hv1r
      exact walk_getVert_eq_of_straight N hdeg pre1'.reverse r2 ha₁ ha₂
        (noBacktrack_reverse (hnb_sub pre1' 0 p₁ hnb₁ (by omega)
          (fun t ht ↦ by simpa using hpre1'_v t (by omega))))
        (internalOutside_reverse (hio_sub pre1' 0 p₁ hio₁ (by omega)
          (fun t ht ↦ by simpa using hpre1'_v t (by omega))))
        hnb2r hio2r (by rw [SimpleGraph.Walk.length_reverse]; omega) hl2r hv1r
    have h := hgen (p₂.getVert (i₂ + 1)) hv1.symm pre2'.reverse
      (noBacktrack_reverse (hnb_sub pre2' 0 p₂ hnb₂ (by omega)
        (fun t ht ↦ by simpa using hpre2'_v t (by omega))))
      (internalOutside_reverse (hio_sub pre2' 0 p₂ hio₂ (by omega)
        (fun t ht ↦ by simpa using hpre2'_v t (by omega))))
      (by rw [SimpleGraph.Walk.length_reverse]; omega)
      (by
        rw [SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.getVert_reverse, hpre1'_l, hpre2'_l]
        simp only [Nat.add_sub_cancel]
        rw [hpre1'_v i₁ (by omega), hpre2'_v i₂ (by omega)]
        exact hv0)
    rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_reverse] at h
    exact h
  have hi_eq : i₁ = i₂ := by omega
  have hlen_eq : p₁.length = p₂.length := by omega
  refine ⟨hi_eq, hlen_eq, fun t ht ↦ ?_⟩
  by_cases hle : t ≤ i₁ + 1
  · have hrev := hpre_res.2 (i₁ + 1 - t) (by omega)
    rw [SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.getVert_reverse,
      hpre1'_l, hpre2'_l] at hrev
    have h1 : i₁ + 1 - (i₁ + 1 - t) = t := by omega
    have h2 : i₂ + 1 - (i₁ + 1 - t) = t := by omega
    rw [h1, h2, hpre1'_v t (by omega), hpre2'_v t (by omega)] at hrev
    exact hrev
  · have hsuf := hsuf_res.2 (t - i₁) (by omega)
    rw [hsuf1_v (t - i₁) (by omega), hsuf2_v (t - i₁) (by omega)] at hsuf
    rwa [show i₁ + (t - i₁) = t by omega, show i₂ + (t - i₁) = t by omega] at hsuf

/-- A `NoBacktrack` walk on a degree-`≤ 2` graph never traverses an edge in both directions. -/
theorem walk_no_opp_edge {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (hdeg : ∀ w, S.degree w ≤ 2) {a b : W} (p : S.Walk a b)
    (hnb : NoBacktrack p) :
    ∀ i j, i < j → j < p.length →
      ¬ (p.getVert i = p.getVert (j + 1) ∧ p.getVert (i + 1) = p.getVert j) := by
  suffices ∀ d, ∀ i j, j - i = d → i < j → j < p.length →
      ¬ (p.getVert i = p.getVert (j + 1) ∧ p.getVert (i + 1) = p.getVert j) from
    fun i j hij hj ↦ this (j - i) i j rfl hij hj
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i j hd hij hj ⟨heq1, heq2⟩
    by_cases h1 : j = i + 1
    · subst h1; exact hnb i (by omega) heq1
    · by_cases h2 : j = i + 2
      · subst h2; exact S.ne_of_adj (p.adj_getVert_succ (by omega)) heq2
      · have hji3 : i + 3 ≤ j := by omega
        set v := p.getVert (i + 1)
        have h_ip1_i : S.Adj v (p.getVert i) := (p.adj_getVert_succ (by omega)).symm
        have h_ip1_ip2 : S.Adj v (p.getVert (i + 2)) := p.adj_getVert_succ (by omega)
        have h_j_jm1 : S.Adj v (p.getVert (j - 1)) := by
          have := (p.adj_getVert_succ (i := j - 1) (by omega)).symm
          rwa [show j - 1 + 1 = j by omega, ← heq2] at this
        have hne_i_ip2 : p.getVert i ≠ p.getVert (i + 2) := hnb i (by omega)
        have hne_jm1_i : p.getVert (j - 1) ≠ p.getVert i := by
          rw [heq1]
          have := hnb (j - 1) (by omega)
          rwa [show j - 1 + 2 = j + 1 by omega] at this
        have hsame : p.getVert (j - 1) = p.getVert (i + 2) :=
          deg2_third_neighbor_eq N hdeg h_ip1_i h_ip1_ip2 h_j_jm1 hne_i_ip2 hne_jm1_i
        exact ih (j - 1 - (i + 1)) (by omega) (i + 1) (j - 1) rfl (by omega) (by omega)
          ⟨by rw [show j - 1 + 1 = j by omega]; exact heq2, hsame.symm⟩

/-- Every `A`-to-`A` straight-through walk on a degree-`≤ 2` graph has pairwise distinct directed
edges. -/
theorem walk_dir_distinct {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (hdeg : ∀ w, S.degree w ≤ 2) {A : W → Bool}
    {a b : W} (p : S.Walk a b) (ha : A a = true) (hb : A b = true)
    (hnb : NoBacktrack p) (hio : InternalOutside A p) :
    ∀ i j, i < j → j < p.length →
      ¬ (p.getVert i = p.getVert j ∧ p.getVert (i + 1) = p.getVert (j + 1)) := by
  intro i j hij hj ⟨heq1, heq2⟩
  have h := (walk_seg_unique_of_edge N hdeg p p ha hb hnb hio ha hb hnb hio
    (by omega : i < p.length) hj heq1 heq2).1
  omega

/-- Every `A`-to-`A` straight-through walk has length strictly less than `2 ^ (m + 2)` under
`(2 ^ (m + 1) - 2)`-covering by `A`. -/
theorem segment_length_lt {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (hdeg : ∀ w, S.degree w ≤ 2) {A : W → Bool} {m : ℕ}
    (hcov : ∀ v, ∃ a, A a = true ∧ ∃ p : S.Walk v a, p.length ≤ 2 ^ (m + 1) - 2)
    {a₁ a₂ : W} (ha₁ : A a₁ = true) (ha₂ : A a₂ = true)
    (p : S.Walk a₁ a₂) (hnb : NoBacktrack p) (hio : InternalOutside A p) :
    p.length < 2 ^ (m + 2) := by
  by_contra hge
  push Not at hge
  have h2m1 : 2 ≤ 2 ^ (m + 1) :=
    le_trans (by simp : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right two_pos (by omega))
  have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  set k := p.length / 2
  have hk_pos : 0 < k := by omega
  have hk_lt : k < p.length := by omega
  set v := p.getVert k
  have hv_f : A v = false := hio k hk_pos hk_lt
  obtain ⟨b, hb, r0, hr0⟩ := hcov v
  have hex_short : ∃ (c : W) (r : S.Walk v c),
      A c = true ∧ r.length ≤ 2 ^ (m + 1) - 2 ∧ NoBacktrack r ∧ InternalOutside A r := by
    classical
    have hP : ∃ n, ∃ (c : W) (r : S.Walk v c),
        A c = true ∧ r.length = n ∧ r.length ≤ 2 ^ (m + 1) - 2 ∧ NoBacktrack r :=
      ⟨r0.bypass.length, b, r0.bypass, hb, rfl,
        le_trans (SimpleGraph.Walk.length_bypass_le_length r0) hr0,
        noBacktrack_of_isPath r0.bypass_isPath⟩
    let n := Nat.find hP
    obtain ⟨c, r, hc, hrn, hrle, hrnb⟩ := Nat.find_spec hP
    refine ⟨c, r, hc, hrle, hrnb, fun i hi1 hi2 ↦ ?_⟩
    by_contra htr
    have hAi : A (r.getVert i) = true := Bool.eq_true_of_not_eq_false htr
    obtain ⟨r', _, hr'_len, _, hr'_v, _⟩ := walk_split_at r i (by omega)
    have hlt_n : r'.bypass.length < n := by
      have := SimpleGraph.Walk.length_bypass_le_length r'
      omega
    exact Nat.find_min hP hlt_n ⟨r.getVert i, r'.bypass, hAi, rfl, by omega,
      noBacktrack_of_isPath r'.bypass_isPath⟩
  obtain ⟨c, r, hc, hr_len, hr_nb, hr_io⟩ := hex_short
  have hr_pos : 1 ≤ r.length := by
    cases hr : r with
    | nil => rw [hv_f] at hc; cases hc
    | cons _ _ => simp
  obtain ⟨q1, q2, hq1_len, hq2_len, hq1_v, hq2_v⟩ := walk_split_at p k (le_of_lt hk_lt)
  have hq1_nb : NoBacktrack q1 := fun i hi ↦ by
    rw [hq1_v i (by omega), hq1_v (i + 2) (by omega)]; exact hnb i (by omega)
  have hq1_io : InternalOutside A q1 := fun i h1 h2 ↦ by
    rw [hq1_v i (by omega)]; exact hio i h1 (by omega)
  have hq2_nb : NoBacktrack q2 := fun i hi ↦ by
    rw [hq2_v i (by omega), hq2_v (i + 2) (by omega)]
    simpa [Nat.add_assoc] using hnb (k + i) (by omega)
  have hq2_io : InternalOutside A q2 := fun i h1 h2 ↦ by
    rw [hq2_v i (by omega)]; exact hio (k + i) (by omega) (by omega)
  have h1 : S.Adj v (p.getVert (k - 1)) := by
    have := (p.adj_getVert_succ (i := k - 1) (by omega)).symm
    rwa [show k - 1 + 1 = k by omega] at this
  have h2 : S.Adj v (p.getVert (k + 1)) := p.adj_getVert_succ (by omega)
  have hr1 : S.Adj v (r.getVert 1) := by simpa using r.adj_getVert_succ (i := 0) (by omega)
  have hne_lr : p.getVert (k - 1) ≠ p.getVert (k + 1) := by
    have := hnb (k - 1) (by omega)
    rwa [show k - 1 + 2 = k + 1 by omega] at this
  by_cases hleft : r.getVert 1 = p.getVert (k - 1)
  · have hrev1 : q1.reverse.getVert 1 = p.getVert (k - 1) := by
      rw [SimpleGraph.Walk.getVert_reverse, hq1_len, hq1_v (k - 1) (by omega)]
    have heq := (walk_getVert_eq_of_straight N hdeg r q1.reverse hc ha₁ hr_nb hr_io
      (noBacktrack_reverse hq1_nb) (internalOutside_reverse hq1_io) hr_pos
      (by rw [SimpleGraph.Walk.length_reverse]; omega) (hleft.trans hrev1.symm)).1
    rw [SimpleGraph.Walk.length_reverse, hq1_len] at heq
    omega
  · have hright : r.getVert 1 = p.getVert (k + 1) :=
      deg2_third_neighbor_eq N hdeg h1 h2 hr1 hne_lr hleft
    have hsuf1 : q2.getVert 1 = p.getVert (k + 1) := hq2_v 1 (by omega)
    have heq := (walk_getVert_eq_of_straight N hdeg r q2 hc ha₂ hr_nb hr_io
      hq2_nb hq2_io hr_pos (by omega) (hright.trans hsuf1.symm)).1
    rw [hq2_len] at heq
    omega

/-- Exact Pass-`1` recursive token sent from `cur` to `prev` at Pass-`1` step `s`. -/
@[expose] noncomputable def pass1Walk {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (uid : W → ℕ) (wt : W → ℕ → ℕ) (A : W → Bool) :
    ℕ → (prev cur : W) → S.Adj prev cur → Option (EdgeKey × ℕ)
  | 0, prev, cur, h =>
    if A cur then some (edgeKeyOf N uid wt cur (N.port cur ⟨prev, h.symm⟩), 1) else none
  | s + 1, prev, cur, h =>
    if A cur then none
    else match otherNeighbor N prev cur h with
      | none => none
      | some z =>
        match pass1Walk N uid wt A s cur z.1 z.2 with
        | none => none
        | some (k, len) =>
          some (minEdgeKey k (edgeKeyOf N uid wt cur (N.port cur ⟨prev, h.symm⟩)), len + 1)

/-- Base-step (`0`) equation for `pass1Walk`. -/
theorem pass1Walk_zero {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (uid : W → ℕ) (wt : W → ℕ → ℕ) (A : W → Bool)
    (prev cur : W) (h : S.Adj prev cur) :
    pass1Walk N uid wt A 0 prev cur h =
      if A cur then some (edgeKeyOf N uid wt cur (N.port cur ⟨prev, h.symm⟩), 1) else none :=
  rfl

/-- Inductive-step (`s + 1`) equation for `pass1Walk`. -/
theorem pass1Walk_succ {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (uid : W → ℕ) (wt : W → ℕ → ℕ) (A : W → Bool) (s : ℕ)
    (prev cur : W) (h : S.Adj prev cur) :
    pass1Walk N uid wt A (s + 1) prev cur h =
      if A cur then none
      else match otherNeighbor N prev cur h with
        | none => none
        | some z =>
          match pass1Walk N uid wt A s cur z.1 z.2 with
          | none => none
          | some (k, len) =>
            some (minEdgeKey k (edgeKeyOf N uid wt cur (N.port cur ⟨prev, h.symm⟩)), len + 1) :=
  rfl

theorem pass1Walk_spec {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) {uid : W → ℕ} {wt : W → ℕ → ℕ} (hwt : SymmPortWeight N wt)
    (A : W → Bool) :
    ∀ s prev cur (h : S.Adj prev cur),
      (pass1Walk N uid wt A s prev cur h = none ↔ walkExact N A s prev cur h = none) ∧
      (∀ k len, pass1Walk N uid wt A s prev cur h = some (k, len) →
        len = s + 1 ∧ ∃ w, walkExact N A s prev cur h = some w ∧
          ∀ p : S.Walk prev w, p.length = s + 1 → NoBacktrack p → InternalOutside A p →
            p.getVert 1 = cur → walkMinKey N uid wt p = some k) := by
  have hkey_symm : ∀ (prev cur : W) (h : S.Adj prev cur),
      edgeKeyOf N uid wt cur (N.port cur ⟨prev, h.symm⟩) =
        edgeKeyOf N uid wt prev (N.port prev ⟨cur, h⟩) := by
    intro prev cur h
    have hs := edgeKeyOf_symm N (uid := uid) hwt prev (N.port prev ⟨cur, h⟩)
    have hnb : (N.port prev).symm (N.port prev ⟨cur, h⟩) = ⟨cur, h⟩ :=
      (N.port prev).symm_apply_apply _
    have hgen : ∀ (z : S.neighborSet prev), z = ⟨cur, h⟩ →
        edgeKeyOf N uid wt prev (N.port prev ⟨cur, h⟩) =
          edgeKeyOf N uid wt z.1 (N.port z.1 ⟨prev, z.2.symm⟩) →
        edgeKeyOf N uid wt cur (N.port cur ⟨prev, h.symm⟩) =
          edgeKeyOf N uid wt prev (N.port prev ⟨cur, h⟩) := by rintro _ rfl h'; exact h'.symm
    exact hgen _ hnb hs
  intro s
  induction s with
  | zero =>
    intro prev cur h
    constructor
    · simp [pass1Walk, walkExact_zero]
    · intro k len htok
      simp only [pass1Walk] at htok
      split_ifs at htok with ha
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj htok)
      refine ⟨rfl, cur, by simp [walkExact_zero, ha], ?_⟩
      intro p hplen _ _ hp1
      cases p with
      | nil => simp at hplen
      | cons h' rest =>
        cases rest with
        | nil =>
          simp only [walkMinKey]
          exact congrArg some (hkey_symm prev cur h').symm
        | cons _ _ => simp at hplen
  | succ s ih =>
    intro prev cur h
    by_cases ha : A cur = true
    · refine ⟨by simp [pass1Walk, walkExact_succ, ha],
        fun k len htok ↦ by simp [pass1Walk, ha] at htok⟩
    · have haf : A cur = false := Bool.eq_false_iff.2 ha
      simp only [pass1Walk, walkExact_succ, haf, Bool.false_eq_true, ↓reduceIte]
      cases ho : otherNeighbor N prev cur h with
      | none => exact ⟨by simp, fun _ _ htok ↦ by cases htok⟩
      | some z =>
        dsimp only
        obtain ⟨ih_none, ih_some⟩ := ih cur z.1 z.2
        constructor
        · cases hp1 : pass1Walk N uid wt A s cur z.1 z.2 with
          | none => simp [ih_none.1 hp1]
          | some kl =>
            constructor
            · intro h'; cases h'
            · intro hw
              have := ih_none.2 hw
              rw [hp1] at this; cases this
        · intro k len htok
          cases hp1 : pass1Walk N uid wt A s cur z.1 z.2 with
          | none => rw [hp1] at htok; cases htok
          | some kl =>
            rw [hp1] at htok
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj htok)
            obtain ⟨hkl2, w, hwx, hmin⟩ := ih_some kl.1 kl.2 hp1
            refine ⟨by omega, w, hwx, ?_⟩
            intro p hplen hpnb hpio hp1_eq
            cases p with
            | nil => simp at hplen
            | @cons _ b _ h₁ rest =>
              have hb_eq : b = cur := by simpa using hp1_eq
              subst b
              cases rest with
              | nil => simp at hplen
              | @cons _ d _ h₂ rest₂ =>
                have hd_ne : d ≠ prev := by simpa using (hpnb 0 (by simp)).symm
                have hd_eq : d = z.1 := by
                  rw [otherNeighbor_eq] at ho
                  split_ifs at ho with h2deg
                  have hz_eq := Option.some.inj ho
                  have hqd_ne : N.port cur ⟨d, h₂⟩ ≠ N.port cur ⟨prev, h₁.symm⟩ := fun heq ↦
                    hd_ne (congrArg Subtype.val ((N.port cur).injective heq))
                  have hqd_val : (N.port cur ⟨d, h₂⟩).val =
                      1 - (N.port cur ⟨prev, h₁.symm⟩).val := by
                    have h1 := (N.port cur ⟨d, h₂⟩).isLt
                    have h2 := (N.port cur ⟨prev, h₁.symm⟩).isLt
                    have hne_v : (N.port cur ⟨d, h₂⟩).val ≠ (N.port cur ⟨prev, h₁.symm⟩).val :=
                      fun hv ↦ hqd_ne (Fin.ext hv)
                    omega
                  have hfin : N.port cur ⟨d, h₂⟩ =
                      ⟨1 - (N.port cur ⟨prev, h₁.symm⟩).val, by omega⟩ := Fin.ext hqd_val
                  have hsub : (⟨d, h₂⟩ : S.neighborSet cur) = z := by
                    rw [← hz_eq, ← hfin, Equiv.symm_apply_apply]
                  exact congrArg Subtype.val hsub
                subst hd_eq
                have hnb' : NoBacktrack (.cons h₂ rest₂) := fun i hi ↦ by
                  simp only [SimpleGraph.Walk.length_cons] at hi
                  simpa [SimpleGraph.Walk.getVert_cons_succ] using hpnb (i + 1) (by simp; omega)
                have hio' : InternalOutside A (.cons h₂ rest₂) := fun i h1' h2' ↦ by
                  simp only [SimpleGraph.Walk.length_cons] at h2'
                  simpa [SimpleGraph.Walk.getVert_cons_succ] using
                    hpio (i + 1) (by omega) (by simp; omega)
                have hrest_min := hmin (.cons h₂ rest₂)
                  (by simp only [SimpleGraph.Walk.length_cons] at hplen ⊢; omega)
                  hnb' hio' (by simp)
                rw [walkMinKey_cons, hrest_min]
                dsimp only [minOptKey]
                rw [minEdgeKey_comm, hkey_symm prev cur h₁]

end Papers.arxiv_2011_10014
