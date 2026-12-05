module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noriki Fujisato, Yuto Nakashima, Shunsuke
   Inenaga, Hideo Bannai, Masayuki Takeda, "The Parameterized Suffix Tray", arXiv:2012.10092,
   https://arxiv.org/abs/2012.10092. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10092.CostModel
import Mathlib.Tactic.Linarith

/-!
# PPM in a `PSA(T)` Subrange: Lemma 3 (`arXiv:2012.10092`, Section 4)

This module formalizes Lemma 3 (`\label{psa}`, `main.tex:462-466`) of Fujisato et al.,
*"The Parameterized Suffix Tray"* (`arXiv:2012.10092`):

Given a pattern `P` of length `m` (already `prev`-encoded as `prevP`) and an arbitrary subrange
`[j, k)` of `PSA(T)`, we locate and emit all `occ` parameterized occurrences of `P` inside
`PSA[j .. k)` in `O(m + log(k - j + 1) + occ)` deterministic RAM steps (`CostM`) using `prev(T)`,
`PSA(T)`, and the linear-space bottom-up edge-min segment tree `LcpSegTree` over `PLCP(T)`.

## Algorithmic structure

1. `extendLcpM`: extends the LCP of `prev(P)` and `prev(T[i:])` starting from a known matched
   prefix `start` in `4 * (lcp - start) + 4` steps using `O(1)`-time `shiftPrevSym` access into
   `prev(T)`.
2. `targetPred_lcp_step`: unified Manber–Myers LCP trichotomy lemma valid for BOTH interval
   endpoint predicates (`mode = false`: `prev(P) ≤ S`, and `mode = true`:
   `prev(P) ≤ S ∧ ¬ (prev(P) <+: S)`).
3. `segDescendM` and `segScanNodesM`: bottom-up dyadic range decomposition (`decomposeRangeM`)
   plus Manber–Myers `(l, r)` tracking, proving a telescoping potential bound
   `≤ 4 * m + 34 * (Nat.log 2 (k - j) + 1) + 20` per endpoint.
4. `psaRangeSearchM`: locates `[pL, pR) ⊆ [j, k)` and emits `PSA[pL .. pR)` in exact
   `O(m + log(k - j + 1) + occ)` time (`lemma3_psa_range_search`).

## Main definitions

* `Papers.arxiv_2012_10092.targetPred`: unified monotone endpoint predicate for `pL` and `pR`.
* `Papers.arxiv_2012_10092.extendLcpM`: `O(lcp - start + 1)` suffix comparison via `prev(T)`.
* `Papers.arxiv_2012_10092.psaRangeSearchM`: Lemma 3 subrange search in `CostM`.

## Main results

* `Papers.arxiv_2012_10092.lemma3_psa_range_search`: Lemma 3 (`main.tex:462-466`) with exact
  PPM occurrence correctness and explicit `O(m + log(k - j + 1) + occ)` step bound.
-/

public section

namespace Papers.arxiv_2012_10092

section PsaRangeSearch

variable {α β : Type*} [DecidableEq α] [LinearOrder β]

/-! ### Unified Lexicographical Endpoint Predicate and Manber–Myers LCP Trichotomy -/

/-- Unified monotone predicate on `prev`-encoded suffixes `S` relative to `P`:
* `mode = false`: `P ≤ S` (left endpoint `pL` of the prefix-matching interval).
* `mode = true`: `P ≤ S ∧ ¬ (P <+: S)` (right endpoint `pR`, strictly after all prefix matches). -/
@[expose] def targetPred (mode : Bool) (P S : List (PrevSym β)) : Bool :=
  if mode then decide (P ≤ S ∧ ¬ (P <+: S)) else decide (P ≤ S)

/-- Helper: lexicographic list order cancels common prefixes. -/
private theorem list_lt_append_left_iff' {γ : Type*} [LinearOrder γ]
    (w u v : List γ) : w ++ u < w ++ v ↔ u < v := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    constructor
    · intro h
      cases h with
      | rel hlt => exact absurd hlt (lt_irrefl x)
      | cons hrest => exact ih.mp hrest
    · intro h
      exact List.Lex.cons (ih.mpr h)

/-- Helper: a prefix is lexicographically `≤` the whole list. -/
private theorem list_le_of_prefix {γ : Type*} [LinearOrder γ] {u v : List γ}
    (hp : u <+: v) : u ≤ v := by
  rcases hp with ⟨t, rfl⟩
  induction u with
  | nil =>
    cases t with
    | nil => exact le_refl _
    | cons _ _ => exact le_of_lt List.Lex.nil
  | cons a u ih =>
    rcases lt_or_eq_of_le ih with hlt | heq
    · exact le_of_lt (List.Lex.cons hlt)
    · rw [List.cons_append, ← heq]

/-- Helper: if `u[k] ≠ v[k]` at an index valid in both, then `u` is not a prefix of `v`. -/
private theorem not_prefix_of_getElem_ne {γ : Type*} {u v : List γ} {k : ℕ}
    (hu : k < u.length) (hv : k < v.length) (hne : u[k]'hu ≠ v[k]'hv) : ¬ (u <+: v) := by
  intro hp
  have hget := congrArg (fun l => l[k]?) (List.prefix_iff_eq_take.mp hp)
  rw [List.getElem?_eq_getElem hu, List.getElem?_take_of_lt hu,
    List.getElem?_eq_getElem hv] at hget
  exact hne (Option.some.inj hget)

/-- Helper: if `u.take k = v.take k` and `k < u.length`, `k < v.length`, `u[k] < v[k]`,
then `u < v`. -/
private theorem list_lt_of_take_eq_of_getElem_lt {γ : Type*} [LinearOrder γ]
    {u v : List γ} {k : ℕ} (ht : u.take k = v.take k)
    (hu : k < u.length) (hv : k < v.length) (hlt : u[k]'hu < v[k]'hv) : u < v := by
  have h1 : u = u.take k ++ u.drop k := (List.take_append_drop k u).symm
  have h2 : v = v.take k ++ v.drop k := (List.take_append_drop k v).symm
  rw [h1, h2, ht]
  refine (list_lt_append_left_iff' _ _ _).mpr ?_
  rw [List.drop_eq_getElem_cons hu, List.drop_eq_getElem_cons hv]
  exact List.Lex.rel hlt

/-- Helper: if `u.take k = v.take k`, `u.length = k`, and `k < v.length`, then `u < v`. -/
private theorem list_lt_of_take_eq_of_length_lt {γ : Type*} [LinearOrder γ]
    {u v : List γ} {k : ℕ} (ht : u.take k = v.take k)
    (hu : u.length = k) (hv : k < v.length) : u < v := by
  have h1 : u = u.take k ++ [] := by rw [← hu, List.take_length, List.append_nil]
  have h2 : v = v.take k ++ v.drop k := (List.take_append_drop k v).symm
  rw [h1, h2, ht]
  refine (list_lt_append_left_iff' _ _ _).mpr ?_
  rw [List.drop_eq_getElem_cons hv]
  exact List.Lex.nil

/-- Characterize `u < v` at position `d = lcpLen u v`. -/
private theorem lt_at_lcpLen {γ : Type*} [LinearOrder γ] {u v : List γ} (hlt : u < v) :
    let d := List.lcpLen u v
    d < v.length ∧
    (d = u.length ∨ ∃ (hu : d < u.length) (hv : d < v.length), u[d]'hu < v[d]'hv) := by
  intro d
  have hinfo := (List.le_lcpLen_iff (u := u) (v := v) (k := d)).mp (le_refl d)
  have hv_lt : d < v.length := by
    by_contra hge
    have heq : d = v.length := by omega
    have hpref : v <+: u := by
      rw [List.prefix_iff_eq_take, ← heq, hinfo.2.2, heq, List.take_length]
    exact not_le_of_gt hlt (list_le_of_prefix hpref)
  refine ⟨hv_lt, ?_⟩
  rcases Nat.eq_or_lt_of_le hinfo.1 with heq | hu_lt
  · exact Or.inl heq
  · refine Or.inr ⟨hu_lt, hv_lt, ?_⟩
    have hne : u[d]'hu_lt ≠ v[d]'hv_lt := by
      intro hsame
      have hsucc : d + 1 ≤ List.lcpLen u v := by
        rw [List.le_lcpLen_iff]
        refine ⟨by omega, by omega, ?_⟩
        rw [List.take_succ_eq_append_getElem hu_lt, List.take_succ_eq_append_getElem hv_lt,
          hinfo.2.2, hsame]
      omega
    rcases lt_trichotomy (u[d]'hu_lt) (v[d]'hv_lt) with h | h | h
    · exact h
    · exact absurd h hne
    · exact absurd (list_lt_of_take_eq_of_getElem_lt hinfo.2.2.symm hv_lt hu_lt h) (lt_asymm hlt)

/-- Exact characterization of `lcpLen` when `u.take k = v.take k` and they differ (or one ends)
at `k`. -/
private theorem lcpLen_eq_of_diff {γ : Type*} [LinearOrder γ] {u v : List γ} {k : ℕ}
    (hu : k ≤ u.length) (hv : k ≤ v.length) (ht : u.take k = v.take k)
    (hstop : k = u.length ∨ k = v.length ∨
      ∃ (hu' : k < u.length) (hv' : k < v.length), u[k]'hu' ≠ v[k]'hv') :
    List.lcpLen u v = k := by
  have hge : k ≤ List.lcpLen u v := (List.le_lcpLen_iff).mpr ⟨hu, hv, ht⟩
  have hle : List.lcpLen u v ≤ k := by
    by_contra hgt
    have hk1 : k + 1 ≤ List.lcpLen u v := by omega
    have h1 := (List.le_lcpLen_iff).mp hk1
    rcases hstop with h | h | ⟨hu', hv', hne⟩
    · omega
    · omega
    · have := congrArg (fun l => l[k]?) h1.2.2
      rw [List.getElem?_take_of_lt (Nat.lt_succ_self k),
        List.getElem?_take_of_lt (Nat.lt_succ_self k),
        List.getElem?_eq_getElem hu', List.getElem?_eq_getElem hv'] at this
      exact hne (Option.some.inj this)
  omega

/-- Exact characterization of `P ≤ S ∧ ¬ (P <+: S)` at `d = lcpLen P S`. -/
private theorem targetPred_true_iff_at_lcp (P S : List (PrevSym β)) :
    targetPred true P S = true ↔
      ∃ (hp : List.lcpLen P S < P.length) (hs : List.lcpLen P S < S.length),
        P[List.lcpLen P S]'hp < S[List.lcpLen P S]'hs := by
  simp only [targetPred, ↓reduceIte, decide_eq_true_eq]
  set d := List.lcpLen P S
  have hinfo := (List.le_lcpLen_iff (u := P) (v := S) (k := d)).mp (le_refl d)
  constructor
  · rintro ⟨hle, hnotp⟩
    have hlt : P < S := lt_of_le_of_ne hle (fun heq => hnotp (heq ▸ List.prefix_refl P))
    obtain ⟨hs, hcase⟩ := lt_at_lcpLen hlt
    rcases hcase with hlen | ⟨hp, hs', hchar⟩
    · exfalso
      have hlen' : d = P.length := hlen
      exact hnotp (by rw [List.prefix_iff_eq_take, ← hlen', ← hinfo.2.2, hlen', List.take_length])
    · exact ⟨hp, hs', hchar⟩
  · rintro ⟨hp, hs, hchar⟩
    refine ⟨le_of_lt (list_lt_of_take_eq_of_getElem_lt hinfo.2.2 hp hs hchar), fun hpref => ?_⟩
    have hget := congrArg (fun l => l[d]?) (List.prefix_iff_eq_take.mp hpref)
    rw [List.getElem?_eq_getElem hp, List.getElem?_take_of_lt hp,
      List.getElem?_eq_getElem hs] at hget
    exact ne_of_lt hchar (Option.some.inj hget)

/-- `targetPred mode P` is monotone in `S` under lexicographic order. -/
theorem targetPred_mono (mode : Bool) (P : List (PrevSym β)) {S₁ S₂ : List (PrevSym β)}
    (hle : S₁ ≤ S₂) (ht : targetPred mode P S₁ = true) :
    targetPred mode P S₂ = true := by
  cases mode with
  | false =>
    simp only [targetPred, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at ht ⊢
    exact le_trans ht hle
  | true =>
    obtain ⟨hp, hs₁, hchar⟩ := (targetPred_true_iff_at_lcp P S₁).mp ht
    set d := List.lcpLen P S₁
    have hinfo := (List.le_lcpLen_iff (u := P) (v := S₁) (k := d)).mp (le_refl d)
    simp only [targetPred, ↓reduceIte, decide_eq_true_eq]
    have hP_lt_S₁ : P < S₁ := list_lt_of_take_eq_of_getElem_lt hinfo.2.2 hp hs₁ hchar
    refine ⟨le_of_lt (lt_of_lt_of_le hP_lt_S₁ hle), fun hpref => ?_⟩
    have htake : S₂.take (d + 1) = P.take (d + 1) := by
      have := congrArg (List.take (d + 1)) (List.prefix_iff_eq_take.mp hpref)
      rw [List.take_take, Nat.min_eq_left (by omega)] at this
      exact this.symm
    have hs₂ : d < S₂.length := lt_of_lt_of_le hp hpref.length_le
    have htake_d : S₂.take d = S₁.take d := by
      have := congrArg (List.take d) htake
      rw [List.take_take, Nat.min_eq_left (Nat.le_succ d),
        List.take_take, Nat.min_eq_left (Nat.le_succ d)] at this
      exact this.trans hinfo.2.2
    have hget₂ : S₂[d]'hs₂ = P[d]'hp := by
      have := congrArg (fun l => l[d]?) htake
      rw [List.getElem?_take_of_lt (Nat.lt_succ_self d),
        List.getElem?_take_of_lt (Nat.lt_succ_self d),
        List.getElem?_eq_getElem hs₂, List.getElem?_eq_getElem hp] at this
      exact Option.some.inj this
    have hS₂_lt_S₁ : S₂ < S₁ :=
      list_lt_of_take_eq_of_getElem_lt htake_d hs₂ hs₁ (hget₂ ▸ hchar)
    exact not_le_of_gt hS₂_lt_S₁ hle

/-- Prefix membership equals the interval between `targetPred false` and `targetPred true`. -/
theorem prefix_iff_targetPred (P S : List (PrevSym β)) :
    P <+: S ↔ targetPred false P S = true ∧ targetPred true P S = false := by
  simp only [targetPred, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · intro hp; exact ⟨list_le_of_prefix hp, fun h => h.2 hp⟩
  · rintro ⟨hle, hnot⟩
    by_contra hp
    exact hnot ⟨hle, hp⟩

/-- **Unified Manber–Myers LCP Trichotomy**:
For `S₁ < S₂` with `e = lcpLen S₁ S₂`, `l₁ = lcpLen P S₁`, `l₂ = lcpLen P S₂`:
1. If `targetPred mode P S₁ = false` and `l₁ < e`: `targetPred mode P S₂ = false ∧ l₂ = l₁`.
2. If `targetPred mode P S₁ = false` and `e < l₁`: `targetPred mode P S₂ = true ∧ l₂ = e`.
3. If `targetPred mode P S₂ = true` and `l₂ < e`: `targetPred mode P S₁ = true ∧ l₁ = l₂`.
4. If `targetPred mode P S₂ = true` and `e < l₂`: `targetPred mode P S₁ = false ∧ l₁ = e`.
5. If `e = l₁`: `l₁ ≤ l₂`; if `e = l₂`: `l₂ ≤ l₁`. -/
theorem targetPred_lcp_step (mode : Bool) (P : List (PrevSym β)) {S₁ S₂ : List (PrevSym β)}
    (hlt : S₁ < S₂) :
    let e := List.lcpLen S₁ S₂
    let l₁ := List.lcpLen P S₁
    let l₂ := List.lcpLen P S₂
    (targetPred mode P S₁ = false → l₁ < e → targetPred mode P S₂ = false ∧ l₂ = l₁) ∧
    (targetPred mode P S₁ = false → e < l₁ → targetPred mode P S₂ = true ∧ l₂ = e) ∧
    (targetPred mode P S₂ = true → l₂ < e → targetPred mode P S₁ = true ∧ l₁ = l₂) ∧
    (targetPred mode P S₂ = true → e < l₂ → targetPred mode P S₁ = false ∧ l₁ = e) ∧
    (e = l₁ → l₁ ≤ l₂) ∧
    (e = l₂ → l₂ ≤ l₁) := by
  intro e l₁ l₂
  have hE := (List.le_lcpLen_iff (u := S₁) (v := S₂) (k := e)).mp (le_refl e)
  have h1 := (List.le_lcpLen_iff (u := P) (v := S₁) (k := l₁)).mp (le_refl l₁)
  have h2 := (List.le_lcpLen_iff (u := P) (v := S₂) (k := l₂)).mp (le_refl l₂)
  -- Helper: agreement on `k ≤ min e l₁` gives `P.take k = S₂.take k`.
  have htake_eq_left : ∀ k, k ≤ e → k ≤ l₁ → P.take k = S₂.take k := fun k hke hkl => by
    have ha := congrArg (List.take k) h1.2.2
    have hb := congrArg (List.take k) hE.2.2
    rw [List.take_take, Nat.min_eq_left hkl, List.take_take, Nat.min_eq_left hkl] at ha
    rw [List.take_take, Nat.min_eq_left hke, List.take_take, Nat.min_eq_left hke] at hb
    exact ha.trans hb
  have htake_eq_right : ∀ k, k ≤ e → k ≤ l₂ → P.take k = S₁.take k := fun k hke hkl => by
    have ha := congrArg (List.take k) h2.2.2
    have hb := congrArg (List.take k) hE.2.2
    rw [List.take_take, Nat.min_eq_left hkl, List.take_take, Nat.min_eq_left hkl] at ha
    rw [List.take_take, Nat.min_eq_left hke, List.take_take, Nat.min_eq_left hke] at hb
    exact ha.trans hb.symm
  -- Helper: `S₁[k] = S₂[k]` whenever `k < e`.
  have hS12_eq : ∀ k (hk : k < e),
      S₁[k]'(lt_of_lt_of_le hk hE.1) = S₂[k]'(lt_of_lt_of_le hk hE.2.1) := fun k hk => by
    have := congrArg (fun l => l[k]?) hE.2.2
    rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk,
      List.getElem?_eq_getElem (lt_of_lt_of_le hk hE.1),
      List.getElem?_eq_getElem (lt_of_lt_of_le hk hE.2.1)] at this
    exact Option.some.inj this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `targetPred mode P S₁ = false`, `l₁ < e`.
    intro hf hlt1
    have ht : P.take l₁ = S₂.take l₁ := htake_eq_left l₁ (le_of_lt hlt1) (le_refl l₁)
    have hS1_lt : l₁ < S₁.length := lt_of_lt_of_le hlt1 hE.1
    have hS2_lt : l₁ < S₂.length := lt_of_lt_of_le hlt1 hE.2.1
    by_cases hPlen : l₁ = P.length
    · -- `P <+: S₁`, hence `P <+: S₂` and `mode = true`!
      have hp1 : P <+: S₁ := by
        rw [List.prefix_iff_eq_take, ← hPlen, ← h1.2.2, hPlen, List.take_length]
      have hp2 : P <+: S₂ := by
        rw [List.prefix_iff_eq_take, ← hPlen, ← ht, hPlen, List.take_length]
      have hmode : mode = true := by
        cases mode with
        | false =>
          have := (prefix_iff_targetPred P S₁).mp hp1
          rw [this.1] at hf; cases hf
        | true => rfl
      subst hmode
      exact ⟨((prefix_iff_targetPred P S₂).mp hp2).2,
        lcpLen_eq_of_diff h1.1 (le_of_lt hS2_lt) ht (Or.inl hPlen)⟩
    · -- `l₁ < P.length`, so `S₁[l₁] < P[l₁]` (since `¬ targetPred mode P S₁`).
      have hPlt : l₁ < P.length := by omega
      have hne : P[l₁]'hPlt ≠ S₁[l₁]'hS1_lt := by
        intro heq
        have hsucc : l₁ + 1 ≤ l₁ := (List.le_lcpLen_iff).mpr ⟨by omega, by omega, by
          rw [List.take_succ_eq_append_getElem hPlt, List.take_succ_eq_append_getElem hS1_lt,
            h1.2.2, heq]⟩
        omega
      have hS1_lt_P : S₁[l₁]'hS1_lt < P[l₁]'hPlt := by
        rcases lt_trichotomy (S₁[l₁]'hS1_lt) (P[l₁]'hPlt) with h | h | h
        · exact h
        · exact absurd h.symm hne
        · exfalso
          have hP_lt : P < S₁ := list_lt_of_take_eq_of_getElem_lt h1.2.2 hPlt hS1_lt h
          have hnotp : ¬ (P <+: S₁) := not_prefix_of_getElem_ne hPlt hS1_lt (ne_of_lt h)
          have htrue : targetPred mode P S₁ = true := by
            cases mode <;> simp [targetPred, le_of_lt hP_lt, hnotp]
          rw [htrue] at hf; cases hf
      have hS2_lt_P : S₂[l₁]'hS2_lt < P[l₁]'hPlt := (hS12_eq l₁ hlt1) ▸ hS1_lt_P
      have hS2_lt_P_list : S₂ < P := list_lt_of_take_eq_of_getElem_lt ht.symm hS2_lt hPlt hS2_lt_P
      have hf2 : targetPred mode P S₂ = false := by
        cases mode <;> simp [targetPred, not_le_of_gt hS2_lt_P_list]
      exact ⟨hf2, lcpLen_eq_of_diff h1.1 (le_of_lt hS2_lt) ht
        (Or.inr (Or.inr ⟨hPlt, hS2_lt, ne_of_gt hS2_lt_P⟩))⟩
  · -- (2) `targetPred mode P S₁ = false`, `e < l₁`.
    intro _ hlt2
    obtain ⟨hS2_lt, hcase⟩ := lt_at_lcpLen hlt
    have hS1_lt : e < S₁.length := lt_of_lt_of_le hlt2 h1.2.1
    have hP_lt : e < P.length := lt_of_lt_of_le hlt2 h1.1
    rcases hcase with hlen | ⟨_, _, hchar⟩
    · omega
    · have hP_eq_S1 : P[e]'hP_lt = S₁[e]'hS1_lt := by
        have := congrArg (fun l => l[e]?) h1.2.2
        rw [List.getElem?_take_of_lt hlt2, List.getElem?_take_of_lt hlt2,
          List.getElem?_eq_getElem hP_lt, List.getElem?_eq_getElem hS1_lt] at this
        exact Option.some.inj this
      have ht : P.take e = S₂.take e := htake_eq_left e (le_refl e) (le_of_lt hlt2)
      have hP_lt_S2_char : P[e]'hP_lt < S₂[e]'hS2_lt := hP_eq_S1 ▸ hchar
      have hP_lt_S2 : P < S₂ := list_lt_of_take_eq_of_getElem_lt ht hP_lt hS2_lt hP_lt_S2_char
      have hnotp : ¬ (P <+: S₂) := not_prefix_of_getElem_ne hP_lt hS2_lt (ne_of_lt hP_lt_S2_char)
      have ht2 : targetPred mode P S₂ = true := by
        cases mode <;> simp [targetPred, le_of_lt hP_lt_S2, hnotp]
      exact ⟨ht2, lcpLen_eq_of_diff (le_of_lt hP_lt) (le_of_lt hS2_lt) ht
        (Or.inr (Or.inr ⟨hP_lt, hS2_lt, ne_of_lt hP_lt_S2_char⟩))⟩
  · -- (3) `targetPred mode P S₂ = true`, `l₂ < e`.
    intro ht2 hlt3
    have ht : P.take l₂ = S₁.take l₂ := htake_eq_right l₂ (le_of_lt hlt3) (le_refl l₂)
    have hS1_lt : l₂ < S₁.length := lt_of_lt_of_le hlt3 hE.1
    have hS2_lt : l₂ < S₂.length := lt_of_lt_of_le hlt3 hE.2.1
    by_cases hPlen : l₂ = P.length
    · have hp2 : P <+: S₂ := by
        rw [List.prefix_iff_eq_take, ← hPlen, ← h2.2.2, hPlen, List.take_length]
      have hp1 : P <+: S₁ := by
        rw [List.prefix_iff_eq_take, ← hPlen, ← ht, hPlen, List.take_length]
      have hmode : mode = false := by
        cases mode with
        | false => rfl
        | true =>
          have := ((prefix_iff_targetPred P S₂).mp hp2).2
          rw [this] at ht2; cases ht2
      subst hmode
      exact ⟨((prefix_iff_targetPred P S₁).mp hp1).1,
        lcpLen_eq_of_diff h2.1 (le_of_lt hS1_lt) ht (Or.inl hPlen)⟩
    · have hPlt : l₂ < P.length := by omega
      have hne : P[l₂]'hPlt ≠ S₂[l₂]'hS2_lt := by
        intro heq
        have hsucc : l₂ + 1 ≤ l₂ := (List.le_lcpLen_iff).mpr ⟨by omega, by omega, by
          rw [List.take_succ_eq_append_getElem hPlt, List.take_succ_eq_append_getElem hS2_lt,
            h2.2.2, heq]⟩
        omega
      have hP_lt_S2 : P[l₂]'hPlt < S₂[l₂]'hS2_lt := by
        rcases lt_trichotomy (P[l₂]'hPlt) (S₂[l₂]'hS2_lt) with h | h | h
        · exact h
        · exact absurd h hne
        · exfalso
          have hS2_lt_P : S₂ < P := list_lt_of_take_eq_of_getElem_lt h2.2.2.symm hS2_lt hPlt h
          have hf2 : targetPred mode P S₂ = false := by
            cases mode <;> simp [targetPred, not_le_of_gt hS2_lt_P]
          rw [hf2] at ht2; cases ht2
      have hP_lt_S1_char : P[l₂]'hPlt < S₁[l₂]'hS1_lt := (hS12_eq l₂ hlt3).symm ▸ hP_lt_S2
      have hP_lt_S1 : P < S₁ := list_lt_of_take_eq_of_getElem_lt ht hPlt hS1_lt hP_lt_S1_char
      have hnotp : ¬ (P <+: S₁) := not_prefix_of_getElem_ne hPlt hS1_lt (ne_of_lt hP_lt_S1_char)
      have ht1 : targetPred mode P S₁ = true := by
        cases mode <;> simp [targetPred, le_of_lt hP_lt_S1, hnotp]
      exact ⟨ht1, lcpLen_eq_of_diff h2.1 (le_of_lt hS1_lt) ht
        (Or.inr (Or.inr ⟨hPlt, hS1_lt, ne_of_lt hP_lt_S1_char⟩))⟩
  · -- (4) `targetPred mode P S₂ = true`, `e < l₂`.
    intro _ hlt4
    obtain ⟨hS2_lt, hcase⟩ := lt_at_lcpLen hlt
    have hP_lt : e < P.length := lt_of_lt_of_le hlt4 h2.1
    have ht : P.take e = S₁.take e := htake_eq_right e (le_refl e) (le_of_lt hlt4)
    rcases hcase with hlen | ⟨hS1_lt, _, hchar⟩
    · have hS1_lt_P : S₁ < P := list_lt_of_take_eq_of_length_lt ht.symm hlen.symm hP_lt
      have hf1 : targetPred mode P S₁ = false := by
        cases mode <;> simp [targetPred, not_le_of_gt hS1_lt_P]
      exact ⟨hf1, lcpLen_eq_of_diff (le_of_lt hP_lt) hE.1 ht (Or.inr (Or.inl hlen))⟩
    · have hP_eq_S2 : P[e]'hP_lt = S₂[e]'hS2_lt := by
        have := congrArg (fun l => l[e]?) h2.2.2
        rw [List.getElem?_take_of_lt hlt4, List.getElem?_take_of_lt hlt4,
          List.getElem?_eq_getElem hP_lt, List.getElem?_eq_getElem hS2_lt] at this
        exact Option.some.inj this
      have hS1_lt_P_char : S₁[e]'hS1_lt < P[e]'hP_lt := hP_eq_S2 ▸ hchar
      have hS1_lt_P : S₁ < P := list_lt_of_take_eq_of_getElem_lt ht.symm hS1_lt hP_lt hS1_lt_P_char
      have hf1 : targetPred mode P S₁ = false := by
        cases mode <;> simp [targetPred, not_le_of_gt hS1_lt_P]
      exact ⟨hf1, lcpLen_eq_of_diff (le_of_lt hP_lt) (le_of_lt hS1_lt) ht
        (Or.inr (Or.inr ⟨hP_lt, hS1_lt, ne_of_gt hS1_lt_P_char⟩))⟩
  · -- (5a) `e = l₁ → l₁ ≤ l₂`.
    intro heq
    rw [List.le_lcpLen_iff]
    exact ⟨h1.1, heq ▸ hE.2.1, htake_eq_left l₁ (le_of_eq heq.symm) (le_refl l₁)⟩
  · -- (5b) `e = l₂ → l₂ ≤ l₁`.
    intro heq
    rw [List.le_lcpLen_iff]
    exact ⟨h2.1, heq ▸ hE.1, htake_eq_right l₂ (le_of_eq heq.symm) (le_refl l₂)⟩

/-! ### `O(lcp - start + 1)` Suffix Comparison via `prev(T)` -/

/-- Compare `prevP` against `prev(T[i:])` starting from already-matched prefix length `pos`,
using `O(1)`-time `shiftPrevSym` lookup into `prevT = prev(T)`.
Returns `(lcp, targetPred false, targetPred true)`. -/
def extendLcpM (prevT prevP : Array (PrevSym β)) (i pos : ℕ) :
    CostM (ℕ × Bool × Bool) :=
  if hp : pos < prevP.size then
    if ht : i + pos < prevT.size then
      do
        tick 4
        let cp := prevP[pos]
        let cs := shiftPrevSym pos prevT[i + pos]
        if cp = cs then
          extendLcpM prevT prevP i (pos + 1)
        else if cp < cs then
          pure (pos, true, true)
        else
          pure (pos, false, false)
    else
      tick 1 >>= fun _ => pure (pos, false, false)
  else
    tick 1 >>= fun _ => pure (pos, true, false)
termination_by prevP.size - pos

theorem extendLcpM_spec {T : List (PSym α β)} {prevT prevP : Array (PrevSym β)}
    (hprevT : prevT.toList = prevEncode T) {i : ℕ} (hi : i < T.length) :
    ∀ pos, pos ≤ List.lcpLen prevP.toList (prevEncode (T.drop i)) →
      let res := extendLcpM prevT prevP i pos
      let lcp := List.lcpLen prevP.toList (prevEncode (T.drop i))
      res.val.1 = lcp ∧
      res.val.2.1 = targetPred false prevP.toList (prevEncode (T.drop i)) ∧
      res.val.2.2 = targetPred true prevP.toList (prevEncode (T.drop i)) ∧
      res.cost ≤ 4 * (lcp - pos) + 4 := by
  set S := prevEncode (T.drop i)
  set lcp := List.lcpLen prevP.toList S
  have hSlen : S.length = T.length - i := by rw [length_prevEncode, List.length_drop]
  have hTlen : prevT.size = T.length := by
    rw [← Array.length_toList, hprevT, length_prevEncode]
  intro pos
  induction hd : prevP.size - pos using Nat.strong_induction_on generalizing pos with
  | ind d ih =>
    intro hle
    have hinfo := (List.le_lcpLen_iff (u := prevP.toList) (v := S) (k := pos)).mp hle
    rw [extendLcpM]
    by_cases hp : pos < prevP.size
    · rw [dite_eq_left_of_eq_true (eq_true hp)]
      by_cases ht : i + pos < prevT.size
      · rw [dite_eq_left_of_eq_true (eq_true ht)]
        have hpos_S : pos < S.length := by omega
        have hcs : shiftPrevSym pos prevT[i + pos] = S[pos]'hpos_S := by
          have h1 : prevT[i + pos] =
              (prevEncode T)[i + pos]'(by rw [length_prevEncode]; omega) := by
            have := congrArg (fun l => l[i + pos]?) hprevT
            rw [List.getElem?_eq_getElem (by simpa using ht),
              List.getElem?_eq_getElem (by rw [length_prevEncode]; omega)] at this
            exact Option.some.inj this
          rw [h1]
          exact (prevEncode_drop_getElem T (by omega)).symm
        have hcp : prevP[pos] = prevP.toList[pos]'(by simpa using hp) := rfl
        simp only [CostM.val_bind, CostM.cost_bind, cost_tick]
        by_cases heq : prevP[pos] = shiftPrevSym pos prevT[i + pos]
        · rw [ite_eq_left_iff.mpr (fun h => absurd heq h)]
          have hpos1 : pos + 1 ≤ lcp := by
            rw [List.le_lcpLen_iff]
            refine ⟨by simp; omega, by omega, ?_⟩
            rw [List.take_succ_eq_append_getElem (by simpa using hp),
              List.take_succ_eq_append_getElem hpos_S, hinfo.2.2, ← hcp, ← hcs, heq]
          have hrec := ih (prevP.size - (pos + 1)) (by omega) (pos + 1) rfl hpos1
          exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, by have := hrec.2.2.2; omega⟩
        · rw [ite_eq_right_iff.mpr (fun h => absurd h heq)]
          have hne : prevP.toList[pos]'(by simpa using hp) ≠ S[pos]'hpos_S := by
            rwa [← hcp, ← hcs]
          have hlcp_eq : lcp = pos := lcpLen_eq_of_diff hinfo.1 hinfo.2.1 hinfo.2.2
            (Or.inr (Or.inr ⟨by simpa using hp, hpos_S, hne⟩))
          by_cases hlt_c : prevP[pos] < shiftPrevSym pos prevT[i + pos]
          · rw [ite_eq_left_iff.mpr (fun h => absurd hlt_c h)]
            have hlt_list : prevP.toList < S :=
              list_lt_of_take_eq_of_getElem_lt hinfo.2.2 (by simpa using hp) hpos_S
                (by rwa [← hcp, ← hcs])
            have hnotp : ¬ (prevP.toList <+: S) :=
              not_prefix_of_getElem_ne (by simpa using hp) hpos_S hne
            refine ⟨hlcp_eq.symm, ?_, ?_, by simp⟩
            · simp [targetPred, le_of_lt hlt_list]
            · simp [targetPred, le_of_lt hlt_list, hnotp]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt_c)]
            have hgt_c : S[pos]'hpos_S < prevP.toList[pos]'(by simpa using hp) := by
              rw [← hcp, ← hcs]
              exact lt_of_le_of_ne (not_lt.mp hlt_c) (Ne.symm heq)
            have hS_lt : S < prevP.toList :=
              list_lt_of_take_eq_of_getElem_lt hinfo.2.2.symm hpos_S (by simpa using hp) hgt_c
            refine ⟨hlcp_eq.symm, ?_, ?_, by simp⟩
            · simp [targetPred, not_le_of_gt hS_lt]
            · simp [targetPred, not_le_of_gt hS_lt]
      · rw [dite_eq_right_of_eq_false (eq_false ht)]
        have hpos_S : pos = S.length := by omega
        have hlcp_eq : lcp = pos :=
          lcpLen_eq_of_diff hinfo.1 hinfo.2.1 hinfo.2.2 (Or.inr (Or.inl hpos_S))
        have hS_lt : S < prevP.toList :=
          list_lt_of_take_eq_of_length_lt hinfo.2.2.symm hpos_S.symm (by simpa using hp)
        refine ⟨hlcp_eq.symm, ?_, ?_, by simp⟩
        · simp [targetPred, not_le_of_gt hS_lt]
        · simp [targetPred, not_le_of_gt hS_lt]
    · rw [dite_eq_right_of_eq_false (eq_false hp)]
      have hpos_P : pos = prevP.toList.length := by simp at hinfo ⊢; omega
      have hlcp_eq : lcp = pos :=
        lcpLen_eq_of_diff hinfo.1 hinfo.2.1 hinfo.2.2 (Or.inl hpos_P)
      have hpref : prevP.toList <+: S := by
        rw [List.prefix_iff_eq_take, ← hpos_P, ← hinfo.2.2, hpos_P, List.take_length]
      have htp := (prefix_iff_targetPred prevP.toList S).mp hpref
      exact ⟨hlcp_eq.symm, htp.1.symm, htp.2.symm, by simp⟩

/-- Helper: range-minimum LCP identity in endpoint form `a < b < p.length`. -/
private theorem lcpLen_psa_eq_rangeMin_lt {T : List (PSym α β)} {p : List ℕ} (hp : IsPSA T p)
    {a b : ℕ} (hab : a < b) (hb : b < p.length) :
    List.lcpLen (prevEncode (T.drop (p[a]'(lt_trans hab hb)))) (prevEncode (T.drop (p[b]'hb))) =
      rangeMin (fun r => (plcp T p)[r]!) (a + 1) (b - a - 1) := by
  have h := lcpLen_psa_eq_rangeMin hp (a := a) (k := b - a - 1) (by omega)
  have heq : a + (b - a - 1) + 1 = b := by omega
  simpa [heq] using h

/-! ### Manber–Myers Descent and Horizontal Scan over `LcpSegTree` -/

/-- Descend a single dyadic node `(idx, lo, hi, h)` where `targetPred mode P (suf lo) = false`
and `targetPred mode P (suf hi) = true`, returning the unique transition index `r ∈ (lo, hi]`
with `targetPred mode P (suf (r - 1)) = false` and `targetPred mode P (suf r) = true`. -/
def segDescendM (mode : Bool) (prevT prevP : Array (PrevSym β)) (psaArr : Array ℕ)
    (st : LcpSegTree) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → CostM ℕ
  | _, _, hi, 0, _, _ => tick 1 >>= fun _ => pure hi
  | idx, lo, hi, h + 1, lLcp, rLcp => do
    let mid := lo + 2 ^ h
    if rLcp ≤ lLcp then
      let e ← arrRead st.nodes (2 * idx)
      tick 2
      if lLcp < e then
        segDescendM mode prevT prevP psaArr st (2 * idx + 1) mid hi h lLcp rLcp
      else if e < lLcp then
        segDescendM mode prevT prevP psaArr st (2 * idx) lo mid h lLcp e
      else
        let posMid ← arrRead psaArr mid
        let (newLcp, isLe, isGt) ← extendLcpM prevT prevP posMid lLcp
        let b := if mode then isGt else isLe
        if b then
          segDescendM mode prevT prevP psaArr st (2 * idx) lo mid h lLcp newLcp
        else
          segDescendM mode prevT prevP psaArr st (2 * idx + 1) mid hi h newLcp rLcp
    else
      let e ← arrRead st.nodes (2 * idx + 1)
      tick 2
      if rLcp < e then
        segDescendM mode prevT prevP psaArr st (2 * idx) lo mid h lLcp rLcp
      else if e < rLcp then
        segDescendM mode prevT prevP psaArr st (2 * idx + 1) mid hi h e rLcp
      else
        let posMid ← arrRead psaArr mid
        let (newLcp, isLe, isGt) ← extendLcpM prevT prevP posMid rLcp
        let b := if mode then isGt else isLe
        if b then
          segDescendM mode prevT prevP psaArr st (2 * idx) lo mid h lLcp newLcp
        else
          segDescendM mode prevT prevP psaArr st (2 * idx + 1) mid hi h newLcp rLcp

/-- Specification and telescoping cost bound of `segDescendM`. -/
private theorem segDescendM_spec {T : List (PSym α β)} (mode : Bool)
    {prevT prevP : Array (PrevSym β)} {psaArr : Array ℕ} {st : LcpSegTree}
    (hprevT : prevT.toList = prevEncode T) (hpsa : IsPSA T psaArr.toList)
    (hst : st.ValidFor (plcp T psaArr.toList)) :
    ∀ (h idx lo hi lLcp rLcp : ℕ),
      IsDyadicNode st.base idx lo hi h →
      hi < T.length →
      targetPred mode prevP.toList (prevEncode (T.drop psaArr[lo]!)) = false →
      targetPred mode prevP.toList (prevEncode (T.drop psaArr[hi]!)) = true →
      lLcp = List.lcpLen prevP.toList (prevEncode (T.drop psaArr[lo]!)) →
      rLcp = List.lcpLen prevP.toList (prevEncode (T.drop psaArr[hi]!)) →
      let res := segDescendM mode prevT prevP psaArr st idx lo hi h lLcp rLcp
      lo < res.val ∧ res.val ≤ hi ∧
      targetPred mode prevP.toList (prevEncode (T.drop psaArr[res.val - 1]!)) = false ∧
      targetPred mode prevP.toList (prevEncode (T.drop psaArr[res.val]!)) = true ∧
      res.cost ≤ 4 * (prevP.size - max lLcp rLcp) + 10 * h + 1 := by
  have hplen : psaArr.size = T.length := by rw [← Array.length_toList, hpsa.length_eq]
  have hstlen : st.len = T.length := by rw [hst.len_eq, length_plcp, hpsa.length_eq]
  intro h
  induction h with
  | zero =>
    intro idx lo hi lLcp rLcp hd _ hlo hhi _ _
    have hhi_eq : hi = lo + 1 := by
      have := hd.2.2.1; simp only [pow_zero] at this; omega
    simp only [segDescendM, CostM.val_bind, CostM.cost_bind, cost_tick,
      CostM.val_pure, CostM.cost_pure]
    exact ⟨by omega, le_refl _, by simpa [hhi_eq] using hlo, hhi, by omega⟩
  | succ h ih =>
    intro idx lo hi lLcp rLcp hd hhi_lt hlo_f hhi_t hl_eq hr_eq
    have hl_le_m : lLcp ≤ prevP.size := by
      rw [hl_eq]; simpa using List.lcpLen_le_length_left prevP.toList _
    have hr_le_m : rLcp ≤ prevP.size := by
      rw [hr_eq]; simpa using List.lcpLen_le_length_left prevP.toList _
    set mid := lo + 2 ^ h
    have hpow_pos : 0 < 2 ^ h := Nat.two_pow_pos h
    have hlo_lt_mid : lo < mid := by omega
    have hmid_lt_hi : mid < hi := by
      have := hd.2.2.1; rw [pow_succ'] at this; omega
    have hlo_lt : lo < psaArr.toList.length := by rw [hpsa.length_eq]; omega
    have hmid_lt : mid < psaArr.toList.length := by rw [hpsa.length_eq]; omega
    have hhi_lt' : hi < psaArr.toList.length := by rw [hpsa.length_eq]; omega
    have hlo_pos : psaArr[lo]! = psaArr.toList[lo]'hlo_lt := by
      rw [getElem!_pos psaArr lo (by simpa using hlo_lt)]; rfl
    have hmid_pos : psaArr[mid]! = psaArr.toList[mid]'hmid_lt := by
      rw [getElem!_pos psaArr mid (by simpa using hmid_lt)]; rfl
    have hhi_pos : psaArr[hi]! = psaArr.toList[hi]'hhi_lt' := by
      rw [getElem!_pos psaArr hi (by simpa using hhi_lt')]; rfl
    have hSlo_lt_Smid : prevEncode (T.drop psaArr[lo]!) < prevEncode (T.drop psaArr[mid]!) := by
      rw [hlo_pos, hmid_pos]; exact hpsa.prev_lt_prev hlo_lt_mid hmid_lt
    have hSmid_lt_Shi : prevEncode (T.drop psaArr[mid]!) < prevEncode (T.drop psaArr[hi]!) := by
      rw [hmid_pos, hhi_pos]; exact hpsa.prev_lt_prev hmid_lt_hi hhi_lt'
    have hLeft_val : st.nodes[2 * idx]! =
        List.lcpLen (prevEncode (T.drop psaArr[lo]!)) (prevEncode (T.drop psaArr[mid]!)) := by
      rw [hst.node_val_eq_rangeMin hd.left_child (by omega), hlo_pos, hmid_pos]
      exact (lcpLen_psa_eq_rangeMin_lt hpsa hlo_lt_mid hmid_lt).symm
    have hRight_val : st.nodes[2 * idx + 1]! =
        List.lcpLen (prevEncode (T.drop psaArr[mid]!)) (prevEncode (T.drop psaArr[hi]!)) := by
      rw [hst.node_val_eq_rangeMin hd.right_child (by omega), hmid_pos, hhi_pos]
      exact (lcpLen_psa_eq_rangeMin_lt hpsa hmid_lt_hi hhi_lt').symm
    rw [segDescendM]
    have hmid_def : lo + 2 ^ h = mid := rfl
    simp only [hmid_def]
    by_cases hlr : rLcp ≤ lLcp
    · simp only [hlr, ↓reduceIte, CostM.val_bind, CostM.cost_bind, cost_arrRead, cost_tick]
      rw [val_arrRead]
      set e := st.nodes[2 * idx]!
      have htri := targetPred_lcp_step mode prevP.toList hSlo_lt_Smid
      by_cases h1 : lLcp < e
      · simp only [h1, ↓reduceIte]
        have ⟨hmid_f, hmid_lcp⟩ := htri.1 hlo_f (by rwa [← hl_eq, ← hLeft_val])
        have hrec := ih (2 * idx + 1) mid hi lLcp rLcp hd.right_child hhi_lt
          hmid_f hhi_t (by rw [hmid_lcp, ← hl_eq]) hr_eq
        exact ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, by have := hrec.2.2.2.2; omega⟩
      · simp only [h1, ↓reduceIte]
        by_cases h2 : e < lLcp
        · simp only [h2, ↓reduceIte]
          have ⟨hmid_t, hmid_lcp⟩ := htri.2.1 hlo_f (by rwa [← hl_eq, ← hLeft_val])
          have hrec := ih (2 * idx) lo mid lLcp e hd.left_child (by omega)
            hlo_f hmid_t hl_eq (by rw [hmid_lcp, ← hLeft_val])
          have hmax_eq : max lLcp e = max lLcp rLcp := by omega
          exact ⟨hrec.1, by omega, hrec.2.2.1, hrec.2.2.2.1, by have := hrec.2.2.2.2; omega⟩
        · simp only [h2, ↓reduceIte, CostM.val_bind, CostM.cost_bind, cost_arrRead]
          rw [val_arrRead]
          have he_eq : e = lLcp := by omega
          have hle_mid : lLcp ≤ List.lcpLen prevP.toList (prevEncode (T.drop psaArr[mid]!)) := by
            have := htri.2.2.2.2.1 (by rw [← hLeft_val, ← hl_eq]; exact he_eq)
            rwa [← hl_eq] at this
          have hmid_T : psaArr[mid]! < T.length := by
            rw [hmid_pos]; exact hpsa.getElem_lt hmid_lt
          have hext := extendLcpM_spec (prevP := prevP) hprevT hmid_T lLcp hle_mid
          set ext := extendLcpM prevT prevP psaArr[mid]! lLcp
          have hb_eq : (if mode then ext.val.2.2 else ext.val.2.1) =
              targetPred mode prevP.toList (prevEncode (T.drop psaArr[mid]!)) := by
            cases mode <;> simp [hext.2.1, hext.2.2.1]
          have hnew_ge : lLcp ≤ ext.val.1 := by rw [hext.1]; exact hle_mid
          have hnew_le_m : ext.val.1 ≤ prevP.size := by
            rw [hext.1]; simpa using List.lcpLen_le_length_left prevP.toList _
          by_cases hbm : (if mode then ext.val.2.2 else ext.val.2.1) = true
          · simp only [hbm, ↓reduceIte]
            have hrec := ih (2 * idx) lo mid lLcp ext.val.1 hd.left_child (by omega)
              hlo_f (hb_eq ▸ hbm) hl_eq hext.1
            have hc_ext := hext.2.2.2
            have hc_rec := hrec.2.2.2.2
            have hmax1 : max lLcp rLcp = lLcp := by omega
            have hmax2 : max lLcp ext.val.1 = ext.val.1 := by omega
            exact ⟨hrec.1, by omega, hrec.2.2.1, hrec.2.2.2.1, by omega⟩
          · have hbm_f : (if mode then ext.val.2.2 else ext.val.2.1) = false :=
              Bool.eq_false_iff.mpr hbm
            simp only [hbm_f, Bool.false_eq_true, ↓reduceIte]
            have hbf : targetPred mode prevP.toList (prevEncode (T.drop psaArr[mid]!)) = false :=
              hb_eq ▸ hbm_f
            have hrec := ih (2 * idx + 1) mid hi ext.val.1 rLcp hd.right_child hhi_lt
              hbf hhi_t hext.1 hr_eq
            have hc_ext := hext.2.2.2
            have hc_rec := hrec.2.2.2.2
            have hmax1 : max lLcp rLcp = lLcp := by omega
            have hmax2 : max ext.val.1 rLcp = ext.val.1 := by omega
            exact ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, by omega⟩
    · simp only [hlr, ↓reduceIte, CostM.val_bind, CostM.cost_bind, cost_arrRead, cost_tick]
      rw [val_arrRead]
      set e := st.nodes[2 * idx + 1]!
      have htri := targetPred_lcp_step mode prevP.toList hSmid_lt_Shi
      by_cases h1 : rLcp < e
      · simp only [h1, ↓reduceIte]
        have ⟨hmid_t, hmid_lcp⟩ := htri.2.2.1 hhi_t (by rwa [← hr_eq, ← hRight_val])
        have hrec := ih (2 * idx) lo mid lLcp rLcp hd.left_child (by omega)
          hlo_f hmid_t hl_eq (by rw [hmid_lcp, ← hr_eq])
        exact ⟨hrec.1, by omega, hrec.2.2.1, hrec.2.2.2.1, by have := hrec.2.2.2.2; omega⟩
      · simp only [h1, ↓reduceIte]
        by_cases h2 : e < rLcp
        · simp only [h2, ↓reduceIte]
          have ⟨hmid_f, hmid_lcp⟩ := htri.2.2.2.1 hhi_t (by rwa [← hr_eq, ← hRight_val])
          have hrec := ih (2 * idx + 1) mid hi e rLcp hd.right_child hhi_lt
            hmid_f hhi_t (by rw [hmid_lcp, ← hRight_val]) hr_eq
          have hmax_eq : max e rLcp = max lLcp rLcp := by omega
          exact ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, by have := hrec.2.2.2.2; omega⟩
        · simp only [h2, ↓reduceIte, CostM.val_bind, CostM.cost_bind, cost_arrRead]
          rw [val_arrRead]
          have he_eq : e = rLcp := by omega
          have hle_mid : rLcp ≤ List.lcpLen prevP.toList (prevEncode (T.drop psaArr[mid]!)) := by
            have := htri.2.2.2.2.2 (by rw [← hRight_val, ← hr_eq]; exact he_eq)
            rwa [← hr_eq] at this
          have hmid_T : psaArr[mid]! < T.length := by
            rw [hmid_pos]; exact hpsa.getElem_lt hmid_lt
          have hext := extendLcpM_spec (prevP := prevP) hprevT hmid_T rLcp hle_mid
          set ext := extendLcpM prevT prevP psaArr[mid]! rLcp
          have hb_eq : (if mode then ext.val.2.2 else ext.val.2.1) =
              targetPred mode prevP.toList (prevEncode (T.drop psaArr[mid]!)) := by
            cases mode <;> simp [hext.2.1, hext.2.2.1]
          have hnew_ge : rLcp ≤ ext.val.1 := by rw [hext.1]; exact hle_mid
          have hnew_le_m : ext.val.1 ≤ prevP.size := by
            rw [hext.1]; simpa using List.lcpLen_le_length_left prevP.toList _
          by_cases hbm : (if mode then ext.val.2.2 else ext.val.2.1) = true
          · simp only [hbm, ↓reduceIte]
            have hrec := ih (2 * idx) lo mid lLcp ext.val.1 hd.left_child (by omega)
              hlo_f (hb_eq ▸ hbm) hl_eq hext.1
            have hc_ext := hext.2.2.2
            have hc_rec := hrec.2.2.2.2
            have hmax1 : max lLcp rLcp = rLcp := by omega
            have hmax2 : max lLcp ext.val.1 = ext.val.1 := by omega
            exact ⟨hrec.1, by omega, hrec.2.2.1, hrec.2.2.2.1, by omega⟩
          · have hbm_f : (if mode then ext.val.2.2 else ext.val.2.1) = false :=
              Bool.eq_false_iff.mpr hbm
            simp only [hbm_f, Bool.false_eq_true, ↓reduceIte]
            have hbf : targetPred mode prevP.toList (prevEncode (T.drop psaArr[mid]!)) = false :=
              hb_eq ▸ hbm_f
            have hrec := ih (2 * idx + 1) mid hi ext.val.1 rLcp hd.right_child hhi_lt
              hbf hhi_t hext.1 hr_eq
            have hc_ext := hext.2.2.2
            have hc_rec := hrec.2.2.2.2
            have hmax1 : max lLcp rLcp = rLcp := by omega
            have hmax2 : max ext.val.1 rLcp = ext.val.1 := by omega
            exact ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, by omega⟩

/-- Scan a left-to-right contiguous list of dyadic nodes covering `[cur, hiBound)` with
`targetPred mode P (suf cur) = false`, either skipping ahead or descending into the unique
transition node. Returns `hiBound + 1` if every suffix in `[cur, hiBound]` has `targetPred = false`.
-/
def segScanNodesM (mode : Bool) (prevT prevP : Array (PrevSym β)) (psaArr : Array ℕ)
    (st : LcpSegTree) (hiBound : ℕ) :
    List (ℕ × ℕ × ℕ × ℕ) → ℕ → CostM ℕ
  | [], _ => tick 1 >>= fun _ => pure (hiBound + 1)
  | (idx, L, R, h) :: rest, curLcp => do
    let e ← arrRead st.nodes idx
    tick 2
    if curLcp < e then
      segScanNodesM mode prevT prevP psaArr st hiBound rest curLcp
    else if e < curLcp then
      segDescendM mode prevT prevP psaArr st idx L R h curLcp e
    else
      let posR ← arrRead psaArr R
      let (newLcp, isLe, isGt) ← extendLcpM prevT prevP posR curLcp
      let b := if mode then isGt else isLe
      if b then
        segDescendM mode prevT prevP psaArr st idx L R h curLcp newLcp
      else
        segScanNodesM mode prevT prevP psaArr st hiBound rest newLcp

private theorem segScanNodesM_spec {T : List (PSym α β)} (mode : Bool)
    {prevT prevP : Array (PrevSym β)} {psaArr : Array ℕ} {st : LcpSegTree}
    (hprevT : prevT.toList = prevEncode T) (hpsa : IsPSA T psaArr.toList)
    (hst : st.ValidFor (plcp T psaArr.toList)) (hiBound H : ℕ) (hhiB : hiBound < T.length) :
    ∀ (ns : List (ℕ × ℕ × ℕ × ℕ)) (cur curLcp : ℕ),
      (∀ t ∈ ns, IsDyadicNode st.base t.1 t.2.1 t.2.2.1 t.2.2.2 ∧
        t.2.2.1 ≤ hiBound ∧ t.2.2.2 ≤ H) →
      (cur < hiBound → ns ≠ [] ∧
        ns.head?.map (fun t => t.2.1) = some cur ∧
        ns.getLast?.map (fun t => t.2.2.1) = some hiBound ∧
        ns.IsChain (fun x y => x.2.2.1 = y.2.1)) →
      (cur = hiBound → ns = []) →
      cur ≤ hiBound →
      targetPred mode prevP.toList (prevEncode (T.drop psaArr[cur]!)) = false →
      curLcp = List.lcpLen prevP.toList (prevEncode (T.drop psaArr[cur]!)) →
      let res := segScanNodesM mode prevT prevP psaArr st hiBound ns curLcp
      cur < res.val ∧ res.val ≤ hiBound + 1 ∧
      (∀ r, cur ≤ r → r < res.val →
        targetPred mode prevP.toList (prevEncode (T.drop psaArr[r]!)) = false) ∧
      (res.val ≤ hiBound →
        targetPred mode prevP.toList (prevEncode (T.drop psaArr[res.val]!)) = true) ∧
      res.cost ≤ 4 * (prevP.size - curLcp) + 10 * ns.length + 10 * H + 10 := by
  have hstlen : st.len = T.length := by rw [hst.len_eq, length_plcp, hpsa.length_eq]
  intro ns
  induction ns with
  | nil =>
    intro cur curLcp _ hcov _ hle hcur_f _
    have hcur_eq : cur = hiBound := by
      by_contra hne
      exact (hcov (by omega)).1 rfl
    subst hcur_eq
    simp only [segScanNodesM, CostM.val_bind, CostM.cost_bind, cost_tick,
      CostM.val_pure, CostM.cost_pure]
    refine ⟨Nat.lt_succ_self _, le_refl _, fun r hr1 hr2 => ?_, fun h => by omega, by omega⟩
    have : r = cur := by omega
    subst this; exact hcur_f
  | cons nd rest ih =>
    rcases nd with ⟨idx, L, R, h⟩
    intro cur curLcp hall hcov hnil hle hcur_f hlcp_eq
    have hcur_lt : cur < hiBound := by
      by_contra hge
      have := hnil (by omega); cases this
    obtain ⟨_, hhead, hlast, hch⟩ := hcov hcur_lt
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead
    subst hhead
    obtain ⟨hd, hR_le, hh_le⟩ := hall (idx, L, R, h) List.mem_cons_self
    dsimp only at hd hR_le hh_le
    have hL_lt_R : L < R := hd.2.2.2.1
    have hL_lt : L < psaArr.toList.length := by rw [hpsa.length_eq]; omega
    have hR_lt : R < psaArr.toList.length := by rw [hpsa.length_eq]; omega
    have hL_pos : psaArr[L]! = psaArr.toList[L]'hL_lt := by
      rw [getElem!_pos psaArr L (by simpa using hL_lt)]; rfl
    have hR_pos : psaArr[R]! = psaArr.toList[R]'hR_lt := by
      rw [getElem!_pos psaArr R (by simpa using hR_lt)]; rfl
    have hSL_lt_SR : prevEncode (T.drop psaArr[L]!) < prevEncode (T.drop psaArr[R]!) := by
      rw [hL_pos, hR_pos]; exact hpsa.prev_lt_prev hL_lt_R hR_lt
    have hnode_val : st.nodes[idx]! =
        List.lcpLen (prevEncode (T.drop psaArr[L]!)) (prevEncode (T.drop psaArr[R]!)) := by
      rw [hst.node_val_eq_rangeMin hd (by omega), hL_pos, hR_pos]
      exact (lcpLen_psa_eq_rangeMin_lt hpsa hL_lt_R hR_lt).symm
    have hrest_all : ∀ t ∈ rest, IsDyadicNode st.base t.1 t.2.1 t.2.2.1 t.2.2.2 ∧
        t.2.2.1 ≤ hiBound ∧ t.2.2.2 ≤ H := fun t ht => hall t (List.mem_cons_of_mem _ ht)
    have hrest_cov : R < hiBound → rest ≠ [] ∧
        rest.head?.map (fun t => t.2.1) = some R ∧
        rest.getLast?.map (fun t => t.2.2.1) = some hiBound ∧
        rest.IsChain (fun x y => x.2.2.1 = y.2.1) := by
      intro hRlt
      cases hrr : rest with
      | nil =>
        rw [hrr] at hlast
        simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hlast
        omega
      | cons y ys =>
        rw [hrr] at hlast hch
        obtain ⟨hlink, hch'⟩ := List.isChain_cons_cons.mp hch
        refine ⟨by simp, by simpa using hlink.symm,
          by simpa [List.getLast?_cons_cons] using hlast, hch'⟩
    have hrest_nil : R = hiBound → rest = [] := by
      intro hReq
      cases hrr : rest with
      | nil => rfl
      | cons y ys =>
        rw [hrr] at hch
        obtain ⟨hlink, _⟩ := List.isChain_cons_cons.mp hch
        dsimp only at hlink
        obtain ⟨hdy, hy_le, _⟩ := hrest_all y (by rw [hrr]; exact List.mem_cons_self)
        have := hdy.2.2.2.1
        omega
    -- Monotonicity of `targetPred` yields `= false` on `[L, b]` from `targetPred ... b = false`.
    have hmono_false : ∀ b, b < T.length →
        targetPred mode prevP.toList (prevEncode (T.drop psaArr[b]!)) = false →
        ∀ r, L ≤ r → r ≤ b →
          targetPred mode prevP.toList (prevEncode (T.drop psaArr[r]!)) = false := by
      intro b hb hbf r hr1 hr2
      by_contra hne
      have hrt : targetPred mode prevP.toList (prevEncode (T.drop psaArr[r]!)) = true := by
        cases h' : targetPred mode prevP.toList (prevEncode (T.drop psaArr[r]!)) <;> simp_all
      have hr_lt : r < psaArr.toList.length := by rw [hpsa.length_eq]; omega
      have hb_lt : b < psaArr.toList.length := by rw [hpsa.length_eq]; omega
      have hle_rb : prevEncode (T.drop psaArr[r]!) ≤ prevEncode (T.drop psaArr[b]!) := by
        rw [getElem!_pos psaArr r (by simpa using hr_lt),
          getElem!_pos psaArr b (by simpa using hb_lt)]
        exact hpsa.prev_le_prev hr2 hb_lt
      have := targetPred_mono mode prevP.toList hle_rb hrt
      rw [this] at hbf; cases hbf
    have hlcp_le_m : curLcp ≤ prevP.size := by
      rw [hlcp_eq]; simpa using List.lcpLen_le_length_left prevP.toList _
    have htri := targetPred_lcp_step mode prevP.toList hSL_lt_SR
    rw [segScanNodesM]
    simp only [CostM.val_bind, CostM.cost_bind, cost_arrRead, cost_tick]
    rw [val_arrRead]
    set e := st.nodes[idx]!
    by_cases h1 : curLcp < e
    · simp only [h1, ↓reduceIte]
      have ⟨hRf, hRlcp⟩ := htri.1 hcur_f (by rwa [← hlcp_eq, ← hnode_val])
      have hrec := ih R curLcp hrest_all hrest_cov hrest_nil hR_le hRf (by rw [hRlcp, ← hlcp_eq])
      refine ⟨by omega, hrec.2.1, fun r hr1 hr2 => ?_, hrec.2.2.2.1, ?_⟩
      · by_cases hltR : r ≤ R
        · exact hmono_false R (by omega) hRf r hr1 hltR
        · exact hrec.2.2.1 r (by omega) hr2
      · have := hrec.2.2.2.2; simp only [List.length_cons]; omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : e < curLcp
      · simp only [h2, ↓reduceIte]
        have ⟨hRt, hRlcp⟩ := htri.2.1 hcur_f (by rwa [← hlcp_eq, ← hnode_val])
        have hdesc := segDescendM_spec mode hprevT hpsa hst h idx L R curLcp e hd (by omega)
          hcur_f hRt hlcp_eq (by rw [hRlcp, ← hnode_val])
        have hmax_eq : max curLcp e = curLcp := by omega
        refine ⟨hdesc.1, by omega, fun r hr1 hr2 => ?_, fun _ => hdesc.2.2.2.1, ?_⟩
        · exact hmono_false ((segDescendM mode prevT prevP psaArr st idx L R h curLcp e).val - 1)
            (by omega) hdesc.2.2.1 r hr1 (by omega)
        · have := hdesc.2.2.2.2; simp only [List.length_cons]; omega
      · simp only [h2, ↓reduceIte, CostM.val_bind, CostM.cost_bind, cost_arrRead]
        rw [val_arrRead]
        have he_eq : e = curLcp := by omega
        have hle_R : curLcp ≤ List.lcpLen prevP.toList (prevEncode (T.drop psaArr[R]!)) := by
          have := htri.2.2.2.2.1 (by rw [← hnode_val, ← hlcp_eq]; exact he_eq)
          rwa [← hlcp_eq] at this
        have hR_T : psaArr[R]! < T.length := by rw [hR_pos]; exact hpsa.getElem_lt hR_lt
        have hext := extendLcpM_spec (prevP := prevP) hprevT hR_T curLcp hle_R
        set ext := extendLcpM prevT prevP psaArr[R]! curLcp
        have hb_eq : (if mode then ext.val.2.2 else ext.val.2.1) =
            targetPred mode prevP.toList (prevEncode (T.drop psaArr[R]!)) := by
          cases mode <;> simp [hext.2.1, hext.2.2.1]
        have hnew_ge : curLcp ≤ ext.val.1 := by rw [hext.1]; exact hle_R
        have hnew_le_m : ext.val.1 ≤ prevP.size := by
          rw [hext.1]; simpa using List.lcpLen_le_length_left prevP.toList _
        by_cases hbm : (if mode then ext.val.2.2 else ext.val.2.1) = true
        · simp only [hbm, ↓reduceIte]
          have hdesc := segDescendM_spec mode hprevT hpsa hst h idx L R curLcp ext.val.1 hd
            (by omega) hcur_f (hb_eq ▸ hbm) hlcp_eq hext.1
          have hmax_eq : max curLcp ext.val.1 = ext.val.1 := by omega
          refine ⟨hdesc.1, by omega, fun r hr1 hr2 => ?_, fun _ => hdesc.2.2.2.1, ?_⟩
          · exact hmono_false _ (by omega) hdesc.2.2.1 r hr1 (by omega)
          · have hc1 := hext.2.2.2; have hc2 := hdesc.2.2.2.2
            simp only [List.length_cons]; omega
        · have hbm_f : (if mode then ext.val.2.2 else ext.val.2.1) = false :=
            Bool.eq_false_iff.mpr hbm
          simp only [hbm_f, Bool.false_eq_true, ↓reduceIte]
          have hRf : targetPred mode prevP.toList (prevEncode (T.drop psaArr[R]!)) = false :=
            hb_eq ▸ hbm_f
          have hrec := ih R ext.val.1 hrest_all hrest_cov hrest_nil hR_le hRf hext.1
          refine ⟨by omega, hrec.2.1, fun r hr1 hr2 => ?_, hrec.2.2.2.1, ?_⟩
          · by_cases hltR : r ≤ R
            · exact hmono_false R (by omega) hRf r hr1 hltR
            · exact hrec.2.2.1 r (by omega) hr2
          · have hc1 := hext.2.2.2; have hc2 := hrec.2.2.2.2
            simp only [List.length_cons]; omega

/-- Locate the first index `r ∈ [j, k]` where `targetPred mode prevP (suf r) = true` (or `k` if
none exists in `[j, k)`), in `O(m + log(k - j + 1))` RAM steps. -/
def segLowerBoundM (mode : Bool) (prevT prevP : Array (PrevSym β)) (psaArr : Array ℕ)
    (st : LcpSegTree) (j k : ℕ) : CostM ℕ :=
  if j < k then
    do
      let posJ ← arrRead psaArr j
      let (l0, isLe, isGt) ← extendLcpM prevT prevP posJ 0
      let b0 := if mode then isGt else isLe
      if b0 then
        pure j
      else if j + 1 = k then
        tick 1 >>= fun _ => pure k
      else
        let nodes ← decomposeRangeM st.base j (k - 1)
        segScanNodesM mode prevT prevP psaArr st (k - 1) nodes l0
  else
    tick 1 >>= fun _ => pure j

theorem segLowerBoundM_spec {T : List (PSym α β)} (mode : Bool)
    {prevT prevP : Array (PrevSym β)} {psaArr : Array ℕ} {st : LcpSegTree}
    (hprevT : prevT.toList = prevEncode T) (hpsa : IsPSA T psaArr.toList)
    (hst : st.ValidFor (plcp T psaArr.toList)) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ T.length) :
    let res := segLowerBoundM mode prevT prevP psaArr st j k
    j ≤ res.val ∧ res.val ≤ k ∧
    (∀ r, j ≤ r → r < res.val →
      targetPred mode prevP.toList (prevEncode (T.drop psaArr[r]!)) = false) ∧
    (∀ r, res.val ≤ r → r < k →
      targetPred mode prevP.toList (prevEncode (T.drop psaArr[r]!)) = true) ∧
    res.cost ≤ 4 * prevP.size + 34 * (Nat.log 2 (k - j) + 1) + 18 := by
  have hstlen : st.len = T.length := by rw [hst.len_eq, length_plcp, hpsa.length_eq]
  have hbase_pos : 0 < st.base := hst.base_eq ▸ pow2Ceil_pos st.len
  have hk_base : k ≤ st.base := by
    have := lt_pow2Ceil st.len; rw [← hst.base_eq] at this; omega
  rw [segLowerBoundM]
  by_cases hlt : j < k
  · simp only [hlt, ↓reduceIte, CostM.val_bind, CostM.cost_bind, val_arrRead, cost_arrRead]
    have hj_lt : j < psaArr.toList.length := by rw [hpsa.length_eq]; omega
    have hj_pos : psaArr[j]! = psaArr.toList[j]'hj_lt := by
      rw [getElem!_pos psaArr j (by simpa using hj_lt)]; rfl
    have hj_T : psaArr[j]! < T.length := by rw [hj_pos]; exact hpsa.getElem_lt hj_lt
    have hext := extendLcpM_spec (prevP := prevP) hprevT hj_T 0 (Nat.zero_le _)
    set ext := extendLcpM prevT prevP psaArr[j]! 0
    have hb0 : (if mode then ext.val.2.2 else ext.val.2.1) =
        targetPred mode prevP.toList (prevEncode (T.drop psaArr[j]!)) := by
      cases mode <;> simp [hext.2.1, hext.2.2.1]
    have hl0_le : ext.val.1 ≤ prevP.size := by
      rw [hext.1]; simpa using List.lcpLen_le_length_left prevP.toList _
    by_cases hb : (if mode then ext.val.2.2 else ext.val.2.1) = true
    · simp only [hb, ↓reduceIte, CostM.val_pure, CostM.cost_pure]
      have hjt : targetPred mode prevP.toList (prevEncode (T.drop psaArr[j]!)) = true := hb0 ▸ hb
      refine ⟨le_refl _, le_of_lt hlt, fun r hr1 hr2 => by omega, fun r hr1 hr2 => ?_, ?_⟩
      · have hr_lt : r < psaArr.toList.length := by rw [hpsa.length_eq]; omega
        have hle_jr : prevEncode (T.drop psaArr[j]!) ≤ prevEncode (T.drop psaArr[r]!) := by
          rw [hj_pos, getElem!_pos psaArr r (by simpa using hr_lt)]
          exact hpsa.prev_le_prev hr1 hr_lt
        exact targetPred_mono mode prevP.toList hle_jr hjt
      · have := hext.2.2.2; omega
    · have hb_f : (if mode then ext.val.2.2 else ext.val.2.1) = false :=
        Bool.eq_false_iff.mpr hb
      simp only [hb_f, Bool.false_eq_true, ↓reduceIte]
      have hjf : targetPred mode prevP.toList (prevEncode (T.drop psaArr[j]!)) = false :=
        hb0 ▸ hb_f
      by_cases h1 : j + 1 = k
      · simp only [h1, ↓reduceIte, CostM.val_bind, CostM.cost_bind, cost_tick, CostM.val_pure,
          CostM.cost_pure]
        refine ⟨le_of_lt hlt, le_refl _, fun r hr1 hr2 => ?_, fun r hr1 hr2 => by omega, ?_⟩
        · have : r = j := by omega
          subst this; exact hjf
        · have := hext.2.2.2; omega
      · simp only [h1, ↓reduceIte, CostM.val_bind, CostM.cost_bind]
        have hdec := decomposeRangeM_spec hbase_pos (by omega : j ≤ k - 1) (by omega)
        set nodes := (decomposeRangeM st.base j (k - 1)).val
        have hH : ∀ t ∈ nodes, t.2.2.2 ≤ Nat.log 2 (k - j) := by
          intro t ht
          obtain ⟨hd, h1t, h2t⟩ := hdec.1.1 t ht
          have hpow : 2 ^ t.2.2.2 ≤ k - j := by have := hd.2.2.1; omega
          exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hpow
        have hscan := segScanNodesM_spec mode hprevT hpsa hst (k - 1) (Nat.log 2 (k - j))
          (by omega) nodes j ext.val.1
          (fun t ht => ⟨(hdec.1.1 t ht).1, (hdec.1.1 t ht).2.2, hH t ht⟩)
          hdec.1.2 (fun h => by omega) (by omega) hjf hext.1
        have hlog_mono : Nat.log 2 (k - 1 - j) ≤ Nat.log 2 (k - j) :=
          Nat.log_mono_right (by omega)
        refine ⟨by omega, by omega, hscan.2.2.1, fun r hr1 hr2 => ?_, ?_⟩
        · have hres_le : (segScanNodesM mode prevT prevP psaArr st (k - 1) nodes ext.val.1).val ≤
              k - 1 := by omega
          have hrt := hscan.2.2.2.1 hres_le
          have hres_lt : (segScanNodesM mode prevT prevP psaArr st (k - 1) nodes ext.val.1).val <
              psaArr.toList.length := by rw [hpsa.length_eq]; omega
          have hr_lt : r < psaArr.toList.length := by rw [hpsa.length_eq]; omega
          have hle_rr : prevEncode (T.drop psaArr[(segScanNodesM mode prevT prevP psaArr st
              (k - 1) nodes ext.val.1).val]!) ≤ prevEncode (T.drop psaArr[r]!) := by
            rw [getElem!_pos psaArr _ (by simpa using hres_lt),
              getElem!_pos psaArr r (by simpa using hr_lt)]
            exact hpsa.prev_le_prev hr1 hr_lt
          exact targetPred_mono mode prevP.toList hle_rr hrt
        · have hc_ext := hext.2.2.2
          have hc_dec := hdec.2.2
          have hlen_n := hdec.2.1
          have hc_scan := hscan.2.2.2.2
          dsimp only [nodes] at hc_scan ⊢
          omega
  · simp only [hlt, ↓reduceIte, CostM.val_bind, CostM.cost_bind, cost_tick, CostM.val_pure,
      CostM.cost_pure]
    have heq : j = k := by omega
    subst heq
    exact ⟨le_refl _, le_refl _, fun _ h1 h2 => by omega, fun _ h1 h2 => by omega, by omega⟩

/-! ### Output Emission and Lemma 3 (`\label{psa}`, `main.tex:462-466`) -/

/-- Emit `PSA[pL .. pR)` into an output array in `3 * (pR - pL) + 1` steps. -/
def emitRangeM (psaArr : Array ℕ) (pL pR : ℕ) : CostM (Array ℕ) :=
  forLoopM pL (pR - pL) #[] fun r acc => do
    let pos ← arrRead psaArr r
    arrPush acc pos

theorem emitRangeM_spec (psaArr : Array ℕ) {pL pR : ℕ} (h : pL ≤ pR) (hR : pR ≤ psaArr.size) :
    let res := emitRangeM psaArr pL pR
    res.val.toList = (psaArr.toList.take pR).drop pL ∧
    res.val.size = pR - pL ∧
    res.cost ≤ 3 * (pR - pL) + 1 := by
  let P : ℕ → Array ℕ → Prop := fun i acc =>
    pL ≤ i ∧ i ≤ pR ∧ acc.toList = (psaArr.toList.take i).drop pL
  have hloop := forLoopM_invariant_bounded pR P 2
    (fun r acc => do let pos ← arrRead psaArr r; arrPush acc pos)
    (fun r acc hlt ⟨h1, h2, heq⟩ => by
      refine ⟨⟨by omega, by omega, ?_⟩, by simp⟩
      simp only [CostM.val_bind, val_arrRead, val_arrPush, Array.toList_push, heq]
      have hr_lt : r < psaArr.toList.length := by simpa using lt_of_lt_of_le hlt hR
      rw [List.take_succ_eq_append_getElem hr_lt, List.drop_append_of_le_length
        (by rw [List.length_take]; omega), getElem!_pos psaArr r (by simpa using hr_lt)]
      rfl)
    (pR - pL) pL #[] (by omega) ⟨le_refl _, h, by rw [List.drop_take]; simp⟩
  rw [show pL + (pR - pL) = pR by omega] at hloop
  dsimp only [emitRangeM]
  refine ⟨hloop.1.2.2, ?_, by have := hloop.2; omega⟩
  rw [← Array.length_toList, hloop.1.2.2, List.length_drop, List.length_take]
  have hR' : pR ≤ psaArr.toList.length := by simpa using hR
  omega

/-- **Lemma 3 algorithm (`\label{psa}`, `main.tex:462-466`)**:
Given `prevP = prev(P)` and any PSA subrange `[j, k)`, locate `[pL, pR) ⊆ [j, k)` using
`segLowerBoundM` twice and emit `PSA[pL .. pR)`. -/
def psaRangeSearchM (prevT prevP : Array (PrevSym β)) (psaArr : Array ℕ)
    (st : LcpSegTree) (j k : ℕ) : CostM (Array ℕ) := do
  let pL ← segLowerBoundM false prevT prevP psaArr st j k
  let pR ← segLowerBoundM true prevT prevP psaArr st j k
  emitRangeM psaArr pL pR

/-- **Lemma 3 (`\label{psa}`, `main.tex:462-466`)**:
Given a nonempty pattern p-string `P` of length `m` (with `prevP.toList = prevEncode P`) and a PSA
range `[j, k)` (`j ≤ k ≤ |T|`), `psaRangeSearchM` returns a duplicate-free array of exactly all
parameterized occurrences of `P` in `T` whose PSA rank lies in `[j, k)`, in
`≤ 8 * m + 68 * (Nat.log 2 (k - j) + 1) + 3 * occ + 37` RAM steps (`O(m + log(k - j + 1) + occ)`).
-/
theorem lemma3_psa_range_search {T P : List (PSym α β)} (hP : 0 < P.length)
    {prevT prevP : Array (PrevSym β)} {psaArr : Array ℕ} {st : LcpSegTree}
    (hprevT : prevT.toList = prevEncode T)
    (hprevP : prevP.toList = prevEncode P)
    (hpsa : IsPSA T psaArr.toList)
    (hst : st.ValidFor (plcp T psaArr.toList))
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ T.length) :
    let res := psaRangeSearchM prevT prevP psaArr st j k
    res.val.toList.Nodup ∧
    (∀ pos, pos ∈ res.val.toList ↔
      ∃ r, j ≤ r ∧ r < k ∧ psaArr[r]! = pos ∧ IsPPMOccurrence T P pos) ∧
    res.cost ≤ 8 * P.length + 68 * (Nat.log 2 (k - j) + 1) + 3 * res.val.size + 37 := by
  have hL := segLowerBoundM_spec false (prevP := prevP) hprevT hpsa hst hjk hk
  have hR := segLowerBoundM_spec true (prevP := prevP) hprevT hpsa hst hjk hk
  set pL := (segLowerBoundM false prevT prevP psaArr st j k).val
  set pR := (segLowerBoundM true prevT prevP psaArr st j k).val
  have hpL_le_pR : pL ≤ pR := by
    by_contra hgt
    have hpR_lt : pR < pL := by omega
    have hlt_k : pR < k := lt_of_lt_of_le hpR_lt hL.2.1
    have hf := hL.2.2.1 pR hR.1 hpR_lt
    have ht := hR.2.2.2.1 pR (le_refl _) hlt_k
    simp only [targetPred, ↓reduceIte, decide_eq_true_eq] at ht
    simp only [targetPred, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not] at hf
    exact hf ht.1
  have hpsasz : psaArr.size = T.length := by rw [← Array.length_toList, hpsa.length_eq]
  have hemit := emitRangeM_spec psaArr hpL_le_pR (by omega : pR ≤ psaArr.size)
  have hprevP_sz : prevP.size = P.length := by
    rw [← Array.length_toList, hprevP, length_prevEncode]
  refine ⟨?_, ?_, ?_⟩
  · -- Output is duplicate-free (subslice of `PSA`, which is a permutation of `range n`).
    simp only [psaRangeSearchM, CostM.val_bind]
    rw [hemit.1]
    have hnd : psaArr.toList.Nodup := (hpsa.perm.nodup_iff.mpr List.nodup_range)
    exact (hnd.take).drop
  · -- Exact membership characterization.
    intro pos
    simp only [psaRangeSearchM, CostM.val_bind]
    rw [hemit.1, List.mem_iff_getElem]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp only [List.length_drop, List.length_take] at ht
      have hpr_len : pR ≤ psaArr.toList.length := by rw [hpsa.length_eq]; omega
      have hr_lt_pR : pL + t < pR := by omega
      have hr_lt : pL + t < psaArr.toList.length := lt_of_lt_of_le hr_lt_pR hpr_len
      refine ⟨pL + t, by omega, by omega, ?_, ?_⟩
      · rw [List.getElem_drop, List.getElem_take, getElem!_pos psaArr _ (by simpa using hr_lt)]; rfl
      · rw [List.getElem_drop, List.getElem_take]
        have hi_lt : psaArr.toList[pL + t]'hr_lt < T.length := hpsa.getElem_lt hr_lt
        rw [isPPMOccurrence_iff_prevEncode_prefix hP]
        have htrue := hL.2.2.2.1 (pL + t) (by omega) (by omega)
        have hfalse := hR.2.2.1 (pL + t) (by omega) hr_lt_pR
        rw [hprevP, getElem!_pos psaArr _ (by simpa using hr_lt)] at htrue hfalse
        exact ⟨hi_lt, (prefix_iff_targetPred _ _).mpr ⟨htrue, hfalse⟩⟩
    · rintro ⟨r, hr1, hr2, hpos_eq, hoc⟩
      have hr_lt : r < psaArr.toList.length := by rw [hpsa.length_eq]; omega
      have hr_pos : psaArr[r]! = psaArr.toList[r]'hr_lt := by
        rw [getElem!_pos psaArr r (by simpa using hr_lt)]; rfl
      have hpref : prevEncode P <+: prevEncode (T.drop psaArr[r]!) := by
        rw [hpos_eq]
        exact ((isPPMOccurrence_iff_prevEncode_prefix hP).mp hoc).2
      have htp := (prefix_iff_targetPred (prevEncode P) (prevEncode (T.drop psaArr[r]!))).mp hpref
      have hr_ge_pL : pL ≤ r := by
        by_contra hlt
        have hf := hL.2.2.1 r hr1 (by omega)
        rw [hprevP, htp.1] at hf; cases hf
      have hr_lt_pR : r < pR := by
        by_contra hge
        have ht := hR.2.2.2.1 r (by omega) hr2
        rw [hprevP, htp.2] at ht; cases ht
      have hpr_len : pR ≤ psaArr.toList.length := by rw [hpsa.length_eq]; omega
      refine ⟨r - pL, by simp only [List.length_drop, List.length_take]; omega, ?_⟩
      rw [List.getElem_drop, List.getElem_take, ← hpos_eq, hr_pos]
      congr 1; omega
  · -- Exact step bound `8 * m + 68 * (Nat.log 2 (k - j) + 1) + 3 * occ + 37`.
    simp only [psaRangeSearchM, CostM.cost_bind, CostM.val_bind]
    have hcL := hL.2.2.2.2
    have hcR := hR.2.2.2.2
    have hcE := hemit.2.2
    have hszE := hemit.2.1
    dsimp only [pL, pR] at hcE hszE
    omega

end PsaRangeSearch

end Papers.arxiv_2012_10092
