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

public import Papers.arxiv_2012_10092.SuffixArray
import Mathlib.Data.List.Nodup

/-!
# Parameterized Suffix Tree Construction and Out-Degree Bound (`arXiv:2012.10092`, Section 3)

This module constructs the parameterized suffix tree `PSTree(T)` (Definition 5, `main.tex:299-301`)
from `PSA(T)` via recursive LCP-run splitting, proves full structural validity (`ValidPSTree`),
and establishes the out-degree bound `u.children.length ≤ σ + π` for every node of `PSTree(T)`.

## Main definitions

* `Papers.arxiv_2012_10092.ValidPSTree`: structural validity predicate for `PSTree(T)`.
* `Papers.arxiv_2012_10092.psTree`: genuine recursive compact-trie construction of `PSTree(T)`.

## Main results

* `Papers.arxiv_2012_10092.validPSTree_psTree`: `psTree T` is a valid `PSTree(T)`.
* `Papers.arxiv_2012_10092.ValidPSTree.outdeg_le_sigma_add_pi`: every node of `PSTree(T)` has
  at most `σ + π` children.
-/

public section

namespace Papers.arxiv_2012_10092

/-! ### Genuine Construction of `PSTree(T)` from `PSA(T)` -/

section BuildPSTree

variable {α β : Type*} [DecidableEq α] [LinearOrder β]

/-- Find the end of the maximal contiguous run in `[lo, hi)` sharing character `c` at depth `d`
in `prev(T[psa[r]:])`. -/
def runEnd (T : List (PSym α β)) (p : List ℕ) (d : ℕ) (c : PrevSym β) (r hi : ℕ) : ℕ :=
  if h : r < hi then
    if hget : (prevEncode (T.drop p[r]!))[d]? = some c then
      runEnd T p d c (r + 1) hi
    else
      r
  else
    r
termination_by hi - r

theorem runEnd_bounds (T : List (PSym α β)) (p : List ℕ) (d : ℕ) (c : PrevSym β)
    {r hi : ℕ} (h : r ≤ hi) : r ≤ runEnd T p d c r hi ∧ runEnd T p d c r hi ≤ hi := by
  fun_induction runEnd T p d c r hi with
  | case1 r hlt hget ih =>
    have := ih (by omega)
    omega
  | case2 r hlt hget => exact ⟨le_refl _, le_of_lt hlt⟩
  | case3 r hnot => exact ⟨le_refl _, h⟩

theorem runEnd_gt_of_eq (T : List (PSym α β)) (p : List ℕ) (d : ℕ) (c : PrevSym β)
    {r hi : ℕ} (hlt : r < hi) (hget : (prevEncode (T.drop p[r]!))[d]? = some c) :
    r < runEnd T p d c r hi := by
  rw [runEnd, dite_eq_left_of_eq_true (eq_true hlt), dite_eq_left_of_eq_true (eq_true hget)]
  have := (runEnd_bounds T p d c (by omega : r + 1 ≤ hi)).1
  omega

theorem runEnd_all_eq (T : List (PSym α β)) (p : List ℕ) (d : ℕ) (c : PrevSym β)
    {r hi : ℕ} (hr : r ≤ hi) :
    ∀ m, r ≤ m → m < runEnd T p d c r hi → (prevEncode (T.drop p[m]!))[d]? = some c := by
  fun_induction runEnd T p d c r hi with
  | case1 r hlt hget ih =>
    intro m hm1 hm2
    rcases Nat.eq_or_lt_of_le hm1 with rfl | hgt
    · exact hget
    · exact ih (by omega) m (by omega) hm2
  | case2 r hlt hget => intro m hm1 hm2; omega
  | case3 r hnot => intro m hm1 hm2; omega

theorem runEnd_stop_ne (T : List (PSym α β)) (p : List ℕ) (d : ℕ) (c : PrevSym β)
    {r hi : ℕ} (hr : r ≤ hi) (hlt : runEnd T p d c r hi < hi) :
    (prevEncode (T.drop p[runEnd T p d c r hi]!))[d]? ≠ some c := by
  fun_induction runEnd T p d c r hi with
  | case1 r hlt' hget ih => exact ih (by omega) hlt
  | case2 r hlt' hget => exact hget
  | case3 r hnot => omega

/-- Partition `[r, hi)` into maximal contiguous runs `(firstSym, runLo, runHi)` at depth `d`. -/
def splitRuns (T : List (PSym α β)) (p : List ℕ) (d : ℕ) (r hi : ℕ) :
    List (PrevSym β × ℕ × ℕ) :=
  if h : r < hi then
    match hopt : (prevEncode (T.drop p[r]!))[d]? with
    | none => []
    | some c =>
      let r' := runEnd T p d c r hi
      have hdec : hi - r' < hi - r := by
        have := runEnd_gt_of_eq T p d c h hopt
        omega
      (c, r, r') :: splitRuns T p d r' hi
  else
    []
termination_by hi - r

/-- Helper: lexicographic list order cancels common prefixes. -/
private theorem list_lt_append_left_iff {γ : Type*} [LinearOrder γ]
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

/-- Helper: under `HasEndMarker`, if `u < v` are two distinct `prev`-encoded suffixes of `T`,
then `lcpLen u v < u.length`, `lcpLen u v < v.length`, and `u[lcpLen u v] < v[lcpLen u v]`. -/
private theorem lcpLen_lt_and_char_lt {T : List (PSym α β)} {dollar : β}
    (hend : HasEndMarker T dollar) {i j : ℕ} (hi : i < T.length) (hj : j < T.length)
    (hlt : prevEncode (T.drop i) < prevEncode (T.drop j)) :
    let u := prevEncode (T.drop i)
    let v := prevEncode (T.drop j)
    let d := List.lcpLen u v
    ∃ (hu : d < u.length) (hv : d < v.length), u[d]'hu < v[d]'hv := by
  intro u v d
  have hij : i ≠ j := fun h => by subst h; exact lt_irrefl _ hlt
  have hnotp : ¬ (u <+: v) := not_prevEncode_drop_prefix_of_ne hend hi hj hij
  have hnotp' : ¬ (v <+: u) := not_prevEncode_drop_prefix_of_ne hend hj hi hij.symm
  have hle_u : d ≤ u.length := List.lcpLen_le_length_left u v
  have hle_v : d ≤ v.length := List.lcpLen_le_length_right u v
  have hlt_u : d < u.length := by
    by_contra hge
    have heq : d = u.length := by omega
    have htake := ((List.le_lcpLen_iff (u := u) (v := v) (k := u.length)).mp (by omega)).2.2
    rw [List.take_length] at htake
    exact hnotp (List.prefix_iff_eq_take.mpr htake)
  have hlt_v : d < v.length := by
    by_contra hge
    have heq : d = v.length := by omega
    have htake := ((List.le_lcpLen_iff (u := u) (v := v) (k := v.length)).mp (by omega)).2.2
    rw [List.take_length] at htake
    exact hnotp' (List.prefix_iff_eq_take.mpr htake.symm)
  refine ⟨hlt_u, hlt_v, ?_⟩
  have hne : u[d]'hlt_u ≠ v[d]'hlt_v := by
    intro heq
    have hsucc : d + 1 ≤ List.lcpLen u v := by
      rw [List.le_lcpLen_iff]
      refine ⟨by omega, by omega, ?_⟩
      rw [List.take_succ_eq_append_getElem hlt_u, List.take_succ_eq_append_getElem hlt_v, heq]
      have htake := ((List.le_lcpLen_iff (u := u) (v := v) (k := d)).mp (le_refl _)).2.2
      rw [htake]
    omega
  -- If `v[d] < u[d]`, then `v < u`, contradicting `u < v`.
  rcases lt_trichotomy (u[d]'hlt_u) (v[d]'hlt_v) with h | h | h
  · exact h
  · exact absurd h hne
  · exfalso
    have htake := ((List.le_lcpLen_iff (u := u) (v := v) (k := d)).mp (le_refl _)).2.2
    have hvlt : v < u := by
      have hdrop_lt : v.drop d < u.drop d := by
        rw [List.drop_eq_getElem_cons hlt_v, List.drop_eq_getElem_cons hlt_u]
        exact List.Lex.rel h
      have hcat_v : v = v.take d ++ v.drop d := (List.take_append_drop d v).symm
      have hcat_u : u = u.take d ++ u.drop d := (List.take_append_drop d u).symm
      rw [hcat_v, hcat_u, ← htake]
      exact (list_lt_append_left_iff _ _ _).mpr hdrop_lt
    exact lt_asymm hlt hvlt

/-- Every suffix in `[lo, hi)` has length `> d` and monotone `d`-th character when
`d = lcpLen (suf lo) (suf (hi - 1))`. -/
private theorem slice_char_exists_and_mono {T : List (PSym α β)} {dollar : β}
    (hend : HasEndMarker T dollar) {p : List ℕ} (hp : IsPSA T p)
    {lo hi : ℕ} (hlohi : lo + 1 < hi) (hhi : hi ≤ p.length) :
    let d := List.lcpLen (prevEncode (T.drop p[lo])) (prevEncode (T.drop p[hi - 1]))
    (∀ r, lo ≤ r → r < hi →
      d < (prevEncode (T.drop p[r]!)).length ∧
      (prevEncode (T.drop p[r]!)).take d = (prevEncode (T.drop p[lo])).take d) ∧
    (∀ r₁ r₂, lo ≤ r₁ → r₁ ≤ r₂ → r₂ < hi →
      (prevEncode (T.drop p[r₁]!))[d]? ≤ (prevEncode (T.drop p[r₂]!))[d]?) ∧
    ((prevEncode (T.drop p[lo]))[d]? < (prevEncode (T.drop p[hi - 1]))[d]?) := by
  intro d
  have hlo_lt : lo < p.length := by omega
  have hhi1_lt : hi - 1 < p.length := by omega
  have hlt_ends := hp.prev_lt_prev (r₁ := lo) (r₂ := hi - 1) (by omega) hhi1_lt
  obtain ⟨hdu, hdv, hchar_lt⟩ := lcpLen_lt_and_char_lt hend
    (hp.getElem_lt hlo_lt) (hp.getElem_lt hhi1_lt) hlt_ends
  have hpref_all : ∀ r, lo ≤ r → r < hi →
      d < (prevEncode (T.drop p[r]!)).length ∧
      (prevEncode (T.drop p[r]!)).take d = (prevEncode (T.drop p[lo])).take d := by
    intro r hr1 hr2
    have hr_lt : r < p.length := by omega
    rw [getElem!_pos p r hr_lt]
    have hle1 := hp.prev_le_prev (r₁ := lo) (r₂ := r) hr1 hr_lt
    have hle2 := hp.prev_le_prev (r₁ := r) (r₂ := hi - 1) (by omega) hhi1_lt
    have hdle : d ≤ List.lcpLen (prevEncode (T.drop p[lo])) (prevEncode (T.drop p[r])) :=
      List.lcpLen_le_lcpLen_of_le_of_le_left hle1 hle2
    have hinfo := (List.le_lcpLen_iff (k := d)).mp hdle
    have hlt_r : d < (prevEncode (T.drop p[r])).length := by
      rcases Nat.eq_or_lt_of_le hinfo.2.1 with heq | hlt
      · exfalso
        have hpref : prevEncode (T.drop p[r]) <+: prevEncode (T.drop p[lo]) := by
          rw [List.prefix_iff_eq_take, ← heq, hinfo.2.2, heq, List.take_length]
        by_cases hrl : r = lo
        · subst hrl; omega
        · have hne : p[r] ≠ p[lo] := fun h => hrl (hp.getElem_inj hr_lt hlo_lt h)
          exact not_prevEncode_drop_prefix_of_ne hend (hp.getElem_lt hr_lt)
            (hp.getElem_lt hlo_lt) hne hpref
      · exact hlt
    exact ⟨hlt_r, hinfo.2.2.symm⟩
  refine ⟨hpref_all, ?_, ?_⟩
  · intro r₁ r₂ h1 h12 h2
    have hr1_lt : r₁ < p.length := by omega
    have hr2_lt : r₂ < p.length := by omega
    obtain ⟨hd1, ht1⟩ := hpref_all r₁ h1 (by omega)
    obtain ⟨hd2, ht2⟩ := hpref_all r₂ (by omega) h2
    rw [List.getElem?_eq_getElem hd1, List.getElem?_eq_getElem hd2, Option.some_le_some]
    rcases h12.eq_or_lt with rfl | hlt12
    · exact le_refl _
    · have hlt := hp.prev_lt_prev hlt12 hr2_lt
      simp only [getElem!_pos p r₁ hr1_lt, getElem!_pos p r₂ hr2_lt] at hd1 hd2 ht1 ht2 ⊢
      have hcat1 := (List.take_append_drop d (prevEncode (T.drop p[r₁]))).symm
      have hcat2 := (List.take_append_drop d (prevEncode (T.drop p[r₂]))).symm
      rw [hcat1, hcat2, ht1, ht2] at hlt
      have hdrop := (list_lt_append_left_iff _ _ _).mp hlt
      rw [List.drop_eq_getElem_cons hd1, List.drop_eq_getElem_cons hd2] at hdrop
      generalize (prevEncode (T.drop p[r₁]))[d]'hd1 = c₁ at hdrop ⊢
      generalize (prevEncode (T.drop p[r₂]))[d]'hd2 = c₂ at hdrop ⊢
      cases hdrop with
      | rel h => exact le_of_lt h
      | cons _ => exact le_refl _
  · rw [List.getElem?_eq_getElem hdu, List.getElem?_eq_getElem hdv, Option.some_lt_some]
    exact hchar_lt

/-- Recursive structural validity of a `CompactTrie` as a subtree of `PSTree(T)`. -/
def ValidPSTreeCore (T : List (PSym α β)) (p : List ℕ) : CompactTrie β → Prop
  | .leaf pos lo d =>
    lo < p.length ∧ pos = p[lo]! ∧ d = (prevEncode (T.drop pos)).length
  | .internal d rep lo hi cs =>
    (CompactTrie.internal d rep lo hi cs).IsCompact ∧
    lo < hi ∧ hi ≤ p.length ∧
    (CompactTrie.internal d rep lo hi cs).leafCount = hi - lo ∧
    (CompactTrie.internal d rep lo hi cs).leaves = (p.take hi).drop lo ∧
    (∃ r, lo ≤ r ∧ r < hi ∧ p[r]! = rep) ∧
    (∀ r, lo ≤ r → r < hi →
      d ≤ (prevEncode (T.drop p[r]!)).length ∧
      (prevEncode (T.drop p[r]!)).take d = (prevEncode (T.drop rep)).take d) ∧
    (cs.map Prod.fst).Pairwise (· < ·) ∧
    go d cs ∧
    (cs.head?.map (fun x => x.2.psaLo) = some lo) ∧
    (cs.getLast?.map (fun x => x.2.psaHi) = some hi) ∧
    cs.IsChain (fun a b => a.2.psaHi = b.2.psaLo)
where
  /-- Child-list validity helper for `ValidPSTreeCore`. -/
  go (d : ℕ) : List (PrevSym β × CompactTrie β) → Prop
    | [] => True
    | (sym, c) :: rest =>
      (d < c.depth ∧ ValidPSTreeCore T p c ∧
        ∀ r, c.psaLo ≤ r → r < c.psaHi →
          (prevEncode (T.drop p[r]!))[d]? = some sym) ∧
      go d rest

private theorem validPSTreeCore_go_iff {T : List (PSym α β)} {p : List ℕ} {d : ℕ}
    {cs : List (PrevSym β × CompactTrie β)} :
    ValidPSTreeCore.go T p d cs ↔
      ∀ pair ∈ cs,
        d < pair.2.depth ∧ ValidPSTreeCore T p pair.2 ∧
        ∀ r, pair.2.psaLo ≤ r → r < pair.2.psaHi →
          (prevEncode (T.drop p[r]!))[d]? = some pair.1 := by
  induction cs with
  | nil => simp [ValidPSTreeCore.go]
  | cons pair rest ih =>
    rcases pair with ⟨sym, c⟩
    simp only [ValidPSTreeCore.go, ih, List.mem_cons, forall_eq_or_imp]

/-- Structural validity of a `CompactTrie` as the parameterized suffix tree `PSTree(T)`
over a suffix array slice `[lo, hi)` (Definition 5, `main.tex:299-301`). -/
structure ValidPSTree (T : List (PSym α β)) (p : List ℕ) (lo hi : ℕ)
    (u : CompactTrie β) : Prop where
  /-- `psaLo` matches `lo`. -/
  lo_eq : u.psaLo = lo
  /-- `psaHi` matches `hi`. -/
  hi_eq : u.psaHi = hi
  /-- Recursive subtree validity. -/
  core : ValidPSTreeCore T p u

theorem ValidPSTree.compact {T : List (PSym α β)} {p : List ℕ} {lo hi : ℕ}
    {u : CompactTrie β} (hv : ValidPSTree T p lo hi u) : u.IsCompact := by
  cases u with
  | leaf _ _ _ => exact CompactTrie.isCompact_leaf _ _ _
  | internal _ _ _ _ _ => exact hv.core.1

theorem ValidPSTree.range_valid {T : List (PSym α β)} {p : List ℕ} {lo hi : ℕ}
    {u : CompactTrie β} (hv : ValidPSTree T p lo hi u) : lo < hi ∧ hi ≤ p.length := by
  cases u with
  | leaf pos lo' d =>
    have hlo := hv.lo_eq; have hhi := hv.hi_eq
    simp only [CompactTrie.psaLo_leaf, CompactTrie.psaHi_leaf] at hlo hhi
    have hc := hv.core.1
    omega
  | internal d rep lo' hi' cs =>
    have hlo := hv.lo_eq; have hhi := hv.hi_eq
    simp only [CompactTrie.psaLo_internal, CompactTrie.psaHi_internal] at hlo hhi
    subst hlo; subst hhi
    exact ⟨hv.core.2.1, hv.core.2.2.1⟩

theorem ValidPSTree.leafCount_eq {T : List (PSym α β)} {p : List ℕ} {lo hi : ℕ}
    {u : CompactTrie β} (hv : ValidPSTree T p lo hi u) : u.leafCount = hi - lo := by
  cases u with
  | leaf pos lo' d =>
    have hlo := hv.lo_eq; have hhi := hv.hi_eq
    simp only [CompactTrie.psaLo_leaf, CompactTrie.psaHi_leaf] at hlo hhi
    rw [CompactTrie.leafCount_leaf]; omega
  | internal d rep lo' hi' cs =>
    have hlo := hv.lo_eq; have hhi := hv.hi_eq
    simp only [CompactTrie.psaLo_internal, CompactTrie.psaHi_internal] at hlo hhi
    subst hlo; subst hhi
    exact hv.core.2.2.2.1

theorem ValidPSTree.leaves_eq {T : List (PSym α β)} {p : List ℕ} {lo hi : ℕ}
    {u : CompactTrie β} (hv : ValidPSTree T p lo hi u) :
    u.leaves = (p.take hi).drop lo := by
  cases u with
  | leaf pos lo' d =>
    have hlo := hv.lo_eq; have hhi := hv.hi_eq
    simp only [CompactTrie.psaLo_leaf, CompactTrie.psaHi_leaf] at hlo hhi
    subst hlo; subst hhi
    obtain ⟨hlt, hpos, _⟩ := hv.core
    rw [CompactTrie.leaves_leaf, List.drop_take, show lo' + 1 - lo' = 1 by omega,
      List.drop_eq_getElem_cons hlt, List.take_succ_cons, List.take_zero,
      hpos, getElem!_pos p lo' hlt]
  | internal d rep lo' hi' cs =>
    have hlo := hv.lo_eq; have hhi := hv.hi_eq
    simp only [CompactTrie.psaLo_internal, CompactTrie.psaHi_internal] at hlo hhi
    subst hlo; subst hhi
    exact hv.core.2.2.2.2.1

theorem ValidPSTree.repLeaf_mem {T : List (PSym α β)} {p : List ℕ} {lo hi : ℕ}
    {u : CompactTrie β} (hv : ValidPSTree T p lo hi u) :
    ∃ r, lo ≤ r ∧ r < hi ∧ p[r]! = u.repLeaf := by
  cases u with
  | leaf pos lo' d =>
    have hlo := hv.lo_eq; have hhi := hv.hi_eq
    simp only [CompactTrie.psaLo_leaf, CompactTrie.psaHi_leaf] at hlo hhi
    subst hlo; subst hhi
    exact ⟨lo', le_refl _, Nat.lt_succ_self _, hv.core.2.1.symm⟩
  | internal d rep lo' hi' cs =>
    have hlo := hv.lo_eq; have hhi := hv.hi_eq
    simp only [CompactTrie.psaLo_internal, CompactTrie.psaHi_internal] at hlo hhi
    subst hlo; subst hhi
    exact hv.core.2.2.2.2.2.1

theorem ValidPSTree.common_prefix {T : List (PSym α β)} {p : List ℕ} {lo hi : ℕ}
    {u : CompactTrie β} (hv : ValidPSTree T p lo hi u) :
    ∀ r, lo ≤ r → r < hi →
      u.depth ≤ (prevEncode (T.drop p[r]!)).length ∧
      (prevEncode (T.drop p[r]!)).take u.depth = (prevEncode (T.drop u.repLeaf)).take u.depth := by
  cases u with
  | leaf pos lo' d =>
    have hlo := hv.lo_eq; have hhi := hv.hi_eq
    simp only [CompactTrie.psaLo_leaf, CompactTrie.psaHi_leaf] at hlo hhi
    subst hlo; subst hhi
    intro r hr1 hr2
    have : r = lo' := by omega
    subst this
    obtain ⟨_, hpos, hd⟩ := hv.core
    simp [CompactTrie.depth_leaf, CompactTrie.repLeaf_leaf, hpos, hd]
  | internal d rep lo' hi' cs =>
    have hlo := hv.lo_eq; have hhi := hv.hi_eq
    simp only [CompactTrie.psaLo_internal, CompactTrie.psaHi_internal] at hlo hhi
    subst hlo; subst hhi
    exact hv.core.2.2.2.2.2.2.1

theorem ValidPSTree.children_valid {T : List (PSym α β)} {p : List ℕ} {lo hi : ℕ}
    {u : CompactTrie β} (hv : ValidPSTree T p lo hi u) :
    match u with
    | .leaf pos _ d =>
      hi = lo + 1 ∧ pos = p[lo]! ∧ d = (prevEncode (T.drop pos)).length
    | .internal d _ _ _ cs =>
      (cs.map Prod.fst).Pairwise (· < ·) ∧
      (∀ pair ∈ cs,
        d < pair.2.depth ∧
        ValidPSTree T p pair.2.psaLo pair.2.psaHi pair.2 ∧
        ∀ r, pair.2.psaLo ≤ r → r < pair.2.psaHi →
          (prevEncode (T.drop p[r]!))[d]? = some pair.1) ∧
      (cs.head?.map (fun x => x.2.psaLo) = some lo) ∧
      (cs.getLast?.map (fun x => x.2.psaHi) = some hi) ∧
      cs.IsChain (fun a b => a.2.psaHi = b.2.psaLo) := by
  cases u with
  | leaf pos lo' d =>
    have hlo := hv.lo_eq; have hhi := hv.hi_eq
    simp only [CompactTrie.psaLo_leaf, CompactTrie.psaHi_leaf] at hlo hhi
    subst hlo; subst hhi
    exact ⟨rfl, hv.core.2.1, hv.core.2.2⟩
  | internal d rep lo' hi' cs =>
    have hlo := hv.lo_eq; have hhi := hv.hi_eq
    simp only [CompactTrie.psaLo_internal, CompactTrie.psaHi_internal] at hlo hhi
    subst hlo; subst hhi
    obtain ⟨_, _, _, _, _, _, _, hpair, hgo, hhead, hlast, hchain⟩ := hv.core
    refine ⟨hpair, ?_, hhead, hlast, hchain⟩
    intro pair hmem
    obtain ⟨hd, hc, hsym⟩ := validPSTreeCore_go_iff.mp hgo pair hmem
    exact ⟨hd, ⟨rfl, rfl, hc⟩, hsym⟩

/-- Properties of `splitRuns` on a valid slice `[r, hi)` at depth `d`. -/
private theorem splitRuns_spec {T : List (PSym α β)} {p : List ℕ} {d : ℕ}
    {r hi : ℕ} (hrhi : r < hi)
    (hchar : ∀ m, r ≤ m → m < hi → d < (prevEncode (T.drop p[m]!)).length)
    (hmono : ∀ m₁ m₂, r ≤ m₁ → m₁ ≤ m₂ → m₂ < hi →
      (prevEncode (T.drop p[m₁]!))[d]? ≤ (prevEncode (T.drop p[m₂]!))[d]?) :
    let runs := splitRuns T p d r hi
    runs ≠ [] ∧
    (runs.map Prod.fst).Pairwise (· < ·) ∧
    (∀ t ∈ runs, t.2.1 < t.2.2 ∧ r ≤ t.2.1 ∧ t.2.2 ≤ hi ∧
      ∀ m, t.2.1 ≤ m → m < t.2.2 → (prevEncode (T.drop p[m]!))[d]? = some t.1) ∧
    (runs.head?.map (fun t => t.2.1) = some r) ∧
    (runs.getLast?.map (fun t => t.2.2) = some hi) ∧
    runs.IsChain (fun a b => a.2.2 = b.2.1) := by
  induction hn : hi - r using Nat.strong_induction_on generalizing r with
  | ind n ih =>
    have hd_r : d < (prevEncode (T.drop p[r]!)).length := hchar r (le_refl _) hrhi
    set c := (prevEncode (T.drop p[r]!))[d]'hd_r
    have hopt : (prevEncode (T.drop p[r]!))[d]? = some c := List.getElem?_eq_getElem hd_r
    set r' := runEnd T p d c r hi
    have hr'_gt : r < r' := runEnd_gt_of_eq T p d c hrhi hopt
    have hr'_le : r' ≤ hi := (runEnd_bounds T p d c (le_of_lt hrhi)).2
    have hsplit : splitRuns T p d r hi = (c, r, r') :: splitRuns T p d r' hi := by
      rw [splitRuns, dite_eq_left_of_eq_true (eq_true hrhi)]
      split
      · rename_i hmatch; rw [hopt] at hmatch; cases hmatch
      · rename_i c' hmatch; rw [hopt] at hmatch; cases hmatch; rfl
    have hmem_head : r < r' ∧ r ≤ r ∧ r' ≤ hi ∧
        ∀ m, r ≤ m → m < r' → (prevEncode (T.drop p[m]!))[d]? = some c :=
      ⟨hr'_gt, le_refl _, hr'_le, runEnd_all_eq T p d c (le_of_lt hrhi)⟩
    rw [hsplit]
    by_cases hdone : r' = hi
    · have htail : splitRuns T p d r' hi = [] := by
        rw [splitRuns, dite_eq_right_of_eq_false (eq_false (by omega))]
      rw [htail]
      refine ⟨by simp, List.pairwise_singleton _ _, ?_, by simp, by simp [hdone],
        List.IsChain.singleton _⟩
      intro t ht
      rw [List.mem_singleton.mp ht]
      exact hmem_head
    · have hr'_lt : r' < hi := lt_of_le_of_ne hr'_le hdone
      have hih := ih (hi - r') (by omega) hr'_lt
        (fun m hm1 hm2 => hchar m (by omega) hm2)
        (fun m₁ m₂ h1 h12 h2 => hmono m₁ m₂ (by omega) h12 h2) rfl
      obtain ⟨hne, hpair, hall, hhead, hlast, hchain⟩ := hih
      have hne_c : (prevEncode (T.drop p[r']!))[d]? ≠ some c :=
        runEnd_stop_ne T p d c (le_of_lt hrhi) hr'_lt
      have hlt_c_all : ∀ c' ∈ (splitRuns T p d r' hi).map Prod.fst, c < c' := by
        intro c' hc'
        obtain ⟨t, ht_mem, rfl⟩ := List.mem_map.mp hc'
        obtain ⟨ht_lt, ht_r', ht_hi, ht_eq⟩ := hall t ht_mem
        have hd_r' : d < (prevEncode (T.drop p[r']!)).length := hchar r' (le_of_lt hr'_gt) hr'_lt
        set c₂ := (prevEncode (T.drop p[r']!))[d]'hd_r'
        have hopt₂ : (prevEncode (T.drop p[r']!))[d]? = some c₂ := List.getElem?_eq_getElem hd_r'
        have hle1 : c ≤ c₂ := by
          have := hmono r r' (le_refl _) (le_of_lt hr'_gt) hr'_lt
          rwa [hopt, hopt₂, Option.some_le_some] at this
        have hle2 : c₂ ≤ t.1 := by
          have := hmono r' t.2.1 (le_of_lt hr'_gt) ht_r' (lt_of_lt_of_le ht_lt ht_hi)
          rwa [hopt₂, ht_eq t.2.1 (le_refl _) ht_lt, Option.some_le_some] at this
        have hne1 : c ≠ c₂ := fun heq => hne_c (hopt₂.trans (congrArg some heq.symm))
        exact lt_of_lt_of_le (lt_of_le_of_ne hle1 hne1) hle2
      refine ⟨by simp, ?_, ?_, by simp, ?_, ?_⟩
      · rw [List.map_cons, List.pairwise_cons]
        exact ⟨hlt_c_all, hpair⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | htm
        · exact hmem_head
        · obtain ⟨h1, h2, h3, h4⟩ := hall t htm
          exact ⟨h1, by omega, h3, h4⟩
      · cases hrest : splitRuns T p d r' hi with
        | nil => exact absurd hrest hne
        | cons x xs =>
          rw [hrest] at hlast
          simpa [List.getLast?_cons_cons] using hlast
      · cases hrest : splitRuns T p d r' hi with
        | nil => exact absurd hrest hne
        | cons x xs =>
          rw [hrest] at hhead hchain
          simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead
          exact List.isChain_cons_cons.mpr ⟨hhead.symm, hchain⟩

/-- Build `PSTree(T)` recursively on PSA slice `[lo, hi)`. -/
def buildPSTreeAux (T : List (PSym α β)) (p : List ℕ) (lo hi : ℕ) : CompactTrie β :=
  if h1 : lo + 1 < hi then
    let u := prevEncode (T.drop p[lo]!)
    let v := prevEncode (T.drop p[hi - 1]!)
    let d := List.lcpLen u v
    let runs := splitRuns T p d lo hi
    let children := runs.attach.map fun ⟨(c, a, b), _hmem⟩ =>
      if _hlt : b - a < hi - lo then
        (c, buildPSTreeAux T p a b)
      else
        (c, .leaf p[a]! a (prevEncode (T.drop p[a]!)).length)
    .internal d p[lo]! lo hi children
  else
    .leaf p[lo]! lo (prevEncode (T.drop p[lo]!)).length
termination_by hi - lo

/-- The parameterized suffix tree `PSTree(T)` (Definition 5, `main.tex:299-301`). -/
def psTree (T : List (PSym α β)) : CompactTrie β :=
  buildPSTreeAux T (psa T) 0 T.length

/-- `buildPSTreeAux` satisfies `ValidPSTree` on every nonempty PSA slice `[lo, hi)`. -/
theorem validPSTree_buildPSTreeAux {T : List (PSym α β)} {dollar : β}
    (hend : HasEndMarker T dollar) {p : List ℕ} (hp : IsPSA T p)
    {lo hi : ℕ} (hlo : lo < hi) (hhi : hi ≤ p.length) :
    ValidPSTree T p lo hi (buildPSTreeAux T p lo hi) := by
  induction hn : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind n ih =>
    rw [buildPSTreeAux]
    by_cases h1 : lo + 1 < hi
    · rw [dite_eq_left_of_eq_true (eq_true h1)]
      have hlo_lt : lo < p.length := by omega
      have hhi1_lt : hi - 1 < p.length := by omega
      obtain ⟨hpref_all, hmono, hlt_ends⟩ := slice_char_exists_and_mono hend hp h1 hhi
      set d := List.lcpLen (prevEncode (T.drop p[lo])) (prevEncode (T.drop p[hi - 1]))
      have hd_eq : List.lcpLen (prevEncode (T.drop p[lo]!))
          (prevEncode (T.drop p[hi - 1]!)) = d := by
        rw [getElem!_pos p lo hlo_lt, getElem!_pos p (hi - 1) hhi1_lt]
      set runs := splitRuns T p d lo hi
      obtain ⟨hne, hpair, hall, hhead, hlast, hchain⟩ :=
        splitRuns_spec hlo (fun m h1m h2m => (hpref_all m h1m h2m).1) hmono
      -- Every run has strictly smaller width than `hi - lo`.
      have hstrict_len : ∀ t ∈ runs, t.2.2 - t.2.1 < hi - lo := by
        intro t ht
        obtain ⟨ht_lt, ht_lo, ht_hi, ht_eq⟩ := hall t ht
        by_contra hge
        have hlo_eq : t.2.1 = lo := by omega
        have hhi_eq : t.2.2 = hi := by omega
        have h1eq := ht_eq lo (by omega) (by omega)
        have h2eq := ht_eq (hi - 1) (by omega) (by omega)
        rw [getElem!_pos p lo hlo_lt] at h1eq
        rw [getElem!_pos p (hi - 1) hhi1_lt] at h2eq
        rw [h1eq, h2eq] at hlt_ends
        exact lt_irrefl _ (Option.some_lt_some.mp hlt_ends)
      have hlen_ge2 : 2 ≤ runs.length := by
        cases hruns : runs with
        | nil => exact absurd hruns hne
        | cons t₁ rest =>
          cases rest with
          | nil =>
            change runs.head?.map (fun t => t.2.1) = some lo at hhead
            change runs.getLast?.map (fun t => t.2.2) = some hi at hlast
            rw [hruns] at hhead hlast
            simp only [List.head?_cons, Option.map_some, Option.some.injEq,
              List.getLast?_singleton] at hhead hlast
            have hlt_sub := hstrict_len t₁ (by rw [hruns]; exact List.mem_cons_self)
            omega
          | cons _ _ => simp
      -- Children list simplifies cleanly via `hstrict_len`.
      set cs := runs.attach.map fun ⟨(c, a, b), _hmem⟩ =>
        if _hlt : b - a < hi - lo then
          (c, buildPSTreeAux T p a b)
        else
          (c, CompactTrie.leaf p[a]! a (prevEncode (T.drop p[a]!)).length)
      have hnode_eq :
          (have u := prevEncode (T.drop p[lo]!);
           have v := prevEncode (T.drop p[hi - 1]!);
           have d' := List.lcpLen u v;
           have runs' := splitRuns T p d' lo hi;
           have children := runs'.attach.map fun ⟨(c, a, b), _hmem⟩ =>
             if _hlt : b - a < hi - lo then (c, buildPSTreeAux T p a b)
             else (c, CompactTrie.leaf p[a]! a (prevEncode (T.drop p[a]!)).length);
           CompactTrie.internal d' p[lo]! lo hi children) =
          CompactTrie.internal d p[lo]! lo hi cs := by
        have hgen : ∀ k : ℕ, k = d →
            CompactTrie.internal k p[lo]! lo hi
              ((splitRuns T p k lo hi).attach.map fun ⟨(c, a, b), _hmem⟩ =>
                if _hlt : b - a < hi - lo then (c, buildPSTreeAux T p a b)
                else (c, CompactTrie.leaf p[a]! a (prevEncode (T.drop p[a]!)).length)) =
            CompactTrie.internal d p[lo]! lo hi cs := by
          intro k hk; subst hk; rfl
        exact hgen _ hd_eq
      rw [hnode_eq]
      have hcs_eq : cs = runs.map fun t => (t.1, buildPSTreeAux T p t.2.1 t.2.2) := by
        apply List.ext_getElem
        · simp [cs]
        · intro idx hi1 hi2
          simp only [cs, List.getElem_map, List.getElem_attach]
          have hmem : runs[idx]'(by simpa using hi2) ∈ runs := List.getElem_mem _
          have hlt := hstrict_len (runs[idx]'(by simpa using hi2)) hmem
          rw [dite_eq_left_of_eq_true (eq_true hlt)]
      have hchild_valid :
          ∀ t ∈ runs, ValidPSTree T p t.2.1 t.2.2 (buildPSTreeAux T p t.2.1 t.2.2) := by
        intro t ht
        obtain ⟨ht_lt, ht_lo, ht_hi, _⟩ := hall t ht
        exact ih (t.2.2 - t.2.1) (by have := hstrict_len t ht; omega) ht_lt (by omega) rfl
      have hchild_depth_gt : ∀ t ∈ runs, d < (buildPSTreeAux T p t.2.1 t.2.2).depth := by
        intro t ht
        obtain ⟨ht_lt, ht_lo, ht_hi, ht_eq⟩ := hall t ht
        rw [buildPSTreeAux]
        by_cases hsub : t.2.1 + 1 < t.2.2
        · rw [dite_eq_left_of_eq_true (eq_true hsub)]
          simp only [CompactTrie.depth_internal]
          have h1eq := ht_eq t.2.1 (le_refl _) ht_lt
          have h2eq := ht_eq (t.2.2 - 1) (by omega) (by omega)
          have htake1 := (hpref_all t.2.1 ht_lo (by omega)).2
          have htake2 := (hpref_all (t.2.2 - 1) (by omega) (by omega)).2
          have hlen1 := (hpref_all t.2.1 ht_lo (by omega)).1
          have hlen2 := (hpref_all (t.2.2 - 1) (by omega) (by omega)).1
          have hge : d + 1 ≤ List.lcpLen (prevEncode (T.drop p[t.2.1]!))
              (prevEncode (T.drop p[t.2.2 - 1]!)) := by
            rw [List.le_lcpLen_iff]
            refine ⟨by omega, by omega, ?_⟩
            rw [List.take_succ_eq_append_getElem hlen1, List.take_succ_eq_append_getElem hlen2,
              htake1, htake2]
            congr 1; congr 1
            rw [List.getElem?_eq_getElem hlen1] at h1eq
            rw [List.getElem?_eq_getElem hlen2] at h2eq
            exact Option.some.inj (h1eq.trans h2eq.symm)
          omega
        · rw [dite_eq_right_of_eq_false (eq_false hsub)]
          simp only [CompactTrie.depth_leaf]
          exact (hpref_all t.2.1 ht_lo (by omega)).1
      -- Helper for summing `leafCount` and concatenating `leaves` along a contiguous chain of runs.
      have hchain_props : ∀ l : List (PrevSym β × ℕ × ℕ),
          l ≠ [] →
          (∀ t ∈ l, ValidPSTree T p t.2.1 t.2.2 (buildPSTreeAux T p t.2.1 t.2.2)) →
          l.IsChain (fun a b => a.2.2 = b.2.1) →
          ∀ a₀ b₀, l.head?.map (fun t => t.2.1) = some a₀ →
            l.getLast?.map (fun t => t.2.2) = some b₀ →
            (l.map fun t => (buildPSTreeAux T p t.2.1 t.2.2).leafCount).sum = b₀ - a₀ ∧
            (l.map fun t => (buildPSTreeAux T p t.2.1 t.2.2).leaves).flatten =
              (p.take b₀).drop a₀ := by
        intro l
        induction l with
        | nil => intro h; exact absurd rfl h
        | cons t rest ihr =>
          intro _ hl hch a₀ b₀ hh hl'
          simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hh
          subst hh
          have hv := hl t List.mem_cons_self
          cases rest with
          | nil =>
            simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hl'
            subst hl'
            simp [hv.leafCount_eq, hv.leaves_eq]
          | cons t₂ rest' =>
            have ⟨hlink, hch'⟩ := List.isChain_cons_cons.mp hch
            have hlast' : (t₂ :: rest').getLast?.map (fun x => x.2.2) = some b₀ := by
              simpa [List.getLast?_cons_cons] using hl'
            have hrec := ihr (by simp) (fun q hq => hl q (List.mem_cons_of_mem _ hq)) hch'
              t₂.2.1 b₀ (by simp) hlast'
            have hv2 := hl t₂ (List.mem_cons_of_mem _ List.mem_cons_self)
            have hbounds_t : t.2.1 < t.2.2 := hv.range_valid.1
            have hle_b0 : t₂.2.1 ≤ b₀ := by
              have hlen_rec := congrArg List.length hrec.2
              have hlen_pos : 0 < ((t₂ :: rest').map fun x =>
                  (buildPSTreeAux T p x.2.1 x.2.2).leaves).flatten.length := by
                simp only [List.map_cons, List.flatten_cons, List.length_append, hv2.leaves_eq,
                  List.length_drop, List.length_take]
                have := hv2.range_valid; omega
              rw [hlen_rec, List.length_drop, List.length_take] at hlen_pos
              omega
            refine ⟨?_, ?_⟩
            · rw [List.map_cons, List.sum_cons, hv.leafCount_eq, hrec.1]
              omega
            · rw [List.map_cons, List.flatten_cons, hv.leaves_eq, hrec.2, ← hlink]
              have hsplit_slice : ∀ (xs : List ℕ) (i j k : ℕ), i ≤ j → j ≤ k →
                  (xs.take j).drop i ++ (xs.take k).drop j = (xs.take k).drop i := by
                intro xs i j k hij hjk
                rw [List.drop_take, List.drop_take, List.drop_take]
                have htake_add : ∀ (ys : List ℕ) (a b : ℕ),
                    ys.take a ++ (ys.drop a).take b = ys.take (a + b) := by
                  intro ys a b
                  induction ys generalizing a b with
                  | nil => simp
                  | cons y ys ihy =>
                    cases a with
                    | zero => simp
                    | succ a => simp [Nat.succ_add, ihy a b]
                have h1 := htake_add (xs.drop i) (j - i) (k - j)
                rw [List.drop_drop, show i + (j - i) = j by omega,
                  show j - i + (k - j) = k - i by omega] at h1
                exact h1
              exact hsplit_slice p t.2.1 t.2.2 b₀ (le_of_lt hbounds_t) (hlink ▸ hle_b0)
      obtain ⟨hleaf_sum, hleaves_concat⟩ :=
        hchain_props runs hne hchild_valid hchain lo hi hhead hlast
      refine {
        lo_eq := rfl
        hi_eq := rfl
        core := ?_
      }
      refine ⟨?_, hlo, hhi, ?_, ?_, ⟨lo, le_refl _, hlo, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [CompactTrie.isCompact_internal_iff]
        refine ⟨by rw [hcs_eq, List.length_map]; exact hlen_ge2, fun pair hpair_mem => ?_⟩
        rw [hcs_eq, List.mem_map] at hpair_mem
        obtain ⟨t, ht, rfl⟩ := hpair_mem
        exact (hchild_valid t ht).compact
      · rw [CompactTrie.leafCount_internal, hcs_eq, List.map_map]
        exact hleaf_sum
      · rw [CompactTrie.leaves_internal, hcs_eq, List.map_map]
        exact hleaves_concat
      · intro r hr1 hr2
        obtain ⟨hd_r, ht_r⟩ := hpref_all r hr1 hr2
        rw [getElem!_pos p lo hlo_lt]
        exact ⟨le_of_lt hd_r, ht_r⟩
      · rw [hcs_eq, List.map_map]
        exact hpair
      · rw [hcs_eq, validPSTreeCore_go_iff]
        intro pair hpair_mem
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hpair_mem
        have hv := hchild_valid t ht
        refine ⟨hchild_depth_gt t ht, hv.core, ?_⟩
        intro r hr1 hr2
        rw [hv.lo_eq] at hr1
        rw [hv.hi_eq] at hr2
        exact (hall t ht).2.2.2 r hr1 hr2
      · rw [hcs_eq]
        change runs.head?.map (fun t => t.2.1) = some lo at hhead
        cases hruns : runs with
        | nil => exact absurd hruns hne
        | cons t rest =>
          have hv := hchild_valid t (by rw [hruns]; exact List.mem_cons_self)
          rw [hruns] at hhead
          simpa [hv.lo_eq] using hhead
      · rw [hcs_eq]
        change runs.getLast?.map (fun t => t.2.2) = some hi at hlast
        cases hruns : runs with
        | nil => exact absurd hruns hne
        | cons t rest =>
          rw [hruns] at hlast
          have hgetl : ((t :: rest).map fun x => (x.1, buildPSTreeAux T p x.2.1 x.2.2)).getLast? =
              (t :: rest).getLast?.map fun x => (x.1, buildPSTreeAux T p x.2.1 x.2.2) :=
            List.getLast?_map
          rw [hgetl]
          cases hgl : (t :: rest).getLast? with
          | none => simp [hgl] at hlast
          | some u =>
            have hu_mem : u ∈ runs := by
              rw [hruns]; exact List.mem_of_getLast? hgl
            have hv := hchild_valid u hu_mem
            rw [hgl] at hlast
            simpa [hv.hi_eq] using hlast
      · rw [hcs_eq]
        have hch_map : ∀ l : List (PrevSym β × ℕ × ℕ),
            (∀ t ∈ l, ValidPSTree T p t.2.1 t.2.2 (buildPSTreeAux T p t.2.1 t.2.2)) →
            l.IsChain (fun a b => a.2.2 = b.2.1) →
            (l.map fun t => (t.1, buildPSTreeAux T p t.2.1 t.2.2)).IsChain
              (fun a b => a.2.psaHi = b.2.psaLo) := by
          intro l
          induction l with
          | nil => intro _ _; exact List.IsChain.nil
          | cons a rest ihc =>
            intro hl hcl
            cases rest with
            | nil => exact List.IsChain.singleton _
            | cons b rest' =>
              obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hcl
              have hva := hl a List.mem_cons_self
              have hvb := hl b (List.mem_cons_of_mem _ List.mem_cons_self)
              refine List.isChain_cons_cons.mpr ⟨?_,
                ihc (fun q hq => hl q (List.mem_cons_of_mem _ hq)) hrest⟩
              dsimp only
              rw [hva.hi_eq, hvb.lo_eq, hab]
        exact hch_map runs hchild_valid hchain
    · rw [dite_eq_right_of_eq_false (eq_false h1)]
      have hhi_eq : hi = lo + 1 := by omega
      have hlo_lt : lo < p.length := by omega
      exact {
        lo_eq := rfl
        hi_eq := by simp [CompactTrie.psaHi_leaf, hhi_eq]
        core := ⟨hlo_lt, rfl, rfl⟩
      }

/-- `psTree T` is a valid `PSTree(T)` whenever `HasEndMarker T dollar`. -/
theorem validPSTree_psTree {T : List (PSym α β)} {dollar : β}
    (hend : HasEndMarker T dollar) :
    ValidPSTree T (psa T) 0 T.length (psTree T) :=
  validPSTree_buildPSTreeAux hend (isPSA_psa T) hend.nonempty (by rw [(isPSA_psa T).length_eq])

/-- Boolean classifier for static `PrevSym` symbols. -/
private def prevSymIsStatic : PrevSym β → Bool
  | .static _ => true
  | .dist _ => false

/-- Boolean classifier for distance `PrevSym` symbols. -/
private def prevSymIsDist : PrevSym β → Bool
  | .dist _ => true
  | .static _ => false

/-- Boolean classifier for strictly positive distance `PrevSym` symbols. -/
private def prevSymIsPosDist : PrevSym β → Bool
  | .dist k => decide (0 < k)
  | .static _ => false

/-- **Out-degree bound of `PSTree(T)`**: every node in a valid `PSTree(T)` has at most
`σ + π` children (`main.tex:471` / Cole–Kopelowitz–Lewenstein tray analysis). -/
theorem ValidPSTree.outdeg_le_sigma_add_pi
    {T : List (PSym α β)} {p : List ℕ} (hp : IsPSA T p) {lo hi : ℕ}
    {u : CompactTrie β} (hv : ValidPSTree T p lo hi u) :
    u.children.length ≤ sigma T + pi T := by
  cases u with
  | leaf _ _ _ => simp [CompactTrie.children_leaf]
  | internal d rep lo' hi' cs =>
    obtain ⟨hpair, hch, _, _, _⟩ := hv.children_valid
    have hnodup : (cs.map Prod.fst).Nodup :=
      hpair.imp (fun h => ne_of_lt h)
    have hcard_eq : cs.length = (cs.map Prod.fst).toFinset.card := by
      rw [List.toFinset_card_of_nodup hnodup, List.length_map]
    -- Partition child edge symbols into static symbols (≤ σ) and distance symbols (≤ π).
    set S := (cs.map Prod.fst).toFinset
    let Sstat := S.filter fun sym => prevSymIsStatic sym = true
    let Sdist := S.filter fun sym => prevSymIsDist sym = true
    have hpart : S.card = Sstat.card + Sdist.card := by
      have hunion : S = Sstat ∪ Sdist := by
        ext sym
        simp only [Sstat, Sdist, Finset.mem_union, Finset.mem_filter]
        cases sym <;> simp [prevSymIsStatic, prevSymIsDist]
      have hdisj : Disjoint Sstat Sdist := by
        rw [Finset.disjoint_left]
        intro sym h1 h2
        simp only [Sstat, Sdist, Finset.mem_filter] at h1 h2
        cases sym <;> simp [prevSymIsStatic, prevSymIsDist] at h1 h2
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    -- Helper: child's `psaLo` lies inside `[lo, hi)`.
    have hchild_lo_mem : ∀ pair ∈ cs, lo ≤ pair.2.psaLo ∧ pair.2.psaLo < hi := by
      intro pair hpair_mem
      obtain ⟨_, hcv, _⟩ := hch pair hpair_mem
      have hr_lt := hcv.range_valid.1
      have hr_len : pair.2.psaLo < p.length := lt_of_lt_of_le hr_lt hcv.range_valid.2
      have hmem_leaf : p[pair.2.psaLo] ∈ (p.take hi).drop lo := by
        have hle_leaves : pair.2.leaves ⊆ (CompactTrie.internal d rep lo' hi' cs).leaves := by
          intro x hx
          simp only [CompactTrie.leaves_internal, List.mem_flatten, List.mem_map]
          exact ⟨pair.2.leaves, ⟨pair, hpair_mem, rfl⟩, hx⟩
        have hmem_c : p[pair.2.psaLo] ∈ pair.2.leaves := by
          rw [hcv.leaves_eq, List.mem_iff_getElem]
          refine ⟨0, by simp only [List.length_drop, List.length_take]; omega, ?_⟩
          simp [List.getElem_drop, List.getElem_take]
        rw [← hv.leaves_eq]
        exact hle_leaves hmem_c
      obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_leaf
      simp only [List.length_drop, List.length_take, List.getElem_drop,
        List.getElem_take] at hidx hidx_eq
      have hidx_lt : lo + idx < p.length := by omega
      have heq_idx := hp.getElem_inj hidx_lt hr_len hidx_eq
      omega
    -- Part 1: static edge symbols inject into `staticChars T`, so `Sstat.card ≤ sigma T`.
    have hstat_le : Sstat.card ≤ sigma T := by
      have hsub : Sstat ⊆ (staticChars T).image PrevSym.static := by
        intro sym hsym
        have hmemS : sym ∈ S := (Finset.mem_filter.mp hsym).1
        have hcond : prevSymIsStatic sym = true := (Finset.mem_filter.mp hsym).2
        cases sym with
        | dist _ => simp [prevSymIsStatic] at hcond
        | static c =>
          obtain ⟨pair, hpair_mem, hfst⟩ := List.mem_map.mp (List.mem_toFinset.mp hmemS)
          obtain ⟨_, hcv, hsym_eq⟩ := hch pair hpair_mem
          have hr_lt := hcv.range_valid.1
          have hr_len : pair.2.psaLo < p.length := lt_of_lt_of_le hr_lt hcv.range_valid.2
          have hget := hsym_eq pair.2.psaLo (le_refl _) hr_lt
          rw [hfst, getElem!_pos p _ hr_len] at hget
          have hd_lt : d < (prevEncode (T.drop p[pair.2.psaLo])).length := by
            by_contra hge
            rw [List.getElem?_eq_none (not_lt.mp hge)] at hget; cases hget
          rw [List.getElem?_eq_getElem hd_lt, Option.some.injEq, getElem_prevEncode] at hget
          have hidx_T : p[pair.2.psaLo] + d < T.length := by
            rw [length_prevEncode, List.length_drop] at hd_lt
            have := hp.getElem_lt hr_len; omega
          have hTc : T[p[pair.2.psaLo] + d]'hidx_T = .static c := by
            cases hT : (T.drop p[pair.2.psaLo])[d]'(by simpa [length_prevEncode] using hd_lt) with
            | static c' =>
              rw [prevSymAt_static _ _ hT, PrevSym.static.injEq] at hget
              rw [List.getElem_drop] at hT
              exact hT.trans (congrArg PSym.static hget)
            | param x =>
              cases hlp : lastParamPosBefore (T.drop p[pair.2.psaLo]) x d with
              | none => rw [prevSymAt_param_none _ _ hT hlp] at hget; cases hget
              | some j => rw [prevSymAt_param_some _ _ hT hlp] at hget; cases hget
          exact Finset.mem_image.mpr
            ⟨c, mem_staticChars_iff.mpr (hTc ▸ List.getElem_mem hidx_T), rfl⟩
      calc Sstat.card ≤ ((staticChars T).image PrevSym.static).card := Finset.card_le_card hsub
        _ ≤ (staticChars T).card := Finset.card_image_le
        _ = sigma T := rfl
    -- Part 2: distance edge symbols have cardinality ≤ `pi T`.
    have hdist_le : Sdist.card ≤ pi T := by
      obtain ⟨r₀, hr₀_lo, hr₀_hi, hr₀_eq⟩ := hv.repLeaf_mem
      simp only [CompactTrie.repLeaf_internal] at hr₀_eq
      have hr₀_lt : r₀ < p.length := lt_of_lt_of_le hr₀_hi hv.range_valid.2
      have hrep_lt : rep < T.length := by
        rw [← hr₀_eq, getElem!_pos p r₀ hr₀_lt]; exact hp.getElem_lt hr₀_lt
      have hd_le_rep : d ≤ (prevEncode (T.drop rep)).length := by
        have := (hv.common_prefix r₀ hr₀_lo hr₀_hi).1
        simp only [CompactTrie.depth_internal] at this
        rwa [hr₀_eq] at this
      have hrep_d : rep + d ≤ T.length := by
        rw [length_prevEncode, List.length_drop] at hd_le_rep; omega
      let v := (T.drop rep).take d
      have hv_len : v.length = d := by simp [v, List.length_take, List.length_drop]; omega
      have hsub_v : paramChars v ⊆ paramChars T := fun x hx =>
        mem_paramChars_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take
          (mem_paramChars_iff.mp hx)))
      have hv_pi : (paramChars v).card ≤ pi T := Finset.card_le_card hsub_v
      let Spos := Sdist.filter fun sym => prevSymIsPosDist sym = true
      -- Map each `.dist k ∈ Spos` (`k > 0`) to a parameter `y ∈ paramChars v` whose last occurrence
      -- in `v` is at `d - k`.
      have hSpos_le : Spos.card ≤ (paramChars v).card := by
        let img : Finset (PrevSym β) :=
          (paramChars v).image fun y => PrevSym.dist (d - (lastParamPosBefore v y d).getD 0)
        have hsub : Spos ⊆ img := by
          intro sym hsym
          have hmemD : sym ∈ Sdist := (Finset.mem_filter.mp hsym).1
          have hpos_cond : prevSymIsPosDist sym = true := (Finset.mem_filter.mp hsym).2
          have hmemS : sym ∈ S := (Finset.mem_filter.mp hmemD).1
          cases sym with
          | static _ => simp [prevSymIsPosDist] at hpos_cond
          | dist k =>
            have hkpos : 0 < k := by simpa [prevSymIsPosDist] using hpos_cond
            obtain ⟨pair, hpair_mem, hfst⟩ := List.mem_map.mp (List.mem_toFinset.mp hmemS)
            obtain ⟨_, hcv, hsym_eq⟩ := hch pair hpair_mem
            have hr_lt := hcv.range_valid.1
            have hr_len : pair.2.psaLo < p.length := lt_of_lt_of_le hr_lt hcv.range_valid.2
            obtain ⟨hr_in_lo, hr_in_hi⟩ := hchild_lo_mem pair hpair_mem
            have hget := hsym_eq pair.2.psaLo (le_refl _) hr_lt
            rw [hfst, getElem!_pos p _ hr_len] at hget
            set i := p[pair.2.psaLo]
            have hd_lt_i : d < (prevEncode (T.drop i)).length := by
              by_contra hge
              rw [List.getElem?_eq_none (not_lt.mp hge)] at hget; cases hget
            rw [List.getElem?_eq_getElem hd_lt_i, Option.some.injEq, getElem_prevEncode] at hget
            obtain ⟨x, hxi, _, hcase⟩ := eq_of_prevSymAt_eq_dist
              (by simpa [length_prevEncode] using hd_lt_i) hget
            rcases hcase with rfl | ⟨hkle, hxprev⟩
            · omega
            have hlp_i : lastParamPosBefore (T.drop i) x d = some (d - k) := by
              cases hlp : lastParamPosBefore (T.drop i) x d with
              | none =>
                rw [prevSymAt_param_none _ _ hxi hlp] at hget
                have := PrevSym.dist.inj hget; omega
              | some j =>
                rw [prevSymAt_param_some _ _ hxi hlp] at hget
                have hjlt := (lastParamPosBefore_eq_some_iff.mp hlp).1
                have hk_eq := PrevSym.dist.inj hget
                congr 1; omega
            have hlp_take : lastParamPosBefore ((T.drop i).take d) x d = some (d - k) := by
              rw [lastParamPosBefore_take (le_refl d), hlp_i]
            have hprev_eq : prevEncode ((T.drop i).take d) = prevEncode v := by
              have hc := (hv.common_prefix pair.2.psaLo hr_in_lo hr_in_hi).2
              simp only [CompactTrie.depth_internal, CompactTrie.repLeaf_internal] at hc
              rw [getElem!_pos p _ hr_len] at hc
              rw [prevEncode_take, prevEncode_take]
              exact hc
            obtain ⟨g, hg_eq⟩ :=
              pmatch_iff_perm_param.mp (prevEncode_eq_iff_pmatch.mp hprev_eq.symm)
            have hlt_dk : d - k < ((T.drop i).take d).length := by
              rw [List.length_take, List.length_drop]
              rw [length_prevEncode, List.length_drop] at hd_lt_i
              omega
            have hget_dk : ((T.drop i).take d)[d - k]'hlt_dk = .param x := by
              rw [List.getElem_take]; exact hxprev
            have hgx_mem : g x ∈ paramChars v := by
              rw [mem_paramChars_iff, hg_eq]
              have : (((T.drop i).take d).map (PSym.rename g))[d - k]'(by
                  rw [List.length_map]; exact hlt_dk) = .param (g x) := by
                rw [List.getElem_map, hget_dk]; rfl
              exact this ▸ List.getElem_mem _
            refine Finset.mem_image.mpr ⟨g x, hgx_mem, ?_⟩
            rw [hg_eq, lastParamPosBefore_map_rename, hlp_take]
            simp only [Option.getD_some, PrevSym.dist.injEq]
            omega
        calc Spos.card ≤ img.card := Finset.card_le_card hsub
          _ ≤ (paramChars v).card := Finset.card_image_le
      by_cases hzero : PrevSym.dist 0 ∈ Sdist
      · -- If `.dist 0 ∈ Sdist`, some suffix at depth `d` introduces a fresh parameter in `Π_T`.
        have hv_strict : (paramChars v).card < pi T := by
          have hmemS := (Finset.mem_filter.mp hzero).1
          obtain ⟨pair, hpair_mem, hfst⟩ := List.mem_map.mp (List.mem_toFinset.mp hmemS)
          obtain ⟨_, hcv, hsym_eq⟩ := hch pair hpair_mem
          have hr_lt := hcv.range_valid.1
          have hr_len : pair.2.psaLo < p.length := lt_of_lt_of_le hr_lt hcv.range_valid.2
          obtain ⟨hr_in_lo, hr_in_hi⟩ := hchild_lo_mem pair hpair_mem
          have hget := hsym_eq pair.2.psaLo (le_refl _) hr_lt
          rw [hfst, getElem!_pos p _ hr_len] at hget
          set i := p[pair.2.psaLo]
          have hd_lt_i : d < (prevEncode (T.drop i)).length := by
            by_contra hge
            rw [List.getElem?_eq_none (not_lt.mp hge)] at hget; cases hget
          rw [List.getElem?_eq_getElem hd_lt_i, Option.some.injEq, getElem_prevEncode] at hget
          have hi_d : i + d < T.length := by
            rw [length_prevEncode, List.length_drop] at hd_lt_i
            have := hp.getElem_lt hr_len; omega
          obtain ⟨x, hxi, _, _⟩ := eq_of_prevSymAt_eq_dist
            (by simpa [length_prevEncode] using hd_lt_i) hget
          have hlp_none : lastParamPosBefore (T.drop i) x d = none := by
            cases hlp : lastParamPosBefore (T.drop i) x d with
            | none => rfl
            | some j =>
              rw [prevSymAt_param_some _ _ hxi hlp] at hget
              have hjlt := (lastParamPosBefore_eq_some_iff.mp hlp).1
              have := PrevSym.dist.inj hget; omega
          have hx_notin : x ∉ paramChars ((T.drop i).take d) := by
            rw [mem_paramChars_iff]
            intro hmem
            obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
            simp only [List.length_take, List.getElem_take] at hj hjeq
            exact lastParamPosBefore_eq_none_iff.mp hlp_none j
              (lt_of_lt_of_le hj (min_le_left _ _))
              (lt_of_lt_of_le hj (min_le_right _ _)) hjeq
          have hx_in_T : x ∈ paramChars T := by
            rw [mem_paramChars_iff]
            rw [List.getElem_drop] at hxi
            exact hxi ▸ List.getElem_mem hi_d
          have hsub_i : paramChars ((T.drop i).take d) ⊂ paramChars T :=
            Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy => mem_paramChars_iff.mpr
              (List.mem_of_mem_drop (List.mem_of_mem_take (mem_paramChars_iff.mp hy))),
              fun heq => hx_notin (heq ▸ hx_in_T)⟩
          have hprev_eq : prevEncode v = prevEncode ((T.drop i).take d) := by
            have hc := (hv.common_prefix pair.2.psaLo hr_in_lo hr_in_hi).2
            simp only [CompactTrie.depth_internal, CompactTrie.repLeaf_internal] at hc
            rw [getElem!_pos p _ hr_len] at hc
            rw [prevEncode_take, prevEncode_take]
            exact hc.symm
          have hcard_eq_v : (paramChars v).card = (paramChars ((T.drop i).take d)).card := by
            change pi v = pi ((T.drop i).take d)
            rw [← distinctParamCount_eq_pi, ← distinctParamCount_eq_pi]
            exact distinctParamCount_eq_of_pmatch (prevEncode_eq_iff_pmatch.mp hprev_eq)
          rw [hcard_eq_v, ← card_paramChars]
          exact Finset.card_lt_card hsub_i
        have hSdist_sub : Sdist ⊆ insert (PrevSym.dist 0) Spos := by
          intro sym hsym
          have hcond := (Finset.mem_filter.mp hsym).2
          cases sym with
          | static _ => simp [prevSymIsDist] at hcond
          | dist k =>
            rcases Nat.eq_zero_or_pos k with rfl | hk
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hsym, by
                simp [prevSymIsPosDist, hk]⟩)
        calc Sdist.card ≤ (insert (PrevSym.dist 0) Spos).card := Finset.card_le_card hSdist_sub
          _ ≤ Spos.card + 1 := Finset.card_insert_le _ _
          _ ≤ (paramChars v).card + 1 := Nat.add_le_add_right hSpos_le 1
          _ ≤ pi T := hv_strict
      · have hSdist_eq : Sdist ⊆ Spos := by
          intro sym hsym
          have hcond := (Finset.mem_filter.mp hsym).2
          cases sym with
          | static _ => simp [prevSymIsDist] at hcond
          | dist k =>
            have hk : 0 < k := by
              by_contra h0
              have : k = 0 := by omega
              subst this; exact hzero hsym
            exact Finset.mem_filter.mpr ⟨hsym, by simp [prevSymIsPosDist, hk]⟩
        calc Sdist.card ≤ Spos.card := Finset.card_le_card hSdist_eq
          _ ≤ (paramChars v).card := hSpos_le
          _ ≤ pi T := hv_pi
    simp only [CompactTrie.children_internal]
    omega

end BuildPSTree

end Papers.arxiv_2012_10092
