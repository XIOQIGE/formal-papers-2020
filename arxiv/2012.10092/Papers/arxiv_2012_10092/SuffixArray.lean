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

public import CslibFrontier.Foundations.Data.List.CommonPrefix
public import Papers.arxiv_2012_10092.Spe
import Mathlib.Data.List.Nodup

/-!
# Parameterized Suffix Arrays, LCP Arrays, and Compact Tries (`arXiv:2012.10092`, Section 3)

This module formalizes Definitions 5–8 (carrier level) of Fujisato et al.,
*"The Parameterized Suffix Tray"* (`arXiv:2012.10092`): `PSA(T)` (`IsPSA`, `psa`), `PLCP(T)`
(`plcp`, reusing `List.lcpLen` from `CslibFrontier.Foundations.Data.List.CommonPrefix`),
the `CompactTrie` data type, p-nodes and branching p-nodes, the general tree branching-p-node
bound (`CompactTrie.branchingPNodeCount_mul_le_leafCount`), and the Figure 2 worked example.

## Main definitions

* `Papers.arxiv_2012_10092.IsPSA`, `psa`, `plcp`: parameterized suffix and LCP arrays.
* `Papers.arxiv_2012_10092.CompactTrie`: compact trie carrier for `PSTree(T)`.
* `Papers.arxiv_2012_10092.CompactTrie.isPNode`, `CompactTrie.isBranchingPNode`: p-nodes and
  branching p-nodes (Definition 8, `main.tex:360-364`).

## Main results

* `Papers.arxiv_2012_10092.isPSA_psa`, `IsPSA.unique`, `lcpLen_psa_eq_rangeMin`.
* `Papers.arxiv_2012_10092.CompactTrie.nodeCount_le_two_mul_leafCount_sub_one`.
* `Papers.arxiv_2012_10092.CompactTrie.branchingPNodeCount_mul_le_leafCount`.
* `Papers.arxiv_2012_10092.figure2_psa_plcp_example` (`main.tex:324-345`).
-/

public section

namespace Papers.arxiv_2012_10092

/-! ## Helper: Range-Minimum LCP Identity -/

section LcpRangeMin

/-- For three lexicographically ordered lists `u ≤ v ≤ w`,
`lcpLen u w = min (lcpLen u v) (lcpLen v w)`. -/
theorem lcpLen_eq_min_of_le_of_le {γ : Type*} [LinearOrder γ] {u v w : List γ}
    (huv : u ≤ v) (hvw : v ≤ w) :
    List.lcpLen u w = min (List.lcpLen u v) (List.lcpLen v w) := by
  apply le_antisymm
  · exact le_min (List.lcpLen_le_lcpLen_of_le_of_le_left huv hvw)
      (List.lcpLen_le_lcpLen_of_le_of_le_right huv hvw)
  · rw [List.le_lcpLen_iff]
    have h1 := (List.le_lcpLen_iff (u := u) (v := v)
      (k := min (List.lcpLen u v) (List.lcpLen v w))).mp (min_le_left _ _)
    have h2 := (List.le_lcpLen_iff (u := v) (v := w)
      (k := min (List.lcpLen u v) (List.lcpLen v w))).mp (min_le_right _ _)
    exact ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩

/-- Minimum of a list of natural numbers over the index range `[lo, hi)` (assuming `lo < hi`). -/
def rangeMin (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => f lo
  | k + 1 => min (rangeMin f lo k) (f (lo + k + 1))

theorem rangeMin_zero (f : ℕ → ℕ) (lo : ℕ) : rangeMin f lo 0 = f lo := by
  simp [rangeMin]

theorem rangeMin_succ (f : ℕ → ℕ) (lo k : ℕ) :
    rangeMin f lo (k + 1) = min (rangeMin f lo k) (f (lo + k + 1)) := by
  simp [rangeMin]

theorem rangeMin_le_of_mem (f : ℕ → ℕ) {lo k r : ℕ} (h1 : lo ≤ r) (h2 : r ≤ lo + k) :
    rangeMin f lo k ≤ f r := by
  induction k with
  | zero =>
    obtain rfl : r = lo := by omega
    exact le_refl _
  | succ k ih =>
    rw [rangeMin_succ]
    rcases Nat.lt_or_eq_of_le h2 with hlt | rfl
    · exact le_trans (min_le_left _ _) (ih (by omega))
    · exact min_le_right _ _

theorem le_rangeMin_iff (f : ℕ → ℕ) {lo k m : ℕ} :
    m ≤ rangeMin f lo k ↔ ∀ r, lo ≤ r → r ≤ lo + k → m ≤ f r := by
  induction k with
  | zero =>
    simp only [rangeMin_zero, Nat.add_zero]
    refine ⟨fun h r h1 h2 => ?_, fun h => h lo (le_refl _) (le_refl _)⟩
    obtain rfl : r = lo := by omega
    exact h
  | succ k ih =>
    rw [rangeMin_succ, le_min_iff, ih]
    constructor
    · rintro ⟨h1, h2⟩ r hr1 hr2
      rcases Nat.lt_or_eq_of_le hr2 with hlt | rfl
      · exact h1 r hr1 (by omega)
      · exact h2
    · intro h
      exact ⟨fun r hr1 hr2 => h r hr1 (by omega), h (lo + k + 1) (by omega) (le_refl _)⟩

end LcpRangeMin

/-! ## Definitions 6 & 7: Parameterized Suffix Array (`PSA`) and LCP Array (`PLCP`) -/

section PsaAndPlcp

variable {α β : Type*} [DecidableEq α] [LinearOrder β]

/-- `psa` is the parameterized suffix array `PSA(T)` (Definition 6, `main.tex:315-317`):
a permutation of `{0, …, |T| - 1}` ordering the previous encodings `prev(T[i:])` in strictly
increasing lexicographical order. -/
structure IsPSA (T : List (PSym α β)) (psa : List ℕ) : Prop where
  /-- `psa` contains every 0-indexed suffix starting position of `T` exactly once. -/
  perm : psa.Perm (List.range T.length)
  /-- The `prev`-encoded suffixes listed by `psa` strictly increase lexicographically. -/
  sorted : psa.Pairwise fun i j => prevEncode (T.drop i) < prevEncode (T.drop j)

namespace IsPSA

variable {T : List (PSym α β)} {p : List ℕ}

theorem length_eq (h : IsPSA T p) : p.length = T.length := by
  rw [h.perm.length_eq, List.length_range]

theorem nodup (h : IsPSA T p) : p.Nodup :=
  h.perm.nodup_iff.mpr List.nodup_range

theorem mem_iff (h : IsPSA T p) {i : ℕ} : i ∈ p ↔ i < T.length := by
  rw [h.perm.mem_iff, List.mem_range]

theorem getElem_lt (h : IsPSA T p) {r : ℕ} (hr : r < p.length) : p[r] < T.length :=
  h.mem_iff.mp (List.getElem_mem hr)

theorem getElem_inj (h : IsPSA T p) {r₁ r₂ : ℕ} (h₁ : r₁ < p.length) (h₂ : r₂ < p.length)
    (heq : p[r₁] = p[r₂]) : r₁ = r₂ :=
  h.nodup.getElem_inj_iff.mp heq

theorem prev_lt_prev (h : IsPSA T p) {r₁ r₂ : ℕ} (h12 : r₁ < r₂) (h₂ : r₂ < p.length) :
    prevEncode (T.drop p[r₁]) < prevEncode (T.drop p[r₂]) :=
  List.pairwise_iff_getElem.mp h.sorted r₁ r₂ (by omega) h₂ h12

theorem prev_le_prev (h : IsPSA T p) {r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂) (h₂ : r₂ < p.length) :
    prevEncode (T.drop p[r₁]) ≤ prevEncode (T.drop p[r₂]) := by
  rcases h12.eq_or_lt with rfl | hlt
  · exact le_refl _
  · exact le_of_lt (h.prev_lt_prev hlt h₂)

theorem lt_iff_prev_lt (h : IsPSA T p) {r₁ r₂ : ℕ} (h₁ : r₁ < p.length) (h₂ : r₂ < p.length) :
    r₁ < r₂ ↔ prevEncode (T.drop p[r₁]) < prevEncode (T.drop p[r₂]) := by
  refine ⟨fun hlt => h.prev_lt_prev hlt h₂, fun hlt => not_le.mp fun hge => ?_⟩
  rcases hge.eq_or_lt with rfl | hgt
  · exact lt_irrefl _ hlt
  · exact lt_asymm hlt (h.prev_lt_prev hgt h₁)

/-- `PSA(T)` is unique. -/
theorem unique {p' : List ℕ} (h : IsPSA T p) (h' : IsPSA T p') : p = p' :=
  List.Perm.eq_of_pairwise (le := fun i j => prevEncode (T.drop i) < prevEncode (T.drop j))
    (fun _ _ _ _ hab hba => absurd (lt_trans hab hba) (lt_irrefl _))
    h.sorted h'.sorted (h.perm.trans h'.perm.symm)

/-- Every suffix starting position `i < |T|` appears at some rank in `PSA(T)`. -/
theorem exists_getElem_eq (h : IsPSA T p) {i : ℕ} (hi : i < T.length) :
    ∃ (r : ℕ) (hr : r < p.length), p[r] = i :=
  List.getElem_of_mem (h.mem_iff.mpr hi)

/-- Suffixes sharing a common prefix form a contiguous interval of ranks in `PSA(T)`. -/
theorem prefix_of_le_of_le (h : IsPSA T p) {u : List (PrevSym β)} {a r b : ℕ}
    (har : a ≤ r) (hrb : r ≤ b) (hb : b < p.length)
    (ha : u <+: prevEncode (T.drop p[a])) (hb_pref : u <+: prevEncode (T.drop p[b])) :
    u <+: prevEncode (T.drop p[r]) := by
  have h1 : u.length ≤ List.lcpLen (prevEncode (T.drop p[a])) (prevEncode (T.drop p[b])) := by
    rw [List.le_lcpLen_iff]
    rw [List.prefix_iff_eq_take] at ha hb_pref
    have hla : u.length ≤ (prevEncode (T.drop p[a])).length := by
      have := congrArg List.length ha; rw [List.length_take] at this; omega
    have hlb : u.length ≤ (prevEncode (T.drop p[b])).length := by
      have := congrArg List.length hb_pref; rw [List.length_take] at this; omega
    exact ⟨hla, hlb, ha.symm.trans hb_pref⟩
  have h2 : List.lcpLen (prevEncode (T.drop p[a])) (prevEncode (T.drop p[b])) ≤
      List.lcpLen (prevEncode (T.drop p[a])) (prevEncode (T.drop p[r])) :=
    List.lcpLen_le_lcpLen_of_le_of_le_left (h.prev_le_prev har (by omega))
      (h.prev_le_prev hrb hb)
  have h3 := (List.le_lcpLen_iff (k := u.length)).mp (le_trans h1 h2)
  rw [List.prefix_iff_eq_take] at ha ⊢
  exact ha.trans h3.2.2

end IsPSA

/-- Reference construction of `PSA(T)` by sorting `{0, …, |T| - 1}` according to `prev(T[i:])`. -/
@[expose] def psa (T : List (PSym α β)) : List ℕ :=
  (List.range T.length).mergeSort fun i j =>
    decide (prevEncode (T.drop i) ≤ prevEncode (T.drop j))

private theorem prevEncode_drop_ne_of_ne {T : List (PSym α β)} {i j : ℕ}
    (hi : i < T.length) (hj : j < T.length) (hij : i ≠ j) :
    prevEncode (T.drop i) ≠ prevEncode (T.drop j) := fun heq => by
  have := congrArg List.length heq
  simp only [length_prevEncode, List.length_drop] at this
  omega

/-- `psa T` satisfies `IsPSA T (psa T)`. -/
theorem isPSA_psa (T : List (PSym α β)) : IsPSA T (psa T) := by
  have hperm : (psa T).Perm (List.range T.length) := List.mergeSort_perm _ _
  refine ⟨hperm, ?_⟩
  have hle := List.pairwise_mergeSort (l := List.range T.length)
    (le := fun i j => decide (prevEncode (T.drop i) ≤ prevEncode (T.drop j)))
    (fun _ _ _ hab hbc =>
      decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b => by simp [le_total (prevEncode (T.drop a)) (prevEncode (T.drop b))])
  refine (hle.and (hperm.nodup_iff.mpr List.nodup_range)).imp_of_mem fun {i j} hi hj ⟨hij, hne⟩ =>
    lt_of_le_of_ne (of_decide_eq_true hij) ?_
  rw [hperm.mem_iff, List.mem_range] at hi hj
  exact prevEncode_drop_ne_of_ne hi hj hne

/-- The parameterized LCP array `PLCP(T)` (Definition 7, `main.tex:319-321`):
`PLCP[0] = 0` and for `r > 0`,
`PLCP[r] = List.lcpLen (prev(T[PSA[r-1]:])) (prev(T[PSA[r]:]))`. -/
@[expose] def plcp (T : List (PSym α β)) : List ℕ → List ℕ
  | [] => []
  | i :: rest =>
    0 :: List.zipWith (fun j k => List.lcpLen (prevEncode (T.drop j)) (prevEncode (T.drop k)))
      (i :: rest) rest

@[simp] theorem length_plcp (T : List (PSym α β)) (p : List ℕ) :
    (plcp T p).length = p.length := by
  cases p <;> simp [plcp]

theorem getElem_plcp_zero (T : List (PSym α β)) (p : List ℕ) (h : 0 < (plcp T p).length) :
    (plcp T p)[0] = 0 := by
  cases p with
  | nil => simp at h
  | cons _ _ => rfl

theorem getElem_plcp_of_pos (T : List (PSym α β)) (p : List ℕ) {r : ℕ}
    (hr : r < (plcp T p).length) (hr0 : 0 < r) :
    (plcp T p)[r] =
      List.lcpLen
        (prevEncode (T.drop (p[r - 1]'(by simp only [length_plcp] at hr; omega))))
        (prevEncode (T.drop (p[r]'(by simpa only [length_plcp] using hr)))) := by
  cases p with
  | nil => simp only [length_plcp, List.length_nil] at hr; omega
  | cons i rest =>
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp only [plcp, List.getElem_cons_succ, List.getElem_zipWith, Nat.add_sub_cancel]

/-- **Range-minimum LCP identity on `PSA(T)` / `PLCP(T)`**:
for any `a < b < |PSA|`, the LCP of `prev(T[PSA[a]:])` and `prev(T[PSA[b]:])` equals
`min_{a < r ≤ b} PLCP[r]`. -/
theorem lcpLen_psa_eq_rangeMin {T : List (PSym α β)} {p : List ℕ} (hp : IsPSA T p)
    {a k : ℕ} (hb : a + k + 1 < p.length) :
    List.lcpLen (prevEncode (T.drop p[a])) (prevEncode (T.drop p[a + k + 1])) =
      rangeMin (fun r => (plcp T p)[r]!) (a + 1) k := by
  induction k with
  | zero =>
    rw [rangeMin_zero, getElem!_pos _ _ (by rw [length_plcp]; omega),
      getElem_plcp_of_pos T p (by rw [length_plcp]; omega) (by omega)]
    simp only [Nat.add_zero, Nat.add_sub_cancel]
  | succ k ih =>
    rw [rangeMin_succ]
    have h1 := hp.prev_le_prev (r₁ := a) (r₂ := a + k + 1) (by omega) (by omega)
    have h2 := hp.prev_le_prev (r₁ := a + k + 1) (r₂ := a + (k + 1) + 1) (by omega) hb
    rw [lcpLen_eq_min_of_le_of_le h1 h2, ih (by omega)]
    congr 1
    rw [getElem!_pos _ _ (by rw [length_plcp]; omega),
      getElem_plcp_of_pos T p (by rw [length_plcp]; omega) (by omega)]
    simp only [show a + 1 + k + 1 = a + (k + 1) + 1 by omega,
      show a + (k + 1) + 1 - 1 = a + k + 1 by omega]

end PsaAndPlcp

/-! ## Definition 5: Parameterized Suffix Tree (`PSTree(T)`, `main.tex:299-301`) -/

section PSTree

variable {α β : Type*}

/-- A compact trie node for `PSTree(T)` (`main.tex:299-301`).
Edge labels are represented implicitly in `O(1)` words via `(depth, repLeaf)`, while each child
edge also caches its first branching symbol `PrevSym β` in sorted order. -/
inductive CompactTrie (β : Type*) where
  /-- Leaf storing suffix starting position `suffixPos`, PSA rank `psaLo`, and string depth. -/
  | leaf (suffixPos : ℕ) (psaLo : ℕ) (depth : ℕ) : CompactTrie β
  /-- Internal branching node of string depth `depth`, representative leaf `repLeaf`,
  PSA range `[psaLo, psaHi)`, and child edges `(firstSym, child)`. -/
  | internal (depth : ℕ) (repLeaf : ℕ) (psaLo psaHi : ℕ)
      (children : List (PrevSym β × CompactTrie β)) : CompactTrie β
  deriving Repr

namespace CompactTrie

/-- String depth `|u|` of node `u`. -/
@[expose] def depth : CompactTrie β → ℕ
  | .leaf _ _ d => d
  | .internal d _ _ _ _ => d

/-- Representative leaf suffix index `i` in the subtree rooted at `u`. -/
@[expose] def repLeaf : CompactTrie β → ℕ
  | .leaf pos _ _ => pos
  | .internal _ rep _ _ _ => rep

/-- Left endpoint (inclusive, 0-based) of `u`'s PSA range. -/
@[expose] def psaLo : CompactTrie β → ℕ
  | .leaf _ lo _ => lo
  | .internal _ _ lo _ _ => lo

/-- Right endpoint (exclusive, 0-based) of `u`'s PSA range. -/
@[expose] def psaHi : CompactTrie β → ℕ
  | .leaf _ lo _ => lo + 1
  | .internal _ _ _ hi _ => hi

/-- Child edges `(firstEdgeChar, child)` of `u`. -/
@[expose] def children : CompactTrie β → List (PrevSym β × CompactTrie β)
  | .leaf _ _ _ => []
  | .internal _ _ _ _ cs => cs

@[simp] theorem depth_leaf (pos lo d : ℕ) : (CompactTrie.leaf (β := β) pos lo d).depth = d := rfl
@[simp] theorem depth_internal (d rep lo hi : ℕ) (cs : List (PrevSym β × CompactTrie β)) :
    (CompactTrie.internal d rep lo hi cs).depth = d := rfl
@[simp] theorem repLeaf_leaf (pos lo d : ℕ) :
    (CompactTrie.leaf (β := β) pos lo d).repLeaf = pos := rfl
@[simp] theorem repLeaf_internal (d rep lo hi : ℕ) (cs : List (PrevSym β × CompactTrie β)) :
    (CompactTrie.internal d rep lo hi cs).repLeaf = rep := rfl
@[simp] theorem psaLo_leaf (pos lo d : ℕ) :
    (CompactTrie.leaf (β := β) pos lo d).psaLo = lo := rfl
@[simp] theorem psaLo_internal (d rep lo hi : ℕ) (cs : List (PrevSym β × CompactTrie β)) :
    (CompactTrie.internal d rep lo hi cs).psaLo = lo := rfl
@[simp] theorem psaHi_leaf (pos lo d : ℕ) :
    (CompactTrie.leaf (β := β) pos lo d).psaHi = lo + 1 := rfl
@[simp] theorem psaHi_internal (d rep lo hi : ℕ) (cs : List (PrevSym β × CompactTrie β)) :
    (CompactTrie.internal d rep lo hi cs).psaHi = hi := rfl
@[simp] theorem children_leaf (pos lo d : ℕ) :
    (CompactTrie.leaf (β := β) pos lo d).children = [] := rfl
@[simp] theorem children_internal (d rep lo hi : ℕ) (cs : List (PrevSym β × CompactTrie β)) :
    (CompactTrie.internal d rep lo hi cs).children = cs := rfl

private theorem sizeOf_child_lt {d rep lo hi : ℕ} {cs : List (PrevSym β × CompactTrie β)}
    {p : PrevSym β × CompactTrie β} (hp : p ∈ cs) :
    sizeOf p.2 < sizeOf (CompactTrie.internal d rep lo hi cs) := by
  have hmem : sizeOf p < sizeOf cs := List.sizeOf_lt_of_mem hp
  have h2lt : sizeOf p.2 < sizeOf p := by cases p; simp; omega
  have h3 : sizeOf cs < sizeOf (CompactTrie.internal d rep lo hi cs) := by simp; omega
  omega

/-- Number of leaves in the subtree rooted at `u`. -/
def leafCount : CompactTrie β → ℕ
  | .leaf _ _ _ => 1
  | .internal _ _ _ _ cs => go cs
where
  /-- Sum of `leafCount` over a list of child edges. -/
  go : List (PrevSym β × CompactTrie β) → ℕ
    | [] => 0
    | (_, c) :: rest => leafCount c + go rest

/-- Total number of nodes (leaves + internal) in the subtree rooted at `u`. -/
def nodeCount : CompactTrie β → ℕ
  | .leaf _ _ _ => 1
  | .internal _ _ _ _ cs => 1 + go cs
where
  /-- Sum of `nodeCount` over a list of child edges. -/
  go : List (PrevSym β × CompactTrie β) → ℕ
    | [] => 0
    | (_, c) :: rest => nodeCount c + go rest

/-- Left-to-right list of suffix positions stored at leaves in the subtree rooted at `u`. -/
def leaves : CompactTrie β → List ℕ
  | .leaf pos _ _ => [pos]
  | .internal _ _ _ _ cs => go cs
where
  /-- Concatenation of `leaves` over a list of child edges. -/
  go : List (PrevSym β × CompactTrie β) → List ℕ
    | [] => []
    | (_, c) :: rest => leaves c ++ go rest

/-- Structural compactness predicate: every internal node has at least two children. -/
def IsCompact : CompactTrie β → Prop
  | .leaf _ _ _ => True
  | .internal _ _ _ _ cs => 2 ≤ cs.length ∧ ∀ p ∈ cs, IsCompact p.2
termination_by u => sizeOf u
decreasing_by
  have hmem : sizeOf p < sizeOf cs := List.sizeOf_lt_of_mem ‹_›
  have h2lt : sizeOf p.2 < sizeOf p := by cases p; simp; omega
  simp_wf; omega

private theorem leafCount_go_eq (cs : List (PrevSym β × CompactTrie β)) :
    leafCount.go cs = (cs.map fun p => p.2.leafCount).sum := by
  induction cs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨s, c⟩
    simp [leafCount.go, ih]

private theorem nodeCount_go_eq (cs : List (PrevSym β × CompactTrie β)) :
    nodeCount.go cs = (cs.map fun p => p.2.nodeCount).sum := by
  induction cs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨s, c⟩
    simp [nodeCount.go, ih]

theorem leaves_leaf (pos lo d : ℕ) :
    (CompactTrie.leaf (β := β) pos lo d).leaves = [pos] := by rw [leaves]

theorem leafCount_leaf (pos lo d : ℕ) :
    (CompactTrie.leaf (β := β) pos lo d).leafCount = 1 := by rw [leafCount]

theorem nodeCount_leaf (pos lo d : ℕ) :
    (CompactTrie.leaf (β := β) pos lo d).nodeCount = 1 := by rw [nodeCount]

theorem isCompact_leaf (pos lo d : ℕ) :
    (CompactTrie.leaf (β := β) pos lo d).IsCompact := by rw [IsCompact]; trivial

theorem leaves_internal (d rep lo hi : ℕ) (cs : List (PrevSym β × CompactTrie β)) :
    (CompactTrie.internal d rep lo hi cs).leaves = (cs.map fun p => p.2.leaves).flatten := by
  change leaves.go cs = (cs.map fun p => p.2.leaves).flatten
  induction cs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨s, c⟩
    simp [leaves.go, ih]

theorem leafCount_internal (d rep lo hi : ℕ) (cs : List (PrevSym β × CompactTrie β)) :
    (CompactTrie.internal d rep lo hi cs).leafCount = (cs.map fun p => p.2.leafCount).sum :=
  leafCount_go_eq cs

theorem nodeCount_internal (d rep lo hi : ℕ) (cs : List (PrevSym β × CompactTrie β)) :
    (CompactTrie.internal d rep lo hi cs).nodeCount = 1 + (cs.map fun p => p.2.nodeCount).sum := by
  simp only [nodeCount, nodeCount_go_eq]

theorem isCompact_internal_iff {d rep lo hi : ℕ} {cs : List (PrevSym β × CompactTrie β)} :
    (CompactTrie.internal d rep lo hi cs).IsCompact ↔
      2 ≤ cs.length ∧ ∀ p ∈ cs, p.2.IsCompact := by
  rw [IsCompact]

theorem leafCount_pos : ∀ u : CompactTrie β, IsCompact u → 0 < u.leafCount
  | .leaf _ _ _, _ => Nat.zero_lt_one
  | .internal _ _ _ _ cs, hcomp => by
    obtain ⟨h2, hch⟩ := isCompact_internal_iff.mp hcomp
    match cs with
    | [] => simp at h2
    | (s, c) :: rest =>
      have hmem : (s, c) ∈ (s, c) :: rest := List.mem_cons_self
      have hc : 0 < c.leafCount := leafCount_pos c (hch (s, c) hmem)
      simp only [leafCount, leafCount.go]
      omega
termination_by u => sizeOf u
decreasing_by
  simp_wf; omega

/-- Every compact trie with `L` leaves has at most `2 * L - 1` total nodes. -/
theorem nodeCount_le_two_mul_leafCount_sub_one :
    ∀ u : CompactTrie β, IsCompact u → u.nodeCount ≤ 2 * u.leafCount - 1
  | .leaf _ _ _, _ => by simp [nodeCount, leafCount]
  | .internal _ _ _ _ cs, hcomp => by
    obtain ⟨h2, hch⟩ := isCompact_internal_iff.mp hcomp
    have hsum : ∀ l : List (PrevSym β × CompactTrie β),
        (∀ p ∈ l, IsCompact p.2 ∧ p.2.nodeCount ≤ 2 * p.2.leafCount - 1) →
        nodeCount.go l + l.length ≤ 2 * leafCount.go l := by
      intro l hl
      induction l with
      | nil => simp [nodeCount.go, leafCount.go]
      | cons p rest ih =>
        rcases p with ⟨s, c⟩
        have hpc : IsCompact c ∧ c.nodeCount ≤ 2 * c.leafCount - 1 :=
          hl (s, c) List.mem_cons_self
        have hpos : 0 < c.leafCount := leafCount_pos c hpc.1
        have hrest := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        simp only [nodeCount.go, leafCount.go, List.length_cons]
        omega
    have hcs := hsum cs fun p hp =>
      ⟨hch p hp, nodeCount_le_two_mul_leafCount_sub_one p.2 (hch p hp)⟩
    have hpos : 0 < leafCount.go cs := by
      cases cs with
      | nil => simp at h2
      | cons p rest =>
        rcases p with ⟨s, c⟩
        have hc := leafCount_pos c (hch (s, c) List.mem_cons_self)
        simp only [leafCount.go]; omega
    simp only [nodeCount, leafCount]
    omega
termination_by u => sizeOf u
decreasing_by exact sizeOf_child_lt hp

/-! ### Definition 8: P-nodes, Branching P-nodes, and Lemma 1 (`main.tex:360-364, 412-415`) -/

/-- A node `u` is a **p-node** for threshold `θ = max σ π` iff its subtree has at least `θ` leaves
(Definition 8, `main.tex:360-364`). -/
@[expose] def isPNode (θ : ℕ) (u : CompactTrie β) : Bool :=
  decide (θ ≤ u.leafCount)

/-- Number of children of `u` that are p-nodes for threshold `θ`. -/
@[expose] def pNodeChildCount (θ : ℕ) (u : CompactTrie β) : ℕ :=
  (u.children.filter fun p => p.2.isPNode θ).length

/-- A node `u` is a **branching p-node** iff it is a p-node with at least two p-node children
(Definition 8, `main.tex:360-364`). -/
@[expose] def isBranchingPNode (θ : ℕ) (u : CompactTrie β) : Bool :=
  u.isPNode θ && decide (2 ≤ u.pNodeChildCount θ)

theorem isPNode_eq_decide (θ : ℕ) (u : CompactTrie β) :
    u.isPNode θ = decide (θ ≤ u.leafCount) := rfl

theorem pNodeChildCount_eq_filter_length (θ : ℕ) (u : CompactTrie β) :
    u.pNodeChildCount θ = (u.children.filter fun p => p.2.isPNode θ).length := rfl

theorem isBranchingPNode_eq_decide (θ : ℕ) (u : CompactTrie β) :
    u.isBranchingPNode θ = (u.isPNode θ && decide (2 ≤ u.pNodeChildCount θ)) := rfl

/-- A node `u` is a **minimal (leaf) p-node** iff it is a p-node with zero p-node children. -/
@[expose] def isMinimalPNode (θ : ℕ) (u : CompactTrie β) : Bool :=
  u.isPNode θ && decide (u.pNodeChildCount θ = 0)

/-- Total number of p-nodes in the subtree rooted at `u`. -/
def pNodeCount (θ : ℕ) : CompactTrie β → ℕ
  | .leaf pos lo d => if (CompactTrie.leaf pos lo d : CompactTrie β).isPNode θ then 1 else 0
  | .internal d rep lo hi cs =>
    (if (CompactTrie.internal d rep lo hi cs).isPNode θ then 1 else 0) + go cs
where
  /-- Sum of `pNodeCount` over child edges. -/
  go : List (PrevSym β × CompactTrie β) → ℕ
    | [] => 0
    | (_, c) :: rest => pNodeCount θ c + go rest

/-- Total number of branching p-nodes in the subtree rooted at `u`. -/
def branchingPNodeCount (θ : ℕ) : CompactTrie β → ℕ
  | .leaf _ _ _ => 0
  | .internal d rep lo hi cs =>
    (if (CompactTrie.internal d rep lo hi cs).isBranchingPNode θ then 1 else 0) + go cs
where
  /-- Sum of `branchingPNodeCount` over child edges. -/
  go : List (PrevSym β × CompactTrie β) → ℕ
    | [] => 0
    | (_, c) :: rest => branchingPNodeCount θ c + go rest

/-- Total number of minimal (leaf) p-nodes in the subtree rooted at `u`. -/
def minimalPNodeCount (θ : ℕ) : CompactTrie β → ℕ
  | .leaf pos lo d => if (CompactTrie.leaf pos lo d : CompactTrie β).isPNode θ then 1 else 0
  | .internal d rep lo hi cs =>
    (if (CompactTrie.internal d rep lo hi cs).isMinimalPNode θ then 1 else 0) + go cs
where
  /-- Sum of `minimalPNodeCount` over child edges. -/
  go : List (PrevSym β × CompactTrie β) → ℕ
    | [] => 0
    | (_, c) :: rest => minimalPNodeCount θ c + go rest

theorem pNodeCount_leaf (θ pos lo d : ℕ) :
    (CompactTrie.leaf (β := β) pos lo d).pNodeCount θ =
      if (CompactTrie.leaf (β := β) pos lo d).isPNode θ then 1 else 0 := by rw [pNodeCount]

theorem pNodeCount_internal (θ d rep lo hi : ℕ) (cs : List (PrevSym β × CompactTrie β)) :
    (CompactTrie.internal d rep lo hi cs).pNodeCount θ =
      (if (CompactTrie.internal d rep lo hi cs).isPNode θ then 1 else 0) +
        (cs.map fun p => p.2.pNodeCount θ).sum := by
  rw [pNodeCount]
  congr 1
  induction cs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨s, c⟩
    simp [pNodeCount.go, ih]

theorem branchingPNodeCount_leaf (θ pos lo d : ℕ) :
    (CompactTrie.leaf (β := β) pos lo d).branchingPNodeCount θ = 0 := by
  rw [branchingPNodeCount]

theorem branchingPNodeCount_internal (θ d rep lo hi : ℕ) (cs : List (PrevSym β × CompactTrie β)) :
    (CompactTrie.internal d rep lo hi cs).branchingPNodeCount θ =
      (if (CompactTrie.internal d rep lo hi cs).isBranchingPNode θ then 1 else 0) +
        (cs.map fun p => p.2.branchingPNodeCount θ).sum := by
  rw [branchingPNodeCount]
  congr 1
  induction cs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨s, c⟩
    simp [branchingPNodeCount.go, ih]

/-- If `u` is not a p-node, then no node in its subtree is a p-node (`leafCount` monotonicity). -/
theorem counts_eq_zero_of_not_isPNode (θ : ℕ) :
    ∀ u : CompactTrie β, u.isPNode θ = false →
      u.branchingPNodeCount θ = 0 ∧ u.minimalPNodeCount θ = 0
  | .leaf pos lo d, hf => by simp [branchingPNodeCount, minimalPNodeCount, hf]
  | .internal d rep lo hi cs, hf => by
    have hlt : leafCount.go cs < θ := by
      simp only [isPNode, leafCount] at hf
      exact Nat.lt_of_not_le (of_decide_eq_false hf)
    have hgo : ∀ l : List (PrevSym β × CompactTrie β),
        (∀ p ∈ l, p.2.isPNode θ = false →
          p.2.branchingPNodeCount θ = 0 ∧ p.2.minimalPNodeCount θ = 0) →
        leafCount.go l < θ →
        branchingPNodeCount.go θ l = 0 ∧ minimalPNodeCount.go θ l = 0 := by
      intro l hl hll
      induction l with
      | nil => simp [branchingPNodeCount.go, minimalPNodeCount.go]
      | cons p rest ih =>
        rcases p with ⟨s, c⟩
        simp only [leafCount.go] at hll
        have hcf : c.isPNode θ = false := by
          simp only [isPNode]
          exact decide_eq_false (by omega)
        have hc0 := hl (s, c) List.mem_cons_self hcf
        have hr0 := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) (by omega)
        exact ⟨by simp [branchingPNodeCount.go, hc0.1, hr0.1],
          by simp [minimalPNodeCount.go, hc0.2, hr0.2]⟩
    have hres := hgo cs (fun p hp hpf => counts_eq_zero_of_not_isPNode θ p.2 hpf) hlt
    exact ⟨by simp [branchingPNodeCount, isBranchingPNode, hf, hres.1],
      by simp [minimalPNodeCount, isMinimalPNode, hf, hres.2]⟩
termination_by u => sizeOf u
decreasing_by exact sizeOf_child_lt hp

/-- Every minimal p-node has at least `θ` leaves and distinct minimal p-nodes have disjoint
subtrees, so `minimalPNodeCount θ u * θ ≤ u.leafCount`. -/
theorem minimalPNodeCount_mul_le_leafCount (θ : ℕ) :
    ∀ u : CompactTrie β, u.minimalPNodeCount θ * θ ≤ u.leafCount
  | .leaf pos lo d => by
    by_cases h : (CompactTrie.leaf pos lo d : CompactTrie β).isPNode θ = true
    · have hle : θ ≤ 1 := by
        simp only [isPNode, leafCount] at h
        exact of_decide_eq_true h
      simp [minimalPNodeCount, h, leafCount, hle]
    · simp only [Bool.not_eq_true] at h
      simp [minimalPNodeCount, h]
  | .internal d rep lo hi cs => by
    by_cases hmin : (CompactTrie.internal d rep lo hi cs).isMinimalPNode θ = true
    · have hmin' := hmin
      simp only [isMinimalPNode, Bool.and_eq_true, isPNode, pNodeChildCount, children,
        leafCount] at hmin'
      have hp : θ ≤ leafCount.go cs := of_decide_eq_true hmin'.1
      have h0ch : (cs.filter fun p => p.2.isPNode θ).length = 0 := of_decide_eq_true hmin'.2
      have hallf : ∀ p ∈ cs, p.2.isPNode θ = false := by
        intro p hp_mem
        by_contra hne
        have htrue : p.2.isPNode θ = true := by cases h' : p.2.isPNode θ <;> simp_all
        have hmem_f : p ∈ cs.filter fun q => q.2.isPNode θ :=
          List.mem_filter.mpr ⟨hp_mem, htrue⟩
        have hpos : 0 < (cs.filter fun q => q.2.isPNode θ).length :=
          List.length_pos_of_mem hmem_f
        omega
      have hgo0 : ∀ l : List (PrevSym β × CompactTrie β),
          (∀ p ∈ l, p.2.minimalPNodeCount θ = 0) → minimalPNodeCount.go θ l = 0 := by
        intro l hl
        induction l with
        | nil => rfl
        | cons p rest ih =>
          rcases p with ⟨s, c⟩
          simp [minimalPNodeCount.go, hl (s, c) List.mem_cons_self,
            ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
      have hcs0 : minimalPNodeCount.go θ cs = 0 :=
        hgo0 cs fun p hp_mem => (counts_eq_zero_of_not_isPNode θ p.2 (hallf p hp_mem)).2
      rw [minimalPNodeCount, hmin]
      simp only [↓reduceIte, hcs0, Nat.add_zero, Nat.one_mul, leafCount]
      exact hp
    · simp only [Bool.not_eq_true] at hmin
      have hsum : ∀ l : List (PrevSym β × CompactTrie β),
          (∀ p ∈ l, p.2.minimalPNodeCount θ * θ ≤ p.2.leafCount) →
          minimalPNodeCount.go θ l * θ ≤ leafCount.go l := by
        intro l hl
        induction l with
        | nil => simp [minimalPNodeCount.go, leafCount.go]
        | cons p rest ih =>
          rcases p with ⟨s, c⟩
          have hc : c.minimalPNodeCount θ * θ ≤ c.leafCount := hl (s, c) List.mem_cons_self
          have hr := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
          simp only [minimalPNodeCount.go, leafCount.go, Nat.add_mul]
          omega
      have hcs := hsum cs fun p hp => minimalPNodeCount_mul_le_leafCount θ p.2
      rw [minimalPNodeCount, hmin]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, leafCount]
      exact hcs
termination_by u => sizeOf u
decreasing_by exact sizeOf_child_lt hp

/-- In the induced tree of p-nodes, every branching p-node increases the number of minimal p-nodes
by at least `1`: if `u` is a p-node, then `branchingPNodeCount θ u + 1 ≤ minimalPNodeCount θ u`. -/
theorem branchingPNodeCount_add_one_le_minimalPNodeCount (θ : ℕ) :
    ∀ u : CompactTrie β, u.isPNode θ = true →
      u.branchingPNodeCount θ + 1 ≤ u.minimalPNodeCount θ
  | .leaf pos lo d, hp => by
    simp [branchingPNodeCount, minimalPNodeCount, hp]
  | .internal d rep lo hi cs, hp => by
    have hsum : ∀ l : List (PrevSym β × CompactTrie β),
        (∀ p ∈ l, p.2.isPNode θ = true →
          p.2.branchingPNodeCount θ + 1 ≤ p.2.minimalPNodeCount θ) →
        branchingPNodeCount.go θ l + (l.filter fun p => p.2.isPNode θ).length ≤
          minimalPNodeCount.go θ l := by
      intro l hl
      induction l with
      | nil => simp [branchingPNodeCount.go, minimalPNodeCount.go]
      | cons p rest ih =>
        rcases p with ⟨s, c⟩
        have hr := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        by_cases hc : c.isPNode θ = true
        · have hcc : c.branchingPNodeCount θ + 1 ≤ c.minimalPNodeCount θ :=
            hl (s, c) List.mem_cons_self hc
          simp only [branchingPNodeCount.go, minimalPNodeCount.go, List.filter_cons, hc, ↓reduceIte,
            List.length_cons]
          omega
        · simp only [Bool.not_eq_true] at hc
          have h0 := counts_eq_zero_of_not_isPNode θ c hc
          simp only [branchingPNodeCount.go, minimalPNodeCount.go, List.filter_cons, hc,
            Bool.false_eq_true, ↓reduceIte, h0.1, h0.2, Nat.zero_add]
          exact hr
    have hcs := hsum cs fun p hp_mem hpt =>
      branchingPNodeCount_add_one_le_minimalPNodeCount θ p.2 hpt
    set k := (cs.filter fun p => p.2.isPNode θ).length
    have hmin_eq : (CompactTrie.internal d rep lo hi cs).isMinimalPNode θ = decide (k = 0) := by
      simp only [isMinimalPNode, hp, Bool.true_and, pNodeChildCount, children]; rfl
    have hbr_eq : (CompactTrie.internal d rep lo hi cs).isBranchingPNode θ = decide (2 ≤ k) := by
      simp only [isBranchingPNode, hp, Bool.true_and, pNodeChildCount, children]; rfl
    rw [branchingPNodeCount, minimalPNodeCount, hbr_eq, hmin_eq]
    by_cases hk0 : k = 0
    · simp only [hk0, decide_true, ↓reduceIte, show decide (2 ≤ 0) = false by decide,
        Bool.false_eq_true]
      omega
    · by_cases hk2 : 2 ≤ k
      · simp [hk0, hk2]; omega
      · simp [hk0, hk2]; omega
termination_by u => sizeOf u
decreasing_by
  have hmem : sizeOf p < sizeOf cs := List.sizeOf_lt_of_mem hp_mem
  have h2lt : sizeOf p.2 < sizeOf p := by cases p; simp; omega
  simp_wf; omega

/-- General tree bound for Lemma 1 (`main.tex:412-415`): for any `CompactTrie` and any
threshold `θ`, `branchingPNodeCount θ u * θ ≤ u.leafCount`. -/
theorem branchingPNodeCount_mul_le_leafCount (θ : ℕ) (u : CompactTrie β) :
    u.branchingPNodeCount θ * θ ≤ u.leafCount := by
  by_cases hp : u.isPNode θ = true
  · have h1 := branchingPNodeCount_add_one_le_minimalPNodeCount θ u hp
    have h2 := minimalPNodeCount_mul_le_leafCount θ u
    exact le_trans (Nat.mul_le_mul_right θ (by omega)) h2
  · simp only [Bool.not_eq_true] at hp
    rw [(counts_eq_zero_of_not_isPNode θ u hp).1, Nat.zero_mul]
    exact Nat.zero_le _

end CompactTrie

end PSTree

/-! ## Worked Example: Figure 2 (`main.tex:324-345`) -/

section Figure2Example

/-- **Figure 2 (`main.tex:324-345`)**: for `T = zAxAyyxyAxxy$` over `Σ = {A, $}`, `Π = {x, y, z}`,
`PSA(T)` (0-indexed; +1 gives 1-indexed `[6, 7, 11, 5, 10, 3, 8, 1, 12, 4, 9, 2, 13]`) and
`PLCP(T)` (`[0, 2, 2, 1, 3, 1, 5, 3, 1, 0, 4, 2, 0]`) match the table in Figure 2 verbatim. -/
theorem figure2_psa_plcp_example :
    let x : PSym (Fin 3) (Fin 2) := .param 0
    let y : PSym (Fin 3) (Fin 2) := .param 1
    let z : PSym (Fin 3) (Fin 2) := .param 2
    let A : PSym (Fin 3) (Fin 2) := .static 0
    let dol : PSym (Fin 3) (Fin 2) := .static 1
    let T := [z, A, x, A, y, y, x, y, A, x, x, y, dol]
    HasEndMarker T 1 ∧
    psa T = [5, 6, 10, 4, 9, 2, 7, 0, 11, 3, 8, 1, 12] ∧
    plcp T (psa T) = [0, 2, 2, 1, 3, 1, 5, 3, 1, 0, 4, 2, 0] ∧
    sigma T = 2 ∧
    pi T = 3 := by
  intro x y z A dol T
  have hend : HasEndMarker T 1 :=
    { dollar_max := fun c => Fin.le_def.mpr (Nat.le_of_lt_succ c.isLt)
      nonempty := by decide
      last_eq := by decide
      unique_at_end := fun j hj => by
        rcases (by simp only [T, List.length_cons, List.length_nil] at hj; omega :
            j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
            j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [T, x, y, z, A, dol] }
  have hpsa : psa T = [5, 6, 10, 4, 9, 2, 7, 0, 11, 3, 8, 1, 12] := by
    apply (isPSA_psa T).unique
    exact ⟨by decide, by decide⟩
  have hplcp : plcp T (psa T) = [0, 2, 2, 1, 3, 1, 5, 3, 1, 0, 4, 2, 0] := by
    rw [hpsa]
    simp only [plcp, List.zipWith]
    have hlcp : ∀ (a b : ℕ) (k : ℕ),
        (prevEncode (T.drop a)).take k = (prevEncode (T.drop b)).take k →
        (prevEncode (T.drop a))[k]? ≠ (prevEncode (T.drop b))[k]? →
        k ≤ (prevEncode (T.drop a)).length → k ≤ (prevEncode (T.drop b)).length →
        List.lcpLen (prevEncode (T.drop a)) (prevEncode (T.drop b)) = k := by
      intro a b k htake hne hla hlb
      have hge : k ≤ List.lcpLen (prevEncode (T.drop a)) (prevEncode (T.drop b)) :=
        List.le_lcpLen_iff.mpr ⟨hla, hlb, htake⟩
      by_contra hneq
      have hlt : k + 1 ≤ List.lcpLen (prevEncode (T.drop a)) (prevEncode (T.drop b)) := by omega
      obtain ⟨h1, h2, h3⟩ := List.le_lcpLen_iff.mp hlt
      have hget := congrArg (fun l => l[k]?) h3
      rw [List.getElem?_take_of_lt (Nat.lt_succ_self k),
        List.getElem?_take_of_lt (Nat.lt_succ_self k)] at hget
      exact hne hget
    apply congrArg (List.cons 0)
    repeat (first | rfl |
      apply congrArg₂ List.cons
        (hlcp _ _ _ (by decide) (by decide) (by decide) (by decide)))
  have hsig : sigma T = 2 := by
    have hset : staticChars T = Finset.univ := by
      ext c
      simp only [Finset.mem_univ, iff_true, mem_staticChars_iff, T, x, y, z, A, dol]
      rcases (by omega : c.val = 0 ∨ c.val = 1) with h0 | h1
      · have : c = 0 := Fin.ext h0; subst this; simp
      · have : c = 1 := Fin.ext h1; subst this; simp
    rw [← card_staticChars, hset, Finset.card_univ, Fintype.card_fin]
  have hpi : pi T = 3 := by
    have hset : paramChars T = Finset.univ := by
      ext p
      simp only [Finset.mem_univ, iff_true, mem_paramChars_iff, T, x, y, z, A, dol]
      rcases (by omega : p.val = 0 ∨ p.val = 1 ∨ p.val = 2) with h0 | h1 | h2
      · have : p = 0 := Fin.ext h0; subst this; simp
      · have : p = 1 := Fin.ext h1; subst this; simp
      · have : p = 2 := Fin.ext h2; subst this; simp
    rw [← card_paramChars, hset, Finset.card_univ, Fintype.card_fin]
  exact ⟨hend, hpsa, hplcp, hsig, hpi⟩

end Figure2Example

end Papers.arxiv_2012_10092
