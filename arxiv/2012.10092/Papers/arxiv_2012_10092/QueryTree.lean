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

public import Papers.arxiv_2012_10092.StaticDict
public import Papers.arxiv_2012_10092.PsaSearch
import Mathlib.Tactic.Ring

/-!
# Array-Backed Tray Tree and Edge Matching (`arXiv:2012.10092`, Section 4 Helpers)

This helper module provides the array-backed `QueryTrayTree` representation supporting `O(1)`
indexed child transitions, compact-trie child-chain partition and non-p-node subrange-width
bounds, and the `O(rem)` RAM edge-label matcher `matchEdgeM` used by `Query.lean`.

## Main definitions

* `Papers.arxiv_2012_10092.QueryTrayTree`: array-backed mirror of `TrayTree`.
* `Papers.arxiv_2012_10092.matchEdgeM`: `O(target - pos)` RAM edge-label matcher.

## Main results

* `Papers.arxiv_2012_10092.chain_partition_props`: contiguous child-chain partition properties.
* `Papers.arxiv_2012_10092.sum_nonPNode_sublist_le_sq`: `(π + σ)^2` subrange width bound.
* `Papers.arxiv_2012_10092.matchEdgeM_spec`: exactness and step bound for `matchEdgeM`.
-/

public section

namespace Papers.arxiv_2012_10092

/-! ## Array-Backed `QueryTrayTree` for `O(1)` Indexed Child Access -/

section QueryTrayTreeDef

variable {β : Type*}

/-- Array-backed mirror of `TrayTree` storing child edges in an `Array` so p-array and
unique-p-child indices resolve in `O(1)` RAM time. -/
inductive QueryTrayTree (β : Type*) where
  /-- Leaf storing suffix position, PSA rank, and depth. -/
  | leaf (suffixPos : ℕ) (psaLo : ℕ) (depth : ℕ) : QueryTrayTree β
  /-- Internal node with PSA range `[psaLo, psaHi)`, p-node flags, optional p-array, optional
  unique p-node child pointer, and `O(1)`-indexable child array. -/
  | internal (depth : ℕ) (repLeaf : ℕ) (psaLo psaHi : ℕ)
      (isPNode : Bool) (isBranching : Bool)
      (pArray : Option (Array (Option ℕ)))
      (uniquePChild : Option (PrevSym β × ℕ))
      (children : Array (PrevSym β × QueryTrayTree β)) : QueryTrayTree β
  deriving Repr

namespace QueryTrayTree

/-- String depth of a `QueryTrayTree` node. -/
@[expose] def depth : QueryTrayTree β → ℕ
  | .leaf _ _ d => d
  | .internal d _ _ _ _ _ _ _ _ => d

/-- Representative suffix starting position of a `QueryTrayTree` node. -/
@[expose] def repLeaf : QueryTrayTree β → ℕ
  | .leaf pos _ _ => pos
  | .internal _ rep _ _ _ _ _ _ _ => rep

/-- Left endpoint of the node's PSA range `[psaLo, psaHi)`. -/
@[expose] def psaLo : QueryTrayTree β → ℕ
  | .leaf _ lo _ => lo
  | .internal _ _ lo _ _ _ _ _ _ => lo

/-- Right endpoint (exclusive) of the node's PSA range `[psaLo, psaHi)`. -/
@[expose] def psaHi : QueryTrayTree β → ℕ
  | .leaf _ lo _ => lo + 1
  | .internal _ _ _ hi _ _ _ _ _ => hi

@[simp] theorem depth_leaf (pos lo d : ℕ) : (QueryTrayTree.leaf (β := β) pos lo d).depth = d := rfl
@[simp] theorem depth_internal (d rep lo hi : ℕ) (isP isBr : Bool)
    (pArr : Option (Array (Option ℕ))) (uChild : Option (PrevSym β × ℕ))
    (cs : Array (PrevSym β × QueryTrayTree β)) :
    (QueryTrayTree.internal d rep lo hi isP isBr pArr uChild cs).depth = d := rfl
@[simp] theorem repLeaf_leaf (pos lo d : ℕ) :
    (QueryTrayTree.leaf (β := β) pos lo d).repLeaf = pos := rfl
@[simp] theorem repLeaf_internal (d rep lo hi : ℕ) (isP isBr : Bool)
    (pArr : Option (Array (Option ℕ))) (uChild : Option (PrevSym β × ℕ))
    (cs : Array (PrevSym β × QueryTrayTree β)) :
    (QueryTrayTree.internal d rep lo hi isP isBr pArr uChild cs).repLeaf = rep := rfl
@[simp] theorem psaLo_leaf (pos lo d : ℕ) :
    (QueryTrayTree.leaf (β := β) pos lo d).psaLo = lo := rfl
@[simp] theorem psaLo_internal (d rep lo hi : ℕ) (isP isBr : Bool)
    (pArr : Option (Array (Option ℕ))) (uChild : Option (PrevSym β × ℕ))
    (cs : Array (PrevSym β × QueryTrayTree β)) :
    (QueryTrayTree.internal d rep lo hi isP isBr pArr uChild cs).psaLo = lo := rfl
@[simp] theorem psaHi_leaf (pos lo d : ℕ) :
    (QueryTrayTree.leaf (β := β) pos lo d).psaHi = lo + 1 := rfl
@[simp] theorem psaHi_internal (d rep lo hi : ℕ) (isP isBr : Bool)
    (pArr : Option (Array (Option ℕ))) (uChild : Option (PrevSym β × ℕ))
    (cs : Array (PrevSym β × QueryTrayTree β)) :
    (QueryTrayTree.internal d rep lo hi isP isBr pArr uChild cs).psaHi = hi := rfl

/-- Convert a `QueryTrayTree` back to the list-backed `TrayTree`. -/
def toTrayTree : QueryTrayTree β → TrayTree β
  | .leaf pos lo d => .leaf pos lo d
  | .internal d rep lo hi isP isBr pArr uChild cs =>
    .internal d rep lo hi isP isBr pArr uChild
      (cs.toList.attach.map fun ⟨p, _⟩ => (p.1, toTrayTree p.2))
termination_by t => sizeOf t
decreasing_by
  have h1 : sizeOf p < sizeOf cs.toList := List.sizeOf_lt_of_mem ‹_›
  have h2 : sizeOf p.2 < sizeOf p := by cases p; simp
  have h3 : sizeOf cs.toList < sizeOf cs := by cases cs; simp
  simp_wf; omega

/-- Convert a list-backed `TrayTree` into an array-backed `QueryTrayTree`. -/
def ofTrayTree : TrayTree β → QueryTrayTree β
  | .leaf pos lo d => .leaf pos lo d
  | .internal d rep lo hi isP isBr pArr uChild cs =>
    .internal d rep lo hi isP isBr pArr uChild
      (cs.attach.map fun ⟨p, _⟩ => (p.1, ofTrayTree p.2)).toArray
termination_by t => sizeOf t
decreasing_by
  have h1 : sizeOf p < sizeOf cs := List.sizeOf_lt_of_mem ‹_›
  have h2 : sizeOf p.2 < sizeOf p := by cases p; simp
  simp_wf; omega

/-- Explicit word-space accounting of `QueryTrayTree` (matches `TrayTree.spaceWords`). -/
def spaceWords : QueryTrayTree β → ℕ
  | .leaf _ _ _ => 3
  | .internal _ _ _ _ _ _ pArr _ cs =>
    7 + cs.size + (pArr.map Array.size).getD 0 +
      (cs.toList.attach.map fun ⟨p, _⟩ => spaceWords p.2).sum
termination_by t => sizeOf t
decreasing_by
  have h1 : sizeOf p < sizeOf cs.toList := List.sizeOf_lt_of_mem ‹_›
  have h2 : sizeOf p.2 < sizeOf p := by cases p; simp
  have h3 : sizeOf cs.toList < sizeOf cs := by cases cs; simp
  simp_wf; omega

theorem toTrayTree_leaf (pos lo d : ℕ) :
    (QueryTrayTree.leaf pos lo d : QueryTrayTree β).toTrayTree = .leaf pos lo d := by
  rw [toTrayTree]

theorem toTrayTree_internal (d rep lo hi : ℕ) (isP isBr : Bool)
    (pArr : Option (Array (Option ℕ))) (uChild : Option (PrevSym β × ℕ))
    (cs : Array (PrevSym β × QueryTrayTree β)) :
    (QueryTrayTree.internal d rep lo hi isP isBr pArr uChild cs).toTrayTree =
      .internal d rep lo hi isP isBr pArr uChild
        (cs.toList.map fun p => (p.1, p.2.toTrayTree)) := by
  rw [toTrayTree]
  congr 1
  apply List.ext_getElem <;> simp

theorem ofTrayTree_leaf (pos lo d : ℕ) :
    ofTrayTree (TrayTree.leaf pos lo d : TrayTree β) = .leaf pos lo d := by
  rw [ofTrayTree]

theorem ofTrayTree_internal (d rep lo hi : ℕ) (isP isBr : Bool)
    (pArr : Option (Array (Option ℕ))) (uChild : Option (PrevSym β × ℕ))
    (cs : List (PrevSym β × TrayTree β)) :
    ofTrayTree (TrayTree.internal d rep lo hi isP isBr pArr uChild cs) =
      .internal d rep lo hi isP isBr pArr uChild
        (cs.map fun p => (p.1, ofTrayTree p.2)).toArray := by
  rw [ofTrayTree]
  congr 2
  apply List.ext_getElem <;> simp

theorem spaceWords_leaf (pos lo d : ℕ) :
    (QueryTrayTree.leaf pos lo d : QueryTrayTree β).spaceWords = 3 := by
  rw [spaceWords]

theorem spaceWords_internal (d rep lo hi : ℕ) (isP isBr : Bool)
    (pArr : Option (Array (Option ℕ))) (uChild : Option (PrevSym β × ℕ))
    (cs : Array (PrevSym β × QueryTrayTree β)) :
    (QueryTrayTree.internal d rep lo hi isP isBr pArr uChild cs).spaceWords =
      7 + cs.size + (pArr.map Array.size).getD 0 +
        (cs.toList.map fun p => p.2.spaceWords).sum := by
  rw [spaceWords]
  congr 2
  apply List.ext_getElem <;> simp

theorem toTrayTree_ofTrayTree : ∀ t : TrayTree β, (ofTrayTree t).toTrayTree = t
  | .leaf _ _ _ => by rw [ofTrayTree_leaf, toTrayTree_leaf]
  | .internal d rep lo hi isP isBr pArr uChild cs => by
    rw [ofTrayTree_internal, toTrayTree_internal]
    congr 1
    simp only [List.map_map]
    conv_rhs => rw [← List.map_id cs]
    apply List.map_congr_left
    intro p hp
    exact Prod.ext rfl (toTrayTree_ofTrayTree p.2)
termination_by t => sizeOf t
decreasing_by
  have h1 : sizeOf p < sizeOf cs := List.sizeOf_lt_of_mem hp
  have h2 : sizeOf p.2 < sizeOf p := by cases p; simp
  simp_wf; omega

theorem spaceWords_eq_toTrayTree : ∀ t : QueryTrayTree β, t.spaceWords = t.toTrayTree.spaceWords
  | .leaf _ _ _ => by rw [spaceWords_leaf, toTrayTree_leaf, TrayTree.spaceWords_leaf]
  | .internal d rep lo hi isP isBr pArr uChild cs => by
    rw [spaceWords_internal, toTrayTree_internal, TrayTree.spaceWords_internal]
    simp only [List.length_map, Array.length_toList, List.map_map]
    congr 2
    apply List.map_congr_left
    intro p hp
    exact spaceWords_eq_toTrayTree p.2
termination_by t => sizeOf t
decreasing_by
  have h1 : sizeOf p < sizeOf cs.toList := List.sizeOf_lt_of_mem hp
  have h2 : sizeOf p.2 < sizeOf p := by cases p; simp
  have h3 : sizeOf cs.toList < sizeOf cs := by cases cs; simp
  simp_wf; omega

theorem depth_toCompactTrie (t : QueryTrayTree β) :
    t.toTrayTree.toCompactTrie.depth = t.depth := by
  cases t with
  | leaf pos lo d => rw [toTrayTree_leaf, TrayTree.toCompactTrie_leaf]; rfl
  | internal d rep lo hi isP isBr pArr uChild cs =>
    rw [toTrayTree_internal, TrayTree.toCompactTrie_internal]; rfl

theorem repLeaf_toCompactTrie (t : QueryTrayTree β) :
    t.toTrayTree.toCompactTrie.repLeaf = t.repLeaf := by
  cases t with
  | leaf pos lo d => rw [toTrayTree_leaf, TrayTree.toCompactTrie_leaf]; rfl
  | internal d rep lo hi isP isBr pArr uChild cs =>
    rw [toTrayTree_internal, TrayTree.toCompactTrie_internal]; rfl

theorem psaLo_toCompactTrie (t : QueryTrayTree β) :
    t.toTrayTree.toCompactTrie.psaLo = t.psaLo := by
  cases t with
  | leaf pos lo d => rw [toTrayTree_leaf, TrayTree.toCompactTrie_leaf]; rfl
  | internal d rep lo hi isP isBr pArr uChild cs =>
    rw [toTrayTree_internal, TrayTree.toCompactTrie_internal]; rfl

theorem psaHi_toCompactTrie (t : QueryTrayTree β) :
    t.toTrayTree.toCompactTrie.psaHi = t.psaHi := by
  cases t with
  | leaf pos lo d => rw [toTrayTree_leaf, TrayTree.toCompactTrie_leaf]; rfl
  | internal d rep lo hi isP isBr pArr uChild cs =>
    rw [toTrayTree_internal, TrayTree.toCompactTrie_internal]; rfl

end QueryTrayTree

end QueryTrayTreeDef

/-! ## Helper Lemmas on Compact-Trie Child Chains and Non-P-Node Subranges -/

section ChainHelpers

/-- For any contiguous chain of `CompactTrie` children covering `[lo, hi)`, every index
`r ∈ [lo, hi)` belongs to some child `cs[j]`, and prefix/suffix widths equal the sums of
child widths before/after any index `j`. -/
theorem chain_partition_props {β : Type*} :
    ∀ (cs : List (PrevSym β × CompactTrie β)) (lo hi : ℕ),
      cs ≠ [] →
      (∀ pair ∈ cs, pair.2.psaLo < pair.2.psaHi) →
      cs.head?.map (fun x => x.2.psaLo) = some lo →
      cs.getLast?.map (fun x => x.2.psaHi) = some hi →
      cs.IsChain (fun a b => a.2.psaHi = b.2.psaLo) →
      lo ≤ hi ∧
      hi - lo = (cs.map fun pair => pair.2.psaHi - pair.2.psaLo).sum ∧
      (∀ (j : ℕ) (hj : j < cs.length),
        lo ≤ cs[j].2.psaLo ∧ cs[j].2.psaHi ≤ hi ∧
        cs[j].2.psaLo - lo = ((cs.take j).map fun pair => pair.2.psaHi - pair.2.psaLo).sum ∧
        hi - cs[j].2.psaHi =
          ((cs.drop (j + 1)).map fun pair => pair.2.psaHi - pair.2.psaLo).sum) ∧
      (∀ r, lo ≤ r → r < hi →
        ∃ (j : ℕ) (hj : j < cs.length), cs[j].2.psaLo ≤ r ∧ r < cs[j].2.psaHi) ∧
      (∀ (j₁ j₂ : ℕ) (h1 : j₁ < cs.length) (h2 : j₂ < cs.length),
        j₁ < j₂ → cs[j₁].2.psaHi ≤ cs[j₂].2.psaLo) := by
  intro cs
  induction cs with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons a rest ih =>
    intro lo hi _ hlt hhead hlast hchain
    have ha_lo : a.2.psaLo = lo := by simpa using hhead
    have ha_lt : a.2.psaLo < a.2.psaHi := hlt a List.mem_cons_self
    cases rest with
    | nil =>
      have ha_hi : a.2.psaHi = hi := by simpa using hlast
      refine ⟨by omega, by simp [ha_lo, ha_hi], ?_, ?_, ?_⟩
      · intro j hj
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0
        simp [ha_lo, ha_hi]
      · intro r hr1 hr2
        exact ⟨0, by simp, by simp [ha_lo, hr1], by simp [ha_hi, hr2]⟩
      · intro j₁ j₂ h1 h2 hlt12
        simp at h1 h2; omega
    | cons b bs =>
      obtain ⟨hab, hchain'⟩ := List.isChain_cons_cons.mp hchain
      have hlast' : (b :: bs).getLast?.map (fun x => x.2.psaHi) = some hi := by
        simpa [List.getLast?_cons_cons] using hlast
      have hhead' : (b :: bs).head?.map (fun x => x.2.psaLo) = some a.2.psaHi := by
        simp [hab]
      obtain ⟨hrest_le, hrest_sum, hrest_j, hrest_mem, hrest_ord⟩ :=
        ih a.2.psaHi hi (List.cons_ne_nil _ _)
          (fun q hq => hlt q (List.mem_cons_of_mem _ hq)) hhead' hlast' hchain'
      refine ⟨by omega, ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons] at hrest_sum ⊢
        omega
      · intro j hj
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero, List.take_zero, List.map_nil, List.sum_nil,
            List.drop_succ_cons, List.drop_zero]
          exact ⟨by omega, by omega, by omega, hrest_sum⟩
        | succ j' =>
          have hj' : j' < (b :: bs).length := by simpa using hj
          obtain ⟨h1, h2, h3, h4⟩ := hrest_j j' hj'
          simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons,
            List.drop_succ_cons]
          exact ⟨by omega, h2, by omega, h4⟩
      · intro r hr1 hr2
        by_cases hra : r < a.2.psaHi
        · exact ⟨0, by simp, by simp [ha_lo, hr1], by simp [hra]⟩
        · obtain ⟨j', hj', h1, h2⟩ := hrest_mem r (by omega) hr2
          exact ⟨j' + 1, by simpa using Nat.succ_lt_succ hj', h1, h2⟩
      · intro j₁ j₂ h1 h2 hlt12
        cases j₁ with
        | zero =>
          cases j₂ with
          | zero => omega
          | succ j₂' => exact (hrest_j j₂' (by simpa using h2)).1
        | succ j₁' =>
          cases j₂ with
          | zero => omega
          | succ j₂' =>
            exact hrest_ord j₁' j₂' (by simpa using h1) (by simpa using h2) (by omega)

/-- Sum of `psaHi - psaLo` over a sublist of non-p-node children of a valid `PSTree` internal node
is at most `(π + σ)^2`. -/
theorem sum_nonPNode_sublist_le_sq {α β : Type*} [DecidableEq α] [LinearOrder β]
    {T : List (PSym α β)} {p : List ℕ} (hp : IsPSA T p) {d rep lo hi : ℕ}
    {cs sub : List (PrevSym β × CompactTrie β)}
    (hv : ValidPSTree T p lo hi (.internal d rep lo hi cs))
    (hsub : ∀ pair ∈ sub, pair ∈ cs)
    (hlen : sub.length ≤ cs.length)
    (hnonp : ∀ pair ∈ sub, pair.2.isPNode (max (sigma T) (pi T)) = false) :
    (sub.map fun pair => pair.2.psaHi - pair.2.psaLo).sum ≤ (pi T + sigma T) ^ 2 := by
  have hch := hv.children_valid.2.1
  have hout := hv.outdeg_le_sigma_add_pi hp
  simp only [CompactTrie.children_internal] at hout
  have hterm : ∀ x ∈ sub.map (fun pair => pair.2.psaHi - pair.2.psaLo), x ≤ pi T + sigma T := by
    intro x hx
    obtain ⟨pair, hpm, rfl⟩ := List.mem_map.mp hx
    have hlc := (hch pair (hsub pair hpm)).2.1.leafCount_eq
    have hnp := hnonp pair hpm
    simp only [CompactTrie.isPNode_eq_decide, decide_eq_false_iff_not] at hnp
    omega
  calc (sub.map fun pair => pair.2.psaHi - pair.2.psaLo).sum
      ≤ (sub.map fun pair => pair.2.psaHi - pair.2.psaLo).length * (pi T + sigma T) :=
        List.sum_le_length_nsmul _ _ hterm
    _ = sub.length * (pi T + sigma T) := by simp
    _ ≤ cs.length * (pi T + sigma T) := Nat.mul_le_mul_right _ hlen
    _ ≤ (sigma T + pi T) * (pi T + sigma T) := Nat.mul_le_mul_right _ hout
    _ = (pi T + sigma T) ^ 2 := by ring

/-- `Nat.log 2 (W ^ 2) + 1 ≤ 2 * (Nat.log 2 W + 1)` for all `W : ℕ`. -/
theorem log2_sq_add_one_le (W : ℕ) :
    Nat.log 2 (W ^ 2) + 1 ≤ 2 * (Nat.log 2 W + 1) := by
  by_cases hW : W = 0
  · subst hW; simp
  · have hlt : W < 2 ^ (Nat.log 2 W + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) W
    have hsq : W ^ 2 < 2 ^ (2 * (Nat.log 2 W + 1)) := by
      calc W ^ 2 < (2 ^ (Nat.log 2 W + 1)) ^ 2 := Nat.pow_lt_pow_left hlt (by omega)
        _ = 2 ^ (2 * (Nat.log 2 W + 1)) := by rw [← pow_mul, Nat.mul_comm]
    have hlog : Nat.log 2 (W ^ 2) < 2 * (Nat.log 2 W + 1) :=
      Nat.log_lt_of_lt_pow (by positivity) hsq
    omega

/-- `sigma T ≤ T.length`: the number of distinct static characters cannot exceed `|T|`. -/
theorem sigma_le_length {α β : Type*} [DecidableEq β] (T : List (PSym α β)) :
    sigma T ≤ T.length := by
  let S := (T.filterMap fun s => match s with | .param _ => none | .static c => some c).toFinset
  have hsub : staticChars T ⊆ S := by
    intro c hc
    have hmem := mem_staticChars_iff.mp hc
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨.static c, hmem, rfl⟩)
  calc sigma T = (staticChars T).card := rfl
    _ ≤ S.card := Finset.card_le_card hsub
    _ ≤ (T.filterMap fun s => match s with | .param _ => none | .static c => some c).length :=
      List.toFinset_card_le _
    _ ≤ T.length := List.length_filterMap_le _ _

end ChainHelpers

/-! ## Edge-Label Matching in `CostM` -/

section EdgeMatch

variable {α β : Type*} [DecidableEq α] [LinearOrder β]

/-- Compare `prevP[pos .. pos + rem)` against `prev(T[repLeaf:])[pos .. pos + rem)` in `O(rem)`
RAM steps using `shiftPrevSym`. -/
def matchEdgeLoopM (prevT prevP : Array (PrevSym β)) (repLeaf pos rem : ℕ) : CostM Bool :=
  match rem with
  | 0 => tick 1 >>= fun _ => pure true
  | rem' + 1 =>
    if hp : pos < prevP.size then
      if ht : repLeaf + pos < prevT.size then do
        tick 3
        if prevP[pos] == shiftPrevSym pos prevT[repLeaf + pos] then
          matchEdgeLoopM prevT prevP repLeaf (pos + 1) rem'
        else
          pure false
      else
        tick 1 >>= fun _ => pure false
    else
      tick 1 >>= fun _ => pure false

/-- Compare `prevP[pos .. target)` against `prev(T[repLeaf:])[pos .. target)` in
`≤ 4 * (target - pos) + 1` RAM steps. -/
def matchEdgeM (prevT prevP : Array (PrevSym β)) (repLeaf pos target : ℕ) : CostM Bool :=
  matchEdgeLoopM prevT prevP repLeaf pos (target - pos)

private theorem matchEdgeLoopM_spec {T : List (PSym α β)} {prevT prevP : Array (PrevSym β)}
    (hprevT : prevT.toList = prevEncode T) {repLeaf : ℕ} :
    ∀ (rem pos : ℕ),
      pos + rem ≤ prevP.size →
      pos + rem ≤ (prevEncode (T.drop repLeaf)).length →
      let res := matchEdgeLoopM prevT prevP repLeaf pos rem
      (res.val = true ↔
        ∀ t, pos ≤ t → t < pos + rem →
          prevP[t]? = (prevEncode (T.drop repLeaf))[t]?) ∧
      res.cost ≤ 4 * rem + 1 := by
  intro rem
  induction rem with
  | zero =>
    intro pos _ _
    simp only [matchEdgeLoopM, CostM.val_bind, CostM.cost_bind, cost_tick,
      CostM.val_pure, CostM.cost_pure]
    exact ⟨⟨fun _ t h1 h2 => by omega, fun _ => trivial⟩, by omega⟩
  | succ rem' ih =>
    intro pos hleP hleT
    have hpos_P : pos < prevP.size := by omega
    have hpos_drop : pos < (prevEncode (T.drop repLeaf)).length := by omega
    have hpos_T : repLeaf + pos < prevT.size := by
      rw [← Array.length_toList, hprevT, length_prevEncode]
      rw [length_prevEncode, List.length_drop] at hpos_drop
      omega
    have hshift : shiftPrevSym pos prevT[repLeaf + pos] =
        (prevEncode (T.drop repLeaf))[pos]'hpos_drop := by
      have hlen_T : repLeaf + pos < (prevEncode T).length := by
        rw [← hprevT, Array.length_toList]; exact hpos_T
      have hpt : prevT[repLeaf + pos] = (prevEncode T)[repLeaf + pos]'hlen_T := by
        have h := congrArg (fun l : List (PrevSym β) => l[repLeaf + pos]?) hprevT
        rw [List.getElem?_eq_getElem (by simpa using hpos_T),
          List.getElem?_eq_getElem hlen_T] at h
        exact Option.some.inj h
      rw [hpt]
      exact (prevEncode_drop_getElem T (i := repLeaf) (k := pos) (by
        rw [length_prevEncode, List.length_drop] at hpos_drop; omega)).symm
    rw [matchEdgeLoopM, dite_eq_left_of_eq_true (eq_true hpos_P),
      dite_eq_left_of_eq_true (eq_true hpos_T)]
    simp only [CostM.val_bind, CostM.cost_bind, cost_tick]
    by_cases heq : prevP[pos] = shiftPrevSym pos prevT[repLeaf + pos]
    · have hbeq : (prevP[pos] == shiftPrevSym pos prevT[repLeaf + pos]) = true :=
        beq_iff_eq.mpr heq
      simp only [hbeq, ↓reduceIte]
      have hrec := ih (pos + 1) (by omega) (by omega)
      refine ⟨?_, by have := hrec.2; omega⟩
      rw [hrec.1]
      constructor
      · intro hall t h1 h2
        rcases Nat.eq_or_lt_of_le h1 with rfl | hgt
        · rw [Array.getElem?_eq_getElem hpos_P, List.getElem?_eq_getElem hpos_drop, heq, hshift]
        · exact hall t (by omega) (by omega)
      · intro hall t h1 h2
        exact hall t (by omega) (by omega)
    · have hbeq : (prevP[pos] == shiftPrevSym pos prevT[repLeaf + pos]) = false :=
        beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, CostM.val_pure, CostM.cost_pure]
      refine ⟨⟨fun h => (by cases h), fun hall => ?_⟩, by omega⟩
      have h0 := hall pos (le_refl _) (by omega)
      rw [Array.getElem?_eq_getElem hpos_P, List.getElem?_eq_getElem hpos_drop] at h0
      exact absurd ((Option.some.inj h0).trans hshift.symm) heq

theorem matchEdgeM_spec {T : List (PSym α β)} {prevT prevP : Array (PrevSym β)}
    (hprevT : prevT.toList = prevEncode T) {repLeaf pos target : ℕ}
    (hpt : pos ≤ target) (hleP : target ≤ prevP.size)
    (hleT : target ≤ (prevEncode (T.drop repLeaf)).length) :
    let res := matchEdgeM prevT prevP repLeaf pos target
    (res.val = true ↔
      ∀ t, pos ≤ t → t < target → prevP[t]? = (prevEncode (T.drop repLeaf))[t]?) ∧
    res.cost ≤ 4 * (target - pos) + 1 := by
  have h := matchEdgeLoopM_spec hprevT (prevP := prevP) (repLeaf := repLeaf)
    (target - pos) pos (by omega) (by omega)
  simpa [matchEdgeM, show pos + (target - pos) = target by omega] using h

end EdgeMatch

end Papers.arxiv_2012_10092
