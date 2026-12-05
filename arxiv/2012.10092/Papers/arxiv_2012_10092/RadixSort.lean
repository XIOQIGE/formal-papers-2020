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
import Mathlib.Tactic.Ring

/-!
# Deterministic Linear-Time Radix Sort and Alphabet Ranking (`arXiv:2012.10092`, Section 5)

This module formalizes deterministic linear-time counting sort, multi-pass base-`B` stable LSD
radix sort, two-pass pair sort (used in Lemma 7), and Stage 1 of the Section 5 construction
(`main.tex:488-515`): computing `pi(T)`, `sigma(T)`, `sortedParams(T)`, `sortedStatics(T)`,
per-position alphabet ranks `rankInPiT`/`rankInSigmaT`, and `prev(T)` in `O((c₁ + c₂) * n)`
deterministic RAM steps on polynomial integer alphabets `Π = Fin K`, `Σ = Fin U` with
`K ≤ (n + 1) ^ c₁` and `U ≤ (n + 1) ^ c₂`.

## Main definitions

* `Papers.arxiv_2012_10092.countingSortM`: `O(N + B)` stable counting sort in `CostM`.
* `Papers.arxiv_2012_10092.radixSortM`: `O(c * (N + B))` stable LSD radix sort in `CostM`.
* `Papers.arxiv_2012_10092.pairSortM`: `O(N + B₁ + B₂)` two-pass pair sort in `CostM`.
* `Papers.arxiv_2012_10092.rankAlphabetAndPrevM`: Stage 1 alphabet ranking & `prev(T)`.

## Main results

* `Papers.arxiv_2012_10092.countingSortM_spec`: permutation, stability, and `O(N + B)` cost.
* `Papers.arxiv_2012_10092.radixSortM_spec`: permutation, stability, and `O(c * (N + B))` cost.
* `Papers.arxiv_2012_10092.pairSortM_spec`: permutation, lexicographical order, and linear cost.
* `Papers.arxiv_2012_10092.rankAlphabetAndPrevM_spec`: full Stage 1 correctness and
  `O((c₁ + c₂) * n)` step bound.
-/

public section

namespace Papers.arxiv_2012_10092

/-! ## Stable Bucket-List Counting Sort (`O(N + B)`) -/

section CountingAndRadix

universe u

/-- Right-to-left bucket insertion loop for stable counting sort. -/
def countingBucketLoopM {γ : Type u} (items : Array γ) (key : γ → ℕ) :
    ℕ → Array (List γ) → CostM (Array (List γ))
  | 0, buckets => tick 1 >>= fun _ => pure buckets
  | rem' + 1, buckets =>
    if h : rem' < items.size then do
      let x := items[rem']
      let k := key x
      let b ← arrRead buckets k
      let buckets' ← arrWrite buckets k (x :: b)
      countingBucketLoopM items key rem' buckets'
    else
      tick 1 >>= fun _ => pure buckets

/-- Append every element of a list onto an output array in `O(l.length)` steps. -/
def pushListM {γ : Type u} : List γ → Array γ → CostM (Array γ)
  | [], out => tick 1 >>= fun _ => pure out
  | x :: xs, out => do
    let out' ← arrPush out x
    pushListM xs out'

/-- Concatenate buckets `0 .. B - 1` left-to-right into a single array. -/
def flattenBucketsLoopM {γ : Type u} (buckets : Array (List γ)) (k rem : ℕ)
    (out : Array γ) : CostM (Array γ) :=
  match rem with
  | 0 => tick 1 >>= fun _ => pure out
  | rem' + 1 => do
    let b ← arrRead buckets k
    let out' ← pushListM b out
    flattenBucketsLoopM buckets (k + 1) rem' out'

/-- Deterministic `O(N + B)` stable counting sort of `items` by integer key `< B`. -/
def countingSortM {γ : Type u} (items : Array γ) (key : γ → ℕ) (B : ℕ) :
    CostM (Array γ) := do
  let buckets0 ← arrReplicate B ([] : List γ)
  let buckets ← countingBucketLoopM items key items.size buckets0
  flattenBucketsLoopM buckets 0 B #[]

private theorem countingBucketLoopM_spec {γ : Type u} (items : Array γ) (key : γ → ℕ) (B : ℕ)
    (hbound : ∀ x ∈ items.toList, key x < B) :
    ∀ (rem : ℕ) (buckets : Array (List γ)),
      rem ≤ items.size →
      buckets.size = B →
      (∀ k, k < B → buckets[k]! = (items.toList.drop rem).filter (fun x => decide (key x = k))) →
      let res := countingBucketLoopM items key rem buckets
      res.val.size = B ∧
      (∀ k, k < B → res.val[k]! = items.toList.filter (fun x => decide (key x = k))) ∧
      res.cost ≤ 3 * rem + 1 := by
  intro rem
  induction rem with
  | zero =>
    intro buckets _ hsz hbk
    simp only [countingBucketLoopM, CostM.val_bind, CostM.cost_bind, cost_tick, CostM.val_pure,
      CostM.cost_pure]
    refine ⟨hsz, fun k hk => ?_, by omega⟩
    simpa only [List.drop_zero] using hbk k hk
  | succ rem' ih =>
    intro buckets hle hsz hbk
    have hlt : rem' < items.size := by omega
    have hlt_list : rem' < items.toList.length := by simpa using hlt
    have hk_lt : key items[rem'] < B := hbound _ (Array.getElem_mem_toList hlt)
    rw [countingBucketLoopM, dite_eq_left_of_eq_true (eq_true hlt)]
    simp only [CostM.val_bind, CostM.cost_bind, val_arrRead, cost_arrRead, val_arrWrite,
      cost_arrWrite]
    have hbk' : ∀ k, k < B →
        (buckets.setIfInBounds (key items[rem']) (items[rem'] :: buckets[key items[rem']]!))[k]! =
          (items.toList.drop rem').filter (fun x => decide (key x = k)) := by
      intro k hk
      have hk_sz : k < (buckets.setIfInBounds (key items[rem'])
          (items[rem'] :: buckets[key items[rem']]!)).size := by simp [hsz, hk]
      rw [getElem!_pos _ k hk_sz, List.drop_eq_getElem_cons hlt_list, List.filter_cons]
      have hitem_eq : items.toList[rem']'hlt_list = items[rem'] := rfl
      rw [hitem_eq]
      by_cases heq : key items[rem'] = k
      · subst heq
        rw [Array.getElem_setIfInBounds_self (by omega)]
        simp only [decide_true, ↓reduceIte, hbk (key items[rem']) hk_lt]
      · rw [Array.getElem_setIfInBounds_ne (by omega) heq]
        have hdec : decide (key items[rem'] = k) = false := decide_eq_false heq
        simp only [hdec, Bool.false_eq_true, ↓reduceIte]
        rw [← getElem!_pos buckets k (by omega)]
        exact hbk k hk
    have hrec := ih _ (by omega) (by simp [hsz]) hbk'
    exact ⟨hrec.1, hrec.2.1, by have := hrec.2.2; omega⟩

private theorem pushListM_spec {γ : Type u} :
    ∀ (l : List γ) (out : Array γ),
      (pushListM l out).val.toList = out.toList ++ l ∧
      (pushListM l out).cost = l.length + 1 := by
  intro l
  induction l with
  | nil =>
    intro out
    simp [pushListM]
  | cons x xs ih =>
    intro out
    simp only [pushListM, CostM.val_bind, CostM.cost_bind, val_arrPush, cost_arrPush]
    obtain ⟨hv, hc⟩ := ih (out.push x)
    refine ⟨?_, by simp [hc]; omega⟩
    rw [hv, Array.toList_push, List.append_assoc, List.singleton_append]

private theorem flattenBucketsLoopM_spec {γ : Type u} (buckets : Array (List γ)) :
    ∀ (rem k : ℕ) (out : Array γ),
      let slice := (List.range' k rem).flatMap fun j => buckets[j]!
      (flattenBucketsLoopM buckets k rem out).val.toList = out.toList ++ slice ∧
      (flattenBucketsLoopM buckets k rem out).cost ≤ 3 * rem + slice.length + 1 := by
  intro rem
  induction rem with
  | zero =>
    intro k out
    simp [flattenBucketsLoopM]
  | succ rem' ih =>
    intro k out
    simp only [flattenBucketsLoopM, CostM.val_bind, CostM.cost_bind, val_arrRead, cost_arrRead]
    obtain ⟨hpv, hpc⟩ := pushListM_spec buckets[k]! out
    obtain ⟨hrv, hrc⟩ := ih (k + 1) (pushListM buckets[k]! out).val
    have hflat : (List.range' k (rem' + 1)).flatMap (fun j => buckets[j]!) =
        buckets[k]! ++ (List.range' (k + 1) rem').flatMap (fun j => buckets[j]!) := by
      rw [List.range'_succ, List.flatMap_cons]
    refine ⟨?_, ?_⟩
    · rw [hrv, hpv, hflat, List.append_assoc]
    · rw [hflat, List.length_append]
      omega

private theorem flatMap_range_filter_perm {γ : Type u} (key : γ → ℕ) (B : ℕ) :
    ∀ (l : List γ), (∀ x ∈ l, key x < B) →
      ((List.range B).flatMap fun k => l.filter (fun x => decide (key x = k))).Perm l := by
  intro l
  induction l with
  | nil =>
    intro _
    simp [List.flatMap_eq_nil_iff]
  | cons a as ih =>
    intro hbound
    have ha : key a < B := hbound a List.mem_cons_self
    have has : ∀ x ∈ as, key x < B := fun x hx => hbound x (List.mem_cons_of_mem _ hx)
    have hsplit : ∀ (r : List ℕ), r.Nodup → key a ∈ r →
        (r.flatMap fun k => (a :: as).filter (fun x => decide (key x = k))).Perm
          (a :: r.flatMap fun k => as.filter (fun x => decide (key x = k))) := by
      intro r hr hmem
      induction r with
      | nil => cases hmem
      | cons k ks ihr =>
        obtain ⟨hk_notin, hks_nd⟩ := List.nodup_cons.mp hr
        rw [List.flatMap_cons, List.flatMap_cons, List.filter_cons]
        rcases List.mem_cons.mp hmem with hka | hmem_ks
        · subst hka
          have hrest : ∀ j ∈ ks, (a :: as).filter (fun x => decide (key x = j)) =
              as.filter (fun x => decide (key x = j)) := by
            intro j hj
            have hne : key a ≠ j := fun h => hk_notin (h ▸ hj)
            simp [hne]
          have hflat_eq : ks.flatMap (fun j => (a :: as).filter (fun x => decide (key x = j))) =
              ks.flatMap (fun j => as.filter (fun x => decide (key x = j))) :=
            List.flatMap_congr hrest
          simp only [decide_true, ↓reduceIte, List.cons_append]
          rw [hflat_eq]
        · have hne : key a ≠ k := fun h => hk_notin (h ▸ hmem_ks)
          have hdec : decide (key a = k) = false := decide_eq_false hne
          simp only [hdec, Bool.false_eq_true, ↓reduceIte]
          exact (List.Perm.append_left _ (ihr hks_nd hmem_ks)).trans List.perm_middle
    exact (hsplit (List.range B) List.nodup_range (List.mem_range.mpr ha)).trans
      (List.Perm.cons a (ih has))

private theorem range'_zero_eq_range (n : ℕ) : List.range' 0 n = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp

/-- Full specification of `countingSortM`: exact bucket-order output, permutation, stability
refining any preexisting pairwise relation `R`, and `O(N + B)` deterministic RAM cost. -/
theorem countingSortM_spec {γ : Type u} (items : Array γ) (key : γ → ℕ) (B : ℕ)
    (hbound : ∀ x ∈ items.toList, key x < B) :
    let res := countingSortM items key B
    res.val.toList = (List.range B).flatMap (fun k => items.toList.filter (fun x => decide (key x =
      k))) ∧
    res.val.toList.Perm items.toList ∧
    (∀ R : γ → γ → Prop, items.toList.Pairwise R →
      res.val.toList.Pairwise (fun a b => key a < key b ∨ (key a = key b ∧ R a b))) ∧
    res.cost ≤ 5 * items.size + 4 * B + 5 := by
  have hrep : (arrReplicate B ([] : List γ)).val.size = B := by
    simp only [val_arrReplicate, Array.size_replicate]
  have hrep_get : ∀ k, k < B →
      (arrReplicate B ([] : List γ)).val[k]! =
        (items.toList.drop items.size).filter (fun x => decide (key x = k)) := by
    intro k hk
    have hdrop : items.toList.drop items.size = [] := by simp
    rw [hdrop, List.filter_nil, val_arrReplicate, getElem!_pos _ k (by simp [hk])]
    simp
  have hbk := countingBucketLoopM_spec items key B hbound items.size
    (arrReplicate B ([] : List γ)).val (le_refl _) hrep hrep_get
  set bks := (countingBucketLoopM items key items.size (arrReplicate B ([] : List γ)).val).val
  have hfl := flattenBucketsLoopM_spec bks B 0 #[]
  have hrange : List.range' 0 B = List.range B := range'_zero_eq_range B
  have hflat_eq : (List.range' 0 B).flatMap (fun j => bks[j]!) =
      (List.range B).flatMap (fun k => items.toList.filter (fun x => decide (key x = k))) := by
    rw [hrange]
    exact List.flatMap_congr fun k hk => hbk.2.1 k (List.mem_range.mp hk)
  have hout : (countingSortM items key B).val.toList =
      (List.range B).flatMap (fun k => items.toList.filter (fun x => decide (key x = k))) := by
    simp only [countingSortM, CostM.val_bind]
    have h1 := hfl.1
    dsimp only [bks] at h1 hflat_eq
    simp only [List.nil_append] at h1
    rw [h1, hflat_eq]
  have hperm : (countingSortM items key B).val.toList.Perm items.toList := by
    rw [hout]; exact flatMap_range_filter_perm key B items.toList hbound
  refine ⟨hout, hperm, ?_, ?_⟩
  · intro R hR
    rw [hout, List.pairwise_flatMap]
    refine ⟨fun k _ => ?_, ?_⟩
    · have hf := hR.filter (fun x => decide (key x = k))
      refine hf.imp_of_mem fun {a b} ha hb hab => Or.inr ⟨?_, hab⟩
      have ha' := of_decide_eq_true (List.mem_filter.mp ha).2
      have hb' := of_decide_eq_true (List.mem_filter.mp hb).2
      exact ha'.trans hb'.symm
    · refine List.pairwise_lt_range.imp_of_mem fun {k₁ k₂} _ _ hlt a ha b hb => Or.inl ?_
      have ha' := of_decide_eq_true (List.mem_filter.mp ha).2
      have hb' := of_decide_eq_true (List.mem_filter.mp hb).2
      omega
  · simp only [countingSortM, CostM.cost_bind, cost_arrReplicate]
    have hc1 := hbk.2.2
    have hc2 := hfl.2
    have hlen : ((List.range' 0 B).flatMap fun j => bks[j]!).length = items.size := by
      rw [hflat_eq, ← hout, Array.length_toList]
      exact hperm.length_eq
    dsimp only [bks] at hc1 hc2 hlen
    omega

/-- Multi-pass base-`B` LSD radix sort loop. -/
def radixSortLoopM {γ : Type u} (key : γ → ℕ) (B : ℕ) :
    ℕ → ℕ → Array γ → CostM (Array γ)
  | 0, _, items => tick 1 >>= fun _ => pure items
  | rem + 1, div, items => do
    let items' ← countingSortM items (fun x => (key x / div) % B) B
    radixSortLoopM key B rem (div * B) items'

/-- Deterministic `c`-pass base-`B` stable LSD radix sort in `O(c * (N + B))` RAM steps. -/
def radixSortM {γ : Type u} (items : Array γ) (key : γ → ℕ) (B c : ℕ) : CostM (Array γ) :=
  radixSortLoopM key B c 1 items

private theorem mod_mul_eq_digit_mul_add_mod (x div B : ℕ) :
    x % (div * B) = ((x / div) % B) * div + x % div := by
  have h := (Nat.div_add_mod (x % (div * B)) div).symm
  rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod] at h
  rw [Nat.mul_comm ((x / div) % B) div]
  exact h

private theorem radixSortLoopM_spec {γ : Type u} (key : γ → ℕ) (B : ℕ) (hB : 0 < B)
    (R : γ → γ → Prop) :
    ∀ (rem div : ℕ) (items : Array γ),
      0 < div →
      items.toList.Pairwise
        (fun a b => key a % div < key b % div ∨ (key a % div = key b % div ∧ R a b)) →
      let res := radixSortLoopM key B rem div items
      res.val.toList.Perm items.toList ∧
      res.val.toList.Pairwise (fun a b =>
        key a % (div * B ^ rem) < key b % (div * B ^ rem) ∨
        (key a % (div * B ^ rem) = key b % (div * B ^ rem) ∧ R a b)) ∧
      res.cost ≤ rem * (5 * items.size + 4 * B + 5) + 1 := by
  intro rem
  induction rem with
  | zero =>
    intro div items _ hpw
    simp only [radixSortLoopM, CostM.val_bind, CostM.cost_bind, cost_tick, CostM.val_pure,
      CostM.cost_pure, pow_zero, Nat.mul_one]
    exact ⟨List.Perm.refl _, hpw, by omega⟩
  | succ rem' ih =>
    intro div items hdiv hpw
    have hcs := countingSortM_spec items (fun x => (key x / div) % B) B
      (fun x _ => Nat.mod_lt _ hB)
    set items' := (countingSortM items (fun x => (key x / div) % B) B).val
    have hpw' : items'.toList.Pairwise (fun a b =>
        key a % (div * B) < key b % (div * B) ∨ (key a % (div * B) = key b % (div * B) ∧
          R a b)) := by
      refine (hcs.2.2.1 _ hpw).imp fun {a b} h => ?_
      rw [mod_mul_eq_digit_mul_add_mod (key a) div B, mod_mul_eq_digit_mul_add_mod (key b) div B]
      have ha_mod : key a % div < div := Nat.mod_lt _ hdiv
      have hb_mod : key b % div < div := Nat.mod_lt _ hdiv
      rcases h with hlt | ⟨heq, hlow⟩
      · left
        have : ((key a / div) % B + 1) * div ≤ ((key b / div) % B) * div :=
          Nat.mul_le_mul_right div hlt
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      · rw [heq]
        rcases hlow with hlt' | ⟨heq', hR⟩
        · left; omega
        · right; exact ⟨by omega, hR⟩
    have hrec := ih (div * B) items' (Nat.mul_pos hdiv hB) hpw'
    have hsz : items'.size = items.size := by
      rw [← Array.length_toList, ← Array.length_toList]; exact hcs.2.1.length_eq
    have hpow_eq : div * B * B ^ rem' = div * B ^ (rem' + 1) := by
      rw [pow_succ', ← Nat.mul_assoc]
    simp only [radixSortLoopM, CostM.val_bind, CostM.cost_bind]
    refine ⟨hrec.1.trans hcs.2.1, by rw [← hpow_eq]; exact hrec.2.1, ?_⟩
    have hc1 := hcs.2.2.2
    have hc2 := hrec.2.2
    rw [hsz] at hc2
    have hmul : (rem' + 1) * (5 * items.size + 4 * B + 5) =
        rem' * (5 * items.size + 4 * B + 5) + (5 * items.size + 4 * B + 5) := by ring
    dsimp only [items'] at hc2 hsz ⊢
    omega

/-- Full specification of `radixSortM`: deterministic stable `c`-pass base-`B` sort for keys
`< B ^ c` in `O(c * (N + B))` RAM steps. -/
theorem radixSortM_spec {γ : Type u} (items : Array γ) (key : γ → ℕ) (B c : ℕ)
    (hB : 0 < B) (hbound : ∀ x ∈ items.toList, key x < B ^ c)
    (R : γ → γ → Prop) (hR : items.toList.Pairwise R) :
    let res := radixSortM items key B c
    res.val.toList.Perm items.toList ∧
    res.val.toList.Pairwise (fun a b => key a < key b ∨ (key a = key b ∧ R a b)) ∧
    res.cost ≤ c * (5 * items.size + 4 * B + 5) + 1 := by
  have hinit : items.toList.Pairwise
      (fun a b => key a % 1 < key b % 1 ∨ (key a % 1 = key b % 1 ∧ R a b)) :=
    hR.imp fun h => Or.inr ⟨by rw [Nat.mod_one, Nat.mod_one], h⟩
  have h := radixSortLoopM_spec key B hB R c 1 items Nat.zero_lt_one hinit
  simp only [radixSortM, Nat.one_mul] at h ⊢
  refine ⟨h.1, ?_, h.2.2⟩
  refine h.2.1.imp_of_mem fun {a b} ha hb hab => ?_
  have ha' : key a % B ^ c = key a := Nat.mod_eq_of_lt (hbound a (h.1.subset ha))
  have hb' : key b % B ^ c = key b := Nat.mod_eq_of_lt (hbound b (h.1.subset hb))
  rwa [ha', hb'] at hab

/-- Two-pass deterministic linear-time counting sort on pairs `(k1, k2)` with `k1 < B1, k2 < B2`. -/
def pairSortM {γ : Type u} (items : Array γ) (k1 k2 : γ → ℕ) (B1 B2 : ℕ) : CostM (Array γ) := do
  let s1 ← countingSortM items k2 B2
  countingSortM s1 k1 B1

/-- Exact specification of `pairSortM`: lexicographical order on `(k1, k2)` in
`≤ 10 * N + 4 * B1 + 4 * B2 + 10` RAM steps. -/
theorem pairSortM_spec {γ : Type u} (items : Array γ) (k1 k2 : γ → ℕ) (B1 B2 : ℕ)
    (h1 : ∀ x ∈ items.toList, k1 x < B1) (h2 : ∀ x ∈ items.toList, k2 x < B2) :
    let res := pairSortM items k1 k2 B1 B2
    res.val.toList.Perm items.toList ∧
    res.val.toList.Pairwise (fun a b => k1 a < k1 b ∨ (k1 a = k1 b ∧ k2 a ≤ k2 b)) ∧
    res.cost ≤ 10 * items.size + 4 * B1 + 4 * B2 + 10 := by
  have hc1 := countingSortM_spec items k2 B2 h2
  set s1 := (countingSortM items k2 B2).val
  have hs1_b1 : ∀ x ∈ s1.toList, k1 x < B1 := fun x hx => h1 x (hc1.2.1.subset hx)
  have hc2 := countingSortM_spec s1 k1 B1 hs1_b1
  have hpw1 : s1.toList.Pairwise (fun a b => k2 a ≤ k2 b) :=
    (hc1.2.2.1 (fun _ _ => True) (List.pairwise_of_forall fun _ _ => trivial)).imp fun h => by
      rcases h with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq
  have hsz : s1.size = items.size := by
    rw [← Array.length_toList, ← Array.length_toList]; exact hc1.2.1.length_eq
  simp only [pairSortM, CostM.val_bind, CostM.cost_bind]
  refine ⟨hc2.2.1.trans hc1.2.1, hc2.2.2.1 _ hpw1, ?_⟩
  have ha := hc1.2.2.2
  have hb := hc2.2.2.2
  dsimp only [s1] at ha hb hsz
  omega

end CountingAndRadix

/-! ## Stage 1 of Section 5: `O((c₁ + c₂) * n)` Alphabet Ranking and `prev(T)` -/

section AlphabetRanking

/-- Two strictly increasing lists with identical membership are equal. -/
private theorem eq_of_pairwise_lt_of_mem_iff {γ : Type*} [LinearOrder γ] {l₁ l₂ : List γ}
    (h1 : l₁.Pairwise (· < ·)) (h2 : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => exfalso; exact (List.not_mem_nil (a := b)) ((hmem b).mpr List.mem_cons_self)
  | cons a as ih =>
    cases l₂ with
    | nil => exfalso; exact (List.not_mem_nil (a := a)) ((hmem a).mp List.mem_cons_self)
    | cons b bs =>
      obtain ⟨ha_lt, has⟩ := List.pairwise_cons.mp h1
      obtain ⟨hb_lt, hbs⟩ := List.pairwise_cons.mp h2
      have hab : a = b := by
        rcases lt_trichotomy a b with hlt | heq | hgt
        · exfalso
          rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | hmem_bs
          · exact lt_irrefl _ hlt
          · exact lt_asymm hlt (hb_lt a hmem_bs)
        · exact heq
        · exfalso
          rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | hmem_as
          · exact lt_irrefl _ hgt
          · exact lt_asymm hgt (ha_lt b hmem_as)
      subst hab
      congr 1
      refine ih has hbs fun x => ?_
      constructor
      · intro hx
        rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem _ hx)) with rfl | hx'
        · exact absurd (ha_lt x hx) (lt_irrefl _)
        · exact hx'
      · intro hx
        rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem _ hx)) with rfl | hx'
        · exact absurd (hb_lt x hx) (lt_irrefl _)
        · exact hx'

/-- Output of Stage 1 alphabet ranking and `prev(T)` preprocessing. -/
structure AlphabetRankResult (K U : ℕ) where
  /-- Number `π = |Π_T|` of distinct parameterized characters in `T`. -/
  piVal : ℕ
  /-- Number `σ = |Σ_T|` of distinct static characters in `T`. -/
  sigmaVal : ℕ
  /-- Sorted distinct parameterized characters `sortedParams T`. -/
  sortedParamsArr : Array (Fin K)
  /-- Sorted distinct static characters `sortedStatics T`. -/
  sortedStaticsArr : Array (Fin U)
  /-- Per-position parameter ranks `rankInPiT T x` at positions where `T[i] = .param x`. -/
  paramRanks : Array ℕ
  /-- Per-position static ranks `rankInSigmaT T c` at positions where `T[i] = .static c`. -/
  staticRanks : Array ℕ
  /-- Precomputed `prev(T)` array of length `n`. -/
  prevT : Array (PrevSym (Fin U))

/-- Scan `T` left-to-right to separate parameterized and static occurrences (in increasing
position order) and initialize static positions of `prev(T)`. -/
def extractOccsLoopM {K U : ℕ} (T : Array (PSym (Fin K) (Fin U))) (pos rem : ℕ)
    (pOccs : Array (Fin K × ℕ)) (sOccs : Array (Fin U × ℕ))
    (prev0 : Array (PrevSym (Fin U))) :
    CostM (Array (Fin K × ℕ) × Array (Fin U × ℕ) × Array (PrevSym (Fin U))) :=
  match rem with
  | 0 => tick 1 >>= fun _ => pure (pOccs, sOccs, prev0)
  | rem' + 1 =>
    if h : pos < T.size then do
      tick 1
      match T[pos] with
      | .param x =>
        let pOccs' ← arrPush pOccs (x, pos)
        let prev0' ← arrPush prev0 (.dist 0)
        extractOccsLoopM T (pos + 1) rem' pOccs' sOccs prev0'
      | .static c =>
        let sOccs' ← arrPush sOccs (c, pos)
        let prev0' ← arrPush prev0 (.static c)
        extractOccsLoopM T (pos + 1) rem' pOccs sOccs' prev0'
    else
      tick 1 >>= fun _ => pure (pOccs, sOccs, prev0)

/-- Single linear scan over radix-sorted `(param, pos)` occurrences computing `sortedParams`,
`paramRanks`, and parameter entries of `prev(T)`. -/
def processSortedParamsLoopM {K U : ℕ} (sortedP : Array (Fin K × ℕ)) (idx rem : ℕ)
    (prevOpt : Option (Fin K × ℕ)) (curRank : ℕ) (distinctP : Array (Fin K))
    (paramRanks : Array ℕ) (prevT : Array (PrevSym (Fin U))) :
    CostM (Array (Fin K) × Array ℕ × Array (PrevSym (Fin U))) :=
  match rem with
  | 0 => tick 1 >>= fun _ => pure (distinctP, paramRanks, prevT)
  | rem' + 1 =>
    if h : idx < sortedP.size then do
      tick 1
      let (x, pos) := sortedP[idx]
      match prevOpt with
      | some (y, prevPos) =>
        if x == y then do
          let paramRanks' ← arrWrite paramRanks pos curRank
          let prevT' ← arrWrite prevT pos (.dist (pos - prevPos))
          processSortedParamsLoopM sortedP (idx + 1) rem' (some (x, pos)) curRank
            distinctP paramRanks' prevT'
        else do
          let r := distinctP.size
          let distinctP' ← arrPush distinctP x
          let paramRanks' ← arrWrite paramRanks pos r
          let prevT' ← arrWrite prevT pos (.dist 0)
          processSortedParamsLoopM sortedP (idx + 1) rem' (some (x, pos)) r
            distinctP' paramRanks' prevT'
      | none => do
        let r := distinctP.size
        let distinctP' ← arrPush distinctP x
        let paramRanks' ← arrWrite paramRanks pos r
        let prevT' ← arrWrite prevT pos (.dist 0)
        processSortedParamsLoopM sortedP (idx + 1) rem' (some (x, pos)) r
          distinctP' paramRanks' prevT'
    else
      tick 1 >>= fun _ => pure (distinctP, paramRanks, prevT)

/-- Single linear scan over radix-sorted `(static, pos)` occurrences computing `sortedStatics`
and `staticRanks`. -/
def processSortedStaticsLoopM {U : ℕ} (sortedS : Array (Fin U × ℕ)) (idx rem : ℕ)
    (prevOpt : Option (Fin U)) (curRank : ℕ) (distinctS : Array (Fin U))
    (staticRanks : Array ℕ) : CostM (Array (Fin U) × Array ℕ) :=
  match rem with
  | 0 => tick 1 >>= fun _ => pure (distinctS, staticRanks)
  | rem' + 1 =>
    if h : idx < sortedS.size then do
      tick 1
      let (c, pos) := sortedS[idx]
      match prevOpt with
      | some c' =>
        if c == c' then do
          let staticRanks' ← arrWrite staticRanks pos curRank
          processSortedStaticsLoopM sortedS (idx + 1) rem' (some c) curRank distinctS staticRanks'
        else do
          let r := distinctS.size
          let distinctS' ← arrPush distinctS c
          let staticRanks' ← arrWrite staticRanks pos r
          processSortedStaticsLoopM sortedS (idx + 1) rem' (some c) r distinctS' staticRanks'
      | none => do
        let r := distinctS.size
        let distinctS' ← arrPush distinctS c
        let staticRanks' ← arrWrite staticRanks pos r
        processSortedStaticsLoopM sortedS (idx + 1) rem' (some c) r distinctS' staticRanks'
    else
      tick 1 >>= fun _ => pure (distinctS, staticRanks)

/-- **Stage 1 of Section 5**: compute `pi(T)`, `sigma(T)`, `sortedParams(T)`, `sortedStatics(T)`,
per-position ranks `paramRanks`/`staticRanks`, and `prev(T)` in `O((c₁ + c₂) * n)` deterministic
RAM steps on polynomial integer alphabets `K ≤ (n + 1) ^ c₁`, `U ≤ (n + 1) ^ c₂`. -/
def rankAlphabetAndPrevM {K U : ℕ} (T : Array (PSym (Fin K) (Fin U))) (c₁ c₂ : ℕ) :
    CostM (AlphabetRankResult K U) := do
  let n := T.size
  let (pOccs, sOccs, prev0) ← extractOccsLoopM T 0 n #[] #[] #[]
  let sortedP ← radixSortM pOccs (fun p => p.1.val) (n + 1) c₁
  let sortedS ← radixSortM sOccs (fun p => p.1.val) (n + 1) c₂
  let paramRanks0 ← arrReplicate n 0
  let staticRanks0 ← arrReplicate n 0
  let (distinctP, paramRanks, prevT) ←
    processSortedParamsLoopM sortedP 0 sortedP.size none 0 #[] paramRanks0 prev0
  let (distinctS, staticRanks) ←
    processSortedStaticsLoopM sortedS 0 sortedS.size none 0 #[] staticRanks0
  pure {
    piVal := distinctP.size
    sigmaVal := distinctS.size
    sortedParamsArr := distinctP
    sortedStaticsArr := distinctS
    paramRanks := paramRanks
    staticRanks := staticRanks
    prevT := prevT
  }

private theorem extractOccsLoopM_spec {K U : ℕ} (T : Array (PSym (Fin K) (Fin U))) :
    ∀ (rem pos : ℕ) (pOccs : Array (Fin K × ℕ)) (sOccs : Array (Fin U × ℕ))
      (prev0 : Array (PrevSym (Fin U))),
      (hlen : pos + rem = T.size) →
      pOccs.size + sOccs.size = pos →
      (hpsz : prev0.size = pos) →
      pOccs.toList.Pairwise (fun a b => a.2 < b.2) →
      sOccs.toList.Pairwise (fun a b => a.2 < b.2) →
      (∀ p ∈ pOccs.toList, p.2 < pos) →
      (∀ p ∈ sOccs.toList, p.2 < pos) →
      (∀ (x : Fin K) (i : ℕ), (x, i) ∈ pOccs.toList ↔ ∃ hi : i < pos, T[i]'(by omega) = .param x) →
      (∀ (c : Fin U) (i : ℕ), (c, i) ∈ sOccs.toList ↔ ∃ hi : i < pos, T[i]'(by omega) = .static c) →
      (∀ (i : ℕ) (hi : i < pos) (c : Fin U),
        T[i]'(by omega) = .static c → prev0[i]? = some (.static c)) →
      let res := extractOccsLoopM T pos rem pOccs sOccs prev0
      res.val.1.size + res.val.2.1.size = T.size ∧
      res.val.2.2.size = T.size ∧
      res.val.1.toList.Pairwise (fun a b => a.2 < b.2) ∧
      res.val.2.1.toList.Pairwise (fun a b => a.2 < b.2) ∧
      (∀ (x : Fin K) (i : ℕ), (x, i) ∈ res.val.1.toList ↔ ∃ hi : i < T.size, T[i] = .param x) ∧
      (∀ (c : Fin U) (i : ℕ), (c, i) ∈ res.val.2.1.toList ↔ ∃ hi : i < T.size, T[i] = .static c) ∧
      (∀ (i : ℕ) (hi : i < T.size) (c : Fin U),
        T[i] = .static c → res.val.2.2[i]? = some (.static c)) ∧
      res.cost ≤ 3 * rem + 1 := by
  intro rem
  induction rem with
  | zero =>
    intro pos pOccs sOccs prev0 hlen hsz hpsz hpp hps _ _ hpm hsm hprev
    have hpos : pos = T.size := by omega
    subst hpos
    simp only [extractOccsLoopM, CostM.val_bind, CostM.cost_bind, cost_tick, CostM.val_pure,
      CostM.cost_pure]
    exact ⟨hsz, hpsz, hpp, hps, hpm, hsm, hprev, by omega⟩
  | succ rem' ih =>
    intro pos pOccs sOccs prev0 hlen hsz hpsz hpp hps hp_lt hs_lt hpm hsm hprev
    have hpos_lt : pos < T.size := by omega
    rw [extractOccsLoopM, dite_eq_left_of_eq_true (eq_true hpos_lt)]
    simp only [CostM.val_bind, CostM.cost_bind, cost_tick]
    cases hT : T[pos] with
    | param x =>
      simp only [CostM.val_bind, CostM.cost_bind, val_arrPush, cost_arrPush]
      have hpp' : (pOccs.push (x, pos)).toList.Pairwise (fun a b => a.2 < b.2) := by
        rw [Array.toList_push, List.pairwise_append]
        exact ⟨hpp, List.pairwise_singleton _ _, fun a ha b hb => by
          rw [List.mem_singleton.mp hb]; exact hp_lt a ha⟩
      have hpm' : ∀ (y : Fin K) (i : ℕ),
          (y, i) ∈ (pOccs.push (x, pos)).toList ↔
            ∃ hi : i < pos + 1, T[i]'(by omega) = .param y := by
        intro y i
        rw [Array.toList_push, List.mem_append, List.mem_singleton, hpm y i]
        constructor
        · rintro (⟨hi, hTi⟩ | heq)
          · exact ⟨by omega, hTi⟩
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact ⟨Nat.lt_succ_self _, hT⟩
        · rintro ⟨hi, hTi⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
          · exact Or.inl ⟨hlt, hTi⟩
          · rw [hT] at hTi; exact Or.inr (Prod.ext (PSym.param.inj hTi).symm rfl)
      have hsm' : ∀ (c : Fin U) (i : ℕ),
          (c, i) ∈ sOccs.toList ↔ ∃ hi : i < pos + 1, T[i]'(by omega) = .static c := by
        intro c i
        rw [hsm c i]
        constructor
        · rintro ⟨hi, hTi⟩; exact ⟨by omega, hTi⟩
        · rintro ⟨hi, hTi⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
          · exact ⟨hlt, hTi⟩
          · rw [hT] at hTi; cases hTi
      have hprev' : ∀ (i : ℕ) (hi : i < pos + 1) (c : Fin U),
          T[i]'(by omega) = .static c →
          (prev0.push (.dist 0))[i]? = some (.static c) := by
        intro i hi c hTi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · rw [Array.getElem?_eq_getElem (by simp [hpsz]; omega), Array.getElem_push_lt (by omega),
            ← Array.getElem?_eq_getElem (by omega)]
          exact hprev i hlt c hTi
        · rw [hT] at hTi; cases hTi
      have hrec := ih (pos + 1) (pOccs.push (x, pos)) sOccs (prev0.push (.dist 0)) (by omega)
        (by simp; omega) (by simp [hpsz]) hpp' hps
        (fun p hp => by
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
          rcases hp with h1 | rfl
          · exact Nat.lt_succ_of_lt (hp_lt p h1)
          · exact Nat.lt_succ_self _)
        (fun p hp => Nat.lt_succ_of_lt (hs_lt p hp)) hpm' hsm' hprev'
      exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1,
        hrec.2.2.2.2.2.2.1, by have := hrec.2.2.2.2.2.2.2; omega⟩
    | static c =>
      simp only [CostM.val_bind, CostM.cost_bind, val_arrPush, cost_arrPush]
      have hps' : (sOccs.push (c, pos)).toList.Pairwise (fun a b => a.2 < b.2) := by
        rw [Array.toList_push, List.pairwise_append]
        exact ⟨hps, List.pairwise_singleton _ _, fun a ha b hb => by
          rw [List.mem_singleton.mp hb]; exact hs_lt a ha⟩
      have hpm' : ∀ (y : Fin K) (i : ℕ),
          (y, i) ∈ pOccs.toList ↔ ∃ hi : i < pos + 1, T[i]'(by omega) = .param y := by
        intro y i
        rw [hpm y i]
        constructor
        · rintro ⟨hi, hTi⟩; exact ⟨by omega, hTi⟩
        · rintro ⟨hi, hTi⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
          · exact ⟨hlt, hTi⟩
          · rw [hT] at hTi; cases hTi
      have hsm' : ∀ (c' : Fin U) (i : ℕ),
          (c', i) ∈ (sOccs.push (c, pos)).toList ↔
            ∃ hi : i < pos + 1, T[i]'(by omega) = .static c' := by
        intro c' i
        rw [Array.toList_push, List.mem_append, List.mem_singleton, hsm c' i]
        constructor
        · rintro (⟨hi, hTi⟩ | heq)
          · exact ⟨by omega, hTi⟩
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact ⟨Nat.lt_succ_self _, hT⟩
        · rintro ⟨hi, hTi⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
          · exact Or.inl ⟨hlt, hTi⟩
          · rw [hT] at hTi; exact Or.inr (Prod.ext (PSym.static.inj hTi).symm rfl)
      have hprev' : ∀ (i : ℕ) (hi : i < pos + 1) (c' : Fin U),
          T[i]'(by omega) = .static c' →
          (prev0.push (.static c))[i]? = some (.static c') := by
        intro i hi c' hTi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · rw [Array.getElem?_eq_getElem (by simp [hpsz]; omega), Array.getElem_push_lt (by omega),
            ← Array.getElem?_eq_getElem (by omega)]
          exact hprev i hlt c' hTi
        · rw [hT] at hTi
          have hcc' : c = c' := PSym.static.inj hTi
          subst hcc'
          rw [Array.getElem?_eq_getElem (by simp [hpsz])]
          congr 1
          have hget : (prev0.push (.static c))[prev0.size]'(by simp) = .static c :=
            Array.getElem_push_eq
          simpa only [hpsz] using hget
      have hrec := ih (pos + 1) pOccs (sOccs.push (c, pos)) (prev0.push (.static c)) (by omega)
        (by simp; omega) (by simp [hpsz]) hpp hps'
        (fun p hp => Nat.lt_succ_of_lt (hp_lt p hp))
        (fun p hp => by
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
          rcases hp with h1 | rfl
          · exact Nat.lt_succ_of_lt (hs_lt p h1)
          · exact Nat.lt_succ_self _)
        hpm' hsm' hprev'
      exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1,
        hrec.2.2.2.2.2.2.1, by have := hrec.2.2.2.2.2.2.2; omega⟩

private theorem getLast?_eq_getElem?_sub_one {α : Type*} :
    ∀ (l : List α), l.getLast? = l[l.length - 1]?
  | [] => rfl
  | [_] => rfl
  | _ :: b :: bs => by
    simp only [List.getLast?_cons_cons, List.length_cons, Nat.add_sub_cancel,
      List.getElem?_cons_succ]
    have h := getLast?_eq_getElem?_sub_one (b :: bs)
    simpa only [List.length_cons, Nat.add_sub_cancel] using h

private theorem nodup_idxOf_getElem {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, l.Nodup → ∀ (i : ℕ) (hi : i < l.length), l.idxOf l[i] = i
  | [], _, i, hi => by simp at hi
  | a :: as, hnd, 0, _ => by simp
  | a :: as, hnd, i + 1, hi => by
    obtain ⟨ha_notin, has_nd⟩ := List.nodup_cons.mp hnd
    have hi' : i < as.length := Nat.lt_of_succ_lt_succ hi
    have hne : a ≠ as[i]'hi' := fun h => ha_notin (h ▸ List.getElem_mem hi')
    have hbeq : (a == as[i]'hi') = false := beq_false_of_ne hne
    simp only [List.getElem_cons_succ, List.idxOf_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [nodup_idxOf_getElem has_nd i hi']

/-- Helper: in a list sorted strictly lexicographically on `(Fin K × ℕ)` representing all
parameter occurrences of `T`, consecutive entries with the same `x` determine `lastParamPosBefore`.
-/
private theorem lastParamPosBefore_of_sorted_occs {K U : ℕ} {T : Array (PSym (Fin K) (Fin U))}
    {sortedP : Array (Fin K × ℕ)}
    (hmem : ∀ (x : Fin K) (i : ℕ), (x, i) ∈ sortedP.toList ↔ ∃ hi : i < T.size, T[i] = .param x)
    (hpw : sortedP.toList.Pairwise (fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)))
    {idx : ℕ} (hidx : idx < sortedP.size) :
    (∀ h0 : 0 < idx, sortedP[idx - 1].1 = sortedP[idx].1 →
      lastParamPosBefore T.toList sortedP[idx].1 sortedP[idx].2 = some sortedP[idx - 1].2) ∧
    ((idx = 0 ∨ ∃ h0 : 0 < idx, sortedP[idx - 1].1 ≠ sortedP[idx].1) →
      lastParamPosBefore T.toList sortedP[idx].1 sortedP[idx].2 = none) := by
  set x := sortedP[idx].1
  set pos := sortedP[idx].2
  have hmem_idx : (x, pos) ∈ sortedP.toList := Array.getElem_mem_toList hidx
  obtain ⟨hpos_lt, hTpos⟩ := (hmem x pos).mp hmem_idx
  have hpw_get : ∀ (a b : ℕ) (ha : a < sortedP.size) (hb : b < sortedP.size), a < b →
      sortedP[a].1 < sortedP[b].1 ∨ (sortedP[a].1 = sortedP[b].1 ∧
        sortedP[a].2 < sortedP[b].2) := by
    intro a b ha hb hab
    exact List.pairwise_iff_getElem.mp hpw a b (by simpa using ha) (by simpa using hb) hab
  constructor
  · intro h0 hprev_x
    have hprev_lt : idx - 1 < sortedP.size := by omega
    have hlt_ord := hpw_get (idx - 1) idx hprev_lt hidx (by omega)
    have hpos_lt' : sortedP[idx - 1].2 < pos := by
      rcases hlt_ord with h1 | ⟨_, h2⟩
      · exact absurd h1 (by rw [hprev_x]; exact lt_irrefl _)
      · exact h2
    have hmem_prev : (x, sortedP[idx - 1].2) ∈ sortedP.toList := by
      have hx_eq : x = sortedP[idx - 1].1 := hprev_x.symm
      rw [hx_eq]; exact Array.getElem_mem_toList hprev_lt
    obtain ⟨hprev_T, hTprev⟩ := (hmem x sortedP[idx - 1].2).mp hmem_prev
    rw [lastParamPosBefore_eq_some_iff]
    refine ⟨hpos_lt', by simpa using hprev_T, hTprev, fun j hj1 hj2 hjT hTj => ?_⟩
    obtain ⟨k, hk_list, hk_eq⟩ := List.mem_iff_getElem.mp ((hmem x j).mpr ⟨by simpa using hjT, hTj⟩)
    have hk : k < sortedP.size := by simpa using hk_list
    have hk_eq' : sortedP[k]'hk = (x, j) := hk_eq
    have hk_fst : (sortedP[k]'hk).1 = x := by rw [hk_eq']
    have hk_snd : (sortedP[k]'hk).2 = j := by rw [hk_eq']
    have hpos_def : pos = sortedP[idx].2 := rfl
    rcases lt_trichotomy k (idx - 1) with hlt1 | rfl | hgt1
    · rcases hpw_get k (idx - 1) hk hprev_lt hlt1 with h1 | ⟨_, h2⟩
      · rw [hk_fst, hprev_x] at h1; exact lt_irrefl _ h1
      · omega
    · omega
    · rcases lt_trichotomy k idx with hlt2 | rfl | hgt2
      · omega
      · omega
      · rcases hpw_get idx k hidx hk hgt2 with h1 | ⟨_, h2⟩
        · rw [hk_fst] at h1; exact lt_irrefl _ h1
        · omega
  · intro hfirst
    rw [lastParamPosBefore_eq_none_iff]
    intro j hj hjT hTj
    obtain ⟨k, hk_list, hk_eq⟩ := List.mem_iff_getElem.mp ((hmem x j).mpr ⟨by simpa using hjT, hTj⟩)
    have hk : k < sortedP.size := by simpa using hk_list
    have hk_eq' : sortedP[k]'hk = (x, j) := hk_eq
    have hk_fst : (sortedP[k]'hk).1 = x := by rw [hk_eq']
    have hk_snd : (sortedP[k]'hk).2 = j := by rw [hk_eq']
    have hpos_def : pos = sortedP[idx].2 := rfl
    rcases lt_trichotomy k idx with hlt | rfl | hgt
    · rcases hfirst with rfl | ⟨h0, hne⟩
      · omega
      · have hprev_lt : idx - 1 < sortedP.size := by omega
        have hle_prev : k ≤ idx - 1 := by omega
        rcases hle_prev.eq_or_lt with rfl | hk_lt_prev
        · exact hne hk_fst
        · rcases hpw_get k (idx - 1) hk hprev_lt hk_lt_prev with h1 | ⟨h1, _⟩
          · rcases hpw_get (idx - 1) idx hprev_lt hidx (by omega) with h2 | ⟨h2, _⟩
            · rw [hk_fst] at h1; exact lt_asymm h1 h2
            · exact hne h2
          · exact hne (h1.symm.trans hk_fst)
    · omega
    · rcases hpw_get idx k hidx hk hgt with h1 | ⟨_, h2⟩
      · rw [hk_fst] at h1; exact lt_irrefl _ h1
      · omega

private theorem processSortedParamsLoopM_spec {K U : ℕ} {T : Array (PSym (Fin K) (Fin U))}
    {sortedP : Array (Fin K × ℕ)}
    (hmem : ∀ (x : Fin K) (i : ℕ), (x, i) ∈ sortedP.toList ↔ ∃ hi : i < T.size, T[i] = .param x)
    (hpw : sortedP.toList.Pairwise (fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))) :
    ∀ (rem idx : ℕ) (prevOpt : Option (Fin K × ℕ)) (curRank : ℕ)
      (distinctP : Array (Fin K)) (paramRanks : Array ℕ) (prevT : Array (PrevSym (Fin U))),
      (hlen : idx + rem = sortedP.size) →
      (hpr_sz : paramRanks.size = T.size) →
      (hpt_sz : prevT.size = T.size) →
      distinctP.toList.Pairwise (· < ·) →
      (∀ x, x ∈ distinctP.toList ↔ ∃ p ∈ sortedP.toList.take idx, p.1 = x) →
      (idx = 0 → prevOpt = none) →
      (∀ h0 : 0 < idx, prevOpt = some (sortedP[idx - 1]'(by omega)) ∧
        curRank + 1 = distinctP.size ∧
        distinctP.toList.getLast? = some (sortedP[idx - 1]'(by omega)).1) →
      (∀ (j : ℕ) (hj : j < idx),
        paramRanks[(sortedP[j]'(by omega)).2]! =
          distinctP.toList.idxOf (sortedP[j]'(by omega)).1 ∧
        ∃ hpos : (sortedP[j]'(by omega)).2 < T.size,
          prevT[(sortedP[j]'(by omega)).2]? =
            some (prevSymAt T.toList (sortedP[j]'(by omega)).2 (by simpa using hpos))) →
      (∀ (i : ℕ) (hi : i < T.size) (c : Fin U),
        T[i] = .static c → prevT[i]? = some (.static c)) →
      let res := processSortedParamsLoopM sortedP idx rem prevOpt curRank distinctP paramRanks prevT
      res.val.1.toList.Pairwise (· < ·) ∧
      (∀ x, x ∈ res.val.1.toList ↔ x ∈ paramChars T.toList) ∧
      res.val.2.1.size = T.size ∧
      res.val.2.2.size = T.size ∧
      (∀ (i : ℕ) (hi : i < T.size) (x : Fin K),
        T[i] = .param x → res.val.2.1[i]! = res.val.1.toList.idxOf x) ∧
      (∀ (i : ℕ) (hi : i < T.size),
        res.val.2.2[i]? = some (prevSymAt T.toList i (by simpa using hi))) ∧
      res.cost ≤ 4 * rem + 1 := by
  intro rem
  induction rem with
  | zero =>
    intro idx prevOpt curRank distinctP paramRanks prevT hlen hpr_sz hpt_sz hdp_pw hdp_mem
      _ _ hdone hstat
    have hidx : idx = sortedP.size := by omega
    subst hidx
    simp only [processSortedParamsLoopM, CostM.val_bind, CostM.cost_bind, cost_tick,
      CostM.val_pure, CostM.cost_pure]
    have htake_all : sortedP.toList.take sortedP.size = sortedP.toList := by simp
    refine ⟨hdp_pw, fun x => ?_, hpr_sz, hpt_sz, ?_, ?_, by omega⟩
    · rw [hdp_mem x, htake_all, mem_paramChars_iff, List.mem_iff_getElem]
      constructor
      · rintro ⟨⟨y, pos⟩, hp, rfl⟩
        obtain ⟨hpos, hTpos⟩ := (hmem y pos).mp hp
        exact ⟨pos, by simpa using hpos, hTpos⟩
      · rintro ⟨pos, hpos, hTpos⟩
        exact ⟨(x, pos), (hmem x pos).mpr ⟨by simpa using hpos, hTpos⟩, rfl⟩
    · intro i hi x hTi
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ((hmem x i).mpr ⟨hi, hTi⟩)
      have hj' : j < sortedP.size := by simpa using hj
      have hdj := hdone j hj'
      have hjeq' : sortedP[j] = (x, i) := hjeq
      have hx_eq : sortedP[j].1 = x := congrArg Prod.fst hjeq'
      have hi_eq : sortedP[j].2 = i := congrArg Prod.snd hjeq'
      rw [← hi_eq, ← hx_eq]; exact hdj.1
    · intro i hi
      cases hTi : T[i] with
      | static c =>
        rw [hstat i hi c hTi, prevSymAt_static T.toList (by simpa using hi) hTi]
      | param x =>
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ((hmem x i).mpr ⟨hi, hTi⟩)
        have hj' : j < sortedP.size := by simpa using hj
        obtain ⟨_, hpos, hpt⟩ := hdone j hj'
        have hjeq' : sortedP[j] = (x, i) := hjeq
        have hi_eq : sortedP[j].2 = i := congrArg Prod.snd hjeq'
        simpa only [hi_eq] using hpt
  | succ rem' ih =>
    intro idx prevOpt curRank distinctP paramRanks prevT hlen hpr_sz hpt_sz hdp_pw hdp_mem
      hprev0 hprev_pos hdone hstat
    have hidx_lt : idx < sortedP.size := by omega
    set x := sortedP[idx].1
    set pos := sortedP[idx].2
    obtain ⟨hpos_lt, hTpos⟩ := (hmem x pos).mp (Array.getElem_mem_toList hidx_lt)
    have hpw_get : ∀ (a b : ℕ) (ha : a < sortedP.size) (hb : b < sortedP.size), a < b →
        sortedP[a].1 < sortedP[b].1 ∨ (sortedP[a].1 = sortedP[b].1 ∧ sortedP[a].2 < sortedP[b].2) :=
      fun a b ha hb hab => List.pairwise_iff_getElem.mp hpw a b (by simpa using ha)
        (by simpa using hb) hab
    -- Key fact: `pos` never equals `sortedP[j].2` for any `j < idx` (positions are distinct).
    have hpos_ne_prev : ∀ (j : ℕ) (hj : j < idx), sortedP[j].2 ≠ pos := by
      intro j hj heq
      obtain ⟨hjT, hTj⟩ := (hmem sortedP[j].1 sortedP[j].2).mp (Array.getElem_mem_toList (by omega))
      have hTi : T[pos]'hpos_lt = .param sortedP[j].1 := by simpa [heq] using hTj
      rw [hTpos] at hTi
      have hxeq : sortedP[j].1 = x := (PSym.param.inj hTi).symm
      rcases hpw_get j idx (by omega) hidx_lt hj with h1 | ⟨_, h2⟩
      · exact lt_irrefl _ (hxeq ▸ h1)
      · exact lt_irrefl _ (heq ▸ h2)
    -- Key fact: `prevT` write at `pos` preserves all static positions (since `T[pos] = .param x`).
    have hstat_upd : ∀ v, ∀ (i : ℕ) (hi : i < T.size) (c : Fin U),
        T[i] = .static c → (prevT.setIfInBounds pos v)[i]? = some (.static c) := by
      intro v i hi c hTi
      have hne : pos ≠ i := by rintro rfl; rw [hTpos] at hTi; cases hTi
      rw [Array.getElem?_eq_getElem (by simp [hpt_sz, hi]),
        Array.getElem_setIfInBounds_ne (by omega) hne,
        ← Array.getElem?_eq_getElem (by omega)]
      exact hstat i hi c hTi
    have hlp := lastParamPosBefore_of_sorted_occs hmem hpw hidx_lt
    -- Helper for the "new parameter `x`" branch (both `prevOpt = none` and `x ≠ y`).
    have hnew_branch :
        (idx = 0 ∨ ∃ h0 : 0 < idx, sortedP[idx - 1].1 ≠ x) →
        let r := distinctP.size
        let distinctP' := distinctP.push x
        let paramRanks' := paramRanks.setIfInBounds pos r
        let prevT' := prevT.setIfInBounds pos (.dist 0)
        let res := processSortedParamsLoopM sortedP (idx + 1) rem' (some (x, pos)) r
          distinctP' paramRanks' prevT'
        res.val.1.toList.Pairwise (· < ·) ∧
        (∀ z, z ∈ res.val.1.toList ↔ z ∈ paramChars T.toList) ∧
        res.val.2.1.size = T.size ∧
        res.val.2.2.size = T.size ∧
        (∀ (i : ℕ) (hi : i < T.size) (z : Fin K),
          T[i] = .param z → res.val.2.1[i]! = res.val.1.toList.idxOf z) ∧
        (∀ (i : ℕ) (hi : i < T.size),
          res.val.2.2[i]? = some (prevSymAt T.toList i (by simpa using hi))) ∧
        res.cost ≤ 4 * rem' + 1 := by
      intro hfirst
      -- Every `z ∈ distinctP.toList` satisfies `z < x`.
      have hlt_x : ∀ z ∈ distinctP.toList, z < x := by
        intro z hz
        obtain ⟨p, hp, rfl⟩ := (hdp_mem z).mp hz
        obtain ⟨j, hj_len, hjeq⟩ := List.mem_iff_getElem.mp hp
        rw [List.length_take] at hj_len
        have hj : j < idx := lt_of_lt_of_le hj_len (min_le_left _ _)
        rw [List.getElem_take] at hjeq
        have hjp : sortedP[j]'(by omega) = p := hjeq
        rcases hpw_get j idx (by omega) hidx_lt hj with h1 | ⟨h1, _⟩
        · rwa [hjp] at h1
        · exfalso
          rcases hfirst with rfl | ⟨h0, hne⟩
          · omega
          · rcases (show j ≤ idx - 1 by omega).eq_or_lt with rfl | hjlt
            · exact hne h1
            · rcases hpw_get j (idx - 1) (by omega) (by omega) hjlt with ha | ⟨ha, _⟩
              · rcases hpw_get (idx - 1) idx (by omega) hidx_lt (by omega) with hb | ⟨hb, _⟩
                · rw [h1] at ha; exact lt_asymm ha hb
                · exact hne hb
              · exact hne (ha.symm.trans h1)
      have hdp_pw' : (distinctP.push x).toList.Pairwise (· < ·) := by
        rw [Array.toList_push, List.pairwise_append]
        exact ⟨hdp_pw, List.pairwise_singleton _ _, fun z hz w hw => by
          rw [List.mem_singleton.mp hw]; exact hlt_x z hz⟩
      have hx_notin : x ∉ distinctP.toList := fun hx => lt_irrefl _ (hlt_x x hx)
      have hdp_mem' : ∀ z, z ∈ (distinctP.push x).toList ↔
          ∃ p ∈ sortedP.toList.take (idx + 1), p.1 = z := by
        intro z
        rw [Array.toList_push, List.mem_append, List.mem_singleton, hdp_mem z,
          List.take_succ_eq_append_getElem (by simpa using hidx_lt)]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro (⟨p, hp, rfl⟩ | rfl)
          · exact ⟨p, Or.inl hp, rfl⟩
          · exact ⟨sortedP[idx], Or.inr rfl, rfl⟩
        · rintro ⟨p, hp | rfl, rfl⟩
          · exact Or.inl ⟨p, hp, rfl⟩
          · exact Or.inr rfl
      have hprev_pos' : ∀ h0 : 0 < idx + 1,
          some (x, pos) = some (sortedP[idx + 1 - 1]'(by omega)) ∧
          distinctP.size + 1 = (distinctP.push x).size ∧
          (distinctP.push x).toList.getLast? = some (sortedP[idx + 1 - 1]'(by omega)).1 :=
            fun _ => by
        simp [x, pos, Array.toList_push]
      have hdone' : ∀ (j : ℕ) (hj : j < idx + 1),
          (paramRanks.setIfInBounds pos distinctP.size)[(sortedP[j]'(by omega)).2]! =
            (distinctP.push x).toList.idxOf (sortedP[j]'(by omega)).1 ∧
          ∃ hp : (sortedP[j]'(by omega)).2 < T.size,
            (prevT.setIfInBounds pos (.dist 0))[(sortedP[j]'(by omega)).2]? =
              some (prevSymAt T.toList (sortedP[j]'(by omega)).2 (by simpa using hp)) := by
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj_lt | rfl
        · obtain ⟨hpr_j, hp_lt, hpt_j⟩ := hdone j hj_lt
          have hne_p : pos ≠ sortedP[j].2 := (hpos_ne_prev j hj_lt).symm
          have hz_in : sortedP[j].1 ∈ distinctP.toList := by
            rw [hdp_mem]
            refine ⟨sortedP[j]'(by omega), ?_, rfl⟩
            rw [List.mem_iff_getElem]
            refine ⟨j, by rw [List.length_take]; simp; omega, by rw [List.getElem_take]; rfl⟩
          refine ⟨?_, hp_lt, ?_⟩
          · rw [getElem!_pos _ _ (by simp [hpr_sz, hp_lt]),
              Array.getElem_setIfInBounds_ne (by omega) hne_p,
              ← getElem!_pos paramRanks _ (by omega), hpr_j, Array.toList_push,
              List.idxOf_append_of_mem hz_in]
          · rw [Array.getElem?_eq_getElem (by simp [hpt_sz, hp_lt]),
              Array.getElem_setIfInBounds_ne (by omega) hne_p,
              ← Array.getElem?_eq_getElem (by omega)]
            exact hpt_j
        · have hpos_eq : (sortedP[j]'hidx_lt).2 = pos := rfl
          have hx_eq : (sortedP[j]'hidx_lt).1 = x := rfl
          refine ⟨?_, by rw [hpos_eq]; exact hpos_lt, ?_⟩
          · rw [hpos_eq, hx_eq, getElem!_pos _ _ (by simp [hpr_sz, hpos_lt]),
              Array.getElem_setIfInBounds_self (by rw [Array.size_setIfInBounds]; omega),
              Array.toList_push, List.idxOf_append_of_notMem hx_notin, List.idxOf_cons_self,
              Nat.add_zero, Array.length_toList]
          · simp only [hpos_eq]
            rw [Array.getElem?_eq_getElem (by simp [hpt_sz, hpos_lt]),
              Array.getElem_setIfInBounds_self (by rw [Array.size_setIfInBounds]; omega),
              prevSymAt_param_none T.toList (by simpa using hpos_lt) hTpos (hlp.2 hfirst)]
      exact ih (idx + 1) (some (x, pos)) distinctP.size (distinctP.push x)
        (paramRanks.setIfInBounds pos distinctP.size) (prevT.setIfInBounds pos (.dist 0))
        (by omega) (by simp [hpr_sz]) (by simp [hpt_sz]) hdp_pw' hdp_mem'
        (fun h => by omega) hprev_pos' hdone' (hstat_upd (.dist 0))
    rw [processSortedParamsLoopM, dite_eq_left_of_eq_true (eq_true hidx_lt)]
    simp only [CostM.val_bind, CostM.cost_bind, cost_tick]
    cases hpo : prevOpt with
    | none =>
      have hidx0 : idx = 0 := by
        by_contra hne
        have := (hprev_pos (by omega)).1
        rw [hpo] at this; cases this
      have hrec := hnew_branch (Or.inl hidx0)
      simp only [CostM.val_bind, CostM.cost_bind, val_arrPush, cost_arrPush, val_arrWrite,
        cost_arrWrite]
      dsimp only [x, pos] at hrec
      exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1,
        by have := hrec.2.2.2.2.2.2; omega⟩
    | some yp =>
      rcases yp with ⟨y, prevPos⟩
      have h0 : 0 < idx := by
        by_contra hle; have h0' : idx = 0 := by omega
        have := hprev0 h0'; rw [hpo] at this; cases this
      obtain ⟨hpo_eq, hcr_eq, hlast_eq⟩ := hprev_pos h0
      rw [hpo] at hpo_eq
      have hy_eq : y = sortedP[idx - 1].1 := congrArg Prod.fst (Option.some.inj hpo_eq)
      have hpp_eq : prevPos = sortedP[idx - 1].2 := congrArg Prod.snd (Option.some.inj hpo_eq)
      by_cases hxy : x = y
      · have hbeq : (sortedP[idx].1 == y) = true := beq_iff_eq.mpr hxy
        simp only [hbeq, ↓reduceIte, CostM.val_bind, CostM.cost_bind, val_arrWrite, cost_arrWrite]
        have hprev_x : sortedP[idx - 1].1 = x := hy_eq.symm.trans hxy.symm
        have hdp_mem' : ∀ z, z ∈ distinctP.toList ↔
            ∃ p ∈ sortedP.toList.take (idx + 1), p.1 = z := by
          intro z
          rw [hdp_mem z, List.take_succ_eq_append_getElem (by simpa using hidx_lt)]
          simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro ⟨p, hp, rfl⟩; exact ⟨p, Or.inl hp, rfl⟩
          · rintro ⟨p, hp | rfl, rfl⟩
            · exact ⟨p, hp, rfl⟩
            · refine ⟨sortedP[idx - 1], ?_, hprev_x⟩
              rw [List.mem_iff_getElem]
              exact ⟨idx - 1, by rw [List.length_take]; simp; omega, by rw [List.getElem_take]; rfl⟩
        have hx_idxOf : distinctP.toList.idxOf x = curRank := by
          have hlast_pos : distinctP.size - 1 < distinctP.toList.length := by
            rw [Array.length_toList]; omega
          have hlast_get : distinctP.toList[distinctP.size - 1]'hlast_pos = x := by
            have hget := getLast?_eq_getElem?_sub_one distinctP.toList
            rw [hlast_eq, Array.length_toList, List.getElem?_eq_getElem hlast_pos] at hget
            exact (Option.some.inj hget).symm.trans hprev_x
          have hnd : distinctP.toList.Nodup := hdp_pw.imp fun h => ne_of_lt h
          have hidx_eq := nodup_idxOf_getElem hnd (distinctP.size - 1) hlast_pos
          rw [hlast_get] at hidx_eq
          omega
        have hprev_pos' : ∀ _ : 0 < idx + 1,
            some (x, pos) = some (sortedP[idx + 1 - 1]'(by omega)) ∧
            curRank + 1 = distinctP.size ∧
            distinctP.toList.getLast? = some (sortedP[idx + 1 - 1]'(by omega)).1 := fun _ => by
          refine ⟨rfl, hcr_eq, ?_⟩
          simpa only [Nat.add_sub_cancel, hprev_x] using hlast_eq
        have hdone' : ∀ (j : ℕ) (hj : j < idx + 1),
            (paramRanks.setIfInBounds pos curRank)[(sortedP[j]'(by omega)).2]! =
              distinctP.toList.idxOf (sortedP[j]'(by omega)).1 ∧
            ∃ hp : (sortedP[j]'(by omega)).2 < T.size,
              (prevT.setIfInBounds pos (.dist (pos - prevPos)))[(sortedP[j]'(by omega)).2]? =
                some (prevSymAt T.toList (sortedP[j]'(by omega)).2 (by simpa using hp)) := by
          intro j hj
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj_lt | rfl
          · obtain ⟨hpr_j, hp_lt, hpt_j⟩ := hdone j hj_lt
            have hne_p : pos ≠ sortedP[j].2 := (hpos_ne_prev j hj_lt).symm
            refine ⟨?_, hp_lt, ?_⟩
            · rw [getElem!_pos _ _ (by simp [hpr_sz, hp_lt]),
                Array.getElem_setIfInBounds_ne (by omega) hne_p,
                ← getElem!_pos paramRanks _ (by omega)]
              exact hpr_j
            · rw [Array.getElem?_eq_getElem (by simp [hpt_sz, hp_lt]),
                Array.getElem_setIfInBounds_ne (by omega) hne_p,
                ← Array.getElem?_eq_getElem (by omega)]
              exact hpt_j
          · have hpos_eq : (sortedP[j]'hidx_lt).2 = pos := rfl
            have hx_eq : (sortedP[j]'hidx_lt).1 = x := rfl
            refine ⟨?_, by rw [hpos_eq]; exact hpos_lt, ?_⟩
            · rw [hpos_eq, hx_eq, getElem!_pos _ _ (by simp [hpr_sz, hpos_lt]),
                Array.getElem_setIfInBounds_self (by rw [Array.size_setIfInBounds]; omega),
                hx_idxOf]
            · simp only [hpos_eq]
              rw [Array.getElem?_eq_getElem (by simp [hpt_sz, hpos_lt]),
                Array.getElem_setIfInBounds_self (by rw [Array.size_setIfInBounds]; omega), hpp_eq,
                prevSymAt_param_some T.toList (by simpa using hpos_lt) hTpos (hlp.1 h0 hprev_x)]
        have hrec := ih (idx + 1) (some (x, pos)) curRank distinctP
          (paramRanks.setIfInBounds pos curRank) (prevT.setIfInBounds pos (.dist (pos - prevPos)))
          (by omega) (by simp [hpr_sz]) (by simp [hpt_sz]) hdp_pw hdp_mem'
          (fun h => by omega) hprev_pos' hdone' (hstat_upd (.dist (pos - prevPos)))
        dsimp only [x, pos] at hrec
        exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1,
          by have := hrec.2.2.2.2.2.2; omega⟩
      · have hbeq : (sortedP[idx].1 == y) = false := beq_false_of_ne hxy
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, CostM.val_bind, CostM.cost_bind,
          val_arrPush, cost_arrPush, val_arrWrite, cost_arrWrite]
        have hne_prev : sortedP[idx - 1].1 ≠ x := fun h => hxy (hy_eq.trans h).symm
        have hrec := hnew_branch (Or.inr ⟨h0, hne_prev⟩)
        dsimp only [x, pos] at hrec
        exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1,
          by have := hrec.2.2.2.2.2.2; omega⟩

private theorem processSortedStaticsLoopM_spec {K U : ℕ} {T : Array (PSym (Fin K) (Fin U))}
    {sortedS : Array (Fin U × ℕ)}
    (hmem : ∀ (c : Fin U) (i : ℕ), (c, i) ∈ sortedS.toList ↔ ∃ hi : i < T.size, T[i] = .static c)
    (hpw : sortedS.toList.Pairwise (fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))) :
    ∀ (rem idx : ℕ) (prevOpt : Option (Fin U)) (curRank : ℕ)
      (distinctS : Array (Fin U)) (staticRanks : Array ℕ),
      (hlen : idx + rem = sortedS.size) →
      (hsr_sz : staticRanks.size = T.size) →
      distinctS.toList.Pairwise (· < ·) →
      (∀ c, c ∈ distinctS.toList ↔ ∃ p ∈ sortedS.toList.take idx, p.1 = c) →
      (idx = 0 → prevOpt = none) →
      (∀ h0 : 0 < idx, prevOpt = some (sortedS[idx - 1]'(by omega)).1 ∧
        curRank + 1 = distinctS.size ∧
        distinctS.toList.getLast? = some (sortedS[idx - 1]'(by omega)).1) →
      (∀ (j : ℕ) (hj : j < idx),
        staticRanks[(sortedS[j]'(by omega)).2]! =
          distinctS.toList.idxOf (sortedS[j]'(by omega)).1) →
      let res := processSortedStaticsLoopM sortedS idx rem prevOpt curRank distinctS staticRanks
      res.val.1.toList.Pairwise (· < ·) ∧
      (∀ c, c ∈ res.val.1.toList ↔ c ∈ staticChars T.toList) ∧
      res.val.2.size = T.size ∧
      (∀ (i : ℕ) (hi : i < T.size) (c : Fin U),
        T[i] = .static c → res.val.2[i]! = res.val.1.toList.idxOf c) ∧
      res.cost ≤ 3 * rem + 1 := by
  intro rem
  induction rem with
  | zero =>
    intro idx prevOpt curRank distinctS staticRanks hlen hsr_sz hds_pw hds_mem _ _ hdone
    have hidx : idx = sortedS.size := by omega
    subst hidx
    simp only [processSortedStaticsLoopM, CostM.val_bind, CostM.cost_bind, cost_tick,
      CostM.val_pure, CostM.cost_pure]
    have htake_all : sortedS.toList.take sortedS.size = sortedS.toList := by simp
    refine ⟨hds_pw, fun c => ?_, hsr_sz, ?_, by omega⟩
    · rw [hds_mem c, htake_all, mem_staticChars_iff, List.mem_iff_getElem]
      constructor
      · rintro ⟨⟨d, pos⟩, hp, rfl⟩
        obtain ⟨hpos, hTpos⟩ := (hmem d pos).mp hp
        exact ⟨pos, by simpa using hpos, hTpos⟩
      · rintro ⟨pos, hpos, hTpos⟩
        exact ⟨(c, pos), (hmem c pos).mpr ⟨by simpa using hpos, hTpos⟩, rfl⟩
    · intro i hi c hTi
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ((hmem c i).mpr ⟨hi, hTi⟩)
      have hj' : j < sortedS.size := by simpa using hj
      have hjeq' : sortedS[j] = (c, i) := hjeq
      have hc_eq : sortedS[j].1 = c := congrArg Prod.fst hjeq'
      have hi_eq : sortedS[j].2 = i := congrArg Prod.snd hjeq'
      rw [← hi_eq, ← hc_eq]; exact hdone j hj'
  | succ rem' ih =>
    intro idx prevOpt curRank distinctS staticRanks hlen hsr_sz hds_pw hds_mem
      hprev0 hprev_pos hdone
    have hidx_lt : idx < sortedS.size := by omega
    set c := sortedS[idx].1
    set pos := sortedS[idx].2
    obtain ⟨hpos_lt, hTpos⟩ := (hmem c pos).mp (Array.getElem_mem_toList hidx_lt)
    have hpw_get : ∀ (a b : ℕ) (ha : a < sortedS.size) (hb : b < sortedS.size), a < b →
        sortedS[a].1 < sortedS[b].1 ∨ (sortedS[a].1 = sortedS[b].1 ∧ sortedS[a].2 < sortedS[b].2) :=
      fun a b ha hb hab => List.pairwise_iff_getElem.mp hpw a b (by simpa using ha)
        (by simpa using hb) hab
    have hpos_ne_prev : ∀ (j : ℕ) (hj : j < idx), sortedS[j].2 ≠ pos := by
      intro j hj heq
      obtain ⟨_, hTj⟩ := (hmem sortedS[j].1 sortedS[j].2).mp (Array.getElem_mem_toList (by omega))
      have hTi : T[pos]'hpos_lt = .static sortedS[j].1 := by simpa [heq] using hTj
      rw [hTpos] at hTi
      have hceq : sortedS[j].1 = c := (PSym.static.inj hTi).symm
      rcases hpw_get j idx (by omega) hidx_lt hj with h1 | ⟨_, h2⟩
      · exact lt_irrefl _ (hceq ▸ h1)
      · exact lt_irrefl _ (heq ▸ h2)
    have hnew_branch :
        (idx = 0 ∨ ∃ h0 : 0 < idx, sortedS[idx - 1].1 ≠ c) →
        let r := distinctS.size
        let res := processSortedStaticsLoopM sortedS (idx + 1) rem' (some c) r
          (distinctS.push c) (staticRanks.setIfInBounds pos r)
        res.val.1.toList.Pairwise (· < ·) ∧
        (∀ d, d ∈ res.val.1.toList ↔ d ∈ staticChars T.toList) ∧
        res.val.2.size = T.size ∧
        (∀ (i : ℕ) (hi : i < T.size) (d : Fin U),
          T[i] = .static d → res.val.2[i]! = res.val.1.toList.idxOf d) ∧
        res.cost ≤ 3 * rem' + 1 := by
      intro hfirst
      have hlt_c : ∀ d ∈ distinctS.toList, d < c := by
        intro d hd
        obtain ⟨p, hp, rfl⟩ := (hds_mem d).mp hd
        obtain ⟨j, hj_len, hjeq⟩ := List.mem_iff_getElem.mp hp
        rw [List.length_take] at hj_len
        have hj : j < idx := lt_of_lt_of_le hj_len (min_le_left _ _)
        rw [List.getElem_take] at hjeq
        have hjp : sortedS[j]'(by omega) = p := hjeq
        rcases hpw_get j idx (by omega) hidx_lt hj with h1 | ⟨h1, _⟩
        · rwa [hjp] at h1
        · exfalso
          rcases hfirst with rfl | ⟨h0, hne⟩
          · omega
          · rcases (show j ≤ idx - 1 by omega).eq_or_lt with rfl | hjlt
            · exact hne h1
            · rcases hpw_get j (idx - 1) (by omega) (by omega) hjlt with ha | ⟨ha, _⟩
              · rcases hpw_get (idx - 1) idx (by omega) hidx_lt (by omega) with hb | ⟨hb, _⟩
                · rw [h1] at ha; exact lt_asymm ha hb
                · exact hne hb
              · exact hne (ha.symm.trans h1)
      have hds_pw' : (distinctS.push c).toList.Pairwise (· < ·) := by
        rw [Array.toList_push, List.pairwise_append]
        exact ⟨hds_pw, List.pairwise_singleton _ _, fun d hd e he => by
          rw [List.mem_singleton.mp he]; exact hlt_c d hd⟩
      have hc_notin : c ∉ distinctS.toList := fun hc => lt_irrefl _ (hlt_c c hc)
      have hds_mem' : ∀ d, d ∈ (distinctS.push c).toList ↔
          ∃ p ∈ sortedS.toList.take (idx + 1), p.1 = d := by
        intro d
        rw [Array.toList_push, List.mem_append, List.mem_singleton, hds_mem d,
          List.take_succ_eq_append_getElem (by simpa using hidx_lt)]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro (⟨p, hp, rfl⟩ | rfl)
          · exact ⟨p, Or.inl hp, rfl⟩
          · exact ⟨sortedS[idx], Or.inr rfl, rfl⟩
        · rintro ⟨p, hp | rfl, rfl⟩
          · exact Or.inl ⟨p, hp, rfl⟩
          · exact Or.inr rfl
      have hprev_pos' : ∀ _ : 0 < idx + 1,
          some c = some (sortedS[idx + 1 - 1]'(by omega)).1 ∧
          distinctS.size + 1 = (distinctS.push c).size ∧
          (distinctS.push c).toList.getLast? = some (sortedS[idx + 1 - 1]'(by omega)).1 :=
            fun _ => by
        simp [c, Array.toList_push]
      have hdone' : ∀ (j : ℕ) (hj : j < idx + 1),
          (staticRanks.setIfInBounds pos distinctS.size)[(sortedS[j]'(by omega)).2]! =
            (distinctS.push c).toList.idxOf (sortedS[j]'(by omega)).1 := by
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj_lt | rfl
        · have hsr_j := hdone j hj_lt
          have hne_p : pos ≠ sortedS[j].2 := (hpos_ne_prev j hj_lt).symm
          obtain ⟨hp_lt, _⟩ := (hmem sortedS[j].1 sortedS[j].2).mp
            (Array.getElem_mem_toList (by omega))
          have hd_in : sortedS[j].1 ∈ distinctS.toList := by
            rw [hds_mem]
            refine ⟨sortedS[j]'(by omega), ?_, rfl⟩
            rw [List.mem_iff_getElem]
            refine ⟨j, by rw [List.length_take]; simp; omega, by rw [List.getElem_take]; rfl⟩
          rw [getElem!_pos _ _ (by simp [hsr_sz, hp_lt]),
            Array.getElem_setIfInBounds_ne (by omega) hne_p,
            ← getElem!_pos staticRanks _ (by omega), hsr_j, Array.toList_push,
            List.idxOf_append_of_mem hd_in]
        · have hpos_eq : (sortedS[j]'hidx_lt).2 = pos := rfl
          have hc_eq : (sortedS[j]'hidx_lt).1 = c := rfl
          rw [hpos_eq, hc_eq, getElem!_pos _ _ (by simp [hsr_sz, hpos_lt]),
            Array.getElem_setIfInBounds_self (by rw [Array.size_setIfInBounds]; omega),
            Array.toList_push, List.idxOf_append_of_notMem hc_notin, List.idxOf_cons_self,
            Nat.add_zero, Array.length_toList]
      exact ih (idx + 1) (some c) distinctS.size (distinctS.push c)
        (staticRanks.setIfInBounds pos distinctS.size) (by omega) (by simp [hsr_sz])
        hds_pw' hds_mem' (fun h => by omega) hprev_pos' hdone'
    rw [processSortedStaticsLoopM, dite_eq_left_of_eq_true (eq_true hidx_lt)]
    simp only [CostM.val_bind, CostM.cost_bind, cost_tick]
    cases hpo : prevOpt with
    | none =>
      have hidx0 : idx = 0 := by
        by_contra hne; have := (hprev_pos (by omega)).1; rw [hpo] at this; cases this
      have hrec := hnew_branch (Or.inl hidx0)
      simp only [CostM.val_bind, CostM.cost_bind, val_arrPush, cost_arrPush, val_arrWrite,
        cost_arrWrite]
      dsimp only [c, pos] at hrec
      exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, by have := hrec.2.2.2.2; omega⟩
    | some c' =>
      have h0 : 0 < idx := by
        by_contra hle; have h0' : idx = 0 := by omega
        have := hprev0 h0'; rw [hpo] at this; cases this
      obtain ⟨hpo_eq, hcr_eq, hlast_eq⟩ := hprev_pos h0
      rw [hpo] at hpo_eq
      have hc'_eq : c' = sortedS[idx - 1].1 := Option.some.inj hpo_eq
      by_cases hcc' : c = c'
      · have hbeq : (sortedS[idx].1 == c') = true := beq_iff_eq.mpr hcc'
        simp only [hbeq, ↓reduceIte, CostM.val_bind, CostM.cost_bind, val_arrWrite, cost_arrWrite]
        have hprev_c : sortedS[idx - 1].1 = c := hc'_eq.symm.trans hcc'.symm
        have hds_mem' : ∀ d, d ∈ distinctS.toList ↔
            ∃ p ∈ sortedS.toList.take (idx + 1), p.1 = d := by
          intro d
          rw [hds_mem d, List.take_succ_eq_append_getElem (by simpa using hidx_lt)]
          simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro ⟨p, hp, rfl⟩; exact ⟨p, Or.inl hp, rfl⟩
          · rintro ⟨p, hp | rfl, rfl⟩
            · exact ⟨p, hp, rfl⟩
            · refine ⟨sortedS[idx - 1], ?_, hprev_c⟩
              rw [List.mem_iff_getElem]
              exact ⟨idx - 1, by rw [List.length_take]; simp; omega, by rw [List.getElem_take]; rfl⟩
        have hc_idxOf : distinctS.toList.idxOf c = curRank := by
          have hlast_pos : distinctS.size - 1 < distinctS.toList.length := by
            rw [Array.length_toList]; omega
          have hlast_get : distinctS.toList[distinctS.size - 1]'hlast_pos = c := by
            have hget := getLast?_eq_getElem?_sub_one distinctS.toList
            rw [hlast_eq, Array.length_toList, List.getElem?_eq_getElem hlast_pos] at hget
            exact (Option.some.inj hget).symm.trans hprev_c
          have hnd : distinctS.toList.Nodup := hds_pw.imp fun h => ne_of_lt h
          have hidx_eq := nodup_idxOf_getElem hnd (distinctS.size - 1) hlast_pos
          rw [hlast_get] at hidx_eq
          omega
        have hprev_pos' : ∀ _ : 0 < idx + 1,
            some c = some (sortedS[idx + 1 - 1]'(by omega)).1 ∧
            curRank + 1 = distinctS.size ∧
            distinctS.toList.getLast? = some (sortedS[idx + 1 - 1]'(by omega)).1 := fun _ => by
          refine ⟨rfl, hcr_eq, ?_⟩
          simpa only [Nat.add_sub_cancel, hprev_c] using hlast_eq
        have hdone' : ∀ (j : ℕ) (hj : j < idx + 1),
            (staticRanks.setIfInBounds pos curRank)[(sortedS[j]'(by omega)).2]! =
              distinctS.toList.idxOf (sortedS[j]'(by omega)).1 := by
          intro j hj
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj_lt | rfl
          · have hsr_j := hdone j hj_lt
            have hne_p : pos ≠ sortedS[j].2 := (hpos_ne_prev j hj_lt).symm
            obtain ⟨hp_lt, _⟩ := (hmem sortedS[j].1 sortedS[j].2).mp
              (Array.getElem_mem_toList (by omega))
            rw [getElem!_pos _ _ (by simp [hsr_sz, hp_lt]),
              Array.getElem_setIfInBounds_ne (by omega) hne_p,
              ← getElem!_pos staticRanks _ (by omega)]
            exact hsr_j
          · have hpos_eq : (sortedS[j]'hidx_lt).2 = pos := rfl
            have hc_eq : (sortedS[j]'hidx_lt).1 = c := rfl
            rw [hpos_eq, hc_eq, getElem!_pos _ _ (by simp [hsr_sz, hpos_lt]),
              Array.getElem_setIfInBounds_self (by rw [Array.size_setIfInBounds]; omega), hc_idxOf]
        have hrec := ih (idx + 1) (some c) curRank distinctS (staticRanks.setIfInBounds pos curRank)
          (by omega) (by simp [hsr_sz]) hds_pw hds_mem' (fun h => by omega) hprev_pos' hdone'
        dsimp only [c, pos] at hrec
        exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, by have := hrec.2.2.2.2; omega⟩
      · have hbeq : (sortedS[idx].1 == c') = false := beq_false_of_ne hcc'
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, CostM.val_bind, CostM.cost_bind,
          val_arrPush, cost_arrPush, val_arrWrite, cost_arrWrite]
        have hne_prev : sortedS[idx - 1].1 ≠ c := fun h => hcc' (hc'_eq.trans h).symm
        have hrec := hnew_branch (Or.inr ⟨h0, hne_prev⟩)
        dsimp only [c, pos] at hrec
        exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, by have := hrec.2.2.2.2; omega⟩

/-- Full specification of Stage 1 (`rankAlphabetAndPrevM`): computes `pi(T)`, `sigma(T)`,
`sortedParams(T)`, `sortedStatics(T)`, exact per-position ranks `rankInPiT`/`rankInSigmaT`,
and `prev(T)` in `O((c₁ + c₂) * n)` deterministic RAM steps. -/
theorem rankAlphabetAndPrevM_spec {K U : ℕ} (T : Array (PSym (Fin K) (Fin U))) (c₁ c₂ : ℕ)
    (hK : K ≤ (T.size + 1) ^ c₁) (hU : U ≤ (T.size + 1) ^ c₂) :
    let res := rankAlphabetAndPrevM T c₁ c₂
    res.val.piVal = pi T.toList ∧
    res.val.sigmaVal = sigma T.toList ∧
    res.val.sortedParamsArr.toList = sortedParams T.toList ∧
    res.val.sortedStaticsArr.toList = sortedStatics T.toList ∧
    res.val.paramRanks.size = T.size ∧
    (∀ (i : ℕ) (hi : i < T.size) (x : Fin K),
      T[i] = .param x → res.val.paramRanks[i]! = rankInPiT T.toList x) ∧
    res.val.staticRanks.size = T.size ∧
    (∀ (i : ℕ) (hi : i < T.size) (c : Fin U),
      T[i] = .static c → res.val.staticRanks[i]! = rankInSigmaT T.toList c) ∧
    res.val.prevT.toList = prevEncode T.toList ∧
    res.cost ≤ (9 * (c₁ + c₂) + 12) * T.size + 9 * (c₁ + c₂) + 7 := by
  have hext := extractOccsLoopM_spec T T.size 0 #[] #[] #[] (Nat.zero_add _) rfl rfl
    List.Pairwise.nil List.Pairwise.nil (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ => ⟨fun h => (by cases h), fun ⟨hi, _⟩ => (by omega)⟩)
    (fun _ _ => ⟨fun h => (by cases h), fun ⟨hi, _⟩ => (by omega)⟩)
    (fun _ hi _ => by omega)
  set pOccs := (extractOccsLoopM T 0 T.size #[] #[] #[]).val.1
  set sOccs := (extractOccsLoopM T 0 T.size #[] #[] #[]).val.2.1
  set prev0 := (extractOccsLoopM T 0 T.size #[] #[] #[]).val.2.2
  have hrp := radixSortM_spec pOccs (fun p => p.1.val) (T.size + 1) c₁ (Nat.succ_pos _)
    (fun p _ => lt_of_lt_of_le p.1.isLt hK) (fun a b => a.2 < b.2) hext.2.2.1
  have hrs := radixSortM_spec sOccs (fun p => p.1.val) (T.size + 1) c₂ (Nat.succ_pos _)
    (fun p _ => lt_of_lt_of_le p.1.isLt hU) (fun a b => a.2 < b.2) hext.2.2.2.1
  set sortedP := (radixSortM pOccs (fun p => p.1.val) (T.size + 1) c₁).val
  set sortedS := (radixSortM sOccs (fun p => p.1.val) (T.size + 1) c₂).val
  have hmemP : ∀ (x : Fin K) (i : ℕ), (x, i) ∈ sortedP.toList ↔
    ∃ hi : i < T.size, T[i] = .param x :=
    fun x i => (hrp.1.mem_iff).trans (hext.2.2.2.2.1 x i)
  have hmemS : ∀ (c : Fin U) (i : ℕ), (c, i) ∈ sortedS.toList ↔
    ∃ hi : i < T.size, T[i] = .static c :=
    fun c i => (hrs.1.mem_iff).trans (hext.2.2.2.2.2.1 c i)
  have hpwP : sortedP.toList.Pairwise (fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) :=
    hrp.2.1.imp fun h => by
      rcases h with hlt | ⟨heq, h2⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨Fin.ext heq, h2⟩
  have hpwS : sortedS.toList.Pairwise (fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) :=
    hrs.2.1.imp fun h => by
      rcases h with hlt | ⟨heq, h2⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨Fin.ext heq, h2⟩
  have hpp := processSortedParamsLoopM_spec hmemP hpwP sortedP.size 0 none 0 #[]
    (arrReplicate T.size 0).val prev0 (Nat.zero_add _)
    (by simp only [val_arrReplicate, Array.size_replicate]) hext.2.1
    List.Pairwise.nil (fun x => by simp) (fun _ => rfl) (fun h => by omega) (fun _ hj => by omega)
    hext.2.2.2.2.2.2.1
  have hps := processSortedStaticsLoopM_spec hmemS hpwS sortedS.size 0 none 0 #[]
    (arrReplicate T.size 0).val (Nat.zero_add _)
    (by simp only [val_arrReplicate, Array.size_replicate]) List.Pairwise.nil
    (fun c => by simp) (fun _ => rfl) (fun h => by omega) (fun _ hj => by omega)
  set distinctP := (processSortedParamsLoopM sortedP 0 sortedP.size none 0 #[]
    (arrReplicate T.size 0).val prev0).val.1
  set distinctS := (processSortedStaticsLoopM sortedS 0 sortedS.size none 0 #[]
    (arrReplicate T.size 0).val).val.1
  have hsp_eq : distinctP.toList = sortedParams T.toList :=
    eq_of_pairwise_lt_of_mem_iff hpp.1 (pairwise_lt_sortedParams T.toList) fun x =>
      (hpp.2.1 x).trans (mem_sortedParams_iff T.toList x).symm
  have hss_eq : distinctS.toList = sortedStatics T.toList :=
    eq_of_pairwise_lt_of_mem_iff hps.1 (pairwise_lt_sortedStatics T.toList) fun c =>
      (hps.2.1 c).trans (mem_sortedStatics_iff T.toList c).symm
  have hpi_eq : distinctP.size = pi T.toList := by
    rw [← Array.length_toList, hsp_eq, length_sortedParams]
  have hsig_eq : distinctS.size = sigma T.toList := by
    rw [← Array.length_toList, hss_eq, length_sortedStatics]
  simp only [rankAlphabetAndPrevM, CostM.val_bind, CostM.cost_bind, CostM.val_pure, CostM.cost_pure]
  refine ⟨hpi_eq, hsig_eq, hsp_eq, hss_eq, hpp.2.2.1, ?_, hps.2.2.1, ?_, ?_, ?_⟩
  · intro i hi x hTi
    rw [rankInPiT_eq, ← hsp_eq]; exact hpp.2.2.2.2.1 i hi x hTi
  · intro i hi c hTi
    rw [rankInSigmaT_eq, ← hss_eq]; exact hps.2.2.2.1 i hi c hTi
  · apply List.ext_getElem
    · rw [Array.length_toList, hpp.2.2.2.1, length_prevEncode, Array.length_toList]
    · intro i hi1 hi2
      have hiT : i < T.size := by rw [Array.length_toList, hpp.2.2.2.1] at hi1; exact hi1
      rw [getElem_prevEncode]
      have hget := hpp.2.2.2.2.2.1 i hiT
      rw [Array.getElem?_eq_getElem (by rw [hpp.2.2.2.1]; exact hiT)] at hget
      exact Option.some.inj hget
  · have hszP : sortedP.size = pOccs.size := by
      rw [← Array.length_toList, ← Array.length_toList]; exact hrp.1.length_eq
    have hszS : sortedS.size = sOccs.size := by
      rw [← Array.length_toList, ← Array.length_toList]; exact hrs.1.length_eq
    have hsum_sz : pOccs.size + sOccs.size = T.size := hext.1
    have hc_ext : (extractOccsLoopM T 0 T.size #[] #[] #[]).cost ≤ 3 * T.size + 1 :=
      hext.2.2.2.2.2.2.2
    have hc_rp : (radixSortM pOccs (fun p => p.1.val) (T.size + 1) c₁).cost ≤
        c₁ * (9 * T.size + 9) + 1 :=
      le_trans hrp.2.2 (Nat.add_le_add_right (Nat.mul_le_mul_left c₁ (by omega)) 1)
    have hc_rs : (radixSortM sOccs (fun p => p.1.val) (T.size + 1) c₂).cost ≤
        c₂ * (9 * T.size + 9) + 1 :=
      le_trans hrs.2.2 (Nat.add_le_add_right (Nat.mul_le_mul_left c₂ (by omega)) 1)
    have hc_pp : (processSortedParamsLoopM sortedP 0 sortedP.size none 0 #[]
        (arrReplicate T.size 0).val prev0).cost ≤ 4 * pOccs.size + 1 := by
      have := hpp.2.2.2.2.2.2; omega
    have hc_ps : (processSortedStaticsLoopM sortedS 0 sortedS.size none 0 #[]
        (arrReplicate T.size 0).val).cost ≤ 3 * sOccs.size + 1 := by
      have := hps.2.2.2.2; omega
    have hc_rep : (arrReplicate T.size 0).cost = T.size + 1 := rfl
    have hstep := Nat.add_le_add hc_ext (Nat.add_le_add hc_rp (Nat.add_le_add hc_rs
      (Nat.add_le_add (le_of_eq hc_rep) (Nat.add_le_add (le_of_eq hc_rep)
        (Nat.add_le_add hc_pp (Nat.add_le_add hc_ps (le_refl 0)))))))
    have hring : c₁ * (9 * T.size + 9) + c₂ * (9 * T.size + 9) =
        9 * (c₁ + c₂) * T.size + 9 * (c₁ + c₂) := by ring
    have hring2 : (9 * (c₁ + c₂) + 12) * T.size = 9 * (c₁ + c₂) * T.size + 12 * T.size := by ring
    exact le_trans hstep (by omega)

end AlphabetRanking

end Papers.arxiv_2012_10092
