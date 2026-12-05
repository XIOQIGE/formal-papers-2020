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

public import Papers.arxiv_2012_10092.RadixSort
public import Papers.arxiv_2012_10092.SuffixTray
import Papers.arxiv_2012_10092.QueryTree
import Mathlib.Tactic.Ring

/-!
# Section 5 Stages 2 & 3: `PSA`/`PLCP` Extraction and P-Node Annotation (Lemma 4)

This module formalizes Stages 2 & 3 of the linear-time construction algorithm of `PSTray(T)` from
`PSTree(T)` (`arXiv:2012.10092`, Section 5, `main.tex:513-533`):

* **Stage 2 (`extractPsaPlcpM`)**: Linear-time DFS extracting `PSA(T)` and `PLCP(T)` from
  `PSTree(T)` (`main.tex:513`).
* **Stage 3 (`annotatePNodesM`, Lemma 4, `main.tex:518-533`)**: Bottom-up DFS computing all
  p-nodes, branching p-nodes, unique p-node child pointers, sequential branching p-node IDs, and
  propagated maximum leaf starting positions `i` in `O(n)` deterministic RAM time.

## Main definitions

* `Papers.arxiv_2012_10092.extractPsaPlcpM`: linear-time `PSA`/`PLCP` extraction from `PSTree`.
* `Papers.arxiv_2012_10092.BranchNodeInfo`: metadata `(nodeId, depth, maxLeafPos)` per
  branching p-node.
* `Papers.arxiv_2012_10092.AnnotatedTrie`: compact trie annotated by Stage 3.
* `Papers.arxiv_2012_10092.annotatePNodesM`: bottom-up DFS for Lemma 4.

## Main results

* `Papers.arxiv_2012_10092.extractPsaPlcpM_spec`: exact `PSA`/`PLCP` extraction in `≤ 8n` steps.
* `Papers.arxiv_2012_10092.lemma4_compute_pnodes`: Lemma 4 (`main.tex:518-520`) in `≤ 10n` steps.
-/

public section

namespace Papers.arxiv_2012_10092

/-! ## Stage 2: Linear-Time `PSA(T)` and `PLCP(T)` Extraction from `PSTree(T)` -/

section Stage2PsaPlcp

variable {α β : Type*}

/-- Recursive DFS extracting `(PSA, PLCP)` from a `CompactTrie` (`main.tex:513`). -/
def extractPsaPlcpAuxM :
    CompactTrie β → ℕ → Array ℕ → Array ℕ → CostM (Array ℕ × Array ℕ)
  | .leaf pos _ _, prevLcp, psaOut, plcpOut => do
    let lcpVal := if psaOut.size == 0 then 0 else prevLcp
    let psa' ← arrPush psaOut pos
    let plcp' ← arrPush plcpOut lcpVal
    pure (psa', plcp')
  | .internal d _ _ _ cs, prevLcp, psaOut, plcpOut => do
    tick 1
    go d true prevLcp cs psaOut plcpOut
where
  /-- Child-list traversal passing `prevLcp` to the first child and `d` to subsequent children. -/
  go (d : ℕ) (isFirst : Bool) (prevLcp : ℕ) :
      List (PrevSym β × CompactTrie β) → Array ℕ → Array ℕ → CostM (Array ℕ × Array ℕ)
    | [], psaOut, plcpOut => tick 1 >>= fun _ => pure (psaOut, plcpOut)
    | (_, c) :: rest, psaOut, plcpOut => do
      let lcpArg := if isFirst then prevLcp else d
      let (psa1, plcp1) ← extractPsaPlcpAuxM c lcpArg psaOut plcpOut
      go d false prevLcp rest psa1 plcp1

/-- Extract `PSA(T)` and `PLCP(T)` from `PSTree(T)` in `O(n)` deterministic RAM time. -/
def extractPsaPlcpM (u : CompactTrie β) : CostM (Array ℕ × Array ℕ) :=
  extractPsaPlcpAuxM u 0 #[] #[]

private theorem lcpLen_eq_of_shared_prefix_and_diff_at {γ : Type*} [DecidableEq γ]
    {a b : List γ} {d : ℕ} {c₁ c₂ : γ}
    (hda : d ≤ a.length) (hdb : d ≤ b.length)
    (htake : a.take d = b.take d)
    (ha : a[d]? = some c₁) (hb : b[d]? = some c₂) (hne : c₁ ≠ c₂) :
    List.lcpLen a b = d := by
  have hge : d ≤ List.lcpLen a b := List.le_lcpLen_iff.mpr ⟨hda, hdb, htake⟩
  have hle : List.lcpLen a b ≤ d := by
    by_contra hgt
    have hsucc : d + 1 ≤ List.lcpLen a b := by omega
    have hinfo := List.le_lcpLen_iff.mp hsucc
    have hget := congrArg (fun l => l[d]?) hinfo.2.2
    rw [List.getElem?_take_of_lt (Nat.lt_succ_self d),
      List.getElem?_take_of_lt (Nat.lt_succ_self d), ha, hb] at hget
    exact hne (Option.some.inj hget)
  omega

private theorem extractPsaPlcpAuxM_spec [DecidableEq α] [LinearOrder β]
    {T : List (PSym α β)} {p : List ℕ} :
    ∀ (sz : ℕ) (u : CompactTrie β), sizeOf u = sz →
      ValidPSTree T p u.psaLo u.psaHi u →
      ∀ (prevLcp : ℕ) (psaOut plcpOut : Array ℕ),
        psaOut.toList = p.take u.psaLo →
        plcpOut.toList = (plcp T p).take u.psaLo →
        (0 < u.psaLo →
          prevLcp = List.lcpLen (prevEncode (T.drop p[u.psaLo - 1]!))
            (prevEncode (T.drop p[u.psaLo]!))) →
        let res := extractPsaPlcpAuxM u prevLcp psaOut plcpOut
        res.val.1.toList = p.take u.psaHi ∧
        res.val.2.toList = (plcp T p).take u.psaHi ∧
        res.cost ≤ 4 * u.nodeCount := by
  intro sz
  induction sz using Nat.strong_induction_on with
  | ind sz ih =>
    intro u hsz hv prevLcp psaOut plcpOut hpsa_pre hplcp_pre hlcp
    cases u with
    | leaf pos lo d =>
      obtain ⟨hlo_lt, hhi_le⟩ := hv.range_valid
      obtain ⟨hhi_eq, hpos_eq, _⟩ := hv.children_valid
      simp only [CompactTrie.psaLo_leaf,
        CompactTrie.psaHi_leaf] at hlo_lt hhi_le hhi_eq hpos_eq hpsa_pre hplcp_pre
      simp only [CompactTrie.psaLo_leaf, CompactTrie.psaHi_leaf] at hlcp ⊢
      have hlo_p : lo < p.length := by omega
      have hlo_plcp : lo < (plcp T p).length := by rw [length_plcp]; exact hlo_p
      have hpsa_sz : psaOut.size = lo := by
        rw [← Array.length_toList, hpsa_pre, List.length_take]; omega
      simp only [extractPsaPlcpAuxM, CostM.val_bind, CostM.cost_bind, val_arrPush, cost_arrPush,
        CostM.val_pure, CostM.cost_pure, Array.toList_push, hpsa_pre, hplcp_pre]
      have hpos_val : pos = p[lo]'hlo_p := by
        rw [hpos_eq, getElem!_pos p lo hlo_p]
      have hlcp_val : (if (psaOut.size == 0) = true then 0 else prevLcp) =
        (plcp T p)[lo]'hlo_plcp := by
        by_cases h0 : lo = 0
        · subst h0
          simp [hpsa_sz, getElem_plcp_zero T p hlo_plcp]
        · have hne : (psaOut.size == 0) = false := beq_false_of_ne (by omega)
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          rw [hlcp (by omega), getElem_plcp_of_pos T p hlo_plcp (by omega),
            getElem!_pos p (lo - 1) (by omega), getElem!_pos p lo hlo_p]
      refine ⟨?_, ?_, by rw [CompactTrie.nodeCount_leaf]; omega⟩
      · rw [hpos_val, List.take_succ_eq_append_getElem hlo_p]
      · rw [hlcp_val, List.take_succ_eq_append_getElem hlo_plcp]
    | internal d rep lo hi cs =>
      have hrg := hv.range_valid
      have hpref := hv.common_prefix
      obtain ⟨hpw, hch_val, hhead, hlast, hchain⟩ := hv.children_valid
      simp only [CompactTrie.psaLo_internal, CompactTrie.psaHi_internal,
        CompactTrie.depth_internal, CompactTrie.repLeaf_internal]
        at hrg hpref hhead hlast hpsa_pre hplcp_pre hlcp ⊢
      have hgo : ∀ (cs' : List (PrevSym β × CompactTrie β)) (lo' : ℕ) (isFirst : Bool)
          (psaCur plcpCur : Array ℕ),
          cs' ≠ [] →
          (∀ pair ∈ cs', pair ∈ cs) →
          (cs'.map Prod.fst).Pairwise (· < ·) →
          cs'.head?.map (fun x => x.2.psaLo) = some lo' →
          cs'.getLast?.map (fun x => x.2.psaHi) = some hi →
          cs'.IsChain (fun a b => a.2.psaHi = b.2.psaLo) →
          psaCur.toList = p.take lo' →
          plcpCur.toList = (plcp T p).take lo' →
          (isFirst = true → 0 < lo' →
            prevLcp = List.lcpLen (prevEncode (T.drop p[lo' - 1]!))
              (prevEncode (T.drop p[lo']!))) →
          (isFirst = false → 0 < lo' ∧
            d = List.lcpLen (prevEncode (T.drop p[lo' - 1]!))
              (prevEncode (T.drop p[lo']!))) →
          let res := extractPsaPlcpAuxM.go d isFirst prevLcp cs' psaCur plcpCur
          res.val.1.toList = p.take hi ∧
          res.val.2.toList = (plcp T p).take hi ∧
          res.cost ≤ 4 * (cs'.map fun pair => pair.2.nodeCount).sum + 1 := by
        intro cs'
        induction cs' with
        | nil => intro _ _ _ _ hne; exact absurd rfl hne
        | cons pair rest ih_cs =>
          rcases pair with ⟨sym, c⟩
          intro lo' isFirst psaCur plcpCur _ hsub hpw' hhd' hlst' hch' hpsa' hplcp' hf1 hf0
          have hc_mem : (sym, c) ∈ cs := hsub _ List.mem_cons_self
          obtain ⟨hd_lt_c, hv_c, hsym_c⟩ := hch_val (sym, c) hc_mem
          have hlo'_eq : c.psaLo = lo' := by
            simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhd'
            exact hhd'
          have hc_lt_sz : sizeOf c < sz := by
            have h1 : sizeOf (sym, c) < sizeOf cs := List.sizeOf_lt_of_mem hc_mem
            have h2 : sizeOf c < sizeOf (sym, c) := by simp
            have h3 : sizeOf cs < sizeOf (CompactTrie.internal d rep lo hi cs) := by
              simp_wf
            omega
          have hlcp_arg : 0 < c.psaLo →
              (if isFirst = true then prevLcp else d) =
                List.lcpLen (prevEncode (T.drop p[c.psaLo - 1]!))
                  (prevEncode (T.drop p[c.psaLo]!)) := by
            intro hpos
            cases isFirst
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hlo'_eq]; exact (hf0 rfl).2
            · simp only [↓reduceIte]
              rw [hlo'_eq]; exact hf1 rfl (by omega)
          have hrec_c := ih (sizeOf c) hc_lt_sz c rfl hv_c
            (if isFirst = true then prevLcp else d) psaCur plcpCur
            (hlo'_eq ▸ hpsa') (hlo'_eq ▸ hplcp') hlcp_arg
          simp only [extractPsaPlcpAuxM.go, CostM.val_bind, CostM.cost_bind]
          cases rest with
          | nil =>
            have hhi_c : c.psaHi = hi := by
              simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hlst'
              exact hlst'
            simp only [extractPsaPlcpAuxM.go, CostM.val_bind, CostM.cost_bind, cost_tick,
              CostM.val_pure, CostM.cost_pure, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, Nat.add_zero]
            exact ⟨hhi_c ▸ hrec_c.1, hhi_c ▸ hrec_c.2.1, by have := hrec_c.2.2; omega⟩
          | cons pair2 rest2 =>
            rcases pair2 with ⟨sym2, c2⟩
            have hc2_mem : (sym2, c2) ∈ cs := hsub _ (List.mem_cons_of_mem _ List.mem_cons_self)
            obtain ⟨_, hv_c2, hsym_c2⟩ := hch_val (sym2, c2) hc2_mem
            have hchain_step : c.psaHi = c2.psaLo ∧
                ((sym2, c2) :: rest2).IsChain (fun a b => a.2.psaHi = b.2.psaLo) := by
              simpa [List.isChain_cons_cons] using hch'
            have hpw_step : (∀ y ∈ ((sym2, c2) :: rest2).map Prod.fst, sym < y) ∧
                (((sym2, c2) :: rest2).map Prod.fst).Pairwise (· < ·) := by
              simpa [List.map_cons, List.pairwise_cons] using hpw'
            have hsym_lt : sym < sym2 := hpw_step.1 sym2 List.mem_cons_self
            have hc_rg := hv_c.range_valid
            have hc2_rg := hv_c2.range_valid
            dsimp only at hc_rg hc2_rg hsym_c hsym_c2
            -- Both `c.psaHi - 1` and `c.psaHi` lie in `[lo, hi)`.
            have hlo_le_c : lo ≤ c.psaLo := by
              have hpart := chain_partition_props (cs := cs) (lo := lo) (hi := hi)
                (by intro he; rw [he] at hc_mem; cases hc_mem)
                (fun pair hp => (hch_val pair hp).2.1.range_valid.1) hhead hlast hchain
              obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hc_mem
              have := (hpart.2.2.1 j hj).1
              rwa [hjeq] at this
            have hc2_le_hi : c2.psaHi ≤ hi := by
              have hpart := chain_partition_props (cs := cs) (lo := lo) (hi := hi)
                (by intro he; rw [he] at hc2_mem; cases hc2_mem)
                (fun pair hp => (hch_val pair hp).2.1.range_valid.1) hhead hlast hchain
              obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hc2_mem
              have := (hpart.2.2.1 j hj).2.1
              rwa [hjeq] at this
            have hlcp_d : d = List.lcpLen (prevEncode (T.drop p[c2.psaLo - 1]!))
                (prevEncode (T.drop p[c2.psaLo]!)) := by
              have hr1_lo : lo ≤ c2.psaLo - 1 := by omega
              have hr1_hi : c2.psaLo - 1 < hi := by omega
              have hr2_lo : lo ≤ c2.psaLo := by omega
              have hr2_hi : c2.psaLo < hi := by omega
              obtain ⟨hd1, ht1⟩ := hpref (c2.psaLo - 1) hr1_lo hr1_hi
              obtain ⟨hd2, ht2⟩ := hpref c2.psaLo hr2_lo hr2_hi
              have ha := hsym_c (c2.psaLo - 1) (by omega) (by omega)
              have hb := hsym_c2 c2.psaLo (le_refl _) hc2_rg.1
              exact (lcpLen_eq_of_shared_prefix_and_diff_at hd1 hd2 (ht1.trans ht2.symm)
                ha hb (ne_of_lt hsym_lt)).symm
            have hrec_rest := ih_cs c2.psaLo false
              (extractPsaPlcpAuxM c (if isFirst = true then prevLcp else d) psaCur plcpCur).val.1
              (extractPsaPlcpAuxM c (if isFirst = true then prevLcp else d) psaCur plcpCur).val.2
              (List.cons_ne_nil _ _)
              (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
              hpw_step.2
              (by simp)
              (by simpa [List.getLast?_cons_cons] using hlst')
              hchain_step.2
              (hchain_step.1 ▸ hrec_c.1)
              (hchain_step.1 ▸ hrec_c.2.1)
              (fun h => by cases h)
              (fun _ => ⟨by omega, hlcp_d⟩)
            refine ⟨hrec_rest.1, hrec_rest.2.1, ?_⟩
            have hc1 := hrec_c.2.2
            have hc2 := hrec_rest.2.2
            simp only [List.map_cons, List.sum_cons] at hc2 ⊢
            omega
      have hcs_ne : cs ≠ [] := by
        intro hnil; rw [hnil] at hhead; simp at hhead
      have hres := hgo cs lo true psaOut plcpOut hcs_ne (fun _ h => h) hpw hhead hlast hchain
        hpsa_pre hplcp_pre (fun _ => hlcp) (fun h => by cases h)
      simp only [extractPsaPlcpAuxM, CostM.val_bind, CostM.cost_bind, cost_tick]
      refine ⟨hres.1, hres.2.1, ?_⟩
      rw [CompactTrie.nodeCount_internal]
      have hc := hres.2.2
      omega

/-- **Stage 2 specification (`main.tex:513`)**: Given a valid `PSTree(T)`, `extractPsaPlcpM`
computes `PSA(T)` and `PLCP(T)` in `≤ 8 * T.length` deterministic RAM steps. -/
theorem extractPsaPlcpM_spec [DecidableEq α] [LinearOrder β]
    {T : List (PSym α β)} {p : List ℕ} (hp : IsPSA T p)
    {u : CompactTrie β} (hv : ValidPSTree T p 0 T.length u) :
    let res := extractPsaPlcpM u
    res.val.1.toList = p ∧
    res.val.2.toList = plcp T p ∧
    res.cost ≤ 8 * T.length := by
  have hlo : u.psaLo = 0 := hv.lo_eq
  have hhi : u.psaHi = T.length := hv.hi_eq
  have haux := extractPsaPlcpAuxM_spec (T := T) (p := p) (sizeOf u) u rfl
    (by rwa [hlo, hhi]) 0 #[] #[] (by simp [hlo]) (by simp [hlo]) (by omega)
  simp only [extractPsaPlcpM, hhi] at haux ⊢
  have hplen : p.length = T.length := hp.length_eq
  have hplcplen : (plcp T p).length = T.length := by rw [length_plcp, hplen]
  refine ⟨?_, ?_, ?_⟩
  · rw [haux.1, ← hplen, List.take_length]
  · rw [haux.2.1, ← hplcplen, List.take_length]
  · have hnc := CompactTrie.nodeCount_le_two_mul_leafCount_sub_one u hv.compact
    have hlc := hv.leafCount_eq
    omega

end Stage2PsaPlcp

/-! ## Stage 3: Lemma 4 — Bottom-Up P-Node, Branching P-Node & `maxLeafPos` Computation -/

section Stage3Lemma4

variable {α β : Type*}

/-- Metadata recorded for each branching p-node during the bottom-up pass of Section 5. -/
structure BranchNodeInfo where
  /-- Sequential 0-based identifier of this branching p-node (`0 ≤ nodeId < B`). -/
  nodeId : ℕ
  /-- String depth `|v|` of the branching p-node `prev(v)`. -/
  depth : ℕ
  /-- Maximum leaf starting position `i` in the subtree rooted at this node (Section 5). -/
  maxLeafPos : ℕ
deriving Repr, DecidableEq, Inhabited

/-- A compact trie annotated by Stage 3 (Lemma 4) with `leafCount`, `isPNode`,
`isBranchingPNode`, `uniquePChild`, propagated `maxLeafPos`, and sequential `branchId`. -/
inductive AnnotatedTrie (β : Type*) where
  | leaf (pos psaLo depth : ℕ) (isP : Bool) : AnnotatedTrie β
  | internal (depth repLeaf psaLo psaHi leafCnt maxLeafPos : ℕ)
      (isP isBr : Bool) (branchId : Option ℕ)
      (uniquePChild : Option (PrevSym β × ℕ))
      (children : List (PrevSym β × AnnotatedTrie β)) : AnnotatedTrie β

/-- Erase Stage-3 annotations to recover the underlying `CompactTrie`. -/
def AnnotatedTrie.toCompactTrie : AnnotatedTrie β → CompactTrie β
  | .leaf pos lo d _ => .leaf pos lo d
  | .internal d rep lo hi _ _ _ _ _ _ cs => .internal d rep lo hi (go cs)
where
  /-- Map `toCompactTrie` over child edges. -/
  go : List (PrevSym β × AnnotatedTrie β) → List (PrevSym β × CompactTrie β)
    | [] => []
    | (sym, c) :: rest => (sym, c.toCompactTrie) :: go rest

theorem AnnotatedTrie.toCompactTrie_leaf (pos lo d : ℕ) (isP : Bool) :
    (AnnotatedTrie.leaf pos lo d isP : AnnotatedTrie β).toCompactTrie = .leaf pos lo d := by
  rw [AnnotatedTrie.toCompactTrie]

theorem AnnotatedTrie.toCompactTrie_internal (d rep lo hi lc ml : ℕ) (isP isBr : Bool)
    (bId : Option ℕ) (uChild : Option (PrevSym β × ℕ))
    (cs : List (PrevSym β × AnnotatedTrie β)) :
    (AnnotatedTrie.internal d rep lo hi lc ml isP isBr bId uChild cs).toCompactTrie =
      .internal d rep lo hi (cs.map fun p => (p.1, p.2.toCompactTrie)) := by
  have hgo : ∀ l : List (PrevSym β × AnnotatedTrie β),
      AnnotatedTrie.toCompactTrie.go l = l.map fun p => (p.1, p.2.toCompactTrie) := by
    intro l
    induction l with
    | nil => rfl
    | cons p rest ih => rcases p with ⟨s, c⟩; simp [AnnotatedTrie.toCompactTrie.go, ih]
  rw [AnnotatedTrie.toCompactTrie, hgo]

/-- Structural validity of an `AnnotatedTrie` against threshold `θ` and `brInfo`. -/
def AnnotatedTrie.ValidFor (θ : ℕ) (brInfo : Array BranchNodeInfo) :
    AnnotatedTrie β → Prop
  | .leaf pos lo d isP =>
    isP = (CompactTrie.leaf (β := β) pos lo d).isPNode θ
  | .internal d rep lo hi lc ml isP isBr bId uChild cs =>
    let ct := (AnnotatedTrie.internal d rep lo hi lc ml isP isBr bId uChild cs).toCompactTrie
    lc = ct.leafCount ∧
    ml ∈ ct.leaves ∧
    (∀ l ∈ ct.leaves, l ≤ ml) ∧
    isP = ct.isPNode θ ∧
    isBr = ct.isBranchingPNode θ ∧
    ValidUniquePChild θ ct uChild ∧
    (isBr = true → ∃ b, bId = some b ∧ ∃ hb : b < brInfo.size, brInfo[b] = ⟨b, d, ml⟩) ∧
    (isBr = false → bId = none) ∧
    go θ brInfo cs
where
  /-- Child-list validity helper. -/
  go (θ : ℕ) (brInfo : Array BranchNodeInfo) : List (PrevSym β × AnnotatedTrie β) → Prop
    | [] => True
    | (_, c) :: rest => c.ValidFor θ brInfo ∧ go θ brInfo rest

private theorem annotatedTrie_validFor_go_iff (θ : ℕ)
    (brInfo : Array BranchNodeInfo) (cs : List (PrevSym β × AnnotatedTrie β)) :
    AnnotatedTrie.ValidFor.go θ brInfo cs ↔ ∀ p ∈ cs, p.2.ValidFor θ brInfo := by
  induction cs with
  | nil => simp [AnnotatedTrie.ValidFor.go]
  | cons p rest ih => rcases p with ⟨s, c⟩; simp [AnnotatedTrie.ValidFor.go, ih]

theorem AnnotatedTrie.validFor_leaf_iff (θ : ℕ) (brInfo : Array BranchNodeInfo)
    (pos lo d : ℕ) (isP : Bool) :
    (AnnotatedTrie.leaf pos lo d isP : AnnotatedTrie β).ValidFor θ brInfo ↔
      isP = (CompactTrie.leaf (β := β) pos lo d).isPNode θ := by
  rw [AnnotatedTrie.ValidFor]

theorem AnnotatedTrie.validFor_internal_iff (θ : ℕ) (brInfo : Array BranchNodeInfo)
    (d rep lo hi lc ml : ℕ) (isP isBr : Bool) (bId : Option ℕ)
    (uChild : Option (PrevSym β × ℕ)) (cs : List (PrevSym β × AnnotatedTrie β)) :
    (AnnotatedTrie.internal d rep lo hi lc ml isP isBr bId uChild cs).ValidFor θ brInfo ↔
      let ct := (AnnotatedTrie.internal d rep lo hi lc ml isP isBr bId uChild cs).toCompactTrie
      lc = ct.leafCount ∧
      ml ∈ ct.leaves ∧
      (∀ l ∈ ct.leaves, l ≤ ml) ∧
      isP = ct.isPNode θ ∧
      isBr = ct.isBranchingPNode θ ∧
      ValidUniquePChild θ ct uChild ∧
      (isBr = true → ∃ b, bId = some b ∧ ∃ hb : b < brInfo.size, brInfo[b] = ⟨b, d, ml⟩) ∧
      (isBr = false → bId = none) ∧
      ∀ p ∈ cs, p.2.ValidFor θ brInfo := by
  rw [AnnotatedTrie.ValidFor, annotatedTrie_validFor_go_iff]

/-- Monotonicity of `AnnotatedTrie.ValidFor` when `brInfo` is extended by appending entries. -/
theorem AnnotatedTrie.ValidFor.mono {θ : ℕ}
    {br₁ br₂ : Array BranchNodeInfo}
    (hpref : ∀ j (hj : j < br₁.size), br₂[j]? = some br₁[j]) :
    ∀ {u : AnnotatedTrie β}, u.ValidFor θ br₁ → u.ValidFor θ br₂
  | .leaf _ _ _ _, hv => hv
  | .internal d rep lo hi lc ml isP isBr bId uChild cs, hv => by
    rw [AnnotatedTrie.validFor_internal_iff] at hv ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hv
    refine ⟨h1, h2, h3, h4, h5, h6, fun hbr => ?_, h8, fun p hp => ?_⟩
    · obtain ⟨b, hbId, hb, hbeq⟩ := h7 hbr
      have hget := hpref b hb
      have hb₂ : b < br₂.size := by
        by_contra hge
        rw [Array.getElem?_eq_none (by omega)] at hget; cases hget
      rw [Array.getElem?_eq_getElem hb₂] at hget
      exact ⟨b, hbId, hb₂, (Option.some.inj hget).trans hbeq⟩
    · exact AnnotatedTrie.ValidFor.mono hpref (h9 p hp)
termination_by u => sizeOf u
decreasing_by
  have h1 : sizeOf p < sizeOf cs := List.sizeOf_lt_of_mem hp
  have h2 : sizeOf p.2 < sizeOf p := by cases p; simp
  simp_wf; omega

/-- Bottom-up DFS annotating p-nodes, branching p-nodes, unique p-node child pointers,
propagated maximum leaf starting positions, and branching node IDs (`Lemma 4`, `main.tex:518-533`).
-/
def annotatePNodesAuxM (θ : ℕ) :
    CompactTrie β → Array BranchNodeInfo →
    CostM (AnnotatedTrie β × Array BranchNodeInfo × ℕ × Bool × ℕ)
  | .leaf pos lo d, brAcc => do
    tick 1
    let isP := decide (θ ≤ 1)
    pure (.leaf pos lo d isP, brAcc, 1, isP, pos)
  | .internal d rep lo hi cs, brAcc => do
    tick 1
    let (annCs, brAcc1, totLeaves, pCnt, firstP, maxLOpt) ← go θ 0 cs brAcc
    let maxLeaf := maxLOpt.getD rep
    let isP := decide (θ ≤ totLeaves)
    let isBr := isP && decide (2 ≤ pCnt)
    let uChild := if isP && !isBr then firstP else none
    if isBr then
      let bId := brAcc1.size
      let info : BranchNodeInfo := { nodeId := bId, depth := d, maxLeafPos := maxLeaf }
      tick 1
      let brAcc2 := brAcc1.push info
      pure (.internal d rep lo hi totLeaves maxLeaf isP isBr (some bId) uChild annCs,
        brAcc2, totLeaves, isP, maxLeaf)
    else
      pure (.internal d rep lo hi totLeaves maxLeaf isP isBr none uChild annCs,
        brAcc1, totLeaves, isP, maxLeaf)
where
  /-- Direct recursive traversal of child edges avoiding list reversal. -/
  go (θ : ℕ) (idx : ℕ) :
      List (PrevSym β × CompactTrie β) → Array BranchNodeInfo →
      CostM (List (PrevSym β × AnnotatedTrie β) × Array BranchNodeInfo × ℕ × ℕ ×
        Option (PrevSym β × ℕ) × Option ℕ)
    | [], brAcc => tick 1 >>= fun _ => pure ([], brAcc, 0, 0, none, none)
    | (sym, c) :: rest, brAcc => do
      let (cAnn, brAcc1, cLeaves, cIsP, cMax) ← annotatePNodesAuxM θ c brAcc
      let (restAnn, brAcc2, rLeaves, rPCnt, rFirstP, rMax) ← go θ (idx + 1) rest brAcc1
      tick 1
      let totLeaves := cLeaves + rLeaves
      let pCnt := (if cIsP then 1 else 0) + rPCnt
      let firstP := if cIsP then some (sym, idx) else rFirstP
      let maxL := match rMax with | none => some cMax | some m => some (max cMax m)
      pure ((sym, cAnn) :: restAnn, brAcc2, totLeaves, pCnt, firstP, maxL)

/-- Top-level Stage 3 procedure computing all p-nodes, branching p-nodes, and propagated
maximum leaf positions in `O(n)` deterministic RAM steps (Lemma 4, `main.tex:518-520`). -/
def annotatePNodesM (θ : ℕ) (u : CompactTrie β) :
    CostM (AnnotatedTrie β × Array BranchNodeInfo) := do
  let (ann, brInfo, _, _, _) ← annotatePNodesAuxM θ u #[]
  pure (ann, brInfo)

/-- Every internal node in `u` has `depth ≤ bound l` for every leaf `l` in its subtree. -/
private inductive CompactTrie.ValidDepthBound {β : Type*} (bound : ℕ → ℕ) :
    CompactTrie β → Prop where
  | leaf (pos lo d : ℕ) : ValidDepthBound bound (.leaf pos lo d)
  | internal (d rep lo hi : ℕ) (cs : List (PrevSym β × CompactTrie β)) :
      (∀ l ∈ cs.flatMap (fun p => p.2.leaves), d ≤ bound l) →
      (∀ pair ∈ cs, ValidDepthBound bound pair.2) →
      ValidDepthBound bound (.internal d rep lo hi cs)

private theorem validDepthBound_of_validPSTree [DecidableEq α] [LinearOrder β]
    {T : List (PSym α β)} {p : List ℕ} :
    ∀ (sz : ℕ) (u : CompactTrie β) (lo hi : ℕ), sizeOf u = sz →
      ValidPSTree T p lo hi u → u.ValidDepthBound (fun pos => T.length - pos) := by
  intro sz
  induction sz using Nat.strong_induction_on with
  | ind sz ih =>
    intro u lo hi hsz hv
    cases u with
    | leaf pos lo' d => exact .leaf pos lo' d
    | internal d rep lo' hi' cs =>
      have hlo : lo' = lo := hv.lo_eq
      have hhi : hi' = hi := hv.hi_eq
      subst hlo; subst hhi
      refine .internal d rep lo' hi' cs (fun l hl => ?_) (fun pair hpair => ?_)
      · have hmem : l ∈ (CompactTrie.internal d rep lo' hi' cs).leaves := by
          rwa [CompactTrie.leaves_internal]
        rw [hv.leaves_eq] at hmem
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
        rw [List.length_drop, List.length_take] at hk
        have hrg := hv.range_valid
        have hr_lt : lo' + k < p.length := by omega
        have hr_hi : lo' + k < hi' := by omega
        rw [List.getElem_drop, List.getElem_take] at hkeq
        have hpr : p[lo' + k]! = l := by rw [getElem!_pos p (lo' + k) hr_lt]; exact hkeq
        obtain ⟨hd_le, _⟩ := hv.common_prefix (lo' + k) (by omega) hr_hi
        simp only [CompactTrie.depth_internal, hpr, length_prevEncode, List.length_drop] at hd_le
        exact hd_le
      · have hlt : sizeOf pair.2 < sz := by
          have h1 : sizeOf pair < sizeOf cs := List.sizeOf_lt_of_mem hpair
          have h2 : sizeOf pair.2 < sizeOf pair := by cases pair; simp
          have h3 : sizeOf cs < sizeOf (CompactTrie.internal d rep lo' hi' cs) := by simp_wf
          omega
        exact ih (sizeOf pair.2) hlt pair.2 _ _ rfl (hv.children_valid.2.1 pair hpair).2.1

private theorem annotatePNodesAuxM_spec (θ : ℕ) (bound : ℕ → ℕ) :
    ∀ (sz : ℕ) (u : CompactTrie β), sizeOf u = sz →
      u.IsCompact →
      u.ValidDepthBound bound →
      ∀ (brAcc : Array BranchNodeInfo),
        let res := annotatePNodesAuxM θ u brAcc
        res.val.1.toCompactTrie = u ∧
        brAcc.size ≤ res.val.2.1.size ∧
        (∀ j (hj : j < brAcc.size), res.val.2.1[j]? = some brAcc[j]) ∧
        res.val.2.1.size = brAcc.size + u.branchingPNodeCount θ ∧
        (∀ j, brAcc.size ≤ j → ∀ (hjlt : j < res.val.2.1.size),
          res.val.2.1[j].nodeId = j ∧ res.val.2.1[j].maxLeafPos ∈ u.leaves ∧
          res.val.2.1[j].depth ≤ bound res.val.2.1[j].maxLeafPos) ∧
        res.val.1.ValidFor θ res.val.2.1 ∧
        res.val.2.2.1 = u.leafCount ∧
        res.val.2.2.2.1 = u.isPNode θ ∧
        res.val.2.2.2.2 ∈ u.leaves ∧
        (∀ l ∈ u.leaves, l ≤ res.val.2.2.2.2) ∧
        res.cost + 1 ≤ 5 * u.nodeCount := by
  intro sz
  induction sz using Nat.strong_induction_on with
  | ind sz ih =>
    intro u hsz hcomp hdb brAcc
    cases u with
    | leaf pos lo d =>
      rw [annotatePNodesAuxM]
      simp only [CostM.val_bind, CostM.cost_bind, cost_tick, CostM.val_pure, CostM.cost_pure,
        AnnotatedTrie.toCompactTrie_leaf, AnnotatedTrie.validFor_leaf_iff,
        CompactTrie.branchingPNodeCount_leaf, CompactTrie.leafCount_leaf, CompactTrie.leaves_leaf,
        CompactTrie.nodeCount_leaf, CompactTrie.isPNode_eq_decide, Nat.add_zero, List.mem_singleton]
      exact ⟨trivial, le_refl _, fun j hj => Array.getElem?_eq_getElem hj, trivial,
        fun _ h1 h2 => by omega, trivial, trivial, trivial, trivial, fun _ h => le_of_eq h,
        by omega⟩
    | internal d rep lo hi cs =>
      cases hdb with
      | internal _ _ _ _ _ hdb_self hdb_ch =>
      have hcs_ne : cs ≠ [] := by
        rw [CompactTrie.isCompact_internal_iff] at hcomp
        intro hnil; rw [hnil] at hcomp; simp at hcomp
      have hch_comp : ∀ pair ∈ cs, pair.2.IsCompact := by
        rw [CompactTrie.isCompact_internal_iff] at hcomp
        exact hcomp.2
      have hgo : ∀ (cs' : List (PrevSym β × CompactTrie β)) (idx : ℕ)
          (br0 : Array BranchNodeInfo),
          (∀ pair ∈ cs', pair ∈ cs) →
          let res := annotatePNodesAuxM.go θ idx cs' br0
          res.val.1.map (fun p => (p.1, p.2.toCompactTrie)) = cs' ∧
          br0.size ≤ res.val.2.1.size ∧
          (∀ j (hj : j < br0.size), res.val.2.1[j]? = some br0[j]) ∧
          res.val.2.1.size = br0.size + (cs'.map fun p => p.2.branchingPNodeCount θ).sum ∧
          (∀ j (hj : br0.size ≤ j) (hjlt : j < res.val.2.1.size),
            res.val.2.1[j].nodeId = j ∧
              res.val.2.1[j].maxLeafPos ∈ cs'.flatMap (fun p => p.2.leaves) ∧
              res.val.2.1[j].depth ≤ bound res.val.2.1[j].maxLeafPos) ∧
          (∀ p ∈ res.val.1, p.2.ValidFor θ res.val.2.1) ∧
          res.val.2.2.1 = (cs'.map fun p => p.2.leafCount).sum ∧
          res.val.2.2.2.1 = (cs'.filter fun p => p.2.isPNode θ).length ∧
          (res.val.2.2.2.1 = 0 → res.val.2.2.2.2.1 = none) ∧
          (res.val.2.2.2.1 = 1 → ∃ sym k, res.val.2.2.2.2.1 = some (sym, idx + k) ∧
            ∃ hk : k < cs'.length, cs'[k].1 = sym ∧ cs'[k].2.isPNode θ = true ∧
            ∀ j (hj : j < cs'.length), cs'[j].2.isPNode θ = true → j = k) ∧
          (cs' = [] → res.val.2.2.2.2.2 = none) ∧
          (cs' ≠ [] → ∃ m, res.val.2.2.2.2.2 = some m ∧
            m ∈ cs'.flatMap (fun p => p.2.leaves) ∧
            ∀ l ∈ cs'.flatMap (fun p => p.2.leaves), l ≤ m) ∧
          res.cost ≤ 5 * (cs'.map fun p => p.2.nodeCount).sum + 1 := by
        intro cs'
        induction cs' with
        | nil =>
          intro idx br0 _
          simp only [annotatePNodesAuxM.go, CostM.val_bind, CostM.cost_bind, cost_tick,
            CostM.val_pure, CostM.cost_pure, List.map_nil, List.sum_nil, List.filter_nil,
            List.length_nil, Nat.add_zero]
          exact ⟨trivial, le_refl _, fun j hj => Array.getElem?_eq_getElem hj, trivial,
            fun _ h1 h2 => by omega, (fun _ h => by cases h), trivial, trivial, fun _ => trivial,
            fun h => by omega, fun _ => trivial, fun h => absurd rfl h, by omega⟩
        | cons pair rest ih_cs =>
          rcases pair with ⟨sym, c⟩
          intro idx br0 hsub
          have hc_mem : (sym, c) ∈ cs := hsub _ List.mem_cons_self
          have hc_lt_sz : sizeOf c < sz := by
            have h1 : sizeOf (sym, c) < sizeOf cs := List.sizeOf_lt_of_mem hc_mem
            have h2 : sizeOf c < sizeOf (sym, c) := by simp
            have h3 : sizeOf cs < sizeOf (CompactTrie.internal d rep lo hi cs) := by simp_wf
            omega
          have hrc := ih (sizeOf c) hc_lt_sz c rfl (hch_comp _ hc_mem) (hdb_ch _ hc_mem) br0
          have hrr := ih_cs (idx + 1) (annotatePNodesAuxM θ c br0).val.2.1
            (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
          rw [annotatePNodesAuxM.go]
          simp only [CostM.val_bind, CostM.cost_bind, cost_tick, CostM.val_pure, CostM.cost_pure]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [List.map_cons]
            exact congrArg₂ List.cons (congrArg (sym, ·) hrc.1) hrr.1
          · exact le_trans hrc.2.1 hrr.2.1
          · intro j hj
            have h1 := hrc.2.2.1 j hj
            have hj1 : j < (annotatePNodesAuxM θ c br0).val.2.1.size := by
              have := hrc.2.1; omega
            rw [Array.getElem?_eq_getElem hj1] at h1
            rw [hrr.2.2.1 j hj1, Option.some.inj h1]
          · simp only [List.map_cons, List.sum_cons]
            rw [hrr.2.2.2.1, hrc.2.2.2.1, Nat.add_assoc]
          · intro j hj1 hj2
            simp only [List.flatMap_cons, List.mem_append]
            by_cases hlt : j < (annotatePNodesAuxM θ c br0).val.2.1.size
            · have hpref := hrr.2.2.1 j hlt
              rw [Array.getElem?_eq_getElem hj2] at hpref
              rw [Option.some.inj hpref]
              obtain ⟨hid, hmem, hbd⟩ := hrc.2.2.2.2.1 j hj1 hlt
              exact ⟨hid, Or.inl hmem, hbd⟩
            · obtain ⟨hid, hmem, hbd⟩ := hrr.2.2.2.2.1 j (by omega) hj2
              exact ⟨hid, Or.inr hmem, hbd⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hmem_r
            · exact hrc.2.2.2.2.2.1.mono hrr.2.2.1
            · exact hrr.2.2.2.2.2.1 p hmem_r
          · simp only [List.map_cons, List.sum_cons]
            rw [hrc.2.2.2.2.2.2.1, hrr.2.2.2.2.2.2.1]
          · simp only [List.filter_cons]
            rw [hrc.2.2.2.2.2.2.2.1, hrr.2.2.2.2.2.2.2.1]
            cases c.isPNode θ
            · simp
            · simp only [↓reduceIte, List.length_cons]; omega
          · intro hp0
            have hrc0 : (annotatePNodesAuxM θ c br0).val.2.2.2.1 = false := by
              cases h : (annotatePNodesAuxM θ c br0).val.2.2.2.1
              · rfl
              · simp [h] at hp0
            have hrr0 : (annotatePNodesAuxM.go θ (idx + 1) rest
                (annotatePNodesAuxM θ c br0).val.2.1).val.2.2.2.1 = 0 := by
              rw [hrc0] at hp0
              simpa only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] using hp0
            simp only [hrc0, Bool.false_eq_true, ↓reduceIte]
            exact hrr.2.2.2.2.2.2.2.2.1 hrr0
          · intro hp1
            cases hcp : (annotatePNodesAuxM θ c br0).val.2.2.2.1
            · rw [hcp] at hp1
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hp1
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨sym', k, hfp, hk, hsym', hp', huniq⟩ := hrr.2.2.2.2.2.2.2.2.2.1 hp1
              refine ⟨sym', k + 1, by rw [hfp, show idx + 1 + k = idx + (k + 1) by omega],
                by simp [hk], hsym', hp', fun j hj hjp => ?_⟩
              cases j with
              | zero =>
                simp only [List.getElem_cons_zero] at hjp
                rw [hrc.2.2.2.2.2.2.2.1] at hcp; rw [hcp] at hjp; cases hjp
              | succ j' =>
                exact congrArg Nat.succ (huniq j' (Nat.lt_of_succ_lt_succ hj) hjp)
            · rw [hcp] at hp1
              simp only [↓reduceIte] at hp1 ⊢
              have hr0 : (annotatePNodesAuxM.go θ (idx + 1) rest
                  (annotatePNodesAuxM θ c br0).val.2.1).val.2.2.2.1 = 0 :=
                Nat.add_left_cancel (n := 1) hp1
              refine ⟨sym, 0, by simp, Nat.zero_lt_succ _, rfl,
                hrc.2.2.2.2.2.2.2.1 ▸ hcp, fun j hj hjp => ?_⟩
              cases j with
              | zero => rfl
              | succ j' =>
                exfalso
                have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
                have hmem_f : rest[j'] ∈ rest.filter (fun p => p.2.isPNode θ) :=
                  List.mem_filter.mpr ⟨List.getElem_mem hj', hjp⟩
                have hpos := List.length_pos_of_mem hmem_f
                rw [hrr.2.2.2.2.2.2.2.1] at hr0
                omega
          · intro h; cases h
          · intro _
            simp only [List.flatMap_cons, List.mem_append]
            by_cases hrest : rest = []
            · have hrm := hrr.2.2.2.2.2.2.2.2.2.2.1 hrest
              refine ⟨(annotatePNodesAuxM θ c br0).val.2.2.2.2, by rw [hrm],
                Or.inl hrc.2.2.2.2.2.2.2.2.1, fun l hl => ?_⟩
              rcases hl with h1 | h2
              · exact hrc.2.2.2.2.2.2.2.2.2.1 l h1
              · rw [hrest] at h2; simp at h2
            · obtain ⟨m, hrm, hm_in, hm_max⟩ := hrr.2.2.2.2.2.2.2.2.2.2.2.1 hrest
              refine ⟨max (annotatePNodesAuxM θ c br0).val.2.2.2.2 m, by rw [hrm], ?_,
                fun l hl => ?_⟩
              · rcases le_total (annotatePNodesAuxM θ c br0).val.2.2.2.2 m with hle | hle
                · rw [max_eq_right hle]; exact Or.inr hm_in
                · rw [max_eq_left hle]; exact Or.inl hrc.2.2.2.2.2.2.2.2.1
              · rcases hl with h1 | h2
                · exact le_trans (hrc.2.2.2.2.2.2.2.2.2.1 l h1) (le_max_left _ _)
                · exact le_trans (hm_max l h2) (le_max_right _ _)
          · simp only [List.map_cons, List.sum_cons]
            have hc1 : (annotatePNodesAuxM θ c br0).cost + 1 ≤ 5 * c.nodeCount :=
              hrc.2.2.2.2.2.2.2.2.2.2
            have hc2 : (annotatePNodesAuxM.go θ (idx + 1) rest
                (annotatePNodesAuxM θ c br0).val.2.1).cost ≤
                5 * (rest.map fun p => p.2.nodeCount).sum + 1 :=
              hrr.2.2.2.2.2.2.2.2.2.2.2.2
            have hle : ∀ a b : ℕ, a + 1 ≤ 5 * c.nodeCount →
                b ≤ 5 * (rest.map fun p => p.2.nodeCount).sum + 1 →
                a + (b + (1 + 0)) ≤ 5 * (c.nodeCount + (rest.map fun p => p.2.nodeCount).sum) + 1 :=
              fun _ _ ha hb => by omega
            exact hle _ _ hc1 hc2
      have hres := hgo cs 0 brAcc (fun _ h => h)
      obtain ⟨m, hm_opt, hm_mem, hm_max⟩ := hres.2.2.2.2.2.2.2.2.2.2.2.1 hcs_ne
      have hml_eq : (annotatePNodesAuxM.go θ 0 cs brAcc).val.2.2.2.2.2.getD rep = m := by
        rw [hm_opt]; rfl
      have hct_lc : (CompactTrie.internal d rep lo hi cs).leafCount =
          (annotatePNodesAuxM.go θ 0 cs brAcc).val.2.2.1 := by
        rw [CompactTrie.leafCount_internal, hres.2.2.2.2.2.2.1]
      have hct_pCnt : (CompactTrie.internal d rep lo hi cs).pNodeChildCount θ =
          (annotatePNodesAuxM.go θ 0 cs brAcc).val.2.2.2.1 := by
        simp only [CompactTrie.pNodeChildCount_eq_filter_length, CompactTrie.children_internal,
          hres.2.2.2.2.2.2.2.1]
      have hct_isP : (CompactTrie.internal d rep lo hi cs).isPNode θ =
          decide (θ ≤ (annotatePNodesAuxM.go θ 0 cs brAcc).val.2.2.1) := by
        simp only [CompactTrie.isPNode_eq_decide, hct_lc]
      have hct_isBr : (CompactTrie.internal d rep lo hi cs).isBranchingPNode θ =
          (decide (θ ≤ (annotatePNodesAuxM.go θ 0 cs brAcc).val.2.2.1) &&
            decide (2 ≤ (annotatePNodesAuxM.go θ 0 cs brAcc).val.2.2.2.1)) := by
        simp only [CompactTrie.isBranchingPNode_eq_decide, hct_isP, hct_pCnt]
      have hct_leaves : (CompactTrie.internal d rep lo hi cs).leaves =
          cs.flatMap (fun p => p.2.leaves) := CompactTrie.leaves_internal d rep lo hi cs
      have huChild_valid : ValidUniquePChild θ (CompactTrie.internal d rep lo hi cs)
          (if (decide (θ ≤ (annotatePNodesAuxM.go θ 0 cs brAcc).val.2.2.1) &&
              !(decide (θ ≤ (annotatePNodesAuxM.go θ 0 cs brAcc).val.2.2.1) &&
                decide (2 ≤ (annotatePNodesAuxM.go θ 0 cs brAcc).val.2.2.2.1))) = true
           then (annotatePNodesAuxM.go θ 0 cs brAcc).val.2.2.2.2.1 else none) := by
        rw [validUniquePChild_iff]
        rintro ⟨hp, hbr⟩
        rw [hct_isP] at hp; rw [hct_isBr] at hbr
        have hcond : (decide (θ ≤ (annotatePNodesAuxM.go θ 0 cs brAcc).val.2.2.1) &&
            !(decide (θ ≤ (annotatePNodesAuxM.go θ 0 cs brAcc).val.2.2.1) &&
              decide (2 ≤ (annotatePNodesAuxM.go θ 0 cs brAcc).val.2.2.2.1))) = true := by
          rw [hbr, hp]; rfl
        simp only [hcond, ↓reduceIte, CompactTrie.children_internal]
        have hlt2 : (annotatePNodesAuxM.go θ 0 cs brAcc).val.2.2.2.1 < 2 := by
          rw [hp] at hbr
          simp only [Bool.true_and, decide_eq_false_iff_not] at hbr
          omega
        rcases (show (annotatePNodesAuxM.go θ 0 cs brAcc).val.2.2.2.1 = 0 ∨
            (annotatePNodesAuxM.go θ 0 cs brAcc).val.2.2.2.1 = 1 by omega) with h0 | h1
        · rw [hres.2.2.2.2.2.2.2.2.1 h0]
          intro pair hpair
          by_contra hne
          have hpt : pair.2.isPNode θ = true := by cases h' : pair.2.isPNode θ <;> simp_all
          have hmem_f : pair ∈ cs.filter (fun q => q.2.isPNode θ) :=
            List.mem_filter.mpr ⟨hpair, hpt⟩
          have hpos := List.length_pos_of_mem hmem_f
          have := hres.2.2.2.2.2.2.2.1; omega
        · obtain ⟨sym', k, hfp, hk, hsym', hp', huniq⟩ := hres.2.2.2.2.2.2.2.2.2.1 h1
          rw [hfp, Nat.zero_add]
          exact ⟨hk, hsym', hp', huniq⟩
      rw [annotatePNodesAuxM]
      by_cases hbr_case : (decide (θ ≤ (annotatePNodesAuxM.go θ 0 cs brAcc).val.2.2.1) &&
          decide (2 ≤ (annotatePNodesAuxM.go θ 0 cs brAcc).val.2.2.2.1)) = true
      · simp only [CostM.val_bind, CostM.cost_bind, cost_tick, hbr_case, ↓reduceIte,
          CostM.val_pure, CostM.cost_pure, AnnotatedTrie.toCompactTrie_internal,
          AnnotatedTrie.validFor_internal_iff, hres.1, hml_eq]
        have hbr_ct : (CompactTrie.internal d rep lo hi cs).isBranchingPNode θ = true :=
          hct_isBr.trans hbr_case
        have hbr_cnt : (CompactTrie.internal d rep lo hi cs).branchingPNodeCount θ =
            1 + (cs.map fun p => p.2.branchingPNodeCount θ).sum := by
          rw [CompactTrie.branchingPNodeCount_internal, hbr_ct]; rfl
        refine ⟨trivial, by rw [Array.size_push]; exact le_trans hres.2.1 (Nat.le_succ _),
          ?_, by simp only [Array.size_push, hbr_cnt, hres.2.2.2.1]; omega, ?_, ?_, hct_lc.symm,
            hct_isP.symm,
          hct_leaves ▸ hm_mem, fun l hl => hm_max l (hct_leaves ▸ hl), ?_⟩
        · intro j hj
          have hj_g : j < (annotatePNodesAuxM.go θ 0 cs brAcc).val.2.1.size := by
            have := hres.2.1; omega
          rw [Array.getElem?_push_lt hj_g, ← Array.getElem?_eq_getElem hj_g]
          exact hres.2.2.1 j hj
        · intro j hj1 hj2
          simp only [Array.size_push] at hj2
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj2) with hlt | rfl
          · rw [Array.getElem_push_lt hlt]
            obtain ⟨hid, hmem, hbd⟩ := hres.2.2.2.2.1 j hj1 hlt
            exact ⟨hid, hct_leaves ▸ hmem, hbd⟩
          · rw [Array.getElem_push_eq]
            exact ⟨rfl, hct_leaves ▸ hm_mem, hdb_self m hm_mem⟩
        · refine ⟨hct_lc.symm, hct_leaves ▸ hm_mem, fun l hl => hm_max l (hct_leaves ▸ hl),
            hct_isP.symm, hbr_ct.symm, by simpa only [hbr_case] using huChild_valid,
            ?_, (fun h => by cases h), ?_⟩
          · intro _
            exact ⟨(annotatePNodesAuxM.go θ 0 cs brAcc).val.2.1.size, rfl, by simp,
              Array.getElem_push_eq⟩
          · intro p hp
            exact (hres.2.2.2.2.2.1 p hp).mono (fun j hj => by
              simp [Array.getElem?_push_lt hj])
        · rw [CompactTrie.nodeCount_internal]
          have hc := hres.2.2.2.2.2.2.2.2.2.2.2.2
          omega
      · have hbr_f : (decide (θ ≤ (annotatePNodesAuxM.go θ 0 cs brAcc).val.2.2.1) &&
            decide (2 ≤ (annotatePNodesAuxM.go θ 0 cs brAcc).val.2.2.2.1)) = false :=
          Bool.eq_false_iff.mpr hbr_case
        simp only [CostM.val_bind, CostM.cost_bind, cost_tick, hbr_f, Bool.false_eq_true,
          ↓reduceIte, CostM.val_pure, CostM.cost_pure, AnnotatedTrie.toCompactTrie_internal,
          AnnotatedTrie.validFor_internal_iff, hres.1, hml_eq]
        have hbr_ct : (CompactTrie.internal d rep lo hi cs).isBranchingPNode θ = false :=
          hct_isBr.trans hbr_f
        have hbr_cnt : (CompactTrie.internal d rep lo hi cs).branchingPNodeCount θ =
            (cs.map fun p => p.2.branchingPNodeCount θ).sum := by
          rw [CompactTrie.branchingPNodeCount_internal, hbr_ct]; simp
        refine ⟨trivial, hres.2.1, hres.2.2.1, by rw [hbr_cnt, hres.2.2.2.1], ?_, ?_, hct_lc.symm,
          hct_isP.symm, hct_leaves ▸ hm_mem, fun l hl => hm_max l (hct_leaves ▸ hl), ?_⟩
        · intro j hj1 hj2
          obtain ⟨hid, hmem, hbd⟩ := hres.2.2.2.2.1 j hj1 hj2
          exact ⟨hid, hct_leaves ▸ hmem, hbd⟩
        · exact ⟨hct_lc.symm, hct_leaves ▸ hm_mem, fun l hl => hm_max l (hct_leaves ▸ hl),
            hct_isP.symm, hbr_ct.symm, by simpa only [hbr_f] using huChild_valid,
            (fun h => by cases h), fun _ => trivial, hres.2.2.2.2.2.1⟩
        · rw [CompactTrie.nodeCount_internal]
          have hc := hres.2.2.2.2.2.2.2.2.2.2.2.2
          omega

/-- **Lemma 4 (`main.tex:518-520`, Computing p-nodes)**:
Given a valid `PSTree(T)`, `annotatePNodesM` computes all p-nodes, branching p-nodes, unique
p-node child pointers, propagated maximum leaf positions, and branching p-node metadata in
`≤ 10 * T.length` deterministic RAM steps (`O(n)`). -/
theorem lemma4_compute_pnodes [DecidableEq α] [LinearOrder β]
    {T : List (PSym α β)} {p : List ℕ} (hp : IsPSA T p)
    {u : CompactTrie β} (hv : ValidPSTree T p 0 T.length u) (θ : ℕ) :
    let res := annotatePNodesM θ u
    res.val.1.toCompactTrie = u ∧
    res.val.1.ValidFor θ res.val.2 ∧
    res.val.2.size = u.branchingPNodeCount θ ∧
    (∀ j (hj : j < res.val.2.size),
      res.val.2[j].nodeId = j ∧ res.val.2[j].maxLeafPos < T.length ∧
      res.val.2[j].maxLeafPos + res.val.2[j].depth ≤ T.length) ∧
    res.cost ≤ 10 * T.length := by
  have hdb := validDepthBound_of_validPSTree (sizeOf u) u 0 T.length rfl hv
  have haux := annotatePNodesAuxM_spec θ (fun pos => T.length - pos) (sizeOf u) u rfl
    hv.compact hdb #[]
  simp only [annotatePNodesM, CostM.val_bind, CostM.cost_bind, CostM.val_pure, CostM.cost_pure,
    Array.size_empty, Nat.zero_add] at haux ⊢
  refine ⟨haux.1, haux.2.2.2.2.2.1, haux.2.2.2.1, fun j hj => ?_, ?_⟩
  · obtain ⟨hid, hmem, hbd⟩ := haux.2.2.2.2.1 j (Nat.zero_le _) hj
    rw [hv.leaves_eq, List.drop_zero, ← hp.length_eq, List.take_length] at hmem
    have hlt := hp.mem_iff.mp hmem
    exact ⟨hid, hlt, by rw [Nat.add_comm]; exact Nat.add_le_of_le_sub (le_of_lt hlt) hbd⟩
  · have hnc := CompactTrie.nodeCount_le_two_mul_leafCount_sub_one u hv.compact
    have hlc := hv.leafCount_eq
    have hc := haux.2.2.2.2.2.2.2.2.2.2
    omega

/-- Auxiliary invariant: every branching p-node recorded in `brInfo` has `maxLeafPos + depth ≤ |T|`.
-/
theorem branchNodeInfo_bounds_of_valid [DecidableEq α] [LinearOrder β]
    {T : List (PSym α β)} {p : List ℕ} (hp : IsPSA T p)
    {θ : ℕ} {brInfo : Array BranchNodeInfo} :
    ∀ {ann : AnnotatedTrie β} {lo hi : ℕ},
      ValidPSTree T p lo hi ann.toCompactTrie →
      ann.ValidFor θ brInfo →
      ∀ (d rep lo' hi' lc ml : ℕ) (isP isBr : Bool) (bId : Option ℕ)
        (uChild : Option (PrevSym β × ℕ)) (cs : List (PrevSym β × AnnotatedTrie β)),
        ann = .internal d rep lo' hi' lc ml isP isBr bId uChild cs →
        ∃ r, lo' ≤ r ∧ r < hi' ∧ p[r]! = ml ∧
          ml < T.length ∧ ml + d ≤ T.length ∧
          (prevEncode (T.drop ml)).take d = (prevEncode (T.drop rep)).take d := by
  intro ann lo hi hv hann d rep lo' hi' lc ml isP isBr bId uChild cs heq
  subst heq
  rw [AnnotatedTrie.validFor_internal_iff] at hann
  have hlo : lo' = lo := hv.lo_eq
  have hhi : hi' = hi := hv.hi_eq
  subst hlo; subst hhi
  have hmem := hann.2.1
  rw [hv.leaves_eq] at hmem
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
  rw [List.length_drop, List.length_take] at hk
  have hrg := hv.range_valid
  have hr_lt : lo' + k < p.length := by omega
  have hr_hi : lo' + k < hi' := by omega
  rw [List.getElem_drop, List.getElem_take] at hkeq
  have hpr : p[lo' + k]! = ml := by rw [getElem!_pos p (lo' + k) hr_lt]; exact hkeq
  have hml_lt : ml < T.length := by rw [← hkeq]; exact hp.getElem_lt hr_lt
  obtain ⟨hd_le, htake_eq⟩ := hv.common_prefix (lo' + k) (by omega) hr_hi
  simp only [AnnotatedTrie.toCompactTrie_internal, CompactTrie.depth_internal,
    CompactTrie.repLeaf_internal, hpr] at hd_le htake_eq
  rw [length_prevEncode, List.length_drop] at hd_le
  exact ⟨lo' + k, by omega, hr_hi, hpr, hml_lt, by omega, htake_eq⟩

end Stage3Lemma4

end Papers.arxiv_2012_10092
