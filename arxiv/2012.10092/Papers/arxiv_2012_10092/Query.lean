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

public import Papers.arxiv_2012_10092.QueryTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parameterized Pattern Matching on `PSTray(T)` (`arXiv:2012.10092`, Section 4)

This module formalizes Section 4 of Fujisato et al. (`main.tex:423-479`): the complete
parameterized suffix tray query index `QueryPSTray`, the `O(m + log(π + σ) + occ)` RAM query
algorithm `pstrayQueryM` combining `O(m)` bucket-based `prev(P)`/`spe(P)` computation, `O(1)`
p-array and FKS static-dictionary child transitions at branching p-nodes, `O(1)` unique-p-child
navigation and complementary-subrange switching at non-branching p-nodes, and Lemma 3 PSA range
search at non-p-nodes, together with **Theorem 1** (`theorem1_pstray_query`, `main.tex:476-479`).

## Main definitions

* `Papers.arxiv_2012_10092.QueryPSTray`: complete Section 4 query index bundling `PSTray(T)`,
  the `O(n)` `LcpSegTree`, the `O(σ)` FKS `StaticRankDict`, and the two `O(|Π|)` pattern buckets.
* `Papers.arxiv_2012_10092.trayDescendM`: recursive descent on `QueryTrayTree`.
* `Papers.arxiv_2012_10092.pstrayQueryM`: full PPM query procedure in `CostM`.

## Main results

* `Papers.arxiv_2012_10092.QueryPSTray.spaceWords_le`: `QueryPSTray` uses `O(n)` words when
  `|Π| ≤ c₁ * n + 1`.
* `Papers.arxiv_2012_10092.pstrayQueryM_spec`: exactness, duplicate-freedom, bucket restoration,
  and `O(m + log(π + σ) + occ)` RAM step bound for `pstrayQueryM`.
* `Papers.arxiv_2012_10092.theorem1_pstray_query`: **Theorem 1 (`main.tex:476-479`)**.
-/

public section

namespace Papers.arxiv_2012_10092

/-! ## Section 4 Query Algorithm and Theorem 1 (`main.tex:423-479`) -/

section QueryAlgorithm

/-- Local default `Inhabited` instance for `PrevSym` used by array reads in query routines. -/
local instance instInhabitedPrevSymQuery {β : Type*} : Inhabited (PrevSym β) := ⟨.dist 0⟩

/-- Complete Section 4 query data structure `QueryPSTray`: combines `PSTray(T)`, the `O(n)`
`LcpSegTree` for Lemma 3, the `O(σ)` FKS `StaticRankDict` for `O(1)` static-character rank lookup
on `Σ = Fin U`, and the two `O(|Π|)` pattern buckets (`main.tex:448-454`). -/
structure QueryPSTray (K U : ℕ) (T : List (PSym (Fin K) (Fin U))) where
  /-- Precomputed `prev(T)` array of length `n`. -/
  prevT : Array (PrevSym (Fin U))
  /-- Parameterized suffix array `PSA(T)` of length `n`. -/
  psaArr : Array ℕ
  /-- Parameterized LCP array `PLCP(T)` of length `n`. -/
  plcpArr : Array ℕ
  /-- `O(n)`-word segment tree over `PLCP(T)` supporting `O(log(k - j + 1))` Lemma 3 search. -/
  lcpTree : LcpSegTree
  /-- Array-backed augmented parameterized suffix tree `PSTree(T)`. -/
  tree : QueryTrayTree (Fin U)
  /-- `O(σ)`-word FKS static perfect hash dictionary mapping `c ∈ Σ_T` to its rank in
  `sortedStatics T` in `≤ 6` worst-case RAM steps. -/
  staticDict : StaticRankDict U (sortedStatics T).length
  /-- Cached `π = |Π_T|`. -/
  piVal : ℕ
  /-- Reusable zero-initialized bucket of size `K = |Π|` for `computePrevM`. -/
  prevBucket : Array ℕ
  /-- Reusable zero-initialized bucket of size `K = |Π|` for `computeSpeM`. -/
  speBucket : Array ℕ
  /-- `prevT` equals `prevEncode T`. -/
  prevT_eq : prevT.toList = prevEncode T
  /-- `psaArr` is `PSA(T)`. -/
  isPSA : IsPSA T psaArr.toList
  /-- `plcpArr` equals `PLCP(T)`. -/
  plcp_eq : plcpArr.toList = plcp T psaArr.toList
  /-- `lcpTree` is a valid `LcpSegTree` for `PLCP(T)`. -/
  validLcpTree : lcpTree.ValidFor (plcp T psaArr.toList)
  /-- Underlying compact trie is a valid `PSTree(T)`. -/
  validTree : ValidPSTree T psaArr.toList 0 T.length tree.toTrayTree.toCompactTrie
  /-- Every branching p-node has a valid p-array and every non-branching p-node has a valid
  unique p-node child pointer. -/
  validTray : tree.toTrayTree.ValidFor T
  /-- FKS static dictionary uses `≤ 14 * σ + 12` words. -/
  staticDict_space : staticDict.spaceWords ≤ 14 * (sortedStatics T).length + 12
  /-- FKS static dictionary lookup takes `≤ 6` worst-case RAM steps. -/
  staticDict_cost : ∀ c, (staticDict.lookupM c).cost ≤ 6
  /-- FKS static dictionary returns the exact rank of every static character in `Σ_T`. -/
  staticDict_mem : ∀ (i : ℕ) (hi : i < (sortedStatics T).length),
    (staticDict.lookupM (sortedStatics T)[i]).val = some ⟨i, hi⟩
  /-- FKS static dictionary returns `none` for static characters outside `Σ_T`. -/
  staticDict_not_mem : ∀ c, c ∉ sortedStatics T → (staticDict.lookupM c).val = none
  /-- `piVal = pi T`. -/
  piVal_eq : piVal = pi T
  /-- `prevBucket` has size `K`. -/
  prevBucket_size : prevBucket.size = K
  /-- `prevBucket` is zero-initialized. -/
  prevBucket_zero : ∀ i, i < K → prevBucket[i]! = 0
  /-- `speBucket` has size `K`. -/
  speBucket_size : speBucket.size = K
  /-- `speBucket` is zero-initialized. -/
  speBucket_zero : ∀ i, i < K → speBucket[i]! = 0

/-- Forget the query-acceleration fields to recover the underlying `PSTray(T)`. -/
def QueryPSTray.toPSTray {K U : ℕ} {T : List (PSym (Fin K) (Fin U))}
    (q : QueryPSTray K U T) : PSTray (Fin K) (Fin U) T where
  prevT := q.prevT
  psaArr := q.psaArr
  plcpArr := q.plcpArr
  tree := q.tree.toTrayTree
  prevT_eq := q.prevT_eq
  isPSA := q.isPSA
  plcp_eq := q.plcp_eq
  validTree := q.validTree
  validTray := q.validTray

/-- Explicit total word-space accounting of `QueryPSTray`. -/
def QueryPSTray.spaceWords {K U : ℕ} {T : List (PSym (Fin K) (Fin U))}
    (q : QueryPSTray K U T) : ℕ :=
  q.prevT.size + q.psaArr.size + q.plcpArr.size + q.lcpTree.spaceWords +
  q.tree.spaceWords + q.staticDict.spaceWords + q.prevBucket.size + q.speBucket.size + 1

/-- `QueryPSTray` occupies `O(n)` words whenever `|Π| = K ≤ c₁ * n + 1` (`main.tex:447-454`). -/
theorem QueryPSTray.spaceWords_le {K U c₁ : ℕ} {T : List (PSym (Fin K) (Fin U))}
    {dollar : Fin U} (hend : HasEndMarker T dollar) (hK : K ≤ c₁ * T.length + 1)
    (q : QueryPSTray K U T) :
    q.spaceWords ≤ (41 + 2 * c₁) * T.length + 17 := by
  have hbase : q.toPSTray.spaceWords ≤ 23 * T.length :=
    lemma2_pstray_space_linear hend q.toPSTray
  rw [PSTray.spaceWords_eq] at hbase
  have hplcp_len : (plcp T q.psaArr.toList).length = T.length := by
    rw [length_plcp, q.isPSA.length_eq]
  have hlcp : q.lcpTree.spaceWords ≤ 4 * T.length + 2 := by
    have h1 := LcpSegTree.spaceWords_le q.validLcpTree (by rw [hplcp_len]; exact hend.nonempty)
    rwa [hplcp_len] at h1
  have hsig : (sortedStatics T).length ≤ T.length := by
    rw [length_sortedStatics]; exact sigma_le_length T
  have hdict : q.staticDict.spaceWords ≤ 14 * T.length + 12 := by
    have := q.staticDict_space; omega
  have htr : q.tree.spaceWords = q.tree.toTrayTree.spaceWords := q.tree.spaceWords_eq_toTrayTree
  have hpb := q.prevBucket_size
  have hsb := q.speBucket_size
  unfold QueryPSTray.spaceWords
  unfold QueryPSTray.toPSTray at hbase
  dsimp only at hbase
  rw [htr]
  have hmul : (41 + 2 * c₁) * T.length = 41 * T.length + 2 * (c₁ * T.length) := by ring
  omega

/-- Recursive descent on `QueryTrayTree` following Section 4 (`main.tex:456-474`):
at branching p-nodes, use the p-array (with `staticDict` for static symbols);
at non-branching p-nodes, compare `prevP[d]` with the unique p-node child's first symbol and
either descend or invoke Lemma 3 on the complementary left/right PSA subrange;
at non-p-nodes, invoke Lemma 3 directly on `[lo, hi)`. -/
def trayDescendM {K U σ : ℕ} (prevT prevP : Array (PrevSym (Fin U)))
    (speP : Array (PSym (Fin K) (Fin U))) (psaArr : Array ℕ)
    (lcpTree : LcpSegTree) (staticDict : StaticRankDict U σ) (piVal : ℕ)
    (u : QueryTrayTree (Fin U)) : CostM (Array ℕ) :=
  match u with
  | .leaf _ lo d =>
    tick 1 >>= fun _ =>
      if prevP.size ≤ d then
        emitRangeM psaArr lo (lo + 1)
      else
        pure #[]
  | .internal d _ lo hi isP isBr pArr uChild cs =>
    tick 1 >>= fun _ =>
      if prevP.size ≤ d then
        emitRangeM psaArr lo hi
      else if !isP then
        psaRangeSearchM prevT prevP psaArr lcpTree lo hi
      else if isBr then
        match pArr with
        | none => pure #[]
        | some arr =>
          if hd_spe : d < speP.size then do
            tick 1
            let s := speP[d]
            let optIdx ←
              match s with
              | .param x =>
                tick 1 >>= fun _ =>
                  if x.val < piVal then arrRead arr x.val else pure none
              | .static c => do
                let optRk ← staticDict.lookupM c
                match optRk with
                | none => pure none
                | some rk => arrRead arr (piVal + rk.val)
            match optIdx with
            | none => pure #[]
            | some idx => do
              tick 1
              if hidx : idx < cs.size then
                let child := cs[idx].2
                let target := min prevP.size child.depth
                let ok ← matchEdgeM prevT prevP child.repLeaf (d + 1) target
                if ok then
                  trayDescendM prevT prevP speP psaArr lcpTree staticDict piVal child
                else
                  pure #[]
              else
                pure #[]
          else
            pure #[]
      else
        match uChild with
        | none => psaRangeSearchM prevT prevP psaArr lcpTree lo hi
        | some (sym, idx) => do
          let pSym ← arrRead prevP d
          tick 1
          if hidx : idx < cs.size then
            let child := cs[idx].2
            if pSym == sym then
              let target := min prevP.size child.depth
              let ok ← matchEdgeM prevT prevP child.repLeaf (d + 1) target
              if ok then
                trayDescendM prevT prevP speP psaArr lcpTree staticDict piVal child
              else
                pure #[]
            else if pSym < sym then
              psaRangeSearchM prevT prevP psaArr lcpTree lo child.psaLo
            else
              psaRangeSearchM prevT prevP psaArr lcpTree child.psaHi hi
          else
            pure #[]
termination_by sizeOf u
decreasing_by
  · have hmem : cs[idx] ∈ cs.toList := Array.getElem_mem_toList hidx
    have h1 : sizeOf cs[idx] < sizeOf cs.toList := List.sizeOf_lt_of_mem hmem
    have h2 : sizeOf cs[idx].2 < sizeOf cs[idx] := by cases cs[idx]; simp
    have h3 : sizeOf cs.toList < sizeOf cs := by cases cs; simp
    simp_wf; omega
  · have hmem : cs[idx] ∈ cs.toList := Array.getElem_mem_toList hidx
    have h1 : sizeOf cs[idx] < sizeOf cs.toList := List.sizeOf_lt_of_mem hmem
    have h2 : sizeOf cs[idx].2 < sizeOf cs[idx] := by cases cs[idx]; simp
    have h3 : sizeOf cs.toList < sizeOf cs := by cases cs; simp
    simp_wf; omega

/-- Helper: if `prevP` disagrees with `prev(T[repLeaf:])` at some index `t < min prevP.size d`,
then no suffix in `[lo, hi)` is a PPM occurrence of `P`. -/
private theorem no_occ_of_mismatch {α β : Type*} [DecidableEq α] [LinearOrder β]
    {T P : List (PSym α β)} (hP : 0 < P.length) {prevP : Array (PrevSym β)}
    (hprevP : prevP.toList = prevEncode P) {p : List ℕ} {d rep lo hi : ℕ}
    {u : CompactTrie β} (hv : ValidPSTree T p lo hi u)
    (hd : u.depth = d) (hrep : u.repLeaf = rep)
    {t : ℕ} (htP : t < prevP.size) (htd : t < d)
    (hne : prevP[t]? ≠ (prevEncode (T.drop rep))[t]?) :
    ∀ r, lo ≤ r → r < hi → ¬ IsPPMOccurrence T P p[r]! := by
  intro r hr1 hr2 hoc
  have hpref := ((isPPMOccurrence_iff_prevEncode_prefix hP).mp hoc).2
  have ⟨hdle, htake⟩ := hv.common_prefix r hr1 hr2
  rw [hd] at hdle htake
  rw [hrep] at htake
  have ht_prevP : t < (prevEncode P).length := by simpa [← hprevP] using htP
  have ht_rep : t < (prevEncode (T.drop rep)).length := by
    have hlen_t := congrArg List.length htake
    simp only [List.length_take] at hlen_t; omega
  have h1 : (prevEncode P)[t]'ht_prevP = (prevEncode (T.drop p[r]!))[t]'(by omega) :=
    hpref.getElem ht_prevP
  have h2 : (prevEncode (T.drop p[r]!))[t]'(by omega) = (prevEncode (T.drop rep))[t]'ht_rep := by
    have := congrArg (fun l => l[t]?) htake
    rw [List.getElem?_take_of_lt htd, List.getElem?_take_of_lt htd,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem ht_rep] at this
    exact Option.some.inj this
  have hp_eq : prevP[t]? = some ((prevEncode P)[t]'ht_prevP) := by
    have h := congrArg (fun l : List (PrevSym β) => l[t]?) hprevP
    rw [List.getElem?_eq_getElem (by simpa using htP), List.getElem?_eq_getElem ht_prevP] at h
    rw [Array.getElem?_eq_getElem htP]
    exact h
  rw [hp_eq, List.getElem?_eq_getElem ht_rep, h1, h2] at hne
  exact hne rfl

/-- Helper: if `IsPPMOccurrence T P pos` with `0 < P.length`, then
`PMatch P ((T.drop pos).take P.length)` and `pos + P.length ≤ T.length`. -/
private theorem pmatch_of_isPPMOccurrence {α β : Type*} [LinearOrder β]
    {T P : List (PSym α β)} (hP : 0 < P.length) {pos : ℕ} (hoc : IsPPMOccurrence T P pos) :
    pos + P.length ≤ T.length ∧ PMatch P ((T.drop pos).take P.length) := by
  classical
  obtain ⟨hpos_lt, hpref⟩ := (isPPMOccurrence_iff_prevEncode_prefix hP).mp hoc
  have hlen : P.length ≤ T.length - pos := by
    have := hpref.length_le; simpa only [length_prevEncode, List.length_drop] using this
  refine ⟨by omega, prevEncode_eq_iff_pmatch.mp ?_⟩
  rw [prevEncode_take, ← length_prevEncode P]
  exact List.prefix_iff_eq_take.mp hpref

/-- Helper: if `(speEncode P)[d] = .param x` with `pi T ≤ x.val`, then `P` has no PPM
occurrence anywhere in `T`. -/
private theorem no_occ_of_spe_param_ge_pi {K U : ℕ} {T P : List (PSym (Fin K) (Fin U))}
    (hP : 0 < P.length) {d : ℕ} (hd : d < P.length) {x : Fin K}
    (hspe : (speEncode P)[d]'(by simpa [length_speEncode] using hd) = .param x)
    (hge : pi T ≤ x.val) :
    ∀ pos, ¬ IsPPMOccurrence T P pos := by
  intro pos hoc
  obtain ⟨_, hpm⟩ := pmatch_of_isPPMOccurrence hP hoc
  cases hPd : P[d] with
  | static c =>
    rw [getElem_speEncode_static P hd hPd] at hspe; cases hspe
  | param y =>
    obtain ⟨_, hp⟩ := getElem_speEncode_param P hd hPd
    rw [hp, nthParam_fin] at hspe
    have hxval : x.val = (distinctParamsInOrder P).idxOf y :=
      congrArg Fin.val (PSym.param.inj hspe.symm)
    have hmem : y ∈ distinctParamsInOrder P :=
      mem_distinctParamsInOrder_iff.mpr (hPd ▸ List.getElem_mem hd)
    have hlt_piP : x.val < pi P := by
      rw [hxval, ← distinctParamCount_eq_pi, ← length_distinctParamsInOrder]
      exact List.idxOf_lt_length_of_mem hmem
    have hpi_eq : pi P = pi ((T.drop pos).take P.length) := by
      rw [← distinctParamCount_eq_pi, ← distinctParamCount_eq_pi]
      exact distinctParamCount_eq_of_pmatch hpm
    have hpi_le : pi ((T.drop pos).take P.length) ≤ pi T := by
      apply Finset.card_le_card
      intro z hz
      exact mem_paramChars_iff.mpr
        (List.mem_of_mem_drop (List.mem_of_mem_take (mem_paramChars_iff.mp hz)))
    omega

/-- Helper: if `(speEncode P)[d] = .static c` with `c ∉ sortedStatics T`, then `P` has no PPM
occurrence anywhere in `T`. -/
private theorem no_occ_of_static_not_mem {K U : ℕ} {T P : List (PSym (Fin K) (Fin U))}
    (hP : 0 < P.length) {d : ℕ} (hd : d < P.length) {c : Fin U}
    (hspe : (speEncode P)[d]'(by simpa [length_speEncode] using hd) = .static c)
    (hnot : c ∉ sortedStatics T) :
    ∀ pos, ¬ IsPPMOccurrence T P pos := by
  intro pos hoc
  obtain ⟨hle, hpm⟩ := pmatch_of_isPPMOccurrence hP hoc
  have hPd : P[d] = .static c := by
    cases h : P[d] with
    | static c' =>
      rw [getElem_speEncode_static P hd h] at hspe
      exact congrArg PSym.static (PSym.static.inj hspe)
    | param y =>
      obtain ⟨_, hp⟩ := getElem_speEncode_param P hd h
      rw [hp] at hspe; cases hspe
  obtain ⟨g, hmap⟩ := pmatch_iff_perm_param.mp (PMatch.symm hpm)
  have hsub : ((T.drop pos).take P.length)[d]'(by
      rw [List.length_take, List.length_drop]; omega) = .static c := by
    have := congrArg (fun l => l[d]?) hmap
    rw [List.getElem?_eq_getElem (by rw [List.length_take, List.length_drop]; omega),
      List.getElem?_map, List.getElem?_eq_getElem hd, hPd, Option.map_some,
      PSym.rename_static] at this
    exact Option.some.inj this
  have hcT : PSym.static c ∈ T :=
    List.mem_of_mem_drop (List.mem_of_mem_take (hsub ▸ List.getElem_mem _))
  exact hnot ((mem_sortedStatics_iff T c).mpr (mem_staticChars_iff.mpr hcT))

/-- Core inductive correctness and complexity theorem for `trayDescendM`. -/
private theorem trayDescendM_spec {K U : ℕ} {T P : List (PSym (Fin K) (Fin U))}
    {dollar : Fin U} (hend : HasEndMarker T dollar) (hP : 0 < P.length)
    (q : QueryPSTray K U T) {prevP : Array (PrevSym (Fin U))} {speP : Array (PSym (Fin K) (Fin U))}
    (hprevP : prevP.toList = prevEncode P) (hspeP : speP.toList = speEncode P)
    (u : QueryTrayTree (Fin U))
    (hv : ValidPSTree T q.psaArr.toList u.psaLo u.psaHi u.toTrayTree.toCompactTrie)
    (hvt : u.toTrayTree.ValidFor T)
    (hmatch : ∀ t, t < min prevP.size u.depth →
      prevP[t]! = (prevEncode (T.drop u.repLeaf))[t]!)
    (hcomp : ∀ r, r < T.length → IsPPMOccurrence T P q.psaArr[r]! →
      u.psaLo ≤ r ∧ r < u.psaHi) :
    (trayDescendM q.prevT prevP speP q.psaArr q.lcpTree q.staticDict q.piVal u).val.toList.Nodup ∧
    (∀ pos,
      pos ∈ (trayDescendM q.prevT prevP speP q.psaArr q.lcpTree q.staticDict q.piVal u).val.toList ↔
        IsPPMOccurrence T P pos) ∧
    (trayDescendM q.prevT prevP speP q.psaArr q.lcpTree q.staticDict q.piVal u).cost ≤
      20 * (prevP.size - min prevP.size u.depth) +
      8 * prevP.size +
      68 * (Nat.log 2 ((pi T + sigma T) ^ 2) + 1) +
      3 * (trayDescendM q.prevT prevP speP q.psaArr q.lcpTree q.staticDict q.piVal u).val.size +
        42 := by
  suffices hstrong : ∀ (sz : ℕ) (u : QueryTrayTree (Fin U)), sizeOf u = sz →
      ValidPSTree T q.psaArr.toList u.psaLo u.psaHi u.toTrayTree.toCompactTrie →
      u.toTrayTree.ValidFor T →
      (∀ t, t < min prevP.size u.depth →
        prevP[t]! = (prevEncode (T.drop u.repLeaf))[t]!) →
      (∀ r, r < T.length → IsPPMOccurrence T P q.psaArr[r]! →
        u.psaLo ≤ r ∧ r < u.psaHi) →
      (trayDescendM q.prevT prevP speP q.psaArr q.lcpTree q.staticDict q.piVal u).val.toList.Nodup ∧
      (∀ pos, pos ∈
          (trayDescendM q.prevT prevP speP q.psaArr q.lcpTree q.staticDict q.piVal u).val.toList ↔
        IsPPMOccurrence T P pos) ∧
      (trayDescendM q.prevT prevP speP q.psaArr q.lcpTree q.staticDict q.piVal u).cost ≤
        20 * (prevP.size - min prevP.size u.depth) +
        8 * prevP.size +
        68 * (Nat.log 2 ((pi T + sigma T) ^ 2) + 1) +
        3 * (trayDescendM q.prevT prevP speP q.psaArr q.lcpTree q.staticDict q.piVal u).val.size +
          42 from
    hstrong (sizeOf u) u rfl hv hvt hmatch hcomp
  intro sz
  induction sz using Nat.strong_induction_on with
  | ind sz ih =>
  intro u hsz hv hvt hmatch hcomp
  have hprevP_sz : prevP.size = P.length := by
    rw [← Array.length_toList, hprevP, length_prevEncode]
  have hspeP_sz : speP.size = P.length := by
    rw [← Array.length_toList, hspeP, length_speEncode]
  have hpsa_nd : q.psaArr.toList.Nodup :=
    q.isPSA.perm.nodup_iff.mpr List.nodup_range
  have hW_pos : 1 ≤ pi T + sigma T := by
    have := sigma_pos_of_hasEndMarker hend; omega
  have hW_le_sq : pi T + sigma T ≤ (pi T + sigma T) ^ 2 := by
    calc pi T + sigma T = (pi T + sigma T) * 1 := (Nat.mul_one _).symm
      _ ≤ (pi T + sigma T) * (pi T + sigma T) := Nat.mul_le_mul_left _ hW_pos
      _ = (pi T + sigma T) ^ 2 := (sq _).symm
  -- Helper: when `prevP.size ≤ u.depth`, every rank in `[u.psaLo, u.psaHi)` is a PPM occurrence.
  have hall_emit : prevP.size ≤ u.depth →
      (emitRangeM q.psaArr u.psaLo u.psaHi).val.toList.Nodup ∧
      (∀ pos, pos ∈ (emitRangeM q.psaArr u.psaLo u.psaHi).val.toList ↔ IsPPMOccurrence T P pos) ∧
      (emitRangeM q.psaArr u.psaLo u.psaHi).cost ≤
        3 * (emitRangeM q.psaArr u.psaLo u.psaHi).val.size + 1 := by
    intro hle_d
    have hrg := hv.range_valid
    have hemit := emitRangeM_spec q.psaArr (le_of_lt hrg.1)
      (by simpa [Array.length_toList] using hrg.2)
    refine ⟨by rw [hemit.1]; exact (hpsa_nd.take).drop, fun pos => ?_,
      by rw [hemit.2.1]; exact hemit.2.2⟩
    rw [hemit.1, List.mem_iff_getElem]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp only [List.length_drop, List.length_take] at ht
      have hr_lt_hi : u.psaLo + t < u.psaHi := by omega
      have hr_lt : u.psaLo + t < q.psaArr.toList.length := lt_of_lt_of_le hr_lt_hi hrg.2
      rw [List.getElem_drop, List.getElem_take, isPPMOccurrence_iff_prevEncode_prefix hP]
      refine ⟨q.isPSA.getElem_lt hr_lt, ?_⟩
      have hcp := hv.common_prefix (u.psaLo + t) (by omega) hr_lt_hi
      rw [u.depth_toCompactTrie, u.repLeaf_toCompactTrie,
        getElem!_pos q.psaArr.toList _ hr_lt] at hcp
      rw [List.prefix_iff_eq_take]
      apply List.ext_getElem
      · rw [List.length_take, length_prevEncode, min_eq_left (by omega)]
      · intro i hi1 _
        have hiP : i < prevP.size := by simpa [hprevP_sz, length_prevEncode] using hi1
        have hm := hmatch i (by omega)
        have hi_rep : i < (prevEncode (T.drop u.repLeaf)).length := by
          have hlen := congrArg List.length hcp.2
          simp only [List.length_take] at hlen; omega
        have htake_i := congrArg (fun l => l[i]?) hcp.2
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
          List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi_rep] at htake_i
        rw [getElem!_pos prevP i hiP, getElem!_pos _ i hi_rep] at hm
        have hp_i : prevP[i]'hiP = (prevEncode P)[i]'hi1 := by
          have h := congrArg (fun l : List (PrevSym (Fin U)) => l[i]?) hprevP
          rw [List.getElem?_eq_getElem (by simpa using hiP), List.getElem?_eq_getElem hi1] at h
          exact Option.some.inj h
        rw [List.getElem_take]
        exact (hp_i.symm.trans hm).trans (Option.some.inj htake_i).symm
    · intro hoc
      have hpos_lt : pos < T.length := ((isPPMOccurrence_iff_prevEncode_prefix hP).mp hoc).1
      obtain ⟨r, hr_lt, hr_eq⟩ := q.isPSA.exists_getElem_eq hpos_lt
      have hr_T : r < T.length := by rwa [q.isPSA.length_eq] at hr_lt
      have hr_pos : q.psaArr[r]! = pos := by
        rw [getElem!_pos q.psaArr r (by simpa using hr_lt)]; exact hr_eq
      obtain ⟨h1, h2⟩ := hcomp r hr_T (hr_pos.symm ▸ hoc)
      refine ⟨r - u.psaLo, by simp only [List.length_drop, List.length_take]; omega, ?_⟩
      rw [List.getElem_drop, List.getElem_take]
      simpa only [show u.psaLo + (r - u.psaLo) = r by omega] using hr_eq
  -- Helper: when Lemma 3 is run on `[subLo, subHi)` containing all occurrences with width `≤ W^2`.
  have hpsa_sub : ∀ (subLo subHi : ℕ),
      subLo ≤ subHi → subHi ≤ T.length →
      subHi - subLo ≤ (pi T + sigma T) ^ 2 →
      (∀ r, r < T.length → IsPPMOccurrence T P q.psaArr[r]! → subLo ≤ r ∧ r < subHi) →
      let res := psaRangeSearchM q.prevT prevP q.psaArr q.lcpTree subLo subHi
      res.val.toList.Nodup ∧
      (∀ pos, pos ∈ res.val.toList ↔ IsPPMOccurrence T P pos) ∧
      res.cost ≤
        8 * prevP.size + 68 * (Nat.log 2 ((pi T + sigma T) ^ 2) + 1) + 3 * res.val.size + 37 := by
    intro subLo subHi hle1 hle2 hwid hsubcomp
    have hlem3 := lemma3_psa_range_search hP q.prevT_eq hprevP q.isPSA q.validLcpTree hle1 hle2
    refine ⟨hlem3.1, fun pos => ?_, ?_⟩
    · rw [hlem3.2.1 pos]
      constructor
      · rintro ⟨_, _, _, _, hoc⟩; exact hoc
      · intro hoc
        have hpos_lt : pos < T.length := ((isPPMOccurrence_iff_prevEncode_prefix hP).mp hoc).1
        obtain ⟨r, hr_lt, hr_eq⟩ := q.isPSA.exists_getElem_eq hpos_lt
        have hr_T : r < T.length := by rwa [q.isPSA.length_eq] at hr_lt
        have hr_pos : q.psaArr[r]! = pos := by
          rw [getElem!_pos q.psaArr r (by simpa using hr_lt)]; exact hr_eq
        obtain ⟨h1, h2⟩ := hsubcomp r hr_T (hr_pos.symm ▸ hoc)
        exact ⟨r, h1, h2, hr_pos, hoc⟩
    · have hlog : Nat.log 2 (subHi - subLo) ≤ Nat.log 2 ((pi T + sigma T) ^ 2) :=
        Nat.log_mono_right hwid
      have hc := hlem3.2.2; rw [hprevP_sz]; omega
  -- Helper: returning `#[]` when zero occurrences exist.
  have hempty_spec : (∀ pos, ¬ IsPPMOccurrence T P pos) →
      (#[] : Array ℕ).toList.Nodup ∧
      (∀ pos, pos ∈ (#[] : Array ℕ).toList ↔ IsPPMOccurrence T P pos) := fun hno =>
    ⟨List.nodup_nil, fun pos => ⟨fun h => (by cases h), fun hoc => absurd hoc (hno pos)⟩⟩
  cases hu : u with
  | leaf pos lo d =>
    subst hu
    rw [trayDescendM.eq_def]
    simp only [QueryTrayTree.depth_leaf, QueryTrayTree.psaLo_leaf,
      QueryTrayTree.psaHi_leaf] at hmatch hcomp hall_emit ⊢
    by_cases hle : prevP.size ≤ d
    · simp only [hle, ↓reduceIte, CostM.val_bind, CostM.cost_bind, cost_tick]
      obtain ⟨hnd, hmem, hcost⟩ := hall_emit hle
      exact ⟨hnd, hmem, by omega⟩
    · simp only [hle, ↓reduceIte, CostM.val_bind, CostM.cost_bind, cost_tick, CostM.val_pure,
        CostM.cost_pure]
      have hno : ∀ p0, ¬ IsPPMOccurrence T P p0 := by
        intro p0 hoc
        have hp0_lt : p0 < T.length := ((isPPMOccurrence_iff_prevEncode_prefix hP).mp hoc).1
        obtain ⟨r, hr_lt, hr_eq⟩ := q.isPSA.exists_getElem_eq hp0_lt
        have hr_T : r < T.length := by rwa [q.isPSA.length_eq] at hr_lt
        have hr_pos : q.psaArr[r]! = p0 := by
          rw [getElem!_pos q.psaArr r (by simpa using hr_lt)]; exact hr_eq
        obtain ⟨h1, h2⟩ := hcomp r hr_T (hr_pos.symm ▸ hoc)
        have hreq : r = lo := by omega
        subst hreq
        have hv_leaf := hv
        rw [QueryTrayTree.toTrayTree_leaf, TrayTree.toCompactTrie_leaf] at hv_leaf
        have ⟨_, hpos_eq, hd_eq⟩ := hv_leaf.children_valid
        simp only [QueryTrayTree.psaLo_leaf] at hpos_eq
        have hpos_list : q.psaArr.toList[r]! = p0 := by
          rw [getElem!_pos q.psaArr.toList r hr_lt]; exact hr_eq
        have hlen := ((isPPMOccurrence_iff_prevEncode_prefix hP).mp hoc).2.length_le
        rw [← hpos_list, ← hpos_eq, ← hd_eq, length_prevEncode] at hlen
        omega
      obtain ⟨hnd, hmem⟩ := hempty_spec hno
      exact ⟨hnd, hmem, by omega⟩
  | internal d rep lo hi isP isBr pArr uChild cs =>
    subst hu
    rw [trayDescendM.eq_def]
    simp only [QueryTrayTree.depth_internal, QueryTrayTree.repLeaf_internal,
      QueryTrayTree.psaLo_internal, QueryTrayTree.psaHi_internal] at hmatch hcomp hall_emit
    change let res : CostM (Array ℕ) := _;
      res.val.toList.Nodup ∧
      (∀ pos, pos ∈ res.val.toList ↔ IsPPMOccurrence T P pos) ∧
      res.cost ≤
        20 * (prevP.size - min prevP.size d) + 8 * prevP.size +
        68 * (Nat.log 2 ((pi T + sigma T) ^ 2) + 1) + 3 * res.val.size + 42
    by_cases hle : prevP.size ≤ d
    · simp only [hle, ↓reduceIte, CostM.val_bind, CostM.cost_bind, cost_tick]
      obtain ⟨hnd, hmem, hcost⟩ := hall_emit hle
      exact ⟨hnd, hmem, by omega⟩
    have hd_lt : d < prevP.size := by omega
    have hd_P : d < P.length := by omega
    have hd_spe : d < speP.size := by omega
    have hmin_d : min prevP.size d = d := min_eq_right (le_of_lt hd_lt)
    -- Unpack `ValidFor` and `ValidPSTree` for this internal node via public API lemmas.
    set ct_cs := cs.toList.map fun p => (p.1, p.2.toTrayTree.toCompactTrie)
    have hct_eq :
        (QueryTrayTree.internal d rep lo hi isP isBr pArr uChild cs).toTrayTree.toCompactTrie =
        CompactTrie.internal d rep lo hi ct_cs := by
      rw [QueryTrayTree.toTrayTree_internal, TrayTree.toCompactTrie_internal]
      simp only [List.map_map, ct_cs]; rfl
    have hct_len : ct_cs.length = cs.size := by simp [ct_cs]
    have hvt' := hvt
    rw [QueryTrayTree.toTrayTree_internal, TrayTree.validFor_internal_iff] at hvt'
    have hct_eq' : (TrayTree.internal d rep lo hi isP isBr pArr uChild
        (cs.toList.map fun p => (p.1, p.2.toTrayTree))).toCompactTrie =
        CompactTrie.internal d rep lo hi ct_cs := by
      rw [TrayTree.toCompactTrie_internal]; simp only [List.map_map, ct_cs]; rfl
    rw [hct_eq'] at hvt'
    obtain ⟨hisP_eq, hisBr_eq, hbr_some, hbr_none, huChild_val, hch_vt⟩ := hvt'
    have hhv := hv
    rw [hct_eq] at hhv
    obtain ⟨hpw, hch_val, hhead, hlast, hchain⟩ := hhv.children_valid
    have hrg := hv.range_valid
    have hhi_T : hi ≤ T.length := by rw [← q.isPSA.length_eq]; exact hrg.2
    have hcs_ne : ct_cs ≠ [] := by intro hnil; rw [hnil] at hhead; simp at hhead
    have hpart := chain_partition_props ct_cs lo hi hcs_ne
      (fun pair hp => (hch_val pair hp).2.1.range_valid.1) hhead hlast hchain
    -- Helper: descending into child `cs[idx]` after verifying `cs[idx].1 = prevP[d]!`.
    have hdescend_child : ∀ (idx : ℕ) (hidx : idx < cs.size),
        cs[idx].1 = prevP[d]! →
        (∀ r, r < T.length → IsPPMOccurrence T P q.psaArr[r]! →
          cs[idx].2.psaLo ≤ r ∧ r < cs[idx].2.psaHi) →
        let child := cs[idx].2
        let target := min prevP.size child.depth
        let res :=
          matchEdgeM q.prevT prevP child.repLeaf (d + 1) target >>= fun ok =>
            if ok then
              trayDescendM q.prevT prevP speP q.psaArr q.lcpTree q.staticDict q.piVal child
            else pure #[]
        res.val.toList.Nodup ∧
        (∀ pos, pos ∈ res.val.toList ↔ IsPPMOccurrence T P pos) ∧
        res.cost ≤
          4 * (target - (d + 1)) + 1 +
          (20 * (prevP.size - target) + 8 * prevP.size +
            68 * (Nat.log 2 ((pi T + sigma T) ^ 2) + 1) + 3 * res.val.size + 42) := by
      intro idx hidx hsym_eq hchild_comp
      set child := cs[idx].2
      set target := min prevP.size child.depth
      have hidx_ct : idx < ct_cs.length := by omega
      have hct_get : ct_cs[idx]'hidx_ct = (cs[idx].1, child.toTrayTree.toCompactTrie) := by
        simp [ct_cs, child]
      obtain ⟨hd_lt_c, hcv_c, hsym_c⟩ := hch_val _ (hct_get ▸ List.getElem_mem hidx_ct)
      rw [child.depth_toCompactTrie] at hd_lt_c
      rw [child.psaLo_toCompactTrie, child.psaHi_toCompactTrie] at hcv_c hsym_c
      have hvt_c : child.toTrayTree.ValidFor T :=
        hch_vt _ (List.mem_map.mpr ⟨cs[idx], Array.getElem_mem_toList hidx, rfl⟩)
      have hchild_rep_len : child.depth ≤ (prevEncode (T.drop child.repLeaf)).length := by
        obtain ⟨r0, hr0_1, hr0_2, hr0_eq⟩ := hcv_c.repLeaf_mem
        have := (hcv_c.common_prefix r0 hr0_1 hr0_2).1
        rwa [child.depth_toCompactTrie, hr0_eq, child.repLeaf_toCompactTrie] at this
      have hme := matchEdgeM_spec q.prevT_eq (prevP := prevP) (repLeaf := child.repLeaf)
        (pos := d + 1) (target := target) (by omega) (min_le_left _ _)
        (le_trans (min_le_right _ _) hchild_rep_len)
      have hchild_in_parent : lo ≤ child.psaLo ∧ child.psaHi ≤ hi := by
        have h1 := hpart.2.2.1 idx hidx_ct
        simp only [hct_get, child.psaLo_toCompactTrie, child.psaHi_toCompactTrie] at h1
        exact ⟨h1.1, h1.2.1⟩
      have hprefix_le_d : ∀ t, t ≤ d →
          prevP[t]! = (prevEncode (T.drop child.repLeaf))[t]! := by
        obtain ⟨r0, hr0_1, hr0_2, hr0_eq⟩ := hcv_c.repLeaf_mem
        rw [child.repLeaf_toCompactTrie] at hr0_eq
        intro t ht
        rcases Nat.lt_or_eq_of_le ht with ht_lt | heq
        · have hm := hmatch t (by omega)
          have hcp_p := hv.common_prefix r0 (le_trans hchild_in_parent.1 hr0_1)
            (lt_of_lt_of_le hr0_2 hchild_in_parent.2)
          simp only [QueryTrayTree.depth_toCompactTrie, QueryTrayTree.repLeaf_toCompactTrie,
            QueryTrayTree.depth_internal, QueryTrayTree.repLeaf_internal] at hcp_p
          rw [hr0_eq] at hcp_p
          have ht_rep : t < (prevEncode (T.drop rep)).length := by
            have hlen := congrArg List.length hcp_p.2
            simp only [List.length_take] at hlen; omega
          have hget_eq := congrArg (fun l => l[t]?) hcp_p.2
          rw [List.getElem?_take_of_lt ht_lt, List.getElem?_take_of_lt ht_lt,
            List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem ht_rep] at hget_eq
          rw [hm, getElem!_pos _ t ht_rep, getElem!_pos _ t (by omega)]
          exact (Option.some.inj hget_eq).symm
        · subst heq
          have hget_d := hsym_c r0 hr0_1 hr0_2
          rw [hr0_eq, List.getElem?_eq_getElem (by omega)] at hget_d
          rw [← hsym_eq, getElem!_pos _ t (by omega)]
          exact Option.some.inj hget_d.symm
      dsimp only; simp only [CostM.val_bind, CostM.cost_bind]
      cases hok : (matchEdgeM q.prevT prevP child.repLeaf (d + 1) target).val with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, CostM.val_pure, CostM.cost_pure]
        have hnot_all : ¬ ∀ t, d + 1 ≤ t → t < target →
            prevP[t]? = (prevEncode (T.drop child.repLeaf))[t]? := by
          rw [← hme.1, hok]; decide
        push Not at hnot_all
        obtain ⟨t, _, ht2, hne_t⟩ := hnot_all
        have hno_c := no_occ_of_mismatch hP hprevP hcv_c child.depth_toCompactTrie
          child.repLeaf_toCompactTrie (lt_of_lt_of_le ht2 (min_le_left _ _))
          (lt_of_lt_of_le ht2 (min_le_right _ _)) hne_t
        have hno_all : ∀ p0, ¬ IsPPMOccurrence T P p0 := by
          intro p0 hoc
          have hp0_lt : p0 < T.length := ((isPPMOccurrence_iff_prevEncode_prefix hP).mp hoc).1
          obtain ⟨r, hr_lt, hr_eq⟩ := q.isPSA.exists_getElem_eq hp0_lt
          have hr_T : r < T.length := by rwa [q.isPSA.length_eq] at hr_lt
          have hr_pos : q.psaArr[r]! = p0 := by
            rw [getElem!_pos q.psaArr r (by simpa using hr_lt)]; exact hr_eq
          have hr_list : q.psaArr.toList[r]! = p0 := by
            rw [getElem!_pos q.psaArr.toList r hr_lt]; exact hr_eq
          obtain ⟨h1, h2⟩ := hchild_comp r hr_T (hr_pos.symm ▸ hoc)
          exact hno_c r h1 h2 (hr_list.symm ▸ hoc)
        obtain ⟨hnd, hmem⟩ := hempty_spec hno_all
        have ht_le : target ≤ prevP.size := min_le_left _ _
        have hc_me := hme.2
        dsimp only [target] at hc_me
        exact ⟨hnd, hmem, by omega⟩
      | true =>
        simp only [↓reduceIte]
        have hmatch_c : ∀ t, t < min prevP.size child.depth →
            prevP[t]! = (prevEncode (T.drop child.repLeaf))[t]! := fun t ht => by
          by_cases htd : t ≤ d
          · exact hprefix_le_d t htd
          · have hq := hme.1.mp hok t (by omega) ht
            have htP : t < prevP.size := lt_of_lt_of_le ht (min_le_left _ _)
            have htT : t < (prevEncode (T.drop child.repLeaf)).length :=
              lt_of_lt_of_le ht (le_trans (min_le_right _ _) hchild_rep_len)
            rw [Array.getElem?_eq_getElem htP, List.getElem?_eq_getElem htT] at hq
            rw [getElem!_pos prevP t htP, getElem!_pos _ t htT]
            exact Option.some.inj hq
        have hchild_lt_sz : sizeOf child < sz := by
          have hmem : cs[idx] ∈ cs.toList := Array.getElem_mem_toList hidx
          have h1 : sizeOf cs[idx] < sizeOf cs.toList := List.sizeOf_lt_of_mem hmem
          have h2 : sizeOf child < sizeOf cs[idx] := by dsimp only [child]; cases cs[idx]; simp
          have h3 : sizeOf cs.toList < sizeOf cs := by cases cs; simp
          have h4 : sizeOf cs < sizeOf (QueryTrayTree.internal d rep lo hi isP isBr pArr uChild cs)
            := by
            simp_wf
          omega
        have hrec := ih (sizeOf child) hchild_lt_sz child rfl hcv_c hvt_c hmatch_c hchild_comp
        have ht_le : target ≤ prevP.size := min_le_left _ _
        refine ⟨hrec.1, hrec.2.1, ?_⟩
        have := hme.2
        have := hrec.2.2
        dsimp only [target] at *
        omega
    -- Helper: any occurrence at rank `r` belongs to some child `j` with `cs[j].1 = prevP[d]!`.
    have hocc_child_sym : ∀ r, r < T.length → IsPPMOccurrence T P q.psaArr[r]! →
        ∃ (j : ℕ) (hj : j < cs.size),
          cs[j].2.psaLo ≤ r ∧ r < cs[j].2.psaHi ∧ cs[j].1 = prevP[d]! := by
      intro r hr_T hoc
      obtain ⟨hlo_r, hr_hi⟩ := hcomp r hr_T hoc
      obtain ⟨j, hj_ct, hj1, hj2⟩ := hpart.2.2.2.1 r hlo_r hr_hi
      have hj : j < cs.size := by omega
      have hct_get : ct_cs[j]'hj_ct = (cs[j].1, cs[j].2.toTrayTree.toCompactTrie) := by
        simp [ct_cs]
      simp only [hct_get, cs[j].2.psaLo_toCompactTrie, cs[j].2.psaHi_toCompactTrie] at hj1 hj2
      have hsym_j := (hch_val _ (hct_get ▸ List.getElem_mem hj_ct)).2.2
      rw [cs[j].2.psaLo_toCompactTrie, cs[j].2.psaHi_toCompactTrie] at hsym_j
      have hget_r := hsym_j r hj1 hj2
      have hpref := ((isPPMOccurrence_iff_prevEncode_prefix hP).mp hoc).2
      have hd_prevP : d < (prevEncode P).length := by rw [length_prevEncode]; exact hd_P
      have hpr_get := hpref.getElem hd_prevP
      have hr_lt_psa : r < q.psaArr.toList.length := by rw [q.isPSA.length_eq]; exact hr_T
      have hpr_eq : q.psaArr[r]! = q.psaArr.toList[r]! := by
        rw [getElem!_pos q.psaArr r (by simpa using hr_lt_psa),
          getElem!_pos q.psaArr.toList r hr_lt_psa]; rfl
      rw [← hpr_eq, List.getElem?_eq_getElem (lt_of_lt_of_le hd_prevP hpref.length_le)] at hget_r
      have hp_eq : prevP[d]! = (prevEncode P)[d]'hd_prevP := by
        rw [getElem!_pos prevP d hd_lt]
        have h := congrArg (fun l : List (PrevSym (Fin U)) => l[d]?) hprevP
        rw [List.getElem?_eq_getElem (by simpa using hd_lt), List.getElem?_eq_getElem hd_prevP] at h
        exact Option.some.inj h
      exact ⟨j, hj, hj1, hj2, ((Option.some.inj hget_r).symm.trans hpr_get.symm).trans hp_eq.symm⟩
    have hcs_lt : ∀ (j₁ j₂ : ℕ) (h1 : j₁ < cs.size) (h2 : j₂ < cs.size),
        j₁ < j₂ → cs[j₁].1 < cs[j₂].1 := by
      intro j₁ j₂ h1 h2 h12
      simpa [ct_cs] using List.pairwise_iff_getElem.mp hpw j₁ j₂
        (by rw [List.length_map]; omega) (by rw [List.length_map]; omega) h12
    -- Split on `isP`, `isBr`.
    simp only [QueryTrayTree.psaLo_internal, QueryTrayTree.psaHi_internal] at hrg
    simp only [hle, ↓reduceIte]
    cases hisP : isP with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, CostM.val_bind, CostM.cost_bind, cost_tick]
      have hct_np : (CompactTrie.internal d rep lo hi ct_cs).isPNode (max (sigma T) (pi T)) =
        false := by
        simpa [hisP] using hisP_eq.symm
      have hlc := hhv.leafCount_eq
      simp only [QueryTrayTree.psaLo_internal, QueryTrayTree.psaHi_internal] at hlc
      simp only [CompactTrie.isPNode_eq_decide, decide_eq_false_iff_not] at hct_np
      obtain ⟨hnd, hmem, hcost⟩ := hpsa_sub lo hi (le_of_lt hrg.1) hhi_T (by omega) hcomp
      exact ⟨hnd, hmem, by omega⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hisBr : isBr with
      | true =>
        simp only [↓reduceIte]
        obtain ⟨arr, rfl, hvp⟩ := hbr_some hisBr
        rw [validPArray_iff] at hvp
        obtain ⟨harr_sz, hvp_param, hvp_static⟩ := hvp
        simp only [dite_eq_left_of_eq_true (eq_true hd_spe), CostM.val_bind, CostM.cost_bind,
          cost_tick]
        have hspe_d_eq : speP[d]'hd_spe =
            (speEncode P)[d]'(by simpa [length_speEncode] using hd_P) := by
          have h := congrArg (fun l : List (PSym (Fin K) (Fin U)) => l[d]?) hspeP
          rw [List.getElem?_eq_getElem (by simpa using hd_spe),
            List.getElem?_eq_getElem (by simpa [length_speEncode] using hd_P)] at h
          exact Option.some.inj h
        have hpref_prev : prevEncode (P.take d) = prevEncode ((T.drop rep).take d) := by
          obtain ⟨r0, hr0_1, hr0_2, hr0_eq⟩ := hv.repLeaf_mem
          rw [QueryTrayTree.repLeaf_toCompactTrie, QueryTrayTree.repLeaf_internal] at hr0_eq
          have hrep_len : d ≤ (prevEncode (T.drop rep)).length := by
            have := (hv.common_prefix r0 hr0_1 hr0_2).1
            simp only [QueryTrayTree.depth_toCompactTrie, QueryTrayTree.depth_internal] at this
            rwa [hr0_eq] at this
          rw [prevEncode_take, prevEncode_take]
          apply List.ext_getElem
          · rw [List.length_take, List.length_take, length_prevEncode,
              min_eq_left (le_of_lt hd_P), min_eq_left hrep_len]
          · intro t ht1 _
            have ht_d : t < d := by simp [length_prevEncode] at ht1; omega
            have hm := hmatch t (by omega)
            rw [getElem!_pos prevP t (by omega), getElem!_pos _ t (by omega)] at hm
            have hp_t : prevP[t]'(by omega) =
              (prevEncode P)[t]'(by rw [length_prevEncode]; omega) := by
              have h := congrArg (fun l : List (PrevSym (Fin U)) => l[t]?) hprevP
              rw [List.getElem?_eq_getElem (by simpa using (by omega : t < prevP.size)),
                List.getElem?_eq_getElem (by rw [length_prevEncode]; omega)] at h
              exact Option.some.inj h
            rw [List.getElem_take, List.getElem_take]
            exact hp_t.symm.trans hm
        -- Unified finisher for branching p-array lookup result `optIdx`.
        have hfinish_pArr : ∀ (optIdx : Option ℕ) (baseCost : ℕ),
            baseCost ≤ 9 →
            (match optIdx with
             | none => ∀ pair ∈ ct_cs, pair.1 ≠ prevP[d]!
             | some k => ∃ hk : k < ct_cs.length, ct_cs[k].1 = prevP[d]!) →
            let tail : CostM (Array ℕ) :=
              match optIdx with
              | none => pure #[]
              | some idx =>
                tick 1 >>= fun _ =>
                  if hidx : idx < cs.size then
                    let child := cs[idx].2
                    let target := min prevP.size child.depth
                    matchEdgeM q.prevT prevP child.repLeaf (d + 1) target >>= fun ok =>
                      if ok then
                        trayDescendM q.prevT prevP speP q.psaArr q.lcpTree
                          q.staticDict q.piVal child
                      else pure #[]
                  else pure #[]
            tail.val.toList.Nodup ∧
            (∀ pos, pos ∈ tail.val.toList ↔ IsPPMOccurrence T P pos) ∧
            baseCost + tail.cost ≤
              20 * (prevP.size - d) + 8 * prevP.size +
              68 * (Nat.log 2 ((pi T + sigma T) ^ 2) + 1) + 3 * tail.val.size + 42 := by
          intro optIdx baseCost hbc hspec
          cases optIdx with
          | none =>
            simp only [CostM.val_pure, CostM.cost_pure]
            have hno : ∀ p0, ¬ IsPPMOccurrence T P p0 := by
              intro p0 hoc
              have hp0_lt : p0 < T.length := ((isPPMOccurrence_iff_prevEncode_prefix hP).mp hoc).1
              obtain ⟨r, hr_lt, hr_eq⟩ := q.isPSA.exists_getElem_eq hp0_lt
              have hr_T : r < T.length := by rwa [q.isPSA.length_eq] at hr_lt
              have hr_pos : q.psaArr[r]! = p0 := by
                rw [getElem!_pos q.psaArr r (by simpa using hr_lt)]; exact hr_eq
              obtain ⟨j, hj, _, _, hjsym⟩ := hocc_child_sym r hr_T (hr_pos.symm ▸ hoc)
              have hj_ct : j < ct_cs.length := by omega
              have hget : ct_cs[j]'hj_ct = (cs[j].1, cs[j].2.toTrayTree.toCompactTrie) := by
                simp [ct_cs]
              exact hspec _ (hget ▸ List.getElem_mem hj_ct) hjsym
            obtain ⟨hnd, hmem⟩ := hempty_spec hno
            exact ⟨hnd, hmem, by omega⟩
          | some idx =>
            obtain ⟨hidx_ct, hsym_ct⟩ := hspec
            have hidx : idx < cs.size := by omega
            have hsym_idx : cs[idx].1 = prevP[d]! := by simpa [ct_cs] using hsym_ct
            have hchild_comp : ∀ r, r < T.length → IsPPMOccurrence T P q.psaArr[r]! →
                cs[idx].2.psaLo ≤ r ∧ r < cs[idx].2.psaHi := by
              intro r hr_T hoc
              obtain ⟨j, hj, h1, h2, hjsym⟩ := hocc_child_sym r hr_T hoc
              have hjeq : j = idx := by
                rcases lt_trichotomy j idx with hlt | heq | hgt
                · exact absurd (hjsym.trans hsym_idx.symm) (ne_of_lt (hcs_lt j idx hj hidx hlt))
                · exact heq
                · exact absurd (hsym_idx.trans hjsym.symm) (ne_of_lt (hcs_lt idx j hidx hj hgt))
              subst hjeq; exact ⟨h1, h2⟩
            have hd_lt_c : d < cs[idx].2.depth := by
              have hget : ct_cs[idx]'hidx_ct = (cs[idx].1, cs[idx].2.toTrayTree.toCompactTrie) := by
                simp [ct_cs]
              have := (hch_val _ (hget ▸ List.getElem_mem hidx_ct)).1
              rwa [cs[idx].2.depth_toCompactTrie] at this
            have hdesc := hdescend_child idx hidx hsym_idx hchild_comp
            simp only [dite_eq_left_of_eq_true (eq_true hidx), CostM.val_bind, CostM.cost_bind,
              cost_tick]
            refine ⟨hdesc.1, hdesc.2.1, ?_⟩
            have hc := hdesc.2.2
            simp only [CostM.val_bind, CostM.cost_bind] at hc
            have htarget_ge : d + 1 ≤ min prevP.size cs[idx].2.depth := by omega
            have htarget_le : min prevP.size cs[idx].2.depth ≤ prevP.size := min_le_left _ _
            omega
        cases hsd : speP[d]'hd_spe with
        | param x =>
          simp only [CostM.val_bind, CostM.cost_bind]
          have hspe_eq : (speEncode P)[d]'(by simpa [length_speEncode] using hd_P) = .param x :=
            hspe_d_eq.symm.trans hsd
          by_cases hxpi : x.val < q.piVal
          · simp only [hxpi, ↓reduceIte, val_arrRead, cost_arrRead]
            have hx_piT : x.val < pi T := by rw [← q.piVal_eq]; exact hxpi
            have hcard : x.val < Fintype.card (Fin K) := by simp
            have hvp_x := hvp_param x.val hx_piT hcard
            simp only [CompactTrie.repLeaf_internal, CompactTrie.depth_internal,
              CompactTrie.children_internal, nthParam_fin] at hvp_x
            have hnext_eq : (prevEncode (speEncode ((T.drop rep).take d) ++ [.param x]))[d]? =
                some prevP[d]! := by
              have h1 := prevEncode_speEncode_append_spe_next hd_P hpref_prev
              rw [hspe_eq] at h1
              rw [h1, prevEncode_take, List.getElem?_take_of_lt (Nat.lt_succ_self d),
                List.getElem?_eq_getElem (by simpa [length_prevEncode] using hd_P)]
              congr 1
              rw [getElem!_pos prevP d hd_lt]
              have hp := congrArg (fun l : List (PrevSym (Fin U)) => l[d]?) hprevP
              rw [List.getElem?_eq_getElem (by simpa using hd_lt),
                List.getElem?_eq_getElem (by simpa [length_prevEncode] using hd_P)] at hp
              exact (Option.some.inj hp).symm
            rw [hnext_eq] at hvp_x
            rw [getElem!_pos arr x.val (by omega)]
            have hspec_x : match arr[x.val]'(by omega) with
                | none => ∀ pair ∈ ct_cs, pair.1 ≠ prevP[d]!
                | some k => ∃ hk : k < ct_cs.length, ct_cs[k].1 = prevP[d]! := by
              cases hval : arr[x.val]'(by omega) with
              | none =>
                rw [hval] at hvp_x
                intro pair hpm heq; exact hvp_x pair hpm (congrArg some heq)
              | some k =>
                rw [hval] at hvp_x; obtain ⟨hk, heq⟩ := hvp_x
                exact ⟨hk, Option.some.inj heq⟩
            have hfin := hfinish_pArr (arr[x.val]'(by omega)) 4 (by omega) hspec_x
            refine ⟨hfin.1, hfin.2.1, ?_⟩
            have hc := hfin.2.2; rw [hmin_d]
            have hadd : ∀ n : ℕ, 1 + (1 + (1 + 1 + n)) ≤ 4 + n := fun n => by omega
            exact le_trans (hadd _) hc
          · simp only [hxpi, ↓reduceIte, cost_tick, CostM.val_pure, CostM.cost_pure]
            have hge : pi T ≤ x.val := by rw [← q.piVal_eq]; omega
            obtain ⟨hnd, hmem⟩ := hempty_spec (no_occ_of_spe_param_ge_pi hP hd_P hspe_eq hge)
            exact ⟨hnd, hmem, by omega⟩
        | static c =>
          simp only [CostM.val_bind, CostM.cost_bind]
          have hspe_eq : (speEncode P)[d]'(by simpa [length_speEncode] using hd_P) = .static c :=
            hspe_d_eq.symm.trans hsd
          have hPd_c : P[d] = .static c := by
            cases h : P[d] with
            | static c' =>
              rw [getElem_speEncode_static P hd_P h] at hspe_eq
              exact congrArg PSym.static (PSym.static.inj hspe_eq)
            | param y =>
              obtain ⟨_, hp⟩ := getElem_speEncode_param P hd_P h
              rw [hp] at hspe_eq; cases hspe_eq
          have hprevP_c : prevP[d]! = .static c := by
            rw [getElem!_pos prevP d hd_lt]
            have hp := congrArg (fun l : List (PrevSym (Fin U)) => l[d]?) hprevP
            rw [List.getElem?_eq_getElem (by simpa using hd_lt),
              List.getElem?_eq_getElem (by simpa [length_prevEncode] using hd_P)] at hp
            change prevP.toList[d]'(by simpa using hd_lt) = .static c
            rw [Option.some.inj hp, getElem_prevEncode, prevSymAt_static P hd_P hPd_c]
          have hdict_cost := q.staticDict_cost c
          by_cases hc_mem : c ∈ sortedStatics T
          · obtain ⟨s, hs_lt, hs_eq⟩ := List.mem_iff_getElem.mp hc_mem
            have hlu : (q.staticDict.lookupM c).val = some ⟨s, hs_lt⟩ := by
              rw [← hs_eq]; exact q.staticDict_mem s hs_lt
            rw [hlu]; simp only [CostM.val_bind, CostM.cost_bind, val_arrRead, cost_arrRead]
            have hs_sig : s < sigma T := by rwa [length_sortedStatics] at hs_lt
            have hvp_s := hvp_static s hs_sig
            simp only [CompactTrie.children_internal, hs_eq] at hvp_s
            have hget_arr : arr[q.piVal + s]! = arr[pi T + s]'(by omega) := by
              rw [q.piVal_eq, getElem!_pos arr (pi T + s) (by omega)]
            rw [hget_arr]
            have hspec_s : match arr[pi T + s]'(by omega) with
                | none => ∀ pair ∈ ct_cs, pair.1 ≠ prevP[d]!
                | some k => ∃ hk : k < ct_cs.length, ct_cs[k].1 = prevP[d]! := by
              rw [hprevP_c]; exact hvp_s
            have hfin := hfinish_pArr (arr[pi T + s]'(by omega))
              (1 + (1 + ((q.staticDict.lookupM c).cost + 1))) (by omega) hspec_s
            refine ⟨hfin.1, hfin.2.1, ?_⟩
            have hc := hfin.2.2; rw [hmin_d]
            have hadd : ∀ n : ℕ,
                1 + (1 + ((q.staticDict.lookupM c).cost + (1 + n))) ≤
                  1 + (1 + ((q.staticDict.lookupM c).cost + 1)) + n := fun n => by omega
            exact le_trans (hadd _) hc
          · have hlu : (q.staticDict.lookupM c).val = none := q.staticDict_not_mem c hc_mem
            rw [hlu]; simp only [CostM.val_bind, CostM.cost_bind, CostM.val_pure, CostM.cost_pure]
            obtain ⟨hnd, hmem⟩ := hempty_spec (no_occ_of_static_not_mem hP hd_P hspe_eq hc_mem)
            exact ⟨hnd, hmem, by omega⟩
      | false =>
        -- Case 5: non-branching p-node!
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [validUniquePChild_iff] at huChild_val
        have hu_spec := huChild_val ⟨by simpa [hisP] using hisP_eq.symm,
          by simpa [hisBr] using hisBr_eq.symm⟩
        simp only [CompactTrie.children_internal] at hu_spec
        cases huChild : uChild with
        | none =>
          rw [huChild] at hu_spec
          simp only [CostM.val_bind, CostM.cost_bind, cost_tick]
          have hwid : hi - lo ≤ (pi T + sigma T) ^ 2 := by
            rw [hpart.2.1]
            exact sum_nonPNode_sublist_le_sq q.isPSA hhv (fun _ hp => hp) (le_refl _) hu_spec
          obtain ⟨hnd, hmem, hcost⟩ := hpsa_sub lo hi (le_of_lt hrg.1) hhi_T hwid hcomp
          exact ⟨hnd, hmem, by omega⟩
        | some symIdx =>
          rcases symIdx with ⟨sym, idx⟩
          rw [huChild] at hu_spec
          obtain ⟨hidx_ct, hsym_ct, hpnode_idx, huniq_idx⟩ := hu_spec
          have hidx : idx < cs.size := by omega
          have hsym_idx : cs[idx].1 = sym := by simpa [ct_cs] using hsym_ct
          have hct_get : ct_cs[idx]'hidx_ct = (cs[idx].1, cs[idx].2.toTrayTree.toCompactTrie) := by
            simp [ct_cs]
          have hidx_bounds := hpart.2.2.1 idx hidx_ct
          rw [hct_get, cs[idx].2.psaLo_toCompactTrie, cs[idx].2.psaHi_toCompactTrie] at hidx_bounds
          simp only [CostM.val_bind, CostM.cost_bind, val_arrRead, cost_arrRead, cost_tick,
            dite_eq_left_of_eq_true (eq_true hidx)]
          by_cases heq_sym : prevP[d]! = sym
          · have hbeq : (prevP[d]! == sym) = true := beq_iff_eq.mpr heq_sym
            simp only [hbeq, ↓reduceIte]
            have hchild_comp : ∀ r, r < T.length → IsPPMOccurrence T P q.psaArr[r]! →
                cs[idx].2.psaLo ≤ r ∧ r < cs[idx].2.psaHi := by
              intro r hr_T hoc
              obtain ⟨j, hj, h1, h2, hjsym⟩ := hocc_child_sym r hr_T hoc
              have hjeq : j = idx := by
                rcases lt_trichotomy j idx with hlt | heq | hgt
                · exact absurd (hjsym.trans (heq_sym.trans hsym_idx.symm))
                    (ne_of_lt (hcs_lt j idx hj hidx hlt))
                · exact heq
                · exact absurd ((hsym_idx.trans heq_sym.symm).trans hjsym.symm)
                    (ne_of_lt (hcs_lt idx j hidx hj hgt))
              subst hjeq; exact ⟨h1, h2⟩
            have hd_lt_c : d < cs[idx].2.depth := by
              have := (hch_val _ (hct_get ▸ List.getElem_mem hidx_ct)).1
              rwa [cs[idx].2.depth_toCompactTrie] at this
            have hdesc := hdescend_child idx hidx (hsym_idx.trans heq_sym.symm) hchild_comp
            refine ⟨hdesc.1, hdesc.2.1, ?_⟩
            have hc := hdesc.2.2
            have htarget_ge : d + 1 ≤ min prevP.size cs[idx].2.depth := by omega
            have htarget_le : min prevP.size cs[idx].2.depth ≤ prevP.size := min_le_left _ _
            rw [hmin_d]; omega
          · have hbeq : (prevP[d]! == sym) = false := beq_false_of_ne heq_sym
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            by_cases hlt_sym : prevP[d]! < sym
            · simp only [hlt_sym, ↓reduceIte]
              have hnonp_left : ∀ pair ∈ ct_cs.take idx,
                  pair.2.isPNode (max (sigma T) (pi T)) = false := by
                intro pair hpm
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hpm
                rw [List.length_take] at hj
                have hj_lt : j < ct_cs.length := by omega
                rw [List.getElem_take]
                cases hpn : ct_cs[j].2.isPNode (max (sigma T) (pi T)) with
                | false => rfl
                | true => have := huniq_idx j hj_lt hpn; omega
              have hwid : cs[idx].2.psaLo - lo ≤ (pi T + sigma T) ^ 2 := by
                rw [hidx_bounds.2.2.1]
                exact sum_nonPNode_sublist_le_sq q.isPSA hhv
                  (fun _ hp => List.mem_of_mem_take hp) (by rw [List.length_take]; omega) hnonp_left
              have hleft_comp : ∀ r, r < T.length → IsPPMOccurrence T P q.psaArr[r]! →
                  lo ≤ r ∧ r < cs[idx].2.psaLo := by
                intro r hr_T hoc
                obtain ⟨j, hj, h1, h2, hjsym⟩ := hocc_child_sym r hr_T hoc
                have hj_lt_idx : j < idx := by
                  rcases lt_trichotomy j idx with hlt | rfl | hgt
                  · exact hlt
                  · exact absurd (hjsym.symm.trans hsym_idx) heq_sym
                  · have := hcs_lt idx j hidx hj hgt
                    rw [hsym_idx, hjsym] at this
                    exact absurd (lt_trans hlt_sym this) (lt_irrefl _)
                have hord := hpart.2.2.2.2 j idx (by omega) hidx_ct hj_lt_idx
                have hget_j : ct_cs[j]'(by omega) =
                  (cs[j].1, cs[j].2.toTrayTree.toCompactTrie) := by
                  simp [ct_cs]
                rw [hget_j, hct_get, cs[j].2.psaHi_toCompactTrie,
                  cs[idx].2.psaLo_toCompactTrie] at hord
                exact ⟨(hcomp r hr_T hoc).1, lt_of_lt_of_le h2 hord⟩
              have hlo_le : cs[idx].2.psaLo ≤ T.length := by
                have hcv_c_rg := (hch_val _ (hct_get ▸ List.getElem_mem hidx_ct)).2.1.range_valid.1
                rw [cs[idx].2.psaLo_toCompactTrie, cs[idx].2.psaHi_toCompactTrie] at hcv_c_rg
                omega
              obtain ⟨hnd, hmem, hcost⟩ := hpsa_sub lo cs[idx].2.psaLo hidx_bounds.1 hlo_le hwid
                hleft_comp
              exact ⟨hnd, hmem, by omega⟩
            · simp only [hlt_sym, ↓reduceIte]
              have hgt_sym : sym < prevP[d]! :=
                lt_of_le_of_ne (not_lt.mp hlt_sym) (Ne.symm heq_sym)
              have hnonp_right : ∀ pair ∈ ct_cs.drop (idx + 1),
                  pair.2.isPNode (max (sigma T) (pi T)) = false := by
                intro pair hpm
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hpm
                rw [List.length_drop] at hj
                have hj_lt : idx + 1 + j < ct_cs.length := by omega
                rw [List.getElem_drop]
                cases hpn : ct_cs[idx + 1 + j].2.isPNode (max (sigma T) (pi T)) with
                | false => rfl
                | true => have := huniq_idx (idx + 1 + j) hj_lt hpn; omega
              have hwid : hi - cs[idx].2.psaHi ≤ (pi T + sigma T) ^ 2 := by
                rw [hidx_bounds.2.2.2]
                exact sum_nonPNode_sublist_le_sq q.isPSA hhv
                  (fun _ hp => List.mem_of_mem_drop hp) (by rw [List.length_drop]; omega)
                  hnonp_right
              have hright_comp : ∀ r, r < T.length → IsPPMOccurrence T P q.psaArr[r]! →
                  cs[idx].2.psaHi ≤ r ∧ r < hi := by
                intro r hr_T hoc
                obtain ⟨j, hj, h1, h2, hjsym⟩ := hocc_child_sym r hr_T hoc
                have hidx_lt_j : idx < j := by
                  rcases lt_trichotomy idx j with hlt | rfl | hgt
                  · exact hlt
                  · exact absurd (hjsym.symm.trans hsym_idx) heq_sym
                  · have := hcs_lt j idx hj hidx hgt
                    rw [hsym_idx, hjsym] at this
                    exact absurd (lt_trans hgt_sym this) (lt_irrefl _)
                have hord := hpart.2.2.2.2 idx j hidx_ct (by omega) hidx_lt_j
                have hget_j : ct_cs[j]'(by omega) =
                  (cs[j].1, cs[j].2.toTrayTree.toCompactTrie) := by
                  simp [ct_cs]
                rw [hget_j, hct_get, cs[j].2.psaLo_toCompactTrie,
                  cs[idx].2.psaHi_toCompactTrie] at hord
                exact ⟨le_trans hord h1, (hcomp r hr_T hoc).2⟩
              obtain ⟨hnd, hmem, hcost⟩ := hpsa_sub cs[idx].2.psaHi hi hidx_bounds.2.1 hhi_T hwid
                hright_comp
              exact ⟨hnd, hmem, by omega⟩

/-- **Full Section 4 PPM query algorithm (`main.tex:446-479`)**:
1. Computes `prev(P)` and `spe(P)` in `O(m)` time using the two preallocated `O(|Π|)` buckets
   (restoring both buckets to all zeros).
2. Matches the root prefix `[0, min m root.depth)`.
3. Calls `trayDescendM` to report all parameterized occurrences of `P` in `T`. -/
def pstrayQueryM {K U : ℕ} {T : List (PSym (Fin K) (Fin U))}
    (q : QueryPSTray K U T) (P : Array (PSym (Fin K) (Fin U))) :
    CostM (Array ℕ × Array ℕ × Array ℕ) := do
  let (prevP, prevBk') ← computePrevM K P q.prevBucket
  let (speP, speBk') ← computeSpeM K P q.speBucket
  let target := min prevP.size q.tree.depth
  let ok ← matchEdgeM q.prevT prevP q.tree.repLeaf 0 target
  let occs ←
    if ok then
      trayDescendM q.prevT prevP speP q.psaArr q.lcpTree q.staticDict q.piVal q.tree
    else
      pure #[]
  pure (occs, prevBk', speBk')

/-- Exact specification of `pstrayQueryM`: reports all PPM occurrences of any nonempty pattern `P`
without duplicates, restores both buckets to all zeros, and runs in
`≤ 44 * m + 136 * (Nat.log 2 (π + σ) + 1) + 3 * occ + 47` RAM steps (`O(m + log(π + σ) + occ)`).
-/
theorem pstrayQueryM_spec {K U : ℕ} {T : List (PSym (Fin K) (Fin U))} {dollar : Fin U}
    (hend : HasEndMarker T dollar) (q : QueryPSTray K U T)
    (P : Array (PSym (Fin K) (Fin U))) (hP : 0 < P.size) :
    let res := pstrayQueryM q P
    res.val.1.toList.Nodup ∧
    (∀ pos, pos ∈ res.val.1.toList ↔ IsPPMOccurrence T P.toList pos) ∧
    res.val.2.1.size = K ∧ (∀ i, i < K → res.val.2.1[i]! = 0) ∧
    res.val.2.2.size = K ∧ (∀ i, i < K → res.val.2.2[i]! = 0) ∧
    res.cost ≤
      44 * P.size + 136 * (Nat.log 2 (pi T + sigma T) + 1) + 3 * res.val.1.size + 47 := by
  have hprev := computePrevM_spec K P q.prevBucket q.prevBucket_size q.prevBucket_zero
  have hspe := computeSpeM_spec K P q.speBucket q.speBucket_size q.speBucket_zero
  set prevP := (computePrevM K P q.prevBucket).val.1
  set speP := (computeSpeM K P q.speBucket).val.1
  have hprevP_sz : prevP.size = P.size := by
    rw [← Array.length_toList, hprev.1, length_prevEncode, Array.length_toList]
  have hroot_lo : q.tree.psaLo = 0 := by
    rw [← q.tree.psaLo_toCompactTrie]; exact q.validTree.lo_eq
  have hroot_hi : q.tree.psaHi = T.length := by
    rw [← q.tree.psaHi_toCompactTrie]; exact q.validTree.hi_eq
  have hroot_rep_len : q.tree.depth ≤ (prevEncode (T.drop q.tree.repLeaf)).length := by
    obtain ⟨r0, hr0_1, hr0_2, hr0_eq⟩ := q.validTree.repLeaf_mem
    have := (q.validTree.common_prefix r0 hr0_1 hr0_2).1
    rw [q.tree.depth_toCompactTrie, hr0_eq, q.tree.repLeaf_toCompactTrie] at this
    exact this
  set target := min prevP.size q.tree.depth
  have hme := matchEdgeM_spec q.prevT_eq (prevP := prevP) (repLeaf := q.tree.repLeaf)
    (pos := 0) (target := target) (Nat.zero_le _) (min_le_left _ _)
    (le_trans (min_le_right _ _) hroot_rep_len)
  have hlog2 := log2_sq_add_one_le (pi T + sigma T)
  have hP_list : 0 < P.toList.length := by simpa using hP
  dsimp only [pstrayQueryM]
  simp only [CostM.val_bind, CostM.cost_bind]
  cases hok : (matchEdgeM q.prevT prevP q.tree.repLeaf 0 target).val with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, CostM.val_bind, CostM.cost_bind,
      CostM.val_pure, CostM.cost_pure]
    have hnot_all : ¬ ∀ t, 0 ≤ t → t < target →
        prevP[t]? = (prevEncode (T.drop q.tree.repLeaf))[t]? := by
      rw [← hme.1, hok]; decide
    push Not at hnot_all
    obtain ⟨t, _, ht2, hne_t⟩ := hnot_all
    have hno_r := no_occ_of_mismatch hP_list hprev.1 q.validTree q.tree.depth_toCompactTrie
      q.tree.repLeaf_toCompactTrie (lt_of_lt_of_le ht2 (min_le_left _ _))
      (lt_of_lt_of_le ht2 (min_le_right _ _)) hne_t
    have hno : ∀ p0, ¬ IsPPMOccurrence T P.toList p0 := by
      intro p0 hoc
      have hp0_lt : p0 < T.length := ((isPPMOccurrence_iff_prevEncode_prefix hP_list).mp hoc).1
      obtain ⟨r, hr_lt, hr_eq⟩ := q.isPSA.exists_getElem_eq hp0_lt
      have hr_T : r < T.length := by rwa [q.isPSA.length_eq] at hr_lt
      have hr_pos : q.psaArr.toList[r]! = p0 := by
        rw [getElem!_pos q.psaArr.toList r hr_lt]; exact hr_eq
      exact hno_r r (Nat.zero_le _) hr_T (hr_pos.symm ▸ hoc)
    refine ⟨List.nodup_nil, fun pos => ⟨fun h => (by cases h), fun hoc => absurd hoc (hno pos)⟩,
      hprev.2.1, hprev.2.2.1, hspe.2.1, hspe.2.2.1, ?_⟩
    have hc1 := hprev.2.2.2
    have hc2 := hspe.2.2.2
    have hc3 := hme.2
    have ht_le : target ≤ P.size := by omega
    dsimp only [prevP, speP, target] at hc3 ht_le ⊢
    omega
  | true =>
    simp only [↓reduceIte, CostM.val_bind, CostM.cost_bind, CostM.val_pure, CostM.cost_pure]
    have hmatch0 : ∀ t, t < min prevP.size q.tree.depth →
        prevP[t]! = (prevEncode (T.drop q.tree.repLeaf))[t]! := fun t ht => by
      have hq := hme.1.mp hok t (Nat.zero_le _) ht
      have htP : t < prevP.size := lt_of_lt_of_le ht (min_le_left _ _)
      have htT : t < (prevEncode (T.drop q.tree.repLeaf)).length :=
        lt_of_lt_of_le ht (le_trans (min_le_right _ _) hroot_rep_len)
      rw [Array.getElem?_eq_getElem htP, List.getElem?_eq_getElem htT] at hq
      rw [getElem!_pos prevP t htP, getElem!_pos _ t htT]
      exact Option.some.inj hq
    have hv_root : ValidPSTree T q.psaArr.toList q.tree.psaLo q.tree.psaHi
        q.tree.toTrayTree.toCompactTrie := by
      rw [hroot_lo, hroot_hi]; exact q.validTree
    have hcomp0 : ∀ r, r < T.length → IsPPMOccurrence T P.toList q.psaArr[r]! →
        q.tree.psaLo ≤ r ∧ r < q.tree.psaHi := fun r hr _ => by
      rw [hroot_lo, hroot_hi]; exact ⟨Nat.zero_le _, hr⟩
    have hdesc := trayDescendM_spec hend hP_list q hprev.1 hspe.1 q.tree hv_root q.validTray
      hmatch0 hcomp0
    refine ⟨hdesc.1, hdesc.2.1, hprev.2.1, hprev.2.2.1, hspe.2.1, hspe.2.2.1, ?_⟩
    have hc1 := hprev.2.2.2
    have hc2 := hspe.2.2.2
    have hc3 := hme.2
    have hc4 := hdesc.2.2
    have ht_le : target ≤ P.size := by omega
    dsimp only [prevP, speP, target] at hc3 hc4 hprevP_sz ht_le ⊢
    omega

/-- **Theorem 1 (`main.tex:476-479`)**:
Suppose `|Π| = K ≤ c₁ * n + 1` (i.e. `|Π| = O(n)`). For any `$`-terminated text `T` of length `n`,
there exists a `QueryPSTray` occupying `≤ (41 + 2 * c₁) * n + 17` (`O(n)`) words of space that
answers every nonempty PPM query `P` of length `m` in
`≤ 44 * m + 136 * (Nat.log 2 (π + σ) + 1) + 3 * occ + 47` (`O(m + log(π + σ) + occ)`)
deterministic RAM steps while returning a duplicate-free list of all occurrences and restoring
its internal buckets. -/
theorem theorem1_pstray_query {K U c₁ : ℕ} {T : List (PSym (Fin K) (Fin U))} {dollar : Fin U}
    (hend : HasEndMarker T dollar) (hK : K ≤ c₁ * T.length + 1) :
    ∃ q : QueryPSTray K U T,
      q.spaceWords ≤ (41 + 2 * c₁) * T.length + 17 ∧
      ∀ (P : Array (PSym (Fin K) (Fin U))), 0 < P.size →
        let res := pstrayQueryM q P
        res.val.1.toList.Nodup ∧
        (∀ pos, pos ∈ res.val.1.toList ↔ IsPPMOccurrence T P.toList pos) ∧
        res.val.2.1.size = K ∧ (∀ i, i < K → res.val.2.1[i]! = 0) ∧
        res.val.2.2.size = K ∧ (∀ i, i < K → res.val.2.2[i]! = 0) ∧
        res.cost ≤
          44 * P.size + 136 * (Nat.log 2 (pi T + sigma T) + 1) + 3 * res.val.1.size + 47 := by
  let tray := buildPSTrayRef hend
  let st := (buildLcpSegTreeM tray.plcpArr).val
  have hst : st.ValidFor (plcp T tray.psaArr.toList) := by
    have h := (buildLcpSegTreeM_spec tray.plcpArr).1
    rwa [tray.plcp_eq] at h
  obtain ⟨d, hd_space, hd_cost, hd_mem, hd_not_mem⟩ :=
    exists_staticRankDict_of_nodup (U := U) (keys := sortedStatics T) (nodup_sortedStatics T)
  let q : QueryPSTray K U T := {
    prevT := tray.prevT
    psaArr := tray.psaArr
    plcpArr := tray.plcpArr
    lcpTree := st
    tree := QueryTrayTree.ofTrayTree tray.tree
    staticDict := d
    piVal := pi T
    prevBucket := Array.replicate K 0
    speBucket := Array.replicate K 0
    prevT_eq := tray.prevT_eq
    isPSA := tray.isPSA
    plcp_eq := tray.plcp_eq
    validLcpTree := hst
    validTree := by rw [QueryTrayTree.toTrayTree_ofTrayTree]; exact tray.validTree
    validTray := by rw [QueryTrayTree.toTrayTree_ofTrayTree]; exact tray.validTray
    staticDict_space := hd_space
    staticDict_cost := hd_cost
    staticDict_mem := hd_mem
    staticDict_not_mem := hd_not_mem
    piVal_eq := rfl
    prevBucket_size := by simp
    prevBucket_zero := fun i hi => by
      rw [getElem!_pos (Array.replicate K 0) i (by simp [hi])]; simp
    speBucket_size := by simp
    speBucket_zero := fun i hi => by
      rw [getElem!_pos (Array.replicate K 0) i (by simp [hi])]; simp
  }
  exact ⟨q, q.spaceWords_le hend hK, fun P hP => pstrayQueryM_spec hend q P hP⟩

end QueryAlgorithm

end Papers.arxiv_2012_10092
