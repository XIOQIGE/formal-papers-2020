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

public import Papers.arxiv_2012_10092.PFuncBuild
public import Papers.arxiv_2012_10092.Query
import Mathlib.Tactic.Ring

/-!
# Section 5 Stage 6 & Theorem 2: Linear-Time Construction of `PSTray(T)` from `PSTree(T)`

This module completes the linear-time deterministic RAM construction of the parameterized suffix
tray `PSTray(T)` from `PSTree(T)` (`arXiv:2012.10092`, Section 5, `main.tex:542-628`):

* **Stage 6 (`fillPArraysAuxM`)**: Single DFS over the Stage-3 `AnnotatedTrie` filling the
  `π + σ`-word p-array `A(prev(v))` at every branching p-node using Lemmas 5 and 6
  (`spe_last_eq_of_prev_last`, `spe_eq_pFuncToSpe_getElem`) and the Stage-4/5 p-function table
  (`computePFuncsM`) in `O(n)` total time.
* **Theorem 2 (`theorem2_pstray_construction`, `main.tex:624-628`)**: Combines Stages 1–6
  (`rankAlphabetAndPrevM`, `extractPsaPlcpM`, `buildLcpSegTreeM`, `annotatePNodesM`,
  `computePFuncsM`, `fillPArraysAuxM`) into `buildPSTrayM` constructing a fully verified
  `PSTray (Fin K) (Fin U) T.toList` and `LcpSegTree` in `O((c₁ + c₂ + 1) * n)` deterministic RAM
  steps when `K ≤ (n + 1) ^ c₁` and `U ≤ (n + 1) ^ c₂`.
* **End-to-End Integration & Joint Non-Vacuity Witness**: Connects `buildPSTrayM` to
  `QueryPSTray` (Theorem 1) and instantiates all standing hypotheses, lemmas, and both main
  theorems on the Figure 2 text `T = zAxAyyxyAxxy$` (`n = 13, σ = 2, π = 3`) with a concrete
  multi-occurrence pattern `P = yAx`.

## Main definitions

* `Papers.arxiv_2012_10092.fillPArraysAuxM`: Stage-6 p-array population DFS.
* `Papers.arxiv_2012_10092.buildPSTrayM`: full Section 5 construction (`PSTree → PSTray`).

## Main results

* `Papers.arxiv_2012_10092.theorem2_pstray_construction`: Theorem 2 (`main.tex:624-628`).
* `Papers.arxiv_2012_10092.theorem2_build_query_pstray`: end-to-end construction of a queryable
  `QueryPSTray` supporting Theorem 1 queries.
* `Papers.arxiv_2012_10092.figure2_end_to_end_witness`: joint non-vacuity witness on Figure 2.
-/

public section

namespace Papers.arxiv_2012_10092

/-! ## Stage 6: Filling Branching P-Node P-Arrays via Lemmas 5 & 6 -/

section Stage6PArrays

/-- Representative leaf starting position of an `AnnotatedTrie` node in `O(1)` time. -/
@[expose] def AnnotatedTrie.repLeaf {β : Type*} : AnnotatedTrie β → ℕ
  | .leaf pos _ _ _ => pos
  | .internal _ rep _ _ _ _ _ _ _ _ _ => rep

theorem AnnotatedTrie.repLeaf_eq {β : Type*} (u : AnnotatedTrie β) :
    u.repLeaf = u.toCompactTrie.repLeaf := by
  cases u <;> simp [AnnotatedTrie.repLeaf, AnnotatedTrie.toCompactTrie_leaf,
    AnnotatedTrie.toCompactTrie_internal]

/-- Fill contiguous array slots `[start, start + rem)` with `val` in `rem + 1` RAM steps. -/
def fillRangeLoopM (val : Option ℕ) :
    ℕ → ℕ → Array (Option ℕ) → CostM (Array (Option ℕ))
  | _, 0, arr => tick 1 >>= fun _ => pure arr
  | pos, rem + 1, arr => do
    let arr' ← arrWrite arr pos val
    fillRangeLoopM val (pos + 1) rem arr'

/-- Populate a single branching p-node's p-array by iterating over its outgoing edges using
Lemmas 5 & 6 (`main.tex:553-576`). -/
def fillPArrayChildrenM {U : ℕ} (paramRanks staticRanks pFuncRow : Array ℕ)
    (piVal d ml dc : ℕ) :
    ℕ → List (PrevSym (Fin U) × AnnotatedTrie (Fin U)) → Array (Option ℕ) →
    CostM (Array (Option ℕ))
  | _, [], arr => tick 1 >>= fun _ => pure arr
  | childIdx, (sym, ch) :: rest, arr => do
    let arr' ←
      match sym with
      | .static _ => do
        let s ← arrRead staticRanks (ch.repLeaf + d)
        arrWrite arr (piVal + s) (some childIdx)
      | .dist k =>
        if k == 0 then
          fillRangeLoopM (some childIdx) dc (piVal - dc) arr
        else do
          let rIn ← arrRead paramRanks (ml + d - k)
          let rSpe ← arrRead pFuncRow rIn
          arrWrite arr rSpe (some childIdx)
    fillPArrayChildrenM paramRanks staticRanks pFuncRow piVal d ml dc (childIdx + 1) rest arr'

/-- Stage 6 DFS converting an `AnnotatedTrie` into a fully populated `TrayTree` with verified
p-arrays at all branching p-nodes in `O(n)` total RAM time. -/
def fillPArraysAuxM {U : ℕ} (paramRanks staticRanks : Array ℕ)
    (pFuncArr : Array (Array ℕ)) (distCount : Array ℕ) (piVal sigmaVal : ℕ) :
    AnnotatedTrie (Fin U) → CostM (TrayTree (Fin U))
  | .leaf pos lo d _ => tick 1 >>= fun _ => pure (.leaf pos lo d)
  | .internal d rep lo hi _ ml isP isBr bId uChild cs => do
    tick 1
    let pArr ←
      if isBr then
        match bId with
        | some b => do
          let initArr ← arrReplicate (piVal + sigmaVal) (none : Option ℕ)
          let pRow ← arrRead pFuncArr b
          let dc ← arrRead distCount b
          let filled ← fillPArrayChildrenM paramRanks staticRanks pRow piVal d ml dc 0 cs initArr
          pure (some filled)
        | none => tick 1 >>= fun _ => pure none
      else
        tick 1 >>= fun _ => pure none
    let trayCs ← go paramRanks staticRanks pFuncArr distCount piVal sigmaVal cs
    pure (.internal d rep lo hi isP isBr pArr uChild trayCs)
where
  /-- Recursive child-edge conversion preserving edge order without list reversal. -/
  go (paramRanks staticRanks : Array ℕ) (pFuncArr : Array (Array ℕ)) (distCount : Array ℕ)
      (piVal sigmaVal : ℕ) :
      List (PrevSym (Fin U) × AnnotatedTrie (Fin U)) →
      CostM (List (PrevSym (Fin U) × TrayTree (Fin U)))
    | [] => tick 1 >>= fun _ => pure []
    | (sym, c) :: rest => do
      let tc ← fillPArraysAuxM paramRanks staticRanks pFuncArr distCount piVal sigmaVal c
      let tRest ← go paramRanks staticRanks pFuncArr distCount piVal sigmaVal rest
      tick 1
      pure ((sym, tc) :: tRest)

/-! ### Mathematical Bridge Lemmas for Stage 6 (Lemmas 5 & 6) -/

private theorem fillRangeLoopM_getElem? (val : Option ℕ) :
    ∀ (rem pos : ℕ) (arr : Array (Option ℕ)),
      let res := fillRangeLoopM val pos rem arr
      res.val.size = arr.size ∧
      (∀ j, j < arr.size →
        res.val[j]? = if pos ≤ j ∧ j < pos + rem then some val else arr[j]?) ∧
      res.cost ≤ rem + 1 := by
  intro rem
  induction rem with
  | zero =>
    intro pos arr
    simp only [fillRangeLoopM, CostM.val_bind, CostM.cost_bind, cost_tick, CostM.val_pure,
      CostM.cost_pure]
    refine ⟨trivial, fun j _ => ?_, by omega⟩
    have hnot : ¬(pos ≤ j ∧ j < pos + 0) := by omega
    simp only [hnot, ↓reduceIte]
  | succ rem' ih =>
    intro pos arr
    simp only [fillRangeLoopM, CostM.val_bind, CostM.cost_bind, val_arrWrite, cost_arrWrite]
    have hrec := ih (pos + 1) (arr.setIfInBounds pos val)
    refine ⟨by simpa using hrec.1, fun j hj => ?_, by have := hrec.2.2; omega⟩
    have hj' : j < (arr.setIfInBounds pos val).size := by rw [Array.size_setIfInBounds]; exact hj
    rw [hrec.2.1 j hj']
    by_cases h1 : pos + 1 ≤ j ∧ j < pos + 1 + rem'
    · have h2 : pos ≤ j ∧ j < pos + (rem' + 1) := by omega
      simp [h1, h2]
    · simp only [h1, ↓reduceIte]
      by_cases heq : pos = j
      · subst heq
        have h2 : pos ≤ pos ∧ pos < pos + (rem' + 1) := by omega
        simp only [h2]
        rw [Array.getElem?_eq_getElem hj']
        congr 1
        exact Array.getElem_setIfInBounds_self hj'
      · have h2 : ¬(pos ≤ j ∧ j < pos + (rem' + 1)) := by omega
        simp only [h2, ↓reduceIte]
        rw [Array.getElem?_eq_getElem hj', Array.getElem?_eq_getElem hj]
        congr 1
        exact Array.getElem_setIfInBounds_ne hj heq

/-- Helper: fresh parameter slot (`distinctParamCount v_ml ≤ r`) always maps to `.dist 0`. -/
private theorem slotSym_fresh {K U : ℕ} {v v_ml : List (PSym (Fin K) (Fin U))} {d r : ℕ}
    (hvml_len : v_ml.length = d)
    (hprev : prevEncode v_ml = prevEncode v)
    (hr : distinctParamCount v_ml ≤ r) (hcard : r < Fintype.card (Fin K)) :
    (prevEncode (speEncode v ++ [.param (nthParam r hcard)]))[d]? = some (.dist 0) := by
  have hspe : speEncode v = speEncode v_ml := (prevEncode_eq_iff_speEncode_eq.mp hprev).symm
  rw [hspe, prevEncode_speEncode_append_param_fresh v_ml hcard hr]
  have hlen : (prevEncode v_ml).length = d := by rw [length_prevEncode, hvml_len]
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self, List.getElem?_cons_zero]

/-- Helper: parameter slot `r < distinctParamCount v_ml` maps to `.dist k` with `1 ≤ k ≤ d` and
`v_ml[d - k] = .param (distinctParamsInOrder v_ml)[r]`. -/
private theorem slotSym_pos_of_lt {K U : ℕ} {v v_ml : List (PSym (Fin K) (Fin U))} {d r : ℕ}
    (hvml_len : v_ml.length = d) (hprev : prevEncode v_ml = prevEncode v)
    (hr : r < distinctParamCount v_ml) (hcard : r < Fintype.card (Fin K)) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (hkd : k ≤ d),
      (prevEncode (speEncode v ++ [.param (nthParam r hcard)]))[d]? = some (.dist k) ∧
      v_ml[d - k]'(by omega) =
        .param ((distinctParamsInOrder v_ml)[r]'(by rwa [length_distinctParamsInOrder])) := by
  have hspe : speEncode v = speEncode v_ml := (prevEncode_eq_iff_speEncode_eq.mp hprev).symm
  rw [hspe]
  set a : Fin K := nthParam r hcard
  set x : Fin K := (distinctParamsInOrder v_ml)[r]'(by rwa [length_distinctParamsInOrder])
  set s := speEncode v_ml ++ [.param a]
  have hs_len : s.length = d + 1 := by simp [s, length_speEncode, hvml_len]
  have hx_mem : PSym.param x ∈ v_ml :=
    mem_distinctParamsInOrder_iff.mp (List.getElem_mem (by rwa [length_distinctParamsInOrder]))
  obtain ⟨i, hi_vml, hi_eq⟩ := List.mem_iff_getElem.mp hx_mem
  have hspe_i : s[i]'(by omega) = .param a := by
    rw [List.getElem_append_left (by rw [length_speEncode]; exact hi_vml)]
    obtain ⟨hlt_i, hspe_eq⟩ := getElem_speEncode_param v_ml hi_vml hi_eq
    rw [hspe_eq]
    have hidx_x : (distinctParamsInOrder v_ml).idxOf x = r :=
      (nodup_distinctParamsInOrder v_ml).idxOf_getElem r (by rwa [length_distinctParamsInOrder])
    dsimp only [a]; rw [nthParam_fin, nthParam_fin]; congr 1; exact Fin.ext hidx_x
  have hnot_none : lastParamPosBefore s a d ≠ none := by
    intro hnone
    exact (lastParamPosBefore_eq_none_iff.mp hnone) i (by omega) (by omega) hspe_i
  obtain ⟨j, hj_lp⟩ := Option.ne_none_iff_exists'.mp hnot_none
  obtain ⟨hj_lt, _, hsj, _⟩ := lastParamPosBefore_eq_some_iff.mp hj_lp
  have hsd : s[d]'(by omega) = .param a := by
    simp [s, length_speEncode, hvml_len]
  have hprev_d : (prevEncode s)[d]? = some (.dist (d - j)) := by
    rw [List.getElem?_eq_getElem (by rw [length_prevEncode, hs_len]; omega), getElem_prevEncode,
      prevSymAt_param_some s (by omega) hsd hj_lp]
  have hsj_spe : (speEncode v_ml)[j]'(by rw [length_speEncode]; omega) = .param a := by
    dsimp only [s] at hsj
    rwa [List.getElem_append_left (by rw [length_speEncode, hvml_len]; exact hj_lt)] at hsj
  have hvml_j : v_ml[j]'(by omega) = .param x := by
    cases h : v_ml[j]'(by omega) with
    | static c =>
      rw [getElem_speEncode_static v_ml (by omega) h] at hsj_spe; cases hsj_spe
    | param y =>
      obtain ⟨hy_card, hspe_y⟩ := getElem_speEncode_param v_ml (by omega) h
      rw [hspe_y] at hsj_spe
      have hidx_eq : (distinctParamsInOrder v_ml).idxOf y = r :=
        nthParam_injective _ _ (PSym.param.inj hsj_spe)
      have hy_dp : y ∈ distinctParamsInOrder v_ml := by
        rw [mem_distinctParamsInOrder_iff, ← h]; exact List.getElem_mem _
      have hy_get := List.getElem_idxOf (List.idxOf_lt_length_of_mem hy_dp)
      congr 1
      dsimp only [x]; simp only [← hidx_eq]; exact hy_get.symm
  refine ⟨d - j, by omega, by omega, hprev_d, ?_⟩
  have hsub : d - (d - j) = j := by omega
  simpa only [hsub] using hvml_j

/-- Helper: for any `k_d > 0` arising as `(prevEncode (T.drop chRep))[d]? = some (.dist k_d)` with
`(prevEncode (T.drop chRep)).take d = prevEncode v_ml`, Lemmas 5 & 6 identify `T[ml + d - k_d]`
as a parameter `y` in `v_ml` whose `spe`-rank `rSpe` is the UNIQUE parameter slot mapping to
`some (.dist k_d)`. -/
private theorem stage6_dist_pos_slot {K U : ℕ} {T : List (PSym (Fin K) (Fin U))}
    {d rep ml chRep k_d : ℕ}
    (hml : ml + d ≤ T.length) (hrep_len : rep + d ≤ T.length)
    (hprev_ml : (prevEncode (T.drop ml)).take d = (prevEncode (T.drop rep)).take d)
    (hprev_ch : (prevEncode (T.drop chRep)).take d = (prevEncode (T.drop rep)).take d)
    (hk_pos : 0 < k_d)
    (hnext : (prevEncode (T.drop chRep))[d]? = some (.dist k_d)) :
    let v := (T.drop rep).take d
    let v_ml := (T.drop ml).take d
    ∃ (hk_le : k_d ≤ d) (y : Fin K),
      T[ml + d - k_d]'(by omega) = .param y ∧
      PSym.param y ∈ v_ml ∧
      let rSpe := (distinctParamsInOrder v_ml).idxOf y
      rSpe < distinctParamCount v_ml ∧
      ∀ (r : ℕ) (hcard : r < Fintype.card (Fin K)),
        ((prevEncode (speEncode v ++ [.param (nthParam r hcard)]))[d]? = some (.dist k_d)) ↔
          r = rSpe := by
  intro v v_ml
  have hv_len : v.length = d := by simp [v, List.length_take, List.length_drop]; omega
  have hvml_len : v_ml.length = d := by simp [v_ml, List.length_take, List.length_drop]; omega
  have hprev_ml_eq : prevEncode v_ml = prevEncode v := by
    simp only [v_ml, v, prevEncode_take, hprev_ml]
  have hd_ch : d < (prevEncode (T.drop chRep)).length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hnext; cases hnext
  have hch_len : chRep + d < T.length := by
    rw [length_prevEncode, List.length_drop] at hd_ch; omega
  have hnext_get : (prevEncode (T.drop chRep))[d]'hd_ch = .dist k_d := by
    rw [List.getElem?_eq_getElem hd_ch] at hnext; exact Option.some.inj hnext
  have hprev_ch_vml : prevEncode v_ml = prevEncode ((T.drop chRep).take d) := by
    rw [prevEncode_take, prevEncode_take, hprev_ml, hprev_ch]
  -- Apply Lemma 5 + Lemma 6 (`spe_next_eq_pFuncToSpe_of_prev_dist_pos`) to `chRep` and `v_ml`.
  have hcomb := spe_next_eq_pFuncToSpe_of_prev_dist_pos (T := T) (v := v_ml) (i := chRep)
    (by omega) (by simpa [hvml_len] using hprev_ch_vml) hk_pos (by simpa [hvml_len] using hnext_get)
  have hk_le : k_d ≤ d := by simpa [hvml_len] using hcomb.1
  -- The `(d - k_d)`-th symbol of `s_ch = (T.drop chRep).take (d + 1)` is a `.param`, hence so is
  -- `v_ml[d - k_d] = T[ml + d - k_d]` because `spe(v_ml) = spe((T.drop chRep).take d)`.
  set s_ch := (T.drop chRep).take (d + 1)
  have hs_ch_len : s_ch.length = d + 1 := by simp [s_ch, List.length_take, List.length_drop]; omega
  have hspe_ch_d : (speEncode s_ch)[d]'(by rw [length_speEncode, hs_ch_len]; omega) =
      pFuncToSpe v_ml (T[ml + d - k_d]'(by omega)) := by
    have h1 := hcomb.2
    simp only [hvml_len] at h1
    -- Both sides equal `(speEncode v_ml)[d - k_d]` by Lemma 5 + Lemma 6!
    have hlem5 := spe_last_eq_of_prev_last (s := s_ch) (by omega) (by
      have htk := prevEncode_take (T.drop chRep) (d + 1)
      have hg := congrArg (fun l => l[d]?) htk
      rw [List.getElem?_eq_getElem (by rw [length_prevEncode, hs_ch_len]; omega),
        List.getElem?_take_of_lt (Nat.lt_succ_self d),
        List.getElem?_eq_getElem hd_ch, hnext_get] at hg
      simpa only [hs_ch_len, Nat.add_sub_cancel] using Option.some.inj hg)
    have hspe_eq : (speEncode s_ch)[d]'(by rw [length_speEncode, hs_ch_len]; omega) =
        (speEncode v_ml)[d - k_d]'(by rw [length_speEncode, hvml_len]; omega) := by
      have h5 : (speEncode s_ch)[d]'(by rw [length_speEncode, hs_ch_len]; omega) =
          (speEncode s_ch)[d - k_d]'(by rw [length_speEncode, hs_ch_len]; omega) := by
        simpa only [hs_ch_len, Nat.add_sub_cancel] using hlem5.2
      rw [h5]
      have hpref_spe : (speEncode s_ch).take d = speEncode v_ml := by
        rw [← speEncode_take, show s_ch.take d = (T.drop chRep).take d by
          simp [s_ch, List.take_take]]
        exact (prevEncode_eq_iff_speEncode_eq.mp hprev_ch_vml).symm
      have hg := congrArg (fun l => l[d - k_d]?) hpref_spe
      rw [List.getElem?_take_of_lt (by omega),
        List.getElem?_eq_getElem (by rw [length_speEncode, hs_ch_len]; omega),
        List.getElem?_eq_getElem (by rw [length_speEncode, hvml_len]; omega)] at hg
      exact Option.some.inj hg
    rw [hspe_eq]
    have h6 := spe_eq_pFuncToSpe_getElem (T := T) (v := v_ml) (i := ml) (k := k_d)
      (by omega) (by simp [v_ml, hvml_len]) hk_pos (by omega)
    simpa only [hvml_len] using h6
  -- Show `T[ml + d - k_d]` is `.param y` (since `s_ch[d]` is a `.param`).
  have hsch_d_param : ∃ z, s_ch[d]'(by omega) = .param z := by
    have hp := hnext_get
    rw [getElem_prevEncode] at hp
    obtain ⟨z, hz, _, _⟩ := eq_of_prevSymAt_eq_dist (by rw [List.length_drop]; omega) hp
    exact ⟨z, by rw [List.getElem_take]; exact hz⟩
  obtain ⟨z, hz_eq⟩ := hsch_d_param
  obtain ⟨hz_card, hspe_z⟩ := getElem_speEncode_param s_ch (by omega) hz_eq
  have hT_param : ∃ y, T[ml + d - k_d]'(by omega) = .param y := by
    cases hT : T[ml + d - k_d]'(by omega) with
    | param y => exact ⟨y, rfl⟩
    | static c =>
      rw [hT, pFuncToSpe_static] at hspe_ch_d
      rw [hspe_z] at hspe_ch_d; cases hspe_ch_d
  obtain ⟨y, hy_T⟩ := hT_param
  have hy_vml : PSym.param y ∈ v_ml := by
    have hget : v_ml[d - k_d]'(by omega) = .param y := by
      rw [List.getElem_take, List.getElem_drop]
      simp only [show ml + (d - k_d) = ml + d - k_d by omega]
      exact hy_T
    rw [← hget]; exact List.getElem_mem _
  set rSpe := (distinctParamsInOrder v_ml).idxOf y
  have hrSpe_lt : rSpe < distinctParamCount v_ml := by
    rw [← length_distinctParamsInOrder]
    exact List.idxOf_lt_length_of_mem (mem_distinctParamsInOrder_iff.mpr hy_vml)
  -- Show `slotSym rSpe = some (.dist k_d)`.
  obtain ⟨hrSpe_card, hpfs_y⟩ := pFuncToSpe_param hy_vml
  have hspe_ch_d' : (speEncode s_ch)[d]'(by rw [length_speEncode, hs_ch_len]; omega) =
      .param (nthParam rSpe hrSpe_card) := by
    rw [hspe_ch_d, hy_T, hpfs_y]
  have hslot_rSpe : (prevEncode (speEncode v ++ [.param (nthParam rSpe hrSpe_card)]))[d]? =
      some (.dist k_d) := by
    rw [← hspe_ch_d']
    have hprev_take_d : prevEncode (s_ch.take d) = prevEncode v := by
      rw [show s_ch.take d = (T.drop chRep).take d by
        simp [s_ch, List.take_take], prevEncode_take, hprev_ch,
        ← prevEncode_take]
    have hnext_spe := prevEncode_speEncode_append_spe_next (v := v) (P := s_ch) (i := d)
      (by omega) hprev_take_d
    rw [hnext_spe, List.take_of_length_le (by omega : s_ch.length ≤ d + 1),
      show prevEncode s_ch = (prevEncode (T.drop chRep)).take (d + 1) by
        simp [s_ch, prevEncode_take],
      List.getElem?_take_of_lt (Nat.lt_succ_self d), hnext]
  refine ⟨hk_le, y, hy_T, hy_vml, hrSpe_lt, fun r hcard => ?_⟩
  constructor
  · intro heq
    by_cases hr_lt : r < distinctParamCount v_ml
    · obtain ⟨k', hk'1, hk'd, hk'_eq, hvml_k'⟩ := slotSym_pos_of_lt hvml_len hprev_ml_eq hr_lt hcard
      rw [heq] at hk'_eq
      have hkk' : k' = k_d := PrevSym.dist.inj (Option.some.inj hk'_eq).symm
      subst hkk'
      have hvml_get : v_ml[d - k']'(by omega) = .param y := by
        rw [List.getElem_take, List.getElem_drop]
        simp only [show ml + (d - k') = ml + d - k' by omega]
        exact hy_T
      rw [hvml_get] at hvml_k'
      have hy_eq := PSym.param.inj hvml_k'
      rw [hy_eq]
      exact ((nodup_distinctParamsInOrder v_ml).idxOf_getElem r
        (by rwa [length_distinctParamsInOrder])).symm
    · have hfr := slotSym_fresh hvml_len hprev_ml_eq (by omega) hcard
      rw [hfr] at heq
      have := PrevSym.dist.inj (Option.some.inj heq)
      omega
  · rintro rfl
    have heq_p : nthParam rSpe hcard = nthParam rSpe hrSpe_card := by rw [nthParam_fin]
    rw [heq_p]; exact hslot_rSpe

private theorem fillPArrayChildrenM_spec {K U : ℕ}
    (T : Array (PSym (Fin K) (Fin U))) (p : List ℕ)
    (paramRanks staticRanks pFuncRow : Array ℕ)
    (d rep ml : ℕ) (cs : List (PrevSym (Fin U) × AnnotatedTrie (Fin U)))
    (hml : ml + d ≤ T.size) (hrep : rep + d ≤ T.size)
    (hprev_ml : (prevEncode (T.toList.drop ml)).take d = (prevEncode (T.toList.drop rep)).take d)
    (hpr_spec : ∀ (i : ℕ) (hi : i < T.size) (x : Fin K),
      T[i] = .param x → paramRanks[i]! = rankInPiT T.toList x)
    (hsr_spec : ∀ (i : ℕ) (hi : i < T.size) (c : Fin U),
      T[i] = .static c → staticRanks[i]! = rankInSigmaT T.toList c)
    (hpf_spec : ∀ (x : Fin K), PSym.param x ∈ (T.toList.drop ml).take d →
      pFuncRow[rankInPiT T.toList x]! =
        (distinctParamsInOrder ((T.toList.drop ml).take d)).idxOf x)
    (hpw_cs : (cs.map Prod.fst).Pairwise (· < ·))
    (hch_valid : ∀ pair ∈ cs,
      ValidPSTree T.toList p pair.2.toCompactTrie.psaLo pair.2.toCompactTrie.psaHi
        pair.2.toCompactTrie ∧
      (prevEncode (T.toList.drop pair.2.repLeaf)).take d =
        (prevEncode (T.toList.drop rep)).take d ∧
      (prevEncode (T.toList.drop pair.2.repLeaf))[d]? = some pair.1) :
    let v := (T.toList.drop rep).take d
    let dc := distinctParamCount ((T.toList.drop ml).take d)
    ∀ (cs' : List (PrevSym (Fin U) × AnnotatedTrie (Fin U))) (idx : ℕ)
      (arr : Array (Option ℕ)),
      cs = cs.take idx ++ cs' →
      idx + cs'.length = cs.length →
      (hsz : arr.size = pi T.toList + sigma T.toList) →
      (∀ (r : ℕ) (hr : r < pi T.toList) (hcard : r < Fintype.card (Fin K)),
        let nextSym := (prevEncode (speEncode v ++ [.param (nthParam r hcard)]))[d]?
        match arr[r]'(by omega) with
        | none => ∀ pair ∈ cs.take idx, some pair.1 ≠ nextSym
        | some k => ∃ hk : k < cs.length, some cs[k].1 = nextSym) →
      (∀ (s : ℕ) (hs : s < sigma T.toList),
        let c := (sortedStatics T.toList)[s]'(by rw [length_sortedStatics]; exact hs)
        match arr[pi T.toList + s]'(by omega) with
        | none => ∀ pair ∈ cs.take idx, pair.1 ≠ .static c
        | some k => ∃ hk : k < cs.length, cs[k].1 = .static c) →
      let res := fillPArrayChildrenM paramRanks staticRanks pFuncRow
        (pi T.toList) d ml dc idx cs' arr
      res.val.size = pi T.toList + sigma T.toList ∧
      (∀ (r : ℕ), r < pi T.toList → ∀ (hcard : r < Fintype.card (Fin K))
          (hr_sz : r < res.val.size),
        let nextSym := (prevEncode (speEncode v ++ [.param (nthParam r hcard)]))[d]?
        match res.val[r]'hr_sz with
        | none => ∀ pair ∈ cs, some pair.1 ≠ nextSym
        | some k => ∃ hk : k < cs.length, some cs[k].1 = nextSym) ∧
      (∀ (s : ℕ) (hs : s < sigma T.toList) (hs_sz : pi T.toList + s < res.val.size),
        let c := (sortedStatics T.toList)[s]'(by rw [length_sortedStatics]; exact hs)
        match res.val[pi T.toList + s]'hs_sz with
        | none => ∀ pair ∈ cs, pair.1 ≠ .static c
        | some k => ∃ hk : k < cs.length, cs[k].1 = .static c) ∧
      res.cost ≤ 3 * cs'.length +
        (if (cs'.any fun pair => pair.1 == .dist 0) then pi T.toList + 1 else 0) + 1 := by
  intro v dc cs'
  set v_ml := (T.toList.drop ml).take d
  have hv_len : v.length = d := by simp [v, List.length_take, List.length_drop]; omega
  have hvml_len : v_ml.length = d := by simp [v_ml, List.length_take, List.length_drop]; omega
  have hprev_ml_eq : prevEncode v_ml = prevEncode v := by
    simp only [v_ml, v, prevEncode_take, hprev_ml]
  have hdc_le_pi : dc ≤ pi T.toList := by
    rw [← length_sortedParams]
    have hsub : ∀ x ∈ distinctParamsInOrder v_ml, x ∈ sortedParams T.toList := by
      intro x hx
      rw [mem_sortedParams_iff, mem_paramChars_iff]
      exact List.mem_of_mem_drop (List.mem_of_mem_take (mem_distinctParamsInOrder_iff.mp hx))
    change (distinctParamsInOrder v_ml).length ≤ (sortedParams T.toList).length
    rw [← List.toFinset_card_of_nodup (nodup_distinctParamsInOrder v_ml),
      ← List.toFinset_card_of_nodup (nodup_sortedParams T.toList)]
    exact Finset.card_le_card (fun x hx => by simpa using hsub x (by simpa using hx))
  induction cs' with
  | nil =>
    intro idx arr hsplit hlen hsz hpar hstat
    have hidx : idx = cs.length := by simp at hlen; omega
    subst hidx
    have htk : cs.take cs.length = cs := List.take_length
    rw [htk] at hpar hstat
    simp only [fillPArrayChildrenM, CostM.val_bind, CostM.cost_bind, cost_tick, CostM.val_pure,
      CostM.cost_pure, List.length_nil, List.any_nil, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hsz, fun r hr hcard _ => hpar r hr hcard, fun s hs _ => hstat s hs, by omega⟩
  | cons pair rest ih =>
    rcases pair with ⟨sym, ch⟩
    intro idx arr hsplit hlen hsz hpar hstat
    have hidx_lt : idx < cs.length := by simp at hlen; omega
    have hcs_idx : cs[idx]'hidx_lt = (sym, ch) := by
      have h := congrArg (fun l => l[idx]?) hsplit
      rw [List.getElem?_eq_getElem hidx_lt,
        List.getElem?_append_right (by rw [List.length_take]; omega),
        List.length_take, Nat.min_eq_left (le_of_lt hidx_lt), Nat.sub_self,
        List.getElem?_cons_zero] at h
      exact Option.some.inj h
    have hmem_pair : (sym, ch) ∈ cs := hcs_idx ▸ List.getElem_mem hidx_lt
    have htk_succ : cs.take (idx + 1) = cs.take idx ++ [(sym, ch)] := by
      rw [List.take_succ_eq_append_getElem hidx_lt, hcs_idx]
    have hsplit_rest : cs = cs.take (idx + 1) ++ rest := by
      rw [htk_succ, List.append_assoc, List.singleton_append]; exact hsplit
    obtain ⟨_, hprev_ch, hnext_ch⟩ := hch_valid (sym, ch) hmem_pair
    dsimp only at hprev_ch hnext_ch
    -- Show that if `sym = .dist 0`, no element of `rest` can have `sym = .dist 0`.
    have hno_dist0_rest : sym = .dist 0 → (rest.any fun p => p.1 == .dist 0) = false := by
      intro h0
      rw [List.any_eq_false]
      intro q hq
      have hpw_split := hpw_cs
      rw [hsplit, List.map_append, List.map_cons, List.pairwise_append] at hpw_split
      obtain ⟨hhead_lt, _⟩ := List.pairwise_cons.mp hpw_split.2.1
      have hlt : sym < q.1 := hhead_lt q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
      rw [h0] at hlt
      simp [beq_false_of_ne (ne_of_gt hlt)]
    simp only [fillPArrayChildrenM]
    cases sym with
    | static c =>
      simp only [CostM.val_bind, CostM.cost_bind, val_arrRead, cost_arrRead, val_arrWrite,
        cost_arrWrite]
      have hd_ch : d < (prevEncode (T.toList.drop ch.repLeaf)).length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at hnext_ch; cases hnext_ch
      have hpos_T : ch.repLeaf + d < T.size := by
        rw [length_prevEncode, List.length_drop, Array.length_toList] at hd_ch; omega
      have hT_c : T[ch.repLeaf + d]'hpos_T = .static c := by
        rw [List.getElem?_eq_getElem hd_ch, getElem_prevEncode] at hnext_ch
        have hprev_eq := Option.some.inj hnext_ch
        cases hT : T[ch.repLeaf + d]'hpos_T with
        | static c' =>
          have hdrop_eq : (T.toList.drop ch.repLeaf)[d]'(by
              rw [List.length_drop, Array.length_toList]; omega) =
              .static c' := by rw [List.getElem_drop]; exact hT
          rw [prevSymAt_static _ _ hdrop_eq] at hprev_eq
          exact congrArg PSym.static (PrevSym.static.inj hprev_eq)
        | param x =>
          have hdrop_eq : (T.toList.drop ch.repLeaf)[d]'(by
              rw [List.length_drop, Array.length_toList]; omega) =
              .param x := by rw [List.getElem_drop]; exact hT
          cases hlp : lastParamPosBefore (T.toList.drop ch.repLeaf) x d with
          | none => rw [prevSymAt_param_none _ _ hdrop_eq hlp] at hprev_eq; cases hprev_eq
          | some j => rw [prevSymAt_param_some _ _ hdrop_eq hlp] at hprev_eq; cases hprev_eq
      have hs_rk : staticRanks[ch.repLeaf + d]! = rankInSigmaT T.toList c :=
        hsr_spec (ch.repLeaf + d) hpos_T c hT_c
      have hc_mem : c ∈ sortedStatics T.toList := by
        rw [mem_sortedStatics_iff, mem_staticChars_iff]
        exact List.mem_iff_getElem.mpr ⟨ch.repLeaf + d, by simpa using hpos_T, hT_c⟩
      have hs_lt : rankInSigmaT T.toList c < sigma T.toList := by
        rw [rankInSigmaT_eq, ← length_sortedStatics]; exact List.idxOf_lt_length_of_mem hc_mem
      set arr' := arr.setIfInBounds (pi T.toList + staticRanks[ch.repLeaf + d]!) (some idx)
      have hsz' : arr'.size = pi T.toList + sigma T.toList := by simp [arr', hsz]
      have hpar' : ∀ (r : ℕ) (hr : r < pi T.toList) (hcard : r < Fintype.card (Fin K)),
          let nextSym := (prevEncode (speEncode v ++ [.param (nthParam r hcard)]))[d]?
          match arr'[r]'(by omega) with
          | none => ∀ pair ∈ cs.take (idx + 1), some pair.1 ≠ nextSym
          | some k => ∃ hk : k < cs.length, some cs[k].1 = nextSym := by
        intro r hr hcard
        dsimp only
        have hget : arr'[r]'(by omega) = arr[r]'(by omega) :=
          Array.getElem_setIfInBounds_ne (by omega) (by omega)
        rw [hget]
        have hp_old := hpar r hr hcard
        cases hval : arr[r]'(by omega) with
        | some k => rw [hval] at hp_old; exact hp_old
        | none =>
          rw [hval] at hp_old
          intro pair hpm
          rw [htk_succ, List.mem_append, List.mem_singleton] at hpm
          rcases hpm with h1 | rfl
          · exact hp_old pair h1
          · intro heq
            by_cases hr_lt : r < dc
            · obtain ⟨k', _, _, hk'_eq, _⟩ := slotSym_pos_of_lt hvml_len hprev_ml_eq hr_lt hcard
              rw [hk'_eq] at heq; cases heq
            · rw [slotSym_fresh hvml_len hprev_ml_eq
                (by dsimp only [dc, v_ml] at hr_lt ⊢; omega) hcard] at heq
              cases heq
      have hstat' : ∀ (s : ℕ) (hs : s < sigma T.toList),
          let c' := (sortedStatics T.toList)[s]'(by rw [length_sortedStatics]; exact hs)
          match arr'[pi T.toList + s]'(by omega) with
          | none => ∀ pair ∈ cs.take (idx + 1), pair.1 ≠ .static c'
          | some k => ∃ hk : k < cs.length, cs[k].1 = .static c' := by
        intro s hs
        dsimp only
        by_cases hcs_eq : rankInSigmaT T.toList c = s
        · have hget : arr'[pi T.toList + s]'(by omega) = some idx := by
            dsimp only [arr']; simp only [hs_rk, hcs_eq]
            exact Array.getElem_setIfInBounds_self (by rw [Array.size_setIfInBounds]; omega)
          rw [hget]
          refine ⟨hidx_lt, ?_⟩
          rw [hcs_idx]; dsimp only; congr 1
          simp only [← hcs_eq, rankInSigmaT_eq]
          exact (List.getElem_idxOf (List.idxOf_lt_length_of_mem hc_mem)).symm
        · have hget : arr'[pi T.toList + s]'(by omega) = arr[pi T.toList + s]'(by omega) := by
            dsimp only [arr']; simp only [hs_rk]
            exact Array.getElem_setIfInBounds_ne (by omega) (by omega)
          rw [hget]
          have hst_old := hstat s hs
          cases hval : arr[pi T.toList + s]'(by omega) with
          | some k => rw [hval] at hst_old; exact hst_old
          | none =>
            rw [hval] at hst_old
            intro pair hpm
            rw [htk_succ, List.mem_append, List.mem_singleton] at hpm
            rcases hpm with h1 | rfl
            · exact hst_old pair h1
            · intro heq
              have hcc' := PrevSym.static.inj heq
              have hidx_eq := (nodup_sortedStatics T.toList).idxOf_getElem s
                (by rw [length_sortedStatics]; exact hs)
              rw [← hcc', ← rankInSigmaT_eq] at hidx_eq
              exact hcs_eq hidx_eq
      have hrec := ih (idx + 1) arr' hsplit_rest (by simp at hlen; omega) hsz' hpar' hstat'
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_⟩
      have hc := hrec.2.2.2
      have hne0 : ((PrevSym.static c : PrevSym (Fin U)) == .dist 0) = false := rfl
      simp only [List.length_cons, List.any_cons, hne0, Bool.false_or]
      dsimp only [arr'] at hc ⊢
      omega
    | dist k =>
      by_cases hk0 : k = 0
      · subst hk0
        have hbeq : ((0 : ℕ) == 0) = true := rfl
        simp only [hbeq, ↓reduceIte, CostM.val_bind, CostM.cost_bind]
        have hfl := fillRangeLoopM_getElem? (some idx) (pi T.toList - dc) dc arr
        set arr' := (fillRangeLoopM (some idx) dc (pi T.toList - dc) arr).val
        have hsz' : arr'.size = pi T.toList + sigma T.toList := hfl.1.trans hsz
        have hpar' : ∀ (r : ℕ) (hr : r < pi T.toList) (hcard : r < Fintype.card (Fin K)),
            let nextSym := (prevEncode (speEncode v ++ [.param (nthParam r hcard)]))[d]?
            match arr'[r]'(by omega) with
            | none => ∀ pair ∈ cs.take (idx + 1), some pair.1 ≠ nextSym
            | some k => ∃ hk : k < cs.length, some cs[k].1 = nextSym := by
          intro r hr hcard
          dsimp only
          have hget? := hfl.2.1 r (by omega)
          rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)] at hget?
          by_cases hr_dc : dc ≤ r
          · have hcond : dc ≤ r ∧ r < dc + (pi T.toList - dc) := by omega
            simp only [hcond] at hget?
            rw [Option.some.inj hget?]
            refine ⟨hidx_lt, ?_⟩
            rw [hcs_idx, slotSym_fresh hvml_len hprev_ml_eq hr_dc hcard]
          · have hcond : ¬(dc ≤ r ∧ r < dc + (pi T.toList - dc)) := by omega
            simp only [hcond, ↓reduceIte] at hget?
            rw [Option.some.inj hget?]
            have hp_old := hpar r hr hcard
            cases hval : arr[r]'(by omega) with
            | some k => rw [hval] at hp_old; exact hp_old
            | none =>
              rw [hval] at hp_old
              intro pair hpm
              rw [htk_succ, List.mem_append, List.mem_singleton] at hpm
              rcases hpm with h1 | rfl
              · exact hp_old pair h1
              · intro heq
                obtain ⟨k', hk'1, _, hk'_eq, _⟩ :=
                  slotSym_pos_of_lt hvml_len hprev_ml_eq
                    (by dsimp only [dc, v_ml] at hr_dc ⊢; omega) hcard
                rw [hk'_eq] at heq
                have := PrevSym.dist.inj (Option.some.inj heq)
                omega
        have hstat' : ∀ (s : ℕ) (hs : s < sigma T.toList),
            let c' := (sortedStatics T.toList)[s]'(by rw [length_sortedStatics]; exact hs)
            match arr'[pi T.toList + s]'(by omega) with
            | none => ∀ pair ∈ cs.take (idx + 1), pair.1 ≠ .static c'
            | some k => ∃ hk : k < cs.length, cs[k].1 = .static c' := by
          intro s hs
          dsimp only
          have hget? := hfl.2.1 (pi T.toList + s) (by omega)
          have hcond : ¬(dc ≤ pi T.toList + s ∧ pi T.toList + s < dc + (pi T.toList - dc)) := by
            omega
          rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)] at hget?
          simp only [hcond, ↓reduceIte] at hget?
          rw [Option.some.inj hget?]
          have hst_old := hstat s hs
          cases hval : arr[pi T.toList + s]'(by omega) with
          | some k => rw [hval] at hst_old; exact hst_old
          | none =>
            rw [hval] at hst_old
            intro pair hpm
            rw [htk_succ, List.mem_append, List.mem_singleton] at hpm
            rcases hpm with h1 | rfl
            · exact hst_old pair h1
            · intro heq; cases heq
        have hrec := ih (idx + 1) arr' hsplit_rest (by simp at hlen; omega) hsz' hpar' hstat'
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_⟩
        have hc1 := hfl.2.2
        have hc2 := hrec.2.2.2
        have hrest0 := hno_dist0_rest rfl
        simp only [hrest0, Bool.false_eq_true, ↓reduceIte] at hc2
        have h0eq : ((PrevSym.dist 0 : PrevSym (Fin U)) == .dist 0) = true := rfl
        simp only [List.length_cons, List.any_cons, h0eq, Bool.true_or, ↓reduceIte]
        dsimp only [arr'] at hc2 ⊢
        omega
      · have hbeq : (k == 0) = false := beq_false_of_ne hk0
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, CostM.val_bind, CostM.cost_bind,
          val_arrRead, cost_arrRead, val_arrWrite, cost_arrWrite]
        obtain ⟨hk_le, y, hy_T, hy_vml, hrSpe_lt, huniq⟩ :=
          stage6_dist_pos_slot (T := T.toList) (by simpa using hml) (by simpa using hrep)
            hprev_ml hprev_ch (by omega) hnext_ch
        set rSpe := (distinctParamsInOrder v_ml).idxOf y
        have hpr_y : paramRanks[ml + d - k]! = rankInPiT T.toList y :=
          hpr_spec (ml + d - k) (by omega) y hy_T
        have hpf_y : pFuncRow[paramRanks[ml + d - k]!]! = rSpe := by
          rw [hpr_y]; exact hpf_spec y hy_vml
        have hrSpe_pi : rSpe < pi T.toList := lt_of_lt_of_le hrSpe_lt hdc_le_pi
        set arr' := arr.setIfInBounds pFuncRow[paramRanks[ml + d - k]!]! (some idx)
        have hsz' : arr'.size = pi T.toList + sigma T.toList := by simp [arr', hsz]
        have hpar' : ∀ (r : ℕ) (hr : r < pi T.toList) (hcard : r < Fintype.card (Fin K)),
            let nextSym := (prevEncode (speEncode v ++ [.param (nthParam r hcard)]))[d]?
            match arr'[r]'(by omega) with
            | none => ∀ pair ∈ cs.take (idx + 1), some pair.1 ≠ nextSym
            | some k' => ∃ hk : k' < cs.length, some cs[k'].1 = nextSym := by
          intro r hr hcard
          dsimp only
          by_cases hrr : rSpe = r
          · subst hrr
            have hget : arr'[rSpe]'(by omega) = some idx := by
              dsimp only [arr']; simp only [hpf_y]
              exact Array.getElem_setIfInBounds_self (by rw [Array.size_setIfInBounds]; omega)
            rw [hget]
            refine ⟨hidx_lt, ?_⟩
            rw [hcs_idx]
            exact ((huniq rSpe hcard).mpr rfl).symm
          · have hget : arr'[r]'(by omega) = arr[r]'(by omega) := by
              dsimp only [arr']; simp only [hpf_y]
              exact Array.getElem_setIfInBounds_ne (by omega) hrr
            rw [hget]
            have hp_old := hpar r hr hcard
            cases hval : arr[r]'(by omega) with
            | some k' => rw [hval] at hp_old; exact hp_old
            | none =>
              rw [hval] at hp_old
              intro pair hpm
              rw [htk_succ, List.mem_append, List.mem_singleton] at hpm
              rcases hpm with h1 | rfl
              · exact hp_old pair h1
              · intro heq
                exact hrr ((huniq r hcard).mp heq.symm).symm
        have hstat' : ∀ (s : ℕ) (hs : s < sigma T.toList),
            let c' := (sortedStatics T.toList)[s]'(by rw [length_sortedStatics]; exact hs)
            match arr'[pi T.toList + s]'(by omega) with
            | none => ∀ pair ∈ cs.take (idx + 1), pair.1 ≠ .static c'
            | some k' => ∃ hk : k' < cs.length, cs[k'].1 = .static c' := by
          intro s hs
          dsimp only
          have hget : arr'[pi T.toList + s]'(by omega) = arr[pi T.toList + s]'(by omega) := by
            dsimp only [arr']; simp only [hpf_y]
            exact Array.getElem_setIfInBounds_ne (by omega) (by omega)
          rw [hget]
          have hst_old := hstat s hs
          cases hval : arr[pi T.toList + s]'(by omega) with
          | some k' => rw [hval] at hst_old; exact hst_old
          | none =>
            rw [hval] at hst_old
            intro pair hpm
            rw [htk_succ, List.mem_append, List.mem_singleton] at hpm
            rcases hpm with h1 | rfl
            · exact hst_old pair h1
            · intro heq; cases heq
        have hrec := ih (idx + 1) arr' hsplit_rest (by simp at hlen; omega) hsz' hpar' hstat'
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_⟩
        have hc := hrec.2.2.2
        have hne0 : ((PrevSym.dist k : PrevSym (Fin U)) == .dist 0) = false :=
          beq_false_of_ne (fun h => hk0 (PrevSym.dist.inj h))
        simp only [List.length_cons, List.any_cons, hne0, Bool.false_or]
        dsimp only [arr'] at hc ⊢
        omega

private theorem fillPArraysAuxM_spec {K U : ℕ}
    (T : Array (PSym (Fin K) (Fin U))) (p : List ℕ) (hp : IsPSA T.toList p)
    (paramRanks staticRanks : Array ℕ)
    (brInfo : Array BranchNodeInfo) (pFuncArr : Array (Array ℕ)) (distCount : Array ℕ)
    (hpr_spec : ∀ (i : ℕ) (hi : i < T.size) (x : Fin K),
      T[i] = .param x → paramRanks[i]! = rankInPiT T.toList x)
    (hsr_spec : ∀ (i : ℕ) (hi : i < T.size) (c : Fin U),
      T[i] = .static c → staticRanks[i]! = rankInSigmaT T.toList c)
    (hpf_spec : ∀ (b : ℕ) (hb : b < brInfo.size),
      let v := (T.toList.drop brInfo[b].maxLeafPos).take brInfo[b].depth
      distCount[b]! = distinctParamCount v ∧
      ∀ (x : Fin K), PSym.param x ∈ v →
        (pFuncArr[b]!)[rankInPiT T.toList x]! = (distinctParamsInOrder v).idxOf x) :
    let θ := max (sigma T.toList) (pi T.toList)
    let M := 4 * sigma T.toList + 5 * pi T.toList + 6
    ∀ (sz : ℕ) (ann : AnnotatedTrie (Fin U)), sizeOf ann = sz →
      ValidPSTree T.toList p ann.toCompactTrie.psaLo ann.toCompactTrie.psaHi ann.toCompactTrie →
      ann.ValidFor θ brInfo →
      let res := fillPArraysAuxM paramRanks staticRanks pFuncArr distCount
        (pi T.toList) (sigma T.toList) ann
      res.val.toCompactTrie = ann.toCompactTrie ∧
      res.val.ValidFor T.toList ∧
      res.cost + 1 ≤
        4 * ann.toCompactTrie.nodeCount + ann.toCompactTrie.branchingPNodeCount θ * M := by
  intro θ M sz
  induction sz using Nat.strong_induction_on with
  | ind sz ih =>
    intro ann hsz hv hann
    cases ann with
    | leaf pos lo d isP =>
      rw [fillPArraysAuxM]
      simp only [CostM.val_bind, CostM.cost_bind, cost_tick, CostM.val_pure, CostM.cost_pure,
        TrayTree.toCompactTrie_leaf, AnnotatedTrie.toCompactTrie_leaf, TrayTree.validFor_leaf,
        CompactTrie.nodeCount_leaf, CompactTrie.branchingPNodeCount_leaf, Nat.zero_mul]
      exact ⟨trivial, trivial, by omega⟩
    | internal d rep lo hi lc ml isP isBr bId uChild cs =>
      have hann' := hann
      rw [AnnotatedTrie.validFor_internal_iff] at hann'
      obtain ⟨_, _, _, hisP, hisBr, huChild, hb_some, hb_none, hch_ann⟩ := hann'
      have hct_eq :
          (AnnotatedTrie.internal d rep lo hi lc ml isP isBr bId uChild cs).toCompactTrie =
          .internal d rep lo hi (cs.map fun p => (p.1, p.2.toCompactTrie)) :=
        AnnotatedTrie.toCompactTrie_internal d rep lo hi lc ml isP isBr bId uChild cs
      have hv_int : ValidPSTree T.toList p lo hi
          (.internal d rep lo hi (cs.map fun p => (p.1, p.2.toCompactTrie))) := by
        have hlo :
            (AnnotatedTrie.internal d rep lo hi lc ml isP isBr bId uChild cs).toCompactTrie.psaLo =
            lo := by rw [hct_eq]; rfl
        have hhi :
            (AnnotatedTrie.internal d rep lo hi lc ml isP isBr bId uChild cs).toCompactTrie.psaHi =
            hi := by rw [hct_eq]; rfl
        rwa [hlo, hhi, hct_eq] at hv
      obtain ⟨hpw_ct, hch_ct, _, _, _⟩ := hv_int.children_valid
      -- Traverse children via `fillPArraysAuxM.go`.
      have hgo : ∀ (cs' : List (PrevSym (Fin U) × AnnotatedTrie (Fin U))),
          (∀ pair ∈ cs', pair ∈ cs) →
          let res := fillPArraysAuxM.go paramRanks staticRanks pFuncArr distCount
            (pi T.toList) (sigma T.toList) cs'
          res.val.map (fun p => (p.1, p.2.toCompactTrie)) =
            cs'.map (fun p => (p.1, p.2.toCompactTrie)) ∧
          (∀ p ∈ res.val, p.2.ValidFor T.toList) ∧
          res.cost ≤
            4 * (cs'.map fun p => p.2.toCompactTrie.nodeCount).sum +
            (cs'.map fun p => p.2.toCompactTrie.branchingPNodeCount θ).sum * M + 1 := by
        intro cs'
        induction cs' with
        | nil =>
          intro _
          simp only [fillPArraysAuxM.go, CostM.val_bind, CostM.cost_bind, cost_tick,
            CostM.val_pure, CostM.cost_pure, List.map_nil, List.sum_nil, Nat.mul_zero,
            Nat.zero_mul]
          exact ⟨trivial, (fun _ h => by cases h), by omega⟩
        | cons pair rest ih_cs =>
          rcases pair with ⟨sym, c⟩
          intro hsub
          have hc_mem : (sym, c) ∈ cs := hsub _ List.mem_cons_self
          have hc_lt_sz : sizeOf c < sz := by
            have h1 : sizeOf (sym, c) < sizeOf cs := List.sizeOf_lt_of_mem hc_mem
            have h2 : sizeOf c < sizeOf (sym, c) := by simp
            have h3 : sizeOf cs <
                sizeOf (AnnotatedTrie.internal d rep lo hi lc ml isP isBr bId uChild cs) := by
              simp_wf
            omega
          have hc_ct_mem : (sym, c.toCompactTrie) ∈ cs.map (fun p => (p.1, p.2.toCompactTrie)) :=
            List.mem_map.mpr ⟨(sym, c), hc_mem, rfl⟩
          have hv_c := (hch_ct _ hc_ct_mem).2.1
          have hrc := ih (sizeOf c) hc_lt_sz c rfl hv_c (hch_ann _ hc_mem)
          have hrr := ih_cs (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
          rw [fillPArraysAuxM.go]
          simp only [CostM.val_bind, CostM.cost_bind, cost_tick, CostM.val_pure, CostM.cost_pure]
          refine ⟨?_, ?_, ?_⟩
          · simp only [List.map_cons]
            exact congrArg₂ List.cons (congrArg (sym, ·) hrc.1) hrr.1
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hrest
            · exact hrc.2.1
            · exact hrr.2.1 p hrest
          · simp only [List.map_cons, List.sum_cons]
            have hc1 := hrc.2.2; have hc2 := hrr.2.2
            have hle : ∀ a b : ℕ,
                a + 1 ≤ 4 * c.toCompactTrie.nodeCount +
                  c.toCompactTrie.branchingPNodeCount θ * M →
                b ≤ 4 * (rest.map fun p => p.2.toCompactTrie.nodeCount).sum +
                  (rest.map fun p => p.2.toCompactTrie.branchingPNodeCount θ).sum * M + 1 →
                a + (b + (1 + 0)) ≤
                  4 * (c.toCompactTrie.nodeCount +
                    (rest.map fun p => p.2.toCompactTrie.nodeCount).sum) +
                  (c.toCompactTrie.branchingPNodeCount θ +
                    (rest.map fun p => p.2.toCompactTrie.branchingPNodeCount θ).sum) * M + 1 := by
              intro a b ha hb
              have : (c.toCompactTrie.branchingPNodeCount θ +
                  (rest.map fun p => p.2.toCompactTrie.branchingPNodeCount θ).sum) * M =
                  c.toCompactTrie.branchingPNodeCount θ * M +
                  (rest.map fun p => p.2.toCompactTrie.branchingPNodeCount θ).sum * M := by ring
              omega
            exact hle _ _ hc1 hc2
      have hres_go := hgo cs (fun _ h => h)
      set ctInt := (AnnotatedTrie.internal d rep lo hi lc ml isP isBr bId uChild cs).toCompactTrie
      have hnc_int : ctInt.nodeCount =
          1 + (cs.map fun p => p.2.toCompactTrie.nodeCount).sum := by
        rw [hct_eq, CompactTrie.nodeCount_internal, List.map_map]; rfl
      have hbr_int : ctInt.branchingPNodeCount θ =
          (if isBr = true then 1 else 0) +
            (cs.map fun p => p.2.toCompactTrie.branchingPNodeCount θ).sum := by
        rw [hct_eq, CompactTrie.branchingPNodeCount_internal, List.map_map, ← hct_eq, ← hisBr]; rfl
      rw [hct_eq] at hnc_int hbr_int
      rw [fillPArraysAuxM]
      cases hisBr_val : isBr with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, CostM.val_bind, CostM.cost_bind, cost_tick,
          CostM.val_pure, CostM.cost_pure, TrayTree.toCompactTrie_internal,
          TrayTree.validFor_internal_iff, hres_go.1, hct_eq]
        rw [hct_eq] at hisP hisBr huChild
        rw [hisBr_val] at hisBr hbr_int
        refine ⟨trivial, ⟨hisP, hisBr, (fun h => by cases h), fun _ => trivial, huChild,
          hres_go.2.1⟩, ?_⟩
        rw [hnc_int, hbr_int]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have hc := hres_go.2.2
        omega
      | true =>
        obtain ⟨b, hbId, hb_lt, hb_eq⟩ := hb_some hisBr_val
        rw [hbId]
        simp only [↓reduceIte, CostM.val_bind, CostM.cost_bind, cost_tick, val_arrReplicate,
          cost_arrReplicate, val_arrRead, cost_arrRead, CostM.val_pure, CostM.cost_pure,
          TrayTree.toCompactTrie_internal, TrayTree.validFor_internal_iff, hres_go.1, hct_eq]
        -- Gather bounds for `fillPArrayChildrenM_spec`.
        obtain ⟨_, _, _, _, _, hml_d, hprev_ml⟩ :=
          branchNodeInfo_bounds_of_valid hp hv hann d rep lo hi lc ml isP isBr bId uChild cs rfl
        have hrep_d : rep + d ≤ T.size := by
          obtain ⟨r, hr1, hr2, hpr⟩ := hv_int.repLeaf_mem
          simp only [CompactTrie.repLeaf_internal] at hpr
          obtain ⟨hd_le, _⟩ := hv_int.common_prefix r hr1 hr2
          simp only [CompactTrie.depth_internal, hpr] at hd_le
          rw [length_prevEncode, List.length_drop, Array.length_toList] at hd_le
          have hr_lt : r < p.length := lt_of_lt_of_le hr2 hv_int.range_valid.2
          have hrep_lt : rep < T.size := by
            rw [← hpr, getElem!_pos p r hr_lt]; exact hp.getElem_lt hr_lt
          omega
        have hpf_b := hpf_spec b hb_lt
        rw [hb_eq] at hpf_b
        dsimp only at hpf_b
        have hpw_cs : (cs.map Prod.fst).Pairwise (· < ·) := by
          simpa only [List.map_map, Function.comp_def] using hpw_ct
        have hch_valid : ∀ pair ∈ cs,
            ValidPSTree T.toList p pair.2.toCompactTrie.psaLo pair.2.toCompactTrie.psaHi
              pair.2.toCompactTrie ∧
            (prevEncode (T.toList.drop pair.2.repLeaf)).take d =
              (prevEncode (T.toList.drop rep)).take d ∧
            (prevEncode (T.toList.drop pair.2.repLeaf))[d]? = some pair.1 := by
          intro pair hpair
          have hmem_ct : (pair.1, pair.2.toCompactTrie) ∈
              cs.map (fun q => (q.1, q.2.toCompactTrie)) :=
            List.mem_map.mpr ⟨pair, hpair, rfl⟩
          obtain ⟨_, hv_p, hsym_p⟩ := hch_ct _ hmem_ct
          obtain ⟨r, hr1, hr2, hpr⟩ := hv_p.repLeaf_mem
          dsimp only at hr1 hr2 hpr
          have hlo_p : lo ≤ pair.2.toCompactTrie.psaLo := by
            have hpart := chain_partition_props (cs := cs.map fun q => (q.1, q.2.toCompactTrie))
              (lo := lo) (hi := hi) (by intro h; rw [h] at hmem_ct; cases hmem_ct)
              (fun q hq => (hch_ct q hq).2.1.range_valid.1)
              hv_int.children_valid.2.2.1 hv_int.children_valid.2.2.2.1
              hv_int.children_valid.2.2.2.2
            obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem_ct
            have := (hpart.2.2.1 j hj).1; rwa [hjeq] at this
          have hhi_p : pair.2.toCompactTrie.psaHi ≤ hi := by
            have hpart := chain_partition_props (cs := cs.map fun q => (q.1, q.2.toCompactTrie))
              (lo := lo) (hi := hi) (by intro h; rw [h] at hmem_ct; cases hmem_ct)
              (fun q hq => (hch_ct q hq).2.1.range_valid.1)
              hv_int.children_valid.2.2.1 hv_int.children_valid.2.2.2.1
              hv_int.children_valid.2.2.2.2
            obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem_ct
            have := (hpart.2.2.1 j hj).2.1; rwa [hjeq] at this
          have hpref_r := (hv_int.common_prefix r (by omega) (by omega)).2
          simp only [CompactTrie.depth_internal, CompactTrie.repLeaf_internal] at hpref_r
          rw [hpr, ← pair.2.repLeaf_eq] at hpref_r
          have hsym_r := hsym_p r hr1 hr2
          rw [hpr, ← pair.2.repLeaf_eq] at hsym_r
          exact ⟨hv_p, hpref_r, hsym_r⟩
        have hfill := fillPArrayChildrenM_spec T p paramRanks staticRanks pFuncArr[b]!
          d rep ml cs (by simpa using hml_d) hrep_d hprev_ml hpr_spec hsr_spec hpf_b.2
          hpw_cs hch_valid cs 0 (Array.replicate (pi T.toList + sigma T.toList) none)
          (by simp) (by simp) (by simp)
          (fun r hr hcard => by simp) (fun s hs => by simp)
        rw [← hpf_b.1] at hfill
        have hvp : ValidPArray T.toList
            (CompactTrie.internal d rep lo hi (cs.map fun p => (p.1, p.2.toCompactTrie)))
            (fillPArrayChildrenM paramRanks staticRanks pFuncArr[b]! (pi T.toList) d ml
              distCount[b]! 0 cs (Array.replicate (pi T.toList + sigma T.toList) none)).val := by
          rw [validPArray_iff]
          refine ⟨hfill.1, fun r hr hcard => ?_, fun s hs => ?_⟩
          · have h1 := hfill.2.1 r hr hcard (by omega)
            simp only [CompactTrie.children_internal, CompactTrie.repLeaf_internal,
              CompactTrie.depth_internal]
            cases hval : (fillPArrayChildrenM paramRanks staticRanks pFuncArr[b]! (pi T.toList) d ml
                distCount[b]! 0 cs (Array.replicate (pi T.toList + sigma T.toList) none)).val[r]'(by
                omega) with
            | none =>
              rw [hval] at h1
              intro pair hpm
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpm
              exact h1 q hq
            | some k =>
              rw [hval] at h1
              obtain ⟨hk, heq⟩ := h1
              exact ⟨by simpa using hk, by simpa using heq⟩
          · have h2 := hfill.2.2.1 s hs (by omega)
            simp only [CompactTrie.children_internal]
            cases hval : (fillPArrayChildrenM paramRanks staticRanks pFuncArr[b]! (pi T.toList) d ml
                distCount[b]! 0 cs (Array.replicate (pi T.toList + sigma T.toList) none)).val[
                  pi T.toList + s]'(by omega) with
            | none =>
              rw [hval] at h2
              intro pair hpm
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpm
              exact h2 q hq
            | some k =>
              rw [hval] at h2
              obtain ⟨hk, heq⟩ := h2
              exact ⟨by simpa using hk, by simpa using heq⟩
        rw [hct_eq] at hisP hisBr huChild
        rw [hisBr_val] at hisBr hbr_int
        refine ⟨trivial, ⟨hisP, hisBr, fun _ => ⟨_, rfl, hvp⟩, (fun h => by cases h),
          huChild, hres_go.2.1⟩, ?_⟩
        -- Cost bound via `ValidPSTree.outdeg_le_sigma_add_pi`.
        have hout := hv_int.outdeg_le_sigma_add_pi hp
        simp only [CompactTrie.children_internal, List.length_map] at hout
        have hc_fill := hfill.2.2.2
        have hc_fill' : (fillPArrayChildrenM paramRanks staticRanks pFuncArr[b]! (pi T.toList) d ml
            distCount[b]! 0 cs (Array.replicate (pi T.toList + sigma T.toList) none)).cost ≤
            3 * cs.length + (pi T.toList + 1) + 1 := by
          split_ifs at hc_fill <;> omega
        have hc_go := hres_go.2.2
        rw [hnc_int, hbr_int]
        simp only [↓reduceIte]
        have hmul : (1 + (cs.map fun p => p.2.toCompactTrie.branchingPNodeCount θ).sum) * M =
            M + (cs.map fun p => p.2.toCompactTrie.branchingPNodeCount θ).sum * M := by ring
        dsimp only [M] at hmul hc_go ⊢
        omega

end Stage6PArrays

/-! ## Theorem 2 (`main.tex:624-628`): Full Linear-Time `PSTree(T) → PSTray(T)` Construction -/

section Theorem2Construction

/-- Complete Section 5 deterministic RAM construction of `PSTray(T)` (plus `LcpSegTree`) from
`PSTree(T)` (`arXiv:2012.10092`, Theorem 2, `main.tex:624-628`). -/
def buildPSTrayM {K U : ℕ} (T : Array (PSym (Fin K) (Fin U))) (c₁ c₂ : ℕ)
    (psTreeIn : CompactTrie (Fin U)) :
    CostM (Array (PrevSym (Fin U)) × Array ℕ × Array ℕ × LcpSegTree × TrayTree (Fin U)) := do
  let st1 ← rankAlphabetAndPrevM T c₁ c₂
  let (psaArr, plcpArr) ← extractPsaPlcpM psTreeIn
  let lcpTree ← buildLcpSegTreeM plcpArr
  let θ := max st1.sigmaVal st1.piVal
  let (annTree, brInfo) ← annotatePNodesM θ psTreeIn
  let pfTab ← computePFuncsM T st1.paramRanks brInfo st1.piVal
  let trayTree ← fillPArraysAuxM st1.paramRanks st1.staticRanks pfTab.pFuncArr pfTab.distCount
    st1.piVal st1.sigmaVal annTree
  pure (st1.prevT, psaArr, plcpArr, lcpTree, trayTree)

/-- **Theorem 2 (`main.tex:624-628`, Linear-Time Construction of `PSTray(T)`)**:
Given a p-string `T` of length `n` over integer alphabets `Π = Fin K`, `Σ = Fin U` with
`K ≤ (n + 1) ^ c₁`, `U ≤ (n + 1) ^ c₂`, `$`-termination `HasEndMarker T.toList dollar`, and any
valid parameterized suffix tree `PSTree(T)`, `buildPSTrayM` constructs a fully verified
`PSTray (Fin K) (Fin U) T.toList` (using `≤ 23 * n` words of space) together with a valid
`LcpSegTree` in `≤ (9 * (c₁ + c₂) + 146) * n + 9 * (c₁ + c₂) + 38` deterministic RAM steps
(`O(n)` time for fixed constants `c₁, c₂`). -/
theorem theorem2_pstray_construction {K U : ℕ} (T : Array (PSym (Fin K) (Fin U)))
    {dollar : Fin U} (hend : HasEndMarker T.toList dollar)
    (c₁ c₂ : ℕ) (hK : K ≤ (T.size + 1) ^ c₁) (hU : U ≤ (T.size + 1) ^ c₂)
    {psaList : List ℕ} (hpsa : IsPSA T.toList psaList)
    (psTreeIn : CompactTrie (Fin U)) (hv : ValidPSTree T.toList psaList 0 T.size psTreeIn) :
    let res := buildPSTrayM T c₁ c₂ psTreeIn
    (∃ tray : PSTray (Fin K) (Fin U) T.toList,
      tray.prevT = res.val.1 ∧
      tray.psaArr = res.val.2.1 ∧
      tray.plcpArr = res.val.2.2.1 ∧
      tray.tree = res.val.2.2.2.2 ∧
      tray.tree.toCompactTrie = psTreeIn ∧
      tray.spaceWords ≤ 23 * T.size) ∧
    res.val.2.2.2.1.ValidFor res.val.2.2.1.toList ∧
    res.cost ≤ (9 * (c₁ + c₂) + 146) * T.size + 9 * (c₁ + c₂) + 38 := by
  set n := T.size
  have hn_pos : 1 ≤ n := by
    have := hend.nonempty
    rw [Array.length_toList] at this; exact this
  -- Stage 1
  have hst1 := rankAlphabetAndPrevM_spec T c₁ c₂ hK hU
  set st1 := (rankAlphabetAndPrevM T c₁ c₂).val
  -- Stage 2
  have hst2a := extractPsaPlcpM_spec hpsa (by simpa [n] using hv)
  set psaArr := (extractPsaPlcpM psTreeIn).val.1
  set plcpArr := (extractPsaPlcpM psTreeIn).val.2
  have hplcp_sz : plcpArr.size = n := by
    rw [← Array.length_toList, hst2a.2.1, length_plcp, hpsa.length_eq, Array.length_toList]
  have hst2b := buildLcpSegTreeM_spec plcpArr
  -- Stage 3 (Lemma 4)
  set θ := max (sigma T.toList) (pi T.toList)
  have hpi_st1 : st1.piVal = pi T.toList := hst1.1
  have hsig_st1 : st1.sigmaVal = sigma T.toList := hst1.2.1
  have hθ_eq : max st1.sigmaVal st1.piVal = θ := by rw [hsig_st1, hpi_st1]
  have hst3 := lemma4_compute_pnodes hpsa (by simpa [n] using hv) θ
  set annTree := (annotatePNodesM θ psTreeIn).val.1
  set brInfo := (annotatePNodesM θ psTreeIn).val.2
  -- Lemma 1 bounds `B * θ ≤ 2 * n`, hence `B ≤ n` and `B * π ≤ 2 * n`.
  have hθ_pos : 1 ≤ θ := by
    have hs_pos : 1 ≤ sigma T.toList := by
      have hmem : dollar ∈ staticChars T.toList := by
        rw [mem_staticChars_iff]
        have hlen := hend.nonempty
        have hlast := hend.last_eq
        exact hlast ▸ List.getElem_mem (by omega)
      have := Finset.card_pos.mpr ⟨dollar, hmem⟩
      rwa [card_staticChars] at this
    exact le_trans hs_pos (le_max_left _ _)
  have hlem1 : brInfo.size * θ ≤ 2 * n := by
    rw [hst3.2.2.1]
    have hmul := CompactTrie.branchingPNodeCount_mul_le_leafCount θ psTreeIn
    have hlc := hv.leafCount_eq
    omega
  have hB_le_n : brInfo.size ≤ n := by
    rw [hst3.2.2.1]
    have hmul := CompactTrie.branchingPNodeCount_mul_le_leafCount θ psTreeIn
    have hlc := hv.leafCount_eq
    have : psTreeIn.branchingPNodeCount θ * 1 ≤ psTreeIn.branchingPNodeCount θ * θ :=
      Nat.mul_le_mul_left _ hθ_pos
    omega
  have hBpi_le : brInfo.size * pi T.toList ≤ 2 * n :=
    le_trans (Nat.mul_le_mul_left _ (le_max_right _ _)) hlem1
  have hbr_bounds : ∀ b (hb : b < brInfo.size),
      brInfo[b].maxLeafPos < n ∧ brInfo[b].maxLeafPos + brInfo[b].depth ≤ n := fun b hb =>
    ⟨(hst3.2.2.2.1 b hb).2.1, (hst3.2.2.2.1 b hb).2.2⟩
  -- Stages 4 & 5 (Lemmas 7 & 8)
  have hst45 := lemma7_compute_pfunc_amortized T st1.paramRanks brInfo hst1.2.2.2.2.2.1
    hbr_bounds hB_le_n hBpi_le
  set pfTab := (computePFuncsM T st1.paramRanks brInfo (pi T.toList)).val
  -- Stage 6
  have hv_ann : ValidPSTree T.toList psaList annTree.toCompactTrie.psaLo
      annTree.toCompactTrie.psaHi annTree.toCompactTrie := by
    rw [hst3.1, hv.lo_eq, hv.hi_eq]; exact hv
  have hst6 := fillPArraysAuxM_spec T psaList hpsa st1.paramRanks st1.staticRanks
    brInfo pfTab.pFuncArr pfTab.distCount hst1.2.2.2.2.2.1 hst1.2.2.2.2.2.2.2.1
    (fun b hb => ⟨(hst45.2.2.2.1 b hb).1, fun x hx => ((hst45.2.2.2.1 b hb).2 x hx).1⟩)
    (sizeOf annTree) annTree rfl hv_ann hst3.2.1
  set trayTree := (fillPArraysAuxM st1.paramRanks st1.staticRanks pfTab.pFuncArr pfTab.distCount
    (pi T.toList) (sigma T.toList) annTree).val
  have htray_ct : trayTree.toCompactTrie = psTreeIn := hst6.1.trans hst3.1
  -- Assemble the verified `PSTray`
  let tray : PSTray (Fin K) (Fin U) T.toList := {
    prevT := st1.prevT
    psaArr := psaArr
    plcpArr := plcpArr
    tree := trayTree
    prevT_eq := hst1.2.2.2.2.2.2.2.2.1
    isPSA := by rw [hst2a.1]; exact hpsa
    plcp_eq := by rw [hst2a.1, hst2a.2.1]
    validTree := by rw [hst2a.1, htray_ct]; exact hv
    validTray := hst6.2.1
  }
  have hspace : tray.spaceWords ≤ 23 * n := by
    have := lemma2_pstray_space_linear hend tray
    simpa [n] using this
  simp only [buildPSTrayM, CostM.val_bind, CostM.cost_bind, CostM.val_pure, CostM.cost_pure]
  refine ⟨⟨tray, rfl, rfl, rfl, ?_, ?_, hspace⟩, ?_, ?_⟩
  · change trayTree = (fillPArraysAuxM st1.paramRanks st1.staticRanks
      (computePFuncsM T st1.paramRanks
        (annotatePNodesM (max st1.sigmaVal st1.piVal) psTreeIn).val.2 st1.piVal).val.pFuncArr
      (computePFuncsM T st1.paramRanks
        (annotatePNodesM (max st1.sigmaVal st1.piVal) psTreeIn).val.2 st1.piVal).val.distCount
      st1.piVal st1.sigmaVal
      (annotatePNodesM (max st1.sigmaVal st1.piVal) psTreeIn).val.1).val
    rw [hθ_eq]; simp only [hpi_st1, hsig_st1]; rfl
  · exact htray_ct
  · exact hst2b.1
  · -- Total cost bound.
    have hc1 : (rankAlphabetAndPrevM T c₁ c₂).cost ≤
        (9 * (c₁ + c₂) + 12) * n + 9 * (c₁ + c₂) + 7 := hst1.2.2.2.2.2.2.2.2.2
    have hc2a : (extractPsaPlcpM psTreeIn).cost ≤ 8 * n := by simpa [n] using hst2a.2.2
    have hc2b : (buildLcpSegTreeM plcpArr).cost ≤ 24 * n + 6 := by
      have hpow := pow2Ceil_le_two_mul (n := plcpArr.size) (by omega)
      have := hst2b.2
      omega
    have hc3 : (annotatePNodesM (max st1.sigmaVal st1.piVal) psTreeIn).cost ≤ 10 * n := by
      rw [hθ_eq]; simpa [n] using hst3.2.2.2.2
    have hc45 : (computePFuncsM T st1.paramRanks
        (annotatePNodesM (max st1.sigmaVal st1.piVal) psTreeIn).val.2 st1.piVal).cost ≤
        58 * n + 25 := by
      rw [hθ_eq]; simp only [hpi_st1]; exact hst45.2.2.2.2
    have hc6 : (fillPArraysAuxM st1.paramRanks st1.staticRanks
        (computePFuncsM T st1.paramRanks
          (annotatePNodesM (max st1.sigmaVal st1.piVal) psTreeIn).val.2 st1.piVal).val.pFuncArr
        (computePFuncsM T st1.paramRanks
          (annotatePNodesM (max st1.sigmaVal st1.piVal) psTreeIn).val.2 st1.piVal).val.distCount
        st1.piVal st1.sigmaVal
        (annotatePNodesM (max st1.sigmaVal st1.piVal) psTreeIn).val.1).cost ≤ 34 * n := by
      rw [hθ_eq]; simp only [hpi_st1, hsig_st1]
      change (fillPArraysAuxM st1.paramRanks st1.staticRanks pfTab.pFuncArr pfTab.distCount
        (pi T.toList) (sigma T.toList) annTree).cost ≤ 34 * n
      have h6 := hst6.2.2
      rw [hst3.1] at h6
      have hnc := CompactTrie.nodeCount_le_two_mul_leafCount_sub_one psTreeIn hv.compact
      have hlc := hv.leafCount_eq
      have hB_sig : psTreeIn.branchingPNodeCount θ * sigma T.toList ≤ 2 * n := by
        have := le_trans (Nat.mul_le_mul_left _ (le_max_left (sigma T.toList) (pi T.toList)))
          (hst3.2.2.1 ▸ hlem1)
        exact this
      have hB_pi : psTreeIn.branchingPNodeCount θ * pi T.toList ≤ 2 * n :=
        hst3.2.2.1 ▸ hBpi_le
      have hB_le : psTreeIn.branchingPNodeCount θ ≤ n := hst3.2.2.1 ▸ hB_le_n
      have hmul : psTreeIn.branchingPNodeCount θ * (4 * sigma T.toList + 5 * pi T.toList + 6) =
          4 * (psTreeIn.branchingPNodeCount θ * sigma T.toList) +
          5 * (psTreeIn.branchingPNodeCount θ * pi T.toList) +
          6 * psTreeIn.branchingPNodeCount θ := by ring
      dsimp only [θ] at hB_sig hB_pi hB_le hmul
      omega
    have hstep := Nat.add_le_add hc1 (Nat.add_le_add hc2a (Nat.add_le_add hc2b
      (Nat.add_le_add hc3 (Nat.add_le_add hc45 (Nat.add_le_add hc6 (le_refl 0))))))
    have hring1 : (9 * (c₁ + c₂) + 12) * n = 9 * (c₁ + c₂) * n + 12 * n := by ring
    have hring2 : (9 * (c₁ + c₂) + 146) * n = 9 * (c₁ + c₂) * n + 146 * n := by ring
    exact le_trans hstep (by omega)

/-- End-to-end corollary combining **Theorem 2** (`buildPSTrayM`), static perfect hashing
(`exists_staticRankDict_of_nodup`), and **Theorem 1** (`pstrayQueryM_spec`):
from `PSTree(T)` we obtain a `QueryPSTray` using `O(n)` words of space (when `K ≤ c₀ * n + 1`)
that answers every nonempty PPM query `P` in `O(|P| + log(σ + π) + occ)` deterministic RAM time. -/
theorem theorem2_build_query_pstray {K U : ℕ} (T : Array (PSym (Fin K) (Fin U)))
    {dollar : Fin U} (hend : HasEndMarker T.toList dollar)
    (c₀ c₁ c₂ : ℕ) (hK_lin : K ≤ c₀ * T.size + 1)
    (hK : K ≤ (T.size + 1) ^ c₁) (hU : U ≤ (T.size + 1) ^ c₂)
    {psaList : List ℕ} (hpsa : IsPSA T.toList psaList)
    (psTreeIn : CompactTrie (Fin U)) (hv : ValidPSTree T.toList psaList 0 T.size psTreeIn) :
    ∃ (q : QueryPSTray K U T.toList),
      q.spaceWords ≤ (41 + 2 * c₀) * T.size + 17 ∧
      ∀ (P : Array (PSym (Fin K) (Fin U))), 0 < P.size →
        let res := pstrayQueryM q P
        res.val.1.toList.Nodup ∧
        (∀ pos, pos ∈ res.val.1.toList ↔ IsPPMOccurrence T.toList P.toList pos) ∧
        res.val.2.1.size = K ∧ (∀ i, i < K → res.val.2.1[i]! = 0) ∧
        res.val.2.2.size = K ∧ (∀ i, i < K → res.val.2.2[i]! = 0) ∧
        res.cost ≤
          44 * P.size + 136 * (Nat.log 2 (pi T.toList + sigma T.toList) + 1) +
            3 * res.val.1.size + 47 := by
  obtain ⟨⟨tray, _, _, hplcp_eq, _, _, _⟩, hseg, _⟩ :=
    theorem2_pstray_construction T hend c₁ c₂ hK hU hpsa psTreeIn hv
  obtain ⟨dict, hd_space, hd_cost, hd_mem, hd_nmem⟩ :=
    exists_staticRankDict_of_nodup (U := U) (keys := sortedStatics T.toList)
      (nodup_sortedStatics T.toList)
  let q : QueryPSTray K U T.toList := {
    prevT := tray.prevT
    psaArr := tray.psaArr
    plcpArr := tray.plcpArr
    lcpTree := (buildPSTrayM T c₁ c₂ psTreeIn).val.2.2.2.1
    tree := QueryTrayTree.ofTrayTree tray.tree
    staticDict := dict
    piVal := pi T.toList
    prevBucket := Array.replicate K 0
    speBucket := Array.replicate K 0
    prevT_eq := tray.prevT_eq
    isPSA := tray.isPSA
    plcp_eq := tray.plcp_eq
    validLcpTree := by rwa [← hplcp_eq, tray.plcp_eq] at hseg
    validTree := by rw [QueryTrayTree.toTrayTree_ofTrayTree]; exact tray.validTree
    validTray := by rw [QueryTrayTree.toTrayTree_ofTrayTree]; exact tray.validTray
    staticDict_space := hd_space
    staticDict_cost := hd_cost
    staticDict_mem := hd_mem
    staticDict_not_mem := hd_nmem
    piVal_eq := rfl
    prevBucket_size := by simp
    prevBucket_zero := fun i hi => by
      rw [getElem!_pos (Array.replicate K 0) i (by simp [hi])]; simp
    speBucket_size := by simp
    speBucket_zero := fun i hi => by
      rw [getElem!_pos (Array.replicate K 0) i (by simp [hi])]; simp
  }
  refine ⟨q, by simpa only [Array.length_toList] using q.spaceWords_le hend hK_lin, fun P hP => ?_⟩
  exact pstrayQueryM_spec hend q P hP

/-- **Joint Non-Vacuity Witness (Figure 2, `T = zAxAyyxyAxxy$`, `P = yAx`)**:
Instantiates all standing hypotheses (`HasEndMarker`, integer alphabet bounds `K ≤ (n + 1) ^ c₁`,
`U ≤ (n + 1) ^ c₂`, `IsPSA`, `ValidPSTree`) together with **Theorem 2** (`buildPSTrayM`) and
**Theorem 1** (`pstrayQueryM`) on the Figure 2 text (`n = 13, σ = 2, π = 3`), confirming linear
construction time, linear space, and exact multi-occurrence reporting (`{0, 2, 7}`) for `P = yAx`.
-/
theorem figure2_end_to_end_witness :
    let x : PSym (Fin 3) (Fin 2) := .param 0
    let y : PSym (Fin 3) (Fin 2) := .param 1
    let z : PSym (Fin 3) (Fin 2) := .param 2
    let A : PSym (Fin 3) (Fin 2) := .static 0
    let dol : PSym (Fin 3) (Fin 2) := .static 1
    let T : Array (PSym (Fin 3) (Fin 2)) := #[z, A, x, A, y, y, x, y, A, x, x, y, dol]
    let P : Array (PSym (Fin 3) (Fin 2)) := #[y, A, x]
    (buildPSTrayM T 1 1 (psTree T.toList)).cost ≤ (9 * (1 + 1) + 146) * 13 + 9 * (1 + 1) + 38 ∧
    ∃ (q : QueryPSTray 3 2 T.toList),
      q.spaceWords ≤ (41 + 2 * 1) * 13 + 17 ∧
      let res := pstrayQueryM q P
      res.val.1.toList.Nodup ∧
      (∀ pos, pos ∈ res.val.1.toList ↔ pos = 0 ∨ pos = 2 ∨ pos = 7) ∧
      res.cost ≤ 44 * 3 + 136 * (Nat.log 2 (3 + 2) + 1) + 3 * 3 + 47 := by
  intro x y z A dol T P
  obtain ⟨hend, _, _, hsig, hpi⟩ := figure2_psa_plcp_example
  have hTlist : T.toList = [z, A, x, A, y, y, x, y, A, x, x, y, dol] := rfl
  have hend' : HasEndMarker T.toList 1 := by simpa only [hTlist] using hend
  have hsig' : sigma T.toList = 2 := by simpa only [hTlist] using hsig
  have hpi' : pi T.toList = 3 := by simpa only [hTlist] using hpi
  have hpsa : IsPSA T.toList (psa T.toList) := isPSA_psa T.toList
  have hv : ValidPSTree T.toList (psa T.toList) 0 T.size (psTree T.toList) := by
    simpa only [Array.length_toList] using validPSTree_psTree hend'
  have hK_lin : 3 ≤ 1 * T.size + 1 := by decide
  have hK : 3 ≤ (T.size + 1) ^ 1 := by decide
  have hU : 2 ≤ (T.size + 1) ^ 1 := by decide
  have ht2 := theorem2_pstray_construction T hend' 1 1 hK hU hpsa (psTree T.toList) hv
  obtain ⟨q, hsp, hq⟩ :=
    theorem2_build_query_pstray T hend' 1 1 1 hK_lin hK hU hpsa (psTree T.toList) hv
  have hres := hq P (by decide)
  have hocc_iff : ∀ pos, IsPPMOccurrence T.toList P.toList pos ↔ pos = 0 ∨ pos = 2 ∨ pos = 7 := by
    intro pos
    rw [isPPMOccurrence_iff_prevEncode_prefix (by decide)]
    constructor
    · rintro ⟨hle, hpref⟩
      have hlen : pos < 13 := by
        change pos < 13 at hle
        exact hle
      rcases (by omega : pos = 0 ∨ pos = 1 ∨ pos = 2 ∨ pos = 3 ∨ pos = 4 ∨ pos = 5 ∨
          pos = 6 ∨ pos = 7 ∨ pos = 8 ∨ pos = 9 ∨ pos = 10 ∨ pos = 11 ∨ pos = 12) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exfalso; revert hpref; decide
      · exact Or.inr (Or.inl rfl)
      · exfalso; revert hpref; decide
      · exfalso; revert hpref; decide
      · exfalso; revert hpref; decide
      · exfalso; revert hpref; decide
      · exact Or.inr (Or.inr rfl)
      · exfalso; revert hpref; decide
      · exfalso; revert hpref; decide
      · exfalso; revert hpref; decide
      · exfalso; revert hpref; decide
      · exfalso; revert hpref; decide
    · rintro (rfl | rfl | rfl) <;> exact ⟨by decide, by decide⟩
  have hmem_iff : ∀ pos, pos ∈ (pstrayQueryM q P).val.1.toList ↔ pos = 0 ∨ pos = 2 ∨ pos = 7 :=
    fun pos => (hres.2.1 pos).trans (hocc_iff pos)
  have hsz_res : (pstrayQueryM q P).val.1.size = 3 := by
    have hperm : (pstrayQueryM q P).val.1.toList.Perm [0, 2, 7] := by
      rw [List.perm_ext_iff_of_nodup hres.1 (by decide)]
      intro pos
      simp only [hmem_iff, List.mem_cons, List.not_mem_nil, or_false]
    have hlen := hperm.length_eq
    simpa only [Array.length_toList, List.length_cons, List.length_nil] using hlen
  refine ⟨by simpa only [show T.size = 13 from rfl] using ht2.2.2,
    q, by simpa only [show T.size = 13 from rfl] using hsp, hres.1, hmem_iff, ?_⟩
  have hcost := hres.2.2.2.2.2.2
  rw [hpi', hsig', hsz_res] at hcost
  simpa only [show P.size = 3 from rfl] using hcost

end Theorem2Construction

end Papers.arxiv_2012_10092
