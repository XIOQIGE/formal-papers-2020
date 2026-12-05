module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.LinearMinMergeCorridor
import Mathlib.Tactic.Linarith

/-!
# Deterministic `O(n)` Interleaved Corridor Merge (`mergeConvexHullsM`)

Merges the lower-hull triangulations `T₁` on `P₁` and `T₂` on `P₂` (where `P₁ ⊔ P₂ = {0, ..., n-1}`,
`0, n - 1 ∈ P₁`, and every `g ∈ P₂` is isolated) into the unique globally convex `ArcTri` `T_true`
on `H` in deterministic `O(n)` worst-case ticks.

## Main definitions
* `mergeConvexHullsM`: deterministic `O(n)` hull merge via singly-linked rank-sorted adjacency
  lists, corridor tracing from `(g - 1, g)` for each `g ∈ orig2`, and `O(n)` `ArcTri`
  reconstruction from `eRoot`.

## Main results
* `mergeConvexHullsM_spec`: runs in `≤ 80 * H.size` ticks and returns a `Valid`, `LocallyConvex`
  triangulation of `H`.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: Corridor tracing, reconstruction, and top-level merge -/

private noncomputable def pickP1Aux (H : Array Point2D) (g : MergeGraph) (u v : ℕ) :
    Option ℕ → Option ℕ → Bool
  | some _, none => true
  | none, _ => false
  | some h1, some h2 => lexPosBool (orient3D H[u]! H[v]! H[g.dst[h1]!]! H[g.dst[h2]!]!)

private noncomputable def traceCorridorLoopM (H : Array Point2D) (g : MergeGraph) :
    ℕ → ℕ → ℕ → ℕ → Option ℕ → Option ℕ → MergeState → TimeM ℕ MergeState
  | 0, _, _, _, _, _, st => pure st
  | fuel + 1, u, v, eUV, anchorU, anchorV, st => do
      if ccwRank g.n u v + 1 ≥ g.n then
        pure st
      else
        TimeM.tick 1
        let (st1, c1?) ← scanP1LoopM H g u v anchorU g.n st
        let (st2, c2?) ← scanP2LoopM H g u v anchorV g.n st1
        if pickP1Aux H g u v c1? c2? then
          match c1? with
          | none => pure st2
          | some h1 =>
            let w := g.dst[h1]!
            let eMono := g.ascId[h1]!
            let (st3, eNext) := addAscEdge st2 (min w v) (max w v)
            let st4 :=
              if u < v ∧ v < w then setAscTri st3 eMono v eUV eNext
              else if v < w ∧ w < u then setAscTri st3 eUV w eNext eMono
              else setAscTri st3 eNext u eMono eUV
            traceCorridorLoopM H g fuel w v eNext (some g.twin[h1]!) anchorV st4
        else
          match c2? with
          | none => pure st2
          | some h2 =>
            let w := g.dst[h2]!
            let eMono := g.ascId[h2]!
            let (st3, eNext) := addAscEdge st2 (min u w) (max u w)
            let st4 :=
              if u < v ∧ v < w then setAscTri st3 eNext v eUV eMono
              else if v < w ∧ w < u then setAscTri st3 eUV w eMono eNext
              else setAscTri st3 eMono u eNext eUV
            traceCorridorLoopM H g fuel u w eNext anchorU (some g.twin[h2]!) st4

private noncomputable def traceAllCorridorsLoopM (H : Array Point2D) (g : MergeGraph)
    (orig2 : Array ℕ) (idx : ℕ) (st : MergeState) : TimeM ℕ MergeState := do
  if hi : idx < orig2.size then
    TimeM.tick 1
    let v := orig2[idx]
    let u := v - 1
    let (st0, e0) := addAscEdge st u v
    let st1 ← traceCorridorLoopM H g g.n u v e0 none none st0
    traceAllCorridorsLoopM H g orig2 (idx + 1) st1
  else pure st
termination_by orig2.size - idx

private def reconstructArcTriM (st : MergeState) (e l r : ℕ) : TimeM ℕ ArcTri := do
  TimeM.tick 1
  if _h : r ≤ l + 1 then
    pure (.edge l r)
  else
    match st.apex[e]! with
    | none => pure (.edge l r)
    | some m =>
      if _hm : l < m ∧ m < r then
        let L ← reconstructArcTriM st st.leftE[e]! l m
        let R ← reconstructArcTriM st st.rightE[e]! m r
        pure (.tri l m r L R)
      else pure (.edge l r)
termination_by r - l

/-- **Deterministic `O(n)` Convex-Hull Merge (`mergeConvexHullsM`)**:
Merges `T₁` on `P₁` and `T₂` on `P₂` into the globally convex lower-hull triangulation of `H`. -/
noncomputable def mergeConvexHullsM (H : Array Point2D) (orig1 orig2 : Array ℕ)
    (T1 T2 : ArcTri) : TimeM ℕ ArcTri := do
  let (g, st0, eRoot) ← buildMergeInitM H.size orig1 orig2 T1 T2
  let stFinal ← traceAllCorridorsLoopM H g orig2 0 st0
  reconstructArcTriM stFinal eRoot 0 (H.size - 1)

/-! ### Section 2: Boundary edge helper -/

private theorem hasEdge_boundary_merge {k : ℕ} :
    ∀ {t : ArcTri} {l r i : ℕ}, t.Valid k l r → l ≤ i → i + 1 ≤ r → t.HasEdge i (i + 1) := by
  intro t
  induction t with
  | edge l' r' =>
    rintro l r i ⟨rfl, rfl, h1, _⟩ hi1 hi2
    exact ⟨by omega, by omega⟩
  | tri l' m' r' L R ihL ihR =>
    rintro l r i ⟨rfl, rfl, hlm, hmr, _, hvL, hvR⟩ hi1 hi2
    by_cases him : i < m'
    · exact Or.inr (Or.inl (ihL hvL hi1 (by omega)))
    · exact Or.inr (Or.inr (ihR hvR (by omega) hi2))

/-! ### Section 3: Corridor tracing loop specification (`traceCorridorLoopM_spec`) -/

private theorem traceCorridorLoopM_spec {H H1 H2 : Array Point2D}
    (hH : IsLowerLeftConvexChain H.toList)
    (hH1 : IsLowerLeftConvexChain H1.toList) (hH2 : IsLowerLeftConvexChain H2.toList)
    {orig1 orig2 : Array ℕ} (hsz1 : H1.size = orig1.size) (hsz2 : H2.size = orig2.size)
    (heq1 : ∀ k (hk : k < orig1.size), H1[k]! = H[orig1[k]]!)
    (heq2 : ∀ k (hk : k < orig2.size), H2[k]! = H[orig2[k]]!)
    (hbnd1 : ∀ k (hk : k < orig1.size), orig1[k] < H.size)
    (hbnd2 : ∀ k (hk : k < orig2.size), orig2[k] < H.size)
    (hmono1 : ∀ a b (ha : a < orig1.size) (hb : b < orig1.size), a < b → orig1[a] < orig1[b])
    (hmono2 : ∀ a b (ha : a < orig2.size) (hb : b < orig2.size), a < b → orig2[a] < orig2[b])
    {inP1 : ℕ → Prop} [DecidablePred inP1]
    (hP1_iff : ∀ x < H.size, inP1 x ↔ ∃ k < orig1.size, orig1[k]! = x)
    (hP2_iff : ∀ x < H.size, ¬ inP1 x ↔ ∃ k < orig2.size, orig2[k]! = x)
    {T_true T1 T2 : ArcTri}
    (hvT : T_true.Valid H.size 0 (H.size - 1)) (hlcT : T_true.LocallyConvex H)
    (hv1 : T1.Valid H1.size 0 (H1.size - 1)) (hlc1 : T1.LocallyConvex H1)
    (hv2 : T2.Valid H2.size 0 (H2.size - 1)) (hlc2 : T2.LocallyConvex H2)
    {g : MergeGraph} {st0 : MergeState} (hgn : g.n = H.size) (hn : 4 ≤ H.size)
    (hmeta : ∀ h < g.src.size, g.src[h]! < H.size ∧ g.dst[h]! < H.size ∧ g.src[h]! ≠ g.dst[h]! ∧
      g.twin[h]! < g.src.size ∧ g.twin[g.twin[h]!]! = h ∧
      g.src[g.twin[h]!]! = g.dst[h]! ∧ g.dst[g.twin[h]!]! = g.src[h]! ∧
      g.ascId[g.twin[h]!]! = g.ascId[h]! ∧ g.ascId[h]! < st0.edgeL.size ∧
      ((g.src[h]! = st0.edgeL[g.ascId[h]!]! ∧ g.dst[h]! = st0.edgeR[g.ascId[h]!]!) ∨
       (g.src[h]! = st0.edgeR[g.ascId[h]!]! ∧ g.dst[h]! = st0.edgeL[g.ascId[h]!]!)) ∧
      (g.isP1[h]! = true →
        ∃ a b, a < orig1.size ∧ b < orig1.size ∧ T1.HasUndirEdge a b ∧
          g.src[h]! = orig1[a]! ∧ g.dst[h]! = orig1[b]!) ∧
      (g.isP1[h]! = false →
        ∃ a b, a < orig2.size ∧ b < orig2.size ∧ T2.HasUndirEdge a b ∧
          g.src[h]! = orig2[a]! ∧ g.dst[h]! = orig2[b]!))
    (hcomp1 : ∀ a b, T1.HasEdge a b →
      ∃ e < st0.edgeL.size, st0.edgeL[e]! = orig1[a]! ∧ st0.edgeR[e]! = orig1[b]! ∧
        (∃ h < g.src.size, g.ascId[h]! = e ∧ g.src[h]! = orig1[a]! ∧ g.dst[h]! = orig1[b]!) ∧
        (∃ h < g.src.size, g.ascId[h]! = e ∧ g.src[h]! = orig1[b]! ∧ g.dst[h]! = orig1[a]!))
    (hcomp2 : ∀ a b, T2.HasEdge a b →
      ∃ e < st0.edgeL.size, st0.edgeL[e]! = orig2[a]! ∧ st0.edgeR[e]! = orig2[b]! ∧
        (∃ h < g.src.size, g.ascId[h]! = e ∧ g.src[h]! = orig2[a]! ∧ g.dst[h]! = orig2[b]!) ∧
        (∃ h < g.src.size, g.ascId[h]! = e ∧ g.src[h]! = orig2[b]! ∧ g.dst[h]! = orig2[a]!)) :
    ∀ (fuel u v eUV : ℕ) (anchorU anchorV : Option ℕ)
      (Vis : List (ℕ × ℕ × ℕ)) (BichSeen : List (ℕ × ℕ)) (st : MergeState),
      H.size - ccwRank H.size u v ≤ fuel →
      u < H.size → v < H.size → inP1 u → ¬ inP1 v → T_true.HasUndirEdge u v →
      EdgeExtends st0 st →
      eUV < st.edgeL.size → st.edgeL[eUV]! = min u v → st.edgeR[eUV]! = max u v →
      ListInv g T_true st →
      EdgeInv H.size inP1 T_true Vis BichSeen st →
      (∀ e ∈ (corridorTris hH hvT hlcT inP1 fuel u v).2, e ∉ BichSeen) →
      (corridorTris hH hvT hlcT inP1 fuel u v).2.Nodup →
      (∀ a, anchorU = some a → a ∈ chainAux st.next g.n st.head[u]! ∧
        ccwRank H.size u g.dst[a]! < ccwRank H.size u v) →
      (∀ c ∈ tailAfter g st u anchorU, ccwRank H.size u g.dst[c]! < ccwRank H.size u v →
        ¬ T_true.HasUndirEdge u g.dst[c]!) →
      (∀ a, anchorV = some a → a ∈ chainAux st.next g.n st.head[v]! ∧
        cwRank H.size v g.dst[a]! < cwRank H.size v u) →
      (∀ c ∈ tailAfter g st v anchorV, cwRank H.size v g.dst[c]! < cwRank H.size v u →
        ¬ T_true.HasUndirEdge v g.dst[c]!) →
      let st' := (traceCorridorLoopM H g fuel u v eUV anchorU anchorV st).ret
      let cor := corridorTris hH hvT hlcT inP1 fuel u v
      (traceCorridorLoopM H g fuel u v eUV anchorU anchorV st).time + chainPot g.n st' =
        3 * cor.1.length + chainPot g.n st ∧
      ListInv g T_true st' ∧
      EdgeExtends st st' ∧
      EdgeInv H.size inP1 T_true (cor.1.reverse ++ Vis) (cor.2.reverse ++ BichSeen) st' := by
  intro fuel
  have hflag1 : ∀ u < H.size, inP1 u → ∀ h < g.src.size, g.src[h]! = u → g.isP1[h]! = true := by
    intro u hu hpu h hh hs
    cases hp : g.isP1[h]! with
    | true => rfl
    | false =>
      obtain ⟨a, _, ha, _, _, hsa, _⟩ := (hmeta h hh).2.2.2.2.2.2.2.2.2.2.2 hp
      exact ((hP2_iff u hu).mpr ⟨a, ha, hsa.symm.trans hs⟩ hpu).elim
  have hflag2 : ∀ v < H.size, ¬ inP1 v → ∀ h < g.src.size, g.src[h]! = v →
      g.isP1[h]! = false := by
    intro v hv hnv h hh hs
    cases hp : g.isP1[h]! with
    | false => rfl
    | true =>
      obtain ⟨a, _, ha, _, _, hsa, _⟩ := (hmeta h hh).2.2.2.2.2.2.2.2.2.2.1 hp
      exact (hnv ((hP1_iff v hv).mpr ⟨a, ha, hsa.symm.trans hs⟩)).elim
  induction fuel with
  | zero =>
    intro u v eUV anchorU anchorV Vis BichSeen st hf hu hv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have : ccwRank H.size u v < H.size := by
      simp only [ccwRank_mod_eq]; exact Nat.mod_lt _ (by omega)
    omega
  | succ f ih =>
    intro u v eUV anchorU anchorV Vis BichSeen st hf hu hv hpu hnv hE hext0 heUV hUVL hUVR
      hlinv heinv hfresh hnd_es hancU hcdU hancV hcdV
    have huv : u ≠ v := fun h ↦ hnv (h ▸ hpu)
    by_cases hstop : ccwRank g.n u v + 1 ≥ g.n
    · have hcond : ¬ (u < H.size ∧ v < H.size ∧ u ≠ v ∧ T_true.HasUndirEdge u v ∧
          ccwRank H.size u v < H.size - 1) := by rw [hgn] at hstop; omega
      dsimp only
      rw [traceCorridorLoopM, ite_eq_left hstop, corridorTris_succ, dite_eq_right hcond]
      simp only [TimeM.ret_pure, TimeM.time_pure, List.length_nil, mul_zero, zero_add,
        List.reverse_nil, List.nil_append]
      exact ⟨trivial, hlinv, EdgeExtends.refl st, heinv⟩
    · have hrk_lt : ccwRank H.size u v < H.size - 1 := by rw [hgn] at hstop; omega
      have hcond : u < H.size ∧ v < H.size ∧ u ≠ v ∧ T_true.HasUndirEdge u v ∧
          ccwRank H.size u v < H.size - 1 := ⟨hu, hv, huv, hE, hrk_lt⟩
      dsimp only
      rw [traceCorridorLoopM, ite_eq_right hstop, corridorTris_succ, dite_eq_left hcond]
      rw [corridorTris_succ, dite_eq_left hcond] at hfresh hnd_es
      dsimp only at hfresh hnd_es ⊢
      simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      set w := Classical.choose
        (true_left_tri_of_bridge hH hvT hlcT hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
          hcond.2.2.2.2)
      have hw := Classical.choose_spec
        (true_left_tri_of_bridge hH hvT hlcT hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
          hcond.2.2.2.2)
      obtain ⟨hw_lt, hwu, hwv, hrk_w, htri_w, hEuw, hEvw, hbeat_w⟩ := hw
      have hcyc_w := (ccwRank_lt_iff_cyc3 hu hv hw_lt huv hwu.symm).mp hrk_w
      have htri_sort : T_true.HasTri (sortTriple u v w).1 (sortTriple u v w).2.1
          (sortTriple u v w).2.2 := sortTriple_hasTri hvT hcyc_w htri_w
      have hinc := ccwRank_step_inc hu hv hw_lt huv hwu.symm hwv.symm hrk_w
      change ccwRank H.size u v < ccwRank H.size w v ∧
        ccwRank H.size u v < ccwRank H.size u w at hinc
      obtain ⟨u', hu', hu'_eq⟩ := (hP1_iff u hu).mp hpu
      obtain ⟨v', hv', hv'_eq⟩ := (hP2_iff v hv).mp hnv
      -- Step 1: Run `scanP1LoopM`:
      have hs1 := scanP1LoopM_spec hH hH1 hsz1 heq1 hbnd1 hmono1 hvT hlcT hv1 hlc1 hgn hn
        (fun h hh ↦ ⟨(hmeta h hh).1, (hmeta h hh).2.1, (hmeta h hh).2.2.1,
          (hmeta h hh).2.2.2.2.2.2.2.2.2.2.1⟩)
        hu' (by rw [← getElem!_pos orig1 u' hu', hu'_eq]) hv
        (fun k hk heq ↦ hnv ((hP1_iff v hv).mpr ⟨k, hk, heq⟩))
        (hflag1 u hu hpu) anchorU g.n st hlinv
        (fun a ha ↦ (hancU a ha).1) (tailAfter_len_le hlinv (by omega) u anchorU) hcdU
      dsimp only at hs1
      set r1 := (scanP1LoopM H g u v anchorU g.n st).ret
      set st1 := r1.1
      set c1? := r1.2
      have hdisjU := anchor_disjoint_of_src_ne hlinv (by omega) (by omega) (by omega) huv anchorU
        (fun a ha ↦ (hancU a ha).1)
      have hpres1 := scanP1LoopM_preserves_chain_ne H g huv anchorU g.n st hdisjU.1 hdisjU.2
      dsimp only at hpres1
      have htailV1 : tailAfter g st1 v anchorV = tailAfter g st v anchorV :=
        tailAfter_eq_of_preserves g anchorV (fun a ha ↦ (hancV a ha).1)
          hpres1.2.1 hpres1.2.2
      have hancV1 : ∀ a, anchorV = some a → a ∈ chainAux st1.next g.n st1.head[v]! :=
        fun a ha ↦ hpres1.2.1.symm ▸ (hancV a ha).1
      have hlinv1 : ListInv g T_true st1 := hs1.2.1
      have heinv1 : EdgeInv H.size inP1 T_true Vis BichSeen st1 :=
        heinv.of_same_edges hs1.2.2.2.2.2.1 hs1.2.2.2.2.2.2.1 hs1.2.2.2.2.2.2.2.1
          hs1.2.2.2.2.2.2.2.2.1 hs1.2.2.2.2.2.2.2.2.2
      -- Step 2: Run `scanP2LoopM`:
      have hs2 := scanP2LoopM_spec hH hH2 hsz2 heq2 hbnd2 hmono2 hvT hlcT hv2 hlc2 hgn hn
        (fun h hh ↦ ⟨(hmeta h hh).1, (hmeta h hh).2.1, (hmeta h hh).2.2.1,
          (hmeta h hh).2.2.2.2.2.2.2.2.2.2.2⟩)
        hv' (by rw [← getElem!_pos orig2 v' hv', hv'_eq]) hu
        (fun k hk heq ↦ (hP2_iff u hu).mpr ⟨k, hk, heq⟩ hpu)
        (hflag2 v hv hnv) anchorV g.n st1 hlinv1
        hancV1 (tailAfter_len_le hlinv1 (by omega) v anchorV) (by rw [htailV1]; exact hcdV)
      dsimp only at hs2
      set r2 := (scanP2LoopM H g u v anchorV g.n st1).ret
      set st2 := r2.1
      set c2? := r2.2
      have hdisjV := anchor_disjoint_of_src_ne hlinv1 (by omega) (by omega) (by omega) huv.symm
        anchorV hancV1
      have hpres2 := scanP2LoopM_preserves_chain_ne H g huv.symm anchorV g.n st1 hdisjV.1 hdisjV.2
      dsimp only at hpres2
      have htailU2 : tailAfter g st2 u anchorU = tailAfter g st1 u anchorU :=
        tailAfter_eq_of_preserves g anchorU hs1.2.2.1 hpres2.2.1 hpres2.2.2
      have hancU2 : ∀ a, anchorU = some a → a ∈ chainAux st2.next g.n st2.head[u]! :=
        fun a ha ↦ hpres2.2.1.symm ▸ hs1.2.2.1 a ha
      have hlinv2 : ListInv g T_true st2 := hs2.2.1
      have heinv2 : EdgeInv H.size inP1 T_true Vis BichSeen st2 :=
        heinv1.of_same_edges hs2.2.2.2.2.2.1 hs2.2.2.2.2.2.2.1 hs2.2.2.2.2.2.2.2.1
          hs2.2.2.2.2.2.2.2.2.1 hs2.2.2.2.2.2.2.2.2.2
      have hst2_eL : st2.edgeL = st.edgeL := hs2.2.2.2.2.2.1.trans hs1.2.2.2.2.2.1
      have hst2_eR : st2.edgeR = st.edgeR := hs2.2.2.2.2.2.2.1.trans hs1.2.2.2.2.2.2.1
      have hext0_2 : EdgeExtends st0 st2 :=
        ⟨by rw [hst2_eL]; exact hext0.1, fun e he ↦ by
          rw [hst2_eL, hst2_eR]; exact hext0.2 e he⟩
      have hext_st2 : EdgeExtends st st2 :=
        ⟨by rw [hst2_eL], fun _ _ ↦ ⟨by rw [hst2_eL], by rw [hst2_eR]⟩⟩
      -- Helper to unpack edge `(eMono, h)` endpoints:
      have hasc_ep : ∀ h < g.src.size, g.ascId[h]! < st2.edgeL.size ∧
          st2.edgeL[g.ascId[h]!]! = min g.src[h]! g.dst[h]! ∧
          st2.edgeR[g.ascId[h]!]! = max g.src[h]! g.dst[h]! := by
        intro h hh
        have hm := hmeta h hh
        have he_lt := lt_of_lt_of_le hm.2.2.2.2.2.2.2.2.1 hext0_2.1
        have he_eq := hext0_2.2 g.ascId[h]! hm.2.2.2.2.2.2.2.2.1
        have hbd := heinv2.bounds g.ascId[h]! he_lt
        rw [he_eq.1, he_eq.2] at hbd ⊢
        refine ⟨he_lt, ?_, ?_⟩ <;>
          rcases hm.2.2.2.2.2.2.2.2.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rw [h1, h2] <;> omega
      -- Branch on `inP1 w`:
      by_cases hpw : inP1 w
      · -- **Case 1: `w ∈ P₁` (`nx = (w, v)`)**:
        obtain ⟨w', hw', hw'_eq⟩ := (hP1_iff w hw_lt).mp hpw
        have hE_uw_T1 : T1.HasUndirEdge u' w' := by
          rcases lt_or_gt_of_ne (show u' ≠ w' from fun h ↦
              hwu (hw'_eq.symm.trans (h ▸ hu'_eq))) with hlt | hgt
          · refine Or.inl (mono_edge_of_true_mem_sub hH hH1 hsz1 heq1 hbnd1 hmono1 hvT hlcT hv1 hlc1
              hu' hw' hlt ?_)
            have hlt_orig := hmono1 u' w' hu' hw' hlt
            rw [← getElem!_pos orig1 u' hu', hu'_eq, ← getElem!_pos orig1 w' hw',
              hw'_eq] at hlt_orig
            rw [← getElem!_pos orig1 u' hu', hu'_eq, ← getElem!_pos orig1 w' hw', hw'_eq]
            rcases hEuw with h1 | h1
            · exact h1
            · have := ArcTri.hasEdge_bounds hvT h1; omega
          · refine Or.inr (mono_edge_of_true_mem_sub hH hH1 hsz1 heq1 hbnd1 hmono1 hvT hlcT hv1 hlc1
              hw' hu' hgt ?_)
            have hgt_orig := hmono1 w' u' hw' hu' hgt
            rw [← getElem!_pos orig1 u' hu', hu'_eq, ← getElem!_pos orig1 w' hw',
              hw'_eq] at hgt_orig
            rw [← getElem!_pos orig1 u' hu', hu'_eq, ← getElem!_pos orig1 w' hw', hw'_eq]
            rcases hEuw with h1 | h1
            · have := ArcTri.hasEdge_bounds hvT h1; omega
            · exact h1
        obtain ⟨hw_he, hw_he_lt, _, hw_src, hw_dst⟩ :
            ∃ h < g.src.size, g.ascId[h]! < st0.edgeL.size ∧ g.src[h]! = u ∧ g.dst[h]! = w := by
          rcases hE_uw_T1 with h1 | h1
          · obtain ⟨e, he, _, _, ⟨h, hh, ha, hs, hd⟩, _⟩ := hcomp1 u' w' h1
            exact ⟨h, hh, ha ▸ he, hs.trans hu'_eq, hd.trans hw'_eq⟩
          · obtain ⟨e, he, _, _, _, ⟨h, hh, ha, hs, hd⟩⟩ := hcomp1 w' u' h1
            exact ⟨h, hh, ha ▸ he, hs.trans hu'_eq, hd.trans hw'_eq⟩
        have hw_alive1 : hw_he ∈ chainAux st1.next g.n st1.head[u]! :=
          hw_src ▸ hlinv1.true_alive hw_he hw_he_lt (by rw [hw_src, hw_dst]; exact hEuw)
        have hw_tail1 : hw_he ∈ tailAfter g st1 u anchorU := by
          refine hlinv1.mem_tailAfter_of_rank_gt (by omega) (by omega) hs1.2.2.1 hw_alive1
            (fun a ha ↦ ?_)
          have ha_info := hlinv1.chain_mem_info (by omega) (hs1.2.2.1 a ha)
          have ha_p1 := hflag1 u hu hpu a ha_info.1 ha_info.2
          have hw_p1 := hflag1 u hu hpu hw_he hw_he_lt hw_src
          simp only [rankOf_eq, ha_p1, hw_p1, ha_info.2, hw_src, hw_dst, hgn, ↓reduceIte]
          exact lt_trans (hancU a ha).2 hrk_w
        -- Therefore `c1? = some h1` with `g.dst[h1]! = w`:
        have hc1_some : ∃ h1, c1? = some h1 ∧ h1 < g.src.size ∧ g.src[h1]! = u ∧
            g.dst[h1]! = w := by
          cases hc1 : c1? with
          | none =>
            have hnil := hs1.2.2.2.2.1; rw [hc1] at hnil; rw [hnil] at hw_tail1; simp at hw_tail1
          | some h1 =>
            have hspec1 := hs1.2.2.2.2.1; rw [hc1] at hspec1
            obtain ⟨h1_mem, h1_src, h1_rk, h1_best⟩ := hspec1
            have h1_ch := tailAfter_subset_chain hlinv1 (by omega) anchorU hs1.2.2.1 h1 h1_mem
            have h1_info := hlinv1.chain_mem_info (by omega) h1_ch
            have h1_meta := hmeta h1 h1_info.1
            have h1_dst_ne_v : g.dst[h1]! ≠ v := by
              have h1_p1 := hflag1 u hu hpu h1 h1_info.1 h1_src
              obtain ⟨_, b', _, hb', _, _, hdb⟩ := h1_meta.2.2.2.2.2.2.2.2.2.2.1 h1_p1
              exact fun heq ↦ hnv ((hP1_iff v hv).mpr ⟨b', hb', hdb.symm.trans heq⟩)
            have h1_dst : g.dst[h1]! = w := by
              by_contra hne
              rcases h1_best hw_he hw_tail1 with rfl | hbt
              · exact hne hw_dst
              · rw [hw_dst] at hbt
                exact bridgeBeat_asym (hbeat_w g.dst[h1]! h1_meta.2.1 (h1_src ▸ h1_meta.2.2.1.symm)
                  h1_dst_ne_v hne h1_rk) hbt
            exact ⟨h1, rfl, h1_info.1, h1_src, h1_dst⟩
        obtain ⟨h1, hc1_eq, h1_lt, h1_src, h1_dst⟩ := hc1_some
        -- Show `pickP1Aux H g u v c1? c2? = true`:
        have hpick : pickP1Aux H g u v c1? c2? = true := by
          rw [hc1_eq]
          rcases Option.eq_none_or_eq_some c2? with hc2 | ⟨h2, hc2⟩
          · rw [hc2]; rfl
          · rw [hc2]
            have hspec2 := hs2.2.2.2.2.1; rw [hc2] at hspec2
            obtain ⟨h2_mem, h2_src, h2_rk, _⟩ := hspec2
            have h2_ch := tailAfter_subset_chain hlinv2 (by omega) anchorV hs2.2.2.1 h2 h2_mem
            have h2_info := hlinv2.chain_mem_info (by omega) h2_ch
            have h2_meta := hmeta h2 h2_info.1
            have h2_p2 := hflag2 v hv hnv h2 h2_info.1 h2_src
            obtain ⟨_, b', _, hb', _, _, hdb⟩ := h2_meta.2.2.2.2.2.2.2.2.2.2.2 h2_p2
            have h2_not1 : ¬ inP1 g.dst[h2]! :=
              (hP2_iff g.dst[h2]! h2_meta.2.1).mpr ⟨b', hb', hdb.symm⟩
            have h2_ne_u : g.dst[h2]! ≠ u := fun h ↦ h2_not1 (h ▸ hpu)
            have h2_ne_v : g.dst[h2]! ≠ v := h2_src ▸ h2_meta.2.2.1.symm
            have h2_ne_w : g.dst[h2]! ≠ w := fun h ↦ h2_not1 (h ▸ hpw)
            have h2_ccw : ccwRank H.size u v < ccwRank H.size u g.dst[h2]! :=
              (ccwRank_lt_iff_cwRank_lt hu hv h2_meta.2.1 huv h2_ne_u.symm h2_ne_v.symm).mpr h2_rk
            rw [pickP1Aux, h1_dst, lexPosBool_eq_true]
            exact hbeat_w g.dst[h2]! h2_meta.2.1 h2_ne_u h2_ne_v h2_ne_w h2_ccw
        -- Unfold the `pickP1 = true` branch and `if inP1 w` in `corridorTris`:
        simp only [hpw, ↓reduceIte] at hfresh hnd_es
        rw [hpick]
        simp only [↓reduceIte, hc1_eq, h1_dst, hpw]
        have hfresh_hd : (min w v, max w v) ∉ BichSeen :=
          hfresh (min w v, max w v) (List.mem_cons_self ..)
        have hnd_cons := List.nodup_cons.mp hnd_es
        have hnot_mono_wv : ¬ isMonoEdge inP1 (min w v) (max w v) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · rcases lt_or_gt_of_ne hwv with h | h
            · rw [max_eq_right h.le] at h2; exact hnv h2
            · rw [min_eq_right h.le] at h1; exact hnv h1
          · rcases lt_or_gt_of_ne hwv with h | h
            · rw [min_eq_left h.le] at h1; exact h1 hpw
            · rw [max_eq_left h.le] at h2; exact h2 hpw
        have hadd := heinv2.addAscEdge_spec (l := min w v) (r := max w v)
          (by omega) (by omega) hnot_mono_wv hfresh_hd
        dsimp only at hadd
        set res3 := addAscEdge st2 (min w v) (max w v)
        set st3 := res3.1
        set eNext := res3.2
        have heMono_ep := hasc_ep h1 h1_lt
        rw [h1_src, h1_dst] at heMono_ep
        have heUV_3 : eUV < st3.edgeL.size ∧ st3.edgeL[eUV]! = min u v ∧
            st3.edgeR[eUV]! = max u v :=
          ⟨lt_of_lt_of_le (by rw [hst2_eL]; exact heUV) hadd.2.1.1,
            (hadd.2.1.2 eUV (by rw [hst2_eL]; exact heUV)).1.trans (by rw [hst2_eL]; exact hUVL),
            (hadd.2.1.2 eUV (by rw [hst2_eL]; exact heUV)).2.trans (by rw [hst2_eR]; exact hUVR)⟩
        have heMono_3 : g.ascId[h1]! < st3.edgeL.size ∧ st3.edgeL[g.ascId[h1]!]! = min u w ∧
            st3.edgeR[g.ascId[h1]!]! = max u w :=
          ⟨lt_of_lt_of_le heMono_ep.1 hadd.2.1.1,
            (hadd.2.1.2 _ heMono_ep.1).1.trans heMono_ep.2.1,
            (hadd.2.1.2 _ heMono_ep.1).2.trans heMono_ep.2.2⟩
        -- Verify `setAscTri` in all 3 cyclic orientations of `(u, v, w)`:
        set st4 :=
          if u < v ∧ v < w then setAscTri st3 g.ascId[h1]! v eUV eNext
          else if v < w ∧ w < u then setAscTri st3 eUV w eNext g.ascId[h1]!
          else setAscTri st3 eNext u g.ascId[h1]! eUV
        have hst4_ok :
            EdgeInv H.size inP1 T_true (sortTriple u v w :: Vis) ((min w v, max w v) :: BichSeen)
              st4 ∧
            EdgeExtends st3 st4 ∧
            st4.head = st2.head ∧ st4.next = st2.next := by
          rcases hcyc_w with ⟨h1c, h2c⟩ | ⟨h1c, h2c⟩ | ⟨h1c, h2c⟩
          · have hs_eq : sortTriple u v w = (u, v, w) := by
              rw [sortTriple_eq, ite_eq_left ⟨h1c, h2c⟩]
            have hst4_eq : st4 = setAscTri st3 g.ascId[h1]! v eUV eNext := by
              change (if u < v ∧ v < w then _ else _) = _; rw [ite_eq_left ⟨h1c, h2c⟩]
            rw [hs_eq, hst4_eq]
            have hset := hadd.1.setAscTri_spec hvT heMono_3.1 heUV_3.1 hadd.2.2.2.1
              (by rw [heMono_3.2.1, heMono_3.2.2, min_eq_left (by omega), max_eq_right (by omega)]
                  rwa [hs_eq] at htri_sort)
              (by rw [heUV_3.2.1, heMono_3.2.1, min_eq_left (by omega), min_eq_left (by omega)])
              (by rw [heUV_3.2.2, max_eq_right (by omega)])
              (by rw [hadd.2.2.2.2.1, min_eq_right (by omega)])
              (by rw [hadd.2.2.2.2.2.1, heMono_3.2.2, max_eq_left (by omega),
                  max_eq_right (by omega)])
            dsimp only at hset
            have htup : (st3.edgeL[g.ascId[h1]!]!, v, st3.edgeR[g.ascId[h1]!]!) = (u, v, w) := by
              rw [heMono_3.2.1, heMono_3.2.2, min_eq_left (by omega), max_eq_right (by omega)]
            rw [htup] at hset
            exact ⟨hset.1, hset.2.1, hset.2.2.1.trans hadd.2.2.2.2.2.2.1,
              hset.2.2.2.1.trans hadd.2.2.2.2.2.2.2⟩
          · have hnot1 : ¬ (u < v ∧ v < w) := by omega
            have hs_eq : sortTriple u v w = (v, w, u) := by
              rw [sortTriple_eq, ite_eq_right hnot1, ite_eq_left ⟨h1c, h2c⟩]
            have hst4_eq : st4 = setAscTri st3 eUV w eNext g.ascId[h1]! := by
              change (if u < v ∧ v < w then _ else if v < w ∧ w < u then _ else _) = _
              rw [ite_eq_right hnot1, ite_eq_left ⟨h1c, h2c⟩]
            rw [hs_eq, hst4_eq]
            have hset := hadd.1.setAscTri_spec hvT heUV_3.1 hadd.2.2.2.1 heMono_3.1
              (by rw [heUV_3.2.1, heUV_3.2.2, min_eq_right (by omega), max_eq_left (by omega)]
                  rwa [hs_eq] at htri_sort)
              (by rw [hadd.2.2.2.2.1, heUV_3.2.1, min_eq_right (by omega), min_eq_right (by omega)])
              (by rw [hadd.2.2.2.2.2.1, max_eq_left (by omega)])
              (by rw [heMono_3.2.1, min_eq_right (by omega)])
              (by rw [heMono_3.2.2, heUV_3.2.2, max_eq_left (by omega), max_eq_left (by omega)])
            dsimp only at hset
            have htup : (st3.edgeL[eUV]!, w, st3.edgeR[eUV]!) = (v, w, u) := by
              rw [heUV_3.2.1, heUV_3.2.2, min_eq_right (by omega), max_eq_left (by omega)]
            rw [htup] at hset
            exact ⟨hset.1, hset.2.1, hset.2.2.1.trans hadd.2.2.2.2.2.2.1,
              hset.2.2.2.1.trans hadd.2.2.2.2.2.2.2⟩
          · have hnot1 : ¬ (u < v ∧ v < w) := by omega
            have hnot2 : ¬ (v < w ∧ w < u) := by omega
            have hs_eq : sortTriple u v w = (w, u, v) := by
              rw [sortTriple_eq, ite_eq_right hnot1, ite_eq_right hnot2]
            have hst4_eq : st4 = setAscTri st3 eNext u g.ascId[h1]! eUV := by
              change (if u < v ∧ v < w then _ else if v < w ∧ w < u then _ else _) = _
              rw [ite_eq_right hnot1, ite_eq_right hnot2]
            rw [hs_eq, hst4_eq]
            have hset := hadd.1.setAscTri_spec hvT hadd.2.2.2.1 heMono_3.1 heUV_3.1
              (by rw [hadd.2.2.2.2.1, hadd.2.2.2.2.2.1, min_eq_left (by omega),
                  max_eq_right (by omega)]
                  rwa [hs_eq] at htri_sort)
              (by rw [heMono_3.2.1, hadd.2.2.2.2.1, min_eq_right (by omega),
                min_eq_left (by omega)])
              (by rw [heMono_3.2.2, max_eq_left (by omega)])
              (by rw [heUV_3.2.1, min_eq_left (by omega)])
              (by rw [heUV_3.2.2, hadd.2.2.2.2.2.1, max_eq_right (by omega),
                  max_eq_right (by omega)])
            dsimp only at hset
            have htup : (st3.edgeL[eNext]!, u, st3.edgeR[eNext]!) = (w, u, v) := by
              rw [hadd.2.2.2.2.1, hadd.2.2.2.2.2.1, min_eq_left (by omega), max_eq_right (by omega)]
            rw [htup] at hset
            exact ⟨hset.1, hset.2.1, hset.2.2.1.trans hadd.2.2.2.2.2.2.1,
              hset.2.2.2.1.trans hadd.2.2.2.2.2.2.2⟩
        have hlinv4 : ListInv g T_true st4 := hlinv2.of_same_lists hst4_ok.2.2.1 hst4_ok.2.2.2
        have hpot4 : chainPot g.n st4 = chainPot g.n st2 :=
          chainPot_of_same_lists hst4_ok.2.2.1 hst4_ok.2.2.2
        have hext_st4 : EdgeExtends st st4 :=
          hext_st2.trans (hadd.2.1.trans hst4_ok.2.1)
        have htw_meta := hmeta h1 h1_lt
        have htw_lt : g.twin[h1]! < g.src.size := htw_meta.2.2.2.1
        have htw_src : g.src[g.twin[h1]!]! = w := htw_meta.2.2.2.2.2.1.trans h1_dst
        have htw_dst : g.dst[g.twin[h1]!]! = u := htw_meta.2.2.2.2.2.2.1.trans h1_src
        have htw_mem : g.twin[h1]! ∈ chainAux st4.next g.n st4.head[w]! :=
          htw_src ▸ hlinv4.true_alive g.twin[h1]! htw_lt
            (by rw [htw_src, htw_dst]; exact hEuw.symm)
        have hrec := ih w v eNext (some g.twin[h1]!) anchorV
          (sortTriple u v w :: Vis) ((min w v, max w v) :: BichSeen) st4
          (by omega) hw_lt hv hpw hnv hEvw.symm (hext0.trans hext_st4)
          (lt_of_lt_of_le hadd.2.2.2.1 hst4_ok.2.1.1)
          ((hst4_ok.2.1.2 eNext hadd.2.2.2.1).1.trans hadd.2.2.2.2.1)
          ((hst4_ok.2.1.2 eNext hadd.2.2.2.1).2.trans hadd.2.2.2.2.2.1)
          hlinv4 hst4_ok.1
          (fun e he hm ↦ by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact hnd_cons.1 he
            · exact hfresh e (List.mem_cons_of_mem _ he) hm')
          hnd_cons.2
          (fun a ha ↦ by
            cases ha
            exact ⟨htw_mem, by
              rw [htw_dst]; exact ccwRank_step_p1 hu hv hw_lt huv hwu.symm hwv.symm hrk_w⟩)
          (fun c hc hrk_c ↦ by
            -- `ccwRank w u < ccwRank w c < ccwRank w v` ⇒ `(w, c)` crosses `(u, v)`!
            have hc_ch := tailAfter_subset_chain hlinv4 (by omega) (some g.twin[h1]!)
              (fun _ ha ↦ by cases ha; exact htw_mem) c hc
            have hc_info := hlinv4.chain_mem_info (by omega) hc_ch
            have hc_meta := hmeta c hc_info.1
            have hrk_gt := rank_gt_anchor_of_mem_tailAfter hlinv4 hc
            have hc_p1 := hflag1 w hw_lt hpw c hc_info.1 hc_info.2
            have htw_p1 := hflag1 w hw_lt hpw g.twin[h1]! htw_lt htw_src
            simp only [rankOf_eq, htw_p1, hc_p1, htw_src, htw_dst, hc_info.2, hgn,
              ↓reduceIte] at hrk_gt
            have hq := ccwRank_lt_quad hw_lt hu hc_meta.2.1 hv hwu hrk_gt hrk_c
            exact edge_dead_of_crossing_true hvT hE.symm (by
              rcases hq with h | h | h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr h))
              · exact Or.inl h))
          (fun a ha ↦ ⟨by rw [hst4_ok.2.2.1, hst4_ok.2.2.2]; exact hs2.2.2.1 a ha,
            lt_trans (hancV a ha).2
              ((ccwRank_lt_iff_cwRank_lt hu hv hw_lt huv hwu.symm hwv.symm).mp hrk_w)⟩)
          (fun c hc hrk_c ↦ by
            -- `cwRank v u < cwRank v c < cwRank v w` ⇒ `(v, c)` crosses `(u, w)`!
            have hc2 : c ∈ tailAfter g st2 v anchorV := by
              rwa [tailAfter_of_same_lists g hst4_ok.2.2.1 hst4_ok.2.2.2] at hc
            have hc_ch := tailAfter_subset_chain hlinv2 (by omega) anchorV hs2.2.2.1 c hc2
            have hc_info := hlinv2.chain_mem_info (by omega) hc_ch
            have hc_meta := hmeta c hc_info.1
            have hrk_gt := hs2.2.2.2.1 c hc2
            have hq := cwRank_lt_quad hu hv hc_meta.2.1 hw_lt huv hrk_gt hrk_c
            exact edge_dead_of_crossing_true hvT hEuw (by
              rcases hq with ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ <;> omega))
        dsimp only at hrec
        refine ⟨by rw [hpot4] at hrec; simp only [List.length_cons]; omega,
          hrec.2.1, hext_st4.trans hrec.2.2.1, ?_⟩
        simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hrec.2.2.2
      · -- **Case 2: `w ∉ P₁` (`nx = (u, w)`)**:
        obtain ⟨w', hw', hw'_eq⟩ := (hP2_iff w hw_lt).mp hpw
        have hE_vw_T2 : T2.HasUndirEdge v' w' := by
          rcases lt_or_gt_of_ne (show v' ≠ w' from fun h ↦
              hwv (hw'_eq.symm.trans (h ▸ hv'_eq))) with hlt | hgt
          · refine Or.inl (mono_edge_of_true_mem_sub hH hH2 hsz2 heq2 hbnd2 hmono2 hvT hlcT hv2 hlc2
              hv' hw' hlt ?_)
            have hlt_orig := hmono2 v' w' hv' hw' hlt
            rw [← getElem!_pos orig2 v' hv', hv'_eq, ← getElem!_pos orig2 w' hw',
              hw'_eq] at hlt_orig
            rw [← getElem!_pos orig2 v' hv', hv'_eq, ← getElem!_pos orig2 w' hw', hw'_eq]
            rcases hEvw with h1 | h1
            · exact h1
            · have := ArcTri.hasEdge_bounds hvT h1; omega
          · refine Or.inr (mono_edge_of_true_mem_sub hH hH2 hsz2 heq2 hbnd2 hmono2 hvT hlcT hv2 hlc2
              hw' hv' hgt ?_)
            have hgt_orig := hmono2 w' v' hw' hv' hgt
            rw [← getElem!_pos orig2 v' hv', hv'_eq, ← getElem!_pos orig2 w' hw',
              hw'_eq] at hgt_orig
            rw [← getElem!_pos orig2 v' hv', hv'_eq, ← getElem!_pos orig2 w' hw', hw'_eq]
            rcases hEvw with h1 | h1
            · have := ArcTri.hasEdge_bounds hvT h1; omega
            · exact h1
        obtain ⟨hw_he, hw_he_lt, _, hw_src, hw_dst⟩ :
            ∃ h < g.src.size, g.ascId[h]! < st0.edgeL.size ∧ g.src[h]! = v ∧ g.dst[h]! = w := by
          rcases hE_vw_T2 with h1 | h1
          · obtain ⟨e, he, _, _, ⟨h, hh, ha, hs, hd⟩, _⟩ := hcomp2 v' w' h1
            exact ⟨h, hh, ha ▸ he, hs.trans hv'_eq, hd.trans hw'_eq⟩
          · obtain ⟨e, he, _, _, _, ⟨h, hh, ha, hs, hd⟩⟩ := hcomp2 w' v' h1
            exact ⟨h, hh, ha ▸ he, hs.trans hv'_eq, hd.trans hw'_eq⟩
        have hw_alive2 : hw_he ∈ chainAux st2.next g.n st2.head[v]! :=
          hw_src ▸ hlinv2.true_alive hw_he hw_he_lt (by rw [hw_src, hw_dst]; exact hEvw)
        have hrk_w_cw : cwRank H.size v u < cwRank H.size v w :=
          (ccwRank_lt_iff_cwRank_lt hu hv hw_lt huv hwu.symm hwv.symm).mp hrk_w
        have hw_tail2 : hw_he ∈ tailAfter g st2 v anchorV := by
          refine hlinv2.mem_tailAfter_of_rank_gt (by omega) (by omega) hs2.2.2.1 hw_alive2
            (fun a ha ↦ ?_)
          have ha_info := hlinv2.chain_mem_info (by omega) (hs2.2.2.1 a ha)
          have ha_p2 := hflag2 v hv hnv a ha_info.1 ha_info.2
          have hw_p2 := hflag2 v hv hnv hw_he hw_he_lt hw_src
          simp only [rankOf_eq, ha_p2, hw_p2, ha_info.2, hw_src, hw_dst, hgn,
            Bool.false_eq_true, ↓reduceIte]
          exact lt_trans (hancV a ha).2 hrk_w_cw
        -- Therefore `c2? = some h2` with `g.dst[h2]! = w`:
        have hc2_some : ∃ h2, c2? = some h2 ∧ h2 < g.src.size ∧ g.src[h2]! = v ∧
            g.dst[h2]! = w := by
          cases hc2 : c2? with
          | none =>
            have hnil := hs2.2.2.2.2.1; rw [hc2] at hnil; rw [hnil] at hw_tail2; simp at hw_tail2
          | some h2 =>
            have hspec2 := hs2.2.2.2.2.1; rw [hc2] at hspec2
            obtain ⟨h2_mem, h2_src, h2_rk, h2_best⟩ := hspec2
            have h2_ch := tailAfter_subset_chain hlinv2 (by omega) anchorV hs2.2.2.1 h2 h2_mem
            have h2_info := hlinv2.chain_mem_info (by omega) h2_ch
            have h2_meta := hmeta h2 h2_info.1
            have h2_dst_ne_u : g.dst[h2]! ≠ u := by
              have h2_p2 := hflag2 v hv hnv h2 h2_info.1 h2_src
              obtain ⟨_, b', _, hb', _, _, hdb⟩ := h2_meta.2.2.2.2.2.2.2.2.2.2.2 h2_p2
              exact fun heq ↦ (hP2_iff u hu).mpr ⟨b', hb', hdb.symm.trans heq⟩ hpu
            have h2_dst_ne_v : g.dst[h2]! ≠ v := h2_src ▸ h2_meta.2.2.1.symm
            have h2_ccw : ccwRank H.size u v < ccwRank H.size u g.dst[h2]! :=
              (ccwRank_lt_iff_cwRank_lt hu hv h2_meta.2.1 huv h2_dst_ne_u.symm
                h2_dst_ne_v.symm).mpr h2_rk
            have h2_dst : g.dst[h2]! = w := by
              by_contra hne
              rcases h2_best hw_he hw_tail2 with rfl | hbt
              · exact hne hw_dst
              · rw [hw_dst] at hbt
                exact bridgeBeat_asym (hbeat_w g.dst[h2]! h2_meta.2.1 h2_dst_ne_u h2_dst_ne_v
                  hne h2_ccw) hbt
            exact ⟨h2, rfl, h2_info.1, h2_src, h2_dst⟩
        obtain ⟨h2, hc2_eq, h2_lt, h2_src, h2_dst⟩ := hc2_some
        -- Show `pickP1Aux H g u v c1? c2? = false`:
        have hpick : pickP1Aux H g u v c1? c2? = false := by
          rw [hc2_eq]
          rcases Option.eq_none_or_eq_some c1? with hc1 | ⟨h1, hc1⟩
          · rw [hc1]; rfl
          · rw [hc1]
            have hspec1 := hs1.2.2.2.2.1; rw [hc1] at hspec1
            obtain ⟨h1_mem, h1_src, h1_rk, _⟩ := hspec1
            have h1_ch := tailAfter_subset_chain hlinv1 (by omega) anchorU hs1.2.2.1 h1 h1_mem
            have h1_info := hlinv1.chain_mem_info (by omega) h1_ch
            have h1_meta := hmeta h1 h1_info.1
            have h1_p1 := hflag1 u hu hpu h1 h1_info.1 h1_src
            obtain ⟨_, b', _, hb', _, _, hdb⟩ := h1_meta.2.2.2.2.2.2.2.2.2.2.1 h1_p1
            have h1_in1 : inP1 g.dst[h1]! :=
              (hP1_iff g.dst[h1]! h1_meta.2.1).mpr ⟨b', hb', hdb.symm⟩
            have h1_ne_u : g.dst[h1]! ≠ u := h1_src ▸ h1_meta.2.2.1.symm
            have h1_ne_v : g.dst[h1]! ≠ v := fun h ↦ hnv (h ▸ h1_in1)
            have h1_ne_w : g.dst[h1]! ≠ w := fun h ↦ hpw (h ▸ h1_in1)
            rw [pickP1Aux, h2_dst, Bool.eq_false_iff, ne_eq, lexPosBool_eq_true]
            exact bridgeBeat_asym (hbeat_w g.dst[h1]! h1_meta.2.1 h1_ne_u h1_ne_v h1_ne_w h1_rk)
        -- Unfold the `pickP1 = false` branch and `if inP1 w` in `corridorTris`:
        simp only [hpw, ↓reduceIte] at hfresh hnd_es
        rw [hpick]
        simp only [Bool.false_eq_true, ↓reduceIte, hc2_eq, h2_dst, hpw]
        have hfresh_hd : (min u w, max u w) ∉ BichSeen :=
          hfresh (min u w, max u w) (List.mem_cons_self ..)
        have hnd_cons := List.nodup_cons.mp hnd_es
        have hnot_mono_uw : ¬ isMonoEdge inP1 (min u w) (max u w) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · rcases lt_or_gt_of_ne hwu.symm with h | h
            · rw [max_eq_right h.le] at h2; exact hpw h2
            · rw [min_eq_right h.le] at h1; exact hpw h1
          · rcases lt_or_gt_of_ne hwu.symm with h | h
            · rw [min_eq_left h.le] at h1; exact h1 hpu
            · rw [max_eq_left h.le] at h2; exact h2 hpu
        have hadd := heinv2.addAscEdge_spec (l := min u w) (r := max u w)
          (by omega) (by omega) hnot_mono_uw hfresh_hd
        dsimp only at hadd
        set res3 := addAscEdge st2 (min u w) (max u w)
        set st3 := res3.1
        set eNext := res3.2
        have heMono_ep := hasc_ep h2 h2_lt
        rw [h2_src, h2_dst] at heMono_ep
        have heUV_3 : eUV < st3.edgeL.size ∧ st3.edgeL[eUV]! = min u v ∧
            st3.edgeR[eUV]! = max u v :=
          ⟨lt_of_lt_of_le (by rw [hst2_eL]; exact heUV) hadd.2.1.1,
            (hadd.2.1.2 eUV (by rw [hst2_eL]; exact heUV)).1.trans (by rw [hst2_eL]; exact hUVL),
            (hadd.2.1.2 eUV (by rw [hst2_eL]; exact heUV)).2.trans (by rw [hst2_eR]; exact hUVR)⟩
        have heMono_3 : g.ascId[h2]! < st3.edgeL.size ∧ st3.edgeL[g.ascId[h2]!]! = min v w ∧
            st3.edgeR[g.ascId[h2]!]! = max v w :=
          ⟨lt_of_lt_of_le heMono_ep.1 hadd.2.1.1,
            (hadd.2.1.2 _ heMono_ep.1).1.trans heMono_ep.2.1,
            (hadd.2.1.2 _ heMono_ep.1).2.trans heMono_ep.2.2⟩
        set st4 :=
          if u < v ∧ v < w then setAscTri st3 eNext v eUV g.ascId[h2]!
          else if v < w ∧ w < u then setAscTri st3 eUV w g.ascId[h2]! eNext
          else setAscTri st3 g.ascId[h2]! u eNext eUV
        have hst4_ok :
            EdgeInv H.size inP1 T_true (sortTriple u v w :: Vis) ((min u w, max u w) :: BichSeen)
              st4 ∧
            EdgeExtends st3 st4 ∧
            st4.head = st2.head ∧ st4.next = st2.next := by
          rcases hcyc_w with ⟨h1c, h2c⟩ | ⟨h1c, h2c⟩ | ⟨h1c, h2c⟩
          · have hs_eq : sortTriple u v w = (u, v, w) := by
              rw [sortTriple_eq, ite_eq_left ⟨h1c, h2c⟩]
            have hst4_eq : st4 = setAscTri st3 eNext v eUV g.ascId[h2]! := by
              change (if u < v ∧ v < w then _ else _) = _; rw [ite_eq_left ⟨h1c, h2c⟩]
            rw [hs_eq, hst4_eq]
            have hset := hadd.1.setAscTri_spec hvT hadd.2.2.2.1 heUV_3.1 heMono_3.1
              (by rw [hadd.2.2.2.2.1, hadd.2.2.2.2.2.1, min_eq_left (by omega),
                  max_eq_right (by omega)]
                  rwa [hs_eq] at htri_sort)
              (by rw [heUV_3.2.1, hadd.2.2.2.2.1, min_eq_left (by omega), min_eq_left (by omega)])
              (by rw [heUV_3.2.2, max_eq_right (by omega)])
              (by rw [heMono_3.2.1, min_eq_left (by omega)])
              (by rw [heMono_3.2.2, hadd.2.2.2.2.2.1, max_eq_right (by omega),
                  max_eq_right (by omega)])
            dsimp only at hset
            have htup : (st3.edgeL[eNext]!, v, st3.edgeR[eNext]!) = (u, v, w) := by
              rw [hadd.2.2.2.2.1, hadd.2.2.2.2.2.1, min_eq_left (by omega), max_eq_right (by omega)]
            rw [htup] at hset
            exact ⟨hset.1, hset.2.1, hset.2.2.1.trans hadd.2.2.2.2.2.2.1,
              hset.2.2.2.1.trans hadd.2.2.2.2.2.2.2⟩
          · have hnot1 : ¬ (u < v ∧ v < w) := by omega
            have hs_eq : sortTriple u v w = (v, w, u) := by
              rw [sortTriple_eq, ite_eq_right hnot1, ite_eq_left ⟨h1c, h2c⟩]
            have hst4_eq : st4 = setAscTri st3 eUV w g.ascId[h2]! eNext := by
              change (if u < v ∧ v < w then _ else if v < w ∧ w < u then _ else _) = _
              rw [ite_eq_right hnot1, ite_eq_left ⟨h1c, h2c⟩]
            rw [hs_eq, hst4_eq]
            have hset := hadd.1.setAscTri_spec hvT heUV_3.1 heMono_3.1 hadd.2.2.2.1
              (by rw [heUV_3.2.1, heUV_3.2.2, min_eq_right (by omega), max_eq_left (by omega)]
                  rwa [hs_eq] at htri_sort)
              (by rw [heMono_3.2.1, heUV_3.2.1, min_eq_left (by omega), min_eq_right (by omega)])
              (by rw [heMono_3.2.2, max_eq_right (by omega)])
              (by rw [hadd.2.2.2.2.1, min_eq_right (by omega)])
              (by rw [hadd.2.2.2.2.2.1, heUV_3.2.2, max_eq_left (by omega), max_eq_left (by omega)])
            dsimp only at hset
            have htup : (st3.edgeL[eUV]!, w, st3.edgeR[eUV]!) = (v, w, u) := by
              rw [heUV_3.2.1, heUV_3.2.2, min_eq_right (by omega), max_eq_left (by omega)]
            rw [htup] at hset
            exact ⟨hset.1, hset.2.1, hset.2.2.1.trans hadd.2.2.2.2.2.2.1,
              hset.2.2.2.1.trans hadd.2.2.2.2.2.2.2⟩
          · have hnot1 : ¬ (u < v ∧ v < w) := by omega
            have hnot2 : ¬ (v < w ∧ w < u) := by omega
            have hs_eq : sortTriple u v w = (w, u, v) := by
              rw [sortTriple_eq, ite_eq_right hnot1, ite_eq_right hnot2]
            have hst4_eq : st4 = setAscTri st3 g.ascId[h2]! u eNext eUV := by
              change (if u < v ∧ v < w then _ else if v < w ∧ w < u then _ else _) = _
              rw [ite_eq_right hnot1, ite_eq_right hnot2]
            rw [hs_eq, hst4_eq]
            have hset := hadd.1.setAscTri_spec hvT heMono_3.1 hadd.2.2.2.1 heUV_3.1
              (by rw [heMono_3.2.1, heMono_3.2.2, min_eq_right (by omega), max_eq_left (by omega)]
                  rwa [hs_eq] at htri_sort)
              (by rw [hadd.2.2.2.2.1, heMono_3.2.1, min_eq_right (by omega),
                min_eq_right (by omega)])
              (by rw [hadd.2.2.2.2.2.1, max_eq_left (by omega)])
              (by rw [heUV_3.2.1, min_eq_left (by omega)])
              (by rw [heUV_3.2.2, heMono_3.2.2, max_eq_right (by omega), max_eq_left (by omega)])
            dsimp only at hset
            have htup : (st3.edgeL[g.ascId[h2]!]!, u, st3.edgeR[g.ascId[h2]!]!) = (w, u, v) := by
              rw [heMono_3.2.1, heMono_3.2.2, min_eq_right (by omega), max_eq_left (by omega)]
            rw [htup] at hset
            exact ⟨hset.1, hset.2.1, hset.2.2.1.trans hadd.2.2.2.2.2.2.1,
              hset.2.2.2.1.trans hadd.2.2.2.2.2.2.2⟩
        have hlinv4 : ListInv g T_true st4 := hlinv2.of_same_lists hst4_ok.2.2.1 hst4_ok.2.2.2
        have hpot4 : chainPot g.n st4 = chainPot g.n st2 :=
          chainPot_of_same_lists hst4_ok.2.2.1 hst4_ok.2.2.2
        have hext_st4 : EdgeExtends st st4 :=
          hext_st2.trans (hadd.2.1.trans hst4_ok.2.1)
        have htw_meta := hmeta h2 h2_lt
        have htw_lt : g.twin[h2]! < g.src.size := htw_meta.2.2.2.1
        have htw_src : g.src[g.twin[h2]!]! = w := htw_meta.2.2.2.2.2.1.trans h2_dst
        have htw_dst : g.dst[g.twin[h2]!]! = v := htw_meta.2.2.2.2.2.2.1.trans h2_src
        have htw_mem : g.twin[h2]! ∈ chainAux st4.next g.n st4.head[w]! :=
          htw_src ▸ hlinv4.true_alive g.twin[h2]! htw_lt
            (by rw [htw_src, htw_dst]; exact hEvw.symm)
        have hrec := ih u w eNext anchorU (some g.twin[h2]!)
          (sortTriple u v w :: Vis) ((min u w, max u w) :: BichSeen) st4
          (by omega) hu hw_lt hpu hpw hEuw (hext0.trans hext_st4)
          (lt_of_lt_of_le hadd.2.2.2.1 hst4_ok.2.1.1)
          ((hst4_ok.2.1.2 eNext hadd.2.2.2.1).1.trans hadd.2.2.2.2.1)
          ((hst4_ok.2.1.2 eNext hadd.2.2.2.1).2.trans hadd.2.2.2.2.2.1)
          hlinv4 hst4_ok.1
          (fun e he hm ↦ by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact hnd_cons.1 he
            · exact hfresh e (List.mem_cons_of_mem _ he) hm')
          hnd_cons.2
          (fun a ha ↦ ⟨by rw [hst4_ok.2.2.1, hst4_ok.2.2.2]; exact hancU2 a ha,
            lt_trans (hancU a ha).2 hrk_w⟩)
          (fun c hc hrk_c ↦ by
            -- `ccwRank u v < ccwRank u c < ccwRank u w` ⇒ `(u, c)` crosses `(v, w)`!
            have hc1 : c ∈ tailAfter g st1 u anchorU := by
              rw [← htailU2]
              rwa [tailAfter_of_same_lists g hst4_ok.2.2.1 hst4_ok.2.2.2] at hc
            have hc_ch := tailAfter_subset_chain hlinv1 (by omega) anchorU hs1.2.2.1 c hc1
            have hc_info := hlinv1.chain_mem_info (by omega) hc_ch
            have hc_meta := hmeta c hc_info.1
            have hrk_gt := hs1.2.2.2.1 c hc1
            have hq := ccwRank_lt_quad hu hv hc_meta.2.1 hw_lt huv hrk_gt hrk_c
            exact fun h ↦ edge_dead_of_crossing_true hvT hEvw (by
              rcases hq with h' | h' | h' | h'
              · exact Or.inr (Or.inr (Or.inr h'))
              · exact Or.inl h'
              · exact Or.inr (Or.inl h')
              · exact Or.inr (Or.inr (Or.inl h'))) h.symm)
          (fun a ha ↦ by
            cases ha
            exact ⟨htw_mem, by
              rw [htw_dst]; exact cwRank_step_p2 hu hv hw_lt huv hwu.symm hwv.symm hrk_w⟩)
          (fun c hc hrk_c ↦ by
            -- `cwRank w v < cwRank w c < cwRank w u` ⇒ `(w, c)` crosses `(u, v)`!
            have hc_ch := tailAfter_subset_chain hlinv4 (by omega) (some g.twin[h2]!)
              (fun _ ha ↦ by cases ha; exact htw_mem) c hc
            have hc_info := hlinv4.chain_mem_info (by omega) hc_ch
            have hc_meta := hmeta c hc_info.1
            have hrk_gt := rank_gt_anchor_of_mem_tailAfter hlinv4 hc
            have hc_p2 := hflag2 w hw_lt hpw c hc_info.1 hc_info.2
            have htw_p2 := hflag2 w hw_lt hpw g.twin[h2]! htw_lt htw_src
            simp only [rankOf_eq, htw_p2, hc_p2, htw_src, htw_dst, hc_info.2, hgn,
              Bool.false_eq_true, ↓reduceIte] at hrk_gt
            have hq := cwRank_lt_quad hv hw_lt hc_meta.2.1 hu hwv.symm hrk_gt hrk_c
            exact edge_dead_of_crossing_true hvT hE.symm hq)
        dsimp only at hrec
        refine ⟨by rw [hpot4] at hrec; simp only [List.length_cons]; omega,
          hrec.2.1, hext_st4.trans hrec.2.2.1, ?_⟩
        simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hrec.2.2.2

/-! ### Section 4: Outer corridor loop, `ArcTri` reconstruction, and `mergeConvexHullsM_spec` -/

private theorem traceAllCorridorsLoopM_spec {H H1 H2 : Array Point2D}
    (hH : IsLowerLeftConvexChain H.toList)
    (hH1 : IsLowerLeftConvexChain H1.toList) (hH2 : IsLowerLeftConvexChain H2.toList)
    {orig1 orig2 : Array ℕ} (hsz1 : H1.size = orig1.size) (hsz2 : H2.size = orig2.size)
    (heq1 : ∀ k (hk : k < orig1.size), H1[k]! = H[orig1[k]]!)
    (heq2 : ∀ k (hk : k < orig2.size), H2[k]! = H[orig2[k]]!)
    (hbnd1 : ∀ k (hk : k < orig1.size), orig1[k] < H.size)
    (hbnd2 : ∀ k (hk : k < orig2.size), orig2[k] < H.size)
    (hmono1 : ∀ a b (ha : a < orig1.size) (hb : b < orig1.size), a < b → orig1[a] < orig1[b])
    (hmono2 : ∀ a b (ha : a < orig2.size) (hb : b < orig2.size), a < b → orig2[a] < orig2[b])
    {inP1 : ℕ → Prop} [DecidablePred inP1]
    (hP1_iff : ∀ x < H.size, inP1 x ↔ ∃ k < orig1.size, orig1[k]! = x)
    (hP2_iff : ∀ x < H.size, ¬ inP1 x ↔ ∃ k < orig2.size, orig2[k]! = x)
    (hiso : ∀ g < H.size, ¬ inP1 g → 0 < g ∧ inP1 (g - 1))
    {T_true T1 T2 : ArcTri}
    (hvT : T_true.Valid H.size 0 (H.size - 1)) (hlcT : T_true.LocallyConvex H)
    (hv1 : T1.Valid H1.size 0 (H1.size - 1)) (hlc1 : T1.LocallyConvex H1)
    (hv2 : T2.Valid H2.size 0 (H2.size - 1)) (hlc2 : T2.LocallyConvex H2)
    {g : MergeGraph} {st0 : MergeState} (hgn : g.n = H.size) (hn : 4 ≤ H.size)
    (hmeta : ∀ h < g.src.size, g.src[h]! < H.size ∧ g.dst[h]! < H.size ∧ g.src[h]! ≠ g.dst[h]! ∧
      g.twin[h]! < g.src.size ∧ g.twin[g.twin[h]!]! = h ∧
      g.src[g.twin[h]!]! = g.dst[h]! ∧ g.dst[g.twin[h]!]! = g.src[h]! ∧
      g.ascId[g.twin[h]!]! = g.ascId[h]! ∧ g.ascId[h]! < st0.edgeL.size ∧
      ((g.src[h]! = st0.edgeL[g.ascId[h]!]! ∧ g.dst[h]! = st0.edgeR[g.ascId[h]!]!) ∨
       (g.src[h]! = st0.edgeR[g.ascId[h]!]! ∧ g.dst[h]! = st0.edgeL[g.ascId[h]!]!)) ∧
      (g.isP1[h]! = true →
        ∃ a b, a < orig1.size ∧ b < orig1.size ∧ T1.HasUndirEdge a b ∧
          g.src[h]! = orig1[a]! ∧ g.dst[h]! = orig1[b]!) ∧
      (g.isP1[h]! = false →
        ∃ a b, a < orig2.size ∧ b < orig2.size ∧ T2.HasUndirEdge a b ∧
          g.src[h]! = orig2[a]! ∧ g.dst[h]! = orig2[b]!))
    (hcomp1 : ∀ a b, T1.HasEdge a b →
      ∃ e < st0.edgeL.size, st0.edgeL[e]! = orig1[a]! ∧ st0.edgeR[e]! = orig1[b]! ∧
        (∃ h < g.src.size, g.ascId[h]! = e ∧ g.src[h]! = orig1[a]! ∧ g.dst[h]! = orig1[b]!) ∧
        (∃ h < g.src.size, g.ascId[h]! = e ∧ g.src[h]! = orig1[b]! ∧ g.dst[h]! = orig1[a]!))
    (hcomp2 : ∀ a b, T2.HasEdge a b →
      ∃ e < st0.edgeL.size, st0.edgeL[e]! = orig2[a]! ∧ st0.edgeR[e]! = orig2[b]! ∧
        (∃ h < g.src.size, g.ascId[h]! = e ∧ g.src[h]! = orig2[a]! ∧ g.dst[h]! = orig2[b]!) ∧
        (∃ h < g.src.size, g.ascId[h]! = e ∧ g.src[h]! = orig2[b]! ∧ g.dst[h]! = orig2[a]!)) :
    ∀ (m idx : ℕ), orig2.size - idx = m → idx ≤ orig2.size →
      ∀ (Vis : List (ℕ × ℕ × ℕ)) (BichSeen : List (ℕ × ℕ)) (st : MergeState),
        EdgeExtends st0 st →
        ListInv g T_true st →
        EdgeInv H.size inP1 T_true Vis BichSeen st →
        let rem := orig2.toList.drop idx
        let remTris := rem.flatMap (fun v ↦ (corridorTris hH hvT hlcT inP1 H.size (v - 1) v).1)
        let remEdges := rem.flatMap
          (fun v ↦ (v - 1, v) :: (corridorTris hH hvT hlcT inP1 H.size (v - 1) v).2)
        remEdges.Nodup →
        (∀ e ∈ remEdges, e ∉ BichSeen) →
        let st' := (traceAllCorridorsLoopM H g orig2 idx st).ret
        (traceAllCorridorsLoopM H g orig2 idx st).time + chainPot g.n st' =
          m + 3 * remTris.length + chainPot g.n st ∧
        ListInv g T_true st' ∧
        EdgeExtends st st' ∧
        ∃ Vis' Bich',
          EdgeInv H.size inP1 T_true Vis' Bich' st' ∧
          (∀ t, t ∈ remTris ∨ t ∈ Vis → t ∈ Vis') := by
  intro m
  induction m with
  | zero =>
    intro idx hm hle Vis BichSeen st _ hlinv heinv
    dsimp only
    intro _ _
    have hnot : ¬ idx < orig2.size := by omega
    have hdrop : orig2.toList.drop idx = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [traceAllCorridorsLoopM, dite_eq_right hnot, hdrop]
    simp only [TimeM.ret_pure, TimeM.time_pure, List.flatMap_nil, List.length_nil, mul_zero,
      zero_add, List.not_mem_nil, false_or]
    exact ⟨trivial, hlinv, EdgeExtends.refl st, Vis, BichSeen, heinv, fun _ h ↦ h⟩
  | succ m' ih =>
    intro idx hm hle Vis BichSeen st hext0 hlinv heinv
    dsimp only
    intro hnd_rem hfresh_rem
    have hidx : idx < orig2.size := by omega
    have hdrop_cons : orig2.toList.drop idx = orig2[idx] :: orig2.toList.drop (idx + 1) := by
      rw [← List.cons_getElem_drop_succ (h := by simp only [Array.length_toList]; exact hidx)]; rfl
    set v := orig2[idx]
    have hv_lt : v < H.size := hbnd2 idx hidx
    have hnv : ¬ inP1 v := (hP2_iff v hv_lt).mpr ⟨idx, hidx, getElem!_pos orig2 idx hidx⟩
    have hv_iso := hiso v hv_lt hnv
    set u := v - 1
    have hu_lt : u < H.size := by omega
    have hpu : inP1 u := hv_iso.2
    have hE_uv : T_true.HasUndirEdge u v := by
      have h1 := hasEdge_boundary_merge hvT (Nat.zero_le u) (by omega)
      rw [show u + 1 = v by omega] at h1
      exact Or.inl h1
    rw [hdrop_cons, List.flatMap_cons] at hnd_rem hfresh_rem
    have hnd_app := List.nodup_append.mp hnd_rem
    have hnd_cur := List.nodup_cons.mp hnd_app.1
    rw [traceAllCorridorsLoopM, dite_eq_left hidx]
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    have hnot_mono_uv : ¬ isMonoEdge inP1 u v := by
      rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · exact hnv h2
      · exact h1 hpu
    have hfresh_uv : (u, v) ∉ BichSeen :=
      hfresh_rem (u, v) (List.mem_append_left _ (List.mem_cons_self ..))
    have hadd := heinv.addAscEdge_spec (l := u) (r := v) (by omega) hv_lt hnot_mono_uv hfresh_uv
    dsimp only at hadd
    set res0 := addAscEdge st u v
    set st_a := res0.1
    set e0 := res0.2
    have hlinv_a : ListInv g T_true st_a :=
      hlinv.of_same_lists hadd.2.2.2.2.2.2.1 hadd.2.2.2.2.2.2.2
    have hpot_a : chainPot g.n st_a = chainPot g.n st :=
      chainPot_of_same_lists hadd.2.2.2.2.2.2.1 hadd.2.2.2.2.2.2.2
    have hrk_uv : ccwRank H.size u v = 1 := by
      rw [ccwRank_eq hu_lt hv_lt, ite_eq_left (by omega)]; omega
    have hcw_vu : cwRank H.size v u = 1 := by
      rw [cwRank_eq hv_lt hu_lt, ite_eq_left (by omega)]; omega
    have hcor := traceCorridorLoopM_spec hH hH1 hH2 hsz1 hsz2 heq1 heq2 hbnd1 hbnd2 hmono1 hmono2
      hP1_iff hP2_iff hvT hlcT hv1 hlc1 hv2 hlc2 hgn hn hmeta hcomp1 hcomp2
      g.n u v e0 none none Vis ((u, v) :: BichSeen) st_a
      (by omega) hu_lt hv_lt hpu hnv hE_uv (hext0.trans hadd.2.1)
      hadd.2.2.2.1 (by rw [hadd.2.2.2.2.1]; omega) (by rw [hadd.2.2.2.2.2.1]; omega)
      hlinv_a hadd.1
      (fun e he hm ↦ by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hnd_cur.1 (by rwa [hgn] at he)
        · exact hfresh_rem e (List.mem_append_left _ (List.mem_cons_of_mem _ (by rwa [hgn] at he)))
            hm')
      (by rw [hgn]; exact hnd_cur.2)
      (fun _ h ↦ by cases h)
      (fun c hc hrk ↦ by
        rw [hrk_uv] at hrk
        have hc_ch := tailAfter_subset_chain hlinv_a (by omega) none (fun _ h ↦ by cases h) c hc
        have hc_info := hlinv_a.chain_mem_info (by omega) hc_ch
        have hc_meta := hmeta c hc_info.1
        have hpos := ccwRank_pos hu_lt hc_meta.2.1 (hc_info.2 ▸ hc_meta.2.2.1.symm)
        omega)
      (fun _ h ↦ by cases h)
      (fun c hc hrk ↦ by
        rw [hcw_vu] at hrk
        have hc_ch := tailAfter_subset_chain hlinv_a (by omega) none (fun _ h ↦ by cases h) c hc
        have hc_info := hlinv_a.chain_mem_info (by omega) hc_ch
        have hc_meta := hmeta c hc_info.1
        have hpos := cwRank_pos hv_lt hc_meta.2.1 (hc_info.2 ▸ hc_meta.2.2.1.symm)
        omega)
    dsimp only at hcor
    set st1 := (traceCorridorLoopM H g g.n u v e0 none none st_a).ret
    have hext_st1 : EdgeExtends st st1 := hadd.2.1.trans hcor.2.2.1
    have hrec := ih (idx + 1) (by omega) (by omega)
      ((corridorTris hH hvT hlcT inP1 g.n u v).1.reverse ++ Vis)
      ((corridorTris hH hvT hlcT inP1 g.n u v).2.reverse ++ (u, v) :: BichSeen)
      st1 (hext0.trans hext_st1) hcor.2.1 hcor.2.2.2 hnd_app.2.1
      (fun e he hm ↦ by
        rcases List.mem_append.mp hm with hm1 | hm2
        · rw [List.mem_reverse, hgn] at hm1
          exact hnd_app.2.2 e (List.mem_cons_of_mem _ hm1) e he rfl
        · rcases List.mem_cons.mp hm2 with rfl | hm3
          · exact hnd_app.2.2 (u, v) (List.mem_cons_self ..) (u, v) he rfl
          · exact hfresh_rem e (List.mem_append_right _ he) hm3)
    dsimp only at hrec
    obtain ⟨htime_rec, hlinv_f, hext_f, Vis', Bich', heinv_f, hvis_f⟩ := hrec
    rw [hdrop_cons, List.flatMap_cons, List.length_append]
    refine ⟨?_, hlinv_f, hext_st1.trans hext_f, Vis', Bich', heinv_f, fun t ht ↦ ?_⟩
    · have hcl : (corridorTris hH hvT hlcT inP1 g.n u v).1.length =
          (corridorTris hH hvT hlcT inP1 H.size u v).1.length := by rw [hgn]
      rw [hpot_a, hcl] at hcor
      change 1 + ((traceCorridorLoopM H g g.n u v e0 none none st_a).time +
          (traceAllCorridorsLoopM H g orig2 (idx + 1) st1).time) +
          chainPot g.n (traceAllCorridorsLoopM H g orig2 (idx + 1) st1).ret =
        m' + 1 + 3 * ((corridorTris hH hvT hlcT inP1 H.size u v).1.length +
          ((orig2.toList.drop (idx + 1)).flatMap
            (fun v ↦ (corridorTris hH hvT hlcT inP1 H.size (v - 1) v).1)).length) +
          chainPot g.n st
      omega
    · rcases ht with hmem | hv_in
      · rcases List.mem_append.mp hmem with hcur | htail
        · exact hvis_f t (Or.inr (List.mem_append_left _ (List.mem_reverse.mpr (by rwa [hgn]))))
        · exact hvis_f t (Or.inl htail)
      · exact hvis_f t (Or.inr (List.mem_append_right _ hv_in))

private theorem reconstructArcTriM_spec {k : ℕ} {T_true : ArcTri} {st : MergeState}
    (hfull : ∀ e < st.edgeL.size, ∀ m, T_true.HasTri st.edgeL[e]! m st.edgeR[e]! →
      st.apex[e]! = some m ∧
      st.leftE[e]! < st.edgeL.size ∧ st.edgeL[st.leftE[e]!]! = st.edgeL[e]! ∧
      st.edgeR[st.leftE[e]!]! = m ∧
      st.rightE[e]! < st.edgeL.size ∧ st.edgeL[st.rightE[e]!]! = m ∧
      st.edgeR[st.rightE[e]!]! = st.edgeR[e]!) :
    ∀ (t : ArcTri) (e l r : ℕ), t.Valid k l r →
      (∀ a m b, t.HasTri a m b → T_true.HasTri a m b) →
      e < st.edgeL.size → st.edgeL[e]! = l → st.edgeR[e]! = r →
      (reconstructArcTriM st e l r).ret = t ∧
      (reconstructArcTriM st e l r).time = 2 * t.numTris + 1 := by
  intro t
  induction t with
  | edge l' r' =>
    intro e l r hv _ _ _ _
    rcases hv with ⟨hl, hr, h1, _⟩; subst l'; subst r'
    rw [reconstructArcTriM]
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, ArcTri.numTris_edge]
    rw [dite_eq_left (by omega : r ≤ l + 1)]
    simp only [TimeM.ret_pure, TimeM.time_pure]
    exact ⟨trivial, rfl⟩
  | tri l' m' r' L R ihL ihR =>
    intro e l r hv hsub he hL hR
    rcases hv with ⟨hl, hr, hlm, hmr, _, hvL, hvR⟩; subst l'; subst r'
    have ht_ok := hfull e he m' (by rw [hL, hR]; exact hsub l m' r (Or.inl ⟨rfl, rfl, rfl⟩))
    rw [hL, hR] at ht_ok
    have hrecL := ihL st.leftE[e]! l m' hvL
      (fun a m b h ↦ hsub a m b (Or.inr (Or.inl h))) ht_ok.2.1 ht_ok.2.2.1 ht_ok.2.2.2.1
    have hrecR := ihR st.rightE[e]! m' r hvR
      (fun a m b h ↦ hsub a m b (Or.inr (Or.inr h))) ht_ok.2.2.2.2.1 ht_ok.2.2.2.2.2.1
      ht_ok.2.2.2.2.2.2
    rw [reconstructArcTriM]
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, ArcTri.numTris_tri]
    rw [dite_eq_right (by omega : ¬ r ≤ l + 1), ht_ok.1]
    dsimp only
    rw [dite_eq_left (⟨hlm, hmr⟩ : l < m' ∧ m' < r)]
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure,
      hrecL.1, hrecR.1, hrecL.2, hrecR.2]
    exact ⟨trivial, by omega⟩

/-- **Main Specification of `mergeConvexHullsM`**:
Given a lower-left convex chain `H` (`H.size ≥ 4`) partitioned into `P₁` and `P₂` (`|P₁|, |P₂| ≥ 2`,
`0, n - 1 ∈ P₁`, every `g ∈ P₂` isolated inside `P₁`), and valid locally-convex lower-hull
triangulations `T₁` on `H₁` and `T₂` on `H₂`, `mergeConvexHullsM` computes the unique valid
locally-convex lower-hull triangulation of `H` in `≤ 80 * H.size` worst-case ticks. -/
theorem mergeConvexHullsM_spec {H H1 H2 : Array Point2D}
    (hH : IsLowerLeftConvexChain H.toList)
    (hH1 : IsLowerLeftConvexChain H1.toList) (hH2 : IsLowerLeftConvexChain H2.toList)
    {orig1 orig2 : Array ℕ}
    (hsz1 : H1.size = orig1.size) (hsz2 : H2.size = orig2.size)
    (h1_ge : 2 ≤ orig1.size) (h2_ge : 2 ≤ orig2.size)
    (hsum : orig1.size + orig2.size = H.size)
    (h0 : orig1[0]! = 0) (hlast : orig1[orig1.size - 1]! = H.size - 1)
    (heq1 : ∀ k (hk : k < orig1.size), H1[k]! = H[orig1[k]]!)
    (heq2 : ∀ k (hk : k < orig2.size), H2[k]! = H[orig2[k]]!)
    (hbnd1 : ∀ k (hk : k < orig1.size), orig1[k] < H.size)
    (hbnd2 : ∀ k (hk : k < orig2.size), orig2[k] < H.size)
    (hmono1 : ∀ a b (ha : a < orig1.size) (hb : b < orig1.size), a < b → orig1[a] < orig1[b])
    (hmono2 : ∀ a b (ha : a < orig2.size) (hb : b < orig2.size), a < b → orig2[a] < orig2[b])
    (hiso_orig : ∀ i (hi : i < orig2.size),
      0 < orig2[i] ∧ orig2[i] + 1 < H.size ∧
      (∃ a < orig1.size, orig1[a]! = orig2[i] - 1) ∧
      (∃ a < orig1.size, orig1[a]! = orig2[i] + 1))
    (hcov : ∀ x < H.size,
      (∃ a < orig1.size, orig1[a]! = x) ↔ ¬(∃ b < orig2.size, orig2[b]! = x))
    {T1 T2 : ArcTri}
    (hv1 : T1.Valid H1.size 0 (H1.size - 1)) (hlc1 : T1.LocallyConvex H1)
    (hv2 : T2.Valid H2.size 0 (H2.size - 1)) (hlc2 : T2.LocallyConvex H2) :
    let res := mergeConvexHullsM H orig1 orig2 T1 T2
    res.time ≤ 80 * H.size ∧
    res.ret.Valid H.size 0 (H.size - 1) ∧
    res.ret.LocallyConvex H := by
  dsimp only
  have hn : 4 ≤ H.size := by omega
  obtain ⟨T_true, hvT, hlcT⟩ := exists_arcTri_locallyConvex hH (by omega)
  let inP1 : ℕ → Prop := fun x ↦ ∃ a < orig1.size, orig1[a]! = x
  classical
  have hP1_iff : ∀ x < H.size, inP1 x ↔ ∃ k < orig1.size, orig1[k]! = x := fun _ _ ↦ Iff.rfl
  have hP2_iff : ∀ x < H.size, ¬ inP1 x ↔ ∃ k < orig2.size, orig2[k]! = x := by
    intro x hx; rw [hP1_iff x hx, hcov x hx, not_not]
  have hdisj : ∀ a < orig1.size, ∀ b < orig2.size, orig1[a]! ≠ orig2[b]! := by
    intro a ha b hb heq
    have hx : orig1[a]! < H.size := by rw [getElem!_pos orig1 a ha]; exact hbnd1 a ha
    exact (hcov orig1[a]! hx).mp ⟨a, ha, rfl⟩ ⟨b, hb, heq.symm⟩
  have hinit := buildMergeInitM_spec h1_ge h2_ge hsum h0 hlast
    (fun k hk ↦ by rw [getElem!_pos orig1 k hk]; exact hbnd1 k hk)
    (fun k hk ↦ by rw [getElem!_pos orig2 k hk]; exact hbnd2 k hk)
    (fun a b hab hb ↦ by
      rw [getElem!_pos orig1 a (by omega), getElem!_pos orig1 b hb]
      exact hmono1 a b (by omega) hb hab)
    (fun a b hab hb ↦ by
      rw [getElem!_pos orig2 a (by omega), getElem!_pos orig2 b hb]
      exact hmono2 a b (by omega) hb hab)
    hdisj (by rwa [← hsz1]) (by rwa [← hsz2])
  dsimp only at hinit
  set init := (buildMergeInitM H.size orig1 orig2 T1 T2).ret
  set g := init.1
  set st0 := init.2.1
  set eRoot := init.2.2
  obtain ⟨htime_init, hgn, hsrc_le, _, _, _, _, hhead_sz, hnext_sz, _,
    hszR0, hszA0, hszL0, hszRt0, heRoot_lt, heRoot_L, heRoot_R,
    hmeta, hhead_ok, hnext_ok, hchain_iff, hcomp1, hcomp2, huniq0, hedge0, hmono_e0⟩ := hinit
  -- Initial `ListInv` on `st0`:
  have hlinv0 : ListInv g T_true st0 :=
    ⟨by rw [hgn]; exact hhead_sz, hnext_sz,
      fun u hu h hh ↦ hhead_ok u (by rw [← hgn]; exact hu) h hh,
      fun h hh h' hh' ↦ by rw [hgn]; exact hnext_ok h hh h' hh',
      fun h hh _ ↦ by
        rw [hgn]
        exact (hchain_iff g.src[h]! (hmeta h hh).1 h).mpr ⟨hh, rfl⟩⟩
  -- Initial `EdgeInv` on `st0` (`Vis = []`, `BichSeen = []`):
  have heinv0 : EdgeInv H.size inP1 T_true [] [] st0 := by
    refine ⟨hszR0, hszA0, hszL0, hszRt0, huniq0,
      fun e he ↦ ⟨(hedge0 e he).1, (hedge0 e he).2.1⟩, ?_, fun _ _ _ h ↦ by simp at h, ?_⟩
    · intro e he
      have hbd := hedge0 e he
      rcases hmono_e0 e he with ⟨a, b, ha, hb, hL, hR⟩ | ⟨a, b, ha, hb, hL, hR⟩
      · exact Or.inl (Or.inl ⟨⟨a, ha, hL.symm⟩, ⟨b, hb, hR.symm⟩⟩)
      · exact Or.inl (Or.inr
          ⟨(hP2_iff _ (by omega)).mpr ⟨a, ha, hL.symm⟩,
           (hP2_iff _ hbd.2.1).mpr ⟨b, hb, hR.symm⟩⟩)
    · intro e he m htri hreq
      rcases hreq with hm | hv
      · have hbd := hedge0 e he
        have hlt_tri := ArcTri.hasTri_bounds hvT htri
        rcases hm with ⟨hl1, hm1, hr1⟩ | ⟨hl2, hm2, hr2⟩
        · obtain ⟨a, ha, ha_eq⟩ := (hP1_iff _ (by omega)).mp hl1
          obtain ⟨mi, hmi, hmi_eq⟩ := (hP1_iff _ (by omega)).mp hm1
          obtain ⟨b, hb, hb_eq⟩ := (hP1_iff _ hbd.2.1).mp hr1
          have ham : a < mi := by
            by_contra h; push Not at h
            rcases lt_or_eq_of_le h with h1 | rfl
            · have := hmono1 mi a hmi ha h1
              rw [← getElem!_pos orig1 mi hmi, hmi_eq, ← getElem!_pos orig1 a ha, ha_eq] at this
              omega
            · rw [ha_eq] at hmi_eq; omega
          have hmb : mi < b := by
            by_contra h; push Not at h
            rcases lt_or_eq_of_le h with h1 | rfl
            · have := hmono1 b mi hb hmi h1
              rw [← getElem!_pos orig1 b hb, hb_eq, ← getElem!_pos orig1 mi hmi, hmi_eq] at this
              omega
            · rw [hmi_eq] at hb_eq; omega
          have ht1 := mono_tri_of_true_mem_sub hH hH1 hsz1 heq1 hbnd1 hmono1 hvT hlcT hv1 hlc1
            ha hmi hb ham hmb (by
              rw [← getElem!_pos orig1 a ha, ha_eq, ← getElem!_pos orig1 mi hmi, hmi_eq,
                ← getElem!_pos orig1 b hb, hb_eq]; exact htri)
          have hok := hbd.2.2.1 a mi b ha hmi hb ha_eq.symm hb_eq.symm ht1
          rwa [ha_eq, hmi_eq, hb_eq] at hok
        · obtain ⟨a, ha, ha_eq⟩ := (hP2_iff _ (by omega)).mp hl2
          obtain ⟨mi, hmi, hmi_eq⟩ := (hP2_iff _ (by omega)).mp hm2
          obtain ⟨b, hb, hb_eq⟩ := (hP2_iff _ hbd.2.1).mp hr2
          have ham : a < mi := by
            by_contra h; push Not at h
            rcases lt_or_eq_of_le h with h1 | rfl
            · have := hmono2 mi a hmi ha h1
              rw [← getElem!_pos orig2 mi hmi, hmi_eq, ← getElem!_pos orig2 a ha, ha_eq] at this
              omega
            · rw [ha_eq] at hmi_eq; omega
          have hmb : mi < b := by
            by_contra h; push Not at h
            rcases lt_or_eq_of_le h with h1 | rfl
            · have := hmono2 b mi hb hmi h1
              rw [← getElem!_pos orig2 b hb, hb_eq, ← getElem!_pos orig2 mi hmi, hmi_eq] at this
              omega
            · rw [hmi_eq] at hb_eq; omega
          have ht2 := mono_tri_of_true_mem_sub hH hH2 hsz2 heq2 hbnd2 hmono2 hvT hlcT hv2 hlc2
            ha hmi hb ham hmb (by
              rw [← getElem!_pos orig2 a ha, ha_eq, ← getElem!_pos orig2 mi hmi, hmi_eq,
                ← getElem!_pos orig2 b hb, hb_eq]; exact htri)
          have hok := hbd.2.2.2 a mi b ha hmi hb ha_eq.symm hb_eq.symm ht2
          rwa [ha_eq, hmi_eq, hb_eq] at hok
      · simp at hv
  have hiso : ∀ g < H.size, ¬ inP1 g → 0 < g ∧ inP1 (g - 1) := by
    intro x hx hnx
    obtain ⟨k, hk, hkx⟩ := (hP2_iff x hx).mp hnx
    have hi := hiso_orig k hk
    rw [← getElem!_pos orig2 k hk, hkx] at hi
    exact ⟨hi.1, hi.2.2.1⟩
  have hsum_cor := bichrom_corridors_summary hH hvT hlcT hn inP1
    ⟨0, by omega, h0⟩ (fun g hg hng ↦ (hiso g hg hng).2) (orig2 := orig2)
    (fun k hk ↦ by rw [getElem!_pos orig2 k hk]; exact hbnd2 k hk)
    (fun a b hab hb ↦ by
      rw [getElem!_pos orig2 a (by omega), getElem!_pos orig2 b hb]
      exact hmono2 a b (by omega) hb hab)
    hP2_iff
  dsimp only at hsum_cor
  obtain ⟨hall_cov, hall_len, hall_nd⟩ := hsum_cor
  have hall := traceAllCorridorsLoopM_spec hH hH1 hH2 hsz1 hsz2 heq1 heq2 hbnd1 hbnd2 hmono1 hmono2
    hP1_iff hP2_iff hiso hvT hlcT hv1 hlc1 hv2 hlc2 hgn hn hmeta hcomp1 hcomp2
    orig2.size 0 (Nat.sub_zero _) (Nat.zero_le _) [] [] st0
    (EdgeExtends.refl st0) hlinv0 heinv0
    (by simpa using hall_nd) (fun _ _ h ↦ by simp at h)
  dsimp only at hall
  simp only [List.drop_zero] at hall
  obtain ⟨htime_all, _, hext_all, Vis', Bich', heinv_f, hvis_f⟩ := hall
  set stFinal := (traceAllCorridorsLoopM H g orig2 0 st0).ret
  have hfull : ∀ e < stFinal.edgeL.size, ∀ m, T_true.HasTri stFinal.edgeL[e]! m stFinal.edgeR[e]! →
      stFinal.apex[e]! = some m ∧
      stFinal.leftE[e]! < stFinal.edgeL.size ∧
      stFinal.edgeL[stFinal.leftE[e]!]! = stFinal.edgeL[e]! ∧
      stFinal.edgeR[stFinal.leftE[e]!]! = m ∧
      stFinal.rightE[e]! < stFinal.edgeL.size ∧ stFinal.edgeL[stFinal.rightE[e]!]! = m ∧
      stFinal.edgeR[stFinal.rightE[e]!]! = stFinal.edgeR[e]! := by
    intro e he m htri
    apply heinv_f.tri_ok e he m htri
    by_cases hm : isMonoTri inP1 stFinal.edgeL[e]! m stFinal.edgeR[e]!
    · exact Or.inl hm
    · exact Or.inr (hvis_f _ (Or.inl (hall_cov _ _ _ htri hm)))
  have hrec := reconstructArcTriM_spec hfull T_true eRoot 0 (H.size - 1) hvT (fun _ _ _ h ↦ h)
    (lt_of_lt_of_le heRoot_lt hext_all.1)
    ((hext_all.2 eRoot heRoot_lt).1.trans heRoot_L)
    ((hext_all.2 eRoot heRoot_lt).2.trans heRoot_R)
  have hpot0_le : chainPot g.n st0 ≤ 4 * H.size :=
    le_trans (chainPot_le_src_size hlinv0) hsrc_le
  have hnt_le : T_true.numTris ≤ H.size := by have := ArcTri.numTris_eq hvT; omega
  simp only [mergeConvexHullsM, TimeM.ret_bind, TimeM.time_bind]
  refine ⟨?_, by rwa [hrec.1], by rwa [hrec.1]⟩
  change (buildMergeInitM H.size orig1 orig2 T1 T2).time +
    ((traceAllCorridorsLoopM H g orig2 0 st0).time +
      (reconstructArcTriM stFinal eRoot 0 (H.size - 1)).time) ≤ 80 * H.size
  omega

end

end Papers.arxiv_2007_08123
