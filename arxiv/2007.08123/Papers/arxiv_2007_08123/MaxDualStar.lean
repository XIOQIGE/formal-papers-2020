module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.MaxDualArc
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

/-!
# Deterministic `O(|S_i|)` Cell-Component Extraction (`walkCellCompsM`)

Implements `walkCellCompsM` and proves `walkCellCompsM_spec`: walking `starStep` around site `i`
extracts the exact `Nodup` CCW sequence of merged dual-vertex component IDs of `Cell(i)` in
`≤ 2 * |S_i| + 2` ticks, with `≥ 3` components for interior sites and exact non-coplanar twin
transitions between consecutive entries.

## Main definitions
* `walkCellCompsM`: deterministic `O(|S_i|)` cell-component extractor along `starStep`.

## Main results
* `walkCellCompsM_spec`: runtime, `Nodup`, exact coverage, and consecutive twin transitions.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section
/-! ### Section 4: `O(|S_i|)` cell-component walk `walkCellCompsM` -/

private def walkCellCompsAuxM (twins : Array (Option (ℕ × ℕ))) (compId : Array ℕ)
    (isBdy : Bool) (startF startE : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | 0, _, _, _, acc => pure acc
  | fuel + 1, curF, curE, lastC, acc => do
    TimeM.tick 2
    match starStep twins curF curE with
    | none => pure acc
    | some (nf, ne) =>
      if !isBdy && nf == startF && ne == startE then pure acc
      else
        let c := compId[nf]!
        if c == lastC then
          walkCellCompsAuxM twins compId isBdy startF startE fuel nf ne lastC acc
        else
          walkCellCompsAuxM twins compId isBdy startF startE fuel nf ne c (acc.push c)

/-- Deterministic `O(|S_i|)` walk extracting the deduplicated CCW list of merged dual-vertex
component IDs around site `i` starting from `(startF, startE)`. -/
def walkCellCompsM (twins : Array (Option (ℕ × ℕ))) (compId : Array ℕ)
    (isBdy : Bool) (startF startE fuel : ℕ) : TimeM ℕ (Array ℕ) := do
  TimeM.tick 2
  let c0 := compId[startF]!
  let raw ← walkCellCompsAuxM twins compId isBdy startF startE fuel startF startE c0 #[c0]
  if !isBdy && 1 < raw.size && raw[raw.size - 1]! == raw[0]! then
    pure raw.pop
  else
    pure raw

/-- Pure specification of `walkCellCompsAuxM` along a known orbit `O` starting at index `idx`. -/
private theorem walkCellCompsAuxM_orbit {fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))} {compId : Array ℕ}
    {isBdy : Bool} {O : List (Fin fplus.size × Fin 3)} (hOpos : 0 < O.length)
    (hOnd : O.Nodup)
    (hch : ∀ j (hj : j + 1 < O.length),
      starStep twins O[j].1.1 O[j].2.1 = some (O[j + 1].1.1, O[j + 1].2.1))
    (hend : if isBdy then starStep twins O[O.length - 1].1.1 O[O.length - 1].2.1 = none
            else starStep twins O[O.length - 1].1.1 O[O.length - 1].2.1 =
              some (O[0].1.1, O[0].2.1))
    (rem : ℕ) (hrem : rem < O.length) (fuel : ℕ) (hfuel : rem + 1 ≤ fuel)
    (acc : Array ℕ) (hacc_pos : 0 < acc.size)
    (hlast : acc[acc.size - 1]! = compId[O[O.length - 1 - rem].1.1]!)
    (hacc_mem : ∀ c ∈ acc.toList, ∃ (j : ℕ) (hj : j ≤ O.length - 1 - rem),
      compId[(O[j]'(by omega)).1.1]! = c)
    (hacc_cov : ∀ j (hj : j ≤ O.length - 1 - rem), compId[(O[j]'(by omega)).1.1]! ∈ acc.toList)
    (hacc_adj : ∀ r, r + 1 < acc.size → acc[r]! ≠ acc[r + 1]! ∧
      ∃ (j : ℕ) (hj : j + 1 ≤ O.length - 1 - rem),
        compId[(O[j]'(by omega)).1.1]! = acc[r]! ∧
        compId[(O[j + 1]'(by omega)).1.1]! = acc[r + 1]!)
    (hacc_0 : acc[0]! = compId[O[0].1.1]!)
    (idx : ℕ → ℕ)
    (hidx_bd : ∀ r < acc.size, ∃ hi : idx r ≤ O.length - 1 - rem,
      compId[(O[idx r]'(by omega)).1.1]! = acc[r]!)
    (hidx_st : ∀ r₁ r₂, r₁ < r₂ → r₂ < acc.size → idx r₁ < idx r₂) :
    let res := walkCellCompsAuxM twins compId isBdy O[0].1.1 O[0].2.1 fuel
      O[O.length - 1 - rem].1.1 O[O.length - 1 - rem].2.1
      compId[O[O.length - 1 - rem].1.1]! acc
    res.time = 2 * (rem + 1) ∧
    0 < res.ret.size ∧
    res.ret[0]! = compId[O[0].1.1]! ∧
    res.ret[res.ret.size - 1]! = compId[O[O.length - 1].1.1]! ∧
    (∀ c, c ∈ res.ret.toList ↔ ∃ (j : ℕ) (hj : j < O.length), compId[(O[j]'hj).1.1]! = c) ∧
    (∀ r, r + 1 < res.ret.size → res.ret[r]! ≠ res.ret[r + 1]! ∧
      ∃ (j : ℕ) (hj : j + 1 < O.length),
        compId[(O[j]'(by omega)).1.1]! = res.ret[r]! ∧
        compId[(O[j + 1]'hj).1.1]! = res.ret[r + 1]!) ∧
    ∃ idx' : ℕ → ℕ,
      (∀ r < res.ret.size, ∃ hi : idx' r < O.length,
        compId[(O[idx' r]'hi).1.1]! = res.ret[r]!) ∧
      (∀ r₁ r₂, r₁ < r₂ → r₂ < res.ret.size → idx' r₁ < idx' r₂) := by
  induction rem generalizing fuel acc idx with
  | zero =>
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    dsimp only [walkCellCompsAuxM]
    simp only [Nat.sub_zero, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
    cases isBdy
    · simp only [Bool.false_eq_true, ↓reduceIte] at hend
      rw [hend]
      simp only [Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte,
        TimeM.time_pure, TimeM.ret_pure]
      refine ⟨by omega, hacc_pos, hacc_0, hlast, fun c ↦ ⟨fun hc ↦ ?_, fun ⟨j, hj, hcj⟩ ↦ ?_⟩,
        fun r hr ↦ ?_, idx, fun r hr ↦ ?_, hidx_st⟩
      · obtain ⟨j, hj, hcj⟩ := hacc_mem c hc; exact ⟨j, by omega, hcj⟩
      · rw [← hcj]; exact hacc_cov j (by omega)
      · obtain ⟨hne, j, hj, h1, h2⟩ := hacc_adj r hr
        exact ⟨hne, j, by omega, h1, h2⟩
      · obtain ⟨hi, heq⟩ := hidx_bd r hr; exact ⟨by omega, heq⟩
    · simp only [↓reduceIte] at hend
      rw [hend]
      simp only [TimeM.time_pure, TimeM.ret_pure]
      refine ⟨by omega, hacc_pos, hacc_0, hlast, fun c ↦ ⟨fun hc ↦ ?_, fun ⟨j, hj, hcj⟩ ↦ ?_⟩,
        fun r hr ↦ ?_, idx, fun r hr ↦ ?_, hidx_st⟩
      · obtain ⟨j, hj, hcj⟩ := hacc_mem c hc; exact ⟨j, by omega, hcj⟩
      · rw [← hcj]; exact hacc_cov j (by omega)
      · obtain ⟨hne, j, hj, h1, h2⟩ := hacc_adj r hr
        exact ⟨hne, j, by omega, h1, h2⟩
      · obtain ⟨hi, heq⟩ := hidx_bd r hr; exact ⟨by omega, heq⟩
  | succ rem ih =>
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    set k := O.length - 1 - (rem + 1)
    have hk_lt : k + 1 < O.length := by omega
    have hk1_eq : O.length - 1 - rem = k + 1 := by omega
    have hOk1 : O[O.length - 1 - rem]'(by omega) = O[k + 1] := by congr 1
    have hstep := hch k hk_lt
    have hne0 : ¬(O[k + 1].1.1 == O[0].1.1 && O[k + 1].2.1 == O[0].2.1) := by
      intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h
      have heq : O[k + 1] = O[0] := Prod.ext (Fin.ext h.1) (Fin.ext h.2)
      have := (List.Nodup.getElem_inj_iff hOnd).mp heq
      omega
    have hcond_false : ((!isBdy && O[k + 1].1.1 == O[0].1.1) && O[k + 1].2.1 == O[0].2.1) =
      false := by
      cases isBdy
      · simpa [Bool.and_assoc] using hne0
      · simp
    dsimp only [walkCellCompsAuxM]
    simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
    have hOk : O[O.length - 1 - (rem + 1)]'(by omega) = O[k] := by congr 1
    rw [hOk, hstep]; dsimp only; rw [hcond_false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hsame : compId[O[k + 1].1.1]! = compId[O[k].1.1]!
    · have hbeq : (compId[O[k + 1].1.1]! == compId[O[k].1.1]!) = true := beq_iff_eq.mpr hsame
      rw [hbeq]; simp only [↓reduceIte]
      have hrec := ih (by omega) f' (by omega) acc hacc_pos
        (by rw [hOk1, hsame]; exact hlast)
        (fun c hc ↦ by obtain ⟨j, hj, hcj⟩ := hacc_mem c hc; exact ⟨j, by omega, hcj⟩)
        (fun j hj ↦ by
          by_cases hjk : j ≤ k
          · exact hacc_cov j hjk
          · have hOj : O[j]'(by omega) = O[k + 1] := by congr 1; omega
            rw [hOj, hsame]; exact hacc_cov k le_rfl)
        (fun r hr ↦ by
          obtain ⟨hne, j, hj, h1, h2⟩ := hacc_adj r hr
          exact ⟨hne, j, by omega, h1, h2⟩)
        hacc_0 idx
        (fun r hr ↦ by obtain ⟨hi, heq⟩ := hidx_bd r hr; exact ⟨by omega, heq⟩)
        hidx_st
      rw [hOk1, hsame] at hrec
      refine ⟨by have := hrec.1; omega, hrec.2⟩
    · have hbeq : (compId[O[k + 1].1.1]! == compId[O[k].1.1]!) = false :=
        beq_false_of_ne hsame
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
      let acc' := acc.push compId[O[k + 1].1.1]!
      let idx' := fun r ↦ if r < acc.size then idx r else k + 1
      have hsz' : acc'.size = acc.size + 1 := Array.size_push ..
      have hget_lt : ∀ r (hr : r < acc.size), acc'[r]! = acc[r]! := fun r hr ↦ by
        rw [getElem!_pos acc' r (by omega), Array.getElem_push_lt hr, ← getElem!_pos acc r hr]
      have hget_last : acc'[acc.size]! = compId[O[k + 1].1.1]! := by
        rw [getElem!_pos acc' acc.size (by omega)]; exact Array.getElem_push_eq
      have hrec := ih (by omega) f' (by omega) acc' (by omega)
        (by rw [hOk1, hsz', Nat.add_sub_cancel]; exact hget_last)
        (fun c hc ↦ by
          simp only [acc', Array.toList_push, List.mem_append, List.mem_singleton] at hc
          rcases hc with hc | rfl
          · obtain ⟨j, hj, hcj⟩ := hacc_mem c hc; exact ⟨j, by omega, hcj⟩
          · exact ⟨k + 1, by omega, rfl⟩)
        (fun j hj ↦ by
          simp only [acc', Array.toList_push, List.mem_append, List.mem_singleton]
          by_cases hjk : j ≤ k
          · exact Or.inl (hacc_cov j hjk)
          · have hOj : O[j]'(by omega) = O[k + 1] := by congr 1; omega
            rw [hOj]; exact Or.inr rfl)
        (fun r hr ↦ by
          by_cases hlt : r + 1 < acc.size
          · rw [hget_lt r (by omega), hget_lt (r + 1) hlt]
            obtain ⟨hne, j, hj, h1, h2⟩ := hacc_adj r hlt
            exact ⟨hne, j, by omega, h1, h2⟩
          · have hre : r = acc.size - 1 := by omega
            have hr1 : acc.size - 1 + 1 = acc.size := by omega
            rw [hre, hget_lt (acc.size - 1) (by omega), hlast, hr1, hget_last]
            exact ⟨Ne.symm hsame, k, by omega, rfl, rfl⟩)
        (by rw [hget_lt 0 hacc_pos]; exact hacc_0)
        idx'
        (fun r hr ↦ by
          dsimp only [idx']; split_ifs with hlt
          · obtain ⟨hi, heq⟩ := hidx_bd r hlt
            exact ⟨by omega, by rw [hget_lt r hlt]; exact heq⟩
          · have hre : r = acc.size := by omega
            refine ⟨by omega, ?_⟩
            subst hre; exact hget_last.symm)
        (fun r₁ r₂ h12 h2 ↦ by
          dsimp only [idx']; split_ifs with h1 h2'
          · exact hidx_st r₁ r₂ h12 h2'
          · obtain ⟨hi, _⟩ := hidx_bd r₁ h1; omega
          · omega
          · omega)
      rw [hOk1] at hrec; dsimp only [acc'] at hrec
      refine ⟨by have := hrec.1; omega, hrec.2⟩

/-- **Main Specification of `walkCellCompsM`**:
For any site `i < R.size` with merged coplanar components
`cc := (buildCoplanarCompsM R fplus twins).ret`, walking `walkCellCompsM` from `(startF, startE)`
(the unique unmatched outgoing slot if `isBdy = true`, or any incident slot `anyFace[i]!` if
`isBdy = false`) with `fuel ≥ fplus.size`:
1. Terminates in `≤ 2 * (starSlots fplus i).card + 2` ticks.
2. Produces a `Nodup`, nonempty array `comps` (`3 ≤ comps.size` when `isBdy = false`) containing
   EXACTLY the `cc.compId[f]!` values of all faces `f` incident to `i`.
3. Every consecutive pair `(comps[r]!, comps[r+1]!)` (and `(comps[last]!, comps[0]!)` when
   `isBdy = false`) corresponds to an actual non-coplanar `starStep` twin edge `(f, e) → (f', e')`
   around site `i`!
4. When `isBdy = true`, `comps[0]! = cc.compId[startF]!` and `comps[comps.size - 1]!` equals
   `cc.compId[s_in.1.1]!` where `s_in` is the unique incoming unmatched boundary slot at `i`. -/
theorem walkCellCompsM_spec {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))}
    (hHull : IsPerturbedLowerHull R tris)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    (hf_mem : ∀ t ∈ tris.toList,
      0 < cross2D (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!) →
      ∃ f < fplus.size, fplus[f]! = t)
    (hf_nodup : ∀ f₁ < fplus.size, ∀ f₂ < fplus.size, f₁ ≠ f₂ → ¬triCycEq fplus[f₁]! fplus[f₂]!)
    (htw : ∀ f < fplus.size, ∀ e < 3,
      (∀ f' e', twins[3 * f + e]! = some (f', e') ↔
        f' < fplus.size ∧ e' < 3 ∧
        triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1)) ∧
      (twins[3 * f + e]! = none ↔
        ∀ f' < fplus.size, ∀ e' < 3,
          triEdge fplus[f']! e' ≠ ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1)))
    {i startF startE fuel : ℕ} (hi : i < R.size)
    (hstartF : startF < fplus.size) (hstartE : startE < 3)
    (hstart_i : (triEdge fplus[startF]! startE).1 = i)
    (hfuel : fplus.size ≤ fuel)
    (isBdy : Bool)
    (hbdy_hyp : if isBdy then
        twins[3 * startF + startE]! = none ∧
        (∀ p ∈ starSlots fplus i, twins[3 * p.1.1 + p.2.1]! = none →
          p = (⟨startF, hstartF⟩, ⟨startE, hstartE⟩))
      else ∀ p ∈ starSlots fplus i, twins[3 * p.1.1 + p.2.1]! ≠ none) :
    let cc := (buildCoplanarCompsM R fplus twins).ret
    let res := walkCellCompsM twins cc.compId isBdy startF startE fuel
    res.time ≤ 2 * (starSlots fplus i).card + 2 ∧
    res.ret.toList.Nodup ∧
    0 < res.ret.size ∧
    (∀ c, c ∈ res.ret.toList ↔ ∃ p ∈ starSlots fplus i, cc.compId[p.1.1]! = c) ∧
    (∀ r, r + 1 < res.ret.size →
      res.ret[r]! ≠ res.ret[r + 1]! ∧
      ∃ f < fplus.size, ∃ e < 3, ∃ f' e',
        (triEdge fplus[f]! e).1 = i ∧ starStep twins f e = some (f', e') ∧
        cc.compId[f]! = res.ret[r]! ∧ cc.compId[f']! = res.ret[r + 1]!) ∧
    (isBdy = true →
      res.ret[0]! = cc.compId[startF]! ∧
      ∃ f_in < fplus.size, ∃ e_in < 3,
        (triEdge fplus[f_in]! e_in).1 = i ∧
        starStep twins f_in e_in = none ∧
        res.ret[res.ret.size - 1]! = cc.compId[f_in]!) ∧
    (isBdy = false →
      3 ≤ res.ret.size ∧
      res.ret[res.ret.size - 1]! ≠ res.ret[0]! ∧
      ∃ f < fplus.size, ∃ e < 3, ∃ f' e',
        (triEdge fplus[f]! e).1 = i ∧ starStep twins f e = some (f', e') ∧
        cc.compId[f]! = res.ret[res.ret.size - 1]! ∧ cc.compId[f']! = res.ret[0]!) := by
  have htw_fwd : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      f' < fplus.size ∧ e' < 3 ∧
      triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1) :=
    fun f hf e he f' e' h ↦ (htw f hf e he).1 f' e' |>.mp h
  have htw_symm : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      twins[3 * f' + e']! = some (f, e) := by
    intro f hf e he f' e' h
    have h1 := htw_fwd f hf e he f' e' h
    exact (htw f' h1.1 e' h1.2.1).1 f e |>.mpr ⟨hf, he, by rw [h1.2.2]⟩
  have hcc := buildCoplanarCompsM_spec R fplus twins hf_pos htw_fwd htw_symm
  set cc := (buildCoplanarCompsM R fplus twins).ret
  have hcid_iff : ∀ f₁ < fplus.size, ∀ f₂ < fplus.size,
      cc.compId[f₁]! = cc.compId[f₂]! ↔ triDualVert R fplus[f₁]! = triDualVert R fplus[f₂]! := by
    intro f₁ hf₁ f₂ hf₂; constructor
    · intro h
      have h1 := (hcc.2.2.2.1 f₁ hf₁).2; have h2 := (hcc.2.2.2.1 f₂ hf₂).2
      rw [← h1, ← h2, h]
    · exact coplanar_connected hHull hf_in hf_pos hf_mem hf_nodup htw hcc.2.2.2.2.2 hf₁ hf₂
  have hcard_le : (starSlots fplus i).card ≤ fplus.size := by
    have hinj_f : Set.InjOn (fun p : Fin fplus.size × Fin 3 ↦ p.1) (starSlots fplus i : Set _) :=
      fun p₁ hp₁ p₂ hp₂ h ↦ starSlots_face_inj hHull hf_in hp₁ hp₂ h
    have hle := Finset.card_le_card_of_injOn (fun p : Fin fplus.size × Fin 3 ↦ p.1)
      (fun _ _ ↦ Finset.mem_univ _) hinj_f
    simpa using hle
  have hstart_mem : (⟨startF, hstartF⟩, ⟨startE, hstartE⟩) ∈ starSlots fplus i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstart_i⟩
  obtain ⟨horb_bdy, horb_int⟩ := dual_star_single_orbit hHull hf_in hf_pos hf_nodup htw (i := i)
  obtain ⟨hcont_bdy, hcont_int⟩ :=
    coplanar_orbit_contiguous hHull hf_in hf_pos hf_mem hf_nodup htw hi
  cases isBdy
  · -- Interior case (`isBdy = false`):
    simp only [Bool.false_eq_true, ↓reduceIte] at hbdy_hyp
    obtain ⟨C, hCnd, hClen, hCpos, hCall, hC0, hCch⟩ :=
      horb_int hbdy_hyp (⟨startF, hstartF⟩, ⟨startE, hstartE⟩) hstart_mem
    have haux := walkCellCompsAuxM_orbit (compId := cc.compId) (isBdy := false) hCpos hCnd
      (fun j hj ↦ by
        have h := hCch j (by omega)
        have hCe : C[(j + 1) % C.length]'(Nat.mod_lt _ hCpos) = C[j + 1] := by
          congr 1; exact Nat.mod_eq_of_lt hj
        rwa [hCe] at h)
      (by
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h := hCch (C.length - 1) (by omega)
        have hCe : C[(C.length - 1 + 1) % C.length]'(Nat.mod_lt _ hCpos) = C[0] := by
          congr 1; rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
        rwa [hCe] at h)
      (C.length - 1) (by omega) fuel (by omega) #[cc.compId[startF]!] (by simp)
      (by simp [hC0])
      (fun c hc ↦
        ⟨0, by omega, by rw [hC0, List.mem_singleton.mp hc]⟩)
      (fun j hj ↦ by
        have hOj : C[j]'(by omega) = C[0] := by congr 1; omega
        rw [hOj, hC0]; simp)
      (fun _ h ↦ by simp at h)
      (by simp [hC0])
      (fun _ ↦ 0)
      (fun r hr ↦ by
        simp only [List.size_toArray, List.length_singleton, Nat.lt_one_iff] at hr
        subst hr; exact ⟨by omega, by simp [hC0]⟩)
      (fun _ _ h1 h2 ↦ by simp at h2; omega)
    have hsub_0 : C.length - 1 - (C.length - 1) = 0 := Nat.sub_self _
    simp only [hsub_0, hC0] at haux
    set raw := (walkCellCompsAuxM twins cc.compId false startF startE fuel startF startE
      cc.compId[startF]! #[cc.compId[startF]!]).ret
    obtain ⟨a0, b0, c0, ha0, hb0, hc0, hab0, hbc0, hca0⟩ :=
      interior_star_ge_three_comps hHull hf_in hf_pos htw_fwd hi hCpos
        (fun p hp ↦ (hCall p).mp hp) hCch
    have h3_in_raw : cc.compId[C[a0].1.1]! ∈ raw.toList ∧
        cc.compId[C[b0].1.1]! ∈ raw.toList ∧ cc.compId[C[c0].1.1]! ∈ raw.toList ∧
        cc.compId[C[a0].1.1]! ≠ cc.compId[C[b0].1.1]! ∧
        cc.compId[C[b0].1.1]! ≠ cc.compId[C[c0].1.1]! ∧
        cc.compId[C[c0].1.1]! ≠ cc.compId[C[a0].1.1]! :=
      ⟨(haux.2.2.2.2.1 _).mpr ⟨a0, ha0, rfl⟩, (haux.2.2.2.2.1 _).mpr ⟨b0, hb0, rfl⟩,
       (haux.2.2.2.2.1 _).mpr ⟨c0, hc0, rfl⟩,
       fun h ↦ hab0 ((hcid_iff _ C[a0].1.2 _ C[b0].1.2).mp h),
       fun h ↦ hbc0 ((hcid_iff _ C[b0].1.2 _ C[c0].1.2).mp h),
       fun h ↦ hca0 ((hcid_iff _ C[c0].1.2 _ C[a0].1.2).mp h)⟩
    obtain ⟨idx, hidx_bd, hidx_st⟩ := haux.2.2.2.2.2.2
    have hraw_dup : ∀ r₁ r₂, r₁ < r₂ → r₂ < raw.size → raw[r₁]! = raw[r₂]! →
        r₁ = 0 ∧ r₂ = raw.size - 1 := by
      intro r₁ r₂ h12 hr2 heq
      obtain ⟨hi1, heq1⟩ := hidx_bd r₁ (by omega)
      obtain ⟨hi2, heq2⟩ := hidx_bd r₂ hr2
      have hi12 : idx r₁ < idx r₂ := hidx_st r₁ r₂ h12 hr2
      have hdv : triDualVert R fplus[(C[idx r₁]'hi1).1.1]! =
          triDualVert R fplus[(C[idx r₂]'hi2).1.1]! :=
        (hcid_iff _ (C[idx r₁]'hi1).1.2 _ (C[idx r₂]'hi2).1.2).mp (by rw [heq1, heq2, heq])
      rcases hcont_int C hCnd hCpos (fun p hp ↦ (hCall p).mp hp) hCch (idx r₁) (idx r₂)
          hi1 hi2 hi12 hdv with hmid | hout
      · exfalso
        by_cases hadj : r₁ + 1 = r₂
        · exact (haux.2.2.2.2.2.1 r₁ (by omega)).1 (by rw [hadj]; exact heq)
        · obtain ⟨hi1', heq1'⟩ := hidx_bd (r₁ + 1) (by omega)
          have hm := hmid (idx (r₁ + 1)) hi1'
            (hidx_st r₁ (r₁ + 1) (by omega) (by omega))
            (hidx_st (r₁ + 1) r₂ (by omega) hr2)
          have hcm := (hcid_iff _ (C[idx (r₁ + 1)]'hi1').1.2 _ (C[idx r₁]'hi1).1.2).mpr hm
          rw [heq1', heq1] at hcm
          exact (haux.2.2.2.2.2.1 r₁ (by omega)).1 hcm.symm
      · constructor
        · by_contra hne0
          obtain ⟨hi0, heq0⟩ := hidx_bd (r₁ - 1) (by omega)
          have hm := hout (idx (r₁ - 1)) hi0
            (Or.inr (hidx_st (r₁ - 1) r₁ (by omega) (by omega)))
          have hcm := (hcid_iff _ (C[idx (r₁ - 1)]'hi0).1.2 _ (C[idx r₁]'hi1).1.2).mpr hm
          rw [heq0, heq1] at hcm
          have hne := (haux.2.2.2.2.2.1 (r₁ - 1) (by omega)).1
          rw [show r₁ - 1 + 1 = r₁ by omega] at hne; exact hne hcm
        · by_contra hnel
          obtain ⟨hi2', heq2'⟩ := hidx_bd (r₂ + 1) (by omega)
          have hm := hout (idx (r₂ + 1)) hi2'
            (Or.inl (hidx_st r₂ (r₂ + 1) (by omega) (by omega)))
          have hcm := (hcid_iff _ (C[idx (r₂ + 1)]'hi2').1.2 _ (C[idx r₁]'hi1).1.2).mpr hm
          rw [heq2', heq1, heq] at hcm
          exact (haux.2.2.2.2.2.1 r₂ (by omega)).1 hcm.symm
    have hraw_ge3 : 3 ≤ raw.size := by
      have hsub : ({cc.compId[C[a0].1.1]!, cc.compId[C[b0].1.1]!,
        cc.compId[C[c0].1.1]!} : Finset ℕ) ⊆
          raw.toList.toFinset := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [List.mem_toFinset]
        rcases hx with rfl | rfl | rfl
        · exact h3_in_raw.1
        · exact h3_in_raw.2.1
        · exact h3_in_raw.2.2.1
      have hcard := Finset.card_le_card hsub
      have h3c : ({cc.compId[C[a0].1.1]!, cc.compId[C[b0].1.1]!,
        cc.compId[C[c0].1.1]!} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h3_in_raw.2.2.2.1, Ne.symm h3_in_raw.2.2.2.2.2]),
          Finset.card_insert_of_notMem (by simp [h3_in_raw.2.2.2.2.1]), Finset.card_singleton]
      have hle := List.toFinset_card_le raw.toList
      simp only [Array.length_toList] at hle; omega
    -- Now analyze the optional pop in `walkCellCompsM`!
    dsimp only [walkCellCompsM]
    simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, Bool.not_false, Bool.true_and]
    have h1lt : decide (1 < raw.size) = true := decide_eq_true (by omega)
    have htime_bd : 2 + (walkCellCompsAuxM twins cc.compId false startF startE fuel startF startE
        cc.compId[startF]! #[cc.compId[startF]!]).time ≤ 2 * (starSlots fplus i).card + 2 := by
      rw [haux.1, hClen]; omega
    by_cases hwrap : raw[raw.size - 1]! = raw[0]!
    · have hcond : (decide (1 < raw.size) && (raw[raw.size - 1]! == raw[0]!)) = true := by
        simp [h1lt, hwrap]
      rw [hcond]; simp only [↓reduceIte, TimeM.time_pure, TimeM.ret_pure, add_zero]
      have hpop_sz : raw.pop.size = raw.size - 1 := Array.size_pop
      have hpop_get : ∀ r (hr : r < raw.pop.size), raw.pop[r]! = raw[r]! := fun r hr ↦ by
        rw [getElem!_pos raw.pop r hr, Array.getElem_pop, ← getElem!_pos raw r (by omega)]
      have hpop_nd : raw.pop.toList.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ heq
        apply Fin.ext; dsimp only
        by_contra hne
        simp only [Array.length_toList] at hr₁ hr₂
        have hget : raw[r₁]! = raw[r₂]! := by
          rw [← hpop_get r₁ hr₁, ← hpop_get r₂ hr₂, getElem!_pos raw.pop r₁ hr₁,
            getElem!_pos raw.pop r₂ hr₂]
          simpa using heq
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := (hraw_dup r₁ r₂ hlt (by omega) hget).2; omega
        · have := (hraw_dup r₂ r₁ hgt (by omega) hget.symm).2; omega
      have hpop_mem : ∀ c, c ∈ raw.pop.toList ↔ c ∈ raw.toList := by
        intro c; constructor
        · intro hc
          obtain ⟨r, hr, hrc⟩ := List.mem_iff_getElem.mp hc
          simp only [Array.length_toList] at hr
          have : raw[r]! = c := by
            rw [← hpop_get r hr, getElem!_pos raw.pop r hr]; simpa using hrc
          rw [← this, getElem!_pos raw r (by omega)]; exact Array.getElem_mem_toList (by omega)
        · intro hc
          obtain ⟨r, hr, hrc⟩ := List.mem_iff_getElem.mp hc
          simp only [Array.length_toList] at hr
          by_cases hlast_r : r = raw.size - 1
          · have h0c : raw.pop[0]! = c := by
              rw [hpop_get 0 (by omega), ← hwrap, ← hlast_r, getElem!_pos raw r hr]; simpa using hrc
            rw [← h0c, getElem!_pos raw.pop 0 (by omega)]; exact Array.getElem_mem_toList (by omega)
          · have hrc' : raw.pop[r]! = c := by
              rw [hpop_get r (by omega), getElem!_pos raw r hr]; simpa using hrc
            rw [← hrc', getElem!_pos raw.pop r (by omega)]
            exact Array.getElem_mem_toList (by omega)
      have hpop_ge3 : 3 ≤ raw.pop.size := by
        have hsub : ({cc.compId[C[a0].1.1]!, cc.compId[C[b0].1.1]!,
          cc.compId[C[c0].1.1]!} : Finset ℕ) ⊆
            raw.pop.toList.toFinset := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [List.mem_toFinset, hpop_mem]
          rcases hx with rfl | rfl | rfl
          · exact h3_in_raw.1
          · exact h3_in_raw.2.1
          · exact h3_in_raw.2.2.1
        have hcard := Finset.card_le_card hsub
        have h3c : ({cc.compId[C[a0].1.1]!, cc.compId[C[b0].1.1]!,
          cc.compId[C[c0].1.1]!} : Finset ℕ).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h3_in_raw.2.2.2.1,
            Ne.symm h3_in_raw.2.2.2.2.2]),
            Finset.card_insert_of_notMem (by simp [h3_in_raw.2.2.2.2.1]), Finset.card_singleton]
        have hle := List.toFinset_card_le raw.pop.toList
        simp only [Array.length_toList] at hle; omega
      refine ⟨htime_bd, hpop_nd, by change 0 < raw.pop.size; omega, fun c ↦ ?_, fun r hr ↦ ?_,
        fun h ↦ by simp at h, fun _ ↦ ?_⟩
      · rw [hpop_mem, haux.2.2.2.2.1 c]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨C[j], (hCall _).mp (List.getElem_mem hj), rfl⟩
        · rintro ⟨p, hp, rfl⟩
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hCall p).mpr hp)
          exact ⟨j, hj, rfl⟩
      · change r + 1 < raw.pop.size at hr
        rw [hpop_get r (by omega), hpop_get (r + 1) hr]
        obtain ⟨hne, j, hj, h1, h2⟩ := haux.2.2.2.2.2.1 r (by omega)
        have hstep := hCch j (by omega)
        have hCe : C[(j + 1) % C.length]'(Nat.mod_lt _ hCpos) = C[j + 1] := by
          congr 1; exact Nat.mod_eq_of_lt hj
        rw [hCe] at hstep
        exact ⟨hne, C[j].1.1, C[j].1.2, C[j].2.1, C[j].2.2, C[j + 1].1.1, C[j + 1].2.1,
          (Finset.mem_filter.mp ((hCall _).mp (List.getElem_mem (by omega)))).2, hstep, h1, h2⟩
      · refine ⟨hpop_ge3, ?_, ?_⟩
        · rw [hpop_get (raw.pop.size - 1) (by omega), hpop_get 0 (by omega), ← hwrap]
          have h := (haux.2.2.2.2.2.1 (raw.size - 2) (by omega)).1
          convert h using 2 <;> omega
        · obtain ⟨_, j, hj, h1, h2⟩ := haux.2.2.2.2.2.1 (raw.size - 2) (by omega)
          have hstep := hCch j (by omega)
          have hCe : C[(j + 1) % C.length]'(Nat.mod_lt _ hCpos) = C[j + 1] := by
            congr 1; exact Nat.mod_eq_of_lt hj
          rw [hCe] at hstep
          refine ⟨C[j].1.1, C[j].1.2, C[j].2.1, C[j].2.2, C[j + 1].1.1, C[j + 1].2.1,
            (Finset.mem_filter.mp ((hCall _).mp (List.getElem_mem (by omega)))).2, hstep, ?_, ?_⟩
          · rw [hpop_get (raw.pop.size - 1) (by omega)]; convert h1 using 2; omega
          · rw [hpop_get 0 (by omega), ← hwrap]; convert h2 using 2; omega
    · have hcond : (decide (1 < raw.size) && (raw[raw.size - 1]! == raw[0]!)) = false := by
        simp [beq_false_of_ne hwrap]
      rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure,
        add_zero]
      have hraw_nd : raw.toList.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ heq
        apply Fin.ext; dsimp only
        by_contra hne
        simp only [Array.length_toList] at hr₁ hr₂
        have hget : raw[r₁]! = raw[r₂]! := by
          rw [getElem!_pos raw r₁ hr₁, getElem!_pos raw r₂ hr₂]; simpa using heq
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨h0, hl⟩ := hraw_dup r₁ r₂ hlt hr₂ hget
          rw [h0, hl] at hget; exact hwrap hget.symm
        · obtain ⟨h0, hl⟩ := hraw_dup r₂ r₁ hgt hr₁ hget.symm
          rw [h0, hl] at hget; exact hwrap hget
      refine ⟨htime_bd, hraw_nd, by change 0 < raw.size; omega, fun c ↦ ?_, fun r hr ↦ ?_,
        fun h ↦ by simp at h, fun _ ↦ ?_⟩
      · rw [haux.2.2.2.2.1 c]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨C[j], (hCall _).mp (List.getElem_mem hj), rfl⟩
        · rintro ⟨p, hp, rfl⟩
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hCall p).mpr hp)
          exact ⟨j, hj, rfl⟩
      · obtain ⟨hne, j, hj, h1, h2⟩ := haux.2.2.2.2.2.1 r hr
        have hstep := hCch j (by omega)
        have hCe : C[(j + 1) % C.length]'(Nat.mod_lt _ hCpos) = C[j + 1] := by
          congr 1; exact Nat.mod_eq_of_lt hj
        rw [hCe] at hstep
        exact ⟨hne, C[j].1.1, C[j].1.2, C[j].2.1, C[j].2.2, C[j + 1].1.1, C[j + 1].2.1,
          (Finset.mem_filter.mp ((hCall _).mp (List.getElem_mem (by omega)))).2, hstep, h1, h2⟩
      · refine ⟨hraw_ge3, hwrap, C[C.length - 1].1.1, C[C.length - 1].1.2, C[C.length - 1].2.1,
          C[C.length - 1].2.2, C[0].1.1, C[0].2.1,
          (Finset.mem_filter.mp ((hCall _).mp (List.getElem_mem (by omega)))).2, ?_,
          haux.2.2.2.1.symm, by rw [hC0]; exact haux.2.2.1.symm⟩
        have h := hCch (C.length - 1) (by omega)
        have hCe : C[(C.length - 1 + 1) % C.length]'(Nat.mod_lt _ hCpos) = C[0] := by
          congr 1; rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
        rwa [hCe] at h
  · -- Boundary case (`isBdy = true`):
    simp only [↓reduceIte] at hbdy_hyp
    obtain ⟨L, hLnd, hLlen, hLpos, hLall, hL0, hLch, hLend⟩ :=
      horb_bdy (⟨startF, hstartF⟩, ⟨startE, hstartE⟩) hstart_mem hbdy_hyp.1 hbdy_hyp.2
    have haux := walkCellCompsAuxM_orbit (compId := cc.compId) (isBdy := true) hLpos hLnd
      hLch (by simp only [↓reduceIte]; exact hLend)
      (L.length - 1) (by omega) fuel (by omega) #[cc.compId[startF]!] (by simp)
      (by simp [hL0])
      (fun c hc ↦
        ⟨0, by omega, by rw [hL0, List.mem_singleton.mp hc]⟩)
      (fun j hj ↦ by
        have hLj : L[j]'(by omega) = L[0] := by congr 1; omega
        rw [hLj, hL0]; simp)
      (fun _ h ↦ by simp at h)
      (by simp [hL0])
      (fun _ ↦ 0)
      (fun r hr ↦ by
        simp only [List.size_toArray, List.length_singleton, Nat.lt_one_iff] at hr
        subst hr; exact ⟨by omega, by simp [hL0]⟩)
      (fun _ _ h1 h2 ↦ by simp at h2; omega)
    have hsub_0 : L.length - 1 - (L.length - 1) = 0 := Nat.sub_self _
    simp only [hsub_0, hL0] at haux
    set raw := (walkCellCompsAuxM twins cc.compId true startF startE fuel startF startE
      cc.compId[startF]! #[cc.compId[startF]!]).ret
    obtain ⟨idx, hidx_bd, hidx_st⟩ := haux.2.2.2.2.2.2
    have hraw_nd : raw.toList.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ heq
      apply Fin.ext; dsimp only
      by_contra hne
      simp only [Array.length_toList] at hr₁ hr₂
      have hget : raw[r₁]! = raw[r₂]! := by
        rw [getElem!_pos raw r₁ hr₁, getElem!_pos raw r₂ hr₂]; simpa using heq
      have hcontra : ∀ a b, a < b → b < raw.size → raw[a]! = raw[b]! → False := by
        intro a b hab hb heq'
        by_cases hadj : a + 1 = b
        · exact (haux.2.2.2.2.2.1 a (by omega)).1 (by rw [hadj]; exact heq')
        · obtain ⟨hia, heqa⟩ := hidx_bd a (by omega)
          obtain ⟨hib, heqb⟩ := hidx_bd b hb
          obtain ⟨hi1, heq1⟩ := hidx_bd (a + 1) (by omega)
          have hdv : triDualVert R fplus[(L[idx a]'hia).1.1]! =
              triDualVert R fplus[(L[idx b]'hib).1.1]! :=
            (hcid_iff _ (L[idx a]'hia).1.2 _ (L[idx b]'hib).1.2).mp (by rw [heqa, heqb, heq'])
          have hmid := hcont_bdy L hLpos (fun p hp ↦ (hLall p).mp hp)
            (by rw [hL0]; exact hbdy_hyp.1)
            hLch (idx a) (idx (a + 1)) (idx b) hia hib
            (hidx_st a (a + 1) (by omega) (by omega)) (hidx_st (a + 1) b (by omega) hb) hdv
          have hcm := (hcid_iff _ (L[idx (a + 1)]'hi1).1.2 _ (L[idx a]'hia).1.2).mpr hmid
          rw [heq1, heqa] at hcm
          exact (haux.2.2.2.2.2.1 a (by omega)).1 hcm.symm
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hcontra r₁ r₂ hlt hr₂ hget
      · exact hcontra r₂ r₁ hgt hr₁ hget.symm
    dsimp only [walkCellCompsM]
    simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure, add_zero]
    refine ⟨by rw [haux.1, hLlen]; omega, hraw_nd, haux.2.1, fun c ↦ ?_, fun r hr ↦ ?_,
      fun _ ↦ ?_, fun h ↦ by simp at h⟩
    · rw [haux.2.2.2.2.1 c]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨L[j], (hLall _).mp (List.getElem_mem hj), rfl⟩
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hLall p).mpr hp)
        exact ⟨j, hj, rfl⟩
    · obtain ⟨hne, j, hj, h1, h2⟩ := haux.2.2.2.2.2.1 r hr
      exact ⟨hne, L[j].1.1, L[j].1.2, L[j].2.1, L[j].2.2, L[j + 1].1.1, L[j + 1].2.1,
        (Finset.mem_filter.mp ((hLall _).mp (List.getElem_mem (by omega)))).2, hLch j hj, h1, h2⟩
    · refine ⟨haux.2.2.1, L[L.length - 1].1.1, L[L.length - 1].1.2,
        L[L.length - 1].2.1, L[L.length - 1].2.2,
        (Finset.mem_filter.mp ((hLall _).mp (List.getElem_mem (by omega)))).2, hLend,
        haux.2.2.2.1⟩


end

end Papers.arxiv_2007_08123
