module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2007_08123.ChewWalk
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 3-Pass Star Retriangulation & Single-Site Insertion (`insertSiteM`)

Completes the `O(deg(w) + |C| + deg'(r))` single-site insertion step of Chew's randomized
incremental 3D lower convex hull on `SphereTri`, preserving `SphereTriValid R (insert r S)`.

## Main definitions
* `retriPass1M`, `retriPass2M`, `retriPass3M`, `insertSiteM`

## Main results
* `insertSiteM_spec`
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: Array update helpers -/

private theorem arrSet_size {α : Type*} (a : Array α) (i : ℕ) (v : α) :
    (a.set! i v).size = a.size := Array.size_setIfInBounds

private theorem arrSet_get_self {α : Type*} [Inhabited α] (a : Array α) (i : ℕ) (v : α)
    (hi : i < a.size) : (a.set! i v)[i]! = v := by
  rw [getElem!_pos _ i (by rw [arrSet_size]; exact hi)]
  exact Array.getElem_setIfInBounds_self (by rw [Array.size_setIfInBounds]; exact hi)

private theorem arrSet_get_ne {α : Type*} [Inhabited α] (a : Array α) (i j : ℕ) (v : α)
    (hj : j < a.size) (hne : i ≠ j) : (a.set! i v)[j]! = a[j]! := by
  rw [getElem!_pos _ j (by rw [arrSet_size]; exact hj), getElem!_pos _ j hj]
  exact Array.getElem_setIfInBounds_ne hj hne

private theorem arrPush_get_last {α : Type*} [Inhabited α] (a : Array α) (v : α) :
    (a.push v)[a.size]! = v := by
  rw [getElem!_pos _ a.size (by simp)]
  exact Array.getElem_push_eq

private theorem arrPush_get_lt {α : Type*} [Inhabited α] (a : Array α) (v : α) (j : ℕ)
    (hj : j < a.size) : (a.push v)[j]! = a[j]! := by
  rw [getElem!_pos _ j (by simp; omega), getElem!_pos _ j hj]
  exact Array.getElem_push_lt hj

/-! ### Section 2: Finding a conflicting seed face in the star of `x`-neighbor `w` -/
/-! ### Section 4: 3-pass star retriangulation & `insertSiteM` -/

/-- Pass 1 of star retriangulation: create `|hor|` new faces around `r`, stitch outer twins,
record each face's `(nfId, e_from_r)` in `aux[u]`, and update `vertFace`. -/
def retriPass1M (k r : ℕ) :
    List ((ℕ × ℕ) × (ℕ × ℕ)) →
    Array (ℕ × ℕ × ℕ) → Array (ℕ × ℕ) → Array Bool →
    Array (ℕ × ℕ) → Array (Option (ℕ × ℕ)) →
    TimeM ℕ (Array (ℕ × ℕ × ℕ) × Array (ℕ × ℕ) × Array Bool ×
      Array (ℕ × ℕ) × Array (Option (ℕ × ℕ)))
  | [], faces, twins, alive, vf, aux => pure (faces, twins, alive, vf, aux)
  | ((f', e'), (u, v)) :: rest, faces, twins, alive, vf, aux => do
    TimeM.tick 1
    let nfId := faces.size
    let nf := newFace k r u v
    let es := newFaceSlots k u v
    let vs := newFaceVertSlots k u v
    let faces1 := faces.push nf
    let alive1 := alive.push true
    let twins1 := ((twins.push (0, 0)).push (0, 0)).push (0, 0)
    let twins2 := (twins1.set! (3 * nfId + es.1) (f', e')).set! (3 * f' + e') (nfId, es.1)
    let aux1 := aux.set! u (some (nfId, es.2.2))
    let vf1 := if u < k then vf.set! u (nfId, vs.1) else vf
    let vf2 := if v < k then vf1.set! v (nfId, vs.2.1) else vf1
    let vf3 := vf2.set! r (nfId, vs.2.2)
    retriPass1M k r rest faces1 twins2 alive1 vf3 aux1

/-- Pass 2 of star retriangulation: stitch radial twins `(v, r) ↔ (r, v)` using `aux[v]`. -/
def retriPass2M (k : ℕ) :
    List ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ → Array (ℕ × ℕ) → Array (Option (ℕ × ℕ)) →
    TimeM ℕ (Array (ℕ × ℕ))
  | [], _, twins, _ => pure twins
  | (_, (u, v)) :: rest, nfId, twins, aux => do
    TimeM.tick 1
    let es := newFaceSlots k u v
    let twins1 :=
      match aux[v]! with
      | some (nf2, eFrom2) =>
        (twins.set! (3 * nfId + es.2.1) (nf2, eFrom2)).set!
          (3 * nf2 + eFrom2) (nfId, es.2.1)
      | none => twins
    retriPass2M k rest (nfId + 1) twins1 aux

/-- Pass 3 of star retriangulation: clear `aux[u] := none` for every horizon source `u`. -/
def retriPass3M :
    List ((ℕ × ℕ) × (ℕ × ℕ)) → Array (Option (ℕ × ℕ)) → TimeM ℕ (Array (Option (ℕ × ℕ)))
  | [], aux => pure aux
  | (_, (u, _)) :: rest, aux => do
    TimeM.tick 1
    retriPass3M rest (aux.set! u none)

/-- Complete single-site insertion of `r ∉ S` into `SphereTri` starting from `x`-neighbor `w ∈ S`,
reusing clean scratch array `aux : Array (Option (ℕ × ℕ))` of size `R.size + 1`. -/
noncomputable def insertSiteM (R : Array Point2D) (st : SphereTri)
    (aux : Array (Option (ℕ × ℕ))) (r w : ℕ) :
    TimeM ℕ (SphereTri × Array (Option (ℕ × ℕ))) := do
  let fSeed ← findSeedFaceM R st r w st.faces.size
  let (alive1, hor) ← collectCavityM R st r fSeed st.faces.size
  let base := st.faces.size
  let (faces1, twins1, alive2, vf1, aux1) ←
    retriPass1M R.size r hor st.faces st.twins alive1 st.vertFace aux
  let twins2 ← retriPass2M R.size hor base twins1 aux1
  let aux2 ← retriPass3M hor aux1
  pure ({ faces := faces1, twins := twins2, alive := alive2, vertFace := vf1 }, aux2)

private theorem retriPass3M_spec :
    ∀ (rem : List ((ℕ × ℕ) × (ℕ × ℕ))) (aux : Array (Option (ℕ × ℕ))),
      (retriPass3M rem aux).time = rem.length ∧
      (retriPass3M rem aux).ret.size = aux.size ∧
      ∀ x < aux.size,
        (retriPass3M rem aux).ret[x]! =
          if x ∈ rem.map (fun h ↦ h.2.1) then none else aux[x]! := by
  intro rem; induction rem with
  | nil =>
    intro aux
    simp [retriPass3M, TimeM.time_pure, TimeM.ret_pure]
  | cons hd tl ih =>
    intro aux
    rcases hd with ⟨_, ⟨u, v⟩⟩
    have hrec := ih (aux.set! u none)
    simp only [retriPass3M, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, List.length_cons,
      List.map_cons, List.mem_cons]
    refine ⟨by rw [hrec.1]; omega, by rw [hrec.2.1, arrSet_size], fun x hx ↦ ?_⟩
    rw [hrec.2.2 x (by rw [arrSet_size]; exact hx)]
    by_cases htl : x ∈ tl.map (fun h ↦ h.2.1)
    · simp only [htl, or_true, ↓reduceIte]
    · by_cases hxu : x = u
      · subst hxu
        simp only [htl, true_or, ↓reduceIte, arrSet_get_self aux x none hx]
      · simp only [htl, hxu, or_self, ↓reduceIte, arrSet_get_ne aux u x none hx (Ne.symm hxu)]

private theorem retriPass1M_spec (k r : ℕ) (hr : r < k) :
    ∀ (rem : List ((ℕ × ℕ) × (ℕ × ℕ))) (faces : Array (ℕ × ℕ × ℕ)) (twins : Array (ℕ × ℕ))
      (alive : Array Bool) (vf : Array (ℕ × ℕ)) (aux : Array (Option (ℕ × ℕ))),
      alive.size = faces.size →
      twins.size = 3 * faces.size →
      vf.size = k →
      aux.size = k + 1 →
      (rem.map (fun h ↦ h.2.1)).Nodup →
      (rem.map Prod.fst).Nodup →
      (∀ h ∈ rem, h.1.1 < faces.size ∧ h.1.2 < 3 ∧
        h.2.1 ≤ k ∧ h.2.2 ≤ k ∧ ¬(h.2.1 = k ∧ h.2.2 = k)) →
      let res := retriPass1M k r rem faces twins alive vf aux
      let faces' := res.ret.1
      let twins' := res.ret.2.1
      let alive' := res.ret.2.2.1
      let vf' := res.ret.2.2.2.1
      let aux' := res.ret.2.2.2.2
      res.time = rem.length ∧
      faces'.size = faces.size + rem.length ∧
      alive'.size = faces.size + rem.length ∧
      twins'.size = 3 * (faces.size + rem.length) ∧
      vf'.size = k ∧
      aux'.size = k + 1 ∧
      (∀ i < faces.size, faces'[i]! = faces[i]! ∧ alive'[i]! = alive[i]!) ∧
      (∀ j (hj : j < rem.length),
        faces'[faces.size + j]! = newFace k r rem[j].2.1 rem[j].2.2 ∧
        alive'[faces.size + j]! = true ∧
        twins'[3 * (faces.size + j) + (newFaceSlots k rem[j].2.1 rem[j].2.2).1]! = rem[j].1) ∧
      (∀ f < faces.size, ∀ e < 3,
        (∀ j (hj : j < rem.length), rem[j].1 = (f, e) →
          twins'[3 * f + e]! = (faces.size + j, (newFaceSlots k rem[j].2.1 rem[j].2.2).1)) ∧
        ((∀ h ∈ rem, h.1 ≠ (f, e)) → twins'[3 * f + e]! = twins[3 * f + e]!)) ∧
      (∀ x < k + 1,
        (∀ j (hj : j < rem.length), rem[j].2.1 = x →
          aux'[x]! = some (faces.size + j, (newFaceSlots k rem[j].2.1 rem[j].2.2).2.2)) ∧
        ((∀ h ∈ rem, h.2.1 ≠ x) → aux'[x]! = aux[x]!)) ∧
      (∀ x < k,
        (((x = r ∧ rem ≠ []) ∨ ∃ h ∈ rem, h.2.1 = x ∨ h.2.2 = x) →
          ∃ j, ∃ hj : j < rem.length,
            vf'[x]!.1 = faces.size + j ∧ vf'[x]!.2 < 3 ∧
            triVert (newFace k r rem[j].2.1 rem[j].2.2) vf'[x]!.2 = x) ∧
        ((¬(x = r ∧ rem ≠ []) ∧ ∀ h ∈ rem, h.2.1 ≠ x ∧ h.2.2 ≠ x) → vf'[x]! = vf[x]!)) := by
  intro rem; induction rem with
  | nil =>
    intro faces twins alive vf aux hsa hst hsv hsaux _ _ _
    simp only [retriPass1M, TimeM.time_pure, TimeM.ret_pure, List.length_nil, add_zero]
    refine ⟨trivial, trivial, hsa, hst, hsv, hsaux, fun _ _ ↦ ⟨trivial, trivial⟩,
      fun _ h ↦ (Nat.not_lt_zero _ h).elim,
      fun _ _ _ _ ↦ ⟨fun _ h _ ↦ (Nat.not_lt_zero _ h).elim, fun _ ↦ trivial⟩,
      fun _ _ ↦ ⟨fun _ h _ ↦ (Nat.not_lt_zero _ h).elim, fun _ ↦ trivial⟩,
      fun _ _ ↦ ⟨fun h ↦ by
        rcases h with ⟨_, h⟩ | ⟨_, h, _⟩
        · exact (h rfl).elim
        · exact (List.not_mem_nil h).elim,
        fun _ ↦ trivial⟩⟩
  | cons hd tl ih =>
    intro faces twins alive vf aux hsa hst hsv hsaux hnd_u hnd_tw hval
    rcases hd with ⟨⟨f', e'⟩, ⟨u, v⟩⟩
    have hhd := hval ((f', e'), (u, v)) List.mem_cons_self
    dsimp only at hhd
    have hnf_e := newFace_edges (r := r) hhd.2.2.1 hhd.2.2.2.1 hhd.2.2.2.2
    have hnd_u' := List.nodup_cons.mp hnd_u
    have hnd_tw' := List.nodup_cons.mp hnd_tw
    set nfId := faces.size
    set es := newFaceSlots k u v
    set vs := newFaceVertSlots k u v
    set faces1 := faces.push (newFace k r u v)
    set alive1 := alive.push true
    set twins0 := ((twins.push (0, 0)).push (0, 0)).push (0, 0)
    set twins1 := (twins0.set! (3 * nfId + es.1) (f', e')).set! (3 * f' + e') (nfId, es.1)
    set aux1 := aux.set! u (some (nfId, es.2.2))
    set vf1 := if u < k then vf.set! u (nfId, vs.1) else vf
    set vf2 := if v < k then vf1.set! v (nfId, vs.2.1) else vf1
    set vf3 := vf2.set! r (nfId, vs.2.2)
    have hsz_f1 : faces1.size = nfId + 1 := by simp [faces1, nfId]
    have hsz_a1 : alive1.size = nfId + 1 := by simp [alive1, hsa, nfId]
    have hsz_t0 : twins0.size = 3 * (nfId + 1) := by simp [twins0, hst, nfId]; omega
    have hsz_t1 : twins1.size = 3 * (nfId + 1) := by simp [twins1, hsz_t0]
    have hsz_v1 : vf1.size = k := by dsimp only [vf1]; split_ifs <;> simp [hsv]
    have hsz_v2 : vf2.size = k := by dsimp only [vf2]; split_ifs <;> simp [hsz_v1]
    have hsz_v3 : vf3.size = k := by simp [vf3, hsz_v2]
    have hsz_aux1 : aux1.size = k + 1 := by simp [aux1, hsaux]
    have hval_tl : ∀ h ∈ tl, h.1.1 < faces1.size ∧ h.1.2 < 3 ∧
        h.2.1 ≤ k ∧ h.2.2 ≤ k ∧ ¬(h.2.1 = k ∧ h.2.2 = k) := fun h hh ↦ by
      have hv := hval h (List.mem_cons_of_mem _ hh)
      exact ⟨by omega, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2⟩
    have hrec := ih faces1 twins1 alive1 vf3 aux1
      (by omega) (by omega) hsz_v3 hsz_aux1 hnd_u'.2 hnd_tw'.2 hval_tl
    simp only [retriPass1M, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, List.length_cons]
    have htw1_old : ∀ f < nfId, ∀ e < 3, (f, e) ≠ (f', e') →
        twins1[3 * f + e]! = twins[3 * f + e]! := fun f hf e he hne ↦ by
      have hidx_ne1 : 3 * f' + e' ≠ 3 * f + e := fun h ↦
        hne (Prod.ext (by omega) (by omega))
      have hidx_ne2 : 3 * nfId + es.1 ≠ 3 * f + e := by have := hnf_e.1; omega
      rw [arrSet_get_ne _ _ _ _ (by rw [arrSet_size, hsz_t0]; omega) hidx_ne1,
        arrSet_get_ne _ _ _ _ (by rw [hsz_t0]; omega) hidx_ne2]
      dsimp only [twins0]
      rw [arrPush_get_lt _ _ _ (by simp [hst]; omega),
        arrPush_get_lt _ _ _ (by simp [hst]; omega),
        arrPush_get_lt _ _ _ (by omega)]
    have htw1_fp : twins1[3 * f' + e']! = (nfId, es.1) :=
      arrSet_get_self _ _ _ (by rw [arrSet_size, hsz_t0]; omega)
    have htw1_nf : twins1[3 * nfId + es.1]! = (f', e') := by
      have hidx_ne : 3 * f' + e' ≠ 3 * nfId + es.1 := by have := hnf_e.1; omega
      rw [arrSet_get_ne _ _ _ _ (by rw [arrSet_size, hsz_t0]; omega) hidx_ne,
        arrSet_get_self _ _ _ (by rw [hsz_t0]; have := hnf_e.1; omega)]
    refine ⟨by rw [hrec.1]; omega,
      by rw [hrec.2.1, hsz_f1]; omega,
      by rw [hrec.2.2.1, hsz_f1]; omega,
      by rw [hrec.2.2.2.1, hsz_f1]; omega,
      hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have h1 := hrec.2.2.2.2.2.2.1 i (by omega)
      rw [h1.1, h1.2, arrPush_get_lt faces _ i hi, arrPush_get_lt alive _ i (by omega)]
      exact ⟨rfl, rfl⟩
    · intro j hj
      cases j with
      | zero =>
        simp only [add_zero, List.getElem_cons_zero]
        have h1 := hrec.2.2.2.2.2.2.1 nfId (by omega)
        have hno_tl : ∀ h ∈ tl, h.1 ≠ (nfId, es.1) := fun h hh heq ↦ by
          have := (hval h (List.mem_cons_of_mem _ hh)).1
          have := congrArg Prod.fst heq; omega
        have htw_eq := (hrec.2.2.2.2.2.2.2.2.1 nfId (by omega) es.1 hnf_e.1).2 hno_tl
        exact ⟨by rw [h1.1, arrPush_get_last],
          by rw [h1.2]; change (alive.push true)[nfId]! = true; rw [← hsa, arrPush_get_last],
          by rw [htw_eq, htw1_nf]⟩
      | succ j' =>
        simp only [List.getElem_cons_succ]
        have hj' : j' < tl.length := by omega
        have h1 := hrec.2.2.2.2.2.2.2.1 j' hj'
        rw [show nfId + (j' + 1) = faces1.size + j' by omega]
        exact h1
    · intro f hf e he
      refine ⟨fun j hj hjeq ↦ ?_, fun hno ↦ ?_⟩
      · cases j with
        | zero =>
          simp only [add_zero, List.getElem_cons_zero, Prod.mk.injEq] at hjeq ⊢
          rcases hjeq with ⟨rfl, rfl⟩
          have hno_tl : ∀ h ∈ tl, h.1 ≠ (f', e') := fun h hh heq ↦
            hnd_tw'.1 (List.mem_map.mpr ⟨h, hh, heq⟩)
          rw [(hrec.2.2.2.2.2.2.2.2.1 f' (by omega) e' he).2 hno_tl, htw1_fp]
        | succ j' =>
          simp only [List.getElem_cons_succ] at hjeq ⊢
          have hj' : j' < tl.length := by omega
          have h1 := (hrec.2.2.2.2.2.2.2.2.1 f (by omega) e he).1 j' hj' hjeq
          rw [h1, show faces1.size + j' = nfId + (j' + 1) by omega]
      · have hne_hd : (f, e) ≠ (f', e') := fun h ↦ hno _ List.mem_cons_self h.symm
        have hno_tl : ∀ h ∈ tl, h.1 ≠ (f, e) := fun h hh ↦ hno h (List.mem_cons_of_mem _ hh)
        rw [(hrec.2.2.2.2.2.2.2.2.1 f (by omega) e he).2 hno_tl, htw1_old f hf e he hne_hd]
    · intro x hx
      refine ⟨fun j hj hjeq ↦ ?_, fun hno ↦ ?_⟩
      · cases j with
        | zero =>
          simp only [add_zero, List.getElem_cons_zero] at hjeq ⊢
          subst hjeq
          have hno_tl : ∀ h ∈ tl, h.2.1 ≠ u := fun h hh heq ↦
            hnd_u'.1 (List.mem_map.mpr ⟨h, hh, heq⟩)
          rw [(hrec.2.2.2.2.2.2.2.2.2.1 u hx).2 hno_tl,
            arrSet_get_self aux u _ (by omega)]
        | succ j' =>
          simp only [List.getElem_cons_succ] at hjeq ⊢
          have hj' : j' < tl.length := by omega
          have h1 := (hrec.2.2.2.2.2.2.2.2.2.1 x hx).1 j' hj' hjeq
          rw [h1, show faces1.size + j' = nfId + (j' + 1) by omega]
      · have hne_u : u ≠ x := hno _ List.mem_cons_self
        have hno_tl : ∀ h ∈ tl, h.2.1 ≠ x := fun h hh ↦ hno h (List.mem_cons_of_mem _ hh)
        rw [(hrec.2.2.2.2.2.2.2.2.2.1 x hx).2 hno_tl,
          arrSet_get_ne aux u x _ (by omega) hne_u]
    · intro x hx
      refine ⟨fun horx ↦ ?_, fun hnox ↦ ?_⟩
      · by_cases htl_hit : (x = r ∧ tl ≠ []) ∨ ∃ h ∈ tl, h.2.1 = x ∨ h.2.2 = x
        · obtain ⟨j', hj', h1, h2, h3⟩ := (hrec.2.2.2.2.2.2.2.2.2.2 x hx).1 htl_hit
          exact ⟨j' + 1, by omega, by rw [h1, hsz_f1]; omega, h2, h3⟩
        · have hkeep : (retriPass1M k r tl faces1 twins1 alive1 vf3 aux1).ret.2.2.2.1[x]! =
              vf3[x]! := (hrec.2.2.2.2.2.2.2.2.2.2 x hx).2 (by
            push Not at htl_hit
            exact ⟨fun ⟨h1, h2⟩ ↦ h2 (htl_hit.1 h1), htl_hit.2⟩)
          rw [hkeep]
          have hhd_hit : x = r ∨ u = x ∨ v = x := by
            rcases horx with ⟨rfl, _⟩ | ⟨h, hh, h1 | h2⟩
            · exact Or.inl rfl
            · rcases List.mem_cons.mp hh with rfl | htl'
              · exact Or.inr (Or.inl h1)
              · exact (htl_hit (Or.inr ⟨h, htl', Or.inl h1⟩)).elim
            · rcases List.mem_cons.mp hh with rfl | htl'
              · exact Or.inr (Or.inr h2)
              · exact (htl_hit (Or.inr ⟨h, htl', Or.inr h2⟩)).elim
          refine ⟨0, by omega, ?_⟩
          by_cases hxr : x = r
          · subst hxr
            rw [arrSet_get_self vf2 x _ (by omega)]
            exact ⟨by omega, hnf_e.2.2.2.2.2.2.2.2.2.2.2.1, hnf_e.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
          · rw [arrSet_get_ne vf2 r x _ (by omega) (Ne.symm hxr)]
            by_cases hxv : v = x
            · subst hxv
              dsimp only [vf2]; simp only [hx, ↓reduceIte]
              rw [arrSet_get_self vf1 v _ (by omega)]
              exact ⟨by omega, hnf_e.2.2.2.2.2.2.2.2.2.2.1, hnf_e.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
            · have hxu : u = x := by tauto
              subst hxu
              have hvf2_eq : vf2[u]! = vf1[u]! := by
                dsimp only [vf2]; split_ifs
                · exact arrSet_get_ne vf1 v u _ (by omega) hxv
                · rfl
              rw [hvf2_eq]; dsimp only [vf1]; simp only [hx, ↓reduceIte]
              rw [arrSet_get_self vf u _ (by omega)]
              exact ⟨by omega, hnf_e.2.2.2.2.2.2.2.2.2.1, hnf_e.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      · have hxr : x ≠ r := fun h ↦ hnox.1 ⟨h, List.cons_ne_nil _ _⟩
        have hxu : u ≠ x := (hnox.2 _ List.mem_cons_self).1
        have hxv : v ≠ x := (hnox.2 _ List.mem_cons_self).2
        have hno_tl : ¬(x = r ∧ tl ≠ []) ∧ ∀ h ∈ tl, h.2.1 ≠ x ∧ h.2.2 ≠ x :=
          ⟨fun ⟨h, _⟩ ↦ hxr h, fun h hh ↦ hnox.2 h (List.mem_cons_of_mem _ hh)⟩
        rw [(hrec.2.2.2.2.2.2.2.2.2.2 x hx).2 hno_tl,
          arrSet_get_ne vf2 r x _ (by omega) (Ne.symm hxr)]
        have h2 : vf2[x]! = vf1[x]! := by
          dsimp only [vf2]; split_ifs
          · exact arrSet_get_ne vf1 v x _ (by omega) hxv
          · rfl
        have h1 : vf1[x]! = vf[x]! := by
          dsimp only [vf1]; split_ifs
          · exact arrSet_get_ne vf u x _ (by omega) hxu
          · rfl
        rw [h2, h1]

private theorem retriPass2M_spec (k totalF base : ℕ) (aux : Array (Option (ℕ × ℕ)))
    (_haux_sz : aux.size = k + 1) :
    ∀ (rem : List ((ℕ × ℕ) × (ℕ × ℕ))) (nfId : ℕ) (twins : Array (ℕ × ℕ)),
      base ≤ nfId →
      nfId + rem.length ≤ totalF →
      twins.size = 3 * totalF →
      (rem.map (fun h ↦ h.2.2)).Nodup →
      (∀ h ∈ rem, h.2.1 ≤ k ∧ h.2.2 ≤ k ∧ ¬(h.2.1 = k ∧ h.2.2 = k) ∧
        ∃ p, aux[h.2.2]! = some p ∧ base ≤ p.1 ∧ p.1 < totalF ∧ p.2 < 3 ∧
          (∀ j (hj : j < rem.length),
            p ≠ (nfId + j, (newFaceSlots k rem[j].2.1 rem[j].2.2).2.1))) →
      (∀ i j (hi : i < rem.length) (hj : j < rem.length), i ≠ j →
        aux[rem[i].2.2]! ≠ aux[rem[j].2.2]!) →
      let res := retriPass2M k rem nfId twins aux
      res.time = rem.length ∧
      res.ret.size = 3 * totalF ∧
      (∀ j (hj : j < rem.length),
        let u := rem[j].2.1
        let v := rem[j].2.2
        let eTo := (newFaceSlots k u v).2.1
        ∃ nf2 eFrom2, aux[v]! = some (nf2, eFrom2) ∧
          res.ret[3 * (nfId + j) + eTo]! = (nf2, eFrom2) ∧
          res.ret[3 * nf2 + eFrom2]! = (nfId + j, eTo)) ∧
      (∀ f < totalF, ∀ e < 3,
        (∀ j (hj : j < rem.length),
          (f, e) ≠ (nfId + j, (newFaceSlots k rem[j].2.1 rem[j].2.2).2.1) ∧
          aux[rem[j].2.2]! ≠ some (f, e)) →
        res.ret[3 * f + e]! = twins[3 * f + e]!) := by
  intro rem; induction rem with
  | nil =>
    intro nfId twins _ _ hsz _ _ _
    simp only [retriPass2M, TimeM.time_pure, TimeM.ret_pure, List.length_nil]
    exact ⟨trivial, hsz, fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ _ _ _ _ ↦ trivial⟩
  | cons hd tl ih =>
    intro nfId twins hbn hbd hsz hnd_v hval haux_inj
    rcases hd with ⟨_, ⟨u, v⟩⟩
    have hhd := hval (_, (u, v)) List.mem_cons_self
    dsimp only at hhd
    have hnf_e := newFace_edges (r := 0) hhd.1 hhd.2.1 hhd.2.2.1
    obtain ⟨⟨nf2, eFrom2⟩, haux_v, hnf2_ge, hnf2_lt, he2_lt, hnf2_ne⟩ := hhd.2.2.2
    set eTo := (newFaceSlots k u v).2.1
    set twins1 := (twins.set! (3 * nfId + eTo) (nf2, eFrom2)).set! (3 * nf2 + eFrom2) (nfId, eTo)
    have hsz1 : twins1.size = 3 * totalF := by simp [twins1, hsz]
    have hval_tl : ∀ h ∈ tl, h.2.1 ≤ k ∧ h.2.2 ≤ k ∧ ¬(h.2.1 = k ∧ h.2.2 = k) ∧
        ∃ p, aux[h.2.2]! = some p ∧ base ≤ p.1 ∧ p.1 < totalF ∧ p.2 < 3 ∧
          (∀ j (hj : j < tl.length),
            p ≠ (nfId + 1 + j, (newFaceSlots k tl[j].2.1 tl[j].2.2).2.1)) := fun h hh ↦ by
      have hv := hval h (List.mem_cons_of_mem _ hh)
      obtain ⟨p, hp1, hp2, hp3, hp4, hp5⟩ := hv.2.2.2
      exact ⟨hv.1, hv.2.1, hv.2.2.1, p, hp1, hp2, hp3, hp4, fun j hj ↦ by
        have h1 := hp5 (j + 1) (by simp; omega)
        simpa [add_assoc, add_comm 1 j] using h1⟩
    have haux_inj_tl : ∀ i j (hi : i < tl.length) (hj : j < tl.length), i ≠ j →
        aux[tl[i].2.2]! ≠ aux[tl[j].2.2]! := fun i j hi hj hij ↦
      haux_inj (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
    have hrec := ih (nfId + 1) twins1 (by omega) (by simp at hbd; omega) hsz1
      (List.nodup_cons.mp hnd_v).2 hval_tl haux_inj_tl
    simp only [retriPass2M, haux_v, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick,
      List.length_cons]
    have hnf_lt : nfId < totalF := by simp only [List.length_cons] at hbd; omega
    have hne_self : 3 * nf2 + eFrom2 ≠ 3 * nfId + eTo := fun heq ↦ by
      have h0 := hnf2_ne 0 (by simp)
      simp only [add_zero, List.getElem_cons_zero] at h0
      exact h0 (Prod.ext (by have := hnf_e.2.1; omega) (by have := hnf_e.2.1; omega))
    have ht1_a : twins1[3 * nfId + eTo]! = (nf2, eFrom2) := by
      rw [arrSet_get_ne _ _ _ _ (by rw [arrSet_size, hsz]; have := hnf_e.2.1; omega) hne_self,
        arrSet_get_self _ _ _ (by rw [hsz]; have := hnf_e.2.1; omega)]
    have ht1_b : twins1[3 * nf2 + eFrom2]! = (nfId, eTo) :=
      arrSet_get_self _ _ _ (by rw [arrSet_size, hsz]; omega)
    refine ⟨by rw [hrec.1]; omega, hrec.2.1, fun j hj ↦ ?_, fun f hf e he havoid ↦ ?_⟩
    · cases j with
      | zero =>
        simp only [add_zero, List.getElem_cons_zero]
        refine ⟨nf2, eFrom2, haux_v, ?_, ?_⟩
        · have hkeep1 := hrec.2.2.2 nfId hnf_lt eTo hnf_e.2.1 (fun j' hj' ↦ by
            refine ⟨fun heq ↦ by have := congrArg Prod.fst heq; omega, fun hsome ↦ ?_⟩
            have hvt := hval tl[j'] (List.mem_cons_of_mem _ (List.getElem_mem hj'))
            obtain ⟨p, hp1, _, _, _, hp5⟩ := hvt.2.2.2
            rw [hsome] at hp1
            exact hp5 0 (by simp) (Option.some.inj hp1.symm))
          rw [hkeep1, ht1_a]
        · have hkeep2 := hrec.2.2.2 nf2 hnf2_lt eFrom2 he2_lt (fun j' hj' ↦ by
            refine ⟨fun heq ↦ ?_, fun hsome ↦ ?_⟩
            · exact hnf2_ne (j' + 1) (by simp; omega)
                (by simpa [add_assoc, add_comm 1 j'] using heq)
            · exact haux_inj 0 (j' + 1) (by simp) (by simp; omega) (by omega)
                (haux_v.trans hsome.symm))
          rw [hkeep2, ht1_b]
      | succ j' =>
        simp only [List.getElem_cons_succ]
        have hj' : j' < tl.length := by simp at hj; omega
        have h1 := hrec.2.2.1 j' hj'
        rwa [show nfId + (j' + 1) = nfId + 1 + j' by omega]
    · have hkeep := hrec.2.2.2 f hf e he (fun j' hj' ↦ by
        have h1 := havoid (j' + 1) (by simp; omega)
        simpa [add_assoc, add_comm 1 j'] using h1)
      rw [hkeep]
      have h0 := havoid 0 (by simp)
      simp only [add_zero, List.getElem_cons_zero] at h0
      have hne1 : 3 * nfId + eTo ≠ 3 * f + e := fun h ↦
        h0.1 (Prod.ext (by have := hnf_e.2.1; omega) (by have := hnf_e.2.1; omega))
      have hne2 : 3 * nf2 + eFrom2 ≠ 3 * f + e := fun h ↦
        h0.2 (by rw [haux_v]; exact congrArg some (Prod.ext (by omega) (by omega)))
      rw [arrSet_get_ne _ _ _ _ (by rw [arrSet_size, hsz]; omega) hne2,
        arrSet_get_ne _ _ _ _ (by rw [hsz]; omega) hne1]

private theorem insertSiteM_twins_valid {R : Array Point2D} {S : Finset ℕ} {st : SphereTri}
    (hV : SphereTriValid R S st) {r : ℕ}
    {C : Finset ℕ} (hC_comp : IsCavityComp R st r C)
    {hor : List ((ℕ × ℕ) × (ℕ × ℕ))}
    {alive1 : Array Bool} {faces1 : Array (ℕ × ℕ × ℕ)} {twins1 twins2 : Array (ℕ × ℕ)}
    {alive2 : Array Bool} {vf1 : Array (ℕ × ℕ)} {aux1 : Array (Option (ℕ × ℕ))}
    (hal1_iff : ∀ f < st.faces.size, alive1[f]! = true ↔ (f ∈ aliveFaceSet st ∧ f ∉ C))
    (hmem_hor : ∀ x, x ∈ hor ↔ ∃ f ∈ C, ∃ e < 3, (st.twins[3 * f + e]!).1 ∉ C ∧
      x = (st.twins[3 * f + e]!, triEdge st.faces[f]! e))
    (hH_bal : ∀ x, (∃ u, (u, x) ∈ cavityHorizon st C) ↔ (∃ v, (x, v) ∈ cavityHorizon st C))
    (hhor_prop : ∀ h ∈ hor,
      h.1.1 < st.faces.size ∧ st.alive[h.1.1]! = true ∧ h.1.1 ∉ C ∧ h.1.2 < 3 ∧
      triEdge st.faces[h.1.1]! h.1.2 = (h.2.2, h.2.1) ∧
      h.2 ∈ cavityHorizon st C ∧
      h.2.1 ≠ h.2.2 ∧ h.2.1 ≤ R.size ∧ h.2.2 ≤ R.size ∧
      ¬(h.2.1 = R.size ∧ h.2.2 = R.size) ∧
      ValidSphereFace R (insert r S) (newFace R.size r h.2.1 h.2.2))
    (hf1_sz : faces1.size = st.faces.size + hor.length)
    (hp1_old : ∀ i < st.faces.size, faces1[i]! = st.faces[i]! ∧ alive2[i]! = alive1[i]!)
    (hp1_new : ∀ j (hj : j < hor.length),
      faces1[st.faces.size + j]! = newFace R.size r hor[j].2.1 hor[j].2.2 ∧
      alive2[st.faces.size + j]! = true ∧
      twins1[3 * (st.faces.size + j) + (newFaceSlots R.size hor[j].2.1 hor[j].2.2).1]! = hor[j].1)
    (hp1_tw : ∀ f < st.faces.size, ∀ e < 3,
      (∀ j (hj : j < hor.length), hor[j].1 = (f, e) →
        twins1[3 * f + e]! =
          (st.faces.size + j, (newFaceSlots R.size hor[j].2.1 hor[j].2.2).1)) ∧
      ((∀ h ∈ hor, h.1 ≠ (f, e)) → twins1[3 * f + e]! = st.twins[3 * f + e]!))
    (hp1_aux : ∀ x < R.size + 1,
      ∀ j (hj : j < hor.length), hor[j].2.1 = x →
        aux1[x]! = some (st.faces.size + j, (newFaceSlots R.size hor[j].2.1 hor[j].2.2).2.2))
    (hex_next : ∀ h ∈ hor, ∃ j₂, ∃ hj₂ : j₂ < hor.length, hor[j₂].2.1 = h.2.2)
    (hp2_rad : ∀ j (hj : j < hor.length),
      let eTo := (newFaceSlots R.size hor[j].2.1 hor[j].2.2).2.1
      ∃ nf2 eFrom2, aux1[hor[j].2.2]! = some (nf2, eFrom2) ∧
        twins2[3 * (st.faces.size + j) + eTo]! = (nf2, eFrom2) ∧
        twins2[3 * nf2 + eFrom2]! = (st.faces.size + j, eTo))
    (hp2_keep : ∀ f < st.faces.size + hor.length, ∀ e < 3,
      (∀ j (hj : j < hor.length),
        (f, e) ≠ (st.faces.size + j, (newFaceSlots R.size hor[j].2.1 hor[j].2.2).2.1) ∧
        aux1[hor[j].2.2]! ≠ some (f, e)) →
      twins2[3 * f + e]! = twins1[3 * f + e]!)
    (halive'_iff : ∀ f, f ∈ aliveFaceSet
        ({ faces := faces1, twins := twins2, alive := alive2, vertFace := vf1 } : SphereTri) ↔
      (f ∈ aliveFaceSet st ∧ f ∉ C) ∨ (st.faces.size ≤ f ∧ f < st.faces.size + hor.length)) :
    let st' : SphereTri := { faces := faces1, twins := twins2, alive := alive2, vertFace := vf1 }
    ∀ f < st'.faces.size, st'.alive[f]! = true → ∀ e < 3,
      let tw := st'.twins[3 * f + e]!
      tw.1 < st'.faces.size ∧ st'.alive[tw.1]! = true ∧ tw.2 < 3 ∧
      st'.twins[3 * tw.1 + tw.2]! = (f, e) ∧
      triEdge st'.faces[tw.1]! tw.2 =
        ((triEdge st'.faces[f]! e).2, (triEdge st'.faces[f]! e).1) := by
  set base := st.faces.size
  set st' : SphereTri := { faces := faces1, twins := twins2, alive := alive2, vertFace := vf1 }
  dsimp only
  intro f hf hal e he
  have hfa' := (halive'_iff f).mp (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hf, hal⟩)
  have hp2_keep_old : ∀ g < base, ∀ eg < 3, twins2[3 * g + eg]! = twins1[3 * g + eg]! :=
    fun g hg eg heg ↦ hp2_keep g (by omega) eg heg (fun j hj ↦ by
      refine ⟨fun h ↦ by have := congrArg Prod.fst h; omega, fun hsome ↦ ?_⟩
      obtain ⟨j₂, hj₂, hj2u⟩ := hex_next hor[j] (List.getElem_mem hj)
      have ha := hp1_aux hor[j].2.2
        (by have := (hhor_prop _ (List.getElem_mem hj)).2.2.2.2.2.2.2.2.1; omega) j₂ hj₂ hj2u
      rw [ha] at hsome
      have := congrArg Prod.fst (Option.some.inj hsome); omega)
  have hp2_keep_out : ∀ j (hj : j < hor.length),
      let eOut := (newFaceSlots R.size hor[j].2.1 hor[j].2.2).1
      twins2[3 * (base + j) + eOut]! = twins1[3 * (base + j) + eOut]! := fun j hj ↦ by
    have hpj := hhor_prop hor[j] (List.getElem_mem hj)
    have hnej := newFace_edges (r := r) hpj.2.2.2.2.2.2.2.1 hpj.2.2.2.2.2.2.2.2.1
      hpj.2.2.2.2.2.2.2.2.2.1
    exact hp2_keep (base + j) (by omega) _ hnej.1 (fun i hi ↦ by
      refine ⟨fun h ↦ ?_, fun hsome ↦ ?_⟩
      · have hij : j = i := by have := congrArg Prod.fst h; omega
        subst hij; exact hnej.2.2.2.1 (congrArg Prod.snd h)
      · obtain ⟨i₂, hi₂, hi2u⟩ := hex_next hor[i] (List.getElem_mem hi)
        have ha := hp1_aux hor[i].2.2
          (by have := (hhor_prop _ (List.getElem_mem hi)).2.2.2.2.2.2.2.2.1; omega) i₂ hi₂ hi2u
        rw [ha] at hsome
        have hji2 : i₂ = j := by have := congrArg Prod.fst (Option.some.inj hsome); omega
        subst hji2; exact hnej.2.2.2.2.2.1 (congrArg Prod.snd (Option.some.inj hsome)))
  rcases hfa' with ⟨hfa, hfnotC⟩ | ⟨hge, hlt⟩
  · have hlt_old := Finset.mem_range.mp (Finset.mem_filter.mp hfa).1
    have hal_old := (Finset.mem_filter.mp hfa).2
    have htw_old := hV.2.2.2.2.2.2.2.2.1 f hlt_old hal_old e he
    set g := (st.twins[3 * f + e]!).1; set eg := (st.twins[3 * f + e]!).2
    by_cases hgC : g ∈ C
    · have hmem_h : ((f, e), triEdge st.faces[g]! eg) ∈ hor := by
        refine (hmem_hor _).mpr ⟨g, hgC, eg, htw_old.2.2.1, ?_, ?_⟩
        · have hb := htw_old.2.2.2.1; change st.twins[3 * g + eg]! = (f, e) at hb
          rw [hb]; exact hfnotC
        · have hb := htw_old.2.2.2.1; change st.twins[3 * g + eg]! = (f, e) at hb
          rw [hb]
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem_h
      have hjeq1 : hor[j].1 = (f, e) := congrArg Prod.fst hjeq
      have hjeq2 : hor[j].2 = triEdge st.faces[g]! eg := congrArg Prod.snd hjeq
      have hpj := hhor_prop hor[j] (List.getElem_mem hj)
      have hnej := newFace_edges (r := r) hpj.2.2.2.2.2.2.2.1 hpj.2.2.2.2.2.2.2.2.1
        hpj.2.2.2.2.2.2.2.2.2.1
      set eOut := (newFaceSlots R.size hor[j].2.1 hor[j].2.2).1
      have htw_val : twins2[3 * f + e]! = (base + j, eOut) := by
        rw [hp2_keep_old f hlt_old e he, (hp1_tw f hlt_old e he).1 j hj hjeq1]
      have hback_val : twins2[3 * (base + j) + eOut]! = (f, e) := by
        rw [hp2_keep_out j hj, (hp1_new j hj).2.2, hjeq1]
      change have tw := twins2[3 * f + e]!;
        tw.1 < faces1.size ∧ alive2[tw.1]! = true ∧ tw.2 < 3 ∧
        twins2[3 * tw.1 + tw.2]! = (f, e) ∧
        triEdge faces1[tw.1]! tw.2 = ((triEdge faces1[f]! e).2, (triEdge faces1[f]! e).1)
      rw [htw_val]
      refine ⟨by rw [hf1_sz]; omega, (hp1_new j hj).2.1, hnej.1, hback_val, ?_⟩
      rw [(hp1_new j hj).1, (hp1_old f hlt_old).1, hnej.2.2.2.2.2.2.1, hjeq2]
      exact htw_old.2.2.2.2
    · have hno_fe : ∀ h ∈ hor, h.1 ≠ (f, e) := fun h hh heq ↦ by
        obtain ⟨f0, hf0, e0, he0, _, rfl⟩ := (hmem_hor h).mp hh
        have htw0 := hV.2.2.2.2.2.2.2.2.1 f0 (Finset.mem_range.mp (Finset.mem_filter.mp
          (hC_comp.2.1 hf0)).1) (Finset.mem_filter.mp (hC_comp.2.1 hf0)).2 e0 he0
        dsimp only at heq
        have hb := htw0.2.2.2.1; rw [heq] at hb
        have hgf0 : g = f0 := congrArg Prod.fst hb
        exact hgC (hgf0 ▸ hf0)
      have hno_ge : ∀ h ∈ hor, h.1 ≠ (g, eg) := fun h hh heq ↦ by
        obtain ⟨f0, hf0, e0, he0, _, rfl⟩ := (hmem_hor h).mp hh
        have htw0 := hV.2.2.2.2.2.2.2.2.1 f0 (Finset.mem_range.mp (Finset.mem_filter.mp
          (hC_comp.2.1 hf0)).1) (Finset.mem_filter.mp (hC_comp.2.1 hf0)).2 e0 he0
        dsimp only at heq
        have hb := htw0.2.2.2.1; rw [heq] at hb
        have hgf := htw_old.2.2.2.1; change st.twins[3 * g + eg]! = (f, e) at hgf
        rw [hgf] at hb
        have hff0 : f = f0 := congrArg Prod.fst hb
        exact hfnotC (hff0 ▸ hf0)
      have htw_val : twins2[3 * f + e]! = (g, eg) := by
        rw [hp2_keep_old f hlt_old e he, (hp1_tw f hlt_old e he).2 hno_fe]
      have hback_val : twins2[3 * g + eg]! = (f, e) := by
        rw [hp2_keep_old g htw_old.1 eg htw_old.2.2.1,
          (hp1_tw g htw_old.1 eg htw_old.2.2.1).2 hno_ge]
        exact htw_old.2.2.2.1
      change have tw := twins2[3 * f + e]!;
        tw.1 < faces1.size ∧ alive2[tw.1]! = true ∧ tw.2 < 3 ∧
        twins2[3 * tw.1 + tw.2]! = (f, e) ∧
        triEdge faces1[tw.1]! tw.2 = ((triEdge faces1[f]! e).2, (triEdge faces1[f]! e).1)
      rw [htw_val]
      refine ⟨by rw [hf1_sz]; omega,
        by rw [(hp1_old g htw_old.1).2, hal1_iff g htw_old.1]
           exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htw_old.1, htw_old.2.1⟩, hgC⟩,
        htw_old.2.2.1, hback_val, ?_⟩
      rw [(hp1_old g htw_old.1).1, (hp1_old f hlt_old).1]
      exact htw_old.2.2.2.2
  · set j := f - base
    have hj : j < hor.length := by omega
    have hf_eq : base + j = f := by omega
    have hpj := hhor_prop hor[j] (List.getElem_mem hj)
    have hnej := newFace_edges (r := r) hpj.2.2.2.2.2.2.2.1 hpj.2.2.2.2.2.2.2.2.1
      hpj.2.2.2.2.2.2.2.2.2.1
    set esj := newFaceSlots R.size hor[j].2.1 hor[j].2.2
    have hfaces_j : faces1[f]! = newFace R.size r hor[j].2.1 hor[j].2.2 := by
      rw [← hf_eq]; exact (hp1_new j hj).1
    have he_cases : e = esj.1 ∨ e = esj.2.1 ∨ e = esj.2.2 := by
      have := hnej.1; have := hnej.2.1; have := hnej.2.2.1
      have := hnej.2.2.2.1; have := hnej.2.2.2.2.1; have := hnej.2.2.2.2.2.1; omega
    rcases he_cases with rfl | rfl | rfl
    · have htw_val : twins2[3 * f + esj.1]! = hor[j].1 := by
        rw [← hf_eq, hp2_keep_out j hj, (hp1_new j hj).2.2]
      have hback_val : twins2[3 * hor[j].1.1 + hor[j].1.2]! = (f, esj.1) := by
        rw [hp2_keep_old hor[j].1.1 hpj.1 hor[j].1.2 hpj.2.2.2.1,
          (hp1_tw hor[j].1.1 hpj.1 hor[j].1.2 hpj.2.2.2.1).1 j hj rfl, hf_eq]
      change have tw := twins2[3 * f + esj.1]!;
        tw.1 < faces1.size ∧ alive2[tw.1]! = true ∧ tw.2 < 3 ∧
        twins2[3 * tw.1 + tw.2]! = (f, esj.1) ∧
        triEdge faces1[tw.1]! tw.2 = ((triEdge faces1[f]! esj.1).2, (triEdge faces1[f]! esj.1).1)
      rw [htw_val]
      refine ⟨by rw [hf1_sz]; omega,
        by rw [(hp1_old hor[j].1.1 hpj.1).2, hal1_iff hor[j].1.1 hpj.1]
           exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpj.1, hpj.2.1⟩, hpj.2.2.1⟩,
        hpj.2.2.2.1, hback_val, ?_⟩
      rw [(hp1_old hor[j].1.1 hpj.1).1, hfaces_j, hnej.2.2.2.2.2.2.1]
      exact hpj.2.2.2.2.1
    · obtain ⟨j₂, hj₂, hj2u⟩ := hex_next hor[j] (List.getElem_mem hj)
      have hpj2 := hhor_prop hor[j₂] (List.getElem_mem hj₂)
      have hnej2 := newFace_edges (r := r) hpj2.2.2.2.2.2.2.2.1 hpj2.2.2.2.2.2.2.2.2.1
        hpj2.2.2.2.2.2.2.2.2.2.1
      obtain ⟨nf2, eFrom2, haux_v, ht_f, ht_b⟩ := hp2_rad j hj
      have haux_j2 := hp1_aux hor[j].2.2 (by have := hpj.2.2.2.2.2.2.2.2.1; omega) j₂ hj₂ hj2u
      rw [haux_j2] at haux_v
      rcases Prod.mk.inj (Option.some.inj haux_v.symm) with ⟨rfl, rfl⟩
      rw [hf_eq] at ht_f ht_b
      change have tw := twins2[3 * f + esj.2.1]!;
        tw.1 < faces1.size ∧ alive2[tw.1]! = true ∧ tw.2 < 3 ∧
        twins2[3 * tw.1 + tw.2]! = (f, esj.2.1) ∧
        triEdge faces1[tw.1]! tw.2 =
          ((triEdge faces1[f]! esj.2.1).2, (triEdge faces1[f]! esj.2.1).1)
      rw [ht_f]
      refine ⟨by rw [hf1_sz]; omega, (hp1_new j₂ hj₂).2.1, hnej2.2.2.1, ht_b, ?_⟩
      rw [(hp1_new j₂ hj₂).1, hfaces_j, hnej2.2.2.2.2.2.2.2.2.1, hnej.2.2.2.2.2.2.2.1, hj2u]
    · obtain ⟨w_prev, hwp⟩ := (hH_bal hor[j].2.1).mpr ⟨hor[j].2.2, hpj.2.2.2.2.2.1⟩
      simp only [cavityHorizon_eq, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at hwp
      obtain ⟨⟨fp, ep⟩, ⟨⟨hfpC, hep⟩, houtp⟩, htep⟩ := hwp
      have hmem_p := (hmem_hor (st.twins[3 * fp + ep]!, (w_prev, hor[j].2.1))).mpr
        ⟨fp, hfpC, ep, hep, houtp, Prod.ext rfl htep.symm⟩
      obtain ⟨jp, hjp, hjpeq⟩ := List.mem_iff_getElem.mp hmem_p
      have hjpv : hor[jp].2.2 = hor[j].2.1 := congrArg (fun z ↦ z.2.2) hjpeq
      have hpjp := hhor_prop hor[jp] (List.getElem_mem hjp)
      have hnejp := newFace_edges (r := r) hpjp.2.2.2.2.2.2.2.1 hpjp.2.2.2.2.2.2.2.2.1
        hpjp.2.2.2.2.2.2.2.2.2.1
      obtain ⟨nf2, eFrom2, haux_v, ht_f, ht_b⟩ := hp2_rad jp hjp
      have haux_j := hp1_aux hor[j].2.1 (by have := hpj.2.2.2.2.2.2.2.1; omega) j hj rfl
      rw [hjpv, haux_j] at haux_v
      rcases Prod.mk.inj (Option.some.inj haux_v.symm) with ⟨rfl, rfl⟩
      rw [hf_eq] at ht_f ht_b
      change have tw := twins2[3 * f + esj.2.2]!;
        tw.1 < faces1.size ∧ alive2[tw.1]! = true ∧ tw.2 < 3 ∧
        twins2[3 * tw.1 + tw.2]! = (f, esj.2.2) ∧
        triEdge faces1[tw.1]! tw.2 =
          ((triEdge faces1[f]! esj.2.2).2, (triEdge faces1[f]! esj.2.2).1)
      rw [ht_b]
      refine ⟨by change base + jp < faces1.size; rw [hf1_sz]; omega,
        (hp1_new jp hjp).2.1, hnejp.2.1, ht_f, ?_⟩
      rw [(hp1_new jp hjp).1, hfaces_j, hnejp.2.2.2.2.2.2.2.1, hnej.2.2.2.2.2.2.2.2.1, hjpv]

private theorem insertSiteM_dual_conn {R : Array Point2D} {S : Finset ℕ} {st : SphereTri}
    (hV : SphereTriValid R S st) {r fSeed : ℕ}
    {C : Finset ℕ} (hC_comp : IsCavityComp R st r C) (hfSeed_C : fSeed ∈ C)
    {hor : List ((ℕ × ℕ) × (ℕ × ℕ))} (hhor_ne : hor ≠ [])
    {alive1 : Array Bool} {faces1 : Array (ℕ × ℕ × ℕ)} {twins1 twins2 : Array (ℕ × ℕ)}
    {alive2 : Array Bool} {vf1 : Array (ℕ × ℕ)} {aux1 : Array (Option (ℕ × ℕ))}
    (hal1_iff : ∀ f < st.faces.size, alive1[f]! = true ↔ (f ∈ aliveFaceSet st ∧ f ∉ C))
    (hnd_snd : (hor.map Prod.snd).Nodup)
    (hmem_hor : ∀ x, x ∈ hor ↔ ∃ f ∈ C, ∃ e < 3, (st.twins[3 * f + e]!).1 ∉ C ∧
      x = (st.twins[3 * f + e]!, triEdge st.faces[f]! e))
    (hH_conn : ∀ u₁ v₁ u₂ v₂, (u₁, v₁) ∈ cavityHorizon st C → (u₂, v₂) ∈ cavityHorizon st C →
      Relation.ReflTransGen
        (fun a b : ℕ × ℕ ↦ a ∈ cavityHorizon st C ∧ b ∈ cavityHorizon st C ∧ a.2 = b.1)
        (u₁, v₁) (u₂, v₂))
    (hhor_prop : ∀ h ∈ hor,
      h.1.1 < st.faces.size ∧ st.alive[h.1.1]! = true ∧ h.1.1 ∉ C ∧ h.1.2 < 3 ∧
      triEdge st.faces[h.1.1]! h.1.2 = (h.2.2, h.2.1) ∧
      h.2 ∈ cavityHorizon st C ∧
      h.2.1 ≠ h.2.2 ∧ h.2.1 ≤ R.size ∧ h.2.2 ≤ R.size ∧
      ¬(h.2.1 = R.size ∧ h.2.2 = R.size) ∧
      ValidSphereFace R (insert r S) (newFace R.size r h.2.1 h.2.2))
    (hf1_sz : faces1.size = st.faces.size + hor.length)
    (hp1_old : ∀ i < st.faces.size, faces1[i]! = st.faces[i]! ∧ alive2[i]! = alive1[i]!)
    (hp1_new : ∀ j (hj : j < hor.length),
      faces1[st.faces.size + j]! = newFace R.size r hor[j].2.1 hor[j].2.2 ∧
      alive2[st.faces.size + j]! = true ∧
      twins1[3 * (st.faces.size + j) + (newFaceSlots R.size hor[j].2.1 hor[j].2.2).1]! = hor[j].1)
    (hp1_tw : ∀ f < st.faces.size, ∀ e < 3,
      (∀ j (hj : j < hor.length), hor[j].1 = (f, e) →
        twins1[3 * f + e]! =
          (st.faces.size + j, (newFaceSlots R.size hor[j].2.1 hor[j].2.2).1)) ∧
      ((∀ h ∈ hor, h.1 ≠ (f, e)) → twins1[3 * f + e]! = st.twins[3 * f + e]!))
    (hp1_aux : ∀ x < R.size + 1,
      ∀ j (hj : j < hor.length), hor[j].2.1 = x →
        aux1[x]! = some (st.faces.size + j, (newFaceSlots R.size hor[j].2.1 hor[j].2.2).2.2))
    (hex_next : ∀ h ∈ hor, ∃ j₂, ∃ hj₂ : j₂ < hor.length, hor[j₂].2.1 = h.2.2)
    (hp2_rad : ∀ j (hj : j < hor.length),
      let eTo := (newFaceSlots R.size hor[j].2.1 hor[j].2.2).2.1
      ∃ nf2 eFrom2, aux1[hor[j].2.2]! = some (nf2, eFrom2) ∧
        twins2[3 * (st.faces.size + j) + eTo]! = (nf2, eFrom2) ∧
        twins2[3 * nf2 + eFrom2]! = (st.faces.size + j, eTo))
    (hp2_keep : ∀ f < st.faces.size + hor.length, ∀ e < 3,
      (∀ j (hj : j < hor.length),
        (f, e) ≠ (st.faces.size + j, (newFaceSlots R.size hor[j].2.1 hor[j].2.2).2.1) ∧
        aux1[hor[j].2.2]! ≠ some (f, e)) →
      twins2[3 * f + e]! = twins1[3 * f + e]!)
    (halive'_iff : ∀ f, f ∈ aliveFaceSet
        ({ faces := faces1, twins := twins2, alive := alive2, vertFace := vf1 } : SphereTri) ↔
      (f ∈ aliveFaceSet st ∧ f ∉ C) ∨ (st.faces.size ≤ f ∧ f < st.faces.size + hor.length)) :
    DualConnected { faces := faces1, twins := twins2, alive := alive2, vertFace := vf1 } := by
  set base := st.faces.size
  set st' : SphereTri := { faces := faces1, twins := twins2, alive := alive2, vertFace := vf1 }
  have hnew_adj : ∀ i j (hi : i < hor.length) (hj : j < hor.length),
      hor[i].2.2 = hor[j].2.1 → TwinAdj st' (base + i) (base + j) := by
    intro i j hi hj hlink
    have hpi := hhor_prop hor[i] (List.getElem_mem hi)
    have hnei := newFace_edges (r := r) hpi.2.2.2.2.2.2.2.1 hpi.2.2.2.2.2.2.2.2.1
      hpi.2.2.2.2.2.2.2.2.2.1
    obtain ⟨nf2, eFrom2, haux_v, ht_f, _⟩ := hp2_rad i hi
    have haux_j := hp1_aux hor[j].2.1
      (by have := (hhor_prop _ (List.getElem_mem hj)).2.2.2.2.2.2.2.1; omega) j hj rfl
    rw [hlink, haux_j] at haux_v
    have hnf2 : nf2 = base + j := congrArg Prod.fst (Option.some.inj haux_v.symm)
    refine ⟨by change base + i < faces1.size; rw [hf1_sz]; omega,
      (hp1_new i hi).2.1,
      by change base + j < faces1.size; rw [hf1_sz]; omega,
      (hp1_new j hj).2.1,
      (newFaceSlots R.size hor[i].2.1 hor[i].2.2).2.1, hnei.2.1, ?_⟩
    change (twins2[3 * (base + i) + (newFaceSlots R.size hor[i].2.1 hor[i].2.2).2.1]!).1 = base + j
    rw [ht_f, hnf2]
  have hnew_conn : ∀ i j (hi : i < hor.length) (hj : j < hor.length),
      Relation.ReflTransGen (TwinAdj st') (base + i) (base + j) := by
    intro i j hi hj
    have hpath := hH_conn hor[i].2.1 hor[i].2.2 hor[j].2.1 hor[j].2.2
      (hhor_prop _ (List.getElem_mem hi)).2.2.2.2.2.1
      (hhor_prop _ (List.getElem_mem hj)).2.2.2.2.2.1
    have hrec : ∀ a b : ℕ × ℕ,
        Relation.ReflTransGen
          (fun x y : ℕ × ℕ ↦ x ∈ cavityHorizon st C ∧ y ∈ cavityHorizon st C ∧ x.2 = y.1)
          a b →
        ∀ (ia : ℕ) (hia : ia < hor.length), hor[ia].2 = a →
        ∀ (ib : ℕ) (hib : ib < hor.length), hor[ib].2 = b →
        Relation.ReflTransGen (TwinAdj st') (base + ia) (base + ib) := by
      intro a b hp
      induction hp with
      | refl =>
        intro ia hia ha ib hib hb
        have heq : ia = ib :=
          (@List.Nodup.getElem_inj_iff _ (hor.map Prod.snd) hnd_snd ia
            (by simp only [List.length_map]; exact hia) ib
            (by simp only [List.length_map]; exact hib)).mp
            (by simp only [List.getElem_map]; exact ha.trans hb.symm)
        rw [heq]
      | @tail b c _ hstep ih =>
        intro ia hia ha ic hic hc
        have hmb : b ∈ hor.map Prod.snd := by
          have h1 := hstep.1
          simp only [cavityHorizon_eq, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
            Finset.mem_range] at h1
          obtain ⟨⟨f0, e0⟩, ⟨⟨hf0, he0⟩, ho0⟩, hte0⟩ := h1
          exact List.mem_map.mpr ⟨_, (hmem_hor _).mpr ⟨f0, hf0, e0, he0, ho0, rfl⟩, hte0⟩
        obtain ⟨ib, hib, hbeq⟩ := List.mem_iff_getElem.mp hmb
        have hib' : ib < hor.length := by simpa using hib
        have hb' : hor[ib].2 = b := by simpa using hbeq
        exact (ih ia hia ha ib hib' hb').tail
          (hnew_adj ib ic hib' hic (hb'.symm ▸ hc.symm ▸ hstep.2.2))
    exact hrec _ _ hpath i hi rfl j hj rfl
  have hhor_pos : 0 < hor.length := List.length_pos_iff.mpr hhor_ne
  have hnew_to_old : ∀ j (hj : j < hor.length),
      TwinAdj st' (base + j) hor[j].1.1 ∧ TwinAdj st' hor[j].1.1 (base + j) := by
    intro j hj
    have hpj := hhor_prop hor[j] (List.getElem_mem hj)
    have hnej := newFace_edges (r := r) hpj.2.2.2.2.2.2.2.1 hpj.2.2.2.2.2.2.2.2.1
      hpj.2.2.2.2.2.2.2.2.2.1
    have hp2_o : twins2[3 * (base + j) + (newFaceSlots R.size hor[j].2.1 hor[j].2.2).1]! =
        hor[j].1 := by
      have hkeep := hp2_keep (base + j) (by omega) _ hnej.1 (fun i hi ↦ by
        refine ⟨fun h ↦ ?_, fun hsome ↦ ?_⟩
        · have hij : j = i := by have := congrArg Prod.fst h; omega
          subst hij; exact hnej.2.2.2.1 (congrArg Prod.snd h)
        · obtain ⟨i₂, hi₂, hi2u⟩ := hex_next hor[i] (List.getElem_mem hi)
          have ha := hp1_aux hor[i].2.2
            (by have := (hhor_prop _ (List.getElem_mem hi)).2.2.2.2.2.2.2.2.1; omega) i₂ hi₂ hi2u
          rw [ha] at hsome
          have hji2 : i₂ = j := by have := congrArg Prod.fst (Option.some.inj hsome); omega
          subst hji2; exact hnej.2.2.2.2.2.1 (congrArg Prod.snd (Option.some.inj hsome)))
      rw [hkeep, (hp1_new j hj).2.2]
    have hp2_b : twins2[3 * hor[j].1.1 + hor[j].1.2]! =
        (base + j, (newFaceSlots R.size hor[j].2.1 hor[j].2.2).1) := by
      have hkeep := hp2_keep hor[j].1.1 (by omega) hor[j].1.2 hpj.2.2.2.1 (fun i hi ↦ by
        refine ⟨fun h ↦ by have := congrArg Prod.fst h; omega, fun hsome ↦ ?_⟩
        obtain ⟨i₂, hi₂, hi2u⟩ := hex_next hor[i] (List.getElem_mem hi)
        have ha := hp1_aux hor[i].2.2
          (by have := (hhor_prop _ (List.getElem_mem hi)).2.2.2.2.2.2.2.2.1; omega) i₂ hi₂ hi2u
        rw [ha] at hsome
        have := congrArg Prod.fst (Option.some.inj hsome); omega)
      rw [hkeep, (hp1_tw hor[j].1.1 hpj.1 hor[j].1.2 hpj.2.2.2.1).1 j hj rfl]
    have hal_old' : alive2[hor[j].1.1]! = true := by
      rw [(hp1_old hor[j].1.1 hpj.1).2, hal1_iff hor[j].1.1 hpj.1]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpj.1, hpj.2.1⟩, hpj.2.2.1⟩
    exact ⟨⟨by change base + j < faces1.size; rw [hf1_sz]; omega,
        (hp1_new j hj).2.1,
        by change hor[j].1.1 < faces1.size; rw [hf1_sz]; omega, hal_old',
        _, hnej.1, by change (twins2[3 * (base + j) + _]!).1 = _; rw [hp2_o]⟩,
      ⟨by change hor[j].1.1 < faces1.size; rw [hf1_sz]; omega, hal_old',
        by change base + j < faces1.size; rw [hf1_sz]; omega,
        (hp1_new j hj).2.1,
        hor[j].1.2, hpj.2.2.2.1, by change (twins2[3 * hor[j].1.1 + _]!).1 = _; rw [hp2_b]⟩⟩
  have hold_step : ∀ a b, TwinAdj st a b → a ∉ C → b ∉ C →
      TwinAdj st' a b ∧ TwinAdj st' b a := by
    intro a b ⟨ha_lt, ha_al, hb_lt, hb_al, ea, hea, htw_ab⟩ ha_nC hb_nC
    have htw_a := hV.2.2.2.2.2.2.2.2.1 a ha_lt ha_al ea hea
    have hno_a : ∀ h ∈ hor, h.1 ≠ (a, ea) := fun h hh heq ↦ by
      obtain ⟨f0, hf0, e0, he0, _, rfl⟩ := (hmem_hor h).mp hh
      have htw0 := hV.2.2.2.2.2.2.2.2.1 f0 (Finset.mem_range.mp (Finset.mem_filter.mp
        (hC_comp.2.1 hf0)).1) (Finset.mem_filter.mp (hC_comp.2.1 hf0)).2 e0 he0
      dsimp only at heq
      have hb0 := htw0.2.2.2.1; rw [heq] at hb0
      exact hb_nC (htw_ab ▸ (congrArg Prod.fst hb0 ▸ hf0))
    set eb := (st.twins[3 * a + ea]!).2
    have hno_b : ∀ h ∈ hor, h.1 ≠ (b, eb) := fun h hh heq ↦ by
      obtain ⟨f0, hf0, e0, he0, _, rfl⟩ := (hmem_hor h).mp hh
      have htw0 := hV.2.2.2.2.2.2.2.2.1 f0 (Finset.mem_range.mp (Finset.mem_filter.mp
        (hC_comp.2.1 hf0)).1) (Finset.mem_filter.mp (hC_comp.2.1 hf0)).2 e0 he0
      dsimp only at heq
      have hb0 := htw0.2.2.2.1; rw [heq] at hb0
      have hba := htw_a.2.2.2.1; rw [htw_ab] at hba
      change st.twins[3 * b + eb]! = (a, ea) at hba
      rw [hba] at hb0
      have haf0 : a = f0 := congrArg Prod.fst hb0
      exact ha_nC (haf0 ▸ hf0)
    have hkeep : ∀ g < base, ∀ eg < 3, twins2[3 * g + eg]! = twins1[3 * g + eg]! :=
      fun g hg eg heg ↦ hp2_keep g (by omega) eg heg (fun j hj ↦ by
        refine ⟨fun h ↦ by have := congrArg Prod.fst h; omega, fun hsome ↦ ?_⟩
        obtain ⟨j₂, hj₂, hj2u⟩ := hex_next hor[j] (List.getElem_mem hj)
        have ha := hp1_aux hor[j].2.2
          (by have := (hhor_prop _ (List.getElem_mem hj)).2.2.2.2.2.2.2.2.1; omega) j₂ hj₂ hj2u
        rw [ha] at hsome
        have := congrArg Prod.fst (Option.some.inj hsome); omega)
    have hal_a' : alive2[a]! = true := by
      rw [(hp1_old a ha_lt).2, hal1_iff a ha_lt]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, ha_al⟩, ha_nC⟩
    have hal_b' : alive2[b]! = true := by
      rw [(hp1_old b hb_lt).2, hal1_iff b hb_lt]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb_lt, hb_al⟩, hb_nC⟩
    refine ⟨⟨by change a < faces1.size; rw [hf1_sz]; omega, hal_a',
        by change b < faces1.size; rw [hf1_sz]; omega, hal_b', ea, hea,
        by change (twins2[3 * a + ea]!).1 = b
           rw [hkeep a ha_lt ea hea, (hp1_tw a ha_lt ea hea).2 hno_a]; exact htw_ab⟩,
      ⟨by change b < faces1.size; rw [hf1_sz]; omega, hal_b',
        by change a < faces1.size; rw [hf1_sz]; omega, hal_a', eb, htw_a.2.2.1,
        by change (twins2[3 * b + eb]!).1 = a
           rw [hkeep b hb_lt eb htw_a.2.2.1, (hp1_tw b hb_lt eb htw_a.2.2.1).2 hno_b]
           have hba := htw_a.2.2.2.1; rw [htw_ab] at hba
           exact congrArg Prod.fst hba⟩⟩
  have hfs_a := hC_comp.2.1 hfSeed_C
  have hfs_lt := Finset.mem_range.mp (Finset.mem_filter.mp hfs_a).1
  have hfs_al := (Finset.mem_filter.mp hfs_a).2
  have hconn_to_base0 : ∀ f ∈ aliveFaceSet st',
      Relation.ReflTransGen (TwinAdj st') f (base + 0) ∧
      Relation.ReflTransGen (TwinAdj st') (base + 0) f := by
    intro f hf
    rcases (halive'_iff f).mp hf with ⟨hfa, hfnotC⟩ | ⟨hge, hlt⟩
    · have hf_lt := Finset.mem_range.mp (Finset.mem_filter.mp hfa).1
      have hf_al := (Finset.mem_filter.mp hfa).2
      have hpath := hV.2.2.2.2.2.2.2.2.2.2 f hf_lt hf_al fSeed hfs_lt hfs_al
      have hind : ∀ a b, Relation.ReflTransGen (TwinAdj st) a b →
          a ∉ C → b ∈ C →
          Relation.ReflTransGen (TwinAdj st') a (base + 0) ∧
          Relation.ReflTransGen (TwinAdj st') (base + 0) a := by
        intro a b hp
        induction hp using Relation.ReflTransGen.head_induction_on with
        | refl => intro ha hb; exact (ha hb).elim
        | @head a c hstep _ ih =>
          intro ha_nC hbC
          by_cases hcC : c ∈ C
          · obtain ⟨ha_lt, ha_al, hc_lt, hc_al, ea, hea, htw_ac⟩ := hstep
            have htw_a := hV.2.2.2.2.2.2.2.2.1 a ha_lt ha_al ea hea
            set ec := (st.twins[3 * a + ea]!).2
            have hmem_h : ((a, ea), triEdge st.faces[c]! ec) ∈ hor := by
              refine (hmem_hor _).mpr ⟨c, hcC, ec, htw_a.2.2.1, ?_, ?_⟩
              · have hba := htw_a.2.2.2.1; rw [htw_ac] at hba
                change (st.twins[3 * c + ec]!).1 ∉ C; rw [hba]; exact ha_nC
              · have hba := htw_a.2.2.2.1; rw [htw_ac] at hba
                change ((a, ea), _) = (st.twins[3 * c + ec]!, _); rw [hba]
            obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem_h
            have hja : hor[j].1.1 = a := congrArg (fun z ↦ z.1.1) hjeq
            have hadj := hnew_to_old j hj
            rw [hja] at hadj
            exact ⟨(Relation.ReflTransGen.single hadj.2).trans (hnew_conn j 0 hj hhor_pos),
              (hnew_conn 0 j hhor_pos hj).trans (Relation.ReflTransGen.single hadj.1)⟩
          · obtain ⟨h1, h2⟩ := hold_step a c hstep ha_nC hcC
            obtain ⟨hc1, hc2⟩ := ih hcC hbC
            exact ⟨(Relation.ReflTransGen.single h1).trans hc1,
              hc2.trans (Relation.ReflTransGen.single h2)⟩
      exact hind f fSeed hpath hfnotC hfSeed_C
    · have hfb : base + (f - base) = f := by omega
      exact ⟨hfb ▸ hnew_conn (f - base) 0 (by omega) hhor_pos,
        hfb ▸ hnew_conn 0 (f - base) hhor_pos (by omega)⟩
  intro f₁ hf₁ hal₁ f₂ hf₂ hal₂
  exact (hconn_to_base0 f₁ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hf₁, hal₁⟩)).1.trans
    (hconn_to_base0 f₂ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hf₂, hal₂⟩)).2

private theorem triCycEq_newFace_eq {k r a₁ b₁ a₂ b₂ : ℕ}
    (ha1 : a₁ ≤ k) (hb1 : b₁ ≤ k) (hn1 : ¬(a₁ = k ∧ b₁ = k))
    (ha2 : a₂ ≤ k) (hb2 : b₂ ≤ k) (hn2 : ¬(a₂ = k ∧ b₂ = k))
    (h1r : a₁ ≠ r) (h2r : b₁ ≠ r)
    (hcyc : triCycEq (newFace k r a₁ b₁) (newFace k r a₂ b₂)) : (a₁, b₁) = (a₂, b₂) := by
  have hform : ∀ u v : ℕ, u ≤ k → v ≤ k → ¬(u = k ∧ v = k) →
      newFace k r u v = (u, v, r) ∨ newFace k r u v = (r, u, v) ∨
      newFace k r u v = (v, r, u) := fun u v hu hv hnot ↦ by
    simp only [newFace_eq]; split_ifs with h1 h2
    · exact Or.inl rfl
    · subst h2; exact Or.inr (Or.inl rfl)
    · have : u = k := by omega
      subst this; exact Or.inr (Or.inr rfl)
  have ht1 := hform a₁ b₁ ha1 hb1 hn1
  have ht2 := hform a₂ b₂ ha2 hb2 hn2
  rcases ht1 with h1 | h1 | h1 <;> rcases ht2 with h2 | h2 | h2 <;>
  rw [h1, h2] at hcyc <;> rcases hcyc with hc | hc | hc <;>
  simp only [Prod.mk.injEq] at hc <;>
  first | exact Prod.ext hc.1 hc.2.1 | exact Prod.ext hc.2.1 hc.2.2 | exact Prod.ext hc.2.2 hc.1 |
    exact (h1r hc.1).elim | exact (h1r hc.2.1).elim | exact (h1r hc.2.2).elim |
    exact (h2r hc.1).elim | exact (h2r hc.2.1).elim | exact (h2r hc.2.2).elim

private theorem insertSiteM_faces_valid {R : Array Point2D} {S : Finset ℕ} {st : SphereTri}
    (hV : SphereTriValid R S st) {r : ℕ} (hr : r < R.size)
    {C : Finset ℕ} (hC_eq : C =
      @Finset.filter ℕ (fun f ↦ faceConflicts R st.faces[f]! r) (Classical.decPred _)
        (aliveFaceSet st))
    {hor : List ((ℕ × ℕ) × (ℕ × ℕ))}
    {faces1 : Array (ℕ × ℕ × ℕ)} {twins2 : Array (ℕ × ℕ)}
    {alive2 : Array Bool} {vf1 : Array (ℕ × ℕ)}
    (hhor_prop : ∀ h ∈ hor,
      h.1.1 < st.faces.size ∧ st.alive[h.1.1]! = true ∧ h.1.1 ∉ C ∧ h.1.2 < 3 ∧
      triEdge st.faces[h.1.1]! h.1.2 = (h.2.2, h.2.1) ∧
      h.2 ∈ cavityHorizon st C ∧
      h.2.1 ≠ h.2.2 ∧ h.2.1 ≤ R.size ∧ h.2.2 ≤ R.size ∧
      ¬(h.2.1 = R.size ∧ h.2.2 = R.size) ∧
      ValidSphereFace R (insert r S) (newFace R.size r h.2.1 h.2.2))
    (hp1_old : ∀ i < st.faces.size, faces1[i]! = st.faces[i]!)
    (hp1_new : ∀ j (hj : j < hor.length),
      faces1[st.faces.size + j]! = newFace R.size r hor[j].2.1 hor[j].2.2)
    (halive'_iff : ∀ f, f ∈ aliveFaceSet
        ({ faces := faces1, twins := twins2, alive := alive2, vertFace := vf1 } : SphereTri) ↔
      (f ∈ aliveFaceSet st ∧ f ∉ C) ∨ (st.faces.size ≤ f ∧ f < st.faces.size + hor.length)) :
    let st' : SphereTri := { faces := faces1, twins := twins2, alive := alive2, vertFace := vf1 }
    ∀ f < st'.faces.size, st'.alive[f]! = true →
      ValidSphereFace R (insert r S) st'.faces[f]! := by
  classical
  set base := st.faces.size
  set st' : SphereTri := { faces := faces1, twins := twins2, alive := alive2, vertFace := vf1 }
  obtain ⟨ε₁, _, _, _, _, _, h2D, _⟩ :=
    exists_eps_realizing_lex R (fun i j hi hj hne ↦ maximalChain_x_inj hV.1 hi hj hne) one_pos
  dsimp only
  intro f hf hal
  have hfa' : f ∈ aliveFaceSet st' := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hf, hal⟩
  rcases (halive'_iff f).mp hfa' with ⟨hfa, hfnotC⟩ | ⟨hge, hlt⟩
  · have hlt_old := Finset.mem_range.mp (Finset.mem_filter.mp hfa).1
    have hal_old := (Finset.mem_filter.mp hfa).2
    have hnc : ¬faceConflicts R st.faces[f]! r := fun hcf ↦
      hfnotC (hC_eq ▸ Finset.mem_filter.mpr ⟨hfa, hcf⟩)
    have hfeq : st'.faces[f]! = st.faces[f]! := hp1_old f hlt_old
    rw [hfeq]
    have hsp := hV.2.2.2.2.2.2.1 f hlt_old hal_old
    refine ⟨hsp.1, hsp.2.1, hsp.2.2.1, ?_⟩
    rcases hsp.2.2.2 with hfin | hinf
    · left
      refine ⟨Finset.mem_insert_of_mem hfin.1, Finset.mem_insert_of_mem hfin.2.1,
        Finset.mem_insert_of_mem hfin.2.2.1, hfin.2.2.2.1, fun m hm h1 h2 h3 ↦ ?_⟩
      rcases Finset.mem_insert.mp hm with rfl | hmS
      · have hlt3 : st.faces[f]!.2.2 < R.size := hV.2.2.1 _ hfin.2.2.1
        simp only [faceConflicts_iff, show st.faces[f]!.2.2 ≠ R.size by omega, ↓reduceIte,
          not_not] at hnc
        exact hnc
      · exact hfin.2.2.2.2 m hmS h1 h2 h3
    · right
      refine ⟨Finset.mem_insert_of_mem hinf.1, Finset.mem_insert_of_mem hinf.2.1, hinf.2.2.1,
        fun m hm h1 h2 ↦ ?_⟩
      rcases Finset.mem_insert.mp hm with rfl | hmS
      · simp only [faceConflicts_iff, hinf.2.2.1, ↓reduceIte] at hnc
        have h2a := h2D _ _ _ (hV.2.2.1 _ hinf.1) (hV.2.2.1 _ hinf.2.1) hr hsp.1 h2.symm h1
        have h2b := h2D _ _ _ (hV.2.2.1 _ hinf.2.1) (hV.2.2.1 _ hinf.1) hr hsp.1.symm h1.symm h2
        have hlt0 : cross2D (dual2DEps ε₁ R[st.faces[f]!.1]!)
            (dual2DEps ε₁ R[st.faces[f]!.2.1]!) (dual2DEps ε₁ R[m]!) < 0 :=
          lt_of_le_of_ne (by by_contra hgt; push Not at hgt; exact hnc (h2a.2.mp hgt)) h2a.1
        have hanti : cross2D (dual2DEps ε₁ R[st.faces[f]!.2.1]!)
            (dual2DEps ε₁ R[st.faces[f]!.1]!) (dual2DEps ε₁ R[m]!) =
            -cross2D (dual2DEps ε₁ R[st.faces[f]!.1]!)
              (dual2DEps ε₁ R[st.faces[f]!.2.1]!) (dual2DEps ε₁ R[m]!) := by
          simp only [cross2D_eq]; ring
        exact h2b.2.mp (by linarith)
      · exact hinf.2.2.2 m hmS h1 h2
  · have hfeq := hp1_new (f - base) (by omega)
    rw [show base + (f - base) = f by omega] at hfeq
    change ValidSphereFace R (insert r S) faces1[f]!
    rw [hfeq]
    exact (hhor_prop hor[f - base] (List.getElem_mem (by omega))).2.2.2.2.2.2.2.2.2.2

private theorem insertSiteM_nodup_faces {R : Array Point2D} {S : Finset ℕ} {st : SphereTri}
    (hV : SphereTriValid R S st) {r : ℕ} (hr : r < R.size) (hrS : r ∉ S)
    {C : Finset ℕ} (hC_comp : IsCavityComp R st r C)
    {hor : List ((ℕ × ℕ) × (ℕ × ℕ))} (hnd_snd : (hor.map Prod.snd).Nodup)
    {faces1 : Array (ℕ × ℕ × ℕ)} {twins2 : Array (ℕ × ℕ)}
    {alive2 : Array Bool} {vf1 : Array (ℕ × ℕ)}
    (hhor_prop : ∀ h ∈ hor,
      h.1.1 < st.faces.size ∧ st.alive[h.1.1]! = true ∧ h.1.1 ∉ C ∧ h.1.2 < 3 ∧
      triEdge st.faces[h.1.1]! h.1.2 = (h.2.2, h.2.1) ∧
      h.2 ∈ cavityHorizon st C ∧
      h.2.1 ≠ h.2.2 ∧ h.2.1 ≤ R.size ∧ h.2.2 ≤ R.size ∧
      ¬(h.2.1 = R.size ∧ h.2.2 = R.size) ∧
      ValidSphereFace R (insert r S) (newFace R.size r h.2.1 h.2.2))
    (hp1_old : ∀ i < st.faces.size, faces1[i]! = st.faces[i]!)
    (hp1_new : ∀ j (hj : j < hor.length),
      faces1[st.faces.size + j]! = newFace R.size r hor[j].2.1 hor[j].2.2)
    (halive'_iff : ∀ f, f ∈ aliveFaceSet
        ({ faces := faces1, twins := twins2, alive := alive2, vertFace := vf1 } : SphereTri) ↔
      (f ∈ aliveFaceSet st ∧ f ∉ C) ∨ (st.faces.size ≤ f ∧ f < st.faces.size + hor.length))
    (hr_star_eq : vertStarSet
        ({ faces := faces1, twins := twins2, alive := alive2, vertFace := vf1 } : SphereTri) r =
      Finset.Ico st.faces.size (st.faces.size + hor.length)) :
    let st' : SphereTri := { faces := faces1, twins := twins2, alive := alive2, vertFace := vf1 }
    ∀ f₁ < st'.faces.size, ∀ f₂ < st'.faces.size,
      st'.alive[f₁]! = true → st'.alive[f₂]! = true → f₁ ≠ f₂ →
      ¬triCycEq st'.faces[f₁]! st'.faces[f₂]! := by
  classical
  set base := st.faces.size
  set st' : SphereTri := { faces := faces1, twins := twins2, alive := alive2, vertFace := vf1 }
  dsimp only
  intro f₁ hf₁ f₂ hf₂ hal₁ hal₂ hne hcyc
  have ha1 := (halive'_iff f₁).mp (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hf₁, hal₁⟩)
  have ha2 := (halive'_iff f₂).mp (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hf₂, hal₂⟩)
  rcases ha1 with ⟨h1, _⟩ | ⟨hge1, hlt1⟩ <;> rcases ha2 with ⟨h2, _⟩ | ⟨hge2, hlt2⟩
  · have l1 := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
    have l2 := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
    change triCycEq faces1[f₁]! faces1[f₂]! at hcyc
    rw [hp1_old f₁ l1, hp1_old f₂ l2] at hcyc
    exact hV.2.2.2.2.2.2.2.1 f₁ l1 f₂ l2 (Finset.mem_filter.mp h1).2
      (Finset.mem_filter.mp h2).2 hne hcyc
  · have l1 := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
    have h1_not : f₁ ∉ vertStarSet st' r := by rw [hr_star_eq, Finset.mem_Ico]; omega
    have h2_in : f₂ ∈ vertStarSet st' r := by rw [hr_star_eq, Finset.mem_Ico]; exact ⟨hge2, hlt2⟩
    have hhas2 := (Finset.mem_filter.mp h2_in).2
    have hhas1 : triHasVert r st'.faces[f₁]! := by
      rcases hcyc with h | h | h <;> rw [h] <;> (simp only [triHasVert_iff] at hhas2 ⊢; tauto)
    exact h1_not (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hf₁, hal₁⟩, hhas1⟩)
  · have l2 := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
    have h2_not : f₂ ∉ vertStarSet st' r := by rw [hr_star_eq, Finset.mem_Ico]; omega
    have h1_in : f₁ ∈ vertStarSet st' r := by rw [hr_star_eq, Finset.mem_Ico]; exact ⟨hge1, hlt1⟩
    have hhas1 := (Finset.mem_filter.mp h1_in).2
    have hhas2 : triHasVert r st'.faces[f₂]! := by
      rcases hcyc with h | h | h <;> rw [h] at hhas1 <;>
        (simp only [triHasVert_iff] at hhas1 ⊢; tauto)
    exact h2_not (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hf₂, hal₂⟩, hhas2⟩)
  · set j₁ := f₁ - base; set j₂ := f₂ - base
    have hj₁ : j₁ < hor.length := by omega
    have hj₂ : j₂ < hor.length := by omega
    have hf1_eq := hp1_new j₁ hj₁
    have hf2_eq := hp1_new j₂ hj₂
    rw [show base + j₁ = f₁ by omega] at hf1_eq
    rw [show base + j₂ = f₂ by omega] at hf2_eq
    change triCycEq faces1[f₁]! faces1[f₂]! at hcyc
    rw [hf1_eq, hf2_eq] at hcyc
    have hp1' := hhor_prop hor[j₁] (List.getElem_mem hj₁)
    have hp2' := hhor_prop hor[j₂] (List.getElem_mem hj₂)
    have hnotr1 : hor[j₁].2.1 ≠ r ∧ hor[j₁].2.2 ≠ r := by
      have hhv := horizon_newFace_valid hV hr hrS
        (mem_cavityHorizon_imp_isHorizonEdge hC_comp hp1'.2.2.2.2.2.1)
      exact ⟨fun h ↦ hrS (h ▸ hhv.2.2.2.2.1 (by rw [h]; exact hr)),
        fun h ↦ hrS (h ▸ hhv.2.2.2.2.2.1 (by rw [h]; exact hr))⟩
    have hsnd_eq : hor[j₁].2 = hor[j₂].2 :=
      triCycEq_newFace_eq hp1'.2.2.2.2.2.2.2.1 hp1'.2.2.2.2.2.2.2.2.1
        hp1'.2.2.2.2.2.2.2.2.2.1 hp2'.2.2.2.2.2.2.2.1 hp2'.2.2.2.2.2.2.2.2.1
        hp2'.2.2.2.2.2.2.2.2.2.1 hnotr1.1 hnotr1.2 hcyc
    have hij : j₁ = j₂ :=
      (@List.Nodup.getElem_inj_iff _ (hor.map Prod.snd) hnd_snd j₁
        (by simp only [List.length_map]; exact hj₁) j₂
        (by simp only [List.length_map]; exact hj₂)).mp
        (by simp only [List.getElem_map]; exact hsnd_eq)
    exact hne (by omega)

private theorem insertSiteM_vertFace_valid {R : Array Point2D} {S : Finset ℕ} {st : SphereTri}
    (hV : SphereTriValid R S st) {r : ℕ} (hr : r < R.size) (hrS : r ∉ S)
    {C : Finset ℕ} (hC_comp : IsCavityComp R st r C)
    {hor : List ((ℕ × ℕ) × (ℕ × ℕ))} (hhor_ne : hor ≠ [])
    {alive1 : Array Bool} {faces1 : Array (ℕ × ℕ × ℕ)} {twins2 : Array (ℕ × ℕ)}
    {alive2 : Array Bool} {vf1 : Array (ℕ × ℕ)}
    (hal1_iff : ∀ f < st.faces.size, alive1[f]! = true ↔ (f ∈ aliveFaceSet st ∧ f ∉ C))
    (hmem_hor : ∀ x, x ∈ hor ↔ ∃ f ∈ C, ∃ e < 3, (st.twins[3 * f + e]!).1 ∉ C ∧
      x = (st.twins[3 * f + e]!, triEdge st.faces[f]! e))
    (hf1_sz : faces1.size = st.faces.size + hor.length)
    (hp1_old : ∀ i < st.faces.size, faces1[i]! = st.faces[i]! ∧ alive2[i]! = alive1[i]!)
    (hp1_new : ∀ j (hj : j < hor.length),
      faces1[st.faces.size + j]! = newFace R.size r hor[j].2.1 hor[j].2.2 ∧
      alive2[st.faces.size + j]! = true)
    (hp1_vf : ∀ x < R.size,
      (((x = r ∧ hor ≠ []) ∨ ∃ h ∈ hor, h.2.1 = x ∨ h.2.2 = x) →
        ∃ j, ∃ hj : j < hor.length,
          vf1[x]!.1 = st.faces.size + j ∧ vf1[x]!.2 < 3 ∧
          triVert (newFace R.size r hor[j].2.1 hor[j].2.2) vf1[x]!.2 = x) ∧
      ((¬(x = r ∧ hor ≠ []) ∧ ∀ h ∈ hor, h.2.1 ≠ x ∧ h.2.2 ≠ x) → vf1[x]! = st.vertFace[x]!)) :
    let st' : SphereTri := { faces := faces1, twins := twins2, alive := alive2, vertFace := vf1 }
    ∀ x ∈ insert r S,
      st'.vertFace[x]!.1 < st'.faces.size ∧ st'.alive[st'.vertFace[x]!.1]! = true ∧
      st'.vertFace[x]!.2 < 3 ∧ triVert st'.faces[st'.vertFace[x]!.1]! st'.vertFace[x]!.2 = x := by
  dsimp only
  intro x hx
  have hx_lt : x < R.size := (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hr) (hV.2.2.1 x)
  by_cases hhit : (x = r ∧ hor ≠ []) ∨ ∃ h ∈ hor, h.2.1 = x ∨ h.2.2 = x
  · obtain ⟨j, hj, hvf1, hvf2, hvf3⟩ := (hp1_vf x hx_lt).1 hhit
    change vf1[x]!.1 < faces1.size ∧ alive2[vf1[x]!.1]! = true ∧ vf1[x]!.2 < 3 ∧
      triVert faces1[vf1[x]!.1]! vf1[x]!.2 = x
    rw [hvf1, (hp1_new j hj).1, (hp1_new j hj).2]
    exact ⟨by rw [hf1_sz]; omega, rfl, hvf2, hvf3⟩
  · have hxS : x ∈ S := (Finset.mem_insert.mp hx).resolve_left (fun h ↦ hhit (Or.inl ⟨h, hhor_ne⟩))
    have hkeep : vf1[x]! = st.vertFace[x]! := (hp1_vf x hx_lt).2 (by
      push Not at hhit
      exact ⟨fun ⟨h1, h2⟩ ↦ h2 (hhit.1 h1), hhit.2⟩)
    have hvf_old := hV.2.2.2.2.2.2.2.2.2.1 x hxS
    have hnotC : st.vertFace[x]!.1 ∉ C := fun hmemC ↦ by
      obtain ⟨u', hu'⟩ := cavity_vert_on_horizon hV hr hrS hxS hC_comp hmemC
        ((triHasVert_iff_exists_slot x _).mpr ⟨_, hvf_old.2.2.1, hvf_old.2.2.2⟩)
      simp only [cavityHorizon_eq, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at hu'
      obtain ⟨⟨f0, e0⟩, ⟨⟨hf0C, he0⟩, hout0⟩, hte0⟩ := hu'
      have hmh := (hmem_hor (st.twins[3 * f0 + e0]!, (x, u'))).mpr
        ⟨f0, hf0C, e0, he0, hout0, Prod.ext rfl hte0.symm⟩
      exact hhit (Or.inr ⟨_, hmh, Or.inl rfl⟩)
    change vf1[x]!.1 < faces1.size ∧ alive2[vf1[x]!.1]! = true ∧ vf1[x]!.2 < 3 ∧
      triVert faces1[vf1[x]!.1]! vf1[x]!.2 = x
    rw [hkeep, (hp1_old _ hvf_old.1).1, (hp1_old _ hvf_old.1).2, hal1_iff _ hvf_old.1]
    exact ⟨by rw [hf1_sz]; omega,
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvf_old.1, hvf_old.2.1⟩, hnotC⟩,
      hvf_old.2.2.1, hvf_old.2.2.2⟩

/-- **Master specification of single-site insertion (`insertSiteM_spec`)**:
Inserting `r ∉ S` starting from `x`-neighbor `w ∈ S` preserves `SphereTriValid R (insert r S)`,
restores the clean scratch array `aux`, satisfies exact face-count conservation, bounds the
degree drop at `w`, and runs in `≤ vertDeg st w + 4 * C.card + 3 * vertDeg st' r + 2` ticks. -/
theorem insertSiteM_spec {R : Array Point2D} {S : Finset ℕ} {st : SphereTri}
    {aux : Array (Option (ℕ × ℕ))}
    (hV : SphereTriValid R S st)
    (haux_sz : aux.size = R.size + 1) (haux_none : ∀ x < R.size + 1, aux[x]! = none)
    {r w : ℕ} (hr : r < R.size) (hrS : r ∉ S) (hw : w ∈ S)
    (hnbr : ∀ m ∈ S, ¬(w < m ∧ m < r) ∧ ¬(r < m ∧ m < w)) :
    let C := @Finset.filter ℕ (fun f ↦ faceConflicts R st.faces[f]! r) (Classical.decPred _)
      (aliveFaceSet st)
    let res := insertSiteM R st aux r w
    let st' := res.ret.1
    let aux' := res.ret.2
    SphereTriValid R (insert r S) st' ∧
    aux'.size = R.size + 1 ∧
    (∀ x < R.size + 1, aux'[x]! = none) ∧
    st'.faces.size = st.faces.size + vertDeg st' r ∧
    (aliveFaceSet st').card + C.card = (aliveFaceSet st).card + vertDeg st' r ∧
    vertDeg st w ≤ vertDeg st' w + C.card ∧
    res.time ≤ vertDeg st w + 4 * C.card + 3 * vertDeg st' r + 2 := by
  classical
  have hdeg_le : vertDeg st w ≤ st.faces.size := by
    have h1 : vertStarSet st w ⊆ Finset.range st.faces.size :=
      Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    simpa [vertDeg_eq] using Finset.card_le_card h1
  have hseed := findSeedFaceM_spec hV hr hrS hw hnbr hdeg_le
  dsimp only at hseed
  obtain ⟨fSeed, hfSeed_eq⟩ : ∃ x, (findSeedFaceM R st r w st.faces.size).ret = x := ⟨_, rfl⟩
  rw [hfSeed_eq] at hseed
  have hcol := collectCavityM_spec hV hr hrS hseed.2.1 hseed.2.2 le_rfl
  dsimp only at hcol
  set C := (aliveFaceSet st).filter (fun f ↦ faceConflicts R st.faces[f]! r)
  obtain ⟨alive1, hor, hcol_eq⟩ : ∃ a b, (collectCavityM R st r fSeed st.faces.size).ret = (a, b) :=
    ⟨_, _, rfl⟩
  rw [hcol_eq] at hcol
  dsimp only at hcol
  set base := st.faces.size
  obtain ⟨hC_comp, hcol_t, hal1_sz, hal1_iff, hhor_len, hnd_snd, hnd_u, hnd_v, hnd_fst,
    hmem_hor⟩ := hcol
  obtain ⟨hH_ne, hH_bal⟩ := cavity_horizon_balanced_nonempty hV hr hrS hC_comp
  obtain ⟨hH_conn, hC_all⟩ := horizon_single_cycle_and_complete hV hr hrS hC_comp
  have hhor_ne : hor ≠ [] := by
    intro hnil
    have h0 : (cavityHorizon st C).card = 0 := by
      rw [← hhor_len, hnil]; rfl
    exact Finset.card_pos.mpr hH_ne |>.ne' h0
  -- Every entry of `hor` corresponds to a valid horizon edge `(u, v)` and twin `(f', e')`:
  have hhor_prop : ∀ h ∈ hor,
      h.1.1 < base ∧ st.alive[h.1.1]! = true ∧ h.1.1 ∉ C ∧ h.1.2 < 3 ∧
      triEdge st.faces[h.1.1]! h.1.2 = (h.2.2, h.2.1) ∧
      h.2 ∈ cavityHorizon st C ∧
      h.2.1 ≠ h.2.2 ∧ h.2.1 ≤ R.size ∧ h.2.2 ≤ R.size ∧
      ¬(h.2.1 = R.size ∧ h.2.2 = R.size) ∧
      ValidSphereFace R (insert r S) (newFace R.size r h.2.1 h.2.2) := by
    intro h hh
    obtain ⟨f, hfC, e, he, hout, rfl⟩ := (hmem_hor h).mp hh
    have hf_a := hC_comp.2.1 hfC
    have htw := hV.2.2.2.2.2.2.2.2.1 f (Finset.mem_range.mp (Finset.mem_filter.mp hf_a).1)
      (Finset.mem_filter.mp hf_a).2 e he
    have hmemH : triEdge st.faces[f]! e ∈ cavityHorizon st C := by
      simp only [cavityHorizon_eq, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range]
      exact ⟨(f, e), ⟨⟨hfC, he⟩, hout⟩, rfl⟩
    have hhv := horizon_newFace_valid hV hr hrS (mem_cavityHorizon_imp_isHorizonEdge hC_comp hmemH)
    exact ⟨htw.1, htw.2.1, hout, htw.2.2.1, htw.2.2.2.2, hmemH,
      hhv.1, hhv.2.1, hhv.2.2.1, hhv.2.2.2.1, hhv.2.2.2.2.2.2⟩
  have hp1 := retriPass1M_spec R.size r hr hor st.faces st.twins alive1 st.vertFace aux
    hal1_sz hV.2.2.2.1 hV.2.2.2.2.2.1 haux_sz hnd_u hnd_fst
    (fun h hh ↦ let p := hhor_prop h hh; ⟨p.1, p.2.2.2.1, p.2.2.2.2.2.2.2.1,
      p.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.1⟩)
  dsimp only at hp1
  obtain ⟨faces1, twins1, alive2, vf1, aux1, hp1_eq⟩ :
      ∃ f t a v x, (retriPass1M R.size r hor st.faces st.twins alive1 st.vertFace aux).ret =
        (f, t, a, v, x) := ⟨_, _, _, _, _, rfl⟩
  rw [hp1_eq] at hp1
  dsimp only at hp1
  -- For every horizon target `v`, there is a unique index `j₂ < hor.length` with `hor[j₂].2.1 = v`:
  have hex_next : ∀ h ∈ hor, ∃ j₂, ∃ hj₂ : j₂ < hor.length, hor[j₂].2.1 = h.2.2 := by
    intro h hh
    have hmH := (hhor_prop h hh).2.2.2.2.2.1
    obtain ⟨w', hw'⟩ := (hH_bal h.2.2).mp ⟨h.2.1, hmH⟩
    simp only [cavityHorizon_eq, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hw'
    obtain ⟨⟨f, e⟩, ⟨⟨hfC, he⟩, hout⟩, hte⟩ := hw'
    have hmem := (hmem_hor (st.twins[3 * f + e]!, (h.2.2, w'))).mpr
      ⟨f, hfC, e, he, hout, Prod.ext rfl hte.symm⟩
    obtain ⟨j₂, hj₂, hjeq⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨j₂, hj₂, congrArg (fun z ↦ z.2.1) hjeq⟩
  have hp2 := retriPass2M_spec R.size (base + hor.length) base aux1 hp1.2.2.2.2.2.1 hor base
    twins1 le_rfl le_rfl hp1.2.2.2.1 hnd_v
    (fun h hh ↦ by
      have hp := hhor_prop h hh
      obtain ⟨j₂, hj₂, hj2u⟩ := hex_next h hh
      have haux_j2 := (hp1.2.2.2.2.2.2.2.2.2.1 h.2.2 (by omega)).1 j₂ hj₂ hj2u
      have hp2' := hhor_prop hor[j₂] (List.getElem_mem hj₂)
      have hne2 := newFace_edges (r := r) hp2'.2.2.2.2.2.2.2.1 hp2'.2.2.2.2.2.2.2.2.1
        hp2'.2.2.2.2.2.2.2.2.2.1
      refine ⟨hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1,
        (base + j₂, (newFaceSlots R.size hor[j₂].2.1 hor[j₂].2.2).2.2), haux_j2,
        by omega, by omega, hne2.2.2.1, fun j hj heq ↦ ?_⟩
      have hjeq : j₂ = j := by have := congrArg Prod.fst heq; omega
      subst hjeq
      exact hne2.2.2.2.2.1.symm (congrArg Prod.snd heq))
    (fun i j hi hj hij heq ↦ by
      obtain ⟨i₂, hi₂, hi2u⟩ := hex_next hor[i] (List.getElem_mem hi)
      obtain ⟨j₂, hj₂, hj2u⟩ := hex_next hor[j] (List.getElem_mem hj)
      have ha1 := (hp1.2.2.2.2.2.2.2.2.2.1 hor[i].2.2
        (by have := (hhor_prop _ (List.getElem_mem hi)).2.2.2.2.2.2.2.2.1; omega)).1 i₂ hi₂ hi2u
      have ha2 := (hp1.2.2.2.2.2.2.2.2.2.1 hor[j].2.2
        (by have := (hhor_prop _ (List.getElem_mem hj)).2.2.2.2.2.2.2.2.1; omega)).1 j₂ hj₂ hj2u
      rw [ha1, ha2] at heq
      have h1 : i₂ = j₂ := by
        have := congrArg Prod.fst (Option.some.inj heq); omega
      subst h1
      have hv_eq : hor[i].2.2 = hor[j].2.2 := hi2u.symm.trans hj2u
      exact hij ((@List.Nodup.getElem_inj_iff _ (hor.map (fun x ↦ x.2.2)) hnd_v i
        (by simp only [List.length_map]; exact hi) j
        (by simp only [List.length_map]; exact hj)).mp
        (by simp only [List.getElem_map]; exact hv_eq)))
  dsimp only at hp2
  obtain ⟨twins2, hp2_eq⟩ : ∃ t, (retriPass2M R.size hor base twins1 aux1).ret = t := ⟨_, rfl⟩
  rw [hp2_eq] at hp2
  have hp3 := retriPass3M_spec hor aux1
  obtain ⟨aux2, hp3_eq⟩ : ∃ x, (retriPass3M hor aux1).ret = x := ⟨_, rfl⟩
  rw [hp3_eq] at hp3
  set st' : SphereTri := { faces := faces1, twins := twins2, alive := alive2, vertFace := vf1 }
  -- Clean `aux2`:
  have haux2_none : ∀ x < R.size + 1, aux2[x]! = none := fun x hx ↦ by
    rw [hp3.2.2 x (by rw [hp1.2.2.2.2.2.1]; exact hx)]
    split_ifs with hmem
    · rfl
    · have hno : ∀ h ∈ hor, h.2.1 ≠ x := fun h hh heq ↦
        hmem (List.mem_map.mpr ⟨h, hh, heq⟩)
      rw [(hp1.2.2.2.2.2.2.2.2.2.1 x hx).2 hno, haux_none x hx]
  -- Exact characterization of `aliveFaceSet st'` and `vertStarSet st' r`:
  have halive'_iff : ∀ f, f ∈ aliveFaceSet st' ↔
      (f ∈ aliveFaceSet st ∧ f ∉ C) ∨ (base ≤ f ∧ f < base + hor.length) := by
    intro f
    have hlhs : f ∈ aliveFaceSet st' ↔ (f < faces1.size ∧ alive2[f]! = true) := by
      simp only [aliveFaceSet_eq, Finset.mem_filter, Finset.mem_range]; rfl
    rw [hlhs, hp1.2.1]
    by_cases hlt : f < base
    · have h1 := (hp1.2.2.2.2.2.2.1 f hlt).2
      rw [h1, hal1_iff f hlt]
      constructor
      · rintro ⟨_, h⟩; exact Or.inl h
      · rintro (h | ⟨hge, _⟩)
        · exact ⟨by omega, h⟩
        · omega
    · constructor
      · rintro ⟨hlt', _⟩; exact Or.inr ⟨by omega, hlt'⟩
      · rintro (⟨ha, _⟩ | ⟨hge, hlt'⟩)
        · have := Finset.mem_range.mp (Finset.mem_filter.mp ha).1; omega
        · have h2 := (hp1.2.2.2.2.2.2.2.1 (f - base) (by omega)).2.1
          rw [show base + (f - base) = f by omega] at h2
          exact ⟨hlt', h2⟩
  have hcard_alive : (aliveFaceSet st').card + C.card = (aliveFaceSet st).card + hor.length := by
    have hdisj : Disjoint (aliveFaceSet st \ C) (Finset.Ico base (base + hor.length)) := by
      rw [Finset.disjoint_left]; intro f hf1 hf2
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hf1).1).1
      have h2 := (Finset.mem_Ico.mp hf2).1; omega
    have hunion : aliveFaceSet st' =
        (aliveFaceSet st \ C) ∪ Finset.Ico base (base + hor.length) := by
      ext f; rw [halive'_iff, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Ico]
    rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.card_Ico,
      show base + hor.length - base = hor.length by omega]
    have hC_sub : C ⊆ aliveFaceSet st := Finset.filter_subset _ _
    have hsdiff := Finset.card_sdiff_add_card_eq_card hC_sub
    omega
  have hr_star_eq : vertStarSet st' r = Finset.Ico base (base + hor.length) := by
    ext f
    simp only [vertStarSet_eq, Finset.mem_filter, Finset.mem_Ico]
    rw [halive'_iff]
    constructor
    · rintro ⟨⟨ha, _⟩ | hnew, hhas⟩
      · exfalso
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hal := (Finset.mem_filter.mp ha).2
        have hsp := hV.2.2.2.2.2.2.1 f hlt hal
        have hfeq : st'.faces[f]! = st.faces[f]! := (hp1.2.2.2.2.2.2.1 f hlt).1
        rw [hfeq] at hhas
        rcases hsp.2.2.2 with hfin | hinf <;> rcases hhas with h1 | h2 | h3
        · exact hrS (h1 ▸ hfin.1)
        · exact hrS (h2 ▸ hfin.2.1)
        · exact hrS (h3 ▸ hfin.2.2.1)
        · exact hrS (h1 ▸ hinf.1)
        · exact hrS (h2 ▸ hinf.2.1)
        · omega
      · exact hnew
    · intro ⟨hge, hlt⟩
      refine ⟨Or.inr ⟨hge, hlt⟩, ?_⟩
      have hfeq := (hp1.2.2.2.2.2.2.2.1 (f - base) (by omega)).1
      rw [show base + (f - base) = f by omega] at hfeq
      have hp := hhor_prop hor[f - base] (List.getElem_mem (by omega))
      have hne := newFace_edges (r := r) hp.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.1
        hp.2.2.2.2.2.2.2.2.2.1
      change triHasVert r faces1[f]!
      rw [hfeq]
      exact (triHasVert_iff_exists_slot r _).mpr
        ⟨_, hne.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hdeg_r : vertDeg st' r = hor.length := by
    simp only [vertDeg_eq, hr_star_eq, Nat.card_Ico]; omega
  have hdeg_w : vertDeg st w ≤ vertDeg st' w + C.card := by
    have hsub : vertStarSet st w \ C ⊆ vertStarSet st' w := by
      intro f hf
      have hf1 := (Finset.mem_sdiff.mp hf).1
      have hfnotC := (Finset.mem_sdiff.mp hf).2
      have hfa := (Finset.mem_filter.mp hf1).1
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hfa).1
      have hhas := (Finset.mem_filter.mp hf1).2
      refine Finset.mem_filter.mpr ⟨(halive'_iff f).mpr (Or.inl ⟨hfa, hfnotC⟩), ?_⟩
      change triHasVert w faces1[f]!
      rw [(hp1.2.2.2.2.2.2.1 f hlt).1]; exact hhas
    have h1 := Finset.card_le_card hsub
    have h2 : (vertStarSet st w).card ≤ (vertStarSet st w \ C).card + C.card := by
      have := Finset.card_le_card_sdiff_add_card (s := vertStarSet st w) (t := C); omega
    dsimp only [vertDeg_eq]; omega
  -- Now prove `SphereTriValid R (insert r S) st'`!
  have hValid' : SphereTriValid R (insert r S) st' := by
    refine ⟨hV.1, by rw [Finset.card_insert_of_notMem hrS]; have := hV.2.1; omega,
      fun m hm ↦ (Finset.mem_insert.mp hm).elim (fun h ↦ h ▸ hr) (hV.2.2.1 m),
      by change twins2.size = 3 * faces1.size; rw [hp2.2.1, hp1.2.1],
      by change alive2.size = faces1.size; rw [hp1.2.2.1, hp1.2.1],
      hp1.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
    · exact insertSiteM_faces_valid hV hr rfl hhor_prop
        (fun i hi ↦ (hp1.2.2.2.2.2.2.1 i hi).1) (fun j hj ↦ (hp1.2.2.2.2.2.2.2.1 j hj).1)
        halive'_iff
    · exact insertSiteM_nodup_faces hV hr hrS hC_comp hnd_snd hhor_prop
        (fun i hi ↦ (hp1.2.2.2.2.2.2.1 i hi).1) (fun j hj ↦ (hp1.2.2.2.2.2.2.2.1 j hj).1)
        halive'_iff hr_star_eq
    · exact insertSiteM_twins_valid hV hC_comp hal1_iff hmem_hor hH_bal hhor_prop hp1.2.1
        (fun i hi ↦ ⟨(hp1.2.2.2.2.2.2.1 i hi).1, (hp1.2.2.2.2.2.2.1 i hi).2⟩)
        hp1.2.2.2.2.2.2.2.1 hp1.2.2.2.2.2.2.2.2.1
        (fun x hx j hj hju ↦ (hp1.2.2.2.2.2.2.2.2.2.1 x hx).1 j hj hju)
        hex_next hp2.2.2.1 hp2.2.2.2 halive'_iff
    · exact insertSiteM_vertFace_valid hV hr hrS hC_comp hhor_ne hal1_iff hmem_hor hp1.2.1
        (fun i hi ↦ ⟨(hp1.2.2.2.2.2.2.1 i hi).1, (hp1.2.2.2.2.2.2.1 i hi).2⟩)
        (fun j hj ↦ ⟨(hp1.2.2.2.2.2.2.2.1 j hj).1, (hp1.2.2.2.2.2.2.2.1 j hj).2.1⟩)
        hp1.2.2.2.2.2.2.2.2.2.2
    · exact insertSiteM_dual_conn hV hC_comp (Finset.mem_filter.mpr ⟨hseed.2.1, hseed.2.2⟩)
        hhor_ne hal1_iff hnd_snd hmem_hor hH_conn hhor_prop hp1.2.1
        (fun i hi ↦ ⟨(hp1.2.2.2.2.2.2.1 i hi).1, (hp1.2.2.2.2.2.2.1 i hi).2⟩)
        hp1.2.2.2.2.2.2.2.1 hp1.2.2.2.2.2.2.2.2.1
        (fun x hx j hj hju ↦ (hp1.2.2.2.2.2.2.2.2.2.1 x hx).1 j hj hju)
        hex_next hp2.2.2.1 hp2.2.2.2 halive'_iff
  have hret1 : (insertSiteM R st aux r w).ret.1 = st' := by
    unfold insertSiteM
    rw [TimeM.ret_bind, hfSeed_eq, TimeM.ret_bind, hcol_eq]
    dsimp only
    rw [TimeM.ret_bind, hp1_eq]
    dsimp only
    rw [TimeM.ret_bind, hp2_eq, TimeM.ret_bind, hp3_eq, TimeM.ret_pure]
  have hret2 : (insertSiteM R st aux r w).ret.2 = aux2 := by
    unfold insertSiteM
    rw [TimeM.ret_bind, hfSeed_eq, TimeM.ret_bind, hcol_eq]
    dsimp only
    rw [TimeM.ret_bind, hp1_eq]
    dsimp only
    rw [TimeM.ret_bind, hp2_eq, TimeM.ret_bind, hp3_eq, TimeM.ret_pure]
  dsimp only
  rw [hret1, hret2]
  refine ⟨hValid', hp3.2.1.trans hp1.2.2.2.2.2.1, haux2_none,
    by change faces1.size = base + vertDeg st' r; rw [hp1.2.1, hdeg_r],
    by rw [hcard_alive, hdeg_r], hdeg_w, ?_⟩
  have htime_eq : (insertSiteM R st aux r w).time =
      (findSeedFaceM R st r w st.faces.size).time +
      (collectCavityM R st r fSeed st.faces.size).time +
      (retriPass1M R.size r hor st.faces st.twins alive1 st.vertFace aux).time +
      (retriPass2M R.size hor st.faces.size twins1 aux1).time +
      (retriPass3M hor aux1).time := by
    unfold insertSiteM
    rw [TimeM.time_bind, hfSeed_eq, TimeM.time_bind, hcol_eq]
    dsimp only
    rw [TimeM.time_bind, hp1_eq]
    dsimp only
    rw [TimeM.time_bind, hp2_eq, TimeM.time_bind, hp3_eq, TimeM.time_pure]
    omega
  rw [htime_eq]
  have ht1 : (findSeedFaceM R st r w st.faces.size).time ≤ vertDeg st w := hseed.1
  have ht2 : (collectCavityM R st r fSeed st.faces.size).time = 4 * C.card + 1 := hcol_t
  have ht3 : (retriPass1M R.size r hor st.faces st.twins alive1 st.vertFace aux).time =
    hor.length := hp1.1
  have ht4 : (retriPass2M R.size hor st.faces.size twins1 aux1).time = hor.length := hp2.1
  have ht5 : (retriPass3M hor aux1).time = hor.length := hp3.1
  omega

end

end Papers.arxiv_2007_08123
