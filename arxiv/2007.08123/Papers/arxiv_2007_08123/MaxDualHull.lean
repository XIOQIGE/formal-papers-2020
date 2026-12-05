module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.MaxDualHullGeom
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic `O(k)` Extraction of Unperturbed 2D Hull Chains

Implements `extractHullChainsM` and proves `extractHullChainsM_spec`, partitioning all unmatched
Type F+ boundary half-edges into strictly monotone upper (`k - 1 = u_0 > ... > u_p = 0`) and lower
(`0 = l_0 < ... < l_q = k - 1`) chains while building `inBdy` and `anyFace` lookup tables.

## Main definitions
* `extractHullChainsM`: deterministic `O(k + fplus.size)` unperturbed hull-chain extractor.

## Main results
* `extractHullChainsM_spec`: `O(k + fplus.size)` runtime, strict monotonicity, exact unmatched
  half-edge partition, and `inBdy`/`anyFace` invariants.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

private def mkFillArrH {α : Type*} (n : ℕ) (v : α) : TimeM ℕ (Array α) :=
  let rec loop : ℕ → Array α → TimeM ℕ (Array α)
    | 0, acc => pure acc
    | k + 1, acc => do TimeM.tick 1; loop k (acc.push v)
  loop n #[]

private def updHullEdge (fplus : Array (ℕ × ℕ × ℕ)) (twins : Array (Option (ℕ × ℕ))) (f e : ℕ)
    (ou0 ol0 : Array (Option (ℕ × ℕ × ℕ))) (ib0 : Array (Option (ℕ × ℕ))) :
    Array (Option (ℕ × ℕ × ℕ)) × Array (Option (ℕ × ℕ × ℕ)) × Array (Option (ℕ × ℕ)) :=
  if twins[3 * f + e]!.isNone then
    let u := (triEdge fplus[f]! e).1
    let v := (triEdge fplus[f]! e).2
    let ib1 := ib0.set! v (some (f, e))
    if v < u then (ou0.set! u (some (v, f, e)), ol0, ib1)
    else (ou0, ol0.set! u (some (v, f, e)), ib1)
  else (ou0, ol0, ib0)

private def scanFPlusHullM (fplus : Array (ℕ × ℕ × ℕ)) (twins : Array (Option (ℕ × ℕ)))
    (outUpper outLower : Array (Option (ℕ × ℕ × ℕ)))
    (inBdy : Array (Option (ℕ × ℕ))) (anyFace : Array (ℕ × ℕ)) :
    TimeM ℕ (Array (Option (ℕ × ℕ × ℕ)) × Array (Option (ℕ × ℕ × ℕ)) ×
      Array (Option (ℕ × ℕ)) × Array (ℕ × ℕ)) :=
  let rec loop : ℕ → Array (Option (ℕ × ℕ × ℕ)) → Array (Option (ℕ × ℕ × ℕ)) →
      Array (Option (ℕ × ℕ)) → Array (ℕ × ℕ) →
      TimeM ℕ (Array (Option (ℕ × ℕ × ℕ)) × Array (Option (ℕ × ℕ × ℕ)) ×
        Array (Option (ℕ × ℕ)) × Array (ℕ × ℕ))
    | 0, ou, ol, ib, af => pure (ou, ol, ib, af)
    | r + 1, ou, ol, ib, af => do
      TimeM.tick 4
      let f := fplus.size - 1 - r
      let t := fplus[f]!
      let af1 := ((af.set! t.1 (f, 0)).set! t.2.1 (f, 1)).set! t.2.2 (f, 2)
      let p1 := updHullEdge fplus twins f 0 ou ol ib
      let p2 := updHullEdge fplus twins f 1 p1.1 p1.2.1 p1.2.2
      let p3 := updHullEdge fplus twins f 2 p2.1 p2.2.1 p2.2.2
      loop r p3.1 p3.2.1 p3.2.2 af1
  loop fplus.size outUpper outLower inBdy anyFace

private def walkUpperHullM (outUpper : Array (Option (ℕ × ℕ × ℕ))) :
    ℕ → ℕ → Array HullEdge → TimeM ℕ (Array HullEdge)
  | 0, _, acc => pure acc
  | fuel + 1, cur, acc => do
    TimeM.tick 1
    if cur = 0 then pure acc
    else
      match outUpper[cur]! with
      | none => pure acc
      | some (v, f, e) =>
        walkUpperHullM outUpper fuel v (acc.push { u := cur, v, face := f, edge := e })

private def walkLowerHullM (k : ℕ) (outLower : Array (Option (ℕ × ℕ × ℕ))) :
    ℕ → ℕ → Array HullEdge → TimeM ℕ (Array HullEdge)
  | 0, _, acc => pure acc
  | fuel + 1, cur, acc => do
    TimeM.tick 1
    if cur = k - 1 then pure acc
    else
      match outLower[cur]! with
      | none => pure acc
      | some (v, f, e) =>
        walkLowerHullM k outLower fuel v (acc.push { u := cur, v, face := f, edge := e })

/-- Deterministic `O(k + fplus.size)` extraction of the ordered unperturbed 2D upper and lower
convex-hull boundary chains of `dual2D(R)`, together with `inBdy` and `anyFace` lookup tables. -/
def extractHullChainsM (k : ℕ) (fplus : Array (ℕ × ℕ × ℕ))
    (twins : Array (Option (ℕ × ℕ))) : TimeM ℕ HullChains := do
  let ou0 ← mkFillArrH k (none : Option (ℕ × ℕ × ℕ))
  let ol0 ← mkFillArrH k (none : Option (ℕ × ℕ × ℕ))
  let ib0 ← mkFillArrH k (none : Option (ℕ × ℕ))
  let af0 ← mkFillArrH k ((0, 0) : ℕ × ℕ)
  let (ou, ol, ib, af) ← scanFPlusHullM fplus twins ou0 ol0 ib0 af0
  let upper ← walkUpperHullM ou k (k - 1) #[]
  let lower ← walkLowerHullM k ol k 0 #[]
  pure { upper, lower, inBdy := ib, anyFace := af }

private theorem array_set!_get!_h {α : Type*} [Inhabited α] (a : Array α) (i j : ℕ) (v : α)
    (hj : j < a.size) :
    (a.set! i v)[j]! = if i = j then v else a[j]! := by
  have hsz : (a.set! i v).size = a.size := by simp [Array.set!]
  rw [getElem!_pos (a.set! i v) j (by omega)]
  simp only [Array.set!, Array.getElem_setIfInBounds (hj := hj)]
  by_cases heq : i = j
  · simp [heq]
  · simp only [heq, ↓reduceIte, getElem!_pos a j hj]

private theorem mkFillArrH_spec {α : Type*} [Inhabited α] (n : ℕ) (v : α) :
    (mkFillArrH n v).time = n ∧
    (mkFillArrH n v).ret.size = n ∧
    ∀ i < n, (mkFillArrH n v).ret[i]! = v := by
  have hloop : ∀ (k : ℕ) (acc : Array α), (∀ i < acc.size, acc[i]! = v) →
      (mkFillArrH.loop v k acc).time = k ∧
      (mkFillArrH.loop v k acc).ret.size = acc.size + k ∧
      ∀ i < acc.size + k, (mkFillArrH.loop v k acc).ret[i]! = v := by
    intro k; induction k with
    | zero =>
      intro acc hacc
      simp only [mkFillArrH.loop, TimeM.time_pure, TimeM.ret_pure, add_zero]
      exact ⟨trivial, trivial, hacc⟩
    | succ k ih =>
      intro acc hacc
      simp only [mkFillArrH.loop, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      have hpush : ∀ i < (acc.push v).size, (acc.push v)[i]! = v := by
        intro i hi
        rw [getElem!_pos (acc.push v) i hi]; rw [Array.size_push] at hi
        by_cases hlt : i < acc.size
        · rw [Array.getElem_push_lt hlt, ← getElem!_pos acc i hlt]; exact hacc i hlt
        · have heq : i = acc.size := by omega
          subst heq; exact Array.getElem_push_eq
      have hrec := ih (acc.push v) hpush
      rw [Array.size_push] at hrec
      exact ⟨by omega, by omega, fun i hi ↦ hrec.2.2 i (by omega)⟩
  simpa [mkFillArrH] using hloop n #[] (fun _ h ↦ by simp at h)

private theorem updHullEdge_spec {k : ℕ} {fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))}
    (huniq_out_upper : ∀ f₁ < fplus.size, ∀ e₁ < 3, ∀ f₂ < fplus.size, ∀ e₂ < 3,
      twins[3 * f₁ + e₁]! = none → twins[3 * f₂ + e₂]! = none →
      (triEdge fplus[f₁]! e₁).1 = (triEdge fplus[f₂]! e₂).1 →
      (triEdge fplus[f₁]! e₁).2 < (triEdge fplus[f₁]! e₁).1 →
      (triEdge fplus[f₂]! e₂).2 < (triEdge fplus[f₂]! e₂).1 →
      f₁ = f₂ ∧ e₁ = e₂)
    (huniq_out_lower : ∀ f₁ < fplus.size, ∀ e₁ < 3, ∀ f₂ < fplus.size, ∀ e₂ < 3,
      twins[3 * f₁ + e₁]! = none → twins[3 * f₂ + e₂]! = none →
      (triEdge fplus[f₁]! e₁).1 = (triEdge fplus[f₂]! e₂).1 →
      (triEdge fplus[f₁]! e₁).1 < (triEdge fplus[f₁]! e₁).2 →
      (triEdge fplus[f₂]! e₂).1 < (triEdge fplus[f₂]! e₂).2 →
      f₁ = f₂ ∧ e₁ = e₂)
    (huniq_in : ∀ f₁ < fplus.size, ∀ e₁ < 3, ∀ f₂ < fplus.size, ∀ e₂ < 3,
      twins[3 * f₁ + e₁]! = none → twins[3 * f₂ + e₂]! = none →
      (triEdge fplus[f₁]! e₁).2 = (triEdge fplus[f₂]! e₂).2 →
      f₁ = f₂ ∧ e₁ = e₂)
    {f0 e : ℕ} (hf0 : f0 < fplus.size) (he : e < 3)
    (htf0 : fplus[f0]!.1 < k ∧ fplus[f0]!.2.1 < k ∧ fplus[f0]!.2.2 < k ∧
      fplus[f0]!.1 ≠ fplus[f0]!.2.1 ∧ fplus[f0]!.2.1 ≠ fplus[f0]!.2.2 ∧
      fplus[f0]!.2.2 ≠ fplus[f0]!.1)
    {ouA olA : Array (Option (ℕ × ℕ × ℕ))} {ibA : Array (Option (ℕ × ℕ))}
    (ha1 : ouA.size = k) (ha2 : olA.size = k) (ha3 : ibA.size = k)
    (houA : ∀ u < k, ∀ v f e', ouA[u]! = some (v, f, e') ↔
      ((f < f0 ∨ (f = f0 ∧ e' < e)) ∧ e' < 3 ∧ triEdge fplus[f]! e' = (u, v) ∧ v < u ∧
        twins[3 * f + e']! = none))
    (holA : ∀ u < k, ∀ v f e', olA[u]! = some (v, f, e') ↔
      ((f < f0 ∨ (f = f0 ∧ e' < e)) ∧ e' < 3 ∧ triEdge fplus[f]! e' = (u, v) ∧ u < v ∧
        twins[3 * f + e']! = none))
    (hibA : ∀ v < k, ∀ f e', ibA[v]! = some (f, e') ↔
      ((f < f0 ∨ (f = f0 ∧ e' < e)) ∧ e' < 3 ∧ (triEdge fplus[f]! e').2 = v ∧
        twins[3 * f + e']! = none)) :
    let res := updHullEdge fplus twins f0 e ouA olA ibA
    res.1.size = k ∧ res.2.1.size = k ∧ res.2.2.size = k ∧
    (∀ u < k, ∀ v f e', res.1[u]! = some (v, f, e') ↔
      ((f < f0 ∨ (f = f0 ∧ e' < e + 1)) ∧ e' < 3 ∧ triEdge fplus[f]! e' = (u, v) ∧ v < u ∧
        twins[3 * f + e']! = none)) ∧
    (∀ u < k, ∀ v f e', res.2.1[u]! = some (v, f, e') ↔
      ((f < f0 ∨ (f = f0 ∧ e' < e + 1)) ∧ e' < 3 ∧ triEdge fplus[f]! e' = (u, v) ∧ u < v ∧
        twins[3 * f + e']! = none)) ∧
    (∀ v < k, ∀ f e', res.2.2[v]! = some (f, e') ↔
      ((f < f0 ∨ (f = f0 ∧ e' < e + 1)) ∧ e' < 3 ∧ (triEdge fplus[f]! e').2 = v ∧
        twins[3 * f + e']! = none)) := by
  set u0 := (triEdge fplus[f0]! e).1
  set v0 := (triEdge fplus[f0]! e).2
  have huv0 : u0 < k ∧ v0 < k ∧ u0 ≠ v0 := by
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;>
      (simp only [u0, v0, triEdge_eq]; omega)
  dsimp only [updHullEdge]
  by_cases hnone : twins[3 * f0 + e]!.isNone = true
  · have hn0 : twins[3 * f0 + e]! = none := Option.isNone_iff_eq_none.mp hnone
    by_cases hlt : v0 < u0
    · have hlt' : (triEdge fplus[f0]! e).2 < (triEdge fplus[f0]! e).1 := hlt
      simp only [hnone, ↓reduceIte, hlt']
      refine ⟨by simp [ha1], ha2, by simp [ha3], ?_, ?_, ?_⟩
      · intro u hu v f e'
        rw [array_set!_get!_h ouA u0 u _ (by omega)]
        split_ifs with heq
        · subst heq; simp only [Option.some.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, rfl, rfl⟩
            exact ⟨Or.inr ⟨rfl, by omega⟩, he, Prod.ext rfl rfl, hlt, hn0⟩
          · rintro ⟨hord, he', hed', hvu', hn'⟩
            have hfe := huniq_out_upper f (by omega) e' he' f0 hf0 e he hn' hn0
              (by rw [hed']) (by rw [hed']; exact hvu') hlt
            rcases hfe with ⟨rfl, rfl⟩
            exact ⟨congrArg Prod.snd hed', rfl, rfl⟩
        · rw [houA u hu v f e']
          constructor
          · rintro ⟨h1, hrest⟩
            exact ⟨h1.imp id (fun ⟨h, h'⟩ ↦ ⟨h, by omega⟩), hrest⟩
          · rintro ⟨h1, he', hed', hvu', hn'⟩
            refine ⟨?_, he', hed', hvu', hn'⟩
            rcases h1 with h | ⟨rfl, h⟩
            · exact Or.inl h
            · by_cases heq' : e' = e
              · subst heq'; exfalso; exact heq (congrArg Prod.fst hed')
              · exact Or.inr ⟨rfl, by omega⟩
      · intro u hu v f e'
        rw [holA u hu v f e']
        constructor
        · rintro ⟨h1, hrest⟩
          exact ⟨h1.imp id (fun ⟨h, h'⟩ ↦ ⟨h, by omega⟩), hrest⟩
        · rintro ⟨h1, he', hed', huv', hn'⟩
          refine ⟨?_, he', hed', huv', hn'⟩
          rcases h1 with h | ⟨rfl, h⟩
          · exact Or.inl h
          · by_cases heq' : e' = e
            · subst heq'; exfalso
              have h1' := congrArg Prod.fst hed'; have h2' := congrArg Prod.snd hed'
              dsimp only [u0, v0] at hlt; omega
            · exact Or.inr ⟨rfl, by omega⟩
      · intro v hv f e'
        rw [array_set!_get!_h ibA v0 v _ (by omega)]
        split_ifs with heq
        · subst heq; simp only [Option.some.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, rfl⟩; exact ⟨Or.inr ⟨rfl, by omega⟩, he, rfl, hn0⟩
          · rintro ⟨hord, he', hv', hn'⟩
            exact huniq_in f0 hf0 e he f (by omega) e' he' hn0 hn' hv'.symm
        · rw [hibA v hv f e']
          constructor
          · rintro ⟨h1, hrest⟩
            exact ⟨h1.imp id (fun ⟨h, h'⟩ ↦ ⟨h, by omega⟩), hrest⟩
          · rintro ⟨h1, he', hv', hn'⟩
            refine ⟨?_, he', hv', hn'⟩
            rcases h1 with h | ⟨rfl, h⟩
            · exact Or.inl h
            · by_cases heq' : e' = e
              · subst heq'; exact (heq hv').elim
              · exact Or.inr ⟨rfl, by omega⟩
    · have hgt : u0 < v0 := by omega
      have hlt' : ¬((triEdge fplus[f0]! e).2 < (triEdge fplus[f0]! e).1) := hlt
      simp only [hnone, ↓reduceIte, hlt']
      refine ⟨ha1, by simp [ha2], by simp [ha3], ?_, ?_, ?_⟩
      · intro u hu v f e'
        rw [houA u hu v f e']
        constructor
        · rintro ⟨h1, hrest⟩
          exact ⟨h1.imp id (fun ⟨h, h'⟩ ↦ ⟨h, by omega⟩), hrest⟩
        · rintro ⟨h1, he', hed', hvu', hn'⟩
          refine ⟨?_, he', hed', hvu', hn'⟩
          rcases h1 with h | ⟨rfl, h⟩
          · exact Or.inl h
          · by_cases heq' : e' = e
            · subst heq'; exfalso
              have h1' := congrArg Prod.fst hed'; have h2' := congrArg Prod.snd hed'
              dsimp only [u0, v0] at hgt; omega
            · exact Or.inr ⟨rfl, by omega⟩
      · intro u hu v f e'
        rw [array_set!_get!_h olA u0 u _ (by omega)]
        split_ifs with heq
        · subst heq; simp only [Option.some.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, rfl, rfl⟩
            exact ⟨Or.inr ⟨rfl, by omega⟩, he, Prod.ext rfl rfl, hgt, hn0⟩
          · rintro ⟨hord, he', hed', huv', hn'⟩
            have hfe := huniq_out_lower f (by omega) e' he' f0 hf0 e he hn' hn0
              (by rw [hed']) (by rw [hed']; exact huv') hgt
            rcases hfe with ⟨rfl, rfl⟩
            exact ⟨congrArg Prod.snd hed', rfl, rfl⟩
        · rw [holA u hu v f e']
          constructor
          · rintro ⟨h1, hrest⟩
            exact ⟨h1.imp id (fun ⟨h, h'⟩ ↦ ⟨h, by omega⟩), hrest⟩
          · rintro ⟨h1, he', hed', huv', hn'⟩
            refine ⟨?_, he', hed', huv', hn'⟩
            rcases h1 with h | ⟨rfl, h⟩
            · exact Or.inl h
            · by_cases heq' : e' = e
              · subst heq'; exfalso; exact heq (congrArg Prod.fst hed')
              · exact Or.inr ⟨rfl, by omega⟩
      · intro v hv f e'
        rw [array_set!_get!_h ibA v0 v _ (by omega)]
        split_ifs with heq
        · subst heq; simp only [Option.some.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, rfl⟩; exact ⟨Or.inr ⟨rfl, by omega⟩, he, rfl, hn0⟩
          · rintro ⟨hord, he', hv', hn'⟩
            exact huniq_in f0 hf0 e he f (by omega) e' he' hn0 hn' hv'.symm
        · rw [hibA v hv f e']
          constructor
          · rintro ⟨h1, hrest⟩
            exact ⟨h1.imp id (fun ⟨h, h'⟩ ↦ ⟨h, by omega⟩), hrest⟩
          · rintro ⟨h1, he', hv', hn'⟩
            refine ⟨?_, he', hv', hn'⟩
            rcases h1 with h | ⟨rfl, h⟩
            · exact Or.inl h
            · by_cases heq' : e' = e
              · subst heq'; exact (heq hv').elim
              · exact Or.inr ⟨rfl, by omega⟩
  · have hne_none : twins[3 * f0 + e]! ≠ none := fun h ↦ hnone (by rw [h]; rfl)
    have hnf : twins[3 * f0 + e]!.isNone = false := Bool.eq_false_iff.mpr hnone
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    refine ⟨ha1, ha2, ha3, ?_, ?_, ?_⟩
    · intro u hu v f e'
      rw [houA u hu v f e']
      constructor
      · rintro ⟨h1, hrest⟩
        exact ⟨h1.imp id (fun ⟨h, h'⟩ ↦ ⟨h, by omega⟩), hrest⟩
      · rintro ⟨h1, he', hed', hvu', hn'⟩
        refine ⟨?_, he', hed', hvu', hn'⟩
        rcases h1 with h | ⟨rfl, h⟩
        · exact Or.inl h
        · by_cases heq' : e' = e
          · subst heq'; exact (hne_none hn').elim
          · exact Or.inr ⟨rfl, by omega⟩
    · intro u hu v f e'
      rw [holA u hu v f e']
      constructor
      · rintro ⟨h1, hrest⟩
        exact ⟨h1.imp id (fun ⟨h, h'⟩ ↦ ⟨h, by omega⟩), hrest⟩
      · rintro ⟨h1, he', hed', huv', hn'⟩
        refine ⟨?_, he', hed', huv', hn'⟩
        rcases h1 with h | ⟨rfl, h⟩
        · exact Or.inl h
        · by_cases heq' : e' = e
          · subst heq'; exact (hne_none hn').elim
          · exact Or.inr ⟨rfl, by omega⟩
    · intro v hv f e'
      rw [hibA v hv f e']
      constructor
      · rintro ⟨h1, hrest⟩
        exact ⟨h1.imp id (fun ⟨h, h'⟩ ↦ ⟨h, by omega⟩), hrest⟩
      · rintro ⟨h1, he', hv', hn'⟩
        refine ⟨?_, he', hv', hn'⟩
        rcases h1 with h | ⟨rfl, h⟩
        · exact Or.inl h
        · by_cases heq' : e' = e
          · subst heq'; exact (hne_none hn').elim
          · exact Or.inr ⟨rfl, by omega⟩

private theorem scanFPlusHullM_spec {k : ℕ} {fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))}
    (hbound : ∀ f < fplus.size,
      fplus[f]!.1 < k ∧ fplus[f]!.2.1 < k ∧ fplus[f]!.2.2 < k ∧
      fplus[f]!.1 ≠ fplus[f]!.2.1 ∧ fplus[f]!.2.1 ≠ fplus[f]!.2.2 ∧ fplus[f]!.2.2 ≠ fplus[f]!.1)
    (huniq_out_upper : ∀ f₁ < fplus.size, ∀ e₁ < 3, ∀ f₂ < fplus.size, ∀ e₂ < 3,
      twins[3 * f₁ + e₁]! = none → twins[3 * f₂ + e₂]! = none →
      (triEdge fplus[f₁]! e₁).1 = (triEdge fplus[f₂]! e₂).1 →
      (triEdge fplus[f₁]! e₁).2 < (triEdge fplus[f₁]! e₁).1 →
      (triEdge fplus[f₂]! e₂).2 < (triEdge fplus[f₂]! e₂).1 →
      f₁ = f₂ ∧ e₁ = e₂)
    (huniq_out_lower : ∀ f₁ < fplus.size, ∀ e₁ < 3, ∀ f₂ < fplus.size, ∀ e₂ < 3,
      twins[3 * f₁ + e₁]! = none → twins[3 * f₂ + e₂]! = none →
      (triEdge fplus[f₁]! e₁).1 = (triEdge fplus[f₂]! e₂).1 →
      (triEdge fplus[f₁]! e₁).1 < (triEdge fplus[f₁]! e₁).2 →
      (triEdge fplus[f₂]! e₂).1 < (triEdge fplus[f₂]! e₂).2 →
      f₁ = f₂ ∧ e₁ = e₂)
    (huniq_in : ∀ f₁ < fplus.size, ∀ e₁ < 3, ∀ f₂ < fplus.size, ∀ e₂ < 3,
      twins[3 * f₁ + e₁]! = none → twins[3 * f₂ + e₂]! = none →
      (triEdge fplus[f₁]! e₁).2 = (triEdge fplus[f₂]! e₂).2 →
      f₁ = f₂ ∧ e₁ = e₂)
    {ou0 ol0 : Array (Option (ℕ × ℕ × ℕ))} {ib0 : Array (Option (ℕ × ℕ))} {af0 : Array (ℕ × ℕ)}
    (hs1 : ou0.size = k) (hs2 : ol0.size = k) (hs3 : ib0.size = k) (hs4 : af0.size = k)
    (hou0 : ∀ u < k, ou0[u]! = none) (hol0 : ∀ u < k, ol0[u]! = none)
    (hib0 : ∀ v < k, ib0[v]! = none) :
    let out := (scanFPlusHullM fplus twins ou0 ol0 ib0 af0).ret
    (scanFPlusHullM fplus twins ou0 ol0 ib0 af0).time = 4 * fplus.size ∧
    out.1.size = k ∧ out.2.1.size = k ∧ out.2.2.1.size = k ∧ out.2.2.2.size = k ∧
    (∀ u < k, ∀ v f e, out.1[u]! = some (v, f, e) ↔
      f < fplus.size ∧ e < 3 ∧ triEdge fplus[f]! e = (u, v) ∧ v < u ∧
      twins[3 * f + e]! = none) ∧
    (∀ u < k, ∀ v f e, out.2.1[u]! = some (v, f, e) ↔
      f < fplus.size ∧ e < 3 ∧ triEdge fplus[f]! e = (u, v) ∧ u < v ∧
      twins[3 * f + e]! = none) ∧
    (∀ v < k, ∀ f e, out.2.2.1[v]! = some (f, e) ↔
      f < fplus.size ∧ e < 3 ∧ (triEdge fplus[f]! e).2 = v ∧ twins[3 * f + e]! = none) ∧
    (∀ v < k, (∃ f < fplus.size, triHasVert v fplus[f]!) →
      out.2.2.2[v]!.1 < fplus.size ∧ out.2.2.2[v]!.2 < 3 ∧
      (triEdge fplus[out.2.2.2[v]!.1]! out.2.2.2[v]!.2).1 = v) := by
  have hscan : ∀ (r : ℕ) (hr : r ≤ fplus.size)
      (ou ol : Array (Option (ℕ × ℕ × ℕ))) (ib : Array (Option (ℕ × ℕ))) (af : Array (ℕ × ℕ)),
      ou.size = k → ol.size = k → ib.size = k → af.size = k →
      (∀ u < k, ∀ v f e, ou[u]! = some (v, f, e) ↔
        f < fplus.size - r ∧ e < 3 ∧ triEdge fplus[f]! e = (u, v) ∧ v < u ∧
        twins[3 * f + e]! = none) →
      (∀ u < k, ∀ v f e, ol[u]! = some (v, f, e) ↔
        f < fplus.size - r ∧ e < 3 ∧ triEdge fplus[f]! e = (u, v) ∧ u < v ∧
        twins[3 * f + e]! = none) →
      (∀ v < k, ∀ f e, ib[v]! = some (f, e) ↔
        f < fplus.size - r ∧ e < 3 ∧ (triEdge fplus[f]! e).2 = v ∧ twins[3 * f + e]! = none) →
      (∀ v < k, (∃ f < fplus.size - r, triHasVert v fplus[f]!) →
        af[v]!.1 < fplus.size ∧ af[v]!.2 < 3 ∧
        (triEdge fplus[af[v]!.1]! af[v]!.2).1 = v) →
      let out := (scanFPlusHullM.loop fplus twins r ou ol ib af).ret
      (scanFPlusHullM.loop fplus twins r ou ol ib af).time = 4 * r ∧
      out.1.size = k ∧ out.2.1.size = k ∧ out.2.2.1.size = k ∧ out.2.2.2.size = k ∧
      (∀ u < k, ∀ v f e, out.1[u]! = some (v, f, e) ↔
        f < fplus.size ∧ e < 3 ∧ triEdge fplus[f]! e = (u, v) ∧ v < u ∧
        twins[3 * f + e]! = none) ∧
      (∀ u < k, ∀ v f e, out.2.1[u]! = some (v, f, e) ↔
        f < fplus.size ∧ e < 3 ∧ triEdge fplus[f]! e = (u, v) ∧ u < v ∧
        twins[3 * f + e]! = none) ∧
      (∀ v < k, ∀ f e, out.2.2.1[v]! = some (f, e) ↔
        f < fplus.size ∧ e < 3 ∧ (triEdge fplus[f]! e).2 = v ∧ twins[3 * f + e]! = none) ∧
      (∀ v < k, (∃ f < fplus.size, triHasVert v fplus[f]!) →
        out.2.2.2[v]!.1 < fplus.size ∧ out.2.2.2[v]!.2 < 3 ∧
        (triEdge fplus[out.2.2.2[v]!.1]! out.2.2.2[v]!.2).1 = v) := by
    intro r; induction r with
    | zero =>
      intro _ ou ol ib af h1 h2 h3 h4 hou hol hib haf
      simp only [scanFPlusHullM.loop, TimeM.time_pure, TimeM.ret_pure, Nat.sub_zero, mul_zero] at *
      exact ⟨trivial, h1, h2, h3, h4, hou, hol, hib, haf⟩
    | succ r ih =>
      intro hr ou ol ib af h1 h2 h3 h4 hou hol hib haf
      set f0 := fplus.size - 1 - r
      have hf0 : f0 < fplus.size := by omega
      have htf0 := hbound f0 hf0
      have h0eq : fplus.size - (r + 1) = f0 := by omega
      have h0_ou : ∀ u < k, ∀ v f e', ou[u]! = some (v, f, e') ↔
          ((f < f0 ∨ (f = f0 ∧ e' < 0)) ∧ e' < 3 ∧ triEdge fplus[f]! e' = (u, v) ∧ v < u ∧
            twins[3 * f + e']! = none) := fun u hu v f e' ↦ by
        rw [hou u hu v f e', h0eq]; simp
      have h0_ol : ∀ u < k, ∀ v f e', ol[u]! = some (v, f, e') ↔
          ((f < f0 ∨ (f = f0 ∧ e' < 0)) ∧ e' < 3 ∧ triEdge fplus[f]! e' = (u, v) ∧ u < v ∧
            twins[3 * f + e']! = none) := fun u hu v f e' ↦ by
        rw [hol u hu v f e', h0eq]; simp
      have h0_ib : ∀ v < k, ∀ f e', ib[v]! = some (f, e') ↔
          ((f < f0 ∨ (f = f0 ∧ e' < 0)) ∧ e' < 3 ∧ (triEdge fplus[f]! e').2 = v ∧
            twins[3 * f + e']! = none) := fun v hv f e' ↦ by
        rw [hib v hv f e', h0eq]; simp
      have hu0 := updHullEdge_spec huniq_out_upper huniq_out_lower huniq_in hf0 (by omega) htf0
        h1 h2 h3 h0_ou h0_ol h0_ib
      set p1 := updHullEdge fplus twins f0 0 ou ol ib
      have hu1 := updHullEdge_spec huniq_out_upper huniq_out_lower huniq_in hf0 (by omega) htf0
        hu0.1 hu0.2.1 hu0.2.2.1 hu0.2.2.2.1 hu0.2.2.2.2.1 hu0.2.2.2.2.2
      set p2 := updHullEdge fplus twins f0 1 p1.1 p1.2.1 p1.2.2
      have hu2 := updHullEdge_spec huniq_out_upper huniq_out_lower huniq_in hf0 (by omega) htf0
        hu1.1 hu1.2.1 hu1.2.2.1 hu1.2.2.2.1 hu1.2.2.2.2.1 hu1.2.2.2.2.2
      set p3 := updHullEdge fplus twins f0 2 p2.1 p2.2.1 p2.2.2
      set af_a := af.set! fplus[f0]!.1 (f0, 0)
      set af_b := af_a.set! fplus[f0]!.2.1 (f0, 1)
      set af1 := af_b.set! fplus[f0]!.2.2 (f0, 2)
      have hsz_a : af_a.size = k := by simp [af_a, h4]
      have hsz_b : af_b.size = k := by simp [af_b, hsz_a]
      have haf1_sz : af1.size = k := by simp [af1, hsz_b]
      have haf1_spec : ∀ v < k, (∃ f < fplus.size - r, triHasVert v fplus[f]!) →
          af1[v]!.1 < fplus.size ∧ af1[v]!.2 < 3 ∧
          (triEdge fplus[af1[v]!.1]! af1[v]!.2).1 = v := by
        intro v hv hex
        have hstep1 : af1[v]! = if fplus[f0]!.2.2 = v then (f0, 2) else af_b[v]! :=
          array_set!_get!_h af_b fplus[f0]!.2.2 v (f0, 2) (hsz_b.symm ▸ hv)
        by_cases h22 : fplus[f0]!.2.2 = v
        · have heq : af1[v]! = (f0, 2) := by rw [hstep1]; simp only [h22, ↓reduceIte]
          rw [heq]; exact ⟨hf0, Nat.lt_succ_self 2, h22⟩
        · have hne22 : af1[v]! = af_b[v]! := by rw [hstep1]; simp only [h22, ↓reduceIte]
          rw [hne22]
          have hstep2 : af_b[v]! = if fplus[f0]!.2.1 = v then (f0, 1) else af_a[v]! :=
            array_set!_get!_h af_a fplus[f0]!.2.1 v (f0, 1) (hsz_a.symm ▸ hv)
          by_cases h21 : fplus[f0]!.2.1 = v
          · have heq : af_b[v]! = (f0, 1) := by rw [hstep2]; simp only [h21, ↓reduceIte]
            rw [heq]; exact ⟨hf0, Nat.lt_succ_of_lt (Nat.lt_succ_self 1), h21⟩
          · have hne21 : af_b[v]! = af_a[v]! := by rw [hstep2]; simp only [h21, ↓reduceIte]
            rw [hne21]
            have hstep3 : af_a[v]! = if fplus[f0]!.1 = v then (f0, 0) else af[v]! :=
              array_set!_get!_h af fplus[f0]!.1 v (f0, 0) (h4.symm ▸ hv)
            by_cases h11 : fplus[f0]!.1 = v
            · have heq : af_a[v]! = (f0, 0) := by rw [hstep3]; simp only [h11, ↓reduceIte]
              rw [heq]; exact ⟨hf0, Nat.zero_lt_succ 2, h11⟩
            · have hne11 : af_a[v]! = af[v]! := by rw [hstep3]; simp only [h11, ↓reduceIte]
              rw [hne11]
              obtain ⟨f, hf', htv⟩ := hex
              have hlt' : f < fplus.size - (r + 1) := by
                by_cases hfeq : f = f0
                · subst hfeq; exfalso
                  rcases htv with h | h | h
                  · exact h11 h
                  · exact h21 h
                  · exact h22 h
                · clear p1 p2 p3 hu0 hu1 hu2; omega
              exact haf v hv ⟨f, hlt', htv⟩
      have hsub1 : fplus.size - r = f0 + 1 := by omega
      have hrec := ih (by omega) p3.1 p3.2.1 p3.2.2 af1 hu2.1 hu2.2.1 hu2.2.2.1 haf1_sz
        (fun u hu v f e' ↦ by
          rw [hu2.2.2.2.1 u hu v f e', hsub1]
          constructor
          · rintro ⟨h1, he', hr⟩
            exact ⟨by rcases h1 with h | ⟨rfl, _⟩ <;> omega, he', hr⟩
          · rintro ⟨hf', he', hr⟩
            refine ⟨?_, he', hr⟩
            by_cases h : f = f0
            · exact Or.inr ⟨h, by omega⟩
            · exact Or.inl (by omega))
        (fun u hu v f e' ↦ by
          rw [hu2.2.2.2.2.1 u hu v f e', hsub1]
          constructor
          · rintro ⟨h1, he', hr⟩
            exact ⟨by rcases h1 with h | ⟨rfl, _⟩ <;> omega, he', hr⟩
          · rintro ⟨hf', he', hr⟩
            refine ⟨?_, he', hr⟩
            by_cases h : f = f0
            · exact Or.inr ⟨h, by omega⟩
            · exact Or.inl (by omega))
        (fun v hv f e' ↦ by
          rw [hu2.2.2.2.2.2 v hv f e', hsub1]
          constructor
          · rintro ⟨h1, he', hr⟩
            exact ⟨by rcases h1 with h | ⟨rfl, _⟩ <;> omega, he', hr⟩
          · rintro ⟨hf', he', hr⟩
            refine ⟨?_, he', hr⟩
            by_cases h : f = f0
            · exact Or.inr ⟨h, by omega⟩
            · exact Or.inl (by omega))
        haf1_spec
      simp only [scanFPlusHullM.loop, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      refine ⟨?_, hrec.2⟩
      have hre : (scanFPlusHullM.loop fplus twins r p3.1 p3.2.1 p3.2.2 af1).time = 4 * r := hrec.1
      change 4 + (scanFPlusHullM.loop fplus twins r p3.1 p3.2.1 p3.2.2 af1).time = 4 * (r + 1)
      rw [hre]; omega
  exact hscan fplus.size le_rfl ou0 ol0 ib0 af0 hs1 hs2 hs3 hs4
    (fun u hu _ _ _ ↦ by rw [hou0 u hu]; simp)
    (fun u hu _ _ _ ↦ by rw [hol0 u hu]; simp)
    (fun v hv _ _ ↦ by rw [hib0 v hv]; simp)
    (fun _ _ ⟨_, h, _⟩ ↦ by omega)

private theorem walkUpperHullM_spec {k : ℕ} {fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))} {ou : Array (Option (ℕ × ℕ × ℕ))}
    (hk3 : 3 ≤ k)
    (hou_iff : ∀ u < k, ∀ v f e, ou[u]! = some (v, f, e) ↔
      f < fplus.size ∧ e < 3 ∧ triEdge fplus[f]! e = (u, v) ∧ v < u ∧ twins[3 * f + e]! = none)
    (hstep : ∀ cur, 0 < cur → cur < k →
      (cur = k - 1 ∨ ∃ f_in < fplus.size, ∃ e_in < 3,
        (triEdge fplus[f_in]! e_in).2 = cur ∧ cur < (triEdge fplus[f_in]! e_in).1 ∧
        twins[3 * f_in + e_in]! = none) →
      ∃ v f e, ou[cur]! = some (v, f, e)) :
    let out := (walkUpperHullM ou k (k - 1) #[]).ret
    (walkUpperHullM ou k (k - 1) #[]).time ≤ k ∧
    0 < out.size ∧
    out.size ≤ k - 1 ∧
    out[0]!.u = k - 1 ∧
    out[out.size - 1]!.v = 0 ∧
    (∀ j < out.size, out[j]!.v < out[j]!.u ∧ out[j]!.u < k ∧
      out[j]!.face < fplus.size ∧ out[j]!.edge < 3 ∧
      triEdge fplus[out[j]!.face]! out[j]!.edge = (out[j]!.u, out[j]!.v) ∧
      twins[3 * out[j]!.face + out[j]!.edge]! = none) ∧
    (∀ j, j + 1 < out.size → out[j]!.v = out[j + 1]!.u) := by
  have hwalk : ∀ (fuel cur : ℕ) (acc : Array HullEdge),
      cur < k → cur < fuel →
      (cur = k - 1 ∨ ∃ f_in < fplus.size, ∃ e_in < 3,
        (triEdge fplus[f_in]! e_in).2 = cur ∧ cur < (triEdge fplus[f_in]! e_in).1 ∧
        twins[3 * f_in + e_in]! = none) →
      (acc.size = 0 → cur = k - 1) →
      (0 < acc.size → acc[0]!.u = k - 1 ∧ acc[acc.size - 1]!.v = cur) →
      (∀ j < acc.size, acc[j]!.v < acc[j]!.u ∧ acc[j]!.u < k ∧
        acc[j]!.face < fplus.size ∧ acc[j]!.edge < 3 ∧
        triEdge fplus[acc[j]!.face]! acc[j]!.edge = (acc[j]!.u, acc[j]!.v) ∧
        twins[3 * acc[j]!.face + acc[j]!.edge]! = none) →
      (∀ j, j + 1 < acc.size → acc[j]!.v = acc[j + 1]!.u) →
      let out := (walkUpperHullM ou fuel cur acc).ret
      (walkUpperHullM ou fuel cur acc).time ≤ fuel ∧
      0 < out.size ∧ out.size ≤ acc.size + cur ∧
      out[0]!.u = k - 1 ∧ out[out.size - 1]!.v = 0 ∧
      (∀ j < out.size, out[j]!.v < out[j]!.u ∧ out[j]!.u < k ∧
        out[j]!.face < fplus.size ∧ out[j]!.edge < 3 ∧
        triEdge fplus[out[j]!.face]! out[j]!.edge = (out[j]!.u, out[j]!.v) ∧
        twins[3 * out[j]!.face + out[j]!.edge]! = none) ∧
      (∀ j, j + 1 < out.size → out[j]!.v = out[j + 1]!.u) := by
    intro fuel; induction fuel with
    | zero => intro cur _ _ hcf; omega
    | succ fuel ih =>
      intro cur acc hcur hcf hreach hacc0 hacc_pos hacc_ed hacc_adj
      simp only [walkUpperHullM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      by_cases hcur0 : cur = 0
      · subst hcur0
        simp only [↓reduceIte, TimeM.time_pure, TimeM.ret_pure]
        have hpos_sz : 0 < acc.size := by by_contra h0; have := hacc0 (by omega); omega
        have hap := hacc_pos hpos_sz
        exact ⟨by omega, hpos_sz, by omega, hap.1, hap.2, hacc_ed, hacc_adj⟩
      · simp only [hcur0, ↓reduceIte]
        obtain ⟨v, f, e, hou_eq⟩ := hstep cur (by omega) hcur hreach
        rw [hou_eq]; dsimp only
        have hsp := (hou_iff cur hcur v f e).mp hou_eq
        set he_rec : HullEdge := { u := cur, v, face := f, edge := e }
        set acc' := acc.push he_rec
        have hsz' : acc'.size = acc.size + 1 := Array.size_push ..
        have hacc'_pos : 0 < acc'.size → acc'[0]!.u = k - 1 ∧ acc'[acc'.size - 1]!.v = v := by
          intro _
          constructor
          · by_cases ha0 : acc.size = 0
            · have : acc'[0]! = he_rec := by
                rw [getElem!_pos acc' 0 (by omega)]
                simp only [acc', ← ha0, Array.getElem_push_eq]
              rw [this]; exact hacc0 ha0
            · rw [getElem!_pos acc' 0 (by omega), Array.getElem_push_lt (by omega),
                ← getElem!_pos acc 0 (by omega)]
              exact (hacc_pos (by omega)).1
          · rw [getElem!_pos acc' (acc'.size - 1) (by omega)]
            have hidx : acc'.size - 1 = acc.size := by omega
            simp only [acc', hidx, Array.getElem_push_eq]; rfl
        have hacc'_ed : ∀ j < acc'.size, acc'[j]!.v < acc'[j]!.u ∧ acc'[j]!.u < k ∧
            acc'[j]!.face < fplus.size ∧ acc'[j]!.edge < 3 ∧
            triEdge fplus[acc'[j]!.face]! acc'[j]!.edge = (acc'[j]!.u, acc'[j]!.v) ∧
            twins[3 * acc'[j]!.face + acc'[j]!.edge]! = none := by
          intro j hj
          rw [getElem!_pos acc' j hj]; rw [Array.size_push] at hj
          by_cases hlt : j < acc.size
          · rw [Array.getElem_push_lt hlt, ← getElem!_pos acc j hlt]; exact hacc_ed j hlt
          · have heq : j = acc.size := by omega
            subst heq; simp only [acc', Array.getElem_push_eq]
            exact ⟨hsp.2.2.2.1, hcur, hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.2⟩
        have hacc'_adj : ∀ j, j + 1 < acc'.size → acc'[j]!.v = acc'[j + 1]!.u := by
          intro j hj
          by_cases hlt : j + 1 < acc.size
          · rw [getElem!_pos acc' j (by omega), Array.getElem_push_lt (by omega),
              ← getElem!_pos acc j (by omega),
              getElem!_pos acc' (j + 1) (by omega), Array.getElem_push_lt hlt,
              ← getElem!_pos acc (j + 1) hlt]
            exact hacc_adj j hlt
          · have heq : j + 1 = acc.size := by omega
            rw [getElem!_pos acc' j (by omega), Array.getElem_push_lt (by omega),
              ← getElem!_pos acc j (by omega), getElem!_pos acc' (j + 1) (by omega)]
            simp only [acc', heq, Array.getElem_push_eq]
            have hidx : j = acc.size - 1 := by omega
            rw [hidx]; exact (hacc_pos (by omega)).2
        have hrec := ih v acc' (by omega) (by omega)
          (Or.inr ⟨f, hsp.1, e, hsp.2.1, by rw [hsp.2.2.1], by rw [hsp.2.2.1]; exact hsp.2.2.2.1,
            hsp.2.2.2.2⟩)
          (by intro h; simp [acc'] at h) hacc'_pos hacc'_ed hacc'_adj
        have h1 : (walkUpperHullM ou fuel v acc').time ≤ fuel := hrec.1
        have h3 : (walkUpperHullM ou fuel v acc').ret.size ≤ acc'.size + v := hrec.2.2.1
        exact ⟨by omega, hrec.2.1, le_trans h3 (by rw [hsz']; omega), hrec.2.2.2⟩
  simpa using hwalk k (k - 1) #[] (by omega) (by omega) (Or.inl rfl)
    (fun _ ↦ rfl) (fun h ↦ by simp at h) (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h)

private theorem walkLowerHullM_spec {k : ℕ} {fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))} {ol : Array (Option (ℕ × ℕ × ℕ))}
    (hk3 : 3 ≤ k)
    (htri_lt : ∀ f < fplus.size, ∀ e < 3,
      (triEdge fplus[f]! e).1 < k ∧ (triEdge fplus[f]! e).2 < k ∧
      (triEdge fplus[f]! e).1 ≠ (triEdge fplus[f]! e).2)
    (hol_iff : ∀ u < k, ∀ v f e, ol[u]! = some (v, f, e) ↔
      f < fplus.size ∧ e < 3 ∧ triEdge fplus[f]! e = (u, v) ∧ u < v ∧ twins[3 * f + e]! = none)
    (hstep : ∀ cur, cur < k - 1 →
      (cur = 0 ∨ ∃ f_in < fplus.size, ∃ e_in < 3,
        (triEdge fplus[f_in]! e_in).2 = cur ∧ (triEdge fplus[f_in]! e_in).1 < cur ∧
        twins[3 * f_in + e_in]! = none) →
      ∃ v f e, ol[cur]! = some (v, f, e)) :
    let out := (walkLowerHullM k ol k 0 #[]).ret
    (walkLowerHullM k ol k 0 #[]).time ≤ k ∧
    0 < out.size ∧
    out.size ≤ k - 1 ∧
    out[0]!.u = 0 ∧
    out[out.size - 1]!.v = k - 1 ∧
    (∀ j < out.size, out[j]!.u < out[j]!.v ∧ out[j]!.v < k ∧
      out[j]!.face < fplus.size ∧ out[j]!.edge < 3 ∧
      triEdge fplus[out[j]!.face]! out[j]!.edge = (out[j]!.u, out[j]!.v) ∧
      twins[3 * out[j]!.face + out[j]!.edge]! = none) ∧
    (∀ j, j + 1 < out.size → out[j]!.v = out[j + 1]!.u) := by
  have hwalk : ∀ (fuel cur : ℕ) (acc : Array HullEdge),
      cur < k → k - 1 - cur < fuel →
      (cur = 0 ∨ ∃ f_in < fplus.size, ∃ e_in < 3,
        (triEdge fplus[f_in]! e_in).2 = cur ∧ (triEdge fplus[f_in]! e_in).1 < cur ∧
        twins[3 * f_in + e_in]! = none) →
      (acc.size = 0 → cur = 0) →
      (0 < acc.size → acc[0]!.u = 0 ∧ acc[acc.size - 1]!.v = cur) →
      (∀ j < acc.size, acc[j]!.u < acc[j]!.v ∧ acc[j]!.v < k ∧
        acc[j]!.face < fplus.size ∧ acc[j]!.edge < 3 ∧
        triEdge fplus[acc[j]!.face]! acc[j]!.edge = (acc[j]!.u, acc[j]!.v) ∧
        twins[3 * acc[j]!.face + acc[j]!.edge]! = none) →
      (∀ j, j + 1 < acc.size → acc[j]!.v = acc[j + 1]!.u) →
      let out := (walkLowerHullM k ol fuel cur acc).ret
      (walkLowerHullM k ol fuel cur acc).time ≤ fuel ∧
      0 < out.size ∧ out.size ≤ acc.size + (k - 1 - cur) ∧
      out[0]!.u = 0 ∧ out[out.size - 1]!.v = k - 1 ∧
      (∀ j < out.size, out[j]!.u < out[j]!.v ∧ out[j]!.v < k ∧
        out[j]!.face < fplus.size ∧ out[j]!.edge < 3 ∧
        triEdge fplus[out[j]!.face]! out[j]!.edge = (out[j]!.u, out[j]!.v) ∧
        twins[3 * out[j]!.face + out[j]!.edge]! = none) ∧
      (∀ j, j + 1 < out.size → out[j]!.v = out[j + 1]!.u) := by
    intro fuel; induction fuel with
    | zero => intro cur _ _ hcf; omega
    | succ fuel ih =>
      intro cur acc hcur hcf hreach hacc0 hacc_pos hacc_ed hacc_adj
      simp only [walkLowerHullM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      by_cases hcurk : cur = k - 1
      · simp only [hcurk, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure]
        have hpos_sz : 0 < acc.size := by by_contra h0; have := hacc0 (by omega); omega
        have hap := hacc_pos hpos_sz
        exact ⟨by omega, hpos_sz, by omega, hap.1, by rw [hap.2, hcurk], hacc_ed, hacc_adj⟩
      · simp only [hcurk, ↓reduceIte]
        obtain ⟨v, f, e, hol_eq⟩ := hstep cur (by omega) hreach
        rw [hol_eq]; dsimp only
        have hsp := (hol_iff cur hcur v f e).mp hol_eq
        have hv_lt : v < k := by
          have h := htri_lt f hsp.1 e hsp.2.1; rw [hsp.2.2.1] at h; exact h.2.1
        set he_rec : HullEdge := { u := cur, v, face := f, edge := e }
        set acc' := acc.push he_rec
        have hsz' : acc'.size = acc.size + 1 := Array.size_push ..
        have hacc'_pos : 0 < acc'.size → acc'[0]!.u = 0 ∧ acc'[acc'.size - 1]!.v = v := by
          intro _
          constructor
          · by_cases ha0 : acc.size = 0
            · have : acc'[0]! = he_rec := by
                rw [getElem!_pos acc' 0 (by omega)]
                simp only [acc', ← ha0, Array.getElem_push_eq]
              rw [this]; exact hacc0 ha0
            · rw [getElem!_pos acc' 0 (by omega), Array.getElem_push_lt (by omega),
                ← getElem!_pos acc 0 (by omega)]
              exact (hacc_pos (by omega)).1
          · rw [getElem!_pos acc' (acc'.size - 1) (by omega)]
            have hidx : acc'.size - 1 = acc.size := by omega
            simp only [acc', hidx, Array.getElem_push_eq]; rfl
        have hacc'_ed : ∀ j < acc'.size, acc'[j]!.u < acc'[j]!.v ∧ acc'[j]!.v < k ∧
            acc'[j]!.face < fplus.size ∧ acc'[j]!.edge < 3 ∧
            triEdge fplus[acc'[j]!.face]! acc'[j]!.edge = (acc'[j]!.u, acc'[j]!.v) ∧
            twins[3 * acc'[j]!.face + acc'[j]!.edge]! = none := by
          intro j hj
          rw [getElem!_pos acc' j hj]; rw [Array.size_push] at hj
          by_cases hlt : j < acc.size
          · rw [Array.getElem_push_lt hlt, ← getElem!_pos acc j hlt]; exact hacc_ed j hlt
          · have heq : j = acc.size := by omega
            subst heq; simp only [acc', Array.getElem_push_eq]
            exact ⟨hsp.2.2.2.1, hv_lt, hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.2⟩
        have hacc'_adj : ∀ j, j + 1 < acc'.size → acc'[j]!.v = acc'[j + 1]!.u := by
          intro j hj
          by_cases hlt : j + 1 < acc.size
          · rw [getElem!_pos acc' j (by omega), Array.getElem_push_lt (by omega),
              ← getElem!_pos acc j (by omega),
              getElem!_pos acc' (j + 1) (by omega), Array.getElem_push_lt hlt,
              ← getElem!_pos acc (j + 1) hlt]
            exact hacc_adj j hlt
          · have heq : j + 1 = acc.size := by omega
            rw [getElem!_pos acc' j (by omega), Array.getElem_push_lt (by omega),
              ← getElem!_pos acc j (by omega), getElem!_pos acc' (j + 1) (by omega)]
            simp only [acc', heq, Array.getElem_push_eq]
            have hidx : j = acc.size - 1 := by omega
            rw [hidx]; exact (hacc_pos (by omega)).2
        have hcf' : k - 1 - v < fuel := by clear hreach; omega
        have hrec := ih v acc' hv_lt hcf'
          (Or.inr ⟨f, hsp.1, e, hsp.2.1, by rw [hsp.2.2.1], by rw [hsp.2.2.1]; exact hsp.2.2.2.1,
            hsp.2.2.2.2⟩)
          (by intro h; simp [acc'] at h) hacc'_pos hacc'_ed hacc'_adj
        have h1 : (walkLowerHullM k ol fuel v acc').time ≤ fuel := hrec.1
        have h3 : (walkLowerHullM k ol fuel v acc').ret.size ≤ acc'.size + (k - 1 - v) :=
          hrec.2.2.1
        have hcv : cur < v := hsp.2.2.2.1
        exact ⟨by clear hreach hrec; omega, hrec.2.1,
          le_trans h3 (by rw [hsz']; clear hreach hrec; omega), hrec.2.2.2⟩
  simpa using hwalk k 0 #[] (by omega) (by omega) (Or.inl rfl)
    (fun _ ↦ rfl) (fun h ↦ by simp at h) (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h)

private theorem partUpper_aux {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))} {upper : Array HullEdge}
    (hHull : IsPerturbedLowerHull R tris)
    (hnoncol : ∃ i < R.size, ∃ j < R.size, ∃ l < R.size,
      cross2D (dual2D R[i]!) (dual2D R[j]!) (dual2D R[l]!) ≠ 0)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    (hf_mem : ∀ t ∈ tris.toList,
      0 < cross2D (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!) →
      ∃ f < fplus.size, fplus[f]! = t)
    (htw_none : ∀ f < fplus.size, ∀ e < 3, twins[3 * f + e]! = none →
      ∀ f' < fplus.size, ∀ e' < 3,
        triEdge fplus[f']! e' ≠ ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1))
    (htri_lt : ∀ f < fplus.size, ∀ e < 3,
      (triEdge fplus[f]! e).1 < R.size ∧ (triEdge fplus[f]! e).2 < R.size ∧
      (triEdge fplus[f]! e).1 ≠ (triEdge fplus[f]! e).2)
    (huniq_out_upper : ∀ f₁ < fplus.size, ∀ e₁ < 3, ∀ f₂ < fplus.size, ∀ e₂ < 3,
      twins[3 * f₁ + e₁]! = none → twins[3 * f₂ + e₂]! = none →
      (triEdge fplus[f₁]! e₁).1 = (triEdge fplus[f₂]! e₂).1 →
      (triEdge fplus[f₁]! e₁).2 < (triEdge fplus[f₁]! e₁).1 →
      (triEdge fplus[f₂]! e₂).2 < (triEdge fplus[f₂]! e₂).1 → f₁ = f₂ ∧ e₁ = e₂)
    (hex_in_of_out : ∀ v < R.size, ∀ f_out < fplus.size, ∀ e_out < 3,
      (triEdge fplus[f_out]! e_out).1 = v → twins[3 * f_out + e_out]! = none →
      ∃ f_in < fplus.size, ∃ e_in < 3,
        (triEdge fplus[f_in]! e_in).2 = v ∧ twins[3 * f_in + e_in]! = none)
    (hU_pos : 0 < upper.size) (hU0 : upper[0]!.u = R.size - 1)
    (hU_end : upper[upper.size - 1]!.v = 0)
    (hU_ed : ∀ j < upper.size, upper[j]!.v < upper[j]!.u ∧ upper[j]!.u < R.size ∧
      upper[j]!.face < fplus.size ∧ upper[j]!.edge < 3 ∧
      triEdge fplus[upper[j]!.face]! upper[j]!.edge = (upper[j]!.u, upper[j]!.v) ∧
      twins[3 * upper[j]!.face + upper[j]!.edge]! = none)
    (hU_adj : ∀ j, j + 1 < upper.size → upper[j]!.v = upper[j + 1]!.u)
    (d f e : ℕ) (hf : f < fplus.size) (he : e < 3) (hn : twins[3 * f + e]! = none)
    (hlt : (triEdge fplus[f]! e).2 < (triEdge fplus[f]! e).1)
    (hd : R.size - 1 - (triEdge fplus[f]! e).1 ≤ d) :
    ∃ j < upper.size, upper[j]!.face = f ∧ upper[j]!.edge = e := by
  induction d generalizing f e with
  | zero =>
    have hu : (triEdge fplus[f]! e).1 = R.size - 1 := by
      have hlt' := htri_lt f hf e he; omega
    have h0 := hU_ed 0 hU_pos
    have hfe := huniq_out_upper f hf e he upper[0]!.face h0.2.2.1 upper[0]!.edge h0.2.2.2.1
      hn h0.2.2.2.2.2 (by rw [h0.2.2.2.2.1, hu, hU0]) hlt (by rw [h0.2.2.2.2.1]; exact h0.1)
    exact ⟨0, hU_pos, hfe.1.symm, hfe.2.symm⟩
  | succ d ih =>
    set u := (triEdge fplus[f]! e).1
    set v := (triEdge fplus[f]! e).2
    have hu_lt : u < R.size := (htri_lt f hf e he).1
    by_cases huk : u = R.size - 1
    · exact ih f e hf he hn hlt (by omega)
    · obtain ⟨fi, hfi, ei, hei, hvi, hni⟩ := hex_in_of_out u hu_lt f hf e he rfl hn
      set u' := (triEdge fplus[fi]! ei).1
      have hu'_gt : u < u' := by
        have hu'_ne : u' ≠ u := by
          have hlt' := htri_lt fi hfi ei hei; dsimp only [u']; omega
        by_contra hle
        exact unpertHull_no_switch_interior hHull hnoncol hf_in hf_pos hf_mem htw_none
          (u := u') (v := u) (w := v) hfi hei hf he hni hn (Prod.ext rfl hvi) (Prod.ext rfl rfl)
          (by omega) (by omega) (Or.inr ⟨by omega, hlt⟩)
      obtain ⟨j, hj, hfj, hej⟩ := ih fi ei hfi hei hni (by rw [hvi]; exact hu'_gt) (by omega)
      have hsp_j := hU_ed j hj
      have hvj : upper[j]!.v = u := by
        have h := hsp_j.2.2.2.2.1
        rw [hfj, hej] at h
        exact (congrArg Prod.snd h).symm.trans hvi
      have hj1 : j + 1 < upper.size := by
        by_contra hge
        have heq : j = upper.size - 1 := by omega
        rw [heq] at hvj; omega
      have hu_next : upper[j + 1]!.u = u := (hU_adj j hj1).symm.trans hvj
      have hsp_n := hU_ed (j + 1) hj1
      have hfe := huniq_out_upper f hf e he upper[j + 1]!.face hsp_n.2.2.1
        upper[j + 1]!.edge hsp_n.2.2.2.1 hn hsp_n.2.2.2.2.2
        (by rw [hsp_n.2.2.2.2.1, hu_next]) hlt (by rw [hsp_n.2.2.2.2.1]; exact hsp_n.1)
      exact ⟨j + 1, hj1, hfe.1.symm, hfe.2.symm⟩

private theorem partLower_aux {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))} {lower : Array HullEdge}
    (hHull : IsPerturbedLowerHull R tris)
    (hnoncol : ∃ i < R.size, ∃ j < R.size, ∃ l < R.size,
      cross2D (dual2D R[i]!) (dual2D R[j]!) (dual2D R[l]!) ≠ 0)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    (hf_mem : ∀ t ∈ tris.toList,
      0 < cross2D (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!) →
      ∃ f < fplus.size, fplus[f]! = t)
    (htw_none : ∀ f < fplus.size, ∀ e < 3, twins[3 * f + e]! = none →
      ∀ f' < fplus.size, ∀ e' < 3,
        triEdge fplus[f']! e' ≠ ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1))
    (htri_lt : ∀ f < fplus.size, ∀ e < 3,
      (triEdge fplus[f]! e).1 < R.size ∧ (triEdge fplus[f]! e).2 < R.size ∧
      (triEdge fplus[f]! e).1 ≠ (triEdge fplus[f]! e).2)
    (huniq_out_lower : ∀ f₁ < fplus.size, ∀ e₁ < 3, ∀ f₂ < fplus.size, ∀ e₂ < 3,
      twins[3 * f₁ + e₁]! = none → twins[3 * f₂ + e₂]! = none →
      (triEdge fplus[f₁]! e₁).1 = (triEdge fplus[f₂]! e₂).1 →
      (triEdge fplus[f₁]! e₁).1 < (triEdge fplus[f₁]! e₁).2 →
      (triEdge fplus[f₂]! e₂).1 < (triEdge fplus[f₂]! e₂).2 → f₁ = f₂ ∧ e₁ = e₂)
    (hex_in_of_out : ∀ v < R.size, ∀ f_out < fplus.size, ∀ e_out < 3,
      (triEdge fplus[f_out]! e_out).1 = v → twins[3 * f_out + e_out]! = none →
      ∃ f_in < fplus.size, ∃ e_in < 3,
        (triEdge fplus[f_in]! e_in).2 = v ∧ twins[3 * f_in + e_in]! = none)
    (hL_pos : 0 < lower.size) (hL0 : lower[0]!.u = 0)
    (hL_end : lower[lower.size - 1]!.v = R.size - 1)
    (hL_ed : ∀ j < lower.size, lower[j]!.u < lower[j]!.v ∧ lower[j]!.v < R.size ∧
      lower[j]!.face < fplus.size ∧ lower[j]!.edge < 3 ∧
      triEdge fplus[lower[j]!.face]! lower[j]!.edge = (lower[j]!.u, lower[j]!.v) ∧
      twins[3 * lower[j]!.face + lower[j]!.edge]! = none)
    (hL_adj : ∀ j, j + 1 < lower.size → lower[j]!.v = lower[j + 1]!.u)
    (d f e : ℕ) (hf : f < fplus.size) (he : e < 3) (hn : twins[3 * f + e]! = none)
    (hlt : (triEdge fplus[f]! e).1 < (triEdge fplus[f]! e).2)
    (hd : (triEdge fplus[f]! e).1 ≤ d) :
    ∃ j < lower.size, lower[j]!.face = f ∧ lower[j]!.edge = e := by
  induction d generalizing f e with
  | zero =>
    have hu : (triEdge fplus[f]! e).1 = 0 := by omega
    have h0 := hL_ed 0 hL_pos
    have hfe := huniq_out_lower f hf e he lower[0]!.face h0.2.2.1 lower[0]!.edge h0.2.2.2.1
      hn h0.2.2.2.2.2 (by rw [h0.2.2.2.2.1, hu, hL0]) hlt (by rw [h0.2.2.2.2.1]; exact h0.1)
    exact ⟨0, hL_pos, hfe.1.symm, hfe.2.symm⟩
  | succ d ih =>
    set u := (triEdge fplus[f]! e).1
    set v := (triEdge fplus[f]! e).2
    have hu_lt : u < R.size := (htri_lt f hf e he).1
    have hv_lt : v < R.size := (htri_lt f hf e he).2.1
    by_cases hu0 : u = 0
    · exact ih f e hf he hn hlt (by omega)
    · obtain ⟨fi, hfi, ei, hei, hvi, hni⟩ := hex_in_of_out u hu_lt f hf e he rfl hn
      set u' := (triEdge fplus[fi]! ei).1
      have hu'_lt : u' < u := by
        have hu'_ne : u' ≠ u := by
          have hlt' := htri_lt fi hfi ei hei; dsimp only [u']; omega
        by_contra hge
        exact unpertHull_no_switch_interior hHull hnoncol hf_in hf_pos hf_mem htw_none
          (u := u') (v := u) (w := v) hfi hei hf he hni hn (Prod.ext rfl hvi) (Prod.ext rfl rfl)
          (by omega) (by omega) (Or.inl ⟨by omega, hlt⟩)
      obtain ⟨j, hj, hfj, hej⟩ := ih fi ei hfi hei hni (by rw [hvi]; exact hu'_lt) (by omega)
      have hsp_j := hL_ed j hj
      have hvj : lower[j]!.v = u := by
        have h := hsp_j.2.2.2.2.1
        rw [hfj, hej] at h
        exact (congrArg Prod.snd h).symm.trans hvi
      have hj1 : j + 1 < lower.size := by
        by_contra hge
        have heq : j = lower.size - 1 := by omega
        rw [heq] at hvj; omega
      have hu_next : lower[j + 1]!.u = u := (hL_adj j hj1).symm.trans hvj
      have hsp_n := hL_ed (j + 1) hj1
      have hfe := huniq_out_lower f hf e he lower[j + 1]!.face hsp_n.2.2.1
        lower[j + 1]!.edge hsp_n.2.2.2.1 hn hsp_n.2.2.2.2.2
        (by rw [hsp_n.2.2.2.2.1, hu_next]) hlt (by rw [hsp_n.2.2.2.2.1]; exact hsp_n.1)
      exact ⟨j + 1, hj1, hfe.1.symm, hfe.2.symm⟩

/-- **Specification of `extractHullChainsM`**: runs in `≤ 6 * R.size + 4 * fplus.size` ticks,
extracts strictly monotone upper-hull (`k - 1 = u_0 > ... > u_p = 0`) and lower-hull
(`0 = l_0 < ... < l_q = k - 1`) chains partitioning all unmatched Type F+ half-edges, and populates
`inBdy` and `anyFace` for every site `v < R.size`. -/
theorem extractHullChainsM_spec {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))}
    (hHull : IsPerturbedLowerHull R tris)
    (hnoncol : ∃ i < R.size, ∃ j < R.size, ∃ l < R.size,
      cross2D (dual2D R[i]!) (dual2D R[j]!) (dual2D R[l]!) ≠ 0)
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
          triEdge fplus[f']! e' ≠ ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1))) :
    let hc := (extractHullChainsM R.size fplus twins).ret
    (extractHullChainsM R.size fplus twins).time ≤ 6 * R.size + 4 * fplus.size ∧
    -- Upper chain structure (`k - 1 = u_0 > u_1 > ... > u_p = 0`):
    0 < hc.upper.size ∧
    hc.upper.size ≤ R.size - 1 ∧
    hc.upper[0]!.u = R.size - 1 ∧
    hc.upper[hc.upper.size - 1]!.v = 0 ∧
    (∀ j < hc.upper.size,
      hc.upper[j]!.v < hc.upper[j]!.u ∧ hc.upper[j]!.u < R.size ∧
      hc.upper[j]!.face < fplus.size ∧ hc.upper[j]!.edge < 3 ∧
      triEdge fplus[hc.upper[j]!.face]! hc.upper[j]!.edge = (hc.upper[j]!.u, hc.upper[j]!.v) ∧
      twins[3 * hc.upper[j]!.face + hc.upper[j]!.edge]! = none) ∧
    (∀ j, j + 1 < hc.upper.size → hc.upper[j]!.v = hc.upper[j + 1]!.u) ∧
    -- Lower chain structure (`0 = l_0 < l_1 < ... < l_q = k - 1`):
    0 < hc.lower.size ∧
    hc.lower.size ≤ R.size - 1 ∧
    hc.lower[0]!.u = 0 ∧
    hc.lower[hc.lower.size - 1]!.v = R.size - 1 ∧
    (∀ j < hc.lower.size,
      hc.lower[j]!.u < hc.lower[j]!.v ∧ hc.lower[j]!.v < R.size ∧
      hc.lower[j]!.face < fplus.size ∧ hc.lower[j]!.edge < 3 ∧
      triEdge fplus[hc.lower[j]!.face]! hc.lower[j]!.edge = (hc.lower[j]!.u, hc.lower[j]!.v) ∧
      twins[3 * hc.lower[j]!.face + hc.lower[j]!.edge]! = none) ∧
    (∀ j, j + 1 < hc.lower.size → hc.lower[j]!.v = hc.lower[j + 1]!.u) ∧
    -- Exact unmatched half-edge partition & `inBdy`/`anyFace` invariants:
    (∀ f < fplus.size, ∀ e < 3, twins[3 * f + e]! = none →
      (∃ j < hc.upper.size, hc.upper[j]!.face = f ∧ hc.upper[j]!.edge = e) ∨
      (∃ j < hc.lower.size, hc.lower[j]!.face = f ∧ hc.lower[j]!.edge = e)) ∧
    hc.inBdy.size = R.size ∧
    (∀ v < R.size,
      (∀ f e, hc.inBdy[v]! = some (f, e) ↔
        f < fplus.size ∧ e < 3 ∧ (triEdge fplus[f]! e).2 = v ∧ twins[3 * f + e]! = none) ∧
      (hc.inBdy[v]! = none ↔
        ∀ f < fplus.size, ∀ e < 3, (triEdge fplus[f]! e).2 = v → twins[3 * f + e]! ≠ none)) ∧
    hc.anyFace.size = R.size ∧
    (∀ v < R.size,
      hc.anyFace[v]!.1 < fplus.size ∧ hc.anyFace[v]!.2 < 3 ∧
      (triEdge fplus[hc.anyFace[v]!.1]! hc.anyFace[v]!.2).1 = v) := by
  have hk3 : 3 ≤ R.size := hHull.1
  have htri_lt : ∀ f < fplus.size, ∀ e < 3,
      (triEdge fplus[f]! e).1 < R.size ∧ (triEdge fplus[f]! e).2 < R.size ∧
      (triEdge fplus[f]! e).1 ≠ (triEdge fplus[f]! e).2 := fun f hf e he ↦ by
    have htf := hHull.2.2.2.2.2.1 fplus[f]! (hf_in f hf)
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;>
      exact ⟨by simp [triEdge_eq]; omega, by simp [triEdge_eq]; omega, by simp [triEdge_eq]; omega⟩
  have hnoncol0k : ∃ i < R.size,
      cross2D (dual2D R[0]!) (dual2D R[R.size - 1]!) (dual2D R[i]!) ≠ 0 := by
    by_contra hall; push Not at hall
    obtain ⟨i, hi, j, hj, l, hl, hnz⟩ := hnoncol
    have h0k : (dual2D R[0]!).1 < (dual2D R[R.size - 1]!).1 := by
      have h := hHull.2.1 0 (R.size - 1) (by simpa using (by omega : 0 < R.size))
        (by simpa using (by omega : R.size - 1 < R.size)) (by omega)
      simp only [Array.getElem_toList] at h
      rw [← getElem!_pos R 0 (by omega), ← getElem!_pos R (R.size - 1) (by omega)] at h
      simp only [dual2D_eq]; linarith [h.2]
    have htri : ((dual2D R[R.size - 1]!).1 - (dual2D R[0]!).1) *
        cross2D (dual2D R[i]!) (dual2D R[j]!) (dual2D R[l]!) =
        ((dual2D R[l]!).1 - (dual2D R[j]!).1) *
          cross2D (dual2D R[0]!) (dual2D R[R.size - 1]!) (dual2D R[i]!) +
        ((dual2D R[i]!).1 - (dual2D R[l]!).1) *
          cross2D (dual2D R[0]!) (dual2D R[R.size - 1]!) (dual2D R[j]!) +
        ((dual2D R[j]!).1 - (dual2D R[i]!).1) *
          cross2D (dual2D R[0]!) (dual2D R[R.size - 1]!) (dual2D R[l]!) := by
      simp only [cross2D_eq]; ring
    rw [hall i hi, hall j hj, hall l hl] at htri
    have h0 : ((dual2D R[R.size - 1]!).1 - (dual2D R[0]!).1) *
        cross2D (dual2D R[i]!) (dual2D R[j]!) (dual2D R[l]!) = 0 := by linarith
    exact hnz ((mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (ne_of_gt h0k)))
  have htw_fwd : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      f' < fplus.size ∧ e' < 3 ∧
      triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1) :=
    fun f hf e he f' e' h ↦ (htw f hf e he).1 f' e' |>.mp h
  have htw_symm : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      twins[3 * f' + e']! = some (f, e) := fun f hf e he f' e' h ↦ by
    have h1 := htw_fwd f hf e he f' e' h
    exact (htw f' h1.1 e' h1.2.1).1 f e |>.mpr ⟨hf, he, by rw [h1.2.2]⟩
  have htw_none : ∀ f < fplus.size, ∀ e < 3, twins[3 * f + e]! = none →
      ∀ f' < fplus.size, ∀ e' < 3,
        triEdge fplus[f']! e' ≠ ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1) :=
    fun f hf e he h ↦ (htw f hf e he).2.mp h
  -- Directed edge uniqueness in `fplus`:
  have hdir_uniq : ∀ f₁ < fplus.size, ∀ e₁ < 3, ∀ f₂ < fplus.size, ∀ e₂ < 3,
      triEdge fplus[f₁]! e₁ = triEdge fplus[f₂]! e₂ → f₁ = f₂ ∧ e₁ = e₂ := by
    intro f₁ hf₁ e₁ he₁ f₂ hf₂ e₂ he₂ hed
    obtain ⟨i1, hi1, hti1⟩ := List.mem_iff_getElem.mp (hf_in f₁ hf₁)
    obtain ⟨i2, hi2, hti2⟩ := List.mem_iff_getElem.mp (hf_in f₂ hf₂)
    have hi1' : i1 < tris.size := by simpa using hi1
    have hi2' : i2 < tris.size := by simpa using hi2
    have hgi1 : tris[i1]! = fplus[f₁]! := by rw [getElem!_pos tris i1 hi1']; exact hti1
    have hgi2 : tris[i2]! = fplus[f₂]! := by rw [getElem!_pos tris i2 hi2']; exact hti2
    have heq_idx :=
      perturbed_dirEdge_unique_idx hHull hi1' hi2' he₁ he₂ (by rw [hgi1, hgi2]; exact hed)
    have hf_eq : f₁ = f₂ := by
      by_contra hne
      have : fplus[f₁]! = fplus[f₂]! := by rw [← hgi1, ← hgi2, heq_idx.1]
      exact hf_nodup f₁ hf₁ f₂ hf₂ hne (Or.inl this)
    exact ⟨hf_eq, heq_idx.2⟩
  -- Uniqueness of unmatched upper/lower outgoing half-edges from a fixed `u`:
  have huniq_out_upper : ∀ f₁ < fplus.size, ∀ e₁ < 3, ∀ f₂ < fplus.size, ∀ e₂ < 3,
      twins[3 * f₁ + e₁]! = none → twins[3 * f₂ + e₂]! = none →
      (triEdge fplus[f₁]! e₁).1 = (triEdge fplus[f₂]! e₂).1 →
      (triEdge fplus[f₁]! e₁).2 < (triEdge fplus[f₁]! e₁).1 →
      (triEdge fplus[f₂]! e₂).2 < (triEdge fplus[f₂]! e₂).1 →
      f₁ = f₂ ∧ e₁ = e₂ := by
    intro f₁ hf₁ e₁ he₁ f₂ hf₂ e₂ he₂ hn₁ hn₂ hu hv1 hv2
    set u := (triEdge fplus[f₁]! e₁).1
    set v₁ := (triEdge fplus[f₁]! e₁).2
    set v₂ := (triEdge fplus[f₂]! e₂).2
    have hv1_lt : v₁ < R.size := by
      have htf := hHull.2.2.2.2.2.1 fplus[f₁]! (hf_in f₁ hf₁)
      rcases (show e₁ = 0 ∨ e₁ = 1 ∨ e₁ = 2 by omega) with rfl | rfl | rfl <;>
        (simp only [v₁, triEdge_eq]; omega)
    have hv2_lt : v₂ < R.size := by
      have htf := hHull.2.2.2.2.2.1 fplus[f₂]! (hf_in f₂ hf₂)
      rcases (show e₂ = 0 ∨ e₂ = 1 ∨ e₂ = 2 by omega) with rfl | rfl | rfl <;>
        (simp only [v₂, triEdge_eq]; omega)
    have h1 := unpertHull_all_nonneg hHull hf_in hf_pos hf_mem htw_none hf₁ he₁ hn₁ v₂ hv2_lt
    have h2 := unpertHull_all_nonneg hHull hf_in hf_pos hf_mem htw_none hf₂ he₂ hn₂ v₁ hv1_lt
    rw [← hu] at h2
    have h0 : cross2D (dual2D R[u]!) (dual2D R[v₁]!) (dual2D R[v₂]!) = 0 := by
      rw [cross2D_swap23] at h2; linarith
    have hv_eq : v₁ = v₂ := by
      rcases lt_trichotomy v₁ v₂ with hlt | heq | hgt
      · exfalso
        exact unpertHull_no_skip_collinear hHull hf_in hf_pos hf₁ he₁ hv2_lt
          (Or.inr ⟨hlt, by omega⟩) h0
      · exact heq
      · exfalso
        have h0' : cross2D (dual2D R[u]!) (dual2D R[v₂]!) (dual2D R[v₁]!) = 0 := by
          rw [cross2D_swap23]; linarith
        exact unpertHull_no_skip_collinear hHull hf_in hf_pos hf₂ he₂ hv1_lt
          (Or.inr ⟨hgt, by omega⟩) (by rw [← hu]; exact h0')
    exact hdir_uniq f₁ hf₁ e₁ he₁ f₂ hf₂ e₂ he₂ (Prod.ext hu hv_eq)
  have huniq_out_lower : ∀ f₁ < fplus.size, ∀ e₁ < 3, ∀ f₂ < fplus.size, ∀ e₂ < 3,
      twins[3 * f₁ + e₁]! = none → twins[3 * f₂ + e₂]! = none →
      (triEdge fplus[f₁]! e₁).1 = (triEdge fplus[f₂]! e₂).1 →
      (triEdge fplus[f₁]! e₁).1 < (triEdge fplus[f₁]! e₁).2 →
      (triEdge fplus[f₂]! e₂).1 < (triEdge fplus[f₂]! e₂).2 →
      f₁ = f₂ ∧ e₁ = e₂ := by
    intro f₁ hf₁ e₁ he₁ f₂ hf₂ e₂ he₂ hn₁ hn₂ hu hv1 hv2
    set u := (triEdge fplus[f₁]! e₁).1
    set v₁ := (triEdge fplus[f₁]! e₁).2
    set v₂ := (triEdge fplus[f₂]! e₂).2
    have hv1_lt : v₁ < R.size := by
      have htf := hHull.2.2.2.2.2.1 fplus[f₁]! (hf_in f₁ hf₁)
      rcases (show e₁ = 0 ∨ e₁ = 1 ∨ e₁ = 2 by omega) with rfl | rfl | rfl <;>
        (simp only [v₁, triEdge_eq]; omega)
    have hv2_lt : v₂ < R.size := by
      have htf := hHull.2.2.2.2.2.1 fplus[f₂]! (hf_in f₂ hf₂)
      rcases (show e₂ = 0 ∨ e₂ = 1 ∨ e₂ = 2 by omega) with rfl | rfl | rfl <;>
        (simp only [v₂, triEdge_eq]; omega)
    have h1 := unpertHull_all_nonneg hHull hf_in hf_pos hf_mem htw_none hf₁ he₁ hn₁ v₂ hv2_lt
    have h2 := unpertHull_all_nonneg hHull hf_in hf_pos hf_mem htw_none hf₂ he₂ hn₂ v₁ hv1_lt
    rw [← hu] at h2
    have h0 : cross2D (dual2D R[u]!) (dual2D R[v₁]!) (dual2D R[v₂]!) = 0 := by
      rw [cross2D_swap23] at h2; linarith
    have hv_eq : v₁ = v₂ := by
      rcases lt_trichotomy v₁ v₂ with hlt | heq | hgt
      · exfalso
        have h0' : cross2D (dual2D R[u]!) (dual2D R[v₂]!) (dual2D R[v₁]!) = 0 := by
          rw [cross2D_swap23]; linarith
        exact unpertHull_no_skip_collinear hHull hf_in hf_pos hf₂ he₂ hv1_lt
          (Or.inl ⟨by omega, hlt⟩) (by rw [← hu]; exact h0')
      · exact heq
      · exfalso
        exact unpertHull_no_skip_collinear hHull hf_in hf_pos hf₁ he₁ hv2_lt
          (Or.inl ⟨by omega, hgt⟩) h0
    exact hdir_uniq f₁ hf₁ e₁ he₁ f₂ hf₂ e₂ he₂ (Prod.ext hu hv_eq)
  -- Uniqueness of unmatched incoming half-edge at EVERY site `v < R.size`:
  have huniq_in : ∀ f₁ < fplus.size, ∀ e₁ < 3, ∀ f₂ < fplus.size, ∀ e₂ < 3,
      twins[3 * f₁ + e₁]! = none → twins[3 * f₂ + e₂]! = none →
      (triEdge fplus[f₁]! e₁).2 = (triEdge fplus[f₂]! e₂).2 →
      f₁ = f₂ ∧ e₁ = e₂ := by
    intro f₁ hf₁ e₁ he₁ f₂ hf₂ e₂ he₂ hn₁ hn₂ hv
    set v := (triEdge fplus[f₁]! e₁).2
    set u₁ := (triEdge fplus[f₁]! e₁).1
    set u₂ := (triEdge fplus[f₂]! e₂).1
    have htf1 := hHull.2.2.2.2.2.1 fplus[f₁]! (hf_in f₁ hf₁)
    have htf2 := hHull.2.2.2.2.2.1 fplus[f₂]! (hf_in f₂ hf₂)
    have hu1_lt : u₁ < R.size ∧ u₁ ≠ v := by
      rcases (show e₁ = 0 ∨ e₁ = 1 ∨ e₁ = 2 by omega) with rfl | rfl | rfl <;>
        (simp only [u₁, v, triEdge_eq]; omega)
    have hu2_lt : u₂ < R.size ∧ u₂ ≠ v := by
      rcases (show e₂ = 0 ∨ e₂ = 1 ∨ e₂ = 2 by omega) with rfl | rfl | rfl <;>
        (simp only [u₂, v, triEdge_eq] at hv ⊢; omega)
    have hv_lt : v < R.size := by
      rcases (show e₁ = 0 ∨ e₁ = 1 ∨ e₁ = 2 by omega) with rfl | rfl | rfl <;>
        (simp only [v, triEdge_eq]; omega)
    have hsame_side : (v < u₁ ∧ v < u₂) ∨ (u₁ < v ∧ u₂ < v) := by
      by_contra hdiff
      have hv_int : 0 < v ∧ v < R.size - 1 := by omega
      -- Since `InUnmatched(v)` is nonempty, `OutUnmatched(v)` is also nonempty!
      have hcard := unmatched_out_eq_in_card htw_fwd htw_symm v
      have hin_pos : 0 < (Finset.univ.filter (fun p : Fin fplus.size × Fin 3 ↦
          (triEdge fplus[p.1.1]! p.2.1).2 = v ∧ twins[3 * p.1.1 + p.2.1]! = none)).card :=
        Finset.card_pos.mpr ⟨(⟨f₁, hf₁⟩, ⟨e₁, he₁⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hn₁⟩⟩
      have hout_pos : 0 < (Finset.univ.filter (fun p : Fin fplus.size × Fin 3 ↦
          (triEdge fplus[p.1.1]! p.2.1).1 = v ∧ twins[3 * p.1.1 + p.2.1]! = none)).card := by omega
      obtain ⟨⟨fo, eo⟩, hfo_mem⟩ := Finset.card_pos.mp hout_pos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfo_mem
      set w := (triEdge fplus[fo.1]! eo.1).2
      have hw_ne : w ≠ v := by
        have htfo := hHull.2.2.2.2.2.1 fplus[fo.1]! (hf_in fo.1 fo.2)
        have hfo_u := hfo_mem.1
        rcases (show eo.1 = 0 ∨ eo.1 = 1 ∨ eo.1 = 2 by omega) with he0 | he0 | he0 <;>
          (simp only [w, he0, triEdge_eq] at hfo_u ⊢; omega)
      have hed1 : triEdge fplus[f₁]! e₁ = (u₁, v) := Prod.ext rfl rfl
      have hed2 : triEdge fplus[f₂]! e₂ = (u₂, v) := Prod.ext rfl hv.symm
      have hedo : triEdge fplus[fo.1]! eo.1 = (v, w) := Prod.ext hfo_mem.1 rfl
      rcases lt_or_gt_of_ne hu1_lt.2 with h1 | h1 <;>
        rcases lt_or_gt_of_ne hu2_lt.2 with h2 | h2 <;>
        rcases lt_or_gt_of_ne hw_ne with hw | hw
      · exact hdiff (Or.inr ⟨h1, h2⟩)
      · exact hdiff (Or.inr ⟨h1, h2⟩)
      · exact unpertHull_no_switch_interior hHull hnoncol hf_in hf_pos hf_mem htw_none
          hf₁ he₁ fo.2 eo.2 hn₁ hfo_mem.2 hed1 hedo hv_int.1 hv_int.2 (Or.inr ⟨h1, hw⟩)
      · exact unpertHull_no_switch_interior hHull hnoncol hf_in hf_pos hf_mem htw_none
          hf₂ he₂ fo.2 eo.2 hn₂ hfo_mem.2 hed2 hedo hv_int.1 hv_int.2 (Or.inl ⟨h2, hw⟩)
      · exact unpertHull_no_switch_interior hHull hnoncol hf_in hf_pos hf_mem htw_none
          hf₂ he₂ fo.2 eo.2 hn₂ hfo_mem.2 hed2 hedo hv_int.1 hv_int.2 (Or.inr ⟨h2, hw⟩)
      · exact unpertHull_no_switch_interior hHull hnoncol hf_in hf_pos hf_mem htw_none
          hf₁ he₁ fo.2 eo.2 hn₁ hfo_mem.2 hed1 hedo hv_int.1 hv_int.2 (Or.inl ⟨h1, hw⟩)
      · exact hdiff (Or.inl ⟨h1, h2⟩)
      · exact hdiff (Or.inl ⟨h1, h2⟩)
    have h1 := unpertHull_all_nonneg hHull hf_in hf_pos hf_mem htw_none hf₁ he₁ hn₁ u₂ hu2_lt.1
    have h2 := unpertHull_all_nonneg hHull hf_in hf_pos hf_mem htw_none hf₂ he₂ hn₂ u₁ hu1_lt.1
    rw [← hv] at h2
    have h0 : cross2D (dual2D R[u₁]!) (dual2D R[v]!) (dual2D R[u₂]!) = 0 := by
      have : cross2D (dual2D R[u₂]!) (dual2D R[v]!) (dual2D R[u₁]!) =
          -cross2D (dual2D R[u₁]!) (dual2D R[v]!) (dual2D R[u₂]!) := by simp only [cross2D_eq]; ring
      linarith
    have hu_eq : u₁ = u₂ := by
      rcases hsame_side with ⟨hvu1, hvu2⟩ | ⟨hu1v, hu2v⟩
      · rcases lt_trichotomy u₁ u₂ with hlt | heq | hgt
        · exfalso
          have h0' : cross2D (dual2D R[u₂]!) (dual2D R[v]!) (dual2D R[u₁]!) = 0 := by
            have : cross2D (dual2D R[u₂]!) (dual2D R[v]!) (dual2D R[u₁]!) =
                -cross2D (dual2D R[u₁]!) (dual2D R[v]!) (dual2D R[u₂]!) := by
              simp only [cross2D_eq]; ring
            linarith
          exact unpertHull_no_skip_collinear hHull hf_in hf_pos hf₂ he₂ hu1_lt.1
            (Or.inr ⟨by omega, hlt⟩) (by rw [← hv]; exact h0')
        · exact heq
        · exfalso
          exact unpertHull_no_skip_collinear hHull hf_in hf_pos hf₁ he₁ hu2_lt.1
            (Or.inr ⟨by omega, hgt⟩) h0
      · rcases lt_trichotomy u₁ u₂ with hlt | heq | hgt
        · exfalso
          exact unpertHull_no_skip_collinear hHull hf_in hf_pos hf₁ he₁ hu2_lt.1
            (Or.inl ⟨hlt, by omega⟩) h0
        · exact heq
        · exfalso
          have h0' : cross2D (dual2D R[u₂]!) (dual2D R[v]!) (dual2D R[u₁]!) = 0 := by
            have : cross2D (dual2D R[u₂]!) (dual2D R[v]!) (dual2D R[u₁]!) =
                -cross2D (dual2D R[u₁]!) (dual2D R[v]!) (dual2D R[u₂]!) := by
              simp only [cross2D_eq]; ring
            linarith
          exact unpertHull_no_skip_collinear hHull hf_in hf_pos hf₂ he₂ hu1_lt.1
            (Or.inl ⟨hgt, by omega⟩) (by rw [← hv]; exact h0')
    exact hdir_uniq f₁ hf₁ e₁ he₁ f₂ hf₂ e₂ he₂ (Prod.ext hu_eq hv)
  -- Helper: every site with an unmatched incoming edge has an unmatched outgoing edge of the right
  -- direction!
  have hex_out_of_in : ∀ v < R.size, ∀ f_in < fplus.size, ∀ e_in < 3,
      (triEdge fplus[f_in]! e_in).2 = v → twins[3 * f_in + e_in]! = none →
      ∃ f_out < fplus.size, ∃ e_out < 3,
        (triEdge fplus[f_out]! e_out).1 = v ∧ twins[3 * f_out + e_out]! = none := by
    intro v _ f_in hf_in' e_in he_in hv_in hn_in
    have hcard := unmatched_out_eq_in_card htw_fwd htw_symm v
    have hpos_in : 0 < (Finset.univ.filter (fun p : Fin fplus.size × Fin 3 ↦
        (triEdge fplus[p.1.1]! p.2.1).2 = v ∧ twins[3 * p.1.1 + p.2.1]! = none)).card :=
      Finset.card_pos.mpr ⟨(⟨f_in, hf_in'⟩, ⟨e_in, he_in⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_in, hn_in⟩⟩
    have hpos_out : 0 < (Finset.univ.filter (fun p : Fin fplus.size × Fin 3 ↦
        (triEdge fplus[p.1.1]! p.2.1).1 = v ∧ twins[3 * p.1.1 + p.2.1]! = none)).card := by omega
    obtain ⟨⟨fo, eo⟩, hm⟩ := Finset.card_pos.mp hpos_out
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact ⟨fo.1, fo.2, eo.1, eo.2, hm.1, hm.2⟩
  have hex_in_of_out : ∀ v < R.size, ∀ f_out < fplus.size, ∀ e_out < 3,
      (triEdge fplus[f_out]! e_out).1 = v → twins[3 * f_out + e_out]! = none →
      ∃ f_in < fplus.size, ∃ e_in < 3,
        (triEdge fplus[f_in]! e_in).2 = v ∧ twins[3 * f_in + e_in]! = none := by
    intro v _ f_out hf_out e_out he_out hv_out hn_out
    have hcard := unmatched_out_eq_in_card htw_fwd htw_symm v
    have hpos_out : 0 < (Finset.univ.filter (fun p : Fin fplus.size × Fin 3 ↦
        (triEdge fplus[p.1.1]! p.2.1).1 = v ∧ twins[3 * p.1.1 + p.2.1]! = none)).card :=
      Finset.card_pos.mpr ⟨(⟨f_out, hf_out⟩, ⟨e_out, he_out⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_out, hn_out⟩⟩
    have hpos_in : 0 < (Finset.univ.filter (fun p : Fin fplus.size × Fin 3 ↦
        (triEdge fplus[p.1.1]! p.2.1).2 = v ∧ twins[3 * p.1.1 + p.2.1]! = none)).card := by omega
    obtain ⟨⟨fi, ei⟩, hm⟩ := Finset.card_pos.mp hpos_in
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact ⟨fi.1, fi.2, ei.1, ei.2, hm.1, hm.2⟩
  -- Analyze `scanFPlusHullM`:
  have hm1 := mkFillArrH_spec R.size (none : Option (ℕ × ℕ × ℕ))
  have hm2 := mkFillArrH_spec R.size (none : Option (ℕ × ℕ))
  have hm3 := mkFillArrH_spec R.size ((0, 0) : ℕ × ℕ)
  set ou0 := (mkFillArrH R.size (none : Option (ℕ × ℕ × ℕ))).ret
  set ib0 := (mkFillArrH R.size (none : Option (ℕ × ℕ))).ret
  set af0 := (mkFillArrH R.size ((0, 0) : ℕ × ℕ)).ret
  have hsc := scanFPlusHullM_spec (k := R.size)
    (fun f hf ↦ by
      have h := hHull.2.2.2.2.2.1 fplus[f]! (hf_in f hf)
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
    huniq_out_upper huniq_out_lower huniq_in
    hm1.2.1 hm1.2.1 hm2.2.1 hm3.2.1 hm1.2.2 hm1.2.2 hm2.2.2
  set scOut := (scanFPlusHullM fplus twins ou0 ou0 ib0 af0).ret
  set ou := scOut.1; set ol := scOut.2.1; set ib := scOut.2.2.1; set af := scOut.2.2.2
  have hou_iff := hsc.2.2.2.2.2.1
  have hol_iff := hsc.2.2.2.2.2.2.1
  have hib_iff := hsc.2.2.2.2.2.2.2.1
  -- Analyze `walkUpperHullM`:
  have hU := walkUpperHullM_spec hk3 hou_iff (fun cur hcur0 hcur hreach ↦ by
    rcases hreach with rfl | ⟨fi, hfi, ei, hei, hvi, hgt, hni⟩
    · obtain ⟨fo, hfo, eo, heo, huo, hno⟩ :=
        exists_unmatched_out_last hHull hnoncol hf_in hf_pos hf_mem htw_fwd
      set v := (triEdge fplus[fo]! eo).2
      have hv_lt : v < R.size - 1 := by
        have hlt' := htri_lt fo hfo eo heo; dsimp only [v]; omega
      exact ⟨v, fo, eo, (hou_iff (R.size - 1) (by omega) v fo eo).mpr
        ⟨hfo, heo, Prod.ext huo rfl, hv_lt, hno⟩⟩
    · obtain ⟨fo, hfo, eo, heo, huo, hno⟩ := hex_out_of_in cur hcur fi hfi ei hei hvi hni
      set v := (triEdge fplus[fo]! eo).2
      have hv_ne : v ≠ cur := by
        have hlt' := htri_lt fo hfo eo heo; dsimp only [v]; omega
      have hv_lt : v < cur := by
        by_contra hge
        have hcur_lt : cur < R.size - 1 := by
          have hlt' := htri_lt fi hfi ei hei; omega
        exact unpertHull_no_switch_interior hHull hnoncol hf_in hf_pos hf_mem htw_none
          (v := cur) (w := v) hfi hei hfo heo hni hno (Prod.ext rfl hvi) (Prod.ext huo rfl)
          hcur0 hcur_lt (Or.inl ⟨hgt, by omega⟩)
      exact ⟨v, fo, eo, (hou_iff cur hcur v fo eo).mpr
        ⟨hfo, heo, Prod.ext huo rfl, hv_lt, hno⟩⟩)
  set upper := (walkUpperHullM ou R.size (R.size - 1) #[]).ret
  -- Now `0` has an incoming unmatched upper edge (last edge of `upper`)!
  have h0_in : ∃ fi < fplus.size, ∃ ei < 3,
      (triEdge fplus[fi]! ei).2 = 0 ∧ twins[3 * fi + ei]! = none := by
    set lastE := upper[upper.size - 1]!
    have hsp := hU.2.2.2.2.2.1 (upper.size - 1) (by omega)
    exact ⟨lastE.face, hsp.2.2.1, lastE.edge, hsp.2.2.2.1,
      by rw [hsp.2.2.2.2.1]; exact hU.2.2.2.2.1, hsp.2.2.2.2.2⟩
  -- Analyze `walkLowerHullM`:
  have hL := walkLowerHullM_spec hk3 htri_lt hol_iff (fun cur hcur hreach ↦ by
    rcases hreach with rfl | ⟨fi, hfi, ei, hei, hvi, hlt, hni⟩
    · obtain ⟨fi, hfi, ei, hei, hvi, hni⟩ := h0_in
      obtain ⟨fo, hfo, eo, heo, huo, hno⟩ := hex_out_of_in 0 (by omega) fi hfi ei hei hvi hni
      set v := (triEdge fplus[fo]! eo).2
      have hv_pos : 0 < v := by
        have hlt' := htri_lt fo hfo eo heo; dsimp only [v]; omega
      exact ⟨v, fo, eo, (hol_iff 0 (by omega) v fo eo).mpr
        ⟨hfo, heo, Prod.ext huo rfl, hv_pos, hno⟩⟩
    · obtain ⟨fo, hfo, eo, heo, huo, hno⟩ := hex_out_of_in cur (by omega) fi hfi ei hei hvi hni
      set v := (triEdge fplus[fo]! eo).2
      have hv_ne : v ≠ cur := by
        have hlt' := htri_lt fo hfo eo heo; dsimp only [v]; omega
      have hv_gt : cur < v := by
        by_contra hle
        exact unpertHull_no_switch_interior hHull hnoncol hf_in hf_pos hf_mem htw_none
          (v := cur) (w := v) hfi hei hfo heo hni hno (Prod.ext rfl hvi) (Prod.ext huo rfl)
          (by omega) hcur (Or.inr ⟨hlt, by omega⟩)
      exact ⟨v, fo, eo, (hol_iff cur (by omega) v fo eo).mpr
        ⟨hfo, heo, Prod.ext huo rfl, hv_gt, hno⟩⟩)
  set lower := (walkLowerHullM R.size ol R.size 0 #[]).ret
  -- Assemble final result:
  simp only [extractHullChainsM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure]
  refine ⟨?_, hU.2.1, by simpa using hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2.1, hU.2.2.2.2.2.1,
    hU.2.2.2.2.2.2, hL.2.1, by simpa using hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1,
    hL.2.2.2.2.2.2, ?_, hsc.2.2.2.1, ?_, hsc.2.2.2.2.1, ?_⟩
  · change (mkFillArrH R.size (none : Option (ℕ × ℕ × ℕ))).time +
        ((mkFillArrH R.size (none : Option (ℕ × ℕ × ℕ))).time +
          ((mkFillArrH R.size (none : Option (ℕ × ℕ))).time +
            ((mkFillArrH R.size ((0, 0) : ℕ × ℕ)).time +
              ((scanFPlusHullM fplus twins ou0 ou0 ib0 af0).time +
                ((walkUpperHullM ou R.size (R.size - 1) #[]).time +
                  ((walkLowerHullM R.size ol R.size 0 #[]).time + 0)))))) ≤
        6 * R.size + 4 * fplus.size
    rw [hm1.1, hm2.1, hm3.1, hsc.1]
    have tu : (walkUpperHullM ou R.size (R.size - 1) #[]).time ≤ R.size := hU.1
    have tl : (walkLowerHullM R.size ol R.size 0 #[]).time ≤ R.size := hL.1
    omega
  · intro f hf e he hn
    have hlt' := htri_lt f hf e he
    rcases lt_or_gt_of_ne hlt'.2.2 with hlt | hgt
    · exact Or.inr (partLower_aux hHull hnoncol hf_in hf_pos hf_mem htw_none htri_lt
        huniq_out_lower hex_in_of_out hL.2.1 hL.2.2.2.1 hL.2.2.2.2.1 hL.2.2.2.2.2.1
        hL.2.2.2.2.2.2 R.size f e hf he hn hlt (Nat.le_of_lt hlt'.1))
    · exact Or.inl (partUpper_aux hHull hnoncol hf_in hf_pos hf_mem htw_none htri_lt
        huniq_out_upper hex_in_of_out hU.2.1 hU.2.2.2.1 hU.2.2.2.2.1 hU.2.2.2.2.2.1
        hU.2.2.2.2.2.2 R.size f e hf he hn hgt (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)))
  · intro v hv
    refine ⟨hib_iff v hv, ?_⟩
    constructor
    · intro hnone f hf e he hve htn
      have hsome : ib[v]! = some (f, e) := (hib_iff v hv f e).mpr ⟨hf, he, hve, htn⟩
      rw [hnone] at hsome; simp at hsome
    · intro hall
      cases h : ib[v]! with
      | none => rfl
      | some fe =>
        have hsp := (hib_iff v hv fe.1 fe.2).mp h
        exact (hall fe.1 hsp.1 fe.2 hsp.2.1 hsp.2.2.1 hsp.2.2.2).elim
  · intro v hv
    obtain ⟨t, ht_in, ht_pos, ht_v⟩ := fplus_all_verts_present hHull hnoncol0k v hv
    obtain ⟨f, hf, hfeq⟩ := hf_mem t ht_in ht_pos
    exact hsc.2.2.2.2.2.2.2.2 v hv ⟨f, hf, by rw [hfeq]; exact ht_v⟩

end

end Papers.arxiv_2007_08123
