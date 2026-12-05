module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.ChewNonVanish
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Site Seed Walk & Cavity DFS (`findSeedFaceM`, `collectCavityM`)

Implements the seed-face star walk around an `x`-neighbor `w ∈ S` and the twin-graph cavity DFS
for Chew's randomized incremental 3D lower convex hull on `SphereTri`.

## Main definitions
* `findSeedFaceLoopM`, `findSeedFaceM`, `collectEdgeStep`, `collectCavityLoopM`, `collectCavityM`

## Main results
* `findSeedFaceM_spec`, `collectCavityM_spec`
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

/-- Walk `nextAroundVert` from `cur` until a face conflicting with `r` is encountered. -/
noncomputable def findSeedFaceLoopM (R : Array Point2D) (st : SphereTri) (r : ℕ)
    (cur : ℕ × ℕ) : ℕ → TimeM ℕ ℕ
  | 0 => pure cur.1
  | fuel + 1 => do
    TimeM.tick 1
    if faceConflictsBool R st.faces[cur.1]! r then
      pure cur.1
    else
      findSeedFaceLoopM R st r (nextAroundVert st cur) fuel

/-- Find a conflicting seed face incident to `x`-neighbor `w ∈ S` of `r ∉ S`. -/
noncomputable def findSeedFaceM (R : Array Point2D) (st : SphereTri) (r w fuel : ℕ) : TimeM ℕ ℕ :=
  findSeedFaceLoopM R st r st.vertFace[w]! fuel

private theorem findSeedFaceLoopM_hit {R : Array Point2D} {st : SphereTri} {r : ℕ}
    (p₀ : ℕ × ℕ) :
    ∀ m fuel, m < fuel →
      (∀ j < m, ¬faceConflicts R st.faces[((nextAroundVert st)^[j] p₀).1]! r) →
      faceConflicts R st.faces[((nextAroundVert st)^[m] p₀).1]! r →
      (findSeedFaceLoopM R st r p₀ fuel).time = m + 1 ∧
      (findSeedFaceLoopM R st r p₀ fuel).ret = ((nextAroundVert st)^[m] p₀).1 := by
  intro m; induction m generalizing p₀ with
  | zero =>
    intro fuel hfuel _ hhit
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [findSeedFaceLoopM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick,
        Function.iterate_zero_apply] at hhit ⊢
      have hb : faceConflictsBool R st.faces[p₀.1]! r = true :=
        (faceConflictsBool_eq_true _ _ _).mpr hhit
      simp only [hb, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure, add_zero]
      exact ⟨trivial, trivial⟩
  | succ k ih =>
    intro fuel hfuel hprev hhit
    cases fuel with
    | zero => omega
    | succ f =>
      have hnc0 : faceConflictsBool R st.faces[p₀.1]! r = false :=
        Bool.eq_false_iff.mpr fun h ↦
          hprev 0 (by omega) ((faceConflictsBool_eq_true _ _ _).mp h)
      have hrec := ih (nextAroundVert st p₀) f (by omega)
        (fun j hj ↦ by
          have h1 := hprev (j + 1) (by omega)
          rwa [Function.iterate_succ_apply] at h1)
        (by rwa [Function.iterate_succ_apply] at hhit)
      simp only [findSeedFaceLoopM, hnc0, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind,
        TimeM.ret_bind, TimeM.time_tick]
      refine ⟨by rw [hrec.1]; omega, ?_⟩
      rw [hrec.2, ← Function.iterate_succ_apply]

/-- `findSeedFaceM` finds an alive conflicting seed face in `≤ vertDeg st w` ticks. -/
theorem findSeedFaceM_spec {R : Array Point2D} {S : Finset ℕ} {st : SphereTri}
    (hV : SphereTriValid R S st) {r w fuel : ℕ}
    (hr : r < R.size) (hrS : r ∉ S) (hw : w ∈ S)
    (hnbr : ∀ m ∈ S, ¬(w < m ∧ m < r) ∧ ¬(r < m ∧ m < w))
    (hfuel : vertDeg st w ≤ fuel) :
    let fSeed := (findSeedFaceM R st r w fuel).ret
    (findSeedFaceM R st r w fuel).time ≤ vertDeg st w ∧
    fSeed ∈ aliveFaceSet st ∧
    faceConflicts R st.faces[fSeed]! r := by
  classical
  have hvf := hV.2.2.2.2.2.2.2.2.2.1 w hw
  have hcyc := sphereTriValid_star_single_cycle hV hw hvf.1 hvf.2.1 hvf.2.2.1 hvf.2.2.2
  obtain ⟨f₀, hf₀_star, hf₀_conf⟩ := sphereTriValid_seed_on_nbr hV hr hrS hw hnbr
  obtain ⟨j₀, hj₀, hj₀_eq⟩ := hcyc.2.2.2 f₀ hf₀_star
  have hex : ∃ j, faceConflicts R st.faces[((nextAroundVert st)^[j] st.vertFace[w]!).1]! r :=
    ⟨j₀, by simpa only [hj₀_eq] using hf₀_conf⟩
  let m := Nat.find hex
  have hm_spec : faceConflicts R st.faces[((nextAroundVert st)^[m] st.vertFace[w]!).1]! r :=
    Nat.find_spec hex
  have hm_le : m ≤ j₀ := Nat.find_min' hex (by simpa only [hj₀_eq] using hf₀_conf)
  have hm_lt : m < vertDeg st w := lt_of_le_of_lt hm_le hj₀
  have hhit := findSeedFaceLoopM_hit st.vertFace[w]! m fuel (lt_of_lt_of_le hm_lt hfuel)
    (fun j hj ↦ Nat.find_min hex hj) hm_spec
  obtain ⟨hpres, _, _⟩ := star_step_pres_inj hV w
  have hiter : ∀ n, ((nextAroundVert st)^[n] st.vertFace[w]!).1 < st.faces.size ∧
      st.alive[((nextAroundVert st)^[n] st.vertFace[w]!).1]! = true ∧
      ((nextAroundVert st)^[n] st.vertFace[w]!).2 < 3 ∧
      triVert st.faces[((nextAroundVert st)^[n] st.vertFace[w]!).1]!
        ((nextAroundVert st)^[n] st.vertFace[w]!).2 = w := fun n ↦ by
    induction n with
    | zero => exact hvf
    | succ k ih => rw [Function.iterate_succ_apply']; exact hpres _ ih
  have hm_a := hiter m
  simp only [findSeedFaceM]
  refine ⟨by rw [hhit.1]; omega, ?_, ?_⟩
  · rw [hhit.2]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_a.1, hm_a.2.1⟩
  · rw [hhit.2]; exact hm_spec

/-! ### Section 3: Cavity DFS using `st.alive` directly as the visited bitset -/

/-- Process one edge `e ∈ {0, 1, 2}` of popped cavity face `f` during the cavity DFS. -/
noncomputable def collectEdgeStep (R : Array Point2D) (st : SphereTri) (r f e : ℕ)
    (acc : List ℕ × Array Bool × List ((ℕ × ℕ) × (ℕ × ℕ))) :
    List ℕ × Array Bool × List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let tw := st.twins[3 * f + e]!
  if acc.2.1[tw.1]! then
    if faceConflictsBool R st.faces[tw.1]! r then
      (tw.1 :: acc.1, acc.2.1.set! tw.1 false, acc.2.2)
    else
      (acc.1, acc.2.1, (tw, triEdge st.faces[f]! e) :: acc.2.2)
  else
    acc

/-- Cavity DFS loop: each popped face costs `4` ticks and flips newly discovered conflicting
neighbors' `alive` flags to `false` on push. -/
noncomputable def collectCavityLoopM (R : Array Point2D) (st : SphereTri) (r : ℕ)
    (stack : List ℕ) (alive : Array Bool) (hor : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    ℕ → TimeM ℕ (Array Bool × List ((ℕ × ℕ) × (ℕ × ℕ)))
  | 0 => pure (alive, hor)
  | fuel + 1 =>
    match stack with
    | [] => pure (alive, hor)
    | f :: rest => do
      TimeM.tick 4
      let s0 := collectEdgeStep R st r f 0 (rest, alive, hor)
      let s1 := collectEdgeStep R st r f 1 s0
      let s2 := collectEdgeStep R st r f 2 s1
      collectCavityLoopM R st r s2.1 s2.2.1 s2.2.2 fuel

/-- Collect the full conflicting cavity starting from `fSeed`, returning updated `alive` flags
and the directed horizon list `((f', e'), (u, v))` in `4 * C.card + 1` ticks. -/
noncomputable def collectCavityM (R : Array Point2D) (st : SphereTri) (r fSeed fuel : ℕ) :
    TimeM ℕ (Array Bool × List ((ℕ × ℕ) × (ℕ × ℕ))) := do
  TimeM.tick 1
  let alive0 := st.alive.set! fSeed false
  collectCavityLoopM R st r [fSeed] alive0 [] fuel

private def CavityDFSInv (R : Array Point2D) (st : SphereTri) (r : ℕ)
    (popped : Finset ℕ) (stack : List ℕ) (alive : Array Bool)
    (hor : List ((ℕ × ℕ) × (ℕ × ℕ))) : Prop :=
  alive.size = st.faces.size ∧
  stack.Nodup ∧
  (∀ f ∈ popped, f ∈ aliveFaceSet st ∧ faceConflicts R st.faces[f]! r) ∧
  (∀ f ∈ stack, f ∈ aliveFaceSet st ∧ faceConflicts R st.faces[f]! r ∧ f ∉ popped) ∧
  (∀ f < st.faces.size,
    alive[f]! = true ↔ (f ∈ aliveFaceSet st ∧ f ∉ popped ∧ f ∉ stack)) ∧
  (∀ f ∈ popped, ∀ e < 3,
    faceConflicts R st.faces[(st.twins[3 * f + e]!).1]! r →
    (st.twins[3 * f + e]!).1 ∈ popped ∨ (st.twins[3 * f + e]!).1 ∈ stack) ∧
  (∀ x, x ∈ hor ↔ ∃ f ∈ popped, ∃ e < 3,
    ¬faceConflicts R st.faces[(st.twins[3 * f + e]!).1]! r ∧
    x = (st.twins[3 * f + e]!, triEdge st.faces[f]! e)) ∧
  hor.length = (by classical exact ((popped ×ˢ Finset.range 3).filter (fun p : ℕ × ℕ ↦
    ¬faceConflicts R st.faces[(st.twins[3 * p.1 + p.2]!).1]! r)).card)

private theorem collectEdgeStep_spec {R : Array Point2D} {S : Finset ℕ} {st : SphereTri}
    (hV : SphereTriValid R S st) {r f e : ℕ}
    (hf : f ∈ aliveFaceSet st) (he : e < 3)
    {popped : Finset ℕ} {seenE : Finset ℕ}
    (hf_pop : f ∈ popped) (he_not : e ∉ seenE) (_hseen_sub : seenE ⊆ Finset.range 3)
    {stack : List ℕ} {alive : Array Bool} {hor : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hsz : alive.size = st.faces.size)
    (hnd : stack.Nodup)
    (hpop : ∀ g ∈ popped, g ∈ aliveFaceSet st ∧ faceConflicts R st.faces[g]! r)
    (hstk : ∀ g ∈ stack, g ∈ aliveFaceSet st ∧ faceConflicts R st.faces[g]! r ∧ g ∉ popped)
    (hal : ∀ g < st.faces.size,
      alive[g]! = true ↔ (g ∈ aliveFaceSet st ∧ g ∉ popped ∧ g ∉ stack))
    (hclose : ∀ g ∈ popped, ∀ e' < 3, (g ≠ f ∨ e' ∈ seenE) →
      faceConflicts R st.faces[(st.twins[3 * g + e']!).1]! r →
      (st.twins[3 * g + e']!).1 ∈ popped ∨ (st.twins[3 * g + e']!).1 ∈ stack)
    (hhor : ∀ x, x ∈ hor ↔ ∃ g ∈ popped, ∃ e' < 3, (g ≠ f ∨ e' ∈ seenE) ∧
      ¬faceConflicts R st.faces[(st.twins[3 * g + e']!).1]! r ∧
      x = (st.twins[3 * g + e']!, triEdge st.faces[g]! e'))
    (hlen : hor.length = (by classical exact (((popped ×ˢ Finset.range 3).filter
      (fun p : ℕ × ℕ ↦ p.1 ≠ f ∨ p.2 ∈ seenE)).filter
      (fun p : ℕ × ℕ ↦ ¬faceConflicts R st.faces[(st.twins[3 * p.1 + p.2]!).1]! r)).card)) :
    let res := collectEdgeStep R st r f e (stack, alive, hor)
    let seenE' := insert e seenE
    res.2.1.size = st.faces.size ∧
    res.1.Nodup ∧
    (∀ g ∈ res.1, g ∈ aliveFaceSet st ∧ faceConflicts R st.faces[g]! r ∧ g ∉ popped) ∧
    (∀ g < st.faces.size,
      res.2.1[g]! = true ↔ (g ∈ aliveFaceSet st ∧ g ∉ popped ∧ g ∉ res.1)) ∧
    (∀ g ∈ popped, ∀ e' < 3, (g ≠ f ∨ e' ∈ seenE') →
      faceConflicts R st.faces[(st.twins[3 * g + e']!).1]! r →
      (st.twins[3 * g + e']!).1 ∈ popped ∨ (st.twins[3 * g + e']!).1 ∈ res.1) ∧
    (∀ x, x ∈ res.2.2 ↔ ∃ g ∈ popped, ∃ e' < 3, (g ≠ f ∨ e' ∈ seenE') ∧
      ¬faceConflicts R st.faces[(st.twins[3 * g + e']!).1]! r ∧
      x = (st.twins[3 * g + e']!, triEdge st.faces[g]! e')) ∧
    res.2.2.length = (by classical exact (((popped ×ˢ Finset.range 3).filter
      (fun p : ℕ × ℕ ↦ p.1 ≠ f ∨ p.2 ∈ seenE')).filter
      (fun p : ℕ × ℕ ↦ ¬faceConflicts R st.faces[(st.twins[3 * p.1 + p.2]!).1]! r)).card) := by
  classical
  have hf_lt : f < st.faces.size := Finset.mem_range.mp (Finset.mem_filter.mp hf).1
  have hf_al : st.alive[f]! = true := (Finset.mem_filter.mp hf).2
  have htw := hV.2.2.2.2.2.2.2.2.1 f hf_lt hf_al e he
  set tw := st.twins[3 * f + e]! with htw_def
  have htw_a : tw.1 ∈ aliveFaceSet st :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htw.1, htw.2.1⟩
  have hset_eq : (((popped ×ˢ Finset.range 3).filter
      (fun p ↦ p.1 ≠ f ∨ p.2 ∈ insert e seenE)).filter
      (fun p ↦ ¬faceConflicts R st.faces[(st.twins[3 * p.1 + p.2]!).1]! r)) =
    (if ¬faceConflicts R st.faces[tw.1]! r then
      insert (f, e) (((popped ×ˢ Finset.range 3).filter
        (fun p ↦ p.1 ≠ f ∨ p.2 ∈ seenE)).filter
        (fun p ↦ ¬faceConflicts R st.faces[(st.twins[3 * p.1 + p.2]!).1]! r))
    else (((popped ×ˢ Finset.range 3).filter
      (fun p ↦ p.1 ≠ f ∨ p.2 ∈ seenE)).filter
      (fun p ↦ ¬faceConflicts R st.faces[(st.twins[3 * p.1 + p.2]!).1]! r))) := by
    by_cases hnc : ¬faceConflicts R st.faces[tw.1]! r
    · simp only [hnc, not_false_eq_true, ↓reduceIte]
      ext ⟨g, e'⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨⟨⟨hg, he'⟩, h1 | h2⟩, hnc'⟩
        · exact Or.inr ⟨⟨⟨hg, he'⟩, Or.inl h1⟩, hnc'⟩
        · rcases h2 with rfl | h2'
          · by_cases hgf : g = f
            · exact Or.inl (Prod.ext hgf rfl)
            · exact Or.inr ⟨⟨⟨hg, he'⟩, Or.inl hgf⟩, hnc'⟩
          · exact Or.inr ⟨⟨⟨hg, he'⟩, Or.inr h2'⟩, hnc'⟩
      · rintro (heq | ⟨⟨⟨hg, he'⟩, h1 | h2⟩, hnc'⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨⟨⟨hf_pop, he⟩, Or.inr (Or.inl rfl)⟩, hnc⟩
        · exact ⟨⟨⟨hg, he'⟩, Or.inl h1⟩, hnc'⟩
        · exact ⟨⟨⟨hg, he'⟩, Or.inr (Or.inr h2)⟩, hnc'⟩
    · simp only [hnc, ↓reduceIte]
      ext ⟨g, e'⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨⟨⟨hg, he'⟩, h1 | h2⟩, hnc'⟩
        · exact ⟨⟨⟨hg, he'⟩, Or.inl h1⟩, hnc'⟩
        · rcases h2 with rfl | h2'
          · by_cases hgf : g = f
            · subst hgf; exact (hnc hnc').elim
            · exact ⟨⟨⟨hg, he'⟩, Or.inl hgf⟩, hnc'⟩
          · exact ⟨⟨⟨hg, he'⟩, Or.inr h2'⟩, hnc'⟩
      · rintro ⟨⟨⟨hg, he'⟩, h1 | h2⟩, hnc'⟩
        · exact ⟨⟨⟨hg, he'⟩, Or.inl h1⟩, hnc'⟩
        · exact ⟨⟨⟨hg, he'⟩, Or.inr (Or.inr h2)⟩, hnc'⟩
  have hfe_not : (f, e) ∉ (((popped ×ˢ Finset.range 3).filter
      (fun p ↦ p.1 ≠ f ∨ p.2 ∈ seenE)).filter
      (fun p ↦ ¬faceConflicts R st.faces[(st.twins[3 * p.1 + p.2]!).1]! r)) := by
    simp only [Finset.mem_filter, not_and]
    intro h1 _; exact h1.2.elim (fun h ↦ h rfl) he_not
  simp only [collectEdgeStep, ← htw_def]
  by_cases hal_tw : alive[tw.1]! = true
  · obtain ⟨_, htw_npop, htw_nstk⟩ := (hal tw.1 htw.1).mp hal_tw
    simp only [hal_tw, ↓reduceIte]
    by_cases hconf : faceConflictsBool R st.faces[tw.1]! r = true
    · have hconfP : faceConflicts R st.faces[tw.1]! r := (faceConflictsBool_eq_true _ _ _).mp hconf
      simp only [hconf, ↓reduceIte]
      refine ⟨by rw [arrSet_size, hsz], List.nodup_cons.mpr ⟨htw_nstk, hnd⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact ⟨htw_a, hconfP, htw_npop⟩
        · exact hstk g hg'
      · intro g hg
        by_cases hgt : tw.1 = g
        · subst hgt
          rw [arrSet_get_self alive tw.1 false (by omega)]
          simp only [Bool.false_eq_true, false_iff, not_and, List.mem_cons, true_or,
            not_true_eq_false]
          intro _ _ h; exact h
        · rw [arrSet_get_ne alive tw.1 g false (by omega) hgt, hal g hg]
          simp only [List.mem_cons, Ne.symm hgt, false_or]
      · intro g hg e' he' hor' hcf
        rcases hor' with hne | hmem
        · rcases hclose g hg e' he' (Or.inl hne) hcf with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem _ h2)
        · rcases Finset.mem_insert.mp hmem with rfl | hmem'
          · by_cases hgf : g = f
            · subst hgf; exact Or.inr List.mem_cons_self
            · rcases hclose g hg e' he' (Or.inl hgf) hcf with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (List.mem_cons_of_mem _ h2)
          · rcases hclose g hg e' he' (Or.inr hmem') hcf with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (List.mem_cons_of_mem _ h2)
      · intro x
        rw [hhor x]
        constructor
        · rintro ⟨g, hg, e', he', h1 | h2, hnc', hx⟩
          · exact ⟨g, hg, e', he', Or.inl h1, hnc', hx⟩
          · exact ⟨g, hg, e', he', Or.inr (Finset.mem_insert_of_mem h2), hnc', hx⟩
        · rintro ⟨g, hg, e', he', h1 | h2, hnc', hx⟩
          · exact ⟨g, hg, e', he', Or.inl h1, hnc', hx⟩
          · rcases Finset.mem_insert.mp h2 with rfl | h2'
            · by_cases hgf : g = f
              · subst hgf; exact (hnc' hconfP).elim
              · exact ⟨g, hg, e', he', Or.inl hgf, hnc', hx⟩
            · exact ⟨g, hg, e', he', Or.inr h2', hnc', hx⟩
      · rw [hset_eq]; simp only [not_not.mpr hconfP, ↓reduceIte]; exact hlen
    · have hconfF : faceConflictsBool R st.faces[tw.1]! r = false := Bool.eq_false_iff.mpr hconf
      have hncP : ¬faceConflicts R st.faces[tw.1]! r := fun h ↦
        hconf ((faceConflictsBool_eq_true _ _ _).mpr h)
      simp only [hconfF, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hsz, hnd, hstk, hal, ?_, ?_, ?_⟩
      · intro g hg e' he' hor' hcf
        rcases hor' with hne | hmem
        · exact hclose g hg e' he' (Or.inl hne) hcf
        · rcases Finset.mem_insert.mp hmem with rfl | hmem'
          · by_cases hgf : g = f
            · subst hgf; exact (hncP hcf).elim
            · exact hclose g hg e' he' (Or.inl hgf) hcf
          · exact hclose g hg e' he' (Or.inr hmem') hcf
      · intro x
        rw [List.mem_cons, hhor x]
        constructor
        · rintro (rfl | ⟨g, hg, e', he', h1 | h2, hnc', hx⟩)
          · exact ⟨f, hf_pop, e, he, Or.inr (Finset.mem_insert_self e seenE), hncP, rfl⟩
          · exact ⟨g, hg, e', he', Or.inl h1, hnc', hx⟩
          · exact ⟨g, hg, e', he', Or.inr (Finset.mem_insert_of_mem h2), hnc', hx⟩
        · rintro ⟨g, hg, e', he', h1 | h2, hnc', hx⟩
          · exact Or.inr ⟨g, hg, e', he', Or.inl h1, hnc', hx⟩
          · rcases Finset.mem_insert.mp h2 with rfl | h2'
            · by_cases hgf : g = f
              · subst hgf; exact Or.inl hx
              · exact Or.inr ⟨g, hg, e', he', Or.inl hgf, hnc', hx⟩
            · exact Or.inr ⟨g, hg, e', he', Or.inr h2', hnc', hx⟩
      · rw [List.length_cons, hset_eq]; simp only [hncP, not_false_eq_true, ↓reduceIte]
        rw [Finset.card_insert_of_notMem hfe_not, hlen]
  · have hal_f : alive[tw.1]! = false := Bool.eq_false_iff.mpr hal_tw
    have htw_in : tw.1 ∈ popped ∨ tw.1 ∈ stack := by
      by_contra hno; push Not at hno
      exact hal_tw ((hal tw.1 htw.1).mpr ⟨htw_a, hno.1, hno.2⟩)
    have htw_conf : faceConflicts R st.faces[tw.1]! r := by
      rcases htw_in with h1 | h2
      · exact (hpop _ h1).2
      · exact (hstk _ h2).2.1
    simp only [hal_f, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hsz, hnd, hstk, hal, ?_, ?_, ?_⟩
    · intro g hg e' he' hor' hcf
      rcases hor' with hne | hmem
      · exact hclose g hg e' he' (Or.inl hne) hcf
      · rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · by_cases hgf : g = f
          · subst hgf; exact htw_in
          · exact hclose g hg e' he' (Or.inl hgf) hcf
        · exact hclose g hg e' he' (Or.inr hmem') hcf
    · intro x
      rw [hhor x]
      constructor
      · rintro ⟨g, hg, e', he', h1 | h2, hnc', hx⟩
        · exact ⟨g, hg, e', he', Or.inl h1, hnc', hx⟩
        · exact ⟨g, hg, e', he', Or.inr (Finset.mem_insert_of_mem h2), hnc', hx⟩
      · rintro ⟨g, hg, e', he', h1 | h2, hnc', hx⟩
        · exact ⟨g, hg, e', he', Or.inl h1, hnc', hx⟩
        · rcases Finset.mem_insert.mp h2 with rfl | h2'
          · by_cases hgf : g = f
            · subst hgf; exact (hnc' htw_conf).elim
            · exact ⟨g, hg, e', he', Or.inl hgf, hnc', hx⟩
          · exact ⟨g, hg, e', he', Or.inr h2', hnc', hx⟩
    · rw [hset_eq]; simp only [not_not.mpr htw_conf, ↓reduceIte]; exact hlen

private theorem collectCavityLoopM_spec {R : Array Point2D} {S : Finset ℕ} {st : SphereTri}
    (hV : SphereTriValid R S st) {r : ℕ} :
    ∀ fuel popped stack alive hor,
      CavityDFSInv R st r popped stack alive hor →
      (@Finset.filter ℕ (fun f ↦ faceConflicts R st.faces[f]! r) (Classical.decPred _)
        (aliveFaceSet st)).card - popped.card ≤ fuel →
      let res := collectCavityLoopM R st r stack alive hor fuel
      ∃ C : Finset ℕ,
        popped ⊆ C ∧
        (∀ f ∈ stack, f ∈ C) ∧
        CavityDFSInv R st r C [] res.ret.1 res.ret.2 ∧
        res.time = 4 * (C.card - popped.card) := by
  classical
  intro fuel; induction fuel with
  | zero =>
    intro popped stack alive hor hinv hle
    have hsub : popped ⊆ (aliveFaceSet st).filter (fun f ↦ faceConflicts R st.faces[f]! r) := by
      intro f hf; exact Finset.mem_filter.mpr (hinv.2.2.1 f hf)
    have hcard_eq : popped.card =
        ((aliveFaceSet st).filter (fun f ↦ faceConflicts R st.faces[f]! r)).card :=
      le_antisymm (Finset.card_le_card hsub) (by omega)
    have hpeq : popped = (aliveFaceSet st).filter (fun f ↦ faceConflicts R st.faces[f]! r) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hnil : stack = [] := by
      cases stack with
      | nil => rfl
      | cons f rest =>
        exfalso
        have hf := hinv.2.2.2.1 f List.mem_cons_self
        have hmem : f ∈ popped := by rw [hpeq]; exact Finset.mem_filter.mpr ⟨hf.1, hf.2.1⟩
        exact hf.2.2 hmem
    subst hnil
    exact ⟨popped, Finset.Subset.rfl, fun _ h ↦ (List.not_mem_nil h).elim, hinv, by
      simp [collectCavityLoopM, TimeM.time_pure]⟩
  | succ k ih =>
    intro popped stack alive hor hinv hle
    cases stack with
    | nil =>
      exact ⟨popped, Finset.Subset.rfl, fun _ h ↦ (List.not_mem_nil h).elim, hinv, by
        simp [collectCavityLoopM, TimeM.time_pure]⟩
    | cons f rest =>
      have hf := hinv.2.2.2.1 f List.mem_cons_self
      have hnd_cons := List.nodup_cons.mp hinv.2.1
      set popped' := insert f popped
      have hpop' : ∀ g ∈ popped', g ∈ aliveFaceSet st ∧ faceConflicts R st.faces[g]! r := by
        intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hg'
        · exact ⟨hf.1, hf.2.1⟩
        · exact hinv.2.2.1 g hg'
      have hstk' : ∀ g ∈ rest, g ∈ aliveFaceSet st ∧ faceConflicts R st.faces[g]! r ∧
          g ∉ popped' := by
        intro g hg
        have hg0 := hinv.2.2.2.1 g (List.mem_cons_of_mem f hg)
        refine ⟨hg0.1, hg0.2.1, fun hm ↦ ?_⟩
        rcases Finset.mem_insert.mp hm with rfl | h2
        · exact hnd_cons.1 hg
        · exact hg0.2.2 h2
      have hal' : ∀ g < st.faces.size,
          alive[g]! = true ↔ (g ∈ aliveFaceSet st ∧ g ∉ popped' ∧ g ∉ rest) := fun g hg ↦ by
        rw [hinv.2.2.2.2.1 g hg]
        simp only [popped', Finset.mem_insert, List.mem_cons, not_or]; tauto
      have hclose0 : ∀ g ∈ popped', ∀ e' < 3, (g ≠ f ∨ e' ∈ (∅ : Finset ℕ)) →
          faceConflicts R st.faces[(st.twins[3 * g + e']!).1]! r →
          (st.twins[3 * g + e']!).1 ∈ popped' ∨ (st.twins[3 * g + e']!).1 ∈ rest := by
        intro g hg e' he' hor0 hcf
        have hgf : g ≠ f := hor0.elim id (fun h ↦ (Finset.notMem_empty _ h).elim)
        have hg_old : g ∈ popped := (Finset.mem_insert.mp hg).resolve_left hgf
        rcases hinv.2.2.2.2.2.1 g hg_old e' he' hcf with h1 | h2
        · exact Or.inl (Finset.mem_insert_of_mem h1)
        · rcases List.mem_cons.mp h2 with heq | hrest
          · exact Or.inl (heq ▸ Finset.mem_insert_self f popped)
          · exact Or.inr hrest
      have hhor0 : ∀ x, x ∈ hor ↔ ∃ g ∈ popped', ∃ e' < 3, (g ≠ f ∨ e' ∈ (∅ : Finset ℕ)) ∧
          ¬faceConflicts R st.faces[(st.twins[3 * g + e']!).1]! r ∧
          x = (st.twins[3 * g + e']!, triEdge st.faces[g]! e') := by
        intro x; rw [hinv.2.2.2.2.2.2.1 x]
        constructor
        · rintro ⟨g, hg, e', he', hnc, hx⟩
          exact ⟨g, Finset.mem_insert_of_mem hg, e', he',
            Or.inl (fun heq ↦ hf.2.2 (heq ▸ hg)), hnc, hx⟩
        · rintro ⟨g, hg, e', he', hor0, hnc, hx⟩
          have hgf : g ≠ f := hor0.elim id (fun h ↦ (Finset.notMem_empty _ h).elim)
          exact ⟨g, (Finset.mem_insert.mp hg).resolve_left hgf, e', he', hnc, hx⟩
      have hlen0 : hor.length = (((popped' ×ˢ Finset.range 3).filter
          (fun p ↦ p.1 ≠ f ∨ p.2 ∈ (∅ : Finset ℕ))).filter
          (fun p ↦ ¬faceConflicts R st.faces[(st.twins[3 * p.1 + p.2]!).1]! r)).card := by
        rw [hinv.2.2.2.2.2.2.2]
        congr 1; ext ⟨g, e'⟩
        simp only [popped', Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
          Finset.notMem_empty, or_false]
        constructor
        · rintro ⟨⟨hg, he'⟩, hnc⟩
          exact ⟨⟨⟨Or.inr hg, he'⟩, fun heq ↦ hf.2.2 (heq ▸ hg)⟩, hnc⟩
        · rintro ⟨⟨⟨rfl | hg, he'⟩, hne⟩, hnc⟩
          · exact (hne rfl).elim
          · exact ⟨⟨hg, he'⟩, hnc⟩
      have hs0 := collectEdgeStep_spec hV hf.1 (e := 0) (by omega)
        (Finset.mem_insert_self f popped) (Finset.notMem_empty 0) (Finset.empty_subset _)
        hinv.1 hnd_cons.2 hpop' hstk' hal' hclose0 hhor0 hlen0
      have hs1 := collectEdgeStep_spec hV hf.1 (e := 1) (by omega)
        (Finset.mem_insert_self f popped) (by decide) (by decide)
        hs0.1 hs0.2.1 hpop' hs0.2.2.1 hs0.2.2.2.1 hs0.2.2.2.2.1 hs0.2.2.2.2.2.1 hs0.2.2.2.2.2.2
      have hs2 := collectEdgeStep_spec hV hf.1 (e := 2) (by omega)
        (Finset.mem_insert_self f popped) (by decide) (by decide)
        hs1.1 hs1.2.1 hpop' hs1.2.2.1 hs1.2.2.2.1 hs1.2.2.2.2.1 hs1.2.2.2.2.2.1 hs1.2.2.2.2.2.2
      have h3all : ∀ e' < 3, e' ∈ insert 2 (insert 1 (insert 0 (∅ : Finset ℕ))) := fun e' he' ↦ by
        rcases (show e' = 0 ∨ e' = 1 ∨ e' = 2 by omega) with rfl | rfl | rfl <;> decide
      have hinv2 : CavityDFSInv R st r popped'
          (collectEdgeStep R st r f 2 (collectEdgeStep R st r f 1
            (collectEdgeStep R st r f 0 (rest, alive, hor)))).1
          (collectEdgeStep R st r f 2 (collectEdgeStep R st r f 1
            (collectEdgeStep R st r f 0 (rest, alive, hor)))).2.1
          (collectEdgeStep R st r f 2 (collectEdgeStep R st r f 1
            (collectEdgeStep R st r f 0 (rest, alive, hor)))).2.2 := by
        refine ⟨hs2.1, hs2.2.1, hpop', hs2.2.2.1, hs2.2.2.2.1,
          fun g hg e' he' hcf ↦ hs2.2.2.2.2.1 g hg e' he' (Or.inr (h3all e' he')) hcf,
          fun x ↦ ?_, ?_⟩
        · rw [hs2.2.2.2.2.2.1 x]
          constructor
          · rintro ⟨g, hg, e', he', _, hnc, hx⟩; exact ⟨g, hg, e', he', hnc, hx⟩
          · rintro ⟨g, hg, e', he', hnc, hx⟩
            exact ⟨g, hg, e', he', Or.inr (h3all e' he'), hnc, hx⟩
        · rw [hs2.2.2.2.2.2.2]
          congr 1; ext ⟨g, e'⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          constructor
          · rintro ⟨⟨⟨hg, he'⟩, _⟩, hnc⟩; exact ⟨⟨hg, he'⟩, hnc⟩
          · rintro ⟨⟨hg, he'⟩, hnc⟩; exact ⟨⟨⟨hg, he'⟩, Or.inr (h3all e' he')⟩, hnc⟩
      have hcard_pop : popped'.card = popped.card + 1 := Finset.card_insert_of_notMem hf.2.2
      have hconf_ge : popped'.card ≤
          ((aliveFaceSet st).filter (fun g ↦ faceConflicts R st.faces[g]! r)).card :=
        Finset.card_le_card fun g hg ↦ Finset.mem_filter.mpr (hpop' g hg)
      obtain ⟨C, hC_sub, hC_stk, hC_inv, hC_time⟩ := ih popped' _ _ _ hinv2 (by omega)
      simp only [collectCavityLoopM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      refine ⟨C, Finset.Subset.trans (Finset.subset_insert f popped) hC_sub, ?_, hC_inv, ?_⟩
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact hC_sub (Finset.mem_insert_self g popped)
        · have hg_not_al : (collectEdgeStep R st r f 2 (collectEdgeStep R st r f 1
              (collectEdgeStep R st r f 0 (rest, alive, hor)))).2.1[g]! ≠ true := by
            intro ht
            have h1 := (hs2.2.2.2.1 g (Finset.mem_range.mp
              (Finset.mem_filter.mp (hstk' g hg').1).1)).mp ht
            have hstep_sub : ∀ (e : ℕ) (s : List ℕ × Array Bool × List ((ℕ × ℕ) × ℕ × ℕ)),
                g ∈ s.1 → g ∈ (collectEdgeStep R st r f e s).1 := fun e s hg ↦ by
              simp only [collectEdgeStep]; split_ifs <;>
                first | exact List.mem_cons_of_mem _ hg | exact hg
            have hmem2 : g ∈ (collectEdgeStep R st r f 2 (collectEdgeStep R st r f 1
                (collectEdgeStep R st r f 0 (rest, alive, hor)))).1 :=
              hstep_sub 2 _ (hstep_sub 1 _ (hstep_sub 0 _ hg'))
            exact h1.2.2 hmem2
          have h2 := hstk' g hg'
          have hmem2 : g ∈ (collectEdgeStep R st r f 2 (collectEdgeStep R st r f 1
              (collectEdgeStep R st r f 0 (rest, alive, hor)))).1 := by
            by_contra hnot
            exact hg_not_al ((hs2.2.2.2.1 g (Finset.mem_range.mp
              (Finset.mem_filter.mp h2.1).1)).mpr ⟨h2.1, h2.2.2, hnot⟩)
          exact hC_stk g hmem2
      · have hleC : popped'.card ≤ C.card := Finset.card_le_card hC_sub
        rw [hC_time, hcard_pop]; omega

/-- Complete specification of `collectCavityM`: finds the entire conflicting cavity `C` in
`4 * C.card + 1` ticks and returns exact alive flags and duplicate-free horizon edges. -/
theorem collectCavityM_spec {R : Array Point2D} {S : Finset ℕ} {st : SphereTri}
    (hV : SphereTriValid R S st) {r fSeed fuel : ℕ}
    (hr : r < R.size) (hrS : r ∉ S)
    (hfSeed : fSeed ∈ aliveFaceSet st) (hconfSeed : faceConflicts R st.faces[fSeed]! r)
    (hfuel : st.faces.size ≤ fuel) :
    let C := @Finset.filter ℕ (fun f ↦ faceConflicts R st.faces[f]! r) (Classical.decPred _)
      (aliveFaceSet st)
    let res := collectCavityM R st r fSeed fuel
    let alive' := res.ret.1
    let hor := res.ret.2
    IsCavityComp R st r C ∧
    res.time = 4 * C.card + 1 ∧
    alive'.size = st.faces.size ∧
    (∀ f < st.faces.size, alive'[f]! = true ↔ (f ∈ aliveFaceSet st ∧ f ∉ C)) ∧
    hor.length = (cavityHorizon st C).card ∧
    (hor.map Prod.snd).Nodup ∧
    (hor.map (fun x ↦ x.2.1)).Nodup ∧
    (hor.map (fun x ↦ x.2.2)).Nodup ∧
    (hor.map Prod.fst).Nodup ∧
    (∀ x, x ∈ hor ↔ ∃ f ∈ C, ∃ e < 3, (st.twins[3 * f + e]!).1 ∉ C ∧
      x = (st.twins[3 * f + e]!, triEdge st.faces[f]! e)) := by
  classical
  have hinv0 : CavityDFSInv R st r ∅ [fSeed] (st.alive.set! fSeed false) [] := by
    have hf_lt : fSeed < st.faces.size := Finset.mem_range.mp (Finset.mem_filter.mp hfSeed).1
    refine ⟨by rw [arrSet_size, hV.2.2.2.2.1], List.nodup_singleton _,
      fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun g hg ↦ by
        rw [List.mem_singleton.mp hg]; exact ⟨hfSeed, hconfSeed, Finset.notMem_empty _⟩,
      fun g hg ↦ ?_,
      fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ ↦ by simp, by simp⟩
    by_cases hgf : fSeed = g
    · subst hgf
      rw [arrSet_get_self st.alive fSeed false (by rw [hV.2.2.2.2.1]; exact hf_lt)]
      simp
    · rw [arrSet_get_ne st.alive fSeed g false (by rw [hV.2.2.2.2.1]; exact hg) hgf]
      simp only [aliveFaceSet_eq, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
        not_false_eq_true, List.mem_singleton, Ne.symm hgf, true_and, and_true, hg]
  have hconf_le : ((aliveFaceSet st).filter (fun f ↦ faceConflicts R st.faces[f]! r)).card -
      (∅ : Finset ℕ).card ≤ fuel := by
    have h1 : ((aliveFaceSet st).filter (fun f ↦ faceConflicts R st.faces[f]! r)).card ≤
        (Finset.range st.faces.size).card :=
      Finset.card_le_card (Finset.Subset.trans (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    rw [Finset.card_range] at h1; simp only [Finset.card_empty, Nat.sub_zero]; omega
  obtain ⟨C₀, _, hseed_C0, hinvC0, htimeC0⟩ :=
    collectCavityLoopM_spec hV fuel ∅ [fSeed] (st.alive.set! fSeed false) [] hinv0 hconf_le
  have hC0_comp : IsCavityComp R st r C₀ := by
    refine ⟨⟨fSeed, hseed_C0 fSeed List.mem_cons_self⟩,
      fun f hf ↦ (hinvC0.2.2.1 f hf).1,
      fun f hf ↦ (hinvC0.2.2.1 f hf).2,
      fun f hf e he hout hcf ↦ ?_⟩
    rcases hinvC0.2.2.2.2.2.1 f hf e he hcf with h1 | h2
    · exact hout h1
    · exact List.not_mem_nil h2
  have hcomplete := (horizon_single_cycle_and_complete hV hr hrS hC0_comp).2
  have hCeq : C₀ = (aliveFaceSet st).filter (fun f ↦ faceConflicts R st.faces[f]! r) := by
    ext f; simp only [Finset.mem_filter]
    exact ⟨fun hf ↦ hinvC0.2.2.1 f hf, fun ⟨ha, hc⟩ ↦ hcomplete f ha hc⟩
  subst hCeq
  set C := (aliveFaceSet st).filter (fun f ↦ faceConflicts R st.faces[f]! r)
  set hor := (collectCavityM R st r fSeed fuel).ret.2
  have hmem_hor : ∀ x, x ∈ hor ↔ ∃ f ∈ C, ∃ e < 3, (st.twins[3 * f + e]!).1 ∉ C ∧
      x = (st.twins[3 * f + e]!, triEdge st.faces[f]! e) := by
    intro x
    change x ∈ (collectCavityLoopM R st r [fSeed] (st.alive.set! fSeed false) [] fuel).ret.2 ↔ _
    rw [hinvC0.2.2.2.2.2.2.1 x]
    constructor
    · rintro ⟨f, hf, e, he, hnc, hx⟩
      exact ⟨f, hf, e, he, fun hm ↦ hnc (hC0_comp.2.2.1 _ hm), hx⟩
    · rintro ⟨f, hf, e, he, hout, hx⟩
      exact ⟨f, hf, e, he, hC0_comp.2.2.2 f hf e he hout, hx⟩
  have hmap_sub : ∀ e ∈ (hor.map Prod.snd), e ∈ cavityHorizon st C := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    obtain ⟨f, hf, slot, hslot, hout, rfl⟩ := (hmem_hor x).mp hx
    simp only [cavityHorizon_eq, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    exact ⟨(f, slot), ⟨⟨hf, hslot⟩, hout⟩, rfl⟩
  have hmap_surj : ∀ e ∈ cavityHorizon st C, e ∈ hor.map Prod.snd := by
    intro e he
    simp only [cavityHorizon_eq, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at he
    obtain ⟨⟨f, slot⟩, ⟨⟨hf, hslot⟩, hout⟩, rfl⟩ := he
    exact List.mem_map.mpr ⟨_, (hmem_hor _).mpr ⟨f, hf, slot, hslot, hout, rfl⟩, rfl⟩
  have htoFin : (hor.map Prod.snd).toFinset = cavityHorizon st C := by
    ext e; simp only [List.mem_toFinset]; exact ⟨hmap_sub e, hmap_surj e⟩
  -- Compare cardinalities to get `hor.length = (cavityHorizon st C).card` AND `(hor.map
  -- Prod.snd).Nodup`!
  have hlen_le : hor.length ≤ (cavityHorizon st C).card := by
    have h1 := hinvC0.2.2.2.2.2.2.2
    change hor.length = _ at h1
    rw [h1, cavityHorizon_eq]
    have hfil_eq : (C ×ˢ Finset.range 3).filter
        (fun p ↦ ¬faceConflicts R st.faces[(st.twins[3 * p.1 + p.2]!).1]! r) =
        (C ×ˢ Finset.range 3).filter (fun p ↦ (st.twins[3 * p.1 + p.2]!).1 ∉ C) := by
      ext ⟨f, e⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨fun ⟨⟨hf, he⟩, hnc⟩ ↦ ⟨⟨hf, he⟩, fun hm ↦ hnc (hC0_comp.2.2.1 _ hm)⟩,
        fun ⟨⟨hf, he⟩, hout⟩ ↦ ⟨⟨hf, he⟩, hC0_comp.2.2.2 f hf e he hout⟩⟩
    rw [hfil_eq]
    have hH_inj : Set.InjOn (fun p : ℕ × ℕ ↦ triEdge st.faces[p.1]! p.2)
        (((C ×ˢ Finset.range 3).filter
          (fun p ↦ (st.twins[3 * p.1 + p.2]!).1 ∉ C) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro ⟨f₁, e₁⟩ h1 ⟨f₂, e₂⟩ h2 heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1 h2
      by_contra hne_p
      have hfne : f₁ ≠ f₂ := by
        intro hfeq; subst hfeq
        have hsp := hV.2.2.2.2.2.2.1 f₁ (Finset.mem_range.mp (Finset.mem_filter.mp
          (hC0_comp.2.1 h1.1.1)).1) (Finset.mem_filter.mp (hC0_comp.2.1 h1.1.1)).2
        rcases (show e₁ = 0 ∨ e₁ = 1 ∨ e₁ = 2 by omega) with rfl | rfl | rfl <;>
        rcases (show e₂ = 0 ∨ e₂ = 1 ∨ e₂ = 2 by omega) with rfl | rfl | rfl <;>
        simp only [triEdge_eq, Prod.mk.injEq] at heq <;>
        first | exact hne_p rfl | exact hsp.1 heq.1 | exact hsp.1 heq.1.symm |
          exact hsp.2.1 heq.1 | exact hsp.2.1 heq.1.symm |
          exact hsp.2.2.1 heq.1 | exact hsp.2.2.1 heq.1.symm
      set u := (triEdge st.faces[f₁]! e₁).1; set v := (triEdge st.faces[f₁]! e₁).2
      have hsp1 := hV.2.2.2.2.2.2.1 f₁ (Finset.mem_range.mp (Finset.mem_filter.mp
        (hC0_comp.2.1 h1.1.1)).1) (Finset.mem_filter.mp (hC0_comp.2.1 h1.1.1)).2
      have hsp2 := hV.2.2.2.2.2.2.1 f₂ (Finset.mem_range.mp (Finset.mem_filter.mp
        (hC0_comp.2.1 h2.1.1)).1) (Finset.mem_filter.mp (hC0_comp.2.1 h2.1.1)).2
      have hncyc := hV.2.2.2.2.2.2.2.1 f₁ (Finset.mem_range.mp (Finset.mem_filter.mp
        (hC0_comp.2.1 h1.1.1)).1) f₂ (Finset.mem_range.mp (Finset.mem_filter.mp
        (hC0_comp.2.1 h2.1.1)).1) (Finset.mem_filter.mp (hC0_comp.2.1 h1.1.1)).2
        (Finset.mem_filter.mp (hC0_comp.2.1 h2.1.1)).2 hfne
      obtain ⟨ε₁, ε₂, _, _, _, _, h2D, h3D⟩ :=
        exists_eps_realizing_lex R (fun i j hi hj hne ↦ maximalChain_x_inj hV.1 hi hj hne) one_pos
      let P : ℕ → Point2D := fun i ↦ dual2DEps ε₁ R[i]!
      let L3 : ℕ → Point2D × ℝ := fun i ↦ lift3DEps ε₁ ε₂ R[i]!
      have hrot : ∀ (t : ℕ × ℕ × ℕ) (slot : ℕ), slot < 3 → triEdge t slot = (u, v) →
          t = (u, v, triVert t ((slot + 2) % 3)) ∨
          t = (v, triVert t ((slot + 2) % 3), u) ∨
          t = (triVert t ((slot + 2) % 3), u, v) := fun t slot hsl hte ↦ by
        rcases (show slot = 0 ∨ slot = 1 ∨ slot = 2 by omega) with rfl | rfl | rfl <;>
          simp only [triEdge_eq, Prod.mk.injEq] at hte
        · exact Or.inl (Prod.ext hte.1 (Prod.ext hte.2 rfl))
        · exact Or.inr (Or.inr (Prod.ext rfl (Prod.ext hte.1 hte.2)))
        · exact Or.inr (Or.inl (Prod.ext hte.2 (Prod.ext rfl hte.1)))
      have he1' : triEdge st.faces[f₁]! e₁ = (u, v) := rfl
      have he2' : triEdge st.faces[f₂]! e₂ = (u, v) := heq.symm
      have h1r := hrot _ e₁ h1.1.2 he1'; have h2r := hrot _ e₂ h2.1.2 he2'
      set w₁ := triVert st.faces[f₁]! ((e₁ + 2) % 3)
      set w₂ := triVert st.faces[f₂]! ((e₂ + 2) % 3)
      have hw_ne : w₁ ≠ w₂ := fun hweq ↦ by
        rw [hweq] at h1r
        rcases h1r with h1r | h1r | h1r <;> rcases h2r with h2r | h2r | h2r <;>
          rw [h1r, h2r] at hncyc <;>
          exact hncyc (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
            exact Or.inr (Or.inr rfl))
      rcases hsp1.2.2.2 with hfin1 | hinf1 <;> rcases hsp2.2.2.2 with hfin2 | hinf2
      · have hget : ∀ (t : ℕ × ℕ × ℕ) (w : ℕ),
            (t = (u, v, w) ∨ t = (v, w, u) ∨ t = (w, u, v)) →
            (t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
              ∀ m ∈ S, m ≠ t.1 → m ≠ t.2.1 → m ≠ t.2.2 →
                lexPos4 (orientMax R[t.1]! R[t.2.1]! R[t.2.2]! R[m]!)) →
            u ∈ S ∧ v ∈ S ∧ w ∈ S ∧ u ≠ v ∧ v ≠ w ∧ w ≠ u ∧
            ∀ m ∈ S, m ≠ u → m ≠ v → m ≠ w → 0 < det4Pt (L3 u) (L3 v) (L3 w) (L3 m) := by
          intro t w hor' ⟨c1, c2, c3, n1, n2, n3, hlo⟩
          have hpos : ∀ m ∈ S, m ≠ t.1 → m ≠ t.2.1 → m ≠ t.2.2 →
              0 < det4Pt (L3 t.1) (L3 t.2.1) (L3 t.2.2) (L3 m) := fun m hm d1 d2 d3 ↦
            (h3D _ _ _ _ (hV.2.2.1 _ c1) (hV.2.2.1 _ c2) (hV.2.2.1 _ c3) (hV.2.2.1 m hm)
              n1 n3.symm d1.symm n2 d2.symm d3.symm).2.mpr (hlo m hm d1 d2 d3)
          rcases hor' with rfl | rfl | rfl
          · exact ⟨c1, c2, c3, n1, n2, n3, hpos⟩
          · exact ⟨c3, c1, c2, n3, n1, n2, fun m hm d1 d2 d3 ↦ by
              rw [det4Pt_cyc2]; exact hpos m hm d2 d3 d1⟩
          · exact ⟨c2, c3, c1, n2, n3, n1, fun m hm d1 d2 d3 ↦ by
              rw [det4Pt_cyc1]; exact hpos m hm d3 d1 d2⟩
        obtain ⟨_, _, hw1S, _, hvw1, hw1u, hd1⟩ := hget _ w₁ h1r
          ⟨hfin1.1, hfin1.2.1, hfin1.2.2.1, hsp1.1, hsp1.2.1, hsp1.2.2.1, hfin1.2.2.2.2⟩
        obtain ⟨_, _, hw2S, _, hvw2, hw2u, hd2⟩ := hget _ w₂ h2r
          ⟨hfin2.1, hfin2.2.1, hfin2.2.2.1, hsp2.1, hsp2.2.1, hsp2.2.2.1, hfin2.2.2.2.2⟩
        have hp1 := hd1 w₂ hw2S hw2u hvw2.symm hw_ne.symm
        have hp2 := hd2 w₁ hw1S hw1u hvw1.symm hw_ne
        have : det4Pt (L3 u) (L3 v) (L3 w₁) (L3 w₂) = -det4Pt (L3 u) (L3 v) (L3 w₂) (L3 w₁) := by
          simp only [det4Pt_eq]; ring
        linarith
      · have huv_lt : u < R.size ∧ v < R.size := by
          rcases h1r with h | h | h <;> rw [h] at hfin1
          · exact ⟨hV.2.2.1 _ hfin1.1, hV.2.2.1 _ hfin1.2.1⟩
          · exact ⟨hV.2.2.1 _ hfin1.2.2.1, hV.2.2.1 _ hfin1.1⟩
          · exact ⟨hV.2.2.1 _ hfin1.2.1, hV.2.2.1 _ hfin1.2.2.1⟩
        have he2_0 : e₂ = 0 := by
          rcases (show e₂ = 0 ∨ e₂ = 1 ∨ e₂ = 2 by omega) with hh | hh | hh
          · exact hh
          · rw [hh] at he2'; simp only [triEdge_eq, hinf2.2.2.1, Prod.mk.injEq] at he2'; omega
          · rw [hh] at he2'; simp only [triEdge_eq, hinf2.2.2.1, Prod.mk.injEq] at he2'; omega
        rw [he2_0] at he2'; simp only [triEdge_eq, Prod.mk.injEq] at he2'
        have hccw1 : 0 < cross2D (P u) (P v) (P w₁) ∧ w₁ ∈ S ∧ w₁ ≠ u ∧ w₁ ≠ v := by
          have hc := (h2D _ _ _ (hV.2.2.1 _ hfin1.1) (hV.2.2.1 _ hfin1.2.1) (hV.2.2.1 _ hfin1.2.2.1)
            hsp1.1 hsp1.2.1 hsp1.2.2.1).2.mpr hfin1.2.2.2.1
          rcases h1r with h | h | h <;> rw [h] at hc hfin1 hsp1
          · exact ⟨hc, hfin1.2.2.1, hsp1.2.2.1, hsp1.2.1.symm⟩
          · exact ⟨by rw [cross2D_cyc]; exact hc, hfin1.2.1, hsp1.2.1, hsp1.1.symm⟩
          · exact ⟨by rw [← cross2D_cyc]; exact hc, hfin1.1, hsp1.1, hsp1.2.2.1.symm⟩
        have hsup := hinf2.2.2.2 w₁ hccw1.2.1 (he2'.1.symm ▸ hccw1.2.2.1)
          (he2'.2.symm ▸ hccw1.2.2.2)
        rw [he2'.1, he2'.2] at hsup
        have hp2 := (h2D v u w₁ huv_lt.2 huv_lt.1 (hV.2.2.1 _ hccw1.2.1)
          (by rw [← he2'.1, ← he2'.2]; exact hsp2.1.symm) hccw1.2.2.1.symm hccw1.2.2.2).2.mpr hsup
        have : cross2D (P u) (P v) (P w₁) = -cross2D (P v) (P u) (P w₁) := by
          simp only [cross2D_eq]; ring
        linarith
      · have huv_lt : u < R.size ∧ v < R.size := by
          rcases h2r with h | h | h <;> rw [h] at hfin2
          · exact ⟨hV.2.2.1 _ hfin2.1, hV.2.2.1 _ hfin2.2.1⟩
          · exact ⟨hV.2.2.1 _ hfin2.2.2.1, hV.2.2.1 _ hfin2.1⟩
          · exact ⟨hV.2.2.1 _ hfin2.2.1, hV.2.2.1 _ hfin2.2.2.1⟩
        have he1_0 : e₁ = 0 := by
          rcases (show e₁ = 0 ∨ e₁ = 1 ∨ e₁ = 2 by omega) with hh | hh | hh
          · exact hh
          · rw [hh] at he1'; simp only [triEdge_eq, hinf1.2.2.1, Prod.mk.injEq] at he1'; omega
          · rw [hh] at he1'; simp only [triEdge_eq, hinf1.2.2.1, Prod.mk.injEq] at he1'; omega
        rw [he1_0] at he1'; simp only [triEdge_eq, Prod.mk.injEq] at he1'
        have hccw2 : 0 < cross2D (P u) (P v) (P w₂) ∧ w₂ ∈ S ∧ w₂ ≠ u ∧ w₂ ≠ v := by
          have hc := (h2D _ _ _ (hV.2.2.1 _ hfin2.1) (hV.2.2.1 _ hfin2.2.1) (hV.2.2.1 _ hfin2.2.2.1)
            hsp2.1 hsp2.2.1 hsp2.2.2.1).2.mpr hfin2.2.2.2.1
          rcases h2r with h | h | h <;> rw [h] at hc hfin2 hsp2
          · exact ⟨hc, hfin2.2.2.1, hsp2.2.2.1, hsp2.2.1.symm⟩
          · exact ⟨by rw [cross2D_cyc]; exact hc, hfin2.2.1, hsp2.2.1, hsp2.1.symm⟩
          · exact ⟨by rw [← cross2D_cyc]; exact hc, hfin2.1, hsp2.1, hsp2.2.2.1.symm⟩
        have hsup := hinf1.2.2.2 w₂ hccw2.2.1 (he1'.1.symm ▸ hccw2.2.2.1)
          (he1'.2.symm ▸ hccw2.2.2.2)
        rw [he1'.1, he1'.2] at hsup
        have hp1 := (h2D v u w₂ huv_lt.2 huv_lt.1 (hV.2.2.1 _ hccw2.2.1)
          (by rw [← he1'.1, ← he1'.2]; exact hsp1.1.symm) hccw2.2.2.1.symm hccw2.2.2.2).2.mpr hsup
        have : cross2D (P u) (P v) (P w₂) = -cross2D (P v) (P u) (P w₂) := by
          simp only [cross2D_eq]; ring
        linarith
      · have hf1_inf : f₁ ∈ aliveInfFaceSet R.size st :=
          Finset.mem_filter.mpr ⟨hC0_comp.2.1 h1.1.1, hinf1.2.2.1⟩
        have hf2_inf : f₂ ∈ aliveInfFaceSet R.size st :=
          Finset.mem_filter.mpr ⟨hC0_comp.2.1 h2.1.1, hinf2.2.2.1⟩
        have heq_e : e₁ = e₂ := by
          have h1_lt : st.faces[f₁]!.1 < R.size ∧ st.faces[f₁]!.2.1 < R.size :=
            ⟨hV.2.2.1 _ hinf1.1, hV.2.2.1 _ hinf1.2.1⟩
          have h2_lt : st.faces[f₂]!.1 < R.size ∧ st.faces[f₂]!.2.1 < R.size :=
            ⟨hV.2.2.1 _ hinf2.1, hV.2.2.1 _ hinf2.2.1⟩
          rcases (show e₁ = 0 ∨ e₁ = 1 ∨ e₁ = 2 by omega) with rfl | rfl | rfl <;>
          rcases (show e₂ = 0 ∨ e₂ = 1 ∨ e₂ = 2 by omega) with rfl | rfl | rfl <;>
          simp only [triEdge_eq, hinf1.2.2.1, hinf2.2.2.1, Prod.mk.injEq] at he1' he2' <;> omega
        subst heq_e
        rcases (show e₁ = 0 ∨ e₁ = 1 ∨ e₁ = 2 by omega) with rfl | rfl | rfl
        · simp only [triEdge_eq, Prod.mk.injEq] at he1' he2'
          exact hfne
            ((sphereTriValid_inf_unique_at_vert hV hf1_inf hf2_inf).1 (he1'.1.trans he2'.1.symm))
        · simp only [triEdge_eq, Prod.mk.injEq] at he1' he2'
          exact hfne
            ((sphereTriValid_inf_unique_at_vert hV hf1_inf hf2_inf).2 (he1'.1.trans he2'.1.symm))
        · simp only [triEdge_eq, Prod.mk.injEq] at he1' he2'
          exact hfne
            ((sphereTriValid_inf_unique_at_vert hV hf1_inf hf2_inf).1 (he1'.2.trans he2'.2.symm))
    have hfil_dec :
        @Finset.filter (ℕ × ℕ) (fun p ↦ (st.twins[3 * p.1 + p.2]!).1 ∉ C) (Classical.decPred _)
          (C ×ˢ Finset.range 3) =
        (C ×ˢ Finset.range 3).filter (fun p ↦ (st.twins[3 * p.1 + p.2]!).1 ∉ C) := by
      ext p; simp
    rw [hfil_dec, Finset.card_image_of_injOn hH_inj]
  have hlen_ge : (cavityHorizon st C).card ≤ hor.length := by
    rw [← htoFin, ← List.length_map (f := Prod.snd)]
    exact List.toFinset_card_le _
  have hlen_eq : hor.length = (cavityHorizon st C).card := le_antisymm hlen_le hlen_ge
  have hnd_snd : (hor.map Prod.snd).Nodup := by
    have hnodup_of_card : ∀ (l : List (ℕ × ℕ)), l.toFinset.card = l.length → l.Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a tl ih =>
        intro hcard
        simp only [List.toFinset_cons, List.length_cons] at hcard
        by_cases hmem : a ∈ tl
        · have h1 : insert a tl.toFinset = tl.toFinset :=
            Finset.insert_eq_of_mem (List.mem_toFinset.mpr hmem)
          rw [h1] at hcard
          have hle := List.toFinset_card_le tl; omega
        · have h1 : (insert a tl.toFinset).card = tl.toFinset.card + 1 :=
            Finset.card_insert_of_notMem (by simpa using hmem)
          rw [h1] at hcard
          exact List.nodup_cons.mpr ⟨hmem, ih (by omega)⟩
    exact hnodup_of_card (hor.map Prod.snd) (by rw [htoFin, List.length_map, hlen_eq])
  obtain ⟨huniq_in, huniq_out⟩ := horizon_edge_unique_in_out hV hr hrS
  have hnd_u : (hor.map (fun x ↦ x.2.1)).Nodup := by
    rw [show (hor.map fun x ↦ x.2.1) = (hor.map Prod.snd).map Prod.fst by simp [List.map_map]]
    exact List.Nodup.map_on (fun a ha b hb heq ↦ Prod.ext heq
      (huniq_out a.1 a.2 b.2 (mem_cavityHorizon_imp_isHorizonEdge hC0_comp (hmap_sub a ha))
        (mem_cavityHorizon_imp_isHorizonEdge hC0_comp
          (by have hbm : (b.1, b.2) ∈ cavityHorizon st C := hmap_sub b hb; rwa [← heq] at hbm))))
      hnd_snd
  have hnd_v : (hor.map (fun x ↦ x.2.2)).Nodup := by
    rw [show (hor.map fun x ↦ x.2.2) = (hor.map Prod.snd).map Prod.snd by simp [List.map_map]]
    exact List.Nodup.map_on (fun a ha b hb heq ↦ Prod.ext
      (huniq_in a.1 b.1 a.2 (mem_cavityHorizon_imp_isHorizonEdge hC0_comp (hmap_sub a ha))
        (mem_cavityHorizon_imp_isHorizonEdge hC0_comp
          (by have hbm : (b.1, b.2) ∈ cavityHorizon st C := hmap_sub b hb; rwa [← heq] at hbm)))
      heq) hnd_snd
  have hnd_fst : (hor.map Prod.fst).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hi' : i < hor.length := by simpa using hi
    have hj' : j < hor.length := by simpa using hj
    simp only [List.getElem_map] at heq
    obtain ⟨f₁, hf₁, e₁, he₁, _, hxeq1⟩ := (hmem_hor hor[i]).mp (List.getElem_mem hi')
    obtain ⟨f₂, hf₂, e₂, he₂, _, hxeq2⟩ := (hmem_hor hor[j]).mp (List.getElem_mem hj')
    have htw_eq : st.twins[3 * f₁ + e₁]! = st.twins[3 * f₂ + e₂]! := by
      have h1 : hor[i].1 = st.twins[3 * f₁ + e₁]! := congrArg Prod.fst hxeq1
      have h2 : hor[j].1 = st.twins[3 * f₂ + e₂]! := congrArg Prod.fst hxeq2
      exact h1.symm.trans (heq.trans h2)
    have htw1 := hV.2.2.2.2.2.2.2.2.1 f₁ (Finset.mem_range.mp (Finset.mem_filter.mp
      (hC0_comp.2.1 hf₁)).1) (Finset.mem_filter.mp (hC0_comp.2.1 hf₁)).2 e₁ he₁
    have htw2 := hV.2.2.2.2.2.2.2.2.1 f₂ (Finset.mem_range.mp (Finset.mem_filter.mp
      (hC0_comp.2.1 hf₂)).1) (Finset.mem_filter.mp (hC0_comp.2.1 hf₂)).2 e₂ he₂
    have hback1 := htw1.2.2.2.1; rw [htw_eq] at hback1
    have hfe : (f₁, e₁) = (f₂, e₂) := hback1.symm.trans htw2.2.2.2.1
    have hsnd_eq : hor[i].2 = hor[j].2 := by
      rw [congrArg Prod.snd hxeq1, congrArg Prod.snd hxeq2,
        (Prod.mk.injEq _ _ _ _).mp hfe |>.1, (Prod.mk.injEq _ _ _ _).mp hfe |>.2]
    have hij : i = j :=
      (@List.Nodup.getElem_inj_iff _ (hor.map Prod.snd) hnd_snd i
        (by simp only [List.length_map]; exact hi') j
        (by simp only [List.length_map]; exact hj')).mp
        (by simp only [List.getElem_map]; exact hsnd_eq)
    exact Fin.ext hij
  refine ⟨hC0_comp, ?_, hinvC0.1, fun f hf ↦ ?_, hlen_eq, hnd_snd, hnd_u, hnd_v, hnd_fst, hmem_hor⟩
  · simp only [collectCavityM, TimeM.time_bind, TimeM.time_tick, htimeC0, Finset.card_empty,
      Nat.sub_zero]; omega
  · have h1 := hinvC0.2.2.2.2.1 f hf
    simp only [List.not_mem_nil, not_false_eq_true, and_true] at h1
    exact h1

end

end Papers.arxiv_2007_08123
