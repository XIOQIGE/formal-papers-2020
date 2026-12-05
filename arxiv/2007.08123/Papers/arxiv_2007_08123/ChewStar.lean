module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.ChewAngle
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cyclic Star Completeness & Global Non-Conflict Existence for `SphereTri`

Completes the closed 2-sphere triangulation theory built on `ChewAngle.lean`:

1. `sphereTriValid_star_single_cycle`: for every active site `v ∈ S`, iterating `nextAroundVert`
   from any incident alive `(f₀, s₀)` visits every alive face incident to `v` in a single cycle of
   exact length `vertDeg st v`.
2. `sphereTriValid_exists_nonconflict_inf`: for every candidate site `r ∉ S`, at least one alive
   infinite face of `st` does not conflict with `r`.
3. `sphereTriValid_seed_on_nbr`: if `w ∈ S` is an `x`-neighbor of `r ∉ S` in `S ∪ {r}`, then the
   star of `w` in `st` contains a conflicting face (via Lemma 6 and `cone_linear_max_le`).
4. `initSphereTriM`, `extractFinFacesM`: `O(k)` base 4-face tetrahedron and `O(F)` finite-face
   extraction yielding `IsPerturbedLowerHull R tris`.

## Main definitions
* `initSphereTriM`: constructs the base 4-face tetrahedron on `{a, b, c}` in `O(R.size)` ticks.
* `extractFinFacesM`: collects all alive finite faces of `st` in `O(st.faces.size)` ticks.

## Main results
* `sphereTriValid_star_single_cycle`, `sphereTriValid_exists_nonconflict_inf`,
  `sphereTriValid_seed_on_nbr`, `initSphereTriM_spec`, `extractFinFacesM_spec`.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: Cyclic star completeness around every active vertex -/

theorem iter_inj_cancel {α : Type*} {P : α → Prop} {step : α → α}
    (hpres : ∀ p, P p → P (step p)) (hinj : ∀ p q, P p → P q → step p = step q → p = q) :
    ∀ n p q, P p → P q → step^[n] p = step^[n] q → p = q := by
  have hiter : ∀ k r, P r → P (step^[k] r) := fun k r hr ↦ by
    induction k with
    | zero => exact hr
    | succ j ih => rw [Function.iterate_succ_apply']; exact hpres _ ih
  intro n; induction n with
  | zero => intro _ _ _ _ h; exact h
  | succ m ih =>
    intro p q hp hq h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    exact ih p q hp hq (hinj _ _ (hiter m p hp) (hiter m q hq) h)

theorem star_step_pres_inj {R : Array Point2D} {S : Finset ℕ} {st : SphereTri}
    (hV : SphereTriValid R S st) (v : ℕ) :
    let InStar : ℕ × ℕ → Prop := fun p ↦
      p.1 < st.faces.size ∧ st.alive[p.1]! = true ∧ p.2 < 3 ∧ triVert st.faces[p.1]! p.2 = v
    (∀ p, InStar p → InStar (nextAroundVert st p)) ∧
    (∀ p q, InStar p → InStar q → nextAroundVert st p = nextAroundVert st q → p = q) ∧
    (∀ p q, InStar p → InStar q → p.1 = q.1 → p = q) := by
  intro InStar
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f, s⟩ ⟨hf, hal, hs, hvs⟩
    have htw := hV.2.2.2.2.2.2.2.2.1 f hf hal s hs
    refine ⟨htw.1, htw.2.1, by dsimp only [nextAroundVert_eq]; omega, ?_⟩
    have he1 := triEdge_eq_triVert st.faces[f]! hs
    have he2 := triEdge_eq_triVert st.faces[(st.twins[3 * f + s]!).1]! htw.2.2.1
    have hmatch := htw.2.2.2.2
    rw [he1, he2, Prod.mk.injEq] at hmatch
    exact hmatch.2.trans hvs
  · rintro ⟨f1, s1⟩ ⟨f2, s2⟩ ⟨hf1, hal1, hs1, _⟩ ⟨hf2, hal2, hs2, _⟩ heq
    have htw1 := hV.2.2.2.2.2.2.2.2.1 f1 hf1 hal1 s1 hs1
    have htw2 := hV.2.2.2.2.2.2.2.2.1 f2 hf2 hal2 s2 hs2
    simp only [nextAroundVert_eq, Prod.mk.injEq] at heq
    have he2 : (st.twins[3 * f1 + s1]!).2 = (st.twins[3 * f2 + s2]!).2 := by
      have := htw1.2.2.1; have := htw2.2.2.1; omega
    have htw_eq : st.twins[3 * f1 + s1]! = st.twins[3 * f2 + s2]! := Prod.ext heq.1 he2
    have hback1 := htw1.2.2.2.1
    have hback2 := htw2.2.2.2.1
    rw [htw_eq] at hback1
    rw [hback1] at hback2
    exact hback2
  · rintro ⟨f, s1⟩ ⟨f', s2⟩ ⟨hf1, hal1, hs1, hv1⟩ ⟨_, _, hs2, hv2⟩ heq
    subst heq
    have hsp := hV.2.2.2.2.2.2.1 f hf1 hal1
    exact Prod.ext rfl (triVert_inj hsp.1 hsp.2.1 hsp.2.2.1 hs1 hs2 (hv1.trans hv2.symm))

theorem star_min_period {R : Array Point2D} {S : Finset ℕ} {st : SphereTri}
    (hV : SphereTriValid R S st) {v : ℕ} {p₀ : ℕ × ℕ}
    (hp₀ : p₀.1 < st.faces.size ∧ st.alive[p₀.1]! = true ∧ p₀.2 < 3 ∧
      triVert st.faces[p₀.1]! p₀.2 = v) :
    let step := nextAroundVert st
    ∃ L, 0 < L ∧ L ≤ vertDeg st v ∧ step^[L] p₀ = p₀ ∧
      (∀ j < L, 0 < j → step^[j] p₀ ≠ p₀) ∧
      (∀ i j, i < L → j < L → (step^[i] p₀).1 = (step^[j] p₀).1 → i = j) := by
  classical
  set step := nextAroundVert st
  obtain ⟨hpres, hinj, hfst⟩ := star_step_pres_inj hV v
  have hiter : ∀ n, (step^[n] p₀).1 < st.faces.size ∧ st.alive[(step^[n] p₀).1]! = true ∧
      (step^[n] p₀).2 < 3 ∧ triVert st.faces[(step^[n] p₀).1]! (step^[n] p₀).2 = v := fun n ↦ by
    induction n with
    | zero => exact hp₀
    | succ k ih => rw [Function.iterate_succ_apply']; exact hpres _ ih
  have hex_dup : ∃ a b, a < b ∧ b ≤ vertDeg st v ∧ (step^[a] p₀).1 = (step^[b] p₀).1 := by
    by_contra hno; push Not at hno
    have hinj' : Set.InjOn (fun j ↦ (step^[j] p₀).1) (Finset.range (vertDeg st v + 1)) := by
      intro a ha b hb hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd hab (hno a b hlt (by simp at hb; omega))
      · rfl
      · exact absurd hab.symm (hno b a hgt (by simp at ha; omega))
    have hsub : ∀ j ∈ Finset.range (vertDeg st v + 1), (step^[j] p₀).1 ∈ vertStarSet st v := by
      intro j _
      have hi := hiter j
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi.1, hi.2.1⟩,
          (triHasVert_iff_exists_slot v _).mpr ⟨_, hi.2.2.1, hi.2.2.2⟩⟩
    have hc := Finset.card_le_card_of_injOn _ hsub hinj'
    simp only [Finset.card_range] at hc; change vertDeg st v + 1 ≤ vertDeg st v at hc; omega
  obtain ⟨a, b, hab, hble, heq⟩ := hex_dup
  have hret : step^[b - a] p₀ = p₀ :=
    iter_inj_cancel hpres hinj a _ _ (hiter (b - a)) hp₀
      (by rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]
          exact (hfst _ _ (hiter a) (hiter b) heq).symm)
  let Q : ℕ → Prop := fun M ↦ 0 < M ∧ step^[M] p₀ = p₀
  have hexQ : ∃ M, Q M := ⟨b - a, by omega, hret⟩
  let L := Nat.find hexQ
  have hL := Nat.find_spec hexQ
  have hLle : L ≤ b - a := Nat.find_min' hexQ ⟨by omega, hret⟩
  refine ⟨L, hL.1, by omega, hL.2, fun j hj hj0 h ↦ Nat.find_min hexQ hj ⟨hj0, h⟩, ?_⟩
  intro i j hi hj heq'
  have hp := hfst _ _ (hiter i) (hiter j) heq'
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso
    have h0 : step^[j - i] p₀ = p₀ := iter_inj_cancel hpres hinj i _ _ (hiter (j - i)) hp₀
      (by rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]; exact hp.symm)
    exact Nat.find_min hexQ (by omega) ⟨by omega, h0⟩
  · rfl
  · exfalso
    have h0 : step^[i - j] p₀ = p₀ := iter_inj_cancel hpres hinj j _ _ (hiter (i - j)) hp₀
      (by rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]; exact hp)
    exact Nat.find_min hexQ (by omega) ⟨by omega, h0⟩

/-- Helper: a purely finite closed `nextAroundVert`-cycle around `v` has total interior angle
at least `2π`. -/
theorem star_fin_cycle_angle_ge {R : Array Point2D} {S : Finset ℕ} {st : SphereTri}
    (hV : SphereTriValid R S st) {ε₁ : ℝ}
    (h2D : ∀ i j l, i < R.size → j < R.size → l < R.size → i ≠ j → j ≠ l → l ≠ i →
      cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ≠ 0 ∧
      (0 < cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ↔
        lexPos2 (cross2DMax R[i]! R[j]! R[l]!)))
    {v : ℕ} {p₀ : ℕ × ℕ} {M : ℕ}
    (hp₀ : p₀.1 < st.faces.size ∧ st.alive[p₀.1]! = true ∧ p₀.2 < 3 ∧
      triVert st.faces[p₀.1]! p₀.2 = v)
    (hM0 : 0 < M) (hMret : (nextAroundVert st)^[M] p₀ = p₀)
    (hallfin : ∀ j < M, st.faces[((nextAroundVert st)^[j] p₀).1]!.2.2 < R.size) :
    let P : ℕ → Point2D := fun i ↦ dual2DEps ε₁ R[i]!
    let step := nextAroundVert st
    2 * Real.pi ≤ ((List.range M).map fun j ↦
      let p := step^[j] p₀
      let t := st.faces[p.1]!
      ccwAngle (P v) (P (triVert t ((p.2 + 1) % 3))) (P (triVert t ((p.2 + 2) % 3)))).sum := by
  let P : ℕ → Point2D := fun i ↦ dual2DEps ε₁ R[i]!
  set step := nextAroundVert st
  obtain ⟨hpres, _, _⟩ := star_step_pres_inj hV v
  have hiter : ∀ n, (step^[n] p₀).1 < st.faces.size ∧ st.alive[(step^[n] p₀).1]! = true ∧
      (step^[n] p₀).2 < 3 ∧ triVert st.faces[(step^[n] p₀).1]! (step^[n] p₀).2 = v := fun n ↦ by
    induction n with
    | zero => exact hp₀
    | succ k ih => rw [Function.iterate_succ_apply']; exact hpres _ ih
  let Vrev : List Point2D := (List.range M).map fun i ↦
    let p := step^[M - 1 - i] p₀
    P (triVert st.faces[p.1]! ((p.2 + 1) % 3))
  have hVlen : Vrev.length = M := by simp [Vrev]
  have hstep_m : ∀ j,
      triVert st.faces[(step^[j + 1] p₀).1]! (((step^[j + 1] p₀).2 + 2) % 3) =
        triVert st.faces[(step^[j] p₀).1]! (((step^[j] p₀).2 + 1) % 3) := by
    intro j
    set p := step^[j] p₀
    have hp : p.1 < st.faces.size ∧ st.alive[p.1]! = true ∧ p.2 < 3 ∧
        triVert st.faces[p.1]! p.2 = v := hiter j
    have htw := hV.2.2.2.2.2.2.2.2.1 p.1 hp.1 hp.2.1 p.2 hp.2.2.1
    rw [Function.iterate_succ_apply']
    change triVert st.faces[(st.twins[3 * p.1 + p.2]!).1]!
      ((((st.twins[3 * p.1 + p.2]!).2 + 1) % 3 + 2) % 3) =
      triVert st.faces[p.1]! ((p.2 + 1) % 3)
    have hmod : (((st.twins[3 * p.1 + p.2]!).2 + 1) % 3 + 2) % 3 =
        (st.twins[3 * p.1 + p.2]!).2 := by
      have := htw.2.2.1; omega
    rw [hmod]
    have he1 := triEdge_eq_triVert st.faces[p.1]! hp.2.2.1
    have he2 := triEdge_eq_triVert st.faces[(st.twins[3 * p.1 + p.2]!).1]! htw.2.2.1
    have hm := htw.2.2.2.2; rw [he1, he2, Prod.mk.injEq] at hm; exact hm.1
  have hV_next : ∀ i < M,
      Vrev[(i + 1) % M]! =
        P (triVert st.faces[(step^[M - 1 - i] p₀).1]!
          (((step^[M - 1 - i] p₀).2 + 2) % 3)) := by
    intro i hi
    have hlt : (i + 1) % M < Vrev.length := by rw [hVlen]; exact Nat.mod_lt _ hM0
    rw [getElem!_pos Vrev _ hlt]; simp only [Vrev, List.getElem_map, List.getElem_range]
    by_cases hi1 : i + 1 < M
    · rw [Nat.mod_eq_of_lt hi1]
      have hsub : M - 1 - i = (M - 1 - (i + 1)) + 1 := by omega
      rw [hsub, hstep_m]
    · have hiM : i = M - 1 := by omega
      subst hiM
      rw [show (M - 1 + 1) % M = 0 by rw [show M - 1 + 1 = M by omega, Nat.mod_self],
        Nat.sub_zero, Nat.sub_self]
      have h1 := hstep_m (M - 1)
      rw [show M - 1 + 1 = M by omega, hMret] at h1
      exact congrArg P h1.symm
  have hccw_rev : ∀ i (hi : i < Vrev.length),
      0 < cross2D (P v) Vrev[i] Vrev[(i + 1) % Vrev.length]! := by
    intro i hi
    have hiM : i < M := by rwa [hVlen] at hi
    rw [hVlen, hV_next i hiM]; simp only [Vrev, List.getElem_map, List.getElem_range]
    set p := step^[M - 1 - i] p₀
    have hp : p.1 < st.faces.size ∧ st.alive[p.1]! = true ∧ p.2 < 3 ∧
        triVert st.faces[p.1]! p.2 = v := hiter (M - 1 - i)
    have hfin_i : st.faces[p.1]!.2.2 < R.size := hallfin (M - 1 - i) (by omega)
    have hsp := hV.2.2.2.2.2.2.1 p.1 hp.1 hp.2.1
    rcases hsp.2.2.2 with hfin | hinf
    · have hc0 := (h2D _ _ _ (hV.2.2.1 _ hfin.1) (hV.2.2.1 _ hfin.2.1) (hV.2.2.1 _ hfin.2.2.1)
        hsp.1 hsp.2.1 hsp.2.2.1).2.mpr hfin.2.2.2.1
      change 0 < cross2D (P v) (P (triVert st.faces[p.1]! ((p.2 + 1) % 3)))
        (P (triVert st.faces[p.1]! ((p.2 + 2) % 3)))
      rw [← hp.2.2.2]
      rcases (show p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2 by have := hp.2.2.1; omega) with h | h | h <;>
        simp only [h, triVert_eq]
      · exact hc0
      · rw [← cross2D_cyc]; exact hc0
      · rw [cross2D_cyc]; exact hc0
    · omega
  have hge := ccw_cycle_angle_sum_ge_two_pi Vrev (by omega) hccw_rev
  have hsum_eq :
      ((List.range Vrev.length).map fun i ↦
        ccwAngle (P v) Vrev[i]! Vrev[(i + 1) % Vrev.length]!).sum =
      ((List.range M).map fun j ↦
        let p := step^[j] p₀
        let t := st.faces[p.1]!
        ccwAngle (P v) (P (triVert t ((p.2 + 1) % 3))) (P (triVert t ((p.2 + 2) % 3)))).sum := by
    rw [hVlen]
    let g : ℕ → ℝ := fun j ↦
      let p := step^[j] p₀
      let t := st.faces[p.1]!
      ccwAngle (P v) (P (triVert t ((p.2 + 1) % 3))) (P (triVert t ((p.2 + 2) % 3)))
    have hrev_eq : ((List.range M).map fun i ↦
        ccwAngle (P v) Vrev[i]! Vrev[(i + 1) % M]!) = ((List.range M).map g).reverse := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      have hiM : i < M := by simp only [List.length_map, List.length_range] at h1; exact h1
      rw [List.getElem_map, List.getElem_range, List.getElem_reverse, List.getElem_map,
        List.getElem_range]
      simp only [List.length_map, List.length_range]
      rw [hV_next i hiM, getElem!_pos Vrev i (by rw [hVlen]; exact hiM)]
      simp only [Vrev, List.getElem_map, List.getElem_range, g]
    rw [hrev_eq, List.sum_reverse]
  push_cast at hge
  dsimp only [P] at hge hsum_eq
  linarith

/-- **Single-cycle star completeness**: for every active vertex `v ∈ S`, iterating `nextAroundVert`
from any incident alive `(f₀, s₀)` returns to `(f₀, s₀)` in exactly `vertDeg st v` steps and
visits every alive face incident to `v`. -/
theorem sphereTriValid_star_single_cycle {R : Array Point2D} {S : Finset ℕ} {st : SphereTri}
    (hV : SphereTriValid R S st) {v : ℕ} (hv : v ∈ S)
    {f₀ s₀ : ℕ} (hf₀ : f₀ < st.faces.size) (hal₀ : st.alive[f₀]! = true)
    (hs₀ : s₀ < 3) (hv₀ : triVert st.faces[f₀]! s₀ = v) :
    let step := nextAroundVert st
    let d := vertDeg st v
    0 < d ∧
    step^[d] (f₀, s₀) = (f₀, s₀) ∧
    (∀ j < d, 0 < j → step^[j] (f₀, s₀) ≠ (f₀, s₀)) ∧
    (∀ f ∈ vertStarSet st v, ∃ j < d, (step^[j] (f₀, s₀)).1 = f) := by
  classical
  set step := nextAroundVert st
  obtain ⟨hpres, hinj, hfst⟩ := star_step_pres_inj hV v
  have hp₀ : (f₀, s₀).1 < st.faces.size ∧ st.alive[(f₀, s₀).1]! = true ∧ (f₀, s₀).2 < 3 ∧
      triVert st.faces[(f₀, s₀).1]! (f₀, s₀).2 = v := ⟨hf₀, hal₀, hs₀, hv₀⟩
  obtain ⟨L, hL0, hLle, hLret, hLmin, horb_inj⟩ := star_min_period hV hp₀
  suffices hcov : ∀ f ∈ vertStarSet st v, ∃ j < L, (step^[j] (f₀, s₀)).1 = f by
    have hLge : vertDeg st v ≤ L := by
      have hsub : vertStarSet st v ⊆ (Finset.range L).image (fun j ↦ (step^[j] (f₀, s₀)).1) := by
        intro f hf; obtain ⟨j, hj, rfl⟩ := hcov f hf
        exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
      have hc := Finset.card_image_le (s := Finset.range L)
        (f := fun j ↦ (step^[j] (f₀, s₀)).1)
      rw [Finset.card_range] at hc
      exact le_trans (Finset.card_le_card hsub) hc
    have hLeq : L = vertDeg st v := le_antisymm hLle hLge
    rw [← hLeq]; exact ⟨hL0, hLret, hLmin, hcov⟩
  obtain ⟨ε₁, ε₂, _, _, _, _, h2D, h3D⟩ :=
    exists_eps_realizing_lex R (fun i j hi hj hne ↦ maximalChain_x_inj hV.1 hi hj hne) one_pos
  let P : ℕ → Point2D := fun i ↦ dual2DEps ε₁ R[i]!
  have hfin_disj : ∀ (f₁ : ℕ), f₁ ∈ aliveFinFaceSet R.size st →
      ∀ (f₂ : ℕ), f₂ ∈ aliveFinFaceSet R.size st → f₁ ≠ f₂ →
      OpenTri (P st.faces[f₁]!.1) (P st.faces[f₁]!.2.1) (P st.faces[f₁]!.2.2) ∩
      OpenTri (P st.faces[f₂]!.1) (P st.faces[f₂]!.2.1) (P st.faces[f₂]!.2.2) = ∅ :=
    fun _ hf₁ _ hf₂ hne ↦ sphereTriValid_fin_openTri_disjoint hV h2D h3D hf₁ hf₂ hne
  intro f₁ hf₁
  by_contra hmiss; push Not at hmiss
  have hf₁_a := (Finset.mem_filter.mp hf₁).1
  have hf₁_lt : f₁ < st.faces.size := Finset.mem_range.mp (Finset.mem_filter.mp hf₁_a).1
  have hf₁_al : st.alive[f₁]! = true := (Finset.mem_filter.mp hf₁_a).2
  obtain ⟨s₁, hs₁, hvs₁⟩ := (triHasVert_iff_exists_slot v _).mp (Finset.mem_filter.mp hf₁).2
  have hp₁ : (f₁, s₁).1 < st.faces.size ∧ st.alive[(f₁, s₁).1]! = true ∧ (f₁, s₁).2 < 3 ∧
      triVert st.faces[(f₁, s₁).1]! (f₁, s₁).2 = v := ⟨hf₁_lt, hf₁_al, hs₁, hvs₁⟩
  obtain ⟨L₁, hL₁0, _, hL₁ret, _, horb1_inj⟩ := star_min_period hV hp₁
  have hiter0 : ∀ n, (step^[n] (f₀, s₀)).1 < st.faces.size ∧
      st.alive[(step^[n] (f₀, s₀)).1]! = true ∧ (step^[n] (f₀, s₀)).2 < 3 ∧
      triVert st.faces[(step^[n] (f₀, s₀)).1]! (step^[n] (f₀, s₀)).2 = v := fun n ↦ by
    induction n with
    | zero => exact hp₀
    | succ k ih => rw [Function.iterate_succ_apply']; exact hpres _ ih
  have hiter1 : ∀ n, (step^[n] (f₁, s₁)).1 < st.faces.size ∧
      st.alive[(step^[n] (f₁, s₁)).1]! = true ∧ (step^[n] (f₁, s₁)).2 < 3 ∧
      triVert st.faces[(step^[n] (f₁, s₁)).1]! (step^[n] (f₁, s₁)).2 = v := fun n ↦ by
    induction n with
    | zero => exact hp₁
    | succ k ih => rw [Function.iterate_succ_apply']; exact hpres _ ih
  have horb_disj : ∀ i < L, ∀ j < L₁, (step^[i] (f₀, s₀)).1 ≠ (step^[j] (f₁, s₁)).1 := by
    intro i hi j hj heq
    have hp := hfst _ _ (hiter0 i) (hiter1 j) heq
    have hmod_ret : ∀ k, step^[k * L] (f₀, s₀) = (f₀, s₀) := fun k ↦ by
      induction k with
      | zero => simp only [zero_mul, Function.iterate_zero_apply]
      | succ m ih => rw [Nat.succ_mul, Function.iterate_add_apply, hLret, ih]
    have hge : j ≤ i + (j + 1) * L := by
      have : j + 1 ≤ (j + 1) * L := Nat.le_mul_of_pos_right _ hL0; omega
    have hstep_b : step^[i + (j + 1) * L - j] (f₀, s₀) = (f₁, s₁) :=
      iter_inj_cancel hpres hinj j _ _ (hiter0 _) hp₁
        (by rw [← Function.iterate_add_apply,
              show j + (i + (j + 1) * L - j) = i + (j + 1) * L by omega,
              Function.iterate_add_apply, hmod_ret (j + 1), hp])
    set k := i + (j + 1) * L - j
    have hdiv : k = k % L + (k / L) * L := by
      have := Nat.div_add_mod k L; rw [Nat.mul_comm] at this; omega
    rw [hdiv, Function.iterate_add_apply, hmod_ret (k / L)] at hstep_b
    exact hmiss (k % L) (Nat.mod_lt k hL0) (congrArg Prod.fst hstep_b)
  have hinf_in_orb : ∀ (p : ℕ × ℕ) (M : ℕ),
      (p.1 < st.faces.size ∧ st.alive[p.1]! = true ∧ p.2 < 3 ∧
        triVert st.faces[p.1]! p.2 = v) → 0 < M → step^[M] p = p →
      (∃ j < M, st.faces[(step^[j] p).1]!.2.2 = R.size) →
      ∃ j < M, (step^[j] p).1 ∈ aliveInfFaceSet R.size st ∧
        st.faces[(step^[j] p).1]!.1 = v := by
    intro p M hpM hM0 hMret ⟨j, hj, hinf⟩
    have hiter' : ∀ n, (step^[n] p).1 < st.faces.size ∧ st.alive[(step^[n] p).1]! = true ∧
        (step^[n] p).2 < 3 ∧ triVert st.faces[(step^[n] p).1]! (step^[n] p).2 = v := fun n ↦ by
      induction n with
      | zero => exact hpM
      | succ k ih => rw [Function.iterate_succ_apply']; exact hpres _ ih
    have hp := hiter' j
    have hv_lt : v < R.size := hV.2.2.1 v hv
    have hs_lt2 : (step^[j] p).2 = 0 ∨ (step^[j] p).2 = 1 := by
      have := hp.2.2.1; have := hp.2.2.2
      rcases (show (step^[j] p).2 = 0 ∨ (step^[j] p).2 = 1 ∨ (step^[j] p).2 = 2 by omega) with
        h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · rw [h] at this; simp only [triVert_eq] at this; omega
    rcases hs_lt2 with hs0 | hs1'
    · refine ⟨j, hj,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.1, hp.2.1⟩, hinf⟩,
        ?_⟩
      have := hp.2.2.2; rw [hs0] at this; exact this
    · have htw := hV.2.2.2.2.2.2.2.2.1 (step^[j] p).1 hp.1 hp.2.1 1 (by omega)
      have he1 : triEdge st.faces[(step^[j] p).1]! 1 = (v, R.size) := by
        rw [triEdge_eq_triVert _ (by omega)]; simp only [triVert_eq, hinf]
        have := hp.2.2.2; rw [hs1'] at this; simp only [triVert_eq] at this; exact Prod.ext this rfl
      have hmatch := htw.2.2.2.2; rw [he1] at hmatch
      have hnxt_f : (step^[j + 1] p).1 = (st.twins[3 * (step^[j] p).1 + 1]!).1 := by
        rw [Function.iterate_succ_apply']; simp only [step, nextAroundVert_eq, hs1']
      have he2 := triEdge_eq_triVert st.faces[(st.twins[3 * (step^[j] p).1 + 1]!).1]! htw.2.2.1
      rw [he2, Prod.mk.injEq] at hmatch
      have hsp' := hV.2.2.2.2.2.2.1 _ htw.1 htw.2.1
      have hinf' : st.faces[(st.twins[3 * (step^[j] p).1 + 1]!).1]!.2.2 = R.size := by
        rcases hsp'.2.2.2 with hfin | hinf''
        · have hv_lt' : ∀ s < 3,
              triVert st.faces[(st.twins[3 * (step^[j] p).1 + 1]!).1]! s < R.size := fun s hs ↦ by
            rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;>
              [exact hV.2.2.1 _ hfin.1; exact hV.2.2.1 _ hfin.2.1; exact hV.2.2.1 _ hfin.2.2.1]
          have := hv_lt' _ htw.2.2.1; omega
        · exact hinf''.2.2.1
      have he'2 : (st.twins[3 * (step^[j] p).1 + 1]!).2 = 2 := by
        rcases hsp'.2.2.2 with hfin | hinf''
        · have := hV.2.2.1 _ hfin.2.2.1; omega
        · rcases (show (st.twins[3 * (step^[j] p).1 + 1]!).2 = 0 ∨
              (st.twins[3 * (step^[j] p).1 + 1]!).2 = 1 ∨
              (st.twins[3 * (step^[j] p).1 + 1]!).2 = 2 by have := htw.2.2.1; omega) with h | h | h
          · rw [h] at hmatch; have := hV.2.2.1 _ hinf''.1; simp [triVert_eq] at hmatch; omega
          · rw [h] at hmatch; have := hV.2.2.1 _ hinf''.2.1; simp [triVert_eq] at hmatch; omega
          · exact h
      have hf'1 : st.faces[(st.twins[3 * (step^[j] p).1 + 1]!).1]!.1 = v := by
        rw [he'2] at hmatch; simpa [triVert_eq] using hmatch.2
      have hst : step^[(j + 1) % M] p = step^[j + 1] p := by
        by_cases hj1 : j + 1 < M
        · rw [Nat.mod_eq_of_lt hj1]
        · rw [show j + 1 = M by omega, Nat.mod_self, hMret]; rfl
      refine ⟨(j + 1) % M, Nat.mod_lt _ hM0, ?_, ?_⟩
      · rw [hst, hnxt_f]
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htw.1, htw.2.1⟩, hinf'⟩
      · rw [hst, hnxt_f]; exact hf'1
  have hno_extra : ∀ (p : ℕ × ℕ) (M : ℕ),
      (p.1 < st.faces.size ∧ st.alive[p.1]! = true ∧ p.2 < 3 ∧
        triVert st.faces[p.1]! p.2 = v) → 0 < M → step^[M] p = p →
      (∀ a b, a < M → b < M → (step^[a] p).1 = (step^[b] p).1 → a = b) →
      (∀ j < M, st.faces[(step^[j] p).1]!.2.2 < R.size) →
      ∀ f_ex ∈ vertStarSet st v, (∀ j < M, (step^[j] p).1 ≠ f_ex) → False := by
    intro p M hpM hM0 hMret hMinj hallfin f_ex hf_ex hdisj_ex
    have hiter' : ∀ n, (step^[n] p).1 < st.faces.size ∧ st.alive[(step^[n] p).1]! = true ∧
        (step^[n] p).2 < 3 ∧ triVert st.faces[(step^[n] p).1]! (step^[n] p).2 = v := fun n ↦ by
      induction n with
      | zero => exact hpM
      | succ k ih => rw [Function.iterate_succ_apply']; exact hpres _ ih
    have hge2pi := star_fin_cycle_angle_ge hV h2D hpM hM0 hMret hallfin
    let pairAt : ℕ × ℕ → Point2D × Point2D := fun q ↦
      let t := st.faces[q.1]!
      (P (triVert t ((q.2 + 1) % 3)), P (triVert t ((q.2 + 2) % 3)))
    let L_cyc := (List.range M).map fun j ↦ pairAt (step^[j] p)
    have hcyc_prop : ∀ j < M,
        (step^[j] p).1 ∈ aliveFinFaceSet R.size st ∧
        0 < cross2D (P v) (pairAt (step^[j] p)).1 (pairAt (step^[j] p)).2 ∧
        OpenTri (P v) (pairAt (step^[j] p)).1 (pairAt (step^[j] p)).2 =
          OpenTri (P st.faces[(step^[j] p).1]!.1)
            (P st.faces[(step^[j] p).1]!.2.1) (P st.faces[(step^[j] p).1]!.2.2) := by
      intro j hj
      have hp := hiter' j
      have hmem : (step^[j] p).1 ∈ aliveFinFaceSet R.size st :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.1, hp.2.1⟩, hallfin j hj⟩
      have hsp := hV.2.2.2.2.2.2.1 _ hp.1 hp.2.1
      rcases hsp.2.2.2 with hfin | hinf
      · have hc0 := (h2D _ _ _ (hV.2.2.1 _ hfin.1) (hV.2.2.1 _ hfin.2.1) (hV.2.2.1 _ hfin.2.2.1)
          hsp.1 hsp.2.1 hsp.2.2.1).2.mpr hfin.2.2.2.1
        refine ⟨hmem, ?_, ?_⟩
        · rw [← hp.2.2.2]
          rcases (show (step^[j] p).2 = 0 ∨ (step^[j] p).2 = 1 ∨ (step^[j] p).2 = 2 by
              have := hp.2.2.1; omega) with h | h | h <;> simp only [pairAt, h, triVert_eq]
          · exact hc0
          · rw [← cross2D_cyc]; exact hc0
          · rw [cross2D_cyc]; exact hc0
        · rw [← hp.2.2.2]
          rcases (show (step^[j] p).2 = 0 ∨ (step^[j] p).2 = 1 ∨ (step^[j] p).2 = 2 by
              have := hp.2.2.1; omega) with h | h | h
          · simp only [pairAt, h, triVert_eq]
          · simp only [pairAt, h, triVert_eq]; ext X; simp only [openTri_eq,
            Set.mem_ofPred_eq]; tauto
          · simp only [pairAt, h, triVert_eq]; ext X; simp only [openTri_eq,
            Set.mem_ofPred_eq]; tauto
      · have := hallfin j hj; omega
    have hcyc_disj : ∀ a b (ha : a < L_cyc.length) (hb : b < L_cyc.length), a ≠ b →
        OpenTri (P v) L_cyc[a].1 L_cyc[a].2 ∩ OpenTri (P v) L_cyc[b].1 L_cyc[b].2 = ∅ := by
      intro a b ha hb hab
      have ha' : a < M := by simp only [L_cyc, List.length_map, List.length_range] at ha; exact ha
      have hb' : b < M := by simp only [L_cyc, List.length_map, List.length_range] at hb; exact hb
      simp only [L_cyc, List.getElem_map, List.getElem_range]
      rw [(hcyc_prop a ha').2.2, (hcyc_prop b hb').2.2]
      exact hfin_disj _ (hcyc_prop a ha').1 _ (hcyc_prop b hb').1
        (fun heq ↦ hab (hMinj a b ha' hb' heq))
    have hcyc_sum : (L_cyc.map fun q ↦ ccwAngle (P v) q.1 q.2).sum =
        ((List.range M).map fun j ↦
          let q := step^[j] p
          let t := st.faces[q.1]!
          ccwAngle (P v) (P (triVert t ((q.2 + 1) % 3))) (P (triVert t ((q.2 + 2) % 3)))).sum := by
      simp only [L_cyc, List.map_map, Function.comp_def, pairAt]
    have hex_a := (Finset.mem_filter.mp hf_ex).1
    have hex_lt : f_ex < st.faces.size := Finset.mem_range.mp (Finset.mem_filter.mp hex_a).1
    have hex_al : st.alive[f_ex]! = true := (Finset.mem_filter.mp hex_a).2
    have hsp_ex := hV.2.2.2.2.2.2.1 f_ex hex_lt hex_al
    rcases hsp_ex.2.2.2 with hfin_ex | hinf_ex
    · obtain ⟨s_ex, hs_ex, hvs_ex⟩ :=
        (triHasVert_iff_exists_slot v _).mp (Finset.mem_filter.mp hf_ex).2
      have hc0 := (h2D _ _ _ (hV.2.2.1 _ hfin_ex.1) (hV.2.2.1 _ hfin_ex.2.1)
        (hV.2.2.1 _ hfin_ex.2.2.1) hsp_ex.1 hsp_ex.2.1 hsp_ex.2.2.1).2.mpr hfin_ex.2.2.2.1
      have hex_ccw : 0 < cross2D (P v) (pairAt (f_ex, s_ex)).1 (pairAt (f_ex, s_ex)).2 := by
        rw [← hvs_ex]
        rcases (show s_ex = 0 ∨ s_ex = 1 ∨ s_ex = 2 by omega) with rfl | rfl | rfl <;>
          simp only [pairAt, triVert_eq]
        · exact hc0
        · rw [← cross2D_cyc]; exact hc0
        · rw [cross2D_cyc]; exact hc0
      have hex_OT : OpenTri (P v) (pairAt (f_ex, s_ex)).1 (pairAt (f_ex, s_ex)).2 =
          OpenTri (P st.faces[f_ex]!.1) (P st.faces[f_ex]!.2.1) (P st.faces[f_ex]!.2.2) := by
        rw [← hvs_ex]
        rcases (show s_ex = 0 ∨ s_ex = 1 ∨ s_ex = 2 by omega) with rfl | rfl | rfl
        · simp only [pairAt, triVert_eq]
        · simp only [pairAt, triVert_eq]; ext X; simp only [openTri_eq, Set.mem_ofPred_eq]; tauto
        · simp only [pairAt, triVert_eq]; ext X; simp only [openTri_eq, Set.mem_ofPred_eq]; tauto
      have hex_mem : f_ex ∈ aliveFinFaceSet R.size st :=
        Finset.mem_filter.mpr ⟨hex_a, hV.2.2.1 _ hfin_ex.2.2.1⟩
      have hle2pi := star_angle_sum_le_two_pi (O := P v) (pairAt (f_ex, s_ex) :: L_cyc)
        (fun q hq ↦ by
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hex_ccw
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq'
            exact (hcyc_prop j (List.mem_range.mp hj)).2.1)
        (fun a b ha hb hab ↦ by
          cases a with
          | zero =>
            cases b with
            | zero => exact (hab rfl).elim
            | succ b' =>
              have hb' : b' < M := by
                simp only [List.length_cons, L_cyc, List.length_map, List.length_range] at hb; omega
              simp only [List.getElem_cons_zero, List.getElem_cons_succ, L_cyc, List.getElem_map,
                List.getElem_range]
              rw [hex_OT, (hcyc_prop b' hb').2.2]
              exact hfin_disj _ hex_mem _ (hcyc_prop b' hb').1 (Ne.symm (hdisj_ex b' hb'))
          | succ a' =>
            cases b with
            | zero =>
              have ha' : a' < M := by
                simp only [List.length_cons, L_cyc, List.length_map, List.length_range] at ha; omega
              simp only [List.getElem_cons_zero, List.getElem_cons_succ, L_cyc, List.getElem_map,
                List.getElem_range]
              rw [hex_OT, (hcyc_prop a' ha').2.2]
              exact hfin_disj _ (hcyc_prop a' ha').1 _ hex_mem (hdisj_ex a' ha')
            | succ b' =>
              simp only [List.getElem_cons_succ]
              exact hcyc_disj a' b' (by simp only [List.length_cons] at ha; omega)
                (by simp only [List.length_cons] at hb; omega) (by omega))
      simp only [List.map_cons, List.sum_cons, hcyc_sum] at hle2pi
      linarith [(ccwAngle_bounds hex_ccw).1]
    · have hv_in : v = st.faces[f_ex]!.1 ∨ v = st.faces[f_ex]!.2.1 := by
        have hhv := (Finset.mem_filter.mp hf_ex).2
        have hv_lt := hV.2.2.1 v hv
        rcases hhv with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr h.symm
        · omega
      have hW_exists : ∃ W : Point2D, W ≠ P v ∧ ∀ m ∈ S, cross2D (P v) W (P m) ≤ 0 := by
        rcases hv_in with h1 | h2
        · refine ⟨P st.faces[f_ex]!.2.1, ?_, fun m hm ↦ ?_⟩
          · intro hEq
            have hxy := congrArg Prod.snd hEq; simp only [P, dual2DEps_eq] at hxy
            exact maximalChain_x_inj hV.1 (hV.2.2.1 _ hinf_ex.2.1) (hV.2.2.1 _ hv)
              (by rw [h1]; exact hsp_ex.1.symm) (by linarith)
          · by_cases hm1 : m = st.faces[f_ex]!.1 ∨ m = st.faces[f_ex]!.2.1
            · rcases hm1 with rfl | rfl <;> [rw [h1]; skip] <;> (simp only [cross2D_eq]; linarith)
            · push Not at hm1
              have hp := (h2D _ _ _ (hV.2.2.1 _ hinf_ex.2.1) (hV.2.2.1 _ hinf_ex.1)
                (hV.2.2.1 _ hm) hsp_ex.1.symm (Ne.symm hm1.1) hm1.2).2.mpr
                (hinf_ex.2.2.2 m hm hm1.1 hm1.2)
              rw [h1]
              have : cross2D (P st.faces[f_ex]!.1) (P st.faces[f_ex]!.2.1) (P m) =
                  -cross2D (P st.faces[f_ex]!.2.1) (P st.faces[f_ex]!.1) (P m) := by
                simp only [cross2D_eq]; ring
              linarith
        · set W : Point2D :=
            (2 * (P v).1 - (P st.faces[f_ex]!.1).1, 2 * (P v).2 - (P st.faces[f_ex]!.1).2)
          refine ⟨W, ?_, fun m hm ↦ ?_⟩
          · intro hEq
            have hxy := congrArg Prod.snd hEq; simp only [W, P, dual2DEps_eq] at hxy
            exact maximalChain_x_inj hV.1 (hV.2.2.1 _ hinf_ex.1) (hV.2.2.1 _ hv)
              (by rw [h2]; exact hsp_ex.1) (by linarith)
          · by_cases hm1 : m = st.faces[f_ex]!.1 ∨ m = st.faces[f_ex]!.2.1
            · rcases hm1 with rfl | rfl
              · simp only [W, cross2D_eq]; ring_nf; linarith
              · rw [← h2]; simp only [W, cross2D_eq]; ring_nf; linarith
            · push Not at hm1
              have hp := (h2D _ _ _ (hV.2.2.1 _ hinf_ex.2.1) (hV.2.2.1 _ hinf_ex.1)
                (hV.2.2.1 _ hm) hsp_ex.1.symm (Ne.symm hm1.1) hm1.2).2.mpr
                (hinf_ex.2.2.2 m hm hm1.1 hm1.2)
              rw [← h2] at hp
              have : cross2D (P v) W (P m) = -cross2D (P v) (P st.faces[f_ex]!.1) (P m) := by
                simp only [W, cross2D_eq]; ring
              linarith
      obtain ⟨W, hWne, hWhp⟩ := hW_exists
      have hle_pi := halfplane_angle_sum_le_pi hWne L_cyc
        (fun q hq ↦ by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
          exact (hcyc_prop j (List.mem_range.mp hj)).2.1)
        (fun q hq ↦ by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
          have hp := hiter' j
          have hsp := hV.2.2.2.2.2.2.1 _ hp.1 hp.2.1
          rcases hsp.2.2.2 with hfin | hinf
          · have hmemS : ∀ s < 3, triVert st.faces[(step^[j] p).1]! s ∈ S := fun s hs ↦ by
              rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;>
                [exact hfin.1; exact hfin.2.1; exact hfin.2.2.1]
            dsimp only [pairAt]
            exact ⟨hWhp _ (hmemS _ (by omega)), hWhp _ (hmemS _ (by omega))⟩
          · have := hallfin _ (List.mem_range.mp hj); omega)
        hcyc_disj
      rw [hcyc_sum] at hle_pi
      linarith [Real.pi_pos]
  by_cases h0_inf : ∃ j < L, st.faces[(step^[j] (f₀, s₀)).1]!.2.2 = R.size
  · by_cases h1_inf : ∃ j < L₁, st.faces[(step^[j] (f₁, s₁)).1]!.2.2 = R.size
    · obtain ⟨j0, hj0, hm0, hv0'⟩ := hinf_in_orb (f₀, s₀) L hp₀ hL0 hLret h0_inf
      obtain ⟨j1, hj1, hm1, hv1'⟩ := hinf_in_orb (f₁, s₁) L₁ hp₁ hL₁0 hL₁ret h1_inf
      have heq_f := (sphereTriValid_inf_unique_at_vert hV hm0 hm1).1 (hv0'.trans hv1'.symm)
      exact horb_disj j0 hj0 j1 hj1 heq_f
    · push Not at h1_inf
      have h1_fin : ∀ j < L₁, st.faces[(step^[j] (f₁, s₁)).1]!.2.2 < R.size := fun j hj ↦ by
        have hp := hiter1 j
        have hsp := hV.2.2.2.2.2.2.1 _ hp.1 hp.2.1
        rcases hsp.2.2.2 with hfin | hinf
        · exact hV.2.2.1 _ hfin.2.2.1
        · exact absurd hinf.2.2.1 (h1_inf j hj)
      have hf₀_star : f₀ ∈ vertStarSet st v :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hf₀, hal₀⟩,
            (triHasVert_iff_exists_slot v _).mpr ⟨s₀, hs₀, hv₀⟩⟩
      exact hno_extra (f₁, s₁) L₁ hp₁ hL₁0 hL₁ret horb1_inj h1_fin f₀ hf₀_star
        (fun j hj heq ↦ horb_disj 0 hL0 j hj heq.symm)
  · push Not at h0_inf
    have h0_fin : ∀ j < L, st.faces[(step^[j] (f₀, s₀)).1]!.2.2 < R.size := fun j hj ↦ by
      have hp := hiter0 j
      have hsp := hV.2.2.2.2.2.2.1 _ hp.1 hp.2.1
      rcases hsp.2.2.2 with hfin | hinf
      · exact hV.2.2.1 _ hfin.2.2.1
      · exact absurd hinf.2.2.1 (h0_inf j hj)
    exact hno_extra (f₀, s₀) L hp₀ hL0 hLret horb_inj h0_fin f₁ hf₁ hmiss

/-! ### Section 2: Global non-conflict existence & neighbor-star seed existence -/

/-- **Global non-conflict existence**: for any new site `r < R.size` with `r ∉ S`, at least one
alive infinite face of `st` does NOT conflict with `r`. -/
theorem sphereTriValid_exists_nonconflict_inf {R : Array Point2D} {S : Finset ℕ} {st : SphereTri}
    (hV : SphereTriValid R S st) {r : ℕ} (hr : r < R.size) (hrS : r ∉ S) :
    ∃ f ∈ aliveInfFaceSet R.size st, ¬faceConflicts R st.faces[f]! r := by
  classical
  obtain ⟨ε₁, ε₂, _, _, _, _, h2D, h3D⟩ :=
    exists_eps_realizing_lex R (fun i j hi hj hne ↦ maximalChain_x_inj hV.1 hi hj hne) one_pos
  let P : ℕ → Point2D := fun i ↦ dual2DEps ε₁ R[i]!
  -- Step 1: `aliveInfFaceSet R.size st` is nonempty (vertex minimizing `(P u).1` must touch `∞`).
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by have := hV.2.1; omega)
  obtain ⟨u₀, hu₀, hmin_x⟩ := Finset.exists_min_image S (fun i ↦ (P i).1) hS_ne
  have hex_inf : (aliveInfFaceSet R.size st).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hvf := hV.2.2.2.2.2.2.2.2.2.1 u₀ hu₀
    have hcyc := sphereTriValid_star_single_cycle hV hu₀ hvf.1 hvf.2.1 hvf.2.2.1 hvf.2.2.2
    set step := nextAroundVert st
    set d := vertDeg st u₀
    obtain ⟨hpres, _, _⟩ := star_step_pres_inj hV u₀
    have hiter : ∀ j, (step^[j] st.vertFace[u₀]!).1 < st.faces.size ∧
        st.alive[(step^[j] st.vertFace[u₀]!).1]! = true ∧
        (step^[j] st.vertFace[u₀]!).2 < 3 ∧
        triVert st.faces[(step^[j] st.vertFace[u₀]!).1]! (step^[j] st.vertFace[u₀]!).2 = u₀ := by
      intro j; induction j with
      | zero => exact hvf
      | succ k ih => rw [Function.iterate_succ_apply']; exact hpres _ ih
    have hallfin : ∀ j < d, st.faces[(step^[j] st.vertFace[u₀]!).1]!.2.2 < R.size := fun j _ ↦ by
      have hp := hiter j
      have hsp := hV.2.2.2.2.2.2.1 _ hp.1 hp.2.1
      rcases hsp.2.2.2 with hfin | hinf
      · exact hV.2.2.1 _ hfin.2.2.1
      · exfalso
        have hm : (step^[j] st.vertFace[u₀]!).1 ∈ aliveInfFaceSet R.size st :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.1, hp.2.1⟩, hinf.2.2.1⟩
        rw [hempty] at hm; simp at hm
    have hge2pi := star_fin_cycle_angle_ge hV h2D hvf hcyc.1 hcyc.2.1 hallfin
    let W : Point2D := ((P u₀).1, (P u₀).2 + 1)
    have hWne : W ≠ P u₀ := fun h ↦ by have := congrArg Prod.snd h; simp only [W] at this; linarith
    have hWhp : ∀ m ∈ S, cross2D (P u₀) W (P m) ≤ 0 := fun m hm ↦ by
      have hx := hmin_x m hm
      have : cross2D (P u₀) W (P m) = -((P m).1 - (P u₀).1) := by simp [W, cross2D_eq]
      linarith
    let pairAt : ℕ × ℕ → Point2D × Point2D := fun q ↦
      let t := st.faces[q.1]!
      (P (triVert t ((q.2 + 1) % 3)), P (triVert t ((q.2 + 2) % 3)))
    let L_cyc := (List.range d).map fun j ↦ pairAt (step^[j] st.vertFace[u₀]!)
    have hinj_d : Set.InjOn (fun j ↦ (step^[j] st.vertFace[u₀]!).1) (Finset.range d) := by
      have hcard_eq : ((Finset.range d).image (fun j ↦ (step^[j] st.vertFace[u₀]!).1)).card =
          d := by
        have hsub : vertStarSet st u₀ ⊆
            (Finset.range d).image (fun j ↦ (step^[j] st.vertFace[u₀]!).1) := by
          intro f hf; obtain ⟨j, hj, rfl⟩ := hcyc.2.2.2 f hf
          exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
        have hc := Finset.card_image_le (s := Finset.range d)
          (f := fun j ↦ (step^[j] st.vertFace[u₀]!).1)
        rw [Finset.card_range] at hc
        exact le_antisymm hc (le_trans (Finset.card_le_card hsub) le_rfl)
      exact Finset.injOn_of_card_image_eq (by simpa using hcard_eq)
    have hprop : ∀ j < d,
        (step^[j] st.vertFace[u₀]!).1 ∈ aliveFinFaceSet R.size st ∧
        0 < cross2D (P u₀) (pairAt (step^[j] st.vertFace[u₀]!)).1
          (pairAt (step^[j] st.vertFace[u₀]!)).2 ∧
        OpenTri (P u₀) (pairAt (step^[j] st.vertFace[u₀]!)).1
            (pairAt (step^[j] st.vertFace[u₀]!)).2 =
          OpenTri (P st.faces[(step^[j] st.vertFace[u₀]!).1]!.1)
            (P st.faces[(step^[j] st.vertFace[u₀]!).1]!.2.1)
            (P st.faces[(step^[j] st.vertFace[u₀]!).1]!.2.2) := by
      intro j hj
      set q := step^[j] st.vertFace[u₀]!
      have hp : q.1 < st.faces.size ∧ st.alive[q.1]! = true ∧ q.2 < 3 ∧
          triVert st.faces[q.1]! q.2 = u₀ := hiter j
      have hq_fin : st.faces[q.1]!.2.2 < R.size := hallfin j hj
      have hmem : q.1 ∈ aliveFinFaceSet R.size st :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.1, hp.2.1⟩, hq_fin⟩
      have hsp := hV.2.2.2.2.2.2.1 _ hp.1 hp.2.1
      rcases hsp.2.2.2 with hfin | hinf
      · have hc0 := (h2D _ _ _ (hV.2.2.1 _ hfin.1) (hV.2.2.1 _ hfin.2.1) (hV.2.2.1 _ hfin.2.2.1)
          hsp.1 hsp.2.1 hsp.2.2.1).2.mpr hfin.2.2.2.1
        refine ⟨hmem, ?_, ?_⟩
        · have haux : ∀ (t : ℕ × ℕ × ℕ) (s : ℕ), s < 3 →
              0 < cross2D (P t.1) (P t.2.1) (P t.2.2) →
              0 < cross2D (P (triVert t s)) (P (triVert t ((s + 1) % 3)))
                (P (triVert t ((s + 2) % 3))) := by
            intro t s hs h
            rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;>
              simp only [triVert_eq]
            · exact h
            · rw [← cross2D_cyc]; exact h
            · rw [cross2D_cyc]; exact h
          simpa only [pairAt, hp.2.2.2] using haux st.faces[q.1]! q.2 hp.2.2.1 hc0
        · have haux : ∀ (t : ℕ × ℕ × ℕ) (s : ℕ), s < 3 →
              OpenTri (P (triVert t s)) (P (triVert t ((s + 1) % 3)))
                (P (triVert t ((s + 2) % 3))) = OpenTri (P t.1) (P t.2.1) (P t.2.2) := by
            intro t s hs
            rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl
            · simp only [triVert_eq]
            · simp only [triVert_eq]; ext X; simp only [openTri_eq, Set.mem_ofPred_eq]; tauto
            · simp only [triVert_eq]; ext X; simp only [openTri_eq, Set.mem_ofPred_eq]; tauto
          simpa only [pairAt, hp.2.2.2] using haux st.faces[q.1]! q.2 hp.2.2.1
      · omega
    have hle_pi := halfplane_angle_sum_le_pi hWne L_cyc
      (fun q hq ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
        exact (hprop j (List.mem_range.mp hj)).2.1)
      (fun q hq ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
        have hp := hiter j
        have hsp := hV.2.2.2.2.2.2.1 _ hp.1 hp.2.1
        rcases hsp.2.2.2 with hfin | hinf
        · have hmS : ∀ s < 3, triVert st.faces[(step^[j] st.vertFace[u₀]!).1]! s ∈ S :=
            fun s hs ↦ by
              rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;>
                [exact hfin.1; exact hfin.2.1; exact hfin.2.2.1]
          dsimp only [pairAt]
          exact ⟨hWhp _ (hmS _ (by omega)), hWhp _ (hmS _ (by omega))⟩
        · have := hallfin _ (List.mem_range.mp hj); omega)
      (fun a b ha hb hab ↦ by
        have ha' : a < d := by simp only [L_cyc, List.length_map, List.length_range] at ha; exact ha
        have hb' : b < d := by simp only [L_cyc, List.length_map, List.length_range] at hb; exact hb
        simp only [L_cyc, List.getElem_map, List.getElem_range]
        rw [(hprop a ha').2.2, (hprop b hb').2.2]
        exact sphereTriValid_fin_openTri_disjoint hV h2D h3D (hprop a ha').1 (hprop b hb').1
          (fun heq ↦ hab (hinj_d (Finset.mem_range.mpr ha') (Finset.mem_range.mpr hb') heq)))
    have hsum_eq : (L_cyc.map fun q ↦ ccwAngle (P u₀) q.1 q.2).sum =
        ((List.range d).map fun j ↦
          let q := step^[j] st.vertFace[u₀]!
          let t := st.faces[q.1]!
          ccwAngle (P u₀) (P (triVert t ((q.2 + 1) % 3))) (P (triVert t ((q.2 + 2) % 3)))).sum := by
      simp only [L_cyc, List.map_map, Function.comp_def, pairAt]
    rw [hsum_eq] at hle_pi
    linarith [Real.pi_pos]
  -- Step 2: Walk the infinite-face cycle via `nextInf f = (st.twins[3 * f + 1]!).1`.
  obtain ⟨f₀, hf₀⟩ := hex_inf
  let nextInf : ℕ → ℕ := fun f ↦ (st.twins[3 * f + 1]!).1
  have hnextInf : ∀ f ∈ aliveInfFaceSet R.size st,
      nextInf f ∈ aliveInfFaceSet R.size st ∧ st.faces[nextInf f]!.1 = st.faces[f]!.2.1 := by
    intro f hf
    have hfa := (Finset.mem_filter.mp hf).1
    have hinf := (Finset.mem_filter.mp hf).2
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hfa).1
    have hal := (Finset.mem_filter.mp hfa).2
    have htw := hV.2.2.2.2.2.2.2.2.1 f hlt hal 1 (by omega)
    have hsp' := hV.2.2.2.2.2.2.1 _ htw.1 htw.2.1
    have hm := htw.2.2.2.2
    have he1 : triEdge st.faces[f]! 1 = (st.faces[f]!.2.1, R.size) := by
      simp only [triEdge_eq, hinf]
    rw [he1, triEdge_eq_triVert _ htw.2.2.1, Prod.mk.injEq] at hm
    have hinf' : st.faces[nextInf f]!.2.2 = R.size := by
      rcases hsp'.2.2.2 with hfin | hinf''
      · have hlt' : ∀ s < 3, triVert st.faces[nextInf f]! s < R.size := fun s hs ↦ by
          rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;>
            [exact hV.2.2.1 _ hfin.1; exact hV.2.2.1 _ hfin.2.1; exact hV.2.2.1 _ hfin.2.2.1]
        have := hlt' _ htw.2.2.1; have hm1 : triVert st.faces[nextInf f]! _ = R.size := hm.1; omega
      · exact hinf''.2.2.1
    have he'2 : (st.twins[3 * f + 1]!).2 = 2 := by
      rcases hsp'.2.2.2 with hfin | hinf''
      · have := hV.2.2.1 _ hfin.2.2.1
        have hinf'_eq : st.faces[(st.twins[3 * f + 1]!).1]!.2.2 = R.size := hinf'
        omega
      · rcases (show (st.twins[3 * f + 1]!).2 = 0 ∨ (st.twins[3 * f + 1]!).2 = 1 ∨
            (st.twins[3 * f + 1]!).2 = 2 by have := htw.2.2.1; omega) with h | h | h
        · rw [h] at hm; have := hV.2.2.1 _ hinf''.1; simp [triVert_eq] at hm; omega
        · rw [h] at hm; have := hV.2.2.1 _ hinf''.2.1; simp [triVert_eq] at hm; omega
        · exact h
    have hf1 : st.faces[nextInf f]!.1 = st.faces[f]!.2.1 := by
      rw [he'2] at hm; simpa [triVert_eq, nextInf] using hm.2
    exact ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htw.1, htw.2.1⟩, hinf'⟩, hf1⟩
  have hnextInf_inj : ∀ f₁ ∈ aliveInfFaceSet R.size st, ∀ f₂ ∈ aliveInfFaceSet R.size st,
      nextInf f₁ = nextInf f₂ → f₁ = f₂ := fun f₁ hf₁ f₂ hf₂ heq ↦ by
    have h1 := (hnextInf f₁ hf₁).2; have h2 := (hnextInf f₂ hf₂).2
    rw [heq] at h1
    exact (sphereTriValid_inf_unique_at_vert hV hf₁ hf₂).2 (h1.symm.trans h2)
  have hiter_inf : ∀ n, nextInf^[n] f₀ ∈ aliveInfFaceSet R.size st := fun n ↦ by
    induction n with
    | zero => exact hf₀
    | succ k ih => rw [Function.iterate_succ_apply']; exact (hnextInf _ ih).1
  -- Minimal positive period `M` of `f₀` under `nextInf`:
  have hper : ∃ M, 0 < M ∧ nextInf^[M] f₀ = f₀ ∧
      ∀ a b, a < M → b < M → nextInf^[a] f₀ = nextInf^[b] f₀ → a = b := by
    set K := (aliveInfFaceSet R.size st).card
    have hex : ∃ a b, a < b ∧ b ≤ K ∧ nextInf^[a] f₀ = nextInf^[b] f₀ := by
      by_contra hno; push Not at hno
      have hinj : Set.InjOn (fun j ↦ nextInf^[j] f₀) (Finset.range (K + 1)) := by
        intro a ha b hb hab
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact absurd hab (hno a b hlt (by simp at hb; omega))
        · rfl
        · exact absurd hab.symm (hno b a hgt (by simp at ha; omega))
      have hc := Finset.card_le_card_of_injOn _ (fun j _ ↦ hiter_inf j) hinj
      simp only [Finset.card_range] at hc; omega
    obtain ⟨a, b, hab, _, heq⟩ := hex
    have hret : nextInf^[b - a] f₀ = f₀ :=
      iter_inj_cancel (fun f hf ↦ (hnextInf f hf).1) (fun x y hx hy h ↦ hnextInf_inj x hx y hy h)
        a _ _ (hiter_inf (b - a)) hf₀
        (by rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]; exact heq.symm)
    let Q : ℕ → Prop := fun m ↦ 0 < m ∧ nextInf^[m] f₀ = f₀
    have hexQ : ∃ m, Q m := ⟨b - a, by omega, hret⟩
    let M := Nat.find hexQ
    have hM := Nat.find_spec hexQ
    refine ⟨M, hM.1, hM.2, fun i j hi hj h ↦ ?_⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exfalso
      have h0 : nextInf^[j - i] f₀ = f₀ :=
        iter_inj_cancel (fun f hf ↦ (hnextInf f hf).1) (fun x y hx hy h ↦ hnextInf_inj x hx y hy h)
          i _ _ (hiter_inf (j - i)) hf₀
          (by rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]; exact h.symm)
      exact Nat.find_min hexQ (by omega) ⟨by omega, h0⟩
    · rfl
    · exfalso
      have h0 : nextInf^[i - j] f₀ = f₀ :=
        iter_inj_cancel (fun f hf ↦ (hnextInf f hf).1) (fun x y hx hy h ↦ hnextInf_inj x hx y hy h)
          j _ _ (hiter_inf (i - j)) hf₀
          (by rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]; exact h)
      exact Nat.find_min hexQ (by omega) ⟨by omega, h0⟩
  obtain ⟨M, hM0, hMret, hMinj⟩ := hper
  -- Vertices `u j := st.faces[nextInf^[j] f₀]!.1` are pairwise distinct for `j < M`, and `3 ≤ M`:
  let u : ℕ → ℕ := fun j ↦ st.faces[nextInf^[j] f₀]!.1
  have hu_step : ∀ j, st.faces[nextInf^[j] f₀]!.2.1 = u (j + 1) := fun j ↦ by
    dsimp only [u]; rw [Function.iterate_succ_apply']; exact (hnextInf _ (hiter_inf j)).2.symm
  have hu_inj : ∀ a b, a < M → b < M → u a = u b → a = b := fun a b ha hb h ↦
    hMinj a b ha hb ((sphereTriValid_inf_unique_at_vert hV (hiter_inf a) (hiter_inf b)).1 h)
  have hu_inS : ∀ j, u j ∈ S := fun j ↦ by
    have hf := hiter_inf j
    have hfa := (Finset.mem_filter.mp hf).1
    have hsp := hV.2.2.2.2.2.2.1 _ (Finset.mem_range.mp (Finset.mem_filter.mp hfa).1)
      (Finset.mem_filter.mp hfa).2
    rcases hsp.2.2.2 with hfin | hinf
    · have := hV.2.2.1 _ hfin.2.2.1; have := (Finset.mem_filter.mp hf).2; omega
    · exact hinf.1
  have hu_M : u M = u 0 := by simp [u, hMret]
  have hM3 : 3 ≤ M := by
    by_contra hlt; push Not at hlt
    have h1 : M ≠ 1 := fun h1 ↦ by
      have hne := (hV.2.2.2.2.2.2.1 _ (Finset.mem_range.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hf₀).1).1) (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2).1
      have h2 := hu_step 0
      simp only [Function.iterate_zero_apply, zero_add] at h2
      rw [← h1, hu_M] at h2; exact hne h2.symm
    have hM2 : M = 2 := by omega
    -- Pick a 3rd site `m ∈ S \ {u 0, u 1}` (`3 ≤ S.card`):
    have hsub : 2 < S.card := by have := hV.2.1; omega
    obtain ⟨m, hmS, hm_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := {u 0, u 1}) (t := S) (lt_of_le_of_lt (Finset.card_le_two) hsub)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm_not
    have hsp0 := hV.2.2.2.2.2.2.1 _ (Finset.mem_range.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp (hiter_inf 0)).1).1)
      (Finset.mem_filter.mp (Finset.mem_filter.mp (hiter_inf 0)).1).2
    have hsp1 := hV.2.2.2.2.2.2.1 _ (Finset.mem_range.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp (hiter_inf 1)).1).1)
      (Finset.mem_filter.mp (Finset.mem_filter.mp (hiter_inf 1)).1).2
    have h0v : st.faces[nextInf^[0] f₀]!.1 = u 0 ∧ st.faces[nextInf^[0] f₀]!.2.1 = u 1 :=
      ⟨rfl, hu_step 0⟩
    have h1v : st.faces[nextInf^[1] f₀]!.1 = u 1 ∧ st.faces[nextInf^[1] f₀]!.2.1 = u 0 :=
      ⟨rfl, by rw [hu_step 1, show 1 + 1 = M by omega, hu_M]⟩
    have hp0 : 0 < cross2D (P (u 1)) (P (u 0)) (P m) := by
      rcases hsp0.2.2.2 with hfin | hinf
      · have := hV.2.2.1 _ hfin.2.2.1; have := (Finset.mem_filter.mp (hiter_inf 0)).2; omega
      · rw [← h0v.1, ← h0v.2]
        exact (h2D _ _ _ (hV.2.2.1 _ hinf.2.1) (hV.2.2.1 _ hinf.1) (hV.2.2.1 _ hmS)
          hsp0.1.symm (by rw [h0v.1]; exact Ne.symm hm_not.1)
          (by rw [h0v.2]; exact hm_not.2)).2.mpr
          (hinf.2.2.2 m hmS (by rw [h0v.1]; exact hm_not.1) (by rw [h0v.2]; exact hm_not.2))
    have hp1 : 0 < cross2D (P (u 0)) (P (u 1)) (P m) := by
      rcases hsp1.2.2.2 with hfin | hinf
      · have := hV.2.2.1 _ hfin.2.2.1; have := (Finset.mem_filter.mp (hiter_inf 1)).2; omega
      · rw [← h1v.1, ← h1v.2]
        exact (h2D _ _ _ (hV.2.2.1 _ hinf.2.1) (hV.2.2.1 _ hinf.1) (hV.2.2.1 _ hmS)
          hsp1.1.symm (by rw [h1v.1]; exact Ne.symm hm_not.2)
          (by rw [h1v.2]; exact hm_not.1)).2.mpr
          (hinf.2.2.2 m hmS (by rw [h1v.1]; exact hm_not.2) (by rw [h1v.2]; exact hm_not.1))
    have : cross2D (P (u 1)) (P (u 0)) (P m) = -cross2D (P (u 0)) (P (u 1)) (P m) := by
      simp only [cross2D_eq]; ring
    linarith
  -- Step 3: Telescoping cross-product sum `∑_j cross2D (P (u j)) (P (u (j+1))) (P r) < 0`:
  have htele : ∀ (Q₁ Q₂ : Point2D),
      ∑ j ∈ Finset.range M, cross2D (P (u j)) (P (u (j + 1))) Q₁ =
      ∑ j ∈ Finset.range M, cross2D (P (u j)) (P (u (j + 1))) Q₂ := by
    intro Q₁ Q₂
    have hdiff : ∀ j, cross2D (P (u j)) (P (u (j + 1))) Q₁ -
          cross2D (P (u j)) (P (u (j + 1))) Q₂ =
        ((P (u (j + 1))).1 * (Q₁.2 - Q₂.2) - (P (u (j + 1))).2 * (Q₁.1 - Q₂.1)) -
        ((P (u j)).1 * (Q₁.2 - Q₂.2) - (P (u j)).2 * (Q₁.1 - Q₂.1)) := fun j ↦ by
      simp only [cross2D_eq]; ring
    have hsum0 : ∑ j ∈ Finset.range M,
        (cross2D (P (u j)) (P (u (j + 1))) Q₁ - cross2D (P (u j)) (P (u (j + 1))) Q₂) = 0 := by
      simp_rw [hdiff]
      rw [Finset.sum_range_sub (fun j ↦ (P (u j)).1 * (Q₁.2 - Q₂.2) - (P (u j)).2 * (Q₁.1 - Q₂.1)),
        hu_M, sub_self]
    rw [Finset.sum_sub_distrib] at hsum0; linarith
  have hsum_neg : ∑ j ∈ Finset.range M, cross2D (P (u j)) (P (u (j + 1))) (P r) < 0 := by
    rw [htele (P r) (P (u 0))]
    have hterm_le : ∀ j ∈ Finset.range M, cross2D (P (u j)) (P (u (j + 1))) (P (u 0)) ≤ 0 := by
      intro j hj
      have hjM : j < M := Finset.mem_range.mp hj
      by_cases hj0 : j = 0
      · subst hj0; simp only [cross2D_eq]; linarith
      · by_cases hj1 : j + 1 = M
        · rw [hj1, hu_M]; simp only [cross2D_eq]; linarith
        · have hne0 : u 0 ≠ u j := fun h ↦ hj0 (hu_inj 0 j (by omega) hjM h).symm
          have hne1 : u 0 ≠ u (j + 1) := fun h ↦ by
            have := hu_inj 0 (j + 1) (by omega) (by omega) h; omega
          have hf := hiter_inf j
          have hfa := (Finset.mem_filter.mp hf).1
          have hsp := hV.2.2.2.2.2.2.1 _ (Finset.mem_range.mp (Finset.mem_filter.mp hfa).1)
            (Finset.mem_filter.mp hfa).2
          rcases hsp.2.2.2 with hfin | hinf
          · have := hV.2.2.1 _ hfin.2.2.1; have := (Finset.mem_filter.mp hf).2; omega
          · have hp := (h2D _ _ _ (hV.2.2.1 _ hinf.2.1) (hV.2.2.1 _ hinf.1)
              (hV.2.2.1 _ (hu_inS 0)) hsp.1.symm
              (by change u j ≠ u 0; exact hne0.symm)
              (by rw [hu_step j]; exact hne1)).2.mpr
              (hinf.2.2.2 (u 0) (hu_inS 0) hne0 (by rw [hu_step j]; exact hne1))
            rw [hu_step j] at hp
            have : cross2D (P (u j)) (P (u (j + 1))) (P (u 0)) =
                -cross2D (P (u (j + 1))) (P (u j)) (P (u 0)) := by simp only [cross2D_eq]; ring
            linarith
    have hterm_1 : cross2D (P (u 1)) (P (u 2)) (P (u 0)) < 0 := by
      have hne0 : u 0 ≠ u 1 := fun h ↦ by have := hu_inj 0 1 (by omega) (by omega) h; omega
      have hne1 : u 0 ≠ u 2 := fun h ↦ by have := hu_inj 0 2 (by omega) (by omega) h; omega
      have hf := hiter_inf 1
      have hfa := (Finset.mem_filter.mp hf).1
      have hsp := hV.2.2.2.2.2.2.1 _ (Finset.mem_range.mp (Finset.mem_filter.mp hfa).1)
        (Finset.mem_filter.mp hfa).2
      rcases hsp.2.2.2 with hfin | hinf
      · have := hV.2.2.1 _ hfin.2.2.1; have := (Finset.mem_filter.mp hf).2; omega
      · have hp := (h2D _ _ _ (hV.2.2.1 _ hinf.2.1) (hV.2.2.1 _ hinf.1)
          (hV.2.2.1 _ (hu_inS 0)) hsp.1.symm
          (by change u 1 ≠ u 0; exact hne0.symm)
          (by rw [hu_step 1]; exact hne1)).2.mpr
          (hinf.2.2.2 (u 0) (hu_inS 0) hne0 (by rw [hu_step 1]; exact hne1))
        rw [hu_step 1] at hp
        have : cross2D (P (u 1)) (P (u 2)) (P (u 0)) =
            -cross2D (P (u 2)) (P (u 1)) (P (u 0)) := by simp only [cross2D_eq]; ring
        linarith
    have hlt_s : ∑ j ∈ Finset.range M, cross2D (P (u j)) (P (u (j + 1))) (P (u 0)) <
        ∑ _j ∈ Finset.range M, (0 : ℝ) :=
      Finset.sum_lt_sum hterm_le ⟨1, Finset.mem_range.mpr (by omega), hterm_1⟩
    simpa using hlt_s
  -- Therefore some `j < M` has `cross2D (P (u j)) (P (u (j+1))) (P r) < 0`!
  have hex_j : ∃ j ∈ Finset.range M, cross2D (P (u j)) (P (u (j + 1))) (P r) < 0 := by
    by_contra hno; push Not at hno
    have hge : 0 ≤ ∑ j ∈ Finset.range M, cross2D (P (u j)) (P (u (j + 1))) (P r) :=
      Finset.sum_nonneg hno
    linarith
  obtain ⟨j, hj, hneg⟩ := hex_j
  refine ⟨nextInf^[j] f₀, hiter_inf j, ?_⟩
  have hinf := (Finset.mem_filter.mp (hiter_inf j)).2
  simp only [faceConflicts_iff, hinf, ↓reduceIte]
  intro hpos
  have hf := hiter_inf j
  have hfa := (Finset.mem_filter.mp hf).1
  have hsp := hV.2.2.2.2.2.2.1 _ (Finset.mem_range.mp (Finset.mem_filter.mp hfa).1)
    (Finset.mem_filter.mp hfa).2
  have hru : u j ≠ r := fun h ↦ hrS (h ▸ hu_inS j)
  have hru1 : u (j + 1) ≠ r := fun h ↦ hrS (h ▸ hu_inS (j + 1))
  have hpos' := (h2D _ _ _ (hV.2.2.1 _ (hu_inS j)) (hV.2.2.1 _ (hu_inS (j + 1))) hr
    (by rw [← hu_step j]; exact hsp.1) hru1 hru.symm).2.mpr
    (by rw [← hu_step j]; exact hpos)
  linarith

end

end Papers.arxiv_2007_08123
