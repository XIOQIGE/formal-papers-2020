module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.ChewStar
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neighbor-Star Seed Existence, Base Tetrahedron & Hull Extraction for `SphereTri`

Proves seed-face existence on an `x`-neighbor (`sphereTriValid_seed_on_nbr`, via Lemma 6 and
`cone_linear_max_le`), constructs the 4-face base tetrahedron (`initSphereTriM`), and proves the
`O(F)` bridge (`extractFinFacesM_spec`) from `SphereTriValid R (Finset.range R.size)` to
`IsPerturbedLowerHull R tris`.

## Main definitions
* `initSphereTriM`, `extractFinFacesM`

## Main results
* `sphereTriValid_seed_on_nbr`, `initSphereTriM_spec`, `extractFinFacesM_spec`
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-- Discrete intermediate value theorem on a Boolean-valued sequence. -/
theorem exists_true_false_step {m : ℕ} {P : ℕ → Prop}
    (h0 : P 0) (hm : ¬P m) : ∃ j < m, P j ∧ ¬P (j + 1) := by
  classical
  induction m with
  | zero => exact (hm h0).elim
  | succ k ih =>
    by_cases hk : P k
    · exact ⟨k, Nat.lt_succ_self k, hk, hm⟩
    · obtain ⟨j, hj, h1, h2⟩ := ih hk
      exact ⟨j, by omega, h1, h2⟩

/-- **Star cone ray theorem**: given an active vertex `v ∈ S` and a target point `Q ≠ P v` whose
ray `Q - P v` stays inside the wedge bounded by any incident infinite hull faces at `v`, some alive
finite face `(v, u, w)` incident to `v` contains `Q - P v` in its closed positive cone. -/
theorem sphereTriValid_exists_star_cone_containing_ray {R : Array Point2D} {S : Finset ℕ}
    {st : SphereTri} (hV : SphereTriValid R S st) {ε₁ ε₂ : ℝ}
    (h2D : ∀ i j l, i < R.size → j < R.size → l < R.size → i ≠ j → j ≠ l → l ≠ i →
      cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ≠ 0 ∧
      (0 < cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ↔
        lexPos2 (cross2DMax R[i]! R[j]! R[l]!)))
    (h3D : ∀ i j l m, i < R.size → j < R.size → l < R.size → m < R.size →
      i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m →
      det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ≠ 0 ∧
      (0 < det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ↔
        lexPos4 (orientMax R[i]! R[j]! R[l]! R[m]!)))
    {v : ℕ} (hv : v ∈ S) {Q : Point2D} (hQne : Q ≠ dual2DEps ε₁ R[v]!)
    (hinf_out : ∀ f ∈ vertStarSet st v, st.faces[f]!.2.2 = R.size → st.faces[f]!.1 = v →
      cross2D (dual2DEps ε₁ R[v]!) (dual2DEps ε₁ R[st.faces[f]!.2.1]!) Q < 0)
    (hinf_in : ∀ f ∈ vertStarSet st v, st.faces[f]!.2.2 = R.size → st.faces[f]!.2.1 = v →
      0 ≤ cross2D (dual2DEps ε₁ R[v]!) (dual2DEps ε₁ R[st.faces[f]!.1]!) Q) :
    ∃ f ∈ vertStarSet st v, st.faces[f]!.2.2 < R.size ∧ ∃ s < 3,
      triVert st.faces[f]! s = v ∧
      0 ≤ cross2D (dual2DEps ε₁ R[v]!)
        (dual2DEps ε₁ R[triVert st.faces[f]! ((s + 1) % 3)]!) Q ∧
      0 ≤ cross2D (dual2DEps ε₁ R[v]!) Q
        (dual2DEps ε₁ R[triVert st.faces[f]! ((s + 2) % 3)]!) := by
  classical
  let P : ℕ → Point2D := fun i ↦ dual2DEps ε₁ R[i]!
  have hv_lt : v < R.size := hV.2.2.1 v hv
  have hvf := hV.2.2.2.2.2.2.2.2.2.1 v hv
  have hcyc := sphereTriValid_star_single_cycle hV hv hvf.1 hvf.2.1 hvf.2.2.1 hvf.2.2.2
  set step := nextAroundVert st
  set d := vertDeg st v
  obtain ⟨hpres, _, _⟩ := star_step_pres_inj hV v
  have hiter : ∀ j, (step^[j] st.vertFace[v]!).1 < st.faces.size ∧
      st.alive[(step^[j] st.vertFace[v]!).1]! = true ∧ (step^[j] st.vertFace[v]!).2 < 3 ∧
      triVert st.faces[(step^[j] st.vertFace[v]!).1]! (step^[j] st.vertFace[v]!).2 = v := fun j ↦ by
    induction j with
    | zero => exact hvf
    | succ k ih => rw [Function.iterate_succ_apply']; exact hpres _ ih
  have hmem_star : ∀ j, (step^[j] st.vertFace[v]!).1 ∈ vertStarSet st v := fun j ↦ by
    have hp := hiter j
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.1, hp.2.1⟩,
        (triHasVert_iff_exists_slot v _).mpr ⟨_, hp.2.2.1, hp.2.2.2⟩⟩
  have hstep_m : ∀ n,
      triVert st.faces[(step^[n + 1] st.vertFace[v]!).1]!
        (((step^[n + 1] st.vertFace[v]!).2 + 2) % 3) =
      triVert st.faces[(step^[n] st.vertFace[v]!).1]!
        (((step^[n] st.vertFace[v]!).2 + 1) % 3) := by
    intro n
    set p := step^[n] st.vertFace[v]!
    have hp : p.1 < st.faces.size ∧ st.alive[p.1]! = true ∧ p.2 < 3 ∧
        triVert st.faces[p.1]! p.2 = v := hiter n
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
  by_cases hhas_inf : ∃ j < d, st.faces[(step^[j] st.vertFace[v]!).1]!.2.2 = R.size
  · obtain ⟨j₀, hj₀, hinf₀⟩ := hhas_inf
    have hex_out : ∃ j_out < d,
        st.faces[(step^[j_out] st.vertFace[v]!).1]!.2.2 = R.size ∧
        (step^[j_out] st.vertFace[v]!).2 = 0 := by
      have hp := hiter j₀
      rcases (show (step^[j₀] st.vertFace[v]!).2 = 0 ∨ (step^[j₀] st.vertFace[v]!).2 = 1 ∨
          (step^[j₀] st.vertFace[v]!).2 = 2 by have := hp.2.2.1; omega) with h | h | h
      · exact ⟨j₀, hj₀, hinf₀, h⟩
      · have htw := hV.2.2.2.2.2.2.2.2.1 _ hp.1 hp.2.1 1 (by omega)
        have he1 : triEdge st.faces[(step^[j₀] st.vertFace[v]!).1]! 1 = (v, R.size) := by
          rw [triEdge_eq_triVert _ (by omega)]; simp only [triVert_eq, hinf₀]
          have := hp.2.2.2; rw [h] at this; simp only [triVert_eq] at this; exact Prod.ext this rfl
        have hm := htw.2.2.2.2; rw [he1, triEdge_eq_triVert _ htw.2.2.1, Prod.mk.injEq] at hm
        have hsp' := hV.2.2.2.2.2.2.1 _ htw.1 htw.2.1
        have hinf' : st.faces[(st.twins[3 * (step^[j₀] st.vertFace[v]!).1 + 1]!).1]!.2.2 =
            R.size := by
          rcases hsp'.2.2.2 with hfin | hinf''
          · have hlt' : ∀ s < 3,
                triVert st.faces[(st.twins[3 * (step^[j₀] st.vertFace[v]!).1 + 1]!).1]! s <
                  R.size := fun s hs ↦ by
              rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;>
                [exact hV.2.2.1 _ hfin.1; exact hV.2.2.1 _ hfin.2.1; exact hV.2.2.1 _ hfin.2.2.1]
            have := hlt' _ htw.2.2.1; omega
          · exact hinf''.2.2.1
        have he'2 : (st.twins[3 * (step^[j₀] st.vertFace[v]!).1 + 1]!).2 = 2 := by
          rcases hsp'.2.2.2 with hfin | hinf''
          · have := hV.2.2.1 _ hfin.2.2.1; omega
          · rcases (show (st.twins[3 * (step^[j₀] st.vertFace[v]!).1 + 1]!).2 = 0 ∨
                (st.twins[3 * (step^[j₀] st.vertFace[v]!).1 + 1]!).2 = 1 ∨
                (st.twins[3 * (step^[j₀] st.vertFace[v]!).1 + 1]!).2 = 2 by
                  have := htw.2.2.1; omega) with hh | hh | hh
            · rw [hh] at hm; have := hV.2.2.1 _ hinf''.1; simp [triVert_eq] at hm; omega
            · rw [hh] at hm; have := hV.2.2.1 _ hinf''.2.1; simp [triVert_eq] at hm; omega
            · exact hh
        have hst : step^[(j₀ + 1) % d] st.vertFace[v]! = step^[j₀ + 1] st.vertFace[v]! := by
          by_cases h1 : j₀ + 1 < d
          · rw [Nat.mod_eq_of_lt h1]
          · rw [show j₀ + 1 = d by omega, Nat.mod_self, hcyc.2.1]; rfl
        have hnxt : step^[j₀ + 1] st.vertFace[v]! =
            ((st.twins[3 * (step^[j₀] st.vertFace[v]!).1 + 1]!).1, 0) := by
          rw [Function.iterate_succ_apply']; simp only [step, nextAroundVert_eq, h, he'2]
        refine ⟨(j₀ + 1) % d, Nat.mod_lt _ hcyc.1, ?_, ?_⟩
        · rw [hst, hnxt]; exact hinf'
        · rw [hst, hnxt]
      · have := hp.2.2.2; rw [h] at this; simp only [triVert_eq] at this; omega
    obtain ⟨j_out, hj_out, hinf_out_f, hs_out⟩ := hex_out
    set p_out := step^[j_out] st.vertFace[v]!
    have hp_out : p_out.1 < st.faces.size ∧ st.alive[p_out.1]! = true ∧ p_out.2 < 3 ∧
        triVert st.faces[p_out.1]! p_out.2 = v := hiter j_out
    have hcyc_out := sphereTriValid_star_single_cycle hV hv hp_out.1 hp_out.2.1 hp_out.2.2.1
      hp_out.2.2.2
    have hiter_o : ∀ n, (step^[n] p_out).1 < st.faces.size ∧
        st.alive[(step^[n] p_out).1]! = true ∧ (step^[n] p_out).2 < 3 ∧
        triVert st.faces[(step^[n] p_out).1]! (step^[n] p_out).2 = v := fun n ↦ by
      induction n with
      | zero => exact hp_out
      | succ k ih => rw [Function.iterate_succ_apply']; exact hpres _ ih
    have hinj_o : Set.InjOn (fun j ↦ (step^[j] p_out).1) (Finset.range d) := by
      have hcard_eq : ((Finset.range d).image (fun j ↦ (step^[j] p_out).1)).card = d := by
        have hsub : vertStarSet st v ⊆ (Finset.range d).image (fun j ↦ (step^[j] p_out).1) := by
          intro f hf; obtain ⟨j, hj, rfl⟩ := hcyc_out.2.2.2 f hf
          exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
        have hc := Finset.card_image_le (s := Finset.range d)
          (f := fun j ↦ (step^[j] p_out).1)
        rw [Finset.card_range] at hc
        exact le_antisymm hc (le_trans (Finset.card_le_card hsub) le_rfl)
      exact Finset.injOn_of_card_image_eq (by simpa using hcard_eq)
    have hinf_pred : st.faces[(step^[d - 1] p_out).1]!.2.2 = R.size ∧
        (step^[d - 1] p_out).2 = 1 := by
      have htw2 := hV.2.2.2.2.2.2.2.2.1 p_out.1 hp_out.1 hp_out.2.1 2 (by omega)
      have he2 : triEdge st.faces[p_out.1]! 2 = (R.size, v) := by
        simp only [triEdge_eq, hinf_out_f]
        have := hp_out.2.2.2; rw [hs_out] at this; exact Prod.ext rfl this
      have hm := htw2.2.2.2.2; rw [he2, triEdge_eq_triVert _ htw2.2.2.1, Prod.mk.injEq] at hm
      set f_in := (st.twins[3 * p_out.1 + 2]!).1
      have hsp_in := hV.2.2.2.2.2.2.1 f_in htw2.1 htw2.2.1
      have hinf_in_f : st.faces[f_in]!.2.2 = R.size := by
        rcases hsp_in.2.2.2 with hfin | hinf''
        · have hlt' : ∀ s < 3, triVert st.faces[f_in]! s < R.size := fun s hs ↦ by
            rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;>
              [exact hV.2.2.1 _ hfin.1; exact hV.2.2.1 _ hfin.2.1; exact hV.2.2.1 _ hfin.2.2.1]
          have := hlt' (((st.twins[3 * p_out.1 + 2]!).2 + 1) % 3) (by omega); omega
        · exact hinf''.2.2.1
      have he_in : (st.twins[3 * p_out.1 + 2]!).2 = 1 := by
        rcases hsp_in.2.2.2 with hfin | hinf''
        · have := hV.2.2.1 _ hfin.2.2.1; omega
        · rcases (show (st.twins[3 * p_out.1 + 2]!).2 = 0 ∨
              (st.twins[3 * p_out.1 + 2]!).2 = 1 ∨
              (st.twins[3 * p_out.1 + 2]!).2 = 2 by have := htw2.2.2.1; omega) with hh | hh | hh
          · rw [hh] at hm; have := hV.2.2.1 _ hinf''.2.1; simp [triVert_eq] at hm; omega
          · exact hh
          · rw [hh] at hm; have := hV.2.2.1 _ hinf''.1; simp [triVert_eq] at hm; omega
      have hv_in : triVert st.faces[f_in]! 1 = v := by rw [he_in] at hm; exact hm.1
      have hf_in_mem : f_in ∈ vertStarSet st v :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htw2.1, htw2.2.1⟩,
            (triHasVert_iff_exists_slot v _).mpr ⟨1, by omega, hv_in⟩⟩
      obtain ⟨k, hk, hkf⟩ := hcyc_out.2.2.2 f_in hf_in_mem
      have hk_eq : step^[k] p_out = (f_in, 1) := by
        obtain ⟨_, _, hfst⟩ := star_step_pres_inj hV v
        exact hfst _ _ (hiter_o k) ⟨htw2.1, htw2.2.1, by omega, hv_in⟩ hkf
      have hstep_in : step (f_in, 1) = p_out := by
        simp only [step, nextAroundVert_eq]
        have hback := htw2.2.2.2.1; rw [he_in] at hback
        change (st.twins[3 * f_in + 1]!) = (p_out.1, 2) at hback
        rw [hback]; exact Prod.ext rfl (by omega)
      have hk1 : step^[k + 1] p_out = p_out := by
        rw [Function.iterate_succ_apply', hk_eq, hstep_in]
      have hkd : k + 1 = d := by
        by_contra hne
        exact hcyc_out.2.2.1 (k + 1) (by omega) (by omega) hk1
      rw [show d - 1 = k by omega, hk_eq]
      exact ⟨hinf_in_f, rfl⟩
    have hd3 : 3 ≤ d := by
      have htw0 := hV.2.2.2.2.2.2.2.2.1 p_out.1 hp_out.1 hp_out.2.1 0 (by omega)
      have hnxt1 : (step^[1] p_out).1 = (st.twins[3 * p_out.1 + 0]!).1 := by
        simp only [Function.iterate_one, step, nextAroundVert_eq, hs_out]
      have hfin1 : st.faces[(step^[1] p_out).1]!.2.2 < R.size := by
        have hsp1 := hV.2.2.2.2.2.2.1 _ htw0.1 htw0.2.1
        rcases hsp1.2.2.2 with hfin | hinf1
        · rw [hnxt1]; exact hV.2.2.1 _ hfin.2.2.1
        · exfalso
          have hsp0 := hV.2.2.2.2.2.2.1 p_out.1 hp_out.1 hp_out.2.1
          rcases hsp0.2.2.2 with hfin0 | hinf0
          · have := hV.2.2.1 _ hfin0.2.2.1; omega
          · have hm := htw0.2.2.2.2
            have he0 : triEdge st.faces[p_out.1]! 0 =
                (st.faces[p_out.1]!.1, st.faces[p_out.1]!.2.1) := rfl
            rw [he0, triEdge_eq_triVert _ htw0.2.2.1, Prod.mk.injEq] at hm
            have he1_0 : (st.twins[3 * p_out.1 + 0]!).2 = 0 := by
              rcases (show (st.twins[3 * p_out.1 + 0]!).2 = 0 ∨
                  (st.twins[3 * p_out.1 + 0]!).2 = 1 ∨
                  (st.twins[3 * p_out.1 + 0]!).2 = 2 by have := htw0.2.2.1; omega) with hh | hh | hh
              · exact hh
              · rw [hh] at hm; simp only [triVert_eq, hinf1.2.2.1] at hm
                have := hV.2.2.1 _ hinf0.1; omega
              · rw [hh] at hm; simp only [triVert_eq, hinf1.2.2.1] at hm
                have := hV.2.2.1 _ hinf0.2.1; omega
            rw [he1_0] at hm; simp only [triVert_eq] at hm
            obtain ⟨m, hmS, hm_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
              (s := {st.faces[p_out.1]!.1, st.faces[p_out.1]!.2.1}) (t := S)
              (lt_of_le_of_lt Finset.card_le_two (by have := hV.2.1; omega))
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm_not
            have hp0 := (h2D _ _ _ (hV.2.2.1 _ hinf0.2.1) (hV.2.2.1 _ hinf0.1) (hV.2.2.1 _ hmS)
              hsp0.1.symm (Ne.symm hm_not.1) hm_not.2).2.mpr (hinf0.2.2.2 m hmS hm_not.1 hm_not.2)
            have hp1 := (h2D _ _ _ (hV.2.2.1 _ hinf1.2.1) (hV.2.2.1 _ hinf1.1) (hV.2.2.1 _ hmS)
              hsp1.1.symm (by rw [hm.1]; exact Ne.symm hm_not.2)
              (by rw [hm.2]; exact hm_not.1)).2.mpr
              (hinf1.2.2.2 m hmS (by rw [hm.1]; exact hm_not.2) (by rw [hm.2]; exact hm_not.1))
            rw [hm.1, hm.2] at hp1
            have : cross2D (P st.faces[p_out.1]!.2.1) (P st.faces[p_out.1]!.1) (P m) =
                -cross2D (P st.faces[p_out.1]!.1) (P st.faces[p_out.1]!.2.1) (P m) := by
              simp only [cross2D_eq]; ring
            linarith
      by_contra hlt; push Not at hlt
      rcases (show d = 1 ∨ d = 2 by have := hcyc_out.1; omega) with h1 | h2
      · have h0 : step^[d] p_out = p_out := hcyc_out.2.1
        rw [h1] at h0; rw [h0] at hfin1; omega
      · rw [show (1 : ℕ) = d - 1 by omega] at hfin1; omega
    have hmid_fin : ∀ j, 1 ≤ j → j ≤ d - 2 → st.faces[(step^[j] p_out).1]!.2.2 < R.size := by
      intro j hj1 hj2
      have hp := hiter_o j
      have hsp := hV.2.2.2.2.2.2.1 _ hp.1 hp.2.1
      rcases hsp.2.2.2 with hfin | hinf
      · exact hV.2.2.1 _ hfin.2.2.1
      · exfalso
        have hmem_inf : (step^[j] p_out).1 ∈ aliveInfFaceSet R.size st :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.1, hp.2.1⟩, hinf.2.2.1⟩
        have h0_inf : p_out.1 ∈ aliveInfFaceSet R.size st :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_out.1, hp_out.2.1⟩, hinf_out_f⟩
        have hd1_inf : (step^[d - 1] p_out).1 ∈ aliveInfFaceSet R.size st :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hiter_o (d - 1)).1,
              (hiter_o (d - 1)).2.1⟩, hinf_pred.1⟩
        rcases (show (step^[j] p_out).2 = 0 ∨ (step^[j] p_out).2 = 1 ∨ (step^[j] p_out).2 = 2 by
            have := hp.2.2.1; omega) with hs | hs | hs
        · have hv1 : st.faces[(step^[j] p_out).1]!.1 = v := by
            have := hp.2.2.2; rw [hs] at this; exact this
          have hv0 : st.faces[p_out.1]!.1 = v := by
            have := hp_out.2.2.2; rw [hs_out] at this; exact this
          have heq := (sphereTriValid_inf_unique_at_vert hV hmem_inf h0_inf).1 (hv1.trans hv0.symm)
          have := hinj_o (x₁ := j) (x₂ := 0) (Finset.mem_range.mpr (by omega))
            (Finset.mem_range.mpr (by omega)) heq
          omega
        · have hv1 : st.faces[(step^[j] p_out).1]!.2.1 = v := by
            have := hp.2.2.2; rw [hs] at this; exact this
          have hvd1 : st.faces[(step^[d - 1] p_out).1]!.2.1 = v := by
            have := (hiter_o (d - 1)).2.2.2; rw [hinf_pred.2] at this; exact this
          have heq := (sphereTriValid_inf_unique_at_vert hV hmem_inf hd1_inf).2
            (hv1.trans hvd1.symm)
          have := hinj_o (x₁ := j) (x₂ := d - 1) (Finset.mem_range.mpr (by omega))
            (Finset.mem_range.mpr (by omega)) heq
          omega
        · have := hp.2.2.2; rw [hs] at this; simp only [triVert_eq, hinf.2.2.1] at this; omega
    set m := d - 2
    let A : ℕ → ℕ := fun i ↦
      if i < m then
        let q := step^[m - i] p_out
        triVert st.faces[q.1]! ((q.2 + 1) % 3)
      else st.faces[p_out.1]!.2.1
    have hstep_o : ∀ n,
        triVert st.faces[(step^[n + 1] p_out).1]! (((step^[n + 1] p_out).2 + 2) % 3) =
        triVert st.faces[(step^[n] p_out).1]! (((step^[n] p_out).2 + 1) % 3) := by
      intro n
      have h1 := hstep_m (n + j_out)
      rw [show n + j_out + 1 = (n + 1) + j_out by omega,
        Function.iterate_add_apply (f := step) (n + 1) j_out,
        Function.iterate_add_apply (f := step) n j_out] at h1
      exact h1
    have hA_right : ∀ i < m,
        triVert st.faces[(step^[m - i] p_out).1]! (((step^[m - i] p_out).2 + 2) % 3) =
          A (i + 1) := by
      intro i hi
      by_cases hi1 : i + 1 < m
      · simp only [A, hi1, ↓reduceIte]
        have hsub : m - i = (m - (i + 1)) + 1 := by omega
        rw [hsub, hstep_o]
      · simp only [A, show ¬(i + 1 < m) by omega, ↓reduceIte]
        have hsub : m - i = 1 := by omega
        rw [hsub]
        have h1 := hstep_o 0
        simp only [Function.iterate_zero_apply] at h1
        rw [h1, hs_out]; rfl
    have hA0 : A 0 = st.faces[(step^[d - 1] p_out).1]!.1 := by
      simp only [A, show 0 < m by omega, ↓reduceIte, Nat.sub_zero]
      have h1 := hstep_o (d - 2)
      rw [show d - 2 + 1 = d - 1 by omega, hinf_pred.2] at h1
      simpa [triVert_eq, m] using h1.symm
    have hAm : A m = st.faces[p_out.1]!.2.1 := by simp [A]
    have hP0 : 0 ≤ cross2D (P v) (P (A 0)) Q := by
      rw [hA0]
      have hp := hiter_o (d - 1)
      have hmem : (step^[d - 1] p_out).1 ∈ vertStarSet st v :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.1, hp.2.1⟩,
            (triHasVert_iff_exists_slot v _).mpr ⟨_, hp.2.2.1, hp.2.2.2⟩⟩
      have hv_eq : st.faces[(step^[d - 1] p_out).1]!.2.1 = v := by
        have := hp.2.2.2; rw [hinf_pred.2] at this; exact this
      exact hinf_in _ hmem hinf_pred.1 hv_eq
    have hPm : ¬(0 ≤ cross2D (P v) (P (A m)) Q) := by
      push Not; rw [hAm]
      have hv_eq : st.faces[p_out.1]!.1 = v := by
        have := hp_out.2.2.2; rw [hs_out] at this; exact this
      exact hinf_out _ (hmem_star j_out) hinf_out_f hv_eq
    obtain ⟨i, hi, hi_t, hi_f⟩ :=
      exists_true_false_step (P := fun k ↦ 0 ≤ cross2D (P v) (P (A k)) Q) hP0 hPm
    push Not at hi_f
    have hq := hiter_o (m - i)
    have hmem_q : (step^[m - i] p_out).1 ∈ vertStarSet st v :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq.1, hq.2.1⟩,
          (triHasVert_iff_exists_slot v _).mpr ⟨_, hq.2.2.1, hq.2.2.2⟩⟩
    have hfin_q := hmid_fin (m - i) (by omega) (by omega)
    have hu_eq : triVert st.faces[(step^[m - i] p_out).1]! (((step^[m - i] p_out).2 + 1) % 3) =
        A i := by simp [A, hi]
    have hv_eq : triVert st.faces[(step^[m - i] p_out).1]! (((step^[m - i] p_out).2 + 2) % 3) =
        A (i + 1) := hA_right i hi
    refine ⟨_, hmem_q, hfin_q, _, hq.2.2.1, hq.2.2.2, ?_, ?_⟩
    · rw [hu_eq]; exact hi_t
    · rw [hv_eq]
      have : cross2D (P v) Q (P (A (i + 1))) = -cross2D (P v) (P (A (i + 1))) Q := by
        simp only [cross2D_eq]; ring
      linarith
  · push Not at hhas_inf
    have hallfin : ∀ j < d, st.faces[(step^[j] st.vertFace[v]!).1]!.2.2 < R.size := fun j hj ↦ by
      have hp := hiter j
      have hsp := hV.2.2.2.2.2.2.1 _ hp.1 hp.2.1
      rcases hsp.2.2.2 with hfin | hinf
      · exact hV.2.2.1 _ hfin.2.2.1
      · exact absurd hinf.2.2.1 (hhas_inf j hj)
    have hge2pi := star_fin_cycle_angle_ge hV h2D hvf hcyc.1 hcyc.2.1 hallfin
    let pairAt : ℕ × ℕ → Point2D × Point2D := fun q ↦
      let t := st.faces[q.1]!
      (P (triVert t ((q.2 + 1) % 3)), P (triVert t ((q.2 + 2) % 3)))
    let L_cyc := (List.range d).map fun j ↦ pairAt (step^[j] st.vertFace[v]!)
    have hinj_d : Set.InjOn (fun j ↦ (step^[j] st.vertFace[v]!).1) (Finset.range d) := by
      have hcard_eq : ((Finset.range d).image (fun j ↦ (step^[j] st.vertFace[v]!).1)).card = d := by
        have hsub : vertStarSet st v ⊆
            (Finset.range d).image (fun j ↦ (step^[j] st.vertFace[v]!).1) := by
          intro f hf; obtain ⟨j, hj, rfl⟩ := hcyc.2.2.2 f hf
          exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
        have hc := Finset.card_image_le (s := Finset.range d)
          (f := fun j ↦ (step^[j] st.vertFace[v]!).1)
        rw [Finset.card_range] at hc
        exact le_antisymm hc (le_trans (Finset.card_le_card hsub) le_rfl)
      exact Finset.injOn_of_card_image_eq (by simpa using hcard_eq)
    have hprop : ∀ j < d,
        (step^[j] st.vertFace[v]!).1 ∈ aliveFinFaceSet R.size st ∧
        0 < cross2D (P v) (pairAt (step^[j] st.vertFace[v]!)).1
          (pairAt (step^[j] st.vertFace[v]!)).2 ∧
        OpenTri (P v) (pairAt (step^[j] st.vertFace[v]!)).1
            (pairAt (step^[j] st.vertFace[v]!)).2 =
          OpenTri (P st.faces[(step^[j] st.vertFace[v]!).1]!.1)
            (P st.faces[(step^[j] st.vertFace[v]!).1]!.2.1)
            (P st.faces[(step^[j] st.vertFace[v]!).1]!.2.2) := by
      intro j hj
      set q := step^[j] st.vertFace[v]!
      have hp : q.1 < st.faces.size ∧ st.alive[q.1]! = true ∧ q.2 < 3 ∧
          triVert st.faces[q.1]! q.2 = v := hiter j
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
    have hL_disj : ∀ a b (ha : a < L_cyc.length) (hb : b < L_cyc.length), a ≠ b →
        OpenTri (P v) L_cyc[a].1 L_cyc[a].2 ∩ OpenTri (P v) L_cyc[b].1 L_cyc[b].2 = ∅ := by
      intro a b ha hb hab
      have ha' : a < d := by simp only [L_cyc, List.length_map, List.length_range] at ha; exact ha
      have hb' : b < d := by simp only [L_cyc, List.length_map, List.length_range] at hb; exact hb
      simp only [L_cyc, List.getElem_map, List.getElem_range]
      rw [(hprop a ha').2.2, (hprop b hb').2.2]
      exact sphereTriValid_fin_openTri_disjoint hV h2D h3D (hprop a ha').1 (hprop b hb').1
        (fun heq ↦ hab (hinj_d (Finset.mem_range.mpr ha') (Finset.mem_range.mpr hb') heq))
    have hL_sum : (L_cyc.map fun q ↦ ccwAngle (P v) q.1 q.2).sum =
        ((List.range d).map fun j ↦
          let q := step^[j] st.vertFace[v]!
          let t := st.faces[q.1]!
          ccwAngle (P v) (P (triVert t ((q.2 + 1) % 3))) (P (triVert t ((q.2 + 2) % 3)))).sum := by
      simp only [L_cyc, List.map_map, Function.comp_def, pairAt]
    let A : ℕ → ℕ := fun i ↦
      let q := step^[d - 1 - (i % d)] st.vertFace[v]!
      triVert st.faces[q.1]! ((q.2 + 1) % 3)
    have hA_right : ∀ i < d,
        triVert st.faces[(step^[d - 1 - i] st.vertFace[v]!).1]!
          (((step^[d - 1 - i] st.vertFace[v]!).2 + 2) % 3) = A ((i + 1) % d) := by
      intro i hi
      simp only [A, Nat.mod_mod]
      by_cases hi1 : i + 1 < d
      · rw [Nat.mod_eq_of_lt hi1]
        have hsub : d - 1 - i = (d - 1 - (i + 1)) + 1 := by omega
        rw [hsub, hstep_m]
      · have hid : i = d - 1 := by omega
        subst hid
        rw [show (d - 1 + 1) % d = 0 by rw [show d - 1 + 1 = d by omega, Nat.mod_self],
          Nat.sub_zero, Nat.sub_self]
        have h1 := hstep_m (d - 1)
        have hret : step^[d] st.vertFace[v]! = st.vertFace[v]! := hcyc.2.1
        rw [show d - 1 + 1 = d by omega, hret] at h1
        exact h1
    have hex_t : ∃ i < d, 0 ≤ cross2D (P v) (P (A i)) Q := by
      by_contra hall_f; push Not at hall_f
      set W : Point2D := (2 * (P v).1 - Q.1, 2 * (P v).2 - Q.2)
      have hWne : W ≠ P v := fun h ↦ hQne (Prod.ext
        (by have := congrArg Prod.fst h; simp only [W] at this; linarith)
        (by have := congrArg Prod.snd h; simp only [W] at this; linarith))
      have hle_pi := halfplane_angle_sum_le_pi hWne L_cyc
        (fun q hq ↦ by obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
                       exact (hprop j (List.mem_range.mp hj)).2.1)
        (fun q hq ↦ by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
          have hj' : j < d := List.mem_range.mp hj
          have h1 := hall_f (d - 1 - j) (by omega)
          have h2 := hall_f ((d - 1 - j + 1) % d) (Nat.mod_lt _ hcyc.1)
          have he1 : (pairAt (step^[j] st.vertFace[v]!)).1 = P (A (d - 1 - j)) := by
            simp only [pairAt, A, Nat.mod_eq_of_lt (show d - 1 - j < d by omega),
              show d - 1 - (d - 1 - j) = j by omega]
          have he2 : (pairAt (step^[j] st.vertFace[v]!)).2 = P (A ((d - 1 - j + 1) % d)) := by
            have hr' := hA_right (d - 1 - j) (by omega)
            rw [show d - 1 - (d - 1 - j) = j by omega] at hr'
            simp only [pairAt, hr']
          rw [he1, he2]
          have hc : ∀ X : Point2D, cross2D (P v) W X = cross2D (P v) X Q := fun X ↦ by
            simp only [W, cross2D_eq]; ring
          rw [hc, hc]; exact ⟨h1.le, h2.le⟩)
        hL_disj
      rw [hL_sum] at hle_pi; linarith [Real.pi_pos]
    have hex_f : ∃ j < d, cross2D (P v) (P (A j)) Q < 0 := by
      by_contra hall_t; push Not at hall_t
      have hle_pi := halfplane_angle_sum_le_pi hQne L_cyc
        (fun q hq ↦ by obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
                       exact (hprop j (List.mem_range.mp hj)).2.1)
        (fun q hq ↦ by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
          have hj' : j < d := List.mem_range.mp hj
          have h1 := hall_t (d - 1 - j) (by omega)
          have h2 := hall_t ((d - 1 - j + 1) % d) (Nat.mod_lt _ hcyc.1)
          have he1 : (pairAt (step^[j] st.vertFace[v]!)).1 = P (A (d - 1 - j)) := by
            simp only [pairAt, A, Nat.mod_eq_of_lt (show d - 1 - j < d by omega),
              show d - 1 - (d - 1 - j) = j by omega]
          have he2 : (pairAt (step^[j] st.vertFace[v]!)).2 = P (A ((d - 1 - j + 1) % d)) := by
            have hr' := hA_right (d - 1 - j) (by omega)
            rw [show d - 1 - (d - 1 - j) = j by omega] at hr'
            simp only [pairAt, hr']
          rw [he1, he2]
          have hc : ∀ X : Point2D, cross2D (P v) Q X = -cross2D (P v) X Q := fun X ↦ by
            simp only [cross2D_eq]; ring
          rw [hc, hc]; exact ⟨by linarith, by linarith⟩)
        hL_disj
      rw [hL_sum] at hle_pi; linarith [Real.pi_pos]
    obtain ⟨i₀, hi₀, ht₀⟩ := hex_t
    obtain ⟨j₀, hj₀, hf₀'⟩ := hex_f
    set len := (j₀ + d - i₀) % d
    have hA_mod : ∀ k, A (k % d) = A k := fun k ↦ by simp only [A, Nat.mod_mod]
    have hP0' : 0 ≤ cross2D (P v) (P (A (i₀ + 0))) Q := by simpa using ht₀
    have hPm' : ¬(0 ≤ cross2D (P v) (P (A (i₀ + len))) Q) := by
      have hmod : (i₀ + len) % d = j₀ := by
        dsimp only [len]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i₀ + (j₀ + d - i₀) = j₀ + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj₀]
      rw [← hA_mod (i₀ + len), hmod]; linarith
    obtain ⟨k, _, hkt, hkf⟩ := exists_true_false_step
      (P := fun t ↦ 0 ≤ cross2D (P v) (P (A (i₀ + t))) Q) hP0' hPm'
    push Not at hkf
    set i := (i₀ + k) % d
    have hi : i < d := Nat.mod_lt _ hcyc.1
    have hi_nxt : (i + 1) % d = (i₀ + (k + 1)) % d := by
      dsimp only [i]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    have hq := hiter (d - 1 - i)
    refine ⟨_, hmem_star (d - 1 - i), hallfin _ (by omega), _, hq.2.2.1, hq.2.2.2, ?_, ?_⟩
    · have he1 : triVert st.faces[(step^[d - 1 - i] st.vertFace[v]!).1]!
          (((step^[d - 1 - i] st.vertFace[v]!).2 + 1) % 3) = A (i₀ + k) := by
        rw [← hA_mod (i₀ + k)]; simp only [A, i, Nat.mod_mod]
      rw [he1]; exact hkt
    · have he2 := hA_right i hi
      rw [he2, hi_nxt, hA_mod]
      have : cross2D (P v) Q (P (A (i₀ + (k + 1)))) =
          -cross2D (P v) (P (A (i₀ + (k + 1)))) Q := by simp only [cross2D_eq]; ring
      linarith

/-- **Seed existence on an `x`-neighbor (`lem_maxadj` + `cone_linear_max_le`)**:
If `w ∈ S` is an `x`-neighbor of `r ∉ S` in `S ∪ {r}` (no `m ∈ S` lies strictly between `w` and
`r`), then some alive face incident to `w` conflicts with `r`. -/
theorem sphereTriValid_seed_on_nbr {R : Array Point2D} {S : Finset ℕ} {st : SphereTri}
    (hV : SphereTriValid R S st) {r w : ℕ} (hr : r < R.size) (hrS : r ∉ S) (hw : w ∈ S)
    (hnbr : ∀ m ∈ S, ¬(w < m ∧ m < r) ∧ ¬(r < m ∧ m < w)) :
    ∃ f ∈ vertStarSet st w, faceConflicts R st.faces[f]! r := by
  classical
  have hw_lt : w < R.size := hV.2.2.1 w hw
  have hwr_ne : w ≠ r := fun h ↦ hrS (h ▸ hw)
  have hchain_lt : ∀ i j, i < R.size → j < R.size → i < j →
      R[i]!.1 < R[j]!.1 ∧ R[j]!.2 < R[i]!.2 := fun i j hi hj hij ↦ by
    rw [getElem!_pos R i hi, getElem!_pos R j hj]
    exact hV.1 i j (by simpa using hi) (by simpa using hj) hij
  let q_mid : Point2D := ((R[w]!.1 + R[r]!.1) / 2, (R[w]!.2 + R[r]!.2) / 2)
  have hmid_eq : diagramFn R[w]! q_mid = diagramFn R[r]! q_mid := by
    simp only [diagramFn_eq, q_mid]; ring
  have hmid_gt : ∀ m ∈ S, m ≠ w → diagramFn R[m]! q_mid < diagramFn R[w]! q_mid := by
    intro m hm hmw
    suffices hsp : shiftedProduct q_mid.1 q_mid.2 R[m]! < shiftedProduct q_mid.1 q_mid.2 R[w]! by
      simp only [shiftedProduct_eq, diagramFn_eq] at hsp ⊢; linarith
    have hm_lt : m < R.size := hV.2.2.1 m hm
    have hmr_ne : m ≠ r := fun h ↦ hrS (h ▸ hm)
    have hsp_eq : shiftedProduct q_mid.1 q_mid.2 R[w]! = shiftedProduct q_mid.1 q_mid.2 R[r]! := by
      simp only [shiftedProduct_eq, q_mid]; ring
    have hno := hnbr m hm
    rcases lt_or_gt_of_ne hwr_ne with hwr | hrw
    · have h1 := hchain_lt w r hw_lt hr hwr
      by_cases hmw' : m < w
      · have h2 := hchain_lt m w hm_lt hw_lt hmw'
        simp only [shiftedProduct_eq, q_mid]; nlinarith
      · have hrm : r < m := by omega
        have h2 := hchain_lt r m hr hm_lt hrm
        rw [hsp_eq]; simp only [shiftedProduct_eq, q_mid]; nlinarith
    · have h1 := hchain_lt r w hr hw_lt hrw
      by_cases hmr : m < r
      · have h2 := hchain_lt m r hm_lt hr hmr
        rw [hsp_eq]; simp only [shiftedProduct_eq, q_mid]; nlinarith
      · have hwm : w < m := by omega
        have h2 := hchain_lt w m hw_lt hm_lt hwm
        simp only [shiftedProduct_eq, q_mid]; nlinarith
  have hrr_gt : diagramFn R[w]! R[r]! < diagramFn R[r]! R[r]! := by
    suffices hsp : shiftedProduct R[r]!.1 R[r]!.2 R[w]! < shiftedProduct R[r]!.1 R[r]!.2 R[r]! by
      simp only [shiftedProduct_eq, diagramFn_eq] at hsp ⊢; linarith
    simp only [shiftedProduct_eq, sub_self, mul_zero]
    rcases lt_or_gt_of_ne hwr_ne with hwr | hrw
    · have h1 := hchain_lt w r hw_lt hr hwr; nlinarith
    · have h1 := hchain_lt r w hr hw_lt hrw; nlinarith
  have hS_other : ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∀ m ∈ S, m ≠ w →
        diagramFn R[m]! ((1 - η) * q_mid.1 + η * R[r]!.1, (1 - η) * q_mid.2 + η * R[r]!.2) <
        diagramFn R[w]! ((1 - η) * q_mid.1 + η * R[r]!.1, (1 - η) * q_mid.2 + η * R[r]!.2) := by
    let S' := S.erase w
    by_cases hne : S'.Nonempty
    · let gap : ℕ → ℝ := fun m ↦ diagramFn R[w]! q_mid - diagramFn R[m]! q_mid
      let err : ℕ → ℝ := fun m ↦ |diagramFn R[w]! R[r]! - diagramFn R[m]! R[r]!| + gap m + 1
      let bnd : ℕ → ℝ := fun m ↦ gap m / (2 * err m)
      obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image S' bnd hne
      have hb_pos : ∀ m ∈ S', 0 < bnd m := fun m hm ↦ by
        have hmw := Finset.mem_erase.mp hm
        have hg : 0 < gap m := by dsimp only [gap]; linarith [hmid_gt m hmw.2 hmw.1]
        have he : 0 < err m := by dsimp only [err]; positivity
        exact div_pos hg (by positivity)
      set η := min (1 / 2 : ℝ) (bnd m₀)
      refine ⟨η, lt_min (by norm_num) (hb_pos m₀ hm₀),
        lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun m hm hmw ↦ ?_⟩
      have hm' : m ∈ S' := Finset.mem_erase.mpr ⟨hmw, hm⟩
      have hη_le : η ≤ bnd m := le_trans (min_le_right _ _) (hmin m hm')
      have hg : 0 < gap m := by dsimp only [gap]; linarith [hmid_gt m hm hmw]
      have he : 0 < err m := by dsimp only [err]; positivity
      have hmul : η * (2 * err m) ≤ gap m := by
        have h1 := mul_le_mul_of_nonneg_right hη_le (show 0 ≤ 2 * err m by positivity)
        rwa [show bnd m * (2 * err m) = gap m by dsimp only [bnd]; field_simp [he.ne']] at h1
      have hlin : diagramFn R[w]! ((1 - η) * q_mid.1 + η * R[r]!.1,
              (1 - η) * q_mid.2 + η * R[r]!.2) -
            diagramFn R[m]! ((1 - η) * q_mid.1 + η * R[r]!.1,
              (1 - η) * q_mid.2 + η * R[r]!.2) =
          (1 - η) * gap m + η * (diagramFn R[w]! R[r]! - diagramFn R[m]! R[r]!) := by
        simp only [diagramFn_eq, gap]; ring
      have habs : -|diagramFn R[w]! R[r]! - diagramFn R[m]! R[r]!| ≤
          diagramFn R[w]! R[r]! - diagramFn R[m]! R[r]! := neg_abs_le _
      have hη0 : 0 < η := lt_min (by norm_num) (hb_pos m₀ hm₀)
      dsimp only [err] at hmul
      nlinarith
    · exact ⟨1 / 2, by norm_num, by norm_num, fun m hm hmw ↦
        (hne ⟨m, Finset.mem_erase.mpr ⟨hmw, hm⟩⟩).elim⟩
  obtain ⟨η, hη0, hη1, hη_gt⟩ := hS_other
  let q : Point2D := ((1 - η) * q_mid.1 + η * R[r]!.1, (1 - η) * q_mid.2 + η * R[r]!.2)
  have hq_wr : diagramFn R[w]! q < diagramFn R[r]! q := by
    have hlin : diagramFn R[r]! q - diagramFn R[w]! q =
        (1 - η) * (diagramFn R[r]! q_mid - diagramFn R[w]! q_mid) +
        η * (diagramFn R[r]! R[r]! - diagramFn R[w]! R[r]!) := by
      simp only [diagramFn_eq, q]; ring
    nlinarith
  -- Step 3: Pick `(ε₁, ε₂)` small enough so `Φ(p) = q.1 * p.1.1 + q.2 * p.1.2 - p.2` preserves
  -- `Φ(L3 m) < Φ(L3 w) < Φ(L3 r)` for all `m ∈ S \ {w}`!
  let M_r : ℝ := (S.sum fun m ↦ |q.1| * R[m]!.1 ^ 2 + |R[m]!.1 ^ 3|) +
    |q.1| * R[r]!.1 ^ 2 + |R[r]!.1 ^ 3| + |q.1| * R[w]!.1 ^ 2 + |R[w]!.1 ^ 3| + 1
  have hM_r : 0 < M_r := by
    have hs : 0 ≤ S.sum fun m ↦ |q.1| * R[m]!.1 ^ 2 + |R[m]!.1 ^ 3| :=
      Finset.sum_nonneg (fun m _ ↦ by positivity)
    dsimp only [M_r]; positivity
  have hgap_all : ∃ g > 0, g ≤ diagramFn R[r]! q - diagramFn R[w]! q ∧
      ∀ m ∈ S, m ≠ w → g ≤ diagramFn R[w]! q - diagramFn R[m]! q := by
    let S' := S.erase w
    by_cases hne : S'.Nonempty
    · obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image S'
        (fun m ↦ diagramFn R[w]! q - diagramFn R[m]! q) hne
      have hmw₀ := Finset.mem_erase.mp hm₀
      refine ⟨min (diagramFn R[r]! q - diagramFn R[w]! q)
          (diagramFn R[w]! q - diagramFn R[m₀]! q),
        lt_min (by linarith) (by linarith [hη_gt m₀ hmw₀.2 hmw₀.1]),
        min_le_left _ _, fun m hm hmw ↦
          le_trans (min_le_right _ _) (hmin m (Finset.mem_erase.mpr ⟨hmw, hm⟩))⟩
    · exact ⟨diagramFn R[r]! q - diagramFn R[w]! q, by linarith, le_rfl,
        fun m hm hmw ↦ (hne ⟨m, Finset.mem_erase.mpr ⟨hmw, hm⟩⟩).elim⟩
  obtain ⟨g, hg0, hgr, hgm⟩ := hgap_all
  obtain ⟨ε₁, ε₂, hε₁0, hε₁_lt, hε₂0, hε₂_lt, h2D, h3D⟩ :=
    exists_eps_realizing_lex R (fun i j hi hj hne ↦ maximalChain_x_inj hV.1 hi hj hne)
      (div_pos hg0 (show 0 < 4 * M_r by positivity))
  let P : ℕ → Point2D := fun i ↦ dual2DEps ε₁ R[i]!
  let L3 : ℕ → Point2D × ℝ := fun i ↦ lift3DEps ε₁ ε₂ R[i]!
  let Φ : Point2D × ℝ → ℝ := fun p ↦ q.1 * p.1.1 + q.2 * p.1.2 - p.2
  have hΦ_eq : ∀ p : Point2D,
      Φ (lift3DEps ε₁ ε₂ p) = diagramFn p q + ε₁ * q.1 * p.1 ^ 2 - ε₂ * p.1 ^ 3 := fun p ↦ by
    simp only [Φ, lift3DEps_eq, dual2DEps_eq, diagramFn_eq]; ring
  have hpert_bd : ∀ i, i ∈ S ∨ i = r → |Φ (L3 i) - diagramFn R[i]! q| < g / 4 := by
    intro i hi
    rw [hΦ_eq]
    have hsub : diagramFn R[i]! q + ε₁ * q.1 * R[i]!.1 ^ 2 - ε₂ * R[i]!.1 ^ 3 - diagramFn R[i]! q =
        ε₁ * (q.1 * R[i]!.1 ^ 2) - ε₂ * R[i]!.1 ^ 3 := by ring
    rw [hsub]
    have hle_M : |q.1| * R[i]!.1 ^ 2 + |R[i]!.1 ^ 3| ≤ M_r := by
      rcases hi with hiS | rfl
      · have hle1 := Finset.single_le_sum (f := fun m ↦ |q.1| * R[m]!.1 ^ 2 + |R[m]!.1 ^ 3|)
          (fun m _ ↦ by positivity) hiS
        have hpos_rest : 0 ≤ |q.1| * R[r]!.1 ^ 2 + |R[r]!.1 ^ 3| +
            |q.1| * R[w]!.1 ^ 2 + |R[w]!.1 ^ 3| + 1 := by positivity
        dsimp only [M_r]; linarith
      · have hs : 0 ≤ S.sum fun m ↦ |q.1| * R[m]!.1 ^ 2 + |R[m]!.1 ^ 3| :=
          Finset.sum_nonneg (fun m _ ↦ by positivity)
        have hpos_w : 0 ≤ |q.1| * R[w]!.1 ^ 2 + |R[w]!.1 ^ 3| + 1 := by positivity
        dsimp only [M_r]; linarith
    have h1 : |ε₁ * (q.1 * R[i]!.1 ^ 2) - ε₂ * R[i]!.1 ^ 3| ≤
        max ε₁ ε₂ * (|q.1| * R[i]!.1 ^ 2 + |R[i]!.1 ^ 3|) := by
      calc |ε₁ * (q.1 * R[i]!.1 ^ 2) - ε₂ * R[i]!.1 ^ 3|
          ≤ |ε₁ * (q.1 * R[i]!.1 ^ 2)| + |ε₂ * R[i]!.1 ^ 3| := abs_sub _ _
        _ = ε₁ * (|q.1| * R[i]!.1 ^ 2) + ε₂ * |R[i]!.1 ^ 3| := by
            simp only [abs_mul, abs_of_pos hε₁0, abs_of_pos hε₂0,
              abs_of_nonneg (sq_nonneg R[i]!.1)]
        _ ≤ max ε₁ ε₂ * (|q.1| * R[i]!.1 ^ 2) + max ε₁ ε₂ * |R[i]!.1 ^ 3| := add_le_add
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
        _ = max ε₁ ε₂ * (|q.1| * R[i]!.1 ^ 2 + |R[i]!.1 ^ 3|) := by ring
    have hmax_lt : max ε₁ ε₂ < g / (4 * M_r) := max_lt hε₁_lt hε₂_lt
    have hmul_lt : max ε₁ ε₂ * M_r < g / 4 := by
      have := (lt_div_iff₀ (show 0 < 4 * M_r by positivity)).mp hmax_lt
      linarith
    have hmax_nn : 0 ≤ max ε₁ ε₂ := le_trans hε₁0.le (le_max_left _ _)
    calc |ε₁ * (q.1 * R[i]!.1 ^ 2) - ε₂ * R[i]!.1 ^ 3|
        ≤ max ε₁ ε₂ * (|q.1| * R[i]!.1 ^ 2 + |R[i]!.1 ^ 3|) := h1
      _ ≤ max ε₁ ε₂ * M_r := mul_le_mul_of_nonneg_left hle_M hmax_nn
      _ < g / 4 := hmul_lt
  have hΦ_wr : Φ (L3 w) < Φ (L3 r) := by
    have bw := abs_lt.mp (hpert_bd w (Or.inl hw))
    have br := abs_lt.mp (hpert_bd r (Or.inr rfl))
    linarith
  have hΦ_mw : ∀ m ∈ S, m ≠ w → Φ (L3 m) < Φ (L3 w) := fun m hm hmw ↦ by
    have bw := abs_lt.mp (hpert_bd w (Or.inl hw))
    have bm := abs_lt.mp (hpert_bd m (Or.inl hm))
    have := hgm m hm hmw
    linarith
  -- Step 4: Suppose for contradiction NO face in `vertStarSet st w` conflicts with `r`.
  by_contra hno; push Not at hno
  -- Helper: if any alive finite face `(w, u, v)` around `w` contains the ray `P r - P w` in its
  -- closed positive cone, `cone_linear_max_le` gives an immediate contradiction!
  have hcone_contra : ∀ f ∈ vertStarSet st w, ∀ s < 3, triVert st.faces[f]! s = w →
      st.faces[f]!.2.2 < R.size →
      let u := triVert st.faces[f]! ((s + 1) % 3)
      let v := triVert st.faces[f]! ((s + 2) % 3)
      0 ≤ cross2D (P w) (P u) (P r) → 0 ≤ cross2D (P w) (P r) (P v) → False := by
    intro f hf s hs hsw hfin_f u v hc1 hc2
    have hfa := (Finset.mem_filter.mp hf).1
    have hsp := hV.2.2.2.2.2.2.1 f (Finset.mem_range.mp (Finset.mem_filter.mp hfa).1)
      (Finset.mem_filter.mp hfa).2
    rcases hsp.2.2.2 with hfin | hinf
    · have hccw0 := (h2D _ _ _ (hV.2.2.1 _ hfin.1) (hV.2.2.1 _ hfin.2.1) (hV.2.2.1 _ hfin.2.2.1)
        hsp.1 hsp.2.1 hsp.2.2.1).2.mpr hfin.2.2.2.1
      have hnc := hno f hf
      simp only [faceConflicts_iff, show st.faces[f]!.2.2 ≠
        R.size by omega, ↓reduceIte, not_not] at hnc
      have hdet0 := (h3D _ _ _ _ (hV.2.2.1 _ hfin.1) (hV.2.2.1 _ hfin.2.1) (hV.2.2.1 _ hfin.2.2.1)
        hr hsp.1 hsp.2.2.1.symm (fun h ↦ hrS (h ▸ hfin.1)) hsp.2.1
        (fun h ↦ hrS (h ▸ hfin.2.1)) (fun h ↦ hrS (h ▸ hfin.2.2.1))).2.mpr hnc
      have hrot : 0 < cross2D (P w) (P u) (P v) ∧ 0 ≤ det4Pt (L3 w) (L3 u) (L3 v) (L3 r) ∧
          u ∈ S ∧ u ≠ w ∧ v ∈ S ∧ v ≠ w := by
        rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;>
          simp only [triVert_eq] at hsw
        · subst hsw; exact ⟨hccw0, hdet0.le, hfin.2.1, hsp.1.symm, hfin.2.2.1, hsp.2.2.1⟩
        · subst hsw; refine ⟨by rw [← cross2D_cyc]; exact hccw0,
            by rw [det4Pt_cyc1]; exact hdet0.le, hfin.2.2.1, hsp.2.1.symm, hfin.1, hsp.1⟩
        · subst hsw; refine ⟨by rw [cross2D_cyc]; exact hccw0,
            by rw [det4Pt_cyc2]; exact hdet0.le, hfin.1, hsp.2.2.1.symm, hfin.2.1, hsp.2.1⟩
      set D := cross2D (P w) (P u) (P v)
      set α := cross2D (P w) (P r) (P v) / D
      set β := cross2D (P w) (P u) (P r) / D
      have hα0 : 0 ≤ α := div_nonneg hc2 hrot.1.le
      have hβ0 : 0 ≤ β := div_nonneg hc1 hrot.1.le
      have hDne : D ≠ 0 := hrot.1.ne'
      have hx : (P r).1 - (P w).1 = α * ((P u).1 - (P w).1) + β * ((P v).1 - (P w).1) := by
        simp only [α, β]; field_simp; simp only [D, cross2D_eq]; ring
      have hy : (P r).2 - (P w).2 = α * ((P u).2 - (P w).2) + β * ((P v).2 - (P w).2) := by
        simp only [α, β]; field_simp; simp only [D, cross2D_eq]; ring
      have hcle : Φ (L3 r) - Φ (L3 w) ≤
          α * (Φ (L3 u) - Φ (L3 w)) + β * (Φ (L3 v) - Φ (L3 w)) :=
        cone_linear_max_le (pi := L3 w) (pu := L3 u) (pv := L3 v) (pm := L3 r) (q := q)
          hrot.1 hrot.2.1 hx hy
      have hu_lt := hΦ_mw u hrot.2.2.1 hrot.2.2.2.1
      have hv_lt := hΦ_mw v hrot.2.2.2.2.1 hrot.2.2.2.2.2
      have h1 : α * (Φ (L3 u) - Φ (L3 w)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hα0 (sub_nonpos.mpr hu_lt.le)
      have h2 : β * (Φ (L3 v) - Φ (L3 w)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hβ0 (sub_nonpos.mpr hv_lt.le)
      linarith [hΦ_wr, hcle, h1, h2]
    · omega
  -- Step 5: Apply `sphereTriValid_exists_star_cone_containing_ray` with `Q = P r`:
  have hPr_ne : P r ≠ P w := fun h ↦
    maximalChain_x_inj hV.1 hr hw_lt hwr_ne.symm (by
      have := congrArg Prod.snd h; simp only [P, dual2DEps_eq] at this; linarith)
  have hinf_out : ∀ f ∈ vertStarSet st w, st.faces[f]!.2.2 = R.size → st.faces[f]!.1 = w →
      cross2D (P w) (P st.faces[f]!.2.1) (P r) < 0 := by
    intro f hf hinf hv1
    have hnc := hno f hf
    simp only [faceConflicts_iff, hinf, ↓reduceIte] at hnc
    have hfa := (Finset.mem_filter.mp hf).1
    have hsp := hV.2.2.2.2.2.2.1 f (Finset.mem_range.mp (Finset.mem_filter.mp hfa).1)
      (Finset.mem_filter.mp hfa).2
    rcases hsp.2.2.2 with hfin | hinf'
    · have := hV.2.2.1 _ hfin.2.2.1; omega
    · have h2 := h2D _ _ _ (hV.2.2.1 _ hinf'.1) (hV.2.2.1 _ hinf'.2.1) hr hsp.1
        (fun h ↦ hrS (h ▸ hinf'.2.1)) (fun h ↦ hrS (h.symm ▸ hinf'.1))
      rw [← hv1]
      exact lt_of_le_of_ne (by by_contra hgt; push Not at hgt; exact hnc (h2.2.mp hgt)) h2.1
  have hinf_in : ∀ f ∈ vertStarSet st w, st.faces[f]!.2.2 = R.size → st.faces[f]!.2.1 = w →
      0 ≤ cross2D (P w) (P st.faces[f]!.1) (P r) := by
    intro f hf hinf hv2
    have hnc := hno f hf
    simp only [faceConflicts_iff, hinf, ↓reduceIte] at hnc
    have hfa := (Finset.mem_filter.mp hf).1
    have hsp := hV.2.2.2.2.2.2.1 f (Finset.mem_range.mp (Finset.mem_filter.mp hfa).1)
      (Finset.mem_filter.mp hfa).2
    rcases hsp.2.2.2 with hfin | hinf'
    · have := hV.2.2.1 _ hfin.2.2.1; omega
    · have h2 := h2D _ _ _ (hV.2.2.1 _ hinf'.1) (hV.2.2.1 _ hinf'.2.1) hr hsp.1
        (fun h ↦ hrS (h ▸ hinf'.2.1)) (fun h ↦ hrS (h.symm ▸ hinf'.1))
      have hle : cross2D (P st.faces[f]!.1) (P w) (P r) ≤ 0 := by
        rw [← hv2]; by_contra hgt; push Not at hgt; exact hnc (h2.2.mp hgt)
      have : cross2D (P w) (P st.faces[f]!.1) (P r) =
          -cross2D (P st.faces[f]!.1) (P w) (P r) := by simp only [cross2D_eq]; ring
      linarith
  obtain ⟨f, hf, hfin_f, s, hs, hsw, hc1, hc2⟩ :=
    sphereTriValid_exists_star_cone_containing_ray hV h2D h3D hw hPr_ne hinf_out hinf_in
  exact hcone_contra f hf s hs hsw hfin_f hc1 hc2

/-! ### Section 3: Base 4-face tetrahedron & finite-face extraction to `IsPerturbedLowerHull` -/

/-- Construct the initial 4-face closed 2-sphere triangulation on 3 distinct sites `{a, b, c}`
in `R.size + 4` ticks. -/
noncomputable def initSphereTriM (R : Array Point2D) (a b c : ℕ) : TimeM ℕ SphereTri := do
  TimeM.tick (R.size + 4)
  let k := R.size
  let (u, v, w) :=
    if lexPos2Bool (cross2DMax R[a]! R[b]! R[c]!) then (a, b, c) else (a, c, b)
  let faces : Array (ℕ × ℕ × ℕ) := #[(u, v, w), (v, u, k), (w, v, k), (u, w, k)]
  let twins : Array (ℕ × ℕ) :=
    #[(1, 0), (2, 0), (3, 0),
      (0, 0), (3, 2), (2, 1),
      (0, 1), (1, 2), (3, 1),
      (0, 2), (2, 2), (1, 1)]
  let alive : Array Bool := #[true, true, true, true]
  let vf0 := Array.replicate k (0, 0)
  let vf1 := vf0.set! u (0, 0)
  let vf2 := vf1.set! v (0, 1)
  let vf3 := vf2.set! w (0, 2)
  pure { faces := faces, twins := twins, alive := alive, vertFace := vf3 }

/-- Exact specification of `initSphereTriM`: runs in `R.size + 4` ticks and satisfies
`SphereTriValid R {a, b, c}`. -/
theorem initSphereTriM_spec {R : Array Point2D} (hchain : IsMaximalChain R.toList)
    {a b c : ℕ} (ha : a < R.size) (hb : b < R.size) (hc : c < R.size)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (initSphereTriM R a b c).time = R.size + 4 ∧
    SphereTriValid R ({a, b, c} : Finset ℕ) (initSphereTriM R a b c).ret := by
  have hS_card : ({a, b, c} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have hS_lt : ∀ m ∈ ({a, b, c} : Finset ℕ), m < R.size := fun m hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> assumption
  -- Check orientation of `(u, v, w)`:
  obtain ⟨ε₁, _, _, _, _, _, h2D, _⟩ :=
    exists_eps_realizing_lex R (fun i j hi hj hne ↦ maximalChain_x_inj hchain hi hj hne) one_pos
  have horient : ∀ u v w : ℕ, u < R.size → v < R.size → w < R.size →
      u ≠ v → v ≠ w → w ≠ u →
      lexPos2 (cross2DMax R[u]! R[v]! R[w]!) ∨ lexPos2 (cross2DMax R[u]! R[w]! R[v]!) := by
    intro u v w hu hv hw huv hvw hwu
    have h1 := h2D u v w hu hv hw huv hvw hwu
    have h2 := h2D u w v hu hw hv hwu.symm hvw.symm huv.symm
    have hanti : cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[w]!) (dual2DEps ε₁ R[v]!) =
        -cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[v]!) (dual2DEps ε₁ R[w]!) := by
      simp only [cross2D_eq]; ring
    rcases lt_or_gt_of_ne h1.1 with hlt | hgt
    · right; exact h2.2.mp (by linarith)
    · left; exact h1.2.mp hgt
  set p := if lexPos2Bool (cross2DMax R[a]! R[b]! R[c]!) then (a, b, c) else (a, c, b)
  set u := p.1; set v := p.2.1; set w := p.2.2
  have huvw : u ∈ ({a, b, c} : Finset ℕ) ∧ v ∈ ({a, b, c} : Finset ℕ) ∧ w ∈ ({a, b, c} : Finset ℕ) ∧
      u < R.size ∧ v < R.size ∧ w < R.size ∧
      u ≠ v ∧ v ≠ w ∧ w ≠ u ∧
      lexPos2 (cross2DMax R[u]! R[v]! R[w]!) ∧
      ({a, b, c} : Finset ℕ) = {u, v, w} := by
    simp only [u, v, w, p]
    split_ifs with h
    · exact ⟨by simp, by simp, by simp, ha, hb, hc, hab, hbc, hca,
        (lexPos2Bool_eq_true _).mp h, rfl⟩
    · have hnot : ¬lexPos2 (cross2DMax R[a]! R[b]! R[c]!) := fun hl ↦
        h ((lexPos2Bool_eq_true _).mpr hl)
      have hpos := (horient a b c ha hb hc hab hbc hca).resolve_left hnot
      refine ⟨by simp, by simp, by simp, ha, hc, hb, hca.symm, hbc.symm, hab.symm, hpos, ?_⟩
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hcyc_pos : lexPos2 (cross2DMax R[v]! R[w]! R[u]!) ∧
      lexPos2 (cross2DMax R[w]! R[u]! R[v]!) := by
    have h1 := (h2D u v w huvw.2.2.2.1 huvw.2.2.2.2.1 huvw.2.2.2.2.2.1
      huvw.2.2.2.2.2.2.1 huvw.2.2.2.2.2.2.2.1 huvw.2.2.2.2.2.2.2.2.1).2.mpr
      huvw.2.2.2.2.2.2.2.2.2.1
    refine ⟨(h2D v w u huvw.2.2.2.2.1 huvw.2.2.2.2.2.1 huvw.2.2.2.1
        huvw.2.2.2.2.2.2.2.1 huvw.2.2.2.2.2.2.2.2.1 huvw.2.2.2.2.2.2.1).2.mp ?_,
      (h2D w u v huvw.2.2.2.2.2.1 huvw.2.2.2.1 huvw.2.2.2.2.1
        huvw.2.2.2.2.2.2.2.2.1 huvw.2.2.2.2.2.2.1 huvw.2.2.2.2.2.2.2.1).2.mp ?_⟩
    · rw [← cross2D_cyc]; exact h1
    · rw [cross2D_cyc]; exact h1
  simp only [initSphereTriM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, TimeM.time_pure,
    TimeM.ret_pure, add_zero]
  set st : SphereTri :=
    { faces := #[(u, v, w), (v, u, R.size), (w, v, R.size), (u, w, R.size)]
      twins := #[(1, 0), (2, 0), (3, 0),
                 (0, 0), (3, 2), (2, 1),
                 (0, 1), (1, 2), (3, 1),
                 (0, 2), (2, 2), (1, 1)]
      alive := #[true, true, true, true]
      vertFace := (((Array.replicate R.size (0, 0)).set! u (0, 0)).set! v (0, 1)).set! w (0, 2) }
  change True ∧ SphereTriValid R {a, b, c} st
  have hfsz : st.faces.size = 4 := rfl
  have htsz : st.twins.size = 12 := rfl
  have hasz : st.alive.size = 4 := rfl
  have hf0 : st.faces[0]! = (u, v, w) := rfl
  have hf1 : st.faces[1]! = (v, u, R.size) := rfl
  have hf2 : st.faces[2]! = (w, v, R.size) := rfl
  have hf3 : st.faces[3]! = (u, w, R.size) := rfl
  have hal_t : ∀ i < 4, st.alive[i]! = true := fun i hi ↦ by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  have huv_ne : u ≠ v := huvw.2.2.2.2.2.2.1
  have hvw_ne : v ≠ w := huvw.2.2.2.2.2.2.2.1
  have hwu_ne : w ≠ u := huvw.2.2.2.2.2.2.2.2.1
  have hu_lt : u < R.size := huvw.2.2.2.1
  have hv_lt : v < R.size := huvw.2.2.2.2.1
  have hw_lt : w < R.size := huvw.2.2.2.2.2.1
  refine ⟨trivial, hchain, by omega, hS_lt, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [st, Array.size_setIfInBounds]
  · intro f hf _
    have hf4 : f < 4 := by omega
    rcases (show f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [hf0]
      refine ⟨huv_ne, hvw_ne, hwu_ne, Or.inl ⟨huvw.1, huvw.2.1, huvw.2.2.1,
        huvw.2.2.2.2.2.2.2.2.2.1, fun m hm h1 h2 h3 ↦ ?_⟩⟩
      rw [huvw.2.2.2.2.2.2.2.2.2.2] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; tauto
    · rw [hf1]; dsimp only
      refine ⟨huv_ne.symm, by omega, by omega, Or.inr ⟨huvw.2.1, huvw.1, rfl, fun m hm h1 h2 ↦ ?_⟩⟩
      rw [huvw.2.2.2.2.2.2.2.2.2.2] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have hmw : m = w := by tauto
      rw [hmw]; exact huvw.2.2.2.2.2.2.2.2.2.1
    · rw [hf2]; dsimp only
      refine ⟨hvw_ne.symm, by omega, by omega, Or.inr ⟨huvw.2.2.1, huvw.2.1, rfl,
        fun m hm h1 h2 ↦ ?_⟩⟩
      rw [huvw.2.2.2.2.2.2.2.2.2.2] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have hmu : m = u := by tauto
      rw [hmu]; exact hcyc_pos.1
    · rw [hf3]; dsimp only
      refine ⟨hwu_ne.symm, by omega, by omega, Or.inr ⟨huvw.1, huvw.2.2.1, rfl,
        fun m hm h1 h2 ↦ ?_⟩⟩
      rw [huvw.2.2.2.2.2.2.2.2.2.2] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have hmv : m = v := by tauto
      rw [hmv]; exact hcyc_pos.2
  · intro f₁ hlt₁ f₂ hlt₂ _ _ hne hcyc
    have h1 : f₁ < 4 := by omega
    have h2 : f₂ < 4 := by omega
    rcases (show f₁ = 0 ∨ f₁ = 1 ∨ f₁ = 2 ∨ f₁ = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show f₂ = 0 ∨ f₂ = 1 ∨ f₂ = 2 ∨ f₂ = 3 by omega) with rfl | rfl | rfl | rfl <;>
    try (exact hne rfl)
    all_goals
      simp only [hf0, hf1, hf2, hf3, triCycEq_iff, Prod.mk.injEq] at hcyc
      rcases hcyc with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ <;> omega
  · intro f hf _ e he
    have hf4 : f < 4 := by omega
    rcases (show f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;>
    exact ⟨by rw [hfsz]; dsimp only [st]; decide, rfl, by dsimp only [st]; decide, rfl, rfl⟩
  · intro x hx
    rw [huvw.2.2.2.2.2.2.2.2.2.2] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have hsz : ∀ (arr : Array (ℕ × ℕ)) (i : ℕ) (val : ℕ × ℕ),
        (arr.set! i val).size = arr.size := fun arr i val ↦ Array.size_setIfInBounds
    have hget_eq : ∀ (arr : Array (ℕ × ℕ)) (i : ℕ) (val : ℕ × ℕ), i < arr.size →
        (arr.set! i val)[i]! = val := fun arr i val hi ↦ by
      rw [getElem!_pos _ i (by rw [hsz]; exact hi)]
      exact Array.getElem_setIfInBounds_self (by rw [Array.size_setIfInBounds]; exact hi)
    have hget_ne : ∀ (arr : Array (ℕ × ℕ)) (i j : ℕ) (val : ℕ × ℕ), j < arr.size → i ≠ j →
        (arr.set! i val)[j]! = arr[j]! := fun arr i j val hj hne ↦ by
      rw [getElem!_pos _ j (by rw [hsz]; exact hj), getElem!_pos _ j hj]
      exact Array.getElem_setIfInBounds_ne hj hne
    rcases hx with rfl | rfl | rfl
    · have hvf : st.vertFace[u]! = (0, 0) := by
        dsimp only [st]
        rw [hget_ne _ w u _ (by simpa using hu_lt) hwu_ne,
          hget_ne _ v u _ (by simpa using hu_lt) huv_ne.symm,
          hget_eq _ u _ (by simpa using hu_lt)]
      rw [hvf]; exact ⟨by rw [hfsz]; omega, rfl, by omega, rfl⟩
    · have hvf : st.vertFace[v]! = (0, 1) := by
        dsimp only [st]
        rw [hget_ne _ w v _ (by simpa using hv_lt) hvw_ne.symm,
          hget_eq _ v _ (by simpa using hv_lt)]
      rw [hvf]; exact ⟨by rw [hfsz]; omega, rfl, by omega, rfl⟩
    · have hvf : st.vertFace[w]! = (0, 2) := by
        dsimp only [st]
        rw [hget_eq _ w _ (by simpa using hw_lt)]
      rw [hvf]; exact ⟨by rw [hfsz]; omega, rfl, by omega, rfl⟩
  · intro f₁ hlt₁ _ f₂ hlt₂ _
    have h1 : f₁ < 4 := by omega
    have h2 : f₂ < 4 := by omega
    have hto0 : ∀ f < 4, Relation.ReflTransGen (TwinAdj st) f 0 := fun f hf ↦ by
      rcases (show f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 by omega) with rfl | rfl | rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨by omega, rfl, by omega, rfl, 0, by omega, rfl⟩
      · exact Relation.ReflTransGen.single ⟨by omega, rfl, by omega, rfl, 0, by omega, rfl⟩
      · exact Relation.ReflTransGen.single ⟨by omega, rfl, by omega, rfl, 0, by omega, rfl⟩
    have hfrom0 : ∀ f < 4, Relation.ReflTransGen (TwinAdj st) 0 f := fun f hf ↦ by
      rcases (show f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 by omega) with rfl | rfl | rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨by omega, rfl, by omega, rfl, 0, by omega, rfl⟩
      · exact Relation.ReflTransGen.single ⟨by omega, rfl, by omega, rfl, 1, by omega, rfl⟩
      · exact Relation.ReflTransGen.single ⟨by omega, rfl, by omega, rfl, 2, by omega, rfl⟩
    exact (hto0 f₁ h1).trans (hfrom0 f₂ h2)

/-- Extract all alive finite faces from a completed `SphereTri` in `st.faces.size` ticks. -/
def extractFinFacesM (k : ℕ) (st : SphereTri) : TimeM ℕ (Array (ℕ × ℕ × ℕ)) :=
  let rec loop : ℕ → Array (ℕ × ℕ × ℕ) → TimeM ℕ (Array (ℕ × ℕ × ℕ))
    | 0, acc => pure acc
    | n + 1, acc => do
      TimeM.tick 1
      let idx := st.faces.size - 1 - n
      let acc' :=
        if st.alive[idx]! && decide (st.faces[idx]!.2.2 < k) then acc.push st.faces[idx]! else acc
      loop n acc'
  loop st.faces.size #[]

private theorem extractFinFacesM_loop_spec (k : ℕ) (st : SphereTri) :
    ∀ n, n ≤ st.faces.size → ∀ (acc : Array (ℕ × ℕ × ℕ)),
      (extractFinFacesM.loop k st n acc).time = n ∧
      (extractFinFacesM.loop k st n acc).ret.toList =
        acc.toList ++
          (((List.range st.faces.size).drop (st.faces.size - n)).filter
            (fun f ↦ st.alive[f]! && decide (st.faces[f]!.2.2 < k))).map
            (fun f ↦ st.faces[f]!) := by
  intro n; induction n with
  | zero =>
    intro _ acc
    simp [extractFinFacesM.loop, TimeM.time_pure, TimeM.ret_pure, List.drop_of_length_le]
  | succ m ih =>
    intro hm acc
    set idx := st.faces.size - 1 - m
    set acc' :=
      if st.alive[idx]! && decide (st.faces[idx]!.2.2 < k) then acc.push st.faces[idx]! else acc
    have hrec := ih (by omega) acc'
    simp only [extractFinFacesM.loop, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
    have hdrop : (List.range st.faces.size).drop (st.faces.size - (m + 1)) =
        idx :: (List.range st.faces.size).drop (st.faces.size - m) := by
      have hlt : st.faces.size - (m + 1) < (List.range st.faces.size).length := by simp; omega
      rw [List.drop_eq_getElem_cons hlt]
      simp only [List.getElem_range]
      have h1 : st.faces.size - (m + 1) = idx := by omega
      have h2 : idx + 1 = st.faces.size - m := by omega
      rw [h1, h2]
    refine ⟨?_, ?_⟩
    · change 1 + (extractFinFacesM.loop k st m acc').time = m + 1
      rw [hrec.1]; omega
    change (extractFinFacesM.loop k st m acc').ret.toList = _
    rw [hrec.2, hdrop, List.filter_cons]
    by_cases hc : (st.alive[idx]! && decide (st.faces[idx]!.2.2 < k)) = true
    · simp only [acc', hc, ↓reduceIte, Array.toList_push, List.map_cons, List.append_assoc,
        List.singleton_append]
    · have hcf : (st.alive[idx]! && decide (st.faces[idx]!.2.2 < k)) = false :=
        Bool.eq_false_iff.mpr hc
      simp only [acc', hcf, Bool.false_eq_true, ↓reduceIte]

/-- **Bridge from `SphereTriValid` to `IsPerturbedLowerHull`**:
When `SphereTriValid R (Finset.range R.size) st` holds, `extractFinFacesM R.size st` runs in
`st.faces.size` ticks and produces an array `tris` satisfying `IsPerturbedLowerHull R tris`. -/
theorem extractFinFacesM_spec {R : Array Point2D} {st : SphereTri}
    (hV : SphereTriValid R (Finset.range R.size) st) :
    (extractFinFacesM R.size st).time = st.faces.size ∧
    IsPerturbedLowerHull R (extractFinFacesM R.size st).ret := by
  have hsp := extractFinFacesM_loop_spec R.size st st.faces.size le_rfl #[]
  simp only [Nat.sub_self, List.drop_zero, List.nil_append] at hsp
  set tris := (extractFinFacesM R.size st).ret
  set flist := (List.range st.faces.size).filter
    (fun f ↦ st.alive[f]! && decide (st.faces[f]!.2.2 < R.size))
  have htoList : tris.toList = flist.map (fun f ↦ st.faces[f]!) := hsp.2
  have hfl_nd : flist.Nodup := List.Nodup.filter _ List.nodup_range
  have hfl_mem : ∀ f, f ∈ flist ↔ f ∈ aliveFinFaceSet R.size st := fun f ↦ by
    simp [flist, aliveFinFaceSet_eq, aliveFaceSet_eq, Bool.and_eq_true, decide_eq_true_eq,
      and_assoc]
  have hfl_len : flist.length = (aliveFinFaceSet R.size st).card := by
    classical
    have hto : flist.toFinset = aliveFinFaceSet R.size st := by ext f; simp [hfl_mem]
    rw [← hto, List.toFinset_card_of_nodup hfl_nd]
  have hsz : tris.size = (aliveFinFaceSet R.size st).card := by
    rw [← Array.length_toList, htoList, List.length_map, hfl_len]
  have hsz_le : tris.size ≤ 2 * R.size := by
    rw [hsz]; simpa using sphereTriValid_fin_card_le hV
  have hk3 : 3 ≤ R.size := by have := hV.2.1; simpa using this
  refine ⟨hsp.1, hk3, hV.1, hsz_le, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    have hi' : i < flist.length := by rw [← List.length_map (f := fun f ↦ st.faces[f]!),
      ← htoList, Array.length_toList]; exact hi
    have hj' : j < flist.length := by rw [← List.length_map (f := fun f ↦ st.faces[f]!),
      ← htoList, Array.length_toList]; exact hj
    have hti : tris[i]! = st.faces[flist[i]]! := by
      rw [getElem!_pos tris i hi, ← Array.getElem_toList (h := hi)]
      have hget : tris.toList[i]'(by simpa using hi) =
          (flist.map (fun f ↦ st.faces[f]!))[i]'(by rw [← htoList]; simpa using hi) := by
        simp [htoList]
      rw [hget, List.getElem_map]
    have htj : tris[j]! = st.faces[flist[j]]! := by
      rw [getElem!_pos tris j hj, ← Array.getElem_toList (h := hj)]
      have hget : tris.toList[j]'(by simpa using hj) =
          (flist.map (fun f ↦ st.faces[f]!))[j]'(by rw [← htoList]; simpa using hj) := by
        simp [htoList]
      rw [hget, List.getElem_map]
    rw [hti, htj]
    have hm1 := (hfl_mem flist[i]).mp (List.getElem_mem hi')
    have hm2 := (hfl_mem flist[j]).mp (List.getElem_mem hj')
    have h1a := (Finset.mem_filter.mp hm1).1; have h2a := (Finset.mem_filter.mp hm2).1
    exact hV.2.2.2.2.2.2.2.1 flist[i] (Finset.mem_range.mp (Finset.mem_filter.mp h1a).1)
      flist[j] (Finset.mem_range.mp (Finset.mem_filter.mp h2a).1)
      (Finset.mem_filter.mp h1a).2 (Finset.mem_filter.mp h2a).2
      (fun h ↦ hij ((List.Nodup.getElem_inj_iff hfl_nd).mp h))
  · -- Every site `m < R.size` lies in some alive finite face!
    intro m hm
    have hmS : m ∈ Finset.range R.size := Finset.mem_range.mpr hm
    have hvf := hV.2.2.2.2.2.2.2.2.2.1 m hmS
    have hsp_vf := hV.2.2.2.2.2.2.1 _ hvf.1 hvf.2.1
    rcases hsp_vf.2.2.2 with hfin | hinf
    · refine ⟨st.faces[st.vertFace[m]!.1]!, ?_,
        (triHasVert_iff_exists_slot m _).mpr ⟨_, hvf.2.2.1, hvf.2.2.2⟩⟩
      rw [htoList, List.mem_map]
      exact ⟨st.vertFace[m]!.1, (hfl_mem _).mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvf.1, hvf.2.1⟩,
          Finset.mem_range.mp hfin.2.2.1⟩), rfl⟩
    · -- `vf` is infinite `(u, v, k)` with `m ∈ {u, v}`: its twin across edge `0 = (u, v)` MUST be
      -- a finite face containing both `u` and `v` (hence `m`)!
      have htw := hV.2.2.2.2.2.2.2.2.1 _ hvf.1 hvf.2.1 0 (by omega)
      set f' := (st.twins[3 * st.vertFace[m]!.1 + 0]!).1
      have hsp' := hV.2.2.2.2.2.2.1 f' htw.1 htw.2.1
      have hm_in_f' : triHasVert m st.faces[f']! := by
        have hmatch := htw.2.2.2.2
        have hm01 : m = st.faces[st.vertFace[m]!.1]!.1 ∨ m = st.faces[st.vertFace[m]!.1]!.2.1 := by
          have := hvf.2.2.2
          rcases (show st.vertFace[m]!.2 = 0 ∨ st.vertFace[m]!.2 = 1 ∨ st.vertFace[m]!.2 = 2 by
              have := hvf.2.2.1; omega) with h | h | h
          · rw [h] at this; exact Or.inl this.symm
          · rw [h] at this; exact Or.inr this.symm
          · rw [h] at this; simp only [triVert_eq, hinf.2.2.1] at this; omega
        rw [triEdge_eq_triVert _ htw.2.2.1] at hmatch
        have he0 : triEdge st.faces[st.vertFace[m]!.1]! 0 =
            (st.faces[st.vertFace[m]!.1]!.1, st.faces[st.vertFace[m]!.1]!.2.1) := rfl
        rw [he0, Prod.mk.injEq] at hmatch
        rcases hm01 with h1 | h2
        · exact (triHasVert_iff_exists_slot m _).mpr ⟨_, by omega, hmatch.2.trans h1.symm⟩
        · exact (triHasVert_iff_exists_slot m _).mpr ⟨_, htw.2.2.1, hmatch.1.trans h2.symm⟩
      rcases hsp'.2.2.2 with hfin' | hinf'
      · refine ⟨st.faces[f']!, ?_, hm_in_f'⟩
        rw [htoList, List.mem_map]
        exact ⟨f', (hfl_mem _).mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htw.1, htw.2.1⟩,
            Finset.mem_range.mp hfin'.2.2.1⟩), rfl⟩
      · exfalso
        obtain ⟨ε₁, _, _, _, _, _, h2D, _⟩ := exists_eps_realizing_lex R
          (fun i j hi hj hne ↦ maximalChain_x_inj hV.1 hi hj hne) one_pos
        have hmatch := htw.2.2.2.2
        have he0 : triEdge st.faces[st.vertFace[m]!.1]! 0 =
            (st.faces[st.vertFace[m]!.1]!.1, st.faces[st.vertFace[m]!.1]!.2.1) := rfl
        rw [he0, triEdge_eq_triVert _ htw.2.2.1, Prod.mk.injEq] at hmatch
        change triVert st.faces[f']! (st.twins[3 * st.vertFace[m]!.1 + 0]!).2 =
            st.faces[st.vertFace[m]!.1]!.2.1 ∧
          triVert st.faces[f']! (((st.twins[3 * st.vertFace[m]!.1 + 0]!).2 + 1) % 3) =
            st.faces[st.vertFace[m]!.1]!.1 at hmatch
        have he'0 : (st.twins[3 * st.vertFace[m]!.1 + 0]!).2 = 0 := by
          rcases (show (st.twins[3 * st.vertFace[m]!.1 + 0]!).2 = 0 ∨
              (st.twins[3 * st.vertFace[m]!.1 + 0]!).2 = 1 ∨
              (st.twins[3 * st.vertFace[m]!.1 + 0]!).2 = 2 by have := htw.2.2.1; omega) with
            hh | hh | hh
          · exact hh
          · rw [hh] at hmatch; simp only [triVert_eq, hinf'.2.2.1] at hmatch
            have := Finset.mem_range.mp hinf.1; omega
          · rw [hh] at hmatch; simp only [triVert_eq, hinf'.2.2.1] at hmatch
            have := Finset.mem_range.mp hinf.2.1; omega
        rw [he'0] at hmatch; simp only [triVert_eq] at hmatch
        obtain ⟨q, hqS, hq_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := {st.faces[st.vertFace[m]!.1]!.1, st.faces[st.vertFace[m]!.1]!.2.1})
          (t := Finset.range R.size)
          (lt_of_le_of_lt Finset.card_le_two (by rw [Finset.card_range]; omega))
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq_not
        have hp0 := (h2D _ _ _ (Finset.mem_range.mp hinf.2.1) (Finset.mem_range.mp hinf.1)
          (Finset.mem_range.mp hqS) hsp_vf.1.symm (Ne.symm hq_not.1) hq_not.2).2.mpr
          (hinf.2.2.2 q hqS hq_not.1 hq_not.2)
        have hp1 := (h2D _ _ _ (Finset.mem_range.mp hinf'.2.1) (Finset.mem_range.mp hinf'.1)
          (Finset.mem_range.mp hqS) hsp'.1.symm
          (by rw [hmatch.1]; exact Ne.symm hq_not.2) (by rw [hmatch.2]; exact hq_not.1)).2.mpr
          (hinf'.2.2.2 q hqS (by rw [hmatch.1]; exact hq_not.2) (by rw [hmatch.2]; exact hq_not.1))
        rw [hmatch.1, hmatch.2] at hp1
        have : cross2D (dual2DEps ε₁ R[st.faces[st.vertFace[m]!.1]!.2.1]!)
            (dual2DEps ε₁ R[st.faces[st.vertFace[m]!.1]!.1]!) (dual2DEps ε₁ R[q]!) =
            -cross2D (dual2DEps ε₁ R[st.faces[st.vertFace[m]!.1]!.1]!)
            (dual2DEps ε₁ R[st.faces[st.vertFace[m]!.1]!.2.1]!) (dual2DEps ε₁ R[q]!) := by
          simp only [cross2D_eq]; ring
        linarith
  · intro t ht
    rw [htoList, List.mem_map] at ht
    obtain ⟨f, hf, rfl⟩ := ht
    have hfm := (hfl_mem f).mp hf
    have hfa := (Finset.mem_filter.mp hfm).1
    have hsp := hV.2.2.2.2.2.2.1 f (Finset.mem_range.mp (Finset.mem_filter.mp hfa).1)
      (Finset.mem_filter.mp hfa).2
    rcases hsp.2.2.2 with hfin | hinf
    · exact ⟨Finset.mem_range.mp hfin.1, Finset.mem_range.mp hfin.2.1,
        Finset.mem_range.mp hfin.2.2.1, hsp.1, hsp.2.1, hsp.2.2.1, hfin.2.2.2.1,
        fun m hm h1 h2 h3 ↦ hfin.2.2.2.2 m (Finset.mem_range.mpr hm) h1 h2 h3⟩
    · have := (Finset.mem_filter.mp hfm).2; omega
  · intro t ht u v w hor
    rw [htoList, List.mem_map] at ht
    obtain ⟨f, hf, rfl⟩ := ht
    have hfm := (hfl_mem f).mp hf
    have hfa := (Finset.mem_filter.mp hfm).1
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hfa).1
    have hal := (Finset.mem_filter.mp hfa).2
    have he_ex : ∃ e < 3, triEdge st.faces[f]! e = (u, v) := by
      rcases hor with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
    obtain ⟨e, he, hte⟩ := he_ex
    have htw := hV.2.2.2.2.2.2.2.2.1 f hlt hal e he
    set f' := (st.twins[3 * f + e]!).1
    set e' := (st.twins[3 * f + e]!).2
    have hsp' := hV.2.2.2.2.2.2.1 f' htw.1 htw.2.1
    have hmatch : triEdge st.faces[f']! e' = (v, u) := by
      have h := htw.2.2.2.2; rw [hte] at h; exact h
    rcases hsp'.2.2.2 with hfin' | hinf'
    · left
      have hf'_mem : st.faces[f']! ∈ tris.toList := by
        rw [htoList, List.mem_map]
        exact ⟨f', (hfl_mem _).mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htw.1, htw.2.1⟩,
            Finset.mem_range.mp hfin'.2.2.1⟩), rfl⟩
      rcases (show e' = 0 ∨ e' = 1 ∨ e' = 2 by have := htw.2.2.1; omega) with hh | hh | hh
      · rw [hh] at hmatch; simp only [triEdge_eq, Prod.mk.injEq] at hmatch
        exact ⟨st.faces[f']!, hf'_mem, st.faces[f']!.2.2,
          Or.inl (Prod.ext hmatch.1 (Prod.ext hmatch.2 rfl))⟩
      · rw [hh] at hmatch; simp only [triEdge_eq, Prod.mk.injEq] at hmatch
        exact ⟨st.faces[f']!, hf'_mem, st.faces[f']!.1,
          Or.inr (Or.inr (Prod.ext rfl (Prod.ext hmatch.1 hmatch.2)))⟩
      · rw [hh] at hmatch; simp only [triEdge_eq, Prod.mk.injEq] at hmatch
        exact ⟨st.faces[f']!, hf'_mem, st.faces[f']!.2.1,
          Or.inr (Or.inl (Prod.ext hmatch.2 (Prod.ext rfl hmatch.1)))⟩
    · right
      have hsp_f := hV.2.2.2.2.2.2.1 f hlt hal
      have huv_lt : u < R.size ∧ v < R.size := by
        rcases hsp_f.2.2.2 with hfin | hinf
        · rcases hor with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact ⟨Finset.mem_range.mp hfin.1, Finset.mem_range.mp hfin.2.1⟩
          · exact ⟨Finset.mem_range.mp hfin.2.1, Finset.mem_range.mp hfin.2.2.1⟩
          · exact ⟨Finset.mem_range.mp hfin.2.2.1, Finset.mem_range.mp hfin.1⟩
        · have := (Finset.mem_filter.mp hfm).2; omega
      have he'0 : e' = 0 := by
        rcases (show e' = 0 ∨ e' = 1 ∨ e' = 2 by have := htw.2.2.1; omega) with hh | hh | hh
        · exact hh
        · rw [hh] at hmatch; simp only [triEdge_eq, hinf'.2.2.1, Prod.mk.injEq] at hmatch; omega
        · rw [hh] at hmatch; simp only [triEdge_eq, hinf'.2.2.1, Prod.mk.injEq] at hmatch; omega
      rw [he'0] at hmatch; simp only [triEdge_eq, Prod.mk.injEq] at hmatch
      intro m hm hmu hmv
      have := hinf'.2.2.2 m (Finset.mem_range.mpr hm) (by rw [hmatch.1]; exact hmv)
        (by rw [hmatch.2]; exact hmu)
      rwa [hmatch.1, hmatch.2] at this

/-- The initial 4-face tetrahedron produced by `initSphereTriM` has exactly `4` faces. -/
theorem initSphereTriM_faces_size (R : Array Point2D) (a b c : ℕ) :
    (initSphereTriM R a b c).ret.faces.size = 4 := by
  simp only [initSphereTriM, TimeM.ret_bind, TimeM.ret_pure]
  split_ifs <;> rfl

end

end Papers.arxiv_2007_08123
