module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.MaxHullDCPhaseLR
public import Cslib.Algorithms.Lean.TimeM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Bridge Transition Phase & 4-Point Non-Collinearity for Chan (2003)

Proves `four_collinear_at_time_false`, `batch_preserves_collinear_adj`, and `mergePhaseBr_run`
(Phase 3 of each macro-step in Chan's kinetic movie merge).

## Main results
* `four_collinear_at_time_false`
* `batch_preserves_collinear_adj`
* `mergePhaseBr_run`
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 5: 4-point non-collinearity & Phase 3 (bridge transition) -/

/-- If `a, b, c` are distinct indices collinear at `tstar` and `u, v` are distinct indices with
`{a, b, c} ∩ {u, v}` having size `2` and `x ∈ {a, b, c} \ {u, v}` and `y ∈ {u, v} \ {a, b, c}`
also collinear (`cross2D (P* u) (P* v) (P* w) = 0` for `w ∈ {a, b, c}`), then all 4 points are
collinear at `tstar`, contradicting `h3D`! -/
theorem four_collinear_at_time_false {ε₁ ε₂ : ℝ} {R : Array Point2D} {tstar : ℝ}
    (hchain : IsMaximalChain R.toList)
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
    {p q r s : ℕ} (hp : p < R.size) (hq : q < R.size) (hr : r < R.size) (hs : s < R.size)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (h1 : cross2D (projT ε₁ ε₂ R[p]! tstar) (projT ε₁ ε₂ R[q]! tstar)
      (projT ε₁ ε₂ R[r]! tstar) = 0)
    (h2 : cross2D (projT ε₁ ε₂ R[p]! tstar) (projT ε₁ ε₂ R[q]! tstar)
      (projT ε₁ ε₂ R[s]! tstar) = 0) : False := by
  have hD := (h2D p q r hp hq hr hpq hqr hpr.symm).1
  have ht : time3 ε₁ ε₂ R[p]! R[q]! R[r]! = tstar := by
    rw [cross2D_projT] at h1; rw [time3_eq, div_eq_iff hD]; linarith
  have hbr := cross2D_projT_at_time3 (ε₂ := ε₂) hD R[s]!
  rw [ht] at hbr
  change cross2D _ _ _ * cross2D (projT ε₁ ε₂ R[p]! tstar) (projT ε₁ ε₂ R[q]! tstar)
    (projT ε₁ ε₂ R[s]! tstar) = _ at hbr
  rw [h2, mul_zero] at hbr
  have hxpq : R[q]!.1 - R[p]!.1 ≠ 0 :=
    sub_ne_zero.mpr (fun heq ↦ maximalChain_x_inj hchain hq hp hpq.symm heq)
  have hdet := (h3D p q r s hp hq hr hs hpq hpr hps hqr hqs hrs).1
  exact mul_ne_zero hxpq hdet hbr.symm

/-- Any batch of events at `tstar` on `H` preserves an adjacent pair `(H[j], H[j + 1])` whose
endpoints are both collinear with a third point `v ∉ S` at `tstar`! -/
theorem batch_preserves_collinear_adj {ε₁ ε₂ : ℝ} {R : Array Point2D} {S : Finset ℕ} {tstar : ℝ}
    (hchain : IsMaximalChain R.toList) (hS_lt : ∀ m ∈ S, m < R.size)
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
    {x y z : ℕ} (hxS : x ∈ S) (hyS : y ∈ S) (hxy : x < y) (hz : z < R.size) (hzS : z ∉ S)
    (hcol : cross2D (projT ε₁ ε₂ R[x]! tstar) (projT ε₁ ε₂ R[y]! tstar)
      (projT ε₁ ε₂ R[z]! tstar) = 0) :
    ∀ (batch : List HullMovieEvent) (H : List ℕ),
      H.Pairwise (· < ·) →
      (∀ ev ∈ batch, ValidLowerHullFaceOn R S ev.a ev.b ev.c ∧
        time3 ε₁ ε₂ R[ev.a]! R[ev.b]! R[ev.c]! = tstar ∧ EventConsec H ev) →
      batch.Pairwise (fun e₁ e₂ ↦ e₁.c ≤ e₂.a ∨ e₂.c ≤ e₁.a) →
      (∃ j, ∃ _hj : j + 1 < H.length, H[j] = x ∧ H[j + 1] = y) →
      ∃ j', ∃ _hj' : j' + 1 < (batch.foldl applyEventToList H).length,
        (batch.foldl applyEventToList H)[j'] = x ∧
        (batch.foldl applyEventToList H)[j' + 1] = y := by
  intro batch; induction batch with
  | nil => intro H _ _ _ hex; exact hex
  | cons ev bs ih =>
    intro H hpw hbatch hdisj ⟨j, hj, hxj, hyj⟩
    have hpc := List.pairwise_cons.mp hdisj
    obtain ⟨hv_ev, ht_ev, hcon_ev⟩ := hbatch ev List.mem_cons_self
    have hab : ev.a < ev.b := hv_ev.2.2.2.1; have hbc : ev.b < ev.c := hv_ev.2.2.2.2.1
    have ha_lt := hS_lt ev.a hv_ev.1; have hb_lt := hS_lt ev.b hv_ev.2.1
    have hc_lt := hS_lt ev.c hv_ev.2.2.1
    have hcol_ev : cross2D (projT ε₁ ε₂ R[ev.a]! tstar) (projT ε₁ ε₂ R[ev.b]! tstar)
        (projT ε₁ ε₂ R[ev.c]! tstar) = 0 := by
      rw [← ht_ev]; exact cross2D_projT_self_at_time3
        (h2D ev.a ev.b ev.c ha_lt hb_lt hc_lt (by omega) (by omega) (by omega)).1
    have hno_del : ev.isDel = true → ev.b ≠ H[j] ∧ ev.b ≠ H[j + 1] := by
      intro hd
      obtain ⟨k, hk, ha, hb, hc⟩ := (by simpa [eventConsec_iff, hd] using hcon_ev :
        ∃ k, ∃ _ : k + 2 < H.length, H[k] = ev.a ∧ H[k + 1] = ev.b ∧ H[k + 2] = ev.c)
      constructor
      · intro heq
        have hk1 : k + 1 = j := (List.Nodup.getElem_inj_iff (hpw.imp (fun h ↦ ne_of_lt h))).mp
          (hb.trans heq)
        have hcy : ev.c = y := by rw [← hc, ← hyj]; congr 1; omega
        have hbx : ev.b = x := heq.trans hxj
        have hcol_a : cross2D (projT ε₁ ε₂ R[x]! tstar) (projT ε₁ ε₂ R[y]! tstar)
            (projT ε₁ ε₂ R[ev.a]! tstar) = 0 := by
          rw [← hbx, ← hcy]
          have : cross2D (projT ε₁ ε₂ R[ev.b]! tstar) (projT ε₁ ε₂ R[ev.c]! tstar)
              (projT ε₁ ε₂ R[ev.a]! tstar) = cross2D (projT ε₁ ε₂ R[ev.a]! tstar)
              (projT ε₁ ε₂ R[ev.b]! tstar) (projT ε₁ ε₂ R[ev.c]! tstar) := by
            simp only [cross2D_eq]; ring
          rw [this, hcol_ev]
        exact four_collinear_at_time_false hchain h2D h3D (hS_lt x hxS) (hS_lt y hyS) ha_lt hz
          (by omega) (by omega) (fun h ↦ hzS (h ▸ hxS)) (by omega) (fun h ↦ hzS (h ▸ hyS))
          (fun h ↦ hzS (h ▸ hv_ev.1)) hcol_a hcol
      · intro heq
        have hk1 : k + 1 = j + 1 := (List.Nodup.getElem_inj_iff (hpw.imp (fun h ↦ ne_of_lt h))).mp
          (hb.trans heq)
        have hax : ev.a = x := by rw [← ha, ← hxj]; congr 1; omega
        have hby : ev.b = y := heq.trans hyj
        have hcol_c : cross2D (projT ε₁ ε₂ R[x]! tstar) (projT ε₁ ε₂ R[y]! tstar)
            (projT ε₁ ε₂ R[ev.c]! tstar) = 0 := by rw [← hax, ← hby]; exact hcol_ev
        exact four_collinear_at_time_false hchain h2D h3D (hS_lt x hxS) (hS_lt y hyS) hc_lt hz
          (by omega) (by omega) (fun h ↦ hzS (h ▸ hxS)) (by omega) (fun h ↦ hzS (h ▸ hyS))
          (fun h ↦ hzS (h ▸ hv_ev.2.2.1)) hcol_c hcol
    have hno_ins : ev.isDel = false → ¬(ev.a = H[j] ∧ ev.c = H[j + 1]) := by
      intro hd ⟨h1, h2⟩
      have hax : ev.a = x := h1.trans hxj
      have hcy : ev.c = y := h2.trans hyj
      have hcol_b : cross2D (projT ε₁ ε₂ R[x]! tstar) (projT ε₁ ε₂ R[y]! tstar)
          (projT ε₁ ε₂ R[ev.b]! tstar) = 0 := by
        rw [← hax, ← hcy]
        have : cross2D (projT ε₁ ε₂ R[ev.a]! tstar) (projT ε₁ ε₂ R[ev.c]! tstar)
            (projT ε₁ ε₂ R[ev.b]! tstar) = -cross2D (projT ε₁ ε₂ R[ev.a]! tstar)
            (projT ε₁ ε₂ R[ev.b]! tstar) (projT ε₁ ε₂ R[ev.c]! tstar) := by
          simp only [cross2D_eq]; ring
        rw [this, hcol_ev, neg_zero]
      exact four_collinear_at_time_false hchain h2D h3D (hS_lt x hxS) (hS_lt y hyS) hb_lt hz
        (by omega) (by omega) (fun h ↦ hzS (h ▸ hxS)) (by omega) (fun h ↦ hzS (h ▸ hyS))
        (fun h ↦ hzS (h ▸ hv_ev.2.1)) hcol_b hcol
    obtain ⟨j', hj', hxj', hyj'⟩ := applyEvent_preserves_adj hpw hcon_ev hj hno_del hno_ins
    have hpw1 : (applyEventToList H ev).Pairwise (· < ·) := by
      cases hd : ev.isDel <;> simp only [eventConsec_iff, hd, ↓reduceIte,
        Bool.false_eq_true] at hcon_ev
      · obtain ⟨k, hk, ha, hc⟩ := hcon_ev
        have hH' : applyEventToList H ev = H.take (k + 1) ++ ev.b :: H.drop (k + 1) := by
          simp only [applyEventToList_eq, hd, Bool.false_eq_true, ↓reduceIte, ← ha]
          exact insertAfter_at_idx hpw (by omega) ev.b
        rw [hH', List.pairwise_append, List.pairwise_cons]
        have hinc := List.pairwise_iff_getElem.mp hpw
        refine ⟨hpw.take, ⟨fun w hw ↦ ?_, hpw.drop⟩, fun a ha' w hw ↦ ?_⟩
        · obtain ⟨iw, hiw, rfl⟩ := List.mem_iff_getElem.mp hw
          rw [List.getElem_drop]
          have hge : ev.c ≤ H[k + 1 + iw]'(by rw [List.length_drop] at hiw; omega) := by
            rcases Nat.eq_zero_or_pos iw with rfl | hpos
            · have h0 : H[k + 1 + 0]'(by rw [List.length_drop] at hiw; omega) = H[k + 1]'hk := by
                congr 1
              rw [h0, hc]
            · have hlt' : H[k + 1]'hk < H[k + 1 + iw]'(by rw [List.length_drop] at hiw; omega) :=
                hinc (k + 1) (k + 1 + iw) hk (by rw [List.length_drop] at hiw; omega) (by omega)
              rw [hc] at hlt'; exact hlt'.le
          omega
        · obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp ha'
          have hia' : ia < k + 1 := by rw [List.length_take_of_le (by omega)] at hia; exact hia
          rw [List.getElem_take]
          have hle : H[ia]'(by omega) ≤ ev.a := by
            rcases eq_or_lt_of_le (show ia ≤ k by omega) with rfl | hlt
            · rw [ha]
            · have hlt' : H[ia]'(by omega) < H[k]'(by omega) :=
                hinc ia k (by omega) (by omega) hlt
              rw [ha] at hlt'; exact hlt'.le
          rcases List.mem_cons.mp hw with rfl | hw'
          · omega
          · obtain ⟨iw, hiw, rfl⟩ := List.mem_iff_getElem.mp hw'
            rw [List.getElem_drop]; exact hinc ia (k + 1 + iw) (by omega)
              (by rw [List.length_drop] at hiw; omega) (by omega)
      · simp only [applyEventToList_eq, hd, ↓reduceIte]; exact hpw.sublist (List.erase_sublist ..)
    exact ih (applyEventToList H ev) hpw1
      (fun e he ↦ by
        obtain ⟨hve, hte, hce⟩ := hbatch e (List.mem_cons_of_mem _ he)
        exact ⟨hve, hte, eventConsec_of_apply_disjoint hpw hcon_ev hce (hpc.1 e he)⟩)
      hpc.2 ⟨j', hj', hxj'.trans hxj, hyj'.trans hyj⟩

/-- **Post-Step Bridge Validity (`activeBridgeAt_after_step`)**:
At time `tstar`, suppose `(u, v)` weakly supports all of `L ∪ S_R`, and we step to a new pair
`(u', v')` on post-event hulls `(H_L⁺, H_R⁺)` where either:
- no bridge event happened (`u' = u, v' = v`, and every `m ∈ (L ∪ S_R) \ {u, v}` has
  `0 < cross2D (P* u) (P* v) (P* m)` strictly at `tstar`), OR
- one of `br1..br4` fired on `{u, v, w}` at `tstar` (so `{u', v'} ⊂ {u, v, w}`, and at `tstar + δ`
  the replaced vertex `w_old ∈ {u, v, w} \ {u', v'}` moves strictly to the valid side!).
Then for any sufficiently small `δ > 0`, `ActiveBridgeAt ε₁ ε₂ R H_L⁺ H_R⁺ iu' iv' (tstar + δ)`
holds! -/
theorem activeBridgeAt_of_strict_or_single_collinear {ε₁ ε₂ : ℝ} {R : Array Point2D}
    {L S_R : Finset ℕ} {H_L H_R : List ℕ} {iu iv : ℕ} {tstar δ : ℝ}
    (hL_lt : ∀ m ∈ L, m < R.size) (hR_lt : ∀ m ∈ S_R, m < R.size)
    (hsep : ∀ a ∈ L, ∀ b ∈ S_R, a < b)
    (h2D : ∀ i j l, i < R.size → j < R.size → l < R.size → i ≠ j → j ≠ l → l ≠ i →
      cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ≠ 0 ∧
      (0 < cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ↔
        lexPos2 (cross2DMax R[i]! R[j]! R[l]!)))
    (hL_pw : H_L.Pairwise (· < ·)) (hR_pw : H_R.Pairwise (· < ·))
    (hL_sub : ∀ x ∈ H_L, x ∈ L) (hR_sub : ∀ x ∈ H_R, x ∈ S_R)
    (hiu : iu < H_L.length) (hiv : iv < H_R.length) (hδ : 0 < δ)
    (hgap : ∀ i < R.size, ∀ j < R.size, ∀ k < R.size, i < j → j < k →
      time3 ε₁ ε₂ R[i]! R[j]! R[k]! ≠ tstar →
      δ < |time3 ε₁ ε₂ R[i]! R[j]! R[k]! - tstar|)
    (hge : ∀ m ∈ L ∪ S_R, 0 ≤ cross2D (projT ε₁ ε₂ R[H_L[iu]]! tstar)
      (projT ε₁ ε₂ R[H_R[iv]]! tstar) (projT ε₁ ε₂ R[m]! tstar))
    (hcol_case : ∀ m ∈ L ∪ S_R, m ≠ H_L[iu] → m ≠ H_R[iv] →
      cross2D (projT ε₁ ε₂ R[H_L[iu]]! tstar) (projT ε₁ ε₂ R[H_R[iv]]! tstar)
        (projT ε₁ ε₂ R[m]! tstar) = 0 →
      0 < cross2D (projT ε₁ ε₂ R[H_L[iu]]! (tstar + δ))
        (projT ε₁ ε₂ R[H_R[iv]]! (tstar + δ)) (projT ε₁ ε₂ R[m]! (tstar + δ))) :
    ActiveBridgeAt ε₁ ε₂ R H_L H_R iu iv (tstar + δ) := by
  set u := H_L[iu]; set v := H_R[iv]
  have huL := hL_sub u (List.getElem_mem hiu); have hvR := hR_sub v (List.getElem_mem hiv)
  have hu_lt := hL_lt u huL; have hv_lt := hR_lt v hvR
  have huv := hsep u huL v hvR
  have hU_lt : ∀ m ∈ L ∪ S_R, m < R.size := fun m hm ↦
    (Finset.mem_union.mp hm).elim (hL_lt m) (hR_lt m)
  -- For ANY `m ∈ (L ∪ S_R) \ {u, v}`, `0 < cross2D (P_{t*+δ} u) (P_{t*+δ} v) (P_{t*+δ} m)`!
  have hall : ∀ m ∈ L ∪ S_R, m ≠ u → m ≠ v →
      0 < cross2D (projT ε₁ ε₂ R[u]! (tstar + δ)) (projT ε₁ ε₂ R[v]! (tstar + δ))
        (projT ε₁ ε₂ R[m]! (tstar + δ)) := by
    intro m hm hmu hmv
    have hm_lt := hU_lt m hm
    by_cases h0 : cross2D (projT ε₁ ε₂ R[u]! tstar) (projT ε₁ ε₂ R[v]! tstar)
        (projT ε₁ ε₂ R[m]! tstar) = 0
    · exact hcol_case m hm hmu hmv h0
    · have hpos0 : 0 < cross2D (projT ε₁ ε₂ R[u]! tstar) (projT ε₁ ε₂ R[v]! tstar)
          (projT ε₁ ε₂ R[m]! tstar) := lt_of_le_of_ne (hge m hm) (Ne.symm h0)
      have hDm := (h2D u v m hu_lt hv_lt hm_lt huv.ne hmv.symm hmu).1
      have hne_t : time3 ε₁ ε₂ R[u]! R[v]! R[m]! ≠ tstar := by
        intro heq; rw [← heq] at h0; exact h0 (cross2D_projT_self_at_time3 hDm)
      -- Sort `{u, v, m}` into `a < b < c` to apply `hgap`:
      have hgap_m : δ < |time3 ε₁ ε₂ R[u]! R[v]! R[m]! - tstar| := by
        rcases lt_or_gt_of_ne hmu with hmu' | hmu'
        · rw [(time3_perm_eq ε₁ ε₂ R[m]! R[u]! R[v]!).2.2.1] at hne_t ⊢
          exact hgap m hm_lt u hu_lt v hv_lt hmu' huv hne_t
        · rcases lt_or_gt_of_ne hmv with hmv' | hmv'
          · rw [(time3_perm_eq ε₁ ε₂ R[u]! R[m]! R[v]!).1] at hne_t ⊢
            exact hgap u hu_lt m hm_lt v hv_lt hmu' hmv' hne_t
          · exact hgap u hu_lt v hv_lt m hm_lt huv hmv' hne_t
      have hcr_t0 : cross2D (projT ε₁ ε₂ R[u]! tstar) (projT ε₁ ε₂ R[v]! tstar)
          (projT ε₁ ε₂ R[m]! tstar) =
          (time3 ε₁ ε₂ R[u]! R[v]! R[m]! - tstar) *
            cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[v]!) (dual2DEps ε₁ R[m]!) := by
        rw [cross2D_projT, time3_eq]; field_simp [hDm]
      have hcr_td : cross2D (projT ε₁ ε₂ R[u]! (tstar + δ)) (projT ε₁ ε₂ R[v]! (tstar + δ))
          (projT ε₁ ε₂ R[m]! (tstar + δ)) =
          (time3 ε₁ ε₂ R[u]! R[v]! R[m]! - (tstar + δ)) *
            cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[v]!) (dual2DEps ε₁ R[m]!) := by
        rw [cross2D_projT, time3_eq]; field_simp [hDm]
      rw [hcr_t0] at hpos0; rw [hcr_td]
      rcases lt_or_gt_of_ne hDm with hDneg | hDpos
      · have ht_lt : time3 ε₁ ε₂ R[u]! R[v]! R[m]! - tstar < 0 := by nlinarith
        exact mul_pos_of_neg_of_neg (by linarith) hDneg
      · have ht_gt : 0 < time3 ε₁ ε₂ R[u]! R[v]! R[m]! - tstar := by nlinarith
        rw [abs_of_pos ht_gt] at hgap_m
        exact mul_pos (by linarith) hDpos
  refine ⟨hiu, hiv, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hlt := List.pairwise_iff_getElem.mp hL_pw (iu - 1) iu (by omega) hiu (by omega)
    have hmL := hL_sub _ (List.getElem_mem (show iu - 1 < H_L.length by omega))
    have h := hall _ (Finset.mem_union_left _ hmL) (by omega) (hsep _ hmL v hvR).ne
    have hcyc : cross2D (projT ε₁ ε₂ R[H_L[iu - 1]]! (tstar + δ)) (projT ε₁ ε₂ R[u]! (tstar + δ))
        (projT ε₁ ε₂ R[v]! (tstar + δ)) =
        cross2D (projT ε₁ ε₂ R[u]! (tstar + δ)) (projT ε₁ ε₂ R[v]! (tstar + δ))
          (projT ε₁ ε₂ R[H_L[iu - 1]]! (tstar + δ)) := by simp only [cross2D_eq]; ring
    linarith
  · intro h1
    have hlt := List.pairwise_iff_getElem.mp hL_pw iu (iu + 1) hiu h1 (by omega)
    have hmL := hL_sub _ (List.getElem_mem h1)
    have h := hall _ (Finset.mem_union_left _ hmL) (by omega) (hsep _ hmL v hvR).ne
    have hanti : cross2D (projT ε₁ ε₂ R[u]! (tstar + δ)) (projT ε₁ ε₂ R[H_L[iu + 1]]! (tstar + δ))
        (projT ε₁ ε₂ R[v]! (tstar + δ)) =
        -cross2D (projT ε₁ ε₂ R[u]! (tstar + δ)) (projT ε₁ ε₂ R[v]! (tstar + δ))
          (projT ε₁ ε₂ R[H_L[iu + 1]]! (tstar + δ)) := by simp only [cross2D_eq]; ring
    linarith
  · intro h0
    have hlt := List.pairwise_iff_getElem.mp hR_pw (iv - 1) iv (by omega) hiv (by omega)
    have hmR := hR_sub _ (List.getElem_mem (show iv - 1 < H_R.length by omega))
    have h := hall _ (Finset.mem_union_right _ hmR) (hsep u huL _ hmR).ne' (by omega)
    have hanti : cross2D (projT ε₁ ε₂ R[u]! (tstar + δ)) (projT ε₁ ε₂ R[H_R[iv - 1]]! (tstar + δ))
        (projT ε₁ ε₂ R[v]! (tstar + δ)) =
        -cross2D (projT ε₁ ε₂ R[u]! (tstar + δ)) (projT ε₁ ε₂ R[v]! (tstar + δ))
          (projT ε₁ ε₂ R[H_R[iv - 1]]! (tstar + δ)) := by simp only [cross2D_eq]; ring
    linarith
  · intro h1
    have hlt := List.pairwise_iff_getElem.mp hR_pw iv (iv + 1) hiv h1 (by omega)
    have hmR := hR_sub _ (List.getElem_mem h1)
    exact hall _ (Finset.mem_union_right _ hmR) (hsep u huL _ hmR).ne' (by omega)


/-- **Phase 3 (`mergePhaseBr_run`)**: After `batchL` and `batchR` finish at time `tstar` (so `mL'`
and `mR'` both have heads with `time3 > tstar`), executing `0` or `1` bridge step of
`mergeMoviesLoopM` produces a bridge `(H_L⁺[iu'], H_R⁺[iv'])` that is `ActiveBridgeAt` at
`tstar + δ`, with `0` or `1` valid emitted bridge event `ev_br` satisfying `ev_br.a < mid ≤
ev_br.c`! -/
theorem mergePhaseBr_run {ε₁ ε₂ : ℝ} {R : Array Point2D}
    {lo mid hi : ℕ} {L S_R : Finset ℕ} {tstar δ : ℝ}
    (hchain : IsMaximalChain R.toList) (hhi : hi ≤ R.size)
    (hL_lt : ∀ m ∈ L, m < R.size) (hR_lt : ∀ m ∈ S_R, m < R.size)
    (hL_bd : ∀ m ∈ L, lo ≤ m ∧ m < mid) (hR_bd : ∀ m ∈ S_R, mid ≤ m ∧ m < hi)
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
    (hTime : ∀ a b c d e f, a < R.size → b < R.size → c < R.size → d < R.size → e < R.size →
      f < R.size → a ≠ b → b ≠ c → c ≠ a → d ≠ e → e ≠ f → f ≠ d →
      (time3LtBool R a b c d e f = true ↔
        time3 ε₁ ε₂ R[a]! R[b]! R[c]! < time3 ε₁ ε₂ R[d]! R[e]! R[f]!))
    {prev next : Array (Option ℕ)} {H_L H_R : List ℕ} {iu iv : ℕ}
    (hLL : IsLinkedList prev next lo mid H_L) (hLR : IsLinkedList prev next mid hi H_R)
    (hL_sub : ∀ x ∈ H_L, x ∈ L) (hR_sub : ∀ x ∈ H_R, x ∈ S_R)
    (hiu : iu < H_L.length) (hiv : iv < H_R.length)
    (hδ : 0 < δ)
    (hgap : ∀ i < R.size, ∀ j < R.size, ∀ k < R.size, i < j → j < k →
      time3 ε₁ ε₂ R[i]! R[j]! R[k]! ≠ tstar →
      δ < |time3 ε₁ ε₂ R[i]! R[j]! R[k]! - tstar|)
    {mL' mR' acc : List HullMovieEvent} {fuel : ℕ}
    (hmL' : ∀ e, mL'.head? = some e →
      e.a < e.b ∧ e.b < e.c ∧ e.c < R.size ∧ tstar < time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]!)
    (hmR' : ∀ e, mR'.head? = some e →
      e.a < e.b ∧ e.b < e.c ∧ e.c < R.size ∧ tstar < time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]!)
    (hweak : ∀ m ∈ L ∪ S_R, 0 ≤ cross2D (projT ε₁ ε₂ R[H_L[iu]]! tstar)
      (projT ε₁ ε₂ R[H_R[iv]]! tstar) (projT ε₁ ε₂ R[m]! tstar))
    (hcol_nbr : ∀ m ∈ L ∪ S_R, m ≠ H_L[iu] → m ≠ H_R[iv] →
      cross2D (projT ε₁ ε₂ R[H_L[iu]]! tstar) (projT ε₁ ε₂ R[H_R[iv]]! tstar)
        (projT ε₁ ε₂ R[m]! tstar) = 0 →
      (∃ h : 0 < iu, m = H_L[iu - 1] ∧
        lexPos2Bool (cross2DMax R[m]! R[H_L[iu]]! R[H_R[iv]]!) = true ∧
        time3 ε₁ ε₂ R[m]! R[H_L[iu]]! R[H_R[iv]]! = tstar) ∨
      (∃ h : iu + 1 < H_L.length, m = H_L[iu + 1] ∧
        lexPos2Bool (cross2DMax R[H_L[iu]]! R[m]! R[H_R[iv]]!) = false ∧
        time3 ε₁ ε₂ R[H_L[iu]]! R[m]! R[H_R[iv]]! = tstar) ∨
      (∃ h : 0 < iv, m = H_R[iv - 1] ∧
        lexPos2Bool (cross2DMax R[H_L[iu]]! R[m]! R[H_R[iv]]!) = false ∧
        time3 ε₁ ε₂ R[H_L[iu]]! R[m]! R[H_R[iv]]! = tstar) ∨
      (∃ h : iv + 1 < H_R.length, m = H_R[iv + 1] ∧
        lexPos2Bool (cross2DMax R[H_L[iu]]! R[H_R[iv]]! R[m]!) = true ∧
        time3 ε₁ ε₂ R[H_L[iu]]! R[H_R[iv]]! R[m]! = tstar))
    (hfuel_br : (∃ m ∈ L ∪ S_R, m ≠ H_L[iu] ∧ m ≠ H_R[iv] ∧
      cross2D (projT ε₁ ε₂ R[H_L[iu]]! tstar) (projT ε₁ ε₂ R[H_R[iv]]! tstar)
        (projT ε₁ ε₂ R[m]! tstar) = 0) → 1 ≤ fuel) :
    ∃ (steps : ℕ) (iu' iv' : ℕ) (emittedBr : List HullMovieEvent),
      steps ≤ fuel ∧ steps = emittedBr.length ∧ emittedBr.length ≤ 1 ∧
      ActiveBridgeAt ε₁ ε₂ R H_L H_R iu' iv' (tstar + δ) ∧
      (∀ hiu' : iu' < H_L.length, ∀ hiv' : iv' < H_R.length,
        (∀ m ∈ L ∪ S_R, 0 ≤ cross2D (projT ε₁ ε₂ R[H_L[iu']]! tstar)
          (projT ε₁ ε₂ R[H_R[iv']]! tstar) (projT ε₁ ε₂ R[m]! tstar)) ∧
        H_L.take (iu' + 1) ++ H_R.drop iv' =
          emittedBr.foldl applyEventToList (H_L.take (iu + 1) ++ H_R.drop iv) ∧
        (mergeMoviesLoopM R fuel prev next H_L[iu] H_R[iv] mL' mR' acc).time =
          steps + (mergeMoviesLoopM R (fuel - steps) prev next H_L[iu'] H_R[iv']
            mL' mR' (emittedBr ++ acc)).time ∧
        (mergeMoviesLoopM R fuel prev next H_L[iu] H_R[iv] mL' mR' acc).ret =
          (mergeMoviesLoopM R (fuel - steps) prev next H_L[iu'] H_R[iv']
            mL' mR' (emittedBr ++ acc)).ret) ∧
      (∀ e ∈ emittedBr, ValidLowerHullFaceOn R (L ∪ S_R) e.a e.b e.c ∧
        e.isDel = lexPos2Bool (cross2DMax R[e.a]! R[e.b]! R[e.c]!) ∧
        time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! = tstar ∧ e.a < mid ∧ mid ≤ e.c) := by
  set u := H_L[iu]; set v := H_R[iv]
  have hsep : ∀ a ∈ L, ∀ b ∈ S_R, a < b := fun a ha b hb ↦ by
    have := hL_bd a ha; have := hR_bd b hb; omega
  have hU_lt : ∀ m ∈ L ∪ S_R, m < R.size := fun m hm ↦
    (Finset.mem_union.mp hm).elim (hL_lt m) (hR_lt m)
  have huL : u ∈ L := hL_sub u (List.getElem_mem hiu)
  have hvR : v ∈ S_R := hR_sub v (List.getElem_mem hiv)
  have hu_lt := hL_lt u huL; have hv_lt := hR_lt v hvR
  have huv : u < v := hsep u huL v hvR
  have hu_bd := hL_bd u huL; have hv_bd := hR_bd v hvR
  have hBrGe := allBridgeCandsGe_of_weak_support hhi hL_sub hR_sub hLL hLR h2D hiu hiv hweak
  by_cases hex : ∃ m ∈ L ∪ S_R, m ≠ u ∧ m ≠ v ∧
      cross2D (projT ε₁ ε₂ R[u]! tstar) (projT ε₁ ε₂ R[v]! tstar) (projT ε₁ ε₂ R[m]! tstar) = 0
  · obtain ⟨m, hmU, hmu, hmv, hcol⟩ := hex
    have hf1 : 1 ≤ fuel := hfuel_br ⟨m, hmU, hmu, hmv, hcol⟩
    obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    -- Uniqueness: NO other `w ∈ (L ∪ S_R) \ {u, v, m}` can ALSO be collinear with `(u, v)` at
    -- `tstar`!
    have huniq : ∀ w ∈ L ∪ S_R, w ≠ u → w ≠ v → w ≠ m →
        cross2D (projT ε₁ ε₂ R[u]! tstar) (projT ε₁ ε₂ R[v]! tstar)
          (projT ε₁ ε₂ R[w]! tstar) ≠ 0 := fun w hw hwu hwv hwm hcw ↦
      four_collinear_at_time_false hchain h2D h3D hu_lt hv_lt (hU_lt m hmU) (hU_lt w hw)
        huv.ne hmu.symm hwu.symm hmv.symm hwv.symm hwm.symm hcol hcw
    -- Therefore any OTHER active bridge candidate `w ≠ m` has `time3 > tstar` strictly!
    have hother_gt : ∀ w ∈ L ∪ S_R, w ≠ u → w ≠ v → w ≠ m →
        time3 ε₁ ε₂ R[u]! R[v]! R[w]! ≠ tstar := fun w hw hwu hwv hwm ht ↦ by
      have hDw := (h2D u v w hu_lt hv_lt (hU_lt w hw) huv.ne hwv.symm hwu).1
      have hc := cross2D_projT_self_at_time3 (ε₁ := ε₁) (ε₂ := ε₂) hDw
      rw [ht] at hc; exact huniq w hw hwu hwv hwm hc
    -- Helper: `cross2D (P0 x) (P0 y) (P0 q) ≥ 0` when `{x, y} ⊂ {u, v, m}` and `x < y`:
    have hsup_sub : ∀ x y, (x = u ∨ x = v ∨ x = m) → (y = u ∨ y = v ∨ y = m) → x < y →
        ∀ q ∈ L ∪ S_R, 0 ≤ cross2D (projT ε₁ ε₂ R[x]! tstar) (projT ε₁ ε₂ R[y]! tstar)
          (projT ε₁ ε₂ R[q]! tstar) := by
      intro x y hx hy hxy q hq
      have hx_ord : ∀ a b, a ∈ L ∪ S_R → b ∈ L ∪ S_R → a < b →
          (projT ε₁ ε₂ R[a]! tstar).1 < (projT ε₁ ε₂ R[b]! tstar).1 := fun a b ha hb hab ↦ by
        change R[a]!.1 < R[b]!.1
        rw [getElem!_pos R a (hU_lt a ha), getElem!_pos R b (hU_lt b hb)]
        exact (hchain a b (by simpa using hU_lt a ha) (by simpa using hU_lt b hb) hab).1
      have hq_ge := hweak q hq
      have hmul_id : ∀ a b c : Point2D, ∀ d : Point2D, cross2D a b c = 0 →
          (b.1 - a.1) * cross2D a c d = (c.1 - a.1) * cross2D a b d ∧
          (b.1 - a.1) * cross2D b c d = (c.1 - b.1) * cross2D a b d := fun a b c d h0 ↦ by
        constructor
        · have : (b.1 - a.1) * cross2D a c d - (c.1 - a.1) * cross2D a b d =
            -(d.1 - a.1) * cross2D a b c := by simp only [cross2D_eq]; ring
          rw [h0, mul_zero] at this; linarith
        · have : (b.1 - a.1) * cross2D b c d - (c.1 - b.1) * cross2D a b d =
            -(d.1 - b.1) * cross2D a b c := by simp only [cross2D_eq]; ring
          rw [h0, mul_zero] at this; linarith
      have hxuv := hx_ord u v (Finset.mem_union_left _ huL) (Finset.mem_union_right _ hvR) huv
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] at hxy ⊢
      all_goals try exact hq_ge
      all_goals try omega
      · have hxum := hx_ord u m (Finset.mem_union_left _ huL) hmU hxy
        have h1 := (hmul_id _ _ _ (projT ε₁ ε₂ R[q]! tstar) hcol).1; nlinarith
      · have hxvm := hx_ord v m (Finset.mem_union_right _ hvR) hmU hxy
        have h1 := (hmul_id _ _ _ (projT ε₁ ε₂ R[q]! tstar) hcol).2; nlinarith
      · have hxmu := hx_ord m u hmU (Finset.mem_union_left _ huL) hxy
        have h1 := (hmul_id _ _ _ (projT ε₁ ε₂ R[q]! tstar) hcol).1
        have hanti : cross2D (projT ε₁ ε₂ R[m]! tstar) (projT ε₁ ε₂ R[u]! tstar)
            (projT ε₁ ε₂ R[q]! tstar) = -cross2D (projT ε₁ ε₂ R[u]! tstar)
            (projT ε₁ ε₂ R[m]! tstar) (projT ε₁ ε₂ R[q]! tstar) := by simp only [cross2D_eq]; ring
        nlinarith
      · have hxmv := hx_ord m v hmU (Finset.mem_union_right _ hvR) hxy
        have h1 := (hmul_id _ _ _ (projT ε₁ ε₂ R[q]! tstar) hcol).2
        have hanti : cross2D (projT ε₁ ε₂ R[m]! tstar) (projT ε₁ ε₂ R[v]! tstar)
            (projT ε₁ ε₂ R[q]! tstar) = -cross2D (projT ε₁ ε₂ R[v]! tstar)
            (projT ε₁ ε₂ R[m]! tstar) (projT ε₁ ε₂ R[q]! tstar) := by simp only [cross2D_eq]; ring
        nlinarith
    -- Also if `cross2D (P0 x) (P0 y) (P0 q) = 0` for `{x, y} ⊂ {u, v, m}` and `q ≠ x, y`, then
    -- `q ∈ {u, v, m}`!
    have hcol_sub : ∀ x y, (x = u ∨ x = v ∨ x = m) → (y = u ∨ y = v ∨ y = m) → x < y →
        ∀ q ∈ L ∪ S_R, q ≠ x → q ≠ y →
          cross2D (projT ε₁ ε₂ R[x]! tstar) (projT ε₁ ε₂ R[y]! tstar)
            (projT ε₁ ε₂ R[q]! tstar) = 0 →
          q = u ∨ q = v ∨ q = m := by
      intro x y hx hy hxy q hq hqx hqy hcq
      by_contra hno; push Not at hno
      have hx_in : x < R.size := by
        rcases hx with hx | hx | hx <;> rw [hx]
        · exact hu_lt
        · exact hv_lt
        · exact hU_lt m hmU
      have hy_in : y < R.size := by
        rcases hy with hy | hy | hy <;> rw [hy]
        · exact hu_lt
        · exact hv_lt
        · exact hU_lt m hmU
      -- Pick the 3rd element `z ∈ {u, v, m} \ {x, y}`: `cross2D x y z = 0` and `cross2D x y q = 0`!
      have hex_z : ∃ z, (z = u ∨ z = v ∨ z = m) ∧ z ≠ x ∧ z ≠ y ∧ z < R.size ∧
          cross2D (projT ε₁ ε₂ R[x]! tstar) (projT ε₁ ε₂ R[y]! tstar)
            (projT ε₁ ε₂ R[z]! tstar) = 0 := by
        rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] at hxy ⊢
        all_goals try omega
        · exact ⟨m, Or.inr (Or.inr rfl), hmu, hmv, hU_lt m hmU, hcol⟩
        · exact ⟨v, Or.inr (Or.inl rfl), huv.ne', hmv.symm, hv_lt,
            by have : cross2D (projT ε₁ ε₂ R[u]! tstar) (projT ε₁ ε₂ R[m]! tstar)
                (projT ε₁ ε₂ R[v]! tstar) = -cross2D (projT ε₁ ε₂ R[u]! tstar)
                (projT ε₁ ε₂ R[v]! tstar) (projT ε₁ ε₂ R[m]! tstar) := by
                  simp only [cross2D_eq]; ring
               rw [this, hcol, neg_zero]⟩
        · exact ⟨u, Or.inl rfl, huv.ne, hmu.symm, hu_lt,
            by have : cross2D (projT ε₁ ε₂ R[v]! tstar) (projT ε₁ ε₂ R[m]! tstar)
                (projT ε₁ ε₂ R[u]! tstar) = cross2D (projT ε₁ ε₂ R[u]! tstar)
                (projT ε₁ ε₂ R[v]! tstar) (projT ε₁ ε₂ R[m]! tstar) := by
                  simp only [cross2D_eq]; ring
               rw [this, hcol]⟩
        · exact ⟨v, Or.inr (Or.inl rfl), hmv.symm, huv.ne', hv_lt,
            by have : cross2D (projT ε₁ ε₂ R[m]! tstar) (projT ε₁ ε₂ R[u]! tstar)
                (projT ε₁ ε₂ R[v]! tstar) = cross2D (projT ε₁ ε₂ R[u]! tstar)
                (projT ε₁ ε₂ R[v]! tstar) (projT ε₁ ε₂ R[m]! tstar) := by
                  simp only [cross2D_eq]; ring
               rw [this, hcol]⟩
        · exact ⟨u, Or.inl rfl, hmu.symm, huv.ne, hu_lt,
            by have : cross2D (projT ε₁ ε₂ R[m]! tstar) (projT ε₁ ε₂ R[v]! tstar)
                (projT ε₁ ε₂ R[u]! tstar) = -cross2D (projT ε₁ ε₂ R[u]! tstar)
                (projT ε₁ ε₂ R[v]! tstar) (projT ε₁ ε₂ R[m]! tstar) := by
                  simp only [cross2D_eq]; ring
               rw [this, hcol, neg_zero]⟩
      obtain ⟨z, hz_mem, hzx, hzy, hz_lt, hcz⟩ := hex_z
      have hzq : z ≠ q := fun h ↦ by
        rcases hz_mem with rfl | rfl | rfl
        · exact hno.1 h.symm
        · exact hno.2.1 h.symm
        · exact hno.2.2 h.symm
      exact four_collinear_at_time_false hchain h2D h3D hx_in hy_in hz_lt (hU_lt q hq)
        hxy.ne hzx.symm hqx.symm hzy.symm hqy.symm hzq hcz hcq
    -- Split on which of the 4 neighbors `m` is (`br1`, `br2`, `br3`, `br4`):
    rcases hcol_nbr m hmU hmu hmv hcol with
      ⟨h0, rfl, hact, htm⟩ | ⟨h1, rfl, hact, htm⟩ | ⟨h0, rfl, hact, htm⟩ | ⟨h1, rfl, hact, htm⟩
    · -- Case `br1`: `m = H_L[iu - 1]`, `iu → iu - 1`, emits `⟨m, u, v, true⟩`:
      set u' := H_L[iu - 1]
      have hu'_lt : u' < u :=
        List.pairwise_iff_getElem.mp hLL.1 (iu - 1) iu (by omega) hiu (by omega)
      have hu'L : u' ∈ L := hL_sub u' (List.getElem_mem (by omega))
      have hp_u : prev[u]! = some u' := by rw [hLL.2.2.2.1 iu hiu]; simp [h0, u']
      have hpick : pickEarliestCand R prev next u v mL' mR' = .br1 u' u v := by
        rw [pickEarliestCand_eq]; dsimp only
        have hc : (MergeAction.br1 u' u v, (u', u, v)).2.1 < R.size ∧
            (MergeAction.br1 u' u v, (u', u, v)).2.2.1 < R.size ∧
            (MergeAction.br1 u' u v, (u', u, v)).2.2.2 < R.size ∧
            (MergeAction.br1 u' u v, (u', u, v)).2.1 < (MergeAction.br1 u' u v, (u', u, v)).2.2.1 ∧
            (MergeAction.br1 u' u v, (u', u, v)).2.2.1 <
              (MergeAction.br1 u' u v, (u', u, v)).2.2.2 :=
          ⟨hL_lt u' hu'L, hu_lt, hv_lt, hu'_lt, huv⟩
        set w := some (MergeAction.br1 u' u v, (u', u, v))
        rw [betterCand_fold6_eq (r2 := w) (r3 := w) (r4 := w) (r5 := w) rfl]
        · rw [hp_u]; dsimp only; simp only [hact, ↓reduceIte]
          apply betterCand_take hTime hc
          intro x hx
          have h := betterCand_gt_closed (t := tstar) (R := R) (ε₁ := ε₁) (ε₂ := ε₂)
            (fun y hy ↦ by cases mL' with | nil => simp at hy | cons e _ =>
              simp only [Option.some.injEq] at hy; subst hy; obtain ⟨h1, h2, h3, h4⟩ := hmL' e rfl
              dsimp only; exact ⟨by omega, by omega, h3, h1, h2, h4⟩)
            (fun y hy ↦ by cases mR' with | nil => simp at hy | cons e _ =>
              simp only [Option.some.injEq] at hy; subst hy; obtain ⟨h1, h2, h3, h4⟩ := hmR' e rfl
              dsimp only; exact ⟨by omega, by omega, h3, h1, h2, h4⟩) x hx
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by rw [htm]; exact h.2.2.2.2.2⟩
        · apply betterCand_keep hTime hc
          intro x hx; cases hn : next[u]! with
          | none => rw [hn] at hx; simp at hx
          | some u'' =>
            rw [hn] at hx; dsimp only at hx; split_ifs at hx with ha
            simp only [Option.some.injEq] at hx; subst hx
            obtain ⟨h1, h2, h3, h4⟩ := hBrGe.2.1 u'' hn
              (Bool.eq_false_of_not_eq_true (by simpa using ha))
            dsimp only; exact ⟨by omega, by omega, h3, h1, h2, by rw [htm]; exact h4⟩
        · apply betterCand_keep hTime hc
          intro x hx; cases hp : prev[v]! with
          | none => rw [hp] at hx; simp at hx
          | some v' =>
            rw [hp] at hx; dsimp only at hx; split_ifs at hx with ha
            simp only [Option.some.injEq] at hx; subst hx
            obtain ⟨h1, h2, h3, h4⟩ := hBrGe.2.2.1 v' hp
              (Bool.eq_false_of_not_eq_true (by simpa using ha))
            dsimp only; exact ⟨by omega, by omega, h3, h1, h2, by rw [htm]; exact h4⟩
        · apply betterCand_keep hTime hc
          intro x hx; cases hn : next[v]! with
          | none => rw [hn] at hx; simp at hx
          | some v' =>
            rw [hn] at hx; dsimp only at hx; split_ifs at hx with ha
            simp only [Option.some.injEq] at hx; subst hx
            obtain ⟨h1, h2, h3, h4⟩ := hBrGe.2.2.2 v' hn ha
            dsimp only; exact ⟨by omega, by omega, h3, h1, h2, by rw [htm]; exact h4⟩
      refine ⟨1, iu - 1, iv, [⟨u', u, v, true⟩], hf1, rfl, le_rfl, ?_, ?_, ?_⟩
      · exact activeBridgeAt_of_strict_or_single_collinear hL_lt hR_lt hsep h2D
          hLL.1 hLR.1 hL_sub hR_sub (by omega) hiv hδ hgap
          (hsup_sub u' v (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (by omega))
          (fun q hq hqu' hqv hcq ↦ by
            have hqu : q = u := by
              rcases hcol_sub u' v (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (by omega)
                q hq hqu' hqv hcq with rfl | rfl | rfl
              · rfl
              · exact (hqv rfl).elim
              · exact (hqu' rfl).elim
            subst hqu
            have hDpos : 0 < cross2D (dual2DEps ε₁ R[u']!) (dual2DEps ε₁ R[u]!)
                (dual2DEps ε₁ R[v]!) :=
              (h2D u' u v (hL_lt u' hu'L) hu_lt hv_lt hu'_lt.ne huv.ne (by omega)).2.mpr
                ((lexPos2Bool_eq_true _).mp hact)
            have hanti : cross2D (projT ε₁ ε₂ R[u']! (tstar + δ)) (projT ε₁ ε₂ R[v]! (tstar + δ))
                (projT ε₁ ε₂ R[u]! (tstar + δ)) =
                -cross2D (projT ε₁ ε₂ R[u']! (tstar + δ)) (projT ε₁ ε₂ R[u]! (tstar + δ))
                  (projT ε₁ ε₂ R[v]! (tstar + δ)) := by simp only [cross2D_eq]; ring
            rw [hanti, cross2D_projT]
            have hval : crossUZ ε₂ R[u']! R[u]! R[v]! = tstar *
                cross2D (dual2DEps ε₁ R[u']!) (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[v]!) := by
              rw [← htm, time3_eq, div_mul_cancel₀ _ hDpos.ne']
            rw [hval]; nlinarith)
      · intro _ _
        refine ⟨hsup_sub u' v (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (by omega), ?_, ?_, ?_⟩
        · simp only [List.foldl_cons, List.foldl_nil, show iu - 1 + 1 = iu by omega]
          have hbr := bridge_cand1_list (H_R := H_R) (iv := iv) hLL.1 h0 hiu
          rwa [getElem!_pos H_R iv hiv] at hbr
        · simp only [mergeMoviesLoopM_succ, hpick, TimeM.time_bind,
          TimeM.time_tick,
            List.singleton_append]; rfl
        · simp only [mergeMoviesLoopM_succ, hpick, TimeM.ret_bind,
          List.singleton_append]; rfl
      · intro e he; simp only [List.mem_singleton] at he; subst he
        exact ⟨bridge_event_valid_on_union hchain hU_lt h2D h3D (Finset.mem_union_left _ hu'L)
          (Finset.mem_union_left _ huL) (Finset.mem_union_right _ hvR) hu'_lt huv
          (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) huv (by rw [htm]; exact hweak),
          hact.symm, htm, (hL_bd u' hu'L).2, hv_bd.1⟩
    · -- Case `br2`: `m = H_L[iu + 1]`, `iu → iu + 1`, emits `⟨u, m, v, false⟩`:
      set u' := H_L[iu + 1]
      have hu'_gt : u < u' := List.pairwise_iff_getElem.mp hLL.1 iu (iu + 1) hiu h1 (by omega)
      have hu'L : u' ∈ L := hL_sub u' (List.getElem_mem h1)
      have hu'v : u' < v := hsep u' hu'L v hvR
      have hn_u : next[u]! = some u' := by rw [hLL.2.2.2.2 iu hiu]; simp [h1, u']
      have hpick : pickEarliestCand R prev next u v mL' mR' = .br2 u u' v := by
        rw [pickEarliestCand_eq]; dsimp only
        have hc : (MergeAction.br2 u u' v, (u, u', v)).2.1 < R.size ∧
            (MergeAction.br2 u u' v, (u, u', v)).2.2.1 < R.size ∧
            (MergeAction.br2 u u' v, (u, u', v)).2.2.2 < R.size ∧
            (MergeAction.br2 u u' v, (u, u', v)).2.1 < (MergeAction.br2 u u' v, (u, u', v)).2.2.1 ∧
            (MergeAction.br2 u u' v, (u, u', v)).2.2.1 <
              (MergeAction.br2 u u' v, (u, u', v)).2.2.2 :=
          ⟨hu_lt, hL_lt u' hu'L, hv_lt, hu'_gt, hu'v⟩
        set w := some (MergeAction.br2 u u' v, (u, u', v))
        rw [betterCand_fold6_eq (r3 := w) (r4 := w) (r5 := w) rfl rfl]
        · rw [hn_u]; dsimp only; simp only [hact, Bool.not_false, ↓reduceIte]
          apply betterCand_take hTime hc
          intro x hx
          have h : x.2.1 < R.size ∧ x.2.2.1 < R.size ∧ x.2.2.2 < R.size ∧
              x.2.1 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2 ∧
              tstar < time3 ε₁ ε₂ R[x.2.1]! R[x.2.2.1]! R[x.2.2.2]! := by
            refine betterCand_gt_closed (t := tstar) (R := R) (ε₁ := ε₁) (ε₂ := ε₂) ?_ ?_ x hx
            · refine betterCand_gt_closed (t := tstar) (R := R) (ε₁ := ε₁) (ε₂ := ε₂) ?_ ?_
              · intro y hy; cases mL' with | nil => simp at hy | cons e _ =>
                  simp only [Option.some.injEq] at hy; subst hy
                  obtain ⟨h1, h2, h3, h4⟩ := hmL' e rfl
                  dsimp only; exact ⟨by omega, by omega, h3, h1, h2, h4⟩
              · intro y hy; cases mR' with | nil => simp at hy | cons e _ =>
                  simp only [Option.some.injEq] at hy; subst hy
                  obtain ⟨h1, h2, h3, h4⟩ := hmR' e rfl
                  dsimp only; exact ⟨by omega, by omega, h3, h1, h2, h4⟩
            · intro y hy; cases hp : prev[u]! with
              | none => rw [hp] at hy; simp at hy
              | some w' =>
                rw [hp] at hy; dsimp only at hy; split_ifs at hy with ha
                simp only [Option.some.injEq] at hy; subst hy
                obtain ⟨ha1, ha2, ha3, ha4⟩ := hBrGe.1 w' hp ha
                have hwL : w' ∈ L := by
                  rw [hLL.2.2.2.1 iu hiu] at hp; split_ifs at hp with h0
                  exact Option.some.inj hp ▸ hL_sub _ (List.getElem_mem (by omega))
                have hne_t : time3 ε₁ ε₂ R[w']! R[u]! R[v]! ≠ tstar := by
                  rw [(time3_perm_eq ε₁ ε₂ R[u]! R[v]! R[w']!).2.2.2.1]
                  exact hother_gt w' (Finset.mem_union_left _ hwL) (by omega) (by omega) (by omega)
                dsimp only; exact ⟨by omega, by omega, ha3, ha1, ha2,
                  lt_of_le_of_ne ha4 hne_t.symm⟩
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by rw [htm]; exact h.2.2.2.2.2⟩
        · apply betterCand_keep hTime hc
          intro x hx; cases hp : prev[v]! with
          | none => rw [hp] at hx; simp at hx
          | some v' =>
            rw [hp] at hx; dsimp only at hx; split_ifs at hx with ha
            simp only [Option.some.injEq] at hx; subst hx
            obtain ⟨ha1, ha2, ha3, ha4⟩ := hBrGe.2.2.1 v' hp
              (Bool.eq_false_of_not_eq_true (by simpa using ha))
            dsimp only; exact ⟨by omega, by omega, ha3, ha1, ha2, by rw [htm]; exact ha4⟩
        · apply betterCand_keep hTime hc
          intro x hx; cases hn : next[v]! with
          | none => rw [hn] at hx; simp at hx
          | some v' =>
            rw [hn] at hx; dsimp only at hx; split_ifs at hx with ha
            simp only [Option.some.injEq] at hx; subst hx
            obtain ⟨ha1, ha2, ha3, ha4⟩ := hBrGe.2.2.2 v' hn ha
            dsimp only; exact ⟨by omega, by omega, ha3, ha1, ha2, by rw [htm]; exact ha4⟩
      refine ⟨1, iu + 1, iv, [⟨u, u', v, false⟩], hf1, rfl, le_rfl, ?_, ?_, ?_⟩
      · exact activeBridgeAt_of_strict_or_single_collinear hL_lt hR_lt hsep h2D
          hLL.1 hLR.1 hL_sub hR_sub h1 hiv hδ hgap
          (hsup_sub u' v (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) hu'v)
          (fun q hq hqu' hqv hcq ↦ by
            have hqu : q = u := by
              rcases hcol_sub u' v (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) hu'v
                q hq hqu' hqv hcq with rfl | rfl | rfl
              · rfl
              · exact (hqv rfl).elim
              · exact (hqu' rfl).elim
            subst hqu
            have hD := h2D u u' v hu_lt (hL_lt u' hu'L) hv_lt hu'_gt.ne hu'v.ne huv.ne'
            have hDneg : cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[u']!)
                (dual2DEps ε₁ R[v]!) < 0 := by
              have hnp : ¬lexPos2 (cross2DMax R[u]! R[u']! R[v]!) := fun h ↦ by
                have := (lexPos2Bool_eq_true _).mpr h; rw [hact] at this
                exact Bool.false_ne_true this
              exact lt_of_le_of_ne (not_lt.mp (mt hD.2.mp hnp)) hD.1
            have hcyc : cross2D (projT ε₁ ε₂ R[u']! (tstar + δ)) (projT ε₁ ε₂ R[v]! (tstar + δ))
                (projT ε₁ ε₂ R[u]! (tstar + δ)) =
                cross2D (projT ε₁ ε₂ R[u]! (tstar + δ)) (projT ε₁ ε₂ R[u']! (tstar + δ))
                  (projT ε₁ ε₂ R[v]! (tstar + δ)) := by simp only [cross2D_eq]; ring
            rw [hcyc, cross2D_projT]
            have hval : crossUZ ε₂ R[u]! R[u']! R[v]! = tstar *
                cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[u']!) (dual2DEps ε₁ R[v]!) := by
              rw [← htm, time3_eq, div_mul_cancel₀ _ hDneg.ne]
            rw [hval]; nlinarith)
      · intro _ _
        refine ⟨hsup_sub u' v (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) hu'v, ?_, ?_, ?_⟩
        · simp only [List.foldl_cons, List.foldl_nil]
          have hbr := bridge_cand2_list (H_R := H_R) (iv := iv) hLL.1 h1
          rwa [getElem!_pos H_R iv hiv] at hbr
        · simp only [mergeMoviesLoopM_succ, hpick, TimeM.time_bind,
          TimeM.time_tick,
            List.singleton_append]; rfl
        · simp only [mergeMoviesLoopM_succ, hpick, TimeM.ret_bind,
          List.singleton_append]; rfl
      · intro e he; simp only [List.mem_singleton] at he; subst he
        exact ⟨bridge_event_valid_on_union hchain hU_lt h2D h3D (Finset.mem_union_left _ huL)
          (Finset.mem_union_left _ hu'L) (Finset.mem_union_right _ hvR) hu'_gt hu'v
          (Or.inl rfl) (Or.inr (Or.inr rfl)) huv (by rw [htm]; exact hweak),
          hact.symm, htm, hu_bd.2, hv_bd.1⟩
    · -- Case `br3`: `m = H_R[iv - 1]`, `iv → iv - 1`, emits `⟨u, m, v, false⟩`:
      set v' := H_R[iv - 1]
      have hv'_lt : v' < v :=
        List.pairwise_iff_getElem.mp hLR.1 (iv - 1) iv (by omega) hiv (by omega)
      have hv'R : v' ∈ S_R := hR_sub v' (List.getElem_mem (by omega))
      have huv' : u < v' := hsep u huL v' hv'R
      have hp_v : prev[v]! = some v' := by rw [hLR.2.2.2.1 iv hiv]; simp [h0, v']
      have hpick : pickEarliestCand R prev next u v mL' mR' = .br3 u v' v := by
        rw [pickEarliestCand_eq]; dsimp only
        have hc : (MergeAction.br3 u v' v, (u, v', v)).2.1 < R.size ∧
            (MergeAction.br3 u v' v, (u, v', v)).2.2.1 < R.size ∧
            (MergeAction.br3 u v' v, (u, v', v)).2.2.2 < R.size ∧
            (MergeAction.br3 u v' v, (u, v', v)).2.1 < (MergeAction.br3 u v' v, (u, v', v)).2.2.1 ∧
            (MergeAction.br3 u v' v, (u, v', v)).2.2.1 <
              (MergeAction.br3 u v' v, (u, v', v)).2.2.2 :=
          ⟨hu_lt, hR_lt v' hv'R, hv_lt, huv', hv'_lt⟩
        set w := some (MergeAction.br3 u v' v, (u, v', v))
        rw [betterCand_fold6_eq (r4 := w) (r5 := w) rfl rfl rfl]
        · rw [hp_v]; dsimp only; simp only [hact, Bool.not_false, ↓reduceIte]
          apply betterCand_take hTime hc
          intro x hx
          have h : x.2.1 < R.size ∧ x.2.2.1 < R.size ∧ x.2.2.2 < R.size ∧
              x.2.1 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2 ∧
              tstar < time3 ε₁ ε₂ R[x.2.1]! R[x.2.2.1]! R[x.2.2.2]! := by
            refine betterCand_gt_closed (t := tstar) (R := R) (ε₁ := ε₁) (ε₂ := ε₂) ?_ ?_ x hx
            · refine betterCand_gt_closed (t := tstar) (R := R) (ε₁ := ε₁) (ε₂ := ε₂) ?_ ?_
              · refine betterCand_gt_closed (t := tstar) (R := R) (ε₁ := ε₁) (ε₂ := ε₂) ?_ ?_
                · intro y hy; cases mL' with | nil => simp at hy | cons e _ =>
                    simp only [Option.some.injEq] at hy; subst hy
                    obtain ⟨ha1, ha2, ha3, ha4⟩ := hmL' e rfl
                    dsimp only; exact ⟨by omega, by omega, ha3, ha1, ha2, ha4⟩
                · intro y hy; cases mR' with | nil => simp at hy | cons e _ =>
                    simp only [Option.some.injEq] at hy; subst hy
                    obtain ⟨ha1, ha2, ha3, ha4⟩ := hmR' e rfl
                    dsimp only; exact ⟨by omega, by omega, ha3, ha1, ha2, ha4⟩
              · intro y hy; cases hp : prev[u]! with
                | none => rw [hp] at hy; simp at hy
                | some w' =>
                  rw [hp] at hy; dsimp only at hy; split_ifs at hy with ha
                  simp only [Option.some.injEq] at hy; subst hy
                  obtain ⟨ha1, ha2, ha3, ha4⟩ := hBrGe.1 w' hp ha
                  have hwL : w' ∈ L := by
                    rw [hLL.2.2.2.1 iu hiu] at hp; split_ifs at hp with h0'
                    exact Option.some.inj hp ▸ hL_sub _ (List.getElem_mem (by omega))
                  have hne_t : time3 ε₁ ε₂ R[w']! R[u]! R[v]! ≠ tstar := by
                    rw [(time3_perm_eq ε₁ ε₂ R[u]! R[v]! R[w']!).2.2.2.1]
                    exact hother_gt w' (Finset.mem_union_left _ hwL) (by omega) (by omega)
                      (hsep w' hwL v' hv'R).ne
                  dsimp only; exact ⟨by omega, by omega, ha3, ha1, ha2,
                    lt_of_le_of_ne ha4 hne_t.symm⟩
            · intro y hy; cases hn : next[u]! with
              | none => rw [hn] at hy; simp at hy
              | some w' =>
                rw [hn] at hy; dsimp only at hy; split_ifs at hy with ha
                simp only [Option.some.injEq] at hy; subst hy
                obtain ⟨ha1, ha2, ha3, ha4⟩ := hBrGe.2.1 w' hn
                  (Bool.eq_false_of_not_eq_true (by simpa using ha))
                have hwL : w' ∈ L := by
                  rw [hLL.2.2.2.2 iu hiu] at hn; split_ifs at hn with h1'
                  exact Option.some.inj hn ▸ hL_sub _ (List.getElem_mem h1')
                have hne_t : time3 ε₁ ε₂ R[u]! R[w']! R[v]! ≠ tstar := by
                  rw [(time3_perm_eq ε₁ ε₂ R[u]! R[v]! R[w']!).1]
                  exact hother_gt w' (Finset.mem_union_left _ hwL) (by omega) (by omega)
                    (hsep w' hwL v' hv'R).ne
                dsimp only; exact ⟨by omega, by omega, ha3, ha1, ha2,
                  lt_of_le_of_ne ha4 hne_t.symm⟩
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by rw [htm]; exact h.2.2.2.2.2⟩
        · apply betterCand_keep hTime hc
          intro x hx; cases hn : next[v]! with
          | none => rw [hn] at hx; simp at hx
          | some v'' =>
            rw [hn] at hx; dsimp only at hx; split_ifs at hx with ha
            simp only [Option.some.injEq] at hx; subst hx
            obtain ⟨ha1, ha2, ha3, ha4⟩ := hBrGe.2.2.2 v'' hn ha
            dsimp only; exact ⟨by omega, by omega, ha3, ha1, ha2, by rw [htm]; exact ha4⟩
      refine ⟨1, iu, iv - 1, [⟨u, v', v, false⟩], hf1, rfl, le_rfl, ?_, ?_, ?_⟩
      · exact activeBridgeAt_of_strict_or_single_collinear hL_lt hR_lt hsep h2D
          hLL.1 hLR.1 hL_sub hR_sub hiu (by omega) hδ hgap
          (hsup_sub u v' (Or.inl rfl) (Or.inr (Or.inr rfl)) huv')
          (fun q hq hqu hqv' hcq ↦ by
            have hqv : q = v := by
              rcases hcol_sub u v' (Or.inl rfl) (Or.inr (Or.inr rfl)) huv'
                q hq hqu hqv' hcq with rfl | rfl | rfl
              · exact (hqu rfl).elim
              · rfl
              · exact (hqv' rfl).elim
            subst hqv
            have hD := h2D u v' v hu_lt (hR_lt v' hv'R) hv_lt huv'.ne hv'_lt.ne huv.ne'
            have hDneg : cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[v']!)
                (dual2DEps ε₁ R[v]!) < 0 := by
              have hnp : ¬lexPos2 (cross2DMax R[u]! R[v']! R[v]!) := fun h ↦ by
                have := (lexPos2Bool_eq_true _).mpr h; rw [hact] at this
                exact Bool.false_ne_true this
              exact lt_of_le_of_ne (not_lt.mp (mt hD.2.mp hnp)) hD.1
            rw [cross2D_projT]
            have hval : crossUZ ε₂ R[u]! R[v']! R[v]! = tstar *
                cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[v']!) (dual2DEps ε₁ R[v]!) := by
              rw [← htm, time3_eq, div_mul_cancel₀ _ hDneg.ne]
            rw [hval]; nlinarith)
      · intro _ _
        refine ⟨hsup_sub u v' (Or.inl rfl) (Or.inr (Or.inr rfl)) huv', ?_, ?_, ?_⟩
        · simp only [List.foldl_cons, List.foldl_nil]
          exact bridge_cand3_list hLL.1 hiu h0 hiv
        · simp only [mergeMoviesLoopM_succ, hpick, TimeM.time_bind,
          TimeM.time_tick,
            List.singleton_append]; rfl
        · simp only [mergeMoviesLoopM_succ, hpick, TimeM.ret_bind,
          List.singleton_append]; rfl
      · intro e he; simp only [List.mem_singleton] at he; subst he
        exact ⟨bridge_event_valid_on_union hchain hU_lt h2D h3D (Finset.mem_union_left _ huL)
          (Finset.mem_union_right _ hv'R) (Finset.mem_union_right _ hvR) huv' hv'_lt
          (Or.inl rfl) (Or.inr (Or.inr rfl)) huv (by rw [htm]; exact hweak),
          hact.symm, htm, hu_bd.2, hv_bd.1⟩
    · -- Case `br4`: `m = H_R[iv + 1]`, `iv → iv + 1`, emits `⟨u, v, m, true⟩`:
      set v' := H_R[iv + 1]
      have hv'_gt : v < v' := List.pairwise_iff_getElem.mp hLR.1 iv (iv + 1) hiv h1 (by omega)
      have hv'R : v' ∈ S_R := hR_sub v' (List.getElem_mem h1)
      have hn_v : next[v]! = some v' := by rw [hLR.2.2.2.2 iv hiv]; simp [h1, v']
      have hpick : pickEarliestCand R prev next u v mL' mR' = .br4 u v v' := by
        rw [pickEarliestCand_eq]; dsimp only
        have hc : (MergeAction.br4 u v v', (u, v, v')).2.1 < R.size ∧
            (MergeAction.br4 u v v', (u, v, v')).2.2.1 < R.size ∧
            (MergeAction.br4 u v v', (u, v, v')).2.2.2 < R.size ∧
            (MergeAction.br4 u v v', (u, v, v')).2.1 < (MergeAction.br4 u v v', (u, v, v')).2.2.1 ∧
            (MergeAction.br4 u v v', (u, v, v')).2.2.1 <
              (MergeAction.br4 u v v', (u, v, v')).2.2.2 :=
          ⟨hu_lt, hv_lt, hR_lt v' hv'R, huv, hv'_gt⟩
        set w := some (MergeAction.br4 u v v', (u, v, v'))
        rw [betterCand_fold6_eq (r5 := w) rfl rfl rfl rfl]
        rw [hn_v]; dsimp only; simp only [hact, ↓reduceIte]
        apply betterCand_take hTime hc
        intro x hx
        have h : x.2.1 < R.size ∧ x.2.2.1 < R.size ∧ x.2.2.2 < R.size ∧
            x.2.1 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2 ∧
            tstar < time3 ε₁ ε₂ R[x.2.1]! R[x.2.2.1]! R[x.2.2.2]! := by
          refine betterCand_gt_closed (t := tstar) (R := R) (ε₁ := ε₁) (ε₂ := ε₂) ?_ ?_ x hx
          · refine betterCand_gt_closed (t := tstar) (R := R) (ε₁ := ε₁) (ε₂ := ε₂) ?_ ?_
            · refine betterCand_gt_closed (t := tstar) (R := R) (ε₁ := ε₁) (ε₂ := ε₂) ?_ ?_
              · refine betterCand_gt_closed (t := tstar) (R := R) (ε₁ := ε₁) (ε₂ := ε₂) ?_ ?_
                · intro y hy; cases mL' with | nil => simp at hy | cons e _ =>
                    simp only [Option.some.injEq] at hy; subst hy
                    obtain ⟨ha1, ha2, ha3, ha4⟩ := hmL' e rfl
                    dsimp only; exact ⟨by omega, by omega, ha3, ha1, ha2, ha4⟩
                · intro y hy; cases mR' with | nil => simp at hy | cons e _ =>
                    simp only [Option.some.injEq] at hy; subst hy
                    obtain ⟨ha1, ha2, ha3, ha4⟩ := hmR' e rfl
                    dsimp only; exact ⟨by omega, by omega, ha3, ha1, ha2, ha4⟩
              · intro y hy; cases hp : prev[u]! with
                | none => rw [hp] at hy; simp at hy
                | some w' =>
                  rw [hp] at hy; dsimp only at hy; split_ifs at hy with ha
                  simp only [Option.some.injEq] at hy; subst hy
                  obtain ⟨ha1, ha2, ha3, ha4⟩ := hBrGe.1 w' hp ha
                  have hwL : w' ∈ L := by
                    rw [hLL.2.2.2.1 iu hiu] at hp; split_ifs at hp with h0'
                    exact Option.some.inj hp ▸ hL_sub _ (List.getElem_mem (by omega))
                  have hne_t : time3 ε₁ ε₂ R[w']! R[u]! R[v]! ≠ tstar := by
                    rw [(time3_perm_eq ε₁ ε₂ R[u]! R[v]! R[w']!).2.2.2.1]
                    exact hother_gt w' (Finset.mem_union_left _ hwL) (by omega) (by omega)
                      (hsep w' hwL v' hv'R).ne
                  dsimp only; exact ⟨by omega, by omega, ha3, ha1, ha2,
                    lt_of_le_of_ne ha4 hne_t.symm⟩
            · intro y hy; cases hn : next[u]! with
              | none => rw [hn] at hy; simp at hy
              | some w' =>
                rw [hn] at hy; dsimp only at hy; split_ifs at hy with ha
                simp only [Option.some.injEq] at hy; subst hy
                obtain ⟨ha1, ha2, ha3, ha4⟩ := hBrGe.2.1 w' hn
                  (Bool.eq_false_of_not_eq_true (by simpa using ha))
                have hwL : w' ∈ L := by
                  rw [hLL.2.2.2.2 iu hiu] at hn; split_ifs at hn with h1'
                  exact Option.some.inj hn ▸ hL_sub _ (List.getElem_mem h1')
                have hne_t : time3 ε₁ ε₂ R[u]! R[w']! R[v]! ≠ tstar := by
                  rw [(time3_perm_eq ε₁ ε₂ R[u]! R[v]! R[w']!).1]
                  exact hother_gt w' (Finset.mem_union_left _ hwL) (by omega) (by omega)
                    (hsep w' hwL v' hv'R).ne
                dsimp only; exact ⟨by omega, by omega, ha3, ha1, ha2,
                  lt_of_le_of_ne ha4 hne_t.symm⟩
          · intro y hy; cases hp : prev[v]! with
            | none => rw [hp] at hy; simp at hy
            | some w' =>
              rw [hp] at hy; dsimp only at hy; split_ifs at hy with ha
              simp only [Option.some.injEq] at hy; subst hy
              obtain ⟨ha1, ha2, ha3, ha4⟩ := hBrGe.2.2.1 w' hp
                (Bool.eq_false_of_not_eq_true (by simpa using ha))
              have hwR : w' ∈ S_R := by
                rw [hLR.2.2.2.1 iv hiv] at hp; split_ifs at hp with h0'
                exact Option.some.inj hp ▸ hR_sub _ (List.getElem_mem (by omega))
              have hne_t : time3 ε₁ ε₂ R[u]! R[w']! R[v]! ≠ tstar := by
                rw [(time3_perm_eq ε₁ ε₂ R[u]! R[v]! R[w']!).1]
                exact hother_gt w' (Finset.mem_union_right _ hwR) (by omega) (by omega) (by omega)
              dsimp only; exact ⟨by omega, by omega, ha3, ha1, ha2,
                lt_of_le_of_ne ha4 hne_t.symm⟩
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by rw [htm]; exact h.2.2.2.2.2⟩
      refine ⟨1, iu, iv + 1, [⟨u, v, v', true⟩], hf1, rfl, le_rfl, ?_, ?_, ?_⟩
      · exact activeBridgeAt_of_strict_or_single_collinear hL_lt hR_lt hsep h2D
          hLL.1 hLR.1 hL_sub hR_sub hiu h1 hδ hgap
          (hsup_sub u v' (Or.inl rfl) (Or.inr (Or.inr rfl)) (by omega))
          (fun q hq hqu hqv' hcq ↦ by
            have hqv : q = v := by
              rcases hcol_sub u v' (Or.inl rfl) (Or.inr (Or.inr rfl)) (by omega)
                q hq hqu hqv' hcq with rfl | rfl | rfl
              · exact (hqu rfl).elim
              · rfl
              · exact (hqv' rfl).elim
            subst hqv
            have hDpos : 0 < cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[v]!)
                (dual2DEps ε₁ R[v']!) :=
              (h2D u v v' hu_lt hv_lt (hR_lt v' hv'R) huv.ne hv'_gt.ne (by omega)).2.mpr
                ((lexPos2Bool_eq_true _).mp hact)
            have hanti : cross2D (projT ε₁ ε₂ R[u]! (tstar + δ)) (projT ε₁ ε₂ R[v']! (tstar + δ))
                (projT ε₁ ε₂ R[v]! (tstar + δ)) =
                -cross2D (projT ε₁ ε₂ R[u]! (tstar + δ)) (projT ε₁ ε₂ R[v]! (tstar + δ))
                  (projT ε₁ ε₂ R[v']! (tstar + δ)) := by simp only [cross2D_eq]; ring
            rw [hanti, cross2D_projT]
            have hval : crossUZ ε₂ R[u]! R[v]! R[v']! = tstar *
                cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[v]!) (dual2DEps ε₁ R[v']!) := by
              rw [← htm, time3_eq, div_mul_cancel₀ _ hDpos.ne']
            rw [hval]; nlinarith)
      · intro _ _
        refine ⟨hsup_sub u v' (Or.inl rfl) (Or.inr (Or.inr rfl)) (by omega), ?_, ?_, ?_⟩
        · simp only [List.foldl_cons, List.foldl_nil]
          have hbr := bridge_cand4_list (H_L := H_L) (H_R := H_R)
            (fun a ha b hb ↦ hsep a (hL_sub a ha) b (hR_sub b hb)) (iu := iu) hiv
          rwa [getElem!_pos H_L iu hiu, getElem!_pos H_R (iv + 1) h1] at hbr
        · simp only [mergeMoviesLoopM_succ, hpick, TimeM.time_bind,
          TimeM.time_tick,
            List.singleton_append]; rfl
        · simp only [mergeMoviesLoopM_succ, hpick, TimeM.ret_bind,
          List.singleton_append]; rfl
      · intro e he; simp only [List.mem_singleton] at he; subst he
        exact ⟨bridge_event_valid_on_union hchain hU_lt h2D h3D (Finset.mem_union_left _ huL)
          (Finset.mem_union_right _ hvR) (Finset.mem_union_right _ hv'R) huv hv'_gt
          (Or.inl rfl) (Or.inr (Or.inl rfl)) huv (by rw [htm]; exact hweak),
          hact.symm, htm, hu_bd.2, (hR_bd v' hv'R).1⟩
  · -- No collinear point at `tstar`: `0` bridge steps, `ActiveBridgeAt` holds at `tstar + δ`!
    push Not at hex
    refine ⟨0, iu, iv, [], Nat.zero_le _, rfl, Nat.zero_le _, ?_, ?_, fun _ h ↦ by simp at h⟩
    · exact activeBridgeAt_of_strict_or_single_collinear hL_lt hR_lt hsep h2D
        hLL.1 hLR.1 hL_sub hR_sub hiu hiv hδ hgap hweak
        (fun q hq hqu hqv hcq ↦ (hex q hq hqu hqv hcq).elim)
    · intro _ _
      exact ⟨hweak, by simp, by simp; rfl, by simp; rfl⟩

end

end Papers.arxiv_2007_08123
