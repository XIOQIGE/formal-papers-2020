module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikołaj Bojańczyk, Edon Kelmendi, Rafał
   Stefański, Georg Zetzsche, "Extensions of $\omega$-Regular Languages", arXiv:2002.09393,
   https://arxiv.org/abs/2002.09393. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_09393.GridFormula
public import Papers.arxiv_2002_09393.MarkedLoopSoundness
public import Papers.arxiv_2002_09393.RowMatch

/-!
# Shifted Linearly Padded Grid Helpers for `markedLoopFormula`

This module provides arithmetic lemmas for shifted linearly padded computation grids and the
shifted row-step matching helper `padGrid_rowStepMatch_off` used in `MarkedLoopComplete`.

## Main results

* `Papers.arxiv_2002_09393.padGrid_rowStepMatch_off`: establishes `RowMatchSem` between
  consecutive selected rows on shifted linearly padded computation grids.
-/

public section

namespace Papers.arxiv_2002_09393

open Cslib Turing

/-! ### Shifted linearly padded grid arithmetic helpers -/

/-- Row-step arithmetic for `padCellPos`. -/
theorem padCellPos_row_step' {T W n : ℕ} (t : Fin T) :
    (if _ht : t.1 + 1 < T then padCellPos T W n (t.1 + 1) 0 else padFrameStart T W (n + 1)) =
      padCellPos T W n t.1 0 + W * (n + 2) := by
  split_ifs with ht
  · simp only [padCellPos_eq]; ring
  · have htT : t.1 + 1 = T := by have := t.2; omega
    have hmul : T * W * (n + 2) = (t.1 + 1) * W * (n + 2) :=
      congrArg (fun k ↦ k * W * (n + 2)) htT.symm
    rw [padFrameStart_succ, padCellPos_eq]
    rw [hmul]; ring

/-- Last-cell-of-frame step arithmetic for `padCellPos`. -/
theorem padCellPos_last_step' {T W n : ℕ} (t : Fin T) (j : Fin W)
    (ht : ¬ t.1 + 1 < T) (hj : ¬ j.1 + 1 < W) :
    padCellPos T W n t.1 j.1 + (n + 2) = padCellPos T W (n + 1) 0 0 := by
  have hjW : j.1 + 1 = W := by have := j.2; omega
  have htT : t.1 + 1 = T := by have := t.2; omega
  have h1 : (t.1 * W + j.1) * (n + 2) + (n + 2) = (t.1 * W + (j.1 + 1)) * (n + 2) := by ring
  have h2 : t.1 * W + (j.1 + 1) = (t.1 + 1) * W := by rw [hjW]; ring
  have h3 : (t.1 + 1) * W = T * W := congrArg (· * W) htT
  rw [padCellPos_eq, padCellPos_eq, padFrameStart_succ]
  rw [Nat.add_assoc, h1, h2, h3]; simp

/-- Row index identification from row bounds in `padCellPos`. -/
theorem padCellPos_row_eq_of_bounds' {T W m t₀ t' j' : ℕ} (hj' : j' < W)
    (h1 : padCellPos T W m t₀ 0 ≤ padCellPos T W m t' j')
    (h2 : padCellPos T W m t' j' < padCellPos T W m t₀ 0 + W * (m + 2)) :
    t' = t₀ := by
  simp only [padCellPos_eq] at h1 h2
  have h1' : (t₀ * W + 0) * (m + 2) ≤ (t' * W + j') * (m + 2) := Nat.le_of_add_le_add_left h1
  have h2a : padFrameStart T W m + (t' * W + j') * (m + 2) <
      padFrameStart T W m + (t₀ * W + W) * (m + 2) := by
    have hr : padFrameStart T W m + (t₀ * W + 0) * (m + 2) + W * (m + 2) =
        padFrameStart T W m + (t₀ * W + W) * (m + 2) := by ring
    rwa [← hr]
  have h2' : (t' * W + j') * (m + 2) < (t₀ * W + W) * (m + 2) := Nat.lt_of_add_lt_add_left h2a
  have hlin1 : t₀ * W ≤ t' * W + j' := by
    have := Nat.le_of_mul_le_mul_right h1' (by omega : 0 < m + 2); omega
  have hlin2 : t' * W + j' < t₀ * W + W := Nat.lt_of_mul_lt_mul_right h2'
  nlinarith

/-- Frame index identification for shifted `padCellPos`. -/
theorem padPos_frame_eq {T W off m n t j : ℕ} (hT : 1 ≤ T) (hW : 2 ≤ W)
    (ht : t < T) (hj : j < W)
    (h1 : off + padFrameStart T W n ≤ off + padCellPos T W m t j)
    (h2 : off + padCellPos T W m t j < off + padFrameStart T W (n + 1)) : m = n := by
  have hF := strictMono_padFrameStart hT hW
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have ha := padCellPos_lt_next (T := T) (W := W) (n := m) ht hj
    have hb := hF.monotone (show m + 1 ≤ n by omega); omega
  · have ha := hF.monotone (show n + 1 ≤ m by omega)
    have hb : padFrameStart T W m ≤ padCellPos T W m t j := padFrameStart_le_padCellPos T W m t j
    omega

/-- `orderEmbOfFin` on the image of a strictly monotone function on `Fin d`. -/
theorem orderEmbOfFin_image_strictMono {d : ℕ} {f : Fin d → ℕ}
    (hf : StrictMono f) (hcard : ((Finset.univ : Finset (Fin d)).image f).card = d) (j : Fin d) :
    ((Finset.univ : Finset (Fin d)).image f).orderEmbOfFin hcard j = f j := by
  let S := (Finset.univ : Finset (Fin d)).image f
  let emb : Fin d ↪o ℕ := OrderEmbedding.ofStrictMono f hf
  have huniq : S.orderEmbOfFin hcard = emb :=
    (Finset.orderEmbOfFin_unique' hcard
      (fun i ↦ Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)).symm
  exact congrArg (fun g : Fin d ↪o ℕ ↦ g j) huniq

/-- Uniform slice cardinality bound refutes `HasUnbCountBetween`. -/
theorem not_hasUnbCountBetween_of_slice_bdd' {A B : Set ℕ} {M : ℕ}
    (h : ∀ g₁ g₂, ConsecIn B g₁ g₂ → (sliceFinset A g₁ g₂).card ≤ M) :
    ¬ HasUnbCountBetween A B := by
  classical
  simp only [hasUnbCountBetween_iff, Classical.not_forall, not_exists, not_and, not_le]
  intro _
  refine ⟨M + 1, fun g₁ g₂ hcon ↦ ?_⟩
  have hle : ((Finset.Ioo g₁ g₂).filter
      (fun z ↦ @decide (z ∈ A) (Classical.propDecidable _))).card ≤
      (sliceFinset A g₁ g₂).card := by
    refine Finset.card_le_card fun z hz ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Ioo, decide_eq_true_eq] at hz
    exact mem_sliceFinset_iff.2 ⟨le_of_lt hz.1.1, hz.1.2, hz.2⟩
  have := h g₁ g₂ hcon
  omega

/-- Element access into `v.flatMap (tm0LetterBlock e)`. -/
theorem flatMap_tm0LetterBlock_getElem {α : Type} {k : ℕ} (_hk : 1 ≤ k)
    (e : α ≃ Fin k)
    (v : List α) (r : ℕ) (hr : r < v.length) (s : ℕ) (hs : s < k) :
    (v.flatMap (tm0LetterBlock e))[r * k + s]'(by
      rw [List.length_flatMap]
      have hsum : (v.map fun a ↦ (tm0LetterBlock e a).length).sum = v.length * k := by
        simp [length_tm0LetterBlock]
      rw [hsum]; nlinarith) = (tm0LetterBlock e (v[r]'hr))[s]'(by simp [hs]) := by
  induction v generalizing r with
  | nil => simp at hr
  | cons a rest ih =>
    cases r with
    | zero =>
      simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by simp [hs])]
    | succ r =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hge : (tm0LetterBlock e a).length ≤ (r + 1) * k + s := by
        rw [length_tm0LetterBlock]; nlinarith
      rw [List.getElem_append_right hge]
      have hidx : (r + 1) * k + s - (tm0LetterBlock e a).length = r * k + s := by
        rw [length_tm0LetterBlock, Nat.add_mul, one_mul]; omega
      have hlen : (rest.flatMap (tm0LetterBlock e)).length = rest.length * k := by
        rw [List.length_flatMap]; simp [length_tm0LetterBlock]
      have hget : (rest.flatMap (tm0LetterBlock e))[(r + 1) * k + s -
          (tm0LetterBlock e a).length]'(by rw [hlen]; simp at hr; nlinarith) =
          (rest.flatMap (tm0LetterBlock e))[r * k + s]'(by rw [hlen]; simp at hr; nlinarith) := by
        congr 1
      rw [hget]
      exact ih r (by simp at hr; omega)

/-! ### Shifted row-step matching helper -/

/-- Shifted row-step matching on linearly padded computation grids. -/
theorem padGrid_rowStepMatch_off {Γ Λ : Type} [Inhabited Λ]
    {T W off : ℕ} (hT : 1 ≤ T) (hW : 2 ≤ W)
    (M : TM0.Machine Γ Λ) (g : Fin T → Fin W → TMGridSym Γ Λ)
    (hTileG : ∀ (t : Fin T) (ht : t.1 + 1 < T) (c : Fin W) (hc : c.1 + 1 < W),
      tmTile M (g t c) (g t ⟨c.1 + 1, hc⟩) (g ⟨t.1 + 1, ht⟩ c) (g ⟨t.1 + 1, ht⟩ ⟨c.1 + 1, hc⟩))
    (H R C : Set ℕ) (lblSet : TMGridSym Γ Λ → Set ℕ)
    (hH_def : H = Set.range fun n ↦ off + padFrameStart T W n)
    (hR_def : R = {z | ∃ (n : ℕ) (t : Fin T), z = off + padCellPos T W n t.1 0})
    (hC_def : C = {z | ∃ (n : ℕ) (t : Fin T) (j : Fin W), z = off + padCellPos T W n t.1 j.1})
    (hlbl_def : ∀ s, lblSet s =
      {z | ∃ (n : ℕ) (t : Fin T) (j : Fin W), z = off + padCellPos T W n t.1 j.1 ∧ g t j = s})
    (hCinf : C.Infinite)
    (hconH : ∀ x y, ConsecIn H x y ↔
      ∃ n, x = off + padFrameStart T W n ∧ y = off + padFrameStart T W (n + 1))
    (hconR : ∀ x y, ConsecIn R x y ↔ ∃ (n : ℕ) (t : Fin T),
      x = off + padCellPos T W n t.1 0 ∧
      y = off + if _ht : t.1 + 1 < T then padCellPos T W n (t.1 + 1) 0
        else padFrameStart T W (n + 1))
    (hconC_step : ∀ (n : ℕ) (t : Fin T) (j : Fin W) (y : ℕ),
      ConsecIn C (off + padCellPos T W n t.1 j.1) y ↔ y = off + padCellPos T W n t.1 j.1 + (n + 2))
    (Fsub : Set ℕ) (hFsub : Fsub ⊆ H) (hFsub_inf : Fsub.Infinite)
    (SU : Set ℕ) (hSU : ValidNonLastRowSel H Fsub R SU) :
    ∃ EU ED, RowMatchSem Fsub
      {c | c ∈ C ∧ ∃ u u', u ∈ SU ∧ ConsecIn R u u' ∧ u ≤ c ∧ c < u'}
      {c | c ∈ C ∧ ∃ u u' u'', u ∈ SU ∧ ConsecIn R u u' ∧ ConsecIn R u' u'' ∧ u' ≤ c ∧ c < u''}
      C C EU ED lblSet lblSet (fun _ _ ↦ True) (tmTile M) := by
  classical
  have hF_strict : StrictMono (fun n ↦ off + padFrameStart T W n) := fun a b hab ↦
    Nat.add_lt_add_left (strictMono_padFrameStart hT hW hab) off
  rw [validNonLastRowSel_iff] at hSU
  have hex_idx : ∀ r, ∃ m, nthElem Fsub r = off + padFrameStart T W m := fun r ↦ by
    have hmem := hFsub (nthElem_mem hFsub_inf r)
    rw [hH_def] at hmem
    obtain ⟨m, hm⟩ := hmem
    exact ⟨m, hm.symm⟩
  choose idx hidx using hex_idx
  have hidx_strict : StrictMono idx := fun a b hab ↦
    hF_strict.lt_iff_lt.1 (by rw [← hidx a, ← hidx b]; exact strictMono_nthElem hFsub_inf hab)
  have hidx_ge : ∀ r, r ≤ idx r := hidx_strict.id_le
  have hex_t : ∀ r, ∃ t : Fin T, t.1 + 1 < T ∧ off + padCellPos T W (idx r) t.1 0 ∈ SU ∧
      ∀ u ∈ SU, off + padFrameStart T W (idx r) ≤ u →
        u < off + padFrameStart T W (idx r + 1) → u = off + padCellPos T W (idx r) t.1 0 := by
    intro r
    have hfmem : off + padFrameStart T W (idx r) ∈ Fsub := by
      rw [← hidx r]; exact nthElem_mem hFsub_inf r
    obtain ⟨u, hu1, hu2, huSU, huniq, r', hr'R, hur', hr'2⟩ :=
      hSU.2.2 _ _ ((hconH _ _).2 ⟨idx r, rfl, rfl⟩) hfmem
    obtain ⟨m, t, rfl⟩ : ∃ (m : ℕ) (t : Fin T), u = off + padCellPos T W m t.1 0 := by
      have := hSU.1 huSU; rwa [hR_def] at this
    have hmn : m = idx r := padPos_frame_eq hT hW t.2 (by omega) hu1 hu2
    subst hmn
    obtain ⟨m', t', rfl⟩ : ∃ (m' : ℕ) (t' : Fin T), r' = off + padCellPos T W m' t'.1 0 := by
      rwa [hR_def] at hr'R
    have hmn' : m' = idx r := padPos_frame_eq hT hW t'.2 (by omega)
      (le_trans hu1 (le_of_lt hur')) hr'2
    subst hmn'
    have ht1 : t.1 + 1 < T := by
      simp only [padCellPos_eq] at hur'
      have h1 := Nat.lt_of_add_lt_add_left (Nat.lt_of_add_lt_add_left hur')
      have h2 := Nat.lt_of_mul_lt_mul_right h1
      have : t.1 < t'.1 := by nlinarith
      have := t'.2; omega
    exact ⟨t, ht1, huSU, fun u' hu' h1 h2 ↦ huniq u' h1 h2 hu'⟩
  choose tSel htSel_lt htSel_mem htSel_uniq using hex_t
  let CU := {c | c ∈ C ∧ ∃ u u', u ∈ SU ∧ ConsecIn R u u' ∧ u ≤ c ∧ c < u'}
  let CD := {c | c ∈ C ∧ ∃ u u' u'', u ∈ SU ∧ ConsecIn R u u' ∧
    ConsecIn R u' u'' ∧ u' ≤ c ∧ c < u''}
  have hsub_frame : ∀ r m (tm : Fin T) (jm : Fin W),
      off + padFrameStart T W m ∈ Fsub →
      nthElem Fsub r ≤ off + padCellPos T W m tm.1 jm.1 →
      off + padCellPos T W m tm.1 jm.1 < nthElem Fsub (r + 1) → m = idx r := by
    intro r m tm jm hmFsub hc1 hc2
    rw [hidx r] at hc1; rw [hidx (r + 1)] at hc2
    have hge : idx r ≤ m := by
      by_contra hlt
      have ha := padCellPos_lt_next (T := T) (W := W) (n := m) tm.2 jm.2
      have hb := (strictMono_padFrameStart hT hW).monotone (show m + 1 ≤ idx r by omega); omega
    have hlt : m < idx (r + 1) := by
      by_contra hge2
      have ha := (strictMono_padFrameStart hT hW).monotone (show idx (r + 1) ≤ m by omega)
      have hb : padFrameStart T W m ≤ padCellPos T W m tm.1 jm.1 :=
        padFrameStart_le_padCellPos T W m tm.1 jm.1
      omega
    by_contra hne
    have hcon_fsub := (consecIn_iff Fsub _ _).1
      ((consecIn_iff_nthElem hFsub_inf _ _).2 ⟨r, rfl, rfl⟩)
    rw [hidx r, hidx (r + 1)] at hcon_fsub
    exact hcon_fsub.2.2.2 (off + padFrameStart T W m) (hF_strict (by omega)) (hF_strict hlt) hmFsub
  have hCU_slice : ∀ r,
      sliceFinset CU (nthElem Fsub r) (nthElem Fsub (r + 1)) =
        (Finset.univ : Finset (Fin W)).image
          fun j ↦ off + padCellPos T W (idx r) (tSel r).1 j.1 := by
    intro r
    have hidx_le : off + padFrameStart T W (idx r + 1) ≤ off + padFrameStart T W (idx (r + 1)) :=
      hF_strict.monotone (hidx_strict (Nat.lt_succ_self r))
    ext c
    simp only [mem_sliceFinset_iff, Set.mem_ofPred_eq, CU, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hc1, hc2, hcC, u, u', huSU, hcon', huc, hcu'⟩
      obtain ⟨m, tm, jm, rfl⟩ : ∃ (m : ℕ) (tm : Fin T) (jm : Fin W),
          c = off + padCellPos T W m tm.1 jm.1 := by rwa [hC_def] at hcC
      obtain ⟨g₁, g₂, hconH', hg₁Fsub, hg₁u, hug₂⟩ := hSU.2.1 u huSU
      obtain ⟨k', rfl, rfl⟩ := (hconH g₁ g₂).1 hconH'
      obtain ⟨k₂, tk', hu_eq, hu'_eq⟩ := (hconR u u').1 hcon'
      rw [hu_eq] at hg₁u hug₂ huc
      have hk_eq : k₂ = k' := padPos_frame_eq hT hW tk'.2 (by omega) hg₁u hug₂
      subst hk_eq
      have hu'_le : u' ≤ off + padFrameStart T W (k₂ + 1) := by
        rw [hu'_eq]; split_ifs with ht
        · exact Nat.add_le_add_left (le_of_lt (padCellPos_lt_next ht (by omega))) off
        · exact le_rfl
      have hmk : m = k₂ := padPos_frame_eq hT hW tm.2 jm.2 (le_trans hg₁u huc)
        (lt_of_lt_of_le hcu' hu'_le)
      subst hmk
      have hkr : m = idx r := hsub_frame r m tm jm hg₁Fsub hc1 hc2
      subst hkr
      have htk : tk' = tSel r := by
        have heq := htSel_uniq r _ (hu_eq ▸ huSU) hg₁u hug₂
        obtain ⟨_, ht, _⟩ := padCellPos_inj hT hW tk'.2 (by omega) (tSel r).2 (by omega)
          (Nat.add_left_cancel heq)
        exact Fin.ext ht
      subst htk
      rw [hu'_eq, padCellPos_row_step'] at hcu'
      have htm : tm.1 = (tSel r).1 :=
        padCellPos_row_eq_of_bounds' (T := T) jm.2 (Nat.le_of_add_le_add_left huc)
          (by omega)
      rw [htm]; exact ⟨jm, rfl⟩
    · rintro ⟨j, rfl⟩
      rw [hidx r, hidx (r + 1)]
      have ht1 := htSel_lt r
      refine ⟨Nat.add_le_add_left (padFrameStart_le_padCellPos _ _ _ _ _) off,
        lt_of_lt_of_le (Nat.add_lt_add_left (padCellPos_lt_next (tSel r).2 j.2) off) hidx_le,
        by rw [hC_def]; exact ⟨idx r, tSel r, j, rfl⟩,
        off + padCellPos T W (idx r) (tSel r).1 0,
        off + padCellPos T W (idx r) ((tSel r).1 + 1) 0,
        htSel_mem r, (hconR _ _).2 ⟨idx r, tSel r, rfl, by simp [ht1]⟩,
        by simp only [padCellPos_eq]; nlinarith,
        by simp only [padCellPos_eq]; have := j.2; nlinarith⟩
  have hCD_slice : ∀ r,
      sliceFinset CD (nthElem Fsub r) (nthElem Fsub (r + 1)) =
        (Finset.univ : Finset (Fin W)).image
          fun j ↦ off + padCellPos T W (idx r) ((tSel r).1 + 1) j.1 := by
    intro r
    have hidx_le : off + padFrameStart T W (idx r + 1) ≤ off + padFrameStart T W (idx (r + 1)) :=
      hF_strict.monotone (hidx_strict (Nat.lt_succ_self r))
    ext c
    simp only [mem_sliceFinset_iff, Set.mem_ofPred_eq, CD, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hc1, hc2, hcC, u, u', u'', huSU, hcon1, hcon2, hu'c, hcu''⟩
      obtain ⟨m, tm, jm, rfl⟩ : ∃ (m : ℕ) (tm : Fin T) (jm : Fin W),
          c = off + padCellPos T W m tm.1 jm.1 := by rwa [hC_def] at hcC
      obtain ⟨g₁, g₂, hconH', hg₁Fsub, hg₁u, hug₂⟩ := hSU.2.1 u huSU
      obtain ⟨k', rfl, rfl⟩ := (hconH g₁ g₂).1 hconH'
      obtain ⟨k₂, tk', rfl, rfl⟩ := (hconR u u').1 hcon1
      have hk_eq : k₂ = k' := padPos_frame_eq hT hW tk'.2 (by omega) hg₁u hug₂
      subst hk_eq
      have htk_lt : tk'.1 + 1 < T := by
        obtain ⟨u₁, hu₁1, hu₁2, hu₁SU, huniq₁, r', hr'R, hur', hr'2⟩ :=
          hSU.2.2 _ _ hconH' hg₁Fsub
        have hu_eq := huniq₁ _ hg₁u hug₂ huSU
        rw [← hu_eq] at hur'
        obtain ⟨m', t', rfl⟩ : ∃ (m' : ℕ) (t' : Fin T), r' = off + padCellPos T W m' t'.1 0 := by
          rwa [hR_def] at hr'R
        have hmk' : m' = k₂ := padPos_frame_eq hT hW t'.2 (by omega)
          (le_trans hg₁u (le_of_lt hur')) hr'2
        subst hmk'
        simp only [padCellPos_eq] at hur'
        have h1 := Nat.lt_of_add_lt_add_left (Nat.lt_of_add_lt_add_left hur')
        have h2 := Nat.lt_of_mul_lt_mul_right h1
        have : tk'.1 < t'.1 := by nlinarith
        have := t'.2; omega
      simp only [htk_lt, ↓reduceDIte] at hcon2 hu'c
      obtain ⟨k₃, tk₃, hu'eq, rfl⟩ := (hconR _ u'').1 hcon2
      obtain ⟨rfl, htk3_eq, _⟩ := padCellPos_inj hT hW htk_lt (by omega) tk₃.2 (by omega)
        (Nat.add_left_cancel hu'eq)
      have htk3 : tk₃ = ⟨tk'.1 + 1, htk_lt⟩ := Fin.ext htk3_eq.symm
      subst htk3
      have hu''_le : (off + if ht : tk'.1 + 1 + 1 < T then padCellPos T W k₂ (tk'.1 + 1 + 1) 0
          else padFrameStart T W (k₂ + 1)) ≤ off + padFrameStart T W (k₂ + 1) := by
        split_ifs with ht
        · exact Nat.add_le_add_left (le_of_lt (padCellPos_lt_next ht (by omega))) off
        · exact le_rfl
      dsimp only at hcu''
      have hmk : m = k₂ := padPos_frame_eq hT hW tm.2 jm.2
        (le_trans (Nat.add_le_add_left (padFrameStart_le_padCellPos _ _ _ _ _) off) hu'c)
        (lt_of_lt_of_le hcu'' hu''_le)
      subst hmk
      have hkr : m = idx r := hsub_frame r m tm jm hg₁Fsub hc1 hc2
      subst hkr
      have htk : tk' = tSel r := by
        have heq := htSel_uniq r _ huSU hg₁u hug₂
        obtain ⟨_, ht, _⟩ := padCellPos_inj hT hW tk'.2 (by omega) (tSel r).2 (by omega)
          (Nat.add_left_cancel heq)
        exact Fin.ext ht
      subst htk
      have hu''_val := padCellPos_row_step' (T := T) (W := W) (n := idx r) ⟨(tSel r).1 + 1, htk_lt⟩
      rw [hu''_val] at hcu''
      have htm : tm.1 = (tSel r).1 + 1 :=
        padCellPos_row_eq_of_bounds' (T := T) jm.2 (Nat.le_of_add_le_add_left hu'c)
          (by omega)
      rw [htm]; exact ⟨jm, rfl⟩
    · rintro ⟨j, rfl⟩
      rw [hidx r, hidx (r + 1)]
      have ht1 := htSel_lt r
      have hu''_val := padCellPos_row_step' (T := T) (W := W) (n := idx r) ⟨(tSel r).1 + 1, ht1⟩
      refine ⟨Nat.add_le_add_left (padFrameStart_le_padCellPos _ _ _ _ _) off,
        lt_of_lt_of_le (Nat.add_lt_add_left (padCellPos_lt_next ht1 j.2) off) hidx_le,
        by rw [hC_def]; exact ⟨idx r, ⟨(tSel r).1 + 1, ht1⟩, j, rfl⟩,
        off + padCellPos T W (idx r) (tSel r).1 0,
        off + padCellPos T W (idx r) ((tSel r).1 + 1) 0,
        off + if ht : (tSel r).1 + 1 + 1 < T then padCellPos T W (idx r) ((tSel r).1 + 1 + 1) 0
          else padFrameStart T W (idx r + 1),
        htSel_mem r, (hconR _ _).2 ⟨idx r, tSel r, rfl, by simp [ht1]⟩,
        (hconR _ _).2 ⟨idx r, ⟨(tSel r).1 + 1, ht1⟩, rfl, rfl⟩,
        by simp only [padCellPos_eq]; nlinarith,
        by rw [hu''_val]; simp only [padCellPos_eq]; have := j.2; nlinarith⟩
  have hCardU : ∀ r, (sliceFinset CU (nthElem Fsub r) (nthElem Fsub (r + 1))).card = W := fun r ↦ by
    rw [hCU_slice r, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦
      Fin.ext (padCellPos_inj hT hW (tSel r).2 j₁.2 (tSel r).2 j₂.2 (Nat.add_left_cancel h)).2.2),
      Finset.card_fin]
  have hCardD : ∀ r, (sliceFinset CD (nthElem Fsub r) (nthElem Fsub (r + 1))).card = W := fun r ↦ by
    rw [hCD_slice r, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦
      Fin.ext (padCellPos_inj hT hW (htSel_lt r) j₁.2 (htSel_lt r) j₂.2
        (Nat.add_left_cancel h)).2.2), Finset.card_fin]
  have hembU : ∀ r (j : Fin W),
      ((sliceFinset CU (nthElem Fsub r) (nthElem Fsub (r + 1))).orderEmbOfFin (hCardU r) j : ℕ) =
        off + padCellPos T W (idx r) (tSel r).1 j.1 := fun r j ↦ by
    have hst : StrictMono (fun i : Fin W ↦ off + padCellPos T W (idx r) (tSel r).1 i.1) :=
      fun a b hab ↦ by simp only [padCellPos_eq]; nlinarith [show a.1 < b.1 from hab]
    have heq := orderEmbOfFin_image_strictMono hst (by rw [← hCU_slice r]; exact hCardU r) j
    have hcast : ∀ {S₁ S₂ : Finset ℕ} (hS : S₁ = S₂) (hm₁ : S₁.card = W) (hm₂ : S₂.card = W),
        S₁.orderEmbOfFin hm₁ j = S₂.orderEmbOfFin hm₂ j := by
      intro S₁ S₂ hS hm₁ hm₂; subst hS; rfl
    exact (hcast (hCU_slice r) (hCardU r) _).trans heq
  have hembD : ∀ r (j : Fin W),
      ((sliceFinset CD (nthElem Fsub r) (nthElem Fsub (r + 1))).orderEmbOfFin (hCardD r) j : ℕ) =
        off + padCellPos T W (idx r) ((tSel r).1 + 1) j.1 := fun r j ↦ by
    have hst : StrictMono (fun i : Fin W ↦ off + padCellPos T W (idx r) ((tSel r).1 + 1) i.1) :=
      fun a b hab ↦ by simp only [padCellPos_eq]; nlinarith [show a.1 < b.1 from hab]
    have heq := orderEmbOfFin_image_strictMono hst (by rw [← hCD_slice r]; exact hCardD r) j
    have hcast : ∀ {S₁ S₂ : Finset ℕ} (hS : S₁ = S₂) (hm₁ : S₁.card = W) (hm₂ : S₂.card = W),
        S₁.orderEmbOfFin hm₁ j = S₂.orderEmbOfFin hm₂ j := by
      intro S₁ S₂ hS hm₁ hm₂; subst hS; rfl
    exact (hcast (hCD_slice r) (hCardD r) _).trans heq
  refine rowMatchSem_of_padded_frames (by omega) hFsub_inf hCinf hCinf
    (fun _ h ↦ (Set.mem_ofPred_eq ▸ h).1) (fun _ h ↦ (Set.mem_ofPred_eq ▸ h).1)
    hCardU hCardD ?_ ?_ ?_ ?_
  · intro r j
    rw [hembU r j, hembD r j]
    exact ⟨g (tSel r) j, g ⟨(tSel r).1 + 1, htSel_lt r⟩ j,
      by rw [hlbl_def]; exact ⟨idx r, tSel r, j, rfl, rfl⟩,
      by rw [hlbl_def]; exact ⟨idx r, ⟨(tSel r).1 + 1, htSel_lt r⟩, j, rfl, rfl⟩, trivial⟩
  · intro r j hj
    rw [hembU r ⟨j, by omega⟩, hembU r ⟨j + 1, hj⟩, hembD r ⟨j, by omega⟩, hembD r ⟨j + 1, hj⟩]
    exact ⟨g (tSel r) ⟨j, by omega⟩, g (tSel r) ⟨j + 1, hj⟩,
      g ⟨(tSel r).1 + 1, htSel_lt r⟩ ⟨j, by omega⟩, g ⟨(tSel r).1 + 1, htSel_lt r⟩ ⟨j + 1, hj⟩,
      by rw [hlbl_def]; exact ⟨idx r, tSel r, ⟨j, by omega⟩, rfl, rfl⟩,
      by rw [hlbl_def]; exact ⟨idx r, tSel r, ⟨j + 1, hj⟩, rfl, rfl⟩,
      by rw [hlbl_def]; exact ⟨idx r, ⟨(tSel r).1 + 1, htSel_lt r⟩, ⟨j, by omega⟩, rfl, rfl⟩,
      by rw [hlbl_def]; exact ⟨idx r, ⟨(tSel r).1 + 1, htSel_lt r⟩, ⟨j + 1, hj⟩, rfl, rfl⟩,
      hTileG (tSel r) (htSel_lt r) ⟨j, by omega⟩ hj⟩
  · intro r j y hcon
    rw [hembU r j] at hcon ⊢
    rw [(hconC_step (idx r) (tSel r) j y).1 hcon]
    have := hidx_ge r; omega
  · intro r j y hcon
    rw [hembD r j] at hcon ⊢
    rw [(hconC_step (idx r) ⟨(tSel r).1 + 1, htSel_lt r⟩ j y).1 hcon]
    dsimp only
    have := hidx_ge r; omega


/-- Monotonicity of `padCellPos` along row `0` (strict). -/
theorem padCellPos_row0_lt {T W n j₁ j₂ : ℕ} (h : j₁ < j₂) :
    padCellPos T W n 0 j₁ < padCellPos T W n 0 j₂ := by
  simp only [padCellPos_eq]; simp only [zero_mul, zero_add]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h (by omega)) _

/-- Monotonicity of `padCellPos` along row `0` (weak). -/
theorem padCellPos_row0_le {T W n j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    padCellPos T W n 0 j₁ ≤ padCellPos T W n 0 j₂ := by
  simp only [padCellPos_eq]; simp only [zero_mul, zero_add]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right (n + 2) h) _

/-- Any column `j < W` of row `0` lies strictly before `padFrameStart T W n + W * (n + 2)`. -/
theorem padCellPos_row0_lt_end {T W n j : ℕ} (h : j < W) :
    padCellPos T W n 0 j < padFrameStart T W n + W * (n + 2) := by
  simp only [padCellPos_eq]; simp only [zero_mul, zero_add]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h (by omega)) _

end Papers.arxiv_2002_09393
