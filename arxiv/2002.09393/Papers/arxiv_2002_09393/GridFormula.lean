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

public import Papers.arxiv_2002_09393.GridFormulaSoundness
import Papers.arxiv_2002_09393.RowMatch

/-!
# Completeness and Primitive Recursiveness of `localGridSentence`

This module completes the characterization of `localGridSentence M w` by constructing linearly
padded computation grids (`padFrameStart`, `padCellPos`) and applying `rowMatchSem_of_padded_frames`
to prove completeness (`holds_localGridSentence_of_hasValidTMGrid`), yielding the main equivalence
`holds_localGridSentence_iff` and primitive recursiveness of the universal halting reduction
`primrec_localGridSentence_univ`.

## Main definitions

* `Papers.arxiv_2002_09393.padFrameStart`, `Papers.arxiv_2002_09393.padCellPos`: linearly
  padded grid layout with spacing `n + 2` in frame `n`.

## Main results

* `Papers.arxiv_2002_09393.holds_localGridSentence_iff`:
  `(localGridSentence M w).Holds langU ↔ HasValidTMGrid M w`.
* `Papers.arxiv_2002_09393.primrec_localGridSentence`: `Primrec (localGridSentence M)` for any
  fixed finite-state `TM0` machine `M` over a `Primcodable` alphabet.
* `Papers.arxiv_2002_09393.primrec_localGridSentence_univ`:
  `Primrec (fun n ↦ localGridSentence Turing.TM0.Universal.M₀' (Turing.TM0.Universal.input n))`.
-/

public section

namespace Papers.arxiv_2002_09393

open Turing

/-! ### Completeness: `HasValidTMGrid M w → (localGridSentence M w).Holds langU` -/

/-- Starting position of the `n`-th linearly padded copy of a `T × W` grid. -/
def padFrameStart (T W : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => padFrameStart T W n + T * W * (n + 2)

/-- `padFrameStart` at frame `0` is `0`. -/
@[simp] theorem padFrameStart_zero (T W : ℕ) : padFrameStart T W 0 = 0 := by rfl

/-- Recurrence for `padFrameStart` at frame `n + 1`. -/
theorem padFrameStart_succ (T W n : ℕ) :
    padFrameStart T W (n + 1) = padFrameStart T W n + T * W * (n + 2) := by rfl

/-- `padFrameStart T W` is strictly monotone for `1 ≤ T` and `2 ≤ W`. -/
theorem strictMono_padFrameStart {T W : ℕ} (hT : 1 ≤ T) (hW : 2 ≤ W) :
    StrictMono (padFrameStart T W) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    have hpos : 0 < T * W * (n + 2) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    change padFrameStart T W n < padFrameStart T W n + T * W * (n + 2)
    omega

/-- Position of cell `(t, j)` inside the `n`-th linearly padded frame. -/
def padCellPos (T W n t j : ℕ) : ℕ :=
  padFrameStart T W n + (t * W + j) * (n + 2)

/-- Explicit arithmetic formula for `padCellPos`. -/
theorem padCellPos_eq (T W n t j : ℕ) :
    padCellPos T W n t j = padFrameStart T W n + (t * W + j) * (n + 2) := by rfl

/-- Every cell position lies at or after the start of its frame. -/
theorem padFrameStart_le_padCellPos (T W n t j : ℕ) :
    padFrameStart T W n ≤ padCellPos T W n t j :=
  Nat.le_add_right _ _

/-- Every cell of frame `n` lies strictly before frame `n + 1`. -/
theorem padCellPos_lt_next {T W n t j : ℕ} (ht : t < T) (hj : j < W) :
    padCellPos T W n t j < padFrameStart T W (n + 1) := by
  have h1 : t * W + j < T * W := by
    have : (t + 1) * W ≤ T * W := Nat.mul_le_mul_right W ht
    nlinarith
  have h2 : (t * W + j) * (n + 2) < T * W * (n + 2) :=
    Nat.mul_lt_mul_of_pos_right h1 (by omega)
  change padFrameStart T W n + (t * W + j) * (n + 2) <
    padFrameStart T W n + T * W * (n + 2)
  omega

/-- `padCellPos T W` is injective on valid `(n, t, j)` triples. -/
theorem padCellPos_inj {T W : ℕ} (hT : 1 ≤ T) (hW : 2 ≤ W)
    {n₁ n₂ t₁ t₂ j₁ j₂ : ℕ} (ht₁ : t₁ < T) (hj₁ : j₁ < W) (ht₂ : t₂ < T) (hj₂ : j₂ < W)
    (heq : padCellPos T W n₁ t₁ j₁ = padCellPos T W n₂ t₂ j₂) :
    n₁ = n₂ ∧ t₁ = t₂ ∧ j₁ = j₂ := by
  have h1 : padFrameStart T W n₁ ≤ padCellPos T W n₁ t₁ j₁ := Nat.le_add_right _ _
  have h2 : padCellPos T W n₁ t₁ j₁ < padFrameStart T W (n₁ + 1) := padCellPos_lt_next ht₁ hj₁
  have h3 : padFrameStart T W n₂ ≤ padCellPos T W n₂ t₂ j₂ := Nat.le_add_right _ _
  have h4 : padCellPos T W n₂ t₂ j₂ < padFrameStart T W (n₂ + 1) := padCellPos_lt_next ht₂ hj₂
  have hn : n₁ = n₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := (strictMono_padFrameStart hT hW).monotone (show n₁ + 1 ≤ n₂ by omega); omega
    · have := (strictMono_padFrameStart hT hW).monotone (show n₂ + 1 ≤ n₁ by omega); omega
  subst hn
  have hmul : (t₁ * W + j₁) * (n₁ + 2) = (t₂ * W + j₂) * (n₁ + 2) := by
    unfold padCellPos at heq; omega
  have hlin : t₁ * W + j₁ = t₂ * W + j₂ := Nat.eq_of_mul_eq_mul_right (by omega) hmul
  have ht : t₁ = t₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (t₁ + 1) * W ≤ t₂ * W := Nat.mul_le_mul_right W hlt; nlinarith
    · have : (t₂ + 1) * W ≤ t₁ * W := Nat.mul_le_mul_right W hgt; nlinarith
  subst ht
  exact ⟨rfl, rfl, by omega⟩

private theorem padCellPos_row_step {T W n : ℕ} (t : Fin T) :
    (if _ht : t.1 + 1 < T then padCellPos T W n (t.1 + 1) 0 else padFrameStart T W (n + 1)) =
      padCellPos T W n t.1 0 + W * (n + 2) := by
  split_ifs with ht
  · unfold padCellPos; ring
  · have htT : t.1 + 1 = T := by have := t.2; omega
    have hmul : T * W * (n + 2) = (t.1 + 1) * W * (n + 2) :=
      congrArg (fun k ↦ k * W * (n + 2)) htT.symm
    change padFrameStart T W n + T * W * (n + 2) =
      padFrameStart T W n + (t.1 * W + 0) * (n + 2) + W * (n + 2)
    rw [hmul]; ring

private theorem padCellPos_last_step {T W n : ℕ} (t : Fin T) (j : Fin W)
    (ht : ¬ t.1 + 1 < T) (hj : ¬ j.1 + 1 < W) :
    padCellPos T W n t.1 j.1 + (n + 2) = padCellPos T W (n + 1) 0 0 := by
  have hjW : j.1 + 1 = W := by have := j.2; omega
  have htT : t.1 + 1 = T := by have := t.2; omega
  have h1 : (t.1 * W + j.1) * (n + 2) + (n + 2) = (t.1 * W + (j.1 + 1)) * (n + 2) := by ring
  have h2 : t.1 * W + (j.1 + 1) = (t.1 + 1) * W := by rw [hjW]; ring
  have h3 : (t.1 + 1) * W = T * W := congrArg (· * W) htT
  change padFrameStart T W n + (t.1 * W + j.1) * (n + 2) + (n + 2) =
    padFrameStart T W n + T * W * (n + 2) + (0 * W + 0) * (n + 1 + 2)
  rw [Nat.add_assoc, h1, h2, h3]
  simp

private theorem padCellPos_row_eq_of_bounds {T W m t₀ t' j' : ℕ} (hj' : j' < W)
    (h1 : padCellPos T W m t₀ 0 ≤ padCellPos T W m t' j')
    (h2 : padCellPos T W m t' j' < padCellPos T W m t₀ 0 + W * (m + 2)) :
    t' = t₀ := by
  unfold padCellPos at h1 h2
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

private theorem padGrid_rowStepMatch {Γ Λ : Type} [Inhabited Λ]
    {T W : ℕ} (hT : 1 ≤ T) (hW : 2 ≤ W)
    (M : TM0.Machine Γ Λ) (g : Fin T → Fin W → TMGridSym Γ Λ)
    (hTileG : ∀ (t : Fin T) (ht : t.1 + 1 < T) (c : Fin W) (hc : c.1 + 1 < W),
      tmTile M (g t c) (g t ⟨c.1 + 1, hc⟩) (g ⟨t.1 + 1, ht⟩ c) (g ⟨t.1 + 1, ht⟩ ⟨c.1 + 1, hc⟩))
    (F R C : Set ℕ) (lblSet : TMGridSym Γ Λ → Set ℕ)
    (hF_def : F = Set.range (padFrameStart T W))
    (hR_def : R = {z | ∃ (n : ℕ) (t : Fin T), z = padCellPos T W n t.1 0})
    (hC_def : C = {z | ∃ (n : ℕ) (t : Fin T) (j : Fin W), z = padCellPos T W n t.1 j.1})
    (hlbl_def : ∀ s, lblSet s =
      {z | ∃ (n : ℕ) (t : Fin T) (j : Fin W), z = padCellPos T W n t.1 j.1 ∧ g t j = s})
    (hCinf : C.Infinite)
    (hconF : ∀ x y, ConsecIn F x y ↔ ∃ n, x = padFrameStart T W n ∧ y = padFrameStart T W (n + 1))
    (hconR : ∀ x y, ConsecIn R x y ↔ ∃ (n : ℕ) (t : Fin T),
      x = padCellPos T W n t.1 0 ∧
      y = if _ht : t.1 + 1 < T then padCellPos T W n (t.1 + 1) 0 else padFrameStart T W (n + 1))
    (hconC_step : ∀ (n : ℕ) (t : Fin T) (j : Fin W) (y : ℕ),
      ConsecIn C (padCellPos T W n t.1 j.1) y ↔ y = padCellPos T W n t.1 j.1 + (n + 2))
    (Fsub : Set ℕ) (hFsub : Fsub ⊆ F) (hFsub_inf : Fsub.Infinite)
    (SU : Set ℕ) (hSU : ValidNonLastRowSel F Fsub R SU) :
    ∃ EU ED, RowMatchSem Fsub
      {c | c ∈ C ∧ ∃ u u', u ∈ SU ∧ ConsecIn R u u' ∧ u ≤ c ∧ c < u'}
      {c | c ∈ C ∧ ∃ u u' u'', u ∈ SU ∧ ConsecIn R u u' ∧ ConsecIn R u' u'' ∧ u' ≤ c ∧ c < u''}
      C C EU ED lblSet lblSet (fun _ _ ↦ True) (tmTile M) := by
  classical
  have hF_strict : StrictMono (padFrameStart T W) := strictMono_padFrameStart hT hW
  rw [validNonLastRowSel_iff] at hSU
  have hex_idx : ∀ r, ∃ m, nthElem Fsub r = padFrameStart T W m := fun r ↦ by
    have hmem := hFsub (nthElem_mem hFsub_inf r)
    rw [hF_def] at hmem
    obtain ⟨m, hm⟩ := hmem
    exact ⟨m, hm.symm⟩
  choose idx hidx using hex_idx
  have hidx_strict : StrictMono idx := fun a b hab ↦
    hF_strict.lt_iff_lt.1 (by rw [← hidx a, ← hidx b]; exact strictMono_nthElem hFsub_inf hab)
  have hidx_ge : ∀ r, r ≤ idx r := hidx_strict.id_le
  have hex_t : ∀ r, ∃ t : Fin T, t.1 + 1 < T ∧ padCellPos T W (idx r) t.1 0 ∈ SU ∧
      ∀ u ∈ SU, padFrameStart T W (idx r) ≤ u → u < padFrameStart T W (idx r + 1) →
        u = padCellPos T W (idx r) t.1 0 := by
    intro r
    have hfmem : padFrameStart T W (idx r) ∈ Fsub := by
      rw [← hidx r]; exact nthElem_mem hFsub_inf r
    obtain ⟨u, hu1, hu2, huSU, huniq, r', hr'R, hur', hr'2⟩ :=
      hSU.2.2 _ _ ((hconF _ _).2 ⟨idx r, rfl, rfl⟩) hfmem
    obtain ⟨m, t, rfl⟩ : ∃ (m : ℕ) (t : Fin T), u = padCellPos T W m t.1 0 := by
      have := hSU.1 huSU; rwa [hR_def] at this
    have hmn : m = idx r := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · have ha := padCellPos_lt_next (T := T) (W := W) (n := m) t.2 (show 0 < W by omega)
        have hb := hF_strict.monotone (show m + 1 ≤ idx r by omega); omega
      · have ha := hF_strict.monotone (show idx r + 1 ≤ m by omega)
        have hb : padFrameStart T W m ≤ padCellPos T W m t.1 0 := Nat.le_add_right _ _
        omega
    subst hmn
    obtain ⟨m', t', rfl⟩ : ∃ (m' : ℕ) (t' : Fin T), r' = padCellPos T W m' t'.1 0 := by
      rwa [hR_def] at hr'R
    have hmn' : m' = idx r := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · have ha := padCellPos_lt_next (T := T) (W := W) (n := m') t'.2 (show 0 < W by omega)
        have hb := hF_strict.monotone (show m' + 1 ≤ idx r by omega); omega
      · have ha := hF_strict.monotone (show idx r + 1 ≤ m' by omega)
        have hb : padFrameStart T W m' ≤ padCellPos T W m' t'.1 0 := Nat.le_add_right _ _
        omega
    subst hmn'
    have ht1 : t.1 + 1 < T := by
      unfold padCellPos at hur'
      have h1 := Nat.lt_of_add_lt_add_left hur'
      have h2 := Nat.lt_of_mul_lt_mul_right h1
      have : t.1 < t'.1 := by nlinarith
      have := t'.2; omega
    exact ⟨t, ht1, huSU, fun u' hu' h1 h2 ↦ huniq u' h1 h2 hu'⟩
  choose tSel htSel_lt htSel_mem htSel_uniq using hex_t
  let CU := {c | c ∈ C ∧ ∃ u u', u ∈ SU ∧ ConsecIn R u u' ∧ u ≤ c ∧ c < u'}
  let CD := {c | c ∈ C ∧ ∃ u u' u'', u ∈ SU ∧ ConsecIn R u u' ∧
    ConsecIn R u' u'' ∧ u' ≤ c ∧ c < u''}
  have hCU_slice : ∀ r,
      sliceFinset CU (nthElem Fsub r) (nthElem Fsub (r + 1)) =
        (Finset.univ : Finset (Fin W)).image fun j ↦ padCellPos T W (idx r) (tSel r).1 j.1 := by
    intro r
    have hidx_le : padFrameStart T W (idx r + 1) ≤ padFrameStart T W (idx (r + 1)) :=
      hF_strict.monotone (hidx_strict (Nat.lt_succ_self r))
    ext c
    simp only [mem_sliceFinset_iff, Set.mem_ofPred_eq, CU, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hc1, hc2, hcC, u, u', huSU, hcon', huc, hcu'⟩
      obtain ⟨m, tm, jm, rfl⟩ : ∃ (m : ℕ) (tm : Fin T) (jm : Fin W),
          c = padCellPos T W m tm.1 jm.1 := by rwa [hC_def] at hcC
      obtain ⟨g₁, g₂, hconF', hg₁Fsub, hg₁u, hug₂⟩ := hSU.2.1 u huSU
      obtain ⟨k', rfl, rfl⟩ := (hconF g₁ g₂).1 hconF'
      obtain ⟨k₂, tk', hu_eq, hu'_eq⟩ := (hconR u u').1 hcon'
      have hk_eq : k₂ = k' := by
        rw [hu_eq] at hg₁u hug₂
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have ha := padCellPos_lt_next (T := T) (W := W) (n := k₂) tk'.2 (show 0 < W by omega)
          have hb := hF_strict.monotone (show k₂ + 1 ≤ k' by omega); omega
        · have ha := hF_strict.monotone (show k' + 1 ≤ k₂ by omega)
          have hb : padFrameStart T W k₂ ≤ padCellPos T W k₂ tk'.1 0 := Nat.le_add_right _ _
          omega
      rcases hk_eq with rfl
      have hu'_le : u' ≤ padFrameStart T W (k₂ + 1) := by
        rw [hu'_eq]
        split_ifs with ht
        · exact le_of_lt (padCellPos_lt_next ht (by omega))
        · exact le_rfl
      have hmk : m = k₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have ha := padCellPos_lt_next (T := T) (W := W) (n := m) tm.2 jm.2
          have hb := hF_strict.monotone (show m + 1 ≤ k₂ by omega)
          have hc : padFrameStart T W k₂ ≤ padCellPos T W k₂ (tk'.1 + 1) 0 := Nat.le_add_right _ _
          omega
        · have ha := hF_strict.monotone (show k₂ + 1 ≤ m by omega)
          have hb : padFrameStart T W m ≤ padCellPos T W m tm.1 jm.1 := Nat.le_add_right _ _
          omega
      rcases hmk with rfl
      have hkr : m = idx r := by
        rw [hidx r] at hc1
        rw [hidx (r + 1)] at hc2
        have hge : idx r ≤ m := by
          by_contra hlt
          have ha := padCellPos_lt_next (T := T) (W := W) (n := m) tm.2 jm.2
          have hb := hF_strict.monotone (show m + 1 ≤ idx r by omega); omega
        have hlt : m < idx (r + 1) := by
          by_contra hge2
          have ha := hF_strict.monotone (show idx (r + 1) ≤ m by omega)
          have hb : padFrameStart T W m ≤ padCellPos T W m tm.1 jm.1 := Nat.le_add_right _ _
          omega
        by_contra hne
        have hcon_fsub := (consecIn_iff Fsub _ _).1
          ((consecIn_iff_nthElem hFsub_inf _ _).2 ⟨r, rfl, rfl⟩)
        rw [hidx r, hidx (r + 1)] at hcon_fsub
        exact hcon_fsub.2.2.2 (padFrameStart T W m)
          (hF_strict (by omega)) (hF_strict hlt) hg₁Fsub
      subst hkr
      have htk : tk' = tSel r := by
        have heq := htSel_uniq r u huSU hg₁u hug₂
        rw [hu_eq] at heq
        obtain ⟨_, ht, _⟩ := padCellPos_inj hT hW tk'.2 (by omega) (tSel r).2 (by omega) heq
        exact Fin.ext ht
      subst htk
      rw [hu_eq] at huc
      rw [hu'_eq, padCellPos_row_step] at hcu'
      have htm : tm.1 = (tSel r).1 := padCellPos_row_eq_of_bounds jm.2 huc hcu'
      rw [htm]
      exact ⟨jm, rfl⟩
    · rintro ⟨j, rfl⟩
      rw [hidx r, hidx (r + 1)]
      have ht1 := htSel_lt r
      refine ⟨Nat.le_add_right _ _,
        lt_of_lt_of_le (padCellPos_lt_next (tSel r).2 j.2) hidx_le,
        by rw [hC_def]; exact ⟨idx r, tSel r, j, rfl⟩,
        padCellPos T W (idx r) (tSel r).1 0, padCellPos T W (idx r) ((tSel r).1 + 1) 0,
        htSel_mem r, (hconR _ _).2 ⟨idx r, tSel r, rfl, by simp [ht1]⟩,
        by unfold padCellPos; nlinarith,
        by unfold padCellPos; have := j.2; nlinarith⟩
  have hCD_slice : ∀ r,
      sliceFinset CD (nthElem Fsub r) (nthElem Fsub (r + 1)) =
        (Finset.univ : Finset (Fin W)).image
          fun j ↦ padCellPos T W (idx r) ((tSel r).1 + 1) j.1 := by
    intro r
    have hidx_le : padFrameStart T W (idx r + 1) ≤ padFrameStart T W (idx (r + 1)) :=
      hF_strict.monotone (hidx_strict (Nat.lt_succ_self r))
    ext c
    simp only [mem_sliceFinset_iff, Set.mem_ofPred_eq, CD, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hc1, hc2, hcC, u, u', u'', huSU, hcon1, hcon2, hu'c, hcu''⟩
      obtain ⟨m, tm, jm, rfl⟩ : ∃ (m : ℕ) (tm : Fin T) (jm : Fin W),
          c = padCellPos T W m tm.1 jm.1 := by rwa [hC_def] at hcC
      obtain ⟨g₁, g₂, hconF', hg₁Fsub, hg₁u, hug₂⟩ := hSU.2.1 u huSU
      obtain ⟨k', rfl, rfl⟩ := (hconF g₁ g₂).1 hconF'
      obtain ⟨k₂, tk', rfl, rfl⟩ := (hconR u u').1 hcon1
      have hk_eq : k₂ = k' := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have ha := padCellPos_lt_next (T := T) (W := W) (n := k₂) tk'.2 (show 0 < W by omega)
          have hb := hF_strict.monotone (show k₂ + 1 ≤ k' by omega); omega
        · have ha := hF_strict.monotone (show k' + 1 ≤ k₂ by omega)
          have hb : padFrameStart T W k₂ ≤ padCellPos T W k₂ tk'.1 0 := Nat.le_add_right _ _
          omega
      rcases hk_eq with rfl
      have htk_lt : tk'.1 + 1 < T := by
        obtain ⟨u₁, hu₁1, hu₁2, hu₁SU, huniq₁, r', hr'R, hur', hr'2⟩ :=
          hSU.2.2 _ _ hconF' hg₁Fsub
        have hu_eq : padCellPos T W k₂ tk'.1 0 = u₁ := huniq₁ _ hg₁u hug₂ huSU
        rw [← hu_eq] at hur'
        obtain ⟨m', t', rfl⟩ : ∃ (m' : ℕ) (t' : Fin T), r' = padCellPos T W m' t'.1 0 := by
          rwa [hR_def] at hr'R
        have hmk' : m' = k₂ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt' | hgt'
          · have ha := padCellPos_lt_next (T := T) (W := W) (n := m') t'.2 (show 0 < W by omega)
            have hb := hF_strict.monotone (show m' + 1 ≤ k₂ by omega); omega
          · have ha := hF_strict.monotone (show k₂ + 1 ≤ m' by omega)
            have hb : padFrameStart T W m' ≤ padCellPos T W m' t'.1 0 := Nat.le_add_right _ _
            omega
        rcases hmk' with rfl
        unfold padCellPos at hur'
        have h1 := Nat.lt_of_add_lt_add_left hur'
        have h2 := Nat.lt_of_mul_lt_mul_right h1
        have : tk'.1 < t'.1 := by nlinarith
        have := t'.2; omega
      simp only [htk_lt, ↓reduceDIte] at hcon2 hu'c
      obtain ⟨k₃, tk₃, hu'eq, rfl⟩ := (hconR _ u'').1 hcon2
      obtain ⟨rfl, htk3_eq, _⟩ :=
        padCellPos_inj hT hW htk_lt (by omega) tk₃.2 (by omega) hu'eq
      have htk3 : tk₃ = ⟨tk'.1 + 1, htk_lt⟩ := Fin.ext htk3_eq.symm
      subst htk3
      have hu''_le : (if ht : tk'.1 + 1 + 1 < T then padCellPos T W k₂ (tk'.1 + 1 + 1) 0
          else padFrameStart T W (k₂ + 1)) ≤ padFrameStart T W (k₂ + 1) := by
        split_ifs with ht
        · exact le_of_lt (padCellPos_lt_next ht (by omega))
        · exact le_rfl
      dsimp only at hcu''
      have hmk : m = k₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have ha := padCellPos_lt_next (T := T) (W := W) (n := m) tm.2 jm.2
          have hb := hF_strict.monotone (show m + 1 ≤ k₂ by omega)
          have hc : padFrameStart T W k₂ ≤ padCellPos T W k₂ (tk'.1 + 1) 0 := Nat.le_add_right _ _
          omega
        · have ha := hF_strict.monotone (show k₂ + 1 ≤ m by omega)
          have hb : padFrameStart T W m ≤ padCellPos T W m tm.1 jm.1 := Nat.le_add_right _ _
          omega
      rcases hmk with rfl
      have hkr : m = idx r := by
        rw [hidx r] at hc1
        rw [hidx (r + 1)] at hc2
        have hge : idx r ≤ m := by
          by_contra hlt
          have ha := padCellPos_lt_next (T := T) (W := W) (n := m) tm.2 jm.2
          have hb := hF_strict.monotone (show m + 1 ≤ idx r by omega); omega
        have hlt : m < idx (r + 1) := by
          by_contra hge2
          have ha := hF_strict.monotone (show idx (r + 1) ≤ m by omega)
          have hb : padFrameStart T W m ≤ padCellPos T W m tm.1 jm.1 := Nat.le_add_right _ _
          omega
        by_contra hne
        have hcon_fsub := (consecIn_iff Fsub _ _).1
          ((consecIn_iff_nthElem hFsub_inf _ _).2 ⟨r, rfl, rfl⟩)
        rw [hidx r, hidx (r + 1)] at hcon_fsub
        exact hcon_fsub.2.2.2 (padFrameStart T W m)
          (hF_strict (by omega)) (hF_strict hlt) hg₁Fsub
      subst hkr
      have htk : tk' = tSel r := by
        have heq := htSel_uniq r _ huSU hg₁u hug₂
        obtain ⟨_, ht, _⟩ := padCellPos_inj hT hW tk'.2 (by omega) (tSel r).2 (by omega) heq
        exact Fin.ext ht
      subst htk
      have hu''_val : (if ht : (tSel r).1 + 1 + 1 < T then
          padCellPos T W (idx r) ((tSel r).1 + 1 + 1) 0 else padFrameStart T W (idx r + 1)) =
          padCellPos T W (idx r) ((tSel r).1 + 1) 0 + W * (idx r + 2) :=
        padCellPos_row_step ⟨(tSel r).1 + 1, htk_lt⟩
      rw [hu''_val] at hcu''
      have htm : tm.1 = (tSel r).1 + 1 := padCellPos_row_eq_of_bounds jm.2 hu'c hcu''
      rw [htm]
      exact ⟨jm, rfl⟩
    · rintro ⟨j, rfl⟩
      rw [hidx r, hidx (r + 1)]
      have ht1 := htSel_lt r
      have hu''_val : (if ht : (tSel r).1 + 1 + 1 < T then
          padCellPos T W (idx r) ((tSel r).1 + 1 + 1) 0 else padFrameStart T W (idx r + 1)) =
          padCellPos T W (idx r) ((tSel r).1 + 1) 0 + W * (idx r + 2) :=
        padCellPos_row_step ⟨(tSel r).1 + 1, ht1⟩
      refine ⟨Nat.le_add_right _ _,
        lt_of_lt_of_le (padCellPos_lt_next ht1 j.2) hidx_le,
        by rw [hC_def]; exact ⟨idx r, ⟨(tSel r).1 + 1, ht1⟩, j, rfl⟩,
        padCellPos T W (idx r) (tSel r).1 0, padCellPos T W (idx r) ((tSel r).1 + 1) 0,
        if ht : (tSel r).1 + 1 + 1 < T then padCellPos T W (idx r) ((tSel r).1 + 1 + 1) 0
          else padFrameStart T W (idx r + 1),
        htSel_mem r, (hconR _ _).2 ⟨idx r, tSel r, rfl, by simp [ht1]⟩,
        (hconR _ _).2 ⟨idx r, ⟨(tSel r).1 + 1, ht1⟩, rfl, rfl⟩,
        by unfold padCellPos; nlinarith,
        by rw [hu''_val]; unfold padCellPos; have := j.2; nlinarith⟩
  have hmono_row : ∀ (m t0 : ℕ), StrictMono (fun j : Fin W ↦ padCellPos T W m t0 j.1) := by
    intro m t0 a b hab
    unfold padCellPos
    have : a.1 < b.1 := hab
    nlinarith
  have hCardU : ∀ r, (sliceFinset CU (nthElem Fsub r) (nthElem Fsub (r + 1))).card = W := by
    intro r; rw [hCU_slice r, Finset.card_image_of_injective _ (hmono_row _ _).injective,
      Finset.card_univ, Fintype.card_fin]
  have hCardD : ∀ r, (sliceFinset CD (nthElem Fsub r) (nthElem Fsub (r + 1))).card = W := by
    intro r; rw [hCD_slice r, Finset.card_image_of_injective _ (hmono_row _ _).injective,
      Finset.card_univ, Fintype.card_fin]
  have hembU : ∀ r (j : Fin W),
      ((sliceFinset CU (nthElem Fsub r) (nthElem Fsub (r + 1))).orderEmbOfFin (hCardU r) j : ℕ) =
        padCellPos T W (idx r) (tSel r).1 j.1 := by
    intro r j
    let e : Fin W ↪o ℕ := OrderEmbedding.ofStrictMono
      (fun j : Fin W ↦ padCellPos T W (idx r) (tSel r).1 j.1) (hmono_row _ _)
    have hrange : Set.range e =
        (sliceFinset CU (nthElem Fsub r) (nthElem Fsub (r + 1)) : Set ℕ) := by
      rw [hCU_slice r]; ext z; simp [e]
    have heq := Finset.orderEmbOfFin_unique (hCardU r)
      (fun i ↦ by rw [← Finset.mem_coe, ← hrange]; exact ⟨i, rfl⟩) e.strictMono
    exact congrFun heq.symm j
  have hembD : ∀ r (j : Fin W),
      ((sliceFinset CD (nthElem Fsub r) (nthElem Fsub (r + 1))).orderEmbOfFin (hCardD r) j : ℕ) =
        padCellPos T W (idx r) ((tSel r).1 + 1) j.1 := by
    intro r j
    let e : Fin W ↪o ℕ := OrderEmbedding.ofStrictMono
      (fun j : Fin W ↦ padCellPos T W (idx r) ((tSel r).1 + 1) j.1) (hmono_row _ _)
    have hrange : Set.range e =
        (sliceFinset CD (nthElem Fsub r) (nthElem Fsub (r + 1)) : Set ℕ) := by
      rw [hCD_slice r]; ext z; simp [e]
    have heq := Finset.orderEmbOfFin_unique (hCardD r)
      (fun i ↦ by rw [← Finset.mem_coe, ← hrange]; exact ⟨i, rfl⟩) e.strictMono
    exact congrFun heq.symm j
  refine rowMatchSem_of_padded_frames (by omega : 1 ≤ W) hFsub_inf hCinf hCinf
    (fun _ h ↦ h.1) (fun _ h ↦ h.1) hCardU hCardD ?_ ?_ ?_ ?_
  · intro r j
    rw [hembU r j, hembD r j]
    exact ⟨g (tSel r) j, g ⟨(tSel r).1 + 1, htSel_lt r⟩ j,
      by rw [hlbl_def]; exact ⟨idx r, tSel r, j, rfl, rfl⟩,
      by rw [hlbl_def]; exact ⟨idx r, ⟨(tSel r).1 + 1, htSel_lt r⟩, j, rfl, rfl⟩, trivial⟩
  · intro r j hj
    rw [hembU r ⟨j, by omega⟩, hembU r ⟨j + 1, hj⟩, hembD r ⟨j, by omega⟩, hembD r ⟨j + 1, hj⟩]
    exact ⟨g (tSel r) ⟨j, by omega⟩, g (tSel r) ⟨j + 1, hj⟩,
      g ⟨(tSel r).1 + 1, htSel_lt r⟩ ⟨j, by omega⟩,
      g ⟨(tSel r).1 + 1, htSel_lt r⟩ ⟨j + 1, hj⟩,
      by rw [hlbl_def]; exact ⟨idx r, tSel r, ⟨j, by omega⟩, rfl, rfl⟩,
      by rw [hlbl_def]; exact ⟨idx r, tSel r, ⟨j + 1, hj⟩, rfl, rfl⟩,
      by rw [hlbl_def]; exact ⟨idx r, ⟨(tSel r).1 + 1, htSel_lt r⟩, ⟨j, by omega⟩, rfl, rfl⟩,
      by rw [hlbl_def]; exact ⟨idx r, ⟨(tSel r).1 + 1, htSel_lt r⟩, ⟨j + 1, hj⟩, rfl, rfl⟩,
      hTileG (tSel r) (htSel_lt r) ⟨j, by omega⟩ hj⟩
  · intro r j y hcon
    rw [hembU r j] at hcon ⊢
    have hy := (hconC_step (idx r) (tSel r) j y).1 hcon
    have := hidx_ge r; omega
  · intro r j y hcon
    rw [hembD r j] at hcon ⊢
    have hy := (hconC_step (idx r) ⟨(tSel r).1 + 1, htSel_lt r⟩ j y).1 hcon
    dsimp only at hy
    have := hidx_ge r; omega

private theorem holds_localGridSentence_of_hasValidTMGrid {Γ Λ : Type}
    [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (w : List Γ)
    (hGrid : HasValidTMGrid M w) :
    (localGridSentence M w).Holds langU := by
  classical
  obtain ⟨T, W, g, hValid⟩ := (hasValidTMGrid_iff M w).1 hGrid
  obtain ⟨hT, hW, hInitG, hLeftG, hRightG, hHorizG, hTileG, hHaltG⟩ :=
    (isValidTMGrid_iff M w g).1 hValid
  let F : Set ℕ := Set.range (padFrameStart T W)
  let R : Set ℕ := {z | ∃ (n : ℕ) (t : Fin T), z = padCellPos T W n t.1 0}
  let C : Set ℕ := {z | ∃ (n : ℕ) (t : Fin T) (j : Fin W), z = padCellPos T W n t.1 j.1}
  let lblSet : TMGridSym Γ Λ → Set ℕ := fun s ↦
    {z | ∃ (n : ℕ) (t : Fin T) (j : Fin W), z = padCellPos T W n t.1 j.1 ∧ g t j = s}
  have hF_strict := strictMono_padFrameStart hT hW
  have hFinf : F.Infinite := Set.infinite_range_of_injective hF_strict.injective
  have hFR : F ⊆ R := by
    rintro z ⟨n, rfl⟩
    exact ⟨n, ⟨0, by omega⟩, by simp [padCellPos]⟩
  have hRC : R ⊆ C := by
    rintro z ⟨n, t, rfl⟩
    exact ⟨n, t, ⟨0, by omega⟩, rfl⟩
  have hCinf : C.Infinite := hFinf.mono (hFR.trans hRC)
  -- Characterize `ConsecIn F`, `ConsecIn R`, `ConsecIn C` explicitly!
  have hconF : ∀ x y,
      ConsecIn F x y ↔ ∃ n, x = padFrameStart T W n ∧ y = padFrameStart T W (n + 1) := by
    intro x y
    rw [consecIn_iff]
    constructor
    · rintro ⟨⟨n, rfl⟩, ⟨m, rfl⟩, hlt, hnone⟩
      have hnm : n < m := hF_strict.lt_iff_lt.1 hlt
      have hm : m = n + 1 := by
        by_contra hne
        exact hnone (padFrameStart T W (n + 1)) (hF_strict (Nat.lt_succ_self n))
          (hF_strict (by omega)) ⟨n + 1, rfl⟩
      exact ⟨n, rfl, hm ▸ rfl⟩
    · rintro ⟨n, rfl, rfl⟩
      refine ⟨⟨n, rfl⟩, ⟨n + 1, rfl⟩, hF_strict (Nat.lt_succ_self n), ?_⟩
      rintro _ h1 h2 ⟨k, rfl⟩
      have hk1 : n < k := hF_strict.lt_iff_lt.1 h1
      have hk2 : k < n + 1 := hF_strict.lt_iff_lt.1 h2
      omega
  have hconR : ∀ x y, ConsecIn R x y ↔
      ∃ (n : ℕ) (t : Fin T), x = padCellPos T W n t.1 0 ∧
        y = if ht : t.1 + 1 < T then padCellPos T W n (t.1 + 1) 0
            else padFrameStart T W (n + 1) := by
    intro x y
    rw [consecIn_iff]
    constructor
    · rintro ⟨⟨n, t, rfl⟩, ⟨m, t', rfl⟩, hlt, hnone⟩
      by_cases ht1 : t.1 + 1 < T
      · refine ⟨n, t, rfl, ?_⟩
        simp only [ht1, ↓reduceDIte]
        have hlt_next : padCellPos T W n t.1 0 < padCellPos T W n (t.1 + 1) 0 := by
          unfold padCellPos
          have : t.1 * W < (t.1 + 1) * W := by nlinarith
          nlinarith
        have hle : padCellPos T W n (t.1 + 1) 0 ≤ padCellPos T W m t'.1 0 := by
          by_contra hgt
          have hlt_m : padCellPos T W m t'.1 0 < padCellPos T W n (t.1 + 1) 0 := not_le.1 hgt
          have hmn : m = n := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with h1 | h2
            · have ha := padCellPos_lt_next (T := T) (W := W) (n := m) t'.2 (show 0 < W by omega)
              have hb := hF_strict.monotone (show m + 1 ≤ n by omega)
              have hc : padFrameStart T W n ≤ padCellPos T W n t.1 0 := Nat.le_add_right _ _
              omega
            · have ha := hF_strict.monotone (show n + 1 ≤ m by omega)
              have hb : padFrameStart T W m ≤ padCellPos T W m t'.1 0 := Nat.le_add_right _ _
              have hc := padCellPos_lt_next (T := T) (W := W) (n := n) ht1 (show 0 < W by omega)
              omega
          subst hmn
          unfold padCellPos at hlt hlt_m
          have h1 : t.1 * W < t'.1 * W := by nlinarith
          have h2 : t'.1 * W < (t.1 + 1) * W := by nlinarith
          have : t.1 < t'.1 := by nlinarith
          have : t'.1 < t.1 + 1 := by nlinarith
          omega
        by_contra hne
        have hlt2 : padCellPos T W n (t.1 + 1) 0 < padCellPos T W m t'.1 0 :=
          lt_of_le_of_ne hle (Ne.symm hne)
        exact hnone (padCellPos T W n (t.1 + 1) 0) hlt_next hlt2 ⟨n, ⟨t.1 + 1, ht1⟩, rfl⟩
      · refine ⟨n, t, rfl, ?_⟩
        simp only [ht1, ↓reduceDIte]
        have hlt_next : padCellPos T W n t.1 0 < padFrameStart T W (n + 1) :=
          padCellPos_lt_next t.2 (by omega)
        have hle : padFrameStart T W (n + 1) ≤ padCellPos T W m t'.1 0 := by
          by_contra hgt
          have hlt_m : padCellPos T W m t'.1 0 < padFrameStart T W (n + 1) := not_le.1 hgt
          have hmn : m = n := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with h1 | h2
            · have ha := padCellPos_lt_next (T := T) (W := W) (n := m) t'.2 (show 0 < W by omega)
              have hb := hF_strict.monotone (show m + 1 ≤ n by omega)
              have hc : padFrameStart T W n ≤ padCellPos T W n t.1 0 := Nat.le_add_right _ _
              omega
            · have ha := hF_strict.monotone (show n + 1 ≤ m by omega)
              have hb : padFrameStart T W m ≤ padCellPos T W m t'.1 0 := Nat.le_add_right _ _
              omega
          subst hmn
          unfold padCellPos at hlt
          have h1 : t.1 * W < t'.1 * W := by nlinarith
          have : t.1 < t'.1 := by nlinarith
          have := t'.2; omega
        by_contra hne
        have hlt2 : padFrameStart T W (n + 1) < padCellPos T W m t'.1 0 :=
          lt_of_le_of_ne hle (Ne.symm hne)
        exact hnone (padFrameStart T W (n + 1)) hlt_next hlt2
          ⟨n + 1, ⟨0, by omega⟩, by simp [padCellPos]⟩
    · rintro ⟨n, t, rfl, rfl⟩
      by_cases ht1 : t.1 + 1 < T
      · simp only [ht1, ↓reduceDIte]
        refine ⟨⟨n, t, rfl⟩, ⟨n, ⟨t.1 + 1, ht1⟩, rfl⟩, ?_, ?_⟩
        · unfold padCellPos; nlinarith
        · rintro _ h1 h2 ⟨m, t', rfl⟩
          have hm_ge : padFrameStart T W n ≤ padCellPos T W m t'.1 0 :=
            le_trans (Nat.le_add_right _ _) (le_of_lt h1)
          have hm_lt : padCellPos T W m t'.1 0 < padFrameStart T W (n + 1) :=
            lt_trans h2 (padCellPos_lt_next ht1 (by omega))
          have hmn : m = n := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt' | hgt'
            · have ha := padCellPos_lt_next (T := T) (W := W) (n := m) t'.2 (show 0 < W by omega)
              have hb := hF_strict.monotone (show m + 1 ≤ n by omega); omega
            · have ha := hF_strict.monotone (show n + 1 ≤ m by omega)
              have hb : padFrameStart T W m ≤ padCellPos T W m t'.1 0 := Nat.le_add_right _ _
              omega
          subst hmn
          unfold padCellPos at h1 h2
          have hlt1 : t.1 * W < t'.1 * W := by nlinarith
          have hlt2 : t'.1 * W < (t.1 + 1) * W := by nlinarith
          have : t.1 < t'.1 := by nlinarith
          have : t'.1 < t.1 + 1 := by nlinarith
          omega
      · simp only [ht1, ↓reduceDIte]
        refine ⟨⟨n, t, rfl⟩, ⟨n + 1, ⟨0, by omega⟩, by simp [padCellPos]⟩,
          padCellPos_lt_next t.2 (by omega), ?_⟩
        rintro _ h1 h2 ⟨m, t', rfl⟩
        have hm_ge : padFrameStart T W n ≤ padCellPos T W m t'.1 0 :=
          le_trans (Nat.le_add_right _ _) (le_of_lt h1)
        have hmn : m = n := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt' | hgt'
          · have ha := padCellPos_lt_next (T := T) (W := W) (n := m) t'.2 (show 0 < W by omega)
            have hb := hF_strict.monotone (show m + 1 ≤ n by omega); omega
          · have ha := hF_strict.monotone (show n + 1 ≤ m by omega)
            have hb : padFrameStart T W m ≤ padCellPos T W m t'.1 0 := Nat.le_add_right _ _
            omega
        subst hmn
        unfold padCellPos at h1
        have hlt1 : t.1 * W < t'.1 * W := by nlinarith
        have : t.1 < t'.1 := by nlinarith
        have := t'.2; omega
  have hconC_step : ∀ (n : ℕ) (t : Fin T) (j : Fin W) (y : ℕ),
      ConsecIn C (padCellPos T W n t.1 j.1) y ↔ y = padCellPos T W n t.1 j.1 + (n + 2) := by
    intro n t j y
    have hnext_mem : padCellPos T W n t.1 j.1 + (n + 2) ∈ C := by
      by_cases hj1 : j.1 + 1 < W
      · refine ⟨n, t, ⟨j.1 + 1, hj1⟩, ?_⟩
        unfold padCellPos; ring
      · by_cases ht1 : t.1 + 1 < T
        · refine ⟨n, ⟨t.1 + 1, ht1⟩, ⟨0, by omega⟩, ?_⟩
          have hjW : j.1 + 1 = W := by have := j.2; omega
          unfold padCellPos; nlinarith
        · refine ⟨n + 1, ⟨0, by omega⟩, ⟨0, by omega⟩, padCellPos_last_step t j ht1 hj1⟩
    have hno_between : ∀ z ∈ C, ¬ (padCellPos T W n t.1 j.1 < z ∧
        z < padCellPos T W n t.1 j.1 + (n + 2)) := by
      rintro z ⟨m, t', j', rfl⟩ ⟨h1, h2⟩
      have hle_next : padCellPos T W n t.1 j.1 + (n + 2) ≤ padFrameStart T W (n + 1) := by
        have hlin : t.1 * W + j.1 + 1 ≤ T * W := by
          have : (t.1 + 1) * W ≤ T * W := Nat.mul_le_mul_right W t.2
          have := j.2; nlinarith
        change padFrameStart T W n + (t.1 * W + j.1) * (n + 2) + (n + 2) ≤
          padFrameStart T W n + T * W * (n + 2)
        nlinarith
      have hmn : m = n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have ha := padCellPos_lt_next (T := T) (W := W) (n := m) t'.2 j'.2
          have hb := hF_strict.monotone (show m + 1 ≤ n by omega)
          have hc : padFrameStart T W n ≤ padCellPos T W n t.1 j.1 := Nat.le_add_right _ _
          omega
        · have ha := hF_strict.monotone (show n + 1 ≤ m by omega)
          have hb : padFrameStart T W m ≤ padCellPos T W m t'.1 j'.1 := Nat.le_add_right _ _
          omega
      subst hmn
      unfold padCellPos at h1 h2
      have hk1 : t.1 * W + j.1 < t'.1 * W + j'.1 := by nlinarith
      have hk2 : t'.1 * W + j'.1 < t.1 * W + j.1 + 1 := by nlinarith
      omega
    rw [consecIn_iff]
    constructor
    · rintro ⟨_, hyC, hlt, hnone⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact hno_between y hyC ⟨hlt, h1⟩
      · exact hnone _ (by omega) h2 hnext_mem
    · rintro rfl
      exact ⟨⟨n, t, j, rfl⟩, hnext_mem, by omega, fun z h1 h2 hzC ↦ hno_between z hzC ⟨h1, h2⟩⟩
  -- Build the SO assignment `V`!
  let V : ℕ → Set ℕ := fun W_idx ↦
    if W_idx = 0 then F
    else if W_idx = 1 then R
    else if W_idx = 2 then C
    else if h : 3 ≤ W_idx ∧ W_idx < 3 + Fintype.card (TMGridSym Γ Λ) then
      lblSet ((Fintype.equivFin (TMGridSym Γ Λ)).symm ⟨W_idx - 3, by omega⟩)
    else ∅
  have hV0 : V 0 = F := rfl
  have hV1 : V 1 = R := rfl
  have hV2 : V 2 = C := rfl
  have hVlbl : ∀ s, V (gridLblVar Γ Λ s) = lblSet s := fun s ↦ by
    rw [gridLblVar_eq]
    have hs := (Fintype.equivFin (TMGridSym Γ Λ) s).2
    dsimp only [V]
    split_ifs with h0 h1 h2 h3
    · omega
    · omega
    · omega
    · have hfin : (⟨3 + (Fintype.equivFin (TMGridSym Γ Λ) s).1 - 3, by omega⟩ :
          Fin (Fintype.card (TMGridSym Γ Λ))) = Fintype.equivFin (TMGridSym Γ Λ) s := by
        apply Fin.ext; dsimp only; omega
      rw [hfin, Equiv.symm_apply_apply]
    · exfalso; exact h3 ⟨by omega, by omega⟩
  rw [MSOPlusLFormula.holds_iff, localGridSentence_eq,
    realize_exSetRange_zero (freeSOVars_localGridBody_lt M w)]
  refine ⟨V, ?_⟩
  simp only [localGridBody_eq, MSOPlusLFormula.realize_bigAnd, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, realize_isInfiniteFormula, realize_subsetFormula,
    MSOPlusLFormula.realize_not, realize_unbCountBetweenFormula, realize_lblPartitionFormula,
    realize_rowLocalFormula, realize_initRowFormula, realize_haltingLastRowFormula,
    realize_rowStepMatchFormula M (by omega : (0 : ℕ) < 3 + Fintype.card (TMGridSym Γ Λ))
      (by omega : (1 : ℕ) < 3 + Fintype.card (TMGridSym Γ Λ))
      (by omega : (2 : ℕ) < 3 + Fintype.card (TMGridSym Γ Λ)) gridLblVar_lt,
    hV0, hV1, hV2, hVlbl]
  refine ⟨hFinf, hFR, hRC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `¬ HasUnbCountBetween C F`
    simp only [hasUnbCountBetween_iff, Classical.not_forall, not_exists, not_and, not_le]
    intro _
    refine ⟨T * W + 1, fun f₁ f₂ hcon ↦ ?_⟩
    obtain ⟨n, rfl, rfl⟩ := (hconF f₁ f₂).1 hcon
    have hsub : (Finset.Ioo (padFrameStart T W n) (padFrameStart T W (n + 1))).filter
        (fun z ↦ @decide (z ∈ C) (Classical.propDecidable _)) ⊆
        (Finset.univ : Finset (Fin T × Fin W)).image fun p ↦ padCellPos T W n p.1.1 p.2.1 := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_Ioo, decide_eq_true_eq] at hz
      obtain ⟨⟨hz1, hz2⟩, m, t, j, rfl⟩ := hz
      have hmn : m = n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have ha := padCellPos_lt_next (T := T) (W := W) (n := m) t.2 j.2
          have hb := hF_strict.monotone (show m + 1 ≤ n by omega); omega
        · have ha := hF_strict.monotone (show n + 1 ≤ m by omega)
          have hb : padFrameStart T W m ≤ padCellPos T W m t.1 j.1 := Nat.le_add_right _ _
          omega
      subst hmn
      exact Finset.mem_image.2 ⟨(t, j), Finset.mem_univ _, rfl⟩
    have hcard := le_trans (Finset.card_le_card hsub) Finset.card_image_le
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcard
    omega
  · -- Unique label partition on `C`
    rintro x ⟨n, t, j, rfl⟩
    refine ⟨⟨g t j, n, t, j, rfl, rfl⟩, fun a b ha hb ↦ ?_⟩
    obtain ⟨n₁, t₁, j₁, h1, rfl⟩ := ha
    obtain ⟨n₂, t₂, j₂, h2, rfl⟩ := hb
    obtain ⟨rfl, ht1, hj1⟩ := padCellPos_inj hT hW t.2 j.2 t₁.2 j₁.2 h1
    obtain ⟨rfl, ht2, hj2⟩ := padCellPos_inj hT hW t.2 j.2 t₂.2 j₂.2 h2
    have : t₁ = t₂ := Fin.ext (ht1.symm.trans ht2)
    have : j₁ = j₂ := Fin.ext (hj1.symm.trans hj2)
    subst_vars; rfl
  · -- Per-row local constraints
    intro r₁ r₂ hcon
    obtain ⟨n, t, rfl, rfl⟩ := (hconR r₁ r₂).1 hcon
    have hr2_eq : (if ht : t.1 + 1 < T then padCellPos T W n (t.1 + 1) 0
        else padFrameStart T W (n + 1)) = padCellPos T W n t.1 0 + W * (n + 2) :=
      padCellPos_row_step t
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨padCellPos T W n t.1 1, ⟨n, t, ⟨1, by omega⟩, rfl⟩, ?_, ?_⟩
      · unfold padCellPos; simp only [Nat.add_zero]; nlinarith
      · rw [hr2_eq]; unfold padCellPos; nlinarith
    · exact ⟨g t ⟨0, by omega⟩, ⟨n, t, ⟨0, by omega⟩, rfl, rfl⟩, hLeftG t (by omega)⟩
    · intro c hLast
      obtain ⟨g₁, g₂, hcon', h1, h2, ⟨m, t', j', rfl⟩, hmax⟩ := (isLastInFrame_iff R C c).1 hLast
      obtain ⟨m₀, t₀, rfl, rfl⟩ := (hconR g₁ g₂).1 hcon'
      have hg₂_eq : (if ht : t₀.1 + 1 < T then padCellPos T W m₀ (t₀.1 + 1) 0
          else padFrameStart T W (m₀ + 1)) = padCellPos T W m₀ t₀.1 0 + W * (m₀ + 2) :=
        padCellPos_row_step t₀
      rw [hg₂_eq] at h2
      have hmm : m = m₀ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have ha := padCellPos_lt_next (T := T) (W := W) (n := m) t'.2 j'.2
          have hb := hF_strict.monotone (show m + 1 ≤ m₀ by omega)
          have hc : padFrameStart T W m₀ ≤ padCellPos T W m₀ t₀.1 0 := Nat.le_add_right _ _
          omega
        · have ha := hF_strict.monotone (show m₀ + 1 ≤ m by omega)
          have hb : padFrameStart T W m ≤ padCellPos T W m t'.1 j'.1 := Nat.le_add_right _ _
          have hc : padCellPos T W m₀ t₀.1 0 + W * (m₀ + 2) ≤ padFrameStart T W (m₀ + 1) := by
            have : (t₀.1 + 1) * W ≤ T * W := Nat.mul_le_mul_right W t₀.2
            change padFrameStart T W m₀ + (t₀.1 * W + 0) * (m₀ + 2) + W * (m₀ + 2) ≤
              padFrameStart T W m₀ + T * W * (m₀ + 2)
            nlinarith
          omega
      subst hmm
      have ht'eq : t' = t₀ := Fin.ext (padCellPos_row_eq_of_bounds j'.2 h1 h2)
      subst ht'eq
      have hW1 : W - 1 < W := by omega
      have hj'last : j' = ⟨W - 1, hW1⟩ := by
        apply Fin.ext
        have hle := hmax (padCellPos T W m t'.1 (W - 1)) ⟨m, t', ⟨W - 1, hW1⟩, rfl⟩
          (by rw [hg₂_eq]; unfold padCellPos; simp only [Nat.add_zero]; nlinarith)
        unfold padCellPos at hle
        have hle1 := Nat.le_of_add_le_add_left hle
        have hle2 : t'.1 * W + (W - 1) ≤ t'.1 * W + j'.1 :=
          Nat.le_of_mul_le_mul_right hle1 (by omega : 0 < m + 2)
        have := j'.2
        change j'.1 = W - 1; omega
      rw [hj'last]
      exact ⟨g t' ⟨W - 1, hW1⟩, ⟨m, t', ⟨W - 1, hW1⟩, rfl, rfl⟩, hRightG t' hW1⟩
    · intro x y hx1 hy2 hconC
      obtain ⟨mx, tx, jx, rfl⟩ := ((consecIn_iff C x y).1 hconC).1
      have hy_eq : y = padCellPos T W mx tx.1 jx.1 + (mx + 2) := (hconC_step mx tx jx y).1 hconC
      rw [hr2_eq] at hy2
      have hmx : mx = n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have ha := padCellPos_lt_next (T := T) (W := W) (n := mx) tx.2 jx.2
          have hb := hF_strict.monotone (show mx + 1 ≤ n by omega)
          have hc : padFrameStart T W n ≤ padCellPos T W n t.1 0 := Nat.le_add_right _ _
          omega
        · have ha := hF_strict.monotone (show n + 1 ≤ mx by omega)
          have hb : padFrameStart T W mx ≤ padCellPos T W mx tx.1 jx.1 := Nat.le_add_right _ _
          have hc : padCellPos T W n t.1 0 + W * (n + 2) ≤ padFrameStart T W (n + 1) := by
            have : (t.1 + 1) * W ≤ T * W := Nat.mul_le_mul_right W t.2
            change padFrameStart T W n + (t.1 * W + 0) * (n + 2) + W * (n + 2) ≤
              padFrameStart T W n + T * W * (n + 2)
            nlinarith
          omega
      subst hmx
      rw [hy_eq] at hy2
      have hy2_lt : padCellPos T W mx tx.1 jx.1 < padCellPos T W mx t.1 0 + W * (mx + 2) := by
        omega
      have htx : tx = t := Fin.ext (padCellPos_row_eq_of_bounds jx.2 hx1 hy2_lt)
      subst htx
      have hjx1 : jx.1 + 1 < W := by
        unfold padCellPos at hy2
        have h1 : padFrameStart T W mx + (tx.1 * W + jx.1 + 1) * (mx + 2) <
            padFrameStart T W mx + (tx.1 * W + W) * (mx + 2) := by
          have hl : padFrameStart T W mx + (tx.1 * W + jx.1) * (mx + 2) + (mx + 2) =
              padFrameStart T W mx + (tx.1 * W + jx.1 + 1) * (mx + 2) := by ring
          have hr : padFrameStart T W mx + (tx.1 * W + 0) * (mx + 2) + W * (mx + 2) =
              padFrameStart T W mx + (tx.1 * W + W) * (mx + 2) := by ring
          rwa [← hl, ← hr]
        have h2 := Nat.lt_of_add_lt_add_left h1
        have h3 := Nat.lt_of_mul_lt_mul_right h2
        omega
      have hy_pos : y = padCellPos T W mx tx.1 (jx.1 + 1) := by
        rw [hy_eq]; unfold padCellPos; ring
      rw [hy_pos]
      exact ⟨g tx jx, g tx ⟨jx.1 + 1, hjx1⟩, ⟨mx, tx, jx, rfl, rfl⟩,
        ⟨mx, tx, ⟨jx.1 + 1, hjx1⟩, rfl, rfl⟩, hHorizG tx jx hjx1⟩
  · -- Initial row of every frame
    intro f₁ r₁ hf₁ hcon
    obtain ⟨n, rfl⟩ := hf₁
    obtain ⟨n', t', hf_eq, rfl⟩ := (hconR _ r₁).1 hcon
    have h0eq : padCellPos T W n 0 0 = padCellPos T W n' t'.1 0 := by
      simpa [padCellPos] using hf_eq
    obtain ⟨rfl, ht0, _⟩ := padCellPos_inj hT hW (by omega) (by omega) t'.2 (by omega) h0eq
    have hT0 : 0 < T := by omega
    have ht0' : t' = ⟨0, hT0⟩ := Fin.ext ht0.symm
    rw [ht0']
    have hr1_eq : (if ht : (0 : ℕ) + 1 < T then padCellPos T W n (0 + 1) 0
        else padFrameStart T W (n + 1)) = padFrameStart T W n + W * (n + 2) := by
      split_ifs with ht
      · unfold padCellPos; ring
      · have hT1 : T = 1 := by omega
        change padFrameStart T W n + T * W * (n + 2) = padFrameStart T W n + W * (n + 2)
        rw [hT1]; ring
    obtain ⟨h₀, hh₀_ge1, hh₀_end, hLinit, hHinit, hTinit, hRinit⟩ :=
      (isTMInitRow_iff w (g ⟨0, by omega⟩)).1 (hInitG (by omega))
    refine ⟨padCellPos T W n 0 h₀, padCellPos T W n 0 (h₀ + w.tail.length),
      ⟨n, ⟨0, by omega⟩, ⟨h₀, by omega⟩, rfl⟩,
      by unfold padCellPos; nlinarith,
      by rw [hr1_eq]; unfold padCellPos; nlinarith, ?_, ?_, ?_, ?_, ?_⟩
    · rintro c ⟨m, tm, jm, rfl⟩ hc1 hc2
      have hmn : m = n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have ha := padCellPos_lt_next (T := T) (W := W) (n := m) tm.2 jm.2
          have hb := hF_strict.monotone (show m + 1 ≤ n by omega); omega
        · have ha := hF_strict.monotone (show n + 1 ≤ m by omega)
          have hb : padFrameStart T W m ≤ padCellPos T W m tm.1 jm.1 := Nat.le_add_right _ _
          have hc := padCellPos_lt_next (T := T) (W := W) (n := n) (show 0 < T by omega)
            (show h₀ < W by omega)
          omega
      subst hmn
      have hc2_lt : padCellPos T W m tm.1 jm.1 < padCellPos T W m 0 0 + W * (m + 2) := by
        have hlt_h0 : padCellPos T W m 0 h₀ < padCellPos T W m 0 0 + W * (m + 2) := by
          unfold padCellPos
          have : (0 * W + h₀) * (m + 2) < W * (m + 2) :=
            Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          simp only [zero_mul, zero_add] at this ⊢
          omega
        exact lt_trans hc2 hlt_h0
      have hc1' : padCellPos T W m 0 0 ≤ padCellPos T W m tm.1 jm.1 := by
        simp [padCellPos]
      have htm : tm = ⟨0, hT0⟩ := Fin.ext (padCellPos_row_eq_of_bounds jm.2 hc1' hc2_lt)
      rw [htm]
      have hjm : jm.1 < h₀ := by
        rw [htm] at hc2; unfold padCellPos at hc2
        have h1 := Nat.lt_of_add_lt_add_left hc2
        have h2 := Nat.lt_of_mul_lt_mul_right h1
        omega
      exact ⟨m, ⟨0, hT0⟩, jm, rfl, hLinit jm hjm⟩
    · exact ⟨n, ⟨0, hT0⟩, ⟨h₀, by omega⟩, rfl, hHinit (by omega)⟩
    · refine isRightChain_of_consec (pos := fun k ↦ padCellPos T W n 0 k) (k := h₀) ?_ ?_
      · intro i hi
        have hki : h₀ + i < W := by omega
        have heq : padCellPos T W n 0 (h₀ + i + 1) = padCellPos T W n 0 (h₀ + i) + (n + 2) := by
          unfold padCellPos; ring
        rw [heq]
        exact (hconC_step n ⟨0, hT0⟩ ⟨h₀ + i, hki⟩ _).2 rfl
      · intro i hi
        exact ⟨n, ⟨0, hT0⟩, ⟨h₀ + 1 + i, by omega⟩, rfl, hTinit i hi (by omega)⟩
    · refine ⟨padCellPos T W n 0 (h₀ + 1 + w.tail.length),
        ⟨n, ⟨0, hT0⟩, ⟨h₀ + 1 + w.tail.length, hh₀_end⟩, rfl⟩,
        by
          unfold padCellPos
          exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (by omega) (by omega)) _,
        by
          rw [hr1_eq]; unfold padCellPos; simp only [zero_mul, zero_add]
          exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hh₀_end (by omega)) _⟩
    · rintro c ⟨m, tm, jm, rfl⟩ hc1 hc2
      rw [hr1_eq] at hc2
      have hmn : m = n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have ha := padCellPos_lt_next (T := T) (W := W) (n := m) tm.2 jm.2
          have hb := hF_strict.monotone (show m + 1 ≤ n by omega)
          have hc : padFrameStart T W n ≤ padCellPos T W n 0 (h₀ + w.tail.length) :=
            Nat.le_add_right _ _
          omega
        · have ha := hF_strict.monotone (show n + 1 ≤ m by omega)
          have hb : padFrameStart T W m ≤ padCellPos T W m tm.1 jm.1 := Nat.le_add_right _ _
          have hc : padFrameStart T W n + W * (n + 2) ≤ padFrameStart T W (n + 1) := by
            change padFrameStart T W n + W * (n + 2) ≤ padFrameStart T W n + T * W * (n + 2)
            exact Nat.add_le_add_left
              (Nat.mul_le_mul_right (n + 2) (Nat.le_mul_of_pos_left W (by omega))) _
          omega
      subst hmn
      have hc1' : padCellPos T W m 0 0 ≤ padCellPos T W m tm.1 jm.1 := by
        have : padFrameStart T W m ≤ padCellPos T W m 0 (h₀ + w.tail.length) := Nat.le_add_right _ _
        change padFrameStart T W m + (0 * W + 0) * (m + 2) ≤ _
        simp only [zero_mul, add_zero]; omega
      have hc2' : padCellPos T W m tm.1 jm.1 < padCellPos T W m 0 0 + W * (m + 2) := by
        simpa [padCellPos] using hc2
      have htm : tm = ⟨0, hT0⟩ := Fin.ext (padCellPos_row_eq_of_bounds jm.2 hc1' hc2')
      rw [htm]
      have hjm : h₀ + 1 + w.tail.length ≤ jm.1 := by
        rw [htm] at hc1; unfold padCellPos at hc1
        have h1 := Nat.lt_of_add_lt_add_left hc1
        have h2 := Nat.lt_of_mul_lt_mul_right h1
        simp only [zero_mul, zero_add] at h2
        omega
      exact ⟨m, ⟨0, hT0⟩, jm, rfl, hRinit jm hjm⟩
  · -- Halting cell in the last row of every frame
    intro f₁ f₂ hcon rL hr1 hr2 hconR_last
    obtain ⟨n, rfl, rfl⟩ := (hconF f₁ f₂).1 hcon
    obtain ⟨m, t, rfl, hm_end⟩ := (hconR rL _).1 hconR_last
    have hmn : m = n := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · have ha := padCellPos_lt_next (T := T) (W := W) (n := m) t.2 (show 0 < W by omega)
        have hb := hF_strict.monotone (show m + 1 ≤ n by omega); omega
      · have ha := hF_strict.monotone (show n + 1 ≤ m by omega)
        have hb : padFrameStart T W m ≤ padCellPos T W m t.1 0 := Nat.le_add_right _ _
        omega
    subst hmn
    have hT1 : T - 1 < T := by omega
    have ht_last : t = ⟨T - 1, hT1⟩ := by
      apply Fin.ext
      change t.1 = T - 1
      by_contra hne
      have hlt : t.1 + 1 < T := by have := t.2; omega
      simp only [hlt, ↓reduceDIte] at hm_end
      have := padCellPos_lt_next (T := T) (W := W) (n := m) hlt (show 0 < W by omega)
      omega
    rw [ht_last]
    obtain ⟨j, hjHalt⟩ := hHaltG hT1
    refine ⟨padCellPos T W m (T - 1) j.1, ⟨m, ⟨T - 1, hT1⟩, j, rfl⟩,
      by
        unfold padCellPos
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _,
      padCellPos_lt_next hT1 j.2,
      g ⟨T - 1, hT1⟩ j, ⟨m, ⟨T - 1, hT1⟩, j, rfl, rfl⟩, hjHalt⟩
  · -- Row-step matching for every infinite `Fsub ⊆ F` and valid non-last row selector `SU`
    exact padGrid_rowStepMatch hT hW M g hTileG F R C lblSet rfl rfl rfl (fun _ ↦ rfl)
      hCinf hconF hconR hconC_step

/-! ### Main equivalence and primitive recursiveness -/

/-- The `MSO+langU` sentence `localGridSentence M w` holds in `(ω, <)` if and only if `M` admits a
valid finite halting computation grid on input `w`. -/
theorem holds_localGridSentence_iff {Γ Λ : Type}
    [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (w : List Γ) :
    (localGridSentence M w).Holds langU ↔ HasValidTMGrid M w :=
  ⟨hasValidTMGrid_of_holds_localGridSentence M w, holds_localGridSentence_of_hasValidTMGrid M w⟩

/-- For any fixed finite-state `TM0` machine `M` over a `Primcodable` alphabet `Γ`, the map
`w ↦ localGridSentence M w` is primitive recursive. -/
theorem primrec_localGridSentence {Γ Λ : Type}
    [Fintype Γ] [Inhabited Γ] [Primcodable Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) :
    Primrec (localGridSentence M) := by
  have hbody : Primrec (localGridBody M) := by
    have hfun : localGridBody M = fun w : List Γ ↦ MSOPlusLFormula.bigAnd [
        isInfiniteFormula 0, subsetFormula 0 1 0, subsetFormula 1 2 0,
        .not (unbCountBetweenFormula 2 0),
        lblPartitionFormula Γ Λ 2 (gridLblVar Γ Λ),
        rowLocalFormula Γ Λ 1 2 (gridLblVar Γ Λ),
        initRowFormula 0 1 2 (gridLblVar Γ Λ) w,
        haltingLastRowFormula M 0 1 2 (gridLblVar Γ Λ),
        rowStepMatchFormula M 0 1 2 (gridLblVar Γ Λ) (3 + Fintype.card (TMGridSym Γ Λ))] :=
      funext (localGridBody_eq M)
    rw [hfun]
    have hinit := primrec_initRowFormula (Λ := Λ) 0 1 2 (gridLblVar Γ Λ)
    have hlist : Primrec fun w : List Γ ↦ [
        isInfiniteFormula 0,
        subsetFormula 0 1 0,
        subsetFormula 1 2 0,
        .not (unbCountBetweenFormula 2 0),
        lblPartitionFormula Γ Λ 2 (gridLblVar Γ Λ),
        rowLocalFormula Γ Λ 1 2 (gridLblVar Γ Λ),
        initRowFormula 0 1 2 (gridLblVar Γ Λ) w,
        haltingLastRowFormula M 0 1 2 (gridLblVar Γ Λ),
        rowStepMatchFormula M 0 1 2 (gridLblVar Γ Λ) (3 + Fintype.card (TMGridSym Γ Λ))] :=
      Primrec.list_cons.comp (Primrec.const _)
        (Primrec.list_cons.comp (Primrec.const _)
          (Primrec.list_cons.comp (Primrec.const _)
            (Primrec.list_cons.comp (Primrec.const _)
              (Primrec.list_cons.comp (Primrec.const _)
                (Primrec.list_cons.comp (Primrec.const _)
                  (Primrec.list_cons.comp hinit
                    (Primrec.list_cons.comp (Primrec.const _)
                      (Primrec.list_cons.comp (Primrec.const _) (Primrec.const [])))))))))
    exact MSOPlusLFormula.primrec_bigAnd.comp hlist
  exact ((primrec_exSetRange 0 (3 + Fintype.card (TMGridSym Γ Λ))).comp hbody).of_eq fun w ↦
    (localGridSentence_eq M w).symm

/-- The reduction from the halting problem for partial recursive codes to truth of `MSO+langU`
sentences in `(ω, <)` is primitive recursive. -/
theorem primrec_localGridSentence_univ :
    Primrec fun n : ℕ ↦ localGridSentence TM0.Universal.M₀' (TM0.Universal.input n) :=
  (primrec_localGridSentence TM0.Universal.M₀').comp TM0.Universal.primrec_input

end Papers.arxiv_2002_09393
