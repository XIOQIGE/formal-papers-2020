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

public import Papers.arxiv_2002_09393.MarkedLoopSoundness
public import Papers.arxiv_2002_09393.MSOPlusU
import Papers.arxiv_2002_09393.GridFormula
import Papers.arxiv_2002_09393.MarkedLoopPad
import Papers.arxiv_2002_09393.RowMatch

/-!
# Completeness of `markedLoopFormula` and BPT (2016) Lemma 3.2

This module completes the proof of Bojańczyk–Parys–Toruńczyk (2016) Lemma 3.2 (`main.tex`
Theorem 5.1): for every recursively enumerable finite-word language `L : Language α`, there is an
`MSO+U`-definable (equivalently `MSO+langU`-definable) `ω`-language `K` over the padded alphabet
`Option (Option α)` whose image under erasing the neutral padding letter `none` is exactly the
separator-marked loop representation `markedLoopRep L` (embedded in `WordLeOmega (Option α)`).

## Main results

* `Papers.arxiv_2002_09393.completeness_markedLoopFormula`: completeness of `markedLoopFormula`
  on linearly padded shifted grids.
* `Papers.arxiv_2002_09393.exists_msoPlusLangU_padded_markedLoopRep`: `MSO+langU` version of
  BPT (2016) Lemma 3.2.
* `Papers.arxiv_2002_09393.exists_msoPlusU_padded_markedLoopRep`: **BPT (2016) Lemma 3.2** for
  `MSO+U`.
-/

public section

namespace Papers.arxiv_2002_09393

open Cslib Turing

/-! ### Completeness of `markedLoopFormula` -/

/-- **Completeness of `markedLoopFormula`**: whenever `M` accepts
`[tm0Hdr0, tm0Hdr1] ++ v.flatMap (tm0LetterBlock e)`, every `w ++ω (# v)^ω` lifts to a padded
`ω`-word `u` satisfying `markedLoopFormula e M` whose erasure under `homLeOmega Option.toList`
equals `.inf (w ++ω (# v)^ω)`. -/
theorem completeness_markedLoopFormula {α : Type} [Fintype α] {k : ℕ} {Λ : Type}
    [Fintype Λ] [Inhabited Λ] (hk : 1 ≤ k) (e : α ≃ Fin k) (M : TM0.Machine TM0TapeΓ Λ)
    {w : List (Option α)} {v : List α} {t : ωSequence (Option α)}
    (ht : concatSeq (fun _ ↦ none :: v.map some) = .inf t)
    (hGrid : HasValidTMGrid M ([tm0Hdr0, tm0Hdr1] ++ v.flatMap (tm0LetterBlock e))) :
    ∃ u : ωSequence (Option (Option α)),
      (markedLoopFormula e M).Realize langU (fun _ ↦ 0) (wordEnv (mlWordVar e) u) ∧
      homLeOmega Option.toList (.inf u) = .inf (w ++ω t) := by
  classical
  let wIn : List TM0TapeΓ := [tm0Hdr0, tm0Hdr1] ++ v.flatMap (tm0LetterBlock e)
  obtain ⟨T, W, g, hValid⟩ := (hasValidTMGrid_iff M wIn).1 hGrid
  obtain ⟨hT, hW, hInitG, hLeftG, hRightG, hHorizG, hTileG, hHaltG⟩ :=
    (isValidTMGrid_iff M wIn g).1 hValid
  obtain ⟨h₀, hh₀_ge1, hh₀_end, hLinit, hHinit, hTinit, hRinit⟩ :=
    (isTMInitRow_iff wIn (g ⟨0, by omega⟩)).1 (hInitG (by omega))
  have htail_len : wIn.tail.length = 1 + v.length * k := by
    change (tm0Hdr1 :: v.flatMap (tm0LetterBlock e)).length = 1 + v.length * k
    rw [List.length_cons, List.length_flatMap]
    have : (v.map fun a ↦ (tm0LetterBlock e a).length).sum = v.length * k := by
      simp [length_tm0LetterBlock]
    omega
  have hv_lt_W : v.length + 1 < W := by
    have : v.length ≤ v.length * k := Nat.le_mul_of_pos_right v.length (by omega)
    omega
  have hT0 : 0 < T := by omega
  let off := w.length
  let fStart : ℕ → ℕ := fun n ↦ off + padFrameStart T W n
  let pos : ℕ → ℕ → ℕ → ℕ := fun n t j ↦ off + padCellPos T W n t j
  have hfStart_strict : StrictMono fStart := fun a b hab ↦
    Nat.add_lt_add_left (strictMono_padFrameStart hT hW hab) off
  have hpos_inj : ∀ {n₁ n₂ t₁ t₂ j₁ j₂}, t₁ < T → j₁ < W → t₂ < T → j₂ < W →
      pos n₁ t₁ j₁ = pos n₂ t₂ j₂ → n₁ = n₂ ∧ t₁ = t₂ ∧ j₁ = j₂ := fun ht₁ hj₁ ht₂ hj₂ h ↦
    padCellPos_inj hT hW ht₁ hj₁ ht₂ hj₂ (Nat.add_left_cancel h)
  -- Construct the padded `ω`-word `u`.
  let u : ωSequence (Option (Option α)) := ωSequence.mk fun i ↦
    if hi : i < off then some (w[i]'hi)
    else if ∃ n : ℕ, i = pos n 0 0 then some none
    else if h : ∃ (n : ℕ) (j : Fin v.length), i = pos n 0 (j.1 + 1) then
      some (some (v[Classical.choose (Classical.choose_spec h)]))
    else none
  have hu_pref : ∀ i (hi : i < off), u i = some (w[i]'hi) := fun i hi ↦ by
    change (if hi : i < off then _ else _) = _; simp only [hi, ↓reduceDIte]
  have hu_hash : ∀ n, u (pos n 0 0) = some none := fun n ↦ by
    have hge : ¬ pos n 0 0 < off := by dsimp only [pos]; omega
    have hex : ∃ m : ℕ, pos n 0 0 = pos m 0 0 := ⟨n, rfl⟩
    change (if hi : pos n 0 0 < off then _ else _) = _
    simp only [hge, hex, ↓reduceDIte, ↓reduceIte]
  have hu_letter : ∀ (n : ℕ) (j : Fin v.length), u (pos n 0 (j.1 + 1)) = some (some (v[j])) := by
    intro n j
    have hge : ¬ pos n 0 (j.1 + 1) < off := by dsimp only [pos]; omega
    have hno : ¬ ∃ m : ℕ, pos n 0 (j.1 + 1) = pos m 0 0 := by
      rintro ⟨m, hm⟩
      have := (hpos_inj hT0 (by have := j.2; omega) hT0 (by omega) hm).2.2; omega
    have hex : ∃ (m : ℕ) (j' : Fin v.length), pos n 0 (j.1 + 1) = pos m 0 (j'.1 + 1) := ⟨n, j, rfl⟩
    change (if hi : pos n 0 (j.1 + 1) < off then _ else _) = _
    simp only [hge, hno, hex, ↓reduceDIte, ↓reduceIte]
    have hspec := Classical.choose_spec (Classical.choose_spec hex)
    have hjeq := (hpos_inj hT0 (by have := j.2; omega) hT0
      (by have := (Classical.choose (Classical.choose_spec hex)).2; omega) hspec).2.2
    have hfin : Classical.choose (Classical.choose_spec hex) = j := Fin.ext (by omega)
    exact congrArg (fun j' : Fin v.length ↦ some (some (v[j']))) hfin
  have hu_vis_iff : ∀ i, off ≤ i → (u i ≠ none ↔
      ∃ (n : ℕ) (j : Fin (v.length + 1)), i = pos n 0 j.1) := by
    intro i hi
    have hnotlt : ¬ i < off := by omega
    change (if h : i < off then _ else _) ≠ none ↔ _
    simp only [hnotlt, ↓reduceDIte]
    split_ifs with h1 h2
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
      obtain ⟨n, rfl⟩ := h1; exact ⟨n, ⟨0, Nat.zero_lt_succ _⟩, rfl⟩
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
      obtain ⟨n, j, rfl⟩ := h2; exact ⟨n, ⟨j.1 + 1, by omega⟩, rfl⟩
    · simp only [ne_eq, not_true_eq_false, false_iff, not_exists]
      rintro n ⟨j, hj⟩ rfl
      cases j with
      | zero => exact h1 ⟨n, rfl⟩
      | succ j => exact h2 ⟨n, ⟨j, by omega⟩, rfl⟩
  have hu_hash_iff : ∀ i, off ≤ i → (u i = some none ↔ ∃ n, i = fStart n) := by
    intro i hi
    have hnotlt : ¬ i < off := by omega
    change (if h : i < off then _ else _) = some none ↔ _
    simp only [hnotlt, ↓reduceDIte]
    split_ifs with h1 h2
    · simp only [true_iff]; obtain ⟨n, rfl⟩ := h1; exact ⟨n, by simp [pos, fStart, padCellPos_eq]⟩
    · simp only [Option.some.injEq, reduceCtorEq, false_iff, not_exists]
      rintro n rfl; exact h1 ⟨n, by simp [pos, fStart, padCellPos_eq]⟩
    · simp only [false_iff, not_exists]
      rintro n rfl; exact h1 ⟨n, by simp [pos, fStart, padCellPos_eq]⟩
  -- Prove `homLeOmega Option.toList (.inf u) = .inf (w ++ω t)`!
  have hVis_frame : ∀ n, sliceFinset {i | u i ≠ none} (fStart n) (fStart (n + 1)) =
      (Finset.univ : Finset (Fin (v.length + 1))).image fun j ↦ pos n 0 j.1 := fun n ↦ by
    ext x
    simp only [mem_sliceFinset_iff, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, hne⟩
      have hge : off ≤ x := le_trans (Nat.le_add_right _ _) h1
      obtain ⟨m, j, rfl⟩ := (hu_vis_iff x hge).1 hne
      have hmn : m = n := padPos_frame_eq hT hW hT0 (by have := j.2; omega) h1 h2
      subst hmn; exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      have hge : off ≤ pos n 0 j.1 := Nat.le_add_right _ _
      exact ⟨Nat.add_le_add_left (padFrameStart_le_padCellPos _ _ _ _ _) off,
        Nat.add_lt_add_left (padCellPos_lt_next hT0 (by have := j.2; omega)) off,
        (hu_vis_iff _ hge).2 ⟨n, j, rfl⟩⟩
  have hblk_eq : ∀ n ≥ 0, (u.extract (fStart n) (fStart (n + 1))).reduceOption =
      none :: v.map some := fun n _ ↦ by
    rw [extract_reduceOption_eq_of_sliceFinset u (le_of_lt (hfStart_strict (Nat.lt_succ_self n)))]
    have hcard : (sliceFinset {i | u i ≠ none} (fStart n) (fStart (n + 1))).card =
      v.length + 1 := by
      rw [hVis_frame n, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦
        Fin.ext (hpos_inj hT0 (by have := j₁.2; omega) hT0 (by have := j₂.2; omega) h).2.2),
        Finset.card_fin]
    have hst : StrictMono (fun j : Fin (v.length + 1) ↦ pos n 0 j.1) := fun a b hab ↦ by
      simp only [pos, padCellPos_eq]; nlinarith [show a.1 < b.1 from hab]
    apply List.ext_getElem
    · simp [hcard]
    · intro j hj1 hj2
      simp only [List.length_ofFn] at hj1
      simp only [List.getElem_ofFn]
      have hcast : ∀ {S₁ S₂ : Finset ℕ} (hS : S₁ = S₂) {m₁ m₂ : ℕ} (hm₁ : S₁.card = m₁)
          (hm₂ : S₂.card = m₂) (heq : m₁ = m₂) (i : Fin m₁),
          S₁.orderEmbOfFin hm₁ i = S₂.orderEmbOfFin hm₂ (i.cast heq) := by
        intro S₁ S₂ hS m₁ m₂ hm₁ hm₂ heq i; subst hS; subst heq; rfl
      have hpos_j : (sliceFinset {i | u i ≠ none} (fStart n) (fStart (n + 1))).orderEmbOfFin rfl
          ⟨j, hj1⟩ = pos n 0 j := by
        rw [hcast (hVis_frame n) rfl (by rw [← hVis_frame n]; exact hcard) hcard]
        exact orderEmbOfFin_image_strictMono hst (by rw [← hVis_frame n]; exact hcard)
          (Fin.cast hcard ⟨j, hj1⟩)
      rw [hpos_j]
      cases j with
      | zero => simp [hu_hash n]
      | succ j =>
        have hjv : j < v.length := by have := hj1; rw [hcard] at this; omega
        simp [hu_letter n ⟨j, hjv⟩]
  have htake0 : (u.take (fStart 0)).reduceOption = w := by
    have hf0 : fStart 0 = off := by simp [fStart, padFrameStart_zero]
    rw [hf0]
    have htk : u.take off = w.map some := by
      apply List.ext_getElem
      · simp [off]
      · intro j hj1 hj2
        simp only [List.getElem_map]
        have hj' : j < off := by simpa [off] using hj1
        simpa using hu_pref j hj'
    rw [htk]
    have hmapRed : ∀ l : List (Option α), (l.map some).reduceOption = l := fun l ↦ by
      induction l with | nil => rfl | cons x xs ih => simp [ih]
    exact hmapRed w
  obtain ⟨t', ht', hhom⟩ := homLeOmega_optionToList_eq_of_blocks u hfStart_strict
    (List.cons_ne_nil _ _) hblk_eq
  have htt' : t' = t := by
    have := ht'.symm.trans ht
    cases this; rfl
  rw [htake0, htt'] at hhom
  refine ⟨u, ?_, hhom⟩
  -- Now verify `realize_markedLoopFormula`!
  rw [realize_markedLoopFormula]
  let H : Set ℕ := {i | off ≤ i ∧ u i = some none}
  let Vis : Set ℕ := {i | off ≤ i ∧ u i ≠ none}
  let R : Set ℕ := {z | ∃ (n : ℕ) (t : Fin T), z = pos n t.1 0}
  let C : Set ℕ := {z | ∃ (n : ℕ) (t : Fin T) (j : Fin W), z = pos n t.1 j.1}
  let Enc : Set ℕ := {z | ∃ (n : ℕ) (r : Fin (v.length + 1)), z = pos n 0 (h₀ + 1 + r.1 * k)}
  let lblSet : TMGridSym TM0TapeΓ Λ → Set ℕ := fun s ↦
    {z | ∃ (n : ℕ) (t : Fin T) (j : Fin W), z = pos n t.1 j.1 ∧ g t j = s}
  let encLblSet : Option α → Set ℕ := fun o ↦
    {z | ∃ (n : ℕ) (r : Fin (v.length + 1)),
      z = pos n 0 (h₀ + 1 + r.1 * k) ∧ (none :: v.map some)[r.1] = o}
  have hH_eq : H = Set.range fStart := by
    ext i; simp only [H, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨hi, hu⟩; obtain ⟨n, rfl⟩ := (hu_hash_iff i hi).1 hu; exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨Nat.le_add_right _ _, by simpa [pos, fStart, padCellPos_eq] using hu_hash n⟩
  have hVis_eq : Vis = {z | ∃ (n : ℕ) (j : Fin (v.length + 1)), z = pos n 0 j.1} := by
    ext i; simp only [Vis, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hi, hne⟩; exact (hu_vis_iff i hi).1 hne
    · rintro ⟨n, j, rfl⟩; exact ⟨Nat.le_add_right _ _, (hu_vis_iff _ (Nat.le_add_right _ _)).2 ⟨n,
      j, rfl⟩⟩
  have hHinf : H.Infinite := by
    rw [hH_eq]; exact Set.infinite_range_of_injective hfStart_strict.injective
  have hHR : H ⊆ R := by
    rw [hH_eq]; rintro _ ⟨n, rfl⟩; exact ⟨n, ⟨0, hT0⟩, by simp [fStart, pos, padCellPos_eq]⟩
  have hRC : R ⊆ C := by
    rintro _ ⟨n, t, rfl⟩; exact ⟨n, t, ⟨0, by omega⟩, rfl⟩
  have hVisC : Vis ⊆ C := by
    rw [hVis_eq]; rintro _ ⟨n, j, rfl⟩; exact ⟨n, ⟨0, hT0⟩, ⟨j.1, by have := j.2; omega⟩, rfl⟩
  have hEncC : Enc ⊆ C := by
    rintro _ ⟨n, r, rfl⟩
    have hr_lt : h₀ + 1 + r.1 * k < W := by
      have : r.1 * k ≤ v.length * k := Nat.mul_le_mul_right k (by have := r.2; omega)
      omega
    exact ⟨n, ⟨0, hT0⟩, ⟨h₀ + 1 + r.1 * k, hr_lt⟩, rfl⟩
  have hVisInf : Vis.Infinite :=
    hHinf.mono (show H ⊆ Vis from fun _ ⟨h1, h2⟩ ↦ ⟨h1, by simp [h2]⟩)
  have hCinf : C.Infinite := hHinf.mono (hHR.trans hRC)
  have hconH : ∀ x y, ConsecIn H x y ↔ ∃ n, x = fStart n ∧ y = fStart (n + 1) := by
    intro x y; rw [consecIn_iff, hH_eq]
    constructor
    · rintro ⟨⟨n, rfl⟩, ⟨m, rfl⟩, hlt, hno⟩
      have hnm : n < m := hfStart_strict.lt_iff_lt.1 hlt
      have hm1 : m = n + 1 := by
        by_contra hne
        exact hno (fStart (n + 1)) (hfStart_strict (Nat.lt_succ_self n))
          (hfStart_strict (by omega)) ⟨n + 1, rfl⟩
      subst hm1; exact ⟨n, rfl, rfl⟩
    · rintro ⟨n, rfl, rfl⟩
      refine ⟨⟨n, rfl⟩, ⟨n + 1, rfl⟩, hfStart_strict (Nat.lt_succ_self n), ?_⟩
      rintro _ h1 h2 ⟨m, rfl⟩
      have := hfStart_strict.lt_iff_lt.1 h1; have := hfStart_strict.lt_iff_lt.1 h2; omega
  have hconR : ∀ x y, ConsecIn R x y ↔ ∃ (n : ℕ) (t : Fin T), x = pos n t.1 0 ∧
      y = off + if _ht : t.1 + 1 < T then padCellPos T W n (t.1 + 1) 0
        else padFrameStart T W (n + 1) := by
    intro x y; rw [consecIn_iff]
    constructor
    · rintro ⟨⟨n, t, rfl⟩, ⟨m, t', rfl⟩, hlt, hno⟩
      refine ⟨n, t, rfl, ?_⟩
      have hnextR : (off + if _ht : t.1 + 1 < T then padCellPos T W n (t.1 + 1) 0
          else padFrameStart T W (n + 1)) ∈ R := by
        split_ifs with ht1
        · exact ⟨n, ⟨t.1 + 1, ht1⟩, rfl⟩
        · exact ⟨n + 1, ⟨0, hT0⟩, by simp [pos, padCellPos_eq]⟩
      have hgt : pos n t.1 0 < off + if _ht : t.1 + 1 < T then padCellPos T W n (t.1 + 1) 0
          else padFrameStart T W (n + 1) := by
        rw [padCellPos_row_step']; dsimp only [pos]; nlinarith
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt2 | hgt2
      · have hmn : m = n := padPos_frame_eq hT hW t'.2 (by omega)
          (le_trans (Nat.add_le_add_left (padFrameStart_le_padCellPos _ _ _ _ _) off)
            (le_of_lt hlt))
          (lt_of_lt_of_le hlt2 (by
            split_ifs with ht1
            · exact Nat.add_le_add_left (le_of_lt (padCellPos_lt_next ht1 (by omega))) off
            · exact le_rfl))
        subst hmn
        rw [padCellPos_row_step'] at hlt2
        have hteq : t'.1 = t.1 := padCellPos_row_eq_of_bounds' (T := T) (by omega : 0 < W)
          (Nat.le_of_add_le_add_left (le_of_lt hlt))
          (by dsimp only [pos] at hlt2; omega)
        have htfin : t' = t := Fin.ext hteq
        subst htfin; omega
      · exact hno _ hgt hgt2 hnextR
    · rintro ⟨n, t, rfl, rfl⟩
      have hnextR : (off + if _ht : t.1 + 1 < T then padCellPos T W n (t.1 + 1) 0
          else padFrameStart T W (n + 1)) ∈ R := by
        split_ifs with ht1
        · exact ⟨n, ⟨t.1 + 1, ht1⟩, rfl⟩
        · exact ⟨n + 1, ⟨0, hT0⟩, by simp [pos, padCellPos_eq]⟩
      have hgt : pos n t.1 0 < off + if _ht : t.1 + 1 < T then padCellPos T W n (t.1 + 1) 0
          else padFrameStart T W (n + 1) := by
        rw [padCellPos_row_step']; dsimp only [pos]; nlinarith
      refine ⟨⟨n, t, rfl⟩, hnextR, hgt, ?_⟩
      rintro _ h1 h2 ⟨m, t', rfl⟩
      have hmn : m = n := padPos_frame_eq hT hW t'.2 (by omega)
        (le_trans (Nat.add_le_add_left (padFrameStart_le_padCellPos _ _ _ _ _) off) (le_of_lt h1))
        (lt_of_lt_of_le h2 (by
          split_ifs with ht1
          · exact Nat.add_le_add_left (le_of_lt (padCellPos_lt_next ht1 (by omega))) off
          · exact le_rfl))
      subst hmn
      rw [padCellPos_row_step'] at h2
      have hteq : t'.1 = t.1 := padCellPos_row_eq_of_bounds' (T := T) (by omega : 0 < W)
        (Nat.le_of_add_le_add_left (le_of_lt h1))
        (by dsimp only [pos] at h2; omega)
      have htfin : t' = t := Fin.ext hteq
      subst htfin; omega
  have hconC_step : ∀ (n : ℕ) (t : Fin T) (j : Fin W) (y : ℕ),
      ConsecIn C (pos n t.1 j.1) y ↔ y = pos n t.1 j.1 + (n + 2) := by
    intro n t j y
    have hstepC : pos n t.1 j.1 + (n + 2) ∈ C := by
      by_cases hj1 : j.1 + 1 < W
      · exact ⟨n, t, ⟨j.1 + 1, hj1⟩, by simp only [pos, padCellPos_eq]; ring⟩
      · by_cases ht1 : t.1 + 1 < T
        · have hjW : j.1 + 1 = W := by have := j.2; omega
          refine ⟨n, ⟨t.1 + 1, ht1⟩, ⟨0, by omega⟩, ?_⟩
          simp only [pos, padCellPos_eq]
          have : (t.1 * W + j.1) * (n + 2) + (n + 2) = (t.1 * W + (j.1 + 1)) * (n + 2) := by ring
          have h2 : t.1 * W + (j.1 + 1) = (t.1 + 1) * W + 0 := by rw [hjW]; ring
          rw [Nat.add_assoc, Nat.add_assoc, this, h2]
        · refine ⟨n + 1, ⟨0, hT0⟩, ⟨0, by omega⟩, ?_⟩
          dsimp only [pos]; rw [Nat.add_assoc, padCellPos_last_step' t j ht1 hj1]
    have hnoC : ∀ z, pos n t.1 j.1 < z → z < pos n t.1 j.1 + (n + 2) → z ∉ C := by
      rintro z h1 h2 ⟨m, tm, jm, rfl⟩
      have hmn : m = n := by
        have hstep_le : pos n t.1 j.1 + (n + 2) ≤ fStart (n + 1) := by
          simp only [pos, fStart, padCellPos_eq]
          have h1' : t.1 * W + j.1 + 1 ≤ T * W := by
            have := t.2; have := j.2
            have : (t.1 + 1) * W ≤ T * W := Nat.mul_le_mul_right W t.2; nlinarith
          rw [padFrameStart_succ]
          nlinarith
        exact padPos_frame_eq hT hW tm.2 jm.2
          (le_trans (Nat.add_le_add_left (padFrameStart_le_padCellPos _ _ _ _ _) off) (le_of_lt h1))
          (lt_of_lt_of_le h2 hstep_le)
      subst hmn
      simp only [pos, padCellPos_eq] at h1 h2
      have ha : (t.1 * W + j.1) * (m + 2) < (tm.1 * W + jm.1) * (m + 2) := by omega
      have hb : (tm.1 * W + jm.1) * (m + 2) < (t.1 * W + j.1 + 1) * (m + 2) := by nlinarith
      have hc : t.1 * W + j.1 < tm.1 * W + jm.1 := Nat.lt_of_mul_lt_mul_right ha
      have hd : tm.1 * W + jm.1 < t.1 * W + j.1 + 1 := Nat.lt_of_mul_lt_mul_right hb
      omega
    rw [consecIn_iff]
    constructor
    · rintro ⟨_, hyC, hlt, hno⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt2 | hgt2
      · exact hnoC y hlt hlt2 hyC
      · exact hno _ (by omega) hgt2 hstepC
    · rintro rfl
      exact ⟨⟨n, t, j, rfl⟩, hstepC, by omega, hnoC⟩
  have hC_card_frame : ∀ n, (sliceFinset C (fStart n) (fStart (n + 1))).card ≤ T * W := fun n ↦ by
    have hsub : sliceFinset C (fStart n) (fStart (n + 1)) ⊆
        (Finset.univ : Finset (Fin T × Fin W)).image fun p ↦ pos n p.1.1 p.2.1 := by
      intro c hc
      obtain ⟨h1, h2, m, tm, jm, rfl⟩ := mem_sliceFinset_iff.1 hc
      have hmn := padPos_frame_eq hT hW tm.2 jm.2 h1 h2
      subst hmn; exact Finset.mem_image.2 ⟨(tm, jm), Finset.mem_univ _, rfl⟩
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
  have hBndC : ¬ HasUnbCountBetween C H :=
    not_hasUnbCountBetween_of_slice_bdd' (M := T * W) fun g₁ g₂ hcon ↦ by
      obtain ⟨n, rfl, rfl⟩ := (hconH g₁ g₂).1 hcon; exact hC_card_frame n
  have hBndVis : ¬ HasUnbCountBetween Vis H :=
    not_hasUnbCountBetween_of_slice_bdd' (M := T * W) fun g₁ g₂ hcon ↦ by
      obtain ⟨n, rfl, rfl⟩ := (hconH g₁ g₂).1 hcon
      exact le_trans (Finset.card_le_card fun x hx ↦ by
        have hm := mem_sliceFinset_iff.1 hx
        exact mem_sliceFinset_iff.2 ⟨hm.1, hm.2.1, hVisC hm.2.2⟩) (hC_card_frame n)
  have hVis_gap : ∀ (n : ℕ) (j : Fin (v.length + 1)) (y : ℕ),
      ConsecIn Vis (pos n 0 j.1) y → pos n 0 j.1 + (n + 2) ≤ y := by
    intro n j y hcon
    have hcon' := (consecIn_iff Vis _ _).1 hcon
    have hyC : y ∈ C := hVisC hcon'.2.1
    by_contra hlt
    push Not at hlt
    have hstep := (hconC_step n ⟨0, hT0⟩ ⟨j.1, by have := j.2; omega⟩ _).2 rfl
    exact ((consecIn_iff C _ _).1 hstep).2.2.2 y hcon'.2.2.1 hlt hyC
  -- Now supply the existential witnesses `(off, R, C, Enc, lblSet, encLblSet)`!
  refine ⟨off, R, C, Enc, lblSet, encLblSet,
    hHinf, hHR, hRC, hEncC, hBndVis, hBndC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `allBlocksEqual`
    intro Fsub hFsub hFsub_inf hFsub_sep
    have hex_idx : ∀ r, ∃ m, nthElem Fsub r = fStart m := fun r ↦ by
      have hm : nthElem Fsub r ∈ H := hFsub (nthElem_mem hFsub_inf r)
      rw [hH_eq] at hm
      obtain ⟨m, hm'⟩ := hm; exact ⟨m, hm'.symm⟩
    choose idx hidx using hex_idx
    have hidx_strict : StrictMono idx := fun a b hab ↦
      hfStart_strict.lt_iff_lt.1 (by
        rw [← hidx a, ← hidx b]
        exact strictMono_nthElem hFsub_inf hab)
    have hidx_sep : ∀ r, idx r + 2 ≤ idx (r + 1) := fun r ↦ by
      have h1 : fStart (idx r) ∈ Fsub := hidx r ▸ nthElem_mem hFsub_inf r
      have h2 : fStart (idx (r + 1)) ∈ Fsub := hidx (r + 1) ▸ nthElem_mem hFsub_inf (r + 1)
      obtain ⟨h, hhH, hlt1, hlt2⟩ := hFsub_sep _ _ h1 h2
        (hfStart_strict (hidx_strict (Nat.lt_succ_self r)))
      have hhH' : h ∈ H := hhH
      rw [hH_eq] at hhH'; obtain ⟨m, rfl⟩ := hhH'
      have := hfStart_strict.lt_iff_lt.1 hlt1; have := hfStart_strict.lt_iff_lt.1 hlt2; omega
    let CU := {c | c ∈ Vis ∧ ∃ h h', h ∈ Fsub ∧ ConsecIn H h h' ∧ h ≤ c ∧ c < h'}
    let CD := {c | c ∈ Vis ∧ ∃ h h' h'', h ∈ Fsub ∧ ConsecIn H h h' ∧
      ConsecIn H h' h'' ∧ h' ≤ c ∧ c < h''}
    have hCU_sl : ∀ r, sliceFinset CU (nthElem Fsub r) (nthElem Fsub (r + 1)) =
        (Finset.univ : Finset (Fin (v.length + 1))).image fun j ↦ pos (idx r) 0 j.1 := by
      intro r; ext c
      simp only [mem_sliceFinset_iff, Set.mem_ofPred_eq, CU, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hc1, hc2, hcVis, h, h', hhFsub, hch, h1, h2⟩
        obtain ⟨p, rfl, rfl⟩ := (hconH h h').1 hch
        rw [hVis_eq] at hcVis; obtain ⟨m, j, rfl⟩ := hcVis
        have hmp : m = p := padPos_frame_eq hT hW hT0 (by have := j.2; omega) h1 h2
        subst hmp
        rw [hidx r] at hc1; rw [hidx (r + 1)] at hc2
        have hge : idx r ≤ m := by
          by_contra hlt
          have := padCellPos_lt_next (T := T) (W := W) (n := m) hT0 (by have := j.2; omega)
          have := hfStart_strict.monotone (show m + 1 ≤
            idx r by omega); dsimp only [pos, fStart] at *; omega
        have hlt : m < idx (r + 1) := by
          by_contra hge2
          have := hfStart_strict.monotone (show idx (r + 1) ≤ m by omega)
          have : padFrameStart T W m ≤ padCellPos T W m 0 j.1 :=
            padFrameStart_le_padCellPos T W m 0 j.1
          dsimp only [pos, fStart] at *; omega
        have hmeq : m = idx r := by
          by_contra hne
          have hcon_f := (consecIn_iff Fsub _ _).1 ((consecIn_iff_nthElem hFsub_inf _ _).2 ⟨r, rfl,
            rfl⟩)
          rw [hidx r, hidx (r + 1)] at hcon_f
          exact hcon_f.2.2.2 (fStart m) (hfStart_strict (by omega)) (hfStart_strict hlt) hhFsub
        subst hmeq; exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        rw [hidx r, hidx (r + 1)]
        have hle := hfStart_strict.monotone
          (show idx r + 1 ≤ idx (r + 1) by have := hidx_sep r; omega)
        exact ⟨Nat.add_le_add_left (padFrameStart_le_padCellPos _ _ _ _ _) off,
          lt_of_lt_of_le (Nat.add_lt_add_left
            (padCellPos_lt_next hT0 (by have := j.2; omega)) off) hle,
          by rw [hVis_eq]; exact ⟨idx r, j, rfl⟩, fStart (idx r), fStart (idx r + 1),
          hidx r ▸ nthElem_mem hFsub_inf r, (hconH _ _).2 ⟨idx r, rfl, rfl⟩,
          Nat.add_le_add_left (padFrameStart_le_padCellPos _ _ _ _ _) off,
          Nat.add_lt_add_left (padCellPos_lt_next hT0 (by have := j.2; omega)) off⟩
    have hCD_sl : ∀ r, sliceFinset CD (nthElem Fsub r) (nthElem Fsub (r + 1)) =
        (Finset.univ : Finset (Fin (v.length + 1))).image fun j ↦ pos (idx r + 1) 0 j.1 := by
      intro r; ext c
      simp only [mem_sliceFinset_iff, Set.mem_ofPred_eq, CD, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hc1, hc2, hcVis, h, h', h'', hhFsub, hch1, hch2, h1, h2⟩
        obtain ⟨p, rfl, rfl⟩ := (hconH h h').1 hch1
        obtain ⟨p', hp1, rfl⟩ := (hconH _ h'').1 hch2
        have hpp : p + 1 = p' := hfStart_strict.injective hp1
        subst hpp
        rw [hVis_eq] at hcVis; obtain ⟨m, j, rfl⟩ := hcVis
        have hmp : m = p + 1 := padPos_frame_eq hT hW hT0 (by have := j.2; omega) h1 h2
        subst hmp
        rw [hidx r] at hc1; rw [hidx (r + 1)] at hc2
        have hge : idx r ≤ p := by
          by_contra hlt
          have hsep_p : p + 2 ≤ idx r := by
            have := hFsub_sep (fStart p) (fStart (idx r)) hhFsub (hidx r ▸ nthElem_mem hFsub_inf r)
              (hfStart_strict (by omega))
            obtain ⟨z, hzH, hz1, hz2⟩ := this
            have hzH' : z ∈ H := hzH
            rw [hH_eq] at hzH'; obtain ⟨q, rfl⟩ := hzH'
            have := hfStart_strict.lt_iff_lt.1 hz1; have := hfStart_strict.lt_iff_lt.1 hz2; omega
          have h1 := padCellPos_lt_next (T := T) (W := W) (n := p + 1) (j := j.1) hT0
            (by have := j.2; omega)
          have h2 := hfStart_strict.monotone (show p + 1 + 1 ≤ idx r by omega)
          dsimp only [pos, fStart] at h1 h2 hc1; omega
        have hlt : p < idx (r + 1) := by
          by_contra hge2
          have := hfStart_strict.monotone (show idx (r + 1) ≤ p + 1 by omega)
          have : padFrameStart T W (p + 1) ≤ padCellPos T W (p + 1) 0 j.1 :=
            padFrameStart_le_padCellPos T W (p + 1) 0 j.1
          dsimp only [pos, fStart] at *; omega
        have hpeq : p = idx r := by
          by_contra hne
          have hcon_f := (consecIn_iff Fsub _ _).1 ((consecIn_iff_nthElem hFsub_inf _ _).2 ⟨r, rfl,
            rfl⟩)
          rw [hidx r, hidx (r + 1)] at hcon_f
          exact hcon_f.2.2.2 (fStart p) (hfStart_strict (by omega)) (hfStart_strict hlt) hhFsub
        subst hpeq; exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        rw [hidx r, hidx (r + 1)]
        have hle := hfStart_strict.monotone (hidx_sep r)
        exact ⟨le_trans (le_of_lt (hfStart_strict (Nat.lt_succ_self (idx r))))
            (Nat.add_le_add_left (padFrameStart_le_padCellPos _ _ _ _ _) off),
          lt_of_lt_of_le (Nat.add_lt_add_left
            (padCellPos_lt_next hT0 (by have := j.2; omega)) off) hle,
          by rw [hVis_eq]; exact ⟨idx r + 1, j, rfl⟩,
          fStart (idx r), fStart (idx r + 1), fStart (idx r + 2),
          hidx r ▸ nthElem_mem hFsub_inf r, (hconH _ _).2 ⟨idx r, rfl, rfl⟩,
          (hconH _ _).2 ⟨idx r + 1, rfl, rfl⟩,
          Nat.add_le_add_left (padFrameStart_le_padCellPos _ _ _ _ _) off,
          Nat.add_lt_add_left (padCellPos_lt_next hT0 (by have := j.2; omega)) off⟩
    have hCardU : ∀ r, (sliceFinset CU (nthElem Fsub r) (nthElem Fsub (r + 1))).card =
      v.length + 1 :=
      fun r ↦ by
        rw [hCU_sl r, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦
          Fin.ext (hpos_inj hT0 (by have := j₁.2; omega) hT0 (by have := j₂.2; omega) h).2.2),
          Finset.card_fin]
    have hCardD : ∀ r, (sliceFinset CD (nthElem Fsub r) (nthElem Fsub (r + 1))).card =
      v.length + 1 :=
      fun r ↦ by
        rw [hCD_sl r, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦
          Fin.ext (hpos_inj hT0 (by have := j₁.2; omega) hT0 (by have := j₂.2; omega) h).2.2),
          Finset.card_fin]
    have hembU : ∀ r (j : Fin (v.length + 1)),
        ((sliceFinset CU (nthElem Fsub r) (nthElem Fsub (r + 1))).orderEmbOfFin (hCardU r) j : ℕ) =
          pos (idx r) 0 j.1 := fun r j ↦ by
      have hst : StrictMono (fun i : Fin (v.length + 1) ↦ pos (idx r) 0 i.1) := fun a b hab ↦
        Nat.add_lt_add_left (padCellPos_row0_lt hab) off
      have hcast : ∀ {S₁ S₂ : Finset ℕ} (hS : S₁ = S₂) (hm₁ : S₁.card = v.length + 1)
          (hm₂ : S₂.card = v.length + 1), S₁.orderEmbOfFin hm₁ j = S₂.orderEmbOfFin hm₂ j := by
        intro S₁ S₂ hS hm₁ hm₂; subst hS; rfl
      exact (hcast (hCU_sl r) (hCardU r) (by rw [← hCU_sl r]; exact hCardU r)).trans
        (orderEmbOfFin_image_strictMono hst _ j)
    have hembD : ∀ r (j : Fin (v.length + 1)),
        ((sliceFinset CD (nthElem Fsub r) (nthElem Fsub (r + 1))).orderEmbOfFin (hCardD r) j : ℕ) =
          pos (idx r + 1) 0 j.1 := fun r j ↦ by
      have hst : StrictMono (fun i : Fin (v.length + 1) ↦ pos (idx r + 1) 0 i.1) := fun a b hab ↦
        Nat.add_lt_add_left (padCellPos_row0_lt hab) off
      have hcast : ∀ {S₁ S₂ : Finset ℕ} (hS : S₁ = S₂) (hm₁ : S₁.card = v.length + 1)
          (hm₂ : S₂.card = v.length + 1), S₁.orderEmbOfFin hm₁ j = S₂.orderEmbOfFin hm₂ j := by
        intro S₁ S₂ hS hm₁ hm₂; subst hS; rfl
      exact (hcast (hCD_sl r) (hCardD r) (by rw [← hCD_sl r]; exact hCardD r)).trans
        (orderEmbOfFin_image_strictMono hst _ j)
    refine rowMatchSem_of_padded_frames (Nat.succ_pos _) hFsub_inf hVisInf hVisInf
      (fun _ h ↦ (Set.mem_ofPred_eq ▸ h).1) (fun _ h ↦ (Set.mem_ofPred_eq ▸ h).1)
      hCardU hCardD ?_ ?_ ?_ ?_
    · intro r j; rw [hembU r j, hembD r j]
      rcases j with ⟨j, hj⟩
      cases j with
      | zero => exact ⟨none, none, hu_hash (idx r), hu_hash (idx r + 1), rfl⟩
      | succ j =>
        exact ⟨some (v[j]'(by omega)), some (v[j]'(by omega)),
          hu_letter (idx r) ⟨j, by omega⟩, hu_letter (idx r + 1) ⟨j, by omega⟩, rfl⟩
    · intro r j hj
      rw [hembU r ⟨j, by omega⟩, hembU r ⟨j + 1, hj⟩, hembD r ⟨j, by omega⟩, hembD r ⟨j + 1, hj⟩]
      have h0 : ∀ m (i : Fin (v.length + 1)), ∃ o : Option α, u (pos m 0 i.1) = some o := by
        rintro m ⟨i, hi⟩
        cases i with
        | zero => exact ⟨none, hu_hash m⟩
        | succ i => exact ⟨some (v[i]'(by omega)), hu_letter m ⟨i, by omega⟩⟩
      obtain ⟨a₁, ha₁⟩ := h0 (idx r) ⟨j, by omega⟩
      obtain ⟨a₂, ha₂⟩ := h0 (idx r) ⟨j + 1, hj⟩
      obtain ⟨b₁, hb₁⟩ := h0 (idx r + 1) ⟨j, by omega⟩
      obtain ⟨b₂, hb₂⟩ := h0 (idx r + 1) ⟨j + 1, hj⟩
      exact ⟨a₁, a₂, b₁, b₂, ha₁, ha₂, hb₁, hb₂, trivial⟩
    · intro r j y hcon; rw [hembU r j] at hcon ⊢
      have := hVis_gap (idx r) j y hcon
      have hge : r ≤ idx r := hidx_strict.id_le r
      omega
    · intro r j y hcon; rw [hembD r j] at hcon ⊢
      have := hVis_gap (idx r + 1) j y hcon
      have hge : r ≤ idx r := hidx_strict.id_le r
      omega
  · -- 2. `lblPartition`
    rintro _ ⟨n, t, j, rfl⟩
    refine ⟨⟨g t j, n, t, j, rfl, rfl⟩, fun a b ⟨n₁, t₁, j₁, h1, ha⟩ ⟨n₂, t₂, j₂, h2, hb⟩ ↦ ?_⟩
    obtain ⟨rfl, ht1, hj1⟩ := hpos_inj t.2 j.2 t₁.2 j₁.2 h1
    obtain ⟨rfl, ht2, hj2⟩ := hpos_inj t.2 j.2 t₂.2 j₂.2 h2
    rw [← ha, ← hb]; congr 1 <;> exact Fin.ext (by omega)
  · -- 3. `rowLocal`
    intro r₁ r₂ hcon
    obtain ⟨n, t, rfl, rfl⟩ := (hconR r₁ r₂).1 hcon
    have hr2_eq : (off + if _ht : t.1 + 1 < T then padCellPos T W n (t.1 + 1) 0
        else padFrameStart T W (n + 1)) = pos n t.1 0 + W * (n + 2) := by
      rw [padCellPos_row_step' t]; dsimp only [pos]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨pos n t.1 1, ⟨n, t, ⟨1, by omega⟩, rfl⟩,
        by simp only [pos, padCellPos_eq]; nlinarith only [],
        by rw [hr2_eq]; simp only [pos, padCellPos_eq]; nlinarith only [hW]⟩
    · exact ⟨g t ⟨0, by omega⟩, ⟨n, t, ⟨0, by omega⟩, rfl, rfl⟩, hLeftG t (by omega)⟩
    · intro c hcLast
      obtain ⟨r₁', r₂', hcon', hc1, hc2, hcC, hmax⟩ := (isLastInFrame_iff R C c).1 hcLast
      obtain ⟨m, t', rfl, rfl⟩ := (hconR r₁' r₂').1 hcon'
      obtain ⟨m₂, t₂, j₂, rfl⟩ := hcC
      have hr2'_eq := padCellPos_row_step' (T := T) (W := W) (n := m) t'
      have hm_eq : m₂ = m := padPos_frame_eq hT hW t₂.2 j₂.2
        (le_trans (Nat.add_le_add_left (padFrameStart_le_padCellPos _ _ _ _ _) off) hc1)
        (lt_of_lt_of_le hc2 (by
          split_ifs with ht'
          · exact Nat.add_le_add_left (le_of_lt (padCellPos_lt_next ht' (by omega))) off
          · exact le_rfl))
      subst hm_eq
      rw [hr2'_eq] at hc2
      have ht_eq : t₂ = t' := Fin.ext (padCellPos_row_eq_of_bounds' (T := T) j₂.2
        (Nat.le_of_add_le_add_left hc1) (by dsimp only [pos] at hc2; omega))
      subst ht_eq
      have hlast_le := hmax (pos m₂ t₂.1 (W - 1)) ⟨m₂, t₂, ⟨W - 1, by omega⟩, rfl⟩
        (by
          have hW1 : W - 1 < W := by omega
          rw [hr2'_eq]; simp only [pos, padCellPos_eq]; nlinarith only [hW1])
      have hj_last : j₂ = ⟨W - 1, by omega⟩ := by
        apply Fin.ext; simp only [pos, padCellPos_eq] at hlast_le ⊢
        have := Nat.le_of_mul_le_mul_right (by omega : (t₂.1 * W + (W - 1)) * (m₂ + 2) ≤
          (t₂.1 * W + j₂.1) * (m₂ + 2)) (by omega : 0 < m₂ + 2)
        have := j₂.2; omega
      rw [hj_last]
      exact ⟨g t₂ ⟨W - 1, by omega⟩, ⟨m₂, t₂, ⟨W - 1, by omega⟩, rfl, rfl⟩, hRightG t₂ (by omega)⟩
    · intro x y hx1 hy2 hconC
      obtain ⟨mx, tx, jx, rfl⟩ := ((consecIn_iff C x y).1 hconC).1
      have hy_eq := (hconC_step mx tx jx y).1 hconC
      rw [hr2_eq] at hy2
      have hmx : mx = n := padPos_frame_eq hT hW tx.2 jx.2
        (le_trans (Nat.add_le_add_left (padFrameStart_le_padCellPos _ _ _ _ _) off) hx1)
        (lt_of_lt_of_le (lt_trans (by omega : pos mx tx.1 jx.1 < pos mx tx.1 jx.1 + (mx + 2))
          (hy_eq ▸ hy2)) (by
            have htw : (t.1 + 1) * W ≤ T * W := Nat.mul_le_mul_right W t.2
            simp only [pos, padCellPos_eq, padFrameStart_succ]
            nlinarith only [htw]))
      subst hmx
      have htx : tx = t := Fin.ext (padCellPos_row_eq_of_bounds' (T := T) jx.2
        (Nat.le_of_add_le_add_left hx1)
        (by rw [hy_eq] at hy2; dsimp only [pos] at hy2; omega))
      subst htx
      have hjx1 : jx.1 + 1 < W := by
        rw [hy_eq] at hy2; simp only [pos, padCellPos_eq] at hy2
        have h1 : (tx.1 * W + jx.1 + 1) * (mx + 2) < (tx.1 * W + W) * (mx + 2) := by
          linarith only [hy2]
        have h2 := Nat.lt_of_mul_lt_mul_right h1; omega
      have hy_pos : y = pos mx tx.1 (jx.1 + 1) := by
        rw [hy_eq]; simp only [pos, padCellPos_eq]; ring
      rw [hy_pos]
      exact ⟨g tx jx, g tx ⟨jx.1 + 1, hjx1⟩, ⟨mx, tx, jx, rfl, rfl⟩,
        ⟨mx, tx, ⟨jx.1 + 1, hjx1⟩, rfl, rfl⟩, hHorizG tx jx hjx1⟩
  · -- 4. `haltingLastRow`
    intro f₁ f₂ hcon rL hr1 hr2 hconR_last
    obtain ⟨n, rfl, rfl⟩ := (hconH f₁ f₂).1 hcon
    obtain ⟨m, t, rfl, hm_end⟩ := (hconR rL _).1 hconR_last
    have hmn : m = n := padPos_frame_eq hT hW t.2 (by omega) hr1 hr2
    subst hmn
    have ht_last : t = ⟨T - 1, by omega⟩ := by
      apply Fin.ext; dsimp only; by_contra hne
      have hlt : t.1 + 1 < T := by have := t.2; omega
      simp only [hlt, ↓reduceDIte] at hm_end
      have := padCellPos_lt_next (T := T) (W := W) (n := m) hlt (by omega : 0 < W)
      dsimp only [fStart] at hm_end; omega
    rw [ht_last]
    obtain ⟨j, hjHalt⟩ := hHaltG (by omega : T - 1 < T)
    exact ⟨pos m (T - 1) j.1, ⟨m, ⟨T - 1, by omega⟩, j, rfl⟩,
      by simp only [pos, padCellPos_eq]; nlinarith only [],
      Nat.add_lt_add_left (padCellPos_lt_next (by omega : T - 1 < T) j.2) off,
      g ⟨T - 1, by omega⟩ j, ⟨m, ⟨T - 1, by omega⟩, j, rfl, rfl⟩, hjHalt⟩
  · -- 5. `rowStepMatch`
    exact padGrid_rowStepMatch_off hT hW M g hTileG H R C lblSet hH_eq rfl rfl (fun _ ↦ rfl)
      hCinf hconH hconR hconC_step
  · -- 6. `optLblPartition` on `Enc`
    rintro _ ⟨n, r, rfl⟩
    refine ⟨⟨(none :: v.map some)[r.1], n, r, rfl, rfl⟩,
      fun o₁ o₂ ⟨n₁, r₁, h1, ho1⟩ ⟨n₂, r₂, h2, ho2⟩ ↦ ?_⟩
    have hr_lt : ∀ r' : Fin (v.length + 1), h₀ + 1 + r'.1 * k < W := fun r' ↦ by
      have : r'.1 * k ≤ v.length * k := Nat.mul_le_mul_right k (by have := r'.2; omega); omega
    obtain ⟨rfl, _, h1j⟩ := hpos_inj hT0 (hr_lt r) hT0 (hr_lt r₁) h1
    obtain ⟨rfl, _, h2j⟩ := hpos_inj hT0 (hr_lt r) hT0 (hr_lt r₂) h2
    have hr1 : r₁ = r := Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) (by omega))
    have hr2 : r₂ = r := Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) (by omega))
    subst hr1; subst hr2
    rw [← ho1, ← ho2]
  · -- 7. `varInitRow`
    intro f₁ f₂ r₁ hconH' hconR'
    obtain ⟨n, rfl, rfl⟩ := (hconH f₁ f₂).1 hconH'
    obtain ⟨n', t', hf_eq, rfl⟩ := (hconR _ r₁).1 hconR'
    have h0eq : pos n 0 0 = pos n' t'.1 0 := by simpa [pos, fStart, padCellPos_eq] using hf_eq
    obtain ⟨rfl, ht0, _⟩ := hpos_inj hT0 (by omega) t'.2 (by omega) h0eq
    have ht0' : t' = ⟨0, hT0⟩ := Fin.ext ht0.symm
    rw [ht0']
    have hr1_eq : (off + if _ht : (0 : ℕ) + 1 < T then padCellPos T W n (0 + 1) 0
        else padFrameStart T W (n + 1)) = fStart n + W * (n + 2) := by
      rw [padCellPos_row_step' ⟨0, hT0⟩]; simp only [fStart, padCellPos_eq]; ring
    have hlen_end : h₀ + 1 + v.length * k < W := by omega
    refine ⟨pos n 0 h₀, pos n 0 (h₀ + 1), pos n 0 (h₀ + 1 + v.length * k),
      ⟨n, ⟨0, hT0⟩, ⟨h₀, by omega⟩, rfl⟩,
      by
        have h1 : padCellPos T W n 0 0 < padCellPos T W n 0 h₀ := padCellPos_row0_lt (by omega)
        have h0 : fStart n = pos n 0 0 := by simp [fStart, pos, padCellPos_eq]
        rw [h0]; exact Nat.add_lt_add_left h1 off,
      by
        rw [hr1_eq]; dsimp only [pos, fStart]
        rw [Nat.add_assoc]; exact Nat.add_lt_add_left (padCellPos_row0_lt_end (by omega)) off,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨m, tm, jm, rfl⟩ hc1 hc2
      have hmn := padPos_frame_eq hT hW tm.2 jm.2 hc1
        (lt_trans hc2 (Nat.add_lt_add_left (padCellPos_lt_next hT0 (by omega)) off))
      subst hmn
      have htm : tm = ⟨0, hT0⟩ := Fin.ext (padCellPos_row_eq_of_bounds' (T := T) jm.2 (by
        have h0 : fStart m = off + padCellPos T W m 0 0 := by simp [fStart, padCellPos_eq]
        rw [h0] at hc1; exact Nat.le_of_add_le_add_left hc1) (by
        have hlt1 := Nat.lt_of_add_lt_add_left hc2
        have hlt2 : padCellPos T W m 0 h₀ < padCellPos T W m 0 0 + W * (m + 2) := by
          simpa [padCellPos_eq] using
            padCellPos_row0_lt_end (T := T) (W := W) (n := m) (j := h₀) (by omega)
        exact lt_trans hlt1 hlt2))
      rw [htm]
      have hjm : jm.1 < h₀ := by
        rw [htm] at hc2; simp only [pos, padCellPos_eq] at hc2
        have h1 := Nat.lt_of_add_lt_add_left (Nat.lt_of_add_lt_add_left hc2)
        simp only [zero_mul, zero_add] at h1
        exact Nat.lt_of_mul_lt_mul_right h1
      exact ⟨m, ⟨0, hT0⟩, jm, rfl, hLinit jm hjm⟩
    · exact ⟨n, ⟨0, hT0⟩, ⟨h₀, by omega⟩, rfl, hHinit (by omega)⟩
    · exact (hconC_step n ⟨0, hT0⟩ ⟨h₀, by omega⟩ _).2 (by simp only [pos, padCellPos_eq]; ring)
    · rw [hr1_eq]; dsimp only [pos, fStart]
      rw [Nat.add_assoc]; exact Nat.add_lt_add_left (padCellPos_row0_lt_end (by omega)) off
    · refine ⟨n, ⟨0, hT0⟩, ⟨h₀ + 1, by omega⟩, rfl, ?_⟩
      simpa [wIn] using hTinit 0 (by omega) (by omega)
    · exact Nat.add_le_add_left (padCellPos_row0_le (by omega)) off
    · rw [hr1_eq]; dsimp only [pos, fStart]
      rw [Nat.add_assoc off]; exact Nat.add_lt_add_left (padCellPos_row0_lt_end hlen_end) off
    · refine ⟨pos n 0 (h₀ + 2 + v.length * k), ⟨n, ⟨0, hT0⟩, ⟨h₀ + 2 +
      v.length * k, by omega⟩, rfl⟩,
        Nat.add_lt_add_left (padCellPos_row0_lt (by omega)) off,
        by
          rw [hr1_eq]; dsimp only [pos, fStart]; rw [Nat.add_assoc off]
          exact Nat.add_lt_add_left (padCellPos_row0_lt_end (by omega)) off⟩
    · rintro _ ⟨m, tm, jm, rfl⟩ hc1 hc2
      rw [hr1_eq] at hc2
      have hmn := padPos_frame_eq hT hW tm.2 jm.2
        (le_trans (Nat.add_le_add_left (padFrameStart_le_padCellPos _ _ _ _ _) off) (le_of_lt hc1))
        (lt_of_lt_of_le hc2 (by
          simp only [fStart, padFrameStart_succ]
          have h1W : 1 * W ≤ T * W := Nat.mul_le_mul_right W hT
          nlinarith only [h1W]))
      subst hmn
      have htm : tm = ⟨0, hT0⟩ := Fin.ext (padCellPos_row_eq_of_bounds' (T := T) jm.2 (by
        have h0 : padCellPos T W m 0 0 ≤ padCellPos T W m 0 (h₀ + 1 + v.length * k) :=
          padCellPos_row0_le (by omega)
        exact le_trans h0 (le_of_lt (Nat.lt_of_add_lt_add_left hc1))) (by
        dsimp only [fStart, pos] at hc2
        rw [Nat.add_assoc] at hc2
        have h1 := Nat.lt_of_add_lt_add_left hc2
        simpa [padCellPos_eq] using h1))
      rw [htm]
      have hjm : h₀ + 1 + wIn.tail.length ≤ jm.1 := by
        rw [htm] at hc1; simp only [pos, padCellPos_eq] at hc1
        have h1 := Nat.lt_of_add_lt_add_left (Nat.lt_of_add_lt_add_left hc1)
        simp only [zero_mul, zero_add] at h1
        have := Nat.lt_of_mul_lt_mul_right h1
        omega
      exact ⟨m, ⟨0, hT0⟩, jm, rfl, hRinit jm hjm⟩
    · exact ⟨n, ⟨0, Nat.zero_lt_succ _⟩, by simp⟩
    · exact ⟨n, ⟨v.length, Nat.lt_succ_self _⟩, rfl⟩
    · exact ⟨n, ⟨0, Nat.zero_lt_succ _⟩, by simp, rfl⟩
    · rintro _ ⟨m, r, rfl⟩ hz1 hz2
      have hr_lt : h₀ + 1 + r.1 * k < W := by
        have : r.1 * k ≤ v.length * k := Nat.mul_le_mul_right k (by have := r.2; omega); omega
      have hmn := padPos_frame_eq hT hW hT0 hr_lt hz1 hz2
      subst hmn
      have hrle : r.1 * k ≤ v.length * k := Nat.mul_le_mul_right k (by have := r.2; omega)
      exact ⟨Nat.add_le_add_left (padCellPos_row0_le (by omega)) off,
        Nat.add_le_add_left (padCellPos_row0_le (by omega)) off⟩
    · intro p q hconEnc hp hq
      have hcon' := (consecIn_iff Enc p q).1 hconEnc
      obtain ⟨mp, rp, rfl⟩ := hcon'.1
      obtain ⟨mq, rq, rfl⟩ := hcon'.2.1
      have hr_lt : ∀ r' : Fin (v.length + 1), h₀ + 1 + r'.1 * k < W := fun r' ↦ by
        have : r'.1 * k ≤ v.length * k := Nat.mul_le_mul_right k (by have := r'.2; omega); omega
      have hmp : mp = n := padPos_frame_eq hT hW hT0 (hr_lt rp)
        (le_trans (Nat.add_le_add_left (padFrameStart_le_padCellPos _ _ _ _ _) off) hp)
        (lt_of_lt_of_le (lt_of_lt_of_le hcon'.2.2.1 hq)
          (le_of_lt (Nat.add_lt_add_left (padCellPos_lt_next hT0 hlen_end) off)))
      have hmq : mq = n := padPos_frame_eq hT hW hT0 (hr_lt rq)
        (le_trans (Nat.add_le_add_left (padFrameStart_le_padCellPos _ _ _ _ _) off)
          (le_trans hp (le_of_lt hcon'.2.2.1)))
        (lt_of_le_of_lt hq (Nat.add_lt_add_left (padCellPos_lt_next hT0 hlen_end) off))
      rcases hmp.symm with rfl; rcases hmq.symm with rfl
      have hrp_lt_rq : rp.1 < rq.1 := by
        have hlt := Nat.lt_of_add_lt_add_left hcon'.2.2.1
        simp only [padCellPos_eq] at hlt
        have h1 := Nat.lt_of_add_lt_add_left hlt
        simp only [zero_mul, zero_add] at h1
        have h2 := Nat.lt_of_mul_lt_mul_right h1
        exact Nat.lt_of_mul_lt_mul_right (by omega : rp.1 * k < rq.1 * k)
      have hrq_eq : rq.1 = rp.1 + 1 := by
        by_contra hne
        have hmid_lt : rp.1 + 1 < v.length + 1 := by have := rq.2; omega
        have hlt2 : rp.1 + 1 < rq.1 := by omega
        have hmul1 : rp.1 * k < (rp.1 + 1) * k := by rw [Nat.add_mul, one_mul]; omega
        have hmul2 : (rp.1 + 1) * k < rq.1 * k := Nat.mul_lt_mul_of_pos_right hlt2 (by omega)
        exact hcon'.2.2.2 (pos n 0 (h₀ + 1 + (rp.1 + 1) * k))
          (Nat.add_lt_add_left (padCellPos_row0_lt (by omega)) off)
          (Nat.add_lt_add_left (padCellPos_row0_lt (by omega)) off)
          ⟨n, ⟨rp.1 + 1, hmid_lt⟩, rfl⟩
      have hrp_lt_v : rp.1 < v.length := by have := rq.2; omega
      have hrq_fin : rq = ⟨rp.1 + 1, by omega⟩ := Fin.ext hrq_eq
      refine ⟨v[rp.1]'hrp_lt_v, ⟨n, rq, rfl, by rw [hrq_fin]; simp⟩, ?_⟩
      have hch := isRightChain_of_consec (C := C) (lbl := lblSet)
        (pos := fun idx ↦ pos n 0 idx) (as := tm0LetterBlock e (v[rp.1]'hrp_lt_v))
        (k := h₀ + 1 + rp.1 * k)
        (fun i hi ↦ by
          rw [length_tm0LetterBlock] at hi
          have hiW : h₀ + 1 + rp.1 * k + i < W := by
            have h1 : (rp.1 + 1) * k ≤ v.length * k := Nat.mul_le_mul_right k (by omega)
            rw [Nat.add_mul, one_mul] at h1; omega
          exact (hconC_step n ⟨0, hT0⟩ ⟨h₀ + 1 + rp.1 * k + i, hiW⟩ _).2
            (by simp only [pos, padCellPos_eq]; ring))
        (fun i hi ↦ by
          rw [length_tm0LetterBlock] at hi
          have hiW : h₀ + 1 + rp.1 * k + 1 + i < W := by
            have h1 : (rp.1 + 1) * k ≤ v.length * k := Nat.mul_le_mul_right k (by omega)
            rw [Nat.add_mul, one_mul] at h1; omega
          have hidx_eq : h₀ + 1 + (1 + (rp.1 * k + i)) = h₀ + 1 + rp.1 * k + 1 + i := by omega
          refine ⟨n, ⟨0, hT0⟩, ⟨h₀ + 1 + rp.1 * k + 1 + i, hiW⟩, rfl, ?_⟩
          have hT_i := hTinit (1 + (rp.1 * k + i)) (by
            rw [htail_len]
            have h1 : (rp.1 + 1) * k ≤ v.length * k := Nat.mul_le_mul_right k (by omega)
            rw [Nat.add_mul, one_mul] at h1; omega)
            (by omega)
          have hw_i : wIn.tail[1 + (rp.1 * k + i)]'(by
              rw [htail_len]
              have h1 : (rp.1 + 1) * k ≤ v.length * k := Nat.mul_le_mul_right k (by omega)
              rw [Nat.add_mul, one_mul] at h1; omega) =
              (tm0LetterBlock e (v[rp.1]'hrp_lt_v))[i]'(by simp [hi]) := by
            have h1 : 1 + (rp.1 * k + i) = (rp.1 * k + i) + 1 := by omega
            simp only [wIn, List.cons_append, List.tail_cons, h1, List.getElem_cons_succ]
            exact flatMap_tm0LetterBlock_getElem hk e v rp.1 hrp_lt_v i hi
          rw [hw_i] at hT_i
          simpa only [hidx_eq] using hT_i)
      have hend_eq : h₀ + 1 + rp.1 * k + (tm0LetterBlock e (v[rp.1]'hrp_lt_v)).length =
          h₀ + 1 + rq.1 * k := by rw [length_tm0LetterBlock, hrq_eq]; ring
      simpa only [hend_eq] using hch
  · -- 8. `inputMatch`
    intro Fsub hFsub hFsub_inf
    have hex_idx : ∀ r, ∃ m, nthElem Fsub r = fStart m := fun r ↦ by
      have hm : nthElem Fsub r ∈ H := hFsub (nthElem_mem hFsub_inf r)
      rw [hH_eq] at hm
      obtain ⟨m, hm'⟩ := hm; exact ⟨m, hm'.symm⟩
    choose idx hidx using hex_idx
    have hidx_strict : StrictMono idx := fun a b hab ↦
      hfStart_strict.lt_iff_lt.1 (by
        rw [← hidx a, ← hidx b]
        exact strictMono_nthElem hFsub_inf hab)
    let CU := {c | c ∈ Vis ∧ ∃ h h', h ∈ Fsub ∧ ConsecIn H h h' ∧ h ≤ c ∧ c < h'}
    let CD := {c | c ∈ Enc ∧ ∃ h h', h ∈ Fsub ∧ ConsecIn H h h' ∧ h ≤ c ∧ c < h'}
    have hCU_sl : ∀ r, sliceFinset CU (nthElem Fsub r) (nthElem Fsub (r + 1)) =
        (Finset.univ : Finset (Fin (v.length + 1))).image fun j ↦ pos (idx r) 0 j.1 := by
      intro r; ext c
      simp only [mem_sliceFinset_iff, Set.mem_ofPred_eq, CU, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hc1, hc2, hcVis, h, h', hhFsub, hch, h1, h2⟩
        obtain ⟨p, rfl, rfl⟩ := (hconH h h').1 hch
        rw [hVis_eq] at hcVis; obtain ⟨m, j, rfl⟩ := hcVis
        have hmp := padPos_frame_eq hT hW hT0 (by have := j.2; omega) h1 h2
        subst hmp; rw [hidx r] at hc1; rw [hidx (r + 1)] at hc2
        have hge : idx r ≤ m := by
          by_contra hlt
          have := padCellPos_lt_next (T := T) (W := W) (n := m) hT0 (by have := j.2; omega)
          have := hfStart_strict.monotone (show m + 1 ≤
            idx r by omega); dsimp only [pos, fStart] at *; omega
        have hlt : m < idx (r + 1) := by
          by_contra hge2
          have := hfStart_strict.monotone (show idx (r + 1) ≤ m by omega)
          have : padFrameStart T W m ≤ padCellPos T W m 0 j.1 :=
            padFrameStart_le_padCellPos T W m 0 j.1
          dsimp only [pos, fStart] at *; omega
        have hmeq : m = idx r := by
          by_contra hne
          have hcon_f := (consecIn_iff Fsub _ _).1 ((consecIn_iff_nthElem hFsub_inf _ _).2 ⟨r, rfl,
            rfl⟩)
          rw [hidx r, hidx (r + 1)] at hcon_f
          exact hcon_f.2.2.2 (fStart m) (hfStart_strict (by omega)) (hfStart_strict hlt) hhFsub
        subst hmeq; exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        rw [hidx r, hidx (r + 1)]
        have hle := hfStart_strict.monotone (hidx_strict (Nat.lt_succ_self r))
        exact ⟨Nat.add_le_add_left (padFrameStart_le_padCellPos _ _ _ _ _) off,
          lt_of_lt_of_le (Nat.add_lt_add_left
            (padCellPos_lt_next hT0 (by have := j.2; omega)) off) hle,
          by rw [hVis_eq]; exact ⟨idx r, j, rfl⟩, fStart (idx r), fStart (idx r + 1),
          hidx r ▸ nthElem_mem hFsub_inf r, (hconH _ _).2 ⟨idx r, rfl, rfl⟩,
          Nat.add_le_add_left (padFrameStart_le_padCellPos _ _ _ _ _) off,
          Nat.add_lt_add_left (padCellPos_lt_next hT0 (by have := j.2; omega)) off⟩
    have hCD_sl : ∀ r, sliceFinset CD (nthElem Fsub r) (nthElem Fsub (r + 1)) =
        (Finset.univ : Finset (Fin (v.length + 1))).image
          fun j ↦ pos (idx r) 0 (h₀ + 1 + j.1 * k) := by
      intro r; ext c
      simp only [mem_sliceFinset_iff, Set.mem_ofPred_eq, CD, Finset.mem_image, Finset.mem_univ,
        true_and]
      have hr_lt : ∀ j : Fin (v.length + 1), h₀ + 1 + j.1 * k < W := fun j ↦ by
        have : j.1 * k ≤ v.length * k := Nat.mul_le_mul_right k (by have := j.2; omega); omega
      constructor
      · rintro ⟨hc1, hc2, ⟨m, j, rfl⟩, h, h', hhFsub, hch, h1, h2⟩
        obtain ⟨p, rfl, rfl⟩ := (hconH h h').1 hch
        have hmp := padPos_frame_eq hT hW hT0 (hr_lt j) h1 h2
        subst hmp; rw [hidx r] at hc1; rw [hidx (r + 1)] at hc2
        have hge : idx r ≤ m := by
          by_contra hlt
          have := padCellPos_lt_next (T := T) (W := W) (n := m) hT0 (hr_lt j)
          have := hfStart_strict.monotone (show m + 1 ≤
            idx r by omega); dsimp only [pos, fStart] at *; omega
        have hlt : m < idx (r + 1) := by
          by_contra hge2
          have := hfStart_strict.monotone (show idx (r + 1) ≤ m by omega)
          have : padFrameStart T W m ≤ padCellPos T W m 0 (h₀ + 1 + j.1 * k) :=
            padFrameStart_le_padCellPos T W m 0 (h₀ + 1 + j.1 * k)
          dsimp only [pos, fStart] at *; omega
        have hmeq : m = idx r := by
          by_contra hne
          have hcon_f := (consecIn_iff Fsub _ _).1 ((consecIn_iff_nthElem hFsub_inf _ _).2 ⟨r, rfl,
            rfl⟩)
          rw [hidx r, hidx (r + 1)] at hcon_f
          exact hcon_f.2.2.2 (fStart m) (hfStart_strict (by omega)) (hfStart_strict hlt) hhFsub
        subst hmeq; exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        rw [hidx r, hidx (r + 1)]
        have hle := hfStart_strict.monotone (hidx_strict (Nat.lt_succ_self r))
        exact ⟨Nat.add_le_add_left (padFrameStart_le_padCellPos _ _ _ _ _) off,
          lt_of_lt_of_le (Nat.add_lt_add_left (padCellPos_lt_next hT0 (hr_lt j)) off) hle,
          ⟨idx r, j, rfl⟩, fStart (idx r), fStart (idx r + 1),
          hidx r ▸ nthElem_mem hFsub_inf r, (hconH _ _).2 ⟨idx r, rfl, rfl⟩,
          Nat.add_le_add_left (padFrameStart_le_padCellPos _ _ _ _ _) off,
          Nat.add_lt_add_left (padCellPos_lt_next hT0 (hr_lt j)) off⟩
    have hr_lt : ∀ j : Fin (v.length + 1), h₀ + 1 + j.1 * k < W := fun j ↦ by
      have : j.1 * k ≤ v.length * k := Nat.mul_le_mul_right k (by have := j.2; omega); omega
    have hCardU : ∀ r, (sliceFinset CU (nthElem Fsub r) (nthElem Fsub (r + 1))).card =
      v.length + 1 :=
      fun r ↦ by
        rw [hCU_sl r, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦
          Fin.ext (hpos_inj hT0 (by have := j₁.2; omega) hT0 (by have := j₂.2; omega) h).2.2),
          Finset.card_fin]
    have hCardD : ∀ r, (sliceFinset CD (nthElem Fsub r) (nthElem Fsub (r + 1))).card =
      v.length + 1 :=
      fun r ↦ by
        rw [hCD_sl r, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by
          have := (hpos_inj hT0 (hr_lt j₁) hT0 (hr_lt j₂) h).2.2
          exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) (by omega))),
          Finset.card_fin]
    have hembU : ∀ r (j : Fin (v.length + 1)),
        ((sliceFinset CU (nthElem Fsub r) (nthElem Fsub (r + 1))).orderEmbOfFin (hCardU r) j : ℕ) =
          pos (idx r) 0 j.1 := fun r j ↦ by
      have hst : StrictMono (fun i : Fin (v.length + 1) ↦ pos (idx r) 0 i.1) := fun a b hab ↦
        Nat.add_lt_add_left (padCellPos_row0_lt hab) off
      have hcast : ∀ {S₁ S₂ : Finset ℕ} (hS : S₁ = S₂) (hm₁ : S₁.card = v.length + 1)
          (hm₂ : S₂.card = v.length + 1), S₁.orderEmbOfFin hm₁ j = S₂.orderEmbOfFin hm₂ j := by
        intro S₁ S₂ hS hm₁ hm₂; subst hS; rfl
      exact (hcast (hCU_sl r) (hCardU r) (by rw [← hCU_sl r]; exact hCardU r)).trans
        (orderEmbOfFin_image_strictMono hst _ j)
    have hembD : ∀ r (j : Fin (v.length + 1)),
        ((sliceFinset CD (nthElem Fsub r) (nthElem Fsub (r + 1))).orderEmbOfFin (hCardD r) j : ℕ) =
          pos (idx r) 0 (h₀ + 1 + j.1 * k) := fun r j ↦ by
      have hst : StrictMono (fun i : Fin (v.length + 1) ↦ pos (idx r) 0 (h₀ + 1 + i.1 * k)) :=
        fun a b hab ↦ Nat.add_lt_add_left
          (padCellPos_row0_lt (Nat.add_lt_add_left
            (Nat.mul_lt_mul_of_pos_right hab (by omega)) _)) off
      have hcast : ∀ {S₁ S₂ : Finset ℕ} (hS : S₁ = S₂) (hm₁ : S₁.card = v.length + 1)
          (hm₂ : S₂.card = v.length + 1), S₁.orderEmbOfFin hm₁ j = S₂.orderEmbOfFin hm₂ j := by
        intro S₁ S₂ hS hm₁ hm₂; subst hS; rfl
      exact (hcast (hCD_sl r) (hCardD r) (by rw [← hCD_sl r]; exact hCardD r)).trans
        (orderEmbOfFin_image_strictMono hst _ j)
    refine rowMatchSem_of_padded_frames (Nat.succ_pos _) hFsub_inf hVisInf hCinf
      (fun _ h ↦ (Set.mem_ofPred_eq ▸ h).1) (fun _ h ↦ hEncC (Set.mem_ofPred_eq ▸ h).1)
      hCardU hCardD ?_ ?_ ?_ ?_
    · intro r j; rw [hembU r j, hembD r j]
      rcases j with ⟨j, hj⟩
      cases j with
      | zero => exact ⟨none, none, hu_hash (idx r), ⟨idx r, ⟨0, hj⟩, rfl, rfl⟩, rfl⟩
      | succ j =>
        exact ⟨some (v[j]'(by omega)), some (v[j]'(by omega)),
          hu_letter (idx r) ⟨j, by omega⟩, ⟨idx r, ⟨j + 1, hj⟩, rfl, by simp⟩, rfl⟩
    · intro r j hj
      rw [hembU r ⟨j, by omega⟩, hembU r ⟨j + 1, hj⟩, hembD r ⟨j, by omega⟩, hembD r ⟨j + 1, hj⟩]
      have h0 : ∀ i : Fin (v.length + 1),
          ∃ o : Option α, u (pos (idx r) 0 i.1) = some o ∧
            pos (idx r) 0 (h₀ + 1 + i.1 * k) ∈ encLblSet o := by
        rintro ⟨i, hi⟩
        cases i with
        | zero => exact ⟨none, hu_hash (idx r), ⟨idx r, ⟨0, hi⟩, rfl, rfl⟩⟩
        | succ i =>
          exact ⟨some (v[i]'(by omega)), hu_letter (idx r) ⟨i, by omega⟩,
            ⟨idx r, ⟨i + 1, hi⟩, rfl, by simp⟩⟩
      obtain ⟨a₁, ha₁, hb₁⟩ := h0 ⟨j, by omega⟩
      obtain ⟨a₂, ha₂, hb₂⟩ := h0 ⟨j + 1, hj⟩
      exact ⟨a₁, a₂, a₁, a₂, ha₁, ha₂, hb₁, hb₂, trivial⟩
    · intro r j y hcon; rw [hembU r j] at hcon ⊢
      have := hVis_gap (idx r) j y hcon
      have hge : r ≤ idx r := hidx_strict.id_le r
      omega
    · intro r j y hcon; rw [hembD r j] at hcon ⊢
      rw [(hconC_step (idx r) ⟨0, hT0⟩ ⟨h₀ + 1 + j.1 * k, hr_lt j⟩ y).1 hcon]
      dsimp only
      have hge : r ≤ idx r := hidx_strict.id_le r
      omega

/-! ### Bojańczyk–Parys–Toruńczyk (2016) Lemma 3.2 -/

/-- **BPT (2016) Lemma 3.2 (`MSO+langU` form)**: for every recursively enumerable finite-word
language `L : Language α`, there is an `MSO+langU`-definable `ω`-language `K` over
`Option (Option α)` whose image under erasing the neutral padding letter `none` is exactly
`markedLoopRep L` (embedded into `WordLeOmega (Option α)`). -/
theorem exists_msoPlusLangU_padded_markedLoopRep {α : Type} [Fintype α] [Primcodable α]
    {L : Language α} (hL : REPred fun v : List α ↦ v ∈ L) :
    ∃ K : ωLanguage (Option (Option α)), MSOPlusLDefinable langU K ∧
      ∀ x : WordLeOmega (Option α),
        (∃ u ∈ markedLoopRep L, x = .inf u) ↔
          ∃ w ∈ K, homLeOmega Option.toList (.inf w) = x := by
  classical
  by_cases hEmpty : IsEmpty α
  · by_cases hnil : ([] : List α) ∈ L
    · let K : ωLanguage (Option (Option α)) :=
        ωLanguage.ofSet {w : ωSequence (Option (Option α)) | {i | w i = some none}.Infinite}
      let Ys : Option (Option α) → ℕ := fun c ↦ match c with
        | none => 0
        | some none => 1
        | some (some a) => hEmpty.elim a
      have hYs : Function.Injective Ys := by
        intro c₁ c₂ h
        cases c₁ with
        | none =>
          cases c₂ with
          | none => rfl
          | some o => cases o with | none => simp [Ys] at h | some a => exact hEmpty.elim a
        | some o₁ =>
          cases o₁ with
          | none =>
            cases c₂ with
            | none => simp [Ys] at h
            | some o₂ => cases o₂ with | none => rfl | some a => exact hEmpty.elim a
          | some a => exact hEmpty.elim a
      have hK_def : MSOPlusLDefinable langU K := by
        rw [msoPlusLDefinable_iff]
        refine ⟨isInfiniteFormula 1, Ys, hYs, freeFOVars_isInfiniteFormula 1, ?_, fun w ↦ ?_⟩
        · intro W hW
          rw [Finset.mem_singleton.1 (freeSOVars_isInfiniteFormula 1 hW)]
          exact Finset.mem_image.2 ⟨some none, Finset.mem_univ _, rfl⟩
        · rw [realize_isInfiniteFormula]
          have h1 : wordEnv Ys w 1 = {i | w i = some none} := by
            ext i; exact mem_wordEnv_iff hYs w (some none) i
          rw [h1]; rfl
      refine ⟨K, hK_def, fun x ↦ ?_⟩
      constructor
      · rintro ⟨u, _, rfl⟩
        let w : ωSequence (Option (Option α)) := ωSequence.mk fun _ ↦ some none
        have hwK : w ∈ K := by
          change {i | w i = some none}.Infinite
          simpa [w] using Set.infinite_univ
        refine ⟨w, hwK, ?_⟩
        rw [homLeOmega_inf, concatSeq_eq_inf_iff]
        have hpref : ∀ M, prefixConcat (fun n ↦ Option.toList (w n)) M = List.replicate M none :=
          fun M ↦ by
            induction M with
            | zero => simp
            | succ M ih =>
              rw [prefixConcat_succ, ih, List.replicate_succ']
              rfl
        refine ⟨(hasInfNonempty_iff_frequently _).2 (Filter.frequently_atTop.2 fun k ↦
          ⟨k, le_rfl, by simp [w]⟩), fun M i hi ↦ ?_⟩
        have hui : u i = none := by
          cases h : u i with | none => rfl | some a => exact hEmpty.elim a
        rw [hui]
        have hi' : i < (List.replicate M (none : Option α)).length := by rwa [← hpref M]
        have hget : (prefixConcat (fun n ↦ Option.toList (w n)) M)[i]'hi =
            (List.replicate M (none : Option α))[i]'hi' := by congr 1; exact hpref M
        rw [hget, List.getElem_replicate]
      · rintro ⟨w, hwK, rfl⟩
        have hinf : HasInfNonempty (fun n ↦ Option.toList (w n)) := by
          rw [hasInfNonempty_iff_frequently, Filter.frequently_atTop]
          intro k
          obtain ⟨n, hn, hge⟩ := (Set.infinite_iff_exists_gt.1 hwK) k
          have hn' : w n = some none := hn
          exact ⟨n, le_of_lt hge, by simp [hn']⟩
        obtain ⟨u, hu⟩ := exists_concatSeq_eq_inf hinf
        refine ⟨u, ?_, by rw [homLeOmega_inf, hu]⟩
        rw [mem_markedLoopRep_iff]
        obtain ⟨t, ht⟩ := exists_concatSeq_eq_inf
          ((hasInfNonempty_iff_frequently _).2 (Filter.frequently_atTop.2 fun k ↦
            ⟨k, le_rfl, List.cons_ne_nil (none : Option α) []⟩))
        refine ⟨[], [], hnil, t, by simpa using ht, ?_⟩
        apply ωSequence.ext; intro i
        have hu_i : u i = none := by
          cases h : u i with | none => rfl | some a => exact hEmpty.elim a
        have ht_i : ([] ++ω t) i = none := by
          cases h : ([] ++ω t) i with | none => rfl | some a => exact hEmpty.elim a
        rw [hu_i, ht_i]
    · -- `IsEmpty α` and `[] ∉ L`: `markedLoopRep L = ∅`
      refine ⟨ωLanguage.ofSet ∅, ?_, fun x ↦ ?_⟩
      · rw [msoPlusLDefinable_iff]
        let Ys : Option (Option α) → ℕ := fun c ↦ match c with
          | none => 0
          | some none => 1
          | some (some a) => hEmpty.elim a
        have hYs : Function.Injective Ys := by
          intro c₁ c₂ h
          cases c₁ with
          | none =>
            cases c₂ with
            | none => rfl
            | some o => cases o with | none => simp [Ys] at h | some a => exact hEmpty.elim a
          | some o₁ =>
            cases o₁ with
            | none =>
              cases c₂ with
              | none => simp [Ys] at h
              | some o₂ => cases o₂ with | none => rfl | some a => exact hEmpty.elim a
            | some a => exact hEmpty.elim a
        exact ⟨.falsum, Ys, hYs, MSOPlusLFormula.freeFOVars_falsum,
          by simp [MSOPlusLFormula.freeSOVars_falsum],
          fun _ ↦ by rw [MSOPlusLFormula.realize_falsum]; exact Iff.rfl⟩
      · constructor
        · rintro ⟨u, hu, _⟩
          rw [mem_markedLoopRep_iff] at hu
          obtain ⟨_, v, hvL, _⟩ := hu
          cases v with
          | nil => exact absurd hvL hnil
          | cons a _ => exact hEmpty.elim a
        · rintro ⟨_, hw, _⟩; exact False.elim hw
  · -- Main case: `Nonempty α`
    obtain ⟨a₀⟩ := not_isEmpty_iff.1 hEmpty
    let e := Fintype.equivFin α
    have hk : 1 ≤ Fintype.card α := Fintype.card_pos_iff.2 ⟨a₀⟩
    obtain ⟨Λ, hFin, hInh, M, hM⟩ := exists_tm0_of_rePred hk e hL
    let K : ωLanguage (Option (Option α)) := ωLanguage.ofSet
      {u | (markedLoopFormula e M).Realize langU (fun _ ↦ 0) (wordEnv (mlWordVar e) u)}
    have hK_def : MSOPlusLDefinable langU K := by
      rw [msoPlusLDefinable_iff]
      exact ⟨markedLoopFormula e M, mlWordVar e, mlWordVar_injective e,
        freeFOVars_markedLoopFormula e M, freeSOVars_markedLoopFormula e M, fun _ ↦ Iff.rfl⟩
    refine ⟨K, hK_def, fun x ↦ ?_⟩
    constructor
    · rintro ⟨u₀, hu₀, rfl⟩
      rw [mem_markedLoopRep_iff] at hu₀
      obtain ⟨w, v, hvL, t, ht, rfl⟩ := hu₀
      obtain ⟨u, huReal, hhom⟩ := completeness_markedLoopFormula hk e M ht ((hM v).1 hvL)
      exact ⟨u, huReal, hhom⟩
    · rintro ⟨u, huK, rfl⟩
      obtain ⟨w, v₀, t, hGrid, ht, hhom⟩ := soundness_markedLoopFormula e M huK
      exact ⟨w ++ω t, (mem_markedLoopRep_iff L _).2 ⟨w, v₀, (hM v₀).2 hGrid, t, ht, rfl⟩,
        hhom⟩

/-- **Bojańczyk–Parys–Toruńczyk (2016) Lemma 3.2 (`MSO+U` form, `main.tex` Theorem 5.1)**:
for every recursively enumerable finite-word language `L : Language α`, there is an
`MSO+U`-definable `ω`-language `K` over `Option (Option α)` whose image under erasing the neutral
padding letter `none` is exactly `markedLoopRep L`. -/
theorem exists_msoPlusU_padded_markedLoopRep {α : Type} [Fintype α] [Primcodable α]
    {L : Language α} (hL : REPred fun v : List α ↦ v ∈ L) :
    ∃ K : ωLanguage (Option (Option α)), MSOPlusUDefinable K ∧
      ∀ x : WordLeOmega (Option α),
        (∃ u ∈ markedLoopRep L, x = .inf u) ↔
          ∃ w ∈ K, homLeOmega Option.toList (.inf w) = x := by
  obtain ⟨K, hK, hEq⟩ := exists_msoPlusLangU_padded_markedLoopRep hL
  exact ⟨K, (msoPlusUDefinable_iff_msoPlusLangUDefinable K).2 hK, hEq⟩

end Papers.arxiv_2002_09393
