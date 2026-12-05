module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prerona Chatterjee, Mrinal Kumar, Adrian
   She, Ben Lee Volk, "A Quadratic Lower Bound for Algebraic Branching Programs",
   lipics-ccc-2020-2, DOI: https://doi.org/10.4230/LIPIcs.CCC.2020.2. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2020_2.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ABP Decomposition (Lemma 4) and Model Conversions

Formal-degree/depth bounds for `UnlayeredABP`, vertex erasure (`eraseVerts`, `eraseVertex`),
Kumar's decomposition (Lemma 4), base change and flattening to `UnlayeredABP`, and `pruneIsolated`.

## Main results
* `Papers.lipics_ccc_2020_2.UnlayeredABP.fdeg_le_maxPathLenTo_mul`,
  `Papers.lipics_ccc_2020_2.UnlayeredABP.hasFormalDegLe_depth_mul`: formal-degree bounds.
* `Papers.lipics_ccc_2020_2.UnlayeredABP.polyBetween_source_eq_eraseVertex_add`: path splitting.
* `Papers.lipics_ccc_2020_2.lemma_4`: Kumar's vertex-layer decomposition lemma.
* `Papers.lipics_ccc_2020_2.MultilayeredABP.toUnlayered`,
  `Papers.lipics_ccc_2020_2.LayeredABP.toUnlayered`,
  `Papers.lipics_ccc_2020_2.UnlayeredABP.pruneIsolated`: conversions and pruning.
-/

public section

namespace Papers.lipics_ccc_2020_2

private theorem totalDegree_sum_le {F σ ι : Type*} [CommSemiring F] (s : Finset ι)
    (f : ι → MvPolynomial σ F) {d : ℕ} (hf : ∀ w ∈ s, (f w).totalDegree ≤ d) :
    (∑ w ∈ s, f w).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le
      (hf a (Finset.mem_insert_self a s)) (ih fun w hw => hf w (Finset.mem_insert_of_mem hw)))

/-! ### 1. Formal degree and depth bounds for `UnlayeredABP` -/

namespace UnlayeredABP

variable {F σ : Type*} [CommSemiring F]

theorem fdeg_le_of_edge (B : UnlayeredABP F σ) {u v : Fin (B.internalVerts + 2)}
    (he : (u, v) ∈ B.edges) (hlbl : B.label (u, v) ≠ 0) {du : ℕ} (hfu : B.fdeg u = (du : ℕ)) :
    ((du + (B.label (u, v)).totalDegree : ℕ) : WithBot ℕ) ≤ B.fdeg v := by
  classical
  have hlt : u.val < v.val := B.isForward (u, v) he
  have hne : v ≠ B.source := fun h => by
    have h0 : v.val = B.source.val := congrArg Fin.val h; change v.val = 0 at h0; omega
  rw [fdeg_ne_source B hne]
  have hsup := Finset.le_sup (f := fun w : Fin v.val =>
    let w' : Fin (B.internalVerts + 2) := ⟨w.val, Nat.lt_trans w.isLt v.isLt⟩
    @ite _ ((w', v) ∈ B.edges ∧ B.label (w', v) ≠ 0) (Classical.propDecidable _)
      (match B.fdeg w' with
      | ⊥ => ⊥ | (d : ℕ) => ((d + (B.label (w', v)).totalDegree : ℕ) : WithBot ℕ)) ⊥)
    (Finset.mem_univ ⟨u.val, hlt⟩)
  dsimp only at hsup; refine le_trans ?_ hsup; split_ifs with h
  · rw [hfu]; rfl
  · exact absurd ⟨he, hlbl⟩ h

theorem fdeg_le_maxPathLenTo_mul (B : UnlayeredABP F σ) {Δ : ℕ} (hΔ : B.HasDegLe Δ)
    (u : Fin (B.internalVerts + 2)) :
    B.fdeg u ≤ ((B.maxPathLenTo u * Δ : ℕ) : WithBot ℕ) := by
  classical
  have hΔ' := (hasDegLe_iff B Δ).mp hΔ
  induction hu : u.val using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    by_cases hus : u = B.source
    · subst hus; rw [fdeg_source, maxPathLenTo_source, Nat.zero_mul]
    · rw [fdeg_ne_source B hus]; apply Finset.sup_le; intro w _; dsimp only
      set w' : Fin (B.internalVerts + 2) := ⟨w.val, Nat.lt_trans w.isLt u.isLt⟩
      split_ifs with hcond
      · cases hfw : B.fdeg w' with
        | bot => exact bot_le
        | coe dw =>
          have hwle := ih w.val (by rw [← hu]; exact w.isLt) w' rfl; rw [hfw] at hwle
          have hdw := WithBot.coe_le_coe.mp hwle; have hdeg := hΔ' (w', u) hcond.1
          have hpath := B.maxPathLenTo_lt_of_edge hcond.1; apply WithBot.coe_le_coe.mpr
          calc dw + (B.label (w', u)).totalDegree ≤ B.maxPathLenTo w' * Δ + Δ :=
                Nat.add_le_add hdw hdeg
            _ = (B.maxPathLenTo w' + 1) * Δ := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ B.maxPathLenTo u * Δ := Nat.mul_le_mul_right Δ hpath
      · exact bot_le

theorem hasFormalDegLe_depth_mul (B : UnlayeredABP F σ) {Δ : ℕ} (hΔ : B.HasDegLe Δ) :
    B.HasFormalDegLe (B.depth * Δ) :=
  (hasFormalDegLe_iff B (B.depth * Δ)).mpr fun u => le_trans (B.fdeg_le_maxPathLenTo_mul hΔ u)
    (WithBot.coe_le_coe.mpr (Nat.mul_le_mul_right Δ (B.maxPathLenTo_le_depth u)))

theorem polyBetween_source_eq_zero_of_fdeg_bot (B : UnlayeredABP F σ)
    {u : Fin (B.internalVerts + 2)} (hbot : B.fdeg u = ⊥) : B.polyBetween B.source u = 0 := by
  induction hu : u.val using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    have hne : B.source ≠ u := fun h => by
      rw [← h, fdeg_source] at hbot; exact absurd hbot (by simp)
    rw [polyBetween_ne B hne]; apply Finset.sum_eq_zero; intro w _; dsimp only
    set w' : Fin (B.internalVerts + 2) := ⟨w.val, Nat.lt_trans w.isLt u.isLt⟩
    split_ifs with hmem
    · by_cases hlbl : B.label (w', u) = 0
      · simp [hlbl]
      · have hfw : B.fdeg w' = ⊥ := by
          cases h : B.fdeg w' with
          | bot => rfl
          | coe dw =>
            have hle := B.fdeg_le_of_edge hmem hlbl h; rw [hbot] at hle; exact absurd hle (by simp)
        rw [ih w.val (by rw [← hu]; exact w.isLt) (u := w') hfw rfl, zero_mul]
    · rfl

theorem totalDegree_polyBetween_source_le_fdeg (B : UnlayeredABP F σ)
    {u : Fin (B.internalVerts + 2)} {du : ℕ} (hfu : B.fdeg u = (du : ℕ)) :
    (B.polyBetween B.source u).totalDegree ≤ du := by
  induction hu : u.val using Nat.strong_induction_on generalizing u du with
  | ind k ih =>
    by_cases hus : B.source = u
    · rw [← hus, polyBetween_self, MvPolynomial.totalDegree_one]; exact Nat.zero_le du
    · rw [polyBetween_ne B hus]; apply totalDegree_sum_le; intro w _; dsimp only
      set w' : Fin (B.internalVerts + 2) := ⟨w.val, Nat.lt_trans w.isLt u.isLt⟩
      split_ifs with hmem
      · by_cases hlbl : B.label (w', u) = 0
        · simp [hlbl]
        · cases hfw : B.fdeg w' with
          | bot => rw [B.polyBetween_source_eq_zero_of_fdeg_bot hfw, zero_mul,
              MvPolynomial.totalDegree_zero]; exact Nat.zero_le du
          | coe dw =>
            have h1 := ih w.val (by rw [← hu]; exact w.isLt) (u := w') hfw rfl
            have h2 := B.fdeg_le_of_edge hmem hlbl hfw; rw [hfu] at h2
            exact le_trans (MvPolynomial.totalDegree_mul _ _)
              (le_trans (Nat.add_le_add_right h1 _) (WithBot.coe_le_coe.mp h2))
      · simp

private theorem totalDegree_polyBetween_le_of_edges_subset_aux {B₂ : UnlayeredABP F σ}
    {E₁ : Finset (Fin (B₂.internalVerts + 2) × Fin (B₂.internalVerts + 2))}
    (hf₁ : ∀ e ∈ E₁, e.1 < e.2) (hsub : E₁ ⊆ B₂.edges) {u : Fin (B₂.internalVerts + 2)} {du : ℕ}
    (hfu : B₂.fdeg u = (du : ℕ)) (v : Fin (B₂.internalVerts + 2))
    (hne : ({ B₂ with edges := E₁, isForward := hf₁ } : UnlayeredABP F σ).polyBetween u v ≠ 0) :
    ∃ dv : ℕ, B₂.fdeg v = (dv : ℕ) ∧ (({ B₂ with edges := E₁, isForward := hf₁ } :
      UnlayeredABP F σ).polyBetween u v).totalDegree + du ≤ dv := by
  let B₁ : UnlayeredABP F σ := { B₂ with edges := E₁, isForward := hf₁ }
  change B₁.polyBetween u v ≠ 0 at hne
  change ∃ dv : ℕ, B₂.fdeg v = (dv : ℕ) ∧ (B₁.polyBetween u v).totalDegree + du ≤ dv
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    by_cases huv : u = v
    · subst huv; refine ⟨du, hfu, ?_⟩
      rw [polyBetween_self, MvPolynomial.totalDegree_one, Nat.zero_add]
    · have hterm : ∀ w : Fin v.val,
          let w' : Fin (B₂.internalVerts + 2) := ⟨w.val, Nat.lt_trans w.isLt v.isLt⟩
          let t := if (w', v) ∈ B₁.edges then B₁.polyBetween u w' * B₁.label (w', v) else 0
          t ≠ 0 → ∃ dv : ℕ, B₂.fdeg v = (dv : ℕ) ∧ t.totalDegree + du ≤ dv := by
        intro w w' t ht
        have hmem₁ : (w', v) ∈ B₁.edges := by by_contra h; exact ht (by simp [t, h])
        have hpw : B₁.polyBetween u w' ≠ 0 := fun h0 => ht (by simp [t, hmem₁, h0])
        have hlbl : B₂.label (w', v) ≠ 0 := fun h0 => by
          have : B₁.label (w', v) = 0 := h0; exact ht (by simp [t, hmem₁, this])
        rcases ih w.val (by rw [← hv]; exact w.isLt) w' hpw rfl with ⟨dw, hfw, hdegw⟩
        have hle := B₂.fdeg_le_of_edge (hsub hmem₁) hlbl hfw
        cases hfv : B₂.fdeg v with
        | bot => rw [hfv] at hle; exact absurd hle (by simp)
        | coe dv =>
          rw [hfv] at hle
          have hdw : dw + (B₂.label (w', v)).totalDegree ≤ dv := WithBot.coe_le_coe.mp hle
          have ht_eq : t = B₁.polyBetween u w' * B₂.label (w', v) := by
            have h1 : B₁.label (w', v) = B₂.label (w', v) := rfl; simp [t, hmem₁, h1]
          rw [ht_eq]
          have hmul := MvPolynomial.totalDegree_mul (B₁.polyBetween u w') (B₂.label (w', v))
          exact ⟨dv, rfl, by omega⟩
      rw [polyBetween_ne B₁ huv] at hne ⊢
      obtain ⟨w₀, _, hw₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨dv, hfv, hle₀⟩ := hterm w₀ hw₀
      refine ⟨dv, hfv, Nat.add_le_of_le_sub (Nat.le_trans (Nat.le_add_left _ _) hle₀) ?_⟩
      apply totalDegree_sum_le; intro w _; dsimp only
      by_cases htw : (if (⟨w.val, Nat.lt_trans w.isLt v.isLt⟩, v) ∈ B₁.edges
        then B₁.polyBetween u ⟨w.val, Nat.lt_trans w.isLt v.isLt⟩ *
          B₁.label (⟨w.val, Nat.lt_trans w.isLt v.isLt⟩, v) else 0) = 0
      · rw [htw, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
      · obtain ⟨dv', hfv', hle'⟩ := hterm w htw; rw [hfv] at hfv'
        have hdv' : dv = dv' := WithBot.coe_eq_coe.mp hfv'; exact Nat.le_sub_of_add_le (hdv' ▸ hle')

theorem totalDegree_polyBetween_le_of_fdeg (B : UnlayeredABP F σ)
    {u : Fin (B.internalVerts + 2)} {du d : ℕ} (hfu : B.fdeg u = (du : ℕ))
    (hfd : B.HasFormalDegLe d) (v : Fin (B.internalVerts + 2)) (hne : B.polyBetween u v ≠ 0) :
    (B.polyBetween u v).totalDegree + du ≤ d := by
  obtain ⟨dv, hfv, hle⟩ :=
    totalDegree_polyBetween_le_of_edges_subset_aux B.isForward (Finset.Subset.refl _) hfu v hne
  have hdv : dv ≤ d := by
    have := (hasFormalDegLe_iff B d).mp hfd v; rw [hfv] at this; exact WithBot.coe_le_coe.mp this
  exact le_trans hle hdv

theorem totalDegree_polyBetween_le_sub_one_of_fdeg (B : UnlayeredABP F σ)
    {u : Fin (B.internalVerts + 2)} {du d : ℕ} (hfu : B.fdeg u = (du : ℕ))
    (hfd : B.HasFormalDegLe d) (hdu : 1 ≤ du) (hd : 1 ≤ d) (v : Fin (B.internalVerts + 2)) :
    (B.polyBetween u v).totalDegree ≤ d - 1 := by
  by_cases hne : B.polyBetween u v = 0
  · rw [hne, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
  · have h := B.totalDegree_polyBetween_le_of_fdeg hfu hfd v hne; omega

/-! ### 2. Vertex erasure and path splitting -/

/-- Unlayered ABP obtained from `B` by removing all edges incident to vertices in `S`. -/
abbrev eraseVerts (B : UnlayeredABP F σ) (S : Finset (Fin (B.internalVerts + 2))) :
    UnlayeredABP F σ :=
  { internalVerts := B.internalVerts, edges := B.edges.filter (fun e => e.1 ∉ S ∧ e.2 ∉ S)
    isForward := fun e he => B.isForward e (Finset.mem_filter.mp he).1, label := B.label }

/-- Unlayered ABP obtained from `B` by removing all edges incident to `u`. -/
abbrev eraseVertex (B : UnlayeredABP F σ) (u : Fin (B.internalVerts + 2)) : UnlayeredABP F σ :=
  B.eraseVerts {u}

theorem mem_edges_eraseVerts {B : UnlayeredABP F σ} {S : Finset (Fin (B.internalVerts + 2))}
    {e : Fin (B.internalVerts + 2) × Fin (B.internalVerts + 2)} :
    e ∈ (B.eraseVerts S).edges ↔ e ∈ B.edges ∧ e.1 ∉ S ∧ e.2 ∉ S := Finset.mem_filter

theorem eraseVertex_eraseVerts (B : UnlayeredABP F σ) (u : Fin (B.internalVerts + 2))
    (S : Finset (Fin (B.internalVerts + 2))) :
    (B.eraseVertex u).eraseVerts S = B.eraseVerts (insert u S) := by
  ext1 <;> first | rfl | refine heq_of_eq (Finset.ext fun e => ?_)
  simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert, not_or]; tauto

theorem eraseVerts_empty (B : UnlayeredABP F σ) : B.eraseVerts ∅ = B := by
  ext1 <;> first | rfl | exact heq_of_eq (Finset.ext fun e => by simp)

theorem polyBetween_source_eraseVertex_self (B : UnlayeredABP F σ)
    {u : Fin (B.internalVerts + 2)} (hu : u ≠ B.source) :
    (B.eraseVertex u).polyBetween B.source u = 0 := by
  rw [polyBetween_eq_sum_inEdges (B.eraseVertex u) hu.symm]
  have hempty : (B.eraseVertex u).edges.filter (·.2 = u) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro e he
    rcases Finset.mem_filter.mp he with ⟨he1, he2⟩
    exact (mem_edges_eraseVerts.mp he1).2.2 (Finset.mem_singleton.mpr he2)
  rw [hempty, Finset.sum_empty]

theorem polyBetween_source_eq_eraseVertex_add (B : UnlayeredABP F σ)
    {u : Fin (B.internalVerts + 2)} (hu : u ≠ B.source) (v : Fin (B.internalVerts + 2)) :
    B.polyBetween B.source v =
      (B.eraseVertex u).polyBetween B.source v + B.polyBetween B.source u * B.polyBetween u v := by
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    by_cases hvs : v = B.source
    · subst hvs; have hlt : B.source < u := Fin.pos_iff_ne_zero.mpr hu
      rw [polyBetween_eq_zero_of_lt B hlt, mul_zero, add_zero, polyBetween_self, polyBetween_self]
    · by_cases hvu : v = u
      · subst hvu
        rw [polyBetween_source_eraseVertex_self B hu, polyBetween_self, zero_add, mul_one]
      · have hsv : B.source ≠ v := fun h => hvs h.symm; have huv : u ≠ v := fun h => hvu h.symm
        rw [polyBetween_ne B hsv, polyBetween_ne (B.eraseVertex u) hsv, polyBetween_ne B huv,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_; dsimp only
        set w' : Fin (B.internalVerts + 2) := ⟨w.val, Nat.lt_trans w.isLt v.isLt⟩
        have hwih := ih w.val (by rw [← hv]; exact w.isLt) w' rfl
        by_cases hmem : (w', v) ∈ B.edges
        · rw [ite_eq_left_iff.mpr (fun h => absurd hmem h),
            ite_eq_left_iff.mpr (fun h => absurd hmem h), hwih, add_mul, mul_assoc]; congr 1
          by_cases hwu : w' = u
          · subst hwu; have hnot : (w', v) ∉ (B.eraseVertex w').edges := by simp
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnot),
              polyBetween_source_eraseVertex_self B hu, zero_mul]
          · have hmem' : (w', v) ∈ (B.eraseVertex u).edges :=
              mem_edges_eraseVerts.mpr ⟨hmem, by simp [hwu], by simp [hvu]⟩
            rw [ite_eq_left_iff.mpr (fun h => absurd hmem' h)]
        · have hnot : (w', v) ∉ (B.eraseVertex u).edges :=
            fun h => hmem (mem_edges_eraseVerts.mp h).1
          rw [ite_eq_right_iff.mpr (fun h => absurd h hmem),
            ite_eq_right_iff.mpr (fun h => absurd h hnot),
            ite_eq_right_iff.mpr (fun h => absurd h hmem), mul_zero, add_zero]

theorem polyBetween_source_eraseVertex_of_lt (B : UnlayeredABP F σ)
    {u v : Fin (B.internalVerts + 2)} (hvu : v < u) :
    (B.eraseVertex u).polyBetween B.source v = B.polyBetween B.source v := by
  have hu : u ≠ B.source := fun h => Nat.not_lt_zero _ (h ▸ hvu)
  rw [polyBetween_source_eq_eraseVertex_add B hu v, polyBetween_eq_zero_of_lt B hvu, mul_zero,
    add_zero]

theorem fdeg_le_of_edges_subset {B₂ : UnlayeredABP F σ}
    {E₁ : Finset (Fin (B₂.internalVerts + 2) × Fin (B₂.internalVerts + 2))}
    (hf₁ : ∀ e ∈ E₁, e.1 < e.2) (hsub : E₁ ⊆ B₂.edges) (u : Fin (B₂.internalVerts + 2)) :
    ({ B₂ with edges := E₁, isForward := hf₁ } : UnlayeredABP F σ).fdeg u ≤ B₂.fdeg u := by
  classical
  let B₁ : UnlayeredABP F σ := { B₂ with edges := E₁, isForward := hf₁ }
  change B₁.fdeg u ≤ B₂.fdeg u
  induction hu : u.val using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    by_cases hus : u = B₂.source
    · subst hus; change B₁.fdeg B₁.source ≤ B₂.fdeg B₂.source; rw [fdeg_source, fdeg_source]
    · rw [fdeg_ne_source B₁ hus, fdeg_ne_source B₂ hus]; apply Finset.sup_le; intro w _; dsimp only
      set w' : Fin (B₂.internalVerts + 2) := ⟨w.val, Nat.lt_trans w.isLt u.isLt⟩
      split_ifs with hcond
      · have hwle := ih w.val (by rw [← hu]; exact w.isLt) w' rfl
        have hsup := Finset.le_sup (f := fun w : Fin u.val =>
          let w'' : Fin (B₂.internalVerts + 2) := ⟨w.val, Nat.lt_trans w.isLt u.isLt⟩
          @ite _ ((w'', u) ∈ B₂.edges ∧ B₂.label (w'', u) ≠ 0) (Classical.propDecidable _)
            (match B₂.fdeg w'' with
            | ⊥ => ⊥
            | (d : ℕ) => ((d + (B₂.label (w'', u)).totalDegree : ℕ) : WithBot ℕ)) ⊥)
          (Finset.mem_univ w)
        refine le_trans ?_ hsup; dsimp only; split_ifs with hcond₂
        · cases h1 : B₁.fdeg w' with
          | bot => exact bot_le
          | coe d₁ =>
            rw [h1] at hwle; cases h2 : B₂.fdeg w' with
            | bot => rw [h2] at hwle; exact absurd hwle (by simp)
            | coe d₂ =>
              rw [h2] at hwle
              exact WithBot.coe_le_coe.mpr (Nat.add_le_add_right (WithBot.coe_le_coe.mp hwle) _)
        · exact absurd ⟨hsub hcond.1, hcond.2⟩ hcond₂
      · exact bot_le

theorem fdeg_eraseVerts_le (B : UnlayeredABP F σ) (S : Finset (Fin (B.internalVerts + 2)))
    (u : Fin (B.internalVerts + 2)) : (B.eraseVerts S).fdeg u ≤ B.fdeg u :=
  fdeg_le_of_edges_subset (B₂ := B) (B.eraseVerts S).isForward (Finset.filter_subset _ _) u

theorem totalDegree_polyBetween_le_of_edges_subset {B₂ : UnlayeredABP F σ}
    {E₁ : Finset (Fin (B₂.internalVerts + 2) × Fin (B₂.internalVerts + 2))}
    (hf₁ : ∀ e ∈ E₁, e.1 < e.2) (hsub : E₁ ⊆ B₂.edges) {u : Fin (B₂.internalVerts + 2)}
    {du d : ℕ} (hfu : B₂.fdeg u = (du : ℕ)) (hfd : B₂.HasFormalDegLe d) (hdu : 1 ≤ du)
    (hd : 1 ≤ d) (v : Fin (B₂.internalVerts + 2)) :
    (({ B₂ with edges := E₁, isForward := hf₁ } : UnlayeredABP F σ).polyBetween u v).totalDegree ≤
      d - 1 := by
  let B₁ : UnlayeredABP F σ := { B₂ with edges := E₁, isForward := hf₁ }
  change (B₁.polyBetween u v).totalDegree ≤ d - 1
  by_cases hne : B₁.polyBetween u v = 0
  · rw [hne, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
  · obtain ⟨dv, hfv, hle⟩ := totalDegree_polyBetween_le_of_edges_subset_aux hf₁ hsub hfu v hne
    have hdv : dv ≤ d := by
      have := (hasFormalDegLe_iff B₂ d).mp hfd v; rw [hfv] at this; exact WithBot.coe_le_coe.mp this
    change (B₁.polyBetween u v).totalDegree + du ≤ dv at hle; omega

end UnlayeredABP

/-! ### 3. Lemma 4 (Kumar's vertex-layer decomposition) -/

section Lemma4

open UnlayeredABP

private theorem lemma4_list_decomp {F σ : Type*} [CommSemiring F] {B₂ : UnlayeredABP F σ}
    {E₁ : Finset (Fin (B₂.internalVerts + 2) × Fin (B₂.internalVerts + 2))}
    (hf₁ : ∀ e ∈ E₁, e.1 < e.2) (hsub : E₁ ⊆ B₂.edges) {d : ℕ} (hfd : B₂.HasFormalDegLe d)
    (hd : 1 ≤ d) (L : List (Fin (B₂.internalVerts + 2))) (hpair : L.Pairwise (· > ·))
    (hL : ∀ u ∈ L, ∃ du : ℕ, B₂.fdeg u = (du : ℕ) ∧ 1 ≤ du) :
    let B₁ : UnlayeredABP F σ := { B₂ with edges := E₁, isForward := hf₁ }
    ∃ Q : Fin (B₂.internalVerts + 2) → MvPolynomial σ F, (∀ u ∈ L, (Q u).totalDegree ≤ d - 1) ∧
      B₁.toMvPolynomial = (∑ u ∈ L.toFinset, B₁.polyBetween B₁.source u * Q u) +
        (B₁.eraseVerts L.toFinset).toMvPolynomial := by
  classical
  induction L generalizing E₁ with
  | nil => intro B₁; refine ⟨fun _ => 0, fun _ h => by simp at h, ?_⟩; simp [eraseVerts_empty]
  | cons u L' ih =>
    intro B₁; rcases List.pairwise_cons.mp hpair with ⟨hu_gt, hpair'⟩
    obtain ⟨du, hfu, hdu⟩ := hL u (List.mem_cons_self ..)
    have hu_src : u ≠ B₁.source := fun h => by
      have hsrc : u = B₂.source := Fin.ext (by simpa [source] using congrArg Fin.val h)
      rw [hsrc, fdeg_source] at hfu; have : (0 : ℕ) = du := WithBot.coe_eq_coe.mp hfu; omega
    have hsplit := polyBetween_source_eq_eraseVertex_add B₁ hu_src B₁.sink
    obtain ⟨Q', hQ'deg, hQ'eq⟩ := ih (B₁.eraseVertex u).isForward
      (Finset.Subset.trans (Finset.filter_subset _ _) hsub) hpair'
      (fun w hw => hL w (List.mem_cons_of_mem _ hw))
    refine ⟨fun w => if w = u then B₁.polyBetween u B₁.sink else Q' w, ?_, ?_⟩
    · intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
      · simp only [↓reduceIte]
        exact totalDegree_polyBetween_le_of_edges_subset hf₁ hsub hfu hfd hdu hd B₁.sink
      · by_cases hwu : w = u
        · subst hwu; simp only [↓reduceIte]
          exact totalDegree_polyBetween_le_of_edges_subset hf₁ hsub hfu hfd hdu hd B₁.sink
        · simp only [hwu, ↓reduceIte]; exact hQ'deg w hw'
    · have hu_not_mem : u ∉ L'.toFinset :=
        fun hmem => lt_irrefl u (hu_gt u (List.mem_toFinset.mp hmem))
      have hsum : (∑ w ∈ (u :: L').toFinset, B₁.polyBetween B₁.source w *
            (if w = u then B₁.polyBetween u B₁.sink else Q' w)) =
          B₁.polyBetween B₁.source u * B₁.polyBetween u B₁.sink +
            ∑ w ∈ L'.toFinset, B₁.polyBetween B₁.source w * Q' w := by
        rw [List.toFinset_cons, Finset.sum_insert hu_not_mem]; simp only [↓reduceIte]; congr 1
        exact Finset.sum_congr rfl fun w hw => by
          have hne : w ≠ u := fun h => hu_not_mem (h ▸ hw); simp only [hne, ↓reduceIte]
      have hsum_erase : (∑ w ∈ L'.toFinset, (B₁.eraseVertex u).polyBetween B₁.source w * Q' w) =
          ∑ w ∈ L'.toFinset, B₁.polyBetween B₁.source w * Q' w := Finset.sum_congr rfl fun w hw =>
        by rw [polyBetween_source_eraseVertex_of_lt B₁ (hu_gt w (List.mem_toFinset.mp hw))]
      have hQ'eq' : (B₁.eraseVertex u).toMvPolynomial =
          (∑ w ∈ L'.toFinset, (B₁.eraseVertex u).polyBetween B₁.source w * Q' w) +
            ((B₁.eraseVertex u).eraseVerts L'.toFinset).toMvPolynomial := hQ'eq
      change B₁.polyBetween B₁.source B₁.sink = _; rw [hsplit]
      change (B₁.eraseVertex u).toMvPolynomial +
          B₁.polyBetween B₁.source u * B₁.polyBetween u B₁.sink = _
      rw [hQ'eq', hsum_erase, eraseVertex_eraseVerts, hsum, List.toFinset_cons]; ring

private theorem lemma4_remainder_invariant {F σ : Type*} [CommSemiring F]
    (B : UnlayeredABP F σ) {Δ i : ℕ} (hΔ : B.HasDegLe Δ) (hΔ_pos : 1 ≤ Δ) (hi1 : 1 ≤ i)
    (v : Fin (B.internalVerts + 2)) :
    let S := Finset.univ.filter (fun u : Fin (B.internalVerts + 2) =>
      ((i * Δ : ℕ) : WithBot ℕ) ≤ B.fdeg u ∧ B.fdeg u < (((i + 1) * Δ : ℕ) : WithBot ℕ))
    (B.eraseVerts S).polyBetween B.source v = 0 ∨
    (∃ dv : ℕ, B.fdeg v = (dv : ℕ) ∧ dv < (i + 1) * Δ ∧
      ((B.eraseVerts S).polyBetween B.source v).totalDegree ≤ i * Δ - 1) ∨
    (∃ dv : ℕ, B.fdeg v = (dv : ℕ) ∧ (i + 1) * Δ ≤ dv ∧
      ((B.eraseVerts S).polyBetween B.source v).totalDegree + 1 ≤ dv) := by
  have hΔ' := (hasDegLe_iff B Δ).mp hΔ; intro S
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    by_cases hzero : (B.eraseVerts S).polyBetween B.source v = 0
    · exact Or.inl hzero
    · right; by_cases hvs : v = B.source
      · subst hvs; left; refine ⟨0, fdeg_source B, Nat.mul_pos (Nat.succ_pos i) hΔ_pos, ?_⟩
        rw [polyBetween_self, MvPolynomial.totalDegree_one]; exact Nat.zero_le _
      · have hvS : v ∉ S := fun hmem => hzero <| by
          rw [polyBetween_eq_sum_inEdges (B.eraseVerts S) (fun h => hvs h.symm)]
          have hempty : (B.eraseVerts S).edges.filter (·.2 = v) = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun e he => (mem_edges_eraseVerts.mp
              (Finset.mem_filter.mp he).1).2.2 ((Finset.mem_filter.mp he).2 ▸ hmem)
          rw [hempty, Finset.sum_empty]
        have hsv : (B.eraseVerts S).source ≠ v := fun h => hvs h.symm
        have hzero' : (B.eraseVerts S).polyBetween (B.eraseVerts S).source v ≠ 0 := hzero
        rw [polyBetween_ne (B.eraseVerts S) hsv] at hzero'
        obtain ⟨w₀, _, hw₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hzero'; dsimp only at hw₀
        set w₀' : Fin (B.internalVerts + 2) := ⟨w₀.val, Nat.lt_trans w₀.isLt v.isLt⟩
        have hmem₀ : (w₀', v) ∈ (B.eraseVerts S).edges := by
          by_contra hnot; exact hw₀ (ite_eq_right_iff.mpr fun h => absurd h hnot)
        have hlbl₀ : B.label (w₀', v) ≠ 0 := fun h0 => hw₀ (by
          rw [ite_eq_left_iff.mpr (fun h => absurd hmem₀ h)]
          change (B.eraseVerts S).polyBetween B.source w₀' * B.label (w₀', v) = 0
          rw [h0, mul_zero])
        have hpw₀ : (B.eraseVerts S).polyBetween B.source w₀' ≠ 0 := fun h0 => hw₀ (by
          rw [ite_eq_left_iff.mpr (fun h => absurd hmem₀ h)]
          change (B.eraseVerts S).polyBetween B.source w₀' * (B.eraseVerts S).label (w₀', v) = 0
          rw [h0, zero_mul])
        have hfw₀ : ∃ dw₀ : ℕ, B.fdeg w₀' = (dw₀ : ℕ) := by
          rcases ih w₀.val (by rw [← hv]; exact w₀.isLt) w₀' rfl with
            h0 | ⟨dw₀, hfw, _⟩ | ⟨dw₀, hfw, _⟩
          · exact absurd h0 hpw₀
          · exact ⟨dw₀, hfw⟩
          · exact ⟨dw₀, hfw⟩
        obtain ⟨dw₀, hfw₀⟩ := hfw₀
        have hfv : ∃ dv : ℕ, B.fdeg v = (dv : ℕ) := by
          have hle := B.fdeg_le_of_edge (mem_edges_eraseVerts.mp hmem₀).1 hlbl₀ hfw₀
          cases hv' : B.fdeg v with
          | bot => rw [hv'] at hle; exact absurd hle (by simp)
          | coe dv => exact ⟨dv, rfl⟩
        obtain ⟨dv, hfv⟩ := hfv
        have hnot_mid : ¬(i * Δ ≤ dv ∧ dv < (i + 1) * Δ) := fun hmid => hvS <|
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (by rw [hfv]; exact WithBot.coe_le_coe.mpr hmid.1),
            (by rw [hfv]; exact WithBot.coe_lt_coe.mpr hmid.2)⟩
        by_cases hlow : dv < i * Δ
        · left; refine ⟨dv, hfv, lt_of_lt_of_le hlow (Nat.mul_le_mul_right Δ (Nat.le_succ i)), ?_⟩
          cases hfe : (B.eraseVerts S).fdeg v with
          | bot => exact absurd (polyBetween_source_eq_zero_of_fdeg_bot (B.eraseVerts S) hfe) hzero
          | coe dv' =>
            have hle_fdeg := B.fdeg_eraseVerts_le S v; rw [hfe, hfv] at hle_fdeg
            have hdv' : dv' ≤ dv := WithBot.coe_le_coe.mp hle_fdeg
            have hdeg : ((B.eraseVerts S).polyBetween B.source v).totalDegree ≤ dv' :=
              totalDegree_polyBetween_source_le_fdeg (B.eraseVerts S) hfe
            omega
        · have hhigh : (i + 1) * Δ ≤ dv := by omega
          right; refine ⟨dv, hfv, hhigh, ?_⟩
          change ((B.eraseVerts S).polyBetween (B.eraseVerts S).source v).totalDegree + 1 ≤ dv
          rw [polyBetween_ne (B.eraseVerts S) hsv]
          refine Nat.add_le_of_le_sub (le_trans (Nat.mul_pos (Nat.succ_pos i) hΔ_pos) hhigh) ?_
          apply totalDegree_sum_le; intro w _; dsimp only
          set w' : Fin (B.internalVerts + 2) := ⟨w.val, Nat.lt_trans w.isLt v.isLt⟩
          split_ifs with hmem
          · change ((B.eraseVerts S).polyBetween B.source w' * B.label (w', v)).totalDegree ≤ dv - 1
            by_cases hpw : (B.eraseVerts S).polyBetween B.source w' = 0
            · rw [hpw, zero_mul, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
            · by_cases hlbl : B.label (w', v) = 0
              · rw [hlbl, mul_zero, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
              · have hmul := MvPolynomial.totalDegree_mul
                  ((B.eraseVerts S).polyBetween B.source w') (B.label (w', v))
                have hdeg_lbl : (B.label (w', v)).totalDegree ≤ Δ :=
                  hΔ' (w', v) (mem_edges_eraseVerts.mp hmem).1
                rcases ih w.val (by rw [← hv]; exact w.isLt) w' rfl with
                  h0 | ⟨dw, _, _, hdegw⟩ | ⟨dw, hfw, _, hdegw⟩
                · exact absurd h0 hpw
                · have h1 : 1 ≤ i * Δ := Nat.mul_pos hi1 hΔ_pos
                  have hmul_id : (i + 1) * Δ = i * Δ + Δ := Nat.succ_mul i Δ; omega
                · have hle := B.fdeg_le_of_edge (mem_edges_eraseVerts.mp hmem).1 hlbl hfw
                  rw [hfv] at hle
                  have hdw : dw + (B.label (w', v)).totalDegree ≤ dv := WithBot.coe_le_coe.mp hle
                  omega
          · simp

/-- **Lemma 4** (Kumar): for any `i ∈ [1, d / Δ - 1]`, letting `S` be the set of vertices whose
formal degree lies in `[iΔ, (i + 1)Δ)`, the polynomial computed by `B` decomposes as
`∑ u ∈ S, [s, u] * Q u + R` where every `[s, u]`, every `Q u`, and `R` have total degree at most
`d - 1`. -/
theorem lemma_4 {F σ : Type*} [CommSemiring F] (B : UnlayeredABP F σ)
    {d Δ i : ℕ} (hfd : B.HasFormalDegLe d) (hΔ : B.HasDegLe Δ)
    (hΔ_pos : 1 ≤ Δ) (h2Δ : 2 * Δ ≤ d) (hi1 : 1 ≤ i) (hi2 : i ≤ d / Δ - 1) :
    let S := Finset.univ.filter (fun u : Fin (B.internalVerts + 2) =>
      ((i * Δ : ℕ) : WithBot ℕ) ≤ B.fdeg u ∧ B.fdeg u < (((i + 1) * Δ : ℕ) : WithBot ℕ))
    ∃ (Q : Fin (B.internalVerts + 2) → MvPolynomial σ F) (R : MvPolynomial σ F),
      (∀ u ∈ S, (Q u).totalDegree ≤ d - 1) ∧
      (∀ u ∈ S, (B.polyBetween B.source u).totalDegree ≤ d - 1) ∧ R.totalDegree ≤ d - 1 ∧
      B.toMvPolynomial = (∑ u ∈ S, B.polyBetween B.source u * Q u) + R := by
  classical
  intro S; have hd_pos : 1 ≤ d := by omega
  have hi_mul : (i + 1) * Δ ≤ d := by
    have hdiv : 1 ≤ d / Δ := (Nat.le_div_iff_mul_le hΔ_pos).mpr (by omega)
    exact le_trans (Nat.mul_le_mul_right Δ (by omega)) (Nat.div_mul_le_self d Δ)
  let L : List (Fin (B.internalVerts + 2)) := S.sort (· ≥ ·)
  have hpair : L.Pairwise (· > ·) := List.pairwise_iff_getElem.mpr fun a b ha hb hab =>
    lt_of_le_of_ne (List.pairwise_iff_getElem.mp (S.pairwise_sort (· ≥ ·)) a b ha hb hab)
      (Ne.symm ((S.sort_nodup (· ≥ ·)).getElem_inj_iff.ne.mpr (Nat.ne_of_lt hab)))
  have hS_fdeg : ∀ u ∈ S, ∃ du : ℕ, B.fdeg u = (du : ℕ) ∧ 1 ≤ du ∧ du < d := by
    intro u hu; rcases (Finset.mem_filter.mp hu).2 with ⟨hlo, hhi⟩
    cases hfu : B.fdeg u with
    | bot => rw [hfu] at hlo; exact absurd hlo (not_le_of_gt (WithBot.bot_lt_coe _))
    | coe du => rw [hfu] at hlo hhi; exact ⟨du, rfl,
        le_trans (Nat.mul_pos hi1 hΔ_pos) (WithBot.coe_le_coe.mp hlo),
        lt_of_lt_of_le (WithBot.coe_lt_coe.mp hhi) hi_mul⟩
  have hL : ∀ u ∈ L, ∃ du : ℕ, B.fdeg u = (du : ℕ) ∧ 1 ≤ du := fun u hu => by
    obtain ⟨du, hfu, h1, _⟩ := hS_fdeg u (by simpa [L] using hu); exact ⟨du, hfu, h1⟩
  obtain ⟨Q, hQdeg, hQeq⟩ :=
    lemma4_list_decomp B.isForward (Finset.Subset.refl _) hfd hd_pos L hpair hL
  refine ⟨Q, (B.eraseVerts S).toMvPolynomial, fun u hu => hQdeg u (by simpa [L] using hu),
    fun u hu => ?_, ?_, by simpa [show L.toFinset = S by ext x; simp [L]] using hQeq⟩
  · obtain ⟨du, hfu, _, hdu⟩ := hS_fdeg u hu
    have hdeg := B.totalDegree_polyBetween_source_le_fdeg hfu; omega
  · change ((B.eraseVerts S).polyBetween B.source B.sink).totalDegree ≤ d - 1
    rcases lemma4_remainder_invariant B hΔ hΔ_pos hi1 B.sink with
      h0 | ⟨dv, _, hdv_lt, hdeg⟩ | ⟨dv, hfv, _, hdeg⟩
    · change (B.eraseVerts S).polyBetween B.source B.sink = 0 at h0
      rw [h0, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
    · change ((B.eraseVerts S).polyBetween B.source B.sink).totalDegree ≤ i * Δ - 1 at hdeg
      have : dv < d := lt_of_lt_of_le hdv_lt hi_mul
      have : i * Δ ≤ d := le_trans (Nat.mul_le_mul_right Δ (Nat.le_succ i)) hi_mul; omega
    · change ((B.eraseVerts S).polyBetween B.source B.sink).totalDegree + 1 ≤ dv at hdeg
      have hdv_le : dv ≤ d := by
        have := (hasFormalDegLe_iff B d).mp hfd B.sink; rw [hfv] at this
        exact WithBot.coe_le_coe.mp this
      omega

end Lemma4

/-! ### 4. Base change, flattening (`toUnlayered`), and isolated-vertex pruning -/

namespace MultilayeredABP

variable {F σ : Type*} [CommSemiring F]

/-- Base change of a multilayered ABP along a ring homomorphism `f : F →+* K`. -/
noncomputable abbrev mapScalars {K : Type*} [CommSemiring K] (f : F →+* K)
    (M : MultilayeredABP F σ) : MultilayeredABP K σ :=
  ⟨M.components.map (LayeredABP.mapScalars f)⟩

@[simp]
theorem numLayers_mapScalars {K : Type*} [CommSemiring K] (f : F →+* K)
    (M : MultilayeredABP F σ) : (M.mapScalars f).numLayers = M.numLayers := by
  refine le_antisymm ?_ ?_
  · rw [numLayers_le_iff M.two_le_numLayers]; intro A hA
    rcases List.mem_map.mp hA with ⟨B, hB, rfl⟩
    rw [LayeredABP.numLayers_mapScalars]; exact numLayers_le_of_mem hB
  · rw [numLayers_le_iff (M.mapScalars f).two_le_numLayers]; intro A hA
    simpa [LayeredABP.numLayers_mapScalars] using
      numLayers_le_of_mem (List.mem_map_of_mem (f := LayeredABP.mapScalars f) hA)

@[simp]
theorem size_mapScalars {K : Type*} [CommSemiring K] (f : F →+* K)
    (M : MultilayeredABP F σ) : (M.mapScalars f).size = M.size := by
  simp only [size_eq, mapScalars, List.map_map, Function.comp_def, LayeredABP.size_mapScalars]

theorem hasDegLe_mapScalars {K : Type*} [CommSemiring K] (f : F →+* K)
    {M : MultilayeredABP F σ} {Δ : ℕ} (hΔ : M.HasDegLe Δ) : (M.mapScalars f).HasDegLe Δ := by
  rw [hasDegLe_iff]; intro A hA; rcases List.mem_map.mp hA with ⟨B, hB, rfl⟩
  exact LayeredABP.hasDegLe_mapScalars f ((hasDegLe_iff M Δ).mp hΔ B hB)

theorem toMvPolynomial_mapScalars {K : Type*} [CommSemiring K] (f : F →+* K)
    (M : MultilayeredABP F σ) :
    (M.mapScalars f).toMvPolynomial = MvPolynomial.map f M.toMvPolynomial := by
  simp only [toMvPolynomial_eq, mapScalars, List.map_map, Function.comp_def,
    LayeredABP.toMvPolynomial_mapScalars, map_list_sum]

end MultilayeredABP

section ToUnlayeredHelpers

variable {F σ : Type*} [CommSemiring F]

private noncomputable abbrev emptyUnlayered : UnlayeredABP F σ :=
  { internalVerts := 0, edges := ∅
    isForward := fun _ h => absurd h (Finset.notMem_empty _), label := fun _ => 0 }

private theorem emptyUnlayered_toMvPolynomial :
    (emptyUnlayered : UnlayeredABP F σ).toMvPolynomial = 0 := by
  change (emptyUnlayered : UnlayeredABP F σ).polyBetween
    (emptyUnlayered : UnlayeredABP F σ).source (emptyUnlayered : UnlayeredABP F σ).sink = 0
  rw [UnlayeredABP.polyBetween_eq_sum_inEdges _
    (emptyUnlayered : UnlayeredABP F σ).source_ne_sink]; simp

private theorem emptyUnlayered_hasDegLe (Δ : ℕ) :
    (emptyUnlayered : UnlayeredABP F σ).HasDegLe Δ := by
  rw [UnlayeredABP.hasDegLe_iff]; intro e he; exact absurd he (Finset.notMem_empty _)

private theorem emptyUnlayered_depth : (emptyUnlayered : UnlayeredABP F σ).depth = 0 := by
  apply Nat.eq_zero_of_le_zero; rw [UnlayeredABP.depth_le_iff]; intro v
  rw [UnlayeredABP.maxPathLenTo_eq]; apply Finset.sup_le; intro w _; simp [emptyUnlayered]

private def leftEmbed (N₁ N₂ : ℕ) (v : Fin (N₁ + 2)) : Fin (N₁ + N₂ + 2) :=
  if v.val = 0 then ⟨0, Nat.zero_lt_succ _⟩
  else if v.val = N₁ + 1 then Fin.last (N₁ + N₂ + 1) else ⟨v.val, by omega⟩

private def rightEmbed (N₁ N₂ : ℕ) (v : Fin (N₂ + 2)) : Fin (N₁ + N₂ + 2) :=
  if v.val = 0 then ⟨0, Nat.zero_lt_succ _⟩
  else if v.val = N₂ + 1 then Fin.last (N₁ + N₂ + 1) else ⟨N₁ + v.val, by omega⟩

private theorem leftEmbed_source (N₁ N₂ : ℕ) : leftEmbed N₁ N₂ 0 = 0 :=
  Fin.ext (by simp [leftEmbed])

private theorem leftEmbed_sink (N₁ N₂ : ℕ) :
    leftEmbed N₁ N₂ (Fin.last (N₁ + 1)) = Fin.last (N₁ + N₂ + 1) := by simp [leftEmbed]

private theorem rightEmbed_source (N₁ N₂ : ℕ) : rightEmbed N₁ N₂ 0 = 0 :=
  Fin.ext (by simp [rightEmbed])

private theorem rightEmbed_sink (N₁ N₂ : ℕ) :
    rightEmbed N₁ N₂ (Fin.last (N₂ + 1)) = Fin.last (N₁ + N₂ + 1) := by simp [rightEmbed]

private theorem leftEmbed_strictMono (N₁ N₂ : ℕ) : StrictMono (leftEmbed N₁ N₂) := fun a b hab => by
  have : a.val < b.val := hab; rw [Fin.lt_def]; dsimp only [leftEmbed]
  split_ifs <;> dsimp only [Fin.last] <;> omega

private theorem rightEmbed_strictMono (N₁ N₂ : ℕ) : StrictMono (rightEmbed N₁ N₂) :=
    fun a b hab => by
  have : a.val < b.val := hab; rw [Fin.lt_def]; dsimp only [rightEmbed]
  split_ifs <;> dsimp only [Fin.last] <;> omega

private theorem leftEmbed_ne_rightEmbed_of_left_internal {N₁ N₂ : ℕ}
    {u : Fin (N₁ + 2)} {v : Fin (N₂ + 2)} (hu0 : u.val ≠ 0) (hu1 : u.val ≠ N₁ + 1) :
    leftEmbed N₁ N₂ u ≠ rightEmbed N₁ N₂ v := fun h => by
  have hval := congrArg Fin.val h; dsimp only [leftEmbed, rightEmbed] at hval
  split_ifs at hval <;> dsimp only [Fin.last] at hval <;> omega

private theorem leftEmbed_ne_rightEmbed_of_right_internal {N₁ N₂ : ℕ}
    {u : Fin (N₁ + 2)} {v : Fin (N₂ + 2)} (hv0 : v.val ≠ 0) (hv1 : v.val ≠ N₂ + 1) :
    leftEmbed N₁ N₂ u ≠ rightEmbed N₁ N₂ v := fun h => by
  have hval := congrArg Fin.val h; dsimp only [leftEmbed, rightEmbed] at hval
  split_ifs at hval <;> dsimp only [Fin.last] at hval <;> omega

private noncomputable abbrev parallelAdd (B₁ B₂ : UnlayeredABP F σ) : UnlayeredABP F σ :=
  { internalVerts := B₁.internalVerts + B₂.internalVerts
    edges := by
      classical
      exact B₁.edges.image (fun e => (leftEmbed B₁.internalVerts B₂.internalVerts e.1,
          leftEmbed B₁.internalVerts B₂.internalVerts e.2)) ∪
        B₂.edges.image (fun e => (rightEmbed B₁.internalVerts B₂.internalVerts e.1,
          rightEmbed B₁.internalVerts B₂.internalVerts e.2))
    isForward := by
      classical
      intro e he; rcases Finset.mem_union.mp he with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨e₁, he₁, rfl⟩
        exact leftEmbed_strictMono _ _ (B₁.isForward e₁ he₁)
      · rcases Finset.mem_image.mp h2 with ⟨e₂, he₂, rfl⟩
        exact rightEmbed_strictMono _ _ (B₂.isForward e₂ he₂)
    label := by
      classical
      exact fun e =>
        if e = (0, Fin.last (B₁.internalVerts + B₂.internalVerts + 1)) then
          (if (B₁.source, B₁.sink) ∈ B₁.edges then B₁.label (B₁.source, B₁.sink) else 0) +
          (if (B₂.source, B₂.sink) ∈ B₂.edges then B₂.label (B₂.source, B₂.sink) else 0)
        else
          (∑ e₁ ∈ B₁.edges, if (leftEmbed B₁.internalVerts B₂.internalVerts e₁.1,
            leftEmbed B₁.internalVerts B₂.internalVerts e₁.2) = e then B₁.label e₁ else 0) +
          (∑ e₂ ∈ B₂.edges, if (rightEmbed B₁.internalVerts B₂.internalVerts e₂.1,
            rightEmbed B₁.internalVerts B₂.internalVerts e₂.2) = e then B₂.label e₂ else 0) }

private theorem hasDegLe_parallelAdd {B₁ B₂ : UnlayeredABP F σ} {Δ : ℕ}
    (h1 : B₁.HasDegLe Δ) (h2 : B₂.HasDegLe Δ) : (parallelAdd B₁ B₂).HasDegLe Δ := by
  classical
  have h1' := (UnlayeredABP.hasDegLe_iff B₁ Δ).mp h1
  have h2' := (UnlayeredABP.hasDegLe_iff B₂ Δ).mp h2
  rw [UnlayeredABP.hasDegLe_iff]; intro e _; dsimp only [parallelAdd]
  by_cases h0 : e = (0, Fin.last (B₁.internalVerts + B₂.internalVerts + 1))
  · rw [ite_eq_left_iff.mpr (fun h => absurd h0 h)]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · by_cases hm : (B₁.source, B₁.sink) ∈ B₁.edges
      · rw [ite_eq_left_iff.mpr (fun h => absurd hm h)]; exact h1' _ hm
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hm), MvPolynomial.totalDegree_zero]; omega
    · by_cases hm : (B₂.source, B₂.sink) ∈ B₂.edges
      · rw [ite_eq_left_iff.mpr (fun h => absurd hm h)]; exact h2' _ hm
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hm), MvPolynomial.totalDegree_zero]; omega
  · rw [ite_eq_right_iff.mpr (fun h => absurd h h0)]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · apply totalDegree_sum_le; intro e₁ he₁
      by_cases heq : (leftEmbed B₁.internalVerts B₂.internalVerts e₁.1,
          leftEmbed B₁.internalVerts B₂.internalVerts e₁.2) = e
      · rw [ite_eq_left_iff.mpr (fun h => absurd heq h)]; exact h1' e₁ he₁
      · rw [ite_eq_right_iff.mpr (fun h => absurd h heq), MvPolynomial.totalDegree_zero]; omega
    · apply totalDegree_sum_le; intro e₂ he₂
      by_cases heq : (rightEmbed B₁.internalVerts B₂.internalVerts e₂.1,
          rightEmbed B₁.internalVerts B₂.internalVerts e₂.2) = e
      · rw [ite_eq_left_iff.mpr (fun h => absurd heq h)]; exact h2' e₂ he₂
      · rw [ite_eq_right_iff.mpr (fun h => absurd h heq), MvPolynomial.totalDegree_zero]; omega

private theorem parallelAdd_label_left {B₁ B₂ : UnlayeredABP F σ}
    {e₁ : Fin (B₁.internalVerts + 2) × Fin (B₁.internalVerts + 2)}
    (he₁ : e₁ ∈ B₁.edges) (hne : e₁ ≠ (B₁.source, B₁.sink)) :
    (parallelAdd B₁ B₂).label (leftEmbed B₁.internalVerts B₂.internalVerts e₁.1,
      leftEmbed B₁.internalVerts B₂.internalVerts e₁.2) = B₁.label e₁ := by
  classical
  have hLm := leftEmbed_strictMono B₁.internalVerts B₂.internalVerts
  have hne0 : (leftEmbed B₁.internalVerts B₂.internalVerts e₁.1,
      leftEmbed B₁.internalVerts B₂.internalVerts e₁.2) ≠
      (0, Fin.last (B₁.internalVerts + B₂.internalVerts + 1)) := by
    intro h; apply hne; rw [← leftEmbed_source B₁.internalVerts B₂.internalVerts,
      ← leftEmbed_sink B₁.internalVerts B₂.internalVerts] at h
    exact Prod.ext (hLm.injective (congrArg Prod.fst h)) (hLm.injective (congrArg Prod.snd h))
  have he1_int : e₁.1.val ≠ 0 ∨ e₁.2.val ≠ B₁.internalVerts + 1 := by
    by_contra h; push Not at h; exact hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  dsimp only [parallelAdd]; rw [ite_eq_right_iff.mpr (fun h => absurd h hne0)]
  rw [Finset.sum_eq_single e₁]
  · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), Finset.sum_eq_zero, add_zero]
    intro e₂ _; refine ite_eq_right_iff.mpr fun heq => False.elim ?_
    rcases he1_int with h | h
    · exact leftEmbed_ne_rightEmbed_of_left_internal h
        (fun _ => by have := B₁.isForward e₁ he₁; omega) (congrArg Prod.fst heq).symm
    · exact leftEmbed_ne_rightEmbed_of_left_internal
        (fun _ => by have := B₁.isForward e₁ he₁; omega) h (congrArg Prod.snd heq).symm
  · intro e _ hne'; exact ite_eq_right_iff.mpr fun heq => absurd (Prod.ext
      (hLm.injective (congrArg Prod.fst heq)) (hLm.injective (congrArg Prod.snd heq))) hne'
  · intro h; exact absurd he₁ h

private theorem parallelAdd_label_right {B₁ B₂ : UnlayeredABP F σ}
    {e₂ : Fin (B₂.internalVerts + 2) × Fin (B₂.internalVerts + 2)}
    (he₂ : e₂ ∈ B₂.edges) (hne : e₂ ≠ (B₂.source, B₂.sink)) :
    (parallelAdd B₁ B₂).label (rightEmbed B₁.internalVerts B₂.internalVerts e₂.1,
      rightEmbed B₁.internalVerts B₂.internalVerts e₂.2) = B₂.label e₂ := by
  classical
  have hRm := rightEmbed_strictMono B₁.internalVerts B₂.internalVerts
  have hne0 : (rightEmbed B₁.internalVerts B₂.internalVerts e₂.1,
      rightEmbed B₁.internalVerts B₂.internalVerts e₂.2) ≠
      (0, Fin.last (B₁.internalVerts + B₂.internalVerts + 1)) := by
    intro h; apply hne; rw [← rightEmbed_source B₁.internalVerts B₂.internalVerts,
      ← rightEmbed_sink B₁.internalVerts B₂.internalVerts] at h
    exact Prod.ext (hRm.injective (congrArg Prod.fst h)) (hRm.injective (congrArg Prod.snd h))
  have he2_int : e₂.1.val ≠ 0 ∨ e₂.2.val ≠ B₂.internalVerts + 1 := by
    by_contra h; push Not at h; exact hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  dsimp only [parallelAdd]; rw [ite_eq_right_iff.mpr (fun h => absurd h hne0)]
  rw [Finset.sum_eq_zero, Finset.sum_eq_single e₂, zero_add]
  · simp
  · intro e _ hne'; exact ite_eq_right_iff.mpr fun heq => absurd (Prod.ext
      (hRm.injective (congrArg Prod.fst heq)) (hRm.injective (congrArg Prod.snd heq))) hne'
  · intro h; exact absurd he₂ h
  · intro e₁ _; refine ite_eq_right_iff.mpr fun heq => False.elim ?_
    rcases he2_int with h | h
    · exact leftEmbed_ne_rightEmbed_of_right_internal h
        (fun _ => by have := B₂.isForward e₂ he₂; omega) (congrArg Prod.fst heq)
    · exact leftEmbed_ne_rightEmbed_of_right_internal
        (fun _ => by have := B₂.isForward e₂ he₂; omega) h (congrArg Prod.snd heq)

private theorem polyBetween_parallelAdd_left (B₁ B₂ : UnlayeredABP F σ)
    (v : Fin (B₁.internalVerts + 2)) (hv : v ≠ B₁.sink) :
    (parallelAdd B₁ B₂).polyBetween (parallelAdd B₁ B₂).source
      (leftEmbed B₁.internalVerts B₂.internalVerts v) = B₁.polyBetween B₁.source v := by
  let L := leftEmbed B₁.internalVerts B₂.internalVerts
  have hLm := leftEmbed_strictMono B₁.internalVerts B₂.internalVerts
  induction hv_val : v.val using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    by_cases hvs : v = B₁.source
    · subst hvs; rw [show leftEmbed B₁.internalVerts B₂.internalVerts B₁.source =
        (parallelAdd B₁ B₂).source from leftEmbed_source _ _,
        UnlayeredABP.polyBetween_self, UnlayeredABP.polyBetween_self]
    · have hne : (parallelAdd B₁ B₂).source ≠ L v := by
        intro h; change (0 : Fin _) = L v at h
        rw [← leftEmbed_source B₁.internalVerts B₂.internalVerts] at h
        exact hvs (hLm.injective h).symm
      rw [UnlayeredABP.polyBetween_eq_sum_inEdges (parallelAdd B₁ B₂) hne,
        UnlayeredABP.polyBetween_eq_sum_inEdges B₁ (fun h => hvs h.symm)]
      refine (Finset.sum_bij (fun e _ => (L e.1, L e.2)) ?_ ?_ ?_ ?_).symm
      · intro e he; rcases Finset.mem_filter.mp he with ⟨heE, he2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _
          (Finset.mem_image_of_mem _ heE), congrArg L he2⟩
      · intro _ _ _ _ heq
        exact Prod.ext (hLm.injective (congrArg Prod.fst heq))
          (hLm.injective (congrArg Prod.snd heq))
      · intro e he; rcases Finset.mem_filter.mp he with ⟨heE, he2⟩
        dsimp only [parallelAdd] at heE; rcases Finset.mem_union.mp heE with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨e₁, he₁, rfl⟩
          exact ⟨e₁, Finset.mem_filter.mpr ⟨he₁, hLm.injective he2⟩, rfl⟩
        · rcases Finset.mem_image.mp h2 with ⟨e₂, _, hpair⟩
          exact absurd ((congrArg Prod.snd hpair).trans he2).symm
            (leftEmbed_ne_rightEmbed_of_left_internal
              (fun h => hvs (Fin.ext h)) (fun h => hv (Fin.ext h)))
      · intro e he; rcases Finset.mem_filter.mp he with ⟨heE, he2⟩
        rw [ih e.1.val (by rw [← hv_val, ← he2]; exact B₁.isForward e heE)
          e.1 (B₁.no_out_sink heE) rfl,
          parallelAdd_label_left (B₂ := B₂) heE (fun h => hv (he2 ▸ congrArg Prod.snd h))]

private theorem polyBetween_parallelAdd_right (B₁ B₂ : UnlayeredABP F σ)
    (v : Fin (B₂.internalVerts + 2)) (hv : v ≠ B₂.sink) :
    (parallelAdd B₁ B₂).polyBetween (parallelAdd B₁ B₂).source
      (rightEmbed B₁.internalVerts B₂.internalVerts v) = B₂.polyBetween B₂.source v := by
  let R := rightEmbed B₁.internalVerts B₂.internalVerts
  have hRm := rightEmbed_strictMono B₁.internalVerts B₂.internalVerts
  induction hv_val : v.val using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    by_cases hvs : v = B₂.source
    · subst hvs; rw [show rightEmbed B₁.internalVerts B₂.internalVerts B₂.source =
        (parallelAdd B₁ B₂).source from rightEmbed_source _ _,
        UnlayeredABP.polyBetween_self, UnlayeredABP.polyBetween_self]
    · have hne : (parallelAdd B₁ B₂).source ≠ R v := by
        intro h; change (0 : Fin _) = R v at h
        rw [← rightEmbed_source B₁.internalVerts B₂.internalVerts] at h
        exact hvs (hRm.injective h).symm
      rw [UnlayeredABP.polyBetween_eq_sum_inEdges (parallelAdd B₁ B₂) hne,
        UnlayeredABP.polyBetween_eq_sum_inEdges B₂ (fun h => hvs h.symm)]
      refine (Finset.sum_bij (fun e _ => (R e.1, R e.2)) ?_ ?_ ?_ ?_).symm
      · intro e he; rcases Finset.mem_filter.mp he with ⟨heE, he2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _
          (Finset.mem_image_of_mem _ heE), congrArg R he2⟩
      · intro _ _ _ _ heq
        exact Prod.ext (hRm.injective (congrArg Prod.fst heq))
          (hRm.injective (congrArg Prod.snd heq))
      · intro e he; rcases Finset.mem_filter.mp he with ⟨heE, he2⟩
        dsimp only [parallelAdd] at heE; rcases Finset.mem_union.mp heE with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨e₁, _, hpair⟩
          exact absurd ((congrArg Prod.snd hpair).trans he2)
            (leftEmbed_ne_rightEmbed_of_right_internal
              (fun h => hvs (Fin.ext h)) (fun h => hv (Fin.ext h)))
        · rcases Finset.mem_image.mp h2 with ⟨e₂, he₂, rfl⟩
          exact ⟨e₂, Finset.mem_filter.mpr ⟨he₂, hRm.injective he2⟩, rfl⟩
      · intro e he; rcases Finset.mem_filter.mp he with ⟨heE, he2⟩
        rw [ih e.1.val (by rw [← hv_val, ← he2]; exact B₂.isForward e heE)
          e.1 (B₂.no_out_sink heE) rfl,
          parallelAdd_label_right (B₁ := B₁) heE (fun h => hv (he2 ▸ congrArg Prod.snd h))]

private theorem toMvPolynomial_split_direct (B : UnlayeredABP F σ) :
    B.toMvPolynomial =
      (if (B.source, B.sink) ∈ B.edges then B.label (B.source, B.sink) else 0) +
      ∑ e ∈ B.edges.filter (fun e => e.2 = B.sink ∧ e.1 ≠ B.source),
        B.polyBetween B.source e.1 * B.label e := by
  change B.polyBetween B.source B.sink = _
  rw [UnlayeredABP.polyBetween_eq_sum_inEdges B B.source_ne_sink]
  by_cases hm : (B.source, B.sink) ∈ B.edges
  · have hm' : (B.source, B.sink) ∈ B.edges.filter (·.2 = B.sink) := Finset.mem_filter.mpr ⟨hm, rfl⟩
    rw [ite_eq_left_iff.mpr (fun h => absurd hm h), ← Finset.add_sum_erase _ _ hm']; congr 1
    · rw [UnlayeredABP.polyBetween_self, one_mul]
    · refine Finset.sum_congr (Finset.ext fun e => ?_) (fun _ _ => rfl)
      simp only [Finset.mem_erase, Finset.mem_filter]
      exact ⟨fun ⟨hne, he, h2⟩ => ⟨he, h2, fun h1 => hne (Prod.ext h1 h2)⟩,
        fun ⟨he, h2, h1⟩ => ⟨fun hp => h1 (congrArg Prod.fst hp), he, h2⟩⟩
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hm), zero_add]
    refine Finset.sum_congr (Finset.ext fun e => ?_) (fun _ _ => rfl)
    simp only [Finset.mem_filter]; exact ⟨fun ⟨he, h2⟩ => ⟨he, h2, fun h1 => hm (by
        have hpe : e = (B.source, B.sink) := Prod.ext h1 h2; rw [← hpe]; exact he)⟩,
      fun ⟨he, h2, _⟩ => ⟨he, h2⟩⟩

private theorem toMvPolynomial_parallelAdd (B₁ B₂ : UnlayeredABP F σ) :
    (parallelAdd B₁ B₂).toMvPolynomial = B₁.toMvPolynomial + B₂.toMvPolynomial := by
  let B := parallelAdd B₁ B₂; let L := leftEmbed B₁.internalVerts B₂.internalVerts
  let R := rightEmbed B₁.internalVerts B₂.internalVerts
  have hLm := leftEmbed_strictMono B₁.internalVerts B₂.internalVerts
  have hRm := rightEmbed_strictMono B₁.internalVerts B₂.internalVerts
  let e₀ : Fin (B₁.internalVerts + B₂.internalVerts + 2) ×
      Fin (B₁.internalVerts + B₂.internalVerts + 2) := (B.source, B.sink)
  let L_in := (B₁.edges.filter (fun e => e.2 = B₁.sink ∧ e.1 ≠ B₁.source)).image
    (fun e => (L e.1, L e.2))
  let R_in := (B₂.edges.filter (fun e => e.2 = B₂.sink ∧ e.1 ≠ B₂.source)).image
    (fun e => (R e.1, R e.2))
  have hL_sum : ∑ e ∈ L_in, B.polyBetween B.source e.1 * B.label e =
      ∑ e ∈ B₁.edges.filter (fun e => e.2 = B₁.sink ∧ e.1 ≠ B₁.source),
        B₁.polyBetween B₁.source e.1 * B₁.label e := by
    refine (Finset.sum_bij (fun e _ => (L e.1, L e.2)) (fun _ he => Finset.mem_image_of_mem _ he)
      (fun _ _ _ _ heq => Prod.ext (hLm.injective (congrArg Prod.fst heq))
        (hLm.injective (congrArg Prod.snd heq)))
      (fun _ he => by rcases Finset.mem_image.mp he with ⟨e₁, he₁, rfl⟩; exact ⟨e₁, he₁, rfl⟩)
      fun e he => ?_).symm
    rcases Finset.mem_filter.mp he with ⟨heE, _, he1⟩
    rw [polyBetween_parallelAdd_left B₁ B₂ e.1 (B₁.no_out_sink heE),
      parallelAdd_label_left heE (fun h => he1 (congrArg Prod.fst h))]
  have hR_sum : ∑ e ∈ R_in, B.polyBetween B.source e.1 * B.label e =
      ∑ e ∈ B₂.edges.filter (fun e => e.2 = B₂.sink ∧ e.1 ≠ B₂.source),
        B₂.polyBetween B₂.source e.1 * B₂.label e := by
    refine (Finset.sum_bij (fun e _ => (R e.1, R e.2)) (fun _ he => Finset.mem_image_of_mem _ he)
      (fun _ _ _ _ heq => Prod.ext (hRm.injective (congrArg Prod.fst heq))
        (hRm.injective (congrArg Prod.snd heq)))
      (fun _ he => by rcases Finset.mem_image.mp he with ⟨e₂, he₂, rfl⟩; exact ⟨e₂, he₂, rfl⟩)
      fun e he => ?_).symm
    rcases Finset.mem_filter.mp he with ⟨heE, _, he1⟩
    rw [polyBetween_parallelAdd_right B₁ B₂ e.1 (B₂.no_out_sink heE),
      parallelAdd_label_right heE (fun h => he1 (congrArg Prod.fst h))]
  have hdisj : Disjoint L_in R_in := Finset.disjoint_left.mpr fun e h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨e₂, _, hp⟩
    exact leftEmbed_ne_rightEmbed_of_left_internal
      (fun h => (Finset.mem_filter.mp he₁).2.2 (Fin.ext h))
      (fun h => B₁.no_out_sink (Finset.mem_filter.mp he₁).1 (Fin.ext h)) (congrArg Prod.fst hp).symm
  have hl0 : L B₁.source = B.source := leftEmbed_source _ _
  have hl1 : L B₁.sink = B.sink := leftEmbed_sink _ _
  have hr0 : R B₂.source = B.source := rightEmbed_source _ _
  have hr1 : R B₂.sink = B.sink := rightEmbed_sink _ _
  have hB_eq : B.edges.filter (fun e => e.2 = B.sink ∧ e.1 ≠ B.source) = L_in ∪ R_in := by
    ext e; simp only [Finset.mem_filter, Finset.mem_union, L_in, R_in, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨heE, he2, he1⟩; dsimp only [B, parallelAdd] at heE
      rcases Finset.mem_union.mp heE with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨e₁, he₁, rfl⟩; exact Or.inl ⟨e₁, ⟨he₁,
          hLm.injective (he2.trans hl1.symm), fun h => he1 (h ▸ hl0)⟩, rfl⟩
      · rcases Finset.mem_image.mp h2 with ⟨e₂, he₂, rfl⟩; exact Or.inr ⟨e₂, ⟨he₂,
          hRm.injective (he2.trans hr1.symm), fun h => he1 (h ▸ hr0)⟩, rfl⟩
    · rintro (⟨e₁, ⟨he₁, h2, h1⟩, rfl⟩ | ⟨e₂, ⟨he₂, h2, h1⟩, rfl⟩)
      · exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ he₁), h2 ▸ hl1,
          fun h => h1 (hLm.injective (h.trans hl0.symm))⟩
      · exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ he₂), h2 ▸ hr1,
          fun h => h1 (hRm.injective (h.trans hr0.symm))⟩
  have hdir : (if e₀ ∈ B.edges then B.label e₀ else 0) =
      (if (B₁.source, B₁.sink) ∈ B₁.edges then B₁.label (B₁.source, B₁.sink) else 0) +
      (if (B₂.source, B₂.sink) ∈ B₂.edges then B₂.label (B₂.source, B₂.sink) else 0) := by
    have hlbl0 : B.label e₀ =
        (if (B₁.source, B₁.sink) ∈ B₁.edges then B₁.label (B₁.source, B₁.sink) else 0) +
        (if (B₂.source, B₂.sink) ∈ B₂.edges then B₂.label (B₂.source, B₂.sink) else 0) := by
      change (parallelAdd B₁ B₂).label (0, Fin.last _) = _; dsimp only [parallelAdd]; simp
    have hmem0 : e₀ ∈ B.edges ↔
        (B₁.source, B₁.sink) ∈ B₁.edges ∨ (B₂.source, B₂.sink) ∈ B₂.edges := by
      dsimp only [B, parallelAdd]; rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      refine ⟨?_, ?_⟩
      · rintro (⟨e, he, hp⟩ | ⟨e, he, hp⟩)
        · left; have heq : e = (B₁.source, B₁.sink) := Prod.ext
            (hLm.injective ((congrArg Prod.fst hp).trans hl0.symm))
            (hLm.injective ((congrArg Prod.snd hp).trans hl1.symm)); rwa [← heq]
        · right; have heq : e = (B₂.source, B₂.sink) := Prod.ext
            (hRm.injective ((congrArg Prod.fst hp).trans hr0.symm))
            (hRm.injective ((congrArg Prod.snd hp).trans hr1.symm)); rwa [← heq]
      · rintro (h | h)
        · exact Or.inl ⟨_, h, Prod.ext hl0 hl1⟩
        · exact Or.inr ⟨_, h, Prod.ext hr0 hr1⟩
    by_cases hm0 : e₀ ∈ B.edges
    · rw [ite_eq_left_iff.mpr (fun h => absurd hm0 h), hlbl0]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hm0),
        ite_eq_right_iff.mpr (fun h => absurd h (fun h1 => hm0 (hmem0.mpr (Or.inl h1)))),
        ite_eq_right_iff.mpr (fun h => absurd h (fun h2 => hm0 (hmem0.mpr (Or.inr h2)))), add_zero]
  rw [toMvPolynomial_split_direct B, toMvPolynomial_split_direct B₁,
    toMvPolynomial_split_direct B₂, hdir, hB_eq, Finset.sum_union hdisj, hL_sum, hR_sum]; ring

private theorem maxPathLenTo_parallelAdd_left (B₁ B₂ : UnlayeredABP F σ)
    (v : Fin (B₁.internalVerts + 2)) (hv : v ≠ B₁.sink) :
    (parallelAdd B₁ B₂).maxPathLenTo (leftEmbed B₁.internalVerts B₂.internalVerts v) ≤
      B₁.maxPathLenTo v := by
  classical
  have hLm := leftEmbed_strictMono B₁.internalVerts B₂.internalVerts
  induction hv_val : v.val using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    by_cases hvs : v = B₁.source
    · subst hvs; rw [show leftEmbed B₁.internalVerts B₂.internalVerts B₁.source =
        (parallelAdd B₁ B₂).source from leftEmbed_source _ _,
        UnlayeredABP.maxPathLenTo_source]; exact Nat.zero_le _
    · rw [UnlayeredABP.maxPathLenTo_eq]; apply Finset.sup_le; intro w _; dsimp only
      split_ifs with hmem
      · rcases Finset.mem_union.mp hmem with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨e₁, he₁, hp⟩
          have he2 : e₁.2 = v := hLm.injective (congrArg Prod.snd hp)
          have h1' := ih e₁.1.val (by rw [← hv_val, ← he2]; exact B₁.isForward e₁ he₁)
            e₁.1 (B₁.no_out_sink he₁) rfl
          have hw' : leftEmbed B₁.internalVerts B₂.internalVerts e₁.1 =
              ⟨w.val, Nat.lt_trans w.isLt (leftEmbed _ _ v).isLt⟩ := congrArg Prod.fst hp
          have he₁' : (e₁.1, v) ∈ B₁.edges := by rwa [← he2]
          rw [hw'] at h1'; have h2' := B₁.maxPathLenTo_lt_of_edge he₁'; omega
        · rcases Finset.mem_image.mp h2 with ⟨e₂, _, hp⟩
          exact absurd (congrArg Prod.snd hp).symm (leftEmbed_ne_rightEmbed_of_left_internal
            (fun h => hvs (Fin.ext h)) (fun h => hv (Fin.ext h)))
      · exact Nat.zero_le _

private theorem maxPathLenTo_parallelAdd_right (B₁ B₂ : UnlayeredABP F σ)
    (v : Fin (B₂.internalVerts + 2)) (hv : v ≠ B₂.sink) :
    (parallelAdd B₁ B₂).maxPathLenTo (rightEmbed B₁.internalVerts B₂.internalVerts v) ≤
      B₂.maxPathLenTo v := by
  classical
  have hRm := rightEmbed_strictMono B₁.internalVerts B₂.internalVerts
  induction hv_val : v.val using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    by_cases hvs : v = B₂.source
    · subst hvs; rw [show rightEmbed B₁.internalVerts B₂.internalVerts B₂.source =
        (parallelAdd B₁ B₂).source from rightEmbed_source _ _,
        UnlayeredABP.maxPathLenTo_source]; exact Nat.zero_le _
    · rw [UnlayeredABP.maxPathLenTo_eq]; apply Finset.sup_le; intro w _; dsimp only
      split_ifs with hmem
      · rcases Finset.mem_union.mp hmem with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨e₁, _, hp⟩
          exact absurd (congrArg Prod.snd hp) (leftEmbed_ne_rightEmbed_of_right_internal
            (fun h => hvs (Fin.ext h)) (fun h => hv (Fin.ext h)))
        · rcases Finset.mem_image.mp h2 with ⟨e₂, he₂, hp⟩
          have he2 : e₂.2 = v := hRm.injective (congrArg Prod.snd hp)
          have h1' := ih e₂.1.val (by rw [← hv_val, ← he2]; exact B₂.isForward e₂ he₂)
            e₂.1 (B₂.no_out_sink he₂) rfl
          have hw' : rightEmbed B₁.internalVerts B₂.internalVerts e₂.1 =
              ⟨w.val, Nat.lt_trans w.isLt (rightEmbed _ _ v).isLt⟩ := congrArg Prod.fst hp
          have he₂' : (e₂.1, v) ∈ B₂.edges := by rwa [← he2]
          rw [hw'] at h1'; have h2' := B₂.maxPathLenTo_lt_of_edge he₂'; omega
      · exact Nat.zero_le _

private theorem depth_parallelAdd_le (B₁ B₂ : UnlayeredABP F σ) :
    (parallelAdd B₁ B₂).depth ≤ max B₁.depth B₂.depth := by
  classical
  rw [UnlayeredABP.depth_le_iff]; intro v; rw [UnlayeredABP.maxPathLenTo_eq]
  apply Finset.sup_le; intro w _; dsimp only; split_ifs with hmem
  · rcases Finset.mem_union.mp hmem with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨e₁, he₁, hp⟩
      have hml := maxPathLenTo_parallelAdd_left B₁ B₂ e₁.1 (B₁.no_out_sink he₁)
      have hlt := B₁.maxPathLenTo_lt_of_edge he₁; have hd1 := B₁.maxPathLenTo_le_depth e₁.2
      rw [show leftEmbed B₁.internalVerts B₂.internalVerts e₁.1 =
        ⟨w.val, Nat.lt_trans w.isLt v.isLt⟩ from congrArg Prod.fst hp] at hml
      exact le_trans (by omega) (le_max_left _ _)
    · rcases Finset.mem_image.mp h2 with ⟨e₂, he₂, hp⟩
      have hml := maxPathLenTo_parallelAdd_right B₁ B₂ e₂.1 (B₂.no_out_sink he₂)
      have hlt := B₂.maxPathLenTo_lt_of_edge he₂; have hd2 := B₂.maxPathLenTo_le_depth e₂.2
      rw [show rightEmbed B₁.internalVerts B₂.internalVerts e₂.1 =
        ⟨w.val, Nat.lt_trans w.isLt v.isLt⟩ from congrArg Prod.fst hp] at hml
      exact le_trans (by omega) (le_max_right _ _)
  · exact Nat.zero_le _

private def layerOffset (A : LayeredABP F σ) (ℓ : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico 1 ℓ, if h : i < A.numEdgeLayers + 1 then A.width ⟨i, h⟩ else 0

private theorem layerOffset_succ (A : LayeredABP F σ) {ℓ : ℕ} (h1 : 1 ≤ ℓ)
    (h2 : ℓ < A.numEdgeLayers) :
    layerOffset A (ℓ + 1) = layerOffset A ℓ + A.width ⟨ℓ, Nat.lt_succ_of_lt h2⟩ := by
  rw [layerOffset, layerOffset, Finset.sum_Ico_succ_top h1]; simp [Nat.lt_succ_of_lt h2]

private theorem layerOffset_mono (A : LayeredABP F σ) {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    layerOffset A ℓ₁ ≤ layerOffset A ℓ₂ := by
  apply Finset.sum_le_sum_of_subset; intro x hx
  rcases Finset.mem_Ico.mp hx with ⟨h1, h2⟩; exact Finset.mem_Ico.mpr ⟨h1, lt_of_lt_of_le h2 h⟩

private theorem layerOffset_numEdgeLayers (A : LayeredABP F σ) :
    layerOffset A A.numEdgeLayers = A.size - 2 := by
  rw [LayeredABP.size_eq_sum]
  have hsum : ∑ i : Fin (A.numEdgeLayers + 1), A.width i =
      ∑ i ∈ Finset.range (A.numEdgeLayers + 1),
        if h : i < A.numEdgeLayers + 1 then A.width ⟨i, h⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k =>
      if h : k < A.numEdgeLayers + 1 then A.width ⟨k, h⟩ else 0)]
    refine Finset.sum_congr rfl fun i _ => (dite_eq_left_iff.mpr (fun h => absurd i.isLt h)).symm
  have hlast : (if h : A.numEdgeLayers < A.numEdgeLayers + 1 then
      A.width ⟨A.numEdgeLayers, h⟩ else 0) = 1 :=
    (dite_eq_left_iff.mpr (fun h => absurd (Nat.lt_succ_self _) h)).trans A.width_end
  have hfirst : (if h : 0 < A.numEdgeLayers + 1 then A.width ⟨0, h⟩ else 0) = 1 :=
    (dite_eq_left_iff.mpr (fun h => absurd (Nat.zero_lt_succ _) h)).trans A.width_start
  have h0 : 0 < A.numEdgeLayers := A.hpos
  have hr : Finset.range A.numEdgeLayers = insert 0 (Finset.Ico 1 A.numEdgeLayers) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsum, Finset.sum_range_succ, hlast, hr, Finset.sum_insert (by simp), hfirst]
  change layerOffset A A.numEdgeLayers = (1 + layerOffset A A.numEdgeLayers) + 1 - 2; omega

private def layeredVertex (A : LayeredABP F σ) (ℓ : Fin (A.numEdgeLayers + 1))
    (u : Fin (A.width ℓ)) : Fin ((A.size - 2) + 2) :=
  if h0 : ℓ.val = 0 then ⟨0, Nat.zero_lt_succ _⟩
  else if hlast : ℓ.val = A.numEdgeLayers then Fin.last ((A.size - 2) + 1)
  else ⟨1 + layerOffset A ℓ.val + u.val, by
    have h1 : 1 ≤ ℓ.val := Nat.pos_of_ne_zero h0
    have h2 : ℓ.val < A.numEdgeLayers := lt_of_le_of_ne (Nat.lt_succ_iff.mp ℓ.isLt) hlast
    have hw_eq : (⟨ℓ.val, Nat.lt_succ_of_lt h2⟩ : Fin (A.numEdgeLayers + 1)) = ℓ := Fin.ext rfl
    have hlo1 := Nat.add_lt_add_left u.isLt (layerOffset A ℓ.val)
    have hlo2 := (layerOffset_succ A h1 h2).symm; rw [hw_eq] at hlo2
    have hlo3 := layerOffset_mono A (by omega : ℓ.val + 1 ≤ A.numEdgeLayers)
    have hlo4 := layerOffset_numEdgeLayers A; omega⟩

private theorem layeredVertex_lt {A : LayeredABP F σ} {ℓ₁ ℓ₂ : Fin (A.numEdgeLayers + 1)}
    (hℓ : ℓ₁ < ℓ₂) (u₁ : Fin (A.width ℓ₁)) (u₂ : Fin (A.width ℓ₂)) :
    layeredVertex A ℓ₁ u₁ < layeredVertex A ℓ₂ u₂ := by
  have hls : ℓ₁.val + 1 ≤ ℓ₂.val := by have : ℓ₁.val < ℓ₂.val := hℓ; omega
  have := A.two_le_size; rw [Fin.lt_def]; dsimp only [layeredVertex]
  by_cases h10 : ℓ₁.val = 0
  · split_ifs <;> dsimp only [Fin.last] <;> omega
  · have h1l : ℓ₁.val < A.numEdgeLayers := by have := ℓ₂.isLt; omega
    have hw_eq : (⟨ℓ₁.val, Nat.lt_succ_of_lt h1l⟩ : Fin (A.numEdgeLayers + 1)) = ℓ₁ := Fin.ext rfl
    have hlo1 := Nat.add_lt_add_left u₁.isLt (layerOffset A ℓ₁.val)
    have hlo2 := (layerOffset_succ A (Nat.pos_of_ne_zero h10) h1l).symm; rw [hw_eq] at hlo2
    have hlo3 := layerOffset_mono A (by omega : ℓ₁.val + 1 ≤ A.numEdgeLayers)
    have hlo4 := layerOffset_numEdgeLayers A; have hlo5 := layerOffset_mono A hls
    split_ifs <;> dsimp only [Fin.last] <;> omega

private theorem layeredVertex_layer_eq {A : LayeredABP F σ}
    {ℓ₁ ℓ₂ : Fin (A.numEdgeLayers + 1)} {u₁ : Fin (A.width ℓ₁)} {u₂ : Fin (A.width ℓ₂)}
    (heq : layeredVertex A ℓ₁ u₁ = layeredVertex A ℓ₂ u₂) : ℓ₁ = ℓ₂ := by
  by_contra hne; rcases lt_or_gt_of_ne hne with h | h
  · exact absurd heq (ne_of_lt (layeredVertex_lt h u₁ u₂))
  · exact absurd heq.symm (ne_of_lt (layeredVertex_lt h u₂ u₁))

private theorem layeredVertex_vert_eq {A : LayeredABP F σ} {ℓ : Fin (A.numEdgeLayers + 1)}
    {u₁ u₂ : Fin (A.width ℓ)} (heq : layeredVertex A ℓ u₁ = layeredVertex A ℓ u₂) : u₁ = u₂ := by
  by_cases h0 : ℓ.val = 0
  · have h0' : ℓ = 0 := Fin.ext h0; subst h0'
    have hw := A.width_start; exact Fin.ext (by have := u₁.isLt; have := u₂.isLt; omega)
  · by_cases hl : ℓ.val = A.numEdgeLayers
    · have hl' : ℓ = Fin.last A.numEdgeLayers := Fin.ext hl; subst hl'
      have hw := A.width_end; exact Fin.ext (by have := u₁.isLt; have := u₂.isLt; omega)
    · have hval := congrArg Fin.val heq
      simp only [layeredVertex, h0, hl, ↓reduceDIte, Fin.val_mk] at hval; exact Fin.ext (by omega)

private noncomputable abbrev layeredToUnlayered (A : LayeredABP F σ) : UnlayeredABP F σ :=
  { internalVerts := A.size - 2
    edges := by
      classical
      exact Finset.univ.filter fun e =>
        ∃ (i : Fin A.numEdgeLayers) (u : Fin (A.width i.castSucc)) (v : Fin (A.width i.succ)),
          e = (layeredVertex A i.castSucc u, layeredVertex A i.succ v)
    isForward := by
      classical
      intro e he; rcases (Finset.mem_filter.mp he).2 with ⟨i, u, v, rfl⟩
      exact layeredVertex_lt Fin.castSucc_lt_succ u v
    label := by
      classical
      exact fun e =>
        ∑ i : Fin A.numEdgeLayers, ∑ u : Fin (A.width i.castSucc), ∑ v : Fin (A.width i.succ),
          if e = (layeredVertex A i.castSucc u, layeredVertex A i.succ v)
          then A.weight i u v else 0 }

private theorem layeredToUnlayered_hasDegLe {A : LayeredABP F σ} {Δ : ℕ} (hΔ : A.HasDegLe Δ) :
    (layeredToUnlayered A).HasDegLe Δ := by
  classical
  have hΔ' := (LayeredABP.hasDegLe_iff A Δ).mp hΔ
  rw [UnlayeredABP.hasDegLe_iff]; intro e _; dsimp only [layeredToUnlayered]
  apply totalDegree_sum_le; intro i _; apply totalDegree_sum_le; intro u _
  apply totalDegree_sum_le; intro v _
  by_cases heq : e = (layeredVertex A i.castSucc u, layeredVertex A i.succ v)
  · rw [ite_eq_left_iff.mpr (fun h => absurd heq h)]; exact hΔ' i u v
  · rw [ite_eq_right_iff.mpr (fun h => absurd h heq), MvPolynomial.totalDegree_zero]; omega

private theorem layeredToUnlayered_label (A : LayeredABP F σ) (i : Fin A.numEdgeLayers)
    (u : Fin (A.width i.castSucc)) (v : Fin (A.width i.succ)) :
    (layeredToUnlayered A).label (layeredVertex A i.castSucc u, layeredVertex A i.succ v) =
      A.weight i u v := by
  classical
  dsimp only [layeredToUnlayered]; rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro v' _ hv'; exact ite_eq_right_iff.mpr fun hp =>
          absurd (layeredVertex_vert_eq (congrArg Prod.snd hp)).symm hv'
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u' _ hu'; apply Finset.sum_eq_zero; intro v' _
      exact ite_eq_right_iff.mpr fun hp =>
        absurd (layeredVertex_vert_eq (congrArg Prod.fst hp)).symm hu'
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i' _ hi'; apply Finset.sum_eq_zero; intro u' _; apply Finset.sum_eq_zero; intro v' _
    exact ite_eq_right_iff.mpr fun hp => absurd (Fin.ext (by
      exact (congrArg Fin.val (layeredVertex_layer_eq (congrArg Prod.fst hp))).symm)) hi'
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem layeredToUnlayered_polyBetween (A : LayeredABP F σ)
    (ℓ : Fin (A.numEdgeLayers + 1)) (u : Fin (A.width ℓ)) :
    (layeredToUnlayered A).polyBetween (layeredToUnlayered A).source (layeredVertex A ℓ u) =
      A.polyTo ℓ u := by
  induction ℓ using Fin.induction with
  | zero =>
    rw [show layeredVertex A 0 u = (layeredToUnlayered A).source from Fin.ext rfl,
      UnlayeredABP.polyBetween_self, LayeredABP.polyTo_zero]
  | succ i ih =>
    have hne : (layeredToUnlayered A).source ≠ layeredVertex A i.succ u := by
      intro h; have h0 : layeredVertex A 0 ⟨0, by rw [A.width_start]; exact Nat.zero_lt_one⟩ =
          (layeredToUnlayered A).source := Fin.ext rfl
      rw [← h0] at h; have hval := congrArg Fin.val (layeredVertex_layer_eq h)
      change 0 = i.val + 1 at hval; omega
    rw [UnlayeredABP.polyBetween_eq_sum_inEdges (layeredToUnlayered A) hne, LayeredABP.polyTo_succ]
    refine (Finset.sum_bij (fun w _ => (layeredVertex A i.castSucc w, layeredVertex A i.succ u))
      ?_ ?_ ?_ ?_).symm
    · intro w _
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, w, u, rfl⟩, rfl⟩
    · intro _ _ _ _ heq; exact layeredVertex_vert_eq (congrArg Prod.fst heq)
    · intro e he; rcases Finset.mem_filter.mp he with ⟨heE, he2⟩
      rcases (Finset.mem_filter.mp heE).2 with ⟨i', w, v', rfl⟩
      have he2' : layeredVertex A i'.succ v' = layeredVertex A i.succ u := he2
      have hi_eq : i' = i := Fin.ext (by simpa using congrArg Fin.val (layeredVertex_layer_eq he2'))
      subst hi_eq; rw [layeredVertex_vert_eq he2']; exact ⟨w, Finset.mem_univ _, rfl⟩
    · intro w _; rw [ih w, layeredToUnlayered_label A i w u]

private theorem layeredToUnlayered_toMvPolynomial (A : LayeredABP F σ) :
    (layeredToUnlayered A).toMvPolynomial = A.toMvPolynomial := by
  have hsnk : layeredVertex A (Fin.last A.numEdgeLayers)
      ⟨0, by rw [A.width_end]; exact Nat.zero_lt_one⟩ = (layeredToUnlayered A).sink := by
    have h0 : (Fin.last A.numEdgeLayers).val ≠ 0 := by
      have := A.hpos; simp only [Fin.val_last]; omega
    apply Fin.ext; dsimp only [layeredVertex]; split_ifs with h1 h2
    · exact absurd h1 h0
    · rfl
    · exfalso; simp at h2
  change (layeredToUnlayered A).polyBetween (layeredToUnlayered A).source
    (layeredToUnlayered A).sink = _
  rw [← hsnk, layeredToUnlayered_polyBetween,
    A.toMvPolynomial_eq_sum_layer (Fin.last A.numEdgeLayers)]
  rw [Finset.sum_eq_single ⟨0, by rw [A.width_end]; exact Nat.zero_lt_one⟩]
  · rw [A.polyFrom_last, mul_one]
  · intro b _ hb; exact absurd (Fin.ext (by have := b.isLt; have := A.width_end; omega)) hb
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem layeredToUnlayered_maxPathLenTo (A : LayeredABP F σ)
    (ℓ : Fin (A.numEdgeLayers + 1)) (u : Fin (A.width ℓ)) :
    (layeredToUnlayered A).maxPathLenTo (layeredVertex A ℓ u) ≤ ℓ.val := by
  induction ℓ using Fin.induction with
  | zero =>
    rw [show layeredVertex A 0 u = (layeredToUnlayered A).source from Fin.ext rfl,
      UnlayeredABP.maxPathLenTo_source]; exact Nat.zero_le _
  | succ i ih =>
    rw [UnlayeredABP.maxPathLenTo_eq]; apply Finset.sup_le; intro w _; dsimp only
    split_ifs with hmem
    · rcases (Finset.mem_filter.mp hmem).2 with ⟨i', u', v', hpair⟩
      have h2 : layeredVertex A i.succ u = layeredVertex A i'.succ v' := congrArg Prod.snd hpair
      have hi_eq : i' = i :=
        Fin.ext (by simpa using congrArg Fin.val (layeredVertex_layer_eq h2).symm)
      subst hi_eq
      have hw'_eq : (⟨w.val, Nat.lt_trans w.isLt (layeredVertex A i'.succ u).isLt⟩ :
          Fin ((layeredToUnlayered A).internalVerts + 2)) = layeredVertex A i'.castSucc u' :=
        congrArg Prod.fst hpair
      have h1 := ih u'; rw [← hw'_eq] at h1
      change _ ≤ i'.val + 1; change (layeredToUnlayered A).maxPathLenTo _ ≤ i'.val at h1; omega
    · exact Nat.zero_le _

private theorem layeredToUnlayered_depth_le (A : LayeredABP F σ) :
    (layeredToUnlayered A).depth ≤ A.numLayers - 1 := by
  rw [UnlayeredABP.depth_le_iff]; intro v; rw [UnlayeredABP.maxPathLenTo_eq]
  apply Finset.sup_le; intro w _; dsimp only; split_ifs with hmem
  · rcases (Finset.mem_filter.mp hmem).2 with ⟨i, u, _, hpair⟩
    have hw' : (⟨w.val, Nat.lt_trans w.isLt v.isLt⟩ :
        Fin ((layeredToUnlayered A).internalVerts + 2)) = layeredVertex A i.castSucc u :=
      congrArg Prod.fst hpair
    have h1 := layeredToUnlayered_maxPathLenTo A i.castSucc u; rw [← hw'] at h1
    have : i.castSucc.val + 1 ≤ A.numEdgeLayers := i.isLt
    change _ ≤ A.numEdgeLayers; omega
  · exact Nat.zero_le _

end ToUnlayeredHelpers

namespace MultilayeredABP

variable {F σ : Type*} [CommSemiring F]

/-- Flatten a multilayered ABP `M` into an equivalent `UnlayeredABP` with `size = M.size`,
preserving edge-label degree bounds and bounding depth by `M.numLayers - 1`. -/
noncomputable def toUnlayered (M : MultilayeredABP F σ) : UnlayeredABP F σ :=
  M.components.foldr (fun A acc => parallelAdd (layeredToUnlayered A) acc) emptyUnlayered

private theorem internalVerts_toUnlayered (M : MultilayeredABP F σ) :
    M.toUnlayered.internalVerts = (M.components.map (fun A => A.size - 2)).sum := by
  rcases M with ⟨cs⟩; induction cs with
  | nil => rfl
  | cons A cs ih =>
    change (layeredToUnlayered A).internalVerts +
      ({ components := cs } : MultilayeredABP F σ).toUnlayered.internalVerts = _; rw [ih]; rfl

theorem size_toUnlayered (M : MultilayeredABP F σ) : M.toUnlayered.size = M.size := by
  change M.toUnlayered.internalVerts + 2 = M.size
  rw [internalVerts_toUnlayered, M.size_eq]; omega

theorem toMvPolynomial_toUnlayered (M : MultilayeredABP F σ) :
    M.toUnlayered.toMvPolynomial = M.toMvPolynomial := by
  rcases M with ⟨cs⟩; induction cs with
  | nil => simp [toUnlayered, toMvPolynomial_eq, emptyUnlayered_toMvPolynomial]
  | cons A cs ih =>
    change (parallelAdd (layeredToUnlayered A)
      ({ components := cs } : MultilayeredABP F σ).toUnlayered).toMvPolynomial = _
    rw [toMvPolynomial_parallelAdd, layeredToUnlayered_toMvPolynomial, ih]; simp [toMvPolynomial_eq]

theorem hasDegLe_toUnlayered {M : MultilayeredABP F σ} {Δ : ℕ} (hΔ : M.HasDegLe Δ) :
    M.toUnlayered.HasDegLe Δ := by
  rcases M with ⟨cs⟩; induction cs with
  | nil => exact emptyUnlayered_hasDegLe Δ
  | cons A cs ih =>
    have hΔ' := (hasDegLe_iff ⟨A :: cs⟩ Δ).mp hΔ
    exact hasDegLe_parallelAdd (layeredToUnlayered_hasDegLe (hΔ' A (List.mem_cons_self ..)))
      (ih ((hasDegLe_iff ⟨cs⟩ Δ).mpr fun B hB => hΔ' B (List.mem_cons_of_mem _ hB)))

theorem depth_toUnlayered_le (M : MultilayeredABP F σ) :
    M.toUnlayered.depth ≤ M.numLayers - 1 := by
  rcases M with ⟨cs⟩; induction cs with
  | nil =>
    have := two_le_numLayers (MultilayeredABP.mk ([] : List (LayeredABP F σ)))
    change emptyUnlayered.depth ≤ _; rw [emptyUnlayered_depth]; omega
  | cons A cs ih =>
    have hnl : max A.numLayers (MultilayeredABP.mk cs).numLayers =
        (MultilayeredABP.mk (A :: cs)).numLayers := by
      refine le_antisymm (max_le (numLayers_le_of_mem (List.mem_cons_self ..)) ?_) ?_
      · rw [numLayers_le_iff (two_le_numLayers _)]
        exact fun B hB => numLayers_le_of_mem (List.mem_cons_of_mem _ hB)
      · rw [numLayers_le_iff (le_trans A.two_le_numLayers (le_max_left _ _))]; intro B hB
        rcases List.mem_cons.mp hB with rfl | hB'
        · exact le_max_left _ _
        · exact le_trans (numLayers_le_of_mem hB') (le_max_right _ _)
    have h1 := depth_parallelAdd_le (layeredToUnlayered A)
      ({ components := cs } : MultilayeredABP F σ).toUnlayered
    have h2 := layeredToUnlayered_depth_le A; have h3 := A.two_le_numLayers
    have h4 := two_le_numLayers (MultilayeredABP.mk cs)
    change (parallelAdd (layeredToUnlayered A)
      ({ components := cs } : MultilayeredABP F σ).toUnlayered).depth ≤ _; rw [← hnl]; omega

theorem hasFormalDegLe_toUnlayered {M : MultilayeredABP F σ} {Δ : ℕ} (hΔ : M.HasDegLe Δ) :
    M.toUnlayered.HasFormalDegLe ((M.numLayers - 1) * Δ) := by
  rw [UnlayeredABP.hasFormalDegLe_iff]; intro u; exact le_trans
    ((UnlayeredABP.hasFormalDegLe_iff _ _).mp
      (M.toUnlayered.hasFormalDegLe_depth_mul (hasDegLe_toUnlayered hΔ)) u)
    (WithBot.coe_le_coe.mpr (Nat.mul_le_mul_right Δ M.depth_toUnlayered_le))

end MultilayeredABP

namespace LayeredABP

variable {F σ : Type*} [CommSemiring F]

/-- Flatten a layered ABP `A` into an equivalent `UnlayeredABP` via `MultilayeredABP.ofLayered`. -/
noncomputable def toUnlayered (A : LayeredABP F σ) : UnlayeredABP F σ :=
  (MultilayeredABP.ofLayered A).toUnlayered

theorem size_toUnlayered (A : LayeredABP F σ) : A.toUnlayered.size = A.size := by
  rw [toUnlayered, MultilayeredABP.size_toUnlayered, MultilayeredABP.size_ofLayered]

theorem toMvPolynomial_toUnlayered (A : LayeredABP F σ) :
    A.toUnlayered.toMvPolynomial = A.toMvPolynomial := by
  rw [toUnlayered, MultilayeredABP.toMvPolynomial_toUnlayered,
    MultilayeredABP.toMvPolynomial_ofLayered]

theorem hasDegLe_toUnlayered {A : LayeredABP F σ} {Δ : ℕ} (hΔ : A.HasDegLe Δ) :
    A.toUnlayered.HasDegLe Δ :=
  MultilayeredABP.hasDegLe_toUnlayered (MultilayeredABP.hasDegLe_ofLayered hΔ)

theorem depth_toUnlayered_le (A : LayeredABP F σ) : A.toUnlayered.depth ≤ A.numLayers - 1 := by
  simpa [toUnlayered] using (MultilayeredABP.ofLayered A).depth_toUnlayered_le

theorem hasFormalDegLe_toUnlayered {A : LayeredABP F σ} {Δ : ℕ} (hΔ : A.HasDegLe Δ) :
    A.toUnlayered.HasFormalDegLe ((A.numLayers - 1) * Δ) := by
  simpa [toUnlayered] using
    MultilayeredABP.hasFormalDegLe_toUnlayered (MultilayeredABP.hasDegLe_ofLayered hΔ)

end LayeredABP

/-! ### 5. Pruning isolated vertices (`UnlayeredABP.pruneIsolated`) -/

namespace UnlayeredABP

variable {F σ : Type*} [CommSemiring F]

private def activeInternal (B : UnlayeredABP F σ) : Finset (Fin (B.internalVerts + 2)) :=
  Finset.univ.filter (fun v => v ≠ B.source ∧ v ≠ B.sink ∧ ∃ e ∈ B.edges, e.1 = v ∨ e.2 = v)

private def activeList (B : UnlayeredABP F σ) : List (Fin (B.internalVerts + 2)) :=
  (activeInternal B).sort (· ≤ ·)

private def pruneEmbed (B : UnlayeredABP F σ) (k : Fin ((activeList B).length + 2)) :
    Fin (B.internalVerts + 2) :=
  if h0 : k.val = 0 then B.source
  else if _ : k.val = (activeList B).length + 1 then B.sink
  else (activeList B)[k.val - 1]'(by omega)

private theorem pruneEmbed_strictMono (B : UnlayeredABP F σ) :
    StrictMono (pruneEmbed B) := fun a b hab => by
  have hpair : (activeList B).Pairwise (· < ·) := List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
    lt_of_le_of_ne (List.pairwise_iff_getElem.mp ((activeInternal B).pairwise_sort (· ≤ ·))
      i j hi hj hij) ((activeInternal B).sort_nodup (· ≤ ·) |>.getElem_inj_iff.ne.mpr
        (Nat.ne_of_lt hij))
  have hmem_prop : ∀ i (hi : i < (activeList B).length),
      B.source < (activeList B)[i] ∧ (activeList B)[i] < B.sink := fun i hi => by
    have hmem : (activeList B)[i] ∈ activeInternal B := by
      rw [← (activeInternal B).mem_sort (· ≤ ·)]; exact List.getElem_mem hi
    rcases (Finset.mem_filter.mp hmem).2 with ⟨hne0, hnel, _⟩
    exact ⟨Fin.pos_iff_ne_zero.mpr hne0, Fin.lt_last_iff_ne_last.mpr hnel⟩
  by_cases ha0 : a.val = 0
  · have hb0 : b.val ≠ 0 := by have : a.val < b.val := hab; omega
    simp only [pruneEmbed, ha0, ↓reduceDIte, hb0]; split_ifs
    · exact Fin.pos_iff_ne_zero.mpr B.source_ne_sink.symm
    · exact (hmem_prop (b.val - 1) (by omega)).1
  · have hb0 : b.val ≠ 0 := by have : a.val < b.val := hab; omega
    have hal : a.val ≠ (activeList B).length + 1 := by
      have : a.val < b.val := hab; have := b.isLt; omega
    simp only [pruneEmbed, ha0, ↓reduceDIte, hal, hb0]; split_ifs
    · exact (hmem_prop (a.val - 1) (by omega)).2
    · exact List.pairwise_iff_getElem.mp hpair (a.val - 1) (b.val - 1) (by omega) (by omega)
        (by have : a.val < b.val := hab; omega)

private abbrev pruneIsolatedAux (B : UnlayeredABP F σ) : UnlayeredABP F σ :=
  { internalVerts := (activeList B).length
    edges := Finset.univ.filter (fun p => (pruneEmbed B p.1, pruneEmbed B p.2) ∈ B.edges)
    isForward := fun _ hp =>
      (pruneEmbed_strictMono B).lt_iff_lt.mp (B.isForward _ (Finset.mem_filter.mp hp).2)
    label := fun p => B.label (pruneEmbed B p.1, pruneEmbed B p.2) }

/-- Prune isolated internal vertices from `B`, retaining `source`, `sink`, and endpoints of
edges in `B.edges`. -/
def pruneIsolated (B : UnlayeredABP F σ) : UnlayeredABP F σ := pruneIsolatedAux B

private theorem pruneEmbed_zero (B : UnlayeredABP F σ) : pruneEmbed B 0 = B.source := by
  simp [pruneEmbed]

private theorem pruneEmbed_last (B : UnlayeredABP F σ) :
    pruneEmbed B (Fin.last ((activeList B).length + 1)) = B.sink := by simp [pruneEmbed]

private theorem pruneEmbed_mem_range (B : UnlayeredABP F σ) {v : Fin (B.internalVerts + 2)}
    (hv : v = B.source ∨ v = B.sink ∨ v ∈ activeInternal B) :
    ∃ k : Fin ((activeList B).length + 2), pruneEmbed B k = v := by
  rcases hv with rfl | rfl | hmem
  · exact ⟨0, pruneEmbed_zero B⟩
  · exact ⟨Fin.last ((activeList B).length + 1), pruneEmbed_last B⟩
  · have hmemL : v ∈ activeList B := by rwa [activeList, Finset.mem_sort]
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmemL
    have h2 : i ≠ (activeList B).length := by omega
    refine ⟨⟨i + 1, by omega⟩, by simp [pruneEmbed, h2]⟩

private theorem polyBetween_pruneIsolated (B : UnlayeredABP F σ)
    (u v : Fin ((activeList B).length + 2)) :
    (pruneIsolatedAux B).polyBetween u v = B.polyBetween (pruneEmbed B u) (pruneEmbed B v) := by
  let P := pruneEmbed B; have hPm := pruneEmbed_strictMono B
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    by_cases huv : u = v
    · subst huv; rw [UnlayeredABP.polyBetween_self, UnlayeredABP.polyBetween_self]
    · have huv' : P u ≠ P v := hPm.injective.ne huv
      rw [polyBetween_eq_sum_inEdges (pruneIsolatedAux B) huv, polyBetween_eq_sum_inEdges B huv']
      refine Finset.sum_bij (fun p _ => (P p.1, P p.2)) ?_ ?_ ?_ ?_
      · intro p hp; rcases Finset.mem_filter.mp hp with ⟨hpE, hp2⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpE).2, congrArg P hp2⟩
      · intro _ _ _ _ heq; exact Prod.ext
          (hPm.injective (congrArg Prod.fst heq)) (hPm.injective (congrArg Prod.snd heq))
      · intro e he; rcases Finset.mem_filter.mp he with ⟨heE, he2⟩
        have hv1 : e.1 = B.source ∨ e.1 = B.sink ∨ e.1 ∈ activeInternal B := by
          by_cases h1 : e.1 = B.source
          · exact Or.inl h1
          · by_cases h2 : e.1 = B.sink
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, h1, h2, e, heE, Or.inl rfl⟩))
        obtain ⟨w, hw⟩ := pruneEmbed_mem_range B hv1
        have he1' : (P w, P v) ∈ B.edges := by dsimp only [P] at *; rw [hw, ← he2]; exact heE
        exact ⟨(w, v), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1'⟩, rfl⟩,
          Prod.ext hw he2.symm⟩
      · intro p hp; rcases Finset.mem_filter.mp hp with ⟨hpE, hp2⟩
        rw [ih p.1.val (by rw [← hv, ← hp2]; exact (pruneIsolatedAux B).isForward p hpE) p.1 rfl]

theorem toMvPolynomial_pruneIsolated (B : UnlayeredABP F σ) :
    B.pruneIsolated.toMvPolynomial = B.toMvPolynomial := by
  change (pruneIsolatedAux B).polyBetween (pruneIsolatedAux B).source (pruneIsolatedAux B).sink =
    B.polyBetween B.source B.sink
  exact (polyBetween_pruneIsolated B 0 (Fin.last _)).trans
    (by rw [pruneEmbed_zero, pruneEmbed_last])

theorem edgeSize_pruneIsolated_le (B : UnlayeredABP F σ) :
    B.pruneIsolated.edgeSize ≤ B.edgeSize := by
  change (pruneIsolatedAux B).edges.card ≤ B.edges.card
  refine Finset.card_le_card_of_injOn (fun p => (pruneEmbed B p.1, pruneEmbed B p.2))
    (fun _ hp => (Finset.mem_filter.mp hp).2) fun _ _ _ _ heq => Prod.ext
      ((pruneEmbed_strictMono B).injective (congrArg Prod.fst heq))
      ((pruneEmbed_strictMono B).injective (congrArg Prod.snd heq))

theorem hasDegLe_pruneIsolated {B : UnlayeredABP F σ} {Δ : ℕ} (hΔ : B.HasDegLe Δ) :
    B.pruneIsolated.HasDegLe Δ := by
  rw [hasDegLe_iff]; intro p hp; exact (hasDegLe_iff B Δ).mp hΔ _
    (Finset.mem_filter.mp (show p ∈ (pruneIsolatedAux B).edges from hp)).2

private theorem maxPathLenTo_pruneIsolated_le (B : UnlayeredABP F σ)
    (v : Fin ((activeList B).length + 2)) :
    (pruneIsolatedAux B).maxPathLenTo v ≤ B.maxPathLenTo (pruneEmbed B v) := by
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    rw [maxPathLenTo_eq]; apply Finset.sup_le; intro w _; dsimp only
    set w' : Fin ((activeList B).length + 2) := ⟨w.val, Nat.lt_trans w.isLt v.isLt⟩
    split_ifs with hmem
    · exact le_trans (Nat.add_le_add_right (ih w.val (by rw [← hv]; exact w.isLt) w' rfl) 1)
        (B.maxPathLenTo_lt_of_edge (Finset.mem_filter.mp hmem).2)
    · exact Nat.zero_le _

theorem depth_pruneIsolated_le (B : UnlayeredABP F σ) : B.pruneIsolated.depth ≤ B.depth := by
  rw [depth_le_iff]; intro v
  exact le_trans (maxPathLenTo_pruneIsolated_le B v) (B.maxPathLenTo_le_depth _)

theorem size_pruneIsolated_le (B : UnlayeredABP F σ) :
    B.pruneIsolated.size ≤ 2 * B.edgeSize + 2 := by
  change (activeList B).length + 2 ≤ 2 * B.edges.card + 2
  have hlen : (activeList B).length = (activeInternal B).card := (activeInternal B).length_sort _
  have hsub : activeInternal B ⊆ B.edges.image Prod.fst ∪ B.edges.image Prod.snd := by
    intro v hv; rcases (Finset.mem_filter.mp hv).2 with ⟨_, _, e, he, rfl | rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
  have hcard := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have := Finset.card_image_le (f := Prod.fst) (s := B.edges)
  have := Finset.card_image_le (f := Prod.snd) (s := B.edges); omega

end UnlayeredABP

end Papers.lipics_ccc_2020_2
