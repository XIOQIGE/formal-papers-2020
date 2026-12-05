module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Armaselu, "Improved Algorithm for
   Computing the Maximum-volume Bichromatic Separating Box", arXiv:2012.12846,
   https://arxiv.org/abs/2012.12846. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12846.Preliminaries
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Observation 4 (`obs:prelim-4`): Linear Complexity of 3D Corner Triples and Pairs

Proves **Observation 4 (`obs:prelim-4`, `main.tex`,
lines 226–229)** via an elementary telescoping sweep over `z`-levels:

* `corners2D_add_corners3D_card_le`: for any finite set `P ⊂ ℝ³`, the combined count of active
  2D staircase corners of `projXY(P)` and 3D inner corners of `P` is at most `2 * P.card`.
* `corners3D_card_le`: any finite set `P ⊂ ℝ³` has at most `2 * P.card` inner 3D staircase
  corners (`IsCorner3D`).
* `validPairs3D_card_le`: any finite set `P ⊂ ℝ³` has at most `2 * P.card` valid 2-support
  projection pairs (`IsValidPair3D`).
* `obs_prelim_4`: for every corner region `C` of `S_min`, the number of triples of face
  coordinates supported by 3 blue points from `C` in candidate boxes is at most `2 * B.card`.
* `obs_prelim_4_pairs`: for every corner region `C` of `S_min` and pair of distinct faces of `C`,
  the number of valid 2-support face-coordinate pairs from `C` is at most `2 * B.card`.
-/

public section

namespace Papers.arxiv_2012_12846

/-! ### Abstract 3D Positive-Orthant Staircase Sweep -/

/-- A 3D inner corner `(x, y, z)` of a finite set `P ⊂ ℝ³`: supported on each coordinate by a
point of `P` strictly smaller in the other two coordinates, with no point of `P` strictly smaller
in all three coordinates. -/
def IsCorner3D (P : Finset (ℝ × ℝ × ℝ)) (c : ℝ × ℝ × ℝ) : Prop :=
  (∃ p ∈ P, p.1 = c.1 ∧ p.2.1 < c.2.1 ∧ p.2.2 < c.2.2) ∧
    (∃ q ∈ P, q.1 < c.1 ∧ q.2.1 = c.2.1 ∧ q.2.2 < c.2.2) ∧
    (∃ r ∈ P, r.1 < c.1 ∧ r.2.1 < c.2.1 ∧ r.2.2 = c.2.2) ∧
    ∀ s ∈ P, ¬ (s.1 < c.1 ∧ s.2.1 < c.2.1 ∧ s.2.2 < c.2.2)

/-- A valid 2-support pair `(x, y)` of `P ⊂ ℝ³`: supported by two points in `P` at `x` and `y`
such that there exists some `z` above both points with no point of `P` strictly inside
`(-∞, x) × (-∞, y) × (-∞, z)`. -/
def IsValidPair3D (P : Finset (ℝ × ℝ × ℝ)) (c : ℝ × ℝ) : Prop :=
  ∃ p ∈ P, ∃ q ∈ P, ∃ z : ℝ,
    p.1 = c.1 ∧ p.2.1 < c.2 ∧ p.2.2 < z ∧
    q.1 < c.1 ∧ q.2.1 = c.2 ∧ q.2.2 < z ∧
    ∀ s ∈ P, ¬ (s.1 < c.1 ∧ s.2.1 < c.2 ∧ s.2.2 < z)

/-- Projection of `P ⊂ ℝ³` onto the first two coordinates. -/
noncomputable def projXY (P : Finset (ℝ × ℝ × ℝ)) : Finset (ℝ × ℝ) := by
  classical
  exact P.image fun p => (p.1, p.2.1)

/-- Finite set of all 2D staircase corners of `Q ⊂ ℝ²`. -/
noncomputable def corners2D (Q : Finset (ℝ × ℝ)) : Finset (ℝ × ℝ) := by
  classical
  exact (Q.image Prod.fst ×ˢ Q.image Prod.snd).filter (IsStaircase2DCorner Q)

/-- Finite set of all 3D inner corners of `P ⊂ ℝ³`. -/
noncomputable def corners3D (P : Finset (ℝ × ℝ × ℝ)) : Finset (ℝ × ℝ × ℝ) := by
  classical
  exact ((P.image fun p => p.1) ×ˢ
    ((P.image fun p => p.2.1) ×ˢ (P.image fun p => p.2.2))).filter (IsCorner3D P)

theorem mem_corners2D_iff {Q : Finset (ℝ × ℝ)} {c : ℝ × ℝ} :
    c ∈ corners2D Q ↔ IsStaircase2DCorner Q c := by
  classical
  simp only [corners2D, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
    and_iff_right_iff_imp]
  intro hc
  obtain ⟨⟨p, hpQ, hp1, _⟩, ⟨q, hqQ, _, hq2⟩, _⟩ := isStaircase2DCorner_iff.mp hc
  exact ⟨⟨p, hpQ, hp1⟩, ⟨q, hqQ, hq2⟩⟩

theorem mem_corners3D_iff {P : Finset (ℝ × ℝ × ℝ)} {c : ℝ × ℝ × ℝ} :
    c ∈ corners3D P ↔ IsCorner3D P c := by
  classical
  simp only [corners3D, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
    and_iff_right_iff_imp]
  rintro ⟨⟨p, hpP, hp1, _, _⟩, ⟨q, hqP, _, hq2, _⟩, ⟨r, hrP, _, _, hr3⟩, _⟩
  exact ⟨⟨p, hpP, hp1⟩, ⟨q, hqP, hq2⟩, ⟨r, hrP, hr3⟩⟩

private theorem injOn_fst_corners2D (Q : Finset (ℝ × ℝ)) :
    Set.InjOn Prod.fst (corners2D Q : Set (ℝ × ℝ)) := by
  intro c₁ hc₁ c₂ hc₂ hfst
  obtain ⟨_, ⟨q₁, hq₁Q, hq₁1, hq₁2⟩, hno₁⟩ := isStaircase2DCorner_iff.mp (mem_corners2D_iff.mp hc₁)
  obtain ⟨_, ⟨q₂, hq₂Q, hq₂1, hq₂2⟩, hno₂⟩ := isStaircase2DCorner_iff.mp (mem_corners2D_iff.mp hc₂)
  ext
  · exact hfst
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno₂ q₁ hq₁Q ⟨hfst ▸ hq₁1, hq₁2.symm ▸ hlt⟩
    · exact hno₁ q₂ hq₂Q ⟨hfst.symm ▸ hq₂1, hq₂2.symm ▸ hgt⟩

private theorem injOn_snd_corners2D (Q : Finset (ℝ × ℝ)) :
    Set.InjOn Prod.snd (corners2D Q : Set (ℝ × ℝ)) := by
  intro c₁ hc₁ c₂ hc₂ hsnd
  obtain ⟨⟨p₁, hp₁Q, hp₁1, hp₁2⟩, _, hno₁⟩ := isStaircase2DCorner_iff.mp (mem_corners2D_iff.mp hc₁)
  obtain ⟨⟨p₂, hp₂Q, hp₂1, hp₂2⟩, _, hno₂⟩ := isStaircase2DCorner_iff.mp (mem_corners2D_iff.mp hc₂)
  ext
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno₂ p₁ hp₁Q ⟨hp₁1.symm ▸ hlt, hsnd ▸ hp₁2⟩
    · exact hno₁ p₂ hp₂Q ⟨hp₂1.symm ▸ hgt, hsnd.symm ▸ hp₂2⟩
  · exact hsnd

private theorem card_add_sdiff_eq {α : Type*} [DecidableEq α] (A B : Finset α) :
    B.card + (A \ B).card = A.card + (B \ A).card := by
  have h1 : B.card + (A \ B).card = (B ∪ A).card := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right, Finset.union_sdiff_self_eq_union]
  have h2 : A.card + (B \ A).card = (A ∪ B).card := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right, Finset.union_sdiff_self_eq_union]
  rw [h1, h2, Finset.union_comm]

/-- **Telescoping sweep bound**: for any finite set `P ⊂ ℝ³`,
`|corners2D(projXY(P))| + |corners3D(P)| ≤ 2 * |P|`. -/
theorem corners2D_add_corners3D_card_le (P : Finset (ℝ × ℝ × ℝ)) :
    (corners2D (projXY P)).card + (corners3D P).card ≤ 2 * P.card := by
  classical
  induction hcard : P.card using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_cases hP : P.Nonempty
    · let zMax : ℝ := (P.image fun p => p.2.2).max' (hP.image _)
      have hzLe : ∀ p ∈ P, p.2.2 ≤ zMax := fun p hp =>
        Finset.le_max' _ _ (Finset.mem_image_of_mem (fun q : ℝ × ℝ × ℝ => q.2.2) hp)
      let Plt : Finset (ℝ × ℝ × ℝ) := P.filter fun p => p.2.2 < zMax
      let Peq : Finset (ℝ × ℝ × ℝ) := P.filter fun p => p.2.2 = zMax
      have hPeq_ne : Peq.Nonempty := by
        obtain ⟨p, hpP, hpeq⟩ := Finset.mem_image.mp
          (Finset.max'_mem (P.image fun p => p.2.2) (hP.image _))
        exact ⟨p, Finset.mem_filter.mpr ⟨hpP, hpeq⟩⟩
      have hdisj : Disjoint Plt Peq := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact (Finset.mem_filter.mp hp1).2.ne (Finset.mem_filter.mp hp2).2
      have hunion : Plt ∪ Peq = P := by
        ext p
        simp only [Plt, Peq, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
        · intro hp
          rcases lt_or_eq_of_le (hzLe p hp) with hlt | heq
          · exact Or.inl ⟨hp, hlt⟩
          · exact Or.inr ⟨hp, heq⟩
      have hP_card : P.card = Plt.card + Peq.card := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hPlt_lt : Plt.card < n := by
        have hpos : 0 < Peq.card := Finset.card_pos.mpr hPeq_ne
        omega
      have hIH := ih Plt.card hPlt_lt Plt rfl
      -- Step 1: Split corners3D P into z < zMax (subset of corners3D Plt) and z = zMax.
      let C3lt := (corners3D P).filter fun c => c.2.2 < zMax
      let C3eq := (corners3D P).filter fun c => c.2.2 = zMax
      have hC3_card : (corners3D P).card = C3lt.card + C3eq.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext c
          simp only [C3lt, C3eq, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hc
            obtain ⟨_, _, ⟨r, hrP, _, _, hr3⟩, _⟩ := mem_corners3D_iff.mp hc
            rcases lt_or_eq_of_le (hr3 ▸ hzLe r hrP) with hlt | heq
            · exact Or.inl ⟨hc, hlt⟩
            · exact Or.inr ⟨hc, heq⟩
          · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
        · rw [Finset.disjoint_left]
          intro c hc1 hc2
          exact (Finset.mem_filter.mp hc1).2.ne (Finset.mem_filter.mp hc2).2
      have hC3lt_sub : C3lt ⊆ corners3D Plt := by
        intro c hc
        obtain ⟨hc3, hcz⟩ := Finset.mem_filter.mp hc
        obtain ⟨⟨p, hpP, hp1, hp2, hp3⟩, ⟨q, hqP, hq1, hq2, hq3⟩,
          ⟨r, hrP, hr1, hr2, hr3⟩, hno⟩ := mem_corners3D_iff.mp hc3
        rw [mem_corners3D_iff]
        refine ⟨⟨p, Finset.mem_filter.mpr ⟨hpP, hp3.trans hcz⟩, hp1, hp2, hp3⟩,
          ⟨q, Finset.mem_filter.mpr ⟨hqP, hq3.trans hcz⟩, hq1, hq2, hq3⟩,
          ⟨r, Finset.mem_filter.mpr ⟨hrP, hr3.symm ▸ hcz⟩, hr1, hr2, hr3⟩,
          fun s hs => hno s (Finset.mem_filter.mp hs).1⟩
      have hC3lt_le : C3lt.card ≤ (corners3D Plt).card := Finset.card_le_card hC3lt_sub
      -- Step 2: Every c ∈ C3eq maps injectively into corners2D(projXY Plt) \ corners2D(projXY P).
      have hC3eq_le : C3eq.card ≤ (corners2D (projXY Plt) \ corners2D (projXY P)).card := by
        let proj : ℝ × ℝ × ℝ → ℝ × ℝ := fun c => (c.1, c.2.1)
        have hinj : Set.InjOn proj (C3eq : Set (ℝ × ℝ × ℝ)) := by
          intro c₁ hc₁ c₂ hc₂ hEq
          have hz₁ := (Finset.mem_filter.mp hc₁).2
          have hz₂ := (Finset.mem_filter.mp hc₂).2
          rcases c₁ with ⟨x₁, y₁, z₁⟩
          rcases c₂ with ⟨x₂, y₂, z₂⟩
          simp only [proj, Prod.mk.injEq] at hEq
          simp only [Prod.mk.injEq]
          exact ⟨hEq.1, hEq.2, hz₁.trans hz₂.symm⟩
        have hsub : C3eq.image proj ⊆ corners2D (projXY Plt) \ corners2D (projXY P) := by
          intro xy hxy
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hxy
          obtain ⟨hc3, hcz⟩ := Finset.mem_filter.mp hc
          obtain ⟨⟨p, hpP, hp1, hp2, hp3⟩, ⟨q, hqP, hq1, hq2, hq3⟩,
            ⟨r, hrP, hr1, hr2, _⟩, hno⟩ := mem_corners3D_iff.mp hc3
          rw [Finset.mem_sdiff, mem_corners2D_iff, mem_corners2D_iff,
            isStaircase2DCorner_iff, isStaircase2DCorner_iff]
          refine ⟨⟨⟨(p.1, p.2.1), Finset.mem_image_of_mem _
                (Finset.mem_filter.mpr ⟨hpP, hcz ▸ hp3⟩), hp1, hp2⟩,
              ⟨(q.1, q.2.1), Finset.mem_image_of_mem _
                (Finset.mem_filter.mpr ⟨hqP, hcz ▸ hq3⟩), hq1, hq2⟩, ?_⟩, ?_⟩
          · intro s hs
            obtain ⟨t, htPlt, rfl⟩ := Finset.mem_image.mp hs
            obtain ⟨htP, htz⟩ := Finset.mem_filter.mp htPlt
            rintro ⟨h1, h2⟩
            exact hno t htP ⟨h1, h2, hcz.symm ▸ htz⟩
          · rintro ⟨_, _, hno2⟩
            exact hno2 (r.1, r.2.1) (Finset.mem_image_of_mem _ hrP) ⟨hr1, hr2⟩
        calc
          C3eq.card = (C3eq.image proj).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (corners2D (projXY Plt) \ corners2D (projXY P)).card := Finset.card_le_card hsub
      -- Step 3: Newly created 2D corners have x or y coordinate in Peq, so ≤ 2 * Peq.card.
      have hNew_le : (corners2D (projXY P) \ corners2D (projXY Plt)).card ≤ 2 * Peq.card := by
        let N := corners2D (projXY P) \ corners2D (projXY Plt)
        let N1 := N.filter fun c => c.1 ∈ Peq.image fun p => p.1
        let N2 := N.filter fun c => c.2 ∈ Peq.image fun p => p.2.1
        have hN_sub : N ⊆ N1 ∪ N2 := by
          intro c hc
          obtain ⟨hcP, hcNotPlt⟩ := Finset.mem_sdiff.mp hc
          obtain ⟨⟨p, hpProj, hp1, hp2⟩, ⟨q, hqProj, hq1, hq2⟩, hno⟩ :=
            isStaircase2DCorner_iff.mp (mem_corners2D_iff.mp hcP)
          obtain ⟨p3, hp3P, hp3eq⟩ := Finset.mem_image.mp hpProj
          obtain ⟨q3, hq3P, hq3eq⟩ := Finset.mem_image.mp hqProj
          by_cases hpz : p3.2.2 = zMax
          · refine Finset.mem_union_left N2 (Finset.mem_filter.mpr ⟨hc, ?_⟩)
            refine Finset.mem_image.mpr ⟨p3, Finset.mem_filter.mpr ⟨hp3P, hpz⟩, ?_⟩
            have : p.1 = p3.1 := by rw [← hp3eq]
            exact this.symm.trans hp1
          · by_cases hqz : q3.2.2 = zMax
            · refine Finset.mem_union_right N1 (Finset.mem_filter.mpr ⟨hc, ?_⟩)
              refine Finset.mem_image.mpr ⟨q3, Finset.mem_filter.mpr ⟨hq3P, hqz⟩, ?_⟩
              have : q.2 = q3.2.1 := by rw [← hq3eq]
              exact this.symm.trans hq2
            · exfalso
              apply hcNotPlt
              rw [mem_corners2D_iff, isStaircase2DCorner_iff]
              have hp3lt : p3 ∈ Plt :=
                Finset.mem_filter.mpr ⟨hp3P, lt_of_le_of_ne (hzLe p3 hp3P) hpz⟩
              have hq3lt : q3 ∈ Plt :=
                Finset.mem_filter.mpr ⟨hq3P, lt_of_le_of_ne (hzLe q3 hq3P) hqz⟩
              refine ⟨⟨p, hp3eq ▸ Finset.mem_image_of_mem _ hp3lt, hp1, hp2⟩,
                ⟨q, hq3eq ▸ Finset.mem_image_of_mem _ hq3lt, hq1, hq2⟩, fun s hs => ?_⟩
              obtain ⟨t, htPlt, rfl⟩ := Finset.mem_image.mp hs
              exact hno (t.1, t.2.1) (Finset.mem_image_of_mem _ (Finset.mem_filter.mp htPlt).1)
        have hN1_le : N1.card ≤ Peq.card := by
          have hinj : Set.InjOn Prod.fst (N1 : Set (ℝ × ℝ)) :=
            (injOn_fst_corners2D (projXY P)).mono fun c hc =>
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc).1).1
          have hsub : N1.image Prod.fst ⊆ Peq.image fun p => p.1 := by
            intro x hx
            obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
            exact (Finset.mem_filter.mp hc).2
          calc
            N1.card = (N1.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Peq.image fun p => p.1).card := Finset.card_le_card hsub
            _ ≤ Peq.card := Finset.card_image_le
        have hN2_le : N2.card ≤ Peq.card := by
          have hinj : Set.InjOn Prod.snd (N2 : Set (ℝ × ℝ)) :=
            (injOn_snd_corners2D (projXY P)).mono fun c hc =>
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc).1).1
          have hsub : N2.image Prod.snd ⊆ Peq.image fun p => p.2.1 := by
            intro y hy
            obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
            exact (Finset.mem_filter.mp hc).2
          calc
            N2.card = (N2.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Peq.image fun p => p.2.1).card := Finset.card_le_card hsub
            _ ≤ Peq.card := Finset.card_image_le
        calc
          N.card ≤ (N1 ∪ N2).card := Finset.card_le_card hN_sub
          _ ≤ N1.card + N2.card := Finset.card_union_le N1 N2
          _ ≤ Peq.card + Peq.card := Nat.add_le_add hN1_le hN2_le
          _ = 2 * Peq.card := by omega
      -- Step 4: Combine via B.card + (A \ B).card = A.card + (B \ A).card.
      have hbal := card_add_sdiff_eq (corners2D (projXY Plt)) (corners2D (projXY P))
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hP
      subst hP
      simp [projXY, corners2D, corners3D]

/-- Any finite set `P ⊂ ℝ³` has at most `2 * P.card` inner 3D staircase corners. -/
theorem corners3D_card_le (P : Finset (ℝ × ℝ × ℝ)) :
    (corners3D P).card ≤ 2 * P.card :=
  (Nat.le_add_left _ _).trans (corners2D_add_corners3D_card_le P)

/-- Any finite set `P ⊂ ℝ³` has at most `2 * P.card` valid 2-support pairs `(x, y)`. -/
theorem validPairs3D_card_le (P : Finset (ℝ × ℝ × ℝ)) (S : Finset (ℝ × ℝ))
    (hS : ∀ c ∈ S, IsValidPair3D P c) : S.card ≤ 2 * P.card := by
  classical
  let S2 := S.filter fun c => c ∈ corners2D (projXY P)
  let S3 := S.filter fun c => c ∉ corners2D (projXY P)
  have hS_card : S.card = S2.card + S3.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext c; by_cases h : c ∈ corners2D (projXY P) <;> simp [S2, S3, h]
    · rw [Finset.disjoint_left]; intro c h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hS2_le : S2.card ≤ (corners2D (projXY P)).card :=
    Finset.card_le_card fun c hc => (Finset.mem_filter.mp hc).2
  -- Every c ∈ S3 lifts injectively to a 3D inner corner (c.1, c.2, z*) ∈ corners3D P.
  have hS3_le : S3.card ≤ (corners3D P).card := by
    have hlift : ∀ c ∈ S3, ∃ z : ℝ, (c.1, c.2, z) ∈ corners3D P := by
      intro c hc
      obtain ⟨hcS, hcNot2D⟩ := Finset.mem_filter.mp hc
      obtain ⟨p, hpP, q, hqP, z, hp1, hp2, hp3, hq1, hq2, hq3, hno⟩ := hS c hcS
      let blockers := P.filter fun s => s.1 < c.1 ∧ s.2.1 < c.2
      have hbl_ne : blockers.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hcNot2D
        rw [mem_corners2D_iff, isStaircase2DCorner_iff]
        refine ⟨⟨(p.1, p.2.1), Finset.mem_image_of_mem _ hpP, hp1, hp2⟩,
          ⟨(q.1, q.2.1), Finset.mem_image_of_mem _ hqP, hq1, hq2⟩, fun s hs => ?_⟩
        obtain ⟨t, htP, rfl⟩ := Finset.mem_image.mp hs
        rintro ⟨h1, h2⟩
        have : t ∈ blockers := Finset.mem_filter.mpr ⟨htP, h1, h2⟩
        rw [hemp] at this
        exact Finset.notMem_empty t this
      let zStar := (blockers.image fun s => s.2.2).min' (hbl_ne.image _)
      have hz_le : z ≤ zStar := by
        refine Finset.le_min' _ _ _ fun y hy => ?_
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hsP, hs1, hs2⟩ := Finset.mem_filter.mp hs
        by_contra hlt
        exact hno s hsP ⟨hs1, hs2, not_le.mp hlt⟩
      obtain ⟨r, hrbl, hr3⟩ := Finset.mem_image.mp
        (Finset.min'_mem (blockers.image fun s => s.2.2) (hbl_ne.image _))
      obtain ⟨hrP, hr1, hr2⟩ := Finset.mem_filter.mp hrbl
      refine ⟨zStar, mem_corners3D_iff.mpr ⟨⟨p, hpP, hp1, hp2, hp3.trans_le hz_le⟩,
        ⟨q, hqP, hq1, hq2, hq3.trans_le hz_le⟩, ⟨r, hrP, hr1, hr2, hr3⟩, fun s hsP hsDom => ?_⟩⟩
      have hsbl : s ∈ blockers := Finset.mem_filter.mpr ⟨hsP, hsDom.1, hsDom.2.1⟩
      have hle : zStar ≤ s.2.2 :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem (fun t : ℝ × ℝ × ℝ => t.2.2) hsbl)
      linarith [hsDom.2.2]
    have hsub : S3 ⊆ (corners3D P).image (fun t => (t.1, t.2.1)) := by
      intro c hc
      obtain ⟨z, hz⟩ := hlift c hc
      exact Finset.mem_image.mpr ⟨(c.1, c.2, z), hz, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have htot := corners2D_add_corners3D_card_le P
  omega

/-! ### Observation 4 (`obs:prelim-4`, `main.tex:226-229`) -/

/-- Oriented coordinate map placing corner region `C` in the positive octant relative to `S_min`
(preserving `<` on positive axes and reversing `<` on negative axes). -/
def orientCoord (C : Region26) (i : Fin 3) (x : ℝ) : ℝ :=
  match C.sign i with
  | .pos => x
  | .neg => -x
  | .mid => x

/-- Oriented 3D coordinates of a point `p` with respect to corner region `C`. -/
def orientPt (C : Region26) (p : Point3) : ℝ × ℝ × ℝ :=
  (orientCoord C 0 (p 0), orientCoord C 1 (p 1), orientCoord C 2 (p 2))

/-- The outward face of `S_min` along axis `i` for a corner region `C`. -/
@[expose] def cornerFace (C : Region26) (i : Fin 3) : Face :=
  Face.toAxisBool.symm (i, C.sign i == .pos)

theorem cornerFace_axis (C : Region26) (i : Fin 3) : (cornerFace C i).axis = i := by
  simp [cornerFace]

theorem cornerFace_isUpper (C : Region26) (i : Fin 3) :
    (cornerFace C i).isUpper = (C.sign i == .pos) := by
  simp [cornerFace]

private theorem orientCoord_inj (C : Region26) (i : Fin 3) :
    Function.Injective (orientCoord C i) := by
  intro a b h
  unfold orientCoord at h
  cases hs : C.sign i <;> simp only [hs] at h <;> linarith

private theorem orientPt_inj (C : Region26) : Function.Injective (orientPt C) := by
  intro p q h
  simp only [orientPt, Prod.mk.injEq] at h
  ext i
  fin_cases i
  · exact orientCoord_inj C 0 h.1
  · exact orientCoord_inj C 1 h.2.1
  · exact orientCoord_inj C 2 h.2.2

/-- A candidate box `S` has all 3 supports of corner region `C` coming from `B ∩ zone(S_min, C)`. -/
def HasCornerTriple (R B : Finset Point3) (hR : R.Nonempty) (C : Region26) (S : AxisBox) : Prop :=
  IsCandidateBox R B hR S ∧
    ∀ i : Fin 3, ∃ p ∈ B, p ∈ Region26.zone (minEnclosingBox R hR) C ∧
      SupportsFace S (cornerFace C i) p

theorem hasCornerTriple_iff {R B : Finset Point3} {hR : R.Nonempty} {C : Region26} {S : AxisBox} :
    HasCornerTriple R B hR C S ↔
      IsCandidateBox R B hR S ∧
        ∀ i : Fin 3, ∃ p ∈ B, p ∈ Region26.zone (minEnclosingBox R hR) C ∧
          SupportsFace S (cornerFace C i) p := by
  rfl

private theorem orient_lt_of_between {S : AxisBox} {C : Region26} {i : Fin 3}
    (hC : C.sign i ≠ .mid) {p : Point3}
    (hpIn : S.lower i < p i ∧ p i < S.upper i) :
    orientCoord C i (p i) < orientCoord C i (S.faceCoord (cornerFace C i)) := by
  unfold orientCoord cornerFace
  cases hs : C.sign i with
  | mid => exact absurd hs hC
  | pos =>
    have hfc : S.faceCoord (Face.toAxisBool.symm (i, true)) = S.upper i := by
      fin_cases i <;> rfl
    have hbeq : (SideSign.pos == SideSign.pos) = true := rfl
    dsimp only
    rw [hbeq, hfc]
    exact hpIn.2
  | neg =>
    have hfc : S.faceCoord (Face.toAxisBool.symm (i, false)) = S.lower i := by
      fin_cases i <;> rfl
    have hbeq : (SideSign.neg == SideSign.pos) = false := rfl
    dsimp only
    rw [hbeq, hfc]
    linarith [hpIn.1]

private theorem between_of_orient_lt {Smin S : AxisBox} {C : Region26} {i : Fin 3}
    (hC : C.sign i ≠ .mid) (hminS : Smin ≤ S) {p : Point3}
    (hpZone : Region26.coordInSign (Smin.lower i) (Smin.upper i) (p i) (C.sign i))
    (hlt : orientCoord C i (p i) < orientCoord C i (S.faceCoord (cornerFace C i))) :
    S.lower i < p i ∧ p i < S.upper i := by
  have hle := AxisBox.le_iff.mp hminS i
  have hbox := Smin.hle i
  unfold orientCoord cornerFace at hlt
  cases hs : C.sign i with
  | mid => exact absurd hs hC
  | pos =>
    have hfc : S.faceCoord (Face.toAxisBool.symm (i, true)) = S.upper i := by
      fin_cases i <;> rfl
    have hbeq : (SideSign.pos == SideSign.pos) = true := rfl
    rw [hs, hbeq] at hlt
    dsimp only at hlt
    rw [hfc] at hlt
    simp only [hs, Region26.coordInSign_pos] at hpZone
    exact ⟨by linarith, hlt⟩
  | neg =>
    have hfc : S.faceCoord (Face.toAxisBool.symm (i, false)) = S.lower i := by
      fin_cases i <;> rfl
    have hbeq : (SideSign.neg == SideSign.pos) = false := rfl
    rw [hs, hbeq] at hlt
    dsimp only at hlt
    rw [hfc] at hlt
    simp only [hs, Region26.coordInSign_neg] at hpZone
    exact ⟨by linarith, by linarith⟩

private theorem corner_sign_ne_mid {C : Region26} (hC : C.isCorner) (i : Fin 3) :
    C.sign i ≠ .mid := by
  have hfull : (Finset.univ.filter fun j : Fin 3 => C.sign j ≠ .mid) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    have h1 : (Finset.univ.filter fun j : Fin 3 => C.sign j ≠ .mid).card = 3 := hC
    simp [h1]
  have hi : i ∈ Finset.univ.filter (fun j : Fin 3 => C.sign j ≠ .mid) := by
    rw [hfull]; exact Finset.mem_univ i
  exact (Finset.mem_filter.mp hi).2

private theorem not_mem_of_mem_zone_corner {Smin : AxisBox} {C : Region26} (hC : C.isCorner)
    {p : Point3} (hpZ : p ∈ Region26.zone Smin C) : p ∉ Smin := by
  intro hpIn
  have h0 := Region26.mem_zone_iff.mp hpZ 0
  have hm := AxisBox.mem_iff.mp hpIn 0
  cases hs : C.sign 0 with
  | mid => exact corner_sign_ne_mid hC 0 hs
  | pos =>
    rw [hs, Region26.coordInSign_pos] at h0
    linarith [hm.2]
  | neg =>
    rw [hs, Region26.coordInSign_neg] at h0
    linarith [hm.1]

/-- **Observation 4 (`obs:prelim-4`, `main.tex:226-229`)**: For every corner region `C`, there are
at most `2 * B.card` (hence `O(m)`) distinct corner-coordinate triples `(c₀, c₁, c₂)` of candidate
boxes whose three `C`-face supports all come from `C`. -/
theorem obs_prelim_4 {R B : Finset Point3} {hR : R.Nonempty}
    {C : Region26} (hC : C.isCorner)
    (T : Finset (ℝ × ℝ × ℝ))
    (hT : ∀ t ∈ T, ∃ S : AxisBox, HasCornerTriple R B hR C S ∧
      t = (S.faceCoord (cornerFace C 0), S.faceCoord (cornerFace C 1),
           S.faceCoord (cornerFace C 2))) :
    T.card ≤ 2 * B.card := by
  classical
  let BC : Finset Point3 := B.filter fun p => p ∈ Region26.zone (minEnclosingBox R hR) C
  let P : Finset (ℝ × ℝ × ℝ) := BC.image (orientPt C)
  let orientTriple : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t =>
    (orientCoord C 0 t.1, orientCoord C 1 t.2.1, orientCoord C 2 t.2.2)
  have hinj : Set.InjOn orientTriple (T : Set (ℝ × ℝ × ℝ)) := by
    intro a _ b _ hEq
    simp only [orientTriple, Prod.mk.injEq] at hEq
    rcases a with ⟨a0, a1, a2⟩
    rcases b with ⟨b0, b1, b2⟩
    simp only [Prod.mk.injEq]
    exact ⟨orientCoord_inj C 0 hEq.1, orientCoord_inj C 1 hEq.2.1, orientCoord_inj C 2 hEq.2.2⟩
  have hsub : T.image orientTriple ⊆ corners3D P := by
    intro c hc
    obtain ⟨t, htT, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨S, ⟨hCand, hSup⟩, rfl⟩ := hT t htT
    have hminS := minEnclosingBox_le_of_isSeparatingBox (isCandidateBox_iff.mp hCand).1
    obtain ⟨p0, hp0B, hp0Z, hp0S⟩ := hSup 0
    obtain ⟨p1, hp1B, hp1Z, hp1S⟩ := hSup 1
    obtain ⟨p2, hp2B, hp2Z, hp2S⟩ := hSup 2
    rw [mem_corners3D_iff]
    refine ⟨⟨orientPt C p0, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp0B, hp0Z⟩),
        ?_, ?_, ?_⟩,
      ⟨orientPt C p1, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp1B, hp1Z⟩),
        ?_, ?_, ?_⟩,
      ⟨orientPt C p2, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp2B, hp2Z⟩),
        ?_, ?_, ?_⟩, ?_⟩
    · simp only [orientPt, orientTriple]
      have hEq := (supportsFace_iff.mp hp0S).1
      rw [cornerFace_axis] at hEq; rw [hEq]
    · exact orient_lt_of_between (corner_sign_ne_mid hC 1)
        ((supportsFace_iff.mp hp0S).2 1 (by rw [cornerFace_axis]; decide))
    · exact orient_lt_of_between (corner_sign_ne_mid hC 2)
        ((supportsFace_iff.mp hp0S).2 2 (by rw [cornerFace_axis]; decide))
    · exact orient_lt_of_between (corner_sign_ne_mid hC 0)
        ((supportsFace_iff.mp hp1S).2 0 (by rw [cornerFace_axis]; decide))
    · simp only [orientPt, orientTriple]
      have hEq := (supportsFace_iff.mp hp1S).1
      rw [cornerFace_axis] at hEq; rw [hEq]
    · exact orient_lt_of_between (corner_sign_ne_mid hC 2)
        ((supportsFace_iff.mp hp1S).2 2 (by rw [cornerFace_axis]; decide))
    · exact orient_lt_of_between (corner_sign_ne_mid hC 0)
        ((supportsFace_iff.mp hp2S).2 0 (by rw [cornerFace_axis]; decide))
    · exact orient_lt_of_between (corner_sign_ne_mid hC 1)
        ((supportsFace_iff.mp hp2S).2 1 (by rw [cornerFace_axis]; decide))
    · simp only [orientPt, orientTriple]
      have hEq := (supportsFace_iff.mp hp2S).1
      rw [cornerFace_axis] at hEq; rw [hEq]
    · intro s hsP hsDom
      obtain ⟨q, hqBC, rfl⟩ := Finset.mem_image.mp hsP
      obtain ⟨hqB, hqZ⟩ := Finset.mem_filter.mp hqBC
      have hqInt : q ∈ S.interior := by
        rw [AxisBox.mem_interior_iff]
        intro i
        fin_cases i
        · exact between_of_orient_lt (corner_sign_ne_mid hC 0) hminS
            (Region26.mem_zone_iff.mp hqZ 0) hsDom.1
        · exact between_of_orient_lt (corner_sign_ne_mid hC 1) hminS
            (Region26.mem_zone_iff.mp hqZ 1) hsDom.2.1
        · exact between_of_orient_lt (corner_sign_ne_mid hC 2) hminS
            (Region26.mem_zone_iff.mp hqZ 2) hsDom.2.2
      exact not_mem_of_mem_zone_corner hC hqZ
        ((isSeparatingBox_iff.mp (isCandidateBox_iff.mp hCand).1).2 q hqB hqInt)
  calc
    T.card = (T.image orientTriple).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (corners3D P).card := Finset.card_le_card hsub
    _ ≤ 2 * P.card := corners3D_card_le P
    _ ≤ 2 * BC.card := Nat.mul_le_mul_left 2 Finset.card_image_le
    _ ≤ 2 * B.card := Nat.mul_le_mul_left 2 (Finset.card_filter_le _ _)

/-- Companion pair bound from the same telescoping sweep: for every corner region `C` and any two
distinct coordinate axes `i ≠ j` (with third axis `k`), there are at most `2 * B.card` distinct
face-coordinate pairs `(c_i, c_j)` of candidate boxes whose `i`- and `j`-faces are supported by
blue points from `C`. -/
theorem obs_prelim_4_pairs {R B : Finset Point3} {hR : R.Nonempty}
    {C : Region26} (hC : C.isCorner)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (T : Finset (ℝ × ℝ))
    (hT : ∀ t ∈ T, ∃ S : AxisBox, IsCandidateBox R B hR S ∧
      (∃ p ∈ B, p ∈ Region26.zone (minEnclosingBox R hR) C ∧
        SupportsFace S (cornerFace C i) p) ∧
      (∃ q ∈ B, q ∈ Region26.zone (minEnclosingBox R hR) C ∧
        SupportsFace S (cornerFace C j) q) ∧
      t = (S.faceCoord (cornerFace C i), S.faceCoord (cornerFace C j))) :
    T.card ≤ 2 * B.card := by
  classical
  let BC : Finset Point3 := B.filter fun p => p ∈ Region26.zone (minEnclosingBox R hR) C
  let permPt : Point3 → ℝ × ℝ × ℝ := fun p =>
    (orientCoord C i (p i), orientCoord C j (p j), orientCoord C k (p k))
  let P : Finset (ℝ × ℝ × ℝ) := BC.image permPt
  let orientPair : ℝ × ℝ → ℝ × ℝ := fun t => (orientCoord C i t.1, orientCoord C j t.2)
  have hinj : Set.InjOn orientPair (T : Set (ℝ × ℝ)) := by
    intro a _ b _ hEq
    simp only [orientPair, Prod.mk.injEq] at hEq
    exact Prod.ext (orientCoord_inj C i hEq.1) (orientCoord_inj C j hEq.2)
  have hvalid : ∀ c ∈ T.image orientPair, IsValidPair3D P c := by
    intro c hc
    obtain ⟨t, htT, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨S, hCand, ⟨p, hpB, hpZ, hpS⟩, ⟨q, hqB, hqZ, hqS⟩, rfl⟩ := hT t htT
    have hminS := minEnclosingBox_le_of_isSeparatingBox (isCandidateBox_iff.mp hCand).1
    refine ⟨permPt p, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hpB, hpZ⟩),
      permPt q, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hqB, hqZ⟩),
      orientCoord C k (S.faceCoord (cornerFace C k)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hEq := (supportsFace_iff.mp hpS).1
      rw [cornerFace_axis] at hEq; dsimp only [permPt, orientPair]; rw [hEq]
    · exact orient_lt_of_between (corner_sign_ne_mid hC j)
        ((supportsFace_iff.mp hpS).2 j (by rw [cornerFace_axis]; exact hij.symm))
    · exact orient_lt_of_between (corner_sign_ne_mid hC k)
        ((supportsFace_iff.mp hpS).2 k (by rw [cornerFace_axis]; exact hik.symm))
    · exact orient_lt_of_between (corner_sign_ne_mid hC i)
        ((supportsFace_iff.mp hqS).2 i (by rw [cornerFace_axis]; exact hij))
    · have hEq := (supportsFace_iff.mp hqS).1
      rw [cornerFace_axis] at hEq; dsimp only [permPt, orientPair]; rw [hEq]
    · exact orient_lt_of_between (corner_sign_ne_mid hC k)
        ((supportsFace_iff.mp hqS).2 k (by rw [cornerFace_axis]; exact hjk.symm))
    · intro s hsP hsDom
      obtain ⟨r, hrBC, rfl⟩ := Finset.mem_image.mp hsP
      obtain ⟨hrB, hrZ⟩ := Finset.mem_filter.mp hrBC
      have hrInt : r ∈ S.interior := by
        rw [AxisBox.mem_interior_iff]
        intro a
        have ha : a = i ∨ a = j ∨ a = k := by
          fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases a <;> simp_all
        rcases ha with rfl | rfl | rfl
        · exact between_of_orient_lt (corner_sign_ne_mid hC a) hminS
            (Region26.mem_zone_iff.mp hrZ a) hsDom.1
        · exact between_of_orient_lt (corner_sign_ne_mid hC a) hminS
            (Region26.mem_zone_iff.mp hrZ a) hsDom.2.1
        · exact between_of_orient_lt (corner_sign_ne_mid hC a) hminS
            (Region26.mem_zone_iff.mp hrZ a) hsDom.2.2
      exact not_mem_of_mem_zone_corner hC hrZ
        ((isSeparatingBox_iff.mp (isCandidateBox_iff.mp hCand).1).2 r hrB hrInt)
  calc
    T.card = (T.image orientPair).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ 2 * P.card := validPairs3D_card_le P (T.image orientPair) hvalid
    _ ≤ 2 * BC.card := Nat.mul_le_mul_left 2 Finset.card_image_le
    _ ≤ 2 * B.card := Nat.mul_le_mul_left 2 (Finset.card_filter_le _ _)

end Papers.arxiv_2012_12846
