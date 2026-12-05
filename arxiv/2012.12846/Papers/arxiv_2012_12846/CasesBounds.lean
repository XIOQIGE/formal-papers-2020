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

public import Papers.arxiv_2012_12846.CornerTriples
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Section 3 Support-Count Bounds, Cases 1–8 Definitions, and Sound Case Upper Bounds

Formalizes the sound combinatorial results of Section 3 (`main.tex`,
lines 234–496):

* **Four structural support-count bounds (`main.tex:237-246`)**:
  - `supports_in_halfspace_le_five`: at most 5 supports in any halfspace of `S_min`.
  - `supports_in_inter_halfspaces_le_four`: at most 4 supports in the intersection of two
    distinct halfspaces of `S_min`.
  - `supports_in_two_edge_regions_le_three`: at most 3 supports in any two edge regions within a
    halfspace of `S_min`.
  - `supports_in_corner_region_le_three`: at most 3 supports in any corner region.
* **Cases 1–8 definitions (`main.tex:276-292`)**: `InCase1` through `InCase8` and
  `InAnyOfCases1to8`, plus `not_inAnyOfCases1to8_of_halfspace_le_two`.
* **Sound combinatorial upper bounds**:
  - `five_in_halfspace_card_le` and `five_in_any_halfspace_card_le` (`≤ 12 * m²`): unified `O(m²)`
    bound covering **Cases 1, 2, and 3** (`case_1_sharp_upper_bound`, `case_2_card_le`,
    `case_3_card_le`; repairing Case 1's refuted `O(m)` claim to tight `Θ(m²)`).
  - `case_4_canonical_card_le` (`≤ m`, **Case 4**, `main.tex:393-408`).
  - `case_6_canonical_card_le` (`≤ m²`, **Case 6**, `main.tex:438-456`, proved via the `(p_F, p_R)`
    cascade rather than the refuted `O(1)`-per-`p_T` claim at `main.tex:455`).
  - `case_7_canonical_card_le` (`≤ 4 * m³`, **Case 7**, `main.tex:458-477`).
  - `case_8_card_le` (`≤ 32 * m²`, **Case 8**, `main.tex:479-496`, from Observation 4).
-/

public section

namespace Papers.arxiv_2012_12846

/-! ### Support Tuples and Section 3 Support-Count Bounds (`main.tex:237-246`) -/

/-- A 6-tuple of blue points supporting the 6 faces of a candidate box `S`. -/
def IsSupportTuple (R B : Finset Point3) (hR : R.Nonempty) (S : AxisBox)
    (sup : Face → Point3) : Prop :=
  IsCandidateBox R B hR S ∧ ∀ f : Face, sup f ∈ B ∧ SupportsFace S f (sup f)

/-- Number of faces `f : Face` whose support `sup f` lies in a set `A ⊆ ℝ³`. -/
noncomputable def supportCountIn (sup : Face → Point3) (A : Set Point3) : ℕ := by
  classical
  exact (Finset.univ.filter fun f : Face => sup f ∈ A).card

theorem supportCountIn_le_card {sup : Face → Point3} {A : Set Point3} {F : Finset Face}
    (h : ∀ f : Face, sup f ∈ A → f ∈ F) : supportCountIn sup A ≤ F.card := by
  classical
  unfold supportCountIn
  exact Finset.card_le_card fun f hf => h f (Finset.mem_filter.mp hf).2

theorem supportCountIn_eq_card_filter {sup : Face → Point3} {A : Set Point3}
    (P : Face → Prop) [DecidablePred P] (h : ∀ f : Face, sup f ∈ A ↔ P f) :
    supportCountIn sup A = (Finset.univ.filter P).card := by
  classical
  unfold supportCountIn
  congr 1
  ext f
  simp [h]

theorem isSupportTuple_iff {R B : Finset Point3} {hR : R.Nonempty} {S : AxisBox}
    {sup : Face → Point3} :
    IsSupportTuple R B hR S sup ↔
      IsCandidateBox R B hR S ∧ ∀ f : Face, sup f ∈ B ∧ SupportsFace S f (sup f) := by
  rfl

/-- A support of face `f` of a separating box `S ≥ S_min` cannot lie in the opposite halfspace
`halfspace S_min f.opp`. -/
theorem not_support_opp_in_halfspace {Smin S : AxisBox} (hminS : Smin ≤ S)
    {f : Face} {p : Point3} (hSup : SupportsFace S f p) :
    p ∉ halfspace Smin f.opp := by
  rw [mem_halfspace_iff, Face.axis_opp, Face.isUpper_opp]
  have hpEq := (supportsFace_iff.mp hSup).1
  have hle := AxisBox.le_iff.mp hminS f.axis
  have hbox := Smin.hle f.axis
  cases hu : f.isUpper
  · rw [AxisBox.faceCoord_of_not_isUpper hu] at hpEq
    simp only [Bool.not_false, ↓reduceIte, not_lt]
    linarith
  · rw [AxisBox.faceCoord_of_isUpper hu] at hpEq
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, not_lt]
    linarith

/-- **Section 3, Bullet 1 (`main.tex:239`)**: No more than 5 supports of a candidate box can be
located in any halfspace of `S_min`. -/
theorem supports_in_halfspace_le_five {R B : Finset Point3} {hR : R.Nonempty}
    {S : AxisBox} {sup : Face → Point3} (hSup : IsSupportTuple R B hR S sup) (h : Face) :
    supportCountIn sup (halfspace (minEnclosingBox R hR) h) ≤ 5 := by
  have hminS := minEnclosingBox_le_of_isSeparatingBox (isCandidateBox_iff.mp hSup.1).1
  have hle : supportCountIn sup (halfspace (minEnclosingBox R hR) h) ≤
      (Finset.univ.erase h.opp).card := by
    refine supportCountIn_le_card fun f hf =>
      Finset.mem_erase.mpr ⟨fun heq => ?_, Finset.mem_univ f⟩
    have hnot := not_support_opp_in_halfspace hminS (hSup.2 h.opp).2
    rw [Face.opp_opp] at hnot
    exact hnot (heq ▸ hf)
  calc
    supportCountIn sup (halfspace (minEnclosingBox R hR) h)
      ≤ (Finset.univ.erase h.opp).card := hle
    _ = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Face.card_face]

/-- **Section 3, Bullet 2 (`main.tex:241`)**: No more than 4 supports can be located in the
intersection of two distinct halfspaces of `S_min`. -/
theorem supports_in_inter_halfspaces_le_four {R B : Finset Point3} {hR : R.Nonempty}
    {S : AxisBox} {sup : Face → Point3} (hSup : IsSupportTuple R B hR S sup)
    {h₁ h₂ : Face} (hne : h₁ ≠ h₂) :
    supportCountIn sup (halfspace (minEnclosingBox R hR) h₁ ∩
      halfspace (minEnclosingBox R hR) h₂) ≤ 4 := by
  have hminS := minEnclosingBox_le_of_isSeparatingBox (isCandidateBox_iff.mp hSup.1).1
  have hopp_ne : h₁.opp ≠ h₂.opp := fun h => hne (by simpa using congr_arg Face.opp h)
  have hle : supportCountIn sup (halfspace (minEnclosingBox R hR) h₁ ∩
      halfspace (minEnclosingBox R hR) h₂) ≤ ((Finset.univ.erase h₁.opp).erase h₂.opp).card := by
    refine supportCountIn_le_card fun f hf => Finset.mem_erase.mpr ⟨fun heq => ?_,
      Finset.mem_erase.mpr ⟨fun heq => ?_, Finset.mem_univ f⟩⟩
    · have hnot := not_support_opp_in_halfspace hminS (hSup.2 h₂.opp).2
      rw [Face.opp_opp] at hnot
      exact hnot (heq ▸ hf.2)
    · have hnot := not_support_opp_in_halfspace hminS (hSup.2 h₁.opp).2
      rw [Face.opp_opp] at hnot
      exact hnot (heq ▸ hf.1)
  calc
    supportCountIn sup (halfspace (minEnclosingBox R hR) h₁ ∩ halfspace (minEnclosingBox R hR) h₂)
      ≤ ((Finset.univ.erase h₁.opp).erase h₂.opp).card := hle
    _ = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hopp_ne.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Face.card_face]

/-- Any point in the zone of a region `r : Region26` can only support a face `f` for which
`r.inHalfspace f` holds (provided `S ≥ S_min` and `p` lies outside `S_min` on `f.axis`, or in fact
for `r.sign f.axis = .mid`, if `p` supports `f`, `S.faceCoord f` would lie inside `S_min` which is
impossible under `S_min.lower < S_min.upper` unless `p` equals a boundary of `S_min`). -/
theorem inHalfspace_of_support_in_zone {Smin S : AxisBox} (hminS : Smin ≤ S)
    {r : Region26} {f : Face} {p : Point3}
    (hpZone : p ∈ Region26.zone Smin r) (hpSup : SupportsFace S f p)
    (hpNe : p f.axis ≠ Smin.lower f.axis ∧ p f.axis ≠ Smin.upper f.axis) :
    r.inHalfspace f := by
  have hpEq := (supportsFace_iff.mp hpSup).1
  have hle := AxisBox.le_iff.mp hminS f.axis
  have hbox := Smin.hle f.axis
  have hz := Region26.mem_zone_iff.mp hpZone f.axis
  rw [Region26.inHalfspace_iff]
  cases hu : f.isUpper
  · rw [AxisBox.faceCoord_of_not_isUpper hu] at hpEq
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hs : r.sign f.axis <;> simp only [hs] at hz
    · rfl
    · rw [Region26.coordInSign_mid] at hz
      exact absurd (le_antisymm (hpEq ▸ hle.1) hz.1) hpNe.1
    · rw [Region26.coordInSign_pos] at hz
      linarith
  · rw [AxisBox.faceCoord_of_isUpper hu] at hpEq
    simp only [↓reduceIte]
    cases hs : r.sign f.axis <;> simp only [hs] at hz
    · rw [Region26.coordInSign_neg] at hz
      linarith
    · rw [Region26.coordInSign_mid] at hz
      exact absurd (le_antisymm hz.2 (hpEq ▸ hle.2)) hpNe.2
    · rfl

private theorem card_inHalfspace_of_isEdge {E : Region26} (hE : E.isEdge) :
    (Finset.univ.filter fun f : Face => E.inHalfspace f).card = 2 := by
  revert E hE
  decide

private theorem card_inHalfspace_of_isCorner {C : Region26} (hC : C.isCorner) :
    (Finset.univ.filter fun f : Face => C.inHalfspace f).card = 3 := by
  revert C hC
  decide

/-- **Section 3, Bullet 3 (`main.tex:243`)**: Under `StandingHyps`, no more than 3 supports of a
candidate box can be located in two edge regions (staircases) within a halfspace `H` of `S_min`. -/
theorem supports_in_two_edge_regions_le_three {R B : Finset Point3} (h : StandingHyps R B)
    {S : AxisBox} {sup : Face → Point3} (hSup : IsSupportTuple R B h.red_nonempty S sup)
    {H : Face} {E₁ E₂ : Region26}
    (hE₁ : E₁.isEdge) (hE₁H : E₁.inHalfspace H)
    (hE₂ : E₂.isEdge) (hE₂H : E₂.inHalfspace H) :
    supportCountIn sup (Region26.zone (minEnclosingBox R h.red_nonempty) E₁ ∪
      Region26.zone (minEnclosingBox R h.red_nonempty) E₂) ≤ 3 := by
  classical
  have hminS := minEnclosingBox_le_of_isSeparatingBox (isCandidateBox_iff.mp hSup.1).1
  let A₁ := Finset.univ.filter fun f : Face => E₁.inHalfspace f
  let A₂ := Finset.univ.filter fun f : Face => E₂.inHalfspace f
  have hle1 : supportCountIn sup (Region26.zone (minEnclosingBox R h.red_nonempty) E₁ ∪
      Region26.zone (minEnclosingBox R h.red_nonempty) E₂) ≤ (A₁ ∪ A₂).card := by
    refine supportCountIn_le_card fun f hmem => ?_
    have hne := blue_coord_ne_minEnclosingBox h (hSup.2 f).1 f.axis
    rcases hmem with h1 | h2
    · exact Finset.mem_union_left A₂ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ f, inHalfspace_of_support_in_zone hminS h1 (hSup.2 f).2 hne⟩)
    · exact Finset.mem_union_right A₁ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ f, inHalfspace_of_support_in_zone hminS h2 (hSup.2 f).2 hne⟩)
  have hH_inter : H ∈ A₁ ∩ A₂ := Finset.mem_inter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ H, hE₁H⟩,
     Finset.mem_filter.mpr ⟨Finset.mem_univ H, hE₂H⟩⟩
  have hinter_pos : 1 ≤ (A₁ ∩ A₂).card := Finset.card_pos.mpr ⟨H, hH_inter⟩
  have hcard1 : A₁.card = 2 := card_inHalfspace_of_isEdge hE₁
  have hcard2 : A₂.card = 2 := card_inHalfspace_of_isEdge hE₂
  have hunion := Finset.card_union_add_card_inter A₁ A₂
  have hle : (A₁ ∪ A₂).card ≤ 3 := by omega
  exact hle1.trans hle

/-- **Section 3, Bullet 4 (`main.tex:245`)**: Under `StandingHyps`, no more than 3 supports can be
located in any corner region `C`. -/
theorem supports_in_corner_region_le_three {R B : Finset Point3} (h : StandingHyps R B)
    {S : AxisBox} {sup : Face → Point3} (hSup : IsSupportTuple R B h.red_nonempty S sup)
    {C : Region26} (hC : C.isCorner) :
    supportCountIn sup (Region26.zone (minEnclosingBox R h.red_nonempty) C) ≤ 3 := by
  have hminS := minEnclosingBox_le_of_isSeparatingBox (isCandidateBox_iff.mp hSup.1).1
  have hle : supportCountIn sup (Region26.zone (minEnclosingBox R h.red_nonempty) C) ≤
      (Finset.univ.filter fun f : Face => C.inHalfspace f).card := by
    refine supportCountIn_le_card fun f hmem => ?_
    have hne := blue_coord_ne_minEnclosingBox h (hSup.2 f).1 f.axis
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ f, inHalfspace_of_support_in_zone hminS hmem (hSup.2 f).2 hne⟩
  exact hle.trans (card_inHalfspace_of_isCorner hC).le

/-! ### Formal Definitions of Cases 1–8 (`main.tex:276-292`) -/

/-- **Case 1 (`main.tex:277`)**: 5 supports in a halfspace `H` of `S_min`, out of which 4 in a
perpendicular halfspace `H' ⊥ H`. -/
def InCase1 (R B : Finset Point3) (hR : R.Nonempty) (S : AxisBox) : Prop :=
  ∃ sup, IsSupportTuple R B hR S sup ∧ ∃ h h' : Face, h.Perp h' ∧
    supportCountIn sup (halfspace (minEnclosingBox R hR) h) = 5 ∧
    supportCountIn sup (halfspace (minEnclosingBox R hR) h ∩
      halfspace (minEnclosingBox R hR) h') = 4

theorem inCase1_iff {R B : Finset Point3} {hR : R.Nonempty} {S : AxisBox} :
    InCase1 R B hR S ↔
      ∃ sup, IsSupportTuple R B hR S sup ∧ ∃ h h' : Face, h.Perp h' ∧
        supportCountIn sup (halfspace (minEnclosingBox R hR) h) = 5 ∧
        supportCountIn sup (halfspace (minEnclosingBox R hR) h ∩
          halfspace (minEnclosingBox R hR) h') = 4 := by
  rfl

/-- **Case 2 (`main.tex:279`)**: 5 supports in a halfspace `H` of `S_min`, out of which 3 in a
perpendicular halfspace `H' ⊥ H`. -/
def InCase2 (R B : Finset Point3) (hR : R.Nonempty) (S : AxisBox) : Prop :=
  ∃ sup, IsSupportTuple R B hR S sup ∧ ∃ h h' : Face, h.Perp h' ∧
    supportCountIn sup (halfspace (minEnclosingBox R hR) h) = 5 ∧
    supportCountIn sup (halfspace (minEnclosingBox R hR) h ∩
      halfspace (minEnclosingBox R hR) h') = 3

/-- **Case 3 (`main.tex:281`)**: 5 supports in a halfspace `H` of `S_min`, out of which 2 in a
perpendicular halfspace `H' ⊥ H`, and at least one in an edge region `E ⊂ H \ H'`. -/
def InCase3 (R B : Finset Point3) (hR : R.Nonempty) (S : AxisBox) : Prop :=
  ∃ sup, IsSupportTuple R B hR S sup ∧ ∃ h h' : Face, h.Perp h' ∧
    supportCountIn sup (halfspace (minEnclosingBox R hR) h) = 5 ∧
    supportCountIn sup (halfspace (minEnclosingBox R hR) h ∩
      halfspace (minEnclosingBox R hR) h') = 2 ∧
    ∃ E : Region26, E.isEdge ∧ E.inHalfspace h ∧ ¬ E.inHalfspace h' ∧
      1 ≤ supportCountIn sup (Region26.zone (minEnclosingBox R hR) E)

/-- **Case 4 (`main.tex:283`)**: 5 supports in a halfspace `H` of `S_min`, out of which 3 in two
edge regions `E₁, E₂ ⊂ H \ H'`. -/
def InCase4 (R B : Finset Point3) (hR : R.Nonempty) (S : AxisBox) : Prop :=
  ∃ sup, IsSupportTuple R B hR S sup ∧ ∃ h h' : Face, h.Perp h' ∧
    supportCountIn sup (halfspace (minEnclosingBox R hR) h) = 5 ∧
    ∃ E₁ E₂ : Region26, E₁.isEdge ∧ E₂.isEdge ∧
      E₁.inHalfspace h ∧ E₂.inHalfspace h ∧ ¬ E₁.inHalfspace h' ∧ ¬ E₂.inHalfspace h' ∧
      supportCountIn sup (Region26.zone (minEnclosingBox R hR) E₁ ∪
        Region26.zone (minEnclosingBox R hR) E₂) = 3

/-- **Case 5 (`main.tex:285`)**: 4 supports in a halfspace `H` of `S_min`, 3 of which in the
complement `C_{H'}` of a perpendicular halfspace `H' ⊥ H`. -/
def InCase5 (R B : Finset Point3) (hR : R.Nonempty) (S : AxisBox) : Prop :=
  ∃ sup, IsSupportTuple R B hR S sup ∧ ∃ h h' : Face, h.Perp h' ∧
    supportCountIn sup (halfspace (minEnclosingBox R hR) h) = 4 ∧
    supportCountIn sup (halfspace (minEnclosingBox R hR) h ∩
      complHalfspace (minEnclosingBox R hR) h') = 3

theorem inCase5_iff {R B : Finset Point3} {hR : R.Nonempty} {S : AxisBox} :
    InCase5 R B hR S ↔
      ∃ sup, IsSupportTuple R B hR S sup ∧ ∃ h h' : Face, h.Perp h' ∧
        supportCountIn sup (halfspace (minEnclosingBox R hR) h) = 4 ∧
        supportCountIn sup (halfspace (minEnclosingBox R hR) h ∩
          complHalfspace (minEnclosingBox R hR) h') = 3 := by
  rfl

/-- **Case 6 (`main.tex:287`)**: 4 supports in a halfspace `H` of `S_min`, with one support in
each corner region within `H ∩ H'`. -/
def InCase6 (R B : Finset Point3) (hR : R.Nonempty) (S : AxisBox) : Prop :=
  ∃ sup, IsSupportTuple R B hR S sup ∧ ∃ h h' : Face, h.Perp h' ∧
    supportCountIn sup (halfspace (minEnclosingBox R hR) h) = 4 ∧
    ∀ C : Region26, C.isCorner → C.inHalfspace h → C.inHalfspace h' →
      supportCountIn sup (Region26.zone (minEnclosingBox R hR) C) = 1

theorem inCase6_iff {R B : Finset Point3} {hR : R.Nonempty} {S : AxisBox} :
    InCase6 R B hR S ↔
      ∃ sup, IsSupportTuple R B hR S sup ∧ ∃ h h' : Face, h.Perp h' ∧
        supportCountIn sup (halfspace (minEnclosingBox R hR) h) = 4 ∧
        ∀ C : Region26, C.isCorner → C.inHalfspace h → C.inHalfspace h' →
          supportCountIn sup (Region26.zone (minEnclosingBox R hR) C) = 1 := by
  rfl

/-- **Case 7 (`main.tex:289`)**: 4 supports in a halfspace `H` of `S_min`, with two supports in
one of the corner regions of `H ∩ H'`. -/
def InCase7 (R B : Finset Point3) (hR : R.Nonempty) (S : AxisBox) : Prop :=
  ∃ sup, IsSupportTuple R B hR S sup ∧ ∃ h h' : Face, h.Perp h' ∧
    supportCountIn sup (halfspace (minEnclosingBox R hR) h) = 4 ∧
    ∃ C : Region26, C.isCorner ∧ C.inHalfspace h ∧ C.inHalfspace h' ∧
      supportCountIn sup (Region26.zone (minEnclosingBox R hR) C) = 2

theorem inCase7_iff {R B : Finset Point3} {hR : R.Nonempty} {S : AxisBox} :
    InCase7 R B hR S ↔
      ∃ sup, IsSupportTuple R B hR S sup ∧ ∃ h h' : Face, h.Perp h' ∧
        supportCountIn sup (halfspace (minEnclosingBox R hR) h) = 4 ∧
        ∃ C : Region26, C.isCorner ∧ C.inHalfspace h ∧ C.inHalfspace h' ∧
          supportCountIn sup (Region26.zone (minEnclosingBox R hR) C) = 2 := by
  rfl

/-- **Case 8 (`main.tex:291`)**: 3 supports in each of two opposite corner regions `C` and
`C.opp`. -/
def InCase8 (R B : Finset Point3) (hR : R.Nonempty) (S : AxisBox) : Prop :=
  ∃ sup, IsSupportTuple R B hR S sup ∧ ∃ C : Region26, C.isCorner ∧
    supportCountIn sup (Region26.zone (minEnclosingBox R hR) C) = 3 ∧
    supportCountIn sup (Region26.zone (minEnclosingBox R hR) C.opp) = 3

/-- Disjunction of all 8 cases listed in Section 3 (`main.tex:276-292`). -/
def InAnyOfCases1to8 (R B : Finset Point3) (hR : R.Nonempty) (S : AxisBox) : Prop :=
  InCase1 R B hR S ∨ InCase2 R B hR S ∨ InCase3 R B hR S ∨ InCase4 R B hR S ∨
    InCase5 R B hR S ∨ InCase6 R B hR S ∨ InCase7 R B hR S ∨ InCase8 R B hR S

/-- If every support tuple of `S` has at most 2 supports in every halfspace of `S_min`, then `S`
belongs to none of Cases 1–8 (`main.tex:276-292`). -/
theorem not_inAnyOfCases1to8_of_halfspace_le_two {R B : Finset Point3} {hR : R.Nonempty}
    {S : AxisBox}
    (hle : ∀ sup, IsSupportTuple R B hR S sup →
      ∀ h : Face, supportCountIn sup (halfspace (minEnclosingBox R hR) h) ≤ 2) :
    ¬ InAnyOfCases1to8 R B hR S := by
  rintro (⟨sup, hSup, h, _, _, h5, _⟩ | ⟨sup, hSup, h, _, _, h5, _⟩ |
    ⟨sup, hSup, h, _, _, h5, _, _⟩ | ⟨sup, hSup, h, _, _, h5, _⟩ |
    ⟨sup, hSup, h, _, _, h4, _⟩ | ⟨sup, hSup, h, _, _, h4, _⟩ |
    ⟨sup, hSup, h, _, _, h4, _⟩ | ⟨sup, hSup, C, hC, h3, _⟩)
  · have := hle sup hSup h; omega
  · have := hle sup hSup h; omega
  · have := hle sup hSup h; omega
  · have := hle sup hSup h; omega
  · have := hle sup hSup h; omega
  · have := hle sup hSup h; omega
  · have := hle sup hSup h; omega
  · classical
    let f0 : Face := cornerFace C 0
    have hsub : Finset.univ.filter (fun f : Face =>
        sup f ∈ Region26.zone (minEnclosingBox R hR) C) ⊆
        Finset.univ.filter (fun f : Face =>
          sup f ∈ halfspace (minEnclosingBox R hR) f0) := by
      intro f hf
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_⟩
      have hz := Region26.mem_zone_iff.mp (Finset.mem_filter.mp hf).2 0
      rw [mem_halfspace_iff, cornerFace_axis]
      have hne0 : C.sign 0 ≠ .mid := by
        have hfull : (Finset.univ.filter fun j : Fin 3 => C.sign j ≠ .mid) = Finset.univ := by
          apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          have h1 : (Finset.univ.filter fun j : Fin 3 => C.sign j ≠ .mid).card = 3 := hC
          simp [h1]
        have h0 : (0 : Fin 3) ∈ Finset.univ.filter (fun j : Fin 3 => C.sign j ≠ .mid) := by
          rw [hfull]; exact Finset.mem_univ 0
        exact (Finset.mem_filter.mp h0).2
      cases hs : C.sign 0 with
      | mid => exact absurd hs hne0
      | pos =>
        have hu : f0.isUpper = true := by rw [cornerFace_isUpper, hs]; rfl
        simp only [hu, ↓reduceIte]
        simpa [hs, Region26.coordInSign_pos] using hz
      | neg =>
        have hu : f0.isUpper = false := by rw [cornerFace_isUpper, hs]; rfl
        simp only [hu, Bool.false_eq_true, ↓reduceIte]
        simpa [hs, Region26.coordInSign_neg] using hz
    have hge : 3 ≤ supportCountIn sup (halfspace (minEnclosingBox R hR) f0) := by
      rw [← h3]
      unfold supportCountIn
      exact Finset.card_le_card fun f hf =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ f,
          (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ f,
            (Finset.mem_filter.mp hf).2⟩))).2⟩
    have := hle sup hSup f0
    omega

/-! ### Unified `O(m²)` Bound for 5 Supports in a Halfspace (Cases 1, 2, 3) -/

/-- A candidate box has 5 supports in `halfspace S_min H` iff all 4 perpendicular faces and `H`
itself are supported by blue points in `halfspace S_min H`. -/
private theorem five_in_halfspace_perp_supports {R B : Finset Point3} {hR : R.Nonempty}
    {S : AxisBox} {sup : Face → Point3} (hSup : IsSupportTuple R B hR S sup)
    {H : Face} (h5 : supportCountIn sup (halfspace (minEnclosingBox R hR) H) = 5) :
    ∀ f : Face, f ≠ H.opp → sup f ∈ halfspace (minEnclosingBox R hR) H := by
  classical
  have hminS := minEnclosingBox_le_of_isSeparatingBox (isCandidateBox_iff.mp hSup.1).1
  unfold supportCountIn at h5
  set F : Finset Face :=
    @Finset.filter Face (fun f : Face => sup f ∈ halfspace (minEnclosingBox R hR) H)
      (Classical.decPred _) Finset.univ
  have hnot : H.opp ∉ F := by
    intro hm
    have h1 := not_support_opp_in_halfspace hminS (hSup.2 H.opp).2
    rw [Face.opp_opp] at h1
    exact h1 (Finset.mem_filter.mp hm).2
  have hsub : F ⊆ Finset.univ.erase H.opp := fun f hf =>
    Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ hf), Finset.mem_univ f⟩
  have hcard : (Finset.univ.erase H.opp).card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Face.card_face]
  have heq : F = Finset.univ.erase H.opp :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact h5.ge)
  intro f hf
  have hmem : f ∈ F := by rw [heq]; exact Finset.mem_erase.mpr ⟨hf, Finset.mem_univ f⟩
  exact (Finset.mem_filter.mp hmem).2

private theorem fin3_other_cases {x y z : Fin 3} (hyx : y ≠ x) (hzx : z ≠ x) (hyz : y ≠ z)
    (w : Fin 3) : w = x ∨ w = y ∨ w = z := by
  revert x y z w hyx hzx hyz
  decide

private theorem face_eq_fLo_or_fHi {a : Fin 3} {g : Face} (hg : g.axis = a) :
    g = Face.toAxisBool.symm (a, false) ∨ g = Face.toAxisBool.symm (a, true) := by
  revert a g hg
  decide

/-- **Unified 5-in-halfspace bound**: Under `StandingHyps`, for any fixed halfspace `H`, there are
at most `2 * B.card ^ 2` candidate boxes having 5 supports in `halfspace S_min H`. -/
theorem five_in_halfspace_card_le {R B : Finset Point3} (h : StandingHyps R B) (H : Face)
    (ℬ : Finset AxisBox)
    (hℬ : ∀ S ∈ ℬ, ∃ sup, IsSupportTuple R B h.red_nonempty S sup ∧
      supportCountIn sup (halfspace (minEnclosingBox R h.red_nonempty) H) = 5) :
    ℬ.card ≤ 2 * B.card ^ 2 := by
  classical
  let a₁ : Fin 3 := if H.axis = 0 then 1 else 0
  let a₂ : Fin 3 := if H.axis = 2 then 1 else 2
  have ha₁_ne : a₁ ≠ H.axis := by
    have : H.axis = 0 ∨ H.axis = 1 ∨ H.axis = 2 := by omega
    rcases this with h0 | h0 | h0 <;> simp [a₁, h0]
  have ha₂_ne : a₂ ≠ H.axis := by
    have : H.axis = 0 ∨ H.axis = 1 ∨ H.axis = 2 := by omega
    rcases this with h0 | h0 | h0 <;> simp [a₂, h0]
  have ha₁₂_ne : a₁ ≠ a₂ := by
    have : H.axis = 0 ∨ H.axis = 1 ∨ H.axis = 2 := by omega
    rcases this with h0 | h0 | h0 <;> simp [a₁, a₂, h0]
  let extCoord (p : Point3) : ℝ := if H.isUpper then p H.axis else -p H.axis
  let fLo (a : Fin 3) : Face := Face.toAxisBool.symm (a, false)
  let fHi (a : Fin 3) : Face := Face.toAxisBool.symm (a, true)
  let key : AxisBox → Bool × Point3 × Point3 := fun S =>
    if hS : S ∈ ℬ then
      let sup := (hℬ S hS).choose
      let m1 := max (extCoord (sup (fLo a₁))) (extCoord (sup (fHi a₁)))
      let m2 := max (extCoord (sup (fLo a₂))) (extCoord (sup (fHi a₂)))
      if m2 ≤ m1 then (false, sup (fLo a₁), sup (fHi a₁))
      else (true, sup (fLo a₂), sup (fHi a₂))
    else (false, 0, 0)
  have hkey_mem : ∀ S ∈ ℬ, key S ∈ (Finset.univ : Finset Bool) ×ˢ (B ×ˢ B) := by
    intro S hS
    simp only [key, hS, ↓reduceDIte]
    have hSup := (hℬ S hS).choose_spec.1
    split_ifs <;>
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨(hSup.2 _).1, (hSup.2 _).1⟩⟩
  have hkey_inj : Set.InjOn key (ℬ : Set AxisBox) := by
    intro S₁ hS₁ S₂ hS₂ hEq
    have hspec₁ := (hℬ S₁ hS₁).choose_spec
    have hspec₂ := (hℬ S₂ hS₂).choose_spec
    set sup₁ := (hℬ S₁ hS₁).choose
    set sup₂ := (hℬ S₂ hS₂).choose
    have h5₁ := five_in_halfspace_perp_supports hspec₁.1 hspec₁.2
    have h5₂ := five_in_halfspace_perp_supports hspec₂.1 hspec₂.2
    have hBoth : ∃ (a b : Fin 3), a ≠ H.axis ∧ b ≠ H.axis ∧ a ≠ b ∧
        sup₁ (fLo a) = sup₂ (fLo a) ∧ sup₁ (fHi a) = sup₂ (fHi a) ∧
        (∀ g : Face, g.axis = b →
          extCoord (sup₁ g) ≤ max (extCoord (sup₁ (fLo a))) (extCoord (sup₁ (fHi a))) ∧
          extCoord (sup₂ g) ≤ max (extCoord (sup₂ (fLo a))) (extCoord (sup₂ (fHi a)))) := by
      simp only [key, Finset.mem_coe.mp hS₁, Finset.mem_coe.mp hS₂, ↓reduceDIte] at hEq
      change (if max (extCoord (sup₁ (fLo a₂))) (extCoord (sup₁ (fHi a₂))) ≤
          max (extCoord (sup₁ (fLo a₁))) (extCoord (sup₁ (fHi a₁)))
        then (false, sup₁ (fLo a₁), sup₁ (fHi a₁)) else (true, sup₁ (fLo a₂), sup₁ (fHi a₂))) =
        (if max (extCoord (sup₂ (fLo a₂))) (extCoord (sup₂ (fHi a₂))) ≤
          max (extCoord (sup₂ (fLo a₁))) (extCoord (sup₂ (fHi a₁)))
        then (false, sup₂ (fLo a₁), sup₂ (fHi a₁)) else (true, sup₂ (fLo a₂), sup₂ (fHi a₂))) at hEq
      split_ifs at hEq with hc1 hc2 hc2
      · simp only [Prod.mk.injEq, true_and] at hEq
        refine ⟨a₁, a₂, ha₁_ne, ha₂_ne, ha₁₂_ne, hEq.1, hEq.2, fun g hg => ?_⟩
        rcases face_eq_fLo_or_fHi hg with rfl | rfl
        · exact ⟨(le_max_left _ _).trans hc1, (le_max_left _ _).trans hc2⟩
        · exact ⟨(le_max_right _ _).trans hc1, (le_max_right _ _).trans hc2⟩
      · cases hEq
      · cases hEq
      · simp only [Prod.mk.injEq, true_and] at hEq
        have hc1' : max (extCoord (sup₁ (fLo a₁))) (extCoord (sup₁ (fHi a₁))) ≤
            max (extCoord (sup₁ (fLo a₂))) (extCoord (sup₁ (fHi a₂))) := le_of_not_ge hc1
        have hc2' : max (extCoord (sup₂ (fLo a₁))) (extCoord (sup₂ (fHi a₁))) ≤
            max (extCoord (sup₂ (fLo a₂))) (extCoord (sup₂ (fHi a₂))) := le_of_not_ge hc2
        refine ⟨a₂, a₁, ha₂_ne, ha₁_ne, ha₁₂_ne.symm, hEq.1, hEq.2, fun g hg => ?_⟩
        rcases face_eq_fLo_or_fHi hg with rfl | rfl
        · exact ⟨(le_max_left _ _).trans hc1', (le_max_left _ _).trans hc2'⟩
        · exact ⟨(le_max_right _ _).trans hc1', (le_max_right _ _).trans hc2'⟩
    obtain ⟨a, b, haH, hbH, hab, hLoEq, hHiEq, hDom⟩ := hBoth
    have hS_a_lo : S₁.lower a = S₂.lower a := by
      have h1 := (supportsFace_iff.mp (hspec₁.1.2 (fLo a)).2).1
      have h2 := (supportsFace_iff.mp (hspec₂.1.2 (fLo a)).2).1
      have hax : (fLo a).axis = a := by simp [fLo]
      have hfc₁ : S₁.faceCoord (fLo a) = S₁.lower a := by fin_cases a <;> rfl
      have hfc₂ : S₂.faceCoord (fLo a) = S₂.lower a := by fin_cases a <;> rfl
      rw [hax, hfc₁] at h1; rw [hax, hfc₂] at h2
      have hEqCoord := congr_arg (fun p : Point3 => p a) hLoEq
      linarith
    have hS_a_hi : S₁.upper a = S₂.upper a := by
      have h1 := (supportsFace_iff.mp (hspec₁.1.2 (fHi a)).2).1
      have h2 := (supportsFace_iff.mp (hspec₂.1.2 (fHi a)).2).1
      have hax : (fHi a).axis = a := by simp [fHi]
      have hfc₁ : S₁.faceCoord (fHi a) = S₁.upper a := by fin_cases a <;> rfl
      have hfc₂ : S₂.faceCoord (fHi a) = S₂.upper a := by fin_cases a <;> rfl
      rw [hax, hfc₁] at h1; rw [hax, hfc₂] at h2
      have hEqCoord := congr_arg (fun p : Point3 => p a) hHiEq
      linarith
    -- Show S₁ and S₂ also agree on axis `b` (both `lower b` and `upper b`).
    have hS_b_aux : ∀ {A C : AxisBox} {supA supC : Face → Point3},
        IsSupportTuple R B h.red_nonempty A supA → IsSupportTuple R B h.red_nonempty C supC →
        (∀ f : Face, f ≠ H.opp → supA f ∈ halfspace (minEnclosingBox R h.red_nonempty) H) →
        A.lower a = C.lower a → A.upper a = C.upper a →
        supA (fLo a) = supC (fLo a) → supA (fHi a) = supC (fHi a) →
        (∀ g : Face, g.axis = b →
          extCoord (supA g) ≤ max (extCoord (supA (fLo a))) (extCoord (supA (fHi a)))) →
        A.lower b ≤ C.lower b ∧ C.upper b ≤ A.upper b := by
      intro A C supA supC hA hC h5A haLo haHi hpLoEq hpHiEq hDomA
      have hminA := minEnclosingBox_le_of_isSeparatingBox (isCandidateBox_iff.mp hA.1).1
      have hminC := minEnclosingBox_le_of_isSeparatingBox (isCandidateBox_iff.mp hC.1).1
      have hminPos := minEnclosingBox_lower_lt_upper h
      have hH_in_C : ∀ g : Face, g.axis = b →
          C.lower H.axis < supA g H.axis ∧ supA g H.axis < C.upper H.axis := by
        intro g hg
        have hg_ne_opp : g ≠ H.opp := by
          intro heq; apply hbH; rw [← hg, heq, Face.axis_opp]
        have hgH := h5A g hg_ne_opp
        have hdom := hDomA g hg
        have haxLo : (fLo a).axis = a := by simp [fLo]
        have haxHi : (fHi a).axis = a := by simp [fHi]
        have hLoC := (supportsFace_iff.mp (hC.2 (fLo a)).2).2 H.axis (by rw [haxLo]; exact haH.symm)
        have hHiC := (supportsFace_iff.mp (hC.2 (fHi a)).2).2 H.axis (by rw [haxHi]; exact haH.symm)
        rw [← hpLoEq] at hLoC; rw [← hpHiEq] at hHiC
        have hleC := AxisBox.le_iff.mp hminC H.axis
        have hbox := (minEnclosingBox R h.red_nonempty).hle H.axis
        rw [mem_halfspace_iff] at hgH
        cases hu : H.isUpper
        · simp only [extCoord, hu, Bool.false_eq_true, ↓reduceIte] at hdom hgH
          exact ⟨by cases le_max_iff.mp hdom with | inl h1 => linarith | inr h2 => linarith,
            by linarith⟩
        · simp only [extCoord, hu, ↓reduceIte] at hdom hgH
          exact ⟨by linarith,
            by cases le_max_iff.mp hdom with | inl h1 => linarith | inr h2 => linarith⟩
      constructor
      · by_contra hlt
        push Not at hlt
        let p := supA (fLo b)
        have hpB : p ∈ B := (hA.2 (fLo b)).1
        have hpSup := (hA.2 (fLo b)).2
        have haxb : (fLo b).axis = b := by simp [fLo]
        have hpInt : p ∈ C.interior := by
          rw [AxisBox.mem_interior_iff]
          intro j
          rcases fin3_other_cases haH hbH hab j with hj | hj | hj
          · rw [hj]; exact hH_in_C (fLo b) haxb
          · rw [hj, ← haLo, ← haHi]
            exact (supportsFace_iff.mp hpSup).2 a (by rw [haxb]; exact hab)
          · rw [hj]
            have hpEq := (supportsFace_iff.mp hpSup).1
            have hfc : A.faceCoord (fLo b) = A.lower b := by fin_cases b <;> rfl
            rw [haxb, hfc] at hpEq
            have hminA_b := AxisBox.le_iff.mp hminA b
            have hminC_b := AxisBox.le_iff.mp hminC b
            rw [hpEq]
            exact ⟨hlt, by linarith [hminA_b.1, hminPos b, hminC_b.2]⟩
        exact h.blue_disjoint_minBox p hpB
          ((isSeparatingBox_iff.mp (isCandidateBox_iff.mp hC.1).1).2 p hpB hpInt)
      · by_contra hlt
        push Not at hlt
        let p := supA (fHi b)
        have hpB : p ∈ B := (hA.2 (fHi b)).1
        have hpSup := (hA.2 (fHi b)).2
        have haxb : (fHi b).axis = b := by simp [fHi]
        have hpInt : p ∈ C.interior := by
          rw [AxisBox.mem_interior_iff]
          intro j
          rcases fin3_other_cases haH hbH hab j with hj | hj | hj
          · rw [hj]; exact hH_in_C (fHi b) haxb
          · rw [hj, ← haLo, ← haHi]
            exact (supportsFace_iff.mp hpSup).2 a (by rw [haxb]; exact hab)
          · rw [hj]
            have hpEq := (supportsFace_iff.mp hpSup).1
            have hfc : A.faceCoord (fHi b) = A.upper b := by fin_cases b <;> rfl
            rw [haxb, hfc] at hpEq
            have hminA_b := AxisBox.le_iff.mp hminA b
            have hminC_b := AxisBox.le_iff.mp hminC b
            rw [hpEq]
            exact ⟨by linarith [hminC_b.1, hminPos b, hminA_b.2], hlt⟩
        exact h.blue_disjoint_minBox p hpB
          ((isSeparatingBox_iff.mp (isCandidateBox_iff.mp hC.1).1).2 p hpB hpInt)
    have h12 := hS_b_aux hspec₁.1 hspec₂.1 h5₁ hS_a_lo hS_a_hi hLoEq hHiEq
      (fun g hg => (hDom g hg).1)
    have h21 := hS_b_aux hspec₂.1 hspec₁.1 h5₂ hS_a_lo.symm hS_a_hi.symm hLoEq.symm hHiEq.symm
      (fun g hg => (hDom g hg).2)
    have hS_b_lo : S₁.lower b = S₂.lower b := le_antisymm h12.1 h21.1
    have hS_b_hi : S₁.upper b = S₂.upper b := le_antisymm h21.2 h12.2
    have hadj : ∀ g : Face, H.Perp g → S₁.faceCoord g = S₂.faceCoord g := by
      intro g hg
      have hga : g.axis = a ∨ g.axis = b := by
        rcases fin3_other_cases haH hbH hab g.axis with h0 | h1 | h2
        · exact absurd h0.symm hg
        · exact Or.inl h1
        · exact Or.inr h2
      rcases hga with hga | hgb
      · cases hu : g.isUpper <;> simp [AxisBox.faceCoord_eq_ite, hu, hga, hS_a_lo, hS_a_hi]
      · cases hu : g.isUpper <;> simp [AxisBox.faceCoord_eq_ite, hu, hgb, hS_b_lo, hS_b_hi]
    have hH_eq : S₁.faceCoord H = S₂.faceCoord H :=
      obs_prelim_1 h.blue_disjoint_minBox (minEnclosingBox_lower_lt_upper h H.axis)
        hspec₁.1.1 hspec₂.1.1 hadj
    have hHopp_eq : S₁.faceCoord H.opp = S₂.faceCoord H.opp :=
      obs_prelim_1 h.blue_disjoint_minBox (minEnclosingBox_lower_lt_upper h H.opp.axis)
        hspec₁.1.1 hspec₂.1.1 (fun g hg => hadj g (by simpa [Face.perp_iff] using hg))
    apply AxisBox.eq_of_faceCoord_eq
    intro g
    by_cases hg : H.Perp g
    · exact hadj g hg
    · have hax : H.axis = g.axis := by
        simpa [Face.perp_iff] using hg
      rcases Face.eq_or_eq_opp_of_axis_eq hax with rfl | rfl
      · exact hH_eq
      · exact hHopp_eq
  calc
    ℬ.card = (ℬ.image key).card := (Finset.card_image_of_injOn hkey_inj).symm
    _ ≤ ((Finset.univ : Finset Bool) ×ˢ (B ×ˢ B)).card := Finset.card_le_card (by
        intro x hx
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hx
        exact hkey_mem S hS)
    _ = 2 * B.card ^ 2 := by
      simp [Finset.card_product, sq]

/-- **Cases 1, 2, and 3 unified `O(m²)` upper bound**: Under `StandingHyps`, the total number of
candidate boxes having 5 supports in *any* halfspace of `S_min` is at most `12 * B.card ^ 2`.
In particular, Cases 1, 2, and 3 each have at most `12 * B.card ^ 2` candidate boxes
(establishing Cases 2–3 and the sharp `Θ(m²)` upper bound repairing Case 1). -/
theorem five_in_any_halfspace_card_le {R B : Finset Point3} (h : StandingHyps R B)
    (ℬ : Finset AxisBox)
    (hℬ : ∀ S ∈ ℬ, ∃ sup, IsSupportTuple R B h.red_nonempty S sup ∧
      ∃ H : Face, supportCountIn sup (halfspace (minEnclosingBox R h.red_nonempty) H) = 5) :
    ℬ.card ≤ 12 * B.card ^ 2 := by
  classical
  have hcov : ℬ ⊆ Finset.univ.biUnion fun H : Face =>
      ℬ.filter fun S => ∃ sup, IsSupportTuple R B h.red_nonempty S sup ∧
        supportCountIn sup (halfspace (minEnclosingBox R h.red_nonempty) H) = 5 := by
    intro S hS
    obtain ⟨sup, hSup, H, h5⟩ := hℬ S hS
    exact Finset.mem_biUnion.mpr ⟨H, Finset.mem_univ H, Finset.mem_filter.mpr ⟨hS, sup, hSup, h5⟩⟩
  calc
    ℬ.card ≤ (Finset.univ.biUnion fun H : Face =>
        ℬ.filter fun S => ∃ sup, IsSupportTuple R B h.red_nonempty S sup ∧
          supportCountIn sup (halfspace (minEnclosingBox R h.red_nonempty) H) = 5).card :=
      Finset.card_le_card hcov
    _ ≤ ∑ H : Face, (ℬ.filter fun S => ∃ sup, IsSupportTuple R B h.red_nonempty S sup ∧
        supportCountIn sup (halfspace (minEnclosingBox R h.red_nonempty) H) = 5).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _H : Face, 2 * B.card ^ 2 := Finset.sum_le_sum fun H _ =>
      five_in_halfspace_card_le h H _ fun S hS => (Finset.mem_filter.mp hS).2
    _ = 12 * B.card ^ 2 := by
      simp [Face.card_face]; ring

/-- **Case 2 (`main.tex:319-357`)**: At most `12 * B.card ^ 2` (`O(m²)`) candidate boxes. -/
theorem case_2_card_le {R B : Finset Point3} (h : StandingHyps R B)
    (ℬ : Finset AxisBox) (hℬ : ∀ S ∈ ℬ, InCase2 R B h.red_nonempty S) :
    ℬ.card ≤ 12 * B.card ^ 2 :=
  five_in_any_halfspace_card_le h ℬ fun S hS => by
    obtain ⟨sup, hSup, H, _, _, h5, _⟩ := hℬ S hS
    exact ⟨sup, hSup, H, h5⟩

/-- **Case 3 (`main.tex:359-391`)**: At most `12 * B.card ^ 2` (`O(m²)`) candidate boxes. -/
theorem case_3_card_le {R B : Finset Point3} (h : StandingHyps R B)
    (ℬ : Finset AxisBox) (hℬ : ∀ S ∈ ℬ, InCase3 R B h.red_nonempty S) :
    ℬ.card ≤ 12 * B.card ^ 2 :=
  five_in_any_halfspace_card_le h ℬ fun S hS => by
    obtain ⟨sup, hSup, H, _, _, h5, _, _⟩ := hℬ S hS
    exact ⟨sup, hSup, H, h5⟩

/-- **Sharp upper bound for Case 1 (`main.tex:297-317`)**: Although the paper claims `O(m)`
(refuted in `CasesRefutations.case_1_omega_m_squared`), Case 1 has at most `12 * B.card ^ 2`
(`Θ(m²)`) candidate boxes. -/
theorem case_1_sharp_upper_bound {R B : Finset Point3} (h : StandingHyps R B)
    (ℬ : Finset AxisBox) (hℬ : ∀ S ∈ ℬ, InCase1 R B h.red_nonempty S) :
    ℬ.card ≤ 12 * B.card ^ 2 :=
  five_in_any_halfspace_card_le h ℬ fun S hS => by
    obtain ⟨sup, hSup, H, _, _, h5, _⟩ := hℬ S hS
    exact ⟨sup, hSup, H, h5⟩

/-! ### Sound Upper Bounds for Cases 4, 6, 7, 8 -/

private theorem fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) :
    P i := by
  fin_cases i <;> assumption

/-- **Case 4 canonical orientation (`main.tex:393-408`)**: Candidate boxes with 5 supports in
`H_R`, top-right pair in edge region `TR`, and bottom support in edge region `BR` number at most
`B.card` (`O(m)`). -/
theorem case_4_canonical_card_le {R B : Finset Point3} (h : StandingHyps R B)
    (ℬ : Finset AxisBox)
    (hℬ : ∀ S ∈ ℬ, ∃ sup, IsSupportTuple R B h.red_nonempty S sup ∧
      supportCountIn sup (halfspace (minEnclosingBox R h.red_nonempty) .right) = 5 ∧
      sup .top ∈ Region26.zone (minEnclosingBox R h.red_nonempty) Region26.TR ∧
      sup .right ∈ Region26.zone (minEnclosingBox R h.red_nonempty) Region26.TR ∧
      sup .bottom ∈ Region26.zone (minEnclosingBox R h.red_nonempty) Region26.BR) :
    ℬ.card ≤ B.card := by
  classical
  let Smin := minEnclosingBox R h.red_nonempty
  have hminPos := minEnclosingBox_lower_lt_upper h
  -- Every S ∈ ℬ is uniquely determined by `(S.upper 0, S.upper 2)`, which is a 2D staircase corner
  -- of the `(x, z)` projection of `B ∩ zone(Smin, TR)`.
  let P : Finset (ℝ × ℝ) :=
    (B.filter fun p => p ∈ Region26.zone Smin Region26.TR).image fun p => (p 0, p 2)
  let key : AxisBox → ℝ × ℝ := fun S => (S.upper 0, S.upper 2)
  have hkey_stair : ∀ c ∈ ℬ.image key, IsStaircase2DCorner P c := by
    intro c hc
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨sup, hSup, _, hT, hR_tr, _⟩ := hℬ S hS
    have hminS := minEnclosingBox_le_of_isSeparatingBox (isCandidateBox_iff.mp hSup.1).1
    rw [isStaircase2DCorner_iff]
    refine ⟨⟨(sup .right 0, sup .right 2), Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨(hSup.2 .right).1, hR_tr⟩),
        (supportsFace_iff.mp (hSup.2 .right).2).1,
        ((supportsFace_iff.mp (hSup.2 .right).2).2 2 (by decide)).2⟩,
      ⟨(sup .top 0, sup .top 2), Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨(hSup.2 .top).1, hT⟩),
        ((supportsFace_iff.mp (hSup.2 .top).2).2 0 (by decide)).2,
        (supportsFace_iff.mp (hSup.2 .top).2).1⟩, ?_⟩
    intro r hrP hrDom
    obtain ⟨q, hqF, rfl⟩ := Finset.mem_image.mp hrP
    obtain ⟨hqB, hqZ⟩ := Finset.mem_filter.mp hqF
    have hqInt : q ∈ S.interior := by
      rw [AxisBox.mem_interior_iff]
      refine fin3_forall ?_ ?_ ?_
      · have hzi := Region26.mem_zone_iff.mp hqZ 0
        rw [show Region26.TR.sign 0 = .pos from rfl, Region26.coordInSign_pos] at hzi
        exact ⟨by linarith [(AxisBox.le_iff.mp hminS 0).1, hminPos 0], hrDom.1⟩
      · have hzi := Region26.mem_zone_iff.mp hqZ 1
        have hle := AxisBox.le_iff.mp hminS 1
        have hne := blue_coord_ne_minEnclosingBox h hqB 1
        rw [show Region26.TR.sign 1 = .mid from rfl, Region26.coordInSign_mid] at hzi
        exact ⟨lt_of_le_of_lt hle.1 (lt_of_le_of_ne hzi.1 hne.1.symm),
          lt_of_lt_of_le (lt_of_le_of_ne hzi.2 hne.2) hle.2⟩
      · have hzi := Region26.mem_zone_iff.mp hqZ 2
        rw [show Region26.TR.sign 2 = .pos from rfl, Region26.coordInSign_pos] at hzi
        exact ⟨by linarith [(AxisBox.le_iff.mp hminS 2).1, hminPos 2], hrDom.2⟩
    exact h.blue_disjoint_minBox q hqB
      ((isSeparatingBox_iff.mp (isCandidateBox_iff.mp hSup.1).1).2 q hqB hqInt)
  -- Injectivity of `key` on `ℬ`: `(xR, zT)` uniquely determines `zB`, then `yK`, `yF`, then `xL`.
  have hkey_inj : Set.InjOn key (ℬ : Set AxisBox) := by
    intro S₁ hS₁ S₂ hS₂ hEq
    simp only [key, Prod.mk.injEq] at hEq
    obtain ⟨hxR, hzT⟩ := hEq
    obtain ⟨sup₁, hSup₁, h5₁, _, _, hB₁⟩ := hℬ S₁ hS₁
    obtain ⟨sup₂, hSup₂, h5₂, _, _, hB₂⟩ := hℬ S₂ hS₂
    have hp5₁ := five_in_halfspace_perp_supports hSup₁ h5₁
    have hp5₂ := five_in_halfspace_perp_supports hSup₂ h5₂
    -- Step 1: zB is uniquely determined by xR (since sup .bottom ∈ BR).
    have hzB_le : ∀ {A C : AxisBox} {supA : Face → Point3},
        IsSupportTuple R B h.red_nonempty A supA → IsCandidateBox R B h.red_nonempty C →
        supA .bottom ∈ Region26.zone Smin Region26.BR → A.upper 0 = C.upper 0 →
        A.lower 2 ≤ C.lower 2 := by
      intro A C supA hA hC hBR hAx
      by_contra hlt
      push Not at hlt
      let p := supA .bottom
      have hpB := (hA.2 .bottom).1
      have hpSup := (hA.2 .bottom).2
      have hminA := minEnclosingBox_le_of_isSeparatingBox (isCandidateBox_iff.mp hA.1).1
      have hminC := minEnclosingBox_le_of_isSeparatingBox (isCandidateBox_iff.mp hC).1
      have hpInt : p ∈ C.interior := by
        rw [AxisBox.mem_interior_iff]
        refine fin3_forall ?_ ?_ ?_
        · have hzi := Region26.mem_zone_iff.mp hBR 0
          rw [show Region26.BR.sign 0 = .pos from rfl, Region26.coordInSign_pos] at hzi
          exact ⟨by linarith [(AxisBox.le_iff.mp hminC 0).1, hminPos 0],
            hAx ▸ ((supportsFace_iff.mp hpSup).2 0 (by decide)).2⟩
        · have hzi := Region26.mem_zone_iff.mp hBR 1
          have hne := blue_coord_ne_minEnclosingBox h hpB 1
          rw [show Region26.BR.sign 1 = .mid from rfl, Region26.coordInSign_mid] at hzi
          exact ⟨lt_of_le_of_lt (AxisBox.le_iff.mp hminC 1).1 (lt_of_le_of_ne hzi.1 hne.1.symm),
            lt_of_lt_of_le (lt_of_le_of_ne hzi.2 hne.2) (AxisBox.le_iff.mp hminC 1).2⟩
        · have hpEq : p 2 = A.lower 2 := (supportsFace_iff.mp hpSup).1
          rw [hpEq]
          exact ⟨hlt, by linarith [(AxisBox.le_iff.mp hminA 2).1, hminPos 2,
            (AxisBox.le_iff.mp hminC 2).2]⟩
      exact h.blue_disjoint_minBox p hpB
        ((isSeparatingBox_iff.mp (isCandidateBox_iff.mp hC).1).2 p hpB hpInt)
    have hzB : S₁.lower 2 = S₂.lower 2 :=
      le_antisymm (hzB_le hSup₁ hSup₂.1 hB₁ hxR) (hzB_le hSup₂ hSup₁.1 hB₂ hxR.symm)
    -- Step 2: yK and yF are uniquely determined by (xR, zB, zT) since sup .back, sup .front ∈ H_R.
    have hy_le : ∀ {A C : AxisBox} {supA : Face → Point3},
        IsSupportTuple R B h.red_nonempty A supA → IsCandidateBox R B h.red_nonempty C →
        supA .back ∈ halfspace Smin .right → supA .front ∈ halfspace Smin .right →
        A.upper 0 = C.upper 0 → A.lower 2 = C.lower 2 → A.upper 2 = C.upper 2 →
        A.lower 1 ≤ C.lower 1 ∧ C.upper 1 ≤ A.upper 1 := by
      intro A C supA hA hC hK hF hAx hAzB hAzT
      have hminA := minEnclosingBox_le_of_isSeparatingBox (isCandidateBox_iff.mp hA.1).1
      have hminC := minEnclosingBox_le_of_isSeparatingBox (isCandidateBox_iff.mp hC).1
      constructor
      · by_contra hlt; push Not at hlt
        let p := supA .back
        have hpB := (hA.2 .back).1; have hpSup := (hA.2 .back).2
        have hpInt : p ∈ C.interior := by
          rw [AxisBox.mem_interior_iff]
          refine fin3_forall ?_ ?_ ?_
          · have hK' : Smin.upper 0 < p 0 := by
              simpa [mem_halfspace_iff] using hK
            exact ⟨by linarith [(AxisBox.le_iff.mp hminC 0).1, hminPos 0],
              hAx ▸ ((supportsFace_iff.mp hpSup).2 0 (by decide)).2⟩
          · have hpEq : p 1 = A.lower 1 := (supportsFace_iff.mp hpSup).1
            rw [hpEq]
            exact ⟨hlt, by linarith [(AxisBox.le_iff.mp hminA 1).1, hminPos 1,
              (AxisBox.le_iff.mp hminC 1).2]⟩
          · rw [← hAzB, ← hAzT]; exact (supportsFace_iff.mp hpSup).2 2 (by decide)
        exact h.blue_disjoint_minBox p hpB
          ((isSeparatingBox_iff.mp (isCandidateBox_iff.mp hC).1).2 p hpB hpInt)
      · by_contra hlt; push Not at hlt
        let p := supA .front
        have hpB := (hA.2 .front).1; have hpSup := (hA.2 .front).2
        have hpInt : p ∈ C.interior := by
          rw [AxisBox.mem_interior_iff]
          refine fin3_forall ?_ ?_ ?_
          · have hF' : Smin.upper 0 < p 0 := by
              simpa [mem_halfspace_iff] using hF
            exact ⟨by linarith [(AxisBox.le_iff.mp hminC 0).1, hminPos 0],
              hAx ▸ ((supportsFace_iff.mp hpSup).2 0 (by decide)).2⟩
          · have hpEq : p 1 = A.upper 1 := (supportsFace_iff.mp hpSup).1
            rw [hpEq]
            exact ⟨by linarith [(AxisBox.le_iff.mp hminC 1).1, hminPos 1,
              (AxisBox.le_iff.mp hminA 1).2], hlt⟩
          · rw [← hAzB, ← hAzT]; exact (supportsFace_iff.mp hpSup).2 2 (by decide)
        exact h.blue_disjoint_minBox p hpB
          ((isSeparatingBox_iff.mp (isCandidateBox_iff.mp hC).1).2 p hpB hpInt)
    have hy12 := hy_le hSup₁ hSup₂.1 (hp5₁ .back (by decide)) (hp5₁ .front (by decide))
      hxR hzB hzT
    have hy21 := hy_le hSup₂ hSup₁.1 (hp5₂ .back (by decide)) (hp5₂ .front (by decide))
      hxR.symm hzB.symm hzT.symm
    have hyK : S₁.lower 1 = S₂.lower 1 := le_antisymm hy12.1 hy21.1
    have hyF : S₁.upper 1 = S₂.upper 1 := le_antisymm hy21.2 hy12.2
    -- Step 3: xL is uniquely determined by Observation 1.
    have hxL : S₁.lower 0 = S₂.lower 0 :=
      obs_prelim_1 h.blue_disjoint_minBox (hminPos 0) hSup₁.1 hSup₂.1 (f := .left) fun g hg => by
        cases g <;> simp_all [Face.perp_iff]
    ext i
    · fin_cases i <;> assumption
    · fin_cases i <;> assumption
  calc
    ℬ.card = (ℬ.image key).card := (Finset.card_image_of_injOn hkey_inj).symm
    _ ≤ P.card := staircase2D_corners_card_le P (ℬ.image key) hkey_stair
    _ ≤ (B.filter fun p => p ∈ Region26.zone Smin Region26.TR).card := Finset.card_image_le
    _ ≤ B.card := Finset.card_filter_le _ _

/-- **Case 6 canonical orientation (`main.tex:438-456`)**: Candidate boxes with one support in
each of the 4 corner regions of `H_R` (`p_T ∈ TRK`, `p_R ∈ TRF`, `p_K ∈ BRK`, `p_B ∈ BRF`) number
at most `B.card ^ 2` (`O(m²)`) — proved via the `(p_F, p_R)` cascade (`y_F, x_R → z_B → y_K →
z_T → x_L`), repairing the refuted intermediate claim at `main.tex:455`. -/
theorem case_6_canonical_card_le {R B : Finset Point3} (h : StandingHyps R B)
    (ℬ : Finset AxisBox)
    (hℬ : ∀ S ∈ ℬ, ∃ sup, IsSupportTuple R B h.red_nonempty S sup ∧
      sup .top ∈ Region26.zone (minEnclosingBox R h.red_nonempty) Region26.TRK ∧
      sup .right ∈ Region26.zone (minEnclosingBox R h.red_nonempty) Region26.TRF ∧
      sup .back ∈ Region26.zone (minEnclosingBox R h.red_nonempty) Region26.BRK ∧
      sup .bottom ∈ Region26.zone (minEnclosingBox R h.red_nonempty) Region26.BRF) :
    ℬ.card ≤ B.card ^ 2 := by
  classical
  let Smin := minEnclosingBox R h.red_nonempty
  have hminPos := minEnclosingBox_lower_lt_upper h
  let key : AxisBox → ℝ × ℝ := fun S => (S.upper 1, S.upper 0)
  have hkey_mem : ∀ S ∈ ℬ, key S ∈ (B.image fun p : Point3 => p 1) ×ˢ
      (B.image fun p : Point3 => p 0) := by
    intro S hS
    obtain ⟨sup, hSup, _, _, _, _⟩ := hℬ S hS
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨sup .front, (hSup.2 .front).1,
        (supportsFace_iff.mp (hSup.2 .front).2).1⟩
    · exact Finset.mem_image.mpr ⟨sup .right, (hSup.2 .right).1,
        (supportsFace_iff.mp (hSup.2 .right).2).1⟩
  -- 4-step cascade: `(yF, xR)` uniquely determines `zB` (from BRF), then `yK` (from BRK),
  -- then `zT` (from TRK), then `xL` (via Observation 1).
  have hkey_inj : Set.InjOn key (ℬ : Set AxisBox) := by
    intro S₁ hS₁ S₂ hS₂ hEq
    simp only [key, Prod.mk.injEq] at hEq
    obtain ⟨hyF, hxR⟩ := hEq
    obtain ⟨sup₁, hSup₁, hT₁, _, hK₁, hB₁⟩ := hℬ S₁ hS₁
    obtain ⟨sup₂, hSup₂, hT₂, _, hK₂, hB₂⟩ := hℬ S₂ hS₂
    have hzB_le : ∀ {A C : AxisBox} {supA : Face → Point3},
        IsSupportTuple R B h.red_nonempty A supA → IsCandidateBox R B h.red_nonempty C →
        supA .bottom ∈ Region26.zone Smin Region26.BRF →
        A.upper 1 = C.upper 1 → A.upper 0 = C.upper 0 → A.lower 2 ≤ C.lower 2 := by
      intro A C supA hA hC hBRF hAy hAx
      by_contra hlt; push Not at hlt
      let p := supA .bottom
      have hpB := (hA.2 .bottom).1; have hpSup := (hA.2 .bottom).2
      have hminA := minEnclosingBox_le_of_isSeparatingBox (isCandidateBox_iff.mp hA.1).1
      have hminC := minEnclosingBox_le_of_isSeparatingBox (isCandidateBox_iff.mp hC).1
      have hpInt : p ∈ C.interior := by
        rw [AxisBox.mem_interior_iff]
        refine fin3_forall ?_ ?_ ?_
        · have hzi := Region26.mem_zone_iff.mp hBRF 0
          rw [show Region26.BRF.sign 0 = .pos from rfl, Region26.coordInSign_pos] at hzi
          exact ⟨by linarith [(AxisBox.le_iff.mp hminC 0).1, hminPos 0],
            hAx ▸ ((supportsFace_iff.mp hpSup).2 0 (by decide)).2⟩
        · have hzi := Region26.mem_zone_iff.mp hBRF 1
          rw [show Region26.BRF.sign 1 = .pos from rfl, Region26.coordInSign_pos] at hzi
          exact ⟨by linarith [(AxisBox.le_iff.mp hminC 1).1, hminPos 1],
            hAy ▸ ((supportsFace_iff.mp hpSup).2 1 (by decide)).2⟩
        · have hpEq : p 2 = A.lower 2 := (supportsFace_iff.mp hpSup).1
          rw [hpEq]
          exact ⟨hlt, by linarith [(AxisBox.le_iff.mp hminA 2).1, hminPos 2,
            (AxisBox.le_iff.mp hminC 2).2]⟩
      exact h.blue_disjoint_minBox p hpB
        ((isSeparatingBox_iff.mp (isCandidateBox_iff.mp hC).1).2 p hpB hpInt)
    have hzB : S₁.lower 2 = S₂.lower 2 :=
      le_antisymm (hzB_le hSup₁ hSup₂.1 hB₁ hyF hxR) (hzB_le hSup₂ hSup₁.1 hB₂ hyF.symm hxR.symm)
    have hyK_le : ∀ {A C : AxisBox} {supA : Face → Point3},
        IsSupportTuple R B h.red_nonempty A supA → IsCandidateBox R B h.red_nonempty C →
        supA .back ∈ Region26.zone Smin Region26.BRK →
        A.upper 0 = C.upper 0 → A.lower 2 = C.lower 2 → A.lower 1 ≤ C.lower 1 := by
      intro A C supA hA hC hBRK hAx hAz
      by_contra hlt; push Not at hlt
      let p := supA .back
      have hpB := (hA.2 .back).1; have hpSup := (hA.2 .back).2
      have hminA := minEnclosingBox_le_of_isSeparatingBox (isCandidateBox_iff.mp hA.1).1
      have hminC := minEnclosingBox_le_of_isSeparatingBox (isCandidateBox_iff.mp hC).1
      have hpInt : p ∈ C.interior := by
        rw [AxisBox.mem_interior_iff]
        refine fin3_forall ?_ ?_ ?_
        · have hzi := Region26.mem_zone_iff.mp hBRK 0
          rw [show Region26.BRK.sign 0 = .pos from rfl, Region26.coordInSign_pos] at hzi
          exact ⟨by linarith [(AxisBox.le_iff.mp hminC 0).1, hminPos 0],
            hAx ▸ ((supportsFace_iff.mp hpSup).2 0 (by decide)).2⟩
        · have hpEq : p 1 = A.lower 1 := (supportsFace_iff.mp hpSup).1
          rw [hpEq]
          exact ⟨hlt, by linarith [(AxisBox.le_iff.mp hminA 1).1, hminPos 1,
            (AxisBox.le_iff.mp hminC 1).2]⟩
        · have hzi := Region26.mem_zone_iff.mp hBRK 2
          rw [show Region26.BRK.sign 2 = .neg from rfl, Region26.coordInSign_neg] at hzi
          exact ⟨hAz ▸ ((supportsFace_iff.mp hpSup).2 2 (by decide)).1,
            by linarith [hminPos 2, (AxisBox.le_iff.mp hminC 2).2]⟩
      exact h.blue_disjoint_minBox p hpB
        ((isSeparatingBox_iff.mp (isCandidateBox_iff.mp hC).1).2 p hpB hpInt)
    have hyK : S₁.lower 1 = S₂.lower 1 :=
      le_antisymm (hyK_le hSup₁ hSup₂.1 hK₁ hxR hzB) (hyK_le hSup₂ hSup₁.1 hK₂ hxR.symm hzB.symm)
    have hzT_le : ∀ {A C : AxisBox} {supA : Face → Point3},
        IsSupportTuple R B h.red_nonempty A supA → IsCandidateBox R B h.red_nonempty C →
        supA .top ∈ Region26.zone Smin Region26.TRK →
        A.upper 0 = C.upper 0 → A.lower 1 = C.lower 1 → C.upper 2 ≤ A.upper 2 := by
      intro A C supA hA hC hTRK hAx hAy
      by_contra hlt; push Not at hlt
      let p := supA .top
      have hpB := (hA.2 .top).1; have hpSup := (hA.2 .top).2
      have hminA := minEnclosingBox_le_of_isSeparatingBox (isCandidateBox_iff.mp hA.1).1
      have hminC := minEnclosingBox_le_of_isSeparatingBox (isCandidateBox_iff.mp hC).1
      have hpInt : p ∈ C.interior := by
        rw [AxisBox.mem_interior_iff]
        refine fin3_forall ?_ ?_ ?_
        · have hzi := Region26.mem_zone_iff.mp hTRK 0
          rw [show Region26.TRK.sign 0 = .pos from rfl, Region26.coordInSign_pos] at hzi
          exact ⟨by linarith [(AxisBox.le_iff.mp hminC 0).1, hminPos 0],
            hAx ▸ ((supportsFace_iff.mp hpSup).2 0 (by decide)).2⟩
        · have hzi := Region26.mem_zone_iff.mp hTRK 1
          rw [show Region26.TRK.sign 1 = .neg from rfl, Region26.coordInSign_neg] at hzi
          exact ⟨hAy ▸ ((supportsFace_iff.mp hpSup).2 1 (by decide)).1,
            by linarith [hminPos 1, (AxisBox.le_iff.mp hminC 1).2]⟩
        · have hpEq : p 2 = A.upper 2 := (supportsFace_iff.mp hpSup).1
          rw [hpEq]
          exact ⟨by linarith [(AxisBox.le_iff.mp hminC 2).1, hminPos 2,
            (AxisBox.le_iff.mp hminA 2).2], hlt⟩
      exact h.blue_disjoint_minBox p hpB
        ((isSeparatingBox_iff.mp (isCandidateBox_iff.mp hC).1).2 p hpB hpInt)
    have hzT : S₁.upper 2 = S₂.upper 2 :=
      le_antisymm (hzT_le hSup₂ hSup₁.1 hT₂ hxR.symm hyK.symm) (hzT_le hSup₁ hSup₂.1 hT₁ hxR hyK)
    have hxL : S₁.lower 0 = S₂.lower 0 :=
      obs_prelim_1 h.blue_disjoint_minBox (hminPos 0) hSup₁.1 hSup₂.1 (f := .left) fun g hg => by
        cases g <;> simp_all [Face.perp_iff]
    ext i
    · fin_cases i <;> assumption
    · fin_cases i <;> assumption
  calc
    ℬ.card = (ℬ.image key).card := (Finset.card_image_of_injOn hkey_inj).symm
    _ ≤ ((B.image fun p : Point3 => p 1) ×ˢ (B.image fun p : Point3 => p 0)).card :=
      Finset.card_le_card fun x hx => by
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hx
        exact hkey_mem S hS
    _ = (B.image fun p : Point3 => p 1).card * (B.image fun p : Point3 => p 0).card :=
      Finset.card_product _ _
    _ ≤ B.card * B.card := Nat.mul_le_mul Finset.card_image_le Finset.card_image_le
    _ = B.card ^ 2 := (sq B.card).symm

/-- **Case 7 canonical upper bound (`main.tex:458-477`)**: Candidate boxes with top-back pair from
`TRK` and bottom-right pair from `BRF` number at most `4 * B.card ^ 3` (`O(m³)`). -/
theorem case_7_canonical_card_le {R B : Finset Point3} (h : StandingHyps R B)
    (ℬ : Finset AxisBox)
    (hℬ : ∀ S ∈ ℬ, ∃ sup, IsSupportTuple R B h.red_nonempty S sup ∧
      sup .top ∈ Region26.zone (minEnclosingBox R h.red_nonempty) Region26.TRK ∧
      sup .back ∈ Region26.zone (minEnclosingBox R h.red_nonempty) Region26.TRK ∧
      sup .bottom ∈ Region26.zone (minEnclosingBox R h.red_nonempty) Region26.BRF ∧
      sup .right ∈ Region26.zone (minEnclosingBox R h.red_nonempty) Region26.BRF) :
    ℬ.card ≤ 4 * B.card ^ 3 := by
  classical
  let kTK : AxisBox → ℝ × ℝ := fun S => (S.upper 2, S.lower 1)
  let kBR : AxisBox → ℝ × ℝ := fun S => (S.lower 2, S.upper 0)
  let kL : AxisBox → ℝ := fun S => S.lower 0
  let key : AxisBox → (ℝ × ℝ) × (ℝ × ℝ) × ℝ := fun S => (kTK S, kBR S, kL S)
  have hTK_le : (ℬ.image kTK).card ≤ 2 * B.card :=
    obs_prelim_4_pairs (C := Region26.TRK) (by decide)
      (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide) (ℬ.image kTK) fun t ht => by
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨sup, hSup, hT, hK, _, _⟩ := hℬ S hS
      refine ⟨S, hSup.1, ⟨sup .top, (hSup.2 .top).1, hT, (hSup.2 .top).2⟩,
        ⟨sup .back, (hSup.2 .back).1, hK, (hSup.2 .back).2⟩, rfl⟩
  have hBR_le : (ℬ.image kBR).card ≤ 2 * B.card :=
    obs_prelim_4_pairs (C := Region26.BRF) (by decide)
      (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) (ℬ.image kBR) fun t ht => by
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨sup, hSup, _, _, hB, hR_s⟩ := hℬ S hS
      refine ⟨S, hSup.1, ⟨sup .bottom, (hSup.2 .bottom).1, hB, (hSup.2 .bottom).2⟩,
        ⟨sup .right, (hSup.2 .right).1, hR_s, (hSup.2 .right).2⟩, rfl⟩
  have hL_le : (ℬ.image kL).card ≤ B.card := by
    have hsub : ℬ.image kL ⊆ B.image fun p : Point3 => p 0 := by
      intro x hx
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨sup, hSup, _, _, _, _⟩ := hℬ S hS
      exact Finset.mem_image.mpr
        ⟨sup .left, (hSup.2 .left).1, (supportsFace_iff.mp (hSup.2 .left).2).1⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hkey_inj : Set.InjOn key (ℬ : Set AxisBox) := by
    intro S₁ hS₁ S₂ hS₂ hEq
    simp only [key, kTK, kBR, kL, Prod.mk.injEq] at hEq
    obtain ⟨⟨hzT, hyK⟩, ⟨hzB, hxR⟩, hxL⟩ := hEq
    obtain ⟨_, hSup₁, _, _, _, _⟩ := hℬ S₁ hS₁
    obtain ⟨_, hSup₂, _, _, _, _⟩ := hℬ S₂ hS₂
    have hyF : S₁.upper 1 = S₂.upper 1 :=
      obs_prelim_1 h.blue_disjoint_minBox (minEnclosingBox_lower_lt_upper h 1)
        hSup₁.1 hSup₂.1 (f := .front) fun g hg => by
        cases g <;> simp_all [Face.perp_iff]
    ext i
    · fin_cases i <;> assumption
    · fin_cases i <;> assumption
  have hsub : ℬ.image key ⊆ (ℬ.image kTK) ×ˢ ((ℬ.image kBR) ×ˢ (ℬ.image kL)) := by
    intro x hx
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hS,
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hS, Finset.mem_image_of_mem _ hS⟩⟩
  calc
    ℬ.card = (ℬ.image key).card := (Finset.card_image_of_injOn hkey_inj).symm
    _ ≤ ((ℬ.image kTK) ×ˢ ((ℬ.image kBR) ×ˢ (ℬ.image kL))).card := Finset.card_le_card hsub
    _ = (ℬ.image kTK).card * ((ℬ.image kBR).card * (ℬ.image kL).card) := by
      simp [Finset.card_product]
    _ ≤ (2 * B.card) * ((2 * B.card) * B.card) :=
      Nat.mul_le_mul hTK_le (Nat.mul_le_mul hBR_le hL_le)
    _ = 4 * B.card ^ 3 := by ring

private theorem isCorner_opp {C : Region26} (hC : C.isCorner) : C.opp.isCorner := by
  revert C hC; decide

private theorem cornerFace_inHalfspace {D : Region26} (hD : D.isCorner) (i : Fin 3) :
    D.inHalfspace (cornerFace D i) := by
  revert D hD i; decide

private theorem corner_and_opp_cover_faces {C : Region26} (hC : C.isCorner) (f : Face) :
    (∃ i : Fin 3, f = cornerFace C i) ∨ (∃ i : Fin 3, f = cornerFace C.opp i) := by
  revert C hC f; decide

/-- **Case 8 (`main.tex:479-496`)**: Under `StandingHyps`, there are at most `32 * B.card ^ 2`
(`O(m²)`) candidate boxes in Case 8 (immediate from Observation 4 on opposite corner pairs). -/
theorem case_8_card_le {R B : Finset Point3} (h : StandingHyps R B)
    (ℬ : Finset AxisBox) (hℬ : ∀ S ∈ ℬ, InCase8 R B h.red_nonempty S) :
    ℬ.card ≤ 32 * B.card ^ 2 := by
  classical
  let corners := Finset.univ.filter Region26.isCorner
  have hpair_le : ∀ C ∈ corners,
      (ℬ.filter fun S => ∃ sup, IsSupportTuple R B h.red_nonempty S sup ∧
        supportCountIn sup (Region26.zone (minEnclosingBox R h.red_nonempty) C) = 3 ∧
        supportCountIn sup (Region26.zone (minEnclosingBox R h.red_nonempty) C.opp) = 3).card ≤
      4 * B.card ^ 2 := by
    intro C hCmem
    have hC : C.isCorner := (Finset.mem_filter.mp hCmem).2
    have hCopp : C.opp.isCorner := isCorner_opp hC
    let ℬC := ℬ.filter fun S => ∃ sup, IsSupportTuple R B h.red_nonempty S sup ∧
      supportCountIn sup (Region26.zone (minEnclosingBox R h.red_nonempty) C) = 3 ∧
      supportCountIn sup (Region26.zone (minEnclosingBox R h.red_nonempty) C.opp) = 3
    let kC : AxisBox → ℝ × ℝ × ℝ := fun S =>
      (S.faceCoord (cornerFace C 0), S.faceCoord (cornerFace C 1), S.faceCoord (cornerFace C 2))
    let kO : AxisBox → ℝ × ℝ × ℝ := fun S =>
      (S.faceCoord (cornerFace C.opp 0), S.faceCoord (cornerFace C.opp 1),
       S.faceCoord (cornerFace C.opp 2))
    let key : AxisBox → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) := fun S => (kC S, kO S)
    have htriple_of_3 : ∀ {S : AxisBox} {sup : Face → Point3} {D : Region26},
        D.isCorner → IsSupportTuple R B h.red_nonempty S sup →
        supportCountIn sup (Region26.zone (minEnclosingBox R h.red_nonempty) D) = 3 →
        HasCornerTriple R B h.red_nonempty D S := by
      intro S sup D hD hSup h3
      have hminS := minEnclosingBox_le_of_isSeparatingBox (isCandidateBox_iff.mp hSup.1).1
      unfold supportCountIn at h3
      set F : Finset Face :=
        @Finset.filter Face (fun f : Face =>
          sup f ∈ Region26.zone (minEnclosingBox R h.red_nonempty) D)
          (Classical.decPred _) Finset.univ
      let G := Finset.univ.filter fun f : Face => D.inHalfspace f
      have hFG : F ⊆ G := fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ f,
        inHalfspace_of_support_in_zone hminS (Finset.mem_filter.mp hf).2 (hSup.2 f).2
          (blue_coord_ne_minEnclosingBox h (hSup.2 f).1 f.axis)⟩
      have heq : F = G := Finset.eq_of_subset_of_card_le hFG
        (by rw [card_inHalfspace_of_isCorner hD]; exact h3.ge)
      rw [hasCornerTriple_iff]
      refine ⟨hSup.1, fun i => ?_⟩
      have hinG : cornerFace D i ∈ G :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, cornerFace_inHalfspace hD i⟩
      have hinF : cornerFace D i ∈ F := heq ▸ hinG
      exact ⟨sup (cornerFace D i), (hSup.2 _).1, (Finset.mem_filter.mp hinF).2, (hSup.2 _).2⟩
    have hC_le : (ℬC.image kC).card ≤ 2 * B.card :=
      obs_prelim_4 hC (ℬC.image kC) fun t ht => by
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨sup, hSup, h3C, _⟩ := (Finset.mem_filter.mp hS).2
        exact ⟨S, htriple_of_3 hC hSup h3C, rfl⟩
    have hO_le : (ℬC.image kO).card ≤ 2 * B.card :=
      obs_prelim_4 hCopp (ℬC.image kO) fun t ht => by
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨sup, hSup, _, h3O⟩ := (Finset.mem_filter.mp hS).2
        exact ⟨S, htriple_of_3 hCopp hSup h3O, rfl⟩
    have hkey_inj : Set.InjOn key (ℬC : Set AxisBox) := by
      intro S₁ _ S₂ _ hEq
      simp only [key, kC, kO, Prod.mk.injEq] at hEq
      obtain ⟨⟨hc0, hc1, hc2⟩, ⟨ho0, ho1, ho2⟩⟩ := hEq
      apply AxisBox.eq_of_faceCoord_eq
      intro f
      rcases corner_and_opp_cover_faces hC f with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · fin_cases i <;> assumption
      · fin_cases i <;> assumption
    have hsub : ℬC.image key ⊆ (ℬC.image kC) ×ˢ (ℬC.image kO) := by
      intro x hx
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hS, Finset.mem_image_of_mem _ hS⟩
    calc
      ℬC.card = (ℬC.image key).card := (Finset.card_image_of_injOn hkey_inj).symm
      _ ≤ ((ℬC.image kC) ×ˢ (ℬC.image kO)).card := Finset.card_le_card hsub
      _ = (ℬC.image kC).card * (ℬC.image kO).card := Finset.card_product _ _
      _ ≤ (2 * B.card) * (2 * B.card) := Nat.mul_le_mul hC_le hO_le
      _ = 4 * B.card ^ 2 := by ring
  have hcov : ℬ ⊆ corners.biUnion fun C =>
      ℬ.filter fun S => ∃ sup, IsSupportTuple R B h.red_nonempty S sup ∧
        supportCountIn sup (Region26.zone (minEnclosingBox R h.red_nonempty) C) = 3 ∧
        supportCountIn sup (Region26.zone (minEnclosingBox R h.red_nonempty) C.opp) = 3 := by
    intro S hS
    obtain ⟨sup, hSup, C, hC, h3C, h3O⟩ := hℬ S hS
    exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC⟩,
      Finset.mem_filter.mpr ⟨hS, sup, hSup, h3C, h3O⟩⟩
  calc
    ℬ.card ≤ (corners.biUnion fun C => _).card := Finset.card_le_card hcov
    _ ≤ ∑ C ∈ corners, _ := Finset.card_biUnion_le
    _ ≤ ∑ _C ∈ corners, 4 * B.card ^ 2 := Finset.sum_le_sum hpair_le
    _ = 32 * B.card ^ 2 := by
      rw [Finset.sum_const, smul_eq_mul]
      have h8 : corners.card = 8 := card_cornerRegions
      rw [h8]; ring

end Papers.arxiv_2012_12846
