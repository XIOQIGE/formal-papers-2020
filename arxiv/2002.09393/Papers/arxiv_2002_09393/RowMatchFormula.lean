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

public import Papers.arxiv_2002_09393.Logic
public import Papers.arxiv_2002_09393.UnbCountBetweenFormula
public import Papers.arxiv_2002_09393.VectorSequences

/-!
# `MSO+langU` Formulas for Position-Set Row Matching (`RowMatchSem`)

This module constructs explicit `MSO+langU` formulas (elements of `MSOPlusLFormula Bool`) realizing
every component of `RowMatchSem` from `VectorSequences`:
* `consecInFormula`, `subsetFormula`, `afterInSetDefFormula`, `restrictToFramesDefFormula`,
* `asympEqSetFormula`, `isSelectorInFramesFormula`, `isFirstInFrameFormula`,
  `isLastInFrameFormula`, `nextInFrameFormula`, and
* `rowMatchFormula`, whose semantics over `langU` is identically `RowMatchSem`.

## Main definitions

* `Papers.arxiv_2002_09393.consecInFormula`: `MSO+langU` formula for `ConsecIn`.
* `Papers.arxiv_2002_09393.asympEqSetFormula`: `MSO+langU` formula for `AsympEqSetSem`.
* `Papers.arxiv_2002_09393.rowMatchFormula`: `MSO+langU` formula for `RowMatchSem`.

## Main results

* `Papers.arxiv_2002_09393.realize_rowMatchFormula`: exact semantic equivalence between
  `rowMatchFormula` and `RowMatchSem`.
* `Papers.arxiv_2002_09393.freeFOVars_rowMatchFormula`,
  `Papers.arxiv_2002_09393.freeSOVars_rowMatchFormula`: exact free-variable bounds.
-/

public section

namespace Papers.arxiv_2002_09393

/-! ### Elementary MSO building blocks -/

/-- `MSO+langU` formula expressing `ConsecIn (V M) (v x) (v y)` using scratch FO variable `tmp`. -/
def consecInFormula (M x y tmp : ℕ) : MSOPlusLFormula Bool :=
  .bigAnd [.mem x M, .mem y M, .lt x y,
    .all tmp (.imp (.and (.lt x tmp) (.lt tmp y)) (.not (.mem tmp M)))]

/-- Free FO variables of `consecInFormula`. -/
theorem freeFOVars_consecInFormula (M x y tmp : ℕ) :
    (consecInFormula M x y tmp).freeFOVars ⊆ {x, y} := by
  refine freeFOVars_bigAnd_subset fun ψ hψ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl | rfl | rfl
  · intro a ha; simp at ha; simp [ha]
  · intro a ha; simp at ha; simp [ha]
  · intro a ha; simp at ha; simp [ha]
  · intro a ha
    simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
      MSOPlusLFormula.freeFOVars_and, MSOPlusLFormula.freeFOVars_lt,
      MSOPlusLFormula.freeFOVars_not, MSOPlusLFormula.freeFOVars_mem,
      Finset.mem_erase, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with ⟨hne, ((rfl | rfl) | (rfl | rfl)) | rfl⟩ <;> first | exact absurd rfl hne | simp

/-- Free SO variables of `consecInFormula`. -/
theorem freeSOVars_consecInFormula (M x y tmp : ℕ) :
    (consecInFormula M x y tmp).freeSOVars ⊆ {M} := by
  refine freeSOVars_bigAnd_subset fun ψ hψ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl | rfl | rfl <;> intro W hW <;> simp at hW <;> simp [hW]

/-- Semantics of `consecInFormula`. -/
theorem realize_consecInFormula {M x y tmp : ℕ} (hx : x ≠ tmp) (hy : y ≠ tmp)
    (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (consecInFormula M x y tmp).Realize langU v V ↔ ConsecIn (V M) (v x) (v y) := by
  rw [consecIn_iff]
  simp only [consecInFormula, MSOPlusLFormula.realize_bigAnd, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, MSOPlusLFormula.realize_mem, MSOPlusLFormula.realize_lt,
    MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_imp, MSOPlusLFormula.realize_and,
    MSOPlusLFormula.realize_not, Function.update_self, Function.update_of_ne hx,
    Function.update_of_ne hy, and_imp]

/-- `MSO+langU` formula expressing `V A ⊆ V B`. -/
def subsetFormula (A B x : ℕ) : MSOPlusLFormula Bool :=
  .all x (.imp (.mem x A) (.mem x B))

/-- Free FO variables of `subsetFormula`. -/
theorem freeFOVars_subsetFormula (A B x : ℕ) :
    (subsetFormula A B x).freeFOVars = ∅ := by
  ext a; simp [subsetFormula]

/-- Free SO variables of `subsetFormula`. -/
theorem freeSOVars_subsetFormula (A B x : ℕ) :
    (subsetFormula A B x).freeSOVars ⊆ {A, B} := by
  intro W hW
  simpa [subsetFormula] using hW

/-- Semantics of `subsetFormula`. -/
theorem realize_subsetFormula (A B x : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (subsetFormula A B x).Realize langU v V ↔ V A ⊆ V B := by
  simp only [subsetFormula, MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_imp,
    MSOPlusLFormula.realize_mem, Function.update_self]
  rfl

/-- `MSO+langU` formula expressing `V Aft = afterInSet (V E) (V M) (V A)`. -/
def afterInSetDefFormula (Aft E M A baseFO : ℕ) : MSOPlusLFormula Bool :=
  let z := baseFO
  let x := baseFO + 1
  let w := baseFO + 2
  .all z (.iff (.mem z Aft)
    (.and (.mem z E)
      (.ex x (.bigAnd [.mem x A, .lt x z,
        .all w (.imp (.and (.mem w M) (.lt x w)) (.lt z w))]))))

/-- Free FO variables of `afterInSetDefFormula`. -/
theorem freeFOVars_afterInSetDefFormula (Aft E M A baseFO : ℕ) :
    (afterInSetDefFormula Aft E M A baseFO).freeFOVars = ∅ := by
  ext a
  simp only [afterInSetDefFormula, MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_iff,
    MSOPlusLFormula.freeFOVars_mem, MSOPlusLFormula.freeFOVars_and, MSOPlusLFormula.freeFOVars_ex,
    Finset.mem_erase, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, iff_false]
  rintro ⟨hnez, rfl | rfl | ⟨hnex, hbig⟩⟩
  · exact hnez rfl
  · exact hnez rfl
  · have := freeFOVars_bigAnd_subset (s := {baseFO, baseFO + 1}) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · intro b hb
        simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at hb; simp [hb]
      · intro b hb
        simp only [MSOPlusLFormula.freeFOVars_lt, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl <;> simp
      · intro b hb
        simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
          MSOPlusLFormula.freeFOVars_and, MSOPlusLFormula.freeFOVars_mem,
          MSOPlusLFormula.freeFOVars_lt, Finset.mem_erase, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton] at hb ⊢
        rcases hb with ⟨hnew, (rfl | (rfl | rfl)) | (rfl | rfl)⟩ <;>
          first | exact absurd rfl hnew | simp) hbig
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact hnez rfl
    · exact hnex rfl

/-- Free SO variables of `afterInSetDefFormula`. -/
theorem freeSOVars_afterInSetDefFormula (Aft E M A baseFO : ℕ) :
    (afterInSetDefFormula Aft E M A baseFO).freeSOVars ⊆ {Aft, E, M, A} := by
  intro W hW
  simp only [afterInSetDefFormula, MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_iff,
    MSOPlusLFormula.freeSOVars_mem, MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_ex,
    Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hW ⊢
  rcases hW with rfl | rfl | hbig
  · left; rfl
  · right; left; rfl
  · have := freeSOVars_bigAnd_subset (s := {M, A}) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · intro U hU; simp at hU; simp [hU]
      · intro U hU; simp at hU
      · intro U hU; simp at hU; simp [hU]) hbig
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> simp

/-- Semantics of `afterInSetDefFormula`. -/
theorem realize_afterInSetDefFormula (Aft E M A baseFO : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (afterInSetDefFormula Aft E M A baseFO).Realize langU v V ↔
      V Aft = afterInSet (V E) (V M) (V A) := by
  simp only [afterInSetDefFormula, MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_iff,
    MSOPlusLFormula.realize_mem, MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_ex,
    MSOPlusLFormula.realize_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, MSOPlusLFormula.realize_lt, MSOPlusLFormula.realize_imp,
    Function.update_self,
    Function.update_of_ne (by omega : baseFO ≠ baseFO + 1),
    Function.update_of_ne (by omega : baseFO ≠ baseFO + 2),
    Function.update_of_ne (by omega : baseFO + 1 ≠ baseFO + 2), and_imp]
  constructor
  · intro h; ext z; exact (h z).trans (by simp [mem_afterInSet_iff])
  · intro heq z; rw [heq]; simp [mem_afterInSet_iff]

/-- `MSO+langU` formula expressing `V Res = restrictToFrames (V F) (V F') (V S)`. -/
def restrictToFramesDefFormula (Res F F' S baseFO : ℕ) : MSOPlusLFormula Bool :=
  let z := baseFO
  let f₁ := baseFO + 1
  let f₂ := baseFO + 2
  let tmp := baseFO + 3
  .all z (.iff (.mem z Res)
    (.and (.mem z S)
      (.ex f₁ (.ex f₂ (.bigAnd
        [consecInFormula F f₁ f₂ tmp, .mem f₁ F', .le f₁ z, .lt z f₂])))))

/-- Free FO variables of `restrictToFramesDefFormula`. -/
theorem freeFOVars_restrictToFramesDefFormula (Res F F' S baseFO : ℕ) :
    (restrictToFramesDefFormula Res F F' S baseFO).freeFOVars = ∅ := by
  ext a
  simp only [restrictToFramesDefFormula, MSOPlusLFormula.freeFOVars_all,
    MSOPlusLFormula.freeFOVars_iff, MSOPlusLFormula.freeFOVars_mem,
    MSOPlusLFormula.freeFOVars_and, MSOPlusLFormula.freeFOVars_ex,
    Finset.mem_erase, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, iff_false]
  rintro ⟨hnez, rfl | rfl | ⟨hne1, hne2, hbig⟩⟩
  · exact hnez rfl
  · exact hnez rfl
  · have := freeFOVars_bigAnd_subset (s := {baseFO, baseFO + 1, baseFO + 2}) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl
      · intro b hb
        have := freeFOVars_consecInFormula F (baseFO + 1) (baseFO + 2) (baseFO + 3) hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl <;> simp
      · intro b hb
        simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at hb; simp [hb]
      · intro b hb
        simp only [MSOPlusLFormula.freeFOVars_le, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl <;> simp
      · intro b hb
        simp only [MSOPlusLFormula.freeFOVars_lt, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl <;> simp) hbig
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    · exact hnez rfl
    · exact hne1 rfl
    · exact hne2 rfl

/-- Free SO variables of `restrictToFramesDefFormula`. -/
theorem freeSOVars_restrictToFramesDefFormula (Res F F' S baseFO : ℕ) :
    (restrictToFramesDefFormula Res F F' S baseFO).freeSOVars ⊆ {Res, F, F', S} := by
  intro W hW
  simp only [restrictToFramesDefFormula, MSOPlusLFormula.freeSOVars_all,
    MSOPlusLFormula.freeSOVars_iff, MSOPlusLFormula.freeSOVars_mem,
    MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_ex,
    Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hW ⊢
  rcases hW with rfl | rfl | hbig
  · left; rfl
  · right; right; right; rfl
  · have := freeSOVars_bigAnd_subset (s := {F, F'}) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl
      · intro U hU
        have := freeSOVars_consecInFormula F (baseFO + 1) (baseFO + 2) (baseFO + 3) hU
        simp only [Finset.mem_singleton] at this
        simp [this]
      · intro U hU; simp at hU; simp [hU]
      · intro U hU; simp at hU
      · intro U hU; simp at hU) hbig
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> simp

/-- Semantics of `restrictToFramesDefFormula`. -/
theorem realize_restrictToFramesDefFormula (Res F F' S baseFO : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (restrictToFramesDefFormula Res F F' S baseFO).Realize langU v V ↔
      V Res = restrictToFrames (V F) (V F') (V S) := by
  simp only [restrictToFramesDefFormula, MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_iff,
    MSOPlusLFormula.realize_mem, MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_ex,
    MSOPlusLFormula.realize_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, MSOPlusLFormula.realize_le, MSOPlusLFormula.realize_lt,
    realize_consecInFormula (by omega : baseFO + 1 ≠ baseFO + 3)
      (by omega : baseFO + 2 ≠ baseFO + 3),
    Function.update_self,
    Function.update_of_ne (by omega : baseFO ≠ baseFO + 1),
    Function.update_of_ne (by omega : baseFO ≠ baseFO + 2),
    Function.update_of_ne (by omega : baseFO + 1 ≠ baseFO + 2)]
  constructor
  · intro h; ext z; exact (h z).trans (by simp [mem_restrictToFrames_iff])
  · intro heq z; rw [heq]; simp [mem_restrictToFrames_iff]

/-! ### `AsympEqSetSem`, selector, endpoint, and next-cell formulas -/

/-- `MSO+langU` formula expressing `AsympEqSetSem (V F) (V MU) (V EU) (V S) (V MD) (V ED) (V S')`,
allocating fresh SO variables starting at `baseSO`. -/
def asympEqSetFormula (F MU EU S MD ED S' baseSO : ℕ) : MSOPlusLFormula Bool :=
  let vF' := baseSO
  let vResU := baseSO + 1
  let vResD := baseSO + 2
  let vAftU := baseSO + 3
  let vAftD := baseSO + 4
  .allSet vF' (.imp (.and (subsetFormula vF' F 0) (isInfiniteFormula vF'))
    (.exSet vResU (.exSet vResD (.exSet vAftU (.exSet vAftD (.bigAnd [
      restrictToFramesDefFormula vResU F vF' S 0,
      restrictToFramesDefFormula vResD F vF' S' 0,
      afterInSetDefFormula vAftU EU MU vResU 0,
      afterInSetDefFormula vAftD ED MD vResD 0,
      .iff (unbCountBetweenFormula vAftU MU) (unbCountBetweenFormula vAftD MD)]))))))

/-- Free FO variables of `asympEqSetFormula`. -/
theorem freeFOVars_asympEqSetFormula (F MU EU S MD ED S' baseSO : ℕ) :
    (asympEqSetFormula F MU EU S MD ED S' baseSO).freeFOVars = ∅ := by
  ext a
  simp only [asympEqSetFormula, MSOPlusLFormula.freeFOVars_allSet, MSOPlusLFormula.freeFOVars_imp,
    MSOPlusLFormula.freeFOVars_and, MSOPlusLFormula.freeFOVars_exSet, freeFOVars_subsetFormula,
    freeFOVars_isInfiniteFormula, Finset.empty_union, Finset.notMem_empty, iff_false]
  intro ha
  have := freeFOVars_bigAnd_subset (s := ∅) (fun ψ hψ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl | rfl | rfl
    · simp [freeFOVars_restrictToFramesDefFormula]
    · simp [freeFOVars_restrictToFramesDefFormula]
    · simp [freeFOVars_afterInSetDefFormula]
    · simp [freeFOVars_afterInSetDefFormula]
    · simp [freeFOVars_unbCountBetweenFormula]) ha
  exact Finset.notMem_empty a this

/-- Free SO variables of `asympEqSetFormula`. -/
theorem freeSOVars_asympEqSetFormula (F MU EU S MD ED S' baseSO : ℕ) :
    (asympEqSetFormula F MU EU S MD ED S' baseSO).freeSOVars ⊆ {F, MU, EU, S, MD, ED, S'} := by
  intro W hW
  simp only [asympEqSetFormula, MSOPlusLFormula.freeSOVars_allSet, MSOPlusLFormula.freeSOVars_imp,
    MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_exSet,
    Finset.mem_erase, Finset.mem_union] at hW
  rcases hW with ⟨hne0, (hsub | hinf) | ⟨hne1, hne2, hne3, hne4, hbig⟩⟩
  · have := freeSOVars_subsetFormula baseSO F 0 hsub
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact absurd rfl hne0
    · simp
  · have := Finset.mem_singleton.1 (freeSOVars_isInfiniteFormula baseSO hinf)
    exact absurd this hne0
  · have hsub := freeSOVars_bigAnd_subset
      (s := {baseSO, baseSO + 1, baseSO + 2, baseSO + 3, baseSO + 4, F, MU, EU, S, MD, ED, S'})
      (fun ψ hψ ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
        rcases hψ with rfl | rfl | rfl | rfl | rfl
        · intro U hU
          have := freeSOVars_restrictToFramesDefFormula _ F baseSO S 0 hU
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl <;> simp
        · intro U hU
          have := freeSOVars_restrictToFramesDefFormula _ F baseSO S' 0 hU
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl <;> simp
        · intro U hU
          have := freeSOVars_afterInSetDefFormula _ EU MU _ 0 hU
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl <;> simp
        · intro U hU
          have := freeSOVars_afterInSetDefFormula _ ED MD _ 0 hU
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl <;> simp
        · intro U hU
          simp only [MSOPlusLFormula.freeSOVars_iff, Finset.mem_union] at hU
          rcases hU with h1 | h2
          · have := freeSOVars_unbCountBetweenFormula _ MU h1
            simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl <;> simp
          · have := freeSOVars_unbCountBetweenFormula _ MD h2
            simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl <;> simp) hbig
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsub ⊢
    rcases hsub with rfl | rfl | rfl | rfl | rfl | hrest
    · exact absurd rfl hne0
    · exact absurd rfl hne1
    · exact absurd rfl hne2
    · exact absurd rfl hne3
    · exact absurd rfl hne4
    · exact hrest

/-- Semantics of `asympEqSetFormula` when `baseSO` is strictly larger than all 7 parameter
variables. -/
theorem realize_asympEqSetFormula {F MU EU S MD ED S' baseSO : ℕ}
    (hF : F < baseSO) (hMU : MU < baseSO) (hEU : EU < baseSO) (hS : S < baseSO)
    (hMD : MD < baseSO) (hED : ED < baseSO) (hS' : S' < baseSO)
    (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (asympEqSetFormula F MU EU S MD ED S' baseSO).Realize langU v V ↔
      AsympEqSetSem (V F) (V MU) (V EU) (V S) (V MD) (V ED) (V S') := by
  rw [asympEqSetSem_iff]
  simp only [asympEqSetFormula, MSOPlusLFormula.realize_allSet, MSOPlusLFormula.realize_imp,
    MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_exSet, MSOPlusLFormula.realize_bigAnd,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    MSOPlusLFormula.realize_iff, realize_subsetFormula, realize_isInfiniteFormula,
    realize_restrictToFramesDefFormula, realize_afterInSetDefFormula,
    realize_unbCountBetweenFormula, Function.update_self,
    Function.update_of_ne (by omega : F ≠ baseSO),
    Function.update_of_ne (by omega : F ≠ baseSO + 1),
    Function.update_of_ne (by omega : F ≠ baseSO + 2),
    Function.update_of_ne (by omega : F ≠ baseSO + 3),
    Function.update_of_ne (by omega : F ≠ baseSO + 4),
    Function.update_of_ne (by omega : MU ≠ baseSO),
    Function.update_of_ne (by omega : MU ≠ baseSO + 1),
    Function.update_of_ne (by omega : MU ≠ baseSO + 2),
    Function.update_of_ne (by omega : MU ≠ baseSO + 3),
    Function.update_of_ne (by omega : MU ≠ baseSO + 4),
    Function.update_of_ne (by omega : EU ≠ baseSO),
    Function.update_of_ne (by omega : EU ≠ baseSO + 1),
    Function.update_of_ne (by omega : EU ≠ baseSO + 2),
    Function.update_of_ne (by omega : EU ≠ baseSO + 3),
    Function.update_of_ne (by omega : EU ≠ baseSO + 4),
    Function.update_of_ne (by omega : S ≠ baseSO),
    Function.update_of_ne (by omega : S ≠ baseSO + 1),
    Function.update_of_ne (by omega : S ≠ baseSO + 2),
    Function.update_of_ne (by omega : S ≠ baseSO + 3),
    Function.update_of_ne (by omega : S ≠ baseSO + 4),
    Function.update_of_ne (by omega : MD ≠ baseSO),
    Function.update_of_ne (by omega : MD ≠ baseSO + 1),
    Function.update_of_ne (by omega : MD ≠ baseSO + 2),
    Function.update_of_ne (by omega : MD ≠ baseSO + 3),
    Function.update_of_ne (by omega : MD ≠ baseSO + 4),
    Function.update_of_ne (by omega : ED ≠ baseSO),
    Function.update_of_ne (by omega : ED ≠ baseSO + 1),
    Function.update_of_ne (by omega : ED ≠ baseSO + 2),
    Function.update_of_ne (by omega : ED ≠ baseSO + 3),
    Function.update_of_ne (by omega : ED ≠ baseSO + 4),
    Function.update_of_ne (by omega : S' ≠ baseSO),
    Function.update_of_ne (by omega : S' ≠ baseSO + 1),
    Function.update_of_ne (by omega : S' ≠ baseSO + 2),
    Function.update_of_ne (by omega : S' ≠ baseSO + 3),
    Function.update_of_ne (by omega : S' ≠ baseSO + 4),
    Function.update_of_ne (by omega : baseSO ≠ baseSO + 1),
    Function.update_of_ne (by omega : baseSO ≠ baseSO + 2),
    Function.update_of_ne (by omega : baseSO ≠ baseSO + 3),
    Function.update_of_ne (by omega : baseSO ≠ baseSO + 4),
    Function.update_of_ne (by omega : baseSO + 1 ≠ baseSO + 2),
    Function.update_of_ne (by omega : baseSO + 1 ≠ baseSO + 3),
    Function.update_of_ne (by omega : baseSO + 1 ≠ baseSO + 4),
    Function.update_of_ne (by omega : baseSO + 2 ≠ baseSO + 3),
    Function.update_of_ne (by omega : baseSO + 2 ≠ baseSO + 4),
    Function.update_of_ne (by omega : baseSO + 3 ≠ baseSO + 4), and_imp]
  refine forall_congr' fun F' ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨ResU, ResD, AftU, AftD, rfl, rfl, rfl, rfl, hiff⟩; exact hiff
  · intro hiff; exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, hiff⟩

/-- `MSO+langU` formula expressing `IsSelectorInFrames (V F) (V C) (V S)`. -/
def isSelectorInFramesFormula (F C S : ℕ) : MSOPlusLFormula Bool :=
  .bigAnd [
    subsetFormula S C 0,
    .all 0 (.imp (.mem 0 S)
      (.ex 1 (.ex 2 (.bigAnd [consecInFormula F 1 2 3, .le 1 0, .lt 0 2])))),
    .all 1 (.all 2 (.imp (consecInFormula F 1 2 3)
      (.ex 0 (.bigAnd [.le 1 0, .lt 0 2, .mem 0 S,
        .all 4 (.imp (.bigAnd [.le 1 4, .lt 4 2, .mem 4 S]) (.eq 4 0))]))))]

/-- Free FO variables of `isSelectorInFramesFormula`. -/
theorem freeFOVars_isSelectorInFramesFormula (F C S : ℕ) :
    (isSelectorInFramesFormula F C S).freeFOVars = ∅ := by
  ext a
  simp only [Finset.notMem_empty, iff_false]
  intro ha
  have := freeFOVars_bigAnd_subset (s := ∅) (fun ψ hψ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl
    · simp [freeFOVars_subsetFormula]
    · intro b hb
      simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
        MSOPlusLFormula.freeFOVars_mem, MSOPlusLFormula.freeFOVars_ex,
        Finset.mem_erase, Finset.mem_union, Finset.mem_singleton] at hb
      rcases hb with ⟨hb0, rfl | ⟨hb1, hb2, hbig⟩⟩
      · exact absurd rfl hb0
      · have hsub := freeFOVars_bigAnd_subset (s := {0, 1, 2}) (fun χ hχ ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
          rcases hχ with rfl | rfl | rfl
          · intro c hc; have := freeFOVars_consecInFormula F 1 2 3 hc; simp at this ⊢; tauto
          · intro c hc; simp at hc ⊢; tauto
          · intro c hc; simp at hc ⊢; tauto) hbig
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
        rcases hsub with rfl | rfl | rfl <;> omega
    · intro b hb
      simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
        MSOPlusLFormula.freeFOVars_ex, Finset.mem_erase, Finset.mem_union] at hb
      rcases hb with ⟨hb1, hb2, hcon | ⟨hb0, hbig⟩⟩
      · have := freeFOVars_consecInFormula F 1 2 3 hcon
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> omega
      · have hsub := freeFOVars_bigAnd_subset (s := {0, 1, 2}) (fun χ hχ ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
          rcases hχ with rfl | rfl | rfl | rfl
          · intro c hc; simp at hc ⊢; tauto
          · intro c hc; simp at hc ⊢; tauto
          · intro c hc; simp at hc ⊢; simp [hc]
          · intro c hc
            simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
              MSOPlusLFormula.freeFOVars_eq, Finset.mem_erase, Finset.mem_union,
              Finset.mem_insert, Finset.mem_singleton] at hc ⊢
            rcases hc with ⟨hc4, hbig' | (rfl | rfl)⟩
            · have := freeFOVars_bigAnd_subset (s := {1, 2, 4}) (fun ξ hξ ↦ by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hξ
                rcases hξ with rfl | rfl | rfl <;> intro d hd <;> simp at hd ⊢ <;> tauto) hbig'
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl | rfl <;> first | exact absurd rfl hc4 | simp
            · exact absurd rfl hc4
            · simp) hbig
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
        rcases hsub with rfl | rfl | rfl <;> omega) ha
  exact Finset.notMem_empty a this

/-- Free SO variables of `isSelectorInFramesFormula`. -/
theorem freeSOVars_isSelectorInFramesFormula (F C S : ℕ) :
    (isSelectorInFramesFormula F C S).freeSOVars ⊆ {F, C, S} := by
  refine freeSOVars_bigAnd_subset fun ψ hψ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl | rfl
  · intro W hW; have := freeSOVars_subsetFormula S C 0 hW; simp at this ⊢; tauto
  · intro W hW
    simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
      MSOPlusLFormula.freeSOVars_mem, MSOPlusLFormula.freeSOVars_ex,
      Finset.mem_union, Finset.mem_singleton] at hW
    rcases hW with rfl | hbig
    · simp
    · have := freeSOVars_bigAnd_subset (s := {F}) (fun χ hχ ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
        rcases hχ with rfl | rfl | rfl
        · exact freeSOVars_consecInFormula F 1 2 3
        · intro U hU; simp at hU
        · intro U hU; simp at hU) hbig
      simp [Finset.mem_singleton.1 this]
  · intro W hW
    simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
      MSOPlusLFormula.freeSOVars_ex, Finset.mem_union] at hW
    rcases hW with hcon | hbig
    · simp [Finset.mem_singleton.1 (freeSOVars_consecInFormula F 1 2 3 hcon)]
    · have := freeSOVars_bigAnd_subset (s := {S}) (fun χ hχ ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
        rcases hχ with rfl | rfl | rfl | rfl
        · intro U hU; simp at hU
        · intro U hU; simp at hU
        · intro U hU; simp at hU; simp [hU]
        · intro U hU
          simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
            MSOPlusLFormula.freeSOVars_eq, Finset.union_empty] at hU
          exact freeSOVars_bigAnd_subset (s := {S}) (fun ξ hξ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hξ
            rcases hξ with rfl | rfl | rfl <;> intro R hR <;> simp at hR; simp [hR]) hU) hbig
      simp [Finset.mem_singleton.1 this]

/-- Semantics of `isSelectorInFramesFormula`. -/
theorem realize_isSelectorInFramesFormula (F C S : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (isSelectorInFramesFormula F C S).Realize langU v V ↔
      IsSelectorInFrames (V F) (V C) (V S) := by
  rw [isSelectorInFrames_iff]
  simp only [isSelectorInFramesFormula, MSOPlusLFormula.realize_bigAnd, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, realize_subsetFormula,
    MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_imp, MSOPlusLFormula.realize_mem,
    MSOPlusLFormula.realize_ex, MSOPlusLFormula.realize_le, MSOPlusLFormula.realize_lt,
    MSOPlusLFormula.realize_eq,
    realize_consecInFormula (by omega : (1 : ℕ) ≠ 3) (by omega : (2 : ℕ) ≠ 3),
    Function.update_self,
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 2),
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 4),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 2),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 0),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 4),
    Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
    Function.update_of_ne (by omega : (2 : ℕ) ≠ 4), and_imp]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun f₁ f₂ ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨z, hz1, hz2, hzS, huniq⟩
    exact ⟨z, ⟨hz1, hz2, hzS⟩, fun z' ⟨h1, h2, hS⟩ ↦ huniq z' h1 h2 hS⟩
  · rintro ⟨z, ⟨hz1, hz2, hzS⟩, huniq⟩
    exact ⟨z, hz1, hz2, hzS, fun z' h1 h2 hS ↦ huniq z' ⟨h1, h2, hS⟩⟩

/-- `MSO+langU` formula expressing `IsFirstInFrame (V F) (V C) (v x)`. -/
def isFirstInFrameFormula (F C x baseFO : ℕ) : MSOPlusLFormula Bool :=
  let f₁ := baseFO
  let f₂ := baseFO + 1
  let z := baseFO + 2
  let tmp := baseFO + 3
  .ex f₁ (.ex f₂ (.bigAnd [consecInFormula F f₁ f₂ tmp, .le f₁ x, .lt x f₂, .mem x C,
    .all z (.imp (.and (.mem z C) (.le f₁ z)) (.le x z))]))

/-- Free FO variables of `isFirstInFrameFormula`. -/
theorem freeFOVars_isFirstInFrameFormula (F C x baseFO : ℕ) :
    (isFirstInFrameFormula F C x baseFO).freeFOVars ⊆ {x} := by
  intro a ha
  simp only [isFirstInFrameFormula, MSOPlusLFormula.freeFOVars_ex, Finset.mem_erase] at ha
  obtain ⟨hne1, hne2, hbig⟩ := ha
  have hsub := freeFOVars_bigAnd_subset (s := {x, baseFO, baseFO + 1}) (fun ψ hψ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl | rfl | rfl
    · intro b hb; have := freeFOVars_consecInFormula F baseFO (baseFO + 1) (baseFO + 3) hb
      simp at this ⊢; tauto
    · intro b hb; simp at hb ⊢; tauto
    · intro b hb; simp at hb ⊢; tauto
    · intro b hb; simp at hb ⊢; simp [hb]
    · intro b hb
      simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
        MSOPlusLFormula.freeFOVars_and, MSOPlusLFormula.freeFOVars_mem,
        MSOPlusLFormula.freeFOVars_le, Finset.mem_erase, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton] at hb ⊢
      rcases hb with ⟨hnez, (rfl | (rfl | rfl)) | (rfl | rfl)⟩ <;>
        first | exact absurd rfl hnez | simp) hbig
  simp only [Finset.mem_insert, Finset.mem_singleton] at hsub ⊢
  rcases hsub with rfl | rfl | rfl
  · rfl
  · exact absurd rfl hne1
  · exact absurd rfl hne2

/-- Free SO variables of `isFirstInFrameFormula`. -/
theorem freeSOVars_isFirstInFrameFormula (F C x baseFO : ℕ) :
    (isFirstInFrameFormula F C x baseFO).freeSOVars ⊆ {F, C} := by
  intro W hW
  simp only [isFirstInFrameFormula, MSOPlusLFormula.freeSOVars_ex] at hW
  exact freeSOVars_bigAnd_subset (fun ψ hψ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl | rfl | rfl
    · intro U hU
      have := freeSOVars_consecInFormula F baseFO (baseFO + 1) (baseFO + 3) hU
      simp [Finset.mem_singleton.1 this]
    · intro U hU; simp at hU
    · intro U hU; simp at hU
    · intro U hU; simp at hU; simp [hU]
    · intro U hU; simp at hU; simp [hU]) hW

/-- Semantics of `isFirstInFrameFormula` when `x < baseFO`. -/
theorem realize_isFirstInFrameFormula {F C x baseFO : ℕ} (hx : x < baseFO)
    (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (isFirstInFrameFormula F C x baseFO).Realize langU v V ↔
      IsFirstInFrame (V F) (V C) (v x) := by
  rw [isFirstInFrame_iff]
  simp only [isFirstInFrameFormula, MSOPlusLFormula.realize_ex, MSOPlusLFormula.realize_bigAnd,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    MSOPlusLFormula.realize_le, MSOPlusLFormula.realize_lt, MSOPlusLFormula.realize_mem,
    MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_imp, MSOPlusLFormula.realize_and,
    realize_consecInFormula (by omega : baseFO ≠ baseFO + 3) (by omega : baseFO + 1 ≠ baseFO + 3),
    Function.update_self,
    Function.update_of_ne (by omega : x ≠ baseFO),
    Function.update_of_ne (by omega : x ≠ baseFO + 1),
    Function.update_of_ne (by omega : x ≠ baseFO + 2),
    Function.update_of_ne (by omega : baseFO ≠ baseFO + 1),
    Function.update_of_ne (by omega : baseFO ≠ baseFO + 2), and_imp]

/-- `MSO+langU` formula expressing `IsLastInFrame (V F) (V C) (v x)`. -/
def isLastInFrameFormula (F C x baseFO : ℕ) : MSOPlusLFormula Bool :=
  let f₁ := baseFO
  let f₂ := baseFO + 1
  let z := baseFO + 2
  let tmp := baseFO + 3
  .ex f₁ (.ex f₂ (.bigAnd [consecInFormula F f₁ f₂ tmp, .le f₁ x, .lt x f₂, .mem x C,
    .all z (.imp (.and (.mem z C) (.lt z f₂)) (.le z x))]))

/-- Free FO variables of `isLastInFrameFormula`. -/
theorem freeFOVars_isLastInFrameFormula (F C x baseFO : ℕ) :
    (isLastInFrameFormula F C x baseFO).freeFOVars ⊆ {x} := by
  intro a ha
  simp only [isLastInFrameFormula, MSOPlusLFormula.freeFOVars_ex, Finset.mem_erase] at ha
  obtain ⟨hne1, hne2, hbig⟩ := ha
  have hsub := freeFOVars_bigAnd_subset (s := {x, baseFO, baseFO + 1}) (fun ψ hψ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl | rfl | rfl
    · intro b hb; have := freeFOVars_consecInFormula F baseFO (baseFO + 1) (baseFO + 3) hb
      simp at this ⊢; tauto
    · intro b hb; simp at hb ⊢; tauto
    · intro b hb; simp at hb ⊢; tauto
    · intro b hb; simp at hb ⊢; simp [hb]
    · intro b hb
      simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
        MSOPlusLFormula.freeFOVars_and, MSOPlusLFormula.freeFOVars_mem,
        MSOPlusLFormula.freeFOVars_lt, MSOPlusLFormula.freeFOVars_le, Finset.mem_erase,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hb ⊢
      rcases hb with ⟨hnez, (rfl | (rfl | rfl)) | (rfl | rfl)⟩ <;>
        first | exact absurd rfl hnez | simp) hbig
  simp only [Finset.mem_insert, Finset.mem_singleton] at hsub ⊢
  rcases hsub with rfl | rfl | rfl
  · rfl
  · exact absurd rfl hne1
  · exact absurd rfl hne2

/-- Free SO variables of `isLastInFrameFormula`. -/
theorem freeSOVars_isLastInFrameFormula (F C x baseFO : ℕ) :
    (isLastInFrameFormula F C x baseFO).freeSOVars ⊆ {F, C} := by
  intro W hW
  simp only [isLastInFrameFormula, MSOPlusLFormula.freeSOVars_ex] at hW
  exact freeSOVars_bigAnd_subset (fun ψ hψ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl | rfl | rfl
    · intro U hU
      have := freeSOVars_consecInFormula F baseFO (baseFO + 1) (baseFO + 3) hU
      simp [Finset.mem_singleton.1 this]
    · intro U hU; simp at hU
    · intro U hU; simp at hU
    · intro U hU; simp at hU; simp [hU]
    · intro U hU; simp at hU; simp [hU]) hW

/-- Semantics of `isLastInFrameFormula` when `x < baseFO`. -/
theorem realize_isLastInFrameFormula {F C x baseFO : ℕ} (hx : x < baseFO)
    (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (isLastInFrameFormula F C x baseFO).Realize langU v V ↔
      IsLastInFrame (V F) (V C) (v x) := by
  rw [isLastInFrame_iff]
  simp only [isLastInFrameFormula, MSOPlusLFormula.realize_ex, MSOPlusLFormula.realize_bigAnd,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    MSOPlusLFormula.realize_le, MSOPlusLFormula.realize_lt, MSOPlusLFormula.realize_mem,
    MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_imp, MSOPlusLFormula.realize_and,
    realize_consecInFormula (by omega : baseFO ≠ baseFO + 3) (by omega : baseFO + 1 ≠ baseFO + 3),
    Function.update_self,
    Function.update_of_ne (by omega : x ≠ baseFO),
    Function.update_of_ne (by omega : x ≠ baseFO + 1),
    Function.update_of_ne (by omega : x ≠ baseFO + 2),
    Function.update_of_ne (by omega : baseFO ≠ baseFO + 1),
    Function.update_of_ne (by omega : baseFO + 1 ≠ baseFO + 2), and_imp]

/-- `MSO+langU` formula expressing `NextInFrame (V F) (V C) (v x) (v x')`. -/
def nextInFrameFormula (F C x x' baseFO : ℕ) : MSOPlusLFormula Bool :=
  let f₁ := baseFO
  let f₂ := baseFO + 1
  let tmp := baseFO + 2
  .ex f₁ (.ex f₂ (.bigAnd
    [consecInFormula F f₁ f₂ tmp, .le f₁ x, .lt x' f₂, consecInFormula C x x' tmp]))

/-- Free FO variables of `nextInFrameFormula`. -/
theorem freeFOVars_nextInFrameFormula (F C x x' baseFO : ℕ) :
    (nextInFrameFormula F C x x' baseFO).freeFOVars ⊆ {x, x'} := by
  intro a ha
  simp only [nextInFrameFormula, MSOPlusLFormula.freeFOVars_ex, Finset.mem_erase] at ha
  obtain ⟨hne1, hne2, hbig⟩ := ha
  have hsub := freeFOVars_bigAnd_subset (s := {x, x', baseFO, baseFO + 1}) (fun ψ hψ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl | rfl
    · intro b hb; have := freeFOVars_consecInFormula F baseFO (baseFO + 1) (baseFO + 2) hb
      simp at this ⊢; tauto
    · intro b hb; simp at hb ⊢; tauto
    · intro b hb; simp at hb ⊢; tauto
    · intro b hb; have := freeFOVars_consecInFormula C x x' (baseFO + 2) hb
      simp at this ⊢; tauto) hbig
  simp only [Finset.mem_insert, Finset.mem_singleton] at hsub ⊢
  rcases hsub with rfl | rfl | rfl | rfl
  · left; rfl
  · right; rfl
  · exact absurd rfl hne1
  · exact absurd rfl hne2

/-- Free SO variables of `nextInFrameFormula`. -/
theorem freeSOVars_nextInFrameFormula (F C x x' baseFO : ℕ) :
    (nextInFrameFormula F C x x' baseFO).freeSOVars ⊆ {F, C} := by
  intro W hW
  simp only [nextInFrameFormula, MSOPlusLFormula.freeSOVars_ex] at hW
  exact freeSOVars_bigAnd_subset (fun ψ hψ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl | rfl
    · intro U hU
      have := freeSOVars_consecInFormula F baseFO (baseFO + 1) (baseFO + 2) hU
      simp [Finset.mem_singleton.1 this]
    · intro U hU; simp at hU
    · intro U hU; simp at hU
    · intro U hU
      simp [Finset.mem_singleton.1 (freeSOVars_consecInFormula C x x' (baseFO + 2) hU)]) hW

/-- Semantics of `nextInFrameFormula` when `x < baseFO` and `x' < baseFO`. -/
theorem realize_nextInFrameFormula {F C x x' baseFO : ℕ} (hx : x < baseFO) (hx' : x' < baseFO)
    (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (nextInFrameFormula F C x x' baseFO).Realize langU v V ↔
      NextInFrame (V F) (V C) (v x) (v x') := by
  rw [nextInFrame_iff]
  simp only [nextInFrameFormula, MSOPlusLFormula.realize_ex, MSOPlusLFormula.realize_bigAnd,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    MSOPlusLFormula.realize_le, MSOPlusLFormula.realize_lt,
    realize_consecInFormula (by omega : baseFO ≠ baseFO + 2) (by omega : baseFO + 1 ≠ baseFO + 2),
    realize_consecInFormula (by omega : x ≠ baseFO + 2) (by omega : x' ≠ baseFO + 2),
    Function.update_self,
    Function.update_of_ne (by omega : x ≠ baseFO),
    Function.update_of_ne (by omega : x ≠ baseFO + 1),
    Function.update_of_ne (by omega : x' ≠ baseFO),
    Function.update_of_ne (by omega : x' ≠ baseFO + 1),
    Function.update_of_ne (by omega : baseFO ≠ baseFO + 1)]

/-! ### Complete `rowMatchFormula` -/

/-- Complete `MSO+langU` formula realizing `RowMatchSem` for finite relation tables `qPairs` and
`pQuads`, allocating fresh SO variables starting at `baseSO`. -/
def rowMatchFormula {Γ : Type} (F CU CD MU MD EU ED : ℕ)
    (lblU lblD : Γ → ℕ)
    (qPairs : List (Γ × Γ)) (pQuads : List (Γ × Γ × Γ × Γ))
    (baseSO : ℕ) : MSOPlusLFormula Bool :=
  let vS₁ := baseSO
  let vS₂ := baseSO + 1
  let vSn := baseSO + 2
  let vSn' := baseSO + 3
  let aBase := baseSO + 4
  let indepF : MSOPlusLFormula Bool :=
    .allSet vS₁ (.allSet vS₂ (.imp (.bigAnd [
        isSelectorInFramesFormula F CD vS₁,
        isSelectorInFramesFormula F CD vS₂,
        .all 0 (.not (.and (.mem 0 vS₁) (.mem 0 vS₂)))])
      (.not (asympEqSetFormula F MD ED vS₁ MD ED vS₂ aBase))))
  let qForm : MSOPlusLFormula Bool :=
    .bigOr (qPairs.map fun p ↦ .and (.mem 2 (lblU p.1)) (.mem 3 (lblD p.2)))
  let pForm : MSOPlusLFormula Bool :=
    .bigOr (pQuads.map fun q ↦ .bigAnd
      [.mem 2 (lblU q.1), .mem 3 (lblU q.2.1), .mem 4 (lblD q.2.2.1), .mem 5 (lblD q.2.2.2)])
  let pointCheck : MSOPlusLFormula Bool :=
    .all 0 (.all 1 (.imp (consecInFormula F 0 1 4)
      (.all 2 (.imp (.bigAnd [.mem 2 vS₁, .le 0 2, .lt 2 1])
        (.all 3 (.imp (.bigAnd [.mem 3 vS₂, .le 0 3, .lt 3 1])
          (.bigAnd [qForm,
            .iff (isFirstInFrameFormula F CU 2 4) (isFirstInFrameFormula F CD 3 4),
            .iff (isLastInFrameFormula F CU 2 4) (isLastInFrameFormula F CD 3 4)])))))))
  let nextDef (Sn S_base C : ℕ) : MSOPlusLFormula Bool :=
    .all 0 (.iff (.mem 0 Sn) (.ex 1 (.and (.mem 1 S_base) (nextInFrameFormula F C 1 0 2))))
  let pCheck : MSOPlusLFormula Bool :=
    .all 0 (.all 1 (.imp (consecInFormula F 0 1 6)
      (.all 2 (.imp (.bigAnd [.mem 2 vS₁, .le 0 2, .lt 2 1])
        (.all 3 (.imp (.and (.mem 3 vSn) (nextInFrameFormula F CU 2 3 6))
          (.all 4 (.imp (.bigAnd [.mem 4 vS₂, .le 0 4, .lt 4 1])
            (.all 5 (.imp (.and (.mem 5 vSn') (nextInFrameFormula F CD 4 5 6)) pForm))))))))))
  let nextCheck : MSOPlusLFormula Bool :=
    .allSet vSn (.allSet vSn' (.imp (.and (nextDef vSn vS₁ CU) (nextDef vSn' vS₂ CD))
      (.and (asympEqSetFormula F MU EU vSn MD ED vSn' aBase) pCheck)))
  let covF : MSOPlusLFormula Bool :=
    .allSet vS₁ (.imp (isSelectorInFramesFormula F CU vS₁)
      (.exSet vS₂ (.bigAnd [
        isSelectorInFramesFormula F CD vS₂,
        asympEqSetFormula F MU EU vS₁ MD ED vS₂ aBase,
        pointCheck,
        nextCheck])))
  .and indepF covF

/-- `rowMatchFormula` has no free first-order variables. -/
theorem freeFOVars_rowMatchFormula {Γ : Type} (F CU CD MU MD EU ED : ℕ)
    (lblU lblD : Γ → ℕ)
    (qPairs : List (Γ × Γ)) (pQuads : List (Γ × Γ × Γ × Γ))
    (baseSO : ℕ) :
    (rowMatchFormula F CU CD MU MD EU ED lblU lblD qPairs pQuads baseSO).freeFOVars = ∅ := by
  ext a
  simp only [Finset.notMem_empty, iff_false]
  intro ha
  dsimp only [rowMatchFormula] at ha
  simp only [MSOPlusLFormula.freeFOVars_and, MSOPlusLFormula.freeFOVars_allSet,
    MSOPlusLFormula.freeFOVars_imp, MSOPlusLFormula.freeFOVars_not,
    MSOPlusLFormula.freeFOVars_exSet, freeFOVars_asympEqSetFormula,
    freeFOVars_isSelectorInFramesFormula, Finset.mem_union, Finset.notMem_empty, or_false,
    false_or] at ha
  rcases ha with hind | hcov
  · have := freeFOVars_bigAnd_subset (s := ∅) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · simp [freeFOVars_isSelectorInFramesFormula]
      · simp [freeFOVars_isSelectorInFramesFormula]
      · intro b hb; simp at hb) hind
    exact Finset.notMem_empty a this
  · have hsub := freeFOVars_bigAnd_subset (s := ∅) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl
      · simp [freeFOVars_isSelectorInFramesFormula]
      · simp [freeFOVars_asympEqSetFormula]
      · intro b hb
        simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
          Finset.mem_erase, Finset.mem_union] at hb
        rcases hb with ⟨hb0, hb1, hcon | ⟨hb2, hb2p | ⟨hb3, hb3p | hbody⟩⟩⟩
        · have := freeFOVars_consecInFormula F 0 1 4 hcon; simp at this; omega
        · have := freeFOVars_bigAnd_subset (s := {0, 1, 2}) (fun χ hχ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
            rcases hχ with rfl | rfl | rfl <;> intro c hc <;> simp at hc ⊢ <;> tauto) hb2p
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl <;> omega
        · have := freeFOVars_bigAnd_subset (s := {0, 1, 3}) (fun χ hχ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
            rcases hχ with rfl | rfl | rfl <;> intro c hc <;> simp at hc ⊢ <;> tauto) hb3p
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl <;> omega
        · have := freeFOVars_bigAnd_subset (s := {2, 3}) (fun χ hχ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
            rcases hχ with rfl | rfl | rfl
            · refine freeFOVars_bigOr_subset fun ξ hξ ↦ ?_
              obtain ⟨p, _, rfl⟩ := List.mem_map.1 hξ
              intro c hc; simpa using hc
            · intro c hc
              simp only [MSOPlusLFormula.freeFOVars_iff, Finset.mem_union] at hc
              rcases hc with h1 | h2
              · have := freeFOVars_isFirstInFrameFormula F CU 2 4 h1
                simp only [Finset.mem_singleton] at this; simp [this]
              · have := freeFOVars_isFirstInFrameFormula F CD 3 4 h2
                simp only [Finset.mem_singleton] at this; simp [this]
            · intro c hc
              simp only [MSOPlusLFormula.freeFOVars_iff, Finset.mem_union] at hc
              rcases hc with h1 | h2
              · have := freeFOVars_isLastInFrameFormula F CU 2 4 h1
                simp only [Finset.mem_singleton] at this; simp [this]
              · have := freeFOVars_isLastInFrameFormula F CD 3 4 h2
                simp only [Finset.mem_singleton] at this; simp [this]) hbody
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> omega
      · intro b hb
        simp only [MSOPlusLFormula.freeFOVars_allSet, MSOPlusLFormula.freeFOVars_imp,
          MSOPlusLFormula.freeFOVars_and, freeFOVars_asympEqSetFormula,
          Finset.mem_union, Finset.notMem_empty, false_or] at hb
        rcases hb with (hd1 | hd2) | hp
        · simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_iff,
            MSOPlusLFormula.freeFOVars_mem, MSOPlusLFormula.freeFOVars_ex,
            MSOPlusLFormula.freeFOVars_and, Finset.mem_erase, Finset.mem_union,
            Finset.mem_singleton] at hd1
          rcases hd1 with ⟨hb0, rfl | ⟨hb1, rfl | hnx⟩⟩
          · exact absurd rfl hb0
          · exact absurd rfl hb1
          · have := freeFOVars_nextInFrameFormula F CU 1 0 2 hnx; simp at this; omega
        · simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_iff,
            MSOPlusLFormula.freeFOVars_mem, MSOPlusLFormula.freeFOVars_ex,
            MSOPlusLFormula.freeFOVars_and, Finset.mem_erase, Finset.mem_union,
            Finset.mem_singleton] at hd2
          rcases hd2 with ⟨hb0, rfl | ⟨hb1, rfl | hnx⟩⟩
          · exact absurd rfl hb0
          · exact absurd rfl hb1
          · have := freeFOVars_nextInFrameFormula F CD 1 0 2 hnx; simp at this; omega
        · simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
            MSOPlusLFormula.freeFOVars_and, MSOPlusLFormula.freeFOVars_mem,
            Finset.mem_erase, Finset.mem_union, Finset.mem_singleton] at hp
          rcases hp with ⟨hb0, hb1, hcon | ⟨hb2, hb2p | ⟨hb3, (rfl | hnxU) |
            ⟨hb4, hb4p | ⟨hb5, (rfl | hnxD) | hpf⟩⟩⟩⟩⟩
          · have := freeFOVars_consecInFormula F 0 1 6 hcon; simp at this; omega
          · have := freeFOVars_bigAnd_subset (s := {0, 1, 2}) (fun χ hχ ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
              rcases hχ with rfl | rfl | rfl <;> intro c hc <;> simp at hc ⊢ <;> tauto) hb2p
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl | rfl <;> omega
          · exact absurd rfl hb3
          · have := freeFOVars_nextInFrameFormula F CU 2 3 6 hnxU; simp at this; omega
          · have := freeFOVars_bigAnd_subset (s := {0, 1, 4}) (fun χ hχ ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
              rcases hχ with rfl | rfl | rfl <;> intro c hc <;> simp at hc ⊢ <;> tauto) hb4p
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl | rfl <;> omega
          · exact absurd rfl hb5
          · have := freeFOVars_nextInFrameFormula F CD 4 5 6 hnxD; simp at this; omega
          · have := freeFOVars_bigOr_subset (s := {2, 3, 4, 5}) (fun ξ hξ ↦ by
              obtain ⟨q, _, rfl⟩ := List.mem_map.1 hξ
              exact freeFOVars_bigAnd_subset fun ζ hζ ↦ by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hζ
                rcases hζ with rfl | rfl | rfl | rfl <;>
                  intro c hc <;> simp at hc ⊢ <;> simp [hc]) hpf
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl | rfl | rfl <;> omega) hcov
    exact Finset.notMem_empty a hsub

/-- Every free SO variable of `rowMatchFormula` is strictly less than `baseSO` whenever all input
variables are strictly less than `baseSO`. -/
theorem freeSOVars_rowMatchFormula_lt {Γ : Type} {F CU CD MU MD EU ED baseSO : ℕ}
    {lblU lblD : Γ → ℕ} {qPairs : List (Γ × Γ)} {pQuads : List (Γ × Γ × Γ × Γ)}
    (hF : F < baseSO) (hCU : CU < baseSO) (hCD : CD < baseSO)
    (hMU : MU < baseSO) (hMD : MD < baseSO) (hEU : EU < baseSO) (hED : ED < baseSO)
    (hq : ∀ p ∈ qPairs, lblU p.1 < baseSO ∧ lblD p.2 < baseSO)
    (hp : ∀ q ∈ pQuads,
      lblU q.1 < baseSO ∧ lblU q.2.1 < baseSO ∧ lblD q.2.2.1 < baseSO ∧ lblD q.2.2.2 < baseSO) :
    ∀ W ∈ (rowMatchFormula F CU CD MU MD EU ED lblU lblD qPairs pQuads baseSO).freeSOVars,
      W < baseSO := by
  intro W hW
  dsimp only [rowMatchFormula] at hW
  simp only [MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_allSet,
    MSOPlusLFormula.freeSOVars_imp, MSOPlusLFormula.freeSOVars_not,
    MSOPlusLFormula.freeSOVars_exSet, Finset.mem_union, Finset.mem_erase] at hW
  rcases hW with ⟨hne0, hne1, hbig | hasymp⟩ | ⟨hne0, hselU | ⟨hne1, hbig⟩⟩
  · have := freeSOVars_bigAnd_subset (s := {F, CD, baseSO, baseSO + 1}) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · intro U hU; have := freeSOVars_isSelectorInFramesFormula F CD baseSO hU
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl <;> simp
      · intro U hU; have := freeSOVars_isSelectorInFramesFormula F CD (baseSO + 1) hU
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl <;> simp
      · intro U hU
        simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_not,
          MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_mem,
          Finset.mem_union, Finset.mem_singleton] at hU
        rcases hU with rfl | rfl <;> simp) hbig
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl <;> omega
  · have := freeSOVars_asympEqSetFormula F MD ED baseSO MD ED (baseSO + 1) (baseSO + 4) hasymp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have := freeSOVars_isSelectorInFramesFormula F CU baseSO hselU
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl <;> omega
  · have hsub := freeSOVars_bigAnd_subset (s := Finset.range (baseSO + 2)) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl
      · intro U hU
        have := freeSOVars_isSelectorInFramesFormula F CD (baseSO + 1) hU
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rw [Finset.mem_range]
        rcases this with rfl | rfl | rfl <;> omega
      · intro U hU
        have := freeSOVars_asympEqSetFormula F MU EU baseSO MD ED (baseSO + 1) (baseSO + 4) hU
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rw [Finset.mem_range]
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · intro U hU
        rw [Finset.mem_range]
        simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
          Finset.mem_union] at hU
        rcases hU with hcon | h1 | h2 | hbody
        · have := freeSOVars_consecInFormula F 0 1 4 hcon
          simp only [Finset.mem_singleton] at this; omega
        · have := freeSOVars_bigAnd_subset (s := {baseSO}) (fun χ hχ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
            rcases hχ with rfl | rfl | rfl <;> intro R hR <;> simp at hR; simp [hR]) h1
          simp only [Finset.mem_singleton] at this; omega
        · have := freeSOVars_bigAnd_subset (s := {baseSO + 1}) (fun χ hχ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
            rcases hχ with rfl | rfl | rfl <;> intro R hR <;> simp at hR; simp [hR]) h2
          simp only [Finset.mem_singleton] at this; omega
        · have := freeSOVars_bigAnd_subset (s := Finset.range baseSO) (fun χ hχ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
            rcases hχ with rfl | rfl | rfl
            · refine freeSOVars_bigOr_subset fun ξ hξ ↦ ?_
              obtain ⟨p, hpMem, rfl⟩ := List.mem_map.1 hξ
              intro R hR
              simp only [MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_mem,
                Finset.mem_union, Finset.mem_singleton] at hR
              rw [Finset.mem_range]
              rcases hR with rfl | rfl
              · exact (hq p hpMem).1
              · exact (hq p hpMem).2
            · intro R hR
              simp only [MSOPlusLFormula.freeSOVars_iff, Finset.mem_union] at hR
              rw [Finset.mem_range]
              rcases hR with ha | hb
              · have := freeSOVars_isFirstInFrameFormula F CU 2 4 ha
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl <;> omega
              · have := freeSOVars_isFirstInFrameFormula F CD 3 4 hb
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl <;> omega
            · intro R hR
              simp only [MSOPlusLFormula.freeSOVars_iff, Finset.mem_union] at hR
              rw [Finset.mem_range]
              rcases hR with ha | hb
              · have := freeSOVars_isLastInFrameFormula F CU 2 4 ha
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl <;> omega
              · have := freeSOVars_isLastInFrameFormula F CD 3 4 hb
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl <;> omega) hbody
          rw [Finset.mem_range] at this; omega
      · intro U hU
        rw [Finset.mem_range]
        simp only [MSOPlusLFormula.freeSOVars_allSet, MSOPlusLFormula.freeSOVars_imp,
          MSOPlusLFormula.freeSOVars_and, Finset.mem_erase, Finset.mem_union] at hU
        rcases hU with ⟨hne2, hne3, (hd1 | hd2) | (hasymp | hpchk)⟩
        · simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_iff,
            MSOPlusLFormula.freeSOVars_mem, MSOPlusLFormula.freeSOVars_ex,
            MSOPlusLFormula.freeSOVars_and, Finset.mem_union, Finset.mem_singleton] at hd1
          rcases hd1 with rfl | rfl | hnx
          · exact absurd rfl hne2
          · omega
          · have := freeSOVars_nextInFrameFormula F CU 1 0 2 hnx
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> omega
        · simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_iff,
            MSOPlusLFormula.freeSOVars_mem, MSOPlusLFormula.freeSOVars_ex,
            MSOPlusLFormula.freeSOVars_and, Finset.mem_union, Finset.mem_singleton] at hd2
          rcases hd2 with rfl | rfl | hnx
          · exact absurd rfl hne3
          · omega
          · have := freeSOVars_nextInFrameFormula F CD 1 0 2 hnx
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> omega
        · have := freeSOVars_asympEqSetFormula F MU EU (baseSO + 2) MD ED (baseSO + 3)
            (baseSO + 4) hasymp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        · simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
            MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_mem,
            Finset.mem_union, Finset.mem_singleton] at hpchk
          rcases hpchk with hcon | hb2 | (rfl | hnxU) | hb4 | (rfl | hnxD) | hpf
          · have := freeSOVars_consecInFormula F 0 1 6 hcon
            simp only [Finset.mem_singleton] at this; omega
          · have := freeSOVars_bigAnd_subset (s := {baseSO}) (fun χ hχ ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
              rcases hχ with rfl | rfl | rfl <;> intro R hR <;> simp at hR; simp [hR]) hb2
            simp only [Finset.mem_singleton] at this; omega
          · exact absurd rfl hne2
          · have := freeSOVars_nextInFrameFormula F CU 2 3 6 hnxU
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> omega
          · have := freeSOVars_bigAnd_subset (s := {baseSO + 1}) (fun χ hχ ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
              rcases hχ with rfl | rfl | rfl <;> intro R hR <;> simp at hR; simp [hR]) hb4
            simp only [Finset.mem_singleton] at this; omega
          · exact absurd rfl hne3
          · have := freeSOVars_nextInFrameFormula F CD 4 5 6 hnxD
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> omega
          · have := freeSOVars_bigOr_subset (s := Finset.range baseSO) (fun ξ hξ ↦ by
              obtain ⟨q, hqMem, rfl⟩ := List.mem_map.1 hξ
              refine freeSOVars_bigAnd_subset fun ζ hζ ↦ ?_
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hζ
              rcases hζ with rfl | rfl | rfl | rfl <;> intro R hR <;>
                simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hR <;>
                rw [hR, Finset.mem_range]
              · exact (hp q hqMem).1
              · exact (hp q hqMem).2.1
              · exact (hp q hqMem).2.2.1
              · exact (hp q hqMem).2.2.2) hpf
            rw [Finset.mem_range] at this; omega) hbig
    rw [Finset.mem_range] at hsub
    omega

/-- Exact semantic equivalence between `rowMatchFormula` and `RowMatchSem`. -/
theorem realize_rowMatchFormula {Γ : Type} {F CU CD MU MD EU ED baseSO : ℕ}
    {lblU lblD : Γ → ℕ}
    {qPairs : List (Γ × Γ)} {pQuads : List (Γ × Γ × Γ × Γ)}
    {Q : Γ → Γ → Prop} {P : Γ → Γ → Γ → Γ → Prop}
    (hF : F < baseSO) (hCU : CU < baseSO) (hCD : CD < baseSO)
    (hMU : MU < baseSO) (hMD : MD < baseSO) (hEU : EU < baseSO) (hED : ED < baseSO)
    (hq : ∀ p ∈ qPairs, lblU p.1 < baseSO ∧ lblD p.2 < baseSO)
    (hp : ∀ q ∈ pQuads,
      lblU q.1 < baseSO ∧ lblU q.2.1 < baseSO ∧ lblD q.2.2.1 < baseSO ∧ lblD q.2.2.2 < baseSO)
    (hQtab : ∀ a b, (a, b) ∈ qPairs ↔ Q a b)
    (hPtab : ∀ a₁ a₂ b₁ b₂, (a₁, a₂, b₁, b₂) ∈ pQuads ↔ P a₁ a₂ b₁ b₂)
    (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (rowMatchFormula F CU CD MU MD EU ED lblU lblD qPairs pQuads baseSO).Realize langU v V ↔
      RowMatchSem (V F) (V CU) (V CD) (V MU) (V MD) (V EU) (V ED)
        (fun a ↦ V (lblU a)) (fun b ↦ V (lblD b)) Q P := by
  rw [rowMatchSem_iff]
  dsimp only [rowMatchFormula]
  simp only [MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_allSet,
    MSOPlusLFormula.realize_imp, MSOPlusLFormula.realize_not, MSOPlusLFormula.realize_exSet,
    MSOPlusLFormula.realize_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, realize_isSelectorInFramesFormula,
    realize_asympEqSetFormula (by omega : F < baseSO + 4) (by omega : MD < baseSO + 4)
      (by omega : ED < baseSO + 4) (by omega : baseSO < baseSO + 4)
      (by omega : MD < baseSO + 4) (by omega : ED < baseSO + 4)
      (by omega : baseSO + 1 < baseSO + 4),
    realize_asympEqSetFormula (by omega : F < baseSO + 4) (by omega : MU < baseSO + 4)
      (by omega : EU < baseSO + 4) (by omega : baseSO < baseSO + 4)
      (by omega : MD < baseSO + 4) (by omega : ED < baseSO + 4)
      (by omega : baseSO + 1 < baseSO + 4),
    realize_asympEqSetFormula (by omega : F < baseSO + 4) (by omega : MU < baseSO + 4)
      (by omega : EU < baseSO + 4) (by omega : baseSO + 2 < baseSO + 4)
      (by omega : MD < baseSO + 4) (by omega : ED < baseSO + 4)
      (by omega : baseSO + 3 < baseSO + 4),
    MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_ex, MSOPlusLFormula.realize_iff,
    MSOPlusLFormula.realize_mem, MSOPlusLFormula.realize_le, MSOPlusLFormula.realize_lt,
    MSOPlusLFormula.realize_bigOr, List.mem_map,
    realize_consecInFormula (by omega : (0 : ℕ) ≠ 4) (by omega : (1 : ℕ) ≠ 4),
    realize_consecInFormula (by omega : (0 : ℕ) ≠ 6) (by omega : (1 : ℕ) ≠ 6),
    realize_isFirstInFrameFormula (by omega : (2 : ℕ) < 4),
    realize_isFirstInFrameFormula (by omega : (3 : ℕ) < 4),
    realize_isLastInFrameFormula (by omega : (2 : ℕ) < 4),
    realize_isLastInFrameFormula (by omega : (3 : ℕ) < 4),
    realize_nextInFrameFormula (by omega : (1 : ℕ) < 2) (by omega : (0 : ℕ) < 2),
    realize_nextInFrameFormula (by omega : (2 : ℕ) < 6) (by omega : (3 : ℕ) < 6),
    realize_nextInFrameFormula (by omega : (4 : ℕ) < 6) (by omega : (5 : ℕ) < 6),
    Function.update_self,
    Function.update_of_ne (by omega : F ≠ baseSO),
    Function.update_of_ne (by omega : F ≠ baseSO + 1),
    Function.update_of_ne (by omega : F ≠ baseSO + 2),
    Function.update_of_ne (by omega : F ≠ baseSO + 3),
    Function.update_of_ne (by omega : CU ≠ baseSO),
    Function.update_of_ne (by omega : CU ≠ baseSO + 1),
    Function.update_of_ne (by omega : CU ≠ baseSO + 2),
    Function.update_of_ne (by omega : CU ≠ baseSO + 3),
    Function.update_of_ne (by omega : CD ≠ baseSO),
    Function.update_of_ne (by omega : CD ≠ baseSO + 1),
    Function.update_of_ne (by omega : CD ≠ baseSO + 2),
    Function.update_of_ne (by omega : CD ≠ baseSO + 3),
    Function.update_of_ne (by omega : MU ≠ baseSO),
    Function.update_of_ne (by omega : MU ≠ baseSO + 1),
    Function.update_of_ne (by omega : MU ≠ baseSO + 2),
    Function.update_of_ne (by omega : MU ≠ baseSO + 3),
    Function.update_of_ne (by omega : MD ≠ baseSO),
    Function.update_of_ne (by omega : MD ≠ baseSO + 1),
    Function.update_of_ne (by omega : MD ≠ baseSO + 2),
    Function.update_of_ne (by omega : MD ≠ baseSO + 3),
    Function.update_of_ne (by omega : EU ≠ baseSO),
    Function.update_of_ne (by omega : EU ≠ baseSO + 1),
    Function.update_of_ne (by omega : EU ≠ baseSO + 2),
    Function.update_of_ne (by omega : EU ≠ baseSO + 3),
    Function.update_of_ne (by omega : ED ≠ baseSO),
    Function.update_of_ne (by omega : ED ≠ baseSO + 1),
    Function.update_of_ne (by omega : ED ≠ baseSO + 2),
    Function.update_of_ne (by omega : ED ≠ baseSO + 3),
    Function.update_of_ne (by omega : baseSO ≠ baseSO + 1),
    Function.update_of_ne (by omega : baseSO ≠ baseSO + 2),
    Function.update_of_ne (by omega : baseSO ≠ baseSO + 3),
    Function.update_of_ne (by omega : baseSO + 1 ≠ baseSO + 2),
    Function.update_of_ne (by omega : baseSO + 1 ≠ baseSO + 3),
    Function.update_of_ne (by omega : baseSO + 2 ≠ baseSO + 3),
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 2),
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 3),
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 4),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 2),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 3),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 4),
    Function.update_of_ne (by omega : (2 : ℕ) ≠ 3),
    Function.update_of_ne (by omega : (4 : ℕ) ≠ 5),
    and_imp]
  refine and_congr Iff.rfl (forall_congr' fun S ↦ imp_congr_right fun _ ↦
    exists_congr fun S' ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_)
  · refine forall_congr' fun f₁ ↦ forall_congr' fun f₂ ↦ imp_congr_right fun _ ↦
      forall_congr' fun x ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      forall_congr' fun y ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      and_congr_left fun _ ↦ ?_
    constructor
    · rintro ⟨_, ⟨⟨a, b⟩, hab, rfl⟩, hxy⟩
      obtain ⟨hU, hD⟩ := hq (a, b) hab
      dsimp only at hU hD
      simp only [MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_mem,
        Function.update_self, Function.update_of_ne (by omega : (2 : ℕ) ≠ 3),
        Function.update_of_ne (by omega : lblU a ≠ baseSO + 1),
        Function.update_of_ne (by omega : lblU a ≠ baseSO),
        Function.update_of_ne (by omega : lblD b ≠ baseSO + 1),
        Function.update_of_ne (by omega : lblD b ≠ baseSO)] at hxy
      exact ⟨a, b, hxy.1, hxy.2, (hQtab a b).1 hab⟩
    · rintro ⟨a, b, hx, hy, hQab⟩
      have hab : (a, b) ∈ qPairs := (hQtab a b).2 hQab
      obtain ⟨hU, hD⟩ := hq (a, b) hab
      dsimp only at hU hD
      refine ⟨_, ⟨(a, b), hab, rfl⟩, ?_⟩
      simp only [MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_mem,
        Function.update_self, Function.update_of_ne (by omega : (2 : ℕ) ≠ 3),
        Function.update_of_ne (by omega : lblU a ≠ baseSO + 1),
        Function.update_of_ne (by omega : lblU a ≠ baseSO),
        Function.update_of_ne (by omega : lblD b ≠ baseSO + 1),
        Function.update_of_ne (by omega : lblD b ≠ baseSO)]
      exact ⟨hx, hy⟩
  · refine forall_congr' fun Sn ↦ forall_congr' fun Sn' ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall_congr' fun f₁ ↦ forall_congr' fun f₂ ↦ imp_congr_right fun _ ↦
      forall_congr' fun x ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      forall_congr' fun x' ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      forall_congr' fun y ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      forall_congr' fun y' ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨_, ⟨⟨a₁, a₂, b₁, b₂⟩, hmem, rfl⟩, hall⟩
      obtain ⟨h1lt, h2lt, h3lt, h4lt⟩ := hp (a₁, a₂, b₁, b₂) hmem
      dsimp only at h1lt h2lt h3lt h4lt
      simp only [MSOPlusLFormula.realize_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, MSOPlusLFormula.realize_mem, Function.update_self,
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 3),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 4),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 5),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 4),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 5),
        Function.update_of_ne (by omega : (4 : ℕ) ≠ 5),
        Function.update_of_ne (by omega : lblU a₁ ≠ baseSO + 3),
        Function.update_of_ne (by omega : lblU a₁ ≠ baseSO + 2),
        Function.update_of_ne (by omega : lblU a₁ ≠ baseSO + 1),
        Function.update_of_ne (by omega : lblU a₁ ≠ baseSO),
        Function.update_of_ne (by omega : lblU a₂ ≠ baseSO + 3),
        Function.update_of_ne (by omega : lblU a₂ ≠ baseSO + 2),
        Function.update_of_ne (by omega : lblU a₂ ≠ baseSO + 1),
        Function.update_of_ne (by omega : lblU a₂ ≠ baseSO),
        Function.update_of_ne (by omega : lblD b₁ ≠ baseSO + 3),
        Function.update_of_ne (by omega : lblD b₁ ≠ baseSO + 2),
        Function.update_of_ne (by omega : lblD b₁ ≠ baseSO + 1),
        Function.update_of_ne (by omega : lblD b₁ ≠ baseSO),
        Function.update_of_ne (by omega : lblD b₂ ≠ baseSO + 3),
        Function.update_of_ne (by omega : lblD b₂ ≠ baseSO + 2),
        Function.update_of_ne (by omega : lblD b₂ ≠ baseSO + 1),
        Function.update_of_ne (by omega : lblD b₂ ≠ baseSO)] at hall
      exact ⟨a₁, a₂, b₁, b₂, hall.1, hall.2.1, hall.2.2.1, hall.2.2.2, (hPtab a₁ a₂ b₁ b₂).1 hmem⟩
    · rintro ⟨a₁, a₂, b₁, b₂, h1, h2, h3, h4, hPab⟩
      have hmem : (a₁, a₂, b₁, b₂) ∈ pQuads := (hPtab a₁ a₂ b₁ b₂).2 hPab
      obtain ⟨h1lt, h2lt, h3lt, h4lt⟩ := hp (a₁, a₂, b₁, b₂) hmem
      dsimp only at h1lt h2lt h3lt h4lt
      refine ⟨_, ⟨(a₁, a₂, b₁, b₂), hmem, rfl⟩, ?_⟩
      simp only [MSOPlusLFormula.realize_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, MSOPlusLFormula.realize_mem, Function.update_self,
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 3),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 4),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 5),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 4),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 5),
        Function.update_of_ne (by omega : (4 : ℕ) ≠ 5),
        Function.update_of_ne (by omega : lblU a₁ ≠ baseSO + 3),
        Function.update_of_ne (by omega : lblU a₁ ≠ baseSO + 2),
        Function.update_of_ne (by omega : lblU a₁ ≠ baseSO + 1),
        Function.update_of_ne (by omega : lblU a₁ ≠ baseSO),
        Function.update_of_ne (by omega : lblU a₂ ≠ baseSO + 3),
        Function.update_of_ne (by omega : lblU a₂ ≠ baseSO + 2),
        Function.update_of_ne (by omega : lblU a₂ ≠ baseSO + 1),
        Function.update_of_ne (by omega : lblU a₂ ≠ baseSO),
        Function.update_of_ne (by omega : lblD b₁ ≠ baseSO + 3),
        Function.update_of_ne (by omega : lblD b₁ ≠ baseSO + 2),
        Function.update_of_ne (by omega : lblD b₁ ≠ baseSO + 1),
        Function.update_of_ne (by omega : lblD b₁ ≠ baseSO),
        Function.update_of_ne (by omega : lblD b₂ ≠ baseSO + 3),
        Function.update_of_ne (by omega : lblD b₂ ≠ baseSO + 2),
        Function.update_of_ne (by omega : lblD b₂ ≠ baseSO + 1),
        Function.update_of_ne (by omega : lblD b₂ ≠ baseSO)]
      exact ⟨h1, h2, h3, h4⟩

end Papers.arxiv_2002_09393
