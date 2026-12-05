/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krisztián Dsupin, Szabolcs Tengely,
   "Discrete logarithm problem in some families of sandpile groups", arXiv:2011.08296,
   https://arxiv.org/abs/2011.08296. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ChipFiring.CriticalGroup
public import PaperLib.Combinatorics.Sandpile.SubdividedBanana
public import PaperLib.Combinatorics.SimpleGraph.WheelCriticalGroup
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Basic.Real.Basic

/-!
# Concrete Worked-Example Data for `arXiv:2011.08296`

This module defines the explicit matrices, generators, and divisors appearing in the three worked
examples of `arXiv:2011.08296`:

1. **Section 2 (`C_7^2`, Figure 1, L198–232)**:
   `c72LapRow`, `c72PinvFirstRow`, `c72Gen1`, `c72Gen2`, `c72Div1`, `c72Div2`.
2. **Section 3 (`W_7`, Figure 2, L339–374)**:
   `w7IndexEquiv`, `w7LapMatrix`, `w7PinvMatrix`, `w7Gen1Rim`, `w7Gen2Rim`, `w7Gen1Div`,
   `w7Gen2Div`, `w7Div1`, `w7Div2`.
3. **Section 4 (`B_{(3,7,10)}`, Figure 3, L489–568)**:
   `banana3710Lengths`, `banana3710VertexEquiv`, the printed divisors `banana3710PrintedDiv1`,
   `banana3710PrintedDiv2`, and the sharply repaired divisors `banana3710RepairedDiv1`,
   `banana3710RepairedDiv2`.
-/

public section

namespace Papers.arxiv_2011_08296

open Matrix SimpleGraph Sandpile

/-! ### 1. Section 2 Worked Example (`C_7^2`, Figure 1, L198–232) -/

section SquareCycleSevenData

/-- First row of the `7 × 7` Laplacian matrix of `C_7^2` (L206). -/
def c72LapRow : Fin 7 → ℝ := ![4, -1, -1, 0, 0, -1, -1]

theorem c72LapRow_def : c72LapRow = ![4, -1, -1, 0, 0, -1, -1] := by rfl

@[simp, grind =]
theorem c72LapRow_apply (i : Fin 7) :
    c72LapRow i = (![4, -1, -1, 0, 0, -1, -1] : Fin 7 → ℝ) i := by rfl

/-- First row of the `7 × 7` Moore–Penrose pseudoinverse `P` of `C_7^2` (L219). -/
noncomputable def c72PinvFirstRow : Fin 7 → ℝ :=
  ![18 / 91, -1 / 91, -2 / 91, -6 / 91, -6 / 91, -2 / 91, -1 / 91]

theorem c72PinvFirstRow_def :
    c72PinvFirstRow = ![18 / 91, -1 / 91, -2 / 91, -6 / 91, -6 / 91, -2 / 91, -1 / 91] := by rfl

@[simp, grind =]
theorem c72PinvFirstRow_apply (i : Fin 7) :
    c72PinvFirstRow i =
      (![18 / 91, -1 / 91, -2 / 91, -6 / 91, -6 / 91, -2 / 91, -1 / 91] : Fin 7 → ℝ) i := by
  rfl

/-- First generator divisor `ḡ₁ = (-10, 1, 1, 3, 2, 3, 0)` on `C_7^2` (L200). -/
def c72Gen1 : degZeroDivisors (Fin 7) :=
  ⟨![-10, 1, 1, 3, 2, 3, 0], mem_degZeroDivisors_iff.mpr (by rw [divisorDeg_def]; decide)⟩

theorem c72Gen1_def : c72Gen1.1 = ![-10, 1, 1, 3, 2, 3, 0] := by rfl

@[simp, grind =]
theorem c72Gen1_apply (i : Fin 7) :
    c72Gen1.1 i = (![-10, 1, 1, 3, 2, 3, 0] : Fin 7 → ℤ) i := by rfl

/-- Second generator divisor `ḡ₂ = (-13, 3, 1, 3, 3, 1, 2)` on `C_7^2` (L201). -/
def c72Gen2 : degZeroDivisors (Fin 7) :=
  ⟨![-13, 3, 1, 3, 3, 1, 2], mem_degZeroDivisors_iff.mpr (by rw [divisorDeg_def]; decide)⟩

theorem c72Gen2_def : c72Gen2.1 = ![-13, 3, 1, 3, 3, 1, 2] := by rfl

@[simp, grind =]
theorem c72Gen2_apply (i : Fin 7) :
    c72Gen2.1 i = (![-13, 3, 1, 3, 3, 1, 2] : Fin 7 → ℤ) i := by rfl

/-- First DLP divisor `c̄₁ = (-12, 3, 3, 0, 3, 3, 0)` on `C_7^2` (L230). -/
def c72Div1 : degZeroDivisors (Fin 7) :=
  ⟨![-12, 3, 3, 0, 3, 3, 0], mem_degZeroDivisors_iff.mpr (by rw [divisorDeg_def]; decide)⟩

theorem c72Div1_def : c72Div1.1 = ![-12, 3, 3, 0, 3, 3, 0] := by rfl

@[simp, grind =]
theorem c72Div1_apply (i : Fin 7) :
    c72Div1.1 i = (![-12, 3, 3, 0, 3, 3, 0] : Fin 7 → ℤ) i := by rfl

/-- Second DLP divisor `c̄₂ = (-14, 3, 3, 3, 3, 1, 1)` on `C_7^2` (L231). -/
def c72Div2 : degZeroDivisors (Fin 7) :=
  ⟨![-14, 3, 3, 3, 3, 1, 1], mem_degZeroDivisors_iff.mpr (by rw [divisorDeg_def]; decide)⟩

theorem c72Div2_def : c72Div2.1 = ![-14, 3, 3, 3, 3, 1, 1] := by rfl

@[simp, grind =]
theorem c72Div2_apply (i : Fin 7) :
    c72Div2.1 i = (![-14, 3, 3, 3, 3, 1, 1] : Fin 7 → ℤ) i := by rfl

end SquareCycleSevenData

/-! ### 2. Section 3 Worked Example (`W_7`, Figure 2, L339–374) -/

section WheelSevenData

/-- Equivalence between `Fin 8` (Figure 2 vertex labels `0..7` where `0` is hub and `1..7` form
the rim) and `Option (Fin 7)` (vertex set of `SimpleGraph.wheelGraph 7`). -/
def w7IndexEquiv : Fin 8 ≃ Option (Fin 7) where
  toFun k := if hk : k.1 = 0 then none else some ⟨k.1 - 1, by omega⟩
  invFun
    | none => 0
    | some j => ⟨j.1 + 1, by omega⟩
  left_inv k := by
    by_cases hk : k.1 = 0
    · ext; simp [hk]
    · ext; simp [hk]; omega
  right_inv x := by
    cases x with
    | none => simp
    | some j => simp

@[simp, grind =]
theorem w7IndexEquiv_zero : w7IndexEquiv 0 = none := by rfl

@[simp, grind =]
theorem w7IndexEquiv_succ (j : Fin 7) : w7IndexEquiv j.succ = some j := by
  simp [w7IndexEquiv]

@[simp, grind =]
theorem w7IndexEquiv_symm_none : w7IndexEquiv.symm none = 0 := by rfl

@[simp, grind =]
theorem w7IndexEquiv_symm_some (j : Fin 7) : w7IndexEquiv.symm (some j) = j.succ := by
  ext; rfl

/-- Explicit `8 × 8` Laplacian matrix of `W_7` printed in L340–349. -/
def w7LapMatrix : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of ![![7, -1, -1, -1, -1, -1, -1, -1],
    ![-1, 3, -1, 0, 0, 0, 0, -1],
    ![-1, -1, 3, -1, 0, 0, 0, 0],
    ![-1, 0, -1, 3, -1, 0, 0, 0],
    ![-1, 0, 0, -1, 3, -1, 0, 0],
    ![-1, 0, 0, 0, -1, 3, -1, 0],
    ![-1, 0, 0, 0, 0, -1, 3, -1],
    ![-1, -1, 0, 0, 0, 0, -1, 3]]

theorem w7LapMatrix_def :
    w7LapMatrix = Matrix.of ![![7, -1, -1, -1, -1, -1, -1, -1],
      ![-1, 3, -1, 0, 0, 0, 0, -1],
      ![-1, -1, 3, -1, 0, 0, 0, 0],
      ![-1, 0, -1, 3, -1, 0, 0, 0],
      ![-1, 0, 0, -1, 3, -1, 0, 0],
      ![-1, 0, 0, 0, -1, 3, -1, 0],
      ![-1, 0, 0, 0, 0, -1, 3, -1],
      ![-1, -1, 0, 0, 0, 0, -1, 3]] := by rfl

/-- Explicit `8 × 8` Moore–Penrose pseudoinverse `P` of `W_7` printed in L354–363. -/
noncomputable def w7PinvMatrix : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of ![![7 / 64, -1 / 64, -1 / 64, -1 / 64, -1 / 64, -1 / 64, -1 / 64, -1 / 64],
    ![-1 / 64, 571 / 1856, 59 / 1856, -133 / 1856, -197 / 1856, -197 / 1856, -133 / 1856,
      59 / 1856],
    ![-1 / 64, 59 / 1856, 571 / 1856, 59 / 1856, -133 / 1856, -197 / 1856, -197 / 1856,
      -133 / 1856],
    ![-1 / 64, -133 / 1856, 59 / 1856, 571 / 1856, 59 / 1856, -133 / 1856, -197 / 1856,
      -197 / 1856],
    ![-1 / 64, -197 / 1856, -133 / 1856, 59 / 1856, 571 / 1856, 59 / 1856, -133 / 1856,
      -197 / 1856],
    ![-1 / 64, -197 / 1856, -197 / 1856, -133 / 1856, 59 / 1856, 571 / 1856, 59 / 1856,
      -133 / 1856],
    ![-1 / 64, -133 / 1856, -197 / 1856, -197 / 1856, -133 / 1856, 59 / 1856, 571 / 1856,
      59 / 1856],
    ![-1 / 64, 59 / 1856, -133 / 1856, -197 / 1856, -197 / 1856, -133 / 1856, 59 / 1856,
      571 / 1856]]

theorem w7PinvMatrix_def :
    w7PinvMatrix =
      Matrix.of ![![7 / 64, -1 / 64, -1 / 64, -1 / 64, -1 / 64, -1 / 64, -1 / 64, -1 / 64],
        ![-1 / 64, 571 / 1856, 59 / 1856, -133 / 1856, -197 / 1856, -197 / 1856, -133 / 1856,
          59 / 1856],
        ![-1 / 64, 59 / 1856, 571 / 1856, 59 / 1856, -133 / 1856, -197 / 1856, -197 / 1856,
          -133 / 1856],
        ![-1 / 64, -133 / 1856, 59 / 1856, 571 / 1856, 59 / 1856, -133 / 1856, -197 / 1856,
          -197 / 1856],
        ![-1 / 64, -197 / 1856, -133 / 1856, 59 / 1856, 571 / 1856, 59 / 1856, -133 / 1856,
          -197 / 1856],
        ![-1 / 64, -197 / 1856, -197 / 1856, -133 / 1856, 59 / 1856, 571 / 1856, 59 / 1856,
          -133 / 1856],
        ![-1 / 64, -133 / 1856, -197 / 1856, -197 / 1856, -133 / 1856, 59 / 1856, 571 / 1856,
          59 / 1856],
        ![-1 / 64, 59 / 1856, -133 / 1856, -197 / 1856, -197 / 1856, -133 / 1856, 59 / 1856,
          571 / 1856]] := by rfl

/-- First rim generator `g₁ = (1, 2, 2, 2, 2, 2, 1)` on `W_7` (L367). -/
def w7Gen1Rim : Fin 7 → ℤ := ![1, 2, 2, 2, 2, 2, 1]

/-- Second rim generator `g₂ = (1, 1, 2, 2, 2, 2, 2)` on `W_7` (L367). -/
def w7Gen2Rim : Fin 7 → ℤ := ![1, 1, 2, 2, 2, 2, 2]

/-- Degree-zero divisor `ḡ₁ = (-12, 1, 2, 2, 2, 2, 2, 1)` on `Option (Fin 7)` (L372). -/
def w7Gen1Div : degZeroDivisors (Option (Fin 7)) :=
  ⟨fun x ↦ (![-12, 1, 2, 2, 2, 2, 2, 1] : Fin 8 → ℤ) (w7IndexEquiv.symm x),
    mem_degZeroDivisors_iff.mpr (by rw [divisorDeg_def, Fintype.sum_option]; decide)⟩

/-- Degree-zero divisor `ḡ₂ = (-12, 1, 1, 2, 2, 2, 2, 2)` on `Option (Fin 7)` (L372). -/
def w7Gen2Div : degZeroDivisors (Option (Fin 7)) :=
  ⟨fun x ↦ (![-12, 1, 1, 2, 2, 2, 2, 2] : Fin 8 → ℤ) (w7IndexEquiv.symm x),
    mem_degZeroDivisors_iff.mpr (by rw [divisorDeg_def, Fintype.sum_option]; decide)⟩

/-- Degree-zero divisor `c̄₁ = (-10, 2, 2, 2, 0, 2, 2, 0)` on `Option (Fin 7)` (L373). -/
def w7Div1 : degZeroDivisors (Option (Fin 7)) :=
  ⟨fun x ↦ (![-10, 2, 2, 2, 0, 2, 2, 0] : Fin 8 → ℤ) (w7IndexEquiv.symm x),
    mem_degZeroDivisors_iff.mpr (by rw [divisorDeg_def, Fintype.sum_option]; decide)⟩

/-- Degree-zero divisor `c̄₂ = (-12, 2, 2, 2, 1, 2, 2, 1)` on `Option (Fin 7)` (L373). -/
def w7Div2 : degZeroDivisors (Option (Fin 7)) :=
  ⟨fun x ↦ (![-12, 2, 2, 2, 1, 2, 2, 1] : Fin 8 → ℤ) (w7IndexEquiv.symm x),
    mem_degZeroDivisors_iff.mpr (by rw [divisorDeg_def, Fintype.sum_option]; decide)⟩

@[simp, grind =]
theorem w7Gen1Rim_apply (i : Fin 7) :
    w7Gen1Rim i = (![1, 2, 2, 2, 2, 2, 1] : Fin 7 → ℤ) i := by rfl

@[simp, grind =]
theorem w7Gen2Rim_apply (i : Fin 7) :
    w7Gen2Rim i = (![1, 1, 2, 2, 2, 2, 2] : Fin 7 → ℤ) i := by rfl

@[simp, grind =]
theorem w7Gen1Div_apply (x : Option (Fin 7)) :
    w7Gen1Div.1 x = (![-12, 1, 2, 2, 2, 2, 2, 1] : Fin 8 → ℤ) (w7IndexEquiv.symm x) := by rfl

@[simp, grind =]
theorem w7Gen2Div_apply (x : Option (Fin 7)) :
    w7Gen2Div.1 x = (![-12, 1, 1, 2, 2, 2, 2, 2] : Fin 8 → ℤ) (w7IndexEquiv.symm x) := by rfl

@[simp, grind =]
theorem w7Div1_apply (x : Option (Fin 7)) :
    w7Div1.1 x = (![-10, 2, 2, 2, 0, 2, 2, 0] : Fin 8 → ℤ) (w7IndexEquiv.symm x) := by rfl

@[simp, grind =]
theorem w7Div2_apply (x : Option (Fin 7)) :
    w7Div2.1 x = (![-12, 2, 2, 2, 1, 2, 2, 1] : Fin 8 → ℤ) (w7IndexEquiv.symm x) := by rfl

end WheelSevenData

/-! ### 3. Section 4 Worked Example (`B_{(3,7,10)}`, Figure 3, L489–568) -/

section Banana3710Data

/-- Subdivision lengths `(3, 7, 10)` for `B_{(3,7,10)}` (Figure 3, L531). -/
def banana3710Lengths : Fin 3 → ℕ := ![3, 7, 10]

theorem banana3710Lengths_def : banana3710Lengths = ![3, 7, 10] := by rfl

@[simp, grind =]
theorem banana3710Lengths_zero : banana3710Lengths 0 = 3 := by rfl

@[simp, grind =]
theorem banana3710Lengths_one : banana3710Lengths 1 = 7 := by rfl

@[simp, grind =]
theorem banana3710Lengths_two : banana3710Lengths 2 = 10 := by rfl

theorem banana3710_pos : ∀ i : Fin 3, 0 < banana3710Lengths i := by
  intro i; fin_cases i <;> decide

/-- Exact bijection between Figure 3's vertex numbering `Fin 19` (`0..18`, L489–507) and
`BananaVertex banana3710Lengths`:
`0 ↦ v₀`, `1 ↦ v₁`, `{2, 3}` = branch `0` (`s₀ = 3`), `{4..9}` = branch `1` (`s₁ = 7`),
`{10..18}` = branch `2` (`s₂ = 10`). -/
def banana3710VertexEquiv : Fin 19 ≃ BananaVertex banana3710Lengths where
  toFun k :=
    if hk0 : k.1 = 0 then bananaPoleZero banana3710Lengths
    else if hk1 : k.1 = 1 then bananaPoleOne banana3710Lengths
    else if hk2 : k.1 < 4 then
      bananaBranchVertex banana3710Lengths 0 ⟨k.1 - 2, by rw [banana3710Lengths_zero]; omega⟩
    else if hk3 : k.1 < 10 then
      bananaBranchVertex banana3710Lengths 1 ⟨k.1 - 4, by rw [banana3710Lengths_one]; omega⟩
    else bananaBranchVertex banana3710Lengths 2 ⟨k.1 - 10, by rw [banana3710Lengths_two]; omega⟩
  invFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inr ⟨0, l⟩ =>
      ⟨l.1 + 2, by have h0 := banana3710Lengths_zero; have hl := l.2; omega⟩
    | Sum.inr ⟨1, l⟩ =>
      ⟨l.1 + 4, by have h1 := banana3710Lengths_one; have hl := l.2; omega⟩
    | Sum.inr ⟨2, l⟩ =>
      ⟨l.1 + 10, by have h2 := banana3710Lengths_two; have hl := l.2; omega⟩
  left_inv k := by
    fin_cases k <;> simp [bananaPoleZero_def, bananaPoleOne_def, bananaBranchVertex_def]
  right_inv v := by
    rcases v with x | ⟨i, l⟩
    · fin_cases x <;> simp [bananaPoleZero_def, bananaPoleOne_def]
    · fin_cases i
      · rcases l with ⟨l, hl⟩
        have hl' : l < 3 - 1 := hl
        interval_cases l <;> simp [bananaBranchVertex_def]
      · rcases l with ⟨l, hl⟩
        have hl' : l < 7 - 1 := hl
        interval_cases l <;> simp [bananaBranchVertex_def]
      · rcases l with ⟨l, hl⟩
        have hl' : l < 10 - 1 := hl
        interval_cases l <;> simp [bananaBranchVertex_def]

@[simp, grind =]
theorem banana3710VertexEquiv_zero :
    banana3710VertexEquiv 0 = bananaPoleZero banana3710Lengths := by rfl

@[simp, grind =]
theorem banana3710VertexEquiv_one :
    banana3710VertexEquiv 1 = bananaPoleOne banana3710Lengths := by rfl

@[simp, grind =]
theorem banana3710VertexEquiv_symm_poleZero :
    banana3710VertexEquiv.symm (bananaPoleZero banana3710Lengths) = 0 := by
  rw [bananaPoleZero_def]; rfl

@[simp, grind =]
theorem banana3710VertexEquiv_symm_poleOne :
    banana3710VertexEquiv.symm (bananaPoleOne banana3710Lengths) = 1 := by
  rw [bananaPoleOne_def]; rfl

theorem banana3710VertexEquiv_apply (k : Fin 19) :
    banana3710VertexEquiv k =
      if k.1 = 0 then bananaPoleZero banana3710Lengths
      else if k.1 = 1 then bananaPoleOne banana3710Lengths
      else if hk2 : k.1 < 4 then
        bananaBranchVertex banana3710Lengths 0 ⟨k.1 - 2, by rw [banana3710Lengths_zero]; omega⟩
      else if hk3 : k.1 < 10 then
        bananaBranchVertex banana3710Lengths 1 ⟨k.1 - 4, by rw [banana3710Lengths_one]; omega⟩
      else
        bananaBranchVertex banana3710Lengths 2
          ⟨k.1 - 10, by rw [banana3710Lengths_two]; omega⟩ := by
  rfl

theorem banana3710VertexEquiv_branch0 {k : Fin 19} (hk0 : 2 ≤ k.1) (hk1 : k.1 < 4) :
    banana3710VertexEquiv k =
      bananaBranchVertex banana3710Lengths 0 ⟨k.1 - 2, by rw [banana3710Lengths_zero]; omega⟩ := by
  rw [banana3710VertexEquiv_apply]
  split_ifs <;> first | rfl | omega

theorem banana3710VertexEquiv_branch1 {k : Fin 19} (hk0 : 4 ≤ k.1) (hk1 : k.1 < 10) :
    banana3710VertexEquiv k =
      bananaBranchVertex banana3710Lengths 1 ⟨k.1 - 4, by rw [banana3710Lengths_one]; omega⟩ := by
  rw [banana3710VertexEquiv_apply]
  split_ifs <;> first | rfl | omega

theorem banana3710VertexEquiv_branch2 {k : Fin 19} (hk0 : 10 ≤ k.1) :
    banana3710VertexEquiv k =
      bananaBranchVertex banana3710Lengths 2 ⟨k.1 - 10, by rw [banana3710Lengths_two]; omega⟩ := by
  rw [banana3710VertexEquiv_apply]
  split_ifs <;> first | rfl | omega

@[simp, grind =]
theorem banana3710VertexEquiv_symm_branch0 (k : Fin (banana3710Lengths 0 - 1)) :
    banana3710VertexEquiv.symm (bananaBranchVertex banana3710Lengths 0 k) =
      ⟨k.1 + 2, by have h0 := banana3710Lengths_zero; have hk := k.2; omega⟩ := by
  rw [bananaBranchVertex_def]; rfl

@[simp, grind =]
theorem banana3710VertexEquiv_symm_branch1 (k : Fin (banana3710Lengths 1 - 1)) :
    banana3710VertexEquiv.symm (bananaBranchVertex banana3710Lengths 1 k) =
      ⟨k.1 + 4, by have h1 := banana3710Lengths_one; have hk := k.2; omega⟩ := by
  rw [bananaBranchVertex_def]; rfl

@[simp, grind =]
theorem banana3710VertexEquiv_symm_branch2 (k : Fin (banana3710Lengths 2 - 1)) :
    banana3710VertexEquiv.symm (bananaBranchVertex banana3710Lengths 2 k) =
      ⟨k.1 + 10, by have h2 := banana3710Lengths_two; have hk := k.2; omega⟩ := by
  rw [bananaBranchVertex_def]; rfl

private def liftFin19ToNonSink (v : Fin 19 → ℤ) :
    NonSink (subdividedBananaGraph banana3710Lengths banana3710_pos)
      (bananaSink banana3710Lengths banana3710_pos) → ℤ :=
  fun x ↦ v (banana3710VertexEquiv.symm x.1.1)

/-- Printed first divisor `c̄₁` on `B_{(3,7,10)}` (L551), having `0` at vertices `9` and `12`. -/
def banana3710PrintedDiv1 :
    NonSink (subdividedBananaGraph banana3710Lengths banana3710_pos)
      (bananaSink banana3710Lengths banana3710_pos) → ℤ :=
  liftFin19ToNonSink ![2, -17, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1]

/-- Printed second divisor `c̄₂` on `B_{(3,7,10)}` (L552), having `0` at vertices `6` and `16`. -/
def banana3710PrintedDiv2 :
    NonSink (subdividedBananaGraph banana3710Lengths banana3710_pos)
      (bananaSink banana3710Lengths banana3710_pos) → ℤ :=
  liftFin19ToNonSink ![2, -17, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1]

/-- Repaired first divisor `c̄₁'` on `B_{(3,7,10)}` with zeros at vertices `7` and `15`, satisfying
`⟨D, c̄₁'⟩ = 95 / 121`. -/
def banana3710RepairedDiv1 :
    NonSink (subdividedBananaGraph banana3710Lengths banana3710_pos)
      (bananaSink banana3710Lengths banana3710_pos) → ℤ :=
  liftFin19ToNonSink ![2, -17, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1]

/-- Repaired second divisor `c̄₂'` on `B_{(3,7,10)}` with zeros at vertices `8` and `12`, satisfying
`⟨D, c̄₂'⟩ = 62 / 121` and `100 • [c̄₁'] = [c̄₂']`. -/
def banana3710RepairedDiv2 :
    NonSink (subdividedBananaGraph banana3710Lengths banana3710_pos)
      (bananaSink banana3710Lengths banana3710_pos) → ℤ :=
  liftFin19ToNonSink ![2, -17, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1]

@[simp, grind =]
theorem banana3710PrintedDiv1_apply
    (x : NonSink (subdividedBananaGraph banana3710Lengths banana3710_pos)
      (bananaSink banana3710Lengths banana3710_pos)) :
    banana3710PrintedDiv1 x =
      (![2, -17, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1] : Fin 19 → ℤ)
        (banana3710VertexEquiv.symm x.1.1) := by rfl

@[simp, grind =]
theorem banana3710PrintedDiv2_apply
    (x : NonSink (subdividedBananaGraph banana3710Lengths banana3710_pos)
      (bananaSink banana3710Lengths banana3710_pos)) :
    banana3710PrintedDiv2 x =
      (![2, -17, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1] : Fin 19 → ℤ)
        (banana3710VertexEquiv.symm x.1.1) := by rfl

@[simp, grind =]
theorem banana3710RepairedDiv1_apply
    (x : NonSink (subdividedBananaGraph banana3710Lengths banana3710_pos)
      (bananaSink banana3710Lengths banana3710_pos)) :
    banana3710RepairedDiv1 x =
      (![2, -17, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1] : Fin 19 → ℤ)
        (banana3710VertexEquiv.symm x.1.1) := by rfl

@[simp, grind =]
theorem banana3710RepairedDiv2_apply
    (x : NonSink (subdividedBananaGraph banana3710Lengths banana3710_pos)
      (bananaSink banana3710Lengths banana3710_pos)) :
    banana3710RepairedDiv2 x =
      (![2, -17, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1] : Fin 19 → ℤ)
        (banana3710VertexEquiv.symm x.1.1) := by rfl

end Banana3710Data

end Papers.arxiv_2011_08296
