module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey A. Hogan and Joseph D. Lakey, "Some adjacency-invariant spaces on products of short
cycles", arXiv:2012.11752, https://arxiv.org/abs/2012.11752v1. Original paper copyright (c) 2020
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2012_11752.Operators

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Commutator Locality (Lemma 1) and Discrete Fourier Characters on $\mathcal{C}_m^N$

This module formalizes the remaining operator-algebraic foundations from Section 2 of
Hogan–Lakey (`arXiv:2012.11752`):

1. **Coordinatewise commutator splitting and Lemma 1**:
   Off-coordinate two-step paths cancel identically in `C = A_- A_+ - A_+ A_-`, decomposing
   `(C f)(v) = ∑_{k : Fin N} coordComm1D k f v`. Consequently, `C` applied to the vertex indicator
   `1_v` vanishes at every vertex `w` with `levelVec m N v ≠ levelVec m N w` and whenever `w`
   differs from `v` in two distinct coordinates.
2. **Discrete Fourier characters and eigenvalues**:
   For $k \in (\mathbb{Z}_m)^N$, the Fourier character
   `dftChar m N k v = exp(2πi ∑_j k_j v_j / m)` is an eigenvector of the adjacency operator `A`
   with eigenvalue `2 ∑_j cos(2π k_j / m)` and of the graph Laplacian `L = 2N · I - A` with
   eigenvalue `2N - 2 ∑_j cos(2π k_j / m)`.

## Main declarations

- **Commutator decomposition and locality (Lemma 1)**:
  - `Papers.arxiv_2012_11752.coordComm1D`, `Papers.arxiv_2012_11752.coordComm1D_def`,
    `Papers.arxiv_2012_11752.commOp_apply_eq_sum_coord`,
    `Papers.arxiv_2012_11752.commOp_indicator_eq_zero_of_levelVec_ne`,
    `Papers.arxiv_2012_11752.commOp_indicator_eq_zero_of_two_coords_ne`.
- **Discrete Fourier characters**:
  - `Papers.arxiv_2012_11752.dftChar`, `Papers.arxiv_2012_11752.dftChar_def`,
    `Papers.arxiv_2012_11752.adjOp_dftChar`, `Papers.arxiv_2012_11752.lapOp_dftChar`.

## Source correspondence

All references are to `hl_jfaa_2020.tex` (`arXiv:2012.11752`):
- Section 2, Lemma 1 (, lines 209–215):
  `coordComm1D`, `commOp_apply_eq_sum_coord`, `commOp_indicator_eq_zero_of_levelVec_ne`,
  `commOp_indicator_eq_zero_of_two_coords_ne`.
- Section 2 (lines 185–193): `dftChar`, `adjOp_dftChar`, `lapOp_dftChar`.

## Formalization Notes

Line 186 states the $N = 1$ Laplacian eigenvalue for $E_k$ as $2\cos(2\pi k / N)$ rather than
$2 - 2\cos(2\pi k / m)$ for $L = 2I - A$. `lapOp_dftChar` establishes the exact general eigenvalue
$2N - 2\sum_{j=1}^N \cos(2\pi k_j / m)$ on $\mathcal{C}_m^N$ ($m \ge 3$).
-/

public section

namespace Papers.arxiv_2012_11752

open Finset SimpleGraph

/-! ### 1. Commutator Coordinate Decomposition and Locality (Lemma 1) -/

section Commutator

/-- The one-dimensional commutator contribution at coordinate `k` for `(A_- A_+ - A_+ A_-) f v`. -/
def coordComm1D {m N : ℕ} (k : Fin N) (f : (Fin N → ZMod m) → ℂ)
    (v : Fin N → ZMod m) : ℂ :=
  (∑ b₁ : Bool, ∑ b₂ : Bool,
    if coordLevel m (v k) < coordLevel m (v k + signStep m b₁) ∧
       coordLevel m (v k + signStep m b₁ + signStep m b₂) <
         coordLevel m (v k + signStep m b₁) then
      f (v + Pi.single k (signStep m b₁ + signStep m b₂))
    else 0) -
  (∑ b₂ : Bool, ∑ b₁ : Bool,
    if coordLevel m (v k + signStep m b₂) < coordLevel m (v k) ∧
       coordLevel m (v k + signStep m b₂) <
         coordLevel m (v k + signStep m b₂ + signStep m b₁) then
      f (v + Pi.single k (signStep m b₂ + signStep m b₁))
    else 0)

theorem coordComm1D_def {m N : ℕ} (k : Fin N) (f : (Fin N → ZMod m) → ℂ)
    (v : Fin N → ZMod m) :
    coordComm1D k f v =
      (∑ b₁ : Bool, ∑ b₂ : Bool,
        if coordLevel m (v k) < coordLevel m (v k + signStep m b₁) ∧
           coordLevel m (v k + signStep m b₁ + signStep m b₂) <
             coordLevel m (v k + signStep m b₁) then
          f (v + Pi.single k (signStep m b₁ + signStep m b₂))
        else 0) -
      (∑ b₂ : Bool, ∑ b₁ : Bool,
        if coordLevel m (v k + signStep m b₂) < coordLevel m (v k) ∧
           coordLevel m (v k + signStep m b₂) <
             coordLevel m (v k + signStep m b₂ + signStep m b₁) then
          f (v + Pi.single k (signStep m b₂ + signStep m b₁))
        else 0) := by rfl

/-- The commutator `C = A_- A_+ - A_+ A_-` splits as a sum of one-dimensional coordinatewise
commutators because all off-coordinate two-step paths cancel identically. -/
theorem commOp_apply_eq_sum_coord {m N : ℕ} [NeZero m] (hm : 3 ≤ m)
    (f : (Fin N → ZMod m) → ℂ) (v : Fin N → ZMod m) :
    commOp m N f v = ∑ k : Fin N, coordComm1D k f v := by
  rw [commOp_apply, innerAdjOp_apply_coords hm, outerAdjOp_apply_coords hm]
  have h1 :
      (∑ j : Fin N, ∑ b₁ : Bool,
        if coordLevel m (v j) < coordLevel m (v j + signStep m b₁) then
          outerAdjOp m N f (v + Pi.single j (signStep m b₁))
        else 0) =
      ∑ j : Fin N, ∑ k : Fin N, ∑ b₁ : Bool, ∑ b₂ : Bool,
        if coordLevel m (v j) < coordLevel m (v j + signStep m b₁) ∧
           coordLevel m (((v + Pi.single j (signStep m b₁)) : Fin N → ZMod m) k + signStep m b₂) <
             coordLevel m (((v + Pi.single j (signStep m b₁)) : Fin N → ZMod m) k) then
          f (v + Pi.single j (signStep m b₁) + Pi.single k (signStep m b₂))
        else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      (∑ b₁ : Bool,
          if coordLevel m (v j) < coordLevel m (v j + signStep m b₁) then
            outerAdjOp m N f (v + Pi.single j (signStep m b₁))
          else 0)
        = ∑ b₁ : Bool, ∑ k : Fin N, ∑ b₂ : Bool,
            if coordLevel m (v j) < coordLevel m (v j + signStep m b₁) ∧
               coordLevel m
                   (((v + Pi.single j (signStep m b₁)) : Fin N → ZMod m) k + signStep m b₂) <
                 coordLevel m (((v + Pi.single j (signStep m b₁)) : Fin N → ZMod m) k) then
              f (v + Pi.single j (signStep m b₁) + Pi.single k (signStep m b₂))
            else 0 := by
          refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
          by_cases hcond : coordLevel m (v j) < coordLevel m (v j + signStep m b₁)
          · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hcond).elim), outerAdjOp_apply_coords hm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
            simp [hcond]
          · simp [hcond]
      _ = _ := by rw [Finset.sum_comm]
  have h2 :
      (∑ k : Fin N, ∑ b₂ : Bool,
        if coordLevel m (v k + signStep m b₂) < coordLevel m (v k) then
          innerAdjOp m N f (v + Pi.single k (signStep m b₂))
        else 0) =
      ∑ j : Fin N, ∑ k : Fin N, ∑ b₂ : Bool, ∑ b₁ : Bool,
        if coordLevel m (v k + signStep m b₂) < coordLevel m (v k) ∧
           coordLevel m (((v + Pi.single k (signStep m b₂)) : Fin N → ZMod m) j) <
             coordLevel m
               (((v + Pi.single k (signStep m b₂)) : Fin N → ZMod m) j + signStep m b₁) then
          f (v + Pi.single k (signStep m b₂) + Pi.single j (signStep m b₁))
        else 0 := by
    have h2' :
        (∑ k : Fin N, ∑ b₂ : Bool,
          if coordLevel m (v k + signStep m b₂) < coordLevel m (v k) then
            innerAdjOp m N f (v + Pi.single k (signStep m b₂))
          else 0) =
        ∑ k : Fin N, ∑ j : Fin N, ∑ b₂ : Bool, ∑ b₁ : Bool,
          if coordLevel m (v k + signStep m b₂) < coordLevel m (v k) ∧
             coordLevel m (((v + Pi.single k (signStep m b₂)) : Fin N → ZMod m) j) <
               coordLevel m
                 (((v + Pi.single k (signStep m b₂)) : Fin N → ZMod m) j + signStep m b₁) then
            f (v + Pi.single k (signStep m b₂) + Pi.single j (signStep m b₁))
          else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      calc
        (∑ b₂ : Bool,
            if coordLevel m (v k + signStep m b₂) < coordLevel m (v k) then
              innerAdjOp m N f (v + Pi.single k (signStep m b₂))
            else 0)
          = ∑ b₂ : Bool, ∑ j : Fin N, ∑ b₁ : Bool,
              if coordLevel m (v k + signStep m b₂) < coordLevel m (v k) ∧
                 coordLevel m (((v + Pi.single k (signStep m b₂)) : Fin N → ZMod m) j) <
                   coordLevel m
                     (((v + Pi.single k (signStep m b₂)) : Fin N → ZMod m) j + signStep m b₁) then
                f (v + Pi.single k (signStep m b₂) + Pi.single j (signStep m b₁))
              else 0 := by
            refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
            by_cases hcond : coordLevel m (v k + signStep m b₂) < coordLevel m (v k)
            · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hcond).elim), innerAdjOp_apply_coords hm]
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
              simp [hcond]
            · simp [hcond]
        _ = _ := by rw [Finset.sum_comm]
    rw [h2', Finset.sum_comm]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hoff :
      ∑ k ∈ Finset.univ.erase j,
        ((∑ b₁ : Bool, ∑ b₂ : Bool,
          if coordLevel m (v j) < coordLevel m (v j + signStep m b₁) ∧
             coordLevel m
                 (((v + Pi.single j (signStep m b₁)) : Fin N → ZMod m) k + signStep m b₂) <
               coordLevel m (((v + Pi.single j (signStep m b₁)) : Fin N → ZMod m) k) then
            f (v + Pi.single j (signStep m b₁) + Pi.single k (signStep m b₂))
          else 0) -
         (∑ b₂ : Bool, ∑ b₁ : Bool,
          if coordLevel m (v k + signStep m b₂) < coordLevel m (v k) ∧
             coordLevel m (((v + Pi.single k (signStep m b₂)) : Fin N → ZMod m) j) <
               coordLevel m
                 (((v + Pi.single k (signStep m b₂)) : Fin N → ZMod m) j + signStep m b₁) then
            f (v + Pi.single k (signStep m b₂) + Pi.single j (signStep m b₁))
          else 0)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have hjk : j ≠ k := hkj.symm
    rw [sub_eq_zero, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
    have hvk : ((v + Pi.single j (signStep m b₁)) : Fin N → ZMod m) k = v k := by
      simp [Pi.single_eq_of_ne hkj]
    have hvj : ((v + Pi.single k (signStep m b₂)) : Fin N → ZMod m) j = v j := by
      simp [Pi.single_eq_of_ne hjk]
    simp only [hvk, hvj, and_comm, add_right_comm v (Pi.single j (signStep m b₁))]
  rw [hoff, add_zero]
  simp only [coordComm1D, Pi.add_apply, Pi.single_eq_same, Pi.single_add, add_assoc]

/-- The commutator `C = A_- A_+ - A_+ A_-` applied to the unit vertex indicator
`w ↦ if w = v then 1 else 0` vanishes at every vertex `w` whose level vector differs from
that of `v`. -/
theorem commOp_indicator_eq_zero_of_levelVec_ne {m N : ℕ} [NeZero m] (hm : 3 ≤ m)
    {v w : Fin N → ZMod m} (hne : levelVec m N v ≠ levelVec m N w) :
    commOp m N (fun x ↦ if x = v then (1 : ℂ) else 0) w = 0 := by
  rw [commOp_apply_eq_sum_coord hm]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hterm1 : ∀ b₁ b₂ : Bool,
      (if coordLevel m (w k) < coordLevel m (w k + signStep m b₁) ∧
          coordLevel m (w k + signStep m b₁ + signStep m b₂) <
            coordLevel m (w k + signStep m b₁) then
        if w + Pi.single k (signStep m b₁ + signStep m b₂) = v then (1 : ℂ) else 0
      else 0) = 0 := by
    intro b₁ b₂
    split_ifs with hc hv
    · exfalso
      apply hne
      rw [← hv]
      ext j
      by_cases hjk : j = k
      · subst hjk
        simp only [levelVec_apply, Pi.add_apply, Pi.single_eq_same, ← add_assoc]
        have h1 : coordLevel m (w j + signStep m b₁) ≤ coordLevel m (w j) + 1 := by
          cases b₁
          · simpa [sub_eq_add_neg] using coordLevel_sub_one_le m (w j)
          · simpa using coordLevel_add_one_le m (w j)
        have h2 : coordLevel m (w j + signStep m b₁) ≤
            coordLevel m (w j + signStep m b₁ + signStep m b₂) + 1 := by
          cases b₂
          · simpa [sub_eq_add_neg] using
              coordLevel_le_sub_one_add m (w j + signStep m b₁)
          · simpa using
              coordLevel_le_add_one_add m (w j + signStep m b₁)
        omega
      · simp [Pi.single_eq_of_ne hjk]
    · rfl
    · rfl
  have hterm2 : ∀ b₂ b₁ : Bool,
      (if coordLevel m (w k + signStep m b₂) < coordLevel m (w k) ∧
          coordLevel m (w k + signStep m b₂) <
            coordLevel m (w k + signStep m b₂ + signStep m b₁) then
        if w + Pi.single k (signStep m b₂ + signStep m b₁) = v then (1 : ℂ) else 0
      else 0) = 0 := by
    intro b₂ b₁
    split_ifs with hc hv
    · exfalso
      apply hne
      rw [← hv]
      ext j
      by_cases hjk : j = k
      · subst hjk
        simp only [levelVec_apply, Pi.add_apply, Pi.single_eq_same, ← add_assoc]
        have h1 : coordLevel m (w j) ≤ coordLevel m (w j + signStep m b₂) + 1 := by
          cases b₂
          · simpa [sub_eq_add_neg] using coordLevel_le_sub_one_add m (w j)
          · simpa using coordLevel_le_add_one_add m (w j)
        have h2 : coordLevel m (w j + signStep m b₂ + signStep m b₁) ≤
            coordLevel m (w j + signStep m b₂) + 1 := by
          cases b₁
          · simpa [sub_eq_add_neg] using
              coordLevel_sub_one_le m (w j + signStep m b₂)
          · simpa using
              coordLevel_add_one_le m (w j + signStep m b₂)
        omega
      · simp [Pi.single_eq_of_ne hjk]
    · rfl
    · rfl
  simp only [coordComm1D]
  rw [Finset.sum_eq_zero (fun b₁ _ ↦ Finset.sum_eq_zero (fun b₂ _ ↦ hterm1 b₁ b₂)),
    Finset.sum_eq_zero (fun b₂ _ ↦ Finset.sum_eq_zero (fun b₁ _ ↦ hterm2 b₂ b₁)),
    sub_self]

/-- Off-coordinate cancellation for the commutator `C`: if `v` and `w` differ in two
distinct coordinates `j ≠ k`, then `(C 1_v)(w) = 0` (i.e. `(A_- A_+ 1_v)(w) = (A_+ A_- 1_v)(w)`). -/
theorem commOp_indicator_eq_zero_of_two_coords_ne {m N : ℕ} [NeZero m] (hm : 3 ≤ m)
    {v w : Fin N → ZMod m} {j k : Fin N} (hjk : j ≠ k) (hj : w j ≠ v j) (hk : w k ≠ v k) :
    commOp m N (fun x ↦ if x = v then (1 : ℂ) else 0) w = 0 := by
  rw [commOp_apply_eq_sum_coord hm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hne_single : ∀ c : ZMod m, w + Pi.single i c ≠ v := by
    intro c heq
    by_cases hij : i = j
    · subst hij
      apply hk
      have h := congrFun heq k
      simpa [Pi.single_eq_of_ne hjk.symm] using h
    · apply hj
      have h := congrFun heq j
      simpa [Pi.single_eq_of_ne (Ne.symm hij)] using h
  simp [coordComm1D, hne_single]

end Commutator

/-! ### 2. Discrete Fourier Characters and Eigenvalues on `C_m^N` -/

section Fourier

/-- The discrete Fourier character `E_k(v) = exp(2πi ⟨k, v⟩ / m)` on `(ZMod m)^N` (`m ≠ 0`). -/
noncomputable def dftChar (m N : ℕ) (k : Fin N → ZMod m)
    (v : Fin N → ZMod m) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (∑ j : Fin N, ((k j).val * (v j).val : ℂ)) / m)

theorem dftChar_def (m N : ℕ) (k v : Fin N → ZMod m) :
    dftChar m N k v =
      Complex.exp (2 * Real.pi * Complex.I * (∑ j : Fin N, ((k j).val * (v j).val : ℂ)) / m) := by
  rfl

private theorem exp_two_pi_I_zmod_add (m : ℕ) [NeZero m] (a x y : ZMod m) :
    Complex.exp (2 * Real.pi * Complex.I * ((a.val * (x + y).val : ℂ)) / m) =
      Complex.exp (2 * Real.pi * Complex.I * ((a.val * x.val : ℂ)) / m) *
      Complex.exp (2 * Real.pi * Complex.I * ((a.val * y.val : ℂ)) / m) := by
  rw [← Complex.exp_add]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hmod : (x + y).val = (x.val + y.val) % m := ZMod.val_add x y
  have hdiv : ((x + y).val : ℂ) - ((x.val : ℂ) + (y.val : ℂ)) =
      -(m : ℂ) * (((x.val + y.val) / m : ℕ) : ℂ) := by
    have hnat := Nat.mod_add_div (x.val + y.val) m
    rw [← hmod] at hnat
    have hcast : (((x + y).val + m * ((x.val + y.val) / m) : ℕ) : ℂ) =
        ((x.val + y.val : ℕ) : ℂ) := by exact_mod_cast hnat
    push_cast at hcast
    linear_combination hcast
  have hdiff :
      2 * Real.pi * Complex.I * (a.val * (x + y).val : ℂ) / m -
      (2 * Real.pi * Complex.I * (a.val * x.val : ℂ) / m +
       2 * Real.pi * Complex.I * (a.val * y.val : ℂ) / m) =
      ((-((a.val * ((x.val + y.val) / m) : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hmul :
        (a.val : ℂ) * ((x + y).val : ℂ) - ((a.val : ℂ) * (x.val : ℂ) + (a.val : ℂ) * (y.val : ℂ)) =
          -(m : ℂ) * ((a.val : ℂ) * (((x.val + y.val) / m : ℕ) : ℂ)) := by
      calc (a.val : ℂ) * ((x + y).val : ℂ) - ((a.val : ℂ) * (x.val : ℂ) + (a.val : ℂ) * (y.val : ℂ))
          = (a.val : ℂ) * (((x + y).val : ℂ) - ((x.val : ℂ) + (y.val : ℂ))) := by ring
        _ = (a.val : ℂ) * (-(m : ℂ) * (((x.val + y.val) / m : ℕ) : ℂ)) := by rw [hdiv]
        _ = -(m : ℂ) * ((a.val : ℂ) * (((x.val + y.val) / m : ℕ) : ℂ)) := by ring
    have hlhs :
        2 * Real.pi * Complex.I * (a.val * (x + y).val : ℂ) / m -
          (2 * Real.pi * Complex.I * (a.val * x.val : ℂ) / m +
           2 * Real.pi * Complex.I * (a.val * y.val : ℂ) / m) =
        (2 * Real.pi * Complex.I * ((a.val : ℂ) * ((x + y).val : ℂ) -
          ((a.val : ℂ) * (x.val : ℂ) + (a.val : ℂ) * (y.val : ℂ)))) / m := by ring
    rw [hlhs, hmul, Int.cast_neg, Int.cast_natCast, Nat.cast_mul]
    field_simp [hm0]
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-((a.val * ((x.val + y.val) / m) : ℕ) : ℤ), by simpa [sub_eq_iff_eq_add'] using hdiff⟩

private theorem dftChar_eq_prod (m N : ℕ) (k v : Fin N → ZMod m) :
    dftChar m N k v =
      ∏ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * ((k j).val * (v j).val : ℂ) / m) := by
  rw [dftChar, ← Complex.exp_sum]
  congr 1
  rw [Finset.mul_sum, Finset.sum_div]

private theorem dftChar_add (m N : ℕ) [NeZero m] (k v w : Fin N → ZMod m) :
    dftChar m N k (v + w) = dftChar m N k v * dftChar m N k w := by
  simp only [dftChar_eq_prod, ← Finset.prod_mul_distrib, Pi.add_apply]
  exact Finset.prod_congr rfl fun j _ ↦ exp_two_pi_I_zmod_add m (k j) (v j) (w j)

private theorem dftChar_single_one_add_neg_one {m N : ℕ} [NeZero m] (hm : 3 ≤ m)
    (k : Fin N → ZMod m) (j : Fin N) :
    dftChar m N k (Pi.single j 1) + dftChar m N k (-Pi.single j 1) =
      2 * Complex.cos (2 * Real.pi * ((k j).val : ℂ) / m) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have h1 : (1 : ZMod m).val = 1 := ZMod.val_one'' (by omega : m ≠ 1)
  have h1ne : (1 : ZMod m) ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw [h1, ZMod.val_zero] at hv
    omega
  have hn1 : (-1 : ZMod m).val = m - 1 := by
    rw [ZMod.neg_val, ite_eq_right_iff.mpr (fun h ↦ (h1ne h).elim), h1]
  have hpos :
      dftChar m N k (Pi.single j 1) =
        Complex.exp (2 * Real.pi * ((k j).val : ℂ) / m * Complex.I) := by
    rw [dftChar]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, h1, Nat.cast_one, mul_one]; ring
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hneg :
      dftChar m N k (-Pi.single j 1) =
        Complex.exp (-(2 * Real.pi * ((k j).val : ℂ) / m) * Complex.I) := by
    rw [dftChar, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨((k j).val : ℤ), ?_⟩
    rw [Finset.sum_eq_single j]
    · simp only [Pi.neg_apply, Pi.single_eq_same, hn1, Nat.cast_sub (by omega : 1 ≤ m),
        Nat.cast_one, Int.cast_natCast]
      field_simp [hm0]
      ring
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [hpos, hneg, Complex.cos]
  ring

/-- Each Fourier character `E_k` is an eigenvector of the adjacency operator `A` on `C_m^N`
(`m ≥ 3`) with eigenvalue `2 ∑_j cos(2π k_j / m)`. -/
theorem adjOp_dftChar {m N : ℕ} [NeZero m] (hm : 3 ≤ m) (k : Fin N → ZMod m) :
    adjOp m N (dftChar m N k) =
      (∑ j : Fin N, (2 : ℂ) * Complex.cos (2 * Real.pi * ((k j).val : ℂ) / m)) •
        dftChar m N k := by
  ext v
  rw [adjOp_apply_coords hm, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sub_eq_add_neg, dftChar_add, dftChar_add, ← mul_add,
    dftChar_single_one_add_neg_one hm k j, mul_comm]

/-- Each Fourier character `E_k` is an eigenvector of the graph Laplacian `L = 2N · I - A`
on `C_m^N` (`m ≥ 3`) with eigenvalue `2N - 2 ∑_j cos(2π k_j / m)`. -/
theorem lapOp_dftChar {m N : ℕ} [NeZero m] (hm : 3 ≤ m) (k : Fin N → ZMod m) :
    lapOp m N (dftChar m N k) =
      (((2 * N : ℕ) : ℂ) -
        ∑ j : Fin N, (2 : ℂ) * Complex.cos (2 * Real.pi * ((k j).val : ℂ) / m)) •
        dftChar m N k := by
  rw [lapOp_eq_two_mul_sub_adjOp hm, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, adjOp_dftChar hm k, sub_smul]

end Fourier

end Papers.arxiv_2012_11752
