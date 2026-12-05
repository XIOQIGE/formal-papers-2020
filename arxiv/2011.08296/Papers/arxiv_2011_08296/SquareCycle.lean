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

public import PaperLib.Combinatorics.SimpleGraph.SquareCycle
public import PaperLib.LinearAlgebra.Matrix.CirculantMoorePenrose
public import Papers.arxiv_2011_08296.Defs
public import Papers.arxiv_2011_08296.MonodromyDLP

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 2: Discrete Logarithm Problem in Square Cycle Graphs (`C_n^2`)

Formalization of Section 2 (`DLP in square cycle graphs`, L90–250, Figure 1) of
`arXiv:2011.08296` (Dsupin–Tengely, 2020): parametric `C_n^2` structure and Hou–Woo–Chen
classification, Cline–Plemmons–Worm circulant pseudoinverse and eigenvalues `μ_j = 0 ↔ j = 0`,
parametric Shokrieh DLP reduction with CRT recovery, and the full `C_7^2` worked example including
Figure 1, explicit generators, all four monodromy pairings, Diophantine/CRT solutions
`x ≡ 20 [ZMOD 91]`, and deterministic sandpile stabilization `(20 • c₁)° = c₂`.
-/

public section

namespace Papers.arxiv_2011_08296

open Matrix SimpleGraph
open scoped ComplexOrder

/-! ### 1. Parametric Structure of `C_n^2` (`L91–92, L161–162`) -/

section ParametricSquareCycle

private lemma fin_val_one_of_five_le {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    (1 : Fin n).val = 1 := by
  rw [Fin.val_one' n]; exact Nat.mod_eq_of_lt (by omega)

private lemma fin_val_two_of_five_le {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    (2 : Fin n).val = 2 := by
  change 2 % n = 2; exact Nat.mod_eq_of_lt (by omega)

private lemma fin_val_neg_one_of_five_le {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    (-1 : Fin n).val = n - 1 := by
  rw [Fin.val_neg' 1, fin_val_one_of_five_le hn, Nat.mod_eq_of_lt (by omega)]

private lemma fin_val_neg_two_of_five_le {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    (-2 : Fin n).val = n - 2 := by
  rw [Fin.val_neg' 2, fin_val_two_of_five_le hn, Nat.mod_eq_of_lt (by omega)]

/-- Adjacency characterization in `C_n^2` (`n ≥ 5`): `u` is adjacent to `v` iff
`v = u ± 1` or `v = u ± 2` in `Fin n` (L92). -/
theorem squareCycle_adj_iff {n : ℕ} [NeZero n] (hn : 5 ≤ n) (u v : Fin n) :
    (squareCycleGraph n).Adj u v ↔
      v = u + 1 ∨ v = u + 2 ∨ v = u - 1 ∨ v = u - 2 := by
  have h1 := fin_val_one_of_five_le hn; have h2 := fin_val_two_of_five_le hn
  have hn1 := fin_val_neg_one_of_five_le hn; have hn2 := fin_val_neg_two_of_five_le hn
  have hne_add : ∀ a : Fin n, a.val ≠ 0 → u ≠ u + a := fun a ha h ↦ by
    have ha0 : a = 0 := by simpa using congrArg (· - u) h.symm
    exact ha (by rw [ha0, Fin.val_zero])
  rw [squareCycleGraph_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, (h | h) | (h | h)⟩
    · exact Or.inr <| Or.inr <| Or.inl (eq_sub_iff_add_eq.mpr (by rw [← h]; abel))
    · exact Or.inr <| Or.inr <| Or.inr (eq_sub_iff_add_eq.mpr (by rw [← h]; abel))
    · exact Or.inl (eq_add_of_sub_eq' h)
    · exact Or.inr <| Or.inl (eq_add_of_sub_eq' h)
  · rintro (h | h | h | h) <;> rw [h]
    · exact ⟨hne_add 1 (by omega), Or.inr (Or.inl (by abel))⟩
    · exact ⟨hne_add 2 (by omega), Or.inr (Or.inr (by abel))⟩
    · refine ⟨?_, Or.inl (Or.inl (by abel))⟩
      rw [sub_eq_add_neg]; exact hne_add (-1) (by omega)
    · refine ⟨?_, Or.inl (Or.inr (by abel))⟩
      rw [sub_eq_add_neg]; exact hne_add (-2) (by omega)

/-- For every `n ≥ 5`, `C_n^2` is connected. -/
theorem squareCycle_connected {n : ℕ} (hn : 5 ≤ n) : (squareCycleGraph n).Connected :=
  squareCycleGraph_connected (by omega)

/-- For every `n ≥ 5`, `C_n^2` is `4`-regular. -/
theorem squareCycle_isRegularOfDegree {n : ℕ} (hn : 5 ≤ n) :
    (squareCycleGraph n).IsRegularOfDegree 4 :=
  squareCycleGraph_isRegularOfDegree hn

/-- **Hou–Woo–Chen (2006)** specialization for `n ≥ 5` (L161–162):
`𝒮(C_n^2) ≃+ ℤ/(n, F_n)ℤ × ℤ/F_nℤ × ℤ/(n F_n / (n, F_n))ℤ`. -/
noncomputable def squareCycle_criticalGroupEquiv {n : ℕ} (hn : 5 ≤ n) :
    (squareCycleGraph n).criticalGroup ≃+
      ZMod (Nat.gcd n (Nat.fib n)) × ZMod (Nat.fib n) ×
        ZMod (n * Nat.fib n / Nat.gcd n (Nat.fib n)) :=
  squareCycleCriticalGroupEquiv hn

private def zmodOneProdEquiv {A : Type*} [AddCommGroup A] : ZMod 1 × A ≃+ A where
  toFun := Prod.snd
  invFun x := (0, x)
  left_inv _ := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private def zmodCastAddEquiv {a b : ℕ} (h : a = b) : ZMod a ≃+ ZMod b := by
  subst h; exact AddEquiv.refl _

/-- Two-factor form of Hou–Woo–Chen when `Nat.Coprime n (Nat.fib n)` (L161). -/
noncomputable def squareCycle_criticalGroupEquiv_coprime {n : ℕ} (hn : 5 ≤ n)
    (hcop : Nat.Coprime n (Nat.fib n)) :
    (squareCycleGraph n).criticalGroup ≃+ ZMod (Nat.fib n) × ZMod (n * Nat.fib n) := by
  have hgcd : Nat.gcd n (Nat.fib n) = 1 := hcop
  have hdiv : n * Nat.fib n / Nat.gcd n (Nat.fib n) = n * Nat.fib n := by
    rw [hgcd, Nat.div_one]
  exact (squareCycle_criticalGroupEquiv hn).trans
    ((AddEquiv.prodCongr (zmodCastAddEquiv hgcd)
      (AddEquiv.prodCongr (AddEquiv.refl _) (zmodCastAddEquiv hdiv))).trans zmodOneProdEquiv)

/-- Order of the sandpile group `𝒮(C_n^2)` for `n ≥ 5`: `n * F_n^2`. -/
theorem natCard_squareCycle_criticalGroup {n : ℕ} (hn : 5 ≤ n) :
    Nat.card (squareCycleGraph n).criticalGroup = n * (Nat.fib n) ^ 2 :=
  natCard_squareCycleCriticalGroup hn

/-- For every `n ≥ 5`, `𝒮(C_n^2)` is non-cyclic (L159). -/
theorem not_isAddCyclic_squareCycle_criticalGroup {n : ℕ} (hn : 5 ≤ n) :
    ¬ IsAddCyclic (squareCycleGraph n).criticalGroup :=
  not_isAddCyclic_squareCycleCriticalGroup hn

private lemma lapMatrix_squareCycleGraph_cast_eq {n : ℕ} (hn : 5 ≤ n) (R : Type*) [Ring R] :
    (squareCycleGraph n).lapMatrix R =
      Matrix.rowCirculant (fun j ↦ (squareCycleLapRow n j : R)) := by
  ext i j
  have hZ := congrFun (congrFun (lapMatrix_squareCycleGraph_eq hn) i) j
  simp only [squareCycleLapMatrix_def, Matrix.rowCirculant_apply] at hZ
  simp only [lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply, adjMatrix_apply,
    Matrix.rowCirculant_apply] at hZ ⊢
  have hcast := congrArg (Int.cast : ℤ → R) hZ.symm
  push_cast at hcast
  convert hcast.symm using 2

/-- Over `ℝ`, the Laplacian of `C_n^2` (`n ≥ 5`) is the circulant matrix
`Matrix.rowCirculant (fun j ↦ (squareCycleLapRow n j : ℝ))` (L162, L165–170). -/
theorem lapMatrix_squareCycleGraph_real_eq {n : ℕ} (hn : 5 ≤ n) :
    (squareCycleGraph n).lapMatrix ℝ =
      Matrix.rowCirculant (fun j ↦ (squareCycleLapRow n j : ℝ)) :=
  lapMatrix_squareCycleGraph_cast_eq hn ℝ

/-- Over `ℂ`, the Laplacian of `C_n^2` (`n ≥ 5`) is the circulant matrix
`Matrix.rowCirculant (fun j ↦ (squareCycleLapRow n j : ℂ))`. -/
theorem lapMatrix_squareCycleGraph_complex_eq {n : ℕ} (hn : 5 ≤ n) :
    (squareCycleGraph n).lapMatrix ℂ =
      Matrix.rowCirculant (fun j ↦ (squareCycleLapRow n j : ℂ)) :=
  lapMatrix_squareCycleGraph_cast_eq hn ℂ

end ParametricSquareCycle

/-! ### 2. Cline–Plemmons–Worm Specialization to `C_n^2` (`L162–193`) -/

section ClinePlemmonsWormSquareCycle

/-- **Cline–Plemmons–Worm specialization to `C_n^2` over `ℝ`** (`L162–193`): for `n ≥ 5`, any
primitive `n`-th root of unity `ω : ℂ` (`star ω = ω⁻¹`) and `lam : ℂ` (`lam ^ n = 1`,
`star lam = lam⁻¹`), the Moore–Penrose pseudoinverse of `(squareCycleGraph n).lapMatrix ℝ`
is row-circulant with first row `(circulantPinvFirstRow ... ω lam i).re`. -/
theorem pinv_lapMatrix_squareCycleGraph_real {n : ℕ} (hn : 5 ≤ n) {ω lam : ℂ}
    (hω : IsPrimitiveRoot ω n) (hlam : lam ^ n = 1) (hωs : star ω = ω⁻¹)
    (hlams : star lam = lam⁻¹) :
    ((squareCycleGraph n).lapMatrix ℝ).pinv =
      Matrix.rowCirculant (fun i ↦
        (Matrix.circulantPinvFirstRow (fun j ↦ (squareCycleLapRow n j : ℂ)) ω lam i).re) := by
  have : NeZero n := ⟨by omega⟩
  rw [lapMatrix_squareCycleGraph_real_eq hn, Matrix.pinv_rowCirculant_real _ hω hlam hωs hlams]
  rfl

/-- **Cline–Plemmons–Worm specialization to `C_n^2` over `ℂ`** (`L182–193`): for `n ≥ 5` and
`lam : ℂ` with `lam ^ n = 1`, `star lam = lam⁻¹`, using `ω = exp (2 * π * I / n)`. -/
theorem pinv_lapMatrix_squareCycleGraph_complex_of_root {n : ℕ} (hn : 5 ≤ n) {lam : ℂ}
    (hlam : lam ^ n = 1) (hlams : star lam = lam⁻¹) :
    ((squareCycleGraph n).lapMatrix ℂ).pinv =
      Matrix.rowCirculant
        (Matrix.circulantPinvFirstRow (fun j ↦ (squareCycleLapRow n j : ℂ))
          (Complex.exp (2 * Real.pi * Complex.I / n)) lam) := by
  have : NeZero n := ⟨by omega⟩
  rw [lapMatrix_squareCycleGraph_complex_eq hn]
  exact Matrix.pinv_rowCirculant_complex_of_root _ hlam hlams

/-- Canonical `ω = exp (2 * π * I / n)`, `lam = 1` specialization of
`pinv_lapMatrix_squareCycleGraph_real` (`L182–193`). -/
theorem pinv_lapMatrix_squareCycleGraph_real_exp {n : ℕ} (hn : 5 ≤ n) :
    ((squareCycleGraph n).lapMatrix ℝ).pinv =
      Matrix.rowCirculant (fun i ↦
        (Matrix.circulantPinvFirstRow (fun j ↦ (squareCycleLapRow n j : ℂ))
          (Complex.exp (2 * Real.pi * Complex.I / n)) 1 i).re) := by
  have : NeZero n := ⟨by omega⟩
  rw [lapMatrix_squareCycleGraph_real_eq hn, Matrix.pinv_rowCirculant_real_exp]
  rfl

/-- Closed-form trigonometric evaluation of the `j`-th circulant Laplacian eigenvalue `μ_j` of
`C_n^2` at `lam = 1` and `ω = exp (2 * π * I / n)` for `n ≥ 5`. -/
theorem squareCycle_circulantEigenvalue_eq {n : ℕ} (hn : 5 ≤ n) (j : Fin n) :
    (Matrix.circulantPoly (fun k ↦ (squareCycleLapRow n k : ℂ))).eval
        (1 * (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (j : ℕ)) =
      ((4 - 2 * Real.cos (2 * Real.pi * (j : ℝ) / n) -
        2 * Real.cos (4 * Real.pi * (j : ℝ) / n) : ℝ) : ℂ) := by
  have : NeZero n := ⟨by omega⟩
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  set ζ : ℂ := ω ^ (j : ℕ)
  have hωn : ω ^ n = 1 := (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).pow_eq_one
  have hζn : ζ ^ n = 1 := by
    dsimp only [ζ]; rw [← pow_mul, mul_comm (j : ℕ) n, pow_mul, hωn, one_pow]
  have h1 := fin_val_one_of_five_le hn; have h2 := fin_val_two_of_five_le hn
  have hn1 := fin_val_neg_one_of_five_le hn; have hn2 := fin_val_neg_two_of_five_le hn
  have hζ_inv : ζ ^ (n - 1) = ζ⁻¹ := eq_inv_of_mul_eq_one_right <| by
    rw [← pow_succ', show n - 1 + 1 = n by omega, hζn]
  have hζ_inv2 : ζ ^ (n - 2) = (ζ ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right <| by
    rw [← pow_add, show 2 + (n - 2) = n by omega, hζn]
  have heval : (Matrix.circulantPoly (fun k ↦ (squareCycleLapRow n k : ℂ))).eval (1 * ζ) =
      4 - (ζ + ζ⁻¹) - (ζ ^ 2 + (ζ ^ 2)⁻¹) := by
    rw [one_mul, Matrix.eval_circulantPoly]
    simp only [squareCycleLapRow_apply, Int.cast_sub, Int.cast_ite, Int.cast_ofNat,
      Int.cast_one, Int.cast_zero, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    change 4 * ζ ^ (0 : Fin n).val - 1 * ζ ^ (1 : Fin n).val - 1 * ζ ^ (-1 : Fin n).val -
        1 * ζ ^ (2 : Fin n).val - 1 * ζ ^ (-2 : Fin n).val =
      4 - (ζ + ζ⁻¹) - (ζ ^ 2 + (ζ ^ 2)⁻¹)
    rw [Fin.val_zero, h1, h2, hn1, hn2, pow_zero, pow_one, hζ_inv, hζ_inv2]; ring
  have hθ_eq : ζ = Complex.exp (((2 * Real.pi * (j : ℝ) / n : ℝ) : ℂ) * Complex.I) := by
    dsimp only [ζ, ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h2θ_eq : ζ ^ 2 = Complex.exp (((4 * Real.pi * (j : ℝ) / n : ℝ) : ℂ) * Complex.I) := by
    rw [hθ_eq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hexp_add_inv : ∀ θ : ℝ,
      Complex.exp ((θ : ℂ) * Complex.I) + (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
        ((2 * Real.cos θ : ℝ) : ℂ) := fun θ ↦ by
    rw [← Complex.exp_neg, show -((θ : ℂ) * Complex.I) = (-↑θ) * Complex.I by ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  rw [heval, hθ_eq, hexp_add_inv (2 * Real.pi * (j : ℝ) / n), ← hθ_eq, h2θ_eq,
    hexp_add_inv (4 * Real.pi * (j : ℝ) / n)]
  push_cast; ring

/-- Eigenvalue zero-locus for `C_n^2` (`n ≥ 5`): at `lam = 1`, `ω = exp (2 * π * I / n)`,
the circulant eigenvalue `μ_j` vanishes if and only if `j = 0` (`L188–193`). -/
theorem squareCycle_circulantEigenvalue_eq_zero_iff {n : ℕ} [NeZero n] (hn : 5 ≤ n) (j : Fin n) :
    (Matrix.circulantPoly (fun k ↦ (squareCycleLapRow n k : ℂ))).eval
        (1 * (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (j : ℕ)) = 0 ↔ j = 0 := by
  rw [squareCycle_circulantEigenvalue_eq hn j, Complex.ofReal_eq_zero]
  constructor
  · intro h
    set θ : ℝ := 2 * Real.pi * (j : ℝ) / n
    have h1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have h2 : Real.cos (2 * θ) ≤ 1 := Real.cos_le_one (2 * θ)
    rw [← show 2 * θ = 4 * Real.pi * (j : ℝ) / n by dsimp [θ]; ring] at h
    have hcos : Real.cos θ = 1 := by linarith
    have hsin2 : Real.sin (θ / 2) ^ 2 = 0 := by
      have hsq := Real.cos_sq_add_sin_sq (θ / 2)
      have hdm := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at hdm; linarith
    have hsin0 : Real.sin (θ / 2) = 0 := sq_eq_zero_iff.mp hsin2
    by_contra hj0
    have hj_pos : (0 : ℝ) < (j : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ hj0 (Fin.ext h0))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hθ_pos : 0 < θ / 2 := by dsimp [θ]; positivity
    have hθ_lt : θ / 2 < Real.pi := by
      dsimp [θ]; rw [show 2 * Real.pi * (j : ℝ) / (n : ℝ) / 2 = Real.pi * ((j : ℝ) / n) by ring]
      exact mul_lt_of_lt_one_right Real.pi_pos ((div_lt_one hn_pos).mpr (Nat.cast_lt.mpr j.isLt))
    exact (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne' hsin0
  · rintro rfl; simp [Real.cos_zero]; ring

end ClinePlemmonsWormSquareCycle

/-! ### 3. Parametric `C_n^2` Shokrieh DLP Reduction and CRT Recovery (`L164, L194–196`) -/

section ParametricShokriehDLP

/-- Parametric Shokrieh pairing characterization in `(squareCycleGraph n).criticalGroup` (`n ≥ 5`):
against any generating family `{g j | j : ι}`, `x • c₁ = c₂` iff all pairings satisfy
`x • ⟨c₁, g j⟩ = ⟨c₂, g j⟩` (`L194`). -/
theorem squareCycle_zsmul_eq_iff_forall_criticalGroupPairing_eq {n : ℕ} (hn : 5 ≤ n)
    {ι : Type*} {g : ι → (squareCycleGraph n).criticalGroup}
    (hgen : AddSubgroup.closure (Set.range g) = ⊤)
    (c₁ c₂ : (squareCycleGraph n).criticalGroup) (x : ℤ) :
    x • c₁ = c₂ ↔
      ∀ j : ι,
        x • criticalGroupPairing (squareCycle_connected hn) c₁ (g j) =
          criticalGroupPairing (squareCycle_connected hn) c₂ (g j) :=
  zsmul_eq_iff_forall_criticalGroupPairing_eq (squareCycle_connected hn) hgen c₁ c₂ x

/-- Divisor-level Shokrieh DLP reduction on `C_n^2` (`n ≥ 5`) via `monodromyPairing`. -/
theorem squareCycle_dlp_iff_forall_monodromyPairing_eq {n : ℕ} (hn : 5 ≤ n)
    {ι : Type*} {g : ι → degZeroDivisors (Fin n)}
    (hgen : AddSubgroup.closure
      (Set.range fun j ↦ (squareCycle_connected hn).toCriticalGroup (g j)) = ⊤)
    (c₁ c₂ : degZeroDivisors (Fin n)) (x : ℤ) :
    x • (squareCycle_connected hn).toCriticalGroup c₁ =
        (squareCycle_connected hn).toCriticalGroup c₂ ↔
      ∀ j : ι,
        x • monodromyPairing (squareCycleGraph n) c₁.1 (g j).1 =
          monodromyPairing (squareCycleGraph n) c₂.1 (g j).1 := by
  simpa only [criticalGroupPairing_toCriticalGroup] using
    squareCycle_zsmul_eq_iff_forall_criticalGroupPairing_eq hn hgen
      ((squareCycle_connected hn).toCriticalGroup c₁)
      ((squareCycle_connected hn).toCriticalGroup c₂) x

/-- Rational Diophantine form of Shokrieh's DLP reduction on `C_n^2` (`L194–195`):
when `c₁ᵀ P g_j ≡ r₁ j (mod ℤ)` and `c₂ᵀ P g_j ≡ r₂ j (mod ℤ)`,
`x • [c₁] = [c₂]` iff `∀ j, ∃ y : ℤ, r₂ j = r₁ j * x + y`. -/
theorem squareCycle_dlp_iff_forall_rat_diophantine {n : ℕ} (hn : 5 ≤ n)
    {ι : Type*} {g : ι → degZeroDivisors (Fin n)}
    (hgen : AddSubgroup.closure
      (Set.range fun j ↦ (squareCycle_connected hn).toCriticalGroup (g j)) = ⊤)
    (c₁ c₂ : degZeroDivisors (Fin n)) (r₁ r₂ : ι → ℚ)
    (hr₁ : ∀ j : ι,
      monodromyPairing (squareCycleGraph n) c₁.1 (g j).1 = ((r₁ j : ℝ) : AddCircle (1 : ℝ)))
    (hr₂ : ∀ j : ι,
      monodromyPairing (squareCycleGraph n) c₂.1 (g j).1 = ((r₂ j : ℝ) : AddCircle (1 : ℝ)))
    (x : ℤ) :
    x • (squareCycle_connected hn).toCriticalGroup c₁ =
        (squareCycle_connected hn).toCriticalGroup c₂ ↔
      ∀ j : ι, ∃ y : ℤ, r₂ j = r₁ j * x + y := by
  rw [squareCycle_dlp_iff_forall_monodromyPairing_eq hn hgen c₁ c₂ x]
  refine forall_congr' fun j ↦ ?_
  rw [hr₁ j, hr₂ j, ← AddCircle.coe_zsmul, zsmul_eq_mul, ← sub_eq_zero, ← AddCircle.coe_sub,
    AddCircle.coe_eq_zero_iff (1 : ℝ)]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, Rat.cast_injective (α := ℝ) ?_⟩
    push_cast
    have hk' : (k : ℝ) = (x : ℝ) * (r₁ j : ℝ) - (r₂ j : ℝ) := by simpa using hk
    linarith
  · rintro ⟨y, hy⟩
    refine ⟨-y, ?_⟩
    have hR : ((r₂ j : ℚ) : ℝ) = ((r₁ j * (x : ℚ) + (y : ℚ) : ℚ) : ℝ) :=
      congrArg (Rat.cast : ℚ → ℝ) hy
    push_cast at hR
    simp only [zsmul_one, Int.cast_neg]
    linarith

/-- Integer Diophantine form when `r₁ j = a₁ j / m j` and `r₂ j = a₂ j / m j` (`0 < m j`). -/
theorem squareCycle_dlp_iff_forall_int_diophantine {n : ℕ} (hn : 5 ≤ n)
    {ι : Type*} {g : ι → degZeroDivisors (Fin n)}
    (hgen : AddSubgroup.closure
      (Set.range fun j ↦ (squareCycle_connected hn).toCriticalGroup (g j)) = ⊤)
    (c₁ c₂ : degZeroDivisors (Fin n)) (a₁ a₂ : ι → ℤ) (m : ι → ℕ) (hm : ∀ j : ι, m j ≠ 0)
    (hr₁ : ∀ j : ι, monodromyPairing (squareCycleGraph n) c₁.1 (g j).1 =
      (((a₁ j : ℝ) / (m j : ℝ) : ℝ) : AddCircle (1 : ℝ)))
    (hr₂ : ∀ j : ι, monodromyPairing (squareCycleGraph n) c₂.1 (g j).1 =
      (((a₂ j : ℝ) / (m j : ℝ) : ℝ) : AddCircle (1 : ℝ)))
    (x : ℤ) :
    x • (squareCycle_connected hn).toCriticalGroup c₁ =
        (squareCycle_connected hn).toCriticalGroup c₂ ↔
      ∀ j : ι, ∃ y : ℤ, a₂ j = a₁ j * x + (m j : ℤ) * y := by
  rw [squareCycle_dlp_iff_forall_monodromyPairing_eq hn hgen c₁ c₂ x]
  refine forall_congr' fun j ↦ ?_
  rw [hr₁ j, hr₂ j, zsmul_div_addCircle_eq_div_iff (hm j) x]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by linarith⟩, fun ⟨y, hy⟩ ↦ ⟨-y, by linarith⟩⟩

/-- General CRT / least-common-multiple congruence recovery (`L195`):
`(∀ j : ι, x ≡ x₀ [ZMOD m j]) ↔ x ≡ x₀ [ZMOD Finset.univ.lcm m]`. -/
theorem forall_modEq_iff_modEq_lcm {ι : Type*} [Fintype ι] (m : ι → ℕ) (x x₀ : ℤ) :
    (∀ j : ι, x ≡ x₀ [ZMOD (m j : ℤ)]) ↔ x ≡ x₀ [ZMOD ((Finset.univ.lcm m : ℕ) : ℤ)] := by
  simp only [Int.modEq_iff_dvd, Int.natCast_dvd]
  exact ⟨fun h ↦ Finset.lcm_dvd fun j _ ↦ h j,
    fun h j ↦ (Finset.dvd_lcm (Finset.mem_univ j)).trans h⟩

/-- Parametric CRT recovery for `C_n^2` (`L195`): when each pairing congruence reduces modulo
`m j` to `x ≡ x₀ [ZMOD m j]`, the critical-group DLP holds iff `x ≡ x₀ [ZMOD lcm m]`. -/
theorem squareCycle_dlp_iff_modEq_lcm {n : ℕ} (hn : 5 ≤ n)
    {ι : Type*} [Fintype ι] {g : ι → degZeroDivisors (Fin n)}
    (hgen : AddSubgroup.closure
      (Set.range fun j ↦ (squareCycle_connected hn).toCriticalGroup (g j)) = ⊤)
    (c₁ c₂ : degZeroDivisors (Fin n)) (a₁ a₂ : ι → ℤ) (m : ι → ℕ) (hm : ∀ j : ι, m j ≠ 0)
    (hr₁ : ∀ j : ι, monodromyPairing (squareCycleGraph n) c₁.1 (g j).1 =
      (((a₁ j : ℝ) / (m j : ℝ) : ℝ) : AddCircle (1 : ℝ)))
    (hr₂ : ∀ j : ι, monodromyPairing (squareCycleGraph n) c₂.1 (g j).1 =
      (((a₂ j : ℝ) / (m j : ℝ) : ℝ) : AddCircle (1 : ℝ)))
    (x₀ x : ℤ)
    (hsol : ∀ j : ι, (∃ y : ℤ, a₂ j = a₁ j * x + (m j : ℤ) * y) ↔ x ≡ x₀ [ZMOD (m j : ℤ)]) :
    x • (squareCycle_connected hn).toCriticalGroup c₁ =
        (squareCycle_connected hn).toCriticalGroup c₂ ↔
      x ≡ x₀ [ZMOD ((Finset.univ.lcm m : ℕ) : ℤ)] := by
  rw [squareCycle_dlp_iff_forall_int_diophantine hn hgen c₁ c₂ a₁ a₂ m hm hr₁ hr₂ x]
  simp_rw [hsol]
  exact forall_modEq_iff_modEq_lcm m x x₀

end ParametricShokriehDLP

/-! ### 4. Figure 1 and the `C_7^2` Worked Example (`L93–156, L198–249`) -/

section SquareCycleSevenExample

/-- Figure 1 adjacency verification (`L93–156`): two vertices in `squareCycleGraph 7` are
adjacent iff they form one of the `14` edges drawn in Figure 1. -/
theorem squareCycleSeven_adj_iff (u v : Fin 7) :
    (squareCycleGraph 7).Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(0, 2), s(0, 5), s(0, 6), s(1, 2), s(1, 3), s(1, 6),
        s(2, 3), s(2, 4), s(3, 4), s(3, 5), s(4, 5), s(4, 6), s(5, 6)} :
        Finset (Sym2 (Fin 7))) := by
  fin_cases u <;> fin_cases v <;> decide

/-- Figure 1 edge count and vertex `0` neighborhood in `squareCycleGraph 7`. -/
theorem squareCycleSeven_figure1_summary :
    (squareCycleGraph 7).edgeFinset.card = 14 ∧
    (squareCycleGraph 7).neighborFinset 0 = {1, 2, 5, 6} ∧
    ((squareCycleGraph 7).Adj 0 1 ∧ (squareCycleGraph 7).Adj 0 2 ∧
     (squareCycleGraph 7).Adj 0 5 ∧ (squareCycleGraph 7).Adj 0 6 ∧
     (squareCycleGraph 7).Adj 1 2 ∧ (squareCycleGraph 7).Adj 1 3 ∧
     (squareCycleGraph 7).Adj 1 6 ∧ (squareCycleGraph 7).Adj 2 3 ∧
     (squareCycleGraph 7).Adj 2 4 ∧ (squareCycleGraph 7).Adj 3 4 ∧
     (squareCycleGraph 7).Adj 3 5 ∧ (squareCycleGraph 7).Adj 4 5 ∧
     (squareCycleGraph 7).Adj 4 6 ∧ (squareCycleGraph 7).Adj 5 6) :=
  ⟨by decide, by decide, by decide⟩

/-- The sandpile group of `C_7^2` is isomorphic to `ZMod 13 × ZMod 91` (`L161–162`). -/
noncomputable def squareCycleSevenCriticalGroupEquiv :
    (squareCycleGraph 7).criticalGroup ≃+ ZMod 13 × ZMod 91 :=
  (squareCycle_criticalGroupEquiv_coprime (by decide : 5 ≤ 7) (by decide)).trans
    (AddEquiv.prodCongr (zmodCastAddEquiv (by decide : Nat.fib 7 = 13))
      (zmodCastAddEquiv (by decide : 7 * Nat.fib 7 = 91)))

/-- Order of `(squareCycleGraph 7).criticalGroup` is `7 * 13^2 = 1183`. -/
theorem natCard_squareCycleSevenCriticalGroup :
    Nat.card (squareCycleGraph 7).criticalGroup = 1183 := by
  rw [natCard_squareCycle_criticalGroup (by decide : 5 ≤ 7)]; decide

/-- `(squareCycleGraph 7).criticalGroup` is not cyclic (`L159`). -/
theorem not_isAddCyclic_squareCycleSevenCriticalGroup :
    ¬ IsAddCyclic (squareCycleGraph 7).criticalGroup :=
  not_isAddCyclic_squareCycle_criticalGroup (by decide : 5 ≤ 7)

/-- The `7 × 7` real Laplacian of `C_7^2` equals `Matrix.rowCirculant c72LapRow` (`L204–214`). -/
theorem lapMatrix_squareCycleSeven_real :
    (squareCycleGraph 7).lapMatrix ℝ = Matrix.rowCirculant c72LapRow := by
  rw [lapMatrix_squareCycleGraph_real_eq (by decide : 5 ≤ 7)]
  have hrowZ : squareCycleLapRow 7 = ![4, -1, -1, 0, 0, -1, -1] := by
    ext j; fin_cases j <;> simp only [squareCycleLapRow_apply] <;> decide
  have hrowR : (fun j : Fin 7 ↦ (squareCycleLapRow 7 j : ℝ)) = c72LapRow := by
    ext j; rw [hrowZ]; fin_cases j <;> simp [c72LapRow_apply]
  rw [hrowR]

private def c72LapRowInt : Fin 7 → ℤ := ![4, -1, -1, 0, 0, -1, -1]
private def c72PinvRowInt : Fin 7 → ℤ := ![18, -1, -2, -6, -6, -2, -1]
private def c72ProjRowInt : Fin 7 → ℤ := ![78, -13, -13, -13, -13, -13, -13]

private lemma rowCirculant_c72Lap_mul_pinv_int :
    Matrix.rowCirculant c72LapRowInt * Matrix.rowCirculant c72PinvRowInt =
      Matrix.rowCirculant c72ProjRowInt := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma rowCirculant_c72Proj_mul_lap_int :
    Matrix.rowCirculant c72ProjRowInt * Matrix.rowCirculant c72LapRowInt =
      (91 : ℤ) • Matrix.rowCirculant c72LapRowInt := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma rowCirculant_c72Proj_mul_pinv_int :
    Matrix.rowCirculant c72ProjRowInt * Matrix.rowCirculant c72PinvRowInt =
      (91 : ℤ) • Matrix.rowCirculant c72PinvRowInt := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma map_real_rowCirculant_c72Lap :
    (Matrix.rowCirculant c72LapRowInt).map (Int.cast : ℤ → ℝ) =
      Matrix.rowCirculant c72LapRow := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [c72LapRowInt, c72LapRow_apply, Matrix.rowCirculant_apply]

private lemma map_real_rowCirculant_c72Pinv :
    (91 : ℝ)⁻¹ • ((Matrix.rowCirculant c72PinvRowInt).map (Int.cast : ℤ → ℝ)) =
      Matrix.rowCirculant c72PinvFirstRow := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [c72PinvRowInt, c72PinvFirstRow_apply, Matrix.rowCirculant_apply, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul] <;> norm_num

/-- `Matrix.rowCirculant c72PinvFirstRow` is a Moore–Penrose pseudoinverse of
`Matrix.rowCirculant c72LapRow` (`L216–227`). -/
theorem isMoorePenroseInverse_c72Lap_c72Pinv :
    IsMoorePenroseInverse (Matrix.rowCirculant c72LapRow)
      (Matrix.rowCirculant c72PinvFirstRow) := by
  let Q : Matrix (Fin 7) (Fin 7) ℝ :=
    (91 : ℝ)⁻¹ • ((Matrix.rowCirculant c72ProjRowInt).map (Int.cast : ℤ → ℝ))
  have hcast_mul : ∀ X Y : Matrix (Fin 7) (Fin 7) ℤ,
      X.map (Int.cast : ℤ → ℝ) * Y.map (Int.cast : ℤ → ℝ) =
        (X * Y).map (Int.cast : ℤ → ℝ) := fun X Y ↦ by ext i j; simp [Matrix.mul_apply]
  have hAP : Matrix.rowCirculant c72LapRow * Matrix.rowCirculant c72PinvFirstRow = Q := by
    rw [← map_real_rowCirculant_c72Lap, ← map_real_rowCirculant_c72Pinv,
      Matrix.mul_smul, hcast_mul, rowCirculant_c72Lap_mul_pinv_int]
  have hPA : Matrix.rowCirculant c72PinvFirstRow * Matrix.rowCirculant c72LapRow = Q := by
    rw [Matrix.rowCirculant_mul_comm]; exact hAP
  have hQA : Q * Matrix.rowCirculant c72LapRow = Matrix.rowCirculant c72LapRow := by
    dsimp only [Q]
    rw [← map_real_rowCirculant_c72Lap, Matrix.smul_mul, hcast_mul,
      rowCirculant_c72Proj_mul_lap_int]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
    ring
  have hQP : Q * Matrix.rowCirculant c72PinvFirstRow = Matrix.rowCirculant c72PinvFirstRow := by
    dsimp only [Q]
    rw [← map_real_rowCirculant_c72Pinv, Matrix.mul_smul, Matrix.smul_mul, hcast_mul,
      rowCirculant_c72Proj_mul_pinv_int]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
    ring
  have hQ_herm : Q.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    dsimp only [Q]
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.rowCirculant_apply, smul_eq_mul,
      star_trivial]
    have hsym : c72ProjRowInt (i - j) = c72ProjRowInt (j - i) := by
      fin_cases i <;> fin_cases j <;> decide
    rw [hsym]
  rw [Matrix.isMoorePenroseInverse_iff, hAP, hPA]
  exact ⟨hQA, hQP, hQ_herm, hQ_herm⟩

/-- The Moore–Penrose pseudoinverse of `(squareCycleGraph 7).lapMatrix ℝ` is
`Matrix.rowCirculant c72PinvFirstRow` (`L216–227`). -/
theorem pinv_lapMatrix_squareCycleSeven_real :
    ((squareCycleGraph 7).lapMatrix ℝ).pinv = Matrix.rowCirculant c72PinvFirstRow := by
  rw [lapMatrix_squareCycleSeven_real]
  exact Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr isMoorePenroseInverse_c72Lap_c72Pinv

/-- Explicit basis representations modulo `LinearMap.range ((squareCycleGraph 7).lapMatrix ℤ)`
showing that `c72Gen1` and `c72Gen2` generate `(squareCycleGraph 7).criticalGroup` (`L199–202`). -/
theorem c72Gen_basis_relations :
    (Pi.single (1 : Fin 7) 1 - Pi.single 0 1 =
      (0 : ℤ) • c72Gen1.1 + (1 : ℤ) • c72Gen2.1 +
        (squareCycleGraph 7).lapMatrix ℤ *ᵥ ![0, -3, -3, -4, -4, -3, -3]) ∧
    (Pi.single (2 : Fin 7) 1 - Pi.single 0 1 =
      (1 : ℤ) • c72Gen1.1 + (-5 : ℤ) • c72Gen2.1 +
        (squareCycleGraph 7).lapMatrix ℤ *ᵥ ![0, 15, 14, 18, 18, 13, 14]) ∧
    (Pi.single (3 : Fin 7) 1 - Pi.single 0 1 =
      (-2 : ℤ) • c72Gen1.1 + (38 : ℤ) • c72Gen2.1 +
        (squareCycleGraph 7).lapMatrix ℤ *ᵥ ![0, -125, -117, -154, -153, -114, -117]) ∧
    (Pi.single (4 : Fin 7) 1 - Pi.single 0 1 =
      (6 : ℤ) • c72Gen1.1 + (32 : ℤ) • c72Gen2.1 +
        (squareCycleGraph 7).lapMatrix ℤ *ᵥ ![0, -123, -118, -157, -154, -119, -115]) ∧
    (Pi.single (5 : Fin 7) 1 - Pi.single 0 1 =
      (-2 : ℤ) • c72Gen1.1 + (33 : ℤ) • c72Gen2.1 +
        (squareCycleGraph 7).lapMatrix ℤ *ᵥ ![0, -108, -101, -133, -132, -98, -101]) ∧
    (Pi.single (6 : Fin 7) 1 - Pi.single 0 1 =
      (1 : ℤ) • c72Gen1.1 + (-29 : ℤ) • c72Gen2.1 +
        (squareCycleGraph 7).lapMatrix ℤ *ᵥ ![0, 97, 91, 120, 119, 89, 91]) := by
  rw [lapMatrix_squareCycleGraph_eq (by decide : 5 ≤ 7)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i; fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, squareCycleLapMatrix_apply,
        squareCycleLapRow_apply, c72Gen1_apply, c72Gen2_apply, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, Pi.single_apply, smul_eq_mul] <;> decide)

/-- `c72Gen1` and `c72Gen2` generate `(squareCycleGraph 7).criticalGroup` (`L199–202`). -/
theorem c72Gen_closure_eq_top :
    let hG₇ := squareCycle_connected (by decide : 5 ≤ 7)
    AddSubgroup.closure {hG₇.toCriticalGroup c72Gen1, hG₇.toCriticalGroup c72Gen2} = ⊤ := by
  intro hG₇
  set K := AddSubgroup.closure {hG₇.toCriticalGroup c72Gen1, hG₇.toCriticalGroup c72Gen2}
  have hg1 : hG₇.toCriticalGroup c72Gen1 ∈ K := AddSubgroup.subset_closure (by simp)
  have hg2 : hG₇.toCriticalGroup c72Gen2 ∈ K := AddSubgroup.subset_closure (by simp)
  let e : Fin 7 → degZeroDivisors (Fin 7) := fun i ↦ ⟨Pi.single i 1 - Pi.single 0 1, by
    rw [mem_degZeroDivisors_iff, divisorDeg_sub, divisorDeg_single, divisorDeg_single, sub_self]⟩
  have he_mem_of_rel : ∀ (i : Fin 7) (a b : ℤ) (v : Fin 7 → ℤ),
      Pi.single i 1 - Pi.single 0 1 =
        a • c72Gen1.1 + b • c72Gen2.1 + (squareCycleGraph 7).lapMatrix ℤ *ᵥ v →
      hG₇.toCriticalGroup (e i) ∈ K := fun i a b v hrel ↦ by
    have hdiv : (squareCycleGraph 7).DivisorEquiv (e i).1 (a • c72Gen1 + b • c72Gen2).1 := by
      rw [(squareCycleGraph 7).divisorEquiv_iff_sub_mem_range_lapMatrix]
      refine ⟨v, ?_⟩
      rw [Matrix.mulVecLin_apply]; simp only [e, AddSubgroup.coe_add, AddSubgroupClass.coe_zsmul]
      rw [hrel]; abel
    rw [(hG₇.toCriticalGroup_eq_iff _ _).mpr hdiv, map_add, map_zsmul, map_zsmul]
    exact K.add_mem (K.zsmul_mem hg1 a) (K.zsmul_mem hg2 b)
  have he_mem : ∀ i : Fin 7, hG₇.toCriticalGroup (e i) ∈ K := fun i ↦ by
    fin_cases i
    · change hG₇.toCriticalGroup (e 0) ∈ K
      have h0 : e 0 = 0 := by apply Subtype.ext; simp [e]
      rw [h0, map_zero]; exact K.zero_mem
    · exact he_mem_of_rel 1 0 1 _ c72Gen_basis_relations.1
    · exact he_mem_of_rel 2 1 (-5) _ c72Gen_basis_relations.2.1
    · exact he_mem_of_rel 3 (-2) 38 _ c72Gen_basis_relations.2.2.1
    · exact he_mem_of_rel 4 6 32 _ c72Gen_basis_relations.2.2.2.1
    · exact he_mem_of_rel 5 (-2) 33 _ c72Gen_basis_relations.2.2.2.2.1
    · exact he_mem_of_rel 6 1 (-29) _ c72Gen_basis_relations.2.2.2.2.2
  rw [eq_top_iff]
  intro y _
  obtain ⟨d, rfl⟩ := hG₇.toCriticalGroup_surjective y
  have hd_sum : d = ∑ i : Fin 7, d.1 i • e i := by
    apply Subtype.ext
    change d.1 = (degZeroDivisors (Fin 7)).subtype (∑ i : Fin 7, d.1 i • e i)
    rw [map_sum]; ext k
    simp only [Finset.sum_apply, AddSubgroup.coe_subtype, AddSubgroupClass.coe_zsmul,
      Pi.smul_apply, e, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
    have hd0 : ∑ i : Fin 7, d.1 i = 0 := by
      have hd' := d.2; rwa [mem_degZeroDivisors_iff, divisorDeg_def] at hd'
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hd0, zero_mul, sub_zero]
    simp only [mul_ite, mul_one, mul_zero]
    exact ((Finset.sum_eq_single k
      (fun _ _ hx ↦ by split_ifs with h <;> (first | exact absurd h.symm hx | rfl))
      (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans
      (by split_ifs with h <;> (first | rfl | exact absurd rfl h))).symm
  rw [hd_sum, map_sum]
  refine K.sum_mem fun i _ ↦ ?_; rw [map_zsmul]; exact K.zsmul_mem (he_mem i) (d.1 i)

private lemma monodromyDot_c72_eq_div_91 (d₁ d₂ : Fin 7 → ℤ) :
    monodromyDot (squareCycleGraph 7) d₁ d₂ =
      ((d₁ ⬝ᵥ (Matrix.rowCirculant c72PinvRowInt *ᵥ d₂) : ℤ) : ℝ) / 91 := by
  rw [monodromyDot_def, pinv_lapMatrix_squareCycleSeven_real, ← map_real_rowCirculant_c72Pinv,
    Matrix.smul_mulVec]
  simp only [dotProduct, Pi.smul_apply, Matrix.mulVec, Matrix.map_apply, smul_eq_mul,
    Int.cast_sum, Int.cast_mul]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; simp only [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

private lemma c72_monodromyDot_of_int {d₁ d₂ : Fin 7 → ℤ} (num : ℤ) {q : ℝ}
    (hz : d₁ ⬝ᵥ (Matrix.rowCirculant c72PinvRowInt *ᵥ d₂) = num) (hq : (num : ℝ) / 91 = q) :
    monodromyDot (squareCycleGraph 7) d₁ d₂ = q := by
  rw [monodromyDot_c72_eq_div_91, hz, hq]

private lemma addCircle_coe_div_eq_of_sub_eq_int {a b m : ℕ} (hm : m ≠ 0) (k : ℤ)
    (h : (a : ℤ) - (b : ℤ) = (m : ℤ) * k) :
    (((a : ℝ) / (m : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
      (((b : ℝ) / (m : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff (1 : ℝ)]
  refine ⟨k, ?_⟩
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hR : ((a : ℝ) - (b : ℝ)) = (m : ℝ) * (k : ℝ) := by exact_mod_cast h
  simp only [zsmul_one]; field_simp [hmR]; linarith

/-- Monodromy dot product `c̄₁ᵀ · P · ḡ₁ = 435 / 13` (`L235`). -/
theorem c72_monodromyDot_div1_gen1 :
    monodromyDot (squareCycleGraph 7) c72Div1.1 c72Gen1.1 = 435 / 13 :=
  c72_monodromyDot_of_int 3045 (by
    simp only [dotProduct, Matrix.mulVec, Matrix.rowCirculant_apply, Fin.sum_univ_seven,
      c72Div1_apply, c72Gen1_apply]; decide) (by norm_num)

/-- Monodromy pairing `⟨c₁, g₁⟩ = 6 / 13 (mod ℤ)` (`L235`). -/
theorem c72_monodromyPairing_div1_gen1 :
    monodromyPairing (squareCycleGraph 7) c72Div1.1 c72Gen1.1 =
      (((6 : ℝ) / 13 : ℝ) : AddCircle (1 : ℝ)) := by
  rw [monodromyPairing_def, c72_monodromyDot_div1_gen1]
  exact addCircle_coe_div_eq_of_sub_eq_int (by decide) 33 (by decide)

/-- Monodromy dot product `c̄₁ᵀ · P · ḡ₂ = 3825 / 91` (`L236`). -/
theorem c72_monodromyDot_div1_gen2 :
    monodromyDot (squareCycleGraph 7) c72Div1.1 c72Gen2.1 = 3825 / 91 :=
  c72_monodromyDot_of_int 3825 (by
    simp only [dotProduct, Matrix.mulVec, Matrix.rowCirculant_apply, Fin.sum_univ_seven,
      c72Div1_apply, c72Gen2_apply]; decide) (by norm_num)

/-- Monodromy pairing `⟨c₁, g₂⟩ = 3 / 91 (mod ℤ)` (`L236`). -/
theorem c72_monodromyPairing_div1_gen2 :
    monodromyPairing (squareCycleGraph 7) c72Div1.1 c72Gen2.1 =
      (((3 : ℝ) / 91 : ℝ) : AddCircle (1 : ℝ)) := by
  rw [monodromyPairing_def, c72_monodromyDot_div1_gen2]
  exact addCircle_coe_div_eq_of_sub_eq_int (by decide) 42 (by decide)

/-- Monodromy dot product `c̄₂ᵀ · P · ḡ₁ = 523 / 13` (`L237`). -/
theorem c72_monodromyDot_div2_gen1 :
    monodromyDot (squareCycleGraph 7) c72Div2.1 c72Gen1.1 = 523 / 13 :=
  c72_monodromyDot_of_int 3661 (by
    simp only [dotProduct, Matrix.mulVec, Matrix.rowCirculant_apply, Fin.sum_univ_seven,
      c72Div2_apply, c72Gen1_apply]; decide) (by norm_num)

/-- Monodromy pairing `⟨c₂, g₁⟩ = 3 / 13 (mod ℤ)` (`L237`). -/
theorem c72_monodromyPairing_div2_gen1 :
    monodromyPairing (squareCycleGraph 7) c72Div2.1 c72Gen1.1 =
      (((3 : ℝ) / 13 : ℝ) : AddCircle (1 : ℝ)) := by
  rw [monodromyPairing_def, c72_monodromyDot_div2_gen1]
  exact addCircle_coe_div_eq_of_sub_eq_int (by decide) 40 (by decide)

/-- Monodromy dot product `c̄₂ᵀ · P · ḡ₂ = 4701 / 91` (`L238`). -/
theorem c72_monodromyDot_div2_gen2 :
    monodromyDot (squareCycleGraph 7) c72Div2.1 c72Gen2.1 = 4701 / 91 :=
  c72_monodromyDot_of_int 4701 (by
    simp only [dotProduct, Matrix.mulVec, Matrix.rowCirculant_apply, Fin.sum_univ_seven,
      c72Div2_apply, c72Gen2_apply]; decide) (by norm_num)

/-- Monodromy pairing `⟨c₂, g₂⟩ = 60 / 91 (mod ℤ)` (`L238`). -/
theorem c72_monodromyPairing_div2_gen2 :
    monodromyPairing (squareCycleGraph 7) c72Div2.1 c72Gen2.1 =
      (((60 : ℝ) / 91 : ℝ) : AddCircle (1 : ℝ)) := by
  rw [monodromyPairing_def, c72_monodromyDot_div2_gen2]
  exact addCircle_coe_div_eq_of_sub_eq_int (by decide) 51 (by decide)

/-- Parametric solution to `3 = 6 x + 13 y` (`L240–243`). -/
theorem c72_diophantine_one (x y : ℤ) :
    3 = 6 * x + 13 * y ↔ ∃ t : ℤ, x = -6 + 13 * t ∧ y = 3 - 6 * t := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := (by exact ⟨1, -2, by norm_num⟩ : IsCoprime (13 : ℤ) 6).dvd_of_dvd_mul_left
      (⟨3 - y, by linarith⟩ : (13 : ℤ) ∣ 6 * (x + 6))
    exact ⟨t, by omega, by omega⟩
  · rintro ⟨t, rfl, rfl⟩; ring

/-- Congruence equivalence `(∃ y : ℤ, 3 = 6 x + 13 y) ↔ x ≡ 7 [ZMOD 13]` (`L244`). -/
theorem c72_diophantine_one_iff_modEq (x : ℤ) :
    (∃ y : ℤ, 3 = 6 * x + 13 * y) ↔ x ≡ 7 [ZMOD 13] := by
  rw [Int.modEq_iff_dvd]
  constructor
  · rintro ⟨y, hy⟩; obtain ⟨t, _, _⟩ := (c72_diophantine_one x y).mp hy; exact ⟨1 - t, by omega⟩
  · rintro ⟨k, hk⟩; exact ⟨6 * k - 3, by omega⟩

/-- Parametric solution to `60 = 3 x + 91 y` (`L245–248`). -/
theorem c72_diophantine_two (x y : ℤ) :
    60 = 3 * x + 91 * y ↔ ∃ t : ℤ, x = -1800 + 91 * t ∧ y = 60 - 3 * t := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := (by exact ⟨1, -30, by norm_num⟩ : IsCoprime (91 : ℤ) 3).dvd_of_dvd_mul_left
      (⟨60 - y, by linarith⟩ : (91 : ℤ) ∣ 3 * (x + 1800))
    exact ⟨t, by omega, by omega⟩
  · rintro ⟨t, rfl, rfl⟩; ring

/-- Congruence equivalence `(∃ y : ℤ, 60 = 3 x + 91 y) ↔ x ≡ 20 [ZMOD 91]` (`L249`). -/
theorem c72_diophantine_two_iff_modEq (x : ℤ) :
    (∃ y : ℤ, 60 = 3 * x + 91 * y) ↔ x ≡ 20 [ZMOD 91] := by
  rw [Int.modEq_iff_dvd]
  constructor
  · rintro ⟨y, hy⟩; obtain ⟨t, _, _⟩ := (c72_diophantine_two x y).mp hy; exact ⟨20 - t, by omega⟩
  · rintro ⟨k, hk⟩; exact ⟨3 * k, by omega⟩

/-- Chinese remainder equivalence for the `C_7^2` system (`L249`). -/
theorem c72_crt_iff (x : ℤ) :
    (x ≡ 7 [ZMOD 13] ∧ x ≡ 20 [ZMOD 91]) ↔ x ≡ 20 [ZMOD 91] := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rw [Int.modEq_iff_dvd] at h ⊢
  obtain ⟨k, hk⟩ := h
  exact ⟨7 * k - 1, by omega⟩

/-- Complete solution of the `C_7^2` discrete logarithm problem in
`(squareCycleGraph 7).criticalGroup`: `x • [c72Div1] = [c72Div2] ↔ x ≡ 20 [ZMOD 91]` (`L228–249`).
-/
theorem c72_dlp_iff (x : ℤ) :
    x • (squareCycle_connected (by decide : 5 ≤ 7)).toCriticalGroup c72Div1 =
        (squareCycle_connected (by decide : 5 ≤ 7)).toCriticalGroup c72Div2 ↔
      x ≡ 20 [ZMOD 91] := by
  let hG₇ := squareCycle_connected (by decide : 5 ≤ 7)
  let g : Fin 2 → degZeroDivisors (Fin 7) := ![c72Gen1, c72Gen2]
  have hgen : AddSubgroup.closure (Set.range fun j ↦ hG₇.toCriticalGroup (g j)) = ⊤ := by
    have hrng : (Set.range fun j ↦ hG₇.toCriticalGroup (g j)) =
        {hG₇.toCriticalGroup c72Gen1, hG₇.toCriticalGroup c72Gen2} := by
      ext y; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, g]
      exact ⟨fun ⟨j, hj⟩ ↦ by fin_cases j <;> simp [← hj],
        by rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]⟩
    rw [hrng]; exact c72Gen_closure_eq_top
  let a₁ : Fin 2 → ℤ := ![6, 3]; let a₂ : Fin 2 → ℤ := ![3, 60]; let m : Fin 2 → ℕ := ![13, 91]
  have hm : ∀ j : Fin 2, m j ≠ 0 := fun j ↦ by fin_cases j <;> decide
  have hr₁ : ∀ j : Fin 2, monodromyPairing (squareCycleGraph 7) c72Div1.1 (g j).1 =
      (((a₁ j : ℝ) / (m j : ℝ) : ℝ) : AddCircle (1 : ℝ)) := fun j ↦ by
    fin_cases j <;> simpa [g, a₁, m] using
      (by first | exact c72_monodromyPairing_div1_gen1 | exact c72_monodromyPairing_div1_gen2)
  have hr₂ : ∀ j : Fin 2, monodromyPairing (squareCycleGraph 7) c72Div2.1 (g j).1 =
      (((a₂ j : ℝ) / (m j : ℝ) : ℝ) : AddCircle (1 : ℝ)) := fun j ↦ by
    fin_cases j <;> simpa [g, a₂, m] using
      (by first | exact c72_monodromyPairing_div2_gen1 | exact c72_monodromyPairing_div2_gen2)
  rw [squareCycle_dlp_iff_forall_int_diophantine (by decide : 5 ≤ 7) hgen
    c72Div1 c72Div2 a₁ a₂ m hm hr₁ hr₂ x]
  have hiff : (∀ j : Fin 2, ∃ y : ℤ, a₂ j = a₁ j * x + (m j : ℤ) * y) ↔
      (x ≡ 7 [ZMOD 13] ∧ x ≡ 20 [ZMOD 91]) := by
    rw [Fin.forall_fin_two]
    exact and_congr (c72_diophantine_one_iff_modEq x) (c72_diophantine_two_iff_modEq x)
  exact hiff.trans (c72_crt_iff x)

/-- Witness verification: `20 • [c72Div1] = [c72Div2]` in `(squareCycleGraph 7).criticalGroup`. -/
theorem c72_dlp_witness :
    (20 : ℕ) • (squareCycle_connected (by decide : 5 ≤ 7)).toCriticalGroup c72Div1 =
      (squareCycle_connected (by decide : 5 ≤ 7)).toCriticalGroup c72Div2 :=
  show ((20 : ℕ) : ℤ) • _ = _ from (c72_dlp_iff 20).mpr (Int.ModEq.refl 20)

/-- Bijection between `Option (Fin 6)` (sink `none` and rim `some i`) and `Fin 7` (`0..6`). -/
def c72SinkVertexEquiv : Option (Fin 6) ≃ Fin 7 where
  toFun
    | none => 0
    | some i => i.succ
  invFun k := if hk : k.1 = 0 then none else some ⟨k.1 - 1, by omega⟩
  left_inv x := by cases x with | none => simp | some i => ext; simp
  right_inv k := by
    by_cases hk : k.1 = 0 <;> (ext; simp [hk])
    omega

@[simp, grind =]
theorem c72SinkVertexEquiv_none : c72SinkVertexEquiv none = 0 := by rfl

@[simp, grind =]
theorem c72SinkVertexEquiv_some (i : Fin 6) : c72SinkVertexEquiv (some i) = i.succ := by rfl

@[simp, grind =]
theorem c72SinkVertexEquiv_symm_zero : c72SinkVertexEquiv.symm 0 = none := by rfl

@[simp, grind =]
theorem c72SinkVertexEquiv_symm_succ (i : Fin 6) :
    c72SinkVertexEquiv.symm i.succ = some i := by simp [c72SinkVertexEquiv]

/-- Sinked model of `C_7^2` on `Option (Fin 6)` with sink `none` corresponding to vertex `0`. -/
def c72SinkGraph : SimpleGraph (Option (Fin 6)) := (squareCycleGraph 7).comap c72SinkVertexEquiv

theorem c72SinkGraph_adj (u v : Option (Fin 6)) :
    c72SinkGraph.Adj u v ↔
      (squareCycleGraph 7).Adj (c72SinkVertexEquiv u) (c72SinkVertexEquiv v) := Iff.rfl

instance instDecidableRelC72SinkGraphAdj : DecidableRel c72SinkGraph.Adj := fun u v ↦
  decidable_of_iff ((squareCycleGraph 7).Adj (c72SinkVertexEquiv u) (c72SinkVertexEquiv v))
    (c72SinkGraph_adj u v).symm

/-- Canonical graph isomorphism `c72SinkGraph ≃g squareCycleGraph 7`. -/
def c72SinkIso : c72SinkGraph ≃g squareCycleGraph 7 where
  toEquiv := c72SinkVertexEquiv
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem c72SinkIso_apply (x : Option (Fin 6)) : c72SinkIso x = c72SinkVertexEquiv x := by rfl

/-- `c72SinkGraph` is connected. -/
theorem c72SinkGraph_connected : c72SinkGraph.Connected :=
  c72SinkIso.connected_iff.mpr (squareCycle_connected (by decide : 5 ≤ 7))

/-- Non-sink chip configuration `c₁ = (3, 3, 0, 3, 3, 0)` on `Fin 6` (L230). -/
def c72Div1Rim : Fin 6 → ℕ := ![3, 3, 0, 3, 3, 0]

theorem c72Div1Rim_def : c72Div1Rim = ![3, 3, 0, 3, 3, 0] := by rfl

@[simp, grind =]
theorem c72Div1Rim_apply (i : Fin 6) :
    c72Div1Rim i = (![3, 3, 0, 3, 3, 0] : Fin 6 → ℕ) i := by rfl

/-- Non-sink chip configuration `c₂ = (3, 3, 3, 3, 1, 1)` on `Fin 6` (L231). -/
def c72Div2Rim : Fin 6 → ℕ := ![3, 3, 3, 3, 1, 1]

theorem c72Div2Rim_def : c72Div2Rim = ![3, 3, 3, 3, 1, 1] := by rfl

@[simp, grind =]
theorem c72Div2Rim_apply (i : Fin 6) :
    c72Div2Rim i = (![3, 3, 3, 3, 1, 1] : Fin 6 → ℕ) i := by rfl

private lemma c72SinkGraph_degree_some (i : Fin 6) : c72SinkGraph.degree (some i) = 4 := by
  rw [← c72SinkIso.degree_eq (some i), c72SinkIso_apply]
  exact squareCycleGraph_degree (by decide : 5 ≤ 7) _

/-- `c72Div2Rim` is sandpile-stable on `c72SinkGraph`. -/
theorem c72Div2Rim_isSandpileStable : c72SinkGraph.IsSandpileStable c72Div2Rim := by
  intro v; rw [c72SinkGraph_degree_some]
  fin_cases v <;> simp only [c72Div2Rim_apply] <;> decide

/-- Bundled stable sandpile configuration `c₂` on `c72SinkGraph`. -/
def c72Div2RimStable : c72SinkGraph.StableSandpile :=
  SimpleGraph.StableSandpile.mk c72SinkGraph c72Div2Rim c72Div2Rim_isSandpileStable

theorem c72Div2RimStable_coe : c72Div2RimStable.1 = c72Div2Rim := by rfl

private lemma c72SinkGraph_filter_card_le {U : Finset (Fin 6)} (S : Finset (Fin 6)) {u : Fin 6}
    {k : ℕ} (hS : S.card ≤ k)
    (hsub : ∀ w ∈ U, c72SinkGraph.Adj (some u) (some w) → w ∈ S) :
    (U.filter fun w : Fin 6 ↦ c72SinkGraph.Adj (some u) (some w)).card ≤ k :=
  (Finset.card_le_card fun w hw ↦
    let ⟨hwU, hwu⟩ := Finset.mem_filter.mp hw; hsub w hwU hwu).trans hS

/-- `c72Div2Rim` is Dhar-allowed (recurrent) on `c72SinkGraph`. -/
theorem c72Div2Rim_isDharAllowed : c72SinkGraph.IsDharAllowed c72Div2Rim := by
  intro U hU
  have hadj : ∀ u w : Fin 6, c72SinkGraph.Adj (some u) (some w) ↔
      (squareCycleGraph 7).Adj u.succ w.succ := fun u w ↦ by
    rw [c72SinkGraph_adj, c72SinkVertexEquiv_some, c72SinkVertexEquiv_some]
  by_cases h0 : (0 : Fin 6) ∈ U
  · refine ⟨0, h0, c72SinkGraph_filter_card_le {1, 2, 5}
      (by simp only [c72Div2Rim_apply]; decide)
      fun w _ hw ↦ by rw [hadj] at hw; fin_cases w <;> revert hw <;> decide⟩
  · by_cases h1 : (1 : Fin 6) ∈ U
    · refine ⟨1, h1, c72SinkGraph_filter_card_le {0, 2, 3}
        (by simp only [c72Div2Rim_apply]; decide)
        fun w _ hw ↦ by rw [hadj] at hw; fin_cases w <;> revert hw <;> decide⟩
    · by_cases h2 : (2 : Fin 6) ∈ U
      · refine ⟨2, h2, c72SinkGraph_filter_card_le {3, 4}
          (by simp only [c72Div2Rim_apply]; decide) fun w hwU hw ↦ ?_⟩
        rw [hadj] at hw
        fin_cases w <;> first | exact absurd hwU h0 | exact absurd hwU h1 |
          exact absurd hw (by decide) | decide
      · by_cases h3 : (3 : Fin 6) ∈ U
        · refine ⟨3, h3, c72SinkGraph_filter_card_le {4, 5}
            (by simp only [c72Div2Rim_apply]; decide) fun w hwU hw ↦ ?_⟩
          rw [hadj] at hw
          fin_cases w <;> first | exact absurd hwU h1 | exact absurd hwU h2 |
            exact absurd hw (by decide) | decide
        · by_cases h4 : (4 : Fin 6) ∈ U
          · refine ⟨4, h4, c72SinkGraph_filter_card_le {5}
              (by simp only [c72Div2Rim_apply]; decide) fun w hwU hw ↦ ?_⟩
            rw [hadj] at hw
            fin_cases w <;> first | exact absurd hwU h2 | exact absurd hwU h3 |
              exact absurd hw (by decide) | decide
          · obtain ⟨u, huU⟩ := hU
            have hu5 : u = 5 := by
              fin_cases u <;> first | exact absurd huU h0 | exact absurd huU h1 |
                exact absurd huU h2 | exact absurd huU h3 | exact absurd huU h4 | rfl
            subst hu5
            refine ⟨5, huU, c72SinkGraph_filter_card_le ∅
              (by simp only [c72Div2Rim_apply]; decide) fun w hwU hw ↦ ?_⟩
            rw [hadj] at hw
            fin_cases w <;> first | exact absurd hwU h0 | exact absurd hwU h3 |
              exact absurd hwU h4 | exact absurd hw (by decide)

/-- `20 • c72Div1Rim` is Dhar-allowed on `c72SinkGraph`. -/
theorem twenty_smul_c72Div1Rim_isDharAllowed : c72SinkGraph.IsDharAllowed (20 • c72Div1Rim) := by
  intro U hU
  have hle6 : ∀ u : Fin 6,
      (U.filter fun w : Fin 6 ↦ c72SinkGraph.Adj (some u) (some w)).card ≤ 6 := fun u ↦
    (Finset.card_filter_le _ _).trans ((Finset.card_le_univ U).trans (by decide))
  by_cases h0 : (0 : Fin 6) ∈ U
  · exact ⟨0, h0, (hle6 0).trans (by simp [c72Div1Rim_apply])⟩
  · by_cases h1 : (1 : Fin 6) ∈ U
    · exact ⟨1, h1, (hle6 1).trans (by simp [c72Div1Rim_apply])⟩
    · by_cases h3 : (3 : Fin 6) ∈ U
      · exact ⟨3, h3, (hle6 3).trans (by simp [c72Div1Rim_apply])⟩
      · by_cases h4 : (4 : Fin 6) ∈ U
        · exact ⟨4, h4, (hle6 4).trans (by simp [c72Div1Rim_apply])⟩
        · obtain ⟨u, huU⟩ := hU
          refine ⟨u, huU, ?_⟩
          have hemp : (U.filter fun w : Fin 6 ↦ c72SinkGraph.Adj (some u) (some w)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro w hwU hw
            rw [c72SinkGraph_adj, c72SinkVertexEquiv_some, c72SinkVertexEquiv_some] at hw
            fin_cases u <;> fin_cases w <;> (first
              | exact h0 (by assumption) | exact h1 (by assumption)
              | exact h3 (by assumption) | exact h4 (by assumption) | exact absurd hw (by decide))
          rw [hemp, Finset.card_empty]; exact Nat.zero_le _

private lemma divisorEquiv_comap_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (φ : G₁ ≃g G₂) {C₁ C₂ : V₂ → ℤ}
    (h : G₂.DivisorEquiv C₁ C₂) : G₁.DivisorEquiv (C₁ ∘ φ) (C₂ ∘ φ) := by
  obtain ⟨v, hv⟩ := h
  refine ⟨v ∘ φ, funext fun x ↦ ?_⟩
  rw [G₁.chipFire_apply]
  have hdeg : G₁.degree x = G₂.degree (φ x) := (φ.degree_eq x).symm
  have hsum : ∑ j ∈ G₁.neighborFinset x, (v ∘ φ) j = ∑ y ∈ G₂.neighborFinset (φ x), v y := by
    refine Finset.sum_bij (fun j _ ↦ φ j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ φ.injective h)
      (fun y hy ↦ ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩) (fun _ _ ↦ rfl)
    · rw [mem_neighborFinset] at hj ⊢; exact (φ.map_rel_iff).mpr hj
    · rw [mem_neighborFinset] at hy ⊢; exact (φ.map_rel_iff).mp (by simpa using hy)
  have hvx := congrFun hv (φ x); rw [G₂.chipFire_apply] at hvx
  rw [hsum]; simp only [Function.comp_apply, hdeg]; exact hvx

private lemma c72_sinkLift_eq_comp (c : Fin 6 → ℕ) (d : degZeroDivisors (Fin 7))
    (hsome : ∀ i : Fin 6, (c i : ℤ) = d.1 i.succ) :
    (sinkLiftDegZero (fun u ↦ (c u : ℤ))).1 = d.1 ∘ c72SinkIso := by
  ext x; cases x with
  | some i =>
    simp only [sinkLiftDegZero_apply_some, Function.comp_apply, c72SinkIso_apply,
      c72SinkVertexEquiv_some]; exact hsome i
  | none =>
    have hsum_c : (sinkLiftDegZero (fun u ↦ (c u : ℤ))).1 none = -∑ i : Fin 6, d.1 i.succ := by
      simp only [sinkLiftDegZero_apply_none, hsome]
    have hd0 : ∑ y : Fin 7, d.1 y = 0 := by
      have hd' := d.2; rwa [mem_degZeroDivisors_iff, divisorDeg_def] at hd'
    rw [Fin.sum_univ_succ] at hd0
    simp only [hsum_c, Function.comp_apply, c72SinkIso_apply, c72SinkVertexEquiv_none]; linarith

/-- Deterministic sandpile stabilization of `20 • c₁` on `c72SinkGraph ≃g squareCycleGraph 7`
yields `c₂` (`L164, L228–249`). -/
theorem c72_detStab_twenty_c72Div1Rim :
    (c72SinkGraph.detStab c72SinkGraph_connected (20 • c72Div1Rim)).1 = c72Div2Rim := by
  have h1 : (sinkLiftDegZero (fun u ↦ (c72Div1Rim u : ℤ))).1 = c72Div1.1 ∘ c72SinkIso :=
    c72_sinkLift_eq_comp c72Div1Rim c72Div1
      (fun i ↦ by fin_cases i <;> simp [c72Div1Rim_apply, c72Div1_apply])
  have h2 : (sinkLiftDegZero (fun u ↦ (c72Div2RimStable.1 u : ℤ))).1 = c72Div2.1 ∘ c72SinkIso :=
    c72_sinkLift_eq_comp c72Div2RimStable.1 c72Div2
      (fun i ↦ by fin_cases i <;> simp [c72Div2RimStable_coe, c72Div2Rim_apply, c72Div2_apply])
  have hdiv7 : (squareCycleGraph 7).DivisorEquiv ((20 : ℕ) • c72Div1.1) c72Div2.1 := by
    have hcrit := c72_dlp_witness
    rwa [← map_nsmul, (squareCycle_connected (by decide : 5 ≤ 7)).toCriticalGroup_eq_iff] at hcrit
  have hdivSink : c72SinkGraph.DivisorEquiv
      ((20 : ℕ) • (sinkLiftDegZero (fun u ↦ (c72Div1Rim u : ℤ))).1)
      (sinkLiftDegZero (fun u ↦ (c72Div2RimStable.1 u : ℤ))).1 := by
    rw [h1, h2]; exact divisorEquiv_comap_of_iso c72SinkIso hdiv7
  have hcritSink :
      (20 : ℕ) • c72SinkGraph_connected.toCriticalGroup
          (sinkLiftDegZero (fun u ↦ (c72Div1Rim u : ℤ))) =
        c72SinkGraph_connected.toCriticalGroup
          (sinkLiftDegZero (fun u ↦ (c72Div2RimStable.1 u : ℤ))) := by
    rw [← map_nsmul, c72SinkGraph_connected.toCriticalGroup_eq_iff]; exact hdivSink
  exact congrArg Subtype.val <| detStab_eq_of_nsmul_toCriticalGroup_eq c72SinkGraph
    c72SinkGraph_connected twenty_smul_c72Div1Rim_isDharAllowed c72Div2Rim_isDharAllowed hcritSink

end SquareCycleSevenExample

end Papers.arxiv_2011_08296
