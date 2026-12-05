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
public import PaperLib.Combinatorics.Sandpile.Abelian
public import PaperLib.LinearAlgebra.Matrix.MoorePenrose
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shokrieh's Monodromy Pairing, Stabilization Bridge, and Discrete Logarithm Reduction

This module develops the general critical-group discrete logarithm machinery shared across
Sections 2–4 of `arXiv:2011.08296` (Dsupin–Tengely, 2020):

1. **Full-Laplacian monodromy pairing**:
   `monodromyDot G d₁ d₂ := d₁ ⬝ᵥ ((G.lapMatrix ℝ).pinv *ᵥ d₂)`
   and its circle reduction `monodromyPairing G d₁ d₂ : AddCircle (1 : ℝ)`, together with an exact
   real-valued identity equating `monodromyDot` on degree-zero divisors to the inverse of any
   single-vertex-deleted reduced Laplacian matrix `((G.lapMatrix ℝ).submatrix val val)⁻¹`.
2. **Critical-group descent, symmetry, and nondegeneracy**: `criticalGroupPairing` on
   `G.criticalGroup`, symmetry, and nondegeneracy (`criticalGroupPairing_eq_zero_left_iff`).
3. **Abelian sandpile stabilization bridge**: `sinkLiftDegZero` lifting configurations on
   `SimpleGraph (Option V)` to `degZeroDivisors (Option V)`, proving invariance under
   `detToppleAt` and `detStab` and extracting the critical-group DLP relation from `(x • c₁)° = c₂`.
4. **General Shokrieh DLP reduction**: `nsmul_eq_iff_forall_criticalGroupPairing_eq` showing that
   against any generating family `{g_j}` of `G.criticalGroup`, `x • c₁ = c₂` holds if and only
   if `x • ⟨c₁, g_j⟩ = ⟨c₂, g_j⟩` for all `j`, together with linear Diophantine / `ZMod`
   congruence extraction.
-/

public section

namespace Papers.arxiv_2011_08296

open Matrix SimpleGraph

/-! ### 1. Full-Laplacian Monodromy Pairing and Reduced-Laplacian Identity -/

section MonodromyHelpers

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma lapMatrix_real_eq_map :
    G.lapMatrix ℝ = (G.lapMatrix ℤ).map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp only [Matrix.map_apply, lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply,
    adjMatrix_apply]
  split_ifs <;> simp

private lemma reducedLapMatrix_real_det_ne_zero (hG : G.Connected) (q : V) :
    ((G.lapMatrix ℝ).submatrix (Subtype.val : {v : V // v ≠ q} → V) Subtype.val).det ≠ 0 := by
  let LrZ : Matrix {v : V // v ≠ q} {v : V // v ≠ q} ℤ :=
    (G.lapMatrix ℤ).submatrix Subtype.val Subtype.val
  have hmap : (G.lapMatrix ℝ).submatrix (Subtype.val : {v : V // v ≠ q} → V) Subtype.val =
      LrZ.map (Int.cast : ℤ → ℝ) := by
    rw [lapMatrix_real_eq_map]; ext i j; rfl
  have hdetZ : LrZ.det = (G.spanningTreeCount : ℤ) := by
    rw [← Matrix.adjugate_apply_self_eq_det_submatrix_ne (G.lapMatrix ℤ) q,
      G.adjugate_lapMatrix_eq_spanningTreeCount q q]
  have hdetR : (LrZ.map (Int.cast : ℤ → ℝ)).det = (LrZ.det : ℝ) := by
    simpa using (RingHom.map_det (Int.castRingHom ℝ) LrZ).symm
  rw [hmap, hdetR, hdetZ]
  exact Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr hG.spanningTreeCount_pos.ne')

private lemma exists_extend_zero_lapMatrix_mulVec (hG : G.Connected) (q : V)
    (d : degZeroDivisors V) :
    let val : {v : V // v ≠ q} → V := Subtype.val
    let Lr : Matrix {v : V // v ≠ q} {v : V // v ≠ q} ℝ := (G.lapMatrix ℝ).submatrix val val
    let u : V → ℝ := fun v ↦ if hv : v = q then 0 else (Lr⁻¹ *ᵥ fun w ↦ (d.1 w.1 : ℝ)) ⟨v, hv⟩
    G.lapMatrix ℝ *ᵥ u = fun v ↦ (d.1 v : ℝ) := by
  classical
  intro val Lr u
  have hdet : IsUnit Lr.det := isUnit_iff_ne_zero.mpr (reducedLapMatrix_real_det_ne_zero hG q)
  have hsub : ∀ w : {v : V // v ≠ q}, (G.lapMatrix ℝ *ᵥ u) w.1 = (d.1 w.1 : ℝ) := fun w ↦ by
    have hmul : (G.lapMatrix ℝ *ᵥ u) w.1 = (Lr *ᵥ (Lr⁻¹ *ᵥ fun z ↦ (d.1 z.1 : ℝ))) w := by
      have hu_eq : (fun z : {v : V // v ≠ q} ↦ u z.1) = Lr⁻¹ *ᵥ fun z ↦ (d.1 z.1 : ℝ) := by
        ext z; simp [u, z.2]
      rw [← hu_eq]
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Lr, val]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
      simp only [u, ↓reduceDIte, mul_zero, zero_add]
      refine Finset.sum_bij (fun v hv ↦ ⟨v, Finset.ne_of_mem_erase hv⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun x _ ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩, rfl⟩) ?_
      intro v hv
      simp [Finset.ne_of_mem_erase hv]
    rw [hmul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Lr hdet, Matrix.one_mulVec]
  have hsumL : ∑ v : V, (G.lapMatrix ℝ *ᵥ u) v = 0 := by
    have h1 : (1 : V → ℝ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, G.isSymm_lapMatrix ℝ,
        G.lapMatrix_mulVec_one_eq_zero ℝ, zero_dotProduct]
    simpa [dotProduct] using h1
  have hsumD : ∑ v : V, (d.1 v : ℝ) = 0 := by
    have h : ∑ v : V, d.1 v = 0 := by
      have hd := d.2
      rwa [mem_degZeroDivisors_iff, divisorDeg_def] at hd
    have hc := congrArg (Int.cast : ℤ → ℝ) h
    simpa using hc
  ext v
  rcases eq_or_ne v q with rfl | hv
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at hsumL hsumD
    have heq : ∑ x ∈ Finset.univ.erase v, (G.lapMatrix ℝ *ᵥ u) x =
        ∑ x ∈ Finset.univ.erase v, (d.1 x : ℝ) :=
      Finset.sum_congr rfl fun x hx ↦ hsub ⟨x, Finset.ne_of_mem_erase hx⟩
    linarith
  · exact hsub ⟨v, hv⟩

end MonodromyHelpers

section MonodromyPairing

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The real-valued Shokrieh monodromy pairing `d₁ᵀ · L⁺ · d₂` for divisors `d₁, d₂ : V → ℤ`,
where `L = G.lapMatrix ℝ` is the full Laplacian matrix and `L.pinv` is its Moore–Penrose
pseudoinverse. -/
noncomputable def monodromyDot (d₁ d₂ : V → ℤ) : ℝ :=
  (fun v ↦ (d₁ v : ℝ)) ⬝ᵥ ((G.lapMatrix ℝ).pinv *ᵥ fun v ↦ (d₂ v : ℝ))

theorem monodromyDot_def (d₁ d₂ : V → ℤ) :
    monodromyDot G d₁ d₂ =
      (fun v ↦ (d₁ v : ℝ)) ⬝ᵥ ((G.lapMatrix ℝ).pinv *ᵥ fun v ↦ (d₂ v : ℝ)) := by rfl

/-- The circle-valued monodromy pairing `(d₁ᵀ · L⁺ · d₂) mod ℤ` in `AddCircle (1 : ℝ)`. -/
noncomputable def monodromyPairing (d₁ d₂ : V → ℤ) : AddCircle (1 : ℝ) :=
  ((monodromyDot G d₁ d₂ : ℝ) : AddCircle (1 : ℝ))

theorem monodromyPairing_def (d₁ d₂ : V → ℤ) :
    monodromyPairing G d₁ d₂ = ((monodromyDot G d₁ d₂ : ℝ) : AddCircle (1 : ℝ)) := by rfl

/-- **Exact reduced-Laplacian evaluation**: for any connected graph `G`, any sink vertex `q : V`,
and any two degree-zero divisors `d₁, d₂ : degZeroDivisors V`, the full-Laplacian monodromy
dot product `d₁ᵀ · L⁺ · d₂` equals `(d₁|_{≠ q})ᵀ · L_red⁻¹ · (d₂|_{≠ q})` exactly over `ℝ`. -/
theorem monodromyDot_eq_reduced (hG : G.Connected) (q : V) (d₁ d₂ : degZeroDivisors V) :
    monodromyDot G d₁.1 d₂.1 =
      (fun v : {v : V // v ≠ q} ↦ (d₁.1 v.1 : ℝ)) ⬝ᵥ
        (((G.lapMatrix ℝ).submatrix Subtype.val Subtype.val)⁻¹ *ᵥ
          fun v : {v : V // v ≠ q} ↦ (d₂.1 v.1 : ℝ)) := by
  classical
  let val : {v : V // v ≠ q} → V := Subtype.val
  let Lr : Matrix {v : V // v ≠ q} {v : V // v ≠ q} ℝ := (G.lapMatrix ℝ).submatrix val val
  let u₁ : V → ℝ := fun v ↦ if hv : v = q then 0 else (Lr⁻¹ *ᵥ fun w ↦ (d₁.1 w.1 : ℝ)) ⟨v, hv⟩
  let u₂ : V → ℝ := fun v ↦ if hv : v = q then 0 else (Lr⁻¹ *ᵥ fun w ↦ (d₂.1 w.1 : ℝ)) ⟨v, hv⟩
  have hu₁ : G.lapMatrix ℝ *ᵥ u₁ = fun v ↦ (d₁.1 v : ℝ) :=
    exists_extend_zero_lapMatrix_mulVec hG q d₁
  have hu₂ : G.lapMatrix ℝ *ᵥ u₂ = fun v ↦ (d₂.1 v : ℝ) :=
    exists_extend_zero_lapMatrix_mulVec hG q d₂
  have hMP := Matrix.isMoorePenroseInverse_pinv (G.lapMatrix ℝ)
  have hLpinvL : G.lapMatrix ℝ * (G.lapMatrix ℝ).pinv * G.lapMatrix ℝ = G.lapMatrix ℝ := hMP.1
  have hsymm : (G.lapMatrix ℝ)ᵀ = G.lapMatrix ℝ := G.isSymm_lapMatrix ℝ
  have hstep : monodromyDot G d₁.1 d₂.1 = u₁ ⬝ᵥ fun v ↦ (d₂.1 v : ℝ) := by
    conv_lhs => rw [monodromyDot_def, ← hu₁, ← hu₂]
    calc (G.lapMatrix ℝ *ᵥ u₁) ⬝ᵥ ((G.lapMatrix ℝ).pinv *ᵥ (G.lapMatrix ℝ *ᵥ u₂))
        = (((G.lapMatrix ℝ)ᵀ *ᵥ u₁) ᵥ* (G.lapMatrix ℝ).pinv) ⬝ᵥ (G.lapMatrix ℝ *ᵥ u₂) := by
          rw [hsymm, Matrix.dotProduct_mulVec]
      _ = (u₁ ᵥ* (G.lapMatrix ℝ * (G.lapMatrix ℝ).pinv)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ u₂) := by
          rw [Matrix.mulVec_transpose, Matrix.vecMul_vecMul]
      _ = (u₁ ᵥ* (G.lapMatrix ℝ * (G.lapMatrix ℝ).pinv * G.lapMatrix ℝ)) ⬝ᵥ u₂ := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc]
      _ = (u₁ ᵥ* G.lapMatrix ℝ) ⬝ᵥ u₂ := by rw [hLpinvL]
      _ = u₁ ⬝ᵥ (G.lapMatrix ℝ *ᵥ u₂) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = u₁ ⬝ᵥ fun v ↦ (d₂.1 v : ℝ) := by rw [hu₂]
  rw [hstep]
  have hdot : u₁ ⬝ᵥ (fun v ↦ (d₂.1 v : ℝ)) =
      (Lr⁻¹ *ᵥ fun w ↦ (d₁.1 w.1 : ℝ)) ⬝ᵥ (fun v : {v : V // v ≠ q} ↦ (d₂.1 v.1 : ℝ)) := by
    simp only [dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
    simp only [u₁, ↓reduceDIte, zero_mul, zero_add]
    refine Finset.sum_bij (fun v hv ↦ ⟨v, Finset.ne_of_mem_erase hv⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun x _ ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩, rfl⟩) ?_
    intro v hv
    simp [Finset.ne_of_mem_erase hv]
  have hLrSymm : Lrᵀ = Lr := by
    ext i j
    exact congrFun (congrFun (G.isSymm_lapMatrix ℝ) i.1) j.1
  have hLrInvSymm : (Lr⁻¹)ᵀ = Lr⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hLrSymm]
  rw [hdot, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hLrInvSymm,
    dotProduct_comm]

/-- Symmetry of `monodromyDot` on degree-zero divisors (for connected `G`, or directly from
symmetry of `L.pinv`). -/
theorem monodromyDot_symm (d₁ d₂ : V → ℤ) :
    monodromyDot G d₁ d₂ = monodromyDot G d₂ d₁ := by
  have hsymm : (G.lapMatrix ℝ)ᵀ = G.lapMatrix ℝ := G.isSymm_lapMatrix ℝ
  have hpinvT : (G.lapMatrix ℝ).pinvᵀ = (G.lapMatrix ℝ).pinv := by
    have h1 := Matrix.isMoorePenroseInverse_pinv (G.lapMatrix ℝ)
    have h2 : Matrix.IsMoorePenroseInverse (G.lapMatrix ℝ) (G.lapMatrix ℝ).pinvᵀ := by
      have hc : (G.lapMatrix ℝ).pinvᵀ = (G.lapMatrix ℝ).pinvᴴ := rfl
      have hconj := Matrix.isMoorePenroseInverse_conjTranspose_iff.mpr h1
      rwa [show (G.lapMatrix ℝ)ᴴ = G.lapMatrix ℝ from hsymm] at hconj
    exact (Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr h2).symm
  rw [monodromyDot_def, monodromyDot_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    hpinvT, dotProduct_comm]

theorem monodromyPairing_symm (d₁ d₂ : V → ℤ) :
    monodromyPairing G d₁ d₂ = monodromyPairing G d₂ d₁ := by
  rw [monodromyPairing_def, monodromyPairing_def, monodromyDot_symm]

@[simp]
theorem monodromyDot_zero_left (d₂ : V → ℤ) :
    monodromyDot G 0 d₂ = 0 := by
  simp [monodromyDot_def, dotProduct]

@[simp]
theorem monodromyDot_zero_right (d₁ : V → ℤ) :
    monodromyDot G d₁ 0 = 0 := by
  rw [monodromyDot_symm, monodromyDot_zero_left]

@[simp]
theorem monodromyDot_add_left (d₁ d₁' d₂ : V → ℤ) :
    monodromyDot G (d₁ + d₁') d₂ = monodromyDot G d₁ d₂ + monodromyDot G d₁' d₂ := by
  simp only [monodromyDot_def, Pi.add_apply, Int.cast_add]
  exact add_dotProduct _ _ _

@[simp]
theorem monodromyDot_add_right (d₁ d₂ d₂' : V → ℤ) :
    monodromyDot G d₁ (d₂ + d₂') = monodromyDot G d₁ d₂ + monodromyDot G d₁ d₂' := by
  rw [monodromyDot_symm, monodromyDot_add_left, monodromyDot_symm G d₂ d₁,
    monodromyDot_symm G d₂' d₁]

@[simp]
theorem monodromyDot_neg_left (d₁ d₂ : V → ℤ) :
    monodromyDot G (-d₁) d₂ = -monodromyDot G d₁ d₂ := by
  simp only [monodromyDot_def, Pi.neg_apply, Int.cast_neg]
  exact neg_dotProduct _ _

theorem monodromyDot_zsmul_left (c : ℤ) (d₁ d₂ : V → ℤ) :
    monodromyDot G (c • d₁) d₂ = (c : ℝ) * monodromyDot G d₁ d₂ := by
  simp only [monodromyDot_def]
  have h : (fun v ↦ ((c • d₁) v : ℝ)) = (c : ℝ) • fun v ↦ (d₁ v : ℝ) := by
    ext v; simp
  rw [h, smul_dotProduct, smul_eq_mul]

theorem monodromyDot_zsmul_right (c : ℤ) (d₁ d₂ : V → ℤ) :
    monodromyDot G d₁ (c • d₂) = (c : ℝ) * monodromyDot G d₁ d₂ := by
  rw [monodromyDot_symm, monodromyDot_zsmul_left, monodromyDot_symm]

end MonodromyPairing

/-! ### 2. Critical-Group Pairing, Symmetry, and Nondegeneracy -/

section CriticalGroupPairing

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If `d` is linearly equivalent to `0` and `d'` has degree zero, then `monodromyDot G d d'`
is an integer. -/
theorem monodromyDot_mem_range_intCast_of_divisorEquiv_zero (hG : G.Connected) {d : V → ℤ}
    (hd : G.DivisorEquiv d 0) (d' : degZeroDivisors V) :
    ∃ k : ℤ, (k : ℝ) = monodromyDot G d d'.1 := by
  obtain ⟨v, hv⟩ := (G.divisorEquiv_zero_iff_mem_range_lapMatrix d).mp hd
  rw [Matrix.mulVecLin_apply] at hv
  let q : V := hG.nonempty.some
  let u' : V → ℝ := fun w ↦
    if hw : w = q then 0
    else (((G.lapMatrix ℝ).submatrix (Subtype.val : {x : V // x ≠ q} → V) Subtype.val)⁻¹ *ᵥ
      fun z : {x : V // x ≠ q} ↦ (d'.1 z.1 : ℝ)) ⟨w, hw⟩
  have hu' : G.lapMatrix ℝ *ᵥ u' = fun w ↦ (d'.1 w : ℝ) :=
    exists_extend_zero_lapMatrix_mulVec hG q d'
  have hd_cast : (fun w ↦ (d w : ℝ)) = G.lapMatrix ℝ *ᵥ fun w ↦ (v w : ℝ) := by
    ext w
    have hw := congrFun hv w
    rw [← hw, lapMatrix_real_eq_map]
    simp [Matrix.mulVec, dotProduct]
  have hMP := Matrix.isMoorePenroseInverse_pinv (G.lapMatrix ℝ)
  have hsymm : (G.lapMatrix ℝ)ᵀ = G.lapMatrix ℝ := G.isSymm_lapMatrix ℝ
  have hval : monodromyDot G d d'.1 = (v ⬝ᵥ d'.1 : ℤ) := by
    rw [monodromyDot_def, hd_cast, ← hu']
    calc (G.lapMatrix ℝ *ᵥ fun w ↦ (v w : ℝ)) ⬝ᵥ
          ((G.lapMatrix ℝ).pinv *ᵥ (G.lapMatrix ℝ *ᵥ u'))
        = (((G.lapMatrix ℝ)ᵀ *ᵥ fun w ↦ (v w : ℝ)) ᵥ* (G.lapMatrix ℝ).pinv) ⬝ᵥ
            (G.lapMatrix ℝ *ᵥ u') := by
          rw [hsymm, Matrix.dotProduct_mulVec]
      _ = ((fun w ↦ (v w : ℝ)) ᵥ* (G.lapMatrix ℝ * (G.lapMatrix ℝ).pinv)) ⬝ᵥ
            (G.lapMatrix ℝ *ᵥ u') := by
          rw [Matrix.mulVec_transpose, Matrix.vecMul_vecMul]
      _ = ((fun w ↦ (v w : ℝ)) ᵥ*
            (G.lapMatrix ℝ * (G.lapMatrix ℝ).pinv * G.lapMatrix ℝ)) ⬝ᵥ u' := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc]
      _ = ((fun w ↦ (v w : ℝ)) ᵥ* G.lapMatrix ℝ) ⬝ᵥ u' := by rw [hMP.1]
      _ = (fun w ↦ (v w : ℝ)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ u') := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = (fun w ↦ (v w : ℝ)) ⬝ᵥ fun w ↦ (d'.1 w : ℝ) := by rw [hu']
      _ = ((v ⬝ᵥ d'.1 : ℤ) : ℝ) := by simp [dotProduct]
  exact ⟨v ⬝ᵥ d'.1, hval.symm⟩

/-- `monodromyPairing G d₁.1 d₂.1` depends only on the chip-firing classes in `G.criticalGroup`. -/
theorem monodromyPairing_congr (hG : G.Connected) {d₁ d₁' d₂ d₂' : degZeroDivisors V}
    (h₁ : G.DivisorEquiv d₁.1 d₁'.1) (h₂ : G.DivisorEquiv d₂.1 d₂'.1) :
    monodromyPairing G d₁.1 d₂.1 = monodromyPairing G d₁'.1 d₂'.1 := by
  have hdiff₁ : monodromyPairing G (d₁.1 - d₁'.1) d₂.1 = 0 := by
    rw [monodromyPairing_def]
    have hd : G.DivisorEquiv (d₁.1 - d₁'.1) 0 := by
      rw [G.divisorEquiv_zero_iff_mem_range_lapMatrix,
        ← G.divisorEquiv_iff_sub_mem_range_lapMatrix]
      exact h₁
    obtain ⟨k, hk⟩ := monodromyDot_mem_range_intCast_of_divisorEquiv_zero hG hd d₂
    rw [← hk]
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by simp⟩
  have hdiff₂ : monodromyPairing G d₁'.1 (d₂.1 - d₂'.1) = 0 := by
    rw [monodromyPairing_symm, monodromyPairing_def]
    have hd : G.DivisorEquiv (d₂.1 - d₂'.1) 0 := by
      rw [G.divisorEquiv_zero_iff_mem_range_lapMatrix,
        ← G.divisorEquiv_iff_sub_mem_range_lapMatrix]
      exact h₂
    obtain ⟨k, hk⟩ := monodromyDot_mem_range_intCast_of_divisorEquiv_zero hG hd d₁'
    rw [← hk]
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by simp⟩
  have hsub₁ : monodromyPairing G d₁.1 d₂.1 - monodromyPairing G d₁'.1 d₂.1 = 0 := by
    have hlin : monodromyPairing G (d₁.1 - d₁'.1) d₂.1 =
        monodromyPairing G d₁.1 d₂.1 - monodromyPairing G d₁'.1 d₂.1 := by
      rw [monodromyPairing_def, monodromyPairing_def, monodromyPairing_def,
        show d₁.1 - d₁'.1 = d₁.1 + -d₁'.1 from sub_eq_add_neg _ _,
        monodromyDot_add_left, monodromyDot_neg_left, AddCircle.coe_add, AddCircle.coe_neg,
        ← sub_eq_add_neg]
    exact hlin.symm.trans hdiff₁
  have hsub₂ : monodromyPairing G d₁'.1 d₂.1 - monodromyPairing G d₁'.1 d₂'.1 = 0 := by
    have hlin : monodromyPairing G d₁'.1 (d₂.1 - d₂'.1) =
        monodromyPairing G d₁'.1 d₂.1 - monodromyPairing G d₁'.1 d₂'.1 := by
      rw [monodromyPairing_def, monodromyPairing_def, monodromyPairing_def,
        show d₂.1 - d₂'.1 = d₂.1 + -d₂'.1 from sub_eq_add_neg _ _,
        monodromyDot_add_right, monodromyDot_symm G d₁'.1 (-d₂'.1),
        monodromyDot_neg_left, monodromyDot_symm G d₂'.1 d₁'.1, AddCircle.coe_add,
        AddCircle.coe_neg, ← sub_eq_add_neg]
    exact hlin.symm.trans hdiff₂
  rw [sub_eq_zero.mp hsub₁, sub_eq_zero.mp hsub₂]

private noncomputable def liftCrit {A : Type*} [AddCommGroup A] (hG : G.Connected)
    (f : degZeroDivisors V →+ A) (hf : ∀ d : degZeroDivisors V, G.DivisorEquiv d.1 0 → f d = 0) :
    G.criticalGroup →+ A where
  toFun y := f (hG.toCriticalGroup_surjective y).choose
  map_zero' := by
    have h0 := (hG.toCriticalGroup_surjective (0 : G.criticalGroup)).choose_spec
    exact hf _ ((hG.toCriticalGroup_eq_zero_iff _).mp h0)
  map_add' x y := by
    have hxy := (hG.toCriticalGroup_surjective (x + y)).choose_spec
    have hx := (hG.toCriticalGroup_surjective x).choose_spec
    have hy := (hG.toCriticalGroup_surjective y).choose_spec
    set dxy := (hG.toCriticalGroup_surjective (x + y)).choose
    set dx := (hG.toCriticalGroup_surjective x).choose
    set dy := (hG.toCriticalGroup_surjective y).choose
    have hker : hG.toCriticalGroup (dxy - (dx + dy)) = 0 := by
      rw [map_sub, map_add, hxy, hx, hy, sub_self]
    have hsub : f (dxy - (dx + dy)) = 0 := hf _ ((hG.toCriticalGroup_eq_zero_iff _).mp hker)
    rw [map_sub, map_add, sub_eq_zero] at hsub
    exact hsub

private lemma liftCrit_apply {A : Type*} [AddCommGroup A] (hG : G.Connected)
    (f : degZeroDivisors V →+ A) (hf : ∀ d : degZeroDivisors V, G.DivisorEquiv d.1 0 → f d = 0)
    (d : degZeroDivisors V) :
    liftCrit hG f hf (hG.toCriticalGroup d) = f d := by
  have hd := (hG.toCriticalGroup_surjective (hG.toCriticalGroup d)).choose_spec
  set d' := (hG.toCriticalGroup_surjective (hG.toCriticalGroup d)).choose
  have hker : hG.toCriticalGroup (d' - d) = 0 := by
    rw [map_sub, hd, sub_self]
  have hsub : f (d' - d) = 0 := hf _ ((hG.toCriticalGroup_eq_zero_iff _).mp hker)
  rw [map_sub, sub_eq_zero] at hsub
  exact hsub

private noncomputable def monodromyPairingRightHom
    (d₁ : degZeroDivisors V) : degZeroDivisors V →+ AddCircle (1 : ℝ) where
  toFun d₂ := monodromyPairing G d₁.1 d₂.1
  map_zero' := by simp [monodromyPairing_def]
  map_add' a b := by
    rw [AddSubgroup.coe_add, monodromyPairing_def, monodromyDot_add_right, AddCircle.coe_add,
      monodromyPairing_def, monodromyPairing_def]

private lemma monodromyPairingRightHom_ker
    (hG : G.Connected) (d₁ d₂ : degZeroDivisors V) (hd₂ : G.DivisorEquiv d₂.1 0) :
    monodromyPairingRightHom (G := G) d₁ d₂ = 0 := by
  simpa [monodromyPairingRightHom, monodromyPairing_def] using
    monodromyPairing_congr hG (G.divisorEquiv_refl d₁.1) (d₂' := 0) hd₂

private noncomputable def criticalGroupPairingAux (hG : G.Connected) :
    degZeroDivisors V →+ G.criticalGroup →+ AddCircle (1 : ℝ) where
  toFun d₁ :=
    liftCrit hG (monodromyPairingRightHom (G := G) d₁) (monodromyPairingRightHom_ker hG d₁)
  map_zero' := by
    ext y
    obtain ⟨d₂, rfl⟩ := hG.toCriticalGroup_surjective y
    change liftCrit hG (monodromyPairingRightHom (G := G) 0) (monodromyPairingRightHom_ker hG 0)
      (hG.toCriticalGroup d₂) = 0
    rw [liftCrit_apply]
    simp [monodromyPairingRightHom, monodromyPairing_def]
  map_add' a b := by
    ext y
    obtain ⟨d₂, rfl⟩ := hG.toCriticalGroup_surjective y
    change liftCrit hG (monodromyPairingRightHom (G := G) (a + b))
        (monodromyPairingRightHom_ker hG (a + b)) (hG.toCriticalGroup d₂) =
      liftCrit hG (monodromyPairingRightHom (G := G) a) (monodromyPairingRightHom_ker hG a)
        (hG.toCriticalGroup d₂) +
      liftCrit hG (monodromyPairingRightHom (G := G) b) (monodromyPairingRightHom_ker hG b)
        (hG.toCriticalGroup d₂)
    rw [liftCrit_apply, liftCrit_apply, liftCrit_apply]
    simp [monodromyPairingRightHom, monodromyPairing_def]

/-- Shokrieh's monodromy pairing on the graph critical group `G.criticalGroup`. -/
noncomputable def criticalGroupPairing (hG : G.Connected) :
    G.criticalGroup →+ G.criticalGroup →+ AddCircle (1 : ℝ) :=
  liftCrit hG (criticalGroupPairingAux hG) fun d₁ hd₁ ↦ by
    ext y
    obtain ⟨d₂, rfl⟩ := hG.toCriticalGroup_surjective y
    change liftCrit hG (monodromyPairingRightHom (G := G) d₁) (monodromyPairingRightHom_ker hG d₁)
      (hG.toCriticalGroup d₂) = 0
    rw [liftCrit_apply]
    simpa [monodromyPairingRightHom, monodromyPairing_def] using
      monodromyPairing_congr hG (d₁' := 0) hd₁ (G.divisorEquiv_refl d₂.1)

@[simp, grind =]
theorem criticalGroupPairing_toCriticalGroup (hG : G.Connected) (d₁ d₂ : degZeroDivisors V) :
    criticalGroupPairing hG (hG.toCriticalGroup d₁) (hG.toCriticalGroup d₂) =
      monodromyPairing G d₁.1 d₂.1 := by
  change liftCrit hG (criticalGroupPairingAux hG) _ (hG.toCriticalGroup d₁)
    (hG.toCriticalGroup d₂) = monodromyPairing G d₁.1 d₂.1
  rw [liftCrit_apply]
  change liftCrit hG (monodromyPairingRightHom (G := G) d₁) (monodromyPairingRightHom_ker hG d₁)
    (hG.toCriticalGroup d₂) = monodromyPairing G d₁.1 d₂.1
  rw [liftCrit_apply]
  rfl

theorem criticalGroupPairing_symm (hG : G.Connected) (x y : G.criticalGroup) :
    criticalGroupPairing hG x y = criticalGroupPairing hG y x := by
  obtain ⟨d₁, rfl⟩ := hG.toCriticalGroup_surjective x
  obtain ⟨d₂, rfl⟩ := hG.toCriticalGroup_surjective y
  rw [criticalGroupPairing_toCriticalGroup, criticalGroupPairing_toCriticalGroup,
    monodromyPairing_symm]

/-- **Nondegeneracy** of Shokrieh's monodromy pairing on `G.criticalGroup`. -/
theorem criticalGroupPairing_eq_zero_left_iff (hG : G.Connected) (x : G.criticalGroup) :
    (∀ y : G.criticalGroup, criticalGroupPairing hG x y = 0) ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun hx y ↦ by rw [hx, map_zero, AddMonoidHom.zero_apply]⟩
  obtain ⟨d, rfl⟩ := hG.toCriticalGroup_surjective x
  rw [hG.toCriticalGroup_eq_zero_iff, G.divisorEquiv_zero_iff_mem_range_lapMatrix]
  let q : V := hG.nonempty.some
  let val : {v : V // v ≠ q} → V := Subtype.val
  let LrR : Matrix {v : V // v ≠ q} {v : V // v ≠ q} ℝ := (G.lapMatrix ℝ).submatrix val val
  let zR : {v : V // v ≠ q} → ℝ := LrR⁻¹ *ᵥ fun v ↦ (d.1 v.1 : ℝ)
  have hz_int : ∀ v : {w : V // w ≠ q}, ∃ k : ℤ, (k : ℝ) = zR v := fun v ↦ by
    let e_v : degZeroDivisors V := ⟨Pi.single v.1 1 - Pi.single q 1, by
      rw [mem_degZeroDivisors_iff, divisorDeg_sub, divisorDeg_single, divisorDeg_single, sub_self]⟩
    have h0 := h (hG.toCriticalGroup e_v)
    rw [criticalGroupPairing_toCriticalGroup, monodromyPairing_def,
      monodromyDot_eq_reduced G hG q] at h0
    have hdot : (fun w : {x : V // x ≠ q} ↦ (d.1 w.1 : ℝ)) ⬝ᵥ
        (LrR⁻¹ *ᵥ fun w : {x : V // x ≠ q} ↦ (e_v.1 w.1 : ℝ)) = zR v := by
      have hev_sub : (fun w : {x : V // x ≠ q} ↦ (e_v.1 w.1 : ℝ)) = Pi.single v (1 : ℝ) := by
        ext w
        simp only [e_v, Pi.sub_apply, Pi.single_apply, Int.cast_sub]
        have hwq : w.1 ≠ q := w.2
        simp [hwq, Subtype.ext_iff]
      have hLrSymm : LrRᵀ = LrR := by
        ext i j; exact congrFun (congrFun (G.isSymm_lapMatrix ℝ) i.1) j.1
      have hLrInvSymm : (LrR⁻¹)ᵀ = LrR⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, hLrSymm]
      rw [hev_sub, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hLrInvSymm]
      change zR ⬝ᵥ Pi.single v (1 : ℝ) = zR v
      simp [dotProduct, Pi.single_apply]
    rw [hdot] at h0
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
    exact ⟨k, by simpa using hk⟩
  choose zZ hzZ using hz_int
  let uZ : V → ℤ := fun w ↦ if hw : w = q then 0 else zZ ⟨w, hw⟩
  have hcast_u : (fun w ↦ (uZ w : ℝ)) =
      fun w ↦ if hw : w = q then 0 else zR ⟨w, hw⟩ := by
    ext w; by_cases hw : w = q
    · simp [uZ, hw]
    · simp [uZ, hw, hzZ ⟨w, hw⟩]
  have hmulR : G.lapMatrix ℝ *ᵥ (fun w ↦ (uZ w : ℝ)) = fun w ↦ (d.1 w : ℝ) := by
    rw [hcast_u]
    exact exists_extend_zero_lapMatrix_mulVec hG q d
  refine ⟨uZ, funext fun w ↦ Int.cast_injective (α := ℝ) ?_⟩
  have hw := congrFun hmulR w
  rw [lapMatrix_real_eq_map] at hw
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hw

end CriticalGroupPairing

/-! ### 3. Sandpile Stabilization Bridge on `Option V` -/

section SinkLift

variable {V : Type*} [Fintype V]

/-- Lift a non-sink configuration `c : V → ℤ` to a degree-zero divisor on `Option V` by placing
`-∑ v, c v` at the sink `none`. -/
def sinkLiftDegZero (c : V → ℤ) : degZeroDivisors (Option V) :=
  ⟨Option.elim' (-∑ v : V, c v) c, by
    rw [mem_degZeroDivisors_iff, divisorDeg_def, Fintype.sum_option]
    simp⟩

@[simp, grind =]
theorem sinkLiftDegZero_apply_none (c : V → ℤ) :
    (sinkLiftDegZero c).1 none = -∑ v : V, c v := by rfl

@[simp, grind =]
theorem sinkLiftDegZero_apply_some (c : V → ℤ) (v : V) :
    (sinkLiftDegZero c).1 (some v) = c v := by rfl

theorem sinkLiftDegZero_add (c₁ c₂ : V → ℤ) :
    sinkLiftDegZero (c₁ + c₂) = sinkLiftDegZero c₁ + sinkLiftDegZero c₂ := by
  apply Subtype.ext; ext x; cases x with
  | none => simp [Finset.sum_add_distrib]; ring
  | some v => rfl

theorem sinkLiftDegZero_nsmul (k : ℕ) (c : V → ℤ) :
    sinkLiftDegZero (k • c) = k • sinkLiftDegZero c := by
  induction k with
  | zero =>
    apply Subtype.ext; ext x; cases x <;> simp
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul, sinkLiftDegZero_add, ih]

end SinkLift

section StabilizationBridge

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph (Option V)) [DecidableRel G.Adj]

/-- Toppling an unstable vertex `v : V` preserves the chip-firing class of `sinkLiftDegZero`. -/
theorem divisorEquiv_sinkLiftDegZero_detToppleAt {c : V → ℕ} {v : V}
    (hv : G.degree (some v) ≤ c v) :
    G.DivisorEquiv (sinkLiftDegZero (fun u ↦ (G.detToppleAt c v u : ℤ))).1
      (sinkLiftDegZero (fun u ↦ (c u : ℤ))).1 := by
  refine ⟨-Pi.single (some v) 1, ?_⟩
  have hsingle : ∀ x : Option V,
      G.chipFire (sinkLiftDegZero (fun u ↦ (G.detToppleAt c v u : ℤ))).1 (-Pi.single (some v) 1) x =
        (sinkLiftDegZero (fun u ↦ (c u : ℤ))).1 x := by
    have hsome : ∀ u : V,
        G.chipFire (sinkLiftDegZero (fun w ↦ (G.detToppleAt c v w : ℤ))).1
          (-Pi.single (some v) 1) (some u) = c u := fun u ↦ by
      simp_rw [G.chipFire_neg_single_apply, sinkLiftDegZero_apply_some]
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte, detToppleAt_self]
        omega
      · have hne : some u ≠ some v := fun h ↦ huv (Option.some.inj h)
        simp only [hne, ↓reduceIte]
        rw [G.detToppleAt_of_ne c huv]
        by_cases hadj : G.Adj (some u) (some v)
        · have hadj' : G.Adj (some v) (some u) := hadj.symm
          simp [hadj']
        · have hadj' : ¬ G.Adj (some v) (some u) := fun h ↦ hadj h.symm
          simp [hadj']
    intro x
    cases x with
    | some u => exact hsome u
    | none =>
      have hdeg1 := G.sum_chipFire (sinkLiftDegZero (fun w ↦ (G.detToppleAt c v w : ℤ))).1
        (-Pi.single (some v) 1)
      have h0a : ∑ y : Option V, (sinkLiftDegZero (fun w ↦ (G.detToppleAt c v w : ℤ))).1 y = 0 := by
        rw [← divisorDeg_def, ← mem_degZeroDivisors_iff]
        exact (sinkLiftDegZero _).2
      have h0b : ∑ y : Option V, (sinkLiftDegZero (fun w ↦ (c w : ℤ))).1 y = 0 := by
        rw [← divisorDeg_def, ← mem_degZeroDivisors_iff]
        exact (sinkLiftDegZero _).2
      rw [h0a, Fintype.sum_option] at hdeg1
      rw [Fintype.sum_option] at h0b
      simp_rw [hsome] at hdeg1
      simp only [sinkLiftDegZero_apply_some] at h0b
      linarith
  exact funext hsingle

/-- Deterministic stabilization `G.detStab hG c` preserves the linear equivalence class of
`sinkLiftDegZero`. -/
theorem divisorEquiv_sinkLiftDegZero_detStab (hG : G.Connected) (c : V → ℕ) :
    G.DivisorEquiv (sinkLiftDegZero (fun u ↦ ((G.detStab hG c).1 u : ℤ))).1
      (sinkLiftDegZero (fun u ↦ (c u : ℤ))).1 := by
  have hrel := G.reflTransGen_detToppleStep_detStab hG c
  suffices hgen : ∀ a b : V → ℕ, Relation.ReflTransGen G.DetToppleStep a b →
      G.DivisorEquiv (sinkLiftDegZero (fun u ↦ (b u : ℤ))).1
        (sinkLiftDegZero (fun u ↦ (a u : ℤ))).1 from
    hgen c (G.detStab hG c).1 hrel
  intro a b h
  induction h with
  | refl => exact G.divisorEquiv_refl _
  | @tail b d _ hstep ih =>
    rcases hstep with ⟨v, hv, rfl⟩
    exact (divisorEquiv_sinkLiftDegZero_detToppleAt G hv).trans ih

/-- Stabilization of `x • c₁` to `c₂` implies `x • [sinkLift c₁] = [sinkLift c₂]` in
`G.criticalGroup`. -/
theorem nsmul_toCriticalGroup_sinkLift_eq_of_detStab (hG : G.Connected) {x : ℕ}
    {c₁ c₂ : V → ℕ} (h : (G.detStab hG (x • c₁)).1 = c₂) :
    x • hG.toCriticalGroup (sinkLiftDegZero (fun u ↦ (c₁ u : ℤ))) =
      hG.toCriticalGroup (sinkLiftDegZero (fun u ↦ (c₂ u : ℤ))) := by
  have hcast : (fun u ↦ ((x • c₁) u : ℤ)) = x • (fun u ↦ (c₁ u : ℤ)) := by
    ext u; simp
  rw [← h, (hG.toCriticalGroup_eq_iff _ _).mpr (divisorEquiv_sinkLiftDegZero_detStab G hG (x • c₁)),
    hcast, sinkLiftDegZero_nsmul, map_nsmul]

/-- The dual divisor `(deg(v) - 1 - c(v))` lifted to degree zero is `none`-reduced whenever
`c : G.StableSandpile` is Dhar-allowed. -/
theorem isQReduced_maxStableSub_of_isDharAllowed {c : G.StableSandpile} (hc : G.IsDharAllowed c.1) :
    G.IsQReduced none
      (sinkLiftDegZero (fun u ↦ (G.degree (some u) : ℤ) - 1 - (c.1 u : ℤ))).1 := by
  classical
  rw [isQReduced_iff]
  refine ⟨fun x hx ↦ ?_, fun S hSne hnoneS ↦ ?_⟩
  · cases x with
    | none => exact absurd rfl hx
    | some u =>
      rw [sinkLiftDegZero_apply_some]
      have hlt : c.1 u < G.degree (some u) := c.2 u
      omega
  · let U : Finset V := Finset.univ.filter fun u : V ↦ some u ∈ S
    have hU : U.Nonempty := by
      obtain ⟨x, hxS⟩ := hSne
      cases x with
      | none => exact absurd hxS hnoneS
      | some u => exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hxS⟩⟩
    obtain ⟨u, huU, hu_le⟩ := hc U hU
    have huS : some u ∈ S := (Finset.mem_filter.mp huU).2
    refine ⟨some u, huS, ?_⟩
    rw [G.chipFire_apply, sinkLiftDegZero_apply_some]
    simp only [huS, ↓reduceIte, mul_one]
    let emb : V ↪ Option V := ⟨Option.some, Option.some_injective V⟩
    have hfilt :
        (U.filter fun w ↦ G.Adj (some u) (some w)).map emb =
          (G.neighborFinset (some u)).filter (· ∈ S) := by
      ext y
      cases y with
      | none => simp [hnoneS]
      | some w =>
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          G.mem_neighborFinset, emb, Function.Embedding.coeFn_mk, Option.some.injEq, U]
        exact ⟨fun ⟨a, ⟨haS, hadj⟩, haw⟩ ↦ ⟨haw ▸ hadj, haw ▸ haS⟩,
          fun ⟨hadj, hwS⟩ ↦ ⟨w, ⟨hwS, hadj⟩, rfl⟩⟩
    have hsum : ∑ y ∈ G.neighborFinset (some u), (if y ∈ S then (1 : ℤ) else 0) =
        (((G.neighborFinset (some u)).filter (· ∈ S)).card : ℤ) := by
      simp [Finset.filter_mem_eq_inter]
    have hcard : ((G.neighborFinset (some u)).filter (· ∈ S)).card =
        (U.filter fun w ↦ G.Adj (some u) (some w)).card := by
      rw [← hfilt, Finset.card_map]
    rw [hsum, hcard]
    omega

/-- Two Dhar-allowed stable configurations with linearly equivalent `sinkLiftDegZero` divisors are
equal. -/
theorem eq_of_isDharAllowed_of_divisorEquiv_sinkLift {c₁ c₂ : G.StableSandpile}
    (hc₁ : G.IsDharAllowed c₁.1) (hc₂ : G.IsDharAllowed c₂.1)
    (heq : G.DivisorEquiv (sinkLiftDegZero (fun u ↦ (c₁.1 u : ℤ))).1
      (sinkLiftDegZero (fun u ↦ (c₂.1 u : ℤ))).1) : c₁ = c₂ := by
  let D₁ := sinkLiftDegZero (fun u ↦ (G.degree (some u) : ℤ) - 1 - (c₁.1 u : ℤ))
  let D₂ := sinkLiftDegZero (fun u ↦ (G.degree (some u) : ℤ) - 1 - (c₂.1 u : ℤ))
  have hdiff : D₁.1 - D₂.1 =
      -((sinkLiftDegZero (fun u ↦ (c₁.1 u : ℤ))).1 -
        (sinkLiftDegZero (fun u ↦ (c₂.1 u : ℤ))).1) := by
    ext x; cases x with
    | some u => simp [D₁, D₂]
    | none =>
      simp only [Pi.sub_apply, Pi.neg_apply, D₁, D₂, sinkLiftDegZero_apply_none,
        Finset.sum_sub_distrib]
      ring
  obtain ⟨v, hv⟩ := (G.divisorEquiv_iff_sub_mem_range_lapMatrix _ _).mp heq
  have hD : G.DivisorEquiv D₁.1 D₂.1 := by
    rw [G.divisorEquiv_iff_sub_mem_range_lapMatrix]
    exact ⟨-v, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_neg, ← Matrix.mulVecLin_apply,
      hv, hdiff]⟩
  have hDeq := eq_of_isQReduced_of_divisorEquiv (isQReduced_maxStableSub_of_isDharAllowed G hc₁)
    (isQReduced_maxStableSub_of_isDharAllowed G hc₂) hD
  ext u
  have hu := congrFun hDeq (some u)
  simp only [sinkLiftDegZero_apply_some] at hu
  omega

/-- If `x • c₁` and `c₂` are both Dhar-allowed (with `c₂` stable) and `x • [sinkLift c₁] =
[sinkLift c₂]` in `G.criticalGroup`, then `G.detStab hG (x • c₁) = c₂`. -/
theorem detStab_eq_of_nsmul_toCriticalGroup_eq (hG : G.Connected) {x : ℕ}
    {c₁ : V → ℕ} {c₂ : G.StableSandpile} (hx : G.IsDharAllowed (x • c₁))
    (hc₂ : G.IsDharAllowed c₂.1)
    (hcrit : x • hG.toCriticalGroup (sinkLiftDegZero (fun u ↦ (c₁ u : ℤ))) =
      hG.toCriticalGroup (sinkLiftDegZero (fun u ↦ (c₂.1 u : ℤ)))) :
    G.detStab hG (x • c₁) = c₂ := by
  have hs_dhar : G.IsDharAllowed (G.detStab hG (x • c₁)).1 :=
    G.isDharAllowed_of_reflTransGen_detToppleStep hx (G.reflTransGen_detToppleStep_detStab hG _)
  have h1 : G.DivisorEquiv (sinkLiftDegZero (fun u ↦ ((G.detStab hG (x • c₁)).1 u : ℤ))).1
      (sinkLiftDegZero (fun u ↦ ((x • c₁) u : ℤ))).1 :=
    divisorEquiv_sinkLiftDegZero_detStab G hG (x • c₁)
  have h2 : G.DivisorEquiv (sinkLiftDegZero (fun u ↦ ((x • c₁) u : ℤ))).1
      (sinkLiftDegZero (fun u ↦ (c₂.1 u : ℤ))).1 := by
    have hcast : (fun u ↦ ((x • c₁) u : ℤ)) = x • (fun u ↦ (c₁ u : ℤ)) := by
      ext u; simp
    rw [hcast, sinkLiftDegZero_nsmul, ← hG.toCriticalGroup_eq_iff, map_nsmul]
    exact hcrit
  exact eq_of_isDharAllowed_of_divisorEquiv_sinkLift G hs_dhar hc₂ (h1.trans h2)

end StabilizationBridge

/-! ### 4. General Shokrieh DLP Reduction -/

section ShokriehDLP

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Shokrieh's pairing-reduction equivalence**: if a family `{g j | j : ι}` generates
`G.criticalGroup`, then `(x : ℤ) • c₁ = c₂` holds if and only if
`(x : ℤ) • criticalGroupPairing hG c₁ (g j) = criticalGroupPairing hG c₂ (g j)` for every `j`. -/
theorem zsmul_eq_iff_forall_criticalGroupPairing_eq (hG : G.Connected) {ι : Type*}
    {g : ι → G.criticalGroup} (hgen : AddSubgroup.closure (Set.range g) = ⊤)
    (c₁ c₂ : G.criticalGroup) (x : ℤ) :
    x • c₁ = c₂ ↔
      ∀ j : ι, x • criticalGroupPairing hG c₁ (g j) = criticalGroupPairing hG c₂ (g j) := by
  refine ⟨fun hx j ↦ by rw [← hx, map_zsmul, AddMonoidHom.zsmul_apply], fun hpair ↦ ?_⟩
  rw [← sub_eq_zero, ← criticalGroupPairing_eq_zero_left_iff hG]
  let K : AddSubgroup G.criticalGroup :=
    { carrier := {y : G.criticalGroup | criticalGroupPairing hG (x • c₁ - c₂) y = 0}
      zero_mem' := map_zero _
      add_mem' := fun ha hb ↦ by change _ = 0; rw [map_add, ha, hb, add_zero]
      neg_mem' := fun ha ↦ by change _ = 0; rw [map_neg, ha, neg_zero] }
  have htop : K = ⊤ := by
    rw [← top_le_iff, ← hgen, AddSubgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    change criticalGroupPairing hG (x • c₁ - c₂) (g j) = 0
    rw [map_sub, AddMonoidHom.sub_apply, map_zsmul, AddMonoidHom.zsmul_apply, hpair j, sub_self]
  intro y
  have hy : y ∈ K := htop.symm ▸ AddSubgroup.mem_top y
  exact hy

/-- Rational congruence form of a pairing equation `(x : ℤ) • (a / m) = b / m` in
`AddCircle (1 : ℝ)`. -/
theorem zsmul_div_addCircle_eq_div_iff {a b : ℤ} {m : ℕ} (hm : m ≠ 0) (x : ℤ) :
    x • (((a : ℝ) / (m : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
        (((b : ℝ) / (m : ℝ) : ℝ) : AddCircle (1 : ℝ)) ↔
      (m : ℤ) ∣ (a * x - b) := by
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, ← sub_eq_zero, ← AddCircle.coe_sub,
    AddCircle.coe_eq_zero_iff (1 : ℝ)]
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hk' : (k : ℝ) * (m : ℝ) = (a : ℝ) * (x : ℝ) - (b : ℝ) := by
      have h1 : (k : ℝ) = (x : ℝ) * ((a : ℝ) / (m : ℝ)) - (b : ℝ) / (m : ℝ) := by
        simpa [zsmul_one] using hk
      field_simp [hmR] at h1
      linarith
    exact_mod_cast (show ((a * x - b : ℤ) : ℝ) = (((m : ℤ) * k : ℤ) : ℝ) by
      push_cast; linarith)
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hkR : ((a * x - b : ℤ) : ℝ) = ((m * k : ℤ) : ℝ) := congrArg Int.cast hk
    push_cast at hkR
    simp only [zsmul_one]
    field_simp [hmR]
    linarith

/-- Modular arithmetic form of `zsmul_div_addCircle_eq_div_iff`. -/
theorem zsmul_div_addCircle_eq_div_iff_zmod {a b : ℤ} {m : ℕ} (hm : m ≠ 0) (x : ℤ) :
    x • (((a : ℝ) / (m : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
        (((b : ℝ) / (m : ℝ) : ℝ) : AddCircle (1 : ℝ)) ↔
      (a : ZMod m) * (x : ZMod m) = (b : ZMod m) := by
  rw [zsmul_div_addCircle_eq_div_iff hm x, ← sub_eq_zero]
  have hcast : ((a * x - b : ℤ) : ZMod m) = (a : ZMod m) * (x : ZMod m) - (b : ZMod m) := by
    push_cast; rfl
  rw [← hcast]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a * x - b) m).symm

end ShokriehDLP

end Papers.arxiv_2011_08296
