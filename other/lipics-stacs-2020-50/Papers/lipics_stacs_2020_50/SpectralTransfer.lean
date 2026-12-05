module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhanth Mohanty, Ryan O'Donnell, and
   Pedro Paredes, "The SDP Value for Random Two-Eigenvalue CSPs", lipics-stacs-2020-50, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.50. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2020_50.IharaBass

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Connecting the Adjacency and Nomadic Spectrum (Section D)

This module formalizes the deterministic spectral-transfer theorems of Section D of
Mohanty–O'Donnell–Paredes (STACS 2020), derived from the generalized Ihara–Bass formula in
`IharaBass.lean`:

* **Spectral radius of `|B₁|`**: `absBaseNomadicMatrix_rowSum`, `absBaseNomadicMatrix_pow_rowSum`,
  and `absBaseNomadicMatrix_mulVec_ones` showing that every dart has out-degree `α_gr` so the
  all-ones vector is an eigenvector of `|B₁|` with eigenvalue `α_gr`.
* **Deterministic spectral transfer**: `exists_nomadic_eigenvalue_of_adj_gt` (under the sharp
  threshold `(c - 1) λ₁ ≥ -λ₂`, i.e., `c · m₂ ≥ r`), `exists_nomadic_eigenvalue_of_adj_lt`
  (under `(c - 1)(-λ₂) ≥ λ₁`, i.e., `c · m₁ ≥ r`), and the unconditional outlier-aware version
  `exists_nomadic_eigenvalue_of_adj_outside_and_ne_outlier`.
* **Trace bridge**: `abs_pow_le_sqrt_trace_pow_mul_transpose` bounding `|μ|^{2k} ≤ tr(B^k (B^k)ᵀ)`
  for any real eigenvalue `μ` of `B`.
-/

public section

namespace Papers.lipics_stacs_2020_50

open scoped BigOperators Matrix
open Matrix

/-- Every dart in the unsigned base nomadic matrix `|B₁|` has out-degree `α_gr` whenever every
atom is a `±1`-weighted two-eigenvalue atom with shared eigenvalues `λ₁, λ₂`. -/
theorem absBaseNomadicMatrix_rowSum {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (hpm : ∀ j, IsPmOneMatrix (A j)) (d₁ : InstanceDart (n := 1) A) :
    ∑ d₂ : InstanceDart (n := 1) A, absBaseNomadicMatrix A d₁ d₂ = alphaGr lam₁ lam₂ c := by
  have hdeg : ∀ (j : Fin c) (i : Fin r),
      ((Finset.univ.filter fun i' : Fin r ↦ A j i i' ≠ 0).card : ℝ) = -(lam₁ * lam₂) := by
    intro j i
    have hsq := (hA j).sum_sq_eq i
    have h1 : ∀ i' : Fin r, (A j i' i) ^ 2 = if A j i i' ≠ 0 then 1 else 0 := by
      intro i'
      rw [(hA j).apply_symm i' i]
      rcases (isPmOneMatrix_iff.mp (hpm j)) i i' with h0 | h1' | hm1
      · simp [h0]
      · simp [h1']
      · simp [hm1]
    simp_rw [h1] at hsq
    rw [Finset.card_filter]
    simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hsq
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : InstanceDart (n := 1) A ↦ d.grp)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  have hgrp : ∀ j : Fin c,
      ∑ d₂ ∈ Finset.univ.filter (fun d : InstanceDart (n := 1) A ↦ d.grp = j),
        absBaseNomadicMatrix A d₁ d₂ =
      if d₁.grp ≠ j then -(lam₁ * lam₂) else 0 := by
    intro j
    by_cases hgj : d₁.grp = j
    · simp only [hgj, ne_eq, not_true_eq_false, ite_false]
      refine Finset.sum_eq_zero fun d₂ hd₂ ↦ ?_
      have hd₂g : d₂.grp = j := (Finset.mem_filter.mp hd₂).2
      simp [absBaseNomadicMatrix_apply, hd₂g, hgj]
    · simp only [ne_eq, hgj, not_false_eq_true, ite_true]
      rw [← hdeg j d₁.tgt]
      have hcard : (Finset.univ.filter fun d₂ : InstanceDart (n := 1) A ↦
          d₂.grp = j ∧ d₁.tgt = d₂.src).card =
          (Finset.univ.filter fun i' : Fin r ↦ A j d₁.tgt i' ≠ 0).card := by
        refine Finset.card_bij (fun d _ ↦ d.tgt) ?_ ?_ ?_
        · intro d hd
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
          rw [← hd.1, hd.2]
          exact d.nonzero
        · intro d₂ hd₂ d₃ hd₃ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₂ hd₃
          have hc : d₂.copy = d₃.copy := Subsingleton.elim _ _
          exact InstanceDart.ext (hd₂.1.trans hd₃.1.symm) hc (hd₂.2.symm.trans hd₃.2) heq
        · intro i' hi'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
          refine ⟨⟨j, 0, d₁.tgt, i', hi'⟩, ?_, rfl⟩
          simp
      have hsum : ∑ d₂ ∈ Finset.univ.filter (fun d : InstanceDart (n := 1) A ↦ d.grp = j),
          absBaseNomadicMatrix A d₁ d₂ =
          ((Finset.univ.filter fun d₂ : InstanceDart (n := 1) A ↦
            d₂.grp = j ∧ d₁.tgt = d₂.src).card : ℝ) := by
        rw [Finset.sum_filter]
        have heq : ∀ d₂ : InstanceDart (n := 1) A,
            (if d₂.grp = j then absBaseNomadicMatrix A d₁ d₂ else 0) =
              if d₂.grp = j ∧ d₁.tgt = d₂.src then 1 else 0 := by
          intro d₂
          by_cases hg : d₂.grp = j
          · subst hg
            simp [absBaseNomadicMatrix_apply, hgj]
          · simp [hg]
        simp_rw [heq, Finset.sum_boole]
      rw [hsum, hcard]
  simp_rw [hgrp]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d₁.grp)]
  simp only [ne_eq, not_true_eq_false, ite_false, zero_add]
  have hconst : ∑ j ∈ Finset.univ.erase d₁.grp,
      (if d₁.grp ≠ j then -(lam₁ * lam₂) else 0) =
      ∑ _ ∈ Finset.univ.erase d₁.grp, (-(lam₁ * lam₂)) :=
    Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1.symm]
  rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, alphaGr_eq]
  have hc1 : 1 ≤ c := by have := d₁.grp.isLt; omega
  rw [Nat.cast_sub hc1, Nat.cast_one]

/-- Every row sum of `|B₁|^k` equals `α_gr^k`. -/
theorem absBaseNomadicMatrix_pow_rowSum {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (hpm : ∀ j, IsPmOneMatrix (A j)) (k : ℕ) (d₁ : InstanceDart (n := 1) A) :
    ∑ d₂ : InstanceDart (n := 1) A, (absBaseNomadicMatrix A ^ k) d₁ d₂ =
      alphaGr lam₁ lam₂ c ^ k := by
  induction k generalizing d₁ with
  | zero =>
      simp [Matrix.one_apply]
  | succ k ih =>
      rw [pow_succ']
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      have hinner : ∀ d₃ : InstanceDart (n := 1) A,
          ∑ d₂ : InstanceDart (n := 1) A,
            absBaseNomadicMatrix A d₁ d₃ * (absBaseNomadicMatrix A ^ k) d₃ d₂ =
          absBaseNomadicMatrix A d₁ d₃ * alphaGr lam₁ lam₂ c ^ k := by
        intro d₃
        rw [← Finset.mul_sum, ih d₃]
      simp_rw [hinner, ← Finset.sum_mul, absBaseNomadicMatrix_rowSum hA hpm d₁, pow_succ']

/-- All entries of `|B₁|^k` are nonnegative. -/
theorem absBaseNomadicMatrix_pow_nonneg {r c : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (k : ℕ) (d₁ d₂ : InstanceDart (n := 1) A) :
    0 ≤ (absBaseNomadicMatrix A ^ k) d₁ d₂ := by
  induction k generalizing d₁ with
  | zero =>
      by_cases h : d₁ = d₂ <;> simp [h]
  | succ k ih =>
      rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_nonneg fun d₃ _ ↦ mul_nonneg ?_ (ih d₃)
      simp only [absBaseNomadicMatrix_apply]
      split_ifs <;> norm_num

/-- **Section D remark**: For any `±1`-weighted two-eigenvalue family, the all-ones vector is an
eigenvector of `|B₁|` with eigenvalue `α_gr = (c - 1)(-λ₁ λ₂)`. -/
theorem absBaseNomadicMatrix_mulVec_ones {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (hpm : ∀ j, IsPmOneMatrix (A j)) :
    absBaseNomadicMatrix A *ᵥ (fun _ ↦ (1 : ℝ)) =
      alphaGr lam₁ lam₂ c • (fun _ ↦ (1 : ℝ)) := by
  ext d₁
  simp [Matrix.mulVec, dotProduct, absBaseNomadicMatrix_rowSum hA hpm d₁]

/-- **Section D deterministic upper spectral transfer**:
Under `c ≥ 2`, `λ₂ < 0 < λ₁`, and the sharp multiplicity threshold `(c - 1) λ₁ ≥ -λ₂`
(equivalently `c · m₂ ≥ r`), any eigenvalue `ν` of `A_I` with `ν > λ₁ + λ₂ + 2√α_gr` induces a
real eigenvalue `μ = ((ν - λ₁ - λ₂) + √((ν - λ₁ - λ₂)² - 4 α_gr)) / 2 > √α_gr` of `B`. -/
theorem exists_nomadic_eigenvalue_of_adj_gt {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (hc : 2 ≤ c) (h1pos : 0 < lam₁) (h2neg : lam₂ < 0)
    (hthresh : -lam₂ ≤ ((c : ℝ) - 1) * lam₁)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n)
    {ν : ℝ} (hν_eig : (instanceAdjMatrix A H ξ - ν • 1).det = 0)
    (hν_gt : lam₁ + lam₂ + 2 * Real.sqrt (alphaGr lam₁ lam₂ c) < ν) :
    let d := ν - (lam₁ + lam₂)
    let μ := (d + Real.sqrt (d ^ 2 - 4 * alphaGr lam₁ lam₂ c)) / 2
    Real.sqrt (alphaGr lam₁ lam₂ c) < μ ∧
      (μ • (1 : Matrix (InstanceDart (n := n) A) _ ℝ) - nomadicMatrix A H ξ).det = 0 := by
  set α := alphaGr lam₁ lam₂ c
  have hα_pos : 0 < α := by
    rw [show α = ((c : ℝ) - 1) * (-(lam₁ * lam₂)) from alphaGr_eq lam₁ lam₂ c]
    have hc1 : (0 : ℝ) < (c : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      linarith
    have hneg : 0 < -(lam₁ * lam₂) := by nlinarith
    exact mul_pos hc1 hneg
  set d := ν - (lam₁ + lam₂)
  have hd_gt : 2 * Real.sqrt α < d := by linarith
  have hdisc_pos : 0 < d ^ 2 - 4 * α := by
    have hsq : (2 * Real.sqrt α) ^ 2 = 4 * α := by
      rw [mul_pow, Real.sq_sqrt hα_pos.le]; ring
    nlinarith [Real.sqrt_nonneg α]
  set μ := (d + Real.sqrt (d ^ 2 - 4 * α)) / 2
  have hμ_gt : Real.sqrt α < μ := by
    have hs : 0 < Real.sqrt (d ^ 2 - 4 * α) := Real.sqrt_pos.mpr hdisc_pos
    dsimp only [μ]
    linarith
  have hμ_pos : 0 < μ := (Real.sqrt_pos.mpr hα_pos).trans hμ_gt
  have hquad_μ : μ ^ 2 - d * μ + α = 0 := by
    have hsq : Real.sqrt (d ^ 2 - 4 * α) ^ 2 = d ^ 2 - 4 * α := Real.sq_sqrt hdisc_pos.le
    dsimp only [μ]
    nlinarith [hsq]
  refine ⟨hμ_gt, ?_⟩
  set t : ℝ := μ⁻¹
  have ht_pos : 0 < t := inv_pos.mpr hμ_pos
  have h1t_ne : 1 + lam₁ * t ≠ 0 := by nlinarith
  have h2t_ne : 1 + lam₂ * t ≠ 0 := by
    intro h0
    have hμ_eq : μ = -lam₂ := by
      have hmul : (1 + lam₂ * μ⁻¹) * μ = 0 := by rw [h0, zero_mul]
      have hsim : μ + lam₂ = 0 := by
        have : lam₂ * μ⁻¹ * μ = lam₂ := by field_simp [hμ_pos.ne']
        linarith
      linarith
    have hother : α = ((c : ℝ) - 1) * lam₁ * (-lam₂) := by
      simp only [α, alphaGr_eq]; ring
    have hgt : α < μ ^ 2 := by
      have : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα_pos.le
      nlinarith [Real.sqrt_nonneg α]
    have hcontra : ((c : ℝ) - 1) * lam₁ < -lam₂ := by
      have h1 : μ * (((c : ℝ) - 1) * lam₁) = α := by rw [hμ_eq, hother]; ring
      have h2 : μ * (((c : ℝ) - 1) * lam₁) < μ * μ := by linarith
      nlinarith
    linarith
  have hL_eq : deformedLaplacian A H ξ lam₁ lam₂ t = (-t) • (instanceAdjMatrix A H ξ - ν • 1) := by
    have hcoeff : 1 + (lam₁ + lam₂) * t + α * t ^ 2 = ν * t := by
      have hmul : (1 + (lam₁ + lam₂) * t + α * t ^ 2 - ν * t) * μ ^ 2 = 0 := by
        have htm : t * μ = 1 := inv_mul_cancel₀ hμ_pos.ne'
        have ht2 : t ^ 2 * μ ^ 2 = 1 := by rw [← mul_pow, htm, one_pow]
        have htm2 : t * μ ^ 2 = μ := by
          calc t * μ ^ 2 = (t * μ) * μ := by ring
            _ = μ := by rw [htm, one_mul]
        calc
          (1 + (lam₁ + lam₂) * t + α * t ^ 2 - ν * t) * μ ^ 2
              = μ ^ 2 + (lam₁ + lam₂ - ν) * (t * μ ^ 2) + α * (t ^ 2 * μ ^ 2) := by ring
          _ = μ ^ 2 - d * μ + α := by rw [htm2, ht2]; simp only [d]; ring
          _ = 0 := hquad_μ
      have h0 := (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hμ_pos.ne')
      linarith
    ext u v
    simp only [deformedLaplacian_eq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv
      simp only [ite_true, mul_one]
      linarith [hcoeff]
    · simp only [huv, ite_false, mul_zero]
      ring
  have hdetL : (deformedLaplacian A H ξ lam₁ lam₂ t).det = 0 := by
    rw [hL_eq, Matrix.det_smul, hν_eig, mul_zero]
  have hib := ihara_bass_real hA H ξ t
  rw [hdetL, mul_zero] at hib
  have hdetB0 : (1 - t • nomadicMatrix A H ξ).det = 0 := by
    have hne : (1 + lam₁ * t) ^ (r * n) * (1 + lam₂ * t) ^ (r * n) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ h1t_ne) (pow_ne_zero _ h2t_ne)
    exact (mul_eq_zero.mp hib).resolve_left hne
  have hscale : μ • (1 : Matrix (InstanceDart (n := n) A) _ ℝ) - nomadicMatrix A H ξ =
      μ • (1 - t • nomadicMatrix A H ξ) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hμ_pos.ne', one_smul]
  rw [hscale, Matrix.det_smul, hdetB0, mul_zero]

/-- **Section D deterministic lower spectral transfer**:
Symmetrically, under `(c - 1) (-λ₂) ≥ λ₁` (equivalently `c · m₁ ≥ r`), any eigenvalue `ν` of `A_I`
with `ν < λ₁ + λ₂ - 2√α_gr` induces a real eigenvalue `μ < -√α_gr` of `B`. -/
theorem exists_nomadic_eigenvalue_of_adj_lt {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (hc : 2 ≤ c) (h1pos : 0 < lam₁) (h2neg : lam₂ < 0)
    (hthresh : lam₁ ≤ ((c : ℝ) - 1) * (-lam₂))
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n)
    {ν : ℝ} (hν_eig : (instanceAdjMatrix A H ξ - ν • 1).det = 0)
    (hν_lt : ν < lam₁ + lam₂ - 2 * Real.sqrt (alphaGr lam₁ lam₂ c)) :
    let d := ν - (lam₁ + lam₂)
    let μ := (d - Real.sqrt (d ^ 2 - 4 * alphaGr lam₁ lam₂ c)) / 2
    μ < -Real.sqrt (alphaGr lam₁ lam₂ c) ∧
      (μ • (1 : Matrix (InstanceDart (n := n) A) _ ℝ) - nomadicMatrix A H ξ).det = 0 := by
  set α := alphaGr lam₁ lam₂ c
  have hα_pos : 0 < α := by
    rw [show α = ((c : ℝ) - 1) * (-(lam₁ * lam₂)) from alphaGr_eq lam₁ lam₂ c]
    have hc1 : (0 : ℝ) < (c : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      linarith
    have hneg : 0 < -(lam₁ * lam₂) := by nlinarith
    exact mul_pos hc1 hneg
  set d := ν - (lam₁ + lam₂)
  have hd_lt : d < -(2 * Real.sqrt α) := by linarith
  have hdisc_pos : 0 < d ^ 2 - 4 * α := by
    have hsq : (2 * Real.sqrt α) ^ 2 = 4 * α := by
      rw [mul_pow, Real.sq_sqrt hα_pos.le]; ring
    nlinarith [Real.sqrt_nonneg α]
  set μ := (d - Real.sqrt (d ^ 2 - 4 * α)) / 2
  have hμ_lt : μ < -Real.sqrt α := by
    have hs : 0 < Real.sqrt (d ^ 2 - 4 * α) := Real.sqrt_pos.mpr hdisc_pos
    dsimp only [μ]
    linarith
  have hμ_neg : μ < 0 := hμ_lt.trans (neg_lt_zero.mpr (Real.sqrt_pos.mpr hα_pos))
  have hquad_μ : μ ^ 2 - d * μ + α = 0 := by
    have hsq : Real.sqrt (d ^ 2 - 4 * α) ^ 2 = d ^ 2 - 4 * α := Real.sq_sqrt hdisc_pos.le
    dsimp only [μ]
    nlinarith [hsq]
  refine ⟨hμ_lt, ?_⟩
  set t : ℝ := μ⁻¹
  have ht_neg : t < 0 := inv_lt_zero.mpr hμ_neg
  have h2t_ne : 1 + lam₂ * t ≠ 0 := by nlinarith
  have h1t_ne : 1 + lam₁ * t ≠ 0 := by
    intro h0
    have hμ_eq : μ = -lam₁ := by
      have hmul : (1 + lam₁ * μ⁻¹) * μ = 0 := by rw [h0, zero_mul]
      have hsim : μ + lam₁ = 0 := by
        have : lam₁ * μ⁻¹ * μ = lam₁ := by field_simp [hμ_neg.ne]
        linarith
      linarith
    have hother : α = ((c : ℝ) - 1) * (-lam₂) * lam₁ := by
      simp only [α, alphaGr_eq]; ring
    have hgt : α < μ ^ 2 := by
      have : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα_pos.le
      nlinarith [Real.sqrt_nonneg α]
    have hcontra : ((c : ℝ) - 1) * (-lam₂) < lam₁ := by
      have h1 : lam₁ * (((c : ℝ) - 1) * (-lam₂)) = α := by rw [hother]; ring
      have h2 : lam₁ * (((c : ℝ) - 1) * (-lam₂)) < lam₁ * lam₁ := by
        rw [h1]; nlinarith [hμ_eq]
      nlinarith
    linarith
  have hL_eq : deformedLaplacian A H ξ lam₁ lam₂ t = (-t) • (instanceAdjMatrix A H ξ - ν • 1) := by
    have hcoeff : 1 + (lam₁ + lam₂) * t + α * t ^ 2 = ν * t := by
      have hmul : (1 + (lam₁ + lam₂) * t + α * t ^ 2 - ν * t) * μ ^ 2 = 0 := by
        have htm : t * μ = 1 := inv_mul_cancel₀ hμ_neg.ne
        have ht2 : t ^ 2 * μ ^ 2 = 1 := by rw [← mul_pow, htm, one_pow]
        have htm2 : t * μ ^ 2 = μ := by
          calc t * μ ^ 2 = (t * μ) * μ := by ring
            _ = μ := by rw [htm, one_mul]
        calc
          (1 + (lam₁ + lam₂) * t + α * t ^ 2 - ν * t) * μ ^ 2
              = μ ^ 2 + (lam₁ + lam₂ - ν) * (t * μ ^ 2) + α * (t ^ 2 * μ ^ 2) := by ring
          _ = μ ^ 2 - d * μ + α := by rw [htm2, ht2]; simp only [d]; ring
          _ = 0 := hquad_μ
      have h0 := (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hμ_neg.ne)
      linarith
    ext u v
    simp only [deformedLaplacian_eq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv
      simp only [ite_true, mul_one]
      linarith [hcoeff]
    · simp only [huv, ite_false, mul_zero]
      ring
  have hdetL : (deformedLaplacian A H ξ lam₁ lam₂ t).det = 0 := by
    rw [hL_eq, Matrix.det_smul, hν_eig, mul_zero]
  have hib := ihara_bass_real hA H ξ t
  rw [hdetL, mul_zero] at hib
  have hdetB0 : (1 - t • nomadicMatrix A H ξ).det = 0 := by
    have hne : (1 + lam₁ * t) ^ (r * n) * (1 + lam₂ * t) ^ (r * n) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ h1t_ne) (pow_ne_zero _ h2t_ne)
    exact (mul_eq_zero.mp hib).resolve_left hne
  have hscale : μ • (1 : Matrix (InstanceDart (n := n) A) _ ℝ) - nomadicMatrix A H ξ =
      μ • (1 - t • nomadicMatrix A H ξ) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hμ_neg.ne, one_smul]
  rw [hscale, Matrix.det_smul, hdetB0, mul_zero]

/-- Monotonicity lower bound on the nomadic eigenvalue gap: if `ν ≥ λ₁ + λ₂ + 2√α + ε` (with
`ε > 0`), then the corresponding nomadic eigenvalue `μ` satisfies `μ ≥ √α + δ(α, ε)` where
`δ(α, ε) = (ε + √(4 ε √α + ε²)) / 2 > 0`. -/
theorem nomadic_eigenvalue_gap_lower {α ε d : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hd : 2 * Real.sqrt α + ε ≤ d) :
    Real.sqrt α + (ε + Real.sqrt (4 * ε * Real.sqrt α + ε ^ 2)) / 2 ≤
      (d + Real.sqrt (d ^ 2 - 4 * α)) / 2 := by
  have hsqrt_nn : 0 ≤ Real.sqrt α := Real.sqrt_nonneg α
  have hsq : (2 * Real.sqrt α) ^ 2 = 4 * α := by
    rw [mul_pow, Real.sq_sqrt hα.le]; ring
  have hle : 4 * ε * Real.sqrt α + ε ^ 2 ≤ d ^ 2 - 4 * α := by
    have h1 : (2 * Real.sqrt α + ε) ^ 2 ≤ d ^ 2 := by nlinarith
    nlinarith [hsq]
  have hsle : Real.sqrt (4 * ε * Real.sqrt α + ε ^ 2) ≤ Real.sqrt (d ^ 2 - 4 * α) :=
    Real.sqrt_le_sqrt hle
  linarith

/-- Symmetric gap bound for the lower spectral edge `d ≤ -(2√α + ε)`. -/
theorem nomadic_eigenvalue_gap_upper {α ε d : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hd : d ≤ -(2 * Real.sqrt α + ε)) :
    (d - Real.sqrt (d ^ 2 - 4 * α)) / 2 ≤
      -(Real.sqrt α + (ε + Real.sqrt (4 * ε * Real.sqrt α + ε ^ 2)) / 2) := by
  have h := nomadic_eigenvalue_gap_lower hα hε (d := -d) (by linarith)
  have hsq : (-d) ^ 2 = d ^ 2 := by ring
  rw [hsq] at h
  linarith

/-- Any real eigenvalue `μ` of a finite real matrix `B` satisfies `|μ|^{2k} ≤ tr(B^k (B^k)ᵀ)`,
bridging the trace method directly to real eigenvalues of `B`. -/
theorem abs_pow_le_sqrt_trace_pow_mul_transpose {α : Type*} [Fintype α] [DecidableEq α]
    {B : Matrix α α ℝ} {μ : ℝ} (hμ : (μ • (1 : Matrix α α ℝ) - B).det = 0) (k : ℕ) :
    |μ| ^ (2 * k) ≤ ((B ^ k) * (B ^ k)ᵀ).trace := by
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hμ
  have hBv : B *ᵥ v = μ • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_eq
    exact hv_eq.symm
  have hBkv : (B ^ k) *ᵥ v = (μ ^ k) • v := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hBv, smul_smul, pow_succ]
  have hnorm_v : 0 < ∑ i : α, (v i) ^ 2 := by
    by_contra hle
    push Not at hle
    have hzero : ∑ i : α, (v i) ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    apply hv_ne
    ext i
    have hi : (v i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (v j))).mp hzero i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  have hcs : ∀ i : α, ((B ^ k *ᵥ v) i) ^ 2 ≤
      (∑ j : α, ((B ^ k) i j) ^ 2) * (∑ j : α, (v j) ^ 2) := by
    intro i
    simpa [Matrix.mulVec, dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ (B ^ k) i j) v
  have hsum_cs : ∑ i : α, ((B ^ k *ᵥ v) i) ^ 2 ≤
      ((B ^ k) * (B ^ k)ᵀ).trace * (∑ j : α, (v j) ^ 2) := by
    have htr : ((B ^ k) * (B ^ k)ᵀ).trace = ∑ i : α, ∑ j : α, ((B ^ k) i j) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
    rw [htr, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ hcs i
  have hLHS : ∑ i : α, ((B ^ k *ᵥ v) i) ^ 2 = (μ ^ (2 * k)) * (∑ i : α, (v i) ^ 2) := by
    simp only [hBkv, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← pow_mul, mul_comm k 2]
  rw [hLHS] at hsum_cs
  have hle : μ ^ (2 * k) ≤ ((B ^ k) * (B ^ k)ᵀ).trace :=
    le_of_mul_le_mul_right hsum_cs hnorm_v
  have habs : |μ| ^ (2 * k) = μ ^ (2 * k) := by
    rw [pow_mul, sq_abs, ← pow_mul]
  rwa [habs]

/-- **Trace-power spectral bound (Lemma 70 key inequality)**: For any real eigenvalue `μ` of `B`
and any `ℓ : ℕ`, `k ≥ 1`, `|μ|^(2 * k * ℓ) ≤ tr((B^ℓ * (B^ℓ)ᵀ)^k)`. -/
theorem abs_pow_le_trace_pow_mul_transpose_pow {α : Type*} [Fintype α] [DecidableEq α]
    {B : Matrix α α ℝ} {μ : ℝ} (hμ : (μ • (1 : Matrix α α ℝ) - B).det = 0)
    (ℓ k : ℕ) (hk : 1 ≤ k) :
    |μ| ^ (2 * k * ℓ) ≤ ((B ^ ℓ * (B ^ ℓ)ᵀ) ^ k).trace := by
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hμ
  have hBv : B *ᵥ v = μ • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_eq
    exact hv_eq.symm
  have hBpow : ∀ m : ℕ, (B ^ m) *ᵥ v = (μ ^ m) • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hBv, smul_smul, pow_succ]
  let M : Matrix α α ℝ := B ^ ℓ
  let P : Matrix α α ℝ := Mᵀ * M
  have hP_herm : P.IsHermitian := by
    change (Mᵀ * M)ᴴ = Mᵀ * M
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have htr_eq : ((M * Mᵀ) ^ k).trace = (P ^ k).trace := by
    cases k with
    | zero => omega
    | succ m =>
        have hshift : ∀ j : ℕ, (M * Mᵀ) ^ (j + 1) = M * P ^ j * Mᵀ := by
          intro j
          induction j with
          | zero => simp [M]
          | succ j ih =>
              calc
                (M * Mᵀ) ^ (j + 2) = (M * Mᵀ) ^ (j + 1) * (M * Mᵀ) := pow_succ _ _
                _ = (M * P ^ j * Mᵀ) * (M * Mᵀ) := by rw [ih]
                _ = M * (P ^ j * (Mᵀ * M)) * Mᵀ := by simp only [Matrix.mul_assoc]
                _ = M * P ^ (j + 1) * Mᵀ := by rw [← pow_succ]
        rw [hshift m, Matrix.trace_mul_comm, ← Matrix.mul_assoc, pow_succ']
  rw [htr_eq]
  have hP_eigs_nn : ∀ i : α, 0 ≤ hP_herm.eigenvalues i := by
    intro i
    let u : α → ℝ := fun j ↦ (hP_herm.eigenvectorBasis i).ofLp j
    have hu_eig : P *ᵥ u = hP_herm.eigenvalues i • u := hP_herm.mulVec_eigenvectorBasis i
    have hdot_u : dotProduct u u = 1 := by
      have h1 := hP_herm.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at h1
      have h2 : ∑ j : α, (u j) ^ 2 = 1 := by
        have hsq := congr_arg (fun x : ℝ ↦ x ^ 2) h1
        simp only [one_pow] at hsq
        rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)] at hsq
        simpa [u, Real.norm_eq_abs, sq_abs] using hsq
      simpa [dotProduct, sq] using h2
    have hquad : dotProduct u (P *ᵥ u) = ∑ j : α, (M *ᵥ u) j ^ 2 := by
      have h1 : dotProduct u (Mᵀ *ᵥ (M *ᵥ u)) = dotProduct (M *ᵥ u) (M *ᵥ u) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [show P *ᵥ u = Mᵀ *ᵥ (M *ᵥ u) from (Matrix.mulVec_mulVec _ _ _).symm, h1]
      simp [dotProduct, sq]
    have hlhs : dotProduct u (P *ᵥ u) = hP_herm.eigenvalues i := by
      rw [hu_eig, dotProduct_smul, smul_eq_mul, hdot_u, mul_one]
    rw [← hlhs, hquad]
    exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have htr_P : (P ^ k).trace = ∑ i : α, (hP_herm.eigenvalues i) ^ k := by
    have hspec := hP_herm.spectral_theorem
    let U : Matrix α α ℝ := (hP_herm.eigenvectorUnitary : Matrix α α ℝ)
    have hUU : U * Uᵀ = 1 := by
      have h1 := Unitary.coe_mul_star_self hP_herm.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
    have hU'U : Uᵀ * U = 1 := by
      have h1 := Unitary.coe_star_mul_self hP_herm.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
    have hP_eq : P = U * Matrix.diagonal hP_herm.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hspec
    have hPpow : P ^ k = U * Matrix.diagonal (fun i ↦ (hP_herm.eigenvalues i) ^ k) * Uᵀ := by
      have hdiag_pow : ∀ m : ℕ,
          P ^ m = U * Matrix.diagonal (fun i ↦ (hP_herm.eigenvalues i) ^ m) * Uᵀ := by
        intro m
        induction m with
        | zero => simp [hUU]
        | succ m ih =>
            calc
              P ^ (m + 1) = P ^ m * P := pow_succ _ _
              _ = (U * Matrix.diagonal (fun i ↦ (hP_herm.eigenvalues i) ^ m) * Uᵀ) *
                  (U * Matrix.diagonal hP_herm.eigenvalues * Uᵀ) := by
                    rw [ih]; congr 1
              _ = U * (Matrix.diagonal (fun i ↦ (hP_herm.eigenvalues i) ^ m) *
                  ((Uᵀ * U) * Matrix.diagonal hP_herm.eigenvalues)) * Uᵀ := by
                    simp only [Matrix.mul_assoc]
              _ = U * Matrix.diagonal (fun i ↦ (hP_herm.eigenvalues i) ^ (m + 1)) * Uᵀ := by
                    rw [hU'U, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
                    rfl
      exact hdiag_pow k
    rw [hPpow, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU'U, Matrix.one_mul,
      Matrix.trace_diagonal]
  have hnorm_v : 0 < ∑ i : α, (v i) ^ 2 := by
    by_contra hle
    push Not at hle
    have hzero : ∑ i : α, (v i) ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    apply hv_ne
    ext i
    have hi : (v i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (v j))).mp hzero i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  have hex_eig : ∃ i : α, |μ| ^ (2 * ℓ) ≤ hP_herm.eigenvalues i := by
    by_contra hall
    push Not at hall
    have hspec := hP_herm.spectral_theorem
    let U : Matrix α α ℝ := (hP_herm.eigenvectorUnitary : Matrix α α ℝ)
    have hUU : U * Uᵀ = 1 := by
      have h1 := Unitary.coe_mul_star_self hP_herm.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
    have hP_eq : P = U * Matrix.diagonal hP_herm.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hspec
    let w : α → ℝ := Uᵀ *ᵥ v
    have hw_norm : ∑ i : α, (w i) ^ 2 = ∑ i : α, (v i) ^ 2 := by
      have h1 : dotProduct w w = dotProduct v ((U * Uᵀ) *ᵥ v) := by
        calc
          dotProduct w w = dotProduct (Uᵀ *ᵥ v) (Uᵀ *ᵥ v) := rfl
          _ = dotProduct (v ᵥ* U) (Uᵀ *ᵥ v) := by rw [Matrix.mulVec_transpose]
          _ = dotProduct v (U *ᵥ (Uᵀ *ᵥ v)) := (Matrix.dotProduct_mulVec v U (Uᵀ *ᵥ v)).symm
          _ = dotProduct v ((U * Uᵀ) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      rw [hUU, Matrix.one_mulVec] at h1
      simpa [dotProduct, sq] using h1
    have hray_w : dotProduct v (P *ᵥ v) = ∑ i : α, hP_herm.eigenvalues i * (w i) ^ 2 := by
      have h1 : dotProduct v (P *ᵥ v) =
          dotProduct v ((U * Matrix.diagonal hP_herm.eigenvalues * Uᵀ) *ᵥ v) := by
        conv_lhs => rw [hP_eq]
      have h2 : dotProduct v ((U * Matrix.diagonal hP_herm.eigenvalues * Uᵀ) *ᵥ v) =
          dotProduct w (Matrix.diagonal hP_herm.eigenvalues *ᵥ w) := by
        calc
          dotProduct v ((U * Matrix.diagonal hP_herm.eigenvalues * Uᵀ) *ᵥ v)
              = dotProduct v (U *ᵥ (Matrix.diagonal hP_herm.eigenvalues *ᵥ (Uᵀ *ᵥ v))) := by
                rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = dotProduct (v ᵥ* U) (Matrix.diagonal hP_herm.eigenvalues *ᵥ w) :=
                Matrix.dotProduct_mulVec v U _
          _ = dotProduct w (Matrix.diagonal hP_herm.eigenvalues *ᵥ w) := by
                rw [← Matrix.mulVec_transpose]
      rw [h1, h2]
      simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
    have hray_v : dotProduct v (P *ᵥ v) = |μ| ^ (2 * ℓ) * ∑ i : α, (v i) ^ 2 := by
      have h1 : dotProduct v (Mᵀ *ᵥ (M *ᵥ v)) = dotProduct (M *ᵥ v) (M *ᵥ v) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [show P *ᵥ v = Mᵀ *ᵥ (M *ᵥ v) from (Matrix.mulVec_mulVec _ _ _).symm, h1, hBpow ℓ]
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
      have habs : μ ^ ℓ * μ ^ ℓ = |μ| ^ (2 * ℓ) := by
        rw [← sq, ← pow_mul, mul_comm ℓ 2, pow_mul, ← sq_abs, ← pow_mul]
      calc
        ∑ i : α, (μ ^ ℓ * v i) * (μ ^ ℓ * v i)
            = (μ ^ ℓ * μ ^ ℓ) * ∑ i : α, (v i) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
        _ = |μ| ^ (2 * ℓ) * ∑ i : α, (v i) ^ 2 := by rw [habs]
    have hstrict : ∑ i : α, hP_herm.eigenvalues i * (w i) ^ 2 <
        |μ| ^ (2 * ℓ) * ∑ i : α, (w i) ^ 2 := by
      rw [Finset.mul_sum]
      have hne_w : ∃ i : α, 0 < (w i) ^ 2 := by
        by_contra h0
        push Not at h0
        have hsum0 : ∑ i : α, (w i) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ ↦ le_antisymm (h0 i) (sq_nonneg _)
        linarith [hw_norm, hnorm_v]
      obtain ⟨i₀, hi₀⟩ := hne_w
      refine Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (hall i).le (sq_nonneg _))
        ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_right (hall i₀) hi₀⟩
    rw [hw_norm] at hstrict
    linarith [hray_w, hray_v]
  obtain ⟨i₀, hi₀⟩ := hex_eig
  rw [htr_P]
  calc
    |μ| ^ (2 * k * ℓ) = (|μ| ^ (2 * ℓ)) ^ k := by rw [← pow_mul]; congr 1; ring
    _ ≤ (hP_herm.eigenvalues i₀) ^ k := pow_le_pow_left₀ (by positivity) hi₀ k
    _ ≤ ∑ i : α, (hP_herm.eigenvalues i) ^ k :=
        Finset.single_le_sum (fun i _ ↦ pow_nonneg (hP_eigs_nn i) k) (Finset.mem_univ i₀)

end Papers.lipics_stacs_2020_50
