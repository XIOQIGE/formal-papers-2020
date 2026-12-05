module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Snowball, Sheehan Olver, "Sparse
   spectral methods for partial differential equations on spherical caps", arXiv:2012.11493,
   https://arxiv.org/abs/2012.11493. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11493.JacobiMatrices

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stacked Recurrence Matrices and Multivariate / Operator Clenshaw Algorithms

Formalizes Section 2.3 (`\label{def:clenshawmats}`), Section 4.4
(`\label{subsection:functionevaluation}`), and Section 4.6 (`\label{subsection:operatorclenshaw}`)
of Snowball & Olver (`arXiv:2012.11493`).

## Main declarations

* `Papers.«arxiv-2012.11493».stackThreeRows`: vertical stacking of three block matrices.
* `clenshawA`, `clenshawB`, `clenshawC`, `clenshawG`, `clenshawEta0`, `clenshawEta1`,
  `clenshawLeftInv`: Definition 4 recurrence coefficient matrices and explicit sparse left inverse
  $D_n^\top$ (repaired at $n = 1$).
* `clenshaw_stacked_recurrence`, `clenshawLeftInv_mul_A`, `capVecQ_succ_eq`, `capVecQ_one_eq`:
  left-inverse identity $D_n^\top A_n = I_{2n+3}$ and forward three-term vector recurrence.
* `clenshawStep`, `clenshawVec`, `clenshawEval`, `clenshawEval_eq_sum`: trivariate Clenshaw
  evaluation algorithm (§4.4) and exactness theorem on $\mathbb{S}^2$.
* `opClenshawG`, `opClenshawStep`, `opClenshawVec`, `opClenshawEval`, `opClenshawEval_eq_sum`,
  `mulFunOp`, `mulCoordOp`, `opClenshawEval_mulCoordOp`: operator Clenshaw algorithm (§4.6) over
  an arbitrary $\mathbb{R}$-algebra `R` and instantiation on coordinate multiplication operators on
  $\mathbb{S}^2$.

## Formalization notes

In Section 2.3 (`spherical-caps.tex:509`), the second nonzero entry of $\bm{\eta}_0$ is placed at
1-indexed position $j = 3(2n + 1) - 3$, which for $n = 1$ gives $j = 6 = 2(2n + 1)$ instead of the
$(0, 0)$ row of $A_{z, 1}^{(a)}$ at 1-indexed $j = 7$ (0-indexed $2(2n + 1) = 6$). `clenshawEta0`
uses the repaired 0-indexed column `if n = 1 then 2 * (2 * n + 1) else 3 * (2 * n + 1) - 4`,
making `clenshawLeftInv_mul_A` hold for all $n \in \mathbb{N}$.
-/

@[expose] public section

open Finset
open scoped Matrix

namespace Papers.arxiv_2012_11493

/-! ### Stacked recurrence matrices (`\label{def:clenshawmats}`) -/

/-- Vertically stack three `m × c` matrices into a `(3 * m) × c` matrix. -/
def stackThreeRows {R : Type*} {m c : ℕ} (M₀ M₁ M₂ : Matrix (Fin m) (Fin c) R) :
    Matrix (Fin (3 * m)) (Fin c) R :=
  Matrix.of fun r q ↦
    if h0 : r.1 < m then M₀ ⟨r.1, h0⟩ q
    else if h1 : r.1 < 2 * m then M₁ ⟨r.1 - m, by omega⟩ q
    else M₂ ⟨r.1 - 2 * m, by omega⟩ q

private lemma stackThreeRows_apply_top {R : Type*} {m c : ℕ}
    (M₀ M₁ M₂ : Matrix (Fin m) (Fin c) R) {r : Fin (3 * m)} (h : r.1 < m) (q : Fin c) :
    stackThreeRows M₀ M₁ M₂ r q = M₀ ⟨r.1, h⟩ q := by
  simp [stackThreeRows, h]

private lemma stackThreeRows_apply_mid {R : Type*} {m c : ℕ}
    (M₀ M₁ M₂ : Matrix (Fin m) (Fin c) R) {r : Fin (3 * m)} (h0 : m ≤ r.1) (h1 : r.1 < 2 * m)
    (q : Fin c) : stackThreeRows M₀ M₁ M₂ r q = M₁ ⟨r.1 - m, by omega⟩ q := by
  simp [stackThreeRows, show ¬ r.1 < m by omega, h1]

private lemma stackThreeRows_apply_bot {R : Type*} {m c : ℕ}
    (M₀ M₁ M₂ : Matrix (Fin m) (Fin c) R) {r : Fin (3 * m)} (h1 : 2 * m ≤ r.1) (q : Fin c) :
    stackThreeRows M₀ M₁ M₂ r q = M₂ ⟨r.1 - 2 * m, by omega⟩ q := by
  simp [stackThreeRows, show ¬ r.1 < m by omega, show ¬ r.1 < 2 * m by omega]

private lemma stackThreeRows_mulVec {R : Type*} [NonUnitalNonAssocSemiring R] {m c : ℕ}
    (M₀ M₁ M₂ : Matrix (Fin m) (Fin c) R) (v : Fin c → R) (r : Fin (3 * m)) :
    (stackThreeRows M₀ M₁ M₂ *ᵥ v) r =
      if h0 : r.1 < m then (M₀ *ᵥ v) ⟨r.1, h0⟩
      else if h1 : r.1 < 2 * m then (M₁ *ᵥ v) ⟨r.1 - m, by omega⟩
      else (M₂ *ᵥ v) ⟨r.1 - 2 * m, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, stackThreeRows, Matrix.of_apply]; split_ifs <;> rfl

/-- Stacked upper recurrence matrix $A_n = [A_{x,n}^{(a)}; A_{y,n}^{(a)}; A_{z,n}^{(a)}]$. -/
noncomputable def clenshawA (α a : ℝ) (n : ℕ) :
    Matrix (Fin (3 * (2 * n + 1))) (Fin (2 * n + 3)) ℝ :=
  stackThreeRows (jacAx α a n) (jacAy α a n) (jacAz α a n)

/-- Stacked diagonal recurrence matrix $B_n = [B_{x,n}^{(a)}; B_{y,n}^{(a)}; B_{z,n}^{(a)}]$. -/
noncomputable def clenshawB (α a : ℝ) (n : ℕ) :
    Matrix (Fin (3 * (2 * n + 1))) (Fin (2 * n + 1)) ℝ :=
  stackThreeRows (jacBx α a n) (jacBy α a n) (jacBz α a n)

/-- Stacked lower recurrence matrix $C_n = [C_{x,n}^{(a)}; C_{y,n}^{(a)}; C_{z,n}^{(a)}]$
(identically zero for $n = 0$). -/
noncomputable def clenshawC (α a : ℝ) (n : ℕ) :
    Matrix (Fin (3 * (2 * n + 1))) (Fin (2 * (n - 1) + 1)) ℝ :=
  stackThreeRows (jacCx α a n) (jacCy α a n) (jacCz α a n)

/-- Stacked coordinate matrix $G_n(x, y, z) = [x I_{2n+1}; y I_{2n+1}; z I_{2n+1}]$. -/
def clenshawG (n : ℕ) (x y z : ℝ) : Matrix (Fin (3 * (2 * n + 1))) (Fin (2 * n + 1)) ℝ :=
  stackThreeRows (x • (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ))
    (y • (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ))
    (z • (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ))

theorem clenshawC_zero (α a : ℝ) : clenshawC α a 0 = 0 := by
  ext r q
  simp only [clenshawC, stackThreeRows, Matrix.of_apply, Matrix.zero_apply,
    jacCx_zero, jacCy_zero, jacCz_zero]
  split_ifs <;> rfl

/-- Stacked block-tridiagonal recurrence on $\mathbb{S}^2$:
$C_n \mathbb{Q}_{n-1} + (B_n - G_n(x, y, z)) \mathbb{Q}_n + A_n \mathbb{Q}_{n+1} = 0$. -/
theorem clenshaw_stacked_recurrence {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    (n : ℕ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    clenshawC α a n *ᵥ capVecQ α a (n - 1) u +
      (clenshawB α a n - clenshawG n (u.1 0) (u.1 1) (u.1 2)) *ᵥ capVecQ α a n u +
      clenshawA α a n *ᵥ capVecQ α a (n + 1) u = 0 := by
  ext r
  simp only [Pi.add_apply, Pi.zero_apply, Matrix.sub_mulVec, Pi.sub_apply,
    clenshawA, clenshawB, clenshawC, clenshawG, stackThreeRows_mulVec]
  split_ifs with h0 h1
  · have hx := congrFun (jacMatX_mulVec_capVecQ hα0 hα1 ha n u) ⟨r.1, h0⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      at hx ⊢; linarith
  · have hy := congrFun (jacMatY_mulVec_capVecQ hα0 hα1 ha n u) ⟨r.1 - (2 * n + 1), by omega⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      at hy ⊢; linarith
  · have hz := congrFun (jacMatZ_mulVec_capVecQ hα0 hα1 ha n u) ⟨r.1 - 2 * (2 * n + 1), by omega⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      at hz ⊢; linarith

/-! ### Explicit sparse left inverse $D_n^\top$ (repaired at $n = 1$) -/

/-- Penultimate row $\bm{\eta}_0^\top$ of $D_n^\top$ for $n \ge 1$ (repaired at $n = 1$:
0-indexed column `2 * (2 * n + 1)` when `n = 1`, else `3 * (2 * n + 1) - 4`). -/
noncomputable def clenshawEta0 (α a : ℝ) (n : ℕ) : Fin (3 * (2 * n + 1)) → ℝ :=
  fun j ↦
    if j.1 = 2 * (2 * n + 1) - 1 then (jacBeta6 α a n n 1)⁻¹
    else if j.1 = (if n = 1 then 2 * (2 * n + 1) else 3 * (2 * n + 1) - 4) then
      -(jacBeta5 α a n n 1) / (jacBeta6 α a n n 1 * jacGamma3 α a n (n - 1))
    else 0

/-- Final row $\bm{\eta}_1^\top$ of $D_n^\top$ for $n \ge 1$ (0-indexed columns `2 * n` and,
when `1 < n`, `3 * (2 * n + 1) - 3`). -/
noncomputable def clenshawEta1 (α a : ℝ) (n : ℕ) : Fin (3 * (2 * n + 1)) → ℝ :=
  fun j ↦
    if j.1 = 2 * n then (jacAlpha6 α a n n)⁻¹
    else if 1 < n ∧ j.1 = 3 * (2 * n + 1) - 3 then
      -(jacAlpha5 α a n n) / (jacAlpha6 α a n n * jacGamma3 α a n (n - 1))
    else 0

/-- Explicit sparse left inverse $D_n^\top \in \mathbb{R}^{(2n+3) \times 3(2n+1)}$ of $A_n$
from Definition 4 (`\label{def:clenshawmats}`, repaired at $n = 1$). -/
noncomputable def clenshawLeftInv (α a : ℝ) (n : ℕ) :
    Matrix (Fin (2 * n + 3)) (Fin (3 * (2 * n + 1))) ℝ :=
  if n = 0 then
    Matrix.of fun r j ↦
      if r.1 = 0 ∧ j.1 = 2 then (jacGamma3 α a 0 0)⁻¹
      else if r.1 = 1 ∧ j.1 = 0 then (jacAlpha6 α a 0 0)⁻¹
      else if r.1 = 2 ∧ j.1 = 1 then (jacBeta6 α a 0 0 0)⁻¹
      else 0
  else
    Matrix.of fun r j ↦
      if hr : r.1 < 2 * n + 1 then
        if j.1 = 2 * (2 * n + 1) + r.1 then
          (jacGamma3 α a n ((degIdxEquiv n).symm ⟨r.1, hr⟩).1.k)⁻¹
        else 0
      else if r.1 = 2 * n + 1 then clenshawEta0 α a n j
      else clenshawEta1 α a n j

private lemma clenshawLeftInv_row_M (α a : ℝ) {n : ℕ} (hn0 : n ≠ 0)
    {r : Fin (2 * n + 3)} (hrM : r.1 = 2 * n + 1) (j : Fin (3 * (2 * n + 1))) :
    clenshawLeftInv α a n r j = clenshawEta0 α a n j := by
  simp only [clenshawLeftInv, hn0, ↓reduceIte, Matrix.of_apply, hrM, lt_irrefl, ↓reduceDIte]

private lemma clenshawLeftInv_row_M1 (α a : ℝ) {n : ℕ} (hn0 : n ≠ 0)
    {r : Fin (2 * n + 3)} (hrM1 : r.1 = 2 * n + 2) (j : Fin (3 * (2 * n + 1))) :
    clenshawLeftInv α a n r j = clenshawEta1 α a n j := by
  simp only [clenshawLeftInv, hn0, ↓reduceIte, Matrix.of_apply, show ¬ r.1 < 2 * n + 1 by omega,
    ↓reduceDIte, show r.1 ≠ 2 * n + 1 by omega]

private lemma jacAx_last_row (α a : ℝ) {n : ℕ} (hn : 1 ≤ n) (q : Fin (2 * n + 3)) :
    jacAx α a n ⟨2 * n, by omega⟩ q =
      (if 1 < n ∧ q.1 = 2 * n - 2 then jacAlpha5 α a n n else 0) +
      (if q.1 = 2 * n + 2 then jacAlpha6 α a n n else 0) := by
  rw [jacAx_apply]
  have hrk : ((degIdxEquiv n).symm ⟨2 * n, by omega⟩).1.k = n := by
    rw [degIdxEquiv_symm_k]; simp only [show 2 * n ≠ 0 by omega, ↓reduceIte]; omega
  have hri : ((degIdxEquiv n).symm ⟨2 * n, by omega⟩).1.i = 1 := by
    apply Fin.ext; rw [degIdxEquiv_symm_i_val]
    simp only [show 2 * n ≠ 0 by omega, ↓reduceIte, Fin.val_one]; omega
  rw [hrk, hri]
  have hqk := degIdxEquiv_symm_k (n + 1) q; have hqi := degIdxEquiv_symm_i_val (n + 1) q
  have h1 : ((1 : Fin 2) = ((degIdxEquiv (n + 1)).symm q).1.i ∧
      ((degIdxEquiv (n + 1)).symm q).1.k = n - 1) ↔ 1 < n ∧ q.1 = 2 * n - 2 := by
    rw [Fin.ext_iff, Fin.val_one, hqk, hqi]; by_cases hq0 : q.1 = 0 <;> simp [hq0] <;> omega
  have h2 : ((1 : Fin 2) = ((degIdxEquiv (n + 1)).symm q).1.i ∧
      ((degIdxEquiv (n + 1)).symm q).1.k = n + 1) ↔ q.1 = 2 * n + 2 := by
    rw [Fin.ext_iff, Fin.val_one, hqk, hqi]; by_cases hq0 : q.1 = 0 <;> simp [hq0]; omega
  have hdist : ∀ (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R] (x y : ℝ),
      (if P then (if Q then x else 0) + (if R then y else 0) else 0) =
      (if P ∧ Q then x else 0) + (if P ∧ R then y else 0) := fun P Q R _ _ _ x y ↦ by
    split_ifs <;> simp_all
  rw [hdist]; simp only [hn, true_and, h1, h2]

private lemma jacAy_last_row (α a : ℝ) {n : ℕ} (hn : 1 ≤ n) (q : Fin (2 * n + 3)) :
    jacAy α a n ⟨2 * n, by omega⟩ q =
      (if q.1 = (if n = 1 then 0 else 2 * n - 3) then jacBeta5 α a n n 1 else 0) +
      (if q.1 = 2 * n + 1 then jacBeta6 α a n n 1 else 0) := by
  rw [jacAy_apply]
  have hrk : ((degIdxEquiv n).symm ⟨2 * n, by omega⟩).1.k = n := by
    rw [degIdxEquiv_symm_k]; simp only [show 2 * n ≠ 0 by omega, ↓reduceIte]; omega
  have hri : ((degIdxEquiv n).symm ⟨2 * n, by omega⟩).1.i = 1 := by
    apply Fin.ext; rw [degIdxEquiv_symm_i_val]
    simp only [show 2 * n ≠ 0 by omega, ↓reduceIte, Fin.val_one]; omega
  rw [hrk, hri, flipParity_one]
  have hqk := degIdxEquiv_symm_k (n + 1) q; have hqi := degIdxEquiv_symm_i_val (n + 1) q
  have h1 : ((0 : Fin 2) = ((degIdxEquiv (n + 1)).symm q).1.i ∧
      ((degIdxEquiv (n + 1)).symm q).1.k = n - 1) ↔
      q.1 = (if n = 1 then 0 else 2 * n - 3) := by
    rw [Fin.ext_iff, Fin.val_zero, hqk, hqi]
    by_cases hn1 : n = 1 <;> by_cases hq0 : q.1 = 0 <;> simp [hn1, hq0] <;> omega
  have h2 : ((0 : Fin 2) = ((degIdxEquiv (n + 1)).symm q).1.i ∧
      ((degIdxEquiv (n + 1)).symm q).1.k = n + 1) ↔ q.1 = 2 * n + 1 := by
    rw [Fin.ext_iff, Fin.val_zero, hqk, hqi]; by_cases hq0 : q.1 = 0 <;> simp [hq0]; omega
  have hdist : ∀ (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R] (x y : ℝ),
      (if P then (if Q then x else 0) + (if R then y else 0) else 0) =
      (if P ∧ Q then x else 0) + (if P ∧ R then y else 0) := fun P Q R _ _ _ x y ↦ by
    split_ifs <;> simp_all
  rw [hdist]; simp only [hn, true_and, h1, h2]

private lemma sum_two_fin {N : ℕ} (j₁ j₂ : Fin N) (hne : j₁ ≠ j₂) (f : Fin N → ℝ)
    (h0 : ∀ j, j ≠ j₁ → j ≠ j₂ → f j = 0) : ∑ j : Fin N, f j = f j₁ + f j₂ := by
  have hsub : ({j₁, j₂} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub (fun j _ hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; exact h0 j hj.1 hj.2),
    Finset.sum_pair hne]

/-- Exact left-inverse identity $D_n^\top A_n = I_{2n+3}$ for every $n \in \mathbb{N}$. -/
theorem clenshawLeftInv_mul_A {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (n : ℕ) :
    clenshawLeftInv α a n * clenshawA α a n = 1 := by
  ext r q
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hn0 : n = 0
  · subst hn0
    have hγ := jacGamma3_ne_zero hα0 hα1 ha 0 0
    have hα6 := jacAlpha6_diag_ne_zero hα0 hα1 ha 0
    have hβ6 := jacBeta6_zero_zero_ne_zero hα0 hα1 ha
    have hk0 : ((degIdxEquiv 0).symm 0).1.k = 0 := by rw [degIdxEquiv_symm_k]; rfl
    have hi0 : ((degIdxEquiv 0).symm 0).1.i = 0 := Fin.ext <| by rw [degIdxEquiv_symm_i_val]; rfl
    have hAx : ∀ q : Fin 3, jacAx α a 0 0 q = if q.1 = 1 then jacAlpha6 α a 0 0 else 0 := fun q ↦ by
      rw [jacAx_apply, hk0, hi0]
      fin_cases q <;> simp [Fin.ext_iff, degIdxEquiv_symm_k, degIdxEquiv_symm_i_val]
    have hAy : ∀ q : Fin 3,
        jacAy α a 0 0 q = if q.1 = 2 then jacBeta6 α a 0 0 0 else 0 := fun q ↦ by
      rw [jacAy_apply, hk0, hi0, flipParity_zero]
      fin_cases q <;> simp [Fin.ext_iff, degIdxEquiv_symm_k, degIdxEquiv_symm_i_val]
    have hAz : ∀ q : Fin 3,
        jacAz α a 0 0 q = if q.1 = 0 then jacGamma3 α a 0 0 else 0 := fun q ↦ by
      rw [jacAz_apply, hk0]; rfl
    rw [Fin.sum_univ_three]
    fin_cases r <;> fin_cases q <;>
      simp [clenshawLeftInv, clenshawA, stackThreeRows, hAx, hAy, hAz,
        inv_mul_cancel₀ hγ, inv_mul_cancel₀ hα6, inv_mul_cancel₀ hβ6]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    by_cases hr : r.1 < 2 * n + 1
    · let j₀ : Fin (3 * (2 * n + 1)) := ⟨2 * (2 * n + 1) + r.1, by omega⟩
      rw [Finset.sum_eq_single j₀
        (fun j _ hne ↦ by
          have hjne : j.1 ≠ 2 * (2 * n + 1) + r.1 := fun h ↦ hne (Fin.ext h)
          simp only [clenshawLeftInv, hn0, ↓reduceIte, Matrix.of_apply, hr, ↓reduceDIte, hjne,
            zero_mul])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      have hL : clenshawLeftInv α a n r j₀ =
          (jacGamma3 α a n ((degIdxEquiv n).symm ⟨r.1, hr⟩).1.k)⁻¹ := by
        simp only [clenshawLeftInv, hn0, ↓reduceIte, Matrix.of_apply, hr, ↓reduceDIte, j₀]
      have hA : clenshawA α a n j₀ q = jacAz α a n ⟨r.1, hr⟩ q := by
        rw [clenshawA, stackThreeRows_apply_bot _ _ _
          (show 2 * (2 * n + 1) ≤ j₀.1 by dsimp [j₀]; omega)]
        congr 1; ext; dsimp [j₀]; omega
      rw [hL, hA, jacAz_apply]
      have hγ := jacGamma3_ne_zero hα0 hα1 ha n ((degIdxEquiv n).symm ⟨r.1, hr⟩).1.k
      by_cases hrq : r = q
      · subst hrq; simp [inv_mul_cancel₀ hγ]
      · simp [hrq, show q.1 ≠ r.1 from fun h ↦ hrq (Fin.ext h.symm)]
    · by_cases hrM : r.1 = 2 * n + 1
      · let j₁ : Fin (3 * (2 * n + 1)) := ⟨2 * (2 * n + 1) - 1, by omega⟩
        let idx₂ : ℕ := if n = 1 then 2 * (2 * n + 1) else 3 * (2 * n + 1) - 4
        let j₂ : Fin (3 * (2 * n + 1)) := ⟨idx₂, by dsimp [idx₂]; split_ifs <;> omega⟩
        have hne12 : j₁ ≠ j₂ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [j₁, j₂, idx₂] at hv; split_ifs at hv <;> omega
        rw [sum_two_fin j₁ j₂ hne12 _ (fun j h1 h2 ↦ by
          rw [clenshawLeftInv_row_M α a hn0 hrM]
          have hv1 : j.1 ≠ 2 * (2 * n + 1) - 1 := fun h ↦ h1 (Fin.ext h)
          have hv2 : j.1 ≠ idx₂ := fun h ↦ h2 (Fin.ext h)
          simp only [clenshawEta0, hv1, ↓reduceIte]; simp only [idx₂] at hv2; simp [hv2])]
        have hL1 : clenshawLeftInv α a n r j₁ = (jacBeta6 α a n n 1)⁻¹ := by
          rw [clenshawLeftInv_row_M α a hn0 hrM]; simp [clenshawEta0, j₁]
        have hL2 : clenshawLeftInv α a n r j₂ =
            -(jacBeta5 α a n n 1) / (jacBeta6 α a n n 1 * jacGamma3 α a n (n - 1)) := by
          rw [clenshawLeftInv_row_M α a hn0 hrM]
          have hv1 : j₂.1 ≠ 2 * (2 * n + 1) - 1 := fun h ↦ hne12 (Fin.ext h.symm)
          simp only [clenshawEta0, hv1, ↓reduceIte, j₂, idx₂]
        have hA1 : clenshawA α a n j₁ q = jacAy α a n ⟨2 * n, by omega⟩ q := by
          rw [clenshawA, stackThreeRows_apply_mid _ _ _ (by dsimp [j₁]; omega)
            (by dsimp [j₁]; omega)]
          congr 1; ext; dsimp [j₁]; omega
        let p₂ : Fin (2 * n + 1) := ⟨if n = 1 then 0 else 2 * n - 3, by split_ifs <;> omega⟩
        have hA2 : clenshawA α a n j₂ q = jacAz α a n p₂ q := by
          rw [clenshawA, stackThreeRows_apply_bot _ _ _
            (by dsimp [j₂, idx₂]; split_ifs <;> omega)]
          congr 1; ext; dsimp [j₂, idx₂, p₂]; split_ifs <;> omega
        have hk2 : ((degIdxEquiv n).symm p₂).1.k = n - 1 := by
          rw [degIdxEquiv_symm_k]; dsimp [p₂]; split_ifs <;> omega
        rw [hL1, hL2, hA1, hA2, jacAy_last_row α a hn1 q, jacAz_apply, hk2]
        have hβ := jacBeta6_diag_one_ne_zero hα0 hα1 ha n
        have hγ := jacGamma3_ne_zero hα0 hα1 ha n (n - 1)
        have hrq : r = q ↔ q.1 = 2 * n + 1 := ⟨fun h ↦ h ▸ hrM, fun h ↦ Fin.ext (hrM.trans h.symm)⟩
        have hne : (2 * n + 1) ≠ (if n = 1 then 0 else 2 * n - 3) := by split_ifs <;> omega
        by_cases hqM : q.1 = 2 * n + 1
        · simp only [p₂, hqM, hne, hrq.mpr hqM, ↓reduceIte, zero_add, mul_zero, add_zero]
          exact inv_mul_cancel₀ hβ
        · by_cases hqp : q.1 = (if n = 1 then 0 else 2 * n - 3)
          · simp only [p₂, hqp, hne.symm, show ¬ r = q from fun h ↦ hqM (hrq.mp h), ↓reduceIte,
              add_zero]
            field_simp [hβ, hγ]; ring
          · simp only [p₂, hqM, hqp, show ¬ r = q from fun h ↦ hqM (hrq.mp h), ↓reduceIte, add_zero,
              mul_zero]
      · have hrM1 : r.1 = 2 * n + 2 := by omega
        have hα := jacAlpha6_diag_ne_zero hα0 hα1 ha n
        have hrq : r = q ↔ q.1 = 2 * n + 2 :=
          ⟨fun h ↦ h ▸ hrM1, fun h ↦ Fin.ext (hrM1.trans h.symm)⟩
        let j₁ : Fin (3 * (2 * n + 1)) := ⟨2 * n, by omega⟩
        have hL1 : clenshawLeftInv α a n r j₁ = (jacAlpha6 α a n n)⁻¹ := by
          rw [clenshawLeftInv_row_M1 α a hn0 hrM1]; simp [clenshawEta1, j₁]
        have hA1 : clenshawA α a n j₁ q = jacAx α a n ⟨2 * n, by omega⟩ q := by
          rw [clenshawA, stackThreeRows_apply_top _ _ _ (by dsimp [j₁]; omega)]
        by_cases hgt1 : 1 < n
        · let j₂ : Fin (3 * (2 * n + 1)) := ⟨3 * (2 * n + 1) - 3, by omega⟩
          have hne12 : j₁ ≠ j₂ := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp [j₁, j₂] at hv; omega
          rw [sum_two_fin j₁ j₂ hne12 _ (fun j h1 h2 ↦ by
            rw [clenshawLeftInv_row_M1 α a hn0 hrM1]
            have hv1 : j.1 ≠ 2 * n := fun h ↦ h1 (Fin.ext h)
            have hv2 : j.1 ≠ 3 * (2 * n + 1) - 3 := fun h ↦ h2 (Fin.ext h)
            simp only [clenshawEta1, hv1, hv2, and_false, ↓reduceIte, zero_mul])]
          have hL2 : clenshawLeftInv α a n r j₂ =
              -(jacAlpha5 α a n n) / (jacAlpha6 α a n n * jacGamma3 α a n (n - 1)) := by
            rw [clenshawLeftInv_row_M1 α a hn0 hrM1]
            have hv1 : j₂.1 ≠ 2 * n := fun h ↦ hne12 (Fin.ext h.symm)
            simp only [clenshawEta1, hv1, hgt1, true_and, ↓reduceIte, j₂]
          let p₂ : Fin (2 * n + 1) := ⟨2 * n - 2, by omega⟩
          have hA2 : clenshawA α a n j₂ q = jacAz α a n p₂ q := by
            rw [clenshawA, stackThreeRows_apply_bot _ _ _ (by dsimp [j₂]; omega)]
            congr 1; ext; dsimp [j₂, p₂]; omega
          have hk2 : ((degIdxEquiv n).symm p₂).1.k = n - 1 := by
            rw [degIdxEquiv_symm_k]; dsimp [p₂]
            simp only [show 2 * n - 2 ≠ 0 by omega, ↓reduceIte]; omega
          rw [hL1, hL2, hA1, hA2, jacAx_last_row α a hn1 q, jacAz_apply, hk2]
          have hγ := jacGamma3_ne_zero hα0 hα1 ha n (n - 1)
          have hne : (2 * n + 2) ≠ 2 * n - 2 := by omega
          by_cases hqM : q.1 = 2 * n + 2
          · simp only [p₂, hqM, hne, hrq.mpr hqM, hgt1, and_false, ↓reduceIte, zero_add, mul_zero,
              add_zero]
            exact inv_mul_cancel₀ hα
          · by_cases hqp : q.1 = 2 * n - 2
            · simp only [p₂, hqp, hne.symm, hgt1, and_self,
                show ¬ r = q from fun h ↦ hqM (hrq.mp h), ↓reduceIte, add_zero]
              field_simp [hα, hγ]; ring
            · simp only [p₂, hqM, hqp, hgt1, and_false, show ¬ r = q from fun h ↦ hqM (hrq.mp h),
                ↓reduceIte, add_zero, mul_zero]
        · rw [Finset.sum_eq_single j₁
            (fun j _ hne ↦ by
              rw [clenshawLeftInv_row_M1 α a hn0 hrM1]
              have hv1 : j.1 ≠ 2 * n := fun h ↦ hne (Fin.ext h)
              simp only [clenshawEta1, hv1, hgt1, false_and, ↓reduceIte, zero_mul])
            (fun h ↦ (h (Finset.mem_univ _)).elim), hL1, hA1, jacAx_last_row α a hn1 q]
          by_cases hqM : q.1 = 2 * n + 2
          · simp only [hgt1, false_and, hqM, hrq.mpr hqM, ↓reduceIte, zero_add]
            exact inv_mul_cancel₀ hα
          · simp only [hgt1, false_and, hqM, show ¬ r = q from fun h ↦ hqM (hrq.mp h),
              ↓reduceIte, add_zero, mul_zero]

/-- Forward three-term vector recurrence for $\mathbb{Q}_{n+1}^{(a)}(u)$ (Section 2.3). -/
theorem capVecQ_succ_eq {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    (n : ℕ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    capVecQ α a (n + 1) u =
      -(clenshawLeftInv α a n * (clenshawB α a n - clenshawG n (u.1 0) (u.1 1) (u.1 2))) *ᵥ
        capVecQ α a n u -
      (clenshawLeftInv α a n * clenshawC α a n) *ᵥ capVecQ α a (n - 1) u := by
  have h := congrArg (clenshawLeftInv α a n *ᵥ ·) (clenshaw_stacked_recurrence hα0 hα1 ha n u)
  simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, clenshawLeftInv_mul_A hα0 hα1 ha n,
    Matrix.one_mulVec, Matrix.mulVec_zero] at h
  ext p
  have hp := congrFun h p
  simp only [Pi.add_apply, Pi.zero_apply, Pi.sub_apply, Matrix.neg_mulVec, Pi.neg_apply] at hp ⊢
  linarith

/-- Initial step of the forward vector recurrence ($n = 0$, omitting $C_0 = 0$). -/
theorem capVecQ_one_eq {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    capVecQ α a 1 u =
      -(clenshawLeftInv α a 0 * (clenshawB α a 0 - clenshawG 0 (u.1 0) (u.1 1) (u.1 2))) *ᵥ
        capVecQ α a 0 u := by
  rw [capVecQ_succ_eq hα0 hα1 ha 0 u, clenshawC_zero, Matrix.mul_zero, Matrix.zero_mulVec, sub_zero]

/-! ### Operator Clenshaw algorithm (`\label{subsection:operatorclenshaw}`) -/

/-- Stacked operator matrix $G_n(X, Y, Z) = [X I_{2n+1}; Y I_{2n+1}; Z I_{2n+1}]$ over `R`. -/
def opClenshawG {R : Type*} [Ring R] (n : ℕ) (X Y Z : R) :
    Matrix (Fin (3 * (2 * n + 1))) (Fin (2 * n + 1)) R :=
  stackThreeRows (Matrix.diagonal (fun _ ↦ X)) (Matrix.diagonal (fun _ ↦ Y))
    (Matrix.diagonal (fun _ ↦ Z))

theorem stackThreeRows_def {R : Type*} {m c : ℕ} (M₀ M₁ M₂ : Matrix (Fin m) (Fin c) R) :
    stackThreeRows M₀ M₁ M₂ = Matrix.of fun r q ↦
      if h0 : r.1 < m then M₀ ⟨r.1, h0⟩ q
      else if h1 : r.1 < 2 * m then M₁ ⟨r.1 - m, by omega⟩ q
      else M₂ ⟨r.1 - 2 * m, by omega⟩ q := rfl

theorem clenshawG_def (n : ℕ) (x y z : ℝ) :
    clenshawG n x y z = stackThreeRows (x • (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ))
      (y • (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ))
      (z • (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)) := rfl

theorem opClenshawG_def {R : Type*} [Ring R] (n : ℕ) (X Y Z : R) :
    opClenshawG n X Y Z = stackThreeRows (Matrix.diagonal (fun _ ↦ X))
      (Matrix.diagonal (fun _ ↦ Y)) (Matrix.diagonal (fun _ ↦ Z)) := rfl

/-- Preconditioned lower block $D_{n+1}^\top C_{n+1}$ with explicit column size `2 * n + 1`. -/
noncomputable def clenshawMatCNext (α a : ℝ) (n : ℕ) :
    Matrix (Fin (2 * (n + 2) + 1)) (Fin (2 * n + 1)) ℝ :=
  clenshawLeftInv α a (n + 1) * clenshawC α a (n + 1)

/-- Preconditioned diagonal operator block $D_n^\top (B_n - G_n(X, Y, Z))$ over `R`. -/
noncomputable def opClenshawMatB {R : Type*} [Ring R] [Algebra ℝ R]
    (α a : ℝ) (n : ℕ) (X Y Z : R) : Matrix (Fin (2 * n + 3)) (Fin (2 * n + 1)) R :=
  (clenshawLeftInv α a n).map (algebraMap ℝ R) *
    ((clenshawB α a n).map (algebraMap ℝ R) - opClenshawG n X Y Z)

theorem opClenshawMatB_def {R : Type*} [Ring R] [Algebra ℝ R]
    (α a : ℝ) (n : ℕ) (X Y Z : R) :
    opClenshawMatB α a n X Y Z = (clenshawLeftInv α a n).map (algebraMap ℝ R) *
      ((clenshawB α a n).map (algebraMap ℝ R) - opClenshawG n X Y Z) := rfl

/-- Preconditioned lower operator block $D_{n+1}^\top C_{n+1}$ over `R`. -/
noncomputable def opClenshawMatCNext {R : Type*} [Ring R] [Algebra ℝ R]
    (α a : ℝ) (n : ℕ) : Matrix (Fin (2 * (n + 2) + 1)) (Fin (2 * n + 1)) R :=
  (clenshawMatCNext α a n).map (algebraMap ℝ R)

theorem opClenshawMatCNext_def {R : Type*} [Ring R] [Algebra ℝ R]
    (α a : ℝ) (n : ℕ) :
    opClenshawMatCNext α a n = (clenshawMatCNext α a n).map (algebraMap ℝ R) := rfl

/-- Single backward step of the operator Clenshaw algorithm (§4.6). -/
noncomputable def opClenshawStep {R : Type*} [Ring R] [Algebra ℝ R]
    (α a : ℝ) (n : ℕ) (fn : Fin (2 * n + 1) → ℝ) (X Y Z : R)
    (ξ₁ : Fin (2 * n + 3) → R) (ξ₂ : Fin (2 * (n + 2) + 1) → R) : Fin (2 * n + 1) → R :=
  (fun j ↦ algebraMap ℝ R (fn j)) - ξ₁ ᵥ* opClenshawMatB α a n X Y Z -
    ξ₂ ᵥ* opClenshawMatCNext α a n

theorem opClenshawStep_def {R : Type*} [Ring R] [Algebra ℝ R]
    (α a : ℝ) (n : ℕ) (fn : Fin (2 * n + 1) → ℝ) (X Y Z : R)
    (ξ₁ : Fin (2 * n + 3) → R) (ξ₂ : Fin (2 * (n + 2) + 1) → R) :
    opClenshawStep α a n fn X Y Z ξ₁ ξ₂ = (fun j ↦ algebraMap ℝ R (fn j)) -
      ξ₁ ᵥ* opClenshawMatB α a n X Y Z - ξ₂ ᵥ* opClenshawMatCNext α a n := rfl

/-- Backward Clenshaw vector sequence $\bm{\xi}_n$ over an $\mathbb{R}$-algebra `R`
($\bm{\xi}_n = 0$ for $n > N$). -/
noncomputable def opClenshawVec {R : Type*} [Ring R] [Algebra ℝ R]
    (α a : ℝ) (N : ℕ) (f : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) (X Y Z : R) :
    ∀ n : ℕ, Fin (2 * n + 1) → R
  | n =>
    if _h : n ≤ N then
      opClenshawStep α a n (f n) X Y Z
        (opClenshawVec α a N f X Y Z (n + 1)) (opClenshawVec α a N f X Y Z (n + 2))
    else 0
termination_by n => N + 1 - n

theorem opClenshawVec_def {R : Type*} [Ring R] [Algebra ℝ R]
    (α a : ℝ) (N : ℕ) (f : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) (X Y Z : R) (n : ℕ) :
    opClenshawVec α a N f X Y Z n = if n ≤ N then opClenshawStep α a n (f n) X Y Z
      (opClenshawVec α a N f X Y Z (n + 1)) (opClenshawVec α a N f X Y Z (n + 2)) else 0 := by
  rw [opClenshawVec]; simp only [dite_eq_ite]

theorem opClenshawVec_of_gt {R : Type*} [Ring R] [Algebra ℝ R]
    (α a : ℝ) (N : ℕ) (f : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) (X Y Z : R) {n : ℕ} (hn : N < n) :
    opClenshawVec α a N f X Y Z n = 0 := by
  rw [opClenshawVec]; simp only [show ¬ n ≤ N by omega, ↓reduceDIte]

theorem opClenshawVec_of_le {R : Type*} [Ring R] [Algebra ℝ R]
    (α a : ℝ) (N : ℕ) (f : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) (X Y Z : R) {n : ℕ} (hn : n ≤ N) :
    opClenshawVec α a N f X Y Z n =
      opClenshawStep α a n (f n) X Y Z
        (opClenshawVec α a N f X Y Z (n + 1)) (opClenshawVec α a N f X Y Z (n + 2)) := by
  rw [opClenshawVec]; simp only [hn, ↓reduceDIte]

/-- Operator Clenshaw evaluation $V(X, Y, Z) = \xi_0 Q_0^{(a)} = Y_0 \cdot \xi_0$ (§4.6). -/
noncomputable def opClenshawEval {R : Type*} [Ring R] [Algebra ℝ R]
    (α a : ℝ) (N : ℕ) (f : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) (X Y Z : R) : R :=
  Y0 • opClenshawVec α a N f X Y Z 0 0

theorem opClenshawEval_def {R : Type*} [Ring R] [Algebra ℝ R]
    (α a : ℝ) (N : ℕ) (f : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) (X Y Z : R) :
    opClenshawEval α a N f X Y Z = Y0 • opClenshawVec α a N f X Y Z 0 0 := rfl

private lemma opClenshaw_forward_zero {R : Type*} [Ring R] [Algebra ℝ R]
    {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {X Y Z : R} {Q : ∀ n : ℕ, Fin (2 * n + 1) → R}
    (hrec : (clenshawC α a 0).map (algebraMap ℝ R) *ᵥ Q 0 +
      ((clenshawB α a 0).map (algebraMap ℝ R) - opClenshawG 0 X Y Z) *ᵥ Q 0 +
      (clenshawA α a 0).map (algebraMap ℝ R) *ᵥ Q 1 = 0) :
    Q 1 = -(opClenshawMatB α a 0 X Y Z *ᵥ Q 0) := by
  have hL : (clenshawLeftInv α a 0).map (algebraMap ℝ R) *
      (clenshawA α a 0).map (algebraMap ℝ R) = 1 := by
    rw [← Matrix.map_mul, clenshawLeftInv_mul_A hα0 hα1 ha 0,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have h := congrArg ((clenshawLeftInv α a 0).map (algebraMap ℝ R) *ᵥ ·) hrec
  rw [clenshawC_zero, Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec, zero_add] at h
  simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hL, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma opClenshaw_forward_succ {R : Type*} [Ring R] [Algebra ℝ R]
    {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {X Y Z : R} {Q : ∀ n : ℕ, Fin (2 * n + 1) → R} (m : ℕ)
    (hrec : (clenshawC α a (m + 1)).map (algebraMap ℝ R) *ᵥ Q m +
      ((clenshawB α a (m + 1)).map (algebraMap ℝ R) - opClenshawG (m + 1) X Y Z) *ᵥ Q (m + 1) +
      (clenshawA α a (m + 1)).map (algebraMap ℝ R) *ᵥ Q (m + 2) = 0) :
    Q (m + 2) =
      -(opClenshawMatCNext α a m *ᵥ Q m + opClenshawMatB α a (m + 1) X Y Z *ᵥ Q (m + 1)) := by
  have hL : (clenshawLeftInv α a (m + 1)).map (algebraMap ℝ R) *
      (clenshawA α a (m + 1)).map (algebraMap ℝ R) = 1 := by
    rw [← Matrix.map_mul, clenshawLeftInv_mul_A hα0 hα1 ha (m + 1),
      Matrix.map_one _ (map_zero _) (map_one _)]
  have h := congrArg ((clenshawLeftInv α a (m + 1)).map (algebraMap ℝ R) *ᵥ ·) hrec
  simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hL, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h
  have hC : (clenshawLeftInv α a (m + 1)).map (algebraMap ℝ R) *
      (clenshawC α a (m + 1)).map (algebraMap ℝ R) = opClenshawMatCNext α a m := by
    rw [opClenshawMatCNext, clenshawMatCNext, Matrix.map_mul]
  rw [hC] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Exactness of the operator Clenshaw algorithm (§4.6): for any $\mathbb{R}$-algebra `R`,
operators `X, Y, Z : R`, and vector sequence `Q` satisfying the stacked three-term recurrence
with $Q_{0,0} = Y_0 \cdot 1_R$, `opClenshawEval` computes $\sum_{n=0}^N \sum_j f_{n,j} Q_{n,j}$. -/
theorem opClenshawEval_eq_sum {R : Type*} [Ring R] [Algebra ℝ R]
    {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    (N : ℕ) (f : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) {X Y Z : R}
    {Q : ∀ n : ℕ, Fin (2 * n + 1) → R}
    (hQ0 : Q 0 0 = algebraMap ℝ R Y0)
    (hrec : ∀ n : ℕ,
      (clenshawC α a n).map (algebraMap ℝ R) *ᵥ Q (n - 1) +
      ((clenshawB α a n).map (algebraMap ℝ R) - opClenshawG n X Y Z) *ᵥ Q n +
      (clenshawA α a n).map (algebraMap ℝ R) *ᵥ Q (n + 1) = 0) :
    opClenshawEval α a N f X Y Z =
      ∑ n ∈ Finset.range (N + 1), ∑ j : Fin (2 * n + 1), f n j • Q n j := by
  let ξ := opClenshawVec α a N f X Y Z
  let T : ℕ → R := fun k ↦
    (∑ m ∈ Finset.range k, ∑ j : Fin (2 * m + 1), f m j • Q m j) +
      ξ k ⬝ᵥ Q k -
      match k with
      | 0 => 0
      | m + 1 => ξ (m + 2) ⬝ᵥ (opClenshawMatCNext α a m *ᵥ Q m)
  have hstep : ∀ k ≤ N, T k = T (k + 1) := fun k hk ↦ by
    have hdot : ξ k ⬝ᵥ Q k =
        (∑ j : Fin (2 * k + 1), f k j • Q k j) -
        ξ (k + 1) ⬝ᵥ (opClenshawMatB α a k X Y Z *ᵥ Q k) -
        ξ (k + 2) ⬝ᵥ (opClenshawMatCNext α a k *ᵥ Q k) := by
      rw [show ξ k = opClenshawStep α a k (f k) X Y Z (ξ (k + 1)) (ξ (k + 2)) from
          opClenshawVec_of_le α a N f X Y Z hk,
        opClenshawStep, sub_dotProduct, sub_dotProduct, Matrix.dotProduct_mulVec,
        Matrix.dotProduct_mulVec]
      congr 2; simp only [dotProduct, Algebra.smul_def]
    dsimp only [T]
    rw [Finset.sum_range_succ, hdot]
    cases k with
    | zero =>
      change _ + (_ - ξ 1 ⬝ᵥ (opClenshawMatB α a 0 X Y Z *ᵥ Q 0) -
          ξ 2 ⬝ᵥ (opClenshawMatCNext α a 0 *ᵥ Q 0)) - 0 =
        _ + ξ 1 ⬝ᵥ Q 1 - ξ 2 ⬝ᵥ (opClenshawMatCNext α a 0 *ᵥ Q 0)
      rw [opClenshaw_forward_zero hα0 hα1 ha (hrec 0), dotProduct_neg]; abel
    | succ m =>
      have hfwd := opClenshaw_forward_succ hα0 hα1 ha m (hrec (m + 1))
      have hsub : ξ (m + 2) ⬝ᵥ Q (m + 2) =
          -(ξ (m + 2) ⬝ᵥ (opClenshawMatCNext α a m *ᵥ Q m) +
            ξ (m + 2) ⬝ᵥ (opClenshawMatB α a (m + 1) X Y Z *ᵥ Q (m + 1))) := by
        rw [hfwd, dotProduct_neg, dotProduct_add]
      change _ = _ + ξ (m + 2) ⬝ᵥ Q (m + 2) -
        ξ (m + 3) ⬝ᵥ (opClenshawMatCNext α a (m + 1) *ᵥ Q (m + 1))
      rw [hsub]; abel
  have hT : ∀ k ≤ N + 1, T 0 = T k := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ m ih => intro hm; exact (ih (by omega)).trans (hstep m (by omega))
  have hT0 : T 0 = opClenshawEval α a N f X Y Z := by
    dsimp only [T]
    rw [Finset.range_zero, Finset.sum_empty, zero_add, sub_zero, dotProduct]
    change (∑ x : Fin 1, ξ 0 x * Q 0 x) = _
    rw [Fin.sum_univ_one, hQ0, ← Algebra.commutes, ← Algebra.smul_def]; rfl
  have hTN : T (N + 1) = ∑ n ∈ Finset.range (N + 1), ∑ j : Fin (2 * n + 1), f n j • Q n j := by
    dsimp only [T]
    rw [show ξ (N + 1) = 0 from opClenshawVec_of_gt α a N f X Y Z (by omega),
      show ξ (N + 2) = 0 from opClenshawVec_of_gt α a N f X Y Z (by omega),
      zero_dotProduct, zero_dotProduct, add_zero, sub_zero]
  rw [← hT0, hT (N + 1) le_rfl, hTN]

/-! ### Trivariate Clenshaw algorithm (`\label{subsection:functionevaluation}`) -/

/-- Single backward step of the scalar trivariate Clenshaw algorithm (§4.4). -/
noncomputable def clenshawStep (α a : ℝ) (n : ℕ) (fn : Fin (2 * n + 1) → ℝ) (x y z : ℝ)
    (ξ₁ : Fin (2 * n + 3) → ℝ) (ξ₂ : Fin (2 * (n + 2) + 1) → ℝ) : Fin (2 * n + 1) → ℝ :=
  fn - ξ₁ ᵥ* (clenshawLeftInv α a n * (clenshawB α a n - clenshawG n x y z)) -
    ξ₂ ᵥ* clenshawMatCNext α a n

theorem clenshawStep_def (α a : ℝ) (n : ℕ) (fn : Fin (2 * n + 1) → ℝ) (x y z : ℝ)
    (ξ₁ : Fin (2 * n + 3) → ℝ) (ξ₂ : Fin (2 * (n + 2) + 1) → ℝ) :
    clenshawStep α a n fn x y z ξ₁ ξ₂ = fn -
      ξ₁ ᵥ* (clenshawLeftInv α a n * (clenshawB α a n - clenshawG n x y z)) -
      ξ₂ ᵥ* clenshawMatCNext α a n := rfl

/-- Backward vector sequence $\bm{\xi}_n \in \mathbb{R}^{2n+1}$ of the trivariate Clenshaw
algorithm (§4.4). -/
noncomputable def clenshawVec (α a : ℝ) (N : ℕ) (f : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) (x y z : ℝ) :
    ∀ n : ℕ, Fin (2 * n + 1) → ℝ
  | n =>
    if _h : n ≤ N then
      clenshawStep α a n (f n) x y z
        (clenshawVec α a N f x y z (n + 1)) (clenshawVec α a N f x y z (n + 2))
    else 0
termination_by n => N + 1 - n

theorem clenshawVec_def (α a : ℝ) (N : ℕ) (f : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) (x y z : ℝ)
    (n : ℕ) :
    clenshawVec α a N f x y z n = if n ≤ N then clenshawStep α a n (f n) x y z
      (clenshawVec α a N f x y z (n + 1)) (clenshawVec α a N f x y z (n + 2)) else 0 := by
  rw [clenshawVec]; simp only [dite_eq_ite]

/-- Trivariate Clenshaw evaluation output $\xi_0 Q_0^{(a)} = Y_0 \xi_0$ (§4.4). -/
noncomputable def clenshawEval (α a : ℝ) (N : ℕ) (f : ∀ n : ℕ, Fin (2 * n + 1) → ℝ)
    (x y z : ℝ) : ℝ :=
  Y0 * clenshawVec α a N f x y z 0 0

theorem clenshawEval_def (α a : ℝ) (N : ℕ) (f : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) (x y z : ℝ) :
    clenshawEval α a N f x y z = Y0 * clenshawVec α a N f x y z 0 0 := rfl

private lemma opClenshawG_real (n : ℕ) (x y z : ℝ) :
    opClenshawG n x y z = clenshawG n x y z := by
  have hdiag : ∀ c : ℝ, Matrix.diagonal (fun _ : Fin (2 * n + 1) ↦ c) = c • 1 := fun c ↦ by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  simp only [opClenshawG, clenshawG, hdiag]

private lemma clenshawVec_eq_opClenshawVec (α a : ℝ) (N : ℕ)
    (f : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) (x y z : ℝ) (n : ℕ) :
    clenshawVec α a N f x y z n = opClenshawVec α a N f x y z n := by
  have hmapId : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ), M.map (RingHom.id ℝ) = M :=
    fun M ↦ by ext i j; rfl
  suffices ∀ d n : ℕ, N + 1 - n = d →
      clenshawVec α a N f x y z n = opClenshawVec α a N f x y z n from this _ n rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro n hd
    rw [clenshawVec, opClenshawVec]
    split_ifs with hn
    · have h1 := ih (N + 1 - (n + 1)) (by omega) (n + 1) rfl
      have h2 := ih (N + 1 - (n + 2)) (by omega) (n + 2) rfl
      simp only [clenshawStep, opClenshawStep, opClenshawMatB, opClenshawMatCNext,
        opClenshawG_real, Algebra.algebraMap_self, hmapId, RingHom.id_apply, h1, h2]
    · rfl

/-- Exactness of the trivariate Clenshaw algorithm (§4.4): at every point $u \in \mathbb{S}^2$,
`clenshawEval` equals $\sum_{n=0}^N \bm{f}_n^\top \mathbb{Q}_n^{(a)}(u)$. -/
theorem clenshawEval_eq_sum {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    (N : ℕ) (f : ∀ n : ℕ, Fin (2 * n + 1) → ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    clenshawEval α a N f (u.1 0) (u.1 1) (u.1 2) =
      ∑ n ∈ Finset.range (N + 1), dotProduct (f n) (capVecQ α a n u) := by
  have heq : clenshawEval α a N f (u.1 0) (u.1 1) (u.1 2) =
      opClenshawEval α a N f (u.1 0) (u.1 1) (u.1 2) := by
    simp [clenshawEval, opClenshawEval, clenshawVec_eq_opClenshawVec]
  rw [heq, opClenshawEval_eq_sum hα0 hα1 ha N f (Q := fun n ↦ capVecQ α a n u)
    (by simpa using capVecQ_zero_apply α a hα0 hα1 ha u)
    (fun n ↦ by
      simpa [opClenshawG_real, Algebra.algebraMap_self, Matrix.map_id'] using
        clenshaw_stacked_recurrence hα0 hα1 ha n u)]
  rfl

/-! ### Instantiation of operator Clenshaw on multiplication operators on $\mathbb{S}^2$ -/

/-- Multiplication operator by $h : \mathbb{S}^2 \to \mathbb{R}$ as an $\mathbb{R}$-linear
endomorphism of $\mathbb{S}^2 \to \mathbb{R}$. -/
def mulFunOp (h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) :
    Module.End ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) where
  toFun g u := h u * g u
  map_add' _ _ := by ext u; simp [mul_add]
  map_smul' c _ := by ext u; simp; ring

/-- Coordinate multiplication operator $u \mapsto u_c$ on functions on $\mathbb{S}^2$. -/
def mulCoordOp (c : Fin 3) :
    Module.End ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) :=
  mulFunOp fun u ↦ u.1 c

/-- Operator Clenshaw instantiation (§4.6): applying `opClenshawEval` to the three coordinate
multiplication operators `mulCoordOp 0`, `mulCoordOp 1`, `mulCoordOp 2` yields the exact
variable-coefficient multiplication operator by
$v(u) = \sum_{n=0}^N \bm{f}_n^\top \mathbb{Q}_n^{(a)}(u)$ on $\mathbb{S}^2$. -/
theorem opClenshawEval_mulCoordOp {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    (N : ℕ) (f : ∀ n : ℕ, Fin (2 * n + 1) → ℝ)
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    opClenshawEval α a N f (mulCoordOp 0) (mulCoordOp 1) (mulCoordOp 2) g u =
      (∑ n ∈ Finset.range (N + 1), dotProduct (f n) (capVecQ α a n u)) * g u := by
  let Qop : ∀ n : ℕ, Fin (2 * n + 1) →
      Module.End ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) :=
    fun n j ↦ mulFunOp fun v ↦ capVecQ α a n v j
  have hQ0 : Qop 0 0 = algebraMap ℝ _ Y0 := by
    ext g' v; simp [Qop, mulFunOp, capVecQ_zero_apply α a hα0 hα1 ha v]
  have hrec : ∀ n : ℕ,
      (clenshawC α a n).map (algebraMap ℝ _) *ᵥ Qop (n - 1) +
      ((clenshawB α a n).map (algebraMap ℝ _) -
        opClenshawG n (mulCoordOp 0) (mulCoordOp 1) (mulCoordOp 2)) *ᵥ Qop n +
      (clenshawA α a n).map (algebraMap ℝ _) *ᵥ Qop (n + 1) = 0 := fun n ↦ by
    ext r g' v
    have hpt := congrFun (clenshaw_stacked_recurrence hα0 hα1 ha n v) r
    have hmapMul : ∀ {m d : ℕ} (M : Matrix (Fin m) (Fin (2 * d + 1)) ℝ) (i : Fin m),
        ((M.map (algebraMap ℝ _) *ᵥ Qop d) i) g' v = (M *ᵥ capVecQ α a d v) i * g' v := by
      intro m d M i
      simp only [Matrix.mulVec, dotProduct, LinearMap.sum_apply, Finset.sum_apply,
        Matrix.map_apply, mul_apply_eq_comp, Qop, mulFunOp, LinearMap.coe_mk, AddHom.coe_mk,
        Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
    have hG : ((opClenshawG n (mulCoordOp 0) (mulCoordOp 1) (mulCoordOp 2) *ᵥ Qop n) r) g' v =
        (clenshawG n (v.1 0) (v.1 1) (v.1 2) *ᵥ capVecQ α a n v) r * g' v := by
      simp only [opClenshawG, clenshawG, stackThreeRows_mulVec]
      split_ifs with h0 h1 <;>
        simp [Matrix.mulVec_diagonal, Matrix.smul_mulVec, Matrix.one_mulVec, mulCoordOp, Qop,
          mulFunOp, mul_assoc]
    have hA : (((clenshawA α a n).map (algebraMap ℝ _) *ᵥ Qop (n + 1)) r) g' v =
        (clenshawA α a n *ᵥ capVecQ α a (n + 1) v) r * g' v :=
      hmapMul (d := n + 1) (clenshawA α a n) r
    simp only [Pi.add_apply, Matrix.sub_mulVec, Pi.sub_apply, LinearMap.add_apply,
      LinearMap.sub_apply, Pi.zero_apply, LinearMap.zero_apply] at hpt ⊢
    rw [hmapMul (clenshawC α a n) r, hmapMul (clenshawB α a n) r, hA, hG]
    linear_combination hpt * g' v
  rw [opClenshawEval_eq_sum hα0 hα1 ha N f hQ0 hrec]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, Qop, mulFunOp, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Finset.sum_mul,
    mul_assoc]

end Papers.arxiv_2012_11493
