module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorii Trofimiuk, Peter Trifonov, "Window
   Processing of Binary Polarization Kernels", arXiv:2010.07884 (v2),
   https://arxiv.org/abs/2010.07884. Original paper copyright (c) 2020-2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.PolarKernel.MaxLogLLR
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2010_07884.WindowTheorem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete $16 \times 16$ and $32 \times 32$ Polarization Kernels and Window Transition Tables

Concrete binary polarization kernels of dimensions $16$ and $32$ with improved polarization rate
and scaling exponent, their sparse transition matrices $T = F_t K^{-1}$, input-symbol transition
identities, decoding window schedules, and kernel-level discrepancy witnesses.

## Main declarations

* **Row-sum and transition helpers**: `vec16`, `vec32`, `ind1`, `rowSum3_eq`,
  `inputVec_eq_vecMul_transMat`, `inputSymbol_eq_sum_transMat`, and `mul_inv_eq_of_mul_eq`.
* **Dimension-$16$ kernels ($K'_{16}$ and $K_{16}$)**: `kernel16Prime`, `kernel16`,
  `transMat16Prime`, `transMat16`, `transMat16Prime_mul_kernel16Prime`,
  `transMat16_mul_kernel16`, `isUnit_transMat16Prime`, `isUnit_transMat16`,
  `isPolarizationKernel_kernel16Prime`, `isPolarizationKernel_kernel16`,
  `polarTransformMatrix_four_mul_kernel16Prime_inv`, `polarTransformMatrix_four_mul_kernel16_inv`,
  `kernel16Prime_input_transitions`, `kernel16_input_transitions`, `kernel16Prime_table_spec`,
  and `kernel16_table_spec`.
* **Dimension-$32$ kernel ($K_{32}$)**: `kernel32`, `transMat32`, `transMat32_mul_kernel32`,
  `isUnit_transMat32`, `isPolarizationKernel_kernel32`,
  `polarTransformMatrix_five_mul_kernel32_inv`, `kernel32_input_transitions`, and
  `kernel32_table_spec`.
* **Kernel-level discrepancy witnesses**: `kernelSkew2`, `isPolarizationKernel_skew2`,
  `empty_window_sign_counterexample`, and `kernel16Prime_phase7_nonzero_tau_counterexample`.

## Source correspondence

In `arXiv:2010.07884v2`:
- Section III-A, Fig. 1 & Table I: `kernel16Prime`, `kernel16`, `transMat16Prime`,
  `transMat16`, `kernel16Prime_input_transitions`, `kernel16_input_transitions`,
  `kernel16Prime_table_spec`, and `kernel16_table_spec`.
- Section VI-C, Fig. 3 & Table III: `kernel32`, `transMat32`,
  `kernel32_input_transitions`, and `kernel32_table_spec`.

## Formalization notes

1. Section VI-A: the claim that $\mathcal{D}_\phi = \emptyset$ implies
   $\mathbf{S}_{1,\phi} = S_t^{(h_\phi)}$ omits the sign factor $(-1)^{\text{offset}}$
   when the affine transition relation for $v_{h_\phi}$ depends nontrivially on earlier decoded
   symbols $\widehat{u}_0^{\phi - 1}$. Witnessed by `kernelSkew2` at phase $\phi = 1$ with
   $\widehat{u}_0 = 1$ in `empty_window_sign_counterexample`.
2. Section III-C: the claim that among the $2^{|\mathcal{D}_\phi| + 1}$ paths in
   $\mathcal{Z}_\phi$, at most $2^{|\mathcal{D}_\phi|}$ have nonzero final penalty
   $\tau(S_t^{(h_\phi)}(v_0^{h_\phi - 1}, y_0^{l - 1}), v_{h_\phi})$ fails when
   $h_\phi > \tau_\phi$, since $v_{h_\phi}$ is then fixed by earlier constraints rather than
   varying freely across pairs with identical $v_0^{h_\phi - 1}$. Witnessed on `kernel16Prime` at
   phase $\phi = 7$ ($h_7 = 10$, $|\mathcal{D}_7| = 3$, $2^{|\mathcal{D}_7|} = 8$, with $9$
   nonzero penalties out of $16$ paths) in `kernel16Prime_phase7_nonzero_tau_counterexample`.
-/

@[expose] public section

noncomputable section

open Finset Matrix InformationTheory
open scoped BigOperators

namespace Papers.arxiv_2010_07884

/-! ### 1. General Transition-Matrix and Decoding-Window Infrastructure -/

section GeneralWindow

/-- Length-16 vector constructor from explicit components. -/
def vec16 {α : Type*}
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : α) (j : Fin 16) : α :=
  match j.1 with
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3
  | 4 => x4 | 5 => x5 | 6 => x6 | 7 => x7
  | 8 => x8 | 9 => x9 | 10 => x10 | 11 => x11
  | 12 => x12 | 13 => x13 | 14 => x14 | _ => x15

/-- Length-32 vector constructor from explicit components. -/
def vec32 {α : Type*}
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
     x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : α)
    (j : Fin 32) : α :=
  match j.1 with
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3
  | 4 => x4 | 5 => x5 | 6 => x6 | 7 => x7
  | 8 => x8 | 9 => x9 | 10 => x10 | 11 => x11
  | 12 => x12 | 13 => x13 | 14 => x14 | 15 => x15
  | 16 => x16 | 17 => x17 | 18 => x18 | 19 => x19
  | 20 => x20 | 21 => x21 | 22 => x22 | 23 => x23
  | 24 => x24 | 25 => x25 | 26 => x26 | 27 => x27
  | 28 => x28 | 29 => x29 | 30 => x30 | _ => x31

/-- One-hot indicator vector over `ZMod 2` supported at `{a}`. -/
def ind1 {n : ℕ} (a i : Fin n) : ZMod 2 :=
  if i = a then 1 else 0

/-- If row `r` of `T` vanishes outside `{a, b, d}`, then `(T * K) r c` reduces to the
three-term sum `T r a * K a c + T r b * K b c + T r d * K d c`. -/
theorem rowSum3_eq {n : ℕ} {R : Type*} [CommRing R] (T K : Matrix (Fin n) (Fin n) R)
    (r c a b d : Fin n) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hsupp : ∀ k : Fin n, k ≠ a → k ≠ b → k ≠ d → T r k = 0) :
    (T * K) r c = T r a * K a c + T r b * K b c + T r d * K d c := by
  rw [Matrix.mul_apply]
  have hzero : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      k ∉ ({a, b, d} : Finset (Fin n)) → T r k * K k c = 0 := by
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [hsupp k hk.1 hk.2.1 hk.2.2, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b, d} : Finset (Fin n))) hzero,
    Finset.sum_insert (by simp [hab, had]), Finset.sum_insert (by simp [hbd]),
    Finset.sum_singleton, add_assoc]

private lemma rowSum_ind1 {n : ℕ} (a : Fin n) (K : Matrix (Fin n) (Fin n) (ZMod 2)) (c : Fin n) :
    (∑ k : Fin n, ind1 a k * K k c) = K a c := by
  rw [Finset.sum_eq_single a
    (fun k _ hk ↦ by simp [ind1, hk])
    (fun h ↦ absurd (Finset.mem_univ a) h)]
  simp [ind1]

private lemma vecMul_ind1 {n : ℕ} (v : Fin n → ZMod 2) (a : Fin n) :
    (∑ s : Fin n, v s * ind1 a s) = v a := by
  simp_rw [mul_comm (v _)]
  exact rowSum_ind1 a (Matrix.of fun s _ ↦ v s) a

private lemma tauIndex_of_col_eq {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2))
    (colFn : Fin l → Fin l → ZMod 2) (hcol : ∀ r φ, T r φ = colFn φ r)
    (tauFn : Fin l → ℕ)
    (hcheck : ∀ φ : Fin l, ∃ r : Fin l, r.1 = tauFn φ ∧ colFn φ r ≠ 0 ∧
      ∀ s : Fin l, r.1 < s.1 → colFn φ s = 0)
    (φ : Fin l) : tauIndex T φ = tauFn φ := by
  obtain ⟨r, hr_eq, hr_ne, hmax⟩ := hcheck φ
  rw [← hr_eq]
  exact tauIndex_eq_of_lt T φ r (by rw [hcol r φ]; exact hr_ne)
    fun s hs ↦ by rw [hcol s φ]; exact hmax s hs

private lemma ind1_eq_zero_of_lt {n : ℕ} {a i : Fin n} (hai : a.1 < i.1) : ind1 a i = 0 := by
  simp [ind1, Fin.ne_of_gt hai]

private lemma ind1_add_eq_zero_of_lt {n : ℕ} {a j i : Fin n}
    (ha : decide (a.1 < j.1) = true) (hij : j.1 < i.1) : ind1 a i + ind1 j i = 0 := by
  rw [ind1_eq_zero_of_lt (Nat.lt_trans (of_decide_eq_true ha) hij), ind1_eq_zero_of_lt hij,
    add_zero]

private lemma ind1_add3_eq_zero_of_lt {n : ℕ} {a b j i : Fin n}
    (ha : decide (a.1 < j.1) = true) (hb : decide (b.1 < j.1) = true) (hij : j.1 < i.1) :
    ind1 a i + ind1 b i + ind1 j i = 0 := by
  rw [ind1_eq_zero_of_lt (Nat.lt_trans (of_decide_eq_true ha) hij),
    ind1_eq_zero_of_lt (Nat.lt_trans (of_decide_eq_true hb) hij),
    ind1_eq_zero_of_lt hij, add_zero, add_zero]

private lemma isUnit_of_upperTriangular_perm {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2))
    (σ : Equiv.Perm (Fin l)) (htri : Matrix.BlockTriangular (T.submatrix id σ) id)
    (hdiag : ∀ j : Fin l, (T.submatrix id σ) j j = 1) : IsUnit T := by
  have hdet_perm : (T.submatrix id σ).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_eq_one fun j _ ↦ hdiag j
  have htrans : (T.submatrix id σ)ᵀ = Tᵀ.submatrix σ id := rfl
  have hdet_eq : (T.submatrix id σ).det = (Equiv.Perm.sign σ : ZMod 2) * T.det := by
    rw [← Matrix.det_transpose (T.submatrix id σ), htrans, Matrix.det_permute,
      Matrix.det_transpose]
  rw [Matrix.isUnit_iff_isUnit_det]
  have hunit_mul : IsUnit ((Equiv.Perm.sign σ : ZMod 2) * T.det) := by
    rw [← hdet_eq, hdet_perm]
    exact isUnit_one
  exact isUnit_of_mul_isUnit_right hunit_mul

private lemma isUnit_right_of_mul_eq {l : ℕ} (T K F : Matrix (Fin l) (Fin l) (ZMod 2))
    (hTK : T * K = F) (hF : IsUnit F) : IsUnit K := by
  rw [Matrix.isUnit_iff_isUnit_det] at hF ⊢
  have hdet : T.det * K.det = F.det := by rw [← Matrix.det_mul, hTK]
  rw [← hdet] at hF
  exact isUnit_of_mul_isUnit_right hF

private lemma not_blockTriangular_of_last_row_ones {l : ℕ} (hl : 1 < l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (hlast : ∀ j : Fin l, K ⟨l - 1, Nat.sub_lt (Nat.zero_lt_of_lt hl) Nat.one_pos⟩ j = 1)
    (σ : Equiv.Perm (Fin l)) : ¬ Matrix.BlockTriangular (K.submatrix id σ) id := by
  intro htri
  let rLast : Fin l := ⟨l - 1, Nat.sub_lt (Nat.zero_lt_of_lt hl) Nat.one_pos⟩
  let cZero : Fin l := ⟨0, Nat.zero_lt_of_lt hl⟩
  have hlt : (id cZero : Fin l) < id rLast := Nat.sub_pos_of_lt hl
  have hzero := htri hlt
  rw [Matrix.submatrix_apply, id_eq, hlast (σ cZero)] at hzero
  exact absurd hzero one_ne_zero

/-- If `T * K = F` and `K` is invertible, then `F * K⁻¹ = T`. -/
theorem mul_inv_eq_of_mul_eq {l : ℕ} (T K F : Matrix (Fin l) (Fin l) (ZMod 2))
    (hTK : T * K = F) (hK : IsUnit K) : F * K⁻¹ = T := by
  rw [← hTK, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv K ((Matrix.isUnit_iff_isUnit_det K).mp hK), Matrix.mul_one]

/-- If `T * K = F`, `K` is invertible, and `u ᵥ* K = v ᵥ* F`, then `u = v ᵥ* T`. -/
theorem inputVec_eq_vecMul_transMat {l : ℕ} (T K F : Matrix (Fin l) (Fin l) (ZMod 2))
    (hTK : T * K = F) (hK : IsUnit K) (u v : Fin l → ZMod 2)
    (huv : u ᵥ* K = v ᵥ* F) : u = v ᵥ* T := by
  calc
    u = u ᵥ* 1 := (Matrix.vecMul_one u).symm
    _ = u ᵥ* (K * K⁻¹) := by
      rw [Matrix.mul_nonsing_inv K ((Matrix.isUnit_iff_isUnit_det K).mp hK)]
    _ = (u ᵥ* K) ᵥ* K⁻¹ := (Matrix.vecMul_vecMul u K K⁻¹).symm
    _ = (v ᵥ* F) ᵥ* K⁻¹ := by rw [huv]
    _ = v ᵥ* (F * K⁻¹) := Matrix.vecMul_vecMul v F K⁻¹
    _ = v ᵥ* T := by rw [mul_inv_eq_of_mul_eq T K F hTK hK]

/-- Componentwise input-symbol transition identity $u_\phi = \sum_{s=0}^{l-1} v_s T[s, \phi]$
when $T K = F$, $K$ is invertible, and $u K = v F$. -/
theorem inputSymbol_eq_sum_transMat {l : ℕ} (T K F : Matrix (Fin l) (Fin l) (ZMod 2))
    (hTK : T * K = F) (hK : IsUnit K) (u v : Fin l → ZMod 2)
    (huv : u ᵥ* K = v ᵥ* F) (φ : Fin l) :
    u φ = ∑ s : Fin l, v s * T s φ := by
  rw [inputVec_eq_vecMul_transMat T K F hTK hK u v huv]
  rfl

private def arikanBit : ℕ → ℕ → ℕ → ZMod 2
  | 0, _, _ => 1
  | t + 1, r, c => (if r % 2 < c % 2 then 0 else 1) * arikanBit t (r / 2) (c / 2)

private lemma polarTransformMatrix_apply_eq_arikanBit (t : ℕ) (r c : Fin (2 ^ t)) :
    polarTransformMatrix t r c = arikanBit t r.1 c.1 := by
  induction t with
  | zero => rw [Fin.eq_zero r, Fin.eq_zero c]; simp [arikanBit]
  | succ t ih =>
    let rQ : Fin (2 ^ t) := ⟨r.1 / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact r.2)⟩
    let rR : Fin 2 := ⟨r.1 % 2, Nat.mod_lt r.1 (by decide)⟩
    let cQ : Fin (2 ^ t) := ⟨c.1 / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact c.2)⟩
    let cR : Fin 2 := ⟨c.1 % 2, Nat.mod_lt c.1 (by decide)⟩
    have hr' : r = ⟨2 * rQ.1 + rR.1, by omega⟩ := Fin.ext (Nat.div_add_mod r.1 2).symm
    have hc' : c = ⟨2 * cQ.1 + cR.1, by omega⟩ := Fin.ext (Nat.div_add_mod c.1 2).symm
    rw [hr', hc', polarTransformMatrix_succ_two_mul t rQ cQ rR cR, ih rQ cQ, arikanKernel_apply]
    simp only [arikanBit, rQ, rR, cQ, cR]
    have hr_div : (2 * (r.1 / 2) + r.1 % 2) / 2 = r.1 / 2 := by rw [Nat.div_add_mod]
    have hc_div : (2 * (c.1 / 2) + c.1 % 2) / 2 = c.1 / 2 := by rw [Nat.div_add_mod]
    have hr_mod : (2 * (r.1 / 2) + r.1 % 2) % 2 = r.1 % 2 := by rw [Nat.div_add_mod]
    have hc_mod : (2 * (c.1 / 2) + c.1 % 2) % 2 = c.1 % 2 := by rw [Nat.div_add_mod]
    rw [hr_div, hc_div, hr_mod, hc_mod, mul_comm]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one r.1 with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one c.1 with h' | h' <;> simp [h, h']

end GeneralWindow

/-! ### 2. The $16 \times 16$ Polarization Kernels $K'_{16}$ and $K_{16}$ -/

section Kernels16

/-- The $16 \times 16$ binary polarization kernel $K'_{16}$ with polarization rate $E = 0.51828$
and scaling exponent $\mu = 3.346$. -/
def kernel16Prime : Matrix (Fin 16) (Fin 16) (ZMod 2) :=
  Matrix.of fun i j ↦
    (match i.1 with
    | 0  => vec16 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    | 1  => vec16 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    | 2  => vec16 1 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0
    | 3  => vec16 1 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0
    | 4  => vec16 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0
    | 5  => vec16 1 1 0 0 0 0 0 0 1 1 0 0 0 0 0 0
    | 6  => vec16 1 0 1 0 0 0 0 0 1 0 1 0 0 0 0 0
    | 7  => vec16 1 1 1 1 0 0 0 0 0 0 0 0 0 0 0 0
    | 8  => vec16 1 0 0 0 1 0 0 0 1 0 0 0 1 0 0 0
    | 9  => vec16 0 1 1 0 1 1 0 0 1 0 1 0 0 0 0 0
    | 10 => vec16 1 1 0 0 1 0 1 0 0 1 1 0 0 0 0 0
    | 11 => vec16 1 1 1 1 1 1 1 1 0 0 0 0 0 0 0 0
    | 12 => vec16 1 1 1 1 0 0 0 0 1 1 1 1 0 0 0 0
    | 13 => vec16 1 1 0 0 1 1 0 0 1 1 0 0 1 1 0 0
    | 14 => vec16 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0
    | _  => fun _ ↦ 1) j

/-- The $16 \times 16$ binary polarization kernel $K_{16}$ with polarization rate $E = 0.51828$
and improved scaling exponent $\mu = 3.45$. -/
def kernel16 : Matrix (Fin 16) (Fin 16) (ZMod 2) :=
  Matrix.of fun i j ↦
    (match i.1 with
    | 0  => vec16 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    | 1  => vec16 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    | 2  => vec16 1 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0
    | 3  => vec16 1 1 1 1 0 0 0 0 0 0 0 0 0 0 0 0
    | 4  => vec16 1 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0
    | 5  => vec16 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0
    | 6  => vec16 1 1 0 0 0 0 0 0 1 1 0 0 0 0 0 0
    | 7  => vec16 1 0 1 0 0 0 0 0 1 0 1 0 0 0 0 0
    | 8  => vec16 0 1 1 0 1 1 0 0 1 0 1 0 0 0 0 0
    | 9  => vec16 1 1 0 0 1 0 1 0 0 1 1 0 0 0 0 0
    | 10 => vec16 1 1 1 1 1 1 1 1 0 0 0 0 0 0 0 0
    | 11 => vec16 1 1 1 1 0 0 0 0 1 1 1 1 0 0 0 0
    | 12 => vec16 1 0 0 0 1 0 0 0 1 0 0 0 1 0 0 0
    | 13 => vec16 1 1 0 0 1 1 0 0 1 1 0 0 1 1 0 0
    | 14 => vec16 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0
    | _  => fun _ ↦ 1) j

/-- Sparse transition matrix $T = F_4 (K'_{16})^{-1}$ with at most three nonzero entries per row
and per column. -/
def transMat16Prime : Matrix (Fin 16) (Fin 16) (ZMod 2) :=
  Matrix.of fun r c ↦
    (match r.1 with
    | 0  => ind1 0 | 1  => ind1 1 | 2  => ind1 2 | 3  => ind1 7
    | 4  => ind1 3 | 5  => ind1 6 + ind1 9 | 6  => ind1 5 + ind1 6 + ind1 10 | 7  => ind1 11
    | 8  => ind1 4 | 9  => ind1 5 | 10 => ind1 6 | 11 => ind1 12
    | 12 => ind1 8 | 13 => ind1 13 | 14 => ind1 14 | _  => ind1 15) c

/-- Definitional unfolding of `transMat16Prime`. -/
lemma transMat16Prime_def : transMat16Prime =
    Matrix.of fun r c : Fin 16 ↦
      (match r.1 with
      | 0  => ind1 0 | 1  => ind1 1 | 2  => ind1 2 | 3  => ind1 7
      | 4  => ind1 3 | 5  => ind1 6 + ind1 9 | 6  => ind1 5 + ind1 6 + ind1 10 | 7  => ind1 11
      | 8  => ind1 4 | 9  => ind1 5 | 10 => ind1 6 | 11 => ind1 12
      | 12 => ind1 8 | 13 => ind1 13 | 14 => ind1 14 | _  => ind1 15) c := rfl

/-- Sparse transition matrix $T = F_4 K_{16}^{-1}$ with at most three nonzero entries per row and
per column. -/
def transMat16 : Matrix (Fin 16) (Fin 16) (ZMod 2) :=
  Matrix.of fun r c ↦
    (match r.1 with
    | 0  => ind1 0 | 1  => ind1 1 | 2  => ind1 2 | 3  => ind1 3
    | 4  => ind1 4 | 5  => ind1 7 + ind1 8 | 6  => ind1 6 + ind1 7 + ind1 9 | 7  => ind1 10
    | 8  => ind1 5 | 9  => ind1 6 | 10 => ind1 7 | 11 => ind1 11
    | 12 => ind1 12 | 13 => ind1 13 | 14 => ind1 14 | _  => ind1 15) c

/-- Definitional unfolding of `transMat16`. -/
lemma transMat16_def : transMat16 =
    Matrix.of fun r c : Fin 16 ↦
      (match r.1 with
      | 0  => ind1 0 | 1  => ind1 1 | 2  => ind1 2 | 3  => ind1 3
      | 4  => ind1 4 | 5  => ind1 7 + ind1 8 | 6  => ind1 6 + ind1 7 + ind1 9 | 7  => ind1 10
      | 8  => ind1 5 | 9  => ind1 6 | 10 => ind1 7 | 11 => ind1 11
      | 12 => ind1 12 | 13 => ind1 13 | 14 => ind1 14 | _  => ind1 15) c := rfl

/-- Matrix product identity `transMat16Prime * kernel16Prime = polarTransformMatrix 4`. -/
theorem transMat16Prime_mul_kernel16Prime :
    transMat16Prime * kernel16Prime = polarTransformMatrix 4 := by
  ext r c
  rw [Matrix.mul_apply, polarTransformMatrix_apply_eq_arikanBit]
  fin_cases r <;> dsimp only <;>
    simp only [transMat16Prime_def, Matrix.of_apply, Pi.add_apply, add_mul,
      Finset.sum_add_distrib, rowSum_ind1] <;>
    fin_cases c <;> dsimp only <;> rfl

/-- Matrix product identity `transMat16 * kernel16 = polarTransformMatrix 4`. -/
theorem transMat16_mul_kernel16 :
    transMat16 * kernel16 = polarTransformMatrix 4 := by
  ext r c
  rw [Matrix.mul_apply, polarTransformMatrix_apply_eq_arikanBit]
  fin_cases r <;> dsimp only <;>
    simp only [transMat16_def, Matrix.of_apply, Pi.add_apply, add_mul,
      Finset.sum_add_distrib, rowSum_ind1] <;>
    fin_cases c <;> dsimp only <;> rfl

private def transMat16PrimeCol (φ : Fin 16) : Fin 16 → ZMod 2 :=
  match φ.1 with
  | 0  => ind1 0 | 1  => ind1 1 | 2  => ind1 2 | 3  => ind1 4
  | 4  => ind1 8 | 5  => ind1 6 + ind1 9 | 6  => ind1 5 + ind1 6 + ind1 10 | 7  => ind1 3
  | 8  => ind1 12 | 9  => ind1 5 | 10 => ind1 6 | 11 => ind1 7
  | 12 => ind1 11 | 13 => ind1 13 | 14 => ind1 14 | _  => ind1 15

private lemma transMat16Prime_eq_col (r φ : Fin 16) :
    transMat16Prime r φ = transMat16PrimeCol φ r := by
  fin_cases r <;> fin_cases φ <;> dsimp only <;> rfl

private def transMat16Col (φ : Fin 16) : Fin 16 → ZMod 2 :=
  match φ.1 with
  | 0  => ind1 0 | 1  => ind1 1 | 2  => ind1 2 | 3  => ind1 3
  | 4  => ind1 4 | 5  => ind1 8 | 6  => ind1 6 + ind1 9 | 7  => ind1 5 + ind1 6 + ind1 10
  | 8  => ind1 5 | 9  => ind1 6 | 10 => ind1 7 | 11 => ind1 11
  | 12 => ind1 12 | 13 => ind1 13 | 14 => ind1 14 | _  => ind1 15

private lemma transMat16_eq_col (r φ : Fin 16) :
    transMat16 r φ = transMat16Col φ r := by
  fin_cases r <;> fin_cases φ <;> dsimp only <;> rfl

private def perm16Prime : Equiv.Perm (Fin 16) where
  toFun := vec16 0 1 2 7 3 9 10 11 4 5 6 12 8 13 14 15
  invFun := vec16 0 1 2 4 8 9 10 3 12 5 6 7 11 13 14 15
  left_inv i := by fin_cases i <;> dsimp only <;> rfl
  right_inv i := by fin_cases i <;> dsimp only <;> rfl

private def perm16 : Equiv.Perm (Fin 16) where
  toFun := vec16 0 1 2 3 4 8 9 10 5 6 7 11 12 13 14 15
  invFun := vec16 0 1 2 3 4 8 9 10 5 6 7 11 12 13 14 15
  left_inv i := by fin_cases i <;> dsimp only <;> rfl
  right_inv i := by fin_cases i <;> dsimp only <;> rfl

/-- Invertibility of `transMat16Prime` over `ZMod 2`. -/
theorem isUnit_transMat16Prime : IsUnit transMat16Prime := by
  refine isUnit_of_upperTriangular_perm transMat16Prime perm16Prime ?_ ?_
  · intro i j hij
    rw [Matrix.submatrix_apply, id_eq, transMat16Prime_eq_col]
    fin_cases j <;> dsimp only <;>
      simp only [perm16Prime, Equiv.coe_fn_mk, vec16, transMat16PrimeCol]
    all_goals first
      | exact ind1_eq_zero_of_lt hij
      | exact ind1_add_eq_zero_of_lt rfl hij
      | exact ind1_add3_eq_zero_of_lt rfl rfl hij
  · intro j
    rw [Matrix.submatrix_apply, id_eq, transMat16Prime_eq_col]
    fin_cases j <;> dsimp only <;> rfl

/-- Invertibility of `transMat16` over `ZMod 2`. -/
theorem isUnit_transMat16 : IsUnit transMat16 := by
  refine isUnit_of_upperTriangular_perm transMat16 perm16 ?_ ?_
  · intro i j hij
    rw [Matrix.submatrix_apply, id_eq, transMat16_eq_col]
    fin_cases j <;> dsimp only <;>
      simp only [perm16, Equiv.coe_fn_mk, vec16, transMat16Col]
    all_goals first
      | exact ind1_eq_zero_of_lt hij
      | exact ind1_add_eq_zero_of_lt rfl hij
      | exact ind1_add3_eq_zero_of_lt rfl rfl hij
  · intro j
    rw [Matrix.submatrix_apply, id_eq, transMat16_eq_col]
    fin_cases j <;> dsimp only <;> rfl

/-- Invertibility of `kernel16Prime` over `ZMod 2`. -/
theorem isUnit_kernel16Prime : IsUnit kernel16Prime :=
  isUnit_right_of_mul_eq transMat16Prime kernel16Prime (polarTransformMatrix 4)
    transMat16Prime_mul_kernel16Prime (isUnit_polarTransformMatrix 4)

/-- Invertibility of `kernel16` over `ZMod 2`. -/
theorem isUnit_kernel16 : IsUnit kernel16 :=
  isUnit_right_of_mul_eq transMat16 kernel16 (polarTransformMatrix 4)
    transMat16_mul_kernel16 (isUnit_polarTransformMatrix 4)

/-- Verification that `kernel16Prime` is a binary polarization kernel. -/
theorem isPolarizationKernel_kernel16Prime : IsPolarizationKernel kernel16Prime := by
  rw [isPolarizationKernel_iff]
  refine ⟨isUnit_kernel16Prime,
    not_blockTriangular_of_last_row_ones (by decide) kernel16Prime fun j ↦ ?_⟩
  fin_cases j <;> dsimp only <;> rfl

/-- Verification that `kernel16` is a binary polarization kernel. -/
theorem isPolarizationKernel_kernel16 : IsPolarizationKernel kernel16 := by
  rw [isPolarizationKernel_iff]
  refine ⟨isUnit_kernel16,
    not_blockTriangular_of_last_row_ones (by decide) kernel16 fun j ↦ ?_⟩
  fin_cases j <;> dsimp only <;> rfl

/-- Exact transition-matrix inverse identity
`polarTransformMatrix 4 * kernel16Prime⁻¹ = transMat16Prime`. -/
theorem polarTransformMatrix_four_mul_kernel16Prime_inv :
    polarTransformMatrix 4 * kernel16Prime⁻¹ = transMat16Prime :=
  mul_inv_eq_of_mul_eq transMat16Prime kernel16Prime (polarTransformMatrix 4)
    transMat16Prime_mul_kernel16Prime isUnit_kernel16Prime

/-- Exact transition-matrix inverse identity `polarTransformMatrix 4 * kernel16⁻¹ = transMat16`.
-/
theorem polarTransformMatrix_four_mul_kernel16_inv :
    polarTransformMatrix 4 * kernel16⁻¹ = transMat16 :=
  mul_inv_eq_of_mul_eq transMat16 kernel16 (polarTransformMatrix 4)
    transMat16_mul_kernel16 isUnit_kernel16

/-- Explicit input-symbol transition expression `(v ᵥ* transMat16Prime) φ` for `K'_{16}`. -/
def kernel16PrimeExpr (v : Fin 16 → ZMod 2) : Fin 16 → ZMod 2 :=
  vec16 (v 0) (v 1) (v 2) (v 4) (v 8) (v 6 + v 9) (v 5 + v 6 + v 10) (v 3)
    (v 12) (v 5) (v 6) (v 7) (v 11) (v 13) (v 14) (v 15)

/-- Explicit input-symbol transition expression `(v ᵥ* transMat16) φ` for `K_{16}`. -/
def kernel16Expr (v : Fin 16 → ZMod 2) : Fin 16 → ZMod 2 :=
  vec16 (v 0) (v 1) (v 2) (v 3) (v 4) (v 8) (v 6 + v 9) (v 5 + v 6 + v 10)
    (v 5) (v 6) (v 7) (v 11) (v 12) (v 13) (v 14) (v 15)

/-- Explicit input-symbol transition formulas `(v ᵥ* transMat16Prime) φ` for `K'_{16}`. -/
theorem vecMul_transMat16Prime_apply (v : Fin 16 → ZMod 2) (φ : Fin 16) :
    (v ᵥ* transMat16Prime) φ = kernel16PrimeExpr v φ := by
  change (∑ s : Fin 16, v s * transMat16Prime s φ) = kernel16PrimeExpr v φ
  simp_rw [transMat16Prime_eq_col]
  fin_cases φ <;> dsimp only <;>
    simp only [transMat16PrimeCol, kernel16PrimeExpr, vec16, Pi.add_apply, mul_add,
      Finset.sum_add_distrib, vecMul_ind1]

/-- Exact input-symbol transition equations $u_\phi = (v T)_\phi$ for `K'_{16}` when
`u ᵥ* kernel16Prime = v ᵥ* polarTransformMatrix 4`. -/
theorem kernel16Prime_input_transitions (u v : Fin 16 → ZMod 2)
    (huv : u ᵥ* kernel16Prime = v ᵥ* polarTransformMatrix 4) (φ : Fin 16) :
    u φ = kernel16PrimeExpr v φ := by
  rw [inputVec_eq_vecMul_transMat transMat16Prime kernel16Prime (polarTransformMatrix 4)
    transMat16Prime_mul_kernel16Prime isUnit_kernel16Prime u v huv]
  exact vecMul_transMat16Prime_apply v φ

/-- Explicit input-symbol transition formulas `(v ᵥ* transMat16) φ` for `K_{16}`. -/
theorem vecMul_transMat16_apply (v : Fin 16 → ZMod 2) (φ : Fin 16) :
    (v ᵥ* transMat16) φ = kernel16Expr v φ := by
  change (∑ s : Fin 16, v s * transMat16 s φ) = kernel16Expr v φ
  simp_rw [transMat16_eq_col]
  fin_cases φ <;> dsimp only <;>
    simp only [transMat16Col, kernel16Expr, vec16, Pi.add_apply, mul_add,
      Finset.sum_add_distrib, vecMul_ind1]

/-- Exact input-symbol transition equations $u_\phi = (v T)_\phi$ for `K_{16}` when
`u ᵥ* kernel16 = v ᵥ* polarTransformMatrix 4`. -/
theorem kernel16_input_transitions (u v : Fin 16 → ZMod 2)
    (huv : u ᵥ* kernel16 = v ᵥ* polarTransformMatrix 4) (φ : Fin 16) :
    u φ = kernel16Expr v φ := by
  rw [inputVec_eq_vecMul_transMat transMat16 kernel16 (polarTransformMatrix 4)
    transMat16_mul_kernel16 isUnit_kernel16 u v huv]
  exact vecMul_transMat16_apply v φ

/-- Last-nonzero row index schedule $\tau_\phi$ for `transMat16Prime`. -/
def tau16PrimeVal : Fin 16 → ℕ :=
  vec16 0 1 2 4 8 9 10 3 12 5 6 7 11 13 14 15

/-- Last-nonzero row index schedule $\tau_\phi$ for `transMat16`. -/
def tau16Val : Fin 16 → ℕ :=
  vec16 0 1 2 3 4 8 9 10 5 6 7 11 12 13 14 15

/-- Exact last-nonzero row positions $\tau_\phi$ for `transMat16Prime`. -/
theorem tauIndex_transMat16Prime (φ : Fin 16) :
    tauIndex transMat16Prime φ = tau16PrimeVal φ :=
  tauIndex_of_col_eq transMat16Prime transMat16PrimeCol transMat16Prime_eq_col
    tau16PrimeVal (by decide) φ

/-- Exact last-nonzero row positions $\tau_\phi$ for `transMat16`. -/
theorem tauIndex_transMat16 (φ : Fin 16) :
    tauIndex transMat16 φ = tau16Val φ :=
  tauIndex_of_col_eq transMat16 transMat16Col transMat16_eq_col
    tau16Val (by decide) φ

/-- Expected $(\tau_\phi, h_\phi, \mathcal{D}_\phi)$ schedule for $K'_{16}$ across all 16 phases. -/
def table16PrimeSpec : Fin 16 → ℕ × ℕ × Finset ℕ :=
  vec16
    (0, 0, ∅) (1, 1, ∅) (2, 2, ∅) (4, 4, {3})
    (8, 8, {3, 5, 6, 7}) (9, 9, {3, 5, 6, 7}) (10, 10, {3, 5, 6, 7}) (3, 10, {5, 6, 7})
    (12, 12, {5, 6, 7, 11}) (5, 12, {6, 7, 11}) (6, 12, {7, 11}) (7, 12, {11})
    (11, 12, ∅) (13, 13, ∅) (14, 14, ∅) (15, 15, ∅)

/-- Expected $(\tau_\phi, h_\phi, \mathcal{D}_\phi)$ schedule for $K_{16}$ across all 16 phases. -/
def table16Spec : Fin 16 → ℕ × ℕ × Finset ℕ :=
  vec16
    (0, 0, ∅) (1, 1, ∅) (2, 2, ∅) (3, 3, ∅)
    (4, 4, ∅) (8, 8, {5, 6, 7}) (9, 9, {5, 6, 7}) (10, 10, {5, 6, 7})
    (5, 10, {6, 7}) (6, 10, {7}) (7, 10, ∅) (11, 11, ∅)
    (12, 12, ∅) (13, 13, ∅) (14, 14, ∅) (15, 15, ∅)

private lemma table_eval_of_tau_eq {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2))
    (tauFn : Fin l → ℕ) (htau : ∀ φ, tauIndex T φ = tauFn φ)
    (spec : Fin l → ℕ × ℕ × Finset ℕ)
    (hcheck : ∀ φ : Fin l,
      (tauFn φ,
        (Finset.univ.filter fun φ' : Fin l ↦ φ'.1 ≤ φ.1).sup tauFn,
        Finset.range ((Finset.univ.filter fun φ' : Fin l ↦ φ'.1 ≤ φ.1).sup tauFn + 1) \
          (Finset.univ.filter fun φ' : Fin l ↦ φ'.1 ≤ φ.1).image tauFn) = spec φ)
    (φ : Fin l) :
    (tauIndex T φ, windowHorizon T φ, decodingWindow T φ) = spec φ := by
  have h1 : windowHorizon T φ =
      (Finset.univ.filter fun φ' : Fin l ↦ φ'.1 ≤ φ.1).sup tauFn := by
    rw [windowHorizon_def]
    exact Finset.sup_congr rfl fun φ' _ ↦ htau φ'
  have h2 : (Finset.univ.filter fun φ' : Fin l ↦ φ'.1 ≤ φ.1).image (tauIndex T) =
      (Finset.univ.filter fun φ' : Fin l ↦ φ'.1 ≤ φ.1).image tauFn :=
    Finset.image_congr fun φ' _ ↦ htau φ'
  rw [htau φ, decodingWindow_def, h1, h2]
  exact hcheck φ

/-- Exact verification of $(\tau_\phi, h_\phi, \mathcal{D}_\phi)$ for `kernel16Prime` across all
16 phases. -/
theorem kernel16Prime_table_spec (φ : Fin 16) :
    (tauIndex transMat16Prime φ, windowHorizon transMat16Prime φ,
      decodingWindow transMat16Prime φ) = table16PrimeSpec φ :=
  table_eval_of_tau_eq transMat16Prime tau16PrimeVal tauIndex_transMat16Prime
    table16PrimeSpec (by decide) φ

/-- Exact verification of $(\tau_\phi, h_\phi, \mathcal{D}_\phi)$ for `kernel16` across all 16
phases. -/
theorem kernel16_table_spec (φ : Fin 16) :
    (tauIndex transMat16 φ, windowHorizon transMat16 φ,
      decodingWindow transMat16 φ) = table16Spec φ :=
  table_eval_of_tau_eq transMat16 tau16Val tauIndex_transMat16
    table16Spec (by decide) φ

end Kernels16

/-! ### 3. The $32 \times 32$ Polarization Kernel $K_{32}$ -/

section Kernel32

/-- The $32 \times 32$ binary polarization kernel $K_{32}$ with polarization rate $E = 0.521936$
and scaling exponent $\mu = 3.417$. -/
def kernel32 : Matrix (Fin 32) (Fin 32) (ZMod 2) :=
  Matrix.of fun i j ↦
    (match i.1 with
    | 0  => vec32 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    | 1  => vec32 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    | 2  => vec32 1 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    | 3  => vec32 1 1 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    | 4  => vec32 1 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    | 5  => vec32 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    | 6  => vec32 1 1 0 0 0 0 0 0 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    | 7  => vec32 1 0 1 0 0 0 0 0 1 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    | 8  => vec32 1 0 1 0 1 1 0 0 0 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    | 9  => vec32 0 1 1 0 1 0 1 0 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    | 10 => vec32 1 1 1 1 1 1 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    | 11 => vec32 1 1 1 1 0 0 0 0 1 1 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    | 12 => vec32 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    | 13 => vec32 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    | 14 => vec32 0 1 0 0 1 0 0 0 1 0 0 0 1 0 0 0 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    | 15 => vec32 1 1 0 0 1 1 0 0 1 1 0 0 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    | 16 => vec32 1 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0
    | 17 => vec32 1 1 1 1 0 0 0 0 0 0 0 0 0 0 0 0 1 1 1 1 0 0 0 0 0 0 0 0 0 0 0 0
    | 18 => vec32 0 1 0 1 1 0 1 0 1 0 1 0 1 0 1 0 1 1 1 1 0 0 0 0 0 0 0 0 0 0 0 0
    | 19 => vec32 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    | 20 => vec32 1 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 1 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0
    | 21 => vec32 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0
    | 22 => vec32 1 1 0 0 0 0 0 0 1 1 0 0 0 0 0 0 1 1 0 0 0 0 0 0 1 1 0 0 0 0 0 0
    | 23 => vec32 1 0 1 0 0 0 0 0 1 0 1 0 0 0 0 0 1 0 1 0 0 0 0 0 1 0 1 0 0 0 0 0
    | 24 => vec32 1 0 1 0 1 1 0 0 0 1 1 0 0 0 0 0 1 0 1 0 1 1 0 0 0 1 1 0 0 0 0 0
    | 25 => vec32 0 1 1 0 1 0 1 0 1 1 0 0 0 0 0 0 0 1 1 0 1 0 1 0 1 1 0 0 0 0 0 0
    | 26 => vec32 1 1 1 1 1 1 1 1 0 0 0 0 0 0 0 0 1 1 1 1 1 1 1 1 0 0 0 0 0 0 0 0
    | 27 => vec32 1 1 1 1 0 0 0 0 1 1 1 1 0 0 0 0 1 1 1 1 0 0 0 0 1 1 1 1 0 0 0 0
    | 28 => vec32 1 0 0 0 1 0 0 0 1 0 0 0 1 0 0 0 1 0 0 0 1 0 0 0 1 0 0 0 1 0 0 0
    | 29 => vec32 1 1 0 0 1 1 0 0 1 1 0 0 1 1 0 0 1 1 0 0 1 1 0 0 1 1 0 0 1 1 0 0
    | 30 => vec32 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0
    | _  => fun _ ↦ 1) j

/-- Sparse transition matrix $T = F_5 K_{32}^{-1}$ with at most three nonzero entries per row and
per column. -/
def transMat32 : Matrix (Fin 32) (Fin 32) (ZMod 2) :=
  Matrix.of fun r c ↦
    (match r.1 with
    | 0  => ind1 0 | 1  => ind1 1 | 2  => ind1 2 | 3  => ind1 3
    | 4  => ind1 4 | 5  => ind1 6 + ind1 7 + ind1 8 | 6  => ind1 6 + ind1 9 | 7  => ind1 10
    | 8  => ind1 5 | 9  => ind1 6 | 10 => ind1 7 | 11 => ind1 11
    | 12 => ind1 13 + ind1 14 | 13 => ind1 15 | 14 => ind1 17 + ind1 18 | 15 => ind1 19
    | 16 => ind1 12 | 17 => ind1 13 | 18 => ind1 16 | 19 => ind1 17
    | 20 => ind1 20 | 21 => ind1 22 + ind1 23 + ind1 24 | 22 => ind1 22 + ind1 25 | 23 => ind1 26
    | 24 => ind1 21 | 25 => ind1 22 | 26 => ind1 23 | 27 => ind1 27
    | 28 => ind1 28 | 29 => ind1 29 | 30 => ind1 30 | _  => ind1 31) c

/-- Definitional unfolding of `transMat32`. -/
lemma transMat32_def : transMat32 =
    Matrix.of fun r c : Fin 32 ↦
      (match r.1 with
      | 0  => ind1 0 | 1  => ind1 1 | 2  => ind1 2 | 3  => ind1 3
      | 4  => ind1 4 | 5  => ind1 6 + ind1 7 + ind1 8 | 6  => ind1 6 + ind1 9 | 7  => ind1 10
      | 8  => ind1 5 | 9  => ind1 6 | 10 => ind1 7 | 11 => ind1 11
      | 12 => ind1 13 + ind1 14 | 13 => ind1 15 | 14 => ind1 17 + ind1 18 | 15 => ind1 19
      | 16 => ind1 12 | 17 => ind1 13 | 18 => ind1 16 | 19 => ind1 17
      | 20 => ind1 20 | 21 => ind1 22 + ind1 23 + ind1 24 | 22 => ind1 22 + ind1 25 | 23 => ind1 26
      | 24 => ind1 21 | 25 => ind1 22 | 26 => ind1 23 | 27 => ind1 27
      | 28 => ind1 28 | 29 => ind1 29 | 30 => ind1 30 | _  => ind1 31) c := rfl

private lemma transMat32_mul_q0 (r c : Fin 32) (hr : r.1 < 8) :
    (transMat32 * kernel32) r c = polarTransformMatrix 5 r c := by
  rw [Matrix.mul_apply, polarTransformMatrix_apply_eq_arikanBit]
  fin_cases r <;> dsimp only at hr ⊢ <;> first | omega |
    (simp only [transMat32_def, Matrix.of_apply, Pi.add_apply, add_mul,
      Finset.sum_add_distrib, rowSum_ind1]; fin_cases c <;> dsimp only <;> rfl)

private lemma transMat32_mul_q1 (r c : Fin 32) (hr1 : 8 ≤ r.1) (hr2 : r.1 < 16) :
    (transMat32 * kernel32) r c = polarTransformMatrix 5 r c := by
  rw [Matrix.mul_apply, polarTransformMatrix_apply_eq_arikanBit]
  fin_cases r <;> dsimp only at hr1 hr2 ⊢ <;> first | omega |
    (simp only [transMat32_def, Matrix.of_apply, Pi.add_apply, add_mul,
      Finset.sum_add_distrib, rowSum_ind1]; fin_cases c <;> dsimp only <;> rfl)

private lemma transMat32_mul_q2 (r c : Fin 32) (hr1 : 16 ≤ r.1) (hr2 : r.1 < 24) :
    (transMat32 * kernel32) r c = polarTransformMatrix 5 r c := by
  rw [Matrix.mul_apply, polarTransformMatrix_apply_eq_arikanBit]
  fin_cases r <;> dsimp only at hr1 hr2 ⊢ <;> first | omega |
    (simp only [transMat32_def, Matrix.of_apply, Pi.add_apply, add_mul,
      Finset.sum_add_distrib, rowSum_ind1]; fin_cases c <;> dsimp only <;> rfl)

private lemma transMat32_mul_q3 (r c : Fin 32) (hr : 24 ≤ r.1) :
    (transMat32 * kernel32) r c = polarTransformMatrix 5 r c := by
  rw [Matrix.mul_apply, polarTransformMatrix_apply_eq_arikanBit]
  fin_cases r <;> dsimp only at hr ⊢ <;> first | omega |
    (simp only [transMat32_def, Matrix.of_apply, rowSum_ind1];
      fin_cases c <;> dsimp only <;> rfl)

/-- Matrix product identity `transMat32 * kernel32 = polarTransformMatrix 5`. -/
theorem transMat32_mul_kernel32 : transMat32 * kernel32 = polarTransformMatrix 5 := by
  ext r c
  rcases Nat.lt_or_ge r.1 16 with h16 | h16
  · rcases Nat.lt_or_ge r.1 8 with h8 | h8
    · exact transMat32_mul_q0 r c h8
    · exact transMat32_mul_q1 r c h8 h16
  · rcases Nat.lt_or_ge r.1 24 with h24 | h24
    · exact transMat32_mul_q2 r c h16 h24
    · exact transMat32_mul_q3 r c h24

private def transMat32Col (φ : Fin 32) : Fin 32 → ZMod 2 :=
  match φ.1 with
  | 0  => ind1 0 | 1  => ind1 1 | 2  => ind1 2 | 3  => ind1 3
  | 4  => ind1 4 | 5  => ind1 8 | 6  => ind1 5 + ind1 6 + ind1 9 | 7  => ind1 5 + ind1 10
  | 8  => ind1 5 | 9  => ind1 6 | 10 => ind1 7 | 11 => ind1 11
  | 12 => ind1 16 | 13 => ind1 12 + ind1 17 | 14 => ind1 12 | 15 => ind1 13
  | 16 => ind1 18 | 17 => ind1 14 + ind1 19 | 18 => ind1 14 | 19 => ind1 15
  | 20 => ind1 20 | 21 => ind1 24 | 22 => ind1 21 + ind1 22 + ind1 25 | 23 => ind1 21 + ind1 26
  | 24 => ind1 21 | 25 => ind1 22 | 26 => ind1 23 | 27 => ind1 27
  | 28 => ind1 28 | 29 => ind1 29 | 30 => ind1 30 | _  => ind1 31

private lemma transMat32_eq_col (r φ : Fin 32) :
    transMat32 r φ = transMat32Col φ r := by
  fin_cases r <;> fin_cases φ <;> dsimp only <;> rfl

private def perm32 : Equiv.Perm (Fin 32) where
  toFun := vec32 0 1 2 3 4 8 9 10 5 6 7 11 14 15 18 19 12 13 16 17 20 24 25 26 21 22 23 27 28 29
    30 31
  invFun := vec32 0 1 2 3 4 8 9 10 5 6 7 11 16 17 12 13 18 19 14 15 20 24 25 26 21 22 23 27 28 29
    30 31
  left_inv i := by fin_cases i <;> dsimp only <;> rfl
  right_inv i := by fin_cases i <;> dsimp only <;> rfl

/-- Invertibility of `transMat32` over `ZMod 2`. -/
theorem isUnit_transMat32 : IsUnit transMat32 := by
  refine isUnit_of_upperTriangular_perm transMat32 perm32 ?_ ?_
  · intro i j hij
    rw [Matrix.submatrix_apply, id_eq, transMat32_eq_col]
    fin_cases j <;> dsimp only <;>
      simp only [perm32, Equiv.coe_fn_mk, vec32, transMat32Col]
    all_goals first
      | exact ind1_eq_zero_of_lt hij
      | exact ind1_add_eq_zero_of_lt rfl hij
      | exact ind1_add3_eq_zero_of_lt rfl rfl hij
  · intro j
    rw [Matrix.submatrix_apply, id_eq, transMat32_eq_col]
    fin_cases j <;> dsimp only <;> rfl

/-- Invertibility of `kernel32` over `ZMod 2`. -/
theorem isUnit_kernel32 : IsUnit kernel32 :=
  isUnit_right_of_mul_eq transMat32 kernel32 (polarTransformMatrix 5)
    transMat32_mul_kernel32 (isUnit_polarTransformMatrix 5)

/-- Verification that `kernel32` is a binary polarization kernel. -/
theorem isPolarizationKernel_kernel32 : IsPolarizationKernel kernel32 := by
  rw [isPolarizationKernel_iff]
  refine ⟨isUnit_kernel32,
    not_blockTriangular_of_last_row_ones (by decide) kernel32 fun j ↦ ?_⟩
  fin_cases j <;> dsimp only <;> rfl

/-- Exact transition-matrix inverse identity `polarTransformMatrix 5 * kernel32⁻¹ = transMat32`.
-/
theorem polarTransformMatrix_five_mul_kernel32_inv :
    polarTransformMatrix 5 * kernel32⁻¹ = transMat32 :=
  mul_inv_eq_of_mul_eq transMat32 kernel32 (polarTransformMatrix 5)
    transMat32_mul_kernel32 isUnit_kernel32

/-- Explicit input-symbol transition expression `(v ᵥ* transMat32) φ` for `K_{32}`. -/
def kernel32Expr (v : Fin 32 → ZMod 2) : Fin 32 → ZMod 2 :=
  vec32 (v 0) (v 1) (v 2) (v 3) (v 4) (v 8) (v 5 + v 6 + v 9) (v 5 + v 10)
    (v 5) (v 6) (v 7) (v 11) (v 16) (v 12 + v 17) (v 12) (v 13)
    (v 18) (v 14 + v 19) (v 14) (v 15) (v 20) (v 24) (v 21 + v 22 + v 25) (v 21 + v 26)
    (v 21) (v 22) (v 23) (v 27) (v 28) (v 29) (v 30) (v 31)

/-- Explicit input-symbol transition formulas `(v ᵥ* transMat32) φ` for `K_{32}`. -/
theorem vecMul_transMat32_apply (v : Fin 32 → ZMod 2) (φ : Fin 32) :
    (v ᵥ* transMat32) φ = kernel32Expr v φ := by
  change (∑ s : Fin 32, v s * transMat32 s φ) = kernel32Expr v φ
  simp_rw [transMat32_eq_col]
  fin_cases φ <;> dsimp only <;>
    simp only [transMat32Col, kernel32Expr, vec32, Pi.add_apply, mul_add,
      Finset.sum_add_distrib, vecMul_ind1]

/-- Exact input-symbol transition equations $u_\phi = (v T)_\phi$ for `K_{32}` when
`u ᵥ* kernel32 = v ᵥ* polarTransformMatrix 5`. -/
theorem kernel32_input_transitions (u v : Fin 32 → ZMod 2)
    (huv : u ᵥ* kernel32 = v ᵥ* polarTransformMatrix 5) (φ : Fin 32) :
    u φ = kernel32Expr v φ := by
  rw [inputVec_eq_vecMul_transMat transMat32 kernel32 (polarTransformMatrix 5)
    transMat32_mul_kernel32 isUnit_kernel32 u v huv]
  exact vecMul_transMat32_apply v φ

/-- Last-nonzero row index schedule $\tau_\phi$ for `transMat32`. -/
def tau32Val : Fin 32 → ℕ :=
  vec32 0 1 2 3 4 8 9 10 5 6 7 11 16 17 12 13 18 19 14 15 20 24 25 26 21 22 23 27 28 29 30 31

/-- Exact last-nonzero row positions $\tau_\phi$ for `transMat32`. -/
theorem tauIndex_transMat32 (φ : Fin 32) :
    tauIndex transMat32 φ = tau32Val φ :=
  tauIndex_of_col_eq transMat32 transMat32Col transMat32_eq_col
    tau32Val (by decide) φ

/-- Expected $(\tau_\phi, h_\phi, \mathcal{D}_\phi)$ schedule for $K_{32}$ across all 32 phases. -/
def table32Spec : Fin 32 → ℕ × ℕ × Finset ℕ :=
  vec32
    (0, 0, ∅) (1, 1, ∅) (2, 2, ∅) (3, 3, ∅)
    (4, 4, ∅) (8, 8, {5, 6, 7}) (9, 9, {5, 6, 7}) (10, 10, {5, 6, 7})
    (5, 10, {6, 7}) (6, 10, {7}) (7, 10, ∅) (11, 11, ∅)
    (16, 16, {12, 13, 14, 15}) (17, 17, {12, 13, 14, 15})
    (12, 17, {13, 14, 15}) (13, 17, {14, 15})
    (18, 18, {14, 15}) (19, 19, {14, 15}) (14, 19, {15}) (15, 19, ∅)
    (20, 20, ∅) (24, 24, {21, 22, 23}) (25, 25, {21, 22, 23}) (26, 26, {21, 22, 23})
    (21, 26, {22, 23}) (22, 26, {23}) (23, 26, ∅) (27, 27, ∅)
    (28, 28, ∅) (29, 29, ∅) (30, 30, ∅) (31, 31, ∅)

/-- Exact verification of $(\tau_\phi, h_\phi, \mathcal{D}_\phi)$ for `kernel32` across all 32
phases. -/
theorem kernel32_table_spec (φ : Fin 32) :
    (tauIndex transMat32 φ, windowHorizon transMat32 φ,
      decodingWindow transMat32 φ) = table32Spec φ :=
  table_eval_of_tau_eq transMat32 tau32Val tauIndex_transMat32
    table32Spec (by decide) φ

end Kernel32

/-! ### 4. Kernel-Level Discrepancy Witnesses -/

section ErrataWitnesses

/-- The $2 \times 2$ skew binary polarization kernel
$\begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix}$ over `ZMod 2`. -/
def kernelSkew2 : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j : Fin 2 ↦ if i.1 = 0 ∧ j.1 = 0 then 0 else 1

/-- Definitional unfolding of `kernelSkew2`. -/
lemma kernelSkew2_def :
    kernelSkew2 = Matrix.of fun i j : Fin 2 ↦ if i.1 = 0 ∧ j.1 = 0 then 0 else 1 := rfl

/-- Pointwise evaluation of `kernelSkew2`. -/
@[simp, grind =]
theorem kernelSkew2_apply (i j : Fin 2) :
    kernelSkew2 i j = if i.1 = 0 ∧ j.1 = 0 then 0 else 1 := rfl

/-- Transition matrix $T = F_1 K_{2,\mathrm{skew}}^{-1} = \begin{pmatrix} 1 & 1 \\ 0 & 1
\end{pmatrix}$ for `kernelSkew2`. -/
def transMatSkew2 : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun r c : Fin 2 ↦ if r.1 = 1 ∧ c.1 = 0 then 0 else 1

/-- Definitional unfolding of `transMatSkew2`. -/
lemma transMatSkew2_def :
    transMatSkew2 = Matrix.of fun r c : Fin 2 ↦ if r.1 = 1 ∧ c.1 = 0 then 0 else 1 := rfl

/-- Matrix product identity `transMatSkew2 * kernelSkew2 = polarTransformMatrix 1`. -/
theorem transMatSkew2_mul_kernelSkew2 : transMatSkew2 * kernelSkew2 = polarTransformMatrix 1 := by
  ext r c
  rw [polarTransformMatrix_one_eq_arikanKernel]
  fin_cases r <;> fin_cases c <;>
    simp only [transMatSkew2, kernelSkew2, arikanKernel_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply] <;> decide

/-- Verification that `kernelSkew2` is a binary polarization kernel. -/
theorem isPolarizationKernel_skew2 : IsPolarizationKernel kernelSkew2 := by
  rw [isPolarizationKernel_iff]
  refine ⟨⟨⟨kernelSkew2, Matrix.of fun i j : Fin 2 ↦ if i.1 = 1 ∧ j.1 = 1 then 0 else 1,
    ?_, ?_⟩, rfl⟩,
    not_blockTriangular_of_last_row_ones (by decide) kernelSkew2 fun j ↦ by
      fin_cases j <;> dsimp only <;> rfl⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide

/-- At phase $\phi = 1$, `transMatSkew2` has empty decoding window $\mathcal{D}_1 = \emptyset$. -/
theorem decodingWindow_transMatSkew2_one : decodingWindow transMatSkew2 1 = ∅ := by
  have htau : ∀ φ : Fin 2, tauIndex transMatSkew2 φ = φ.1 := by
    intro φ
    fin_cases φ
    · refine tauIndex_eq_of_lt transMatSkew2 0 0 (by decide) fun s hs ↦ ?_
      fin_cases s <;> dsimp only at hs ⊢ <;> first | omega | rfl
    · refine tauIndex_eq_of_lt transMatSkew2 1 1 (by decide) fun s hs ↦ ?_
      fin_cases s <;> dsimp only at hs ⊢ <;> omega
  exact table_eval_of_tau_eq transMatSkew2 Fin.val htau
    (fun φ ↦ (φ.1, φ.1, ∅)) (by decide) 1 |> fun h ↦ congrArg (·.2.2) h

/-- Exact sign-inversion formula $\mathbf{S}_{1,1} = (-1)^{\widehat{u}_0} S_1^{(1)}$ for
`kernelSkew2` at phase $\phi = 1$ with empty decoding window $\mathcal{D}_1 = \emptyset$. -/
theorem skew2_phase1_llr_eq {Y : Type*} (W : ZMod 2 → Y → ℝ) (yOut : Fin 2 → Y)
    (hy : ∀ k, 0 < W 0 (yOut k) ∧ 0 < W 1 (yOut k)) (uHat : Fin 1 → ZMod 2) :
    polarApproxBitLLR W kernelSkew2 1 uHat yOut =
      (if uHat 0 = 0 then (1 : ℝ) else -1) *
        arikanLLR 1 1 uHat (fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))) := by
  let s : Fin (2 ^ 1) → ℝ := fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))
  have harikan : arikanLLR 1 1 uHat s =
      (if uHat 0 = 0 then (1 : ℝ) else -1) * s 0 + s 1 := by
    rw [arikanLLR_succ_odd 0 0 uHat s, arikanCheckNodeP_def]
    simp [arikanLLR_zero, s, evenHalf_apply, oddHalf_apply]
  have hpref : ∀ b : ZMod 2,
      polarApproxPrefixWeight W kernelSkew2 1 (Fin.snoc uHat b) yOut =
        W b (yOut 0) * W (uHat 0 + b) (yOut 1) := by
    intro b
    have hsing : polarPrefixFinset 2 1 (Fin.snoc uHat b) = {Fin.snoc uHat b} := by
      ext w
      rw [mem_polarPrefixFinset_iff, Finset.mem_singleton]
      refine ⟨fun hw ↦ funext fun k ↦ hw k k.isLt, fun hw k _ ↦ ?_⟩
      subst hw
      rfl
    rw [polarApproxPrefixWeight_eq_sSup, hsing, Finset.coe_singleton, Set.image_singleton,
      csSup_singleton, channelBlockLikelihood_apply, Fin.prod_univ_two]
    have h0 : ((Fin.snoc uHat b) ᵥ* kernelSkew2) 0 = b := by
      suffices @Fin.snoc 1 (fun _ ↦ ZMod 2) uHat b 1 = b by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two, kernelSkew2_apply] using this
      exact @Fin.snoc_last 1 (fun _ ↦ ZMod 2) b uHat
    have h1 : ((Fin.snoc uHat b) ᵥ* kernelSkew2) 1 = uHat 0 + b := by
      simp [Matrix.vecMul, dotProduct, kernelSkew2_apply]
    rw [h0, h1]
  rw [polarApproxBitLLR_def, hpref 0, hpref 1, add_zero, harikan]
  generalize hu0 : uHat 0 = u0
  have hu : u0 = 0 ∨ u0 = 1 := by
    fin_cases u0 <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases hu with hu0 | hu1
  · have hmul : Real.log ((W 0 (yOut 0) * W 0 (yOut 1)) / (W 1 (yOut 0) * W 1 (yOut 1))) =
        Real.log (W 0 (yOut 0) / W 1 (yOut 0)) + Real.log (W 0 (yOut 1) / W 1 (yOut 1)) := by
      rw [Real.log_div (ne_of_gt (mul_pos (hy 0).1 (hy 1).1))
          (ne_of_gt (mul_pos (hy 0).2 (hy 1).2)),
        Real.log_mul (ne_of_gt (hy 0).1) (ne_of_gt (hy 1).1),
        Real.log_mul (ne_of_gt (hy 0).2) (ne_of_gt (hy 1).2),
        Real.log_div (ne_of_gt (hy 0).1) (ne_of_gt (hy 0).2),
        Real.log_div (ne_of_gt (hy 1).1) (ne_of_gt (hy 1).2)]
      ring
    simp [hu0, s, hmul]
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hadd : (1 : ZMod 2) + 1 = 0 := by decide
    have hmul : Real.log ((W 0 (yOut 0) * W 1 (yOut 1)) / (W 1 (yOut 0) * W 0 (yOut 1))) =
        Real.log (W 0 (yOut 0) / W 1 (yOut 0)) - Real.log (W 0 (yOut 1) / W 1 (yOut 1)) := by
      rw [Real.log_div (ne_of_gt (mul_pos (hy 0).1 (hy 1).2))
          (ne_of_gt (mul_pos (hy 0).2 (hy 1).1)),
        Real.log_mul (ne_of_gt (hy 0).1) (ne_of_gt (hy 1).2),
        Real.log_mul (ne_of_gt (hy 0).2) (ne_of_gt (hy 1).1),
        Real.log_div (ne_of_gt (hy 0).1) (ne_of_gt (hy 0).2),
        Real.log_div (ne_of_gt (hy 1).1) (ne_of_gt (hy 1).2)]
      ring
    simp only [hu1, h10, ↓reduceIte, hadd, s]
    rw [hmul]
    ring

/-- Counterexample showing that $\mathcal{D}_1 = \emptyset$ does not imply
$\mathbf{S}_{1,1} = S_1^{(1)}$: on `kernelSkew2` with $\widehat{u}_0 = 1$,
$\mathcal{D}_1 = \emptyset$ yet $\mathbf{S}_{1,1} = -S_1^{(1)} \neq S_1^{(1)}$. -/
theorem empty_window_sign_counterexample :
    ∃ (W : ZMod 2 → ZMod 2 → ℝ) (yOut : Fin 2 → ZMod 2) (uHat : Fin 1 → ZMod 2),
      (∀ k, 0 < W 0 (yOut k) ∧ 0 < W 1 (yOut k)) ∧
      decodingWindow transMatSkew2 1 = ∅ ∧
      uHat 0 = 1 ∧
      polarApproxBitLLR W kernelSkew2 1 uHat yOut =
        -arikanLLR 1 1 uHat (fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))) ∧
      polarApproxBitLLR W kernelSkew2 1 uHat yOut ≠
        arikanLLR 1 1 uHat (fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))) := by
  let W : ZMod 2 → ZMod 2 → ℝ := fun x y ↦ if x = y then 4 / 5 else 1 / 5
  let yOut : Fin 2 → ZMod 2 := fun k ↦ if k.1 = 0 then 0 else 1
  let uHat : Fin 1 → ZMod 2 := fun _ ↦ 1
  have hy : ∀ k, 0 < W 0 (yOut k) ∧ 0 < W 1 (yOut k) := fun k ↦ by
    fin_cases k <;> simp [W, yOut]
  refine ⟨W, yOut, uHat, hy, decodingWindow_transMatSkew2_one, rfl, ?_, ?_⟩
  · have hllr := skew2_phase1_llr_eq W yOut hy uHat
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simpa [uHat, h10] using hllr
  · have harikan : arikanLLR 1 1 uHat (fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))) =
        -2 * Real.log 4 := by
      rw [arikanLLR_succ_odd 0 0 uHat _]
      simp only [arikanLLR_zero, evenHalf_apply, oddHalf_apply, uHat, arikanCheckNodeP_one]
      change -Real.log (W 0 (yOut 0) / W 1 (yOut 0)) +
          Real.log (W 0 (yOut 1) / W 1 (yOut 1)) = -2 * Real.log 4
      have h0 : W 0 (yOut 0) / W 1 (yOut 0) = 4 := by norm_num [W, yOut]
      have h1 : W 0 (yOut 1) / W 1 (yOut 1) = 4⁻¹ := by norm_num [W, yOut]
      rw [h0, h1, Real.log_inv]
      ring
    have hllr := skew2_phase1_llr_eq W yOut hy uHat
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [uHat, h10, ↓reduceIte, neg_one_mul] at hllr
    rw [hllr, harikan]
    have hlog_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    linarith

private def vec11 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : α) (j : Fin 11) : α :=
  match j.1 with
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5
  | 6 => x6 | 7 => x7 | 8 => x8 | 9 => x9 | _ => x10

private def phase7Path (u7 v5 v6 v7 : ZMod 2) : Fin 11 → ZMod 2 :=
  vec11 0 0 0 u7 0 v5 v6 v7 0 v6 (v5 + v6)

private lemma phase7Path_inj :
    Function.Injective
      (fun p : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 ↦
        phase7Path p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  rintro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ h
  have h3 : a1 = b1 := congrFun h 3
  have h5 : a2 = b2 := congrFun h 5
  have h6 : a3 = b3 := congrFun h 6
  have h7 : a4 = b4 := congrFun h 7
  subst h3 h5 h6 h7
  rfl

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma penalty_zero_eq (S : ℝ) : scPathPenalty S 0 = min S 0 := by
  simp [scPathPenalty_eq_min]

private lemma penalty_one_eq (S : ℝ) : scPathPenalty S 1 = min (-S) 0 := by
  simp [scPathPenalty_eq_min]

private lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ b = a := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide

private lemma zmod2_add3_eq_zero_iff (a b d : ZMod 2) : a + (b + d) = 0 ↔ d = a + b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases d with rfl | rfl <;> decide

private lemma llr4_10_phase7 (u7 v5 v6 v7 : ZMod 2) :
    let s : Fin (2 ^ 4) → ℝ := vec16 6 0 0 0 6 0 (-9) 0 4 (-10) 50 (-20) 4 50 3 50
    let vInit : Fin 10 → ZMod 2 := fun k ↦ phase7Path u7 v5 v6 v7 k.castSucc
    arikanLLR 4 10 vInit s =
      arikanMinSumQ
        (arikanCheckNodeP
          (arikanMinSumQ
            (arikanCheckNodeP 6 4 (u7 + (v5 + (v6 + v7))))
            (arikanCheckNodeP 6 4 (v5 + (v6 + v7))))
          (arikanMinSumQ
            (arikanCheckNodeP 0 50 (u7 + (v6 + v7)))
            (arikanCheckNodeP (-9) 3 (v6 + v7)))
          v6)
        (arikanCheckNodeP
          (arikanMinSumQ
            (arikanCheckNodeP 0 (-10) (u7 + (v5 + v7)))
            (arikanCheckNodeP 0 50 (v5 + v7)))
          (arikanMinSumQ
            (arikanCheckNodeP 0 (-20) (u7 + v7))
            (arikanCheckNodeP 0 50 v7))
          v6) := by
  intro s vInit
  rw [arikanLLR_succ_even 3 5 vInit s,
    arikanLLR_succ_odd 2 2 _ (evenHalf s), arikanLLR_succ_odd 2 2 _ (oddHalf s),
    arikanLLR_succ_even 1 1 _ (evenHalf (evenHalf s)),
    arikanLLR_succ_even 1 1 _ (oddHalf (evenHalf s)),
    arikanLLR_succ_even 1 1 _ (evenHalf (oddHalf s)),
    arikanLLR_succ_even 1 1 _ (oddHalf (oddHalf s)),
    arikanLLR_succ_odd 0 0 _ (evenHalf (evenHalf (evenHalf s))),
    arikanLLR_succ_odd 0 0 _ (oddHalf (evenHalf (evenHalf s))),
    arikanLLR_succ_odd 0 0 _ (evenHalf (oddHalf (evenHalf s))),
    arikanLLR_succ_odd 0 0 _ (oddHalf (oddHalf (evenHalf s))),
    arikanLLR_succ_odd 0 0 _ (evenHalf (evenHalf (oddHalf s))),
    arikanLLR_succ_odd 0 0 _ (oddHalf (evenHalf (oddHalf s))),
    arikanLLR_succ_odd 0 0 _ (evenHalf (oddHalf (oddHalf s))),
    arikanLLR_succ_odd 0 0 _ (oddHalf (oddHalf (oddHalf s)))]
  simp only [arikanLLR_zero, evenHalf_apply, oddHalf_apply, s, vec16, vInit, phase7Path, vec11,
    Fin.val_castSucc, zero_add, add_zero]

private lemma penalty_phase7_decide (u7 v5 v6 v7 : ZMod 2) :
    let s : Fin (2 ^ 4) → ℝ := vec16 6 0 0 0 6 0 (-9) 0 4 (-10) 50 (-20) 4 50 3 50
    let v := phase7Path u7 v5 v6 v7
    let vInit : Fin 10 → ZMod 2 := fun k ↦ v k.castSucc
    (scPathPenalty (arikanLLR 4 10 vInit s) (v 10) ≠ 0) ↔
      (u7 = 0 ∧ ((v5 = 0 ∧ v6 = 0) ∨ (v5 = 0 ∧ v6 = 1 ∧ v7 = 1) ∨
        (v5 = 1 ∧ v6 = 0 ∧ v7 = 0) ∨ (v5 = 1 ∧ v6 = 1 ∧ v7 = 0))) ∨
      (u7 = 1 ∧ ((v5 = 0 ∧ v6 = 0 ∧ v7 = 1) ∨ (v5 = 0 ∧ v6 = 1 ∧ v7 = 1) ∨
        (v5 = 1 ∧ v6 = 0 ∧ v7 = 0) ∨ (v5 = 1 ∧ v6 = 1 ∧ v7 = 0))) := by
  dsimp only
  rw [llr4_10_phase7 u7 v5 v6 v7, show phase7Path u7 v5 v6 v7 10 = v5 + v6 from rfl]
  rcases zmod2_cases u7 with rfl | rfl <;>
  rcases zmod2_cases v5 with rfl | rfl <;>
  rcases zmod2_cases v6 with rfl | rfl <;>
  rcases zmod2_cases v7 with rfl | rfl <;>
  (simp only [CharTwo.add_self_eq_zero, zero_add, add_zero, arikanCheckNodeP_zero,
      arikanCheckNodeP_one, penalty_zero_eq, penalty_one_eq, arikanMinSumQ_eq_max_sub];
    first
      | (refine iff_of_true (by norm_num) (by decide))
      | (refine iff_of_false (by norm_num) (by decide)))

/-- Counterexample to the claim that at most $2^{|\mathcal{D}_\phi|}$ paths in $\mathcal{Z}_\phi$
have nonzero final penalty $\tau(S_t^{(h_\phi)}(v_0^{h_\phi - 1}, y_0^{l - 1}), v_{h_\phi})$:
for `kernel16Prime` at phase $\phi = 7$, $h_7 = 10$ and $|\mathcal{D}_7| = 3$
($2^{|\mathcal{D}_7|} = 8$), yet for the explicit channel LLR vector
`s = (6, 0, 0, 0, 6, 0, -9, 0, 4, -10, 50, -20, 4, 50, 3, 50)`, $9$ out of the $16$ paths in
$\mathcal{Z}_7(0^7)$ have nonzero final penalty. -/
theorem kernel16Prime_phase7_nonzero_tau_counterexample :
    let s : Fin (2 ^ 4) → ℝ :=
      vec16 6 0 0 0 6 0 (-9) 0 4 (-10) 50 (-20) 4 50 3 50
    let uZero : Fin (7 : Fin 16).1 → ZMod 2 := fun _ ↦ 0
    let Z7 := wpPathFinset transMat16Prime 7 uZero
    windowHorizon transMat16Prime 7 = 10 ∧
      (decodingWindow transMat16Prime 7).card = 3 ∧
      Z7.card = 16 ∧
      (Z7.filter fun w ↦
        let v : Fin 11 → ZMod 2 := fun k ↦ w ⟨k.1, by
          have hh : windowHorizon transMat16Prime 7 = 10 :=
            congrArg (·.2.1) (kernel16Prime_table_spec 7)
          rw [hh]
          exact k.2⟩
        let vInit : Fin 10 → ZMod 2 := fun k ↦ v k.castSucc
        scPathPenalty (arikanLLR 4 10 vInit s) (v 10) ≠ 0).card = 9 ∧
      2 ^ (decodingWindow transMat16Prime 7).card <
        (Z7.filter fun w ↦
          let v : Fin 11 → ZMod 2 := fun k ↦ w ⟨k.1, by
            have hh : windowHorizon transMat16Prime 7 = 10 :=
              congrArg (·.2.1) (kernel16Prime_table_spec 7)
            rw [hh]
            exact k.2⟩
          let vInit : Fin 10 → ZMod 2 := fun k ↦ v k.castSucc
          scPathPenalty (arikanLLR 4 10 vInit s) (v 10) ≠ 0).card := by
  intro s uZero Z7
  have htab7 := kernel16Prime_table_spec 7
  have hh7 : windowHorizon transMat16Prime 7 = 10 := congrArg (·.2.1) htab7
  have hh7_succ : windowHorizon transMat16Prime 7 + 1 = 11 := congrArg (· + 1) hh7
  have hd7 : decodingWindow transMat16Prime 7 = {5, 6, 7} := congrArg (·.2.2) htab7
  have hd7_card : (decodingWindow transMat16Prime 7).card = 3 := by rw [hd7]; decide
  let lift : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 →
      Fin (windowHorizon transMat16Prime 7 + 1) → ZMod 2 :=
    fun p k ↦ phase7Path p.1 p.2.1 p.2.2.1 p.2.2.2 ⟨k.1, Nat.lt_of_lt_of_eq k.2 hh7_succ⟩
  have hlift_inj : Function.Injective lift := by
    intro p q hpq
    refine phase7Path_inj (funext fun k ↦ ?_)
    have hk := congrFun hpq ⟨k.1, Nat.lt_of_lt_of_eq k.2 hh7_succ.symm⟩
    simpa [lift] using hk
  have hmem_Z7 : ∀ w : Fin (windowHorizon transMat16Prime 7 + 1) → ZMod 2,
      w ∈ Z7 ↔ ∃ p, lift p = w := by
    intro w
    let v : Fin 11 → ZMod 2 := fun k ↦ w ⟨k.1, Nat.lt_of_lt_of_eq k.2 hh7_succ.symm⟩
    have hsum_eq : ∀ ψ : Fin 16,
        (∑ r : Fin (windowHorizon transMat16Prime 7 + 1),
          w r * transMat16Prime ⟨r.1, Nat.lt_of_lt_of_le r.2
            (windowHorizon_lt (by decide) _ 7)⟩ ψ) =
        ∑ r : Fin 11, v r * transMat16Prime ⟨r.1, by omega⟩ ψ := by
      intro ψ
      refine Finset.sum_bij (fun r _ ↦ ⟨r.1, Nat.lt_of_lt_of_eq r.2 hh7_succ⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun r _ ↦ ⟨⟨r.1, Nat.lt_of_lt_of_eq r.2 hh7_succ.symm⟩, Finset.mem_univ _, rfl⟩)
        (fun r _ ↦ rfl)
    rw [mem_wpPathFinset_iff]
    constructor
    · intro hw
      refine ⟨(v 3, v 5, v 6, v 7), funext fun k ↦ ?_⟩
      have h0 := hw 0 (by decide); rw [hsum_eq 0] at h0
      have h1 := hw 1 (by decide); rw [hsum_eq 1] at h1
      have h2 := hw 2 (by decide); rw [hsum_eq 2] at h2
      have h3 := hw 3 (by decide); rw [hsum_eq 3] at h3
      have h4 := hw 4 (by decide); rw [hsum_eq 4] at h4
      have h5 := hw 5 (by decide); rw [hsum_eq 5] at h5
      have h6 := hw 6 (by decide); rw [hsum_eq 6] at h6
      have hv0 : v 0 = 0 := by
        simpa [Fin.sum_univ_succ, transMat16Prime, ind1, Fin.mk.injEq] using h0
      have hv1 : v 1 = 0 := by
        simpa [Fin.sum_univ_succ, transMat16Prime, ind1, Fin.mk.injEq] using h1
      have hv2 : v 2 = 0 := by
        simpa [Fin.sum_univ_succ, transMat16Prime, ind1, Fin.mk.injEq] using h2
      have hv4 : v 4 = 0 := by
        simpa [Fin.sum_univ_succ, transMat16Prime, ind1, Fin.mk.injEq] using h3
      have hv8 : v 8 = 0 := by
        simpa [Fin.sum_univ_succ, transMat16Prime, ind1, Fin.mk.injEq] using h4
      have hv69 : v 6 + v 9 = 0 := by
        simpa [Fin.sum_univ_succ, transMat16Prime, ind1, Fin.mk.injEq, add_assoc] using h5
      have hv5610 : v 5 + (v 6 + v 10) = 0 := by
        simpa [Fin.sum_univ_succ, transMat16Prime, ind1, Fin.mk.injEq, add_assoc] using h6
      have hv9 : v 9 = v 6 := (zmod2_add_eq_zero_iff (v 6) (v 9)).mp hv69
      have hv10 : v 10 = v 5 + v 6 := (zmod2_add3_eq_zero_iff (v 5) (v 6) (v 10)).mp hv5610
      change phase7Path (v 3) (v 5) (v 6) (v 7) ⟨k.1, Nat.lt_of_lt_of_eq k.2 hh7_succ⟩ =
        v ⟨k.1, Nat.lt_of_lt_of_eq k.2 hh7_succ⟩
      generalize hidx : (⟨k.1, Nat.lt_of_lt_of_eq k.2 hh7_succ⟩ : Fin 11) = idx
      fin_cases idx <;> dsimp only <;>
        simp [phase7Path, vec11, hv0, hv1, hv2, hv4, hv8, hv9, hv10]
    · rintro ⟨⟨u7, v5, v6, v7⟩, rfl⟩ ψ hψ
      rw [hsum_eq ψ]
      change (∑ r : Fin 11,
        phase7Path u7 v5 v6 v7 r * transMat16Prime ⟨r.1, by omega⟩ ψ) = uZero ⟨ψ.1, hψ⟩
      have hψ7 : ψ.1 < 7 := hψ
      fin_cases ψ <;> dsimp only at hψ7 ⊢ <;> first
        | omega
        | (fin_cases u7 <;> fin_cases v5 <;> fin_cases v6 <;> fin_cases v7 <;>
            dsimp only <;> decide)
  have hZ7_eq : Z7 = Finset.univ.image lift := by
    ext w
    rw [hmem_Z7 w, Finset.mem_image]
    simp only [Finset.mem_univ, true_and]
  have hZ7_card : Z7.card = 16 := by
    rw [hZ7_eq, Finset.card_image_of_injective Finset.univ hlift_inj]
    decide
  classical
  have hfilt_card :
      (Z7.filter fun w ↦
        let v : Fin 11 → ZMod 2 := fun k ↦ w ⟨k.1, Nat.lt_of_lt_of_eq k.2 hh7_succ.symm⟩
        let vInit : Fin 10 → ZMod 2 := fun k ↦ v k.castSucc
        scPathPenalty (arikanLLR 4 10 vInit s) (v 10) ≠ 0).card = 9 := by
    rw [hZ7_eq, Finset.filter_image, Finset.card_image_of_injective _ hlift_inj]
    have hcond : ∀ p : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2,
        (let v : Fin 11 → ZMod 2 := fun k ↦ lift p ⟨k.1, Nat.lt_of_lt_of_eq k.2 hh7_succ.symm⟩
         let vInit : Fin 10 → ZMod 2 := fun k ↦ v k.castSucc
         scPathPenalty (arikanLLR 4 10 vInit s) (v 10) ≠ 0) ↔
        ((p.1 = 0 ∧ ((p.2.1 = 0 ∧ p.2.2.1 = 0) ∨ (p.2.1 = 0 ∧ p.2.2.1 = 1 ∧ p.2.2.2 = 1) ∨
          (p.2.1 = 1 ∧ p.2.2.1 = 0 ∧ p.2.2.2 = 0) ∨
          (p.2.1 = 1 ∧ p.2.2.1 = 1 ∧ p.2.2.2 = 0))) ∨
        (p.1 = 1 ∧ ((p.2.1 = 0 ∧ p.2.2.1 = 0 ∧ p.2.2.2 = 1) ∨
          (p.2.1 = 0 ∧ p.2.2.1 = 1 ∧ p.2.2.2 = 1) ∨
          (p.2.1 = 1 ∧ p.2.2.1 = 0 ∧ p.2.2.2 = 0) ∨
          (p.2.1 = 1 ∧ p.2.2.1 = 1 ∧ p.2.2.2 = 0)))) :=
      fun ⟨u7, v5, v6, v7⟩ ↦ penalty_phase7_decide u7 v5 v6 v7
    have hfilt_congr :
        (Finset.univ.filter fun p : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 ↦
          let v : Fin 11 → ZMod 2 := fun k ↦ lift p ⟨k.1, Nat.lt_of_lt_of_eq k.2 hh7_succ.symm⟩
          let vInit : Fin 10 → ZMod 2 := fun k ↦ v k.castSucc
          scPathPenalty (arikanLLR 4 10 vInit s) (v 10) ≠ 0) =
        Finset.univ.filter fun p : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 ↦
          (p.1 = 0 ∧ ((p.2.1 = 0 ∧ p.2.2.1 = 0) ∨
            (p.2.1 = 0 ∧ p.2.2.1 = 1 ∧ p.2.2.2 = 1) ∨
            (p.2.1 = 1 ∧ p.2.2.1 = 0 ∧ p.2.2.2 = 0) ∨
            (p.2.1 = 1 ∧ p.2.2.1 = 1 ∧ p.2.2.2 = 0))) ∨
          (p.1 = 1 ∧ ((p.2.1 = 0 ∧ p.2.2.1 = 0 ∧ p.2.2.2 = 1) ∨
            (p.2.1 = 0 ∧ p.2.2.1 = 1 ∧ p.2.2.2 = 1) ∨
            (p.2.1 = 1 ∧ p.2.2.1 = 0 ∧ p.2.2.2 = 0) ∨
            (p.2.1 = 1 ∧ p.2.2.1 = 1 ∧ p.2.2.2 = 0))) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hcond p
    rw [hfilt_congr]
    decide
  refine ⟨hh7, hd7_card, hZ7_card, hfilt_card, ?_⟩
  rw [hd7_card, hfilt_card]
  decide

end ErrataWitnesses

end Papers.arxiv_2010_07884

end
