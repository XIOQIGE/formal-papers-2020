module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoqiang Zhang, Liming Ling, Zhenya Yan,
   Vladimir V. Konotop, "Parity-time-symmetric vector rational rogue wave solutions in any
   n-component nonlinear Schr\"odinger models", arXiv:2012.15538 (v1),
   https://arxiv.org/abs/2012.15538, DOI: https://doi.org/10.1063/5.0048922. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_15538.SpectralAlgebra

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NoncommRing

/-!
# Lax Fundamental Solution, Darboux Transformation, and Asymptotics for $n$-NLS

Formalizes the propagator $\mathbf{A}(x,t)$ algebra and PDEs, the fundamental matrix solution
$\Phi(x,t)$ of the gauge-transformed Zakharov-Shabat Lax pair, the derivation of
`vectorRationalRW` via the single-fold Darboux transformation, linear ODE uniqueness and global
non-vanishing of $(\mathbf{A}\mathbf{c})^\dag(\mathbf{A}\mathbf{c})$, the general Darboux
theorem verifying the $n$-NLS PDE, and the universal asymptotic phase $\mathrm{e}^{-2\mathrm{i}
\theta_j}$ and amplitude $a_j$.

## Main declarations

- `matrixA_add`, `matrixA_mul_neg`, `matrixA_isUnit`, `hasDerivAt_matrixA_x`,
  `hasDerivAt_matrixA_t`: propagator group law, invertibility, and PDEs.
- `laxFundamentalSolution`, `laxFundamentalSolution_isLax`,
  `darbouxTransform_laxFundamentalSolution`: fundamental Lax solution and Eq..
- `linearODE_eq_zero_of_eq_zero`, `isLaxFundamentalSolution_mulVec_ne_zero`,
  `darbouxTransform_isNLSSolution`, `vectorRationalRW_isNLSSolution`: general Darboux theorem.
- `vectorRationalRW_tendsto_cw_phase`, `vectorRationalRW_tendsto_amp`: asymptotic limits.

## Source correspondence & errata

- Source: `v48.tex` (`arXiv:2012.15538v1`), lines 122–172;
  Eqs., and asymptotic limits.
- Errata: none in the results formalized below.
-/

namespace Papers.arxiv_2012_15538

open Complex Matrix Finset

noncomputable section

/-! ### Propagator $\mathbf{A}(x,t)$ Algebra and Differential Equations -/

private lemma vecNormSq_pos_of_ne_zero {m : ℕ} {v : Fin m → ℂ} (hv : v ≠ 0) :
    0 < vecNormSq v := by
  rw [vecNormSq_def]; obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact lt_of_lt_of_le (Complex.normSq_pos.mpr hi)
    (Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (v j)) (Finset.mem_univ i))

private lemma complex_mul_star (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  apply Complex.ext <;> [simp [Complex.normSq_apply]; (simp; ring)]

private def nilpExp {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (k : ℕ) (z : ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  ∑ s ∈ Finset.range (k + 1), (z ^ s / (Nat.factorial s : ℂ)) • M ^ s

private lemma nilpExp_zero {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (k : ℕ) :
    nilpExp M k 0 = 1 := by
  rw [nilpExp, Finset.sum_range_succ']; simp

private lemma commute_nilpExp {m : ℕ} {M N : Matrix (Fin m) (Fin m) ℂ} (hMN : Commute M N)
    (k₁ k₂ : ℕ) (z₁ z₂ : ℂ) : Commute (nilpExp M k₁ z₁) (nilpExp N k₂ z₂) :=
  Commute.sum_left _ _ _ fun _ _ ↦ Commute.sum_right _ _ _ fun _ _ ↦
    (((hMN.pow_left _).pow_right _).smul_left _).smul_right _

private lemma matrix_pow_eq_zero_of_le {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ} {k r : ℕ}
    (hM : M ^ k = 0) (hkr : k ≤ r) : M ^ r = 0 := by
  rw [show r = (r - k) + k by omega, pow_add, hM, mul_zero]

private lemma nilpExp_add {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ} {k : ℕ}
    (hM : M ^ (k + 1) = 0) (z w : ℂ) :
    nilpExp M k (z + w) = nilpExp M k z * nilpExp M k w := by
  dsimp only [nilpExp]; rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]
  let f : ℕ → ℕ → Matrix (Fin m) (Fin m) ℂ := fun s r ↦
    ((z ^ s / (Nat.factorial s : ℂ)) * (w ^ r / (Nat.factorial r : ℂ))) • M ^ (s + r)
  have hsplit : ∀ s ∈ Finset.range (k + 1),
      (∑ r ∈ Finset.range (k + 1), f s r) = ∑ r ∈ Finset.range (k + 1 - s), f s r := fun s hs ↦ by
    rw [Finset.mem_range] at hs
    rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 - s ≤ k + 1))]
    intro r _ hr; rw [Finset.mem_range] at hr
    dsimp only [f]; rw [matrix_pow_eq_zero_of_le hM (show k + 1 ≤ s + r by omega), smul_zero]
  have hbij : (∑ s ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (k + 1 - s), f s r) =
      ∑ t ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (t + 1), f s (t - s) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun ⟨s, r⟩ ↦ ⟨s + r, s⟩) (fun ⟨t, s⟩ ↦ ⟨s, t - s⟩)
      (fun ⟨_, _⟩ h ↦ by simp at h ⊢; omega) (fun ⟨_, _⟩ h ↦ by simp at h ⊢; omega)
      (fun ⟨_, _⟩ _ ↦ by ext <;> simp)
      (fun ⟨_, _⟩ h ↦ by simp at h; ext <;> simp [Nat.add_sub_of_le h.2])
      (fun ⟨_, _⟩ _ ↦ by simp)
  symm; rw [Finset.sum_congr rfl hsplit, hbij]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hterm : ∀ s ∈ Finset.range (t + 1), f s (t - s) =
      ((z ^ s * w ^ (t - s) * (t.choose s : ℂ)) / (Nat.factorial t : ℂ)) • M ^ t := fun s hs ↦ by
    have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    simp only [f, Nat.add_sub_of_le hst]; congr 1
    rw [← show (t.choose s : ℂ) * (Nat.factorial s : ℂ) * (Nat.factorial (t - s) : ℂ) =
      (Nat.factorial t : ℂ) from by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hst]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (t - s)),
      Nat.cast_ne_zero.mpr (Nat.choose_pos hst).ne']
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
  congr 1; simp_rw [div_eq_mul_inv, ← Finset.sum_mul, add_pow]

private lemma hasDerivAt_nilpExp {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ} {k : ℕ}
    (hM : M ^ (k + 1) = 0) (a b : ℂ) (u : ℝ) (i j : Fin m) :
    HasDerivAt (fun ξ : ℝ ↦ nilpExp M k (a * (ξ : ℂ) + b) i j)
      (((a • M) * nilpExp M k (a * (u : ℂ) + b)) i j) u := by
  rw [show (fun ξ : ℝ ↦ nilpExp M k (a * (ξ : ℂ) + b) i j) = fun ξ : ℝ ↦
    ∑ s ∈ Finset.range (k + 1), ((a * (ξ : ℂ) + b) ^ s / (Nat.factorial s : ℂ)) * (M ^ s) i j
    from funext fun ξ ↦ by simp [nilpExp, Matrix.sum_apply]]
  have hlin : HasDerivAt (fun ξ : ℝ ↦ a * (ξ : ℂ) + b) a u := by
    simpa using (((hasDerivAt_id u).ofReal_comp).const_mul a).add_const b
  have hterm : ∀ s ∈ Finset.range (k + 1),
      HasDerivAt (fun ξ : ℝ ↦ ((a * (ξ : ℂ) + b) ^ s / (Nat.factorial s : ℂ)) * (M ^ s) i j)
        (if s = 0 then 0 else
          a * ((a * (u : ℂ) + b) ^ (s - 1) / (Nat.factorial (s - 1) : ℂ)) * (M ^ s) i j) u := by
    intro s _; cases s with
    | zero => simpa using hasDerivAt_const u ((1 : Matrix _ _ ℂ) i j)
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      refine (((hlin.pow (r + 1)).div_const (Nat.factorial (r + 1) : ℂ)).mul_const
        ((M ^ (r + 1)) i j)).congr_deriv ?_
      rw [show (Nat.factorial (r + 1) : ℂ) = ((r : ℂ) + 1) * (Nat.factorial r : ℂ) from by
        exact_mod_cast Nat.factorial_succ r]
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      field_simp [show ((r : ℂ) + 1) ≠ 0 by exact_mod_cast Nat.succ_ne_zero r,
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)]
  have hsum : HasDerivAt (fun ξ : ℝ ↦ ∑ s ∈ Finset.range (k + 1),
        ((a * (ξ : ℂ) + b) ^ s / (Nat.factorial s : ℂ)) * (M ^ s) i j)
      (∑ s ∈ Finset.range (k + 1), if s = 0 then 0 else a *
        ((a * (u : ℂ) + b) ^ (s - 1) / (Nat.factorial (s - 1) : ℂ)) * (M ^ s) i j) u := by
    convert HasDerivAt.sum fun s hs ↦ hterm s hs using 1; ext ξ; simp [Finset.sum_apply]
  refine hsum.congr_deriv ?_
  rw [Finset.sum_range_succ']
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, add_zero]
  rw [← add_zero (∑ r ∈ Finset.range k, _), ← show a * ((a * (u : ℂ) + b) ^ k /
      (Nat.factorial k : ℂ)) * (M ^ (k + 1)) i j = 0 from by rw [hM]; simp,
    ← Finset.sum_range_succ, nilpExp, Matrix.mul_sum, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_succ', Matrix.smul_apply, smul_eq_mul]

private lemma matrixB_sq_pow_eq_zero (n : ℕ) : ((matrixB n) ^ 2) ^ (n / 2 + 1) = 0 := by
  rw [← pow_mul]; exact matrix_pow_eq_zero_of_le (matrixB_pow_succ_eq_zero n) (by omega)

private lemma matrixA_eq_nilpExp_mul (n : ℕ) (x t : ℝ) :
    matrixA n x t = nilpExp (matrixB n) n (Complex.I * (x : ℂ) - (t : ℂ)) *
      nilpExp ((matrixB n) ^ 2) (n / 2) (Complex.I * (t : ℂ) / 2) := by
  rw [matrixA_def, nilpExp, nilpExp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_mul, ← pow_add, div_pow]; congr 1; ring

private lemma matrixA_zero (n : ℕ) : matrixA n 0 0 = 1 := by
  rw [matrixA_eq_nilpExp_mul]; simp [nilpExp_zero]

public section

/-- Multiplicative addition law $\mathbf{A}(x_1 + x_2, t_1 + t_2) =
\mathbf{A}(x_1, t_1) \mathbf{A}(x_2, t_2)$ for the polynomial propagator. -/
theorem matrixA_add (n : ℕ) (x₁ t₁ x₂ t₂ : ℝ) :
    matrixA n (x₁ + x₂) (t₁ + t₂) = matrixA n x₁ t₁ * matrixA n x₂ t₂ := by
  rw [matrixA_eq_nilpExp_mul, matrixA_eq_nilpExp_mul, matrixA_eq_nilpExp_mul,
    show Complex.I * ((x₁ + x₂ : ℝ) : ℂ) - ((t₁ + t₂ : ℝ) : ℂ) =
      (Complex.I * (x₁ : ℂ) - (t₁ : ℂ)) + (Complex.I * (x₂ : ℂ) - (t₂ : ℂ)) by push_cast; ring,
    show Complex.I * ((t₁ + t₂ : ℝ) : ℂ) / 2 =
      Complex.I * (t₁ : ℂ) / 2 + Complex.I * (t₂ : ℂ) / 2 by push_cast; ring,
    nilpExp_add (matrixB_pow_succ_eq_zero n), nilpExp_add (matrixB_sq_pow_eq_zero n)]
  have hcomm : Commute (nilpExp (matrixB n) n (Complex.I * (x₂ : ℂ) - (t₂ : ℂ)))
      (nilpExp ((matrixB n) ^ 2) (n / 2) (Complex.I * (t₁ : ℂ) / 2)) :=
    commute_nilpExp (Commute.pow_right rfl 2) n (n / 2) _ _
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (nilpExp (matrixB n) n (Complex.I * (x₂ : ℂ) - (t₂ : ℂ))),
    hcomm.eq, Matrix.mul_assoc]

/-- Inverse relation $\mathbf{A}(x,t)\mathbf{A}(-x,-t) = \mathbb{I}_{n+1}$. -/
theorem matrixA_mul_neg (n : ℕ) (x t : ℝ) : matrixA n x t * matrixA n (-x) (-t) = 1 := by
  rw [← matrixA_add, add_neg_cancel, add_neg_cancel, matrixA_zero]

/-- Invertibility of the polynomial propagator $\mathbf{A}(x,t)$ for all $(x,t) \in
\mathbb{R}^2$. -/
theorem matrixA_isUnit (n : ℕ) (x t : ℝ) : IsUnit (matrixA n x t) :=
  ⟨⟨matrixA n x t, matrixA n (-x) (-t), matrixA_mul_neg n x t,
    by simpa using matrixA_mul_neg n (-x) (-t)⟩, rfl⟩

/-- Non-vanishing of $\mathbf{A}(x,t)\mathbf{c}$ for every nonzero vector $\mathbf{c} \neq
\mathbf{0}$. -/
theorem matrixA_mulVec_ne_zero {n : ℕ} {c : Fin (n + 1) → ℂ} (hc : c ≠ 0) (x t : ℝ) :
    (matrixA n x t).mulVec c ≠ 0 := by
  intro hzero; apply hc
  rw [← Matrix.one_mulVec c,
    ← show matrixA n (-x) (-t) * matrixA n x t = 1 by simpa using matrixA_mul_neg n (-x) (-t),
    ← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero]

/-- Strict positivity $(\mathbf{A}(x,t)\mathbf{c})^\dag(\mathbf{A}(x,t)\mathbf{c}) > 0$
for every nonzero parameter vector $\mathbf{c} \neq \mathbf{0}$. -/
theorem vecNormSq_matrixA_mulVec_pos {n : ℕ} {c : Fin (n + 1) → ℂ} (hc : c ≠ 0) (x t : ℝ) :
    0 < vecNormSq ((matrixA n x t).mulVec c) :=
  vecNormSq_pos_of_ne_zero (matrixA_mulVec_ne_zero hc x t)

/-- Spatial partial derivative $\partial_x \mathbf{A}(x,t) = \mathrm{i}\mathbf{B}\mathbf{A}(x,t)$
for the polynomial propagator. -/
theorem hasDerivAt_matrixA_x (n : ℕ) (i j : Fin (n + 1)) (x t : ℝ) :
    HasDerivAt (fun ξ ↦ matrixA n ξ t i j) ((Complex.I • matrixB n * matrixA n x t) i j) x := by
  let R := nilpExp ((matrixB n) ^ 2) (n / 2) (Complex.I * (t : ℂ) / 2)
  rw [show (fun ξ : ℝ ↦ matrixA n ξ t i j) = fun ξ : ℝ ↦ ∑ r : Fin (n + 1),
      nilpExp (matrixB n) n (Complex.I * (ξ : ℂ) + (-(t : ℂ))) i r * R r j from funext fun ξ ↦ by
    rw [matrixA_eq_nilpExp_mul, Matrix.mul_apply]; simp [R, sub_eq_add_neg]]
  have h0 : HasDerivAt (fun ξ : ℝ ↦ ∑ r : Fin (n + 1),
        nilpExp (matrixB n) n (Complex.I * (ξ : ℂ) + (-(t : ℂ))) i r * R r j)
      (∑ r : Fin (n + 1), ((Complex.I • matrixB n * nilpExp (matrixB n) n
        (Complex.I * (x : ℂ) + (-(t : ℂ)))) i r) * R r j) x := by
    convert HasDerivAt.sum fun r (_ : r ∈ Finset.univ) ↦
      (hasDerivAt_nilpExp (matrixB_pow_succ_eq_zero n) Complex.I (-(t : ℂ)) x i r).mul_const
        (R r j) using 1
    ext ξ; simp [Finset.sum_apply]
  refine h0.congr_deriv ?_
  rw [← Matrix.mul_apply, Matrix.mul_assoc, ← sub_eq_add_neg (Complex.I * (x : ℂ)) (t : ℂ),
    ← matrixA_eq_nilpExp_mul]

/-- Temporal partial derivative $\partial_t \mathbf{A}(x,t) = (-\mathbf{B} +
\frac{\mathrm{i}}{2}\mathbf{B}^2)\mathbf{A}(x,t)$ for the polynomial propagator. -/
theorem hasDerivAt_matrixA_t (n : ℕ) (i j : Fin (n + 1)) (x t : ℝ) :
    HasDerivAt (fun τ ↦ matrixA n x τ i j)
      (((-matrixB n + (1 / 2 : ℂ) • Complex.I • (matrixB n * matrixB n)) *
        matrixA n x t) i j) t := by
  let L (τ : ℝ) := nilpExp (matrixB n) n ((-1 : ℂ) * (τ : ℂ) + Complex.I * (x : ℂ))
  let R (τ : ℝ) := nilpExp ((matrixB n) ^ 2) (n / 2) ((Complex.I / 2) * (τ : ℂ) + 0)
  rw [show (fun τ ↦ matrixA n x τ i j) = fun τ ↦ ∑ r : Fin (n + 1), L τ i r * R τ r j from
    funext fun τ ↦ by
      rw [matrixA_eq_nilpExp_mul, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun r _ ↦ by simp only [L, R, add_zero, neg_one_mul]; ring_nf]
  have h0 : HasDerivAt (fun τ : ℝ ↦ ∑ r : Fin (n + 1), L τ i r * R τ r j)
      (∑ r : Fin (n + 1), (((-1 : ℂ) • matrixB n * L t) i r * R t r j +
        L t i r * ((Complex.I / 2) • (matrixB n) ^ 2 * R t) r j)) t := by
    convert HasDerivAt.sum fun r (_ : r ∈ Finset.univ) ↦
      (hasDerivAt_nilpExp (matrixB_pow_succ_eq_zero n) (-1 : ℂ) (Complex.I * (x : ℂ)) t i r).mul
        (hasDerivAt_nilpExp (matrixB_sq_pow_eq_zero n) (Complex.I / 2) 0 t r j) using 1
    ext τ; simp [Finset.sum_apply, L, R]
  refine h0.congr_deriv ?_
  have hcomm : Commute (L t) ((Complex.I / 2) • (matrixB n) ^ 2) :=
    (Commute.sum_left _ _ _ fun _ _ ↦
      (Commute.pow_right (Commute.pow_left rfl _) 2).smul_left _).smul_right _
  rw [Finset.sum_add_distrib, ← Matrix.mul_apply, ← Matrix.mul_apply, ← Matrix.add_apply,
    Matrix.mul_assoc ((-1 : ℂ) • matrixB n), ← Matrix.mul_assoc (L t), hcomm.eq,
    Matrix.mul_assoc ((Complex.I / 2) • (matrixB n) ^ 2), show L t * R t = matrixA n x t from by
      rw [matrixA_eq_nilpExp_mul]; simp only [L, R, add_zero, neg_one_mul]; ring_nf,
    ← Matrix.add_mul, neg_one_smul, ← sq, smul_smul,
    show (1 / 2 : ℂ) * Complex.I = Complex.I / 2 by ring]

end

/-! ### Fundamental Lax Solution and Darboux Derivation -/

public section

/-- Fundamental matrix solution $\Phi(x,t)$ of the gauge-transformed Zakharov-Shabat Lax pair
at the maximal-multiplicity parameters with $\Phi(0,0) = \mathbb{I}_{n+1}$. -/
def laxFundamentalSolution (n : ℕ) (x t : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Complex.exp (Complex.I * (Complex.I - spectralParam n) * (x : ℂ) +
    Complex.I * (-(1 / 2 : ℂ) - ∑ m : Fin n, ((ampParam n m : ℂ) ^ 2) -
      (spectralParam n) ^ 2) * (t : ℂ)) • matrixA n x t

/-- Definitional unfolding of `laxFundamentalSolution`. -/
lemma laxFundamentalSolution_def (n : ℕ) (x t : ℝ) :
    laxFundamentalSolution n x t =
      Complex.exp (Complex.I * (Complex.I - spectralParam n) * (x : ℂ) +
        Complex.I * (-(1 / 2 : ℂ) - ∑ m : Fin n, ((ampParam n m : ℂ) ^ 2) -
          (spectralParam n) ^ 2) * (t : ℂ)) • matrixA n x t := by
  unfold laxFundamentalSolution; rfl

/-- Initial value $\Phi(0,0) = \mathbb{I}_{n+1}$ of `laxFundamentalSolution`. -/
@[simp]
lemma laxFundamentalSolution_zero (n : ℕ) : laxFundamentalSolution n 0 0 = 1 := by
  rw [laxFundamentalSolution_def]; simp [matrixA_zero]

/-- Entrywise evaluation of `laxFundamentalSolution`. -/
@[simp]
lemma laxFundamentalSolution_apply (n : ℕ) (x t : ℝ) (i j : Fin (n + 1)) :
    laxFundamentalSolution n x t i j =
      Complex.exp (Complex.I * (Complex.I - spectralParam n) * (x : ℂ) +
        Complex.I * (-(1 / 2 : ℂ) - ∑ m : Fin n, ((ampParam n m : ℂ) ^ 2) -
          (spectralParam n) ^ 2) * (t : ℂ)) * matrixA n x t i j := by
  unfold laxFundamentalSolution; rfl

/-- Verification that `laxFundamentalSolution n` solves the gauge-transformed Zakharov-Shabat
Lax pair at the maximal-multiplicity parameters $(a_j, k_j, \lambda_0)$. -/
theorem laxFundamentalSolution_isLax (n : ℕ) :
    isLaxFundamentalSolution (ampParam n) (waveNumParam n) (spectralParam n)
      (laxFundamentalSolution n) := by
  rw [isLaxFundamentalSolution_def]
  let μ : ℂ := Complex.I * (Complex.I - spectralParam n)
  let ν : ℂ := Complex.I * (-(1 / 2 : ℂ) - ∑ m : Fin n, ((ampParam n m : ℂ) ^ 2) -
    (spectralParam n) ^ 2)
  let e : ℝ → ℝ → ℂ := fun x t ↦ Complex.exp (μ * (x : ℂ) + ν * (t : ℂ))
  have hH : laxH (ampParam n) (waveNumParam n) (spectralParam n) =
      (Complex.I - spectralParam n) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) +
        matrixB n := eq_add_of_sub_eq' (laxH_sub_eq_matrixB n)
  have hT : laxTimeMatrix (ampParam n) (waveNumParam n) (spectralParam n) =
      ν • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) +
        (-matrixB n + (1 / 2 : ℂ) • Complex.I • (matrixB n * matrixB n)) := by
    rw [laxTimeMatrix_def, hH]; let α : ℂ := Complex.I - spectralParam n
    rw [show (α • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) + matrixB n) *
        (α • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) + matrixB n) =
        (α ^ 2) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) +
          (2 * α) • matrixB n + matrixB n * matrixB n from by
      ext i j; simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm,
        Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]; dsimp only [ν, α]; push_cast
    linear_combination ((1 / 2 : ℂ) * Complex.I *
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i j + matrixB n i j) * Complex.I_mul_I
  refine ⟨laxFundamentalSolution_zero n, fun i j x t ↦ ?_, fun i j x t ↦ ?_⟩
  · rw [show (fun ξ ↦ laxFundamentalSolution n ξ t i j) = fun ξ ↦ e ξ t * matrixA n ξ t i j from
      funext fun ξ ↦ by simp [laxFundamentalSolution_apply, e, μ, ν]]
    refine ((((Complex.hasDerivAt_exp _).comp x (by
        simpa using (((hasDerivAt_id x).ofReal_comp).const_mul μ).add_const (ν * (t : ℂ)))).mul
      (hasDerivAt_matrixA_x n i j x t))).congr_deriv ?_
    rw [laxFundamentalSolution_def, hH]
    simp only [Function.comp_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, smul_add,
      smul_smul, Matrix.add_mul, smul_mul_assoc, mul_smul_comm, Matrix.one_mul]
    dsimp only [μ, e, ν]; ring
  · rw [show (fun τ ↦ laxFundamentalSolution n x τ i j) = fun τ ↦ e x τ * matrixA n x τ i j from
      funext fun τ ↦ by simp [laxFundamentalSolution_apply, e, μ, ν]]
    refine ((((Complex.hasDerivAt_exp _).comp t (by
        simpa using (((hasDerivAt_id t).ofReal_comp).const_mul ν).const_add (μ * (x : ℂ)))).mul
      (hasDerivAt_matrixA_t n i j x t))).congr_deriv ?_
    rw [laxFundamentalSolution_def, hT]
    simp only [Function.comp_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.add_mul, smul_mul_assoc, mul_smul_comm, Matrix.one_mul]
    dsimp only [μ, ν, e]; ring

/-- The Darboux transformation generated by `laxFundamentalSolution n` coincides identically
with `vectorRationalRW n c`. -/
theorem darbouxTransform_laxFundamentalSolution (n : ℕ) (c : Fin (n + 1) → ℂ) (j : Fin n)
    (x t : ℝ) :
    darbouxTransform (ampParam n) (waveNumParam n) (spectralParam n)
      (laxFundamentalSolution n) c j x t = vectorRationalRW n c j x t := by
  rw [darbouxTransform_def, vectorRationalRW_def, bgBackground_def]; dsimp only
  set κ : ℂ := Complex.exp (Complex.I * (Complex.I - spectralParam n) * (x : ℂ) +
    Complex.I * (-(1 / 2 : ℂ) - ∑ m : Fin n, ((ampParam n m : ℂ) ^ 2) -
      (spectralParam n) ^ 2) * (t : ℂ))
  let ac := (matrixA n x t).mulVec c; let G := gaugeMatrix (ampParam n) (waveNumParam n) x t
  let psi := (G * laxFundamentalSolution n x t).mulVec c
  let ph : Fin n → ℂ := fun m ↦ Complex.exp (Complex.I *
    (cwPhase (waveNumParam n m) (cwFrequency (ampParam n) (waveNumParam n) m) x t : ℂ))
  have hpsi : psi = κ • G.mulVec ac := by
    dsimp only [psi, ac]; rw [laxFundamentalSolution_def, Matrix.mul_smul, smul_mulVec,
      Matrix.mulVec_mulVec]
  have hg0 : psi 0 = κ * ac 0 := by
    rw [hpsi, Pi.smul_apply, smul_eq_mul]; simp [G, gaugeMatrix_def, Matrix.mulVec_diagonal]
  have hg_succ : ∀ m : Fin n, psi m.succ = κ * ph m * ac m.succ := fun m ↦ by
    rw [hpsi, Pi.smul_apply, smul_eq_mul]; simp [G, gaugeMatrix_def, Matrix.mulVec_diagonal, ph,
      mul_assoc]
  have hnorm : vecNormSq psi = Complex.normSq κ * vecNormSq ac := by
    rw [vecNormSq_def, vecNormSq_def, Fin.sum_univ_succ, Fin.sum_univ_succ, hg0, map_mul,
      mul_add, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hg_succ m, map_mul, map_mul, show Complex.normSq (ph m) = 1 from by
      dsimp only [ph]
      rw [mul_comm, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow], mul_one]
  have hκ_norm : (Complex.normSq κ : ℂ) = κ * star κ := (complex_mul_star κ).symm
  have hrat : psi j.succ * star (psi 0) / ((vecNormSq psi : ℝ) : ℂ) =
      ph j * (ac j.succ * star (ac 0)) / ((vecNormSq ac : ℝ) : ℂ) := by
    rw [hg_succ j, hg0, star_mul', hnorm, Complex.ofReal_mul, hκ_norm,
      show (κ * ph j * ac j.succ) * (star κ * star (ac 0)) =
        (κ * star κ) * (ph j * (ac j.succ * star (ac 0))) by ring,
      mul_div_mul_left _ _ (hκ_norm ▸ Complex.ofReal_ne_zero.mpr
        (Complex.normSq_pos.mpr (Complex.exp_ne_zero _)).ne')]
  have him : ((spectralParam n).im : ℂ) = ((n : ℂ) + 1) / 2 := by
    rw [spectralParam_def, show Complex.I * ((n : ℂ) + 1) / 2 =
      Complex.ofReal (((n : ℝ) + 1) / 2) * Complex.I by push_cast; ring, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; push_cast; ring
  rw [mul_div_assoc, hrat, him, cwBackground_def]
  field_simp [Complex.ofReal_ne_zero.mpr (ampParam_pos n j).ne']; ring

end

/-! ### Linear ODE Uniqueness and General Darboux Theorem -/

private lemma hasDerivAt_complex_normSq {z : ℝ → ℂ} {z' : ℂ} {t : ℝ} (hz : HasDerivAt z z' t) :
    HasDerivAt (fun τ ↦ Complex.normSq (z τ)) (2 * (star (z t) * z').re) t := by
  rw [show (fun τ ↦ Complex.normSq (z τ)) = fun τ ↦ (z τ).re * (z τ).re + (z τ).im * (z τ).im
    from funext fun τ ↦ by simp [Complex.normSq_apply]]
  have hre := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt t hz
  have him := (Complex.imCLM.hasFDerivAt).comp_hasDerivAt t hz
  refine ((hre.mul hre).add (him.mul him)).congr_deriv ?_
  simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

private lemma hasDerivAt_mulVec_const {m : ℕ} {M : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {M' : Matrix (Fin m) (Fin m) ℂ} (c : Fin m → ℂ) {u : ℝ}
    (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) u) :
    ∀ i, HasDerivAt (fun s ↦ (M s).mulVec c i) (M'.mulVec c i) u := fun i ↦ by
  have h0 : HasDerivAt (fun s ↦ ∑ j : Fin m, M s i j * c j) (∑ j : Fin m, M' i j * c j) u := by
    convert HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ (hM i j).mul_const (c j) using 1
    ext s; simp [Finset.sum_apply]
  simpa only [Matrix.mulVec, dotProduct] using h0

public section

/-- Uniqueness for linear constant-coefficient matrix ODEs $\mathbf{v}'(t) =
\mathbf{M}\mathbf{v}(t)$ on $\mathbb{R}$ without matrix norms: if $\mathbf{v}(t_0) = \mathbf{0}$
then $\mathbf{v}(t) = \mathbf{0}$ for all $t \in \mathbb{R}$. -/
theorem linearODE_eq_zero_of_eq_zero {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    {v : ℝ → (Fin m → ℂ)}
    (hv : ∀ t i, HasDerivAt (fun τ ↦ v τ i) ((M.mulVec (v t)) i) t)
    {t₀ : ℝ} (ht₀ : v t₀ = 0) : ∀ t, v t = 0 := by
  let f : ℝ → ℝ := fun t ↦ vecNormSq (v t)
  let C : ℝ := 2 * ∑ i : Fin m, ∑ j : Fin m, ‖M i j‖
  have hf0 : ∀ t, 0 ≤ f t := fun t ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hft0 : f t₀ = 0 := by simp [f, ht₀, vecNormSq_def]
  have hfderiv (t : ℝ) : HasDerivAt f
      (∑ i : Fin m, 2 * (star (v t i) * (M.mulVec (v t) i)).re) t := by
    convert HasDerivAt.sum fun i _ ↦ hasDerivAt_complex_normSq (hv t i) using 1
    ext τ; simp [f, vecNormSq_def, Finset.sum_apply]
  have hbound : ∀ t, |∑ i : Fin m, 2 * (star (v t i) * (M.mulVec (v t) i)).re| ≤ C * f t := by
    intro t
    have h1 : |∑ i : Fin m, 2 * (star (v t i) * (M.mulVec (v t) i)).re| ≤ ∑ i : Fin m,
        ∑ j : Fin m, ‖M i j‖ * (Complex.normSq (v t i) + Complex.normSq (v t j)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), Matrix.mulVec, dotProduct,
        Finset.mul_sum, Complex.re_sum]
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have hle := Complex.abs_re_le_norm (star (v t i) * (M i j * v t j))
      rw [norm_mul, norm_mul, norm_star] at hle
      have hsq := two_mul_le_add_sq ‖v t i‖ ‖v t j‖
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at hsq
      nlinarith [norm_nonneg (M i j)]
    have hsplit : (∑ i : Fin m, ∑ j : Fin m,
        ‖M i j‖ * (Complex.normSq (v t i) + Complex.normSq (v t j))) =
        (∑ i : Fin m, (∑ j : Fin m, ‖M i j‖) * Complex.normSq (v t i)) +
        (∑ j : Fin m, (∑ i : Fin m, ‖M i j‖) * Complex.normSq (v t j)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul]
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul]
    have ha : (∑ i : Fin m, (∑ j : Fin m, ‖M i j‖) * Complex.normSq (v t i)) ≤ (C / 2) * f t := by
      dsimp only [f]; rw [vecNormSq_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
      linarith [Finset.single_le_sum (f := fun a : Fin m ↦ ∑ j : Fin m, ‖M a j‖)
        (fun a _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg (M a j)) (Finset.mem_univ i)]
    have hb : (∑ j : Fin m, (∑ i : Fin m, ‖M i j‖) * Complex.normSq (v t j)) ≤ (C / 2) * f t := by
      dsimp only [f]; rw [vecNormSq_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
      linarith [Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦
        Finset.single_le_sum (fun b _ ↦ norm_nonneg (M i b)) (Finset.mem_univ j)]
    linarith
  have hexp (c τ : ℝ) : HasDerivAt (fun s ↦ Real.exp (c * s) * f s) (Real.exp (c * τ) *
      ((∑ i : Fin m, 2 * (star (v τ i) * (M.mulVec (v τ) i)).re) + c * f τ)) τ :=
    (((Real.hasDerivAt_exp (c * τ)).comp τ (by simpa using (hasDerivAt_id τ).const_mul c)).mul
      (hfderiv τ)).congr_deriv (by simp only [Function.comp_apply]; ring)
  have hf_zero : ∀ t, f t = 0 := fun t ↦ by
    have hzero {c : ℝ} (hle : Real.exp (c * t) * f t ≤ Real.exp (c * t₀) * f t₀) : f t = 0 :=
      (mul_eq_zero.mp (le_antisymm (hle.trans_eq (by simp [hft0]))
        (mul_nonneg (Real.exp_pos _).le (hf0 t)))).resolve_left (Real.exp_ne_zero _)
    rcases le_total t₀ t with hle | hle
    · exact hzero ((antitone_of_deriv_nonpos (fun τ ↦ (hexp (-C) τ).differentiableAt) fun τ ↦ by
        rw [(hexp (-C) τ).deriv]; refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
        linarith [le_abs_self (∑ i : Fin m, 2 * (star (v τ i) * (M.mulVec (v τ) i)).re),
          hbound τ]) hle)
    · exact hzero ((monotone_of_deriv_nonneg (fun τ ↦ (hexp C τ).differentiableAt) fun τ ↦ by
        rw [(hexp C τ).deriv]; refine mul_nonneg (Real.exp_pos _).le ?_
        linarith [neg_abs_le (∑ i : Fin m, 2 * (star (v τ i) * (M.mulVec (v τ) i)).re),
          hbound τ]) hle)
  intro t; ext i; exact Complex.normSq_eq_zero.mp (le_antisymm (by
    rw [← hf_zero t]; dsimp only [f]; rw [vecNormSq_def]
    exact Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (v t j)) (Finset.mem_univ i))
    (Complex.normSq_nonneg _))

/-- Every nonzero constant vector $\mathbf{c} \neq \mathbf{0}$ yields a globally non-vanishing
Lax solution $\Phi(x,t)\mathbf{c} \neq \mathbf{0}$. -/
theorem isLaxFundamentalSolution_mulVec_ne_zero {n : ℕ} {a k : Fin n → ℝ} {lam0 : ℂ}
    {Phi : ℝ → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hPhi : isLaxFundamentalSolution a k lam0 Phi) {c : Fin (n + 1) → ℂ} (hc : c ≠ 0)
    (x t : ℝ) : (Phi x t).mulVec c ≠ 0 := by
  rw [isLaxFundamentalSolution_def] at hPhi; rcases hPhi with ⟨h00, hdx, hdt⟩; intro hzero
  have hx0 : (Phi 0 t).mulVec c = 0 := linearODE_eq_zero_of_eq_zero (Complex.I • laxH a k lam0)
    (v := fun ξ ↦ (Phi ξ t).mulVec c) (fun ξ i ↦ by
      simpa [Matrix.mulVec_mulVec] using hasDerivAt_mulVec_const c (fun r j ↦ hdx r j ξ t) i)
    (t₀ := x) hzero 0
  have h00_zero : (Phi 0 0).mulVec c = 0 := linearODE_eq_zero_of_eq_zero (laxTimeMatrix a k lam0)
    (v := fun τ ↦ (Phi 0 τ).mulVec c) (fun τ i ↦ by
      simpa [Matrix.mulVec_mulVec] using hasDerivAt_mulVec_const c (fun r j ↦ hdt r j 0 τ) i)
    (t₀ := t) hx0 0
  rw [h00, Matrix.one_mulVec] at h00_zero; exact hc h00_zero

/-- Global strict positivity of $(\mathbf{G}(x,t)\Phi(x,t)\mathbf{c})^\dag
(\mathbf{G}(x,t)\Phi(x,t)\mathbf{c})$ for every Lax fundamental solution and $\mathbf{c} \neq
\mathbf{0}$. -/
theorem vecNormSq_gauge_laxFundamental_pos {n : ℕ} {a k : Fin n → ℝ} {lam0 : ℂ}
    {Phi : ℝ → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hPhi : isLaxFundamentalSolution a k lam0 Phi) {c : Fin (n + 1) → ℂ} (hc : c ≠ 0)
    (x t : ℝ) : 0 < vecNormSq ((gaugeMatrix a k x t * Phi x t).mulVec c) := by
  refine vecNormSq_pos_of_ne_zero fun hzero ↦
    isLaxFundamentalSolution_mulVec_ne_zero hPhi hc x t (funext fun i ↦ ?_)
  have hi := congr_fun hzero i; rw [← Matrix.mulVec_mulVec] at hi
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · simpa [gaugeMatrix_def, Matrix.mulVec_diagonal] using hi
  · simp only [gaugeMatrix_def, Matrix.mulVec_diagonal, Fin.cases_succ, Pi.zero_apply,
      mul_eq_zero] at hi
    exact hi.resolve_left (Complex.exp_ne_zero _)

end

/-! ### Direct Matrix Darboux Algebra and General Darboux Theorem -/

private def sigma3 (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal (Fin.cases (1 : ℂ) fun _ ↦ -1)

private lemma sigma3_mul_self (n : ℕ) : sigma3 n * sigma3 n = 1 := by
  rw [sigma3, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;> simp

private lemma sigma3_conjTranspose (n : ℕ) : (sigma3 n)ᴴ = sigma3 n := by
  rw [sigma3, Matrix.diagonal_conjTranspose]; congr 1; ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;> simp

private def blockOffDiag {n : ℕ} (v w : Fin n → ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j ↦ Fin.cases (Fin.cases 0 w j) (fun i' ↦ Fin.cases (v i') (fun _ ↦ 0) j) i

@[simp] private lemma blockOffDiag_zero_zero {n : ℕ} (v w : Fin n → ℂ) :
    blockOffDiag v w 0 0 = 0 := rfl
@[simp] private lemma blockOffDiag_zero_succ {n : ℕ} (v w : Fin n → ℂ) (j : Fin n) :
    blockOffDiag v w 0 j.succ = w j := rfl
@[simp] private lemma blockOffDiag_succ_zero {n : ℕ} (v w : Fin n → ℂ) (i : Fin n) :
    blockOffDiag v w i.succ 0 = v i := rfl
@[simp] private lemma blockOffDiag_succ_succ {n : ℕ} (v w : Fin n → ℂ) (i j : Fin n) :
    blockOffDiag v w i.succ j.succ = 0 := rfl

private lemma blockOffDiag_conjTranspose {n : ℕ} (v : Fin n → ℂ) :
    (blockOffDiag v (fun j ↦ star (v j)))ᴴ = blockOffDiag v (fun j ↦ star (v j)) := by
  ext i j; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩ <;> simp [Matrix.conjTranspose_apply]

private lemma sigma3_mul_blockOffDiag {n : ℕ} (v w : Fin n → ℂ) :
    sigma3 n * blockOffDiag v w = -blockOffDiag v w * sigma3 n := by
  ext i j; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩ <;> simp [sigma3, blockOffDiag]

private lemma blockOffDiag_cube {n : ℕ} (v : Fin n → ℂ) :
    blockOffDiag v (fun j ↦ star (v j)) *
      (blockOffDiag v (fun j ↦ star (v j)) * blockOffDiag v (fun j ↦ star (v j))) =
    ((vecNormSq v : ℝ) : ℂ) • blockOffDiag v (fun j ↦ star (v j)) := by
  let B := blockOffDiag v (fun j ↦ star (v j))
  have hnorm : ∑ m : Fin n, star (v m) * v m = ((vecNormSq v : ℝ) : ℂ) := by
    rw [vecNormSq_def, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_comm, complex_mul_star]
  have hB2_00 : (B * B) 0 0 = ((vecNormSq v : ℝ) : ℂ) := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]; simpa [B] using hnorm
  have hB2_0s (j : Fin n) : (B * B) 0 j.succ = 0 := by
    simp [B, Matrix.mul_apply, Fin.sum_univ_succ]
  have hB2_s0 (i : Fin n) : (B * B) i.succ 0 = 0 := by
    simp [B, Matrix.mul_apply, Fin.sum_univ_succ]
  have hB2_ss (i j : Fin n) : (B * B) i.succ j.succ = v i * star (v j) := by
    simp [B, Matrix.mul_apply, Fin.sum_univ_succ]
  change B * (B * B) = ((vecNormSq v : ℝ) : ℂ) • B
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · simp_rw [hB2_s0]; simp [B]
  · simp_rw [hB2_ss]; simp only [B, blockOffDiag_zero_zero, zero_mul, zero_add,
      blockOffDiag_zero_succ, Matrix.smul_apply, smul_eq_mul]
    simp_rw [← mul_assoc]; rw [← Finset.sum_mul, hnorm, mul_comm]
  · simp_rw [hB2_00, hB2_s0]; simp [B, mul_comm]
  · simp_rw [hB2_0s]; simp [B]

private def rankOneProj {m : ℕ} (v : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦ v i * star (v j) / ((vecNormSq v : ℝ) : ℂ)

private lemma rankOneProj_mul_self {m : ℕ} {v : Fin m → ℂ} (hv : vecNormSq v ≠ 0) :
    rankOneProj v * rankOneProj v = rankOneProj v := by
  ext i j; rw [Matrix.mul_apply]
  have hd : ((vecNormSq v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  have hnorm : ∑ r : Fin m, star (v r) * v r = ((vecNormSq v : ℝ) : ℂ) := by
    rw [vecNormSq_def, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_comm, complex_mul_star]
  calc ∑ r : Fin m, (v i * star (v r) / ((vecNormSq v : ℝ) : ℂ)) *
        (v r * star (v j) / ((vecNormSq v : ℝ) : ℂ))
      = (v i * star (v j) / (((vecNormSq v : ℝ) : ℂ) ^ 2)) * ∑ r : Fin m, star (v r) * v r := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    _ = v i * star (v j) / ((vecNormSq v : ℝ) : ℂ) := by rw [hnorm]; field_simp [hd]

private lemma rankOneProj_mul_mul_self {m : ℕ} (v : Fin m → ℂ) (M : Matrix (Fin m) (Fin m) ℂ) :
    ∃ α : ℂ, rankOneProj v * M * rankOneProj v = α • rankOneProj v := by
  let d : ℂ := ((vecNormSq v : ℝ) : ℂ)
  refine ⟨(∑ a : Fin m, ∑ b : Fin m, star (v a) * M a b * v b) / d, ?_⟩
  ext i j; rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul, rankOneProj, Matrix.of_apply, div_eq_mul_inv]
  rw [Finset.sum_comm]; simp only [Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  change (v i * star (v a) * d⁻¹) * M a b * (v b * star (v j) * d⁻¹) =
    (star (v a) * M a b * v b * d⁻¹) * (v i * star (v j) * d⁻¹); ring

private lemma matrix_hasDerivAt_mul {m : ℕ} {A B : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {A' B' : Matrix (Fin m) (Fin m) ℂ} {u : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) u)
    (hB : ∀ i j, HasDerivAt (fun s ↦ B s i j) (B' i j) u) :
    ∀ i j, HasDerivAt (fun s ↦ (A s * B s) i j) ((A' * B u + A u * B') i j) u := fun i j ↦ by
  rw [show (fun s ↦ (A s * B s) i j) = fun s ↦ ∑ r : Fin m, A s i r * B s r j from
    funext fun s ↦ Matrix.mul_apply]
  have h0 : HasDerivAt (fun s ↦ ∑ r : Fin m, A s i r * B s r j)
      (∑ r : Fin m, (A' i r * B u r j + A u i r * B' r j)) u := by
    convert HasDerivAt.sum fun r (_ : r ∈ Finset.univ) ↦ (hA i r).mul (hB r j) using 1
    ext s; simp [Finset.sum_apply]
  exact h0.congr_deriv
    (by rw [Finset.sum_add_distrib, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply])

private lemma hasDerivAt_star {z : ℝ → ℂ} {z' : ℂ} {u : ℝ} (hz : HasDerivAt z z' u) :
    HasDerivAt (fun s ↦ star (z s)) (star z') u :=
  (Complex.conjCLE.hasFDerivAt).comp_hasDerivAt u hz

private lemma hasDerivAt_rankOneProj {m : ℕ} {v : ℝ → (Fin m → ℂ)} {u : ℝ}
    {A B : Matrix (Fin m) (Fin m) ℂ}
    (hv : ∀ i, HasDerivAt (fun s ↦ v s i) ((A.mulVec (v u)) i) u)
    (hB : Aᴴ = -B) (hne : vecNormSq (v u) ≠ 0) :
    ∀ i j, HasDerivAt (fun s ↦ rankOneProj (v s) i j)
      (((1 - rankOneProj (v u)) * A * rankOneProj (v u) -
        rankOneProj (v u) * B * (1 - rankOneProj (v u))) i j) u := by
  let d : ℝ → ℂ := fun s ↦ ((vecNormSq (v s) : ℝ) : ℂ)
  have hd0 : d u ≠ 0 := Complex.ofReal_ne_zero.mpr hne
  let d' : ℂ := ∑ k : Fin m, ∑ r : Fin m, star (v u k) * (A - B) k r * v u r
  have hd_deriv : HasDerivAt d d' u := by
    rw [show d = fun s ↦ ∑ k : Fin m, v s k * star (v s k) from funext fun s ↦ by
      simp only [d, vecNormSq_def, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ ↦ (complex_mul_star (v s k)).symm]
    have hsum : HasDerivAt (fun s ↦ ∑ k : Fin m, v s k * star (v s k)) (∑ k : Fin m,
        (A.mulVec (v u) k * star (v u k) + v u k * star (A.mulVec (v u) k))) u := by
      convert HasDerivAt.sum fun k _ ↦ (hv k).mul (hasDerivAt_star (hv k)) using 1
      ext s; simp [Finset.sum_apply]
    refine hsum.congr_deriv ?_; rw [Finset.sum_add_distrib]
    have hs1 : ∑ k : Fin m, A.mulVec (v u) k * star (v u k) =
        ∑ k : Fin m, ∑ r : Fin m, star (v u k) * A k r * v u r :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
    have hs2 : ∑ k : Fin m, v u k * star (A.mulVec (v u) k) =
        ∑ k : Fin m, ∑ r : Fin m, -(star (v u k) * B k r * v u r) := by
      rw [show (∑ k : Fin m, v u k * star (A.mulVec (v u) k)) =
        ∑ k : Fin m, ∑ r : Fin m, v u k * (star (A k r) * star (v u r)) from
        Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.mulVec, dotProduct, Finset.mul_sum],
        Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        rw [← Matrix.conjTranspose_apply, hB]; simp only [Matrix.neg_apply]; ring
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by simp only [Matrix.sub_apply]; ring
  intro i j; refine (((hv i).mul (hasDerivAt_star (hv j))).div hd_deriv hd0).congr_deriv ?_
  have h1 : (A.mulVec (v u) i * star (v u j)) / d u = (A * rankOneProj (v u)) i j := by
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]; simp_rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by
      simp only [rankOneProj, Matrix.of_apply, d, div_eq_mul_inv]; ring
  have h2 : (v u i * star (A.mulVec (v u) j)) / d u = -(rankOneProj (v u) * B) i j := by
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, star_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    simp_rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [star_mul, rankOneProj, Matrix.of_apply, d, div_eq_mul_inv]
    rw [← Matrix.conjTranspose_apply, hB]; simp only [Matrix.neg_apply]; ring
  have h3 : (v u i * star (v u j) * d') / (d u * d u) =
      (rankOneProj (v u) * (A - B) * rankOneProj (v u)) i j := by
    rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    dsimp only [d']; rw [Finset.mul_sum]; simp_rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]; simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by
      simp only [rankOneProj, Matrix.of_apply, d, div_eq_mul_inv]; ring
  rw [show ((1 - rankOneProj (v u)) * A * rankOneProj (v u) -
        rankOneProj (v u) * B * (1 - rankOneProj (v u))) i j =
      (A * rankOneProj (v u)) i j + -(rankOneProj (v u) * B) i j -
        (rankOneProj (v u) * (A - B) * rankOneProj (v u)) i j from by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc,
        Matrix.sub_apply]; ring,
    ← h1, ← h2, ← h3]; simp only [Pi.mul_apply]; field_simp [hd0]

private lemma hasDerivAt_cwPhase_x {n : ℕ} (a k : Fin n → ℝ) (m : Fin n) (x t : ℝ) :
    HasDerivAt (fun ξ ↦ Complex.exp (Complex.I * (cwPhase (k m) (cwFrequency a k m) ξ t : ℂ)))
      (Complex.I * (k m : ℂ) *
        Complex.exp (Complex.I * (cwPhase (k m) (cwFrequency a k m) x t : ℂ))) x := by
  have h1 : HasDerivAt (fun ξ : ℝ ↦ Complex.I * (cwPhase (k m) (cwFrequency a k m) ξ t : ℂ))
      (Complex.I * (k m : ℂ)) x := by
    simpa [cwPhase_def] using
      ((((hasDerivAt_id x).const_mul (k m)).sub_const
        (cwFrequency a k m * t)).ofReal_comp).const_mul Complex.I
  exact ((Complex.hasDerivAt_exp _).comp x h1).congr_deriv (by ring)

private lemma hasDerivAt_cwPhase_t {n : ℕ} (a k : Fin n → ℝ) (m : Fin n) (x t : ℝ) :
    HasDerivAt (fun τ ↦ Complex.exp (Complex.I * (cwPhase (k m) (cwFrequency a k m) x τ : ℂ)))
      (-Complex.I * (cwFrequency a k m : ℂ) *
        Complex.exp (Complex.I * (cwPhase (k m) (cwFrequency a k m) x t : ℂ))) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ Complex.I * (cwPhase (k m) (cwFrequency a k m) x τ : ℂ))
      (-Complex.I * (cwFrequency a k m : ℂ)) t := by
    simpa [cwPhase_def, neg_mul] using
      ((((hasDerivAt_id t).const_mul (cwFrequency a k m)).const_sub
        (k m * x)).ofReal_comp).const_mul Complex.I
  exact ((Complex.hasDerivAt_exp _).comp t h1).congr_deriv (by ring)

private lemma hasDerivAt_cwBg_x {n : ℕ} (a k : Fin n → ℝ) (j : Fin n) (x t : ℝ) :
    HasDerivAt (fun ξ ↦ cwBackground a k j ξ t)
      (Complex.I * (k j : ℂ) * cwBackground a k j x t) x := by
  simpa only [cwBackground_def] using
    ((hasDerivAt_cwPhase_x a k j x t).const_mul (a j : ℂ)).congr_deriv (by ring)

private lemma hasDerivAt_cwBg_t {n : ℕ} (a k : Fin n → ℝ) (j : Fin n) (x t : ℝ) :
    HasDerivAt (fun τ ↦ cwBackground a k j x τ)
      (-Complex.I * (cwFrequency a k j : ℂ) * cwBackground a k j x t) t := by
  simpa only [cwBackground_def] using
    ((hasDerivAt_cwPhase_t a k j x t).const_mul (a j : ℂ)).congr_deriv (by ring)

private lemma ring_darboux_q0x {R : Type*} [Ring R] (s P Q0x : R)
    (hs : s * s = 1) (hQ0x : s * Q0x = -Q0x * s) :
    let A := 1 - P
    (s * (A * (s * Q0x) * P - P * (s * Q0x) * A) -
      (A * (s * Q0x) * P - P * (s * Q0x) * A) * s) -
    ((A * Q0x * P - P * Q0x * A) - s * (A * Q0x * P - P * Q0x * A) * s) = 0 := by
  have hs_l (X : R) : s * (s * X) = X := by rw [← mul_assoc, hs, one_mul]
  have hQ0x_r : Q0x * s = -(s * Q0x) := by rw [hQ0x, neg_mul, neg_neg]
  have hQ0x_l (X : R) : Q0x * (s * X) = -(s * (Q0x * X)) := by
    rw [← mul_assoc, hQ0x_r, neg_mul, mul_assoc]
  noncomm_ring [hs, hs_l, hQ0x_r, hQ0x_l]

private lemma darboux_pure_cancel {n : ℕ}
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (lam0 α : ℂ)
    (hP2 : P * P = P) (hPsP : P * sigma3 n * P = α • P) :
    let s := sigma3 n
    let A := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - P
    let lamBar := star lam0
    let Δ := lam0 - lamBar
    let C := s * P - P * s
    let Px_s := (Complex.I * lam0) • (A * s * P) - (Complex.I * lamBar) • (P * s * A)
    let U0_s := (Complex.I * lam0) • s
    let U1_s := (Complex.I * lamBar) • s
    let Pxx_ss := -Px_s * U0_s * P + A * U0_s * Px_s - Px_s * U1_s * A + P * U1_s * Px_s
    (Complex.I * Δ) • (s * ((Complex.I * lam0 ^ 2) • (A * s * P) -
        (Complex.I * lamBar ^ 2) • (P * s * A)) -
      ((Complex.I * lam0 ^ 2) • (A * s * P) - (Complex.I * lamBar ^ 2) • (P * s * A)) * s) -
      (Δ / 2) • (Pxx_ss - s * Pxx_ss * s) - (Δ * Δ * Δ) • (s * (C * C * C)) = 0 := by
  intro s A lamBar Δ C Px_s U0_s U1_s Pxx_ss
  have hs : s * s = 1 := sigma3_mul_self n
  have hs_l (M : Matrix _ _ ℂ) : s * (s * M) = M := by rw [← Matrix.mul_assoc, hs, Matrix.one_mul]
  have hP_l (M : Matrix _ _ ℂ) : P * (P * M) = P * M := by rw [← Matrix.mul_assoc, hP2]
  have hPsP' : P * (s * P) = α • P := by rw [← Matrix.mul_assoc, hPsP]
  have hPsP_l (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : P * (s * (P * M)) = α • (P * M) := by
    rw [← Matrix.mul_assoc P s (P * M), ← Matrix.mul_assoc (P * s) P M, hPsP, smul_mul_assoc]
  dsimp only [Pxx_ss, Px_s, U0_s, U1_s, C, A]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, neg_add,
    sub_eq_add_neg, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_neg, smul_smul, Matrix.mul_assoc, hs, hs_l, hP2, hP_l, hPsP', hPsP_l]
  ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply]; dsimp only [Δ]; ring_nf; simp only [Complex.I_sq]; ring

private lemma ring_darboux_q02 {R : Type*} [Ring R] (s P Q0 : R)
    (hs : s * s = 1) (hQ0 : s * Q0 = -Q0 * s) :
    let A := 1 - P
    let C := s * P - P * s
    let Q2P := A * (s * (Q0 * Q0)) * P - P * (s * (Q0 * Q0)) * A
    let Pqq := -(Q0 * Q0 * P - 2 * (Q0 * P * Q0) + P * Q0 * Q0)
    ((s * Q2P - Q2P * s) - (Pqq - s * Pqq * s) -
      2 * (s * (Q0 * Q0 * C + Q0 * C * Q0 + C * Q0 * Q0)) = 0) := by
  have hs_l (X : R) : s * (s * X) = X := by rw [← mul_assoc, hs, one_mul]
  have hQ0_r : Q0 * s = -(s * Q0) := by rw [hQ0, neg_mul, neg_neg]
  have hQ0_l (X : R) : Q0 * (s * X) = -(s * (Q0 * X)) := by
    rw [← mul_assoc, hQ0_r, neg_mul, mul_assoc]
  noncomm_ring [hs, hs_l, hQ0_r, hQ0_l]

private lemma ring_darboux_q0lam {R : Type*} [Ring R] (s P Q0 : R)
    (hs : s * s = 1) (hP : P * P = P) (hQ0 : s * Q0 = -Q0 * s) :
    let A := 1 - P
    let C := s * P - P * s
    let N0 := s * P * Q0 - P * s * P * Q0 + Q0 * P * s * P - P * Q0 * s * P
    let N1 := P * s * P * Q0 + Q0 * P * s - Q0 * P * s * P + P * Q0 * s * P
    ((A * s * P) * Q0 * P + (Q0 * P - P * Q0) * s * P - A * s * (Q0 * P - P * Q0) -
      A * Q0 * (A * s * P) + (A * s * P) * Q0 * A - P * Q0 * (A * s * P) = 2 * N0) ∧
    (-(P * s * A) * Q0 * P + A * Q0 * (P * s * A) - (P * s * A) * Q0 * A +
      (Q0 * P - P * Q0) * s * A - P * s * (Q0 * P - P * Q0) + P * Q0 * (P * s * A) = 2 * N1) ∧
    (-(s * (A * Q0 * P) - (A * Q0 * P) * s) - (N0 - s * N0 * s) -
      s * (Q0 * (C * C) + C * Q0 * C + (C * C) * Q0) = 0) ∧
    ((s * (P * Q0 * A) - (P * Q0 * A) * s) - (N1 - s * N1 * s) +
      s * (Q0 * (C * C) + C * Q0 * C + (C * C) * Q0) = 0) := by
  have hs_l (X : R) : s * (s * X) = X := by rw [← mul_assoc, hs, one_mul]
  have hP_l (X : R) : P * (P * X) = P * X := by rw [← mul_assoc, hP]
  have hQ0_r : Q0 * s = -(s * Q0) := by rw [hQ0, neg_mul, neg_neg]
  have hQ0_l (X : R) : Q0 * (s * X) = -(s * (Q0 * X)) := by
    rw [← mul_assoc, hQ0_r, neg_mul, mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> noncomm_ring [hs, hs_l, hP, hP_l, hQ0_r, hQ0_l]

private lemma darboux_nls_algebra {n : ℕ}
    (Q0 Q0x P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (lam0 α : ℂ)
    (hQ0 : sigma3 n * Q0 = -Q0 * sigma3 n) (hQ0x : sigma3 n * Q0x = -Q0x * sigma3 n)
    (hP2 : P * P = P) (hPsP : P * sigma3 n * P = α • P) :
    let s := sigma3 n
    let A := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - P
    let lamBar := star lam0
    let Δ := lam0 - lamBar
    let U0 := (Complex.I * lam0) • s + Complex.I • Q0
    let U1 := (Complex.I * lamBar) • s + Complex.I • Q0
    let W0 := (1 / 2 : ℂ) • (s * (Q0x - Complex.I • (Q0 * Q0)))
    let V0 := (Complex.I * lam0 ^ 2) • s + (Complex.I * lam0) • Q0 + W0
    let V1 := (Complex.I * lamBar ^ 2) • s + (Complex.I * lamBar) • Q0 + W0
    let Px := A * U0 * P - P * U1 * A
    let Pt := A * V0 * P - P * V1 * A
    let Pxx := -Px * U0 * P + A * (Complex.I • Q0x) * P + A * U0 * Px -
      Px * U1 * A - P * (Complex.I • Q0x) * A + P * U1 * Px
    let Q := Q0 + Δ • (s * P - P * s)
    (Complex.I * Δ) • (s * Pt - Pt * s) - (Δ / 2) • (Pxx - s * Pxx * s) -
      s * (Q * Q * Q - Q0 * Q0 * Q0) = 0 := by
  intro s A lamBar Δ U0 U1 W0 V0 V1 Px Pt Pxx Q
  have hsig : s * s = 1 := sigma3_mul_self n
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hAQ : A * Q0 * P - P * Q0 * A = Q0 * P - P * Q0 := by dsimp only [A]; noncomm_ring
  let C := s * P - P * s
  let Px_s := (Complex.I * lam0) • (A * s * P) - (Complex.I * lamBar) • (P * s * A)
  let Px_q := Complex.I • (A * Q0 * P - P * Q0 * A)
  have hPx_split : Px = Px_s + Px_q := by
    dsimp only [Px, U0, U1, Px_s, Px_q]
    simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
  let U0_s := (Complex.I * lam0) • s; let U1_s := (Complex.I * lamBar) • s
  let Pxx_ss := -Px_s * U0_s * P + A * U0_s * Px_s - Px_s * U1_s * A + P * U1_s * Px_s
  let Pxx_sq := -Px_s * (Complex.I • Q0) * P - Px_q * U0_s * P + A * U0_s * Px_q +
    A * (Complex.I • Q0) * Px_s - Px_s * (Complex.I • Q0) * A - Px_q * U1_s * A +
    P * U1_s * Px_q + P * (Complex.I • Q0) * Px_s
  let Pxx_qq := -Px_q * (Complex.I • Q0) * P + A * (Complex.I • Q0) * Px_q -
    Px_q * (Complex.I • Q0) * A + P * (Complex.I • Q0) * Px_q
  have hPxx_split : Pxx =
      Complex.I • (A * Q0x * P - P * Q0x * A) + Pxx_ss + Pxx_sq + Pxx_qq := by
    dsimp only [Pxx, Pxx_ss, Pxx_sq, Pxx_qq, U0, U1, U0_s, U1_s]; rw [hPx_split]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, neg_add, mul_smul_comm,
      smul_mul_assoc, smul_sub, Matrix.mul_assoc]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul]; ring
  have hPt_split : Pt =
      (Complex.I * lam0 ^ 2) • (A * s * P) - (Complex.I * lamBar ^ 2) • (P * s * A) +
      (Complex.I * lam0) • (A * Q0 * P) - (Complex.I * lamBar) • (P * Q0 * A) +
      (1 / 2 : ℂ) • (A * (s * Q0x) * P - P * (s * Q0x) * A) -
      (Complex.I / 2) • (A * (s * (Q0 * Q0)) * P - P * (s * (Q0 * Q0)) * A) := by
    dsimp only [Pt, V0, V1, W0]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
    rw [show (1 / 2 : ℂ) * Complex.I = Complex.I / 2 by ring]; abel
  have hQ3 : Q * Q * Q - Q0 * Q0 * Q0 = Δ • (Q0 * Q0 * C + Q0 * C * Q0 + C * Q0 * Q0) +
      (Δ * Δ) • (Q0 * (C * C) + C * Q0 * C + (C * C) * Q0) + (Δ * Δ * Δ) • (C * C * C) := by
    change (Q0 + Δ • C) * (Q0 + Δ • C) * (Q0 + Δ • C) - Q0 * Q0 * Q0 = _
    rw [← Matrix.mul_assoc Q0 C C]; simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_assoc,
      mul_smul_comm, smul_smul, smul_add]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  let Tq0x := (Complex.I * Δ) • (s * ((1 / 2 : ℂ) • (A * (s * Q0x) * P - P * (s * Q0x) * A)) -
      ((1 / 2 : ℂ) • (A * (s * Q0x) * P - P * (s * Q0x) * A)) * s) -
    (Δ / 2) • (Complex.I • (A * Q0x * P - P * Q0x * A) -
      s * (Complex.I • (A * Q0x * P - P * Q0x * A)) * s)
  let Tpure := (Complex.I * Δ) •
      (s * ((Complex.I * lam0 ^ 2) • (A * s * P) - (Complex.I * lamBar ^ 2) • (P * s * A)) -
        ((Complex.I * lam0 ^ 2) • (A * s * P) - (Complex.I * lamBar ^ 2) • (P * s * A)) * s) -
    (Δ / 2) • (Pxx_ss - s * Pxx_ss * s) - (Δ * Δ * Δ) • (s * (C * C * C))
  let Tq02 := (Complex.I * Δ) •
      (s * (-(Complex.I / 2) • (A * (s * (Q0 * Q0)) * P - P * (s * (Q0 * Q0)) * A)) -
        (-(Complex.I / 2) • (A * (s * (Q0 * Q0)) * P - P * (s * (Q0 * Q0)) * A)) * s) -
    (Δ / 2) • (Pxx_qq - s * Pxx_qq * s) - Δ • (s * (Q0 * Q0 * C + Q0 * C * Q0 + C * Q0 * Q0))
  let Tq0lam := (Complex.I * Δ) •
      (s * ((Complex.I * lam0) • (A * Q0 * P) - (Complex.I * lamBar) • (P * Q0 * A)) -
        ((Complex.I * lam0) • (A * Q0 * P) - (Complex.I * lamBar) • (P * Q0 * A)) * s) -
    (Δ / 2) • (Pxx_sq - s * Pxx_sq * s) -
    (Δ * Δ) • (s * (Q0 * (C * C) + C * Q0 * C + (C * C) * Q0))
  have hQ0x_cancel : Tq0x = 0 := by
    dsimp only [Tq0x]; simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul]
    rw [show (Complex.I * Δ) * (1 / 2 : ℂ) = (Complex.I * Δ) / 2 by ring,
      show (Δ / 2) * Complex.I = (Complex.I * Δ) / 2 by ring, ← smul_sub,
      ring_darboux_q0x s P Q0x hsig hQ0x, smul_zero]
  have hQ02_cancel : Tq02 = 0 := by
    dsimp only [Tq02]
    rw [show Pxx_qq = -(Q0 * Q0 * P - 2 * (Q0 * P * Q0) + P * Q0 * Q0) from by
        dsimp only [Pxx_qq, Px_q]; rw [hAQ]; simp only [Matrix.neg_mul, smul_mul_assoc,
          mul_smul_comm, smul_neg, smul_smul, hI2, neg_one_smul, neg_neg]
        dsimp only [A]; noncomm_ring,
      show Δ • (s * (Q0 * Q0 * C + Q0 * C * Q0 + C * Q0 * Q0)) =
        (Δ / 2) • (2 * (s * (Q0 * Q0 * C + Q0 * C * Q0 + C * Q0 * Q0))) from by
        rw [two_mul, smul_add, ← add_smul]; congr 1; ring]
    simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul]
    rw [show (Complex.I * Δ) * -(Complex.I / 2) = Δ / 2 by linear_combination -(Δ / 2) * hI2,
      ← smul_sub, ← smul_sub, ring_darboux_q02 s P Q0 hsig hQ0, smul_zero]
  have hQ0lam_cancel : Tq0lam = 0 := by
    dsimp only [Tq0lam]
    rcases ring_darboux_q0lam s P Q0 hsig hP2 hQ0 with ⟨hN0, hN1, hlam0, hlam1⟩
    let N0 := s * P * Q0 - P * s * P * Q0 + Q0 * P * s * P - P * Q0 * s * P
    let N1 := P * s * P * Q0 + Q0 * P * s - Q0 * P * s * P + P * Q0 * s * P
    have hIl (z : ℂ) : (Complex.I * z) * Complex.I = -z := by linear_combination z * hI2
    have hIl' (z : ℂ) : Complex.I * (Complex.I * z) = -z := by linear_combination z * hI2
    have hIΔ (z : ℂ) : (Complex.I * Δ) * (Complex.I * z) = -(Δ * z) := by
      linear_combination (Δ * z) * hI2
    have hsq : Pxx_sq = lam0 • (2 * N0) + lamBar • (2 * N1) := by
      rw [← hN0, ← hN1]; dsimp only [Pxx_sq, Px_s, Px_q, U0_s, U1_s, A]; rw [hAQ]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_one,
        smul_add, smul_sub, smul_neg, neg_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
        hIl, hIl', Matrix.mul_assoc]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.smul_apply, smul_eq_mul]; ring
    rw [← show (Δ * lam0) • (-(s * (A * Q0 * P) - (A * Q0 * P) * s) - (N0 - s * N0 * s) -
          s * (Q0 * (C * C) + C * Q0 * C + (C * C) * Q0)) +
        (Δ * lamBar) • ((s * (P * Q0 * A) - (P * Q0 * A) * s) - (N1 - s * N1 * s) +
          s * (Q0 * (C * C) + C * Q0 * C + (C * C) * Q0)) = 0 from by
        rw [hlam0, hlam1, smul_zero, smul_zero, add_zero], hsq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, two_mul, smul_add,
      smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, hIΔ]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul]; dsimp only [Δ]; ring
  have hTpure : Tpure = 0 := darboux_pure_cancel P lam0 α hP2 hPsP
  have htotal : (Complex.I * Δ) • (s * Pt - Pt * s) - (Δ / 2) • (Pxx - s * Pxx * s) -
      s * (Q * Q * Q - Q0 * Q0 * Q0) = Tq0x + Tpure + Tq02 + Tq0lam := by
    dsimp only [Tq0x, Tpure, Tq02, Tq0lam]; rw [hPt_split, hPxx_split, hQ3]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc,
      mul_smul_comm]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]; ring
  rw [htotal, hQ0x_cancel, hTpure, hQ02_cancel, hQ0lam_cancel, add_zero, add_zero, add_zero]

private lemma gauge_mul_laxH {n : ℕ} (a k : Fin n → ℝ) (lam0 : ℂ) (x t : ℝ) :
    let q0 : Fin n → ℂ := fun j ↦ cwBackground a k j x t
    let Q0 := blockOffDiag q0 (fun j ↦ star (q0 j))
    let diagK : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.diagonal (Fin.cases (0 : ℂ) fun j ↦ (k j : ℂ))
    gaugeMatrix a k x t * laxH a k lam0 =
      (lam0 • sigma3 n + Q0 - diagK) * gaugeMatrix a k x t := by
  intro q0 Q0 diagK; rw [gaugeMatrix_def]; ext i j; rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · simp [sigma3, Q0, diagK]
  · have hnorm : (starRingEnd ℂ) (Complex.exp (Complex.I *
        (cwPhase (k j') (cwFrequency a k j') x t : ℂ))) *
        Complex.exp (Complex.I * (cwPhase (k j') (cwFrequency a k j') x t : ℂ)) = 1 := by
      rw [← Complex.star_def, mul_comm, complex_mul_star, Complex.normSq_eq_norm_sq,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]; norm_num
    simp only [Fin.cases_zero, Fin.cases_succ, one_mul, laxH_zero_succ, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sigma3, diagK,
      Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero _).symm, mul_zero, zero_add, sub_zero, Q0,
      blockOffDiag_zero_succ, q0, cwBackground_def, star_mul', Complex.star_def,
      Complex.conj_ofReal]; rw [mul_assoc, hnorm, mul_one]
  · simp [sigma3, Q0, diagK, q0, cwBackground_def, (Fin.succ_ne_zero i')]; ring
  · by_cases hij : i' = j' <;> simp [sigma3, Q0, diagK, hij]; ring

private lemma smul_diagonal_cases {n : ℕ} (c : ℂ) (f : Fin n → ℂ) :
    c • Matrix.diagonal (Fin.cases (0 : ℂ) f) =
      Matrix.diagonal (Fin.cases (0 : ℂ) fun j ↦ c * f j) := by
  ext r l; by_cases hrl : r = l
  · subst hrl; rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩ <;> simp
  · simp [hrl]

private lemma hasDerivAt_diagGauge {n : ℕ} (f : Fin n → ℝ → ℂ) (d : Fin (n + 1) → ℂ)
    (i j : Fin (n + 1)) (u : ℝ) (hf : ∀ m, HasDerivAt (f m) (d m.succ * f m u) u)
    (hd0 : d 0 = 0) :
    HasDerivAt (fun ξ ↦ Matrix.diagonal (Fin.cases (1 : ℂ) fun m ↦ f m ξ) i j)
      ((Matrix.diagonal d * Matrix.diagonal (Fin.cases (1 : ℂ) fun m ↦ f m u)) i j) u := by
  by_cases hij : i = j
  · subst hij; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · simpa [hd0] using hasDerivAt_const u (1 : ℂ)
    · simpa using hf i'
  · simpa [hij] using hasDerivAt_const u (0 : ℂ)

private lemma hasDerivAt_gaugeMatrix_x {n : ℕ} (a k : Fin n → ℝ) (i j : Fin (n + 1)) (x t : ℝ) :
    HasDerivAt (fun ξ ↦ gaugeMatrix a k ξ t i j)
      (((Complex.I • Matrix.diagonal (Fin.cases (0 : ℂ) fun j ↦ (k j : ℂ))) *
        gaugeMatrix a k x t) i j) x := by
  rw [smul_diagonal_cases, gaugeMatrix_def]
  exact hasDerivAt_diagGauge _ _ i j x (fun m ↦ hasDerivAt_cwPhase_x a k m x t) rfl

private lemma hasDerivAt_gaugeMatrix_t {n : ℕ} (a k : Fin n → ℝ) (i j : Fin (n + 1)) (x t : ℝ) :
    HasDerivAt (fun τ ↦ gaugeMatrix a k x τ i j)
      (((-Complex.I • Matrix.diagonal (Fin.cases (0 : ℂ) fun j ↦ (cwFrequency a k j : ℂ))) *
        gaugeMatrix a k x t) i j) t := by
  rw [smul_diagonal_cases, gaugeMatrix_def]
  exact hasDerivAt_diagGauge _ _ i j t (fun m ↦ hasDerivAt_cwPhase_t a k m x t) rfl

private lemma zs_V0_eq {n : ℕ} (a k : Fin n → ℝ) (lam0 : ℂ) (x t : ℝ) :
    let q0 : Fin n → ℂ := fun j ↦ cwBackground a k j x t
    let Q0 := blockOffDiag q0 (fun j ↦ star (q0 j))
    let Q0x := blockOffDiag (fun j ↦ Complex.I * (k j : ℂ) * q0 j)
      (fun j ↦ star (Complex.I * (k j : ℂ) * q0 j))
    let diagK : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.diagonal (Fin.cases (0 : ℂ) fun j ↦ (k j : ℂ))
    let diagOmega : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.diagonal (Fin.cases (0 : ℂ) fun j ↦ (cwFrequency a k j : ℂ))
    let H0 := lam0 • sigma3 n + Q0 - diagK
    let W0 := (1 / 2 : ℂ) • (sigma3 n * (Q0x - Complex.I • (Q0 * Q0)))
    (-Complex.I • diagOmega) + Complex.I • ((1 / 2 : ℂ) • (H0 * H0) + lam0 • H0 -
      (((∑ m : Fin n, (a m) ^ 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * lam0 ^ 2) • 1) =
      (Complex.I * lam0 ^ 2) • sigma3 n + (Complex.I * lam0) • Q0 + W0 := by
  intro q0 Q0 Q0x diagK diagOmega H0 W0
  have hq0_sq : ∑ m : Fin n, star (q0 m) * q0 m = ((∑ m : Fin n, (a m) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp only [q0]
    rw [mul_comm, complex_mul_star, cwBackground_def, map_mul, Complex.normSq_ofReal,
      mul_comm Complex.I, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow,
      mul_one, sq]
  let d : Fin (n + 1) → ℂ := Fin.cases lam0 fun j ↦ -lam0 - (k j : ℂ)
  let D := Matrix.diagonal d
  have hH0 : H0 = D + Q0 := by
    ext i j; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · simp [H0, D, d, sigma3, Q0, diagK]
    · simp [H0, D, sigma3, Q0, diagK, (Fin.succ_ne_zero j').symm]
    · simp [H0, D, sigma3, Q0, diagK, Fin.succ_ne_zero i']
    · by_cases hij : i' = j' <;> simp [H0, D, d, sigma3, Q0, diagK, hij]
  rw [show H0 * H0 = D * D + D * Q0 + Q0 * D + Q0 * Q0 by
    rw [hH0, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel, hH0]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, W0,
    sigma3, D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · rw [show (Q0 * Q0) 0 0 = ((∑ m : Fin n, (a m) ^ 2 : ℝ) : ℂ) from by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]; simpa [Q0] using hq0_sq]
    simp [diagOmega, d, Q0, Q0x]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, diagOmega, d, Q0, Q0x,
      (Fin.succ_ne_zero j').symm]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, diagOmega, d, Q0, Q0x,
      Fin.succ_ne_zero i']; ring
  · by_cases hij : i' = j'
    · subst hij
      simp [Matrix.mul_apply, Fin.sum_univ_succ, diagOmega, d, Q0, Q0x, cwFrequency_def]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, diagOmega, d, Q0, Q0x, hij]; ring

private lemma blockOffDiag_hasDerivAt {n : ℕ} {v : ℝ → (Fin n → ℂ)} {v' : Fin n → ℂ} {u : ℝ}
    (hv : ∀ j, HasDerivAt (fun s ↦ v s j) (v' j) u) :
    ∀ i j, HasDerivAt (fun s ↦ blockOffDiag (v s) (fun l ↦ star (v s l)) i j)
      (blockOffDiag v' (fun l ↦ star (v' l)) i j) u := fun i j ↦ by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · exact hasDerivAt_const u 0
  · exact hasDerivAt_star (hv j')
  · exact hv i'
  · exact hasDerivAt_const u 0

private lemma sigma3_comm_hasDerivAt {n : ℕ} {P : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    {P' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {u : ℝ}
    (hP : ∀ i j, HasDerivAt (fun s ↦ P s i j) (P' i j) u) :
    ∀ i j, HasDerivAt (fun s ↦ (sigma3 n * P s - P s * sigma3 n) i j)
      ((sigma3 n * P' - P' * sigma3 n) i j) u := fun r l ↦ by
  have h1 := matrix_hasDerivAt_mul (A := fun _ ↦ sigma3 n) (A' := 0)
    (fun a b ↦ hasDerivAt_const u (sigma3 n a b)) hP r l
  have h2 := matrix_hasDerivAt_mul (B := fun _ ↦ sigma3 n) (B' := 0)
    hP (fun a b ↦ hasDerivAt_const u (sigma3 n a b)) r l
  refine (h1.sub h2).congr_deriv ?_
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.sub_apply]

public section

/-- General Darboux transformation theorem: if $\Phi(x,t)$ is a fundamental matrix solution of
the gauge-transformed Lax pair at $(a, k, \lambda_0)$ and $\mathbf{c} \neq \mathbf{0}$, then
`darbouxTransform a k lam0 Phi c` is a classical solution of the $n$-NLS system. -/
theorem darbouxTransform_isNLSSolution {n : ℕ} (a k : Fin n → ℝ) (lam0 : ℂ)
    (Phi : ℝ → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hPhi : isLaxFundamentalSolution a k lam0 Phi)
    {c : Fin (n + 1) → ℂ} (hc : c ≠ 0) :
    isNLSSolution n (darbouxTransform a k lam0 Phi c) := by
  rw [isLaxFundamentalSolution_def] at hPhi; rcases hPhi with ⟨hPhi00, hPhi_x, hPhi_t⟩
  let q := darbouxTransform a k lam0 Phi c
  let s := sigma3 n; let lamBar := star lam0; let Δ := lam0 - lamBar
  let Psi : ℝ → ℝ → (Fin (n + 1) → ℂ) := fun x t ↦ (gaugeMatrix a k x t * Phi x t).mulVec c
  let P : ℝ → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun x t ↦ rankOneProj (Psi x t)
  let q0 : ℝ → ℝ → (Fin n → ℂ) := fun x t j ↦ cwBackground a k j x t
  let q0x : ℝ → ℝ → (Fin n → ℂ) := fun x t j ↦ Complex.I * (k j : ℂ) * q0 x t j
  let q0xx : ℝ → ℝ → (Fin n → ℂ) := fun x t j ↦ -((k j : ℂ) ^ 2) * q0 x t j
  let q0t : ℝ → ℝ → (Fin n → ℂ) := fun x t j ↦ -Complex.I * (cwFrequency a k j : ℂ) * q0 x t j
  let Q0 x t := blockOffDiag (q0 x t) fun j ↦ star (q0 x t j)
  let Q0x x t := blockOffDiag (q0x x t) fun j ↦ star (q0x x t j)
  let Q0xx x t := blockOffDiag (q0xx x t) fun j ↦ star (q0xx x t j)
  let Q0t x t := blockOffDiag (q0t x t) fun j ↦ star (q0t x t j)
  let U0 x t := (Complex.I * lam0) • s + Complex.I • Q0 x t
  let U1 x t := (Complex.I * lamBar) • s + Complex.I • Q0 x t
  let W0 x t := (1 / 2 : ℂ) • (s * (Q0x x t - Complex.I • (Q0 x t * Q0 x t)))
  let V0 x t := (Complex.I * lam0 ^ 2) • s + (Complex.I * lam0) • Q0 x t + W0 x t
  let V1 x t := (Complex.I * lamBar ^ 2) • s + (Complex.I * lamBar) • Q0 x t + W0 x t
  let Px x t := (1 - P x t) * U0 x t * P x t - P x t * U1 x t * (1 - P x t)
  let Pt x t := (1 - P x t) * V0 x t * P x t - P x t * V1 x t * (1 - P x t)
  let Pxx x t := -Px x t * U0 x t * P x t + (1 - P x t) * (Complex.I • Q0x x t) * P x t +
    (1 - P x t) * U0 x t * Px x t - Px x t * U1 x t * (1 - P x t) -
    P x t * (Complex.I • Q0x x t) * (1 - P x t) + P x t * U1 x t * Px x t
  let Q x t := Q0 x t + Δ • (s * P x t - P x t * s)
  let Qx x t := Q0x x t + Δ • (s * Px x t - Px x t * s)
  let Qxx x t := Q0xx x t + Δ • (s * Pxx x t - Pxx x t * s)
  let Qt x t := Q0t x t + Δ • (s * Pt x t - Pt x t * s)
  have hPsi_ne : ∀ x t, vecNormSq (Psi x t) ≠ 0 :=
    fun x t ↦ (vecNormSq_gauge_laxFundamental_pos ⟨hPhi00, hPhi_x, hPhi_t⟩ hc x t).ne'
  have hs_H : sᴴ = s := sigma3_conjTranspose n
  have hQ0_H : ∀ x t, (Q0 x t)ᴴ = Q0 x t := fun x t ↦ blockOffDiag_conjTranspose _
  have hU0_H : ∀ x t, (U0 x t)ᴴ = -U1 x t := fun x t ↦ by
    dsimp only [U0, U1, lamBar]; simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      hs_H, hQ0_H, star_mul', Complex.star_def, Complex.conj_I]; ext i j; simp; ring
  have hW0_H : ∀ x t, (W0 x t)ᴴ = -W0 x t := fun x t ↦ by
    have hanti (v : Fin n → ℂ) : blockOffDiag v (fun j ↦ star (v j)) * s =
        -(s * blockOffDiag v (fun j ↦ star (v j))) := by
      rw [← neg_neg (_ * s), ← neg_mul, ← sigma3_mul_blockOffDiag]
    have h2 : (Q0 x t * Q0 x t) * s = s * (Q0 x t * Q0 x t) := by
      rw [Matrix.mul_assoc, hanti, Matrix.mul_neg, ← Matrix.mul_assoc, hanti, neg_mul, neg_neg,
        Matrix.mul_assoc]
    have hQ0x_H : (Q0x x t)ᴴ = Q0x x t := blockOffDiag_conjTranspose _
    dsimp only [W0]; simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_sub, hs_H, hQ0x_H, hQ0_H, Complex.star_def,
      Complex.conj_I, star_div₀, star_one, star_ofNat]
    rw [Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc, mul_smul_comm, hanti, h2]
    dsimp only [Q0x]; ext i j; simp; ring
  have hV0_H : ∀ x t, (V0 x t)ᴴ = -V1 x t := fun x t ↦ by
    dsimp only [V0, V1, lamBar]; simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      hs_H, hQ0_H, hW0_H, star_mul', star_pow, Complex.star_def, Complex.conj_I]
    ext i j; simp; ring
  have hPsi_x : ∀ x t i, HasDerivAt (fun ξ ↦ Psi ξ t i) ((U0 x t).mulVec (Psi x t) i) x :=
    fun x t i ↦ (hasDerivAt_mulVec_const c (matrix_hasDerivAt_mul
      (fun r j ↦ hasDerivAt_gaugeMatrix_x a k r j x t)
      (fun r j ↦ hPhi_x r j x t)) i).congr_deriv (by
      dsimp only [Psi]; rw [Matrix.mulVec_mulVec]; congr 1
      rw [← Matrix.mul_assoc, Matrix.mul_smul, gauge_mul_laxH a k lam0 x t, ← smul_mul_assoc,
        ← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_assoc (U0 x t)]
      congr 2; simp only [U0, smul_add, smul_sub, smul_smul, s, Q0, q0]; abel)
  have hPsi_t : ∀ x t i, HasDerivAt (fun τ ↦ Psi x τ i) ((V0 x t).mulVec (Psi x t) i) t :=
    fun x t i ↦ (hasDerivAt_mulVec_const c (matrix_hasDerivAt_mul
      (fun r j ↦ hasDerivAt_gaugeMatrix_t a k r j x t)
      (fun r j ↦ hPhi_t r j x t)) i).congr_deriv (by
      let H0 := lam0 • s + Q0 x t - Matrix.diagonal (Fin.cases (0 : ℂ) fun j ↦ (k j : ℂ))
      have hGH : _ = H0 * gaugeMatrix a k x t := gauge_mul_laxH a k lam0 x t
      have hGT : gaugeMatrix a k x t * laxTimeMatrix a k lam0 =
          (Complex.I • ((1 / 2 : ℂ) • (H0 * H0) + lam0 • H0 -
            (((∑ m : Fin n, (a m) ^ 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * lam0 ^ 2) • 1)) *
            gaugeMatrix a k x t := by
        rw [laxTimeMatrix_def]; simp only [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_add,
          Matrix.mul_one, smul_mul_assoc]
        rw [← Matrix.mul_assoc (gaugeMatrix a k x t), hGH, Matrix.mul_assoc H0, hGH,
          ← Matrix.mul_assoc H0]
        simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, smul_mul_assoc]
      dsimp only [Psi]; rw [Matrix.mulVec_mulVec]; congr 1
      rw [← Matrix.mul_assoc (gaugeMatrix a k x t), hGT, ← Matrix.add_mul, ← Matrix.add_mul,
        ← Matrix.mul_assoc (V0 x t)]; congr 2; exact zs_V0_eq a k lam0 x t)
  have hP_x : ∀ x t i j, HasDerivAt (fun ξ ↦ P ξ t i j) (Px x t i j) x :=
    fun x t ↦ hasDerivAt_rankOneProj (hPsi_x x t) (hU0_H x t) (hPsi_ne x t)
  have hP_t : ∀ x t i j, HasDerivAt (fun τ ↦ P x τ i j) (Pt x t i j) t :=
    fun x t ↦ hasDerivAt_rankOneProj (hPsi_t x t) (hV0_H x t) (hPsi_ne x t)
  have hQ0_x : ∀ x t i j, HasDerivAt (fun ξ ↦ Q0 ξ t i j) (Q0x x t i j) x :=
    fun x t ↦ blockOffDiag_hasDerivAt fun j ↦ hasDerivAt_cwBg_x a k j x t
  have hPx_x : ∀ x t i j, HasDerivAt (fun ξ ↦ Px ξ t i j) (Pxx x t i j) x := fun x t i j ↦ by
    have hA_x (r l) : HasDerivAt (fun ξ ↦ (1 - P ξ t) r l) ((-Px x t) r l) x :=
      ((hasDerivAt_const x ((1 : Matrix _ _ ℂ) r l)).sub (hP_x x t r l)).congr_deriv (by simp)
    have hU_x (z : ℂ) (r l) : HasDerivAt (fun ξ ↦ ((Complex.I * z) • s + Complex.I • Q0 ξ t) r l)
        ((Complex.I • Q0x x t) r l) x :=
      ((hasDerivAt_const x _).add ((hQ0_x x t r l).const_mul Complex.I)).congr_deriv (by simp)
    refine (((matrix_hasDerivAt_mul (matrix_hasDerivAt_mul hA_x (hU_x lam0)) (hP_x x t)) i j).sub
      ((matrix_hasDerivAt_mul (matrix_hasDerivAt_mul (hP_x x t) (hU_x lamBar)) hA_x)
        i j)).congr_deriv ?_
    dsimp only [Pxx]; simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg, sub_eq_add_neg,
      neg_add, neg_neg, Matrix.add_apply, Matrix.neg_apply]; abel
  have hQ_eq (x t) : Q x t = blockOffDiag (fun j ↦ q j x t) (fun j ↦ star (q j x t)) := by
    have hΔ : Δ = 2 * Complex.I * (lam0.im : ℂ) :=
      Complex.ext (by simp [Δ, lamBar]) (by simp [Δ, lamBar]; ring)
    ext i j; simp only [Q, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      s, sigma3, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · simp [Q0]
    · simp only [Q0, blockOffDiag_zero_succ, Fin.cases_zero, Fin.cases_succ, one_mul, mul_neg,
        sub_neg_eq_add, q, darbouxTransform_def, P, rankOneProj, Matrix.of_apply, Psi, q0,
        Complex.star_def, map_sub, map_mul, map_div₀, map_ofNat, Complex.conj_I,
        Complex.conj_ofReal, starRingEnd_self_apply]
      rw [hΔ]; ring
    · simp only [Q0, blockOffDiag_succ_zero, Fin.cases_zero, Fin.cases_succ, neg_mul, mul_one,
        one_mul, q, darbouxTransform_def, P, rankOneProj, Matrix.of_apply, Psi, q0]
      rw [hΔ]; ring
    · simp [Q0]
  have hQ_t (j x t) : HasDerivAt (fun τ ↦ q j x τ) (Qt x t j.succ 0) t := by
    rw [show (fun τ ↦ q j x τ) = fun τ ↦ Q x τ j.succ 0 from funext fun τ ↦ by rw [hQ_eq]; rfl]
    exact (blockOffDiag_hasDerivAt (fun l ↦ hasDerivAt_cwBg_t a k l x t) j.succ 0).add
      ((sigma3_comm_hasDerivAt (hP_t x t) j.succ 0).const_mul Δ)
  have hQ_x (j x t) : HasDerivAt (fun ξ ↦ q j ξ t) (Qx x t j.succ 0) x := by
    rw [show (fun ξ ↦ q j ξ t) = fun ξ ↦ Q ξ t j.succ 0 from funext fun ξ ↦ by rw [hQ_eq]; rfl]
    exact (hQ0_x x t j.succ 0).add ((sigma3_comm_hasDerivAt (hP_x x t) j.succ 0).const_mul Δ)
  have hQ_xx (j x t) : HasDerivAt (fun ξ ↦ deriv (fun ζ ↦ q j ζ t) ξ) (Qxx x t j.succ 0) x := by
    rw [show (fun ξ ↦ deriv (fun ζ ↦ q j ζ t) ξ) = fun ξ ↦ Qx ξ t j.succ 0 from
      funext fun ξ ↦ (hQ_x j ξ t).deriv]
    refine (blockOffDiag_hasDerivAt (fun l ↦
      ((hasDerivAt_cwBg_x a k l x t).const_mul (Complex.I * (k l : ℂ))).congr_deriv
        (by simp [q0xx, q0]; ring_nf; rw [Complex.I_sq]; ring)) j.succ 0).add
      ((sigma3_comm_hasDerivAt (hPx_x x t) j.succ 0).const_mul Δ)
  rw [isNLSSolution_def]
  refine ⟨fun j x t ↦ (hQ_t j x t).differentiableAt, fun j x t ↦ (hQ_x j x t).differentiableAt,
    fun j x t ↦ (hQ_xx j x t).differentiableAt, fun j x t ↦ ?_⟩
  rw [(hQ_t j x t).deriv, (hQ_xx j x t).deriv]
  have hQ0_pde : Complex.I • Q0t x t - (1 / 2 : ℂ) • (s * Q0xx x t) -
      s * (Q0 x t * Q0 x t * Q0 x t) = 0 := by
    have hnorm : vecNormSq (q0 x t) = ∑ m : Fin n, (a m) ^ 2 := by
      rw [vecNormSq_def]; refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp only [q0]
      rw [cwBackground_def, map_mul, Complex.normSq_ofReal, mul_comm Complex.I,
        Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, sq]
    rw [Matrix.mul_assoc (Q0 x t), blockOffDiag_cube (q0 x t), hnorm]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    ext r l; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_smul, s,
      sigma3, Matrix.diagonal_mul, Matrix.zero_apply]
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l', rfl⟩ <;>
      simp [Q0t, Q0xx, q0t, q0xx, cwFrequency_def]
    · linear_combination starRingEnd ℂ (q0 x t l') *
        ((k l' : ℂ) ^ 2 / 2 - ∑ m : Fin n, (a m : ℂ) ^ 2) * hI2
    · linear_combination -(q0 x t r') * ((k r' : ℂ) ^ 2 / 2 - ∑ m : Fin n, (a m : ℂ) ^ 2) * hI2
  obtain ⟨α, hPsP⟩ := rankOneProj_mul_mul_self (Psi x t) s
  have hQ_alg := darboux_nls_algebra (Q0 x t) (Q0x x t) (P x t) lam0 α
    (sigma3_mul_blockOffDiag (q0 x t) _) (sigma3_mul_blockOffDiag (q0x x t) _)
    (rankOneProj_mul_self (hPsi_ne x t)) hPsP
  have hQ_pde : Complex.I • Qt x t - (1 / 2 : ℂ) • (s * Qxx x t) -
      s * (Q x t * Q x t * Q x t) = 0 := by
    rw [show s * Qxx x t = s * Q0xx x t + Δ • (Pxx x t - s * Pxx x t * s) from by
      dsimp only [Qxx]; rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub,
        ← Matrix.mul_assoc s s, sigma3_mul_self n, Matrix.one_mul, ← Matrix.mul_assoc]]
    have hsplit : Complex.I • (Q0t x t + Δ • (s * Pt x t - Pt x t * s)) -
        (1 / 2 : ℂ) • (s * Q0xx x t + Δ • (Pxx x t - s * Pxx x t * s)) -
        s * (Q x t * Q x t * Q x t) =
        (Complex.I • Q0t x t - (1 / 2 : ℂ) • (s * Q0xx x t) - s * (Q0 x t * Q0 x t * Q0 x t)) +
        ((Complex.I * Δ) • (s * Pt x t - Pt x t * s) - (Δ / 2) • (Pxx x t - s * Pxx x t * s) -
          s * (Q x t * Q x t * Q x t - Q0 x t * Q0 x t * Q0 x t)) := by
      simp only [smul_add, smul_sub, smul_smul, Matrix.mul_sub,
        show (1 / 2 : ℂ) * Δ = Δ / 2 by ring]; abel
    dsimp only at hQ_alg
    dsimp only [Qt, Pt, Pxx, Q, U0, U1, V0, V1, W0, lamBar, Δ, s] at hsplit ⊢
    rw [hsplit, hQ0_pde, hQ_alg, add_zero]
  have hQ3_eq : Q x t * Q x t * Q x t = ((vecNormSq (fun m ↦ q m x t) : ℝ) : ℂ) • Q x t := by
    rw [hQ_eq x t, Matrix.mul_assoc]; exact blockOffDiag_cube (fun m ↦ q m x t)
  have hrow := congr_arg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ ↦ M j.succ 0) hQ_pde
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, hQ3_eq,
    Matrix.mul_smul, show (s * Qxx x t) j.succ 0 = -Qxx x t j.succ 0 from by
      dsimp only [s]; rw [sigma3, Matrix.diagonal_mul]; simp,
    show (s * Q x t) j.succ 0 = -q j x t from by
      dsimp only [s]; rw [sigma3, Matrix.diagonal_mul]; simp [hQ_eq]] at hrow
  linear_combination hrow

/-- Every vector rational rogue wave family `vectorRationalRW n c` with $\mathbf{c} \neq
\mathbf{0}$ is a classical solution of the $n$-component focusing NLS system. -/
theorem vectorRationalRW_isNLSSolution (n : ℕ) {c : Fin (n + 1) → ℂ} (hc : c ≠ 0) :
    isNLSSolution n (vectorRationalRW n c) := by
  rw [show vectorRationalRW n c = darbouxTransform (ampParam n) (waveNumParam n)
      (spectralParam n) (laxFundamentalSolution n) c from by
    ext j x t; exact (darbouxTransform_laxFundamentalSolution n c j x t).symm]
  exact darbouxTransform_isNLSSolution (ampParam n) (waveNumParam n) (spectralParam n)
    (laxFundamentalSolution n) (laxFundamentalSolution_isLax n) hc

end

/-! ### Universal Asymptotic Phase and Amplitude -/

private lemma matrixB_pow_mulVec_genEigenvector_of_lt (n : ℕ) (ell : Fin (n + 1))
    {k : ℕ} (hk : ell.val < k) :
    ((matrixB n) ^ k).mulVec (genEigenvector n ell) = 0 := by
  rw [show k = (k - (ell.val + 1)) + (ell.val + 1) by omega, pow_add, ← Matrix.mulVec_mulVec,
    matrixB_pow_succ_mulVec_genEigenvector, Matrix.mulVec_zero]

private lemma vecNormSq_genEigenvector_zero (n : ℕ) :
    vecNormSq (genEigenvector n ⟨0, Nat.succ_pos n⟩) = (n : ℝ) + 1 := by
  rw [vecNormSq_def, Fin.sum_univ_succ, genEigenvector_zero]; simp only [↓reduceIte,
    Complex.normSq_one]
  have h1 (m : Fin n) : Complex.normSq (genEigenvector n ⟨0, Nat.succ_pos n⟩ m.succ) = 1 := by
    rw [genEigenvector_succ]; simp only [zero_add, pow_one, map_div₀, Complex.normSq_ofReal]
    have hnorm : Complex.normSq (Complex.I + (waveNumParam n m : ℂ)) = (ampParam n m) ^ 2 := by
      rw [Complex.normSq_apply]; simp; linarith [ampParam_sq_sub_waveNumParam_sq n m]
    rw [hnorm, ← sq]; exact div_self (pow_ne_zero 2 (ampParam_pos n m).ne')
  rw [Finset.sum_congr rfl fun m _ ↦ h1 m, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]; ring

private lemma one_sub_two_mul_I_div (n : ℕ) (j : Fin n) :
    1 - 2 * Complex.I / (Complex.I + (waveNumParam n j : ℂ)) =
      Complex.exp (-2 * Complex.I * (thetaParam n j : ℂ)) := by
  let w := Complex.exp (Complex.I * (thetaParam n j : ℂ))
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hIk : Complex.I + (waveNumParam n j : ℂ) = w / (Real.sin (thetaParam n j) : ℂ) :=
    complex_I_add_waveNumParam n j
  have hwinv : Complex.exp (-Complex.I * (thetaParam n j : ℂ)) = w⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hsin : (Real.sin (thetaParam n j) : ℂ) = (w - w⁻¹) / (2 * Complex.I) := by
    have hw_eq : w = Complex.cos (thetaParam n j) + Complex.sin (thetaParam n j) * Complex.I := by
      dsimp only [w]; rw [mul_comm, Complex.exp_mul_I]
    have hwinv_eq : w⁻¹ =
        Complex.cos (thetaParam n j) - Complex.sin (thetaParam n j) * Complex.I := by
      rw [← hwinv, neg_mul, mul_comm Complex.I, ← neg_mul, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg]; ring
    rw [hwinv_eq, hw_eq, Complex.ofReal_sin]; field_simp [Complex.I_ne_zero]; ring
  have hw2 : Complex.exp (-2 * Complex.I * (thetaParam n j : ℂ)) = w⁻¹ ^ 2 := by
    rw [show -2 * Complex.I * (thetaParam n j : ℂ) =
      ((2 : ℕ) : ℂ) * (-Complex.I * (thetaParam n j : ℂ)) by norm_num; ring,
      Complex.exp_nat_mul, hwinv]
  rw [hIk, hsin, hw2]
  field_simp [hw0, Complex.I_ne_zero, show w / ((w - w⁻¹) / (2 * Complex.I)) ≠ 0 from by
    rw [← hsin, ← hIk]; exact complex_I_add_waveNumParam_ne_zero n j]
  ring

private lemma tendsto_finset_sum_local {α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {F : Filter α} {ι : Type*} (s : Finset ι) {f : ι → α → E} {a : ι → E}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) F (nhds (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) F (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simpa [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

public section

/-- Universal asymptotic phase $\lim_{|x|^2+|t|^2 \to \infty} q_j(x,t) / q_{0j}(x,t) =
\mathrm{e}^{-2\mathrm{i}\theta_j}$ for every nonzero vector rational rogue wave ($\mathbf{c} \neq
\mathbf{0}$). -/
theorem vectorRationalRW_tendsto_cw_phase (n : ℕ) {c : Fin (n + 1) → ℂ} (hc : c ≠ 0)
    (j : Fin n) :
    Filter.Tendsto
      (fun p : ℝ × ℝ ↦ vectorRationalRW n c j p.1 p.2 / bgBackground n j p.1 p.2)
      (Filter.comap (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) Filter.atTop)
      (nhds (Complex.exp (-2 * Complex.I * (thetaParam n j : ℂ)))) := by
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (Submodule.eq_top_iff'.mp (genEigenvector_span_eq_top n) c)
  have hS_ne : (Finset.univ.filter (fun ell ↦ β ell ≠ 0)).Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    apply hc; rw [← hβ]; simp [by simpa using h]
  let S := Finset.univ.filter (fun ell ↦ β ell ≠ 0); let ellMax := S.max' hS_ne
  have hβMax : β ellMax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have hleMax : ∀ ell, β ell ≠ 0 → ell ≤ ellMax :=
    fun ell h ↦ Finset.le_max' S ell (Finset.mem_filter.mpr ⟨Finset.mem_univ ell, h⟩)
  let L := ellMax.val; let s0 := genEigenvector n ⟨0, Nat.succ_pos n⟩
  let z : ℝ × ℝ → ℂ := fun p ↦ Complex.I * (p.1 : ℂ) - (p.2 : ℂ)
  let w : ℝ × ℝ → ℂ := fun p ↦ Complex.I * (p.2 : ℂ)
  let cLead : ℝ × ℝ → ℂ := fun p ↦ β ellMax * (-1 : ℂ) ^ L * (z p) ^ L / (Nat.factorial L : ℂ)
  have hLfac : (Nat.factorial L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L)
  have hz_norm : ∀ p : ℝ × ℝ, ‖z p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := fun p ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [z]; ring
  have hw_le_z : ∀ p : ℝ × ℝ, ‖w p‖ ≤ ‖z p‖ := fun p ↦
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [hz_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [w]
      linarith [sq_nonneg p.1])
  let F : Filter (ℝ × ℝ) := Filter.comap (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) Filter.atTop
  have hz_atTop : Filter.Tendsto (fun p : ℝ × ℝ ↦ ‖z p‖) F Filter.atTop :=
    ((Real.tendsto_sqrt_atTop).comp Filter.tendsto_comap).congr fun p ↦ by
      dsimp only [Function.comp_apply]; rw [← hz_norm p, Real.sqrt_sq (norm_nonneg _)]
  have hdiv_z_tendsto : ∀ {k : ℕ}, k < L →
      Filter.Tendsto (fun p : ℝ × ℝ ↦ ‖z p‖ ^ k / ‖z p‖ ^ L) F (nhds 0) := fun {k} hk ↦ by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp hz_atTop)
      (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [hz_atTop.eventually_ge_atTop 1] with p hp
    have hp0 : 0 < ‖z p‖ := lt_of_lt_of_le zero_lt_one hp
    rw [show L = k + 1 + (L - (k + 1)) by omega, pow_add, pow_add, pow_one,
      show ‖z p‖ ^ k / (‖z p‖ ^ k * ‖z p‖ * ‖z p‖ ^ (L - (k + 1))) =
        1 / (‖z p‖ * ‖z p‖ ^ (L - (k + 1))) from by field_simp [hp0.ne'],
      Function.comp_apply, show (‖z p‖)⁻¹ = 1 / (‖z p‖ * 1) from by simp]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (one_le_pow₀ hp) hp0.le)
  have hcLead_ne : ∀ᶠ p in F, cLead p ≠ 0 := by
    filter_upwards [hz_atTop.eventually_ge_atTop 1] with p hp
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hβMax (pow_ne_zero L (by norm_num)))
      (pow_ne_zero L (norm_ne_zero_iff.mp (by linarith)))) hLfac
  have hu_tendsto : ∀ i : Fin (n + 1), Filter.Tendsto (fun p : ℝ × ℝ ↦
      ((matrixA n p.1 p.2).mulVec c i) / cLead p) F (nhds (s0 i)) := fun i ↦ by
    let term : Fin (n + 1) → ℕ → ℕ → ℝ × ℝ → ℂ := fun ell s m p ↦ β ell * (((z p) ^ s *
      (w p) ^ m) / ((2 : ℂ) ^ m * (Nat.factorial s : ℂ) * (Nat.factorial m : ℂ))) *
      (((matrixB n) ^ (s + 2 * m)).mulVec (genEigenvector n ell) i)
    have hdecomp : ∀ p : ℝ × ℝ, (matrixA n p.1 p.2).mulVec c i = ∑ ell : Fin (n + 1),
        ∑ s ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n / 2 + 1), term ell s m p := fun p ↦ by
      rw [← hβ, Matrix.mulVec_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun ell _ ↦ ?_
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, matrixA_def, Matrix.sum_mulVec,
        Finset.sum_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Matrix.sum_mulVec, Finset.sum_apply, Finset.mul_sum]; refine Finset.sum_congr rfl
        fun m _ ↦ ?_; rw [smul_mulVec, Pi.smul_apply, smul_eq_mul]; simp only [term, z, w]; ring
    have hlead : ∀ p : ℝ × ℝ, term ellMax L 0 p = cLead p * s0 i := fun p ↦ by
      simp only [term, pow_zero, mul_one, mul_zero, add_zero, Nat.factorial_zero, Nat.cast_one]
      rw [matrixB_pow_mulVec_genEigenvector, Pi.smul_apply, smul_eq_mul]
      simp [L, cLead, s0]; ring
    have hother : ∀ ell, ∀ s ∈ Finset.range (n + 1), ∀ m ∈ Finset.range (n / 2 + 1),
        (ell, s, m) ≠ (ellMax, L, 0) →
        Filter.Tendsto (fun p : ℝ × ℝ ↦ term ell s m p / cLead p) F (nhds 0) := by
      intro ell s _ m _ hne
      by_cases hkill : β ell = 0 ∨ ell.val < s + 2 * m
      · rcases hkill with hβ0 | hlt
        · exact tendsto_const_nhds.congr fun p ↦ by simp [term, hβ0]
        · exact tendsto_const_nhds.congr fun p ↦ by
            simp [term, matrixB_pow_mulVec_genEigenvector_of_lt n ell hlt]
      · push Not at hkill
        have hell_le : ell.val ≤ L := Fin.le_iff_val_le_val.mp (hleMax ell hkill.1)
        have hlt_deg : s + m < L := by
          rcases Nat.eq_zero_or_pos m with rfl | hm0
          · by_contra hle; exact hne (by
              simp [Fin.ext (by omega : ell.val = ellMax.val), show s = L by omega])
          · omega
        let C0 : ℂ := β ell * (((matrixB n) ^ (s + 2 * m)).mulVec (genEigenvector n ell) i) /
          ((2 : ℂ) ^ m * (Nat.factorial s : ℂ) * (Nat.factorial m : ℂ)) *
          ((Nat.factorial L : ℂ) / (β ellMax * (-1 : ℂ) ^ L))
        have hK := (tendsto_const_nhds (x := ‖C0‖)).mul (hdiv_z_tendsto hlt_deg)
        rw [mul_zero] at hK; rw [tendsto_zero_iff_norm_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hK
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        filter_upwards [hz_atTop.eventually_ge_atTop 1] with p hp
        have hz0 : z p ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        have hc0 : β ellMax * (-1 : ℂ) ^ L ≠ 0 := mul_ne_zero hβMax (pow_ne_zero L (by norm_num))
        rw [show term ell s m p / cLead p = C0 * ((z p) ^ s * (w p) ^ m / (z p) ^ L) from by
            dsimp only [term, cLead, C0]; field_simp [hLfac, hc0, hz0], norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [norm_div, norm_mul, norm_pow, norm_pow, norm_pow, pow_add]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hw_le_z p) m) (by positivity)) (by positivity)
    have hconst : s0 i = ∑ ell : Fin (n + 1), ∑ s ∈ Finset.range (n + 1),
        ∑ m ∈ Finset.range (n / 2 + 1), if (ell, s, m) = (ellMax, L, 0) then s0 i else 0 := by
      rw [Finset.sum_eq_single ellMax (fun ell _ h ↦ Finset.sum_eq_zero fun s _ ↦
          Finset.sum_eq_zero fun m _ ↦ by simp [h]) (fun h ↦ (h (Finset.mem_univ _)).elim),
        Finset.sum_eq_single L (fun s _ h ↦ Finset.sum_eq_zero fun m _ ↦ by simp [h])
          (fun h ↦ (h (Finset.mem_range.mpr ellMax.isLt)).elim), Finset.sum_eq_single 0] <;>
        simp_all
    refine (by
      rw [hconst]; refine tendsto_finset_sum_local _ fun ell _ ↦ tendsto_finset_sum_local _
        fun s hs ↦ tendsto_finset_sum_local _ fun m hm ↦ ?_
      split_ifs with heq
      · rcases Prod.ext_iff.mp heq with ⟨rfl, heq2⟩; rcases Prod.ext_iff.mp heq2 with ⟨rfl, rfl⟩
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hcLead_ne] with p hp; rw [hlead p, mul_div_cancel_left₀ (s0 i) hp]
      · exact hother ell s hs m hm heq : Filter.Tendsto (fun p : ℝ × ℝ ↦
        ∑ ell : Fin (n + 1), ∑ s ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n / 2 + 1),
          term ell s m p / cLead p) F (nhds (s0 i))).congr fun p ↦ by
      rw [hdecomp p]; simp_rw [div_eq_mul_inv, Finset.sum_mul]
  have hnorm_u : Filter.Tendsto (fun p : ℝ × ℝ ↦
      vecNormSq (fun i ↦ ((matrixA n p.1 p.2).mulVec c i) / cLead p)) F (nhds ((n : ℝ) + 1)) := by
    rw [← vecNormSq_genEigenvector_zero n, vecNormSq_def]; simp_rw [vecNormSq_def]
    exact tendsto_finset_sum_local _ fun i _ ↦ (Complex.continuous_normSq.tendsto _).comp
      (hu_tendsto i)
  have hratio : Filter.Tendsto (fun p : ℝ × ℝ ↦ (((matrixA n p.1 p.2).mulVec c j.succ / cLead p) *
      star ((matrixA n p.1 p.2).mulVec c 0 / cLead p)) /
      ((vecNormSq (fun i ↦ ((matrixA n p.1 p.2).mulVec c i) / cLead p) : ℝ) : ℂ)) F
      (nhds ((s0 j.succ * star (s0 0)) / (((n : ℝ) + 1 : ℝ) : ℂ))) :=
    ((hu_tendsto j.succ).mul ((Complex.continuous_conj.tendsto _).comp (hu_tendsto 0))).div
      ((Complex.continuous_ofReal.tendsto _).comp hnorm_u)
      (by exact_mod_cast (by positivity : ((n : ℝ) + 1) ≠ 0))
  have ha0 : (ampParam n j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ampParam_pos n j).ne'
  have hlim : (1 : ℂ) - (2 * Complex.I * ((n : ℂ) + 1) / (ampParam n j : ℂ)) *
      ((s0 j.succ * star (s0 0)) / (((n : ℝ) + 1 : ℝ) : ℂ)) =
      Complex.exp (-2 * Complex.I * (thetaParam n j : ℂ)) := by
    have hn0 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : (n : ℝ) + 1 ≠ 0)
    rw [show s0 0 = 1 from by simp [s0], show s0 j.succ = (ampParam n j : ℂ) /
      (Complex.I + (waveNumParam n j : ℂ)) from by simp [s0], star_one, mul_one,
      ← one_sub_two_mul_I_div n j]; push_cast; field_simp [ha0, hn0]
  rw [← hlim]
  refine ((tendsto_const_nhds (f := F)).sub ((tendsto_const_nhds (f := F)).mul hratio)).congr' ?_
  filter_upwards [hcLead_ne] with p hp; rw [vectorRationalRW_def]; dsimp only
  rw [mul_div_cancel_left₀ _ (by
    rw [bgBackground_def, cwBackground_def]; exact mul_ne_zero ha0 (Complex.exp_ne_zero _))]
  have hnorm_sc : vecNormSq (fun i ↦ ((matrixA n p.1 p.2).mulVec c i) / cLead p) =
      vecNormSq ((matrixA n p.1 p.2).mulVec c) / Complex.normSq (cLead p) := by
    rw [vecNormSq_def, vecNormSq_def]; simp_rw [map_div₀, div_eq_mul_inv, ← Finset.sum_mul]
  have hnorm0 : ((vecNormSq ((matrixA n p.1 p.2).mulVec c) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (vecNormSq_matrixA_mulVec_pos hc p.1 p.2).ne'
  rw [hnorm_sc, Complex.ofReal_div, ← complex_mul_star (cLead p), star_div₀]
  field_simp [hp, star_ne_zero.mpr hp, ha0, hnorm0]

/-- Universal asymptotic amplitude $\lim_{|x|^2+|t|^2 \to \infty} |q_j(x,t)| = a_j$ for every
nonzero vector rational rogue wave ($\mathbf{c} \neq \mathbf{0}$). -/
theorem vectorRationalRW_tendsto_amp (n : ℕ) {c : Fin (n + 1) → ℂ} (hc : c ≠ 0) (j : Fin n) :
    Filter.Tendsto (fun p : ℝ × ℝ ↦ ‖vectorRationalRW n c j p.1 p.2‖)
      (Filter.comap (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) Filter.atTop) (nhds (ampParam n j)) := by
  have hnorm : Filter.Tendsto (fun p : ℝ × ℝ ↦
      ‖vectorRationalRW n c j p.1 p.2 / bgBackground n j p.1 p.2‖)
      (Filter.comap (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) Filter.atTop) (nhds 1) := by
    rw [← show ‖Complex.exp (-2 * Complex.I * (thetaParam n j : ℂ))‖ = 1 from by
      rw [show -2 * Complex.I * (thetaParam n j : ℂ) = ((-2 * thetaParam n j : ℝ) : ℂ) * Complex.I
        by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _]
    exact (continuous_norm.tendsto _).comp (vectorRationalRW_tendsto_cw_phase n hc j)
  have hmul := hnorm.mul_const (ampParam n j); rw [one_mul] at hmul
  refine hmul.congr' ?_; filter_upwards with p
  have hbg_norm : ‖bgBackground n j p.1 p.2‖ = ampParam n j := by
    rw [bgBackground_def, cwBackground_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (ampParam_pos n j).le, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [← hbg_norm, ← norm_mul, div_mul_cancel₀ _
    (by rw [← norm_ne_zero_iff, hbg_norm]; exact (ampParam_pos n j).ne')]

end

end

end Papers.arxiv_2012_15538
