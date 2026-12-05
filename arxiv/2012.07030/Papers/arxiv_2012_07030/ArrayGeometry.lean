module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kangda Zhi, Cunhua Pan, Hong Ren, Kezhi
   Wang, "Statistical CSI-based Design for Reconfigurable Intelligent Surface-aided Massive MIMO
   Systems with Direct Links", arXiv:2012.07030 (v1), https://arxiv.org/abs/2012.07030. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Array Geometry, RIS Configuration Matrix, and USPA LoS Channel Model

This module formalizes the complex Euclidean vector inner product and norm bridges, diagonal RIS
phase-shift configuration matrix, and uniform square planar array (USPA) line-of-sight (LoS)
steering geometry of Kangda Zhi, Cunhua Pan, Hong Ren, and Kezhi Wang, *"Statistical CSI-based
Design for Reconfigurable Intelligent Surface-aided Massive MIMO Systems with Direct Links"*
(`arXiv:2012.07030v1`):

1. **Hermitian inner product and squared Euclidean norm on $\mathbb{C}^d$**: `hermInner` and
   `vecNormSq`, bridged directly to `EuclideanSpace ℂ (Fin d)` via `WithLp.toLp 2`, together with
   polarization, Cauchy–Schwarz, and adjoint matrix-vector identities.
2. **RIS phase-shift configuration matrix**: `risConfigMatrix`
   ($\mathbf{\Phi} = \mathrm{diag}(e^{j\theta_1}, \dots, e^{j\theta_N})$), unitarity
   $\mathbf{\Phi}^H \mathbf{\Phi} = \mathbf{\Phi} \mathbf{\Phi}^H = \mathbf{I}_N$, and inner
   product / norm preservation.
3. **USPA array response, LoS channels, beamforming gain $f_k(\mathbf{\Phi})$, and asymptotic
   orthogonality**: `uspaCoordX`, `uspaCoordY`, `uspaPhase`, `uspaSteeringVec` (Eq. (3)),
   `losUserRisVec` ($\bar{\mathbf{h}}_k$), `rankOneLosMatrix`, `losRisBsMatrix`
   ($\bar{\mathbf{H}}_2$), `losBeamGain` ($f_k(\mathbf{\Phi})$), `uspaPhaseDiff` ($\zeta_n^k$),
   `losBeamGain_risConfigMatrix_eq_sum_exp` (Eq. (11)), and the $N = S^2$ geometric-sum
   factorization and $O(S)$ bound on $\bar{\mathbf{h}}_k^H \bar{\mathbf{h}}_i$.

## Main declarations

- `hermInner`, `vecNormSq`, `hermInner_eq_inner_toLp`, `vecNormSq_eq_norm_sq_toLp`
- `risConfigMatrix`, `risConfigMatrix_conjTranspose_mul_self`, `vecNormSq_risConfigMatrix_mulVec`
- `uspaSteeringVec`, `losUserRisVec`, `losRisBsMatrix`, `losBeamGain`,
  `losBeamGain_risConfigMatrix_eq_sum_exp`, `hermInner_losUserRisVec_sq`,
  `tendsto_norm_sq_hermInner_losUserRisVec_div_atTop`

## Source correspondence

- Section II, lines 110–112: `risConfigMatrix`, `risConfigMatrix_conjTranspose_mul_self`,
  `risConfigMatrix_mul_conjTranspose_self`.
- Section II, Eq. (3) (lines 124–134) & Section III, Eq. (11) (lines 191–195):
  `uspaCoordX`, `uspaCoordY`, `uspaPhase`, `uspaSteeringVec`, `losUserRisVec`, `losRisBsMatrix`,
  `losBeamGain`, `uspaPhaseDiff`, `losBeamGain_risConfigMatrix_eq_sum_exp`.
- Section III, Corollary 4 spatial decay on $N = S^2$: `hermInner_losUserRisVec_sq`,
  `norm_hermInner_losUserRisVec_sq_le`, `tendsto_norm_sq_hermInner_losUserRisVec_div_atTop`.
-/

public section

noncomputable section

open Filter Finset Matrix
open scoped BigOperators InnerProductSpace Matrix Topology

namespace Papers.arxiv_2012_07030

/-! ### 1. Hermitian Inner Product, Euclidean Norm, and `EuclideanSpace` Bridges -/

section HermitianVectorCalculus

variable {d : ℕ}

/-- Hermitian inner product $\mathbf{u}^H \mathbf{v} = \sum_{m=1}^d \overline{u_m} v_m$ on
$\mathbb{C}^d$ (`Fin d → ℂ`), matching `star u ⬝ᵥ v` and the `EuclideanSpace ℂ (Fin d)` inner
product. -/
def hermInner (u v : Fin d → ℂ) : ℂ :=
  dotProduct (star u) v

theorem hermInner_def (u v : Fin d → ℂ) :
    hermInner u v = star u ⬝ᵥ v := by rfl

@[grind =]
theorem hermInner_apply (u v : Fin d → ℂ) :
    hermInner u v = ∑ m : Fin d, star (u m) * v m := by rfl

/-- Canonical bridge between `hermInner u v` and the Mathlib Hilbert-space inner product on
`EuclideanSpace ℂ (Fin d)`. -/
theorem hermInner_eq_inner_toLp (u v : Fin d → ℂ) :
    hermInner u v = ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℂ := by
  rw [EuclideanSpace.inner_toLp_toLp, hermInner_apply, dotProduct]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Pi.star_apply, mul_comm]

/-- Squared Euclidean norm $\lVert \mathbf{u} \rVert^2 = \sum_{m=1}^d \lVert u_m \rVert^2$ on
$\mathbb{C}^d$ (`Fin d → ℂ`). -/
def vecNormSq (u : Fin d → ℂ) : ℝ :=
  ∑ m : Fin d, ‖u m‖ ^ 2

theorem vecNormSq_def (u : Fin d → ℂ) :
    vecNormSq u = ∑ m : Fin d, ‖u m‖ ^ 2 := by rfl

@[grind =]
theorem vecNormSq_apply (u : Fin d → ℂ) :
    vecNormSq u = ∑ m : Fin d, ‖u m‖ ^ 2 := by rfl

/-- Canonical bridge between `vecNormSq u` and the squared norm on `EuclideanSpace ℂ (Fin d)`. -/
theorem vecNormSq_eq_norm_sq_toLp (u : Fin d → ℂ) :
    vecNormSq u = ‖WithLp.toLp 2 u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

/-- The squared Euclidean norm of any complex vector is nonnegative. -/
theorem vecNormSq_nonneg (u : Fin d → ℂ) : 0 ≤ vecNormSq u :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =]
theorem vecNormSq_zero : vecNormSq (0 : Fin d → ℂ) = 0 := by simp [vecNormSq]

@[simp, grind =]
theorem vecNormSq_neg (u : Fin d → ℂ) : vecNormSq (-u) = vecNormSq u := by simp [vecNormSq]

@[simp, grind =]
theorem vecNormSq_smul (c : ℂ) (u : Fin d → ℂ) :
    vecNormSq (c • u) = ‖c‖ ^ 2 * vecNormSq u := by
  simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]

@[grind =]
theorem vecNormSq_real_smul (c : ℝ) (u : Fin d → ℂ) :
    vecNormSq ((c : ℂ) • u) = c ^ 2 * vecNormSq u := by
  rw [vecNormSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

@[simp, grind =]
theorem vecNormSq_single_one (m : Fin d) : vecNormSq (Pi.single m (1 : ℂ)) = 1 := by
  rw [vecNormSq_apply, Finset.sum_eq_single m]
  · simp
  · intro n _ hnm; simp [Pi.single_eq_of_ne hnm]
  · intro hm; exact False.elim (hm (Finset.mem_univ m))

/-- The Hermitian inner product $\mathbf{u}^H \mathbf{u}$ equals `vecNormSq u` coerced to `ℂ`. -/
@[simp, grind =]
theorem hermInner_self_eq_vecNormSq (u : Fin d → ℂ) :
    hermInner u u = (vecNormSq u : ℂ) := by
  simp only [hermInner_apply, vecNormSq_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

@[grind =]
theorem re_hermInner_self (u : Fin d → ℂ) : (hermInner u u).re = vecNormSq u := by
  rw [hermInner_self_eq_vecNormSq, Complex.ofReal_re]

@[simp, grind =]
theorem star_hermInner (u v : Fin d → ℂ) : star (hermInner u v) = hermInner v u := by
  simp only [hermInner_apply, star_sum, star_mul, star_star, mul_comm]

theorem norm_hermInner_comm (u v : Fin d → ℂ) : ‖hermInner u v‖ = ‖hermInner v u‖ := by
  rw [← star_hermInner, norm_star]

theorem re_hermInner_comm (u v : Fin d → ℂ) : (hermInner u v).re = (hermInner v u).re := by
  rw [← star_hermInner, Complex.star_def, Complex.conj_re]

@[simp, grind =]
theorem hermInner_zero_left (v : Fin d → ℂ) : hermInner 0 v = 0 := by simp [hermInner]

@[simp, grind =]
theorem hermInner_zero_right (u : Fin d → ℂ) : hermInner u 0 = 0 := by simp [hermInner]

theorem hermInner_add_left (u₁ u₂ v : Fin d → ℂ) :
    hermInner (u₁ + u₂) v = hermInner u₁ v + hermInner u₂ v := by
  simp [hermInner, star_add, add_dotProduct]

theorem hermInner_add_right (u v₁ v₂ : Fin d → ℂ) :
    hermInner u (v₁ + v₂) = hermInner u v₁ + hermInner u v₂ := by
  simp [hermInner, dotProduct_add]

@[simp, grind =]
theorem hermInner_neg_left (u v : Fin d → ℂ) :
    hermInner (-u) v = -hermInner u v := by
  simp [hermInner]

@[simp, grind =]
theorem hermInner_neg_right (u v : Fin d → ℂ) :
    hermInner u (-v) = -hermInner u v := by
  simp [hermInner]

@[simp, grind =]
theorem hermInner_smul_left (c : ℂ) (u v : Fin d → ℂ) :
    hermInner (c • u) v = star c * hermInner u v := by
  simp only [hermInner_apply, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

@[simp, grind =]
theorem hermInner_smul_right (c : ℂ) (u v : Fin d → ℂ) :
    hermInner u (c • v) = c * hermInner u v := by
  simp only [hermInner_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]

@[simp, grind =]
theorem hermInner_single_one (m : Fin d) (z : Fin d → ℂ) :
    hermInner (Pi.single m 1) z = z m := by
  simp [hermInner_def]

/-- Polarization expansion $\lVert \mathbf{u} + \mathbf{v} \rVert^2 = \lVert \mathbf{u} \rVert^2 +
2 \mathrm{Re}(\mathbf{v}^H \mathbf{u}) + \lVert \mathbf{v} \rVert^2$. -/
theorem vecNormSq_add (u v : Fin d → ℂ) :
    vecNormSq (u + v) = vecNormSq u + 2 * (hermInner v u).re + vecNormSq v := by
  have h := congrArg Complex.re (hermInner_self_eq_vecNormSq (u + v))
  rw [Complex.ofReal_re, hermInner_add_left, hermInner_add_right, hermInner_add_right] at h
  simp only [Complex.add_re, re_hermInner_self] at h
  rw [re_hermInner_comm u v] at h
  linarith

/-- Cauchy–Schwarz inequality $|\mathbf{u}^H \mathbf{v}|^2 \le
\lVert \mathbf{u} \rVert^2 \lVert \mathbf{v} \rVert^2$. -/
theorem norm_sq_hermInner_le (u v : Fin d → ℂ) :
    ‖hermInner u v‖ ^ 2 ≤ vecNormSq u * vecNormSq v := by
  rw [hermInner_eq_inner_toLp, vecNormSq_eq_norm_sq_toLp, vecNormSq_eq_norm_sq_toLp]
  have h := norm_inner_le_norm (𝕜 := ℂ)
    (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin d)) (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin d))
  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2

/-- Adjoint property of `hermInner` with respect to matrix-vector multiplication:
$\mathbf{u}^H (\mathbf{A} \mathbf{v}) = (\mathbf{A}^H \mathbf{u})^H \mathbf{v}$. -/
theorem hermInner_mulVec_right {d₁ d₂ : ℕ} (u : Fin d₁ → ℂ) (A : Matrix (Fin d₁) (Fin d₂) ℂ)
    (v : Fin d₂ → ℂ) :
    hermInner u (A *ᵥ v) = hermInner (Aᴴ *ᵥ u) v := by
  simp only [hermInner_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

/-- Unitary matrix preservation of `hermInner`. -/
theorem hermInner_unitary_mulVec {Φ : Matrix (Fin d) (Fin d) ℂ} (hΦ : Φᴴ * Φ = 1)
    (u v : Fin d → ℂ) :
    hermInner (Φ *ᵥ u) (Φ *ᵥ v) = hermInner u v := by
  rw [hermInner_mulVec_right, Matrix.mulVec_mulVec, hΦ, Matrix.one_mulVec]

/-- Unitary matrix preservation of `vecNormSq`. -/
theorem vecNormSq_unitary_mulVec {Φ : Matrix (Fin d) (Fin d) ℂ} (hΦ : Φᴴ * Φ = 1)
    (u : Fin d → ℂ) :
    vecNormSq (Φ *ᵥ u) = vecNormSq u := by
  have h := congrArg Complex.re (hermInner_self_eq_vecNormSq (Φ *ᵥ u))
  rw [Complex.ofReal_re, hermInner_unitary_mulVec hΦ, hermInner_self_eq_vecNormSq,
    Complex.ofReal_re] at h
  exact h.symm

/-- Conjugate-transpose unitary preservation of `vecNormSq`. -/
theorem vecNormSq_conjTranspose_unitary_mulVec {Φ : Matrix (Fin d) (Fin d) ℂ} (hΦ : Φ * Φᴴ = 1)
    (u : Fin d → ℂ) :
    vecNormSq (Φᴴ *ᵥ u) = vecNormSq u :=
  vecNormSq_unitary_mulVec (Φ := Φᴴ) (by simpa using hΦ) u

end HermitianVectorCalculus

/-! ### 2. RIS Phase-Shift Configuration Matrix -/

section RisConfigMatrix

variable {N : ℕ}

/-- RIS diagonal phase-shift configuration matrix
$\mathbf{\Phi} = \mathrm{diag}(e^{j\theta_1}, e^{j\theta_2}, \dots, e^{j\theta_N}) \in
\mathbb{C}^{N \times N}$ with unit reflection amplitude (Section II, lines 110–112). -/
def risConfigMatrix (θ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun n : Fin N ↦ Complex.exp (Complex.I * (θ n : ℂ)))

theorem risConfigMatrix_def (θ : Fin N → ℝ) :
    risConfigMatrix θ = Matrix.diagonal (fun n : Fin N ↦ Complex.exp (Complex.I * (θ n : ℂ))) := by
  rfl

@[simp, grind =]
theorem risConfigMatrix_apply_same (θ : Fin N → ℝ) (n : Fin N) :
    risConfigMatrix θ n n = Complex.exp (Complex.I * (θ n : ℂ)) := by
  simp [risConfigMatrix]

theorem risConfigMatrix_apply_ne (θ : Fin N → ℝ) {m n : Fin N} (h : m ≠ n) :
    risConfigMatrix θ m n = 0 := by
  simp [risConfigMatrix, h]

/-- Each diagonal entry of $\mathbf{\Phi}$ has unit reflection amplitude $|e^{j\theta_n}| = 1$. -/
@[grind =]
theorem norm_risConfigMatrix_apply_same (θ : Fin N → ℝ) (n : Fin N) :
    ‖risConfigMatrix θ n n‖ = 1 := by
  rw [risConfigMatrix_apply_same, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I (θ n)

@[simp, grind =]
theorem risConfigMatrix_mulVec_apply (θ : Fin N → ℝ) (v : Fin N → ℂ) (n : Fin N) :
    (risConfigMatrix θ *ᵥ v) n = Complex.exp (Complex.I * (θ n : ℂ)) * v n := by
  simp [risConfigMatrix, Matrix.mulVec_diagonal]

private lemma star_exp_I_mul_ofReal (t : ℝ) :
    star (Complex.exp (Complex.I * (t : ℂ))) = Complex.exp (-(Complex.I * (t : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

private lemma star_exp_I_mul_ofReal_mul_self (t : ℝ) :
    star (Complex.exp (Complex.I * (t : ℂ))) * Complex.exp (Complex.I * (t : ℂ)) = 1 := by
  rw [Complex.star_def, Complex.conj_mul', mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I t, Complex.ofReal_one, one_pow]

private lemma exp_I_mul_ofReal_mul_star_self (t : ℝ) :
    Complex.exp (Complex.I * (t : ℂ)) * star (Complex.exp (Complex.I * (t : ℂ))) = 1 := by
  rw [mul_comm, star_exp_I_mul_ofReal_mul_self]

@[simp, grind =]
theorem risConfigMatrix_conjTranspose_mulVec_apply (θ : Fin N → ℝ) (v : Fin N → ℂ) (n : Fin N) :
    ((risConfigMatrix θ)ᴴ *ᵥ v) n = Complex.exp (-(Complex.I * (θ n : ℂ))) * v n := by
  simp [risConfigMatrix, Matrix.diagonal_conjTranspose, Matrix.mulVec_diagonal,
    star_exp_I_mul_ofReal]

/-- Unitarity $\mathbf{\Phi}^H \mathbf{\Phi} = \mathbf{I}_N$ of the RIS configuration matrix. -/
@[simp, grind =]
theorem risConfigMatrix_conjTranspose_mul_self (θ : Fin N → ℝ) :
    (risConfigMatrix θ)ᴴ * risConfigMatrix θ = 1 := by
  rw [risConfigMatrix, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext m n
  by_cases h : m = n
  · subst h
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    exact star_exp_I_mul_ofReal_mul_self (θ m)
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- Unitarity $\mathbf{\Phi} \mathbf{\Phi}^H = \mathbf{I}_N$ of the RIS configuration matrix. -/
@[simp, grind =]
theorem risConfigMatrix_mul_conjTranspose_self (θ : Fin N → ℝ) :
    risConfigMatrix θ * (risConfigMatrix θ)ᴴ = 1 := by
  rw [risConfigMatrix, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext m n
  by_cases h : m = n
  · subst h
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    exact exp_I_mul_ofReal_mul_star_self (θ m)
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- The RIS configuration matrix $\mathbf{\Phi}$ preserves the Hermitian inner product
$(\mathbf{\Phi} \mathbf{u})^H (\mathbf{\Phi} \mathbf{v}) = \mathbf{u}^H \mathbf{v}$. -/
@[simp, grind =]
theorem hermInner_risConfigMatrix_mulVec (θ : Fin N → ℝ) (u v : Fin N → ℂ) :
    hermInner (risConfigMatrix θ *ᵥ u) (risConfigMatrix θ *ᵥ v) = hermInner u v :=
  hermInner_unitary_mulVec (risConfigMatrix_conjTranspose_mul_self θ) u v

/-- The RIS configuration matrix $\mathbf{\Phi}$ preserves the squared Euclidean norm
$\lVert \mathbf{\Phi} \mathbf{u} \rVert^2 = \lVert \mathbf{u} \rVert^2$. -/
@[simp, grind =]
theorem vecNormSq_risConfigMatrix_mulVec (θ : Fin N → ℝ) (u : Fin N → ℂ) :
    vecNormSq (risConfigMatrix θ *ᵥ u) = vecNormSq u :=
  vecNormSq_unitary_mulVec (risConfigMatrix_conjTranspose_mul_self θ) u

end RisConfigMatrix

/-! ### 3. USPA Array Response, LoS Geometry, and Asymptotic Orthogonality -/

section UspaAndLosGeometry

/-- Horizontal USPA grid coordinate $x_n = \lfloor n / \sqrt{X} \rfloor$ for 0-indexed array
element $n \in \{0, \dots, X - 1\}$ (Eq. (3) and Eq. (11)). -/
def uspaCoordX (X : ℕ) (n : Fin X) : ℝ :=
  (⌊(n.val : ℝ) / Real.sqrt (X : ℝ)⌋ : ℝ)

theorem uspaCoordX_def (X : ℕ) (n : Fin X) :
    uspaCoordX X n = (⌊(n.val : ℝ) / Real.sqrt (X : ℝ)⌋ : ℝ) := by rfl

/-- Vertical USPA grid coordinate
$y_n = (n \bmod \sqrt{X}) = n - \lfloor n / \sqrt{X} \rfloor \sqrt{X}$
for 0-indexed array element $n \in \{0, \dots, X - 1\}$ (Eq. (3) and Eq. (11)). -/
def uspaCoordY (X : ℕ) (n : Fin X) : ℝ :=
  (n.val : ℝ) - (⌊(n.val : ℝ) / Real.sqrt (X : ℝ)⌋ : ℝ) * Real.sqrt (X : ℝ)

theorem uspaCoordY_def (X : ℕ) (n : Fin X) :
    uspaCoordY X n = (n.val : ℝ) - (⌊(n.val : ℝ) / Real.sqrt (X : ℝ)⌋ : ℝ) * Real.sqrt (X : ℝ) := by
  rfl

@[simp, grind =]
theorem uspaCoordX_zero {X : ℕ} [NeZero X] :
    uspaCoordX X (0 : Fin X) = 0 := by
  simp [uspaCoordX]

@[simp, grind =]
theorem uspaCoordY_zero {X : ℕ} [NeZero X] :
    uspaCoordY X (0 : Fin X) = 0 := by
  simp [uspaCoordY]

/-- On an $S \times S$ square planar array ($X = S^2$), `uspaCoordX` agrees with natural-number
integer division `n.val / S`. -/
theorem uspaCoordX_sq (S : ℕ) (n : Fin (S ^ 2)) :
    uspaCoordX (S ^ 2) n = ((n.val / S : ℕ) : ℝ) := by
  have hS : 0 < S := by
    by_contra h
    have h0 : S = 0 := Nat.eq_zero_of_not_pos h
    subst h0
    exact Fin.elim0 n
  have hsqrt : Real.sqrt ((S ^ 2 : ℕ) : ℝ) = (S : ℝ) := by
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg S)]
  rw [uspaCoordX, hsqrt]
  have hfl : ⌊(n.val : ℝ) / (S : ℝ)⌋ = (n.val / S : ℕ) := by
    rw [Int.floor_eq_iff]
    have hmod : n.val % S < S := Nat.mod_lt n.val hS
    have hdiv : (n.val : ℝ) = ((n.val / S : ℕ) : ℝ) * (S : ℝ) + ((n.val % S : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod' n.val S).symm
    have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    constructor
    · rw [Int.cast_natCast, le_div_iff₀ hSpos, hdiv]
      linarith [Nat.cast_nonneg (α := ℝ) (n.val % S)]
    · rw [Int.cast_natCast, div_lt_iff₀ hSpos, hdiv]
      have hlt : ((n.val % S : ℕ) : ℝ) < (S : ℝ) := Nat.cast_lt.mpr hmod
      linarith
  rw [hfl, Int.cast_natCast]

/-- On an $S \times S$ square planar array ($X = S^2$), `uspaCoordY` agrees with natural-number
remainder `n.val % S`. -/
theorem uspaCoordY_sq (S : ℕ) (n : Fin (S ^ 2)) :
    uspaCoordY (S ^ 2) n = ((n.val % S : ℕ) : ℝ) := by
  have hsqrt : Real.sqrt ((S ^ 2 : ℕ) : ℝ) = (S : ℝ) := by
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg S)]
  have hx := uspaCoordX_sq S n
  rw [uspaCoordX] at hx
  rw [uspaCoordY, hx, hsqrt]
  have hdiv : ((n.val / S : ℕ) : ℝ) * (S : ℝ) + ((n.val % S : ℕ) : ℝ) = (n.val : ℝ) := by
    exact_mod_cast Nat.div_add_mod' n.val S
  linarith

/-- Spatial phase of element $n$ of an $X$-element USPA (Eq. (3), lines 129–133):
$2\pi \frac{d}{\lambda} (x_n \sin \vartheta^e \sin \vartheta^a + y_n \cos \vartheta^e)$. -/
def uspaPhase (d lam θa θe : ℝ) (X : ℕ) (n : Fin X) : ℝ :=
  2 * Real.pi * (d / lam) *
    (uspaCoordX X n * Real.sin θe * Real.sin θa + uspaCoordY X n * Real.cos θe)

theorem uspaPhase_def (d lam θa θe : ℝ) (X : ℕ) (n : Fin X) :
    uspaPhase d lam θa θe X n =
      2 * Real.pi * (d / lam) *
        (uspaCoordX X n * Real.sin θe * Real.sin θa + uspaCoordY X n * Real.cos θe) := by rfl

@[simp, grind =]
theorem uspaPhase_zero (d lam θa θe : ℝ) {X : ℕ} [NeZero X] :
    uspaPhase d lam θa θe X (0 : Fin X) = 0 := by
  simp [uspaPhase]

/-- Uniform square planar array (USPA) response vector
$\mathbf{a}_X(\vartheta^a, \vartheta^e) \in \mathbb{C}^X$ (Eq. (3), lines 129–133). -/
def uspaSteeringVec (d lam θa θe : ℝ) (X : ℕ) : Fin X → ℂ :=
  fun n ↦ Complex.exp (Complex.I * (uspaPhase d lam θa θe X n : ℂ))

theorem uspaSteeringVec_def (d lam θa θe : ℝ) (X : ℕ) :
    uspaSteeringVec d lam θa θe X =
      fun n ↦ Complex.exp (Complex.I * (uspaPhase d lam θa θe X n : ℂ)) := by rfl

@[grind =]
theorem uspaSteeringVec_apply (d lam θa θe : ℝ) (X : ℕ) (n : Fin X) :
    uspaSteeringVec d lam θa θe X n =
      Complex.exp (Complex.I * (uspaPhase d lam θa θe X n : ℂ)) := by rfl

/-- The first entry ($n = 0$) of the USPA steering vector equals $1$. -/
@[simp, grind =]
theorem uspaSteeringVec_zero (d lam θa θe : ℝ) {X : ℕ} [NeZero X] :
    uspaSteeringVec d lam θa θe X (0 : Fin X) = 1 := by
  simp [uspaSteeringVec]

/-- Every coordinate of `uspaSteeringVec` has unit modulus. -/
@[simp, grind =]
theorem norm_uspaSteeringVec_apply (d lam θa θe : ℝ) (X : ℕ) (n : Fin X) :
    ‖uspaSteeringVec d lam θa θe X n‖ = 1 := by
  rw [uspaSteeringVec_apply, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Any vector in $\mathbb{C}^X$ with unit-modulus entries has squared Euclidean norm equal to
$X$. -/
theorem vecNormSq_of_forall_norm_eq_one {X : ℕ} {u : Fin X → ℂ} (hu : ∀ n : Fin X, ‖u n‖ = 1) :
    vecNormSq u = (X : ℝ) := by
  simp [vecNormSq, hu]

/-- The squared Euclidean norm of $\mathbf{a}_X(\vartheta^a, \vartheta^e)$ is $X$. -/
@[simp, grind =]
theorem vecNormSq_uspaSteeringVec (d lam θa θe : ℝ) (X : ℕ) :
    vecNormSq (uspaSteeringVec d lam θa θe X) = (X : ℝ) :=
  vecNormSq_of_forall_norm_eq_one (norm_uspaSteeringVec_apply d lam θa θe X)

@[grind =]
theorem hermInner_uspaSteeringVec_self (d lam θa θe : ℝ) (X : ℕ) :
    hermInner (uspaSteeringVec d lam θa θe X) (uspaSteeringVec d lam θa θe X) = (X : ℂ) := by
  rw [hermInner_self_eq_vecNormSq, vecNormSq_uspaSteeringVec, Complex.ofReal_natCast]

/-- Deterministic LoS user $k$-to-RIS channel vector
$\bar{\mathbf{h}}_k = \mathbf{a}_N(\varphi_{kr}^a, \varphi_{kr}^e) \in \mathbb{C}^N$
(Section II, line 124). -/
def losUserRisVec (d lam φkra φkre : ℝ) (N : ℕ) : Fin N → ℂ :=
  uspaSteeringVec d lam φkra φkre N

theorem losUserRisVec_def (d lam φkra φkre : ℝ) (N : ℕ) :
    losUserRisVec d lam φkra φkre N = uspaSteeringVec d lam φkra φkre N := by rfl

@[simp, grind =]
theorem losUserRisVec_apply (d lam φkra φkre : ℝ) (N : ℕ) (n : Fin N) :
    losUserRisVec d lam φkra φkre N n = uspaSteeringVec d lam φkra φkre N n := by rfl

@[simp, grind =]
theorem vecNormSq_losUserRisVec (d lam φkra φkre : ℝ) (N : ℕ) :
    vecNormSq (losUserRisVec d lam φkra φkre N) = (N : ℝ) :=
  vecNormSq_uspaSteeringVec d lam φkra φkre N

/-- Rank-one outer-product LoS matrix $\mathbf{a}_M \mathbf{a}_{N,t}^H \in \mathbb{C}^{M \times N}$
with $(m, n)$-entry $[\mathbf{a}_M]_m \overline{[\mathbf{a}_{N,t}]_n}$. -/
def rankOneLosMatrix {M N : ℕ} (aM : Fin M → ℂ) (aNt : Fin N → ℂ) : Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun m n ↦ aM m * star (aNt n)

theorem rankOneLosMatrix_def {M N : ℕ} (aM : Fin M → ℂ) (aNt : Fin N → ℂ) :
    rankOneLosMatrix aM aNt = Matrix.of fun m n ↦ aM m * star (aNt n) := by rfl

@[simp, grind =]
theorem rankOneLosMatrix_apply {M N : ℕ} (aM : Fin M → ℂ) (aNt : Fin N → ℂ)
    (m : Fin M) (n : Fin N) :
    rankOneLosMatrix aM aNt m n = aM m * star (aNt n) := by rfl

/-- Deterministic LoS RIS-to-BS channel matrix
$\bar{\mathbf{H}}_2 = \mathbf{a}_M(\phi_r^a, \phi_r^e) \mathbf{a}_N^H(\varphi_t^a, \varphi_t^e)
\in \mathbb{C}^{M \times N}$ (Section II, line 124). -/
def losRisBsMatrix (d lam φra φre φta φte : ℝ) (M N : ℕ) : Matrix (Fin M) (Fin N) ℂ :=
  rankOneLosMatrix (uspaSteeringVec d lam φra φre M) (uspaSteeringVec d lam φta φte N)

theorem losRisBsMatrix_def (d lam φra φre φta φte : ℝ) (M N : ℕ) :
    losRisBsMatrix d lam φra φre φta φte M N =
      rankOneLosMatrix (uspaSteeringVec d lam φra φre M) (uspaSteeringVec d lam φta φte N) := by
  rfl

/-- Action of the rank-one LoS matrix $\bar{\mathbf{H}}_2 = \mathbf{a}_M \mathbf{a}_{N,t}^H$ on a
vector $\mathbf{v} \in \mathbb{C}^N$. -/
@[simp, grind =]
theorem rankOneLosMatrix_mulVec {M N : ℕ} (aM : Fin M → ℂ) (aNt v : Fin N → ℂ) :
    rankOneLosMatrix aM aNt *ᵥ v = hermInner aNt v • aM := by
  ext m
  simp only [Matrix.mulVec, dotProduct, rankOneLosMatrix_apply, Pi.smul_apply, smul_eq_mul,
    hermInner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ by ring

@[grind =]
theorem hermInner_rankOneLosMatrix_mulVec {M N : ℕ} (aM : Fin M → ℂ) (aNt u v : Fin N → ℂ) :
    hermInner (rankOneLosMatrix aM aNt *ᵥ u) (rankOneLosMatrix aM aNt *ᵥ v) =
      (vecNormSq aM : ℂ) * star (hermInner aNt u) * hermInner aNt v := by
  rw [rankOneLosMatrix_mulVec, rankOneLosMatrix_mulVec, hermInner_smul_left, hermInner_smul_right,
    hermInner_self_eq_vecNormSq]
  ring

@[grind =]
theorem vecNormSq_rankOneLosMatrix_mulVec {M N : ℕ} (aM : Fin M → ℂ) (aNt v : Fin N → ℂ) :
    vecNormSq (rankOneLosMatrix aM aNt *ᵥ v) = vecNormSq aM * ‖hermInner aNt v‖ ^ 2 := by
  rw [rankOneLosMatrix_mulVec, vecNormSq_smul, mul_comm]

/-- LoS RIS beamforming alignment function
$f_k(\mathbf{\Phi}) \triangleq
\mathbf{a}_N^H(\varphi_t^a, \varphi_t^e) \mathbf{\Phi} \bar{\mathbf{h}}_k$
defined in Theorem 1 (Section III, line 191). -/
def losBeamGain {N : ℕ} (aNt hbark : Fin N → ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  hermInner aNt (Φ *ᵥ hbark)

theorem losBeamGain_def {N : ℕ} (aNt hbark : Fin N → ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ) :
    losBeamGain aNt hbark Φ = hermInner aNt (Φ *ᵥ hbark) := by rfl

theorem losBeamGain_eq_hermInner_conjTranspose {N : ℕ} (aNt hbark : Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) :
    losBeamGain aNt hbark Φ = hermInner (Φᴴ *ᵥ aNt) hbark :=
  hermInner_mulVec_right aNt Φ hbark

@[simp, grind =]
theorem losBeamGain_risConfigMatrix_apply {N : ℕ} (aNt hbark : Fin N → ℂ) (θ : Fin N → ℝ) :
    losBeamGain aNt hbark (risConfigMatrix θ) =
      ∑ n : Fin N, star (aNt n) * Complex.exp (Complex.I * (θ n : ℂ)) * hbark n := by
  simp only [losBeamGain, hermInner_apply, risConfigMatrix_mulVec_apply, mul_assoc]

/-- Spatial phase difference $\zeta_n^k$ of RIS element $n$ for user $k$ in Eq. (11)
(Section III, lines 192–195). -/
def uspaPhaseDiff (d lam φkra φkre φta φte : ℝ) (N : ℕ) (n : Fin N) : ℝ :=
  2 * Real.pi * (d / lam) *
    (uspaCoordX N n * (Real.sin φkre * Real.sin φkra - Real.sin φte * Real.sin φta) +
      uspaCoordY N n * (Real.cos φkre - Real.cos φte))

theorem uspaPhaseDiff_def (d lam φkra φkre φta φte : ℝ) (N : ℕ) (n : Fin N) :
    uspaPhaseDiff d lam φkra φkre φta φte N n =
      2 * Real.pi * (d / lam) *
        (uspaCoordX N n * (Real.sin φkre * Real.sin φkra - Real.sin φte * Real.sin φta) +
          uspaCoordY N n * (Real.cos φkre - Real.cos φte)) := by rfl

theorem uspaPhaseDiff_eq_sub (d lam φkra φkre φta φte : ℝ) (N : ℕ) (n : Fin N) :
    uspaPhaseDiff d lam φkra φkre φta φte N n =
      uspaPhase d lam φkra φkre N n - uspaPhase d lam φta φte N n := by
  simp only [uspaPhaseDiff, uspaPhase]
  ring

/-- **Trigonometric Sum Expansion of $f_k(\mathbf{\Phi})$ (Theorem 1, line 191 & Eq. (11))**:
$$f_k(\mathbf{\Phi}) = \mathbf{a}_N^H(\varphi_t^a, \varphi_t^e) \mathbf{\Phi} \bar{\mathbf{h}}_k =
\sum_{n=1}^N e^{j(\zeta_n^k + \theta_n)}.$$ -/
theorem losBeamGain_risConfigMatrix_eq_sum_exp (d lam φkra φkre φta φte : ℝ) (N : ℕ)
    (θ : Fin N → ℝ) :
    losBeamGain (uspaSteeringVec d lam φta φte N) (losUserRisVec d lam φkra φkre N)
        (risConfigMatrix θ) =
      ∑ n : Fin N, Complex.exp
        (Complex.I * ((uspaPhaseDiff d lam φkra φkre φta φte N n + θ n : ℝ) : ℂ)) := by
  rw [losBeamGain_risConfigMatrix_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [uspaSteeringVec_apply, losUserRisVec, Complex.star_def, ← Complex.exp_conj,
    map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, ← Complex.exp_add,
    uspaPhaseDiff_eq_sub, Complex.ofReal_add, Complex.ofReal_sub]
  congr 1
  ring

/-- Upper bound $|f_k(\mathbf{\Phi})| \le N$ for unit-modulus steering vectors. -/
theorem norm_losBeamGain_risConfigMatrix_le {N : ℕ} {aNt hbark : Fin N → ℂ}
    (ha : ∀ n : Fin N, ‖aNt n‖ = 1) (hh : ∀ n : Fin N, ‖hbark n‖ = 1) (θ : Fin N → ℝ) :
    ‖losBeamGain aNt hbark (risConfigMatrix θ)‖ ≤ (N : ℝ) := by
  rw [losBeamGain_risConfigMatrix_apply]
  calc ‖∑ n : Fin N, star (aNt n) * Complex.exp (Complex.I * (θ n : ℂ)) * hbark n‖
      ≤ ∑ n : Fin N, ‖star (aNt n) * Complex.exp (Complex.I * (θ n : ℂ)) * hbark n‖ :=
        norm_sum_le _ _
    _ = ∑ _n : Fin N, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [norm_mul, norm_mul, norm_star, ha n, hh n, mul_comm Complex.I,
          Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
    _ = (N : ℝ) := by simp

/-- Coherent phase alignment $\theta_n = -\zeta_n^k$ attains $f_k(\mathbf{\Phi}) = N$. -/
theorem losBeamGain_risConfigMatrix_aligned (d lam φkra φkre φta φte : ℝ) (N : ℕ) :
    losBeamGain (uspaSteeringVec d lam φta φte N) (losUserRisVec d lam φkra φkre N)
        (risConfigMatrix (fun n ↦ -uspaPhaseDiff d lam φkra φkre φta φte N n)) =
      (N : ℂ) := by
  rw [losBeamGain_risConfigMatrix_eq_sum_exp]
  simp

private def sqGridEquiv (S : ℕ) : Fin S × Fin S ≃ Fin (S ^ 2) where
  toFun p := ⟨p.1.val * S + p.2.val, by
    calc p.1.val * S + p.2.val
        < p.1.val * S + S := Nat.add_lt_add_left p.2.isLt _
      _ = (p.1.val + 1) * S := by ring
      _ ≤ S * S := Nat.mul_le_mul_right S p.1.isLt
      _ = S ^ 2 := by ring⟩
  invFun n :=
    have hS : 0 < S := by
      by_contra h
      have h0 : S = 0 := Nat.eq_zero_of_not_pos h
      subst h0
      exact Fin.elim0 n
    (⟨n.val / S, (Nat.div_lt_iff_lt_mul hS).mpr (by simpa [pow_two] using n.isLt)⟩,
     ⟨n.val % S, Nat.mod_lt n.val hS⟩)
  left_inv p := by
    ext
    · simp only
      have : (p.1.val * S + p.2.val) / S = p.1.val := by
        rw [add_comm, Nat.add_mul_div_right _ _ (lt_of_le_of_lt (Nat.zero_le _) p.2.isLt),
          Nat.div_eq_of_lt p.2.isLt, zero_add]
      exact this
    · simp only
      have : (p.1.val * S + p.2.val) % S = p.2.val := by
        rw [Nat.mul_add_mod_of_lt p.2.isLt]
      exact this
  right_inv n := by
    ext
    simp only
    exact Nat.div_add_mod' n.val S

/-- **USPA Square-Array LoS Inner-Product Factorization ($N = S^2$)**:
On an $S \times S$ USPA, the Hermitian inner product $\bar{\mathbf{h}}_1^H \bar{\mathbf{h}}_2$
between two LoS steering vectors factors into the product of two 1D geometric sums in the
horizontal and vertical spatial frequencies. -/
theorem hermInner_losUserRisVec_sq (S : ℕ) (d lam φ1a φ1e φ2a φ2e : ℝ) :
    hermInner (losUserRisVec d lam φ1a φ1e (S ^ 2)) (losUserRisVec d lam φ2a φ2e (S ^ 2)) =
      (∑ x : Fin S, (Complex.exp (Complex.I * ((2 * Real.pi * (d / lam) *
          (Real.sin φ2e * Real.sin φ2a - Real.sin φ1e * Real.sin φ1a) : ℝ) : ℂ))) ^ x.val) *
        (∑ y : Fin S, (Complex.exp (Complex.I * ((2 * Real.pi * (d / lam) *
          (Real.cos φ2e - Real.cos φ1e) : ℝ) : ℂ))) ^ y.val) := by
  let Δx : ℝ :=
    2 * Real.pi * (d / lam) * (Real.sin φ2e * Real.sin φ2a - Real.sin φ1e * Real.sin φ1a)
  let Δy : ℝ := 2 * Real.pi * (d / lam) * (Real.cos φ2e - Real.cos φ1e)
  have hterm (n : Fin (S ^ 2)) :
      star (losUserRisVec d lam φ1a φ1e (S ^ 2) n) * losUserRisVec d lam φ2a φ2e (S ^ 2) n =
        (Complex.exp (Complex.I * (Δx : ℂ))) ^ (n.val / S) *
          (Complex.exp (Complex.I * (Δy : ℂ))) ^ (n.val % S) := by
    simp only [losUserRisVec_apply, uspaSteeringVec_apply, uspaPhase_def,
      uspaCoordX_sq, uspaCoordY_sq, Complex.star_def, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal, neg_mul, ← Complex.exp_add]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    dsimp only [Δx, Δy]
    push_cast
    ring
  rw [hermInner_apply]
  simp_rw [hterm]
  rw [← Fintype.sum_equiv (sqGridEquiv S)
    (fun p : Fin S × Fin S ↦
      (Complex.exp (Complex.I * (Δx : ℂ))) ^ ((sqGridEquiv S p).val / S) *
        (Complex.exp (Complex.I * (Δy : ℂ))) ^ ((sqGridEquiv S p).val % S))
    (fun n : Fin (S ^ 2) ↦
      (Complex.exp (Complex.I * (Δx : ℂ))) ^ (n.val / S) *
        (Complex.exp (Complex.I * (Δy : ℂ))) ^ (n.val % S))
    (fun _ ↦ rfl)]
  have hprod (p : Fin S × Fin S) :
      ((sqGridEquiv S p).val / S = p.1.val) ∧ ((sqGridEquiv S p).val % S = p.2.val) := by
    have hS : 0 < S := lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
    change (p.1.val * S + p.2.val) / S = p.1.val ∧ (p.1.val * S + p.2.val) % S = p.2.val
    constructor
    · rw [add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt p.2.isLt, zero_add]
    · exact Nat.mul_add_mod_of_lt p.2.isLt
  have hrew : (∑ p : Fin S × Fin S,
      (Complex.exp (Complex.I * (Δx : ℂ))) ^ ((sqGridEquiv S p).val / S) *
        (Complex.exp (Complex.I * (Δy : ℂ))) ^ ((sqGridEquiv S p).val % S)) =
      ∑ p : Fin S × Fin S,
        (Complex.exp (Complex.I * (Δx : ℂ))) ^ p.1.val *
          (Complex.exp (Complex.I * (Δy : ℂ))) ^ p.2.val :=
    Finset.sum_congr rfl fun p _ ↦ by rw [(hprod p).1, (hprod p).2]
  rw [hrew, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]

private lemma norm_geom_sum_fin_le_of_norm_eq_one (S : ℕ) {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    ‖∑ x : Fin S, z ^ x.val‖ ≤ 2 / ‖z - 1‖ := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ z ^ k)]
  have hmul := congrArg norm (geom_sum_mul z S)
  rw [norm_mul] at hmul
  have hz1pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
  rw [le_div_iff₀ hz1pos, hmul]
  calc ‖z ^ S - 1‖
      ≤ ‖z ^ S‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = ‖z‖ ^ S + 1 := by simp
    _ = 2 := by rw [hz, one_pow]; norm_num

private lemma norm_geom_sum_fin_le_nat (S : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖∑ x : Fin S, z ^ x.val‖ ≤ (S : ℝ) := by
  calc ‖∑ x : Fin S, z ^ x.val‖
      ≤ ∑ x : Fin S, ‖z ^ x.val‖ := norm_sum_le _ _
    _ = ∑ _x : Fin S, (1 : ℝ) := by simp [norm_pow, hz]
    _ = (S : ℝ) := by simp

/-- **$O(S)$ Geometric Bound on Distinct-Frequency USPA LoS Inner Products ($N = S^2$)**:
Whenever two USPA LoS steering vectors differ in either their horizontal or vertical spatial
frequency factor modulo $2\pi$, there exists a constant $C \ge 0$ independent of $S$ such that
$\lvert \bar{\mathbf{h}}_1^H \bar{\mathbf{h}}_2 \rvert \le C \cdot S$ for all $S$. -/
theorem norm_hermInner_losUserRisVec_sq_le (d lam φ1a φ1e φ2a φ2e : ℝ)
    (hdiff :
      Complex.exp (Complex.I * ((2 * Real.pi * (d / lam) *
        (Real.sin φ2e * Real.sin φ2a - Real.sin φ1e * Real.sin φ1a) : ℝ) : ℂ)) ≠ 1 ∨
      Complex.exp (Complex.I * ((2 * Real.pi * (d / lam) *
        (Real.cos φ2e - Real.cos φ1e) : ℝ) : ℂ)) ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : ℕ,
      ‖hermInner (losUserRisVec d lam φ1a φ1e (S ^ 2))
        (losUserRisVec d lam φ2a φ2e (S ^ 2))‖ ≤ C * (S : ℝ) := by
  let zx : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * (d / lam) *
    (Real.sin φ2e * Real.sin φ2a - Real.sin φ1e * Real.sin φ1a) : ℝ) : ℂ))
  let zy : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * (d / lam) *
    (Real.cos φ2e - Real.cos φ1e) : ℝ) : ℂ))
  have hzx : ‖zx‖ = 1 := by dsimp only [zx]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hzy : ‖zy‖ = 1 := by dsimp only [zy]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  rcases hdiff with hzx1 | hzy1
  · refine ⟨2 / ‖zx - 1‖, by positivity, fun S ↦ ?_⟩
    rw [hermInner_losUserRisVec_sq, norm_mul]
    exact mul_le_mul (norm_geom_sum_fin_le_of_norm_eq_one S hzx hzx1)
      (norm_geom_sum_fin_le_nat S hzy) (norm_nonneg _) (by positivity)
  · refine ⟨2 / ‖zy - 1‖, by positivity, fun S ↦ ?_⟩
    rw [hermInner_losUserRisVec_sq, norm_mul, mul_comm (2 / ‖zy - 1‖)]
    exact mul_le_mul (norm_geom_sum_fin_le_nat S hzx)
      (norm_geom_sum_fin_le_of_norm_eq_one S hzy hzy1) (norm_nonneg _) (Nat.cast_nonneg S)

/-- **Asymptotic Spatial Decorrelation of USPA LoS Steering Vectors ($N = S^2 \to \infty$)**:
For two users with distinct spatial frequencies modulo $2\pi$,
$\lvert \bar{\mathbf{h}}_1^H \bar{\mathbf{h}}_2 \rvert^2 / (S^2)^2 \to 0$ as $S \to \infty$. -/
theorem tendsto_norm_sq_hermInner_losUserRisVec_div_atTop (d lam φ1a φ1e φ2a φ2e : ℝ)
    (hdiff :
      Complex.exp (Complex.I * ((2 * Real.pi * (d / lam) *
        (Real.sin φ2e * Real.sin φ2a - Real.sin φ1e * Real.sin φ1a) : ℝ) : ℂ)) ≠ 1 ∨
      Complex.exp (Complex.I * ((2 * Real.pi * (d / lam) *
        (Real.cos φ2e - Real.cos φ1e) : ℝ) : ℂ)) ≠ 1) :
    Tendsto (fun S : ℕ ↦
        ‖hermInner (losUserRisVec d lam φ1a φ1e (S ^ 2))
          (losUserRisVec d lam φ2a φ2e (S ^ 2))‖ ^ 2 / (((S ^ 2 : ℕ) : ℝ) ^ 2))
      atTop (nhds 0) := by
  obtain ⟨C, hC0, hle⟩ := norm_hermInner_losUserRisVec_sq_le d lam φ1a φ1e φ2a φ2e hdiff
  have hinv : Tendsto (fun S : ℕ ↦ C ^ 2 * ((S : ℝ)⁻¹) ^ 2) atTop (nhds (C ^ 2 * 0 ^ 2)) :=
    tendsto_const_nhds.mul ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).pow 2)
  rw [zero_pow two_ne_zero, mul_zero] at hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with S hS
  have hSne : (S : ℝ) ≠ 0 := (Nat.cast_pos.mpr hS).ne'
  have hb := pow_le_pow_left₀ (norm_nonneg _) (hle S) 2
  calc ‖hermInner (losUserRisVec d lam φ1a φ1e (S ^ 2))
        (losUserRisVec d lam φ2a φ2e (S ^ 2))‖ ^ 2 / (((S ^ 2 : ℕ) : ℝ) ^ 2)
      ≤ (C * (S : ℝ)) ^ 2 / (((S ^ 2 : ℕ) : ℝ) ^ 2) := div_le_div_of_nonneg_right hb (sq_nonneg _)
    _ = C ^ 2 * ((S : ℝ)⁻¹) ^ 2 := by rw [Nat.cast_pow]; field_simp

end UspaAndLosGeometry

end Papers.arxiv_2012_07030
