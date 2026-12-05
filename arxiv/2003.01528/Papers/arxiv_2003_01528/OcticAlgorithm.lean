module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Crass, "Solving the octic by
   iteration in six dimensions", arXiv:2003.01528v1, https://arxiv.org/abs/2003.01528v1.
   Original paper copyright (c) 2020 Scott Crass, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Basic
public import Papers.arxiv_2003_01528.ParametrizedInvariants
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Conjugacy of $g_K$ and the Octic-Solving Algorithm

Formalizes Sections 4.6–4.8 (`solve.tex:393-602`) of Scott Crass,
*Solving the octic by iteration in six dimensions* (`arXiv:2003.01528v1`), under standard Lean
axioms.

## Main declarations

- `repose`, `revGrad_comp_mulVec`, `matrixTK`, `gKMap`, `gKMap_smul_right`,
  `g4MapU_tauMap_eq_conj_gKMap`: matrix repose $A^r = R_n A^T R_n$, reversed gradient chain rule,
  $T_K = \Phi_2(v)^{-9} \tau_v^r \tau_v$, degree-$4$ homogeneity, and exact conjugacy between
  $g_4(\tau_v w)$ and $\tau_v g_K(w)$.
- `quadFormX`, `quadFormQ`, `selectorFormG`, `selectorFormG_point8`, `gammaVSelector`,
  `gammaKSelector`, `rootSelectorJ`, `rootSelectorJ_at_preimage_point8`,
  `solve_octic_from_eight_point`, `solve_octic_from_gK_orbit`, `solve_octic_nonvacuous`:
  root-selection forms $G_k(u)$, $\Gamma_v(w)$, $\Gamma_K(w)$,
  $J_K(w) = -\Gamma_K(w) / (48 \Phi_{2_K}(w))$, the end-to-end octic solution theorem from
  $8$-point preimages and $g_K$-orbits, and a joint non-vacuity witness.
- `erratum_solve_phi1_conj`, `erratum_solve_gK_coeff`, `erratum_solve_alpha_sign`: explicit
  counterexamples documenting the three printed typos in Sections 4.6–4.7.

## Source correspondence

- `solve.tex:393-504`: `repose`–`g4MapU_tauMap_eq_conj_gKMap`.
- `solve.tex:506-602`: `quadFormX`–`solve_octic_nonvacuous`.

## Formalization Notes

- `solve.tex:445`: prints $\nabla_w^r \Phi_{3_K}(w)$ in the formula for
  $\tau_v^{-1}\phi_1(\tau_v w)$ instead of $\nabla_w^r \Phi_{2_K}(w)$ (`phiMap_one_tauMap`,
  `erratum_solve_phi1_conj`).
- `solve.tex:477-481, 492, 498`: prints $-\frac{8}{4} = -2$ for the scalar factor in $\phi_4(u)$
  instead of $-\frac{8}{5}$ (`eq_equiv`), yielding coefficient $21$ instead of $\frac{84}{5}$ on
  $\nabla_w^r \Phi_{5_K}(w)$ in $g_K(w)$ (`phiMap_four_tauMap`, `g4MapU_tauMap_eq_conj_gKMap`,
  `erratum_solve_gK_coeff`).
- `solve.tex:552, 568-569`: prints $\alpha = \Phi_2(p^8_k) / G_k(p^8_k) = +1/48$ instead of
  $-1/48$ (`selectorFormG_point8`, `erratum_solve_alpha_sign`).
-/

namespace Papers.arxiv_2003_01528

open Matrix
open scoped Matrix

public section

noncomputable section

/-! ### Section 4.6: Repose $A^r$, $T_K$, and conjugacy $g_4(\tau_v w) \sim \tau_v g_K(w)$
(`solve.tex:393-504`) -/

/-- The repose $A^r = R_n A^T R_n$ of an $n \times n$ matrix $A$ (`solve.tex:406-413`). -/
def repose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  revId n * A.transpose * revId n

theorem repose_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    repose A = revId n * A.transpose * revId n := by
  simp [repose]

@[simp]
theorem repose_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    repose A i j = A j.rev i.rev := by
  simp only [repose_def, Matrix.mul_apply, revId_apply, Matrix.transpose_apply]
  rw [Finset.sum_eq_single j.rev]
  · rw [Finset.sum_eq_single i.rev]
    · simp
    · intro l _ hl; simp [hl.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ _))
  · intro k _ hk
    have hkj : k.rev ≠ j := fun h ↦ hk (by rw [← h, Fin.rev_rev])
    simp [hkj]
  · intro hj; exact False.elim (hj (Finset.mem_univ _))

@[simp]
theorem repose_one {n : ℕ} : repose (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext i j
  simp only [repose_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hrev : j.rev ≠ i.rev := fun h ↦ hij (Fin.rev_inj.mp h.symm)
    simp [hij, hrev]

private theorem revId_sq' (n : ℕ) : revId n * revId n = 1 := by
  ext i j
  simp only [Matrix.mul_apply, revId_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single j.rev]
  · simp only [↓reduceIte, Fin.rev_rev, mul_one]
    by_cases hij : i = j <;> simp [hij]
  · intro k _ hk
    by_cases hkj : k.rev = j
    · exact False.elim (hk (by rw [← hkj, Fin.rev_rev]))
    · simp [hkj]
  · intro hi; exact False.elim (hi (Finset.mem_univ _))

theorem repose_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    repose (A * B) = repose B * repose A := by
  simp only [repose_def, Matrix.transpose_mul]
  calc revId n * (B.transpose * A.transpose) * revId n
      = revId n * B.transpose * (revId n * revId n) * A.transpose * revId n := by
          rw [revId_sq', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = revId n * B.transpose * revId n * (revId n * A.transpose * revId n) := by
          simp only [Matrix.mul_assoc]

theorem repose_mul_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A.det) :
    repose A * repose A⁻¹ = 1 := by
  rw [← repose_mul, Matrix.nonsing_inv_mul A hA, repose_one]

theorem repose_inv_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A.det) :
    repose A⁻¹ * repose A = 1 := by
  rw [← repose_mul, Matrix.mul_nonsing_inv A hA, repose_one]

theorem det_repose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (repose A).det = A.det := by
  simp only [repose_def, Matrix.det_mul, Matrix.det_transpose]
  have hrev2 : (revId n).det * (revId n).det = 1 := by
    rw [← Matrix.det_mul, revId_sq', Matrix.det_one]
  calc (revId n).det * A.det * (revId n).det
      = ((revId n).det * (revId n).det) * A.det := by ring
    _ = A.det := by rw [hrev2, one_mul]

/-- Reversed-gradient coordinate transformation (`solve.tex:415-420`): for $x = A y$ and
$F(y) = \tilde{F}(A y)$, $\nabla_y^r F(y) = A^r \nabla_x^r \tilde{F}(A y)$. -/
theorem revGrad_comp_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {Ftilde : (Fin n → ℂ) → ℂ} (hFd : Differentiable ℂ Ftilde) (y : Fin n → ℂ) :
    revGrad (fun z ↦ Ftilde (A.mulVec z)) y =
      (repose A).mulVec (revGrad Ftilde (A.mulVec y)) := by
  ext i
  rw [revGrad_apply, partialDeriv_comp_mulVec' A hFd i.rev y, Matrix.mulVec, dotProduct]
  refine Fintype.sum_bijective Fin.rev Fin.rev_bijective _ _ fun k ↦ ?_
  simp [repose_apply, revGrad_apply]

private theorem repose_permMatrixU_mul_self (σ : Equiv.Perm (Fin 8)) :
    repose (permMatrixU σ) * permMatrixU σ = 1 := by
  have hrev7 : revId 7 = revId7 := revId_seven_eq_revId7
  have hHt : matrixH.transpose = matrixH.conjTranspose * revId7 := by
    have h1 := congr_arg Matrix.conjTranspose conj_matrixH_eq
    have hmap : (matrixH.map star).conjTranspose = matrixH.transpose := by
      ext i j; simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.transpose_apply,
        star_star]
    have hrev_ct : revId7.conjTranspose = revId7 := by
      ext i j; simp only [Matrix.conjTranspose_apply, revId7_apply]
      fin_cases i <;> fin_cases j <;> simp
    rw [hmap, Matrix.conjTranspose_mul, hrev_ct] at h1
    exact h1
  have hHct_t : matrixH.conjTranspose.transpose = revId7 * matrixH := by
    have hmap : matrixH.conjTranspose.transpose = matrixH.map star := by
      ext i j; simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.map_apply]
    rw [hmap, conj_matrixH_eq]
  have hPt : (permMatrix8 σ).transpose = permMatrix8 σ⁻¹ := by
    rw [permMatrix8_inv]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.star_apply, permMatrix8_apply]
    by_cases h : σ⁻¹ j = i <;> simp [h]
  have hrep : repose (permMatrixU σ) = permMatrixU σ⁻¹ := by
    rw [repose_def, permMatrixU_def, permMatrixU_def, hrev7,
      Matrix.transpose_mul, Matrix.transpose_mul, hHct_t, hPt, hHt]
    calc revId7 * (revId7 * matrixH * (permMatrix8 σ⁻¹ * (matrixH.conjTranspose * revId7))) * revId7
        = (revId7 * revId7) * matrixH * permMatrix8 σ⁻¹ * matrixH.conjTranspose *
            (revId7 * revId7) := by
          simp only [Matrix.mul_assoc]
      _ = matrixH * permMatrix8 σ⁻¹ * matrixH.conjTranspose := by
          rw [revId7_sq, Matrix.one_mul, Matrix.mul_one]
  rw [hrep, permMatrixU_inv_mul]

/-- The $\mathcal{S}_8$-invariant matrix $T_K = \Phi_2(v)^{-9} \tau_v^r \tau_v$
(Equation (4.7), `solve.tex:451-458`). -/
def matrixTK (v : Fin 7 → ℂ) : Matrix (Fin 7) (Fin 7) ℂ :=
  (1 / phiInv 2 v ^ 9) • (repose (tauMatrix v) * tauMatrix v)

theorem matrixTK_def (v : Fin 7 → ℂ) :
    matrixTK v = (1 / phiInv 2 v ^ 9) • (repose (tauMatrix v) * tauMatrix v) := by
  simp [matrixTK]

@[simp]
theorem matrixTK_apply (v : Fin 7 → ℂ) (i j : Fin 7) :
    matrixTK v i j = (1 / phiInv 2 v ^ 9) * (repose (tauMatrix v) * tauMatrix v) i j := by
  simp [matrixTK]

theorem matrixTK_permMatrixU (σ : Equiv.Perm (Fin 8)) (v : Fin 7 → ℂ) :
    matrixTK ((permMatrixU σ).mulVec v) = matrixTK v := by
  simp only [matrixTK_def, tauMatrix_permMatrixU, phiInv_permMatrixU, repose_mul]
  have hassoc : repose (tauMatrix v) * repose (permMatrixU σ) * (permMatrixU σ * tauMatrix v) =
      repose (tauMatrix v) * ((repose (permMatrixU σ) * permMatrixU σ) * tauMatrix v) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, repose_permMatrixU_mul_self, Matrix.one_mul]

theorem matrixTK_smul {c : ℂ} (hc : c ≠ 0) (v : Fin 7 → ℂ) :
    matrixTK (c • v) = matrixTK v := by
  have hrep : repose (tauMatrix (c • v)) = c ^ 9 • repose (tauMatrix v) := by
    ext i j; simp [repose_apply, tauMatrix_smul]
  rw [matrixTK_def, hrep, tauMatrix_smul, phiInv_smul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, smul_smul, matrixTK_def]
  congr 1
  have hc18 : c ^ 18 ≠ 0 := pow_ne_zero 18 hc
  rw [mul_assoc]
  calc (1 / (c ^ 2 * phiInv 2 v) ^ 9) * (c ^ 9 * c ^ 9)
      = (c ^ 18 * 1) / (c ^ 18 * phiInv 2 v ^ 9) := by ring
    _ = 1 / phiInv 2 v ^ 9 := mul_div_mul_left _ _ hc18

theorem det_matrixTK (v : Fin 7 → ℂ) : (matrixTK v).det = tK v := by
  simp only [matrixTK_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, det_repose, tK_apply]
  ring

theorem isUnit_det_matrixTK {v : Fin 7 → ℂ} (h2 : phiInv 2 v ≠ 0)
    (htau : (tauMatrix v).det ≠ 0) : IsUnit (matrixTK v).det := by
  rw [det_matrixTK]; exact (tK_ne_zero h2 htau).isUnit

private theorem inv_repose_mul_tauMatrix_eq {v : Fin 7 → ℂ} (h2 : phiInv 2 v ≠ 0)
    (htau : (tauMatrix v).det ≠ 0) :
    (repose (tauMatrix v) * tauMatrix v)⁻¹ = (1 / phiInv 2 v ^ 9) • (matrixTK v)⁻¹ := by
  have h2_9 : phiInv 2 v ^ 9 ≠ 0 := pow_ne_zero 9 h2
  have hTK : IsUnit (matrixTK v).det := isUnit_det_matrixTK h2 htau
  have hmul :
      (repose (tauMatrix v) * tauMatrix v) * ((1 / phiInv 2 v ^ 9) • (matrixTK v)⁻¹) = 1 := by
    have hdef : repose (tauMatrix v) * tauMatrix v = phiInv 2 v ^ 9 • matrixTK v := by
      simp only [matrixTK_def, smul_smul]; rw [mul_one_div_cancel h2_9, one_smul]
    rw [hdef, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_nonsing_inv _ hTK, smul_smul,
      mul_one_div_cancel h2_9, one_smul]
  exact Matrix.inv_eq_right_inv hmul

private theorem revGrad_const_mul' {n : ℕ} (a : ℂ) {f : (Fin n → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (x : Fin n → ℂ) :
    revGrad (fun z ↦ a * f z) x = a • revGrad f x := by
  ext i; simp [revGrad_apply, partialDeriv_const_mul' a hf]

private theorem revGrad_phiInv_tauMap_eq {k : ℕ} {v : Fin 7 → ℂ} (h2 : phiInv 2 v ≠ 0)
    (htau : (tauMatrix v).det ≠ 0) {c : ℂ} {F : (Fin 7 → ℂ) → ℂ}
    (hFd : Differentiable ℂ F) (hF : ∀ z, phiInv k ((tauMatrix v).mulVec z) = c * F z)
    (w : Fin 7 → ℂ) :
    revGrad (phiInv k) (tauMap v w) =
      (c / phiInv 2 v ^ 9) • (tauMatrix v * (matrixTK v)⁻¹).mulVec (revGrad F w) := by
  have hrev := revGrad_comp_mulVec (tauMatrix v) (differentiable_phiInv k) w
  rw [funext hF, revGrad_const_mul' c hFd w] at hrev
  have hrep_unit : IsUnit (repose (tauMatrix v)).det := by rw [det_repose]; exact htau.isUnit
  have hrep_inv : (repose (tauMatrix v))⁻¹ * repose (tauMatrix v) = 1 :=
    Matrix.nonsing_inv_mul _ hrep_unit
  have hgrad_u : revGrad (phiInv k) (tauMap v w) =
      c • (repose (tauMatrix v))⁻¹.mulVec (revGrad F w) := by
    have h1 := congr_arg (repose (tauMatrix v))⁻¹.mulVec hrev
    simpa [Matrix.mulVec_mulVec, hrep_inv, Matrix.one_mulVec, Matrix.mulVec_smul, tauMap_def] using
      h1.symm
  have hmat :
      (tauMatrix v * (repose (tauMatrix v) * tauMatrix v)⁻¹) * repose (tauMatrix v) = 1 := by
    rw [Matrix.mul_inv_rev (repose (tauMatrix v)) (tauMatrix v)]
    calc tauMatrix v * ((tauMatrix v)⁻¹ * (repose (tauMatrix v))⁻¹) * repose (tauMatrix v)
        = (tauMatrix v * (tauMatrix v)⁻¹) * ((repose (tauMatrix v))⁻¹ * repose (tauMatrix v)) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ htau.isUnit, hrep_inv, Matrix.mul_one]
  have hrep_inv_eq : (repose (tauMatrix v))⁻¹ =
      tauMatrix v * (repose (tauMatrix v) * tauMatrix v)⁻¹ := by
    calc (repose (tauMatrix v))⁻¹
        = ((tauMatrix v * (repose (tauMatrix v) * tauMatrix v)⁻¹) * repose (tauMatrix v)) *
            (repose (tauMatrix v))⁻¹ := by rw [hmat, Matrix.one_mul]
      _ = tauMatrix v * (repose (tauMatrix v) * tauMatrix v)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hrep_unit, Matrix.mul_one]
  rw [hgrad_u, hrep_inv_eq, inv_repose_mul_tauMatrix_eq h2 htau, Matrix.mul_smul,
    Matrix.smul_mulVec, smul_smul]
  congr 1; ring

/-- Corrected transformation of $\phi_1(\tau_v w)$ (`solve.tex:430-467`, fixing $\Phi_{3_K} \mapsto
\Phi_{2_K}$ at `solve.tex:445`). -/
theorem phiMap_one_tauMap {v : Fin 7 → ℂ} (h2 : phiInv 2 v ≠ 0) (htau : (tauMatrix v).det ≠ 0)
    (w : Fin 7 → ℂ) :
    phiMap 1 (tauMap v w) =
      (-4 : ℂ) • (tauMatrix v * (matrixTK v)⁻¹).mulVec (revGrad (phi2K v) w) := by
  have hF : ∀ z, phiInv 2 ((tauMatrix v).mulVec z) = phiInv 2 v ^ 9 * phi2K v z := fun z ↦ by
    simp only [phi2K_apply, tauMap_def]; rw [mul_div_cancel₀ _ (pow_ne_zero 9 h2)]
  rw [eq_equiv 1 (tauMap v w), revGrad_phiInv_tauMap_eq h2 htau (differentiable_phi2K v) hF w,
    smul_smul]
  congr 1; field_simp [h2]; norm_num

/-- Transformation of $\phi_2(\tau_v w)$ (`solve.tex:471-475`). -/
theorem phiMap_two_tauMap {v : Fin 7 → ℂ} (h2 : phiInv 2 v ≠ 0) (h3 : phiInv 3 v ≠ 0)
    (htau : (tauMatrix v).det ≠ 0) (w : Fin 7 → ℂ) :
    phiMap 2 (tauMap v w) =
      (-(8 / 3 : ℂ) * phiInv 2 v ^ 3 * phiInv 3 v) •
        (tauMatrix v * (matrixTK v)⁻¹).mulVec (revGrad (phi3K v) w) := by
  have hF : ∀ z, phiInv 3 ((tauMatrix v).mulVec z) =
      (phiInv 2 v ^ 12 * phiInv 3 v) * phi3K v z := fun z ↦ by
    simp only [phi3K_apply, tauMap_def]
    rw [mul_div_cancel₀ _ (mul_ne_zero (pow_ne_zero 12 h2) h3)]
  rw [eq_equiv 2 (tauMap v w), revGrad_phiInv_tauMap_eq h2 htau (differentiable_phi3K v) hF w,
    smul_smul]
  congr 1; field_simp [h2]; norm_num

/-- Corrected transformation of $\phi_4(\tau_v w)$ (`solve.tex:477-481`, using the true factor
$-\frac{8}{5}$ from `eq_equiv 4` rather than $-\frac{8}{4} = -2$). -/
theorem phiMap_four_tauMap {v : Fin 7 → ℂ} (h2 : phiInv 2 v ≠ 0) (h3 : phiInv 3 v ≠ 0)
    (htau : (tauMatrix v).det ≠ 0) (w : Fin 7 → ℂ) :
    phiMap 4 (tauMap v w) =
      (-(8 / 5 : ℂ) * phiInv 2 v ^ 12 * phiInv 3 v) •
        (tauMatrix v * (matrixTK v)⁻¹).mulVec (revGrad (phi5K v) w) := by
  have hF : ∀ z, phiInv 5 ((tauMatrix v).mulVec z) =
      (phiInv 2 v ^ 21 * phiInv 3 v) * phi5K v z := fun z ↦ by
    rw [← tauMap_def, phiInv_five_tauMap h2 h3 htau z]
  have h5_diff : Differentiable ℂ (phi5K v) := by
    have heq : phi5K v =
        fun z ↦ (phiInv 2 v ^ 21 * phiInv 3 v)⁻¹ * phiInv 5 ((tauMatrix v).mulVec z) := by
      ext z; rw [hF z, inv_mul_cancel_left₀ (mul_ne_zero (pow_ne_zero 21 h2) h3)]
    rw [heq]; exact differentiable_const_mul_phiInv_tau 5 _ v
  rw [eq_equiv 4 (tauMap v w), revGrad_phiInv_tauMap_eq h2 htau h5_diff hF w, smul_smul]
  congr 1; field_simp [h2]; norm_num

/-- The $K$-parametrized degree-$4$ equivariant map $g_K(w)$ on $\mathbf{CP}^6_w$
(`solve.tex:498-500`, with corrected leading coefficient $\frac{84}{5}$ on
$\nabla_w^r \Phi_{5_K}(w)$). -/
def gKMap (v w : Fin 7 → ℂ) : Fin 7 → ℂ :=
  (matrixTK v)⁻¹.mulVec
    ((84 / 5 : ℂ) • revGrad (phi5K v) w -
      (3 * phi2K v w) • revGrad (phi3K v) w -
      (phi3K v w) • revGrad (phi2K v) w)

theorem gKMap_def (v w : Fin 7 → ℂ) :
    gKMap v w = (matrixTK v)⁻¹.mulVec
      ((84 / 5 : ℂ) • revGrad (phi5K v) w -
        (3 * phi2K v w) • revGrad (phi3K v) w -
        (phi3K v w) • revGrad (phi2K v) w) := by
  ext i; simp [gKMap]

@[simp]
theorem gKMap_apply (v w : Fin 7 → ℂ) (i : Fin 7) :
    gKMap v w i = ((matrixTK v)⁻¹.mulVec
      ((84 / 5 : ℂ) • revGrad (phi5K v) w -
        (3 * phi2K v w) • revGrad (phi3K v) w -
        (phi3K v w) • revGrad (phi2K v) w)) i := by
  simp [gKMap]

theorem gKMap_permMatrixU (σ : Equiv.Perm (Fin 8)) (v w : Fin 7 → ℂ) :
    gKMap ((permMatrixU σ).mulVec v) w = gKMap v w := by
  have hp2 : phi2K ((permMatrixU σ).mulVec v) = phi2K v := funext (phi2K_permMatrixU σ v)
  have hp3 : phi3K ((permMatrixU σ).mulVec v) = phi3K v := funext (phi3K_permMatrixU σ v)
  have hp5 : phi5K ((permMatrixU σ).mulVec v) = phi5K v := funext (phi5K_permMatrixU σ v)
  simp only [gKMap_def, matrixTK_permMatrixU, hp2, hp3, hp5]

theorem gKMap_smul_left {c : ℂ} (hc : c ≠ 0) (v w : Fin 7 → ℂ) :
    gKMap (c • v) w = gKMap v w := by
  have hp2 : phi2K (c • v) = phi2K v := funext (phi2K_smul_left hc v)
  have hp3 : phi3K (c • v) = phi3K v := funext (phi3K_smul_left hc v)
  have hp5 : phi5K (c • v) = phi5K v := funext (phi5K_smul_left hc v)
  simp only [gKMap_def, matrixTK_smul hc, hp2, hp3, hp5]

/-- Exact conjugacy between $g_4(\tau_v w)$ and $\tau_v g_K(w)$ (`solve.tex:503`):
$g_4(\tau_v w) = -8\,\Phi_2(v)^{12}\,\Phi_3(v)\,\tau_v\,g_K(w)$. -/
theorem g4MapU_tauMap_eq_conj_gKMap {v : Fin 7 → ℂ} (h2 : phiInv 2 v ≠ 0) (h3 : phiInv 3 v ≠ 0)
    (htau : (tauMatrix v).det ≠ 0) (w : Fin 7 → ℂ) :
    g4MapU (tauMap v w) =
      (-8 * phiInv 2 v ^ 12 * phiInv 3 v) • tauMap v (gKMap v w) := by
  have h2w : phiInv 2 (tauMap v w) = phiInv 2 v ^ 9 * phi2K v w := by
    simp only [phi2K_apply]; rw [mul_div_cancel₀ _ (pow_ne_zero 9 h2)]
  have h3w : phiInv 3 (tauMap v w) = phiInv 2 v ^ 12 * phiInv 3 v * phi3K v w := by
    simp only [phi3K_apply]; rw [mul_div_cancel₀ _ (mul_ne_zero (pow_ne_zero 12 h2) h3)]
  rw [g4MapU_def]
  dsimp only
  rw [h2w, h3w, phiMap_one_tauMap h2 htau w, phiMap_two_tauMap h2 h3 htau w,
    phiMap_four_tauMap h2 h3 htau w, tauMap_def, gKMap_def]
  simp only [Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem gKMap_smul_right {v : Fin 7 → ℂ} (h2 : phiInv 2 v ≠ 0) (h3 : phiInv 3 v ≠ 0)
    (htau : (tauMatrix v).det ≠ 0) (a : ℂ) (w : Fin 7 → ℂ) :
    gKMap v (a • w) = a ^ 4 • gKMap v w := by
  have hscale : -8 * phiInv 2 v ^ 12 * phiInv 3 v ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 12 h2)) h3
  have hg4eq :
      (-8 * phiInv 2 v ^ 12 * phiInv 3 v) • tauMap v (gKMap v (a • w)) =
        (-8 * phiInv 2 v ^ 12 * phiInv 3 v) • tauMap v (a ^ 4 • gKMap v w) := by
    calc
      (-8 * phiInv 2 v ^ 12 * phiInv 3 v) • tauMap v (gKMap v (a • w))
          = g4MapU (tauMap v (a • w)) := (g4MapU_tauMap_eq_conj_gKMap h2 h3 htau (a • w)).symm
      _ = a ^ 4 • g4MapU (tauMap v w) := by rw [tauMap_smul_right, g4MapU_smul]
      _ = a ^ 4 • ((-8 * phiInv 2 v ^ 12 * phiInv 3 v) • tauMap v (gKMap v w)) := by
            rw [g4MapU_tauMap_eq_conj_gKMap h2 h3 htau w]
      _ = (-8 * phiInv 2 v ^ 12 * phiInv 3 v) • (a ^ 4 • tauMap v (gKMap v w)) := by
            rw [smul_comm]
      _ = (-8 * phiInv 2 v ^ 12 * phiInv 3 v) • tauMap v (a ^ 4 • gKMap v w) := by
            rw [tauMap_smul_right]
  have htau_eq : tauMap v (gKMap v (a • w)) = tauMap v (a ^ 4 • gKMap v w) := by
    ext i
    have hi := congr_fun hg4eq i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    exact mul_left_cancel₀ hscale hi
  have h1 := congr_arg (tauMatrix v)⁻¹.mulVec htau_eq
  rw [tauMap_def, tauMap_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ htau.isUnit, Matrix.one_mulVec, Matrix.one_mulVec] at h1
  exact h1

/-! ### Non-degeneracy witness and discrepancy counterexamples (`solve.tex:445, 477-498`) -/

private def witnessPointX : traceZeroHyperplane8 :=
  ⟨![0, 1, 2, 3, 4, 5, 6, -21], by
    rw [mem_traceZeroHyperplane8_iff]; simp [Fin.sum_univ_eight]; norm_num⟩

private noncomputable def witnessPointV : Fin 7 → ℂ :=
  toHyperplaneCoord witnessPointX

private theorem witnessPointV_phiInv_ne_zero :
    phiInv 2 witnessPointV ≠ 0 ∧
    phiInv 3 witnessPointV ≠ 0 ∧
    phiInv 4 witnessPointV ≠ 0 ∧
    phiInv 5 witnessPointV ≠ 0 ∧
    phiInv 6 witnessPointV ≠ 0 ∧
    phiInv 7 witnessPointV ≠ 0 ∧
    phiInv 8 witnessPointV ≠ 0 := by
  have hp : ∀ k : ℕ, phiInv k witnessPointV = powerSum8 k witnessPointX.1 :=
    fun k ↦ phiInv_toHyperplaneCoord k witnessPointX
  rw [hp 2, hp 3, hp 4, hp 5, hp 6, hp 7, hp 8]
  simp only [powerSum8_apply, Fin.sum_univ_eight, witnessPointX, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

private theorem witnessPointV_det_tauMatrix_ne_zero :
    (tauMatrix witnessPointV).det ≠ 0 := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8⟩ := witnessPointV_phiInv_ne_zero
  rw [det_tauMatrix_eq]
  refine mul_ne_zero ?_ ?_
  · simp only [Fin.prod_univ_seven, Fin.val_zero, Fin.val_one, Fin.val_two]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h3) h4)
      h5) h6) h7) h8
  · let P : Matrix (Fin 7) (Fin 7) ℂ :=
      Matrix.of fun r c : Fin 7 ↦ phiMap (c.1 + 1) witnessPointV r
    let s : ℂ := 1 / (2 * Real.sqrt 2 : ℂ)
    let F8 : Matrix (Fin 8) (Fin 8) ℂ :=
      Matrix.of fun r c ↦ Fin.lastCases s (fun m ↦ basicMap8 (m.1 + 1) witnessPointX.1 r) c
    have hden : (2 * Real.sqrt 2 : ℂ) * (2 * Real.sqrt 2 : ℂ) = 8 := by
      linear_combination 4 * complex_sqrt_two_sq'
    have h2s : (2 * Real.sqrt 2 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) complex_sqrt_two_ne_zero''
    have hs_ne : s ≠ 0 := div_ne_zero one_ne_zero h2s
    have h8s : (8 : ℂ) * (s * s) = 1 := by
      calc (8 : ℂ) * (s * s)
          = 8 / ((2 * Real.sqrt 2 : ℂ) * (2 * Real.sqrt 2 : ℂ)) := by simp [s]; ring
        _ = 1 := by rw [hden]; norm_num
    have hprod_mat : augMatrixH * F8 = borderedBlockMatrix P := by
      ext a b
      simp only [Matrix.mul_apply, F8, borderedBlockMatrix_apply, Matrix.of_apply]
      revert a b
      refine Fin.lastCases ?_ (fun r ↦ ?_) <;> intro b <;> refine Fin.lastCases ?_ (fun c ↦ ?_) b
      · simp only [Fin.lastCases_last, augMatrixH_apply, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        calc (8 : ℂ) * ((1 / (2 * Real.sqrt 2 : ℂ)) * s) = 8 * (s * s) := by rfl
          _ = 1 := h8s
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, augMatrixH_apply,
          ← Finset.mul_sum, mul_eq_zero]
        right
        exact (mem_traceZeroHyperplane8_iff _).mp
          (basicMap8_mem_traceZeroHyperplane8 (c.1 + 1) witnessPointX.1)
      · simp only [Fin.lastCases_castSucc, Fin.lastCases_last, augMatrixH_apply,
          ← Finset.sum_mul, sum_matrixH_row, zero_mul]
      · simp only [Fin.lastCases_castSucc, augMatrixH_apply, P, Matrix.of_apply]
        have hfrom : matrixH.conjTranspose.mulVec witnessPointV = witnessPointX.1 :=
          congr_arg Subtype.val (fromHyperplaneCoord_toHyperplaneCoord witnessPointX)
        simp [phiMap_apply, hfrom, Matrix.mulVec, dotProduct]
    let U : Matrix (Fin 8) (Fin 8) ℂ :=
      Matrix.of fun a b ↦
        Fin.lastCases
          (Fin.lastCases 1 (fun m ↦ -(2 * Real.sqrt 2 : ℂ) * powerSum8 (m.1 + 1) witnessPointX.1) b)
          (fun i ↦ Fin.lastCases 0 (fun j ↦ if i = j then 1 else 0) b) a
    have hU_low : U.IsLowerTriangular := by
      intro a b hab
      revert a b
      refine Fin.lastCases ?_ (fun i ↦ ?_) <;> intro b <;>
        refine Fin.lastCases ?_ (fun j ↦ ?_) b <;> intro hab
      · simp at hab
      · exact False.elim (not_lt_of_ge (Fin.le_last _) hab)
      · simp only [U, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
      · have hij : i ≠ j := Fin.ne_of_lt (Fin.castSucc_lt_castSucc_iff.mp hab)
        simp [U, hij]
    have hFU : F8 * U = Matrix.of fun r c : Fin 8 ↦
        Fin.lastCases s (fun m ↦ -8 * witnessPointX.1 r ^ (m.1 + 1)) c := by
      ext r c
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp only [F8, U, Matrix.of_apply]
      revert c
      refine Fin.lastCases ?_ (fun m ↦ ?_)
      · simp only [Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, Finset.sum_const_zero,
          zero_add, mul_one]
      · simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
        rw [Finset.sum_eq_single m]
        · simp only [↓reduceIte, mul_one, basicMap8_apply]
          have hs2 : s * -(2 * Real.sqrt 2 : ℂ) = -1 := by
            simp only [s]; field_simp [h2s]
          calc powerSum8 (m.1 + 1) witnessPointX.1 - 8 * witnessPointX.1 r ^ (m.1 + 1) +
                s * (-(2 * Real.sqrt 2 : ℂ) * powerSum8 (m.1 + 1) witnessPointX.1)
              = -8 * witnessPointX.1 r ^ (m.1 + 1) + powerSum8 (m.1 + 1) witnessPointX.1 +
                  (s * -(2 * Real.sqrt 2 : ℂ)) * powerSum8 (m.1 + 1) witnessPointX.1 := by ring
            _ = -8 * witnessPointX.1 r ^ (m.1 + 1) := by rw [hs2]; ring
        · intro k _ hk; simp [hk]
        · intro hi; exact False.elim (hi (Finset.mem_univ _))
    let V : Matrix (Fin 8) (Fin 8) ℂ := Matrix.vandermonde witnessPointX.1
    have hV_det : V.det ≠ 0 := by
      have hinj : Function.Injective witnessPointX.1 := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp only [witnessPointX] at hij <;>
          first | rfl | norm_num at hij
      rw [Matrix.det_vandermonde, Finset.prod_ne_zero_iff]
      intro i _
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      exact sub_ne_zero.mpr (fun h ↦ (Finset.mem_Ioi.mp hj).ne (hinj h.symm))
    let f0 : Fin 8 → Fin 8 := Fin.cases (Fin.last 7) Fin.castSucc
    let g0 : Fin 8 → Fin 8 := Fin.lastCases 0 Fin.succ
    let σ0 : Equiv.Perm (Fin 8) :=
      ⟨f0, g0, fun c ↦ by fin_cases c <;> rfl, fun c ↦ by fin_cases c <;> rfl⟩
    have hFU_V : ∀ r c : Fin 8,
        (F8 * U) r (σ0 c) = (if c = 0 then s else -8) * V r c := by
      intro r c
      rw [hFU]
      simp only [Matrix.of_apply, V, Matrix.vandermonde_apply, σ0, Equiv.coe_fn_mk, f0]
      refine Fin.cases ?_ (fun m ↦ ?_) c
      · dsimp only [Fin.cases_zero]
        rw [Fin.lastCases_last]
        simp
      · dsimp only [Fin.cases_succ]
        rw [Fin.lastCases_castSucc]
        simp [Fin.succ_ne_zero]
    have hF8_det : F8.det ≠ 0 := by
      have hU_det : U.det = 1 := by
        rw [Matrix.det_of_isLowerTriangular U hU_low]
        simp only [U, Matrix.of_apply, Fin.prod_univ_castSucc, Fin.lastCases_last,
          Fin.lastCases_castSucc, ↓reduceIte, Finset.prod_const_one, mul_one]
      have hsub : ((F8 * U).submatrix id σ0).det =
          (∏ c : Fin 8, if c = 0 then s else -8) * V.det := by
        have heq : (F8 * U).submatrix id σ0 =
            V * Matrix.diagonal (fun c : Fin 8 ↦ if c = 0 then s else -8) := by
          ext r c; simp [hFU_V, Matrix.mul_diagonal, mul_comm]
        rw [heq, Matrix.det_mul, Matrix.det_diagonal, mul_comm]
      rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
        Matrix.det_transpose, Matrix.det_mul, hU_det, mul_one] at hsub
      intro hF0
      rw [hF0, mul_zero] at hsub
      have hprod8 : (∏ c : Fin 8, if c = 0 then s else (-8 : ℂ)) ≠ 0 := by
        simp [Fin.prod_univ_eight, hs_ne]
      exact mul_ne_zero hprod8 hV_det hsub.symm
    have haug_det : augMatrixH.det ≠ 0 := by
      intro h0
      have h1 := congr_arg Matrix.det augMatrixH_mul_conjTranspose
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
      exact zero_ne_one h1
    have hdet := congr_arg Matrix.det hprod_mat
    rw [Matrix.det_mul, det_borderedBlockMatrix] at hdet
    intro hP0
    rw [hP0] at hdet
    exact mul_ne_zero haug_det hF8_det hdet

private theorem euler_grad_ne_zero {k : ℕ} (hk : k ≠ 0) {f : (Fin 7 → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hhom : ∀ (a : ℂ) (w : Fin 7 → ℂ), f (a • w) = a ^ k * f w)
    {w : Fin 7 → ℂ} (hfw : f w ≠ 0) :
    revGrad f w ≠ 0 := by
  intro hg0
  let γ : ℂ → (Fin 7 → ℂ) := fun a ↦ a • w
  have hγ : HasFDerivAt γ ((ContinuousLinearMap.id ℂ ℂ).smulRight w) 1 := by
    simpa [γ] using (hasFDerivAt_id (𝕜 := ℂ) (1 : ℂ)).smul_const w
  have hcomp : HasFDerivAt (fun a ↦ f (γ a))
      ((fderiv ℂ f (γ 1)).comp ((ContinuousLinearMap.id ℂ ℂ).smulRight w)) 1 :=
    (hf (γ 1)).hasFDerivAt.comp 1 hγ
  have hfun : (fun a ↦ f (γ a)) = fun a ↦ a ^ k * f w := funext fun a ↦ hhom a w
  have hrhs : HasFDerivAt (fun a : ℂ ↦ a ^ k * f w)
      (((k : ℂ) * (1 : ℂ) ^ (k - 1) * f w) • ContinuousLinearMap.id ℂ ℂ) 1 := by
    have hp : HasFDerivAt (fun a : ℂ ↦ a ^ k)
        (((k : ℂ) * (1 : ℂ) ^ (k - 1)) • ContinuousLinearMap.id ℂ ℂ) 1 := by
      simpa [nsmul_eq_mul] using (hasFDerivAt_id (1 : ℂ)).pow k
    have hmul : HasFDerivAt (fun a : ℂ ↦ a ^ k * f w)
        ((f w) • (((k : ℂ) * (1 : ℂ) ^ (k - 1)) • ContinuousLinearMap.id ℂ ℂ)) 1 :=
      hp.mul_const (f w)
    convert hmul using 1
    rw [smul_smul]; congr 1; ring
  rw [hfun] at hcomp
  have heq := congr_arg (fun L : ℂ →L[ℂ] ℂ ↦ L 1) (hcomp.unique hrhs)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, one_smul, γ, smul_apply, smul_eq_mul, one_pow, mul_one] at heq
  have hw_decomp : w = ∑ i : Fin 7, w i • Pi.single i (1 : ℂ) := by
    ext j; simp [Pi.single_apply]
  conv_lhs at heq => arg 2; rw [hw_decomp]
  rw [map_sum] at heq
  have hzero : ∑ i : Fin 7, fderiv ℂ f w (w i • Pi.single i (1 : ℂ)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    have hi : partialDeriv f i w = 0 := by
      have h := congr_fun hg0 i.rev
      simpa [revGrad_apply] using h
    change w i * partialDeriv f i w = 0
    rw [hi, mul_zero]
  rw [hzero] at heq
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hk) hfw heq.symm

private theorem revGrad_smul_homog {k : ℕ} {f : (Fin 7 → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (hhom : ∀ (a : ℂ) (w : Fin 7 → ℂ), f (a • w) = a ^ k * f w) {a : ℂ} (ha : a ≠ 0)
    (w : Fin 7 → ℂ) :
    revGrad f (a • w) = a ^ (k - 1) • revGrad f w := by
  let L : (Fin 7 → ℂ) →L[ℂ] (Fin 7 → ℂ) := a • ContinuousLinearMap.id ℂ (Fin 7 → ℂ)
  have hcomp : fderiv ℂ (fun z ↦ f (L z)) w = (fderiv ℂ f (L w)).comp L :=
    ((hf (L w)).hasFDerivAt.comp w L.hasFDerivAt).fderiv
  have hfun : (fun z ↦ f (L z)) = fun z ↦ a ^ k * f z := funext fun z ↦ hhom a z
  have hderiv_mul : fderiv ℂ (fun z ↦ a ^ k * f z) w = a ^ k • fderiv ℂ f w :=
    fderiv_const_mul (hf w) (a ^ k)
  ext i
  have hi := congr_arg (fun T : (Fin 7 → ℂ) →L[ℂ] ℂ ↦ T (Pi.single i.rev 1))
    (hderiv_mul.symm.trans (hfun ▸ hcomp))
  simp only [L, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul, revGrad_apply, partialDeriv_apply, Pi.smul_apply] at hi ⊢
  apply mul_left_cancel₀ ha
  rw [← hi, ← mul_assoc, ← pow_succ']
  cases k with
  | zero =>
    have hc : f = fun _ ↦ f 0 := funext fun z ↦ by simpa using (hhom 0 z).symm
    have hz : fderiv ℂ f w (Pi.single i.rev 1) = 0 := by rw [hc]; simp
    simp [hz]
  | succ m => simp

private theorem tauMap_witness_single0 :
    tauMap witnessPointV (Pi.single 0 (1 : ℂ)) =
      (-8 * phiInv 8 witnessPointV) • witnessPointV := by
  ext r
  rw [tauMap_apply, Finset.sum_eq_single 0]
  · simp only [Pi.single_apply, ↓reduceIte, mul_one, Fin.val_zero, Nat.sub_zero, zero_add,
      phiMap_one_eq, Pi.smul_apply, smul_eq_mul]
    ring
  · intro c _ hc; simp [hc]
  · intro hi; exact False.elim (hi (Finset.mem_univ _))

/-- Explicit counterexample to `solve.tex:445`, which prints $\nabla_w^r \Phi_{3_K}(w)$ instead of
$\nabla_w^r \Phi_{2_K}(w)$ in the formula for $\tau_v^{-1} \phi_1(\tau_v w)$. -/
theorem erratum_solve_phi1_conj :
    ∃ (v w : Fin 7 → ℂ),
      phiInv 2 v ≠ 0 ∧ phiInv 3 v ≠ 0 ∧ (tauMatrix v).det ≠ 0 ∧
      (tauMatrix v)⁻¹.mulVec (phiMap 1 (tauMap v w)) ≠
        (-4 * phiInv 2 v ^ 9) •
          ((repose (tauMatrix v) * tauMatrix v)⁻¹.mulVec (revGrad (phi3K v) w)) := by
  obtain ⟨h2, h3, _, _, _, _, h8⟩ := witnessPointV_phiInv_ne_zero
  have htau := witnessPointV_det_tauMatrix_ne_zero
  let w0 : Fin 7 → ℂ := Pi.single 0 1
  have hphi3K_ne : phi3K witnessPointV w0 ≠ 0 := by
    rw [phi3K_apply, tauMap_witness_single0, phiInv_smul]
    exact div_ne_zero
      (mul_ne_zero (pow_ne_zero 3 (mul_ne_zero (by norm_num) h8)) h3)
      (mul_ne_zero (pow_ne_zero 12 h2) h3)
  have hgrad3_ne : revGrad (phi3K witnessPointV) w0 ≠ 0 :=
    euler_grad_ne_zero (by decide) (differentiable_phi3K witnessPointV)
      (phi3K_smul_right witnessPointV) hphi3K_ne
  let printed : (Fin 7 → ℂ) → (Fin 7 → ℂ) := fun w ↦
    (-4 * phiInv 2 witnessPointV ^ 9) •
      ((repose (tauMatrix witnessPointV) * tauMatrix witnessPointV)⁻¹.mulVec
        (revGrad (phi3K witnessPointV) w))
  by_cases h0 :
      (tauMatrix witnessPointV)⁻¹.mulVec (phiMap 1 (tauMap witnessPointV w0)) ≠ printed w0
  · exact ⟨witnessPointV, w0, h2, h3, htau, h0⟩
  · push Not at h0
    refine ⟨witnessPointV, (2 : ℂ) • w0, h2, h3, htau, ?_⟩
    intro h2w
    have hscale_lhs :
        (tauMatrix witnessPointV)⁻¹.mulVec (phiMap 1 (tauMap witnessPointV ((2 : ℂ) • w0))) =
          (2 : ℂ) • ((tauMatrix witnessPointV)⁻¹.mulVec (phiMap 1 (tauMap witnessPointV w0))) := by
      rw [tauMap_smul_right, phiMap_smul, pow_one, Matrix.mulVec_smul]
    have hscale_rhs : printed ((2 : ℂ) • w0) = (4 : ℂ) • printed w0 := by
      dsimp only [printed]
      rw [revGrad_smul_homog (differentiable_phi3K witnessPointV)
        (phi3K_smul_right witnessPointV) (by norm_num : (2 : ℂ) ≠ 0)]
      simp only [Matrix.mulVec_smul, smul_smul]
      congr 1; ring
    have h2w' : (2 : ℂ) • printed w0 = (4 : ℂ) • printed w0 := by
      change (tauMatrix witnessPointV)⁻¹.mulVec (phiMap 1 (tauMap witnessPointV ((2 : ℂ) • w0))) =
        printed ((2 : ℂ) • w0) at h2w
      rw [hscale_lhs, h0, hscale_rhs] at h2w
      exact h2w
    have hTK_unit := isUnit_det_matrixTK h2 htau
    have hprint_simp : printed w0 = (-4 : ℂ) • (matrixTK witnessPointV)⁻¹.mulVec
        (revGrad (phi3K witnessPointV) w0) := by
      dsimp only [printed]
      rw [inv_repose_mul_tauMatrix_eq h2 htau, Matrix.smul_mulVec, smul_smul]
      congr 1; field_simp [h2]
    rw [hprint_simp] at h2w'
    have hmul := congr_arg (matrixTK witnessPointV).mulVec h2w'
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hTK_unit, Matrix.one_mulVec] at hmul
    apply hgrad3_ne
    ext i
    have hi := congr_fun hmul i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linear_combination (1 / 8 : ℂ) * hi

/-- Explicit counterexample to `solve.tex:477-481, 492, 498`, which prints coefficient $21$ instead
of $\frac{84}{5}$ on $\nabla_w^r \Phi_{5_K}(w)$ in $g_K(w)$. -/
theorem erratum_solve_gK_coeff :
    ∃ (v w : Fin 7 → ℂ),
      phiInv 2 v ≠ 0 ∧ phiInv 3 v ≠ 0 ∧ (tauMatrix v).det ≠ 0 ∧
      g4MapU (tauMap v w) ≠
        (-8 * phiInv 2 v ^ 12 * phiInv 3 v) •
          tauMap v ((matrixTK v)⁻¹.mulVec
            ((21 : ℂ) • revGrad (phi5K v) w -
              (3 * phi2K v w) • revGrad (phi3K v) w -
              (phi3K v w) • revGrad (phi2K v) w)) := by
  obtain ⟨h2, h3, _, h5, _, _, h8⟩ := witnessPointV_phiInv_ne_zero
  have htau := witnessPointV_det_tauMatrix_ne_zero
  let w0 : Fin 7 → ℂ := Pi.single 0 1
  refine ⟨witnessPointV, w0, h2, h3, htau, ?_⟩
  intro heq
  rw [g4MapU_tauMap_eq_conj_gKMap h2 h3 htau w0] at heq
  have hscale : -8 * phiInv 2 witnessPointV ^ 12 * phiInv 3 witnessPointV ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 12 h2)) h3
  have htau_eq : tauMap witnessPointV (gKMap witnessPointV w0) =
      tauMap witnessPointV ((matrixTK witnessPointV)⁻¹.mulVec
        ((21 : ℂ) • revGrad (phi5K witnessPointV) w0 -
          (3 * phi2K witnessPointV w0) • revGrad (phi3K witnessPointV) w0 -
          (phi3K witnessPointV w0) • revGrad (phi2K witnessPointV) w0)) := by
    ext i
    have hi := congr_fun heq i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    exact mul_left_cancel₀ hscale hi
  have hgK_eq : gKMap witnessPointV w0 =
      (matrixTK witnessPointV)⁻¹.mulVec
        ((21 : ℂ) • revGrad (phi5K witnessPointV) w0 -
          (3 * phi2K witnessPointV w0) • revGrad (phi3K witnessPointV) w0 -
          (phi3K witnessPointV w0) • revGrad (phi2K witnessPointV) w0) := by
    have h1 := congr_arg (tauMatrix witnessPointV)⁻¹.mulVec htau_eq
    rw [tauMap_def, tauMap_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ htau.isUnit, Matrix.one_mulVec, Matrix.one_mulVec] at h1
    exact h1
  have hTK_unit := isUnit_det_matrixTK h2 htau
  have hlin := congr_arg (matrixTK witnessPointV).mulVec hgK_eq
  rw [gKMap_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hTK_unit, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hTK_unit, Matrix.one_mulVec] at hlin
  have hgrad5_zero : revGrad (phi5K witnessPointV) w0 = 0 := by
    ext i
    have hi := congr_fun hlin i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linear_combination -(5 / 21 : ℂ) * hi
  have hphi5K_ne : phi5K witnessPointV w0 ≠ 0 := by
    have h5_eq := phiInv_five_tauMap h2 h3 htau w0
    rw [tauMap_witness_single0, phiInv_smul] at h5_eq
    intro h0
    rw [h0, mul_zero] at h5_eq
    exact mul_ne_zero (pow_ne_zero 5 (mul_ne_zero (by norm_num) h8)) h5 h5_eq
  have h5_diff : Differentiable ℂ (phi5K witnessPointV) := by
    have heq5 : phi5K witnessPointV =
        fun z ↦ (phiInv 2 witnessPointV ^ 21 * phiInv 3 witnessPointV)⁻¹ *
          phiInv 5 ((tauMatrix witnessPointV).mulVec z) := by
      ext z
      rw [← tauMap_def, phiInv_five_tauMap h2 h3 htau z,
        inv_mul_cancel_left₀ (mul_ne_zero (pow_ne_zero 21 h2) h3)]
    rw [heq5]; exact differentiable_const_mul_phiInv_tau 5 _ witnessPointV
  have h5_hom : ∀ (a : ℂ) (w : Fin 7 → ℂ),
      phi5K witnessPointV (a • w) = a ^ 5 * phi5K witnessPointV w := by
    intro a w
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 21 h2) h3)
    rw [← phiInv_five_tauMap h2 h3 htau (a • w), tauMap_smul_right, phiInv_smul,
      mul_left_comm, ← phiInv_five_tauMap h2 h3 htau w]
  exact euler_grad_ne_zero (by decide) h5_diff h5_hom hphi5K_ne hgrad5_zero

/-! ### Sections 4.7–4.8: Root selection $J_v, J_K$ and octic-solving theorem
(`solve.tex:506-602`) -/

/-- The eight quadratic $\mathcal{S}_7$-invariants
$X^2_k(x) = -7 x_k^2 + \sum_{i \ne k} x_i^2$ (`solve.tex:523`). -/
def quadFormX (k : Fin 8) (x : Fin 8 → ℂ) : ℂ :=
  linearFormX k (fun i ↦ x i ^ 2)

@[simp]
theorem quadFormX_apply (k : Fin 8) (x : Fin 8 → ℂ) :
    quadFormX k x = -7 * x k ^ 2 + ∑ i ∈ Finset.univ.erase k, x i ^ 2 := by
  simp [quadFormX, linearFormX_apply]

theorem quadFormX_permAct8 (σ : Equiv.Perm (Fin 8)) (k : Fin 8) (x : Fin 8 → ℂ) :
    quadFormX k (permAct8 σ x) = quadFormX (σ⁻¹ k) x := by
  simpa [quadFormX, permAct8_apply] using linearFormX_permAct8 σ k (fun i ↦ x i ^ 2)

/-- The $\mathcal{H}_u$-coordinate quadratic forms $Q_k(u) = X^2_k(\overline{H^T} u)$
(`solve.tex:527`). -/
def quadFormQ (k : Fin 8) (u : Fin 7 → ℂ) : ℂ :=
  quadFormX k (matrixH.conjTranspose.mulVec u)

@[simp]
theorem quadFormQ_apply (k : Fin 8) (u : Fin 7 → ℂ) :
    quadFormQ k u = quadFormX k (matrixH.conjTranspose.mulVec u) := by
  simp [quadFormQ]

theorem quadFormQ_permMatrixU (σ : Equiv.Perm (Fin 8)) (k : Fin 8) (u : Fin 7 → ℂ) :
    quadFormQ k ((permMatrixU σ).mulVec u) = quadFormQ (σ⁻¹ k) u := by
  rw [quadFormQ_apply, conjTranspose_mulVec_permMatrixU, quadFormX_permAct8, ← quadFormQ_apply]

theorem linearFormL_permMatrixU (σ : Equiv.Perm (Fin 8)) (k : Fin 8) (u : Fin 7 → ℂ) :
    linearFormL k ((permMatrixU σ).mulVec u) = linearFormL (σ⁻¹ k) u := by
  rw [linearFormL_apply, conjTranspose_mulVec_permMatrixU, linearFormX_permAct8,
    ← linearFormL_apply]

/-- The eight root-selector quadratic forms $G_k(u) = Q_k(u) - \frac{3}{4} L_k(u)^2$
(`solve.tex:531`). -/
def selectorFormG (k : Fin 8) (u : Fin 7 → ℂ) : ℂ :=
  quadFormQ k u - (3 / 4 : ℂ) * linearFormL k u ^ 2

@[simp]
theorem selectorFormG_apply (k : Fin 8) (u : Fin 7 → ℂ) :
    selectorFormG k u = quadFormQ k u - (3 / 4 : ℂ) * linearFormL k u ^ 2 := by
  simp [selectorFormG]

theorem selectorFormG_permMatrixU (σ : Equiv.Perm (Fin 8)) (k : Fin 8) (u : Fin 7 → ℂ) :
    selectorFormG k ((permMatrixU σ).mulVec u) = selectorFormG (σ⁻¹ k) u := by
  simp only [selectorFormG_apply, quadFormQ_permMatrixU, linearFormL_permMatrixU]

theorem selectorFormG_smul (c : ℂ) (k : Fin 8) (u : Fin 7 → ℂ) :
    selectorFormG k (c • u) = c ^ 2 * selectorFormG k u := by
  simp only [selectorFormG_apply, quadFormQ_apply, quadFormX_apply, linearFormL_apply,
    linearFormX_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_pow,
    ← Finset.mul_sum]
  ring

/-- Evaluation of $G_k$ and $\Phi_2$ at the $8$-points $H p^8_\ell$ (`solve.tex:534-554`):
$G_k(H p^8_\ell) = 0$ for $\ell \ne k$, $\Phi_2(H p^8_k) = 56$, $G_k(H p^8_k) = -2688$, and
$\Phi_2(H p^8_k) / G_k(H p^8_k) = -1/48$. -/
theorem selectorFormG_point8 (k ℓ : Fin 8) :
    (ℓ ≠ k → selectorFormG k (toHyperplaneCoord (point8 ℓ)) = 0) ∧
    phiInv 2 (toHyperplaneCoord (point8 k)) = 56 ∧
    selectorFormG k (toHyperplaneCoord (point8 k)) = -2688 ∧
    phiInv 2 (toHyperplaneCoord (point8 k)) /
      selectorFormG k (toHyperplaneCoord (point8 k)) = -1 / 48 := by
  have hfrom : ∀ m : Fin 8,
      matrixH.conjTranspose.mulVec (toHyperplaneCoord (point8 m)) = (point8 m).1 := fun m ↦
    congr_arg Subtype.val (fromHyperplaneCoord_toHyperplaneCoord (point8 m))
  have hphi2 : ∀ m : Fin 8, phiInv 2 (toHyperplaneCoord (point8 m)) = 56 := by
    intro m; rw [phiInv_toHyperplaneCoord]
    simp only [powerSum8_apply, Fin.sum_univ_eight, point8_coe_apply]
    fin_cases m <;> norm_num
  have hval : ∀ m : Fin 8, selectorFormG k (toHyperplaneCoord (point8 m)) =
      if m = k then -2688 else 0 := by
    intro m
    simp only [selectorFormG_apply, quadFormQ_apply, quadFormX_apply, linearFormL_apply,
      linearFormX_apply, hfrom, point8_coe_apply]
    fin_cases k <;> fin_cases m <;> simp [Fin.sum_univ_eight] <;> norm_num
  refine ⟨fun hne ↦ by rw [hval]; simp [hne], hphi2 k, by rw [hval]; simp, ?_⟩
  rw [hphi2 k, hval]; simp; norm_num

/-- Explicit counterexample to `solve.tex:552, 568-569`, which prints $\alpha = +1/48$ instead
of $-1/48$. -/
theorem erratum_solve_alpha_sign (k : Fin 8) :
    phiInv 2 (toHyperplaneCoord (point8 k)) /
      selectorFormG k (toHyperplaneCoord (point8 k)) ≠ 1 / 48 := by
  rw [(selectorFormG_point8 k k).2.2.2]; norm_num

/-- The auxiliary selector form $\Gamma_v(w) = \sum_{k=0}^7 G_k(\tau_v w) L_k(v)$
(`solve.tex:560`). -/
def gammaVSelector (v w : Fin 7 → ℂ) : ℂ :=
  ∑ k : Fin 8, selectorFormG k (tauMap v w) * linearFormL k v

@[simp]
theorem gammaVSelector_apply (v w : Fin 7 → ℂ) :
    gammaVSelector v w = ∑ k : Fin 8, selectorFormG k (tauMap v w) * linearFormL k v := by
  simp [gammaVSelector]

theorem gammaVSelector_permMatrixU (σ : Equiv.Perm (Fin 8)) (v w : Fin 7 → ℂ) :
    gammaVSelector ((permMatrixU σ).mulVec v) w = gammaVSelector v w := by
  simp only [gammaVSelector_apply, tauMap_permMatrixU, selectorFormG_permMatrixU,
    linearFormL_permMatrixU]
  exact Equiv.sum_comp σ⁻¹ (fun k ↦ selectorFormG k (tauMap v w) * linearFormL k v)

theorem gammaVSelector_smul_left (c : ℂ) (v w : Fin 7 → ℂ) :
    gammaVSelector (c • v) w = c ^ 19 * gammaVSelector v w := by
  simp only [gammaVSelector_apply, tauMap_smul_left, selectorFormG_smul, linearFormL_apply,
    linearFormX_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

theorem gammaVSelector_smul_right (v : Fin 7 → ℂ) (a : ℂ) (w : Fin 7 → ℂ) :
    gammaVSelector v (a • w) = a ^ 2 * gammaVSelector v w := by
  simp only [gammaVSelector_apply, tauMap_smul_right, selectorFormG_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- The $K$-parametrized selector form $\Gamma_K(w) = \Gamma_v(w) / (\Phi_2(v)^8 \Phi_3(v))$
(`solve.tex:563`). -/
def gammaKSelector (v w : Fin 7 → ℂ) : ℂ :=
  gammaVSelector v w / (phiInv 2 v ^ 8 * phiInv 3 v)

@[simp]
theorem gammaKSelector_apply (v w : Fin 7 → ℂ) :
    gammaKSelector v w = gammaVSelector v w / (phiInv 2 v ^ 8 * phiInv 3 v) := by
  simp [gammaKSelector]

theorem gammaKSelector_permMatrixU (σ : Equiv.Perm (Fin 8)) (v w : Fin 7 → ℂ) :
    gammaKSelector ((permMatrixU σ).mulVec v) w = gammaKSelector v w := by
  simp only [gammaKSelector_apply, gammaVSelector_permMatrixU, phiInv_permMatrixU]

theorem gammaKSelector_smul_left {c : ℂ} (hc : c ≠ 0) (v w : Fin 7 → ℂ) :
    gammaKSelector (c • v) w = gammaKSelector v w := by
  simp only [gammaKSelector_apply, gammaVSelector_smul_left, phiInv_smul]
  have hc19 : c ^ 19 ≠ 0 := pow_ne_zero 19 hc
  calc c ^ 19 * gammaVSelector v w / ((c ^ 2 * phiInv 2 v) ^ 8 * (c ^ 3 * phiInv 3 v))
      = (c ^ 19 * gammaVSelector v w) / (c ^ 19 * (phiInv 2 v ^ 8 * phiInv 3 v)) := by ring
    _ = gammaVSelector v w / (phiInv 2 v ^ 8 * phiInv 3 v) := mul_div_mul_left _ _ hc19

theorem gammaKSelector_smul_right (v : Fin 7 → ℂ) (a : ℂ) (w : Fin 7 → ℂ) :
    gammaKSelector v (a • w) = a ^ 2 * gammaKSelector v w := by
  simp only [gammaKSelector_apply, gammaVSelector_smul_right]; ring

/-- The corrected rational root-selector function
$J_K(w) = J_v(w) = -\frac{\Gamma_K(w)}{48 \Phi_{2_K}(w)}$ (`solve.tex:538-570`, with corrected
sign $\alpha = -1/48$). -/
def rootSelectorJ (v w : Fin 7 → ℂ) : ℂ :=
  -gammaKSelector v w / (48 * phi2K v w)

@[simp]
theorem rootSelectorJ_apply (v w : Fin 7 → ℂ) :
    rootSelectorJ v w = -gammaKSelector v w / (48 * phi2K v w) := by
  simp [rootSelectorJ]

theorem rootSelectorJ_eq_sum {v : Fin 7 → ℂ} (h2 : phiInv 2 v ≠ 0) (h3 : phiInv 3 v ≠ 0)
    (w : Fin 7 → ℂ) :
    rootSelectorJ v w =
      (-1 / 48 : ℂ) * ∑ k : Fin 8,
        (selectorFormG k (tauMap v w) / phiInv 2 (tauMap v w)) * resolventRoot k v := by
  rw [rootSelectorJ_apply, gammaKSelector_apply, gammaVSelector_apply, neg_div,
    neg_eq_neg_one_mul, neg_eq_neg_one_mul]
  simp only [phi2K_apply, resolventRoot_apply, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  field_simp [h2, h3]

theorem rootSelectorJ_permMatrixU (σ : Equiv.Perm (Fin 8)) (v w : Fin 7 → ℂ) :
    rootSelectorJ ((permMatrixU σ).mulVec v) w = rootSelectorJ v w := by
  simp only [rootSelectorJ_apply, gammaKSelector_permMatrixU, phi2K_permMatrixU]

theorem rootSelectorJ_smul_left {c : ℂ} (hc : c ≠ 0) (v w : Fin 7 → ℂ) :
    rootSelectorJ (c • v) w = rootSelectorJ v w := by
  simp only [rootSelectorJ_apply, gammaKSelector_smul_left hc, phi2K_smul_left hc]

theorem rootSelectorJ_smul_right (v : Fin 7 → ℂ) {a : ℂ} (ha : a ≠ 0) (w : Fin 7 → ℂ) :
    rootSelectorJ v (a • w) = rootSelectorJ v w := by
  simp only [rootSelectorJ_apply, gammaKSelector_smul_right, phi2K_smul_right]
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  calc -(a ^ 2 * gammaKSelector v w) / (48 * (a ^ 2 * phi2K v w))
      = (a ^ 2 * (-gammaKSelector v w)) / (a ^ 2 * (48 * phi2K v w)) := by ring
    _ = -gammaKSelector v w / (48 * phi2K v w) := mul_div_mul_left _ _ ha2

theorem continuousAt_rootSelectorJ {v w : Fin 7 → ℂ} (hphi2K : phi2K v w ≠ 0) :
    ContinuousAt (rootSelectorJ v) w := by
  have htau_diff : Differentiable ℂ (tauMap v) := by
    have htau_eq : tauMap v = (tauMatrix v).mulVec := funext (tauMap_def v)
    rw [htau_eq]
    exact (Matrix.mulVecLin (tauMatrix v)).toContinuousLinearMap.differentiable
  have hHdiff : Differentiable ℂ (fun u : Fin 7 → ℂ ↦ matrixH.conjTranspose.mulVec u) :=
    (Matrix.mulVecLin matrixH.conjTranspose).toContinuousLinearMap.differentiable
  have hHcoord :
      ∀ i : Fin 8, Differentiable ℂ (fun u : Fin 7 → ℂ ↦ matrixH.conjTranspose.mulVec u i) :=
    fun i u ↦ differentiableAt_pi.mp (hHdiff u) i
  have hG_diff : ∀ k : Fin 8, Differentiable ℂ (selectorFormG k) := by
    intro k
    have hG_eq : selectorFormG k = fun u ↦
        (-7 * (matrixH.conjTranspose.mulVec u k) ^ 2 +
            ∑ i ∈ Finset.univ.erase k, (matrixH.conjTranspose.mulVec u i) ^ 2) -
          (3 / 4 : ℂ) * (-7 * matrixH.conjTranspose.mulVec u k +
            ∑ i ∈ Finset.univ.erase k, matrixH.conjTranspose.mulVec u i) ^ 2 := by
      ext u
      simp only [selectorFormG_apply, quadFormQ_apply, quadFormX_apply, linearFormL_apply,
        linearFormX_apply]
    rw [hG_eq]
    intro u
    refine (((((hHcoord k u).pow 2).const_mul (-7)).add
      (DifferentiableAt.fun_sum fun i _ ↦ (hHcoord i u).pow 2))).sub ?_
    exact ((((hHcoord k u).const_mul (-7)).add
      (DifferentiableAt.fun_sum fun i _ ↦ hHcoord i u)).pow 2).const_mul _
  have hgamma_diff : Differentiable ℂ (gammaKSelector v) := by
    have heq : gammaKSelector v = fun z ↦
        (∑ k : Fin 8, selectorFormG k (tauMap v z) * linearFormL k v) *
          (phiInv 2 v ^ 8 * phiInv 3 v)⁻¹ := by
      ext z; simp [gammaKSelector_apply, gammaVSelector_apply, div_eq_mul_inv]
    rw [heq]
    intro z
    refine (DifferentiableAt.fun_sum fun k _ ↦ ?_).mul_const _
    exact ((hG_diff k (tauMap v z)).comp z (htau_diff z)).mul_const _
  have hden_ne : 48 * phi2K v w ≠ 0 := mul_ne_zero (by norm_num) hphi2K
  exact (hgamma_diff.continuous.neg.continuousAt).div
    (continuous_const.mul (differentiable_phi2K v).continuous).continuousAt hden_ne

/-- Root selection at a projective preimage of an $8$-point (`solve.tex:546-557`):
if $\tau_v w = c \cdot H p^8_\ell$ with $c \ne 0$, then $J_K(w) = \sigma_\ell(v)$. -/
theorem rootSelectorJ_at_preimage_point8 {v w : Fin 7 → ℂ} (h2 : phiInv 2 v ≠ 0)
    (h3 : phiInv 3 v ≠ 0) {ℓ : Fin 8} {c : ℂ} (hc : c ≠ 0)
    (hw : tauMap v w = c • toHyperplaneCoord (point8 ℓ)) :
    rootSelectorJ v w = resolventRoot ℓ v := by
  have hphi2K : phi2K v w = 56 * c ^ 2 / phiInv 2 v ^ 9 := by
    rw [phi2K_apply, hw, phiInv_smul, (selectorFormG_point8 ℓ ℓ).2.1]; ring
  have hgammaV : gammaVSelector v w = -2688 * c ^ 2 * linearFormL ℓ v := by
    rw [gammaVSelector_apply, Finset.sum_eq_single ℓ]
    · rw [hw, selectorFormG_smul, (selectorFormG_point8 ℓ ℓ).2.2.1]; ring
    · intro k _ hk; rw [hw, selectorFormG_smul, (selectorFormG_point8 k ℓ).1 hk.symm]; ring
    · intro hi; exact False.elim (hi (Finset.mem_univ _))
  rw [rootSelectorJ_apply, gammaKSelector_apply, hgammaV, hphi2K, resolventRoot_apply]
  field_simp [h2, h3, hc]
  ring

/-- Root selection at $w = \tau_v^{-1}(H p^8_\ell)$ when $\det \tau_v \ne 0$. -/
theorem rootSelectorJ_at_inv_tauMatrix_point8 {v : Fin 7 → ℂ} (h2 : phiInv 2 v ≠ 0)
    (h3 : phiInv 3 v ≠ 0) (htau : (tauMatrix v).det ≠ 0) (ℓ : Fin 8) :
    rootSelectorJ v ((tauMatrix v)⁻¹.mulVec (toHyperplaneCoord (point8 ℓ))) =
      resolventRoot ℓ v := by
  have hw : tauMap v ((tauMatrix v)⁻¹.mulVec (toHyperplaneCoord (point8 ℓ))) =
      (1 : ℂ) • toHyperplaneCoord (point8 ℓ) := by
    rw [tauMap_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ htau.isUnit,
      Matrix.one_mulVec, one_smul]
  exact rootSelectorJ_at_preimage_point8 h2 h3 one_ne_zero hw

/-- End-to-end octic solution theorem (`solve.tex:574-602`): for any monic octic $p(x)$ on the
non-degeneracy locus ($b_2 \ne 0$, $b_3 \ne 0$, $b_2 b_3 - b_5 \ne 0$), any $v$ in the quotient
fiber over $K(b)$ with $\Phi_2(v)\Phi_3(v)\Phi_5(v) \ne 0$, and any projective preimage
$w_\infty$ of an $8$-point $H p^8_\ell$ under $\tau_v$, the point
$x_* = \lambda(b)\,J_K(w_\infty) - a_1 / 8$ is a root of $p(x) = 0$. -/
theorem solve_octic_from_eight_point (a : Fin 8 → ℂ) (v w_inf : Fin 7 → ℂ)
    (hb2 : depressedOcticCoeffs a 0 ≠ 0) (hb3 : depressedOcticCoeffs a 1 ≠ 0)
    (hb235 : depressedOcticCoeffs a 0 * depressedOcticCoeffs a 1 -
      depressedOcticCoeffs a 3 ≠ 0)
    (hvK : quotientParams v = invertOcticParamsK (depressedOcticCoeffs a))
    (hv2 : phiInv 2 v ≠ 0) (hv3 : phiInv 3 v ≠ 0) (hv5 : phiInv 5 v ≠ 0)
    {ℓ : Fin 8} {c : ℂ} (hc : c ≠ 0)
    (hw : tauMap v w_inf = c • toHyperplaneCoord (point8 ℓ)) :
    (generalOctic a).eval
      (invertOcticLambda (depressedOcticCoeffs a) * rootSelectorJ v w_inf - a 0 / 8) = 0 := by
  have hsel : rootSelectorJ v w_inf = resolventRoot ℓ v :=
    rootSelectorJ_at_preimage_point8 hv2 hv3 hc hw
  have hrootV : (resolventPolyV v).eval (resolventRoot ℓ v) = 0 := by
    rw [resolventPolyV_def, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ ℓ) ?_
    simp
  have hrootK : (resolventPolyK (invertOcticParamsK (depressedOcticCoeffs a))).eval
      (rootSelectorJ v w_inf) = 0 := by
    rw [hsel, ← hvK, ← resolventPolyV_eq_resolventPolyK v hv2 hv3 hv5]
    exact hrootV
  exact root_ascent a (rootSelectorJ v w_inf) hb2 hb3 hb235 hrootK

/-- Iterative octic solution from a projectively convergent $g_K$-orbit (`solve.tex:591-600`):
if $c_n \cdot g_K^n(w_0) \to w_\infty$ where $\tau_v w_\infty = H p^8_\ell$, then
$J_K(g_K^n(w_0)) \to \sigma_\ell(v)$ and the lifted approximations
$x_n = \lambda(b)\,J_K(g_K^n(w_0)) - a_1 / 8$ converge to a root of $p(x) = 0$. -/
theorem solve_octic_from_gK_orbit (a : Fin 8 → ℂ) (v w₀ w_inf : Fin 7 → ℂ) (c : ℕ → ℂ)
    (hb2 : depressedOcticCoeffs a 0 ≠ 0) (hb3 : depressedOcticCoeffs a 1 ≠ 0)
    (hb235 : depressedOcticCoeffs a 0 * depressedOcticCoeffs a 1 -
      depressedOcticCoeffs a 3 ≠ 0)
    (hvK : quotientParams v = invertOcticParamsK (depressedOcticCoeffs a))
    (hv2 : phiInv 2 v ≠ 0) (hv3 : phiInv 3 v ≠ 0) (hv5 : phiInv 5 v ≠ 0)
    {ℓ : Fin 8} (hw : tauMap v w_inf = toHyperplaneCoord (point8 ℓ))
    (hlim : Filter.Tendsto (fun n ↦ c n • (gKMap v)^[n] w₀) Filter.atTop (nhds w_inf)) :
    Filter.Tendsto (fun n ↦ rootSelectorJ v ((gKMap v)^[n] w₀)) Filter.atTop
      (nhds (resolventRoot ℓ v)) ∧
    Filter.Tendsto
      (fun n ↦ invertOcticLambda (depressedOcticCoeffs a) *
        rootSelectorJ v ((gKMap v)^[n] w₀) - a 0 / 8)
      Filter.atTop
      (nhds (invertOcticLambda (depressedOcticCoeffs a) * resolventRoot ℓ v - a 0 / 8)) ∧
    (generalOctic a).eval
      (invertOcticLambda (depressedOcticCoeffs a) * resolventRoot ℓ v - a 0 / 8) = 0 := by
  have hphi2K_ne : phi2K v w_inf ≠ 0 := by
    rw [phi2K_apply, hw, (selectorFormG_point8 ℓ ℓ).2.1]
    exact div_ne_zero (by norm_num) (pow_ne_zero 9 hv2)
  have hsel_inf : rootSelectorJ v w_inf = resolventRoot ℓ v := by
    apply rootSelectorJ_at_preimage_point8 hv2 hv3 one_ne_zero
    simpa using hw
  have hJ_lim : Filter.Tendsto (fun n ↦ rootSelectorJ v (c n • (gKMap v)^[n] w₀))
      Filter.atTop (nhds (resolventRoot ℓ v)) := by
    rw [← hsel_inf]
    exact (continuousAt_rootSelectorJ hphi2K_ne).tendsto.comp hlim
  have hw_inf_ne : w_inf ≠ 0 := by
    intro h0
    rw [h0, tauMap_def, Matrix.mulVec_zero] at hw
    have hp2 : phiInv 2 (toHyperplaneCoord (point8 ℓ)) = 0 := by
      rw [← hw]
      simp [phiInv_apply, powerSum8_apply]
    rw [(selectorFormG_point8 ℓ ℓ).2.1] at hp2
    norm_num at hp2
  have hc_ne : ∀ᶠ n in Filter.atTop, c n ≠ 0 := by
    have hopen : {z : Fin 7 → ℂ | z ≠ 0} ∈ nhds w_inf := isOpen_ne.mem_nhds hw_inf_ne
    filter_upwards [hlim hopen] with n hn hcn
    apply hn
    simp [hcn]
  have hJ_unscaled : Filter.Tendsto (fun n ↦ rootSelectorJ v ((gKMap v)^[n] w₀))
      Filter.atTop (nhds (resolventRoot ℓ v)) := by
    refine hJ_lim.congr' ?_
    filter_upwards [hc_ne] with n hcn
    exact rootSelectorJ_smul_right v hcn ((gKMap v)^[n] w₀)
  have hx_lim : Filter.Tendsto
      (fun n ↦ invertOcticLambda (depressedOcticCoeffs a) *
        rootSelectorJ v ((gKMap v)^[n] w₀) - a 0 / 8)
      Filter.atTop
      (nhds (invertOcticLambda (depressedOcticCoeffs a) * resolventRoot ℓ v - a 0 / 8)) :=
    (tendsto_const_nhds.mul hJ_unscaled).sub tendsto_const_nhds
  have hroot := solve_octic_from_eight_point a v w_inf hb2 hb3 hb235 hvK hv2 hv3 hv5 one_ne_zero
    (by simpa using hw)
  rw [hsel_inf] at hroot
  exact ⟨hJ_unscaled, hx_lim, hroot⟩

/-- Joint non-vacuity witness for `solve_octic_from_eight_point`, `solve_octic_from_gK_orbit`,
and `root_ascent` (`solve.tex:574-602`): exhibits explicit `(a, v, w₀, w_inf, c, ℓ)` satisfying all
non-degeneracy, quotient-fiber, $8$-point preimage, and projectively convergent $g_K$-orbit
hypotheses simultaneously. -/
theorem solve_octic_nonvacuous :
    ∃ (a : Fin 8 → ℂ) (v w₀ w_inf : Fin 7 → ℂ) (c : ℕ → ℂ) (ℓ : Fin 8),
      depressedOcticCoeffs a 0 ≠ 0 ∧
      depressedOcticCoeffs a 1 ≠ 0 ∧
      depressedOcticCoeffs a 0 * depressedOcticCoeffs a 1 - depressedOcticCoeffs a 3 ≠ 0 ∧
      quotientParams v = invertOcticParamsK (depressedOcticCoeffs a) ∧
      phiInv 2 v ≠ 0 ∧ phiInv 3 v ≠ 0 ∧ phiInv 5 v ≠ 0 ∧
      (∀ n : ℕ, c n ≠ 0) ∧
      tauMap v w_inf = toHyperplaneCoord (point8 ℓ) ∧
      Filter.Tendsto (fun n ↦ c n • (gKMap v)^[n] w₀) Filter.atTop (nhds w_inf) := by
  obtain ⟨h2, h3, _, h5, _, _, _⟩ := witnessPointV_phiInv_ne_zero
  have htau := witnessPointV_det_tauMatrix_ne_zero
  let v : Fin 7 → ℂ := witnessPointV
  let K : Fin 6 → ℂ := quotientParams v
  let b : Fin 7 → ℂ := fun i ↦ resolventCoeffK (i.1 + 2) K
  let a : Fin 8 → ℂ := Fin.cases 0 b
  have hb_eq : depressedOcticCoeffs a = b := depressedOcticCoeffs_cases_zero b
  have hK_def : K = ![paramK1 v, paramK2 v, paramK3 v, paramK4 v, paramK5 v, paramK6 v] :=
    quotientParams_def v
  have hK0 : K 0 ≠ 0 := by
    rw [hK_def]; change paramK1 v ≠ 0; rw [paramK1_apply]
    exact div_ne_zero (pow_ne_zero 2 h3) (pow_ne_zero 3 h2)
  have hK2 : K 2 ≠ 0 := by
    rw [hK_def]; change paramK3 v ≠ 0; rw [paramK3_apply]
    exact div_ne_zero h5 (mul_ne_zero h2 h3)
  obtain ⟨hb0_ne, hb1_ne, hb235_ne, hinv⟩ := resolventCoeffK_invertOctic K hK0 hK2
  have ha0_ne : depressedOcticCoeffs a 0 ≠ 0 := by rw [hb_eq]; exact hb0_ne
  have ha1_ne : depressedOcticCoeffs a 1 ≠ 0 := by rw [hb_eq]; exact hb1_ne
  have ha235_ne :
      depressedOcticCoeffs a 0 * depressedOcticCoeffs a 1 - depressedOcticCoeffs a 3 ≠ 0 := by
    rw [hb_eq]; exact hb235_ne
  have hvK : quotientParams v = invertOcticParamsK (depressedOcticCoeffs a) := by
    rw [hb_eq]; exact hinv.symm
  let w_inf : Fin 7 → ℂ := (tauMatrix v)⁻¹.mulVec (toHyperplaneCoord (point8 0))
  have htau_w : tauMap v w_inf = toHyperplaneCoord (point8 0) := by
    rw [tauMap_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ htau.isUnit,
      Matrix.one_mulVec]
  let scale : ℂ := -8 * phiInv 2 v ^ 12 * phiInv 3 v
  have hscale : scale ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 12 h2)) h3
  let r : ℂ := 172032 / scale
  have hr : r ≠ 0 := div_ne_zero (by norm_num) hscale
  have hg4X0 : g4MapX (point8 0).1 = (172032 : ℂ) • (point8 0).1 := by
    ext i
    fin_cases i <;>
      simp only [g4MapX_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        basicMap8_apply, powerSum8_apply, Fin.sum_univ_eight, point8_coe_apply] <;>
      norm_num
  have hg4U0 : g4MapU (toHyperplaneCoord (point8 0)) =
      (172032 : ℂ) • toHyperplaneCoord (point8 0) := by
    rw [g4MapU_toHyperplaneCoord, hg4X0, Matrix.mulVec_smul]; rfl
  have hgK_w : gKMap v w_inf = r • w_inf := by
    have htau_eq : tauMap v (gKMap v w_inf) = tauMap v (r • w_inf) := by
      have hconj := g4MapU_tauMap_eq_conj_gKMap h2 h3 htau w_inf
      rw [htau_w, hg4U0] at hconj
      change (172032 : ℂ) • toHyperplaneCoord (point8 0) = scale • tauMap v (gKMap v w_inf)
        at hconj
      have hrw : scale • tauMap v (r • w_inf) = (172032 : ℂ) • toHyperplaneCoord (point8 0) := by
        rw [tauMap_smul_right, htau_w, smul_smul]; congr 1
        dsimp [r]; exact mul_div_cancel₀ _ hscale
      have hsame : scale • tauMap v (gKMap v w_inf) = scale • tauMap v (r • w_inf) :=
        hconj.symm.trans hrw.symm
      ext i
      have hi := congr_fun hsame i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      exact mul_left_cancel₀ hscale hi
    have h1 := congr_arg (tauMatrix v)⁻¹.mulVec htau_eq
    rw [tauMap_def, tauMap_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ htau.isUnit, Matrix.one_mulVec, Matrix.one_mulVec] at h1
    exact h1
  let d : ℕ → ℕ := Nat.rec 0 fun _ m ↦ 4 * m + 1
  have hiter : ∀ n : ℕ, (gKMap v)^[n] w_inf = r ^ d n • w_inf := by
    intro n
    induction n with
    | zero => simp [d]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, gKMap_smul_right h2 h3 htau, hgK_w, smul_smul,
        ← pow_mul, mul_comm (d n) 4, ← pow_succ]
  let c : ℕ → ℂ := fun n ↦ (r ^ d n)⁻¹
  have hc_ne : ∀ n : ℕ, c n ≠ 0 := fun n ↦ inv_ne_zero (pow_ne_zero (d n) hr)
  have hconst : (fun n : ℕ ↦ c n • (gKMap v)^[n] w_inf) = fun _ ↦ w_inf := by
    ext n
    rw [hiter n, smul_smul, inv_mul_cancel₀ (pow_ne_zero (d n) hr), one_smul]
  refine ⟨a, v, w_inf, w_inf, c, 0, ha0_ne, ha1_ne, ha235_ne, hvK, h2, h3, h5, hc_ne, htau_w, ?_⟩
  rw [hconst]
  exact tendsto_const_nhds

end

end

end Papers.arxiv_2003_01528
